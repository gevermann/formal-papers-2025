module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Core Definitions for PRGs Fooling Functions of Low-Degree PTFs

Core mathematical objects for `arXiv:2504.10904` ("A Pseudorandom Generator for Functions of
Low-Degree Polynomial Threshold Functions" by Penghui Yao and Mingnan Zhao):

* Standard Gaussian product measure `stdGaussPi n` on `Fin n → ℝ`.
* Sign function `sign01` (`{0, 1}`-valued, `1` iff `x ≥ 0`) and functions of `k` degree-`d`
  polynomial threshold functions (`funcOfPTFs`, `IsFuncOfPTFs`, `intro.tex:56-61`).
* Pseudorandom generators fooling families of Boolean functions over Gaussian space
  (`GaussianFools`, `IsGaussianPRG`, `intro.tex:9-18`).
* Multi-index partial derivatives `mvPolyPDeriv`, gradient-tensor norms `polyGradNorm`,
  Gaussian `L²` norm `gaussL2Norm`, shifted expectation `shiftedPolyExpect`, and
  `m`-moment-matching (`m`-wise independent) standard Gaussian vectors
  (`IsMomentMatchingGaussian`, `preliminary.tex:59-72`).
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_10904

/-! ### Standard Gaussian Product Measure and Boolean Sign -/

/-- The `n`-dimensional standard Gaussian measure `𝒩(0, 1)^n` on `Fin n → ℝ`. -/
@[expose] noncomputable def stdGaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

/-- Expansion of `stdGaussPi n` as the `n`-fold product of `gaussianReal 0 1`. -/
theorem stdGaussPi_eq_pi (n : ℕ) :
    stdGaussPi n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureStdGaussPi (n : ℕ) :
    IsProbabilityMeasure (stdGaussPi n) := by
  unfold stdGaussPi
  infer_instance

/-- The `{0, 1}`-valued sign function (`intro.tex:23`): `sign01 x = 1` iff `x ≥ 0`. -/
@[expose] noncomputable def sign01 (x : ℝ) : Bool :=
  decide (0 ≤ x)

/-- Boolean evaluation of `sign01 x` as `decide (0 ≤ x)`. -/
theorem sign01_eq_decide (x : ℝ) : sign01 x = decide (0 ≤ x) := rfl

/-- Real-valued `{0, 1}` indicator of a Boolean value. -/
@[expose] def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp] theorem boolToReal_true : boolToReal true = 1 := rfl
@[simp] theorem boolToReal_false : boolToReal false = 0 := rfl

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num

theorem boolToReal_not (b : Bool) : boolToReal (!b) = 1 - boolToReal b := by
  cases b <;> norm_num

theorem sign01_eq_true_iff (x : ℝ) : sign01 x = true ↔ 0 ≤ x := by
  simp [sign01]

theorem sign01_eq_false_iff (x : ℝ) : sign01 x = false ↔ x < 0 := by
  simp [sign01]

theorem measurable_sign01 : Measurable sign01 := by
  have h : Measurable (fun x : ℝ ↦ if 0 ≤ x then true else false) :=
    Measurable.ite (measurableSet_Ici) measurable_const measurable_const
  convert h using 1
  ext x
  by_cases hx : 0 ≤ x <;> simp [sign01, hx]

theorem measurable_boolToReal : Measurable boolToReal := by
  fun_prop

/-! ### Functions of Low-Degree PTFs and Gaussian PRGs -/

/-- Evaluate a Boolean function `f : (Fin k → Bool) → Bool` on the threshold signs of `k`
multivariate polynomials `p : Fin k → MvPolynomial (Fin n) ℝ` (`intro.tex:56-61`). -/
@[expose] noncomputable def funcOfPTFs {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : Bool :=
  f fun i ↦ sign01 (MvPolynomial.eval x (p i))

/-- Evaluation of `funcOfPTFs f p` at `x`. -/
theorem funcOfPTFs_apply {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    funcOfPTFs f p x = f fun i ↦ sign01 (MvPolynomial.eval x (p i)) := rfl

/-- Real `{0, 1}`-valued version of `funcOfPTFs`. -/
@[expose] noncomputable def funcOfPTFsReal {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  boolToReal (funcOfPTFs f p x)

/-- Real-valued PTF combination expressed via `boolToReal`. -/
theorem funcOfPTFsReal_eq_boolToReal {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    funcOfPTFsReal f p x = boolToReal (funcOfPTFs f p x) := rfl

/-- Predicate stating that `F : (Fin n → ℝ) → Bool` is a function of `k` degree-`≤ d` PTFs
(`intro.tex:56-61`). -/
@[expose] def IsFuncOfPTFs (n k d : ℕ) (F : (Fin n → ℝ) → Bool) : Prop :=
  ∃ (p : Fin k → MvPolynomial (Fin n) ℝ) (f : (Fin k → Bool) → Bool),
    (∀ i, (p i).totalDegree ≤ d) ∧ F = funcOfPTFs f p

theorem isFuncOfPTFs_iff (n k d : ℕ) (F : (Fin n → ℝ) → Bool) :
    IsFuncOfPTFs n k d F ↔
      ∃ (p : Fin k → MvPolynomial (Fin n) ℝ) (f : (Fin k → Bool) → Bool),
        (∀ i, (p i).totalDegree ≤ d) ∧ F = funcOfPTFs f p :=
  Iff.rfl

theorem measurable_funcOfPTFs {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) : Measurable (funcOfPTFs f p) := by
  have hcoord : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin k ↦ sign01 (eval x (p i))) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact measurable_sign01.comp (MvPolynomial.continuous_eval (p i)).measurable
  exact Measurable.comp (measurable_of_finite f) hcoord

theorem measurable_funcOfPTFsReal {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) : Measurable (funcOfPTFsReal f p) :=
  measurable_boolToReal.comp (measurable_funcOfPTFs f p)

theorem funcOfPTFsReal_nonneg {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ funcOfPTFsReal f p x :=
  boolToReal_nonneg _

theorem funcOfPTFsReal_le_one {n k : ℕ} (f : (Fin k → Bool) → Bool)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    funcOfPTFsReal f p x ≤ 1 :=
  boolToReal_le_one _

theorem integrable_funcOfPTFsReal {n k : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (f : (Fin k → Bool) → Bool) (p : Fin k → MvPolynomial (Fin n) ℝ) :
    Integrable (funcOfPTFsReal f p) μ := by
  refine Integrable.of_bound (measurable_funcOfPTFsReal f p).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (funcOfPTFsReal_nonneg f p x)]
  exact funcOfPTFsReal_le_one f p x

/-- Uniform average of a real function over `{0, 1}^r`. -/
@[expose] noncomputable def bitExpect {r : ℕ} (h : (Fin r → Bool) → ℝ) : ℝ :=
  (∑ s : Fin r → Bool, h s) / (2 : ℝ) ^ r

/-- Uniform average `bitExpect h` written as a normalized sum over `{0, 1}^r`. -/
theorem bitExpect_eq_div {r : ℕ} (h : (Fin r → Bool) → ℝ) :
    bitExpect h = (∑ s : Fin r → Bool, h s) / (2 : ℝ) ^ r := rfl

/-- A generator `G : (Fin r → Bool) → (Fin n → ℝ)` `ε`-fools a family `ℱ` of Boolean functions
over `𝒩(0, 1)^n` (`intro.tex:9-18`). -/
@[expose] def IsGaussianPRG {n r : ℕ} (ℱ : Set ((Fin n → ℝ) → Bool)) (ε : ℝ)
    (G : (Fin r → Bool) → (Fin n → ℝ)) : Prop :=
  ∀ F ∈ ℱ,
    |bitExpect (fun s ↦ boolToReal (F (G s))) -
      ∫ x, boolToReal (F x) ∂stdGaussPi n| ≤ ε

theorem isGaussianPRG_iff {n r : ℕ} (ℱ : Set ((Fin n → ℝ) → Bool)) (ε : ℝ)
    (G : (Fin r → Bool) → (Fin n → ℝ)) :
    IsGaussianPRG ℱ ε G ↔
      ∀ F ∈ ℱ,
        |bitExpect (fun s ↦ boolToReal (F (G s))) -
          ∫ x, boolToReal (F x) ∂stdGaussPi n| ≤ ε :=
  Iff.rfl

/-- The family of all functions of `k` degree-`≤ d` PTFs on `ℝ^n`. -/
@[expose] def funcOfPTFsFamily (n k d : ℕ) : Set ((Fin n → ℝ) → Bool) :=
  {F | IsFuncOfPTFs n k d F}

theorem mem_funcOfPTFsFamily {n k d : ℕ} {F : (Fin n → ℝ) → Bool} :
    F ∈ funcOfPTFsFamily n k d ↔ IsFuncOfPTFs n k d F :=
  Iff.rfl

/-! ### Multi-Index Partial Derivatives and Gradient Norms for Polynomials -/

/-- Multi-index factorial `α! = ∏ i, (α i)!` (`preliminary.tex:6`). -/
@[expose] def multiFactorial {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (α i).factorial

/-- Expansion of `multiFactorial α` as the product of coordinate factorials. -/
theorem multiFactorial_eq_prod {n : ℕ} (α : Fin n → ℕ) :
    multiFactorial α = ∏ i : Fin n, (α i).factorial := rfl

theorem multiFactorial_pos {n : ℕ} (α : Fin n → ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Multi-index order `|α| = ∑ i, α i` (`preliminary.tex:4`). -/
@[expose] def multiNorm {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, α i

/-- Expansion of `multiNorm α` as the coordinate sum `∑ i, α i`. -/
theorem multiNorm_eq_sum {n : ℕ} (α : Fin n → ℕ) :
    multiNorm α = ∑ i : Fin n, α i := rfl

/-- Finite set of all multi-indices `α : Fin n → ℕ` with `|α| = t`. -/
@[expose] def multiIndicesEq (n t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (t + 1)).filter fun α ↦ multiNorm α = t

/-- Finite set of all multi-indices `α : Fin n → ℕ` with `|α| ≤ t`. -/
@[expose] def multiIndicesLe (n t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (t + 1)).filter fun α ↦ multiNorm α ≤ t

theorem mem_multiIndicesEq {n t : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesEq n t ↔ multiNorm α = t := by
  simp only [multiIndicesEq, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiNorm α :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

theorem mem_multiIndicesLe {n t : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesLe n t ↔ multiNorm α ≤ t := by
  simp only [multiIndicesLe, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiNorm α :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

/-- Iterated formal partial derivative `∂^α p` of a multivariate polynomial `p` along coordinates
`Fin n`, applied in order `0, 1, ..., n - 1` (order-independent by `MvPolynomial.pderiv_comm`). -/
@[expose] noncomputable def mvPolyPDeriv {n : ℕ} (α : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (List.finRange n).foldl (fun q i ↦ (MvPolynomial.pderiv i)^[α i] q) p

/-- Expansion of `mvPolyPDeriv α p` as the iterated partial-derivative fold over `Fin n`. -/
theorem mvPolyPDeriv_eq_foldl {n : ℕ} (α : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α p = (List.finRange n).foldl (fun q i ↦ (MvPolynomial.pderiv i)^[α i] q) p :=
  rfl

private theorem pderiv_iterate_comm {n : ℕ} (i j : Fin n) (a b : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.pderiv i)^[a] ((MvPolynomial.pderiv j)^[b] p) =
      (MvPolynomial.pderiv j)^[b] ((MvPolynomial.pderiv i)^[a] p) := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    clear ih
    induction b generalizing p with
    | zero => simp
    | succ b ihb =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihb,
        MvPolynomial.pderiv_comm]

theorem mvPolyPDeriv_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv 0 p = p := by
  unfold mvPolyPDeriv
  have h : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[0] acc) q = q := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons a l ih =>
      intro q
      simp only [List.foldl_cons, Function.iterate_zero_apply]
      exact ih q
  exact h _ _

private theorem foldl_pderiv_add {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (p q : MvPolynomial (Fin n) ℝ) :
    l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (p + q) =
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) p +
        l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) q := by
  induction l generalizing p q with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have hadd : ∀ m (r s : MvPolynomial (Fin n) ℝ),
        (MvPolynomial.pderiv a)^[m] (r + s) =
          (MvPolynomial.pderiv a)^[m] r + (MvPolynomial.pderiv a)^[m] s := by
      intro m
      induction m with
      | zero => intro r s; rfl
      | succ m ihm =>
        intro r s
        simp only [Function.iterate_succ_apply', ihm, map_add]
    rw [hadd, ih]

theorem mvPolyPDeriv_add {n : ℕ} (α : Fin n → ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α (p + q) = mvPolyPDeriv α p + mvPolyPDeriv α q :=
  foldl_pderiv_add _ α p q

private theorem foldl_pderiv_smul {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (c • p) =
      c • l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) p := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    have hsmul : ∀ m (r : MvPolynomial (Fin n) ℝ),
        (MvPolynomial.pderiv a)^[m] (c • r) = c • (MvPolynomial.pderiv a)^[m] r := by
      intro m
      induction m with
      | zero => intro r; rfl
      | succ m ihm =>
        intro r
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm,
          (MvPolynomial.pderiv a).map_smul]
    rw [hsmul, ih]

theorem mvPolyPDeriv_smul {n : ℕ} (α : Fin n → ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α (c • p) = c • mvPolyPDeriv α p :=
  foldl_pderiv_smul _ α c p

private theorem foldl_pderiv_comm_single {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (j : Fin n) (m : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) ((MvPolynomial.pderiv j)^[m] p) =
      (MvPolynomial.pderiv j)^[m] (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [pderiv_iterate_comm a j (α a) m p, ih]

private theorem list_foldl_eq_of_mem {α β : Type*} {f g : β → α → β} {l : List α} {init : β}
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x List.mem_cons_self]
    exact ih fun acc a ha ↦ h acc a (List.mem_cons_of_mem x ha)

theorem mvPolyPDeriv_pderiv {n : ℕ} (α : Fin n → ℕ) (j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α (MvPolynomial.pderiv j p) =
      mvPolyPDeriv (Function.update α j (α j + 1)) p := by
  have h : ∀ (l : List (Fin n)) (hl : l.Nodup) (hmem : j ∈ l) (q : MvPolynomial (Fin n) ℝ),
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (MvPolynomial.pderiv j q) =
        l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[Function.update α j (α j + 1) i] acc)
          q := by
    intro l
    induction l with
    | nil => intro _ hmem; simp at hmem
    | cons a l ih =>
      intro hl hmem q
      simp only [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hmeml
      · rw [Function.update_self, Function.iterate_succ_apply]
        refine list_foldl_eq_of_mem fun acc i hi ↦ ?_
        have hne : i ≠ j := fun h ↦ hl.1 (h ▸ hi)
        rw [Function.update_of_ne hne]
      · have hne : a ≠ j := fun h ↦ hl.1 (h ▸ hmeml)
        rw [Function.update_of_ne hne]
        have hcomm := pderiv_iterate_comm a j (α a) 1 q
        simp only [Function.iterate_one] at hcomm
        rw [hcomm]
        exact ih hl.2 hmeml _
  exact h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) p

theorem mvPolyPDeriv_add_index {n : ℕ} (α β : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv (α + β) p = mvPolyPDeriv α (mvPolyPDeriv β p) := by
  have h : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[(α + β) i] acc) q =
        l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc)
          (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[β i] acc) q) := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons a l ih =>
      intro q
      simp only [List.foldl_cons]
      rw [Pi.add_apply, Function.iterate_add_apply, ih, ← foldl_pderiv_comm_single l β a (α a)]
  exact h (List.finRange n) p

theorem mvPolyPDeriv_comm {n : ℕ} (α β : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α (mvPolyPDeriv β p) = mvPolyPDeriv β (mvPolyPDeriv α p) := by
  rw [← mvPolyPDeriv_add_index, add_comm, mvPolyPDeriv_add_index]

theorem totalDegree_pderiv_le {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hcoeff : (MvPolynomial.pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    apply hcoeff
    simp [hz]
  have hmem : m + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

theorem totalDegree_pderiv_iterate_le {n : ℕ} (i : Fin n) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    ((MvPolynomial.pderiv i)^[k] p).totalDegree ≤ p.totalDegree - k := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (MvPolynomial.pderiv i p)
    have h2 := totalDegree_pderiv_le i p
    omega

theorem totalDegree_mvPolyPDeriv_le {n : ℕ} (α : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    (mvPolyPDeriv α p).totalDegree ≤ p.totalDegree - multiNorm α := by
  unfold mvPolyPDeriv multiNorm
  have h : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) q).totalDegree ≤
        q.totalDegree - (l.map α).sum := by
    intro l
    induction l with
    | nil => intro q; simp
    | cons a l ih =>
      intro q
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ih ((MvPolynomial.pderiv a)^[α a] q)
      have h2 := totalDegree_pderiv_iterate_le a (α a) q
      omega
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [← Finset.sum_coe_sort (Finset.univ : Finset (Fin n))]
    simp [Fin.sum_univ_def]
  rw [← hsum]
  exact h (List.finRange n) p

theorem mvPolyPDeriv_eq_zero_of_totalDegree_lt {n : ℕ} {α : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℝ} (h : p.totalDegree < multiNorm α) :
    mvPolyPDeriv α p = 0 := by
  have hstep : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      q.totalDegree < (l.map α).sum →
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) q = 0 := by
    intro l
    induction l with
    | nil => intro q hq; simp at hq
    | cons a l ih =>
      intro q hq
      simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hq ⊢
      by_cases hqa : q.totalDegree < α a
      · have hzero : (MvPolynomial.pderiv a)^[α a] q = 0 := by
          have hk : ∀ k (r : MvPolynomial (Fin n) ℝ), r.totalDegree < k →
              (MvPolynomial.pderiv a)^[k] r = 0 := by
            intro k
            induction k with
            | zero => intro r hr; simp at hr
            | succ k ihk =>
              intro r hr
              rw [Function.iterate_succ_apply]
              by_cases hr0 : r.totalDegree = 0
              · have hp0 : MvPolynomial.pderiv a r = 0 := by
                  ext m
                  rw [MvPolynomial.coeff_pderiv]
                  simp only [AddMonoidAlgebra.coeff_zero]
                  have hlt : r.totalDegree < (m + Finsupp.single a 1).sum fun _ e ↦ e := by
                    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                      Finsupp.sum_single_index rfl]
                    omega
                  simp [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt]
                rw [hp0]
                have hiter0 : ∀ m,
                    (MvPolynomial.pderiv a)^[m] (0 : MvPolynomial (Fin n) ℝ) = 0 := by
                  intro m; induction m with
                  | zero => rfl
                  | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
                exact hiter0 k
              · exact ihk _ (by have := totalDegree_pderiv_le a r; omega)
          exact hk (α a) q hqa
        rw [hzero]
        have hfold0 : ∀ (l' : List (Fin n)),
            l'.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc)
              (0 : MvPolynomial (Fin n) ℝ) = 0 := by
          intro l'; induction l' with
          | nil => rfl
          | cons b l' ihl =>
            simp only [List.foldl_cons]
            have hiter0 : ∀ m,
                (MvPolynomial.pderiv b)^[m] (0 : MvPolynomial (Fin n) ℝ) = 0 := by
              intro m; induction m with
              | zero => rfl
              | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
            rw [hiter0, ihl]
        exact hfold0 l
      · exact ih _ (by have := totalDegree_pderiv_iterate_le a (α a) q; omega)
  have hsum : ((List.finRange n).map α).sum = multiNorm α := by
    unfold multiNorm
    simp [Fin.sum_univ_def]
  exact hstep (List.finRange n) p (hsum.symm ▸ h)

/-- Squared Euclidean norm of the `t`-th order derivative tensor of a polynomial `p` at `x`:
`‖∇^t p(x)‖² = ∑_{|α| = t} (∂^α p(x))²` (`preliminary.tex:10`). -/
@[expose] noncomputable def polyGradSq {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ multiIndicesEq n t, (MvPolynomial.eval x (mvPolyPDeriv α p)) ^ 2

/-- Expansion of `polyGradSq t p x` as the sum of squared `t`-th partial derivatives. -/
theorem polyGradSq_eq_sum {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGradSq t p x = ∑ α ∈ multiIndicesEq n t, (MvPolynomial.eval x (mvPolyPDeriv α p)) ^ 2 :=
  rfl

/-- Euclidean norm of the `t`-th order derivative tensor of `p` at `x`:
`‖∇^t p(x)‖ = √(∑_{|α| = t} (∂^α p(x))²)` (`preliminary.tex:10`). -/
@[expose] noncomputable def polyGradNorm {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (polyGradSq t p x)

/-- Expansion of `polyGradNorm t p x` as the square root of `polyGradSq t p x`. -/
theorem polyGradNorm_eq_sqrt {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGradNorm t p x = Real.sqrt (polyGradSq t p x) := rfl

theorem polyGradSq_nonneg {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ polyGradSq t p x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem polyGradNorm_nonneg {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    0 ≤ polyGradNorm t p x :=
  Real.sqrt_nonneg _

theorem polyGradNorm_sq {n : ℕ} (t : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGradNorm t p x ^ 2 = polyGradSq t p x :=
  Real.sq_sqrt (polyGradSq_nonneg t p x)

theorem polyGradSq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGradSq 0 p x = (MvPolynomial.eval x p) ^ 2 := by
  unfold polyGradSq
  have h0 : multiIndicesEq n 0 = {0} := by
    ext α
    simp only [mem_multiIndicesEq, mem_singleton, multiNorm]
    constructor
    · intro h
      ext i
      exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    · rintro rfl
      simp
  rw [h0, Finset.sum_singleton, mvPolyPDeriv_zero]

theorem polyGradNorm_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polyGradNorm 0 p x = |MvPolynomial.eval x p| := by
  rw [polyGradNorm, polyGradSq_zero, Real.sqrt_sq_eq_abs]

/-! ### Gaussian `L²` Norm, Moment-Matching Gaussians, and Shifted Polynomials -/

/-- Gaussian `L²` norm `‖p‖₂ = √(𝔼_{x ~ 𝒩(0,1)^n}[p(x)²])` (`preliminary.tex:66`). -/
@[expose] noncomputable def gaussL2Norm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  Real.sqrt (∫ x, (MvPolynomial.eval x p) ^ 2 ∂stdGaussPi n)

/-- Expansion of `gaussL2Norm p` as the square root of the Gaussian second moment. -/
theorem gaussL2Norm_eq_sqrt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    gaussL2Norm p = Real.sqrt (∫ x, (MvPolynomial.eval x p) ^ 2 ∂stdGaussPi n) := rfl

/-- Squared Gaussian `L²` norm equals the Gaussian expectation of `p(x)²`. -/
theorem gaussL2Norm_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    gaussL2Norm p ^ 2 = ∫ x, (MvPolynomial.eval x p) ^ 2 ∂stdGaussPi n :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

theorem gaussL2Norm_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : 0 ≤ gaussL2Norm p :=
  Real.sqrt_nonneg _

/-- A measure `μ` on `Fin n → ℝ` is an `m`-wise independent (`m`-moment-matching) standard
Gaussian vector (`preliminary.tex:62-63`) if it is a probability measure whose marginals are
standard Gaussian and which matches the Gaussian expectation on all polynomials of degree `≤ m`. -/
structure IsMomentMatchingGaussian (n m : ℕ) (μ : Measure (Fin n → ℝ)) : Prop where
  isProb : IsProbabilityMeasure μ
  marginal_std : ∀ j : Fin n, μ.map (fun x ↦ x j) = gaussianReal 0 1
  integrable_poly : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ m →
    Integrable (fun x ↦ MvPolynomial.eval x p) μ
  expect_eq : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ m →
    ∫ x, MvPolynomial.eval x p ∂μ = ∫ x, MvPolynomial.eval x p ∂stdGaussPi n

/-- Polynomial shift `y ↦ p(x + √λ y)` as a polynomial in `y`. -/
@[expose] noncomputable def polyShift {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (lam : ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (x i) + MvPolynomial.C (Real.sqrt lam) *
    MvPolynomial.X i) p

/-- Expansion of `polyShift p x lam` as an algebra evaluation `MvPolynomial.aeval`. -/
theorem polyShift_eq_aeval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    polyShift p x lam =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C (x i) + MvPolynomial.C (Real.sqrt lam) *
        MvPolynomial.X i) p := rfl

theorem eval_polyShift {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) (lam : ℝ) :
    MvPolynomial.eval y (polyShift p x lam) =
      MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p := by
  unfold polyShift
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Shifted Gaussian expectation `φ(x) = 𝔼_{y ~ 𝒩(0,1)^n}[p(x + √λ y)]` (`preliminary.tex:95`,
`fool.tex:25`), defined as a multivariate polynomial in `x`. -/
@[expose] noncomputable def smoothedPoly {n : ℕ} (lam : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ s ∈ p.support,
    MvPolynomial.C (p.coeff s) *
      ∏ i : Fin n,
        ∑ r ∈ Finset.range (s i + 1),
          MvPolynomial.C ((Nat.choose (s i) r : ℝ) *
            (Real.sqrt lam) ^ r * (∫ t : ℝ, t ^ r ∂gaussianReal 0 1)) *
            (MvPolynomial.X i) ^ (s i - r)

/-- Monomial expansion of the Gaussian-smoothed polynomial `smoothedPoly lam p`. -/
theorem smoothedPoly_eq_sum {n : ℕ} (lam : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    smoothedPoly lam p =
      ∑ s ∈ p.support,
        MvPolynomial.C (p.coeff s) *
          ∏ i : Fin n,
            ∑ r ∈ Finset.range (s i + 1),
              MvPolynomial.C ((Nat.choose (s i) r : ℝ) *
                (Real.sqrt lam) ^ r * (∫ t : ℝ, t ^ r ∂gaussianReal 0 1)) *
                (MvPolynomial.X i) ^ (s i - r) := rfl

/-- Well-behaved point predicate at scale `ε`: `‖∇^{t+1} φ_i(x)‖ ≤ (1/ε) ‖∇^t φ_i(x)‖` for all
`i` and `t < d` (`fool.tex:180`, `fool.tex:509`). -/
@[expose] def IsGoodPoint {n k : ℕ} (d : ℕ) (ε lam : ℝ) (p : Fin k → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ (i : Fin k) (t : ℕ), t < d →
    polyGradNorm (t + 1) (smoothedPoly lam (p i)) x ≤
      ε⁻¹ * polyGradNorm t (smoothedPoly lam (p i)) x

/-- Characterization of the well-behaved point condition `IsGoodPoint`. -/
theorem isGoodPoint_iff {n k : ℕ} (d : ℕ) (ε lam : ℝ)
    (p : Fin k → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    IsGoodPoint d ε lam p x ↔
      ∀ (i : Fin k) (t : ℕ), t < d →
        polyGradNorm (t + 1) (smoothedPoly lam (p i)) x ≤
          ε⁻¹ * polyGradNorm t (smoothedPoly lam (p i)) x := Iff.rfl

end Papers.arxiv_2504_10904
