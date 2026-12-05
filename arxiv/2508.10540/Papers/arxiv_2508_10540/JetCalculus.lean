module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuno Barros e Sá, "Improper currents in
   theories with local invariance", arXiv:2508.10540 (v1), https://arxiv.org/abs/2508.10540.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Coordinate Partial Derivatives, Iterated Derivatives, and Spacetime Divergence

This module develops coordinate partial derivatives, arbitrary-order right-to-left iterated
partial derivatives, and coordinate spacetime divergence on `EuclideanSpace ℝ (Fin D)` for the
formalization of Nuno Barros e Sá, *"Improper currents in theories with local invariance"*
(`arXiv:2508.10540v1`), verified under standard Lean axioms.

## Main Definitions and Theorems

* `partialDeriv`: coordinate directional derivative along the standard basis vector
  `EuclideanSpace.single μ 1`, together with linearity, Leibniz product rules, Schwarz symmetry
  (`partialDeriv_comm`), smoothness, and compact-support preservation.
* `iteratedPartial`: right-to-left iterated coordinate partial derivative of arbitrary order `k`,
  with concatenation laws (`iteratedPartial_snoc`, `iteratedPartial_append`) and full permutation
  invariance (`iteratedPartial_comp_perm`) for smooth functions.
* `spacetimeDiv`: coordinate divergence `∑ μ, partialDeriv μ (V μ) x` of a vector field on
  `EuclideanSpace ℝ (Fin D)`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2508_10540

open Topology Filter
open scoped ContDiff

/-! ### 1. Coordinate Partial Derivatives -/

/-- Coordinate partial derivative of a scalar function on `D`-dimensional Euclidean spacetime
along the `μ`-th standard basis vector. -/
noncomputable def partialDeriv {D : ℕ} (μ : Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

/-- Function-level unfolding equation for `partialDeriv`. -/
theorem partialDeriv_def {D : ℕ} (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    partialDeriv μ f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single μ 1) :=
  rfl

/-- Pointwise evaluation equation for `partialDeriv`. -/
theorem partialDeriv_apply {D : ℕ} (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ f x = fderiv ℝ f x (EuclideanSpace.single μ 1) :=
  rfl

/-- The coordinate partial derivative of a constant function vanishes. -/
@[simp]
theorem partialDeriv_const {D : ℕ} (μ : Fin D) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_apply]

/-- The coordinate partial derivative of the zero function vanishes. -/
@[simp]
theorem partialDeriv_zero {D : ℕ} (μ : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ 0 x = 0 := by
  simp [partialDeriv_apply]

/-- Differentiating the `ν`-th coordinate function with respect to `x^μ` yields the Kronecker
delta `δ^ν_μ`. -/
theorem partialDeriv_coord {D : ℕ} (μ ν : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (fun y : EuclideanSpace ℝ (Fin D) ↦ y ν) x = if μ = ν then 1 else 0 := by
  rw [partialDeriv_apply]
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) ν)) x (EuclideanSpace.single μ 1) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) ν).fderiv]
  simp [PiLp.single_apply, eq_comm]

/-- Coordinate partial derivatives depend only on the germ of the function at the evaluation
point. -/
theorem partialDeriv_congr_of_eventuallyEq {D : ℕ} (μ : Fin D)
    {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (h : f₁ =ᶠ[𝓝 x] f₂) :
    partialDeriv μ f₁ x = partialDeriv μ f₂ x := by
  simp only [partialDeriv_apply, h.fderiv_eq]

/-- Coordinate partial derivative of a negated function. -/
@[simp]
theorem partialDeriv_neg {D : ℕ} (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (-f) x = -partialDeriv μ f x := by
  simp [partialDeriv_apply, fderiv_neg]

/-- Pointwise-lambda form of `partialDeriv_neg`. -/
@[simp]
theorem partialDeriv_fun_neg {D : ℕ} (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (fun y ↦ -f y) x = -partialDeriv μ f x :=
  partialDeriv_neg μ f x

/-- Coordinate partial derivative commutes unconditionally with constant scalar multiplication. -/
theorem partialDeriv_const_mul {D : ℕ} (μ : Fin D) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv μ (fun y ↦ c * f y) x = c * partialDeriv μ f x := by
  change fderiv ℝ (c • f) x (EuclideanSpace.single μ 1) = _
  rw [fderiv_const_smul_field]
  rfl

/-- Additivity of `partialDeriv` for functions differentiable at `x`. -/
theorem partialDeriv_add {D : ℕ} (μ : Fin D) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  simp [partialDeriv_apply, fderiv_fun_add hf hg]

/-- Function-sum spelling of `partialDeriv_add`. -/
theorem partialDeriv_pi_add {D : ℕ} (μ : Fin D) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (f + g) x = partialDeriv μ f x + partialDeriv μ g x :=
  partialDeriv_add μ hf hg

/-- Subtraction rule for `partialDeriv` on functions differentiable at `x`. -/
theorem partialDeriv_sub {D : ℕ} (μ : Fin D) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  simp [partialDeriv_apply, fderiv_fun_sub hf hg]

/-- Function-difference spelling of `partialDeriv_sub`. -/
theorem partialDeriv_pi_sub {D : ℕ} (μ : Fin D) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (f - g) x = partialDeriv μ f x - partialDeriv μ g x :=
  partialDeriv_sub μ hf hg

/-- Finite-sum linearity of `partialDeriv`. -/
theorem partialDeriv_sum {D : ℕ} {ι : Type*} (μ : Fin D) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, partialDeriv μ (f i) x := by
  simp [partialDeriv_apply, fderiv_fun_sum hf]

/-- Leibniz product rule for `partialDeriv`. -/
theorem partialDeriv_mul {D : ℕ} (μ : Fin D) {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y ↦ f y * g y) x =
      partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
  change fderiv ℝ (f * g) x (EuclideanSpace.single μ 1) = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_apply]
  ring

private theorem differentiableAt_finset_prod_real {D : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Leibniz rule for `partialDeriv` of a finite product of differentiable functions. -/
theorem partialDeriv_finset_prod {D : ℕ} {ι : Type*} [DecidableEq ι] (μ : Fin D) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialDeriv μ (fun y ↦ ∏ i ∈ s, f i y) x =
      ∑ i ∈ s, partialDeriv μ (f i) x * ∏ j ∈ s.erase i, f j x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableAt ℝ (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_diff : DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x :=
      differentiableAt_finset_prod_real s hfs
    have hcongr : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y
      exact Finset.prod_insert ha
    rw [hcongr, partialDeriv_mul μ hfa hprod_diff, ih hfs, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm))]
    ring

/-- Taking a coordinate partial derivative lowers `ContDiff` regularity by one order. -/
theorem contDiff_partialDeriv {D : ℕ} {k : WithTop ℕ∞} (μ : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (k + 1) f) :
    ContDiff ℝ k (partialDeriv μ f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

/-- Taking a coordinate partial derivative preserves `C^∞` smoothness. -/
theorem contDiff_top_partialDeriv {D : ℕ} (μ : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialDeriv μ f) :=
  contDiff_partialDeriv μ (by simpa using hf)

/-- Taking a coordinate partial derivative preserves continuity of `C^1` functions. -/
theorem continuous_partialDeriv {D : ℕ} (μ : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (partialDeriv μ f) :=
  (contDiff_partialDeriv (k := (0 : ℕ∞)) μ (by simpa using hf)).continuous

/-- Coordinate partial derivatives of `C^2` functions commute (Schwarz symmetry). -/
theorem partialDeriv_comm {D : ℕ} (μ ν : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt (by simp)
  have h1 : partialDeriv μ (partialDeriv ν f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) := by
    rw [partialDeriv_apply, partialDeriv_def]
    exact TauCeti.fderiv_clm_apply_const_apply hdiff (EuclideanSpace.single ν 1)
      (EuclideanSpace.single μ 1)
  have h2 : partialDeriv ν (partialDeriv μ f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1) := by
    rw [partialDeriv_apply, partialDeriv_def]
    exact TauCeti.fderiv_clm_apply_const_apply hdiff (EuclideanSpace.single μ 1)
      (EuclideanSpace.single ν 1)
  rw [h1, h2, hsymm.eq]

/-- The support of a coordinate partial derivative is contained in the support of the function. -/
theorem tsupport_partialDeriv_subset {D : ℕ} (μ : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    tsupport (partialDeriv μ f) ⊆ tsupport f := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hpd : partialDeriv μ f x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq μ hzero, partialDeriv_zero]
  exact hx hpd

/-- Taking a coordinate partial derivative preserves compact support. -/
theorem hasCompactSupport_partialDeriv {D : ℕ} (μ : Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (partialDeriv μ f) :=
  hf.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset μ f)

/-! ### 2. Iterated Coordinate Partial Derivatives -/

/-- Iterated coordinate partial derivative `∂_{μ 0} ⋯ ∂_{μ (k - 1)} f` evaluated at `x`. -/
noncomputable def iteratedPartial {D : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin D) → (EuclideanSpace ℝ (Fin D) → ℝ) →
      EuclideanSpace ℝ (Fin D) → ℝ
  | 0, _, f, x => f x
  | _ + 1, μ, f, x => partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) f) x

/-- Zero-order iterated partial derivative is function evaluation. -/
@[simp]
theorem iteratedPartial_zero_order {D : ℕ} (μ : Fin 0 → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ f x = f x :=
  rfl

/-- Prepended iterated partial derivative `∂_ν (∂_μ f)`. -/
@[simp]
theorem iteratedPartial_cons {D k : ℕ} (ν : Fin D) (μ : Fin k → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.cons ν μ) f x = partialDeriv ν (iteratedPartial μ f) x := by
  simp [iteratedPartial]

/-- First-order iterated partial derivative is a single coordinate partial derivative. -/
@[simp]
theorem iteratedPartial_one {D : ℕ} (μ : Fin 1 → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ f x = partialDeriv (μ 0) f x :=
  rfl

/-- Appending a trailing coordinate index applies the innermost derivative first. -/
theorem iteratedPartial_snoc {D k : ℕ} (μ : Fin k → Fin D) (ν : Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.snoc μ ν) f x = iteratedPartial μ (partialDeriv ν f) x := by
  induction k generalizing x with
  | zero =>
    simp [iteratedPartial, Fin.snoc]
  | succ k ih =>
    have h0 : (Fin.snoc μ ν : Fin (k + 2) → Fin D) 0 = μ 0 := by simp [Fin.snoc]
    have htail : Fin.tail (Fin.snoc μ ν : Fin (k + 2) → Fin D) = Fin.snoc (Fin.tail μ) ν := by
      ext i
      simp only [Fin.tail, Fin.snoc, Fin.val_succ, cast_eq, Nat.add_lt_add_iff_right]
      split_ifs <;> rfl
    change partialDeriv ((Fin.snoc μ ν : Fin (k + 2) → Fin D) 0)
      (iteratedPartial (Fin.tail (Fin.snoc μ ν : Fin (k + 2) → Fin D)) f) x = _
    rw [h0, htail]
    have heq : iteratedPartial (Fin.snoc (Fin.tail μ) ν) f =
        iteratedPartial (Fin.tail μ) (partialDeriv ν f) := by
      ext y
      exact ih (Fin.tail μ) y
    rw [heq]
    rfl

/-- Concatenating two multi-indices composes iterated partial derivatives. -/
theorem iteratedPartial_append {D k l : ℕ} (μ : Fin k → Fin D) (ν : Fin l → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (Fin.append μ ν) f x = iteratedPartial μ (iteratedPartial ν f) x := by
  induction l generalizing f x with
  | zero =>
    have happ : Fin.append μ ν = μ := by
      ext i
      simp [Fin.append, Fin.addCases]
      rfl
    rw [happ]
    rfl
  | succ l ih =>
    have hsnoc : Fin.append μ ν =
        Fin.snoc (Fin.append μ (Fin.init ν)) (ν (Fin.last l)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hlast : (Fin.last (k.add l) : Fin (k + (l + 1))) = Fin.natAdd k (Fin.last l) := by
          ext; simp
        rw [Fin.snoc_last, hlast, Fin.append_right]
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · have hl : (Fin.castAdd l a).castSucc = Fin.castAdd (l + 1) a := by ext; simp
          rw [Fin.snoc_castSucc, hl, Fin.append_left, Fin.append_left]
        · have hr : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := by ext; simp
          rw [Fin.snoc_castSucc, hr, Fin.append_right, Fin.append_right]
          rfl
    rw [hsnoc, iteratedPartial_snoc, ih (Fin.init ν) (partialDeriv (ν (Fin.last l)) f) x]
    have hfun : iteratedPartial (Fin.init ν) (partialDeriv (ν (Fin.last l)) f) =
        iteratedPartial ν f := by
      ext y
      rw [← iteratedPartial_snoc, Fin.snoc_init_self]
    rw [hfun]

/-- Iterated partial derivatives depend only on the germ of `f` near `x`. -/
theorem iteratedPartial_congr_of_eventuallyEq {D k : ℕ} (μ : Fin k → Fin D)
    {f₁ f₂ : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (h : f₁ =ᶠ[𝓝 x] f₂) :
    iteratedPartial μ f₁ x = iteratedPartial μ f₂ x := by
  induction k generalizing x with
  | zero => exact h.eq_of_nhds
  | succ k ih =>
    change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) f₁) x =
      partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) f₂) x
    refine partialDeriv_congr_of_eventuallyEq (μ 0) ?_
    filter_upwards [h.eventually_nhds] with y hy
    exact ih (Fin.tail μ) hy

/-- Taking an iterated partial derivative of order `k` lowers `ContDiff` regularity by `k`. -/
theorem contDiff_iteratedPartial {D k : ℕ} {r : WithTop ℕ∞} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ (r + (k : ℕ∞)) f) :
    ContDiff ℝ r (iteratedPartial μ f) := by
  induction k generalizing r with
  | zero => simpa [iteratedPartial] using hf
  | succ k ih =>
    have hf' : ContDiff ℝ ((r + 1) + (k : ℕ∞)) f := by
      have heq : (r + 1) + (k : ℕ∞) = r + ((k + 1 : ℕ) : ℕ∞) := by
        push_cast
        ac_rfl
      rwa [heq]
    exact contDiff_partialDeriv (μ 0) (ih (Fin.tail μ) hf')

/-- Taking an iterated partial derivative preserves `C^∞` smoothness. -/
theorem contDiff_top_iteratedPartial {D k : ℕ} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedPartial μ f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact contDiff_top_partialDeriv (μ 0) (ih (Fin.tail μ))

/-- The support of an iterated partial derivative is contained in the support of `f`. -/
theorem tsupport_iteratedPartial_subset {D k : ℕ} (μ : Fin k → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    tsupport (iteratedPartial μ f) ⊆ tsupport f := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    exact (tsupport_partialDeriv_subset (μ 0) _).trans (ih (Fin.tail μ))

/-- Taking an iterated partial derivative preserves compact support. -/
theorem hasCompactSupport_iteratedPartial {D k : ℕ} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (iteratedPartial μ f) :=
  hf.of_isClosed_subset isClosed_closure (tsupport_iteratedPartial_subset μ f)

/-- Iterated partial derivative of the zero function vanishes. -/
@[simp]
theorem iteratedPartial_zero {D k : ℕ} (μ : Fin k → Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ 0 x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) 0) x = 0
    have h0 : iteratedPartial (Fin.tail μ) 0 = 0 := funext fun y ↦ ih (Fin.tail μ) y
    rw [h0, partialDeriv_zero]

/-- Iterated partial derivative of a negated function. -/
@[simp]
theorem iteratedPartial_neg {D k : ℕ} (μ : Fin k → Fin D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (-f) x = -iteratedPartial μ f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) (-f)) x = _
    have hneg : iteratedPartial (Fin.tail μ) (-f) = -iteratedPartial (Fin.tail μ) f :=
      funext fun y ↦ ih (Fin.tail μ) y
    rw [hneg, partialDeriv_neg]
    rfl

/-- Iterated partial derivative commutes unconditionally with constant scalar multiplication. -/
theorem iteratedPartial_const_mul {D k : ℕ} (μ : Fin k → Fin D) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (fun y ↦ c * f y) x = c * iteratedPartial μ f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) (fun y ↦ c * f y)) x = _
    have hmul : iteratedPartial (Fin.tail μ) (fun y ↦ c * f y) =
        fun y ↦ c * iteratedPartial (Fin.tail μ) f y :=
      funext fun y ↦ ih (Fin.tail μ) y
    rw [hmul, partialDeriv_const_mul]
    rfl

/-- Additivity of `iteratedPartial` for `C^∞` functions. -/
theorem iteratedPartial_add {D k : ℕ} (μ : Fin k → Fin D)
    {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (fun y ↦ f y + g y) x =
      iteratedPartial μ f x + iteratedPartial μ g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) (fun y ↦ f y + g y)) x = _
    have hadd : iteratedPartial (Fin.tail μ) (fun y ↦ f y + g y) =
        fun y ↦ iteratedPartial (Fin.tail μ) f y + iteratedPartial (Fin.tail μ) g y :=
      funext fun y ↦ ih (Fin.tail μ) y
    rw [hadd, partialDeriv_add (μ 0)
      ((contDiff_top_iteratedPartial (Fin.tail μ) hf).differentiable (by simp) x)
      ((contDiff_top_iteratedPartial (Fin.tail μ) hg).differentiable (by simp) x)]
    rfl

/-- Subtraction rule for `iteratedPartial` on `C^∞` functions. -/
theorem iteratedPartial_sub {D k : ℕ} (μ : Fin k → Fin D)
    {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (fun y ↦ f y - g y) x =
      iteratedPartial μ f x - iteratedPartial μ g x := by
  have h : (fun y ↦ f y - g y) = fun y ↦ f y + (-g) y := by
    ext y
    simp [sub_eq_add_neg]
  have hneg : ContDiff ℝ ∞ (-g) := hg.neg
  rw [h, iteratedPartial_add μ hf hneg x, iteratedPartial_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `iteratedPartial` on `C^∞` functions. -/
theorem iteratedPartial_sum {D k : ℕ} {ι : Type*} (μ : Fin k → Fin D) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial μ (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, iteratedPartial μ (f i) x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedPartial_zero μ x
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContDiff ℝ ∞ (f i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ s, f i y) :=
      ContDiff.sum hfs
    have hcongr : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y
      exact Finset.sum_insert ha
    rw [hcongr, iteratedPartial_add μ hfa hsum x, ih hfs x, Finset.sum_insert ha]

private theorem iteratedPartial_swap_adj {D k : ℕ} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin (k - 1)) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (μ ∘ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) f x =
      iteratedPartial μ f x := by
  induction k generalizing x with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      rcases i with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        have htail : Fin.tail (Fin.tail (μ ∘ Equiv.swap (0 : Fin (k + 2)) 1)) =
            Fin.tail (Fin.tail μ) := by
          ext j
          have hj0 : j.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
          have hj1 : j.succ.succ ≠ (1 : Fin (k + 2)) := by
            intro h
            have := congrArg Fin.val h
            simp at this
          simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
        have h0 : (μ ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0 = μ 1 := by simp
        have h1 : Fin.tail (μ ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0 = μ 0 := by
          simp [Fin.tail]
        change partialDeriv ((μ ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0)
          (fun y ↦ partialDeriv (Fin.tail (μ ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0)
            (iteratedPartial (Fin.tail (Fin.tail (μ ∘ Equiv.swap (0 : Fin (k + 2)) 1))) f) y) x =
          partialDeriv (μ 0) (fun y ↦ partialDeriv (Fin.tail μ 0)
            (iteratedPartial (Fin.tail (Fin.tail μ)) f) y) x
        rw [h0, h1, htail]
        exact partialDeriv_comm (μ 1) (μ 0)
          ((contDiff_top_iteratedPartial (Fin.tail (Fin.tail μ)) hf).contDiffAt.of_le (by simp))
      | succ idx =>
        have h0 : (μ ∘ Equiv.swap ⟨idx + 1, by omega⟩ ⟨idx + 2, by omega⟩) 0 = μ 0 := by
          have hne1 : (0 : Fin (k + 2)) ≠ ⟨idx + 1, by omega⟩ := by simp [Fin.ext_iff]
          have hne2 : (0 : Fin (k + 2)) ≠ ⟨idx + 2, by omega⟩ := by simp [Fin.ext_iff]
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have htail : Fin.tail (μ ∘ Equiv.swap ⟨idx + 1, by omega⟩ ⟨idx + 2, by omega⟩) =
            Fin.tail μ ∘ Equiv.swap ⟨idx, by omega⟩ ⟨idx + 1, by omega⟩ := by
          ext j
          simp only [Fin.tail, Function.comp_apply]
          by_cases h1 : j = ⟨idx, by omega⟩
          · rw [h1]
            have h1' : (⟨idx, by omega⟩ : Fin (k + 1)).succ = ⟨idx + 1, by omega⟩ := rfl
            rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_left]
            rfl
          · by_cases h2 : j = ⟨idx + 1, by omega⟩
            · rw [h2]
              have h2' : (⟨idx + 1, by omega⟩ : Fin (k + 1)).succ = ⟨idx + 2, by omega⟩ := rfl
              rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right]
              rfl
            · have h1' : j.succ ≠ ⟨idx + 1, by omega⟩ := fun h ↦ h1 (Fin.ext (by
                have := congrArg Fin.val h; simpa using this))
              have h2' : j.succ ≠ ⟨idx + 2, by omega⟩ := fun h ↦ h2 (Fin.ext (by
                have := congrArg Fin.val h; simpa using this))
              rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
        let sw : Equiv.Perm (Fin (k + 2)) := Equiv.swap ⟨idx + 1, by omega⟩ ⟨idx + 2, by omega⟩
        change partialDeriv ((μ ∘ sw) 0) (iteratedPartial (Fin.tail (μ ∘ sw)) f) x =
          partialDeriv (μ 0) (iteratedPartial (Fin.tail μ) f) x
        rw [show (μ ∘ sw) 0 = μ 0 from h0,
          show Fin.tail (μ ∘ sw) = Fin.tail μ ∘ Equiv.swap ⟨idx, by omega⟩ ⟨idx + 1, by omega⟩
            from htail]
        have hfun : iteratedPartial
            (Fin.tail μ ∘ Equiv.swap ⟨idx, by omega⟩ ⟨idx + 1, by omega⟩) f =
            iteratedPartial (Fin.tail μ) f := by
          ext y
          exact ih (Fin.tail μ) ⟨idx, by omega⟩ y
        rw [hfun]

private theorem iteratedPartial_swap_lt {D k : ℕ} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : Fin k} (hab : a < b) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (μ ∘ Equiv.swap a b) f x = iteratedPartial μ f x := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  induction d generalizing a b μ with
  | zero =>
    have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
    rw [hb]
    exact iteratedPartial_swap_adj μ hf ⟨a.1, by omega⟩ x
  | succ d ih =>
    let m : Fin k := ⟨a.1 + 1, by omega⟩
    have hm_lt : m < b := by
      change a.1 + 1 < b.1
      omega
    have ham : a ≠ m := by
      intro h
      have := congrArg Fin.val h
      simp [m] at this
    have hmb : m ≠ b := ne_of_lt hm_lt
    have hab' : a ≠ b := ne_of_lt hab
    have hcomp : Equiv.swap a b =
        (Equiv.swap a m * Equiv.swap m b) * Equiv.swap a m := by
      ext j
      by_cases hja : j = a
      · rw [hja]
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hab'.symm hmb.symm]
      · by_cases hjb : j = b
        · rw [hjb]
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hab'.symm hmb.symm]
        · by_cases hjm : j = m
          · rw [hjm]
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne ham.symm hmb, Equiv.swap_apply_of_ne_of_ne ham hab']
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hja hjb,
              Equiv.swap_apply_of_ne_of_ne hja hjm, Equiv.swap_apply_of_ne_of_ne hjm hjb]
    have h1 : μ ∘ Equiv.swap a b =
        (((μ ∘ Equiv.swap a m) ∘ Equiv.swap m b) ∘ Equiv.swap a m) := by
      rw [hcomp]
      rfl
    rw [h1]
    have hstep1 := iteratedPartial_swap_adj ((μ ∘ Equiv.swap a m) ∘ Equiv.swap m b) hf
      ⟨a.1, by omega⟩ x
    have hstep2 := ih (μ ∘ Equiv.swap a m) hm_lt (by simp [m]; omega)
    have hstep3 := iteratedPartial_swap_adj μ hf ⟨a.1, by omega⟩ x
    exact hstep1.trans (hstep2.trans hstep3)

private theorem iteratedPartial_swap {D k : ℕ} (μ : Fin k → Fin D)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b : Fin k) (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (μ ∘ Equiv.swap a b) f x = iteratedPartial μ f x := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact iteratedPartial_swap_lt μ hf h x
  · simp
  · rw [Equiv.swap_comm]
    exact iteratedPartial_swap_lt μ hf h x

/-- Iterated partial derivatives of `C^∞` functions are invariant under arbitrary permutations of
the differentiation indices. -/
theorem iteratedPartial_comp_perm {D k : ℕ} (μ : Fin k → Fin D) (σ : Equiv.Perm (Fin k))
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin D)) :
    iteratedPartial (μ ∘ σ) f x = iteratedPartial μ f x := by
  induction σ using Equiv.Perm.swap_induction_on generalizing μ with
  | one => rfl
  | swap_mul τ a b _ ih =>
    have hcomp : μ ∘ (Equiv.swap a b * τ) = (μ ∘ Equiv.swap a b) ∘ τ := rfl
    rw [hcomp, ih (μ ∘ Equiv.swap a b), iteratedPartial_swap μ hf a b x]

/-! ### 3. Spacetime Divergence -/

/-- Coordinate divergence `∑ μ, ∂_μ (V μ) x` of a vector field on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def spacetimeDiv {D : ℕ}
    (V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ μ : Fin D, partialDeriv μ (V μ) x

/-- Function-level unfolding equation for `spacetimeDiv`. -/
theorem spacetimeDiv_def {D : ℕ} (V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ) :
    spacetimeDiv V = fun x ↦ ∑ μ : Fin D, partialDeriv μ (V μ) x :=
  rfl

/-- Pointwise evaluation equation for `spacetimeDiv`. -/
theorem spacetimeDiv_apply {D : ℕ} (V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv V x = ∑ μ : Fin D, partialDeriv μ (V μ) x :=
  rfl

/-- Divergence of the zero vector field vanishes. -/
@[simp]
theorem spacetimeDiv_zero {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun _ : Fin D ↦ (0 : EuclideanSpace ℝ (Fin D) → ℝ)) x = 0 := by
  simp [spacetimeDiv_apply]

/-- Divergence of a negated vector field. -/
@[simp]
theorem spacetimeDiv_neg {D : ℕ} (V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    spacetimeDiv (fun μ y ↦ -V μ y) x = -spacetimeDiv V x := by
  simp [spacetimeDiv_apply, Finset.sum_neg_distrib]

/-- Divergence is additive on vector fields differentiable at `x`. -/
theorem spacetimeDiv_add {D : ℕ} {V W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hV : ∀ μ, DifferentiableAt ℝ (V μ) x) (hW : ∀ μ, DifferentiableAt ℝ (W μ) x) :
    spacetimeDiv (fun μ y ↦ V μ y + W μ y) x = spacetimeDiv V x + spacetimeDiv W x := by
  simp only [spacetimeDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ partialDeriv_add μ (hV μ) (hW μ)

/-- Divergence preserves subtraction on vector fields differentiable at `x`. -/
theorem spacetimeDiv_sub {D : ℕ} {V W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)}
    (hV : ∀ μ, DifferentiableAt ℝ (V μ) x) (hW : ∀ μ, DifferentiableAt ℝ (W μ) x) :
    spacetimeDiv (fun μ y ↦ V μ y - W μ y) x = spacetimeDiv V x - spacetimeDiv W x := by
  simp only [spacetimeDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ partialDeriv_sub μ (hV μ) (hW μ)

/-- Divergence of a `C^∞` vector field is `C^∞`. -/
theorem contDiff_top_spacetimeDiv {D : ℕ} {V : Fin D → EuclideanSpace ℝ (Fin D) → ℝ}
    (hV : ∀ μ, ContDiff ℝ ∞ (V μ)) :
    ContDiff ℝ ∞ (spacetimeDiv V) :=
  ContDiff.sum fun μ _ ↦ contDiff_top_partialDeriv μ (hV μ)

end Papers.arxiv_2508_10540
