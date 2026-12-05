module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divyansh Agrawal, Nisha Singhal, "𝑑-plane
   transform: Unique and non-unique continuation", arXiv:2502.07249,
   https://arxiv.org/abs/2502.07249, DOI: https://doi.org/10.1090/proc/17262. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multi-Index Differential Operators and Riesz Kernel Derivatives

Formalizes the multi-index partial differential operators, infinite-order vanishing predicate, and
Riesz potential kernel derivative identities from Section 2.1 and Section 4.2 (specifically the
monomial representation lemma and polynomial representation corollary `\label{poly}`) of
Divyansh Agrawal and Nisha Singhal, *d-plane transform: unique and non-unique continuation*
(`arXiv:2502.07249`), under standard Lean axioms.

## Main Definitions and Results

* `coordPartialDeriv` and `multiPartialDeriv`: Coordinate and multi-index partial derivatives on
  `EuclideanSpace ℝ (Fin n)`, together with Schwarz commutativity (`coordPartialDeriv_comm`).
* `VanishesToInfiniteOrderAt`: Vanishing of all multi-index derivatives at a point, and
  `VanishesToInfiniteOrderAt.of_eqOn_nhds` for functions vanishing on an open neighborhood.
* `applyMultiPDO`: Constant-coefficient partial differential operator induced by
  `P : MvPolynomial (Fin n) ℝ`, with linearity and annihilation of functions vanishing to infinite
  order (`applyMultiPDO_eq_zero_of_vanishesToInfiniteOrderAt`).
* `rieszKernel`: The Riesz potential kernel `‖x‖ ^ (-(n - d))`, smoothness on `{0}ᶜ`
  (`contDiffOn_rieszKernel`), coordinate derivative formula, and Laplacian identity.
* `exists_multiPDO_rieszKernel_monomial`: For odd `0 < d < n`, every homogeneous monomial times
  `‖x‖ ^ (-(2 * m + 2 * k + n - d))` is realized on `{0}ᶜ` by a constant-coefficient differential
  operator applied to `rieszKernel n d`.
* `exists_multiPDO_rieszKernel_mvPolynomial`: For `2 ≤ n` and odd `0 < d < n`, every term
  `p(x / ‖x‖ ^ 2) * ‖x‖ ^ (-(n - d))` is realized on `{0}ᶜ` by a constant-coefficient differential
  operator applied to `rieszKernel n d`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07249

open scoped BigOperators

section PartialDerivatives

/-- The `i`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
noncomputable def coordPartialDeriv {n : ℕ} (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Defining equation for `coordPartialDeriv`. -/
@[simp, grind =]
theorem coordPartialDeriv_apply {n : ℕ} (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) :=
  rfl

/-- Coordinate partial derivatives of the zero function vanish identically. -/
@[simp]
theorem coordPartialDeriv_zero {n : ℕ} (i : Fin n) :
    coordPartialDeriv i (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  ext x
  simp [coordPartialDeriv]

/-- Coordinate partial derivatives of a constant function vanish identically. -/
@[simp]
theorem coordPartialDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) :
    coordPartialDeriv i (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 := by
  ext x
  simp [coordPartialDeriv]

/-- Coordinate partial derivative of a sum at a point of differentiability. -/
theorem coordPartialDeriv_add_at {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (f + g) x = coordPartialDeriv i f x + coordPartialDeriv i g x := by
  simp [coordPartialDeriv, fderiv_add hf hg]

/-- Coordinate partial derivative of a scalar multiple at a point of differentiability. -/
theorem coordPartialDeriv_smul_at {n : ℕ} (i : Fin n) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    coordPartialDeriv i (c • f) x = c * coordPartialDeriv i f x := by
  simp [coordPartialDeriv, fderiv_const_smul hf]

/-- Coordinate partial derivative of a product at a point of differentiability. -/
theorem coordPartialDeriv_mul_at {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y * g y) x =
      coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x := by
  have hmul : (fun y ↦ f y * g y) = f * g := rfl
  rw [hmul, coordPartialDeriv_apply, fderiv_mul hf hg]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coordPartialDeriv_apply]
  ring

/-- Coordinate partial derivatives depend only on the local germ of `f` near `x`. -/
theorem coordPartialDeriv_congr_of_eventuallyEq {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[nhds x] g) :
    coordPartialDeriv i f x = coordPartialDeriv i g x := by
  simp [coordPartialDeriv, h.fderiv_eq]

/-- If `f` vanishes in a neighborhood of `x`, its coordinate partial derivative at `x` is zero. -/
theorem coordPartialDeriv_eq_zero_of_eventuallyEq_zero {n : ℕ} (i : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[nhds x] 0) :
    coordPartialDeriv i f x = 0 := by
  rw [coordPartialDeriv_congr_of_eventuallyEq i h, coordPartialDeriv_zero, Pi.zero_apply]

/-- Smoothness on an open set is preserved under `coordPartialDeriv`. -/
theorem contDiffOn_coordPartialDeriv {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (i : Fin n) :
    ContDiffOn ℝ ⊤ (coordPartialDeriv i f) s := by
  intro x hx
  have hAt : ContDiffAt ℝ ⊤ f x := (hf x hx).contDiffAt (hs.mem_nhds hx)
  exact ((hAt.fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const).contDiffWithinAt

/-- Smoothness of iterated coordinate partial derivatives on an open set. -/
theorem contDiffOn_iterate_coordPartialDeriv {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (i : Fin n) (k : ℕ) :
    ContDiffOn ℝ ⊤ ((coordPartialDeriv i)^[k] f) s := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_coordPartialDeriv hs ih i

/-- Schwarz's theorem: coordinate partial derivatives commute for `C^2` functions. -/
theorem coordPartialDeriv_comm {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      coordPartialDeriv j (coordPartialDeriv i f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : coordPartialDeriv i (coordPartialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : coordPartialDeriv j (coordPartialDeriv i f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Iterated coordinate partial derivatives commute on an open set for smooth functions. -/
theorem coordPartialDeriv_iterate_comm_on {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (j i : Fin n) (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    coordPartialDeriv j ((coordPartialDeriv i)^[k] f) x =
      (coordPartialDeriv i)^[k] (coordPartialDeriv j f) x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [ih (contDiffOn_coordPartialDeriv hs hf i)]
    have hcomm : Set.EqOn (coordPartialDeriv j (coordPartialDeriv i f))
        (coordPartialDeriv i (coordPartialDeriv j f)) s := by
      intro y hy
      exact coordPartialDeriv_comm
        (((hf y hy).contDiffAt (hs.mem_nhds hy)).of_le (by simp)) j i
    clear ih
    induction k generalizing x with
    | zero => exact hcomm hx
    | succ k ihk =>
      simp only [Function.iterate_succ_apply']
      exact coordPartialDeriv_congr_of_eventuallyEq i
        (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) (fun y hy ↦ ihk hy))

/-- Multi-index partial derivative `∂^α f` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def multiPartialDeriv {n : ℕ} (α : Fin n →₀ ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (List.finRange n).foldl (fun g i ↦ (coordPartialDeriv i)^[α i] g) f

/-- Multi-index partial derivative of order `0` is the identity. -/
@[simp]
theorem multiPartialDeriv_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiPartialDeriv (0 : Fin n →₀ ℕ) f = f := by
  rw [multiPartialDeriv]
  have h : ∀ (l : List (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      l.foldl (fun h i ↦ (coordPartialDeriv i)^[(0 : Fin n →₀ ℕ) i] h) g = g := by
    intro l g
    induction l generalizing g with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons, Finsupp.coe_zero, Pi.zero_apply, Function.iterate_zero, id_eq]
      exact ih g
  exact h (List.finRange n) f

/-- Smoothness on an open set is preserved under `multiPartialDeriv`. -/
theorem contDiffOn_multiPartialDeriv {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (α : Fin n →₀ ℕ) :
    ContDiffOn ℝ ⊤ (multiPartialDeriv α f) s := by
  rw [multiPartialDeriv]
  have h : ∀ (l : List (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiffOn ℝ ⊤ g s →
      ContDiffOn ℝ ⊤ (l.foldl (fun h i ↦ (coordPartialDeriv i)^[α i] h) g) s := by
    intro l g hg
    induction l generalizing g with
    | nil => exact hg
    | cons a l ih =>
      simp only [List.foldl_cons]
      exact ih _ (contDiffOn_iterate_coordPartialDeriv hs hg a (α a))
  exact h (List.finRange n) f hf

/-- Adding a single unit multi-index `Finsupp.single j 1` differentiates in coordinate `j`. -/
theorem multiPartialDeriv_add_single_on {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (α : Fin n →₀ ℕ) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    multiPartialDeriv (α + Finsupp.single j 1) f x =
      coordPartialDeriv j (multiPartialDeriv α f) x := by
  rw [multiPartialDeriv, multiPartialDeriv]
  have hfold : ∀ (l : List (Fin n)) (g : EuclideanSpace ℝ (Fin n) → ℝ),
      ContDiffOn ℝ ⊤ g s → l.Nodup →
      l.foldl (fun h i ↦ (coordPartialDeriv i)^[(α + Finsupp.single j 1 : Fin n →₀ ℕ) i] h) g x =
        (if j ∈ l then coordPartialDeriv j else id)
          (l.foldl (fun h i ↦ (coordPartialDeriv i)^[α i] h) g) x := by
    intro l g hg hnd
    induction l generalizing g with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hja : j = a
      · subst hja
        have hexp : (α + Finsupp.single j 1 : Fin n →₀ ℕ) j = α j + 1 := by simp
        rw [hexp, Function.iterate_succ_apply']
        have hg1 : ContDiffOn ℝ ⊤ (coordPartialDeriv j ((coordPartialDeriv j)^[α j] g)) s :=
          contDiffOn_coordPartialDeriv hs (contDiffOn_iterate_coordPartialDeriv hs hg j (α j)) j
        rw [ih _ hg1 hnd.2]
        simp only [hnd.1, ↓reduceIte, id_eq, true_or]
        have hstep : ∀ (m : List (Fin n)) (u v : EuclideanSpace ℝ (Fin n) → ℝ),
            j ∉ m → ContDiffOn ℝ ⊤ u s → ContDiffOn ℝ ⊤ v s →
            (∀ y ∈ s, u y = coordPartialDeriv j v y) → ∀ y ∈ s,
              m.foldl (fun h i ↦ (coordPartialDeriv i)^[α i] h) u y =
                coordPartialDeriv j (m.foldl (fun h i ↦ (coordPartialDeriv i)^[α i] h) v) y := by
          intro m u v hjm hu hv huv y hy
          induction m generalizing u v y with
          | nil => exact huv y hy
          | cons b m ihm =>
            rw [List.mem_cons, not_or] at hjm
            simp only [List.foldl_cons]
            refine ihm _ _ hjm.2 (contDiffOn_iterate_coordPartialDeriv hs hu b (α b))
              (contDiffOn_iterate_coordPartialDeriv hs hv b (α b)) (fun z hz ↦ ?_) y hy
            have heq_on : Set.EqOn ((coordPartialDeriv b)^[α b] u)
                ((coordPartialDeriv b)^[α b] (coordPartialDeriv j v)) s := by
              clear ihm
              induction α b with
              | zero => exact fun w hw ↦ huv w hw
              | succ k ihk =>
                intro w hw
                simp only [Function.iterate_succ_apply']
                exact coordPartialDeriv_congr_of_eventuallyEq b
                  (Filter.eventuallyEq_of_mem (hs.mem_nhds hw) ihk)
            rw [heq_on hz, coordPartialDeriv_iterate_comm_on hs hv j b (α b) hz]
        exact hstep l _ _ hnd.1 hg1 (contDiffOn_iterate_coordPartialDeriv hs hg j (α j))
          (fun _ _ ↦ rfl) x hx
      · have hexpa : (α + Finsupp.single j 1 : Fin n →₀ ℕ) a = α a := by
          simp [hja]
        rw [hexpa, ih _ (contDiffOn_iterate_coordPartialDeriv hs hg a (α a)) hnd.2]
        simp [hja]
  rw [hfold (List.finRange n) f hf (List.nodup_finRange n)]
  simp

/-- A function `g` vanishes to infinite order at `x₀` if all multi-index partial derivatives
`multiPartialDeriv α g x₀` equal zero. -/
def VanishesToInfiniteOrderAt {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ α : Fin n →₀ ℕ, multiPartialDeriv α g x₀ = 0

/-- If `g` vanishes identically in a neighborhood of `x₀`, then `g` vanishes to infinite order
at `x₀`. -/
theorem VanishesToInfiniteOrderAt.of_eventuallyEq_zero {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : g =ᶠ[nhds x₀] 0) :
    VanishesToInfiniteOrderAt g x₀ := by
  intro α
  rw [multiPartialDeriv]
  have h : ∀ (l : List (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      u =ᶠ[nhds x₀] 0 →
      l.foldl (fun h i ↦ (coordPartialDeriv i)^[α i] h) u =ᶠ[nhds x₀] 0 := by
    intro l u hu
    induction l generalizing u with
    | nil => exact hu
    | cons a l ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_
      induction α a with
      | zero => exact hu
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        filter_upwards [ihk.eventuallyEq_nhds] with y hy
        exact coordPartialDeriv_eq_zero_of_eventuallyEq_zero a hy
  exact (h (List.finRange n) g hg).eq_of_nhds

/-- If `g` vanishes on an open set `U` containing `x₀`, then `g` vanishes to infinite order at
`x₀`. -/
theorem VanishesToInfiniteOrderAt.of_eqOn_nhds {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ U) (hg : ∀ x ∈ U, g x = 0) :
    VanishesToInfiniteOrderAt g x₀ :=
  VanishesToInfiniteOrderAt.of_eventuallyEq_zero (Filter.eventuallyEq_of_mem (hU.mem_nhds hx₀) hg)

/-- Constant-coefficient partial differential operator `P(∂)` acting on `g`. -/
noncomputable def applyMultiPDO {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  ∑ α ∈ P.support, P.coeff α • multiPartialDeriv α g

/-- Pointwise evaluation formula for `applyMultiPDO`. -/
@[simp, grind =]
theorem applyMultiPDO_apply {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    applyMultiPDO P g x = ∑ α ∈ P.support, P.coeff α * multiPartialDeriv α g x := by
  simp [applyMultiPDO, Finset.sum_apply]

/-- Applying the zero differential operator yields the zero function. -/
@[simp]
theorem applyMultiPDO_zero {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (0 : MvPolynomial (Fin n) ℝ) g = 0 := by
  simp [applyMultiPDO]

/-- Applying a monomial differential operator scales `multiPartialDeriv α g`. -/
theorem applyMultiPDO_monomial {n : ℕ} (α : Fin n →₀ ℕ) (c : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (MvPolynomial.monomial α c) g = c • multiPartialDeriv α g := by
  by_cases hc : c = 0
  · subst hc
    simp
  · ext x
    simp [applyMultiPDO, MvPolynomial.support_monomial, hc]

/-- `applyMultiPDO` is additive in the polynomial symbol. -/
theorem applyMultiPDO_add {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (P + Q) g = applyMultiPDO P g + applyMultiPDO Q g := by
  ext x
  simp only [applyMultiPDO_apply, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    add_mul]
  have hP : ∑ α ∈ P.support, P.coeff α * multiPartialDeriv α g x =
      ∑ α ∈ P.support ∪ Q.support, P.coeff α * multiPartialDeriv α g x := by
    refine Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ ?_
    rw [MvPolynomial.notMem_support_iff] at hα
    simp [hα]
  have hQ : ∑ α ∈ Q.support, Q.coeff α * multiPartialDeriv α g x =
      ∑ α ∈ P.support ∪ Q.support, Q.coeff α * multiPartialDeriv α g x := by
    refine Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ ?_
    rw [MvPolynomial.notMem_support_iff] at hα
    simp [hα]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_subset MvPolynomial.support_add fun α _ hα ↦ ?_
  rw [MvPolynomial.notMem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hα
  simp [hα, ← add_mul]

/-- `applyMultiPDO` is homogeneous under scalar multiplication in the polynomial symbol. -/
theorem applyMultiPDO_smul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (c • P) g = c • applyMultiPDO P g := by
  by_cases hc : c = 0
  · subst hc
    simp
  · ext x
    simp only [applyMultiPDO_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul, mul_assoc,
      ← Finset.mul_sum]
    refine congrArg (c * ·) (Finset.sum_subset MvPolynomial.support_smul ?_)
    intro α _ hα
    rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hα
    have hP : P.coeff α = 0 := (mul_eq_zero.mp hα).resolve_left hc
    simp [hP]

/-- `applyMultiPDO` commutes with negation of the polynomial symbol. -/
theorem applyMultiPDO_neg {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (-P) g = -applyMultiPDO P g := by
  have h : -P = (-1 : ℝ) • P := by simp
  rw [h, applyMultiPDO_smul]
  ext x
  simp

/-- `applyMultiPDO` is subtractive in the polynomial symbol. -/
theorem applyMultiPDO_sub {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (P - Q) g = applyMultiPDO P g - applyMultiPDO Q g := by
  rw [sub_eq_add_neg, applyMultiPDO_add, applyMultiPDO_neg, sub_eq_add_neg]

/-- Multiplying a polynomial symbol by a constant `MvPolynomial.C c` scales `applyMultiPDO`. -/
theorem applyMultiPDO_C_mul {n : ℕ} (c : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    applyMultiPDO (MvPolynomial.C c * P) g = c • applyMultiPDO P g := by
  have h : (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) * P = c • P := MvPolynomial.C_mul'
  rw [h, applyMultiPDO_smul]

/-- Smoothness on an open set is preserved under `applyMultiPDO`. -/
theorem contDiffOn_applyMultiPDO {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ ⊤ g s) (P : MvPolynomial (Fin n) ℝ) :
    ContDiffOn ℝ ⊤ (applyMultiPDO P g) s := by
  rw [applyMultiPDO]
  induction P.support using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact contDiffOn_const
  | insert a F ha ih =>
    rw [Finset.sum_insert ha]
    exact (contDiffOn_const.smul (contDiffOn_multiPartialDeriv hs hg a)).add ih

/-- Multiplying a differential operator symbol by `MvPolynomial.X j` applies `coordPartialDeriv j`
on an open set where `g` is smooth. -/
theorem applyMultiPDO_X_mul_on {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ ⊤ g s) (j : Fin n) (P : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    applyMultiPDO (MvPolynomial.X j * P) g x =
      coordPartialDeriv j (applyMultiPDO P g) x := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    have hX1 : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (Finsupp.single j 1) 1 := by
      simpa using (MvPolynomial.X_pow_eq_monomial (R := ℝ) (n := j) (e := 1))
    have hX : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) * MvPolynomial.monomial α c =
        MvPolynomial.monomial (α + Finsupp.single j 1) c := by
      rw [hX1, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hX, applyMultiPDO_monomial, applyMultiPDO_monomial]
    change c * multiPartialDeriv (α + Finsupp.single j 1) g x =
      coordPartialDeriv j (c • multiPartialDeriv α g) x
    have hd : DifferentiableAt ℝ (multiPartialDeriv α g) x :=
      ((contDiffOn_multiPartialDeriv hs hg α).differentiableOn (by simp) x hx).differentiableAt
        (hs.mem_nhds hx)
    rw [coordPartialDeriv_smul_at j c hd, multiPartialDeriv_add_single_on hs hg α j hx]
  | add P Q ihP ihQ =>
    rw [mul_add, applyMultiPDO_add, applyMultiPDO_add, Pi.add_apply, ihP, ihQ]
    have hdP : DifferentiableAt ℝ (applyMultiPDO P g) x :=
      ((contDiffOn_applyMultiPDO hs hg P).differentiableOn (by simp) x hx).differentiableAt
        (hs.mem_nhds hx)
    have hdQ : DifferentiableAt ℝ (applyMultiPDO Q g) x :=
      ((contDiffOn_applyMultiPDO hs hg Q).differentiableOn (by simp) x hx).differentiableAt
        (hs.mem_nhds hx)
    rw [coordPartialDeriv_add_at j hdP hdQ]

/-- Any constant-coefficient partial differential operator annihilates a function at a point
where it vanishes to infinite order. -/
theorem applyMultiPDO_eq_zero_of_vanishesToInfiniteOrderAt {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hg : VanishesToInfiniteOrderAt g x₀) :
    applyMultiPDO P g x₀ = 0 := by
  simp [applyMultiPDO_apply, hg _]

end PartialDerivatives

section RieszKernel

/-- The Riesz potential kernel `‖x‖ ^ (-(n - d))` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rieszKernel (n d : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-((n : ℝ) - (d : ℝ)))

/-- Defining equation for `rieszKernel`. -/
@[simp, grind =]
theorem rieszKernel_apply (n d : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n d x = ‖x‖ ^ (-((n : ℝ) - (d : ℝ))) :=
  rfl

/-- Real powers of the Euclidean norm `‖x‖ ^ s` are smooth away from the origin. -/
theorem contDiffOn_norm_rpow {n : ℕ} (s : ℝ) :
    ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s) {0}ᶜ := by
  have heq : Set.EqOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ s)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ (s / 2)) {0}ᶜ := by
    intro x _
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  refine ContDiffOn.congr ?_ heq
  intro x hx
  have hsq_pos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsq_cd : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x := by
    have hsq_sum : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, y k ^ 2 := by
      ext y
      exact EuclideanSpace.real_norm_sq_eq y
    rw [hsq_sum]
    refine (ContDiff.sum fun k _ ↦ ?_).contDiffAt
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    exact proj.contDiff.pow 2
  exact (hsq_cd.rpow contDiffAt_const hsq_pos).contDiffWithinAt

/-- The Riesz kernel `rieszKernel n d` is smooth on `{0}ᶜ`. -/
theorem contDiffOn_rieszKernel (n d : ℕ) :
    ContDiffOn ℝ ⊤ (rieszKernel n d) {0}ᶜ :=
  contDiffOn_norm_rpow (-((n : ℝ) - (d : ℝ)))

/-- Coordinate partial derivative of a single coordinate projection. -/
theorem coordPartialDeriv_apply_coord {n : ℕ} (j k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) x =
      if j = k then 1 else 0 := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) proj x := proj.hasFDerivAt
  simp only [coordPartialDeriv_apply, hd.fderiv]
  change (EuclideanSpace.single j (1 : ℝ)).ofLp k = if j = k then 1 else 0
  simp [eq_comm]

/-- Coordinate partial derivative of `‖x‖ ^ s` for `x ≠ 0`. -/
theorem coordPartialDeriv_norm_rpow {n : ℕ} (s : ℝ) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) x =
      s * x j * ‖x‖ ^ (s - 2) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) =ᶠ[nhds x]
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ (s / 2)) := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]
    congr 1
    push_cast
    ring
  rw [coordPartialDeriv_congr_of_eventuallyEq j heq]
  have hsq_pos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsq_sum : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, y k ^ 2 := by
    ext y
    exact EuclideanSpace.real_norm_sq_eq y
  have hd_term : ∀ k : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y k ^ 2)
      ((2 * x k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro k
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
    have hsqk : (fun y : EuclideanSpace ℝ (Fin n) ↦ y k ^ 2) = fun y ↦ proj y * proj y := by
      ext y
      exact sq (y k)
    rw [hsqk]
    have h1 := proj.hasFDerivAt (x := x).mul (proj.hasFDerivAt (x := x))
    have hderiv_eq : ((2 * x k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) =
        proj x • proj + proj x • proj := by
      ext v
      dsimp only [proj]
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      change 2 * x.ofLp k * (EuclideanSpace.proj k) v =
        x.ofLp k * (EuclideanSpace.proj k) v + x.ofLp k * (EuclideanSpace.proj k) v
      ring
    rw [hderiv_eq]
    exact h1
  have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (∑ k : Fin n, (2 * x k) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    rw [hsq_sum]
    exact HasFDerivAt.fun_sum fun k _ ↦ hd_term k
  have hd_rpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ (s / 2))
      (((s / 2) * (‖x‖ ^ 2) ^ (s / 2 - 1)) •
        (∑ k : Fin n, (2 * x k) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x :=
    hd_sq.rpow_const (Or.inl hsq_pos)
  simp only [coordPartialDeriv_apply, hd_rpow.fderiv, FunLike.coe_smul, Pi.smul_apply,
    sum_apply, smul_eq_mul]
  have hsum_eval : ∑ k : Fin n, 2 * x k *
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single j 1) = 2 * x j := by
    have hcoord : ∀ k : Fin n,
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single j 1) = if k = j then 1 else 0 := by
      intro k
      change (EuclideanSpace.single j (1 : ℝ)).ofLp k = if k = j then 1 else 0
      simp
    simp [hcoord]
  rw [hsum_eval]
  have hpow : (‖x‖ ^ 2) ^ (s / 2 - 1) = ‖x‖ ^ (s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  rw [hpow]
  ring

/-- Differentiability of a finite product of coordinate functions. -/
private theorem differentiableAt_finProd {n m : ℕ} (i : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ r : Fin m, y (i r)) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ r : Fin (m + 1), y (i r)) =
        fun y ↦ y (i 0) * ∏ r : Fin m, y (i r.succ) := by
      ext y
      exact Fin.prod_univ_succ (fun r ↦ y (i r))
    rw [hfun]
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (i 0)
    have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y (i 0)) x :=
      proj.differentiableAt
    exact hd0.mul (ih (i ∘ Fin.succ))

/-- Coordinate partial derivative of a finite product of coordinates. -/
theorem coordPartialDeriv_finProd {n m : ℕ} (j : Fin n) (i : Fin m → Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ r : Fin m, y (i r)) x =
      ∑ r : Fin m, if j = i r then ∏ s ∈ Finset.univ.erase r, x (i s) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ r : Fin (m + 1), y (i r)) =
        fun y ↦ y (i 0) * ∏ r : Fin m, y ((i ∘ Fin.succ) r) := by
      ext y
      exact Fin.prod_univ_succ (fun r ↦ y (i r))
    rw [hfun]
    let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (i 0)
    have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y (i 0)) x :=
      proj.differentiableAt
    rw [coordPartialDeriv_mul_at j hd0 (differentiableAt_finProd (i ∘ Fin.succ) x),
      coordPartialDeriv_apply_coord, ih (i ∘ Fin.succ), Fin.sum_univ_succ]
    congr 1
    · by_cases hj : j = i 0
      · subst hj
        simp only [↓reduceIte, one_mul, Function.comp_apply]
        have herase0 : (Finset.univ : Finset (Fin (m + 1))).erase 0 =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          ext u
          cases u using Fin.cases with
          | zero => simp
          | succ u => simp
        rw [herase0, Finset.prod_map]
        rfl
      · simp [hj]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hj : j = i r.succ
      · subst hj
        simp only [Function.comp_apply, ↓reduceIte]
        have herase : (Finset.univ : Finset (Fin (m + 1))).erase r.succ =
            insert 0 ((Finset.univ.erase r).map ⟨Fin.succ, Fin.succ_injective m⟩) := by
          ext u
          cases u using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero r).symm]
          | succ u => simp
        rw [herase, Finset.prod_insert (by simp), Finset.prod_map]
        rfl
      · simp [hj]

/-- Coordinate derivative formula for `(∏ r : Fin m, x (i r)) * ‖x‖ ^ (-(2 * m + 2 * k + n - d))`
away from the origin. -/
theorem coordPartialDeriv_monom_mul_rpow {n d m k : ℕ} (hd : d ≤ n) (j : Fin n)
    (i : Fin m → Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    coordPartialDeriv j
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          (∏ r : Fin m, y (i r)) * ‖y‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ))) x =
      -((2 * m + 2 * k + n - d : ℕ) : ℝ) * ((∏ r : Fin m, x (i r)) * x j) *
          ‖x‖ ^ (-((2 * (m + 1) + 2 * k + n - d : ℕ) : ℝ)) +
        ∑ r : Fin m, (if j = i r then
          (∏ s ∈ Finset.univ.erase r, x (i s)) *
            ‖x‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ)) else 0) := by
  have hd_rpow : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖y‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ))) x :=
    ((contDiffOn_norm_rpow _).differentiableOn (by simp) x hx).differentiableAt
      (isOpen_ne.mem_nhds hx)
  rw [coordPartialDeriv_mul_at j (differentiableAt_finProd i x) hd_rpow,
    coordPartialDeriv_finProd, coordPartialDeriv_norm_rpow _ j hx, Finset.sum_mul, add_comm]
  congr 1
  · have hexp : -((2 * m + 2 * k + n - d : ℕ) : ℝ) - 2 =
        -((2 * (m + 1) + 2 * k + n - d : ℕ) : ℝ) := by
      have hsub : 2 * (m + 1) + 2 * k + n - d = (2 * m + 2 * k + n - d) + 2 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hexp]
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp

/-- Second coordinate partial derivative of `‖x‖ ^ s` away from the origin. -/
theorem coordPartialDeriv_twice_norm_rpow {n : ℕ} (s : ℝ) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    coordPartialDeriv j (coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)) x =
      s * ‖x‖ ^ (s - 2) + s * (s - 2) * (x j) ^ 2 * ‖x‖ ^ (s - 4) := by
  have heq : coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s) =ᶠ[nhds x]
      s • ((fun y : EuclideanSpace ℝ (Fin n) ↦ y j) *
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (s - 2))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [coordPartialDeriv_norm_rpow s j hy]
    ring
  rw [coordPartialDeriv_congr_of_eventuallyEq j heq]
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd_j : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x :=
    proj.differentiableAt
  have hd_rpow : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (s - 2)) x :=
    ((contDiffOn_norm_rpow (s - 2)).differentiableOn (by simp) x hx).differentiableAt
      (isOpen_ne.mem_nhds hx)
  rw [coordPartialDeriv_smul_at j s (hd_j.mul hd_rpow)]
  have hmul : ((fun y : EuclideanSpace ℝ (Fin n) ↦ y j) *
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (s - 2))) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ y j * ‖y‖ ^ (s - 2) := rfl
  rw [hmul, coordPartialDeriv_mul_at j hd_j hd_rpow,
    coordPartialDeriv_apply_coord, coordPartialDeriv_norm_rpow (s - 2) j hx]
  simp only [↓reduceIte, one_mul]
  have hexp : s - 2 - 2 = s - 4 := by ring
  rw [hexp]
  ring

/-- Laplacian of a real power of the Euclidean norm away from the origin. -/
theorem laplacian_norm_rpow {n : ℕ} (s : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ j : Fin n, coordPartialDeriv j
        (coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)) x =
      s * ((n : ℝ) + s - 2) * ‖x‖ ^ (s - 2) := by
  simp_rw [coordPartialDeriv_twice_norm_rpow s _ hx, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_sq : ∑ j : Fin n, (x j) ^ 2 = ‖x‖ ^ 2 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    simpa [Real.rpow_two] using h.symm
  have hfactor : ∑ j : Fin n, s * (s - 2) * (x j) ^ 2 * ‖x‖ ^ (s - 4) =
      s * (s - 2) * (∑ j : Fin n, (x j) ^ 2) * ‖x‖ ^ (s - 4) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hfactor, hsum_sq]
  have hpow : ‖x‖ ^ 2 * ‖x‖ ^ (s - 4) = ‖x‖ ^ (s - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (n : ℝ) * (s * ‖x‖ ^ (s - 2)) + s * (s - 2) * ‖x‖ ^ 2 * ‖x‖ ^ (s - 4)
      = (n : ℝ) * (s * ‖x‖ ^ (s - 2)) + s * (s - 2) * (‖x‖ ^ 2 * ‖x‖ ^ (s - 4)) := by ring
    _ = (n : ℝ) * (s * ‖x‖ ^ (s - 2)) + s * (s - 2) * ‖x‖ ^ (s - 2) := by rw [hpow]
    _ = s * ((n : ℝ) + s - 2) * ‖x‖ ^ (s - 2) := by ring

/-- Laplacian formula for the Riesz potential kernel away from the origin. -/
theorem laplacian_rieszKernel (n d : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∑ j : Fin n, coordPartialDeriv j (coordPartialDeriv j (rieszKernel n d)) x =
      -((n : ℝ) - (d : ℝ)) * ((d : ℝ) - 2) * ‖x‖ ^ (-((n : ℝ) - (d : ℝ) + 2)) := by
  have h := laplacian_norm_rpow (-((n : ℝ) - (d : ℝ))) hx
  have h1 : (n : ℝ) + -((n : ℝ) - (d : ℝ)) - 2 = (d : ℝ) - 2 := by ring
  have h2 : -((n : ℝ) - (d : ℝ)) - 2 = -((n : ℝ) - (d : ℝ) + 2) := by ring
  have h3 : (rieszKernel n d) = fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y‖ ^ (-((n : ℝ) - (d : ℝ))) := rfl
  rw [h3, h, h1, h2]

/-- Applying the Laplacian polynomial `∑ j, X j ^ 2` to a smooth function on an open set. -/
theorem applyMultiPDO_laplacian_on {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ ⊤ g s) (P : MvPolynomial (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    applyMultiPDO ((∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ 2) * P) g x =
      ∑ j : Fin n, coordPartialDeriv j (coordPartialDeriv j (applyMultiPDO P g)) x := by
  rw [Finset.sum_mul]
  have hsum : ∀ (F : Finset (Fin n)) (Q : Fin n → MvPolynomial (Fin n) ℝ),
      applyMultiPDO (∑ j ∈ F, Q j) g x = ∑ j ∈ F, applyMultiPDO (Q j) g x := by
    intro F Q
    induction F using Finset.induction_on with
    | empty => simp
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, applyMultiPDO_add, Pi.add_apply, ih, Finset.sum_insert ha]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq, mul_assoc, applyMultiPDO_X_mul_on hs hg j _ hx]
  refine coordPartialDeriv_congr_of_eventuallyEq j ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact applyMultiPDO_X_mul_on hs hg j P hy

/-- Base case (`m = 0`) of the Riesz kernel monomial representation: every inverse power
`‖x‖ ^ (-(2 * k + n - d))` is realized on `{0}ᶜ` by a differential operator on `rieszKernel n d`. -/
private theorem exists_multiPDO_rieszKernel_rpow {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      applyMultiPDO P (rieszKernel n d) x = ‖x‖ ^ (-((2 * k + n - d : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨1, fun {x} _ ↦ ?_⟩
    have h1 : (1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.monomial 0 1 := by simp
    have hsub : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hdn)
    rw [h1, applyMultiPDO_monomial]
    simp [rieszKernel, hsub]
  | succ k ih =>
    rcases ih with ⟨P, hP⟩
    let L : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ 2
    let c : ℝ := ((2 * k + n - d : ℕ) : ℝ) * (2 * (k : ℝ) + 2 - (d : ℝ))
    have hc : c ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact Nat.cast_ne_zero.mpr (by omega)
      · intro hzero
        obtain ⟨r, rfl⟩ := hdodd
        have hcast : (2 * k + 2 : ℤ) = (2 * r + 1 : ℤ) := by
          exact_mod_cast (sub_eq_zero.mp hzero)
        omega
    refine ⟨MvPolynomial.C c⁻¹ * (L * P), fun {x} hx ↦ ?_⟩
    rw [applyMultiPDO_C_mul, Pi.smul_apply, smul_eq_mul,
      applyMultiPDO_laplacian_on isOpen_ne (contDiffOn_rieszKernel n d) P hx]
    have hlap_eq : ∑ j : Fin n, coordPartialDeriv j
        (coordPartialDeriv j (applyMultiPDO P (rieszKernel n d))) x =
        ∑ j : Fin n, coordPartialDeriv j
          (coordPartialDeriv j (fun y : EuclideanSpace ℝ (Fin n) ↦
            ‖y‖ ^ (-((2 * k + n - d : ℕ) : ℝ)))) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine coordPartialDeriv_congr_of_eventuallyEq j ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      refine coordPartialDeriv_congr_of_eventuallyEq j ?_
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact hP hz
    rw [hlap_eq, laplacian_norm_rpow _ hx]
    have hcoeff : -((2 * k + n - d : ℕ) : ℝ) *
        ((n : ℝ) + -((2 * k + n - d : ℕ) : ℝ) - 2) = c := by
      have hsub : ((2 * k + n - d : ℕ) : ℝ) = 2 * (k : ℝ) + (n : ℝ) - (d : ℝ) := by
        have hle : d ≤ 2 * k + n := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [c]
      rw [hsub]
      ring
    have hexp : -((2 * k + n - d : ℕ) : ℝ) - 2 =
        -((2 * (k + 1) + n - d : ℕ) : ℝ) := by
      have hsucc : 2 * (k + 1) + n - d = (2 * k + n - d) + 2 := by omega
      rw [hsucc, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hcoeff, hexp, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Monomial representation on the Riesz kernel: for odd `0 < d < n` and any `m, k : ℕ` and
index tuple `i : Fin m → Fin n`, there exists a constant-coefficient partial differential
operator `P` whose action on `rieszKernel n d` equals
`(∏ r : Fin m, x (i r)) * ‖x‖ ^ (-(2 * m + 2 * k + n - d))` for all `x ≠ 0`. -/
theorem exists_multiPDO_rieszKernel_monomial {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d) (m k : ℕ) (i : Fin m → Fin n) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      applyMultiPDO P (rieszKernel n d) x =
        (∏ r : Fin m, x (i r)) * ‖x‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ)) := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    cases m with
    | zero =>
      rcases exists_multiPDO_rieszKernel_rpow hd0 hdn hdodd k with ⟨P, hP⟩
      refine ⟨P, fun {x} hx ↦ ?_⟩
      simpa using hP hx
    | succ m =>
      let i' : Fin m → Fin n := fun r ↦ i r.castSucc
      let j : Fin n := i (Fin.last m)
      rcases ih m (Nat.lt_succ_self m) k i' with ⟨P₀, hP₀⟩
      have hrem : ∀ r : Fin m, ∃ Q : MvPolynomial (Fin n) ℝ,
          ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
            applyMultiPDO Q (rieszKernel n d) x =
              (∏ s ∈ Finset.univ.erase r, x (i' s)) *
                ‖x‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ)) := by
        intro r
        cases m with
        | zero => exact Fin.elim0 r
        | succ m' =>
          rcases ih m' (by omega) (k + 1) (fun s : Fin m' ↦ i' (r.succAbove s)) with ⟨Q, hQ⟩
          refine ⟨Q, fun {x} hx ↦ ?_⟩
          have herase : (Finset.univ : Finset (Fin (m' + 1))).erase r =
              Finset.univ.map ⟨r.succAbove, r.succAbove_right_injective⟩ := by
            ext u
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
              Function.Embedding.coeFn_mk, true_and]
            exact Fin.exists_succAbove_eq_iff.symm
          have hprod : ∏ s ∈ Finset.univ.erase r, x (i' s) =
              ∏ s : Fin m', x (i' (r.succAbove s)) := by
            rw [herase, Finset.prod_map]
            rfl
          have hexp : 2 * m' + 2 * (k + 1) + n - d = 2 * (m' + 1) + 2 * k + n - d := by omega
          rw [hQ hx, hprod, hexp]
      choose Q hQ using hrem
      let c : ℝ := -((2 * m + 2 * k + n - d : ℕ) : ℝ)
      have hc : c ≠ 0 := by
        dsimp [c]
        exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      let R : MvPolynomial (Fin n) ℝ :=
        MvPolynomial.X j * P₀ - ∑ r : Fin m, (if j = i' r then Q r else 0)
      refine ⟨MvPolynomial.C c⁻¹ * R, fun {x} hx ↦ ?_⟩
      have hR_eval : applyMultiPDO R (rieszKernel n d) x =
          coordPartialDeriv j (applyMultiPDO P₀ (rieszKernel n d)) x -
            ∑ r : Fin m, (if j = i' r then applyMultiPDO (Q r) (rieszKernel n d) x else 0) := by
        dsimp [R]
        rw [applyMultiPDO_sub, Pi.sub_apply,
          applyMultiPDO_X_mul_on isOpen_ne (contDiffOn_rieszKernel n d) j P₀ hx]
        congr 1
        have hsum : ∀ (F : Finset (Fin m)) (T : Fin m → MvPolynomial (Fin n) ℝ),
            applyMultiPDO (∑ r ∈ F, T r) (rieszKernel n d) x =
              ∑ r ∈ F, applyMultiPDO (T r) (rieszKernel n d) x := by
          intro F T
          induction F using Finset.induction_on with
          | empty => simp
          | insert a F ha ihF =>
            rw [Finset.sum_insert ha, applyMultiPDO_add, Pi.add_apply, ihF, Finset.sum_insert ha]
        rw [hsum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> simp
      have hderiv_P₀ : coordPartialDeriv j (applyMultiPDO P₀ (rieszKernel n d)) x =
          coordPartialDeriv j
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              (∏ r : Fin m, y (i' r)) * ‖y‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ))) x := by
        refine coordPartialDeriv_congr_of_eventuallyEq j ?_
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact hP₀ hy
      rw [applyMultiPDO_C_mul, Pi.smul_apply, smul_eq_mul, hR_eval, hderiv_P₀,
        coordPartialDeriv_monom_mul_rpow (le_of_lt hdn) j i' hx]
      have htail : ∑ r : Fin m, (if j = i' r then applyMultiPDO (Q r) (rieszKernel n d) x else 0) =
          ∑ r : Fin m, (if j = i' r then
            (∏ s ∈ Finset.univ.erase r, x (i' s)) *
              ‖x‖ ^ (-((2 * m + 2 * k + n - d : ℕ) : ℝ)) else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hjr
        · exact hQ r hx
        · rfl
      rw [htail, add_sub_cancel_right]
      have hprod_succ : (∏ r : Fin m, x (i' r)) * x j = ∏ r : Fin (m + 1), x (i r) :=
        (Fin.prod_univ_castSucc (fun r ↦ x (i r))).symm
      rw [hprod_succ]
      have hcancel : c⁻¹ * (c * ((∏ r : Fin (m + 1), x (i r)) *
          ‖x‖ ^ (-((2 * (m + 1) + 2 * k + n - d : ℕ) : ℝ)))) =
          (∏ r : Fin (m + 1), x (i r)) *
            ‖x‖ ^ (-((2 * (m + 1) + 2 * k + n - d : ℕ) : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      convert hcancel using 2
      dsimp [c]
      ring

/-- Every multi-index power `∏ j, y j ^ α j` can be expanded as a product over a finite tuple of
indices of length `∑ j ∈ α.support, α j`. -/
private theorem exists_tuple_of_finsupp {n : ℕ} (α : Fin n →₀ ℕ) :
    ∃ (m : ℕ) (i : Fin m → Fin n), m = ∑ j ∈ α.support, α j ∧
      ∀ y : Fin n → ℝ, ∏ r : Fin m, y (i r) = ∏ j ∈ α.support, (y j) ^ (α j) := by
  induction α using Finsupp.induction with
  | zero =>
    exact ⟨0, Fin.elim0, by simp, fun _ ↦ by simp⟩
  | single_add a b β ha hb ih =>
    rcases ih with ⟨m, i, hm, hi⟩
    refine ⟨b + m, Fin.append (fun _ : Fin b ↦ a) i, ?_, fun y ↦ ?_⟩
    · rw [hm, Finsupp.support_single_add ha hb, Finset.sum_cons]
      have ha0 : β a = 0 := Finsupp.notMem_support_iff.mp ha
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ha0, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hua : u ≠ a := fun h ↦ ha (h ▸ hu)
      rw [Finsupp.single_eq_of_ne hua, zero_add]
    · rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [hi, Finsupp.support_single_add ha hb, Finset.prod_cons]
      have ha0 : β a = 0 := Finsupp.notMem_support_iff.mp ha
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ha0, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hua : u ≠ a := fun h ↦ ha (h ▸ hu)
      rw [Finsupp.single_eq_of_ne hua, zero_add]

/-- Polynomial representation on the Riesz kernel: for odd `0 < d < n` and any
multivariate polynomial `p : MvPolynomial (Fin n) ℝ`, there exists a constant-coefficient partial
differential operator `P` such that for all `x ≠ 0`, `applyMultiPDO P (rieszKernel n d) x` equals
`MvPolynomial.eval (fun j ↦ x j / ‖x‖ ^ 2) p * rieszKernel n d x`. -/
theorem exists_multiPDO_rieszKernel_mvPolynomial {n d : ℕ}
    (hd0 : 0 < d) (hdn : d < n) (hdodd : Odd d) (p : MvPolynomial (Fin n) ℝ) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ {x : EuclideanSpace ℝ (Fin n)}, x ≠ 0 →
      applyMultiPDO P (rieszKernel n d) x =
        MvPolynomial.eval (fun j ↦ x j / ‖x‖ ^ 2) p * rieszKernel n d x := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rcases exists_tuple_of_finsupp α with ⟨m, i, hm, hi⟩
    rcases exists_multiPDO_rieszKernel_monomial hd0 hdn hdodd m 0 i with ⟨P₀, hP₀⟩
    refine ⟨MvPolynomial.C c * P₀, fun {x} hx ↦ ?_⟩
    rw [applyMultiPDO_C_mul, Pi.smul_apply, smul_eq_mul, hP₀ hx, MvPolynomial.eval_monomial]
    have hprod_div : α.prod (fun j e ↦ (x j / ‖x‖ ^ 2) ^ e) =
        (∏ r : Fin m, x (i r)) * ‖x‖ ^ (-((2 * m : ℕ) : ℝ)) := by
      rw [Finsupp.prod]
      calc
        ∏ j ∈ α.support, (x j / ‖x‖ ^ 2) ^ (α j)
          = ∏ j ∈ α.support, ((x j) ^ (α j) * (‖x‖ ^ 2)⁻¹ ^ (α j)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [div_eq_mul_inv, mul_pow]
        _ = (∏ j ∈ α.support, (x j) ^ (α j)) *
              ∏ j ∈ α.support, (‖x‖ ^ 2)⁻¹ ^ (α j) := Finset.prod_mul_distrib
        _ = (∏ r : Fin m, x (i r)) * (‖x‖ ^ 2)⁻¹ ^ m := by
            rw [hi, Finset.prod_pow_eq_pow_sum, ← hm]
        _ = (∏ r : Fin m, x (i r)) * ‖x‖ ^ (-((2 * m : ℕ) : ℝ)) := by
            congr 1
            have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
            rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (le_of_lt hnorm_pos), ← Real.rpow_neg (le_of_lt hnorm_pos)]
            congr 1
            push_cast
            ring
    rw [hprod_div]
    have hexp : ‖x‖ ^ (-((2 * m : ℕ) : ℝ)) * rieszKernel n d x =
        ‖x‖ ^ (-((2 * m + 2 * 0 + n - d : ℕ) : ℝ)) := by
      simp only [rieszKernel_apply]
      rw [← Real.rpow_add (norm_pos_iff.mpr hx)]
      congr 1
      have hsub : ((2 * m + 2 * 0 + n - d : ℕ) : ℝ) =
          2 * (m : ℝ) + ((n : ℝ) - (d : ℝ)) := by
        have hle : d ≤ 2 * m + 2 * 0 + n := by omega
        rw [Nat.cast_sub hle]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hsub]
      push_cast
      ring
    calc
      c * ((∏ r : Fin m, x (i r)) * ‖x‖ ^ (-((2 * m + 2 * 0 + n - d : ℕ) : ℝ)))
        = c * ((∏ r : Fin m, x (i r)) * (‖x‖ ^ (-((2 * m : ℕ) : ℝ)) * rieszKernel n d x)) := by
          rw [hexp]
      _ = c * ((∏ r : Fin m, x (i r)) * ‖x‖ ^ (-((2 * m : ℕ) : ℝ))) * rieszKernel n d x := by
          ring
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨P₁, hP₁⟩
    rcases ih₂ with ⟨P₂, hP₂⟩
    refine ⟨P₁ + P₂, fun {x} hx ↦ ?_⟩
    rw [applyMultiPDO_add, Pi.add_apply, hP₁ hx, hP₂ hx, map_add, add_mul]

end RieszKernel

end Papers.arxiv_2502_07249

end
