module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Ghosh, Sathyawageeswar Subramanian,
   Wei Zhan, "Unconditional Pseudorandomness against Shallow Quantum Circuits",
   arXiv:2507.18796, https://arxiv.org/abs/2507.18796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18796.DesignsAndCircuits
public import Papers.arxiv_2507_18796.HaarMoments
public import Papers.arxiv_2507_18796.QuantumDefs
import CslibFrontier.Probability.SmallBias.AlmostIndependent
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Reduced-state concentration for Haar states and approximate 2-designs

This module proves the multi-copy subsystem tensor-product telescoping bound and **Corollaries
`col:page_haar` and `col:page_design`** of `arXiv:2507.18796`: with high probability over a Haar
random pure state or an `ε`-approximate state 2-design, every `k`-qubit subsystem of `t` copies is
close in trace distance to the maximally mixed state.

## Main definitions

* `Papers.arxiv_2507_18796.copySlice`: the slice of a `(t * n)`-qubit subset on copy `c`.

## Main results

* `Papers.arxiv_2507_18796.traceNorm_reducedState_copyPureState_sub_maxMixed_le`: telescoping
  multi-copy reduced-state bound.
* `Papers.arxiv_2507_18796.measure_bad_reducedState_haar_le`: **Corollary `col:page_haar`**.
* `Papers.arxiv_2507_18796.prob_bad_reducedState_design_le`: **Corollary `col:page_design`**.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder ENNReal BigOperators

/-! ### Telescoping trace-norm bound for tensor products of reduced states -/

private def equivPiFinSucc {t : ℕ} (ι : Fin (t + 1) → Type*) :
    (∀ c : Fin (t + 1), ι c) ≃ ι 0 × (∀ c : Fin t, ι c.succ) where
  toFun f := (f 0, fun c => f c.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _f := funext fun c => Fin.cases rfl (fun _ => rfl) c
  right_inv _p := Prod.ext rfl (funext fun _ => rfl)

/-- `t`-fold tensor product of a family of matrices indexed by `Fin t`. -/
private def piTensorMatrix {t : ℕ} {ι : Fin t → Type*}
    (M : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ) : Matrix (∀ c : Fin t, ι c) (∀ c : Fin t, ι c) ℂ :=
  fun x y => ∏ c : Fin t, M c (x c) (y c)

private theorem piTensorMatrix_maxMixed {t : ℕ} {ι : Fin t → Type*}
    [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)] :
    piTensorMatrix (fun c => maxMixed (ι c)) = maxMixed (∀ c : Fin t, ι c) := by
  ext x y
  simp only [piTensorMatrix, maxMixed_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
  · rw [ite_eq_right hxy]
    have ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
      by_contra h; push Not at h; exact hxy (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)

private theorem traceNorm_piTensorMatrix_eq_one {t : ℕ} {ι : Fin t → Type*}
    [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)]
    (ρ : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ)
    (hρ : ∀ c, Cslib.Quantum.IsDensityMatrix (ρ c)) :
    (piTensorMatrix ρ).traceNorm = 1 := by
  induction t with
  | zero =>
    have h1 : piTensorMatrix ρ = 1 := by
      ext x y
      have hxy : x = y := funext fun c => c.elim0
      subst hxy
      simp [piTensorMatrix]
    rw [h1]
    have hdm : Cslib.Quantum.IsDensityMatrix (1 : Matrix (∀ c : Fin 0, ι c) _ ℂ) := by
      refine ⟨Matrix.PosSemidef.one, ?_⟩
      simp [Matrix.trace_one]
    exact traceNorm_eq_one_of_isDensityMatrix hdm
  | succ t ih =>
    let e := equivPiFinSucc ι
    have hrew : piTensorMatrix ρ = Matrix.reindex e.symm e.symm
        (ρ 0 ⊗ₖ piTensorMatrix (fun c : Fin t => ρ c.succ)) := by
      ext x y
      simp only [piTensorMatrix, Matrix.reindex_apply, submatrix_apply, kroneckerMap_apply,
        Equiv.symm_symm, Fin.prod_univ_succ, e, equivPiFinSucc]
      rfl
    rw [hrew, traceNorm_reindex, traceNorm_kronecker, traceNorm_eq_one_of_isDensityMatrix (hρ 0),
      ih (fun c => ρ c.succ) (fun c => hρ c.succ), one_mul]

/-- **Hybrid / telescoping trace-norm bound** for `t`-fold tensor products of density matrices:
`‖⊗_c ρ_c - ⊗_c σ_c‖₁ ≤ ∑_c ‖ρ_c - σ_c‖₁`. -/
private theorem traceNorm_piTensorMatrix_sub_le {t : ℕ} {ι : Fin t → Type*}
    [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)]
    (ρ σ : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ)
    (hρ : ∀ c, Cslib.Quantum.IsDensityMatrix (ρ c))
    (hσ : ∀ c, Cslib.Quantum.IsDensityMatrix (σ c)) :
    (piTensorMatrix ρ - piTensorMatrix σ).traceNorm ≤ ∑ c : Fin t, (ρ c - σ c).traceNorm := by
  induction t with
  | zero =>
    have heq : piTensorMatrix ρ = piTensorMatrix σ := by
      ext x y; simp [piTensorMatrix]
    rw [heq, sub_self, Matrix.traceNorm_zero]
    simp
  | succ t ih =>
    let e := equivPiFinSucc ι
    let R := piTensorMatrix (fun c : Fin t => ρ c.succ)
    let S := piTensorMatrix (fun c : Fin t => σ c.succ)
    have hrew : piTensorMatrix ρ - piTensorMatrix σ =
        Matrix.reindex e.symm e.symm (((ρ 0 - σ 0) ⊗ₖ R) + (σ 0 ⊗ₖ (R - S))) := by
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, piTensorMatrix, Matrix.reindex_apply,
        submatrix_apply, kroneckerMap_apply, Equiv.symm_symm, Fin.prod_univ_succ, R, S,
        e, equivPiFinSucc]
      change ρ 0 (x 0) (y 0) * (∏ i : Fin t, ρ i.succ (x i.succ) (y i.succ)) -
          σ 0 (x 0) (y 0) * (∏ i : Fin t, σ i.succ (x i.succ) (y i.succ)) =
        (ρ 0 (x 0) (y 0) - σ 0 (x 0) (y 0)) * (∏ i : Fin t, ρ i.succ (x i.succ) (y i.succ)) +
          σ 0 (x 0) (y 0) * ((∏ i : Fin t, ρ i.succ (x i.succ) (y i.succ)) -
            ∏ i : Fin t, σ i.succ (x i.succ) (y i.succ))
      ring
    rw [hrew, traceNorm_reindex, Fin.sum_univ_succ]
    calc
      (((ρ 0 - σ 0) ⊗ₖ R) + (σ 0 ⊗ₖ (R - S))).traceNorm
          ≤ ((ρ 0 - σ 0) ⊗ₖ R).traceNorm + (σ 0 ⊗ₖ (R - S)).traceNorm :=
        Matrix.traceNorm_add_le _ _
      _ = (ρ 0 - σ 0).traceNorm * R.traceNorm + (σ 0).traceNorm * (R - S).traceNorm := by
        rw [traceNorm_kronecker, traceNorm_kronecker]
      _ = (ρ 0 - σ 0).traceNorm + (R - S).traceNorm := by
        rw [traceNorm_piTensorMatrix_eq_one (fun c => ρ c.succ) (fun c => hρ c.succ),
          traceNorm_eq_one_of_isDensityMatrix (hσ 0), mul_one, one_mul]
      _ ≤ (ρ 0 - σ 0).traceNorm + ∑ c : Fin t, (ρ c.succ - σ c.succ).traceNorm :=
        add_le_add le_rfl (ih (fun c => ρ c.succ) (fun c => σ c.succ)
          (fun c => hρ c.succ) (fun c => hσ c.succ))

/-- Slice of a `t * n`-qubit subsystem `A` inside the `c`-th `n`-qubit copy. -/
def copySlice {t n : ℕ} (A : Finset (Fin (t * n))) (c : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => copyWireEquiv t n (c, j) ∈ A

/-- Membership characterization for `copySlice`. -/
theorem mem_copySlice_iff {t n : ℕ} {A : Finset (Fin (t * n))} {c : Fin t} {j : Fin n} :
    j ∈ copySlice A c ↔ copyWireEquiv t n (c, j) ∈ A := by
  simp [copySlice]

/-- The sum of the slice sizes over all `t` copies equals `|A|`. -/
theorem sum_card_copySlice {t n : ℕ} (A : Finset (Fin (t * n))) :
    ∑ c : Fin t, (copySlice A c).card = A.card := by
  have heq : ∑ c : Fin t, (copySlice A c).card =
      #(Finset.univ.filter fun p : Fin t × Fin n => copyWireEquiv t n p ∈ A) := by
    simp only [copySlice, Finset.card_filter, Fintype.sum_prod_type]
  rw [heq]
  refine Finset.card_bij (fun p _ => copyWireEquiv t n p)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ h => (copyWireEquiv t n).injective h)
    (fun w hw => ⟨(copyWireEquiv t n).symm w,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩,
      Equiv.apply_symm_apply _ _⟩)

/-- For a `t`-copy pure state `|ψ⟩⟨ψ|^{⊗ t}` and any `k`-qubit subsystem `A`, the trace distance
of `ρ_A` from the maximally mixed state is at most the sum over nonempty per-copy slices `A_c` of
the single-copy trace distances `‖ρ_{A_c} - maxMixed‖₁`. -/
theorem traceNorm_reducedState_copyPureState_sub_maxMixed_le {t n : ℕ}
    (ψ : Cslib.Quantum.Qubits n) (hψ : ‖ψ‖ = 1) (A : Finset (Fin (t * n))) :
    (reducedState A (copyPureState t n ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} →
      Bool)).traceNorm ≤
      ∑ c ∈ Finset.univ.filter (fun c : Fin t => (copySlice A c).Nonempty),
        (reducedState (copySlice A c) (Cslib.Quantum.pureState ψ) -
          maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)).traceNorm := by
  -- Biject `{w // w ∈ A}` with `Σ c : Fin t, {j // j ∈ copySlice A c}`.
  let eIdx : {w : Fin (t * n) // w ∈ A} ≃ Σ c : Fin t, {j : Fin n // j ∈ copySlice A c} :=
    { toFun := fun ⟨w, hw⟩ =>
        let p := (copyWireEquiv t n).symm w
        ⟨p.1, ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [p]
          rw [Equiv.apply_symm_apply]
          exact hw⟩⟩⟩
      invFun := fun ⟨c, ⟨j, hj⟩⟩ => ⟨copyWireEquiv t n (c, j), (Finset.mem_filter.mp hj).2⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.apply_symm_apply (copyWireEquiv t n) w)
      right_inv := fun ⟨c, ⟨j, hj⟩⟩ => by
        dsimp only
        have hsigma : ∀ {p : Fin t × Fin n} (_ : p = (c, j))
            (h1 : p.2 ∈ copySlice A p.1) (h2 : j ∈ copySlice A c),
            (⟨p.1, ⟨p.2, h1⟩⟩ : Σ c : Fin t, {j : Fin n // j ∈ copySlice A c}) =
              ⟨c, ⟨j, h2⟩⟩ := by
          intro p hp h1 h2; subst hp; rfl
        exact hsigma (Equiv.symm_apply_apply (copyWireEquiv t n) (c, j)) _ hj }
  let eBits : ({w : Fin (t * n) // w ∈ A} → Bool) ≃
      (∀ c : Fin t, {j : Fin n // j ∈ copySlice A c} → Bool) :=
    { toFun := fun f c j => f (eIdx.symm ⟨c, j⟩)
      invFun := fun g w => g (eIdx w).1 (eIdx w).2
      left_inv := fun f => funext fun w => by simp
      right_inv := fun g => funext fun c => funext fun j => by
        dsimp only; rw [eIdx.apply_symm_apply] }
  -- Similarly biject `{w // w ∉ A}` with `Σ c, {j // j ∉ copySlice A c}`.
  let eComp : {w : Fin (t * n) // w ∉ A} ≃ Σ c : Fin t, {j : Fin n // j ∉ copySlice A c} :=
    { toFun := fun ⟨w, hw⟩ =>
        let p := (copyWireEquiv t n).symm w
        ⟨p.1, ⟨p.2, fun hmem => hw (by
          have h2 := (Finset.mem_filter.mp hmem).2
          dsimp only [p] at h2
          rwa [Equiv.apply_symm_apply] at h2)⟩⟩
      invFun := fun ⟨c, ⟨j, hj⟩⟩ =>
        ⟨copyWireEquiv t n (c, j), fun hmem => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.apply_symm_apply (copyWireEquiv t n) w)
      right_inv := fun ⟨c, ⟨j, hj⟩⟩ => by
        dsimp only
        have hsigma : ∀ {p : Fin t × Fin n} (_ : p = (c, j))
            (h1 : p.2 ∉ copySlice A p.1) (h2 : j ∉ copySlice A c),
            (⟨p.1, ⟨p.2, h1⟩⟩ : Σ c : Fin t, {j : Fin n // j ∉ copySlice A c}) =
              ⟨c, ⟨j, h2⟩⟩ := by
          intro p hp h1 h2; subst hp; rfl
        exact hsigma (Equiv.symm_apply_apply (copyWireEquiv t n) (c, j)) _ hj }
  let eCompBits : ({w : Fin (t * n) // w ∉ A} → Bool) ≃
      (∀ c : Fin t, {j : Fin n // j ∉ copySlice A c} → Bool) :=
    { toFun := fun f c j => f (eComp.symm ⟨c, j⟩)
      invFun := fun g w => g (eComp w).1 (eComp w).2
      left_inv := fun f => funext fun w => by simp
      right_inv := fun g => funext fun c => funext fun j => by
        dsimp only; rw [eComp.apply_symm_apply] }
  -- Show `Matrix.reindex eBits eBits (reducedState A (copyPureState t n ψ))` equals the product of
  -- single-copy reduced states.
  have hred_eq : Matrix.reindex eBits eBits (reducedState A (copyPureState t n ψ)) =
      piTensorMatrix (fun c : Fin t =>
        reducedState (copySlice A c) (Cslib.Quantum.pureState ψ)) := by
    ext x y
    simp only [Matrix.reindex_apply, submatrix_apply, reducedState_apply, piTensorMatrix]
    rw [← eCompBits.symm.sum_comp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [copyPureState_apply]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hbit : ∀ (a : ∀ c : Fin t, {j : Fin n // j ∈ copySlice A c} → Bool),
        (fun j => (qubitSplitEquiv A).symm (eBits.symm a, eCompBits.symm b)
          (copyWireEquiv t n (c, j))) =
          (qubitSplitEquiv (copySlice A c)).symm (a c, b c) := fun a => by
      funext j
      by_cases hj : j ∈ copySlice A c
      · have hw : copyWireEquiv t n (c, j) ∈ A := (Finset.mem_filter.mp hj).2
        rw [qubitSplitEquiv_symm_apply_of_mem A _ _ hw,
          qubitSplitEquiv_symm_apply_of_mem (copySlice A c) _ _ hj]
        have he : eIdx ⟨copyWireEquiv t n (c, j), hw⟩ = ⟨c, ⟨j, hj⟩⟩ := by
          have := eIdx.apply_symm_apply ⟨c, ⟨j, hj⟩⟩
          exact this
        dsimp only [eBits, Equiv.coe_fn_symm_mk]
        rw [he]
      · have hw : copyWireEquiv t n (c, j) ∉ A := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [qubitSplitEquiv_symm_apply_of_notMem A _ _ hw,
          qubitSplitEquiv_symm_apply_of_notMem (copySlice A c) _ _ hj]
        have he : eComp ⟨copyWireEquiv t n (c, j), hw⟩ = ⟨c, ⟨j, hj⟩⟩ :=
          eComp.apply_symm_apply ⟨c, ⟨j, hj⟩⟩
        dsimp only [eCompBits, Equiv.coe_fn_symm_mk]
        rw [he]
    rw [hbit x, hbit y]
  have hmax_eq : Matrix.reindex eBits eBits (maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) =
      piTensorMatrix (fun c : Fin t => maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)) := by
    rw [piTensorMatrix_maxMixed]
    ext x y
    simp only [Matrix.reindex_apply, submatrix_apply, maxMixed_apply, Fintype.card_congr eBits,
      eBits.symm.injective.eq_iff]
  have hsub_eq : Matrix.reindex eBits eBits
      (reducedState A (copyPureState t n ψ) - maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) =
      piTensorMatrix (fun c => reducedState (copySlice A c) (Cslib.Quantum.pureState ψ)) -
      piTensorMatrix (fun c => maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)) := by
    rw [← hred_eq, ← hmax_eq]
    rfl
  rw [← traceNorm_reindex eBits, hsub_eq]
  have hdmψ := Cslib.Quantum.isDensityMatrix_pureState hψ
  refine (traceNorm_piTensorMatrix_sub_le _ _
    (fun c => isDensityMatrix_reducedState (copySlice A c) hdmψ)
    (fun c => isDensityMatrix_maxMixed _)).trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hne : (copySlice A c).Nonempty
  · simp [hne]
  · simp only [hne, ↓reduceIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have huniq : Subsingleton ({j : Fin n // j ∈ copySlice A c} → Bool) := by
      refine ⟨fun f g => funext fun ⟨j, hj⟩ => by simp [hne] at hj⟩
    have heq0 : reducedState (copySlice A c) (Cslib.Quantum.pureState ψ) =
        maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool) := by
      have hdm1 := isDensityMatrix_reducedState (copySlice A c) hdmψ
      have hdm2 := isDensityMatrix_maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)
      ext a₁ a₂
      have ha : a₁ = a₂ := Subsingleton.elim a₁ a₂
      subst ha
      have ht1 := hdm1.trace_eq_one
      have ht2 := hdm2.trace_eq_one
      simp only [Matrix.trace, diag_apply] at ht1 ht2
      have huniv : (Finset.univ : Finset ({j : Fin n // j ∈ copySlice A c} → Bool)) = {a₁} := by
        ext z; simp [Subsingleton.elim z a₁]
      rw [huniv, Finset.sum_singleton] at ht1 ht2
      exact ht1.trans ht2.symm
    rw [heq0, sub_self, Matrix.traceNorm_zero]

/-! ### Corollaries `col:page_haar` and `col:page_design` -/

/-- Variance-form Cauchy–Schwarz for probability-measure Bochner integrals:
`(∫ f)^2 ≤ ∫ f^2` whenever `f` and `f^2` are integrable. -/
private theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m : ℝ := ∫ x, f x ∂μ
  have hnonneg : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
    funext x; ring
  have hsub_int : Integrable (fun x => f x ^ 2 - 2 * m * f x) μ :=
    hf2.sub (hf.const_mul (2 * m))
  have hcalc : ∫ x, (f x - m) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) - m ^ 2 := by
    rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
    ring
  linarith

/-- Variance-form Cauchy–Schwarz for discrete `PMF` expectations. -/
private theorem sq_expectReal_le_expectReal_sq {n : ℕ} (E : StateEnsemble n)
    (f : Cslib.Quantum.Qubits n → ℝ) :
    (E.expectReal f) ^ 2 ≤ E.expectReal (fun ψ => f ψ ^ 2) := by
  set m : ℝ := E.expectReal f
  have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
    have h := E.weight.tsum_coe
    rw [tsum_fintype] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
  have hnonneg : 0 ≤ ∑ i : E.Index, (E.weight i).toReal * (f (E.state i) - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hcalc : ∑ i : E.Index, (E.weight i).toReal * (f (E.state i) - m) ^ 2 =
      E.expectReal (fun ψ => f ψ ^ 2) - m ^ 2 := by
    have hrew : ∀ i : E.Index, (E.weight i).toReal * (f (E.state i) - m) ^ 2 =
        (E.weight i).toReal * f (E.state i) ^ 2 - 2 * m * ((E.weight i).toReal * f (E.state i)) +
          m ^ 2 * (E.weight i).toReal := fun i => by ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    rw [StateEnsemble.expectReal_eq]
    have hm : ∑ i : E.Index, (E.weight i).toReal * f (E.state i) = m :=
      (StateEnsemble.expectReal_eq E f).symm
    rw [hm]
    ring
  linarith

private theorem continuous_haarState_ofLp (n : ℕ) (z : Fin n → Bool) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z := by
  have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => (haarState n U).ofLp z) =
      fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z (bitZero n) := by
    funext U; simp [haarState_eq, Matrix.mulVec, dotProduct]
  rw [heq]
  exact ((continuous_apply (bitZero n)).comp
    (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) z)).comp
    continuous_subtype_val

private theorem continuous_traceNorm_reducedState_sub_maxMixed_haar (n : ℕ) (S : Finset (Fin n)) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool)).traceNorm := by
  have hred : ∀ a₁ a₂, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      reducedState S (Cslib.Quantum.pureState (haarState n U)) a₁ a₂ := fun a₁ a₂ => by
    simp_rw [reducedState_apply, Cslib.Quantum.pureState_apply]
    exact continuous_finsetSum _ fun b _ =>
      (continuous_haarState_ofLp n _).mul (continuous_star.comp (continuous_haarState_ofLp n _))
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff']
  intro ε hε
  let d := Fintype.card ({i : Fin n // i ∈ S} → Bool)
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcont_frob : Continuous fun V : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      frobNorm (reducedState S (Cslib.Quantum.pureState (haarState n V)) -
        reducedState S (Cslib.Quantum.pureState (haarState n U))) := by
    have hfr : (fun V : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        frobNorm (reducedState S (Cslib.Quantum.pureState (haarState n V)) -
          reducedState S (Cslib.Quantum.pureState (haarState n U)))) =
      fun V => Real.sqrt (frobNormSq (reducedState S (Cslib.Quantum.pureState (haarState n V)) -
        reducedState S (Cslib.Quantum.pureState (haarState n U)))) :=
      funext fun V => by rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg _)]
    rw [hfr]
    refine Real.continuous_sqrt.comp ?_
    simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply]
    refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
    exact ((hred a₁ a₂).sub continuous_const).norm.pow 2
  have h0 : frobNorm (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
      reducedState S (Cslib.Quantum.pureState (haarState n U))) = 0 := by
    rw [sub_self, frobNorm_zero]
  have hball := Metric.continuousAt_iff'.mp (hcont_frob.continuousAt (x := U)) (ε / Real.sqrt d)
    (div_pos hε hd_pos)
  refine hball.mono fun V hfb => ?_
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hfb
  let A := reducedState S (Cslib.Quantum.pureState (haarState n V)) -
    maxMixed ({i : Fin n // i ∈ S} → Bool)
  let B := reducedState S (Cslib.Quantum.pureState (haarState n U)) -
    maxMixed ({i : Fin n // i ∈ S} → Bool)
  have hAB : A - B = reducedState S (Cslib.Quantum.pureState (haarState n V)) -
      reducedState S (Cslib.Quantum.pureState (haarState n U)) := by
    dsimp only [A, B]; abel
  have htri1 : A.traceNorm - B.traceNorm ≤ (A - B).traceNorm := by
    have h := Matrix.traceNorm_add_le (A - B) B
    rw [sub_add_cancel] at h
    linarith
  have htri2 : B.traceNorm - A.traceNorm ≤ (A - B).traceNorm := by
    have h := Matrix.traceNorm_add_le (B - A) A
    rw [sub_add_cancel] at h
    have hneg : (B - A).traceNorm = (A - B).traceNorm := by
      have : B - A = -(A - B) := by abel
      rw [this, Matrix.traceNorm_neg]
    linarith
  rw [Real.dist_eq]
  have habs : |A.traceNorm - B.traceNorm| ≤ (A - B).traceNorm := abs_le.mpr ⟨by linarith, htri1⟩
  have hcs := traceNorm_le_sqrt_card_mul_frobNorm (A - B)
  calc
    |A.traceNorm - B.traceNorm| ≤ (A - B).traceNorm := habs
    _ ≤ Real.sqrt d * frobNorm (A - B) := hcs
    _ < Real.sqrt d * (ε / Real.sqrt d) := by
      rw [hAB]; exact mul_lt_mul_of_pos_left hfb hd_pos
    _ = ε := mul_div_cancel₀ ε hd_pos.ne'

/-- Expected trace distance from maximally mixed for a single `k`-qubit subsystem of a Haar random
state (`main.tex` L503–508):
`𝔼[‖ρ_A - 2⁻ᵏ I‖₁] ≤ 2^k / √(2^n)`. -/
theorem expected_traceNorm_sub_maxMixed_haar_le {n : ℕ} (A : Finset (Fin n)) :
    (∫ U, (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm
      ∂(haarUnitaryMeasure (Fin n → Bool))) ≤ (2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ := fun U =>
    (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
      maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm
  have hf_cont : Continuous f := continuous_traceNorm_reducedState_sub_maxMixed_haar n A
  have hf_int : Integrable f (haarUnitaryMeasure (Fin n → Bool)) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun U => f U ^ 2) (haarUnitaryMeasure (Fin n → Bool)) :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U, f U ^ 2 ≤ (2 : ℝ) ^ A.card *
      frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool)) := fun U => by
    have hcs := traceNorm_le_sqrt_card_mul_frobNorm
      (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool))
    have hcard : (Fintype.card ({i : Fin n // i ∈ A} → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
      simp
    rw [hcard] at hcs
    have hsq := pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hcs 2
    rw [mul_pow, Real.sq_sqrt (by positivity), frobNorm_sq] at hsq
    exact hsq
  have hint_frob : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ A} → Bool))) (haarUnitaryMeasure (Fin n → Bool)) := by
    have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
        frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)) := by
      simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply]
      refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
      refine ((Continuous.norm ?_).pow 2)
      refine (Continuous.sub ?_ continuous_const)
      simp_rw [reducedState_apply, Cslib.Quantum.pureState_apply]
      exact continuous_finsetSum _ fun b _ =>
        (continuous_haarState_ofLp n _).mul (continuous_star.comp (continuous_haarState_ofLp n _))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq_le : (∫ U, f U ∂(haarUnitaryMeasure (Fin n → Bool))) ^ 2 ≤
      ((2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := by
    calc
      (∫ U, f U ∂(haarUnitaryMeasure (Fin n → Bool))) ^ 2
          ≤ ∫ U, f U ^ 2 ∂(haarUnitaryMeasure (Fin n → Bool)) :=
        sq_integral_le_integral_sq hf_int hf2_int
      _ ≤ ∫ U, (2 : ℝ) ^ A.card *
            frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
              maxMixed ({i : Fin n // i ∈ A} → Bool))
            ∂(haarUnitaryMeasure (Fin n → Bool)) :=
        integral_mono hf2_int (hint_frob.const_mul _) hpt
      _ = (2 : ℝ) ^ A.card * ∫ U, frobNormSq (reducedState A
            (Cslib.Quantum.pureState (haarState n U)) -
              maxMixed ({i : Fin n // i ∈ A} → Bool))
            ∂(haarUnitaryMeasure (Fin n → Bool)) := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ A.card * ((2 : ℝ) ^ A.card / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (expected_frobNormSq_sub_maxMixed_haar_le A) (by positivity)
      _ = ((2 : ℝ) ^ A.card / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hnonneg : 0 ≤ ∫ U, f U ∂(haarUnitaryMeasure (Fin n → Bool)) :=
    integral_nonneg fun U => Matrix.traceNorm_nonneg _
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (by positivity)] at hsqrt

/-- **Corollary `col:page_haar`** (`main.tex` L496):
for any `n`, `t ≥ 1`, `k ≥ 1`, and `δ > 0`, the Haar measure of unitaries `U` for which EVERY
subsystem `A` of at most `k` qubits of `|ψ_U⟩⟨ψ_U|^{⊗ t}` fails to be `δ`-close in trace norm to
the maximally mixed state is at most `n^k · k · 2^k / (√(2^n) · δ)`. -/
theorem measure_bad_reducedState_haar_le (n t k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (haarUnitaryMeasure (Fin n → Bool)).real
      {U : Matrix.unitaryGroup (Fin n → Bool) ℂ |
        ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
          δ < (reducedState A (copyPureState t n (haarState n U)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm} ≤
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ) := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
  have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
    isProbabilityMeasure_haarUnitary (Fin n → Bool)
  let μ := haarUnitaryMeasure (Fin n → Bool)
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    have hempty : {U : Matrix.unitaryGroup (Fin n → Bool) ℂ |
        ∃ A : Finset (Fin (t * n)), A.card ≤ 0 ∧
          δ < (reducedState A (copyPureState t n (haarState n U)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      intro A hA
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA)
      have hle := traceNorm_reducedState_copyPureState_sub_maxMixed_le (haarState n U)
        (norm_haarState n U) A
      have hfilt : Finset.univ.filter (fun c : Fin t => (copySlice A c).Nonempty) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _
        simp [copySlice, hA0]
      rw [hfilt, Finset.sum_empty] at hle
      exact hle.trans hδ.le
    rw [hempty, measureReal_empty]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let smallSets : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => S.Nonempty ∧ S.card ≤ k
    let badS (S : Finset (Fin n)) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
      {U | δ / (k : ℝ) < (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
        maxMixed ({i : Fin n // i ∈ S} → Bool)).traceNorm}
    have hsub : {U : Matrix.unitaryGroup (Fin n → Bool) ℂ |
        ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
          δ < (reducedState A (copyPureState t n (haarState n U)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm} ⊆
        ⋃ S ∈ smallSets, badS S := by
      intro U hU
      obtain ⟨A, hAk, hgt⟩ := hU
      by_contra hnot
      simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, badS, Set.mem_ofPred_eq,
        not_lt] at hnot
      have hle := traceNorm_reducedState_copyPureState_sub_maxMixed_le (haarState n U)
        (norm_haarState n U) A
      let active := Finset.univ.filter fun c : Fin t => (copySlice A c).Nonempty
      have hactive_card : active.card ≤ k := by
        calc
          active.card = ∑ c ∈ active, 1 := by simp
          _ ≤ ∑ c ∈ active, (copySlice A c).card :=
            Finset.sum_le_sum fun c hc => Finset.Nonempty.card_pos (Finset.mem_filter.mp hc).2
          _ ≤ ∑ c : Fin t, (copySlice A c).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = A.card := sum_card_copySlice A
          _ ≤ k := hAk
      have hsum_le : ∑ c ∈ active,
          (reducedState (copySlice A c) (Cslib.Quantum.pureState (haarState n U)) -
            maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)).traceNorm ≤ δ := by
        calc
          ∑ c ∈ active,
              (reducedState (copySlice A c) (Cslib.Quantum.pureState (haarState n U)) -
                maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)).traceNorm
              ≤ ∑ _c ∈ active, (δ / (k : ℝ)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hne : (copySlice A c).Nonempty := (Finset.mem_filter.mp hc).2
            have hsc : (copySlice A c).card ≤ k := by
              calc
                (copySlice A c).card ≤ ∑ c' : Fin t, (copySlice A c').card :=
                  Finset.single_le_sum (f := fun c' => (copySlice A c').card)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                _ = A.card := sum_card_copySlice A
                _ ≤ k := hAk
            exact hnot (copySlice A c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hsc⟩)
          _ = (active.card : ℝ) * (δ / (k : ℝ)) := by simp
          _ ≤ (k : ℝ) * (δ / (k : ℝ)) := by
            gcongr
          _ = δ := mul_div_cancel₀ δ hk_pos.ne'
      linarith
    have hmarkov : ∀ S ∈ smallSets,
        μ.real (badS S) ≤ (k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ) := by
      intro S hS
      have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2.2
      let f : Matrix.unitaryGroup (Fin n → Bool) ℂ → ℝ := fun U =>
        (reducedState S (Cslib.Quantum.pureState (haarState n U)) -
          maxMixed ({i : Fin n // i ∈ S} → Bool)).traceNorm
      have hf_cont : Continuous f := continuous_traceNorm_reducedState_sub_maxMixed_haar n S
      have hf_int : Integrable f μ :=
        hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hbad_meas : MeasurableSet (badS S) :=
        (isOpen_lt continuous_const hf_cont).measurableSet
      have hstep : (δ / (k : ℝ)) * μ.real (badS S) ≤ ∫ U, f U ∂μ := by
        calc
          (δ / (k : ℝ)) * μ.real (badS S)
              = ∫ _U in badS S, (δ / (k : ℝ)) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ U in badS S, f U ∂μ :=
                setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn hbad_meas
                  fun U hU => le_of_lt hU
          _ ≤ ∫ U, f U ∂μ :=
                setIntegral_le_integral hf_int (Filter.Eventually.of_forall fun U =>
                  Matrix.traceNorm_nonneg _)
      have hexp : ∫ U, f U ∂μ ≤ (2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ n) := by
        refine (expected_traceNorm_sub_maxMixed_haar_le S).trans ?_
        gcongr; norm_num
      have hdk_pos : 0 < δ / (k : ℝ) := div_pos hδ hk_pos
      have h1 : μ.real (badS S) ≤ ((2 : ℝ) ^ k / Real.sqrt ((2 : ℝ) ^ n)) / (δ / (k : ℝ)) :=
        (le_div_iff₀' hdk_pos).mpr (hstep.trans hexp)
      refine h1.trans_eq ?_
      have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hsq_pos.ne', hδ.ne', hk_pos.ne']
    have hcard : (smallSets.card : ℝ) ≤ (n : ℝ) ^ k := by
      have h := Cslib.BitString.card_filter_nonempty_card_le_pow (ι := Fin n) k
      simpa [smallSets] using (show (smallSets.card : ℝ) ≤ ((Fintype.card (Fin n) ^ k : ℕ) : ℝ) by
        exact_mod_cast h)
    calc
      μ.real {U : Matrix.unitaryGroup (Fin n → Bool) ℂ |
          ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
            δ < (reducedState A (copyPureState t n (haarState n U)) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm}
          ≤ μ.real (⋃ S ∈ smallSets, badS S) := measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ S ∈ smallSets, μ.real (badS S) := measureReal_biUnion_finset_le smallSets badS
      _ ≤ ∑ _S ∈ smallSets, ((k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ)) :=
        Finset.sum_le_sum hmarkov
      _ = (smallSets.card : ℝ) * ((k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ)) := by
        simp
      _ ≤ (n : ℝ) ^ k * ((k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ)) := by
        gcongr
      _ = (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k / (Real.sqrt ((2 : ℝ) ^ n) * δ) := by ring

/-- Expected trace distance from maximally mixed for a single `k`-qubit subsystem of an
`ε`-approximate state `2`-design (`main.tex` L528–531):
`𝔼[‖ρ_A - 2⁻ᵏ I‖₁] ≤ 2^k · √(ε + 2⁻ⁿ)`. -/
theorem expected_traceNorm_sub_maxMixed_design_le {n : ℕ} {E : StateEnsemble n} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : IsApproxStateDesign E 2 ε) (A : Finset (Fin n)) :
    E.expectReal (fun ψ => (reducedState A (Cslib.Quantum.pureState ψ) -
        maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm) ≤
      (2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
  have h1 : E.expectReal (fun ψ => frobNormSq (reducedState A (Cslib.Quantum.pureState ψ) -
      maxMixed ({i : Fin n // i ∈ A} → Bool))) ≤ (2 : ℝ) ^ A.card / (2 : ℝ) ^ n + ε := by
    have hshift : ∀ ψ : Cslib.Quantum.Qubits n, ‖ψ‖ = 1 →
        frobNormSq (reducedState A (Cslib.Quantum.pureState ψ) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)) =
        frobNormSq (reducedState A (Cslib.Quantum.pureState ψ)) - ((2 : ℝ) ^ A.card)⁻¹ := by
      intro ψ hψ
      have hdm := isDensityMatrix_reducedState A (Cslib.Quantum.isDensityMatrix_pureState hψ)
      rw [frobNormSq_sub_maxMixed hdm.posSemidef.isHermitian hdm.trace_eq_one,
        frobNormSq_eq_re_trace_conjTranspose_mul, hdm.posSemidef.isHermitian.eq]
      simp
    have hsum1 : ∑ i : E.Index, (E.weight i).toReal = 1 := by
      have h := E.weight.tsum_coe
      rw [tsum_fintype] at h
      have h' := congrArg ENNReal.toReal h
      rwa [ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top E.weight i), ENNReal.toReal_one] at h'
    have hE_eq : E.expectReal (fun ψ => frobNormSq (reducedState A (Cslib.Quantum.pureState ψ) -
        maxMixed ({i : Fin n // i ∈ A} → Bool))) =
        E.expectReal (fun ψ => frobNormSq (reducedState A (Cslib.Quantum.pureState ψ))) -
          ((2 : ℝ) ^ A.card)⁻¹ := by
      rw [StateEnsemble.expectReal_eq, StateEnsemble.expectReal_eq]
      have hrew : ∀ i : E.Index,
          (E.weight i).toReal * frobNormSq (reducedState A (Cslib.Quantum.pureState (E.state i)) -
            maxMixed ({i : Fin n // i ∈ A} → Bool)) =
          (E.weight i).toReal * frobNormSq (reducedState A (Cslib.Quantum.pureState (E.state i))) -
            (E.weight i).toReal * ((2 : ℝ) ^ A.card)⁻¹ := fun i => by
        rw [hshift (E.state i) (E.norm_eq_one i), mul_sub]
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    have hHaar_eq : (∫ U, frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)))
        ∂(haarUnitaryMeasure (Fin n → Bool))) - ((2 : ℝ) ^ A.card)⁻¹ =
        (∫ U, frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)) ∂(haarUnitaryMeasure (Fin n → Bool))) := by
      have : CompactSpace (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
        isCompact_iff_compactSpace.mp (isCompact_unitaryGroup (Fin n → Bool))
      have : IsProbabilityMeasure (haarUnitaryMeasure (Fin n → Bool)) :=
        isProbabilityMeasure_haarUnitary (Fin n → Bool)
      have hint : Integrable (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U))))
          (haarUnitaryMeasure (Fin n → Bool)) := by
        have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
            frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U))) := by
          simp_rw [frobNormSq_eq_sum_norm_sq]
          refine continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ => ?_
          refine (Continuous.norm ?_).pow 2
          simp_rw [reducedState_apply, Cslib.Quantum.pureState_apply]
          exact continuous_finsetSum _ fun b _ =>
            (continuous_haarState_ofLp n _).mul
              (continuous_star.comp (continuous_haarState_ofLp n _))
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have heq_fn : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
          frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U)) -
            maxMixed ({i : Fin n // i ∈ A} → Bool))) =
          fun U => frobNormSq (reducedState A (Cslib.Quantum.pureState (haarState n U))) -
            ((2 : ℝ) ^ A.card)⁻¹ := funext fun U => hshift (haarState n U) (norm_haarState n U)
      rw [heq_fn, integral_sub hint (integrable_const _)]
      simp [integral_const]
    have hdesign := expect_frobNormSq_reducedState_le_of_approxStateDesign hE A
    have hhaar := expected_frobNormSq_sub_maxMixed_haar_le A
    linarith
  have hsq : (E.expectReal (fun ψ => (reducedState A (Cslib.Quantum.pureState ψ) -
      maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm)) ^ 2 ≤
      ((2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) ^ 2 := by
    have hpt : ∀ i : E.Index,
        ((reducedState A (Cslib.Quantum.pureState (E.state i)) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm) ^ 2 ≤
        (2 : ℝ) ^ A.card * frobNormSq (reducedState A (Cslib.Quantum.pureState (E.state i)) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)) := fun i => by
      have hcs := traceNorm_le_sqrt_card_mul_frobNorm
        (reducedState A (Cslib.Quantum.pureState (E.state i)) -
          maxMixed ({i : Fin n // i ∈ A} → Bool))
      have hcard : (Fintype.card ({i : Fin n // i ∈ A} → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
        simp
      rw [hcard] at hcs
      have h2 := pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hcs 2
      rw [mul_pow, Real.sq_sqrt (by positivity), frobNorm_sq] at h2
      exact h2
    have h1_le : (2 : ℝ) ^ A.card / (2 : ℝ) ^ n + ε ≤
        (2 : ℝ) ^ A.card * (ε + ((2 : ℝ) ^ n)⁻¹) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ A.card := one_le_pow₀ (by norm_num)
      rw [mul_add, ← div_eq_mul_inv]
      nlinarith
    calc
      (E.expectReal (fun ψ => (reducedState A (Cslib.Quantum.pureState ψ) -
          maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm)) ^ 2
          ≤ E.expectReal (fun ψ => ((reducedState A (Cslib.Quantum.pureState ψ) -
            maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm) ^ 2) :=
        sq_expectReal_le_expectReal_sq E _
      _ ≤ (2 : ℝ) ^ A.card * E.expectReal (fun ψ =>
            frobNormSq (reducedState A (Cslib.Quantum.pureState ψ) -
              maxMixed ({i : Fin n // i ∈ A} → Bool))) := by
        rw [StateEnsemble.expectReal_eq, StateEnsemble.expectReal_eq]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ A.card), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hpt i) ENNReal.toReal_nonneg
      _ ≤ (2 : ℝ) ^ A.card * ((2 : ℝ) ^ A.card / (2 : ℝ) ^ n + ε) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2 : ℝ) ^ A.card * ((2 : ℝ) ^ A.card * (ε + ((2 : ℝ) ^ n)⁻¹)) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = ((2 : ℝ) ^ A.card * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hnonneg : 0 ≤ E.expectReal (fun ψ => (reducedState A (Cslib.Quantum.pureState ψ) -
      maxMixed ({i : Fin n // i ∈ A} → Bool)).traceNorm) := by
    rw [StateEnsemble.expectReal_eq]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ENNReal.toReal_nonneg (Matrix.traceNorm_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (by positivity)] at hsqrt

/-- **Corollary `col:page_design`** (`main.tex` L523):
for an `ε`-approximate state `2`-design `E` on `n` qubits, any `t ≥ 1`, `k ≥ 1`, and `δ > 0`, the
probability mass of indices `i` for which some `≤ k`-qubit reduced state of `|ψ_i⟩⟨ψ_i|^{⊗ t}`
exceeds trace distance `δ` from maximally mixed is at most
`n^k · k · 2^k · √(ε + 2⁻ⁿ) / δ`. -/
theorem prob_bad_reducedState_design_le {n : ℕ} {E : StateEnsemble n} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : IsApproxStateDesign E 2 ε) (t k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∑ i ∈ Finset.univ.filter (fun i : E.Index =>
        ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
          δ < (reducedState A (copyPureState t n (E.state i)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm),
      (E.weight i).toReal ≤
      (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
  classical
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    obtain ⟨A, hAk, hgt⟩ := (Finset.mem_filter.mp hi).2
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hAk)
    have hle := traceNorm_reducedState_copyPureState_sub_maxMixed_le (E.state i)
      (E.norm_eq_one i) A
    have hfilt : Finset.univ.filter (fun c : Fin t => (copySlice A c).Nonempty) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _; simp [copySlice, hA0]
    rw [hfilt, Finset.sum_empty] at hle
    exact absurd (hgt.trans_le hle) (not_lt.mpr hδ.le)
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let smallSets : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => S.Nonempty ∧ S.card ≤ k
    let badI (S : Finset (Fin n)) : Finset E.Index :=
      Finset.univ.filter fun i =>
        δ / (k : ℝ) < (reducedState S (Cslib.Quantum.pureState (E.state i)) -
          maxMixed ({j : Fin n // j ∈ S} → Bool)).traceNorm
    have hsub : (Finset.univ.filter fun i : E.Index =>
        ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
          δ < (reducedState A (copyPureState t n (E.state i)) -
            maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm) ⊆
        smallSets.biUnion badI := by
      intro i hi
      obtain ⟨A, hAk, hgt⟩ := (Finset.mem_filter.mp hi).2
      by_contra hnot
      simp only [Finset.mem_biUnion, badI, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt] at hnot
      have hle := traceNorm_reducedState_copyPureState_sub_maxMixed_le (E.state i)
        (E.norm_eq_one i) A
      let active := Finset.univ.filter fun c : Fin t => (copySlice A c).Nonempty
      have hactive_card : active.card ≤ k := by
        calc
          active.card = ∑ c ∈ active, 1 := by simp
          _ ≤ ∑ c ∈ active, (copySlice A c).card :=
            Finset.sum_le_sum fun c hc => Finset.Nonempty.card_pos (Finset.mem_filter.mp hc).2
          _ ≤ ∑ c : Fin t, (copySlice A c).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = A.card := sum_card_copySlice A
          _ ≤ k := hAk
      have hsum_le : ∑ c ∈ active,
          (reducedState (copySlice A c) (Cslib.Quantum.pureState (E.state i)) -
            maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)).traceNorm ≤ δ := by
        calc
          ∑ c ∈ active,
              (reducedState (copySlice A c) (Cslib.Quantum.pureState (E.state i)) -
                maxMixed ({j : Fin n // j ∈ copySlice A c} → Bool)).traceNorm
              ≤ ∑ _c ∈ active, (δ / (k : ℝ)) := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hne : (copySlice A c).Nonempty := (Finset.mem_filter.mp hc).2
            have hsc : (copySlice A c).card ≤ k := by
              calc
                (copySlice A c).card ≤ ∑ c' : Fin t, (copySlice A c').card :=
                  Finset.single_le_sum (f := fun c' => (copySlice A c').card)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                _ = A.card := sum_card_copySlice A
                _ ≤ k := hAk
            exact hnot (copySlice A c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hsc⟩)
          _ = (active.card : ℝ) * (δ / (k : ℝ)) := by simp
          _ ≤ (k : ℝ) * (δ / (k : ℝ)) := by gcongr
          _ = δ := mul_div_cancel₀ δ hk_pos.ne'
      linarith
    have hmarkov : ∀ S ∈ smallSets,
        ∑ i ∈ badI S, (E.weight i).toReal ≤
          (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by
      intro S hS
      have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2.2
      have hstep : (δ / (k : ℝ)) * ∑ i ∈ badI S, (E.weight i).toReal ≤
          E.expectReal (fun ψ => (reducedState S (Cslib.Quantum.pureState ψ) -
            maxMixed ({j : Fin n // j ∈ S} → Bool)).traceNorm) := by
        rw [StateEnsemble.expectReal_eq]
        rw [Finset.mul_sum]
        calc
          ∑ i ∈ badI S, (δ / (k : ℝ)) * (E.weight i).toReal
              ≤ ∑ i ∈ badI S, (E.weight i).toReal *
                  (reducedState S (Cslib.Quantum.pureState (E.state i)) -
                    maxMixed ({j : Fin n // j ∈ S} → Bool)).traceNorm := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.mp hi).2)
              ENNReal.toReal_nonneg
          _ ≤ ∑ i : E.Index, (E.weight i).toReal *
                (reducedState S (Cslib.Quantum.pureState (E.state i)) -
                  maxMixed ({j : Fin n // j ∈ S} → Bool)).traceNorm :=
            Finset.sum_le_univ_sum_of_nonneg fun i =>
              mul_nonneg ENNReal.toReal_nonneg (Matrix.traceNorm_nonneg _)
      have hexp : E.expectReal (fun ψ => (reducedState S (Cslib.Quantum.pureState ψ) -
          maxMixed ({j : Fin n // j ∈ S} → Bool)).traceNorm) ≤
          (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) := by
        refine (expected_traceNorm_sub_maxMixed_design_le hε hE S).trans ?_
        gcongr; norm_num
      have hdk_pos : 0 < δ / (k : ℝ) := div_pos hδ hk_pos
      have h1 := (le_div_iff₀' hdk_pos).mpr (hstep.trans hexp)
      refine h1.trans_eq ?_
      field_simp [hδ.ne', hk_pos.ne']
    have hcard : (smallSets.card : ℝ) ≤ (n : ℝ) ^ k := by
      have h := Cslib.BitString.card_filter_nonempty_card_le_pow (ι := Fin n) k
      simpa [smallSets] using (show (smallSets.card : ℝ) ≤ ((Fintype.card (Fin n) ^ k : ℕ) : ℝ) by
        exact_mod_cast h)
    have hbiUnion_le : ∀ (s : Finset (Finset (Fin n))),
        ∑ i ∈ s.biUnion badI, (E.weight i).toReal ≤
          ∑ S ∈ s, ∑ i ∈ badI S, (E.weight i).toReal := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc
          ∑ i ∈ badI a ∪ s.biUnion badI, (E.weight i).toReal
              ≤ ∑ i ∈ badI a, (E.weight i).toReal + ∑ i ∈ s.biUnion badI, (E.weight i).toReal := by
            have h := Finset.sum_union_inter (s₁ := badI a) (s₂ := s.biUnion badI)
              (f := fun i => (E.weight i).toReal)
            linarith [Finset.sum_nonneg fun i (_ : i ∈ badI a ∩ s.biUnion badI) =>
              (ENNReal.toReal_nonneg (a := E.weight i))]
          _ ≤ ∑ i ∈ badI a, (E.weight i).toReal + ∑ S ∈ s, ∑ i ∈ badI S, (E.weight i).toReal :=
            add_le_add le_rfl ih
    calc
      ∑ i ∈ Finset.univ.filter (fun i : E.Index =>
          ∃ A : Finset (Fin (t * n)), A.card ≤ k ∧
            δ < (reducedState A (copyPureState t n (E.state i)) -
              maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm),
        (E.weight i).toReal
          ≤ ∑ i ∈ smallSets.biUnion badI, (E.weight i).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      _ ≤ ∑ S ∈ smallSets, ∑ i ∈ badI S, (E.weight i).toReal := hbiUnion_le smallSets
      _ ≤ ∑ _S ∈ smallSets, ((k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) :=
        Finset.sum_le_sum hmarkov
      _ = (smallSets.card : ℝ) * ((k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
        simp
      _ ≤ (n : ℝ) ^ k * ((k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ) := by
        gcongr
      _ = (n : ℝ) ^ k * (k : ℝ) * (2 : ℝ) ^ k * Real.sqrt (ε + ((2 : ℝ) ^ n)⁻¹) / δ := by ring


end Papers.arxiv_2507_18796
