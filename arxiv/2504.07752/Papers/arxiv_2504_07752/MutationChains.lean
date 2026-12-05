module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizaveta Streltsova, Uli Wagner, "Linear
   relations between face numbers of levels in arrangements", arXiv:2504.07752v1,
   https://arxiv.org/abs/2504.07752v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07752.MutationTypes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mutation Chains and Connectedness of General Position Realizations

Formalization of finite chains of single mutations, multivariate non-root box selection, linear
halfspace alignment (`exists_pos_det_map_into_halfspace`), halfspace-preserving mutation chains
(`exists_halfspace_mutationChain`), and connectedness of the space of general-position
configurations (`exists_mutationChain`) from Streltsova–Wagner (`arXiv:2504.07752v1`), proved under
standard Lean axioms.

## Main declarations

- `MutationChain`, `MutationChain.inGeneralPosition_left`, `MutationChain.inGeneralPosition_right`,
  `MutationChain.trans`, `MutationChain.rev`, `MutationChain.AllInHalfspace`,
  `MutationChain.AllPointed`, `MutationChain.AllInHalfspace.allPointed`: finite chains of single
  mutations and halfspace/pointedness invariants along a chain.
- `exists_nonroot_in_box`: nonvanishing of a nonzero polynomial in `MvPolynomial (Fin d) ℝ` at some
  point of any nonempty open box.
- `exists_pos_det_map_into_halfspace`: positive-determinant linear map sending a pointed
  configuration into a prescribed open linear halfspace.
- `exists_halfspace_mutationChain`: existence of a halfspace-preserving mutation chain between two
  configurations in general position (`2 ≤ r ≤ n`) lying in a common open halfspace.
- `exists_mutationChain`: existence of a mutation chain between any two configurations in general
  position (`1 ≤ r ≤ n`).

## Source correspondence

Compiled source `socg25-DS_arxiv.tex` (`arXiv:2504.07752v1`):

- Section 3.1 (`sec:g-pair`, L558–560): `MutationChain`, `exists_mutationChain`.
- Section 4 (`sec:g-space`, L740–742): `exists_pos_det_map_into_halfspace`,
  `exists_halfspace_mutationChain`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_07752

/-! ### 1. Mutation Chains and Multivariate Non-Root Box Selection -/

section MutationChains

/-- Finite chain of single mutations connecting two configurations in general position. -/
inductive MutationChain {n r : ℕ} : (Fin n → Fin r → ℝ) → (Fin n → Fin r → ℝ) → Type
  | refl (V : Fin n → Fin r → ℝ) (hV : TauCeti.InGeneralPosition V) : MutationChain V V
  | step {V U W : Fin n → Fin r → ℝ} {R : Finset (Fin n)} {hR : R.card = r}
      (hmut : IsSingleMutation V U R hR) (rest : MutationChain U W) : MutationChain V W

/-- The starting configuration of a mutation chain is in general position. -/
theorem MutationChain.inGeneralPosition_left {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) : TauCeti.InGeneralPosition V := by
  cases C with
  | refl _ hV => exact hV
  | step hmut _ => exact ((isSingleMutation_def _ _ _ _).mp hmut).1

/-- The ending configuration of a mutation chain is in general position. -/
theorem MutationChain.inGeneralPosition_right {n r : ℕ} {V W : Fin n → Fin r → ℝ} :
    MutationChain V W → TauCeti.InGeneralPosition W
  | .refl _ hV => hV
  | .step _ rest => rest.inGeneralPosition_right

/-- Concatenation of two mutation chains. -/
def MutationChain.trans {n r : ℕ} {V U W : Fin n → Fin r → ℝ} :
    MutationChain V U → MutationChain U W → MutationChain V W
  | .refl _ _, C₂ => C₂
  | .step hmut rest, C₂ => .step hmut (rest.trans C₂)

private def MutationChain.snoc {n r : ℕ} {V U W : Fin n → Fin r → ℝ} {R : Finset (Fin n)}
    {hR : R.card = r} (C : MutationChain V U) (hmut : IsSingleMutation U W R hR) :
    MutationChain V W :=
  C.trans (.step hmut (.refl W ((isSingleMutation_def _ _ _ _).mp hmut).2.1))

/-- Reversal of a mutation chain using symmetry of single mutations. -/
def MutationChain.rev {n r : ℕ} {V W : Fin n → Fin r → ℝ} :
    MutationChain V W → MutationChain W V
  | .refl V hV => .refl V hV
  | .step hmut rest => rest.rev.snoc hmut.symm

/-- Predicate asserting every configuration appearing in a mutation chain lies in the open
halfspace `{x | 0 < u ⬝ᵥ x}`. -/
def MutationChain.AllInHalfspace {n r : ℕ} (u : Fin r → ℝ) :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → Prop
  | V, _, .refl _ _ => ∀ i : Fin n, 0 < u ⬝ᵥ V i
  | V, _, .step _ rest => (∀ i : Fin n, 0 < u ⬝ᵥ V i) ∧ rest.AllInHalfspace u

@[simp]
lemma MutationChain.allInHalfspace_refl {n r : ℕ} (u : Fin r → ℝ) (V : Fin n → Fin r → ℝ)
    (hV : TauCeti.InGeneralPosition V) :
    (MutationChain.refl V hV).AllInHalfspace u ↔ ∀ i : Fin n, 0 < u ⬝ᵥ V i := by rfl

@[simp]
lemma MutationChain.allInHalfspace_step {n r : ℕ} (u : Fin r → ℝ)
    {V U W : Fin n → Fin r → ℝ} {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V U R hR) (rest : MutationChain U W) :
    (MutationChain.step hmut rest).AllInHalfspace u ↔
      (∀ i : Fin n, 0 < u ⬝ᵥ V i) ∧ rest.AllInHalfspace u := by rfl

lemma MutationChain.AllInHalfspace.left {n r : ℕ} {u : Fin r → ℝ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllInHalfspace u) : ∀ i : Fin n, 0 < u ⬝ᵥ V i := by
  cases C with
  | refl _ _ => exact h
  | step _ _ => exact h.1

lemma MutationChain.AllInHalfspace.right {n r : ℕ} {u : Fin r → ℝ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllInHalfspace u) : ∀ i : Fin n, 0 < u ⬝ᵥ W i := by
  induction C with
  | refl _ _ => exact h
  | step _ _ ih => exact ih h.2

lemma MutationChain.AllInHalfspace.trans {n r : ℕ} {u : Fin r → ℝ} {V U W : Fin n → Fin r → ℝ}
    {C₁ : MutationChain V U} {C₂ : MutationChain U W}
    (h₁ : C₁.AllInHalfspace u) (h₂ : C₂.AllInHalfspace u) :
    (C₁.trans C₂).AllInHalfspace u := by
  induction C₁ with
  | refl _ _ => exact h₂
  | step _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private lemma MutationChain.AllInHalfspace.snoc {n r : ℕ} {u : Fin r → ℝ}
    {V U W : Fin n → Fin r → ℝ} {R : Finset (Fin n)} {hR : R.card = r}
    {C : MutationChain V U} {hmut : IsSingleMutation U W R hR}
    (hC : C.AllInHalfspace u) (hW : ∀ i : Fin n, 0 < u ⬝ᵥ W i) :
    (C.snoc hmut).AllInHalfspace u :=
  hC.trans ⟨hC.right, hW⟩

lemma MutationChain.AllInHalfspace.rev {n r : ℕ} {u : Fin r → ℝ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllInHalfspace u) :
    C.rev.AllInHalfspace u := by
  induction C with
  | refl _ _ => exact h
  | step _ _ ih => exact (ih h.2).snoc h.1

/-- Predicate asserting every configuration appearing in a mutation chain is pointed. -/
def MutationChain.AllPointed {n r : ℕ} :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → Prop
  | V, _, .refl _ _ => IsPointed V
  | V, _, .step _ rest => IsPointed V ∧ rest.AllPointed

@[simp]
lemma MutationChain.allPointed_refl {n r : ℕ} (V : Fin n → Fin r → ℝ)
    (hV : TauCeti.InGeneralPosition V) :
    (MutationChain.refl V hV).AllPointed ↔ IsPointed V := by rfl

@[simp]
lemma MutationChain.allPointed_step {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    {R : Finset (Fin n)} {hR : R.card = r}
    (hmut : IsSingleMutation V U R hR) (rest : MutationChain U W) :
    (MutationChain.step hmut rest).AllPointed ↔ IsPointed V ∧ rest.AllPointed := by rfl

lemma MutationChain.AllPointed.left {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllPointed) : IsPointed V := by
  cases C with
  | refl _ _ => exact h
  | step _ _ => exact h.1

lemma MutationChain.AllPointed.right {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllPointed) : IsPointed W := by
  induction C with
  | refl _ _ => exact h
  | step _ _ ih => exact ih h.2

lemma MutationChain.AllPointed.trans {n r : ℕ} {V U W : Fin n → Fin r → ℝ}
    {C₁ : MutationChain V U} {C₂ : MutationChain U W}
    (h₁ : C₁.AllPointed) (h₂ : C₂.AllPointed) : (C₁.trans C₂).AllPointed := by
  induction C₁ with
  | refl _ _ => exact h₂
  | step _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

lemma MutationChain.AllPointed.rev {n r : ℕ} {V W : Fin n → Fin r → ℝ}
    {C : MutationChain V W} (h : C.AllPointed) : C.rev.AllPointed := by
  induction C with
  | refl _ _ => exact h
  | step _ _ ih => exact (ih h.2).trans ⟨(ih h.2).right, h.1⟩

/-- Every mutation chain staying inside a fixed open halfspace has all intermediate configurations
pointed. -/
theorem MutationChain.AllInHalfspace.allPointed {n r : ℕ} {u : Fin r → ℝ}
    {V W : Fin n → Fin r → ℝ} {C : MutationChain V W} (h : C.AllInHalfspace u) :
    C.AllPointed := by
  induction C with
  | refl _ _ => exact (isPointed_def _).mpr ⟨u, h⟩
  | step _ _ ih => exact ⟨(isPointed_def _).mpr ⟨u, h.1⟩, ih h.2⟩

/-- Any nonzero multivariate polynomial over `ℝ` has a non-root inside any nonempty open box. -/
theorem exists_nonroot_in_box :
    ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℝ), P ≠ 0 →
      ∀ (a b : Fin d → ℝ), (∀ j, a j < b j) →
        ∃ x : Fin d → ℝ, (∀ j, a j < x j ∧ x j < b j) ∧ MvPolynomial.eval x P ≠ 0
  | 0, P, hP, _, _, _ => by
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun h0 ↦ hP ?_⟩
    have halg : MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ) =
        (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).toAlgHom :=
      MvPolynomial.algHom_ext fun j ↦ j.elim0
    have hev : (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)) P = 0 := by
      simpa [MvPolynomial.coe_aeval_eq_eval, h0] using (congrArg (fun f ↦ f P) halg).symm
    exact (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).map_eq_zero_iff.mp hev
  | d + 1, P, hP, a, b, hab => by
    let Q : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d P
    have hQ0 : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [Q] using h0))
    have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    obtain ⟨x', hx'_box, hx'_lc⟩ :=
      exists_nonroot_in_box Q.leadingCoeff hlc0 (a ∘ Fin.succ) (b ∘ Fin.succ) (fun j ↦ hab j.succ)
    let q : Polynomial ℝ := Q.map (MvPolynomial.eval x')
    have hq0 : q ≠ 0 := by
      intro h0
      have hcf : q.coeff Q.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hcf
      exact hx'_lc hcf
    have hinf : (Set.Ioo (a 0) (b 0) \ (q.roots.toFinset : Set ℝ)).Infinite :=
      (Set.Ioo_infinite (hab 0)).sdiff q.roots.toFinset.finite_toSet
    obtain ⟨t, ht_box, ht_nroot⟩ := hinf.nonempty
    have hqt : q.eval t ≠ 0 := by
      intro h0
      apply ht_nroot
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr h0))
    refine ⟨Fin.cons t x', fun j ↦ Fin.cases ht_box hx'_box j, ?_⟩
    have halg : MvPolynomial.aeval (Fin.cons t x') =
        ((Polynomial.aeval t).comp (Polynomial.mapAlgHom (MvPolynomial.aeval x'))).comp
          (MvPolynomial.finSuccEquiv ℝ d).toAlgHom := by
      refine MvPolynomial.algHom_ext fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i
      · simp [MvPolynomial.finSuccEquiv_apply]
      · simp [MvPolynomial.finSuccEquiv_apply]
    have heval : MvPolynomial.eval (Fin.cons t x') P = q.eval t := by
      have h1 := congrArg (fun f ↦ f P) halg
      simpa [MvPolynomial.coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval, Q, q] using h1
    rw [heval]
    exact hqt

end MutationChains

/-! ### 2. Positive-Determinant Map into an Open Halfspace -/

section HalfspaceAlignment

private lemma dotProduct_self_pos {r : ℕ} {w : Fin r → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

/-- Given a pointed configuration `V` (`1 ≤ n`, `2 ≤ r`) and any nonzero normal `u`, there exists
a matrix `A` with `0 < A.det` mapping `V` into the open halfspace `{x | 0 < u ⬝ᵥ x}`. -/
theorem exists_pos_det_map_into_halfspace {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    {V : Fin n → Fin r → ℝ} (hVp : IsPointed V) {u : Fin r → ℝ} (hu : u ≠ 0) :
    ∃ A : Matrix (Fin r) (Fin r) ℝ, 0 < A.det ∧ ∀ i : Fin n, 0 < u ⬝ᵥ (A *ᵥ V i) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  let i₁ : Fin (m + 1) := (⟨0, hm⟩ : Fin m).succ
  have hi₁_ne : i₁ ≠ 0 := Fin.succ_ne_zero _
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.diagonal (Function.update (fun _ ↦ (1 : ℝ)) i₁ (-1))
  have hD_det : D.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₁)]
    simp
  let B (w : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.cons w (contractBasis w))
  have hB_mul_tr : ∀ {w : Fin (m + 1) → ℝ}, w ≠ 0 →
      B w * (B w)ᵀ = Matrix.diagonal (Fin.cons (w ⬝ᵥ w) 1) := fun {w} hw ↦ by
    ext p q
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hsum : (∑ x, B w p x * (B w)ᵀ x q) = B w p ⬝ᵥ B w q := by
      simp [dotProduct]
    rw [hsum]
    have hB0 : B w 0 = w := rfl
    have hBs : ∀ a : Fin m, B w a.succ = contractBasis w a := fun _ ↦ rfl
    refine Fin.cases ?_ (fun a ↦ ?_) p <;> refine Fin.cases ?_ (fun b ↦ ?_) q
    · simp [hB0]
    · simp [hB0, hBs, dotProduct_comm w _, contractBasis_dotProduct_self hw b,
        (Fin.succ_ne_zero b).symm]
    · simp [hB0, hBs, contractBasis_dotProduct_self hw a]
    · simp [hBs, contractBasis_orthonormal hw a b, Fin.succ_inj]
  have hB_det_ne : ∀ {w : Fin (m + 1) → ℝ}, w ≠ 0 → (B w).det ≠ 0 := fun {w} hw h0 ↦ by
    have hsq : (B w).det * (B w).det = w ⬝ᵥ w := by
      calc (B w).det * (B w).det
          = (B w).det * (B w)ᵀ.det := by rw [Matrix.det_transpose]
        _ = (B w * (B w)ᵀ).det := (Matrix.det_mul _ _).symm
        _ = (Matrix.diagonal (Fin.cons (w ⬝ᵥ w) 1)).det := by rw [hB_mul_tr hw]
        _ = w ⬝ᵥ w := by simp [Matrix.det_diagonal, Fin.prod_univ_succ]
    rw [h0, zero_mul] at hsq
    exact ne_of_gt (dotProduct_self_pos hw) hsq.symm
  let Bpos (w : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    if 0 < (B w).det then B w else D * B w
  have hBpos_det : ∀ {w : Fin (m + 1) → ℝ}, w ≠ 0 → 0 < (Bpos w).det := fun {w} hw ↦ by
    dsimp only [Bpos]
    split_ifs with hp
    · exact hp
    · have hneg : (B w).det < 0 := lt_of_le_of_ne (not_lt.mp hp) (hB_det_ne hw)
      rw [Matrix.det_mul, hD_det]
      linarith
  have hBpos_mulVec : ∀ {w : Fin (m + 1) → ℝ}, w ≠ 0 →
      Bpos w *ᵥ w = (w ⬝ᵥ w) • Pi.single 0 1 := fun {w} hw ↦ by
    have hBw : B w *ᵥ w = (w ⬝ᵥ w) • Pi.single 0 1 := by
      ext p
      refine Fin.cases ?_ (fun a ↦ ?_) p
      · simp [B, Matrix.mulVec]
      · simp [B, Matrix.mulVec, contractBasis_dotProduct_self hw a]
    dsimp only [Bpos]
    split_ifs
    · exact hBw
    · rw [← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_smul]
      congr 1
      ext p
      by_cases hp : p = 0
      · subst hp
        simp [D, Matrix.mulVec_diagonal, hi₁_ne.symm]
      · simp [D, Matrix.mulVec_diagonal, hp]
  obtain ⟨uV, huV⟩ := (isPointed_def V).mp hVp
  have huV_ne : uV ≠ 0 := fun h0 ↦ by
    have h0' := huV ⟨0, hn⟩
    rw [h0, zero_dotProduct] at h0'
    exact lt_irrefl 0 h0'
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := ((Bpos uV)⁻¹ * Bpos u)ᵀ
  refine ⟨A, ?_, fun i ↦ ?_⟩
  · have hposV := hBpos_det huV_ne
    have hposu := hBpos_det hu
    rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_pos (inv_pos.mpr hposV) hposu
  · have hunit : IsUnit (Bpos uV).det := isUnit_iff_ne_zero.mpr (ne_of_gt (hBpos_det huV_ne))
    have hc_pos : 0 < (u ⬝ᵥ u) / (uV ⬝ᵥ uV) :=
      div_pos (dotProduct_self_pos hu) (dotProduct_self_pos huV_ne)
    have hAu : Aᵀ *ᵥ u = ((u ⬝ᵥ u) / (uV ⬝ᵥ uV)) • uV := by
      rw [Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hBpos_mulVec hu]
      have hscale : ((u ⬝ᵥ u) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) =
          ((u ⬝ᵥ u) / (uV ⬝ᵥ uV)) • ((uV ⬝ᵥ uV) • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) := by
        rw [smul_smul, div_mul_cancel₀ _ (ne_of_gt (dotProduct_self_pos huV_ne))]
      rw [hscale, Matrix.mulVec_smul, ← hBpos_mulVec huV_ne, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hdot : u ⬝ᵥ (A *ᵥ V i) = (Aᵀ *ᵥ u) ⬝ᵥ V i := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot, hAu, smul_dotProduct, smul_eq_mul]
    exact mul_pos hc_pos (huV i)

end HalfspaceAlignment

/-! ### 3. Generic Path Perturbation, Halfspace Chains, and Connectedness -/

section Connectedness

private def MutationChain.AllInHalfspaceOffset {n r : ℕ} (u : Fin r → ℝ) (c : ℝ) :
    ∀ {V W : Fin n → Fin r → ℝ}, MutationChain V W → Prop
  | V, _, .refl _ _ => ∀ i : Fin n, c < u ⬝ᵥ V i
  | V, _, .step _ rest => (∀ i : Fin n, c < u ⬝ᵥ V i) ∧ rest.AllInHalfspaceOffset u c

private lemma MutationChain.AllInHalfspaceOffset.left {n r : ℕ} {u : Fin r → ℝ} {c : ℝ}
    {V W : Fin n → Fin r → ℝ} {C : MutationChain V W} (h : C.AllInHalfspaceOffset u c) :
    ∀ i : Fin n, c < u ⬝ᵥ V i := by
  cases C with
  | refl _ _ => exact h
  | step _ _ => exact h.1

private lemma MutationChain.AllInHalfspaceOffset.right {n r : ℕ} {u : Fin r → ℝ} {c : ℝ}
    {V W : Fin n → Fin r → ℝ} {C : MutationChain V W} (h : C.AllInHalfspaceOffset u c) :
    ∀ i : Fin n, c < u ⬝ᵥ W i := by
  induction C with
  | refl _ _ => exact h
  | step _ _ ih => exact ih h.2

private lemma MutationChain.AllInHalfspaceOffset.trans {n r : ℕ} {u : Fin r → ℝ} {c : ℝ}
    {V U W : Fin n → Fin r → ℝ} {C₁ : MutationChain V U} {C₂ : MutationChain U W}
    (h₁ : C₁.AllInHalfspaceOffset u c) (h₂ : C₂.AllInHalfspaceOffset u c) :
    (C₁.trans C₂).AllInHalfspaceOffset u c := by
  induction C₁ with
  | refl _ _ => exact h₂
  | step _ _ ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

private lemma allInHalfspaceOffset_zero_iff {n r : ℕ} {u : Fin r → ℝ} {V W : Fin n → Fin r → ℝ}
    (C : MutationChain V W) :
    C.AllInHalfspaceOffset u 0 ↔ C.AllInHalfspace u := by
  induction C with
  | refl _ _ => rfl
  | step _ _ ih => exact and_congr_right fun _ ↦ ih

private lemma exists_radius_halfspace {r : ℕ} (u : Fin r → ℝ) (c : ℝ) {x : Fin r → ℝ}
    (hx : c < u ⬝ᵥ x) :
    ∃ δ > 0, ∀ y : Fin r → ℝ, (∀ j : Fin r, |y j - x j| < δ) → c < u ⬝ᵥ y := by
  let S : ℝ := ∑ j : Fin r, |u j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := (u ⬝ᵥ x - c) / (S + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hx) (by linarith)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdiff : |u ⬝ᵥ x - u ⬝ᵥ y| ≤ S * δ := by
    have heq : u ⬝ᵥ x - u ⬝ᵥ y = ∑ j : Fin r, u j * (x j - y j) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    rw [heq]
    calc |∑ j : Fin r, u j * (x j - y j)|
        ≤ ∑ j : Fin r, |u j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin r, |u j| * |x j - y j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin r, |u j| * δ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_sub_comm]
          exact le_of_lt (hy j)
      _ = S * δ := (Finset.sum_mul _ _ _).symm
  have hlt : S * δ < u ⬝ᵥ x - c := by
    have hmul : (S + 1) * δ = u ⬝ᵥ x - c := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (by linarith)]
    linarith
  have habs := (abs_lt.mp (lt_of_le_of_lt hdiff hlt)).2
  linarith

private lemma sign_eq_of_abs_sub_lt {a b : ℝ} (hb : b ≠ 0) (hab : |a - b| < |b|) :
    SignType.sign a = SignType.sign b ∧ a ≠ 0 := by
  rcases lt_or_gt_of_ne hb with hbn | hbp
  · rw [abs_of_neg hbn] at hab
    have ha : a < 0 := by linarith [(abs_lt.mp hab).2]
    exact ⟨by rw [sign_neg ha, sign_neg hbn], ne_of_lt ha⟩
  · rw [abs_of_pos hbp] at hab
    have ha : 0 < a := by linarith [(abs_lt.mp hab).1]
    exact ⟨by rw [sign_pos ha, sign_pos hbp], ne_of_gt ha⟩

private lemma continuous_minorDet {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = r) :
    Continuous (fun W : Fin n → Fin r → ℝ ↦ minorDet W R hR) := by
  have hM : Continuous (fun W : Fin n → Fin r → ℝ ↦
      (Matrix.of fun a b ↦ W (R.orderEmbOfFin hR a) b : Matrix (Fin r) (Fin r) ℝ)) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply b).comp (continuous_apply (R.orderEmbOfFin hR a))
  simp_rw [minorDet_def]
  exact (continuous_id.matrix_det (n := Fin r) (R := ℝ)).comp hM

private lemma exists_delta_sameMinorSign_halfspace {n r : ℕ} (hn : 1 ≤ n)
    (W : Fin n → Fin r → ℝ) (hW : TauCeti.InGeneralPosition W)
    (u : Fin r → ℝ) (c : ℝ) (hWu : ∀ i : Fin n, c < u ⬝ᵥ W i) :
    ∃ δ > 0, ∀ W' : Fin n → Fin r → ℝ, (∀ i j, |W' i j - W i j| < δ) →
      SameMinorSign W' W ∧ ∀ i : Fin n, c < u ⬝ᵥ W' i := by
  classical
  choose δ₁ hδ₁_pos hδ₁ using fun i : Fin n ↦ exists_radius_halfspace u c (hWu i)
  have hδ₂_ex : ∀ R : Finset (Fin n), ∃ δ > 0, ∀ W' : Fin n → Fin r → ℝ,
      dist W' W < δ → ∀ hR : R.card = r,
        SignType.sign (minorDet W' R hR) = SignType.sign (minorDet W R hR) ∧
          minorDet W' R hR ≠ 0 := fun R ↦ by
    by_cases hR : R.card = r
    · have hne : minorDet W R hR ≠ 0 :=
        (inGeneralPosition_iff_minorDet_ne_zero W).mp hW R hR
      obtain ⟨δ, hδ_pos, hcont⟩ := Metric.continuousAt_iff.mp
        (continuous_minorDet R hR).continuousAt |minorDet W R hR| (abs_pos.mpr hne)
      refine ⟨δ, hδ_pos, fun W' hW' hR' ↦ ?_⟩
      simpa using sign_eq_of_abs_sub_lt hne (hcont hW')
    · exact ⟨1, one_pos, fun _ _ hR' ↦ (hR hR').elim⟩
  choose δ₂ hδ₂_pos hδ₂ using hδ₂_ex
  let d₁ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δ₁
  let d₂ := (Finset.univ : Finset (Finset (Fin n))).inf' Finset.univ_nonempty δ₂
  have hd₁ : 0 < d₁ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ₁_pos i
  have hd₂ : 0 < d₂ := (Finset.lt_inf'_iff _).mpr fun R _ ↦ hδ₂_pos R
  let δ := min d₁ d₂
  have hδ : 0 < δ := lt_min hd₁ hd₂
  refine ⟨δ, hδ, fun W' hW' ↦ ⟨(sameMinorSign_def W' W).mpr
      ⟨(inGeneralPosition_iff_minorDet_ne_zero W').mpr fun R hR ↦ ?_,
        hW, fun R hR ↦ ?_⟩, fun i ↦ hδ₁ i (W' i) fun j ↦ lt_of_lt_of_le (hW' i j) ?_⟩⟩
  · have hdist : dist W' W < δ₂ R := by
      have hle : δ ≤ δ₂ R := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ R))
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
      intro i
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
      intro j
      exact lt_of_lt_of_le (hW' i j) hle
    exact (hδ₂ R W' hdist hR).2
  · have hdist : dist W' W < δ₂ R := by
      have hle : δ ≤ δ₂ R := le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ R))
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
      intro i
      rw [dist_pi_lt_iff (lt_of_lt_of_le hδ hle)]
      intro j
      exact lt_of_lt_of_le (hW' i j) hle
    exact (hδ₂ R W' hdist hR).1
  · exact le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ i))

private lemma det_updateRow_finset_sum {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (p₀ : Fin r) (s : Finset (Fin r)) (f : Fin r → Fin r → ℝ) :
    (A.updateRow p₀ (∑ j ∈ s, f j)).det = ∑ j ∈ s, (A.updateRow p₀ (f j)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (A.updateRow p₀ (0 : Fin r → ℝ)).det = 0 := by
      have h := Matrix.det_updateRow_smul A p₀ 0 0
      simpa using h
    simpa using hz
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Matrix.det_updateRow_add, ih, Finset.sum_insert hj]

private noncomputable def minorLinearCoeff {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) (j : Fin r) : ℝ :=
  ((Matrix.of fun p q ↦ M (R.orderEmbOfFin hR p) q).updateRow
    ((R.orderIsoOfFin hR).symm ⟨k, hk⟩) (Pi.single j 1)).det

private lemma minorDet_update_eq_dotProduct {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) (x : Fin r → ℝ) :
    minorDet (Function.update M k x) R hR = minorLinearCoeff M k R hR hk ⬝ᵥ x := by
  let A₀ : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun p q ↦ M (R.orderEmbOfFin hR p) q
  let p₀ : Fin r := (R.orderIsoOfFin hR).symm ⟨k, hk⟩
  have hp₀_emb : R.orderEmbOfFin hR p₀ = k :=
    congrArg Subtype.val ((R.orderIsoOfFin hR).apply_symm_apply ⟨k, hk⟩)
  have hmat : (Matrix.of fun p q ↦ Function.update M k x (R.orderEmbOfFin hR p) q) =
      A₀.updateRow p₀ x := by
    ext p q
    by_cases hp : p = p₀
    · subst hp; simp [hp₀_emb]
    · have hne : R.orderEmbOfFin hR p ≠ k := fun h ↦
        hp ((R.orderEmbOfFin hR).injective (h.trans hp₀_emb.symm))
      simp [A₀, hne, hp]
  have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℝ) := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [minorDet_def, hmat]
  conv_lhs => rw [hx, det_updateRow_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_updateRow_smul, mul_comm]
  rfl

private lemma minorDet_update_of_notMem {n r : ℕ} (M : Fin n → Fin r → ℝ) {k : Fin n}
    (x : Fin r → ℝ) {R : Finset (Fin n)} (hR : R.card = r) (hk : k ∉ R) :
    minorDet (Function.update M k x) R hR = minorDet M R hR := by
  rw [minorDet_def, minorDet_def]
  congr 1; ext p q
  have hne : R.orderEmbOfFin hR p ≠ k := fun h ↦ hk (h ▸ Finset.orderEmbOfFin_mem R hR p)
  simp [hne]

private lemma minorDet_update_affine {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (a b : Fin r → ℝ) (t : ℝ) (R : Finset (Fin n)) (hR : R.card = r) :
    minorDet (Function.update M k ((1 - t) • a + t • b)) R hR =
      (1 - t) * minorDet (Function.update M k a) R hR +
        t * minorDet (Function.update M k b) R hR := by
  by_cases hk : k ∈ R
  · simp only [minorDet_update_eq_dotProduct M k R hR hk, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  · simp only [minorDet_update_of_notMem M _ hR hk]; ring

private lemma minorDet_update_sub_smul {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (a b : Fin r → ℝ) (ε : ℝ) (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) :
    minorDet (Function.update M k (a - ε • b)) R hR =
      minorDet (Function.update M k a) R hR - ε * minorDet (Function.update M k b) R hR := by
  simp only [minorDet_update_eq_dotProduct M k R hR hk, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

private noncomputable def minorPoly {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) : MvPolynomial (Fin r) ℝ :=
  ∑ j : Fin r, MvPolynomial.C (minorLinearCoeff M k R hR hk j) * MvPolynomial.X j

private lemma eval_minorPoly {n r : ℕ} (M : Fin n → Fin r → ℝ) (k : Fin n)
    (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) (x : Fin r → ℝ) :
    MvPolynomial.eval x (minorPoly M k R hR hk) = minorDet (Function.update M k x) R hR := by
  rw [minorDet_update_eq_dotProduct M k R hR hk]
  simp [minorPoly, dotProduct]

private lemma sign_eq_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, f t ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have ha := Set.left_mem_Icc.mpr hab
  have hb := Set.right_mem_Icc.mpr hab
  rcases lt_or_gt_of_ne (hne a ha) with han | hap
  · rcases lt_or_gt_of_ne (hne b hb) with hbn | hbp
    · rw [sign_neg han, sign_neg hbn]
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hcont ⟨le_of_lt han, le_of_lt hbp⟩
      exact (hne t ht hft).elim
  · rcases lt_or_gt_of_ne (hne b hb) with hbn | hbp
    · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hcont ⟨le_of_lt hbn, le_of_lt hap⟩
      exact (hne t ht hft).elim
    · rw [sign_pos hap, sign_pos hbp]

private lemma segment_chain_of_generic {n r : ℕ}
    (M : Fin n → Fin r → ℝ) (k : Fin n) (a b : Fin r → ℝ) (u : Fin r → ℝ) (c : ℝ)
    (hM0 : TauCeti.InGeneralPosition (Function.update M k a))
    (hM1 : TauCeti.InGeneralPosition (Function.update M k b))
    (hgen : ∀ (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r) (hR₂ : R₂.card = r),
      k ∈ R₁ → k ∈ R₂ → R₁ ≠ R₂ →
      minorDet (Function.update M k a) R₁ hR₁ * minorDet (Function.update M k b) R₂ hR₂ ≠
        minorDet (Function.update M k a) R₂ hR₂ * minorDet (Function.update M k b) R₁ hR₁)
    (U : Fin n → Fin r → ℝ) (hU_same : SameMinorSign U (Function.update M k a))
    (hUu : ∀ i : Fin n, c < u ⬝ᵥ U i)
    (hMu : ∀ i : Fin n, i ≠ k → c < u ⬝ᵥ M i) (hau : c < u ⬝ᵥ a) (hbu : c < u ⬝ᵥ b) :
    ∃ U' : Fin n → Fin r → ℝ, ∃ C : MutationChain U U',
      C.AllInHalfspaceOffset u c ∧ SameMinorSign U' (Function.update M k b) := by
  classical
  let γ (t : ℝ) : Fin n → Fin r → ℝ := Function.update M k ((1 - t) • a + t • b)
  have hγ0 : γ 0 = Function.update M k a := by simp [γ]
  have hγ1 : γ 1 = Function.update M k b := by simp [γ]
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hi : i = k
    · subst hi
      simp only [γ, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    · simp [γ, hi, continuous_const]
  have hγu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n, c < u ⬝ᵥ γ t i := fun t ht i ↦ by
    by_cases hi : i = k
    · subst hi
      simp only [γ, Function.update_self, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rcases ht with ⟨ht0, ht1⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp [hau]
      · have h1 : 0 ≤ (1 - t) * (u ⬝ᵥ a - c) :=
          mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (sub_pos.mpr hau))
        have h2 : 0 < t * (u ⬝ᵥ b - c) := mul_pos ht0' (sub_pos.mpr hbu)
        have hsum : (1 - t) * u ⬝ᵥ a + t * u ⬝ᵥ b - c =
            (1 - t) * (u ⬝ᵥ a - c) + t * (u ⬝ᵥ b - c) := by ring
        linarith
    · simp [γ, hi, hMu i hi]
  let timeR (R : Finset (Fin n)) : ℝ :=
    if hR : R.card = r then
      minorDet (γ 0) R hR / (minorDet (γ 0) R hR - minorDet (γ 1) R hR)
    else 0
  let Cross : Finset (Finset (Fin n)) := Finset.univ.filter fun R ↦
    ∃ hR : R.card = r, k ∈ R ∧ minorDet (γ 0) R hR * minorDet (γ 1) R hR < 0
  let T : Finset ℝ := Cross.image timeR
  let ts : List ℝ := T.sort (· ≤ ·)
  have hts_sorted : ts.SortedLT := T.sortedLT_sort
  have hts_Ioo : ∀ t ∈ ts, (0 : ℝ) < t ∧ t < 1 := fun t ht ↦ by
    rw [Finset.mem_sort] at ht
    obtain ⟨R, hRmem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hR, _, hprod⟩ := (Finset.mem_filter.mp hRmem).2
    have hαβ_ne : minorDet (γ 0) R hR - minorDet (γ 1) R hR ≠ 0 := by
      intro h0
      have heq : minorDet (γ 0) R hR = minorDet (γ 1) R hR := sub_eq_zero.mp h0
      rw [heq] at hprod
      exact not_lt_of_ge (mul_self_nonneg _) hprod
    have ht_eq : timeR R =
        minorDet (γ 0) R hR / (minorDet (γ 0) R hR - minorDet (γ 1) R hR) := dite_eq_left hR
    have h1 : 1 - timeR R =
        -minorDet (γ 1) R hR / (minorDet (γ 0) R hR - minorDet (γ 1) R hR) := by
      rw [ht_eq]; field_simp [hαβ_ne]; ring
    rw [ht_eq]
    rcases mul_neg_iff.mp hprod with ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · have hden : 0 < minorDet (γ 0) R hR - minorDet (γ 1) R hR := by linarith
      refine ⟨div_pos hα hden, ?_⟩
      have hpos1 : 0 < 1 - timeR R := by rw [h1]; exact div_pos (neg_pos.mpr hβ) hden
      linarith [ht_eq]
    · have hden : minorDet (γ 0) R hR - minorDet (γ 1) R hR < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg hα hden, ?_⟩
      have hpos1 : 0 < 1 - timeR R := by
        rw [h1]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) hden
      linarith [ht_eq]
  have hts_uniq : ∀ t ∈ ts, ∃ (R : Finset (Fin n)) (hR : R.card = r),
      minorDet (γ t) R hR = 0 ∧
        ∀ (R' : Finset (Fin n)) (hR' : R'.card = r), minorDet (γ t) R' hR' = 0 → R' = R := by
    intro t ht
    rw [Finset.mem_sort] at ht
    obtain ⟨R, hRmem, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hR, hkR, hprod⟩ := (Finset.mem_filter.mp hRmem).2
    have hαβ_ne : minorDet (γ 0) R hR - minorDet (γ 1) R hR ≠ 0 := by
      intro h0
      have heq : minorDet (γ 0) R hR = minorDet (γ 1) R hR := sub_eq_zero.mp h0
      rw [heq] at hprod
      exact not_lt_of_ge (mul_self_nonneg _) hprod
    have ht_eq : timeR R =
        minorDet (γ 0) R hR / (minorDet (γ 0) R hR - minorDet (γ 1) R hR) := dite_eq_left hR
    refine ⟨R, hR, ?_, fun R' hR' h0' ↦ ?_⟩
    · have haff := minorDet_update_affine M k a b (timeR R) R hR
      rw [← hγ0, ← hγ1] at haff
      change minorDet (γ (timeR R)) R hR =
        (1 - timeR R) * minorDet (γ 0) R hR + timeR R * minorDet (γ 1) R hR at haff
      rw [haff, ht_eq]
      field_simp [hαβ_ne]; ring
    · by_cases hkR' : k ∈ R'
      · by_contra hne
        have h1 : (1 - timeR R) * minorDet (γ 0) R hR + timeR R * minorDet (γ 1) R hR = 0 := by
          rw [ht_eq]
          field_simp [hαβ_ne]; ring
        have h2 : (1 - timeR R) * minorDet (γ 0) R' hR' + timeR R * minorDet (γ 1) R' hR' =
            0 := by
          have haff := minorDet_update_affine M k a b (timeR R) R' hR'
          rw [← hγ0, ← hγ1] at haff
          change minorDet (γ (timeR R)) R' hR' =
            (1 - timeR R) * minorDet (γ 0) R' hR' + timeR R * minorDet (γ 1) R' hR' at haff
          rw [← haff, h0']
        have hcross : minorDet (γ 0) R hR * minorDet (γ 1) R' hR' =
            minorDet (γ 0) R' hR' * minorDet (γ 1) R hR := by
          have hmul : ((1 - timeR R) + timeR R) *
              (minorDet (γ 0) R hR * minorDet (γ 1) R' hR' -
                minorDet (γ 0) R' hR' * minorDet (γ 1) R hR) = 0 := by
            calc ((1 - timeR R) + timeR R) *
                  (minorDet (γ 0) R hR * minorDet (γ 1) R' hR' -
                    minorDet (γ 0) R' hR' * minorDet (γ 1) R hR)
                = (minorDet (γ 1) R' hR' *
                      ((1 - timeR R) * minorDet (γ 0) R hR + timeR R * minorDet (γ 1) R hR) -
                    minorDet (γ 1) R hR *
                      ((1 - timeR R) * minorDet (γ 0) R' hR' + timeR R * minorDet (γ 1) R' hR')) +
                  (minorDet (γ 0) R hR *
                      ((1 - timeR R) * minorDet (γ 0) R' hR' + timeR R * minorDet (γ 1) R' hR') -
                    minorDet (γ 0) R' hR' *
                      ((1 - timeR R) * minorDet (γ 0) R hR + timeR R * minorDet (γ 1) R hR)) := by
                    ring
              _ = 0 := by rw [h1, h2]; ring
          simp only [sub_add_cancel, one_mul, sub_eq_zero] at hmul
          exact hmul
        exact hgen R R' hR hR' hkR hkR' (Ne.symm hne) (by simpa [hγ0, hγ1] using hcross)
      · have h0'' := minorDet_update_of_notMem M ((1 - timeR R) • a + timeR R • b) hR' hkR'
        have hM0' := (inGeneralPosition_iff_minorDet_ne_zero _).mp hM0 R' hR'
        rw [minorDet_update_of_notMem M a hR' hkR'] at hM0'
        exact (hM0' (h0''.symm.trans h0')).elim
  have hgp_out : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ ts → TauCeti.InGeneralPosition (γ t) := by
    intro t ht hnt
    rw [inGeneralPosition_iff_minorDet_ne_zero]
    intro R hR h0
    by_cases hkR : k ∈ R
    · have hα_ne : minorDet (γ 0) R hR ≠ 0 := by
        rw [hγ0]; exact (inGeneralPosition_iff_minorDet_ne_zero _).mp hM0 R hR
      have hβ_ne : minorDet (γ 1) R hR ≠ 0 := by
        rw [hγ1]; exact (inGeneralPosition_iff_minorDet_ne_zero _).mp hM1 R hR
      have haff : (1 - t) * minorDet (γ 0) R hR + t * minorDet (γ 1) R hR = 0 := by
        have haff' := minorDet_update_affine M k a b t R hR
        rw [← hγ0, ← hγ1] at haff'
        change minorDet (γ t) R hR =
          (1 - t) * minorDet (γ 0) R hR + t * minorDet (γ 1) R hR at haff'
        rw [← haff', h0]
      have hprod : minorDet (γ 0) R hR * minorDet (γ 1) R hR < 0 := by
        rcases lt_or_gt_of_ne hα_ne with hα | hα <;> rcases lt_or_gt_of_ne hβ_ne with hβ | hβ
        · exfalso
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · have h1 : (1 - t) * minorDet (γ 0) R hR ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (le_of_lt hα)
            have h2 : t * minorDet (γ 1) R hR < 0 := mul_neg_of_pos_of_neg ht0 hβ
            linarith
        · exact mul_neg_of_neg_of_pos hα hβ
        · exact mul_neg_of_pos_of_neg hα hβ
        · exfalso
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · linarith
          · have h1 : 0 ≤ (1 - t) * minorDet (γ 0) R hR :=
              mul_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hα)
            have h2 : 0 < t * minorDet (γ 1) R hR := mul_pos ht0 hβ
            linarith
      have hmemC : R ∈ Cross := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR, hkR, hprod⟩
      have hteq : timeR R = t := by
        have hden : minorDet (γ 0) R hR - minorDet (γ 1) R hR ≠ 0 := by
          intro h0'
          have heq : minorDet (γ 0) R hR = minorDet (γ 1) R hR := sub_eq_zero.mp h0'
          rw [heq] at hprod
          exact not_lt_of_ge (mul_self_nonneg _) hprod
        have ht_eq : timeR R =
            minorDet (γ 0) R hR / (minorDet (γ 0) R hR - minorDet (γ 1) R hR) := dite_eq_left hR
        rw [ht_eq, div_eq_iff hden]
        linarith
      exact hnt ((Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨R, hmemC, hteq⟩))
    · have hM0' := (inGeneralPosition_iff_minorDet_ne_zero _).mp hM0 R hR
      rw [minorDet_update_of_notMem M _ hR hkR] at hM0'
      exact hM0' ((minorDet_update_of_notMem M _ hR hkR).symm.trans h0)
  have hind : ∀ (ls : List ℝ) (a₀ : ℝ) (ha₀_nn : 0 ≤ a₀) (ha₀_lt : a₀ < 1)
      (U₀ : Fin n → Fin r → ℝ),
      SameMinorSign U₀ (γ a₀) → (∀ i : Fin n, c < u ⬝ᵥ U₀ i) →
      ls.SortedLT → (∀ t ∈ ls, a₀ < t ∧ t < 1) →
      (∀ t ∈ Set.Icc a₀ 1, t ∉ ls → TauCeti.InGeneralPosition (γ t)) →
      (∀ t ∈ ls, ∃ (R : Finset (Fin n)) (hR : R.card = r), minorDet (γ t) R hR = 0 ∧
        ∀ (R' : Finset (Fin n)) (hR' : R'.card = r), minorDet (γ t) R' hR' = 0 → R' = R) →
      ∃ U' : Fin n → Fin r → ℝ, ∃ C : MutationChain U₀ U',
        C.AllInHalfspaceOffset u c ∧ SameMinorSign U' (γ 1) := by
    intro ls
    induction ls with
    | nil =>
      intro a₀ _ ha₀_lt U₀ hU₀_same hU₀u _ _ hgp_all _
      have hSame : SameMinorSign (γ a₀) (γ 1) :=
        sameMinorSign_of_path_inGeneralPosition (le_of_lt ha₀_lt) hγ_cont.continuousOn
          fun t ht ↦ hgp_all t ht (by simp)
      have hU₀' := (sameMinorSign_def U₀ (γ a₀)).mp hU₀_same
      exact ⟨U₀, .refl U₀ hU₀'.1, hU₀u, hU₀_same.trans hSame⟩
    | cons t₁ ls' ih =>
      intro a₀ ha₀_nn ha₀_lt U₀ hU₀_same hU₀u hls_sort hls_Ioo hgp_all hls_uniq
      have hU₀' := (sameMinorSign_def U₀ (γ a₀)).mp hU₀_same
      have ht₁_mem : t₁ ∈ t₁ :: ls' := List.mem_cons_self
      have ht₁_lt : a₀ < t₁ ∧ t₁ < 1 := hls_Ioo t₁ ht₁_mem
      let b₁ : ℝ := ls'.head?.getD 1
      have ht₁_b₁ : t₁ < b₁ := by
        cases ls' with
        | nil => exact ht₁_lt.2
        | cons t₂ ls'' =>
          exact (List.sortedLT_cons.mp hls_sort).1 t₂ List.mem_cons_self
      have hb₁_le : b₁ ≤ 1 := by
        cases ls' with
        | nil => exact le_refl 1
        | cons t₂ ls'' => exact le_of_lt (hls_Ioo t₂ (by simp)).2
      have hb₁_mem : ∀ t ∈ ls', b₁ ≤ t := by
        intro t ht
        cases ls' with
        | nil => simp at ht
        | cons t₂ ls'' =>
          rcases List.mem_cons.mp ht with rfl | ht''
          · exact le_refl _
          · exact le_of_lt ((List.sortedLT_cons.mp (List.sortedLT_cons.mp hls_sort).2).1 t ht'')
      let m : ℝ := (t₁ + b₁) / 2
      have hm_gt : t₁ < m := by dsimp only [m]; linarith
      have hm_lt_b₁ : m < b₁ := by dsimp only [m]; linarith
      have hm_lt : m < 1 := lt_of_lt_of_le hm_lt_b₁ hb₁_le
      have hm_mem : m ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, le_of_lt hm_lt⟩
      have hm_nmem : m ∉ t₁ :: ls' := by
        intro hm_in
        rcases List.mem_cons.mp hm_in with hm_eq | hm_in'
        · exact lt_irrefl _ (hm_eq ▸ hm_gt)
        · exact not_lt_of_ge (hb₁_mem m hm_in') hm_lt_b₁
      have hm_gp : TauCeti.InGeneralPosition (γ m) :=
        hgp_all m ⟨by linarith, le_of_lt hm_lt⟩ hm_nmem
      obtain ⟨R₁, hR₁, hR₁_zero, hR₁_uniq⟩ := hls_uniq t₁ ht₁_mem
      have ha₀m : a₀ ≤ m := by linarith
      have hmut : IsSingleMutation U₀ (γ m) R₁ hR₁ := by
        refine (isSingleMutation_def U₀ (γ m) R₁ hR₁).mpr ⟨hU₀'.1, hm_gp, ?_, fun R' hR' hne ↦ ?_⟩
        · have haff_eq : ∀ t : ℝ, minorDet (γ t) R₁ hR₁ =
              (t - t₁) * (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁) := fun t ↦ by
            have hft : ∀ s : ℝ, minorDet (γ s) R₁ hR₁ =
                minorDet (γ 0) R₁ hR₁ + s * (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁) :=
              fun s ↦ by
                have h := minorDet_update_affine M k a b s R₁ hR₁
                rw [← hγ0, ← hγ1] at h
                change minorDet (γ s) R₁ hR₁ =
                  (1 - s) * minorDet (γ 0) R₁ hR₁ + s * minorDet (γ 1) R₁ hR₁ at h
                linarith
            have h0 := hft t₁
            rw [hR₁_zero] at h0
            rw [hft t]
            linarith
          have hdiff_ne : minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁ ≠ 0 := by
            intro h0
            have ha := haff_eq a₀
            rw [h0, mul_zero] at ha
            exact (inGeneralPosition_iff_minorDet_ne_zero _).mp hU₀'.2.1 R₁ hR₁ ha
          have ha₀_val := haff_eq a₀
          have hm_val := haff_eq m
          have hneg_prod : minorDet (γ a₀) R₁ hR₁ * minorDet (γ m) R₁ hR₁ < 0 := by
            rw [ha₀_val, hm_val]
            have hsq : 0 < (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁) *
                (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁) := mul_self_pos.mpr hdiff_ne
            have hfac : (a₀ - t₁) * (m - t₁) < 0 :=
              mul_neg_of_neg_of_pos (by linarith) (by linarith)
            have hid : ((a₀ - t₁) * (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁)) *
                ((m - t₁) * (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁)) =
                ((a₀ - t₁) * (m - t₁)) *
                  ((minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁) *
                    (minorDet (γ 1) R₁ hR₁ - minorDet (γ 0) R₁ hR₁)) := by ring
            rw [hid]
            exact mul_neg_of_neg_of_pos hfac hsq
          have hsign_opp : SignType.sign (minorDet (γ m) R₁ hR₁) =
              -SignType.sign (minorDet (γ a₀) R₁ hR₁) := by
            rcases mul_neg_iff.mp hneg_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [sign_neg h2, sign_pos h1]
            · rw [sign_pos h2, sign_neg h1]; decide
          rw [hsign_opp, hU₀'.2.2 R₁ hR₁]
        · have hcont' : ContinuousOn (fun t : ℝ ↦ minorDet (γ t) R' hR') (Set.Icc a₀ m) :=
            (continuous_minorDet R' hR').comp hγ_cont |>.continuousOn
          have hne' : ∀ t ∈ Set.Icc a₀ m, minorDet (γ t) R' hR' ≠ 0 := fun t ht h0 ↦ by
            have hnot_gp : ¬ TauCeti.InGeneralPosition (γ t) := fun hgp ↦
              (inGeneralPosition_iff_minorDet_ne_zero _).mp hgp R' hR' h0
            have ht_in : t ∈ t₁ :: ls' := by
              by_contra hnt
              exact hnot_gp (hgp_all t ⟨ht.1, le_trans ht.2 (le_of_lt hm_lt)⟩ hnt)
            rcases List.mem_cons.mp ht_in with rfl | ht_in'
            · exact hne (hR₁_uniq R' hR' h0)
            · exact not_lt_of_ge (hb₁_mem t ht_in') (lt_of_le_of_lt ht.2 hm_lt_b₁)
          rw [← sign_eq_of_continuousOn_ne_zero ha₀m hcont' hne', hU₀'.2.2 R' hR']
      obtain ⟨U', rest, hrest_u, hU'_same⟩ := ih m (by linarith) hm_lt (γ m)
        (SameMinorSign.refl hm_gp) (hγu m hm_mem) (List.sortedLT_cons.mp hls_sort).2
        (fun t ht ↦ ⟨lt_of_lt_of_le hm_lt_b₁ (hb₁_mem t ht),
          (hls_Ioo t (List.mem_cons_of_mem _ ht)).2⟩)
        (fun t ht hnt ↦ hgp_all t ⟨by linarith [ht.1], ht.2⟩ fun hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · linarith [ht.1]
          · exact hnt hmem')
        (fun t ht ↦ hls_uniq t (List.mem_cons_of_mem _ ht))
      exact ⟨U', .step hmut rest, ⟨hU₀u, hrest_u⟩, hU'_same⟩
  simpa [hγ1] using hind ts 0 (le_refl 0) one_pos U (by simpa [hγ0] using hU_same) hUu
    hts_sorted hts_Ioo (fun t ht hnt ↦ hgp_out t ht hnt) hts_uniq

private lemma two_segment_chain_update {n r : ℕ}
    (M : Fin n → Fin r → ℝ) (hM : TauCeti.InGeneralPosition M) (k : Fin n)
    (w : Fin r → ℝ) (hw : TauCeti.InGeneralPosition (Function.update M k w))
    (u : Fin r → ℝ) (c : ℝ) (hMu : ∀ i : Fin n, c < u ⬝ᵥ M i) (hwu : c < u ⬝ᵥ w)
    (U : Fin n → Fin r → ℝ) (hU_same : SameMinorSign U M) (hUu : ∀ i : Fin n, c < u ⬝ᵥ U i) :
    ∃ U' : Fin n → Fin r → ℝ, ∃ C : MutationChain U U',
      C.AllInHalfspaceOffset u c ∧ SameMinorSign U' (Function.update M k w) := by
  classical
  let SubK : Finset (Finset (Fin n)) := Finset.univ.filter fun R ↦ R.card = r ∧ k ∈ R
  let ℓ (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R) : MvPolynomial (Fin r) ℝ :=
    minorPoly M k R hR hk
  have hℓ_ne : ∀ (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R), ℓ R hR hk ≠ 0 := by
    intro R hR hk h0
    have hev := congrArg (MvPolynomial.eval (M k)) h0
    dsimp only [ℓ] at hev
    rw [eval_minorPoly, map_zero, Function.update_eq_self] at hev
    exact (inGeneralPosition_iff_minorDet_ne_zero M).mp hM R hR hev
  let pairPoly (v : Fin r → ℝ) (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r)
      (hR₂ : R₂.card = r) (hk₁ : k ∈ R₁) (hk₂ : k ∈ R₂) : MvPolynomial (Fin r) ℝ :=
    MvPolynomial.C (minorDet (Function.update M k v) R₁ hR₁) * ℓ R₂ hR₂ hk₂ -
      MvPolynomial.C (minorDet (Function.update M k v) R₂ hR₂) * ℓ R₁ hR₁ hk₁
  have hpair_ne : ∀ (v : Fin r → ℝ), TauCeti.InGeneralPosition (Function.update M k v) →
      ∀ (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r) (hR₂ : R₂.card = r)
        (hk₁ : k ∈ R₁) (hk₂ : k ∈ R₂), R₁ ≠ R₂ →
      pairPoly v R₁ R₂ hR₁ hR₂ hk₁ hk₂ ≠ 0 := by
    intro v hv R₁ R₂ hR₁ hR₂ hk₁ hk₂ hne h0
    have hnot_sub : ¬ R₂ ⊆ R₁ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨j, hj₂, hj₁⟩ := Finset.not_subset.mp hnot_sub
    have hjk : j ≠ k := fun h ↦ hj₁ (h ▸ hk₁)
    have hdet₂ : minorDet (Function.update M k (M j)) R₂ hR₂ = 0 := by
      let p₁ : Fin r := (R₂.orderIsoOfFin hR₂).symm ⟨k, hk₂⟩
      let p₂ : Fin r := (R₂.orderIsoOfFin hR₂).symm ⟨j, hj₂⟩
      have hp_ne : p₁ ≠ p₂ := fun h ↦ by
        have h1 := congrArg (R₂.orderEmbOfFin hR₂) h
        have e₁ : R₂.orderEmbOfFin hR₂ p₁ = k :=
          congrArg Subtype.val ((R₂.orderIsoOfFin hR₂).apply_symm_apply ⟨k, hk₂⟩)
        have e₂ : R₂.orderEmbOfFin hR₂ p₂ = j :=
          congrArg Subtype.val ((R₂.orderIsoOfFin hR₂).apply_symm_apply ⟨j, hj₂⟩)
        exact hjk (e₁.symm.trans (h1.trans e₂)).symm
      have hrow :
          (Matrix.of fun p q ↦ Function.update M k (M j) (R₂.orderEmbOfFin hR₂ p) q).row p₁ =
          (Matrix.of fun p q ↦ Function.update M k (M j) (R₂.orderEmbOfFin hR₂ p) q).row p₂ := by
        ext q
        have e₁ : R₂.orderEmbOfFin hR₂ p₁ = k :=
          congrArg Subtype.val ((R₂.orderIsoOfFin hR₂).apply_symm_apply ⟨k, hk₂⟩)
        have e₂ : R₂.orderEmbOfFin hR₂ p₂ = j :=
          congrArg Subtype.val ((R₂.orderIsoOfFin hR₂).apply_symm_apply ⟨j, hj₂⟩)
        simp [e₁, e₂, hjk]
      rw [minorDet_def]
      exact Matrix.det_zero_of_row_eq hp_ne hrow
    have hdet₁ : minorDet (Function.update M k (M j)) R₁ hR₁ ≠ 0 := by
      let f : Fin r → Fin n :=
        fun p ↦ if R₁.orderEmbOfFin hR₁ p = k then j else R₁.orderEmbOfFin hR₁ p
      have hf_inj : Function.Injective f := fun p q hpq ↦ by
        dsimp only [f] at hpq
        split_ifs at hpq with hp hq hq
        · exact (R₁.orderEmbOfFin hR₁).injective (hp.trans hq.symm)
        · exact (hj₁ (hpq ▸ Finset.orderEmbOfFin_mem R₁ hR₁ q)).elim
        · exact (hj₁ (hpq.symm ▸ Finset.orderEmbOfFin_mem R₁ hR₁ p)).elim
        · exact (R₁.orderEmbOfFin hR₁).injective hpq
      have hmat : (Matrix.of fun p q ↦ Function.update M k (M j) (R₁.orderEmbOfFin hR₁ p) q) =
          Matrix.of fun p q ↦ M (f p) q := by
        ext p q
        simp only [Matrix.of_apply, f]
        split_ifs with hp
        · simp [hp]
        · simp [hp]
      rw [minorDet_def, hmat]
      exact (TauCeti.inGeneralPosition_iff_det_ne_zero.mp hM) f hf_inj
    have hv₂ : minorDet (Function.update M k v) R₂ hR₂ ≠ 0 :=
      (inGeneralPosition_iff_minorDet_ne_zero _).mp hv R₂ hR₂
    have hev := congrArg (MvPolynomial.eval (M j)) h0
    simp only [pairPoly, ℓ, map_sub, map_mul, MvPolynomial.eval_C, eval_minorPoly,
      map_zero, hdet₂, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hev
    exact hev.elim hv₂ hdet₁
  let P₁ : MvPolynomial (Fin r) ℝ := ∏ R ∈ SubK, if h : R.card = r ∧ k ∈ R then ℓ R h.1 h.2 else 1
  let P₂ : MvPolynomial (Fin r) ℝ := ∏ R₁ ∈ SubK, ∏ R₂ ∈ SubK,
    if h : R₁.card = r ∧ R₂.card = r ∧ k ∈ R₁ ∧ k ∈ R₂ ∧ R₁ ≠ R₂ then
      pairPoly (M k) R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 *
        pairPoly w R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1
    else 1
  let Ptot : MvPolynomial (Fin r) ℝ := P₁ * P₂
  have hP₁ : P₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R _ ↦ by
    split_ifs with h
    · exact hℓ_ne R h.1 h.2
    · exact one_ne_zero
  have hP₂ : P₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R₁ _ ↦
    Finset.prod_ne_zero_iff.mpr fun R₂ _ ↦ by
      split_ifs with h
      · exact mul_ne_zero
          (hpair_ne (M k) (by simpa using hM) R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
          (hpair_ne w hw R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
      · exact one_ne_zero
  have hPtot : Ptot ≠ 0 := mul_ne_zero hP₁ hP₂
  obtain ⟨ε, hε_pos, hε⟩ := exists_radius_halfspace u c hwu
  obtain ⟨z, hz_box, hz_P⟩ :=
    exists_nonroot_in_box Ptot hPtot (fun j ↦ w j - ε) (fun j ↦ w j + ε)
      (fun j ↦ by linarith)
  have hzu : c < u ⬝ᵥ z :=
    hε z fun j ↦ abs_lt.mpr ⟨by linarith [(hz_box j).1], by linarith [(hz_box j).2]⟩
  have hz_P₁ : MvPolynomial.eval z P₁ ≠ 0 := fun h0 ↦ hz_P (by simp [Ptot, h0])
  have hz_P₂ : MvPolynomial.eval z P₂ ≠ 0 := fun h0 ↦ hz_P (by simp [Ptot, h0])
  have hz_ℓ : ∀ (R : Finset (Fin n)) (hR : R.card = r) (hk : k ∈ R),
      minorDet (Function.update M k z) R hR ≠ 0 := by
    intro R hR hk h0
    have hRmem : R ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR, hk⟩
    have hterm : MvPolynomial.eval z
        (if h : R.card = r ∧ k ∈ R then ℓ R h.1 h.2 else 1) = 0 := by
      have hh : R.card = r ∧ k ∈ R := ⟨hR, hk⟩
      rw [dite_eq_left hh]
      dsimp only [ℓ]
      rw [eval_minorPoly, h0]
    have hfac : MvPolynomial.eval z P₁ = 0 := by
      dsimp only [P₁]
      rw [map_prod]
      exact Finset.prod_eq_zero hRmem hterm
    exact hz_P₁ hfac
  have hz_gp : TauCeti.InGeneralPosition (Function.update M k z) := by
    rw [inGeneralPosition_iff_minorDet_ne_zero]
    intro R hR
    by_cases hk : k ∈ R
    · exact hz_ℓ R hR hk
    · rw [minorDet_update_of_notMem M z hR hk]
      exact (inGeneralPosition_iff_minorDet_ne_zero M).mp hM R hR
  have hz_gen : ∀ (v : Fin r → ℝ),
      (v = M k ∨ v = w) →
      ∀ (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r) (hR₂ : R₂.card = r),
      k ∈ R₁ → k ∈ R₂ → R₁ ≠ R₂ →
      minorDet (Function.update M k v) R₁ hR₁ * minorDet (Function.update M k z) R₂ hR₂ ≠
        minorDet (Function.update M k v) R₂ hR₂ * minorDet (Function.update M k z) R₁ hR₁ := by
    intro v hv R₁ R₂ hR₁ hR₂ hk₁ hk₂ hne heq
    have hR₁mem : R₁ ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_univ R₁, hR₁, hk₁⟩
    have hR₂mem : R₂ ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_univ R₂, hR₂, hk₂⟩
    have hpair_zero : MvPolynomial.eval z (pairPoly v R₁ R₂ hR₁ hR₂ hk₁ hk₂) = 0 := by
      dsimp only [pairPoly, ℓ]
      rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C,
        eval_minorPoly, eval_minorPoly, heq, sub_self]
    have hinner : MvPolynomial.eval z
        (if h : R₁.card = r ∧ R₂.card = r ∧ k ∈ R₁ ∧ k ∈ R₂ ∧ R₁ ≠ R₂ then
          pairPoly (M k) R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 *
            pairPoly w R₁ R₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1
        else 1) = 0 := by
      have hh : R₁.card = r ∧ R₂.card = r ∧ k ∈ R₁ ∧ k ∈ R₂ ∧ R₁ ≠ R₂ :=
        ⟨hR₁, hR₂, hk₁, hk₂, hne⟩
      rw [dite_eq_left hh, map_mul]
      rcases hv with rfl | rfl
      · rw [hpair_zero, zero_mul]
      · rw [hpair_zero, mul_zero]
    have hprod1 : MvPolynomial.eval z
        (∏ R₂' ∈ SubK, if h : R₁.card = r ∧ R₂'.card = r ∧ k ∈ R₁ ∧ k ∈ R₂' ∧ R₁ ≠ R₂' then
          pairPoly (M k) R₁ R₂' h.1 h.2.1 h.2.2.1 h.2.2.2.1 *
            pairPoly w R₁ R₂' h.1 h.2.1 h.2.2.1 h.2.2.2.1
        else 1) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero hR₂mem hinner
    have hprod2 : MvPolynomial.eval z P₂ = 0 := by
      dsimp only [P₂]
      rw [map_prod]
      exact Finset.prod_eq_zero hR₁mem hprod1
    exact hz_P₂ hprod2
  have hgen₁ : ∀ (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r) (hR₂ : R₂.card = r),
      k ∈ R₁ → k ∈ R₂ → R₁ ≠ R₂ →
      minorDet (Function.update M k (M k)) R₁ hR₁ * minorDet (Function.update M k z) R₂ hR₂ ≠
        minorDet (Function.update M k (M k)) R₂ hR₂ * minorDet (Function.update M k z) R₁ hR₁ :=
    hz_gen (M k) (Or.inl rfl)
  have hgen₂ : ∀ (R₁ R₂ : Finset (Fin n)) (hR₁ : R₁.card = r) (hR₂ : R₂.card = r),
      k ∈ R₁ → k ∈ R₂ → R₁ ≠ R₂ →
      minorDet (Function.update M k z) R₁ hR₁ * minorDet (Function.update M k w) R₂ hR₂ ≠
        minorDet (Function.update M k z) R₂ hR₂ * minorDet (Function.update M k w) R₁ hR₁ := by
    intro R₁ R₂ hR₁ hR₂ hk₁ hk₂ hne heq
    exact hz_gen w (Or.inr rfl) R₁ R₂ hR₁ hR₂ hk₁ hk₂ hne (by simpa [mul_comm] using heq.symm)
  obtain ⟨U₁, C₁, hC₁u, hU₁_same⟩ := segment_chain_of_generic M k (M k) z u c
    (by simpa using hM) hz_gp hgen₁ U (by simpa using hU_same) hUu
    (fun i _ ↦ hMu i) (hMu k) hzu
  obtain ⟨U₂, C₂, hC₂u, hU₂_same⟩ := segment_chain_of_generic M k z w u c
    hz_gp hw hgen₂ U₁ hU₁_same hC₁u.right (fun i _ ↦ hMu i) hzu hwu
  exact ⟨U₂, C₁.trans C₂, hC₁u.trans hC₂u, hU₂_same⟩

private lemma exists_halfspace_offset_mutationChain {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (u : Fin r → ℝ) (c : ℝ)
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVu : ∀ i : Fin n, c < u ⬝ᵥ V i) (hWu : ∀ i : Fin n, c < u ⬝ᵥ W i) :
    ∃ C : MutationChain V W, C.AllInHalfspaceOffset u c := by
  classical
  have hn : 1 ≤ n := by omega
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_sameMinorSign_halfspace hn W hW u c hWu
  let mix (W' : Fin n → Fin r → ℝ) (m : ℕ) (i : Fin n) : Fin r → ℝ :=
    if i.val < m then W' i else V i
  have hseq : ∀ m ≤ n, ∃ W' : Fin n → Fin r → ℝ,
      (∀ i : Fin n, i.val < m → ∀ j : Fin r, |W' i j - W i j| < δ) ∧
      (∀ k ≤ m, TauCeti.InGeneralPosition (mix W' k)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨W, fun i hi ↦ by omega, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [mix] using hV
    | succ m ih =>
      intro hm_le
      obtain ⟨W', hW'_box, hW'_gp⟩ := ih (Nat.le_of_succ_le hm_le)
      let i₀ : Fin n := ⟨m, hm_le⟩
      let M : Fin n → Fin r → ℝ := mix W' m
      have hM : TauCeti.InGeneralPosition M := hW'_gp m (le_refl m)
      let SubK : Finset (Finset (Fin n)) := Finset.univ.filter fun R ↦ R.card = r ∧ i₀ ∈ R
      let P : MvPolynomial (Fin r) ℝ := ∏ R ∈ SubK,
        if h : R.card = r ∧ i₀ ∈ R then minorPoly M i₀ R h.1 h.2 else 1
      have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun R _ ↦ by
        split_ifs with h
        · intro h0
          have hev := congrArg (MvPolynomial.eval (M i₀)) h0
          rw [eval_minorPoly, map_zero, Function.update_eq_self] at hev
          exact (inGeneralPosition_iff_minorDet_ne_zero M).mp hM R h.1 hev
        · exact one_ne_zero
      obtain ⟨y, hy_box, hy_P⟩ := exists_nonroot_in_box P hP
        (fun j ↦ W i₀ j - δ) (fun j ↦ W i₀ j + δ) (fun j ↦ by linarith)
      let W'' : Fin n → Fin r → ℝ := Function.update W' i₀ y
      have hmix_lt : ∀ k ≤ m, mix W'' k = mix W' k := fun k hk ↦ by
        ext i j
        dsimp only [mix, W'']
        split_ifs with hi
        · have hine : i ≠ i₀ := fun h ↦ by simp [i₀, h] at hi; omega
          simp [hine]
        · rfl
      have hmix_succ : mix W'' (m + 1) = Function.update M i₀ y := by
        ext i j
        dsimp only [mix, M, W'']
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hine : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          by_cases hlt : i.val < m
          · have hlt1 : i.val < m + 1 := by omega
            simp [hlt, hlt1, hi]
          · have hlt1 : ¬ i.val < m + 1 := by omega
            simp [hlt, hlt1, hi]
      refine ⟨W'', fun i hi j ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases heq : i = i₀
        · subst heq
          simpa [W''] using abs_lt.mpr ⟨by linarith [(hy_box j).1], by linarith [(hy_box j).2]⟩
        · have him : i.val < m := by
            have hval : i.val ≠ m := fun h ↦ heq (Fin.ext h)
            omega
          simpa [W'', heq] using hW'_box i him j
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hlt | rfl
        · rw [hmix_lt k (Nat.le_of_lt_succ hlt)]
          exact hW'_gp k (Nat.le_of_lt_succ hlt)
        · rw [hmix_succ, inGeneralPosition_iff_minorDet_ne_zero]
          intro R hR
          by_cases hi₀ : i₀ ∈ R
          · intro h0
            have hRmem : R ∈ SubK := Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR, hi₀⟩
            have hterm : MvPolynomial.eval y
                (if h : R.card = r ∧ i₀ ∈ R then minorPoly M i₀ R h.1 h.2 else 1) = 0 := by
              have hh : R.card = r ∧ i₀ ∈ R := ⟨hR, hi₀⟩
              rw [dite_eq_left hh, eval_minorPoly, h0]
            have hfac : MvPolynomial.eval y P = 0 := by
              dsimp only [P]
              rw [map_prod]
              exact Finset.prod_eq_zero hRmem hterm
            exact hy_P hfac
          · rw [minorDet_update_of_notMem M y hR hi₀]
            exact (inGeneralPosition_iff_minorDet_ne_zero M).mp hM R hR
  obtain ⟨W', hW'_box, hW'_gp⟩ := hseq n (le_refl n)
  obtain ⟨hW'_same, hW'u⟩ := hδ W' fun i j ↦ hW'_box i i.isLt j
  have hchain_seq : ∀ m ≤ n, ∃ U : Fin n → Fin r → ℝ, ∃ C : MutationChain V U,
      C.AllInHalfspaceOffset u c ∧ SameMinorSign U (mix W' m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hmix0 : mix W' 0 = V := by ext i j; simp [mix]
      rw [hmix0]
      exact ⟨V, .refl V hV, hVu, SameMinorSign.refl hV⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨U, C₁, hC₁u, hU_same⟩ := ih (Nat.le_of_succ_le hm_le)
      let i₀ : Fin n := ⟨m, hm_le⟩
      have hM : TauCeti.InGeneralPosition (mix W' m) := hW'_gp m (Nat.le_of_succ_le hm_le)
      have hM_succ : mix W' (m + 1) = Function.update (mix W' m) i₀ (W' i₀) := by
        ext i j
        dsimp only [mix]
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hine : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          by_cases hlt : i.val < m
          · have hlt1 : i.val < m + 1 := by omega
            simp [hlt, hlt1, hi]
          · have hlt1 : ¬ i.val < m + 1 := by omega
            simp [hlt, hlt1, hi]
      have hMu : ∀ i : Fin n, c < u ⬝ᵥ mix W' m i := fun i ↦ by
        dsimp only [mix]; split_ifs
        · exact hW'u i
        · exact hVu i
      rw [hM_succ]
      obtain ⟨U', C₂, hC₂u, hU'_same⟩ := two_segment_chain_update (mix W' m) hM i₀
        (W' i₀) (by rw [← hM_succ]; exact hW'_gp (m + 1) hm_le) u c hMu (hW'u i₀)
        U hU_same hC₁u.right
      exact ⟨U', C₁.trans C₂, hC₁u.trans hC₂u, hU'_same⟩
  obtain ⟨U_n, C_n, hC_nu, hU_n_W'⟩ := hchain_seq n (le_refl n)
  have hmix_n : mix W' n = W' := by ext i j; simp [mix, i.isLt]
  rw [hmix_n] at hU_n_W'
  have hU_n_W : SameMinorSign U_n W := hU_n_W'.trans hW'_same
  have hUnW := (sameMinorSign_def U_n W).mp hU_n_W
  have hU_nu : ∀ i : Fin n, c < u ⬝ᵥ U_n i := hC_nu.right
  -- Bridge `U_n` (`SameMinorSign U_n W`) to `W`
  let i₀ : Fin n := ⟨0, hn⟩
  have hcard_erase : r - 1 ≤ (Finset.univ.erase i₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_erase
  have hi₀_nmem : i₀ ∉ S := fun h ↦ (Finset.mem_erase.mp (hS_sub h)).1 rfl
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hs₀_ne : s₀ ≠ i₀ := fun h ↦ hi₀_nmem (h ▸ hs₀)
  let R₀ : Finset (Fin n) := insert i₀ S
  have hR₀ : R₀.card = r := by
    rw [Finset.card_insert_of_notMem hi₀_nmem, hS_card]; omega
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_radius_halfspace u c (hU_nu s₀)
  let badRatio (R : Finset (Fin n)) : ℝ :=
    if h : R.card = r ∧ i₀ ∈ R then
      minorDet (Function.update U_n i₀ (U_n s₀)) R h.1 / minorDet U_n R h.1
    else 0
  let posRatios : Finset ℝ := (Finset.univ.image badRatio).filter (0 < ·)
  let ε₂ : ℝ := (insert ε₁ posRatios).min' (Finset.insert_nonempty _ _)
  have hε₂_pos : 0 < ε₂ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hε₁_pos
    · exact (Finset.mem_filter.mp hx').2
  let maxU : ℝ := (Finset.univ : Finset (Fin r)).sup'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |U_n i₀ j|) + 1
  have hmaxU_pos : 0 < maxU := by
    have h0 : 0 ≤ (Finset.univ : Finset (Fin r)).sup'
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ |U_n i₀ j|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j ↦ |U_n i₀ j|) (Finset.mem_univ ⟨0, by omega⟩))
    linarith
  let ε : ℝ := min (ε₂ / 2) (ε₁ / (2 * maxU))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hε₁_pos (by linarith))
  let q : Fin r → ℝ := U_n s₀ - ε • U_n i₀
  have hqu : c < u ⬝ᵥ q := by
    refine hε₁ q fun j ↦ ?_
    have hj_le : |U_n i₀ j| < maxU := by
      have hle := Finset.le_sup' (fun j ↦ |U_n i₀ j|) (Finset.mem_univ j)
      linarith
    have hbound : ε * |U_n i₀ j| ≤ ε₁ / 2 := by
      calc ε * |U_n i₀ j|
          ≤ (ε₁ / (2 * maxU)) * maxU := mul_le_mul (min_le_right _ _) (le_of_lt hj_le)
            (abs_nonneg _) (le_of_lt (div_pos hε₁_pos (by linarith)))
        _ = ε₁ / 2 := by field_simp [ne_of_gt hmaxU_pos]
    have hsub : q j - U_n s₀ j = -(ε * U_n i₀ j) := by simp [q]
    rw [hsub, abs_neg, abs_mul, abs_of_pos hε_pos]
    linarith
  have hq_gp : TauCeti.InGeneralPosition (Function.update U_n i₀ q) := by
    rw [inGeneralPosition_iff_minorDet_ne_zero]
    intro R hR
    by_cases hi₀ : i₀ ∈ R
    · have hlin : minorDet (Function.update U_n i₀ q) R hR =
          minorDet (Function.update U_n i₀ (U_n s₀)) R hR - ε * minorDet U_n R hR := by
        simpa [q, Function.update_eq_self] using
          minorDet_update_sub_smul U_n i₀ (U_n s₀) (U_n i₀) ε R hR hi₀
      have hden_ne : minorDet U_n R hR ≠ 0 :=
        (inGeneralPosition_iff_minorDet_ne_zero U_n).mp hUnW.1 R hR
      intro h0
      rw [hlin] at h0
      have hε_eq : ε = badRatio R := by
        have hbad : badRatio R =
            minorDet (Function.update U_n i₀ (U_n s₀)) R hR / minorDet U_n R hR :=
          dite_eq_left ⟨hR, hi₀⟩
        rw [hbad, eq_div_iff hden_ne]
        linarith
      have hε_lt : ε < ε₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_mem : badRatio R ∈ posRatios :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ R), hε_eq ▸ hε_pos⟩
      have hle : ε₂ ≤ badRatio R :=
        Finset.min'_le _ _ (Finset.mem_insert_of_mem hε_mem)
      linarith
    · rw [minorDet_update_of_notMem U_n q hR hi₀]
      exact (inGeneralPosition_iff_minorDet_ne_zero U_n).mp hUnW.1 R hR
  have hR₀_opp : SignType.sign (minorDet (Function.update U_n i₀ q) R₀ hR₀) =
      -SignType.sign (minorDet U_n R₀ hR₀) := by
    have hs₀_R₀ : s₀ ∈ R₀ := Finset.mem_insert_of_mem hs₀
    have hi₀_R₀ : i₀ ∈ R₀ := Finset.mem_insert_self i₀ S
    have hzero : minorDet (Function.update U_n i₀ (U_n s₀)) R₀ hR₀ = 0 := by
      let p₁ : Fin r := (R₀.orderIsoOfFin hR₀).symm ⟨i₀, hi₀_R₀⟩
      let p₂ : Fin r := (R₀.orderIsoOfFin hR₀).symm ⟨s₀, hs₀_R₀⟩
      have hp_ne : p₁ ≠ p₂ := fun h ↦ by
        have h1 := congrArg (R₀.orderEmbOfFin hR₀) h
        have e₁ : R₀.orderEmbOfFin hR₀ p₁ = i₀ :=
          congrArg Subtype.val ((R₀.orderIsoOfFin hR₀).apply_symm_apply ⟨i₀, hi₀_R₀⟩)
        have e₂ : R₀.orderEmbOfFin hR₀ p₂ = s₀ :=
          congrArg Subtype.val ((R₀.orderIsoOfFin hR₀).apply_symm_apply ⟨s₀, hs₀_R₀⟩)
        exact hs₀_ne (e₁.symm.trans (h1.trans e₂)).symm
      have hrow : (Matrix.of fun p j ↦
            Function.update U_n i₀ (U_n s₀) (R₀.orderEmbOfFin hR₀ p) j).row p₁ =
          (Matrix.of fun p j ↦
            Function.update U_n i₀ (U_n s₀) (R₀.orderEmbOfFin hR₀ p) j).row p₂ := by
        ext j
        have e₁ : R₀.orderEmbOfFin hR₀ p₁ = i₀ :=
          congrArg Subtype.val ((R₀.orderIsoOfFin hR₀).apply_symm_apply ⟨i₀, hi₀_R₀⟩)
        have e₂ : R₀.orderEmbOfFin hR₀ p₂ = s₀ :=
          congrArg Subtype.val ((R₀.orderIsoOfFin hR₀).apply_symm_apply ⟨s₀, hs₀_R₀⟩)
        simp [e₁, e₂, hs₀_ne]
      rw [minorDet_def]
      exact Matrix.det_zero_of_row_eq hp_ne hrow
    have hlin : minorDet (Function.update U_n i₀ q) R₀ hR₀ = -ε * minorDet U_n R₀ hR₀ := by
      have h := minorDet_update_sub_smul U_n i₀ (U_n s₀) (U_n i₀) ε R₀ hR₀ hi₀_R₀
      simp only [Function.update_eq_self, hzero, zero_sub] at h
      simpa [neg_mul] using h
    rw [hlin, sign_mul, sign_neg (neg_lt_zero.mpr hε_pos), neg_one_mul]
  obtain ⟨U_end, C_bridge, hC_bu, hU_end_same⟩ := two_segment_chain_update U_n hUnW.1 i₀
    q hq_gp u c hU_nu hqu U_n (SameMinorSign.refl hUnW.1) hU_nu
  cases C_bridge with
  | refl _ _ =>
    exfalso
    have h1 := ((sameMinorSign_def _ _).mp hU_end_same).2.2 R₀ hR₀
    rw [hR₀_opp] at h1
    have hne : SignType.sign (minorDet U_n R₀ hR₀) ≠ 0 :=
      sign_ne_zero.mpr ((inGeneralPosition_iff_minorDet_ne_zero U_n).mp hUnW.1 R₀ hR₀)
    exact hne (SignType.self_eq_neg_iff.mp h1)
  | @step _ U₁ _ R₁ hR₁ hmut rest =>
    have hU₁u : ∀ i : Fin n, c < u ⬝ᵥ U₁ i := hC_bu.2.left
    have hmut' := (isSingleMutation_def U_n U₁ R₁ hR₁).mp hmut
    have hmut_back : IsSingleMutation U₁ W R₁ hR₁ := by
      refine (isSingleMutation_def U₁ W R₁ hR₁).mpr
        ⟨hmut'.2.1, hW, ?_, fun R' hR' hne ↦ ?_⟩
      · rw [← hUnW.2.2 R₁ hR₁, hmut'.2.2.1, neg_neg]
      · rw [← hUnW.2.2 R' hR', hmut'.2.2.2 R' hR' hne]
    exact ⟨C_n.trans (.step hmut (.step hmut_back (.refl W hW))),
      hC_nu.trans ⟨hU_nu, hU₁u, hWu⟩⟩

/-- If `2 ≤ r ≤ n` and `V, W` are configurations in general position both lying in the same open
linear halfspace `{x | 0 < u ⬝ᵥ x}`, there is a mutation chain from `V` to `W` whose every
intermediate configuration stays in `{x | 0 < u ⬝ᵥ x}`. -/
theorem exists_halfspace_mutationChain {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (u : Fin r → ℝ)
    (hV : TauCeti.InGeneralPosition V) (hW : TauCeti.InGeneralPosition W)
    (hVu : ∀ i : Fin n, 0 < u ⬝ᵥ V i) (hWu : ∀ i : Fin n, 0 < u ⬝ᵥ W i) :
    ∃ C : MutationChain V W, C.AllInHalfspace u := by
  obtain ⟨C, hCu⟩ := exists_halfspace_offset_mutationChain hr hrn u 0 hV hW hVu hWu
  exact ⟨C, (allInHalfspaceOffset_zero_iff C).mp hCu⟩

private lemma minorDet_rank_one {n : ℕ} (X : Fin n → Fin 1 → ℝ) (i : Fin n) :
    minorDet X {i} (Finset.card_singleton i) = X i 0 := by
  rw [minorDet_def]
  have hemb : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i := by
    have hmem := Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) (Finset.card_singleton i) 0
    exact Finset.mem_singleton.mp hmem
  rw [Matrix.det_unique]
  simp

private lemma inGeneralPosition_rank_one_iff {n : ℕ} (X : Fin n → Fin 1 → ℝ) :
    TauCeti.InGeneralPosition X ↔ ∀ i : Fin n, X i 0 ≠ 0 := by
  rw [inGeneralPosition_iff_minorDet_ne_zero]
  constructor
  · intro h i
    have h1 := h {i} (Finset.card_singleton i)
    rwa [minorDet_rank_one] at h1
  · intro h R hR
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hR
    rw [minorDet_rank_one]
    exact h i

private lemma isSingleMutation_update_neg_rank_one {n : ℕ} {X : Fin n → Fin 1 → ℝ}
    (hX : TauCeti.InGeneralPosition X) (i : Fin n) :
    IsSingleMutation X (Function.update X i (-X i)) {i} (Finset.card_singleton i) := by
  have hX0 := (inGeneralPosition_rank_one_iff X).mp hX
  have hU_gp : TauCeti.InGeneralPosition (Function.update X i (-X i)) := by
    rw [inGeneralPosition_rank_one_iff]
    intro j
    by_cases hj : j = i
    · subst hj; simp [hX0 j]
    · simp [hj, hX0 j]
  refine (isSingleMutation_def _ _ _ _).mpr ⟨hX, hU_gp, ?_, fun R' hR' hne ↦ ?_⟩
  · rw [minorDet_rank_one, minorDet_rank_one]
    simp [sign_neg_real]
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hR'
    have hji : j ≠ i := fun h ↦ hne (congrArg (fun x ↦ ({x} : Finset (Fin n))) h)
    rw [minorDet_rank_one, minorDet_rank_one]
    simp [hji]

/-- Connectedness of the space of general-position configurations (`1 ≤ r ≤ n`): any two
configurations in general position are linked by a finite chain of single mutations. -/
theorem exists_mutationChain {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {V W : Fin n → Fin r → ℝ} (hV : TauCeti.InGeneralPosition V)
    (hW : TauCeti.InGeneralPosition W) : Nonempty (MutationChain V W) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hV0 := (inGeneralPosition_rank_one_iff V).mp hV
    have hW0 := (inGeneralPosition_rank_one_iff W).mp hW
    let V' : Fin n → Fin 1 → ℝ := fun i ↦
      if SignType.sign (V i 0) = SignType.sign (W i 0) then V i else -V i
    let mix (m : ℕ) (i : Fin n) : Fin 1 → ℝ := if i.val < m then V' i else V i
    have hchain_seq : ∀ m ≤ n, ∃ C : MutationChain V (mix m), True := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : mix 0 = V := by ext i j; simp [mix]
        rw [h0]
        exact ⟨.refl V hV, trivial⟩
      | succ m ih =>
        intro hm_le
        obtain ⟨C₁, _⟩ := ih (Nat.le_of_succ_le hm_le)
        let i₀ : Fin n := ⟨m, hm_le⟩
        by_cases hsg : SignType.sign (V i₀ 0) = SignType.sign (W i₀ 0)
        · have hmix_eq : mix (m + 1) = mix m := by
            ext i j
            dsimp only [mix, V']
            by_cases hi : i = i₀
            · subst hi; simp [i₀, hsg]
            · have hine : i.val ≠ m := fun h ↦ hi (Fin.ext h)
              by_cases hlt : i.val < m
              · have hlt1 : i.val < m + 1 := by omega
                simp [hlt, hlt1]
              · have hlt1 : ¬ i.val < m + 1 := by omega
                simp [hlt, hlt1]
          rw [hmix_eq]
          exact ⟨C₁, trivial⟩
        · have hmix_eq : mix (m + 1) = Function.update (mix m) i₀ (-mix m i₀) := by
            ext i j
            dsimp only [mix, V']
            by_cases hi : i = i₀
            · subst hi; simp [i₀, hsg]
            · have hine : i.val ≠ m := fun h ↦ hi (Fin.ext h)
              by_cases hlt : i.val < m
              · have hlt1 : i.val < m + 1 := by omega
                simp [hlt, hlt1, hi]
              · have hlt1 : ¬ i.val < m + 1 := by omega
                simp [hlt, hlt1, hi]
          rw [hmix_eq]
          have hstep := isSingleMutation_update_neg_rank_one C₁.inGeneralPosition_right i₀
          exact ⟨C₁.trans (.step hstep (.refl _ ((isSingleMutation_def _ _ _ _).mp hstep).2.1)),
            trivial⟩
    obtain ⟨C₁, _⟩ := hchain_seq n (le_refl n)
    have hmix_n : mix n = V' := by ext i j; simp [mix, i.isLt]
    rw [hmix_n] at C₁
    have hV'_gp : TauCeti.InGeneralPosition V' := C₁.inGeneralPosition_right
    have hSame : SameMinorSign V' W := by
      refine (sameMinorSign_def V' W).mpr ⟨hV'_gp, hW, fun R hR ↦ ?_⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hR
      rw [minorDet_rank_one, minorDet_rank_one]
      dsimp only [V']
      split_ifs with hsg
      · exact hsg
      · rw [Pi.neg_apply, sign_neg_real]
        have hVi_ne := hV0 i
        have hWi_ne := hW0 i
        cases h1 : SignType.sign (V i 0) with
        | zero => exact (hVi_ne (sign_eq_zero_iff.mp h1)).elim
        | pos =>
          cases h2 : SignType.sign (W i 0) with
          | zero => exact (hWi_ne (sign_eq_zero_iff.mp h2)).elim
          | pos => exact (hsg (h1.trans h2.symm)).elim
          | neg => rfl
        | neg =>
          cases h2 : SignType.sign (W i 0) with
          | zero => exact (hWi_ne (sign_eq_zero_iff.mp h2)).elim
          | pos => rfl
          | neg => exact (hsg (h1.trans h2.symm)).elim
    let i₀ : Fin n := ⟨0, hrn⟩
    let U₁ : Fin n → Fin 1 → ℝ := Function.update V' i₀ (-V' i₀)
    have h₁ : IsSingleMutation V' U₁ {i₀} (Finset.card_singleton i₀) :=
      isSingleMutation_update_neg_rank_one hV'_gp i₀
    have h₁' := (isSingleMutation_def _ _ _ _).mp h₁
    have hSame' := (sameMinorSign_def V' W).mp hSame
    have h₂ : IsSingleMutation U₁ W {i₀} (Finset.card_singleton i₀) := by
      refine (isSingleMutation_def _ _ _ _).mpr ⟨h₁'.2.1, hW, ?_, fun R' hR' hne ↦ ?_⟩
      · rw [← hSame'.2.2 {i₀} (Finset.card_singleton i₀), h₁'.2.2.1, neg_neg]
      · rw [← hSame'.2.2 R' hR', h₁'.2.2.2 R' hR' hne]
    exact ⟨C₁.trans (.step h₁ (.step h₂ (.refl W hW)))⟩
  · obtain ⟨C, _⟩ := exists_halfspace_offset_mutationChain hr2 hrn 0 (-1) hV hW
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    exact ⟨C⟩

end Connectedness

end Papers.arxiv_2504_07752
end
