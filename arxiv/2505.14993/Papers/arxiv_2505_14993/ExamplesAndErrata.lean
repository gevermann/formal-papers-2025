module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Ziad Alkhoury, Guillaume
   Mercère, "On the equivalence between functionally affine LPV state-space representations and
   LFT models", arXiv:2505.14993, https://arxiv.org/abs/2505.14993. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14993.Defs
public import Papers.arxiv_2505_14993.FactoredPsi

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Verified Errata Counterexamples

Concrete polynomial (`ex:polynom`), rational (`ex:FALPVtoDiagDzw`), algebraic isomorphism
(`example2`), and 4D non-equivalent LFT (`example3`) examples together with standard-Lean-axiom
counterexamples and non-vacuity witnesses for every verified source erratum in `arXiv:2505.14993`.
-/

public section

namespace Papers.arxiv_2505_14993

open RobustControl Dynamics
open scoped Matrix Kronecker Matrix.Norms.L2Operator

private lemma deltaConst_mulVec' {ι : Type*} {S_bar : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S_bar i)] [∀ i, DecidableEq (S_bar i)] (p : ι → ℝ)
    (v : (Σ i, S_bar i) → ℝ) : deltaConst S_bar p *ᵥ v = fun q ↦ p q.1 * v q := by
  ext q; rw [deltaConst_eq_diagonal, Matrix.mulVec_diagonal]

private lemma fin1_lft_isMinimal {α β : Type*} [Finite α]
    (M : DiscreteLFT Unit (fun _ ↦ Fin 1) α β ℝ) (u₀ : α) (hu : M.B ⟨(), 0⟩ u₀ ≠ 0)
    (y₀ : β) (hy : M.C y₀ ⟨(), 0⟩ ≠ 0) : M.IsMinimal := by
  have _ := Fintype.ofFinite α; rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
  refine ⟨(DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero _).mpr fun () v hv ↦ ?_,
    (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun () x hx ↦ ?_⟩
  · have h0 := congrFun (hv []) u₀; rw [DiscreteLFT.reachWord_nil] at h0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Pi.zero_apply,
      DiscreteLFT.blockB_apply] at h0
    ext a; fin_cases a; exact (mul_eq_zero.mp h0).resolve_right hu
  · have h0 := congrFun (hx []) y₀; rw [DiscreteLFT.obsWord_nil] at h0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply,
      DiscreteLFT.blockC_apply] at h0
    ext a; fin_cases a; exact (mul_eq_zero.mp h0).resolve_left hy

/-! ### 1. Polynomial basis example (`ex:polynom`) -/
section PolynomialExample

/-- Polynomial scheduling basis `ψ₁(p) = p` and `ψ₂(p) = p ^ 2` on `UnitHyperCube Unit`. -/
def polynomPsi (p : UnitHyperCube Unit) (l : Fin 2) : ℝ :=
  if l = 0 then p.1 () else (p.1 ()) ^ 2
theorem polynomPsi_def (p : UnitHyperCube Unit) :
    polynomPsi p = fun l ↦ if l = 0 then p.1 () else (p.1 ()) ^ 2 := by rfl
@[simp] lemma polynomPsi_zero (p : UnitHyperCube Unit) : polynomPsi p 0 = p.1 () := by rfl
@[simp] lemma polynomPsi_one (p : UnitHyperCube Unit) : polynomPsi p 1 = (p.1 ()) ^ 2 := by rfl

/-- Minimal 2-state discrete LFT realizing `(p, p ^ 2)`. -/
def polynomPsiM : DiscreteLFT Unit (fun _ ↦ Fin 2) (Fin 1) (Fin 2) ℝ where
  A := Matrix.of fun p q ↦ (!![(0 : ℝ), 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2
  B := Matrix.of fun p u ↦ (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) p.2 u
  C := Matrix.of fun i q ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i q.2; D := 0
@[simp] lemma polynomPsiM_blockA : polynomPsiM.blockA () () = !![(0 : ℝ), 0; 1, 0] := by
  ext a b; rw [DiscreteLFT.blockA_apply]; rfl
@[simp] lemma polynomPsiM_blockB : polynomPsiM.blockB () = !![(1 : ℝ); 0] := by
  ext a u; rw [DiscreteLFT.blockB_apply]; rfl
@[simp] lemma polynomPsiM_blockC : polynomPsiM.blockC () = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i a; rw [DiscreteLFT.blockC_apply]; rfl
@[simp] lemma polynomPsiM_D : polynomPsiM.D = 0 := by rfl

/-- Minimality of `polynomPsiM`. -/
theorem polynomPsiM_isMinimal : polynomPsiM.IsMinimal := by
  rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
  refine ⟨(DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero _).mpr fun () v hv ↦ ?_,
    (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun () x hx ↦ ?_⟩
  · have h0 := congrFun (hv []) 0; have h1 := congrFun (hv [()]) 0
    rw [DiscreteLFT.reachWord_nil, polynomPsiM_blockB] at h0
    rw [show [()] = ([] : List Unit) ++ [()] from rfl, DiscreteLFT.reachWord_append_singleton,
      DiscreteLFT.reachWord_nil, polynomPsiM_blockA, polynomPsiM_blockB] at h1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.mul_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    ext i; fin_cases i <;> assumption
  · have h0 := hx []; rwa [DiscreteLFT.obsWord_nil, polynomPsiM_blockC, Matrix.one_mulVec] at h0

/-- Repaired Lyapunov matrix `P = diag(2, 1)` certifying `polynomPsiM` stability. -/
theorem polynomPsiM_lyapunov_posDef : let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    P.PosDef ∧ (P - !![(0 : ℝ), 0; 1, 0]ᵀ * P * !![(0 : ℝ), 0; 1, 0]).PosDef := by
  intro P; have hdiff : P - !![(0 : ℝ), 0; 1, 0]ᵀ * P * !![(0 : ℝ), 0; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Matrix.diagonal]; norm_num
  exact ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, hdiff ▸ Matrix.PosDef.one⟩

/-- Strict quadratic stability of `polynomPsiM` using `P = diag(2, 1)`. -/
theorem polynomPsiM_isStable : polynomPsiM.IsStable := by
  rw [DiscreteLFT.isStable_iff]; let P : Unit → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ ↦ Matrix.diagonal ![2, 1]
  have hdiff : Matrix.blockDiagonal' P - polynomPsiM.Aᵀ * Matrix.blockDiagonal' P *
      polynomPsiM.A = 1 := by
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [P, polynomPsiM, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two,
        Function.swap]
    norm_num
  exact ⟨P, fun _ ↦ polynomPsiM_lyapunov_posDef.1, hdiff ▸ Matrix.PosDef.one⟩

/-- Closed-loop constant evaluation of `polynomPsiM` across all `p : Unit → ℝ`. -/
theorem polynomPsiM_evalConst (p : Unit → ℝ) :
    IsUnit (1 - polynomPsiM.A * deltaConst (fun _ ↦ Fin 2) p) ∧
      polynomPsiM.evalConst p = fun i _ ↦ if i = 0 then p () else (p ()) ^ 2 := by
  let N := polynomPsiM.A * deltaConst (fun _ ↦ Fin 2) p
  have hN2 : N * N = 0 := by ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; fin_cases a <;> fin_cases b <;>
    simp [N, Matrix.mul_apply, Fintype.sum_sigma, polynomPsiM, deltaConst_apply_eq]
  have hL : (1 + N) * (1 - N) = 1 := by
    rw [show (1 + N) * (1 - N) = 1 - N * N from by noncomm_ring, hN2, sub_zero]
  have hR : (1 - N) * (1 + N) = 1 := by
    rw [show (1 - N) * (1 + N) = 1 - N * N from by noncomm_ring, hN2, sub_zero]
  refine ⟨⟨⟨1 - N, 1 + N, hR, hL⟩, rfl⟩, ?_⟩
  rw [DiscreteLFT.evalConst_def, polynomPsiM_D, zero_add]
  change polynomPsiM.C * deltaConst (fun _ ↦ Fin 2) p * (1 - N)⁻¹ * polynomPsiM.B = _
  rw [Matrix.inv_eq_right_inv hR]; ext i j; fin_cases j; fin_cases i <;>
    simp [N, Matrix.mul_apply, Fintype.sum_sigma, polynomPsiM, deltaConst_apply_eq, sq]

/-- `polynomPsiM` is an `IsPsiRealization` of `polynomPsi`. -/
theorem polynomPsiM_isPsiRealization : IsPsiRealization polynomPsi polynomPsiM :=
  (isPsiRealization_iff polynomPsi polynomPsiM).mpr ⟨polynomPsiM_isMinimal, polynomPsiM_isStable,
    polynomPsiM_D, fun p ↦ by rw [(polynomPsiM_evalConst p.1).2]; ext l; fin_cases l <;> rfl⟩

/-- Formal input-output map of `polynomPsiM`. -/
theorem polynomPsiM_formalIO (ν : List Unit) : polynomPsiM.formalIO ν = match ν with
    | [] => 0 | [_] => !![(1 : ℝ); 0] | [_, _] => !![(0 : ℝ); 1] | _ :: _ :: _ :: _ => 0 := by
  rcases ν with _ | ⟨a, _ | ⟨b, _ | ⟨c, r3⟩⟩⟩
  · simp [polynomPsiM_D]
  · rw [DiscreteLFT.formalIO_singleton, polynomPsiM_blockC, polynomPsiM_blockB, Matrix.one_mul]
  · rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_nil, polynomPsiM_blockC, polynomPsiM_blockA, polynomPsiM_blockB,
      Matrix.one_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · cases a; cases b; cases c
    have hsq : polynomPsiM.blockA () () * polynomPsiM.blockA () () = 0 := by
      rw [polynomPsiM_blockA]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_cons, Matrix.mul_assoc (polynomPsiM.obsWord () r3), hsq,
      Matrix.mul_zero, Matrix.zero_mul]

/-- Auxiliary series `tildeS_Sigma polynomPsiM sys` for `ex:polynom`. -/
theorem tildeS_Sigma_polynomPsiM {P X U Y : Type*} (sys : AffineLPV P (Fin 2) X U Y ℝ)
    (ν : List Unit) : tildeS_Sigma polynomPsiM sys ν = match ν with
      | [] => 0 | [_] => sysBlockMatrix sys (some 0)
      | [_, _] => sysBlockMatrix sys (some 1) | _ :: _ :: _ :: _ => 0 := by
  rw [tildeS_Sigma_def, polynomPsiM_formalIO ν]; rcases ν with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp

/-- Canonical permutation equivalence separating `(X ⊕ X)` and `(U ⊕ U)` in `ex:polynom`. -/
def polynomKalmanEquiv (X U : Type*) : Fin 2 × (X ⊕ U) ≃ (X ⊕ X) ⊕ (U ⊕ U) where
  toFun | (0, Sum.inl x) => Sum.inl (Sum.inl x) | (0, Sum.inr u) => Sum.inr (Sum.inl u)
        | (1, Sum.inl x) => Sum.inl (Sum.inr x) | (1, Sum.inr u) => Sum.inr (Sum.inr u)
  invFun | Sum.inl (Sum.inl x) => (0, Sum.inl x) | Sum.inl (Sum.inr x) => (1, Sum.inl x)
         | Sum.inr (Sum.inl u) => (0, Sum.inr u) | Sum.inr (Sum.inr u) => (1, Sum.inr u)
  left_inv p := by rcases p with ⟨i, x | u⟩ <;> fin_cases i <;> rfl
  right_inv q := by rcases q with (x | x) | (u | u) <;> rfl

/-- Permutation matrix realizing `polynomKalmanEquiv X U`. -/
def polynomKalmanPerm (X U : Type*) [DecidableEq X] [DecidableEq U] :
    Matrix ((X ⊕ X) ⊕ (U ⊕ U)) (Fin 2 × (X ⊕ U)) ℝ :=
  Matrix.of fun r c ↦ if r = polynomKalmanEquiv X U c then 1 else 0

private lemma polynomKalmanPerm_mul_apply {X U α : Type*} [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U] (M : Matrix (Fin 2 × (X ⊕ U)) α ℝ)
    (r : (X ⊕ X) ⊕ (U ⊕ U)) (s : α) :
    (polynomKalmanPerm X U * M) r s = M ((polynomKalmanEquiv X U).symm r) s := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((polynomKalmanEquiv X U).symm r)]
  · simp [polynomKalmanPerm]
  · intro c hc; simp [polynomKalmanPerm, show r ≠ polynomKalmanEquiv X U c from
      fun h ↦ hc ((Equiv.symm_apply_eq _).mpr h).symm]

private lemma mul_polynomKalmanPerm_transpose_apply {X U α : Type*} [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U] (M : Matrix α (Fin 2 × (X ⊕ U)) ℝ) (r : α)
    (s : (X ⊕ X) ⊕ (U ⊕ U)) :
    (M * (polynomKalmanPerm X U)ᵀ) r s = M r ((polynomKalmanEquiv X U).symm s) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ((polynomKalmanEquiv X U).symm s)]
  · simp [polynomKalmanPerm]
  · intro c hc; simp [polynomKalmanPerm, show s ≠ polynomKalmanEquiv X U c from
      fun h ↦ hc ((Equiv.symm_apply_eq _).mpr h).symm]

/-- Orthogonality `Tᵀ * T = 1` and `T * Tᵀ = 1` for `polynomKalmanPerm`. -/
theorem polynomKalmanPerm_mul_transpose (X U : Type*) [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] : (polynomKalmanPerm X U)ᵀ * polynomKalmanPerm X U = 1 ∧
      polynomKalmanPerm X U * (polynomKalmanPerm X U)ᵀ = 1 :=
  ⟨by ext p q; rw [Matrix.mul_apply, Fintype.sum_eq_single (polynomKalmanEquiv X U p)]
      · simp [polynomKalmanPerm, (polynomKalmanEquiv X U).injective.eq_iff, Matrix.one_apply]
      · intro r hr; simp [polynomKalmanPerm, hr],
   by ext p q; rw [mul_polynomKalmanPerm_transpose_apply]
      simp [polynomKalmanPerm, Matrix.one_apply]⟩

/-- 4-by-4 block permutation matrix `T` and its involution identity `T * T = 1`. -/
def polynomKalmanT4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
theorem polynomKalmanT4_mul_self : polynomKalmanT4 * polynomKalmanT4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [polynomKalmanT4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Kalman block decomposition of `tildeM_Psi polynomPsiM sys` under `polynomKalmanPerm`. -/
theorem polynom_kalman_decomposition {P X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] (sys : AffineLPV P (Fin 2) X U Y ℝ)
    (hB0 : sys.B (some 0) = 0) (hB1 : sys.B (some 1) = 0) (hC0 : sys.C (some 0) = 0)
    (hC1 : sys.C (some 1) = 0) (hD0 : sys.D (some 0) = 0) (hD1 : sys.D (some 1) = 0) :
    let T := polynomKalmanPerm X U
    T * (tildeM_Psi polynomPsiM sys).blockA () () * Tᵀ = Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix X X ℝ) 0 1 0) 0 0
        (Matrix.fromBlocks (0 : Matrix U U ℝ) 0 1 0) ∧
      T * (tildeM_Psi polynomPsiM sys).blockB () = Matrix.of (fun r col ↦ match r with
        | Sum.inl r1 => Matrix.fromBlocks (1 : Matrix X X ℝ) (0 : Matrix X U ℝ) 0 0 r1 col
        | Sum.inr r2 => Matrix.fromBlocks (0 : Matrix U X ℝ) (1 : Matrix U U ℝ) 0 0 r2 col) ∧
      (tildeM_Psi polynomPsiM sys).blockC () * Tᵀ = Matrix.of (fun row s ↦ match s with
        | Sum.inl s1 =>
          Matrix.fromBlocks (sys.A (some 0)) (sys.A (some 1)) (0 : Matrix Y X ℝ) 0 row s1
        | Sum.inr _ => 0) := by
  intro T; refine ⟨?_, ?_, ?_⟩
  · ext r s; rw [mul_polynomKalmanPerm_transpose_apply, polynomKalmanPerm_mul_apply,
      DiscreteLFT.blockA_apply, tildeM_Psi_A, DiscreteLFT.kronRight_A]
    rcases r with (x | x) | (u | u) <;> rcases s with (x' | x') | (u' | u') <;>
      simp [polynomKalmanEquiv, polynomPsiM, Matrix.one_apply]
  · ext r col; rw [polynomKalmanPerm_mul_apply, DiscreteLFT.blockB_apply, tildeM_Psi_B]
    rcases r with (x | x) | (u | u) <;> cases col <;>
      simp [polynomKalmanEquiv, DiscreteLFT.kronRight_B, polynomPsiM, Matrix.one_apply]
  · ext row s; rw [mul_polynomKalmanPerm_transpose_apply, DiscreteLFT.blockC_apply, tildeM_Psi_C]
    rcases row with x | y <;> rcases s with (x' | x') | (u' | u') <;>
      simp [polynomKalmanEquiv, Matrix.mul_apply, Fintype.sum_prod_type, DiscreteLFT.kronRight_C,
        polynomPsiM, Matrix.one_apply, hB0, hB1, hC0, hC1, hD0, hD1]

/-- Reduced minimal, stable realization `M(Σ, ψ)` for `ex:polynom`. -/
def polynomM_psi {P X U Y : Type*} [DecidableEq X] (sys : AffineLPV P (Fin 2) X U Y ℝ) :
    DiscreteLFT Unit (fun _ ↦ X ⊕ X) (X ⊕ U) (X ⊕ Y) ℝ where
  A := Matrix.of fun p q ↦ Matrix.fromBlocks (0 : Matrix X X ℝ) 0 1 0 p.2 q.2
  B := Matrix.of fun p col ↦ Matrix.fromBlocks (1 : Matrix X X ℝ) (0 : Matrix X U ℝ) 0 0 p.2 col
  C := Matrix.of fun row q ↦
    Matrix.fromBlocks (sys.A (some 0)) (sys.A (some 1)) (0 : Matrix Y X ℝ) 0 row q.2
  D := 0

section PolynomMBlocks
variable {P X U Y : Type*} [DecidableEq X] (sys : AffineLPV P (Fin 2) X U Y ℝ)
@[simp] lemma polynomM_psi_blockA :
    (polynomM_psi sys).blockA () () = Matrix.fromBlocks (0 : Matrix X X ℝ) 0 1 0 := by
  ext a b; rw [DiscreteLFT.blockA_apply]; rfl
@[simp] lemma polynomM_psi_blockB : (polynomM_psi sys).blockB () =
    Matrix.fromBlocks (1 : Matrix X X ℝ) (0 : Matrix X U ℝ) 0 0 := by
  ext a col; rw [DiscreteLFT.blockB_apply]; rfl
@[simp] lemma polynomM_psi_blockC : (polynomM_psi sys).blockC () =
    Matrix.fromBlocks (sys.A (some 0)) (sys.A (some 1)) (0 : Matrix Y X ℝ) 0 := by
  ext row b; rw [DiscreteLFT.blockC_apply]; rfl
@[simp] lemma polynomM_psi_D : (polynomM_psi sys).D = 0 := by rfl
end PolynomMBlocks

/-- Minimality of `polynomM_psi sys` when `A₂` is invertible. -/
theorem polynomM_psi_isMinimal {P X U Y : Type*} [Fintype X] [DecidableEq X] [Finite U]
    (sys : AffineLPV P (Fin 2) X U Y ℝ) (hA2 : IsUnit (sys.A (some 1))) :
    (polynomM_psi sys).IsMinimal := by
  have _ := Fintype.ofFinite U; classical
  have hinj2 : Function.Injective (sys.A (some 1)).mulVec := by
    obtain ⟨B, hBA⟩ := hA2.exists_left_inv; intro x y h
    simpa [Matrix.mulVec_mulVec, hBA] using congrArg (B *ᵥ ·) h
  rw [DiscreteLFT.isMinimal_iff_isReachable_and_isObservable]
  refine ⟨(DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero _).mpr fun () v hv ↦ ?_,
    (DiscreteLFT.isObservable_iff_forall_mulVec_eq_zero _).mpr fun () x hx ↦ ?_⟩
  · have h0 := hv []; have h1 := hv [()]
    rw [DiscreteLFT.reachWord_nil, polynomM_psi_blockB] at h0
    rw [show [()] = ([] : List Unit) ++ [()] from rfl, DiscreteLFT.reachWord_append_singleton,
      DiscreteLFT.reachWord_nil, polynomM_psi_blockA, polynomM_psi_blockB] at h1
    ext s; rcases s with a | a
    · simpa [Matrix.vecMul, dotProduct, Matrix.one_apply] using congrFun h0 (Sum.inl a)
    · have ha := congrFun h1 (Sum.inl a)
      simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.one_apply,
        mul_zero, mul_ite, mul_one, Finset.sum_const_zero, add_zero, Pi.zero_apply] at ha
      simpa [Finset.sum_ite_eq'] using ha
  · have h0 := hx []; have h1 := hx [()]
    rw [DiscreteLFT.obsWord_nil, polynomM_psi_blockC] at h0
    rw [DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_nil, polynomM_psi_blockC,
      polynomM_psi_blockA] at h1
    have hx1 : ∀ a, x (Sum.inl a) = 0 := congrFun <| hinj2 <| by
      ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply] using congrFun h1 (Sum.inl a)
    have hx2 : ∀ a, x (Sum.inr a) = 0 := congrFun <| hinj2 <| by
      ext a; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hx1] using
        congrFun h0 (Sum.inl a)
    ext s; rcases s with a | a
    · exact hx1 a
    · exact hx2 a

/-- Strict quadratic stability of `polynomM_psi sys` via `P = diag(2 I_X, I_X)`. -/
theorem polynomM_psi_isStable {P X U Y : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P (Fin 2) X U Y ℝ) : (polynomM_psi sys).IsStable := by
  rw [DiscreteLFT.isStable_iff]; let Pmat : Unit → Matrix (X ⊕ X) (X ⊕ X) ℝ :=
    fun _ ↦ Matrix.diagonal (Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)))
  have hdiff : Matrix.blockDiagonal' Pmat - (polynomM_psi sys).Aᵀ * Matrix.blockDiagonal' Pmat *
        (polynomM_psi sys).A = 1 := by
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; simp only [Matrix.sub_apply, Matrix.blockDiagonal'_apply_eq,
      Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, Fintype.sum_unique, Pmat,
      Matrix.diagonal_apply, Matrix.one_apply, polynomM_psi, Matrix.of_apply]
    cases a <;> cases b <;> simp [Fintype.sum_sum_type, Matrix.one_apply, eq_comm];
      split_ifs <;> norm_num
  exact ⟨Pmat, fun _ ↦ Matrix.PosDef.diagonal fun s ↦ by cases s <;> norm_num,
    hdiff ▸ Matrix.PosDef.one⟩

/-- `polynomM_psi sys` realizes `tildeS_Sigma polynomPsiM sys` when `B_i = C_i = D_i = 0`. -/
theorem polynomM_psi_formalIO {P X U Y : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P (Fin 2) X U Y ℝ)
    (hB0 : sys.B (some 0) = 0) (hB1 : sys.B (some 1) = 0) (hC0 : sys.C (some 0) = 0)
    (hC1 : sys.C (some 1) = 0) (hD0 : sys.D (some 0) = 0) (hD1 : sys.D (some 1) = 0) :
    (polynomM_psi sys).formalIO = tildeS_Sigma polynomPsiM sys := by
  funext ν; rw [tildeS_Sigma_polynomPsiM]; rcases ν with _ | ⟨a, _ | ⟨b, _ | ⟨c, r3⟩⟩⟩
  · simp [polynomM_psi_D]
  · rw [DiscreteLFT.formalIO_singleton, polynomM_psi_blockC, polynomM_psi_blockB]
    ext r c; cases r <;> cases c <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hB0, hC0, hD0]
  · rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_nil, polynomM_psi_blockC, polynomM_psi_blockA, polynomM_psi_blockB]
    ext r c; cases r <;> cases c <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hB1, hC1, hD1]
  · cases a; cases b; cases c
    have hsq : (polynomM_psi sys).blockA () () * (polynomM_psi sys).blockA () () = 0 := by
      rw [polynomM_psi_blockA]; ext i j; cases i <;> cases j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_cons, Matrix.mul_assoc ((polynomM_psi sys).obsWord () r3), hsq,
      Matrix.mul_zero, Matrix.zero_mul]

/-- Closed-loop evaluation of `polynomM_psi sys` equals `∑ l, ψ_l(p) • sysBlockMatrix sys l`. -/
theorem polynomM_psi_evalConst {P X U Y : Type*} [Fintype X] [DecidableEq X] [Finite U] [Finite Y]
    (sys : AffineLPV P (Fin 2) X U Y ℝ)
    (hB0 : sys.B (some 0) = 0) (hB1 : sys.B (some 1) = 0) (hC0 : sys.C (some 0) = 0)
    (hC1 : sys.C (some 1) = 0) (hD0 : sys.D (some 0) = 0) (hD1 : sys.D (some 1) = 0)
    (p : UnitHyperCube Unit) :
    (polynomM_psi sys).evalConst p.1 = ∑ l : Fin 2, polynomPsi p l • sysBlockMatrix sys (some l) :=
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite Y
  (minimalStablePsiLFT_evalConst polynomPsiM_isPsiRealization sys (polynomM_psi_isStable sys)
    (polynomM_psi_formalIO sys hB0 hB1 hC0 hC1 hD0 hD1) p).2

/-- Trajectory verification for `polynomM_psi sys` with `z_tilde t = (x(t), p(t) x(t))`. -/
theorem polynomM_psi_isLFTSolution {X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    (sys : AffineLPV (UnitHyperCube Unit) (Fin 2) X U Y ℝ)
    (hbasis : sys.basis = fun l p ↦ polynomPsi p l) (hB0 : sys.B (some 0) = 0)
    (hB1 : sys.B (some 1) = 0) (hC0 : sys.C (some 0) = 0) (hC1 : sys.C (some 1) = 0)
    (hD0 : sys.D (some 0) = 0) (hD1 : sys.D (some 1) = 0)
    {x : ℕ → X → ℝ} {y : ℕ → Y → ℝ} {u : ℕ → U → ℝ} {p : ℕ → UnitHyperCube Unit}
    (htraj : sys.IsTrajectory x y u p) (hx0 : x 0 = 0) : IsLFTSolution sys (polynomM_psi sys) p x
      (fun t ⟨_, s⟩ ↦ Sum.elim (x t) (fun a ↦ (p t).1 () * x t a) s) y u := by
  rw [AffineLPV.isTrajectory_def] at htraj; rw [isLFTSolution_iff]
  refine ⟨hx0, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hxt := htraj.1 t; simp only [AffineLPV.matA_def, AffineLPV.matB_def, Fin.sum_univ_two,
      hB0, hB1, smul_zero, add_zero, hbasis] at hxt
    ext a; have ha := congrFun hxt a; rw [deltaConst_mulVec']
    simp only [polynomPsi_zero, polynomPsi_one, Pi.add_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fintype.sum_unique, Fintype.sum_sum_type, mathcalHx_apply, polynomM_psi, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr] at ha ⊢
    rw [ha]; simp only [show (default : Unit) = () from rfl, Finset.mul_sum, sq]
    congr 2; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  · ext ⟨⟨⟩, s⟩; rw [deltaConst_mulVec']
    cases s <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_sum_type,
      mathcalGx_apply, mathcalGu_apply, polynomM_psi, Matrix.one_apply]
  · have hyt := htraj.2 t; simp only [AffineLPV.matC_def, AffineLPV.matD_def, Fin.sum_univ_two,
      hC0, hC1, hD0, hD1, smul_zero, add_zero] at hyt
    ext b; rw [deltaConst_mulVec']; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fintype.sum_unique, Fintype.sum_sum_type, mathcalHy_apply, polynomM_psi] using congrFun hyt b

end PolynomialExample

/-! ### 2. Rational basis example (`ex:FALPVtoDiagDzw`) -/
section RationalExample

/-- Rational scheduling basis `ψ(p) = p / (1 - (1 / 2) * p)` on `UnitHyperCube Unit`. -/
noncomputable def ratPsi (p : UnitHyperCube Unit) (_ : Unit) : ℝ :=
  p.1 () / (1 - (1 / 2 : ℝ) * p.1 ())
theorem ratPsi_def (p : UnitHyperCube Unit) :
    ratPsi p = fun _ ↦ p.1 () / (1 - (1 / 2 : ℝ) * p.1 ()) := by rfl
@[simp] lemma ratPsi_apply (p : UnitHyperCube Unit) (l : Unit) :
    ratPsi p l = p.1 () / (1 - (1 / 2 : ℝ) * p.1 ()) := by rfl

/-- Minimal 1-state discrete LFT realizing `ratPsi`. -/
noncomputable def ratPsiM : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ where
  A := fun _ _ ↦ (1 / 2 : ℝ); B := fun _ _ ↦ 1; C := fun _ _ ↦ 1; D := 0
@[simp] lemma ratPsiM_blockA : ratPsiM.blockA () () = fun _ _ ↦ (1 / 2 : ℝ) := by
  ext a b; rw [DiscreteLFT.blockA_apply]; rfl
@[simp] lemma ratPsiM_blockB : ratPsiM.blockB () = 1 := by
  ext a u; fin_cases a; fin_cases u; rw [DiscreteLFT.blockB_apply]; rfl
@[simp] lemma ratPsiM_blockC : ratPsiM.blockC () = fun _ _ ↦ (1 : ℝ) := by
  ext i a; rw [DiscreteLFT.blockC_apply]; rfl
@[simp] lemma ratPsiM_D : ratPsiM.D = 0 := by rfl

/-- Minimality of `ratPsiM`. -/
theorem ratPsiM_isMinimal : ratPsiM.IsMinimal :=
  fin1_lft_isMinimal ratPsiM 0 (by simp [ratPsiM]) () (by simp [ratPsiM])

/-- Strict quadratic stability of `ratPsiM`. -/
theorem ratPsiM_isStable : ratPsiM.IsStable := by
  rw [DiscreteLFT.isStable_iff_forall_dotProduct_lt]
  refine ⟨fun _ ↦ 1, fun _ ↦ Matrix.PosDef.one, fun x hx ↦ ?_⟩
  have hx0 : x ⟨(), 0⟩ ≠ 0 := fun h ↦ hx (funext fun ⟨⟨⟩, a⟩ ↦ by fin_cases a; exact h)
  rw [show (fun _ : Unit ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 from rfl,
    Matrix.blockDiagonal'_one, Matrix.one_mulVec]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma, Fintype.sum_unique,
    Matrix.one_apply_eq, ratPsiM, show (default : Unit) = () from rfl,
    show (default : Fin 1) = 0 from rfl]; nlinarith [sq_pos_iff.mpr hx0]

/-- Closed-loop evaluation of `ratPsiM` whenever `1 - (1 / 2) * p () ≠ 0`. -/
theorem ratPsiM_evalConst (p : Unit → ℝ) (hp : 1 - (1 / 2 : ℝ) * p () ≠ 0) :
    ratPsiM.evalConst p () 0 = p () / (1 - (1 / 2 : ℝ) * p ()) := by
  let c : ℝ := 1 - (1 / 2 : ℝ) * p ()
  have h1 : 1 - ratPsiM.A * deltaConst (fun _ ↦ Fin 1) p = c • 1 := by
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; fin_cases a; fin_cases b; rw [Matrix.sub_apply, Matrix.mul_apply]
    simp [c, ratPsiM, Fintype.sum_sigma, deltaConst_apply_eq]
  have hR : (c • (1 : Matrix (Σ _ : Unit, Fin 1) (Σ _ : Unit, Fin 1) ℝ)) * (c⁻¹ • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hp, one_smul, Matrix.mul_one]
  rw [DiscreteLFT.evalConst_def, ratPsiM_D, zero_add, h1, Matrix.inv_eq_right_inv hR]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [Matrix.smul_apply, smul_eq_mul]; simp_rw [Matrix.mul_apply]
  simp [ratPsiM, Fintype.sum_sigma, deltaConst_apply_eq, div_eq_mul_inv, mul_comm, c]

/-- `ratPsiM` is an `IsPsiRealization` of `ratPsi`. -/
theorem ratPsiM_isPsiRealization : IsPsiRealization ratPsi ratPsiM :=
  (isPsiRealization_iff ratPsi ratPsiM).mpr ⟨ratPsiM_isMinimal, ratPsiM_isStable, ratPsiM_D,
    fun p ↦ by have hp : 1 - (1 / 2 : ℝ) * p.1 () ≠ 0 := by have := abs_le.mp (p.2 ()); linarith
               ext ⟨⟩; exact (ratPsiM_evalConst p.1 hp).symm⟩

/-- Formal input-output map of `ratPsiM` at `[]` and `List.replicate (k + 1) ()`. -/
theorem ratPsiM_formalIO_nil : ratPsiM.formalIO [] = 0 := by simp [ratPsiM_D]
theorem ratPsiM_formalIO_replicate (k : ℕ) :
    ratPsiM.formalIO (List.replicate (k + 1) ()) () 0 = (1 / 2 : ℝ) ^ k := by
  have hobs : ∀ m : ℕ, ratPsiM.obsWord () (List.replicate m ()) () 0 = (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => rw [List.replicate_zero, DiscreteLFT.obsWord_nil, ratPsiM_blockC]; simp
    | succ m ih => rw [List.replicate_succ, DiscreteLFT.obsWord_cons, Matrix.mul_apply,
        Fin.sum_univ_one, ih, ratPsiM_blockA, pow_succ]
  rw [List.replicate_succ, DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, Matrix.mul_apply,
    Fin.sum_univ_one, hobs, ratPsiM_blockB]; simp

/-- Reduced minimal, stable realization `M(Σ, ψ)` for `ex:FALPVtoDiagDzw`. -/
noncomputable def ratM_psi {P X U Y : Type*} [DecidableEq X] (sys : AffineLPV P Unit X U Y ℝ) :
    DiscreteLFT Unit (fun _ ↦ X) (X ⊕ U) (X ⊕ Y) ℝ where
  A := Matrix.of fun p q ↦ ((1 / 2 : ℝ) • (1 : Matrix X X ℝ)) p.2 q.2
  B := Matrix.of fun p col ↦ match col with
    | Sum.inl x => (1 : Matrix X X ℝ) p.2 x | Sum.inr _ => 0
  C := Matrix.of fun row q ↦ match row with
    | Sum.inl x => sys.A (some ()) x q.2 | Sum.inr _ => 0
  D := 0

private def finOneProdEquiv (X : Type*) : Fin 1 × X ≃ X where
  toFun p := p.2; invFun a := (0, a)
  left_inv p := by rcases p with ⟨i, a⟩; fin_cases i; rfl
  right_inv _ := rfl

/-- Connection between `factoredPsiLFT` from `FactoredPsi.lean` and `ratM_psi sys`. -/
theorem ratM_psi_isIso_factoredPsiLFT {P X U Y : Type*} [Fintype X] [DecidableEq X]
    (sys : AffineLPV P Unit X U Y ℝ) :
    let L : Matrix (X ⊕ Y) X ℝ := Matrix.of fun i j ↦ match i with
      | Sum.inl x => sys.A (some ()) x j | Sum.inr _ => 0
    let R : Matrix X (X ⊕ U) ℝ := Matrix.of fun x j ↦ match j with
      | Sum.inl x' => (1 : Matrix X X ℝ) x x' | Sum.inr _ => 0
    (factoredPsiLFT ratPsiM L R).IsIso (ratM_psi sys) := by
  intro L R
  have heq : (factoredPsiLFT ratPsiM L R).reindex (fun _ ↦ finOneProdEquiv X) = ratM_psi sys := by
    rw [DiscreteLFT.reindex_def]; ext1
    · ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; simp only [Matrix.reindex_apply, Equiv.sigmaCongrRight_symm,
        factoredPsiLFT_A, DiscreteLFT.kronRight_A]
      dsimp [Matrix.kronecker, Matrix.kroneckerMap, finOneProdEquiv, ratPsiM, ratM_psi]
      simp [Matrix.one_apply]
    · ext ⟨⟨⟩, a⟩ col; cases col <;> simp [Matrix.reindex_apply, Equiv.sigmaCongrRight_symm,
        factoredPsiLFT_B, ratPsiM, ratM_psi, finOneProdEquiv, R]
    · ext row ⟨⟨⟩, b⟩; cases row <;> simp [Matrix.reindex_apply, Equiv.sigmaCongrRight_symm,
        factoredPsiLFT_C, ratPsiM, ratM_psi, finOneProdEquiv, L]
    · simp [factoredPsiLFT_D, ratM_psi]
  rw [← heq]; exact DiscreteLFT.isIso_reindex _ _

/-- Minimality, stability, zero feedthrough, and formal IO equivalence for `ratM_psi sys`. -/
theorem ratM_psi_properties {P X U Y : Type*} [Fintype X] [DecidableEq X] [Finite U]
    (sys : AffineLPV P Unit X U Y ℝ) (hB : sys.B (some ()) = 0) (hC : sys.C (some ()) = 0)
    (hD : sys.D (some ()) = 0) (hinj : Function.Injective (sys.A (some ())).mulVec) :
    (ratM_psi sys).IsMinimal ∧ (ratM_psi sys).IsStable ∧ (ratM_psi sys).D = 0 ∧
      (ratM_psi sys).formalIO = tildeS_Sigma ratPsiM sys := by
  have hfac := factoredPsiLFT_special_zero_BCD ratPsiM_isMinimal ratPsiM_isStable ratPsiM_D sys
    hB hC hD hinj
  have hiso := ratM_psi_isIso_factoredPsiLFT sys
  exact ⟨hiso.isMinimal_iff.mp hfac.1, hiso.isStable_iff.mp hfac.2.1, rfl,
    hiso.formalIO_eq.symm.trans hfac.2.2.2⟩

/-- Closed-loop evaluation of `ratM_psi sys` on `UnitHyperCube Unit`. -/
theorem ratM_psi_evalConst {P X U Y : Type*} [Fintype X] [DecidableEq X] [Finite U] [Finite Y]
    (sys : AffineLPV P Unit X U Y ℝ) (hB : sys.B (some ()) = 0) (hC : sys.C (some ()) = 0)
    (hD : sys.D (some ()) = 0) (hinj : Function.Injective (sys.A (some ())).mulVec)
    (p : UnitHyperCube Unit) :
    (ratM_psi sys).evalConst p.1 = ∑ l : Unit, ratPsi p l • sysBlockMatrix sys (some l) := by
  have _ := Fintype.ofFinite U; have _ := Fintype.ofFinite Y
  have hprop := ratM_psi_properties sys hB hC hD hinj
  exact (minimalStablePsiLFT_evalConst ratPsiM_isPsiRealization sys hprop.2.1 hprop.2.2.2 p).2

/-- Trajectory verification for `ratM_psi sys` with `z_tilde t = (1 - (1 / 2) p(t))⁻¹ x(t)`. -/
theorem ratM_psi_isLFTSolution {X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    (sys : AffineLPV (UnitHyperCube Unit) Unit X U Y ℝ)
    (hbasis : sys.basis = fun l p ↦ ratPsi p l) (hB : sys.B (some ()) = 0)
    (hC : sys.C (some ()) = 0) (hD : sys.D (some ()) = 0)
    {x : ℕ → X → ℝ} {y : ℕ → Y → ℝ} {u : ℕ → U → ℝ} {p : ℕ → UnitHyperCube Unit}
    (htraj : sys.IsTrajectory x y u p) (hx0 : x 0 = 0) : IsLFTSolution sys (ratM_psi sys) p x
      (fun t ⟨_, a⟩ ↦ (1 - (1 / 2 : ℝ) * (p t).1 ())⁻¹ * x t a) y u := by
  rw [AffineLPV.isTrajectory_def] at htraj; rw [isLFTSolution_iff]
  refine ⟨hx0, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hxt := htraj.1 t; simp only [AffineLPV.matA_def, AffineLPV.matB_def, Fintype.sum_unique,
      show (default : Unit) = () from rfl, hB, smul_zero, add_zero, hbasis] at hxt
    ext a; have ha := congrFun hxt a; rw [deltaConst_mulVec']
    simp only [ratPsi_apply, div_eq_mul_inv, Pi.add_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique,
      mathcalHx_apply, ratM_psi, Matrix.of_apply] at ha ⊢
    rw [ha]; simp only [show (default : Unit) = () from rfl, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ext ⟨⟨⟩, a⟩
    have hne : 1 - (1 / 2 : ℝ) * (p t).1 () ≠ 0 := by have := abs_le.mp ((p t).2 ()); linarith
    have hne2 : 2 - (p t).1 () ≠ 0 := fun h ↦ hne (by linarith)
    rw [Pi.add_apply, Pi.add_apply, deltaConst_mulVec']
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique, mathcalGx_apply,
      mathcalGu_apply, ratM_psi, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero]; field_simp [hne, hne2]; ring
  · have hyt := htraj.2 t; simp only [AffineLPV.matC_def, AffineLPV.matD_def, Fintype.sum_unique,
      hC, hD, smul_zero, add_zero] at hyt
    ext b; rw [deltaConst_mulVec']; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fintype.sum_unique, mathcalHy_apply, ratM_psi] using congrFun hyt b

end RationalExample

/-! ### 3. `example2` and `example3` -/
section Examples2And3

/-- Intended polynomial basis for `example2`. -/
def example2Poly (p : Fin 2 → ℝ) : ℝ :=
  p 0 ^ 3 + p 1 * p 0 ^ 2 - 4 * p 0 ^ 2 - 4 * p 0 * p 1 + 3 * p 0 + 3 * p 1

/-- First AF-LPV system in `example2`. -/
noncomputable def example2Sys₁ :
    AffineLPV (UnitHyperCube (Fin 2)) (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℝ where
  basis := fun _ p ↦ example2Poly p.1
  A := Option.elim' !![1, 0; 0, 0] (fun _ ↦ !![1, 0; 2, 1])
  B := Option.elim' !![0; 1] (fun _ ↦ 0); C := Option.elim' !![1, 0] (fun _ ↦ 0); D := fun _ ↦ 0

/-- State transformation matrix `T = !![1, 2; 3, 4]`. -/
def example2T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
/-- Inverse state transformation matrix `T⁻¹` for `example2`. -/
noncomputable def example2Tinv : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 1; 3 / 2, -(1 / 2)]

/-- `example2T` is invertible with inverse `example2Tinv`. -/
theorem example2T_isUnit :
    example2T * example2Tinv = 1 ∧ example2Tinv * example2T = 1 ∧ IsUnit example2T := by
  have h1 : example2T * example2Tinv = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [example2T, example2Tinv, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  have h2 : example2Tinv * example2T = 1 := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [example2T, example2Tinv, Matrix.mul_apply, Fin.sum_univ_two]; all_goals norm_num
  exact ⟨h1, h2, ⟨⟨example2T, example2Tinv, h1, h2⟩, rfl⟩⟩

/-- Isomorphic transformed AF-LPV system in `example2`. -/
noncomputable def example2Sys₂ :
    AffineLPV (UnitHyperCube (Fin 2)) (Fin 1) (Fin 2) (Fin 1) (Fin 1) ℝ where
  basis := example2Sys₁.basis; A i := example2T * example2Sys₁.A i * example2Tinv
  B i := example2T * example2Sys₁.B i; C i := example2Sys₁.C i * example2Tinv; D := example2Sys₁.D

/-- `example2Sys₁` and `example2Sys₂` are isomorphic and hence input-output equivalent. -/
theorem example2Sys₁_isIso_and_isIOEquivalent :
    example2Sys₁.IsIso example2Sys₂ ∧ example2Sys₁.IsIOEquivalent example2Sys₂ := by
  obtain ⟨hTS, hST, _⟩ := example2T_isUnit
  have hiso : example2Sys₁.IsIso example2Sys₂ := by
    rw [AffineLPV.isIso_def]
    refine ⟨rfl, example2T, example2Tinv, hTS, hST, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_,
      fun _ ↦ rfl⟩ <;> simp [example2Sys₂, Matrix.mul_assoc, hST]
  exact ⟨hiso, hiso.isIOEquivalent⟩

/-- Corrected Horner identity for the polynomial in `example2`. -/
theorem example2_horner_identity (p₁ p₂ : ℝ) :
    3 * p₂ + (3 - 4 * p₂ + (-4 + p₂ + p₁) * p₁) * p₁ = example2Poly ![p₁, p₂] := by
  simp only [example2Poly, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Block index family `(2, 1, 1)` for the 4-dimensional LFTs in `example3`. -/
@[expose, reducible] def example3S : Fin 3 → Type := fun i ↦ Fin (if i = 0 then 2 else 1)

private def mkEx3A (A0 F01 F11 F12 : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Σ i : Fin 3, example3S i) (Σ i : Fin 3, example3S i) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ match i, j with
    | 0, 0 => A0 a b | 0, 1 => F01 a 0 | 0, 2 => F01 a 1 | 1, 0 => F11 0 b | 2, 0 => F11 1 b
    | 1, 1 => F12 0 0 | 1, 2 => F12 0 1 | 2, 1 => F12 1 0 | 2, 2 => F12 1 1

/-- First 4-dimensional discrete LFT in `example3`. -/
def example3M₁ : DiscreteLFT (Fin 3) example3S (Fin 1) (Fin 1) ℝ where
  A := mkEx3A !![1, 0; 0, 0] !![1, 0; 2, 1] !![0, 0; 0, 1] !![0, 1; 0, 0]
  B := Matrix.of fun ⟨i, a⟩ u ↦ match i with | 0 => (!![(0 : ℝ); 1]) a u | _ => 0
  C := Matrix.of fun y ⟨j, b⟩ ↦ match j with | 0 => (!![(1 : ℝ), 0]) y b | _ => 0; D := 0

/-- Second 4-dimensional discrete LFT in `example3`. -/
noncomputable def example3M₂ : DiscreteLFT (Fin 3) example3S (Fin 1) (Fin 1) ℝ where
  A := mkEx3A (example2T * !![1, 0; 0, 0] * example2Tinv)
    !![0, -(63246 / 10000); 0, -(158114 / 10000)]
    !![-(9487 / 10000), 3162 / 10000; 0, 0] !![0, 0; 1, 0]
  B := Matrix.of fun ⟨i, a⟩ u ↦ match i with | 0 => (example2T * !![(0 : ℝ); 1]) a u | _ => 0
  C := Matrix.of fun y ⟨j, b⟩ ↦ match j with | 0 => (!![(1 : ℝ), 0] * example2Tinv) y b | _ => 0
  D := 0

/-- Direct formal IO evaluation `example3M₁.formalIO [0, 2, 1, 0] = !![1]` and `0`. -/
theorem example3_formalIO_word :
    example3M₁.formalIO [0, 2, 1, 0] = !![(1 : ℝ)] ∧
      example3M₂.formalIO [0, 2, 1, 0] = !![(0 : ℝ)] := by
  have hfold : ∀ M : DiscreteLFT (Fin 3) example3S (Fin 1) (Fin 1) ℝ, M.formalIO [0, 2, 1, 0] =
      M.blockC 0 * M.blockA 0 1 * M.blockA 1 2 * M.blockA 2 0 * M.blockB 0 := fun M ↦ by
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_cons, DiscreteLFT.obsWord_nil]
  constructor <;>
  · rw [hfold]; ext y u; fin_cases y; fin_cases u
    simp [example3M₁, example3M₂, example3S, mkEx3A, Matrix.mul_apply, Fin.sum_univ_two,
      DiscreteLFT.blockA_apply, DiscreteLFT.blockB_apply, DiscreteLFT.blockC_apply]

/-- The two 4-dimensional LFTs in `example3` are not formally IO-equivalent or isomorphic. -/
theorem example3_not_formalIO_eq_and_not_isIso :
    example3M₁.formalIO ≠ example3M₂.formalIO ∧ ¬ example3M₁.IsIso example3M₂ := by
  have hIO : example3M₁.formalIO ≠ example3M₂.formalIO := fun h ↦ by
    have h00 := congrFun (congrFun (congrFun h [0, 2, 1, 0]) 0) 0
    rw [example3_formalIO_word.1, example3_formalIO_word.2] at h00; norm_num at h00
  exact ⟨hIO, fun hiso ↦ hIO hiso.formalIO_eq⟩

end Examples2And3

/-! ### 4. Standard-Lean-axiom counterexamples for verified errata -/
section ErrataCounterexamples

private def unitIdPsi (p : UnitHyperCube Unit) (_ : Unit) : ℝ := p.1 ()
private def unitIdPsiM : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ where
  A := 0; B := Matrix.of fun _ _ ↦ (1 : ℝ); C := Matrix.of fun _ _ ↦ (1 : ℝ); D := 0

private lemma unitIdPsiM_isPsiRealization : IsPsiRealization unitIdPsi unitIdPsiM := by
  rw [isPsiRealization_iff]
  refine ⟨fin1_lft_isMinimal unitIdPsiM 0 (by simp [unitIdPsiM]) () (by simp [unitIdPsiM]),
    DiscreteLFT.isStable_of_opNorm_lt_one _ (by simp [unitIdPsiM]), rfl, fun p ↦ by
      rw [DiscreteLFT.evalConst_def, show (1 - unitIdPsiM.A * deltaConst (fun _ ↦ Fin 1) p.1)⁻¹ =
        1 by simp [unitIdPsiM], Matrix.mul_one]
      ext ⟨⟩; simp [unitIdPsiM, Matrix.mul_apply, Fintype.sum_sigma, deltaConst_apply_eq,
        unitIdPsi]⟩

private lemma linearIndependent_scaledUnitId {X U Y : Type*} (c : ℝ) (hc : c ≠ 0)
    (sys : AffineLPV (UnitHyperCube Unit) Unit X U Y ℝ)
    (hbasis : sys.basis = fun l p ↦ c * unitIdPsi p l) : LinearIndependent ℝ sys.augBasis := by
  rw [Fintype.linearIndependent_iff]; intro d hd
  have h0 := congrFun hd ⟨fun _ ↦ 0, fun _ ↦ by norm_num⟩
  have h1 := congrFun hd ⟨fun _ ↦ 1, fun _ ↦ by norm_num⟩
  simp only [Finset.sum_apply, Fintype.sum_option, Fintype.sum_unique, Pi.smul_apply,
    Pi.zero_apply, AffineLPV.augBasis_none, AffineLPV.augBasis_some, hbasis, unitIdPsi,
    smul_eq_mul, mul_one] at h0 h1
  intro i; cases i with | none => simpa using h0 | some _ =>
    exact (mul_eq_zero.mp (by linarith : d (some default) * c = 0)).resolve_right hc

private lemma fin1_sys_isMinimal
    (sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
    (hli : LinearIndependent ℝ sys.augBasis) (jB : Option Unit) (hB : sys.B jB = 1)
    (iC : Option Unit) (hC : sys.C iC = 1) : sys.IsMinimal := by
  rw [sys.isMinimal_iff_isReachable_and_isObservable hli]
  refine ⟨(AffineLPV.isReachable_iff _).mpr (Submodule.eq_top_iff'.mpr fun v ↦ ?_),
    (AffineLPV.isObservable_iff _).mpr ((Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_)⟩
  · have hv' : v = (wordMat sys.A [] * sys.B jB) *ᵥ v := by ext a; fin_cases a; simp [hB]
    rw [hv', AffineLPV.reachSubmodule_def]
    exact Submodule.mem_iSup_of_mem [] <| Submodule.mem_iSup_of_mem jB ⟨v, rfl⟩
  · rw [AffineLPV.mem_unobsSubmodule_iff] at hv; ext a; fin_cases a
    simpa [hC, Matrix.mulVec, dotProduct] using congrFun (hv [] iC) 0

private def fin1ZeroMpsi : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ where
  A := 0; B := Matrix.of fun _ col ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) col
  C := Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) row; D := 0

private lemma fin1ZeroMpsi_min_stab :
    fin1ZeroMpsi.IsMinimal ∧ fin1ZeroMpsi.IsStable ∧ fin1ZeroMpsi.D = 0 :=
  ⟨fin1_lft_isMinimal fin1ZeroMpsi (Sum.inl 0) (by simp [fin1ZeroMpsi]) (Sum.inl 0)
    (by simp [fin1ZeroMpsi]), DiscreteLFT.isStable_of_opNorm_lt_one _ (by simp [fin1ZeroMpsi]), rfl⟩

private lemma fin1_tildeS_eq {P : Type*} (sys : AffineLPV P Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
    (M : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ) (hMA : M.A = 0) (hMD : M.D = 0)
    (hB : sys.B (some ()) = 0) (hC : sys.C (some ()) = 0) (hD : sys.D (some ()) = 0)
    (h1 : (M.C () ⟨(), 0⟩ * M.B ⟨(), 0⟩ 0) * sys.A (some ()) 0 0 = 1) :
    fin1ZeroMpsi.formalIO = tildeS_Sigma M sys := by
  funext ν; rcases ν with _ | ⟨a, _ | ⟨b, r2⟩⟩
  · rw [DiscreteLFT.formalIO_nil, fin1ZeroMpsi_min_stab.2.2, tildeS_Sigma_nil hMD]
  · have h1' : ∀ x x' : Fin 1, (M.C () ⟨(), 0⟩ * M.B ⟨(), 0⟩ 0) * sys.A (some ()) x x' = 1 :=
      fun x x' ↦ by fin_cases x; fin_cases x'; exact h1
    rw [tildeS_Sigma_def, Fintype.sum_unique, DiscreteLFT.formalIO_singleton,
      DiscreteLFT.formalIO_singleton]; ext row col; cases row <;> cases col <;>
      simp [fin1ZeroMpsi, DiscreteLFT.blockC_apply, DiscreteLFT.blockB_apply,
        Matrix.mul_apply, hB, hC, hD, h1']
  · have hwa : fin1ZeroMpsi.wordAFull (a :: b :: r2) = 0 := by
      rw [DiscreteLFT.wordAFull_cons_cons]; simp [fin1ZeroMpsi]
    have hwb : M.wordAFull (a :: b :: r2) = 0 := by rw [DiscreteLFT.wordAFull_cons_cons, hMA]; simp
    rw [tildeS_Sigma_def, Fintype.sum_unique, DiscreteLFT.formalIO_def, DiscreteLFT.formalIO_def]
    simp [hwa, hwb]

/-- **Erratum 1** (`th:FALPVtoLFT:part0` & `(sol:LFT)`): unshifted `z₁ = x` fails whenever
`x 1 ≠ x 0`, and nonzero `x 0 ≠ 0` has no solution with `shiftBack z₁ = x`. -/
theorem erratum_solLFT_nonzero_init_and_unshifted :
    ∃ (sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
      (M : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ)
      (M_psi : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (p : ℕ → UnitHyperCube Unit) (u : ℕ → Fin 1 → ℝ),
      IsPsiRealization (fun p l ↦ sys.basis l p) M ∧ LinearIndependent ℝ sys.augBasis ∧
      sys.IsMinimal ∧ M_psi.IsMinimal ∧ M_psi.IsStable ∧ M_psi.D = 0 ∧
      M_psi.formalIO = tildeS_Sigma M sys ∧
      (let x := sys.stateTraj 0 u p; let y := sys.ioMap u p
       sys.IsTrajectory x y u p ∧ x 0 = 0 ∧ x 1 ≠ x 0 ∧ ∀ z_tilde,
         ¬ IsGeneralLFTSolution (falpvToLFT sys M_psi) p (combineLFTSignal x z_tilde) y u) ∧
      (∃ x₀ : Fin 1 → ℝ, x₀ ≠ 0 ∧ let x := sys.stateTraj x₀ u p; let y := sys.outputTraj x₀ u p
       sys.IsTrajectory x y u p ∧ ∀ z : ℕ → (Σ k : Option Unit,
         falpvStateFam (Fin 1) (fun _ ↦ Fin 1) k) → ℝ,
         shiftBack (fun s x' ↦ z s ⟨none, x'⟩) ≠ x) := by
  let sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ :=
    { basis := fun l p ↦ unitIdPsi p l, A := fun _ ↦ 1, B := Option.elim' 1 0,
      C := Option.elim' 1 0, D := fun _ ↦ 0 }
  have hli := linearIndependent_scaledUnitId 1 one_ne_zero sys (by simp [sys])
  let p : ℕ → UnitHyperCube Unit := fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ by norm_num⟩
  let u : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨sys, unitIdPsiM, fin1ZeroMpsi, p, u, unitIdPsiM_isPsiRealization, hli,
    fin1_sys_isMinimal sys hli none rfl none rfl, fin1ZeroMpsi_min_stab.1,
    fin1ZeroMpsi_min_stab.2.1, fin1ZeroMpsi_min_stab.2.2,
    fin1_tildeS_eq sys unitIdPsiM rfl rfl rfl rfl rfl (by simp [unitIdPsiM, sys]), ?_,
    ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0, ?_⟩⟩
  · dsimp only; have hx0 : sys.stateTraj 0 u p 0 = 0 := AffineLPV.stateTraj_zero sys 0 u p
    have hx1 : sys.stateTraj 0 u p 1 0 = 1 := by
      rw [AffineLPV.stateTraj_succ, AffineLPV.stateTraj_zero]; simp [sys, AffineLPV.matB_def, u]
    refine ⟨(sys.isTrajectory_iff _ _ _ _).mpr ⟨by rw [hx0], by rw [hx0, AffineLPV.ioMap_def]⟩,
      hx0, fun h ↦ by simpa [hx0, hx1] using congrFun h 0, fun z_tilde hz ↦ ?_⟩
    have hstep := congrFun (((isGeneralLFTSolution_iff _ _ _ _ _).mp hz).1 0) ⟨none, 0⟩
    simp only [combineLFTSignal_none, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Fintype.sum_option, Fintype.sum_unique, Pi.add_apply, deltaSchedulingOp_none_zero,
      deltaSchedulingOp_some, mul_zero, zero_mul, add_zero, falpvToLFT_def, Matrix.of_apply,
      hx0, sys, u, p] at hstep; norm_num at hstep
  · dsimp only; refine ⟨(sys.isTrajectory_iff _ _ _ _).mpr ⟨by rw [AffineLPV.stateTraj_zero],
      by rw [AffineLPV.stateTraj_zero]⟩, fun z hz ↦ ?_⟩
    have h0 := congrFun (congrFun hz 0) 0; simp [shiftBack_zero, AffineLPV.stateTraj_zero] at h0

/-- **Erratum 2** (`FALPV2LFT:lemma5`): bookended words vanish when `B₀ = 0, C₀ = 0`, and
identical `falpvToLFT` models can arise from distinct `(ψ, Σ)` pairs. -/
theorem erratum_lemma5_bookended_and_psi_independent :
    (∃ (sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
       (M : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ)
       (M_psi : DiscreteLFT Unit (fun _ ↦ Fin 1 × (Fin 1 ⊕ Fin 1))
         (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
       IsPsiRealization (fun p l ↦ sys.basis l p) M ∧ LinearIndependent ℝ sys.augBasis ∧
       sys.IsMinimal ∧ M_psi.IsMinimal ∧ M_psi.IsStable ∧ M_psi.D = 0 ∧
       M_psi.formalIO = tildeS_Sigma M sys ∧
       (∀ w, (falpvToLFT sys M_psi).formalIO (none :: w ++ [none]) = 0) ∧
       sys.markovParam [] (some ()) (some ()) ≠ 0) ∧
    (∃ (sys₁ sys₂ : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
       (M₁ M₂ : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ)
       (M_psi : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
       IsPsiRealization (fun p l ↦ sys₁.basis l p) M₁ ∧
       IsPsiRealization (fun p l ↦ sys₂.basis l p) M₂ ∧
       LinearIndependent ℝ sys₁.augBasis ∧ LinearIndependent ℝ sys₂.augBasis ∧
       sys₁.IsMinimal ∧ sys₂.IsMinimal ∧ M_psi.IsMinimal ∧ M_psi.IsStable ∧ M_psi.D = 0 ∧
       M_psi.formalIO = tildeS_Sigma M₁ sys₁ ∧ M_psi.formalIO = tildeS_Sigma M₂ sys₂ ∧
       falpvToLFT sys₁ M_psi = falpvToLFT sys₂ M_psi ∧
       sys₁.markovParam [some ()] none none ≠ sys₂.markovParam [some ()] none none) := by
  constructor
  · let sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ :=
      { basis := fun l p ↦ unitIdPsi p l, A := fun _ ↦ 0, B := Option.elim' 0 (fun _ ↦ 1),
        C := Option.elim' 0 (fun _ ↦ 1), D := fun _ ↦ 0 }
    have hli := linearIndependent_scaledUnitId 1 one_ne_zero sys (by simp [sys])
    have hinj : Function.Injective (sysBlockMatrix sys (some ())).mulVec := fun x y h ↦ by
      ext s; cases s with
      | inl a => fin_cases a; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sys]
          using congrFun h (Sum.inr 0)
      | inr a => fin_cases a; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sys]
          using congrFun h (Sum.inl 0)
    refine ⟨sys, unitIdPsiM, tildeM_Psi unitIdPsiM sys, unitIdPsiM_isPsiRealization, hli,
      fin1_sys_isMinimal sys hli (some ()) rfl (some ()) rfl,
      tildeM_Psi_isMinimal_of_unique unitIdPsiM_isPsiRealization.isMinimal sys hinj,
      tildeM_Psi_isStable unitIdPsiM_isPsiRealization.isStable sys, tildeM_Psi_D unitIdPsiM sys,
      tildeM_Psi_formalIO unitIdPsiM_isPsiRealization.D_eq_zero sys, fun w ↦ by
        rw [DiscreteLFT.formalIO_concat_eq_blockC_mul_reachWord, falpvToLFT_blockC_none]
        simp [sys],
      fun h ↦ by have h0 := congrFun (congrFun h 0) 0; simp [sys, AffineLPV.markovParam_def] at h0⟩
  · let sys₁ : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ :=
      { basis := fun l p ↦ unitIdPsi p l, A := Option.elim' 0 (fun _ ↦ 1),
        B := Option.elim' 1 0, C := Option.elim' 1 0, D := fun _ ↦ 0 }
    let sys₂ : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ :=
      { basis := fun l p ↦ (1 / 2 : ℝ) * unitIdPsi p l,
        A := Option.elim' 0 (fun _ ↦ Matrix.of fun _ _ ↦ (2 : ℝ)),
        B := Option.elim' 1 0, C := Option.elim' 1 0, D := fun _ ↦ 0 }
    let M₂ := scaledPsiLFT unitIdPsiM (1 / 2 : ℝ)
    have hM₂_real : IsPsiRealization (fun p l ↦ sys₂.basis l p) M₂ := by
      have hmin₂ : M₂.IsMinimal := fin1_lft_isMinimal M₂ 0 (by simp [M₂, scaledPsiLFT_B,
        unitIdPsiM]) () (by simp [M₂, scaledPsiLFT_C, unitIdPsiM])
      refine (isPsiRealization_iff _ _).mpr ⟨hmin₂, (scaledPsiLFT_isStable_and_evalConst
        (M := unitIdPsiM) rfl (by norm_num) (by simp [unitIdPsiM])).1,
        scaledPsiLFT_D unitIdPsiM (1 / 2), fun p ↦ ?_⟩
      have hu := congrFun (unitIdPsiM_isPsiRealization.eval_eq ⟨(1 / 2 : ℝ) • p.1, fun i ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num)]
        linarith [p.2 i]⟩) ()
      ext ⟨⟩; rw [scaledPsiLFT_evalConst rfl, ← hu]; simp [sys₂, unitIdPsi]
    have hli₁ := linearIndependent_scaledUnitId 1 one_ne_zero sys₁ (by simp [sys₁])
    have hli₂ := linearIndependent_scaledUnitId (1 / 2) (by norm_num) sys₂ rfl
    refine ⟨sys₁, sys₂, unitIdPsiM, M₂, fin1ZeroMpsi, unitIdPsiM_isPsiRealization, hM₂_real,
      hli₁, hli₂, fin1_sys_isMinimal sys₁ hli₁ none rfl none rfl,
      fin1_sys_isMinimal sys₂ hli₂ none rfl none rfl, fin1ZeroMpsi_min_stab.1,
      fin1ZeroMpsi_min_stab.2.1, fin1ZeroMpsi_min_stab.2.2,
      fin1_tildeS_eq sys₁ unitIdPsiM rfl rfl rfl rfl rfl (by simp [unitIdPsiM, sys₁]),
      fin1_tildeS_eq sys₂ M₂ (by simp [M₂, scaledPsiLFT_A, unitIdPsiM]) (scaledPsiLFT_D _ _) rfl
        rfl rfl (by simp [M₂, scaledPsiLFT_C, scaledPsiLFT_B, unitIdPsiM, sys₂]),
      by rw [falpvToLFT_def, falpvToLFT_def]; rfl, fun h ↦ by
        have h0 := congrFun (congrFun h 0) 0
        simp [sys₁, sys₂, AffineLPV.markovParam_def, Matrix.mul_apply] at h0⟩

/-- **Erratum 3** (`rem:comp1:lem1`): full column rank of `L` alone does not make
`factoredPsiLFT M L R` reachable or minimal when `R` lacks full row rank. -/
theorem erratum_remComp1Lem1_counterexample :
    ∃ (sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ)
      (M : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) Unit ℝ)
      (L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      IsPsiRealization (fun p l ↦ sys.basis l p) M ∧ sys.IsMinimal ∧
      Function.Injective L.mulVec ∧ ¬ Function.Surjective R.mulVec ∧
      L * R = sysBlockMatrix sys (some ()) ∧ ¬ (factoredPsiLFT M L R).IsReachable ∧
      ¬ (factoredPsiLFT M L R).IsMinimal ∧ (factoredPsiLFT M L R).dim = 1 ∧
      Fintype.card (Fin 1) * (Fintype.card (Fin 1) * (Fintype.card (Fin 1) + Fintype.card (Fin 1)))
        = 2 := by
  let sys : AffineLPV (UnitHyperCube Unit) Unit (Fin 1) (Fin 1) (Fin 1) ℝ :=
    { basis := fun l p ↦ unitIdPsi p l, A := fun _ ↦ 0, B := Option.elim' 1 0,
      C := Option.elim' 1 0, D := fun _ ↦ 0 }
  let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ match i with | Sum.inl _ => 1 | _ => 0
  let R : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 0
  have hli := linearIndependent_scaledUnitId 1 one_ne_zero sys (by simp [sys])
  have hnotR : ¬ (factoredPsiLFT unitIdPsiM L R).IsReachable := fun hr ↦ by
    rw [DiscreteLFT.isReachable_iff_forall_vecMul_eq_zero] at hr
    have hv0 := congrFun (hr () (fun _ ↦ 1) fun w ↦ by
      cases w using List.reverseRecOn with
      | nil => rw [DiscreteLFT.reachWord_nil]; ext col
               simp [Matrix.vecMul, dotProduct, DiscreteLFT.blockB_apply, factoredPsiLFT_B, R]
      | append_singleton w k =>
        rw [DiscreteLFT.reachWord_append_singleton]; cases k
        have hA : (factoredPsiLFT unitIdPsiM L R).blockA () () = 0 := by
          ext a b; rw [DiscreteLFT.blockA_apply, factoredPsiLFT_A]
          simp [DiscreteLFT.kronRight_A, unitIdPsiM]
        rw [hA, Matrix.zero_mul, Matrix.vecMul_zero]) (0, 0)
    norm_num at hv0
  refine ⟨sys, unitIdPsiM, L, R, unitIdPsiM_isPsiRealization,
    fin1_sys_isMinimal sys hli none rfl none rfl,
    fun x y h ↦ by
      ext a; fin_cases a; simpa [L, Matrix.mulVec, dotProduct] using congrFun h (Sum.inl 0),
    fun h ↦ by obtain ⟨x, hx⟩ := h (fun _ ↦ 1); have := congrFun hx 0; simp [R] at this,
    by ext i j; cases i <;> cases j <;> simp [L, R, sys], hnotR,
    fun hm ↦ hnotR ((DiscreteLFT.isMinimal_iff_isReachable_and_isObservable _).mp hm).1,
    by simp [DiscreteLFT.dim_def], by decide⟩

/-- Auxiliary 2-by-2 nilpotent transition matrix `F` from `ex:polynom`. -/
def exPolynomF : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- **Erratum 4** (`ex:polynom` Lyapunov check): `Fᵀ * 1 * F - 1` is `diag(0, -1)`, not `-1`. -/
theorem erratum_exPolynom_diag :
    (exPolynomFᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exPolynomF - 1) 0 0 = 0 ∧
      exPolynomFᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exPolynomF - 1 ≠ -1 ∧
      ¬ (∀ x : Fin 2 → ℝ, x ≠ 0 →
        x ⬝ᵥ ((exPolynomFᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exPolynomF - 1) *ᵥ x) < 0) ∧
      ¬ (1 - polynomPsiM.Aᵀ * 1 * polynomPsiM.A).PosDef := by
  have hmat : exPolynomFᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * exPolynomF - 1 =
      !![(0 : ℝ), 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exPolynomF, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by rw [hmat]; simp, fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; rw [hmat] at h0; simp at h0, fun h ↦ ?_, fun hpd ↦ ?_⟩
  · have hlt := h ![1, 0] fun hz ↦ by have := congrFun hz 0; norm_num at this
    rw [hmat] at hlt; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hlt
  · have hpos := hpd.dotProduct_mulVec_pos
      (x := fun q : Σ _ : Unit, Fin 2 ↦ if q.2 = 0 then 1 else 0)
      fun hz ↦ by have := congrFun hz ⟨(), 0⟩; norm_num at this
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, Fintype.sum_unique,
      Fin.sum_univ_two, polynomPsiM] at hpos; norm_num at hpos

/-- Unshifted word-decomposition evaluator allowing `α_i = 0`. -/
def rawEvalWordDecomp {ι : Type*} (v₁ : List ι) (segs : List (ℕ × List ι)) : List (Option ι) :=
  v₁.map some ++ segs.flatMap (fun p ↦ List.replicate p.1 none ++ p.2.map some)
theorem rawEvalWordDecomp_def {ι : Type*} (v₁ : List ι) (segs : List (ℕ × List ι)) :
    rawEvalWordDecomp v₁ segs =
      v₁.map some ++ segs.flatMap (fun p ↦ List.replicate p.1 none ++ p.2.map some) := by rfl

/-- **Erratum 5** (`decomp:word`): omitting `α_i ≥ 1` and `k ≥ 1` breaks uniqueness. -/
theorem erratum_decompWord_nonunique_alpha_zero :
    (rawEvalWordDecomp [()] ([] : List (ℕ × List Unit)) = [some ()] ∧
      rawEvalWordDecomp [()] [(0, [])] = [some ()] ∧ IsCanonicalSegs ([] : List (ℕ × List Unit)) ∧
      IsCanonicalSegs [(0, ([] : List Unit))] ∧ ([] : List (ℕ × List Unit)) ≠ [(0, [])]) ∧
    (rawEvalWordDecomp [()] [(1, [])] = [some (), none] ∧
      rawEvalWordDecomp ([] : List Unit) [(0, [()]), (1, [])] = [some (), none] ∧
      ([(1, ([] : List Unit))] : List (ℕ × List Unit)) ≠ [] ∧
      ([(0, [()]), (1, ([] : List Unit))] : List (ℕ × List Unit)) ≠ [] ∧
      IsCanonicalSegs [(1, ([] : List Unit))] ∧
      IsCanonicalSegs [(0, [()]), (1, ([] : List Unit))] ∧
      ([()], [(1, ([] : List Unit))]) ≠ ([], [(0, [()]), (1, ([] : List Unit))])) :=
  ⟨⟨by simp [rawEvalWordDecomp_def], by simp [rawEvalWordDecomp_def], isCanonicalSegs_nil,
      isCanonicalSegs_singleton _, by decide⟩,
    ⟨by simp [rawEvalWordDecomp_def], by simp [rawEvalWordDecomp_def], by decide, by decide,
      isCanonicalSegs_singleton _,
      (isCanonicalSegs_cons_cons _ _ _).mpr ⟨by decide, isCanonicalSegs_singleton _⟩, by decide⟩⟩

/-- **Erratum 6** (scaling remark): scaling by `c = 1 / ‖M.A‖` is only marginally stable,
whereas every `0 ≤ c < 1 / ‖M.A‖` is strictly stable. -/
theorem erratum_scaling_marginal :
    let M : DiscreteLFT Unit (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ :=
      { A := 1, B := Matrix.of fun _ _ ↦ 1, C := Matrix.of fun _ _ ↦ 1, D := 0 }
    ‖M.A‖ = 1 ∧ ‖(scaledPsiLFT M (1 / ‖M.A‖)).A‖ = 1 ∧
      ¬ (scaledPsiLFT M (1 / ‖M.A‖)).IsStable ∧ ¬ IsUnit (1 - (scaledPsiLFT M (1 / ‖M.A‖)).A *
        deltaConst (fun _ ↦ Fin 1) (fun _ ↦ 1)) ∧
      ∀ c : ℝ, 0 ≤ c → c < 1 / ‖M.A‖ → (scaledPsiLFT M c).IsStable := by
  intro M; have hnorm : ‖M.A‖ = 1 := norm_one
  refine ⟨hnorm, by simp [hnorm, scaledPsiLFT_A, M], fun h ↦ ?_, fun h ↦ ?_, fun c hc0 hc ↦ ?_⟩
  · rw [hnorm, div_one, DiscreteLFT.isStable_iff] at h; rcases h with ⟨P, _, hpd⟩
    have hzero : Matrix.blockDiagonal' P - (scaledPsiLFT M 1).Aᵀ * Matrix.blockDiagonal' P *
        (scaledPsiLFT M 1).A = 0 := by simp [scaledPsiLFT_A, M]
    rw [hzero] at hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      (fun h ↦ by have := congrFun h ⟨(), 0⟩; norm_num at this)
    simp at hpos
  · rw [hnorm, div_one] at h
    have hzero : 1 - (scaledPsiLFT M 1).A * deltaConst (fun _ ↦ Fin 1) (fun _ ↦ (1 : ℝ)) = 0 := by
      ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩; fin_cases a; fin_cases b; simp [scaledPsiLFT_A, M, deltaConst_apply_eq]
    rw [hzero] at h; exact not_isUnit_zero h
  · rw [hnorm, div_one] at hc
    exact (scaledPsiLFT_isStable_and_evalConst (M := M) rfl hc0
      (by rw [hnorm, mul_one]; exact hc)).1

/-- **Erratum 7**: at the corner `p = fun _ ↦ 1` of `UnitHyperCube ι`, `‖deltaConst S p.1‖ = 1`. -/
theorem erratum_deltaP_norm_eq_one {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [Nonempty (Σ i, S i)] :
    let p : UnitHyperCube ι := ⟨fun _ ↦ 1, fun _ ↦ by norm_num⟩
    deltaConst S p.1 = 1 ∧ ‖deltaConst S p.1‖ = 1 ∧ ¬ ‖deltaConst S p.1‖ < 1 := by
  intro p
  have hd : deltaConst S p.1 = 1 := by
    rw [deltaConst_eq_diagonal]; ext q r; by_cases h : q = r <;> simp [Matrix.one_apply, h, p]
  exact ⟨hd, by rw [hd, norm_one], by rw [hd, norm_one]; exact lt_irrefl 1⟩

/-- **Erratum 8** (`lfr_proof:not1`): `C_i [A]_{i ν j} B_j` swaps outer indices. -/
theorem erratum_lfrProof_not1_swapped :
    (let S : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 1 else 2)
     Fintype.card (S 1) ≠ Fintype.card (S 0) ∧ ∃ M : DiscreteLFT (Fin 2) S (Fin 1) (Fin 1) ℝ,
       M.formalIO [1, 0] = M.blockC 0 * M.blockA 0 1 * M.blockB 1) ∧
    (∃ M : DiscreteLFT (Fin 2) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ,
       M.formalIO [1, 0] = M.blockC 0 * M.blockA 0 1 * M.blockB 1 ∧
       M.blockC 0 * M.blockA 0 1 * M.blockB 1 = !![(1 : ℝ)] ∧
       M.blockC 1 * M.blockA 0 1 * M.blockB 0 = !![(6 : ℝ)] ∧
       M.blockC 0 * M.blockA 0 1 * M.blockB 1 ≠ M.blockC 1 * M.blockA 0 1 * M.blockB 0) := by
  constructor
  · let S : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 1 else 2)
    refine ⟨by decide, { A := 0, B := 0, C := 0, D := 0 }, ?_⟩
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_nil]
  · let M : DiscreteLFT (Fin 2) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ :=
      { A := Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then 1 else 0
        B := Matrix.of fun p _ ↦ if p.1 = 0 then 3 else 1
        C := Matrix.of fun _ q ↦ if q.1 = 0 then 1 else 2, D := 0 }
    have hv1 : M.blockC 0 * M.blockA 0 1 * M.blockB 1 = !![(1 : ℝ)] := by
      ext y u; fin_cases y; fin_cases u; simp [M, Matrix.mul_apply, DiscreteLFT.blockC_apply,
        DiscreteLFT.blockA_apply, DiscreteLFT.blockB_apply]
    have hv2 : M.blockC 1 * M.blockA 0 1 * M.blockB 0 = !![(6 : ℝ)] := by
      ext y u; fin_cases y; fin_cases u; simp [M, Matrix.mul_apply, DiscreteLFT.blockC_apply,
        DiscreteLFT.blockA_apply, DiscreteLFT.blockB_apply]; norm_num
    refine ⟨M, ?_, hv1, hv2, fun h ↦ by
      have h' := congrFun (congrFun h 0) 0; rw [hv1, hv2] at h'; norm_num at h'⟩
    rw [DiscreteLFT.formalIO_cons_eq_obsWord_mul_blockB, DiscreteLFT.obsWord_cons,
      DiscreteLFT.obsWord_nil]

/-- **Erratum 9** (`example2` polynomial typo): `3 * p₁` disagrees with the cubic at `(0, 1)`. -/
theorem erratum_example2_polynomial_typo : ∃ p₁ p₂ : ℝ, 3 * p₁ + (3 - 4 * p₂ + (-4 + p₂ + p₁) *
    p₁) * p₁ ≠ p₁ ^ 3 + p₂ * p₁ ^ 2 - 4 * p₁ ^ 2 - 4 * p₁ * p₂ + 3 * p₁ + 3 * p₂ :=
  ⟨0, 1, by norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2505_14993
