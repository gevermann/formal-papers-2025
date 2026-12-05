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

public import Papers.arxiv_2507_18796.PageConcentration
public import Papers.arxiv_2507_18796.RecursiveSchmidt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parallel-query unitary action and pointwise Frobenius decomposition (`eq:pru2`)

This module defines the `(t * n)`-qubit parallel-query unitary `U^{\otimes t}` and output state
`U^{\otimes t} |ψ⟩⟨ψ| (U†)^{\otimes t}`, establishes the suffix-norm and orthogonality identities
for a `RecursiveSchmidtDecomp`, proves the pointwise Frobenius bound (`eq:pru2` of
`arXiv:2507.18796`) decomposing `‖ρ_A(U) - 2^{-|A|} I‖₂` into diagonal single-block deviations and
off-diagonal first-divergence terms, and establishes continuity of `U ↦ ‖ρ_A(U) - 2^{-|A|} I‖₁`.

## Main definitions

* `Papers.arxiv_2507_18796.parallelUnitary`: the `(t * n)`-qubit parallel query unitary
  `U^{\otimes t}`.
* `Papers.arxiv_2507_18796.parallelQueryState`: density matrix of `U^{\otimes t} |ψ⟩`.
* `Papers.arxiv_2507_18796.branchPrefix`, `Papers.arxiv_2507_18796.snocBranch`,
  `Papers.arxiv_2507_18796.rsdPrefixNorm`: branch-prefix indexing and weights for a
  `RecursiveSchmidtDecomp`.

## Main results

* `Papers.arxiv_2507_18796.sum_rsdPrefixNorm_mul_le`: Cauchy–Schwarz bound `≤ r` on pairwise
  branch weights at each block `τ`.
* `Papers.arxiv_2507_18796.frobNorm_reducedState_parallelQuery_sub_maxMixed_le`: pointwise master
  Frobenius decomposition (`eq:pru2`).
* `Papers.arxiv_2507_18796.continuous_traceNorm_reducedState_parallelQuery`: continuity of the
  reduced-state trace distance from `maxMixed` on `U(2^n)`.

## References

* S. Ghosh, S. Subramanian, W. Zhan, *Unconditional Pseudorandomness against Shallow Quantum
  Circuits*, arXiv:2507.18796.
-/

public section

namespace Papers.arxiv_2507_18796

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder BigOperators

/-! ### Generalized partial-trace Frobenius bound and parallel-query definitions -/

/-- Generalized deterministic Frobenius bound (`eq:tr_frob`) on any product space `α × β`:
for `v, w : EuclideanSpace ℂ (α × β)`, the partial trace
`M a₁ a₂ = ∑ b, v (a₁, b) * star (w (a₂, b))` satisfies `frobNorm M ≤ ‖v‖ * ‖w‖`. -/
private theorem frobNorm_partialTrace_prod_le {α β : Type*} [Fintype α] [Fintype β]
    (v w : EuclideanSpace ℂ (α × β)) :
    frobNorm (Matrix.of fun a₁ a₂ : α => ∑ b : β, v.ofLp (a₁, b) * star (w.ofLp (a₂, b))) ≤
      ‖v‖ * ‖w‖ := by
  let V : Matrix α β ℂ := Matrix.of fun a b => v.ofLp (a, b)
  let W : Matrix α β ℂ := Matrix.of fun a b => w.ofLp (a, b)
  have hM : (Matrix.of fun a₁ a₂ : α => ∑ b : β, v.ofLp (a₁, b) * star (w.ofLp (a₂, b))) =
      V * Wᴴ := by
    ext a₁ a₂; simp [V, W, Matrix.mul_apply]
  have hV : frobNormSq V = ‖v‖ ^ 2 := by
    rw [frobNormSq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [V]
  have hW : frobNormSq W = ‖w‖ ^ 2 := by
    rw [frobNormSq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [W]
  have hsq : frobNorm (V * Wᴴ) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [frobNorm_sq, mul_pow]
    calc
      frobNormSq (V * Wᴴ) ≤ frobNormSq V * frobNormSq Wᴴ := frobNormSq_mul_le V Wᴴ
      _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by rw [frobNormSq_conjTranspose, hV, hW]
  rw [hM]
  nlinarith [frobNorm_nonneg (V * Wᴴ), mul_nonneg (norm_nonneg v) (norm_nonneg w)]

/-- The `(t * n)`-qubit parallel-query unitary `U^{\otimes t}` acting identically on `t` blocks of
`n` qubits. -/
noncomputable def parallelUnitary (t : ℕ) {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix.unitaryGroup (Fin (t * n) → Bool) ℂ :=
  ⟨Matrix.reindex (copyQubitsEquiv t n) (copyQubitsEquiv t n)
      (tensorPowMatrix t (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hU'U := Matrix.mem_unitaryGroup_iff'.mp U.2
    ext x y
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply, submatrix_apply,
      Matrix.one_apply]
    have hsc := (copyQubitsEquiv t n).symm.sum_comp (fun w =>
      star (tensorPowMatrix t (U : Matrix _ _ ℂ) w ((copyQubitsEquiv t n).symm x)) *
        tensorPowMatrix t (U : Matrix _ _ ℂ) w ((copyQubitsEquiv t n).symm y))
    rw [hsc]
    simp_rw [tensorPowMatrix_apply, star_prod, ← Finset.prod_mul_distrib]
    have hps := (Fintype.prod_sum (fun (τ : Fin t) (z : Fin n → Bool) =>
      star ((U : Matrix _ _ ℂ) z ((copyQubitsEquiv t n).symm x τ)) *
        (U : Matrix _ _ ℂ) z ((copyQubitsEquiv t n).symm y τ))).symm
    rw [hps]
    have hfac : ∀ τ : Fin t,
        ∑ z : Fin n → Bool,
            star ((U : Matrix _ _ ℂ) z ((copyQubitsEquiv t n).symm x τ)) *
              (U : Matrix _ _ ℂ) z ((copyQubitsEquiv t n).symm y τ) =
          if (copyQubitsEquiv t n).symm x τ = (copyQubitsEquiv t n).symm y τ then 1 else 0 :=
      fun τ => by
        have he := congrArg (fun M => M ((copyQubitsEquiv t n).symm x τ)
          ((copyQubitsEquiv t n).symm y τ)) hU'U
        simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply] using
          he
    simp_rw [hfac]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right hxy]
      have hne : (copyQubitsEquiv t n).symm x ≠ (copyQubitsEquiv t n).symm y :=
        fun h => hxy ((copyQubitsEquiv t n).symm.injective h)
      have ⟨τ, hτ⟩ : ∃ τ, (copyQubitsEquiv t n).symm x τ ≠ (copyQubitsEquiv t n).symm y τ := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right hτ)⟩

/-- The `(t * n)`-qubit output density matrix `U^{\otimes t} |ψ⟩⟨ψ| (U†)^{\otimes t}`. -/
noncomputable def parallelQueryState (t : ℕ) {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Cslib.Quantum.Qubits (t * n)) :
    Matrix (Fin (t * n) → Bool) (Fin (t * n) → Bool) ℂ :=
  Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv (parallelUnitary t U) ψ)

/-- Formula for `parallelQueryState`. -/
theorem parallelQueryState_eq (t : ℕ) {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : Cslib.Quantum.Qubits (t * n)) :
    parallelQueryState t U ψ =
      Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv (parallelUnitary t U) ψ) := by
  rfl

/-- Action of `parallelUnitary t U` on a state with a `RecursiveSchmidtDecomp`: applies `U` to each
tree vector `D.vec τ p`. -/
theorem parallelUnitary_apply_rsd {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (x : Fin (t * n) → Bool) :
    (Cslib.Quantum.unitaryEquiv (parallelUnitary t U) ψ).ofLp x =
      ∑ i : Fin t → Fin r, D.coeff i *
        ∏ τ : Fin t,
          (Cslib.Quantum.unitaryEquiv U (D.vec τ (fun j => i ⟨j.val, by omega⟩))).ofLp
            (fun q => x (copyWireEquiv t n (τ, q))) := by
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, parallelUnitary,
    Matrix.reindex_apply, submatrix_apply, tensorPowMatrix_apply, D.eq_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (copyQubitsEquiv t n).sum_comp]
  have hterm : ∀ y : Fin t → Fin n → Bool,
      (∏ τ : Fin t, (U : Matrix _ _ ℂ) ((copyQubitsEquiv t n).symm x τ)
          ((copyQubitsEquiv t n).symm (copyQubitsEquiv t n y) τ)) *
        (D.coeff i * ∏ τ : Fin t, (D.vec τ (fun j => i ⟨j.val, by omega⟩)).ofLp
          (fun q => copyQubitsEquiv t n y (copyWireEquiv t n (τ, q)))) =
      D.coeff i * ∏ τ : Fin t, (U : Matrix _ _ ℂ) (fun q => x (copyWireEquiv t n (τ, q))) (y τ) *
        (D.vec τ (fun j => i ⟨j.val, by omega⟩)).ofLp (y τ) := fun y => by
    have h1 : ∀ τ : Fin t, (copyQubitsEquiv t n).symm (copyQubitsEquiv t n y) τ = y τ := fun τ => by
      rw [Equiv.symm_apply_apply]
    have h2 : ∀ τ : Fin t, (fun q => copyQubitsEquiv t n y (copyWireEquiv t n (τ, q))) = y τ := by
      intro τ; funext q
      have hq := copyQubitsEquiv_symm_apply t n (copyQubitsEquiv t n y) τ q
      rw [Equiv.symm_apply_apply] at hq
      exact hq.symm
    have h3 : ∀ τ : Fin t, (copyQubitsEquiv t n).symm x τ = fun q => x (copyWireEquiv t n (τ, q)) :=
      fun τ => funext fun q => copyQubitsEquiv_symm_apply t n x τ q
    simp_rw [h1, h2, h3]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum]
  have hps := (Fintype.prod_sum (fun (τ : Fin t) (w : Fin n → Bool) =>
    (U : Matrix _ _ ℂ) (fun q => x (copyWireEquiv t n (τ, q))) w *
      (D.vec τ (fun j => i ⟨j.val, by omega⟩)).ofLp w)).symm
  rw [hps]

/-! ### Branch prefix indexing and suffix norm bounds for `RecursiveSchmidtDecomp` -/

/-- Prefix extraction `Fin (τ.val + 1) → Fin r` from a full branch `i : Fin t → Fin r`. -/
def branchPrefix {t r : ℕ} (i : Fin t → Fin r) (τ : Fin t) : Fin (τ.val + 1) → Fin r :=
  fun j => i ⟨j.val, by omega⟩

/-- Append one branch choice `a` to a prefix `q : Fin τ.val → Fin r`. -/
def snocBranch {t r : ℕ} {τ : Fin t} (q : Fin τ.val → Fin r) (a : Fin r) :
    Fin (τ.val + 1) → Fin r :=
  fun j => if h : j.val < τ.val then q ⟨j.val, h⟩ else a

/-- Evaluation of `snocBranch` on indices `< τ.val`. -/
theorem snocBranch_lt {t r : ℕ} {τ : Fin t} (q : Fin τ.val → Fin r) (a : Fin r)
    (j : Fin (τ.val + 1)) (hj : j.val < τ.val) :
    snocBranch (τ := τ) q a j = q ⟨j.val, hj⟩ := by
  simp [snocBranch, hj]

/-- Evaluation of `snocBranch` at the last index `τ.val`. -/
theorem snocBranch_last {t r : ℕ} {τ : Fin t} (q : Fin τ.val → Fin r) (a : Fin r) :
    snocBranch (τ := τ) q a ⟨τ.val, Nat.lt_succ_self _⟩ = a := by
  simp [snocBranch]

/-- Join a prefix `p : Fin m → Fin r` (`m ≤ t`) and suffix
`s : {c : Fin t // m ≤ c.val} → Fin r`. -/
private def joinBranch {t r : ℕ} {m : ℕ} (p : Fin m → Fin r)
    (s : {c : Fin t // m ≤ c.val} → Fin r) : Fin t → Fin r :=
  fun c => if h : c.val < m then p ⟨c.val, h⟩ else s ⟨c, by omega⟩

/-- Unnormalized suffix vector `W_{m, p}` of `D` on blocks `{c : Fin t // m ≤ c.val}`. -/
private noncomputable def rsdTailVec {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (m : ℕ) (p : Fin m → Fin r) :
    EuclideanSpace ℂ ({c : Fin t // m ≤ c.val} → Fin n → Bool) :=
  WithLp.toLp 2 fun y =>
    ∑ s : {c : Fin t // m ≤ c.val} → Fin r,
      D.coeff (joinBranch p s) *
        ∏ c : {c : Fin t // m ≤ c.val},
          (D.vec c.1 (branchPrefix (joinBranch p s) c.1)).ofLp (y c)

/-- Squared norm of the suffix vector `rsdTailVec D m p` equals the sum of `‖D.coeff‖²` over all
suffixes extending `p` (`main.tex` L782). -/
private theorem norm_sq_rsdTailVec {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) :
    ∀ (k : ℕ) (m : ℕ), m + k = t → ∀ (p : Fin m → Fin r),
      ‖rsdTailVec D m p‖ ^ 2 =
        ∑ s : {c : Fin t // m ≤ c.val} → Fin r, ‖D.coeff (joinBranch p s)‖ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro m hm p
    subst hm
    have hempty : IsEmpty {c : Fin (m + 0) // m ≤ c.val} := ⟨fun ⟨c, hc⟩ => by omega⟩
    rw [EuclideanSpace.norm_sq_eq]
    have huniqY : Unique ({c : Fin (m + 0) // m ≤ c.val} → Fin n → Bool) := inferInstance
    have huniqS : Unique ({c : Fin (m + 0) // m ≤ c.val} → Fin r) := inferInstance
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp [rsdTailVec, Finset.univ_eq_empty]
  | succ k ih =>
    intro m hm p
    let τ : Fin t := ⟨m, by omega⟩
    let eSuf : {c : Fin t // m ≤ c.val} ≃ Unit ⊕ {c : Fin t // m + 1 ≤ c.val} :=
      { toFun := fun ⟨c, hc⟩ =>
          if h : c.val = m then Sum.inl () else Sum.inr ⟨c, by omega⟩
        invFun := fun s => match s with
          | Sum.inl () => ⟨τ, le_rfl⟩
          | Sum.inr ⟨c, hc⟩ => ⟨c, by omega⟩
        left_inv := fun ⟨c, hc⟩ => by
          by_cases h : c.val = m
          · simp only [h, ↓reduceDIte]; apply Subtype.ext; apply Fin.ext; exact h.symm
          · simp [h]
        right_inv := fun s => by
          cases s with
          | inl u => cases u; simp [τ]
          | inr c =>
            have hne : c.1.val ≠ m := by have := c.2; omega
            simp [hne] }
    let eBr : ({c : Fin t // m ≤ c.val} → Fin r) ≃
        Fin r × ({c : Fin t // m + 1 ≤ c.val} → Fin r) :=
      { toFun := fun s => (s ⟨τ, le_rfl⟩, fun c => s ⟨c.1, by have := c.2; omega⟩)
        invFun := fun ⟨a, s'⟩ ⟨c, hc⟩ =>
          if h : c.val = m then a else s' ⟨c, by omega⟩
        left_inv := fun s => by
          funext ⟨c, hc⟩
          by_cases h : c.val = m
          · simp only [h, ↓reduceDIte]
            congr 1; apply Subtype.ext; apply Fin.ext; exact h.symm
          · simp [h]
        right_inv := fun ⟨a, s'⟩ => by
          ext
          · simp [τ]
          · rename_i c
            have hne : c.1.val ≠ m := by have := c.2; omega
            simp [hne] }
    let eY : ({c : Fin t // m ≤ c.val} → Fin n → Bool) ≃
        (Fin n → Bool) × ({c : Fin t // m + 1 ≤ c.val} → Fin n → Bool) :=
      { toFun := fun y => (y ⟨τ, le_rfl⟩, fun c => y ⟨c.1, by have := c.2; omega⟩)
        invFun := fun ⟨y0, y'⟩ ⟨c, hc⟩ =>
          if h : c.val = m then y0 else y' ⟨c, by omega⟩
        left_inv := fun y => by
          funext ⟨c, hc⟩
          by_cases h : c.val = m
          · simp only [h, ↓reduceDIte]
            congr 1; apply Subtype.ext; apply Fin.ext; exact h.symm
          · simp [h]
        right_inv := fun ⟨y0, y'⟩ => by
          refine Prod.ext (by simp [τ]) (funext fun c => ?_)
          have hne : c.1.val ≠ m := by have := c.2; omega
          simp [hne] }
    have hjoin : ∀ a s',
        joinBranch p (eBr.symm (a, s')) = joinBranch (snocBranch (τ := τ) p a) s' :=
      fun a s' => by
        funext c
        simp only [joinBranch, snocBranch, eBr, Equiv.coe_fn_symm_mk]
        by_cases h1 : c.val < m
        · have h2 : c.val < m + 1 := by omega
          simp [h1, h2, τ]
        · by_cases h2 : c.val = m
          · simp [h2, τ]
          · have hc_gt : ¬ c.val < τ.val + 1 := by dsimp only [τ]; omega
            simp only [h1, h2, hc_gt, ↓reduceDIte]
    have hsplit_val : ∀ y0 y',
        (rsdTailVec D m p).ofLp (eY.symm (y0, y')) =
          ∑ a : Fin r, (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
            (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' := fun y0 y' => by
      simp only [rsdTailVec, ← eBr.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hjoin a s']
      have hprod : (∏ c : {c : Fin t // m ≤ c.val},
          (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) p a) s') c.1)).ofLp
            (eY.symm (y0, y') c)) =
          (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
          ∏ c : {c : Fin t // m + 1 ≤ c.val},
            (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) p a) s') c.1)).ofLp
              (y' c) := by
        rw [← eSuf.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique]
        congr 1
        · have hp : branchPrefix (joinBranch (snocBranch (τ := τ) p a) s') τ =
              snocBranch (τ := τ) p a := by
            funext j; simp [branchPrefix, joinBranch, τ, j.isLt]
          simp [eSuf, eY, hp, τ]
        · refine Finset.prod_congr rfl fun c _ => ?_
          have hne : c.1.val ≠ m := by have := c.2; omega
          simp [eSuf, eY, hne]
      rw [hprod]; ring
    have hsq_C : ((‖rsdTailVec D m p‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin r, ((‖rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, ← eY.symm.sum_comp, Fintype.sum_prod_type,
        Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        hsplit_val, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ y', ∑ y0 : Fin n → Bool, ∑ a : Fin r, ∑ b : Fin r,
          (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
            (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
            (star ((D.vec τ (snocBranch (τ := τ) p b)).ofLp y0) *
              star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p b)).ofLp y')) =
          ∑ a : Fin r,
            (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
              star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y') := fun y' => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single a]
        · have hnorm1 : ∑ y0 : Fin n → Bool,
              (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                star ((D.vec τ (snocBranch (τ := τ) p a)).ofLp y0) = 1 := by
            have h := D.norm_vec τ (snocBranch (τ := τ) p a)
            have h2 : ∑ y0 : Fin n → Bool,
                ‖(D.vec τ (snocBranch (τ := τ) p a)).ofLp y0‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
            have h3 := congrArg (Complex.ofReal) h2
            rw [Complex.ofReal_sum, Complex.ofReal_one] at h3
            have h4 : ∀ y0 : Fin n → Bool,
                ((‖(D.vec τ (snocBranch (τ := τ) p a)).ofLp y0‖ ^ 2 : ℝ) : ℂ) =
                (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                  star ((D.vec τ (snocBranch (τ := τ) p a)).ofLp y0) := fun y0 => by
              rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
            simpa only [h4] using h3
          calc
            ∑ y0 : Fin n → Bool,
                (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                  (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
                  (star ((D.vec τ (snocBranch (τ := τ) p a)).ofLp y0) *
                    star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y'))
                = (∑ y0 : Fin n → Bool, (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                    star ((D.vec τ (snocBranch (τ := τ) p a)).ofLp y0)) *
                  ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
                    star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y')) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y0 _ => by ring
            _ = _ := by rw [hnorm1, one_mul]
        · intro b _ hba
          have horth := D.orth_vec τ (snocBranch (τ := τ) p b) (snocBranch (τ := τ) p a)
            (fun j => by simp [snocBranch, j.isLt]) (by simp [snocBranch, hba])
          have hsum0 : ∑ y0 : Fin n → Bool,
              (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                star ((D.vec τ (snocBranch (τ := τ) p b)).ofLp y0) = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
            simpa [mul_comm] using horth
          calc
            ∑ y0 : Fin n → Bool,
                (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                  (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
                  (star ((D.vec τ (snocBranch (τ := τ) p b)).ofLp y0) *
                    star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p b)).ofLp y'))
                = (∑ y0 : Fin n → Bool, (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
                    star ((D.vec τ (snocBranch (τ := τ) p b)).ofLp y0)) *
                  ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
                    star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p b)).ofLp y')) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y0 _ => by ring
            _ = 0 := by rw [hsum0, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrew : (∑ y', ∑ y0, ∑ a, ∑ b,
          (D.vec τ (snocBranch (τ := τ) p a)).ofLp y0 *
            (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
            (star ((D.vec τ (snocBranch (τ := τ) p b)).ofLp y0) *
              star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p b)).ofLp y'))) =
          ∑ y', ∑ a, (rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y' *
            star ((rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)).ofLp y') :=
        Finset.sum_congr rfl fun y' _ => hinner y'
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    have hsq_R : ‖rsdTailVec D m p‖ ^ 2 =
        ∑ a : Fin r, ‖rsdTailVec D (m + 1) (snocBranch (τ := τ) p a)‖ ^ 2 := by
      have hre := congrArg Complex.re hsq_C
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    rw [hsq_R, ← eBr.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih (m + 1) (by omega) (snocBranch (τ := τ) p a)]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hjoin a s']

/-- Prefix weight `√(∑_{suffix} ‖D.coeff(p ++ s)‖²) = ‖rsdTailVec D (τ + 1) p‖`. -/
noncomputable def rsdPrefixNorm {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (τ : Fin t) (p : Fin (τ.val + 1) → Fin r) : ℝ :=
  ‖rsdTailVec D (τ.val + 1) p‖

/-- Nonnegativity of `rsdPrefixNorm`. -/
theorem rsdPrefixNorm_nonneg {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (τ : Fin t) (p : Fin (τ.val + 1) → Fin r) :
    0 ≤ rsdPrefixNorm D τ p := by
  exact norm_nonneg _

/-- Sum of `rsdPrefixNorm D τ (snocBranch q a) * rsdPrefixNorm D τ (snocBranch q b)` over all
prefixes `q` and distinct `a ≠ b` is at most `r` (`main.tex` L795–798). -/
theorem sum_rsdPrefixNorm_mul_le {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (τ : Fin t) :
    ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
        rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
          rsdPrefixNorm D τ (snocBranch (τ := τ) q b) ≤ (r : ℝ) := by
  have hsum_sq : ∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
      rsdPrefixNorm D τ (snocBranch (τ := τ) q a) ^ 2 = 1 := by
    let eAll : (Fin t → Fin r) ≃
        ((Fin τ.val → Fin r) × Fin r) × ({c : Fin t // τ.val + 1 ≤ c.val} → Fin r) :=
      { toFun := fun i => ((fun j => i ⟨j.val, by omega⟩, i τ), fun c => i c.1)
        invFun := fun ⟨⟨q, a⟩, s⟩ => joinBranch (snocBranch (τ := τ) q a) s
        left_inv := fun i => by
          funext c
          simp only [joinBranch, snocBranch]
          by_cases h1 : c.val < τ.val + 1
          · by_cases h2 : c.val < τ.val
            · simp [h1, h2]
            · have heq : c = τ := Fin.ext (by omega)
              subst heq; simp [h1]
          · simp [h1]
        right_inv := fun ⟨⟨q, a⟩, s⟩ => by
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · funext j; simp [joinBranch, snocBranch, j.isLt, Nat.lt_succ_of_lt j.isLt]
          · simp [joinBranch, snocBranch]
          · funext c; have hnot : ¬ c.1.val < τ.val + 1 := by have := c.2; omega
            simp [joinBranch, hnot] }
    have hnorm : ∀ q a, rsdPrefixNorm D τ (snocBranch (τ := τ) q a) ^ 2 =
        ∑ s : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
          ‖D.coeff (joinBranch (snocBranch (τ := τ) q a) s)‖ ^ 2 := fun q a =>
      norm_sq_rsdTailVec D (t - (τ.val + 1)) (τ.val + 1) (by omega) (snocBranch (τ := τ) q a)
    simp_rw [hnorm]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact (eAll.symm.sum_comp fun i => ‖D.coeff i‖ ^ 2).trans D.sum_norm_sq
  calc
    ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
        rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
          rsdPrefixNorm D τ (snocBranch (τ := τ) q b)
        ≤ ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b : Fin r,
            rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
              rsdPrefixNorm D τ (snocBranch (τ := τ) q b) := by
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_univ_sum_of_nonneg fun b =>
          mul_nonneg (rsdPrefixNorm_nonneg _ _ _) (rsdPrefixNorm_nonneg _ _ _)
    _ = ∑ q : Fin τ.val → Fin r,
          (∑ a : Fin r, rsdPrefixNorm D τ (snocBranch (τ := τ) q a)) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ q : Fin τ.val → Fin r,
          (r : ℝ) * ∑ a : Fin r, rsdPrefixNorm D τ (snocBranch (τ := τ) q a) ^ 2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
        (fun _ => (1 : ℝ)) (fun a => rsdPrefixNorm D τ (snocBranch (τ := τ) q a))
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs
    _ = (r : ℝ) := by rw [← Finset.mul_sum, hsum_sq, mul_one]

/-! ### `t`-fold tensor product matrices and master Frobenius decomposition (`eq:pru2`) -/

/-- `t`-fold tensor product of matrices indexed by `Fin t`. -/
private def piBlockMatrix {t : ℕ} {ι : Fin t → Type*}
    (M : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ) : Matrix (∀ c : Fin t, ι c) (∀ c : Fin t, ι c) ℂ :=
  fun x y => ∏ c : Fin t, M c (x c) (y c)

private theorem frobNorm_piBlockMatrix {t : ℕ} {ι : Fin t → Type*} [∀ c, Fintype (ι c)]
    (M : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ) :
    frobNorm (piBlockMatrix M) = ∏ c : Fin t, frobNorm (M c) := by
  have hsq : frobNormSq (piBlockMatrix M) = ∏ c : Fin t, frobNormSq (M c) := by
    simp_rw [frobNormSq_eq_sum_norm_sq, piBlockMatrix, norm_prod, ← Finset.prod_pow]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ =>
      (Fintype.prod_sum (fun (c : Fin t) (y : ι c) => ‖M c (x c) y‖ ^ 2)).symm
  have hsq' : frobNorm (piBlockMatrix M) ^ 2 = (∏ c : Fin t, frobNorm (M c)) ^ 2 := by
    rw [frobNorm_sq, hsq, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun c _ => (frobNorm_sq (M c)).symm
  nlinarith [frobNorm_nonneg (piBlockMatrix M),
    Finset.prod_nonneg (s := Finset.univ) fun c _ => frobNorm_nonneg (M c)]

private theorem prod_le_one_of_nonneg_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hps0 : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hps1 : ∏ x ∈ s, f x ≤ 1 :=
      ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
        (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private theorem frobNorm_piBlockMatrix_sub_le {t : ℕ} {ι : Fin t → Type*} [∀ c, Fintype (ι c)]
    (M N : ∀ c : Fin t, Matrix (ι c) (ι c) ℂ)
    (hM : ∀ c, frobNorm (M c) ≤ 1) (hN : ∀ c, frobNorm (N c) ≤ 1) :
    frobNorm (piBlockMatrix M - piBlockMatrix N) ≤ ∑ c : Fin t, frobNorm (M c - N c) := by
  induction t with
  | zero =>
    have h0 : piBlockMatrix M - piBlockMatrix N = 0 := by
      ext x y; simp [piBlockMatrix]
    simp [h0, frobNorm_zero]
  | succ t ih =>
    let e : (∀ c : Fin (t + 1), ι c) ≃ ι 0 × (∀ c : Fin t, ι c.succ) :=
      { toFun := fun f => (f 0, fun c => f c.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun c => Fin.cases rfl (fun _ => rfl) c
        right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
    let Mt := piBlockMatrix (fun c : Fin t => M c.succ)
    let Nt := piBlockMatrix (fun c : Fin t => N c.succ)
    have hM_re : Matrix.reindex e e (piBlockMatrix M) = M 0 ⊗ₖ Mt := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [piBlockMatrix, Mt, Matrix.reindex_apply, kroneckerMap_apply, Fin.prod_univ_succ, e]
    have hN_re : Matrix.reindex e e (piBlockMatrix N) = N 0 ⊗ₖ Nt := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [piBlockMatrix, Nt, Matrix.reindex_apply, kroneckerMap_apply, Fin.prod_univ_succ, e]
    have hsub : Matrix.reindex e e (piBlockMatrix M - piBlockMatrix N) =
        ((M 0 - N 0) ⊗ₖ Mt) + (N 0 ⊗ₖ (Mt - Nt)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have h1 := congrArg (fun X => X (a₁, b₁) (a₂, b₂)) hM_re
      have h2 := congrArg (fun X => X (a₁, b₁) (a₂, b₂)) hN_re
      simp only [Matrix.reindex_apply, submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
        kroneckerMap_apply] at h1 h2 ⊢
      rw [h1, h2]; ring
    have hMt_le : frobNorm Mt ≤ 1 := by
      rw [frobNorm_piBlockMatrix]
      exact prod_le_one_of_nonneg_le_one Finset.univ _
        (fun c _ => frobNorm_nonneg _) (fun c _ => hM c.succ)
    rw [← frobNorm_reindex e e, hsub, Fin.sum_univ_succ]
    calc
      frobNorm (((M 0 - N 0) ⊗ₖ Mt) + (N 0 ⊗ₖ (Mt - Nt)))
          ≤ frobNorm ((M 0 - N 0) ⊗ₖ Mt) + frobNorm (N 0 ⊗ₖ (Mt - Nt)) := frobNorm_add_le _ _
      _ = frobNorm (M 0 - N 0) * frobNorm Mt + frobNorm (N 0) * frobNorm (Mt - Nt) := by
        rw [frobNorm_kronecker, frobNorm_kronecker]
      _ ≤ frobNorm (M 0 - N 0) * 1 + 1 * frobNorm (Mt - Nt) :=
        add_le_add (mul_le_mul_of_nonneg_left hMt_le (frobNorm_nonneg _))
          (mul_le_mul_of_nonneg_right (hN 0) (frobNorm_nonneg _))
      _ ≤ frobNorm (M 0 - N 0) + ∑ c : Fin t, frobNorm (M c.succ - N c.succ) := by
        rw [mul_one, one_mul]
        exact add_le_add le_rfl (ih (fun c => M c.succ) (fun c => N c.succ)
          (fun c => hM c.succ) (fun c => hN c.succ))

/-- Helper: tensor product of a unitary `U` across `ι` copies (reindexed by `e`) preserves `ℓ²`
norm. -/
private theorem norm_tensorUnitary_reindex_eq {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (e : (ι → Fin n → Bool) ≃ β)
    (w : EuclideanSpace ℂ (ι → Fin n → Bool)) :
    ‖(WithLp.toLp 2 fun p : β =>
        ∑ z : ι → Fin n → Bool, (∏ c : ι, (U : Matrix _ _ ℂ) (e.symm p c) (z c)) * w.ofLp z :
        EuclideanSpace ℂ β)‖ = ‖w‖ := by
  have hU'U := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsqC : ((‖(WithLp.toLp 2 fun p : β =>
        ∑ z : ι → Fin n → Bool, (∏ c : ι, (U : Matrix _ _ ℂ) (e.symm p c) (z c)) * w.ofLp z :
          EuclideanSpace ℂ β)‖ ^ 2 : ℝ) : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum,
      Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    rw [← e.sum_comp]
    simp_rw [Equiv.symm_apply_apply, star_sum, star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z₁]
    · have hone : ∑ y : ι → Fin n → Bool,
          (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) *
            (∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₁ c))) = 1 := by
        simp_rw [← Finset.prod_mul_distrib]
        have hps := (Fintype.prod_sum (fun (c : ι) (y : Fin n → Bool) =>
          (U : Matrix _ _ ℂ) y (z₁ c) * star ((U : Matrix _ _ ℂ) y (z₁ c)))).symm
        rw [hps]
        refine Finset.prod_eq_one fun c _ => ?_
        have he := congrArg (fun M => M (z₁ c) (z₁ c)) hU'U
        simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
          Matrix.one_apply, mul_comm] using he
      have hfac : (∑ y : ι → Fin n → Bool,
            (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) * w.ofLp z₁ *
              ((∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₁ c))) * star (w.ofLp z₁))) =
          (∑ y : ι → Fin n → Bool,
            (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) *
              (∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₁ c)))) *
            (w.ofLp z₁ * star (w.ofLp z₁)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfac, hone, one_mul]
    · intro z₂ _ hz
      have ⟨c0, hc0⟩ : ∃ c, z₁ c ≠ z₂ c := by
        by_contra hall; push Not at hall; exact hz (funext hall).symm
      have hzero : ∑ y : ι → Fin n → Bool,
          (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) *
            (∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₂ c))) = 0 := by
        simp_rw [← Finset.prod_mul_distrib]
        have hps := (Fintype.prod_sum (fun (c : ι) (y : Fin n → Bool) =>
          (U : Matrix _ _ ℂ) y (z₁ c) * star ((U : Matrix _ _ ℂ) y (z₂ c)))).symm
        rw [hps]
        refine Finset.prod_eq_zero (Finset.mem_univ c0) ?_
        have he := congrArg (fun M => M (z₂ c0) (z₁ c0)) hU'U
        simpa [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
          Matrix.one_apply, Ne.symm hc0, mul_comm] using he
      have hfac : (∑ y : ι → Fin n → Bool,
            (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) * w.ofLp z₁ *
              ((∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₂ c))) * star (w.ofLp z₂))) =
          (∑ y : ι → Fin n → Bool,
            (∏ c, (U : Matrix _ _ ℂ) (y c) (z₁ c)) *
              (∏ c, star ((U : Matrix _ _ ℂ) (y c) (z₂ c)))) *
            (w.ofLp z₁ * star (w.ofLp z₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfac, hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsqR : ‖(WithLp.toLp 2 fun p : β =>
        ∑ z : ι → Fin n → Bool, (∏ c : ι, (U : Matrix _ _ ℂ) (e.symm p c) (z c)) * w.ofLp z :
          EuclideanSpace ℂ β)‖ ^ 2 = ‖w‖ ^ 2 := by
    exact_mod_cast congrArg Complex.re hsqC
  nlinarith [norm_nonneg (WithLp.toLp 2 fun p : β =>
    ∑ z : ι → Fin n → Bool, (∏ c : ι, (U : Matrix _ _ ℂ) (e.symm p c) (z c)) * w.ofLp z :
      EuclideanSpace ℂ β), norm_nonneg w]

/-- Helper: split a branch tuple `i : Fin t → Fin r` at index `τ` into prefix, entry `i τ`, and
suffix. -/
private def splitBranchEquiv {t r : ℕ} (τ : Fin t) :
    (Fin t → Fin r) ≃
      (Fin τ.val → Fin r) × Fin r × ({c : Fin t // τ.val + 1 ≤ c.val} → Fin r) :=
  { toFun := fun i => (fun j => i ⟨j.val, by omega⟩, i τ, fun c => i c.1)
    invFun := fun ⟨q, a, s⟩ => joinBranch (snocBranch (τ := τ) q a) s
    left_inv := fun i => funext fun c => by
      simp only [joinBranch, snocBranch]
      split_ifs with h1 h2
      · rfl
      · congr 1; exact Fin.ext (by omega)
      · rfl
    right_inv := fun ⟨q, a, s⟩ => by
      refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun c => ?_))
      · have h1 : j.val < τ.val := j.isLt
        have h2 : j.val < τ.val + 1 := Nat.lt_succ_of_lt h1
        simp only [joinBranch, snocBranch, h2, h1, ↓reduceDIte]
      · simp only [joinBranch, snocBranch, Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
      · have hnot : ¬ c.1.val < τ.val + 1 := by have := c.2; omega
        simp only [joinBranch, hnot, ↓reduceDIte] }

/-- Helper: partition the sum over distinct branch pairs `(i, j)` (`i ≠ j`) by first diverging
coordinate `τ`, shared prefix `q`, distinct entries `a ≠ b`, and suffixes `(s₁, s₂)`. -/
private theorem sum_offPairs_eq_sum_firstDiff {M : Type*} [AddCommMonoid M] (t r : ℕ)
    (F : (Fin t → Fin r) → (Fin t → Fin r) → M) :
    ∑ p ∈ Finset.univ.filter (fun p : (Fin t → Fin r) × (Fin t → Fin r) => p.1 ≠ p.2),
        F p.1 p.2 =
      ∑ τ : Fin t, ∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
        ∑ b ∈ Finset.univ.filter (· ≠ a),
          ∑ s₁ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
            ∑ s₂ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
              F (joinBranch (snocBranch (τ := τ) q a) s₁)
                (joinBranch (snocBranch (τ := τ) q b) s₂) := by
  classical
  let Off := Finset.univ.filter (fun p : (Fin t → Fin r) × (Fin t → Fin r) => p.1 ≠ p.2)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hOff : Off = ∅ := by
      ext ⟨i, j⟩
      simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      funext c; exact c.elim0
    change ∑ p ∈ Off, F p.1 p.2 = _
    rw [hOff]; simp
  let fd (p : (Fin t → Fin r) × (Fin t → Fin r)) : Fin t :=
    if h : (Finset.univ.filter fun c : Fin t => p.1 c ≠ p.2 c).Nonempty then
      (Finset.univ.filter fun c : Fin t => p.1 c ≠ p.2 c).min' h
    else ⟨0, ht⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hfiber : Off.filter (fun p => fd p = τ) =
      Finset.univ.filter (fun p : (Fin t → Fin r) × (Fin t → Fin r) =>
        (∀ c : Fin t, c.val < τ.val → p.1 c = p.2 c) ∧ p.1 τ ≠ p.2 τ) := by
    ext ⟨i, j⟩
    simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hfd⟩
      have hne : (Finset.univ.filter fun c : Fin t => i c ≠ j c).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hij; funext c; by_contra hne_c
        have hm : c ∈ Finset.univ.filter fun c : Fin t => i c ≠ j c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩
        rw [h] at hm; exact Finset.notMem_empty c hm
      have hmin : (Finset.univ.filter fun c : Fin t => i c ≠ j c).min' hne = τ := by
        simpa [fd, hne] using hfd
      refine ⟨fun c hc => ?_, ?_⟩
      · by_contra hne_c
        have hle := Finset.min'_le (Finset.univ.filter fun c : Fin t => i c ≠ j c) c
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_c⟩)
        rw [hmin] at hle; exact absurd hc (not_lt.mpr hle)
      · have hm := Finset.min'_mem (Finset.univ.filter fun c : Fin t => i c ≠ j c) hne
        rw [hmin] at hm; exact (Finset.mem_filter.mp hm).2
    · rintro ⟨hpre, hτ⟩
      have hij : i ≠ j := fun h => hτ (congrFun h τ)
      have hne : (Finset.univ.filter fun c : Fin t => i c ≠ j c).Nonempty :=
        ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
      refine ⟨hij, ?_⟩
      simp only [fd, hne, ↓reduceDIte]
      refine le_antisymm (Finset.min'_le _ τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)) ?_
      refine Finset.le_min' _ _ _ fun c hc => ?_
      by_contra hlt
      exact (Finset.mem_filter.mp hc).2 (hpre c (not_le.mp hlt))
  rw [hfiber, Finset.sum_filter]
  let e := (splitBranchEquiv (t := t) (r := r) τ).prodCongr (splitBranchEquiv (t := t) (r := r) τ)
  rw [← e.symm.sum_comp]
  simp only [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Fintype.sum_prod_type]
  have hcond : ∀ (q₁ : Fin τ.val → Fin r) (a₁ : Fin r)
      (s₁ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r)
      (q₂ : Fin τ.val → Fin r) (a₂ : Fin r)
      (s₂ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r),
      ((∀ c : Fin t, c.val < τ.val →
          (splitBranchEquiv τ).symm (q₁, a₁, s₁) c = (splitBranchEquiv τ).symm (q₂, a₂, s₂) c) ∧
        (splitBranchEquiv τ).symm (q₁, a₁, s₁) τ ≠ (splitBranchEquiv τ).symm (q₂, a₂, s₂) τ) ↔
      (q₁ = q₂ ∧ a₂ ≠ a₁) := by
    intro q₁ a₁ s₁ q₂ a₂ s₂
    have hτ1 : (splitBranchEquiv τ).symm (q₁, a₁, s₁) τ = a₁ := by
      simp [splitBranchEquiv, joinBranch, snocBranch]
    have hτ2 : (splitBranchEquiv τ).symm (q₂, a₂, s₂) τ = a₂ := by
      simp [splitBranchEquiv, joinBranch, snocBranch]
    rw [hτ1, hτ2]
    constructor
    · rintro ⟨hpre, hne⟩
      refine ⟨funext fun j => ?_, Ne.symm hne⟩
      have hj := hpre ⟨j.val, by omega⟩ j.isLt
      have hj2 : j.val < τ.val + 1 := Nat.lt_succ_of_lt j.isLt
      simpa [splitBranchEquiv, joinBranch, snocBranch, j.isLt, hj2] using hj
    · rintro ⟨rfl, hne⟩
      refine ⟨fun c hc => ?_, Ne.symm hne⟩
      have hc2 : c.val < τ.val + 1 := Nat.lt_succ_of_lt hc
      simp [splitBranchEquiv, joinBranch, snocBranch, hc, hc2]
  simp_rw [hcond]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single q]
  · simp only [true_and]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => rfl
    · simp
  · intro q₂ _ hq₂
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hq₂ h.1.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: per-block reduced matrix for branch pair `(i, j)` at block `c`. -/
private noncomputable def rsdBlkMat {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (A : Finset (Fin (t * n))) (i j : Fin t → Fin r) (c : Fin t) :
    Matrix ({q : Fin n // q ∈ copySlice A c} → Bool)
      ({q : Fin n // q ∈ copySlice A c} → Bool) ℂ :=
  reducedState (copySlice A c)
    (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix i c)))
      (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix j c))))

/-- Helper: off-diagonal first-divergence matrix block at `(τ, q, a, b)`. -/
private noncomputable def rsdOffTerm {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (A : Finset (Fin (t * n))) (τ : Fin t) (q : Fin τ.val → Fin r) (a b : Fin r) :
    Matrix (∀ c : Fin t, {q : Fin n // q ∈ copySlice A c} → Bool)
      (∀ c : Fin t, {q : Fin n // q ∈ copySlice A c} → Bool) ℂ :=
  ∑ s₁ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
    ∑ s₂ : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
      (D.coeff (joinBranch (snocBranch (τ := τ) q a) s₁) *
        star (D.coeff (joinBranch (snocBranch (τ := τ) q b) s₂))) •
        piBlockMatrix (rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
          (joinBranch (snocBranch (τ := τ) q b) s₂))

/-- Helper: Frobenius norm bound on a single off-diagonal block `rsdOffTerm D U A τ q a b`. -/
private theorem frobNorm_rsdOffTerm_le {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (A : Finset (Fin (t * n))) (τ : Fin t) (q : Fin τ.val → Fin r) (a b : Fin r) (hba : b ≠ a) :
    frobNorm (rsdOffTerm D U A τ q a b) ≤
      if (copySlice A τ).Nonempty then
        rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
          rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
          frobNorm (reducedState (copySlice A τ)
            (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
              (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))
      else 0 := by
  classical
  let eBlk : (∀ c : Fin t, {j : Fin n // j ∈ copySlice A c} → Bool) ≃
      ((∀ c : {c : Fin t // c.val < τ.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) ×
        ({j : Fin n // j ∈ copySlice A τ} → Bool)) ×
      (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) :=
    { toFun := fun x => ((fun c => x c.1, x τ), fun c => x c.1)
      invFun := fun ⟨⟨xL, xM⟩, xR⟩ c =>
        if h1 : c.val < τ.val then xL ⟨c, h1⟩
        else if h2 : c = τ then h2 ▸ xM
        else xR ⟨c, by omega⟩
      left_inv := fun x => by
        funext c
        by_cases h1 : c.val < τ.val
        · simp [h1]
        · by_cases h2 : c = τ
          · subst h2; simp
          · simp [h1, h2]
      right_inv := fun ⟨⟨xL, xM⟩, xR⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext c; simp [c.2]
        · simp
        · funext c
          have h1 : ¬ c.1 < τ := by change ¬ c.1.val < τ.val; have := c.2; omega
          have h2 : c.1 ≠ τ := fun heq => by have := c.2; rw [heq] at this; omega
          simp [h1, h2] }
  let M_pre : Matrix (∀ c : {c : Fin t // c.val < τ.val}, {j : Fin n // j ∈ copySlice A c.1} →
        Bool)
      (∀ c : {c : Fin t // c.val < τ.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) ℂ :=
    fun x y => ∏ c : {c : Fin t // c.val < τ.val},
      reducedState (copySlice A c.1)
        (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U
          (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))) (x c) (y c)
  let M_mid := reducedState (copySlice A τ)
    (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
      (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))
  let eSufSplit : ({c : Fin t // τ.val + 1 ≤ c.val} → Fin n → Bool) ≃
      (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) ×
      (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∉ copySlice A c.1} → Bool) :=
    { toFun := fun z =>
        (fun c => (qubitSplitEquiv (copySlice A c.1) (z c)).1,
         fun c => (qubitSplitEquiv (copySlice A c.1) (z c)).2)
      invFun := fun ⟨xR, vR⟩ c => (qubitSplitEquiv (copySlice A c.1)).symm (xR c, vR c)
      left_inv := fun z => funext fun c => Equiv.symm_apply_apply _ _
      right_inv := fun ⟨xR, vR⟩ => Prod.ext
        (funext fun c => by simp) (funext fun c => by simp) }
  let applyUsuf (w : EuclideanSpace ℂ ({c : Fin t // τ.val + 1 ≤ c.val} → Fin n → Bool)) :
      EuclideanSpace ℂ
        ((∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) ×
         (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∉ copySlice A c.1} → Bool)) :=
    WithLp.toLp 2 fun p =>
      ∑ z : {c : Fin t // τ.val + 1 ≤ c.val} → Fin n → Bool,
        (∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
          (U : Matrix _ _ ℂ) (eSufSplit.symm p c) (z c)) * w.ofLp z
  let Wa := applyUsuf (rsdTailVec D (τ.val + 1) (snocBranch (τ := τ) q a))
  let Wb := applyUsuf (rsdTailVec D (τ.val + 1) (snocBranch (τ := τ) q b))
  let M_suf : Matrix
      (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool)
      (∀ c : {c : Fin t // τ.val + 1 ≤ c.val}, {j : Fin n // j ∈ copySlice A c.1} → Bool) ℂ :=
    Matrix.of fun xR yR => ∑ vR, Wa.ofLp (xR, vR) * star (Wb.ofLp (yR, vR))
  have hfactor : Matrix.reindex eBlk eBlk (rsdOffTerm D U A τ q a b) =
      (M_pre ⊗ₖ M_mid) ⊗ₖ M_suf := by
    have hW_expand : ∀ (d : Fin r) (xR yV),
        (applyUsuf (rsdTailVec D (τ.val + 1) (snocBranch (τ := τ) q d))).ofLp (xR, yV) =
          ∑ s : {c : Fin t // τ.val + 1 ≤ c.val} → Fin r,
            D.coeff (joinBranch (snocBranch (τ := τ) q d) s) *
              ∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
                (Cslib.Quantum.unitaryEquiv U
                  (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q d) s) c.1))).ofLp
                  ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, yV c)) := fun d xR yV => by
      simp only [applyUsuf, rsdTailVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hterm : ∀ z : {c : Fin t // τ.val + 1 ≤ c.val} → Fin n → Bool,
          (∏ c, (U : Matrix _ _ ℂ) (eSufSplit.symm (xR, yV) c) (z c)) *
            (D.coeff (joinBranch (snocBranch (τ := τ) q d) s) *
              ∏ c, (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q d) s) c.1)).ofLp
                (z c)) =
          D.coeff (joinBranch (snocBranch (τ := τ) q d) s) *
            ∏ c, (U : Matrix _ _ ℂ) ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, yV c))
                (z c) *
              (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q d) s) c.1)).ofLp
                (z c) := fun z => by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]; rfl
      simp_rw [hterm, ← Finset.mul_sum]
      have hps := (Fintype.prod_sum (fun (c : {c : Fin t // τ.val + 1 ≤ c.val})
          (w : Fin n → Bool) =>
        (U : Matrix _ _ ℂ) ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, yV c)) w *
          (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q d) s) c.1)).ofLp w)).symm
      rw [hps]; rfl
    let eC : Fin t ≃ ({c : Fin t // c.val < τ.val} ⊕ Unit) ⊕
        {c : Fin t // τ.val + 1 ≤ c.val} :=
      { toFun := fun c =>
          if h1 : c.val < τ.val then Sum.inl (Sum.inl ⟨c, h1⟩)
          else if h2 : c = τ then Sum.inl (Sum.inr ())
          else Sum.inr ⟨c, by omega⟩
        invFun := fun s => match s with
          | Sum.inl (Sum.inl c) => c.1
          | Sum.inl (Sum.inr ()) => τ
          | Sum.inr c => c.1
        left_inv := fun c => by
          by_cases h1 : c.val < τ.val
          · simp [h1]
          · by_cases h2 : c = τ
            · subst h2; simp
            · simp [h1, h2]
        right_inv := fun s => by
          cases s with
          | inl s' => cases s' with
            | inl c => simp [c.2]
            | inr u => cases u; simp
          | inr c =>
            have h1 : ¬ c.1.val < τ.val := by have := c.2; omega
            have h2 : c.1 ≠ τ := fun heq => by have := c.2; rw [heq] at this; omega
            simp [h1, h2] }
    ext ⟨⟨xL, xM⟩, xR⟩ ⟨⟨yL, yM⟩, yR⟩
    simp only [Matrix.reindex_apply, submatrix_apply, rsdOffTerm, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, piBlockMatrix, kroneckerMap_apply, M_suf, Matrix.of_apply]
    have hM_suf : ∑ vR, Wa.ofLp (xR, vR) * star (Wb.ofLp (yR, vR)) =
        ∑ s₁, ∑ s₂,
          (D.coeff (joinBranch (snocBranch (τ := τ) q a) s₁) *
            star (D.coeff (joinBranch (snocBranch (τ := τ) q b) s₂))) *
          ∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
            rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
              (joinBranch (snocBranch (τ := τ) q b) s₂) c.1 (xR c) (yR c) := by
      simp_rw [Wa, Wb, hW_expand, star_sum, star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      have hterm : ∀ vR : ∀ c : {c : Fin t // τ.val + 1 ≤ c.val},
            {j : Fin n // j ∉ copySlice A c.1} → Bool,
          D.coeff (joinBranch (snocBranch (τ := τ) q a) s₁) *
            (∏ c, (Cslib.Quantum.unitaryEquiv U
              (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q a) s₁) c.1))).ofLp
                ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, vR c))) *
            (star (D.coeff (joinBranch (snocBranch (τ := τ) q b) s₂)) *
              ∏ c, star ((Cslib.Quantum.unitaryEquiv U
                (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q b) s₂) c.1))).ofLp
                  ((qubitSplitEquiv (copySlice A c.1)).symm (yR c, vR c)))) =
          (D.coeff (joinBranch (snocBranch (τ := τ) q a) s₁) *
            star (D.coeff (joinBranch (snocBranch (τ := τ) q b) s₂))) *
            ∏ c, (Cslib.Quantum.unitaryEquiv U
              (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q a) s₁) c.1))).ofLp
                ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, vR c)) *
              star ((Cslib.Quantum.unitaryEquiv U
                (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q b) s₂) c.1))).ofLp
                  ((qubitSplitEquiv (copySlice A c.1)).symm (yR c, vR c))) := fun vR => by
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      simp_rw [hterm, ← Finset.mul_sum]
      have hps := (Fintype.prod_sum (fun (c : {c : Fin t // τ.val + 1 ≤ c.val})
          (v : {j : Fin n // j ∉ copySlice A c.1} → Bool) =>
        (Cslib.Quantum.unitaryEquiv U
          (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q a) s₁) c.1))).ofLp
            ((qubitSplitEquiv (copySlice A c.1)).symm (xR c, v)) *
          star ((Cslib.Quantum.unitaryEquiv U
            (D.vec c.1 (branchPrefix (joinBranch (snocBranch (τ := τ) q b) s₂) c.1))).ofLp
              ((qubitSplitEquiv (copySlice A c.1)).symm (yR c, v))))).symm
      rw [hps]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      simp [rsdBlkMat, reducedState_apply, ketBra_apply]
    rw [hM_suf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [← eC.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_unique (ι := Unit)]
    have hpre : (∏ c : {c : Fin t // c.val < τ.val},
        rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
          (joinBranch (snocBranch (τ := τ) q b) s₂) c.1
          (eBlk.symm ((xL, xM), xR) c.1) (eBlk.symm ((yL, yM), yR) c.1)) = M_pre xL yL := by
      refine Finset.prod_congr rfl fun c _ => ?_
      have hp1 : branchPrefix (joinBranch (snocBranch (τ := τ) q a) s₁) c.1 =
          fun j => q ⟨j.val, by have := c.2; omega⟩ := by
        funext j; simp [branchPrefix, joinBranch, snocBranch,
          show j.val < τ.val by have := c.2; omega,
          show j.val < τ.val + 1 by have := c.2; omega]
      have hp2 : branchPrefix (joinBranch (snocBranch (τ := τ) q b) s₂) c.1 =
          fun j => q ⟨j.val, by have := c.2; omega⟩ := by
        funext j; simp [branchPrefix, joinBranch, snocBranch,
          show j.val < τ.val by have := c.2; omega,
          show j.val < τ.val + 1 by have := c.2; omega]
      simp only [rsdBlkMat, hp1, hp2, ketBra_self, eBlk, Equiv.coe_fn_symm_mk, c.2, ↓reduceDIte]
    have hmid : rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
        (joinBranch (snocBranch (τ := τ) q b) s₂) τ
        (eBlk.symm ((xL, xM), xR) τ) (eBlk.symm ((yL, yM), yR) τ) = M_mid xM yM := by
      have hp1 : branchPrefix (joinBranch (snocBranch (τ := τ) q a) s₁) τ =
          snocBranch (τ := τ) q a := by
        funext j; simp [branchPrefix, joinBranch, j.isLt]
      have hp2 : branchPrefix (joinBranch (snocBranch (τ := τ) q b) s₂) τ =
          snocBranch (τ := τ) q b := by
        funext j; simp [branchPrefix, joinBranch, j.isLt]
      simp [rsdBlkMat, M_mid, hp1, hp2, eBlk]
    have hsuf : (∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
        rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
          (joinBranch (snocBranch (τ := τ) q b) s₂) c.1
          (eBlk.symm ((xL, xM), xR) c.1) (eBlk.symm ((yL, yM), yR) c.1)) =
        ∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
          rsdBlkMat D U A (joinBranch (snocBranch (τ := τ) q a) s₁)
            (joinBranch (snocBranch (τ := τ) q b) s₂) c.1 (xR c) (yR c) := by
      refine Finset.prod_congr rfl fun c _ => ?_
      have h1 : ¬ c.1 < τ := by change ¬ c.1.val < τ.val; have := c.2; omega
      have h2 : c.1 ≠ τ := fun heq => by have := c.2; rw [heq] at this; omega
      simp [eBlk, h1, h2]
    change _ * ((∏ c : {c : Fin t // c.val < τ.val},
        rsdBlkMat D U A _ _ c.1 (eBlk.symm ((xL, xM), xR) c.1) (eBlk.symm ((yL, yM), yR) c.1)) *
        rsdBlkMat D U A _ _ τ (eBlk.symm ((xL, xM), xR) τ) (eBlk.symm ((yL, yM), yR) τ) *
        (∏ c : {c : Fin t // τ.val + 1 ≤ c.val},
        rsdBlkMat D U A _ _ c.1 (eBlk.symm ((xL, xM), xR) c.1) (eBlk.symm ((yL, yM), yR) c.1))) = _
    rw [hpre, hmid, hsuf]; ring
  have hnorm_applyU : ∀ w, ‖applyUsuf w‖ = ‖w‖ := fun w =>
    norm_tensorUnitary_reindex_eq U eSufSplit w
  have hM_pre_le1 : frobNorm M_pre ≤ 1 := by
    have hsq : frobNormSq M_pre ≤ 1 := by
      rw [frobNormSq_eq_sum_norm_sq]
      simp_rw [M_pre, norm_prod, ← Finset.prod_pow]
      have hstep : ∀ x : (c : {c : Fin t // c.val < τ.val}) →
            {j : Fin n // j ∈ copySlice A c.1} → Bool,
          (∑ y : (c : {c : Fin t // c.val < τ.val}) → {j : Fin n // j ∈ copySlice A c.1} → Bool,
            ∏ c : {c : Fin t // c.val < τ.val},
              ‖reducedState (copySlice A c.1) (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U
                (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))) (x c) (y c)‖ ^ 2) =
          ∏ c : {c : Fin t // c.val < τ.val}, ∑ y : {j : Fin n // j ∈ copySlice A c.1} → Bool,
            ‖reducedState (copySlice A c.1) (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U
              (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))) (x c) y‖ ^ 2 :=
        fun x => (Fintype.prod_sum (fun (c : {c : Fin t // c.val < τ.val})
            (y : {j : Fin n // j ∈ copySlice A c.1} → Bool) =>
          ‖reducedState (copySlice A c.1) (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U
            (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))) (x c) y‖ ^ 2)).symm
      simp_rw [hstep]
      have hps2 := (Fintype.prod_sum (fun (c : {c : Fin t // c.val < τ.val})
          (x : {j : Fin n // j ∈ copySlice A c.1} → Bool) =>
        ∑ y : {j : Fin n // j ∈ copySlice A c.1} → Bool,
          ‖reducedState (copySlice A c.1) (Cslib.Quantum.pureState (Cslib.Quantum.unitaryEquiv U
            (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))) x y‖ ^ 2)).symm
      rw [hps2]
      refine prod_le_one_of_nonneg_le_one Finset.univ _ (fun c _ => by positivity) fun c _ => ?_
      rw [← frobNormSq_eq_sum_norm_sq, ← ketBra_self]
      have h1 := frobNormSq_reducedState_ketBra_le (copySlice A c.1)
        (Cslib.Quantum.unitaryEquiv U (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))
        (Cslib.Quantum.unitaryEquiv U (D.vec c.1 fun j => q ⟨j.val, by have := c.2; omega⟩))
      simpa [(Cslib.Quantum.unitaryEquiv U).norm_map, D.norm_vec] using h1
    nlinarith [frobNorm_sq M_pre, frobNorm_nonneg M_pre]
  have hM_suf_le : frobNorm M_suf ≤
      rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
        rsdPrefixNorm D τ (snocBranch (τ := τ) q b) := by
    refine (frobNorm_partialTrace_prod_le Wa Wb).trans (le_of_eq ?_)
    rw [hnorm_applyU, hnorm_applyU]; rfl
  rw [← frobNorm_reindex eBlk eBlk, hfactor, frobNorm_kronecker, frobNorm_kronecker]
  split_ifs with hne
  · calc
      frobNorm M_pre * frobNorm M_mid * frobNorm M_suf
          ≤ 1 * frobNorm M_mid *
              (rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hM_pre_le1 (frobNorm_nonneg _)) hM_suf_le
          (frobNorm_nonneg _) (mul_nonneg zero_le_one (frobNorm_nonneg _))
      _ = rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
            rsdPrefixNorm D τ (snocBranch (τ := τ) q b) * frobNorm M_mid := by ring
  · have hemp : copySlice A τ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hM_mid0 : M_mid = 0 := by
      ext x y
      simp only [M_mid, reducedState_apply, ketBra_apply, Matrix.zero_apply]
      let eFull : ({j : Fin n // j ∉ copySlice A τ} → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun v j => v ⟨j, by rw [hemp]; exact Finset.notMem_empty j⟩
          invFun := fun z j => z j.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have harg : ∀ (u : {j : Fin n // j ∈ copySlice A τ} → Bool)
          (v : {j : Fin n // j ∉ copySlice A τ} → Bool),
          (qubitSplitEquiv (copySlice A τ)).symm (u, v) = eFull v := fun u v => by
        funext j
        have hj : j ∉ copySlice A τ := by rw [hemp]; exact Finset.notMem_empty j
        rw [qubitSplitEquiv_symm_apply_of_notMem _ _ _ hj]
        rfl
      simp_rw [harg]
      rw [eFull.sum_comp (fun z =>
        (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a))).ofLp z *
          star ((Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))).ofLp z))]
      have horth : inner ℂ (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))
          (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a))) = 0 := by
        rw [(Cslib.Quantum.unitaryEquiv U).inner_map_map]
        exact D.orth_vec τ (snocBranch (τ := τ) q b) (snocBranch (τ := τ) q a)
          (fun j => by simp [snocBranch, j.isLt]) (by simp [snocBranch, hba])
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
      simpa [mul_comm] using horth
    rw [hM_mid0, frobNorm_zero, mul_zero, zero_mul]

/-- **Pointwise master Frobenius decomposition (`eq:pru2`)** for a `(t * n)`-qubit state with a
Recursive Schmidt Decomposition `D`: bounds `‖ρ_A(U) - 2^{-k} I‖₂` by the diagonal single-block
deviations plus the off-diagonal first-divergence terms, summing ONLY over nonempty slices
`copySlice A τ`. -/
theorem frobNorm_reducedState_parallelQuery_sub_maxMixed_le {t n r : ℕ}
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (A : Finset (Fin (t * n))) :
    frobNorm (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) ≤
      (∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
          frobNorm (reducedState (copySlice A τ)
            (Cslib.Quantum.pureState
              (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
            maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool))) +
      (∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
        ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
          rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
            rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
            frobNorm (reducedState (copySlice A τ)
              (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))) := by
  classical
  let eIdx : {w : Fin (t * n) // w ∈ A} ≃ Σ c : Fin t, {j : Fin n // j ∈ copySlice A c} :=
    { toFun := fun ⟨w, hw⟩ =>
        let p := (copyWireEquiv t n).symm w
        ⟨p.1, ⟨p.2, mem_copySlice_iff.mpr (by
          change copyWireEquiv t n ((copyWireEquiv t n).symm w) ∈ A
          rwa [Equiv.apply_symm_apply])⟩⟩
      invFun := fun ⟨c, ⟨j, hj⟩⟩ => ⟨copyWireEquiv t n (c, j), mem_copySlice_iff.mp hj⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.apply_symm_apply (copyWireEquiv t n) w)
      right_inv := fun ⟨c, ⟨j, hj⟩⟩ => by
        dsimp only
        have hsigma : ∀ {p : Fin t × Fin n} (_ : p = (c, j))
            (h1 : p.2 ∈ copySlice A p.1) (h2 : j ∈ copySlice A c),
            (⟨p.1, ⟨p.2, h1⟩⟩ : Σ c : Fin t, {j : Fin n // j ∈ copySlice A c}) =
              ⟨c, ⟨j, h2⟩⟩ := by intro p hp h1 h2; subst hp; rfl
        exact hsigma (Equiv.symm_apply_apply (copyWireEquiv t n) (c, j)) _ hj }
  let eBits : ({w : Fin (t * n) // w ∈ A} → Bool) ≃
      (∀ c : Fin t, {j : Fin n // j ∈ copySlice A c} → Bool) :=
    { toFun := fun f c j => f (eIdx.symm ⟨c, j⟩)
      invFun := fun g w => g (eIdx w).1 (eIdx w).2
      left_inv := fun f => funext fun w => by simp
      right_inv := fun g => funext fun c => funext fun j => by
        dsimp only; rw [eIdx.apply_symm_apply] }
  let eComp : {w : Fin (t * n) // w ∉ A} ≃ Σ c : Fin t, {j : Fin n // j ∉ copySlice A c} :=
    { toFun := fun ⟨w, hw⟩ =>
        let p := (copyWireEquiv t n).symm w
        ⟨p.1, ⟨p.2, fun hmem => hw (by
          have h2 : copyWireEquiv t n ((copyWireEquiv t n).symm w) ∈ A :=
            mem_copySlice_iff.mp hmem
          rwa [Equiv.apply_symm_apply] at h2)⟩⟩
      invFun := fun ⟨c, ⟨j, hj⟩⟩ =>
        ⟨copyWireEquiv t n (c, j), fun hmem => hj (mem_copySlice_iff.mpr hmem)⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (Equiv.apply_symm_apply (copyWireEquiv t n) w)
      right_inv := fun ⟨c, ⟨j, hj⟩⟩ => by
        dsimp only
        have hsigma : ∀ {p : Fin t × Fin n} (_ : p = (c, j))
            (h1 : p.2 ∉ copySlice A p.1) (h2 : j ∉ copySlice A c),
            (⟨p.1, ⟨p.2, h1⟩⟩ : Σ c : Fin t, {j : Fin n // j ∉ copySlice A c}) =
              ⟨c, ⟨j, h2⟩⟩ := by intro p hp h1 h2; subst hp; rfl
        exact hsigma (Equiv.symm_apply_apply (copyWireEquiv t n) (c, j)) _ hj }
  let eCompBits : ({w : Fin (t * n) // w ∉ A} → Bool) ≃
      (∀ c : Fin t, {j : Fin n // j ∉ copySlice A c} → Bool) :=
    { toFun := fun f c j => f (eComp.symm ⟨c, j⟩)
      invFun := fun g w => g (eComp w).1 (eComp w).2
      left_inv := fun f => funext fun w => by simp
      right_inv := fun g => funext fun c => funext fun j => by
        dsimp only; rw [eComp.apply_symm_apply] }
  have hexpand : Matrix.reindex eBits eBits (reducedState A (parallelQueryState t U ψ)) =
      ∑ i : Fin t → Fin r, ∑ j : Fin t → Fin r,
        (D.coeff i * star (D.coeff j)) • piBlockMatrix (rsdBlkMat D U A i j) := by
    ext x y
    simp only [Matrix.reindex_apply, submatrix_apply, reducedState_apply, parallelQueryState,
      Cslib.Quantum.pureState_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      piBlockMatrix]
    simp_rw [parallelUnitary_apply_rsd D]
    rw [← eCompBits.symm.sum_comp]
    have hsplit : ∀ (u : ∀ c : Fin t, {q : Fin n // q ∈ copySlice A c} → Bool)
        (v : ∀ c : Fin t, {q : Fin n // q ∉ copySlice A c} → Bool) (c : Fin t),
        (fun q : Fin n =>
          (qubitSplitEquiv A).symm (eBits.symm u, eCompBits.symm v) (copyWireEquiv t n (c, q))) =
        (qubitSplitEquiv (copySlice A c)).symm (u c, v c) := fun u v c => by
      funext q
      by_cases hq : copyWireEquiv t n (c, q) ∈ A
      · have hqc : q ∈ copySlice A c := mem_copySlice_iff.mpr hq
        rw [qubitSplitEquiv_symm_apply_of_mem _ _ _ hq,
          qubitSplitEquiv_symm_apply_of_mem _ _ _ hqc]
        change u (eIdx ⟨copyWireEquiv t n (c, q), hq⟩).1 (eIdx ⟨copyWireEquiv t n (c, q), hq⟩).2 =
          u c ⟨q, hqc⟩
        have hidx : eIdx ⟨copyWireEquiv t n (c, q), hq⟩ = ⟨c, ⟨q, hqc⟩⟩ :=
          (eIdx.eq_symm_apply).mp rfl
        rw [hidx]
      · have hqc : q ∉ copySlice A c := fun hm => hq (mem_copySlice_iff.mp hm)
        rw [qubitSplitEquiv_symm_apply_of_notMem _ _ _ hq,
          qubitSplitEquiv_symm_apply_of_notMem _ _ _ hqc]
        change v (eComp ⟨copyWireEquiv t n (c, q), hq⟩).1
          (eComp ⟨copyWireEquiv t n (c, q), hq⟩).2 = v c ⟨q, hqc⟩
        have hidx : eComp ⟨copyWireEquiv t n (c, q), hq⟩ = ⟨c, ⟨q, hqc⟩⟩ :=
          (eComp.eq_symm_apply).mp rfl
        rw [hidx]
    simp_rw [hsplit, star_sum, star_mul', star_prod, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod_sum : (∑ v : ∀ c : Fin t, {q : Fin n // q ∉ copySlice A c} → Bool,
        D.coeff i * (∏ c : Fin t, (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix i c))).ofLp
            ((qubitSplitEquiv (copySlice A c)).symm (x c, v c))) *
          (star (D.coeff j) * ∏ c : Fin t,
            star ((Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix j c))).ofLp
              ((qubitSplitEquiv (copySlice A c)).symm (y c, v c))))) =
        (D.coeff i * star (D.coeff j)) *
          ∏ c : Fin t, rsdBlkMat D U A i j c (x c) (y c) := by
      have hterm : ∀ v : ∀ c : Fin t, {q : Fin n // q ∉ copySlice A c} → Bool,
          D.coeff i * (∏ c : Fin t,
              (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix i c))).ofLp
                ((qubitSplitEquiv (copySlice A c)).symm (x c, v c))) *
            (star (D.coeff j) * ∏ c : Fin t,
              star ((Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix j c))).ofLp
                ((qubitSplitEquiv (copySlice A c)).symm (y c, v c)))) =
          (D.coeff i * star (D.coeff j)) *
            ∏ c : Fin t, (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix i c))).ofLp
              ((qubitSplitEquiv (copySlice A c)).symm (x c, v c)) *
              star ((Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix j c))).ofLp
                ((qubitSplitEquiv (copySlice A c)).symm (y c, v c))) := fun v => by
        rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      simp_rw [hterm, ← Finset.mul_sum]
      have hps := (Fintype.prod_sum (fun (c : Fin t)
          (v : {q : Fin n // q ∉ copySlice A c} → Bool) =>
        (Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix i c))).ofLp
          ((qubitSplitEquiv (copySlice A c)).symm (x c, v)) *
        star ((Cslib.Quantum.unitaryEquiv U (D.vec c (branchPrefix j c))).ofLp
          ((qubitSplitEquiv (copySlice A c)).symm (y c, v))))).symm
      rw [hps]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      simp [rsdBlkMat, reducedState_apply, ketBra_apply]
    exact hprod_sum
  have hmx_re : Matrix.reindex eBits eBits (maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) =
      piBlockMatrix (fun c : Fin t => maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)) := by
    ext x y
    simp only [Matrix.reindex_apply, submatrix_apply, maxMixed_apply, piBlockMatrix,
      eBits.symm.injective.eq_iff, Fintype.card_congr eBits]
    by_cases hxy : x = y
    · subst hxy; simp [Fintype.card_pi, Nat.cast_prod, Finset.prod_inv_distrib]
    · rw [ite_eq_right hxy]
      have ⟨c, hc⟩ : ∃ c, x c ≠ y c := by by_contra h; push Not at h; exact hxy (funext h)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)
  let diagSum := ∑ i : Fin t → Fin r,
    ((‖D.coeff i‖ ^ 2 : ℝ) : ℂ) •
      (piBlockMatrix (rsdBlkMat D U A i i) -
        piBlockMatrix (fun c : Fin t => maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)))
  let offSum := ∑ τ : Fin t, ∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
    ∑ b ∈ Finset.univ.filter (· ≠ a), rsdOffTerm D U A τ q a b
  have hdecomp : Matrix.reindex eBits eBits (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) = diagSum + offSum := by
    have hsub_re : Matrix.reindex eBits eBits (reducedState A (parallelQueryState t U ψ) -
          maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) =
        Matrix.reindex eBits eBits (reducedState A (parallelQueryState t U ψ)) -
          Matrix.reindex eBits eBits (maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)) := by
      ext x y; rfl
    rw [hsub_re, hexpand, hmx_re]
    have hdiag_coeff : ∑ i : Fin t → Fin r, ((‖D.coeff i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, D.sum_norm_sq, Complex.ofReal_one]
    have hdiag_rw : diagSum =
        (∑ i : Fin t → Fin r, (D.coeff i * star (D.coeff i)) •
          piBlockMatrix (rsdBlkMat D U A i i)) -
          piBlockMatrix (fun c : Fin t => maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)) := by
      simp only [diagSum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hdiag_coeff,
        one_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    let OffPairs := Finset.univ.filter fun p : (Fin t → Fin r) × (Fin t → Fin r) => p.1 ≠ p.2
    have hsplit_pair : (∑ i : Fin t → Fin r, ∑ j : Fin t → Fin r,
          (D.coeff i * star (D.coeff j)) • piBlockMatrix (rsdBlkMat D U A i j)) =
        (∑ i : Fin t → Fin r, (D.coeff i * star (D.coeff i)) •
          piBlockMatrix (rsdBlkMat D U A i i)) +
        ∑ p ∈ OffPairs, (D.coeff p.1 * star (D.coeff p.2)) •
          piBlockMatrix (rsdBlkMat D U A p.1 p.2) := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : (Fin t → Fin r) × (Fin t → Fin r) => p.1 = p.2)]
      congr 1
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h
            (((Finset.mem_filter.mp hp₁).2.symm.trans h).trans (Finset.mem_filter.mp hp₂).2))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
          (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    have hoff_eq : ∑ p ∈ OffPairs,
          (D.coeff p.1 * star (D.coeff p.2)) • piBlockMatrix (rsdBlkMat D U A p.1 p.2) =
        offSum :=
      sum_offPairs_eq_sum_firstDiff t r fun i j =>
        (D.coeff i * star (D.coeff j)) • piBlockMatrix (rsdBlkMat D U A i j)
    rw [hdiag_rw, ← hoff_eq, hsplit_pair]
    abel
  have htri_frob : ∀ {α : Type} (s : Finset α)
      (f : α → Matrix (∀ c : Fin t, {q : Fin n // q ∈ copySlice A c} → Bool)
        (∀ c : Fin t, {q : Fin n // q ∈ copySlice A c} → Bool) ℂ),
      frobNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, frobNorm (f x) := by
    intro α s f
    induction s using Finset.induction_on with
    | empty => simp [frobNorm_zero]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)
  have hdiag_le : frobNorm diagSum ≤
      ∑ i : Fin t → Fin r, ‖D.coeff i‖ ^ 2 *
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
          frobNorm (reducedState (copySlice A τ)
            (Cslib.Quantum.pureState
              (Cslib.Quantum.unitaryEquiv U (D.vec τ (branchPrefix i τ)))) -
            maxMixed ({j : Fin n // j ∈ copySlice A τ} → Bool)) := by
    refine (htri_frob Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hM_le1 : ∀ c : Fin t, frobNorm (rsdBlkMat D U A i i c) ≤ 1 := fun c =>
      frobNorm_reducedState_ketBra_le_one (copySlice A c)
        (by rw [(Cslib.Quantum.unitaryEquiv U).norm_map, D.norm_vec])
        (by rw [(Cslib.Quantum.unitaryEquiv U).norm_map, D.norm_vec])
    have hN_le1 : ∀ c : Fin t,
        frobNorm (maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)) ≤ 1 := fun c => by
      have hsq : frobNormSq (maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)) ≤ 1 := by
        rw [frobNormSq_eq_sum_norm_sq]
        have hterm : ∀ x : {q : Fin n // q ∈ copySlice A c} → Bool,
            ∑ y : {q : Fin n // q ∈ copySlice A c} → Bool,
              ‖maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool) x y‖ ^ 2 =
            ((Fintype.card ({q : Fin n // q ∈ copySlice A c} → Bool) : ℝ) ^ 2)⁻¹ := fun x => by
          rw [Finset.sum_eq_single x]
          · simp [maxMixed_apply, norm_inv]
          · intro y _ hy; simp [maxMixed_apply, Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc_pos : (0 : ℝ) < (Fintype.card ({q : Fin n // q ∈ copySlice A c} → Bool) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hc_ge1 : (1 : ℝ) ≤ (Fintype.card ({q : Fin n // q ∈ copySlice A c} → Bool) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := {q : Fin n // q ∈ copySlice A c} → Bool)
        rw [mul_inv_le_iff₀ (pow_pos hc_pos 2), one_mul, sq]; nlinarith
      nlinarith [frobNorm_sq (maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool)),
        frobNorm_nonneg (maxMixed ({q : Fin n // q ∈ copySlice A c} → Bool))]
    refine (frobNorm_piBlockMatrix_sub_le _ _ hM_le1 hN_le1).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun τ : Fin t => (copySlice A τ).Nonempty)]
    have hzero_emp : ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => ¬ (copySlice A τ).Nonempty),
        frobNorm (rsdBlkMat D U A i i τ - maxMixed ({q : Fin n // q ∈ copySlice A τ} → Bool)) =
        0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hemp : copySlice A τ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hτ).2
      have huniq : Unique ({q : Fin n // q ∈ copySlice A τ} → Bool) :=
        ⟨⟨fun x => False.elim (Finset.notMem_empty x.1 (hemp ▸ x.2))⟩,
         fun f => funext fun x => False.elim (Finset.notMem_empty x.1 (hemp ▸ x.2))⟩
      have hdm : Cslib.Quantum.IsDensityMatrix (rsdBlkMat D U A i i τ) := by
        dsimp only [rsdBlkMat]; rw [ketBra_self]
        exact isDensityMatrix_reducedState _ (Cslib.Quantum.isDensityMatrix_pureState
          (by rw [(Cslib.Quantum.unitaryEquiv U).norm_map, D.norm_vec]))
      have heq : rsdBlkMat D U A i i τ = maxMixed ({q : Fin n // q ∈ copySlice A τ} → Bool) := by
        ext a b
        obtain rfl : a = default := Subsingleton.elim a default
        obtain rfl : b = default := Subsingleton.elim b default
        have htr := hdm.trace_eq_one
        rw [Matrix.trace, Fintype.sum_unique] at htr
        rw [maxMixed_apply, Fintype.card_unique]
        simp only [↓reduceIte, Nat.cast_one, inv_one]
        have hd_eq : @default ({q : Fin n // q ∈ copySlice A τ} → Bool) Pi.instInhabited =
            @default ({q : Fin n // q ∈ copySlice A τ} → Bool) Unique.instInhabited :=
          Subsingleton.elim _ _
        rw [hd_eq]; simpa only [Matrix.diag_apply] using htr
      rw [heq, sub_self, frobNorm_zero]
    rw [hzero_emp, add_zero]
    exact Finset.sum_le_sum fun τ _ => le_of_eq (by dsimp only [rsdBlkMat]; rw [ketBra_self])
  have hoff_le : frobNorm offSum ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
        ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
          rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
            rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
            frobNorm (reducedState (copySlice A τ)
              (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))) := by
    calc
      frobNorm offSum
          ≤ ∑ τ : Fin t, frobNorm (∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
              ∑ b ∈ Finset.univ.filter (· ≠ a), rsdOffTerm D U A τ q a b) :=
            htri_frob Finset.univ _
      _ ≤ ∑ τ : Fin t, ∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
            ∑ b ∈ Finset.univ.filter (· ≠ a), frobNorm (rsdOffTerm D U A τ q a b) :=
        Finset.sum_le_sum fun τ _ => (htri_frob Finset.univ _).trans
          (Finset.sum_le_sum fun q _ => (htri_frob Finset.univ _).trans
            (Finset.sum_le_sum fun a _ => htri_frob _ _))
      _ ≤ ∑ τ : Fin t, ∑ q : Fin τ.val → Fin r, ∑ a : Fin r,
            ∑ b ∈ Finset.univ.filter (· ≠ a),
              if (copySlice A τ).Nonempty then
                rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                  rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                  frobNorm (reducedState (copySlice A τ)
                    (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                      (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b)))))
              else 0 :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b hb =>
            frobNorm_rsdOffTerm_le D U A τ q a b (Finset.mem_filter.mp hb).2
      _ = ∑ τ ∈ Finset.univ.filter (fun τ : Fin t => (copySlice A τ).Nonempty),
            ∑ q : Fin τ.val → Fin r, ∑ a : Fin r, ∑ b ∈ Finset.univ.filter (· ≠ a),
              rsdPrefixNorm D τ (snocBranch (τ := τ) q a) *
                rsdPrefixNorm D τ (snocBranch (τ := τ) q b) *
                frobNorm (reducedState (copySlice A τ)
                  (ketBra (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q a)))
                    (Cslib.Quantum.unitaryEquiv U (D.vec τ (snocBranch (τ := τ) q b))))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs <;> simp
  rw [← frobNorm_reindex eBits eBits, hdecomp]
  exact (frobNorm_add_le diagSum offSum).trans (add_le_add hdiag_le hoff_le)

/-! ### Continuity of the reduced-state trace norm on `U(2^n)` -/

/-- Continuity of `U ↦ (parallelUnitary t U ψ).ofLp z` on `U(2^n)`. -/
theorem continuous_parallelUnitary_apply {t n r : ℕ} {ψ : Cslib.Quantum.Qubits (t * n)}
    (D : RecursiveSchmidtDecomp t n r ψ) (z : Fin (t * n) → Bool) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (Cslib.Quantum.unitaryEquiv (parallelUnitary t U) ψ).ofLp z := by
  simp_rw [parallelUnitary_apply_rsd D]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun τ _ => ?_
  have heq : (fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (Cslib.Quantum.unitaryEquiv U (D.vec τ (fun j => i ⟨j.val, by omega⟩))).ofLp
        (fun q => z (copyWireEquiv t n (τ, q)))) =
      fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ => ∑ y : Fin n → Bool,
        (U : Matrix _ _ ℂ) (fun q => z (copyWireEquiv t n (τ, q))) y *
          (D.vec τ (fun j => i ⟨j.val, by omega⟩)).ofLp y := by
    funext U; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ continuous_const
  exact ((continuous_apply y).comp
    (continuous_apply (A := fun _ : Fin n → Bool => (Fin n → Bool) → ℂ) _)).comp
    continuous_subtype_val

/-- Continuity of `U ↦ ‖ρ_A(U) - 2^{-|A|} I‖₁` on `U(2^n)`. -/
theorem continuous_traceNorm_reducedState_parallelQuery {t n r : ℕ}
    {ψ : Cslib.Quantum.Qubits (t * n)} (D : RecursiveSchmidtDecomp t n r ψ)
    (A : Finset (Fin (t * n))) :
    Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      (reducedState A (parallelQueryState t U ψ) -
        maxMixed ({w : Fin (t * n) // w ∈ A} → Bool)).traceNorm := by
  have hredA : ∀ a₁ a₂, Continuous fun U : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      reducedState A (parallelQueryState t U ψ) a₁ a₂ := fun a₁ a₂ => by
    simp_rw [reducedState_apply, parallelQueryState, Cslib.Quantum.pureState_apply]
    exact continuous_finsetSum _ fun b _ =>
      (continuous_parallelUnitary_apply D _).mul
        (continuous_star.comp (continuous_parallelUnitary_apply D _))
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff']
  intro ε' hε'
  let dA := Fintype.card ({w : Fin (t * n) // w ∈ A} → Bool)
  have hd_pos : 0 < Real.sqrt (dA : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hcf : Continuous fun V : Matrix.unitaryGroup (Fin n → Bool) ℂ =>
      frobNorm (reducedState A (parallelQueryState t V ψ) -
        reducedState A (parallelQueryState t U ψ)) := by
    have hfr : ∀ X : Matrix ({w : Fin (t * n) // w ∈ A} → Bool)
        ({w : Fin (t * n) // w ∈ A} → Bool) ℂ, frobNorm X = Real.sqrt (frobNormSq X) := fun X => by
      rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg X)]
    simp_rw [hfr]
    refine Real.continuous_sqrt.comp ?_
    simp_rw [frobNormSq_eq_sum_norm_sq, Matrix.sub_apply]
    exact continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun a₂ _ =>
      ((hredA a₁ a₂).sub continuous_const).norm.pow 2
  have h0 : frobNorm (reducedState A (parallelQueryState t U ψ) -
      reducedState A (parallelQueryState t U ψ)) = 0 := by rw [sub_self, frobNorm_zero]
  have hb := Metric.continuousAt_iff'.mp (hcf.continuousAt (x := U))
    (ε' / Real.sqrt dA) (div_pos hε' hd_pos)
  refine hb.mono fun V hfb => ?_
  rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hfb
  let P := reducedState A (parallelQueryState t V ψ) - maxMixed _
  let Q := reducedState A (parallelQueryState t U ψ) - maxMixed _
  have hPQ : P - Q = reducedState A (parallelQueryState t V ψ) -
      reducedState A (parallelQueryState t U ψ) := by dsimp only [P, Q]; abel
  have ht1 : P.traceNorm - Q.traceNorm ≤ (P - Q).traceNorm := by
    have := Matrix.traceNorm_add_le (P - Q) Q; rw [sub_add_cancel] at this; linarith
  have ht2 : Q.traceNorm - P.traceNorm ≤ (P - Q).traceNorm := by
    have := Matrix.traceNorm_add_le (Q - P) P; rw [sub_add_cancel] at this
    have hn : (Q - P).traceNorm = (P - Q).traceNorm := by
      have : Q - P = (-1 : ℂ) • (P - Q) := by ext i j; simp
      rw [this, Matrix.traceNorm_smul]; simp
    linarith
  rw [Real.dist_eq]
  calc
    |P.traceNorm - Q.traceNorm| ≤ (P - Q).traceNorm := abs_le.mpr ⟨by linarith, ht1⟩
    _ ≤ Real.sqrt dA * frobNorm (P - Q) := traceNorm_le_sqrt_card_mul_frobNorm (P - Q)
    _ < Real.sqrt dA * (ε' / Real.sqrt dA) := by
      rw [hPQ]; exact mul_lt_mul_of_pos_left hfb hd_pos
    _ = ε' := mul_div_cancel₀ ε' hd_pos.ne'

end Papers.arxiv_2507_18796
