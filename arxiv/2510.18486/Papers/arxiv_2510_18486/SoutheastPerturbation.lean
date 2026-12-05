module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18486.AnalyticSingular
public import Papers.arxiv_2510_18486.ReducedPencilExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Gram Isometry and Optimal Southeast Submatrix Perturbation

Formalization of the singular-vector Gram equality and optimal southeast block perturbation in
Sections 2.2 and 3.2 of `arXiv:2510.18486v1`:

1. **Gram equality at a simple local extremum (Lemmas 2.6 `\label{lem3}` and 3.4
   `\label{lem3k}`)**: at any local extremum `γ_*` where `s_{idx}(S_k(D, γ_*))` is a simple
   singular value, every unit singular pair `(u, v)` satisfies
   `(blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v`.
2. **Invariant subspace equation and optimal southeast perturbation (`\label{meq}`,
   lines 336–393 and 512–561)**: construction of the reversed-column invariant basis matrix `W`
   and upper-triangular target matrix `E` with diagonal `(λ_k, …, λ_1)`, proof of
   `K_{X_*} * W = W * E` for `X_* = D + optimalBlockDelta α U V`, characteristic-polynomial
   divisibility `∏ i, (X - C (lam i)) ∣ (seBlockPerturb A B C X_*).charpoly`, spectral inclusion
   `lam i ∈ spectrum ℂ (seBlockPerturb A B C X_*)`, and spectral-norm optimality `‖X_* - D‖ = α`.

## Main declarations

- `Papers.arxiv_2510_18486.conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil`: Gram equality
  `(blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v` (Lemmas 2.6 and 3.4).
- `Papers.arxiv_2510_18486.seInvariantBasisMatrix`,
  `Papers.arxiv_2510_18486.seUpperTriangularTarget`: invariant basis matrix `W` and target
  upper-triangular matrix `E`.
- `Papers.arxiv_2510_18486.seBlockPerturb_mul_seInvariantBasisMatrix`: invariant subspace
  equation `K_{X_*} * W = W * E`.
- `Papers.arxiv_2510_18486.prod_X_sub_C_dvd_charpoly_seBlockPerturb_optimal`,
  `Papers.arxiv_2510_18486.mem_spectrum_seBlockPerturb_optimal`: characteristic-polynomial
  divisibility and spectral inclusion for `K_{X_*}`.
- `Papers.arxiv_2510_18486.optimalSoutheastPerturb`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_three`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_of_isLocalExtr_simple`,
  `Papers.arxiv_2510_18486.injective_mulVec_blockCols_two`,
  `Papers.arxiv_2510_18486.optimalSoutheastPerturb_two_of_isLocalExtr_simple`: main optimal
  southeast perturbation theorems and `k = 2` automatic full-rank theorem.

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Section 2.2 (lines 331–393) and
  Section 3.2 (lines 509–561).

## Formalization Notes

- In Lemma 3.4 (`\label{lem3k}`, lines 509–511 of `arXiv:2510.18486v1`), the paper omits Lemma 2.6's
  full-rank assumption on `U(γ_*)` and `V(γ_*)` and asserts it unconditionally for all `k`.
  For `k = 2`, full rank holds automatically whenever `γ_* 0 1 ≠ 0` and `N₀₁` is invertible
  (`injective_mulVec_blockCols_two`), whereas for `k ≥ 3` it is false even with `γ_{*ij} > 0`,
  `M_i` and `N_{ij}` invertible, and `s_{k(m - 1)}` simple at a global maximizer (counterexample
  in `Papers/arxiv_2510_18486/ErrataCounterexamples.lean`).
- In Section 3.2 (lines 554–559 of `arXiv:2510.18486v1`), the expansion of the first column of
  `K_{X_*} W = W E` prints `\lambda_1` and `A_1^{-1}` instead of `\lambda_k` and `A_k^{-1}`
  (matching `M_k v_k(\gamma) = s u_k(\gamma)` and line 535); similarly, Section 2.2 (lines 361–374)
  orders the diagonal of `E` as `(\lambda_1, \lambda_2, \lambda_3)` rather than
  `(\lambda_3, \lambda_2, \lambda_1)` before expanding the first column with `\lambda_3`.
  `seUpperTriangularTarget` uses the consistent general `k × k` reversed-diagonal convention
  `lam (Fin.rev j)` so `K_{X_*} * W = W * E` holds identically for all `k`; see
  `Papers/arxiv_2510_18486/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix Polynomial Module WithLp Filter Set
open scoped Kronecker InnerProductSpace Topology

namespace Papers.arxiv_2510_18486

/-! ### Part 1: Gram equality at a simple local extremum (Lemmas 2.6 and 3.4) -/

section GramEquality

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

private lemma hasDerivAt_shiftedPencil_slice {k : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Matrix ι ι ℂ) (lam : Fin k → ℂ) (γ₀ d : Fin k → Fin k → ℂ) (p q : Fin k × ι) :
    HasDerivAt (fun z : ℂ ↦ shiftedPencil T lam (γ₀ + z • d) p q)
      ((upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι ι ℂ)) p q) 0 := by
  have heq : (fun z : ℂ ↦ shiftedPencil T lam (γ₀ + z • d) p q) =
      fun z : ℂ ↦ shiftedPencil T lam γ₀ p q +
        z * (upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι ι ℂ)) p q := by
    ext z; rcases p with ⟨i, r⟩; rcases q with ⟨j, s⟩
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : i < j <;> simp [hij, hlt, add_mul, mul_assoc]
  rw [heq]
  convert (hasDerivAt_const (0 : ℂ) (shiftedPencil T lam γ₀ p q)).add
    ((hasDerivAt_id (0 : ℂ)).mul_const ((upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι ι ℂ)) p q))
    using 1
  · ext z; simp
  · simp

private lemma hasDerivAt_shiftedPencilInv_slice {k : ℕ} (A : Matrix ι₁ ι₁ ℂ) (lam : Fin k → ℂ)
    (γ₀ d : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))) (p q : Fin k × ι₁) :
    HasDerivAt (fun z : ℂ ↦ shiftedPencilInv A lam (γ₀ + z • d) p q)
      (-(shiftedPencilInv A lam γ₀ * (upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) *
          shiftedPencilInv A lam γ₀) p q) 0 := by
  have hdiff : ∀ p' q' : Fin k × ι₁,
      DifferentiableAt ℂ (fun z : ℂ ↦ shiftedPencilInv A lam (γ₀ + z • d) p' q') 0 := by
    intro ⟨i, r⟩ ⟨j, s⟩
    have hind : ∀ n : ℕ, ∀ i' j' : Fin k, k - i'.val = n → ∀ r' s' : ι₁,
        DifferentiableAt ℂ
          (fun z : ℂ ↦ shiftedPencilInvBlock A lam (γ₀ + z • d) i' j' r' s') 0 := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro i' j' hn r' s'
          rcases lt_trichotomy i' j' with hlt | rfl | hgt
          · rw [show (fun z : ℂ ↦ shiftedPencilInvBlock A lam (γ₀ + z • d) i' j' r' s') =
                fun z : ℂ ↦ -∑ t : ι₁, (A - lam i' • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ r' t *
                  ∑ u ∈ Finset.Ioc i' j', (γ₀ i' u + z * d i' u) *
                    shiftedPencilInvBlock A lam (γ₀ + z • d) u j' t s' by
              ext z; rw [shiftedPencilInvBlock_of_lt A lam (γ₀ + z • d) hlt]
              simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply,
                Matrix.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, neg_inj]
              rw [Finset.sum_comm]]
            refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun t _ ↦
              DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun u hu ↦ ?_) _)
            have hiu : i' < u := (Finset.mem_Ioc.mp hu).1
            have huk : u.val < k := u.isLt
            have hiu' : i'.val < u.val := hiu
            exact ((differentiableAt_const _).add (differentiableAt_id.mul_const _)).mul
              (ih (k - u.val) (by omega) u j' rfl t s')
          · rw [show (fun z : ℂ ↦ shiftedPencilInvBlock A lam (γ₀ + z • d) i' i' r' s') =
              fun _ ↦ (A - lam i' • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ r' s' by ext z; simp]
            exact differentiableAt_const _
          · rw [show (fun z : ℂ ↦ shiftedPencilInvBlock A lam (γ₀ + z • d) i' j' r' s') =
              fun _ ↦ 0 by ext z; simp [shiftedPencilInvBlock_of_gt A lam (γ₀ + z • d) hgt]]
            exact differentiableAt_const _
    exact hind (k - i.val) i j rfl r s
  let f : ℂ → Matrix (Fin k × ι₁) (Fin k × ι₁) ℂ := fun z ↦ shiftedPencilInv A lam (γ₀ + z • d)
  let g : ℂ → Matrix (Fin k × ι₁) (Fin k × ι₁) ℂ := fun z ↦ shiftedPencil A lam (γ₀ + z • d)
  let f' : Matrix (Fin k × ι₁) (Fin k × ι₁) ℂ :=
    Matrix.of fun a b ↦ deriv (fun z : ℂ ↦ f z a b) 0
  let g' : Matrix (Fin k × ι₁) (Fin k × ι₁) ℂ := upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)
  have hleib : f' * g 0 + f 0 * g' = 0 := by
    ext a b
    have h0 : HasDerivAt (fun z : ℂ ↦ (f z * g z) a b) 0 0 := by
      rw [show (fun z : ℂ ↦ (f z * g z) a b) = fun _ ↦ (1 : Matrix _ _ ℂ) a b by
        ext z; exact congrArg (fun M : Matrix _ _ ℂ ↦ M a b)
          (shiftedPencilInv_mul_shiftedPencil A lam (γ₀ + z • d) hA)]
      exact hasDerivAt_const 0 _
    have hsum : HasDerivAt (fun z : ℂ ↦ ∑ c : Fin k × ι₁, f z a c * g z c b)
        (∑ c : Fin k × ι₁, (f' a c * g 0 c b + f 0 a c * g' c b)) 0 :=
      HasDerivAt.fun_sum fun c _ ↦
        ((hdiff a c).hasDerivAt).mul (hasDerivAt_shiftedPencil_slice A lam γ₀ d c b)
    have hu := (h0.unique hsum).symm
    rw [Finset.sum_add_distrib] at hu
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]; exact hu
  have hf'_eq : f' = -(f 0 * g' * f 0) := by
    have h1 := congrArg (· * f 0) hleib
    simp only [Matrix.add_mul, Matrix.zero_mul] at h1
    have hgf : g 0 * f 0 = 1 := by
      simpa [g, f] using shiftedPencil_mul_shiftedPencilInv A lam γ₀ hA
    rw [Matrix.mul_assoc f', hgf, Matrix.mul_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hf_pq := (hdiff p q).hasDerivAt
  change HasDerivAt (fun z : ℂ ↦ f z p q) (f' p q) 0 at hf_pq
  rw [hf'_eq] at hf_pq
  convert hf_pq using 2
  simp [f, g']

private lemma hasDerivAt_reducedPencil_slice {k : ℕ} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ) (γ₀ d : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))) (p q : Fin k × ι₂) :
    HasDerivAt (fun z : ℂ ↦ reducedPencil A B C D lam (γ₀ + z • d) p q)
      (((upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) +
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C) * shiftedPencilInv A lam γ₀ *
          (upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) *
          shiftedPencilInv A lam γ₀ * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B)) p q) 0 := by
  let C_hat : Matrix (Fin k × ι₂) (Fin k × ι₁) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C
  let B_hat : Matrix (Fin k × ι₁) (Fin k × ι₂) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B
  rw [show (fun z : ℂ ↦ reducedPencil A B C D lam (γ₀ + z • d) p q) =
      fun z : ℂ ↦ shiftedPencil D lam (γ₀ + z • d) p q -
        ∑ a : Fin k × ι₁, ∑ b : Fin k × ι₁,
          C_hat p a * (shiftedPencilInv A lam (γ₀ + z • d) a b * B_hat b q) by
    ext z; rw [reducedPencil_eq_sub_of_isUnit A B C D lam (γ₀ + z • d) hA]
    simp [C_hat, B_hat, Matrix.mul_apply, Matrix.mul_assoc, Finset.mul_sum]]
  have h1 := hasDerivAt_shiftedPencil_slice D lam γ₀ d p q
  have h2 : HasDerivAt
      (fun z : ℂ ↦ ∑ a : Fin k × ι₁, ∑ b : Fin k × ι₁,
        C_hat p a * (shiftedPencilInv A lam (γ₀ + z • d) a b * B_hat b q))
      (∑ a : Fin k × ι₁, ∑ b : Fin k × ι₁,
        C_hat p a *
          ((-(shiftedPencilInv A lam γ₀ * (upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) *
            shiftedPencilInv A lam γ₀) a b) * B_hat b q)) 0 :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      ((hasDerivAt_shiftedPencilInv_slice A lam γ₀ d hA a b).mul_const _).const_mul _
  convert h1.sub h2 using 1
  simp only [C_hat, B_hat, Matrix.add_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg]
  congr 1
  simp only [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)]
  rw [← Finset.sum_product' (s := Finset.univ ×ˢ Finset.univ) (t := Finset.univ ×ˢ Finset.univ),
    ← Finset.sum_product' (s := Finset.univ ×ˢ Finset.univ) (t := Finset.univ ×ˢ Finset.univ)]
  refine Finset.sum_bij
    (fun (u : ((Fin k × ι₁) × (Fin k × ι₁)) × ((Fin k × ι₁) × (Fin k × ι₁))) _ ↦
      ((⟨⟨u.2.2, u.1.1⟩, ⟨u.1.2, u.2.1⟩⟩ :
        ((Fin k × ι₁) × (Fin k × ι₁)) × ((Fin k × ι₁) × (Fin k × ι₁)))))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by cases h; rfl)
    (fun ⟨⟨x₀, x₃⟩, ⟨x₂, x₁⟩⟩ _ ↦ ⟨⟨⟨x₃, x₂⟩, ⟨x₁, x₀⟩⟩, Finset.mem_univ _, rfl⟩)
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by dsimp)

private lemma star_dotProduct_upperOffDiag_kron_one {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ j₀ : Fin k) (hij : i₀ < j₀) (a b : Fin k × ι → ℂ) :
    let d : Fin k → Fin k → ℂ := fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
    star a ⬝ᵥ ((upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ b) =
      ((blockCols a)ᴴ * blockCols b) i₀ j₀ := by
  intro d
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply,
    upperOffDiagMatrix_apply, Matrix.one_apply, d, Matrix.mul_apply, Matrix.conjTranspose_apply,
    blockCols_apply]
  rw [Finset.sum_eq_single i₀]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single j₀]
    · simp [hij]
    · intro j _ hj; simp [hj]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  · intro i _ hi
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hi]
  · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀

private lemma sum_L_rev_fwd {k : ℕ} {ι : Type*} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (z : Fin k × ι → ℂ) (j : Fin k) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ j < a), γ j a • (fun r ↦ z (a, r))) =
      lam j • (fun r ↦ z (j, r)) -
        (∑ a : Fin k,
          (Matrix.diagonal lam - (upperOffDiagMatrix k γ)ᵀ) a j • (fun r ↦ z (a, r))) := by
  ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.transpose_apply, upperOffDiagMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_filter]
  have herase :
      (∑ a ∈ Finset.univ.erase j,
        ((if a = j then lam a else 0) - if j < a then γ j a else 0) * z (a, r)) =
        -(∑ a ∈ Finset.univ.erase j, if j < a then γ j a * z (a, r) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haj := Finset.ne_of_mem_erase ha; by_cases hlt : j < a <;> simp [haj, hlt]
  rw [herase, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp

private lemma sum_L_rev_adj {k : ℕ} {ι : Type*} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (z : Fin k × ι → ℂ) (i : Fin k) :
    (∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a < i), star (γ a i) • (fun r ↦ z (a, r))) =
      star (lam i) • (fun r ↦ z (i, r)) -
        (∑ a : Fin k,
          star ((Matrix.diagonal lam - (upperOffDiagMatrix k γ)ᵀ) i a) • (fun r ↦ z (a, r))) := by
  ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.transpose_apply, upperOffDiagMatrix_apply,
    star_sub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_filter]
  have herase :
      (∑ a ∈ Finset.univ.erase i,
        (star (if i = a then lam i else 0) - star (if a < i then γ a i else 0)) * z (a, r)) =
        -(∑ a ∈ Finset.univ.erase i, if a < i then star (γ a i) * z (a, r) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hia := (Finset.ne_of_mem_erase ha).symm; by_cases hlt : a < i <;> simp [hia, hlt]
  rw [herase, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp

/-- **Lemmas 2.6 and 3.4:** At any local extremum `γ_*` where
`s_{idx}(reducedPencil A B C D lam γ_*)` is simple, every unit singular pair `(u, v)` satisfies
`(blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v`. -/
theorem conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil {k : ℕ}
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ_star : Fin k → Fin k → ℂ) (idx : ℕ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues idx) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D lam γ_star) idx)
    {u v : Fin k × ι₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star)
      ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues idx) u v) :
    (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v := by
  let α_star : ℝ := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues idx
  have hα_ne : (α_star : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsimple.pos.ne'
  let Q_A := shiftedPencil A lam γ_star; let Q_D := shiftedPencil D lam γ_star
  let Q_A_inv := shiftedPencilInv A lam γ_star
  let B_hat : Matrix (Fin k × ι₁) (Fin k × ι₂) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B
  let C_hat : Matrix (Fin k × ι₂) (Fin k × ι₁) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C
  let w : Fin k × ι₁ → ℂ := -(Q_A_inv *ᵥ (B_hat *ᵥ v))
  let y : Fin k × ι₁ → ℂ := -(Q_A_invᴴ *ᵥ (C_hatᴴ *ᵥ u))
  have hQAH_mul : Q_Aᴴ * Q_A_invᴴ = 1 := by
    simpa [conjTranspose_mul] using
      congrArg conjTranspose (shiftedPencilInv_mul_shiftedPencil A lam γ_star hA)
  have hS_star : reducedPencil A B C D lam γ_star = Q_D - C_hat * Q_A_inv * B_hat :=
    reducedPencil_eq_sub_of_isUnit A B C D lam γ_star hA
  have heq1 : Q_A *ᵥ w + B_hat *ᵥ v = 0 := by
    dsimp only [w]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      shiftedPencil_mul_shiftedPencilInv A lam γ_star hA, Matrix.one_mulVec, neg_add_cancel]
  have heq2 : C_hat *ᵥ w + Q_D *ᵥ v = (α_star : ℂ) • u := by
    have h1 : reducedPencil A B C D lam γ_star *ᵥ v = (α_star : ℂ) • u := huv.mulVec_right
    rw [hS_star, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    dsimp only [w]; rw [Matrix.mulVec_neg, neg_add_eq_sub]; exact h1
  have heq3 : Q_Aᴴ *ᵥ y + C_hatᴴ *ᵥ u = 0 := by
    dsimp only [y]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hQAH_mul, Matrix.one_mulVec,
      neg_add_cancel]
  have heq4 : B_hatᴴ *ᵥ y + Q_Dᴴ *ᵥ u = (α_star : ℂ) • v := by
    have h1 : (reducedPencil A B C D lam γ_star)ᴴ *ᵥ u = (α_star : ℂ) • v :=
      huv.conjTranspose_mulVec_left
    rw [hS_star, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    dsimp only [y]; rw [Matrix.mulVec_neg, neg_add_eq_sub]; exact h1
  let U := blockCols u; let V := blockCols v; let W := blockCols w; let Y := blockCols y
  let M : Matrix (Fin k) (Fin k) ℂ := Uᴴ * V + Yᴴ * W
  have hM_upper : ∀ i₀ j₀ : Fin k, i₀ < j₀ → M i₀ j₀ = 0 := by
    intro i₀ j₀ hij
    let d : Fin k → Fin k → ℂ := fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
    have hstat := hsimple.star_dotProduct_mulVec_eq_zero_of_isLocalExtr_slice
      (hasDerivAt_reducedPencil_slice A B C D lam γ_star d hA) hextr huv
    have hterm2 :
        star u ⬝ᵥ ((C_hat * Q_A_inv * (upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) *
          Q_A_inv * B_hat) *ᵥ v) = (Yᴴ * W) i₀ j₀ := by
      let D_hat : Matrix (Fin k × ι₁) (Fin k × ι₁) ℂ :=
        upperOffDiagMatrix k d ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)
      have hvec :
          (C_hat * Q_A_inv * D_hat * Q_A_inv * B_hat) *ᵥ v =
            (C_hat * Q_A_inv) *ᵥ (D_hat *ᵥ (-w)) := by
        have hw : B_hat *ᵥ v = -(Q_A *ᵥ w) := eq_neg_of_add_eq_zero_right heq1
        have hQw : Q_A_inv *ᵥ (B_hat *ᵥ v) = -w := by
          rw [hw, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
            shiftedPencilInv_mul_shiftedPencil A lam γ_star hA, Matrix.one_mulVec]
        calc
          (C_hat * Q_A_inv * D_hat * Q_A_inv * B_hat) *ᵥ v
              = ((C_hat * Q_A_inv * D_hat) * (Q_A_inv * B_hat)) *ᵥ v := by
                simp only [Matrix.mul_assoc]
          _ = (C_hat * Q_A_inv * D_hat) *ᵥ ((Q_A_inv * B_hat) *ᵥ v) := by
                rw [← Matrix.mulVec_mulVec v (C_hat * Q_A_inv * D_hat) (Q_A_inv * B_hat)]
          _ = (C_hat * Q_A_inv * D_hat) *ᵥ (Q_A_inv *ᵥ (B_hat *ᵥ v)) := by
                rw [← Matrix.mulVec_mulVec v Q_A_inv B_hat]
          _ = (C_hat * Q_A_inv) *ᵥ (D_hat *ᵥ (-w)) := by
                rw [hQw, ← Matrix.mulVec_mulVec (-w) (C_hat * Q_A_inv) D_hat]
      have hstar : star u ᵥ* (C_hat * Q_A_inv) = star ((C_hat * Q_A_inv)ᴴ *ᵥ u) := by
        rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
      rw [hvec, Matrix.dotProduct_mulVec (star u) (C_hat * Q_A_inv), hstar, conjTranspose_mul,
        ← Matrix.mulVec_mulVec]
      have hy : Q_A_invᴴ *ᵥ (C_hatᴴ *ᵥ u) = -y := by dsimp only [y]; rw [neg_neg]
      rw [hy, star_neg, neg_dotProduct, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
      exact star_dotProduct_upperOffDiag_kron_one i₀ j₀ hij y w
    rw [Matrix.add_mulVec, dotProduct_add,
      star_dotProduct_upperOffDiag_kron_one i₀ j₀ hij u v, hterm2] at hstat
    exact hstat
  let L_rev : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal lam - (upperOffDiagMatrix k γ_star)ᵀ
  have hL_rev_lower : ∀ i j : Fin k, i < j → L_rev i j = 0 := fun i j hij ↦ by
    simp [L_rev, hij.ne, not_lt.mpr hij.le]
  have hblk1 (j : Fin k) :
      A *ᵥ (fun r ↦ W r j) + B *ᵥ (fun r ↦ V r j) = ∑ a : Fin k, L_rev a j • (fun r ↦ W r a) := by
    have h0 : (fun r ↦ (Q_A *ᵥ w) (j, r)) + (fun r ↦ (B_hat *ᵥ v) (j, r)) = 0 :=
      funext fun r ↦ congrFun heq1 (j, r)
    rw [shiftedPencil_mulVec_block, kronecker_one_mulVec_block, sum_L_rev_fwd lam γ_star,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext r
    have h0r := congrFun h0 r
    simp only [L_rev, W, V, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      blockCols_apply] at h0r ⊢
    linear_combination h0r
  have hblk2 (j : Fin k) :
      C *ᵥ (fun r ↦ W r j) + D *ᵥ (fun r ↦ V r j) - (α_star : ℂ) • (fun r ↦ U r j) =
        ∑ a : Fin k, L_rev a j • (fun r ↦ V r a) := by
    have h0 : (fun r ↦ (C_hat *ᵥ w) (j, r)) + (fun r ↦ (Q_D *ᵥ v) (j, r)) =
        (α_star : ℂ) • (fun r ↦ U r j) := funext fun r ↦ congrFun heq2 (j, r)
    rw [kronecker_one_mulVec_block, shiftedPencil_mulVec_block, sum_L_rev_fwd lam γ_star,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext r
    have h0r := congrFun h0 r
    simp only [L_rev, W, V, U, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      blockCols_apply] at h0r ⊢
    linear_combination h0r
  have hblk3 (i : Fin k) :
      Aᴴ *ᵥ (fun r ↦ Y r i) + Cᴴ *ᵥ (fun r ↦ U r i) =
        ∑ a : Fin k, star (L_rev i a) • (fun r ↦ Y r a) := by
    have h0 : (fun r ↦ (Q_Aᴴ *ᵥ y) (i, r)) + (fun r ↦ (C_hatᴴ *ᵥ u) (i, r)) = 0 :=
      funext fun r ↦ congrFun heq3 (i, r)
    rw [shiftedPencil_conjTranspose_mulVec_block, conjTranspose_kronecker, conjTranspose_one,
      kronecker_one_mulVec_block, sum_L_rev_adj lam γ_star,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext r
    have h0r := congrFun h0 r
    simp only [L_rev, Y, U, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      blockCols_apply] at h0r ⊢
    linear_combination h0r
  have hblk4 (i : Fin k) :
      Bᴴ *ᵥ (fun r ↦ Y r i) + Dᴴ *ᵥ (fun r ↦ U r i) - (α_star : ℂ) • (fun r ↦ V r i) =
        ∑ a : Fin k, star (L_rev i a) • (fun r ↦ U r a) := by
    have h0 : (fun r ↦ (B_hatᴴ *ᵥ y) (i, r)) + (fun r ↦ (Q_Dᴴ *ᵥ u) (i, r)) =
        (α_star : ℂ) • (fun r ↦ V r i) := funext fun r ↦ congrFun heq4 (i, r)
    rw [conjTranspose_kronecker, conjTranspose_one, kronecker_one_mulVec_block,
      shiftedPencil_conjTranspose_mulVec_block, sum_L_rev_adj lam γ_star,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    ext r
    have h0r := congrFun h0 r
    simp only [L_rev, Y, U, V, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      blockCols_apply] at h0r ⊢
    linear_combination h0r
  have hcomm (i j : Fin k) :
      (α_star : ℂ) * (Uᴴ * U - Vᴴ * V) i j = (L_rev * M - M * L_rev) i j := by
    let wi : ι₁ → ℂ := fun r ↦ W r i; let wj : ι₁ → ℂ := fun r ↦ W r j
    let yi : ι₁ → ℂ := fun r ↦ Y r i; let yj : ι₁ → ℂ := fun r ↦ Y r j
    let ui : ι₂ → ℂ := fun r ↦ U r i; let uj : ι₂ → ℂ := fun r ↦ U r j
    let vi : ι₂ → ℂ := fun r ↦ V r i; let vj : ι₂ → ℂ := fun r ↦ V r j
    have hadj_A : star yi ⬝ᵥ (A *ᵥ wj) = star (Aᴴ *ᵥ yi) ⬝ᵥ wj := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    have hadj_B : star yi ⬝ᵥ (B *ᵥ vj) = star (Bᴴ *ᵥ yi) ⬝ᵥ vj := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    have hadj_C : star ui ⬝ᵥ (C *ᵥ wj) = star (Cᴴ *ᵥ ui) ⬝ᵥ wj := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    have hadj_D : star ui ⬝ᵥ (D *ᵥ vj) = star (Dᴴ *ᵥ ui) ⬝ᵥ vj := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    have hL1 := congrArg (star yi ⬝ᵥ ·) (hblk1 j)
    have hL2 := congrArg (star ui ⬝ᵥ ·) (hblk2 j)
    have hR1 := congrArg (· ⬝ᵥ wj) (congrArg star (hblk3 i))
    have hR2 := congrArg (· ⬝ᵥ vj) (congrArg star (hblk4 i))
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul,
      star_add, star_sub, star_smul, star_sum, add_dotProduct, sub_dotProduct, smul_dotProduct,
      sum_dotProduct, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
      at hL1 hL2 hR1 hR2
    change (star yi ⬝ᵥ (A *ᵥ wj)) + (star yi ⬝ᵥ (B *ᵥ vj)) =
      ∑ x, L_rev x j * (star yi ⬝ᵥ fun r ↦ W r x) at hL1
    change (star ui ⬝ᵥ (C *ᵥ wj)) + (star ui ⬝ᵥ (D *ᵥ vj)) - (α_star : ℂ) * (star ui ⬝ᵥ uj) =
      ∑ x, L_rev x j * (star ui ⬝ᵥ fun r ↦ V r x) at hL2
    change (star (Aᴴ *ᵥ yi) ⬝ᵥ wj) + (star (Cᴴ *ᵥ ui) ⬝ᵥ wj) =
      ∑ x, L_rev i x * ((star fun r ↦ Y r x) ⬝ᵥ wj) at hR1
    change (star (Bᴴ *ᵥ yi) ⬝ᵥ vj) + (star (Dᴴ *ᵥ ui) ⬝ᵥ vj) - (α_star : ℂ) * (star vi ⬝ᵥ vj) =
      ∑ x, L_rev i x * ((star fun r ↦ U r x) ⬝ᵥ vj) at hR2
    have hM_entry (a b : Fin k) :
        M a b = star (fun r ↦ U r a) ⬝ᵥ (fun r ↦ V r b) +
          star (fun r ↦ Y r a) ⬝ᵥ (fun r ↦ W r b) := by
      simp [M, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, add_comm]
    have hLHS :
        (α_star : ℂ) * (Uᴴ * U - Vᴴ * V) i j =
          (α_star : ℂ) * (star ui ⬝ᵥ uj) - (α_star : ℂ) * (star vi ⬝ᵥ vj) := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, ui, uj, vi,
        vj, mul_sub]
    have hRHS :
        (L_rev * M - M * L_rev) i j =
          (∑ a : Fin k, L_rev i a * ((star fun r ↦ Y r a) ⬝ᵥ wj + (star fun r ↦ U r a) ⬝ᵥ vj)) -
            (∑ a : Fin k,
              L_rev a j * ((star yi ⬝ᵥ fun r ↦ W r a) + (star ui ⬝ᵥ fun r ↦ V r a))) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, hM_entry]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by ring
    simp only [mul_add, Finset.sum_add_distrib] at hRHS
    rw [hLHS, hRHS]
    linear_combination (hR1 + hR2 - hL1 - hL2) + hadj_A + hadj_B + hadj_C + hadj_D
  have htri_comm (i j : Fin k) (hij : i ≤ j) : (L_rev * M - M * L_rev) i j = 0 := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero]
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have h1 : (∑ a : Fin k, L_rev i a * M a j) = 0 := Finset.sum_eq_zero fun a _ ↦ by
        by_cases hia : i < a
        · simp [hL_rev_lower i a hia]
        · simp [hM_upper a j (lt_of_le_of_lt (not_lt.mp hia) hlt)]
      have h2 : (∑ a : Fin k, M i a * L_rev a j) = 0 := Finset.sum_eq_zero fun a _ ↦ by
        by_cases hia : i < a
        · simp [hM_upper i a hia]
        · simp [hL_rev_lower a j (lt_of_le_of_lt (not_lt.mp hia) hlt)]
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases lt_trichotomy a i with hlt | rfl | hgt
      · simp [hM_upper a i hlt, hL_rev_lower a i hlt]
      · ring
      · simp [hL_rev_lower i a hgt, hM_upper i a hgt]
  have hH_le (i j : Fin k) (hij : i ≤ j) : (Uᴴ * U - Vᴴ * V) i j = 0 := by
    have h0 := hcomm i j; rw [htri_comm i j hij] at h0
    exact (mul_eq_zero.mp h0).resolve_left hα_ne
  ext i j; by_cases hij : i ≤ j
  · exact sub_eq_zero.mp (hH_le i j hij)
  · have hherm : (Uᴴ * U - Vᴴ * V)ᴴ = Uᴴ * U - Vᴴ * V := by
      simp [conjTranspose_sub, conjTranspose_mul]
    have hent : (Uᴴ * U - Vᴴ * V) i j = 0 := by
      rw [← hherm, Matrix.conjTranspose_apply, hH_le j i (not_le.mp hij).le, star_zero]
    exact sub_eq_zero.mp hent

end GramEquality

/-! ### Part 2: Optimal southeast perturbation and eigenvalue inclusion -/

section OptimalSoutheastPerturbation

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]

/-- Reversed-column invariant basis matrix
`W = [[w_{k-1}, …, w_0], [v_{k-1}, …, v_0]] : Matrix (ι₁ ⊕ ι₂) (Fin k) ℂ`. -/
@[expose] def seInvariantBasisMatrix {k : ℕ} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) (v : Fin k × ι₂ → ℂ) :
    Matrix (ι₁ ⊕ ι₂) (Fin k) ℂ :=
  let w : Fin k × ι₁ → ℂ :=
    -(shiftedPencilInv A lam γ *ᵥ (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) *ᵥ v))
  Matrix.fromRows
    (Matrix.of fun r j ↦ w (Fin.rev j, r))
    (Matrix.of fun r j ↦ v (Fin.rev j, r))

/-- Definitional formula for `seInvariantBasisMatrix`. -/
theorem seInvariantBasisMatrix_def {k : ℕ} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) (v : Fin k × ι₂ → ℂ) :
    seInvariantBasisMatrix A B lam γ v =
      let w : Fin k × ι₁ → ℂ :=
        -(shiftedPencilInv A lam γ *ᵥ (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) *ᵥ v))
      Matrix.fromRows
        (Matrix.of fun r j ↦ w (Fin.rev j, r))
        (Matrix.of fun r j ↦ v (Fin.rev j, r)) := rfl

/-- Upper-triangular `k × k` target matrix `E` with diagonal `lam (Fin.rev j)` and
superdiagonal `-γ (Fin.rev j) (Fin.rev i)` (`i < j`). -/
@[expose] def seUpperTriangularTarget {k : ℕ} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i = j then lam (Fin.rev j)
    else if i < j then -γ (Fin.rev j) (Fin.rev i)
    else 0

/-- Definitional formula for `seUpperTriangularTarget`. -/
theorem seUpperTriangularTarget_def {k : ℕ} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) :
    seUpperTriangularTarget lam γ =
      Matrix.of fun i j ↦
        if i = j then lam (Fin.rev j)
        else if i < j then -γ (Fin.rev j) (Fin.rev i)
        else 0 := rfl

/-- Entrywise evaluation of `seUpperTriangularTarget`. -/
@[simp, grind =]
theorem seUpperTriangularTarget_apply {k : ℕ} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ)
    (i j : Fin k) :
    seUpperTriangularTarget lam γ i j =
      if i = j then lam (Fin.rev j)
      else if i < j then -γ (Fin.rev j) (Fin.rev i)
      else 0 := rfl

private lemma sum_rev_seUpperTriangularTarget {k : ℕ} {ι : Type _} (lam : Fin k → ℂ)
    (γ : Fin k → Fin k → ℂ) (z : Fin k × ι → ℂ) (j : Fin k) (r : ι) :
    (∑ i : Fin k, z (Fin.rev i, r) * seUpperTriangularTarget lam γ i j) =
      lam (Fin.rev j) * z (Fin.rev j, r) -
        ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ Fin.rev j < q), γ (Fin.rev j) q * z (q, r) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_filter]
  have herase :
      (∑ i ∈ Finset.univ.erase j, z (Fin.rev i, r) * seUpperTriangularTarget lam γ i j) =
        -(∑ q ∈ Finset.univ.erase (Fin.rev j),
          if Fin.rev j < q then γ (Fin.rev j) q * z (q, r) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ ↦ Fin.rev i)
      (fun i hi ↦ Finset.mem_erase.mpr
        ⟨Fin.rev_inj.ne.mpr (Finset.ne_of_mem_erase hi), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
      (fun q hq ↦ ⟨Fin.rev q,
        Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.ne_of_mem_erase hq) (by rw [← Fin.rev_rev q, h]), Finset.mem_univ _⟩,
        Fin.rev_rev q⟩)
      (fun i hi ↦ ?_)
    have hij := Finset.ne_of_mem_erase hi
    by_cases hlt : i < j
    · simp [hij, hlt, Fin.rev_lt_rev.mpr hlt, mul_comm]
    · simp [hij, hlt, show ¬ Fin.rev j < Fin.rev i from fun h ↦ hlt (Fin.rev_lt_rev.mp h)]
  rw [herase, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.rev j))]
  simp only [seUpperTriangularTarget_apply, ↓reduceIte, lt_irrefl]; ring

/-- **Invariant subspace equation:**
`seBlockPerturb A B C X_* * seInvariantBasisMatrix A B lam γ v =
  seInvariantBasisMatrix A B lam γ v * seUpperTriangularTarget lam γ`. -/
theorem seBlockPerturb_mul_seInvariantBasisMatrix {k : ℕ} [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) (α : ℝ)
    (u v : Fin k × ι₂ → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hSv : reducedPencil A B C D lam γ *ᵥ v = (α : ℂ) • u)
    (hV : Function.Injective (blockCols v).mulVec) :
    let X_star := D + optimalBlockDelta α (blockCols u) (blockCols v)
    seBlockPerturb A B C X_star * seInvariantBasisMatrix A B lam γ v =
      seInvariantBasisMatrix A B lam γ v * seUpperTriangularTarget lam γ := by
  intro X_star
  let Q_A := shiftedPencil A lam γ; let Q_D := shiftedPencil D lam γ
  let Q_A_inv := shiftedPencilInv A lam γ
  let B_hat : Matrix (Fin k × ι₁) (Fin k × ι₂) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B
  let C_hat : Matrix (Fin k × ι₂) (Fin k × ι₁) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C
  let w : Fin k × ι₁ → ℂ := -(Q_A_inv *ᵥ (B_hat *ᵥ v))
  have heq1 : Q_A *ᵥ w + B_hat *ᵥ v = 0 := by
    dsimp only [w]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      shiftedPencil_mul_shiftedPencilInv A lam γ hA, Matrix.one_mulVec, neg_add_cancel]
  have heq2 : C_hat *ᵥ w + Q_D *ᵥ v = (α : ℂ) • u := by
    have h1 := hSv
    rw [reducedPencil_eq_sub_of_isUnit A B C D lam γ hA, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    dsimp only [w]; rw [Matrix.mulVec_neg, neg_add_eq_sub]; exact h1
  rw [seBlockPerturb_def, seInvariantBasisMatrix_def]
  rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
  congr 1
  · ext r j; set p := Fin.rev j
    have h0 :
        (fun r' ↦ (shiftedPencil A lam γ *ᵥ w) (p, r')) +
          (fun r' ↦ (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ B) *ᵥ v) (p, r')) = 0 :=
      funext fun r' ↦ congrFun heq1 (p, r')
    rw [shiftedPencil_mulVec_block, kronecker_one_mulVec_block,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [sum_rev_seUpperTriangularTarget lam γ w j r]
    change (∑ k_1, A r k_1 * w (p, k_1)) + ∑ k_1, B r k_1 * v (p, k_1) =
      lam p * w (p, r) - ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ p < q), γ p q * w (q, r)
    have h0r := congrFun h0 r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Finset.sum_apply, Pi.zero_apply] at h0r
    linear_combination h0r
  · ext r j; set p := Fin.rev j
    have h0 :
        (fun r' ↦ (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ C) *ᵥ w) (p, r')) +
          (fun r' ↦ (shiftedPencil D lam γ *ᵥ v) (p, r')) =
            (α : ℂ) • (fun r' ↦ u (p, r')) :=
      funext fun r' ↦ congrFun heq2 (p, r')
    rw [kronecker_one_mulVec_block, shiftedPencil_mulVec_block,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    have hΔ_col :
        (∑ x : ι₂, optimalBlockDelta α (blockCols u) (blockCols v) r x * v (p, x)) =
          -((α : ℂ) * u (p, r)) := by
      have hc := congrFun (optimalBlockDelta_mulVec_col α (blockCols u) hV p) r
      simpa [Matrix.mulVec, dotProduct, blockCols_apply, p, smul_eq_mul] using hc
    simp only [X_star, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib]
    change (∑ k_1, C r k_1 * w (p, k_1)) +
        ((∑ x, D r x * v (p, x)) +
          ∑ x, optimalBlockDelta α (blockCols u) (blockCols v) r x * v (p, x)) =
      ∑ i, v (Fin.rev i, r) * seUpperTriangularTarget lam γ i j
    rw [hΔ_col, sum_rev_seUpperTriangularTarget lam γ v j r]
    change (∑ k_1, C r k_1 * w (p, k_1)) + ((∑ x, D r x * v (p, x)) + -((α : ℂ) * u (p, r))) =
      lam p * v (p, r) - ∑ q ∈ Finset.univ.filter (fun q : Fin k ↦ p < q), γ p q * v (q, r)
    have h0r := congrFun h0 r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Finset.sum_apply] at h0r
    linear_combination h0r

/-- Full column rank (`Function.Injective W.mulVec`) of `seInvariantBasisMatrix` whenever
`blockCols v` has full column rank. -/
theorem injective_mulVec_seInvariantBasisMatrix {k : ℕ} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) {v : Fin k × ι₂ → ℂ}
    (hV : Function.Injective (blockCols v).mulVec) :
    Function.Injective (seInvariantBasisMatrix A B lam γ v).mulVec := by
  intro c₁ c₂ hceq
  have hc : (seInvariantBasisMatrix A B lam γ v) *ᵥ (c₁ - c₂) = 0 := by
    rw [Matrix.mulVec_sub, hceq, sub_self]
  have hbot : (blockCols v) *ᵥ (fun p : Fin k ↦ (c₁ - c₂) (Fin.rev p)) = 0 := by
    ext r; have h0 := congrFun hc (Sum.inr r)
    simp only [seInvariantBasisMatrix_def, mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
    have hsum : (∑ p : Fin k, blockCols v r p * (c₁ - c₂) (Fin.rev p)) =
        ∑ j : Fin k, v (Fin.rev j, r) * (c₁ - c₂) j :=
      Finset.sum_bij (fun p _ ↦ Fin.rev p) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
        (fun j _ ↦ ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩)
        (fun p _ ↦ by simp [blockCols_apply])
    rw [hsum]; exact h0
  have hcrev := hV (hbot.trans (Matrix.mulVec_zero _).symm)
  ext j; simpa [sub_eq_zero] using congrFun hcrev (Fin.rev j)

/-- Characteristic polynomial of `seUpperTriangularTarget lam γ` equals
`∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))`. -/
theorem charpoly_seUpperTriangularTarget {k : ℕ} (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) :
    (seUpperTriangularTarget lam γ).charpoly =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i)) := by
  rw [Matrix.charpoly,
    Matrix.det_of_isUpperTriangular (M := (seUpperTriangularTarget lam γ).charmatrix)
      fun i j (hij : j < i) ↦ by
        simp [hij.ne', not_lt.mpr hij.le]]
  have hdiag :
      (∏ j : Fin k, (seUpperTriangularTarget lam γ).charmatrix j j) =
        ∏ j : Fin k, (Polynomial.X - Polynomial.C (lam (Fin.rev j))) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [Matrix.charmatrix_apply_eq]
  rw [hdiag]
  exact Finset.prod_bij (fun j _ ↦ Fin.rev j) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun i _ ↦ ⟨Fin.rev i, Finset.mem_univ _, Fin.rev_rev i⟩) (fun _ _ ↦ rfl)

/-- Divisibility
`(∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ (seBlockPerturb A B C X_*).charpoly`
for the optimal southeast perturbation
`X_* = D + optimalBlockDelta α (blockCols u) (blockCols v)`. -/
theorem prod_X_sub_C_dvd_charpoly_seBlockPerturb_optimal {k : ℕ} [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) (α : ℝ)
    (u v : Fin k × ι₂ → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hSv : reducedPencil A B C D lam γ *ᵥ v = (α : ℂ) • u)
    (hV : Function.Injective (blockCols v).mulVec) :
    (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (seBlockPerturb A B C (D + optimalBlockDelta α (blockCols u) (blockCols v))).charpoly := by
  let K_X := seBlockPerturb A B C (D + optimalBlockDelta α (blockCols u) (blockCols v))
  let W := seInvariantBasisMatrix A B lam γ v
  let E := seUpperTriangularTarget lam γ
  have hKW : K_X * W = W * E :=
    seBlockPerturb_mul_seInvariantBasisMatrix A B C D lam γ α u v hA hSv hV
  let V_W : Submodule ℂ (ι₁ ⊕ ι₂ → ℂ) := LinearMap.range W.mulVecLin
  have hV_W_inv : V_W ≤ V_W.comap K_X.mulVecLin := by
    rintro _ ⟨c, rfl⟩; change K_X *ᵥ (W *ᵥ c) ∈ V_W
    rw [Matrix.mulVec_mulVec, hKW, ← Matrix.mulVec_mulVec]; exact ⟨E *ᵥ c, rfl⟩
  let eW : (Fin k → ℂ) ≃ₗ[ℂ] V_W :=
    LinearEquiv.ofInjective W.mulVecLin (injective_mulVec_seInvariantBasisMatrix A B lam γ hV)
  have hconj : K_X.mulVecLin.restrict hV_W_inv = eW.conj E.mulVecLin := by
    ext ⟨_, ⟨c, rfl⟩⟩ p
    have hsymm : eW.symm ⟨W *ᵥ c, ⟨c, rfl⟩⟩ = c := eW.symm_apply_apply c
    change (K_X *ᵥ (W *ᵥ c)) p = (W *ᵥ (E *ᵥ (eW.symm ⟨W *ᵥ c, ⟨c, rfl⟩⟩))) p
    rw [hsymm, Matrix.mulVec_mulVec, hKW, ← Matrix.mulVec_mulVec]
  change (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣ K_X.charpoly
  rw [← charpoly_seUpperTriangularTarget lam γ, ← Matrix.charpoly_mulVecLin E,
    ← LinearEquiv.charpoly_conj eW E.mulVecLin, ← hconj, ← Matrix.charpoly_mulVecLin K_X]
  have hdiv :=
    LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ V_W K_X.mulVecLin hV_W_inv
  exact ⟨(V_W.mapQ V_W K_X.mulVecLin hV_W_inv).charpoly, hdiv⟩

/-- Eigenvalue inclusion `∀ i : Fin k, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_*)` for the
optimal southeast perturbation. -/
theorem mem_spectrum_seBlockPerturb_optimal {k : ℕ} [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) (α : ℝ)
    (u v : Fin k × ι₂ → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hSv : reducedPencil A B C D lam γ *ᵥ v = (α : ℂ) • u)
    (hV : Function.Injective (blockCols v).mulVec) (i : Fin k) :
    lam i ∈ spectrum ℂ
      (seBlockPerturb A B C (D + optimalBlockDelta α (blockCols u) (blockCols v))) := by
  let K_X := seBlockPerturb A B C (D + optimalBlockDelta α (blockCols u) (blockCols v))
  have hroot : K_X.charpoly.IsRoot (lam i) :=
    Polynomial.dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans
      (prod_X_sub_C_dvd_charpoly_seBlockPerturb_optimal A B C D lam γ α u v hA hSv hV))
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  change ¬ IsUnit (algebraMap ℂ (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) (lam i) - K_X)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmap :
      algebraMap ℂ (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℂ) (lam i) - K_X =
        Matrix.scalar (ι₁ ⊕ ι₂) (lam i) - K_X := by
    ext a b; simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hmap]; exact hroot

open scoped Matrix.Norms.L2Operator in
/-- **Main optimal southeast perturbation theorem (Section 3.2):**
For `1 ≤ k`, `0 ≤ α`, invertible diagonal blocks `A - lam i • 1`, unit singular pair `(u, v)` of
`reducedPencil A B C D lam γ` at singular value `α` with `U = blockCols u`, `V = blockCols v`,
`Uᴴ * U = Vᴴ * V`, and `Function.Injective V.mulVec`, the perturbed southeast block
`X_* = D + optimalBlockDelta α U V` satisfies `‖X_* - D‖ = α`,
`∀ i, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_*)`, and
`(∏ i, (X - C (lam i))) ∣ (seBlockPerturb A B C X_*).charpoly`. -/
theorem optimalSoutheastPerturb {k : ℕ} [DecidableEq ι₂] (hk : 1 ≤ k)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin k → ℂ) (γ : Fin k → Fin k → ℂ) {α : ℝ} (hα : 0 ≤ α)
    {u v : Fin k × ι₂ → ℂ}
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ) α u v)
    (hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let X_star := D + optimalBlockDelta α (blockCols u) (blockCols v)
    ‖X_star - D‖ = α ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_star)) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
        (seBlockPerturb A B C X_star).charpoly := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [add_sub_cancel_left] using l2_opNorm_optimalBlockDelta hα hUV hV
  · exact mem_spectrum_seBlockPerturb_optimal A B C D lam γ α u v hA huv.mulVec_right hV
  · exact prod_X_sub_C_dvd_charpoly_seBlockPerturb_optimal A B C D lam γ α u v hA
      huv.mulVec_right hV

open scoped Matrix.Norms.L2Operator in
/-- **Three-eigenvalue specialization (`k = 3`, Section 2.2) of `optimalSoutheastPerturb`.** -/
theorem optimalSoutheastPerturb_three [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ) (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ)
    (lam : Fin 3 → ℂ) (γ : Fin 3 → Fin 3 → ℂ) {α : ℝ} (hα : 0 ≤ α)
    {u v : Fin 3 × ι₂ → ℂ}
    (hA : ∀ i : Fin 3, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ) α u v)
    (hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let X_star := D + optimalBlockDelta α (blockCols u) (blockCols v)
    ‖X_star - D‖ = α ∧
      (∀ i : Fin 3, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_star)) ∧
      (∏ i : Fin 3, (Polynomial.X - Polynomial.C (lam i))) ∣
        (seBlockPerturb A B C X_star).charpoly :=
  optimalSoutheastPerturb (by decide : 1 ≤ 3) A B C D lam γ hα hA huv hUV hV

open scoped Matrix.Norms.L2Operator in
/-- **End-to-end global optimality at a simple local extremum:**
if `1 ≤ k`, `1 ≤ Fintype.card ι₂`, `γ_*` is a local extremum of `s_{k(m - 1)}(S_k(D, ·))` at which
`α_star = s_{k(m - 1)}(S_k(D, γ_*))` is simple, and `(u, v)` is a unit singular pair with
`blockCols v` injective, then `X_* = D + optimalBlockDelta α_star (blockCols u) (blockCols v)`
achieves `‖X_* - D‖ = α_star`, places `lam` into the spectrum/characteristic polynomial of
`seBlockPerturb A B C X_*`, and minimizes `‖X - D‖` among all `X` whose perturbed block matrix
has `∏ i, (X - C (lam i))` dividing `(seBlockPerturb A B C X).charpoly`. -/
theorem optimalSoutheastPerturb_of_isLocalExtr_simple {k : ℕ} [DecidableEq ι₂] (hk : 1 ≤ k)
    (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ)
    (γ_star : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hextr : IsLocalExtr
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues
          (k * (Fintype.card ι₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D lam γ_star)
      (k * (Fintype.card ι₂ - 1)))
    {u v : Fin k × ι₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star)
      ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
        (k * (Fintype.card ι₂ - 1))) u v)
    (hV : Function.Injective (blockCols v).mulVec) :
    let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
      (k * (Fintype.card ι₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    IsLeast { t : ℝ |
        ∃ X : Matrix ι₂ ι₂ ℂ,
          (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
            (seBlockPerturb A B C X).charpoly ∧
          ‖X - D‖ = t } α_star ∧
      ‖X_star - D‖ = α_star ∧
      (∀ i : Fin k, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_star)) ∧
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
        (seBlockPerturb A B C X_star).charpoly := by
  intro α_star X_star
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v :=
    conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil
      A B C D lam γ_star (k * (Fintype.card ι₂ - 1)) hA hextr hsimple huv
  obtain ⟨hnorm, hspec, hdvd⟩ :=
    optimalSoutheastPerturb hk A B C D lam γ_star hsimple.pos.le hA huv hUV hV
  refine ⟨⟨⟨X_star, hdvd, hnorm⟩, ?_⟩, hnorm, hspec, hdvd⟩
  rintro t ⟨X, hXdvd, rfl⟩
  exact singularValues_reducedPencil_le_l2_opNorm_sub hk hm A B C D X lam γ_star hA hXdvd

omit [Fintype ι₂] in
/-- Resolvent difference identity for diagonal Schur blocks:
`schurBlockDiag A B C D lam i - schurBlockDiag A B C D lam j =
  (lam j - lam i) • schurBlockCoupling A B C lam i j`. -/
theorem schurBlockDiag_sub {k : ℕ} [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))) (i j : Fin k) :
    schurBlockDiag A B C D lam i - schurBlockDiag A B C D lam j =
      (lam j - lam i) • schurBlockCoupling A B C lam i j := by
  let A_i := A - lam i • (1 : Matrix ι₁ ι₁ ℂ)
  let A_j := A - lam j • (1 : Matrix ι₁ ι₁ ℂ)
  have hAi_det : IsUnit A_i.det := (Matrix.isUnit_iff_isUnit_det _).mp (hA i)
  have hAj_det : IsUnit A_j.det := (Matrix.isUnit_iff_isUnit_det _).mp (hA j)
  have hdiff_A : A_j - A_i = (lam i - lam j) • (1 : Matrix ι₁ ι₁ ℂ) := by
    simp only [A_i, A_j, sub_smul]
    abel
  have hres : A_i⁻¹ - A_j⁻¹ = (lam i - lam j) • (A_i⁻¹ * A_j⁻¹) := by
    calc A_i⁻¹ - A_j⁻¹
        = A_i⁻¹ * (A_j * A_j⁻¹) - (A_i⁻¹ * A_i) * A_j⁻¹ := by
            rw [Matrix.mul_nonsing_inv A_j hAj_det, Matrix.nonsing_inv_mul A_i hAi_det,
              Matrix.mul_one, Matrix.one_mul]
      _ = A_i⁻¹ * (A_j - A_i) * A_j⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (lam i - lam j) • (A_i⁻¹ * A_j⁻¹) := by
            rw [hdiff_A, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [schurBlockDiag_def, schurBlockDiag_def, schurBlockCoupling_def, smul_add]
  have hD : (D - lam i • (1 : Matrix ι₂ ι₂ ℂ)) - (D - lam j • (1 : Matrix ι₂ ι₂ ℂ)) =
      (lam j - lam i) • (1 : Matrix ι₂ ι₂ ℂ) := by
    rw [sub_smul]; abel
  have hC : C * A_j⁻¹ * B - C * A_i⁻¹ * B =
      (lam j - lam i) • (C * A_i⁻¹ * A_j⁻¹ * B) := by
    calc C * A_j⁻¹ * B - C * A_i⁻¹ * B
        = -(C * (A_i⁻¹ - A_j⁻¹) * B) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
      _ = -((lam i - lam j) • (C * A_i⁻¹ * A_j⁻¹ * B)) := by
            rw [hres, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = (lam j - lam i) • (C * A_i⁻¹ * A_j⁻¹ * B) := by
            rw [← neg_smul, neg_sub]
  change (D - lam i • (1 : Matrix ι₂ ι₂ ℂ)) - C * A_i⁻¹ * B -
      ((D - lam j • (1 : Matrix ι₂ ι₂ ℂ)) - C * A_j⁻¹ * B) =
    (lam j - lam i) • (1 : Matrix ι₂ ι₂ ℂ) +
      (lam j - lam i) • (C * A_i⁻¹ * A_j⁻¹ * B)
  rw [← hD, ← hC]; abel

open scoped ComplexOrder in
private lemma mulVec_eq_zero_iff_of_conjTranspose_mul_eq {k : ℕ}
    {U V : Matrix ι₂ (Fin k) ℂ} (hUV : Uᴴ * U = Vᴴ * V) (c : Fin k → ℂ) :
    U *ᵥ c = 0 ↔ V *ᵥ c = 0 := by
  have hdot : star (U *ᵥ c) ⬝ᵥ (U *ᵥ c) = star (V *ᵥ c) ⬝ᵥ (V *ᵥ c) := by
    calc star (U *ᵥ c) ⬝ᵥ (U *ᵥ c)
        = (star c ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ c) := by rw [Matrix.star_mulVec]
      _ = star c ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ c)) := (Matrix.dotProduct_mulVec (star c) Uᴴ (U *ᵥ c)).symm
      _ = star c ⬝ᵥ ((Uᴴ * U) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = star c ⬝ᵥ ((Vᴴ * V) *ᵥ c) := by rw [hUV]
      _ = star c ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ c)) := by rw [Matrix.mulVec_mulVec]
      _ = (star c ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ c) := Matrix.dotProduct_mulVec (star c) Vᴴ (V *ᵥ c)
      _ = star (V *ᵥ c) ⬝ᵥ (V *ᵥ c) := by rw [← Matrix.star_mulVec]
  constructor <;> intro hc
  · rw [hc, star_zero, zero_dotProduct] at hdot
    exact dotProduct_star_self_eq_zero.mp hdot.symm
  · rw [hc, star_zero, zero_dotProduct] at hdot
    exact dotProduct_star_self_eq_zero.mp hdot

/-- **Automatic full column rank for `k = 2` (partially repairing Lemma 3.4 `\label{lem3k}`):**
for `k = 2`, if `A - lam i • 1` (`i = 0, 1`), `schurBlockCoupling A B C lam 0 1` are invertible,
`γ_star 0 1 ≠ 0`, `0 < α`, `(u, v)` is a unit singular pair of `reducedPencil A B C D lam γ_star`
at `α`, and `(blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v`, then both `blockCols v`
and `blockCols u` have full column rank `2` (`Function.Injective mulVec`). -/
theorem injective_mulVec_blockCols_two [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin 2 → ℂ) (γ_star : Fin 2 → Fin 2 → ℂ)
    {α : ℝ} (hα : 0 < α) {u v : Fin 2 × ι₂ → ℂ}
    (hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hN : IsUnit (schurBlockCoupling A B C lam 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star) α u v)
    (hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v) :
    Function.Injective (blockCols v).mulVec ∧ Function.Injective (blockCols u).mulVec := by
  let U := blockCols u; let V := blockCols v
  let M₀ := schurBlockDiag A B C D lam 0; let M₁ := schurBlockDiag A B C D lam 1
  let N₀₁ := schurBlockCoupling A B C lam 0 1; let g := γ_star 0 1
  let u₀ : ι₂ → ℂ := fun r ↦ u (0, r); let u₁ : ι₂ → ℂ := fun r ↦ u (1, r)
  let v₀ : ι₂ → ℂ := fun r ↦ v (0, r); let v₁ : ι₂ → ℂ := fun r ↦ v (1, r)
  have hS_row0 : M₀ *ᵥ v₀ + g • (N₀₁ *ᵥ v₁) = (α : ℂ) • u₀ := by
    ext r; have h := congrFun huv.mulVec_right (0, r)
    have hioo : Finset.Ioo (0 : Fin 2) 1 = ∅ := by ext x; fin_cases x <;> simp
    simp only [M₀, N₀₁, g, v₀, v₁, u₀, mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, reducedPencil_block_apply A B C D lam γ_star hA, hioo, Finset.sum_empty,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, Fin.zero_ne_one, ↓reduceIte, zero_lt_one,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      at h ⊢
    exact h
  have hS_row1 : M₁ *ᵥ v₁ = (α : ℂ) • u₁ := by
    ext r; have h := congrFun huv.mulVec_right (1, r)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      reducedPencil_block_apply A B C D lam γ_star hA] at h ⊢
    simpa [M₁, v₁, u₁] using h
  have hSh_row0 : M₀ᴴ *ᵥ u₀ = (α : ℂ) • v₀ := by
    ext r; have h := congrFun huv.conjTranspose_mulVec_left (0, r)
    simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, reducedPencil_block_apply A B C D lam γ_star hA] at h ⊢
    simpa [M₀, u₀, v₀, Matrix.conjTranspose_apply] using h
  have hSh_row1 : (star g) • (N₀₁ᴴ *ᵥ u₀) + M₁ᴴ *ᵥ u₁ = (α : ℂ) • v₁ := by
    ext r; have h := congrFun huv.conjTranspose_mulVec_left (1, r)
    have hioo : Finset.Ioo (0 : Fin 2) 1 = ∅ := by ext x; fin_cases x <;> simp
    simp only [M₁, N₀₁, g, u₀, u₁, v₁, mulVec, dotProduct, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, reducedPencil_block_apply A B C D lam γ_star hA,
      hioo, Finset.sum_empty, Matrix.mul_zero, Matrix.zero_mul, add_zero, Fin.zero_ne_one,
      ↓reduceIte, zero_lt_one, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      star_mul, Finset.mul_sum, mul_assoc] at h ⊢
    simpa [mul_left_comm] using h
  have hN_zero : ∀ x : ι₂ → ℂ, N₀₁ *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have hmul : (N₀₁⁻¹ * N₀₁) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rwa [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hN), Matrix.one_mulVec]
      at hmul
  have hN_inj : Function.Injective N₀₁.mulVec := fun x y hxy ↦
    sub_eq_zero.mp (hN_zero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  have hNh_unit : IsUnit N₀₁ᴴ := by
    have hdet := (Matrix.isUnit_iff_isUnit_det N₀₁).mp hN
    exact ⟨⟨N₀₁ᴴ, N₀₁⁻¹ᴴ,
      by rw [← conjTranspose_mul, Matrix.nonsing_inv_mul N₀₁ hdet, conjTranspose_one],
      by rw [← conjTranspose_mul, Matrix.mul_nonsing_inv N₀₁ hdet, conjTranspose_one]⟩, rfl⟩
  have hNh_zero : ∀ x : ι₂ → ℂ, N₀₁ᴴ *ᵥ x = 0 → x = 0 := fun x hx ↦ by
    have hmul : (N₀₁ᴴ⁻¹ * N₀₁ᴴ) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rwa [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hNh_unit),
      Matrix.one_mulVec] at hmul
  have hNh_inj : Function.Injective N₀₁ᴴ.mulVec := fun x y hxy ↦
    sub_eq_zero.mp (hNh_zero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hv_ne0 : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h
    push Not at h
    have hvz : v = 0 := by
      ext ⟨i, r⟩; fin_cases i
      · exact congrFun h.1 r
      · exact congrFun h.2 r
    have hn := huv.norm_right
    rw [hvz] at hn
    simp at hn
  have hu_ne0 : u₀ ≠ 0 ∨ u₁ ≠ 0 := by
    by_contra h
    push Not at h
    have huz : u = 0 := by
      ext ⟨i, r⟩; fin_cases i
      · exact congrFun h.1 r
      · exact congrFun h.2 r
    have hn := huv.norm_left
    rw [huz] at hn
    simp at hn
  have hV_zero : ∀ c : Fin 2 → ℂ, V *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hc_v : c 0 • v₀ + c 1 • v₁ = 0 := by
      ext r; have h := congrFun hc r
      simpa [V, mulVec, dotProduct, Fin.sum_univ_two, v₀, v₁, smul_eq_mul, mul_comm] using h
    have hc_u : c 0 • u₀ + c 1 • u₁ = 0 := by
      have hUc : U *ᵥ c = 0 := (mulVec_eq_zero_iff_of_conjTranspose_mul_eq hUV c).mpr hc
      ext r; have h := congrFun hUc r
      simpa [U, mulVec, dotProduct, Fin.sum_univ_two, u₀, u₁, smul_eq_mul, mul_comm] using h
    by_cases hc0 : c 0 = 0
    · by_cases hc1 : c 1 = 0
      · ext i; fin_cases i <;> assumption
      · have hv1 : v₁ = 0 := smul_eq_zero.mp (by simpa [hc0] using hc_v) |>.resolve_left hc1
        have hu1 : u₁ = 0 := smul_eq_zero.mp (by simpa [hc0] using hc_u) |>.resolve_left hc1
        have hNu0 : (star g) • (N₀₁ᴴ *ᵥ u₀) = 0 := by
          simpa [hu1, hv1] using hSh_row1
        have hNu0' : N₀₁ᴴ *ᵥ u₀ = 0 :=
          (smul_eq_zero.mp hNu0).resolve_left (star_ne_zero.mpr hγ)
        have hu0 : u₀ = 0 := hNh_inj (hNu0'.trans (Matrix.mulVec_zero _).symm)
        exact False.elim (by simp [hu0, hu1] at hu_ne0)
    · let r : ℂ := -(c 1 / c 0)
      have hv0 : v₀ = r • v₁ := by
        have h1 : c 0 • v₀ = -(c 1 • v₁) := eq_neg_of_add_eq_zero_left hc_v
        calc v₀ = (c 0)⁻¹ • (c 0 • v₀) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • v₁)) := by rw [h1]
          _ = r • v₁ := by rw [smul_neg, smul_smul]; simp [r, div_eq_mul_inv, mul_comm]
      have hu0 : u₀ = r • u₁ := by
        have h1 : c 0 • u₀ = -(c 1 • u₁) := eq_neg_of_add_eq_zero_left hc_u
        calc u₀ = (c 0)⁻¹ • (c 0 • u₀) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • u₁)) := by rw [h1]
          _ = r • u₁ := by rw [smul_neg, smul_smul]; simp [r, div_eq_mul_inv, mul_comm]
      have hv1_ne : v₁ ≠ 0 := fun h ↦ by simp [hv0, h] at hv_ne0
      have hu1_ne : u₁ ≠ 0 := fun h ↦ by simp [hu0, h] at hu_ne0
      have hM_diff := schurBlockDiag_sub A B C D lam hA 0 1
      have hfwd : (r * (lam 1 - lam 0) + g) • (N₀₁ *ᵥ v₁) = 0 := by
        have h1 := hS_row0
        rw [hv0, hu0, Matrix.mulVec_smul, smul_comm (α : ℂ) r u₁, ← hS_row1] at h1
        have h2 : r • (M₀ *ᵥ v₁) + g • (N₀₁ *ᵥ v₁) - r • (M₁ *ᵥ v₁) = 0 := sub_eq_zero.mpr h1
        rwa [add_sub_right_comm, ← smul_sub, ← Matrix.sub_mulVec, hM_diff, Matrix.smul_mulVec,
          smul_smul, ← add_smul] at h2
      have hNv1_ne : N₀₁ *ᵥ v₁ ≠ 0 :=
        fun h ↦ hv1_ne (hN_inj (h.trans (Matrix.mulVec_zero _).symm))
      have hrel1 : r * (lam 1 - lam 0) + g = 0 := (smul_eq_zero.mp hfwd).resolve_right hNv1_ne
      have hr_ne : r ≠ 0 := fun hr0 ↦ hγ (by simpa [hr0] using hrel1)
      have hMh_diff : M₀ᴴ - M₁ᴴ = star (lam 1 - lam 0) • N₀₁ᴴ := by
        have h := congrArg conjTranspose hM_diff
        rwa [conjTranspose_sub, conjTranspose_smul] at h
      have hadj : (r * (r * star g - star (lam 1 - lam 0))) • (N₀₁ᴴ *ᵥ u₁) = 0 := by
        have h0 := congrArg (r • ·) hSh_row1
        rw [hu0, smul_add, smul_smul, Matrix.mulVec_smul, smul_smul,
          smul_comm r (α : ℂ) v₁,
          ← show M₀ᴴ *ᵥ (r • u₁) = (α : ℂ) • (r • v₁) by simpa [hu0, hv0] using hSh_row0,
          Matrix.mulVec_smul] at h0
        have h1 : (r * star g * r) • (N₀₁ᴴ *ᵥ u₁) + r • (M₁ᴴ *ᵥ u₁) - r • (M₀ᴴ *ᵥ u₁) = 0 :=
          sub_eq_zero.mpr h0
        rw [add_sub_assoc, ← smul_sub, ← Matrix.sub_mulVec,
          show M₁ᴴ - M₀ᴴ = -(M₀ᴴ - M₁ᴴ) by abel, Matrix.neg_mulVec, smul_neg, hMh_diff,
          Matrix.smul_mulVec, smul_smul, ← sub_eq_add_neg, ← sub_smul] at h1
        convert h1 using 2; ring
      have hNu1_ne : N₀₁ᴴ *ᵥ u₁ ≠ 0 :=
        fun h ↦ hu1_ne (hNh_inj (h.trans (Matrix.mulVec_zero _).symm))
      have hrel2' : r * star g - star (lam 1 - lam 0) = 0 :=
        ((mul_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_right hNu1_ne)).resolve_left hr_ne)
      have hrel2 : star r * g = lam 1 - lam 0 := by
        have hs := congrArg star (sub_eq_zero.mp hrel2')
        simpa [star_mul, mul_comm] using hs
      have hkill : (r * star r + 1) * g = 0 := by
        calc (r * star r + 1) * g
            = r * (star r * g) + g := by ring
          _ = r * (lam 1 - lam 0) + g := by rw [hrel2]
          _ = 0 := hrel1
      have hpos_re : (r * star r + 1).re ≠ 0 := by
        have hre : (r * star r + 1).re = r.re ^ 2 + r.im ^ 2 + 1 := by
          simp [Complex.mul_re]; ring
        have hge : 0 ≤ r.re ^ 2 + r.im ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      have hnz : r * star r + 1 ≠ 0 := fun h ↦ hpos_re (by rw [h]; simp)
      exact False.elim (hγ ((mul_eq_zero.mp hkill).resolve_left hnz))
  have hV_inj : Function.Injective V.mulVec := fun c₁ c₂ h ↦
    sub_eq_zero.mp (hV_zero (c₁ - c₂) (by rw [Matrix.mulVec_sub, h, sub_self]))
  exact ⟨hV_inj, fun c₁ c₂ h ↦ hV_inj (by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub, ← mulVec_eq_zero_iff_of_conjTranspose_mul_eq hUV,
      Matrix.mulVec_sub, h, sub_self])⟩

open scoped Matrix.Norms.L2Operator in
/-- **Optimal two-eigenvalue southeast perturbation without explicit full-rank assumption:**
for `k = 2`, if `γ_* 0 1 ≠ 0` and `schurBlockCoupling A B C lam 0 1` is invertible, then any
unit singular pair `(u, v)` at a simple local extremum `γ_*` automatically satisfies full column
rank (`injective_mulVec_blockCols_two`) and yields the global optimal southeast perturbation. -/
theorem optimalSoutheastPerturb_two_of_isLocalExtr_simple [DecidableEq ι₂]
    (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin 2 → ℂ)
    (γ_star : Fin 2 → Fin 2 → ℂ)
    (hA : ∀ i : Fin 2, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hN : IsUnit (schurBlockCoupling A B C lam 0 1))
    (hγ : γ_star 0 1 ≠ 0)
    (hextr : IsLocalExtr
      (fun γ : Fin 2 → Fin 2 → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues
          (2 * (Fintype.card ι₂ - 1))) γ_star)
    (hsimple : IsSimpleSingularValue (reducedPencil A B C D lam γ_star)
      (2 * (Fintype.card ι₂ - 1)))
    {u v : Fin 2 × ι₂ → ℂ}
    (huv : IsUnitSingularPair (reducedPencil A B C D lam γ_star)
      ((toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
        (2 * (Fintype.card ι₂ - 1))) u v) :
    let α_star := (toEuclideanLin (reducedPencil A B C D lam γ_star)).singularValues
      (2 * (Fintype.card ι₂ - 1))
    let X_star := D + optimalBlockDelta α_star (blockCols u) (blockCols v)
    IsLeast { t : ℝ |
        ∃ X : Matrix ι₂ ι₂ ℂ,
          (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
            (seBlockPerturb A B C X).charpoly ∧
          ‖X - D‖ = t } α_star ∧
      ‖X_star - D‖ = α_star ∧
      (∀ i : Fin 2, lam i ∈ spectrum ℂ (seBlockPerturb A B C X_star)) ∧
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C (lam i))) ∣
        (seBlockPerturb A B C X_star).charpoly := by
  have hUV : (blockCols u)ᴴ * blockCols u = (blockCols v)ᴴ * blockCols v :=
    conjTranspose_mul_self_eq_of_isLocalExtr_reducedPencil
      A B C D lam γ_star (2 * (Fintype.card ι₂ - 1)) hA hextr hsimple huv
  have hV : Function.Injective (blockCols v).mulVec :=
    (injective_mulVec_blockCols_two A B C D lam γ_star hsimple.pos hA hN hγ huv hUV).1
  exact optimalSoutheastPerturb_of_isLocalExtr_simple (by decide : 1 ≤ 2) hm A B C D lam γ_star
    hA hextr hsimple huv hV

end OptimalSoutheastPerturbation

end Papers.arxiv_2510_18486
