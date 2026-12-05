module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Mukherjee, Suvra Kanti
   Chakraborty, Arpita Das, "Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs",
   arXiv:2509.12342, https://arxiv.org/abs/2509.12342. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12342.BlockMatrices

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adjacency Spectra of the T-Edge Neighbourhood Corona

Formalization of Section 2.2.1 of Mukherjee, Chakraborty, and Das (`arXiv:2509.12342v1`):
adjacency characteristic polynomial and spectrum of `tEdgeNbrCorona G₁ G₂` ($G_1 \boxminus_T G_2$)
for an `r₁`-regular finite simple graph `G₁` and a finite simple graph `G₂`.

## Main declarations & source correspondence (`main__2_.tex`, lines 269–388)

- **Theorem 3 (`\label{t3}`, lines 280–351)**: `tEdgeAdjQuad`, `tEdgeAdjQuad_def`,
  `charpoly_eval_adjMatrix_tEdgeNbrCorona`.
- **Corollary 2.1 (lines 361–371)**: `tEdgeAdjRegularCubic`, `tEdgeAdjRegularCubic_def`,
  `pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_regular`,
  `charpoly_adjMatrix_tEdgeNbrCorona_regular`, `spectrumMultiset_tEdgeNbrCorona_regular`,
  `literal_cor2_1_false_completeGraph_three_one` (discrepancy at line 368: $r_1 \leftrightarrow r_2$
  swap in $x^1$ coefficient; needs `[Nonempty V₂]` and `n₁ ≤ m₁`).
- **Corollary 2.2 (lines 372–382)**: `tEdgeAdjBipartiteQuartic`, `tEdgeAdjBipartiteQuartic_def`,
  `pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph`,
  `charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph`,
  `spectrumMultiset_tEdgeNbrCorona_completeBipartiteGraph`,
  `literal_cor2_2_false_completeGraph_four_one_two` (discrepancy at line 376: claims `p * q`
  instead of `± Real.sqrt (p * q)`; needs `1 ≤ p, q` and `n₁ ≤ m₁`).
- **Corollary 2.3 (lines 383–388) & non-regularity**: `areCospectral_tEdgeNbrCorona_left`,
  `areCospectral_tEdgeNbrCorona`, `areCospectral_tEdgeNbrCorona_right`,
  `not_isRegular_tEdgeNbrCorona_of_regular`, `areCospectral_and_not_isRegular_tEdgeNbrCorona`,
  `nonRegular_areCospectral_tEdgeNbrCorona_example`.
-/

public section

namespace Papers.arxiv_2509_12342

open Matrix SimpleGraph
open scoped Matrix Polynomial Kronecker Papers.arxiv_2509_12342

/-! ### 1. Theorem 3: General Adjacency Characteristic Polynomial -/

section Theorem3

/-- Quadratic spectral factor appearing in Theorem 3 for `tEdgeNbrCorona G₁ G₂` at
eigenvalue `lam = λᵢ(G₁)` and coronal `γ = Γ_{A(G₂)}(x)`. -/
def tEdgeAdjQuad (r₁ γ lam x : ℝ) : ℝ :=
  x ^ 2 + (2 - r₁ * γ - r₁ - (γ + 2) * lam) * x + (1 + γ) * lam ^ 2 +
    ((2 * r₁ - 2) * γ + r₁ - 3) * lam + r₁ * (r₁ - 2) * γ - r₁

/-- Definitional expansion of `tEdgeAdjQuad`. -/
theorem tEdgeAdjQuad_def (r₁ γ lam x : ℝ) :
    tEdgeAdjQuad r₁ γ lam x =
      x ^ 2 + (2 - r₁ * γ - r₁ - (γ + 2) * lam) * x + (1 + γ) * lam ^ 2 +
        ((2 * r₁ - 2) * γ + r₁ - 3) * lam + r₁ * (r₁ - 2) * γ - r₁ := by
  rfl

/-- **Theorem 3**: exact evaluation of the adjacency characteristic polynomial of
`tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular, `x + 2 ≠ 0`, and `x • 1 - G₂.adjMatrix ℝ` is
invertible. -/
theorem charpoly_eval_adjMatrix_tEdgeNbrCorona {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    {x : ℝ} (hx2 : x + 2 ≠ 0)
    (hG2 : IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ)) :
    ((tEdgeNbrCorona G₁ G₂).adjMatrix ℝ).charpoly.eval x =
      (x + 2) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) *
        (∏ j : Fin (Fintype.card V₂), (x - G₂.adjEigenvalues j) ^ Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeAdjQuad r₁ ((G₂.adjMatrix ℝ).coronalAt x) (G₁.adjEigenvalues i) x := by
  let _ : DecidableRel G₁.lineGraph.Adj := instDecidableRelLineGraphAdj
  set R := edgeIncSetMatrix G₁ ℝ; set A₁ := G₁.adjMatrix ℝ
  set A₂ := G₂.adjMatrix ℝ; set AL₁ := G₁.lineGraph.adjMatrix ℝ
  set K := sumKronOnesRight R 0 V₂; set γ := A₂.coronalAt x
  set D₂ := x • (1 : Matrix V₂ V₂ ℝ) - A₂
  set D := (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ D₂
  have hchar :
      x • (1 : Matrix ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂))
          ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) ℝ) -
          (tEdgeNbrCorona G₁ G₂).adjMatrix ℝ =
        Matrix.fromBlocks (Matrix.fromBlocks (x • 1 - A₁) (-R) (-Rᵀ) (x • 1 - AL₁))
          (-K) (-Kᵀ) D := by
    rw [adjMatrix_tEdgeNbrCorona G₁ G₂ ℝ]
    ext ((u | e₁) | ⟨e₁', u₂⟩) ((v | e₂) | ⟨e₂', v₂⟩)
    · by_cases h : u = v <;> simp [A₁, h]
    · simp [R]
    · simp [K, R]
    · simp [R]
    · by_cases h : e₁ = e₂ <;> simp [AL₁, h]
    · simp [K]
    · simp [K, R]
    · simp [K]
    · by_cases h1 : e₁' = e₂' <;> by_cases h2 : u₂ = v₂ <;> simp [D, D₂, A₂, h1, h2]
  have hKK : (-K) * D⁻¹ * (-Kᵀ) = Matrix.fromBlocks (γ • (R * Rᵀ)) 0 0 0 := by
    have hDinv : D⁻¹ = (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) ⊗ₖ D₂⁻¹ := by
      simpa [D] using Matrix.inv_one_kronecker D₂
    rw [show (-K) * D⁻¹ * (-Kᵀ) = K * D⁻¹ * Kᵀ by simp [Matrix.neg_mul, Matrix.mul_neg], hDinv]
    simpa [K, γ, Matrix.coronalAt_def, D₂] using
      sumKronOnesRight_mul_one_kronecker_mul_transpose R 0 R 0 D₂⁻¹
  have hRRt : R * Rᵀ = A₁ + (r₁ : ℝ) • 1 := edgeIncSetMatrix_mul_transpose_of_regular hG₁ ℝ
  have hRtR : Rᵀ * R = AL₁ + (2 : ℝ) • 1 := transpose_edgeIncSetMatrix_mul_self G₁ ℝ
  set S₁₁ := (x + (r₁ : ℝ)) • (1 : Matrix V₁ V₁ ℝ) - (1 + γ) • (R * Rᵀ)
  set S₂₂ := (x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - Rᵀ * R
  have hS :
      Matrix.fromBlocks (x • (1 : Matrix V₁ V₁ ℝ) - A₁) (-R) (-Rᵀ)
          (x • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ) - AL₁) - (-K) * D⁻¹ * (-Kᵀ) =
        Matrix.fromBlocks S₁₁ (-R) (-Rᵀ) S₂₂ := by
    rw [hKK]; ext (i | i) (j | j)
    · have h1 := congrArg (fun M : Matrix V₁ V₁ ℝ ↦ M i j) hRRt
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, S₁₁, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; linarith
    · simp
    · simp
    · have h2 := congrArg (fun M : Matrix G₁.edgeSet G₁.edgeSet ℝ ↦ M i j) hRtR
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
      simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, S₂₂, Matrix.smul_apply,
        Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]; linarith
  set L : Matrix (V₁ ⊕ G₁.edgeSet) (V₁ ⊕ G₁.edgeSet) ℝ := Matrix.fromBlocks 1 0 (-Rᵀ) 1
  set B₂₁ := -(Rᵀ * S₁₁) - Rᵀ
  set Q := (x + 2) • (1 : Matrix G₁.edgeSet G₁.edgeSet ℝ)
  have hLS : L * Matrix.fromBlocks S₁₁ (-R) (-Rᵀ) S₂₂ = Matrix.fromBlocks S₁₁ (-R) B₂₁ Q := by
    rw [Matrix.fromBlocks_multiply]; congr 1
    · simp
    · simp
    · simp [B₂₁, sub_eq_add_neg]
    · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, S₂₂, Q]; abel
  have hQ_unit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp only [Q, Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hx2
  have hQ_inv : Q⁻¹ = (x + 2)⁻¹ • 1 := Matrix.inv_eq_left_inv (by simp [Q, smul_smul, hx2])
  set C := S₁₁ - (-R) * Q⁻¹ * B₂₁
  have hSC :
      (x + 2) • C =
        (x ^ 2 + (2 - (r₁ : ℝ) * γ - (r₁ : ℝ)) * x +
            (r₁ : ℝ) * ((r₁ : ℝ) - 2) * γ - (r₁ : ℝ)) • 1 +
          (-(γ + 2) * x + (2 * (r₁ : ℝ) - 2) * γ + (r₁ : ℝ) - 3) • A₁ + (1 + γ) • (A₁ ^ 2) := by
    have hB₂₁ : R * B₂₁ = -(x + (r₁ : ℝ) + 1) • (R * Rᵀ) + (1 + γ) • ((R * Rᵀ) * (R * Rᵀ)) := by
      rw [show R * B₂₁ = -((R * Rᵀ) * S₁₁) - R * Rᵀ by
        simp only [B₂₁, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc]]
      simp only [S₁₁, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have hG2_exp : (R * Rᵀ) * (R * Rᵀ) = A₁ ^ 2 + (2 * (r₁ : ℝ)) • A₁ + ((r₁ : ℝ) ^ 2) • 1 := by
      rw [hRRt, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      ext i j; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sq]; ring
    rw [show C = S₁₁ + (x + 2)⁻¹ • (R * B₂₁) by
      simp [C, hQ_inv, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, sub_eq_add_neg],
      smul_add, smul_smul, mul_inv_cancel₀ hx2, one_smul, hB₂₁, hG2_exp, hRRt]
    ext i j; simp only [S₁₁, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hRRt]; ring
  have hC_det :
      C.det = ((x + 2)⁻¹) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁), tEdgeAdjQuad r₁ γ (G₁.adjEigenvalues i) x := by
    conv_lhs =>
      rw [show C = (x + 2)⁻¹ • ((x + 2) • C) by rw [smul_smul, inv_mul_cancel₀ hx2, one_smul]]
    rw [Matrix.det_smul, hSC, det_quad_poly_adjMatrix]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [tEdgeAdjQuad_def]; ring
  have hdet_S : (Matrix.fromBlocks S₁₁ (-R) (-Rᵀ) S₂₂).det = Q.det * C.det := by
    rw [← one_mul (Matrix.fromBlocks S₁₁ (-R) (-Rᵀ) S₂₂).det,
      ← show L.det = 1 by simp [L], ← Matrix.det_mul, hLS]
    exact Matrix.det_fromBlocks_of_isUnit_bottomRight S₁₁ (-R) B₂₁ hQ_unit
  rw [eval_charpoly_eq_det_sub, hchar,
    Matrix.det_fromBlocks_of_isUnit_bottomRight _ _ _ (Matrix.isUnit_one_kronecker hG2),
    Matrix.det_one_kronecker, G₂.det_sub_adjMatrix_eq_prod x, Finset.prod_pow, hS, hdet_S,
    show Q.det = (x + 2) ^ Fintype.card G₁.edgeSet by simp [Q], hC_det,
    ← show (x + 2) ^ Fintype.card G₁.edgeSet * ((x + 2)⁻¹) ^ Fintype.card V₁ =
        (x + 2) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) by
      rw [zpow_sub₀ hx2, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]]
  ring

end Theorem3

/-! ### 2. Shared Polynomial Splitting Helpers & Corollary 2.1 -/

section Corollary2_1

open Polynomial (X C)

private lemma zpow_sub_mul_pow {x : ℝ} (hx : x ≠ 0) (n m : ℕ) :
    x ^ n * x ^ ((m : ℤ) - (n : ℤ)) = x ^ m := by
  rw [← zpow_natCast x n, ← zpow_add₀ hx, show (n : ℤ) + ((m : ℤ) - (n : ℤ)) = (m : ℤ) by ring,
    zpow_natCast]

private lemma pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_of_factors {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (B P_tail : ℝ[X]) (f : ℝ → ℝ[X])
    (S : Set ℝ) (hS : S.Finite)
    (hx_cond : ∀ x ∉ S, x + 2 ≠ 0 ∧
      IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ) ∧
      (∏ j : Fin (Fintype.card V₂), (x - G₂.adjEigenvalues j) ^ Fintype.card G₁.edgeSet =
        (B.eval x) ^ Fintype.card G₁.edgeSet * P_tail.eval x) ∧
      ∀ lam : ℝ, B.eval x * tEdgeAdjQuad r₁ ((G₂.adjMatrix ℝ).coronalAt x) lam x =
        (f lam).eval x) :
    (X + C (2 : ℝ)) ^ Fintype.card V₁ * B ^ Fintype.card V₁ *
        ((tEdgeNbrCorona G₁ G₂).adjMatrix ℝ).charpoly =
      (X + C (2 : ℝ)) ^ Fintype.card G₁.edgeSet * B ^ Fintype.card G₁.edgeSet * P_tail *
        ∏ i : Fin (Fintype.card V₁), f (G₁.adjEigenvalues i) := by
  refine Polynomial.eq_of_eval_eq_outside_finite hS fun x hx ↦ ?_
  obtain ⟨hx2, hG2, heig, hfac⟩ := hx_cond x hx
  have hquad :
      (B.eval x) ^ Fintype.card V₁ *
          ∏ i : Fin (Fintype.card V₁),
            tEdgeAdjQuad r₁ ((G₂.adjMatrix ℝ).coronalAt x) (G₁.adjEigenvalues i) x =
        ∏ i : Fin (Fintype.card V₁), (f (G₁.adjEigenvalues i)).eval x := by
    rw [show (B.eval x) ^ Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁), B.eval x by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfac (G₁.adjEigenvalues i)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod]
  rw [charpoly_eval_adjMatrix_tEdgeNbrCorona G₂ hG₁ hx2 hG2, heig,
    show (x + 2) ^ Fintype.card V₁ * (B.eval x) ^ Fintype.card V₁ *
        ((x + 2) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) *
          ((B.eval x) ^ Fintype.card G₁.edgeSet * P_tail.eval x) *
          ∏ i : Fin (Fintype.card V₁),
            tEdgeAdjQuad r₁ ((G₂.adjMatrix ℝ).coronalAt x) (G₁.adjEigenvalues i) x) =
        ((x + 2) ^ Fintype.card V₁ *
          (x + 2) ^ ((Fintype.card G₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ))) *
        (B.eval x) ^ Fintype.card G₁.edgeSet * P_tail.eval x *
        ((B.eval x) ^ Fintype.card V₁ *
          ∏ i : Fin (Fintype.card V₁),
            tEdgeAdjQuad r₁ ((G₂.adjMatrix ℝ).coronalAt x) (G₁.adjEigenvalues i) x) by ring,
    zpow_sub_mul_pow hx2, hquad]

private lemma cancel_pow_monic_pair {n m : ℕ} (hle : n ≤ m) {A B P₀ P₁ : ℝ[X]}
    (hA : A.Monic) (hB : B.Monic) (h : A ^ n * B ^ n * P₀ = A ^ m * B ^ m * P₁) :
    P₀ = A ^ (m - n) * B ^ (m - n) * P₁ := by
  have hpA : A ^ m = A ^ n * A ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  have hpB : B ^ m = B ^ n * B ^ (m - n) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  exact ((hA.pow n).mul (hB.pow n)).isRegular.left (h.trans (by rw [hpA, hpB]; ring))

private lemma roots_prod_sub_C_pow {ι : Type*} [Fintype ι] (f : ι → ℝ) (m : ℕ) :
    (∏ i : ι, (X - C (f i)) ^ m).roots = m • Multiset.map f Finset.univ.val := by
  have hprod_ne : (∏ i : ι, (X - C (f i)) ^ m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero m (Polynomial.X_sub_C_ne_zero (f i))
  rw [Polynomial.roots_prod _ Finset.univ hprod_ne]
  simp only [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have hbind (s : Multiset ι) : (s.bind fun a ↦ Multiset.replicate m (f a)) = m • s.map f := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.cons_bind, Multiset.map_cons, ih]
      rw [← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton, add_comm]
  exact hbind Finset.univ.val

private lemma roots_X_add_two_pow (k : ℕ) :
    ((X + C (2 : ℝ)) ^ k).roots = Multiset.replicate k (-2 : ℝ) := by
  rw [show X + C (2 : ℝ) = X - C (-2 : ℝ) by simp [sub_neg_eq_add],
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_X_sq_sub_C_pow (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    ((X ^ 2 - C a) ^ m).roots =
      Multiset.replicate m (Real.sqrt a) + Multiset.replicate m (-Real.sqrt a) := by
  have hfac : X ^ 2 - C a = (X - C (Real.sqrt a)) * (X - C (-Real.sqrt a)) := by
    rw [← show C (Real.sqrt a ^ 2) = C a by rw [Real.sq_sqrt ha]]
    simp only [Polynomial.C_pow, map_neg]; ring
  rw [hfac, Polynomial.roots_pow, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, smul_add, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton]

private lemma spectrumMultiset_eq_of_charpoly_eq_mul_prod {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {P : ℝ[X]} (hP : P ≠ 0)
    (f : ι → ℝ[X]) (hf_monic : ∀ i, (f i).Monic) {d : ℕ} (hf_deg : ∀ i, (f i).natDegree = d)
    (hchar : (G.adjMatrix ℝ).charpoly = P * ∏ i : ι, f i) :
    G.spectrumMultiset = P.roots + ∑ i : ι, (f i).roots ∧ ∀ i : ι, (f i).roots.card = d := by
  have hprod_ne : (∏ i : ι, f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf_monic i).ne_zero
  have hF_roots : (G.adjMatrix ℝ).charpoly.roots.card = (G.adjMatrix ℝ).charpoly.natDegree := by
    rw [← SimpleGraph.spectrumMultiset_def, SimpleGraph.card_spectrumMultiset,
      Matrix.charpoly_natDegree_eq_dim]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [SimpleGraph.spectrumMultiset_def, hchar, Polynomial.roots_mul (mul_ne_zero hP hprod_ne),
      Polynomial.roots_prod _ Finset.univ hprod_ne]; rfl
  · have hdvd : f i ∣ (G.adjMatrix ℝ).charpoly := by
      rw [hchar]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    rw [Polynomial.card_roots_eq_natDegree_of_dvd (Matrix.charpoly_monic _).ne_zero hdvd hF_roots,
      hf_deg i]

private lemma adjEigenvalues_completeGraph {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    (completeGraph (Fin n)).adjEigenvalues i = (n : ℝ) - 1 ∨
      (completeGraph (Fin n)).adjEigenvalues i = -1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hroot := SimpleGraph.eval_charpoly_adjMatrix_adjEigenvalues (completeGraph (Fin n)) i
  have hmat : (completeGraph (Fin n)).adjMatrix ℝ = (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ := by
    ext a b; by_cases hab : a = b <;> simp [SimpleGraph.adjMatrix_apply, hab]
  rw [hmat, SimpleGraph.charpoly_adjMatrix_top ℝ, Fintype.card_fin] at hroot
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one, mul_eq_zero,
    pow_eq_zero_iff (by omega : n - 1 ≠ 0)] at hroot
  rcases hroot with h | h
  · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h; exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Repaired cubic polynomial factor for `tEdgeNbrCorona G₁ G₂` in Corollary 2.1 when `G₁` is
`r₁`-regular and `G₂` is `r₂`-regular on `n₂` vertices (fixing the `r₁ ↔ r₂` slip in the `X`
coefficient). -/
noncomputable def tEdgeAdjRegularCubic (r₁ r₂ n₂ lam : ℝ) : ℝ[X] :=
  X ^ 3 + C (2 - r₁ - r₂ - 2 * lam) * X ^ 2 +
    C (r₁ * r₂ - r₁ * n₂ - 2 * r₂ - r₁ - (n₂ - 2 * r₂ - r₁ + 3) * lam + lam ^ 2) * X +
    C ((n₂ - r₂) * lam ^ 2 + (2 * r₁ * n₂ - 2 * n₂ - r₁ * r₂ + 3 * r₂) * lam +
      r₁ * (r₁ - 2) * n₂ + r₁ * r₂)

/-- Definitional expansion of `tEdgeAdjRegularCubic`. -/
theorem tEdgeAdjRegularCubic_def (r₁ r₂ n₂ lam : ℝ) :
    tEdgeAdjRegularCubic r₁ r₂ n₂ lam =
      X ^ 3 + C (2 - r₁ - r₂ - 2 * lam) * X ^ 2 +
        C (r₁ * r₂ - r₁ * n₂ - 2 * r₂ - r₁ - (n₂ - 2 * r₂ - r₁ + 3) * lam + lam ^ 2) * X +
        C ((n₂ - r₂) * lam ^ 2 + (2 * r₁ * n₂ - 2 * n₂ - r₁ * r₂ + 3 * r₂) * lam +
          r₁ * (r₁ - 2) * n₂ + r₁ * r₂) := by
  rfl

private lemma monic_tEdgeAdjRegularCubic (r₁ r₂ n₂ lam : ℝ) :
    (tEdgeAdjRegularCubic r₁ r₂ n₂ lam).Monic := by
  rw [tEdgeAdjRegularCubic_def, add_assoc, add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left (by compute_degree!)

private lemma natDegree_tEdgeAdjRegularCubic (r₁ r₂ n₂ lam : ℝ) :
    (tEdgeAdjRegularCubic r₁ r₂ n₂ lam).natDegree = 3 := by
  rw [tEdgeAdjRegularCubic_def, add_assoc, add_assoc]; compute_degree!

/-- Unconditional polynomial identity for the adjacency characteristic polynomial of
`tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular, `G₂` is `r₂`-regular, and `V₂` is nonempty. -/
theorem pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_regular {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (X + C (2 : ℝ)) ^ Fintype.card V₁ * (X - C (r₂ : ℝ)) ^ Fintype.card V₁ *
        ((tEdgeNbrCorona G₁ G₂).adjMatrix ℝ).charpoly =
      (X + C (2 : ℝ)) ^ Fintype.card G₁.edgeSet *
        (X - C (r₂ : ℝ)) ^ Fintype.card G₁.edgeSet *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (X - C (G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩)) ^ Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) (G₁.adjEigenvalues i) := by
  refine pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_of_factors G₂ hG₁ (X - C (r₂ : ℝ))
    (∏ j : Fin (Fintype.card V₂ - 1),
      (X - C (G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩)) ^ Fintype.card G₁.edgeSet)
    (fun lam ↦ tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) lam)
    ({-2, (r₂ : ℝ)} ∪ { x : ℝ | ¬ IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ) })
    (((Set.finite_singleton _).union (Set.finite_singleton _)).union
      (Matrix.finite_not_isUnit_charmatrix_eval (G₂.adjMatrix ℝ)))
    fun x hx ↦ ?_
  have hx2 : x + 2 ≠ 0 := fun h0 ↦ hx (Or.inl (Set.mem_insert_iff.mpr (Or.inl (by linarith))))
  have hxr2 : x ≠ (r₂ : ℝ) := fun h0 ↦ hx (Or.inl (by simp [h0]))
  have hG2 : IsUnit (x • (1 : Matrix V₂ V₂ ℝ) - G₂.adjMatrix ℝ) := by
    by_contra hnot; exact hx (Or.inr hnot)
  refine ⟨hx2, hG2, ?_, fun lam ↦ ?_⟩
  · have hdet := (G₂.det_sub_adjMatrix_eq_prod x).symm.trans
      (hG₂.det_sub_adjMatrix_eq_mul_prod_tail x)
    simpa only [Finset.prod_pow, mul_pow, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
      congrArg (· ^ Fintype.card G₁.edgeSet) hdet
  · rw [hG₂.coronalAt_adjMatrix hG2 hxr2, tEdgeAdjQuad_def, tEdgeAdjRegularCubic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    field_simp [sub_ne_zero.mpr hxr2]; ring

/-- **Corollary 2.1 (repaired characteristic polynomial)**: when `G₁` is `r₁`-regular with
`|V₁| ≤ |E(G₁)|` and `G₂` is `r₂`-regular on a nonempty vertex set `V₂`, the adjacency
characteristic polynomial of `tEdgeNbrCorona G₁ G₂` factors explicitly via `tEdgeAdjRegularCubic`.
-/
theorem charpoly_adjMatrix_tEdgeNbrCorona_regular {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    ((tEdgeNbrCorona G₁ G₂).adjMatrix ℝ).charpoly =
      (X + C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (X - C (r₂ : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (∏ j : Fin (Fintype.card V₂ - 1),
          (X - C (G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩)) ^ Fintype.card G₁.edgeSet) *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) (G₁.adjEigenvalues i) := by
  rw [mul_assoc]
  refine cancel_pow_monic_pair hle (Polynomial.monic_X_add_C (2 : ℝ))
    (Polynomial.monic_X_sub_C (r₂ : ℝ)) ?_
  rw [pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_regular hG₁ hG₂]; ring

/-- **Corollary 2.1 (repaired spectrum multiset)**: full real adjacency spectrum of
`tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular with `|V₁| ≤ |E(G₁)|` and `G₂` is `r₂`-regular
on a nonempty vertex set `V₂`, including verification that every cubic factor splits completely in
`ℝ` (`roots.card = 3`). -/
theorem spectrumMultiset_tEdgeNbrCorona_regular {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    (tEdgeNbrCorona G₁ G₂).spectrumMultiset =
      Fintype.card G₁.edgeSet •
          Multiset.map (fun j : Fin (Fintype.card V₂ - 1) ↦
            G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩) Finset.univ.val +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) (r₂ : ℝ) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) (-2 : ℝ) +
        ∑ i : Fin (Fintype.card V₁),
          (tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) (G₁.adjEigenvalues i)).roots ∧
      ∀ i : Fin (Fintype.card V₁),
        (tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) (G₁.adjEigenvalues i)).roots.card = 3 := by
  let m := Fintype.card G₁.edgeSet - Fintype.card V₁
  let P₁ := (X + C (2 : ℝ)) ^ m
  let P₂ := (X - C (r₂ : ℝ)) ^ m
  let P₃ := ∏ j : Fin (Fintype.card V₂ - 1),
    (X - C (G₂.adjEigenvalues ⟨j.1 + 1, by omega⟩)) ^ Fintype.card G₁.edgeSet
  have hP₁ : P₁ ≠ 0 := ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero
  have hP₂ : P₂ ≠ 0 := ((Polynomial.monic_X_sub_C (r₂ : ℝ)).pow _).ne_zero
  have hP₃ : P₃ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hspec := spectrumMultiset_eq_of_charpoly_eq_mul_prod (tEdgeNbrCorona G₁ G₂)
    (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃)
    (fun i : Fin (Fintype.card V₁) ↦
      tEdgeAdjRegularCubic r₁ r₂ (Fintype.card V₂) (G₁.adjEigenvalues i))
    (fun _ ↦ monic_tEdgeAdjRegularCubic _ _ _ _)
    (fun _ ↦ natDegree_tEdgeAdjRegularCubic _ _ _ _)
    (by simpa only [mul_assoc] using charpoly_adjMatrix_tEdgeNbrCorona_regular hG₁ hG₂ hle)
  refine ⟨?_, hspec.2⟩
  rw [hspec.1, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃),
    Polynomial.roots_mul (mul_ne_zero hP₁ hP₂), roots_X_add_two_pow,
    show P₂.roots = Multiset.replicate m (r₂ : ℝ) by
      dsimp [P₂]; rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton],
    roots_prod_sub_C_pow]
  abel

/-- **Counterexample to literal Corollary 2.1 (`main__2_.tex:368`)**: for `G₁ = K₃`
(`r₁ = 2`) and `G₂ = K₁` (`r₂ = 0`, `n₂ = 1`), `2` is an eigenvalue of `K₃` and is a root of the
literal cubic `X^3 - 4 X^2 + 8` printed in `main__2_.tex:368`, whereas `2` is not a root of the
adjacency characteristic polynomial of `K₃ ⊟_T K₁`. -/
theorem literal_cor2_1_false_completeGraph_three_one :
    let P : ℝ[X] :=
      X ^ 3 + C (2 - (2 : ℝ) - 0 - 2 * 2) * X ^ 2 +
        C ((2 : ℝ) * 0 - 2 * 1 - 3 * 2 - (1 - 3 * 2 + 3) * 2 + 2 ^ 2) * X +
        C ((1 - 0) * (2 : ℝ) ^ 2 + (2 * 2 * 1 - 2 * 1 - 2 * 0 + 3 * 0) * 2 +
          2 * (2 - 2) * 1 + 2 * 0)
    (completeGraph (Fin 3)).IsRegularOfDegree 2 ∧
      (completeGraph (Fin 1)).IsRegularOfDegree 0 ∧
      (2 : ℝ) ∈ (completeGraph (Fin 3)).spectrumMultiset ∧
      P = X ^ 3 - C (4 : ℝ) * X ^ 2 + C (8 : ℝ) ∧
      P.eval 2 = 0 ∧
      ((tEdgeNbrCorona (completeGraph (Fin 3)) (completeGraph (Fin 1))).adjMatrix ℝ).charpoly.eval
          2 ≠ 0 ∧
      ¬ (P ∣ ((tEdgeNbrCorona (completeGraph (Fin 3))
          (completeGraph (Fin 1))).adjMatrix ℝ).charpoly) ∧
      (2 : ℝ) ∉ (tEdgeNbrCorona (completeGraph (Fin 3))
        (completeGraph (Fin 1))).spectrumMultiset := by
  intro P
  have hK3_reg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK1_reg : (completeGraph (Fin 1)).IsRegularOfDegree 0 := fun v ↦ by fin_cases v; decide
  have hP_eq : P = X ^ 3 - C (4 : ℝ) * X ^ 2 + C (8 : ℝ) := by dsimp [P]; norm_num; ring
  have hP_eval : P.eval 2 = 0 := by rw [hP_eq]; norm_num
  have hm3 : Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by
    rw [← Fintype.card_congr (completeGraph (Fin 3)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
    decide
  have heval2 :
      ((tEdgeNbrCorona (completeGraph (Fin 3)) (completeGraph (Fin 1))).adjMatrix ℝ).charpoly.eval
          2 ≠ 0 := by
    rw [charpoly_adjMatrix_tEdgeNbrCorona_regular hK3_reg hK1_reg (by rw [hm3, Fintype.card_fin])]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    have hpre :
        ((2 : ℝ) + 2) ^ (Fintype.card (completeGraph (Fin 3)).edgeSet - Fintype.card (Fin 3)) *
            ((2 : ℝ) - ((0 : ℕ) : ℝ)) ^
              (Fintype.card (completeGraph (Fin 3)).edgeSet - Fintype.card (Fin 3)) *
            (∏ j : Fin (Fintype.card (Fin 1) - 1),
              ((2 : ℝ) - (completeGraph (Fin 1)).adjEigenvalues ⟨j.1 + 1, by omega⟩) ^
                Fintype.card (completeGraph (Fin 3)).edgeSet) ≠ 0 := by
      rw [hm3, Fintype.card_fin, Nat.sub_self, pow_zero, pow_zero, one_mul, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ absurd j.isLt (by simp)
    refine mul_ne_zero hpre (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    rw [tEdgeAdjRegularCubic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one]
    rcases adjEigenvalues_completeGraph (by omega : 2 ≤ 3) i with h | h <;> rw [h] <;> norm_num
  exact ⟨hK3_reg, hK1_reg,
    by simpa [completeGraph_eq_top] using SimpleGraph.two_mem_spectrumMultiset_top_fin_three,
    hP_eq, hP_eval, heval2,
    fun ⟨Q, hQ⟩ ↦ heval2 (by rw [hQ, Polynomial.eval_mul, hP_eval, zero_mul]),
    (SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero _ _).not.mpr heval2⟩

end Corollary2_1

/-! ### 3. Corollary 2.2: Complete Bipartite Target Graph (Sharp Repair & Counterexample) -/

section Corollary2_2

open Polynomial (X C)

/-- Quartic polynomial factor appearing in Corollary 2.2 for `tEdgeNbrCorona G₁ K_{p,q}` at
eigenvalue `lam = λᵢ(G₁)`. -/
noncomputable def tEdgeAdjBipartiteQuartic (r₁ p q lam : ℝ) : ℝ[X] :=
  X ^ 4 + C (2 - r₁ - 2 * lam) * X ^ 3 +
    C (-p * q - (p + q) * (r₁ + lam) + lam ^ 2 + (r₁ - 3) * lam - r₁) * X ^ 2 +
    C (-2 * p * q - r₁ * p * q + (p + q) * lam ^ 2 + (2 * r₁ - 2) * (p + q) * lam +
      r₁ * (r₁ - 2) * (p + q)) * X +
    C (p * q * lam ^ 2 + ((2 * r₁ - 2) * 2 * p * q - p * q * (r₁ - 3)) * lam +
      r₁ * (r₁ - 2) * 2 * p * q + r₁ * p * q)

/-- Definitional expansion of `tEdgeAdjBipartiteQuartic`. -/
theorem tEdgeAdjBipartiteQuartic_def (r₁ p q lam : ℝ) :
    tEdgeAdjBipartiteQuartic r₁ p q lam =
      X ^ 4 + C (2 - r₁ - 2 * lam) * X ^ 3 +
        C (-p * q - (p + q) * (r₁ + lam) + lam ^ 2 + (r₁ - 3) * lam - r₁) * X ^ 2 +
        C (-2 * p * q - r₁ * p * q + (p + q) * lam ^ 2 + (2 * r₁ - 2) * (p + q) * lam +
          r₁ * (r₁ - 2) * (p + q)) * X +
        C (p * q * lam ^ 2 + ((2 * r₁ - 2) * 2 * p * q - p * q * (r₁ - 3)) * lam +
          r₁ * (r₁ - 2) * 2 * p * q + r₁ * p * q) := by
  rfl

private lemma monic_tEdgeAdjBipartiteQuartic (r₁ p q lam : ℝ) :
    (tEdgeAdjBipartiteQuartic r₁ p q lam).Monic := by
  rw [tEdgeAdjBipartiteQuartic_def, add_assoc, add_assoc, add_assoc]
  exact (Polynomial.monic_X_pow 4).add_of_left (by compute_degree!)

private lemma natDegree_tEdgeAdjBipartiteQuartic (r₁ p q lam : ℝ) :
    (tEdgeAdjBipartiteQuartic r₁ p q lam).natDegree = 4 := by
  rw [tEdgeAdjBipartiteQuartic_def, add_assoc, add_assoc, add_assoc]; compute_degree!

private lemma charpoly_adjMatrix_completeBipartiteGraph_real {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).charpoly =
      X ^ (p + q - 2) * (X ^ 2 - C ((p : ℝ) * (q : ℝ))) := by
  have hmap :
      (((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) =
        ((completeBipartiteGraph (Fin p) (Fin q)).adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j; simp [SimpleGraph.adjMatrix_apply]
  rw [← hmap, SimpleGraph.charpoly_adjMatrix_completeBipartiteGraph_int hp hq]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]

/-- Unconditional polynomial identity for the adjacency characteristic polynomial of
`tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))` when `G₁` is `r₁`-regular and
`1 ≤ p`, `1 ≤ q`. -/
theorem pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph {V₁ : Type*} [Fintype V₁]
    [DecidableEq V₁] {G₁ : SimpleGraph V₁} [Fintype G₁.edgeSet] [DecidableRel G₁.Adj]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [DecidableRel (tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) :
    (X + C (2 : ℝ)) ^ Fintype.card V₁ * (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ Fintype.card V₁ *
        ((tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).adjMatrix ℝ).charpoly =
      (X + C (2 : ℝ)) ^ Fintype.card G₁.edgeSet *
        X ^ (Fintype.card G₁.edgeSet * (p + q - 2)) *
        (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ Fintype.card G₁.edgeSet *
        ∏ i : Fin (Fintype.card V₁),
          tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i) := by
  let G₂ := completeBipartiteGraph (Fin p) (Fin q)
  have hS_sq : { x : ℝ | x ^ 2 = (p : ℝ) * (q : ℝ) }.Finite := by
    refine ((Set.finite_singleton (Real.sqrt ((p : ℝ) * (q : ℝ)))).insert
      (-Real.sqrt ((p : ℝ) * (q : ℝ)))).subset fun x hx ↦ ?_
    have hsq : x ^ 2 = (Real.sqrt ((p : ℝ) * (q : ℝ))) ^ 2 := by
      rw [hx, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q))]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> simp [h]
  have h := pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_of_factors G₂ hG₁
    (X ^ 2 - C ((p : ℝ) * (q : ℝ))) (X ^ (Fintype.card G₁.edgeSet * (p + q - 2)))
    (tEdgeAdjBipartiteQuartic r₁ p q)
    ({-2} ∪ { x : ℝ | x ^ 2 = (p : ℝ) * (q : ℝ) } ∪
      { x : ℝ | ¬ IsUnit (x • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) -
        G₂.adjMatrix ℝ) })
    (((Set.finite_singleton _).union hS_sq).union
      (Matrix.finite_not_isUnit_charmatrix_eval (G₂.adjMatrix ℝ)))
    fun x hx ↦ by
      have hx2 : x + 2 ≠ 0 :=
        fun h0 ↦ hx (Or.inl (Or.inl (Set.mem_singleton_iff.mpr (by linarith))))
      have hxsq : x ^ 2 ≠ (p : ℝ) * (q : ℝ) := fun h0 ↦ hx (Or.inl (Or.inr h0))
      have hG2 : IsUnit (x • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) -
          G₂.adjMatrix ℝ) := by by_contra hnot; exact hx (Or.inr hnot)
      refine ⟨hx2, hG2, ?_, fun lam ↦ ?_⟩
      · have hdet :
            (∏ j : Fin (Fintype.card (Fin p ⊕ Fin q)), (x - G₂.adjEigenvalues j)) =
              x ^ (p + q - 2) * (x ^ 2 - (p : ℝ) * (q : ℝ)) := by
          rw [← G₂.det_sub_adjMatrix_eq_prod x, ← eval_charpoly_eq_det_sub,
            charpoly_adjMatrix_completeBipartiteGraph_real hp hq]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
        simpa only [Finset.prod_pow, mul_pow, ← pow_mul, mul_comm (p + q - 2),
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          mul_comm _ (x ^ _)] using congrArg (· ^ Fintype.card G₁.edgeSet) hdet
      · rw [SimpleGraph.coronalAt_adjMatrix_completeBipartiteGraph p q hG2 hxsq,
          tEdgeAdjQuad_def, tEdgeAdjBipartiteQuartic_def]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [sub_ne_zero.mpr hxsq]; ring
  rw [h]; ring

/-- **Corollary 2.2 (repaired characteristic polynomial)**: for `G₁` `r₁`-regular with
`|V₁| ≤ |E(G₁)|` and `1 ≤ p, q`, the adjacency characteristic polynomial of
`tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))` factors into `X^(m₁*(p+q-2))`,
`(X^2 - p*q)^(m₁ - n₁)`, `(X + 2)^(m₁ - n₁)`, and `∏ i, tEdgeAdjBipartiteQuartic`. -/
theorem charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph {V₁ : Type*} [Fintype V₁]
    [DecidableEq V₁] {G₁ : SimpleGraph V₁} [Fintype G₁.edgeSet] [DecidableRel G₁.Adj]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [DecidableRel (tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    ((tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).adjMatrix ℝ).charpoly =
      X ^ (Fintype.card G₁.edgeSet * (p + q - 2)) *
        (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (X + C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i) := by
  rw [show X ^ (Fintype.card G₁.edgeSet * (p + q - 2)) *
        (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (X + C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i) =
      (X + C (2 : ℝ)) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ (Fintype.card G₁.edgeSet - Fintype.card V₁) *
        (X ^ (Fintype.card G₁.edgeSet * (p + q - 2)) *
          ∏ i : Fin (Fintype.card V₁), tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i)) by
      ring]
  refine cancel_pow_monic_pair hle (Polynomial.monic_X_add_C (2 : ℝ))
    ((Polynomial.monic_X_pow 2).sub_of_left (by compute_degree!)) ?_
  rw [pow_mul_charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph hp hq hG₁]; ring

/-- **Corollary 2.2 (repaired spectrum multiset)**: real adjacency spectrum of
`tEdgeNbrCorona G₁ K_{p,q}` when `G₁` is `r₁`-regular with `|V₁| ≤ |E(G₁)|` and `1 ≤ p, q`,
correcting part (ii) from `p * q` to `± Real.sqrt (p * q)` (each with multiplicity `m₁ - n₁`) and
showing every quartic factor splits completely in `ℝ` (`roots.card = 4`). -/
theorem spectrumMultiset_tEdgeNbrCorona_completeBipartiteGraph {V₁ : Type*} [Fintype V₁]
    [DecidableEq V₁] {G₁ : SimpleGraph V₁} [Fintype G₁.edgeSet] [DecidableRel G₁.Adj]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [DecidableRel (tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (hle : Fintype.card V₁ ≤ Fintype.card G₁.edgeSet) :
    (tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q))).spectrumMultiset =
      Multiset.replicate (Fintype.card G₁.edgeSet * (p + q - 2)) (0 : ℝ) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁)
          (Real.sqrt ((p : ℝ) * (q : ℝ))) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁)
          (-Real.sqrt ((p : ℝ) * (q : ℝ))) +
        Multiset.replicate (Fintype.card G₁.edgeSet - Fintype.card V₁) (-2 : ℝ) +
        ∑ i : Fin (Fintype.card V₁),
          (tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i)).roots ∧
      ∀ i : Fin (Fintype.card V₁),
        (tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i)).roots.card = 4 := by
  let m := Fintype.card G₁.edgeSet - Fintype.card V₁
  let P₁ : ℝ[X] := X ^ (Fintype.card G₁.edgeSet * (p + q - 2))
  let P₂ : ℝ[X] := (X ^ 2 - C ((p : ℝ) * (q : ℝ))) ^ m
  let P₃ : ℝ[X] := (X + C (2 : ℝ)) ^ m
  have hP₁ : P₁ ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hP₂ : P₂ ≠ 0 :=
    (((Polynomial.monic_X_pow 2).sub_of_left (by compute_degree!)).pow _).ne_zero
  have hP₃ : P₃ ≠ 0 := ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero
  have hspec := spectrumMultiset_eq_of_charpoly_eq_mul_prod
    (tEdgeNbrCorona G₁ (completeBipartiteGraph (Fin p) (Fin q)))
    (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃)
    (fun i : Fin (Fintype.card V₁) ↦ tEdgeAdjBipartiteQuartic r₁ p q (G₁.adjEigenvalues i))
    (fun _ ↦ monic_tEdgeAdjBipartiteQuartic _ _ _ _)
    (fun _ ↦ natDegree_tEdgeAdjBipartiteQuartic _ _ _ _)
    (by simpa only [mul_assoc] using
      charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph hp hq hG₁ hle)
  refine ⟨?_, hspec.2⟩
  rw [hspec.1, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hP₁ hP₂) hP₃),
    Polynomial.roots_mul (mul_ne_zero hP₁ hP₂),
    show P₁.roots = Multiset.replicate (Fintype.card G₁.edgeSet * (p + q - 2)) (0 : ℝ) by
      dsimp [P₁]; rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton],
    roots_X_sq_sub_C_pow _ (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)),
    roots_X_add_two_pow]
  abel

/-- **Counterexample to literal Corollary 2.2 (`main__2_.tex:376`)**: for `G₁ = K₄`
(`n₁ = 4`, `m₁ = 6`, `r₁ = 3`, so `m₁ - n₁ = 2`) and `G₂ = K_{1,2}` (`p = 1`, `q = 2`), the
literal claimed eigenvalue `p * q = 2` is not a root of the adjacency characteristic polynomial of
`K₄ ⊟_T K_{1,2}` and does not lie in its adjacency spectrum. -/
theorem literal_cor2_2_false_completeGraph_four_one_two :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 ∧
      Fintype.card (completeGraph (Fin 4)).edgeSet - Fintype.card (Fin 4) = 2 ∧
      ((tEdgeNbrCorona (completeGraph (Fin 4))
        (completeBipartiteGraph (Fin 1) (Fin 2))).adjMatrix ℝ).charpoly.eval (2 : ℝ) ≠ 0 ∧
      (2 : ℝ) ∉ (tEdgeNbrCorona (completeGraph (Fin 4))
        (completeBipartiteGraph (Fin 1) (Fin 2))).spectrumMultiset := by
  have hK4_reg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by fin_cases v <;> decide
  have hm4 : Fintype.card (completeGraph (Fin 4)).edgeSet = 6 := by
    rw [← Fintype.card_congr (completeGraph (Fin 4)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
    decide
  have hdiff : Fintype.card (completeGraph (Fin 4)).edgeSet - Fintype.card (Fin 4) = 2 := by
    rw [hm4, Fintype.card_fin]
  have heval2 :
      ((tEdgeNbrCorona (completeGraph (Fin 4))
          (completeBipartiteGraph (Fin 1) (Fin 2))).adjMatrix ℝ).charpoly.eval (2 : ℝ) ≠ 0 := by
    rw [charpoly_adjMatrix_tEdgeNbrCorona_completeBipartiteGraph
      (G₁ := completeGraph (Fin 4)) (p := 1) (q := 2) (by omega) (by omega) hK4_reg
      (by rw [hm4, Fintype.card_fin]; norm_num)]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
    have hpre :
        (2 : ℝ) ^ (Fintype.card (completeGraph (Fin 4)).edgeSet * (1 + 2 - 2)) *
            ((2 : ℝ) ^ 2 - ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^
              (Fintype.card (completeGraph (Fin 4)).edgeSet - Fintype.card (Fin 4)) *
            ((2 : ℝ) + 2) ^
              (Fintype.card (completeGraph (Fin 4)).edgeSet - Fintype.card (Fin 4)) ≠ 0 := by
      rw [hm4, Fintype.card_fin]; norm_num
    refine mul_ne_zero hpre (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    rw [tEdgeAdjBipartiteQuartic_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Nat.cast_ofNat, Nat.cast_one]
    rcases adjEigenvalues_completeGraph (by omega : 2 ≤ 4) i with h | h <;> rw [h] <;> norm_num
  exact ⟨hK4_reg, hdiff, heval2,
    (SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero _ _).not.mpr heval2⟩

end Corollary2_2

/-! ### 4. Corollary 2.3: Cospectrality Inheritance and Non-Regularity -/

section Corollary2_3

private lemma card_edgeSet_eq_of_areCospectral {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) :
    Fintype.card G₁.edgeSet = Fintype.card G₂.edgeSet := by
  rw [← Fintype.card_congr G₁.edgeFinsetEquivEdgeSet, Fintype.card_coe,
    ← Fintype.card_congr G₂.edgeFinsetEquivEdgeSet, Fintype.card_coe]
  convert hcos.card_edgeFinset_eq

private lemma prod_eval_tEdgeAdjQuad_eq_of_areCospectral {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcos : G₁.AreCospectral G₂) (r₁ γ x : ℝ) :
    (∏ i : Fin (Fintype.card V₁), tEdgeAdjQuad r₁ γ (G₁.adjEigenvalues i) x) =
      ∏ i : Fin (Fintype.card V₂), tEdgeAdjQuad r₁ γ (G₂.adjEigenvalues i) x := by
  have hmap :
      Multiset.map (fun lam ↦ tEdgeAdjQuad r₁ γ lam x)
          (Multiset.map G₁.adjEigenvalues Finset.univ.val) =
        Multiset.map (fun lam ↦ tEdgeAdjQuad r₁ γ lam x)
          (Multiset.map G₂.adjEigenvalues Finset.univ.val) := by
    rw [← G₁.spectrumMultiset_eq_map_adjEigenvalues, ← G₂.spectrumMultiset_eq_map_adjEigenvalues,
      (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G₁ G₂).mp hcos]
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    congrArg Multiset.prod hmap

private lemma isEmpty_tEdgeNbrCorona_of_isEmpty {V₁ : Type*} (G₁ : SimpleGraph V₁)
    (V₂ : Type*) [IsEmpty V₁] :
    IsEmpty ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) := by
  have _ : IsEmpty G₁.edgeSet := ⟨fun ⟨e, _⟩ ↦ e.ind (fun a _ ↦ isEmptyElim a)⟩
  infer_instance

private lemma areCospectral_tEdgeNbrCorona_of_coronalAt_eq {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [Fintype F₁.edgeSet] [Fintype F₂.edgeSet]
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel (tEdgeNbrCorona F₁ H₁).Adj] [DecidableRel (tEdgeNbrCorona F₂ H₂).Adj]
    {r₁ r₂ : ℕ} (hF₁ : F₁.IsRegularOfDegree r₁) (hF₂ : F₂.IsRegularOfDegree r₂)
    (hF : F₁.AreCospectral F₂) (hH : H₁.AreCospectral H₂)
    (S : Set ℝ) (hS : S.Finite)
    (hx_cond : ∀ x ∉ S, x + 2 ≠ 0 ∧
      IsUnit (x • (1 : Matrix W₁ W₁ ℝ) - H₁.adjMatrix ℝ) ∧
      IsUnit (x • (1 : Matrix W₂ W₂ ℝ) - H₂.adjMatrix ℝ) ∧
      (H₁.adjMatrix ℝ).coronalAt x = (H₂.adjMatrix ℝ).coronalAt x) :
    (tEdgeNbrCorona F₁ H₁).AreCospectral (tEdgeNbrCorona F₂ H₂) := by
  rw [SimpleGraph.areCospectral_def]
  have hcardV := hF.card_eq; have hcardE := card_edgeSet_eq_of_areCospectral hF
  by_cases hV₁ : IsEmpty V₁
  · have hV₂ : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp (hcardV.symm.trans Fintype.card_eq_zero)
    have _ := isEmpty_tEdgeNbrCorona_of_isEmpty F₁ W₁
    have _ := isEmpty_tEdgeNbrCorona_of_isEmpty F₂ W₂
    rw [SimpleGraph.charpoly_adjMatrix_of_isEmpty, SimpleGraph.charpoly_adjMatrix_of_isEmpty]
  · have _ : Nonempty V₁ := not_isEmpty_iff.mp hV₁
    have hr := hF.regDegree_eq hF₁ hF₂; subst hr
    refine Polynomial.eq_of_eval_eq_outside_finite hS fun x hx ↦ ?_
    obtain ⟨hx2, hU₁, hU₂, hcor_eq⟩ := hx_cond x hx
    have hpow :
        (x + 2) ^ ((Fintype.card F₁.edgeSet : ℤ) - (Fintype.card V₁ : ℤ)) =
          (x + 2) ^ ((Fintype.card F₂.edgeSet : ℤ) - (Fintype.card V₂ : ℤ)) := by
      rw [hcardV, hcardE]
    have hprodH :
        (∏ j : Fin (Fintype.card W₁), (x - H₁.adjEigenvalues j) ^ Fintype.card F₁.edgeSet) =
          ∏ j : Fin (Fintype.card W₂), (x - H₂.adjEigenvalues j) ^ Fintype.card F₂.edgeSet := by
      have heval : (H₁.adjMatrix ℝ).charpoly.eval x = (H₂.adjMatrix ℝ).charpoly.eval x := by
        rw [(SimpleGraph.areCospectral_def H₁ H₂).mp hH]
      rw [eval_charpoly_eq_det_sub, eval_charpoly_eq_det_sub, H₁.det_sub_adjMatrix_eq_prod x,
        H₂.det_sub_adjMatrix_eq_prod x] at heval
      simpa only [Finset.prod_pow, hcardE] using congrArg (· ^ Fintype.card F₁.edgeSet) heval
    rw [charpoly_eval_adjMatrix_tEdgeNbrCorona H₁ hF₁ hx2 hU₁,
      charpoly_eval_adjMatrix_tEdgeNbrCorona H₂ hF₂ hx2 hU₂, hcor_eq, hpow, hprodH,
      prod_eval_tEdgeAdjQuad_eq_of_areCospectral hF r₁ _ x]

/-- **Corollary 2.3 (part (a), left)**: if `H₁` and `H₂` are `A`-cospectral regular graphs and `H`
is any finite simple graph, then `tEdgeNbrCorona H₁ H` and `tEdgeNbrCorona H₂ H` are
`A`-cospectral. -/
theorem areCospectral_tEdgeNbrCorona_left {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (H : SimpleGraph W)
    [Fintype H₁.edgeSet] [Fintype H₂.edgeSet] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel (tEdgeNbrCorona H₁ H).Adj] [DecidableRel (tEdgeNbrCorona H₂ H).Adj]
    {r₁ r₂ : ℕ} (hH₁ : H₁.IsRegularOfDegree r₁) (hH₂ : H₂.IsRegularOfDegree r₂)
    (hcos : H₁.AreCospectral H₂) :
    (tEdgeNbrCorona H₁ H).AreCospectral (tEdgeNbrCorona H₂ H) := by
  classical
  refine areCospectral_tEdgeNbrCorona_of_coronalAt_eq hH₁ hH₂ hcos (.refl H)
    ({-2} ∪ { x : ℝ | ¬ IsUnit (x • (1 : Matrix W W ℝ) - H.adjMatrix ℝ) })
    ((Set.finite_singleton _).union (Matrix.finite_not_isUnit_charmatrix_eval (H.adjMatrix ℝ)))
    fun x hx ↦ ?_
  have hU : IsUnit (x • (1 : Matrix W W ℝ) - H.adjMatrix ℝ) := by
    by_contra hnot; exact hx (Or.inr hnot)
  exact ⟨fun h0 ↦ hx (Or.inl (Set.mem_singleton_iff.mpr (by linarith))), hU, hU, rfl⟩

/-- **Corollary 2.3 (part (b))**: if `F₁, F₂` are `A`-cospectral regular graphs and `H₁, H₂` are
`A`-cospectral regular graphs, then `tEdgeNbrCorona F₁ H₁` and `tEdgeNbrCorona F₂ H₂` are
`A`-cospectral. -/
theorem areCospectral_tEdgeNbrCorona {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [Fintype F₁.edgeSet] [Fintype F₂.edgeSet]
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel (tEdgeNbrCorona F₁ H₁).Adj] [DecidableRel (tEdgeNbrCorona F₂ H₂).Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hF₁ : F₁.IsRegularOfDegree r₁) (hF₂ : F₂.IsRegularOfDegree r₂) (hF : F₁.AreCospectral F₂)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂) (hH : H₁.AreCospectral H₂) :
    (tEdgeNbrCorona F₁ H₁).AreCospectral (tEdgeNbrCorona F₂ H₂) := by
  have hcardW := hH.card_eq
  by_cases hW₁ : IsEmpty W₁
  · have hW₂ : IsEmpty W₂ := Fintype.card_eq_zero_iff.mp (hcardW.symm.trans Fintype.card_eq_zero)
    refine areCospectral_tEdgeNbrCorona_of_coronalAt_eq hF₁ hF₂ hF hH {-2}
      (Set.finite_singleton _) fun x hx ↦ ⟨fun h0 ↦ hx (Set.mem_singleton_iff.mpr (by linarith)),
      ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩,
      ⟨⟨1, 1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩,
      by simp [Matrix.coronalAt_def]⟩
  · have _ : Nonempty W₁ := not_isEmpty_iff.mp hW₁
    have hs := hH.regDegree_eq hH₁ hH₂; subst hs
    refine areCospectral_tEdgeNbrCorona_of_coronalAt_eq hF₁ hF₂ hF hH
      ({-2, (s₁ : ℝ)} ∪
        { x : ℝ | ¬ IsUnit (x • (1 : Matrix W₁ W₁ ℝ) - H₁.adjMatrix ℝ) } ∪
        { x : ℝ | ¬ IsUnit (x • (1 : Matrix W₂ W₂ ℝ) - H₂.adjMatrix ℝ) })
      ((((Set.finite_singleton _).union (Set.finite_singleton _)).union
        (Matrix.finite_not_isUnit_charmatrix_eval (H₁.adjMatrix ℝ))).union
        (Matrix.finite_not_isUnit_charmatrix_eval (H₂.adjMatrix ℝ)))
      fun x hx ↦ ?_
    have hxs : x ≠ (s₁ : ℝ) := fun h0 ↦ hx (Or.inl (Or.inl (by simp [h0])))
    have hU₁ : IsUnit (x • (1 : Matrix W₁ W₁ ℝ) - H₁.adjMatrix ℝ) := by
      by_contra hnot; exact hx (Or.inl (Or.inr hnot))
    have hU₂ : IsUnit (x • (1 : Matrix W₂ W₂ ℝ) - H₂.adjMatrix ℝ) := by
      by_contra hnot; exact hx (Or.inr hnot)
    exact ⟨fun h0 ↦ hx (Or.inl (Or.inl (Set.mem_insert_iff.mpr (Or.inl (by linarith))))),
      hU₁, hU₂, by rw [hH₁.coronalAt_adjMatrix hU₁ hxs, hH₂.coronalAt_adjMatrix hU₂ hxs, hcardW]⟩

/-- **Corollary 2.3 (part (a), right)**: if `H₁` and `H₂` are `A`-cospectral regular graphs and
`H` is regular, then `tEdgeNbrCorona H H₁` and `tEdgeNbrCorona H H₂` are `A`-cospectral. -/
theorem areCospectral_tEdgeNbrCorona_right {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W]
    (H : SimpleGraph W) {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    [Fintype H.edgeSet] [DecidableRel H.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel (tEdgeNbrCorona H H₁).Adj] [DecidableRel (tEdgeNbrCorona H H₂).Adj]
    {r r₁ r₂ : ℕ} (hH : H.IsRegularOfDegree r)
    (hH₁ : H₁.IsRegularOfDegree r₁) (hH₂ : H₂.IsRegularOfDegree r₂)
    (hcos : H₁.AreCospectral H₂) :
    (tEdgeNbrCorona H H₁).AreCospectral (tEdgeNbrCorona H H₂) :=
  areCospectral_tEdgeNbrCorona hH hH (.refl H) hH₁ hH₂ hcos

/-- **Non-regularity of `tEdgeNbrCorona`**: whenever `V₁` and `V₂` are nonempty and `G₁` is
`r₁`-regular with `1 ≤ r₁`, `tEdgeNbrCorona G₁ G₂` is not regular of any degree (showing Corollary
2.3 generates non-regular `A`-cospectral graphs). -/
theorem not_isRegular_tEdgeNbrCorona_of_regular {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] [DecidableEq V₁]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hr₁ : 1 ≤ r₁) :
    ¬ ∃ r, (tEdgeNbrCorona G₁ G₂).IsRegularOfDegree r := by
  classical
  rintro ⟨r, hr⟩
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
    (by rw [G₁.card_neighborFinset_eq_degree v₀, hG₁ v₀]; exact hr₁)
  let e₀ : G₁.edgeSet := ⟨s(v₀, w₀), G₁.mem_edgeSet.mpr ((G₁.mem_neighborFinset v₀ w₀).mp hw₀)⟩
  have hv := hr (Sum.inl (Sum.inl v₀)); have he := hr (Sum.inl (Sum.inr e₀))
  rw [degree_tEdgeNbrCorona_inl_inl_of_regular G₂ hG₁ v₀, hG₁ v₀] at hv
  rw [degree_tEdgeNbrCorona_inl_inr_of_regular G₂ hG₁ e₀] at he
  have hcard₂ : 1 ≤ Fintype.card V₂ := Fintype.card_pos
  nlinarith

/-- **Corollary 2.3 & non-regularity synthesis**: if `F₁` (`r₁`-regular, `1 ≤ r₁`) and `F₂`
(`r₂`-regular) are `A`-cospectral graphs on nonempty vertex sets and `H₁`, `H₂` are `A`-cospectral
regular graphs on nonempty vertex sets, then `tEdgeNbrCorona F₁ H₁` and `tEdgeNbrCorona F₂ H₂` are
`A`-cospectral and neither is regular of any degree. -/
theorem areCospectral_and_not_isRegular_tEdgeNbrCorona {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [Nonempty V₁] [Nonempty W₁]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    [Fintype F₁.edgeSet] [Fintype F₂.edgeSet]
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj] [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel (tEdgeNbrCorona F₁ H₁).Adj] [DecidableRel (tEdgeNbrCorona F₂ H₂).Adj]
    {r₁ r₂ s₁ s₂ : ℕ}
    (hF₁ : F₁.IsRegularOfDegree r₁) (hF₂ : F₂.IsRegularOfDegree r₂) (hr₁ : 1 ≤ r₁)
    (hF : F₁.AreCospectral F₂)
    (hH₁ : H₁.IsRegularOfDegree s₁) (hH₂ : H₂.IsRegularOfDegree s₂)
    (hH : H₁.AreCospectral H₂) :
    (tEdgeNbrCorona F₁ H₁).AreCospectral (tEdgeNbrCorona F₂ H₂) ∧
      (¬ ∃ r, (tEdgeNbrCorona F₁ H₁).IsRegularOfDegree r) ∧
      (¬ ∃ r, (tEdgeNbrCorona F₂ H₂).IsRegularOfDegree r) := by
  have _ : Nonempty V₂ := Fintype.card_pos_iff.mp (hF.card_eq ▸ Fintype.card_pos)
  have _ : Nonempty W₂ := Fintype.card_pos_iff.mp (hH.card_eq ▸ Fintype.card_pos)
  have hr : r₁ = r₂ := hF.regDegree_eq hF₁ hF₂
  refine ⟨areCospectral_tEdgeNbrCorona hF₁ hF₂ hF hH₁ hH₂ hH, ?_, ?_⟩
  · rintro ⟨r, hr'⟩
    refine not_isRegular_tEdgeNbrCorona_of_regular H₁ hF₁ hr₁ ⟨r, fun v ↦ ?_⟩
    convert hr' v
  · rintro ⟨r, hr'⟩
    refine not_isRegular_tEdgeNbrCorona_of_regular H₂ hF₂ (hr ▸ hr₁) ⟨r, fun v ↦ ?_⟩
    convert hr' v

/-- Non-degenerate witness instantiating `areCospectral_and_not_isRegular_tEdgeNbrCorona` on
`F₁ = C₄`, `F₂ = K_{2,2}`, and `H₁ = H₂ = K₂`. -/
theorem nonRegular_areCospectral_tEdgeNbrCorona_example :
    (tEdgeNbrCorona (cycleGraph 4) (completeGraph (Fin 2))).AreCospectral
        (tEdgeNbrCorona (completeBipartiteGraph (Fin 2) (Fin 2)) (completeGraph (Fin 2))) ∧
      (¬ ∃ r, (tEdgeNbrCorona (cycleGraph 4) (completeGraph (Fin 2))).IsRegularOfDegree r) ∧
      (¬ ∃ r, (tEdgeNbrCorona (completeBipartiteGraph (Fin 2)
        (Fin 2)) (completeGraph (Fin 2))).IsRegularOfDegree r) := by
  have hC4 : (cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hK22 : (completeBipartiteGraph (Fin 2) (Fin 2)).IsRegularOfDegree 2 := by
    rintro (v | v) <;> fin_cases v <;> decide
  have hK2 : (completeGraph (Fin 2)).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  have hF : (cycleGraph 4).AreCospectral (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    (hC4.areCospectral_iff_areLapCospectral hK22).mpr
      SimpleGraph.areLapCospectral_cycleGraph_four_completeBipartiteGraph_two_two
  exact areCospectral_and_not_isRegular_tEdgeNbrCorona hC4 hK22 (by omega) hF hK2 hK2
    (SimpleGraph.AreCospectral.refl (completeGraph (Fin 2)))

end Corollary2_3

end Papers.arxiv_2509_12342
