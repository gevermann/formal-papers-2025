module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Coordinate Descent Updates, Invariances, and Matrix Operators

This module proves the foundational structural properties of RCD and RPCD from Section 2 and
Section 3.3 of `arXiv:2505.23152`:

- Exact coordinate minimization (`cdStep_argmin_unique`, Algorithm 1 and Remark in Section 2.2).
- Equivalence between one epoch of sequential coordinate descent along a permutation $p$ and
  multiplication by $T_{A, p}^{\mathrm{RPCD}}$ (`rpcdEpochStep_eq_mulVec`, `eq:rpcdmatrix`).
- Diagonal scaling and sign-flip invariance of RCD and RPCD trajectories and expected squared norms
  (`cdStep_diag_conj`, `rcdExpNormSq_hadamard_signFlip`, `rpcdExpNormSq_hadamard_signFlip`).
- Quadratic expectation identities (`rcdExpQuad_eq`, `rpcdExpQuad_eq`, `rcdExpNormSq_eq_dotProduct`,
  `rpcdExpNormSq_eq_dotProduct`, `eq:Theta`, `eq:Theta2`).
- Explicit closed form of $\mathcal{M}_A^{\mathrm{RCD}}(X)$ under unit diagonals
  (`rcdOp_eq_of_isUnitDiag`, `rcdOp_one_eq_of_isUnitDiag`).
- Kronecker-product vectorization (`vec_rcdOp_eq`, `vec_rpcdOp_eq`).
- Positive-semidefiniteness preservation and quadratic-value norm equivalence
  (`quadObj_bounds_of_isUnitDiag`, Remark in Section 3.3).

## Source correspondence

Formalizes Section 2.2 (`sec2.tex:64-169`, `alg:cd`, `eq:rcdmatrix`, `eq:rpcdmatrix`), Section 2.3
(`sec2.tex:170-222`, `eq:Theta`, `eq:Theta2`), and the function-value equivalence remark in
Section 3.3 (`sec3.tex:126-133`) of `arXiv:2505.23152`.

## Formalization Notes

None.
-/

open scoped Matrix Kronecker InnerProductSpace BigOperators

namespace Papers.arxiv_2505_23152

public section

variable {n : ℕ}

/-! ### Exact coordinate minimization (Algorithm 1 & Section 2.2 Remark) -/

theorem cdStep_apply (A : Matrix (Fin n) (Fin n) ℝ) (i r : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (cdStep A i x) r = if r = i then x i - (A i i)⁻¹ * (A *ᵥ WithLp.ofLp x) i else x r := by
  rw [cdStep_def]
  change (rcdStepMatrix A i *ᵥ WithLp.ofLp x) r = _
  rw [Matrix.mulVec, dotProduct]
  simp only [rcdStepMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ c : Fin n, (if r = c then (1 : ℝ) else 0) * x c = x r := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [Ne.symm hcr]
    · intro h; exact (h (Finset.mem_univ r)).elim
  rw [h1]
  by_cases hr : r = i
  · subst hr
    simp only [↓reduceIte, mul_assoc, ← Finset.mul_sum]
    rfl
  · simp [hr]

/-- Exact coordinate minimization: for a positive-definite Hessian $A$, updating coordinate $i$ to
`(cdStep A i x) i` strictly uniquely minimizes $t \mapsto f(x_1, \dots, t, \dots, x_n)$. -/
theorem cdStep_argmin_unique {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)
    quadObj A (cdStep A i x) ≤ quadObj A y ∧
      (quadObj A y = quadObj A (cdStep A i x) ↔ t = (cdStep A i x) i) := by
  intro y
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hAii : 0 < A i i := hA.diag_pos
  have hdiff_vec : ∀ r : Fin n, y r - (cdStep A i x) r =
      if r = i then t - (cdStep A i x) i else 0 := by
    intro r
    by_cases hr : r = i
    · subst hr; simp [y]
    · simp [y, hr, cdStep_apply]
  have hgrad_i : (A *ᵥ WithLp.ofLp (cdStep A i x)) i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    have hsplit : ∀ c : Fin n, A i c * (cdStep A i x) c =
        A i c * x c - (if c = i then A i i * ((A i i)⁻¹ * (A *ᵥ WithLp.ofLp x) i) else 0) := by
      intro c
      rw [cdStep_apply]
      by_cases hc : c = i
      · subst hc; simp [mul_sub]
      · simp [hc]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum2 : ∑ c : Fin n, (if c = i then A i i * ((A i i)⁻¹ * (A *ᵥ WithLp.ofLp x) i) else 0) =
        (A *ᵥ WithLp.ofLp x) i := by
      rw [Finset.sum_eq_single i]
      · simp [mul_inv_cancel_left₀ hAii.ne']
      · intro c _ hci; simp [hci]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsum2]
    change (A *ᵥ WithLp.ofLp x) i - (A *ᵥ WithLp.ofLp x) i = 0
    ring
  have hquad_diff : quadObj A y - quadObj A (cdStep A i x) =
      (1 / 2 : ℝ) * A i i * (t - (cdStep A i x) i) ^ 2 := by
    rw [quadObj_eq_dotProduct, quadObj_eq_dotProduct]
    set u : Fin n → ℝ := WithLp.ofLp (cdStep A i x)
    set δ : Fin n → ℝ := WithLp.ofLp y - u
    have hy_eq : WithLp.ofLp y = u + δ := by ext r; simp [δ]
    have hδ : ∀ r, δ r = if r = i then t - (cdStep A i x) i else 0 := fun r ↦ hdiff_vec r
    have hcross : δ ⬝ᵥ (A *ᵥ u) = 0 := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [hδ, u, hgrad_i]
      · intro r _ hri; simp [hδ, hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hcross' : u ⬝ᵥ (A *ᵥ δ) = 0 := by
      calc u ⬝ᵥ (A *ᵥ δ) = u ⬝ᵥ (Aᵀ *ᵥ δ) := by rw [hAT]
        _ = (u ᵥ* Aᵀ) ⬝ᵥ δ := Matrix.dotProduct_mulVec u Aᵀ δ
        _ = (A *ᵥ u) ⬝ᵥ δ := by rw [Matrix.vecMul_transpose]
        _ = δ ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _
        _ = 0 := hcross
    have hδAδ : δ ⬝ᵥ (A *ᵥ δ) = A i i * (t - (cdStep A i x) i) ^ 2 := by
      rw [dotProduct, Finset.sum_eq_single i]
      · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
        · simp [hδ, sq]; ring
        · intro c _ hci; simp [hδ, hci]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro r _ hri; simp [hδ, hri]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hy_eq, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hcross, hcross', hδAδ]
    ring
  constructor
  · have hnn : 0 ≤ (1 / 2 : ℝ) * A i i * (t - (cdStep A i x) i) ^ 2 := by positivity
    linarith
  · constructor
    · intro heq
      have h0 : (1 / 2 : ℝ) * A i i * (t - (cdStep A i x) i) ^ 2 = 0 := by linarith
      have hsq : (t - (cdStep A i x) i) ^ 2 = 0 := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) * A i i := by positivity
        nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro ht
      rw [ht, sub_self, zero_pow two_ne_zero, mul_zero] at hquad_diff
      linarith

/-! ### Sequential RPCD epoch equals the matrix formula `eq:rpcdmatrix` -/

/-- One epoch of sequential coordinate descent in order $p(0), \dots, p(n-1)$ equals applying
$T_{A, p}^{\mathrm{RPCD}} = I - P \Gamma_P^{-1} P^\top A$. -/
theorem rpcdEpochStep_eq_mulVec {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (p : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    rpcdEpochStep A p x = (rpcdEpochMatrix A p).toEuclideanLin x := by
  have hinv : ∀ k : ℕ, (hk : k ≤ n) →
      let y := Fin.foldl k (fun acc (ℓ : Fin k) ↦ cdStep A (p ⟨ℓ.val, by omega⟩) acc) x
      (∀ r : Fin n, k ≤ r.val → y (p r) = x (p r)) ∧
      (∀ r : Fin n, r.val < k →
        (∑ j : Fin n, if j ≤ r then A (p r) (p j) * y (p j) else 0) +
        (∑ j : Fin n, if r < j then A (p r) (p j) * x (p j) else 0) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Fin.foldl_zero]
      exact ⟨fun _ _ ↦ trivial, fun r hr ↦ (Nat.not_lt_zero _ hr).elim⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hunch, heq⟩ := ih hk'
      let yk := Fin.foldl k (fun acc (ℓ : Fin k) ↦ cdStep A (p ⟨ℓ.val, by omega⟩) acc) x
      let idx : Fin n := ⟨k, hk⟩
      have hstep : Fin.foldl (k + 1) (fun acc (ℓ : Fin (k + 1)) ↦
          cdStep A (p ⟨ℓ.val, by omega⟩) acc) x = cdStep A (p idx) yk := by
        rw [Fin.foldl_succ_last]
        rfl
      rw [hstep]
      constructor
      · intro r hr
        have hne : p r ≠ p idx := fun h ↦ by
          have : r.val = k := congr_arg Fin.val (p.injective h)
          omega
        rw [cdStep_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        exact hunch r (by omega)
      · intro r hr
        by_cases hrk : r.val < k
        · have hne_lt : ∀ j : Fin n, j ≤ r → p j ≠ p idx := fun j hj h ↦ by
            have : j.val = k := congr_arg Fin.val (p.injective h)
            have : j.val ≤ r.val := hj
            omega
          have hsum_eq :
              (∑ j : Fin n, if j ≤ r then A (p r) (p j) * (cdStep A (p idx) yk) (p j) else 0) =
              (∑ j : Fin n, if j ≤ r then A (p r) (p j) * yk (p j) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · rw [cdStep_apply, ite_eq_right_iff.mpr fun h ↦ (hne_lt j hj h).elim]
            · rfl
          rw [hsum_eq]
          exact heq r hrk
        · have hreq : r = idx := Fin.ext (by dsimp [idx]; omega)
          subst hreq
          have hgrad : (A *ᵥ WithLp.ofLp (cdStep A (p idx) yk)) (p idx) = 0 := by
            rw [Matrix.mulVec, dotProduct]
            have hsplit : ∀ c : Fin n, A (p idx) c * (cdStep A (p idx) yk) c =
                A (p idx) c * yk c -
                  if c = p idx then
                    A (p idx) (p idx) * ((A (p idx) (p idx))⁻¹ * (A *ᵥ WithLp.ofLp yk) (p idx))
                  else 0 := by
              intro c
              rw [cdStep_apply]
              by_cases hc : c = p idx
              · subst hc; simp [mul_sub]
              · simp [hc]
            simp_rw [hsplit, Finset.sum_sub_distrib]
            have hsum2 : ∑ c : Fin n, (if c = p idx then
                A (p idx) (p idx) * ((A (p idx) (p idx))⁻¹ * (A *ᵥ WithLp.ofLp yk) (p idx))
                else 0) = (A *ᵥ WithLp.ofLp yk) (p idx) := by
              rw [Finset.sum_eq_single (p idx)]
              · simp [mul_inv_cancel_left₀ (hdiag (p idx))]
              · intro c _ hci; simp [hci]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hsum2]
            change (A *ᵥ WithLp.ofLp yk) (p idx) - (A *ᵥ WithLp.ofLp yk) (p idx) = 0
            ring
          have hreindex : (A *ᵥ WithLp.ofLp (cdStep A (p idx) yk)) (p idx) =
              ∑ j : Fin n, A (p idx) (p j) * (cdStep A (p idx) yk) (p j) := by
            rw [Matrix.mulVec, dotProduct]
            exact (Equiv.sum_comp p (fun c ↦ A (p idx) c * (cdStep A (p idx) yk) c)).symm
          rw [hreindex] at hgrad
          calc (∑ j : Fin n, if j ≤ idx then A (p idx) (p j) * (cdStep A (p idx) yk) (p j) else 0) +
                (∑ j : Fin n, if idx < j then A (p idx) (p j) * x (p j) else 0)
              = ∑ j : Fin n, A (p idx) (p j) * (cdStep A (p idx) yk) (p j) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hj : j ≤ idx
                · have hnot : ¬ (idx < j) := not_lt.mpr hj
                  simp [hj, hnot]
                · have hgt : idx < j := lt_of_not_ge hj
                  have hne : p j ≠ p idx := fun h ↦ ne_of_gt hgt (p.injective h)
                  have hval : (cdStep A (p idx) yk) (p j) = x (p j) := by
                    rw [cdStep_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
                    exact hunch j (Nat.le_of_lt hgt)
                  simp [hj, hgt, hval]
            _ = 0 := hgrad
  have hfull := (hinv n le_rfl).2
  set y : EuclideanSpace ℝ (Fin n) := rpcdEpochStep A p x
  have hy_eq : y = Fin.foldl n (fun acc (ℓ : Fin n) ↦ cdStep A (p ℓ) acc) x :=
    rpcdEpochStep_def A p x
  have hmat_eq : gammaMatrix A p *ᵥ ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp y) =
      (gammaMatrix A p - (rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) *ᵥ
        ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp x) := by
    ext r
    have hr := hfull r r.isLt
    rw [← hy_eq] at hr
    have hPy : ∀ j : Fin n, ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp y) j = y (p j) := by
      intro j
      rw [rpcdPermMatrix_transpose, Matrix.permMatrix_mulVec]
      rfl
    have hPx : ∀ j : Fin n, ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp x) j = x (p j) := by
      intro j
      rw [rpcdPermMatrix_transpose, Matrix.permMatrix_mulVec]
      rfl
    change ∑ j : Fin n, gammaMatrix A p r j * ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp y) j =
      ∑ j : Fin n, (gammaMatrix A p - (rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) r j *
        ((rpcdPermMatrix p)ᵀ *ᵥ WithLp.ofLp x) j
    simp_rw [hPy, hPx, Matrix.sub_apply, gammaMatrix_apply, rpcdPermMatrix_transpose_mul_mul]
    have h1 : ∑ j : Fin n, (if j ≤ r then A (p r) (p j) else 0) * y (p j) =
        ∑ j : Fin n, if j ≤ r then A (p r) (p j) * y (p j) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    have h2 : ∑ j : Fin n, ((if j ≤ r then A (p r) (p j) else 0) - A (p r) (p j)) * x (p j) =
        - ∑ j : Fin n, if r < j then A (p r) (p j) * x (p j) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ≤ r
      · have hnot : ¬ (r < j) := not_lt.mpr hj
        simp [hj, hnot]
      · have hgt : r < j := lt_of_not_ge hj
        simp [hj, hgt]
    rw [h1, h2]
    linarith
  have hunit : IsUnit (gammaMatrix A p) := isUnit_gammaMatrix_of_diag_ne_zero hdiag p
  have hlinv : (gammaMatrix A p)⁻¹ * gammaMatrix A p = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  have hsolve : WithLp.ofLp y = rpcdEpochMatrix A p *ᵥ WithLp.ofLp x := by
    have h1 := congr_arg (fun v ↦ rpcdPermMatrix p *ᵥ ((gammaMatrix A p)⁻¹ *ᵥ v)) hmat_eq
    simp only [Matrix.mulVec_mulVec] at h1
    have hlhs : rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * gammaMatrix A p * (rpcdPermMatrix p)ᵀ =
        1 := by
      rw [Matrix.mul_assoc (rpcdPermMatrix p), hlinv, Matrix.mul_one, rpcdPermMatrix_mul_transpose]
    have hrhs : rpcdPermMatrix p * (gammaMatrix A p)⁻¹ *
        (gammaMatrix A p - (rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) * (rpcdPermMatrix p)ᵀ =
        rpcdEpochMatrix A p := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (rpcdPermMatrix p), hlinv,
        Matrix.mul_one, rpcdPermMatrix_mul_transpose]
      rw [rpcdEpochMatrix_def]
      congr 1
      calc rpcdPermMatrix p * (gammaMatrix A p)⁻¹ *
            ((rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) * (rpcdPermMatrix p)ᵀ
          = rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * A *
              (rpcdPermMatrix p * (rpcdPermMatrix p)ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * (rpcdPermMatrix p)ᵀ * A := by
            rw [rpcdPermMatrix_mul_transpose, Matrix.mul_one]
    have h1' : (rpcdPermMatrix p * (gammaMatrix A p)⁻¹ * gammaMatrix A p *
        (rpcdPermMatrix p)ᵀ) *ᵥ WithLp.ofLp y =
        (rpcdPermMatrix p * (gammaMatrix A p)⁻¹ *
          (gammaMatrix A p - (rpcdPermMatrix p)ᵀ * A * rpcdPermMatrix p) *
          (rpcdPermMatrix p)ᵀ) *ᵥ WithLp.ofLp x := by
      simpa only [Matrix.mul_assoc] using h1
    rw [hlhs, Matrix.one_mulVec, hrhs] at h1'
    exact h1'
  apply WithLp.ofLp_injective 2
  exact hsolve

/-! ### Diagonal scaling and sign-flip invariance (Section 2.2) -/

theorem rcdStepMatrix_diag_conj (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ}
    (hd : ∀ j, d j ≠ 0) (i : Fin n) :
    rcdStepMatrix (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹)) i *
      Matrix.diagonal d =
    Matrix.diagonal d * rcdStepMatrix A i := by
  ext r c
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, rcdStepMatrix_apply]
  by_cases hr : r = i
  · subst hr
    have hdi : d r ≠ 0 := hd r
    have hdc : d c ≠ 0 := hd c
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      by_cases hA : A r r = 0
      · simp [hA]
      · field_simp [hdi, hA]
    · simp only [hrc, ↓reduceIte, zero_sub]
      by_cases hA : A r r = 0
      · simp [hA]
      · field_simp [hdi, hdc, hA]
  · by_cases hrc : r = c
    · subst hrc; simp [hr]
    · simp [hr, hrc]

theorem cdStep_diag_conj (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    cdStep (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹)) i
      ((Matrix.diagonal d).toEuclideanLin x) =
    (Matrix.diagonal d).toEuclideanLin (cdStep A i x) := by
  rw [cdStep_def, cdStep_def]
  apply WithLp.ofLp_injective 2
  change rcdStepMatrix _ i *ᵥ (Matrix.diagonal d *ᵥ WithLp.ofLp x) =
    Matrix.diagonal d *ᵥ (rcdStepMatrix A i *ᵥ WithLp.ofLp x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, rcdStepMatrix_diag_conj A hd i]

theorem rcdIterate_diag_conj (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ} (ω : Fin T → Fin n) :
    rcdIterate (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹))
      ((Matrix.diagonal d).toEuclideanLin x₀) ω =
    (Matrix.diagonal d).toEuclideanLin (rcdIterate A x₀ ω) := by
  induction T with
  | zero => simp [rcdIterate_zero]
  | succ T ih =>
    simp only [rcdIterate_succ]
    rw [ih (ω ∘ Fin.castSucc), cdStep_diag_conj A hd]

theorem rpcdEpochStep_diag_conj (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0)
    (p : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    rpcdEpochStep (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹)) p
      ((Matrix.diagonal d).toEuclideanLin x) =
    (Matrix.diagonal d).toEuclideanLin (rpcdEpochStep A p x) := by
  rw [rpcdEpochStep_def, rpcdEpochStep_def]
  have hfold : ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun acc (ℓ : Fin k) ↦
        cdStep (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹))
          (p ⟨ℓ.val, by omega⟩) acc) ((Matrix.diagonal d).toEuclideanLin x) =
      (Matrix.diagonal d).toEuclideanLin (Fin.foldl k (fun acc (ℓ : Fin k) ↦
        cdStep A (p ⟨ℓ.val, by omega⟩) acc) x) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc]
      rw [ih (Nat.le_of_succ_le hk)]
      exact cdStep_diag_conj A hd _ _
  exact hfold n le_rfl

theorem rpcdIterate_diag_conj (A : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) {K : ℕ} (ω : Fin K → Equiv.Perm (Fin n)) :
    rpcdIterate (Matrix.diagonal (fun j ↦ (d j)⁻¹) * A * Matrix.diagonal (fun j ↦ (d j)⁻¹))
      ((Matrix.diagonal d).toEuclideanLin x₀) ω =
    (Matrix.diagonal d).toEuclideanLin (rpcdIterate A x₀ ω) := by
  induction K with
  | zero => simp [rpcdIterate_zero]
  | succ K ih =>
    simp only [rpcdIterate_succ]
    rw [ih (ω ∘ Fin.castSucc), rpcdEpochStep_diag_conj A hd]

theorem norm_diagonal_signVec {v : Fin n → ℝ} (hv : IsSignVec v)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.diagonal v).toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖(Matrix.diagonal v).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((Matrix.diagonal v).toEuclideanLin x) i = v i * x i := by
      change (Matrix.diagonal v *ᵥ WithLp.ofLp x) i = v i * x i
      simp [Matrix.mulVec_diagonal]
    rw [hi, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hvsq : v i ^ 2 = 1 := by rw [sq, hv.sq_eq_one i]
    rw [hvsq, one_mul]
  nlinarith [norm_nonneg ((Matrix.diagonal v).toEuclideanLin x), norm_nonneg x]

/-- Sign-flip invariance of RCD expected squared norm: applying a sign-flip transformation
$A \mapsto A \odot v v^\top$ ($v \in \{\pm 1\}^n$) preserves $\mathbb{E}[\|x_T\|^2]$ under the
isometric initialization map $x_0 \mapsto \mathrm{diag}(v) x_0$. -/
theorem rcdExpNormSq_hadamard_signFlip (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : IsSignVec v) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    rcdExpNormSq (A ⊙ signFlipMat v) x₀ T =
      rcdExpNormSq A ((Matrix.diagonal v).toEuclideanLin x₀) T := by
  have hinv_eq : (fun j ↦ (v j)⁻¹) = v := by
    ext j
    exact (eq_inv_of_mul_eq_one_left (hv.sq_eq_one j)).symm
  have hAeq : A ⊙ signFlipMat v =
      Matrix.diagonal (fun j ↦ (v j)⁻¹) * A * Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
    rw [hinv_eq, hadamard_signFlipMat_eq_conj]
  have hx0 : (Matrix.diagonal v).toEuclideanLin ((Matrix.diagonal v).toEuclideanLin x₀) = x₀ := by
    apply WithLp.ofLp_injective 2
    change Matrix.diagonal v *ᵥ (Matrix.diagonal v *ᵥ WithLp.ofLp x₀) = WithLp.ofLp x₀
    ext i
    simp [Matrix.mulVec_diagonal, ← mul_assoc, hv.sq_eq_one i]
  rw [rcdExpNormSq_def, rcdExpNormSq_def, unifExpect_def, unifExpect_def]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  conv_lhs => rw [hAeq, ← hx0, rcdIterate_diag_conj A hv.ne_zero, norm_diagonal_signVec hv]

/-- Sign-flip invariance of RPCD expected squared norm. -/
theorem rpcdExpNormSq_hadamard_signFlip (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : IsSignVec v) (x₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    rpcdExpNormSq (A ⊙ signFlipMat v) x₀ K =
      rpcdExpNormSq A ((Matrix.diagonal v).toEuclideanLin x₀) K := by
  have hinv_eq : (fun j ↦ (v j)⁻¹) = v := by
    ext j
    exact (eq_inv_of_mul_eq_one_left (hv.sq_eq_one j)).symm
  have hAeq : A ⊙ signFlipMat v =
      Matrix.diagonal (fun j ↦ (v j)⁻¹) * A * Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
    rw [hinv_eq, hadamard_signFlipMat_eq_conj]
  have hx0 : (Matrix.diagonal v).toEuclideanLin ((Matrix.diagonal v).toEuclideanLin x₀) = x₀ := by
    apply WithLp.ofLp_injective 2
    change Matrix.diagonal v *ᵥ (Matrix.diagonal v *ᵥ WithLp.ofLp x₀) = WithLp.ofLp x₀
    ext i
    simp [Matrix.mulVec_diagonal, ← mul_assoc, hv.sq_eq_one i]
  rw [rpcdExpNormSq_def, rpcdExpNormSq_def, unifExpect_def, unifExpect_def]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  conv_lhs => rw [hAeq, ← hx0, rpcdIterate_diag_conj A hv.ne_zero, norm_diagonal_signVec hv]

/-! ### Quadratic expectation identities (`eq:Theta`, `eq:Theta2`) -/

private theorem quadObj_toEuclideanLin (M Θ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadObj Θ (M.toEuclideanLin x) = quadObj (Mᵀ * Θ * M) x := by
  rw [quadObj_eq_dotProduct, quadObj_eq_dotProduct]
  congr 1
  set v : Fin n → ℝ := WithLp.ofLp x
  change (M *ᵥ v) ⬝ᵥ (Θ *ᵥ (M *ᵥ v)) = v ⬝ᵥ ((Mᵀ * Θ * M) *ᵥ v)
  calc (M *ᵥ v) ⬝ᵥ (Θ *ᵥ (M *ᵥ v))
      = (v ᵥ* Mᵀ) ⬝ᵥ (Θ *ᵥ (M *ᵥ v)) := by rw [Matrix.vecMul_transpose]
    _ = ((v ᵥ* Mᵀ) ᵥ* Θ) ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = (v ᵥ* (Mᵀ * Θ)) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.vecMul_vecMul]
    _ = ((v ᵥ* (Mᵀ * Θ)) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (v ᵥ* (Mᵀ * Θ * M)) ⬝ᵥ v := by rw [Matrix.vecMul_vecMul]
    _ = v ⬝ᵥ ((Mᵀ * Θ * M) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm

private theorem fin_snoc_sum_equiv {α : Type*} [Fintype α] (k : ℕ) (f : (Fin (k + 1) → α) → ℝ) :
    ∑ ω : Fin (k + 1) → α, f ω =
      ∑ ω' : Fin k → α, ∑ a : α, f (Fin.snoc ω' a) := by
  let e : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (ω ∘ Fin.castSucc, ω (Fin.last k))
      left_inv := fun ⟨ω', a⟩ ↦ by
        ext
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun ω ↦ by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc] }
  exact (Equiv.sum_comp e f).symm.trans (Fintype.sum_prod_type _)

/-- Quadratic convergence measure identity for RCD (`eq:Theta2`):
$\mathbb{E}[\frac{1}{2} x_T^\top \Theta x_T] =
\frac{1}{2} x_0^\top (\mathcal{M}_A^{\mathrm{RCD}})^T(\Theta) x_0$. -/
theorem rcdExpQuad_eq [NeZero n] (A Θ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    rcdExpQuad A Θ x₀ T = quadObj ((rcdOp A ^ T) Θ) x₀ := by
  induction T generalizing Θ with
  | zero =>
    rw [rcdExpQuad_def, pow_zero, one_apply_eq_self]
    simp only [rcdIterate_zero]
    exact unifExpect_const _
  | succ T ih =>
    rw [rcdExpQuad_def, unifExpect_def, fin_snoc_sum_equiv]
    have hcard : (Fintype.card (Fin (T + 1) → Fin n) : ℝ) =
        (Fintype.card (Fin T → Fin n) : ℝ) * (n : ℝ) := by
      simp [pow_succ]
    rw [hcard, mul_inv, mul_assoc, Finset.mul_sum]
    have hinner : ∀ ω' : Fin T → Fin n,
        (n : ℝ)⁻¹ * ∑ a : Fin n, quadObj Θ (rcdIterate A x₀ (Fin.snoc ω' a)) =
          quadObj (rcdOp A Θ) (rcdIterate A x₀ ω') := by
      intro ω'
      have hsnoc : ∀ a : Fin n,
          rcdIterate A x₀ (Fin.snoc ω' a) = cdStep A a (rcdIterate A x₀ ω') := by
        intro a
        rw [rcdIterate_succ, Fin.snoc_last]
        have hcomp : Fin.snoc ω' a ∘ Fin.castSucc = ω' := by
          ext j; simp [Fin.snoc_castSucc]
        rw [hcomp]
      simp_rw [hsnoc, cdStep_def, quadObj_toEuclideanLin, quadObj_eq_dotProduct]
      rw [rcdOp_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    have hprev := ih (rcdOp A Θ)
    rw [rcdExpQuad_def, unifExpect_def] at hprev
    rw [hprev, ← mul_apply_eq_comp, ← pow_succ]

/-- Quadratic convergence measure identity for RPCD (`eq:Theta2`):
$\mathbb{E}[\frac{1}{2} x_K^\top \Theta x_K] =
\frac{1}{2} x_0^\top (\mathcal{M}_A^{\mathrm{RPCD}})^K(\Theta) x_0$. -/
theorem rpcdExpQuad_eq {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (Θ : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    rpcdExpQuad A Θ x₀ K = quadObj ((rpcdOp A ^ K) Θ) x₀ := by
  induction K generalizing Θ with
  | zero =>
    rw [rpcdExpQuad_def, pow_zero, one_apply_eq_self]
    simp only [rpcdIterate_zero]
    exact unifExpect_const _
  | succ K ih =>
    rw [rpcdExpQuad_def, unifExpect_def, fin_snoc_sum_equiv]
    have hcard : (Fintype.card (Fin (K + 1) → Equiv.Perm (Fin n)) : ℝ) =
        (Fintype.card (Fin K → Equiv.Perm (Fin n)) : ℝ) * (Nat.factorial n : ℝ) := by
      simp [Fintype.card_perm, pow_succ]
    rw [hcard, mul_inv, mul_assoc, Finset.mul_sum]
    have hinner : ∀ ω' : Fin K → Equiv.Perm (Fin n),
        (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n),
          quadObj Θ (rpcdIterate A x₀ (Fin.snoc ω' p)) =
        quadObj (rpcdOp A Θ) (rpcdIterate A x₀ ω') := by
      intro ω'
      have hsnoc : ∀ p : Equiv.Perm (Fin n),
          rpcdIterate A x₀ (Fin.snoc ω' p) =
            (rpcdEpochMatrix A p).toEuclideanLin (rpcdIterate A x₀ ω') := by
        intro p
        rw [rpcdIterate_succ, Fin.snoc_last]
        have hcomp : Fin.snoc ω' p ∘ Fin.castSucc = ω' := by
          ext j; simp [Fin.snoc_castSucc]
        rw [hcomp, rpcdEpochStep_eq_mulVec hdiag]
      simp_rw [hsnoc, quadObj_toEuclideanLin, quadObj_eq_dotProduct]
      rw [rpcdOp_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum, ← Finset.mul_sum]
      ring
    simp_rw [hinner]
    have hprev := ih (rpcdOp A Θ)
    rw [rpcdExpQuad_def, unifExpect_def] at hprev
    rw [hprev, ← mul_apply_eq_comp, ← pow_succ]

/-- Expected squared Euclidean norm identity for RCD:
$\mathbb{E}[\|x_T\|^2] = x_0^\top (\mathcal{M}_A^{\mathrm{RCD}})^T(I) x_0$. -/
theorem rcdExpNormSq_eq_dotProduct [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    rcdExpNormSq A x₀ T = WithLp.ofLp x₀ ⬝ᵥ ((rcdOp A ^ T) 1 *ᵥ WithLp.ofLp x₀) := by
  have hq := rcdExpQuad_eq A 1 x₀ T
  rw [quadObj_eq_dotProduct] at hq
  have hrel : rcdExpNormSq A x₀ T = 2 * rcdExpQuad A 1 x₀ T := by
    rw [rcdExpNormSq_def, rcdExpQuad_def, unifExpect_def, unifExpect_def]
    have hterm : ∀ ω : Fin T → Fin n,
        ‖rcdIterate A x₀ ω‖ ^ 2 = 2 * quadObj 1 (rcdIterate A x₀ ω) := by
      intro ω
      rw [quadObj_eq_dotProduct, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Real.norm_eq_abs, sq_abs]
      simp only [sq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hrel, hq]
  ring

/-- Expected squared Euclidean norm identity for RPCD:
$\mathbb{E}[\|x_K\|^2] = x_0^\top (\mathcal{M}_A^{\mathrm{RPCD}})^K(I) x_0$. -/
theorem rpcdExpNormSq_eq_dotProduct {A : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, A i i ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    rpcdExpNormSq A x₀ K = WithLp.ofLp x₀ ⬝ᵥ ((rpcdOp A ^ K) 1 *ᵥ WithLp.ofLp x₀) := by
  have hq := rpcdExpQuad_eq hdiag 1 x₀ K
  rw [quadObj_eq_dotProduct] at hq
  have hrel : rpcdExpNormSq A x₀ K = 2 * rpcdExpQuad A 1 x₀ K := by
    rw [rpcdExpNormSq_def, rpcdExpQuad_def, unifExpect_def, unifExpect_def]
    have hterm : ∀ ω : Fin K → Equiv.Perm (Fin n),
        ‖rpcdIterate A x₀ ω‖ ^ 2 = 2 * quadObj 1 (rpcdIterate A x₀ ω) := by
      intro ω
      rw [quadObj_eq_dotProduct, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Real.norm_eq_abs, sq_abs]
      simp only [sq]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hrel, hq]
  ring

/-! ### Explicit formula for $\mathcal{M}_A^{\mathrm{RCD}}(X)$ (Section 2.3) -/

/-- Explicit expansion of $\mathcal{M}_A^{\mathrm{RCD}}(X)$ under unit diagonals
(`sec2.tex:191-194`):
$\mathcal{M}_A^{\mathrm{RCD}}(X) =
(I - \frac{A}{n})^\top X (I - \frac{A}{n}) + \frac{1}{n^2} A^\top (n \mathrm{diag}(X) - X) A$. -/
theorem rcdOp_eq_of_isUnitDiag [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    rcdOp A X =
      (1 - (n : ℝ)⁻¹ • A)ᵀ * X * (1 - (n : ℝ)⁻¹ • A) +
      ((n : ℝ) ^ 2)⁻¹ • (Aᵀ * ((n : ℝ) • diagPart X - X) * A) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [rcdOp_apply]
  have hterm : ∀ i : Fin n, (rcdStepMatrix A i)ᵀ * X * rcdStepMatrix A i =
      X - Aᵀ * unitMat i * X - X * unitMat i * A +
        Aᵀ * (unitMat i * X * unitMat i) * A := by
    intro i
    rw [rcdStepMatrix_of_isUnitDiag hA i, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, unitMat_transpose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum1 : ∑ _i : Fin n, X = (n : ℝ) • X := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hsum2 : ∑ i : Fin n, Aᵀ * unitMat i * X = Aᵀ * X := by
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_unitMat, Matrix.mul_one]
  have hsum3 : ∑ i : Fin n, X * unitMat i * A = X * A := by
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_unitMat, Matrix.mul_one]
  have hsum_diag : ∑ i : Fin n, unitMat i * X * unitMat i = diagPart X := by
    ext r c
    simp only [Matrix.sum_apply, diagPart_apply]
    have hE : ∀ i : Fin n, (unitMat i * X * unitMat i) r c =
        if r = i ∧ c = i then X i i else 0 := by
      intro i
      rw [Matrix.mul_apply]
      by_cases hc : c = i
      · subst hc
        rw [Finset.sum_eq_single c]
        · rw [Matrix.mul_apply]
          by_cases hr : r = c
          · subst hr
            rw [Finset.sum_eq_single r]
            · simp
            · intro k _ hkr; simp [hkr]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hr]
        · intro k _ hkc; simp [hkc]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hc]
    simp_rw [hE]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [Ne.symm hir]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hrc h).elim)]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with h
      · exact (hrc (h.1.trans h.2.symm)).elim
      · rfl
  have hsum4 : ∑ i : Fin n, Aᵀ * (unitMat i * X * unitMat i) * A = Aᵀ * diagPart X * A := by
    simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum_diag]
  rw [hsum1, hsum2, hsum3, hsum4]
  ext r c
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_assoc]
  field_simp [hn]
  ring

/-- Specializing `rcdOp_eq_of_isUnitDiag` to $X = I$ yields
$\mathcal{M}_A^{\mathrm{RCD}}(I) = I - \frac{2}{n} A + \frac{1}{n} A^2$ (`secb.tex:18`). -/
theorem rcdOp_one_eq_of_isUnitDiag [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnitDiag A)
    (hsym : A.IsHermitian) :
    rcdOp A 1 = 1 - (2 / (n : ℝ)) • A + (n : ℝ)⁻¹ • (A * A) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hAT : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
  rw [rcdOp_eq_of_isUnitDiag hA 1, diagPart_eq_one_of_isUnitDiag isUnitDiag_one]
  ext r c
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hAT,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp [hn]
  ring

/-! ### Vectorized Kronecker representations (`sec2.tex:184`) -/

theorem vec_rcdOp_eq (A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vec (rcdOp A X) =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (rcdStepMatrix A i)ᵀ ⊗ₖ (rcdStepMatrix A i)ᵀ) *ᵥ Matrix.vec X := by
  rw [rcdOp_apply, Matrix.smul_mulVec, Matrix.sum_mulVec]
  ext p
  change ((n : ℝ)⁻¹ • ∑ i : Fin n, (rcdStepMatrix A i)ᵀ * X * rcdStepMatrix A i) p.2 p.1 = _
  rw [Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk := Matrix.kronecker_mulVec_vec (rcdStepMatrix A i)ᵀ X (rcdStepMatrix A i)ᵀ
  rw [Matrix.transpose_transpose] at hk
  exact (congr_fun hk p).symm

theorem vec_rpcdOp_eq (A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.vec (rpcdOp A X) =
      (((Nat.factorial n : ℝ))⁻¹ •
        ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ ⊗ₖ (rpcdEpochMatrix A p)ᵀ) *ᵥ
        Matrix.vec X := by
  rw [rpcdOp_apply, Matrix.smul_mulVec, Matrix.sum_mulVec]
  ext q
  change (((Nat.factorial n : ℝ))⁻¹ •
    ∑ p : Equiv.Perm (Fin n), (rpcdEpochMatrix A p)ᵀ * X * rpcdEpochMatrix A p) q.2 q.1 = _
  rw [Matrix.smul_apply, Matrix.sum_apply, Pi.smul_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hk := Matrix.kronecker_mulVec_vec (rpcdEpochMatrix A p)ᵀ X (rpcdEpochMatrix A p)ᵀ
  rw [Matrix.transpose_transpose] at hk
  exact (congr_fun hk q).symm

/-! ### Positivity preservation and function-value norm equivalence -/

theorem rcdOp_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : (rcdOp A X).PosSemidef := by
  rw [rcdOp_apply]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Finset.sum_induction (p := Matrix.PosSemidef) _
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun i _ ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hX.conjTranspose_mul_mul_same (rcdStepMatrix A i)

theorem rpcdOp_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : (rpcdOp A X).PosSemidef := by
  rw [rpcdOp_apply]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_induction (p := Matrix.PosSemidef) _
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun p _ ↦ ?_
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hX.conjTranspose_mul_mul_same (rpcdEpochMatrix A p)

theorem rcdOp_pow_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (T : ℕ) : ((rcdOp A ^ T) X).PosSemidef := by
  induction T with
  | zero => simpa using hX
  | succ T ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact rcdOp_posSemidef A ih

theorem rpcdOp_pow_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (K : ℕ) : ((rpcdOp A ^ K) X).PosSemidef := by
  induction K with
  | zero => simpa using hX
  | succ K ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact rpcdOp_posSemidef A ih

theorem rcdOp_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) : (rcdOp A X).IsHermitian := by
  have hXT : Xᵀ = X := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.eq
  rw [rcdOp_apply]
  refine Matrix.IsHermitian.smul ?_ (RCLike.conj_ofReal _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, hXT]

theorem rpcdOp_isHermitian (A : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) : (rpcdOp A X).IsHermitian := by
  have hXT : Xᵀ = X := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.eq
  rw [rpcdOp_apply]
  refine Matrix.IsHermitian.smul ?_ (RCLike.conj_ofReal _)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, hXT]

/-- Equivalence between function value $f(x) = \frac{1}{2} x^\top A x$ and squared Euclidean norm
for unit-diagonal positive-definite Hessians (`sec3.tex:126-133`):
$\frac{\sigma}{2} \|x\|^2 \le f(x) \le \frac{n - (n - 1)\sigma}{2} \|x\|^2$. -/
theorem quadObj_bounds_of_isUnitDiag [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hu : IsUnitDiag A) (x : EuclideanSpace ℝ (Fin n)) :
    (sigmaParam A / 2) * ‖x‖ ^ 2 ≤ quadObj A x ∧
      quadObj A x ≤ (((n : ℝ) - ((n : ℝ) - 1) * sigmaParam A) / 2) * ‖x‖ ^ 2 := by
  rw [sigmaParam_eq_minEigenvalue_of_isUnitDiag hA hu]
  set σ := hA.isHermitian.minEigenvalue
  have htr : A.trace = (n : ℝ) := by
    rw [Matrix.trace]
    have hsum1 : ∑ i : Fin n, A.diag i = ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hu.apply i
    rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_eig : ∑ i : Fin n, hA.isHermitian.eigenvalues i = (n : ℝ) := by
    have hpow := hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, htr] at hpow
    exact hpow.symm
  have heig_le : ∀ j : Fin n, hA.isHermitian.eigenvalues j ≤ (n : ℝ) - ((n : ℝ) - 1) * σ := by
    intro j
    have hrest : ∑ i ∈ Finset.univ.erase j, σ ≤
        ∑ i ∈ Finset.univ.erase j, hA.isHermitian.eigenvalues i :=
      Finset.sum_le_sum fun i _ ↦ hA.isHermitian.minEigenvalue_le_eigenvalues i
    have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (NeZero.one_le), Nat.cast_one]
    rw [hcast] at hrest
    have hadd := Finset.add_sum_erase Finset.univ hA.isHermitian.eigenvalues (Finset.mem_univ j)
    linarith
  let c : Fin n → ℝ := fun i ↦ ⟪hA.isHermitian.eigenvectorBasis i, x⟫_ℝ
  have hx_decomp : x = ∑ i : Fin n, c i • hA.isHermitian.eigenvectorBasis i :=
    (hA.isHermitian.eigenvectorBasis.sum_repr' x).symm
  have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin n, (c i) ^ 2 := by
    have h := hA.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right x
    simpa [c, Real.norm_eq_abs, sq_abs] using h.symm
  have hinner : ⟪x, A.toEuclideanLin x⟫_ℝ =
      ∑ i : Fin n, hA.isHermitian.eigenvalues i * (c i) ^ 2 := by
    conv_lhs => rw [hx_decomp]
    simpa [c, Real.norm_eq_abs, sq_abs] using
      hA.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  rw [quadObj_def, hinner, hx_norm]
  constructor
  · have hle : ∑ i : Fin n, σ * (c i) ^ 2 ≤
        ∑ i : Fin n, hA.isHermitian.eigenvalues i * (c i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hA.isHermitian.minEigenvalue_le_eigenvalues i) (sq_nonneg _)
    rw [← Finset.mul_sum] at hle
    linarith
  · have hge : ∑ i : Fin n, hA.isHermitian.eigenvalues i * (c i) ^ 2 ≤
        ∑ i : Fin n, ((n : ℝ) - ((n : ℝ) - 1) * σ) * (c i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)
    rw [← Finset.mul_sum] at hge
    linarith

end

end Papers.arxiv_2505_23152
