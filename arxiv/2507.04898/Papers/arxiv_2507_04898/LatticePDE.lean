module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Periodic Lattice Heat and Wave Discretizations and Unobservability Under Patch Averaging

Formalizes the 2D periodic finite-difference discretization of the variable-conductivity heat and
wave equations, the square-patch averaging tokenizer, and the constant-conductivity
unobservability theorem for both linear PDE systems.

On the periodic $N \times N$ Cartesian grid with $N = q \cdot m_{\mathrm{side}}$ ($q \ge 2$,
$m_{\mathrm{side}} \ge 1$) flattened in row-major order `finProdFinEquiv : Fin N × Fin N ≃
Fin (N * N)`:

1. **Periodic finite-difference and PDE operators**: cyclic shifts
   `Papers.arxiv_2507_04898.periodicSucc` and `Papers.arxiv_2507_04898.periodicPred`,
   forward/backward finite-difference matrices `Papers.arxiv_2507_04898.diffXPos`,
   `Papers.arxiv_2507_04898.diffXNeg`, `Papers.arxiv_2507_04898.diffYPos`,
   `Papers.arxiv_2507_04898.diffYNeg`, the weighted lattice Laplacian
   `Papers.arxiv_2507_04898.latticeLaplacian`, and the first-order wave block operator
   `Papers.arxiv_2507_04898.waveMatrix`.
2. **Patch-averaging tokenizer**: `Papers.arxiv_2507_04898.patchAvgMatrix` averaging each
   $q \times q$ pixel block $\{(q p_1 + r_1, q p_2 + r_2) \mid r_1, r_2 < q\}$ onto the
   $m_{\mathrm{side}} \times m_{\mathrm{side}}$ latent grid, and its wave lift
   `Papers.arxiv_2507_04898.wavePatchAvgMatrix`.
3. **Constant-conductivity Fourier eigenmode**: `Papers.arxiv_2507_04898.cosMode` with
   $(i, j) \mapsto \cos(2\pi i / q)$, proving nonvanishing (`cosMode_ne_zero`), patch-average
   annihilation (`patchAvgMatrix_mulVec_cosMode_eq_zero`), and the exact constant-coefficient
   Laplacian eigenvalue (`latticeLaplacian_const_mulVec_cosMode`).
4. **Lack of linear observability**: `Papers.arxiv_2507_04898.heat_const_not_observable` and
   `Papers.arxiv_2507_04898.wave_const_not_observable`, proved via the complex
   Popov–Belevitch–Hautus (PBH) test (`Matrix.isObservable_real_iff_pbh`) and verified along
   continuous-time matrix-exponential trajectories.
5. **Sine-mode proof-step counterexample and concrete witness**:
   `Papers.arxiv_2507_04898.wave_sin_proof_step_counterexample` documenting why the appendix sine
   ansatz fails for $q = 2$ and for the wave block matrix at $q = 3$, together with the explicit
   $2 \times 2$ witness `Papers.arxiv_2507_04898.heat_wave_const_witness_two_two` and $q = 1$
   observability sharpness `Papers.arxiv_2507_04898.heat_const_observable_of_q_one`.

## Main declarations

* `Papers.arxiv_2507_04898.periodicSucc`, `Papers.arxiv_2507_04898.periodicPred`,
  `Papers.arxiv_2507_04898.periodicSuccEquiv`, `Papers.arxiv_2507_04898.diffXPos`,
  `Papers.arxiv_2507_04898.diffXNeg`, `Papers.arxiv_2507_04898.diffYPos`,
  `Papers.arxiv_2507_04898.diffYNeg`, `Papers.arxiv_2507_04898.latticeLaplacian`,
  `Papers.arxiv_2507_04898.waveMatrix`, `Papers.arxiv_2507_04898.patchCoord`,
  `Papers.arxiv_2507_04898.patchAvgMatrix`, `Papers.arxiv_2507_04898.wavePatchAvgMatrix`.
* `Papers.arxiv_2507_04898.cosMode`, `Papers.arxiv_2507_04898.cosMode_ne_zero`,
  `Papers.arxiv_2507_04898.patchAvgMatrix_mulVec_cosMode_eq_zero`,
  `Papers.arxiv_2507_04898.latticeLaplacian_const_mulVec_cosMode`.
* `Papers.arxiv_2507_04898.heat_const_not_observable`,
  `Papers.arxiv_2507_04898.wave_const_complex_eigenvector`,
  `Papers.arxiv_2507_04898.wave_const_not_observable`.
* `Papers.arxiv_2507_04898.sinMode`,
  `Papers.arxiv_2507_04898.wave_sin_proof_step_counterexample`.
* `Papers.arxiv_2507_04898.heat_wave_const_witness_two_two`,
  `Papers.arxiv_2507_04898.heat_const_observable_of_q_one`.

## Source correspondence

Corresponds to `arXiv:2507.04898`:
* `Content/Theoretical_Foundations.tex`, Section 3.3, Eqs.
  `\label{eq:heat}`, and Theorem 6: `Papers.arxiv_2507_04898.latticeLaplacian`,
  `Papers.arxiv_2507_04898.waveMatrix`, `Papers.arxiv_2507_04898.patchAvgMatrix`,
  `Papers.arxiv_2507_04898.wavePatchAvgMatrix`,
  `Papers.arxiv_2507_04898.heat_const_not_observable`,
  `Papers.arxiv_2507_04898.wave_const_not_observable`.
* `Content/Appendix/A_4.tex`, Appendix A.4 (`\label{sec:Discretization}`, Eq.
  `\label{eq:heat_discr}`): `Papers.arxiv_2507_04898.diffXPos`,
  `Papers.arxiv_2507_04898.diffXNeg`, `Papers.arxiv_2507_04898.diffYPos`,
  `Papers.arxiv_2507_04898.diffYNeg`, `Papers.arxiv_2507_04898.latticeLaplacian`,
  `Papers.arxiv_2507_04898.waveMatrix`.
* `Content/Appendix/A_1.tex`, Appendix A.1 (proof of `\label{thm:no_obervability_heat_wave}`,
  lines 115–121): `Papers.arxiv_2507_04898.cosMode`,
  `Papers.arxiv_2507_04898.patchAvgMatrix_mulVec_cosMode_eq_zero`,
  `Papers.arxiv_2507_04898.latticeLaplacian_const_mulVec_cosMode`,
  `Papers.arxiv_2507_04898.wave_const_complex_eigenvector`,
  `Papers.arxiv_2507_04898.wave_sin_proof_step_counterexample`.

## Formalization Notes

* Statement discrepancy in the proof of Theorem 6 (`Content/Appendix/A_1.tex`, lines 118–120):
  the appendix uses $\sin(\omega \cdot \xi)$ and states that $(\sin(\omega \cdot \xi),
  \lambda(\omega)\sin(\omega \cdot \xi))$ is an eigenvector of $A_w$. For patch size $q = 2$,
  $\sin(2\pi i / 2) = 0$ identically (`Papers.arxiv_2507_04898.sinMode_two_eq_zero`), and for
  $q = 3, m_{\mathrm{side}} = 1, a_0 = 1, \Delta x = 1$ with $\lambda = -3$,
  $(\sin(\omega \cdot \xi), \lambda \sin(\omega \cdot \xi))$ is not an eigenvector of $A_w$ for
  any complex eigenvalue (`Papers.arxiv_2507_04898.wave_sin_proof_step_counterexample`). The
  proof is repaired using the nonvanishing cosine mode `Papers.arxiv_2507_04898.cosMode` and
  the complex eigenvectors $(\cos(\omega \cdot \xi), i\sqrt{-\lambda} \cos(\omega \cdot \xi))$
  of $A_w$.
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace Papers.arxiv_2507_04898

/-! ### 1. Periodic 2D Grid Shifts, Finite Differences, and PDE Operators -/

section GridAndOperators

/-- Periodic forward shift `i ↦ (i + 1) mod N` on `Fin N`. -/
def periodicSucc {N : ℕ} (i : Fin N) : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ i.pos⟩

/-- Periodic backward shift `i ↦ (i - 1) mod N` on `Fin N`. -/
def periodicPred {N : ℕ} (i : Fin N) : Fin N := ⟨(i.1 + (N - 1)) % N, Nat.mod_lt _ i.pos⟩

@[simp, grind =]
theorem periodicSucc_val {N : ℕ} (i : Fin N) : (periodicSucc i).1 = (i.1 + 1) % N := rfl

@[simp, grind =]
theorem periodicPred_val {N : ℕ} (i : Fin N) : (periodicPred i).1 = (i.1 + (N - 1)) % N := rfl

@[simp]
theorem periodicPred_periodicSucc {N : ℕ} (i : Fin N) : periodicPred (periodicSucc i) = i := by
  ext; have hpos : 0 < N := i.pos
  rw [periodicPred_val, periodicSucc_val, Nat.mod_add_mod,
    show i.1 + 1 + (N - 1) = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem periodicSucc_periodicPred {N : ℕ} (i : Fin N) : periodicSucc (periodicPred i) = i := by
  ext; have hpos : 0 < N := i.pos
  rw [periodicSucc_val, periodicPred_val, Nat.mod_add_mod,
    show i.1 + (N - 1) + 1 = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Equivalence `Fin N ≃ Fin N` given by the periodic forward shift `periodicSucc`. -/
def periodicSuccEquiv (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := periodicSucc
  invFun := periodicPred
  left_inv := periodicPred_periodicSucc
  right_inv := periodicSucc_periodicPred

private lemma periodicSucc_eq_add_one {n : ℕ} (i : Fin (n + 1)) : periodicSucc i = i + 1 := by
  cases n with | zero => ext; simp | succ m => ext; simp [Fin.val_add]

/-- Bridge identifying `periodicSucc` with `+ 1` in `ZMod N` when `[NeZero N]`. -/
theorem zmodFinEquiv_periodicSucc {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N (periodicSucc i) = ZMod.finEquiv N i + 1 := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact periodicSucc_eq_add_one i

/-- Bridge identifying `periodicPred` with `- 1` in `ZMod N` when `[NeZero N]`. -/
theorem zmodFinEquiv_periodicPred {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N (periodicPred i) = ZMod.finEquiv N i - 1 := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change periodicPred i = i - 1
    apply (periodicSuccEquiv (n + 1)).injective
    change periodicSucc (periodicPred i) = periodicSucc (i - 1)
    rw [periodicSucc_periodicPred, periodicSucc_eq_add_one, sub_add_cancel]

/-- Forward finite-difference matrix `D_x⁺` in the `x`-coordinate on `Fin (N * N)`. -/
def diffXPos (N : ℕ) (Δx : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun p q ↦ let c := finProdFinEquiv.symm p
    ((if q = finProdFinEquiv (periodicSucc c.1, c.2) then (1 : ℝ) else 0) -
      (if q = p then 1 else 0)) / Δx

/-- Backward finite-difference matrix `D_x⁻` in the `x`-coordinate on `Fin (N * N)`. -/
def diffXNeg (N : ℕ) (Δx : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun p q ↦ let c := finProdFinEquiv.symm p
    ((if q = p then (1 : ℝ) else 0) -
      (if q = finProdFinEquiv (periodicPred c.1, c.2) then 1 else 0)) / Δx

/-- Forward finite-difference matrix `D_y⁺` in the `y`-coordinate on `Fin (N * N)`. -/
def diffYPos (N : ℕ) (Δx : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun p q ↦ let c := finProdFinEquiv.symm p
    ((if q = finProdFinEquiv (c.1, periodicSucc c.2) then (1 : ℝ) else 0) -
      (if q = p then 1 else 0)) / Δx

/-- Backward finite-difference matrix `D_y⁻` in the `y`-coordinate on `Fin (N * N)`. -/
def diffYNeg (N : ℕ) (Δx : ℝ) : Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  Matrix.of fun p q ↦ let c := finProdFinEquiv.symm p
    ((if q = p then (1 : ℝ) else 0) -
      (if q = finProdFinEquiv (c.1, periodicPred c.2) then 1 else 0)) / Δx

@[simp, grind =]
theorem diffXPos_apply (N : ℕ) (Δx : ℝ) (p q : Fin (N * N)) :
    diffXPos N Δx p q = let c := finProdFinEquiv.symm p
      ((if q = finProdFinEquiv (periodicSucc c.1, c.2) then (1 : ℝ) else 0) -
        (if q = p then 1 else 0)) / Δx := rfl

@[simp, grind =]
theorem diffXNeg_apply (N : ℕ) (Δx : ℝ) (p q : Fin (N * N)) :
    diffXNeg N Δx p q = let c := finProdFinEquiv.symm p
      ((if q = p then (1 : ℝ) else 0) -
        (if q = finProdFinEquiv (periodicPred c.1, c.2) then 1 else 0)) / Δx := rfl

@[simp, grind =]
theorem diffYPos_apply (N : ℕ) (Δx : ℝ) (p q : Fin (N * N)) :
    diffYPos N Δx p q = let c := finProdFinEquiv.symm p
      ((if q = finProdFinEquiv (c.1, periodicSucc c.2) then (1 : ℝ) else 0) -
        (if q = p then 1 else 0)) / Δx := rfl

@[simp, grind =]
theorem diffYNeg_apply (N : ℕ) (Δx : ℝ) (p q : Fin (N * N)) :
    diffYNeg N Δx p q = let c := finProdFinEquiv.symm p
      ((if q = p then (1 : ℝ) else 0) -
        (if q = finProdFinEquiv (c.1, periodicPred c.2) then 1 else 0)) / Δx := rfl

/-- Matrix-vector stencil action `(D_x⁺ *ᵥ u) (i, j) = (u (i + 1, j) - u (i, j)) / Δx`. -/
theorem diffXPos_mulVec (N : ℕ) (Δx : ℝ) (u : Fin (N * N) → ℝ) (i j : Fin N) :
    (diffXPos N Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (u (finProdFinEquiv (periodicSucc i, j)) - u (finProdFinEquiv (i, j))) / Δx := by
  simp only [Matrix.mulVec, dotProduct, diffXPos_apply, finProdFinEquiv.symm_apply_apply,
    div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Matrix-vector stencil action `(D_x⁻ *ᵥ u) (i, j) = (u (i, j) - u (i - 1, j)) / Δx`. -/
theorem diffXNeg_mulVec (N : ℕ) (Δx : ℝ) (u : Fin (N * N) → ℝ) (i j : Fin N) :
    (diffXNeg N Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (u (finProdFinEquiv (i, j)) - u (finProdFinEquiv (periodicPred i, j))) / Δx := by
  simp only [Matrix.mulVec, dotProduct, diffXNeg_apply, finProdFinEquiv.symm_apply_apply,
    div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Matrix-vector stencil action `(D_y⁺ *ᵥ u) (i, j) = (u (i, j + 1) - u (i, j)) / Δx`. -/
theorem diffYPos_mulVec (N : ℕ) (Δx : ℝ) (u : Fin (N * N) → ℝ) (i j : Fin N) :
    (diffYPos N Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (u (finProdFinEquiv (i, periodicSucc j)) - u (finProdFinEquiv (i, j))) / Δx := by
  simp only [Matrix.mulVec, dotProduct, diffYPos_apply, finProdFinEquiv.symm_apply_apply,
    div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Matrix-vector stencil action `(D_y⁻ *ᵥ u) (i, j) = (u (i, j) - u (i, j - 1)) / Δx`. -/
theorem diffYNeg_mulVec (N : ℕ) (Δx : ℝ) (u : Fin (N * N) → ℝ) (i j : Fin N) :
    (diffYNeg N Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (u (finProdFinEquiv (i, j)) - u (finProdFinEquiv (i, periodicPred j))) / Δx := by
  simp only [Matrix.mulVec, dotProduct, diffYNeg_apply, finProdFinEquiv.symm_apply_apply,
    div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Negative-transpose identity `diffXNeg N Δx = -(diffXPos N Δx)ᵀ`. -/
theorem diffXNeg_eq_neg_transpose (N : ℕ) (Δx : ℝ) :
    diffXNeg N Δx = -(diffXPos N Δx)ᵀ := by
  ext p q
  rw [Matrix.neg_apply, Matrix.transpose_apply, diffXNeg_apply, diffXPos_apply]
  have h1 : (q = p) ↔ (p = q) := eq_comm
  have h2 : (q = finProdFinEquiv (periodicPred (finProdFinEquiv.symm p).1,
      (finProdFinEquiv.symm p).2)) ↔
      (p = finProdFinEquiv (periodicSucc (finProdFinEquiv.symm q).1,
        (finProdFinEquiv.symm q).2)) := by
    rw [← finProdFinEquiv.symm.apply_eq_iff_eq, ← finProdFinEquiv.symm.apply_eq_iff_eq,
      finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply, Prod.ext_iff,
      Prod.ext_iff]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by rw [a, periodicSucc_periodicPred], b.symm⟩,
      fun ⟨a, b⟩ ↦ ⟨by rw [a, periodicPred_periodicSucc], b.symm⟩⟩
  simp only [h1, h2]; ring

/-- Negative-transpose identity `diffYNeg N Δx = -(diffYPos N Δx)ᵀ`. -/
theorem diffYNeg_eq_neg_transpose (N : ℕ) (Δx : ℝ) :
    diffYNeg N Δx = -(diffYPos N Δx)ᵀ := by
  ext p q
  rw [Matrix.neg_apply, Matrix.transpose_apply, diffYNeg_apply, diffYPos_apply]
  have h1 : (q = p) ↔ (p = q) := eq_comm
  have h2 : (q = finProdFinEquiv ((finProdFinEquiv.symm p).1,
      periodicPred (finProdFinEquiv.symm p).2)) ↔
      (p = finProdFinEquiv ((finProdFinEquiv.symm q).1,
        periodicSucc (finProdFinEquiv.symm q).2)) := by
    rw [← finProdFinEquiv.symm.apply_eq_iff_eq, ← finProdFinEquiv.symm.apply_eq_iff_eq,
      finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply, Prod.ext_iff,
      Prod.ext_iff]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, by rw [b, periodicSucc_periodicPred]⟩,
      fun ⟨a, b⟩ ↦ ⟨a.symm, by rw [b, periodicPred_periodicSucc]⟩⟩
  simp only [h1, h2]; ring

/-- Weighted periodic lattice Laplacian `A_h = D_x⁻ * diag(a) * D_x⁺ + D_y⁻ * diag(a) * D_y⁺`
with spatial conductivity `a : Fin (N * N) → ℝ` and grid step `Δx`. -/
def latticeLaplacian {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) :
    Matrix (Fin (N * N)) (Fin (N * N)) ℝ :=
  diffXNeg N Δx * Matrix.diagonal a * diffXPos N Δx +
    diffYNeg N Δx * Matrix.diagonal a * diffYPos N Δx

/-- Definitional unfolding of `latticeLaplacian`. -/
theorem latticeLaplacian_def {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) :
    latticeLaplacian a Δx =
      diffXNeg N Δx * Matrix.diagonal a * diffXPos N Δx +
        diffYNeg N Δx * Matrix.diagonal a * diffYPos N Δx := rfl

/-- `latticeLaplacian a Δx` is symmetric for any conductivity `a`. -/
theorem isSymm_latticeLaplacian {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) :
    (latticeLaplacian a Δx).IsSymm := by
  rw [Matrix.IsSymm, latticeLaplacian_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have htx : (diffXNeg N Δx)ᵀ = -diffXPos N Δx := by
    rw [diffXNeg_eq_neg_transpose, Matrix.transpose_neg, Matrix.transpose_transpose]
  have hty : (diffYNeg N Δx)ᵀ = -diffYPos N Δx := by
    rw [diffYNeg_eq_neg_transpose, Matrix.transpose_neg, Matrix.transpose_transpose]
  rw [htx, hty, show (diffXPos N Δx)ᵀ = -diffXNeg N Δx by rw [diffXNeg_eq_neg_transpose, neg_neg],
    show (diffYPos N Δx)ᵀ = -diffYNeg N Δx by rw [diffYNeg_eq_neg_transpose, neg_neg]]
  simp [Matrix.mul_assoc]

/-- The negated weighted lattice Laplacian `-latticeLaplacian a Δx` is positive semidefinite
whenever all conductivity weights `a k` are nonnegative. -/
theorem neg_latticeLaplacian_posSemidef {N : ℕ} {a : Fin (N * N) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (Δx : ℝ) : (-latticeLaplacian a Δx).PosSemidef := by
  have heq : -latticeLaplacian a Δx = (diffXPos N Δx)ᵀ * Matrix.diagonal a * diffXPos N Δx +
      (diffYPos N Δx)ᵀ * Matrix.diagonal a * diffYPos N Δx := by
    rw [latticeLaplacian_def, diffXNeg_eq_neg_transpose, diffYNeg_eq_neg_transpose]
    simp only [Matrix.neg_mul, neg_neg, neg_add, Matrix.mul_assoc]
  rw [heq]
  have hx := (Matrix.PosSemidef.diagonal ha).conjTranspose_mul_mul_same (diffXPos N Δx)
  have hy := (Matrix.PosSemidef.diagonal ha).conjTranspose_mul_mul_same (diffYPos N Δx)
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hx hy
  exact hx.add hy

/-- Five-point variable-coefficient stencil action of `latticeLaplacian`. -/
theorem latticeLaplacian_mulVec {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) (u : Fin (N * N) → ℝ)
    (i j : Fin N) :
    (latticeLaplacian a Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (a (finProdFinEquiv (i, j)) *
          (u (finProdFinEquiv (periodicSucc i, j)) - u (finProdFinEquiv (i, j))) -
        a (finProdFinEquiv (periodicPred i, j)) *
          (u (finProdFinEquiv (i, j)) - u (finProdFinEquiv (periodicPred i, j)))) / Δx ^ 2 +
      (a (finProdFinEquiv (i, j)) *
          (u (finProdFinEquiv (i, periodicSucc j)) - u (finProdFinEquiv (i, j))) -
        a (finProdFinEquiv (i, periodicPred j)) *
          (u (finProdFinEquiv (i, j)) - u (finProdFinEquiv (i, periodicPred j)))) / Δx ^ 2 := by
  rw [latticeLaplacian_def, Matrix.add_mulVec, Pi.add_apply]
  simp_rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, diffXNeg_mulVec, diffYNeg_mulVec,
    Matrix.mulVec_diagonal, diffXPos_mulVec, diffYPos_mulVec, periodicSucc_periodicPred,
    mul_div_assoc', ← sub_div, div_div, ← sq]

/-- Constant-conductivity five-point stencil action of `latticeLaplacian`. -/
theorem latticeLaplacian_const_mulVec {N : ℕ} (a₀ Δx : ℝ) (u : Fin (N * N) → ℝ) (i j : Fin N) :
    (latticeLaplacian (fun _ ↦ a₀) Δx *ᵥ u) (finProdFinEquiv (i, j)) =
      (a₀ / Δx ^ 2) *
        (u (finProdFinEquiv (periodicSucc i, j)) + u (finProdFinEquiv (periodicPred i, j)) +
          u (finProdFinEquiv (i, periodicSucc j)) + u (finProdFinEquiv (i, periodicPred j)) -
          4 * u (finProdFinEquiv (i, j))) := by
  rw [latticeLaplacian_mulVec]
  ring

/-- First-order wave state-space matrix `A_w = [[0, 1], [A_h, 0]]`. -/
def waveMatrix {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) :
    Matrix (Fin (N * N) ⊕ Fin (N * N)) (Fin (N * N) ⊕ Fin (N * N)) ℝ :=
  Matrix.fromBlocks 0 1 (latticeLaplacian a Δx) 0

/-- Definitional unfolding of `waveMatrix`. -/
theorem waveMatrix_def {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) :
    waveMatrix a Δx = Matrix.fromBlocks 0 1 (latticeLaplacian a Δx) 0 := rfl

/-- Block matrix-vector action of `waveMatrix`. -/
theorem waveMatrix_mulVec {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ) (u v : Fin (N * N) → ℝ) :
    waveMatrix a Δx *ᵥ Sum.elim u v = Sum.elim v (latticeLaplacian a Δx *ᵥ u) := by
  ext (i | i) <;>
    simp [waveMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Complexified block matrix-vector action of `waveMatrix`. -/
theorem waveMatrix_map_ofReal_mulVec {N : ℕ} (a : Fin (N * N) → ℝ) (Δx : ℝ)
    (u v : Fin (N * N) → ℂ) :
    (waveMatrix a Δx).map (algebraMap ℝ ℂ) *ᵥ Sum.elim u v =
      Sum.elim v ((latticeLaplacian a Δx).map (algebraMap ℝ ℂ) *ᵥ u) := by
  ext (i | i) <;>
    simp [waveMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
      apply_ite]

/-- Patch-averaging tokenizer matrix `patchAvgMatrix q mSide` averaging each `q × q` block
`{(q * p₁ + r₁, q * p₂ + r₂) | r₁, r₂ < q}` onto the `mSide × mSide` latent grid. -/
def patchAvgMatrix (q mSide : ℕ) :
    Matrix (Fin (mSide * mSide)) (Fin ((q * mSide) * (q * mSide))) ℝ :=
  Matrix.of fun p c ↦ let cp := finProdFinEquiv.symm p; let cc := finProdFinEquiv.symm c
    if cc.1.1 / q = cp.1.1 ∧ cc.2.1 / q = cp.2.1 then (1 : ℝ) / ((q : ℝ) ^ 2) else 0

/-- Definitional unfolding of `patchAvgMatrix`. -/
theorem patchAvgMatrix_def (q mSide : ℕ) : patchAvgMatrix q mSide = Matrix.of fun p c ↦
    let cp := finProdFinEquiv.symm p; let cc := finProdFinEquiv.symm c
    if cc.1.1 / q = cp.1.1 ∧ cc.2.1 / q = cp.2.1 then (1 : ℝ) / ((q : ℝ) ^ 2) else 0 := rfl

@[simp, grind =]
theorem patchAvgMatrix_apply (q mSide : ℕ) (p : Fin (mSide * mSide))
    (c : Fin ((q * mSide) * (q * mSide))) : patchAvgMatrix q mSide p c =
    let cp := finProdFinEquiv.symm p; let cc := finProdFinEquiv.symm c
    if cc.1.1 / q = cp.1.1 ∧ cc.2.1 / q = cp.2.1 then (1 : ℝ) / ((q : ℝ) ^ 2) else 0 := rfl

/-- Pixel coordinate `q * p + r` inside the `p`-th block of width `q`. -/
def patchCoord {q mSide : ℕ} (p : Fin mSide) (r : Fin q) : Fin (q * mSide) :=
  ⟨q * p.1 + r.1, by nlinarith [p.isLt, r.isLt]⟩

@[simp, grind =]
theorem patchCoord_val {q mSide : ℕ} (p : Fin mSide) (r : Fin q) :
    (patchCoord p r).1 = q * p.1 + r.1 := rfl

private lemma patchSum_1d {q mSide : ℕ} (hq : 0 < q) (p : Fin mSide) (f : Fin (q * mSide) → ℝ) :
    (∑ i : Fin (q * mSide), if i.1 / q = p.1 then f i else 0) =
      ∑ r : Fin q, f (patchCoord p r) := by
  have hbij : ∑ r : Fin q, f (patchCoord p r) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q * mSide) ↦ i.1 / q = p.1), f i := by
    refine Finset.sum_nbij' (fun r ↦ patchCoord p r)
      (fun i ↦ ⟨i.1 % q, Nat.mod_lt _ hq⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, patchCoord_val]
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    · intro i _; exact Finset.mem_univ _
    · intro r _
      ext; simp only [patchCoord_val]
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      ext; simp only [patchCoord_val, ← hi]; exact Nat.div_add_mod i.1 q
  rw [hbij, Finset.sum_filter]

/-- Patch-average evaluation formula: for `0 < q`, `(patchAvgMatrix q mSide *ᵥ u) (p₁, p₂)` is
the arithmetic mean of `u` over the `q × q` block `{(q * p₁ + r₁, q * p₂ + r₂) | r₁, r₂ < q}`. -/
theorem patchAvgMatrix_mulVec {q mSide : ℕ} (hq : 0 < q)
    (u : Fin ((q * mSide) * (q * mSide)) → ℝ) (p₁ p₂ : Fin mSide) :
    (patchAvgMatrix q mSide *ᵥ u) (finProdFinEquiv (p₁, p₂)) =
      (1 / (q : ℝ) ^ 2) *
        ∑ r₁ : Fin q, ∑ r₂ : Fin q, u (finProdFinEquiv (patchCoord p₁ r₁, patchCoord p₂ r₂)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [patchAvgMatrix_apply, finProdFinEquiv.symm_apply_apply]
  have hsplit : (∑ x : Fin (q * mSide), ∑ y : Fin (q * mSide),
        (if x.1 / q = p₁.1 ∧ y.1 / q = p₂.1 then (1 : ℝ) / (q : ℝ) ^ 2 else 0) *
          u (finProdFinEquiv (x, y))) =
      (1 / (q : ℝ) ^ 2) * ∑ x : Fin (q * mSide), (if x.1 / q = p₁.1 then
        ∑ y : Fin (q * mSide), (if y.1 / q = p₂.1 then u (finProdFinEquiv (x, y)) else 0)
        else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x.1 / q = p₁.1
    · simp only [hx, true_and, ite_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
    · simp [hx]
  rw [hsplit]; congr 1; simp_rw [patchSum_1d hq p₂]
  exact patchSum_1d hq p₁ (fun x ↦ ∑ r₂ : Fin q, u (finProdFinEquiv (x, patchCoord p₂ r₂)))

/-- Constant vectors are fixed by `patchAvgMatrix` when `0 < q`. -/
theorem patchAvgMatrix_mulVec_const {q mSide : ℕ} (hq : 0 < q) (c : ℝ) :
    patchAvgMatrix q mSide *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext p; obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [patchAvgMatrix_mulVec hq]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- At `q = 1`, `patchAvgMatrix 1 mSide` acts as the coordinate reindexing of `u`. -/
theorem patchAvgMatrix_one_mulVec (mSide : ℕ) (u : Fin ((1 * mSide) * (1 * mSide)) → ℝ) :
    patchAvgMatrix 1 mSide *ᵥ u = u ∘ finCongr (by simp) := by
  ext p
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [patchAvgMatrix_mulVec Nat.zero_lt_one]
  simp only [Nat.cast_one, one_pow, div_one, one_mul, Fin.sum_univ_one, Function.comp_apply]
  congr 1
  ext
  simp [finProdFinEquiv, patchCoord_val]

/-- Wave-system tokenizer matrix `C_w = [patchAvgMatrix q mSide | 0]`. -/
def wavePatchAvgMatrix (q mSide : ℕ) :
    Matrix (Fin (mSide * mSide))
      (Fin ((q * mSide) * (q * mSide)) ⊕ Fin ((q * mSide) * (q * mSide))) ℝ :=
  Matrix.fromCols (patchAvgMatrix q mSide) 0

/-- Definitional unfolding of `wavePatchAvgMatrix`. -/
theorem wavePatchAvgMatrix_def (q mSide : ℕ) :
    wavePatchAvgMatrix q mSide = Matrix.fromCols (patchAvgMatrix q mSide) 0 := rfl

/-- Matrix-vector action of `wavePatchAvgMatrix`. -/
theorem wavePatchAvgMatrix_mulVec (q mSide : ℕ) (u v : Fin ((q * mSide) * (q * mSide)) → ℝ) :
    wavePatchAvgMatrix q mSide *ᵥ Sum.elim u v = patchAvgMatrix q mSide *ᵥ u := by
  ext p
  simp [wavePatchAvgMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Complexified matrix-vector action of `wavePatchAvgMatrix`. -/
theorem wavePatchAvgMatrix_map_ofReal_mulVec (q mSide : ℕ)
    (u v : Fin ((q * mSide) * (q * mSide)) → ℂ) :
    (wavePatchAvgMatrix q mSide).map (algebraMap ℝ ℂ) *ᵥ Sum.elim u v =
      (patchAvgMatrix q mSide).map (algebraMap ℝ ℂ) *ᵥ u := by
  ext p
  simp [wavePatchAvgMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

end GridAndOperators

/-! ### 2. Constant-Conductivity Cosine Eigenmode and Patch-Average Annihilation -/

section CosMode

/-- Constant-conductivity grid Fourier mode `(i, j) ↦ cos(2π i / q)` on `Fin ((q * mSide) ^ 2)`. -/
def cosMode (q mSide : ℕ) : Fin ((q * mSide) * (q * mSide)) → ℝ :=
  fun k ↦ Real.cos (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ))

/-- Definitional unfolding of `cosMode`. -/
theorem cosMode_def (q mSide : ℕ) :
    cosMode q mSide =
      fun k ↦ Real.cos (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ)) := rfl

@[simp, grind =]
theorem cosMode_apply (q mSide : ℕ) (k : Fin ((q * mSide) * (q * mSide))) :
    cosMode q mSide k = Real.cos (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ)) :=
  rfl

/-- Grid-coordinate evaluation of `cosMode`. -/
theorem cosMode_apply_finProd (q mSide : ℕ) (i j : Fin (q * mSide)) :
    cosMode q mSide (finProdFinEquiv (i, j)) = Real.cos (2 * Real.pi * (i.1 : ℝ) / (q : ℝ)) := by
  simp

/-- `cosMode q mSide` is nonzero whenever `1 ≤ q` and `1 ≤ mSide`. -/
theorem cosMode_ne_zero {q mSide : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ mSide) :
    cosMode q mSide ≠ 0 := by
  have hN : 0 < q * mSide := Nat.mul_pos hq hm
  let z : Fin (q * mSide) := ⟨0, hN⟩
  intro hzero
  have h0 := congrFun hzero (finProdFinEquiv (z, z))
  simp [z] at h0

private lemma cos_two_pi_div_lt_one {q : ℕ} (hq : 2 ≤ q) :
    Real.cos (2 * Real.pi / (q : ℝ)) < 1 := by
  have hq_ge : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < 2 * Real.pi / (q : ℝ) := by positivity
  have hle : 2 * Real.pi / (q : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos

private lemma sum_exp_roots_of_unity {q : ℕ} (hq : 2 ≤ q) :
    ∑ r ∈ Finset.range q,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (q : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ∀ r : ℕ,
      ζ ^ r = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (q : ℂ)) := fun r ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζq : ζ ^ q = 1 := by
    rw [hpow q, mul_div_cancel_right₀ _ hq_ne, Complex.exp_two_pi_mul_I]
  have hζre : ζ.re = Real.cos (2 * Real.pi / (q : ℝ)) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
        ((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) by
      dsimp [ζ]; rw [harg], Complex.exp_ofReal_mul_I_re]
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ (cos_two_pi_div_lt_one hq).ne (by
    have := congrArg Complex.re h1; rwa [hζre, Complex.one_re] at this)
  have hsum := geom_sum_mul ζ q
  rw [hζq, sub_self] at hsum
  have hzero := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hζ_ne)
  simpa only [hpow] using hzero

private lemma sum_cos_two_pi_div {q : ℕ} (hq : 2 ≤ q) :
    ∑ r : Fin q, Real.cos (2 * Real.pi * (r.1 : ℝ) / (q : ℝ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (2 * Real.pi * (r : ℝ) / (q : ℝ)))]
  have hre := congrArg Complex.re (sum_exp_roots_of_unity hq)
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm.trans hre
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (q : ℂ) =
    ((2 * Real.pi * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma sum_sin_two_pi_div {q : ℕ} (hq : 2 ≤ q) :
    ∑ r : Fin q, Real.sin (2 * Real.pi * (r.1 : ℝ) / (q : ℝ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.sin (2 * Real.pi * (r : ℝ) / (q : ℝ)))]
  have him := congrArg Complex.im (sum_exp_roots_of_unity hq)
  rw [Complex.im_sum, Complex.zero_im] at him
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).symm.trans him
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (q : ℂ) =
    ((2 * Real.pi * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

private lemma patchAvgMatrix_mulVec_xPeriodic_eq_zero {q : ℕ} (hq : 2 ≤ q) (mSide : ℕ)
    (f : ℕ → ℝ) (hper : ∀ p r : ℕ, f (q * p + r) = f r) (hsum : ∑ r : Fin q, f r.1 = 0) :
    patchAvgMatrix q mSide *ᵥ (fun k ↦ f (finProdFinEquiv.symm k).1.1) = 0 := by
  ext p; obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [patchAvgMatrix_mulVec (by omega : 0 < q), Pi.zero_apply]
  have hterm : ∀ r₁ r₂ : Fin q,
      f (finProdFinEquiv.symm (finProdFinEquiv (patchCoord p₁ r₁, patchCoord p₂ r₂))).1.1 =
        f r₁.1 := fun r₁ r₂ ↦ by rw [finProdFinEquiv.symm_apply_apply, patchCoord_val, hper]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, hsum, mul_zero, mul_zero]

/-- For every patch size `q ≥ 2`, the patch-averaging tokenizer annihilates `cosMode`:
`patchAvgMatrix q mSide *ᵥ cosMode q mSide = 0`. -/
theorem patchAvgMatrix_mulVec_cosMode_eq_zero {q : ℕ} (hq : 2 ≤ q) (mSide : ℕ) :
    patchAvgMatrix q mSide *ᵥ cosMode q mSide = 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine patchAvgMatrix_mulVec_xPeriodic_eq_zero hq mSide
    (fun i ↦ Real.cos (2 * Real.pi * (i : ℝ) / (q : ℝ))) (fun p r ↦ ?_) (sum_cos_two_pi_div hq)
  rw [show 2 * Real.pi * ((q * p + r : ℕ) : ℝ) / (q : ℝ) =
      2 * Real.pi * (r : ℝ) / (q : ℝ) + (p : ℕ) * (2 * Real.pi) by push_cast; field_simp; ring,
    Real.cos_add_nat_mul_two_pi]

private lemma periodicSucc_angle_eq {q mSide : ℕ} (hq : 0 < q) (i : Fin (q * mSide)) :
    ∃ k : ℕ, 2 * Real.pi * ((i.1 : ℝ) + 1) / (q : ℝ) =
      2 * Real.pi * ((periodicSucc i).1 : ℝ) / (q : ℝ) + k * (2 * Real.pi) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨mSide * ((i.1 + 1) / (q * mSide)), ?_⟩
  rw [periodicSucc_val]
  have hmodR : ((i.1 : ℝ) + 1) = (q : ℝ) * (mSide : ℝ) * (((i.1 + 1) / (q * mSide) : ℕ) : ℝ) +
      (((i.1 + 1) % (q * mSide) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (i.1 + 1) (q * mSide)).symm
  rw [hmodR]; push_cast; field_simp; ring

private lemma periodicPred_angle_eq {q mSide : ℕ} (hq : 0 < q) (i : Fin (q * mSide)) :
    ∃ k : ℕ, 2 * Real.pi * ((periodicPred i).1 : ℝ) / (q : ℝ) =
      2 * Real.pi * ((i.1 : ℝ) - 1) / (q : ℝ) + k * (2 * Real.pi) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hN : 0 < q * mSide := i.pos
  by_cases hi : i.1 = 0
  · refine ⟨mSide, ?_⟩
    have hpred : (periodicPred i).1 = q * mSide - 1 := by
      rw [periodicPred_val, hi, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN zero_lt_one)]
    have hsub : ((q * mSide - 1 : ℕ) : ℝ) = (q : ℝ) * (mSide : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_mul, Nat.cast_one]
    rw [hpred, hi, hsub, Nat.cast_zero]; field_simp; ring
  · refine ⟨0, ?_⟩
    have hpred : (periodicPred i).1 = i.1 - 1 := by
      rw [periodicPred_val, show i.1 + (q * mSide - 1) = (i.1 - 1) + q * mSide by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpred, Nat.cast_sub (Nat.pos_of_ne_zero hi), Nat.cast_one, Nat.cast_zero, zero_mul,
      add_zero]

/-- Exact constant-conductivity eigenvalue equation for `cosMode`:
`A_h *ᵥ cosMode q mSide = ((2 * a₀ / Δx ^ 2) * (cos(2π / q) - 1)) • cosMode q mSide`. -/
theorem latticeLaplacian_const_mulVec_cosMode (q mSide : ℕ) (a₀ Δx : ℝ) :
    latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx *ᵥ cosMode q mSide =
      ((2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)) • cosMode q mSide := by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hq_pos : 0 < q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    subst hq_eq; exact Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
  obtain ⟨k₁, hk₁⟩ := periodicSucc_angle_eq hq_pos i
  obtain ⟨k₂, hk₂⟩ := periodicPred_angle_eq hq_pos i
  rw [latticeLaplacian_const_mulVec, Pi.smul_apply, smul_eq_mul, cosMode_apply_finProd,
    cosMode_apply_finProd, cosMode_apply_finProd, cosMode_apply_finProd, cosMode_apply_finProd,
    show Real.cos (2 * Real.pi * ((periodicSucc i).1 : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * ((i.1 : ℝ) + 1) / (q : ℝ)) by rw [hk₁, Real.cos_add_nat_mul_two_pi],
    show Real.cos (2 * Real.pi * ((periodicPred i).1 : ℝ) / (q : ℝ)) =
      Real.cos (2 * Real.pi * ((i.1 : ℝ) - 1) / (q : ℝ)) by rw [hk₂, Real.cos_add_nat_mul_two_pi]]
  let α : ℝ := 2 * Real.pi * (i.1 : ℝ) / (q : ℝ)
  let β : ℝ := 2 * Real.pi / (q : ℝ)
  rw [show 2 * Real.pi * ((i.1 : ℝ) + 1) / (q : ℝ) = α + β by dsimp [α, β]; ring,
    show 2 * Real.pi * ((i.1 : ℝ) - 1) / (q : ℝ) = α - β by dsimp [α, β]; ring,
    Real.cos_add, Real.cos_sub]
  change (a₀ / Δx ^ 2) * ((Real.cos α * Real.cos β - Real.sin α * Real.sin β) +
      (Real.cos α * Real.cos β + Real.sin α * Real.sin β) + Real.cos α + Real.cos α -
      4 * Real.cos α) = (2 * a₀ / Δx ^ 2) * (Real.cos β - 1) * Real.cos α
  ring

end CosMode

/-! ### 3. Unobservability of Constant-Coefficient Heat and Wave Equations (Theorem 6) -/

section NoObservability

private lemma mulVec_map_ofReal {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    (M.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (v j : ℂ)) = fun i ↦ ((M *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma mulVec_exp_smul_eq_zero_of_unobservable {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) {v : n → ℝ}
    (hv : v ∈ Matrix.unobservableSubmodule A C) (t : ℝ) :
    C *ᵥ (NormedSpace.exp (t • A) *ᵥ v) = 0 := by
  have hk : ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0 := Matrix.mem_unobservableSubmodule_iff.mp hv
  ext i
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : n,
      HasSum (fun k : ℕ ↦ C i j * ∑ m : n, ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k) j m) * v m)
        (C i j * (NormedSpace.exp (t • A) *ᵥ v) j) := fun j ↦ by
    have hrow : HasSum (fun k : ℕ ↦ ∑ m : n, ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k) j m) * v m)
        ((NormedSpace.exp (t • A) *ᵥ v) j) :=
      hasSum_sum fun m _ ↦ (Matrix.exp_series_hasSum_exp_apply (t • A) j m).mul_right (v m)
    exact hrow.mul_left (C i j)
  have hsum :
      HasSum (fun k : ℕ ↦ ∑ j : n, C i j * ∑ m : n, ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k) j m) * v m)
        (∑ j : n, C i j * (NormedSpace.exp (t • A) *ᵥ v) j) :=
    hasSum_sum fun j _ ↦ hterm j
  have hzero : ∀ k : ℕ,
      (∑ j : n, C i j * ∑ m : n, ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k) j m) * v m) = 0 := by
    intro k
    have hinner :
        (∑ j : n, C i j * ∑ m : n, ((k.factorial⁻¹ : ℚ) • ((t • A) ^ k) j m) * v m) =
          ((k.factorial⁻¹ : ℚ) : ℝ) * (t ^ k) * ((C * A ^ k) *ᵥ v) i := by
      simp_rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Rat.smul_def, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hinner, hk k, Pi.zero_apply, mul_zero]
  simp only [hzero] at hsum
  exact hsum.unique hasSum_zero

private lemma cosMode_mem_unobservableSubmodule_heat {q : ℕ} (hq : 2 ≤ q) (mSide : ℕ)
    (a₀ Δx : ℝ) : cosMode q mSide ∈ Matrix.unobservableSubmodule
      (latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx) (patchAvgMatrix q mSide) := by
  rw [Matrix.mem_unobservableSubmodule_iff]
  let lam : ℝ := (2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)
  have hpow : ∀ k : ℕ, (latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx) ^ k *ᵥ
      cosMode q mSide = (lam ^ k) • cosMode q mSide := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        latticeLaplacian_const_mulVec_cosMode, smul_smul]
      dsimp only [lam]; rw [show lam ^ k * lam = lam ^ (k + 1) by ring]
  intro k
  rw [← Matrix.mulVec_mulVec, hpow k, Matrix.mulVec_smul,
    patchAvgMatrix_mulVec_cosMode_eq_zero hq mSide, smul_zero]

private lemma elim_cosMode_mem_unobservableSubmodule_wave {q : ℕ} (hq : 2 ≤ q) (mSide : ℕ)
    (a₀ Δx : ℝ) :
    Sum.elim (cosMode q mSide) (0 : Fin ((q * mSide) * (q * mSide)) → ℝ) ∈
      Matrix.unobservableSubmodule
        (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx) (wavePatchAvgMatrix q mSide) := by
  rw [Matrix.mem_unobservableSubmodule_iff]
  let lam : ℝ := (2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)
  have hpow : ∀ k : ℕ, ∃ α β : ℝ, (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx) ^ k *ᵥ
      Sum.elim (cosMode q mSide) 0 = Sum.elim (α • cosMode q mSide) (β • cosMode q mSide) := by
    intro k; induction k with
    | zero => refine ⟨1, 0, ?_⟩; ext (i | i) <;> simp
    | succ k ih =>
      rcases ih with ⟨α, β, ih⟩; refine ⟨β, α * lam, ?_⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, waveMatrix_mulVec, Matrix.mulVec_smul,
        latticeLaplacian_const_mulVec_cosMode, smul_smul]
  intro k; rcases hpow k with ⟨α, β, hk⟩
  rw [← Matrix.mulVec_mulVec, hk, wavePatchAvgMatrix_mulVec, Matrix.mulVec_smul,
    patchAvgMatrix_mulVec_cosMode_eq_zero hq mSide, smul_zero]

/-- **Heat-equation eigenvalue sign**: for `q ≥ 2`, `a₀ > 0`, and `Δx ≠ 0`, the constant-
conductivity Laplacian eigenvalue on `cosMode q mSide` is strictly negative. -/
theorem heatConstEig_neg {q : ℕ} (hq : 2 ≤ q) {a₀ Δx : ℝ} (ha₀ : 0 < a₀) (hΔx : Δx ≠ 0) :
    (2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1) < 0 :=
  mul_neg_of_pos_of_neg (div_pos (by linarith) (sq_pos_of_ne_zero hΔx))
    (sub_neg.mpr (cos_two_pi_div_lt_one hq))

/-- **Unobservability of the constant-conductivity periodic heat equation**: for any `q ≥ 2`,
`mSide ≥ 1`, constant conductivity `a₀`, and spacing `Δx`, the heat system
`(latticeLaplacian (fun _ ↦ a₀) Δx, patchAvgMatrix q mSide)` is not observable, and
`cosMode q mSide` is nonzero with zero output for all `t : ℝ`. -/
theorem heat_const_not_observable {q mSide : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ mSide) (a₀ Δx : ℝ) :
    ¬ Matrix.IsObservable
        (latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx) (patchAvgMatrix q mSide) ∧
      (cosMode q mSide ≠ 0 ∧ ∀ t : ℝ, patchAvgMatrix q mSide *ᵥ
        (NormedSpace.exp (t • latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx) *ᵥ
          cosMode q mSide) = 0) := by
  have hne : cosMode q mSide ≠ 0 := cosMode_ne_zero (Nat.le_trans (by decide : 1 ≤ 2) hq) hm
  let A := latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx
  let C := patchAvgMatrix q mSide
  let vℂ : Fin ((q * mSide) * (q * mSide)) → ℂ := fun k ↦ (cosMode q mSide k : ℂ)
  let lam : ℝ := (2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)
  have hvℂ_ne : vℂ ≠ 0 := fun h0 ↦ hne (funext fun k ↦ Complex.ofReal_eq_zero.mp (congrFun h0 k))
  have hAvℂ : (A.map (algebraMap ℝ ℂ)) *ᵥ vℂ = (lam : ℂ) • vℂ := by
    dsimp only [A, vℂ]; rw [mulVec_map_ofReal, latticeLaplacian_const_mulVec_cosMode]
    ext k; simp [lam]
  have hCvℂ : (C.map (algebraMap ℝ ℂ)) *ᵥ vℂ = 0 := by
    dsimp only [C, vℂ]; rw [mulVec_map_ofReal, patchAvgMatrix_mulVec_cosMode_eq_zero hq mSide]; rfl
  have hnobs : ¬ Matrix.IsObservable A C := fun hobs ↦
    Matrix.isObservable_real_iff_pbh.mp hobs (lam : ℂ) vℂ hvℂ_ne hAvℂ hCvℂ
  refine ⟨hnobs, hne, fun t ↦ mulVec_exp_smul_eq_zero_of_unobservable A C
    (cosMode_mem_unobservableSubmodule_heat hq mSide a₀ Δx) t⟩

/-- Explicit complex PBH eigenvector `(cosMode, i √(-λ) • cosMode)` of `waveMatrix` annihilated by
`wavePatchAvgMatrix` whenever `q ≥ 2`, `mSide ≥ 1`, and `a₀ ≥ 0` (collapsing to `(cosMode, 0)` when
`a₀ = 0`). -/
theorem wave_const_complex_eigenvector {q mSide : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ mSide)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (Δx : ℝ) :
    let lam : ℝ := (2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)
    let μ : ℂ := Complex.I * (Real.sqrt (-lam) : ℂ)
    let cℂ : Fin ((q * mSide) * (q * mSide)) → ℂ := fun k ↦ (cosMode q mSide k : ℂ)
    let v : Fin ((q * mSide) * (q * mSide)) ⊕ Fin ((q * mSide) * (q * mSide)) → ℂ :=
      Sum.elim cℂ (μ • cℂ)
    v ≠ 0 ∧
      (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx).map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧
      (wavePatchAvgMatrix q mSide).map (algebraMap ℝ ℂ) *ᵥ v = 0 := by
  intro lam μ cℂ v
  have hne_real : cosMode q mSide ≠ 0 :=
    cosMode_ne_zero (Nat.le_trans (by decide : 1 ≤ 2) hq) hm
  have hcℂ_ne : cℂ ≠ 0 :=
    fun h0 ↦ hne_real (funext fun k ↦ Complex.ofReal_eq_zero.mp (congrFun h0 k))
  have hv_ne : v ≠ 0 := by
    intro h0; apply hcℂ_ne; ext k; simpa [v] using congrFun h0 (Sum.inl k)
  have hlam_nonpos : lam ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (sq_nonneg Δx))
      (sub_nonpos.mpr (cos_two_pi_div_lt_one hq).le)
  have hμ_sq : μ ^ 2 = (lam : ℂ) := by
    dsimp [μ]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hlam_nonpos)]
    push_cast; ring
  have hAcℂ :
      ((latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx).map (algebraMap ℝ ℂ)) *ᵥ cℂ =
        (lam : ℂ) • cℂ := by
    dsimp only [cℂ]
    rw [mulVec_map_ofReal, latticeLaplacian_const_mulVec_cosMode]
    ext k; simp [lam]
  have hAv :
      (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx).map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    dsimp only [v]
    rw [waveMatrix_map_ofReal_mulVec, hAcℂ, ← hμ_sq, sq, ← smul_smul]
    ext (k | k) <;> simp [μ, mul_assoc]
  have hCv : (wavePatchAvgMatrix q mSide).map (algebraMap ℝ ℂ) *ᵥ v = 0 := by
    dsimp only [v, cℂ]
    rw [wavePatchAvgMatrix_map_ofReal_mulVec, mulVec_map_ofReal,
      patchAvgMatrix_mulVec_cosMode_eq_zero hq mSide]
    rfl
  exact ⟨hv_ne, hAv, hCv⟩

/-- **Unobservability of the constant-conductivity periodic wave equation**: for any `q ≥ 2`,
`mSide ≥ 1`, nonnegative constant conductivity `a₀ ≥ 0`, and grid step `Δx`, the first-order
wave system `(waveMatrix (fun _ ↦ a₀) Δx, wavePatchAvgMatrix q mSide)` is not observable
(certified via complex PBH on `wave_const_complex_eigenvector`), and
`(cosMode q mSide, 0)` is nonzero with identically zero patch-averaged output for all `t : ℝ`. -/
theorem wave_const_not_observable {q mSide : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ mSide)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (Δx : ℝ) :
    ¬ Matrix.IsObservable
        (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx) (wavePatchAvgMatrix q mSide) ∧
      (Sum.elim (cosMode q mSide) (0 : Fin ((q * mSide) * (q * mSide)) → ℝ) ≠ 0 ∧
        ∀ t : ℝ,
          wavePatchAvgMatrix q mSide *ᵥ
            (NormedSpace.exp (t • waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx) *ᵥ
              Sum.elim (cosMode q mSide) 0) = 0) := by
  obtain ⟨hv_ne, hAv, hCv⟩ := wave_const_complex_eigenvector hq hm ha₀ Δx
  have hnobs : ¬ Matrix.IsObservable
      (waveMatrix (N := q * mSide) (fun _ ↦ a₀) Δx) (wavePatchAvgMatrix q mSide) := fun hobs ↦
    Matrix.isObservable_real_iff_pbh.mp hobs _ _ hv_ne hAv hCv
  have hinl_ne : Sum.elim (cosMode q mSide) (0 : Fin ((q * mSide) * (q * mSide)) → ℝ) ≠ 0 := by
    have hcos_ne := cosMode_ne_zero (Nat.le_trans (by decide : 1 ≤ 2) hq) hm
    intro h0; apply hcos_ne; ext k; simpa using congrFun h0 (Sum.inl k)
  refine ⟨hnobs, hinl_ne, fun t ↦ ?_⟩
  exact mulVec_exp_smul_eq_zero_of_unobservable _ _
    (elim_cosMode_mem_unobservableSubmodule_wave hq mSide a₀ Δx) t

end NoObservability

/-! ### 4. Erratum 4: Sine-Ansatz Proof-Step Counterexample -/

section SineErratum

/-- Constant-conductivity grid sine mode `(i, j) ↦ sin(2π i / q)` on `Fin ((q * mSide) ^ 2)`. -/
def sinMode (q mSide : ℕ) : Fin ((q * mSide) * (q * mSide)) → ℝ :=
  fun k ↦ Real.sin (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ))

/-- Definitional unfolding of `sinMode`. -/
theorem sinMode_def (q mSide : ℕ) :
    sinMode q mSide =
      fun k ↦ Real.sin (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ)) := rfl

@[simp, grind =]
theorem sinMode_apply (q mSide : ℕ) (k : Fin ((q * mSide) * (q * mSide))) :
    sinMode q mSide k = Real.sin (2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / (q : ℝ)) :=
  rfl

/-- Grid-coordinate evaluation of `sinMode`. -/
theorem sinMode_apply_finProd (q mSide : ℕ) (i j : Fin (q * mSide)) :
    sinMode q mSide (finProdFinEquiv (i, j)) = Real.sin (2 * Real.pi * (i.1 : ℝ) / (q : ℝ)) := by
  simp

/-- At patch side `q = 2`, `sinMode 2 mSide` vanishes identically for all `mSide`. -/
theorem sinMode_two_eq_zero (mSide : ℕ) : sinMode 2 mSide = 0 := by
  ext k
  rw [sinMode_apply, Pi.zero_apply]
  have harg : 2 * Real.pi * ((finProdFinEquiv.symm k).1.1 : ℝ) / ((2 : ℕ) : ℝ) =
      (((finProdFinEquiv.symm k).1.1 : ℕ) : ℝ) * Real.pi := by norm_num; ring
  rw [harg, Real.sin_nat_mul_pi]

/-- For every patch size `q ≥ 2`, `patchAvgMatrix` annihilates `sinMode`. -/
theorem patchAvgMatrix_mulVec_sinMode_eq_zero {q : ℕ} (hq : 2 ≤ q) (mSide : ℕ) :
    patchAvgMatrix q mSide *ᵥ sinMode q mSide = 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine patchAvgMatrix_mulVec_xPeriodic_eq_zero hq mSide
    (fun i ↦ Real.sin (2 * Real.pi * (i : ℝ) / (q : ℝ))) (fun p r ↦ ?_) (sum_sin_two_pi_div hq)
  rw [show 2 * Real.pi * ((q * p + r : ℕ) : ℝ) / (q : ℝ) =
      2 * Real.pi * (r : ℝ) / (q : ℝ) + (p : ℕ) * (2 * Real.pi) by push_cast; field_simp; ring,
    Real.sin_add_nat_mul_two_pi]

/-- Constant-conductivity eigenvalue equation for `sinMode`. -/
theorem latticeLaplacian_const_mulVec_sinMode (q mSide : ℕ) (a₀ Δx : ℝ) :
    latticeLaplacian (N := q * mSide) (fun _ ↦ a₀) Δx *ᵥ sinMode q mSide =
      ((2 * a₀ / Δx ^ 2) * (Real.cos (2 * Real.pi / (q : ℝ)) - 1)) • sinMode q mSide := by
  ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hq_pos : 0 < q := by
    by_contra hq0; have hq_eq : q = 0 := by omega
    subst hq_eq; exact Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
  obtain ⟨k₁, hk₁⟩ := periodicSucc_angle_eq hq_pos i
  obtain ⟨k₂, hk₂⟩ := periodicPred_angle_eq hq_pos i
  rw [latticeLaplacian_const_mulVec, Pi.smul_apply, smul_eq_mul, sinMode_apply_finProd,
    sinMode_apply_finProd, sinMode_apply_finProd, sinMode_apply_finProd, sinMode_apply_finProd,
    show Real.sin (2 * Real.pi * ((periodicSucc i).1 : ℝ) / (q : ℝ)) =
      Real.sin (2 * Real.pi * ((i.1 : ℝ) + 1) / (q : ℝ)) by rw [hk₁, Real.sin_add_nat_mul_two_pi],
    show Real.sin (2 * Real.pi * ((periodicPred i).1 : ℝ) / (q : ℝ)) =
      Real.sin (2 * Real.pi * ((i.1 : ℝ) - 1) / (q : ℝ)) by rw [hk₂, Real.sin_add_nat_mul_two_pi]]
  let α : ℝ := 2 * Real.pi * (i.1 : ℝ) / (q : ℝ)
  let β : ℝ := 2 * Real.pi / (q : ℝ)
  rw [show 2 * Real.pi * ((i.1 : ℝ) + 1) / (q : ℝ) = α + β by dsimp [α, β]; ring,
    show 2 * Real.pi * ((i.1 : ℝ) - 1) / (q : ℝ) = α - β by dsimp [α, β]; ring,
    Real.sin_add, Real.sin_sub]
  change (a₀ / Δx ^ 2) * ((Real.sin α * Real.cos β + Real.cos α * Real.sin β) +
      (Real.sin α * Real.cos β - Real.cos α * Real.sin β) + Real.sin α + Real.sin α -
      4 * Real.sin α) = (2 * a₀ / Δx ^ 2) * (Real.cos β - 1) * Real.sin α
  ring

/-- **Sine-ansatz proof-step counterexample**:
1. For `q = 2` (and every `mSide`), the sine mode vanishes identically (`sinMode 2 mSide = 0`).
2. For `q = 3, mSide = 1, a₀ = 1, Δx = 1`, `sinMode 3 1 ≠ 0` and is an `A_h`-eigenvector with
   eigenvalue `lam = -3`, yet `(sinMode 3 1, lam • sinMode 3 1)` is NOT an eigenvector of
   `waveMatrix (fun _ ↦ 1) 1` for any scalar `μ : ℂ`. -/
theorem wave_sin_proof_step_counterexample :
    (∀ mSide : ℕ, sinMode 2 mSide = 0) ∧
      (let lam : ℝ := (2 * (1 : ℝ) / 1 ^ 2) * (Real.cos (2 * Real.pi / (3 : ℕ)) - 1)
       let s : Fin ((3 * 1) * (3 * 1)) → ℝ := sinMode 3 1
       let v : Fin ((3 * 1) * (3 * 1)) ⊕ Fin ((3 * 1) * (3 * 1)) → ℂ :=
         Sum.elim (fun k ↦ (s k : ℂ)) (fun k ↦ ((lam • s) k : ℂ))
       s ≠ 0 ∧ lam = -3 ∧
         latticeLaplacian (N := 3 * 1) (fun _ ↦ 1) 1 *ᵥ s = lam • s ∧
         ∀ μ : ℂ, (waveMatrix (N := 3 * 1) (fun _ ↦ 1) 1).map (algebraMap ℝ ℂ) *ᵥ v ≠ μ • v) := by
  refine ⟨sinMode_two_eq_zero, ?_⟩
  intro lam s v
  have hcos : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hlam : lam = -3 := by dsimp only [lam]; rw [hcos]; norm_num
  let i₁ : Fin (3 * 1) := ⟨1, by decide⟩
  let k₁ : Fin ((3 * 1) * (3 * 1)) := finProdFinEquiv (i₁, ⟨0, by decide⟩)
  have hs_k₁_pos : 0 < s k₁ := by
    dsimp only [s, k₁]
    rw [sinMode_apply_finProd, show 2 * Real.pi * (i₁.1 : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi / 3 by
      norm_num [i₁]]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hAh : latticeLaplacian (N := 3 * 1) (fun _ ↦ 1) 1 *ᵥ s = lam • s :=
    latticeLaplacian_const_mulVec_sinMode 3 1 1 1
  refine ⟨fun h0 ↦ hs_k₁_pos.ne' (congrFun h0 k₁), hlam, hAh, fun μ heig ↦ ?_⟩
  have hinl := congrFun heig (Sum.inl k₁)
  have hinr := congrFun heig (Sum.inr k₁)
  rw [waveMatrix_map_ofReal_mulVec] at hinl hinr
  have hsk₁_ne : (s k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_k₁_pos.ne'
  have hμ_eq : μ = (-3 : ℂ) := by
    have hinl' : ((lam * s k₁ : ℝ) : ℂ) = μ * (s k₁ : ℂ) := by simpa [v] using hinl
    rw [hlam] at hinl'; push_cast at hinl'; exact (mul_right_cancel₀ hsk₁_ne hinl').symm
  have hAhℂ : ((latticeLaplacian (N := 3 * 1) (fun _ ↦ 1) 1).map (algebraMap ℝ ℂ) *ᵥ
      (fun k ↦ (s k : ℂ))) k₁ = (-3 : ℂ) * (s k₁ : ℂ) := by
    rw [mulVec_map_ofReal, hAh, hlam]; simp
  have hinr' : (-3 : ℂ) * (s k₁ : ℂ) = μ * ((-3 : ℂ) * (s k₁ : ℂ)) := by
    have htmp : ((latticeLaplacian (N := 3 * 1) (fun _ ↦ 1) 1).map (algebraMap ℝ ℂ) *ᵥ
        (fun k ↦ (s k : ℂ))) k₁ = μ * ((lam * s k₁ : ℝ) : ℂ) := by simpa [v] using hinr
    rw [hAhℂ, hlam] at htmp; push_cast at htmp; exact htmp
  rw [hμ_eq] at hinr'
  have hcontra : (-3 : ℂ) = 9 := mul_right_cancel₀ hsk₁_ne (hinr'.trans (by ring))
  norm_num at hcontra

end SineErratum

/-! ### 5. Concrete `2 × 2` Witness and `q = 1` Sharpness -/

section Witnesses

/-- Concrete `q = 2, mSide = 1` (`2 × 2` periodic lattice, `a₀ = 1, Δx = 1`) unobservability
witness for both the heat and wave systems. -/
theorem heat_wave_const_witness_two_two :
    cosMode 2 1 ≠ 0 ∧
      patchAvgMatrix 2 1 *ᵥ cosMode 2 1 = 0 ∧
      latticeLaplacian (N := 2 * 1) (fun _ ↦ 1) 1 *ᵥ cosMode 2 1 = (-4 : ℝ) • cosMode 2 1 ∧
      ¬ Matrix.IsObservable (latticeLaplacian (N := 2 * 1) (fun _ ↦ 1) 1) (patchAvgMatrix 2 1) ∧
      ¬ Matrix.IsObservable (waveMatrix (N := 2 * 1) (fun _ ↦ 1) 1) (wavePatchAvgMatrix 2 1) ∧
      (let cℂ : Fin ((2 * 1) * (2 * 1)) → ℂ := fun k ↦ (cosMode 2 1 k : ℂ)
       let v : Fin ((2 * 1) * (2 * 1)) ⊕ Fin ((2 * 1) * (2 * 1)) → ℂ :=
         Sum.elim cℂ ((2 * Complex.I) • cℂ)
       v ≠ 0 ∧
         (waveMatrix (N := 2 * 1) (fun _ ↦ 1) 1).map (algebraMap ℝ ℂ) *ᵥ v = (2 * Complex.I) • v ∧
         (wavePatchAvgMatrix 2 1).map (algebraMap ℝ ℂ) *ᵥ v = 0) := by
  have hq : (2 : ℕ) ≤ 2 := le_rfl
  have hm : (1 : ℕ) ≤ 1 := le_rfl
  have hcos2 : Real.cos (2 * Real.pi / ((2 : ℕ) : ℝ)) = -1 := by
    rw [show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by norm_num, Real.cos_pi]
  have hlap :
      latticeLaplacian (N := 2 * 1) (fun _ ↦ 1) 1 *ᵥ cosMode 2 1 = (-4 : ℝ) • cosMode 2 1 := by
    have h := latticeLaplacian_const_mulVec_cosMode 2 1 1 1
    rw [hcos2] at h; norm_num at h; rw [← neg_smul] at h; exact h
  refine ⟨cosMode_ne_zero (q := 2) (mSide := 1) (by omega) hm,
    patchAvgMatrix_mulVec_cosMode_eq_zero hq 1, hlap,
    (heat_const_not_observable hq hm (1 : ℝ) (1 : ℝ)).1,
    (wave_const_not_observable hq hm (a₀ := (1 : ℝ)) zero_le_one (1 : ℝ)).1, ?_⟩
  have hcomp := wave_const_complex_eigenvector hq hm (a₀ := (1 : ℝ)) zero_le_one (1 : ℝ)
  have hlam : (2 * (1 : ℝ) / 1 ^ 2) * (Real.cos (2 * Real.pi / ((2 : ℕ) : ℝ)) - 1) = -4 := by
    rw [hcos2]; norm_num
  have hμ :
      Complex.I * (Real.sqrt (-((2 * (1 : ℝ) / 1 ^ 2) *
        (Real.cos (2 * Real.pi / ((2 : ℕ) : ℝ)) - 1))) : ℂ) = 2 * Complex.I := by
    rw [hlam, show (-(-4 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast; ring
  dsimp only at hcomp; simpa only [hμ] using hcomp

/-- Sharpness of `2 ≤ q`: when `q = 1`, `patchAvgMatrix 1 mSide` is a coordinate reindexing of
the identity, so the heat system is observable for every `mSide : ℕ`, `a₀ : ℝ`, and `Δx : ℝ`. -/
theorem heat_const_observable_of_q_one (mSide : ℕ) (a₀ Δx : ℝ) :
    Matrix.IsObservable
      (latticeLaplacian (N := 1 * mSide) (fun _ ↦ a₀) Δx) (patchAvgMatrix 1 mSide) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  rw [pow_zero, Matrix.mul_one, patchAvgMatrix_one_mulVec] at h0
  ext k
  simpa using congrFun h0 ((finCongr (by simp : (1 * mSide) * (1 * mSide) = mSide * mSide)) k)

end Witnesses

end Papers.arxiv_2507_04898

end
