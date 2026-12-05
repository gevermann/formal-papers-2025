module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2512_13920.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Transition Matrix Jordan Structure and Jury Contraction

Mode-level `2 × 2` transition matrices, stacked `2(K - 1)d × 2(K - 1)d` transition matrices,
permutation block-diagonalization, Case 1 / Case 2 Jordan similarity, real Jury-stability
contraction (`‖𝒯‖ < 1`), strategy guarantees, and boundary counterexamples.

## Main declarations

* `stackTwoVec`, `fstTwoVec`, `sndTwoVec`, `norm_stackTwoVec_sq`, `modeTransitionMat`,
  `transitionMat`, `matAct_transitionMat_stackTwoVec`: two-block Euclidean stacking, `2 × 2` mode
  matrix `G_i`, and `2 m d × 2 m d` transition matrix `𝒫`.
* `transitionPermEquiv`, `transitionPermMat`, `transitionPermMat_conj_transitionMat`: orthogonal
  permutation conjugation `Π 𝒫 Πᵀ = blkdiag{G_i} ⊗ I_d`.
* `modeDiscriminant`, `modeTransitionMat_case1_complex`, `transitionMat_case1_similarity_complex`,
  `jordanBlock2`, `jordanScaleMat`, `scaledJordanBlock2`, `modeRepeatedEig`, `modeJordanBasis`,
  `modeTransitionMat_case2_jordan`, `transitionMat_case2_similarity`: complex Case 1 diagonal
  similarity and real Case 2 Jordan similarity with `diag(1, ε_i)` scaling.
* `TransitionSimilarity`, `IsJuryStableMode`, `exists_transitionSimilarity_of_jury`,
  `exists_transitionSimilarity_gt`, `exists_transitionSimilarity_ed_extra`,
  `exists_transitionSimilarity_ed_extra_of_nonneg`: real similarity bundle with `‖T‖ < 1`.
* `ed_not_similar_real_upperTriangular_counterexample`,
  `ed_extra_norm_gt_one_of_neg_eig_counterexample`: `K = 2` boundary counterexamples.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.2 lines 1356–1487 and
  `\label{tab:matrix_choices}`): `G_{x,i}, G_{y,i}` (lines 1358–1366) and
  `\label{main:lemma:jordan}` (lines 1421–1487).

## Formalization Notes

* Statement discrepancies in `\label{main:lemma:jordan}` (`Part_I_Arxiv.tex`, lines 1444–1486,
  `arXiv:2512.13920v1`):
  1. For `W = [[3/4, 1/4], [1/4, 3/4]]` (`λ_2 = 1/2`) under ED/EXTRA, `Δ = -1 < 0` and
     `ed_not_similar_real_upperTriangular_counterexample` proves `G` is not real-similar to any
     real upper-triangular `2 × 2` matrix; `exists_transitionSimilarity_of_jury` resolves `Δ_i < 0`
     and mixed modes over `ℝ` via conformal blocks `[[α, ω], [-ω, α]]`.
  2. For `W = [[1/4, 3/4], [3/4, 1/4]]` (`λ_2 = -1/2`) under ED/EXTRA,
     `ed_extra_norm_gt_one_of_neg_eig_counterexample` proves `1 < ‖Q⁻¹ G Q‖` for every invertible
     real `Q`; `exists_transitionSimilarity_ed_extra` establishes the sharp bound `-1/3 < λ_i`.
-/

public section

namespace Papers.arxiv_2512_13920

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator Kronecker

noncomputable section

/-! ### 1. Block-Two Euclidean Space and Mode / Full Transition Matrices -/

section TwoVec

variable {ι : Type*}

/-- Stacks two Euclidean vectors `u, v ∈ EuclideanSpace ℝ ι` into `EuclideanSpace ℝ (Fin 2 × ι)`. -/
def stackTwoVec (u v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin 2 × ι) :=
  WithLp.toLp 2 fun ⟨r, q⟩ ↦ if r = 0 then u.ofLp q else v.ofLp q
theorem stackTwoVec_def (u v : EuclideanSpace ℝ ι) :
    stackTwoVec u v = WithLp.toLp 2 fun ⟨r, q⟩ ↦ if r = 0 then u.ofLp q else v.ofLp q := by rfl

/-- Extracts the top (`r = 0`) Euclidean block from `w ∈ EuclideanSpace ℝ (Fin 2 × ι)`. -/
def fstTwoVec (w : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun q ↦ w.ofLp (0, q)
theorem fstTwoVec_def (w : EuclideanSpace ℝ (Fin 2 × ι)) :
    fstTwoVec w = WithLp.toLp 2 fun q ↦ w.ofLp (0, q) := by rfl

/-- Extracts the bottom (`r = 1`) Euclidean block from `w ∈ EuclideanSpace ℝ (Fin 2 × ι)`. -/
def sndTwoVec (w : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun q ↦ w.ofLp (1, q)
theorem sndTwoVec_def (w : EuclideanSpace ℝ (Fin 2 × ι)) :
    sndTwoVec w = WithLp.toLp 2 fun q ↦ w.ofLp (1, q) := by rfl

section SimpAPI

variable (c : ℝ) (u v u₁ v₁ u₂ v₂ : EuclideanSpace ℝ ι)
  (w w₁ w₂ : EuclideanSpace ℝ (Fin 2 × ι)) (q : ι)

@[simp, grind =] theorem stackTwoVec_zero_apply : stackTwoVec u v (0, q) = u q := by rfl
@[simp, grind =] theorem stackTwoVec_one_apply : stackTwoVec u v (1, q) = v q := by rfl
@[simp, grind =] theorem fstTwoVec_apply : fstTwoVec w q = w (0, q) := by rfl
@[simp, grind =] theorem sndTwoVec_apply : sndTwoVec w q = w (1, q) := by rfl
@[simp, grind =] theorem fstTwoVec_stackTwoVec : fstTwoVec (stackTwoVec u v) = u := by ext; rfl
@[simp, grind =] theorem sndTwoVec_stackTwoVec : sndTwoVec (stackTwoVec u v) = v := by ext; rfl
@[simp, grind =] theorem stackTwoVec_fst_snd : stackTwoVec (fstTwoVec w) (sndTwoVec w) = w := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem stackTwoVec_zero : stackTwoVec (0 : EuclideanSpace ℝ ι) 0 = 0 := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem stackTwoVec_add :
    stackTwoVec (u₁ + u₂) (v₁ + v₂) = stackTwoVec u₁ v₁ + stackTwoVec u₂ v₂ := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem stackTwoVec_sub :
    stackTwoVec (u₁ - u₂) (v₁ - v₂) = stackTwoVec u₁ v₁ - stackTwoVec u₂ v₂ := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem stackTwoVec_neg : stackTwoVec (-u) (-v) = -stackTwoVec u v := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem stackTwoVec_smul : stackTwoVec (c • u) (c • v) = c • stackTwoVec u v := by
  ext ⟨r, _⟩; fin_cases r <;> rfl
@[simp, grind =] theorem fstTwoVec_zero :
    fstTwoVec (0 : EuclideanSpace ℝ (Fin 2 × ι)) = 0 := by ext; rfl
@[simp, grind =] theorem fstTwoVec_add :
    fstTwoVec (w₁ + w₂) = fstTwoVec w₁ + fstTwoVec w₂ := by ext; rfl
@[simp, grind =] theorem fstTwoVec_sub :
    fstTwoVec (w₁ - w₂) = fstTwoVec w₁ - fstTwoVec w₂ := by ext; rfl
@[simp, grind =] theorem fstTwoVec_neg : fstTwoVec (-w) = -fstTwoVec w := by ext; rfl
@[simp, grind =] theorem fstTwoVec_smul : fstTwoVec (c • w) = c • fstTwoVec w := by ext; rfl
@[simp, grind =] theorem sndTwoVec_zero :
    sndTwoVec (0 : EuclideanSpace ℝ (Fin 2 × ι)) = 0 := by ext; rfl
@[simp, grind =] theorem sndTwoVec_add :
    sndTwoVec (w₁ + w₂) = sndTwoVec w₁ + sndTwoVec w₂ := by ext; rfl
@[simp, grind =] theorem sndTwoVec_sub :
    sndTwoVec (w₁ - w₂) = sndTwoVec w₁ - sndTwoVec w₂ := by ext; rfl
@[simp, grind =] theorem sndTwoVec_neg : sndTwoVec (-w) = -sndTwoVec w := by ext; rfl
@[simp, grind =] theorem sndTwoVec_smul : sndTwoVec (c • w) = c • sndTwoVec w := by ext; rfl

end SimpAPI

/-- Extensionality for two-block Euclidean vectors via `fstTwoVec` and `sndTwoVec`. -/
theorem twoVec_ext {w₁ w₂ : EuclideanSpace ℝ (Fin 2 × ι)}
    (h₀ : fstTwoVec w₁ = fstTwoVec w₂) (h₁ : sndTwoVec w₁ = sndTwoVec w₂) : w₁ = w₂ := by
  rw [← stackTwoVec_fst_snd w₁, ← stackTwoVec_fst_snd w₂, h₀, h₁]

/-- Squared Euclidean norm decomposition `‖w‖² = ‖fstTwoVec w‖² + ‖sndTwoVec w‖²`. -/
theorem norm_twoVec_sq [Fintype ι] (w : EuclideanSpace ℝ (Fin 2 × ι)) :
    ‖w‖ ^ 2 = ‖fstTwoVec w‖ ^ 2 + ‖sndTwoVec w‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, fstTwoVec_apply, sndTwoVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Pythagorean identity `‖stackTwoVec u v‖² = ‖u‖² + ‖v‖²`. -/
@[simp, grind =] theorem norm_stackTwoVec_sq [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ‖stackTwoVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by simp [norm_twoVec_sq]

end TwoVec

/-- Mode-level `2 × 2` real transition matrix
`G_i = [[λ_{a,i} λ_{c,i} - λ_{b,i}², -λ_{b,i}], [λ_{b,i}, 1]]`
(`Part_I_Arxiv.tex`, lines 1358–1366). -/
def modeTransitionMat (la lc lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then la * lc - lb ^ 2 else -lb) else (if c = 0 then lb else 1)
theorem modeTransitionMat_def (la lc lb : ℝ) : modeTransitionMat la lc lb = Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then la * lc - lb ^ 2 else -lb) else (if c = 0 then lb else 1) := by rfl

@[simp, grind =] theorem modeTransitionMat_zero_zero (la lc lb : ℝ) :
    modeTransitionMat la lc lb 0 0 = la * lc - lb ^ 2 := by rfl
@[simp, grind =] theorem modeTransitionMat_zero_one (la lc lb : ℝ) :
    modeTransitionMat la lc lb 0 1 = -lb := by rfl
@[simp, grind =] theorem modeTransitionMat_one_zero (la lc lb : ℝ) :
    modeTransitionMat la lc lb 1 0 = lb := by rfl
@[simp, grind =] theorem modeTransitionMat_one_one (la lc lb : ℝ) :
    modeTransitionMat la lc lb 1 1 = 1 := by rfl

/-- Trace of `modeTransitionMat la lc lb` equals `la * lc - lb² + 1`. -/
@[simp] theorem trace_modeTransitionMat (la lc lb : ℝ) :
    (modeTransitionMat la lc lb).trace = la * lc - lb ^ 2 + 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `modeTransitionMat la lc lb` equals `la * lc`. -/
@[simp] theorem det_modeTransitionMat (la lc lb : ℝ) :
    (modeTransitionMat la lc lb).det = la * lc := by rw [Matrix.det_fin_two]; simp; ring

/-- Full `2 m d × 2 m d` block transition matrix `𝒫 = [[Λ̂_a Λ̂_c - Λ̂_b², -Λ̂_b], [Λ̂_b, I_{m d}]]`
(`\label{main:lemma:jordan}`, lines 1425–1432, with `m = K - 1`). -/
def transitionMat {m : ℕ} (la lc lb : Fin m → ℝ) (d : ℕ) :
    Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) ℝ :=
  Matrix.of fun ⟨r, i₁, j₁⟩ ⟨c, i₂, j₂⟩ ↦
    if i₁ = i₂ ∧ j₁ = j₂ then modeTransitionMat (la i₁) (lc i₁) (lb i₁) r c else 0
theorem transitionMat_def {m : ℕ} (la lc lb : Fin m → ℝ) (d : ℕ) :
    transitionMat la lc lb d = Matrix.of fun ⟨r, i₁, j₁⟩ ⟨c, i₂, j₂⟩ ↦
      if i₁ = i₂ ∧ j₁ = j₂ then modeTransitionMat (la i₁) (lc i₁) (lb i₁) r c else 0 := by rfl
@[simp, grind =] theorem transitionMat_apply {m d : ℕ} (la lc lb : Fin m → ℝ)
    (r c : Fin 2) (i₁ i₂ : Fin m) (j₁ j₂ : Fin d) :
    transitionMat la lc lb d (r, (i₁, j₁)) (c, (i₂, j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then modeTransitionMat (la i₁) (lc i₁) (lb i₁) r c else 0 := by rfl

private lemma sum_prod_ite_eq {m d : ℕ} (i : Fin m) (j : Fin d) (f : Fin m → Fin d → ℝ) :
    (∑ i' : Fin m, ∑ j' : Fin d, if i = i' ∧ j = j' then f i' j' else 0) = f i j := by
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi'])
    (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single j
    (fun j' _ hj' ↦ by simp [Ne.symm hj']) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Action of `transitionMat la lc lb d` on `stackTwoVec u v`, decomposing into mode-diagonal
operations `(Λ̂_a Λ̂_c - Λ̂_b²) u - Λ̂_b v` on the top block and `Λ̂_b u + v` on the bottom. -/
theorem matAct_transitionMat_stackTwoVec {m d : ℕ} (la lc lb : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m × Fin d)) :
    matAct (transitionMat la lc lb d) (stackTwoVec u v) =
      stackTwoVec
        (matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ la q.1 * lc q.1 - lb q.1 ^ 2) u -
          matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ lb q.1) v)
        (matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ lb q.1) u + v) := by
  ext ⟨r, i, j⟩; fin_cases r
  · simp only [Fin.zero_eta, stackTwoVec_zero_apply, PiLp.sub_apply, ofLp_matAct,
      Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      transitionMat_apply, modeTransitionMat_zero_zero, modeTransitionMat_zero_one,
      stackTwoVec_zero_apply, stackTwoVec_one_apply, ite_mul, zero_mul]
    rw [sum_prod_ite_eq, sum_prod_ite_eq]; ring
  · simp only [Fin.mk_one, stackTwoVec_one_apply, PiLp.add_apply, ofLp_matAct,
      Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      transitionMat_apply, modeTransitionMat_one_zero, modeTransitionMat_one_one,
      stackTwoVec_zero_apply, stackTwoVec_one_apply, ite_mul, zero_mul, one_mul]
    rw [sum_prod_ite_eq, sum_prod_ite_eq]

@[simp] theorem fstTwoVec_matAct_transitionMat_stackTwoVec {m d : ℕ} (la lc lb : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m × Fin d)) :
    fstTwoVec (matAct (transitionMat la lc lb d) (stackTwoVec u v)) =
      matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ la q.1 * lc q.1 - lb q.1 ^ 2) u -
        matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ lb q.1) v := by
  rw [matAct_transitionMat_stackTwoVec, fstTwoVec_stackTwoVec]
@[simp] theorem sndTwoVec_matAct_transitionMat_stackTwoVec {m d : ℕ} (la lc lb : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m × Fin d)) :
    sndTwoVec (matAct (transitionMat la lc lb d) (stackTwoVec u v)) =
      matAct (Matrix.diagonal fun q : Fin m × Fin d ↦ lb q.1) u + v := by
  rw [matAct_transitionMat_stackTwoVec, sndTwoVec_stackTwoVec]

/-! ### 2. Permutation Block-Diagonalization (`\label{main:lemma:jordan}`, line 1437) -/

/-- Index equivalence `(r, (i, j)) ↦ ((r, i), j)` aligning `Fin 2 × (Fin m × Fin d)` with
`(Fin 2 × Fin m) × Fin d`. -/
def transitionPermEquiv (m d : ℕ) : (Fin 2 × (Fin m × Fin d)) ≃ ((Fin 2 × Fin m) × Fin d) :=
  (Equiv.prodAssoc (Fin 2) (Fin m) (Fin d)).symm
theorem transitionPermEquiv_def (m d : ℕ) :
    transitionPermEquiv m d = (Equiv.prodAssoc (Fin 2) (Fin m) (Fin d)).symm := by rfl
@[simp, grind =] theorem transitionPermEquiv_apply (m d : ℕ) (r : Fin 2) (i : Fin m) (j : Fin d) :
    transitionPermEquiv m d (r, (i, j)) = ((r, i), j) := by rfl
@[simp, grind =] theorem transitionPermEquiv_symm_apply (m d : ℕ)
    (r : Fin 2) (i : Fin m) (j : Fin d) :
    (transitionPermEquiv m d).symm ((r, i), j) = (r, (i, j)) := by rfl

private def permMat (R : Type*) [Zero R] [One R] (m d : ℕ) :
    Matrix ((Fin 2 × Fin m) × Fin d) (Fin 2 × (Fin m × Fin d)) R :=
  Matrix.of fun p q ↦ if transitionPermEquiv m d q = p then 1 else 0

/-- Orthogonal permutation matrix `Π` reindexing `Fin 2 × (Fin m × Fin d)` into
`(Fin 2 × Fin m) × Fin d` (`\label{main:lemma:jordan}`, line 1437). -/
def transitionPermMat (m d : ℕ) : Matrix ((Fin 2 × Fin m) × Fin d) (Fin 2 × (Fin m × Fin d)) ℝ :=
  permMat ℝ m d
theorem transitionPermMat_def (m d : ℕ) : transitionPermMat m d =
    Matrix.of fun p q ↦ if transitionPermEquiv m d q = p then 1 else 0 := by rfl
@[simp] theorem transitionPermMat_apply (m d : ℕ)
    (p : (Fin 2 × Fin m) × Fin d) (q : Fin 2 × (Fin m × Fin d)) :
    transitionPermMat m d p q = if transitionPermEquiv m d q = p then 1 else 0 := by rfl

private lemma permMat_mul_transpose (R : Type*) [Semiring R] (m d : ℕ) :
    permMat R m d * (permMat R m d)ᵀ = 1 := by
  ext p₁ p₂
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((transitionPermEquiv m d).symm p₁)
    (fun q _ hq ↦ by simp [show transitionPermEquiv m d q ≠ p₁ from fun h ↦
      hq ((transitionPermEquiv m d).eq_symm_apply.mpr h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma transpose_mul_permMat (R : Type*) [Semiring R] (m d : ℕ) :
    (permMat R m d)ᵀ * permMat R m d = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (transitionPermEquiv m d q₁)
    (fun p _ hp ↦ by simp [Ne.symm hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, Equiv.apply_eq_iff_eq]
  by_cases h : q₁ = q₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Row orthogonality `Π Πᵀ = I` of `transitionPermMat`. -/
@[simp] theorem transitionPermMat_mul_transpose (m d : ℕ) :
    transitionPermMat m d * (transitionPermMat m d)ᵀ = 1 := permMat_mul_transpose ℝ m d

/-- Column orthogonality `Πᵀ Π = I` of `transitionPermMat`. -/
@[simp] theorem transpose_mul_transitionPermMat (m d : ℕ) :
    (transitionPermMat m d)ᵀ * transitionPermMat m d = 1 := transpose_mul_permMat ℝ m d

private def liftModeBlocks {R : Type*} [Semiring R] {m : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (d : ℕ) :
    Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) R :=
  (permMat R m d)ᵀ * (Matrix.blockDiagonal B ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) * permMat R m d

private lemma liftModeBlocks_apply {R : Type*} [Semiring R] {m d : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) (r c : Fin 2) (i₁ i₂ : Fin m) (j₁ j₂ : Fin d) :
    liftModeBlocks B d (r, (i₁, j₁)) (c, (i₂, j₂)) =
      if i₁ = i₂ ∧ j₁ = j₂ then B i₁ r c else 0 := by
  simp only [liftModeBlocks, Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((c, i₂), j₂) (fun p _ hp ↦ by simp [eq_comm, hp])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [transitionPermEquiv_apply, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single ((r, i₁), j₁) (fun p _ hp ↦ by simp [Ne.symm hp])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul]; split_ifs <;> simp_all

private lemma transitionMat_eq_liftModeBlocks {m d : ℕ} (la lc lb : Fin m → ℝ) :
    transitionMat la lc lb d =
      liftModeBlocks (fun i ↦ modeTransitionMat (la i) (lc i) (lb i)) d := by
  ext ⟨r, i₁, j₁⟩ ⟨c, i₂, j₂⟩; rw [transitionMat_apply, liftModeBlocks_apply]

private lemma permMat_conj_liftModeBlocks {R : Type*} [Semiring R] {m d : ℕ}
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    permMat R m d * liftModeBlocks B d * (permMat R m d)ᵀ =
      Matrix.blockDiagonal B ⊗ₖ (1 : Matrix (Fin d) (Fin d) R) := by
  simp only [liftModeBlocks, ← Matrix.mul_assoc, permMat_mul_transpose, Matrix.one_mul]
  rw [Matrix.mul_assoc, permMat_mul_transpose, Matrix.mul_one]

/-- Permutation conjugation `Π 𝒫 Πᵀ = blkdiag{G_i} ⊗ I_d`. -/
theorem transitionPermMat_conj_transitionMat {m : ℕ} (la lc lb : Fin m → ℝ) (d : ℕ) :
    transitionPermMat m d * transitionMat la lc lb d * (transitionPermMat m d)ᵀ =
      Matrix.blockDiagonal (fun i : Fin m ↦ modeTransitionMat (la i) (lc i) (lb i)) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [transitionMat_eq_liftModeBlocks]
  exact permMat_conj_liftModeBlocks (fun i ↦ modeTransitionMat (la i) (lc i) (lb i))

private lemma liftModeBlocks_one (R : Type*) [CommSemiring R] (m d : ℕ) :
    liftModeBlocks (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) R)) d = 1 := by
  change (permMat R m d)ᵀ * (Matrix.blockDiagonal (1 : Fin m → Matrix (Fin 2) (Fin 2) R) ⊗ₖ
    (1 : Matrix (Fin d) (Fin d) R)) * permMat R m d = 1
  rw [Matrix.blockDiagonal_one, Matrix.one_kronecker_one, Matrix.mul_one, transpose_mul_permMat]

private lemma liftModeBlocks_mul {R : Type*} [CommSemiring R] {m d : ℕ}
    (B₁ B₂ : Fin m → Matrix (Fin 2) (Fin 2) R) :
    liftModeBlocks B₁ d * liftModeBlocks B₂ d = liftModeBlocks (fun i ↦ B₁ i * B₂ i) d := by
  set D₁ := Matrix.blockDiagonal B₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)
  set D₂ := Matrix.blockDiagonal B₂ ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)
  have hD : D₁ * D₂ = Matrix.blockDiagonal (fun i ↦ B₁ i * B₂ i) ⊗ₖ 1 := by
    simp only [D₁, D₂, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.blockDiagonal_mul]
  calc (permMat R m d)ᵀ * D₁ * permMat R m d * ((permMat R m d)ᵀ * D₂ * permMat R m d)
      = (permMat R m d)ᵀ * D₁ * (permMat R m d * (permMat R m d)ᵀ) * D₂ * permMat R m d := by
        simp only [Matrix.mul_assoc]
    _ = liftModeBlocks (fun i ↦ B₁ i * B₂ i) d := by
        rw [permMat_mul_transpose, Matrix.mul_one]
        simp only [liftModeBlocks, ← hD, Matrix.mul_assoc]

private lemma liftModeBlocks_similarity {K : Type*} [Field K] {m d : ℕ}
    {G V T₀ : Fin m → Matrix (Fin 2) (Fin 2) K}
    (hdet : ∀ i, IsUnit (V i).det) (hsim : ∀ i, G i = V i * T₀ i * (V i)⁻¹) :
    let Q := liftModeBlocks V d
    let QInv := liftModeBlocks (fun i ↦ (V i)⁻¹) d
    Q * QInv = 1 ∧ QInv * Q = 1 ∧ IsUnit Q.det ∧ Q⁻¹ = QInv ∧
      liftModeBlocks G d = Q * liftModeBlocks T₀ d * Q⁻¹ := by
  intro Q QInv
  have hmul : Q * QInv = 1 := by
    rw [liftModeBlocks_mul, show (fun i ↦ V i * (V i)⁻¹) = fun _ ↦ 1 from
      funext fun i ↦ Matrix.mul_nonsing_inv (V i) (hdet i), liftModeBlocks_one]
  have hinv_mul : QInv * Q = 1 := by
    rw [liftModeBlocks_mul, show (fun i ↦ (V i)⁻¹ * V i) = fun _ ↦ 1 from
      funext fun i ↦ Matrix.nonsing_inv_mul (V i) (hdet i), liftModeBlocks_one]
  have hQinv : Q⁻¹ = QInv := Matrix.inv_eq_right_inv hmul
  refine ⟨hmul, hinv_mul, (Matrix.isUnit_iff_isUnit_det Q).mp ⟨⟨Q, QInv, hmul, hinv_mul⟩, rfl⟩,
    hQinv, ?_⟩
  rw [hQinv, liftModeBlocks_mul, liftModeBlocks_mul]
  exact congrArg (fun F ↦ liftModeBlocks F d) (funext hsim)

private lemma eq_mul_inv_of_mul_eq {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {G V T : Matrix n n K} (hdet : V.det ≠ 0) (hcomm : G * V = V * T) :
    IsUnit V.det ∧ G = V * T * V⁻¹ :=
  let hu := isUnit_iff_ne_zero.mpr hdet
  ⟨hu, by rw [← hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv V hu, Matrix.mul_one]⟩

/-! ### 3. Case 1 (`ℂ`) and Case 2 (`ℝ`) Similarity -/

/-- Characteristic polynomial discriminant `Δ = (λ_a λ_c - λ_b² + 1)² - 4 λ_a λ_c`. -/
def modeDiscriminant (la lc lb : ℝ) : ℝ := (la * lc - lb ^ 2 + 1) ^ 2 - 4 * (la * lc)

theorem modeDiscriminant_def (la lc lb : ℝ) :
    modeDiscriminant la lc lb = (la * lc - lb ^ 2 + 1) ^ 2 - 4 * (la * lc) := by rfl

private def complexSqrtReal (x : ℝ) : ℂ :=
  if 0 ≤ x then (Real.sqrt x : ℂ) else Complex.I * (Real.sqrt (-x) : ℂ)

private lemma complexSqrtReal_sq (x : ℝ) : (complexSqrtReal x) ^ 2 = (x : ℂ) := by
  unfold complexSqrtReal; split_ifs with hx
  · norm_cast; exact Real.sq_sqrt hx
  · rw [mul_pow, Complex.I_sq, show ((Real.sqrt (-x) : ℂ) ^ 2) = ((-x : ℝ) : ℂ) by
      norm_cast; exact Real.sq_sqrt (by linarith)]
    push_cast; ring

private lemma complexSqrtReal_ne_zero {x : ℝ} (hx : x ≠ 0) : complexSqrtReal x ≠ 0 := fun h0 ↦ by
  have hsq := complexSqrtReal_sq x
  rw [h0, zero_pow two_ne_zero] at hsq; exact hx (Complex.ofReal_eq_zero.mp hsq.symm)

private lemma mode_diag_sim_of_sq {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    {la lc lb : ℝ} {δ : K} (hlb : algebraMap ℝ K lb ≠ 0) (hδ_ne : δ ≠ 0)
    (hδ_sq : δ ^ 2 = algebraMap ℝ K (modeDiscriminant la lc lb)) :
    let s := algebraMap ℝ K (la * lc - lb ^ 2 + 1)
    let μ₁ := (s + δ) / 2
    let μ₂ := (s - δ) / 2
    let V : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun r c ↦ if r = 0 then (if c = 0 then μ₁ - 1 else μ₂ - 1) else algebraMap ℝ K lb
    μ₁ ≠ μ₂ ∧ IsUnit V.det ∧
      (modeTransitionMat la lc lb).map (algebraMap ℝ K) = V * Matrix.diagonal ![μ₁, μ₂] * V⁻¹ := by
  intro s μ₁ μ₂ V
  have hsq_exp : δ ^ 2 = (algebraMap ℝ K la * algebraMap ℝ K lc - algebraMap ℝ K lb ^ 2 + 1) ^ 2 -
      4 * (algebraMap ℝ K la * algebraMap ℝ K lc) := by
    simpa [modeDiscriminant, map_ofNat] using hδ_sq
  have hμ_ne : μ₁ ≠ μ₂ := fun hEq ↦ hδ_ne <| by
    have hd : δ = μ₁ - μ₂ := by simp only [μ₁, μ₂]; ring
    rwa [hEq, sub_self] at hd
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hcalc : (μ₁ - 1) * algebraMap ℝ K lb - (μ₂ - 1) * algebraMap ℝ K lb =
        δ * algebraMap ℝ K lb := by simp only [μ₁, μ₂]; ring
    simp only [V, Matrix.of_apply, ↓reduceIte, one_ne_zero, hcalc]; exact mul_ne_zero hδ_ne hlb
  have hcomm :
      (modeTransitionMat la lc lb).map (algebraMap ℝ K) * V = V * Matrix.diagonal ![μ₁, μ₂] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
        V, Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one,
        modeTransitionMat_zero_zero, modeTransitionMat_zero_one, modeTransitionMat_one_zero,
        modeTransitionMat_one_one, map_sub, map_add, map_mul, map_pow, map_neg, map_one, μ₁, μ₂, s]
    · linear_combination -hsq_exp / 4
    · linear_combination -hsq_exp / 4
    all_goals ring
  exact ⟨hμ_ne, eq_mul_inv_of_mul_eq hdet hcomm⟩

/-- Mode-level Case 1 diagonalization over `ℂ` (`\label{main:lemma:jordan}`, lines 1446–1450). -/
theorem modeTransitionMat_case1_complex {la lc lb : ℝ} (hΔ : modeDiscriminant la lc lb ≠ 0) :
    ∃ (V : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : ℂ),
      μ₁ ≠ μ₂ ∧ IsUnit V.det ∧
        (modeTransitionMat la lc lb).map (algebraMap ℝ ℂ) =
          V * Matrix.diagonal ![μ₁, μ₂] * V⁻¹ := by
  by_cases hlb : lb = 0
  · subst hlb
    have hac : la * lc ≠ 1 := fun h1 ↦ hΔ (by simp [modeDiscriminant, h1]; norm_num)
    refine ⟨1, (la * lc : ℝ), 1, fun hEq ↦ hac (Complex.ofReal_injective (by simpa using hEq)),
      by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [modeTransitionMat]⟩
  · have h := mode_diag_sim_of_sq (K := ℂ) (la := la) (lc := lc) (lb := lb)
      (δ := complexSqrtReal (modeDiscriminant la lc lb)) (by simpa using hlb)
      (complexSqrtReal_ne_zero hΔ) (by simpa using complexSqrtReal_sq (modeDiscriminant la lc lb))
    exact ⟨_, _, _, h.1, h.2.1, h.2.2⟩

/-- Full `2 m d × 2 m d` Case 1 similarity transformation over `ℂ`
(`\label{main:lemma:jordan}`, lines 1446–1456). -/
theorem transitionMat_case1_similarity_complex {m d : ℕ} {la lc lb : Fin m → ℝ}
    (hΔ : ∀ i : Fin m, modeDiscriminant (la i) (lc i) (lb i) ≠ 0) :
    ∃ (V Λ : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
      (QHatℂ Tℂ : Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) ℂ),
      (∀ i, ∃ μ₁ μ₂ : ℂ, μ₁ ≠ μ₂ ∧ Λ i = Matrix.diagonal ![μ₁, μ₂]) ∧
      (∀ i, IsUnit (V i).det ∧
        (modeTransitionMat (la i) (lc i) (lb i)).map (algebraMap ℝ ℂ) = V i * Λ i * (V i)⁻¹) ∧
      IsUnit QHatℂ.det ∧
      (transitionPermMat m d).map (algebraMap ℝ ℂ) * Tℂ *
          ((transitionPermMat m d).map (algebraMap ℝ ℂ))ᵀ =
        Matrix.blockDiagonal Λ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) ∧
      QHatℂ * ((transitionPermMat m d).map (algebraMap ℝ ℂ))ᵀ =
        ((transitionPermMat m d).map (algebraMap ℝ ℂ))ᵀ *
          (Matrix.blockDiagonal V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
      (transitionMat la lc lb d).map (algebraMap ℝ ℂ) = QHatℂ * Tℂ * QHatℂ⁻¹ := by
  classical
  choose V μ₁ μ₂ hne hVdet hVsim using fun i ↦ modeTransitionMat_case1_complex (hΔ i)
  let Λ : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ Matrix.diagonal ![μ₁ i, μ₂ i]
  have hPerm : (transitionPermMat m d).map (algebraMap ℝ ℂ) = permMat ℂ m d := by
    ext p q; simp only [Matrix.map_apply, transitionPermMat_apply, permMat, Matrix.of_apply]
    split_ifs <;> simp
  have hPmap : (transitionMat la lc lb d).map (algebraMap ℝ ℂ) =
      liftModeBlocks (fun i ↦ (modeTransitionMat (la i) (lc i) (lb i)).map (algebraMap ℝ ℂ)) d := by
    ext ⟨r, i₁, j₁⟩ ⟨c, i₂, j₂⟩
    simp only [Matrix.map_apply, transitionMat_apply, liftModeBlocks_apply]; split_ifs <;> simp
  obtain ⟨_, _, hQdet, _, hsim⟩ := liftModeBlocks_similarity (d := d) hVdet hVsim
  refine ⟨V, Λ, liftModeBlocks V d, liftModeBlocks Λ d, fun i ↦ ⟨μ₁ i, μ₂ i, hne i, rfl⟩,
    fun i ↦ ⟨hVdet i, hVsim i⟩, hQdet, ?_, ?_, by rwa [hPmap]⟩
  · rw [hPerm]; exact permMat_conj_liftModeBlocks Λ
  · rw [hPerm]; simp only [liftModeBlocks, Matrix.mul_assoc, permMat_mul_transpose, Matrix.mul_one]

/-- Elementary `2 × 2` Jordan block `[[γ, 1], [0, γ]]` (`\label{main:lemma:jordan}`, line 1461). -/
def jordanBlock2 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then γ else 1) else (if c = 0 then 0 else γ)
theorem jordanBlock2_def (γ : ℝ) : jordanBlock2 γ = Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then γ else 1) else (if c = 0 then 0 else γ) := by rfl

/-- Diagonal Jordan scaling matrix `E_i = diag(1, ε_i)` (`\label{main:lemma:jordan}`, line 1485). -/
def jordanScaleMat (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ε]
theorem jordanScaleMat_def (ε : ℝ) : jordanScaleMat ε = Matrix.diagonal ![1, ε] := by rfl

/-- Scaled `2 × 2` Jordan block `[[γ, ε], [0, γ]] = E⁻¹ [[γ, 1], [0, γ]] E`. -/
def scaledJordanBlock2 (γ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ if r = 0 then (if c = 0 then γ else ε) else (if c = 0 then 0 else γ)
theorem scaledJordanBlock2_def (γ ε : ℝ) : scaledJordanBlock2 γ ε = Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then γ else ε) else (if c = 0 then 0 else γ) := by rfl

/-- Repeated real eigenvalue `γ_i = (λ_{a,i} λ_{c,i} - λ_{b,i}² + 1) / 2` in Case 2. -/
def modeRepeatedEig (la lc lb : ℝ) : ℝ := (la * lc - lb ^ 2 + 1) / 2
theorem modeRepeatedEig_def (la lc lb : ℝ) :
    modeRepeatedEig la lc lb = (la * lc - lb ^ 2 + 1) / 2 := by rfl

/-- Explicit real Jordan basis `V'_i = [[γ_i - 1, 1], [λ_{b,i}, 0]]` in Case 2. -/
def modeJordanBasis (la lc lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then modeRepeatedEig la lc lb - 1 else 1) else (if c = 0 then lb else 0)
theorem modeJordanBasis_def (la lc lb : ℝ) : modeJordanBasis la lc lb = Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then modeRepeatedEig la lc lb - 1 else 1)
    else (if c = 0 then lb else 0) := by rfl

/-- Conjugating `jordanBlock2 γ` by `jordanScaleMat ε` (`ε ≠ 0`) yields `scaledJordanBlock2 γ ε`. -/
theorem jordanScaleMat_inv_mul_jordanBlock2_mul (γ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (jordanScaleMat ε)⁻¹ * jordanBlock2 γ * jordanScaleMat ε = scaledJordanBlock2 γ ε := by
  have hinv : (jordanScaleMat ε)⁻¹ = Matrix.diagonal ![1, ε⁻¹] :=
    Matrix.inv_eq_right_inv (by ext r c; fin_cases r <;> fin_cases c <;> simp [jordanScaleMat, hε])
  rw [hinv]; ext r c; fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, jordanScaleMat, jordanBlock2,
      scaledJordanBlock2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, zero_mul, one_mul, mul_one, add_zero,
      zero_add]
  rw [mul_right_comm, inv_mul_cancel₀ hε, one_mul]

private lemma modeTransitionMat_case2_scaled {la lc lb ε : ℝ}
    (hΔ : modeDiscriminant la lc lb = 0) (hlb : lb ≠ 0) (hε : ε ≠ 0) :
    IsUnit (modeJordanBasis la lc lb * jordanScaleMat ε).det ∧
      modeTransitionMat la lc lb =
        (modeJordanBasis la lc lb * jordanScaleMat ε) *
          scaledJordanBlock2 (modeRepeatedEig la lc lb) ε *
          (modeJordanBasis la lc lb * jordanScaleMat ε)⁻¹ := by
  set W := modeJordanBasis la lc lb * jordanScaleMat ε
  have hdet : W.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [modeJordanBasis, jordanScaleMat, mul_ne_zero hlb hε]
  have hcomm :
      modeTransitionMat la lc lb * W = W * scaledJordanBlock2 (modeRepeatedEig la lc lb) ε := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, W, Matrix.mul_apply, Fin.sum_univ_two, modeTransitionMat,
        modeJordanBasis, jordanScaleMat, scaledJordanBlock2, modeRepeatedEig, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, zero_ne_one]
    · simp only [modeDiscriminant] at hΔ; linear_combination hΔ / 4
    all_goals ring
  exact eq_mul_inv_of_mul_eq hdet hcomm

/-- Mode-level Case 2 Jordan canonical form over `ℝ` (`\label{main:lemma:jordan}`, line 1461). -/
theorem modeTransitionMat_case2_jordan {la lc lb : ℝ}
    (hΔ : modeDiscriminant la lc lb = 0) (hlb : lb ≠ 0) :
    IsUnit (modeJordanBasis la lc lb).det ∧
      modeTransitionMat la lc lb =
        modeJordanBasis la lc lb * jordanBlock2 (modeRepeatedEig la lc lb) *
          (modeJordanBasis la lc lb)⁻¹ := by
  have hE1 : jordanScaleMat 1 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [jordanScaleMat]
  simpa only [hE1, Matrix.mul_one, show scaledJordanBlock2 (modeRepeatedEig la lc lb) 1 =
    jordanBlock2 (modeRepeatedEig la lc lb) from rfl] using
    modeTransitionMat_case2_scaled hΔ hlb one_ne_zero

/-- Full `2 m d × 2 m d` Case 2 Jordan similarity transformation over `ℝ`
(`\label{main:lemma:jordan}`, lines 1458–1485). -/
theorem transitionMat_case2_similarity {m d : ℕ} {la lc lb ε : Fin m → ℝ}
    (hCase2 : ∀ i : Fin m, modeDiscriminant (la i) (lc i) (lb i) = 0 ∧ lb i ≠ 0)
    (hε : ∀ i : Fin m, 0 < ε i) :
    let V := fun i ↦ modeJordanBasis (la i) (lc i) (lb i) * jordanScaleMat (ε i)
    let T₀ := fun i ↦ (jordanScaleMat (ε i))⁻¹ *
      jordanBlock2 (modeRepeatedEig (la i) (lc i) (lb i)) * jordanScaleMat (ε i)
    let QHat := (transitionPermMat m d)ᵀ *
      (Matrix.blockDiagonal V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * transitionPermMat m d
    let T := (transitionPermMat m d)ᵀ *
      (Matrix.blockDiagonal T₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * transitionPermMat m d
    IsUnit QHat.det ∧
      transitionPermMat m d * T * (transitionPermMat m d)ᵀ =
        Matrix.blockDiagonal T₀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      QHat * (transitionPermMat m d)ᵀ =
        (transitionPermMat m d)ᵀ * (Matrix.blockDiagonal V ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      transitionMat la lc lb d = QHat * T * QHat⁻¹ := by
  intro V T₀ QHat T
  have hmode : ∀ i, IsUnit (V i).det ∧
      modeTransitionMat (la i) (lc i) (lb i) = V i * T₀ i * (V i)⁻¹ := fun i ↦ by
    obtain ⟨hu, hsim⟩ := modeTransitionMat_case2_scaled (hCase2 i).1 (hCase2 i).2 (ne_of_gt (hε i))
    rw [← jordanScaleMat_inv_mul_jordanBlock2_mul _ (ne_of_gt (hε i))] at hsim; exact ⟨hu, hsim⟩
  obtain ⟨_, _, hQdet, _, hsim⟩ :=
    liftModeBlocks_similarity (d := d) (fun i ↦ (hmode i).1) (fun i ↦ (hmode i).2)
  refine ⟨hQdet, permMat_conj_liftModeBlocks T₀, ?_, by rwa [transitionMat_eq_liftModeBlocks]⟩
  simp only [QHat, transitionPermMat, Matrix.mul_assoc, permMat_mul_transpose, Matrix.mul_one]

/-! ### 4. Real Similarity Bundle, Jury Contraction (`‖T‖ < 1`), and Strategy Specializations -/

/-- Real similarity transformation bundle `𝒫 = Q̂ 𝒯 Q̂⁻¹` for `transitionMat la lc lb d`
consumed by the transformed coupled-error recursion (`\label{main:lemma:jordan}`, line 1442). -/
@[ext]
structure TransitionSimilarity {m d : ℕ} (la lc lb : Fin m → ℝ) where
  /-- Invertible real basis-change matrix `Q̂ ∈ ℝ^{2 m d × 2 m d}`. -/
  QHat : Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) ℝ
  /-- Two-sided matrix inverse `Q̂⁻¹ ∈ ℝ^{2 m d × 2 m d}`. -/
  QHatInv : Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) ℝ
  /-- Block-structured real transition core `𝒯 ∈ ℝ^{2 m d × 2 m d}`. -/
  T : Matrix (Fin 2 × (Fin m × Fin d)) (Fin 2 × (Fin m × Fin d)) ℝ
  /-- Right-inverse identity `Q̂ Q̂⁻¹ = I`. -/
  mul_inv : QHat * QHatInv = 1
  /-- Left-inverse identity `Q̂⁻¹ Q̂ = I`. -/
  inv_mul : QHatInv * QHat = 1
  /-- Similarity decomposition `𝒫 = Q̂ 𝒯 Q̂⁻¹`. -/
  sim_eq : transitionMat la lc lb d = QHat * T * QHatInv

section SimilarityAPI

variable {m d : ℕ} {la lc lb : Fin m → ℝ} (S : TransitionSimilarity la lc lb (d := d))
  (w : EuclideanSpace ℝ (Fin 2 × (Fin m × Fin d)))

@[simp, grind =] theorem TransitionSimilarity.mul_inv_self : S.QHat * S.QHatInv = 1 := S.mul_inv
@[simp, grind =] theorem TransitionSimilarity.inv_mul_self : S.QHatInv * S.QHat = 1 := S.inv_mul

/-- Nonsingular inverse equality `S.QHat⁻¹ = S.QHatInv`. -/
theorem TransitionSimilarity.qHat_inv_eq : S.QHat⁻¹ = S.QHatInv := Matrix.inv_eq_right_inv S.mul_inv

/-- Conjugation identity `Q̂⁻¹ 𝒫 Q̂ = 𝒯`. -/
theorem TransitionSimilarity.qHatInv_mul_transitionMat_mul_qHat :
    S.QHatInv * transitionMat la lc lb d * S.QHat = S.T := by
  calc S.QHatInv * transitionMat la lc lb d * S.QHat
      = (S.QHatInv * S.QHat) * S.T * (S.QHatInv * S.QHat) := by
        rw [S.sim_eq]; simp only [Matrix.mul_assoc]
    _ = S.T := by rw [S.inv_mul, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =] theorem TransitionSimilarity.matAct_qHat_qHatInv :
    matAct S.QHat (matAct S.QHatInv w) = w := by rw [← matAct_mul, S.mul_inv, matAct_one]
@[simp, grind =] theorem TransitionSimilarity.matAct_qHatInv_qHat :
    matAct S.QHatInv (matAct S.QHat w) = w := by rw [← matAct_mul, S.inv_mul, matAct_one]

/-- Intertwining identity `Q̂⁻¹ (𝒫 w) = 𝒯 (Q̂⁻¹ w)` for Euclidean vectors. -/
theorem TransitionSimilarity.matAct_qHatInv_transitionMat :
    matAct S.QHatInv (matAct (transitionMat la lc lb d) w) = matAct S.T (matAct S.QHatInv w) := by
  rw [S.sim_eq, ← matAct_mul, ← matAct_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.inv_mul,
    Matrix.one_mul]

end SimilarityAPI

/-- Jury stability predicate `|λ_a λ_c| < 1 ∧ λ_b ≠ 0 ∧ 0 < 2 + 2 λ_a λ_c - λ_b²`. -/
def IsJuryStableMode (la lc lb : ℝ) : Prop :=
  |la * lc| < 1 ∧ lb ≠ 0 ∧ 0 < 2 + 2 * (la * lc) - lb ^ 2
theorem isJuryStableMode_iff (la lc lb : ℝ) :
    IsJuryStableMode la lc lb ↔ |la * lc| < 1 ∧ lb ≠ 0 ∧ 0 < 2 + 2 * (la * lc) - lb ^ 2 := by rfl

private lemma norm_matAct_scaledJordanBlock2_le (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖matAct (scaledJordanBlock2 γ ε) v‖ ≤ (|γ| + ε) * ‖v‖ := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then ε else 0
  have hsplit : scaledJordanBlock2 γ ε = γ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [scaledJordanBlock2, N]
  have hN : ‖matAct N v‖ ≤ ε * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ofLp_matAct, Matrix.mulVec,
      dotProduct, N, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte, one_ne_zero, zero_ne_one,
      and_false, false_and, mul_pow]
    nlinarith [sq_nonneg (v.ofLp 0)]
  calc ‖matAct (scaledJordanBlock2 γ ε) v‖
      = ‖γ • v + matAct N v‖ := by rw [hsplit, matAct_add_left, matAct_smul_left, matAct_one]
    _ ≤ ‖γ • v‖ + ‖matAct N v‖ := norm_add_le _ _
    _ ≤ |γ| * ‖v‖ + ε * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]; linarith
    _ = (|γ| + ε) * ‖v‖ := by ring

private lemma opNorm_liftModeBlocks_le {m d : ℕ} (T₀ : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hmode : ∀ i : Fin m, ∀ v : EuclideanSpace ℝ (Fin 2), ‖matAct (T₀ i) v‖ ≤ ρ * ‖v‖) :
    ‖liftModeBlocks T₀ d‖ ≤ ρ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun w ↦ ?_
  have hw_eq : ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (liftModeBlocks T₀ d)) w = matAct (liftModeBlocks T₀ d) w := by
    rw [matAct_eq_toEuclideanLin]; rfl
  rw [hw_eq]; refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp ?_
  let wSlice : Fin m × Fin d → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ WithLp.toLp 2 fun r ↦ w.ofLp (r, q)
  have hact : ∀ (r : Fin 2) (q : Fin m × Fin d),
      (matAct (liftModeBlocks T₀ d) w).ofLp (r, q) = (matAct (T₀ q.1) (wSlice q)).ofLp r := by
    rintro r ⟨i, j⟩
    simp only [ofLp_matAct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, liftModeBlocks_apply,
      ite_mul, zero_mul]
    exact Finset.sum_congr rfl fun c _ ↦ sum_prod_ite_eq i j _
  have hsum_pair (f : Fin 2 × (Fin m × Fin d) → ℝ) :
      (∑ p, f p) = ∑ q : Fin m × Fin d, ∑ r : Fin 2, f (r, q) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin m × Fin d) (Fin 2)), Fintype.sum_prod_type]; rfl
  have hw_sq : (∑ q : Fin m × Fin d, ‖wSlice q‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, hsum_pair]
    simp only [EuclideanSpace.real_norm_sq_eq, wSlice]
  calc ‖matAct (liftModeBlocks T₀ d) w‖ ^ 2
      = ∑ q : Fin m × Fin d, ∑ r : Fin 2, ((matAct (T₀ q.1) (wSlice q)).ofLp r) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, hsum_pair]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hact]
    _ = ∑ q : Fin m × Fin d, ‖matAct (T₀ q.1) (wSlice q)‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ q : Fin m × Fin d, (ρ * ‖wSlice q‖) ^ 2 := Finset.sum_le_sum fun q _ ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mpr (hmode q.1 (wSlice q))
    _ = (ρ * ‖w‖) ^ 2 := by simp only [mul_pow, ← Finset.mul_sum, hw_sq]

private lemma mode_real_contraction_of_jury {la lc lb : ℝ}
    (hac : |la * lc| < 1) (hlb : lb ≠ 0) (hjury : 0 < 2 + 2 * (la * lc) - lb ^ 2) :
    ∃ (V T₀ : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ),
      0 ≤ ρ ∧ ρ < 1 ∧ IsUnit V.det ∧ modeTransitionMat la lc lb = V * T₀ * V⁻¹ ∧
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖matAct T₀ v‖ ≤ ρ * ‖v‖ := by
  have hac_lt : la * lc < 1 := (abs_lt.mp hac).2
  have hlb_pos : 0 < lb ^ 2 := sq_pos_of_ne_zero hlb
  set s : ℝ := la * lc - lb ^ 2 + 1
  set Δ : ℝ := modeDiscriminant la lc lb
  have hs_upper : s < 1 + la * lc := by simp only [s]; linarith
  have hs_lower : -(1 + la * lc) < s := by simp only [s]; linarith
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · set α : ℝ := s / 2
    have hω_sq_pos : 0 < la * lc - α ^ 2 := by
      simp only [α, Δ, modeDiscriminant, s] at hΔ_neg ⊢; linarith
    have hp_pos : 0 < la * lc := by nlinarith [sq_nonneg α]
    set ω : ℝ := Real.sqrt (la * lc - α ^ 2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hω_sq_pos
    have hω_sq : ω ^ 2 = la * lc - α ^ 2 := Real.sq_sqrt (le_of_lt hω_sq_pos)
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then α - 1 else ω) else (if c = 0 then lb else 0)
    let T₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r c ↦
      if r = 0 then (if c = 0 then α else ω) else (if c = 0 then -ω else α)
    have hdet : V.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [V, ne_of_gt hω_pos, hlb]
    have hcomm : modeTransitionMat la lc lb * V = V * T₀ := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, modeTransitionMat,
          V, T₀, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      · simp only [α, s] at hω_sq ⊢; linear_combination hω_sq
      all_goals simp only [α, s]; ring
    obtain ⟨hu, hsim⟩ := eq_mul_inv_of_mul_eq hdet hcomm
    refine ⟨V, T₀, Real.sqrt (la * lc), Real.sqrt_nonneg _,
      by rw [Real.sqrt_lt' one_pos]; linarith, hu, hsim, fun v ↦ ?_⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ofLp_matAct, Matrix.mulVec,
      dotProduct, T₀, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_pow,
      Real.sq_sqrt (le_of_lt hp_pos)]
    nlinarith [hω_sq]
  · set γ : ℝ := modeRepeatedEig la lc lb
    have hγ_abs : |γ| < 1 := by
      rw [abs_lt]; simp only [γ, modeRepeatedEig]; constructor <;> linarith
    set ε : ℝ := (1 - |γ|) / 2
    have hε_pos : 0 < ε := by simp only [ε]; linarith
    obtain ⟨hu, hsim⟩ := modeTransitionMat_case2_scaled hΔ_zero hlb (ne_of_gt hε_pos)
    refine ⟨modeJordanBasis la lc lb * jordanScaleMat ε, scaledJordanBlock2 γ ε,
      (1 + |γ|) / 2, by positivity, by linarith, hu, hsim, fun v ↦ ?_⟩
    have hle := norm_matAct_scaledJordanBlock2_le γ (le_of_lt hε_pos) v
    rwa [show |γ| + ε = (1 + |γ|) / 2 by simp only [ε]; ring] at hle
  · set δ : ℝ := Real.sqrt Δ
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ_pos
    have hδ_sq : δ ^ 2 = modeDiscriminant la lc lb := Real.sq_sqrt (le_of_lt hΔ_pos)
    set r₁ : ℝ := (s + δ) / 2
    set r₂ : ℝ := (s - δ) / 2
    have hδ_expand : δ ^ 2 = s ^ 2 - 4 * (la * lc) := hδ_sq
    have hδ_lt₁ : δ < 2 - s := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
    have hδ_lt₂ : δ < 2 + s := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
    have hr₁_abs : |r₁| < 1 := abs_lt.mpr ⟨by simp only [r₁]; linarith, by simp only [r₁]; linarith⟩
    have hr₂_abs : |r₂| < 1 := abs_lt.mpr ⟨by simp only [r₂]; linarith, by simp only [r₂]; linarith⟩
    obtain ⟨_, hu, hsim⟩ := mode_diag_sim_of_sq (K := ℝ) (la := la) (lc := lc) (lb := lb)
      (δ := δ) hlb (ne_of_gt hδ_pos) hδ_sq
    have hmap_id : (modeTransitionMat la lc lb).map ⇑(RingHom.id ℝ) = modeTransitionMat la lc lb :=
      by ext; rfl
    simp only [Algebra.algebraMap_self, hmap_id, RingHom.id_apply] at hu hsim
    set ρ : ℝ := max |r₁| |r₂|
    refine ⟨_, Matrix.diagonal ![r₁, r₂], ρ, by positivity, max_lt hr₁_abs hr₂_abs, hu, hsim,
      fun v ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    have hsq_le {a : ℝ} (ha : |a| ≤ ρ) (x : ℝ) : (a * x) ^ 2 ≤ ρ ^ 2 * x ^ 2 := by
      rw [mul_pow, ← sq_abs a]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha 2) (sq_nonneg _)
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ofLp_matAct,
      Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_pow]
    linarith [hsq_le (le_max_left |r₁| |r₂|) (v.ofLp 0),
      hsq_le (le_max_right |r₁| |r₂|) (v.ofLp 1)]

private def mkTransitionSimilarity {m d : ℕ} {la lc lb : Fin m → ℝ}
    {V T₀ : Fin m → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ i, IsUnit (V i).det)
    (hsim : ∀ i, modeTransitionMat (la i) (lc i) (lb i) = V i * T₀ i * (V i)⁻¹) :
    TransitionSimilarity la lc lb (d := d) :=
  let h := liftModeBlocks_similarity (d := d) hdet hsim
  { QHat := liftModeBlocks V d, QHatInv := liftModeBlocks (fun i ↦ (V i)⁻¹) d
    T := liftModeBlocks T₀ d, mul_inv := h.1, inv_mul := h.2.1
    sim_eq := by rw [transitionMat_eq_liftModeBlocks, h.2.2.2.2, h.2.2.2.1] }

/-- Under modewise Jury stability
`|λ_{a,i} λ_{c,i}| < 1 ∧ λ_{b,i} ≠ 0 ∧ 0 < 2 + 2 λ_{a,i} λ_{c,i} - λ_{b,i}²`,
`transitionMat la lc lb d` admits a real `TransitionSimilarity` `S` with `‖S.T‖ < 1`
(`\label{main:lemma:jordan}`, line 1486). -/
theorem exists_transitionSimilarity_of_jury {m d : ℕ} {la lc lb : Fin m → ℝ}
    (hJury : ∀ i : Fin m, |la i * lc i| < 1 ∧ lb i ≠ 0 ∧ 0 < 2 + 2 * (la i * lc i) - lb i ^ 2) :
    ∃ S : TransitionSimilarity la lc lb (d := d), ‖S.T‖ < 1 := by
  classical
  choose V T₀ ρ hρ₀ hρ₁ hdet hsim hbound using
    fun i ↦ mode_real_contraction_of_jury (hJury i).1 (hJury i).2.1 (hJury i).2.2
  let S := mkTransitionSimilarity (d := d) hdet hsim
  by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
  · have ⟨i₀, hi₀⟩ := hm
    have hle := opNorm_liftModeBlocks_le (d := d) T₀
      ((hρ₀ i₀).trans (Finset.le_sup' ρ hi₀)) fun i v ↦
        (hbound i v).trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' ρ (Finset.mem_univ i)) (norm_nonneg v))
    exact ⟨S, lt_of_le_of_lt hle ((Finset.sup'_lt_iff hm).mpr fun i _ ↦ hρ₁ i)⟩
  · exact ⟨S, lt_of_le_of_lt (opNorm_liftModeBlocks_le (d := d) T₀ le_rfl
      fun i ↦ (hm ⟨i, Finset.mem_univ i⟩).elim) zero_lt_one⟩

/-- Gradient-tracking (`ATC-GT`, `semi-ATC-GT`, `non-ATC-GT`) transition stability: when
`la i * lc i = (lam i)²` and `lb i = 1 - lam i` with `|lam i| ≤ lamMax` and `0 ≤ lamMax < 1`,
`transitionMat` admits a real `TransitionSimilarity` `S` with `‖S.T‖ ≤ (1 + lamMax) / 2 < 1`. -/
theorem exists_transitionSimilarity_gt {m d : ℕ} {la lc lb lam : Fin m → ℝ} {lamMax : ℝ}
    (hlam₀ : 0 ≤ lamMax) (hlam₁ : lamMax < 1) (hlam : ∀ i : Fin m, |lam i| ≤ lamMax)
    (hac : ∀ i : Fin m, la i * lc i = lam i ^ 2) (hlb : ∀ i : Fin m, lb i = 1 - lam i) :
    ∃ S : TransitionSimilarity la lc lb (d := d),
      ‖S.T‖ ≤ (1 + lamMax) / 2 ∧ ‖S.T‖ < 1 := by
  have hΔ (i : Fin m) : modeDiscriminant (la i) (lc i) (lb i) = 0 := by
    simp only [modeDiscriminant, hac i, hlb i]; ring
  have hγ (i : Fin m) : modeRepeatedEig (la i) (lc i) (lb i) = lam i := by
    simp only [modeRepeatedEig, hac i, hlb i]; ring
  have hlb_ne (i : Fin m) : lb i ≠ 0 := by
    have hi : lam i < 1 := lt_of_le_of_lt (le_abs_self (lam i)) (lt_of_le_of_lt (hlam i) hlam₁)
    rw [hlb i]; linarith
  set ε : ℝ := (1 - lamMax) / 2
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  let V : Fin m → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ modeJordanBasis (la i) (lc i) (lb i) * jordanScaleMat ε
  let T₀ : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ scaledJordanBlock2 (lam i) ε
  have hmode (i : Fin m) : IsUnit (V i).det ∧
      modeTransitionMat (la i) (lc i) (lb i) = V i * T₀ i * (V i)⁻¹ := by
    obtain ⟨hu, hsim⟩ := modeTransitionMat_case2_scaled (hΔ i) (hlb_ne i) (ne_of_gt hε_pos)
    rw [hγ i] at hsim; exact ⟨hu, hsim⟩
  let S := mkTransitionSimilarity (d := d) (fun i ↦ (hmode i).1) (fun i ↦ (hmode i).2)
  have hle : ‖S.T‖ ≤ (1 + lamMax) / 2 := opNorm_liftModeBlocks_le T₀ (by linarith) fun i v ↦
    (norm_matAct_scaledJordanBlock2_le (lam i) (le_of_lt hε_pos) v).trans
      (mul_le_mul_of_nonneg_right (by simp only [ε]; linarith [hlam i]) (norm_nonneg v))
  exact ⟨S, hle, lt_of_le_of_lt hle (by linarith)⟩

/-- Exact Diffusion (`ED`) and `EXTRA` transition stability under `-1/3 < lam i ∧ |lam i| < 1`. -/
theorem exists_transitionSimilarity_ed_extra {m d : ℕ} {la lc lb lam : Fin m → ℝ}
    (hlam : ∀ i : Fin m, -1 / 3 < lam i ∧ |lam i| < 1)
    (hac : ∀ i : Fin m, la i * lc i = lam i)
    (hlb : ∀ i : Fin m, lb i = Real.sqrt (1 - lam i)) :
    ∃ S : TransitionSimilarity la lc lb (d := d), ‖S.T‖ < 1 := by
  refine exists_transitionSimilarity_of_jury fun i ↦ ?_
  have hpos : 0 < 1 - lam i := by linarith [(abs_lt.mp (hlam i).2).2]
  have hsq : lb i ^ 2 = 1 - lam i := by rw [hlb i, Real.sq_sqrt (le_of_lt hpos)]
  exact ⟨by rw [hac i]; exact (hlam i).2, by rw [hlb i]; exact ne_of_gt (Real.sqrt_pos.mpr hpos),
    by rw [hac i, hsq]; linarith [(hlam i).1]⟩

/-- Positive-semidefinite mixing specialization for `ED` and `EXTRA` (`0 ≤ lam i < 1`). -/
theorem exists_transitionSimilarity_ed_extra_of_nonneg {m d : ℕ} {la lc lb lam : Fin m → ℝ}
    (hlam : ∀ i : Fin m, 0 ≤ lam i ∧ lam i < 1)
    (hac : ∀ i : Fin m, la i * lc i = lam i)
    (hlb : ∀ i : Fin m, lb i = Real.sqrt (1 - lam i)) :
    ∃ S : TransitionSimilarity la lc lb (d := d), ‖S.T‖ < 1 :=
  exists_transitionSimilarity_ed_extra
    (fun i ↦ ⟨by linarith [(hlam i).1], abs_lt.mpr ⟨by linarith [(hlam i).1], (hlam i).2⟩⟩) hac hlb

/-! ### 5. Counterexamples for `\label{main:lemma:jordan}` Boundary Conditions -/

private lemma symmTwoMixMat_props {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then p else q
    W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2) ∧ (∀ i j, 0 < W i j) ∧
      W *ᵥ ![1, -1] = (p - q) • ![1, -1] := by
  intro W
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [W, eq_comm], ?_,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W] <;> linarith,
    by ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring⟩
  rw [mem_doublyStochastic]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [W] <;> linarith,
    by ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith,
    by ext j; fin_cases j <;> simp [W, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> linarith⟩

/-- For Exact Diffusion / EXTRA on `W = [[3/4, 1/4], [1/4, 3/4]]` (`λ_2 = 1/2`),
`modeTransitionMat (1/2) 1 (√(1/2))` is not similar over `ℝ` to any real upper-triangular `2 × 2`
matrix (hence neither real diagonal nor real Jordan block). -/
theorem ed_not_similar_real_upperTriangular_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4
    let G : Matrix (Fin 2) (Fin 2) ℝ := modeTransitionMat (1 / 2) 1 (Real.sqrt (1 / 2))
    W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2) ∧ (∀ i j, 0 < W i j) ∧ W.PosSemidef ∧
      W *ᵥ ![1, -1] = (1 / 2 : ℝ) • ![1, -1] ∧
      ∀ Q T : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q.det → T 1 0 = 0 → G ≠ Q * T * Q⁻¹ := by
  intro W G
  obtain ⟨hSymm, hDS, hPos, hEig⟩ :=
    symmTwoMixMat_props (p := 3 / 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num] at hEig
  refine ⟨hSymm, hDS, hPos, ?_, hEig, fun Q T hQ hT10 hsim ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hSymm,
      fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, W, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  · have huQ : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    have htrT : T.trace = 1 := by
      have htrG : G.trace = 1 := by
        rw [trace_modeTransitionMat, Real.sq_sqrt (by norm_num)]; norm_num
      rwa [hsim, Matrix.trace_conj huQ] at htrG
    have hdetT : T.det = 1 / 2 := by
      have hdetG : G.det = 1 / 2 := by rw [det_modeTransitionMat]; norm_num
      rwa [hsim, Matrix.det_conj huQ] at hdetG
    have hsum : T 1 1 = 1 - T 0 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htrT; linarith
    have hprod : T 0 0 * T 1 1 = 1 / 2 := by
      rwa [Matrix.det_fin_two, hT10, mul_zero, sub_zero] at hdetT
    rw [hsum] at hprod; nlinarith [sq_nonneg (T 0 0 - 1 / 2)]

/-- For Exact Diffusion / EXTRA on `W = [[1/4, 3/4], [3/4, 1/4]]` (`λ_2 = -1/2 < -1/3`), every
invertible real `2 × 2` matrix `Q` satisfies `1 < ‖Q⁻¹ G Q‖` in the Euclidean `L²` operator norm. -/
theorem ed_extra_norm_gt_one_of_neg_eig_counterexample :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 4 else 3 / 4
    let G : Matrix (Fin 2) (Fin 2) ℝ := modeTransitionMat (-1 / 2) 1 (Real.sqrt (3 / 2))
    W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2) ∧ (∀ i j, 0 < W i j) ∧
      W *ᵥ ![1, -1] = (-1 / 2 : ℝ) • ![1, -1] ∧
      ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q.det → 1 < ‖Q⁻¹ * G * Q‖ := by
  intro W G
  obtain ⟨hSymm, hDS, hPos, hEig⟩ :=
    symmTwoMixMat_props (p := 1 / 4) (q := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 4 : ℝ) - 3 / 4 = -1 / 2 by norm_num] at hEig
  refine ⟨hSymm, hDS, hPos, hEig, fun Q hQ ↦ ?_⟩
  set r : ℝ := (-1 - Real.sqrt 3) / 2
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_sq : r ^ 2 + r - 1 / 2 = 0 := by simp only [r]; nlinarith
  have hr_abs : 1 < |r| := by rw [abs_of_neg (by simp only [r]; linarith)]; simp only [r]; linarith
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r - 1, Real.sqrt (3 / 2)]
  have hsq32 : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have hGv : matAct G v = r • v := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, G, v, ofLp_matAct, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, modeTransitionMat, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, one_ne_zero, PiLp.smul_apply,
        smul_eq_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    · nlinarith
    · ring
  let w : EuclideanSpace ℝ (Fin 2) := matAct Q⁻¹ v
  have hQw : matAct Q w = v := by
    simp only [w, ← matAct_mul, Matrix.mul_nonsing_inv Q hQ, matAct_one]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
    have hv0 : v = 0 := by rw [← hQw, hw0, matAct_zero_right]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num)) (congrArg (fun u ↦ u.ofLp 1) hv0)
  have hle : |r| * ‖w‖ ≤ ‖Q⁻¹ * G * Q‖ * ‖w‖ := by
    have h1 := norm_matAct_le (Q⁻¹ * G * Q) w
    rwa [matAct_mul, matAct_mul, hQw, hGv, matAct_smul, norm_smul, Real.norm_eq_abs] at h1
  exact lt_of_lt_of_le hr_abs (le_of_mul_le_mul_right hle hw_pos)

end

end Papers.arxiv_2512_13920
