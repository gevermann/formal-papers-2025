module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LBFGS
public import Papers.arxiv_2502_12298.Defs

/-!
# SR1 Quasi-Newton Algebra, Spectral Factorizations, and Lemma 2.1 (`arXiv:2502.12298`)

Formalizes the limited-memory SR1 matrix algebra and Frobenius/operator norm bounds in Sections 1–2
(`Sections/Intro.tex` and `Sections/LimitedSimRank1.tex`):

1. **Secant equation and L-BFGS vs. SR1 definiteness contrast**.
2. **Limited-memory SR1 window representations and partial eigendecomposition**: prefix
agreement with `sr1Seq`, general shifted
   Byrd–Nocedal–Schnabel compact form for arbitrary iteration `k`, and partial eigendecomposition
   at `B₀ = δ • 1`.
3. **Lemma 2.1**: Uniform Frobenius and Euclidean operator norm bounds
   `‖B‖_F ≤ δ_max √n + m / (ε ε̃)` for limited-memory SR1 windows `lsr1ApproxMatrix` (and the
   warm-up prefix `k + 1 ≤ m` coincidence with `sr1Seq`).

## Source correspondence

- `Sections/Intro.tex` (secant condition & `\label{eqn:LBFGS}`):
  `secant_eq_sr1Update_of_accept`, `bfgs_posDef_descent_contrast`, `lbfgs_posDef_descent_contrast`,
  `sr1_indefinite_ascent_witness`.
- `Sections/LimitedSimRank1.tex`:
  - `\label{eq:SR1_B0}` & `\label{eqn:compactSR1}`: `lsr1ApproxMatrix_eq_sr1Seq_of_le`,
    `isSymm_lsr1ApproxMatrix`, `lsr1ApproxMatrix_compact_of_le`,
    `lsr1ApproxMatrix_compact_shifted`, `lsr1ApproxMatrix_partial_eigendecomp`.
  - `\label{lemma:1}`: `lemma_lsr1_frobenius_bound_at`, `lemma_lsr1_frobenius_bound`,
    `lemma_lsr1_frobenius_bound_of_Ioo`, `lemma_lsr1_prefix_eq_sr1Seq`,
    `lemma_lsr1_opNorm_bound_at`, `lemma_lsr1_opNorm_bound`.

## Formalization notes

See `Papers/arxiv_2502_12298/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_12298/Errata.lean`.
-/

public section

namespace Papers.arxiv_2502_12298

open Matrix Optimization PaperLib.Optimization
open scoped InnerProductSpace

section SecantAndDefiniteness

/-- Under `0 ≤ ε` and `sr1Accept ε B (secantStep θ k) (secantGradDiff f θ k)`, the SR1 update
satisfies the secant equation `B_{k+1} s_k = y_k`. -/
theorem secant_eq_sr1Update_of_accept {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {B : Matrix (Fin n) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hacc : sr1Accept ε B (secantStep θ k) (secantGradDiff f θ k)) :
    sr1Update B (secantStep θ k) (secantGradDiff f θ k) *ᵥ secantStep θ k =
      secantGradDiff f θ k :=
  sr1Update_mulVec (sr1Accept.denom_ne_zero hε hacc)

/-- Direct BFGS updates preserve positive definiteness and always yield strict descent
directions. -/
theorem bfgs_posDef_descent_contrast {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {s y g : Fin n → ℝ} (hs : s ≠ 0) (hys : 0 < y ⬝ᵥ s) (hg : g ≠ 0) :
    (bfgsUpdate B s y).PosDef ∧ g ⬝ᵥ (-((bfgsUpdate B s y)⁻¹ *ᵥ g)) < 0 :=
  ⟨posDef_bfgsUpdate hB hs hys, bfgsUpdate_descent hB hs hys hg⟩

/-- Scaled limited-memory inverse BFGS matrices are positive definite and yield strict descent
directions whenever all curvature pairs satisfy `0 < y ⬝ᵥ s`. -/
theorem lbfgs_posDef_descent_contrast {n : ℕ} {pairs : List ((Fin n → ℝ) × (Fin n → ℝ))}
    (hcurv : ∀ p ∈ pairs, 0 < p.2 ⬝ᵥ p.1) {g : Fin n → ℝ} (hg : g ≠ 0) :
    (lbfgsInvMatrix (lbfgsScaleGamma pairs • (1 : Matrix (Fin n) (Fin n) ℝ)) pairs).PosDef ∧
      g ⬝ᵥ lbfgsDir pairs g < 0 :=
  ⟨posDef_lbfgsInvMatrix_scaled hcurv, dotProduct_lbfgsDir_lt_zero hcurv hg⟩

/-- Unlike BFGS/L-BFGS, an accepted SR1 update from a positive-definite initial matrix `B₀ = I₂`
preserves symmetry yet can become strictly indefinite (having both negative and positive Rayleigh
quotients). -/
theorem sr1_indefinite_ascent_witness :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℝ) (s y : Fin 2 → ℝ),
      B₀.PosDef ∧ sr1Accept (1 / 2) B₀ s y ∧ (sr1Update B₀ s y).IsSymm ∧
      sr1Update B₀ s y *ᵥ s = y ∧
      (∃ u : Fin 2 → ℝ, u ⬝ᵥ (sr1Update B₀ s y *ᵥ u) < 0) ∧
      (∃ v : Fin 2 → ℝ, 0 < v ⬝ᵥ (sr1Update B₀ s y *ᵥ v)) := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let s : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![-1, 0]
  have hr : sr1Residual B₀ s y = ![-2, 0] := by
    ext i
    fin_cases i <;> simp [B₀, s, y, sr1Residual_apply, Matrix.mulVec, dotProduct]
    norm_num
  have hs_norm : ‖WithLp.toLp 2 s‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [s]
  have hr_norm : ‖WithLp.toLp 2 (sr1Residual B₀ s y)‖ = 2 := by
    rw [hr, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hdot : s ⬝ᵥ sr1Residual B₀ s y = -2 := by
    rw [hr, dotProduct, Fin.sum_univ_two]
    simp [s]
  have hacc : sr1Accept (1 / 2) B₀ s y := by
    rw [sr1Accept_iff, hs_norm, hr_norm, hdot]
    norm_num
  have hB₁ : sr1Update B₀ s y = Matrix.diagonal ![-1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [sr1Update_apply, hdot, hr] <;> norm_num [B₀]
  refine ⟨B₀, s, y, Matrix.PosDef.one, hacc, isSymm_sr1Update Matrix.isSymm_one s y,
    sr1Update_mulVec (by rw [hdot]; norm_num), ⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩⟩
  · rw [hB₁, dotProduct, Fin.sum_univ_two]
    simp [Matrix.mulVec_diagonal]
  · rw [hB₁, dotProduct, Fin.sum_univ_two]
    simp [Matrix.mulVec_diagonal]

end SecantAndDefiniteness

section WindowAndSpectral

private lemma sr1Window_map_range {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) (r : ℕ) :
    sr1Window B₀ ((List.range r).map fun i ↦ (s i, y i)) = sr1Seq B₀ s y r := by
  induction r with
  | zero => simp [sr1Window_nil, sr1Seq_zero]
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, sr1Window_concat, ih, sr1Seq_succ]

/-- In the warm-up regime `k ≤ m`, the limited-memory SR1 window `lsr1ApproxMatrix B₀ s y m k`
agrees identically with the full-memory sequence `sr1Seq B₀ s y k`. -/
theorem lsr1ApproxMatrix_eq_sr1Seq_of_le {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (s y : ℕ → Fin n → ℝ) {m k : ℕ} (hkm : k ≤ m) :
    lsr1ApproxMatrix B₀ s y m k = sr1Seq B₀ s y k := by
  rw [lsr1ApproxMatrix_def, lsr1WindowPairs_def, min_eq_right hkm]
  have hsub : k - k = 0 := Nat.sub_self k
  simp_rw [hsub, Nat.zero_add]
  exact sr1Window_map_range B₀ s y k

/-- Whenever `B₀` is symmetric, every limited-memory SR1 matrix `lsr1ApproxMatrix B₀ s y m k` is
symmetric. -/
theorem isSymm_lsr1ApproxMatrix {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsSymm)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ) : (lsr1ApproxMatrix B₀ s y m k).IsSymm := by
  rw [lsr1ApproxMatrix_def]
  exact isSymm_sr1Window hB₀ _

/-- In the warm-up regime `k ≤ m`, `lsr1ApproxMatrix B₀ s y m k` admits the Byrd–Nocedal–Schnabel
compact representation with invertible kernel matrix whenever every intermediate denominator is
nonzero. -/
theorem lsr1ApproxMatrix_compact_of_le {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.IsSymm)
    (s y : ℕ → Fin n → ℝ) {m k : ℕ} (hkm : k ≤ m)
    (hdenom : ∀ j : ℕ, j < k → s j ⬝ᵥ sr1Residual (sr1Seq B₀ s y j) (s j) (y j) ≠ 0) :
    IsUnit (sr1CompactKernel B₀ (sr1ColsMatrix s k) (sr1ColsMatrix y k)).det ∧
      lsr1ApproxMatrix B₀ s y m k =
        sr1CompactMatrix B₀ (sr1ColsMatrix s k) (sr1ColsMatrix y k) := by
  rw [lsr1ApproxMatrix_eq_sr1Seq_of_le B₀ s y hkm]
  exact sr1Seq_eq_sr1CompactMatrix hB₀ s y k hdenom

/-- For arbitrary iteration `k`, shifting the window start to `k - min m k` gives the exact
Byrd–Nocedal–Schnabel compact representation of length `r = min m k` for
`lsr1ApproxMatrix B₀ s y m k`. -/
theorem lsr1ApproxMatrix_compact_shifted {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : B₀.IsSymm) (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hdenom : ∀ j : ℕ, j < min m k →
      let s' := fun i ↦ s (k - min m k + i);
      let y' := fun i ↦ y (k - min m k + i);
      s' j ⬝ᵥ sr1Residual (sr1Seq B₀ s' y' j) (s' j) (y' j) ≠ 0) :
    let r := min m k;
    let s' := fun i ↦ s (k - r + i);
    let y' := fun i ↦ y (k - r + i);
    IsUnit (sr1CompactKernel B₀ (sr1ColsMatrix s' r) (sr1ColsMatrix y' r)).det ∧
      lsr1ApproxMatrix B₀ s y m k =
        sr1CompactMatrix B₀ (sr1ColsMatrix s' r) (sr1ColsMatrix y' r) := by
  dsimp only
  set r := min m k
  set s' := fun i ↦ s (k - r + i)
  set y' := fun i ↦ y (k - r + i)
  have hseq : lsr1ApproxMatrix B₀ s y m k = sr1Seq B₀ s' y' r := by
    rw [lsr1ApproxMatrix_def, lsr1WindowPairs_def]
    exact sr1Window_map_range B₀ s' y' r
  rw [hseq]
  exact sr1Seq_eq_sr1CompactMatrix hB₀ s' y' r hdenom

/-- Partial eigendecomposition of `lsr1ApproxMatrix (δ • 1) s y m k`: whenever `r = min m k ≤ n`
and every window step has nonzero SR1 denominator, there exist orthonormal-column matrices
`U_par ∈ ℝ^{n × r}` and `U_perp ∈ ℝ^{n × (n - r)}` forming an orthogonal matrix
`U = [U_par | U_perp]` and parallel eigenvalues `lam_hat : Fin r → ℝ` yielding the diagonalized
and parallel block factorizations of `lsr1ApproxMatrix (δ • 1) s y m k`. -/
theorem lsr1ApproxMatrix_partial_eigendecomp {n : ℕ} (δ : ℝ) (s y : ℕ → Fin n → ℝ)
    (m k : ℕ) (hrn : min m k ≤ n)
    (hdenom : ∀ j : ℕ, j < min m k →
      let s' := fun i ↦ s (k - min m k + i);
      let y' := fun i ↦ y (k - min m k + i);
      s' j ⬝ᵥ sr1Residual (sr1Seq (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s' y' j)
        (s' j) (y' j) ≠ 0) :
    let r := min m k;
    ∃ (U_par : Matrix (Fin n) (Fin r) ℝ) (U_perp : Matrix (Fin n) (Fin (n - r)) ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ) (lam_hat : Fin r → ℝ),
      U_par = U.submatrix id (Fin.castLE hrn) ∧
      U_perp = U.submatrix id (fun j ↦ ⟨r + j.1, by omega⟩) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      U_parᵀ * U_par = 1 ∧ U_perpᵀ * U_perp = 1 ∧ U_parᵀ * U_perp = 0 ∧
      lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m k =
        δ • 1 + U_par * Matrix.diagonal lam_hat * U_parᵀ ∧
      lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m k =
        U * Matrix.diagonal (fun i : Fin n ↦
          if h : i.1 < r then δ + lam_hat ⟨i.1, h⟩ else δ) * Uᵀ := by
  dsimp only
  set r := min m k
  set s' := fun i ↦ s (k - r + i)
  set y' := fun i ↦ y (k - r + i)
  set B₀ : Matrix (Fin n) (Fin n) ℝ := δ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hB₀ : B₀.IsSymm := Matrix.IsSymm.smul Matrix.isSymm_one δ
  obtain ⟨_, hcomp⟩ := lsr1ApproxMatrix_compact_shifted hB₀ s y m k hdenom
  set S := sr1ColsMatrix s' r
  set Y := sr1ColsMatrix y' r
  set Ψ := sr1CompactPsi B₀ S Y
  set K := sr1CompactKernel B₀ S Y
  have hK_symm : K.IsSymm := isSymm_sr1CompactKernel hB₀ S Y
  have hKinv_symm : K⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hK_symm.eq]
  obtain ⟨U_par, U_perp, U, lam_hat, hpp, hqq, hpq, hUTU, hUUT, hpar, hperp, h1, h2⟩ :=
    exists_partial_eigendecomp_of_compact hrn δ Ψ K⁻¹ hKinv_symm
  have hcomp' : lsr1ApproxMatrix B₀ s y m k = δ • 1 + Ψ * K⁻¹ * Ψᵀ := by
    rw [hcomp, sr1CompactMatrix_def]
  refine ⟨U_par, U_perp, U, lam_hat, hpar, hperp, hUTU, hUUT, hpp, hqq, hpq, ?_, ?_⟩
  · rw [hcomp', h1]
  · rw [hcomp', h2]

end WindowAndSpectral

section Lemma21

open scoped Matrix.Norms.Frobenius

/-- Limited-memory SR1 window Frobenius norm bound (general index `k`): under `0 < ε`, `0 < ε̃`,
`|δ| ≤ δ_max`, and step-wise window acceptance `sr1WindowAccepted ε ε̃ (δ • 1)
(lsr1WindowPairs s y m k)`, the matrix satisfies `‖B‖_F ≤ δ_max √n + m / (ε ε̃)`. -/
theorem lemma_lsr1_frobenius_bound_at {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ : |δ| ≤ δ_max)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m k)) :
    ‖lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m k‖ ≤
      δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by
  rw [lsr1ApproxMatrix_def]
  refine (frobeniusNorm_sr1Window_scaled_le_of_abs_le hε hεt hδ _ hacc).trans ?_
  rw [length_lsr1WindowPairs]
  have hmin : ((min m k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (min_le_left m k)
  gcongr

/-- Limited-memory SR1 window Frobenius norm bound at step `k + 1`. -/
theorem lemma_lsr1_frobenius_bound {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ : |δ| ≤ δ_max)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m (k + 1))) :
    ‖lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m (k + 1)‖ ≤
      δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) :=
  lemma_lsr1_frobenius_bound_at hε hεt hδ s y m (k + 1) hacc

/-- Limited-memory SR1 window Frobenius norm bound at step `k + 1` specialized to
`0 < δ < δ_max`. -/
theorem lemma_lsr1_frobenius_bound_of_Ioo {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ0 : 0 < δ) (hδmax : δ < δ_max)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m (k + 1))) :
    ‖lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m (k + 1)‖ ≤
      δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) :=
  lemma_lsr1_frobenius_bound hε hεt (by rw [abs_of_pos hδ0]; exact hδmax.le) s y m k hacc

/-- In the warm-up prefix `k + 1 ≤ m`, `sr1Seq (δ • 1) s y (k + 1)` coincides with
`lsr1ApproxMatrix` and satisfies the same Frobenius norm bound. -/
theorem lemma_lsr1_prefix_eq_sr1Seq {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ : |δ| ≤ δ_max)
    (s y : ℕ → Fin n → ℝ) {m k : ℕ} (hkm : k + 1 ≤ m)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m (k + 1))) :
    sr1Seq (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y (k + 1) =
        lsr1ApproxMatrix (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m (k + 1) ∧
      ‖sr1Seq (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y (k + 1)‖ ≤
        δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by
  have heq := (lsr1ApproxMatrix_eq_sr1Seq_of_le (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y hkm).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  exact lemma_lsr1_frobenius_bound hε hεt hδ s y m k hacc

/-- Induced Euclidean operator norm bound for `lsr1LinOp` at any step `k`. -/
theorem lemma_lsr1_opNorm_bound_at {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ : |δ| ≤ δ_max)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m k)) :
    ‖lsr1LinOp (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m k‖ ≤
      δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) := by
  rw [lsr1LinOp_def, lsr1ApproxMatrix_def]
  refine (opNorm_toEuclideanLin_sr1Window_le hε hεt _ _ hacc).trans ?_
  rw [frobeniusNorm_smul_one, length_lsr1WindowPairs]
  have hmin : ((min m k : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (min_le_left m k)
  gcongr

/-- Induced Euclidean operator norm bound for `lsr1LinOp` at step `k + 1`. -/
theorem lemma_lsr1_opNorm_bound {n : ℕ} {ε εtilde δ δ_max : ℝ}
    (hε : 0 < ε) (hεt : 0 < εtilde) (hδ : |δ| ≤ δ_max)
    (s y : ℕ → Fin n → ℝ) (m k : ℕ)
    (hacc : sr1WindowAccepted ε εtilde (δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      (lsr1WindowPairs s y m (k + 1))) :
    ‖lsr1LinOp (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) s y m (k + 1)‖ ≤
      δ_max * Real.sqrt n + (m : ℝ) / (ε * εtilde) :=
  lemma_lsr1_opNorm_bound_at hε hεt hδ s y m (k + 1) hacc

end Lemma21

end Papers.arxiv_2502_12298
