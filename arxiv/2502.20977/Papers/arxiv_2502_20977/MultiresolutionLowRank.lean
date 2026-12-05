module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommi Heikkilä, "MultiResolution Low-Rank
   Regularization of Dynamic Imaging Problems", arXiv:2502.20977 (v1),
   https://arxiv.org/abs/2502.20977, DOI: https://doi.org/10.1007/978-3-031-92366-1_6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20977.LocalLowRank

/-!
# Multiresolution Low-Rank (MRLR) Decomposition, Operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`,
and Wavelet-Domain Regularization

This module formalizes Section 3 (`Multiresolution low-rank method`) of Tommi Heikkilä,
*MultiResolution Low-Rank Regularization of Dynamic Imaging Problems* (`arXiv:2502.20977v1`).

## Main declarations

* `Papers.arxiv_2502_20977.Orthogonal2DDWT`,
  `Papers.arxiv_2502_20977.identity2DDWT`,
  `Papers.arxiv_2502_20977.haar2DDWT`: 2D orthogonal discrete wavelet transform `\mathcal{W}`
  with scaling scale `j = 0` (`LL`) and directional detail scales `j = 1, \dots, J` (`HL, LH, HH`),
  modeled as a Hilbert-space linear isometric equivalence (`\mathcal{W}^{-1} = \mathcal{W}^*`),
  together with the trivial `J = 0` identity transform and a concrete `2 × 2` 2D Haar DWT (`J = 1`).
* `Papers.arxiv_2502_20977.waveletSeqOp`, `Papers.arxiv_2502_20977.waveletSeqInv`,
  `Papers.arxiv_2502_20977.sum_inner_waveletSeqOp`: framewise 2D DWT on dynamic image
  sequences and isometric inner-product preservation.
* `Papers.arxiv_2502_20977.mrlrNuclearFunctional`: the Multiresolution Low-Rank (MRLR)
  regularization functional in nuclear-norm form.
* `Papers.arxiv_2502_20977.mrlrLowRankOp`, `Papers.arxiv_2502_20977.mrlrLowRankAdj`,
  `Papers.arxiv_2502_20977.mrlrLowRankOp_adjoint_inner`,
  `Papers.arxiv_2502_20977.mrlrLowRankOp_mrlrLowRankAdj`,
  `Papers.arxiv_2502_20977.mrlrLowRankAdj_norm_eq`: the multiresolution low-rank operator
  `\mathcal{L}_{\mathcal{W}, \bm{p}}`, its exact Hilbert-space adjoint
  `\mathcal{L}_{\mathcal{W}, \bm{p}}^*`, and co-isometry / Parseval tight frame property.
* `Papers.arxiv_2502_20977.mrlrOpFunctional`,
  `Papers.arxiv_2502_20977.mrlrNuclearFunctional_eq_mrlrOpFunctional`: equivalence between
  the nuclear-norm MRLR objective and the `\ell^1` operator form.
* `Papers.arxiv_2502_20977.mrlrNuclearFunctional_eq_glrFunctional_of_identity`,
  `Papers.arxiv_2502_20977.haar2DDWT_mrlr_nonvacuity`: specialization to GLR and concrete
  intended-domain instantiation on `2 × 2` dynamic image sequences with `J = 1` Haar DWT.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{eq:MRLR_nuclear}`, and `\label{fig:mr-lr_scheme}`,
lines 286–397).

## Formalization Notes

Line 304 labels the diagonal wavelet `\psi(x_1)\psi(x_2)` as `\psi^{HL}` (repeating the label
of the horizontal wavelet on line 302) instead of `\psi^{HH}`, and line 328 states that
`\mathcal{L}_{\mathcal{W}, \bm{p}}` is unitary rather than a co-isometry
(`\mathcal{L}_{\mathcal{W}, \bm{p}} \mathcal{L}_{\mathcal{W}, \bm{p}}^* = \mathrm{id}`). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2502_20977

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Orthogonal 2D Discrete Wavelet Transform `\mathcal{W}` -/

section WaveletTransform

/-- Subband coefficient Hilbert space `\bigoplus_{j=0}^J \mathbb{R}^{N_{r,j} \times N_{c,j}}`
for a `(J + 1)`-scale 2D wavelet decomposition. -/
abbrev WaveletCoeffs {J : ℕ} (subbandRows subbandCols : Fin (J + 1) → ℕ) : Type :=
  EuclideanSpace ℝ (Σ j : Fin (J + 1), Fin (subbandRows j) × Fin (subbandCols j))

/-- Orthogonal 2D Discrete Wavelet Transform `\mathcal{W}` with `J` detail scales (`j = 1, ..., J`)
and scaling subband `j = 0`, modeled as a Hilbert-space linear isometric equivalence
(`\mathcal{W}^{-1} = \mathcal{W}^*`). -/
@[ext]
structure Orthogonal2DDWT (Nr Nc J : ℕ) where
  /-- Number of rows in the `j`-th wavelet subband array (`j = 0` scaling, `j ≥ 1` detail). -/
  subbandRows : Fin (J + 1) → ℕ
  /-- Number of columns in the `j`-th wavelet subband array (`j = 0` scaling, `j ≥ 1` detail). -/
  subbandCols : Fin (J + 1) → ℕ
  /-- Unitary/orthogonal wavelet analysis transform `f ↦ (c_j)_{j=0}^J`. -/
  transform : ImageFrame Nr Nc ≃ₗᵢ[ℝ] WaveletCoeffs subbandRows subbandCols

/-- Extract scale-`j` wavelet coefficients as an `ImageFrame`. -/
def waveletSubbandFrame {J : ℕ} {subbandRows subbandCols : Fin (J + 1) → ℕ}
    (c : WaveletCoeffs subbandRows subbandCols) (j : Fin (J + 1)) :
    ImageFrame (subbandRows j) (subbandCols j) :=
  WithLp.toLp 2 fun px : Fin (subbandRows j) × Fin (subbandCols j) ↦ WithLp.ofLp c ⟨j, px⟩

@[simp, grind =]
theorem waveletSubbandFrame_apply {J : ℕ} {subbandRows subbandCols : Fin (J + 1) → ℕ}
    (c : WaveletCoeffs subbandRows subbandCols) (j : Fin (J + 1))
    (px : Fin (subbandRows j) × Fin (subbandCols j)) :
    WithLp.ofLp (waveletSubbandFrame c j) px = WithLp.ofLp c ⟨j, px⟩ := rfl

/-- Identity 0-scale transform (`J = 0`), used to recover spatial LLR and GLR as special cases. -/
def identity2DDWT (Nr Nc : ℕ) : Orthogonal2DDWT Nr Nc 0 where
  subbandRows := fun _ ↦ Nr
  subbandCols := fun _ ↦ Nc
  transform :=
    { toLinearMap :=
        { toFun := fun f ↦ WithLp.toLp 2 fun q : Σ _ : Fin 1, Fin Nr × Fin Nc ↦ WithLp.ofLp f q.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      invFun := fun c ↦ WithLp.toLp 2 fun px : Fin Nr × Fin Nc ↦ WithLp.ofLp c ⟨0, px⟩
      left_inv := fun f ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun c ↦ by ext ⟨j, i, k⟩; fin_cases j; rfl
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Fintype.sum_sigma]
        simp
        rfl }

/-- Concrete 1-level (`J = 1`) 2D orthogonal Haar discrete wavelet transform on `2 × 2` images,
mapping `f` to `j = 0` scaling (`LL`, size `1 × 1`) and `j = 1` directional details (`HL, LH, HH`,
size `1 × 3`). -/
noncomputable def haar2DDWT : Orthogonal2DDWT 2 2 1 where
  subbandRows := fun _ ↦ 1
  subbandCols := fun j ↦ if (j : ℕ) = 0 then 1 else 3
  transform :=
    { toLinearMap :=
        { toFun := fun f ↦ WithLp.toLp 2 fun q : Σ j : Fin 2,
            Fin 1 × Fin (if (j : ℕ) = 0 then 1 else 3) ↦
            let a := WithLp.ofLp f (0, 0)
            let b := WithLp.ofLp f (1, 0)
            let c := WithLp.ofLp f (0, 1)
            let d := WithLp.ofLp f (1, 1)
            match q with
            | ⟨0, _⟩ => (a + b + c + d) / 2
            | ⟨1, (_, ⟨0, _⟩)⟩ => (a - b + c - d) / 2
            | ⟨1, (_, ⟨1, _⟩)⟩ => (a + b - c - d) / 2
            | ⟨1, (_, ⟨2, _⟩)⟩ => (a - b - c + d) / 2
          map_add' := fun f g ↦ by
            ext ⟨j, r, c⟩
            fin_cases j <;> fin_cases r <;> fin_cases c <;> simp <;> ring
          map_smul' := fun s f ↦ by
            ext ⟨j, r, c⟩
            fin_cases j <;> fin_cases r <;> fin_cases c <;> simp <;> ring }
      invFun := fun w ↦ WithLp.toLp 2 fun px : Fin 2 × Fin 2 ↦
        let sLL := WithLp.ofLp w ⟨0, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
        let dHL := WithLp.ofLp w ⟨1, (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
        let dLH := WithLp.ofLp w ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩)⟩
        let dHH := WithLp.ofLp w ⟨1, (⟨0, by decide⟩, ⟨2, by decide⟩)⟩
        match px with
        | (0, 0) => (sLL + dHL + dLH + dHH) / 2
        | (1, 0) => (sLL - dHL + dLH - dHH) / 2
        | (0, 1) => (sLL + dHL - dLH - dHH) / 2
        | (1, 1) => (sLL - dHL - dLH + dHH) / 2
      left_inv := fun f ↦ by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp <;> ring
      right_inv := fun w ↦ by
        ext ⟨j, r, c⟩
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp <;> ring
      norm_map' := fun f ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        rw [Fin.sum_univ_two]
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
        ring }

end WaveletTransform

/-! ### 2. Framewise Wavelet Sequence Operator and MRLR Objective (`\eqref{eq:MRLR_nuclear}`) -/

section MRLRObjective

/-- Framewise 2D orthogonal wavelet transform `\mathcal{W} : (f_t)_{t=1}^T \mapsto
(\mathcal{W} f_t)_{t=1}^T`, producing a dynamic coefficient sequence at each scale
`j \in \{0, \dots, J\}`. -/
def waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) :
    ImageSeq T Nr Nc →ₗ[ℝ] (∀ j : Fin (J + 1), ImageSeq T (W.subbandRows j) (W.subbandCols j)) where
  toFun f j := ofFrames fun t ↦ waveletSubbandFrame (W.transform (seqFrame f t)) j
  map_add' f g := by
    ext j ⟨t, r, c⟩
    have hf : seqFrame (f + g) t = seqFrame f t + seqFrame g t := by ext ⟨i, k⟩; rfl
    simp [ofFrames_def, hf, map_add]
  map_smul' s f := by
    ext j ⟨t, r, c⟩
    have hf : seqFrame (s • f) t = s • seqFrame f t := by ext ⟨i, k⟩; rfl
    simp [ofFrames_def, hf, map_smul]

/-- Inverse framewise 2D orthogonal wavelet transform `\mathcal{W}^{-1} = \mathcal{W}^*`. -/
noncomputable def waveletSeqInv {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J) :
    (∀ j : Fin (J + 1), ImageSeq T (W.subbandRows j) (W.subbandCols j)) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun := fun coeff ↦ ofFrames fun t ↦
    W.transform.symm (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
      Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry (coeff q.1) t q.2.1 q.2.2)
  map_add' := fun a b ↦ by
    ext ⟨t, i, k⟩
    have hc : (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
        Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry ((a + b) q.1) t q.2.1 q.2.2) =
        (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
          Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry (a q.1) t q.2.1 q.2.2) +
          (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
            Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry (b q.1) t q.2.1 q.2.2) := by
      ext ⟨j, r, c⟩; rfl
    dsimp only [ofFrames_def]
    rw [hc, map_add]
    rfl
  map_smul' := fun s a ↦ by
    ext ⟨t, i, k⟩
    have hc : (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
        Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry ((s • a) q.1) t q.2.1 q.2.2) =
        s • (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
          Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦ seqEntry (a q.1) t q.2.1 q.2.2) := by
      ext ⟨j, r, c⟩; rfl
    dsimp only [ofFrames_def]
    rw [hc, map_smul]
    rfl

@[simp, grind =]
theorem waveletSeqInv_waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (f : ImageSeq T Nr Nc) :
    waveletSeqInv W (waveletSeqOp W f) = f := by
  ext ⟨t, i, k⟩
  have hc : (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
      Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
      seqEntry (waveletSeqOp W f q.1) t q.2.1 q.2.2) =
      W.transform (seqFrame f t) := by
    ext ⟨j, r, c⟩
    rfl
  change WithLp.ofLp (W.transform.symm (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
      Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
      seqEntry (waveletSeqOp W f q.1) t q.2.1 q.2.2)) (i, k) = WithLp.ofLp f (t, i, k)
  rw [hc, W.transform.symm_apply_apply]
  rfl

@[simp, grind =]
theorem waveletSeqOp_waveletSeqInv {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (coeff : ∀ j : Fin (J + 1), ImageSeq T (W.subbandRows j) (W.subbandCols j)) :
    waveletSeqOp W (waveletSeqInv W coeff) = coeff := by
  ext j ⟨t, r, c⟩
  have hf : seqFrame (waveletSeqInv W coeff) t =
      W.transform.symm (WithLp.toLp 2 fun q : Σ j : Fin (J + 1),
        Fin (W.subbandRows j) × Fin (W.subbandCols j) ↦
        seqEntry (coeff q.1) t q.2.1 q.2.2) := by
    ext ⟨j', r', c'⟩
    rfl
  change WithLp.ofLp (waveletSubbandFrame (W.transform (seqFrame (waveletSeqInv W coeff) t)) j)
    (r, c) = WithLp.ofLp (coeff j) (t, r, c)
  rw [hf, W.transform.apply_symm_apply]
  rfl

/-- Scale-wise inner product preservation for `waveletSeqOp`:
`\sum_{j=0}^J \langle (\mathcal{W}\bm{f})_j, (\mathcal{W}\bm{g})_j \rangle =
\langle \bm{f}, \bm{g} \rangle`. -/
theorem sum_inner_waveletSeqOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    (f g : ImageSeq T Nr Nc) :
    ∑ j : Fin (J + 1), inner ℝ (waveletSeqOp W f j) (waveletSeqOp W g j) = inner ℝ f g := by
  simp_rw [inner_imageSeq_eq_sum_frames]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← W.transform.inner_map_map (seqFrame f t) (seqFrame g t)]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun px _ ↦ rfl

/-- Multiresolution Low-Rank (MRLR) regularization functional in nuclear-norm form
(`\eqref{eq:MRLR_nuclear}`):
`\mathrm{MRLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \sum_{j=0}^J \sum_{k=1}^{K_j} \|(\mathcal{M}_{\bm{p}(j,k)}\mathcal{W}\bm{f})_k\|_*`. -/
noncomputable def mrlrNuclearFunctional {T Nr Nc J M : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam * ∑ j : Fin (J + 1), ∑ k : Fin (K j),
      Matrix.nuclearNorm (patchedCasoratiOp (P j) (waveletSeqOp W f j) k)

/-- Definitional expansion of `mrlrNuclearFunctional`. -/
theorem mrlrNuclearFunctional_def {T Nr Nc J M : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    mrlrNuclearFunctional W P A m lam f =
      ‖blockDiagForward A f - m‖ ^ 2 +
        lam * ∑ j : Fin (J + 1), ∑ k : Fin (K j),
          Matrix.nuclearNorm (patchedCasoratiOp (P j) (waveletSeqOp W f j) k) :=
  rfl

/-- Non-negativity of `mrlrNuclearFunctional` for `0 ≤ lam`. -/
theorem mrlrNuclearFunctional_nonneg {T Nr Nc J M : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) {lam : ℝ} (hlam : 0 ≤ lam) (f : ImageSeq T Nr Nc) :
    0 ≤ mrlrNuclearFunctional W P A m lam f := by
  rw [mrlrNuclearFunctional_def]
  refine add_nonneg (sq_nonneg _) (mul_nonneg hlam ?_)
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ Matrix.nuclearNorm_nonneg _

end MRLRObjective

/-! ### 3. Operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`, Adjoint, and `\ell^1` Equivalence
(`\eqref{eq:MRLR_op}`) -/

section MRLROperator

/-- Index type `\Sigma (j : Fin (J + 1)) (k : Fin (K j)), Fin (r j k)` of multiresolution singular
value coefficients. -/
abbrev MRLRIndex {J : ℕ} (K : Fin (J + 1) → ℕ) (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ) : Type :=
  Σ (j : Fin (J + 1)) (k : Fin (K j)), Fin (r j k)

/-- Multiresolution low-rank analysis operator `\mathcal{L}_{\mathcal{W}, \bm{p}}`
(lines 319–328), stacking `\mathcal{L}_{\bm{p}(j)}(\mathcal{W}\bm{f})_j` across scales
`j = 0, \dots, J`. -/
def mrlrLowRankOp {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ) :
    ImageSeq T Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (MRLRIndex K r) where
  toFun x := WithLp.toLp 2 fun q : MRLRIndex K r ↦
    WithLp.ofLp (patchedLowRankOp (P q.1) (r q.1) (U q.1) (V q.1) (waveletSeqOp W x q.1))
      ⟨q.2.1, q.2.2⟩
  map_add' x y := by
    ext ⟨j, k, i⟩
    simp [map_add]
  map_smul' c x := by
    ext ⟨j, k, i⟩
    simp [map_smul]

/-- Adjoint synthesis operator `\mathcal{L}_{\mathcal{W}, \bm{p}}^*`, applying
`\mathcal{L}_{\bm{p}(j)}^*` at each scale `j` followed by `\mathcal{W}^{-1} = \mathcal{W}^*`. -/
noncomputable def mrlrLowRankAdj {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ) :
    EuclideanSpace ℝ (MRLRIndex K r) →ₗ[ℝ] ImageSeq T Nr Nc where
  toFun := fun y ↦ waveletSeqInv W fun j : Fin (J + 1) ↦
    patchedLowRankAdj (P j) (r j) (U j) (V j)
      (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦ WithLp.ofLp y ⟨j, q.1, q.2⟩)
  map_add' := fun y z ↦ by
    have hsub : (fun j : Fin (J + 1) ↦
        patchedLowRankAdj (P j) (r j) (U j) (V j)
          (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
            WithLp.ofLp (y + z) ⟨j, q.1, q.2⟩)) =
        (fun j : Fin (J + 1) ↦
          patchedLowRankAdj (P j) (r j) (U j) (V j)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
              WithLp.ofLp y ⟨j, q.1, q.2⟩)) +
        (fun j : Fin (J + 1) ↦
          patchedLowRankAdj (P j) (r j) (U j) (V j)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
              WithLp.ofLp z ⟨j, q.1, q.2⟩)) := by
      funext j
      have hyz : (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
          WithLp.ofLp (y + z) ⟨j, q.1, q.2⟩) =
          (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
            WithLp.ofLp y ⟨j, q.1, q.2⟩) +
            (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
              WithLp.ofLp z ⟨j, q.1, q.2⟩) := by
        ext ⟨k, i⟩; rfl
      simp only [Pi.add_apply, hyz, map_add]
    rw [hsub, map_add]
  map_smul' := fun c y ↦ by
    have hsub : (fun j : Fin (J + 1) ↦
        patchedLowRankAdj (P j) (r j) (U j) (V j)
          (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
            WithLp.ofLp (c • y) ⟨j, q.1, q.2⟩)) =
        c • (fun j : Fin (J + 1) ↦
          patchedLowRankAdj (P j) (r j) (U j) (V j)
            (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
              WithLp.ofLp y ⟨j, q.1, q.2⟩)) := by
      funext j
      have hcy : (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
          WithLp.ofLp (c • y) ⟨j, q.1, q.2⟩) =
          c • (WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦
            WithLp.ofLp y ⟨j, q.1, q.2⟩) := by
        ext ⟨k, i⟩; rfl
      simp only [Pi.smul_apply, hcy, map_smul]
    rw [hsub, map_smul]
    simp

/-- Exact Hilbert-space adjointness
`\langle \mathcal{L}_{\mathcal{W}, \bm{p}}\bm{x}, y \rangle =
\langle \bm{x}, \mathcal{L}_{\mathcal{W}, \bm{p}}^* y \rangle`. -/
theorem mrlrLowRankOp_adjoint_inner {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ)
    (x : ImageSeq T Nr Nc) (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    inner ℝ (mrlrLowRankOp W P r U V x) y = inner ℝ x (mrlrLowRankAdj W P r U V y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  rw [← sum_inner_waveletSeqOp W]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let yj : EuclideanSpace ℝ (Σ k : Fin (K j), Fin (r j k)) :=
    WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦ WithLp.ofLp y ⟨j, q.1, q.2⟩
  calc
    (∑ q : Σ k : Fin (K j), Fin (r j k),
        WithLp.ofLp y ⟨j, q.1, q.2⟩ *
          star (WithLp.ofLp (mrlrLowRankOp W P r U V x) ⟨j, q.1, q.2⟩))
        = inner ℝ (patchedLowRankOp (P j) (r j) (U j) (V j) (waveletSeqOp W x j)) yj := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun ⟨k, i⟩ _ ↦ rfl
    _ = inner ℝ (waveletSeqOp W x j)
          (patchedLowRankAdj (P j) (r j) (U j) (V j) yj) :=
          patchedLowRankOp_adjoint_inner (P j) (r j) (U j) (V j) (waveletSeqOp W x j) yj
    _ = inner ℝ (waveletSeqOp W x j) (waveletSeqOp W (mrlrLowRankAdj W P r U V y) j) := by
          dsimp only [mrlrLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk, yj]
          rw [waveletSeqOp_waveletSeqInv]

/-- Co-isometry identity
`\mathcal{L}_{\mathcal{W}, \bm{p}}(\mathcal{L}_{\mathcal{W}, \bm{p}}^* y) = y` when `\mathcal{W}`
is orthogonal and every scale-patch factor pair `(U j k, V j k)` has orthonormal columns. -/
theorem mrlrLowRankOp_mrlrLowRankAdj {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    {U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ}
    {V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ}
    (hU : ∀ j k, (U j k).IsOrthonormalCols)
    (hV : ∀ j k, (V j k).IsOrthonormalCols)
    (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    mrlrLowRankOp W P r U V (mrlrLowRankAdj W P r U V y) = y := by
  ext ⟨j, k, i⟩
  let yj : EuclideanSpace ℝ (Σ k : Fin (K j), Fin (r j k)) :=
    WithLp.toLp 2 fun q : Σ k : Fin (K j), Fin (r j k) ↦ WithLp.ofLp y ⟨j, q.1, q.2⟩
  have hstep := patchedLowRankOp_patchedLowRankAdj (P j) (r j) (hU j) (hV j) yj
  have hcoord : WithLp.ofLp (patchedLowRankOp (P j) (r j) (U j) (V j)
      (patchedLowRankAdj (P j) (r j) (U j) (V j) yj)) ⟨k, i⟩ = WithLp.ofLp y ⟨j, k, i⟩ :=
    congrFun (congrArg WithLp.ofLp hstep) ⟨k, i⟩
  dsimp only [mrlrLowRankOp, mrlrLowRankAdj, LinearMap.coe_mk, AddHom.coe_mk, yj]
  rw [waveletSeqOp_waveletSeqInv]
  exact hcoord

/-- Isometric embedding property `‖\mathcal{L}_{\mathcal{W}, \bm{p}}^* y‖ = ‖y‖` when every
scale-patch factor pair has orthonormal columns. -/
theorem mrlrLowRankAdj_norm_eq {T Nr Nc J : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    {U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ}
    {V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ}
    (hU : ∀ j k, (U j k).IsOrthonormalCols)
    (hV : ∀ j k, (V j k).IsOrthonormalCols)
    (y : EuclideanSpace ℝ (MRLRIndex K r)) :
    ‖mrlrLowRankAdj W P r U V y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← mrlrLowRankOp_adjoint_inner,
    mrlrLowRankOp_mrlrLowRankAdj W P r hU hV]

/-- Multiresolution Low-Rank (MRLR) regularization functional in `\ell^1` operator form
(`\eqref{eq:MRLR_op}`):
`\mathrm{MRLR}(\bm{f}) = \|\bm{\mathcal{A}}\bm{f} - \bm{m}\|_2^2 +
\lambda \|\mathcal{L}_{\mathcal{W}, \bm{p}}\bm{f}\|_1`. -/
noncomputable def mrlrOpFunctional {T Nr Nc J M : ℕ} (W : Orthogonal2DDWT Nr Nc J)
    {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    (U : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix (Fin ((P j).patchSize k)) (Fin (r j k)) ℝ)
    (V : ∀ (j : Fin (J + 1)) (k : Fin (K j)), Matrix (Fin T) (Fin (r j k)) ℝ)
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) (lam : ℝ) (f : ImageSeq T Nr Nc) : ℝ :=
  ‖blockDiagForward A f - m‖ ^ 2 +
    lam * ∑ q : MRLRIndex K r, |WithLp.ofLp (mrlrLowRankOp W P r U V f) q|

/-- Exact equivalence between the nuclear-norm MRLR objective (`\eqref{eq:MRLR_nuclear}`) and the
`\ell^1` operator MRLR objective (`\eqref{eq:MRLR_op}`) when `(U j k, V j k)` are compact SVD
factors of `(\mathcal{M}_{\bm{p}(j,k)} \mathcal{W}\bm{f})_k`. -/
theorem mrlrNuclearFunctional_eq_mrlrOpFunctional {T Nr Nc J M : ℕ}
    (W : Orthogonal2DDWT Nr Nc J) {K : Fin (J + 1) → ℕ}
    (P : ∀ j : Fin (J + 1), PatchPartition (W.subbandRows j) (W.subbandCols j) (K j))
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) (lam : ℝ)
    (r : ∀ j : Fin (J + 1), Fin (K j) → ℕ)
    (D : ∀ (j : Fin (J + 1)) (k : Fin (K j)),
      Matrix.CompactSVD ((P j).patchSize k) T (r j k))
    {f : ImageSeq T Nr Nc}
    (hD : ∀ j k, (D j k).IsCompactSVD (patchedCasoratiOp (P j) (waveletSeqOp W f j) k)) :
    mrlrNuclearFunctional W P A m lam f =
      mrlrOpFunctional W P r (fun j k ↦ (D j k).U) (fun j k ↦ (D j k).V) A m lam f := by
  rw [mrlrNuclearFunctional_def, mrlrOpFunctional]
  congr 2
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.CompactSVD.IsCompactSVD.nuclearNorm_eq (hD j k)]
  rcases (Matrix.CompactSVD.isCompactSVD_iff (D j k)
    (patchedCasoratiOp (P j) (waveletSeqOp W f j) k)).mp (hD j k) with
    ⟨hUjk, hVjk, hsjk, hEval⟩
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmat : (D j k).Uᵀ * patchedCasoratiOp (P j) (waveletSeqOp W f j) k * (D j k).V =
      Matrix.diagonal (D j k).s := by
    rw [hEval, Matrix.CompactSVD.eval_def]
    calc
      (D j k).Uᵀ * ((D j k).U * Matrix.diagonal (D j k).s * (D j k).Vᵀ) * (D j k).V
          = ((D j k).Uᵀ * (D j k).U) * Matrix.diagonal (D j k).s *
              ((D j k).Vᵀ * (D j k).V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (D j k).s := by
            rw [hUjk, hVjk, Matrix.one_mul, Matrix.mul_one]
  simp only [mrlrLowRankOp, LinearMap.coe_mk, AddHom.coe_mk, patchedLowRankOp_apply, hmat,
    Matrix.diagonal_apply_eq]
  exact (abs_of_nonneg (hsjk i)).symm

/-- With `J = 0`, `identity2DDWT`, and a single global patch, `mrlrNuclearFunctional` reduces
to the Global Low-Rank functional `glrFunctional`. -/
theorem mrlrNuclearFunctional_eq_glrFunctional_of_identity {T Nr Nc M : ℕ}
    (A : Fin T → ImageFrame Nr Nc →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    (m : MeasurementSeq T M) (lam : ℝ) (f : ImageSeq T Nr Nc) :
    mrlrNuclearFunctional (identity2DDWT Nr Nc) (fun _ ↦ globalPatchPartition Nr Nc) A m lam f =
      glrFunctional A m lam f := by
  change ‖blockDiagForward A f - m‖ ^ 2 +
      lam * ∑ j : Fin 1, ∑ k : Fin 1,
        Matrix.nuclearNorm
          (patchedCasoratiOp (globalPatchPartition Nr Nc)
            (waveletSeqOp (identity2DDWT Nr Nc) f j) k) =
    glrFunctional A m lam f
  rw [glrFunctional_def, Fin.sum_univ_one, Fin.sum_univ_one]
  have hmat :
      patchedCasoratiOp (globalPatchPartition Nr Nc) (waveletSeqOp (identity2DDWT Nr Nc) f 0) 0 =
        casoratiOp T Nr Nc f := by
    ext r t
    rfl
  rw [hmat]
  rfl

/-- Intended-domain non-vacuity witness: on `T = 2` frames of `2 × 2` images with the 2D Haar DWT
(`J = 1`) and directional subband patches (`K_0 = 1` patch of size `1 × 1`, `K_1 = 3` directional
patches of size `1 × 1`), `mrlrNuclearFunctional_eq_mrlrOpFunctional` and the co-isometry
identity `mrlrLowRankOp_mrlrLowRankAdj` hold simultaneously on a non-zero dynamic image sequence. -/
theorem haar2DDWT_mrlr_nonvacuity :
    ∃ (f : ImageSeq 2 2 2)
      (A : Fin 2 → ImageFrame 2 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (P : ∀ j : Fin 2, PatchPartition (haar2DDWT.subbandRows j) (haar2DDWT.subbandCols j)
        (haar2DDWT.subbandCols j))
      (r : ∀ j : Fin 2, Fin (haar2DDWT.subbandCols j) → ℕ)
      (D : ∀ (j : Fin 2) (k : Fin (haar2DDWT.subbandCols j)),
        Matrix.CompactSVD ((P j).patchSize k) 2 (r j k)),
      f ≠ 0 ∧
      (∀ j k, ((D j k).U).IsOrthonormalCols) ∧
      (∀ j k, ((D j k).V).IsOrthonormalCols) ∧
      (∀ j k, (D j k).IsCompactSVD (patchedCasoratiOp (P j) (waveletSeqOp haar2DDWT f j) k)) ∧
      mrlrNuclearFunctional haar2DDWT P A 0 1 f =
        mrlrOpFunctional haar2DDWT P r (fun j k ↦ (D j k).U) (fun j k ↦ (D j k).V)
          A 0 1 f := by
  let f : ImageSeq 2 2 2 := WithLp.toLp 2 fun q : Fin 2 × Fin 2 × Fin 2 ↦
    if q = (0, 0, 0) then 2 else 0
  let A : Fin 2 → ImageFrame 2 2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := fun _ ↦
    { toFun := fun img ↦ WithLp.toLp 2 fun idx : Fin 4 ↦
        WithLp.ofLp img ((colMajorEquiv 2 2).symm idx)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P0 : PatchPartition 1 1 1 := globalPatchPartition 1 1
  let P1 : PatchPartition 1 3 3 :=
    { patchSize := fun _ ↦ 1
      pixelEquiv :=
        { toFun := fun q ↦ (0, q.1)
          invFun := fun px ↦ ⟨px.2, 0⟩
          left_inv := fun ⟨k, i⟩ ↦ by fin_cases i; rfl
          right_inv := fun ⟨r, c⟩ ↦ by fin_cases r; rfl } }
  let P : ∀ j : Fin 2, PatchPartition 1 (if (j : ℕ) = 0 then 1 else 3)
      (if (j : ℕ) = 0 then 1 else 3) :=
    Fin.cases P0 (fun i ↦ Fin.cases P1 (fun k ↦ Fin.elim0 k) i)
  let r : ∀ j : Fin 2, Fin (if (j : ℕ) = 0 then 1 else 3) → ℕ :=
    fun j k ↦ min ((P j).patchSize k) 2
  let D : ∀ (j : Fin 2) (k : Fin (if (j : ℕ) = 0 then 1 else 3)),
      Matrix.CompactSVD ((P j).patchSize k) 2 (r j k) :=
    fun j k ↦ Matrix.canonicalThinSVD (patchedCasoratiOp (P j) (waveletSeqOp haar2DDWT f j) k)
  have hD : ∀ j k, (D j k).IsCompactSVD (patchedCasoratiOp (P j) (waveletSeqOp haar2DDWT f j) k) :=
    fun j k ↦ (Matrix.isOrderedThinSVD_canonicalThinSVD _).1
  refine ⟨f, A, P, r, D, ?_, ?_, ?_, hD, ?_⟩
  · intro hf0
    have h000 : WithLp.ofLp f (0, 0, 0) = 0 := by rw [hf0]; rfl
    simp [f] at h000
  · intro j k; exact (hD j k).1
  · intro j k; exact (hD j k).2.1
  · exact mrlrNuclearFunctional_eq_mrlrOpFunctional haar2DDWT P A 0 1 r D hD

end MRLROperator

end Papers.arxiv_2502_20977
