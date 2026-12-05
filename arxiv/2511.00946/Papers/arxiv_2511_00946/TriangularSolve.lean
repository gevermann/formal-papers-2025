module

/- Source paper attribution (adapted work):
   Adapted from: Fenglong Song, Roland Schwan, Yuwen Chen, and Colin N. Jones,
   "Parallel KKT Solver in PIQP for Multistage Optimization", arXiv:2511.00946 (v1),
   https://arxiv.org/abs/2511.00946.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   Papers/arxiv_2511_00946/README.md.
-/

public import Papers.arxiv_2511_00946.ParallelCholesky

/-!
# Parallel Forward and Backward Triangular Solve (Section 3.2)

Formalizes Section 3.2 (`alg:parallel_forward_substitution`, `alg:parallel_backward_substitution`,
Equations `(9a)`–`(12c)`, lines 487–629) of *Parallel KKT Solver in PIQP for Multistage
Optimization* (`arXiv:2511.00946v1`):

1. **Parallel forward substitution (`alg2Forward`)**: implements the two-phase forward solve
   $\hat{L} \Delta \hat{y} = \hat{r}$ (`\label{alg:parallel_forward_substitution}`,
   Equations `(9a)`–`(10)`), computing segment vectors $\Delta \hat{y}_{*,k} = \hat{\Gamma}_k^{-1}
   \hat{r}_{*,k}$ in parallel, forming the separator/global intermediate right-hand side
   $\Delta \tilde{y}$, and solving $\hat{\Omega} \Delta \hat{y}_{\mathrm{tail}} = \Delta \tilde{y}$
   sequentially.
2. **Parallel backward substitution (`alg3Backward`)**: implements the two-phase backward solve
   $\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$ (`\label{alg:parallel_backward_substitution}`,
   Equations `(11)`–`(12c)`), solving $\hat{\Omega}^\top \Delta \hat{x}_{\mathrm{tail}} =
   \Delta \hat{y}_{\mathrm{tail}}$ sequentially and each segment system
   $\hat{\Gamma}_k^\top \Delta \hat{x}_{*,k} = \Delta \tilde{x}_{*,k}$ in parallel.
3. **End-to-end KKT equivalence**: proves
   $\hat{L} \Delta \hat{y} = \hat{r}$, $\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$, and
   $\Psi (P^\top \Delta \hat{x}) = r$ for every SPD `BlockTridiagArrowKKT`, plus concrete
   verification on `coupledWitnessQP 3`.

## Main declarations

- `Papers.arxiv_2511_00946.alg2Forward`,
  `Papers.arxiv_2511_00946.lHat_mulVec_alg2Forward`,
  `Papers.arxiv_2511_00946.alg2Forward_eq_inv_mulVec`.
- `Papers.arxiv_2511_00946.alg3Backward`,
  `Papers.arxiv_2511_00946.lHat_transpose_mulVec_alg3Backward`,
  `Papers.arxiv_2511_00946.alg3Backward_eq_inv_mulVec`.
- `Papers.arxiv_2511_00946.parallelKKTSolve`,
  `Papers.arxiv_2511_00946.toMatrix_mulVec_parallelKKTSolve`,
  `Papers.arxiv_2511_00946.parallelKKTSolve_eq_inv_mulVec`,
  `Papers.arxiv_2511_00946.witness3_parallel_solve_correct`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 3.2, Algorithm 2 (`\label{alg:parallel_forward_substitution}`, lines 489–517) and
    Equations `(9a)`–`(10)` (`\label{eq:forward_subs_DE}`–`\label{eq:forward_subs_seq}`,
    lines 566–587): `alg2ForwardSeg`, `yTilde`, `alg2ForwardTail`, `alg2Forward`,
    `lHat_mulVec_alg2Forward`.
  - Section 3.2, Algorithm 3 (`\label{alg:parallel_backward_substitution}`, lines 520–549) and
    Equations `(11)`–`(12c)` (`\label{eq:backward_subs_seq}`–`\label{eq:backward_subs_DE}`,
    lines 601–626): `alg3BackwardTail`, `xTildeSeg`, `alg3BackwardSeg`, `alg3Backward`,
    `lHat_transpose_mulVec_alg3Backward`, `toMatrix_mulVec_parallelKKTSolve`.

## Formalization Notes

- Repairs the three printed-pseudocode errors in Algorithm 2 (`ifacconf.tex` lines 497, 500, 513)
  and the stage-update overwrite/sign error in Algorithm 3 (`ifacconf.tex` line 540); see
  `README.md#formalization-notes` Items 1–2 and `ErrataCounterexamples.lean`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-! ### 1. Block Vector Views on `PermIdx` and `TailIdx` -/

section VectorViews

/-- Extracts the segment slice $\hat{r}_{*,k} : \mathrm{SegIdx}\ k \to \mathbb{R}$ from a
permuted vector `v : part.PermIdx → ℝ`. -/
def permSegVec {part : BlockPartition} (v : part.PermIdx → ℝ) (k : Fin part.threads) :
    SegIdx part k → ℝ :=
  fun u ↦ v (segEmbed part k u)

@[simp]
theorem permSegVec_apply {part : BlockPartition} (v : part.PermIdx → ℝ) (k : Fin part.threads)
    (u : SegIdx part k) : permSegVec v k u = v ⟨.seg k u.1, u.2⟩ := rfl

/-- Extracts the tail slice (separators and global entries) from a permuted vector. -/
def permTailVec {part : BlockPartition} (v : part.PermIdx → ℝ) : TailIdx part → ℝ :=
  fun t ↦ v (tailEmbed part t)

@[simp]
theorem permTailVec_sep {part : BlockPartition} (v : part.PermIdx → ℝ)
    (s : Fin (part.threads - 1)) (a : Fin (part.sepDim s)) :
    permTailVec v ⟨.sep s, a⟩ = v ⟨.sep s, a⟩ := rfl

@[simp]
theorem permTailVec_glob {part : BlockPartition} (v : part.PermIdx → ℝ) (a : Fin part.globalDim) :
    permTailVec v ⟨.glob, a⟩ = v ⟨.glob, a⟩ := rfl

end VectorViews

/-!
### 2. Parallel Forward Substitution
(`alg:parallel_forward_substitution`, Eqs. `(9a)`–`(10)`)
-/

section ForwardSubstitution

/-- Auxiliary recursion for segment forward substitution (Algorithm 2 lines 497–498 corrected to
thread the updated right-hand side $\Delta \hat{y}_{i+1,k}$ into stage $i+1$). -/
noncomputable def alg2ForwardSegAux {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    (i : ℕ) → (hi : i < part.segLen k) → Fin (part.segDim k ⟨i, hi⟩) → ℝ
  | 0, hi =>
    (dHat K hPsi k ⟨0, hi⟩)⁻¹ *ᵥ fun a : Fin (part.segDim k ⟨0, hi⟩) ↦
      rVec ⟨.seg k ⟨0, hi⟩, a⟩
  | i + 1, hi =>
    let yPrev := alg2ForwardSegAux K hPsi rVec k i (Nat.lt_of_succ_lt hi)
    let rhs : Fin (part.segDim k ⟨i + 1, hi⟩) → ℝ :=
      (fun a : Fin (part.segDim k ⟨i + 1, hi⟩) ↦ rVec ⟨.seg k ⟨i + 1, hi⟩, a⟩) -
        eHat K hPsi k ⟨i, Nat.lt_sub_of_add_lt hi⟩ *ᵥ yPrev
    (dHat K hPsi k ⟨i + 1, hi⟩)⁻¹ *ᵥ rhs

/-- Parallel-phase segment solution $\Delta \hat{y}_{*,k}$ (`alg:parallel_forward_substitution`
lines 497–498, Eq. `(9a)`). -/
noncomputable def alg2ForwardSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    SegIdx part k → ℝ :=
  fun u ↦ alg2ForwardSegAux K hPsi rVec k u.1.val u.1.isLt u.2

private lemma dHat_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (v : Fin (part.segDim k i) → ℝ) :
    dHat K hPsi k i *ᵥ ((dHat K hPsi k i)⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (dHat K hPsi k i).det :=
    isUnit_iff_ne_zero.2 (dHat_det_pos K hPsi k i).ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Exact segment solve identity $\hat{\Gamma}_k \Delta \hat{y}_{*,k} = \hat{r}_{*,k}$ (Eq. `(9a)`).
-/
theorem gammaHat_mulVec_alg2ForwardSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    gammaHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k = permSegVec rVec k := by
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, sum_segIdx, permSegVec_apply]
  rcases i with ⟨iv, ilt⟩
  cases iv with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, ilt⟩]
    · have hrow : (∑ c : Fin (part.segDim k ⟨0, ilt⟩),
          gammaHat K hPsi k ⟨⟨0, ilt⟩, a⟩ ⟨⟨0, ilt⟩, c⟩ *
            alg2ForwardSeg K hPsi rVec k ⟨⟨0, ilt⟩, c⟩) =
          (dHat K hPsi k ⟨0, ilt⟩ *ᵥ alg2ForwardSegAux K hPsi rVec k 0 ilt) a := rfl
      rw [hrow, alg2ForwardSegAux, dHat_mulVec_inv]
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have h0l : (⟨0, ilt⟩ : Fin (part.segLen k)) < l :=
        Nat.pos_of_ne_zero fun h0 ↦ hl (Fin.ext h0)
      have hlt : (⟨⟨0, ilt⟩, a⟩ : SegIdx part k) < ⟨l, c⟩ :=
        segIdx_lt_of_fst_lt (u := ⟨⟨0, ilt⟩, a⟩) (v := ⟨l, c⟩) h0l
      rw [gammaHat_isLowerTriangular K hPsi k hlt, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  | succ iv' =>
    let i0 : Fin (part.segLen k) := ⟨iv', Nat.lt_of_succ_lt ilt⟩
    let i1 : Fin (part.segLen k) := ⟨iv' + 1, ilt⟩
    have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    have hsplit : ∀ l : Fin (part.segLen k),
        (∑ c : Fin (part.segDim k l),
          gammaHat K hPsi k ⟨i1, a⟩ ⟨l, c⟩ * alg2ForwardSeg K hPsi rVec k ⟨l, c⟩) =
          (if l = i0 then
            (eHat K hPsi k ⟨iv', Nat.lt_sub_of_add_lt ilt⟩ *ᵥ
              alg2ForwardSegAux K hPsi rVec k iv' (Nat.lt_of_succ_lt ilt)) a
          else 0) +
          (if l = i1 then
            (dHat K hPsi k i1 *ᵥ alg2ForwardSegAux K hPsi rVec k (iv' + 1) ilt) a
          else 0) := by
      intro l
      by_cases hl0 : l = i0
      · subst hl0
        simp only [hne, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [gammaHat_apply_eq]
        have hne10 : i1 ≠ i0 := hne.symm
        have he1 : i0.val + 1 = i1.val := rfl
        simp only [hne10, he1, ↓reduceDIte]
        rfl
      · by_cases hl1 : l = i1
        · subst hl1
          simp only [hl0, ↓reduceIte, zero_add]
          rfl
        · simp only [hl0, hl1, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rcases lt_or_gt_of_ne hl1 with hlt | hgt
          · have hsub : l.val + 1 < i1.val := by
              have hnel : l.val ≠ i0.val := fun hv ↦ hl0 (Fin.ext hv)
              have : l.val < i1.val := hlt
              simp [i0] at hnel; simp [i1] at this ⊢; omega
            rw [gammaHat_eq_zero_of_subdiag_gt K hPsi k l.val l.isLt i1 hsub a c, zero_mul]
          · have hlt' : (⟨i1, a⟩ : SegIdx part k) < ⟨l, c⟩ :=
              segIdx_lt_of_fst_lt (u := ⟨i1, a⟩) (v := ⟨l, c⟩) hgt
            rw [gammaHat_isLowerTriangular K hPsi k hlt', zero_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [alg2ForwardSegAux, dHat_mulVec_inv]
    simp

/-- Equivalence of `alg2ForwardSeg` with $\hat{\Gamma}_k^{-1} \hat{r}_{*,k}$ (Eq. `(9a)`). -/
theorem alg2ForwardSeg_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    alg2ForwardSeg K hPsi rVec k = (gammaHat K hPsi k)⁻¹ *ᵥ permSegVec rVec k := by
  rw [← gammaHat_mulVec_alg2ForwardSeg K hPsi rVec k, Matrix.mulVec_mulVec,
    gammaHat_inv_mul K hPsi k, Matrix.one_mulVec]

/-- Intermediate separator right-hand side $\Delta \tilde{y}_{s+2}$ combining Equations `(9b)` and
`(9d)` (Algorithm 2 lines 495, 499, and 508). -/
noncomputable def yTildeSep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (s : Fin (part.threads - 1)) :
    Fin (part.sepDim s) → ℝ :=
  (fun a : Fin (part.sepDim s) ↦ rVec ⟨.sep s, a⟩) -
    (∑ i : Fin (part.segLen ⟨s.val + 1, by omega⟩),
      bHatT K hPsi s i *ᵥ
        fun b ↦ alg2ForwardSeg K hPsi rVec ⟨s.val + 1, by omega⟩ ⟨i, b⟩) -
    fHat K hPsi s *ᵥ
      fun b ↦ alg2ForwardSeg K hPsi rVec ⟨s.val, by omega⟩
        ⟨⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩

/-- Per-thread global accumulation $\Delta \tilde{y}_{g,k} = -\sum_{i=1}^{N_k} \hat{G}_{ik}
\Delta \hat{y}_{ik}$ (Equation `(9c)`, Algorithm 2 line 500 corrected to accumulate across `i`). -/
noncomputable def yTildeGlobSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    Fin part.globalDim → ℝ :=
  -(∑ i : Fin (part.segLen k), gHat K hPsi k i *ᵥ fun b ↦ alg2ForwardSeg K hPsi rVec k ⟨i, b⟩)

/-- Intermediate global right-hand side $\Delta \tilde{y}_g = \hat{r}_g + \sum_{k=1}^p
\Delta \tilde{y}_{g,k}$ (Equation `(9e)`, Algorithm 2 line 513). -/
noncomputable def yTildeGlob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : Fin part.globalDim → ℝ :=
  (fun a : Fin part.globalDim ↦ rVec ⟨.glob, a⟩) +
    ∑ k : Fin part.threads, yTildeGlobSeg K hPsi rVec k

/-- Combined intermediate right-hand side $\Delta \tilde{y}$ on `TailIdx part`. -/
noncomputable def yTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : TailIdx part → ℝ
  | ⟨.sep s, a⟩ => yTildeSep K hPsi rVec s a
  | ⟨.glob, a⟩ => yTildeGlob K hPsi rVec a

private lemma yTilde_eq_sub_sum_piHat_glob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (a : Fin part.globalDim) :
    yTilde K hPsi rVec ⟨.glob, a⟩ =
      (permTailVec rVec -
        ∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k) ⟨.glob, a⟩ := by
  change yTildeGlob K hPsi rVec a =
    rVec ⟨.glob, a⟩ -
      (∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k) ⟨.glob, a⟩
  rw [yTildeGlob, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib (G := ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [yTildeGlobSeg, Pi.neg_apply]
  congr 1
  rw [Finset.sum_apply, Matrix.mulVec, dotProduct, sum_segIdx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, gHat_apply]

private lemma yTilde_eq_sub_sum_piHat_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (s : Fin (part.threads - 1))
    (a : Fin (part.sepDim s)) :
    yTilde K hPsi rVec ⟨.sep s, a⟩ =
      (permTailVec rVec -
        ∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k) ⟨.sep s, a⟩ := by
  let ks : Fin part.threads := ⟨s.val, by omega⟩
  let ksp1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  let last : Fin (part.segLen ks) :=
    ⟨part.segLen ks - 1, Nat.sub_lt (part.segLen_pos ks) Nat.one_pos⟩
  have hne : ks ≠ ksp1 := fun h ↦ by have := congrArg Fin.val h; simp [ks, ksp1] at this
  dsimp only [yTilde, yTildeSep]
  rw [Pi.sub_apply (permTailVec rVec), permTailVec_sep, Pi.sub_apply, Pi.sub_apply,
    Finset.sum_apply]
  change rVec ⟨.sep s, a⟩ -
      (∑ i, (bHatT K hPsi s i *ᵥ fun b ↦ alg2ForwardSeg K hPsi rVec ksp1 ⟨i, b⟩) a) -
      (fHat K hPsi s *ᵥ fun b ↦ alg2ForwardSeg K hPsi rVec ks ⟨last, b⟩) a =
    rVec ⟨.sep s, a⟩ -
      (∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k) ⟨.sep s, a⟩
  rw [Finset.sum_apply]
  have hsplit : ∀ k : Fin part.threads,
      (piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k) ⟨.sep s, a⟩ =
        (if k = ksp1 then
          ∑ i : Fin (part.segLen ksp1),
            (bHatT K hPsi s i *ᵥ fun b ↦ alg2ForwardSeg K hPsi rVec ksp1 ⟨i, b⟩) a
        else 0) +
        (if k = ks then
          (fHat K hPsi s *ᵥ fun b ↦ alg2ForwardSeg K hPsi rVec ks ⟨last, b⟩) a
        else 0) := by
    intro k
    by_cases h1 : k = ksp1
    · subst h1
      simp only [hne.symm, ↓reduceIte, add_zero, Matrix.mulVec, dotProduct, sum_segIdx]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rfl
    · by_cases h0 : k = ks
      · subst h0
        simp only [h1, ↓reduceIte, zero_add, Matrix.mulVec, dotProduct, sum_segIdx]
        rw [Finset.sum_eq_single last]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rfl
        · intro i _ hil
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hlt : i.val + 1 < part.segLen ks := by
            have := i.isLt
            have hneL : i.val ≠ part.segLen ks - 1 :=
              fun hv ↦ hil (Fin.ext (by dsimp [last]; exact hv))
            omega
          rw [piHat_sep_left_lt_last_eq_zero K hPsi s i.val hlt a c, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [h1, h0, ↓reduceIte, add_zero, Matrix.mulVec, dotProduct, sum_segIdx]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        have hk0 : k.val ≠ s.val := fun hv ↦ h0 (Fin.ext hv)
        have hk1 : k.val ≠ s.val + 1 := fun hv ↦ h1 (Fin.ext hv)
        rw [piHat_sep_eq_zero_of_ne K hPsi s k hk0 hk1 i.val i.isLt a c, zero_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- `yTilde` equals `permTailVec rVec - ∑ k, piHat k *ᵥ alg2ForwardSeg k`. -/
theorem yTilde_eq_sub_sum_piHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    yTilde K hPsi rVec = permTailVec rVec -
      ∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k := by
  ext ⟨tb, a⟩
  cases tb with
  | glob => exact yTilde_eq_sub_sum_piHat_glob K hPsi rVec a
  | sep s => exact yTilde_eq_sub_sum_piHat_sep K hPsi rVec s a

/-- Auxiliary recursion for sequential separator forward substitution (Algorithm 2 lines 509–510).
-/
noncomputable def alg2ForwardSepAux {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    (s : ℕ) → (hs : s < part.threads - 1) → Fin (part.sepDim ⟨s, hs⟩) → ℝ
  | 0, hs =>
    (aHat K hPsi ⟨0, hs⟩)⁻¹ *ᵥ yTildeSep K hPsi rVec ⟨0, hs⟩
  | s + 1, hs =>
    let yPrev := alg2ForwardSepAux K hPsi rVec s (Nat.lt_of_succ_lt hs)
    let rhs := yTildeSep K hPsi rVec ⟨s + 1, hs⟩ - hHat K hPsi ⟨s, by omega⟩ *ᵥ yPrev
    (aHat K hPsi ⟨s + 1, hs⟩)⁻¹ *ᵥ rhs

/-- Sequential-phase separator forward solution $\Delta \hat{y}_k$ ($k = s + 2$, Algorithm 2 lines
509–510). -/
noncomputable def alg2ForwardSep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (s : Fin (part.threads - 1)) :
    Fin (part.sepDim s) → ℝ :=
  alg2ForwardSepAux K hPsi rVec s.val s.isLt

/-- Sequential-phase global forward solution $\Delta \hat{y}_g$ (Algorithm 2 lines 511 & 514,
corrected so line 513 precedes line 511). -/
noncomputable def alg2ForwardGlob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : Fin part.globalDim → ℝ :=
  (rHat K hPsi)⁻¹ *ᵥ
    (yTildeGlob K hPsi rVec -
      ∑ s : Fin (part.threads - 1), qHat K hPsi s *ᵥ alg2ForwardSep K hPsi rVec s)

/-- Combined sequential-phase solution $\Delta \hat{y}_{\mathrm{tail}}$ on `TailIdx part`. -/
noncomputable def alg2ForwardTail {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : TailIdx part → ℝ
  | ⟨.sep s, a⟩ => alg2ForwardSep K hPsi rVec s a
  | ⟨.glob, a⟩ => alg2ForwardGlob K hPsi rVec a

private lemma aHat_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (v : Fin (part.sepDim s) → ℝ) :
    aHat K hPsi s *ᵥ ((aHat K hPsi s)⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (aHat K hPsi s).det :=
    isUnit_iff_ne_zero.2 (aHat_det_pos K hPsi s).ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma rHat_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (v : Fin part.globalDim → ℝ) :
    rHat K hPsi *ᵥ ((rHat K hPsi)⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (rHat K hPsi).det :=
    isUnit_iff_ne_zero.2 (rHat_det_pos K hPsi).ne'
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma omegaHat_mulVec_alg2ForwardTail_glob {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ)
    (a : Fin part.globalDim) :
    (omegaHat K hPsi *ᵥ alg2ForwardTail K hPsi rVec) ⟨.glob, a⟩ =
      yTilde K hPsi rVec ⟨.glob, a⟩ := by
  rw [Matrix.mulVec, dotProduct, sum_tailIdx]
  change (∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, c⟩ *
        alg2ForwardTail K hPsi rVec ⟨.sep s, c⟩) +
    ∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * alg2ForwardTail K hPsi rVec ⟨.glob, c⟩ =
    yTildeGlob K hPsi rVec a
  have hq : (∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, c⟩ *
        alg2ForwardTail K hPsi rVec ⟨.sep s, c⟩) =
      (∑ s : Fin (part.threads - 1),
        (qHat K hPsi s *ᵥ alg2ForwardSep K hPsi rVec s) a) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rfl
  have hr : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * alg2ForwardTail K hPsi rVec ⟨.glob, c⟩) =
      (rHat K hPsi *ᵥ alg2ForwardGlob K hPsi rVec) a := rfl
  rw [hq, hr, alg2ForwardGlob, rHat_mulVec_inv, Pi.sub_apply, Finset.sum_apply]
  ring

private lemma omegaHat_mulVec_alg2ForwardTail_sep {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ)
    (s : Fin (part.threads - 1)) (a : Fin (part.sepDim s)) :
    (omegaHat K hPsi *ᵥ alg2ForwardTail K hPsi rVec) ⟨.sep s, a⟩ =
      yTilde K hPsi rVec ⟨.sep s, a⟩ := by
  rw [Matrix.mulVec, dotProduct, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.sep s, a⟩ ⟨.glob, c⟩ * alg2ForwardTail K hPsi rVec ⟨.glob, c⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep s, a⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (t₁ := ⟨.sep s, a⟩) (t₂ := ⟨.glob, c⟩) (TailBlock.lt_sep_glob s)
      rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
  rw [hglob0, add_zero]
  rcases s with ⟨sv, slt⟩
  cases sv with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, slt⟩]
    · have hrow : (∑ c : Fin (part.sepDim ⟨0, slt⟩),
          omegaHat K hPsi ⟨.sep ⟨0, slt⟩, a⟩ ⟨.sep ⟨0, slt⟩, c⟩ *
            alg2ForwardTail K hPsi rVec ⟨.sep ⟨0, slt⟩, c⟩) =
          (aHat K hPsi ⟨0, slt⟩ *ᵥ alg2ForwardSepAux K hPsi rVec 0 slt) a := rfl
      rw [hrow, alg2ForwardSepAux, aHat_mulVec_inv]
      rfl
    · intro l _ hl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hlt0 : (⟨0, slt⟩ : Fin (part.threads - 1)) < l :=
        Nat.pos_of_ne_zero fun h0 ↦ hl (Fin.ext h0)
      have hlt : (⟨.sep ⟨0, slt⟩, a⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
        tailIdx_lt_of_fst_lt (t₁ := ⟨.sep ⟨0, slt⟩, a⟩) (t₂ := ⟨.sep l, c⟩)
          ((TailBlock.lt_sep_sep_iff ⟨0, slt⟩ l).mpr hlt0)
      rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  | succ sv' =>
    let s0 : Fin (part.threads - 1) := ⟨sv', Nat.lt_of_succ_lt slt⟩
    let s1 : Fin (part.threads - 1) := ⟨sv' + 1, slt⟩
    have hne : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; simp [s0, s1] at this
    have hsplit : ∀ l : Fin (part.threads - 1),
        (∑ c : Fin (part.sepDim l),
          omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.sep l, c⟩ *
            alg2ForwardTail K hPsi rVec ⟨.sep l, c⟩) =
          (if l = s0 then
            (hHat K hPsi ⟨sv', by omega⟩ *ᵥ
              alg2ForwardSepAux K hPsi rVec sv' (Nat.lt_of_succ_lt slt)) a
          else 0) +
          (if l = s1 then
            (aHat K hPsi s1 *ᵥ alg2ForwardSepAux K hPsi rVec (sv' + 1) slt) a
          else 0) := by
      intro l
      by_cases hl0 : l = s0
      · subst hl0
        simp only [hne, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [omegaHat_apply_eq]
        have hne10 : s1 ≠ s0 := hne.symm
        have he1 : s0.val + 1 = s1.val := rfl
        simp only [hne10, he1, ↓reduceDIte]
        rfl
      · by_cases hl1 : l = s1
        · subst hl1
          simp only [hl0, ↓reduceIte, zero_add]
          rfl
        · simp only [hl0, hl1, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rcases lt_or_gt_of_ne hl1 with hlt | hgt
          · have hsub : l.val + 1 < s1.val := by
              have hnel : l.val ≠ s0.val := fun hv ↦ hl0 (Fin.ext hv)
              have : l.val < s1.val := hlt
              simp [s0] at hnel; simp [s1] at this ⊢; omega
            rw [omegaHat_sep_eq_zero_of_subdiag_gt K hPsi l.val l.isLt s1 hsub a c, zero_mul]
          · have hlt' : (⟨.sep s1, a⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
              tailIdx_lt_of_fst_lt (t₁ := ⟨.sep s1, a⟩) (t₂ := ⟨.sep l, c⟩)
                ((TailBlock.lt_sep_sep_iff s1 l).mpr hgt)
            rw [omegaHat_isLowerTriangular K hPsi hlt', zero_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [alg2ForwardSepAux, aHat_mulVec_inv]
    change _ = yTildeSep K hPsi rVec s1 a
    rw [Pi.sub_apply]
    ring

/-- Exact sequential forward identity $\hat{\Omega} \Delta \hat{y}_{\mathrm{tail}} =
\Delta \tilde{y}$ (Equation `(10)`). -/
theorem omegaHat_mulVec_alg2ForwardTail {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    omegaHat K hPsi *ᵥ alg2ForwardTail K hPsi rVec = yTilde K hPsi rVec := by
  ext ⟨tb, a⟩
  cases tb with
  | glob => exact omegaHat_mulVec_alg2ForwardTail_glob K hPsi rVec a
  | sep s => exact omegaHat_mulVec_alg2ForwardTail_sep K hPsi rVec s a

/-- Equivalence of `alg2ForwardTail` with $\hat{\Omega}^{-1} \Delta \tilde{y}$ (Eq. `(10)`). -/
theorem alg2ForwardTail_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    alg2ForwardTail K hPsi rVec = (omegaHat K hPsi)⁻¹ *ᵥ yTilde K hPsi rVec := by
  rw [← omegaHat_mulVec_alg2ForwardTail K hPsi rVec, Matrix.mulVec_mulVec,
    omegaHat_inv_mul K hPsi, Matrix.one_mulVec]

/-- Full forward substitution output $\Delta \hat{y} : \mathrm{PermIdx} \to \mathbb{R}$ produced by
(corrected) Algorithm 2 (`alg:parallel_forward_substitution`). -/
noncomputable def alg2Forward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : part.PermIdx → ℝ
  | ⟨.seg k i, a⟩ => alg2ForwardSeg K hPsi rVec k ⟨i, a⟩
  | ⟨.sep s, a⟩ => alg2ForwardTail K hPsi rVec ⟨.sep s, a⟩
  | ⟨.glob, a⟩ => alg2ForwardTail K hPsi rVec ⟨.glob, a⟩

/-- End-to-end forward substitution correctness: $\hat{L} \Delta \hat{y} = \hat{r}$. -/
theorem lHat_mulVec_alg2Forward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    lHat K hPsi *ᵥ alg2Forward K hPsi rVec = rVec := by
  let e := permSplitEquiv part
  have hsub : (lHat K hPsi).submatrix e e *ᵥ (alg2Forward K hPsi rVec ∘ e) = rVec ∘ e := by
    rw [lHat_submatrix_permSplitEquiv]
    have hsplit : (alg2Forward K hPsi rVec ∘ e) =
        Sum.elim (fun x : AllSegIdx part ↦ alg2ForwardSeg K hPsi rVec x.1 x.2)
          (alg2ForwardTail K hPsi rVec) := by
      ext (⟨k, u⟩ | ⟨tb, a⟩)
      · rfl
      · cases tb <;> rfl
    have hrhs : (rVec ∘ e) =
        Sum.elim (fun x : AllSegIdx part ↦ permSegVec rVec x.1 x.2) (permTailVec rVec) := by
      ext (⟨k, u⟩ | ⟨tb, a⟩)
      · rfl
      · cases tb <;> rfl
    rw [hsplit, hrhs, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
    have hinl : ((Sum.elim (fun x : AllSegIdx part ↦ alg2ForwardSeg K hPsi rVec x.1 x.2)
        (alg2ForwardTail K hPsi rVec)) ∘ Sum.inl) =
        fun x : AllSegIdx part ↦ alg2ForwardSeg K hPsi rVec x.1 x.2 := rfl
    have hinr : ((Sum.elim (fun x : AllSegIdx part ↦ alg2ForwardSeg K hPsi rVec x.1 x.2)
        (alg2ForwardTail K hPsi rVec)) ∘ Sum.inr) =
        alg2ForwardTail K hPsi rVec := rfl
    rw [hinl, hinr]
    congr 1
    · ext ⟨k, u⟩
      have hg := congrFun (gammaHat_mulVec_alg2ForwardSeg K hPsi rVec k) u
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single k]
      · simpa [Matrix.mulVec, dotProduct] using hg
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [allGammaHat_apply_ne K hPsi (Ne.symm hk'), zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · have hPi : (Matrix.of (fun (t : TailIdx part) (ku : AllSegIdx part) ↦
            piHat K hPsi ku.1 t ku.2) *ᵥ
          fun x : AllSegIdx part ↦ alg2ForwardSeg K hPsi rVec x.1 x.2) =
          ∑ k : Fin part.threads, piHat K hPsi k *ᵥ alg2ForwardSeg K hPsi rVec k := by
        ext t
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rfl
      rw [hPi, omegaHat_mulVec_alg2ForwardTail K hPsi rVec, yTilde_eq_sub_sum_piHat]
      abel
  ext p
  have hp := congrFun hsub (e.symm p)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hp
  rw [← hp, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine (Equiv.sum_comp e fun q ↦ lHat K hPsi p q * alg2Forward K hPsi rVec q).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.submatrix_apply]

/-- Equivalence of `alg2Forward` with $\hat{L}^{-1} \hat{r}$. -/
theorem alg2Forward_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    alg2Forward K hPsi rVec = (lHat K hPsi)⁻¹ *ᵥ rVec := by
  conv_rhs => rw [← lHat_mulVec_alg2Forward K hPsi rVec]
  rw [Matrix.mulVec_mulVec, lHat_inv_mul K hPsi, Matrix.one_mulVec]

end ForwardSubstitution

/-!
### 3. Parallel Backward Substitution
(`alg:parallel_backward_substitution`, Eqs. `(11)`–`(12c)`)
-/

section BackwardSubstitution

private lemma aHat_transpose_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (v : Fin (part.sepDim s) → ℝ) :
    (aHat K hPsi s)ᵀ *ᵥ ((aHat K hPsi s)ᵀ⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (aHat K hPsi s)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_aHat_transpose K hPsi s)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma rHat_transpose_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (v : Fin part.globalDim → ℝ) :
    (rHat K hPsi)ᵀ *ᵥ ((rHat K hPsi)ᵀ⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (rHat K hPsi)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rHat_transpose K hPsi)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma dHat_transpose_mulVec_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (v : Fin (part.segDim k i) → ℝ) :
    (dHat K hPsi k i)ᵀ *ᵥ ((dHat K hPsi k i)ᵀ⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit (dHat K hPsi k i)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k i)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Sequential-phase global backward solution $\Delta \hat{x}_g = \hat{R}^{-\top} \Delta \hat{y}_g$
(Algorithm 3 line 525). -/
noncomputable def alg3BackwardGlob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) : Fin part.globalDim → ℝ :=
  (rHat K hPsi)ᵀ⁻¹ *ᵥ fun a : Fin part.globalDim ↦ yHat ⟨.glob, a⟩

/-- Downward recursion for sequential separator backward substitution (`for k = p, ..., 2`,
Algorithm 3 lines 528–532). `d = 0` corresponds to the last separator `s = part.threads - 2`. -/
noncomputable def alg3BackwardSepRev {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) :
    (d : ℕ) → (hd : d < part.threads - 1) →
      Fin (part.sepDim ⟨part.threads - 2 - d, by omega⟩) → ℝ
  | 0, hd =>
    let s : Fin (part.threads - 1) := ⟨part.threads - 2 - 0, by omega⟩
    let rhs : Fin (part.sepDim s) → ℝ :=
      (fun a : Fin (part.sepDim s) ↦ yHat ⟨.sep s, a⟩) -
        (qHat K hPsi s)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat
    (aHat K hPsi s)ᵀ⁻¹ *ᵥ rhs
  | d + 1, hd =>
    let s : Fin (part.threads - 1) := ⟨part.threads - 2 - (d + 1), by omega⟩
    let hs : Fin (part.threads - 2) := ⟨s.val, by dsimp [s]; omega⟩
    let xNext : Fin (part.sepDim ⟨hs.val + 1, by omega⟩) → ℝ := fun a ↦
      alg3BackwardSepRev K hPsi yHat d (Nat.lt_of_succ_lt hd)
        (a.cast (congrArg part.sepDim (Fin.ext (by dsimp [hs, s]; omega))))
    let hTerm : Fin (part.sepDim s) → ℝ := fun a ↦ ((hHat K hPsi hs)ᵀ *ᵥ xNext) a
    let rhs : Fin (part.sepDim s) → ℝ :=
      (fun a : Fin (part.sepDim s) ↦ yHat ⟨.sep s, a⟩) -
        (qHat K hPsi s)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat - hTerm
    (aHat K hPsi s)ᵀ⁻¹ *ᵥ rhs

/-- Sequential-phase separator backward solution $\Delta \hat{x}_k$ ($k = s + 2$, Algorithm 3 lines
528–532). -/
noncomputable def alg3BackwardSep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (s : Fin (part.threads - 1)) :
    Fin (part.sepDim s) → ℝ :=
  fun a ↦
    have hs : s.val < part.threads - 1 := s.isLt
    have hd : part.threads - 2 - s.val < part.threads - 1 := by omega
    have hsi : (⟨part.threads - 2 - (part.threads - 2 - s.val), by omega⟩ :
        Fin (part.threads - 1)) = s := Fin.ext (by dsimp; omega)
    alg3BackwardSepRev K hPsi yHat (part.threads - 2 - s.val) hd
      (a.cast (congrArg part.sepDim hsi.symm))

/-- Combined sequential-phase backward solution $\Delta \hat{x}_{\mathrm{tail}}$ on `TailIdx part`.
-/
noncomputable def alg3BackwardTail {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) : TailIdx part → ℝ
  | ⟨.sep s, a⟩ => alg3BackwardSep K hPsi yHat s a
  | ⟨.glob, a⟩ => alg3BackwardGlob K hPsi yHat a

private lemma alg3BackwardSepRev_congr {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ)
    {d₁ d₂ : ℕ} (hd₁ : d₁ < part.threads - 1) (hd₂ : d₂ < part.threads - 1) (hd : d₁ = d₂)
    (b : Fin (part.sepDim ⟨part.threads - 2 - d₂, by omega⟩)) :
    alg3BackwardSepRev K hPsi yHat d₁ hd₁
        (b.cast (congrArg part.sepDim (Fin.ext (by subst hd; rfl)))) =
      alg3BackwardSepRev K hPsi yHat d₂ hd₂ b := by
  subst hd; rfl

private lemma alg3BackwardSep_rev_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ)
    (d : ℕ) (hd : d < part.threads - 1) :
    (fun b ↦ alg3BackwardSep K hPsi yHat ⟨part.threads - 2 - d, by omega⟩ b) =
      alg3BackwardSepRev K hPsi yHat d hd := by
  ext b
  rw [alg3BackwardSep]
  have hd₁ : part.threads - 2 - (part.threads - 2 - d) < part.threads - 1 := by omega
  exact alg3BackwardSepRev_congr K hPsi yHat hd₁ hd (by omega) b

/-- Exact sequential backward identity
$\hat{\Omega}^\top \Delta \hat{x}_{\mathrm{tail}} = \Delta \hat{y}_{\mathrm{tail}}$ (Eq. `(11)`).
-/
theorem omegaHat_transpose_mulVec_alg3BackwardTail {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) :
    (omegaHat K hPsi)ᵀ *ᵥ alg3BackwardTail K hPsi yHat = permTailVec yHat := by
  ext ⟨tb, a⟩
  rw [Matrix.mulVec, dotProduct, sum_tailIdx]
  cases tb with
  | glob =>
    have hsep0 : (∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
        (omegaHat K hPsi)ᵀ ⟨.glob, a⟩ ⟨.sep s, c⟩ *
          alg3BackwardTail K hPsi yHat ⟨.sep s, c⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        have hlt : (⟨.sep s, c⟩ : TailIdx part) < ⟨.glob, a⟩ :=
          tailIdx_lt_of_fst_lt (t₁ := ⟨.sep s, c⟩) (t₂ := ⟨.glob, a⟩) (TailBlock.lt_sep_glob s)
        rw [Matrix.transpose_apply, omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
    rw [hsep0, zero_add]
    have hr : (∑ c : Fin part.globalDim,
        (omegaHat K hPsi)ᵀ ⟨.glob, a⟩ ⟨.glob, c⟩ * alg3BackwardTail K hPsi yHat ⟨.glob, c⟩) =
        ((rHat K hPsi)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat) a := rfl
    rw [hr, alg3BackwardGlob, rHat_transpose_mulVec_inv]
    rfl
  | sep s =>
    have hglob : (∑ c : Fin part.globalDim,
        (omegaHat K hPsi)ᵀ ⟨.sep s, a⟩ ⟨.glob, c⟩ *
          alg3BackwardTail K hPsi yHat ⟨.glob, c⟩) =
        ((qHat K hPsi s)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat) a := rfl
    rw [hglob]
    by_cases htop : s.val + 1 = part.threads - 1
    · have hsep : (∑ l : Fin (part.threads - 1), ∑ c : Fin (part.sepDim l),
          (omegaHat K hPsi)ᵀ ⟨.sep s, a⟩ ⟨.sep l, c⟩ *
            alg3BackwardTail K hPsi yHat ⟨.sep l, c⟩) =
          ((aHat K hPsi s)ᵀ *ᵥ alg3BackwardSep K hPsi yHat s) a := by
        rw [Finset.sum_eq_single s]
        · rfl
        · intro l _ hls
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hlt0 : l < s := lt_of_le_of_ne (by change l.val ≤ s.val; omega) hls
          have hlt : (⟨.sep l, c⟩ : TailIdx part) < ⟨.sep s, a⟩ :=
            tailIdx_lt_of_fst_lt (t₁ := ⟨.sep l, c⟩) (t₂ := ⟨.sep s, a⟩)
              ((TailBlock.lt_sep_sep_iff l s).mpr hlt0)
          rw [Matrix.transpose_apply, omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hsep]
      have hs := s.isLt
      have hseq : s = ⟨part.threads - 2 - 0, by omega⟩ := Fin.ext (by dsimp; omega)
      have haux : ∀ (j : Fin (part.threads - 1)) (hj : j = ⟨part.threads - 2 - 0, by omega⟩)
          (b : Fin (part.sepDim j)),
          ((aHat K hPsi j)ᵀ *ᵥ alg3BackwardSep K hPsi yHat j) b +
            ((qHat K hPsi j)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat) b =
            permTailVec yHat ⟨.sep j, b⟩ := by
        rintro j rfl b
        have h0eq : (fun c ↦ alg3BackwardSep K hPsi yHat ⟨part.threads - 2 - 0, by omega⟩ c) =
            alg3BackwardSepRev K hPsi yHat 0 (by omega) :=
          alg3BackwardSep_rev_eq K hPsi yHat 0 (by omega)
        change ((aHat K hPsi ⟨part.threads - 2 - 0, by omega⟩)ᵀ *ᵥ
            (fun c ↦ alg3BackwardSep K hPsi yHat ⟨part.threads - 2 - 0, by omega⟩ c)) b + _ = _
        rw [h0eq, alg3BackwardSepRev, aHat_transpose_mulVec_inv]
        simp [permTailVec_sep]
      exact haux s hseq a
    · have hs := s.isLt
      let s1 : Fin (part.threads - 1) := ⟨s.val + 1, by omega⟩
      have hne : s ≠ s1 := fun h ↦ by have := congrArg Fin.val h; simp [s1] at this
      have hsplit : ∀ l : Fin (part.threads - 1),
          (∑ c : Fin (part.sepDim l),
            (omegaHat K hPsi)ᵀ ⟨.sep s, a⟩ ⟨.sep l, c⟩ *
              alg3BackwardTail K hPsi yHat ⟨.sep l, c⟩) =
            (if l = s then ((aHat K hPsi s)ᵀ *ᵥ alg3BackwardSep K hPsi yHat s) a else 0) +
            (if l = s1 then
              ((hHat K hPsi ⟨s.val, by omega⟩)ᵀ *ᵥ alg3BackwardSep K hPsi yHat s1) a
            else 0) := by
        intro l
        by_cases hls : l = s
        · subst hls; simp only [hne, ↓reduceIte, add_zero]; rfl
        · by_cases hls1 : l = s1
          · subst hls1
            simp only [hls, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Matrix.transpose_apply, omegaHat_apply_eq]
            have hne1 : s1 ≠ s := hne.symm
            have he1 : s.val + 1 = s1.val := rfl
            simp only [hne1, he1, ↓reduceDIte]
            rfl
          · simp only [hls, hls1, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            rcases lt_or_gt_of_ne hls with hlt | hgt
            · have hlt' : (⟨.sep l, c⟩ : TailIdx part) < ⟨.sep s, a⟩ :=
                tailIdx_lt_of_fst_lt (t₁ := ⟨.sep l, c⟩) (t₂ := ⟨.sep s, a⟩)
                  ((TailBlock.lt_sep_sep_iff l s).mpr hlt)
              rw [Matrix.transpose_apply, omegaHat_isLowerTriangular K hPsi hlt', zero_mul]
            · have hsub : s.val + 1 < l.val := by
                have hne1 : l.val ≠ s.val + 1 := fun hv ↦ hls1 (Fin.ext hv)
                have : s.val < l.val := hgt
                omega
              rw [Matrix.transpose_apply,
                omegaHat_sep_eq_zero_of_subdiag_gt K hPsi s.val s.isLt l hsub c a, zero_mul]
      rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      let dp : ℕ := part.threads - 2 - (s.val + 1)
      have hdp : dp + 1 < part.threads - 1 := by dsimp [dp]; omega
      let j : Fin (part.threads - 1) := ⟨part.threads - 2 - (dp + 1), by omega⟩
      have hjlt : j.val + 1 < part.threads - 1 := by dsimp [j]; omega
      have hseq : s = j := Fin.ext (by dsimp [j, dp]; omega)
      have hs1eq : s1 = ⟨j.val + 1, hjlt⟩ := Fin.ext (by dsimp [s1, j, dp]; omega)
      have haux : ∀ (m : Fin (part.threads - 1)) (hm : m = j) (b : Fin (part.sepDim m))
          (m1 : Fin (part.threads - 1)) (hm1 : m1 = ⟨j.val + 1, hjlt⟩)
          (hmlt : m.val < part.threads - 2) (h1eq : ⟨m.val + 1, by omega⟩ = m1),
          ((aHat K hPsi m)ᵀ *ᵥ alg3BackwardSep K hPsi yHat m) b +
            ((hHat K hPsi ⟨m.val, hmlt⟩)ᵀ *ᵥ
              fun c ↦ alg3BackwardSep K hPsi yHat m1 (c.cast (congrArg part.sepDim h1eq))) b +
            ((qHat K hPsi m)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat) b =
            permTailVec yHat ⟨.sep m, b⟩ := by
        rintro m rfl b m1 rfl hmlt h1eq
        have hj1eq : (⟨j.val + 1, hjlt⟩ : Fin (part.threads - 1)) =
            ⟨part.threads - 2 - dp, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hsub : ∀ (u₁ u₂ : Fin (part.threads - 1)) (hu : u₁ = u₂) (c : Fin (part.sepDim u₁)),
            alg3BackwardSep K hPsi yHat u₁ c =
              alg3BackwardSep K hPsi yHat u₂ (c.cast (congrArg part.sepDim hu)) := by
          rintro u₁ u₂ rfl c; rfl
        have hfun1 : (fun c : Fin (part.sepDim ⟨j.val + 1, by omega⟩) ↦
            alg3BackwardSep K hPsi yHat ⟨j.val + 1, hjlt⟩
              (c.cast (congrArg part.sepDim h1eq))) =
            fun c ↦ alg3BackwardSepRev K hPsi yHat dp (Nat.lt_of_succ_lt hdp)
              (c.cast (congrArg part.sepDim hj1eq)) := by
          ext c
          rw [hsub _ _ hj1eq (c.cast (congrArg part.sepDim h1eq)), Fin.cast_cast]
          exact congrFun (alg3BackwardSep_rev_eq K hPsi yHat dp (Nat.lt_of_succ_lt hdp))
            (c.cast (congrArg part.sepDim hj1eq))
        have hfun0 : (fun c ↦ alg3BackwardSep K hPsi yHat j c) =
            alg3BackwardSepRev K hPsi yHat (dp + 1) hdp :=
          alg3BackwardSep_rev_eq K hPsi yHat (dp + 1) hdp
        rw [hfun1, show alg3BackwardSep K hPsi yHat j =
            fun c ↦ alg3BackwardSep K hPsi yHat j c from rfl, hfun0, alg3BackwardSepRev,
          aHat_transpose_mulVec_inv]
        simp only [permTailVec_sep, Pi.sub_apply]
        ring
      exact haux s hseq a s1 hs1eq (by omega) rfl

/-- Equivalence of `alg3BackwardTail` with $\hat{\Omega}^{-\top} \Delta \hat{y}_{\mathrm{tail}}$
(Eq. `(11)`). -/
theorem alg3BackwardTail_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) :
    alg3BackwardTail K hPsi yHat = (omegaHat K hPsi)ᵀ⁻¹ *ᵥ permTailVec yHat := by
  rw [← omegaHat_transpose_mulVec_alg3BackwardTail K hPsi yHat, Matrix.mulVec_mulVec]
  have hdet : IsUnit (omegaHat K hPsi)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_omegaHat_transpose K hPsi)
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Parallel-phase adjusted segment right-hand side $\Delta \tilde{x}_{i,k}$
(Algorithm 3 lines 535, 537–538 and Equations `(12a)`–`(12b)` corrected). -/
noncomputable def xTildeSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    (i : Fin (part.segLen k)) : Fin (part.segDim k i) → ℝ :=
  let yVec : Fin (part.segDim k i) → ℝ := fun a ↦ yHat ⟨.seg k i, a⟩
  let gTerm : Fin (part.segDim k i) → ℝ :=
    (gHat K hPsi k i)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat
  let bTerm : Fin (part.segDim k i) → ℝ :=
    if hk : 0 < k.val then
      let s : Fin (part.threads - 1) := ⟨k.val - 1, by omega⟩
      let heq : k = ⟨s.val + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
      let i' : Fin (part.segLen ⟨s.val + 1, by omega⟩) := i.cast (congrArg part.segLen heq)
      let B' : Matrix (Fin (part.sepDim s)) (Fin (part.segDim k i)) ℝ :=
        (bHatT K hPsi s i').submatrix id
          (fun b : Fin (part.segDim k i) ↦ b.cast (segDim_eq_of_eq (i₁ := i) (i₂ := i') heq rfl))
      B'ᵀ *ᵥ alg3BackwardSep K hPsi yHat s
    else 0
  let fTerm : Fin (part.segDim k i) → ℝ :=
    if hfk : k.val + 1 < part.threads ∧ i.val + 1 = part.segLen k then
      let s : Fin (part.threads - 1) := ⟨k.val, by omega⟩
      let F' : Matrix (Fin (part.sepDim s)) (Fin (part.segDim k i)) ℝ :=
        (fHat K hPsi s).submatrix id
          (fun b : Fin (part.segDim k i) ↦
            b.cast (segDim_eq_of_eq (i₁ := i) (Fin.ext rfl)
              (by dsimp [s]; have := part.segLen_pos k; omega)))
      F'ᵀ *ᵥ alg3BackwardSep K hPsi yHat s
    else 0
  yVec - gTerm - bTerm - fTerm

/-- Exact coupling identity `xTildeSeg k i = ySeg k i - ((piHat k)ᵀ *ᵥ alg3BackwardTail)`
(Equations `(12a)`–`(12b)`). -/
theorem xTildeSeg_eq_sub_piHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    (i : Fin (part.segLen k)) :
    xTildeSeg K hPsi yHat k i =
      (fun a : Fin (part.segDim k i) ↦ yHat ⟨.seg k i, a⟩) -
        fun a ↦ ((piHat K hPsi k)ᵀ *ᵥ alg3BackwardTail K hPsi yHat) ⟨i, a⟩ := by
  ext a
  have hpi : ((piHat K hPsi k)ᵀ *ᵥ alg3BackwardTail K hPsi yHat) ⟨i, a⟩ =
      (∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
        (piHat K hPsi k)ᵀ ⟨i, a⟩ ⟨.sep s, c⟩ * alg3BackwardTail K hPsi yHat ⟨.sep s, c⟩) +
      ∑ c : Fin part.globalDim,
        (piHat K hPsi k)ᵀ ⟨i, a⟩ ⟨.glob, c⟩ * alg3BackwardTail K hPsi yHat ⟨.glob, c⟩ := by
    rw [Matrix.mulVec, dotProduct, sum_tailIdx]
  have hglob : ((gHat K hPsi k i)ᵀ *ᵥ alg3BackwardGlob K hPsi yHat) a =
      ∑ c : Fin part.globalDim,
        (piHat K hPsi k)ᵀ ⟨i, a⟩ ⟨.glob, c⟩ * alg3BackwardTail K hPsi yHat ⟨.glob, c⟩ := rfl
  have hsep : (if hk : 0 < k.val then
      ((let s : Fin (part.threads - 1) := ⟨k.val - 1, by omega⟩
        let heq : k = ⟨s.val + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        let i' : Fin (part.segLen ⟨s.val + 1, by omega⟩) := i.cast (congrArg part.segLen heq)
        ((bHatT K hPsi s i').submatrix id
          (fun b : Fin (part.segDim k i) ↦
            b.cast (segDim_eq_of_eq (i₁ := i) (i₂ := i') heq rfl)))ᵀ) *ᵥ
        alg3BackwardSep K hPsi yHat ⟨k.val - 1, by omega⟩) a
      else 0) +
      (if hfk : k.val + 1 < part.threads ∧ i.val + 1 = part.segLen k then
        ((let s : Fin (part.threads - 1) := ⟨k.val, by omega⟩
          ((fHat K hPsi s).submatrix id
            (fun b : Fin (part.segDim k i) ↦
              b.cast (segDim_eq_of_eq (i₁ := i) (Fin.ext rfl)
                (by dsimp [s]; have := part.segLen_pos k; omega))))ᵀ) *ᵥ
          alg3BackwardSep K hPsi yHat ⟨k.val, by omega⟩) a
      else 0) =
      ∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
        (piHat K hPsi k)ᵀ ⟨i, a⟩ ⟨.sep s, c⟩ * alg3BackwardTail K hPsi yHat ⟨.sep s, c⟩ := by
    have hklt := k.isLt
    have hilt := i.isLt
    have hlen := part.segLen_pos k
    have hsplit : ∀ s : Fin (part.threads - 1),
        (∑ c : Fin (part.sepDim s),
          (piHat K hPsi k)ᵀ ⟨i, a⟩ ⟨.sep s, c⟩ * alg3BackwardTail K hPsi yHat ⟨.sep s, c⟩) =
          (if h1 : s.val + 1 = k.val then
            ∑ c : Fin (part.sepDim s),
              bHatT K hPsi s (i.cast (congrArg part.segLen (Fin.ext h1.symm))) c
                (a.cast (segDim_eq_of_eq (k₁ := k) (k₂ := ⟨s.val + 1, by omega⟩)
                  (Fin.ext h1.symm) rfl)) *
                alg3BackwardSep K hPsi yHat s c
          else 0) +
          (if h0 : s.val = k.val ∧ i.val + 1 = part.segLen k then
            ∑ c : Fin (part.sepDim s),
              fHat K hPsi s c (a.cast (segDim_eq_of_eq (k₁ := k) (k₂ := ⟨s.val, by omega⟩)
                (Fin.ext h0.1.symm) (by
                  dsimp
                  rw [show part.segLen ⟨s.val, by omega⟩ = part.segLen k from
                    congrArg part.segLen (Fin.ext h0.1)]
                  omega))) *
                alg3BackwardSep K hPsi yHat s c
          else 0) := by
      intro s
      have hslt := s.isLt
      by_cases h1 : s.val + 1 = k.val
      · have hne : ¬ (s.val = k.val ∧ i.val + 1 = part.segLen k) := by omega
        simp only [h1, hne, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.transpose_apply, piHat_apply_eq]
        have hk1 : k.val = s.val + 1 := h1.symm
        simp only [hk1, ↓reduceDIte]
        have hsub : ∀ (m : Fin part.threads) (hm : m = ⟨s.val + 1, by omega⟩)
            (j : Fin (part.segLen m)) (b : Fin (part.segDim m j)),
            bHatT K hPsi s (j.cast (congrArg part.segLen hm)) c
                (b.cast (segDim_eq_of_eq hm rfl)) =
              bHatT K hPsi s ⟨j.val, by rw [← hm]; exact j.isLt⟩ c
                (b.cast (segDim_eq_of_eq hm rfl)) := by
          rintro m rfl j b; rfl
        rw [hsub k (Fin.ext hk1) i a]
        rfl
      · by_cases h0 : s.val = k.val ∧ i.val + 1 = part.segLen k
        · have hne1' : ¬ s.val + 1 = k.val := h1
          rw [dite_eq_right_of_eq_false (eq_false hne1'),
            dite_eq_left_of_eq_true (eq_true h0), zero_add]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hsub0 : ∀ (m : Fin part.threads) (hm : m = ⟨s.val, by omega⟩)
              (j : Fin (part.segLen m)) (hj : j.val + 1 = part.segLen m)
              (b : Fin (part.segDim m j)),
              piHat K hPsi m ⟨.sep s, c⟩ ⟨j, b⟩ =
                fHat K hPsi s c (b.cast (segDim_eq_of_eq hm (by
                  dsimp
                  rw [show part.segLen ⟨s.val, by omega⟩ = part.segLen m from
                    congrArg part.segLen hm.symm]
                  omega))) := by
            rintro m rfl j hj b
            rw [piHat_apply_eq]
            dsimp only
            have hne1 : s.val ≠ s.val + 1 := by omega
            rw [dite_eq_right_of_eq_false (eq_false hne1),
              dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_left_of_eq_true (eq_true hj)]
          rw [Matrix.transpose_apply, hsub0 k (Fin.ext h0.1.symm) i h0.2 a]
          rfl
        · simp only [h1, h0, ↓reduceDIte, add_zero]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rw [Matrix.transpose_apply]
          by_cases hk0 : k.val = s.val
          · have hnl : i.val + 1 < part.segLen k := by omega
            have hkp : k = ⟨s.val, by omega⟩ := Fin.ext hk0
            have hsub0 : ∀ (m : Fin part.threads) (hm : m = ⟨s.val, by omega⟩)
                (j : Fin (part.segLen m)) (hj : j.val + 1 < part.segLen m)
                (b : Fin (part.segDim m j)),
                piHat K hPsi m ⟨.sep s, c⟩ ⟨j, b⟩ = 0 := by
              rintro m rfl j hj b
              exact piHat_sep_left_lt_last_eq_zero K hPsi s j.val hj c b
            rw [hsub0 k hkp i hnl a, zero_mul]
          · have hne1 : k.val ≠ s.val + 1 := fun hv ↦ h1 hv.symm
            rw [piHat_sep_eq_zero_of_ne K hPsi s k hk0 hne1 i.val i.isLt c a, zero_mul]
    rw [Finset.sum_congr rfl fun s _ ↦ hsplit s, Finset.sum_add_distrib]
    congr 1
    · by_cases hk : 0 < k.val
      · let sk : Fin (part.threads - 1) := ⟨k.val - 1, by omega⟩
        simp only [hk, ↓reduceDIte]
        rw [Finset.sum_eq_single sk]
        · have hsk : sk.val + 1 = k.val := by dsimp [sk]; omega
          simp only [hsk, ↓reduceDIte]
          rfl
        · intro s _ hss
          have hne : s.val + 1 ≠ k.val := fun hv ↦ hss (Fin.ext (by dsimp [sk]; omega))
          simp only [hne, ↓reduceDIte]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [hk, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : s.val + 1 ≠ k.val := by omega
        simp only [hne, ↓reduceDIte]
    · by_cases hfk : k.val + 1 < part.threads ∧ i.val + 1 = part.segLen k
      · let sk : Fin (part.threads - 1) := ⟨k.val, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hfk), Finset.sum_eq_single sk]
        · have hsk : sk.val = k.val ∧ i.val + 1 = part.segLen k := ⟨rfl, hfk.2⟩
          rw [dite_eq_left_of_eq_true (eq_true hsk)]
          rfl
        · intro s _ hss
          have hne : ¬ (s.val = k.val ∧ i.val + 1 = part.segLen k) :=
            fun hv ↦ hss (Fin.ext (by dsimp [sk]; exact hv.1))
          rw [dite_eq_right_of_eq_false (eq_false hne)]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · rw [dite_eq_right_of_eq_false (eq_false hfk)]
        symm
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hs' : s.val + 1 < part.threads := by have := s.isLt; omega
        have hne : ¬ (s.val = k.val ∧ i.val + 1 = part.segLen k) := fun hv ↦
          hfk ⟨by rw [← hv.1]; exact hs', hv.2⟩
        rw [dite_eq_right_of_eq_false (eq_false hne)]
  rw [Pi.sub_apply, hpi]
  dsimp only [xTildeSeg]
  simp only [Pi.sub_apply]
  rw [hglob, ← hsep]
  have hite : ∀ {P : Prop} [Decidable P] (f : P → Fin (part.segDim k i) → ℝ),
      (if h : P then f h else 0) a = if h : P then f h a else 0 := fun f ↦ by
    split_ifs <;> rfl
  rw [hite, hite]
  ring

/-- Downward recursion for parallel segment backward substitution (`for i = N_k, ..., 1`,
Algorithm 3 lines 536–541 corrected to subtract from $\Delta \tilde{x}_{i-1,k}$). -/
noncomputable def alg3BackwardSegRev {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads) :
    (d : ℕ) → (hd : d < part.segLen k) →
      Fin (part.segDim k ⟨part.segLen k - 1 - d, by omega⟩) → ℝ
  | 0, hd =>
    let i : Fin (part.segLen k) := ⟨part.segLen k - 1 - 0, by omega⟩
    (dHat K hPsi k i)ᵀ⁻¹ *ᵥ xTildeSeg K hPsi yHat k i
  | d + 1, hd =>
    let i : Fin (part.segLen k) := ⟨part.segLen k - 1 - (d + 1), by omega⟩
    let hi : Fin (part.segLen k - 1) := ⟨i.val, by dsimp [i]; omega⟩
    let xNext : Fin (part.segDim k ⟨hi.val + 1, by omega⟩) → ℝ := fun a ↦
      alg3BackwardSegRev K hPsi yHat k d (Nat.lt_of_succ_lt hd)
        (a.cast (congrArg (part.segDim k) (Fin.ext (by dsimp [hi, i]; omega))))
    let eTerm : Fin (part.segDim k i) → ℝ := fun a ↦ ((eHat K hPsi k hi)ᵀ *ᵥ xNext) a
    let rhs := xTildeSeg K hPsi yHat k i - eTerm
    (dHat K hPsi k i)ᵀ⁻¹ *ᵥ rhs

/-- Parallel-phase segment backward solution $\Delta \hat{x}_{*,k}$
(`alg:parallel_backward_substitution` lines 536–541, Eq. `(12c)` corrected). -/
noncomputable def alg3BackwardSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads) :
    SegIdx part k → ℝ :=
  fun ⟨i, a⟩ ↦
    have hi : i.val < part.segLen k := i.isLt
    have hd : part.segLen k - 1 - i.val < part.segLen k := by omega
    have hii : (⟨part.segLen k - 1 - (part.segLen k - 1 - i.val), by omega⟩ :
        Fin (part.segLen k)) = i := Fin.ext (by dsimp; omega)
    alg3BackwardSegRev K hPsi yHat k (part.segLen k - 1 - i.val) hd
      (a.cast (congrArg (part.segDim k) hii.symm))

private lemma alg3BackwardSegRev_congr {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    {d₁ d₂ : ℕ} (hd₁ : d₁ < part.segLen k) (hd₂ : d₂ < part.segLen k) (hd : d₁ = d₂)
    (b : Fin (part.segDim k ⟨part.segLen k - 1 - d₂, by omega⟩)) :
    alg3BackwardSegRev K hPsi yHat k d₁ hd₁
        (b.cast (congrArg (part.segDim k) (Fin.ext (by subst hd; rfl)))) =
      alg3BackwardSegRev K hPsi yHat k d₂ hd₂ b := by
  subst hd; rfl

private lemma alg3BackwardSeg_rev_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    (d : ℕ) (hd : d < part.segLen k) :
    (fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨⟨part.segLen k - 1 - d, by omega⟩, b⟩) =
      alg3BackwardSegRev K hPsi yHat k d hd := by
  ext b
  rw [alg3BackwardSeg]
  have hd₁ : part.segLen k - 1 - (part.segLen k - 1 - d) < part.segLen k := by omega
  exact alg3BackwardSegRev_congr K hPsi yHat k hd₁ hd (by omega) b

private lemma alg3BackwardSeg_last {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    (i : Fin (part.segLen k)) (hlast : i.val + 1 = part.segLen k) :
    ((dHat K hPsi k i)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i, b⟩) =
      xTildeSeg K hPsi yHat k i := by
  have h0 : 0 < part.segLen k := part.segLen_pos k
  have hieq : i = ⟨part.segLen k - 1 - 0, Nat.sub_lt h0 Nat.one_pos⟩ :=
    Fin.ext (by dsimp; omega)
  have haux : ∀ j : Fin (part.segLen k), j = ⟨part.segLen k - 1 - 0, Nat.sub_lt h0 Nat.one_pos⟩ →
      ((dHat K hPsi k j)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨j, b⟩) =
        xTildeSeg K hPsi yHat k j := by
    rintro j rfl
    rw [alg3BackwardSeg_rev_eq K hPsi yHat k 0 h0, alg3BackwardSegRev, dHat_transpose_mulVec_inv]
  exact haux i hieq

private lemma alg3BackwardSeg_lt_aux {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    {i j : Fin (part.segLen k)} (hi : i.val + 1 < part.segLen k)
    (hj : j.val + 1 < part.segLen k) (hij : i = j)
    (hsum : ((dHat K hPsi k j)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨j, b⟩) +
      ((eHat K hPsi k ⟨j.val, by omega⟩)ᵀ *ᵥ
        fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨⟨j.val + 1, hj⟩, b⟩) =
      xTildeSeg K hPsi yHat k j) :
    ((dHat K hPsi k i)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i, b⟩) +
      ((eHat K hPsi k ⟨i.val, by omega⟩)ᵀ *ᵥ
        fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨⟨i.val + 1, hi⟩, b⟩) =
      xTildeSeg K hPsi yHat k i := by
  subst hij; exact hsum

private lemma alg3BackwardSeg_lt {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads)
    (i : Fin (part.segLen k)) (hlast : i.val + 1 < part.segLen k) :
    ((dHat K hPsi k i)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i, b⟩) +
      ((eHat K hPsi k ⟨i.val, by omega⟩)ᵀ *ᵥ
        fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨⟨i.val + 1, hlast⟩, b⟩) =
      xTildeSeg K hPsi yHat k i := by
  let dp : ℕ := part.segLen k - 1 - (i.val + 1)
  have hdp : dp + 1 < part.segLen k := by dsimp [dp]; omega
  let j : Fin (part.segLen k) := ⟨part.segLen k - 1 - (dp + 1), by omega⟩
  have hjlt : j.val + 1 < part.segLen k := by dsimp [j]; omega
  have hieq : i = j := Fin.ext (by dsimp [j, dp]; omega)
  refine alg3BackwardSeg_lt_aux K hPsi yHat k hlast hjlt hieq ?_
  have hj1eq : (⟨j.val + 1, hjlt⟩ : Fin (part.segLen k)) = ⟨part.segLen k - 1 - dp, by omega⟩ :=
    Fin.ext (by dsimp [j]; omega)
  have hsub : ∀ (m₁ m₂ : Fin (part.segLen k)) (hm : m₁ = m₂) (b : Fin (part.segDim k m₁)),
      alg3BackwardSeg K hPsi yHat k ⟨m₁, b⟩ =
        alg3BackwardSeg K hPsi yHat k ⟨m₂, b.cast (congrArg (part.segDim k) hm)⟩ := by
    rintro m₁ m₂ rfl b; rfl
  have hfun1 : (fun b : Fin (part.segDim k ⟨j.val + 1, hjlt⟩) ↦
        alg3BackwardSeg K hPsi yHat k ⟨⟨j.val + 1, hjlt⟩, b⟩) =
      fun b ↦ alg3BackwardSegRev K hPsi yHat k dp (Nat.lt_of_succ_lt hdp)
        (b.cast (congrArg (part.segDim k) hj1eq)) := by
    ext b
    rw [hsub _ _ hj1eq b]
    exact congrFun (alg3BackwardSeg_rev_eq K hPsi yHat k dp (Nat.lt_of_succ_lt hdp))
      (b.cast (congrArg (part.segDim k) hj1eq))
  rw [hfun1, alg3BackwardSeg_rev_eq K hPsi yHat k (dp + 1) hdp, alg3BackwardSegRev,
    dHat_transpose_mulVec_inv]
  simp [j]

/-- Exact segment backward identity
$\hat{\Gamma}_k^\top \Delta \hat{x}_{*,k} = \Delta \tilde{x}_{*,k}$ (Eq. `(12c)` corrected). -/
theorem gammaHat_transpose_mulVec_alg3BackwardSeg {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ)
    (k : Fin part.threads) :
    (gammaHat K hPsi k)ᵀ *ᵥ alg3BackwardSeg K hPsi yHat k =
      fun u ↦ xTildeSeg K hPsi yHat k u.1 u.2 := by
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, sum_segIdx]
  by_cases hlast : i.val + 1 = part.segLen k
  · have hsum : (∑ l : Fin (part.segLen k), ∑ c : Fin (part.segDim k l),
        (gammaHat K hPsi k)ᵀ ⟨i, a⟩ ⟨l, c⟩ * alg3BackwardSeg K hPsi yHat k ⟨l, c⟩) =
        ((dHat K hPsi k i)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i, b⟩) a := by
      rw [Finset.sum_eq_single i]
      · rfl
      · intro l _ hli
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hlt0 : l < i := lt_of_le_of_ne (by change l.val ≤ i.val; omega) hli
        have hlt : (⟨l, c⟩ : SegIdx part k) < ⟨i, a⟩ :=
          segIdx_lt_of_fst_lt (u := ⟨l, c⟩) (v := ⟨i, a⟩) hlt0
        rw [Matrix.transpose_apply, gammaHat_isLowerTriangular K hPsi k hlt, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hsum]
    exact congrFun (alg3BackwardSeg_last K hPsi yHat k i hlast) a
  · have hlt : i.val + 1 < part.segLen k := by have := i.isLt; omega
    let i1 : Fin (part.segLen k) := ⟨i.val + 1, hlt⟩
    have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this
    have hsplit : ∀ l : Fin (part.segLen k),
        (∑ c : Fin (part.segDim k l),
          (gammaHat K hPsi k)ᵀ ⟨i, a⟩ ⟨l, c⟩ * alg3BackwardSeg K hPsi yHat k ⟨l, c⟩) =
          (if l = i then ((dHat K hPsi k i)ᵀ *ᵥ fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i, b⟩) a
          else 0) +
          (if l = i1 then
            ((eHat K hPsi k ⟨i.val, by omega⟩)ᵀ *ᵥ
              fun b ↦ alg3BackwardSeg K hPsi yHat k ⟨i1, b⟩) a
          else 0) := by
      intro l
      by_cases hli : l = i
      · subst hli; simp only [hne, ↓reduceIte, add_zero]; rfl
      · by_cases hli1 : l = i1
        · subst hli1
          simp only [hli, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.transpose_apply, gammaHat_apply_eq]
          have hne1 : i1 ≠ i := hne.symm
          have he1 : i.val + 1 = i1.val := rfl
          simp only [hne1, he1, ↓reduceDIte]
          rfl
        · simp only [hli, hli1, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          rcases lt_or_gt_of_ne hli with hlt0 | hgt
          · have hlt' : (⟨l, c⟩ : SegIdx part k) < ⟨i, a⟩ :=
              segIdx_lt_of_fst_lt (u := ⟨l, c⟩) (v := ⟨i, a⟩) hlt0
            rw [Matrix.transpose_apply, gammaHat_isLowerTriangular K hPsi k hlt', zero_mul]
          · have hsub : i.val + 1 < l.val := by
              have hne1 : l.val ≠ i.val + 1 := fun hv ↦ hli1 (Fin.ext hv)
              have : i.val < l.val := hgt
              omega
            rw [Matrix.transpose_apply,
              gammaHat_eq_zero_of_subdiag_gt K hPsi k i.val i.isLt l hsub c a, zero_mul]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact congrFun (alg3BackwardSeg_lt K hPsi yHat k i hlt) a

/-- Equivalence of `alg3BackwardSeg` with $\hat{\Gamma}_k^{-\top} \Delta \tilde{x}_{*,k}$
(Eq. `(12c)` corrected). -/
theorem alg3BackwardSeg_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads) :
    alg3BackwardSeg K hPsi yHat k =
      (gammaHat K hPsi k)ᵀ⁻¹ *ᵥ fun u ↦ xTildeSeg K hPsi yHat k u.1 u.2 := by
  rw [← gammaHat_transpose_mulVec_alg3BackwardSeg K hPsi yHat k, Matrix.mulVec_mulVec]
  have hdet : IsUnit (gammaHat K hPsi k)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cholLower_transpose (gammaMatrix_posDef hPsi k))
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Full backward substitution output $\Delta \hat{x} : \mathrm{PermIdx} \to \mathbb{R}$ produced by
(corrected) Algorithm 3 (`alg:parallel_backward_substitution`). -/
noncomputable def alg3Backward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) : part.PermIdx → ℝ
  | ⟨.seg k i, a⟩ => alg3BackwardSeg K hPsi yHat k ⟨i, a⟩
  | ⟨.sep s, a⟩ => alg3BackwardTail K hPsi yHat ⟨.sep s, a⟩
  | ⟨.glob, a⟩ => alg3BackwardTail K hPsi yHat ⟨.glob, a⟩

/-- End-to-end backward substitution correctness: $\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$. -/
theorem lHat_transpose_mulVec_alg3Backward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) :
    (lHat K hPsi)ᵀ *ᵥ alg3Backward K hPsi yHat = yHat := by
  let e := permSplitEquiv part
  have hsub : ((lHat K hPsi).submatrix e e)ᵀ *ᵥ (alg3Backward K hPsi yHat ∘ e) = yHat ∘ e := by
    rw [lHat_submatrix_permSplitEquiv, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    have hsplit : (alg3Backward K hPsi yHat ∘ e) =
        Sum.elim (fun x : AllSegIdx part ↦ alg3BackwardSeg K hPsi yHat x.1 x.2)
          (alg3BackwardTail K hPsi yHat) := by
      ext (⟨k, u⟩ | ⟨tb, a⟩)
      · rfl
      · cases tb <;> rfl
    have hrhs : (yHat ∘ e) =
        Sum.elim (fun x : AllSegIdx part ↦ permSegVec yHat x.1 x.2) (permTailVec yHat) := by
      ext (⟨k, u⟩ | ⟨tb, a⟩)
      · rfl
      · cases tb <;> rfl
    rw [hsplit, hrhs, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
    have hinl : ((Sum.elim (fun x : AllSegIdx part ↦ alg3BackwardSeg K hPsi yHat x.1 x.2)
        (alg3BackwardTail K hPsi yHat)) ∘ Sum.inl) =
        fun x : AllSegIdx part ↦ alg3BackwardSeg K hPsi yHat x.1 x.2 := rfl
    have hinr : ((Sum.elim (fun x : AllSegIdx part ↦ alg3BackwardSeg K hPsi yHat x.1 x.2)
        (alg3BackwardTail K hPsi yHat)) ∘ Sum.inr) =
        alg3BackwardTail K hPsi yHat := rfl
    rw [hinl, hinr]
    congr 1
    · ext ⟨k, u⟩
      have hg := congrFun (gammaHat_transpose_mulVec_alg3BackwardSeg K hPsi yHat k) u
      have hx := congrFun (xTildeSeg_eq_sub_piHat_transpose K hPsi yHat k u.1) u.2
      have h1 : ((allGammaHat K hPsi)ᵀ *ᵥ
            fun x : AllSegIdx part ↦ alg3BackwardSeg K hPsi yHat x.1 x.2) ⟨k, u⟩ =
          ((gammaHat K hPsi k)ᵀ *ᵥ alg3BackwardSeg K hPsi yHat k) u := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single k]
        · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [Matrix.transpose_apply, allGammaHat_apply_ne K hPsi hk', zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have h2 : ((Matrix.of fun (t : TailIdx part) (kv : AllSegIdx part) ↦
            piHat K hPsi kv.1 t kv.2)ᵀ *ᵥ
          alg3BackwardTail K hPsi yHat) ⟨k, u⟩ =
          ((piHat K hPsi k)ᵀ *ᵥ alg3BackwardTail K hPsi yHat) u := rfl
      rw [Pi.add_apply, h1, h2, hg, hx]
      simp [permSegVec_apply]
    · exact omegaHat_transpose_mulVec_alg3BackwardTail K hPsi yHat
  ext p
  have hp := congrFun hsub (e.symm p)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hp
  rw [← hp, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine (Equiv.sum_comp e fun q ↦ (lHat K hPsi)ᵀ p q * alg3Backward K hPsi yHat q).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Matrix.submatrix_apply, Matrix.transpose_apply]

/-- Equivalence of `alg3Backward` with $\hat{L}^{-\top} \Delta \hat{y}$. -/
theorem alg3Backward_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) :
    alg3Backward K hPsi yHat = (lHat K hPsi)ᵀ⁻¹ *ᵥ yHat := by
  conv_rhs => rw [← lHat_transpose_mulVec_alg3Backward K hPsi yHat]
  have hdet : IsUnit (lHat K hPsi)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lHat_transpose K hPsi)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end BackwardSubstitution

/-! ### 4. End-to-End KKT Solve and Witness Verification -/

section EndToEndSolve

/-- Complete parallel KKT solver computing $\Delta x = P^\top \mathrm{alg3}(\mathrm{alg2}(P r))$
for $\Psi \Delta x = r$. -/
noncomputable def parallelKKTSolve {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (r : part.OrigIdx → ℝ) : part.OrigIdx → ℝ :=
  part.permMatrixᵀ *ᵥ alg3Backward K hPsi (alg2Forward K hPsi (part.permMatrix *ᵥ r))

/-- Main triangular-solve correctness theorem: `parallelKKTSolve` solves $\Psi \Delta x = r$. -/
theorem toMatrix_mulVec_parallelKKTSolve {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (r : part.OrigIdx → ℝ) :
    K.toMatrix *ᵥ parallelKKTSolve K hPsi r = r := by
  rw [toMatrix_eq_perm_lHat K hPsi, parallelKKTSolve]
  calc (part.permMatrixᵀ * (lHat K hPsi * (lHat K hPsi)ᵀ) * part.permMatrix) *ᵥ
        (part.permMatrixᵀ *ᵥ alg3Backward K hPsi (alg2Forward K hPsi (part.permMatrix *ᵥ r)))
      = ((part.permMatrixᵀ * (lHat K hPsi * (lHat K hPsi)ᵀ)) *
          (part.permMatrix * part.permMatrixᵀ)) *ᵥ
          alg3Backward K hPsi (alg2Forward K hPsi (part.permMatrix *ᵥ r)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (part.permMatrixᵀ * _)]
    _ = (part.permMatrixᵀ * (lHat K hPsi * (lHat K hPsi)ᵀ)) *ᵥ
          alg3Backward K hPsi (alg2Forward K hPsi (part.permMatrix *ᵥ r)) := by
        rw [part.permMatrix_mul_transpose, Matrix.mul_one]
    _ = part.permMatrixᵀ *ᵥ (lHat K hPsi *ᵥ ((lHat K hPsi)ᵀ *ᵥ
          alg3Backward K hPsi (alg2Forward K hPsi (part.permMatrix *ᵥ r)))) := by
        simp only [Matrix.mulVec_mulVec]
    _ = part.permMatrixᵀ *ᵥ (part.permMatrix *ᵥ r) := by
        rw [lHat_transpose_mulVec_alg3Backward, lHat_mulVec_alg2Forward]
    _ = r := by
        rw [Matrix.mulVec_mulVec, part.permMatrix_transpose_mul, Matrix.one_mulVec]

/-- Equivalence of `parallelKKTSolve` with $\Psi^{-1} r$. -/
theorem parallelKKTSolve_eq_inv_mulVec {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (r : part.OrigIdx → ℝ) :
    parallelKKTSolve K hPsi r = K.toMatrix⁻¹ *ᵥ r := by
  have hdet : IsUnit K.toMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hPsi.isUnit
  conv_rhs => rw [← toMatrix_mulVec_parallelKKTSolve K hPsi r]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Concrete non-vacuous verification on `coupledWitnessQP 3` with `witnessPartition3`:
`parallelKKTSolve` produces the unique nonzero solution of $\Psi \Delta x = \mathbf{1}$. -/
theorem witness3_parallel_solve_correct :
    let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
      witness3_partEquivQP
    let hPsi := witness3_kkt_posDef_and_solve.2.1
    let Δx := parallelKKTSolve K hPsi (fun _ ↦ 1)
    K.toMatrix *ᵥ Δx = (fun _ ↦ 1) ∧ Δx ≠ 0 := by
  let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
    witness3_partEquivQP
  let hPsi := witness3_kkt_posDef_and_solve.2.1
  have hsol := toMatrix_mulVec_parallelKKTSolve K hPsi (fun _ ↦ 1)
  refine ⟨hsol, fun h0 ↦ ?_⟩
  rw [h0, Matrix.mulVec_zero] at hsol
  have h1 := congrFun hsol (witness3_partEquivQP.origIdxEquiv.symm ⟨.glob, ⟨0, Nat.one_pos⟩⟩)
  norm_num at h1

end EndToEndSolve

end Papers.arxiv_2511_00946
