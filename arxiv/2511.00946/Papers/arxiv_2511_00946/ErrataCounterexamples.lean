module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenglong Song, Roland Schwan, Yuwen Chen,
   Colin N. Jones, "Parallel KKT Solver in PIQP for Multistage Optimization",
   arXiv:2511.00946 (v1), https://arxiv.org/abs/2511.00946. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00946.TriangularSolve

/-!
# Counterexamples to the Printed Pseudocode of Algorithms 2 and 3 (Section 3.2)

Formalizes the literal printed pseudocode of Algorithm 2
(`\label{alg:parallel_forward_substitution}`, lines 494–514 of
`ifacconf.tex`, `arXiv:2511.00946v1`) and Algorithm 3
(`\label{alg:parallel_backward_substitution}`, lines 525–541) and exhibits explicit, machine-checked
counterexamples on `coupledWitnessQP 3` / `witnessPartition3` proving that the literal printed
pseudocode does not solve $\hat{L} \Delta \hat{y} = \hat{r}$ or
$\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$:

## Main declarations

- `Papers.arxiv_2511_00946.printedAlg2Forward`,
  `Papers.arxiv_2511_00946.printedAlg2Forward_counterexample`.
- `Papers.arxiv_2511_00946.printedAlg3Backward`,
  `Papers.arxiv_2511_00946.printedAlg3Backward_counterexample`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 3.2, Algorithm 2 (`\label{alg:parallel_forward_substitution}`, lines 494–514):
    `printedAlg2Forward`, `printedAlg2Forward_counterexample`.
  - Section 3.2, Algorithm 3 (`\label{alg:parallel_backward_substitution}`, lines 525–541):
    `printedAlg3Backward`, `printedAlg3Backward_counterexample`.

## Formalization Notes

- **Algorithm 2 (`printedAlg2Forward_counterexample`)**: line 497 reads unmodified $\hat{r}_{ik}$
  instead of the stage-coupled RHS from line 498; line 500 assigns $\Delta \hat{y}_{g,k} \gets
  -\hat{G}_{ik} \Delta \hat{y}_{ik}$ instead of accumulating; line 513 overwrites
  $\Delta \hat{y}_g$ after the loop in lines 507–512 (`README.md#formalization-notes` Item 1).
- **Algorithm 3 (`printedAlg3Backward_counterexample`)**: line 540 sets
  $\Delta \hat{x}_{i-1,k} \gets \hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$ instead of subtracting
  from $\Delta \hat{y}_{i-1,k}$ (`README.md#formalization-notes` Item 2).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-! ### 1. Literal Printed Pseudocode of Algorithm 2 (`alg:parallel_forward_substitution`) -/

section PrintedAlg2

/-- Literal segment output of printed Algorithm 2 (`ifacconf.tex` lines 496–501): line 497
evaluates $\hat{D}_{ik}^{-1} \hat{r}_{ik}$ at every stage $i$, overwriting the intermediate value
written on line 498 of the preceding iteration. -/
noncomputable def printedAlg2ForwardSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    SegIdx part k → ℝ :=
  fun ⟨i, a⟩ ↦ ((dHat K hPsi k i)⁻¹ *ᵥ fun b ↦ rVec ⟨.seg k i, b⟩) a

/-- Printed Algorithm 2 separator right-hand side (`ifacconf.tex` lines 495, 499, and 508) driven
by `printedAlg2ForwardSeg`. -/
noncomputable def yTildeSepPrinted {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (s : Fin (part.threads - 1)) :
    Fin (part.sepDim s) → ℝ :=
  (fun a : Fin (part.sepDim s) ↦ rVec ⟨.sep s, a⟩) -
    (∑ i : Fin (part.segLen ⟨s.val + 1, by omega⟩),
      bHatT K hPsi s i *ᵥ
        fun b ↦ printedAlg2ForwardSeg K hPsi rVec ⟨s.val + 1, by omega⟩ ⟨i, b⟩) -
    fHat K hPsi s *ᵥ
      fun b ↦ printedAlg2ForwardSeg K hPsi rVec ⟨s.val, by omega⟩
        ⟨⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩

/-- Literal per-thread global accumulation of printed Algorithm 2 (`ifacconf.tex` line 500):
assignment $\Delta \hat{y}_{g,k} \gets -\hat{G}_{ik} \Delta \hat{y}_{ik}$ retains only the final
stage $i = N_k$. -/
noncomputable def yTildeGlobSegPrinted {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (k : Fin part.threads) :
    Fin part.globalDim → ℝ :=
  let iLast : Fin (part.segLen k) :=
    ⟨part.segLen k - 1, Nat.sub_lt (part.segLen_pos k) Nat.one_pos⟩;
  -(gHat K hPsi k iLast *ᵥ fun b ↦ printedAlg2ForwardSeg K hPsi rVec k ⟨iLast, b⟩)

/-- Sequential separator recursion of printed Algorithm 2 (`ifacconf.tex` lines 507–510). -/
noncomputable def printedAlg2ForwardSepAux {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) :
    (s : ℕ) → (hs : s < part.threads - 1) → Fin (part.sepDim ⟨s, hs⟩) → ℝ
  | 0, hs => (aHat K hPsi ⟨0, hs⟩)⁻¹ *ᵥ yTildeSepPrinted K hPsi rVec ⟨0, hs⟩
  | s + 1, hs =>
    let yPrev := printedAlg2ForwardSepAux K hPsi rVec s (Nat.lt_of_succ_lt hs)
    let rhs := yTildeSepPrinted K hPsi rVec ⟨s + 1, hs⟩ -
      hHat K hPsi ⟨s, by omega⟩ *ᵥ yPrev
    (aHat K hPsi ⟨s + 1, hs⟩)⁻¹ *ᵥ rhs

/-- Separator output $\Delta \hat{y}_{s+2}$ of printed Algorithm 2. -/
noncomputable def printedAlg2ForwardSep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) (s : Fin (part.threads - 1)) :
    Fin (part.sepDim s) → ℝ :=
  printedAlg2ForwardSepAux K hPsi rVec s.val s.isLt

/-- Literal global output $\Delta \hat{y}_g$ of printed Algorithm 2 (`ifacconf.tex` lines 513–514):
line 513 overwrites $\Delta \hat{y}_g \gets \hat{r}_g + \sum_{k=1}^p \Delta \hat{y}_{g,k}$,
discarding the $-\hat{Q}_k \Delta \hat{y}_k$ updates from line 511. -/
noncomputable def printedAlg2ForwardGlob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : Fin part.globalDim → ℝ :=
  (rHat K hPsi)⁻¹ *ᵥ
    ((fun a : Fin part.globalDim ↦ rVec ⟨.glob, a⟩) +
      ∑ k : Fin part.threads, yTildeGlobSegPrinted K hPsi rVec k)

/-- Full output vector $\Delta \hat{y}_{\mathrm{printed}} : \mathrm{PermIdx} \to \mathbb{R}$ of the
literal printed pseudocode of Algorithm 2 (`ifacconf.tex` lines 494–514). -/
noncomputable def printedAlg2Forward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (rVec : part.PermIdx → ℝ) : part.PermIdx → ℝ
  | ⟨.seg k i, a⟩ => printedAlg2ForwardSeg K hPsi rVec k ⟨i, a⟩
  | ⟨.sep s, a⟩ => printedAlg2ForwardSep K hPsi rVec s a
  | ⟨.glob, a⟩ => printedAlg2ForwardGlob K hPsi rVec a

private lemma dHat_mul_inv_local {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    dHat K hPsi k i * (dHat K hPsi k i)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dHat_det_pos K hPsi k i).ne')

private lemma dHat_inv_one_ne_zero {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (hdim : part.segDim k i = 1) (a0 : Fin (part.segDim k i)) :
    ((dHat K hPsi k i)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a0 ≠ 0 := by
  have hmul : (dHat K hPsi k i * (dHat K hPsi k i)⁻¹) a0 a0 = 1 := by
    rw [dHat_mul_inv_local]; simp
  rw [Matrix.mul_apply] at hmul
  have huniv : (Finset.univ : Finset (Fin (part.segDim k i))) = {a0} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have := x.isLt; have := a0.isLt; omega)
  rw [huniv, Finset.sum_singleton] at hmul
  have hinv_ne : ((dHat K hPsi k i)⁻¹) a0 a0 ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hmv : ((dHat K hPsi k i)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a0 = ((dHat K hPsi k i)⁻¹) a0 a0 := by
    simp [Matrix.mulVec, dotProduct, huniv]
  rw [hmv]; exact hinv_ne

/-- Concrete counterexample proving that the literal printed pseudocode of Algorithm 2
(`printedAlg2Forward`) fails to satisfy $\hat{L} \Delta \hat{y} = \hat{r}$ on
`coupledWitnessQP 3` / `witnessPartition3` with $\hat{r} = \mathbf{1}$. -/
theorem printedAlg2Forward_counterexample :
    let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
      witness3_partEquivQP
    let hPsi := witness3_kkt_posDef_and_solve.2.1
    lHat K hPsi *ᵥ printedAlg2Forward K hPsi (fun _ ↦ 1) ≠ (fun _ ↦ 1) := by
  intro K hPsi heq
  let k0 : Fin witnessPartition3.threads := ⟨0, by decide⟩
  let i0 : Fin (witnessPartition3.segLen k0) := ⟨0, by decide⟩
  let i1 : Fin (witnessPartition3.segLen k0) := ⟨1, by decide⟩
  let a0 : Fin (witnessPartition3.segDim k0 i0) := ⟨0, by decide⟩
  let a1 : Fin (witnessPartition3.segDim k0 i1) := ⟨0, by decide⟩
  let p1 : witnessPartition3.PermIdx := ⟨.seg k0 i1, a1⟩
  have hrow := congrFun heq p1
  rw [Matrix.mulVec, dotProduct] at hrow
  have hsum : (∑ q : witnessPartition3.PermIdx,
      lHat K hPsi p1 q * printedAlg2Forward K hPsi (fun _ ↦ 1) q) =
      eHat K hPsi k0 ⟨0, by decide⟩ a1 a0 *
        ((dHat K hPsi k0 i0)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a0 + 1 := by
    let p0 : witnessPartition3.PermIdx := ⟨.seg k0 i0, a0⟩
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h
      simp [p0, p1, i0, i1] at hv
    have hsplit : ∀ q : witnessPartition3.PermIdx,
        lHat K hPsi p1 q * printedAlg2Forward K hPsi (fun _ ↦ 1) q =
          (if q = p0 then
            eHat K hPsi k0 ⟨0, by decide⟩ a1 a0 *
              ((dHat K hPsi k0 i0)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a0
          else 0) +
          (if q = p1 then 1 else 0) := by
      intro q
      rcases q with ⟨bk, b⟩
      cases bk with
      | sep s =>
        have hne0 : (⟨.sep s, b⟩ : witnessPartition3.PermIdx) ≠ p0 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p0] at hv
        have hne1 : (⟨.sep s, b⟩ : witnessPartition3.PermIdx) ≠ p1 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p1] at hv
        simp only [hne0, hne1, ↓reduceIte, add_zero]
        change (0 : ℝ) * _ = 0; rw [zero_mul]
      | glob =>
        have hne0 : (⟨.glob, b⟩ : witnessPartition3.PermIdx) ≠ p0 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p0] at hv
        have hne1 : (⟨.glob, b⟩ : witnessPartition3.PermIdx) ≠ p1 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p1] at hv
        simp only [hne0, hne1, ↓reduceIte, add_zero]
        change (0 : ℝ) * _ = 0; rw [zero_mul]
      | seg k' l =>
        by_cases hk' : k' = k0
        · subst hk'
          fin_cases l
          · have hb0 : b = a0 := Fin.ext (by have := b.isLt; exact Nat.lt_one_iff.mp this)
            subst hb0
            have hq0 : (⟨.seg k0 ⟨0, by decide⟩, a0⟩ : witnessPartition3.PermIdx) = p0 := rfl
            simp only [hq0, hp01, ↓reduceIte, add_zero]
            have hl : lHat K hPsi p1 p0 = eHat K hPsi k0 ⟨0, by decide⟩ a1 a0 := by
              change gammaHat K hPsi k0 ⟨i1, a1⟩ ⟨i0, a0⟩ = _
              rw [gammaHat_apply_eq]
              have hne : i1 ≠ i0 := fun h ↦ by
                have hv := congrArg Fin.val h; simp [i1, i0] at hv
              simp [hne, i0, i1]
            rw [hl]; rfl
          · have hb1 : b = a1 := Fin.ext (by have := b.isLt; exact Nat.lt_one_iff.mp this)
            subst hb1
            have hq1 : (⟨.seg k0 ⟨1, by decide⟩, a1⟩ : witnessPartition3.PermIdx) = p1 := rfl
            simp only [hq1, hp01.symm, ↓reduceIte, zero_add]
            have hl : lHat K hPsi p1 p1 = dHat K hPsi k0 i1 a1 a1 := by
              change gammaHat K hPsi k0 ⟨i1, a1⟩ ⟨i1, a1⟩ = _
              rw [gammaHat_apply_eq]
              simp
            rw [hl]
            change dHat K hPsi k0 i1 a1 a1 * ((dHat K hPsi k0 i1)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a1 = 1
            have hd1 :
                (dHat K hPsi k0 i1 *ᵥ ((dHat K hPsi k0 i1)⁻¹ *ᵥ fun _ ↦ (1 : ℝ))) a1 = 1 := by
              rw [Matrix.mulVec_mulVec, dHat_mul_inv_local, Matrix.one_mulVec]
            have huniv : (Finset.univ : Finset (Fin (witnessPartition3.segDim k0 i1))) = {a1} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Fin.ext (by have := x.isLt; exact Nat.lt_one_iff.mp this)
            simpa [Matrix.mulVec, dotProduct, huniv] using hd1
        · have hqp0 : (⟨.seg k' l, b⟩ : witnessPartition3.PermIdx) ≠ p0 := fun h ↦ by
            have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h
            injection hv with hkeq; exact hk' hkeq
          have hqp1 : (⟨.seg k' l, b⟩ : witnessPartition3.PermIdx) ≠ p1 := fun h ↦ by
            have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h
            injection hv with hkeq; exact hk' hkeq
          simp only [hqp0, hqp1, ↓reduceIte, add_zero]
          have hl : lHat K hPsi p1 ⟨.seg k' l, b⟩ = 0 := by
            change allGammaHat K hPsi ⟨k0, ⟨i1, a1⟩⟩ ⟨k', ⟨l, b⟩⟩ = 0
            exact allGammaHat_apply_ne K hPsi (Ne.symm hk') _ _
          rw [hl, zero_mul]
    rw [Finset.sum_congr rfl fun q _ ↦ hsplit q, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum] at hrow
  have hprod0 : eHat K hPsi k0 ⟨0, by decide⟩ a1 a0 *
      ((dHat K hPsi k0 i0)⁻¹ *ᵥ fun _ ↦ (1 : ℝ)) a0 = 0 := by linarith
  have he00 : eHat K hPsi k0 ⟨0, by decide⟩ a1 a0 = 0 :=
    (mul_eq_zero.mp hprod0).resolve_right
      (dHat_inv_one_ne_zero K hPsi k0 i0 rfl a0)
  have heMat : eHat K hPsi k0 ⟨0, by decide⟩ = 0 := by
    ext x y
    have hx : x = a1 := Fin.ext (by have := x.isLt; exact Nat.lt_one_iff.mp this)
    have hy : y = a0 := Fin.ext (by have := y.isLt; exact Nat.lt_one_iff.mp this)
    subst hx hy; exact he00
  have hKE : K.E k0 ⟨0, by decide⟩ = 0 := by
    rw [← eHat_mul_dHat_transpose K hPsi k0 ⟨0, by decide⟩, heMat, Matrix.zero_mul]
  have hKE00 : K.E k0 ⟨0, by decide⟩ a1 a0 = (1 / 2 : ℝ) :=
    coupledWitnessQP3_kkt_stage1_stage0
  rw [hKE] at hKE00
  norm_num at hKE00

end PrintedAlg2

/-! ### 2. Literal Printed Pseudocode of Algorithm 3 (`alg:parallel_backward_substitution`) -/

section PrintedAlg3

/-- Literal downward segment recursion of printed Algorithm 3 (`ifacconf.tex` lines 535–541):
line 540 sets $\Delta \hat{x}_{i-1,k} \gets \hat{E}_{i-1,k}^\top \Delta \hat{x}_{ik}$ (for $i > 1$),
overwriting $\Delta \hat{y}_{i-1,k}$ and dropping the minus sign on the superdiagonal term. -/
noncomputable def printedAlg3BackwardSegRev {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads) :
    (d : ℕ) → (hd : d < part.segLen k) →
      Fin (part.segDim k ⟨part.segLen k - 1 - d, by omega⟩) → ℝ
  | 0, hd =>
    let i : Fin (part.segLen k) := ⟨part.segLen k - 1 - 0, by omega⟩
    let yVec : Fin (part.segDim k i) → ℝ := fun a ↦ yHat ⟨.seg k i, a⟩
    let fTerm : Fin (part.segDim k i) → ℝ :=
      if hfk : k.val + 1 < part.threads then
        let s : Fin (part.threads - 1) := ⟨k.val, by omega⟩
        let F' : Matrix (Fin (part.sepDim s)) (Fin (part.segDim k i)) ℝ :=
          (fHat K hPsi s).submatrix id
            (fun b : Fin (part.segDim k i) ↦
              b.cast (segDim_eq_of_eq (i₁ := i) (Fin.ext rfl) rfl))
        F'ᵀ *ᵥ alg3BackwardSep K hPsi yHat s
      else 0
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
    (dHat K hPsi k i)ᵀ⁻¹ *ᵥ (yVec - fTerm - gTerm - bTerm)
  | d + 1, hd =>
    let i : Fin (part.segLen k) := ⟨part.segLen k - 1 - (d + 1), by omega⟩
    let hi : Fin (part.segLen k - 1) := ⟨i.val, by dsimp [i]; omega⟩
    let xNext : Fin (part.segDim k ⟨hi.val + 1, by omega⟩) → ℝ := fun a ↦
      printedAlg3BackwardSegRev K hPsi yHat k d (Nat.lt_of_succ_lt hd)
        (a.cast (congrArg (part.segDim k) (Fin.ext (by dsimp [hi, i]; omega))))
    let eBuf : Fin (part.segDim k i) → ℝ := fun a ↦ ((eHat K hPsi k hi)ᵀ *ᵥ xNext) a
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
    (dHat K hPsi k i)ᵀ⁻¹ *ᵥ (eBuf - gTerm - bTerm)

/-- Parallel-phase segment output of printed Algorithm 3 (`ifacconf.tex` lines 534–545). -/
noncomputable def printedAlg3BackwardSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) (k : Fin part.threads) :
    SegIdx part k → ℝ :=
  fun ⟨i, a⟩ ↦
    have hd : part.segLen k - 1 - i.val < part.segLen k := by omega
    have hii : (⟨part.segLen k - 1 - (part.segLen k - 1 - i.val), by omega⟩ :
        Fin (part.segLen k)) = i := Fin.ext (by dsimp; omega)
    printedAlg3BackwardSegRev K hPsi yHat k (part.segLen k - 1 - i.val) hd
      (a.cast (congrArg (part.segDim k) hii.symm))

/-- Full output vector $\Delta \hat{x}_{\mathrm{printed}} : \mathrm{PermIdx} \to \mathbb{R}$ of the
literal printed pseudocode of Algorithm 3 (`ifacconf.tex` lines 525–545). -/
noncomputable def printedAlg3Backward {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ) : part.PermIdx → ℝ
  | ⟨.seg k i, a⟩ => printedAlg3BackwardSeg K hPsi yHat k ⟨i, a⟩
  | ⟨.sep s, a⟩ => alg3BackwardTail K hPsi yHat ⟨.sep s, a⟩
  | ⟨.glob, a⟩ => alg3BackwardTail K hPsi yHat ⟨.glob, a⟩

private lemma printedAlg3BackwardSegRev_zero_of_zero {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ)
    (k : Fin part.threads) (hd : 0 < part.segLen k)
    (hy : ∀ (a : Fin (part.segDim k ⟨part.segLen k - 1 - 0, by omega⟩)),
      yHat ⟨.seg k ⟨part.segLen k - 1 - 0, by omega⟩, a⟩ = 0)
    (hsep : ∀ s, alg3BackwardSep K hPsi yHat s = 0)
    (hglob : alg3BackwardGlob K hPsi yHat = 0) :
    printedAlg3BackwardSegRev K hPsi yHat k 0 hd = 0 := by
  rw [printedAlg3BackwardSegRev]
  have hy' : (fun (a : Fin (part.segDim k ⟨part.segLen k - 1 - 0, by omega⟩)) ↦
      yHat ⟨.seg k ⟨part.segLen k - 1 - 0, by omega⟩, a⟩) = 0 := funext hy
  simp only [hy', hsep, hglob, Matrix.mulVec_zero, sub_zero]
  split_ifs <;> simp

private lemma printedAlg3BackwardSegRev_succ_of_zero {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) (hPsi : K.toMatrix.PosDef) (yHat : part.PermIdx → ℝ)
    (k : Fin part.threads) (d : ℕ) (hd : d + 1 < part.segLen k)
    (hprev : printedAlg3BackwardSegRev K hPsi yHat k d (Nat.lt_of_succ_lt hd) = 0)
    (hsep : ∀ s, alg3BackwardSep K hPsi yHat s = 0)
    (hglob : alg3BackwardGlob K hPsi yHat = 0) :
    printedAlg3BackwardSegRev K hPsi yHat k (d + 1) hd = 0 := by
  rw [printedAlg3BackwardSegRev]
  simp only [hprev, Pi.zero_apply, hglob, hsep]
  have hez : (eHat K hPsi k ⟨(⟨part.segLen k - 1 - (d + 1), by omega⟩ :
      Fin (part.segLen k)).val, by dsimp; omega⟩)ᵀ *ᵥ (fun _ ↦ (0 : ℝ)) = 0 :=
    Matrix.mulVec_zero _
  rw [hez]
  split_ifs <;> simp only [Matrix.mulVec_zero, sub_zero]

/-- Concrete counterexample proving that the literal printed pseudocode of Algorithm 3
(`printedAlg3Backward`) fails to satisfy $\hat{L}^\top \Delta \hat{x} = \Delta \hat{y}$ on
`coupledWitnessQP 3` / `witnessPartition3` for the unit basis vector supported at `(seg 0 0, 0)`. -/
theorem printedAlg3Backward_counterexample :
    let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
      witness3_partEquivQP
    let hPsi := witness3_kkt_posDef_and_solve.2.1
    let p0 : witnessPartition3.PermIdx :=
      ⟨.seg ⟨0, by decide⟩ ⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let yHat : witnessPartition3.PermIdx → ℝ := Pi.single p0 1
    (lHat K hPsi)ᵀ *ᵥ printedAlg3Backward K hPsi yHat ≠ yHat := by
  intro K hPsi p0 yHat heq
  have htail0 : alg3BackwardTail K hPsi yHat = 0 := by
    rw [alg3BackwardTail_eq_inv_mulVec]
    have hpt : permTailVec yHat = 0 := by
      ext ⟨tb, a⟩
      cases tb with
      | sep s =>
        have hne : (⟨.sep s, a⟩ : witnessPartition3.PermIdx) ≠ p0 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p0] at hv
        exact Pi.single_eq_of_ne hne 1
      | glob =>
        have hne : (⟨.glob, a⟩ : witnessPartition3.PermIdx) ≠ p0 := fun h ↦ by
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h; simp [p0] at hv
        exact Pi.single_eq_of_ne hne 1
    rw [hpt, Matrix.mulVec_zero]
  have hsep0 : ∀ s, alg3BackwardSep K hPsi yHat s = 0 :=
    fun s ↦ funext fun a ↦ congrFun htail0 ⟨.sep s, a⟩
  have hglob0 : alg3BackwardGlob K hPsi yHat = 0 :=
    funext fun a ↦ congrFun htail0 ⟨.glob, a⟩
  have hzero : printedAlg3Backward K hPsi yHat = 0 := by
    ext q
    rcases q with ⟨bk, b⟩
    cases bk with
    | sep s => exact congrFun htail0 ⟨.sep s, b⟩
    | glob => exact congrFun htail0 ⟨.glob, b⟩
    | seg k i =>
      change printedAlg3BackwardSegRev K hPsi yHat k
        (witnessPartition3.segLen k - 1 - i.val) _ _ = 0
      fin_cases k
      · have hy0 : ∀ (a : Fin (witnessPartition3.segDim ⟨0, by decide⟩
            ⟨witnessPartition3.segLen ⟨0, by decide⟩ - 1 - 0, by decide⟩)),
            yHat ⟨.seg ⟨0, by decide⟩ ⟨witnessPartition3.segLen ⟨0, by decide⟩ - 1 - 0, by decide⟩,
              a⟩ = 0 := fun a ↦ by
          refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h
          dsimp only [p0] at hv
          cases hv
        have hd0 := printedAlg3BackwardSegRev_zero_of_zero K hPsi yHat ⟨0, by decide⟩
          (by decide) hy0 hsep0 hglob0
        fin_cases i
        · have hd1 := printedAlg3BackwardSegRev_succ_of_zero K hPsi yHat ⟨0, by decide⟩
            0 (by decide) hd0 hsep0 hglob0
          exact congrFun hd1 _
        · exact congrFun hd0 _
      · have hy1 : ∀ (a : Fin (witnessPartition3.segDim ⟨1, by decide⟩
            ⟨witnessPartition3.segLen ⟨1, by decide⟩ - 1 - 0, by decide⟩)),
            yHat ⟨.seg ⟨1, by decide⟩ ⟨witnessPartition3.segLen ⟨1, by decide⟩ - 1 - 0, by decide⟩,
              a⟩ = 0 := fun a ↦ by
          refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
          have hv := congrArg (fun x : witnessPartition3.PermIdx ↦ x.1) h
          dsimp only [p0] at hv
          cases hv
        have hd0 := printedAlg3BackwardSegRev_zero_of_zero K hPsi yHat ⟨1, by decide⟩
          (by decide) hy1 hsep0 hglob0
        fin_cases i
        exact congrFun hd0 _
  rw [hzero, Matrix.mulVec_zero] at heq
  have h0 := congrFun heq p0
  simp [yHat] at h0

end PrintedAlg3

end Papers.arxiv_2511_00946
