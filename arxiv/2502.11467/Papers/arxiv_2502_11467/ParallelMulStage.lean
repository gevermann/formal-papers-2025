module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11467.InPlaceStages
public import Papers.arxiv_2502_11467.SawtoothApprox

/-!
# Parallel Depth-$L$ Sawtooth Multiplication Stage

This module provides a reusable, `HasBoundedHiddenDim`-certified depth-$L$ pure-feed-forward
Transformer stage executing $P$ parallel approximate multiplications via polarized sawtooth
squaring networks while resetting all intermediate scratch coordinates back to $0$.

## Main declarations

- `ParallelMulTask`, `ParallelMulValid`, `two_mul_mulWidth_add_two_le`
- `parallelMulStage`, `parallelMulStage_depth`, `parallelMulStage_isPureFF`,
  `parallelMulStage_isSingleHead`, `parallelMulStage_hasBoundedHiddenDim`,
  `parallelMulStage_hasAtMostOneAttnLayer`
- `parallelMulStage_evalCol_dst`, `parallelMulStage_evalCol_other`,
  `parallelMulStage_evalCol_zero`
- `mkContiguousScratch`, `parallelMulValid_of_dataEnd`,
  `mkScratchFromFinset`, `parallelMulValid_of_scratchSet`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Parallel Depth-$L$ Sawtooth Product Stage -/

/-- Specification of one approximate-multiplication task within a parallel depth-$L$ stage:
reads `scaleA * v srcA` and `scaleB * v srcB`, adds
`outScale * approxMulRaw N L (scaleA * v srcA) (scaleB * v srcB) + ∑ j, linCoeff j * v j`
into `dst`, and uses `scratch` for intermediate depth-$L$ sawtooth states (reset to $0$ on exit).
-/
structure ParallelMulTask (D k : ℕ) where
  /-- Source coordinate for the first multiplicand. -/
  srcA : Fin D
  /-- Source coordinate for the second multiplicand. -/
  srcB : Fin D
  /-- Input scaling factor applied to `srcA`. -/
  scaleA : ℝ
  /-- Input scaling factor applied to `srcB`. -/
  scaleB : ℝ
  /-- Output scaling factor multiplying `approxMulRaw`. -/
  outScale : ℝ
  /-- Destination coordinate updated by this task. -/
  dst : Fin D
  /-- Linear readout coefficients added into `dst`. -/
  linCoeff : Fin D → ℝ
  /-- Disjoint scratch coordinates storing the sawtooth hidden state of width `mulWidth k`. -/
  scratch : Fin (mulWidth k) → Fin D

/-- Disjointness and non-interference conditions for a family of `P` parallel multiplication tasks:
destinations are pairwise distinct, scratch slots are globally injective across `(p, q)`, and
scratch slots do not overlap any destination, multiplicand source, or linear-term support. -/
def ParallelMulValid {D P k : ℕ} (tasks : Fin P → ParallelMulTask D k) : Prop :=
  Function.Injective (fun p ↦ (tasks p).dst) ∧
  (∀ p₁ p₂ q₁ q₂, (tasks p₁).scratch q₁ = (tasks p₂).scratch q₂ → p₁ = p₂ ∧ q₁ = q₂) ∧
  (∀ p₁ p₂ q, (tasks p₁).dst ≠ (tasks p₂).scratch q) ∧
  (∀ p₁ p₂ q, (tasks p₁).srcA ≠ (tasks p₂).scratch q) ∧
  (∀ p₁ p₂ q, (tasks p₁).srcB ≠ (tasks p₂).scratch q) ∧
  (∀ p₁ p₂ q, (tasks p₁).linCoeff ((tasks p₂).scratch q) = 0)

theorem parallelMulValid_def {D P k : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    ParallelMulValid tasks ↔
      Function.Injective (fun p ↦ (tasks p).dst) ∧
      (∀ p₁ p₂ q₁ q₂, (tasks p₁).scratch q₁ = (tasks p₂).scratch q₂ → p₁ = p₂ ∧ q₁ = q₂) ∧
      (∀ p₁ p₂ q, (tasks p₁).dst ≠ (tasks p₂).scratch q) ∧
      (∀ p₁ p₂ q, (tasks p₁).srcA ≠ (tasks p₂).scratch q) ∧
      (∀ p₁ p₂ q, (tasks p₁).srcB ≠ (tasks p₂).scratch q) ∧
      (∀ p₁ p₂ q, (tasks p₁).linCoeff ((tasks p₂).scratch q) = 0) := by rfl

/-- Hidden-dimension budget bound per parallel multiplication task:
$2 \cdot \mathrm{mulWidth}(\lfloor \log_2 N \rfloor) + 2 \le 12 N$ for every $N \ge 1$. -/
theorem two_mul_mulWidth_add_two_le {N : ℕ} (hN : 0 < N) :
    2 * mulWidth (Nat.log 2 N) + 2 ≤ 12 * N := by
  have hsq : sqWidth (Nat.log 2 N) < 2 * N := sqWidth_lt_two_mul hN
  rw [mulWidth_def]
  omega

private def copyCoeff : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1

private def outWeight : Fin 3 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -(1 / 2)
  | ⟨2, _⟩ => -(1 / 2)

private def copyInput (c : Fin 3) (x y : ℝ) : ℝ :=
  copyCoeff c 0 * x + copyCoeff c 1 * y

private theorem copyInput_mem_Icc (c : Fin 3) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ copyInput c x y ∧ copyInput c x y ≤ 1 := by
  fin_cases c <;> dsimp [copyInput, copyCoeff] <;> constructor <;> linarith

private theorem sum_outWeight_approxSq (N L : ℕ) (x y : ℝ) :
    (∑ c : Fin 3, outWeight c * approxSq (L * Nat.log 2 N) (copyInput c x y)) =
      approxMulRaw N L x y := by
  rw [Fin.sum_univ_three, approxMulRaw_def]
  dsimp [outWeight, copyInput, copyCoeff]
  have h0 : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [h0]; simp; ring

private def taskCopyInput {D k : ℕ} (T : ParallelMulTask D k) (v : Fin D → ℝ) (c : Fin 3) : ℝ :=
  copyInput c (T.scaleA * v T.srcA) (T.scaleB * v T.srcB)

private def initInputRow {D k : ℕ} (T : ParallelMulTask D k) (c : Fin 3) (idx : SqIdx k)
    (j : Fin D) : ℝ :=
  sqInitScale k idx *
    ((if j = T.srcA then copyCoeff c 0 * T.scaleA else 0) +
      (if j = T.srcB then copyCoeff c 1 * T.scaleB else 0))

private theorem sum_initInputRow {D k : ℕ} (T : ParallelMulTask D k) (c : Fin 3) (idx : SqIdx k)
    (v : Fin D → ℝ) :
    (∑ j : Fin D, initInputRow T c idx j * v j) =
      sqInitScale k idx * taskCopyInput T v c := by
  have hsplit :
      (∑ j : Fin D, initInputRow T c idx j * v j) =
      sqInitScale k idx *
        ((∑ j : Fin D, if j = T.srcA then copyCoeff c 0 * (T.scaleA * v j) else 0) +
          (∑ j : Fin D, if j = T.srcB then copyCoeff c 1 * (T.scaleB * v j) else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    dsimp only [initInputRow]
    split_ifs <;> ring
  rw [hsplit]
  simp [taskCopyInput, copyInput]

private def transInputRow {D k : ℕ} (T : ParallelMulTask D k) (t : ℕ) (c : Fin 3)
    (idx : SqIdx k) (j : Fin D) : ℝ :=
  ∑ q' : SqIdx k,
    if j = T.scratch ((mulIdxEquiv k).symm (c, q')) then sqTransW k t idx q' else 0

private theorem sum_transInputRow {D k : ℕ} (T : ParallelMulTask D k) (t : ℕ) (c : Fin 3)
    (idx : SqIdx k) (u : Fin D → ℝ) :
    (∑ j : Fin D, transInputRow T t c idx j * u j) =
      ∑ q' : SqIdx k, sqTransW k t idx q' * u (T.scratch ((mulIdxEquiv k).symm (c, q'))) := by
  have h1 :
      (∑ j : Fin D, transInputRow T t c idx j * u j) =
      ∑ j : Fin D, ∑ q' : SqIdx k,
        if j = T.scratch ((mulIdxEquiv k).symm (c, q')) then sqTransW k t idx q' * u j else 0 := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    dsimp only [transInputRow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
  simp

private def eSingle (P k : ℕ) :
    Fin (P * (mulWidth k + 2)) ≃ Fin P × (Fin (mulWidth k) ⊕ Fin 2) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin P)) finSumFinEquiv.symm)

private def eInit (P k : ℕ) : Fin (P * mulWidth k) ≃ Fin P × Fin (mulWidth k) :=
  finProdFinEquiv.symm

private def eTrans (P k : ℕ) :
    Fin (P * (2 * mulWidth k)) ≃ Fin P × (Fin (mulWidth k) ⊕ Fin (mulWidth k)) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin P))
      ((finCongr (Nat.two_mul (mulWidth k))).trans finSumFinEquiv.symm))

private def eFinal (P k : ℕ) :
    Fin (P * (2 * mulWidth k + 2)) ≃
      Fin P × ((Fin (mulWidth k) ⊕ Fin (mulWidth k)) ⊕ Fin 2) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl (Fin P))
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr
          ((finCongr (Nat.two_mul (mulWidth k))).trans finSumFinEquiv.symm)
          (Equiv.refl (Fin 2)))))

/-- Single-layer ($L = 1$) parallel multiplication and linear-readout feed-forward layer. -/
private def singleStepFF (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * (mulWidth k + 2)
  W1 := fun h j ↦
    match eSingle P k h with
    | (p, Sum.inl q) =>
        let ci := mulIdxEquiv k q
        initInputRow (tasks p) ci.1 ci.2 j
    | (p, Sum.inr s) =>
        if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j
  W2 := fun i h ↦
    match eSingle P k h with
    | (p, Sum.inl q) =>
        let ci := mulIdxEquiv k q
        if i = (tasks p).dst then (tasks p).outScale * outWeight ci.1 * approxSqReadout k 1 ci.2
        else 0
    | (p, Sum.inr s) =>
        if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0
  b1 := fun h ↦
    match eSingle P k h with
    | (_, Sum.inl q) => sqBias k (mulIdxEquiv k q).2
    | (_, Sum.inr _) => 0
  b2 := 0

/-- Initial layer ($t = 0$ of $L \ge 2$) writing `sqState k 1` into every task's scratch slots. -/
private def initStepFF (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * mulWidth k
  W1 := fun h j ↦
    let pq := eInit P k h
    let ci := mulIdxEquiv k pq.2
    initInputRow (tasks pq.1) ci.1 ci.2 j
  W2 := fun i h ↦
    let pq := eInit P k h
    if i = (tasks pq.1).scratch pq.2 then 1 else 0
  b1 := fun h ↦ sqBias k (mulIdxEquiv k (eInit P k h).2).2
  b2 := 0

/-- Intermediate transition layer ($1 \le t \le L - 2$) advancing every task's scratch state
from `sqState k t` to `sqState k (t + 1)` while cancelling the previous non-negative state. -/
private def transStepFF (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * (2 * mulWidth k)
  W1 := fun h j ↦
    match eTrans P k h with
    | (p, Sum.inl q) => if j = (tasks p).scratch q then 1 else 0
    | (p, Sum.inr q) =>
        let ci := mulIdxEquiv k q
        transInputRow (tasks p) t ci.1 ci.2 j
  W2 := fun i h ↦
    match eTrans P k h with
    | (p, Sum.inl q) => if i = (tasks p).scratch q then -1 else 0
    | (p, Sum.inr q) => if i = (tasks p).scratch q then 1 else 0
  b1 := fun h ↦
    match eTrans P k h with
    | (_, Sum.inl _) => 0
    | (_, Sum.inr q) => sqBias k (mulIdxEquiv k q).2
  b2 := 0

/-- Final layer ($t = L - 1 \ge 1$) reading `sqState k t` from scratch, advancing to
`sqState k (t + 1)` to write the polarized product and linear term into `dst`, and resetting every
scratch slot back to $0$. -/
private def finalStepFF (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * (2 * mulWidth k + 2)
  W1 := fun h j ↦
    match eFinal P k h with
    | (p, Sum.inl (Sum.inl q)) => if j = (tasks p).scratch q then 1 else 0
    | (p, Sum.inl (Sum.inr q)) =>
        let ci := mulIdxEquiv k q
        transInputRow (tasks p) t ci.1 ci.2 j
    | (p, Sum.inr s) =>
        if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j
  W2 := fun i h ↦
    match eFinal P k h with
    | (p, Sum.inl (Sum.inl q)) => if i = (tasks p).scratch q then -1 else 0
    | (p, Sum.inl (Sum.inr q)) =>
        let ci := mulIdxEquiv k q
        if i = (tasks p).dst then
          (tasks p).outScale * outWeight ci.1 * approxSqReadout k (t + 1) ci.2
        else 0
    | (p, Sum.inr s) =>
        if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0
  b1 := fun h ↦
    match eFinal P k h with
    | (_, Sum.inl (Sum.inl _)) => 0
    | (_, Sum.inl (Sum.inr q)) => sqBias k (mulIdxEquiv k q).2
    | (_, Sum.inr _) => 0
  b2 := 0

private def parallelMulTransBlocks (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) : ℕ → List (TransformerBlock D)
  | 0 => []
  | m + 1 =>
      parallelMulTransBlocks k tasks m ++
        [TransformerBlock.ofFF (transStepFF k (m + 1) tasks)]

/-- Depth-$L$ pure-feed-forward Transformer network executing `P` approximate multiplications
(with output scaling and linear readout) in parallel with hidden dimension at most $12 P N$,
resetting all scratch coordinates to $0$ on exit. -/
def parallelMulStage (N L : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) : TransformerNetwork D :=
  match L with
  | 0 => ⟨[]⟩
  | 1 => ⟨[TransformerBlock.ofFF (singleStepFF (Nat.log 2 N) tasks)]⟩
  | M + 2 =>
      ⟨[TransformerBlock.ofFF (initStepFF (Nat.log 2 N) tasks)] ++
        parallelMulTransBlocks (Nat.log 2 N) tasks M ++
        [TransformerBlock.ofFF (finalStepFF (Nat.log 2 N) (M + 1) tasks)]⟩

private theorem parallelMulTransBlocks_length (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (M : ℕ) :
    (parallelMulTransBlocks k tasks M).length = M := by
  induction M with
  | zero => rfl
  | succ m ih => simp [parallelMulTransBlocks, ih]

private theorem parallelMulTransBlocks_mem (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (M : ℕ) {tb : TransformerBlock D}
    (htb : tb ∈ parallelMulTransBlocks k tasks M) :
    ∃ t : ℕ, tb = TransformerBlock.ofFF (transStepFF k (t + 1) tasks) := by
  induction M with
  | zero => simp [parallelMulTransBlocks] at htb
  | succ m ih =>
    simp only [parallelMulTransBlocks, List.mem_append, List.mem_singleton] at htb
    rcases htb with htb | rfl
    · exact ih htb
    · exact ⟨m, rfl⟩

private theorem singleStepFF_r (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    (singleStepFF k tasks).r = P * (mulWidth k + 2) := rfl

private theorem initStepFF_r (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    (initStepFF k tasks).r = P * mulWidth k := rfl

private theorem transStepFF_r (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    (transStepFF k t tasks).r = P * (2 * mulWidth k) := rfl

private theorem finalStepFF_r (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    (finalStepFF k t tasks).r = P * (2 * mulWidth k + 2) := rfl

@[simp]
theorem parallelMulStage_depth {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (parallelMulStage N L tasks).depth = L := by
  match L with
  | 0 => simp [parallelMulStage, TransformerNetwork.depth_def]
  | 1 => simp [parallelMulStage, TransformerNetwork.depth_def]
  | M + 2 =>
    simp [parallelMulStage, TransformerNetwork.depth_def, parallelMulTransBlocks_length]

theorem parallelMulStage_isPureFF {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (parallelMulStage N L tasks).IsPureFF := by
  rw [TransformerNetwork.isPureFF_def]
  intro tb htb
  match L with
  | 0 => simp [parallelMulStage] at htb
  | 1 =>
    simp only [parallelMulStage, List.mem_singleton] at htb
    rw [htb, TransformerBlock.ofFF_attn]
  | M + 2 =>
    simp only [parallelMulStage, List.mem_append, List.mem_singleton] at htb
    rcases htb with (rfl | hmid) | rfl
    · exact TransformerBlock.ofFF_attn _
    · obtain ⟨t, rfl⟩ := parallelMulTransBlocks_mem _ tasks M hmid
      exact TransformerBlock.ofFF_attn _
    · exact TransformerBlock.ofFF_attn _

theorem parallelMulStage_isSingleHead {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (parallelMulStage N L tasks).IsSingleHead :=
  (parallelMulStage_isPureFF tasks).isSingleHead

theorem parallelMulStage_hasAtMostOneAttnLayer {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (parallelMulStage N L tasks).HasAtMostOneAttnLayer :=
  (parallelMulStage_isPureFF tasks).hasAtMostOneAttnLayer

theorem parallelMulStage_hasBoundedHiddenDim {N L D P : ℕ} (hN : 0 < N)
    (hCap : 12 * P * N ≤ D) (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (parallelMulStage N L tasks).HasBoundedHiddenDim := by
  have h12 : 2 * mulWidth (Nat.log 2 N) + 2 ≤ 12 * N := two_mul_mulWidth_add_two_le hN
  have hP12 : P * (2 * mulWidth (Nat.log 2 N) + 2) ≤ D := by
    have hmul : P * (2 * mulWidth (Nat.log 2 N) + 2) ≤ P * (12 * N) :=
      Nat.mul_le_mul_left P h12
    have hcomm : P * (12 * N) = 12 * P * N := by ring
    omega
  rw [TransformerNetwork.hasBoundedHiddenDim_def]
  intro tb htb
  match L with
  | 0 => simp [parallelMulStage] at htb
  | 1 =>
    simp only [parallelMulStage, List.mem_singleton] at htb
    rw [htb, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn, singleStepFF_r]
    refine ⟨?_, AttentionLayer.id_m_le D⟩
    have hle : P * (mulWidth (Nat.log 2 N) + 2) ≤ P * (2 * mulWidth (Nat.log 2 N) + 2) :=
      Nat.mul_le_mul_left P (by omega)
    omega
  | M + 2 =>
    simp only [parallelMulStage, List.mem_append, List.mem_singleton] at htb
    rcases htb with (rfl | hmid) | rfl
    · rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn, initStepFF_r]
      refine ⟨?_, AttentionLayer.id_m_le D⟩
      have hle : P * mulWidth (Nat.log 2 N) ≤ P * (2 * mulWidth (Nat.log 2 N) + 2) :=
        Nat.mul_le_mul_left P (by omega)
      omega
    · obtain ⟨t, rfl⟩ := parallelMulTransBlocks_mem _ tasks M hmid
      rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn, transStepFF_r]
      refine ⟨?_, AttentionLayer.id_m_le D⟩
      have hle : P * (2 * mulWidth (Nat.log 2 N)) ≤ P * (2 * mulWidth (Nat.log 2 N) + 2) :=
        Nat.mul_le_mul_left P (by omega)
      omega
    · rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn, finalStepFF_r]
      exact ⟨hP12, AttentionLayer.id_m_le D⟩

/-! ### Layer-by-Layer Correctness of `parallelMulStage` -/

private theorem ff_evalCol_eq_sum_equiv' {D n : ℕ} {α : Type*} [Fintype α]
    (ff : FeedForwardLayer D) (e : Fin n ≃ α) (hr : n = ff.r)
    (W1' : α → Fin D → ℝ) (W2' : Fin D → α → ℝ) (b1' : α → ℝ)
    (hW1 : ∀ x j, ff.W1 (Fin.cast hr (e.symm x)) j = W1' x j)
    (hW2 : ∀ i x, ff.W2 i (Fin.cast hr (e.symm x)) = W2' i x)
    (hb1 : ∀ x, ff.b1 (Fin.cast hr (e.symm x)) = b1' x)
    (v : Fin D → ℝ) (i : Fin D) :
    ff.evalCol v i =
      v i + ∑ x : α, W2' i x * relu ((∑ j : Fin D, W1' x j * v j) + b1' x) + ff.b2 i := by
  subst hr
  simp only [Fin.cast_refl, id_eq] at hW1 hW2 hb1
  rw [ff_evalCol_eq_sum, ← e.symm.sum_comp]
  have houter :
      (∑ x : α, ff.W2 i (e.symm x) *
        relu ((∑ j : Fin D, ff.W1 (e.symm x) j * v j) + ff.b1 (e.symm x))) =
      ∑ x : α, W2' i x * relu ((∑ j : Fin D, W1' x j * v j) + b1' x) := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have hinner : (∑ j : Fin D, ff.W1 (e.symm x) j * v j) = ∑ j : Fin D, W1' x j * v j :=
      Finset.sum_congr rfl (fun j _ ↦ by rw [hW1 x j])
    rw [hW2 i x, hb1 x, hinner]
  rw [houter]

private theorem sum_lin_terms {D : ℕ} (c : Fin D → ℝ) (u : Fin D → ℝ) :
    (∑ s : Fin 2,
      (if s = 0 then (1 : ℝ) else -1) *
        relu (∑ j : Fin D, (if s = 0 then c j else -c j) * u j)) =
      ∑ j : Fin D, c j * u j := by
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg, relu_sub_relu_neg]

private theorem sum_readout_mul_sqState {N L D : ℕ} (hL : 1 ≤ L)
    (T : ParallelMulTask D (Nat.log 2 N)) (v : Fin D → ℝ)
    (hA : 0 ≤ T.scaleA * v T.srcA ∧ T.scaleA * v T.srcA ≤ 1)
    (hB : 0 ≤ T.scaleB * v T.srcB ∧ T.scaleB * v T.srcB ≤ 1) :
    (∑ q : Fin (mulWidth (Nat.log 2 N)),
      T.outScale * outWeight (mulIdxEquiv (Nat.log 2 N) q).1 *
        approxSqReadout (Nat.log 2 N) L (mulIdxEquiv (Nat.log 2 N) q).2 *
        sqState (Nat.log 2 N) L (taskCopyInput T v (mulIdxEquiv (Nat.log 2 N) q).1)
          (mulIdxEquiv (Nat.log 2 N) q).2) =
      T.outScale * approxMulRaw N L (T.scaleA * v T.srcA) (T.scaleB * v T.srcB) := by
  let k := Nat.log 2 N
  rw [← (mulIdxEquiv k).symm.sum_comp]
  dsimp only [k]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  have hinner :
      (∑ c : Fin 3, ∑ idx : SqIdx k,
        T.outScale * outWeight c * approxSqReadout k L idx *
          sqState k L (taskCopyInput T v c) idx) =
      T.outScale *
        ∑ c : Fin 3, outWeight c *
          ∑ idx : SqIdx k, approxSqReadout k L idx * sqState k L (taskCopyInput T v c) idx := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun idx _ ↦ by ring)
  rw [hinner]
  congr 1
  trans (∑ c : Fin 3, outWeight c * approxSq (L * k) (taskCopyInput T v c))
  · refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    have hc : 0 ≤ taskCopyInput T v c ∧ taskCopyInput T v c ≤ 1 :=
      copyInput_mem_Icc c hA.1 hA.2 hB.1 hB.2
    rw [sum_approxSqReadout_mul_sqState k L hL hc.1 hc.2]
  · exact sum_outWeight_approxSq N L (T.scaleA * v T.srcA) (T.scaleB * v T.srcB)

private theorem singleStepFF_evalCol {k D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (v : Fin D → ℝ) (i : Fin D) :
    (singleStepFF k tasks).evalCol v i =
      v i + ∑ p : Fin P, ∑ slot : Fin (mulWidth k) ⊕ Fin 2,
        (match slot with
          | Sum.inl q =>
              if i = (tasks p).dst then
                (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
                  approxSqReadout k 1 (mulIdxEquiv k q).2
              else 0
          | Sum.inr s =>
              if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0) *
          relu ((∑ j : Fin D,
            (match slot with
              | Sum.inl q =>
                  initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
              | Sum.inr s =>
                  if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * v j) +
            match slot with
            | Sum.inl q => sqBias k (mulIdxEquiv k q).2
            | Sum.inr _ => 0) := by
  rw [ff_evalCol_eq_sum_equiv' (singleStepFF k tasks) (eSingle P k) rfl
    (fun (ps : Fin P × (Fin (mulWidth k) ⊕ Fin 2)) j ↦
      match ps.2 with
      | Sum.inl q => initInputRow (tasks ps.1) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
      | Sum.inr s => if s = 0 then (tasks ps.1).linCoeff j else -(tasks ps.1).linCoeff j)
    (fun i' (ps : Fin P × (Fin (mulWidth k) ⊕ Fin 2)) ↦
      match ps.2 with
      | Sum.inl q =>
          if i' = (tasks ps.1).dst then
            (tasks ps.1).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k 1 (mulIdxEquiv k q).2
          else 0
      | Sum.inr s =>
          if i' = (tasks ps.1).dst then (if s = 0 then 1 else -1) else 0)
    (fun ps ↦
      match ps.2 with
      | Sum.inl q => sqBias k (mulIdxEquiv k q).2
      | Sum.inr _ => 0)
    (fun ps j ↦ by
      dsimp only [singleStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [singleStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [singleStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)]
  change v i + ∑ x : Fin P × (Fin (mulWidth k) ⊕ Fin 2), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem initStepFF_evalCol {k D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (v : Fin D → ℝ) (i : Fin D) :
    (initStepFF k tasks).evalCol v i =
      v i + ∑ p : Fin P, ∑ q : Fin (mulWidth k),
        (if i = (tasks p).scratch q then (1 : ℝ) else 0) *
          relu ((∑ j : Fin D,
            initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * v j) +
            sqBias k (mulIdxEquiv k q).2) := by
  rw [ff_evalCol_eq_sum_equiv' (initStepFF k tasks) (eInit P k) rfl
    (fun pq j ↦ initInputRow (tasks pq.1) (mulIdxEquiv k pq.2).1 (mulIdxEquiv k pq.2).2 j)
    (fun i' pq ↦ if i' = (tasks pq.1).scratch pq.2 then (1 : ℝ) else 0)
    (fun pq ↦ sqBias k (mulIdxEquiv k pq.2).2)
    (fun pq j ↦ by
      dsimp only [initStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])
    (fun i' pq ↦ by
      dsimp only [initStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])
    (fun pq ↦ by
      dsimp only [initStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])]
  change v i + ∑ x : Fin P × Fin (mulWidth k), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem transStepFF_evalCol {k t D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (u : Fin D → ℝ) (i : Fin D) :
    (transStepFF k t tasks).evalCol u i =
      u i + ∑ p : Fin P, ∑ slot : Fin (mulWidth k) ⊕ Fin (mulWidth k),
        (match slot with
          | Sum.inl q => if i = (tasks p).scratch q then (-1 : ℝ) else 0
          | Sum.inr q => if i = (tasks p).scratch q then 1 else 0) *
          relu ((∑ j : Fin D,
            (match slot with
              | Sum.inl q => if j = (tasks p).scratch q then (1 : ℝ) else 0
              | Sum.inr q =>
                  transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j) * u j) +
            match slot with
            | Sum.inl _ => 0
            | Sum.inr q => sqBias k (mulIdxEquiv k q).2) := by
  rw [ff_evalCol_eq_sum_equiv' (transStepFF k t tasks) (eTrans P k) rfl
    (fun ps j ↦
      match ps.2 with
      | Sum.inl q => if j = (tasks ps.1).scratch q then (1 : ℝ) else 0
      | Sum.inr q => transInputRow (tasks ps.1) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j)
    (fun i' ps ↦
      match ps.2 with
      | Sum.inl q => if i' = (tasks ps.1).scratch q then (-1 : ℝ) else 0
      | Sum.inr q => if i' = (tasks ps.1).scratch q then 1 else 0)
    (fun ps ↦
      match ps.2 with
      | Sum.inl _ => 0
      | Sum.inr q => sqBias k (mulIdxEquiv k q).2)
    (fun ps j ↦ by
      dsimp only [transStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [transStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [transStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)]
  change u i + ∑ x : Fin P × (Fin (mulWidth k) ⊕ Fin (mulWidth k)), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem finalStepFF_evalCol {k t D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (u : Fin D → ℝ) (i : Fin D) :
    (finalStepFF k t tasks).evalCol u i =
      u i + ∑ p : Fin P, ∑ slot : (Fin (mulWidth k) ⊕ Fin (mulWidth k)) ⊕ Fin 2,
        (match slot with
          | Sum.inl (Sum.inl q) => if i = (tasks p).scratch q then (-1 : ℝ) else 0
          | Sum.inl (Sum.inr q) =>
              if i = (tasks p).dst then
                (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
                  approxSqReadout k (t + 1) (mulIdxEquiv k q).2
              else 0
          | Sum.inr s =>
              if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0) *
          relu ((∑ j : Fin D,
            (match slot with
              | Sum.inl (Sum.inl q) => if j = (tasks p).scratch q then (1 : ℝ) else 0
              | Sum.inl (Sum.inr q) =>
                  transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
              | Sum.inr s =>
                  if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * u j) +
            match slot with
            | Sum.inl (Sum.inl _) => 0
            | Sum.inl (Sum.inr q) => sqBias k (mulIdxEquiv k q).2
            | Sum.inr _ => 0) := by
  rw [ff_evalCol_eq_sum_equiv' (finalStepFF k t tasks) (eFinal P k) rfl
    (fun ps j ↦
      match ps.2 with
      | Sum.inl (Sum.inl q) => if j = (tasks ps.1).scratch q then (1 : ℝ) else 0
      | Sum.inl (Sum.inr q) =>
          transInputRow (tasks ps.1) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
      | Sum.inr s => if s = 0 then (tasks ps.1).linCoeff j else -(tasks ps.1).linCoeff j)
    (fun i' ps ↦
      match ps.2 with
      | Sum.inl (Sum.inl q) => if i' = (tasks ps.1).scratch q then (-1 : ℝ) else 0
      | Sum.inl (Sum.inr q) =>
          if i' = (tasks ps.1).dst then
            (tasks ps.1).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k (t + 1) (mulIdxEquiv k q).2
          else 0
      | Sum.inr s =>
          if i' = (tasks ps.1).dst then (if s = 0 then 1 else -1) else 0)
    (fun ps ↦
      match ps.2 with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr q) => sqBias k (mulIdxEquiv k q).2
      | Sum.inr _ => 0)
    (fun ps j ↦ by
      dsimp only [finalStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [finalStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [finalStepFF]
      rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)]
  change u i + ∑ x : Fin P × ((Fin (mulWidth k) ⊕ Fin (mulWidth k)) ⊕ Fin 2), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem singleStepFF_evalCol_dst {N D P : ℕ}
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ}
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (singleStepFF (Nat.log 2 N) tasks).evalCol v (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N 1 ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  let k := Nat.log 2 N
  rw [singleStepFF_evalCol, Finset.sum_eq_single p]
  · rw [Fintype.sum_sum_type]
    simp only [↓reduceIte]
    have hmul :
        (∑ q : Fin (mulWidth k),
          (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
            approxSqReadout k 1 (mulIdxEquiv k q).2 *
            relu ((∑ j : Fin D,
              initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * v j) +
              sqBias k (mulIdxEquiv k q).2)) =
        (tasks p).outScale *
          approxMulRaw N 1 ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) := by
      have hcongr :
          (∑ q : Fin (mulWidth k),
            (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k 1 (mulIdxEquiv k q).2 *
              relu ((∑ j : Fin D,
                initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * v j) +
                sqBias k (mulIdxEquiv k q).2)) =
          ∑ q : Fin (mulWidth k),
            (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k 1 (mulIdxEquiv k q).2 *
              sqState k 1 (taskCopyInput (tasks p) v (mulIdxEquiv k q).1)
                (mulIdxEquiv k q).2 := by
        refine Finset.sum_congr rfl (fun q _ ↦ ?_)
        rw [sum_initInputRow]
        have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
            taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
          copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
        congr 1
        exact relu_sqInitScale_eq_sqState_one k hc.1 (mulIdxEquiv k q).2
      rw [hcongr]
      exact sum_readout_mul_sqState (L := 1) le_rfl (tasks p) v (hA p) (hB p)
    have hlin :
        (∑ s : Fin 2,
          (if s = 0 then (1 : ℝ) else -1) *
            relu ((∑ j : Fin D,
              (if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * v j) + 0)) =
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
      simpa only [add_zero] using sum_lin_terms (tasks p).linCoeff v
    rw [hmul, hlin, add_assoc]
  · intro p' _ hne
    have hdne : (tasks p).dst ≠ (tasks p').dst := fun h ↦ hne (hValid.1 h).symm
    rw [Fintype.sum_sum_type]
    simp [hdne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem singleStepFF_evalCol_other {N D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) (v : Fin D → ℝ)
    {i : Fin D} (hi : ∀ p, i ≠ (tasks p).dst) :
    (singleStepFF (Nat.log 2 N) tasks).evalCol v i = v i := by
  let k := Nat.log 2 N
  rw [singleStepFF_evalCol]
  have hzero :
      (∑ p : Fin P, ∑ slot : Fin (mulWidth k) ⊕ Fin 2,
        (match slot with
          | Sum.inl q =>
              if i = (tasks p).dst then
                (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
                  approxSqReadout k 1 (mulIdxEquiv k q).2
              else 0
          | Sum.inr s =>
              if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0) *
          relu ((∑ j : Fin D,
            (match slot with
              | Sum.inl q =>
                  initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
              | Sum.inr s =>
                  if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * v j) +
            match slot with
            | Sum.inl q => sqBias k (mulIdxEquiv k q).2
            | Sum.inr _ => 0)) = 0 := by
    refine Finset.sum_eq_zero (fun p _ ↦ ?_)
    rw [Fintype.sum_sum_type]
    simp [hi p]
  rw [hzero, add_zero]

/-- Invariant satisfied by the column vector after layer $t - 1$ ($t \ge 1$) of a depth-$L$
($L \ge 2$) parallel multiplication stage: non-scratch coordinates retain their initial values
from `v`, while every scratch slot `(p, q)` stores `sqState k t` for task `p`. -/
private def IsMulStageState {D P k : ℕ} (tasks : Fin P → ParallelMulTask D k)
    (v : Fin D → ℝ) (t : ℕ) (u : Fin D → ℝ) : Prop :=
  (∀ i : Fin D, (∀ p q, i ≠ (tasks p).scratch q) → u i = v i) ∧
  (∀ p q, u ((tasks p).scratch q) =
    sqState k t (taskCopyInput (tasks p) v (mulIdxEquiv k q).1) (mulIdxEquiv k q).2)

private theorem initStepFF_state {D P k : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ} (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1) :
    IsMulStageState tasks v 1 ((initStepFF k tasks).evalCol v) := by
  constructor
  · intro i hi
    rw [initStepFF_evalCol]
    have hzero :
        (∑ p : Fin P, ∑ q : Fin (mulWidth k),
          (if i = (tasks p).scratch q then (1 : ℝ) else 0) *
            relu ((∑ j : Fin D,
              initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * v j) +
              sqBias k (mulIdxEquiv k q).2)) = 0 := by
      refine Finset.sum_eq_zero (fun p _ ↦ Finset.sum_eq_zero (fun q _ ↦ ?_))
      simp [hi p q]
    rw [hzero, add_zero]
  · intro p q
    rw [initStepFF_evalCol, hScratch p q, zero_add, Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, one_mul]
        rw [sum_initInputRow]
        have hc := copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
        exact relu_sqInitScale_eq_sqState_one k hc.1 (mulIdxEquiv k q).2
      · intro q' _ hqne
        have hne : (tasks p).scratch q ≠ (tasks p).scratch q' :=
          fun h ↦ hqne (hValid.2.1 p p q q' h).2.symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
    · intro p' _ hpne
      refine Finset.sum_eq_zero (fun q' _ ↦ ?_)
      have hne : (tasks p).scratch q ≠ (tasks p').scratch q' :=
        fun h ↦ hpne (hValid.2.1 p p' q q' h).1.symm
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem transStepFF_state {D P k t : ℕ} (ht : 1 ≤ t)
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1) :
    IsMulStageState tasks v (t + 1) ((transStepFF k t tasks).evalCol u) := by
  constructor
  · intro i hi
    rw [transStepFF_evalCol]
    have hzero :
        (∑ p : Fin P, ∑ slot : Fin (mulWidth k) ⊕ Fin (mulWidth k),
          (match slot with
            | Sum.inl q => if i = (tasks p).scratch q then (-1 : ℝ) else 0
            | Sum.inr q => if i = (tasks p).scratch q then 1 else 0) *
            relu ((∑ j : Fin D,
              (match slot with
                | Sum.inl q => if j = (tasks p).scratch q then (1 : ℝ) else 0
                | Sum.inr q =>
                    transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j) *
                u j) +
              match slot with
              | Sum.inl _ => 0
              | Sum.inr q => sqBias k (mulIdxEquiv k q).2)) = 0 := by
      refine Finset.sum_eq_zero (fun p _ ↦ ?_)
      rw [Fintype.sum_sum_type]
      simp [hi p]
    rw [hzero, add_zero, hu.1 i hi]
  · intro p q
    rw [transStepFF_evalCol, Finset.sum_eq_single p]
    · rw [Fintype.sum_sum_type]
      have hcancel :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p).scratch q' then (-1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                (if j = (tasks p).scratch q' then (1 : ℝ) else 0) * u j) + 0)) =
          -u ((tasks p).scratch q) := by
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, add_zero]
          have hdot :
              (∑ j : Fin D, (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) =
              u ((tasks p).scratch q) := by
            trans (∑ j : Fin D, if j = (tasks p).scratch q then u j else 0)
            · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
              split_ifs <;> ring
            · simp
          rw [hdot, hu.2 p q]
          have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
              taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
            copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
          rw [relu_of_nonneg (sqState_nonneg k t hc.1 hc.2 _)]
          ring
        · intro q' _ hqne
          have hne : (tasks p).scratch q ≠ (tasks p).scratch q' :=
            fun h ↦ hqne (hValid.2.1 p p q q' h).2.symm
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
      have hnext :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p).scratch q' then (1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                transInputRow (tasks p) t (mulIdxEquiv k q').1 (mulIdxEquiv k q').2 j * u j) +
                sqBias k (mulIdxEquiv k q').2)) =
          sqState k (t + 1) (taskCopyInput (tasks p) v (mulIdxEquiv k q).1)
            (mulIdxEquiv k q).2 := by
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [sum_transInputRow]
          have hcongr :
              (∑ q' : SqIdx k,
                sqTransW k t (mulIdxEquiv k q).2 q' *
                  u ((tasks p).scratch ((mulIdxEquiv k).symm ((mulIdxEquiv k q).1, q')))) =
              ∑ q' : SqIdx k,
                sqTransW k t (mulIdxEquiv k q).2 q' *
                  sqState k t (taskCopyInput (tasks p) v (mulIdxEquiv k q).1) q' := by
            refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
            rw [hu.2 p ((mulIdxEquiv k).symm ((mulIdxEquiv k q).1, q'))]
            simp
          rw [hcongr]
          have hc := copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
          exact relu_sum_sqTransW_eq_sqState_succ k t ht hc.1 hc.2 (mulIdxEquiv k q).2
        · intro q' _ hqne
          have hne : (tasks p).scratch q ≠ (tasks p).scratch q' :=
            fun h ↦ hqne (hValid.2.1 p p q q' h).2.symm
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
      rw [hcancel, hnext]
      ring
    · intro p' _ hpne
      rw [Fintype.sum_sum_type]
      have h1 :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p').scratch q' then (-1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                (if j = (tasks p').scratch q' then (1 : ℝ) else 0) * u j) + 0)) = 0 := by
        refine Finset.sum_eq_zero (fun q' _ ↦ ?_)
        have hne : (tasks p).scratch q ≠ (tasks p').scratch q' :=
          fun h ↦ hpne (hValid.2.1 p p' q q' h).1.symm
        simp [hne]
      have h2 :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p').scratch q' then (1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                transInputRow (tasks p') t (mulIdxEquiv k q').1 (mulIdxEquiv k q').2 j * u j) +
                sqBias k (mulIdxEquiv k q').2)) = 0 := by
        refine Finset.sum_eq_zero (fun q' _ ↦ ?_)
        have hne : (tasks p).scratch q ≠ (tasks p').scratch q' :=
          fun h ↦ hpne (hValid.2.1 p p' q q' h).1.symm
        simp [hne]
      rw [h1, h2, add_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem parallelMulTransBlocks_state {D P k : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v 1 u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (M : ℕ) :
    IsMulStageState tasks v (M + 1)
      ((parallelMulTransBlocks k tasks M).foldl (fun y tb ↦ tb.ff.evalCol y) u) := by
  induction M with
  | zero => exact hu
  | succ m ih =>
    simp only [parallelMulTransBlocks, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    exact transStepFF_state (Nat.succ_pos m) hValid ih hA hB

private theorem lin_sum_eq_of_state {D P k t : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u) (p : Fin P) :
    (∑ j : Fin D, (tasks p).linCoeff j * u j) = ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  by_cases hscr : ∃ p' q', j = (tasks p').scratch q'
  · rcases hscr with ⟨p', q', rfl⟩
    rw [hValid.2.2.2.2.2 p p' q', zero_mul, zero_mul]
  · push Not at hscr
    rw [hu.1 j hscr]

private theorem finalStepFF_evalCol_dst {N D P t : ℕ} (ht : 1 ≤ t)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (finalStepFF (Nat.log 2 N) t tasks).evalCol u (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N (t + 1) ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  let k := Nat.log 2 N
  have hudst : u (tasks p).dst = v (tasks p).dst :=
    hu.1 (tasks p).dst (fun p' q' ↦ hValid.2.2.1 p p' q')
  rw [finalStepFF_evalCol, hudst, Finset.sum_eq_single p]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hcancel0 :
        (∑ q : Fin (mulWidth k),
          (if (tasks p).dst = (tasks p).scratch q then (-1 : ℝ) else 0) *
            relu ((∑ j : Fin D,
              (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) + 0)) = 0 :=
      Finset.sum_eq_zero (fun q _ ↦ by simp [hValid.2.2.1 p p q])
    have hmul :
        (∑ q : Fin (mulWidth k),
          (if (tasks p).dst = (tasks p).dst then
            (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k (t + 1) (mulIdxEquiv k q).2
            else 0) *
            relu ((∑ j : Fin D,
              transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * u j) +
              sqBias k (mulIdxEquiv k q).2)) =
        (tasks p).outScale *
          approxMulRaw N (t + 1) ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) := by
      have hcongr :
          (∑ q : Fin (mulWidth k),
            (if (tasks p).dst = (tasks p).dst then
              (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
                approxSqReadout k (t + 1) (mulIdxEquiv k q).2
              else 0) *
              relu ((∑ j : Fin D,
                transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * u j) +
                sqBias k (mulIdxEquiv k q).2)) =
          ∑ q : Fin (mulWidth k),
            (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k (t + 1) (mulIdxEquiv k q).2 *
              sqState k (t + 1) (taskCopyInput (tasks p) v (mulIdxEquiv k q).1)
                (mulIdxEquiv k q).2 := by
        refine Finset.sum_congr rfl (fun q _ ↦ ?_)
        simp only [↓reduceIte]
        rw [sum_transInputRow]
        have hinner :
            (∑ q' : SqIdx k,
              sqTransW k t (mulIdxEquiv k q).2 q' *
                u ((tasks p).scratch ((mulIdxEquiv k).symm ((mulIdxEquiv k q).1, q')))) =
            ∑ q' : SqIdx k,
              sqTransW k t (mulIdxEquiv k q).2 q' *
                sqState k t (taskCopyInput (tasks p) v (mulIdxEquiv k q).1) q' := by
          refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
          dsimp only [k]
          rw [hu.2 p ((mulIdxEquiv (Nat.log 2 N)).symm ((mulIdxEquiv (Nat.log 2 N) q).1, q')),
            Equiv.apply_symm_apply]
        rw [hinner]
        have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
            taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
          copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
        congr 1
        exact relu_sum_sqTransW_eq_sqState_succ k t ht hc.1 hc.2 (mulIdxEquiv k q).2
      rw [hcongr]
      exact sum_readout_mul_sqState (L := t + 1) (Nat.succ_pos t) (tasks p) v (hA p) (hB p)
    have hlin :
        (∑ s : Fin 2,
          (if (tasks p).dst = (tasks p).dst then (if s = 0 then (1 : ℝ) else -1) else 0) *
            relu ((∑ j : Fin D,
              (if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * u j) + 0)) =
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
      simp only [↓reduceIte, add_zero]
      rw [sum_lin_terms (tasks p).linCoeff u, lin_sum_eq_of_state hValid hu p]
    rw [hcancel0, zero_add, hmul, hlin, add_assoc]
  · intro p' _ hpne
    have hdne : (tasks p).dst ≠ (tasks p').dst := fun h ↦ hpne (hValid.1 h).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 :
        (∑ q : Fin (mulWidth k),
          (if (tasks p).dst = (tasks p').scratch q then (-1 : ℝ) else 0) *
            relu ((∑ j : Fin D,
              (if j = (tasks p').scratch q then (1 : ℝ) else 0) * u j) + 0)) = 0 :=
      Finset.sum_eq_zero (fun q _ ↦ by simp [hValid.2.2.1 p p' q])
    simp only [hdne, ite_false, zero_mul, Finset.sum_const_zero]
    rw [add_zero, add_zero]
    exact h1
  · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem finalStepFF_evalCol_other {N D P t : ℕ}
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u)
    (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    {i : Fin D} (hi : ∀ p, i ≠ (tasks p).dst) :
    (finalStepFF (Nat.log 2 N) t tasks).evalCol u i = v i := by
  let k := Nat.log 2 N
  rw [finalStepFF_evalCol]
  have hdrop :
      (∑ p : Fin P,
        ∑ slot : (Fin (mulWidth k) ⊕ Fin (mulWidth k)) ⊕ Fin 2,
          (match slot with
            | Sum.inl (Sum.inl q) => if i = (tasks p).scratch q then (-1 : ℝ) else 0
            | Sum.inl (Sum.inr q) =>
                if i = (tasks p).dst then
                  (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
                    approxSqReadout k (t + 1) (mulIdxEquiv k q).2
                else 0
            | Sum.inr s =>
                if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0) *
          relu ((∑ j : Fin D,
            (match slot with
              | Sum.inl (Sum.inl q) => if j = (tasks p).scratch q then (1 : ℝ) else 0
              | Sum.inl (Sum.inr q) =>
                  transInputRow (tasks p) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
              | Sum.inr s =>
                  if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * u j) +
            match slot with
            | Sum.inl (Sum.inl _) => 0
            | Sum.inl (Sum.inr q) => sqBias k (mulIdxEquiv k q).2
            | Sum.inr _ => 0)) =
      ∑ p : Fin P, ∑ q : Fin (mulWidth k),
        (if i = (tasks p).scratch q then (-1 : ℝ) else 0) *
          relu ((∑ j : Fin D,
            (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) + 0) := by
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [hi p]
  rw [hdrop]
  by_cases hscr : ∃ p q, i = (tasks p).scratch q
  · rcases hscr with ⟨p, q, rfl⟩
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, add_zero]
        have hdot :
            (∑ j : Fin D, (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) =
            u ((tasks p).scratch q) := by
          trans (∑ j : Fin D, if j = (tasks p).scratch q then u j else 0)
          · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
            split_ifs <;> ring
          · simp
        rw [hdot, hu.2 p q, hScratch p q]
        have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv (Nat.log 2 N) q).1 ∧
            taskCopyInput (tasks p) v (mulIdxEquiv (Nat.log 2 N) q).1 ≤ 1 :=
          copyInput_mem_Icc _ (hA p).1 (hA p).2 (hB p).1 (hB p).2
        rw [relu_of_nonneg (sqState_nonneg (Nat.log 2 N) t hc.1 hc.2 _)]
        ring
      · intro q' _ hqne
        have hne : (tasks p).scratch q ≠ (tasks p).scratch q' :=
          fun h ↦ hqne (hValid.2.1 p p q q' h).2.symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
    · intro p' _ hpne
      refine Finset.sum_eq_zero (fun q' _ ↦ ?_)
      have hne : (tasks p).scratch q ≠ (tasks p').scratch q' :=
        fun h ↦ hpne (hValid.2.1 p p' q q' h).1.symm
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))
  · push Not at hscr
    have hzero :
        (∑ p : Fin P, ∑ q : Fin (mulWidth k),
          (if i = (tasks p).scratch q then (-1 : ℝ) else 0) *
            relu ((∑ j : Fin D,
              (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) + 0)) = 0 :=
      Finset.sum_eq_zero (fun p _ ↦ Finset.sum_eq_zero (fun q _ ↦ by simp [hscr p q]))
    rw [hzero, add_zero, hu.1 i hscr]

/-- Evaluation of `parallelMulStage N L tasks` on a destination coordinate `(tasks p).dst`
when $L \ge 1$, all scratch coordinates start at $0$, and every scaled multiplicand lies in
$[0, 1]$. -/
theorem parallelMulStage_evalCol_dst {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ}
    (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (parallelMulStage N L tasks).evalCol v (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N L ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  match L with
  | 0 => exact absurd hL (Nat.lt_irrefl 0)
  | 1 =>
    simp only [parallelMulStage, TransformerNetwork.evalCol_cons, TransformerNetwork.evalCol_nil,
      TransformerBlock.ofFF_ff]
    exact singleStepFF_evalCol_dst hValid hA hB p
  | M + 2 =>
    rw [TransformerNetwork.evalCol_def]
    simp only [parallelMulStage, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    have hinit := initStepFF_state hValid hScratch hA hB
    have hmid := parallelMulTransBlocks_state hValid hinit hA hB M
    exact finalStepFF_evalCol_dst (Nat.succ_pos M) hValid hmid hA hB p

/-- Evaluation of `parallelMulStage N L tasks` on any non-destination coordinate `i`: every such
coordinate (including all scratch coordinates, which start at $0$) is preserved unchanged. -/
theorem parallelMulStage_evalCol_other {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ}
    (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    {i : Fin D} (hi : ∀ p, i ≠ (tasks p).dst) :
    (parallelMulStage N L tasks).evalCol v i = v i := by
  match L with
  | 0 => exact absurd hL (Nat.lt_irrefl 0)
  | 1 =>
    simp only [parallelMulStage, TransformerNetwork.evalCol_cons, TransformerNetwork.evalCol_nil,
      TransformerBlock.ofFF_ff]
    exact singleStepFF_evalCol_other tasks v hi
  | M + 2 =>
    rw [TransformerNetwork.evalCol_def]
    simp only [parallelMulStage, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    have hinit := initStepFF_state hValid hScratch hA hB
    have hmid := parallelMulTransBlocks_state hValid hinit hA hB M
    exact finalStepFF_evalCol_other hValid hmid hScratch hA hB hi

/-- `parallelMulStage` maps the zero column vector to the zero column vector whenever $L \ge 1$
and `ParallelMulValid tasks` holds. -/
theorem parallelMulStage_evalCol_zero {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks) :
    (parallelMulStage N L tasks).evalCol 0 = 0 := by
  have hScratch : ∀ p q, (0 : Fin D → ℝ) ((tasks p).scratch q) = 0 := fun _ _ ↦ rfl
  have hA : ∀ p, 0 ≤ (tasks p).scaleA * (0 : Fin D → ℝ) (tasks p).srcA ∧
      (tasks p).scaleA * (0 : Fin D → ℝ) (tasks p).srcA ≤ 1 := by
    intro p; simp
  have hB : ∀ p, 0 ≤ (tasks p).scaleB * (0 : Fin D → ℝ) (tasks p).srcB ∧
      (tasks p).scaleB * (0 : Fin D → ℝ) (tasks p).srcB ≤ 1 := by
    intro p; simp
  ext i
  by_cases hdst : ∃ p, i = (tasks p).dst
  · rcases hdst with ⟨p, rfl⟩
    rw [parallelMulStage_evalCol_dst hL hValid hScratch hA hB p]
    simp
  · push Not at hdst
    rw [parallelMulStage_evalCol_other hL hValid hScratch hA hB hdst]

/-! ## Contiguous Scratch Layout Helper -/

/-- Contiguous scratch-coordinate assignment placing task `p`'s `mulWidth k` scratch slots at
`dataEnd + p * mulWidth k + q`. -/
def mkContiguousScratch {D P k : ℕ} (dataEnd : ℕ)
    (hFit : dataEnd + P * mulWidth k ≤ D) (p : Fin P) (q : Fin (mulWidth k)) : Fin D :=
  ⟨dataEnd + p.1 * mulWidth k + q.1, by
    have hp : (p.1 + 1) * mulWidth k ≤ P * mulWidth k :=
      Nat.mul_le_mul_right (mulWidth k) p.2
    have hmul : (p.1 + 1) * mulWidth k = p.1 * mulWidth k + mulWidth k := by ring
    omega⟩

@[simp]
theorem mkContiguousScratch_val {D P k : ℕ} (dataEnd : ℕ)
    (hFit : dataEnd + P * mulWidth k ≤ D) (p : Fin P) (q : Fin (mulWidth k)) :
    (mkContiguousScratch dataEnd hFit p q).1 = dataEnd + p.1 * mulWidth k + q.1 := by rfl

theorem dataEnd_le_mkContiguousScratch {D P k : ℕ} (dataEnd : ℕ)
    (hFit : dataEnd + P * mulWidth k ≤ D) (p : Fin P) (q : Fin (mulWidth k)) :
    dataEnd ≤ (mkContiguousScratch dataEnd hFit p q).1 := by
  rw [mkContiguousScratch_val]
  omega

theorem mkContiguousScratch_injective {D P k : ℕ} (dataEnd : ℕ)
    (hFit : dataEnd + P * mulWidth k ≤ D) {p₁ p₂ : Fin P} {q₁ q₂ : Fin (mulWidth k)}
    (h : mkContiguousScratch dataEnd hFit p₁ q₁ = mkContiguousScratch dataEnd hFit p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hval : p₁.1 * mulWidth k + q₁.1 = p₂.1 * mulWidth k + q₂.1 := by
    have hv := congr_arg Fin.val h
    simp only [mkContiguousScratch_val] at hv
    omega
  have hp : p₁.1 = p₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (p₁.1 + 1) * mulWidth k ≤ p₂.1 * mulWidth k :=
        Nat.mul_le_mul_right (mulWidth k) hlt
      have hmul : (p₁.1 + 1) * mulWidth k = p₁.1 * mulWidth k + mulWidth k := by ring
      omega
    · have hle : (p₂.1 + 1) * mulWidth k ≤ p₁.1 * mulWidth k :=
        Nat.mul_le_mul_right (mulWidth k) hgt
      have hmul : (p₂.1 + 1) * mulWidth k = p₂.1 * mulWidth k + mulWidth k := by ring
      omega
  have hq : q₁.1 = q₂.1 := by
    rw [hp] at hval
    omega
  exact ⟨Fin.ext hp, Fin.ext hq⟩

/-- Convenience criterion establishing `ParallelMulValid` when all data coordinates (`dst`,
`srcA`, `srcB`, and support of `linCoeff`) lie strictly below `dataEnd` and scratch slots are
allocated contiguously via `mkContiguousScratch`. -/
theorem parallelMulValid_of_dataEnd {D P k : ℕ} {dataEnd : ℕ}
    (hFit : dataEnd + P * mulWidth k ≤ D)
    {tasks : Fin P → ParallelMulTask D k}
    (hdst_inj : Function.Injective (fun p ↦ (tasks p).dst))
    (hdst_lt : ∀ p, ((tasks p).dst).1 < dataEnd)
    (hsrcA_lt : ∀ p, ((tasks p).srcA).1 < dataEnd)
    (hsrcB_lt : ∀ p, ((tasks p).srcB).1 < dataEnd)
    (hlin : ∀ p (j : Fin D), dataEnd ≤ j.1 → (tasks p).linCoeff j = 0)
    (hscratch : ∀ p q, (tasks p).scratch q = mkContiguousScratch dataEnd hFit p q) :
    ParallelMulValid tasks := by
  refine ⟨hdst_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ q₁ q₂ h
    rw [hscratch p₁ q₁, hscratch p₂ q₂] at h
    exact mkContiguousScratch_injective dataEnd hFit h
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    have hlt := hdst_lt p₁
    have hge := dataEnd_le_mkContiguousScratch dataEnd hFit p₂ q
    rw [h] at hlt
    omega
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    have hlt := hsrcA_lt p₁
    have hge := dataEnd_le_mkContiguousScratch dataEnd hFit p₂ q
    rw [h] at hlt
    omega
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    have hlt := hsrcB_lt p₁
    have hge := dataEnd_le_mkContiguousScratch dataEnd hFit p₂ q
    rw [h] at hlt
    omega
  · intro p₁ p₂ q
    rw [hscratch p₂ q]
    exact hlin p₁ _ (dataEnd_le_mkContiguousScratch dataEnd hFit p₂ q)

/-! ## Finset Scratch Layout Helper -/

/-- Scratch-coordinate assignment allocating task `p`'s `mulWidth k` scratch slots inside an
arbitrary finset `S : Finset (Fin D)` of cardinality at least `P * mulWidth k`. -/
def mkScratchFromFinset {D P k : ℕ} (S : Finset (Fin D))
    (hCard : P * mulWidth k ≤ S.card) (p : Fin P) (q : Fin (mulWidth k)) : Fin D :=
  S.orderEmbOfFin rfl ⟨p.1 * mulWidth k + q.1, by
    have hp : (p.1 + 1) * mulWidth k ≤ P * mulWidth k :=
      Nat.mul_le_mul_right (mulWidth k) p.2
    have hmul : (p.1 + 1) * mulWidth k = p.1 * mulWidth k + mulWidth k := by ring
    omega⟩

theorem mkScratchFromFinset_mem {D P k : ℕ} (S : Finset (Fin D))
    (hCard : P * mulWidth k ≤ S.card) (p : Fin P) (q : Fin (mulWidth k)) :
    mkScratchFromFinset S hCard p q ∈ S :=
  Finset.orderEmbOfFin_mem S rfl _

theorem mkScratchFromFinset_injective {D P k : ℕ} (S : Finset (Fin D))
    (hCard : P * mulWidth k ≤ S.card) {p₁ p₂ : Fin P} {q₁ q₂ : Fin (mulWidth k)}
    (h : mkScratchFromFinset S hCard p₁ q₁ = mkScratchFromFinset S hCard p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hfin := (S.orderEmbOfFin rfl).injective h
  have hval : p₁.1 * mulWidth k + q₁.1 = p₂.1 * mulWidth k + q₂.1 := congr_arg Fin.val hfin
  have hp : p₁.1 = p₂.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (p₁.1 + 1) * mulWidth k ≤ p₂.1 * mulWidth k :=
        Nat.mul_le_mul_right (mulWidth k) hlt
      have hmul : (p₁.1 + 1) * mulWidth k = p₁.1 * mulWidth k + mulWidth k := by ring
      omega
    · have hle : (p₂.1 + 1) * mulWidth k ≤ p₁.1 * mulWidth k :=
        Nat.mul_le_mul_right (mulWidth k) hgt
      have hmul : (p₂.1 + 1) * mulWidth k = p₂.1 * mulWidth k + mulWidth k := by ring
      omega
  have hq : q₁.1 = q₂.1 := by rw [hp] at hval; omega
  exact ⟨Fin.ext hp, Fin.ext hq⟩

/-- Convenience criterion establishing `ParallelMulValid` when all data coordinates (`dst`,
`srcA`, `srcB`, and support of `linCoeff`) lie outside a scratch finset `S` of size at least
`P * mulWidth k`, and scratch slots are allocated via `mkScratchFromFinset S`. -/
theorem parallelMulValid_of_scratchSet {D P k : ℕ} (S : Finset (Fin D))
    (hCard : P * mulWidth k ≤ S.card)
    {tasks : Fin P → ParallelMulTask D k}
    (hdst_inj : Function.Injective (fun p ↦ (tasks p).dst))
    (hdst_not_mem : ∀ p, (tasks p).dst ∉ S)
    (hsrcA_not_mem : ∀ p, (tasks p).srcA ∉ S)
    (hsrcB_not_mem : ∀ p, (tasks p).srcB ∉ S)
    (hlin : ∀ p (j : Fin D), j ∈ S → (tasks p).linCoeff j = 0)
    (hscratch : ∀ p q, (tasks p).scratch q = mkScratchFromFinset S hCard p q) :
    ParallelMulValid tasks := by
  refine ⟨hdst_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ q₁ q₂ h
    rw [hscratch p₁ q₁, hscratch p₂ q₂] at h
    exact mkScratchFromFinset_injective S hCard h
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    exact hdst_not_mem p₁ (h ▸ mkScratchFromFinset_mem S hCard p₂ q)
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    exact hsrcA_not_mem p₁ (h ▸ mkScratchFromFinset_mem S hCard p₂ q)
  · intro p₁ p₂ q h
    rw [hscratch p₂ q] at h
    exact hsrcB_not_mem p₁ (h ▸ mkScratchFromFinset_mem S hCard p₂ q)
  · intro p₁ p₂ q
    rw [hscratch p₂ q]
    exact hlin p₁ _ (mkScratchFromFinset_mem S hCard p₂ q)

end Papers.arxiv_2502_11467

end
