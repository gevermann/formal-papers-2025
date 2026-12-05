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

public import Papers.arxiv_2502_11467.MonomialApprox
public import Papers.arxiv_2502_11467.ParallelMulStage

/-!
# Column-Wise Monomial Transformer Network (Proposition 1)

This module formalizes Section 4 Proposition 1 (`\label{prop0}`) and Sections 5.2–5.3 of
`arXiv:2502.11467v1` (*Approximation of Permutation Invariant Polynomials by Transformers:
Efficient Construction in Column-Size* by Naoki Takeshita and Masaaki Imaizumi) in Lean with
standard Lean axioms.

Given dimensions $d, s, N, L \ge 1$ and width $D \ge 12 s d^s N$, we construct a pure-feed-forward,
single-head Transformer network $\mathrm{TF}_0$ of width $D$, depth at most $(s - 1)(L + 1)$, and
bounded hidden dimensions ($r \le D$, $m \le D$) that maps the zero vector to zero, leaves all
coordinates outside the allocated monomial rows at zero for every padded input vector, and
simultaneously computes $\tilde{\psi}_{N, L}(\boldsymbol{x}; \boldsymbol{p})$ at distinct output
coordinates for all non-zero multi-indices $1 \le |\boldsymbol{p}| \le s$ with uniform error at
most $(|\boldsymbol{p}| - 1) N^{-L}$ on $[0, 1]^d$.

## Main declarations

- `exists_monomial_transformerNetwork` (Proposition 1, general width $D \ge 12 s d^s N$)
- `exists_monomial_transformerNetwork_width_eq` (Proposition 1, exact width $D = 12 s d^s N$)

## Source correspondence

- Section 4 (`\label{sec3}`), Proposition 1 (`\label{prop0}`), lines 377–390 of `main.tex`.
- Sections 5.2–5.3 (`\label{sec4.2}`, `\label{sec4.3}`), lines 530–578 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Transparent Parallel Multiplication Stage -/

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
    dsimp only [initInputRow]; split_ifs <;> ring
  rw [hsplit]; simp [taskCopyInput, copyInput]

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
    dsimp only [transInputRow]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
    split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl (fun q' _ ↦ by simp)

private theorem sum_unit_mul {D : ℕ} (r : Fin D) (u : Fin D → ℝ) :
    (∑ j : Fin D, (if j = r then (1 : ℝ) else 0) * u j) = u r := by
  trans (∑ j : Fin D, if j = r then u j else 0)
  · exact Finset.sum_congr rfl (fun j _ ↦ by split_ifs <;> ring)
  · simp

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

private def monoSingleStepFF (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * (mulWidth k + 2)
  W1 := fun h j ↦
    match eSingle P k h with
    | (p, Sum.inl q) => initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
    | (p, Sum.inr s) => if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j
  W2 := fun i h ↦
    match eSingle P k h with
    | (p, Sum.inl q) =>
        let ci := mulIdxEquiv k q
        if i = (tasks p).dst then (tasks p).outScale * outWeight ci.1 * approxSqReadout k 1 ci.2
        else 0
    | (p, Sum.inr s) => if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0
  b1 := fun h ↦
    match eSingle P k h with
    | (_, Sum.inl q) => sqBias k (mulIdxEquiv k q).2
    | (_, Sum.inr _) => 0
  b2 := 0

private def monoInitStepFF (k : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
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

private def monoTransStepFF (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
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

private def monoFinalStepFF (k t : ℕ) {D P : ℕ} (tasks : Fin P → ParallelMulTask D k) :
    FeedForwardLayer D where
  r := P * (2 * mulWidth k + 2)
  W1 := fun h j ↦
    match eFinal P k h with
    | (p, Sum.inl (Sum.inl q)) => if j = (tasks p).scratch q then 1 else 0
    | (p, Sum.inl (Sum.inr q)) =>
        let ci := mulIdxEquiv k q
        transInputRow (tasks p) t ci.1 ci.2 j
    | (p, Sum.inr s) => if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j
  W2 := fun i h ↦
    match eFinal P k h with
    | (p, Sum.inl (Sum.inl q)) => if i = (tasks p).scratch q then -1 else 0
    | (p, Sum.inl (Sum.inr q)) =>
        let ci := mulIdxEquiv k q
        if i = (tasks p).dst then
          (tasks p).outScale * outWeight ci.1 * approxSqReadout k (t + 1) ci.2
        else 0
    | (p, Sum.inr s) => if i = (tasks p).dst then (if s = 0 then 1 else -1) else 0
  b1 := fun h ↦
    match eFinal P k h with
    | (_, Sum.inl (Sum.inl _)) => 0
    | (_, Sum.inl (Sum.inr q)) => sqBias k (mulIdxEquiv k q).2
    | (_, Sum.inr _) => 0
  b2 := 0

private def monoTransBlocks (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) : ℕ → List (TransformerBlock D)
  | 0 => []
  | m + 1 =>
      monoTransBlocks k tasks m ++ [TransformerBlock.ofFF (monoTransStepFF k (m + 1) tasks)]

private def monoMulStage (N L : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) : TransformerNetwork D :=
  match L with
  | 0 => ⟨[]⟩
  | 1 => ⟨[TransformerBlock.ofFF (monoSingleStepFF (Nat.log 2 N) tasks)]⟩
  | M + 2 =>
      ⟨[TransformerBlock.ofFF (monoInitStepFF (Nat.log 2 N) tasks)] ++
        monoTransBlocks (Nat.log 2 N) tasks M ++
        [TransformerBlock.ofFF (monoFinalStepFF (Nat.log 2 N) (M + 1) tasks)]⟩

private theorem monoTransBlocks_length (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (M : ℕ) :
    (monoTransBlocks k tasks M).length = M := by
  induction M with
  | zero => rfl
  | succ m ih => simp [monoTransBlocks, ih]

private theorem monoTransBlocks_mem (k : ℕ) {D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (M : ℕ) {tb : TransformerBlock D}
    (htb : tb ∈ monoTransBlocks k tasks M) :
    ∃ t : ℕ, tb = TransformerBlock.ofFF (monoTransStepFF k (t + 1) tasks) := by
  induction M with
  | zero => simp [monoTransBlocks] at htb
  | succ m ih =>
    simp only [monoTransBlocks, List.mem_append, List.mem_singleton] at htb
    rcases htb with htb | rfl
    · exact ih htb
    · exact ⟨m, rfl⟩

private theorem monoMulStage_depth {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (monoMulStage N L tasks).depth = L := by
  match L with
  | 0 | 1 => simp [monoMulStage, TransformerNetwork.depth_def]
  | M + 2 => simp [monoMulStage, TransformerNetwork.depth_def, monoTransBlocks_length]

private theorem monoMulStage_isPureFF {N L D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (monoMulStage N L tasks).IsPureFF := by
  rw [TransformerNetwork.isPureFF_def]
  intro tb htb
  match L with
  | 0 => simp [monoMulStage] at htb
  | 1 =>
    simp only [monoMulStage, List.mem_singleton] at htb
    rw [htb, TransformerBlock.ofFF_attn]
  | M + 2 =>
    simp only [monoMulStage, List.mem_append, List.mem_singleton] at htb
    rcases htb with (rfl | hmid) | rfl
    · exact TransformerBlock.ofFF_attn _
    · obtain ⟨t, rfl⟩ := monoTransBlocks_mem _ tasks M hmid
      exact TransformerBlock.ofFF_attn _
    · exact TransformerBlock.ofFF_attn _

private theorem monoMulStage_hasBoundedHiddenDim {N L D P : ℕ} (hN : 0 < N)
    (hCap : 12 * P * N ≤ D) (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) :
    (monoMulStage N L tasks).HasBoundedHiddenDim := by
  have h12 : 2 * mulWidth (Nat.log 2 N) + 2 ≤ 12 * N := two_mul_mulWidth_add_two_le hN
  have hP12 : P * (2 * mulWidth (Nat.log 2 N) + 2) ≤ D := by
    have hmul := Nat.mul_le_mul_left P h12
    have hcomm : P * (12 * N) = 12 * P * N := by ring
    omega
  rw [TransformerNetwork.hasBoundedHiddenDim_def]
  intro tb htb
  match L with
  | 0 => simp [monoMulStage] at htb
  | 1 =>
    simp only [monoMulStage, List.mem_singleton] at htb
    rw [htb, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
    exact ⟨le_trans (Nat.mul_le_mul_left P (by omega)) hP12, AttentionLayer.id_m_le D⟩
  | M + 2 =>
    simp only [monoMulStage, List.mem_append, List.mem_singleton] at htb
    rcases htb with (rfl | hmid) | rfl
    · rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
      exact ⟨le_trans (Nat.mul_le_mul_left P (by omega)) hP12, AttentionLayer.id_m_le D⟩
    · obtain ⟨t, rfl⟩ := monoTransBlocks_mem _ tasks M hmid
      rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
      exact ⟨le_trans (Nat.mul_le_mul_left P (by omega)) hP12, AttentionLayer.id_m_le D⟩
    · rw [TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
      exact ⟨hP12, AttentionLayer.id_m_le D⟩

private theorem sum_lin_terms {D : ℕ} (c u : Fin D → ℝ) :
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
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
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
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hinner]
  congr 1
  trans (∑ c : Fin 3, outWeight c * approxSq (L * k) (taskCopyInput T v c))
  · refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    have hc : 0 ≤ taskCopyInput T v c ∧ taskCopyInput T v c ≤ 1 :=
      copyInput_mem_Icc c hA.1 hA.2 hB.1 hB.2
    rw [sum_approxSqReadout_mul_sqState k L hL hc.1 hc.2]
  · exact sum_outWeight_approxSq N L (T.scaleA * v T.srcA) (T.scaleB * v T.srcB)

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
  refine congrArg (· + ff.b2 i) (congrArg (v i + ·) (Finset.sum_congr rfl (fun x _ ↦ ?_)))
  have hinner : (∑ j : Fin D, ff.W1 (e.symm x) j * v j) = ∑ j : Fin D, W1' x j * v j :=
    Finset.sum_congr rfl (fun j _ ↦ by rw [hW1 x j])
  rw [hW2 i x, hb1 x, hinner]

private theorem monoSingleStepFF_evalCol {k D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (v : Fin D → ℝ) (i : Fin D) :
    (monoSingleStepFF k tasks).evalCol v i =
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
  rw [ff_evalCol_eq_sum_equiv' (monoSingleStepFF k tasks) (eSingle P k) rfl
    (fun ps j ↦ match ps.2 with
      | Sum.inl q => initInputRow (tasks ps.1) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
      | Sum.inr s => if s = 0 then (tasks ps.1).linCoeff j else -(tasks ps.1).linCoeff j)
    (fun i' ps ↦ match ps.2 with
      | Sum.inl q =>
          if i' = (tasks ps.1).dst then
            (tasks ps.1).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k 1 (mulIdxEquiv k q).2
          else 0
      | Sum.inr s => if i' = (tasks ps.1).dst then (if s = 0 then 1 else -1) else 0)
    (fun ps ↦ match ps.2 with | Sum.inl q => sqBias k (mulIdxEquiv k q).2 | Sum.inr _ => 0)
    (fun ps j ↦ by
      dsimp only [monoSingleStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [monoSingleStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [monoSingleStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | s⟩ <;> rfl)]
  change v i + ∑ x : Fin P × (Fin (mulWidth k) ⊕ Fin 2), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem monoInitStepFF_evalCol {k D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (v : Fin D → ℝ) (i : Fin D) :
    (monoInitStepFF k tasks).evalCol v i =
      v i + ∑ p : Fin P, ∑ q : Fin (mulWidth k),
        (if i = (tasks p).scratch q then (1 : ℝ) else 0) *
          relu ((∑ j : Fin D,
            initInputRow (tasks p) (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j * v j) +
            sqBias k (mulIdxEquiv k q).2) := by
  rw [ff_evalCol_eq_sum_equiv' (monoInitStepFF k tasks) (eInit P k) rfl
    (fun pq j ↦ initInputRow (tasks pq.1) (mulIdxEquiv k pq.2).1 (mulIdxEquiv k pq.2).2 j)
    (fun i' pq ↦ if i' = (tasks pq.1).scratch pq.2 then (1 : ℝ) else 0)
    (fun pq ↦ sqBias k (mulIdxEquiv k pq.2).2)
    (fun pq j ↦ by dsimp only [monoInitStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])
    (fun i' pq ↦ by dsimp only [monoInitStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])
    (fun pq ↦ by dsimp only [monoInitStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply])]
  change v i + ∑ x : Fin P × Fin (mulWidth k), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem monoTransStepFF_evalCol {k t D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (u : Fin D → ℝ) (i : Fin D) :
    (monoTransStepFF k t tasks).evalCol u i =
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
  rw [ff_evalCol_eq_sum_equiv' (monoTransStepFF k t tasks) (eTrans P k) rfl
    (fun ps j ↦ match ps.2 with
      | Sum.inl q => if j = (tasks ps.1).scratch q then (1 : ℝ) else 0
      | Sum.inr q => transInputRow (tasks ps.1) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j)
    (fun i' ps ↦ match ps.2 with
      | Sum.inl q => if i' = (tasks ps.1).scratch q then (-1 : ℝ) else 0
      | Sum.inr q => if i' = (tasks ps.1).scratch q then 1 else 0)
    (fun ps ↦ match ps.2 with | Sum.inl _ => 0 | Sum.inr q => sqBias k (mulIdxEquiv k q).2)
    (fun ps j ↦ by
      dsimp only [monoTransStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [monoTransStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [monoTransStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, q | q⟩ <;> rfl)]
  change u i + ∑ x : Fin P × (Fin (mulWidth k) ⊕ Fin (mulWidth k)), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem monoFinalStepFF_evalCol {k t D P : ℕ}
    (tasks : Fin P → ParallelMulTask D k) (u : Fin D → ℝ) (i : Fin D) :
    (monoFinalStepFF k t tasks).evalCol u i =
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
  rw [ff_evalCol_eq_sum_equiv' (monoFinalStepFF k t tasks) (eFinal P k) rfl
    (fun ps j ↦ match ps.2 with
      | Sum.inl (Sum.inl q) => if j = (tasks ps.1).scratch q then (1 : ℝ) else 0
      | Sum.inl (Sum.inr q) =>
          transInputRow (tasks ps.1) t (mulIdxEquiv k q).1 (mulIdxEquiv k q).2 j
      | Sum.inr s => if s = 0 then (tasks ps.1).linCoeff j else -(tasks ps.1).linCoeff j)
    (fun i' ps ↦ match ps.2 with
      | Sum.inl (Sum.inl q) => if i' = (tasks ps.1).scratch q then (-1 : ℝ) else 0
      | Sum.inl (Sum.inr q) =>
          if i' = (tasks ps.1).dst then
            (tasks ps.1).outScale * outWeight (mulIdxEquiv k q).1 *
              approxSqReadout k (t + 1) (mulIdxEquiv k q).2
          else 0
      | Sum.inr s => if i' = (tasks ps.1).dst then (if s = 0 then 1 else -1) else 0)
    (fun ps ↦ match ps.2 with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr q) => sqBias k (mulIdxEquiv k q).2
      | Sum.inr _ => 0)
    (fun ps j ↦ by
      dsimp only [monoFinalStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)
    (fun i' ps ↦ by
      dsimp only [monoFinalStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)
    (fun ps ↦ by
      dsimp only [monoFinalStepFF]; rw [Fin.cast_refl, id_eq, Equiv.apply_symm_apply]
      rcases ps with ⟨p, ⟨q | q⟩ | s⟩ <;> rfl)]
  change u i + ∑ x : Fin P × ((Fin (mulWidth k) ⊕ Fin (mulWidth k)) ⊕ Fin 2), _ + 0 = _
  rw [add_zero, Fintype.sum_prod_type]

private theorem monoSingleStepFF_evalCol_nonData {N D P : ℕ}
    (tasks : Fin P → ParallelMulTask D (Nat.log 2 N)) (v : Fin D → ℝ) {i : Fin D}
    (hi : ∀ p, i ≠ (tasks p).dst ∨ ((tasks p).outScale = 0 ∧ (tasks p).linCoeff = 0)) :
    (monoSingleStepFF (Nat.log 2 N) tasks).evalCol v i = v i := by
  rw [monoSingleStepFF_evalCol, Finset.sum_eq_zero (fun p _ ↦ ?_), add_zero]
  rw [Fintype.sum_sum_type]
  rcases hi p with hne | ⟨hout, hlin⟩
  · simp [hne]
  · simp [hout, hlin]

private theorem monoSingleStepFF_evalCol_dst {N D P : ℕ}
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ}
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (monoSingleStepFF (Nat.log 2 N) tasks).evalCol v (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N 1 ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  let k := Nat.log 2 N
  have hv := (parallelMulValid_def tasks).mp hValid
  rw [monoSingleStepFF_evalCol, Finset.sum_eq_single p]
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
      trans ∑ q : Fin (mulWidth k),
          (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
            approxSqReadout k 1 (mulIdxEquiv k q).2 *
            sqState k 1 (taskCopyInput (tasks p) v (mulIdxEquiv k q).1)
              (mulIdxEquiv k q).2
      · refine Finset.sum_congr rfl (fun q _ ↦ ?_)
        rw [sum_initInputRow]
        have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
            taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
          copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
        congr 1; exact relu_sqInitScale_eq_sqState_one k hc.1 (mulIdxEquiv k q).2
      · exact sum_readout_mul_sqState (L := 1) le_rfl (tasks p) v (hA p) (hB p)
    have hlin :
        (∑ s : Fin 2,
          (if s = 0 then (1 : ℝ) else -1) *
            relu ((∑ j : Fin D,
              (if s = 0 then (tasks p).linCoeff j else -(tasks p).linCoeff j) * v j) + 0)) =
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
      simpa only [add_zero] using sum_lin_terms (tasks p).linCoeff v
    rw [hmul, hlin, add_assoc]
  · intro p' _ hne
    have hdne : (tasks p).dst ≠ (tasks p').dst := fun h ↦ hne (hv.1 h).symm
    rw [Fintype.sum_sum_type]; simp [hdne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private def IsMulNonnegState {D P k : ℕ} (tasks : Fin P → ParallelMulTask D k)
    (v u : Fin D → ℝ) : Prop :=
  (∀ i : Fin D, (∀ p q, i ≠ (tasks p).scratch q) → u i = v i) ∧
  (∀ p q, 0 ≤ u ((tasks p).scratch q))

private theorem monoInitStepFF_nonnegState {D P k : ℕ}
    (tasks : Fin P → ParallelMulTask D k)
    {v : Fin D → ℝ} (hScratch : ∀ p q, v ((tasks p).scratch q) = 0) :
    IsMulNonnegState tasks v ((monoInitStepFF k tasks).evalCol v) := by
  constructor
  · intro i hi
    rw [monoInitStepFF_evalCol,
      Finset.sum_eq_zero (fun p _ ↦ Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q])), add_zero]
  · intro p q
    rw [monoInitStepFF_evalCol, hScratch p q, zero_add]
    exact Finset.sum_nonneg (fun p' _ ↦ Finset.sum_nonneg (fun q' _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (relu_nonneg _)))

private theorem monoTransStepFF_nonnegState {D P k t : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulNonnegState tasks v u) :
    IsMulNonnegState tasks v ((monoTransStepFF k t tasks).evalCol u) := by
  have hv := (parallelMulValid_def tasks).mp hValid
  constructor
  · intro i hi
    rw [monoTransStepFF_evalCol, Finset.sum_eq_zero (fun p _ ↦ ?_), add_zero, hu.1 i hi]
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q]),
      Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q]), add_zero]
  · intro p q
    rw [monoTransStepFF_evalCol, Finset.sum_eq_single p]
    · rw [Fintype.sum_sum_type]
      have hcancel :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p).scratch q' then (-1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                (if j = (tasks p).scratch q' then (1 : ℝ) else 0) * u j) + 0)) =
          -u ((tasks p).scratch q) := by
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, add_zero, sum_unit_mul, relu_of_nonneg (hu.2 p q)]; ring
        · intro q' _ hqne
          simp [show (tasks p).scratch q ≠ (tasks p).scratch q' from
            fun h ↦ hqne (hv.2.1 p p q q' h).2.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
      have hnext :
          0 ≤ ∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p).scratch q' then (1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                transInputRow (tasks p) t (mulIdxEquiv k q').1 (mulIdxEquiv k q').2 j * u j) +
                sqBias k (mulIdxEquiv k q').2) :=
        Finset.sum_nonneg (fun q' _ ↦ mul_nonneg (by split_ifs <;> norm_num) (relu_nonneg _))
      linarith
    · intro p' _ hpne
      have hne : ∀ q', (tasks p).scratch q ≠ (tasks p').scratch q' :=
        fun q' h ↦ hpne (hv.2.1 p p' q q' h).1.symm
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun q' _ ↦ by simp [hne q']),
        Finset.sum_eq_zero (fun q' _ ↦ by simp [hne q']), add_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem monoTransBlocks_nonnegState {D P k : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulNonnegState tasks v u) (M : ℕ) :
    IsMulNonnegState tasks v
      ((monoTransBlocks k tasks M).foldl (fun y tb ↦ tb.ff.evalCol y) u) := by
  induction M with
  | zero => exact hu
  | succ m ih =>
    simp only [monoTransBlocks, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    exact monoTransStepFF_nonnegState hValid ih

private theorem monoFinalStepFF_evalCol_nonData {N D P t : ℕ}
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulNonnegState tasks v u)
    (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    {i : Fin D} (hi : ∀ p, i ≠ (tasks p).dst ∨ ((tasks p).outScale = 0 ∧ (tasks p).linCoeff = 0)) :
    (monoFinalStepFF (Nat.log 2 N) t tasks).evalCol u i = v i := by
  let k := Nat.log 2 N
  have hv := (parallelMulValid_def tasks).mp hValid
  rw [monoFinalStepFF_evalCol]
  by_cases hscr : ∃ p q, i = (tasks p).scratch q
  · rcases hscr with ⟨p, q, rfl⟩
    trans u ((tasks p).scratch q) + ∑ p' : Fin P, ∑ q' : Fin (mulWidth k),
        (if (tasks p).scratch q = (tasks p').scratch q' then (-1 : ℝ) else 0) *
          relu ((∑ j : Fin D, (if j = (tasks p').scratch q' then (1 : ℝ) else 0) * u j) + 0)
    · congr 1
      refine Finset.sum_congr rfl (fun p' _ ↦ ?_)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [(hv.2.2.1 p' p q).symm]
      rfl
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, add_zero, sum_unit_mul, hScratch p q, relu_of_nonneg (hu.2 p q)]
          ring
        · intro q' _ hqne
          simp [show (tasks p).scratch q ≠ (tasks p).scratch q' from
            fun h ↦ hqne (hv.2.1 p p q q' h).2.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
      · intro p' _ hpne
        exact Finset.sum_eq_zero (fun q' _ ↦ by
          simp [show (tasks p).scratch q ≠ (tasks p').scratch q' from
            fun h ↦ hpne (hv.2.1 p p' q q' h).1.symm])
      · intro hnot; exact False.elim (hnot (Finset.mem_univ p))
  · push Not at hscr
    rw [Finset.sum_eq_zero (fun p _ ↦ ?_), add_zero, hu.1 i hscr]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases hi p with hne | ⟨hout, hlin⟩
    · simp [hscr p, hne]
    · simp [hscr p, hout, hlin]

private def IsMulStageState {D P k : ℕ} (tasks : Fin P → ParallelMulTask D k)
    (v : Fin D → ℝ) (t : ℕ) (u : Fin D → ℝ) : Prop :=
  (∀ i : Fin D, (∀ p q, i ≠ (tasks p).scratch q) → u i = v i) ∧
  (∀ p q, u ((tasks p).scratch q) =
    sqState k t (taskCopyInput (tasks p) v (mulIdxEquiv k q).1) (mulIdxEquiv k q).2)

private theorem monoInitStepFF_state {D P k : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ} (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1) :
    IsMulStageState tasks v 1 ((monoInitStepFF k tasks).evalCol v) := by
  have hv := (parallelMulValid_def tasks).mp hValid
  constructor
  · intro i hi
    rw [monoInitStepFF_evalCol,
      Finset.sum_eq_zero (fun p _ ↦ Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q])), add_zero]
  · intro p q
    rw [monoInitStepFF_evalCol, hScratch p q, zero_add, Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, one_mul, sum_initInputRow]
        have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
            taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
          copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
        exact relu_sqInitScale_eq_sqState_one k hc.1 (mulIdxEquiv k q).2
      · intro q' _ hqne
        simp [show (tasks p).scratch q ≠ (tasks p).scratch q' from
          fun h ↦ hqne (hv.2.1 p p q q' h).2.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
    · intro p' _ hpne
      exact Finset.sum_eq_zero (fun q' _ ↦ by
        simp [show (tasks p).scratch q ≠ (tasks p').scratch q' from
          fun h ↦ hpne (hv.2.1 p p' q q' h).1.symm])
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem monoTransStepFF_state {D P k t : ℕ} (ht : 1 ≤ t)
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1) :
    IsMulStageState tasks v (t + 1) ((monoTransStepFF k t tasks).evalCol u) := by
  have hv := (parallelMulValid_def tasks).mp hValid
  constructor
  · intro i hi
    rw [monoTransStepFF_evalCol, Finset.sum_eq_zero (fun p _ ↦ ?_), add_zero, hu.1 i hi]
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q]),
      Finset.sum_eq_zero (fun q _ ↦ by simp [hi p q]), add_zero]
  · intro p q
    rw [monoTransStepFF_evalCol, Finset.sum_eq_single p]
    · rw [Fintype.sum_sum_type]
      have hcancel :
          (∑ q' : Fin (mulWidth k),
            (if (tasks p).scratch q = (tasks p).scratch q' then (-1 : ℝ) else 0) *
              relu ((∑ j : Fin D,
                (if j = (tasks p).scratch q' then (1 : ℝ) else 0) * u j) + 0)) =
          -u ((tasks p).scratch q) := by
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, add_zero, sum_unit_mul, hu.2 p q]
          have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
              taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
            copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
          rw [relu_of_nonneg (sqState_nonneg k t hc.1 hc.2 _)]; ring
        · intro q' _ hqne
          simp [show (tasks p).scratch q ≠ (tasks p).scratch q' from
            fun h ↦ hqne (hv.2.1 p p q q' h).2.symm]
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
        · simp only [↓reduceIte, one_mul, sum_transInputRow]
          have hcongr :
              (∑ q' : SqIdx k,
                sqTransW k t (mulIdxEquiv k q).2 q' *
                  u ((tasks p).scratch ((mulIdxEquiv k).symm ((mulIdxEquiv k q).1, q')))) =
              ∑ q' : SqIdx k,
                sqTransW k t (mulIdxEquiv k q).2 q' *
                  sqState k t (taskCopyInput (tasks p) v (mulIdxEquiv k q).1) q' := by
            refine Finset.sum_congr rfl (fun q' _ ↦ ?_)
            rw [hu.2 p ((mulIdxEquiv k).symm ((mulIdxEquiv k q).1, q')), Equiv.apply_symm_apply]
          rw [hcongr]
          have hc : 0 ≤ taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ∧
              taskCopyInput (tasks p) v (mulIdxEquiv k q).1 ≤ 1 :=
            copyInput_mem_Icc (mulIdxEquiv k q).1 (hA p).1 (hA p).2 (hB p).1 (hB p).2
          exact relu_sum_sqTransW_eq_sqState_succ k t ht hc.1 hc.2 (mulIdxEquiv k q).2
        · intro q' _ hqne
          simp [show (tasks p).scratch q ≠ (tasks p).scratch q' from
            fun h ↦ hqne (hv.2.1 p p q q' h).2.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ q))
      rw [hcancel, hnext]; ring
    · intro p' _ hpne
      have hne : ∀ q', (tasks p).scratch q ≠ (tasks p').scratch q' :=
        fun q' h ↦ hpne (hv.2.1 p p' q q' h).1.symm
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun q' _ ↦ by simp [hne q']),
        Finset.sum_eq_zero (fun q' _ ↦ by simp [hne q']), add_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem monoTransBlocks_state {D P k : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v 1 u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (M : ℕ) :
    IsMulStageState tasks v (M + 1)
      ((monoTransBlocks k tasks M).foldl (fun y tb ↦ tb.ff.evalCol y) u) := by
  induction M with
  | zero => exact hu
  | succ m ih =>
    simp only [monoTransBlocks, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    exact monoTransStepFF_state (Nat.succ_pos m) hValid ih hA hB

private theorem lin_sum_eq_of_state {D P k t : ℕ}
    {tasks : Fin P → ParallelMulTask D k} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u) (p : Fin P) :
    (∑ j : Fin D, (tasks p).linCoeff j * u j) = ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  have hv := (parallelMulValid_def tasks).mp hValid
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  by_cases hscr : ∃ p' q', j = (tasks p').scratch q'
  · rcases hscr with ⟨p', q', rfl⟩
    rw [hv.2.2.2.2.2 p p' q', zero_mul, zero_mul]
  · push Not at hscr
    rw [hu.1 j hscr]

private theorem monoFinalStepFF_evalCol_dst {N D P t : ℕ} (ht : 1 ≤ t)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v u : Fin D → ℝ} (hu : IsMulStageState tasks v t u)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (monoFinalStepFF (Nat.log 2 N) t tasks).evalCol u (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N (t + 1) ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  let k := Nat.log 2 N
  have hv := (parallelMulValid_def tasks).mp hValid
  have hudst : u (tasks p).dst = v (tasks p).dst :=
    hu.1 (tasks p).dst (fun p' q' ↦ hv.2.2.1 p p' q')
  rw [monoFinalStepFF_evalCol, hudst, Finset.sum_eq_single p]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hcancel0 :
        (∑ q : Fin (mulWidth k),
          (if (tasks p).dst = (tasks p).scratch q then (-1 : ℝ) else 0) *
            relu ((∑ j : Fin D,
              (if j = (tasks p).scratch q then (1 : ℝ) else 0) * u j) + 0)) = 0 :=
      Finset.sum_eq_zero (fun q _ ↦ by simp [hv.2.2.1 p p q])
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
      trans ∑ q : Fin (mulWidth k),
          (tasks p).outScale * outWeight (mulIdxEquiv k q).1 *
            approxSqReadout k (t + 1) (mulIdxEquiv k q).2 *
            sqState k (t + 1) (taskCopyInput (tasks p) v (mulIdxEquiv k q).1)
              (mulIdxEquiv k q).2
      · refine Finset.sum_congr rfl (fun q _ ↦ ?_)
        simp only [↓reduceIte]; rw [sum_transInputRow]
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
        congr 1; exact relu_sum_sqTransW_eq_sqState_succ k t ht hc.1 hc.2 (mulIdxEquiv k q).2
      · exact sum_readout_mul_sqState (L := t + 1) (Nat.succ_pos t) (tasks p) v (hA p) (hB p)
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
    have hdne : (tasks p).dst ≠ (tasks p').dst := fun h ↦ hpne (hv.1 h).symm
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [hdne, hv.2.2.1 p p']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ p))

private theorem monoMulStage_evalCol_dst {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ} (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    (hA : ∀ p, 0 ≤ (tasks p).scaleA * v (tasks p).srcA ∧
      (tasks p).scaleA * v (tasks p).srcA ≤ 1)
    (hB : ∀ p, 0 ≤ (tasks p).scaleB * v (tasks p).srcB ∧
      (tasks p).scaleB * v (tasks p).srcB ≤ 1)
    (p : Fin P) :
    (monoMulStage N L tasks).evalCol v (tasks p).dst =
      v (tasks p).dst +
        (tasks p).outScale *
          approxMulRaw N L ((tasks p).scaleA * v (tasks p).srcA)
            ((tasks p).scaleB * v (tasks p).srcB) +
        ∑ j : Fin D, (tasks p).linCoeff j * v j := by
  match L with
  | 0 => exact absurd hL (Nat.lt_irrefl 0)
  | 1 =>
    simp only [monoMulStage, TransformerNetwork.evalCol_cons, TransformerNetwork.evalCol_nil,
      TransformerBlock.ofFF_ff]
    exact monoSingleStepFF_evalCol_dst hValid hA hB p
  | M + 2 =>
    rw [TransformerNetwork.evalCol_def]
    simp only [monoMulStage, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    have hinit := monoInitStepFF_state hValid hScratch hA hB
    have hmid := monoTransBlocks_state hValid hinit hA hB M
    exact monoFinalStepFF_evalCol_dst (Nat.succ_pos M) hValid hmid hA hB p

private theorem monoMulStage_evalCol_nonData {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks)
    {v : Fin D → ℝ} (hScratch : ∀ p q, v ((tasks p).scratch q) = 0)
    {i : Fin D} (hi : ∀ p, i ≠ (tasks p).dst ∨ ((tasks p).outScale = 0 ∧ (tasks p).linCoeff = 0)) :
    (monoMulStage N L tasks).evalCol v i = v i := by
  match L with
  | 0 => exact absurd hL (Nat.lt_irrefl 0)
  | 1 =>
    simp only [monoMulStage, TransformerNetwork.evalCol_cons, TransformerNetwork.evalCol_nil,
      TransformerBlock.ofFF_ff]
    exact monoSingleStepFF_evalCol_nonData tasks v hi
  | M + 2 =>
    rw [TransformerNetwork.evalCol_def]
    simp only [monoMulStage, List.foldl_append, List.foldl_cons, List.foldl_nil,
      TransformerBlock.ofFF_ff]
    have hinit := monoInitStepFF_nonnegState tasks hScratch
    have hmid := monoTransBlocks_nonnegState hValid hinit M
    exact monoFinalStepFF_evalCol_nonData hValid hmid hScratch hi

private theorem monoMulStage_evalCol_zero {N L D P : ℕ} (hL : 0 < L)
    {tasks : Fin P → ParallelMulTask D (Nat.log 2 N)} (hValid : ParallelMulValid tasks) :
    (monoMulStage N L tasks).evalCol 0 = 0 := by
  have hScratch : ∀ p q, (0 : Fin D → ℝ) ((tasks p).scratch q) = 0 := fun _ _ ↦ rfl
  have h0 : ∀ p, 0 ≤ (tasks p).scaleA * (0 : Fin D → ℝ) (tasks p).srcA ∧
      (tasks p).scaleA * (0 : Fin D → ℝ) (tasks p).srcA ≤ 1 := fun p ↦ by simp
  have h1 : ∀ p, 0 ≤ (tasks p).scaleB * (0 : Fin D → ℝ) (tasks p).srcB ∧
      (tasks p).scaleB * (0 : Fin D → ℝ) (tasks p).srcB ≤ 1 := fun p ↦ by simp
  ext i
  by_cases hdst : ∃ p, i = (tasks p).dst
  · rcases hdst with ⟨p, rfl⟩
    rw [monoMulStage_evalCol_dst hL hValid hScratch h0 h1 p]; simp
  · push Not at hdst
    exact monoMulStage_evalCol_nonData hL hValid hScratch (fun p ↦ Or.inl (hdst p))

/-! ## List Folding Helpers -/

private theorem approxListProd_cons (N L : ℕ) (a : ℝ) (rest : List ℝ) :
    approxListProd N L (a :: rest) = rest.foldl (approxMul N L) a := by
  induction rest generalizing a with
  | nil => exact approxListProd_singleton N L a
  | cons b tail ih =>
    rw [approxListProd_cons_cons, ih (approxMul N L a b), List.foldl_cons]

private theorem foldl_take_succ {α β : Type*} (f : β → α → β) (a : β) (dflt : α)
    (l : List α) (t : ℕ) (ht : t < l.length) :
    (l.take (t + 1)).foldl f a = f ((l.take t).foldl f a) (l.getD t dflt) := by
  induction l generalizing a t with
  | nil => simp at ht
  | cons b rest ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih (f a b) t (Nat.lt_of_succ_lt_succ ht)

private theorem list_map_getD {α β : Type*} (g : α → β) (l : List α) (t : ℕ) (dflt : α) :
    (l.map g).getD t (g dflt) = g (l.getD t dflt) := by
  induction l generalizing t with
  | nil => cases t <;> rfl
  | cons b rest ih => cases t with | zero => rfl | succ t => exact ih t

private theorem foldl_approxMul_mem_Icc (N L : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u ∧ u ≤ 1) :
    0 ≤ l.foldl (approxMul N L) a ∧ l.foldl (approxMul N L) a ≤ 1 := by
  induction l generalizing a with
  | nil => exact ⟨ha0, ha1⟩
  | cons b rest ih =>
    have hb := hl b List.mem_cons_self
    have hab := approxMul_mem_Icc N L ha0 ha1 hb.1 hb.2
    exact ih hab.1 hab.2 (fun u hu ↦ hl u (List.mem_cons_of_mem b hu))

/-! ## Section 4 Proposition 1 and Sections 5.2–5.3: Monomial Transformer Network -/

/-- There exists a pure-feed-forward single-head Transformer network $\mathrm{TF}_0$ of width
$D \ge 12 s d^s N$, depth at most $(s - 1)(L + 1)$, and bounded hidden dimensions ($r \le D$,
$m \le D$) that maps the zero vector to zero, leaves every coordinate outside the allocated
monomial output rows at zero for any padded input vector, and simultaneously computes
$\tilde{\psi}_{N, L}(\boldsymbol{x}; \boldsymbol{p})$ at distinct output coordinates `rowIdx p`
for all non-zero multi-indices $\boldsymbol{p} \in \mathbb{N}^d$ of degree $1 \le |\boldsymbol{p}|
\le s$, with error at most $(|\boldsymbol{p}| - 1) N^{-L}$ on $[0, 1]^d$. -/
theorem exists_monomial_transformerNetwork {d s N L D : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L)
    (hD : 12 * s * d ^ s * N ≤ D) :
    ∃ (tf₀ : TransformerNetwork D) (rowIdx : (Fin d → ℕ) → Fin D),
      Set.InjOn rowIdx (boundedMultiIndices d s) ∧
      tf₀.width = D ∧
      tf₀.depth ≤ (s - 1) * (L + 1) ∧
      tf₀.IsPureFF ∧
      tf₀.IsSingleHead ∧
      tf₀.HasBoundedHiddenDim ∧
      tf₀.HasAtMostOneAttnLayer ∧
      tf₀.evalCol 0 = 0 ∧
      (∀ (x : Fin d → ℝ) (i : Fin D),
        i ∉ (boundedMultiIndices d s).image rowIdx →
        tf₀.evalCol (padVec D x) i = 0) ∧
      ∀ (x : Fin d → ℝ), VecInUnitCube x →
        ∀ p ∈ boundedMultiIndices d s,
          tf₀.evalCol (padVec D x) (rowIdx p) = approxVecMonomial N L x p ∧
          (0 ≤ tf₀.evalCol (padVec D x) (rowIdx p) ∧
            tf₀.evalCol (padVec D x) (rowIdx p) ≤ 1) ∧
          |tf₀.evalCol (padVec D x) (rowIdx p) - vecMonomial x p| ≤
            ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ := by
  let M : ℕ := (boundedMultiIndices d s).card
  let k : ℕ := Nat.log 2 N
  let dataEnd : ℕ := d + 2 * M
  have hM_le : M ≤ s * d ^ s := card_boundedMultiIndices_le hd s
  have hd_le_sds : d ≤ s * d ^ s := by
    calc d = 1 * d ^ 1 := by ring
      _ ≤ s * d ^ s := Nat.mul_le_mul hs (Nat.pow_le_pow_right hd hs)
  have hmulW : mulWidth k < 6 * N := mulWidth_lt_six_mul hN
  have hFit : dataEnd + M * mulWidth k ≤ D := by
    have h1 : dataEnd ≤ 3 * (s * d ^ s) := by omega
    have h2 : 3 * (s * d ^ s) ≤ 3 * (s * d ^ s) * N := by
      simpa using Nat.mul_le_mul_left (3 * (s * d ^ s)) hN
    have h3 : M * mulWidth k ≤ (s * d ^ s) * (6 * N) :=
      Nat.mul_le_mul hM_le (le_of_lt hmulW)
    have hsum : 3 * (s * d ^ s) * N + (s * d ^ s) * (6 * N) ≤ 12 * s * d ^ s * N := by
      have h9 : 3 * (s * d ^ s) * N + (s * d ^ s) * (6 * N) = 9 * (s * d ^ s * N) := by ring
      have h12 : 12 * s * d ^ s * N = 12 * (s * d ^ s * N) := by ring
      rw [h9, h12]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hM12 : 12 * M * N ≤ D := by
    have : 12 * M * N ≤ 12 * (s * d ^ s) * N :=
      Nat.mul_le_mul_right N (Nat.mul_le_mul_left 12 hM_le)
    have heq : 12 * (s * d ^ s) * N = 12 * s * d ^ s * N := by ring
    omega
  have hMD : M ≤ D := by
    have : M ≤ 12 * M * N := by nlinarith
    omega
  have hdD : d ≤ D := by omega
  have hD_pos : 0 < D := by omega
  let i_dflt : Fin d := ⟨0, hd⟩
  let r_dflt : Fin D := ⟨0, hD_pos⟩
  let e : boundedMultiIndices d s ≃ Fin M := (boundedMultiIndices d s).equivFin
  let rowIdx : (Fin d → ℕ) → Fin D := fun p ↦
    if multiIndexDeg p = 1 then
      ⟨((monomialFactors p).getD 0 i_dflt).1,
        Nat.lt_of_lt_of_le ((monomialFactors p).getD 0 i_dflt).2 hdD⟩
    else if hp : p ∈ boundedMultiIndices d s then
      ⟨d + (e ⟨p, hp⟩).1, by have := (e ⟨p, hp⟩).2; omega⟩
    else r_dflt
  have hInj : Set.InjOn rowIdx (boundedMultiIndices d s) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe] at hp₁ hp₂
    have hval := congr_arg Fin.val hEq
    dsimp only [rowIdx] at hval
    by_cases h1 : multiIndexDeg p₁ = 1 <;> by_cases h2 : multiIndexDeg p₂ = 1
    · simp only [h1, h2, ↓reduceIte] at hval
      obtain ⟨i₁, hi₁, hp₁_eq⟩ := monomialFactors_of_multiIndexDeg_eq_one h1
      obtain ⟨i₂, hi₂, hp₂_eq⟩ := monomialFactors_of_multiIndexDeg_eq_one h2
      rw [hi₁, hi₂] at hval
      have hi12 : i₁ = i₂ := Fin.ext hval
      ext j; rw [hp₁_eq j, hp₂_eq j, hi12]
    · simp only [h1, h2, hp₂, ↓reduceIte, ↓reduceDIte] at hval
      have := ((monomialFactors p₁).getD 0 i_dflt).2; omega
    · simp only [h1, h2, hp₁, ↓reduceIte, ↓reduceDIte] at hval
      have := ((monomialFactors p₂).getD 0 i_dflt).2; omega
    · simp only [h1, h2, hp₁, hp₂, ↓reduceIte, ↓reduceDIte] at hval
      have he_eq : e ⟨p₁, hp₁⟩ = e ⟨p₂, hp₂⟩ := Fin.ext (by omega)
      exact congr_arg Subtype.val (e.injective he_eq)
  have hlt_mem_img : ∀ r : Fin D, r.1 < d → r ∈ (boundedMultiIndices d s).image rowIdx := by
    intro r hr
    let j : Fin d := ⟨r.1, hr⟩
    let bj : Fin d → ℕ := fun m ↦ if m = j then 1 else 0
    have hdeg_bj : multiIndexDeg bj = 1 := by simp [multiIndexDeg_def, bj]
    have hmem_bj : bj ∈ boundedMultiIndices d s := by
      rw [mem_boundedMultiIndices_iff]; exact ⟨by omega, by omega⟩
    obtain ⟨i₀, hi₀, hbj_eq⟩ := monomialFactors_of_multiIndexDeg_eq_one hdeg_bj
    have hij : j = i₀ := by
      have hval := hbj_eq j
      dsimp only [bj] at hval; simp only [↓reduceIte] at hval
      by_contra hne; simp [hne] at hval
    have hrow_bj : rowIdx bj = r := by
      ext; dsimp only [rowIdx]; simp [hdeg_bj, hi₀, ← hij, j]
    exact Finset.mem_image.mpr ⟨bj, hmem_bj, hrow_bj⟩
  have hrow_lt : ∀ p ∈ boundedMultiIndices d s, (rowIdx p).1 < d + M := by
    intro p hp
    dsimp only [rowIdx]
    by_cases h1 : multiIndexDeg p = 1
    · simp only [h1, ↓reduceIte]; have := ((monomialFactors p).getD 0 i_dflt).2; omega
    · simp only [h1, hp, ↓reduceIte, ↓reduceDIte]; have := (e ⟨p, hp⟩).2; omega
  let tasks : ℕ → Fin M → ParallelMulTask D k := fun t pIdx ↦
    let p := (e.symm pIdx).1
    if t + 1 < multiIndexDeg p then
      let dst : Fin D := ⟨d + pIdx.1, by have := pIdx.2; omega⟩
      { srcA :=
          if t = 0 then
            ⟨((monomialFactors p).getD 0 i_dflt).1,
              Nat.lt_of_lt_of_le ((monomialFactors p).getD 0 i_dflt).2 hdD⟩
          else dst
        srcB :=
          ⟨((monomialFactors p).getD (t + 1) i_dflt).1,
            Nat.lt_of_lt_of_le ((monomialFactors p).getD (t + 1) i_dflt).2 hdD⟩
        scaleA := 1, scaleB := 1, outScale := 1, dst := dst
        linCoeff := fun j ↦ if j = dst then -1 else 0
        scratch := mkContiguousScratch dataEnd hFit pIdx }
    else
      { srcA := r_dflt, srcB := r_dflt, scaleA := 0, scaleB := 0, outScale := 0
        dst := ⟨d + M + pIdx.1, by have := pIdx.2; omega⟩
        linCoeff := 0, scratch := mkContiguousScratch dataEnd hFit pIdx }
  have hValid : ∀ t : ℕ, ParallelMulValid (tasks t) := by
    intro t
    refine parallelMulValid_of_dataEnd hFit ?_ ?_ ?_ ?_ ?_ (fun pIdx q ↦ ?_)
    · intro p₁ p₂ hEq
      have hval := congr_arg Fin.val hEq
      dsimp only [tasks] at hval
      by_cases h1 : t + 1 < multiIndexDeg (e.symm p₁).1 <;>
        by_cases h2 : t + 1 < multiIndexDeg (e.symm p₂).1
      · simp only [h1, h2, ↓reduceIte] at hval; exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceIte] at hval; have := p₂.2; omega
      · simp only [h1, h2, ↓reduceIte] at hval; have := p₁.2; omega
      · simp only [h1, h2, ↓reduceIte] at hval; exact Fin.ext (by omega)
    · intro pIdx
      dsimp only [tasks]
      by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1 <;>
        · simp only [hlt, ↓reduceIte, dataEnd]; have := pIdx.2; omega
    · intro pIdx
      dsimp only [tasks]
      by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1
      · by_cases ht0 : t = 0
        · simp only [hlt, ↓reduceIte]
          simp only [ht0, ↓reduceIte, dataEnd]
          have := ((monomialFactors (e.symm pIdx).1).getD 0 i_dflt).2; omega
        · simp only [hlt, ht0, ↓reduceIte, dataEnd]; have := pIdx.2; omega
      · simp only [hlt, ↓reduceIte, dataEnd, r_dflt]; omega
    · intro pIdx
      dsimp only [tasks]
      by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1
      · simp only [hlt, ↓reduceIte, dataEnd]
        have := ((monomialFactors (e.symm pIdx).1).getD (t + 1) i_dflt).2; omega
      · simp only [hlt, ↓reduceIte, dataEnd, r_dflt]; omega
    · intro pIdx j hj
      dsimp only [tasks]
      by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1
      · simp only [hlt, ↓reduceIte]
        have hne : j ≠ ⟨d + pIdx.1, by have := pIdx.2; omega⟩ := by
          intro h; rw [h] at hj; simp only [dataEnd] at hj; have := pIdx.2; omega
        simp [hne]
      · simp only [hlt, ↓reduceIte]; rfl
    · dsimp only [tasks]
      by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1 <;> simp [hlt]
  have hScr_not_img : ∀ t pIdx q,
      (tasks t pIdx).scratch q ∉ (boundedMultiIndices d s).image rowIdx := by
    intro t pIdx q hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hrow⟩
    have hlt := hrow_lt p hp
    have hge : dataEnd ≤ ((tasks t pIdx).scratch q).1 := by
      have hseq : (tasks t pIdx).scratch q = mkContiguousScratch dataEnd hFit pIdx q := by
        dsimp only [tasks]; split_ifs <;> rfl
      rw [hseq]
      exact dataEnd_le_mkContiguousScratch dataEnd hFit pIdx q
    rw [hrow] at hlt; simp only [dataEnd] at hge; omega
  let stageNet : ℕ → TransformerNetwork D := fun t ↦
    (monoMulStage N L (tasks t)).comp (inPlaceReluStageTF (fun pIdx ↦ (tasks t pIdx).dst))
  let iterNet : ℕ → TransformerNetwork D :=
    Nat.rec ⟨[]⟩ (fun t tf ↦ tf.comp (stageNet t))
  have hPure : ∀ t : ℕ, (iterNet t).IsPureFF := by
    intro t; induction t with
    | zero => rw [TransformerNetwork.isPureFF_def]; intro _ h; simp [iterNet] at h
    | succ t ih =>
      exact ih.comp ((monoMulStage_isPureFF (tasks t)).comp (inPlaceReluStageTF_isPureFF _))
  have hDim : ∀ t : ℕ, (iterNet t).HasBoundedHiddenDim := by
    intro t; induction t with
    | zero => rw [TransformerNetwork.hasBoundedHiddenDim_def]; intro _ h; simp [iterNet] at h
    | succ t ih =>
      exact ih.comp ((monoMulStage_hasBoundedHiddenDim hN hM12 (tasks t)).comp
        (inPlaceReluStageTF_hasBoundedHiddenDim _ hMD))
  have hDepth : ∀ t : ℕ, (iterNet t).depth = t * (L + 1) := by
    intro t; induction t with
    | zero => simp [iterNet, TransformerNetwork.depth_def]
    | succ t ih =>
      change ((iterNet t).comp (stageNet t)).depth = (t + 1) * (L + 1)
      rw [TransformerNetwork.comp_depth, ih]
      dsimp only [stageNet]
      rw [TransformerNetwork.comp_depth, monoMulStage_depth, inPlaceReluStageTF_depth]; ring
  have hZero : ∀ t : ℕ, (iterNet t).evalCol 0 = 0 := by
    intro t; induction t with
    | zero => exact TransformerNetwork.evalCol_nil 0
    | succ t ih =>
      change ((iterNet t).comp (stageNet t)).evalCol 0 = 0
      rw [TransformerNetwork.comp_evalCol, ih]
      dsimp only [stageNet]
      rw [TransformerNetwork.comp_evalCol, monoMulStage_evalCol_zero hL (hValid t),
        inPlaceReluStageTF_evalCol_zero]
  have hNonImg : ∀ (x : Fin d → ℝ) (t : ℕ) (i : Fin D),
      i ∉ (boundedMultiIndices d s).image rowIdx →
      (iterNet t).evalCol (padVec D x) i = 0 := by
    intro x t; induction t with
    | zero =>
      intro i hi
      have hge : d ≤ i.1 := by
        by_contra hlt; exact hi (hlt_mem_img i (Nat.not_le.mp hlt))
      rw [show (iterNet 0).evalCol (padVec D x) = padVec D x from
        TransformerNetwork.evalCol_nil _, padVec_apply_ge D x i hge]
    | succ t ih =>
      intro i hi
      have hScr : ∀ pIdx q, (iterNet t).evalCol (padVec D x) ((tasks t pIdx).scratch q) = 0 :=
        fun pIdx q ↦ ih _ (hScr_not_img t pIdx q)
      have hNonData : ∀ pIdx : Fin M,
          i ≠ (tasks t pIdx).dst ∨ ((tasks t pIdx).outScale = 0 ∧ (tasks t pIdx).linCoeff = 0) := by
        intro pIdx
        by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1
        · left; intro heq; apply hi
          have hmem_p : (e.symm pIdx).1 ∈ boundedMultiIndices d s := (e.symm pIdx).2
          have hne1 : multiIndexDeg (e.symm pIdx).1 ≠ 1 := by omega
          have hrow_eq : rowIdx (e.symm pIdx).1 = (tasks t pIdx).dst := by
            ext; dsimp only [rowIdx, tasks]
            simp only [hlt, hne1, hmem_p, ↓reduceIte, ↓reduceDIte]; simp
          exact Finset.mem_image.mpr ⟨(e.symm pIdx).1, hmem_p, hrow_eq.trans heq.symm⟩
        · right; dsimp only [tasks]; simp [hlt]
      change ((iterNet t).comp (stageNet t)).evalCol (padVec D x) i = 0
      rw [TransformerNetwork.comp_evalCol]; dsimp only [stageNet]
      rw [TransformerNetwork.comp_evalCol]
      by_cases hdst : ∃ pIdx, i = (tasks t pIdx).dst
      · rcases hdst with ⟨pIdx, hpIdx⟩
        have hdst_inj := (parallelMulValid_def (tasks t)).mp (hValid t) |>.1
        rw [hpIdx, inPlaceReluStageTF_evalCol_dst hdst_inj, ← hpIdx,
          monoMulStage_evalCol_nonData hL (hValid t) hScr hNonData, ih i hi, relu_zero]
      · push Not at hdst
        rw [inPlaceReluStageTF_evalCol_other _ _ hdst,
          monoMulStage_evalCol_nonData hL (hValid t) hScr hNonData, ih i hi]
  refine ⟨iterNet (s - 1), rowIdx, hInj, TransformerNetwork.width_def _,
    by rw [hDepth (s - 1)], hPure (s - 1), (hPure (s - 1)).isSingleHead,
    hDim (s - 1), (hPure (s - 1)).hasAtMostOneAttnLayer, hZero (s - 1),
    fun x i hi ↦ hNonImg x (s - 1) i hi, ?_⟩
  intro x hx
  have hScr : ∀ t pIdx q, (iterNet t).evalCol (padVec D x) ((tasks t pIdx).scratch q) = 0 :=
    fun t pIdx q ↦ hNonImg x t _ (hScr_not_img t pIdx q)
  have hTop : ∀ (t : ℕ) (r : Fin D) (hr : r.1 < d),
      (iterNet t).evalCol (padVec D x) r = x ⟨r.1, hr⟩ := by
    intro t r hr; induction t with
    | zero =>
      rw [show (iterNet 0).evalCol (padVec D x) = padVec D x from
        TransformerNetwork.evalCol_nil _, padVec_apply_lt D x r hr]
    | succ t ih =>
      have hne_dst : ∀ pIdx, r ≠ (tasks t pIdx).dst := by
        intro pIdx heq
        have hval := congr_arg Fin.val heq
        dsimp only [tasks] at hval
        by_cases hlt : t + 1 < multiIndexDeg (e.symm pIdx).1 <;>
          · simp only [hlt, ↓reduceIte] at hval; omega
      change ((iterNet t).comp (stageNet t)).evalCol (padVec D x) r = x ⟨r.1, hr⟩
      rw [TransformerNetwork.comp_evalCol]; dsimp only [stageNet]
      rw [TransformerNetwork.comp_evalCol, inPlaceReluStageTF_evalCol_other _ _ hne_dst,
        monoMulStage_evalCol_nonData hL (hValid t) (hScr t) (fun pIdx ↦ Or.inl (hne_dst pIdx)),
        ih]
  have hHigh : ∀ (t : ℕ) (p : Fin d → ℕ) (hp : p ∈ boundedMultiIndices d s),
      2 ≤ multiIndexDeg p →
      (t = 0 → (iterNet t).evalCol (padVec D x) (rowIdx p) = 0) ∧
      (1 ≤ t →
        (iterNet t).evalCol (padVec D x) (rowIdx p) =
          ((((monomialFactors p).drop 1).take t).map x).foldl (approxMul N L)
            (x ((monomialFactors p).getD 0 i_dflt)) ∧
        0 ≤ (iterNet t).evalCol (padVec D x) (rowIdx p) ∧
        (iterNet t).evalCol (padVec D x) (rowIdx p) ≤ 1) := by
    intro t; induction t with
    | zero =>
      intro p hp hp2; refine ⟨fun _ ↦ ?_, fun h1 ↦ by omega⟩
      have hne1 : multiIndexDeg p ≠ 1 := by omega
      have hrow : rowIdx p = ⟨d + (e ⟨p, hp⟩).1, by have := (e ⟨p, hp⟩).2; omega⟩ := by
        dsimp only [rowIdx]; simp only [hne1, hp, ↓reduceIte, ↓reduceDIte]
      rw [show (iterNet 0).evalCol (padVec D x) = padVec D x from
        TransformerNetwork.evalCol_nil _, hrow, padVec_apply_ge D x _ (Nat.le_add_right d _)]
    | succ t ih =>
      intro p hp hp2
      have hne1 : multiIndexDeg p ≠ 1 := by omega
      let pIdx : Fin M := e ⟨p, hp⟩
      have hpIdx_eq : (e.symm pIdx).1 = p := by simp [pIdx]
      have hrow : rowIdx p = ⟨d + pIdx.1, by have := pIdx.2; omega⟩ := by
        dsimp only [rowIdx, pIdx]; simp only [hne1, hp, ↓reduceIte, ↓reduceDIte]
      have hA : ∀ qIdx : Fin M,
          0 ≤ (tasks t qIdx).scaleA * (iterNet t).evalCol (padVec D x) (tasks t qIdx).srcA ∧
          (tasks t qIdx).scaleA * (iterNet t).evalCol (padVec D x) (tasks t qIdx).srcA ≤ 1 := by
        intro qIdx; let q := (e.symm qIdx).1
        have hq_mem : q ∈ boundedMultiIndices d s := (e.symm qIdx).2
        by_cases hqt : t + 1 < multiIndexDeg q
        · have hq2 : 2 ≤ multiIndexDeg q := by omega
          have hqne1 : multiIndexDeg q ≠ 1 := by omega
          have hq_sub : e ⟨q, hq_mem⟩ = qIdx := by simp [q]
          have hqrow : rowIdx q = ⟨d + qIdx.1, by have := qIdx.2; omega⟩ := by
            dsimp only [rowIdx]; simp only [hqne1, hq_mem, ↓reduceIte, ↓reduceDIte, hq_sub]
          dsimp only [tasks]; simp only [q, hqt, ↓reduceIte, one_mul]
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · simp only [↓reduceIte]
            rw [hTop 0 _ ((monomialFactors q).getD 0 i_dflt).2]
            exact (vecInUnitCube_def x).mp hx _
          · have ht0 : t ≠ 0 := Nat.ne_of_gt ht_pos
            simp only [ht0, ↓reduceIte, ← hqrow]
            exact (ih q hq_mem hq2).2 ht_pos |>.2
        · dsimp only [tasks]; simp [q, hqt]
      have hB : ∀ qIdx : Fin M,
          0 ≤ (tasks t qIdx).scaleB * (iterNet t).evalCol (padVec D x) (tasks t qIdx).srcB ∧
          (tasks t qIdx).scaleB * (iterNet t).evalCol (padVec D x) (tasks t qIdx).srcB ≤ 1 := by
        intro qIdx; let q := (e.symm qIdx).1
        by_cases hqt : t + 1 < multiIndexDeg q
        · dsimp only [tasks]; simp only [q, hqt, ↓reduceIte, one_mul]
          rw [hTop t _ ((monomialFactors q).getD (t + 1) i_dflt).2]
          exact (vecInUnitCube_def x).mp hx _
        · dsimp only [tasks]; simp [q, hqt]
      have hlen_p : 2 ≤ (monomialFactors p).length := by simpa using hp2
      have hih_p := ih p hp hp2
      cases hfactors : monomialFactors p with
      | nil => rw [hfactors] at hlen_p; simp at hlen_p
      | cons i₀ rest =>
        rw [hfactors] at hih_p
        dsimp only [List.getD, List.drop, Option.getD, List.getElem?_cons_zero] at hih_p
        have hrest_len : rest.length = multiIndexDeg p - 1 := by
          have : (i₀ :: rest).length = multiIndexDeg p := by
            rw [← hfactors, length_monomialFactors]
          simp only [List.length_cons] at this; omega
        have hx_i₀ := (vecInUnitCube_def x).mp hx i₀
        have hx_rest : ∀ u ∈ (rest.take (t + 1)).map x, 0 ≤ u ∧ u ≤ 1 := by
          intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨j, _, rfl⟩
          exact (vecInUnitCube_def x).mp hx j
        refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩
        have hstep_eq :
            (iterNet (t + 1)).evalCol (padVec D x) (rowIdx p) =
              (((rest.take (t + 1)).map x).foldl (approxMul N L) (x i₀)) := by
          change ((iterNet t).comp (stageNet t)).evalCol (padVec D x) (rowIdx p) = _
          rw [TransformerNetwork.comp_evalCol]; dsimp only [stageNet]
          rw [TransformerNetwork.comp_evalCol]
          by_cases hlt : t + 1 < multiIndexDeg p
          · have hdst_eq : (tasks t pIdx).dst = rowIdx p := by
              dsimp only [tasks]; simp only [hpIdx_eq, hlt, ↓reduceIte, hrow]
            have hsrcB_eq : (tasks t pIdx).srcB =
                ⟨((monomialFactors p).getD (t + 1) i_dflt).1,
                  Nat.lt_of_lt_of_le ((monomialFactors p).getD (t + 1) i_dflt).2 hdD⟩ := by
              dsimp only [tasks]; simp only [hpIdx_eq, hlt, ↓reduceIte]
            have hsrcB_val : (iterNet t).evalCol (padVec D x) (tasks t pIdx).srcB =
                x (rest.getD t i_dflt) := by
              rw [hsrcB_eq, hTop t _ ((monomialFactors p).getD (t + 1) i_dflt).2, hfactors]; rfl
            have hlin_sum : (∑ j : Fin D,
                (tasks t pIdx).linCoeff j * (iterNet t).evalCol (padVec D x) j) =
                -(iterNet t).evalCol (padVec D x) (tasks t pIdx).dst := by
              have hlin_def : (tasks t pIdx).linCoeff =
                  fun j ↦ if j = (tasks t pIdx).dst then -1 else 0 := by
                dsimp only [tasks]; simp only [hpIdx_eq, hlt, ↓reduceIte]
              rw [hlin_def, Finset.sum_eq_single (tasks t pIdx).dst]
              · simp
              · intro j _ hne; simp [hne]
              · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
            have hscale : (tasks t pIdx).scaleA = 1 ∧ (tasks t pIdx).scaleB = 1 ∧
                (tasks t pIdx).outScale = 1 := by dsimp only [tasks]; simp [hpIdx_eq, hlt]
            have hdst_inj := (parallelMulValid_def (tasks t)).mp (hValid t) |>.1
            rw [← hdst_eq, inPlaceReluStageTF_evalCol_dst hdst_inj,
              monoMulStage_evalCol_dst hL (hValid t) (hScr t) hA hB pIdx, hlin_sum,
              hscale.1, hscale.2.1, hscale.2.2, one_mul, one_mul, one_mul,
              add_right_comm, add_neg_cancel, zero_add, ← approxMul_def, hsrcB_val]
            have ht_lt_rest : t < (rest.map x).length := by
              rw [List.length_map, hrest_len]; omega
            rw [List.map_take]
            have hfold := foldl_take_succ (approxMul N L) (x i₀) (x i_dflt)
              (rest.map x) t ht_lt_rest
            rw [list_map_getD] at hfold; rw [hfold]; congr 2
            rcases Nat.eq_zero_or_pos t with rfl | ht_pos
            · have hsrcA_eq : (tasks 0 pIdx).srcA =
                  ⟨((monomialFactors p).getD 0 i_dflt).1,
                    Nat.lt_of_lt_of_le ((monomialFactors p).getD 0 i_dflt).2 hdD⟩ := by
                dsimp only [tasks]; simp [hpIdx_eq, hlt]
              rw [hsrcA_eq, hTop 0 _ ((monomialFactors p).getD 0 i_dflt).2, hfactors]; simp
            · have hsrcA_eq : (tasks t pIdx).srcA = rowIdx p := by
                dsimp only [tasks]
                simp only [hpIdx_eq, hlt, Nat.ne_of_gt ht_pos, ↓reduceIte, hrow]
              rw [hsrcA_eq, (hih_p.2 ht_pos).1, List.map_take]
          · have hne_dst : ∀ qIdx, rowIdx p ≠ (tasks t qIdx).dst := by
              intro qIdx heq
              have hval := congr_arg Fin.val heq
              rw [hrow] at hval
              dsimp only [tasks] at hval
              by_cases hqt : t + 1 < multiIndexDeg (e.symm qIdx).1
              · simp only [hqt, ↓reduceIte] at hval
                change d + pIdx.1 = d + qIdx.1 at hval
                have hpq : pIdx = qIdx := Fin.ext (by omega)
                rw [← hpq, hpIdx_eq] at hqt; exact hlt hqt
              · simp only [hqt, ↓reduceIte] at hval
                change d + pIdx.1 = d + M + qIdx.1 at hval
                have := pIdx.2; omega
            have hht_pos : 1 ≤ t := by omega
            rw [inPlaceReluStageTF_evalCol_other _ _ hne_dst,
              monoMulStage_evalCol_nonData hL (hValid t) (hScr t)
                (fun qIdx ↦ Or.inl (hne_dst qIdx)),
              (hih_p.2 hht_pos).1]
            have hlen_le : rest.length ≤ t := by omega
            rw [List.take_of_length_le hlen_le, List.take_of_length_le (Nat.le_succ_of_le hlen_le)]
        refine ⟨by simpa [hfactors] using hstep_eq, ?_⟩
        rw [hstep_eq]
        exact foldl_approxMul_mem_Icc N L hx_i₀.1 hx_i₀.2 hx_rest
  intro p hp
  have hp_bounds := mem_boundedMultiIndices_iff.mp hp
  have heval_p : (iterNet (s - 1)).evalCol (padVec D x) (rowIdx p) = approxVecMonomial N L x p := by
    by_cases hp1 : multiIndexDeg p = 1
    · obtain ⟨i₀, hi₀, _⟩ := monomialFactors_of_multiIndexDeg_eq_one hp1
      have hrow : rowIdx p = ⟨i₀.1, Nat.lt_of_lt_of_le i₀.2 hdD⟩ := by simp [rowIdx, hp1, hi₀]
      rw [hrow, hTop (s - 1) _ i₀.2, approxVecMonomial_def, hi₀, List.map_singleton,
        approxListProd_singleton]
    · have hp2 : 2 ≤ multiIndexDeg p := by omega
      have hs1_pos : 1 ≤ s - 1 := by omega
      rw [((hHigh (s - 1) p hp hp2).2 hs1_pos).1]
      have hlen_p : 2 ≤ (monomialFactors p).length := by simpa using hp2
      cases hfactors : monomialFactors p with
      | nil => rw [hfactors] at hlen_p; simp at hlen_p
      | cons i₀ rest =>
        have hrest_le : rest.length ≤ s - 1 := by
          have : (i₀ :: rest).length = multiIndexDeg p := by
            rw [← hfactors, length_monomialFactors]
          simp only [List.length_cons] at this
          omega
        rw [approxVecMonomial_def, hfactors, List.map_cons, approxListProd_cons]
        simp [List.take_of_length_le hrest_le]
  refine ⟨heval_p, ?_, ?_⟩
  · rw [heval_p]; exact approxVecMonomial_mem_Icc N L hx hp_bounds.1
  · rw [heval_p]; exact abs_approxVecMonomial_sub_le hN hL hx hp_bounds.1

/-- Exact-width specialization of Proposition 1 (`\label{prop0}`) with
$D = 12 s d^s N$. -/
theorem exists_monomial_transformerNetwork_width_eq {d s N L : ℕ}
    (hd : 0 < d) (hs : 0 < s) (hN : 0 < N) (hL : 0 < L) :
    ∃ (tf₀ : TransformerNetwork (12 * s * d ^ s * N))
      (rowIdx : (Fin d → ℕ) → Fin (12 * s * d ^ s * N)),
      Set.InjOn rowIdx (boundedMultiIndices d s) ∧
      tf₀.width = 12 * s * d ^ s * N ∧
      tf₀.depth ≤ (s - 1) * (L + 1) ∧
      tf₀.IsPureFF ∧
      tf₀.IsSingleHead ∧
      tf₀.HasBoundedHiddenDim ∧
      tf₀.HasAtMostOneAttnLayer ∧
      tf₀.evalCol 0 = 0 ∧
      (∀ (x : Fin d → ℝ) (i : Fin (12 * s * d ^ s * N)),
        i ∉ (boundedMultiIndices d s).image rowIdx →
        tf₀.evalCol (padVec (12 * s * d ^ s * N) x) i = 0) ∧
      ∀ (x : Fin d → ℝ), VecInUnitCube x →
        ∀ p ∈ boundedMultiIndices d s,
          tf₀.evalCol (padVec (12 * s * d ^ s * N) x) (rowIdx p) =
            approxVecMonomial N L x p ∧
          (0 ≤ tf₀.evalCol (padVec (12 * s * d ^ s * N) x) (rowIdx p) ∧
            tf₀.evalCol (padVec (12 * s * d ^ s * N) x) (rowIdx p) ≤ 1) ∧
          |tf₀.evalCol (padVec (12 * s * d ^ s * N) x) (rowIdx p) - vecMonomial x p| ≤
            ((multiIndexDeg p - 1 : ℕ) : ℝ) * ((N : ℝ) ^ L)⁻¹ :=
  exists_monomial_transformerNetwork hd hs hN hL le_rfl

end Papers.arxiv_2502_11467

end
