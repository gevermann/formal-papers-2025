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

public import Papers.arxiv_2502_11467.Transformer

/-!
# In-Place ReLU, Capping, and Feed-Forward Evaluation Stages

This module provides reusable depth-$1$ pure-feed-forward Transformer stages applying
coordinatewise $\mathrm{ReLU}$ and upper-capping operations in place, together with
equivalence-indexed `FeedForwardLayer.evalCol` expansion lemmas for downstream stages.

## Main declarations

- `ff_evalCol_eq_sum`, `ff_evalCol_eq_sum_equiv`, `relu_sub_relu_neg`
- `inPlaceReluStageFF`, `inPlaceReluStageBlock`, `inPlaceReluStageTF`
- `inPlaceReluStageTF_evalCol_dst`, `inPlaceReluStageTF_evalCol_other`,
  `inPlaceReluStageTF_evalCol_zero`
- `inPlaceCapStageFF`, `inPlaceCapStageBlock`, `inPlaceCapStageTF`, `relu_sub_relu_sub_eq_clamp`
- `inPlaceCapStageTF_evalCol_dst`, `inPlaceCapStageTF_evalCol_other`,
  `inPlaceCapStageTF_evalCol_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Scalar ReLU and Feed-Forward Sum Identities -/

private theorem add_relu_neg (x : ℝ) : x + relu (-x) = relu x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonpos (neg_nonpos.mpr hx), relu_of_nonneg hx, add_zero]
  · rw [relu_of_nonneg (neg_nonneg.mpr hx), relu_of_nonpos hx, add_neg_cancel]

/-- Cancellation identity $\mathrm{ReLU}(x) - \mathrm{ReLU}(-x) = x$. -/
theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), sub_zero]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Applying a post-ReLU upper cap at $M \ge 0$ coincides with $\mathrm{clamp}_M$. -/
theorem relu_sub_relu_sub_eq_clamp {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    relu x - relu (relu x - M) = clamp M x := by
  rw [clamp_def]
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx]
  · rw [relu_of_nonpos hx, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]

/-- Coordinate evaluation of a feed-forward layer expanded into explicit `Fin ff.r` sums. -/
theorem ff_evalCol_eq_sum {D : ℕ} (ff : FeedForwardLayer D) (v : Fin D → ℝ) (i : Fin D) :
    ff.evalCol v i =
      v i + ∑ x : Fin ff.r, ff.W2 i x *
        relu ((∑ j : Fin D, ff.W1 x j * v j) + ff.b1 x) +
      ff.b2 i := by
  rw [FeedForwardLayer.evalCol_def]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, vecRelu_apply]

/-- Coordinate evaluation of a feed-forward layer reindexed along `e : Fin n ≃ α` without
leaving `Fin.cast` or `ff.r` in the resulting expression. -/
theorem ff_evalCol_eq_sum_equiv {D n : ℕ} {α : Type*} [Fintype α]
    (ff : FeedForwardLayer D) (hr : ff.r = n) (e : Fin n ≃ α)
    (W1' : α → Fin D → ℝ) (W2' : Fin D → α → ℝ) (b1' : α → ℝ)
    (hW1 : ∀ x j, ff.W1 (Fin.cast hr.symm (e.symm x)) j = W1' x j)
    (hW2 : ∀ i x, ff.W2 i (Fin.cast hr.symm (e.symm x)) = W2' i x)
    (hb1 : ∀ x, ff.b1 (Fin.cast hr.symm (e.symm x)) = b1' x)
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

/-! ## In-Place Coordinate ReLU Stage -/

/-- Pure feed-forward layer of width $D$ and hidden dimension $r = P$ applying $\mathrm{ReLU}$
in place to each coordinate `dst p` (using $x + \mathrm{ReLU}(-x) = \mathrm{ReLU}(x)$) while
leaving all other coordinates unchanged. -/
def inPlaceReluStageFF {D P : ℕ} (dst : Fin P → Fin D) : FeedForwardLayer D where
  r := P
  W1 := fun p j ↦ if j = dst p then -1 else 0
  W2 := fun i p ↦ if i = dst p then 1 else 0
  b1 := 0
  b2 := 0

@[simp]
theorem inPlaceReluStageFF_r {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageFF dst).r = P := by rfl

theorem inPlaceReluStageFF_evalCol_dst {D P : ℕ} {dst : Fin P → Fin D}
    (hdst : Function.Injective dst) (v : Fin D → ℝ) (p : Fin P) :
    (inPlaceReluStageFF dst).evalCol v (dst p) = relu (v (dst p)) := by
  rw [ff_evalCol_eq_sum_equiv (inPlaceReluStageFF dst) (inPlaceReluStageFF_r dst)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (-1 : ℝ) else 0)
    (fun i q ↦ if i = dst q then (1 : ℝ) else 0)
    (fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change v (dst p) + ∑ q : Fin P,
      (if dst p = dst q then (1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * v j) + 0) + 0 =
    relu (v (dst p))
  simp only [add_zero]
  have hW1 : ∀ q : Fin P,
      (∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * v j) = -v (dst q) := by
    intro q
    trans (∑ j : Fin D, if j = dst q then -v j else 0)
    · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      split_ifs <;> ring
    · simp
  have hW2 :
      (∑ q : Fin P,
        (if dst p = dst q then (1 : ℝ) else 0) *
          relu (∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * v j)) =
      relu (-v (dst p)) := by
    rw [Finset.sum_eq_single p]
    · rw [hW1 p]
      simp
    · intro q _ hne
      have hdne : dst p ≠ dst q := fun h ↦ hne (hdst h).symm
      simp [hdne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))
  rw [hW2, add_relu_neg]

theorem inPlaceReluStageFF_evalCol_other {D P : ℕ} (dst : Fin P → Fin D)
    (v : Fin D → ℝ) {i : Fin D} (hi : ∀ p, i ≠ dst p) :
    (inPlaceReluStageFF dst).evalCol v i = v i := by
  rw [ff_evalCol_eq_sum_equiv (inPlaceReluStageFF dst) (inPlaceReluStageFF_r dst)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (-1 : ℝ) else 0)
    (fun i' q ↦ if i' = dst q then (1 : ℝ) else 0)
    (fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change v i + ∑ q : Fin P,
      (if i = dst q then (1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * v j) + 0) + 0 =
    v i
  have hzero :
      (∑ q : Fin P,
        (if i = dst q then (1 : ℝ) else 0) *
          relu ((∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * v j) + 0)) = 0 := by
    refine Finset.sum_eq_zero (fun q _ ↦ ?_)
    simp [hi q]
  rw [hzero, add_zero, add_zero]

@[simp]
theorem inPlaceReluStageFF_evalCol_zero {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageFF dst).evalCol 0 = 0 := by
  ext i
  rw [ff_evalCol_eq_sum_equiv (inPlaceReluStageFF dst) (inPlaceReluStageFF_r dst)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (-1 : ℝ) else 0)
    (fun i' q ↦ if i' = dst q then (1 : ℝ) else 0)
    (fun _ ↦ (0 : ℝ))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change (0 : ℝ) + ∑ q : Fin P,
      (if i = dst q then (1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (-1 : ℝ) else 0) * (0 : ℝ)) + 0) + 0 = 0
  simp [relu_zero]

/-- Single pure-feed-forward Transformer block applying `inPlaceReluStageFF`. -/
def inPlaceReluStageBlock {D P : ℕ} (dst : Fin P → Fin D) : TransformerBlock D :=
  TransformerBlock.ofFF (inPlaceReluStageFF dst)

/-- Depth-1 pure-feed-forward Transformer network applying `inPlaceReluStageFF`. -/
def inPlaceReluStageTF {D P : ℕ} (dst : Fin P → Fin D) : TransformerNetwork D :=
  ⟨[inPlaceReluStageBlock dst]⟩

@[simp]
theorem inPlaceReluStageTF_depth {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageTF dst).depth = 1 := by
  simp [inPlaceReluStageTF, TransformerNetwork.depth_def]

theorem inPlaceReluStageTF_isPureFF {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageTF dst).IsPureFF := by
  rw [TransformerNetwork.isPureFF_def]
  intro tb htb
  simp only [inPlaceReluStageTF, List.mem_singleton] at htb
  rw [htb, inPlaceReluStageBlock, TransformerBlock.ofFF_attn]

theorem inPlaceReluStageTF_isSingleHead {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageTF dst).IsSingleHead :=
  (inPlaceReluStageTF_isPureFF dst).isSingleHead

theorem inPlaceReluStageTF_hasAtMostOneAttnLayer {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageTF dst).HasAtMostOneAttnLayer :=
  (inPlaceReluStageTF_isPureFF dst).hasAtMostOneAttnLayer

theorem inPlaceReluStageTF_hasBoundedHiddenDim {D P : ℕ} (dst : Fin P → Fin D) (hP : P ≤ D) :
    (inPlaceReluStageTF dst).HasBoundedHiddenDim := by
  rw [TransformerNetwork.hasBoundedHiddenDim_def]
  intro tb htb
  simp only [inPlaceReluStageTF, List.mem_singleton] at htb
  rw [htb, inPlaceReluStageBlock, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
  exact ⟨hP, AttentionLayer.id_m_le D⟩

@[simp]
theorem inPlaceReluStageTF_evalCol {D P : ℕ} (dst : Fin P → Fin D) (v : Fin D → ℝ) :
    (inPlaceReluStageTF dst).evalCol v = (inPlaceReluStageFF dst).evalCol v := by
  simp [inPlaceReluStageTF, inPlaceReluStageBlock, TransformerNetwork.evalCol_cons,
    TransformerNetwork.evalCol_nil, TransformerBlock.ofFF_ff]

theorem inPlaceReluStageTF_evalCol_dst {D P : ℕ} {dst : Fin P → Fin D}
    (hdst : Function.Injective dst) (v : Fin D → ℝ) (p : Fin P) :
    (inPlaceReluStageTF dst).evalCol v (dst p) = relu (v (dst p)) := by
  rw [inPlaceReluStageTF_evalCol]
  exact inPlaceReluStageFF_evalCol_dst hdst v p

theorem inPlaceReluStageTF_evalCol_other {D P : ℕ} (dst : Fin P → Fin D)
    (v : Fin D → ℝ) {i : Fin D} (hi : ∀ p, i ≠ dst p) :
    (inPlaceReluStageTF dst).evalCol v i = v i := by
  rw [inPlaceReluStageTF_evalCol]
  exact inPlaceReluStageFF_evalCol_other dst v hi

theorem inPlaceReluStageTF_evalCol_zero {D P : ℕ} (dst : Fin P → Fin D) :
    (inPlaceReluStageTF dst).evalCol 0 = 0 := by
  rw [inPlaceReluStageTF_evalCol]
  exact inPlaceReluStageFF_evalCol_zero dst

/-! ## In-Place Coordinate Capping Stage -/

/-- Pure feed-forward layer of width $D$ and hidden dimension $r = P$ replacing each coordinate
`dst p` by $v_{\mathrm{dst}(p)} - \mathrm{ReLU}(v_{\mathrm{dst}(p)} - M)$ while leaving all
other coordinates unchanged. -/
def inPlaceCapStageFF {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) : FeedForwardLayer D where
  r := P
  W1 := fun p j ↦ if j = dst p then 1 else 0
  W2 := fun i p ↦ if i = dst p then -1 else 0
  b1 := fun _ ↦ -M
  b2 := 0

@[simp]
theorem inPlaceCapStageFF_r {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) :
    (inPlaceCapStageFF dst M).r = P := by rfl

theorem inPlaceCapStageFF_evalCol_dst {D P : ℕ} {dst : Fin P → Fin D}
    (hdst : Function.Injective dst) (M : ℝ) (v : Fin D → ℝ) (p : Fin P) :
    (inPlaceCapStageFF dst M).evalCol v (dst p) = v (dst p) - relu (v (dst p) - M) := by
  rw [ff_evalCol_eq_sum_equiv (inPlaceCapStageFF dst M) (inPlaceCapStageFF_r dst M)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (1 : ℝ) else 0)
    (fun i q ↦ if i = dst q then (-1 : ℝ) else 0)
    (fun _ ↦ -M)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change v (dst p) + ∑ q : Fin P,
      (if dst p = dst q then (-1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * v j) + -M) + 0 =
    v (dst p) - relu (v (dst p) - M)
  simp only [add_zero]
  have hW1 : ∀ q : Fin P,
      (∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * v j) + -M = v (dst q) - M := by
    intro q
    trans (∑ j : Fin D, if j = dst q then v j else 0) + -M
    · congr 1
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      split_ifs <;> ring
    · simp [sub_eq_add_neg]
  have hW2 :
      (∑ q : Fin P,
        (if dst p = dst q then (-1 : ℝ) else 0) *
          relu ((∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * v j) + -M)) =
      -relu (v (dst p) - M) := by
    rw [Finset.sum_eq_single p]
    · rw [hW1 p]
      simp
    · intro q _ hne
      have hdne : dst p ≠ dst q := fun h ↦ hne (hdst h).symm
      simp [hdne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ p))
  rw [hW2, ← sub_eq_add_neg]

theorem inPlaceCapStageFF_evalCol_other {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ)
    (v : Fin D → ℝ) {i : Fin D} (hi : ∀ p, i ≠ dst p) :
    (inPlaceCapStageFF dst M).evalCol v i = v i := by
  rw [ff_evalCol_eq_sum_equiv (inPlaceCapStageFF dst M) (inPlaceCapStageFF_r dst M)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (1 : ℝ) else 0)
    (fun i' q ↦ if i' = dst q then (-1 : ℝ) else 0)
    (fun _ ↦ -M)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change v i + ∑ q : Fin P,
      (if i = dst q then (-1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * v j) + -M) + 0 =
    v i
  have hzero :
      (∑ q : Fin P,
        (if i = dst q then (-1 : ℝ) else 0) *
          relu ((∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * v j) + -M)) = 0 := by
    refine Finset.sum_eq_zero (fun q _ ↦ ?_)
    simp [hi q]
  rw [hzero, add_zero, add_zero]

theorem inPlaceCapStageFF_evalCol_zero {D P : ℕ} (dst : Fin P → Fin D)
    {M : ℝ} (hM : 0 ≤ M) :
    (inPlaceCapStageFF dst M).evalCol 0 = 0 := by
  ext i
  rw [ff_evalCol_eq_sum_equiv (inPlaceCapStageFF dst M) (inPlaceCapStageFF_r dst M)
    (Equiv.refl (Fin P))
    (fun q j ↦ if j = dst q then (1 : ℝ) else 0)
    (fun i' q ↦ if i' = dst q then (-1 : ℝ) else 0)
    (fun _ ↦ -M)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)]
  change (0 : ℝ) + ∑ q : Fin P,
      (if i = dst q then (-1 : ℝ) else 0) *
        relu ((∑ j : Fin D, (if j = dst q then (1 : ℝ) else 0) * (0 : ℝ)) + -M) + 0 = 0
  simp [relu_of_nonpos (neg_nonpos.mpr hM)]

/-- Single pure-feed-forward Transformer block applying `inPlaceCapStageFF`. -/
def inPlaceCapStageBlock {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) : TransformerBlock D :=
  TransformerBlock.ofFF (inPlaceCapStageFF dst M)

/-- Depth-1 pure-feed-forward Transformer network applying `inPlaceCapStageFF`. -/
def inPlaceCapStageTF {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) : TransformerNetwork D :=
  ⟨[inPlaceCapStageBlock dst M]⟩

@[simp]
theorem inPlaceCapStageTF_depth {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) :
    (inPlaceCapStageTF dst M).depth = 1 := by
  simp [inPlaceCapStageTF, TransformerNetwork.depth_def]

theorem inPlaceCapStageTF_isPureFF {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) :
    (inPlaceCapStageTF dst M).IsPureFF := by
  rw [TransformerNetwork.isPureFF_def]
  intro tb htb
  simp only [inPlaceCapStageTF, List.mem_singleton] at htb
  rw [htb, inPlaceCapStageBlock, TransformerBlock.ofFF_attn]

theorem inPlaceCapStageTF_isSingleHead {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) :
    (inPlaceCapStageTF dst M).IsSingleHead :=
  (inPlaceCapStageTF_isPureFF dst M).isSingleHead

theorem inPlaceCapStageTF_hasAtMostOneAttnLayer {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) :
    (inPlaceCapStageTF dst M).HasAtMostOneAttnLayer :=
  (inPlaceCapStageTF_isPureFF dst M).hasAtMostOneAttnLayer

theorem inPlaceCapStageTF_hasBoundedHiddenDim {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ)
    (hP : P ≤ D) : (inPlaceCapStageTF dst M).HasBoundedHiddenDim := by
  rw [TransformerNetwork.hasBoundedHiddenDim_def]
  intro tb htb
  simp only [inPlaceCapStageTF, List.mem_singleton] at htb
  rw [htb, inPlaceCapStageBlock, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn]
  exact ⟨hP, AttentionLayer.id_m_le D⟩

@[simp]
theorem inPlaceCapStageTF_evalCol {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ) (v : Fin D → ℝ) :
    (inPlaceCapStageTF dst M).evalCol v = (inPlaceCapStageFF dst M).evalCol v := by
  simp [inPlaceCapStageTF, inPlaceCapStageBlock, TransformerNetwork.evalCol_cons,
    TransformerNetwork.evalCol_nil, TransformerBlock.ofFF_ff]

theorem inPlaceCapStageTF_evalCol_dst {D P : ℕ} {dst : Fin P → Fin D}
    (hdst : Function.Injective dst) (M : ℝ) (v : Fin D → ℝ) (p : Fin P) :
    (inPlaceCapStageTF dst M).evalCol v (dst p) = v (dst p) - relu (v (dst p) - M) := by
  rw [inPlaceCapStageTF_evalCol]
  exact inPlaceCapStageFF_evalCol_dst hdst M v p

theorem inPlaceCapStageTF_evalCol_other {D P : ℕ} (dst : Fin P → Fin D) (M : ℝ)
    (v : Fin D → ℝ) {i : Fin D} (hi : ∀ p, i ≠ dst p) :
    (inPlaceCapStageTF dst M).evalCol v i = v i := by
  rw [inPlaceCapStageTF_evalCol]
  exact inPlaceCapStageFF_evalCol_other dst M v hi

theorem inPlaceCapStageTF_evalCol_zero {D P : ℕ} (dst : Fin P → Fin D)
    {M : ℝ} (hM : 0 ≤ M) :
    (inPlaceCapStageTF dst M).evalCol 0 = 0 := by
  rw [inPlaceCapStageTF_evalCol]
  exact inPlaceCapStageFF_evalCol_zero dst hM

end Papers.arxiv_2502_11467

end
