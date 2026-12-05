module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Masking Elimination, Uniform AHAT in SMAT, and Palindrome

Proves Section 2 Proposition (`main.tex:454-457`), Section 3 Corollary 2 (`main.tex:596-598`),
and Section 5 Proposition 1 (`main.tex:733-735`) of `arXiv:2509.24024`:

- `maskedUHAT_PE_subset_uhat_PE` & `rightMaskedUHAT_PE_subset_uhat_PE`: every strict-future-masked
  UHAT with PEs (under either leftmost or rightmost tie-breaking) is simulated by an unmasked
  leftmost UHAT with PEs (and even by an unmasked AHAT with PEs via strict maximizer uniqueness).
- `not_exists_bilinear_prefix_argmax`: exact 1-layer disproof showing that no fixed-dimension
  bilinear dot-product attention layer `⟨q_i, k_j⟩` can realize the strict-prefix argmax sets
  `{0, ..., i - 1}` for all `1 ≤ i < N` once `N ≥ r + 3`.
- `mixedAHAT_PE_subset_plAHAT_PE` & `maskedAHAT_PE_subset_plAHAT_PE`: sharp repair of the AHAT
  half of Proposition 1 under piecewise-linear pairwise score bias `⟨A u, B v⟩ + bias(u, v)`.
- `ahatU_subset_smat` & `nope_ahatU_subset_nope_smat`: every `AHAT[U]` language is recognized
  by `SMAT` (`main.tex:733-735`).
- `palindrome_mem_uhat_PE`: `Palindrome` is recognized by an unmasked UHAT with PEs
  (`main.tex:596-598`).
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### Proposition 2 (`main.tex:733-735`): `AHAT[U] ⊆ SMAT` -/

private theorem eval_layer_softmax_eq_aha_of_uniform {r s n : ℕ} (L : AttentionLayer r s)
    (hU : L.IsUniform) (m : MaskMode) (x : Fin n → Fin r → ℝ) :
    L.eval softmax m x = L.eval aha m x := by
  obtain ⟨c, hc⟩ := hU
  cases m with
  | unmasked =>
    funext i
    simp only [AttentionLayer.eval_unmasked]
    have hscore : (fun j : Fin n => L.score (x i) (x j)) = (fun _ => c) :=
      funext fun j => hc (x i) (x j)
    rw [hscore, softmax_eq_aha_of_const c]
  | futureMasked =>
    funext i
    simp only [AttentionLayer.eval_futureMasked]
    have hscore : (fun j : Fin i.val => L.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩)) =
        (fun _ => c) := funext fun j => hc _ _
    rw [hscore, softmax_eq_aha_of_const c]

private theorem eval_stack_softmax_eq_aha_of_uniform {d s n : ℕ} (st : LayerStack d s)
    (hU : st.AllUniform) (x : Fin n → Fin d → ℝ) :
    st.eval softmax x = st.eval aha x := by
  induction st with
  | nil => simp [LayerStack.eval_nil]
  | snoc prev layer mode ih =>
    simp only [LayerStack.allUniform_snoc] at hU
    simp only [LayerStack.eval_snoc, ih hU.1]
    exact eval_layer_softmax_eq_aha_of_uniform layer hU.2 mode _

/-- **Proposition (`main.tex:733-735`)**: Every language recognized by a uniform average hard
attention transformer (`AHAT[U]`) is also recognized by a softmax attention transformer (`SMAT`). -/
theorem ahatU_subset_smat {α : Type*} {L : Language α} (h : InAHAT_U L) : InSMAT L := by
  obtain ⟨d, s, T, hU, rfl⟩ := h
  refine ⟨d, s, T, ?_⟩
  ext w
  simp only [Transformer.mem_accepts_iff, Transformer.eval_eq_layers,
    eval_stack_softmax_eq_aha_of_uniform T.layers hU]

/-- NoPE specialization of Proposition (`main.tex:733-735`): every unmasked NoPE `AHAT[U]`
language is recognized by an unmasked NoPE `SMAT`. -/
theorem nope_ahatU_subset_nope_smat {α : Type*} {L : Language α} (h : InNoPE_AHAT_U L) :
    InNoPE_SMAT L := by
  obtain ⟨d, s, T, hmode, hU, hpe, rfl⟩ := h
  refine ⟨d, s, T, hmode, hpe, ?_⟩
  ext w
  simp only [Transformer.mem_accepts_iff, Transformer.eval_eq_layers,
    eval_stack_softmax_eq_aha_of_uniform T.layers hU]

/-! ### Finite-length bounds for stacks over finite alphabets -/

private noncomputable def finGap {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := by
  classical
  let gaps := Finset.univ.filter (fun p : ι × ι => f p.1 ≠ f p.2)
  exact if h : gaps.Nonempty then
    (gaps.image (fun p => |f p.1 - f p.2|)).min' (h.image _)
  else 1

private theorem finGap_pos {ι : Type*} [Fintype ι] (f : ι → ℝ) : 0 < finGap f := by
  classical
  unfold finGap
  dsimp only
  split_ifs with h
  · have hmem := Finset.min'_mem _ (h.image (fun p : ι × ι => |f p.1 - f p.2|))
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem
    rw [← heq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  · exact zero_lt_one

private theorem finGap_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {a b : ι} (hab : f a ≠ f b) :
    finGap f ≤ |f a - f b| := by
  classical
  unfold finGap
  have hmem : (a, b) ∈ Finset.univ.filter (fun p : ι × ι => f p.1 ≠ f p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  have hne : (Finset.univ.filter (fun p : ι × ι => f p.1 ≠ f p.2)).Nonempty := ⟨(a, b), hmem⟩
  dsimp only
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)

private def inputSeqOfFn {α : Type*} {d : ℕ} (em : Option α → Fin d → ℝ)
    (pe : PositionEmbedding d) {n : ℕ} (w : Fin n → α) : Fin (n + 1) → Fin d → ℝ :=
  fun i =>
    let tok : Option α := if h : i.val < n then some (w ⟨i.val, h⟩) else none
    fun c => em tok c + pe i.val (n + 1) c

private theorem inputSeq_eq_ofFn {α : Type*} {d s : ℕ} (T : Transformer α d s) (w : List α) :
    T.inputSeq w = inputSeqOfFn T.tokenEm T.pe (fun i : Fin w.length => w[i]) := by
  funext i c
  simp [Transformer.inputSeq_eq_add, inputSeqOfFn]

/-- Recursively collects uniform upper bounds `B ≥ 1` on vector coordinates, `M ≥ 1` on
attention scores, and lower bound `δ > 0` on distinct score gaps across all inputs of length `n`. -/
private noncomputable def stackBounds {α : Type*} [Fintype α] {d : ℕ}
    (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d) (wt : WeightNormalizer) (n : ℕ) :
    {s : ℕ} → LayerStack d s → ℝ × ℝ × ℝ
  | _, .nil _ =>
    let B := 1 + ∑ w : Fin n → α, ∑ i : Fin (n + 1), ∑ c : Fin d,
      |inputSeqOfFn em pe w i c|
    (B, 1, 1)
  | _, .snoc prev layer mode =>
    let (B₁, M₁, δ₁) := stackBounds em pe wt n prev
    let curEval (w : Fin n → α) := prev.eval wt (inputSeqOfFn em pe w)
    let nextEval (w : Fin n → α) := layer.eval wt mode (curEval w)
    let B₂ := 1 + ∑ w : Fin n → α, ∑ i : Fin (n + 1), ∑ c, |nextEval w i c|
    let M₂ := 1 + ∑ w : Fin n → α, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      |layer.score (curEval w i) (curEval w j)|
    let δ₂ := finGap (fun p : (Fin n → α) × Fin (n + 1) × Fin (n + 1) =>
      layer.score (curEval p.1 p.2.1) (curEval p.1 p.2.2))
    (max B₁ B₂, max M₁ M₂, min δ₁ δ₂)

private theorem stackBounds_spec {α : Type*} [Fintype α] {d : ℕ}
    (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d) (wt : WeightNormalizer) (n : ℕ)
    {s : ℕ} (st : LayerStack d s) :
    let p := stackBounds em pe wt n st
    1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2 ∧
      (∀ (w : Fin n → α) (i : Fin (n + 1)) (c : Fin s),
        |st.eval wt (inputSeqOfFn em pe w) i c| ≤ p.1) := by
  induction st with
  | nil =>
    simp only [stackBounds, LayerStack.eval_nil]
    have hnn : ∀ w : Fin n → α, 0 ≤ ∑ i : Fin (n + 1), ∑ c : Fin d,
        |inputSeqOfFn em pe w i c| := fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn_all : 0 ≤ ∑ w : Fin n → α, ∑ i : Fin (n + 1), ∑ c : Fin d,
        |inputSeqOfFn em pe w i c| :=
      Finset.sum_nonneg fun w _ => hnn w
    refine ⟨by linarith, le_rfl, zero_lt_one, ?_⟩
    intro w i c
    have h1 : |inputSeqOfFn em pe w i c| ≤
        ∑ c' : Fin d, |inputSeqOfFn em pe w i c'| :=
      Finset.single_le_sum (f := fun c' : Fin d => |inputSeqOfFn em pe w i c'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c' : Fin d, |inputSeqOfFn em pe w i c'|) ≤
        ∑ i' : Fin (n + 1), ∑ c' : Fin d, |inputSeqOfFn em pe w i' c'| :=
      Finset.single_le_sum (f := fun i' : Fin (n + 1) => ∑ c' : Fin d, |inputSeqOfFn em pe w i' c'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : (∑ i' : Fin (n + 1), ∑ c' : Fin d, |inputSeqOfFn em pe w i' c'|) ≤
        ∑ w' : Fin n → α, ∑ i' : Fin (n + 1), ∑ c' : Fin d, |inputSeqOfFn em pe w' i' c'| :=
      Finset.single_le_sum
        (f := fun w' : Fin n → α => ∑ i' : Fin (n + 1), ∑ c' : Fin d,
          |inputSeqOfFn em pe w' i' c'|)
        (fun w' _ => hnn w') (Finset.mem_univ w)
    linarith
  | snoc prev layer mode ih =>
    obtain ⟨hB₁, hM₁, hδ₁, _⟩ := ih
    simp only [stackBounds, LayerStack.eval_snoc]
    have hnn : ∀ w : Fin n → α, 0 ≤ ∑ i : Fin (n + 1), ∑ c,
        |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i c| := fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨le_trans hB₁ (le_max_left _ _), le_trans hM₁ (le_max_left _ _),
      lt_min hδ₁ (finGap_pos _), ?_⟩
    intro w i c
    have h1 : |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i c| ≤
        ∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i c'| :=
      Finset.single_le_sum
        (f := fun c' => |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i c'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i c'|) ≤
        ∑ i', ∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i' c'| :=
      Finset.single_le_sum
        (f := fun i' => ∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i' c'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : (∑ i', ∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w)) i' c'|) ≤
        ∑ w', ∑ i', ∑ c', |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w')) i' c'| :=
      Finset.single_le_sum
        (f := fun w' => ∑ i', ∑ c',
          |layer.eval wt mode (prev.eval wt (inputSeqOfFn em pe w')) i' c'|)
        (fun w' _ => hnn w') (Finset.mem_univ w)
    exact le_trans (by linarith) (le_max_right _ _)

private theorem stackBounds_snoc_score {α : Type*} [Fintype α] {d r s : ℕ}
    (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d) (wt : WeightNormalizer) (n : ℕ)
    (prev : LayerStack d r) (layer : AttentionLayer r s) (mode : MaskMode)
    (w : Fin n → α) (i j : Fin (n + 1)) :
    |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
      (prev.eval wt (inputSeqOfFn em pe w) j)| ≤
      (stackBounds em pe wt n (prev.snoc layer mode)).2.1 := by
  simp only [stackBounds]
  have hnn : ∀ w' : Fin n → α, 0 ≤ ∑ i' : Fin (n + 1), ∑ j' : Fin (n + 1),
      |layer.score (prev.eval wt (inputSeqOfFn em pe w') i')
        (prev.eval wt (inputSeqOfFn em pe w') j')| := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
        (prev.eval wt (inputSeqOfFn em pe w) j)| ≤
      ∑ j' : Fin (n + 1), |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
        (prev.eval wt (inputSeqOfFn em pe w) j')| :=
    Finset.single_le_sum
      (f := fun j' : Fin (n + 1) =>
        |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
          (prev.eval wt (inputSeqOfFn em pe w) j')|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin (n + 1), |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
        (prev.eval wt (inputSeqOfFn em pe w) j')|) ≤
      ∑ i' : Fin (n + 1), ∑ j' : Fin (n + 1),
        |layer.score (prev.eval wt (inputSeqOfFn em pe w) i')
          (prev.eval wt (inputSeqOfFn em pe w) j')| :=
    Finset.single_le_sum
      (f := fun i' : Fin (n + 1) => ∑ j' : Fin (n + 1),
        |layer.score (prev.eval wt (inputSeqOfFn em pe w) i')
          (prev.eval wt (inputSeqOfFn em pe w) j')|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.single_le_sum
    (f := fun w' : Fin n → α => ∑ i' : Fin (n + 1), ∑ j' : Fin (n + 1),
      |layer.score (prev.eval wt (inputSeqOfFn em pe w') i')
        (prev.eval wt (inputSeqOfFn em pe w') j')|)
    (fun w' _ => hnn w') (Finset.mem_univ w)
  exact le_trans (by linarith) (le_max_right _ _)

private theorem stackBounds_snoc_gap {α : Type*} [Fintype α] {d r s : ℕ}
    (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d) (wt : WeightNormalizer) (n : ℕ)
    (prev : LayerStack d r) (layer : AttentionLayer r s) (mode : MaskMode)
    (w : Fin n → α) (i j₁ j₂ : Fin (n + 1))
    (hne : layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
        (prev.eval wt (inputSeqOfFn em pe w) j₁) ≠
      layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
        (prev.eval wt (inputSeqOfFn em pe w) j₂)) :
    (stackBounds em pe wt n (prev.snoc layer mode)).2.2 ≤
      |layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
          (prev.eval wt (inputSeqOfFn em pe w) j₁) -
        layer.score (prev.eval wt (inputSeqOfFn em pe w) i)
          (prev.eval wt (inputSeqOfFn em pe w) j₂)| := by
  simp only [stackBounds]
  exact le_trans (min_le_right _ _)
    (finGap_le (a := (w, i, j₁)) (b := (w, i, j₂)) _ hne)

/-! ### Proposition 1 (`main.tex:454-457`), UHAT part: Masked UHAT ⊆ Unmasked UHAT -/

/-- Lift a masked bilinear layer `L : AttentionLayer r s` to an unmasked layer on `r + 5 → s + 5`
whose 5 auxiliary coordinates carry `(u_i, v_i, 1, tie_i, b_i)`:
- Query uses `(L.A x_i, u_i, 0, 1, 0, 0)`,
- Key uses `(L.B x_j, v_j, 0, tie_j, 0, 0)`,
- Output gates the attended `r`-vector by `b_i` via `gateByPenalty` and preserves `aux_i`. -/
private def liftLayerForMask {r s : ℕ} (L : AttentionLayer r s) :
    AttentionLayer (r + 5) (s + 5) where
  A := (L.A.comp (fst r 5)).prod
    ((ofLinear (fun j (k : Fin 5) =>
      if j = 0 ∧ k = 0 then 1 else if j = 2 ∧ k = 2 then 1 else 0)).comp (snd r 5))
  B := (L.B.comp (fst r 5)).prod
    ((ofLinear (fun j (k : Fin 5) =>
      if j = 0 ∧ k = 1 then 1 else if j = 2 ∧ k = 3 then 1 else 0)).comp (snd r 5))
  C :=
    let xOrig : PiecewiseLinear ((r + 5) + (r + 5)) r :=
      (fst r 5).comp (fst (r + 5) (r + 5))
    let auxI : PiecewiseLinear ((r + 5) + (r + 5)) 5 :=
      (snd r 5).comp (fst (r + 5) (r + 5))
    let vOrig : PiecewiseLinear ((r + 5) + (r + 5)) r :=
      (fst r 5).comp (snd (r + 5) (r + 5))
    let bI : PiecewiseLinear ((r + 5) + (r + 5)) 1 :=
      (proj (4 : Fin 5)).comp auxI
    let vGated : PiecewiseLinear ((r + 5) + (r + 5)) r :=
      (gateByPenalty r).comp (vOrig.prod bI)
    (L.C.comp (xOrig.prod vGated)).prod auxI

private theorem score_liftLayerForMask {r s : ℕ} (L : AttentionLayer r s)
    (x y : Fin r → ℝ) (ax ay : Fin 5 → ℝ) :
    (liftLayerForMask L).score (appendVec x ax) (appendVec y ay) =
      L.score x y + ax 0 * ay 1 + ax 2 * ay 3 := by
  simp only [AttentionLayer.score_eq_dot, liftLayerForMask, eval_prod, dot_appendVec, eval_comp,
    eval_fst, eval_snd, fstVec_appendVec, sndVec_appendVec]
  have h5 : dot
      ((ofLinear (fun j k : Fin 5 =>
        if j = 0 ∧ k = 0 then (1 : ℝ) else if j = 2 ∧ k = 2 then 1 else 0)).eval ax)
      ((ofLinear (fun j k : Fin 5 =>
        if j = 0 ∧ k = 1 then (1 : ℝ) else if j = 2 ∧ k = 3 then 1 else 0)).eval ay) =
      ax 0 * ay 1 + ax 2 * ay 3 := by
    simp [dot_eq_sum, Fin.sum_univ_five]
  rw [h5]
  ring

private def liftStackForMask {d : ℕ} : {s : ℕ} → LayerStack d s → LayerStack (d + 5) (s + 5)
  | _, .nil _ => .nil (d + 5)
  | _, .snoc prev layer _ => (liftStackForMask prev).snoc (liftLayerForMask layer) .unmasked

private theorem allMode_liftStackForMask {d s : ℕ} (st : LayerStack d s) :
    (liftStackForMask st).AllMode .unmasked := by
  induction st with
  | nil => simp [liftStackForMask, LayerStack.allMode_nil]
  | snoc prev _ _ ih => simp [liftStackForMask, LayerStack.allMode_snoc, ih]

/-- Auxiliary 5-vector `aux(i, N)` encoding exponential rank-1 masking, tie-breaking, and
first-position penalty `b_i`. -/
private noncomputable def maskAuxVec (isRight : Bool) (B M δ : ℝ) (N i : ℕ) : Fin 5 → ℝ :=
  let ε : ℝ := δ / (4 * ((N : ℝ) + 1))
  let K : ℝ := 3 * M + δ + 1
  let α : ℝ := max 2 (K / ε + 1)
  ![-K * (α ^ i)⁻¹, α ^ i, 1, if isRight then ε * (i : ℝ) else 0, if i = 0 then B else 0]

private theorem maskAux_strict_max (isRight : Bool) {B M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 < δ)
    {N : ℕ} {s : Fin N → ℝ} {i : Fin N} (_hi : 0 < i.val)
    (hbound : ∀ j : Fin N, |s j| ≤ M)
    (hgap : ∀ j₁ j₂ : Fin N, s j₁ ≠ s j₂ → δ ≤ |s j₁ - s j₂|)
    {j₀ : Fin i.val}
    (hmax : ∀ j : Fin i.val, s ⟨j.val, j.isLt.trans i.isLt⟩ ≤ s ⟨j₀.val, j₀.isLt.trans i.isLt⟩)
    (htie : if isRight then
        ∀ j : Fin i.val, j₀ < j →
          s ⟨j.val, j.isLt.trans i.isLt⟩ < s ⟨j₀.val, j₀.isLt.trans i.isLt⟩
      else
        ∀ j : Fin i.val, j < j₀ →
          s ⟨j.val, j.isLt.trans i.isLt⟩ < s ⟨j₀.val, j₀.isLt.trans i.isLt⟩) :
    let ax := maskAuxVec isRight B M δ N
    let jStar : Fin N := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
    ∀ j : Fin N, j ≠ jStar →
      s j + ax i.val 0 * ax j.val 1 + ax i.val 2 * ax j.val 3 <
        s jStar + ax i.val 0 * ax jStar.val 1 + ax i.val 2 * ax jStar.val 3 := by
  intro ax jStar j hjne
  set ε : ℝ := δ / (4 * ((N : ℝ) + 1))
  set K : ℝ := 3 * M + δ + 1
  set α : ℝ := max 2 (K / ε + 1)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have hK : 0 < K := by linarith
  have hα2 : 2 ≤ α := le_max_left _ _
  have hα1 : 1 < α := by linarith
  have hαpos : 0 < α := by linarith
  have hKdiv : K / α < ε := by
    have hαgt : K / ε < α := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hαpos]
    have hmul := (div_lt_iff₀ hε).mp hαgt
    linarith
  have hax_eq : ∀ k : Fin N,
      ax i.val 0 * ax k.val 1 + ax i.val 2 * ax k.val 3 =
        -K * ((α ^ k.val) / (α ^ i.val)) + (if isRight then ε * (k.val : ℝ) else 0) := by
    intro k
    simp only [ax, maskAuxVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [add_assoc, hax_eq j, add_assoc, hax_eq jStar]
  have hjStar_lt : jStar.val < i.val := j₀.isLt
  have hratio_lt : ∀ k : ℕ, k < i.val → α ^ k / α ^ i.val ≤ α⁻¹ := by
    intro k hk
    have hpow : α ^ (k + 1) ≤ α ^ i.val := pow_le_pow_right₀ (le_of_lt hα1) hk
    rw [pow_succ] at hpow
    have hpos_i : 0 < α ^ i.val := pow_pos hαpos _
    rw [div_le_iff₀ hpos_i]
    have := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (le_of_lt hαpos))
    have hcancel : α⁻¹ * (α ^ k * α) = α ^ k := by field_simp [hαpos.ne']
    linarith
  have hpen_jStar : -ε < -K * (α ^ jStar.val / α ^ i.val) := by
    have hr := hratio_lt jStar.val hjStar_lt
    have hmul : K * (α ^ jStar.val / α ^ i.val) ≤ K * α⁻¹ :=
      mul_le_mul_of_nonneg_left hr (le_of_lt hK)
    rw [← div_eq_mul_inv] at hmul
    linarith
  have htie_bound : ∀ k : Fin N, (if isRight then ε * (k.val : ℝ) else 0) ≤ δ / 4 := by
    intro k
    split_ifs
    · have hkN : (k.val : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (Nat.le_succ_of_le (le_of_lt k.isLt))
      have : ε * (k.val : ℝ) ≤ ε * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hkN (le_of_lt hε)
      have heq : ε * ((N : ℝ) + 1) = δ / 4 := by
        simp only [ε]; field_simp [hN1.ne']
      linarith
    · linarith
  have htie_nonneg : ∀ k : Fin N, 0 ≤ (if isRight then ε * (k.val : ℝ) else 0) := by
    intro k; split_ifs <;> positivity
  have hε_le : ε ≤ δ / 4 := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have : 4 * (1 : ℝ) ≤ 4 * ((N : ℝ) + 1) := by linarith
    calc ε = δ / (4 * ((N : ℝ) + 1)) := rfl
      _ ≤ δ / 4 := div_le_div_of_nonneg_left (le_of_lt hδ) (by norm_num) (by linarith)
  by_cases hj_lt : j.val < i.val
  · -- Case 1: `j < i`. Compare original scores `s j` and `s jStar`.
    let j' : Fin i.val := ⟨j.val, hj_lt⟩
    have hle : s j ≤ s jStar := hmax j'
    rcases lt_or_eq_of_le hle with hlt | heq
    · -- Strictly smaller original score: gap ≥ δ dominates perturbation ≤ δ/2.
      have hg : δ ≤ |s j - s jStar| := hgap j jStar (ne_of_lt hlt)
      rw [abs_of_neg (sub_neg.mpr hlt)] at hg
      have hpen_j : -K * (α ^ j.val / α ^ i.val) ≤ 0 := by
        have : 0 ≤ K * (α ^ j.val / α ^ i.val) := by positivity
        linarith
      linarith [htie_bound j, htie_nonneg jStar]
    · -- Equal original scores: tie-breaking resolves strictly!
      rw [heq]
      cases isRight with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at htie ⊢
        have hjlt_not : ¬ j' < j₀ := fun hlt => (ne_of_lt (htie j' hlt)) heq
        have hjne' : j' ≠ j₀ := fun h => hjne (Fin.ext (congrArg (Fin.val : Fin i.val → ℕ) h))
        have hjgt : j₀ < j' := lt_of_le_of_ne (not_lt.mp hjlt_not) (Ne.symm hjne')
        have hpow_lt : α ^ jStar.val < α ^ j.val :=
          pow_lt_pow_right₀ hα1 hjgt
        have hdiv_lt : α ^ jStar.val / α ^ i.val < α ^ j.val / α ^ i.val :=
          div_lt_div_of_pos_right hpow_lt (pow_pos hαpos _)
        have hmul_lt : K * (α ^ jStar.val / α ^ i.val) < K * (α ^ j.val / α ^ i.val) :=
          mul_lt_mul_of_pos_left hdiv_lt hK
        linarith
      | true =>
        simp only [↓reduceIte] at htie ⊢
        have hjgt_not : ¬ j₀ < j' := fun hgt => (ne_of_lt (htie j' hgt)) heq
        have hjne' : j' ≠ j₀ := fun h => hjne (Fin.ext (congrArg (Fin.val : Fin i.val → ℕ) h))
        have hjlt' : j' < j₀ := lt_of_le_of_ne (not_lt.mp hjgt_not) hjne'
        have hstep : (j.val : ℝ) + 1 ≤ (jStar.val : ℝ) := by exact_mod_cast hjlt'
        have htie_diff : ε ≤ ε * (jStar.val : ℝ) - ε * (j.val : ℝ) := by nlinarith
        have hpen_j : -K * (α ^ j.val / α ^ i.val) ≤ 0 := by
          have : 0 ≤ K * (α ^ j.val / α ^ i.val) := by positivity
          linarith
        linarith
  · -- Case 2: `i ≤ j`. Penalty `-K * (α^j / α^i) ≤ -K` kills `j`.
    have hi_le : i.val ≤ j.val := not_lt.mp hj_lt
    have hpow_ge : α ^ i.val ≤ α ^ j.val := pow_le_pow_right₀ (le_of_lt hα1) hi_le
    have hdiv_ge : 1 ≤ α ^ j.val / α ^ i.val :=
      (one_le_div (pow_pos hαpos _)).mpr hpow_ge
    have hpen_j : -K * (α ^ j.val / α ^ i.val) ≤ -K := by nlinarith
    have hbj := (abs_le.mp (hbound j)).2
    have hbjS := (abs_le.mp (hbound jStar)).1
    linarith [htie_bound j, htie_nonneg jStar]

private theorem eval_liftStackForMask {α : Type*} [Fintype α] {d s : ℕ}
    (isRight : Bool) (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d)
    (st : LayerStack d s) (hmode : st.AllMode .futureMasked) (n : ℕ)
    (B M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 < δ)
    (hB : ∀ (_ : Fin n → α), (stackBounds em pe (if isRight then uhaRight else uhaLeft) n st).1 ≤ B)
    (hMst : (stackBounds em pe (if isRight then uhaRight else uhaLeft) n st).2.1 ≤ M)
    (hδst : δ ≤ (stackBounds em pe (if isRight then uhaRight else uhaLeft) n st).2.2)
    (wtOut : WeightNormalizer)
    (hwtOut : (∀ {k} (x : Fin k → ℝ), wtOut x = uhaLeft x) ∨
      (∀ {k} (x : Fin k → ℝ), wtOut x = aha x))
    (w : Fin n → α) :
    let wtIn : WeightNormalizer :=
      fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
    let ax := fun i : Fin (n + 1) => maskAuxVec isRight B M δ (n + 1) i.val
    (liftStackForMask st).eval wtOut (fun i => appendVec (inputSeqOfFn em pe w i) (ax i)) =
      fun i => appendVec (st.eval wtIn (inputSeqOfFn em pe w) i) (ax i) := by
  intro wtIn ax
  induction st with
  | nil =>
    simp [liftStackForMask]
  | snoc prev layer mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    obtain ⟨hpmode, rfl⟩ := hmode
    have hB_prev : ∀ w' : Fin n → α, (stackBounds em pe wtIn n prev).1 ≤ B := by
      intro w'
      have hle : (stackBounds em pe wtIn n prev).1 ≤
          (stackBounds em pe wtIn n (prev.snoc layer .futureMasked)).1 := by
        simp only [stackBounds]; exact le_max_left _ _
      exact le_trans hle (hB w')
    have hM_prev : (stackBounds em pe wtIn n prev).2.1 ≤ M := by
      have hle : (stackBounds em pe wtIn n prev).2.1 ≤
          (stackBounds em pe wtIn n (prev.snoc layer .futureMasked)).2.1 := by
        simp only [stackBounds]; exact le_max_left _ _
      exact le_trans hle hMst
    have hδ_prev : δ ≤ (stackBounds em pe wtIn n prev).2.2 := by
      have hle : (stackBounds em pe wtIn n (prev.snoc layer .futureMasked)).2.2 ≤
          (stackBounds em pe wtIn n prev).2.2 := by
        simp only [stackBounds]; exact min_le_left _ _
      exact le_trans hδst hle
    have hprev := ih hpmode hB_prev hM_prev hδ_prev
    simp only [liftStackForMask, LayerStack.eval_snoc]
    rw [hprev]
    funext i
    set x := prev.eval wtIn (inputSeqOfFn em pe w)
    have hxB : ∀ j : Fin (n + 1), ∀ c, |x j c| ≤ B := fun j c =>
      le_trans ((stackBounds_spec em pe wtIn n prev).2.2.2 w j c) (hB_prev w)
    have hscM : ∀ j : Fin (n + 1), |layer.score (x i) (x j)| ≤ M := fun j =>
      le_trans (stackBounds_snoc_score em pe wtIn n prev layer .futureMasked w i j) hMst
    have hscGap : ∀ j₁ j₂ : Fin (n + 1),
        layer.score (x i) (x j₁) ≠ layer.score (x i) (x j₂) →
        δ ≤ |layer.score (x i) (x j₁) - layer.score (x i) (x j₂)| := fun j₁ j₂ hne =>
      le_trans hδst (stackBounds_snoc_gap em pe wtIn n prev layer .futureMasked w i j₁ j₂ hne)
    -- Compute the gated attended vector for `i = 0` vs `i > 0`.
    simp only [AttentionLayer.eval_unmasked, AttentionLayer.eval_futureMasked, liftLayerForMask,
      eval_prod, eval_comp, eval_fst, eval_snd, fstVec_appendVec, sndVec_appendVec, eval_proj]
    congr 1
    congr 1
    congr 1
    by_cases hi0 : i.val = 0
    · -- At `i = 0`, masked sum is empty (`0`) and `b_0 = B` gates the unmasked sum to `0`.
      have hbi : ax i 4 = B := by
        simp only [ax, maskAuxVec, hi0, ↓reduceIte]; rfl
      have hEmpty : (fun c => ∑ j : Fin i.val,
          wtIn (fun j' => layer.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
            x ⟨j.val, j.isLt.trans i.isLt⟩ c) = 0 := by
        funext c
        exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      rw [hEmpty]
      have hsum_bound : ∀ c, |fstVec (fun c' =>
          ∑ j : Fin (n + 1),
            wtOut (fun j' => (liftLayerForMask layer).score (appendVec (x i) (ax i))
              (appendVec (x j') (ax j'))) j * appendVec (x j) (ax j) c') c| ≤ B := by
        intro c
        simp only [fstVec, appendVec_castAdd]
        rcases hwtOut with hwt | hwt
        · simp_rw [hwt]
          obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max (Nat.succ_pos n)
            (fun j' => (liftLayerForMask layer).score (appendVec (x i) (ax i))
              (appendVec (x j') (ax j')))
          have hsum := congrFun (sum_uhaLeft_smul _ (fun j => x j) j₀ hm hl) c
          rw [hsum]
          exact hxB j₀ c
        · classical
          simp_rw [hwt]
          set sc := fun j' : Fin (n + 1) =>
            (liftLayerForMask layer).score (appendVec (x i) (ax i)) (appendVec (x j') (ax j'))
          set P := Finset.univ.filter (fun j : Fin (n + 1) => ∀ k, sc k ≤ sc j)
          have hPne : P.Nonempty := by
            obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ sc
              ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
            exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hm k (Finset.mem_univ _)⟩⟩
          have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
          calc |∑ j : Fin (n + 1), aha sc j * x j c|
              ≤ ∑ j : Fin (n + 1), |aha sc j * x j c| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (n + 1), (if j ∈ P then (1 : ℝ) / (P.card : ℝ) * |x j c| else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [aha_eq_ite]
                split_ifs with hj
                · rw [abs_mul, abs_of_pos (one_div_pos.mpr hPpos)]
                · simp
            _ ≤ ∑ j : Fin (n + 1), (if j ∈ P then (1 : ℝ) / (P.card : ℝ) * B else 0) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs
                · exact mul_le_mul_of_nonneg_left (hxB j c) (le_of_lt (one_div_pos.mpr hPpos))
                · exact le_rfl
            _ = B := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]
                field_simp [hPpos.ne']
      have harg : (fun _ : Fin 1 => ax i 4) = (fun _ : Fin 1 => B) := funext fun _ => hbi
      rw [harg]
      exact eval_gateByPenalty_bound _ _ B hsum_bound
    · -- At `i > 0`, `b_i = 0` and the perturbed score uniquely selects the masked winner `jStar`.
      have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hbi : ax i 4 = 0 := by
        simp only [ax, maskAuxVec, hi0, ↓reduceIte]; rfl
      have harg : (fun _ : Fin 1 => ax i 4) = (fun _ : Fin 1 => (0 : ℝ)) := by simp [hbi]
      rw [harg, eval_gateByPenalty_zero]
      -- Find the masked winner `j₀ : Fin i.val`.
      cases isRight with
      | false =>
        obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max hipos
          (fun j : Fin i.val => layer.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩))
        have huniq := maskAux_strict_max false (B := B) hM hδ hipos hscM hscGap hm hl
        let jStar : Fin (n + 1) := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
        have hsc_eq : (fun j' : Fin (n + 1) => (liftLayerForMask layer).score
            (appendVec (x i) (ax i)) (appendVec (x j') (ax j'))) =
            fun j' => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3 :=
          funext fun j' => score_liftLayerForMask layer (x i) (x j') (ax i) (ax j')
        have hRHS : (fun c => ∑ j : Fin i.val,
            wtIn (fun j' => layer.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
              x ⟨j.val, j.isLt.trans i.isLt⟩ c) = x jStar := by
          simpa [wtIn] using
            sum_uhaLeft_smul _ (fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩) j₀ hm hl
        dsimp only [liftLayerForMask] at hsc_eq
        rw [hRHS, hsc_eq]
        funext c
        simp only [fstVec, appendVec_castAdd]
        rcases hwtOut with hwt | hwt
        · simp_rw [hwt]
          have hLHS := sum_uhaLeft_smul
            (fun j' : Fin (n + 1) => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3)
            x jStar
            (fun j => if hj : j = jStar then hj ▸ le_rfl else le_of_lt (huniq j hj))
            (fun j hj => huniq j (ne_of_lt hj))
          exact congrFun hLHS c
        · simp_rw [hwt]
          have hLHS := sum_aha_smul_unique
            (fun j' : Fin (n + 1) => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3)
            x jStar huniq
          exact congrFun hLHS c
      | true =>
        obtain ⟨j₀, ⟨hm, hr⟩, _⟩ := existsUnique_rightmost_max hipos
          (fun j : Fin i.val => layer.score (x i) (x ⟨j.val, j.isLt.trans i.isLt⟩))
        have huniq := maskAux_strict_max true (B := B) hM hδ hipos hscM hscGap hm hr
        let jStar : Fin (n + 1) := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
        have hsc_eq : (fun j' : Fin (n + 1) => (liftLayerForMask layer).score
            (appendVec (x i) (ax i)) (appendVec (x j') (ax j'))) =
            fun j' => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3 :=
          funext fun j' => score_liftLayerForMask layer (x i) (x j') (ax i) (ax j')
        have hRHS : (fun c => ∑ j : Fin i.val,
            wtIn (fun j' => layer.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
              x ⟨j.val, j.isLt.trans i.isLt⟩ c) = x jStar := by
          simpa [wtIn] using
            sum_uhaRight_smul _ (fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩) j₀ hm hr
        dsimp only [liftLayerForMask] at hsc_eq
        rw [hRHS, hsc_eq]
        funext c
        simp only [fstVec, appendVec_castAdd]
        rcases hwtOut with hwt | hwt
        · simp_rw [hwt]
          have hLHS := sum_uhaLeft_smul
            (fun j' : Fin (n + 1) => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3)
            x jStar
            (fun j => if hj : j = jStar then hj ▸ le_rfl else le_of_lt (huniq j hj))
            (fun j hj => huniq j (ne_of_lt hj))
          exact congrFun hLHS c
        · simp_rw [hwt]
          have hLHS := sum_aha_smul_unique
            (fun j' : Fin (n + 1) => layer.score (x i) (x j') + ax i 0 * ax j' 1 + ax i 2 * ax j' 3)
            x jStar huniq
          exact congrFun hLHS c

private theorem maskedUHAT_to_unmasked {α : Type*} [Finite α] (isRight : Bool)
    (wtOut : WeightNormalizer)
    (hwtOut : (∀ {k} (x : Fin k → ℝ), wtOut x = uhaLeft x) ∨
      (∀ {k} (x : Fin k → ℝ), wtOut x = aha x))
    {d s : ℕ} (T : Transformer α d s) (hmode : T.layers.AllMode .futureMasked) :
    let wtIn : WeightNormalizer :=
      fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
    ∃ (T' : Transformer α (d + 5) (s + 5)),
      T'.layers.AllMode .unmasked ∧ T'.accepts wtOut = T.accepts wtIn := by
  have := Fintype.ofFinite α
  intro wtIn
  let params (N : ℕ) := stackBounds T.tokenEm T.pe wtIn (N - 1) T.layers
  let T' : Transformer α (d + 5) (s + 5) :=
    { layers := liftStackForMask T.layers
      tokenEm := fun tok => appendVec (T.tokenEm tok) 0
      pe := fun i N => appendVec (T.pe i N)
        (maskAuxVec isRight (params N).1 (params N).2.1 (params N).2.2 N i)
      acceptVec := appendVec T.acceptVec 0 }
  refine ⟨T', allMode_liftStackForMask T.layers, ?_⟩
  ext w
  have hspec := stackBounds_spec T.tokenEm T.pe wtIn w.length T.layers
  have hin : T'.inputSeq w = fun i : Fin (w.length + 1) =>
      appendVec (inputSeqOfFn T.tokenEm T.pe (fun j : Fin w.length => w[j]) i)
        (maskAuxVec isRight (params (w.length + 1)).1 (params (w.length + 1)).2.1
          (params (w.length + 1)).2.2 (w.length + 1) i.val) := by
    funext i c
    simp only [T', Transformer.inputSeq_eq_add, inputSeqOfFn]
    refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) c <;> simp
  have hp : params (w.length + 1) = stackBounds T.tokenEm T.pe wtIn w.length T.layers := by
    simp [params]
  change 0 < dot T'.acceptVec (T'.layers.eval wtOut (T'.inputSeq w) (Fin.last w.length)) ↔
    0 < dot T.acceptVec (T.layers.eval wtIn (T.inputSeq w) (Fin.last w.length))
  rw [hin, inputSeq_eq_ofFn]
  have hev := eval_liftStackForMask isRight T.tokenEm T.pe T.layers hmode w.length
    (params (w.length + 1)).1 (params (w.length + 1)).2.1 (params (w.length + 1)).2.2
    (by rw [hp]; exact hspec.2.1) (by rw [hp]; exact hspec.2.2.1)
    (fun _ => by rw [hp]) (by rw [hp]) (by rw [hp])
    wtOut hwtOut (fun j : Fin w.length => w[j])
  rw [hev]
  simp only [T', dot_appendVec, dot_zero_left, add_zero]
  rfl

/-- **Proposition (`main.tex:454-457`), UHAT part**: Every strict-future-masked UHAT with PEs
can be simulated by an unmasked UHAT with PEs. -/
theorem maskedUHAT_PE_subset_uhat_PE {α : Type*} [Finite α] {L : Language α}
    (h : InMaskedUHAT_PE L) : InUHAT_PE L := by
  obtain ⟨d, s, T, hmode, rfl⟩ := h
  obtain ⟨T', hmode', hacc⟩ :=
    maskedUHAT_to_unmasked false uhaLeft (Or.inl fun _ => rfl) T hmode
  exact ⟨d + 5, s + 5, T', hmode', hacc⟩

/-- Every strict-future-masked rightmost-tie-breaking UHAT with PEs can be simulated by an
unmasked leftmost-tie-breaking UHAT with PEs. -/
theorem rightMaskedUHAT_PE_subset_uhat_PE {α : Type*} [Finite α] {L : Language α}
    (h : InRightMaskedUHAT_PE L) : InUHAT_PE L := by
  obtain ⟨d, s, T, hmode, rfl⟩ := h
  obtain ⟨T', hmode', hacc⟩ :=
    maskedUHAT_to_unmasked true uhaLeft (Or.inl fun _ => rfl) T hmode
  exact ⟨d + 5, s + 5, T', hmode', hacc⟩

/-- Every strict-future-masked rightmost-tie-breaking UHAT with PEs can also be simulated by an
unmasked AHAT with PEs (via strict uniqueness of the perturbed maximizer). -/
theorem rightMaskedUHAT_PE_subset_ahat_PE {α : Type*} [Finite α] {L : Language α}
    (h : InRightMaskedUHAT_PE L) : InAHAT_PE L := by
  obtain ⟨d, s, T, hmode, rfl⟩ := h
  obtain ⟨T', hmode', hacc⟩ :=
    maskedUHAT_to_unmasked true aha (Or.inr fun _ => rfl) T hmode
  exact ⟨d + 5, s + 5, T', hmode', hacc⟩

/-! ### Proposition 1 (`main.tex:454-457`), AHAT bilinear disproof and PL-bias repair -/

/-- **1-layer bilinear disproof for AHAT masking (`main.tex:344, 454-457`)**:
No fixed-dimension `r` bilinear dot-product score `⟨q_i, k_j⟩` can realize the strict-prefix
argmax sets `argmax_j ⟨q_i, k_j⟩ = {0, ..., i - 1}` for all `1 ≤ i < N` when `N ≥ r + 3`. -/
theorem not_exists_bilinear_prefix_argmax {r N : ℕ} (hN : r + 3 ≤ N) :
    ¬ ∃ (q k : Fin N → Fin r → ℝ) (m : Fin N → ℝ),
      ∀ i : Fin N, 0 < i.val →
        (∀ j : Fin N, j < i → dot (q i) (k j) = m i) ∧
        (∀ j : Fin N, i ≤ j → dot (q i) (k j) < m i) := by
  rintro ⟨q, k, m, hspec⟩
  let v : Fin (N - 1) → (Fin (r + 1) → ℝ) := fun i =>
    appendVec (q ⟨i.val + 1, by omega⟩) (fun _ => -m ⟨i.val + 1, by omega⟩)
  let w : Fin (N - 1) → (Fin (r + 1) → ℝ) := fun j =>
    appendVec (k ⟨j.val + 1, by omega⟩) (fun _ => 1)
  have hdot : ∀ i j : Fin (N - 1), dot (v i) (w j) =
      dot (q ⟨i.val + 1, by omega⟩) (k ⟨j.val + 1, by omega⟩) - m ⟨i.val + 1, by omega⟩ := by
    intro i j
    simp only [v, w, dot_appendVec]
    have h1 : dot (fun _ : Fin 1 => -m ⟨i.val + 1, by omega⟩) (fun _ : Fin 1 => (1 : ℝ)) =
        -m ⟨i.val + 1, by omega⟩ := by
      simp [dot_eq_sum]
    rw [h1]
    ring
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    classical
    let S := Finset.univ.filter (fun i : Fin (N - 1) => c i ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let j₀ := S.min' hSne
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hsum0 : dot (∑ i : Fin (N - 1), c i • v i) (w j₀) = 0 := by
      rw [hc, dot_zero_left]
    have hsum_expand : dot (∑ i : Fin (N - 1), c i • v i) (w j₀) =
        ∑ i : Fin (N - 1), c i * dot (v i) (w j₀) := by
      simp only [dot_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    rw [hsum_expand] at hsum0
    have hsingle : ∑ i : Fin (N - 1), c i * dot (v i) (w j₀) = c j₀ * dot (v j₀) (w j₀) := by
      refine Finset.sum_eq_single j₀ (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j₀) h)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hci : c i = 0 := by
          by_contra hci
          exact (not_le_of_gt hlt)
            (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
        rw [hci, zero_mul]
      · have hzero : dot (v i) (w j₀) = 0 := by
          rw [hdot]
          have h1 := (hspec ⟨i.val + 1, by omega⟩ (by simp)).1 ⟨j₀.val + 1, by omega⟩
            (by exact Fin.mk_lt_mk.mpr (by omega))
          linarith
        rw [hzero, mul_zero]
    rw [hsingle] at hsum0
    have hdiag : dot (v j₀) (w j₀) < 0 := by
      rw [hdot]
      have h1 := (hspec ⟨j₀.val + 1, by omega⟩ (by simp)).2 ⟨j₀.val + 1, by omega⟩ le_rfl
      linarith
    exact mul_ne_zero hj₀_ne (ne_of_lt hdiag) hsum0
  have hcard := hlin.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- Lift any bilinear attention layer (unmasked or strict-future-masked) to an unmasked
piecewise-linear-bias layer `PLAttentionLayer (r + 3) (s + 3)` carrying `(K·i, K, b_i)`. -/
private def liftLayerToPL {r s : ℕ} (L : AttentionLayer r s) (mode : MaskMode) :
    PLAttentionLayer (r + 3) (s + 3) where
  A := (L.A.comp (fst r 3)).prod (zero (r + 3) 3)
  B := (L.B.comp (fst r 3)).prod (zero (r + 3) 3)
  bias := match mode with
    | .unmasked => zero ((r + 3) + (r + 3)) 1
    | .futureMasked =>
      -- `-ReLU(pos_j - pos_i + scale_i)`: `pos = aux 0`, `scale = aux 1`.
      let posI : PiecewiseLinear ((r + 3) + (r + 3)) 1 :=
        (proj (0 : Fin 3)).comp ((snd r 3).comp (fst (r + 3) (r + 3)))
      let scaleI : PiecewiseLinear ((r + 3) + (r + 3)) 1 :=
        (proj (1 : Fin 3)).comp ((snd r 3).comp (fst (r + 3) (r + 3)))
      let posJ : PiecewiseLinear ((r + 3) + (r + 3)) 1 :=
        (proj (0 : Fin 3)).comp ((snd r 3).comp (snd (r + 3) (r + 3)))
      ((posJ.add (posI.smul (-1))).add scaleI).reluAll.smul (-1)
  C := match mode with
    | .unmasked =>
      let xOrig := (fst r 3).comp (fst (r + 3) (r + 3))
      let auxI := (snd r 3).comp (fst (r + 3) (r + 3))
      let vOrig := (fst r 3).comp (snd (r + 3) (r + 3))
      (L.C.comp (xOrig.prod vOrig)).prod auxI
    | .futureMasked =>
      let xOrig := (fst r 3).comp (fst (r + 3) (r + 3))
      let auxI := (snd r 3).comp (fst (r + 3) (r + 3))
      let vOrig := (fst r 3).comp (snd (r + 3) (r + 3))
      let bI := (proj (2 : Fin 3)).comp auxI
      let vGated := (gateByPenalty r).comp (vOrig.prod bI)
      (L.C.comp (xOrig.prod vGated)).prod auxI

private def liftStackToPL {d : ℕ} : {s : ℕ} → LayerStack d s → PLLayerStack (d + 3) (s + 3)
  | _, .nil _ => .nil (d + 3)
  | _, .snoc prev layer mode => (liftStackToPL prev).snoc (liftLayerToPL layer mode) .unmasked

private theorem allMode_liftStackToPL {d s : ℕ} (st : LayerStack d s) :
    (liftStackToPL st).AllMode .unmasked := by
  induction st with
  | nil => simp [liftStackToPL, PLLayerStack.allMode_nil]
  | snoc _ _ _ ih => simp [liftStackToPL, PLLayerStack.allMode_snoc, ih]

private def plMaskAuxVec (B M : ℝ) (i : ℕ) : Fin 3 → ℝ :=
  let K : ℝ := 2 * M + 1
  ![K * (i : ℝ), K, if i = 0 then B else 0]

private theorem eval_liftStackToPL {α : Type*} [Fintype α] {d s : ℕ}
    (em : Option α → Fin d → ℝ) (pe : PositionEmbedding d) (st : LayerStack d s) (n : ℕ)
    (B M : ℝ) (hM : 1 ≤ M)
    (hB : (stackBounds em pe aha n st).1 ≤ B)
    (hMst : (stackBounds em pe aha n st).2.1 ≤ M)
    (w : Fin n → α) :
    let ax := fun i : Fin (n + 1) => plMaskAuxVec B M i.val
    (liftStackToPL st).eval aha (fun i => appendVec (inputSeqOfFn em pe w i) (ax i)) =
      fun i => appendVec (st.eval aha (inputSeqOfFn em pe w) i) (ax i) := by
  intro ax
  induction st with
  | nil => rfl
  | snoc prev layer mode ih =>
    have hB_prev : (stackBounds em pe aha n prev).1 ≤ B :=
      le_trans (by simp only [stackBounds]; exact le_max_left _ _) hB
    have hM_prev : (stackBounds em pe aha n prev).2.1 ≤ M :=
      le_trans (by simp only [stackBounds]; exact le_max_left _ _) hMst
    have hprev := ih hB_prev hM_prev
    simp only [liftStackToPL, PLLayerStack.eval_snoc, LayerStack.eval_snoc]
    rw [hprev]
    funext i
    set x := prev.eval aha (inputSeqOfFn em pe w)
    have hxB : ∀ j : Fin (n + 1), ∀ c, |x j c| ≤ B := fun j c =>
      le_trans ((stackBounds_spec em pe aha n prev).2.2.2 w j c) hB_prev
    have hscM : ∀ j : Fin (n + 1), |layer.score (x i) (x j)| ≤ M := fun j =>
      le_trans (stackBounds_snoc_score em pe aha n prev layer mode w i j) hMst
    cases mode with
    | unmasked =>
      have hsc : ∀ j : Fin (n + 1),
          (liftLayerToPL layer .unmasked).score (appendVec (x i) (ax i)) (appendVec (x j) (ax j)) =
            layer.score (x i) (x j) := by
        intro j
        simp [PLAttentionLayer.score_eq_add, AttentionLayer.score_eq_dot, liftLayerToPL,
          dot_appendVec]
      simp only [PLAttentionLayer.eval_unmasked, AttentionLayer.eval_unmasked]
      simp_rw [hsc]
      simp only [liftLayerToPL, eval_prod, eval_comp, eval_fst, eval_snd, fstVec_appendVec,
        sndVec_appendVec]
      congr 1; congr 1; congr 1
      funext c; simp [fstVec]
    | futureMasked =>
      set K : ℝ := 2 * M + 1
      have hK : 0 < K := by linarith
      have hsc : ∀ j : Fin (n + 1),
          (liftLayerToPL layer .futureMasked).score
            (appendVec (x i) (ax i)) (appendVec (x j) (ax j)) =
            layer.score (x i) (x j) - max 0 (K * ((j.val : ℝ) - (i.val : ℝ) + 1)) := by
        intro j
        simp only [PLAttentionLayer.score_eq_add, AttentionLayer.score_eq_dot, liftLayerToPL,
          dot_appendVec, eval_prod, eval_comp, eval_fst, eval_snd, fstVec_appendVec,
          sndVec_appendVec, eval_zero, dot_zero_left, add_zero, eval_smul, eval_reluAll, eval_add,
          eval_proj, neg_one_mul]
        have hlin : ax j 0 + -(ax i 0) + ax i 1 = K * ((j.val : ℝ) - (i.val : ℝ) + 1) := by
          simp only [ax, plMaskAuxVec, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hlin]
        ring
      simp only [PLAttentionLayer.eval_unmasked, AttentionLayer.eval_futureMasked]
      simp_rw [hsc]
      simp only [liftLayerToPL, eval_prod, eval_comp, eval_fst, eval_snd, fstVec_appendVec,
        sndVec_appendVec, eval_proj]
      congr 1; congr 1; congr 1
      by_cases hi0 : i.val = 0
      · have hbi : ax i 2 = B := by
          simp only [ax, plMaskAuxVec, hi0, ↓reduceIte]; rfl
        have hEmpty : (fun c => ∑ j : Fin i.val,
            aha (fun j' => layer.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)) j *
              x ⟨j.val, j.isLt.trans i.isLt⟩ c) = 0 := by
          funext c
          exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
        rw [hEmpty]
        have hsum_bound : ∀ c, |fstVec (fun c' =>
            ∑ j : Fin (n + 1),
              aha (fun j' => layer.score (x i) (x j') -
                max 0 (K * ((j'.val : ℝ) - (i.val : ℝ) + 1))) j *
                appendVec (x j) (ax j) c') c| ≤ B := by
          intro c
          simp only [fstVec, appendVec_castAdd]
          classical
          set sc := fun j' : Fin (n + 1) =>
            layer.score (x i) (x j') - max 0 (K * ((j'.val : ℝ) - (i.val : ℝ) + 1))
          set P := Finset.univ.filter (fun j : Fin (n + 1) => ∀ k, sc k ≤ sc j)
          have hPne : P.Nonempty := by
            obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ sc
              ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
            exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hm k (Finset.mem_univ _)⟩⟩
          have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hPne.card_pos
          calc |∑ j : Fin (n + 1), aha sc j * x j c|
              ≤ ∑ j : Fin (n + 1), |aha sc j * x j c| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin (n + 1), (if j ∈ P then (1 : ℝ) / (P.card : ℝ) * |x j c| else 0) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [aha_eq_ite]
                split_ifs with hj
                · rw [abs_mul, abs_of_pos (one_div_pos.mpr hPpos)]
                · simp
            _ ≤ ∑ j : Fin (n + 1), (if j ∈ P then (1 : ℝ) / (P.card : ℝ) * B else 0) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs
                · exact mul_le_mul_of_nonneg_left (hxB j c) (le_of_lt (one_div_pos.mpr hPpos))
                · exact le_rfl
            _ = B := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  Finset.sum_const, nsmul_eq_mul]
                field_simp [hPpos.ne']
        have harg : (fun _ : Fin 1 => ax i 2) = (fun _ : Fin 1 => B) := by simp [hbi]
        rw [harg, eval_gateByPenalty_bound _ _ B hsum_bound]
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hbi : ax i 2 = 0 := by
          simp only [ax, plMaskAuxVec, hi0, ↓reduceIte]; rfl
        have harg : (fun _ : Fin 1 => ax i 2) = (fun _ : Fin 1 => (0 : ℝ)) := by simp [hbi]
        rw [harg, eval_gateByPenalty_zero]
        -- Bias is `0` for `j < i` and `≤ -K` for `j ≥ i`, strictly below any `j' < i`.
        classical
        set scFull := fun j' : Fin (n + 1) =>
          layer.score (x i) (x j') - max 0 (K * ((j'.val : ℝ) - (i.val : ℝ) + 1))
        set scMask := fun j' : Fin i.val =>
          layer.score (x i) (x ⟨j'.val, j'.isLt.trans i.isLt⟩)
        have hsc_lt : ∀ j : Fin (n + 1), j.val < i.val →
            scFull j = layer.score (x i) (x j) := by
          intro j hj
          have hle : (j.val : ℝ) - (i.val : ℝ) + 1 ≤ 0 := by
            have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hj
            linarith
          have hmul : K * ((j.val : ℝ) - (i.val : ℝ) + 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK) hle
          simp [scFull, max_eq_left hmul]
        have hsc_ge : ∀ j : Fin (n + 1), i.val ≤ j.val →
            ∀ j' : Fin (n + 1), j'.val < i.val → scFull j < scFull j' := by
          intro j hj j' hj'
          rw [hsc_lt j' hj']
          have hge1 : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) + 1 := by
            have : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
            linarith
          have hmax_ge : K ≤ max 0 (K * ((j.val : ℝ) - (i.val : ℝ) + 1)) :=
            le_trans (by nlinarith) (le_max_right _ _)
          have h1 := (abs_le.mp (hscM j)).2
          have h2 := (abs_le.mp (hscM j')).1
          simp only [scFull]
          linarith
        let PFull := Finset.univ.filter (fun j : Fin (n + 1) => ∀ k, scFull k ≤ scFull j)
        let PMask := Finset.univ.filter (fun j : Fin i.val => ∀ k, scMask k ≤ scMask j)
        let emb : Fin i.val ↪ Fin (n + 1) :=
          ⟨fun j => ⟨j.val, j.isLt.trans i.isLt⟩,
            fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)⟩
        have hP_eq : PFull = PMask.map emb := by
          ext j
          simp only [PFull, PMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            emb]
          constructor
          · intro hmax
            have hjlt : j.val < i.val := by
              by_contra hge
              have := hsc_ge j (not_lt.mp hge) ⟨0, Nat.succ_pos n⟩ hipos
              linarith [hmax ⟨0, Nat.succ_pos n⟩]
            refine ⟨⟨j.val, hjlt⟩, fun k => ?_, rfl⟩
            have h1 := hmax ⟨k.val, k.isLt.trans i.isLt⟩
            rw [hsc_lt ⟨k.val, k.isLt.trans i.isLt⟩ k.isLt, hsc_lt j hjlt] at h1
            exact h1
          · rintro ⟨j', hj', rfl⟩ k
            change scFull k ≤ scFull ⟨j'.val, j'.isLt.trans i.isLt⟩
            by_cases hk : k.val < i.val
            · rw [hsc_lt k hk, hsc_lt ⟨j'.val, j'.isLt.trans i.isLt⟩ j'.isLt]
              exact hj' ⟨k.val, hk⟩
            · exact le_of_lt (hsc_ge k (not_lt.mp hk) ⟨j'.val, j'.isLt.trans i.isLt⟩ j'.isLt)
        funext c
        simp only [fstVec, appendVec_castAdd, aha_eq_ite, ite_mul, zero_mul]
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        change ∑ j ∈ PFull, (1 : ℝ) / (PFull.card : ℝ) * x j c =
          ∑ j ∈ PMask, (1 : ℝ) / (PMask.card : ℝ) * x (emb j) c
        rw [hP_eq, Finset.sum_map, Finset.card_map]

/-- **Sharp repair of Proposition 1 (`main.tex:454-457`), AHAT part**:
Every mixed/masked AHAT with PEs can be simulated layer-for-layer by an unmasked AHAT with PEs
once the scoring function is allowed a piecewise linear pairwise bias `⟨A u, B v⟩ + bias(u, v)`. -/
theorem mixedAHAT_PE_subset_plAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : InMixedAHAT_PE L) : InPLAHAT_PE L := by
  have := Fintype.ofFinite α
  obtain ⟨d, s, T, rfl⟩ := h
  let params (N : ℕ) := stackBounds T.tokenEm T.pe aha (N - 1) T.layers
  let T' : PLTransformer α (d + 3) (s + 3) :=
    { layers := liftStackToPL T.layers
      tokenEm := fun tok => appendVec (T.tokenEm tok) 0
      pe := fun i N => appendVec (T.pe i N)
        (plMaskAuxVec (params N).1 (params N).2.1 i)
      acceptVec := appendVec T.acceptVec 0 }
  refine ⟨d + 3, s + 3, T', allMode_liftStackToPL T.layers, ?_⟩
  ext w
  have hspec := stackBounds_spec T.tokenEm T.pe aha w.length T.layers
  have hp : params (w.length + 1) = stackBounds T.tokenEm T.pe aha w.length T.layers := by
    simp [params]
  have hin : T'.inputSeq w = fun i : Fin (w.length + 1) =>
      appendVec (inputSeqOfFn T.tokenEm T.pe (fun j : Fin w.length => w[j]) i)
        (plMaskAuxVec (params (w.length + 1)).1 (params (w.length + 1)).2.1 i.val) := by
    funext i c
    simp only [T', PLTransformer.inputSeq_eq_add, inputSeqOfFn]
    refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) c <;> simp
  change 0 < dot T'.acceptVec (T'.layers.eval aha (T'.inputSeq w) (Fin.last w.length)) ↔
    0 < dot T.acceptVec (T.layers.eval aha (T.inputSeq w) (Fin.last w.length))
  rw [hin, inputSeq_eq_ofFn]
  have hev := eval_liftStackToPL T.tokenEm T.pe T.layers w.length
    (params (w.length + 1)).1 (params (w.length + 1)).2.1
    (by rw [hp]; exact hspec.2.1) (by rw [hp]) (by rw [hp])
    (fun j : Fin w.length => w[j])
  rw [hev]
  simp only [T', dot_appendVec, dot_zero_left, add_zero]

/-- Specialization of `mixedAHAT_PE_subset_plAHAT_PE` to strict-future-masked AHAT with PEs. -/
theorem maskedAHAT_PE_subset_plAHAT_PE {α : Type*} [Finite α] {L : Language α}
    (h : InMaskedAHAT_PE L) : InPLAHAT_PE L :=
  mixedAHAT_PE_subset_plAHAT_PE (let ⟨d, s, T, _, hL⟩ := h; ⟨d, s, T, hL⟩)

/-! ### Corollary 2 (`main.tex:596-598`): `Palindrome ∈ UHAT with PEs` -/

/-- **Corollary (`main.tex:596-598`)**: For every finite alphabet `α`, the palindrome language
`{ w ∈ α* | w = w.reverse }` is recognized by an unmasked UHAT with PEs. -/
theorem palindrome_mem_uhat_PE {α : Type*} [Finite α] :
    InUHAT_PE (palindromeLang α) := by
  classical
  have := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let M : ℝ := (Fintype.card α : ℝ) + 1
  let code : Option α → ℝ
    | some a => ((e a).val : ℝ) + 1
    | none => 0
  -- Dimension 6 input:
  -- 0: token code, 1: 2 * mirror(i), 2: i, 3: -i^2, 4: 1, 5: isEOS
  let em : Option α → Fin 6 → ℝ := fun tok => ![code tok, 0, 0, 0, 0, 0]
  let pe : PositionEmbedding 6 := fun i N =>
    let n := N - 1
    ![0,
      if i < n then 2 * ((n - 1 - i : ℕ) : ℝ) else 0,
      (i : ℝ),
      -((i : ℝ) ^ 2),
      1,
      if i = n then 1 else 0]
  -- Layer 1 (6 -> 2): mirror lookup via score `2 * mirror(i) * j - j^2`, outputs `(mismatch, 1)`.
  let layer1 : AttentionLayer 6 2 :=
    { A := ofLinear (fun r k =>
        if r = 2 ∧ k = 1 then 1 else if r = 3 ∧ k = 4 then 1 else 0)
      B := ofLinear (fun r k =>
        if r = 2 ∧ k = 2 then 1 else if r = 3 ∧ k = 3 then 1 else 0)
      C :=
        let x0 := (proj (0 : Fin 6)).comp (fst 6 6)
        let x5 := (proj (5 : Fin 6)).comp (fst 6 6)
        let v0 := (proj (0 : Fin 6)).comp (snd 6 6)
        let diffPos := (x0.add (v0.smul (-1))).reluAll
        let diffNeg := (v0.add (x0.smul (-1))).reluAll
        let absDiff := diffPos.add diffNeg
        let mismatch := (absDiff.add (x5.smul (-M))).reluAll
        mismatch.prod (const (fun _ : Fin 1 => (1 : ℝ))) }
  -- Layer 2 (2 -> 1): global max of `mismatch_j`, outputs `1/2 - max_mismatch`.
  let layer2 : AttentionLayer 2 1 :=
    { A := ofLinear (fun r k => if r = 0 ∧ k = 1 then 1 else 0)
      B := ofLinear (fun r k => if r = 0 ∧ k = 0 then 1 else 0)
      C := ((proj (0 : Fin 2)).comp (snd 2 2)).smul (-1) |>
          fun f => f.add (const (fun _ => (1 / 2 : ℝ))) }
  let T : Transformer α 6 1 :=
    { layers := ((LayerStack.nil 6).snoc layer1 .unmasked).snoc layer2 .unmasked
      tokenEm := em
      pe := pe
      acceptVec := ![1] }
  refine ⟨6, 1, T, by simp [T, LayerStack.allMode_snoc, LayerStack.allMode_nil], ?_⟩
  ext w
  change 0 < dot T.acceptVec (T.layers.eval uhaLeft (T.inputSeq w) (Fin.last w.length)) ↔
    w = w.reverse
  set n := w.length
  -- Evaluate input sequence coordinates cleanly.
  have hin : ∀ i : Fin (n + 1),
      T.inputSeq w i =
        ![if h : i.val < n then code (some (w[i.val]'h)) else 0,
          if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0,
          (i.val : ℝ),
          -((i.val : ℝ) ^ 2),
          1,
          if i.val = n then 1 else 0] := by
    intro i
    funext c
    simp only [T, Transformer.inputSeq_eq_add, em, pe, Nat.add_sub_cancel]
    by_cases hi : i.val < n
    · have hne : i.val ≠ n := ne_of_lt hi
      fin_cases c <;> simp [hi, hne, code, n]
    · have heq : i.val = n := by omega
      fin_cases c <;> simp [heq, code, n]
  -- Evaluate Layer 1 scores and outputs.
  have hsc1 : ∀ i j : Fin (n + 1),
      layer1.score (T.inputSeq w i) (T.inputSeq w j) =
        (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
          (j.val : ℝ) ^ 2 := by
    intro i j
    simp [AttentionLayer.score_eq_dot, layer1, dot_eq_sum, Fin.sum_univ_six, hin]
    ring
  have hL1 : ∀ i : Fin (n + 1),
      layer1.eval uhaLeft .unmasked (T.inputSeq w) i =
        ![if h : i.val < n then
            |code (some (w[i.val]'h)) - code (some (w[n - 1 - i.val]'(by omega)))|
          else 0,
          1] := by
    intro i
    simp only [AttentionLayer.eval_unmasked, hsc1]
    by_cases hi : i.val < n
    · let j₀ : Fin (n + 1) := ⟨n - 1 - i.val, by omega⟩
      have hj₀_lt : j₀.val < n := by simp [j₀]; omega
      have huniq : ∀ j : Fin (n + 1), j ≠ j₀ →
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
            (j.val : ℝ) ^ 2 <
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j₀.val : ℝ) -
            (j₀.val : ℝ) ^ 2 := by
        intro j hjne
        simp only [hi, ↓reduceIte, j₀]
        have hneR : (j.val : ℝ) ≠ ((n - 1 - i.val : ℕ) : ℝ) := by
          intro h; exact hjne (Fin.ext (by exact_mod_cast h))
        have hsq : 0 < ((j.val : ℝ) - ((n - 1 - i.val : ℕ) : ℝ)) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr hneR)
        linarith
      have hle_j₀ : ∀ j : Fin (n + 1),
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
            (j.val : ℝ) ^ 2 ≤
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j₀.val : ℝ) -
            (j₀.val : ℝ) ^ 2 := by
        intro j
        by_cases h : j = j₀
        · subst h; exact le_rfl
        · exact le_of_lt (huniq j h)
      have hv := sum_uhaLeft_smul
        (fun j : Fin (n + 1) =>
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
            (j.val : ℝ) ^ 2)
        (T.inputSeq w) j₀ hle_j₀ (fun j hj => huniq j (ne_of_lt hj))
      rw [hv]
      funext c
      fin_cases c
      · change (layer1.C.eval (appendVec (T.inputSeq w i) (T.inputSeq w j₀))) (Fin.castAdd 1 0) =
          if h : i.val < n then
            |code (some (w[i.val]'h)) - code (some (w[n - 1 - i.val]'(by omega)))|
          else 0
        have hne : i.val ≠ n := ne_of_lt hi
        simp only [layer1, eval_prod, appendVec_castAdd, eval_reluAll, eval_add, eval_smul,
          eval_comp, eval_proj, eval_fst, eval_snd, fstVec_appendVec, sndVec_appendVec,
          hin, hi, hj₀_lt, hne, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val, mul_zero, add_zero, neg_one_mul]
        have habs : max 0 (code (some (w[i.val]'hi)) + -code (some (w[n - 1 - i.val]'hj₀_lt))) +
            max 0 (code (some (w[n - 1 - i.val]'hj₀_lt)) + -code (some (w[i.val]'hi))) =
            |code (some (w[i.val]'hi)) - code (some (w[n - 1 - i.val]'hj₀_lt))| := by
          rcases le_total (code (some (w[i.val]'hi))) (code (some (w[n - 1 - i.val]'hj₀_lt)))
            with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith),
              abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_right (by linarith), max_eq_left (by linarith),
              abs_of_nonneg (by linarith)]; ring
        rw [habs, max_eq_right (abs_nonneg _)]
      · change (layer1.C.eval (appendVec (T.inputSeq w i) (T.inputSeq w j₀)))
            (Fin.natAdd 1 (0 : Fin 1)) = 1
        simp only [layer1, eval_prod, appendVec_natAdd, eval_const]
    · have hin_eq : i.val = n := by omega
      let j₀ : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
      have hmax : ∀ j : Fin (n + 1),
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
            (j.val : ℝ) ^ 2 ≤
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j₀.val : ℝ) -
            (j₀.val : ℝ) ^ 2 := by
        intro j; simp only [hi, ↓reduceIte, zero_mul, j₀, Nat.cast_zero]; nlinarith
      have hleft : ∀ j : Fin (n + 1), j < j₀ →
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j.val : ℝ) -
            (j.val : ℝ) ^ 2 <
          (if i.val < n then 2 * ((n - 1 - i.val : ℕ) : ℝ) else 0) * (j₀.val : ℝ) -
            (j₀.val : ℝ) ^ 2 := fun j hj => absurd hj (Fin.not_lt_zero _)
      have hv := sum_uhaLeft_smul _ (T.inputSeq w) j₀ hmax hleft
      rw [hv]
      funext c
      fin_cases c
      · change (layer1.C.eval (appendVec (T.inputSeq w i) (T.inputSeq w j₀))) (Fin.castAdd 1 0) =
          if h : i.val < n then
            |code (some (w[i.val]'h)) - code (some (w[n - 1 - i.val]'(by omega)))|
          else 0
        simp only [layer1, eval_prod, appendVec_castAdd, eval_reluAll, eval_add, eval_smul,
          eval_comp, eval_proj, eval_fst, eval_snd, fstVec_appendVec, sndVec_appendVec,
          hin, hin_eq, lt_irrefl, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val,
          neg_one_mul, mul_one, j₀, zero_add, neg_zero, add_zero]
        have hbound : max (0 : ℝ) (-(if h : 0 < n then code (some (w[0]'h)) else 0)) +
            max (0 : ℝ) (if h : 0 < n then code (some (w[0]'h)) else 0) ≤ M := by
          split_ifs with h0
          · have hc0 : (0 : ℝ) ≤ code (some (w[0]'h0)) := by simp only [code]; positivity
            have hcM : code (some (w[0]'h0)) ≤ M := by
              simp only [code, M]
              have : ((e (w[0]'h0)).val : ℝ) ≤ (Fintype.card α : ℝ) := by
                exact_mod_cast le_of_lt (e (w[0]'h0)).isLt
              linarith
            have h1 : max (0 : ℝ) (-(code (some (w[0]'h0)))) = 0 := max_eq_left (by linarith)
            have h2 : max (0 : ℝ) (code (some (w[0]'h0))) = code (some (w[0]'h0)) :=
              max_eq_right hc0
            linarith
          · simp only [M, neg_zero, max_self, add_zero]; positivity
        rw [max_eq_left (by linarith)]
      · change (layer1.C.eval (appendVec (T.inputSeq w i) (T.inputSeq w j₀)))
            (Fin.natAdd 1 (0 : Fin 1)) = 1
        simp only [layer1, eval_prod, appendVec_natAdd, eval_const]
  -- Evaluate Layer 2 at `Fin.last n`.
  set mm : Fin (n + 1) → ℝ := fun j =>
    if h : j.val < n then
      |code (some (w[j.val]'h)) - code (some (w[n - 1 - j.val]'(by omega)))|
    else 0
  set y1 := layer1.eval uhaLeft .unmasked (T.inputSeq w)
  have hsc2 : ∀ j : Fin (n + 1), layer2.score (y1 (Fin.last n)) (y1 j) = mm j := by
    intro j
    simp [AttentionLayer.score_eq_dot, layer2, y1, hL1, dot_eq_sum, Fin.sum_univ_two, mm]
  obtain ⟨jMax, ⟨hMax, hLeft⟩, _⟩ := existsUnique_leftmost_max (Nat.succ_pos n) mm
  have hL2 : (T.layers.eval uhaLeft (T.inputSeq w) (Fin.last n)) 0 = 1 / 2 - mm jMax := by
    change (layer2.eval uhaLeft .unmasked y1 (Fin.last n)) 0 = _
    simp only [AttentionLayer.eval_unmasked, hsc2]
    have hv := sum_uhaLeft_smul mm y1 jMax hMax hLeft
    rw [hv]
    simp only [layer2, eval_add, eval_smul, eval_comp, eval_proj, eval_snd, sndVec_appendVec,
      eval_const, y1, hL1, Matrix.cons_val_zero, neg_one_mul]
    ring
  have hdot : dot T.acceptVec (T.layers.eval uhaLeft (T.inputSeq w) (Fin.last n)) =
      1 / 2 - mm jMax := by
    simp only [dot_eq_sum, Fin.sum_univ_one, hL2]
    change (1 : ℝ) * (1 / 2 - mm jMax) = 1 / 2 - mm jMax
    ring
  rw [hdot]
  have hcode_inj : ∀ a b : α, code (some a) = code (some b) ↔ a = b := by
    intro a b
    simp only [code]
    constructor
    · intro h
      have hv : (e a).val = (e b).val := by exact_mod_cast (add_right_cancel h)
      exact e.injective (Fin.ext hv)
    · rintro rfl; rfl
  have hcode_gap : ∀ a b : α, a ≠ b → 1 ≤ |code (some a) - code (some b)| := by
    intro a b hab
    have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
    simp only [code]
    have : (1 : ℝ) ≤ |((e a).val : ℝ) - ((e b).val : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hltR : ((e a).val : ℝ) + 1 ≤ ((e b).val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hgtR : ((e b).val : ℝ) + 1 ≤ ((e a).val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have heq : ((e a).val : ℝ) + 1 - (((e b).val : ℝ) + 1) = ((e a).val : ℝ) - ((e b).val : ℝ) :=
      by ring
    rw [heq]; exact this
  constructor
  · intro hpos
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    have hle := hMax ⟨i, by omega⟩
    have hlt : mm ⟨i, by omega⟩ < 1 / 2 := by linarith
    have hi_n : i < n := hi₁
    simp only [mm, hi_n, ↓reduceDIte] at hlt
    have heq : w[i]'hi₁ = w[n - 1 - i]'(by omega) := by
      by_contra hne
      linarith [hcode_gap _ _ hne]
    rw [List.getElem_reverse]
    exact heq
  · intro hrev
    have hmm0 : ∀ j : Fin (n + 1), mm j = 0 := by
      intro j
      simp only [mm]
      split_ifs with hj
      · have hget : w[j.val]'hj = w[n - 1 - j.val]'(by omega) := by
          have := congrArg (fun l : List α => l[j.val]?) hrev
          simp only [List.getElem?_eq_getElem hj, List.getElem?_reverse (by omega)] at this
          rw [List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        simp [hget]
      · rfl
    rw [hmm0 jMax]
    norm_num

end Papers.arxiv_2509_24024
