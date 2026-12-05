module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02270.Architecture
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Structural Lemmas for Transformer Blocks

This module formalizes, under standard Lean axioms, the structural lemmas for self-attention and
feed-forward layers in Section 4.2 of Albert Alcalde, Giovanni Fantuzzi, and Enrique Zuazua,
*Exact Sequence Interpolation with Transformers* (`arXiv:2502.02270v4`).

## Main declarations

* `IsLeader`, `isLeader_iff`,
  `SALayer.evalHardmax_eq_self_of_isLeader`: leader token indices whose
  hardmax cluster is a singleton and their invariance under self-attention with
  $V = (1 - \rho) I_d$.
* `closedConvexHull`,
  `closedConvexHull_eq_convexHull`,
  `extremeTokens`, `extremeTokens_subset_range`,
  `exists_mem_extremeTokens`,
  `mem_extremeTokens_add_const_iff`: closed convex hulls
  $\overline{\mathrm{co}}(X)$ and extreme tokens $\mathrm{ext}\,\overline{\mathrm{co}}(X)$ of
  finite token sequences.
* `exists_norm_sub_lt_and_inner_ne_zero`: finite hyperplane avoidance in
  arbitrary Euclidean balls around a reference vector.
* `exists_matrix_isLeader_iff_mem_extremeTokens`,
  `exists_rankOne_isLeader_of_mem_extremeTokens`: characterization of
  leader tokens as extreme points of the closed convex hull, with explicit rank-one realization.
* `exists_single_leader_direction`: simultaneous strict separation of a
  unique leader per sequence while prescribing a chosen extreme leader in one sequence.
* `exists_ff_choose_leader`: combining a width-1 feed-forward translation
  with a rank-one self-attention matrix $v v^\top$ to force all tokens in each sequence to attend
  uniquely to the chosen leader.
* `exists_hat_ff_layer`,
  `exists_hat_ff_layer_finset`: width-3 ReLU "hat function" feed-forward
  layers moving a single designated token to an arbitrary target while fixing all other tokens in a
  finite set.
* `exists_ff_combo_w4_shift_after_hat`,
  `exists_ff_combo_w4_hat_after_shift`,
  `exists_ff_combo_w4`: width-4 feed-forward concatenation of a width-3 hat layer and a width-1
  constant-shift layer in both composition orders.

## Source correspondence

* Section 4.2: `IsLeader`, `isLeader_def`, `isLeader_iff`,
  `SALayer.evalHardmax_eq_self_of_isLeader`, `closedConvexHull`, `closedConvexHull_def`,
  `closedConvexHull_eq_convexHull`, `extremeTokens`, `extremeTokens_def`,
  `extremeTokens_subset_range`, `exists_mem_extremeTokens`, `mem_extremeTokens_add_const_iff`.
* Lemma 4.5: `exists_matrix_isLeader_iff_mem_extremeTokens`,
  `exists_rankOne_isLeader_of_mem_extremeTokens`.
* Lemma 4.6: `exists_single_leader_direction`.
* Lemma 4.7:
  `exists_ff_choose_leader`.
* Lemma 4.8: `exists_hat_ff_layer`, `exists_hat_ff_layer_finset`.
* Lemma 4.9: `exists_ff_combo_w4_shift_after_hat`,
  `exists_ff_combo_w4_hat_after_shift`, `exists_ff_combo_w4`.

## Formalization notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix BigOperators Pointwise

namespace Papers.arxiv_2502_02270

/-! ### Leader Tokens, Closed Convex Hulls, and Extreme Points -/

/-- A token index `i` is a leader of sequence `X` under attention matrix `A` when its hardmax
attention cluster is the singleton `{i}`. -/
def IsLeader {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) : Prop :=
  hardmaxCluster X A i = {i}

/-- Definitional unfolding of `IsLeader`. -/
theorem isLeader_def {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    IsLeader X A i ↔ hardmaxCluster X A i = {i} := Iff.rfl

/-- Index `i` is a leader of `X` under `A` if and only if `X i` strictly maximizes
`ℓ ↦ ⟪matVec A (X i), X ℓ⟫` over all `ℓ ≠ i`. -/
@[simp] theorem isLeader_iff {d n : ℕ} (X : TokenSeq d n) (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) :
    IsLeader X A i ↔
      ∀ ℓ : Fin n, ℓ ≠ i → ⟪matVec A (X i), X ℓ⟫ < ⟪matVec A (X i), X i⟫ :=
  hardmaxCluster_eq_singleton_iff X A i i

/-- If `p.V = (1 - p.ρ) • 1` and `i` is a leader of `X` under `p.A`, then hardmax self-attention
leaves token `X i` fixed. -/
theorem SALayer.evalHardmax_eq_self_of_isLeader {d n : ℕ} (p : SALayer d) (X : TokenSeq d n)
    {i : Fin n} (hV : p.V = (1 - p.ρ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hlead : IsLeader X p.A i) : p.evalHardmax X i = X i := by
  rw [p.evalHardmax_apply_of_singleton X ((isLeader_def X p.A i).mp hlead), hV, matVec_smul,
    matVec_one, ← add_smul, add_sub_cancel, one_smul]

/-- The closed convex hull $\overline{\mathrm{co}}(X)$ of the tokens of a sequence $X$. -/
def closedConvexHull {d n : ℕ} (X : TokenSeq d n) : Set (Token d) :=
  closure (convexHull ℝ (Set.range X))

/-- Definitional unfolding of `closedConvexHull`. -/
theorem closedConvexHull_def {d n : ℕ} (X : TokenSeq d n) :
    closedConvexHull X = closure (convexHull ℝ (Set.range X)) := rfl

/-- Because a token sequence has finite range, its closed convex hull coincides with its convex
hull. -/
@[simp] theorem closedConvexHull_eq_convexHull {d n : ℕ} (X : TokenSeq d n) :
    closedConvexHull X = convexHull ℝ (Set.range X) :=
  ((Set.finite_range X).isClosed_convexHull ℝ).closure_eq

/-- The set of extreme points $\mathrm{ext}\,\overline{\mathrm{co}}(X)$ of the closed convex hull
of a token sequence $X$. -/
def extremeTokens {d n : ℕ} (X : TokenSeq d n) : Set (Token d) :=
  (closedConvexHull X).extremePoints ℝ

/-- Definitional unfolding of `extremeTokens`. -/
theorem extremeTokens_def {d n : ℕ} (X : TokenSeq d n) :
    extremeTokens X = (closedConvexHull X).extremePoints ℝ := rfl

/-- Every extreme point of $\overline{\mathrm{co}}(X)$ is a token belonging to `Set.range X`. -/
theorem extremeTokens_subset_range {d n : ℕ} (X : TokenSeq d n) :
    extremeTokens X ⊆ Set.range X := by
  rw [extremeTokens_def, closedConvexHull_eq_convexHull]
  exact extremePoints_convexHull_subset

/-- Every non-empty token sequence contains at least one extreme token. -/
theorem exists_mem_extremeTokens {d n : ℕ} [NeZero n] (X : TokenSeq d n) :
    ∃ i : Fin n, X i ∈ extremeTokens X := by
  have hne : (closedConvexHull X).Nonempty :=
    ⟨X 0, subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)⟩
  have hcomp : IsCompact (closedConvexHull X) := by
    rw [closedConvexHull_eq_convexHull]
    exact (Set.finite_range X).isCompact_convexHull ℝ
  obtain ⟨x, hx⟩ := hcomp.extremePoints_nonempty hne
  obtain ⟨i, rfl⟩ := extremeTokens_subset_range X hx
  exact ⟨i, hx⟩

/-- Extremality of a token is invariant under translating every token of the sequence by a fixed
vector. -/
theorem mem_extremeTokens_add_const_iff {d n : ℕ} (X : TokenSeq d n) (w : Token d) (i : Fin n) :
    X i + w ∈ extremeTokens (fun ℓ ↦ X ℓ + w) ↔ X i ∈ extremeTokens X := by
  rw [extremeTokens_def, closedConvexHull_eq_convexHull, extremeTokens_def,
    closedConvexHull_eq_convexHull]
  have hrange : Set.range (fun ℓ ↦ X ℓ + w) = w +ᵥ Set.range X := by
    ext z
    simp [Set.mem_vadd_set, add_comm]
  rw [hrange, convexHull_vadd]
  simp only [mem_extremePoints_iff_left, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨by simpa [add_comm] using hx, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have h1 := h (w + x₁) ⟨x₁, hx₁, rfl⟩ (w + x₂) ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, ?_⟩
    · exact add_left_cancel (h1.trans (add_comm _ _))
    · calc a • (w + x₁) + b • (w + x₂)
          = (a + b) • w + (a • x₁ + b • x₂) := by simp only [smul_add, add_smul]; abel
        _ = w + X i := by rw [hab, one_smul, hcomb]
        _ = X i + w := add_comm _ _
  · rintro ⟨hx, h⟩
    refine ⟨⟨X i, hx, add_comm _ _⟩, fun y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩ ⟨a, b, ha, hb, hab,
        hcomb⟩ ↦ ?_⟩
    have h1 := h x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, ?_⟩
    · rw [← hy₁, h1, add_comm]
    · apply add_left_cancel (a := w)
      calc w + (a • x₁ + b • x₂)
          = (a + b) • w + (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = a • (w + x₁) + b • (w + x₂) := by simp only [smul_add, add_smul]; abel
        _ = a • y₁ + b • y₂ := by rw [hy₁, hy₂]
        _ = X i + w := hcomb
        _ = w + X i := add_comm _ _

/-! ### Finite Hyperplane Avoidance and Perturbation Helpers -/

private lemma exists_pos_lt_add_mul_ne_zero {ι : Type*} [Finite ι]
    (a b : ι → ℝ) (hab : ∀ k : ι, a k ≠ 0 ∨ b k ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∀ k : ι, a k + t * b k ≠ 0 := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter (fun k : ι ↦ a k ≠ 0)
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ k ∈ S, m ≤ |a k| := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun k ↦ |a k|), ?_, fun k hk ↦ Finset.inf'_le _ hk⟩
      rw [Finset.lt_inf'_iff]
      intro k hk
      exact abs_pos.mpr (Finset.mem_filter.mp hk).2
    · exact ⟨1, one_pos, fun k hk ↦ False.elim (hS ⟨k, hk⟩)⟩
  obtain ⟨m, hmpos, hmle⟩ := hm
  let G : ℝ := 1 + ∑ k : ι, |b k|
  have hGpos : 0 < G := by
    have hsum : 0 ≤ ∑ k : ι, |b k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    linarith
  have hGgt : ∀ k : ι, |b k| < G := fun k ↦ by
    have hle : |b k| ≤ ∑ j : ι, |b j| :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (b j)) (Finset.mem_univ k)
    linarith
  let t : ℝ := min (ε / 2) (m / (2 * G))
  have htpos : 0 < t := lt_min (half_pos hε) (div_pos hmpos (mul_pos two_pos hGpos))
  refine ⟨t, htpos, (min_le_left _ _).trans_lt (half_lt_self hε), fun k ↦ ?_⟩
  by_cases hak : a k = 0
  · have hbk : b k ≠ 0 := (hab k).resolve_left (not_not.mpr hak)
    rw [hak, zero_add]
    exact mul_ne_zero htpos.ne' hbk
  · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hak⟩
    have htle : t ≤ m / (2 * G) := min_le_right _ _
    have hmul : |t * b k| < |a k| := by
      rw [abs_mul, abs_of_pos htpos]
      calc t * |b k| ≤ (m / (2 * G)) * |b k| := mul_le_mul_of_nonneg_right htle (abs_nonneg _)
        _ < (m / (2 * G)) * G :=
          mul_lt_mul_of_pos_left (hGgt k) (div_pos hmpos (mul_pos two_pos hGpos))
        _ = m / 2 := by field_simp [hGpos.ne']
        _ < m := half_lt_self hmpos
        _ ≤ |a k| := hmle k hkS
    intro hzero
    have heq : a k = -(t * b k) := eq_neg_of_add_eq_zero_left hzero
    have habseq : |a k| = |t * b k| := by rw [heq, abs_neg]
    linarith

private lemma exists_inner_ne_zero_on_finset {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → Token d) (hw : ∀ k ∈ S, w k ≠ 0) :
    ∃ u : Token d, ∀ k ∈ S, ⟪u, w k⟫ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun k hk ↦ False.elim (Finset.notMem_empty k hk)⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)
    by_cases hua : ⟪u, w a⟫ = 0
    · have hwa : w a ≠ 0 := hw a (Finset.mem_insert_self a s)
      obtain ⟨t, htpos, _, ht⟩ := exists_pos_lt_add_mul_ne_zero
        (fun k : ↥s ↦ ⟪u, w k.1⟫) (fun k : ↥s ↦ ⟪w a, w k.1⟫)
        (fun k ↦ Or.inl (hu k.1 k.2)) 1 one_pos
      refine ⟨u + t • w a, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · rw [inner_add_left, inner_smul_left, hua, zero_add]
        exact mul_ne_zero htpos.ne' (real_inner_self_pos.mpr hwa).ne'
      · rw [inner_add_left, inner_smul_left]
        exact ht ⟨k, hks⟩
    · refine ⟨u, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hua
      · exact hu k hks

/-- Given a finite family of nonzero vectors `w : ι → Token d`, any center `v₀ : Token d`, and
radius `δ > 0`, there exists `v : Token d` satisfying `‖v - v₀‖ < δ` and `⟪v, w k⟫ ≠ 0` for all
`k : ι`. -/
theorem exists_norm_sub_lt_and_inner_ne_zero {d : ℕ} {ι : Type*} [Finite ι]
    (w : ι → Token d) (hw : ∀ k : ι, w k ≠ 0) (v₀ : Token d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : Token d, ‖v - v₀‖ < δ ∧ ∀ k : ι, ⟪v, w k⟫ ≠ 0 := by
  have hfin : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, hu⟩ := exists_inner_ne_zero_on_finset Finset.univ w fun k _ ↦ hw k
  have hu' : ∀ k : ι, ⟪u, w k⟫ ≠ 0 := fun k ↦ hu k (Finset.mem_univ k)
  let B : ℝ := δ / (‖u‖ + 1)
  have hBpos : 0 < B := div_pos hδ (by linarith [norm_nonneg u])
  obtain ⟨t, htpos, htlt, ht⟩ := exists_pos_lt_add_mul_ne_zero
    (fun k ↦ ⟪v₀, w k⟫) (fun k ↦ ⟪u, w k⟫) (fun k ↦ Or.inr (hu' k)) B hBpos
  refine ⟨v₀ + t • u, ?_, fun k ↦ ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    calc t * ‖u‖ ≤ t * (‖u‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
      _ < (δ / (‖u‖ + 1)) * (‖u‖ + 1) :=
        mul_lt_mul_of_pos_right htlt (by linarith [norm_nonneg u])
      _ = δ := by field_simp [show ‖u‖ + 1 ≠ 0 by linarith [norm_nonneg u]]
  · rw [inner_add_left, inner_smul_left]
    exact ht k

private lemma exists_norm_sub_lt_of_inner_neg {d : ℕ} {κ : Type*} [Finite κ]
    (v₀ : Token d) (z : κ → Token d) (hz : ∀ k : κ, ⟪v₀, z k⟫ < 0) :
    ∃ δ > 0, ∀ v : Token d, ‖v - v₀‖ < δ → ∀ k : κ, ⟪v, z k⟫ < 0 := by
  have hfin : Fintype κ := Fintype.ofFinite κ
  by_cases hκ : Nonempty κ
  · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun k : κ ↦ -⟪v₀, z k⟫)
    have hmpos : 0 < m := (Finset.lt_inf'_iff _).mpr fun k _ ↦ neg_pos.mpr (hz k)
    let M : ℝ := 1 + ∑ k : κ, ‖z k‖
    have hMpos : 0 < M := by
      have hsum : 0 ≤ ∑ k : κ, ‖z k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
      linarith
    have hMgt : ∀ k : κ, ‖z k‖ < M := fun k ↦ by
      have hle : ‖z k‖ ≤ ∑ j : κ, ‖z j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ k)
      linarith
    refine ⟨m / M, div_pos hmpos hMpos, fun v hv k ↦ ?_⟩
    have hmle : m ≤ -⟪v₀, z k⟫ := Finset.inf'_le _ (Finset.mem_univ k)
    have hlin : ⟪v, z k⟫ = ⟪v₀, z k⟫ + ⟪v - v₀, z k⟫ := by
      rw [inner_sub_left]; ring
    have hcs : ⟪v - v₀, z k⟫ ≤ ‖v - v₀‖ * ‖z k‖ := real_inner_le_norm _ _
    have hprod : ‖v - v₀‖ * ‖z k‖ < m := by
      calc ‖v - v₀‖ * ‖z k‖ ≤ (m / M) * ‖z k‖ :=
            mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
        _ < (m / M) * M := mul_lt_mul_of_pos_left (hMgt k) (div_pos hmpos hMpos)
        _ = m := by field_simp [hMpos.ne']
    linarith
  · exact ⟨1, one_pos, fun _ _ k ↦ False.elim (hκ ⟨k⟩)⟩

/-! ### Characterization of Leader Tokens -/

/-- Any vector `w` strictly maximizing `ℓ ↦ ⟪w, X ℓ⟫` at index `i` witnesses that `X i` is an
extreme token of `X`. -/
theorem mem_extremeTokens_of_strict_inner_max {d n : ℕ} {X : TokenSeq d n} {i : Fin n}
    (w : Token d) (hw : ∀ ℓ : Fin n, ℓ ≠ i → ⟪w, X ℓ⟫ < ⟪w, X i⟫) :
    X i ∈ extremeTokens X := by
  rw [extremeTokens_def, closedConvexHull_eq_convexHull, mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  let S : Set (Token d) := { z : Token d | ⟪w, z⟫ < ⟪w, X i⟫ ∨ z = X i }
  have hrange : Set.range X ⊆ S := by
    rintro _ ⟨ℓ, rfl⟩
    by_cases hℓ : ℓ = i
    · exact Or.inr (congrArg X hℓ)
    · exact Or.inl (hw ℓ hℓ)
  have hSconv : Convex ℝ S := by
    intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
    have hle₁ : ⟪w, z₁⟫ ≤ ⟪w, X i⟫ := hz₁.elim le_of_lt (fun h ↦ h ▸ le_rfl)
    have hle₂ : ⟪w, z₂⟫ ≤ ⟪w, X i⟫ := hz₂.elim le_of_lt (fun h ↦ h ▸ le_rfl)
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁pos
    · have hc₂eq : c₂ = 1 := by linarith
      simpa [hc₂eq] using hz₂
    · rcases eq_or_lt_of_le hc₂ with rfl | hc₂pos
      · have hc₁eq : c₁ = 1 := by linarith
        simpa [hc₁eq] using hz₁
      · rcases hz₁ with hz₁lt | rfl
        · refine Or.inl ?_
          calc ⟪w, c₁ • z₁ + c₂ • z₂⟫
              = c₁ * ⟪w, z₁⟫ + c₂ * ⟪w, z₂⟫ := by
                rw [inner_add_right, inner_smul_right, inner_smul_right]
            _ < c₁ * ⟪w, X i⟫ + c₂ * ⟪w, X i⟫ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁lt hc₁pos)
                (mul_le_mul_of_nonneg_left hle₂ hc₂)
            _ = ⟪w, X i⟫ := by rw [← add_mul, hsum, one_mul]
        · rcases hz₂ with hz₂lt | rfl
          · refine Or.inl ?_
            calc ⟪w, c₁ • X i + c₂ • z₂⟫
                = c₁ * ⟪w, X i⟫ + c₂ * ⟪w, z₂⟫ := by
                  rw [inner_add_right, inner_smul_right, inner_smul_right]
              _ < c₁ * ⟪w, X i⟫ + c₂ * ⟪w, X i⟫ :=
                add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left le_rfl hc₁)
                  (mul_lt_mul_of_pos_left hz₂lt hc₂pos)
              _ = ⟪w, X i⟫ := by rw [← add_mul, hsum, one_mul]
          · refine Or.inr ?_
            rw [← add_smul, hsum, one_smul]
  have hsub : convexHull ℝ (Set.range X) ⊆ S := convexHull_min hrange hSconv
  have hx₁S : x₁ ∈ S := hsub hx₁
  have hx₂S : x₂ ∈ S := hsub hx₂
  have hle₂ : ⟪w, x₂⟫ ≤ ⟪w, X i⟫ := hx₂S.elim le_of_lt (fun h ↦ h ▸ le_rfl)
  refine hx₁S.resolve_left fun hlt ↦ (lt_irrefl ⟪w, X i⟫) ?_
  calc ⟪w, X i⟫ = ⟪w, a • x₁ + b • x₂⟫ := by rw [hcomb]
    _ = a * ⟪w, x₁⟫ + b * ⟪w, x₂⟫ := by rw [inner_add_right, inner_smul_right, inner_smul_right]
    _ < a * ⟪w, X i⟫ + b * ⟪w, X i⟫ :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha) (mul_le_mul_of_nonneg_left hle₂ hb.le)
    _ = ⟪w, X i⟫ := by rw [← add_mul, hab, one_mul]

/-- If index `i` is a leader of `X` under some matrix `A`, then `X i` is an extreme token of `X`.
-/
theorem isLeader_imp_mem_extremeTokens {d n : ℕ} {X : TokenSeq d n} {A : Matrix (Fin d) (Fin d) ℝ}
    {i : Fin n} (hlead : IsLeader X A i) : X i ∈ extremeTokens X :=
  mem_extremeTokens_of_strict_inner_max (matVec A (X i)) ((isLeader_iff X A i).mp hlead)

/-- Any vector `v` with `⟪v, X i⟫ ≠ 0` that strictly maximizes `ℓ ↦ ⟪v, X ℓ⟫` at `i` induces
a signed rank-one matrix `s • rankOneMat v v` making `i` a leader of `X`. -/
theorem isLeader_smul_rankOneMat_of_lt {d n : ℕ} {X : TokenSeq d n} {i : Fin n} {v : Token d}
    (hne : ⟪v, X i⟫ ≠ 0) (hlt : ∀ ℓ : Fin n, ℓ ≠ i → ⟪v, X ℓ⟫ < ⟪v, X i⟫) :
    IsLeader X ((if 0 < ⟪v, X i⟫ then (1 : ℝ) else -1) • rankOneMat v v) i := by
  rw [isLeader_iff]
  intro ℓ hℓ
  simp only [matVec_smul, real_inner_smul_left, inner_matVec_rankOneMat]
  split_ifs with hpos
  · simpa using mul_lt_mul_of_pos_left (hlt ℓ hℓ) hpos
  · have hneg : 0 < -⟪v, X i⟫ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hne)
    have hmul := mul_lt_mul_of_pos_left (hlt ℓ hℓ) hneg
    linarith

/-- If `X` has pairwise distinct tokens, `X i ≠ 0`, and `X i ∈ extremeTokens X`, then there exists
a direction `v` with `⟪v, X i⟫ ≠ 0` strictly maximized at `X i`, so that a signed rank-one
matrix `± v vᵀ` makes `i` a leader of `X`. -/
theorem exists_rankOne_isLeader_of_mem_extremeTokens {d n : ℕ} {X : TokenSeq d n}
    (hinj : Function.Injective X) {i : Fin n} (hXi : X i ≠ 0)
    (hext : X i ∈ extremeTokens X) :
    ∃ v : Token d,
      ⟪v, X i⟫ ≠ 0 ∧
      (∀ ℓ : Fin n, ℓ ≠ i → ⟪v, X ℓ⟫ < ⟪v, X i⟫) ∧
      IsLeader X ((if 0 < ⟪v, X i⟫ then (1 : ℝ) else -1) • rankOneMat v v) i := by
  rw [extremeTokens_def, closedConvexHull_eq_convexHull] at hext
  have hnotmem' : X i ∉ convexHull ℝ (convexHull ℝ (Set.range X) \ {X i}) :=
    ((convex_convexHull ℝ (Set.range X)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
      hext).2
  have hsub : Set.range X \ {X i} ⊆ convexHull ℝ (Set.range X) \ {X i} :=
    Set.sdiff_subset_sdiff_left (subset_convexHull ℝ _)
  have hnotmem : X i ∉ convexHull ℝ (Set.range X \ {X i}) := fun h ↦
    hnotmem' (convexHull_mono hsub h)
  have hKconv : Convex ℝ (convexHull ℝ (Set.range X \ {X i})) := convex_convexHull ℝ _
  have hKclosed : IsClosed (convexHull ℝ (Set.range X \ {X i})) :=
    ((Set.finite_range X).subset Set.sdiff_subset).isClosed_convexHull ℝ
  obtain ⟨f, α, hKlt, hαlt⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hnotmem
  let v₀ : Token d := (InnerProductSpace.toDual ℝ (Token d)).symm f
  have hv₀lt : ∀ k : { ℓ : Fin n // ℓ ≠ i }, ⟪v₀, X k.1 - X i⟫ < 0 := fun k ↦ by
    have hmem : X k.1 ∈ convexHull ℝ (Set.range X \ {X i}) :=
      subset_convexHull ℝ _ ⟨⟨k.1, rfl⟩, fun heq ↦ k.2 (hinj heq)⟩
    have hf1 : f (X k.1) < α := hKlt (X k.1) hmem
    have hf2 : ⟪v₀, X k.1⟫ = f (X k.1) := InnerProductSpace.toDual_symm_apply
    have hf3 : ⟪v₀, X i⟫ = f (X i) := InnerProductSpace.toDual_symm_apply
    rw [inner_sub_right, hf2, hf3]
    linarith
  obtain ⟨δ, hδ, hstab⟩ := exists_norm_sub_lt_of_inner_neg v₀ (fun k : { ℓ : Fin n // ℓ ≠ i } ↦
    X k.1 - X i) hv₀lt
  obtain ⟨v, hvnorm, hvne⟩ := exists_norm_sub_lt_and_inner_ne_zero (fun _ : Unit ↦ X i)
    (fun _ ↦ hXi) v₀ hδ
  have hvlt : ∀ ℓ : Fin n, ℓ ≠ i → ⟪v, X ℓ⟫ < ⟪v, X i⟫ := fun ℓ hℓ ↦ by
    have hsubneg := hstab v hvnorm ⟨ℓ, hℓ⟩
    rw [inner_sub_right] at hsubneg
    linarith
  exact ⟨v, hvne (), hvlt, isLeader_smul_rankOneMat_of_lt (hvne ()) hvlt⟩

/-- For a sequence `X` of pairwise distinct non-zero tokens, index `i` can be made a leader by some
attention matrix `A` if and only if `X i ∈ extremeTokens X`. -/
theorem exists_matrix_isLeader_iff_mem_extremeTokens {d n : ℕ} {X : TokenSeq d n}
    (hinj : Function.Injective X) (hnonzero : ∀ ℓ : Fin n, X ℓ ≠ 0) (i : Fin n) :
    (∃ A : Matrix (Fin d) (Fin d) ℝ, IsLeader X A i) ↔ X i ∈ extremeTokens X := by
  refine ⟨fun ⟨A, hA⟩ ↦ isLeader_imp_mem_extremeTokens hA, fun hext ↦ ?_⟩
  obtain ⟨v, _, _, hlead⟩ :=
    exists_rankOne_isLeader_of_mem_extremeTokens hinj (hnonzero i) hext
  exact ⟨_, hlead⟩

/-! ### Simultaneous Single-Leader Selection and Feed-Forward Alignment -/

/-- Given `N` non-empty sequences of pairwise distinct non-zero tokens and a distinguished extreme
token `X jStar iStar`, there exist a direction `v ≠ 0` and leader indices `iLead j` with
`iLead jStar = iStar` such that `⟪v, X jStar iStar⟫ ≠ 0` and `ℓ ↦ ⟪v, X j ℓ⟫` is strictly
maximized at `iLead j` for every `j` (hence `X j (iLead j) ∈ extremeTokens (X j)`). -/
theorem exists_single_leader_direction {d N : ℕ} {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hnonzero : ∀ (j : Fin N) (ℓ : Fin (n j)), X j ℓ ≠ 0)
    (jStar : Fin N) (iStar : Fin (n jStar))
    (hext : X jStar iStar ∈ extremeTokens (X jStar)) :
    ∃ (v : Token d) (iLead : ∀ j : Fin N, Fin (n j)),
      v ≠ 0 ∧
      ⟪v, X jStar iStar⟫ ≠ 0 ∧
      (∀ (j : Fin N) (ℓ : Fin (n j)), ℓ ≠ iLead j → ⟪v, X j ℓ⟫ < ⟪v, X j (iLead j)⟫) ∧
      iLead jStar = iStar ∧
      (∀ j : Fin N, X j (iLead j) ∈ extremeTokens (X j)) := by
  obtain ⟨v₀, _, hv₀lt, _⟩ := exists_rankOne_isLeader_of_mem_extremeTokens
    (hinj jStar) (hnonzero jStar iStar) hext
  have hv₀neg : ∀ k : { ℓ : Fin (n jStar) // ℓ ≠ iStar },
      ⟪v₀, X jStar k.1 - X jStar iStar⟫ < 0 := fun k ↦ by
    rw [inner_sub_right]
    exact sub_neg.mpr (hv₀lt k.1 k.2)
  obtain ⟨δ, hδ, hstab⟩ := exists_norm_sub_lt_of_inner_neg v₀
    (fun k : { ℓ : Fin (n jStar) // ℓ ≠ iStar } ↦ X jStar k.1 - X jStar iStar) hv₀neg
  let ι := Option (Σ j : Fin N, { p : Fin (n j) × Fin (n j) // p.1 ≠ p.2 })
  let w : ι → Token d
    | none => X jStar iStar
    | some ⟨j, ⟨(ℓ₁, ℓ₂), _⟩⟩ => X j ℓ₁ - X j ℓ₂
  have hw : ∀ k : ι, w k ≠ 0 := by
    rintro (rfl | ⟨j, ⟨⟨ℓ₁, ℓ₂⟩, hne⟩⟩)
    · exact hnonzero jStar iStar
    · exact sub_ne_zero.mpr (fun heq ↦ hne (hinj j heq))
  obtain ⟨v, hvnorm, hvne⟩ := exists_norm_sub_lt_and_inner_ne_zero w hw v₀ hδ
  have hv_iStar : ⟪v, X jStar iStar⟫ ≠ 0 := hvne none
  have hv_ne_zero : v ≠ 0 := by
    intro hv0
    apply hv_iStar
    rw [hv0, inner_zero_left]
  have hv_jStar : ∀ ℓ : Fin (n jStar), ℓ ≠ iStar → ⟪v, X jStar ℓ⟫ < ⟪v, X jStar iStar⟫ :=
    fun ℓ hℓ ↦ by
      have hneg := hstab v hvnorm ⟨ℓ, hℓ⟩
      rw [inner_sub_right] at hneg
      linarith
  have hmax_each : ∀ j : Fin N, ∃ i : Fin (n j),
      ∀ ℓ : Fin (n j), ℓ ≠ i → ⟪v, X j ℓ⟫ < ⟪v, X j i⟫ := fun j ↦ by
    have hne_fin : Nonempty (Fin (n j)) := ⟨⟨0, Nat.pos_of_ne_zero (hn j).out⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun ℓ : Fin (n j) ↦ ⟪v, X j ℓ⟫) Finset.univ_nonempty
    refine ⟨i, fun ℓ hℓ ↦ lt_of_le_of_ne (hi ℓ (Finset.mem_univ ℓ)) ?_⟩
    intro heq
    apply hvne (some ⟨j, ⟨(ℓ, i), hℓ⟩⟩)
    change ⟪v, X j ℓ - X j i⟫ = 0
    rw [inner_sub_right, heq, sub_self]
  let iLead : ∀ j : Fin N, Fin (n j) := fun j ↦ Classical.choose (hmax_each j)
  have hiLead : ∀ (j : Fin N) (ℓ : Fin (n j)),
      ℓ ≠ iLead j → ⟪v, X j ℓ⟫ < ⟪v, X j (iLead j)⟫ :=
    fun j ↦ Classical.choose_spec (hmax_each j)
  have hjStar : iLead jStar = iStar := by
    by_contra hne
    have h1 := hiLead jStar iStar (Ne.symm hne)
    have h2 := hv_jStar (iLead jStar) hne
    linarith
  exact ⟨v, iLead, hv_ne_zero, hv_iStar, hiLead, hjStar,
    fun j ↦ mem_extremeTokens_of_strict_inner_max v (hiLead j)⟩

/-- Given `N` non-empty sequences of pairwise distinct tokens in positive dimension `d` and an
extreme token `X jStar iStar`, there exist a width-1 feed-forward layer `pFF` acting as a constant
shift `x ↦ x + shift`, a direction `v ≠ 0`, and leader indices `iLead` with `iLead jStar = iStar`
such that every shifted token is non-zero, has positive inner product with `v`, and has hardmax
cluster `{iLead j}` under `rankOneMat v v`. -/
theorem exists_ff_choose_leader {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (jStar : Fin N) (iStar : Fin (n jStar))
    (hext : X jStar iStar ∈ extremeTokens (X jStar)) :
    ∃ (pFF : FFLayer d 1) (v shift : Token d) (iLead : ∀ j : Fin N, Fin (n j)),
      v ≠ 0 ∧
      iLead jStar = iStar ∧
      (∀ j : Fin N, X j (iLead j) ∈ extremeTokens (X j)) ∧
      (∀ x : Token d, pFF.evalToken x = x + shift) ∧
      (∀ j : Fin N, pFF.evalSeq (X j) = fun ℓ ↦ X j ℓ + shift) ∧
      (∀ (j : Fin N) (ℓ : Fin (n j)),
        pFF.evalToken (X j ℓ) ≠ 0 ∧
        0 < ⟪v, pFF.evalToken (X j ℓ)⟫ ∧
        hardmaxCluster (pFF.evalSeq (X j)) (rankOneMat v v) ℓ = {iLead j}) := by
  let c₀ : Fin d := ⟨0, NeZero.pos d⟩
  let M : ℝ := Finset.univ.sup' ⟨⟨jStar, iStar⟩, Finset.mem_univ _⟩
    (fun p : (j : Fin N) × Fin (n j) ↦ |(X p.1 p.2).ofLp c₀|)
  let w₀ : Token d := WithLp.toLp 2 (fun c : Fin d ↦ if c = c₀ then M + 1 else 0)
  have hw₀_norm : ∀ (j : Fin N) (ℓ : Fin (n j)), X j ℓ + w₀ ≠ 0 := by
    intro j ℓ hzero
    have hcoord : |(X j ℓ).ofLp c₀| ≤ M :=
      Finset.le_sup' (fun p : (j : Fin N) × Fin (n j) ↦ |(X p.1 p.2).ofLp c₀|)
        (Finset.mem_univ ⟨j, ℓ⟩)
    have hc : (X j ℓ + w₀).ofLp c₀ = 0 := by rw [hzero]; rfl
    simp only [w₀, PiLp.add_apply, ↓reduceIte] at hc
    linarith [abs_le.mp hcoord]
  let X' : ∀ j : Fin N, TokenSeq d (n j) := fun j ℓ ↦ X j ℓ + w₀
  have hinj' : ∀ j : Fin N, Function.Injective (X' j) :=
    fun j a b h ↦ hinj j (add_right_cancel h)
  have hext' : X' jStar iStar ∈ extremeTokens (X' jStar) :=
    (mem_extremeTokens_add_const_iff (X jStar) w₀ iStar).mpr hext
  obtain ⟨v, iLead, hv_ne, _, hiLead', hjStar, _⟩ :=
    exists_single_leader_direction hn X' hinj' hw₀_norm jStar iStar hext'
  have hiLead : ∀ (j : Fin N) (ℓ : Fin (n j)), ℓ ≠ iLead j → ⟪v, X j ℓ⟫ < ⟪v, X j (iLead j)⟫ := by
    intro j ℓ hℓ
    have h := hiLead' j ℓ hℓ
    simp only [X', inner_add_right] at h
    linarith
  have hext_lead : ∀ j : Fin N, X j (iLead j) ∈ extremeTokens (X j) :=
    fun j ↦ mem_extremeTokens_of_strict_inner_max v (hiLead j)
  let B : ℝ := Finset.univ.sup' ⟨⟨jStar, iStar⟩, Finset.mem_univ _⟩
    (fun p : (j : Fin N) × Fin (n j) ↦ |⟪v, X p.1 p.2⟫|)
  let b : ℝ := B + 1
  let shift : Token d := (b / ‖v‖ ^ 2) • v
  let pFF : FFLayer d 1 := FFLayer.constShift shift
  have hnorm_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  have hshift_inner : ⟪v, shift⟫ = b := by
    change ⟪v, (b / ‖v‖ ^ 2) • v⟫ = b
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_sq]
  have hpos : ∀ (j : Fin N) (ℓ : Fin (n j)), 0 < ⟪v, pFF.evalToken (X j ℓ)⟫ := by
    intro j ℓ
    rw [FFLayer.evalToken_constShift, inner_add_right, hshift_inner]
    have hle : |⟪v, X j ℓ⟫| ≤ B :=
      Finset.le_sup' (fun p : (j : Fin N) × Fin (n j) ↦ |⟪v, X p.1 p.2⟫|)
        (Finset.mem_univ ⟨j, ℓ⟩)
    linarith [neg_abs_le ⟪v, X j ℓ⟫]
  refine ⟨pFF, v, shift, iLead, hv_ne, hjStar, hext_lead,
    fun x ↦ FFLayer.evalToken_constShift shift x,
    fun j ↦ FFLayer.evalSeq_constShift shift (X j), fun j ℓ ↦ ?_⟩
  have hpos_jℓ := hpos j ℓ
  have hne_jℓ : pFF.evalToken (X j ℓ) ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hpos_jℓ
    exact lt_irrefl 0 hpos_jℓ
  refine ⟨hne_jℓ, hpos_jℓ, ?_⟩
  rw [hardmaxCluster_eq_singleton_iff]
  intro r hr
  simp only [pFF, FFLayer.evalSeq_constShift, inner_matVec_rankOneMat]
  rw [FFLayer.evalToken_constShift] at hpos_jℓ
  have hlt : ⟪v, X j r + shift⟫ < ⟪v, X j (iLead j) + shift⟫ := by
    rw [inner_add_right, inner_add_right]
    linarith [hiLead j r hr]
  exact mul_lt_mul_of_pos_left hlt hpos_jℓ

/-! ### Width-3 ReLU Hat-Function Feed-Forward Layers -/

private lemma evalToken_mk_eq {d d' : ℕ} (η : ℝ) (W : Matrix (Fin d) (Fin d') ℝ)
    (U : Matrix (Fin d') (Fin d) ℝ) (b : Token d') (x : Token d) :
    (FFLayer.mk η W U b).evalToken x = η • x + matVec W (reluVec (matVec U x + b)) := rfl

private lemma hat_relu_eq_zero {t γ : ℝ} (hγpos : 0 ≤ γ) (hγ : γ ≤ |t|) :
    max 0 (t - γ) + (-2) * max 0 t + max 0 (t + γ) = 0 := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hγ
    rw [max_eq_right (sub_nonneg.mpr hγ), max_eq_right ht, max_eq_right (by linarith)]
    ring
  · rw [abs_of_neg ht] at hγ
    rw [max_eq_left (by linarith), max_eq_left ht.le, max_eq_left (by linarith)]
    ring

/-- Given a finite set `S` of tokens, a designated token `x₀`, and a target token `y`, there
exists a width-3 feed-forward layer `pFF` with `pFF.η = 1` mapping `x₀` to `y` and fixing every
token in `S` distinct from `x₀`. -/
theorem exists_hat_ff_layer_finset {d : ℕ} (S : Finset (Token d)) (x₀ y : Token d) :
    ∃ pFF : FFLayer d 3,
      pFF.η = 1 ∧
      pFF.evalToken x₀ = y ∧
      ∀ x ∈ S, x ≠ x₀ → pFF.evalToken x = x := by
  classical
  let ι := { x : ↥S // x.1 ≠ x₀ }
  let diff : ι → Token d := fun k ↦ k.1.1 - x₀
  have hdiff : ∀ k : ι, diff k ≠ 0 := fun k ↦ sub_ne_zero.mpr k.2
  obtain ⟨u, _, hu⟩ := exists_norm_sub_lt_and_inner_ne_zero diff hdiff 0 one_pos
  let S' : Finset (Token d) := S.filter (· ≠ x₀)
  have hγ : ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ S, x ≠ x₀ → γ ≤ |⟪u, x - x₀⟫| := by
    by_cases hS' : S'.Nonempty
    · refine ⟨S'.inf' hS' (fun x ↦ |⟪u, x - x₀⟫|), ?_, fun x hx hxne ↦ ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro x hx
        obtain ⟨hxS, hxne⟩ := Finset.mem_filter.mp hx
        exact abs_pos.mpr (hu ⟨⟨x, hxS⟩, hxne⟩)
      · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hx, hxne⟩)
    · exact ⟨1, one_pos, fun x hx hxne ↦ False.elim (hS' ⟨x, Finset.mem_filter.mpr ⟨hx, hxne⟩⟩)⟩
  obtain ⟨γ, hγpos, hγle⟩ := hγ
  let β : ℝ := -⟪u, x₀⟫
  let w : Token d := γ⁻¹ • (y - x₀)
  let W : Matrix (Fin d) (Fin 3) ℝ :=
    Matrix.of fun r (k : Fin 3) ↦ if k = 1 then -2 * w.ofLp r else w.ofLp r
  let U : Matrix (Fin 3) (Fin d) ℝ := Matrix.of fun (_ : Fin 3) (c : Fin d) ↦ u.ofLp c
  let b : Token 3 :=
    WithLp.toLp 2 (fun k : Fin 3 ↦ if k = 0 then β - γ else if k = 1 then β else β + γ)
  let pFF : FFLayer d 3 := ⟨1, W, U, b⟩
  have hU : ∀ (k : Fin 3) (x : Token d), (matVec U x).ofLp k = ⟪u, x⟫ := by
    intro k x
    simp only [U, ofLp_matVec, Matrix.mulVec, Matrix.of_apply, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have heval : ∀ (x : Token d) (r : Fin d),
      (pFF.evalToken x).ofLp r =
        x.ofLp r + w.ofLp r *
          (max 0 (⟪u, x - x₀⟫ - γ) + (-2) * max 0 ⟪u, x - x₀⟫ +
            max 0 (⟪u, x - x₀⟫ + γ)) := by
    intro x r
    rw [evalToken_mk_eq]
    simp only [one_smul, PiLp.add_apply, ofLp_matVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofLp_reluVec, hU]
    have hb0 : b.ofLp 0 = β - γ := rfl
    have hb1 : b.ofLp 1 = β := rfl
    have hb2 : b.ofLp 2 = β + γ := rfl
    have hW0 : W r 0 = w.ofLp r := by simp [W]
    have hW1 : W r 1 = -2 * w.ofLp r := by simp [W]
    have hW2 : W r 2 = w.ofLp r := by simp [W]
    have ht : ⟪u, x⟫ + β = ⟪u, x - x₀⟫ := by
      simp only [β, inner_sub_right]; ring
    rw [hb0, hb1, hb2, hW0, hW1, hW2]
    have h0' : ⟪u, x⟫ + (β - γ) = ⟪u, x - x₀⟫ - γ := by linarith
    have h1' : ⟪u, x⟫ + β = ⟪u, x - x₀⟫ := ht
    have h2' : ⟪u, x⟫ + (β + γ) = ⟪u, x - x₀⟫ + γ := by linarith
    rw [h0', h1', h2']
    ring
  refine ⟨pFF, rfl, ?_, fun x hx hxne ↦ ?_⟩
  · ext r
    rw [heval x₀ r, sub_self, inner_zero_right, zero_sub, zero_add]
    rw [max_eq_left (neg_nonpos.mpr hγpos.le), max_eq_left le_rfl, max_eq_right hγpos.le]
    simp only [w, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hcalc : x₀.ofLp r + γ⁻¹ * (y.ofLp r - x₀.ofLp r) * (0 + (-2) * 0 + γ) = y.ofLp r := by
      field_simp [hγpos.ne']
      ring
    exact hcalc
  · ext r
    rw [heval x r, hat_relu_eq_zero hγpos.le (hγle x hx hxne), mul_zero, add_zero]

/-- Given a finite sequence `x : Fin m → Token d` of pairwise distinct points, an index `i : Fin m`,
and a target point `y : Token d`, there exists a width-3 feed-forward layer `pFF` with
`pFF.η = 1` mapping `x i` to `y` and fixing `x j` for all `j ≠ i`. -/
theorem exists_hat_ff_layer {d m : ℕ} {x : Fin m → Token d} (hx : Function.Injective x)
    (i : Fin m) (y : Token d) :
    ∃ pFF : FFLayer d 3,
      pFF.η = 1 ∧
      pFF.evalToken (x i) = y ∧
      ∀ j : Fin m, j ≠ i → pFF.evalToken (x j) = x j := by
  let S : Finset (Token d) := Finset.univ.image x
  obtain ⟨pFF, hη, hi, hrest⟩ := exists_hat_ff_layer_finset S (x i) y
  exact ⟨pFF, hη, hi, fun j hj ↦
    hrest (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j)) (hx.ne hj)⟩

/-! ### Width-4 Concatenation of Hat and Constant-Shift Feed-Forward Layers -/

private lemma evalToken_eq {d d' : ℕ} (p : FFLayer d d') (x : Token d) :
    p.evalToken x = p.η • x + matVec p.W (reluVec (matVec p.U x + p.b)) := rfl

/-- Concatenating a width-3 feed-forward layer `pHat` with `pHat.η = 1` followed by a width-1
constant-shift feed-forward layer `pShift` (`x ↦ x + c`) as a single width-4 feed-forward layer
`p` with `p.η = 1` realizing `pShift.evalToken ∘ pHat.evalToken`. -/
theorem exists_ff_combo_w4_shift_after_hat {d : ℕ}
    (pHat : FFLayer d 3) (hη : pHat.η = 1) (c : Token d)
    (pShift : FFLayer d 1) (hShift : ∀ x : Token d, pShift.evalToken x = x + c) :
    ∃ p : FFLayer d 4, p.η = 1 ∧
      ∀ x : Token d, p.evalToken x = pShift.evalToken (pHat.evalToken x) := by
  refine ⟨pHat.addShift c, hη, fun x ↦ ?_⟩
  rw [FFLayer.evalToken_addShift, hShift]

/-- Concatenating a width-1 constant-shift feed-forward layer `pShift` (`x ↦ x + c`) followed by a
width-3 feed-forward layer `pHat` with `pHat.η = 1` as a single width-4 feed-forward layer `p` with
`p.η = 1` realizing `pHat.evalToken ∘ pShift.evalToken`. -/
theorem exists_ff_combo_w4_hat_after_shift {d : ℕ}
    (pHat : FFLayer d 3) (hη : pHat.η = 1) (c : Token d)
    (pShift : FFLayer d 1) (hShift : ∀ x : Token d, pShift.evalToken x = x + c) :
    ∃ p : FFLayer d 4, p.η = 1 ∧
      ∀ x : Token d, p.evalToken x = pHat.evalToken (pShift.evalToken x) := by
  let pAdj : FFLayer d 3 := ⟨1, pHat.W, pHat.U, matVec pHat.U c + pHat.b⟩
  refine ⟨pAdj.addShift c, rfl, fun x ↦ ?_⟩
  rw [FFLayer.evalToken_addShift, hShift, evalToken_eq, evalToken_eq, hη]
  simp only [pAdj, one_smul, matVec_add_right, add_assoc]
  abel

/-- Under the hypotheses for feed-forward leader selection and width-3 ReLU hat interpolation,
there exist a width-3 hat layer `pHat` and a width-1 shift layer `pShift` satisfying those
constructions together with width-4 concatenations realizing both `pShift ∘ pHat` and
`pHat ∘ pShift`, and moreover for any such `pHat` and `pShift` both width-4 concatenations exist.
-/
theorem exists_ff_combo_w4 {d N m : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (jStar : Fin N) (iStar : Fin (n jStar))
    (hext : X jStar iStar ∈ extremeTokens (X jStar))
    {x : Fin m → Token d} (hx : Function.Injective x) (i : Fin m) (y : Token d) :
    (∃ (pHat : FFLayer d 3) (pShift : FFLayer d 1) (v shift : Token d)
        (iLead : ∀ j : Fin N, Fin (n j)),
      (pHat.η = 1 ∧ pHat.evalToken (x i) = y ∧
        ∀ j : Fin m, j ≠ i → pHat.evalToken (x j) = x j) ∧
      (v ≠ 0 ∧ iLead jStar = iStar ∧
        (∀ j : Fin N, X j (iLead j) ∈ extremeTokens (X j)) ∧
        (∀ t : Token d, pShift.evalToken t = t + shift) ∧
        (∀ j : Fin N, pShift.evalSeq (X j) = fun ℓ ↦ X j ℓ + shift) ∧
        (∀ (j : Fin N) (ℓ : Fin (n j)),
          pShift.evalToken (X j ℓ) ≠ 0 ∧
          0 < ⟪v, pShift.evalToken (X j ℓ)⟫ ∧
          hardmaxCluster (pShift.evalSeq (X j)) (rankOneMat v v) ℓ = {iLead j})) ∧
      (∃ p₁ : FFLayer d 4, p₁.η = 1 ∧
        ∀ t : Token d, p₁.evalToken t = pShift.evalToken (pHat.evalToken t)) ∧
      (∃ p₂ : FFLayer d 4, p₂.η = 1 ∧
        ∀ t : Token d, p₂.evalToken t = pHat.evalToken (pShift.evalToken t))) ∧
    (∀ (pHat : FFLayer d 3) (pShift : FFLayer d 1) (v shift : Token d)
        (iLead : ∀ j : Fin N, Fin (n j)),
      (pHat.η = 1 ∧ pHat.evalToken (x i) = y ∧
        ∀ j : Fin m, j ≠ i → pHat.evalToken (x j) = x j) →
      (v ≠ 0 ∧ iLead jStar = iStar ∧
        (∀ j : Fin N, X j (iLead j) ∈ extremeTokens (X j)) ∧
        (∀ t : Token d, pShift.evalToken t = t + shift) ∧
        (∀ j : Fin N, pShift.evalSeq (X j) = fun ℓ ↦ X j ℓ + shift) ∧
        (∀ (j : Fin N) (ℓ : Fin (n j)),
          pShift.evalToken (X j ℓ) ≠ 0 ∧
          0 < ⟪v, pShift.evalToken (X j ℓ)⟫ ∧
          hardmaxCluster (pShift.evalSeq (X j)) (rankOneMat v v) ℓ = {iLead j})) →
      (∃ p₁ : FFLayer d 4, p₁.η = 1 ∧
        ∀ t : Token d, p₁.evalToken t = pShift.evalToken (pHat.evalToken t)) ∧
      (∃ p₂ : FFLayer d 4, p₂.η = 1 ∧
        ∀ t : Token d, p₂.evalToken t = pHat.evalToken (pShift.evalToken t))) := by
  obtain ⟨pHat, hpHat⟩ := exists_hat_ff_layer hx i y
  obtain ⟨pShift, v, shift, iLead, hpShift⟩ :=
    exists_ff_choose_leader hn X hinj jStar iStar hext
  refine ⟨⟨pHat, pShift, v, shift, iLead, hpHat, hpShift,
    exists_ff_combo_w4_shift_after_hat pHat hpHat.1 shift pShift hpShift.2.2.2.1,
    exists_ff_combo_w4_hat_after_shift pHat hpHat.1 shift pShift hpShift.2.2.2.1⟩, ?_⟩
  intro pHat' pShift' _ shift' _ hpHat' hpShift'
  exact ⟨exists_ff_combo_w4_shift_after_hat pHat' hpHat'.1 shift' pShift' hpShift'.2.2.2.1,
    exists_ff_combo_w4_hat_after_shift pHat' hpHat'.1 shift' pShift' hpShift'.2.2.2.1⟩

end Papers.arxiv_2502_02270

end
