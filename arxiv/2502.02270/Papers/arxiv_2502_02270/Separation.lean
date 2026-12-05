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
public import Papers.arxiv_2502_02270.StructuralLemmas

/-!
# Hardmax and Softmax Sequence Separation

This module formalizes, under standard Lean axioms, the multi-block hardmax sequence separation step
and its positive-temperature softmax counterpart from Sections 5.2 and 6.1 of Albert Alcalde,
Giovanni Fantuzzi, and Enrique Zuazua, *Exact Sequence Interpolation with Transformers*
(`arXiv:2502.02270v4`).

Given $N$ non-empty sequences $X^1, \dots, X^N$ of pairwise distinct tokens in $\mathbb{R}^d$
($d \ge 1$) whose underlying token sets are pairwise distinct, we construct a low-rank/scalar
transformer $\mathcal{T}_{\mathrm{sep}}$ of feed-forward width $d' = 4$ and block depth at most
$1 + 2(N - 1)$ that maps the $N$ sequences to pairwise disjoint token sets while keeping tokens
injective within each sequence and maintaining singleton hardmax attention clusters at every block.
Because every hardmax attention cluster along the trajectory is a singleton, the softmax evaluations
$\mathcal{T}^\tau_{\mathrm{sep}}(X^j)$ converge as $\tau \to 0^+$ to the hardmax evaluations
$\mathcal{T}^0_{\mathrm{sep}}(X^j)$, yielding a uniform temperature threshold $\tau_0 > 0$ below
which softmax evaluation preserves within-sequence injectivity, cross-sequence disjointness, and
$\varepsilon$-proximity to the hardmax output.

## Main declarations

* `Transformer.HasSingletonHardmaxClusters`: trajectory invariant stating that every block of a
  transformer produces singleton hardmax clusters on the intermediate sequence.
* `Transformer.hasSingletonHardmaxClusters_append`,
  `Transformer.hasSingletonHardmaxClusters_padWidth`: compositional and width-padding simp lemmas
  for `Transformer.HasSingletonHardmaxClusters`.
* `Transformer.tendsto_evalSoftmax_of_hasSingletonHardmaxClusters`: perturbed zero-temperature
  convergence $\mathcal{T}^\tau(X_\tau) \to \mathcal{T}^0(X_0)$ as $\tau \to 0^+$ along any
  input family $X_\tau \to X_0$ satisfying `T.HasSingletonHardmaxClusters X₀`.
* `exists_hardmax_separation_transformer`: width-$4$, depth-$\le 1 + 2(N-1)$ low-rank/scalar
  hardmax sequence separation together with singleton cluster invariants and zero-temperature
  softmax convergence.
* `exists_softmax_separation_transformer`: positive-temperature softmax sequence separation below a
  uniform threshold $\tau_0 > 0$ with $\varepsilon$-approximation to hardmax output.

## Source correspondence

* Section 5.2 of `sn-article.tex` (`\label{ss:separationStep}`, Lemma 5.1
  `\label{lem:splitOverlappingSequences}`): `exists_hardmax_separation_transformer`. In v4, Case 2
  uses Lemma 4.9 to concatenate the width-3 hat layer and width-1
  shift layer (`FFLayer.addShift`), Case 1 uses the corrected indices $i^\star = 1, j^\star = 2$
  and accounts for the $\alpha b v / \|v\|^2$ shift term, and the induction step explicitly
  relabels tokens and the first $N - 1$ sequences (captured in `exists_separation_step_block` and
  `exists_prefix_separation_transformer`).
* Section 6.1 of `sn-article.tex` (`Softmax separation`):
  `Transformer.HasSingletonHardmaxClusters`,
  `Transformer.hasSingletonHardmaxClusters_append`,
  `Transformer.tendsto_evalSoftmax_of_hasSingletonHardmaxClusters`,
  `exists_softmax_separation_transformer`.

## Formalization notes

None.
-/

public section

open scoped RealInnerProductSpace Matrix BigOperators Topology

namespace Papers.arxiv_2502_02270

/-! ### Singleton Hardmax Cluster Invariant and Zero-Temperature Convergence -/

/-- Trajectory invariant on a multi-block transformer `T` and input sequence `X` asserting that
every block encountered along hardmax evaluation has singleton hardmax attention clusters at all
token indices. -/
@[expose] def Transformer.HasSingletonHardmaxClusters {d d' n : ℕ} :
    Transformer d d' → TokenSeq d n → Prop
  | [], _ => True
  | B :: T, X =>
    (∀ i : Fin n, ∃ r : Fin n, hardmaxCluster (B.ff.evalSeq X) B.sa.A i = {r}) ∧
      Transformer.HasSingletonHardmaxClusters T (B.evalHardmax X)

/-- The empty transformer trivially satisfies `Transformer.HasSingletonHardmaxClusters`. -/
@[simp] theorem Transformer.hasSingletonHardmaxClusters_nil {d d' n : ℕ} (X : TokenSeq d n) :
    Transformer.HasSingletonHardmaxClusters ([] : Transformer d d') X := trivial

/-- Unfolding `Transformer.HasSingletonHardmaxClusters` on a head block `B` followed by `T`. -/
@[simp] theorem Transformer.hasSingletonHardmaxClusters_cons {d d' n : ℕ}
    (B : TransformerBlock d d') (T : Transformer d d') (X : TokenSeq d n) :
    Transformer.HasSingletonHardmaxClusters (B :: T) X ↔
      (∀ i : Fin n, ∃ r : Fin n, hardmaxCluster (B.ff.evalSeq X) B.sa.A i = {r}) ∧
        Transformer.HasSingletonHardmaxClusters T (B.evalHardmax X) := Iff.rfl

/-- `Transformer.HasSingletonHardmaxClusters` splits across transformer concatenation `T₁ ++ T₂`. -/
@[simp] theorem Transformer.hasSingletonHardmaxClusters_append {d d' n : ℕ}
    (T₁ T₂ : Transformer d d') (X : TokenSeq d n) :
    Transformer.HasSingletonHardmaxClusters (T₁ ++ T₂) X ↔
      T₁.HasSingletonHardmaxClusters X ∧
        T₂.HasSingletonHardmaxClusters (T₁.evalHardmax X) := by
  induction T₁ generalizing X with
  | nil => simp
  | cons B T₁ ih =>
    simp only [List.cons_append, Transformer.hasSingletonHardmaxClusters_cons,
      Transformer.evalHardmax_cons, ih, and_assoc]

/-- Zero-padding the feed-forward width preserves `Transformer.HasSingletonHardmaxClusters`. -/
@[simp] theorem Transformer.hasSingletonHardmaxClusters_padWidth {d d₁ d₂ n : ℕ} (h : d₁ ≤ d₂)
    (T : Transformer d d₁) (X : TokenSeq d n) :
    Transformer.HasSingletonHardmaxClusters (T.padWidth h) X ↔
      T.HasSingletonHardmaxClusters X := by
  induction T generalizing X with
  | nil => rfl
  | cons B T ih =>
    have hcl :
        (∀ i : Fin n,
          ∃ r : Fin n, hardmaxCluster ((B.padWidth h).ff.evalSeq X) (B.padWidth h).sa.A i = {r}) ↔
          ∀ i : Fin n, ∃ r : Fin n, hardmaxCluster (B.ff.evalSeq X) B.sa.A i = {r} := by
      have hff : (B.padWidth h).ff.evalSeq X = B.ff.evalSeq X := FFLayer.evalSeq_padWidth h B.ff X
      have hsa : (B.padWidth h).sa = B.sa := rfl
      rw [hff, hsa]
    change
      Transformer.HasSingletonHardmaxClusters (B.padWidth h :: Transformer.padWidth h T) X ↔ _
    rw [Transformer.hasSingletonHardmaxClusters_cons,
      Transformer.hasSingletonHardmaxClusters_cons,
      TransformerBlock.evalHardmax_padWidth, hcl, ih (B.evalHardmax X)]

/-- Perturbed zero-temperature convergence for a multi-block transformer: if $X_\tau \to X_0$ as
$\tau \to 0^+$ and `T.HasSingletonHardmaxClusters X₀` holds, then
$\mathcal{T}^\tau(X_\tau) \to \mathcal{T}^0(X_0)$ as $\tau \to 0^+$. -/
theorem Transformer.tendsto_evalSoftmax_of_hasSingletonHardmaxClusters {d d' n : ℕ}
    (T : Transformer d d') {X₀ : TokenSeq d n} {XFam : ℝ → TokenSeq d n}
    (hX : Filter.Tendsto XFam (nhdsWithin 0 (Set.Ioi 0)) (nhds X₀))
    (hcl : T.HasSingletonHardmaxClusters X₀) :
    Filter.Tendsto (fun τ : ℝ ↦ T.evalSoftmax τ (XFam τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (T.evalHardmax X₀)) := by
  induction T generalizing X₀ XFam with
  | nil => simpa using hX
  | cons B T ih =>
    rcases hcl with ⟨hclB, hclT⟩
    have hFF : Filter.Tendsto (fun τ : ℝ ↦ B.ff.evalSeq (XFam τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.ff.evalSeq X₀)) := by
      rw [tendsto_pi_nhds]
      intro i
      exact (B.ff.continuous_evalToken.tendsto (X₀ i)).comp ((tendsto_pi_nhds.mp hX) i)
    have hB : Filter.Tendsto (fun τ : ℝ ↦ B.evalSoftmax τ (XFam τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.evalHardmax X₀)) :=
      B.sa.tendsto_evalSoftmax_of_hardmaxCluster_eq_singleton hFF hclB
    simpa only [Transformer.evalSoftmax_cons, Transformer.evalHardmax_cons] using ih hB hclT

/-! ### Section 5.2: Single-Block Separation Primitive (Cases 1 and 2 of Lemma 5.1) -/

private lemma exists_token_outside_norm_ball {d : ℕ} [NeZero d] (S : Finset (Token d)) :
    ∃ y : Token d, y ∉ S ∧ ∀ x ∈ S, ⟪y, x⟫ < ⟪y, y⟫ := by
  let R : ℝ := 1 + ∑ x ∈ S, ‖x‖
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ x ∈ S, ‖x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hlt_R : ∀ x ∈ S, ‖x‖ < R := fun x hx ↦ by
    have hle : ‖x‖ ≤ ∑ z ∈ S, ‖z‖ := Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hx
    linarith
  let c₀ : Fin d := ⟨0, NeZero.pos d⟩
  let u₀ : Token d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hc : u₀.ofLp c₀ = 0 := by rw [h0]; rfl
    change (1 : ℝ) = 0 at hc
    norm_num at hc
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let y : Token d := (R / ‖u₀‖) • u₀
  have hy_norm : ‖y‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR_pos hu₀_pos).le,
      div_mul_cancel₀ _ hu₀_pos.ne']
  have hy_notMem : y ∉ S := fun hyS ↦ (lt_irrefl R) (hy_norm ▸ hlt_R y hyS)
  refine ⟨y, hy_notMem, fun x hx ↦ ?_⟩
  have hcs : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
  have hprod : ‖y‖ * ‖x‖ < ‖y‖ * ‖y‖ := by
    rw [hy_norm]
    exact mul_lt_mul_of_pos_left (hlt_R x hx) hR_pos
  have hself : ‖y‖ * ‖y‖ = ⟪y, y⟫ := (real_inner_self_eq_norm_mul_norm y).symm
  linarith

private lemma exists_extremizing_hat_ff_layer {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (jStar : Fin N) (iStar : Fin (n jStar)) :
    ∃ pHat : FFLayer d 3,
      pHat.evalSeq (X jStar) iStar ∈ extremeTokens (pHat.evalSeq (X jStar)) ∧
      ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
        pHat.evalSeq (X j₁) ℓ₁ = pHat.evalSeq (X j₂) ℓ₂ ↔ X j₁ ℓ₁ = X j₂ ℓ₂ := by
  classical
  by_cases hext : X jStar iStar ∈ extremeTokens (X jStar)
  · refine ⟨FFLayer.id d 3, ?_, fun j₁ ℓ₁ j₂ ℓ₂ ↦ ?_⟩
    · simpa only [FFLayer.evalSeq_id] using hext
    · simp only [FFLayer.evalSeq_id]
  · let S : Finset (Token d) :=
      Finset.univ.biUnion fun j : Fin N ↦ Finset.univ.image (X j)
    have hmemS : ∀ (j : Fin N) (ℓ : Fin (n j)), X j ℓ ∈ S := fun j ℓ ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_image_of_mem (X j) (Finset.mem_univ ℓ)⟩
    obtain ⟨y, hy_notMem, hy_inner⟩ := exists_token_outside_norm_ball S
    obtain ⟨pHat, _, hpHat_star, hpHat_rest⟩ :=
      exists_hat_ff_layer_finset S (X jStar iStar) y
    have hinjOn : Set.InjOn pHat.evalToken (S : Set (Token d)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      by_cases h₁ : x₁ = X jStar iStar <;> by_cases h₂ : x₂ = X jStar iStar
      · exact h₁.trans h₂.symm
      · exfalso
        rw [h₁, hpHat_star, hpHat_rest x₂ hx₂ h₂] at heq
        exact hy_notMem (heq ▸ hx₂)
      · exfalso
        rw [h₂, hpHat_star, hpHat_rest x₁ hx₁ h₁] at heq
        exact hy_notMem (heq.symm ▸ hx₁)
      · rwa [hpHat_rest x₁ hx₁ h₁, hpHat_rest x₂ hx₂ h₂] at heq
    have hext_new : pHat.evalSeq (X jStar) iStar ∈ extremeTokens (pHat.evalSeq (X jStar)) := by
      refine mem_extremeTokens_of_strict_inner_max y fun ℓ hℓ ↦ ?_
      have hxne : X jStar ℓ ≠ X jStar iStar := fun h ↦ hℓ (hinj jStar h)
      have heval_ℓ : pHat.evalSeq (X jStar) ℓ = X jStar ℓ :=
        hpHat_rest (X jStar ℓ) (hmemS jStar ℓ) hxne
      have heval_star : pHat.evalSeq (X jStar) iStar = y := hpHat_star
      rw [heval_ℓ, heval_star]
      exact hy_inner (X jStar ℓ) (hmemS jStar ℓ)
    refine ⟨pHat, hext_new, fun j₁ ℓ₁ j₂ ℓ₂ ↦ ?_⟩
    exact ⟨fun h ↦ hinjOn (hmemS j₁ ℓ₁) (hmemS j₂ ℓ₂) h, fun h ↦ congrArg pHat.evalToken h⟩

private lemma exists_small_step_avoiding_collisions {d : ℕ} {ι : Type*} [Finite ι]
    (a b : ι → Token d) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ k : ι, a k + α • b k = 0 → a k = 0 ∧ b k = 0 := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun k : ι ↦ a k ≠ 0
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ k : ι, a k ≠ 0 → m ≤ ‖a k‖ := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun k ↦ ‖a k‖), ?_, fun k hk ↦
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)⟩
      rw [Finset.lt_inf'_iff]
      intro k hk
      exact norm_pos_iff.mpr (Finset.mem_filter.mp hk).2
    · refine ⟨1, one_pos, fun k hk ↦
        False.elim (hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hm
  let G : ℝ := 1 + ∑ k : ι, ‖b k‖
  have hG_pos : 0 < G := by
    have hsum : 0 ≤ ∑ k : ι, ‖b k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hG_gt : ∀ k : ι, ‖b k‖ < G := fun k ↦ by
    have hle : ‖b k‖ ≤ ∑ j : ι, ‖b j‖ :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (b j)) (Finset.mem_univ k)
    linarith
  let α : ℝ := min (1 / 2) (m / (2 * G))
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hm_pos (mul_pos two_pos hG_pos))
  have hα_lt : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨α, hα_pos, hα_lt, fun k hzero ↦ ?_⟩
  have ha0 : a k = 0 := by
    by_contra hak
    have hα_le : α ≤ m / (2 * G) := min_le_right _ _
    have hnorm_lt : ‖α • b k‖ < ‖a k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
      calc α * ‖b k‖ ≤ (m / (2 * G)) * ‖b k‖ :=
            mul_le_mul_of_nonneg_right hα_le (norm_nonneg _)
        _ < (m / (2 * G)) * G :=
            mul_lt_mul_of_pos_left (hG_gt k) (div_pos hm_pos (mul_pos two_pos hG_pos))
        _ = m / 2 := by field_simp [hG_pos.ne']
        _ < m := half_lt_self hm_pos
        _ ≤ ‖a k‖ := hm_le k hak
    have heq : a k = -(α • b k) := eq_neg_of_add_eq_zero_left hzero
    have hnorm_eq : ‖a k‖ = ‖α • b k‖ := by rw [heq, norm_neg]
    linarith
  have hb0 : b k = 0 := by
    rw [ha0, zero_add] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hα_pos.ne'
  exact ⟨ha0, hb0⟩

private lemma exists_separation_step_block {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (jStar : Fin N) (iStar : Fin (n jStar)) :
    ∃ (B : TransformerBlock d 4) (iLead : ∀ j : Fin N, Fin (n j)),
      B.IsLowRankOrScalar ∧
      iLead jStar = iStar ∧
      (∀ (j : Fin N) (i : Fin (n j)),
        hardmaxCluster (B.ff.evalSeq (X j)) B.sa.A i = {iLead j}) ∧
      ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
        B.evalHardmax (X j₁) ℓ₁ = B.evalHardmax (X j₂) ℓ₂ →
          X j₁ ℓ₁ = X j₂ ℓ₂ ∧ X j₁ (iLead j₁) = X j₂ (iLead j₂) := by
  obtain ⟨pHat, hextZ, hZ_iff⟩ := exists_extremizing_hat_ff_layer X hinj jStar iStar
  let Z : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ pHat.evalSeq (X j)
  have hinjZ : ∀ j : Fin N, Function.Injective (Z j) := fun j ℓ₁ ℓ₂ h ↦
    hinj j ((hZ_iff j ℓ₁ j ℓ₂).mp h)
  obtain ⟨pShift, v, shift, iLead, _, hiLead_star, _, _, hShift_seq, hShift_prop⟩ :=
    exists_ff_choose_leader hn Z hinjZ jStar iStar hextZ
  let Idx := (Σ j₁ : Fin N, Fin (n j₁)) × (Σ j₂ : Fin N, Fin (n j₂))
  let a : Idx → Token d := fun q ↦ Z q.1.1 q.1.2 - Z q.2.1 q.2.2
  let b : Idx → Token d := fun q ↦
    (Z q.1.1 (iLead q.1.1) - Z q.1.1 q.1.2) - (Z q.2.1 (iLead q.2.1) - Z q.2.1 q.2.2)
  obtain ⟨α, _, _, hα_avoid⟩ := exists_small_step_avoiding_collisions a b
  let B : TransformerBlock d 4 :=
    { ff := pHat.addShift shift
      sa := ⟨1 - α, α • (1 : Matrix (Fin d) (Fin d) ℝ), rankOneMat v v⟩ }
  have hlr : B.IsLowRankOrScalar := ⟨⟨α, rfl⟩, Or.inr ⟨v, rfl⟩⟩
  have hff_eq : ∀ j : Fin N, B.ff.evalSeq (X j) = pShift.evalSeq (Z j) := fun j ↦ by
    rw [FFLayer.evalSeq_addShift, hShift_seq j]
    rfl
  have hcl : ∀ (j : Fin N) (i : Fin (n j)),
      hardmaxCluster (B.ff.evalSeq (X j)) B.sa.A i = {iLead j} := fun j i ↦ by
    rw [hff_eq j]
    exact (hShift_prop j i).2.2
  have heval : ∀ (j : Fin N) (ℓ : Fin (n j)),
      B.evalHardmax (X j) ℓ = Z j ℓ + shift + α • (Z j (iLead j) - Z j ℓ) := fun j ℓ ↦ by
    have hsingle := B.sa.evalHardmax_apply_of_singleton (B.ff.evalSeq (X j)) (hcl j ℓ)
    change B.sa.evalHardmax (B.ff.evalSeq (X j)) ℓ = _
    rw [hsingle]
    have hℓ : B.ff.evalSeq (X j) ℓ = Z j ℓ + shift := by
      rw [hff_eq j, hShift_seq j]
    have hlead : B.ff.evalSeq (X j) (iLead j) = Z j (iLead j) + shift := by
      rw [hff_eq j, hShift_seq j]
    rw [hℓ, hlead]
    ext c
    simp only [B, matVec_smul, matVec_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨B, iLead, hlr, hiLead_star, hcl, fun j₁ ℓ₁ j₂ ℓ₂ hcol ↦ ?_⟩
  rw [heval j₁ ℓ₁, heval j₂ ℓ₂] at hcol
  let q : Idx := (⟨j₁, ℓ₁⟩, ⟨j₂, ℓ₂⟩)
  have hlin : a q + α • b q = 0 := by
    ext c
    have hc := congrArg (fun x : Token d ↦ x.ofLp c) hcol
    simp only [a, b, q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hc ⊢
    linarith
  obtain ⟨ha0, hb0⟩ := hα_avoid q hlin
  have hZ_tok : Z j₁ ℓ₁ = Z j₂ ℓ₂ := sub_eq_zero.mp ha0
  have hZ_lead : Z j₁ (iLead j₁) = Z j₂ (iLead j₂) := by
    have hb' : (Z j₁ (iLead j₁) - Z j₁ ℓ₁) - (Z j₂ (iLead j₂) - Z j₂ ℓ₂) = 0 := hb0
    rw [hZ_tok, sub_sub_sub_cancel_right] at hb'
    exact sub_eq_zero.mp hb'
  exact ⟨(hZ_iff j₁ ℓ₁ j₂ ℓ₂).mp hZ_tok, (hZ_iff j₁ (iLead j₁) j₂ (iLead j₂)).mp hZ_lead⟩

private lemma injective_of_step_collision {d N : ℕ} {n : Fin N → ℕ}
    {X : ∀ j : Fin N, TokenSeq d (n j)} (hinj : ∀ j : Fin N, Function.Injective (X j))
    {B : TransformerBlock d 4} {iLead : ∀ j : Fin N, Fin (n j)}
    (hcol : ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
      B.evalHardmax (X j₁) ℓ₁ = B.evalHardmax (X j₂) ℓ₂ →
        X j₁ ℓ₁ = X j₂ ℓ₂ ∧ X j₁ (iLead j₁) = X j₂ (iLead j₂))
    (j : Fin N) : Function.Injective (B.evalHardmax (X j)) :=
  fun ℓ₁ ℓ₂ h ↦ hinj j (hcol j ℓ₁ j ℓ₂ h).1

private lemma range_ne_of_step_collision {d N : ℕ} {n : Fin N → ℕ}
    {X : ∀ j : Fin N, TokenSeq d (n j)}
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    {B : TransformerBlock d 4} {iLead : ∀ j : Fin N, Fin (n j)}
    (hcol : ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
      B.evalHardmax (X j₁) ℓ₁ = B.evalHardmax (X j₂) ℓ₂ →
        X j₁ ℓ₁ = X j₂ ℓ₂ ∧ X j₁ (iLead j₁) = X j₂ (iLead j₂))
    {j j' : Fin N} (hne : j ≠ j') :
    Set.range (B.evalHardmax (X j)) ≠ Set.range (B.evalHardmax (X j')) := by
  intro heq
  apply hdist hne
  apply Set.Subset.antisymm
  · rintro _ ⟨ℓ, rfl⟩
    have hmem : B.evalHardmax (X j) ℓ ∈ Set.range (B.evalHardmax (X j')) :=
      heq ▸ Set.mem_range_self ℓ
    rcases hmem with ⟨ℓ', hℓ'⟩
    exact ⟨ℓ', (hcol j' ℓ' j ℓ hℓ').1⟩
  · rintro _ ⟨ℓ', rfl⟩
    have hmem : B.evalHardmax (X j') ℓ' ∈ Set.range (B.evalHardmax (X j)) :=
      heq.symm ▸ Set.mem_range_self ℓ'
    rcases hmem with ⟨ℓ, hℓ⟩
    exact ⟨ℓ, (hcol j ℓ j' ℓ' hℓ).1⟩

private lemma disjoint_of_step_collision {d N : ℕ} {n : Fin N → ℕ}
    {X : ∀ j : Fin N, TokenSeq d (n j)}
    {B : TransformerBlock d 4} {iLead : ∀ j : Fin N, Fin (n j)}
    (hcol : ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
      B.evalHardmax (X j₁) ℓ₁ = B.evalHardmax (X j₂) ℓ₂ →
        X j₁ ℓ₁ = X j₂ ℓ₂ ∧ X j₁ (iLead j₁) = X j₂ (iLead j₂))
    {j₁ j₂ : Fin N} (hdisj : Disjoint (Set.range (X j₁)) (Set.range (X j₂))) :
    Disjoint (Set.range (B.evalHardmax (X j₁))) (Set.range (B.evalHardmax (X j₂))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨ℓ₁, rfl⟩ ⟨ℓ₂, h⟩
  exact Set.disjoint_left.mp hdisj ⟨ℓ₁, rfl⟩ ⟨ℓ₂, (hcol j₂ ℓ₂ j₁ ℓ₁ h).1⟩

private lemma disjoint_star_of_notMem {d N : ℕ} {n : Fin N → ℕ}
    {X : ∀ j : Fin N, TokenSeq d (n j)}
    {B : TransformerBlock d 4} {iLead : ∀ j : Fin N, Fin (n j)}
    {jStar : Fin N} {iStar : Fin (n jStar)} (hstar : iLead jStar = iStar)
    (hcol : ∀ (j₁ : Fin N) (ℓ₁ : Fin (n j₁)) (j₂ : Fin N) (ℓ₂ : Fin (n j₂)),
      B.evalHardmax (X j₁) ℓ₁ = B.evalHardmax (X j₂) ℓ₂ →
        X j₁ ℓ₁ = X j₂ ℓ₂ ∧ X j₁ (iLead j₁) = X j₂ (iLead j₂))
    {j : Fin N} (hnotMem : X jStar iStar ∉ Set.range (X j)) :
    Disjoint (Set.range (B.evalHardmax (X jStar))) (Set.range (B.evalHardmax (X j))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨ℓ₁, rfl⟩ ⟨ℓ₂, h⟩
  have hlead := (hcol j ℓ₂ jStar ℓ₁ h).2
  rw [hstar] at hlead
  exact hnotMem ⟨iLead j, hlead⟩

/-! ### Section 5.2: Inductive Multi-Sequence Hardmax Separation (Lemma 5.1) -/

private lemma exists_one_block_separate_of_notMem_prefix {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    {r : ℕ} (k : Fin N) (hk_eq : k.val = r) (i₀ : Fin (n k))
    (hpre_disj : ∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r → j₂.val < r → j₁ ≠ j₂ →
      Disjoint (Set.range (X j₁)) (Set.range (X j₂)))
    (hnotMem : ∀ j : Fin N, j.val < r → X k i₀ ∉ Set.range (X j)) :
    ∃ B : TransformerBlock d 4,
      B.IsLowRankOrScalar ∧
      (∀ j : Fin N, Transformer.HasSingletonHardmaxClusters [B] (X j)) ∧
      (∀ j : Fin N, Function.Injective (B.evalHardmax (X j))) ∧
      (∀ ⦃j j' : Fin N⦄, j ≠ j' →
        Set.range (B.evalHardmax (X j)) ≠ Set.range (B.evalHardmax (X j'))) ∧
      (∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r + 1 → j₂.val < r + 1 → j₁ ≠ j₂ →
        Disjoint (Set.range (B.evalHardmax (X j₁))) (Set.range (B.evalHardmax (X j₂)))) := by
  obtain ⟨B, iLead, hlr, hstar, hcl, hcol⟩ :=
    exists_separation_step_block hn X hinj k i₀
  refine ⟨B, hlr,
    fun j ↦ ⟨fun i ↦ ⟨iLead j, hcl j i⟩, trivial⟩,
    injective_of_step_collision hinj hcol,
    fun _ _ hne ↦ range_ne_of_step_collision hdist hcol hne,
    fun j₁ j₂ hj₁ hj₂ hne ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with hj₁_lt | hj₁_eq
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hj₂_lt | hj₂_eq
    · exact disjoint_of_step_collision hcol (hpre_disj hj₁_lt hj₂_lt hne)
    · have hjk : j₂ = k := Fin.ext (hj₂_eq.trans hk_eq.symm)
      subst hjk
      exact (disjoint_star_of_notMem hstar hcol (hnotMem j₁ hj₁_lt)).symm
  · have hjk : j₁ = k := Fin.ext (hj₁_eq.trans hk_eq.symm)
    subst hjk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with hj₂_lt | hj₂_eq
    · exact disjoint_star_of_notMem hstar hcol (hnotMem j₂ hj₂_lt)
    · exact False.elim (hne (Fin.ext (hk_eq.trans hj₂_eq.symm)))

private lemma exists_step_separate_next {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    {r : ℕ} (hr_lt : r < N)
    (hpre_disj : ∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r → j₂.val < r → j₁ ≠ j₂ →
      Disjoint (Set.range (X j₁)) (Set.range (X j₂))) :
    ∃ T_step : Transformer d 4,
      T_step.length ≤ 2 ∧
      T_step.IsLowRankOrScalar ∧
      (∀ j : Fin N, T_step.HasSingletonHardmaxClusters (X j)) ∧
      (∀ j : Fin N, Function.Injective (T_step.evalHardmax (X j))) ∧
      (∀ ⦃j j' : Fin N⦄, j ≠ j' →
        Set.range (T_step.evalHardmax (X j)) ≠ Set.range (T_step.evalHardmax (X j'))) ∧
      (∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r + 1 → j₂.val < r + 1 → j₁ ≠ j₂ →
        Disjoint (Set.range (T_step.evalHardmax (X j₁)))
          (Set.range (T_step.evalHardmax (X j₂)))) := by
  let k : Fin N := ⟨r, hr_lt⟩
  let i₀ : Fin (n k) := ⟨0, NeZero.pos (n k)⟩
  by_cases hmem : ∃ j₀ : Fin N, j₀.val < r ∧ X k i₀ ∈ Set.range (X j₀)
  · obtain ⟨j₀, hj₀_lt, hi₀_mem⟩ := hmem
    have hkj₀ : k ≠ j₀ := fun h ↦ (Nat.ne_of_lt hj₀_lt) (congrArg Fin.val h).symm
    have hrange_ne : Set.range (X k) ≠ Set.range (X j₀) := hdist hkj₀
    have hpre_step : ∃ B₁ : TransformerBlock d 4,
        B₁.IsLowRankOrScalar ∧
        (∀ j : Fin N, Transformer.HasSingletonHardmaxClusters [B₁] (X j)) ∧
        (∀ j : Fin N, Function.Injective (B₁.evalHardmax (X j))) ∧
        (∀ ⦃j j' : Fin N⦄, j ≠ j' →
          Set.range (B₁.evalHardmax (X j)) ≠ Set.range (B₁.evalHardmax (X j'))) ∧
        (∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r → j₂.val < r → j₁ ≠ j₂ →
          Disjoint (Set.range (B₁.evalHardmax (X j₁))) (Set.range (B₁.evalHardmax (X j₂)))) ∧
        (∀ j : Fin N, j.val < r → B₁.evalHardmax (X k) i₀ ∉ Set.range (B₁.evalHardmax (X j))) := by
      have hchoice : ∃ (jStar : Fin N) (iStar : Fin (n jStar)),
          ∀ iLead : ∀ j : Fin N, Fin (n j),
            iLead jStar = iStar → X j₀ (iLead j₀) ≠ X k (iLead k) := by
        by_cases hsub : Set.range (X k) ⊆ Set.range (X j₀)
        · obtain ⟨_, ⟨r₁, rfl⟩, hr₁⟩ :=
            Set.not_subset.mp fun h₂ ↦ hrange_ne (Set.Subset.antisymm hsub h₂)
          exact ⟨j₀, r₁, fun iLead hstar h ↦ hr₁ ⟨iLead k, by rwa [hstar, eq_comm] at h⟩⟩
        · obtain ⟨_, ⟨ℓ₁, rfl⟩, hℓ₁⟩ := Set.not_subset.mp hsub
          exact ⟨k, ℓ₁, fun iLead hstar h ↦ hℓ₁ ⟨iLead j₀, by rwa [hstar] at h⟩⟩
      obtain ⟨jStar, iStar, hLead_ne⟩ := hchoice
      obtain ⟨B₁, iLead₁, hlr₁, hstar₁, hcl₁, hcol₁⟩ :=
        exists_separation_step_block hn X hinj jStar iStar
      refine ⟨B₁, hlr₁,
        fun j ↦ ⟨fun i ↦ ⟨iLead₁ j, hcl₁ j i⟩, trivial⟩,
        injective_of_step_collision hinj hcol₁,
        fun _ _ hne ↦ range_ne_of_step_collision hdist hcol₁ hne,
        fun j₁ j₂ hj₁ hj₂ hne ↦ disjoint_of_step_collision hcol₁ (hpre_disj hj₁ hj₂ hne),
        fun j hj_lt ⟨ℓ, hℓ⟩ ↦ ?_⟩
      obtain ⟨h_tok, h_lead⟩ := hcol₁ j ℓ k i₀ hℓ
      have hjj₀ : j = j₀ := by
        by_contra hne
        exact Set.disjoint_left.mp (hpre_disj hj_lt hj₀_lt hne) ⟨ℓ, h_tok⟩ hi₀_mem
      subst hjj₀
      exact hLead_ne iLead₁ hstar₁ h_lead
    obtain ⟨B₁, hlr₁, hcl₁, hinj₁, hdist₁, hdisj₁, hnotMem₁⟩ := hpre_step
    let X₁ : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ B₁.evalHardmax (X j)
    obtain ⟨B₂, hlr₂, hcl₂, hinj₂, hdist₂, hdisj₂⟩ :=
      exists_one_block_separate_of_notMem_prefix hn X₁ hinj₁ hdist₁ k rfl i₀ hdisj₁ hnotMem₁
    refine ⟨[B₁, B₂], by simp, by simp [hlr₁, hlr₂], fun j ↦ ?_,
      fun j ↦ by simpa using hinj₂ j,
      fun j j' hne ↦ by simpa using hdist₂ hne,
      fun j₁ j₂ hj₁ hj₂ hne ↦ by simpa using hdisj₂ hj₁ hj₂ hne⟩
    have h₁ := hcl₁ j
    have h₂ := hcl₂ j
    simp only [Transformer.hasSingletonHardmaxClusters_cons,
      Transformer.hasSingletonHardmaxClusters_nil] at h₁ h₂ ⊢
    exact ⟨h₁.1, h₂⟩
  · push Not at hmem
    obtain ⟨B, hlr, hcl, hinj', hdist', hdisj'⟩ :=
      exists_one_block_separate_of_notMem_prefix hn X hinj hdist k rfl i₀ hpre_disj hmem
    exact ⟨[B], by simp, by simp [hlr], hcl,
      fun j ↦ by simpa using hinj' j,
      fun j j' hne ↦ by simpa using hdist' hne,
      fun j₁ j₂ hj₁ hj₂ hne ↦ by simpa using hdisj' hj₁ hj₂ hne⟩

private lemma exists_prefix_separation_transformer {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    (r : ℕ) (hr : r ≤ N) :
    ∃ T : Transformer d 4,
      T.length ≤ 2 * (r - 1) ∧
      T.IsLowRankOrScalar ∧
      (∀ j : Fin N, T.HasSingletonHardmaxClusters (X j)) ∧
      (∀ j : Fin N, Function.Injective (T.evalHardmax (X j))) ∧
      (∀ ⦃j j' : Fin N⦄, j ≠ j' →
        Set.range (T.evalHardmax (X j)) ≠ Set.range (T.evalHardmax (X j'))) ∧
      (∀ ⦃j₁ j₂ : Fin N⦄, j₁.val < r → j₂.val < r → j₁ ≠ j₂ →
        Disjoint (Set.range (T.evalHardmax (X j₁))) (Set.range (T.evalHardmax (X j₂)))) := by
  induction r with
  | zero =>
    refine ⟨[], by simp, Transformer.isLowRankOrScalar_nil, fun _ ↦ trivial, hinj, hdist,
      fun _ _ hj₁ _ _ ↦ False.elim (Nat.not_lt_zero _ hj₁)⟩
  | succ r ih =>
    rcases r.eq_zero_or_pos with rfl | hr_pos
    · refine ⟨[], by simp, Transformer.isLowRankOrScalar_nil, fun _ ↦ trivial, hinj, hdist,
        fun j₁ j₂ hj₁ hj₂ hne ↦ ?_⟩
      have hj₁0 : j₁.val = 0 := Nat.lt_one_iff.mp hj₁
      have hj₂0 : j₂.val = 0 := Nat.lt_one_iff.mp hj₂
      exact False.elim (hne (Fin.ext (hj₁0.trans hj₂0.symm)))
    · obtain ⟨T_prev, hlen_prev, hlr_prev, hcl_prev, hinj_prev, hdist_prev, hdisj_prev⟩ :=
        ih (Nat.le_of_succ_le hr)
      let X_prev : ∀ j : Fin N, TokenSeq d (n j) := fun j ↦ T_prev.evalHardmax (X j)
      obtain ⟨T_step, hlen_step, hlr_step, hcl_step, hinj_step, hdist_step, hdisj_step⟩ :=
        exists_step_separate_next hn X_prev hinj_prev hdist_prev hr hdisj_prev
      refine ⟨T_prev ++ T_step, ?_,
        (Transformer.isLowRankOrScalar_append T_prev T_step).mpr ⟨hlr_prev, hlr_step⟩,
        fun j ↦ (Transformer.hasSingletonHardmaxClusters_append T_prev T_step (X j)).mpr
          ⟨hcl_prev j, hcl_step j⟩,
        fun j ↦ by simpa only [Transformer.evalHardmax_append] using hinj_step j,
        fun j j' hne ↦ by simpa only [Transformer.evalHardmax_append] using hdist_step hne,
        fun j₁ j₂ hj₁ hj₂ hne ↦ by
          simpa only [Transformer.evalHardmax_append] using hdisj_step hj₁ hj₂ hne⟩
      rw [List.length_append]
      omega

/-- Given $N$ non-empty sequences of pairwise distinct tokens in $\mathbb{R}^d$ ($d \ge 1$) with
pairwise distinct token sets, there exists a width-$4$ low-rank/scalar transformer `T_sep` of at
most $1 + 2(N - 1)$ blocks that preserves within-sequence token injectivity, separates all distinct
sequences into pairwise disjoint token sets under hardmax evaluation, maintains singleton hardmax
attention clusters at every block, and satisfies zero-temperature softmax convergence on every
input sequence. -/
theorem exists_hardmax_separation_transformer {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j')) :
    ∃ T_sep : Transformer d 4,
      T_sep.length ≤ 1 + 2 * (N - 1) ∧
      T_sep.IsLowRankOrScalar ∧
      (∀ j : Fin N, T_sep.HasSingletonHardmaxClusters (X j)) ∧
      (∀ j : Fin N, Function.Injective (T_sep.evalHardmax (X j))) ∧
      (∀ ⦃j j' : Fin N⦄, j ≠ j' →
        Disjoint (Set.range (T_sep.evalHardmax (X j)))
          (Set.range (T_sep.evalHardmax (X j')))) ∧
      (∀ j : Fin N,
        Filter.Tendsto (fun τ : ℝ ↦ T_sep.evalSoftmax τ (X j))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (T_sep.evalHardmax (X j)))) := by
  obtain ⟨T_sep, hlen, hlr, hcl, hinj_out, _, hdisj_out⟩ :=
    exists_prefix_separation_transformer hn X hinj hdist N le_rfl
  refine ⟨T_sep, by omega, hlr, hcl, hinj_out,
    fun j j' hne ↦ hdisj_out j.isLt j'.isLt hne,
    fun j ↦ T_sep.tendsto_evalSoftmax_of_hasSingletonHardmaxClusters tendsto_const_nhds (hcl j)⟩

/-! ### Section 6.1: Softmax Sequence Separation -/

private lemma sigma_injective_iff_injective_and_disjoint {d N : ℕ} {n : Fin N → ℕ}
    (Y : ∀ j : Fin N, TokenSeq d (n j)) :
    Function.Injective (fun p : Σ j : Fin N, Fin (n j) ↦ Y p.1 p.2) ↔
      (∀ j : Fin N, Function.Injective (Y j)) ∧
        (∀ ⦃j j' : Fin N⦄, j ≠ j' → Disjoint (Set.range (Y j)) (Set.range (Y j'))) := by
  constructor
  · intro hinj
    refine ⟨fun j i₁ i₂ h ↦ ?_, fun j j' hne ↦ ?_⟩
    · have hp : (⟨j, i₁⟩ : Σ k : Fin N, Fin (n k)) = ⟨j, i₂⟩ := hinj h
      exact Sigma.mk.inj_iff.mp hp |>.2 |> eq_of_heq
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨i', h⟩
      have hp : (⟨j', i'⟩ : Σ k : Fin N, Fin (n k)) = ⟨j, i⟩ := hinj h
      exact hne (congrArg Sigma.fst hp).symm
  · rintro ⟨hinj, hdisj⟩ ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
    by_cases hjj : j₁ = j₂
    · subst hjj
      exact congrArg (Sigma.mk j₁) (hinj j₁ h)
    · exfalso
      exact Set.disjoint_left.mp (hdisj hjj) ⟨i₁, rfl⟩ ⟨i₂, h.symm⟩

/-- Given $N$ non-empty sequences of pairwise distinct tokens in $\mathbb{R}^d$ ($d \ge 1$) with
pairwise distinct token sets and any tolerance $\varepsilon > 0$, there exist a width-$4$
low-rank/scalar transformer `T_sep` of at most $1 + 2(N - 1)$ blocks and a temperature threshold
$\tau_0 > 0$ such that hardmax evaluation separates the sequences, softmax evaluation converges to
hardmax evaluation as $\tau \to 0^+$, and for every $0 < \tau < \tau_0$ the softmax outputs remain
injective within each sequence, pairwise disjoint across distinct sequences, and within
$\varepsilon$ of the hardmax outputs at every token. -/
theorem exists_softmax_separation_transformer {d N : ℕ} [NeZero d] {n : Fin N → ℕ}
    (hn : ∀ j : Fin N, NeZero (n j))
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hinj : ∀ j : Fin N, Function.Injective (X j))
    (hdist : ∀ ⦃j j' : Fin N⦄, j ≠ j' → Set.range (X j) ≠ Set.range (X j'))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (T_sep : Transformer d 4) (τ₀ : ℝ),
      0 < τ₀ ∧
      T_sep.length ≤ 1 + 2 * (N - 1) ∧
      T_sep.IsLowRankOrScalar ∧
      (∀ j : Fin N, Function.Injective (T_sep.evalHardmax (X j))) ∧
      (∀ ⦃j j' : Fin N⦄, j ≠ j' →
        Disjoint (Set.range (T_sep.evalHardmax (X j)))
          (Set.range (T_sep.evalHardmax (X j')))) ∧
      (∀ j : Fin N,
        Filter.Tendsto (fun τ : ℝ ↦ T_sep.evalSoftmax τ (X j))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (T_sep.evalHardmax (X j)))) ∧
      ∀ τ : ℝ, 0 < τ → τ < τ₀ →
        (∀ j : Fin N, Function.Injective (T_sep.evalSoftmax τ (X j))) ∧
        (∀ ⦃j j' : Fin N⦄, j ≠ j' →
          Disjoint (Set.range (T_sep.evalSoftmax τ (X j)))
            (Set.range (T_sep.evalSoftmax τ (X j')))) ∧
        (∀ (j : Fin N) (i : Fin (n j)),
          ‖T_sep.evalSoftmax τ (X j) i - T_sep.evalHardmax (X j) i‖ < ε) := by
  obtain ⟨T_sep, hlen, hlr, _, hinj0, hdisj0, htend⟩ :=
    exists_hardmax_separation_transformer hn X hinj hdist
  let TokIdx := Σ j : Fin N, Fin (n j)
  have hp_tend : ∀ p : TokIdx,
      Filter.Tendsto (fun τ : ℝ ↦ T_sep.evalSoftmax τ (X p.1) p.2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (T_sep.evalHardmax (X p.1) p.2)) :=
    fun p ↦ (tendsto_pi_nhds.mp (htend p.1)) p.2
  have hy₀_inj : Function.Injective (fun p : TokIdx ↦ T_sep.evalHardmax (X p.1) p.2) :=
    (sigma_injective_iff_injective_and_disjoint (fun j ↦ T_sep.evalHardmax (X j))).mpr
      ⟨hinj0, hdisj0⟩
  have hev_close : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ p : TokIdx, ‖T_sep.evalSoftmax τ (X p.1) p.2 - T_sep.evalHardmax (X p.1) p.2‖ < ε := by
    refine Filter.eventually_all.mpr fun p ↦ ?_
    filter_upwards [(hp_tend p).eventually
      (Metric.ball_mem_nhds (T_sep.evalHardmax (X p.1) p.2) hε)] with τ hτ
    simpa only [Metric.mem_ball, dist_eq_norm] using hτ
  have hev_distinct : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ p₁ p₂ : TokIdx, p₁ ≠ p₂ →
        T_sep.evalSoftmax τ (X p₁.1) p₁.2 ≠ T_sep.evalSoftmax τ (X p₂.1) p₂.2 := by
    refine Filter.eventually_all.mpr fun p₁ ↦ Filter.eventually_all.mpr fun p₂ ↦ ?_
    by_cases hne : p₁ = p₂
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hne)
    · have hdiff_tend : Filter.Tendsto
          (fun τ : ℝ ↦ T_sep.evalSoftmax τ (X p₁.1) p₁.2 - T_sep.evalSoftmax τ (X p₂.1) p₂.2)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (T_sep.evalHardmax (X p₁.1) p₁.2 - T_sep.evalHardmax (X p₂.1) p₂.2)) :=
        (hp_tend p₁).sub (hp_tend p₂)
      have hne0 : T_sep.evalHardmax (X p₁.1) p₁.2 - T_sep.evalHardmax (X p₂.1) p₂.2 ≠ 0 :=
        sub_ne_zero.mpr (hy₀_inj.ne hne)
      filter_upwards [hdiff_tend.eventually_ne hne0] with τ hτ _
      exact sub_ne_zero.mp hτ
  obtain ⟨τ₀, hτ₀_pos, hτ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_distinct.and hev_close)
  refine ⟨T_sep, τ₀, hτ₀_pos, hlen, hlr, hinj0, hdisj0, htend, fun τ hτ_pos hτ_lt ↦ ?_⟩
  have hmem : τ ∈ Metric.ball (0 : ℝ) τ₀ ∩ Set.Ioi 0 := by
    refine ⟨?_, hτ_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact hτ_lt
  obtain ⟨hdistτ, hcloseτ⟩ := hτ₀_sub hmem
  have hyτ_inj : Function.Injective (fun p : TokIdx ↦ T_sep.evalSoftmax τ (X p.1) p.2) :=
    fun p₁ p₂ heq ↦ by_contra fun hne ↦ hdistτ p₁ p₂ hne heq
  obtain ⟨hinjτ, hdisjτ⟩ :=
    (sigma_injective_iff_injective_and_disjoint (fun j ↦ T_sep.evalSoftmax τ (X j))).mp hyτ_inj
  exact ⟨hinjτ, hdisjτ, fun j i ↦ hcloseτ ⟨j, i⟩⟩

end Papers.arxiv_2502_02270

end
