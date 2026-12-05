module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02755.DeltaBounds

/-!
# Section 3 Local Equality of Bottleneck and Interleaving Distances

This module constructs the optimal `δ`-interleaving `(tildeAlpha, tildeBeta)` between a merge tree
`T` satisfying `4 * ε` critical-value separation (`IsCritSep T ε`) and any `ε`-interleaved merge
tree `T'`, where `δ = bottleneckRealDist T.elderBarcode T'.elderBarcode`, and deduces local
equality of the Elder Rule bottleneck pseudometric and the interleaving metric around every point
of the merge tree moduli space `MT`, proved under standard Lean axioms.

1. Forward branch maps along `alignedSourceOrder` glue continuously across closed upper rays of
   leaves of `T` to define `tildeAlpha : C(T, T')` shifting heights by `δ`.
2. Backward branch maps along `alignedTargetOrder` send matched leaves `sigmaIdx i` above `ord i`
   and unmatched leaves `k ∈ extraIdx` above `ord (wIdx hk)`, agreeing across shared ancestors in
   all three overlap regimes (matched–matched, matched–unmatched, and unmatched–unmatched) to
   define `tildeBeta : C(T', T)` shifting heights by `δ`.
3. `tildeAlpha` and `tildeBeta` form a `δ`-interleaving (`isInterleaving_tildeAlpha_tildeBeta`),
   forcing `bottleneckRealDist T.elderBarcode T'.elderBarcode = T.interleavingDist T'` whenever
   `T.interleavingDist T' ≤ ε`, and yielding neighborhood local equality `thm_localeq` on `MT`.

## Main declarations

- `Papers.arxiv_2509_02755.tildeAlpha`, `Papers.arxiv_2509_02755.tildeAlpha_shift_nonneg`,
  `Papers.arxiv_2509_02755.tildeAlpha_apply_of_le`,
  `Papers.arxiv_2509_02755.ord_sigmaIdx_le_tildeAlpha`,
  `Papers.arxiv_2509_02755.toFun_tildeAlpha`.
- `Papers.arxiv_2509_02755.tildeBeta`,
  `Papers.arxiv_2509_02755.tildeBeta_sigmaIdx_shift_nonneg`,
  `Papers.arxiv_2509_02755.tildeBeta_extraIdx_shift_nonneg`,
  `Papers.arxiv_2509_02755.tildeBeta_apply_of_sigmaIdx_le`,
  `Papers.arxiv_2509_02755.tildeBeta_apply_of_mem_extraIdx_le`,
  `Papers.arxiv_2509_02755.ord_le_tildeBeta_of_sigmaIdx_le`,
  `Papers.arxiv_2509_02755.ord_wIdx_le_tildeBeta_of_mem_extraIdx_le`,
  `Papers.arxiv_2509_02755.toFun_tildeBeta`.
- `Papers.arxiv_2509_02755.isInterleaving_tildeAlpha_tildeBeta`,
  `Papers.arxiv_2509_02755.monotone_tildeAlpha`, `Papers.arxiv_2509_02755.monotone_tildeBeta`,
  `Papers.arxiv_2509_02755.bottleneck_eq_interleaving_of_isCritSep`,
  `Papers.arxiv_2509_02755.bottleneck_eq_interleaving_of_lt_critSepRadius`,
  `Papers.arxiv_2509_02755.exists_ball_bottleneck_eq_interleaving`,
  `Papers.arxiv_2509_02755.thm_localeq`.

## Source correspondence

- David Beers and Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  `arXiv:2509.02755` (`main.tex`, Section 3, lines 322–328 and
  627–709): statement of `\label{thm:localeq}` (Theorem 7, lines 322–328), construction of `α̃`
  (lines 628–638), construction and branch compatibility of `β̃` (lines 639–688), verification of
  the `δ`-interleaving identities and conclusion of Theorem 7 (lines 689–709).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology Filter Topology
open ExtendedPersistence

/-! ### 1. Finite-Closed-Cover Gluing and Merge-Tree Ancestor Helpers -/

section Helpers

private lemma continuous_of_closed_cover {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Finite ι] (C_set : ι → Set X) (g : ι → X → Y) (f : X → Y)
    (hC : ∀ i, IsClosed (C_set i)) (hcov : ∀ x, ∃ i, x ∈ C_set i)
    (hg : ∀ i, Continuous (g i)) (hfg : ∀ i x, x ∈ C_set i → f x = g i x) :
    Continuous f := by
  rw [continuous_iff_isClosed]; intro F hF
  have heq : f ⁻¹' F = ⋃ i : ι, C_set i ∩ g i ⁻¹' F := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun hx ↦ let ⟨i, hi⟩ := hcov x; ⟨i, hi, hfg i x hi ▸ hx⟩,
      fun ⟨i, hi, hgx⟩ ↦ hfg i x hi ▸ hgx⟩
  rw [heq]
  exact isClosed_iUnion_of_finite fun i ↦ (hC i).inter (hF.preimage (hg i))

private lemma isClosed_Ici_mergeTree {W : Type*} [Fintype W] (M : MergeTree W) (a : M) :
    IsClosed {x : M | a ≤ x} :=
  M.isClosed_le.preimage (continuous_const.prodMk continuous_id)

private lemma continuous_iShift_max_zero {X W : Type*} [TopologicalSpace X] [Fintype W]
    (M : MergeTree W) {s : X → ℝ} (hs : Continuous s) (y₀ : M) :
    Continuous (fun x ↦ M.iShift (max 0 (s x)) (le_max_left 0 (s x)) y₀) :=
  M.continuous_iShift.comp
    (((continuous_const.max hs).subtype_mk fun x ↦ le_max_left 0 (s x)).prodMk continuous_const)

private lemma iShift_max_zero_eq {W : Type*} [Fintype W] (M : MergeTree W) {t : ℝ} (ht : 0 ≤ t)
    (y₀ : M) : M.iShift (max 0 t) (le_max_left 0 t) y₀ = M.iShift t ht y₀ :=
  (M.iShift_eq_of_le ht (M.le_iShift _ _ y₀) (by rw [M.toFun_iShift, max_eq_right ht])).symm

private lemma le_of_le_of_toFun_le {W : Type*} [Fintype W] (M : MergeTree W) {a u v : M}
    (hau : a ≤ u) (hav : a ≤ v) (hM : M u ≤ M v) : u ≤ v :=
  (M.totalOrder_above hau hav).elim id fun hvu ↦
    (eq_of_le_of_not_lt hvu fun hlt ↦ not_lt_of_ge hM (M.strictMono_of_le hlt)).ge

private lemma eq_of_le_of_toFun_eq {W : Type*} [Fintype W] (M : MergeTree W) {a u v : M}
    (hau : a ≤ u) (hav : a ≤ v) (hM : M u = M v) : u = v :=
  le_antisymm (le_of_le_of_toFun_le M hau hav hM.le) (le_of_le_of_toFun_le M hav hau hM.symm.le)

end Helpers

/-! ### 2. Forward Map `tildeAlpha : C(T, T')` -/

section TildeAlpha

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

private noncomputable def alphaBranch (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) (x : T) : T' :=
  T'.iShift (max 0 (T x + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))))
    (le_max_left _ _) (alignedTargetOrder hε hInt (sigmaIdx hε hInt i))

private lemma continuous_alphaBranch (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) : Continuous (alphaBranch hε hInt i) :=
  continuous_iShift_max_zero T' ((T.continuous.add continuous_const).sub continuous_const) _

/-- Nonnegativity of the forward height shift above `alignedSourceOrder i`. -/
theorem tildeAlpha_shift_nonneg (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {x : T} (hx : alignedSourceOrder hε hInt i ≤ x) :
    0 ≤ T x + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) := by
  linarith [T.monotone_toFun hx, (abs_le.mp (abs_sigmaLeaf_sub_le_bottleneck hε hInt i)).2]

private lemma toFun_alphaBranch_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {x : T} (hx : alignedSourceOrder hε hInt i ≤ x) :
    T' (alphaBranch hε hInt i x) = T x + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  dsimp only [alphaBranch]
  rw [T'.toFun_iShift, max_eq_right (tildeAlpha_shift_nonneg hε hInt hx)]; ring

private lemma alphaBranch_eq_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i j : Fin T.leaves.card} {x : T}
    (hi : alignedSourceOrder hε hInt i ≤ x) (hj : alignedSourceOrder hε hInt j ≤ x) :
    alphaBranch hε hInt i x = alphaBranch hε hInt j x := by
  let ord' := alignedTargetOrder hε hInt
  let L' := T'.lca (ord' (sigmaIdx hε hInt i)) (ord' (sigmaIdx hε hInt j))
  have hTL' : T' L' ≤ T x + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
    linarith [T.monotone_toFun (T.lca_le hi hj),
      (abs_le.mp (abs_lca_sub_lca_sigmaIdx_le_bottleneck hε hInt i j)).1]
  have hLi : L' ≤ alphaBranch hε hInt i x :=
    le_of_le_of_toFun_le T' (T'.le_lca_left _ _) (T'.le_iShift _ _ _)
      ((toFun_alphaBranch_of_le hε hInt hi).symm ▸ hTL')
  have hLj : L' ≤ alphaBranch hε hInt j x :=
    le_of_le_of_toFun_le T' (T'.le_lca_right _ _) (T'.le_iShift _ _ _)
      ((toFun_alphaBranch_of_le hε hInt hj).symm ▸ hTL')
  exact eq_of_le_of_toFun_eq T' hLi hLj
    ((toFun_alphaBranch_of_le hε hInt hi).trans (toFun_alphaBranch_of_le hε hInt hj).symm)

/-- Forward continuous map `α̃ : C(T, T')` of the optimal `δ`-interleaving associated to an
`ε`-interleaving `(α, β)` under `4 * ε` critical-value separation on `T`. -/
noncomputable def tildeAlpha (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    C(T, T') where
  toFun x :=
    let hl := T.exists_leaf_le x
    alphaBranch hε hInt ((alignedSourceOrder hε hInt).indexOf hl.choose_spec.1) x
  continuous_toFun := by
    let ord := alignedSourceOrder hε hInt
    refine continuous_of_closed_cover (fun i : Fin T.leaves.card ↦ {x : T | ord i ≤ x})
      (alphaBranch hε hInt) _ (fun i ↦ isClosed_Ici_mergeTree T (ord i))
      (fun x ↦ ?_) (continuous_alphaBranch hε hInt) (fun i x hx ↦ ?_)
    · obtain ⟨l, hl, hlx⟩ := T.exists_leaf_le x
      exact ⟨ord.indexOf hl, by simpa only [Set.mem_ofPred_eq, ord.apply_indexOf hl] using hlx⟩
    · let hl := T.exists_leaf_le x
      have hj : ord (ord.indexOf hl.choose_spec.1) ≤ x := by
        simpa only [ord.apply_indexOf hl.choose_spec.1] using hl.choose_spec.2
      exact alphaBranch_eq_of_le hε hInt hj hx

private lemma tildeAlpha_eq_alphaBranch_of_le (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {i : Fin T.leaves.card} {x : T}
    (hx : alignedSourceOrder hε hInt i ≤ x) :
    tildeAlpha hε hInt x = alphaBranch hε hInt i x := by
  let ord := alignedSourceOrder hε hInt; let hl := T.exists_leaf_le x
  have hj : ord (ord.indexOf hl.choose_spec.1) ≤ x := by
    simpa only [ord.apply_indexOf hl.choose_spec.1] using hl.choose_spec.2
  exact alphaBranch_eq_of_le hε hInt hj hx

/-- Explicit shift formula for `tildeAlpha hε hInt x` above `alignedSourceOrder i`. -/
theorem tildeAlpha_apply_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {x : T} (hx : alignedSourceOrder hε hInt i ≤ x) :
    tildeAlpha hε hInt x =
      T'.iShift (T x + bottleneckRealDist T.elderBarcode T'.elderBarcode -
          T' (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)))
        (tildeAlpha_shift_nonneg hε hInt hx) (alignedTargetOrder hε hInt (sigmaIdx hε hInt i)) :=
  (tildeAlpha_eq_alphaBranch_of_le hε hInt hx).trans
    (iShift_max_zero_eq T' (tildeAlpha_shift_nonneg hε hInt hx) _)

/-- Ancestor bound `alignedTargetOrder (sigmaIdx i) ≤ tildeAlpha hε hInt x` when
`alignedSourceOrder i ≤ x`. -/
theorem ord_sigmaIdx_le_tildeAlpha (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {x : T} (hx : alignedSourceOrder hε hInt i ≤ x) :
    alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ tildeAlpha hε hInt x := by
  rw [tildeAlpha_eq_alphaBranch_of_le hε hInt hx]; exact T'.le_iShift _ _ _

/-- Height-shift identity `T' (tildeAlpha hε hInt x) = T x + δ` for every `x : T`. -/
@[simp, grind =] theorem toFun_tildeAlpha (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (x : T) :
    T' (tildeAlpha hε hInt x) = T x + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord := alignedSourceOrder hε hInt
  obtain ⟨l, hl, hlx⟩ := T.exists_leaf_le x
  have hx : ord (ord.indexOf hl) ≤ x := by simpa only [ord.apply_indexOf hl] using hlx
  rw [tildeAlpha_eq_alphaBranch_of_le hε hInt hx, toFun_alphaBranch_of_le hε hInt hx]

end TildeAlpha

/-! ### 3. Backward Map `tildeBeta : C(T', T)` -/

section TildeBeta

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

private noncomputable def betaSourceIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (k : Fin T'.leaves.card) : Fin T.leaves.card := by
  classical
  exact if hk : k ∈ extraIdx hε hInt then wIdx hε hInt hk
    else ((not_mem_extraIdx_iff hε hInt).mp hk).choose

private lemma betaSourceIdx_of_mem_extraIdx (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {k : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) :
    betaSourceIdx hε hInt k = wIdx hε hInt hk := by
  classical unfold betaSourceIdx; split_ifs; rfl

private lemma betaSourceIdx_sigmaIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) : betaSourceIdx hε hInt (sigmaIdx hε hInt i) = i := by
  classical
  unfold betaSourceIdx; split_ifs with hk
  · exact False.elim ((mem_extraIdx_iff hε hInt).mp hk i rfl)
  · exact sigmaIdx_injective hε hInt ((not_mem_extraIdx_iff hε hInt).mp hk).choose_spec

private noncomputable def betaBranchAt (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (i : Fin T.leaves.card) (y : T') : T :=
  T.iShift (max 0 (T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T (alignedSourceOrder hε hInt i)))
    (le_max_left _ _) (alignedSourceOrder hε hInt i)

private noncomputable def betaBranch (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (k : Fin T'.leaves.card) (y : T') : T :=
  betaBranchAt hε hInt (betaSourceIdx hε hInt k) y

private lemma continuous_betaBranch (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    (k : Fin T'.leaves.card) : Continuous (betaBranch hε hInt k) :=
  continuous_iShift_max_zero T ((T'.continuous.add continuous_const).sub continuous_const) _

private lemma betaBranch_congr_sourceIdx (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} (h : betaSourceIdx hε hInt k = betaSourceIdx hε hInt q) (y : T') :
    betaBranch hε hInt k y = betaBranch hε hInt q y := by
  dsimp only [betaBranch]; rw [h]

/-- Nonnegativity of the backward height shift above `alignedTargetOrder (sigmaIdx i)`. -/
theorem tildeBeta_sigmaIdx_shift_nonneg (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {y : T'}
    (hy : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y) :
    0 ≤ T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T (alignedSourceOrder hε hInt i) := by
  linarith [T'.monotone_toFun hy, (abs_le.mp (abs_sigmaLeaf_sub_le_bottleneck hε hInt i)).1]

/-- Nonnegativity of the backward height shift above an unmatched leaf `k ∈ extraIdx`. -/
theorem tildeBeta_extraIdx_shift_nonneg (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) {y : T'}
    (hy : alignedTargetOrder hε hInt k ≤ y) :
    0 ≤ T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T (alignedSourceOrder hε hInt (wIdx hε hInt hk)) := by
  linarith [T'.monotone_toFun hy, toFun_sigmaIdx_wIdx_le hε hInt hk,
    (abs_le.mp (abs_sigmaLeaf_sub_le_bottleneck hε hInt (wIdx hε hInt hk))).1]

private lemma betaBranch_shift_nonneg (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k : Fin T'.leaves.card} {y : T'} (hy : alignedTargetOrder hε hInt k ≤ y) :
    0 ≤ T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
      T (alignedSourceOrder hε hInt (betaSourceIdx hε hInt k)) := by
  by_cases hk : k ∈ extraIdx hε hInt
  · rw [betaSourceIdx_of_mem_extraIdx hε hInt hk]
    exact tildeBeta_extraIdx_shift_nonneg hε hInt hk hy
  · obtain ⟨i, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hk
    rw [betaSourceIdx_sigmaIdx hε hInt i]; exact tildeBeta_sigmaIdx_shift_nonneg hε hInt hy

private lemma toFun_betaBranch_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k : Fin T'.leaves.card} {y : T'} (hy : alignedTargetOrder hε hInt k ≤ y) :
    T (betaBranch hε hInt k y) = T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  dsimp only [betaBranch, betaBranchAt]
  rw [T.toFun_iShift, max_eq_right (betaBranch_shift_nonneg hε hInt hy)]; ring

private lemma betaBranch_sigmaIdx_eq_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i j : Fin T.leaves.card} {y : T'}
    (hi : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y)
    (hj : alignedTargetOrder hε hInt (sigmaIdx hε hInt j) ≤ y) :
    betaBranch hε hInt (sigmaIdx hε hInt i) y = betaBranch hε hInt (sigmaIdx hε hInt j) y := by
  let ord := alignedSourceOrder hε hInt; let L := T.lca (ord i) (ord j)
  have hTL : T L ≤ T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
    linarith [T'.monotone_toFun (T'.lca_le hi hj),
      (abs_le.mp (abs_lca_sub_lca_sigmaIdx_le_bottleneck hε hInt i j)).2]
  have hbi : ord i ≤ betaBranch hε hInt (sigmaIdx hε hInt i) y := by
    simpa only [betaBranch, betaBranchAt, betaSourceIdx_sigmaIdx] using T.le_iShift _ _ _
  have hbj : ord j ≤ betaBranch hε hInt (sigmaIdx hε hInt j) y := by
    simpa only [betaBranch, betaBranchAt, betaSourceIdx_sigmaIdx] using T.le_iShift _ _ _
  have hLi : L ≤ betaBranch hε hInt (sigmaIdx hε hInt i) y :=
    le_of_le_of_toFun_le T (T.le_lca_left _ _) hbi
      ((toFun_betaBranch_of_le hε hInt hi).symm ▸ hTL)
  have hLj : L ≤ betaBranch hε hInt (sigmaIdx hε hInt j) y :=
    le_of_le_of_toFun_le T (T.le_lca_right _ _) hbj
      ((toFun_betaBranch_of_le hε hInt hj).symm ▸ hTL)
  exact eq_of_le_of_toFun_eq T hLi hLj
    ((toFun_betaBranch_of_le hε hInt hi).trans (toFun_betaBranch_of_le hε hInt hj).symm)

private lemma pPoint_le_of_sigmaIdx_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {q : Fin T'.leaves.card} (hq : q ∈ extraIdx hε hInt) {y : T'}
    (hi : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y)
    (hq_le : alignedTargetOrder hε hInt q ≤ y) : pPoint hε hInt hq ≤ y := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  by_contra hnot
  have hy_le_p : y ≤ pPoint hε hInt hq :=
    (T'.totalOrder_above (le_pPoint hε hInt hq) hq_le).resolve_left hnot
  have hq_lt_σi : q < sigmaIdx hε hInt i := by
    rcases lt_trichotomy (sigmaIdx hε hInt i) q with hlt | heq | hgt
    · exact False.elim (hnot (pPoint_le_of_le hε hInt hq hq_le hlt hi))
    · exact False.elim ((mem_extraIdx_iff hε hInt).mp hq i heq)
    · exact hgt
  have hTq_lt : T' (ord' q) < T' (ord' (sigmaIdx hε hInt i)) := by
    by_contra hge
    exact lt_asymm hq_lt_σi (sigmaIdx_lt_of_mem_extraIdx hε hInt hq (le_of_not_gt hge))
  have hi_dist : |T' (ord' (sigmaIdx hε hInt i)) - T (ord i)| ≤ ε := by
    rw [alignedTargetOrder_sigmaIdx]; exact abs_toFun_sigmaLeaf_sub_le hε hInt (ord.mem_leaves i)
  have hTβy : T (β y) ≤ T (ord i) + 4 * ε := by
    have hmap := hInt.map_toFun_bwd y
    linarith [hmap, T'.monotone_toFun hy_le_p, pPoint_sub_le_two_mul_bottleneck hε hInt hq,
      bottleneckRealDist_le_of_isInterleaving hInt, (abs_le.mp hi_dist).2, hTq_lt]
  have hi_βy : ord i ≤ β y :=
    (alignedTargetOrder_sigmaIdx hε hInt i ▸ le_beta_sigmaLeaf hε hInt (ord.mem_leaves i)).trans
      (hInt.monotone_bwd hi)
  obtain ⟨l, hl, hlβq⟩ := T.exists_leaf_le (β (ord' q))
  have hl_eq : ord i = l :=
    eq_of_leaves_le_of_toFun_le_add_four hε (ord.isLeaf i) (T.mem_leaves_iff.mp hl)
      hi_βy (hlβq.trans (hInt.monotone_bwd hq_le)) hTβy
  have hT_le : T' (ord' (sigmaIdx hε hInt i)) ≤ T' (ord' q) := by
    rw [alignedTargetOrder_sigmaIdx]
    have hle_i : ord.toFun i ≤ β (ord' q) := by rw [ord.toFun_eq_coe, hl_eq]; exact hlβq
    exact toFun_sigmaLeaf_le_of_le hε hInt (ord.mem_leaves i) hle_i
  exact not_lt_of_ge hT_le hTq_lt

private lemma betaBranch_sigmaIdx_extra_eq_of_le (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {i : Fin T.leaves.card} {q : Fin T'.leaves.card}
    (hq : q ∈ extraIdx hε hInt) {y : T'}
    (hi : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y)
    (hq_le : alignedTargetOrder hε hInt q ≤ y) :
    betaBranch hε hInt (sigmaIdx hε hInt i) y = betaBranch hε hInt q y := by
  have hw_le : alignedTargetOrder hε hInt (sigmaIdx hε hInt (wIdx hε hInt hq)) ≤ y :=
    (ord_sigmaIdx_wIdx_le_pPoint hε hInt hq).trans (pPoint_le_of_sigmaIdx_le hε hInt hq hi hq_le)
  have hsrc : betaSourceIdx hε hInt (sigmaIdx hε hInt (wIdx hε hInt hq)) =
      betaSourceIdx hε hInt q :=
    (betaSourceIdx_sigmaIdx hε hInt _).trans (betaSourceIdx_of_mem_extraIdx hε hInt hq).symm
  exact (betaBranch_sigmaIdx_eq_of_le hε hInt hi hw_le).trans
    (betaBranch_congr_sourceIdx hε hInt hsrc y)

private lemma betaBranch_extra_eq_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) (hq : q ∈ extraIdx hε hInt) {y : T'}
    (hk_le : alignedTargetOrder hε hInt k ≤ y) (hq_le : alignedTargetOrder hε hInt q ≤ y) :
    betaBranch hε hInt k y = betaBranch hε hInt q y := by
  let ord' := alignedTargetOrder hε hInt
  by_cases hex : ∃ i : Fin T.leaves.card, ord' (sigmaIdx hε hInt i) ≤ y
  · obtain ⟨i, hi⟩ := hex
    exact (betaBranch_sigmaIdx_extra_eq_of_le hε hInt hk hi hk_le).symm.trans
      (betaBranch_sigmaIdx_extra_eq_of_le hε hInt hq hi hq_le)
  · push Not at hex
    have hy_pk : y ≤ pPoint hε hInt hk :=
      (T'.totalOrder_above hk_le (le_pPoint hε hInt hk)).resolve_right fun hpk ↦
        hex (wIdx hε hInt hk) ((ord_sigmaIdx_wIdx_le_pPoint hε hInt hk).trans hpk)
    have hy_pq : y ≤ pPoint hε hInt hq :=
      (T'.totalOrder_above hq_le (le_pPoint hε hInt hq)).resolve_right fun hpq ↦
        hex (wIdx hε hInt hq) ((ord_sigmaIdx_wIdx_le_pPoint hε hInt hq).trans hpq)
    have hw_eq : wIdx hε hInt hk = wIdx hε hInt hq :=
      wIdx_eq_of_pPoint_eq hε hInt hk hq
        (pPoint_eq_of_le_of_le hε hInt hk hq (hq_le.trans hy_pk) (hk_le.trans hy_pq))
    refine betaBranch_congr_sourceIdx hε hInt ?_ y
    rw [betaSourceIdx_of_mem_extraIdx hε hInt hk, betaSourceIdx_of_mem_extraIdx hε hInt hq, hw_eq]

private lemma betaBranch_eq_of_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k q : Fin T'.leaves.card} {y : T'}
    (hk_le : alignedTargetOrder hε hInt k ≤ y) (hq_le : alignedTargetOrder hε hInt q ≤ y) :
    betaBranch hε hInt k y = betaBranch hε hInt q y := by
  by_cases hk : k ∈ extraIdx hε hInt
  · by_cases hq : q ∈ extraIdx hε hInt
    · exact betaBranch_extra_eq_of_le hε hInt hk hq hk_le hq_le
    · obtain ⟨j, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hq
      exact (betaBranch_sigmaIdx_extra_eq_of_le hε hInt hk hq_le hk_le).symm
  · obtain ⟨i, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hk
    by_cases hq : q ∈ extraIdx hε hInt
    · exact betaBranch_sigmaIdx_extra_eq_of_le hε hInt hq hk_le hq_le
    · obtain ⟨j, rfl⟩ := (not_mem_extraIdx_iff hε hInt).mp hq
      exact betaBranch_sigmaIdx_eq_of_le hε hInt hk_le hq_le

/-- Backward continuous map `β̃ : C(T', T)` of the optimal `δ`-interleaving associated to an
`ε`-interleaving `(α, β)` under `4 * ε` critical-value separation on `T`. -/
noncomputable def tildeBeta (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    C(T', T) where
  toFun y :=
    let hl' := T'.exists_leaf_le y
    betaBranch hε hInt ((alignedTargetOrder hε hInt).indexOf hl'.choose_spec.1) y
  continuous_toFun := by
    let ord' := alignedTargetOrder hε hInt
    refine continuous_of_closed_cover (fun k : Fin T'.leaves.card ↦ {y : T' | ord' k ≤ y})
      (betaBranch hε hInt) _ (fun k ↦ isClosed_Ici_mergeTree T' (ord' k))
      (fun y ↦ ?_) (continuous_betaBranch hε hInt) (fun k y hy ↦ ?_)
    · obtain ⟨l', hl', hl'y⟩ := T'.exists_leaf_le y
      refine ⟨ord'.indexOf hl', ?_⟩
      simpa only [Set.mem_ofPred_eq, ord'.apply_indexOf hl'] using hl'y
    · let hl' := T'.exists_leaf_le y
      have hq : ord' (ord'.indexOf hl'.choose_spec.1) ≤ y := by
        simpa only [ord'.apply_indexOf hl'.choose_spec.1] using hl'.choose_spec.2
      exact betaBranch_eq_of_le hε hInt hq hy

private lemma tildeBeta_eq_betaBranch_of_le (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {k : Fin T'.leaves.card} {y : T'}
    (hy : alignedTargetOrder hε hInt k ≤ y) :
    tildeBeta hε hInt y = betaBranch hε hInt k y := by
  let ord' := alignedTargetOrder hε hInt; let hl' := T'.exists_leaf_le y
  have hq : ord' (ord'.indexOf hl'.choose_spec.1) ≤ y := by
    simpa only [ord'.apply_indexOf hl'.choose_spec.1] using hl'.choose_spec.2
  exact betaBranch_eq_of_le hε hInt hq hy

/-- Explicit shift formula for `tildeBeta hε hInt y` above `alignedTargetOrder (sigmaIdx i)`. -/
theorem tildeBeta_apply_of_sigmaIdx_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {y : T'}
    (hy : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y) :
    tildeBeta hε hInt y =
      T.iShift (T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
          T (alignedSourceOrder hε hInt i))
        (tildeBeta_sigmaIdx_shift_nonneg hε hInt hy) (alignedSourceOrder hε hInt i) := by
  rw [tildeBeta_eq_betaBranch_of_le hε hInt hy]; dsimp only [betaBranch]
  rw [betaSourceIdx_sigmaIdx hε hInt i]
  exact iShift_max_zero_eq T (tildeBeta_sigmaIdx_shift_nonneg hε hInt hy) _

/-- Explicit shift formula for `tildeBeta hε hInt y` above an unmatched leaf `k ∈ extraIdx`. -/
theorem tildeBeta_apply_of_mem_extraIdx_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {k : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt) {y : T'}
    (hy : alignedTargetOrder hε hInt k ≤ y) :
    tildeBeta hε hInt y =
      T.iShift (T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode -
          T (alignedSourceOrder hε hInt (wIdx hε hInt hk)))
        (tildeBeta_extraIdx_shift_nonneg hε hInt hk hy)
        (alignedSourceOrder hε hInt (wIdx hε hInt hk)) := by
  rw [tildeBeta_eq_betaBranch_of_le hε hInt hy]; dsimp only [betaBranch]
  rw [betaSourceIdx_of_mem_extraIdx hε hInt hk]
  exact iShift_max_zero_eq T (tildeBeta_extraIdx_shift_nonneg hε hInt hk hy) _

/-- Ancestor bound `alignedSourceOrder i ≤ tildeBeta hε hInt y` when
`alignedTargetOrder (sigmaIdx i) ≤ y`. -/
theorem ord_le_tildeBeta_of_sigmaIdx_le (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β)
    {i : Fin T.leaves.card} {y : T'}
    (hy : alignedTargetOrder hε hInt (sigmaIdx hε hInt i) ≤ y) :
    alignedSourceOrder hε hInt i ≤ tildeBeta hε hInt y := by
  rw [tildeBeta_apply_of_sigmaIdx_le hε hInt hy]; exact T.le_iShift _ _ _

/-- If `k ∈ extraIdx` and `alignedTargetOrder k ≤ y`, then
`alignedSourceOrder (wIdx hk) ≤ tildeBeta hε hInt y`. -/
theorem ord_wIdx_le_tildeBeta_of_mem_extraIdx_le (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) {k : Fin T'.leaves.card} (hk : k ∈ extraIdx hε hInt)
    {y : T'} (hy : alignedTargetOrder hε hInt k ≤ y) :
    alignedSourceOrder hε hInt (wIdx hε hInt hk) ≤ tildeBeta hε hInt y := by
  rw [tildeBeta_apply_of_mem_extraIdx_le hε hInt hk hy]; exact T.le_iShift _ _ _

/-- Height-shift identity `T (tildeBeta hε hInt y) = T' y + δ` for every `y : T'`. -/
@[simp, grind =] theorem toFun_tildeBeta (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) (y : T') :
    T (tildeBeta hε hInt y) = T' y + bottleneckRealDist T.elderBarcode T'.elderBarcode := by
  let ord' := alignedTargetOrder hε hInt
  obtain ⟨l', hl', hl'y⟩ := T'.exists_leaf_le y
  have hy : ord' (ord'.indexOf hl') ≤ y := by simpa only [ord'.apply_indexOf hl'] using hl'y
  rw [tildeBeta_eq_betaBranch_of_le hε hInt hy, toFun_betaBranch_of_le hε hInt hy]

end TildeBeta

/-! ### 4. Optimal `δ`-Interleaving and Local Equality on `MT` -/

section LocalEquality

variable {V V' : Type*} [Fintype V] [Fintype V']
  {T : MergeTree V} {T' : MergeTree V'} {ε : ℝ} {α : C(T, T')} {β : C(T', T)}

/-- Under `4 * ε` critical-value separation on `T` and an `ε`-interleaving `(α, β)` to `T'`, the
pair `(tildeAlpha hε hInt, tildeBeta hε hInt)` forms an interleaving at the Elder Rule bottleneck
distance `δ = bottleneckRealDist T.elderBarcode T'.elderBarcode`. -/
theorem isInterleaving_tildeAlpha_tildeBeta (hε : IsCritSep T ε)
    (hInt : T.IsInterleaving T' ε α β) :
    T.IsInterleaving T' (bottleneckRealDist T.elderBarcode T'.elderBarcode)
      (tildeAlpha hε hInt) (tildeBeta hε hInt) := by
  let ord := alignedSourceOrder hε hInt; let ord' := alignedTargetOrder hε hInt
  let δ := bottleneckRealDist T.elderBarcode T'.elderBarcode
  have hδ0 : 0 ≤ δ := bottleneckRealDist_nonneg T.elderBarcode T'.elderBarcode
  have h2δ : 0 ≤ 2 * δ := mul_nonneg zero_le_two hδ0
  refine T.isInterleaving_iff.mpr ⟨hδ0, toFun_tildeAlpha hε hInt, toFun_tildeBeta hε hInt,
    fun x ↦ ⟨h2δ, ?_⟩, fun y ↦ ⟨h2δ, ?_⟩⟩
  · obtain ⟨l, hl, hlx⟩ := T.exists_leaf_le x
    have hx : ord (ord.indexOf hl) ≤ x := by simpa only [ord.apply_indexOf hl] using hlx
    refine eq_of_le_of_toFun_eq T
      (ord_le_tildeBeta_of_sigmaIdx_le hε hInt (ord_sigmaIdx_le_tildeAlpha hε hInt hx))
      (hx.trans (T.le_iShift (2 * δ) h2δ x)) ?_
    rw [toFun_tildeBeta, toFun_tildeAlpha, T.toFun_iShift]; ring
  · obtain ⟨l', hl', hl'y⟩ := T'.exists_leaf_le y
    let k := ord'.indexOf hl'
    have hy : ord' k ≤ y := by simpa only [k, ord'.apply_indexOf hl'] using hl'y
    by_cases hk : k ∈ extraIdx hε hInt
    · have hp_le_shift : pPoint hε hInt hk ≤ T'.iShift (2 * δ) h2δ y := by
        refine le_of_le_of_toFun_le T' (le_pPoint hε hInt hk)
          (hy.trans (T'.le_iShift (2 * δ) h2δ y)) ?_
        rw [T'.toFun_iShift]
        linarith [pPoint_sub_le_two_mul_bottleneck hε hInt hk, T'.monotone_toFun hy]
      refine eq_of_le_of_toFun_eq T'
        (ord_sigmaIdx_le_tildeAlpha hε hInt
          (ord_wIdx_le_tildeBeta_of_mem_extraIdx_le hε hInt hk hy))
        ((ord_sigmaIdx_wIdx_le_pPoint hε hInt hk).trans hp_le_shift) ?_
      rw [toFun_tildeAlpha, toFun_tildeBeta, T'.toFun_iShift]; ring
    · obtain ⟨i, hi⟩ := (not_mem_extraIdx_iff hε hInt).mp hk
      have hyi : ord' (sigmaIdx hε hInt i) ≤ y := hi.symm ▸ hy
      refine eq_of_le_of_toFun_eq T'
        (ord_sigmaIdx_le_tildeAlpha hε hInt (ord_le_tildeBeta_of_sigmaIdx_le hε hInt hyi))
        (hyi.trans (T'.le_iShift (2 * δ) h2δ y)) ?_
      rw [toFun_tildeAlpha, toFun_tildeBeta, T'.toFun_iShift]; ring

/-- Ancestor monotonicity of `tildeAlpha hε hInt`. -/
theorem monotone_tildeAlpha (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    Monotone (tildeAlpha hε hInt) :=
  (isInterleaving_tildeAlpha_tildeBeta hε hInt).monotone_fwd

/-- Ancestor monotonicity of `tildeBeta hε hInt`. -/
theorem monotone_tildeBeta (hε : IsCritSep T ε) (hInt : T.IsInterleaving T' ε α β) :
    Monotone (tildeBeta hε hInt) :=
  (isInterleaving_tildeAlpha_tildeBeta hε hInt).monotone_bwd

/-- Whenever `IsCritSep T ε` holds and `T.interleavingDist T' ≤ ε`, the Elder Rule bottleneck
distance between `T` and `T'` equals their interleaving distance. -/
theorem bottleneck_eq_interleaving_of_isCritSep (hε : IsCritSep T ε)
    (hle : T.interleavingDist T' ≤ ε) :
    bottleneckRealDist T.elderBarcode T'.elderBarcode = T.interleavingDist T' := by
  obtain ⟨α, β, hInt⟩ := T.exists_isInterleaving_of_le hle
  exact le_antisymm (T.bottleneckRealDist_le_interleavingDist T')
    (T.interleavingDist_le (isInterleaving_tildeAlpha_tildeBeta hε hInt))

/-- For any merge tree `T'` within `critSepRadius T` of `T` in interleaving distance, the Elder
Rule bottleneck distance equals the interleaving distance. -/
theorem bottleneck_eq_interleaving_of_lt_critSepRadius (T : MergeTree V) (T' : MergeTree V')
    (hlt : T.interleavingDist T' < critSepRadius T) :
    bottleneckRealDist T.elderBarcode T'.elderBarcode = T.interleavingDist T' :=
  bottleneck_eq_interleaving_of_isCritSep (isCritSep_critSepRadius T) hlt.le

private lemma exists_rep_MT (x : MT) : ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = x := by
  rcases Quotient.exists_rep x with ⟨⟨k, T⟩, h⟩
  refine ⟨k, T, ?_⟩; rw [MergeTree.toMT_def]
  have heq : Quotient.mk mtSetoid ⟨Fintype.card (Fin k), T.reindex (Fintype.equivFin (Fin k))⟩ =
      Quotient.mk mtSetoid ⟨k, T⟩ :=
    Quotient.sound ⟨(MergeTree.isoReindex (Fintype.equivFin (Fin k)) T).symm⟩
  exact heq.trans h

/-- Around every merge tree isomorphism class `x : MT`, there is an open interleaving-metric ball
`Metric.ball x ε` (`ε > 0`) on which the bottleneck pseudometric to `x` equals the interleaving
distance to `x`. -/
theorem exists_ball_bottleneck_eq_interleaving (x : MT) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, MT.bottleneckPseudoMetric.dist x y = Dist.dist x y := by
  obtain ⟨_, T, rfl⟩ := exists_rep_MT x
  refine ⟨critSepRadius T, (isCritSep_critSepRadius T).pos, fun y hy ↦ ?_⟩
  obtain ⟨_, T', rfl⟩ := exists_rep_MT y
  rw [Metric.mem_ball, dist_comm, toMT_dist_eq] at hy
  rw [MT.bottleneckPseudoMetric_dist, toMT_elderBarcode, toMT_elderBarcode, toMT_dist_eq]
  exact bottleneck_eq_interleaving_of_lt_critSepRadius T T' hy

/-- Local equality of the Elder Rule bottleneck pseudometric and the interleaving metric on `MT`:
every `x : MT` admits a neighborhood `W ∈ 𝓝 x` such that `d_B(x, y) = d_I(x, y)` for all `y ∈ W`.
-/
theorem thm_localeq (x : MT) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, MT.bottleneckPseudoMetric.dist x y = Dist.dist x y := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_bottleneck_eq_interleaving x
  exact ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, hball⟩

end LocalEquality

end Papers.arxiv_2509_02755
