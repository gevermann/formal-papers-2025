module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2510_17255.FinnedCatSpace

/-!
# Finned Cat Counterexample to One-Sided Property `(P)`

Constructs the lifted homeomorphism `Papers.arxiv_2510_17255.finnedCatHomeomorph` and continuous
observable `Papers.arxiv_2510_17255.finnedCatObservable` on
`Papers.arxiv_2510_17255.FinnedCatSpace`, proving that forward Property `(P)` alone does not
force expansive observables to be locally constant on $X \setminus \Omega(f)$ or imply backward
Property `(P)`.

## Main declarations (`namespace Papers.arxiv_2510_17255`)

- `finnedCatHomeomorph`, `fst_finnedCatHomeomorph_apply`, `fst_finnedCatHomeomorph_symm_apply`,
  `hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph`: lifted cat map homeomorphism on
  `FinnedCatSpace` satisfying forward Property `(P)`.
- `finnedCatObservable`, `finnedCatObservable_def`, `finnedCatObservable_apply`,
  `finnedCatObservable_mem_expansiveObservables`, `finInterior_subset_compl_nonwanderingSet`,
  `not_isLocallyConstantOnSubspace_compl_nonwanderingSet_finnedCatObservable`,
  `not_hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph_symm`,
  `exists_counterexample_oneSided_shrinkingDisjointConnectedIterates`: expansive observable
  non-constant on $X \setminus \Omega(f)$ and counterexample to one-sided `\label{ulrich}`.

## Source correspondence

Corresponds to `arXiv:2510.17255v1`, Section 2 (`\label{ulrich}`, lines 672–694).
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics Filter Function Metric Set
open scoped Topology Papers.arxiv_2510_17255

/-! ### 1. Lifted self-homeomorphism and forward Property `(P)` -/

section FinnedCatHomeomorph

private noncomputable abbrev catAuto : EuclideanTorus 2 ≃ₜ EuclideanTorus 2 :=
  toralAuto abs_det_catMap

private noncomputable def finnedCatStepRaw (dir : ℤ) (p : FinnedCatSpace) :
    EuclideanTorus 2 × ℝ := by
  classical
  let S : Set ℤ := if 0 ≤ dir then {k : ℤ | k < 0} else {k : ℤ | 0 < k}
  exact ((catAuto ^ dir) p.1.1, if p.1 ∈ finnedSubfamily S then 2 * p.1.2 else (1 / 2) * p.1.2)

private lemma finnedCatStepRaw_eq_finParam {dir : ℤ} (hdir : dir = 1 ∨ dir = -1) {k : ℤ}
    {q : unitInterval × unitInterval} {p : FinnedCatSpace} (hp_pos : 0 < p.1.2)
    (hp_eq : p.1 = finParam k q) :
    finnedCatStepRaw dir p = finParam (k + dir) q := by
  classical
  have hfst : (catAuto ^ dir) p.1.1 = (finParam (k + dir) q).1 := by
    rw [finParam_def]
    have hp1 : p.1.1 = catArc k q.1.1 := by
      simpa only [finParam_def] using congrArg Prod.fst hp_eq
    rcases hdir with rfl | rfl
    · simpa only [zpow_one] using (congrArg catAuto hp1).trans (toralAuto_catMap_catArc k q.1.1)
    · rw [zpow_neg_one, ← sub_eq_add_neg]
      exact (congrArg catAuto.symm hp1).trans (catAuto_symm_catArc k q.1.1)
  have hsnd : p.1.2 = (2 : ℝ) ^ (-|k|) * q.2.1 * min (q.1.1 : ℝ) (1 - q.1.1) := by
    simpa only [finParam_def] using congrArg Prod.snd hp_eq
  refine Prod.ext hfst ?_
  let S : Set ℤ := if 0 ≤ dir then {j : ℤ | j < 0} else {j : ℤ | 0 < j}
  have hnot_of_notMem : k ∉ S → p.1 ∉ finnedSubfamily S := fun hkS ↦ by
    rw [finnedSubfamily_def]
    rintro (⟨_, h0⟩ | hU)
    · rw [Set.mem_singleton_iff] at h0; linarith
    · obtain ⟨j, hjS, hj_mem⟩ := Set.mem_iUnion₂.mp hU
      have hkj : k ≠ j := fun h ↦ by subst h; exact hkS hjS
      have hpk : p ∈ finInterior k := mem_finInterior_iff.mpr
        ⟨mem_finSet_iff.mpr ⟨q.1.1, q.1.2, q.2.1, q.2.2, by simpa only [finParam_def] using hp_eq⟩,
          hp_pos⟩
      exact Set.disjoint_left.mp (disjoint_finInterior hkj) hpk (mem_finInterior_iff.mpr ⟨hj_mem,
        hp_pos⟩)
  by_cases hkS : k ∈ S
  · have hmem : p.1 ∈ finnedSubfamily S := by
      rw [finnedSubfamily_def]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkS, mem_finSet_iff.mpr
        ⟨q.1.1, q.1.2, q.2.1, q.2.2, by simpa only [finParam_def] using hp_eq⟩⟩)
    have habs : -|k + dir| = -|k| + 1 := by
      rcases hdir with rfl | rfl
      · have hk_lt : k < 0 := by simpa [S] using hkS
        rw [abs_of_nonpos (by omega), abs_of_neg hk_lt]; omega
      · have hk_gt : 0 < k := by simpa [S] using hkS
        rw [abs_of_nonneg (by omega), abs_of_pos hk_gt]; omega
    simp only [finnedCatStepRaw, S, finParam_def, hmem, ↓reduceIte, hsnd, habs,
      zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  · have hnot := hnot_of_notMem hkS
    have habs : -|k + dir| = -|k| - 1 := by
      rcases hdir with rfl | rfl
      · have hk_nn : 0 ≤ k := not_lt.mp (by simpa [S] using hkS)
        rw [abs_of_nonneg (by omega), abs_of_nonneg hk_nn]; omega
      · have hk_np : k ≤ 0 := not_lt.mp (by simpa [S] using hkS)
        rw [abs_of_neg (by omega), abs_of_nonpos hk_np]; omega
    simp only [finnedCatStepRaw, S, finParam_def, hnot, ↓reduceIte, hsnd, habs,
      zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring

private lemma finParam_snd_pos_of_pos {k : ℤ} (m : ℤ) {q : unitInterval × unitInterval}
    (h : 0 < (finParam k q).2) : 0 < (finParam m q).2 := by
  simp only [finParam_def] at h ⊢; rw [mul_assoc] at h ⊢
  exact mul_pos (zpow_pos (by norm_num) (-|m|))
    (pos_of_mul_pos_right h (zpow_pos (by norm_num) (-|k|)).le)

private lemma finnedCatStepRaw_mem {dir : ℤ} (hdir : dir = 1 ∨ dir = -1) (p : FinnedCatSpace) :
    finnedCatStepRaw dir p ∈ finnedCatSet := by
  classical
  rcases eq_or_lt_of_le (snd_nonneg_of_mem_finnedCatSet p.2) with hp0 | hp_pos
  · exact mem_finnedCatSet_iff.mpr (Or.inl (by simp [finnedCatStepRaw, ← hp0]))
  · obtain ⟨k, hk⟩ := exists_mem_finInterior_of_pos hp_pos
    obtain ⟨hmem_k, _⟩ := mem_finInterior_iff.mp hk
    obtain ⟨s, hs, t, ht, hp_eq⟩ := mem_finSet_iff.mp hmem_k
    let q : unitInterval × unitInterval := (⟨s, hs⟩, ⟨t, ht⟩)
    have hp_param : p.1 = finParam k q := by simpa only [finParam_def] using hp_eq
    exact mem_finnedCatSet_iff.mpr (Or.inr ⟨k + dir, range_finParam_eq_finSet (k + dir) ▸
      ⟨q, (finnedCatStepRaw_eq_finParam hdir (k := k) (q := q) hp_pos hp_param).symm⟩⟩)

private lemma continuous_finnedCatStepRaw (dir : ℤ) : Continuous (finnedCatStepRaw dir) := by
  classical
  refine Continuous.prodMk ((catAuto ^ dir).continuous.comp
    (continuous_fst.comp continuous_subtype_val)) ?_
  let S : Set ℤ := if 0 ≤ dir then {k : ℤ | k < 0} else {k : ℤ | 0 < k}
  let K₁ : Set FinnedCatSpace := Subtype.val ⁻¹' finnedSubfamily S
  let K₂ : Set FinnedCatSpace := Subtype.val ⁻¹' finnedSubfamily Sᶜ
  have hcover : K₁ ∪ K₂ = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    simp only [K₁, K₂, Set.mem_union, Set.mem_preimage, finnedSubfamily_def, Set.mem_union,
      Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_iUnion, exists_prop]
    rcases mem_finnedCatSet_iff.mp p.2 with h0 | ⟨k, hk⟩
    · exact Or.inl (Or.inl h0)
    · exact if hkS : k ∈ S then Or.inl (Or.inr ⟨k, hkS, hk⟩) else Or.inr (Or.inr ⟨k, hkS, hk⟩)
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    ((isClosed_finnedSubfamily S).preimage continuous_subtype_val)
    ((isClosed_finnedSubfamily Sᶜ).preimage continuous_subtype_val)
  · have hc : Continuous (fun p : FinnedCatSpace ↦ 2 * p.1.2) :=
      continuous_const.mul (continuous_snd.comp continuous_subtype_val)
    exact hc.continuousOn.congr fun p hp ↦ by simp only [K₁, Set.mem_preimage] at hp; simp [S, hp]
  · have hc : Continuous (fun p : FinnedCatSpace ↦ (1 / 2 : ℝ) * p.1.2) :=
      continuous_const.mul (continuous_snd.comp continuous_subtype_val)
    refine hc.continuousOn.congr fun p hp ↦ ?_
    by_cases hp1 : p.1 ∈ finnedSubfamily S
    · have hp0 : p.1.2 = 0 := by
        by_contra hne0
        have hpos : 0 < p.1.2 := lt_of_le_of_ne (snd_nonneg_of_mem_finnedCatSet p.2) (Ne.symm hne0)
        have hp1' := hp1
        have hp2' : p.1 ∈ finnedSubfamily Sᶜ := hp
        rw [finnedSubfamily_def] at hp1' hp2'
        rcases hp1' with ⟨_, h0⟩ | hU₁
        · exact hne0 h0
        · rcases hp2' with ⟨_, h0⟩ | hU₂
          · exact hne0 h0
          · obtain ⟨k₁, hk₁S, hk₁⟩ := Set.mem_iUnion₂.mp hU₁
            obtain ⟨k₂, hk₂Sc, hk₂⟩ := Set.mem_iUnion₂.mp hU₂
            have hne_k : k₁ ≠ k₂ := fun hkk ↦ by subst hkk; exact hk₂Sc hk₁S
            exact Set.disjoint_left.mp (disjoint_finInterior hne_k)
              (mem_finInterior_iff.mpr ⟨hk₁, hpos⟩) (mem_finInterior_iff.mpr ⟨hk₂, hpos⟩)
      simp [S, hp1, hp0]
    · simp [S, hp1]

private lemma finnedCatStepRaw_comp_neg {dir : ℤ} (hdir : dir = 1 ∨ dir = -1)
    (p : FinnedCatSpace) :
    finnedCatStepRaw (-dir) ⟨finnedCatStepRaw dir p, finnedCatStepRaw_mem hdir p⟩ = p.1 := by
  classical
  rcases eq_or_lt_of_le (snd_nonneg_of_mem_finnedCatSet p.2) with hp0 | hp_pos
  · refine Prod.ext ?_ (by simp [finnedCatStepRaw, ← hp0])
    change (catAuto ^ (-dir)) ((catAuto ^ dir) p.1.1) = p.1.1
    rw [← homeomorph_zpow_add_apply, neg_add_cancel, zpow_zero, Homeomorph.one_apply]
  · obtain ⟨k, hk⟩ := exists_mem_finInterior_of_pos hp_pos
    obtain ⟨hmem_k, _⟩ := mem_finInterior_iff.mp hk
    obtain ⟨s, hs, t, ht, hp_eq⟩ := mem_finSet_iff.mp hmem_k
    let q : unitInterval × unitInterval := (⟨s, hs⟩, ⟨t, ht⟩)
    have hp_param : p.1 = finParam k q := by simpa only [finParam_def] using hp_eq
    have hsnd : p.1.2 = (finParam k q).2 := congrArg Prod.snd hp_param
    have hstep := finnedCatStepRaw_eq_finParam hdir (k := k) (q := q) hp_pos hp_param
    have hpos' : 0 < (finnedCatStepRaw dir p).2 :=
      (congrArg Prod.snd hstep).symm ▸ finParam_snd_pos_of_pos (k := k) (k + dir) (hsnd ▸ hp_pos)
    have hndir : -dir = 1 ∨ -dir = -1 := by rcases hdir with rfl | rfl <;> simp
    have hback := finnedCatStepRaw_eq_finParam hndir (k := k + dir) (q := q)
      (p := ⟨finnedCatStepRaw dir p, finnedCatStepRaw_mem hdir p⟩) hpos' hstep
    rw [add_neg_cancel_right] at hback
    exact hback.trans hp_param.symm

/-- The self-homeomorphism of `Papers.arxiv_2510_17255.FinnedCatSpace` lifting Arnold's cat map
on $\mathbb{T}^2$ and shifting `Papers.arxiv_2510_17255.finInterior k` onto
`Papers.arxiv_2510_17255.finInterior (k + 1)`. -/
noncomputable def finnedCatHomeomorph : FinnedCatSpace ≃ₜ FinnedCatSpace where
  toFun p := ⟨finnedCatStepRaw 1 p, finnedCatStepRaw_mem (Or.inl rfl) p⟩
  invFun p := ⟨finnedCatStepRaw (-1) p, finnedCatStepRaw_mem (Or.inr rfl) p⟩
  left_inv p := Subtype.ext (finnedCatStepRaw_comp_neg (Or.inl rfl) p)
  right_inv p := Subtype.ext (by
    simpa only [neg_neg] using finnedCatStepRaw_comp_neg (dir := -1) (Or.inr rfl) p)
  continuous_toFun := Continuous.subtype_mk (continuous_finnedCatStepRaw 1) _
  continuous_invFun := Continuous.subtype_mk (continuous_finnedCatStepRaw (-1)) _

/-- First-coordinate projection of `Papers.arxiv_2510_17255.finnedCatHomeomorph` intertwines
with Arnold's cat map `toralAuto abs_det_catMap`. -/
@[simp, grind =]
theorem fst_finnedCatHomeomorph_apply (p : FinnedCatSpace) :
    (finnedCatHomeomorph p).1.1 = toralAuto abs_det_catMap p.1.1 := by
  rw [finnedCatHomeomorph]; change (catAuto ^ (1 : ℤ)) p.1.1 = _; simp

/-- First-coordinate projection of `Papers.arxiv_2510_17255.finnedCatHomeomorph.symm`
intertwines with `(toralAuto abs_det_catMap).symm`. -/
@[simp, grind =]
theorem fst_finnedCatHomeomorph_symm_apply (p : FinnedCatSpace) :
    (finnedCatHomeomorph.symm p).1.1 = (toralAuto abs_det_catMap).symm p.1.1 := by
  rw [finnedCatHomeomorph]; change (catAuto ^ (-1 : ℤ)) p.1.1 = _; rfl

private lemma finnedCatHomeomorph_baseTorusInclusion (z : EuclideanTorus 2) :
    finnedCatHomeomorph (baseTorusInclusion z) = baseTorusInclusion (catAuto z) := by
  classical
  apply Subtype.ext
  rw [finnedCatHomeomorph]
  exact Prod.ext (by rw [baseTorusInclusion_def,
    baseTorusInclusion_def]; change (catAuto ^ (1 : ℤ)) z = catAuto z; simp)
    (by simp [finnedCatStepRaw, baseTorusInclusion_def])

private lemma finnedCatHomeomorph_mem_finInterior {k : ℤ} {p : FinnedCatSpace}
    (hp : p ∈ finInterior k) : finnedCatHomeomorph p ∈ finInterior (k + 1) := by
  rw [finnedCatHomeomorph]
  obtain ⟨hmem, hp_pos⟩ := mem_finInterior_iff.mp hp
  obtain ⟨s, hs, t, ht, hp_eq⟩ := mem_finSet_iff.mp hmem
  let q : unitInterval × unitInterval := (⟨s, hs⟩, ⟨t, ht⟩)
  have hp_param : p.1 = finParam k q := by simpa only [finParam_def] using hp_eq
  have hsnd : p.1.2 = (finParam k q).2 := congrArg Prod.snd hp_param
  have hfwd := finnedCatStepRaw_eq_finParam (Or.inl rfl) (k := k) (q := q) hp_pos hp_param
  refine mem_finInterior_iff.mpr ⟨mem_finSet_iff.mpr ⟨s, hs, t, ht, ?_⟩, ?_⟩
  · change finnedCatStepRaw 1 p = _; simpa only [finParam_def] using hfwd
  · change 0 < (finnedCatStepRaw 1 p).2
    exact (congrArg Prod.snd hfwd).symm ▸ finParam_snd_pos_of_pos (k := k) (k + 1) (hsnd ▸ hp_pos)

private lemma iterate_finnedCatHomeomorph_mem_finInterior (n : ℕ) {k : ℤ} {p : FinnedCatSpace}
    (hp : p ∈ finInterior k) :
    (⇑finnedCatHomeomorph)^[n] p ∈ finInterior (k + (n : ℤ)) := by
  induction n generalizing k p with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    exact ih (finnedCatHomeomorph_mem_finInterior hp)

private lemma diam_finSet_le (m : ℤ) :
    Metric.diam (finSet m) ≤
      (1 / 40) * ‖catStableVec‖ * catLam ^ m + (2 : ℝ) ^ (-|m|) := by
  have hpos_lam : 0 < catLam ^ m := zpow_pos catLam_bounds.1 m
  have hpos_two : (0 : ℝ) < (2 : ℝ) ^ (-|m|) := zpow_pos (by norm_num) (-|m|)
  have hnn_fst : 0 ≤ (1 / 40) * ‖catStableVec‖ * catLam ^ m := by positivity
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun p₁ hp₁ p₂ hp₂ ↦ ?_
  obtain ⟨s₁, hs₁, t₁, ht₁, rfl⟩ := mem_finSet_iff.mp hp₁
  obtain ⟨s₂, hs₂, t₂, ht₂, rfl⟩ := mem_finSet_iff.mp hp₂
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · have hdist_fst : dist (catArc m s₁) (catArc m s₂) ≤
        (1 / 40) * ‖catStableVec‖ * catLam ^ m := by
      rw [catArc_eq_catLam, catArc_eq_catLam, catStableRay_def, catStableRay_def,
        dist_eq_norm, ← map_sub, euclideanTorusMk_apply]
      refine QuotientAddGroup.norm_mk_le_norm.trans ?_
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hfac_pos : 0 < (1 / 40 : ℝ) * catLam ^ m := by positivity
      have hdiff : |(1 + s₁) * (1 / 40) * catLam ^ m - (1 + s₂) * (1 / 40) * catLam ^ m| ≤
          (1 / 40) * catLam ^ m := by
        rw [show (1 + s₁) * (1 / 40) * catLam ^ m - (1 + s₂) * (1 / 40) * catLam ^ m =
          (s₁ - s₂) * ((1 / 40) * catLam ^ m) by ring, abs_mul, abs_of_pos hfac_pos]
        have habs_s : |s₁ - s₂| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hs₁.2, hs₂.1],
          by linarith [hs₂.2, hs₁.1]⟩
        nlinarith
      calc |(1 + s₁) * (1 / 40) * catLam ^ m - (1 + s₂) * (1 / 40) * catLam ^ m| * ‖catStableVec‖
          ≤ ((1 / 40) * catLam ^ m) * ‖catStableVec‖ :=
            mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
        _ = (1 / 40) * ‖catStableVec‖ * catLam ^ m := by ring
    linarith
  · have hw₁ := snd_mem_Icc_of_mem_finSet (k := m) (mem_finSet_iff.mpr ⟨s₁, hs₁, t₁, ht₁, rfl⟩)
    have hw₂ := snd_mem_Icc_of_mem_finSet (k := m) (mem_finSet_iff.mpr ⟨s₂, hs₂, t₂, ht₂, rfl⟩)
    rw [Real.dist_eq]
    have habs : |(2 : ℝ) ^ (-|m|) * t₁ * min s₁ (1 - s₁) -
        (2 : ℝ) ^ (-|m|) * t₂ * min s₂ (1 - s₂)| ≤ (2 : ℝ) ^ (-|m|) :=
      abs_sub_le_iff.mpr ⟨by linarith [hw₁.2, hw₂.1], by linarith [hw₂.2, hw₁.1]⟩
    linarith

/-- Forward Property `(P)` (`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`)
holds for `Papers.arxiv_2510_17255.finnedCatHomeomorph`. -/
theorem hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph :
    HasShrinkingDisjointConnectedIterates finnedCatHomeomorph := by
  rw [hasShrinkingDisjointConnectedIterates_iff]
  intro O hO_open hO_conn hdisj
  have hno_per : ∀ p ∈ O, p ∉ Function.periodicPts ⇑finnedCatHomeomorph := by
    rintro p hpO ⟨m, hm, hper⟩
    have hne : (⟨m, hm⟩ : {k : ℕ // 0 < k}) ≠ ⟨m * 2, by omega⟩ := by
      simp only [ne_eq, Subtype.mk.injEq]; omega
    exact Set.disjoint_left.mp (hdisj hne) ⟨p, hpO, hper.eq⟩ ⟨p, hpO, (hper.mul_const 2).eq⟩
  have hpos_O : ∀ p ∈ O, 0 < p.1.2 := fun p hpO ↦ by
    rcases eq_or_lt_of_le (snd_nonneg_of_mem_finnedCatSet p.2) with hp0 | hp_pos
    · exfalso
      have hmem_pre : p.1.1 ∈ baseTorusInclusion ⁻¹' O := by
        simpa only [Set.mem_preimage, show baseTorusInclusion p.1.1 = p from
          Subtype.ext (by rw [baseTorusInclusion_def]; exact Prod.ext rfl hp0)] using hpO
      obtain ⟨z, hzO, m, hm, hzm⟩ := (dense_periodicPts_toralAuto
        abs_det_catMap).inter_open_nonempty _ (hO_open.preimage continuous_baseTorusInclusion)
        ⟨p.1.1, hmem_pre⟩
      exact hno_per (baseTorusInclusion z) hzO
        ⟨m, hm, hzm.map fun u ↦ (finnedCatHomeomorph_baseTorusInclusion u).symm⟩
    · exact hp_pos
  obtain ⟨p₀, hp₀O⟩ := hO_conn.nonempty
  obtain ⟨k₀, hp₀_k₀⟩ := exists_mem_finInterior_of_pos (hpos_O p₀ hp₀O)
  let V : Set FinnedCatSpace := ⋃ k ∈ ({k₀}ᶜ : Set ℤ), finInterior k
  have hO_cover : O ⊆ finInterior k₀ ∪ V := fun q hq ↦ by
    obtain ⟨k, hqk⟩ := exists_mem_finInterior_of_pos (hpos_O q hq)
    exact if hkk : k = k₀ then Or.inl (hkk ▸ hqk) else Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkk, hqk⟩)
  have hO_sub : O ⊆ finInterior k₀ :=
    hO_conn.isPreconnected.subset_left_of_subset_union (isOpen_finInterior k₀)
      (isOpen_biUnion fun k _ ↦ isOpen_finInterior k)
      (Set.disjoint_iUnion₂_right.mpr fun _ hk ↦ disjoint_finInterior (Ne.symm hk))
      hO_cover ⟨p₀, hp₀O, hp₀_k₀⟩
  have htend_bound : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 40) * ‖catStableVec‖ * (catLam ^ k₀ * catLam ^ n) +
        (2 : ℝ) ^ (-k₀) * ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ ↦ (1 / 40) * ‖catStableVec‖ * (catLam ^ k₀ * catLam ^ n))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one catLam_bounds.1.le catLam_bounds.2.2
          ).const_mul (catLam ^ k₀)).const_mul ((1 / 40) * ‖catStableVec‖)
    have h2 : Filter.Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ (-k₀) * ((2 : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)
          ).const_mul ((2 : ℝ) ^ (-k₀))
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ Metric.diam_nonneg) ?_ htend_bound
  refine Filter.eventually_atTop.mpr ⟨(-k₀).toNat, fun n hn ↦ ?_⟩
  have hkn_nn : 0 ≤ k₀ + (n : ℤ) := by omega
  have hsub_fin : Subtype.val '' ((⇑finnedCatHomeomorph)^[n] '' O) ⊆ finSet (k₀ + (n : ℤ)) := by
    rintro _ ⟨_, ⟨q, hqO, rfl⟩, rfl⟩
    exact (mem_finInterior_iff.mp (iterate_finnedCatHomeomorph_mem_finInterior n (hO_sub hqO))).1
  have hiso : Isometry (Subtype.val : FinnedCatSpace → EuclideanTorus 2 × ℝ) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  rw [← hiso.diam_image]
  refine (Metric.diam_mono hsub_fin (isCompact_finSet _).isBounded).trans
    ((diam_finSet_le (k₀ + (n : ℤ))).trans_eq ?_)
  rw [zpow_add₀ catLam_bounds.1.ne', zpow_natCast, abs_of_nonneg hkn_nn, neg_add,
    zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ)⁻¹) ^ n by
      rw [zpow_neg, zpow_natCast, inv_pow]]

end FinnedCatHomeomorph

/-! ### 2. Expansive observable and failure of wandering-locus local constancy -/

section FinnedCatCounterexample

/-- The continuous complex-valued observable $\varphi(z, w) = \mathrm{dist}(z, 0)$ on
`Papers.arxiv_2510_17255.FinnedCatSpace`. -/
noncomputable def finnedCatObservable : C(FinnedCatSpace, ℂ) :=
  ⟨fun p ↦ (dist p.1.1 0 : ℂ),
    Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_subtype_val).dist
      continuous_const)⟩

lemma finnedCatObservable_def :
    finnedCatObservable =
      ⟨fun p ↦ (dist p.1.1 0 : ℂ),
        Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_subtype_val).dist
          continuous_const)⟩ := by rfl

@[simp, grind =]
lemma finnedCatObservable_apply (p : FinnedCatSpace) :
    finnedCatObservable p = (dist p.1.1 0 : ℂ) := by rfl

private lemma fst_finnedCatHomeomorph_zpow (i : ℤ) (p : FinnedCatSpace) :
    ((finnedCatHomeomorph ^ i) p).1.1 = (catAuto ^ i) p.1.1 := by
  have hsemiconj : Function.Semiconj (fun x : FinnedCatSpace ↦ x.1.1)
      ⇑finnedCatHomeomorph ⇑catAuto := fst_finnedCatHomeomorph_apply
  have hsemiconj_symm : Function.Semiconj (fun x : FinnedCatSpace ↦ x.1.1)
      ⇑finnedCatHomeomorph.symm ⇑catAuto.symm := fst_finnedCatHomeomorph_symm_apply
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact hsemiconj.iterate_right n p
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, ← homeomorph_symm_zpow_apply,
      ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact hsemiconj_symm.iterate_right (n + 1) p

/-- `Papers.arxiv_2510_17255.finnedCatObservable` is an expansive observable of
`Papers.arxiv_2510_17255.finnedCatHomeomorph`. -/
theorem finnedCatObservable_mem_expansiveObservables :
    finnedCatObservable ∈ expansiveObservables finnedCatHomeomorph := by
  obtain ⟨δ, hδ, hexp⟩ := isTwoSidedExpansive_toralAuto_catMap
  rw [mem_expansiveObservables_iff, isExpansiveObservable_iff]
  refine ⟨δ, isExpansiveObservableWith_iff.mpr ⟨hδ, fun p q hpq ↦ ?_⟩⟩
  have hz_eq : p.1.1 = q.1.1 := hexp fun i ↦ by
    rw [← fst_finnedCatHomeomorph_zpow i p, ← fst_finnedCatHomeomorph_zpow i q]
    exact (le_max_left _ _).trans (hpq i)
  simp only [finnedCatObservable_apply, hz_eq]

/-- Every positive-height fin interior `Papers.arxiv_2510_17255.finInterior k` lies in the
wandering locus $X \setminus \Omega(f)$ of `Papers.arxiv_2510_17255.finnedCatHomeomorph`. -/
theorem finInterior_subset_compl_nonwanderingSet (k : ℤ) :
    finInterior k ⊆ (nonwanderingSet ⇑finnedCatHomeomorph)ᶜ := by
  intro p hp hnw
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_image] at hnw
  obtain ⟨n, hn, _, ⟨u, hu, rfl⟩, hqk⟩ := hnw (finInterior k) ((isOpen_finInterior k).mem_nhds hp)
  exact Set.disjoint_left.mp (disjoint_finInterior (by omega : k + (n : ℤ) ≠ k))
    (iterate_finnedCatHomeomorph_mem_finInterior n hu) hqk

private lemma dist_catArc_zero_eq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    dist (catArc 0 s) 0 = (1 + s) * (1 / 40) * ‖catStableVec‖ := by
  rw [catArc_eq_catLam, catStableRay_def, zpow_zero, mul_one, ← map_zero (euclideanTorusMk 2)]
  have hnorm_lt : ‖((1 + s) * (1 / 40)) • catStableVec‖ < 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]
    nlinarith [hs.2, catStableVec_norm_lt_three, norm_nonneg catStableVec]
  rw [dist_euclideanTorusMk_eq_of_mem_ball (x := 0) (τ := 1 / 4) le_rfl
    (by simpa only [Metric.mem_ball, dist_zero_right] using hnorm_lt)
    (Metric.mem_ball_self (by norm_num)),
    dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]

/-- `Papers.arxiv_2510_17255.finnedCatObservable` is not locally constant on the wandering
locus $X \setminus \Omega(f)$ of `Papers.arxiv_2510_17255.finnedCatHomeomorph`. -/
theorem not_isLocallyConstantOnSubspace_compl_nonwanderingSet_finnedCatObservable :
    ¬ IsLocallyConstantOnSubspace (nonwanderingSet ⇑finnedCatHomeomorph)ᶜ finnedCatObservable := by
  intro hloc
  let ridge : Set.Ioo (0 : ℝ) 1 → FinnedCatSpace := fun s ↦
    ⟨(catArc 0 s.1, (2 : ℝ) ^ (-|(0 : ℤ)|) * 1 * min s.1 (1 - s.1)),
      mem_finnedCatSet_iff.mpr (Or.inr ⟨0, mem_finSet_iff.mpr
        ⟨s.1, ⟨s.2.1.le, s.2.2.le⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩)⟩
  have hridge_cont : Continuous ridge :=
    Continuous.subtype_mk (((continuous_catArc 0).comp continuous_subtype_val).prodMk (by fun_prop))
      _
  have hridge_mem : ∀ s : Set.Ioo (0 : ℝ) 1, ridge s ∈ finInterior 0 := fun s ↦ by
    refine mem_finInterior_iff.mpr ⟨mem_finSet_iff.mpr
      ⟨s.1, ⟨s.2.1.le, s.2.2.le⟩, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
    have hmin : 0 < min s.1 (1 - s.1) := lt_min s.2.1 (by linarith [s.2.2])
    change 0 < (2 : ℝ) ^ (-|(0 : ℤ)|) * 1 * min s.1 (1 - s.1); positivity
  let s₀ : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  obtain ⟨U, hU_nhds, hU_const⟩ := isLocallyConstantOnSubspace_iff.mp hloc (ridge s₀)
    (finInterior_subset_compl_nonwanderingSet 0 (hridge_mem s₀))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hridge_cont.continuousAt hU_nhds)
  let δs : ℝ := min (η / 2) (1 / 4)
  have hδs_pos : 0 < δs := lt_min (half_pos hη) (by norm_num)
  let s₁ : Set.Ioo (0 : ℝ) 1 :=
    ⟨1 / 2 + δs, by linarith, by linarith [min_le_right (η / 2) (1 / 4)]⟩
  have hs₁_ball : s₁ ∈ Metric.ball s₀ η := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      show (1 / 2 + δs) - (1 / 2 : ℝ) = δs by ring, abs_of_pos hδs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  have heq_obs := hU_const (ridge s₁) ⟨hball hs₁_ball,
    finInterior_subset_compl_nonwanderingSet 0 (hridge_mem s₁)⟩
  simp only [finnedCatObservable_apply] at heq_obs
  have heq_dist : dist (catArc 0 s₁.1) 0 = dist (catArc 0 s₀.1) 0 :=
    Complex.ofReal_injective heq_obs
  rw [dist_catArc_zero_eq ⟨s₁.2.1.le, s₁.2.2.le⟩,
    dist_catArc_zero_eq ⟨s₀.2.1.le, s₀.2.2.le⟩] at heq_dist
  have hfac_ne : ((1 / 40 : ℝ) * ‖catStableVec‖) ≠ 0 := by
    have : 0 < ‖catStableVec‖ := norm_pos_iff.mpr catStableVec_ne_zero; positivity
  have h1s : 1 + s₁.1 = 1 + s₀.1 :=
    mul_right_cancel₀ hfac_ne (by simpa only [mul_assoc] using heq_dist)
  change 1 + (1 / 2 + δs) = 1 + 1 / 2 at h1s; linarith

/-- Backward Property `(P)` fails for `Papers.arxiv_2510_17255.finnedCatHomeomorph.symm`. -/
theorem not_hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph_symm :
    ¬ HasShrinkingDisjointConnectedIterates finnedCatHomeomorph.symm := fun hsymm ↦
  not_isLocallyConstantOnSubspace_compl_nonwanderingSet_finnedCatObservable
    ((mem_expansiveObservables_iff.mp finnedCatObservable_mem_expansiveObservables
      ).isLocallyConstantOnSubspace_compl_nonwanderingSet
      hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph hsymm)

/-- There exists an infinite, compact, connected, locally connected metric space $X$, a
self-homeomorphism $f : X \simeq_t X$ satisfying forward Property `(P)`
(`Papers.arxiv_2510_17255.HasShrinkingDisjointConnectedIterates`), and an expansive observable
$\varphi \in \mathrm{Exp}(f)$ that is not locally constant on $X \setminus \Omega(f)$. -/
theorem exists_counterexample_oneSided_shrinkingDisjointConnectedIterates :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : ConnectedSpace X)
      (_ : LocallyConnectedSpace X) (_ : Infinite X) (f : X ≃ₜ X) (φ : C(X, ℂ)),
      HasShrinkingDisjointConnectedIterates f ∧
        φ ∈ expansiveObservables f ∧
        ¬ IsLocallyConstantOnSubspace (nonwanderingSet ⇑f)ᶜ φ :=
  ⟨FinnedCatSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finnedCatHomeomorph, finnedCatObservable,
    hasShrinkingDisjointConnectedIterates_finnedCatHomeomorph,
    finnedCatObservable_mem_expansiveObservables,
    not_isLocallyConstantOnSubspace_compl_nonwanderingSet_finnedCatObservable⟩

end FinnedCatCounterexample

end Papers.arxiv_2510_17255
