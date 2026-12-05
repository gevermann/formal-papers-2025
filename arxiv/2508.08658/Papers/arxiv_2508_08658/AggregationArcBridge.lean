module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.Aggregation

/-!
# `ARC` Variance Reduction, Bias Clipping, and Contraction Bridge (`arXiv:2508.08658`)

Formalizes the `ARC` preprocessing lemmas of Appendix A-C of Runhua Wang, Qing Ling, Hoi-To Wai,
and Zhi Tian, *Byzantine-Resilient Decentralized Online Resource Allocation* (`arXiv:2508.08658`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `arcClippedSet`, `arcClippedSet_card_le`: repaired set `S_i^c \ {i}`
  (`{ j ∈ N_i ∩ H | C_i < ‖lam j‖ }`) of clipped benign neighbors (excluding `i`).
- `lemma_variance_reduction_case1`, `lemma_bias_clipping_raw`, `lemma_bias_clipping_case1`,
  `lemma_agg_arc_case1`: Case 1 (`‖\bar{λ}_i‖ ≤ C_i`) repaired (`S_i^c \ {i}`, excluding `i`)
  forms of `\label{lemma-Variance-reduction}`, `\label{lemma-Bias-clipping}`, and
  `\label{lemma-AGG-ARC-definition1}`.
- `lemma_agg_arc_repaired`: repaired `ARC` bridge valid unconditionally for all `\lambda` when
  `b = 0 ∨ 2 b < |N_i|` and `(N_i \ H).card ≤ b`.

## Formalization notes

- `main.tex:1634, 1638, 1716` defines `S_i^c := { j ∈ N_i ∩ H ∪ {i} | ‖λ_j‖ ≥ C_i }` (or `> C_i`),
  including `i` even though `y_i = λ_i` is unclipped (`main.tex:283, 1638`), which falsifies
  `lemma-Variance-reduction` in both Case 1 and Case 2, permits `∑_{S_i^c} e_{ij} = 1` under
  `≥ C_i`, and falsifies `lemma-AGG-ARC-definition1` Case 2 for `ρtilde > 0`; under repaired
  `S_i^c \ {i}` (`arcClippedSet`), Case 2 of all three lemmas still fails when `‖\bar{λ}_i‖ > C_i`.
  See `ErrataAggregation.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Algebraic Helpers -/

section Helpers

private lemma weighted_norm_sum_sq_le {α : Type*} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset α) {w : α → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) (v : α → E) :
    ‖∑ x ∈ s, w x • v x‖ ^ 2 ≤ (∑ x ∈ s, w x) * ∑ x ∈ s, w x * ‖v x‖ ^ 2 := by
  have htri :
      ‖∑ x ∈ s, w x • v x‖ ≤ ∑ x ∈ s, Real.sqrt (w x) * (Real.sqrt (w x) * ‖v x‖) :=
    (norm_sum_le s _).trans (Finset.sum_le_sum fun x hx ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw x hx), ← mul_assoc,
        Real.mul_self_sqrt (hw x hx)])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ Real.sqrt (w x))
    (fun x ↦ Real.sqrt (w x) * ‖v x‖)
  refine hsq.trans (hcs.trans_eq ?_)
  congr 1 <;> refine Finset.sum_congr rfl fun x hx ↦ ?_
  · exact Real.sq_sqrt (hw x hx)
  · rw [mul_pow, Real.sq_sqrt (hw x hx)]

private lemma two_mul_norm_add_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end Helpers

/-! ### 2. `ARC` Clipped Benign Neighbors and Case 1 / Repaired Bridges -/

section ARCBridge

/-- Repaired clipped benign neighbor indices `S_i^c \ {i} = { j ∈ N_i ∩ H | C < ‖lam j‖ }`
(excluding `i`, since `ARC` leaves `y_i = lam i` unclipped; `main.tex:1634, 1638, 1716`
includes `i` in `S_i^c`). -/
noncomputable def arcClippedSet {V : Type*} {d : ℕ} (G : SimpleGraph V) (H : Finset V)
    (i : ↥H) (C : ℝ) (lam : ↥H → EuclideanSpace ℝ (Fin d)) : Finset ↥H :=
  @Finset.filter ↥H (fun j ↦ G.Adj i.1 j.1 ∧ C < ‖lam j‖) (Classical.decPred _) Finset.univ

theorem mem_arcClippedSet {V : Type*} {d : ℕ} (G : SimpleGraph V) (H : Finset V) (i j : ↥H)
    (C : ℝ) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    j ∈ arcClippedSet G H i C lam ↔ G.Adj i.1 j.1 ∧ C < ‖lam j‖ := by
  simp [arcClippedSet]

theorem arcClippedSet_subset_benignClosedNbrs {V : Type*} {d : ℕ} (G : SimpleGraph V)
    (H : Finset V) (i : ↥H) (C : ℝ) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    arcClippedSet G H i C lam ⊆ benignClosedNbrs G H i := fun j hj ↦
  (mem_benignClosedNbrs G H i j).mpr (.inl ((mem_arcClippedSet G H i j C lam).mp hj).1)

theorem self_notMem_arcClippedSet {V : Type*} {d : ℕ} (G : SimpleGraph V) (H : Finset V)
    (i : ↥H) (C : ℝ) (lam : ↥H → EuclideanSpace ℝ (Fin d)) :
    i ∉ arcClippedSet G H i C lam := fun h ↦
  G.ne_of_adj ((mem_arcClippedSet G H i i C lam).mp h).1 rfl

theorem arcClippedSet_card_le {V : Type*} [Fintype V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (i : ↥H) (b : ℕ)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j) :
    (arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) b msg) lam).card ≤ b := by
  classical
  let T : Finset V := (G.neighborFinset i.1).filter
    (fun v ↦ arcThreshold (G.neighborFinset i.1) b msg < ‖msg v‖)
  have hinj : (arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) b msg) lam).card ≤
      T.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [Finset.mem_coe, mem_arcClippedSet] at hj
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hj.1, by simpa [hmsg j] using hj.2⟩
  exact hinj.trans (by simpa [T] using card_filter_gt_arcThreshold_le (G.neighborFinset i.1) b msg)

/-- Neighbor vector after `ARC` preprocessing: agent `i` retains `lam i`, while neighbors are
clipped using threshold `arcThreshold (G.neighborFinset i.1) b msg`. -/
noncomputable def arcClipVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (b : ℕ) (i : ↥H)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    ↥H → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1

theorem arcClipVec_def {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (b : ℕ) (i : ↥H)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    arcClipVec G b i lam msg =
      fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1 := rfl

@[simp] theorem arcClipVec_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} (b : ℕ) (i j : ↥H)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d)) :
    arcClipVec G b i lam msg j =
      if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1 := rfl

private theorem arc_y_cases {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (b : ℕ) (i : ↥H)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j) :
    let C := arcThreshold (G.neighborFinset i.1) b msg
    let y := arcClipVec G b i lam msg
    (∀ j ∈ benignClosedNbrs G H i \ arcClippedSet G H i C lam, y j = lam j ∧
      (j ≠ i → ‖lam j‖ ≤ C)) ∧
    (∀ j ∈ arcClippedSet G H i C lam, C < ‖lam j‖ ∧ y j = (C / ‖lam j‖) • lam j ∧
      ‖lam j - y j‖ = ‖lam j‖ - C) := by
  intro C y
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Finset.mem_sdiff, mem_benignClosedNbrs, mem_arcClippedSet] at hj
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨by simp [y], fun hne ↦ absurd rfl hne⟩
    · have hadj : G.Adj i.1 j.1 := hj.1.elim id fun h ↦ absurd h hji
      have hle : ‖lam j‖ ≤ C := by by_contra! hlt; exact hj.2 ⟨hadj, hlt⟩
      refine ⟨?_, fun _ ↦ hle⟩
      dsimp only [y]; rw [arcClipVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        arcClip_apply, hmsg j, clipVec_eq_self hle]
  · rw [mem_arcClippedSet] at hj
    have hji : j ≠ i := fun h ↦ G.ne_of_adj hj.1 (congrArg Subtype.val h).symm
    have hC0 : 0 ≤ C := arcThreshold_nonneg _ _ _
    refine ⟨hj.2, ?_, ?_⟩
    · dsimp only [y]; rw [arcClipVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        arcClip_apply, hmsg j, clipVec_eq_smul hC0 hj.2]
    · dsimp only [y]; rw [arcClipVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        arcClip_apply, hmsg j, norm_sub_clipVec hC0 hj.2.le]

private theorem inner_arcClip_eq {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {v : EuclideanSpace ℝ (Fin d)} (hv : C < ‖v‖) (w : EuclideanSpace ℝ (Fin d)) :
    ‖clipVec C v - w‖ ^ 2 - ‖v - w‖ ^ 2 =
      C ^ 2 - ‖v‖ ^ 2 + 2 * (1 - C / ‖v‖) * ⟪v, w⟫_ℝ := by
  have h1 : ‖clipVec C v - w‖ ^ 2 = C ^ 2 + ‖w‖ ^ 2 - 2 * ⟪(C / ‖v‖) • v, w⟫_ℝ := by
    rw [clipVec_eq_smul hC hv, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg
      (div_nonneg hC (norm_nonneg _)), div_mul_cancel₀ _ (lt_of_le_of_lt hC hv).ne']; ring
  have h2 := norm_sub_sq_real v w
  rw [h1, h2, inner_smul_left, RCLike.conj_to_real]; ring

/-- Appendix A-C (`\label{lemma-Variance-reduction}` Case 1, repaired `S_i^c \ {i}` form): when
`‖\bar{λ}_i‖ ≤ C` and `S_i^c \ {i}` excludes `i` (`arcClippedSet`), `ARC` clipping reduces the
weighted benign variance by `∑_{arcClippedSet} e_{ij} (‖λ_j‖ - C)^2`. -/
theorem lemma_variance_reduction_case1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (b : ℕ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hE_nn : ∀ j ∈ benignClosedNbrs G H i, 0 ≤ E i j)
    (hE_sum : ∑ j ∈ benignClosedNbrs G H i, E i j = 1)
    (hlamBar : ‖∑ j ∈ benignClosedNbrs G H i, E i j • lam j‖ ≤
      arcThreshold (G.neighborFinset i.1) b msg) :
    let C := arcThreshold (G.neighborFinset i.1) b msg
    let S := benignClosedNbrs G H i
    let Sc := arcClippedSet G H i C lam
    let y := arcClipVec G b i lam msg
    let lamBar := ∑ j ∈ S, E i j • lam j
    let yBar := ∑ j ∈ S, E i j • y j
    ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
      ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 - ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
  intro C S Sc y lamBar yBar
  have hC0 : 0 ≤ C := arcThreshold_nonneg _ _ _
  obtain ⟨hyS, hySc⟩ := arc_y_cases G H b i lam msg hmsg
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have hid1 : ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 =
      ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2 - ‖lamBar - yBar‖ ^ 2 := by
    have ht : ∀ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 =
        E i j * ‖y j - lamBar‖ ^ 2 + E i j * ‖lamBar - yBar‖ ^ 2 +
          2 * ⟪E i j • (y j - lamBar), lamBar - yBar⟫_ℝ := fun j _ ↦ by
      rw [show y j - yBar = (y j - lamBar) + (lamBar - yBar) by abel, norm_add_sq_real,
        inner_smul_left, RCLike.conj_to_real]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hE_sum, one_mul, ← Finset.mul_sum, ← sum_inner]
    have hsum_vec : ∑ j ∈ S, E i j • (y j - lamBar) = yBar - lamBar := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hE_sum, one_smul]
    rw [hsum_vec, show yBar - lamBar = -(lamBar - yBar) by abel, inner_neg_left,
      real_inner_self_eq_norm_sq]; ring
  have hid2 : ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2 =
      ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 +
        ∑ j ∈ Sc, E i j * (‖y j - lamBar‖ ^ 2 - ‖lam j - lamBar‖ ^ 2) := by
    have hSdiff : ∑ j ∈ S \ Sc, E i j * ‖y j - lamBar‖ ^ 2 =
        ∑ j ∈ S \ Sc, E i j * ‖lam j - lamBar‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by have hyj : y j = lam j := (hyS j hj).1; rw [hyj]
    rw [← Finset.sum_sdiff hSc_sub (f := fun j ↦ E i j * ‖y j - lamBar‖ ^ 2),
      ← Finset.sum_sdiff hSc_sub (f := fun j ↦ E i j * ‖lam j - lamBar‖ ^ 2), hSdiff]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hpoint : ∀ j ∈ Sc, ‖y j - lamBar‖ ^ 2 - ‖lam j - lamBar‖ ^ 2 ≤ -(‖lam j‖ - C) ^ 2 := by
    intro j hj
    have hj_ne : j ≠ i :=
      fun h ↦ G.ne_of_adj ((mem_arcClippedSet G H i j C lam).mp hj).1 (congrArg Subtype.val h).symm
    have hyj : y j = clipVec C (lam j) := by
      dsimp only [y]; rw [arcClipVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne,
        arcClip_apply, hmsg j]
    rw [hyj, inner_arcClip_eq hC0 (hySc j hj).1 lamBar]
    have hcs : ⟪lam j, lamBar⟫_ℝ ≤ ‖lam j‖ * ‖lamBar‖ := real_inner_le_norm _ _
    have h1C : 0 < 1 - C / ‖lam j‖ :=
      sub_pos.mpr ((div_lt_one (lt_of_le_of_lt hC0 (hySc j hj).1)).mpr (hySc j hj).1)
    have hmul : (1 - C / ‖lam j‖) * ⟪lam j, lamBar⟫_ℝ ≤ (‖lam j‖ - C) * C := calc
      (1 - C / ‖lam j‖) * ⟪lam j, lamBar⟫_ℝ
          ≤ (1 - C / ‖lam j‖) * (‖lam j‖ * ‖lamBar‖) := mul_le_mul_of_nonneg_left hcs h1C.le
      _ = (‖lam j‖ - C) * ‖lamBar‖ := by
          field_simp [(lt_of_le_of_lt hC0 (hySc j hj).1).ne']
      _ ≤ (‖lam j‖ - C) * C := mul_le_mul_of_nonneg_left hlamBar (sub_nonneg.mpr (hySc j hj).1.le)
    linarith
  have hSc_sum : ∑ j ∈ Sc, E i j * (‖y j - lamBar‖ ^ 2 - ‖lam j - lamBar‖ ^ 2) ≤
      -(∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (hpoint j hj) (hE_nn j (hSc_sub hj))
  linarith [sq_nonneg ‖lamBar - yBar‖]

/-- Appendix A-C (`\label{lemma-Bias-clipping}` Eq. (1798), repaired `S_i^c \ {i}` form):
unconditional clipping bias bound over `arcClippedSet` (excluding `i`):
`‖\bar{λ}_i - \bar{y}_i‖^2 ≤ (∑_{Sc} e_{ij}) ∑_{Sc} e_{ij} (‖λ_j‖ - C)^2`. -/
theorem lemma_bias_clipping_raw {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (b : ℕ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hE_nn : ∀ j ∈ benignClosedNbrs G H i, 0 ≤ E i j) :
    let C := arcThreshold (G.neighborFinset i.1) b msg
    let Sc := arcClippedSet G H i C lam
    let lamBar := ∑ j ∈ benignClosedNbrs G H i, E i j • lam j
    let yBar := ∑ j ∈ benignClosedNbrs G H i, E i j • arcClipVec G b i lam msg j
    ‖lamBar - yBar‖ ^ 2 ≤ (∑ j ∈ Sc, E i j) * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
  intro C Sc lamBar yBar
  let S := benignClosedNbrs G H i
  let y := arcClipVec G b i lam msg
  have hC0 : 0 ≤ C := arcThreshold_nonneg _ _ _
  obtain ⟨hyS, hySc⟩ := arc_y_cases G H b i lam msg hmsg
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have hdiff : lamBar - yBar = ∑ j ∈ Sc, E i j • (lam j - y j) := by
    dsimp only [lamBar, yBar]; rw [← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
    have hzero : ∑ j ∈ S \ Sc, E i j • (lam j - y j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hyj : y j = lam j := (hyS j hj).1
        rw [hyj, sub_self, smul_zero]
    rw [← Finset.sum_sdiff hSc_sub, hzero, zero_add]
  rw [hdiff]
  refine (weighted_norm_sum_sq_le Sc (fun j hj ↦ hE_nn j (hSc_sub hj))
    (fun j ↦ lam j - y j)).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp only [y]; rw [(hySc j hj).2.2]

/-- Appendix A-C (`\label{lemma-Bias-clipping}` Case 1, repaired `S_i^c \ {i}` form): when
`‖\bar{λ}_i‖ ≤ C`, `∑_{arcClippedSet} e_{ij} < 1`, and `S_i^c \ {i}` excludes `i`, the clipping
bias is bounded by `(∑_{Sc} e_{ij} / (1 - ∑_{Sc} e_{ij})) ∑_{S_i} e_{ij} ‖λ_j - \bar{λ}_i‖^2`. -/
theorem lemma_bias_clipping_case1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (b : ℕ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hE_nn : ∀ j ∈ benignClosedNbrs G H i, 0 ≤ E i j)
    (hs_lt : ∑ j ∈ arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) b msg) lam, E i j < 1)
    (hlamBar : ‖∑ j ∈ benignClosedNbrs G H i, E i j • lam j‖ ≤
      arcThreshold (G.neighborFinset i.1) b msg) :
    let C := arcThreshold (G.neighborFinset i.1) b msg
    let S := benignClosedNbrs G H i
    let Sc := arcClippedSet G H i C lam
    let lamBar := ∑ j ∈ S, E i j • lam j
    let yBar := ∑ j ∈ S, E i j • arcClipVec G b i lam msg j
    ‖lamBar - yBar‖ ^ 2 ≤ ((∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
      ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro C S Sc lamBar yBar
  let y := arcClipVec G b i lam msg
  have hraw := lemma_bias_clipping_raw G H E b i lam msg hmsg hE_nn
  obtain ⟨_, hySc⟩ := arc_y_cases G H b i lam msg hmsg
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have hsq_le : ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 ≤
      ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
    refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hE_nn j (hSc_sub hj))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSc_sub
        fun j hj _ ↦ mul_nonneg (hE_nn j hj) (sq_nonneg _))
    have h0 : 0 ≤ ‖lam j‖ - C := sub_nonneg.mpr (hySc j hj).1.le
    have h1 : ‖lam j‖ - C ≤ ‖lam j‖ - ‖lamBar‖ := by linarith
    have h2 : ‖lam j‖ - ‖lamBar‖ ≤ ‖lam j - lamBar‖ := norm_sub_norm_le _ _
    exact pow_le_pow_left₀ h0 (h1.trans h2) 2
  have hs0 : 0 ≤ ∑ j ∈ Sc, E i j := Finset.sum_nonneg fun j hj ↦ hE_nn j (hSc_sub hj)
  have h1s : 0 < 1 - ∑ j ∈ Sc, E i j := sub_pos.mpr hs_lt
  have hle_div : ∑ j ∈ Sc, E i j ≤ (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j) :=
    le_div_self hs0 h1s (sub_le_self 1 hs0)
  exact hraw.trans ((mul_le_mul hle_div hsq_le (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hE_nn j (hSc_sub hj)) (sq_nonneg _)) (div_nonneg hs0 h1s.le)))

/-- Appendix A-C (`\label{lemma-AGG-ARC-definition1}` Case 1, repaired `S_i^c \ {i}` form): when
`‖\bar{λ}_i‖ ≤ C`, `∑_{arcClippedSet} e_{ij} < 1`, and `S_i^c \ {i}` excludes `i`, combining a base
rule contracting with constant `ρtilde ≥ 0` on clipped inputs with `ARC` yields contraction
constant `ρtilde + (∑_{Sc} e_{ij}) / (1 - ∑_{Sc} e_{ij})`. -/
theorem lemma_agg_arc_case1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (b : ℕ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (aggOut : EuclideanSpace ℝ (Fin d)) (ρtilde : ℝ) (hρ : 0 ≤ ρtilde)
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hE_nn : ∀ j ∈ benignClosedNbrs G H i, 0 ≤ E i j)
    (hE_sum : ∑ j ∈ benignClosedNbrs G H i, E i j = 1)
    (hs_lt : ∑ j ∈ arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) b msg) lam, E i j < 1)
    (hlamBar : ‖∑ j ∈ benignClosedNbrs G H i, E i j • lam j‖ ≤
      arcThreshold (G.neighborFinset i.1) b msg)
    (hbase :
      let S := benignClosedNbrs G H i
      let y : ↥H → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1
      let yBar := ∑ j ∈ S, E i j • y j
      ‖aggOut - yBar‖ ^ 2 ≤ ρtilde * ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2) :
    let C := arcThreshold (G.neighborFinset i.1) b msg
    let S := benignClosedNbrs G H i
    let Sc := arcClippedSet G H i C lam
    let lamBar := ∑ j ∈ S, E i j • lam j
    ‖aggOut - lamBar‖ ^ 2 ≤ (ρtilde + (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
      ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro C S Sc lamBar
  let y : ↥H → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1
  let yBar := ∑ j ∈ S, E i j • y j
  let s : ℝ := ∑ j ∈ Sc, E i j
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j hj ↦ hE_nn j (hSc_sub hj)
  have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
  have hvar := lemma_variance_reduction_case1 G H E b i lam msg hmsg hE_nn hE_sum hlamBar
  have hbias_raw := lemma_bias_clipping_raw G H E b i lam msg hmsg hE_nn
  change ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤
    ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 - ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 at hvar
  change ‖lamBar - yBar‖ ^ 2 ≤ s * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 at hbias_raw
  by_cases hρ0 : ρtilde = 0
  · have hzero : ‖aggOut - yBar‖ ^ 2 = 0 := by
      dsimp only at hbase; rw [hρ0, zero_mul] at hbase
      exact le_antisymm hbase (sq_nonneg _)
    have heq : aggOut = yBar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    have hbc := lemma_bias_clipping_case1 G H E b i lam msg hmsg hE_nn hs_lt hlamBar
    rw [heq, norm_sub_rev yBar lamBar, hρ0, zero_add]; exact hbc
  · have hρ_pos : 0 < ρtilde := lt_of_le_of_ne hρ (Ne.symm hρ0)
    by_cases hs_zero : s = 0
    · have hbias0 : ‖yBar - lamBar‖ ^ 2 = 0 := by
        rw [norm_sub_rev]; rw [hs_zero, zero_mul] at hbias_raw
        exact le_antisymm hbias_raw (sq_nonneg _)
      have hy_eq : yBar = lamBar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hbias0))
      have hSc0 : 0 ≤ ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 :=
        Finset.sum_nonneg fun j hj ↦ mul_nonneg (hE_nn j (hSc_sub hj)) (sq_nonneg _)
      dsimp only at hbase; change ‖aggOut - yBar‖ ^ 2 ≤ ρtilde * _ at hbase
      rw [hy_eq] at hbase
      dsimp only [s] at hs_zero
      rw [show (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j) = 0 by simp [hs_zero], add_zero]
      exact hbase.trans (mul_le_mul_of_nonneg_left (by linarith [hvar]) hρ)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      let u : ℝ := s / (ρtilde * (1 - s))
      have hu : 0 < u := div_pos hs_pos (mul_pos hρ_pos h1s)
      have htri : ‖aggOut - lamBar‖ ^ 2 ≤
          (1 + u) * ‖aggOut - yBar‖ ^ 2 + (1 + u⁻¹) * ‖yBar - lamBar‖ ^ 2 := by
        rw [show aggOut - lamBar = (aggOut - yBar) + (yBar - lamBar) by abel]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (aggOut - yBar) (yBar - lamBar)) 2
        have h2 : (1 + u) * ‖aggOut - yBar‖ ^ 2 + (1 + u⁻¹) * ‖yBar - lamBar‖ ^ 2 -
            (‖aggOut - yBar‖ + ‖yBar - lamBar‖) ^ 2 =
            (Real.sqrt u * ‖aggOut - yBar‖ - (Real.sqrt u)⁻¹ * ‖yBar - lamBar‖) ^ 2 := by
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
          have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
          have hcancel : Real.sqrt u * (Real.sqrt u)⁻¹ = 1 := mul_inv_cancel₀ hne
          calc (1 + u) * ‖aggOut - yBar‖ ^ 2 + (1 + u⁻¹) * ‖yBar - lamBar‖ ^ 2 -
                (‖aggOut - yBar‖ + ‖yBar - lamBar‖) ^ 2
              = u * ‖aggOut - yBar‖ ^ 2 - 2 * ‖aggOut - yBar‖ * ‖yBar - lamBar‖ +
                  u⁻¹ * ‖yBar - lamBar‖ ^ 2 := by ring
            _ = (Real.sqrt u * ‖aggOut - yBar‖) ^ 2 -
                  2 * (Real.sqrt u * ‖aggOut - yBar‖) * ((Real.sqrt u)⁻¹ * ‖yBar - lamBar‖) +
                  ((Real.sqrt u)⁻¹ * ‖yBar - lamBar‖) ^ 2 := by
                rw [mul_pow, hsq, mul_pow, inv_pow, hsq]
                have hmid : 2 * (Real.sqrt u * ‖aggOut - yBar‖) *
                    ((Real.sqrt u)⁻¹ * ‖yBar - lamBar‖) =
                    2 * (Real.sqrt u * (Real.sqrt u)⁻¹) *
                      (‖aggOut - yBar‖ * ‖yBar - lamBar‖) := by ring
                rw [hmid, hcancel]; ring
            _ = (Real.sqrt u * ‖aggOut - yBar‖ - (Real.sqrt u)⁻¹ * ‖yBar - lamBar‖) ^ 2 := by
                ring
        linarith [sq_nonneg (Real.sqrt u * ‖aggOut - yBar‖ - (Real.sqrt u)⁻¹ * ‖yBar - lamBar‖)]
      have hc1 : (1 + u) * ρtilde = ρtilde + s / (1 - s) := by
        dsimp only [u]; field_simp [hρ_pos.ne', h1s.ne']
      have hc2 : 1 + u⁻¹ = (ρtilde + s / (1 - s)) * ((1 - s) / s) := by
        dsimp only [u]; field_simp [hρ_pos.ne', h1s.ne', hs_pos.ne']; ring
      have hpart1 : (1 + u) * ‖aggOut - yBar‖ ^ 2 ≤
          (ρtilde + s / (1 - s)) *
            (∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 - ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 1 + u)
        rw [← mul_assoc, hc1] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left hvar (by positivity))
      have hpart2 : (1 + u⁻¹) * ‖yBar - lamBar‖ ^ 2 ≤
          (ρtilde + s / (1 - s)) * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
        rw [hc2, norm_sub_rev]
        have hSc_nn : 0 ≤ ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 :=
          Finset.sum_nonneg fun j hj ↦ mul_nonneg (hE_nn j (hSc_sub hj)) (sq_nonneg _)
        have h1 : (1 - s) / s * ‖lamBar - yBar‖ ^ 2 ≤
            ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hbias_raw (div_nonneg h1s.le hs_pos.le)
          rw [← mul_assoc, div_mul_cancel₀ _ hs_pos.ne'] at hm
          exact hm.trans ((mul_le_mul_of_nonneg_right (sub_le_self 1 hs0) hSc_nn).trans_eq
            (one_mul _))
        have hle := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ρtilde + s / (1 - s) by positivity)
        linarith [show (ρtilde + s / (1 - s)) * ((1 - s) / s) * ‖lamBar - yBar‖ ^ 2 =
          (ρtilde + s / (1 - s)) * ((1 - s) / s * ‖lamBar - yBar‖ ^ 2) by ring]
      dsimp only [s] at hpart1 hpart2
      linarith

/-- Repaired unconditional `ARC` contraction bridge: when `b = 0` or `2 * b < |N_i|` and
`(N_i \ H).card ≤ b`, combining any base rule with contraction constant `ρtilde ≥ 0` and
clipped-weight bound `s_ub ≥ ∑_{S_i^c} E i j` yields `PropertyOne` contraction for all `λ`
with constant `2 ρtilde (6 + 4 s_ub / e_min) + 2 s_ub (2 + 2 s_ub / e_min)`. -/
theorem lemma_agg_arc_repaired {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (b : ℕ) (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (aggOut : EuclideanSpace ℝ (Fin d)) (ρtilde e_min s_ub : ℝ)
    (hρ : 0 ≤ ρtilde) (he_pos : 0 < e_min) (hs_ub_nn : 0 ≤ s_ub)
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hE_min : ∀ j ∈ benignClosedNbrs G H i, e_min ≤ E i j)
    (hE_sum : ∑ j ∈ benignClosedNbrs G H i, E i j = 1)
    (hbyz : ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b)
    (hb_half : b = 0 ∨ 2 * b < (G.neighborFinset i.1).card)
    (hs_ub : ∑ j ∈ arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) b msg) lam,
      E i j ≤ s_ub)
    (hbase :
      let S := benignClosedNbrs G H i
      let y : ↥H → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1
      let yBar := ∑ j ∈ S, E i j • y j
      ‖aggOut - yBar‖ ^ 2 ≤ ρtilde * ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2) :
    let S := benignClosedNbrs G H i
    let lamBar := ∑ j ∈ S, E i j • lam j
    ‖aggOut - lamBar‖ ^ 2 ≤
      (2 * ρtilde * (6 + 4 * s_ub / e_min) + 2 * s_ub * (2 + 2 * s_ub / e_min)) *
        ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro S lamBar
  let C := arcThreshold (G.neighborFinset i.1) b msg
  let Sc := arcClippedSet G H i C lam
  let y : ↥H → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) b msg j.1
  let yBar := ∑ j ∈ S, E i j • y j
  let Var := ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2
  have hC0 : 0 ≤ C := arcThreshold_nonneg _ _ _
  have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
  have hE_nn : ∀ j ∈ S, 0 ≤ E i j := fun j hj ↦ le_trans he_pos.le (hE_min j hj)
  have hVar_nn : 0 ≤ Var := Finset.sum_nonneg fun j hj ↦ mul_nonneg (hE_nn j hj) (sq_nonneg _)
  have hclip_sum_bound :
      ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 ≤ (2 + 2 * s_ub / e_min) * Var := by
    rcases hb_half with rfl | hb_lt
    · have hcard0 := arcClippedSet_card_le G H i 0 lam msg hmsg
      have hSc_empty : Sc = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
      rw [hSc_empty, Finset.sum_empty]
      exact mul_nonneg (by positivity) hVar_nn
    · let NH : Finset ↥H := Finset.univ.filter fun j : ↥H ↦ G.Adj i.1 j.1
      have hNH_card : (G.neighborFinset i.1).card - b ≤ NH.card := by
        let Hnbr : Finset V := (G.neighborFinset i.1).filter (· ∈ H)
        have hbij : Hnbr.card = NH.card := Finset.card_bij (fun v hv ↦ ⟨v,
            (Finset.mem_filter.mp hv).2⟩)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv).1⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (Finset.mem_filter.mp hj).2, j.2⟩, rfl⟩)
        have hbyz' : ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card ≤ b := by
          convert hbyz
        have hpart : Hnbr.card +
            ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card =
            (G.neighborFinset i.1).card :=
          Finset.card_filter_add_card_filter_not (s := G.neighborFinset i.1) (· ∈ H)
        omega
      have hSc_card : Sc.card ≤ b := arcClippedSet_card_le G H i b lam msg hmsg
      have hlt_NH : Sc.card < NH.card := by omega
      have hne_rem : (NH \ Sc).Nonempty := Finset.card_pos.mp (by
        have hs1 := Finset.card_sdiff_add_card_inter NH Sc
        have hs2 : (NH ∩ Sc).card ≤ Sc.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨k₀, hk₀⟩ := hne_rem
      rw [Finset.mem_sdiff, Finset.mem_filter, mem_arcClippedSet] at hk₀
      have hk₀_S : k₀ ∈ S := (mem_benignClosedNbrs G H i k₀).mpr (.inl hk₀.1.2)
      have hk₀_le : ‖lam k₀‖ ≤ C := by by_contra! hlt; exact hk₀.2 ⟨hk₀.1.2, hlt⟩
      have hk₀_var : ‖lam k₀ - lamBar‖ ^ 2 ≤ e_min⁻¹ * Var := by
        have h1 : E i k₀ * ‖lam k₀ - lamBar‖ ^ 2 ≤ Var :=
          Finset.single_le_sum (fun j hj ↦ mul_nonneg (hE_nn j hj) (sq_nonneg ‖lam j - lamBar‖))
            hk₀_S
        have h2 := mul_le_mul_of_nonneg_right (hE_min k₀ hk₀_S) (sq_nonneg ‖lam k₀ - lamBar‖)
        have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr he_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ he_pos.ne', one_mul] at h3
      have hpt : ∀ j ∈ Sc, (‖lam j‖ - C) ^ 2 ≤
          2 * ‖lam j - lamBar‖ ^ 2 + 2 * (e_min⁻¹ * Var) := fun j hj ↦ by
        have hjC : C < ‖lam j‖ := ((mem_arcClippedSet G H i j C lam).mp hj).2
        have htri : ‖lam j‖ - C ≤ ‖lam j - lamBar‖ + ‖lam k₀ - lamBar‖ := by
          have h1 : ‖lam j‖ - ‖lam k₀‖ ≤ ‖lam j - lam k₀‖ := norm_sub_norm_le _ _
          have h2 : ‖lam j - lam k₀‖ ≤ ‖lam j - lamBar‖ + ‖lamBar - lam k₀‖ := by
            rw [show lam j - lam k₀ = (lam j - lamBar) + (lamBar - lam k₀) by abel]
            exact norm_add_le _ _
          rw [norm_sub_rev lamBar (lam k₀)] at h2
          linarith
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hjC.le) htri 2
        have h2 : (‖lam j - lamBar‖ + ‖lam k₀ - lamBar‖) ^ 2 ≤
            2 * ‖lam j - lamBar‖ ^ 2 + 2 * ‖lam k₀ - lamBar‖ ^ 2 := by
          nlinarith [sq_nonneg (‖lam j - lamBar‖ - ‖lam k₀ - lamBar‖)]
        linarith [hsq.trans h2]
      calc ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2
          ≤ ∑ j ∈ Sc, (2 * (E i j * ‖lam j - lamBar‖ ^ 2) +
              2 * (e_min⁻¹ * Var) * E i j) := Finset.sum_le_sum fun j hj ↦ by
            have := mul_le_mul_of_nonneg_left (hpt j hj) (hE_nn j (hSc_sub hj)); linarith
        _ = 2 * ∑ j ∈ Sc, E i j * ‖lam j - lamBar‖ ^ 2 +
              2 * (e_min⁻¹ * Var) * ∑ j ∈ Sc, E i j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * Var + 2 * (e_min⁻¹ * Var) * s_ub := by
            gcongr
            exact Finset.sum_le_sum_of_subset_of_nonneg hSc_sub
              fun j hj _ ↦ mul_nonneg (hE_nn j hj) (sq_nonneg _)
        _ = (2 + 2 * s_ub / e_min) * Var := by field_simp [he_pos.ne']
  have hbias : ‖yBar - lamBar‖ ^ 2 ≤ s_ub * (2 + 2 * s_ub / e_min) * Var := by
    rw [norm_sub_rev]
    have hraw := lemma_bias_clipping_raw G H E b i lam msg hmsg hE_nn
    change ‖lamBar - yBar‖ ^ 2 ≤ (∑ j ∈ Sc, E i j) * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 at hraw
    have hnn_sum : 0 ≤ ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hE_nn j (hSc_sub hj)) (sq_nonneg _)
    calc ‖lamBar - yBar‖ ^ 2
        ≤ s_ub * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 :=
          hraw.trans (mul_le_mul_of_nonneg_right hs_ub hnn_sum)
      _ ≤ s_ub * ((2 + 2 * s_ub / e_min) * Var) :=
          mul_le_mul_of_nonneg_left hclip_sum_bound hs_ub_nn
      _ = s_ub * (2 + 2 * s_ub / e_min) * Var := by ring
  have hvar_y : ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤ (6 + 4 * s_ub / e_min) * Var := by
    obtain ⟨hyS, hySc⟩ := arc_y_cases G H b i lam msg hmsg
    have hid1 : ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 ≤ ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2 := by
      have ht : ∀ j ∈ S, E i j * ‖y j - yBar‖ ^ 2 =
          E i j * ‖y j - lamBar‖ ^ 2 + E i j * ‖lamBar - yBar‖ ^ 2 +
            2 * ⟪E i j • (y j - lamBar), lamBar - yBar⟫_ℝ := fun j _ ↦ by
        rw [show y j - yBar = (y j - lamBar) + (lamBar - yBar) by abel, norm_add_sq_real,
          inner_smul_left, RCLike.conj_to_real]; ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hE_sum, one_mul, ← Finset.mul_sum, ← sum_inner]
      have hsum_vec : ∑ j ∈ S, E i j • (y j - lamBar) = yBar - lamBar := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, hE_sum, one_smul]
      rw [hsum_vec, show yBar - lamBar = -(lamBar - yBar) by abel, inner_neg_left,
        real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖lamBar - yBar‖]
    have hsplit_y : ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2 ≤
        2 * Var + 2 * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
      have hsum_eq : ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2 =
          ∑ j ∈ S \ Sc, E i j * ‖lam j - lamBar‖ ^ 2 + ∑ j ∈ Sc, E i j * ‖y j - lamBar‖ ^ 2 := by
        rw [← Finset.sum_sdiff hSc_sub (f := fun j ↦ E i j * ‖y j - lamBar‖ ^ 2)]
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ by
          have hyj : y j = lam j := (hyS j hj).1; rw [hyj]
      have hpart_var : ∑ j ∈ S \ Sc, E i j * ‖lam j - lamBar‖ ^ 2 +
          ∑ j ∈ Sc, E i j * ‖lam j - lamBar‖ ^ 2 = Var :=
        Finset.sum_sdiff hSc_sub
      have h2 : ∑ j ∈ Sc, E i j * ‖y j - lamBar‖ ^ 2 ≤
          2 * ∑ j ∈ Sc, E i j * ‖lam j - lamBar‖ ^ 2 +
            2 * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
        calc ∑ j ∈ Sc, E i j * ‖y j - lamBar‖ ^ 2
            ≤ ∑ j ∈ Sc, (2 * (E i j * ‖lam j - lamBar‖ ^ 2) +
                2 * (E i j * (‖lam j‖ - C) ^ 2)) := Finset.sum_le_sum fun j hj ↦ by
              have htwo := two_mul_norm_add_sq (y j - lam j) (lam j - lamBar)
              have hySc_n : ‖lam j - y j‖ = ‖lam j‖ - C := (hySc j hj).2.2
              rw [show (y j - lam j) + (lam j - lamBar) = y j - lamBar by abel,
                norm_sub_rev (y j) (lam j), hySc_n] at htwo
              exact (mul_le_mul_of_nonneg_left htwo (hE_nn j (hSc_sub hj))).trans_eq (by ring)
          _ = 2 * ∑ j ∈ Sc, E i j * ‖lam j - lamBar‖ ^ 2 +
                2 * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hSc_var : ∑ j ∈ Sc, E i j * ‖lam j - lamBar‖ ^ 2 ≤ Var :=
        Finset.sum_le_sum_of_subset_of_nonneg hSc_sub fun j hj _ ↦
          mul_nonneg (hE_nn j hj) (sq_nonneg _)
      calc ∑ j ∈ S, E i j * ‖y j - lamBar‖ ^ 2
          = ∑ j ∈ S \ Sc, E i j * ‖lam j - lamBar‖ ^ 2 +
              ∑ j ∈ Sc, E i j * ‖y j - lamBar‖ ^ 2 := hsum_eq
        _ ≤ 2 * Var + 2 * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := by linarith
    calc ∑ j ∈ S, E i j * ‖y j - yBar‖ ^ 2
        ≤ 2 * Var + 2 * ∑ j ∈ Sc, E i j * (‖lam j‖ - C) ^ 2 := hid1.trans hsplit_y
      _ ≤ 2 * Var + 2 * ((2 + 2 * s_ub / e_min) * Var) := by gcongr
      _ = (6 + 4 * s_ub / e_min) * Var := by ring
  have hcomb : ‖aggOut - lamBar‖ ^ 2 ≤
      2 * ‖aggOut - yBar‖ ^ 2 + 2 * ‖yBar - lamBar‖ ^ 2 := by
    rw [show aggOut - lamBar = (aggOut - yBar) + (yBar - lamBar) by abel]
    exact two_mul_norm_add_sq _ _
  have h1 := mul_le_mul_of_nonneg_left (hbase.trans (mul_le_mul_of_nonneg_left hvar_y hρ))
    zero_le_two
  have h2 := mul_le_mul_of_nonneg_left hbias zero_le_two
  linarith

end ARCBridge

end Papers.arxiv_2508_08658
