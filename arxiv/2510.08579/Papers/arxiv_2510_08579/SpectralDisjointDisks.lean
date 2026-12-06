module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2510_08579.Defs

import PaperLib.Analysis.Matrix.EigenvalueContinuity

/-!
# Eigenvalue Counting in Pairwise-Disjoint Ostrowski Disks

This module establishes the homotopy / continuity localization theorem for pairwise-disjoint
Ostrowski disks and the sorting monotonicity lemma used in the pairwise-disjoint matching-index
repair of Theorem 2 and Corollary 1 (`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`,
lines 452–500 and 607–652):

1. `pairwise_disjoint_closedBall_iff_add_lt`: characterizes pairwise disjointness of closed
   Euclidean disks in `ℂ` by the strict radius-sum gap `r i + r j < ‖c i - c j‖`.
2. `countP_roots_charpoly_mem_ostrowskiDisk_eq_one`: via the diagonal-to-matrix homotopy
   `D + t • (A - D)` (`t ∈ [0, 1]`) and
   `Matrix.eventually_countP_roots_charpoly_mem_ball_of_tendsto`,
   proves that every closed Ostrowski disk contains exactly one root of `A.charpoly` counted with
   algebraic multiplicity whenever the disks are pairwise disjoint.
3. `multiset_roots_eq_map_of_pairwise_disjoint_ostrowskiDisk` and
   `forall_sortedEigenvalues_lexLe_of_multiset_map_lexLe`: extracts the bijective eigenvalue-to-disk
   assignment and proves that any pointwise `lexLe`-dominated bijection implies indexwise descending
   eigenvalue dominance `lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)`.

## Main declarations

* `Papers.arxiv_2510_08579.pairwise_disjoint_closedBall_iff_add_lt`,
  `Papers.arxiv_2510_08579.countP_roots_charpoly_mem_ostrowskiDisk_eq_one`,
  `Papers.arxiv_2510_08579.multiset_roots_eq_map_of_pairwise_disjoint_ostrowskiDisk`,
  `Papers.arxiv_2510_08579.forall_sortedEigenvalues_lexLe_of_multiset_map_lexLe`.
-/

public section

open Filter Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_2510_08579

private lemma eigenvalue_mem_ostrowskiDisk_local {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    ∃ i : Fin n, ‖μ - A i i‖ ≤ A.ostrowskiRadius γ i := by
  have heval : A.charpoly.eval μ = 0 := Polynomial.isRoot_of_mem_roots hμ
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx0, hxker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hAx : A *ᵥ x = μ • x := by
    ext i
    have hi := congrFun hxker i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.zero_apply] at hi
    exact (sub_eq_zero.mp hi).symm
  exact Matrix.exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul hγ hAx hx0

/-- Pairwise disjointness of closed Euclidean disks in `ℂ` is equivalent to strict triangle-gap
inequality `r i + r j < ‖c i - c j‖` for all `i ≠ j`. -/
theorem pairwise_disjoint_closedBall_iff_add_lt {n : ℕ} (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    Pairwise (fun i j ↦
        Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) ↔
      ∀ i j : Fin n, i ≠ j → r i + r j < ‖c i - c j‖ := by
  constructor
  · intro hdisj i j hij
    by_contra hle
    push Not at hle
    have hne : ¬ Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j)) := by
      rw [Set.not_disjoint_iff]
      by_cases hri : ‖c i - c j‖ ≤ r i
      · refine ⟨c j, ?_, Metric.mem_closedBall_self (hr j)⟩
        simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hri
      · push Not at hri
        have hpos : 0 < ‖c i - c j‖ := lt_of_le_of_lt (hr i) hri
        let t : ℝ := r i / ‖c i - c j‖
        have ht0 : 0 ≤ t := div_nonneg (hr i) hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr hri.le
        refine ⟨c i + (t : ℂ) * (c j - c i), ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : c i + (t : ℂ) * (c j - c i) - c i = (t : ℂ) * (c j - c i) := by ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
            norm_sub_rev (c j) (c i)]
          dsimp [t]
          rw [div_mul_cancel₀ _ hpos.ne']
        · rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : c i + (t : ℂ) * (c j - c i) - c j =
              ((1 - t : ℝ) : ℂ) * (c i - c j) := by
            push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
          have hmul : (1 - t) * ‖c i - c j‖ = ‖c i - c j‖ - r i := by
            dsimp [t]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
          linarith
    exact hne (hdisj hij)
  · intro hlt i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    rw [Metric.mem_closedBall, dist_eq_norm] at hzi hzj
    have htri : ‖c i - c j‖ ≤ ‖c i - z‖ + ‖z - c j‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (c i) z (c j)
    rw [norm_sub_rev (c i) z] at htri
    linarith [hlt i j hij]

private lemma ostrowskiRadius_homotopy_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {γ t : ℝ}
    (hγ : γ ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (k : Fin n) :
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ A i i)
    let H : Matrix (Fin n) (Fin n) ℂ := D + (t : ℂ) • (A - D)
    H.ostrowskiRadius γ k ≤ A.ostrowskiRadius γ k := by
  intro D H
  have ht_norm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hrow : H.offDiagRowSum k ≤ A.offDiagRowSum k := by
    simp only [Matrix.offDiagRowSum_def]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hne : l ≠ k := (Finset.mem_erase.mp hl).1
    have hH : H k l = (t : ℂ) * A k l := by
      simp [H, D, Matrix.diagonal_apply_ne _ hne.symm]
    rw [hH, norm_mul, ht_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hcol : H.offDiagColSum k ≤ A.offDiagColSum k := by
    simp only [Matrix.offDiagColSum_def]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hne : l ≠ k := (Finset.mem_erase.mp hl).1
    have hH : H l k = (t : ℂ) * A l k := by
      simp [H, D, Matrix.diagonal_apply_ne _ hne]
    rw [hH, norm_mul, ht_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  rw [Matrix.ostrowskiRadius_def, Matrix.ostrowskiRadius_def]
  exact mul_le_mul
    (Real.rpow_le_rpow (H.offDiagRowSum_nonneg k) hrow hγ.1)
    (Real.rpow_le_rpow (H.offDiagColSum_nonneg k) hcol (sub_nonneg.mpr hγ.2))
    (Real.rpow_nonneg (H.offDiagColSum_nonneg k) _)
    (Real.rpow_nonneg (A.offDiagRowSum_nonneg k) _)

private lemma multiset_countP_exists_finset {α β : Type*}
    (s : Finset β) (P : β → α → Prop) [∀ b, DecidablePred (P b)]
    [DecidablePred (fun a ↦ ∃ b ∈ s, P b a)]
    (hdisj : ∀ b₁ ∈ s, ∀ b₂ ∈ s, b₁ ≠ b₂ → ∀ a, ¬ (P b₁ a ∧ P b₂ a))
    (M : Multiset α) :
    Multiset.countP (fun a ↦ ∃ b ∈ s, P b a) M = ∑ b ∈ s, M.countP (P b) := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    simp only [Multiset.countP_cons, ih]
    by_cases hex : ∃ b ∈ s, P b a
    · obtain ⟨b₀, hb₀, hP₀⟩ := hex
      have huniq : ∀ b ∈ s, (if P b a then 1 else 0) = if b = b₀ then 1 else 0 := fun b hb ↦ by
        by_cases hbb : b = b₀
        · subst hbb; simp [hP₀]
        · have hnP : ¬ P b a := fun hP ↦ hdisj b hb b₀ hb₀ hbb a ⟨hP, hP₀⟩
          simp [hbb, hnP]
      have h1 : (if ∃ b ∈ s, P b a then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦
        False.elim (h ⟨b₀, hb₀, hP₀⟩)
      rw [h1, Finset.sum_add_distrib, Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
      simp [hb₀]
    · have h0 : (if ∃ b ∈ s, P b a then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦
        False.elim (hex h)
      have hzero : ∑ b ∈ s, (if P b a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hP ↦ False.elim (hex ⟨b, hb, hP⟩)
      rw [h0, Finset.sum_add_distrib, hzero]

private lemma multiset_countP_eq_sum_toFinset_filter {α : Type*} [DecidableEq α]
    (M : Multiset α) (Q : α → Prop) [DecidablePred Q] :
    M.countP Q = ∑ z ∈ M.toFinset.filter Q, M.count z := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.countP_cons, ih]
    by_cases haQ : Q a
    · have h1 : (if Q a then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h haQ)
      rw [h1]
      have hmem : a ∈ (a ::ₘ m).toFinset.filter Q :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a m), haQ⟩
      by_cases ham : a ∈ m
      · have heq : (a ::ₘ m).toFinset.filter Q = m.toFinset.filter Q := by
          ext x; simp [ham]
        rw [heq, ← Finset.sum_erase_add (m.toFinset.filter Q) _ (heq ▸ hmem),
          ← Finset.sum_erase_add (m.toFinset.filter Q) _ (heq ▸ hmem)]
        have hother : ∀ x ∈ (m.toFinset.filter Q).erase a,
            (a ::ₘ m).count x = m.count x := fun x hx ↦
          Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1 _
        rw [Finset.sum_congr rfl hother, Multiset.count_cons_self]
        omega
      · have heq : (a ::ₘ m).toFinset.filter Q = insert a (m.toFinset.filter Q) := by
          ext x
          simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxm, hxQ⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxm, hxQ⟩
          · rintro (rfl | ⟨hxm, hxQ⟩)
            · exact ⟨Or.inl rfl, haQ⟩
            · exact ⟨Or.inr hxm, hxQ⟩
        have hnot : a ∉ m.toFinset.filter Q := fun h ↦
          ham (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)
        rw [heq, Finset.sum_insert hnot, Multiset.count_cons_self,
          Multiset.count_eq_zero_of_notMem ham]
        have hother : ∀ x ∈ m.toFinset.filter Q, (a ::ₘ m).count x = m.count x := fun x hx ↦
          Multiset.count_cons_of_ne (fun hxa ↦ by subst hxa; exact hnot hx) _
        rw [Finset.sum_congr rfl hother]
        omega
    · have h0 : (if Q a then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (haQ h)
      rw [h0]
      have heq : (a ::ₘ m).toFinset.filter Q = m.toFinset.filter Q := by
        ext x
        simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_cons]
        constructor
        · rintro ⟨rfl | hm, hxQ⟩
          · exact False.elim (haQ hxQ)
          · exact ⟨hm, hxQ⟩
        · rintro ⟨hm, hxQ⟩
          exact ⟨Or.inr hm, hxQ⟩
      rw [heq]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (Multiset.count_cons_of_ne
        (show x ≠ a from fun hxa ↦ haQ (hxa ▸ (Finset.mem_filter.mp hx).2)) m).symm

/-- **Eigenvalue count inside pairwise-disjoint Ostrowski disks**: if `γ ∈ Set.Icc 0 1` and the
closed Ostrowski disks `Metric.closedBall (A i i) (A.ostrowskiRadius γ i)` are pairwise disjoint
(`A.ostrowskiRadius γ i + A.ostrowskiRadius γ j < ‖A i i - A j j‖` for all `i ≠ j`), then every
disk contains exactly `1` root of `A.charpoly` counted with algebraic multiplicity. -/
theorem countP_roots_charpoly_mem_ostrowskiDisk_eq_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hdisj : ∀ i j : Fin n, i ≠ j →
      A.ostrowskiRadius γ i + A.ostrowskiRadius γ j < ‖A i i - A j j‖)
    (i : Fin n) :
    @Multiset.countP ℂ (· ∈ Metric.closedBall (A i i) (A.ostrowskiRadius γ i))
      (Classical.decPred _) A.charpoly.roots = 1 := by
  classical
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ A k k)
  let H : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ D + (t : ℂ) • (A - D)
  let B : Fin n → Set ℂ := fun k ↦ Metric.closedBall (A k k) (A.ostrowskiRadius γ k)
  have hB_disj : Pairwise (fun k l ↦ Disjoint (B k) (B l)) :=
    (pairwise_disjoint_closedBall_iff_add_lt (fun k ↦ A k k) (A.ostrowskiRadius γ)
      (fun k ↦ A.ostrowskiRadius_nonneg γ k)).mpr hdisj
  have hmem_union : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ (H t).charpoly.roots,
      ∃ k : Fin n, μ ∈ B k := by
    intro t ht μ hμ
    obtain ⟨k, hk⟩ := eigenvalue_mem_ostrowskiDisk_local (H t) hγ hμ
    have hdiag : (H t) k k = A k k := by simp [H, D]
    refine ⟨k, ?_⟩
    dsimp [B]
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖μ - A k k‖ = ‖μ - (H t) k k‖ := by rw [hdiag]
      _ ≤ (H t).ostrowskiRadius γ k := hk
      _ ≤ A.ostrowskiRadius γ k := ostrowskiRadius_homotopy_le A hγ ht k
  let f : Set.Icc (0 : ℝ) 1 → ℕ :=
    fun t ↦ @Multiset.countP ℂ (· ∈ B i) (Classical.decPred _) (H t.1).charpoly.roots
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    let rts := (H t₀.1).charpoly.roots
    let s := rts.toFinset
    have hsep_roots : ∃ ε₁ > 0, ∀ z ∈ rts, ∀ w ∈ rts, z ≠ w → 2 * ε₁ ≤ ‖z - w‖ := by
      let pairs := (s.product s).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2)
      by_cases hne : pairs.Nonempty
      · let m := pairs.inf' hne (fun p ↦ ‖p.1 - p.2‖)
        have hm_pos : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro p hp
          exact norm_sub_pos_iff.mpr (Finset.mem_filter.mp hp).2
        refine ⟨m / 2, half_pos hm_pos, fun z hz w hw hzw ↦ ?_⟩
        have hp : (z, w) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hz,
            Multiset.mem_toFinset.mpr hw⟩, hzw⟩
        have hle : m ≤ ‖z - w‖ := Finset.inf'_le (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) hp
        linarith
      · refine ⟨1, zero_lt_one, fun z hz w hw hzw ↦ False.elim ?_⟩
        exact hne ⟨(z, w), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr hz,
            Multiset.mem_toFinset.mpr hw⟩, hzw⟩⟩
    have hsep_disks : ∃ ε₂ > 0, ∀ k : Fin n, k ≠ i →
        A.ostrowskiRadius γ i + A.ostrowskiRadius γ k + ε₂ ≤ ‖A i i - A k k‖ := by
      let others := Finset.univ.erase i
      by_cases hne : others.Nonempty
      · let m := others.inf' hne
          (fun k ↦ ‖A i i - A k k‖ - (A.ostrowskiRadius γ i + A.ostrowskiRadius γ k))
        have hm_pos : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro k hk
          have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          linarith [hdisj i k hki]
        refine ⟨m, hm_pos, fun k hk ↦ ?_⟩
        have hle : m ≤ ‖A i i - A k k‖ - (A.ostrowskiRadius γ i + A.ostrowskiRadius γ k) :=
          Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun k hk ↦ False.elim ?_⟩
        exact hne ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    obtain ⟨ε₁, hε₁, hroots_sep⟩ := hsep_roots
    obtain ⟨ε₂, hε₂, hdisk_sep⟩ := hsep_disks
    let ε : ℝ := min ε₁ (ε₂ / 2)
    have hε : 0 < ε := lt_min hε₁ (half_pos hε₂)
    have hε_lt₁ : 2 * ε ≤ 2 * ε₁ := by
      have : ε ≤ ε₁ := min_le_left _ _
      linarith
    have htend : Tendsto (fun t : Set.Icc (0 : ℝ) 1 ↦ H t.1) (𝓝 t₀) (𝓝 (H t₀.1)) := by
      have hcont : Continuous (fun t : ℝ ↦ H t) :=
        continuous_pi fun a ↦ continuous_pi fun b ↦
          continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
      exact (hcont.continuousAt.comp continuousAt_subtype_val)
    have hev := Matrix.eventually_countP_roots_charpoly_mem_ball_of_tendsto htend hε
      (fun z hz w hw hzw ↦ hε_lt₁.trans (hroots_sep z hz w hw hzw))
    filter_upwards [hev] with t ⟨hcount_ball, hnear⟩
    have hball_mem_Bi : ∀ z ∈ rts, z ∈ B i →
        ∀ w ∈ Metric.ball z ε, w ∈ (H t.1).charpoly.roots → w ∈ B i := by
      intro z hz hzi w hwz hw_rt
      obtain ⟨j, hj⟩ := hmem_union t.1 t.2 w hw_rt
      by_cases hji : j = i
      · exact hji ▸ hj
      · exfalso
        have hzi' : dist z (A i i) ≤ A.ostrowskiRadius γ i := hzi
        have hj' : dist w (A j j) ≤ A.ostrowskiRadius γ j := hj
        rw [dist_eq_norm] at hzi' hj'
        rw [Metric.mem_ball, dist_eq_norm] at hwz
        have htri : ‖A i i - A j j‖ ≤ ‖A i i - z‖ + ‖z - w‖ + ‖w - A j j‖ := by
          have h1 : ‖A i i - A j j‖ ≤ ‖A i i - z‖ + ‖z - A j j‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub (A i i) z (A j j)
          have h2 : ‖z - A j j‖ ≤ ‖z - w‖ + ‖w - A j j‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub z w (A j j)
          linarith
        rw [norm_sub_rev (A i i) z, norm_sub_rev z w] at htri
        have hε_lt₂ : ε < ε₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)
        linarith [hdisk_sep j hji]
    have hball_not_mem_Bi : ∀ z ∈ rts, z ∉ B i →
        ∀ w ∈ Metric.ball z ε, w ∉ B i := by
      intro z hz hzni w hwz hwi
      obtain ⟨j, hj⟩ := hmem_union t₀.1 t₀.2 z hz
      have hji : j ≠ i := fun h ↦ hzni (h ▸ hj)
      have hwi' : dist w (A i i) ≤ A.ostrowskiRadius γ i := hwi
      have hj' : dist z (A j j) ≤ A.ostrowskiRadius γ j := hj
      rw [dist_eq_norm] at hwi' hj'
      rw [Metric.mem_ball, dist_eq_norm] at hwz
      have htri : ‖A i i - A j j‖ ≤ ‖A i i - w‖ + ‖w - z‖ + ‖z - A j j‖ := by
        have h1 : ‖A i i - A j j‖ ≤ ‖A i i - w‖ + ‖w - A j j‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (A i i) w (A j j)
        have h2 : ‖w - A j j‖ ≤ ‖w - z‖ + ‖z - A j j‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub w z (A j j)
        linarith
      rw [norm_sub_rev (A i i) w] at htri
      have hε_lt₂ : ε < ε₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂)
      linarith [hdisk_sep j hji]
    let Si := s.filter (· ∈ B i)
    have hdisj_balls : ∀ z₁ ∈ Si, ∀ z₂ ∈ Si, z₁ ≠ z₂ →
        ∀ w, ¬ (w ∈ Metric.ball z₁ ε ∧ w ∈ Metric.ball z₂ ε) := by
      intro z₁ hz₁ z₂ hz₂ hne w ⟨hw₁, hw₂⟩
      rw [Metric.mem_ball, dist_eq_norm] at hw₁ hw₂
      have hsep_z : 2 * ε ≤ ‖z₁ - z₂‖ :=
        hε_lt₁.trans (hroots_sep z₁ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz₁).1)
          z₂ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz₂).1) hne)
      have htri : ‖z₁ - z₂‖ ≤ ‖z₁ - w‖ + ‖w - z₂‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub z₁ w z₂
      rw [norm_sub_rev z₁ w] at htri
      linarith
    have hcongr : @Multiset.countP ℂ (· ∈ B i) (Classical.decPred _) (H t.1).charpoly.roots =
        Multiset.countP (fun w ↦ ∃ z ∈ Si, w ∈ Metric.ball z ε) (H t.1).charpoly.roots := by
      refine Multiset.countP_congr rfl fun w hw_rt ↦ propext ?_
      constructor
      · intro hwi
        obtain ⟨z, hz, hwz⟩ := hnear w hw_rt
        have hzi : z ∈ B i := by
          by_contra hzni
          exact hball_not_mem_Bi z hz hzni w
            (by simpa [Metric.mem_ball, dist_eq_norm] using hwz) hwi
        exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hzi⟩,
          by simpa [Metric.mem_ball, dist_eq_norm] using hwz⟩
      · rintro ⟨z, hz, hwz⟩
        exact hball_mem_Bi z (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
          (Finset.mem_filter.mp hz).2 w hwz hw_rt
    dsimp only [f]
    rw [hcongr, multiset_countP_exists_finset Si (fun z w ↦ w ∈ Metric.ball z ε) hdisj_balls]
    have hsum_balls :
        ∑ z ∈ Si, Multiset.countP (· ∈ Metric.ball z ε) (H t.1).charpoly.roots =
          ∑ z ∈ Si, rts.count z := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_rt : z ∈ rts := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact (hcount_ball z hz_rt).trans (Polynomial.count_roots (H t₀.1).charpoly).symm
    rw [hsum_balls, ← multiset_countP_eq_sum_toFinset_filter rts (· ∈ B i)]
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hconst : f ⟨1, zero_le_one, le_rfl⟩ = f ⟨0, le_rfl, zero_le_one⟩ :=
    hloc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  have h1 : H 1 = A := by ext a b; simp [H, D]
  have h0 : H 0 = D := by ext a b; simp [H, D]
  have hf1 : f ⟨1, zero_le_one, le_rfl⟩ =
      @Multiset.countP ℂ (· ∈ Metric.closedBall (A i i) (A.ostrowskiRadius γ i))
        (Classical.decPred _) A.charpoly.roots := by
    dsimp [f, B]
    rw [h1]
  rw [← hf1, hconst]
  dsimp only [f]
  rw [h0]
  have hroots0 : D.charpoly.roots = Multiset.map (fun k ↦ A k k) Finset.univ.val := by
    simp only [D, Matrix.charpoly_diagonal]
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      fun k _ ↦ Polynomial.X_sub_C_ne_zero (A k k))]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots0, Multiset.countP_map]
  have hfilt : Multiset.countP (fun k : Fin n ↦ A k k ∈ B i) Finset.univ.val = 1 := by
    have hcongr0 : ∀ k ∈ (Finset.univ.val : Multiset (Fin n)), (A k k ∈ B i ↔ k = i) := by
      intro k _
      constructor
      · intro hki
        by_contra hne
        have hself : A k k ∈ B k := by
          rw [Metric.mem_closedBall, dist_self]
          exact A.ostrowskiRadius_nonneg γ k
        exact (Set.disjoint_left.mp (hB_disj hne)) hself hki
      · intro hki
        subst hki
        rw [Metric.mem_closedBall, dist_self]
        exact A.ostrowskiRadius_nonneg γ k
    rw [Multiset.countP_congr rfl fun k hk ↦ propext (hcongr0 k hk), Multiset.countP_eq_card_filter]
    change (Finset.univ.filter (· = i)).card = 1
    have hsingleton : Finset.univ.filter (· = i) = {i} := by ext j; simp
    rw [hsingleton, Finset.card_singleton]
  simpa [Function.comp_def, Multiset.countP_eq_card_filter] using hfilt

/-- Extracts the bijective eigenvalue-to-disk assignment when the closed Ostrowski disks of `A`
are pairwise disjoint. -/
theorem multiset_roots_eq_map_of_pairwise_disjoint_ostrowskiDisk {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hdisj : ∀ i j : Fin n, i ≠ j →
      A.ostrowskiRadius γ i + A.ostrowskiRadius γ j < ‖A i i - A j j‖) :
    ∃ a : Fin n → ℂ,
      (∀ i : Fin n, ‖a i - A i i‖ ≤ A.ostrowskiRadius γ i) ∧
      Multiset.map a Finset.univ.val = A.charpoly.roots := by
  classical
  have hcnt : ∀ i : Fin n,
      @Multiset.countP ℂ (· ∈ Metric.closedBall (A i i) (A.ostrowskiRadius γ i))
        (Classical.decPred _) A.charpoly.roots = 1 :=
    countP_roots_charpoly_mem_ostrowskiDisk_eq_one A hγ hdisj
  have hex : ∀ i : Fin n,
      ∃ μ ∈ A.charpoly.roots, ‖μ - A i i‖ ≤ A.ostrowskiRadius γ i := fun i ↦ by
    have hpos : 0 < @Multiset.countP ℂ (· ∈ Metric.closedBall (A i i) (A.ostrowskiRadius γ i))
        (Classical.decPred _) A.charpoly.roots := by
      rw [hcnt i]; exact zero_lt_one
    rw [Multiset.countP_pos] at hpos
    obtain ⟨μ, hμ, hball⟩ := hpos
    exact ⟨μ, hμ, by simpa [Metric.mem_closedBall, dist_eq_norm] using hball⟩
  choose a ha_mem ha_ball using hex
  have hainj : Function.Injective a := by
    intro i j hij
    by_contra hne
    have hsub : A i i - A j j = (A i i - a i) + (a j - A j j) := by rw [hij]; ring
    have htri : ‖A i i - A j j‖ ≤ ‖A i i - a i‖ + ‖a j - A j j‖ := by
      rw [hsub]; exact norm_add_le _ _
    rw [norm_sub_rev (A i i) (a i)] at htri
    linarith [ha_ball i, ha_ball j, hdisj i j hne]
  have hnodup : (Multiset.map a Finset.univ.val).Nodup :=
    Finset.univ.nodup.map hainj
  have hle : Multiset.map a Finset.univ.val ≤ A.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro μ
    by_cases hμ : μ ∈ Multiset.map a Finset.univ.val
    · rw [Multiset.mem_map] at hμ
      obtain ⟨i, _, rfl⟩ := hμ
      have h1 : (Multiset.map a Finset.univ.val).count (a i) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup (a i)
      have h2 : 1 ≤ A.charpoly.roots.count (a i) :=
        Multiset.count_pos.mpr (ha_mem i)
      exact h1.trans h2
    · rw [Multiset.count_eq_zero_of_notMem hμ]
      exact Nat.zero_le _
  have hcard : A.charpoly.roots.card ≤ (Multiset.map a Finset.univ.val).card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ,
      ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  exact ⟨a, ha_ball, Multiset.eq_of_le_of_card_le hle hcard⟩

/-- Pointwise `lexLe` between arbitrary enumerations of `A.charpoly.roots` and `B.charpoly.roots`
implies indexwise descending dominance `lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)`. -/
theorem forall_sortedEigenvalues_lexLe_of_multiset_map_lexLe {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℂ}
    (hA : Multiset.map a Finset.univ.val = A.charpoly.roots)
    (hB : Multiset.map b Finset.univ.val = B.charpoly.roots)
    (hle : ∀ k : Fin n, lexLe (a k) (b k)) :
    ∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k) := by
  classical
  intro k
  by_contra hnot
  have hlt : lexLt (sortedEigenvalues B k) (sortedEigenvalues A k) :=
    not_lexLe_iff.mp hnot
  have hcountA :
      (Finset.univ.filter (fun j : Fin n ↦ lexLe (sortedEigenvalues A k) (a j))).card =
        (Finset.univ.filter (fun i : Fin n ↦
          lexLe (sortedEigenvalues A k) (sortedEigenvalues A i))).card := by
    have hmapA : Multiset.map (sortedEigenvalues A) Finset.univ.val =
        Multiset.map a Finset.univ.val := by
      rw [hA, ← coe_sortedEigenvalueList A]
      have hlist : List.map (sortedEigenvalues A) (List.finRange n) = sortedEigenvalueList A := by
        apply List.ext_getElem
        · simp [length_sortedEigenvalueList]
        · intro i hi₁ hi₂
          simp [sortedEigenvalues_apply]
      calc Multiset.map (sortedEigenvalues A) Finset.univ.val
          = ((List.map (sortedEigenvalues A) (List.finRange n) : List ℂ) : Multiset ℂ) := by
            simp [Fin.univ_def]
        _ = (sortedEigenvalueList A : Multiset ℂ) := by rw [hlist]
    have hcp := congrArg (Multiset.countP (fun z ↦ lexLe (sortedEigenvalues A k) z)) hmapA
    simpa [Multiset.countP_map, Function.comp_def] using hcp.symm
  have hsubA : Finset.Iic k ⊆
      Finset.univ.filter (fun i : Fin n ↦
        lexLe (sortedEigenvalues A k) (sortedEigenvalues A i)) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      sortedEigenvalues_antitone A (Finset.mem_Iic.mp hi)⟩
  have hcardA_ge : k.1 + 1 ≤
      (Finset.univ.filter (fun j : Fin n ↦ lexLe (sortedEigenvalues A k) (a j))).card := by
    rw [hcountA]
    calc k.1 + 1 = (Finset.Iic k).card := by rw [Fin.card_Iic]
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦
          lexLe (sortedEigenvalues A k) (sortedEigenvalues A i))).card :=
        Finset.card_le_card hsubA
  have hsubB_ab : Finset.univ.filter (fun j : Fin n ↦ lexLe (sortedEigenvalues A k) (a j)) ⊆
      Finset.univ.filter (fun j : Fin n ↦ lexLt (sortedEigenvalues B k) (b j)) := by
    intro j hj
    have haj := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      lexLt_of_lexLt_of_lexLe hlt (lexLe_trans haj (hle j))⟩
  have hcountB :
      (Finset.univ.filter (fun j : Fin n ↦ lexLt (sortedEigenvalues B k) (b j))).card =
        (Finset.univ.filter (fun i : Fin n ↦
          lexLt (sortedEigenvalues B k) (sortedEigenvalues B i))).card := by
    have hmapB : Multiset.map (sortedEigenvalues B) Finset.univ.val =
        Multiset.map b Finset.univ.val := by
      rw [hB, ← coe_sortedEigenvalueList B]
      have hlist : List.map (sortedEigenvalues B) (List.finRange n) = sortedEigenvalueList B := by
        apply List.ext_getElem
        · simp [length_sortedEigenvalueList]
        · intro i hi₁ hi₂
          simp [sortedEigenvalues_apply]
      calc Multiset.map (sortedEigenvalues B) Finset.univ.val
          = ((List.map (sortedEigenvalues B) (List.finRange n) : List ℂ) : Multiset ℂ) := by
            simp [Fin.univ_def]
        _ = (sortedEigenvalueList B : Multiset ℂ) := by rw [hlist]
    have hcp := congrArg (Multiset.countP (fun z ↦ lexLt (sortedEigenvalues B k) z)) hmapB
    simpa [Multiset.countP_map, Function.comp_def] using hcp.symm
  have hsubB_lt : Finset.univ.filter (fun i : Fin n ↦
        lexLt (sortedEigenvalues B k) (sortedEigenvalues B i)) ⊆ Finset.Iio k := by
    intro i hi
    have hbi := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_Iio]
    by_contra hge
    push Not at hge
    exact (not_lexLt_iff.mpr (sortedEigenvalues_antitone B hge)) hbi
  have hcardB_le :
      (Finset.univ.filter (fun j : Fin n ↦ lexLt (sortedEigenvalues B k) (b j))).card ≤ k.1 := by
    rw [hcountB]
    calc (Finset.univ.filter (fun i : Fin n ↦
          lexLt (sortedEigenvalues B k) (sortedEigenvalues B i))).card
        ≤ (Finset.Iio k).card := Finset.card_le_card hsubB_lt
      _ = k.1 := Fin.card_Iio k
  have hcontr : k.1 + 1 ≤ k.1 :=
    hcardA_ge.trans ((Finset.card_le_card hsubB_ab).trans hcardB_le)
  omega

end Papers.arxiv_2510_08579
