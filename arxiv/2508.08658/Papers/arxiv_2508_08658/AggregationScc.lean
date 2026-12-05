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

public import Papers.arxiv_2508_08658.AggregationArcBridge

/-!
# `PropertyOne` for `SCC` and `SCC(ARC)` (`arXiv:2508.08658`, Appendix A-C)

Formalizes the base `SCC` contraction inequality, the Case 1 (`‖\bar{λ}_i‖ ≤ C_i`) `SCC(ARC)`
contraction bound, and a repaired unconditional `SCC(ARC)` contraction theorem
(`\label{Definition1-SCC}` of Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian,
*Byzantine-Resilient Decentralized Online Resource Allocation*, `arXiv:2508.08658`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `benignMinWeight`, `benignNbrMaxWeight`: per-agent minimum and maximum neighbor weight helpers.
- `lemma_scc_contraction`: base `SCC` contraction bound (`\label{proof-supp-definition1-SCC-1}`).
- `lemma_sccArc_case1`: Case 1 (`‖\bar{λ}_i‖ ≤ C_i`, repaired `S_i^c \ {i}` excluding `i`)
  contraction bound matching `\label{Definition1-SCC}`.
- `sccArcContractionConst`, `lemma_sccArc_repaired`: repaired unconditional `SCC(ARC)` contraction
  bound valid for all `\lambda` when `(N_i \ H).Nonempty`, `(N_i \ H).card ≤ b_i`, and
  `2 b_i < |N_i|`.

## Formalization notes

- `\label{Definition1-SCC}` (`main.tex:1501-1514`) asserts `E` is doubly stochastic and invokes
  `lemma-AGG-ARC-definition1` in Case 2 (`‖\bar{λ}_i‖ > C_i`); both claims fail in general. See
  `ErrataAggregation.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Helpers and Weight Bounds -/

section Helpers

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)

private lemma le_fold_max_zero {α : Type*} (s : Finset α) (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty _)
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact le_max_left _ _
      · exact (ih hxt).trans (le_max_right _ _)

private lemma two_mul_norm_add_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Minimum positive entry weight of `Etilde` over `benignClosedNbrs G H i`. -/
noncomputable def benignMinWeight {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (Etilde : Matrix V V ℝ) (i : ↥H) : ℝ :=
  (benignClosedNbrs G H i).inf' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ Etilde i.1 j.1

theorem benignMinWeight_def {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (Etilde : Matrix V V ℝ) (i : ↥H) :
    benignMinWeight G H Etilde i =
      (benignClosedNbrs G H i).inf' ⟨i, self_mem_benignClosedNbrs G H i⟩
        fun j ↦ Etilde i.1 j.1 := rfl

theorem benignMinWeight_pos {V : Type*} (G : SimpleGraph V) (H : Finset V)
    (Etilde : Matrix V V ℝ) (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v) (i : ↥H) :
    0 < benignMinWeight G H Etilde i := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf'
    ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ Etilde i.1 j.1
  have hmin' : benignMinWeight G H Etilde i = Etilde i.1 j.1 := hmin
  rw [hmin']
  rcases (mem_benignClosedNbrs G H i j).mp hj with hadj | rfl
  · exact (hpos _ _).mpr (.inl hadj)
  · exact (hpos _ _).mpr (.inr rfl)

theorem benignMinWeight_le_benignAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) {Etilde : Matrix V V ℝ}
    (hnn : ∀ u v : V, 0 ≤ Etilde u v) {i j : ↥H} (hj : j ∈ benignClosedNbrs G H i) :
    benignMinWeight G H Etilde i ≤ benignAdjMatrix G H Etilde i j := by
  have hle : benignMinWeight G H Etilde i ≤ Etilde i.1 j.1 := Finset.inf'_le _ hj
  rcases (mem_benignClosedNbrs G H i j).mp hj with hadj | rfl
  · rw [benignAdjMatrix_offDiag G H Etilde (Subtype.coe_ne_coe.mp (G.ne_of_adj hadj)),
      ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
    exact hle
  · rw [benignAdjMatrix_diag]
    exact hle.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hnn _ _))

/-- Maximum neighbor weight `max_{j ∈ N_i ∩ H} Etilde i.1 j` (0 if `N_i ∩ H` is empty). -/
noncomputable def benignNbrMaxWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (i : ↥H) : ℝ :=
  ((G.neighborFinset i.1).filter (· ∈ H)).fold max (0 : ℝ) fun j ↦ Etilde i.1 j

theorem benignNbrMaxWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (i : ↥H) :
    benignNbrMaxWeight G H Etilde i =
      ((G.neighborFinset i.1).filter (· ∈ H)).fold max (0 : ℝ) fun j ↦ Etilde i.1 j := rfl

end Helpers

/-! ### 2. Base `SCC` Contraction and `SCC(ARC)` Contraction Theorems -/

section SCCPropertyOne

private theorem sum_benignClosedNbrs_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ) (i : ↥H)
    (f : ↥H → M) (hf : ∀ j : ↥H, benignAdjMatrix G H Etilde i j = 0 → f j = 0) :
    ∑ j : ↥H, f j = ∑ j ∈ benignClosedNbrs G H i, f j :=
  (Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i)) fun j _ hj ↦
    hf j (benignAdjMatrix_zero_of_notMem G H Etilde hj)).symm

/-- Appendix A-C (`\label{proof-supp-definition1-SCC-1}` Eq. (68)): base `SCC` contraction bound
with ideal threshold `sccIdealThreshold G H Etilde i lam`. -/
theorem lemma_scc_contraction {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (τ : ↥H → ℝ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hB : ((G.neighborFinset i.1).filter (· ∉ H)).Nonempty)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, G.Adj i.1 j.1 → msg j.1 = lam j)
    (hτ : τ i = sccIdealThreshold G H Etilde i lam) :
    let E := benignAdjMatrix G H Etilde
    let S := benignClosedNbrs G H i
    let lamBar := ∑ j : ↥H, E i j • lam j
    let sB := ∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j
    let emin := benignMinWeight G H Etilde i
    ‖sccAggregate G H Etilde τ i (lam i) msg - lamBar‖ ^ 2 ≤
      (8 * sB * (1 + emin) / emin) * ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro E S lamBar sB emin
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hE_row := benignAdjMatrix_row_sum G H hE hpos i
  have hsB_pos : 0 < sB := Finset.sum_pos (fun j hj ↦ (hpos i.1 j).mpr
    (.inl ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hj).1))) hB
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  have hτ_nn : 0 ≤ τ i := hτ ▸ sccIdealThreshold_nonneg G H Etilde i lam
  let Sv : ℝ := ∑ j ∈ S, Etilde i.1 j.1 * ‖lam j - lam i‖ ^ 2
  have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE_nn _ _) (sq_nonneg _)
  have hSv_eq : ∑ j ∈ S, Etilde i.1 j.1 * ‖lam i - lam j‖ ^ 2 = Sv :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
  have hτ_sq : τ i ^ 2 = Sv / sB := by
    rw [hτ, sccIdealThreshold_def, hSv_eq,
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hsB_pos.le) hSv_nn), div_eq_inv_mul]
  have hdiff_eq : sccAggregate G H Etilde τ i (lam i) msg - lamBar =
      (∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j • clipVec (τ i) (msg j - lam i)) +
        ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
          Etilde i.1 j • (clipVec (τ i) (msg j - lam i) - (msg j - lam i)) := by
    have hlamBar_eq : lamBar = (Etilde i.1 i.1 + sB) • lam i +
        ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j • msg j := by
      dsimp only [lamBar, E]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), benignAdjMatrix_diag]
      congr 1
      rw [show ∑ j ∈ Finset.univ.erase i, benignAdjMatrix G H Etilde i j • lam j =
          ∑ j ∈ (Finset.univ.erase i).filter (fun j : ↥H ↦ G.Adj i.1 j.1),
            Etilde i.1 j.1 • lam j by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [benignAdjMatrix_offDiag G H Etilde (Finset.mem_erase.mp hj).1.symm]
          split_ifs <;> simp]
      refine Finset.sum_bij (fun j _ ↦ j.1)
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset] at hj ⊢; exact ⟨hj.2, j.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j' hj' ↦ by
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj'
          exact ⟨⟨j', hj'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨ne_of_apply_ne Subtype.val (G.ne_of_adj hj'.1).symm, Finset.mem_univ _⟩, hj'.1⟩,
            rfl⟩)
        (fun j hj ↦ by rw [hmsg j (Finset.mem_filter.mp hj).2])
    have hsplit : ∑ j ∈ G.neighborFinset i.1,
          Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) =
        ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
          Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) +
        ∑ j ∈ G.neighborFinset i.1 with j ∉ H,
          Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) := by
      convert (Finset.sum_filter_add_sum_filter_not (s := G.neighborFinset i.1) (· ∈ H)
        (fun j ↦ Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)))).symm
    have hH_eq : ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
          Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) -
        ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j • msg j =
        ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
          Etilde i.1 j • (clipVec (τ i) (msg j - lam i) - (msg j - lam i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub]; congr 1; abel
    have hB_eq : ∑ j ∈ G.neighborFinset i.1 with j ∉ H,
          Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) =
        sB • lam i + ∑ j ∈ G.neighborFinset i.1 with j ∉ H,
          Etilde i.1 j • clipVec (τ i) (msg j - lam i) := by
      simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]; rfl
    rw [sccAggregate_def, hlamBar_eq, hsplit, hB_eq, add_smul]
    calc (Etilde i.1 i.1 • lam i +
            (∑ j ∈ G.neighborFinset i.1 with j ∈ H,
                Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) +
              (sB • lam i + ∑ j ∈ G.neighborFinset i.1 with j ∉ H,
                Etilde i.1 j • clipVec (τ i) (msg j - lam i)))) -
          (Etilde i.1 i.1 • lam i + sB • lam i +
            ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j • msg j)
        = (∑ j ∈ G.neighborFinset i.1 with j ∉ H,
              Etilde i.1 j • clipVec (τ i) (msg j - lam i)) +
            (∑ j ∈ G.neighborFinset i.1 with j ∈ H,
                Etilde i.1 j • (lam i + clipVec (τ i) (msg j - lam i)) -
              ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j • msg j) := by abel
      _ = _ := by rw [hH_eq]
  have hnorm_byz :
      ‖∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j • clipVec (τ i) (msg j - lam i)‖ ≤
        Real.sqrt (sB * Sv) := by
    calc ‖∑ j ∈ G.neighborFinset i.1 with j ∉ H,
            Etilde i.1 j • clipVec (τ i) (msg j - lam i)‖
        ≤ ∑ j ∈ G.neighborFinset i.1 with j ∉ H,
            Etilde i.1 j * ‖clipVec (τ i) (msg j - lam i)‖ := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hE_nn _ _)])
      _ ≤ ∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j * τ i :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_clipVec_le hτ_nn _) (hE_nn _ _)
      _ = sB * τ i := by rw [← Finset.sum_mul]
      _ = Real.sqrt (sB * Sv) := by
          rw [hτ, sccIdealThreshold_def, hSv_eq]
          nth_rw 1 [← Real.sqrt_sq hsB_pos.le]
          rw [← Real.sqrt_mul (sq_nonneg sB)]
          congr 1; change sB ^ 2 * (sB⁻¹ * Sv) = sB * Sv
          field_simp [hsB_pos.ne']
  have hnorm_benign :
      ‖∑ j ∈ G.neighborFinset i.1 with j ∈ H,
          Etilde i.1 j • (clipVec (τ i) (msg j - lam i) - (msg j - lam i))‖ ≤
        Real.sqrt (sB * Sv) := by
    by_cases hSv0 : Sv = 0
    · have hzero : ∀ j ∈ (G.neighborFinset i.1).filter (· ∈ H),
          Etilde i.1 j • (clipVec (τ i) (msg j - lam i) - (msg j - lam i)) = 0 := fun j hj ↦ by
        have hjn := Finset.mem_filter.mp hj
        have hadj := (G.mem_neighborFinset _ _).mp hjn.1
        have hjS : ⟨j, hjn.2⟩ ∈ S := (mem_benignClosedNbrs G H i _).mpr (.inl hadj)
        have hposj : 0 < Etilde i.1 j := (hpos i.1 j).mpr (.inl hadj)
        have hle0 :=
          (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hE_nn _ _) (sq_nonneg _)) hjS).trans_eq hSv0
        have hnorm0 : ‖lam ⟨j, hjn.2⟩ - lam i‖ = 0 :=
          sq_eq_zero_iff.mp
            (le_antisymm (nonpos_of_mul_nonpos_right hle0 hposj) (sq_nonneg _))
        have hveq : msg j - lam i = 0 := by
          rw [hmsg ⟨j, hjn.2⟩ hadj]; exact norm_eq_zero.mp hnorm0
        rw [hveq, clipVec_zero, sub_zero, smul_zero]
      rw [Finset.sum_eq_zero hzero, norm_zero]; exact Real.sqrt_nonneg _
    · have hSv_pos : 0 < Sv := lt_of_le_of_ne hSv_nn (Ne.symm hSv0)
      have hτ_pos : 0 < τ i := lt_of_le_of_ne hτ_nn fun h ↦ by
        have hsq : τ i ^ 2 = 0 := by rw [← h]; ring
        rw [hτ_sq] at hsq
        exact (div_pos hSv_pos hsB_pos).ne' hsq
      have hsub_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖clipVec (τ i) v - v‖ ≤ ‖v‖ ^ 2 / τ i := by
        intro v
        rw [norm_sub_rev]
        by_cases hv : τ i ≤ ‖v‖
        · rw [norm_sub_clipVec hτ_nn hv, le_div_iff₀ hτ_pos]
          nlinarith [sq_nonneg (τ i)]
        · rw [clipVec_eq_self (le_of_not_ge hv), sub_self, norm_zero]
          positivity
      have hH_sum_le : ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j * ‖msg j - lam i‖ ^ 2 ≤
          Sv := by
        have hbij : ∑ j ∈ G.neighborFinset i.1 with j ∈ H, Etilde i.1 j * ‖msg j - lam i‖ ^ 2 =
            ∑ j ∈ S.erase i, Etilde i.1 j.1 * ‖lam j - lam i‖ ^ 2 := by
          refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j hj ↦ ?_)
            (fun j hj ↦ by
              dsimp only
              rw [hmsg ⟨j, (Finset.mem_filter.mp hj).2⟩
                ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hj).1)])
          · have hjn := Finset.mem_filter.mp hj
            have hadj := (G.mem_neighborFinset _ _).mp hjn.1
            refine Finset.mem_erase.mpr ⟨fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm,
              (mem_benignClosedNbrs G H i _).mpr (.inl hadj)⟩
          · rw [Finset.mem_erase, mem_benignClosedNbrs] at hj
            have hadj : G.Adj i.1 j.1 := hj.2.elim id fun h ↦ absurd h hj.1
            exact ⟨j.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩, rfl⟩
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S)
          fun _ _ _ ↦ mul_nonneg (hE_nn _ _) (sq_nonneg _)
      calc ‖∑ j ∈ G.neighborFinset i.1 with j ∈ H,
              Etilde i.1 j • (clipVec (τ i) (msg j - lam i) - (msg j - lam i))‖
          ≤ ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
              Etilde i.1 j * ‖clipVec (τ i) (msg j - lam i) - (msg j - lam i)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hE_nn _ _)])
        _ ≤ ∑ j ∈ G.neighborFinset i.1 with j ∈ H,
              Etilde i.1 j * (‖msg j - lam i‖ ^ 2 / τ i) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsub_le _) (hE_nn _ _)
        _ = (∑ j ∈ G.neighborFinset i.1 with j ∈ H,
              Etilde i.1 j * ‖msg j - lam i‖ ^ 2) / τ i := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Sv / τ i := div_le_div_of_nonneg_right hH_sum_le hτ_pos.le
        _ = Real.sqrt (sB * Sv) := by
            rw [← Real.sqrt_sq (div_nonneg hSv_nn hτ_pos.le), div_pow, hτ_sq]
            congr 1; field_simp [hsB_pos.ne', hSv_pos.ne']
  have hnorm_tot : ‖sccAggregate G H Etilde τ i (lam i) msg - lamBar‖ ^ 2 ≤ 4 * (sB * Sv) := by
    have htri : ‖sccAggregate G H Etilde τ i (lam i) msg - lamBar‖ ≤
        Real.sqrt (sB * Sv) + Real.sqrt (sB * Sv) := by
      rw [hdiff_eq]; exact (norm_add_le _ _).trans (add_le_add hnorm_byz hnorm_benign)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine hsq.trans_eq ?_
    rw [show Real.sqrt (sB * Sv) + Real.sqrt (sB * Sv) = 2 * Real.sqrt (sB * Sv) by ring,
      mul_pow, Real.sq_sqrt (mul_nonneg hsB_pos.le hSv_nn)]; ring
  let Var := ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2
  have hE_nn_S : ∀ j ∈ S, 0 ≤ E i j := fun j hj ↦ (benignAdjMatrix_pos_of_mem G H hE hpos hj).1.le
  have hSv_le_E : Sv ≤ ∑ j ∈ S, E i j * ‖lam j - lam i‖ ^ 2 := by
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases eq_or_ne j i with rfl | hji
    · dsimp only [E]; rw [benignAdjMatrix_diag]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hE_nn _ _)
    · have hadj : G.Adj i.1 j.1 :=
        ((mem_benignClosedNbrs G H i j).mp hj).elim id fun h ↦ absurd h hji
      dsimp only [E]
      rw [benignAdjMatrix_offDiag G H Etilde hji.symm, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
  have hE_sum_S : ∑ j ∈ S, E i j = 1 := by
    rw [← hE_row]; exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hlam_i_var : ‖lam i - lamBar‖ ^ 2 ≤ emin⁻¹ * Var := by
    have hiS : i ∈ S := self_mem_benignClosedNbrs G H i
    have h1 : E i i * ‖lam i - lamBar‖ ^ 2 ≤ Var :=
      Finset.single_le_sum (fun j hj ↦ mul_nonneg (hE_nn_S j hj) (sq_nonneg ‖lam j - lamBar‖)) hiS
    have h2 := mul_le_mul_of_nonneg_right (benignMinWeight_le_benignAdjMatrix G H hE_nn hiS)
      (sq_nonneg ‖lam i - lamBar‖)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr hemin_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hemin_pos.ne', one_mul] at h3
  have hSv_bound : Sv ≤ (2 * (1 + emin) / emin) * Var := by
    have hpt : ∑ j ∈ S, E i j * ‖lam j - lam i‖ ^ 2 ≤
        2 * Var + 2 * ‖lam i - lamBar‖ ^ 2 := by
      calc ∑ j ∈ S, E i j * ‖lam j - lam i‖ ^ 2
          ≤ ∑ j ∈ S, (2 * (E i j * ‖lam j - lamBar‖ ^ 2) +
              2 * ‖lam i - lamBar‖ ^ 2 * E i j) := Finset.sum_le_sum fun j hj ↦ by
            have htwo := two_mul_norm_add_sq (lam j - lamBar) (lamBar - lam i)
            rw [show (lam j - lamBar) + (lamBar - lam i) = lam j - lam i by abel,
              norm_sub_rev lamBar (lam i)] at htwo
            exact (mul_le_mul_of_nonneg_left htwo (hE_nn_S j hj)).trans_eq (by ring)
        _ = 2 * Var + 2 * ‖lam i - lamBar‖ ^ 2 * ∑ j ∈ S, E i j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * Var + 2 * ‖lam i - lamBar‖ ^ 2 := by rw [hE_sum_S, mul_one]
    calc Sv
        ≤ ∑ j ∈ S, E i j * ‖lam j - lam i‖ ^ 2 := hSv_le_E
      _ ≤ 2 * Var + 2 * ‖lam i - lamBar‖ ^ 2 := hpt
      _ ≤ 2 * Var + 2 * (emin⁻¹ * Var) := by gcongr
      _ = (2 * (1 + emin) / emin) * Var := by field_simp [hemin_pos.ne']; ring
  calc ‖sccAggregate G H Etilde τ i (lam i) msg - lamBar‖ ^ 2
      ≤ (4 * sB) * Sv := hnorm_tot.trans_eq (by ring)
    _ ≤ (4 * sB) * ((2 * (1 + emin) / emin) * Var) :=
        mul_le_mul_of_nonneg_left hSv_bound (mul_nonneg (by norm_num) hsB_pos.le)
    _ = (8 * sB * (1 + emin) / emin) * Var := by ring

/-- Appendix A-C (`\label{Definition1-SCC}` Case 1, repaired `S_i^c \ {i}` form): when
`‖\bar{λ}_i‖ ≤ C_i`, `∑_{arcClippedSet} E i j < 1`, and `S_i^c \ {i}` excludes `i`, `SCC(ARC)`
satisfies the contraction bound matching `\label{Definition1-SCC}`. -/
theorem lemma_sccArc_case1 {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (τ : ↥H → ℝ) (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (i : ↥H) (hB : ((G.neighborFinset i.1).filter (· ∉ H)).Nonempty)
    (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hτ : let y : ↥H → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) (b i) msg j.1
      τ i = sccIdealThreshold G H Etilde i y)
    (hs_lt : ∑ j ∈ arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) (b i) msg) lam,
      benignAdjMatrix G H Etilde i j < 1)
    (hlamBar : ‖∑ j ∈ benignClosedNbrs G H i, benignAdjMatrix G H Etilde i j • lam j‖ ≤
      arcThreshold (G.neighborFinset i.1) (b i) msg) :
    let E := benignAdjMatrix G H Etilde
    let S := benignClosedNbrs G H i
    let Sc := arcClippedSet G H i (arcThreshold (G.neighborFinset i.1) (b i) msg) lam
    let lamBar := ∑ j ∈ S, E i j • lam j
    let sB := ∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j
    let emin := benignMinWeight G H Etilde i
    ‖sccArcAggregate G H Etilde τ b i (lam i) msg - lamBar‖ ^ 2 ≤
      (8 * sB * (1 + emin) / emin + (∑ j ∈ Sc, E i j) / (1 - ∑ j ∈ Sc, E i j)) *
        ∑ j ∈ S, E i j * ‖lam j - lamBar‖ ^ 2 := by
  intro E S Sc lamBar sB emin
  let msgClip := arcClip (G.neighborFinset i.1) (b i) msg
  let y : ↥H → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = i then lam i else msgClip j.1
  have hE_nn : ∀ j ∈ S, 0 ≤ E i j := fun j hj ↦ (benignAdjMatrix_pos_of_mem G H hE hpos hj).1.le
  have hE_sum : ∑ j ∈ S, E i j = 1 := by
    rw [← benignAdjMatrix_row_sum G H hE hpos i]
    exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hbase : ‖sccAggregate G H Etilde τ i (lam i) msgClip - ∑ j ∈ S, E i j • y j‖ ^ 2 ≤
      (8 * sB * (1 + emin) / emin) * ∑ j ∈ S, E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2 := by
    have hmsg_y : ∀ j : ↥H, G.Adj i.1 j.1 → msgClip j.1 = y j := fun j hadj ↦ by
      have hne : j ≠ i := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm
      simp [y, hne]
    have hyi : y i = lam i := by simp [y]
    have hlamBar_y : ∑ j : ↥H, E i j • y j = ∑ j ∈ S, E i j • y j :=
      sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j • y j)
        (fun j hj ↦ by dsimp only [E]; rw [hj, zero_smul])
    have h := lemma_scc_contraction G H Etilde τ hE hpos i hB y msgClip hmsg_y hτ
    simpa only [hyi, hlamBar_y, E, S, sB, emin] using h
  have hsB_nn : 0 ≤ sB := Finset.sum_nonneg fun _ _ ↦ (Matrix.mem_rowStochastic_iff_sum.mp hE).1 _ _
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  rw [sccArcAggregate_def]
  exact lemma_agg_arc_case1 G H E (b i) i lam msg (sccAggregate G H Etilde τ i (lam i) msgClip)
    (8 * sB * (1 + emin) / emin) (by positivity) hmsg hE_nn hE_sum hs_lt hlamBar hbase

/-- Repaired global contraction constant for `SCC(ARC)` valid unconditionally for all `λ`. -/
noncomputable def sccArcContractionConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (b : ↥H → ℕ) : ℝ :=
  (Finset.univ : Finset ↥H).fold max (0 : ℝ) fun i ↦
    let sB := ∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j
    let emin := benignMinWeight G H Etilde i
    let rhoTilde := 8 * sB * (1 + emin) / emin
    let sUb := min (1 - emin) ((b i : ℝ) * benignNbrMaxWeight G H Etilde i)
    2 * rhoTilde * (6 + 4 * sUb / emin) + 2 * sUb * (2 + 2 * sUb / emin)

/-- Repaired unconditional `SCC(ARC)` contraction theorem (`\label{Definition1-SCC}`): holds for
all `λ` (without `‖\bar{λ}_i‖ ≤ C_i` or `E` doubly stochastic) whenever `(N_i \ H)` is nonempty,
`(N_i \ H).card ≤ b i`, and `2 * b i < N_i.card`. -/
theorem lemma_sccArc_repaired {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (Etilde : Matrix V V ℝ)
    (τ : ↥H → ℝ) (b : ↥H → ℕ) (hE : Etilde ∈ Matrix.rowStochastic ℝ V)
    (hpos : ∀ u v : V, 0 < Etilde u v ↔ G.Adj u v ∨ u = v)
    (hB : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).Nonempty)
    (hbyz : ∀ i : ↥H, ((G.neighborFinset i.1).filter (· ∉ H)).card ≤ b i)
    (hb_half : ∀ i : ↥H, 2 * b i < (G.neighborFinset i.1).card)
    (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin d)) (msg : V → EuclideanSpace ℝ (Fin d))
    (hmsg : ∀ j : ↥H, msg j.1 = lam j)
    (hτ : let y : ↥H → EuclideanSpace ℝ (Fin d) :=
        fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) (b i) msg j.1
      τ i = sccIdealThreshold G H Etilde i y) :
    let E := benignAdjMatrix G H Etilde
    let ρ := sccArcContractionConst G H Etilde b
    0 ≤ ρ ∧
    (∀ u v : ↥H, v ∈ benignClosedNbrs G H u → 0 < E u v ∧ E u v ≤ 1) ∧
    (∀ u v : ↥H, v ∉ benignClosedNbrs G H u → E u v = 0) ∧
    (∀ u : ↥H, ∑ v : ↥H, E u v = 1) ∧
    ‖sccArcAggregate G H Etilde τ b i (lam i) msg - ∑ j : ↥H, E i j • lam j‖ ^ 2 ≤
      ρ * ∑ j : ↥H, E i j * ‖lam j - ∑ k : ↥H, E i k • lam k‖ ^ 2 := by
  intro E ρ
  refine ⟨fold_max_zero_nonneg _ _, fun _ _ hv ↦ benignAdjMatrix_pos_of_mem G H hE hpos hv,
    fun _ _ hv ↦ benignAdjMatrix_zero_of_notMem G H Etilde hv,
    fun u ↦ benignAdjMatrix_row_sum G H hE hpos u, ?_⟩
  let S := benignClosedNbrs G H i
  let C := arcThreshold (G.neighborFinset i.1) (b i) msg
  let Sc := arcClippedSet G H i C lam
  let msgClip := arcClip (G.neighborFinset i.1) (b i) msg
  let y : ↥H → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = i then lam i else msgClip j.1
  let sB := ∑ j ∈ G.neighborFinset i.1 with j ∉ H, Etilde i.1 j
  let emin := benignMinWeight G H Etilde i
  let rhoTilde := 8 * sB * (1 + emin) / emin
  let sUb := min (1 - emin) ((b i : ℝ) * benignNbrMaxWeight G H Etilde i)
  have hE_nn := (Matrix.mem_rowStochastic_iff_sum.mp hE).1
  have hemin_pos : 0 < emin := benignMinWeight_pos G H Etilde hpos i
  have hE_min : ∀ j ∈ S, emin ≤ E i j := fun j hj ↦ benignMinWeight_le_benignAdjMatrix G H hE_nn hj
  have hE_sum : ∑ j ∈ S, E i j = 1 := by
    rw [← benignAdjMatrix_row_sum G H hE hpos i]
    exact (sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j) (fun _ h ↦ h)).symm
  have hsUb_nn : 0 ≤ sUb := by
    refine le_min ?_ (mul_nonneg (Nat.cast_nonneg _) (fold_max_zero_nonneg _ _))
    have hle1 := (benignAdjMatrix_pos_of_mem G H hE hpos (self_mem_benignClosedNbrs G H i)).2
    have hmin := hE_min i (self_mem_benignClosedNbrs G H i)
    linarith
  have hs_ub : ∑ j ∈ Sc, E i j ≤ sUb := by
    have hSc_sub : Sc ⊆ S := arcClippedSet_subset_benignClosedNbrs G H i C lam
    have h1 : ∑ j ∈ Sc, E i j ≤ 1 - emin := by
      let NH : Finset ↥H := Finset.univ.filter fun j : ↥H ↦ G.Adj i.1 j.1
      have hNH_card : (G.neighborFinset i.1).card - b i ≤ NH.card := by
        let Hnbr : Finset V := (G.neighborFinset i.1).filter (· ∈ H)
        have hbij : Hnbr.card = NH.card := Finset.card_bij (fun v hv ↦ ⟨v,
            (Finset.mem_filter.mp hv).2⟩)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hv).1⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (Finset.mem_filter.mp hj).2, j.2⟩, rfl⟩)
        have hbyz' : ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card ≤ b i := by
          convert hbyz i
        have hpart : Hnbr.card +
            ((G.neighborFinset i.1).filter (fun x ↦ ¬ x ∈ H)).card =
            (G.neighborFinset i.1).card :=
          Finset.card_filter_add_card_filter_not (s := G.neighborFinset i.1) (· ∈ H)
        omega
      have hSc_card : Sc.card ≤ b i := arcClippedSet_card_le G H i (b i) lam msg hmsg
      have hpos_rem : 0 < (NH \ Sc).card := by
        have hs1 := Finset.card_sdiff_add_card_inter NH Sc
        have hs2 : (NH ∩ Sc).card ≤ Sc.card := Finset.card_le_card Finset.inter_subset_right
        have hbh := hb_half i
        omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hpos_rem
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk₀
      have hk₀_S : k₀ ∈ S := (mem_benignClosedNbrs G H i k₀).mpr (.inl hk₀.1.2)
      have hsub_erase : Sc ⊆ S.erase k₀ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hk₀.2 (h ▸ hj), hSc_sub hj⟩
      calc ∑ j ∈ Sc, E i j
          ≤ ∑ j ∈ S.erase k₀, E i j := Finset.sum_le_sum_of_subset_of_nonneg hsub_erase
            fun j hj _ ↦ hemin_pos.le.trans (hE_min j (Finset.erase_subset _ _ hj))
        _ = 1 - E i k₀ := by rw [← hE_sum, Finset.sum_erase_eq_sub hk₀_S]
        _ ≤ 1 - emin := by linarith [hE_min k₀ hk₀_S]
    have h2 : ∑ j ∈ Sc, E i j ≤ (b i : ℝ) * benignNbrMaxWeight G H Etilde i := by
      have hSc_card : (Sc.card : ℝ) ≤ (b i : ℝ) := by
        exact_mod_cast arcClippedSet_card_le G H i (b i) lam msg hmsg
      calc ∑ j ∈ Sc, E i j
          ≤ ∑ _j ∈ Sc, benignNbrMaxWeight G H Etilde i := Finset.sum_le_sum fun j hj ↦ by
            have hadj := ((mem_arcClippedSet G H i j C lam).mp hj).1
            have hji : i ≠ j := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h)
            dsimp only [E]
            rw [benignAdjMatrix_offDiag G H Etilde hji, ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
            exact le_fold_max_zero _ _ (Finset.mem_filter.mpr
              ⟨(G.mem_neighborFinset _ _).mpr hadj, j.2⟩)
        _ = (Sc.card : ℝ) * benignNbrMaxWeight G H Etilde i := by simp
        _ ≤ (b i : ℝ) * benignNbrMaxWeight G H Etilde i :=
            mul_le_mul_of_nonneg_right hSc_card (fold_max_zero_nonneg _ _)
    exact le_min h1 h2
  have hbase : ‖sccAggregate G H Etilde τ i (lam i) msgClip - ∑ j ∈ S, E i j • y j‖ ^ 2 ≤
      rhoTilde * ∑ j ∈ S, E i j * ‖y j - ∑ k ∈ S, E i k • y k‖ ^ 2 := by
    have hmsg_y : ∀ j : ↥H, G.Adj i.1 j.1 → msgClip j.1 = y j := fun j hadj ↦ by
      have hne : j ≠ i := fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val h).symm
      simp [y, hne]
    have hyi : y i = lam i := by simp [y]
    have hlamBar_y : ∑ j : ↥H, E i j • y j = ∑ j ∈ S, E i j • y j :=
      sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j • y j)
        (fun j hj ↦ by dsimp only [E]; rw [hj, zero_smul])
    have h := lemma_scc_contraction G H Etilde τ hE hpos i (hB i) y msgClip hmsg_y hτ
    simpa only [hyi, hlamBar_y, E, S, sB, emin, rhoTilde] using h
  have hsB_nn : 0 ≤ sB := Finset.sum_nonneg fun _ _ ↦ hE_nn _ _
  have hrep := lemma_agg_arc_repaired G H E (b i) i lam msg
    (sccAggregate G H Etilde τ i (lam i) msgClip) rhoTilde emin sUb (by positivity) hemin_pos
    hsUb_nn hmsg hE_min hE_sum (hbyz i) (.inr (hb_half i)) hs_ub hbase
  have hlamBar_eq : ∑ j : ↥H, E i j • lam j = ∑ j ∈ S, E i j • lam j :=
    sum_benignClosedNbrs_eq G H Etilde i (fun j ↦ E i j • lam j)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_smul])
  have hvar_eq : ∑ j : ↥H, E i j * ‖lam j - ∑ k : ↥H, E i k • lam k‖ ^ 2 =
      ∑ j ∈ S, E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2 := by
    rw [hlamBar_eq]
    exact sum_benignClosedNbrs_eq G H Etilde i
      (fun j ↦ E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2)
      (fun j hj ↦ by dsimp only [E]; rw [hj, zero_mul])
  have hle_ρ : 2 * rhoTilde * (6 + 4 * sUb / emin) + 2 * sUb * (2 + 2 * sUb / emin) ≤ ρ :=
    le_fold_max_zero Finset.univ (fun k ↦
      let sBk := ∑ j ∈ G.neighborFinset k.1 with j ∉ H, Etilde k.1 j
      let emink := benignMinWeight G H Etilde k
      let rhoTildek := 8 * sBk * (1 + emink) / emink
      let sUbk := min (1 - emink) ((b k : ℝ) * benignNbrMaxWeight G H Etilde k)
      2 * rhoTildek * (6 + 4 * sUbk / emink) + 2 * sUbk * (2 + 2 * sUbk / emink))
      (Finset.mem_univ i)
  have hvar_nn : 0 ≤ ∑ j ∈ S, E i j * ‖lam j - ∑ k ∈ S, E i k • lam k‖ ^ 2 :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hemin_pos.le.trans (hE_min j hj)) (sq_nonneg _)
  rw [sccArcAggregate_def, hvar_eq, hlamBar_eq]
  exact hrep.trans (mul_le_mul_of_nonneg_right hle_ρ hvar_nn)

end SCCPropertyOne

end Papers.arxiv_2508_08658
