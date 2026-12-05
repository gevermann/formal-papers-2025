module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.PureColumnGen

/-!
# Column Generation with Harman–Pronzato Elimination and $\delta$-Stopping Bounds

Formalizes, under standard Lean axioms, column generation with Harman–Pronzato support pruning and
the $\delta$-stopping optimality-gap guarantee (`Exact_D_Optimal_Revision.tex`, Section 3.3
`\label{HPconstant}`, Algorithm 2 `\label{alg:column_generation}`, Theorem 3, and the
$\delta$-stopping criterion citing Ahipasaoglu–Sun–Todd (2008)) for `(MP)` and `(DMP)`:

- Top-$n_0$ violated-column selection (`violationOrderAux`, `topViolatedList`, `topViolated`) and
  restricted support properties (`restrictedPosSupport_subset`,
  `rank_submatrixCols_restrictedPosSupport`, `quadForm_eq_natCast_of_mem_restrictedPosSupport`,
  `isPrimalOptimal_submatrixCols_of_supp_subset`).
- State `HPColumnGenState`, `initHPColumnGenState`, `hpColumnGenStep`, `hpColumnGenStep_spec`,
  `hpColumnGen` (and core-initialized `hpColumnGen_of_rank_eq` from `initCoreWeights`), finite
  termination `hpColumnGen_terminates` (`< 2 ^ Fintype.card κ`), global KKT optimality
  `hpColumnGen_isKKTPair`, and the relational bound `relational_hpColumnGen_steps_lt`.
- $\delta$-primal feasibility (`IsDeltaPrimalFeasible`) and optimality-gap bounds
  `primalObj_sub_le_of_isDeltaPrimalFeasible`,
  `isDeltaPrimalFeasible_submatrixCols_of_pricingViolationOn_le`, and
  `primalObj_sub_le_of_pricingViolationOn_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

section HPColumnGeneration

/-- Total preorder on candidate indices ordering by descending dual violation
`col X i ⬝ᵥ (H *ᵥ col X i) - n` with ascending index tie-breaking. -/
def violationOrderAux {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (a b : κ) : Prop :=
  col X b ⬝ᵥ (H *ᵥ col X b) - (n : ℝ) < col X a ⬝ᵥ (H *ᵥ col X a) - (n : ℝ) ∨
    (col X b ⬝ᵥ (H *ᵥ col X b) - (n : ℝ) = col X a ⬝ᵥ (H *ᵥ col X a) - (n : ℝ) ∧ a ≤ b)

theorem violationOrder_isTotal {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Std.Total (violationOrderAux X H) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (col X b ⬝ᵥ (H *ᵥ col X b) - (n : ℝ))
        (col X a ⬝ᵥ (H *ᵥ col X a) - (n : ℝ)) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact (le_total a b).elim (fun hab ↦ Or.inl (Or.inr ⟨h, hab⟩))
        (fun hba ↦ Or.inr (Or.inr ⟨h.symm, hba⟩))
    · exact Or.inr (Or.inl h)⟩

theorem violationOrder_isTrans {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsTrans κ (violationOrderAux X H) :=
  ⟨fun _ _ _ hab hbc ↦ by
    rcases hab with h | ⟨_, l1⟩ <;> rcases hbc with h2 | ⟨_, l2⟩ <;>
      first | exact Or.inl (by linarith) | exact Or.inr ⟨by linarith, l1.trans l2⟩⟩

theorem violationOrder_antisymm {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Std.Antisymm (violationOrderAux X H) :=
  ⟨fun _ _ hab hba ↦ by
    rcases hab with h | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩ <;>
      first | linarith | exact le_antisymm l1 l2⟩

/-- Sorted list of dual-violating indices in `M_P` ordered by `violationOrderAux X H`. -/
noncomputable def topViolatedList {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_P : Finset κ) (H : Matrix (Fin n) (Fin n) ℝ) : List κ := by
  classical
  have _ := violationOrder_isTotal X H
  have _ := violationOrder_isTrans X H
  have _ := violationOrder_antisymm X H
  exact (M_P.filter (fun i ↦ 0 < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))).sort
    (violationOrderAux X H)

/-- Canonical selection of up to `n₀` elements in `M_P` maximizing `col X i ⬝ᵥ (H *ᵥ col X i) - n`
among all indices violating `col X i ⬝ᵥ (H *ᵥ col X i) - n > 0` (using `[LinearOrder κ]` for
tie-breaking). -/
noncomputable def topViolated {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_P : Finset κ) (n₀ : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) : Finset κ := by
  classical
  exact ((topViolatedList X M_P H).take n₀).toFinset

theorem topViolated_subset {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_P : Finset κ) (n₀ : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    topViolated X M_P n₀ H ⊆
      M_P.filter (fun i ↦ 0 < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) := by
  classical
  have _ := violationOrder_isTotal X H
  have _ := violationOrder_isTrans X H
  have _ := violationOrder_antisymm X H
  intro i hi
  exact (Finset.mem_sort (violationOrderAux X H)).mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem mem_topViolated_mem {n : ℕ} {κ : Type*} [LinearOrder κ]
    {X : Matrix (Fin n) κ ℝ} {M_P : Finset κ} {n₀ : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {i : κ} (hi : i ∈ topViolated X M_P n₀ H) :
    i ∈ M_P ∧ 0 < col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) :=
  Finset.mem_filter.mp (topViolated_subset X M_P n₀ H hi)

theorem topViolated_card_le {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_P : Finset κ) (n₀ : ℕ)
    (H : Matrix (Fin n) (Fin n) ℝ) : (topViolated X M_P n₀ H).card ≤ n₀ := by
  classical exact (List.toFinset_card_le _).trans (List.length_take_le n₀ _)

theorem topViolated_nonempty_of_pos {n : ℕ} {κ : Type*} [LinearOrder κ]
    {X : Matrix (Fin n) κ ℝ} {M_P : Finset κ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    {H : Matrix (Fin n) (Fin n) ℝ} (hz : 0 < pricingViolationOn X M_P H) :
    (topViolated X M_P n₀ H).Nonempty := by
  classical
  have _ := violationOrder_isTotal X H
  have _ := violationOrder_isTrans X H
  have _ := violationOrder_antisymm X H
  obtain ⟨i₀, hi₀, hpos₀⟩ := (pricingViolationOn_pos_iff X M_P H).mp hz
  have hi₀_mem : i₀ ∈ topViolatedList X M_P H :=
    (Finset.mem_sort (violationOrderAux X H)).mpr (Finset.mem_filter.mpr ⟨hi₀, hpos₀⟩)
  cases hL : topViolatedList X M_P H with
  | nil => simp [hL] at hi₀_mem
  | cons a _ =>
    refine ⟨a, ?_⟩
    rw [topViolated, List.mem_toFinset, hL]
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀.ne'
    simp

/-- Initial state for Harman–Pronzato column generation from any primal-feasible-support seed `u₀`
with `(fisherMatrix X u₀).PosDef`. -/
noncomputable def initHPColumnGenState {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) : HPColumnGenState X where
  pool := Finset.univ
  active := primalSupport u₀
  active_subset_pool := Finset.subset_univ _
  active_rank := rank_submatrixCols_primalSupport hu₀ hpd
  optimal_support_subset_pool := fun _ _ i _ ↦ Finset.mem_univ i

theorem restrictedPosSupport_subset {κ : Type*} [DecidableEq κ] (M_bar : Finset κ)
    (u_bar : M_bar → ℝ) : restrictedPosSupport M_bar u_bar ⊆ M_bar :=
  fun _ hi ↦ (mem_restrictedPosSupport_iff.mp hi).1

theorem rank_submatrixCols_restrictedPosSupport {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ}
    {u_bar : M_bar → ℝ} {H_bar : Matrix (Fin n) (Fin n) ℝ}
    (hkkt : IsKKTPair (submatrixCols X) u_bar H_bar) :
    (submatrixCols (M_bar := restrictedPosSupport M_bar u_bar) X).rank = n := by
  rw [rank_eq_iff_span_col_eq_top]
  have hspan := (fisherMatrix_posDef_iff_span_support_eq_top
    (submatrixCols (M_bar := M_bar) X) hkkt.nonneg).mp hkkt.fisherMatrix_posDef
  have hset : Set.range (col (submatrixCols (M_bar := restrictedPosSupport M_bar u_bar) X)) =
      col (submatrixCols (M_bar := M_bar) X) '' {i : M_bar | 0 < u_bar i} := by
    ext v
    simp only [Set.mem_range, col_submatrixCols, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦
        let ⟨hM, hp⟩ := mem_restrictedPosSupport_iff.mp i.2; ⟨⟨i.1, hM⟩, hp, hi⟩,
      fun ⟨i, hp, hi⟩ ↦ ⟨⟨i.1, mem_restrictedPosSupport_iff.mpr ⟨i.2, hp⟩⟩, hi⟩⟩
  rw [hset, hspan]

/-- Every point `i ∈ restrictedPosSupport M_bar u_bar` lies on the ellipsoid boundary
`col X i ⬝ᵥ (H_bar *ᵥ col X i) = n`. -/
theorem quadForm_eq_natCast_of_mem_restrictedPosSupport {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {M_bar : Finset κ}
    {u_bar : M_bar → ℝ} {H_bar : Matrix (Fin n) (Fin n) ℝ}
    (hkkt : IsKKTPair (submatrixCols X) u_bar H_bar)
    {i : κ} (hi : i ∈ restrictedPosSupport M_bar u_bar) :
    col X i ⬝ᵥ (H_bar *ᵥ col X i) = (n : ℝ) := by
  simpa only [col_submatrixCols] using
    hkkt.quadForm_eq_of_pos (mem_restrictedPosSupport_iff.mp hi).2

theorem isPrimalOptimal_submatrixCols_of_supp_subset {n : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {u_star : κ → ℝ}
    (hu_opt : IsPrimalOptimal X u_star) (hsupp : ∀ i : κ, 0 < u_star i → i ∈ S) :
    zeroExtend S (fun j : S ↦ u_star j.1) = u_star ∧
      IsPrimalOptimal (submatrixCols X) (fun j : S ↦ u_star j.1) := by
  let u_S : S → ℝ := fun j ↦ u_star j.1
  have hze : zeroExtend S u_S = u_star := by
    ext j; by_cases hj : j ∈ S
    · rw [zeroExtend_apply_mem S u_S hj]
    · rw [zeroExtend_apply_notMem S u_S hj]
      exact le_antisymm (hu_opt.isPrimalFeasible.nonneg j) (not_lt.mp fun hp ↦ hj (hsupp j hp))
  refine ⟨hze, (isPrimalOptimal_iff (submatrixCols (M_bar := S) X) u_S).mpr
    ⟨(isPrimalFeasible_zeroExtend_iff S u_S).mp (hze ▸ hu_opt.isPrimalFeasible),
     by rw [fisherMatrix_submatrixCols_eq_zeroExtend, hze]; exact hu_opt.posDef,
     fun v hv hpdv ↦ ?_⟩⟩
  rw [primalObj_submatrixCols_eq_zeroExtend, primalObj_submatrixCols_eq_zeroExtend, hze]
  exact hu_opt.primalObj_le ((isPrimalFeasible_zeroExtend_iff S v).mpr hv)
    (by rwa [← fisherMatrix_submatrixCols_eq_zeroExtend])

/-- One iteration of Harman–Pronzato column generation on `s : HPColumnGenState X`:
solves `(RMP)`–`(DRMP)` on `s.active`, forms `A_bar` and `I_bar`, sets `M_bar' = I_bar ∪ A_bar`,
computes `z = pricingViolationOn X s.pool H_bar`, and prunes `s.pool` via the Harman–Pronzato
threshold `harmanPronzatoConst n z`. -/
noncomputable def hpColumnGenStep {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (s : HPColumnGenState X) :
    HPColumnGenState X × (s.active → ℝ) × Matrix (Fin n) (Fin n) ℝ := by
  classical
  let sol := rmpKKTSolve X s.active s.active_rank
  have hkkt := rmpKKTSolve_isKKTPair X s.active s.active_rank
  let A_bar := restrictedPosSupport s.active sol.1
  let I_bar := topViolated X s.pool n₀ sol.2
  let z := pricingViolationOn X s.pool sol.2
  let J_bar := s.pool.filter (fun i ↦ harmanPronzatoConst n z ≤ col X i ⬝ᵥ (sol.2 *ᵥ col X i))
  have hz_nn : 0 ≤ z := pricingViolationOn_nonneg X s.pool sol.2
  have hM'_J : I_bar ∪ A_bar ⊆ J_bar := Finset.union_subset
    (fun i hi ↦ let ⟨hP, hv⟩ := mem_topViolated_mem hi
      Finset.mem_filter.mpr
        ⟨hP, by linarith [sub_harmanPronzatoConst_pos_of_sub_natCast_pos hz_nn hv]⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨s.active_subset_pool (restrictedPosSupport_subset _ _ hi),
      quadForm_eq_natCast_of_mem_restrictedPosSupport hkkt hi ▸
        harmanPronzatoConst_le_natCast n hz_nn⟩)
  have hsupp_J : ∀ u_star : κ → ℝ, IsPrimalOptimal X u_star →
      ∀ i : κ, 0 < u_star i → i ∈ J_bar := by
    intro u_star hu_opt i hi_pos
    have hi_P := s.optimal_support_subset_pool u_star hu_opt i hi_pos
    have hu_P_opt := (isPrimalOptimal_submatrixCols_of_supp_subset hu_opt
      (s.optimal_support_subset_pool u_star hu_opt)).2
    let X_P := submatrixCols (M_bar := s.pool) X
    have hM_bar_P := fisherMatrix_zeroExtendSub X s.active_subset_pool sol.1
    have hnot_lt : ¬ (col X_P ⟨i, hi_P⟩ ⬝ᵥ (sol.2 *ᵥ col X_P ⟨i, hi_P⟩) <
        harmanPronzatoConst n (pricingViolation X_P sol.2)) := fun hlt ↦
      hi_pos.ne' (eq_zero_of_isPrimalOptimal_of_lt_harmanPronzatoConst
        ((isPrimalFeasible_zeroExtendSub_iff s.active_subset_pool sol.1).mpr
          hkkt.isPrimalFeasible)
        (hM_bar_P ▸ hkkt.fisherMatrix_posDef) (hM_bar_P ▸ hkkt.inv_fisherMatrix_eq.symm)
        hu_P_opt hlt)
    rw [pricingViolation_submatrixCols, col_submatrixCols, not_lt] at hnot_lt
    exact Finset.mem_filter.mpr ⟨hi_P, hnot_lt⟩
  exact ({ pool := J_bar
           active := I_bar ∪ A_bar
           active_subset_pool := hM'_J
           active_rank := rank_submatrixCols_of_subset Finset.subset_union_right
             (rank_submatrixCols_restrictedPosSupport hkkt)
           optimal_support_subset_pool := hsupp_J }, sol.1, sol.2)

/-- Key loop invariants of one step `hpColumnGenStep`: pool containment `s'.pool ⊆ s.pool`,
strict `(RMP)` objective ascent when `0 < n₀` and `0 < pricingViolationOn X s.pool H_bar`, and
global KKT optimality of `(zeroExtend s.active u_bar, H_bar)` when the pricing violation is `0`. -/
theorem hpColumnGenStep_spec {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀) (s : HPColumnGenState X) :
    let step := hpColumnGenStep X n₀ s
    let s' := step.1
    let u_bar := step.2.1
    let H_bar := step.2.2
    s'.pool ⊆ s.pool ∧
      (0 < pricingViolationOn X s.pool H_bar →
        primalObj (submatrixCols X) u_bar <
          primalObj (submatrixCols X) (rmpKKTSolve X s'.active s'.active_rank).1) ∧
      (pricingViolationOn X s.pool H_bar = 0 →
        IsKKTPair X (zeroExtend s.active u_bar) H_bar) := by
  dsimp only
  let sol := rmpKKTSolve X s.active s.active_rank
  have hkkt := rmpKKTSolve_isKKTPair X s.active s.active_rank
  refine ⟨by classical dsimp only [hpColumnGenStep]; exact Finset.filter_subset _ _, ?_, ?_⟩
  · intro hz_pos
    obtain ⟨j, hjI⟩ := topViolated_nonempty_of_pos hn₀ hz_pos
    obtain ⟨_, hj_viol⟩ := mem_topViolated_mem hjI
    exact primalObj_lt_of_violated_mem hkkt
      (fun i hi_pos ↦ Finset.mem_union_right _ (mem_restrictedPosSupport_iff.mpr ⟨i.2, hi_pos⟩))
      (Finset.mem_union_left _ hjI) hj_viol
      (rmpKKTSolve_isKKTPair X (hpColumnGenStep X n₀ s).1.active
        (hpColumnGenStep X n₀ s).1.active_rank)
  · intro hz0
    obtain ⟨_, _, u_opt_full, _, hu_opt_full, _, _, _⟩ :=
      exists_unique_dualOptimal_and_primalOptimal (rank_eq_of_rank_submatrixCols s.active_rank)
    have hqf_pool := (pricingViolationOn_eq_zero_iff X s.pool sol.2).mp hz0
    let u_ext := zeroExtend s.active sol.1
    have hM_ext : fisherMatrix X u_ext = fisherMatrix (submatrixCols X) sol.1 :=
      (fisherMatrix_submatrixCols_eq_zeroExtend X s.active sol.1).symm
    have hpd_ext : (fisherMatrix X u_ext).PosDef := hM_ext ▸ hkkt.fisherMatrix_posDef
    let X_P := submatrixCols (M_bar := s.pool) X
    let u_ext_P : s.pool → ℝ := zeroExtendSub (M₂ := s.pool) sol.1
    have hM_P : fisherMatrix X_P u_ext_P = fisherMatrix X u_ext :=
      (fisherMatrix_zeroExtendSub X s.active_subset_pool sol.1).trans hM_ext.symm
    have hpool_opt : IsPrimalOptimal X_P u_ext_P := by
      rw [isPrimalOptimal_iff_quadForm_le X_P
        ((isPrimalFeasible_zeroExtendSub_iff s.active_subset_pool sol.1).mpr
          hkkt.isPrimalFeasible)
        (hM_P ▸ hpd_ext)]
      intro j; rw [col_submatrixCols, hM_P, hM_ext, hkkt.inv_fisherMatrix_eq]
      exact hqf_pool j.1 j.2
    obtain ⟨hze_full, hu_full_P_opt⟩ := isPrimalOptimal_submatrixCols_of_supp_subset hu_opt_full
      (s.optimal_support_subset_pool u_opt_full hu_opt_full)
    have hfull_le : primalObj X u_opt_full ≤ primalObj X u_ext := by
      rw [← hze_full, ← primalObj_submatrixCols_eq_zeroExtend X s.pool]
      refine (hpool_opt.primalObj_le hu_full_P_opt.isPrimalFeasible
        hu_full_P_opt.posDef).trans_eq ?_
      rw [primalObj_zeroExtendSub X s.active_subset_pool sol.1,
        primalObj_submatrixCols_eq_zeroExtend]
    have hu_ext_opt : IsPrimalOptimal X u_ext :=
      (isPrimalOptimal_iff X u_ext).mpr ⟨hkkt.isPrimalFeasible.zeroExtend, hpd_ext,
        fun v hv hpdv ↦ (hu_opt_full.primalObj_le hv hpdv).trans hfull_le⟩
    have hkw := (isPrimalOptimal_iff_quadForm_le X hkkt.isPrimalFeasible.zeroExtend hpd_ext).mp
      hu_ext_opt
    have hinv : (fisherMatrix X u_ext)⁻¹ = sol.2 := by rw [hM_ext, hkkt.inv_fisherMatrix_eq]
    rw [hinv] at hkw
    exact (pricingViolation_eq_zero_iff_isKKTPair_zeroExtend hkkt).mp
      ((pricingViolation_eq_zero_iff X sol.2).mpr hkw)

private lemma strictly_increasing_obj_card_lt_aux {n : ℕ} {κ : Type*} [NeZero n]
    [DecidableEq κ] (X : Matrix (Fin n) κ ℝ) (T : ℕ)
    (M : ℕ → Finset κ) (u : ∀ k, M k → ℝ) (H : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hkkt : ∀ k ≤ T, IsKKTPair (submatrixCols X) (u k) (H k))
    (hmono : ∀ i j : ℕ, i < j → j ≤ T →
      primalObj (submatrixCols X) (u i) < primalObj (submatrixCols X) (u j))
    {a b : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hlt : a < b) (hM : M a = M b) : False := by
  have hlt_obj := hmono a b hlt hb
  have hu_a_opt := ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal _ _ _).mp (hkkt a ha)).1
  have hu_b_opt := ((isKKTPair_iff_isPrimalOptimal_and_isDualOptimal _ _ _).mp (hkkt b hb)).1
  let e : M b ≃ M a :=
    ⟨fun j ↦ ⟨j.1, hM.symm ▸ j.2⟩, fun j ↦ ⟨j.1, hM ▸ j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hM_reind : ∀ {A B : Finset κ} (σ : A ≃ B) (_ : ∀ j, (σ j).1 = j.1) (w : B → ℝ),
      fisherMatrix (submatrixCols (M_bar := A) X) (fun j ↦ w (σ j)) =
        fisherMatrix (submatrixCols (M_bar := B) X) w := fun σ hσ w ↦ by
    rw [fisherMatrix_eq_sum_elemInfoMatrix, fisherMatrix_eq_sum_elemInfoMatrix]
    simp only [col_submatrixCols]
    have hc : (∑ j, w (σ j) • ProbabilityTheory.elemInfoMatrix (col X j.1)) =
        ∑ j, w (σ j) • ProbabilityTheory.elemInfoMatrix (col X (σ j).1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hσ j]
    exact hc.trans (Equiv.sum_comp σ
      (fun j ↦ w j • ProbabilityTheory.elemInfoMatrix (col X j.1)))
  have hfeas_reind : ∀ {A B : Finset κ} (σ : A ≃ B) (w : B → ℝ),
      IsPrimalFeasible w → IsPrimalFeasible (fun j ↦ w (σ j)) := fun σ w hw ↦ by
    rw [isPrimalFeasible_iff, Equiv.sum_comp σ w]
    exact ⟨hw.sum_eq_one, fun j ↦ hw.nonneg (σ j)⟩
  let u_a_on_b : M b → ℝ := fun j ↦ u a (e j)
  have hM_ab_eq := hM_reind e (fun _ ↦ rfl) (u a)
  have hobj_ab_eq : primalObj (submatrixCols X) u_a_on_b = primalObj (submatrixCols X) (u a) := by
    rw [primalObj_def, primalObj_def]; exact congrArg (fun N ↦ Real.log N.det) hM_ab_eq
  have hu_a_on_b_opt : IsPrimalOptimal (submatrixCols X) u_a_on_b := by
    refine (isPrimalOptimal_iff _ _).mpr
      ⟨hfeas_reind e (u a) hu_a_opt.isPrimalFeasible, hM_ab_eq ▸ hu_a_opt.posDef,
       fun v hv hpdv ↦ ?_⟩
    rw [hobj_ab_eq, primalObj_def, ← hM_reind e.symm (fun _ ↦ rfl) v, ← primalObj_def]
    exact hu_a_opt.primalObj_le (hfeas_reind e.symm v hv)
      (hM_reind e.symm (fun _ ↦ rfl) v ▸ hpdv)
  have heq_obj : primalObj (submatrixCols X) (u a) = primalObj (submatrixCols X) (u b) := by
    rw [← hobj_ab_eq, primalObj_def, hu_a_on_b_opt.fisherMatrix_eq hu_b_opt, ← primalObj_def]
  linarith

private lemma strictly_increasing_obj_card_lt {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [DecidableEq κ] (X : Matrix (Fin n) κ ℝ) (T : ℕ)
    (M : ℕ → Finset κ) (u : ∀ k, M k → ℝ) (H : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hkkt : ∀ k ≤ T, IsKKTPair (submatrixCols X) (u k) (H k))
    (hinc : ∀ k < T, primalObj (submatrixCols X) (u k) < primalObj (submatrixCols X) (u (k + 1))) :
    T < 2 ^ Fintype.card κ := by
  have hmono : ∀ i j : ℕ, i < j → j ≤ T →
      primalObj (submatrixCols X) (u i) < primalObj (submatrixCols X) (u j) := by
    intro i j hij hjT
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt_ij
      · exact hinc i (by omega)
      · exact (ih hlt_ij (by omega)).trans (hinc j (by omega))
  have hle := Fintype.card_le_of_injective (fun k : Fin (T + 1) ↦ M k.1) fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact strictly_increasing_obj_card_lt_aux X T M u H hkkt hmono
        (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) hlt hab
    · exact strictly_increasing_obj_card_lt_aux X T M u H hkkt hmono
        (Nat.lt_succ_iff.mp b.2) (Nat.lt_succ_iff.mp a.2) hgt hab.symm
  rw [Fintype.card_fin, Fintype.card_finset] at hle
  omega

/-- Iterative trajectory `hpColumnGenTraj` running `hpColumnGenStep` starting from `s₀`. -/
noncomputable def hpColumnGenTraj {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (s₀ : HPColumnGenState X) :
    ℕ → HPColumnGenState X
  | 0 => s₀
  | k + 1 => (hpColumnGenStep X n₀ (hpColumnGenTraj X n₀ s₀ k)).1

/-- Finite termination witness: starting from any `s₀ : HPColumnGenState X` and batch size
`0 < n₀`, Harman–Pronzato column generation hits zero restricted pricing violation
`pricingViolationOn X (hpColumnGenTraj X n₀ s₀ T).pool H_bar = 0` at some step
`T < 2 ^ Fintype.card κ`. -/
theorem hpColumnGen_exists_terminating_step {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] (X : Matrix (Fin n) κ ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (s₀ : HPColumnGenState X) :
    ∃ T : ℕ, T < 2 ^ Fintype.card κ ∧
      (∀ k < T, 0 < pricingViolationOn X (hpColumnGenTraj X n₀ s₀ k).pool
        (rmpKKTSolve X (hpColumnGenTraj X n₀ s₀ k).active
          (hpColumnGenTraj X n₀ s₀ k).active_rank).2) ∧
      pricingViolationOn X (hpColumnGenTraj X n₀ s₀ T).pool
        (rmpKKTSolve X (hpColumnGenTraj X n₀ s₀ T).active
          (hpColumnGenTraj X n₀ s₀ T).active_rank).2 = 0 := by
  let s := hpColumnGenTraj X n₀ s₀
  by_contra hnot
  push Not at hnot
  have hpos_all : ∀ k < 2 ^ Fintype.card κ,
      0 < pricingViolationOn X (s k).pool
        (rmpKKTSolve X (s k).active (s k).active_rank).2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      exact lt_of_le_of_ne (pricingViolationOn_nonneg X _ _)
        (Ne.symm (hnot k hk (fun j hj ↦ ih j hj (hj.trans hk))))
  let N := 2 ^ Fintype.card κ
  exact Nat.lt_irrefl N (strictly_increasing_obj_card_lt X N
    (fun k ↦ (s k).active)
    (fun k ↦ (rmpKKTSolve X (s k).active (s k).active_rank).1)
    (fun k ↦ (rmpKKTSolve X (s k).active (s k).active_rank).2)
    (fun k _ ↦ rmpKKTSolve_isKKTPair X (s k).active (s k).active_rank)
    (fun k hk ↦ (hpColumnGenStep_spec X hn₀ (s k)).2.1 (hpos_all k hk)))

/-- Concrete execution of Harman–Pronzato column generation: runs `hpColumnGenTraj` up to the first
terminating index `T` and returns `((zeroExtend s.active u_bar_star, H_bar_star), T)`. -/
noncomputable def hpColumnGenWithSteps {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef) :
    ((κ → ℝ) × Matrix (Fin n) (Fin n) ℝ) × ℕ :=
  let s₀ := initHPColumnGenState X u₀ hu₀ hpd
  let T := Nat.find (hpColumnGen_exists_terminating_step X hn₀ s₀)
  let sT := hpColumnGenTraj X n₀ s₀ T
  let sol := rmpKKTSolve X sT.active sT.active_rank
  ((zeroExtend sT.active sol.1, sol.2), T)

/-- Concrete Harman–Pronzato column generation output `(u_star, H_star)`. -/
noncomputable def hpColumnGen {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef) :
    (κ → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (hpColumnGenWithSteps X n₀ hn₀ u₀ hu₀ hpd).1

/-- Iteration count taken by Harman–Pronzato column generation (`hpColumnGen`). -/
noncomputable def hpColumnGenSteps {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef) : ℕ :=
  (hpColumnGenWithSteps X n₀ hn₀ u₀ hu₀ hpd).2

/-- **Finite Termination of Harman–Pronzato Column Generation**: `hpColumnGenSteps` is strictly
less than `2 ^ Fintype.card κ`. -/
theorem hpColumnGen_terminates {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef) :
    hpColumnGenSteps X n₀ hn₀ u₀ hu₀ hpd < 2 ^ Fintype.card κ :=
  (Nat.find_spec (hpColumnGen_exists_terminating_step X hn₀
    (initHPColumnGenState X u₀ hu₀ hpd))).1

/-- **Global Optimality of Harman–Pronzato Column Generation**: the output `(u_star, H_star)` of
`hpColumnGen` is a global KKT pair, hence primal optimal for `(MP)` and dual optimal for `(DMP)`. -/
theorem hpColumnGen_isKKTPair {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (n₀ : ℕ) (hn₀ : 0 < n₀)
    (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i) (hpd : (fisherMatrix X u₀).PosDef) :
    let out := hpColumnGen X n₀ hn₀ u₀ hu₀ hpd
    IsKKTPair X out.1 out.2 ∧ IsPrimalOptimal X out.1 ∧ IsDualOptimal X out.2 := by
  set s₀ := initHPColumnGenState X u₀ hu₀ hpd
  have hkkt := (hpColumnGenStep_spec X hn₀
    (hpColumnGenTraj X n₀ s₀ (Nat.find (hpColumnGen_exists_terminating_step X hn₀ s₀)))).2.2
    (Nat.find_spec (hpColumnGen_exists_terminating_step X hn₀ s₀)).2.2
  have hopt := (isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X _ _).mp hkkt
  exact ⟨hkkt, hopt.1, hopt.2⟩

/-- Harman–Pronzato column generation initialized directly from the `n`-column core weights
`initCoreWeights hX` for `hX : X.rank = n` (Algorithm 2 Line 4). -/
noncomputable def hpColumnGen_of_rank_eq {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] (n₀ : ℕ) (hn₀ : 0 < n₀) {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    (κ → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  hpColumnGen X n₀ hn₀ (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
    (fisherMatrix_initCoreWeights_posDef hX)

theorem hpColumnGen_of_rank_eq_def {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] (n₀ : ℕ) (hn₀ : 0 < n₀) {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    hpColumnGen_of_rank_eq n₀ hn₀ hX =
      hpColumnGen X n₀ hn₀ (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
        (fisherMatrix_initCoreWeights_posDef hX) := by
  unfold hpColumnGen_of_rank_eq; rfl

/-- Global primal-dual KKT optimality of `hpColumnGen_of_rank_eq n₀ hn₀ hX`. -/
theorem hpColumnGen_of_rank_eq_isKKTPair {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] (n₀ : ℕ) (hn₀ : 0 < n₀) {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    let out := hpColumnGen_of_rank_eq n₀ hn₀ hX
    IsKKTPair X out.1 out.2 ∧ IsPrimalOptimal X out.1 ∧ IsDualOptimal X out.2 :=
  hpColumnGen_isKKTPair X n₀ hn₀ (initCoreWeights hX)
    (isPrimalFeasible_initCoreWeights hX).nonneg (fisherMatrix_initCoreWeights_posDef hX)

/-- Finite termination of `hpColumnGen` initialized from `initCoreWeights hX`: strictly fewer
than `2 ^ Fintype.card κ` iterations. -/
theorem hpColumnGen_of_rank_eq_terminates {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] (n₀ : ℕ) (hn₀ : 0 < n₀) {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    hpColumnGenSteps X n₀ hn₀ (initCoreWeights hX)
      (isPrimalFeasible_initCoreWeights hX).nonneg
      (fisherMatrix_initCoreWeights_posDef hX) < 2 ^ Fintype.card κ :=
  hpColumnGen_terminates X n₀ hn₀ (initCoreWeights hX)
    (isPrimalFeasible_initCoreWeights hX).nonneg (fisherMatrix_initCoreWeights_posDef hX)

/-- **General Relational Finite-Termination Bound**: for any solver producing restricted KKT pairs
`(u_seq k, H_seq k)` on `M_seq k` and update `M_seq (k + 1) = I_seq k ∪ restrictedPosSupport
(M_seq k) (u_seq k)` with nonempty violated columns `I_seq k`, the restricted objective strictly
increases at every step `k < T` and `T < 2 ^ Fintype.card κ`. -/
theorem relational_hpColumnGen_steps_lt {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {T : ℕ} (M_seq : ℕ → Finset κ) (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ) (I_seq : ℕ → Finset κ)
    (hkkt : ∀ k ≤ T, IsKKTPair (submatrixCols X) (u_seq k) (H_seq k))
    (hI_ne : ∀ k < T, (I_seq k).Nonempty)
    (hI_viol : ∀ k < T, ∀ j ∈ I_seq k, 0 < col X j ⬝ᵥ (H_seq k *ᵥ col X j) - (n : ℝ))
    (hstep : ∀ k < T, M_seq (k + 1) = I_seq k ∪ restrictedPosSupport (M_seq k) (u_seq k)) :
    (∀ k < T, primalObj (submatrixCols X) (u_seq k) <
        primalObj (submatrixCols X) (u_seq (k + 1))) ∧ T < 2 ^ Fintype.card κ := by
  have hinc : ∀ k < T, primalObj (submatrixCols X) (u_seq k) <
      primalObj (submatrixCols X) (u_seq (k + 1)) := fun k hk ↦ by
    obtain ⟨j, hj⟩ := hI_ne k hk
    exact primalObj_lt_of_violated_mem (hkkt k hk.le)
      (fun i hi_pos ↦ (hstep k hk).symm ▸
        Finset.mem_union_right _ (mem_restrictedPosSupport_iff.mpr ⟨i.2, hi_pos⟩))
      ((hstep k hk).symm ▸ Finset.mem_union_left _ hj) (hI_viol k hk j hj) (hkkt (k + 1) hk)
  exact ⟨hinc, strictly_increasing_obj_card_lt X T M_seq u_seq H_seq hkkt hinc⟩

theorem isDeltaPrimalFeasible_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (δ : ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsDeltaPrimalFeasible X δ u H ↔
      IsPrimalFeasible u ∧ H.PosDef ∧ fisherMatrix X u = H⁻¹ ∧
        ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (1 + δ) * (n : ℝ) :=
  isDeltaPrimalFeasible_iff X δ u H

/-- **$\delta$-Approximate Optimality Gap Bound** (Ahipasaoglu–Sun–Todd, 2008): if `-1 < δ`,
`IsDeltaPrimalFeasible X δ u H`, and `IsPrimalOptimal X u_star`, then
`primalObj X u_star - primalObj X u ≤ n * Real.log (1 + δ)`; in particular, for `0 ≤ δ`,
`primalObj X u_star - primalObj X u ≤ n * δ`. -/
theorem primalObj_sub_le_of_isDeltaPrimalFeasible {n : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {δ : ℝ} (hδ : -1 < δ)
    {u u_star : κ → ℝ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsDeltaPrimalFeasible X δ u H) (hopt : IsPrimalOptimal X u_star) :
    primalObj X u_star - primalObj X u ≤ (n : ℝ) * Real.log (1 + δ) ∧
      (0 ≤ δ → primalObj X u_star - primalObj X u ≤ (n : ℝ) * δ) := by
  obtain ⟨_, hH_pd, hM_inv, hqf⟩ := (isDeltaPrimalFeasible_iff X δ u H).mp hu
  have h1δ_pos : 0 < 1 + δ := by linarith
  let H' : Matrix (Fin n) (Fin n) ℝ := (1 + δ)⁻¹ • H
  have hH'_feas : IsDualFeasible X H' := (isDualFeasible_iff X H').mpr
    ⟨hH_pd.smul (inv_pos.mpr h1δ_pos), fun i ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc (1 + δ)⁻¹ * (col X i ⬝ᵥ (H *ᵥ col X i))
          ≤ (1 + δ)⁻¹ * ((1 + δ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hqf i) (inv_pos.mpr h1δ_pos).le
        _ = (n : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul]⟩
  have hgap_le := primalObj_le_dualObj hopt.isPrimalFeasible hopt.posDef hH'_feas
  have hdual_H' : dualObj H' = primalObj X u + (n : ℝ) * Real.log (1 + δ) := by
    have hdet_H' : H'.det = (1 + δ)⁻¹ ^ n * H.det := by rw [Matrix.det_smul, Fintype.card_fin]
    have hlog_H' : Real.log H'.det = (n : ℝ) * Real.log ((1 + δ)⁻¹) + Real.log H.det := by
      rw [hdet_H', Real.log_mul (pow_ne_zero _ (inv_pos.mpr h1δ_pos).ne') hH_pd.det_pos.ne',
        Real.log_pow]
    have hobj_u : primalObj X u = -Real.log H.det := by
      rw [primalObj_def, hM_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.log_inv]
    rw [dualObj_eq_neg_log_det, hlog_H', Real.log_inv] at *; linarith
  refine ⟨by linarith, fun _ ↦ (by linarith : primalObj X u_star - primalObj X u ≤
    (n : ℝ) * Real.log (1 + δ)).trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos h1δ_pos]) (Nat.cast_nonneg n))⟩

/-- When `pricingViolationOn X s.pool H_bar ≤ n * δ` for restricted KKT `(u_bar, H_bar)`,
`zeroExtendSub u_bar` is `IsDeltaPrimalFeasible` on `submatrixCols (M_bar := s.pool) X`. -/
theorem isDeltaPrimalFeasible_submatrixCols_of_pricingViolationOn_le {n : ℕ} {κ : Type*}
    [NeZero n] [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ}
    (s : HPColumnGenState X) (δ : ℝ) {u_bar : s.active → ℝ}
    {H_bar : Matrix (Fin n) (Fin n) ℝ} (hkkt : IsKKTPair (submatrixCols X) u_bar H_bar)
    (hviol : pricingViolationOn X s.pool H_bar ≤ (n : ℝ) * δ) :
    IsDeltaPrimalFeasible (submatrixCols (M_bar := s.pool) X) δ (zeroExtendSub u_bar) H_bar :=
  (isDeltaPrimalFeasible_iff _ _ _ _).mpr
    ⟨(isPrimalFeasible_zeroExtendSub_iff s.active_subset_pool u_bar).mpr hkkt.isPrimalFeasible,
     hkkt.posDef,
     (fisherMatrix_zeroExtendSub X s.active_subset_pool u_bar).trans hkkt.fisherMatrix_eq_inv,
     fun i ↦ by rw [col_submatrixCols]; linarith [sub_le_pricingViolationOn X H_bar i.2]⟩

/-- **$\delta$-Stopping Optimality Gap on the Full Dataset**: if `0 ≤ δ` and
`pricingViolationOn X s.pool H_bar ≤ n * δ` for restricted KKT `(u_bar, H_bar)`, then
`u = zeroExtend s.active u_bar` is primal feasible on `κ` and satisfies
`primalObj X u_star - primalObj X u ≤ n * Real.log (1 + δ) ≤ n * δ`. -/
theorem primalObj_sub_le_of_pricingViolationOn_le {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} (s : HPColumnGenState X) {δ : ℝ} (hδ : 0 ≤ δ)
    {u_bar : s.active → ℝ} {H_bar : Matrix (Fin n) (Fin n) ℝ}
    (hkkt : IsKKTPair (submatrixCols X) u_bar H_bar)
    (hviol : pricingViolationOn X s.pool H_bar ≤ (n : ℝ) * δ)
    {u_star : κ → ℝ} (hu_opt : IsPrimalOptimal X u_star) :
    IsPrimalFeasible (zeroExtend s.active u_bar) ∧
      primalObj X u_star - primalObj X (zeroExtend s.active u_bar) ≤
        (n : ℝ) * Real.log (1 + δ) ∧
      primalObj X u_star - primalObj X (zeroExtend s.active u_bar) ≤ (n : ℝ) * δ := by
  obtain ⟨hze_full, hu_P_opt⟩ := isPrimalOptimal_submatrixCols_of_supp_subset hu_opt
    (s.optimal_support_subset_pool u_star hu_opt)
  have hgap := primalObj_sub_le_of_isDeltaPrimalFeasible (by linarith : (-1 : ℝ) < δ)
    (isDeltaPrimalFeasible_submatrixCols_of_pricingViolationOn_le s δ hkkt hviol) hu_P_opt
  rw [primalObj_zeroExtendSub X s.active_subset_pool u_bar,
    primalObj_submatrixCols_eq_zeroExtend, primalObj_submatrixCols_eq_zeroExtend, hze_full] at hgap
  exact ⟨hkkt.isPrimalFeasible.zeroExtend, hgap.1, hgap.2 hδ⟩

end HPColumnGeneration

end Papers.arxiv_2507_03210
