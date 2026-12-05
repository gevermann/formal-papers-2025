module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.CoordinateMatching
public import Papers.arxiv_2509_03464.Defs
public import Papers.arxiv_2509_03464.Density
public import Papers.arxiv_2509_03464.PyramidBoundaries

import Mathlib.Tactic.FinCases

/-!
# Classification of Winning Cop Sets and Multiple-Robber Capture in $\mathbb{Z}^n$

This module formalizes the Section 3 classification of winning cop sets in $\mathbb{Z}^n$ via
$\ell_1$-cone boundaries $W_{m,l}^\pm$ (`isWinningCopSet_iff_l1ConeBoundary`) and in
$\mathbb{Z}^2$ via pyramid boundaries $V_{m,l}^\pm$ (`isWinningCopSet_iff_pyramidBoundary_two`),
the multi-cop-per-vertex equivalence (`isWinningCopSet_iff_exists_config_range_subset`), the
countable and set-indexed multiple-robber capture theorems, and unconditional non-vacuity
witnesses on `expAxisCopSet` from Fontenot, Nguyen, and Olsen (`arXiv:2509.03464v1`).
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid
open scoped Function

/-! ### Section 3: Classification of Winning Cop Sets and Multiple Robbers -/

section ClassificationAndMultiRobber

private lemma not_robberFirstCaptures_of_forall_slack_lt {n : ℕ} {ι : Type*} (m : Fin n)
    (slack : (Fin n → ℤ) → ℤ)
    (hstep : ∀ ⦃x y : Fin n → ℤ⦄, (SimpleGraph.intLatticeGraph n).IsStepOrStay x y →
      slack y ≤ slack x + 1)
    (haxis : ∀ a : ℤ, slack (intAxisPoint n m a) = a)
    {c₀ : ι → Fin n → ℤ} (A : ℤ) (hbound : ∀ k : ι, slack (c₀ k) < A) :
    ¬ (SimpleGraph.intLatticeGraph n).RobberFirstCaptures c₀ (intAxisPoint n m A) := by
  refine SimpleGraph.not_robberFirstCaptures_of_invariant
    (fun t (c : ι → Fin n → ℤ) (r : Fin n → ℤ) ↦
      r = intAxisPoint n m (A + t) ∧ ∀ k : ι, slack (c k) < A + t)
    ⟨by simp, fun k ↦ by simpa using hbound k⟩
    (fun t c r ⟨hr, hlt⟩ ⟨k, hk⟩ ↦ by
      have h := hlt k; rw [hk, hr, haxis] at h; omega)
    (fun t c r ⟨hr, hlt⟩ ↦ ?_)
  refine ⟨intAxisPoint n m (A + ((t + 1 : ℕ) : ℤ)), .inr ?_, fun c' hc' ↦ ⟨rfl, fun k ↦ ?_⟩⟩
  · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, hr, intL1Dist_def,
      show intAxisPoint n m (A + ↑t) - intAxisPoint n m (A + ↑(t + 1)) =
        intAxisPoint n m (-1) by
        ext i; by_cases hi : i = m
        · subst hi; simp
        · simp [hi]]
    simp only [intL1Norm_intAxisPoint]; rfl
  · rw [SimpleGraph.isLegalCopStep_iff] at hc'
    have hs := hstep (hc' k); have hlt_k := hlt k; omega

private def l1Slack {n : ℕ} (m : Fin n) (x : Fin n → ℤ) : ℤ :=
  x m - ∑ i ∈ Finset.univ.erase m, ((x i).natAbs : ℤ)

private lemma l1Slack_step_le_add_one {n : ℕ} (m : Fin n) {x y : Fin n → ℤ}
    (hstep : (SimpleGraph.intLatticeGraph n).IsStepOrStay x y) :
    l1Slack m y ≤ l1Slack m x + 1 := by
  rw [SimpleGraph.isStepOrStay_iff] at hstep
  rcases hstep with rfl | hadj
  · omega
  · obtain ⟨j, heq, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    have hdiff_j : |x j - y j| ≤ 1 := habs.le
    by_cases hjm : j = m
    · subst hjm
      have hsum : ∑ i ∈ Finset.univ.erase j, ((y i).natAbs : ℤ) =
          ∑ i ∈ Finset.univ.erase j, ((x i).natAbs : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.ne_of_mem_erase hi)]
      have hle_j : y j ≤ x j + 1 := by have h1 := (abs_le.mp hdiff_j).1; omega
      simp only [l1Slack, hsum]; omega
    · have hym : y m = x m := (heq m (Ne.symm hjm)).symm
      have hjmem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩
      have htail : ∑ i ∈ (Finset.univ.erase m).erase j, ((y i).natAbs : ℤ) =
          ∑ i ∈ (Finset.univ.erase m).erase j, ((x i).natAbs : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [heq i (Finset.ne_of_mem_erase hi)]
      have hsplit_y := Finset.add_sum_erase (Finset.univ.erase m)
        (fun i ↦ ((y i).natAbs : ℤ)) hjmem
      have hsplit_x := Finset.add_sum_erase (Finset.univ.erase m)
        (fun i ↦ ((x i).natAbs : ℤ)) hjmem
      have hdiff_abs : ((x j).natAbs : ℤ) ≤ ((y j).natAbs : ℤ) + 1 := by
        simp only [Int.natCast_natAbs]; linarith [abs_sub_abs_le_abs_sub (x j) (y j)]
      simp only [l1Slack, ← hsplit_y, ← hsplit_x, htail, hym]; omega

private lemma l1Slack_intAxisPoint {n : ℕ} (m : Fin n) (a : ℤ) :
    l1Slack m (intAxisPoint n m a) = a := by
  have hsum : (∑ i ∈ Finset.univ.erase m, ((intAxisPoint n m a i).natAbs : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [intAxisPoint_apply_of_ne n a (Finset.ne_of_mem_erase hi), Int.natAbs_zero, Nat.cast_zero]
  simp only [l1Slack, intAxisPoint_apply_self, hsum, sub_zero]

private def lInfSlack {n : ℕ} (m : Fin n) (x : Fin n → ℤ) : ℤ :=
  x m - (((Finset.univ.erase m).sup fun i : Fin n ↦ (x i).natAbs : ℕ) : ℤ)

private lemma lInfSlack_step_le_add_one {n : ℕ} (m : Fin n) {x y : Fin n → ℤ}
    (hstep : (SimpleGraph.intLatticeGraph n).IsStepOrStay x y) :
    lInfSlack m y ≤ lInfSlack m x + 1 := by
  rw [SimpleGraph.isStepOrStay_iff] at hstep
  rcases hstep with rfl | hadj
  · omega
  · obtain ⟨j, heq, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    have hdiff_j : |x j - y j| ≤ 1 := habs.le
    by_cases hjm : j = m
    · subst hjm
      have hsup : (Finset.univ.erase j).sup (fun i ↦ (y i).natAbs) =
          (Finset.univ.erase j).sup (fun i ↦ (x i).natAbs) :=
        Finset.sup_congr rfl fun i hi ↦ by rw [heq i (Finset.ne_of_mem_erase hi)]
      have hle_j : y j ≤ x j + 1 := by have h1 := (abs_le.mp hdiff_j).1; omega
      simp only [lInfSlack, hsup]; omega
    · have hym : y m = x m := (heq m (Ne.symm hjm)).symm
      have hsup_le : (Finset.univ.erase m).sup (fun i ↦ (x i).natAbs) ≤
          (Finset.univ.erase m).sup (fun i ↦ (y i).natAbs) + 1 := by
        refine Finset.sup_le fun i hi ↦ ?_
        have hle_y : (y i).natAbs ≤ (Finset.univ.erase m).sup (fun k ↦ (y k).natAbs) :=
          Finset.le_sup (f := fun k ↦ (y k).natAbs) hi
        by_cases hij : i = j
        · subst hij
          have hsub : ((x i).natAbs : ℤ) ≤ ((y i).natAbs : ℤ) + 1 := by
            simp only [Int.natCast_natAbs]; linarith [abs_sub_abs_le_abs_sub (x i) (y i)]
          omega
        · rw [heq i hij]; omega
      simp only [lInfSlack, hym]; omega

private lemma lInfSlack_intAxisPoint {n : ℕ} (m : Fin n) (a : ℤ) :
    lInfSlack m (intAxisPoint n m a) = a := by
  have hsup : (Finset.univ.erase m).sup (fun i : Fin n ↦ (intAxisPoint n m a i).natAbs) = 0 := by
    rw [← Nat.le_zero]
    exact Finset.sup_le fun i hi ↦ by
      rw [intAxisPoint_apply_of_ne n a (Finset.ne_of_mem_erase hi), Int.natAbs_zero]
  simp only [lInfSlack, intAxisPoint_apply_self, hsup, Nat.cast_zero, sub_zero]

private lemma infinite_pos_of_config_boundary_escape {n : ℕ} {ι : Type*}
    (B : Fin n → ℕ → Set (Fin n → ℤ))
    (slack : Fin n → (Fin n → ℤ) → ℤ)
    (hstep : ∀ (m : Fin n) ⦃x y : Fin n → ℤ⦄,
      (SimpleGraph.intLatticeGraph n).IsStepOrStay x y → slack m y ≤ slack m x + 1)
    (haxis : ∀ (m : Fin n) (a : ℤ), slack m (intAxisPoint n m a) = a)
    (hmem_B : ∀ (m : Fin n) (x : Fin n → ℤ), 0 ≤ slack m x → x ∈ B m (slack m x).toNat)
    {C : Set (Fin n → ℤ)} {c₀ : ι → Fin n → ℤ} (hrange : Set.range c₀ ⊆ C)
    (hwin : (SimpleGraph.intLatticeGraph n).IsWinningCopConfig c₀)
    (m : Fin n) :
    {a : ℕ | (C ∩ B m a).Nonempty}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let A : ℕ := hfin.toFinset.sup id + 1
  have hdisj : ∀ a : ℕ, A ≤ a → C ∩ B m a = ∅ := by
    intro a ha; by_contra hne
    have hmem : a ∈ hfin.toFinset := by simpa using Set.nonempty_iff_ne_empty.mpr hne
    have hle : a ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  have hlt : ∀ x ∈ C, slack m x < A := by
    intro x hx; by_contra! hle
    have hne : (C ∩ B m (slack m x).toNat).Nonempty := ⟨x, hx, hmem_B m x (by omega)⟩
    rw [hdisj (slack m x).toNat (by omega)] at hne
    exact Set.not_nonempty_empty hne
  exact not_robberFirstCaptures_of_forall_slack_lt m (slack m)
    (fun _ _ h ↦ hstep m h) (haxis m) (A : ℤ)
    (fun k ↦ hlt (c₀ k) (hrange ⟨k, rfl⟩)) (hwin (intAxisPoint n m A))

private lemma infinite_neg_of_config_pos {n : ℕ} {ι : Type*}
    (BPos BNeg : Fin n → ℕ → Set (Fin n → ℤ))
    (hsym : ∀ (m : Fin n) (a : ℕ) (x : Fin n → ℤ), -x ∈ BPos m a ↔ x ∈ BNeg m a)
    (hpos : ∀ {D : Set (Fin n → ℤ)} {d₀ : ι → Fin n → ℤ},
      Set.range d₀ ⊆ D → (SimpleGraph.intLatticeGraph n).IsWinningCopConfig d₀ →
      ∀ m : Fin n, {a : ℕ | (D ∩ BPos m a).Nonempty}.Infinite)
    {C : Set (Fin n → ℤ)} {c₀ : ι → Fin n → ℤ} (hrange : Set.range c₀ ⊆ C)
    (hwin : (SimpleGraph.intLatticeGraph n).IsWinningCopConfig c₀)
    (m : Fin n) :
    {b : ℕ | (C ∩ BNeg m b).Nonempty}.Infinite := by
  let negC : Set (Fin n → ℤ) := (SimpleGraph.intLatticeNegIso n) '' C
  let negc₀ : ι → Fin n → ℤ := (SimpleGraph.intLatticeNegIso n) ∘ c₀
  have hrange_neg : Set.range negc₀ ⊆ negC := by
    rintro _ ⟨k, rfl⟩; exact ⟨c₀ k, hrange ⟨k, rfl⟩, rfl⟩
  have hwin_neg : (SimpleGraph.intLatticeGraph n).IsWinningCopConfig negc₀ :=
    (SimpleGraph.intLatticeNegIso n).isWinningCopConfig_iff.mpr hwin
  have hinf_neg := hpos hrange_neg hwin_neg m
  have heq : {b : ℕ | (C ∩ BNeg m b).Nonempty} = {a : ℕ | (negC ∩ BPos m a).Nonempty} := by
    ext b
    simp only [Set.mem_ofPred_eq, negC, Set.inter_nonempty_iff_exists_left]
    constructor
    · rintro ⟨x, hxC, hxb⟩; exact ⟨-x, ⟨x, hxC, by simp⟩, (hsym m b x).mpr hxb⟩
    · rintro ⟨y, ⟨x, hxC, hxy⟩, hyb⟩
      have hneg : y = -x := by simpa using hxy.symm
      subst hneg; exact ⟨x, hxC, (hsym m b x).mp hyb⟩
  rw [heq]; exact hinf_neg

private lemma infinite_l1ConeBoundary_of_isWinningCopConfig {n : ℕ} {ι : Type*}
    {C : Set (Fin n → ℤ)} {c₀ : ι → Fin n → ℤ} (hrange : Set.range c₀ ⊆ C)
    (hwin : (SimpleGraph.intLatticeGraph n).IsWinningCopConfig c₀) :
    ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite := by
  have hpos : ∀ {D : Set (Fin n → ℤ)} {d₀ : ι → Fin n → ℤ},
      Set.range d₀ ⊆ D → (SimpleGraph.intLatticeGraph n).IsWinningCopConfig d₀ →
      ∀ m : Fin n, {a : ℕ | (D ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite := by
    intro D d₀ hrd hd m
    refine infinite_pos_of_config_boundary_escape (l1ConeBoundaryPos n) l1Slack
      l1Slack_step_le_add_one l1Slack_intAxisPoint (fun m x hx ↦ ?_) hrd hd m
    rw [mem_l1ConeBoundaryPos_iff]
    have htoNat : ((l1Slack m x).toNat : ℤ) = l1Slack m x := Int.toNat_of_nonneg hx
    rw [htoNat, l1Slack]; omega
  intro m
  exact ⟨hpos hrange hwin m, infinite_neg_of_config_pos (l1ConeBoundaryPos n) (l1ConeBoundaryNeg n)
    (fun _ _ _ ↦ neg_mem_l1ConeBoundaryPos_iff) hpos hrange hwin m⟩

/-- Every winning cop set `C` in `SimpleGraph.intLatticeGraph n` intersects infinitely many
positive and infinitely many negative $\ell_1$-cone boundaries $W_{m,a}^\pm$ along every axis
`m`. -/
theorem isWinningCopSet_imp_infinite_l1ConeBoundary {n : ℕ}
    {C : Set (Fin n → ℤ)} (hwin : (SimpleGraph.intLatticeGraph n).IsWinningCopSet C) :
    ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite :=
  infinite_l1ConeBoundary_of_isWinningCopConfig (by rintro _ ⟨x, rfl⟩; exact x.2) hwin

/-- Every winning cop set `C` in `SimpleGraph.intLatticeGraph n` (`2 ≤ n`) intersects infinitely
many positive and infinitely many negative pyramid boundaries $V_{m,a}^\pm$ along every axis
`m`. -/
theorem isWinningCopSet_imp_infinite_pyramidBoundary {n : ℕ} (hn : 2 ≤ n)
    {C : Set (Fin n → ℤ)} (hwin : (SimpleGraph.intLatticeGraph n).IsWinningCopSet C) :
    ∀ m : Fin n,
      {a : ℕ | (C ∩ pyramidBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ pyramidBoundaryNeg n m b).Nonempty}.Infinite := by
  have hrange : Set.range (Subtype.val : C → Fin n → ℤ) ⊆ C := by
    rintro _ ⟨x, rfl⟩; exact x.2
  have hpos : ∀ {D : Set (Fin n → ℤ)} {d₀ : C → Fin n → ℤ},
      Set.range d₀ ⊆ D → (SimpleGraph.intLatticeGraph n).IsWinningCopConfig d₀ →
      ∀ m : Fin n, {a : ℕ | (D ∩ pyramidBoundaryPos n m a).Nonempty}.Infinite := by
    intro D d₀ hrd hd m
    refine infinite_pos_of_config_boundary_escape (pyramidBoundaryPos n) lInfSlack
      lInfSlack_step_le_add_one lInfSlack_intAxisPoint (fun m x hx ↦ ?_) hrd hd m
    let S : Finset (Fin n) := Finset.univ.erase m
    have hS_ne : S.Nonempty := by
      have hcard : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
      have heq := Finset.card_erase_add_one (Finset.mem_univ m)
      exact Finset.card_pos.mp (by dsimp [S]; omega)
    obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun i : Fin n ↦ (x i).natAbs)
    have hsup_eq : S.sup (fun i : Fin n ↦ (x i).natAbs) = (x i₀).natAbs := by
      rw [← Finset.sup'_eq_sup hS_ne, hi₀_eq]
    have htoNat : ((lInfSlack m x).toNat : ℤ) = lInfSlack m x := Int.toNat_of_nonneg hx
    have hslack : lInfSlack m x = x m - ((x i₀).natAbs : ℤ) := by
      dsimp [lInfSlack]
      rw [show (Finset.univ.erase m).sup (fun i ↦ (x i).natAbs) = (x i₀).natAbs from hsup_eq]
    rw [mem_pyramidBoundaryPos_iff, htoNat]
    refine ⟨fun i him ↦ ?_, i₀, Finset.ne_of_mem_erase hi₀S, ?_⟩
    · have hle_sup : ((x i).natAbs : ℤ) ≤ ((x i₀).natAbs : ℤ) := Int.ofNat_le.mpr <| by
        rw [← hsup_eq]
        exact Finset.le_sup (f := fun k ↦ (x k).natAbs)
          (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩)
      omega
    · omega
  intro m
  exact ⟨hpos hrange hwin m,
    infinite_neg_of_config_pos (pyramidBoundaryPos n) (pyramidBoundaryNeg n)
    (fun _ _ _ ↦ neg_mem_pyramidBoundaryPos_iff) hpos hrange hwin m⟩

/-- On any locally finite simple graph `G`, a winning multi-robber decomposition yields a
finite capture horizon `t` for each robber `k`. -/
theorem exists_finite_horizon_of_isWinningMultiRobberSet {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {C : Set V} {κ : Type*} {r₀ : κ → V}
    (h : IsWinningMultiRobberSet G C r₀) :
    ∃ sub : κ → Set V,
      (∀ k : κ, sub k ⊆ C) ∧
      Pairwise (Disjoint on sub) ∧
      ∀ k : κ, ∃ t : ℕ, G.RobberFirstCapturesIn t (Subtype.val : sub k → V) (r₀ k) := by
  obtain ⟨sub, hsub, hdisj, hcap⟩ := h
  exact ⟨sub, hsub, hdisj, fun k ↦ SimpleGraph.robberFirstCaptures_iff_exists_in.mp (hcap k)⟩

/-- On any locally finite simple graph `G`, a winning multi-robber decomposition for a finite
index type `κ` admits a single uniform capture horizon `T` across all robbers. -/
theorem exists_uniform_horizon_of_isWinningMultiRobberSet {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {C : Set V} {κ : Type*} [Finite κ] {r₀ : κ → V}
    (h : IsWinningMultiRobberSet G C r₀) :
    ∃ sub : κ → Set V,
      (∀ k : κ, sub k ⊆ C) ∧
      Pairwise (Disjoint on sub) ∧
      ∃ T : ℕ, ∀ k : κ, G.RobberFirstCapturesIn T (Subtype.val : sub k → V) (r₀ k) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨sub, hsub, hdisj, hfin⟩ := exists_finite_horizon_of_isWinningMultiRobberSet G h
  choose tf htf using hfin
  refine ⟨sub, hsub, hdisj, Finset.univ.sup tf, fun k ↦ ?_⟩
  exact (htf k).mono (Finset.le_sup (Finset.mem_univ k))

private noncomputable def pickConeElem {n : ℕ} {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (p : Fin n × Bool) (B : ℕ) :
    { lx : ℕ × (Fin n → ℤ) //
      B < lx.1 ∧ lx.2 ∈ C ∧
      (if p.2 then lx.2 ∈ l1ConeBoundaryPos n p.1 lx.1
        else lx.2 ∈ l1ConeBoundaryNeg n p.1 lx.1) } := by
  classical
  cases hb : p.2
  · have hex := (hinf p.1).2.exists_gt B
    exact ⟨(hex.choose, hex.choose_spec.1.some), hex.choose_spec.2,
      hex.choose_spec.1.some_mem.1, by simp [hex.choose_spec.1.some_mem.2]⟩
  · have hex := (hinf p.1).1.exists_gt B
    exact ⟨(hex.choose, hex.choose_spec.1.some), hex.choose_spec.2,
      hex.choose_spec.1.some_mem.1, by simp [hex.choose_spec.1.some_mem.2]⟩

private noncomputable def coneSeq {n : ℕ} {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (target : ℕ → (Fin n × Bool) × ℕ) :
    ℕ → ℕ × ℕ × (Fin n → ℤ) :=
  Nat.rec
    (let cur := pickConeElem hinf (target 0).1 (target 0).2
     (intL1Norm cur.1.2, cur.1.1, cur.1.2))
    (fun t prev ↦
      let cur := pickConeElem hinf (target (t + 1)).1 (max (target (t + 1)).2 prev.1)
      (intL1Norm cur.1.2, cur.1.1, cur.1.2))

private lemma coneSeq_spec {n : ℕ} {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (target : ℕ → (Fin n × Bool) × ℕ) (t : ℕ) :
    (coneSeq hinf target t).1 = intL1Norm (coneSeq hinf target t).2.2 ∧
    (target t).2 < (coneSeq hinf target t).2.1 ∧
    (coneSeq hinf target t).2.1 ≤ (coneSeq hinf target t).1 ∧
    (coneSeq hinf target t).2.2 ∈ C ∧
    (if (target t).1.2 then (coneSeq hinf target t).2.2 ∈ l1ConeBoundaryPos n (target t).1.1
        (coneSeq hinf target t).2.1
      else (coneSeq hinf target t).2.2 ∈ l1ConeBoundaryNeg n (target t).1.1
        (coneSeq hinf target t).2.1) := by
  have hnorm_ge : ∀ (p : Fin n × Bool) (B : ℕ),
      (pickConeElem hinf p B).1.1 ≤ intL1Norm (pickConeElem hinf p B).1.2 := by
    intro p B; rcases p with ⟨i, b⟩
    have hmem := (pickConeElem hinf (i, b) B).2.2.2
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmem; exact l1ConeBoundaryNeg_intL1Norm_ge hmem
    · simp only [↓reduceIte] at hmem; exact l1ConeBoundaryPos_intL1Norm_ge hmem
  cases t with
  | zero =>
    dsimp [coneSeq]
    refine ⟨rfl, (pickConeElem hinf _ _).2.1, hnorm_ge _ _, (pickConeElem hinf _ _).2.2.1,
      (pickConeElem hinf _ _).2.2.2⟩
  | succ k =>
    dsimp [coneSeq]
    have hlt := (pickConeElem hinf (target (k + 1)).1
      (max (target (k + 1)).2 (coneSeq hinf target k).1)).2.1
    exact ⟨rfl, lt_of_le_of_lt (le_max_left _ _) hlt, hnorm_ge _ _,
      (pickConeElem hinf _ _).2.2.1, (pickConeElem hinf _ _).2.2.2⟩

private lemma coneSeq_strictMono_norm {n : ℕ} {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (target : ℕ → (Fin n × Bool) × ℕ) :
    StrictMono (fun t ↦ (coneSeq hinf target t).1) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hlt : max (target (k + 1)).2 (coneSeq hinf target k).1 <
      (coneSeq hinf target (k + 1)).2.1 := by
    dsimp [coneSeq]; exact (pickConeElem hinf _ _).2.1
  exact lt_of_le_of_lt (le_max_right _ _)
    (lt_of_lt_of_le hlt (coneSeq_spec hinf target (k + 1)).2.2.1)

private lemma coneSeq_point_injective {n : ℕ} {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (target : ℕ → (Fin n × Bool) × ℕ) :
    Function.Injective (fun t ↦ (coneSeq hinf target t).2.2) := by
  intro t₁ t₂ hEq
  have hnorm : (coneSeq hinf target t₁).1 = (coneSeq hinf target t₂).1 := by
    rw [(coneSeq_spec hinf target t₁).1, (coneSeq_spec hinf target t₂).1]
    exact congrArg intL1Norm hEq
  exact (coneSeq_strictMono_norm hinf target).injective hnorm

/-- **Multiple-robber capture for $\ell_1$-cone boundaries**: if `1 ≤ n` and `C` intersects
infinitely many positive and negative $\ell_1$-cone boundaries along every axis, then `C` wins
against any countable family of robbers `r₀ : κ → Fin n → ℤ` via pairwise disjoint cop subsets. -/
theorem isWinningMultiRobberSet_of_infinite_l1ConeBoundary {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    {κ : Type*} [Countable κ] (r₀ : κ → Fin n → ℤ) :
    IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph n) C r₀ := by
  classical
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat (κ × Fin n × Bool)
  let target : ℕ → (Fin n × Bool) × ℕ := fun t ↦
    if h : ∃ x : κ × Fin n × Bool, idx x = t then (h.choose.2, intL1Norm (r₀ h.choose.1))
    else ((⟨0, hn⟩, true), 0)
  have htarget : ∀ (k : κ) (p : Fin n × Bool),
      target (idx (k, p)) = (p, intL1Norm (r₀ k)) := by
    intro k p
    have hex : ∃ x : κ × Fin n × Bool, idx x = idx (k, p) := ⟨(k, p), rfl⟩
    have hch : hex.choose = (k, p) := hidx hex.choose_spec
    simp only [target, hex, ↓reduceDIte, hch]
  let seq := coneSeq hinf target
  let sub : κ → Set (Fin n → ℤ) := fun k ↦ Set.range fun p : Fin n × Bool ↦ (seq (idx (k, p))).2.2
  refine ⟨sub, ?_, ?_, ?_⟩
  · intro k x hx; obtain ⟨p, rfl⟩ := hx; exact (coneSeq_spec hinf target (idx (k, p))).2.2.2.1
  · intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    exact hne (congrArg Prod.fst (hidx (coneSeq_point_injective hinf target hEq.symm)))
  · intro k
    let f : Fin n × Bool → sub k := fun p ↦ ⟨(seq (idx (k, p))).2.2, p, rfl⟩
    have hinj : Function.Injective f := by
      intro p₁ p₂ hEq
      have hval : (seq (idx (k, p₁))).2.2 = (seq (idx (k, p₂))).2.2 := congrArg Subtype.val hEq
      exact congrArg Prod.snd (hidx (coneSeq_point_injective hinf target hval))
    have hcone : ∀ p : Fin n × Bool, InL1Cone p.1 p.2 ((Subtype.val ∘ f) p) (r₀ k) := by
      intro p
      have hspec := coneSeq_spec hinf target (idx (k, p))
      rw [htarget k p] at hspec
      obtain ⟨_, hlt, _, _, hmem⟩ := hspec
      cases hp : p.2
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hmem
        exact inL1Cone_false_of_l1ConeBoundaryNeg hmem hlt.le
      · simp only [hp, ↓reduceIte] at hmem
        exact inL1Cone_true_of_l1ConeBoundaryPos hmem hlt.le
    exact (robberFirstCaptures_of_forall_inL1Cone hn (Subtype.val ∘ f) (r₀ k) hcone).comp hinj

/-- **Set-of-robbers capture for $\ell_1$-cone boundaries**: if `1 ≤ n` and `C` intersects
infinitely many positive and negative $\ell_1$-cone boundaries along every axis, then `C` wins
simultaneously against any set `R` of initial robber vertices in $\mathbb{Z}^n$. -/
theorem isWinningMultiRobberSet_set_of_infinite_l1ConeBoundary {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite)
    (R : Set (Fin n → ℤ)) :
    IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph n) C (Subtype.val : R → Fin n → ℤ) :=
  isWinningMultiRobberSet_of_infinite_l1ConeBoundary hn hinf (Subtype.val : R → Fin n → ℤ)

/-- **Multiple-robber capture in $\mathbb{Z}^2$** using the pyramid boundaries $V_{m,a}^\pm$. -/
theorem isWinningMultiRobberSet_of_infinite_pyramidBoundary_two {C : Set (Fin 2 → ℤ)}
    (hinf : ∀ m : Fin 2,
      {a : ℕ | (C ∩ pyramidBoundaryPos 2 m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ pyramidBoundaryNeg 2 m b).Nonempty}.Infinite)
    {κ : Type*} [Countable κ] (r₀ : κ → Fin 2 → ℤ) :
    IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph 2) C r₀ := by
  simp only [← l1ConeBoundaryPos_two_eq_pyramidBoundaryPos,
    ← l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg] at hinf
  exact isWinningMultiRobberSet_of_infinite_l1ConeBoundary (by decide) hinf r₀

/-- **Set-of-robbers capture in $\mathbb{Z}^2$** using the pyramid boundaries $V_{m,a}^\pm$. -/
theorem isWinningMultiRobberSet_set_of_infinite_pyramidBoundary_two {C : Set (Fin 2 → ℤ)}
    (hinf : ∀ m : Fin 2,
      {a : ℕ | (C ∩ pyramidBoundaryPos 2 m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ pyramidBoundaryNeg 2 m b).Nonempty}.Infinite)
    (R : Set (Fin 2 → ℤ)) :
    IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph 2) C (Subtype.val : R → Fin 2 → ℤ) :=
  isWinningMultiRobberSet_of_infinite_pyramidBoundary_two hinf (Subtype.val : R → Fin 2 → ℤ)

/-- Sufficient condition for a winning cop set via $\ell_1$-cone boundaries $W_{m,a}^\pm$ in every
dimension `1 ≤ n`. -/
theorem isWinningCopSet_of_infinite_l1ConeBoundary {n : ℕ} (hn : 1 ≤ n)
    {C : Set (Fin n → ℤ)}
    (hinf : ∀ m : Fin n,
      {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite) :
    (SimpleGraph.intLatticeGraph n).IsWinningCopSet C := by
  rw [SimpleGraph.isWinningCopSet_iff, SimpleGraph.isWinningCopConfig_iff]
  intro r₀
  obtain ⟨sub, hsub, _, hcap⟩ :=
    isWinningMultiRobberSet_of_infinite_l1ConeBoundary hn hinf (fun _ : Unit ↦ r₀)
  exact (hcap ()).comp (Set.inclusion_injective (hsub ()))

/-- **Classification of winning cop sets in $\mathbb{Z}^n$ via $\ell_1$-cone boundaries**:
for every dimension `1 ≤ n`, a cop set `C ⊆ ℤ^n` is winning if and only if `C` intersects
infinitely many positive and infinitely many negative $\ell_1$-cone boundaries $W_{m,a}^\pm$ along
every coordinate axis `m`. -/
theorem isWinningCopSet_iff_l1ConeBoundary {n : ℕ} (hn : 1 ≤ n) (C : Set (Fin n → ℤ)) :
    (SimpleGraph.intLatticeGraph n).IsWinningCopSet C ↔
      ∀ m : Fin n,
        {a : ℕ | (C ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
        {b : ℕ | (C ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite :=
  ⟨isWinningCopSet_imp_infinite_l1ConeBoundary, isWinningCopSet_of_infinite_l1ConeBoundary hn⟩

/-- **Multi-cop-per-vertex equivalence in $\mathbb{Z}^n$**: a vertex subset `C ⊆ ℤ^n` (`1 ≤ n`) is
a winning cop set (with one cop per vertex of `C`) if and only if some winning cop configuration
`c₀ : ι → Fin n → ℤ` has all cops supported in `C`. -/
theorem isWinningCopSet_iff_exists_config_range_subset {n : ℕ} (hn : 1 ≤ n)
    (C : Set (Fin n → ℤ)) :
    (SimpleGraph.intLatticeGraph n).IsWinningCopSet C ↔
      ∃ (ι : Type) (c₀ : ι → Fin n → ℤ),
        Set.range c₀ ⊆ C ∧ (SimpleGraph.intLatticeGraph n).IsWinningCopConfig c₀ :=
  ⟨fun hwin ↦ ⟨C, Subtype.val, by rintro _ ⟨x, rfl⟩; exact x.2, hwin⟩,
    fun ⟨_, _, hrange, hcfg⟩ ↦
      isWinningCopSet_of_infinite_l1ConeBoundary hn
        (infinite_l1ConeBoundary_of_isWinningCopConfig hrange hcfg)⟩

/-- **Classification of winning cop sets in $\mathbb{Z}^2$ via pyramid boundaries**: a cop set
`C ⊆ ℤ^2` is winning if and only if `C` intersects infinitely many positive and negative pyramid
boundaries $V_{m,a}^\pm$ along both coordinate axes `m : Fin 2`. -/
theorem isWinningCopSet_iff_pyramidBoundary_two (C : Set (Fin 2 → ℤ)) :
    (SimpleGraph.intLatticeGraph 2).IsWinningCopSet C ↔
      ∀ m : Fin 2,
        {a : ℕ | (C ∩ pyramidBoundaryPos 2 m a).Nonempty}.Infinite ∧
        {b : ℕ | (C ∩ pyramidBoundaryNeg 2 m b).Nonempty}.Infinite := by
  simp only [← l1ConeBoundaryPos_two_eq_pyramidBoundaryPos,
    ← l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg]
  exact isWinningCopSet_iff_l1ConeBoundary (by decide) C

end ClassificationAndMultiRobber

/-! ### Unconditional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness for the $\ell_1$-cone boundary classification: the
exponential axis configuration `expAxisCopSet n` intersects $W_{m, 2^{k+1}}^+$ and
$W_{m, 2^{k+1}}^-$ for every `k : ℕ` along every axis `m`. -/
theorem expAxisCopSet_infinite_l1ConeBoundary {n : ℕ} :
    ∀ m : Fin n,
      {a : ℕ | (expAxisCopSet n ∩ l1ConeBoundaryPos n m a).Nonempty}.Infinite ∧
      {b : ℕ | (expAxisCopSet n ∩ l1ConeBoundaryNeg n m b).Nonempty}.Infinite := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 ^ (k + 1)) := fun a b h ↦
    Nat.succ.inj (Nat.pow_right_injective (by decide : 1 < 2) h)
  intro m
  refine ⟨(Set.infinite_range_of_injective hinj).mono ?_,
    (Set.infinite_range_of_injective hinj).mono ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨intAxisPoint n m (2 ^ (k + 1) : ℤ),
      intAxisPoint_two_pow_mem_expAxisCopSet m (Nat.succ_pos k), ?_⟩
    rw [mem_l1ConeBoundaryPos_iff]
    have hsum : (∑ i ∈ Finset.univ.erase m,
        (((intAxisPoint n m (2 ^ (k + 1) : ℤ)) i).natAbs : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [intAxisPoint_apply_of_ne n (2 ^ (k + 1) : ℤ) (Finset.ne_of_mem_erase hi),
          Int.natAbs_zero, Nat.cast_zero]
    rw [hsum, intAxisPoint_apply_self]; norm_num
  · rintro _ ⟨k, rfl⟩
    refine ⟨-intAxisPoint n m (2 ^ (k + 1) : ℤ),
      neg_intAxisPoint_two_pow_mem_expAxisCopSet m (Nat.succ_pos k), ?_⟩
    rw [mem_l1ConeBoundaryNeg_iff]
    have hsum : (∑ i ∈ Finset.univ.erase m,
        (((-intAxisPoint n m (2 ^ (k + 1) : ℤ)) i).natAbs : ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Pi.neg_apply, intAxisPoint_apply_of_ne n (2 ^ (k + 1) : ℤ)
          (Finset.ne_of_mem_erase hi), neg_zero, Int.natAbs_zero, Nat.cast_zero]
    rw [hsum, Pi.neg_apply, intAxisPoint_apply_self]; norm_num

/-- Unconditional non-vacuity witness for the $2$-dimensional pyramid-boundary classification on
`expAxisCopSet 2`. -/
theorem expAxisCopSet_two_infinite_pyramidBoundary :
    ∀ m : Fin 2,
      {a : ℕ | (expAxisCopSet 2 ∩ pyramidBoundaryPos 2 m a).Nonempty}.Infinite ∧
      {b : ℕ | (expAxisCopSet 2 ∩ pyramidBoundaryNeg 2 m b).Nonempty}.Infinite := by
  simp only [← l1ConeBoundaryPos_two_eq_pyramidBoundaryPos,
    ← l1ConeBoundaryNeg_two_eq_pyramidBoundaryNeg]
  exact expAxisCopSet_infinite_l1ConeBoundary

/-- Unconditional non-vacuity witness for multiple-robber capture on `expAxisCopSet 3` against
all nonnegative points along coordinate axis `0`. -/
theorem expAxisCopSet_three_winningMultiRobberSet :
    IsWinningMultiRobberSet (SimpleGraph.intLatticeGraph 3) (expAxisCopSet 3)
      (fun k : ℕ ↦ intAxisPoint 3 0 k) :=
  isWinningMultiRobberSet_of_infinite_l1ConeBoundary (by decide)
    expAxisCopSet_infinite_l1ConeBoundary (fun k : ℕ ↦ intAxisPoint 3 0 k)

end NonVacuityWitnesses

end Papers.arxiv_2509_03464
