module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.Ultrahomogeneous

/-!
# Balanced Matrices, Cycle Decompositions, and Cofinality of Cycle Matrices

Formalizes the algebraic and categorical part of Section 4 (`\label{sec:amalgam-1}`, lines 460–555)
of Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

1. **Equi-summed, balanced, and cycle matrices**: `IsEquiSummed`, `IsBalanced`, `IsBalancedMor`,
   `cycleMatrix`, and **Lemma 4.1 (`\label{lem:MM-cycle}`,
   `IsEquiSummed.exists_cycle_decomposition`)**.
2. **Categories $\mathcal{M}_V$ and $\mathcal{C}_V$**: `BalancedPartMatrix V μ`,
   `BalancedPartMatrixHom`, `IsCyclePartMatrix`, and **Corollary 4.2 (`\label{cor:MM-cofinal}`,
   `isCofinalSubcat_isCyclePartMatrix`)**.
3. **Basic compatibility neighborhoods and $\pi$-lifts**: `partMorSet`, `matrixCompatSet`, and
   `IsPiLift` (see `Papers.«arxiv-2501.17098».MatrixTopologyAndLifts` for Proposition 4.3,
   Lemma 4.4, and Lemma 4.5).
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

private lemma sum_ite_eq_single {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) (f : α → ℝ) :
    (∑ a : α, if a = a₀ then f a else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀]; · simp
  · intro a _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sum_ite_eq_sum_filter {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (b : β) (g : α → ℝ) :
    (let _ := Classical.propDecidable; ∑ a : α, if f a = b then g a else 0) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), g a := by
  classical
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [h]

private lemma clopenPartition_meas_pos {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (P : ClopenPartition) (p : P.cells) :
    0 < ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hne0 := hfull.open_pos _ p.1.isClopen.isOpen (P.nonempty_cells p.1 p.2)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))

/-! ### 1. Equi-summed, Balanced, and Cycle Matrices -/

section Matrices

/-- A square real matrix `A` is *equi-summed* if all entries are nonnegative and every row sum
equals the corresponding column sum. -/
def IsEquiSummed {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = ∑ j, A j i

theorem isEquiSummed_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsEquiSummed A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = ∑ j, A j i := Iff.rfl

@[simp]
theorem isEquiSummed_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsEquiSummed A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = ∑ j, A j i := Iff.rfl

/-- A square real matrix `A` is *balanced* if it is equi-summed and its entries sum to `1`. -/
def IsBalanced {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  IsEquiSummed A ∧ ∑ i, ∑ j, A i j = 1

theorem isBalanced_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsBalanced A ↔ IsEquiSummed A ∧ ∑ i, ∑ j, A i j = 1 := Iff.rfl

@[simp]
theorem isBalanced_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsBalanced A ↔ IsEquiSummed A ∧ ∑ i, ∑ j, A i j = 1 := Iff.rfl

/-- A surjective index map `f : κ → ι` is a balanced matrix morphism from `B` to `A` if each entry
`A i i'` equals the sum of entries `B q q'` over the product fiber `f ⁻¹' {i} × f ⁻¹' {i'}`. -/
def IsBalancedMor {ι κ : Type*} [Fintype κ]
    (B : Matrix κ κ ℝ) (A : Matrix ι ι ℝ) (f : κ → ι) : Prop :=
  Function.Surjective f ∧
    ∀ i i', A i i' =
      let _ := Classical.propDecidable
      ∑ q, ∑ q', if f q = i ∧ f q' = i' then B q q' else 0

theorem isBalancedMor_iff_filter {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (B : Matrix κ κ ℝ) (A : Matrix ι ι ℝ) (f : κ → ι) :
    IsBalancedMor B A f ↔
      Function.Surjective f ∧
        ∀ i i', A i i' =
          ∑ q ∈ Finset.univ.filter (fun q ↦ f q = i),
            ∑ q' ∈ Finset.univ.filter (fun q' ↦ f q' = i'), B q q' := by
  classical
  refine and_congr_right fun _ ↦ forall₂_congr fun i i' ↦ ?_
  simp only [Finset.sum_filter]
  refine Iff.of_eq (congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_))
  by_cases hq : f q = i <;> simp [hq]

theorem isBalancedMor_id {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsBalancedMor A A id := by
  classical
  refine ⟨Function.surjective_id, fun i i' ↦ ?_⟩
  simp only [id_eq]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i']
    · simp
    · intro q' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro q _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem IsBalancedMor.comp {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    {C : Matrix μ μ ℝ} {B : Matrix κ κ ℝ} {A : Matrix ι ι ℝ}
    {g : κ → ι} {f : μ → κ} (hg : IsBalancedMor B A g) (hf : IsBalancedMor C B f) :
    IsBalancedMor C A (g ∘ f) := by
  classical
  have hg' := (isBalancedMor_iff_filter B A g).mp hg
  have hf' := (isBalancedMor_iff_filter C B f).mp hf
  refine (isBalancedMor_iff_filter C A (g ∘ f)).mpr ⟨hg.1.comp hf.1, fun i i' ↦ ?_⟩
  let C' : μ → μ → ℝ := fun r r' ↦ C r r'
  have hC : ∀ r r', C r r' = C' r r' := fun _ _ ↦ rfl
  have hpull_k : ∀ (P : Prop) [Decidable P] (F : κ → μ → ℝ),
      (if P then ∑ q' : κ, ∑ r : μ, F q' r else 0) = ∑ r : μ, if P then ∑ q' : κ, F q' r else 0 :=
    fun P _ F ↦ by
      split_ifs
      · exact Finset.sum_comm
      · simp
  have hpull : ∀ (P : Prop) [Decidable P] (F : μ → ℝ),
      (if P then ∑ r : μ, F r else 0) = ∑ r : μ, if P then F r else 0 :=
    fun P _ F ↦ by split_ifs <;> simp
  have hswap_outer : ∀ (F : κ → κ → μ → ℝ),
      (∑ q : κ, if g q = i then ∑ q' : κ, ∑ r : μ, F q q' r else 0) =
        ∑ r : μ, ∑ q : κ, if g q = i then ∑ q' : κ, F q q' r else 0 := by
    intro F; simp_rw [hpull_k]; rw [Finset.sum_comm]
  have hswap_inner : ∀ (F : κ → μ → ℝ),
      (∑ q' : κ, ∑ r' : μ, F q' r') = ∑ r' : μ, ∑ q' : κ, F q' r' :=
    fun _ ↦ Finset.sum_comm
  have hsingle : ∀ (q₀ : κ) (F : κ → ℝ),
      (∑ q : κ, if q₀ = q then F q else 0) = F q₀ := by
    intro q₀ F; simp_rw [eq_comm (a := q₀)]; exact sum_ite_eq_single q₀ F
  rw [hg'.2 i i']; simp only [Finset.sum_filter]
  simp_rw [hf'.2, Finset.sum_filter, hC]
  conv_lhs => simp only [hpull]
  rw [hswap_outer]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ∀ (q : κ),
      (if g q = i then ∑ q' : κ, ∑ r_1 : μ,
        if g q' = i' then if f r = q then if f r_1 = q' then C' r r_1 else 0 else 0 else 0
      else 0) =
      if f r = q then
        if g q = i then ∑ q' : κ, ∑ r_1 : μ,
          if g q' = i' then if f r_1 = q' then C' r r_1 else 0 else 0
        else 0
      else 0 := fun q ↦ by
    by_cases hfq : f r = q <;> simp [hfq]
  simp_rw [h1]
  rw [hsingle (f r)]
  by_cases hgr : g (f r) = i
  · simp only [Function.comp_apply, hgr, ↓reduceIte]
    refine (hswap_inner _).trans (Finset.sum_congr rfl fun r' _ ↦ ?_)
    have h2 : ∀ (q' : κ),
        (if g q' = i' then if f r' = q' then C' r r' else 0 else 0) =
          if f r' = q' then if g q' = i' then C' r r' else 0 else 0 := fun q' ↦ by
      by_cases hfq' : f r' = q' <;> simp [hfq']
    simp_rw [h2]
    exact hsingle (f r') _
  · simp [hgr]

private def nextFin {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k := ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩
private def prevFin {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.1 + (k - 1)) % k, Nat.mod_lt _ hk⟩

private def nextFinEquiv {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun := nextFin hk
  invFun := prevFin hk
  left_inv t := by
    ext; simp only [nextFin, prevFin]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_sub_cancel' hk,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
  right_inv t := by
    ext; simp only [nextFin, prevFin]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel hk,
      Nat.add_mod_right, Nat.mod_eq_of_lt t.2]

/-- The elementary cycle matrix supported on the directed cycle `c 0 → c 1 → ⋯ → c (k - 1) → c 0`
with constant edge weight `w`. -/
def cycleMatrix {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (c : Fin k → ι) (_hc : Function.Injective c) (w : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if ∃ t : Fin k, i = c t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ then w else 0

lemma cycleMatrix_eq_sum {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (c : Fin k → ι) (hc : Function.Injective c) (w : ℝ) (i j : ι) :
    cycleMatrix hk c hc w i j =
      ∑ t : Fin k, if i = c t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ then w else 0 := by
  simp only [cycleMatrix, Matrix.of_apply]; split_ifs with hex
  · obtain ⟨t₀, hi, hj⟩ := hex
    rw [Finset.sum_eq_single t₀]; · simp [hi, hj]
    · intro t _ hne; simp [hi, hc.ne hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · symm; exact Finset.sum_eq_zero fun t _ ↦ by
      have hnot : ¬ (i = c t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) := fun h ↦ hex ⟨t, h⟩
      simp [hnot]

lemma cycleMatrix_apply_step {ι : Type*} [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (c : Fin k → ι) (hc : Function.Injective c) (w : ℝ) (t : Fin k) :
    cycleMatrix hk c hc w (c t) (c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩) = w := by
  simp only [cycleMatrix, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨t, rfl, rfl⟩ h

theorem isEquiSummed_cycleMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 0 < k)
    (c : Fin k → ι) (hc : Function.Injective c) {w : ℝ} (hw : 0 ≤ w) :
    IsEquiSummed (cycleMatrix hk c hc w) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [cycleMatrix, Matrix.of_apply]; split_ifs <;> linarith
  · simp_rw [cycleMatrix_eq_sum hk c hc w]; rw [Finset.sum_comm]
    have hrow : (∑ t : Fin k, ∑ j : ι,
        if i = c t ∧ j = c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ then w else 0) =
        ∑ t : Fin k, if i = c t then w else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hi : i = c t <;> simp [hi]
    rw [hrow, Finset.sum_comm]
    have hcol : (∑ t : Fin k, ∑ j : ι,
        if j = c t ∧ i = c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩ then w else 0) =
        ∑ t : Fin k, if i = c (nextFinEquiv hk t) then w else 0 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [ite_and]; rw [sum_ite_eq_single (c t)]; rfl
    rw [hcol, (nextFinEquiv hk).sum_comp (fun t : Fin k ↦ if i = c t then w else 0)]

end Matrices

/-! ### 2. Cycle Decomposition of Equi-summed Matrices (Lemma 4.1) -/

section CycleDecomposition

/-- **Lemma 4.1 (`\label{lem:MM-cycle}`)**: Every equi-summed matrix `A` is a finite sum of cycle
matrices whose positive weights belong to the additive subgroup of `ℝ` generated by the entries
of `A`. -/
theorem IsEquiSummed.exists_cycle_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsEquiSummed A) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (hk : ∀ s, 0 < k s)
      (c : ∀ s, Fin (k s) → ι) (hc : ∀ s, Function.Injective (c s))
      (w : Fin m → ℝ),
      (∀ s, 0 < w s) ∧
      (∀ s, w s ∈ AddSubgroup.closure (Set.range fun p : ι × ι ↦ A p.1 p.2)) ∧
      A = ∑ s : Fin m, cycleMatrix (hk s) (c s) (hc s) (w s) := by
  classical
  let supportCard (M : Matrix ι ι ℝ) : ℕ :=
    (Finset.univ.filter (fun p : ι × ι ↦ M p.1 p.2 ≠ 0)).card
  suffices hmain : ∀ (N : ℕ) (M : Matrix ι ι ℝ), supportCard M ≤ N → IsEquiSummed M →
      ∃ (m : ℕ) (k : Fin m → ℕ) (hk : ∀ s, 0 < k s)
        (c : ∀ s, Fin (k s) → ι) (hc : ∀ s, Function.Injective (c s))
        (w : Fin m → ℝ),
        (∀ s, 0 < w s) ∧
        (∀ s, w s ∈ AddSubgroup.closure (Set.range fun p : ι × ι ↦ M p.1 p.2)) ∧
        M = ∑ s : Fin m, cycleMatrix (hk s) (c s) (hc s) (w s) from
    hmain (supportCard A) A le_rfl hA
  intro N; induction N with
  | zero =>
    intro M hcard _
    have hemp : Finset.univ.filter (fun p : ι × ι ↦ M p.1 p.2 ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨0, Fin.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0, Fin.elim0,
      fun s ↦ s.elim0, fun s ↦ s.elim0, ?_⟩
    ext i j; simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
    by_contra hne
    have hmem : (i, j) ∈ Finset.univ.filter (fun p : ι × ι ↦ M p.1 p.2 ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  | succ N ih =>
    intro M hcard hM
    let S : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι ↦ M p.1 p.2 ≠ 0)
    rcases S.eq_empty_or_nonempty with hemp | ⟨⟨i₀, j₀⟩, hij₀⟩
    · exact ih M (by simp [supportCard, S, hemp]) hM
    · have hi₀j₀_pos : 0 < M i₀ j₀ :=
        lt_of_le_of_ne (hM.1 i₀ j₀) (Finset.mem_filter.mp hij₀).2.symm
      let HasOut (v : ι) : Prop := ∃ u : ι, 0 < M v u
      have hstep : ∀ v : ι, HasOut v → ∃ u : ι, 0 < M v u ∧ HasOut u := by
        rintro v ⟨u, hvu⟩
        have hcol_pos : 0 < ∑ r : ι, M r u :=
          lt_of_lt_of_le hvu (Finset.single_le_sum (fun r _ ↦ hM.1 r u) (Finset.mem_univ v))
        have hrow_pos : 0 < ∑ r : ι, M u r := (hM.2 u).symm ▸ hcol_pos
        have hex_out : ∃ r : ι, 0 < M u r := by
          by_contra hall; push Not at hall
          have hzero : ∑ r : ι, M u r = 0 :=
            Finset.sum_eq_zero fun r _ ↦ le_antisymm (hall r) (hM.1 u r)
          linarith
        obtain ⟨r, hur⟩ := hex_out; exact ⟨u, hvu, r, hur⟩
      let walkSub : ℕ → { v : ι // HasOut v } :=
        Nat.rec ⟨i₀, j₀, hi₀j₀_pos⟩ fun _ prev ↦
          let h := hstep prev.1 prev.2; ⟨Classical.choose h, (Classical.choose_spec h).2⟩
      let walk : ℕ → ι := fun t ↦ (walkSub t).1
      have hwalk_pos : ∀ t : ℕ, 0 < M (walk t) (walk (t + 1)) := fun t ↦
        (Classical.choose_spec (hstep (walkSub t).1 (walkSub t).2)).1
      have hex_rep : ∃ b : ℕ, ∃ a < b, walk a = walk b := by
        by_contra hno
        have hinj : Function.Injective walk := fun a b hab ↦ by
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact absurd ⟨b, ⟨a, hlt, hab⟩⟩ hno
          · rfl
          · exact absurd ⟨a, ⟨b, hgt, hab.symm⟩⟩ hno
        have : Finite ℕ := Finite.of_injective walk hinj
        exact Set.infinite_univ (Set.toFinite (Set.univ : Set ℕ))
      let b : ℕ := Nat.find hex_rep
      have hb_spec : ∃ a < b, walk a = walk b := Nat.find_spec hex_rep
      let a : ℕ := Classical.choose hb_spec
      have hab : a < b := (Classical.choose_spec hb_spec).1
      have hwalk_ab : walk a = walk b := (Classical.choose_spec hb_spec).2
      have hb_min : ∀ t₂ < b, ∀ t₁ < t₂, walk t₁ ≠ walk t₂ :=
        fun t₂ ht₂ t₁ ht₁ heq ↦ Nat.find_min hex_rep ht₂ ⟨t₁, ht₁, heq⟩
      let k₀ : ℕ := b - a
      have hk₀ : 0 < k₀ := Nat.sub_pos_of_lt hab
      let c₀ : Fin k₀ → ι := fun t ↦ walk (a + t.1)
      have hc₀ : Function.Injective c₀ := fun t₁ t₂ heq ↦ by
        by_contra hne
        rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq_val | hgt
        · exact hb_min (a + t₂.1) (by omega) (a + t₁.1) (by omega) heq
        · exact hne (Fin.ext heq_val)
        · exact hb_min (a + t₁.1) (by omega) (a + t₂.1) (by omega) heq.symm
      have hc₀_pos : ∀ t : Fin k₀,
          0 < M (c₀ t) (c₀ ⟨(t.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩) := by
        intro t; have hstep_t := hwalk_pos (a + t.1)
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt t.2) with hlt | heq
        · simpa only [c₀, Nat.mod_eq_of_lt hlt, add_assoc] using hstep_t
        · have hmod : (t.1 + 1) % k₀ = 0 := by
            rw [← Nat.succ_eq_add_one, heq, Nat.mod_self]
          have hidx : a + t.1 + 1 = b := by omega
          have hc_next : c₀ ⟨(t.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩ = walk (a + t.1 + 1) := by
            simp only [c₀, hmod, add_zero, hidx, hwalk_ab]
          rw [hc_next]; exact hstep_t
      have : Nonempty (Fin k₀) := ⟨⟨0, hk₀⟩⟩
      let w₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin k₀ ↦ M (c₀ t) (c₀ ⟨(t.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩))
      have hw₀_pos : 0 < w₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun t _ ↦ hc₀_pos t
      have hw₀_le : ∀ t : Fin k₀, w₀ ≤ M (c₀ t) (c₀ ⟨(t.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩) :=
        fun t ↦ Finset.inf'_le _ (Finset.mem_univ t)
      obtain ⟨t₀, -, ht₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun t : Fin k₀ ↦ M (c₀ t) (c₀ ⟨(t.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩))
      let G := AddSubgroup.closure (Set.range fun p : ι × ι ↦ M p.1 p.2)
      have hw₀_mem : w₀ ∈ G := by
        have hw₀_eq : w₀ = M (c₀ t₀) (c₀ ⟨(t₀.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩) := ht₀_eq
        rw [hw₀_eq]
        exact AddSubgroup.subset_closure ⟨(c₀ t₀, c₀ ⟨(t₀.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩), rfl⟩
      let C : Matrix ι ι ℝ := cycleMatrix hk₀ c₀ hc₀ w₀
      let M' : Matrix ι ι ℝ := M - C
      have hM'_equi : IsEquiSummed M' := by
        refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
        · simp only [M', Matrix.sub_apply, C, cycleMatrix, Matrix.of_apply]
          split_ifs with hex
          · obtain ⟨t, rfl, rfl⟩ := hex; linarith [hw₀_le t]
          · linarith [hM.1 i j]
        · simp only [M', Matrix.sub_apply, Finset.sum_sub_distrib]
          rw [hM.2 i, (isEquiSummed_cycleMatrix hk₀ c₀ hc₀ hw₀_pos.le).2 i]
      have hM'_card : supportCard M' ≤ N := by
        let S' : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι ↦ M' p.1 p.2 ≠ 0)
        have hsub : S' ⊂ S := by
          refine ⟨fun ⟨i, j⟩ hp ↦ ?_, fun hss ↦ ?_⟩
          · rw [Finset.mem_filter] at hp ⊢
            refine ⟨Finset.mem_univ _, fun hzero ↦ hp.2 ?_⟩
            have hC_nn := (isEquiSummed_cycleMatrix hk₀ c₀ hc₀ hw₀_pos.le).1 i j
            have hM'_nn := hM'_equi.1 i j
            simp only [M', Matrix.sub_apply, hzero, zero_sub] at hM'_nn ⊢; linarith
          · let p₀ : ι × ι := (c₀ t₀, c₀ ⟨(t₀.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩)
            have hp₀_S' := hss (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, (hc₀_pos t₀).ne'⟩)
            rw [Finset.mem_filter] at hp₀_S'; apply hp₀_S'.2
            have h1 : M' p₀.1 p₀.2 = M (c₀ t₀) (c₀ ⟨(t₀.1 + 1) % k₀, Nat.mod_lt _ hk₀⟩) - w₀ := by
              dsimp only [M', Matrix.sub_apply, C, p₀]; rw [cycleMatrix_apply_step]
            dsimp only [w₀] at h1; rw [h1, ht₀_eq, sub_self]
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard)
      obtain ⟨m', k', hk', c', hc', w', hw'_pos, hw'_mem, hM'_eq⟩ := ih M' hM'_card hM'_equi
      have hG'_le : AddSubgroup.closure (Set.range fun p : ι × ι ↦ M' p.1 p.2) ≤ G := by
        rw [AddSubgroup.closure_le]; rintro _ ⟨⟨i, j⟩, rfl⟩; change M i j - C i j ∈ G
        refine G.sub_mem (AddSubgroup.subset_closure ⟨(i, j), rfl⟩) ?_
        simp only [C, cycleMatrix, Matrix.of_apply]
        split_ifs
        · exact hw₀_mem
        · exact G.zero_mem
      refine ⟨m' + 1, Fin.cons k₀ k', Fin.cases hk₀ hk',
        Fin.cases c₀ c', Fin.cases hc₀ hc', Fin.cons w₀ w',
        Fin.cases hw₀_pos hw'_pos, Fin.cases hw₀_mem (fun s ↦ hG'_le (hw'_mem s)), ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      have hsub_add : M = C + M' := by ext i j; simp [M']
      rw [hsub_add, hM'_eq]; rfl

end CycleDecomposition

/-! ### 3. Categories $\mathcal{M}_V$ and $\mathcal{C}_V$ and Corollary 4.2 -/

section MatrixCategory

/-- Objects of the category `\mathcal{M}_V`: a clopen partition `P` of `2^ℕ` equipped with a
`V`-valued balanced matrix whose row sums equal the `μ`-measures of the cells of `P`. -/
structure BalancedPartMatrix (V : Set ℝ) (μ : ProbabilityMeasure CantorSpace) where
  /-- The underlying finite clopen partition of `2^ℕ`. -/
  P : ClopenPartition
  /-- The `V`-valued transition matrix indexed by cells of `P`. -/
  mat : P.cells → P.cells → ℝ
  mem_V : ∀ p p' : P.cells, mat p p' ∈ V
  isBalanced : IsBalanced (Matrix.of mat)
  compatible : ∀ p : P.cells, ∑ p' : P.cells, mat p p' = ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ)

/-- Morphisms in `\mathcal{M}_V` from `B` to `A`: surjective cell maps inducing a balanced
matrix morphism from `B.mat` to `A.mat` and preserving `μ`-measures of fibers. -/
structure BalancedPartMatrixHom {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (B A : BalancedPartMatrix V μ) where
  /-- The underlying map on partition cells. -/
  toFun : B.P.cells → A.P.cells
  isBalancedMor : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) toFun
  sum_fiber_eq : ∀ a : A.P.cells,
    ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      let _ := Classical.propDecidable
      ∑ b : B.P.cells, if toFun b = a then ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ) else 0

theorem IsBalancedMor.sum_fiber_eq {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} {f : B.P.cells → A.P.cells}
    (hf : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) f) (a : A.P.cells) :
    ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      let _ := Classical.propDecidable
      ∑ b : B.P.cells, if f b = a then ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ) else 0 := by
  classical
  have hf' := (isBalancedMor_iff_filter (Matrix.of B.mat) (Matrix.of A.mat) f).mp hf
  rw [sum_ite_eq_sum_filter, ← A.compatible a]
  simp_rw [← Matrix.of_apply (f := A.mat) a, hf'.2 a, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hrow : (∑ x : A.P.cells, ∑ q' ∈ Finset.univ.filter (fun q' : B.P.cells ↦ f q' = x),
      B.mat b q') = ∑ q' : B.P.cells, B.mat b q' := by
    simp_rw [Finset.sum_filter, eq_comm (a := f _)]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q' _ ↦ sum_ite_eq_single (f q') (fun _ ↦ B.mat b q')
  exact hrow.trans (B.compatible b)

/-- Construct a `BalancedPartMatrixHom` from a cell map `f` satisfying `IsBalancedMor`. -/
def BalancedPartMatrixHom.mkOfIsBalancedMor {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (f : B.P.cells → A.P.cells)
    (hf : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) f) :
    BalancedPartMatrixHom B A where
  toFun := f
  isBalancedMor := hf
  sum_fiber_eq := hf.sum_fiber_eq

@[simp]
theorem BalancedPartMatrixHom.mkOfIsBalancedMor_toFun {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace} {B A : BalancedPartMatrix V μ}
    (f : B.P.cells → A.P.cells) (hf : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) f)
    (b : B.P.cells) :
    (BalancedPartMatrixHom.mkOfIsBalancedMor f hf).toFun b = f b := rfl

@[ext]
theorem BalancedPartMatrixHom.ext {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} {f g : BalancedPartMatrixHom B A}
    (h : ∀ b, f.toFun b = g.toFun b) : f = g := by
  cases f; cases g; congr; funext b; exact h b

/-- Identity morphism on `A` in `\mathcal{M}_V`. -/
def BalancedPartMatrixHom.id {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) : BalancedPartMatrixHom A A :=
  BalancedPartMatrixHom.mkOfIsBalancedMor _root_.id (isBalancedMor_id (Matrix.of A.mat))

@[simp]
theorem BalancedPartMatrixHom.id_toFun {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) (a : A.P.cells) :
    (BalancedPartMatrixHom.id A).toFun a = a := rfl

/-- Composition of morphisms in `\mathcal{M}_V`. -/
def BalancedPartMatrixHom.comp {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {C B A : BalancedPartMatrix V μ}
    (g : BalancedPartMatrixHom B A) (f : BalancedPartMatrixHom C B) :
    BalancedPartMatrixHom C A :=
  BalancedPartMatrixHom.mkOfIsBalancedMor (g.toFun ∘ f.toFun)
    (g.isBalancedMor.comp f.isBalancedMor)

@[simp]
theorem BalancedPartMatrixHom.comp_toFun {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {C B A : BalancedPartMatrix V μ}
    (g : BalancedPartMatrixHom B A) (f : BalancedPartMatrixHom C B) (c : C.P.cells) :
    (g.comp f).toFun c = g.toFun (f.toFun c) := rfl

instance instCategoryBalancedPartMatrix (V : Set ℝ) (μ : ProbabilityMeasure CantorSpace) :
    Category (BalancedPartMatrix V μ) where
  Hom B A := BalancedPartMatrixHom B A
  id A := BalancedPartMatrixHom.id A
  comp f g := BalancedPartMatrixHom.comp g f
  id_comp _ := BalancedPartMatrixHom.ext fun _ ↦ rfl
  comp_id _ := BalancedPartMatrixHom.ext fun _ ↦ rfl
  assoc _ _ _ := BalancedPartMatrixHom.ext fun _ ↦ rfl

private lemma exists_wordCylinder_subset_of_isOpen {U : Set CantorSpace} (hU : IsOpen U)
    {x : CantorSpace} (hx : x ∈ U) :
    ∃ n : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i) ⊆ U := by
  simp only [isOpen_iff_mem_nhds, nhds_pi] at hU
  obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp (hU x hx)
  refine ⟨hI.toFinset.sup id + 1, fun z hz ↦ ht_sub fun i hi ↦ ?_⟩
  rw [PiNat.mem_wordCylinder_iff] at hz
  have hle : i ≤ hI.toFinset.sup id := Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi)
  have hzi := hz i (by rw [List.length_ofFn]; exact Nat.lt_succ_of_le hle)
  rw [List.getElem_ofFn] at hzi; rw [hzi]; exact mem_of_mem_nhds (ht_mem i)

private lemma countable_clopens_cantor : Countable (TopologicalSpace.Clopens CantorSpace) := by
  classical
  refine Function.Surjective.countable (f := fun S : Finset (List Bool) ↦
    (⟨⋃ w ∈ S, PiNat.wordCylinder w, by
      induction S using Finset.induction_on with
      | empty => simp [isClopen_empty]
      | @insert a S _ ih =>
        rw [Finset.set_biUnion_insert]; exact (PiNat.isClopen_wordCylinder a).union ih⟩ :
      TopologicalSpace.Clopens CantorSpace)) fun U ↦ ?_
  let W := { w : List Bool // PiNat.wordCylinder w ⊆ (U : Set CantorSpace) }
  have hcov : (U : Set CantorSpace) ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := by
    intro x hxU; obtain ⟨n, hn⟩ := exists_wordCylinder_subset_of_isOpen U.isClopen.isOpen hxU
    refine mem_iUnion.mpr ⟨⟨List.ofFn fun i : Fin n ↦ x i, hn⟩, ?_⟩
    rw [PiNat.mem_wordCylinder_iff]; intro i _; rw [List.getElem_ofFn]
  obtain ⟨S, hS_cov⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
  refine ⟨S.image Subtype.val, TopologicalSpace.Clopens.ext ?_⟩
  ext z; simp only [TopologicalSpace.Clopens.coe_mk, Finset.mem_image, mem_iUnion, exists_prop]
  refine ⟨fun ⟨_, ⟨w, _, rfl⟩, hzw⟩ ↦ w.2 hzw, fun hz ↦ ?_⟩
  obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cov hz)
  exact ⟨w.1, ⟨w, hwS, rfl⟩, hzw⟩

instance instCountableBalancedPartMatrix (V : Set ℝ) (μ : ProbabilityMeasure CantorSpace)
    [Countable V] : Countable (BalancedPartMatrix V μ) := by
  classical
  have _ : Countable (TopologicalSpace.Clopens CantorSpace) := countable_clopens_cantor
  let enc : BalancedPartMatrix V μ →
      Finset (TopologicalSpace.Clopens CantorSpace × TopologicalSpace.Clopens CantorSpace × V) :=
    fun A ↦ (Finset.univ ×ˢ Finset.univ).image
      (fun pq : A.P.cells × A.P.cells ↦ (pq.1.1, pq.2.1, ⟨A.mat pq.1 pq.2, A.mem_V pq.1 pq.2⟩))
  refine Function.Injective.countable (f := enc) fun A B hAB ↦ ?_
  have hP : A.P = B.P := by
    ext c
    have hc_iff : ∀ M : BalancedPartMatrix V μ, c ∈ M.P.cells ↔ ∃ c' v, (c, c', v) ∈ enc M := by
      intro M; simp only [enc, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_self,
        true_and, Prod.mk.injEq]
      refine ⟨fun hc ↦ ?_, fun ⟨_, _, pq, hpq, _⟩ ↦ hpq ▸ pq.1.2⟩
      let p : M.P.cells := ⟨c, hc⟩
      exact ⟨c, ⟨M.mat p p, M.mem_V p p⟩, (p, p), rfl, rfl, rfl⟩
    rw [hc_iff A, hAB, ← hc_iff B]
  rcases A with ⟨PA, matA, memVA, balA, compA⟩
  rcases B with ⟨PB, matB, memVB, balB, compB⟩
  dsimp only at hP; subst hP; congr 1; funext p p'
  have hmem : (p.1, p'.1, (⟨matA p p', memVA p p'⟩ : V)) ∈
      enc ⟨PA, matB, memVB, balB, compB⟩ := by
    rw [← hAB]; exact Finset.mem_image.mpr
      ⟨(p, p'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  obtain ⟨⟨q, q'⟩, _, hq⟩ := Finset.mem_image.mp hmem
  have hpq : q = p := Subtype.ext (Prod.mk.inj hq).1
  have hpq' : q' = p' := Subtype.ext (Prod.mk.inj (Prod.mk.inj hq).2).1
  subst hpq hpq'; exact congrArg Subtype.val (Prod.mk.inj (Prod.mk.inj hq).2).2.symm

instance instCountableBalancedPartMatrixHom (V : Set ℝ) (μ : ProbabilityMeasure CantorSpace)
    (B A : BalancedPartMatrix V μ) : Countable (B ⟶ A) :=
  Function.Injective.countable (f := BalancedPartMatrixHom.toFun)
    fun _ _ h ↦ BalancedPartMatrixHom.ext fun b ↦ congrFun h b

/-- Predicate characterizing objects of `\mathcal{C}_V`: every row of `A.mat` has a unique
strictly positive entry. -/
def IsCyclePartMatrix {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) : Prop :=
  ∀ p : A.P.cells, ∃! p' : A.P.cells, 0 < A.mat p p'

theorem isCyclePartMatrix_def {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) :
    IsCyclePartMatrix A ↔ ∀ p : A.P.cells, ∃! p' : A.P.cells, 0 < A.mat p p' := Iff.rfl

/-- **Corollary 4.2 (`\label{cor:MM-cofinal}`)**: When `V` is group-like and `μ` is a full
maximal Borel probability measure on `2^ℕ` with `clopenValuesSet μ = V`, the subcategory
`\mathcal{C}_V` (`IsCyclePartMatrix`) is cofinal in `\mathcal{M}_V`
(`BalancedPartMatrix V μ`). -/
theorem isCofinalSubcat_isCyclePartMatrix {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    IsCofinalSubcat { A : BalancedPartMatrix V μ | IsCyclePartMatrix A } := by
  classical
  intro A
  obtain ⟨m, k, hk, c, hc, w, hw_pos, hw_mem, hA_eq⟩ := A.isBalanced.1.exists_cycle_decomposition
  obtain ⟨G, hVG⟩ := hV.2.2.2.2.2
  have hG_le : AddSubgroup.closure (Set.range fun pq : A.P.cells × A.P.cells ↦ A.mat pq.1 pq.2) ≤
      G := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨⟨p, p'⟩, rfl⟩
    have hm : A.mat p p' ∈ Set.Icc (0 : ℝ) 1 ∩ (G : Set ℝ) := hVG ▸ A.mem_V p p'
    exact hm.2
  have hw_V : ∀ s : Fin m, w s ∈ V := by
    intro s; let p₀ := c s ⟨0, hk s⟩; let p₁ := c s ⟨(0 + 1) % k s, Nat.mod_lt _ (hk s)⟩
    have hle_mat : w s ≤ A.mat p₀ p₁ := by
      have hent := congrFun (congrFun hA_eq p₀) p₁
      simp only [Matrix.of_apply, Matrix.sum_apply] at hent; rw [hent]
      refine le_trans ?_ (Finset.single_le_sum (fun r _ ↦ ?_) (Finset.mem_univ s))
      · rw [cycleMatrix_apply_step]
      · exact (isEquiSummed_cycleMatrix (hk r) (c r) (hc r) (hw_pos r).le).1 p₀ p₁
    have hle_one : w s ≤ 1 := by
      have hle_row : A.mat p₀ p₁ ≤ ∑ p', A.mat p₀ p' :=
        Finset.single_le_sum (fun p' _ ↦ A.isBalanced.1.1 p₀ p') (Finset.mem_univ p₁)
      linarith [A.compatible p₀, NNReal.coe_le_one.mpr (μ.apply_le_one (p₀.1 : Set CantorSpace))]
    rw [hVG]; exact ⟨⟨(hw_pos s).le, hle_one⟩, hG_le (hw_mem s)⟩
  let Edge := Σ s : Fin m, Fin (k s)
  have hsum_edges : (∑ st : Edge, w st.1) = 1 := by
    have hcycle_sum : ∀ s : Fin m,
        (∑ p : A.P.cells, ∑ p' : A.P.cells, cycleMatrix (hk s) (c s) (hc s) (w s) p p') =
          (k s : ℝ) * w s := by
      intro s; simp_rw [cycleMatrix_eq_sum (hk s) (c s) (hc s) (w s)]
      calc
        (∑ p : A.P.cells, ∑ p' : A.P.cells, ∑ t : Fin (k s),
            if p = c s t ∧ p' = c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩ then w s else 0)
          = ∑ p : A.P.cells, ∑ t : Fin (k s), ∑ p' : A.P.cells,
              if p = c s t ∧ p' = c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩ then w s else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t : Fin (k s), ∑ p : A.P.cells, ∑ p' : A.P.cells,
              if p = c s t ∧ p' = c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩ then w s else 0 :=
            Finset.sum_comm
        _ = ∑ _t : Fin (k s), w s := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_eq_single (c s t)]
            · rw [Finset.sum_eq_single (c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩)]
              · simp
              · intro p' _ hne; simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro p _ hne; simp [hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        _ = (k s : ℝ) * w s := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ st : Edge, w st.1) = ∑ s : Fin m, (k s : ℝ) * w s := by
        rw [Fintype.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ s : Fin m, ∑ p : A.P.cells, ∑ p' : A.P.cells,
            cycleMatrix (hk s) (c s) (hc s) (w s) p p' := by simp_rw [hcycle_sum]
      _ = ∑ p : A.P.cells, ∑ p' : A.P.cells,
            ∑ s : Fin m, cycleMatrix (hk s) (c s) (hc s) (w s) p p' := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : A.P.cells, ∑ p' : A.P.cells, A.mat p p' := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
          have hent := congrFun (congrFun hA_eq p) p'
          simpa only [Matrix.of_apply, Matrix.sum_apply] using hent.symm
      _ = 1 := A.isBalanced.2
  have hm_pos : 0 < m := by
    by_contra hm0; have : m = 0 := Nat.eq_zero_of_not_pos hm0; subst this; simp at hsum_edges
  let eEdge : Fin (Fintype.card Edge) ≃ Edge := (Fintype.equivFin Edge).symm
  obtain ⟨Q, eQ, heQ⟩ := hmax.1 (Fintype.card Edge) (fun i ↦ w (eEdge i).1)
    (Fintype.card_pos_iff.mpr ⟨⟨⟨0, hm_pos⟩, ⟨0, hk ⟨0, hm_pos⟩⟩⟩⟩)
    (fun i ↦ ⟨hVμ.symm ▸ hw_V (eEdge i).1, hw_pos (eEdge i).1⟩)
    (by rw [eEdge.sum_comp (fun st : Edge ↦ w st.1), hsum_edges])
  let e : Edge ≃ Q.cells := eEdge.symm.trans eQ
  have he_meas : ∀ st : Edge, ((μ ((e st).1 : Set CantorSpace) : ℝ≥0) : ℝ) = w st.1 := fun st ↦ by
    simpa [e] using heQ (eEdge.symm st)
  let stepEdge : Edge ≃ Edge :=
    { toFun := fun st ↦ ⟨st.1, nextFinEquiv (hk st.1) st.2⟩
      invFun := fun st ↦ ⟨st.1, (nextFinEquiv (hk st.1)).symm st.2⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  let σ : Q.cells ≃ Q.cells := e.symm.trans (stepEdge.trans e)
  have hσ_fst : ∀ q : Q.cells, (e.symm (σ q)).1 = (e.symm q).1 := fun q ↦ by simp [σ, stepEdge]
  let B : BalancedPartMatrix V μ :=
    { P := Q
      mat := fun q q' ↦ if q' = σ q then w (e.symm q).1 else 0
      mem_V := fun q q' ↦ by
        split_ifs
        · exact hw_V _
        · exact hV.zero_mem
      isBalanced := by
        refine ⟨⟨fun q q' ↦ ?_, fun q ↦ ?_⟩, ?_⟩
        · simp only [Matrix.of_apply]
          split_ifs
          · exact (hw_pos _).le
          · exact le_rfl
        · simp only [Matrix.of_apply]
          rw [sum_ite_eq_single (σ q), Finset.sum_eq_single (σ.symm q)]
          · have h1 := hσ_fst (σ.symm q); rw [σ.apply_symm_apply] at h1; simp [h1]
          · intro q' _ hne
            have : q ≠ σ q' := fun h ↦ hne (σ.injective (by simp [← h]))
            simp [this]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [Matrix.of_apply]
          simp_rw [sum_ite_eq_single (σ _) (fun _ ↦ w (e.symm _).1),
            e.symm.sum_comp (fun st : Edge ↦ w st.1), hsum_edges]
      compatible := fun q ↦ by
        rw [sum_ite_eq_single (σ q)]; exact (he_meas (e.symm q)).symm.trans (by simp) }
  have hB_cyc : IsCyclePartMatrix B := fun q ↦
    ⟨σ q, by simp [B, hw_pos], fun q' hq' ↦ by by_contra hne; simp [B, hne] at hq'⟩
  let f : Q.cells → A.P.cells := fun q ↦ c (e.symm q).1 (e.symm q).2
  have hf_mor : IsBalancedMor (Matrix.of B.mat) (Matrix.of A.mat) f := by
    refine ⟨fun p ↦ ?_, fun p p' ↦ ?_⟩
    · have hp_pos := clopenPartition_meas_pos hfull A.P p; rw [← A.compatible p] at hp_pos
      have hex_p' : ∃ p' : A.P.cells, 0 < A.mat p p' := by
        by_contra hall; push Not at hall
        have : ∑ p', A.mat p p' = 0 :=
          Finset.sum_eq_zero fun p' _ ↦ le_antisymm (hall p') (A.isBalanced.1.1 p p')
        linarith
      obtain ⟨p', hp'⟩ := hex_p'
      have hent := congrFun (congrFun hA_eq p) p'
      simp only [Matrix.of_apply, Matrix.sum_apply] at hent; rw [hent] at hp'
      have hex_s : ∃ s : Fin m, 0 < cycleMatrix (hk s) (c s) (hc s) (w s) p p' := by
        by_contra hall; push Not at hall
        have : ∑ s : Fin m, cycleMatrix (hk s) (c s) (hc s) (w s) p p' = 0 :=
          Finset.sum_eq_zero fun s _ ↦ le_antisymm (hall s)
            ((isEquiSummed_cycleMatrix (hk s) (c s) (hc s) (hw_pos s).le).1 p p')
        linarith
      obtain ⟨s, hs⟩ := hex_s
      simp only [cycleMatrix, Matrix.of_apply] at hs
      split_ifs at hs with hex_t
      · obtain ⟨t, rfl, -⟩ := hex_t
        refine ⟨e ⟨s, t⟩, ?_⟩; dsimp only [f]; rw [Equiv.symm_apply_apply]
      · linarith
    · have hent_eq : Matrix.of A.mat p p' =
          ∑ q : Q.cells, ∑ q' : Q.cells,
            if f q = p ∧ f q' = p' then Matrix.of B.mat q q' else 0 := by
        calc
          Matrix.of A.mat p p' = ∑ s : Fin m, cycleMatrix (hk s) (c s) (hc s) (w s) p p' := by
            have hent := congrFun (congrFun hA_eq p) p'
            simpa only [Matrix.of_apply, Matrix.sum_apply] using hent
          _ = ∑ q : Q.cells, if f q = p ∧ f (σ q) = p' then w (e.symm q).1 else 0 := by
            rw [← e.sum_comp (fun q : Q.cells ↦
              if f q = p ∧ f (σ q) = p' then w (e.symm q).1 else 0), Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [cycleMatrix_eq_sum (hk s) (c s) (hc s) (w s)]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hf1 : f (e ⟨s, t⟩) = c s t := by
              dsimp only [f]; rw [Equiv.symm_apply_apply]
            have hf2 : f (σ (e ⟨s, t⟩)) = c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩ := by
              dsimp only [f, σ]; simp only [Equiv.trans_apply]
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
            simp only [Equiv.symm_apply_apply, hf1, hf2]
            by_cases hcond : p = c s t ∧ p' = c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩
            · simp [hcond.1, hcond.2]
            · have hcond' : ¬ (c s t = p ∧ c s ⟨(t.1 + 1) % k s, Nat.mod_lt _ (hk s)⟩ = p') :=
                fun h ↦ hcond ⟨h.1.symm, h.2.symm⟩
              simp [hcond, hcond']
          _ = ∑ q : Q.cells, ∑ q' : Q.cells,
                if f q = p ∧ f q' = p' then Matrix.of B.mat q q' else 0 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_eq_single (σ q)]
            · simp [B]
            · intro q' _ hne; simp [B, hne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
      convert hent_eq
  exact ⟨B, hB_cyc, ⟨BalancedPartMatrixHom.mkOfIsBalancedMor f hf_mor⟩⟩

end MatrixCategory

/-! ### 4. Basic Compatibility Neighborhoods and $\pi$-Lifts -/

section NeighborhoodDefs

/-- The clopen subset `[p]` of `Homeo(2^ℕ, μ)` consisting of `μ`-preserving homeomorphisms `f`
sending each cell `r` of `R` into `p r`. -/
def partMorSet (μ : ProbabilityMeasure CantorSpace) {R Q : ClopenPartition}
    (p : R.cells → Q.cells) : Set (MeasurePreservingHomeo μ) :=
  { f : MeasurePreservingHomeo μ |
    ∀ r : R.cells, (f.1 : CantorSpace → CantorSpace) '' (r.1 : Set CantorSpace) ⊆
      ((p r).1 : Set CantorSpace) }

theorem mem_partMorSet_iff {μ : ProbabilityMeasure CantorSpace} {R Q : ClopenPartition}
    {p : R.cells → Q.cells} {f : MeasurePreservingHomeo μ} :
    f ∈ partMorSet μ p ↔
      ∀ r : R.cells, (f.1 : CantorSpace → CantorSpace) '' (r.1 : Set CantorSpace) ⊆
        ((p r).1 : Set CantorSpace) := Iff.rfl

/-- The clopen compatibility neighborhood `[A]` of `Homeo(2^ℕ, μ)` consisting of `μ`-preserving
homeomorphisms `f` with `μ(f(p) ∩ p') = A.mat p p'` for all cells `p, p'` of `A.P`. -/
def matrixCompatSet {V : Set ℝ} (μ : ProbabilityMeasure CantorSpace)
    (A : BalancedPartMatrix V μ) : Set (MeasurePreservingHomeo μ) :=
  { f : MeasurePreservingHomeo μ |
    ∀ p p' : A.P.cells,
      ((μ (((f.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace)) ∩
        (p'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) = A.mat p p' }

theorem mem_matrixCompatSet_iff {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} {f : MeasurePreservingHomeo μ} :
    f ∈ matrixCompatSet μ A ↔
      ∀ p p' : A.P.cells,
        ((μ (((f.1 : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace)) ∩
          (p'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) = A.mat p p' := Iff.rfl

/-- `B` is a *`\pi`-lift* of `A` in `\mathcal{M}_V` if there exists a morphism `φ : B ⟶ A`
induced by geometric refinement of clopen cells (`b ⊆ φ.toFun b`). -/
def IsPiLift {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (B A : BalancedPartMatrix V μ) : Prop :=
  ∃ φ : B ⟶ A, ∀ b : B.P.cells, (b.1 : Set CantorSpace) ⊆ ((φ.toFun b).1 : Set CantorSpace)

theorem isPiLift_def {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (B A : BalancedPartMatrix V μ) :
    IsPiLift B A ↔
      ∃ φ : B ⟶ A, ∀ b : B.P.cells, (b.1 : Set CantorSpace) ⊆ ((φ.toFun b).1 : Set CantorSpace) :=
  Iff.rfl

@[simp]
theorem isPiLift_iff {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (B A : BalancedPartMatrix V μ) :
    IsPiLift B A ↔
      ∃ φ : B ⟶ A, ∀ b : B.P.cells, (b.1 : Set CantorSpace) ⊆ ((φ.toFun b).1 : Set CantorSpace) :=
  Iff.rfl

end NeighborhoodDefs

end Papers.arxiv_2501_17098
