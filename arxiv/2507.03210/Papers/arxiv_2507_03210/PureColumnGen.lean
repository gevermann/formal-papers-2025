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

public import Papers.arxiv_2507_03210.HarmanPronzato

/-!
# Pure Column Generation for the Limit Design Problem

Formalizes, under standard Lean axioms, pure column generation (Algorithm 1, Theorem 2, and
Remark 3 in `Exact_D_Optimal_Revision.tex`, Section 3.2) for the continuous limit $D$-optimal
experimental design problem `(MP)` and its MVEE dual `(DMP)`:

- Support characterization `primalSupport_def`, `rank_submatrixCols_primalSupport`, restricted
  KKT solver `rmpKKTSolve`, and maximum dual-violation selection `argmaxViolation`.
- Concrete pure column generation `pureColumnGen` (and core-initialized `pureColumnGen_of_rank_eq`
  from `initCoreWeights`), iteration count `pureColumnGenSteps`, termination in at most
  `|κ| - |primalSupport u₀| ≤ |κ|` (`|κ| - n ≤ |κ|`) iterations, and global KKT optimality.
- General single-point relational bound `singlePoint_columnGen_steps_le` and batch-$n_0$ bounds
  `batch_columnGen_steps_le`, `batch_columnGen_fin_steps_le`, and `batch_columnGen_ceil_steps_le`
  (`⌈|κ| / n₀⌉`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

/-! ### 1. Pure Column Generation, Batch Extensions, and Single-Point Relational Bounds -/

section PureColumnGeneration

theorem primalSupport_def {κ : Type*} [Fintype κ] (u : κ → ℝ)
    [DecidablePred fun i : κ ↦ 0 < u i] :
    primalSupport u = Finset.univ.filter (fun i ↦ 0 < u i) := by
  ext i
  simp only [mem_primalSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `u₀` has nonnegative entries and `(fisherMatrix X u₀).PosDef`, then the columns on
`primalSupport u₀` have full row rank `n`. -/
theorem rank_submatrixCols_primalSupport {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {u₀ : κ → ℝ} (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    (submatrixCols (M_bar := primalSupport u₀) X).rank = n := by
  rw [rank_eq_iff_span_col_eq_top]
  have hspan := (fisherMatrix_posDef_iff_span_support_eq_top X hu₀).mp hpd
  have hset : Set.range (col (submatrixCols (M_bar := primalSupport u₀) X)) =
      col X '' {i : κ | 0 < u₀ i} := by
    ext v
    simp only [Set.mem_range, col_submatrixCols, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, mem_primalSupport_iff.mp i.2, hi⟩,
      fun ⟨i, hi_pos, hi⟩ ↦ ⟨⟨i, mem_primalSupport_iff.mpr hi_pos⟩, hi⟩⟩
  rw [hset, hspan]

/-- Canonical choice of KKT primal-dual solution `(u_bar_star, H_bar_star)` on a full-rank
restricted column subset `M_bar`. -/
noncomputable def rmpKKTSolve {n : ℕ} {κ : Type*} [NeZero n] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ)
    (hrank : (submatrixCols (M_bar := M_bar) X).rank = n) :
    (M_bar → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  let h := (exists_unique_dualOptimal_and_primalOptimal hrank).2
  (h.choose_spec.choose, h.choose)

theorem rmpKKTSolve_isKKTPair {n : ℕ} {κ : Type*} [NeZero n] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ)
    (hrank : (submatrixCols (M_bar := M_bar) X).rank = n) :
    IsKKTPair (submatrixCols (M_bar := M_bar) X) (rmpKKTSolve X M_bar hrank).1
      (rmpKKTSolve X M_bar hrank).2 :=
  (exists_unique_dualOptimal_and_primalOptimal hrank).2.choose_spec.choose_spec.2.2.2.2

/-- Canonical tie-breaking choice of the smallest index maximizing `x_iᵀ H x_i - n` over a
nonempty subset `S : Finset κ` when `[LinearOrder κ]`. -/
noncomputable def argmaxViolation {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) {S : Finset κ} (hS : S.Nonempty)
    (H : Matrix (Fin n) (Fin n) ℝ) : κ := by
  classical
  let m := S.sup' hS (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))
  have hex : (S.filter (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) = m)).Nonempty := by
    obtain ⟨i, hi, him⟩ := S.exists_mem_eq_sup' hS (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩
  exact (S.filter (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) = m)).min' hex

@[congr]
theorem argmaxViolation_congr_nonempty {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) {S : Finset κ} (hS₁ hS₂ : S.Nonempty)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    argmaxViolation X hS₁ H = argmaxViolation X hS₂ H := rfl

theorem argmaxViolation_mem_and_ge {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) {S : Finset κ} (hS : S.Nonempty)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    argmaxViolation X hS H ∈ S ∧
      ∀ j ∈ S, col X j ⬝ᵥ (H *ᵥ col X j) - (n : ℝ) ≤
        col X (argmaxViolation X hS H) ⬝ᵥ (H *ᵥ col X (argmaxViolation X hS H)) - (n : ℝ) := by
  classical
  unfold argmaxViolation
  set m := S.sup' hS (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))
  have hex : (S.filter (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) = m)).Nonempty := by
    obtain ⟨i, hi, him⟩ := S.exists_mem_eq_sup' hS (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, him.symm⟩⟩
  have hmem := Finset.min'_mem (S.filter (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ) = m)) hex
  obtain ⟨hiS, him⟩ := Finset.mem_filter.mp hmem
  exact ⟨hiS, fun j hj ↦ him.symm ▸ Finset.le_sup' (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) hj⟩

theorem argmaxViolation_eq_pricingViolationOn {n : ℕ} {κ : Type*} [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) {S : Finset κ} (hS : S.Nonempty)
    {H : Matrix (Fin n) (Fin n) ℝ} (hpos : 0 < pricingViolationOn X S H) :
    col X (argmaxViolation X hS H) ⬝ᵥ (H *ᵥ col X (argmaxViolation X hS H)) - (n : ℝ) =
      pricingViolationOn X S H := by
  obtain ⟨hmem, hmax⟩ := argmaxViolation_mem_and_ge X hS H
  obtain ⟨j, hj, hj_eq⟩ := exists_eq_pricingViolationOn_of_pos X hpos
  exact le_antisymm (sub_le_pricingViolationOn X H hmem) (hj_eq ▸ hmax j hj)

theorem univ_nonempty_of_pricingViolation_pos {n : ℕ} {κ : Type*} [Fintype κ]
    {X : Matrix (Fin n) κ ℝ} {H : Matrix (Fin n) (Fin n) ℝ} (hz : 0 < pricingViolation X H) :
    (Finset.univ : Finset κ).Nonempty :=
  let ⟨i, _⟩ := (pricingViolation_pos_iff X H).mp hz
  ⟨i, Finset.mem_univ i⟩

/-- Recursive loop of pure column generation on an active subset `M_bar` of full row rank `n`,
returning `((u_star, H_star), steps)`. -/
noncomputable def pureColumnGenAux {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ)
    (hrank : (submatrixCols (M_bar := M_bar) X).rank = n) :
    ((κ → ℝ) × Matrix (Fin n) (Fin n) ℝ) × ℕ :=
  let sol := rmpKKTSolve X M_bar hrank
  let u_bar := sol.1
  let H_bar := sol.2
  if hz : 0 < pricingViolation X H_bar then
    let i_bar := argmaxViolation X (univ_nonempty_of_pricingViolation_pos hz) H_bar
    have hi_viol : 0 < col X i_bar ⬝ᵥ (H_bar *ᵥ col X i_bar) - (n : ℝ) := by
      have hz_on : 0 < pricingViolationOn X Finset.univ H_bar := by
        rwa [← pricingViolation_def]
      have heq : col X i_bar ⬝ᵥ (H_bar *ᵥ col X i_bar) - (n : ℝ) =
          pricingViolationOn X Finset.univ H_bar :=
        argmaxViolation_eq_pricingViolationOn X (univ_nonempty_of_pricingViolation_pos hz) hz_on
      rwa [heq]
    have hi_notMem : i_bar ∉ M_bar := fun hmem ↦ by
      have hkkt := rmpKKTSolve_isKKTPair X M_bar hrank
      have hle : col X i_bar ⬝ᵥ (H_bar *ᵥ col X i_bar) ≤ (n : ℝ) := by
        simpa only [col_submatrixCols] using hkkt.quadForm_le ⟨i_bar, hmem⟩
      linarith
    have _ : Fintype.card κ - (insert i_bar M_bar).card < Fintype.card κ - M_bar.card := by
      have hle_univ : (insert i_bar M_bar).card ≤ Fintype.card κ := Finset.card_le_univ _
      have hins : (insert i_bar M_bar).card = M_bar.card + 1 :=
        Finset.card_insert_of_notMem hi_notMem
      omega
    let res := pureColumnGenAux X (insert i_bar M_bar)
      (rank_submatrixCols_of_subset (Finset.subset_insert i_bar M_bar) hrank)
    (res.1, res.2 + 1)
  else
    ((zeroExtend M_bar u_bar, H_bar), 0)
termination_by Fintype.card κ - M_bar.card

private lemma pureColumnGenAux_spec {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ)
    (hrank : (submatrixCols (M_bar := M_bar) X).rank = n) :
    IsKKTPair X (pureColumnGenAux X M_bar hrank).1.1 (pureColumnGenAux X M_bar hrank).1.2 ∧
      (pureColumnGenAux X M_bar hrank).2 ≤ Fintype.card κ - M_bar.card := by
  let k := Fintype.card κ - M_bar.card
  suffices ∀ m : ℕ, ∀ (S : Finset κ) (hr : (submatrixCols (M_bar := S) X).rank = n),
      Fintype.card κ - S.card = m →
      IsKKTPair X (pureColumnGenAux X S hr).1.1 (pureColumnGenAux X S hr).1.2 ∧
        (pureColumnGenAux X S hr).2 ≤ m from this k M_bar hrank rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hr hm
    rw [pureColumnGenAux]
    have hkkt : IsKKTPair (submatrixCols (M_bar := S) X)
        (rmpKKTSolve X S hr).1 (rmpKKTSolve X S hr).2 :=
      rmpKKTSolve_isKKTPair X S hr
    split_ifs with hz
    · dsimp only
      let i_bar := argmaxViolation X (univ_nonempty_of_pricingViolation_pos hz)
        (rmpKKTSolve X S hr).2
      have hi_viol :
          0 < col X i_bar ⬝ᵥ ((rmpKKTSolve X S hr).2 *ᵥ col X i_bar) - (n : ℝ) := by
        have hz_on : 0 < pricingViolationOn X Finset.univ (rmpKKTSolve X S hr).2 := by
          rwa [← pricingViolation_def]
        have heq : col X i_bar ⬝ᵥ ((rmpKKTSolve X S hr).2 *ᵥ col X i_bar) - (n : ℝ) =
            pricingViolationOn X Finset.univ (rmpKKTSolve X S hr).2 :=
          argmaxViolation_eq_pricingViolationOn X (univ_nonempty_of_pricingViolation_pos hz) hz_on
        rwa [heq]
      have hi_notMem : i_bar ∉ S := fun hmem ↦ by
        have hle : col X i_bar ⬝ᵥ ((rmpKKTSolve X S hr).2 *ᵥ col X i_bar) ≤ (n : ℝ) := by
          simpa only [col_submatrixCols] using hkkt.quadForm_le ⟨i_bar, hmem⟩
        linarith
      have hle_univ : (insert i_bar S).card ≤ Fintype.card κ := Finset.card_le_univ _
      have hins : (insert i_bar S).card = S.card + 1 := Finset.card_insert_of_notMem hi_notMem
      have hm' : Fintype.card κ - (insert i_bar S).card < m := by omega
      obtain ⟨hkkt_res, hsteps_res⟩ := ih (Fintype.card κ - (insert i_bar S).card) hm'
        (insert i_bar S) (rank_submatrixCols_of_subset (Finset.subset_insert i_bar S) hr) rfl
      exact ⟨hkkt_res, Nat.succ_le_of_lt (lt_of_le_of_lt hsteps_res hm')⟩
    · have hz0 : pricingViolation X (rmpKKTSolve X S hr).2 = 0 :=
        le_antisymm (not_lt.mp hz) (pricingViolation_nonneg X _)
      exact ⟨(pricingViolation_eq_zero_iff_isKKTPair_zeroExtend hkkt).mp hz0, Nat.zero_le m⟩

/-- Concrete pure column generation algorithm initialized from a nonnegative weight vector `u₀`
with `(fisherMatrix X u₀).PosDef`, returning the global primal-dual optimal solution `(u_star,
H_star)`. -/
noncomputable def pureColumnGen {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    (κ → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  (pureColumnGenAux X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).1

theorem pureColumnGen_def {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    pureColumnGen X u₀ hu₀ hpd =
      (pureColumnGenAux X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).1 := by
  unfold pureColumnGen; rfl

/-- Number of while-loop iterations taken by `pureColumnGen`. -/
noncomputable def pureColumnGenSteps {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) : ℕ :=
  (pureColumnGenAux X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).2

theorem pureColumnGenSteps_def {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    pureColumnGenSteps X u₀ hu₀ hpd =
      (pureColumnGenAux X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).2 := by
  unfold pureColumnGenSteps; rfl

/-- **Pure Column Generation Iteration Bound**: `pureColumnGen` terminates in at most
`Fintype.card κ - (primalSupport u₀).card ≤ Fintype.card κ` iterations. -/
theorem pureColumnGen_steps_le {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    pureColumnGenSteps X u₀ hu₀ hpd ≤ Fintype.card κ - (primalSupport u₀).card ∧
      pureColumnGenSteps X u₀ hu₀ hpd ≤ Fintype.card κ := by
  have h :=
    (pureColumnGenAux_spec X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).2
  exact ⟨h, h.trans (Nat.sub_le _ _)⟩

/-- **Pure Column Generation Primal-Dual Optimality**: the output `(u_star, H_star)` of
`pureColumnGen` is a global KKT pair, hence primal optimal for `(MP)` and dual optimal for
`(DMP)`. -/
theorem pureColumnGen_isKKTPair {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ] [LinearOrder κ]
    (X : Matrix (Fin n) κ ℝ) (u₀ : κ → ℝ) (hu₀ : ∀ i : κ, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    let out := pureColumnGen X u₀ hu₀ hpd
    IsKKTPair X out.1 out.2 ∧ IsPrimalOptimal X out.1 ∧ IsDualOptimal X out.2 := by
  have hkkt :=
    (pureColumnGenAux_spec X (primalSupport u₀) (rank_submatrixCols_primalSupport hu₀ hpd)).1
  have hopt := (isKKTPair_iff_isPrimalOptimal_and_isDualOptimal X _ _).mp hkkt
  exact ⟨hkkt, hopt.1, hopt.2⟩

/-- Specialization of `pureColumnGen_steps_le` to `κ = Fin m`: at most `m` iterations. -/
theorem pureColumnGen_fin_steps_le {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (u₀ : Fin m → ℝ) (hu₀ : ∀ i : Fin m, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    pureColumnGenSteps X u₀ hu₀ hpd ≤ m := by
  simpa only [Fintype.card_fin] using (pureColumnGen_steps_le X u₀ hu₀ hpd).2

/-- Specialization of `pureColumnGen_isKKTPair` to `κ = Fin m`. -/
theorem pureColumnGen_fin_isKKTPair {n m : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin m) ℝ) (u₀ : Fin m → ℝ) (hu₀ : ∀ i : Fin m, 0 ≤ u₀ i)
    (hpd : (fisherMatrix X u₀).PosDef) :
    let out := pureColumnGen X u₀ hu₀ hpd
    IsKKTPair X out.1 out.2 ∧ IsPrimalOptimal X out.1 ∧ IsDualOptimal X out.2 :=
  pureColumnGen_isKKTPair X u₀ hu₀ hpd

/-- Pure column generation initialized directly from the `n`-column core weights
`initCoreWeights hX` for `hX : X.rank = n` (Algorithm 1 Line 2). -/
noncomputable def pureColumnGen_of_rank_eq {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    (κ → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  pureColumnGen X (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
    (fisherMatrix_initCoreWeights_posDef hX)

theorem pureColumnGen_of_rank_eq_def {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    pureColumnGen_of_rank_eq hX =
      pureColumnGen X (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
        (fisherMatrix_initCoreWeights_posDef hX) := by
  unfold pureColumnGen_of_rank_eq; rfl

/-- Global primal-dual KKT optimality of `pureColumnGen_of_rank_eq hX`. -/
theorem pureColumnGen_of_rank_eq_isKKTPair {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    let out := pureColumnGen_of_rank_eq hX
    IsKKTPair X out.1 out.2 ∧ IsPrimalOptimal X out.1 ∧ IsDualOptimal X out.2 := by
  dsimp only
  rw [pureColumnGen_of_rank_eq_def]
  exact pureColumnGen_isKKTPair X (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
    (fisherMatrix_initCoreWeights_posDef hX)

/-- Iteration bound for `pureColumnGen` initialized from `initCoreWeights hX`: at most
`Fintype.card κ - n ≤ Fintype.card κ` steps. -/
theorem pureColumnGen_of_rank_eq_steps_le {n : ℕ} {κ : Type*} [NeZero n] [Fintype κ]
    [LinearOrder κ] {X : Matrix (Fin n) κ ℝ} (hX : X.rank = n) :
    pureColumnGenSteps X (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
        (fisherMatrix_initCoreWeights_posDef hX) ≤ Fintype.card κ - n ∧
      pureColumnGenSteps X (initCoreWeights hX) (isPrimalFeasible_initCoreWeights hX).nonneg
        (fisherMatrix_initCoreWeights_posDef hX) ≤ Fintype.card κ := by
  have h := pureColumnGen_steps_le X (initCoreWeights hX)
    (isPrimalFeasible_initCoreWeights hX).nonneg (fisherMatrix_initCoreWeights_posDef hX)
  rw [initCoreWeights_primalSupport, initCoreSubset_card] at h
  exact h

/-- **General Single-Point Relational Convergence**: for any sequence of subsets `M_seq : ℕ →
Finset κ` and KKT solutions `(u_seq k, H_seq k)` on `M_seq k` such that every step `k < T` inserts
*any* violated column `i_seq k` (`0 < col X (i_seq k) ⬝ᵥ (H_seq k *ᵥ col X (i_seq k)) - n`), the
cardinality strictly increases at each step and `T ≤ Fintype.card κ - (M_seq 0).card ≤
Fintype.card κ`; moreover, if `pricingViolation X (H_seq T) = 0`, `(zeroExtend (M_seq T) (u_seq T),
H_seq T)` is globally KKT optimal. -/
theorem singlePoint_columnGen_steps_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {T : ℕ}
    (M_seq : ℕ → Finset κ)
    (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (i_seq : ℕ → κ)
    (hkkt : ∀ k ≤ T, IsKKTPair (submatrixCols (M_bar := M_seq k) X) (u_seq k) (H_seq k))
    (hviol : ∀ k < T, 0 < col X (i_seq k) ⬝ᵥ (H_seq k *ᵥ col X (i_seq k)) - (n : ℝ))
    (hstep : ∀ k < T, M_seq (k + 1) = insert (i_seq k) (M_seq k)) :
    (∀ k < T, (M_seq k).card < (M_seq (k + 1)).card) ∧
      T ≤ Fintype.card κ - (M_seq 0).card ∧
      T ≤ Fintype.card κ ∧
      (pricingViolation X (H_seq T) = 0 →
        IsKKTPair X (zeroExtend (M_seq T) (u_seq T)) (H_seq T)) := by
  have hcard_succ : ∀ k < T, (M_seq (k + 1)).card = (M_seq k).card + 1 := fun k hk ↦ by
    have hnot : i_seq k ∉ M_seq k := fun hmem ↦ by
      have hle : col X (i_seq k) ⬝ᵥ (H_seq k *ᵥ col X (i_seq k)) ≤ (n : ℝ) := by
        simpa only [col_submatrixCols] using (hkkt k hk.le).quadForm_le ⟨i_seq k, hmem⟩
      linarith [hviol k hk]
    rw [hstep k hk, Finset.card_insert_of_notMem hnot]
  have hcard_eq : ∀ k ≤ T, (M_seq k).card = (M_seq 0).card + k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [hcard_succ k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
      omega
  have hT_univ : (M_seq 0).card + T ≤ Fintype.card κ := by
    rw [← hcard_eq T le_rfl]
    exact Finset.card_le_univ _
  refine ⟨fun k hk ↦ by rw [hcard_succ k hk]; omega, by omega, by omega, fun hz ↦ ?_⟩
  exact (pricingViolation_eq_zero_iff_isKKTPair_zeroExtend (hkkt T le_rfl)).mp hz

private lemma batch_columnGen_disjoint {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {T : ℕ}
    (M_seq : ℕ → Finset κ) (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ) (I_seq : ℕ → Finset κ)
    (hkkt : ∀ k < T, IsKKTPair (submatrixCols (M_bar := M_seq k) X) (u_seq k) (H_seq k))
    (hviol : ∀ k < T, ∀ i ∈ I_seq k, 0 < col X i ⬝ᵥ (H_seq k *ᵥ col X i) - (n : ℝ)) :
    ∀ k < T, Disjoint (M_seq k) (I_seq k) := fun k hk ↦ by
  rw [Finset.disjoint_left]
  intro i hiM hiI
  have hle : col X i ⬝ᵥ (H_seq k *ᵥ col X i) ≤ (n : ℝ) := by
    simpa only [col_submatrixCols] using (hkkt k hk).quadForm_le ⟨i, hiM⟩
  linarith [hviol k hk i hiI]

private lemma batch_columnGen_card_ge {κ : Type*} [DecidableEq κ]
    {m T n₀ : ℕ} (M_seq : ℕ → Finset κ) (I_seq : ℕ → Finset κ)
    (hdisj : ∀ k < T, Disjoint (M_seq k) (I_seq k))
    (hbatch : ∀ k < m, n₀ ≤ (I_seq k).card) (hm : m ≤ T)
    (hstep : ∀ k < T, M_seq (k + 1) = M_seq k ∪ I_seq k) :
    ∀ k ≤ m, (M_seq 0).card + k * n₀ ≤ (M_seq k).card := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt_m : k < m := Nat.lt_of_succ_le hk
    have hlt : k < T := lt_of_lt_of_le hlt_m hm
    have hu : (M_seq (k + 1)).card = (M_seq k).card + (I_seq k).card := by
      rw [hstep k hlt, Finset.card_union_of_disjoint (hdisj k hlt)]
    calc (M_seq 0).card + (k + 1) * n₀
        = (M_seq 0).card + k * n₀ + n₀ := by ring
      _ ≤ (M_seq k).card + (I_seq k).card := Nat.add_le_add (ih hlt_m.le) (hbatch k hlt_m)
      _ = (M_seq (k + 1)).card := hu.symm

/-- **Batch-$n_0$ Column Generation Bound**: if at each step `k < T`, a batch `I_seq k` of at least
`n₀ > 0` violated columns (`∀ i ∈ I_seq k, 0 < col X i ⬝ᵥ (H_seq k *ᵥ col X i) - n`) is appended
(`M_seq (k + 1) = M_seq k ∪ I_seq k`), then `I_seq k` is disjoint from `M_seq k`, `T * n₀ ≤
Fintype.card κ - (M_seq 0).card ≤ Fintype.card κ`, and `T ≤ Fintype.card κ / n₀ ≤ (Fintype.card κ +
n₀ - 1) / n₀`. -/
theorem batch_columnGen_steps_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {n₀ T : ℕ} (hn₀ : 0 < n₀)
    (M_seq : ℕ → Finset κ)
    (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (I_seq : ℕ → Finset κ)
    (hkkt : ∀ k < T, IsKKTPair (submatrixCols (M_bar := M_seq k) X) (u_seq k) (H_seq k))
    (hviol : ∀ k < T, ∀ i ∈ I_seq k, 0 < col X i ⬝ᵥ (H_seq k *ᵥ col X i) - (n : ℝ))
    (hbatch : ∀ k < T, n₀ ≤ (I_seq k).card)
    (hstep : ∀ k < T, M_seq (k + 1) = M_seq k ∪ I_seq k) :
    (∀ k < T, Disjoint (M_seq k) (I_seq k)) ∧
      T * n₀ ≤ Fintype.card κ - (M_seq 0).card ∧
      T ≤ Fintype.card κ / n₀ ∧
      T ≤ (Fintype.card κ + n₀ - 1) / n₀ := by
  have hdisj := batch_columnGen_disjoint M_seq u_seq H_seq I_seq hkkt hviol
  have hcard_ge := batch_columnGen_card_ge M_seq I_seq hdisj hbatch le_rfl hstep
  have hT_le : (M_seq 0).card + T * n₀ ≤ Fintype.card κ :=
    (hcard_ge T le_rfl).trans (Finset.card_le_univ _)
  have hmul : T * n₀ ≤ Fintype.card κ - (M_seq 0).card := by omega
  have hmul_full : T * n₀ ≤ Fintype.card κ := by omega
  have hdiv : T ≤ Fintype.card κ / n₀ := (Nat.le_div_iff_mul_le hn₀).mpr hmul_full
  have hceil : Fintype.card κ / n₀ ≤ (Fintype.card κ + n₀ - 1) / n₀ :=
    Nat.div_le_div_right (by omega)
  exact ⟨hdisj, hmul, hdiv, hdiv.trans hceil⟩

/-- Specialization of `batch_columnGen_steps_le` to `κ = Fin m`, giving `T ≤ (m + n₀ - 1) / n₀`
(`⌈m / n₀⌉`). -/
theorem batch_columnGen_fin_steps_le {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) ℝ} {n₀ T : ℕ} (hn₀ : 0 < n₀)
    (M_seq : ℕ → Finset (Fin m))
    (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (I_seq : ℕ → Finset (Fin m))
    (hkkt : ∀ k < T, IsKKTPair (submatrixCols (M_bar := M_seq k) X) (u_seq k) (H_seq k))
    (hviol : ∀ k < T, ∀ i ∈ I_seq k, 0 < col X i ⬝ᵥ (H_seq k *ᵥ col X i) - (n : ℝ))
    (hbatch : ∀ k < T, n₀ ≤ (I_seq k).card)
    (hstep : ∀ k < T, M_seq (k + 1) = M_seq k ∪ I_seq k) :
    T ≤ m / n₀ ∧ T ≤ (m + n₀ - 1) / n₀ := by
  have h := batch_columnGen_steps_le hn₀ M_seq u_seq H_seq I_seq hkkt hviol hbatch hstep
  have h1 := h.2.2.1
  have h2 := h.2.2.2
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

/-- **Batch-$n_0$ Ceiling Iteration Bound (Remark 3)**: if every step `k < T - 1` adds a batch
`I_seq k` of at least `n₀ > 0` violated columns and step `T - 1` (when `0 < T`) adds at least one
violated column, then `T ≤ (Fintype.card κ + n₀ - 1) / n₀` (`⌈|κ| / n₀⌉`), covering the case
where `n₀ ∤ Fintype.card κ`. -/
theorem batch_columnGen_ceil_steps_le {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {n₀ T : ℕ} (hn₀ : 0 < n₀)
    (M_seq : ℕ → Finset κ)
    (u_seq : ∀ k, M_seq k → ℝ)
    (H_seq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (I_seq : ℕ → Finset κ)
    (hkkt : ∀ k < T, IsKKTPair (submatrixCols (M_bar := M_seq k) X) (u_seq k) (H_seq k))
    (hviol : ∀ k < T, ∀ i ∈ I_seq k, 0 < col X i ⬝ᵥ (H_seq k *ᵥ col X i) - (n : ℝ))
    (hbatch : ∀ k < T - 1, n₀ ≤ (I_seq k).card)
    (hlast : 0 < T → 1 ≤ (I_seq (T - 1)).card)
    (hstep : ∀ k < T, M_seq (k + 1) = M_seq k ∪ I_seq k) :
    T ≤ (Fintype.card κ + n₀ - 1) / n₀ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Nat.zero_le _
  · have hdisj := batch_columnGen_disjoint M_seq u_seq H_seq I_seq hkkt hviol
    have hcard_ge := batch_columnGen_card_ge M_seq I_seq hdisj hbatch (Nat.sub_le T 1) hstep
    have hprev := hcard_ge (T - 1) le_rfl
    have hlt : T - 1 < T := Nat.sub_lt hT Nat.one_pos
    have hlast_union : (M_seq T).card = (M_seq (T - 1)).card + (I_seq (T - 1)).card := by
      have hsucc : M_seq T = M_seq (T - 1) ∪ I_seq (T - 1) := by
        simpa [Nat.sub_add_cancel hT] using hstep (T - 1) hlt
      rw [hsucc, Finset.card_union_of_disjoint (hdisj (T - 1) hlt)]
    have hT_le : (M_seq 0).card + (T - 1) * n₀ + 1 ≤ Fintype.card κ := by
      calc (M_seq 0).card + (T - 1) * n₀ + 1
          ≤ (M_seq (T - 1)).card + (I_seq (T - 1)).card := Nat.add_le_add hprev (hlast hT)
        _ = (M_seq T).card := hlast_union.symm
        _ ≤ Fintype.card κ := Finset.card_le_univ _
    have hmul : T * n₀ ≤ Fintype.card κ + n₀ - 1 := by
      calc T * n₀ = ((T - 1) + 1) * n₀ := by rw [Nat.sub_add_cancel hT]
        _ = (T - 1) * n₀ + n₀ := Nat.add_one_mul _ _
        _ ≤ Fintype.card κ + n₀ - 1 := by omega
    exact (Nat.le_div_iff_mul_le hn₀).mpr hmul

end PureColumnGeneration

end Papers.arxiv_2507_03210
