module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2510_00850.DualReformulation

/-!
# Fast Cut Generation, Threshold Index, and Structural Properties of Pareto Cuts

This module formalizes Sections 4.2–4.3 and Appendices D, E, and H.1.3 of Hassaan Khalid and
Bradley Sturt, *Assortment Optimization and the Sample Average Approximation*
(`arXiv:2510.00850v1`), under standard Lean axioms:

1. **Fast cut-generation algorithms and initial cuts**: Phase 1 separable convex decomposition
   `chainTermObj` (`ConvexOn` and `Continuous` per coordinate, compactness of `ChainDualFeasible`,
   and optimal chain-cut existence on `RelaxedAssortment`), Phase 2 closed-form `phase2FirstIdx`
   and `phase2ChainCut` (`prop:phase2:optimal`), and the constant initial cut `initialChainCut`.
2. **Threshold index, structural properties, and illustrative examples**: threshold index
   `thresholdIdx` ($T_k(\delta)$), structural properties `PropNotSpecial`, `PropForward`,
   `PropGap`, and `PropReverse` (`IsParetoStructured`), and four concrete illustrative examples
   (`Examples 1–4` in Appendix E) demonstrating that omitting any single property admits an optimal
   chain cut that is strictly dominated and hence not Pareto.

## Main declarations

* `Papers.arxiv_2510_00850.chainTermObj`,
  `Papers.arxiv_2510_00850.chainDualObj_eq_sum_chainTermObj`,
  `Papers.arxiv_2510_00850.convexOn_chainTermObj`,
  `Papers.arxiv_2510_00850.isCompact_chainDualFeasible`,
  `Papers.arxiv_2510_00850.exists_isOptimalChainCut`.
* `Papers.arxiv_2510_00850.phase2FirstIdx`, `Papers.arxiv_2510_00850.phase2ChainCut`,
  `Papers.arxiv_2510_00850.prop_phase2_optimal`, `Papers.arxiv_2510_00850.initialChainCut`.
* `Papers.arxiv_2510_00850.thresholdSet`, `Papers.arxiv_2510_00850.thresholdIdx`,
  `Papers.arxiv_2510_00850.PropNotSpecial`, `Papers.arxiv_2510_00850.PropForward`,
  `Papers.arxiv_2510_00850.PropGap`, `Papers.arxiv_2510_00850.PropReverse`,
  `Papers.arxiv_2510_00850.IsParetoStructured`,
  `Papers.arxiv_2510_00850.example_property1_violated`,
  `Papers.arxiv_2510_00850.example_property2_violated`,
  `Papers.arxiv_2510_00850.example_property3_violated`,
  `Papers.arxiv_2510_00850.example_property4_violated`.

## Source correspondence

* `\label{sec:main_alg:algs}`, `\label{appx:extra_experiments:initial_cuts}`:
  `chainTermObj`, `chainDualObj_eq_sum_chainTermObj`, `convexOn_chainTermObj`,
  `continuous_chainTermObj`, `isCompact_chainDualFeasible`, `exists_isOptimalChainCut`,
  `phase2FirstIdx`, `phase2ChainCut`, `prop_phase2_optimal`, `initialChainCut`.
* `\label{sec:characterization_pareto}`,
  `\label{example:property4:violated}`: `thresholdSet`, `thresholdIdx`, `PropNotSpecial`,
  `PropForward`, `PropGap`, `PropReverse`, `IsParetoStructured`,
  `example_property1_violated`, `example_property2_violated`, `example_property3_violated`,
  `example_property4_violated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset

/-! ### 1. Fast Cut-Generation Algorithms and Initial Cuts -/

/-- Separable univariate term $C_{k,\ell}(x, d)$ of the Phase 1 decomposition of $J_k(x, \delta)$
for `1 ≤ numPreferred σk`. -/
def chainTermObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) (d : ℝ) : ℝ :=
  if h0 : ℓ.val = 0 then
    (max 0 (r (prefProduct σk 0) - d) + d) * x (prefProduct σk 0)
  else if hL : ℓ.val < numPreferred σk then
    (max 0 (r (prefProduct σk ℓ) - d) + d) * x (prefProduct σk ℓ) -
      d * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)
  else
    (1 - x (prefProduct σk ⟨numPreferred σk - 1, by omega⟩)) * d

lemma chainTermObj_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) (d : ℝ) :
    chainTermObj r σk x ℓ d =
      if h0 : ℓ.val = 0 then
        (max 0 (r (prefProduct σk 0) - d) + d) * x (prefProduct σk 0)
      else if hL : ℓ.val < numPreferred σk then
        (max 0 (r (prefProduct σk ℓ) - d) + d) * x (prefProduct σk ℓ) -
          d * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)
      else
        (1 - x (prefProduct σk ⟨numPreferred σk - 1, by omega⟩)) * d := rfl

lemma chainTermObj_zero {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (d : ℝ) :
    chainTermObj r σk x 0 d = (max 0 (r (prefProduct σk 0) - d) + d) * x (prefProduct σk 0) := by
  simp [chainTermObj_def]

lemma chainTermObj_mid {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) {ℓ : Fin (numPreferred σk + 1)} (h0 : ℓ.val ≠ 0)
    (hL : ℓ.val < numPreferred σk) (d : ℝ) :
    chainTermObj r σk x ℓ d =
      (max 0 (r (prefProduct σk ℓ) - d) + d) * x (prefProduct σk ℓ) -
        d * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩) := by
  simp only [chainTermObj_def, h0, ↓reduceDIte, hL]

lemma chainTermObj_last {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (hLk : 1 ≤ numPreferred σk) (d : ℝ) :
    chainTermObj r σk x (Fin.last (numPreferred σk)) d =
      (1 - x (prefProduct σk ⟨numPreferred σk - 1, by omega⟩)) * d := by
  have hne : (Fin.last (numPreferred σk) : Fin (numPreferred σk + 1)).val ≠ 0 := by
    simp; omega
  have hnot : ¬ (Fin.last (numPreferred σk) : Fin (numPreferred σk + 1)).val < numPreferred σk := by
    simp
  simp only [chainTermObj_def, hne, ↓reduceDIte, hnot]

/-- **Phase 1 separable objective identity**: whenever `1 ≤ numPreferred σk`,
`chainDualObj r σk x δ = ∑ ℓ, chainTermObj r σk x ℓ (δ ℓ)`. -/
theorem chainDualObj_eq_sum_chainTermObj {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (hLk : 1 ≤ numPreferred σk) (x : Fin (N + 1) → ℝ)
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    chainDualObj r σk x δ =
      ∑ ℓ : Fin (numPreferred σk + 1), chainTermObj r σk x ℓ (δ ℓ) := by
  let L := numPreferred σk
  have hL_pos : 0 < L := hLk
  let Lm1 : ℕ := L - 1
  have hL_eq : Lm1 + 1 = L := Nat.sub_add_cancel hL_pos
  rw [chainDualObj_def, Fin.sum_univ_castSucc, chainTermObj_last r σk x hLk]
  have hrew :
      ∑ ℓ : Fin L,
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) =
        ∑ ℓ : Fin L, (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) + δ ℓ.castSucc) *
            x (prefProduct σk ℓ.castSucc) -
          ∑ ℓ : Fin L, δ ℓ.succ * x (prefProduct σk ℓ.castSucc) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ ↦ by ring
  have hshift :
      ∑ ℓ : Fin L, δ ℓ.succ * x (prefProduct σk ℓ.castSucc) =
        (∑ ℓ : Fin L,
            if ℓ.val = 0 then 0 else δ ℓ.castSucc * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)) +
          δ (Fin.last L) * x (prefProduct σk ⟨L - 1, by omega⟩) := by
    have hL_sum : ∑ ℓ : Fin L, δ ℓ.succ * x (prefProduct σk ℓ.castSucc) =
        ∑ m ∈ range L,
          if hm : m < L then
            δ ⟨m + 1, Nat.succ_lt_succ hm⟩ * x (prefProduct σk ⟨m, Nat.lt_succ_of_lt hm⟩)
          else 0 := by
      refine sum_bij (fun ℓ _ ↦ ℓ.val) (fun ℓ _ ↦ mem_range.mpr ℓ.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, mem_range.mp hm⟩, mem_univ _, rfl⟩) (fun ℓ _ ↦ ?_)
      simp [ℓ.isLt]; rfl
    have hR_sum :
        (∑ ℓ : Fin L,
            if ℓ.val = 0 then 0 else δ ℓ.castSucc * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)) =
          ∑ m ∈ range Lm1,
            if hm : m < L then
              δ ⟨m + 1, Nat.succ_lt_succ hm⟩ * x (prefProduct σk ⟨m, Nat.lt_succ_of_lt hm⟩)
            else 0 := by
      have h1 :
          (∑ ℓ : Fin L,
              if ℓ.val = 0 then 0 else δ ℓ.castSucc * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)) =
            ∑ m ∈ Ico 1 L,
              if hm : m < L then δ ⟨m, Nat.lt_succ_of_lt hm⟩ *
                x (prefProduct σk ⟨m - 1, by omega⟩) else 0 := by
        have hsplit0 : (univ : Finset (Fin L)) = insert ⟨0, hL_pos⟩ (univ.erase ⟨0, hL_pos⟩) :=
          (insert_erase (mem_univ _)).symm
        rw [hsplit0, sum_insert (notMem_erase _ _)]
        simp only [ite_true, zero_add]
        refine sum_bij (fun ℓ _ ↦ ℓ.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
        · intro ℓ hℓ
          have hne : ℓ.val ≠ 0 := fun h ↦ (mem_erase.mp hℓ).1 (Fin.ext h)
          exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, ℓ.isLt⟩
        · intro m hm
          have hpos : 0 < m := (mem_Ico.mp hm).1
          refine ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_erase.mpr ⟨fun h ↦ hpos.ne' (Fin.ext_iff.mp h),
            mem_univ _⟩, rfl⟩
        · intro ℓ hℓ
          have hne : ℓ.val ≠ 0 := fun h ↦ (mem_erase.mp hℓ).1 (Fin.ext h)
          simp only [hne, ite_false, ℓ.isLt, ↓reduceDIte]
          rfl
      rw [h1]
      refine sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
      · intro a ha b hb hab; simp only [mem_Ico] at ha hb; omega
      · intro m hm
        simp only [mem_range] at hm
        exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        have hmL : m < L := (mem_Ico.mp hm).2
        have hm1L : m - 1 < L := by omega
        simp only [hmL, hm1L, ↓reduceDIte]
        have hidx : (⟨m, Nat.lt_succ_of_lt hmL⟩ : Fin (L + 1)) =
            ⟨(m - 1) + 1, Nat.succ_lt_succ hm1L⟩ := Fin.ext (Nat.sub_add_cancel hm1).symm
        rw [hidx]
    have hlt : Lm1 < L := Nat.sub_lt hL_pos one_pos
    have hrange_eq :
        (∑ m ∈ range L,
            if hm : m < L then δ ⟨m + 1, Nat.succ_lt_succ hm⟩ *
              x (prefProduct σk ⟨m, Nat.lt_succ_of_lt hm⟩) else 0) =
          ∑ m ∈ range (Lm1 + 1),
            if hm : m < L then δ ⟨m + 1, Nat.succ_lt_succ hm⟩ *
              x (prefProduct σk ⟨m, Nat.lt_succ_of_lt hm⟩) else 0 := by
      rw [hL_eq]
    rw [hL_sum, hR_sum, hrange_eq, sum_range_succ]
    simp only [hlt, ↓reduceDIte]
    have hlast_eq : (⟨Lm1 + 1, Nat.succ_lt_succ hlt⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hL_eq
    have hpref_eq : (⟨Lm1, Nat.lt_succ_of_lt hlt⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := rfl
    rw [hlast_eq, hpref_eq]
  have hRHS_sum :
      ∑ ℓ : Fin L, chainTermObj r σk x ℓ.castSucc (δ ℓ.castSucc) =
        ∑ ℓ : Fin L, (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) + δ ℓ.castSucc) *
            x (prefProduct σk ℓ.castSucc) -
          ∑ ℓ : Fin L,
            if ℓ.val = 0 then 0 else δ ℓ.castSucc * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h0 : ℓ.val = 0
    · have hℓ0 : ℓ.castSucc = 0 := Fin.ext h0
      rw [hℓ0, chainTermObj_zero, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]
    · rw [chainTermObj_mid r σk x h0 ℓ.isLt, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      rfl
  rw [hrew, hshift, hRHS_sum]
  ring

/-- For every `x ∈ RelaxedAssortment N` and every index `ℓ : Fin (numPreferred σk + 1)`, the
coordinate function `d ↦ chainTermObj r σk x ℓ d` is convex on `Set.univ`. -/
theorem convexOn_chainTermObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ RelaxedAssortment N) (ℓ : Fin (numPreferred σk + 1)) :
    ConvexOn ℝ Set.univ (chainTermObj r σk x ℓ) := by
  have hmax_conv : ∀ c : ℝ, ConvexOn ℝ Set.univ (fun d : ℝ ↦ max 0 (c - d) + d) := by
    intro c
    refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
    have h1 : 0 ≤ a * max 0 (c - d₁) + b * max 0 (c - d₂) :=
      add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    have h2 : c - (a * d₁ + b * d₂) ≤ a * max 0 (c - d₁) + b * max 0 (c - d₂) := by
      have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      calc c - (a * d₁ + b * d₂) = a * (c - d₁) + b * (c - d₂) := by linarith
        _ ≤ a * max 0 (c - d₁) + b * max 0 (c - d₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    simp only [smul_eq_mul]
    linarith [max_le h1 h2]
  have hlin_conv : ∀ m : ℝ, ConvexOn ℝ Set.univ (fun d : ℝ ↦ m * d) := fun m ↦
    ⟨convex_univ, fun d₁ _ d₂ _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  by_cases h0 : ℓ.val = 0
  · have hfn : chainTermObj r σk x ℓ =
        fun d ↦ x (prefProduct σk 0) * (max 0 (r (prefProduct σk 0) - d) + d) := by
      ext d; simp only [chainTermObj_def, h0, ↓reduceDIte]; ring
    rw [hfn]
    exact (hmax_conv _).smul (hx.1 _).1
  · by_cases hL : ℓ.val < numPreferred σk
    · have hfn : chainTermObj r σk x ℓ =
          (fun d ↦ x (prefProduct σk ℓ) * (max 0 (r (prefProduct σk ℓ) - d) + d)) +
            fun d ↦ (-x (prefProduct σk ⟨ℓ.val - 1, by omega⟩)) * d := by
        ext d
        simp only [chainTermObj_def, h0, ↓reduceDIte, hL, Pi.add_apply]
        ring
      rw [hfn]
      exact ((hmax_conv _).smul (hx.1 _).1).add (hlin_conv _)
    · have hfn : chainTermObj r σk x ℓ =
          fun d ↦ (1 - x (prefProduct σk ⟨numPreferred σk - 1, by omega⟩)) * d := by
        ext d; simp only [chainTermObj_def, h0, ↓reduceDIte, hL]
      rw [hfn]
      exact hlin_conv _

/-- Every coordinate objective `d ↦ chainTermObj r σk x ℓ d` is continuous on `ℝ`. -/
theorem continuous_chainTermObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) :
    Continuous (chainTermObj r σk x ℓ) := by
  by_cases h0 : ℓ.val = 0
  · have hfn : chainTermObj r σk x ℓ =
        fun d ↦ (max (0 : ℝ) (r (prefProduct σk 0) - d) + d) * x (prefProduct σk 0) := by
      ext d; simp [chainTermObj_def, h0]
    rw [hfn]
    exact ((continuous_const.max (continuous_const.sub continuous_id)).add continuous_id).mul
      continuous_const
  · by_cases hL : ℓ.val < numPreferred σk
    · have hfn : chainTermObj r σk x ℓ =
          fun d ↦ (max (0 : ℝ) (r (prefProduct σk ℓ) - d) + d) * x (prefProduct σk ℓ) -
            d * x (prefProduct σk ⟨ℓ.val - 1, by omega⟩) := by
        ext d; simp [chainTermObj_def, h0, hL]
      rw [hfn]
      exact (((continuous_const.max (continuous_const.sub continuous_id)).add continuous_id).mul
        continuous_const).sub (continuous_id.mul continuous_const)
    · have hfn : chainTermObj r σk x ℓ =
          fun d ↦ (1 - x (prefProduct σk ⟨numPreferred σk - 1, by omega⟩)) * d := by
        ext d; simp [chainTermObj_def, h0, hL]
      rw [hfn]
      exact continuous_const.mul continuous_id

/-- The objective `δ ↦ chainDualObj r σk x δ` is continuous on `Fin (numPreferred σk + 1) → ℝ`. -/
theorem continuous_chainDualObj {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) :
    Continuous (chainDualObj r σk x) := by
  have hfn : chainDualObj r σk x = fun δ ↦
      δ (Fin.last (numPreferred σk)) +
        ∑ ℓ : Fin (numPreferred σk),
          (max (0 : ℝ) (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) -
            (δ ℓ.succ - δ ℓ.castSucc)) * x (prefProduct σk ℓ.castSucc) := rfl
  rw [hfn]
  refine (continuous_apply _).add (continuous_finsetSum univ fun ℓ _ ↦ ?_)
  exact ((continuous_const.max (continuous_const.sub (continuous_apply ℓ.castSucc))).sub
    ((continuous_apply ℓ.succ).sub (continuous_apply ℓ.castSucc))).mul continuous_const

/-- `ChainDualFeasible r σk` is compact in `Fin (numPreferred σk + 1) → ℝ`. -/
theorem isCompact_chainDualFeasible {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) :
    IsCompact (ChainDualFeasible r σk) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (numPreferred σk + 1) ↦
      Set.Icc (0 : ℝ) (maxConsideredRev r σk)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : ChainDualFeasible r σk ⊆
      Set.pi Set.univ fun _ : Fin (numPreferred σk + 1) ↦
        Set.Icc (0 : ℝ) (maxConsideredRev r σk) := fun δ hδ ℓ _ ↦
    ⟨ChainDualFeasible.nonneg hδ ℓ, ChainDualFeasible.le_maxConsideredRev hδ ℓ⟩
  have hclosed : IsClosed (ChainDualFeasible r σk) := by
    have heq : ChainDualFeasible r σk =
        {δ | 0 ≤ δ 0} ∩ (⋂ (ℓ₁ : Fin (numPreferred σk + 1)) (ℓ₂ : Fin (numPreferred σk + 1)),
          {δ | ℓ₁ ≤ ℓ₂ → δ ℓ₁ ≤ δ ℓ₂}) ∩
          {δ | δ (Fin.last (numPreferred σk)) ≤ maxConsideredRev r σk} := by
      ext δ
      simp only [mem_chainDualFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Monotone]
      tauto
    rw [heq]
    refine ((isClosed_le continuous_const (continuous_apply 0)).inter ?_).inter
      (isClosed_le (continuous_apply _) continuous_const)
    refine isClosed_iInter fun ℓ₁ ↦ isClosed_iInter fun ℓ₂ ↦ ?_
    by_cases hle : ℓ₁ ≤ ℓ₂
    · simpa [hle] using isClosed_le (continuous_apply ℓ₁) (continuous_apply ℓ₂)
    · simp [hle]
  exact hbox.of_isClosed_subset hclosed hsub

/-- Under `IsAssortmentRevenue r`, for every `x : Fin (N + 1) → ℝ`, there exists an optimal
chain cut `δ` attaining `IsOptimalChainCut r σk x δ`. -/
theorem exists_isOptimalChainCut {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ) :
    ∃ δ : Fin (numPreferred σk + 1) → ℝ, IsOptimalChainCut r σk x δ := by
  obtain ⟨δ, hδ_mem, hδ_min⟩ := (isCompact_chainDualFeasible r σk).exists_isMinOn
    (chainDualFeasible_nonempty hr σk) (continuous_chainDualObj r σk x).continuousOn
  exact ⟨δ, hδ_mem, hδ_min⟩

/-- Phase 2 first-purchased index $\ell^* = \min \{\ell \in [L_k+1] : x_{i_{k,\ell}} = 1\}$
(defaulting to `Fin.last (numPreferred σk)` off `BinaryAssortment N`). -/
noncomputable def phase2FirstIdx {N : ℕ} (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) : Fin (numPreferred σk + 1) :=
  by
    classical
    exact if h : (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ x (prefProduct σk ℓ) = 1).Nonempty
      then (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ x (prefProduct σk ℓ) = 1).min' h
      else Fin.last (numPreferred σk)

lemma phase2FirstIdx_mem_filter {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ BinaryAssortment N) :
    x (prefProduct σk (phase2FirstIdx σk x)) = 1 := by
  classical
  have hne : (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦
      x (prefProduct σk ℓ) = 1).Nonempty :=
    ⟨Fin.last (numPreferred σk), by simp [prefProduct_last, hx.2]⟩
  have hmem : phase2FirstIdx σk x ∈
      univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ x (prefProduct σk ℓ) = 1 := by
    have heq : phase2FirstIdx σk x =
        (univ.filter fun ℓ : Fin (numPreferred σk + 1) ↦ x (prefProduct σk ℓ) = 1).min' hne := by
      simp only [phase2FirstIdx, hne, ↓reduceDIte]
    rw [heq]
    exact min'_mem _ hne
  exact (mem_filter.mp hmem).2

lemma phase2FirstIdx_le {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ BinaryAssortment N) {ℓ : Fin (numPreferred σk + 1)}
    (hℓ : x (prefProduct σk ℓ) = 1) :
    phase2FirstIdx σk x ≤ ℓ := by
  classical
  have hne : (univ.filter fun ℓ' : Fin (numPreferred σk + 1) ↦
      x (prefProduct σk ℓ') = 1).Nonempty :=
    ⟨Fin.last (numPreferred σk), by simp [prefProduct_last, hx.2]⟩
  have heq : phase2FirstIdx σk x =
      (univ.filter fun ℓ' : Fin (numPreferred σk + 1) ↦ x (prefProduct σk ℓ') = 1).min' hne := by
    simp only [phase2FirstIdx, hne, ↓reduceDIte]
  rw [heq]
  exact min'_le _ ℓ (mem_filter.mpr ⟨mem_univ ℓ, hℓ⟩)

lemma eq_zero_of_lt_phase2FirstIdx {N : ℕ} {σk : Equiv.Perm (Fin (N + 1))} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ BinaryAssortment N) {ℓ : Fin (numPreferred σk + 1)}
    (hlt : ℓ < phase2FirstIdx σk x) :
    x (prefProduct σk ℓ) = 0 := by
  rcases hx.1 (prefProduct σk ℓ) with h0 | h1
  · exact h0
  · exact absurd (phase2FirstIdx_le hx h1) (not_le_of_gt hlt)

/-- Phase 2 closed-form dual chain vector $\delta$: constant $r_{i_{k,\ell^*}}$ up to $\ell^*$, and
$\bar{r}_k$ above $\ell^*$. -/
noncomputable def phase2ChainCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) : ℝ :=
  if ℓ ≤ phase2FirstIdx σk x then r (prefProduct σk (phase2FirstIdx σk x))
  else maxConsideredRev r σk

lemma phase2ChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) :
    phase2ChainCut r σk x ℓ =
      if ℓ ≤ phase2FirstIdx σk x then r (prefProduct σk (phase2FirstIdx σk x))
      else maxConsideredRev r σk := rfl

@[simp, grind =]
lemma phase2ChainCut_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) :
    phase2ChainCut r σk x ℓ =
      if ℓ ≤ phase2FirstIdx σk x then r (prefProduct σk (phase2FirstIdx σk x))
      else maxConsideredRev r σk := rfl

/-- **Phase 2 Optimality (`prop:phase2:optimal`)**: under `IsAssortmentRevenue r`, for every
`x ∈ BinaryAssortment N`, `phase2ChainCut r σk x` is feasible in `ChainDualFeasible r σk`,
achieves `chainDualObj r σk x (phase2ChainCut r σk x) = r (prefProduct σk (phase2FirstIdx σk x)) =
innerValue r σk x`, and satisfies `IsOptimalChainCut r σk x (phase2ChainCut r σk x)`. -/
theorem prop_phase2_optimal {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {x : Fin (N + 1) → ℝ} (hx : x ∈ BinaryAssortment N) :
    let ℓStar := phase2FirstIdx σk x
    let δ := phase2ChainCut r σk x
    δ ∈ ChainDualFeasible r σk ∧
      chainDualObj r σk x δ = r (prefProduct σk ℓStar) ∧
      r (prefProduct σk ℓStar) = innerValue r σk x ∧
      IsOptimalChainCut r σk x δ := by
  intro ℓStar δ
  have hfeas : δ ∈ ChainDualFeasible r σk := by
    rw [mem_chainDualFeasible_iff]
    refine ⟨?_, fun ℓ₁ ℓ₂ hle ↦ ?_, ?_⟩
    · simp only [δ, phase2ChainCut_apply, Fin.zero_le, ↓reduceIte]
      exact hr.nonneg _
    · simp only [δ, phase2ChainCut_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact le_maxConsideredRev r σk ℓStar
      · exact absurd (hle.trans h2) h1
      · exact le_rfl
    · simp only [δ, phase2ChainCut_apply]
      split_ifs
      · exact le_maxConsideredRev r σk ℓStar
      · exact le_rfl
  have hobj : chainDualObj r σk x δ = r (prefProduct σk ℓStar) := by
    rw [chainDualObj_def]
    by_cases hlast : ℓStar = Fin.last (numPreferred σk)
    · have hδ_last : δ (Fin.last (numPreferred σk)) = r (prefProduct σk ℓStar) := by
        change (if Fin.last (numPreferred σk) ≤ ℓStar then r (prefProduct σk ℓStar)
          else maxConsideredRev r σk) = r (prefProduct σk ℓStar)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hlast ▸ le_rfl) h)]
      have hzero : ∀ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) = 0 := fun ℓ ↦ by
        have hlt : ℓ.castSucc < ℓStar := hlast ▸ Fin.castSucc_lt_last ℓ
        rw [eq_zero_of_lt_phase2FirstIdx hx hlt, mul_zero]
      rw [hδ_last, sum_eq_zero fun ℓ _ ↦ hzero ℓ, add_zero]
    · have hlt_last : ℓStar < Fin.last (numPreferred σk) :=
        lt_of_le_of_ne (Fin.le_last _) hlast
      have hℓStar_val : ℓStar.val < numPreferred σk := by
        simpa [Fin.lt_def] using hlt_last
      let ℓ₀ : Fin (numPreferred σk) := ⟨ℓStar.val, hℓStar_val⟩
      have hℓ₀_cast : ℓ₀.castSucc = ℓStar := Fin.ext rfl
      have hδ_last : δ (Fin.last (numPreferred σk)) = maxConsideredRev r σk := by
        change (if Fin.last (numPreferred σk) ≤ ℓStar then r (prefProduct σk ℓStar)
          else maxConsideredRev r σk) = maxConsideredRev r σk
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt_last))
      have hsum_single :
          ∑ ℓ : Fin (numPreferred σk),
              (max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) *
                x (prefProduct σk ℓ.castSucc) =
            -(maxConsideredRev r σk - r (prefProduct σk ℓStar)) := by
        rw [sum_eq_single ℓ₀]
        · have hsucc_gt : ℓStar < ℓ₀.succ := by
            simp only [Fin.lt_def, Fin.val_succ, ℓ₀]
            omega
          have hδ0 : δ ℓ₀.castSucc = r (prefProduct σk ℓStar) := by
            change (if ℓ₀.castSucc ≤ ℓStar then r (prefProduct σk ℓStar)
              else maxConsideredRev r σk) = r (prefProduct σk ℓStar)
            rw [hℓ₀_cast]; exact ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)
          have hδ1 : δ ℓ₀.succ = maxConsideredRev r σk := by
            change (if ℓ₀.succ ≤ ℓStar then r (prefProduct σk ℓStar)
              else maxConsideredRev r σk) = maxConsideredRev r σk
            exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hsucc_gt))
          have hx1 : x (prefProduct σk ℓ₀.castSucc) = 1 := by
            rw [hℓ₀_cast]
            exact phase2FirstIdx_mem_filter hx
          rw [hδ0, hδ1, hx1, hℓ₀_cast, mul_one, sub_self, max_eq_left le_rfl]
          ring
        · intro ℓ _ hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt' : ℓ.castSucc < ℓStar := by
              rw [← hℓ₀_cast]; exact Fin.castSucc_lt_castSucc_iff.mpr hlt
            rw [eq_zero_of_lt_phase2FirstIdx hx hlt', mul_zero]
          · have hgt1 : ℓStar < ℓ.castSucc := by
              rw [← hℓ₀_cast]; exact Fin.castSucc_lt_castSucc_iff.mpr hgt
            have hgt2 : ℓStar < ℓ.succ := hgt1.trans ℓ.castSucc_lt_succ
            have hδ0 : δ ℓ.castSucc = maxConsideredRev r σk := by
              change (if ℓ.castSucc ≤ ℓStar then r (prefProduct σk ℓStar)
                else maxConsideredRev r σk) = maxConsideredRev r σk
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt1))
            have hδ1 : δ ℓ.succ = maxConsideredRev r σk := by
              change (if ℓ.succ ≤ ℓStar then r (prefProduct σk ℓStar)
                else maxConsideredRev r σk) = maxConsideredRev r σk
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hgt2))
            rw [hδ0, hδ1, max_eq_left (sub_nonpos.mpr (le_maxConsideredRev r σk _))]
            ring
        · intro hnot; exact absurd (mem_univ ℓ₀) hnot
      rw [hδ_last, hsum_single]
      ring
  have hinner : r (prefProduct σk ℓStar) = innerValue r σk x := by
    let S := (assortmentIndicatorEquiv N).symm ⟨x, hx⟩
    have hS : Fin.last N ∈ S.1 := S.2
    have hx_ind : x = assortmentIndicator S.1 := by
      have happ := (assortmentIndicatorEquiv N).apply_symm_apply ⟨x, hx⟩
      exact (congrArg Subtype.val happ).symm
    obtain ⟨y, hy, _⟩ := exists_isMisicFeasible_assortmentIndicator r (fun _ : Fin 1 ↦ σk)
      (fun _ ↦ 1) hS
    have hy0 : IsMisicYFeasible σk x (y 0) := by
      simpa [hx_ind] using hy.2 0
    have hy0_opt : innerPrimalObj r σk (y 0) = innerValue r σk x := by
      refine le_antisymm (le_csSup (bddAbove_innerPrimalObj r σk x) ⟨y 0, hy0, rfl⟩) ?_
      refine csSup_le ((innerPrimalFeasible_nonempty σk
        (binaryAssortment_subset_relaxedAssortment N hx)).image _) ?_
      rintro _ ⟨y', hy', rfl⟩
      obtain ⟨_, _, huniq⟩ := existsUnique_isMisicYFeasible_assortmentIndicator σk hS
      have hy_eq : y' = y 0 :=
        (huniq y' (by simpa [hx_ind] using hy')).trans (huniq (y 0) (hy.2 0)).symm
      rw [hy_eq]
    have hrank_eq : innerPrimalObj r σk (y 0) = rankingAssortmentRev r σk S.1 := by
      rw [innerPrimalObj_def]
      exact sum_sortedProduct_mul_eq_rankingAssortmentRev r σk hS (hy.2 0)
    have hmin_rev : rankingAssortmentRev r σk S.1 = r (prefProduct σk ℓStar) := by
      obtain ⟨hiS, hle, hrev⟩ := rankingAssortmentRev_eq_min r σk ⟨Fin.last N, hS⟩
      rw [hrev]
      congr 1
      let ℓm : Fin (N + 1) :=
        (S.1.image σk).min' (Finset.image_nonempty.mpr ⟨Fin.last N, hS⟩)
      have hle_last : ℓm ≤ σk (Fin.last N) :=
        min'_le _ _ (mem_image_of_mem σk hS)
      have hℓm_lt : ℓm.val < numPreferred σk + 1 := by
        rw [numPreferred_def]
        exact Nat.lt_succ_of_le (Fin.le_def.mp hle_last)
      let ℓm_pref : Fin (numPreferred σk + 1) := ⟨ℓm.val, hℓm_lt⟩
      have hsp_eq : sortedProduct σk ℓm = prefProduct σk ℓm_pref := by
        rw [prefProduct_def]
      have hmem : sortedProduct σk ℓm ∈ S.1 := hiS
      have hxm1 : x (prefProduct σk ℓm_pref) = 1 := by
        rw [← hsp_eq, hx_ind, assortmentIndicator_apply]; simp [hmem]
      have h1 : ℓStar ≤ ℓm_pref := phase2FirstIdx_le hx hxm1
      have hℓStar_mem : prefProduct σk ℓStar ∈ S.1 := by
        have h1' : x (prefProduct σk ℓStar) = 1 := @phase2FirstIdx_mem_filter N σk x hx
        rw [hx_ind, assortmentIndicator_apply] at h1'
        split_ifs at h1' with hmem
        · exact hmem
        · norm_num at h1'
      have h2 : ℓm ≤ σk (prefProduct σk ℓStar) := hle _ hℓStar_mem
      have hℓm_val_le : ℓm_pref.val ≤ ℓStar.val := by
        simpa [ℓm_pref, Fin.le_def, apply_prefProduct_val] using h2
      have heq_pref : ℓm_pref = ℓStar := le_antisymm (Fin.le_def.mpr hℓm_val_le) h1
      exact hsp_eq.trans (congrArg (prefProduct σk) heq_pref)
    rw [← hy0_opt, hrank_eq, hmin_rev]
  have hopt : IsOptimalChainCut r σk x δ := by
    refine ⟨hfeas, fun δ' hδ' ↦ ?_⟩
    change chainDualObj r σk x δ ≤ chainDualObj r σk x δ'
    rw [hobj, hinner]
    exact innerValue_le_chainDualObj hr σk (binaryAssortment_subset_relaxedAssortment N hx) hδ'
  exact ⟨hfeas, hobj, hinner, hopt⟩

/-- Initial cut chain vector (`H_extra_experiments.tex:110`): constant vector equal to
`maxConsideredRev r σk`. -/
noncomputable def initialChainCut {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    Fin (numPreferred σk + 1) → ℝ :=
  fun _ ↦ maxConsideredRev r σk

lemma initialChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1))) :
    initialChainCut r σk = fun _ ↦ maxConsideredRev r σk := rfl

@[simp, grind =]
lemma initialChainCut_apply {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (ℓ : Fin (numPreferred σk + 1)) :
    initialChainCut r σk ℓ = maxConsideredRev r σk := rfl

/-- Under `IsAssortmentRevenue r`, `initialChainCut r σk ∈ ChainDualFeasible r σk`. -/
theorem initialChainCut_mem_chainDualFeasible {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1))) :
    initialChainCut r σk ∈ ChainDualFeasible r σk :=
  ⟨maxConsideredRev_nonneg hr σk, fun _ _ _ ↦ le_rfl, le_rfl⟩

/-- For every `x`, `chainDualObj r σk x (initialChainCut r σk) = maxConsideredRev r σk`. -/
theorem chainDualObj_initialChainCut {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ) :
    chainDualObj r σk x (initialChainCut r σk) = maxConsideredRev r σk := by
  rw [chainDualObj_def]
  simp only [initialChainCut_apply, sub_self, sub_zero]
  have hzero : ∑ ℓ : Fin (numPreferred σk),
      max 0 (r (prefProduct σk ℓ.castSucc) - maxConsideredRev r σk) *
        x (prefProduct σk ℓ.castSucc) = 0 := by
    refine sum_eq_zero fun ℓ _ ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (le_maxConsideredRev r σk _)), zero_mul]
  rw [hzero, add_zero]

/-! ### 2. Threshold Index $T_k(\delta)$, Structural Properties, and Illustrative Examples -/

/-- Set of prefix indices $\ell \in \{0, \dots, L_k\}$ where $\delta_\ell \le r_{i_{k,\ell}}$. -/
noncomputable def thresholdSet {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Finset (Fin (numPreferred σk + 1)) := by
  classical
  exact univ.filter fun ℓ ↦ δ ℓ ≤ r (prefProduct σk ℓ)

lemma thresholdSet_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    thresholdSet r σk δ =
      @Finset.filter _ (fun ℓ ↦ δ ℓ ≤ r (prefProduct σk ℓ)) (Classical.decPred _) univ := by
  classical
  rfl

@[simp, grind =]
lemma mem_thresholdSet_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} {ℓ : Fin (numPreferred σk + 1)} :
    ℓ ∈ thresholdSet r σk δ ↔ δ ℓ ≤ r (prefProduct σk ℓ) := by
  classical
  simp [thresholdSet]

/-- Threshold index $T_k(\delta) = \max \{\ell \in \{0, \dots, L_k\} : \delta_\ell \le
r_{i_{k,\ell}}\}$ (returning `0` when the filter is empty). -/
noncomputable def thresholdIdx {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Fin (numPreferred σk + 1) :=
  if h : (thresholdSet r σk δ).Nonempty then (thresholdSet r σk δ).max' h else 0

lemma thresholdIdx_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    thresholdIdx r σk δ =
      if h : (thresholdSet r σk δ).Nonempty then (thresholdSet r σk δ).max' h else 0 := rfl

/-- For every `δ ∈ ChainDualFeasible r σk`, `thresholdSet r σk δ` is nonempty (because
`maxConsideredRev r σk` is attained at some prefix product). -/
theorem thresholdSet_nonempty {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    (thresholdSet r σk δ).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := exists_prefProduct_eq_maxConsideredRev r σk
  refine ⟨ℓ, mem_thresholdSet_iff.mpr ?_⟩
  rw [hℓ]
  exact ChainDualFeasible.le_maxConsideredRev hδ ℓ

/-- For every `δ ∈ ChainDualFeasible r σk`, `δ (thresholdIdx r σk δ) ≤
r (prefProduct σk (thresholdIdx r σk δ))`. -/
theorem thresholdIdx_le_prefRev {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    δ (thresholdIdx r σk δ) ≤ r (prefProduct σk (thresholdIdx r σk δ)) := by
  have hne := thresholdSet_nonempty r σk hδ
  have hmem : thresholdIdx r σk δ ∈ thresholdSet r σk δ := by
    have heq : thresholdIdx r σk δ = (thresholdSet r σk δ).max' hne := by
      simp only [thresholdIdx_def, hne, ↓reduceDIte]
    rw [heq]
    exact max'_mem _ hne
  exact mem_thresholdSet_iff.mp hmem

/-- Any index `ℓ` with `δ ℓ ≤ r (prefProduct σk ℓ)` satisfies `ℓ ≤ thresholdIdx r σk δ`. -/
theorem le_thresholdIdx_of_le_prefRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) {δ : Fin (numPreferred σk + 1) → ℝ}
    {ℓ : Fin (numPreferred σk + 1)} (hℓ : δ ℓ ≤ r (prefProduct σk ℓ)) :
    ℓ ≤ thresholdIdx r σk δ := by
  have hne : (thresholdSet r σk δ).Nonempty := ⟨ℓ, mem_thresholdSet_iff.mpr hℓ⟩
  have heq : thresholdIdx r σk δ = (thresholdSet r σk δ).max' hne := by
    simp only [thresholdIdx_def, hne, ↓reduceDIte]
  rw [heq]
  exact le_max' _ _ (mem_thresholdSet_iff.mpr hℓ)

/-- Every index `ℓ` strictly above `thresholdIdx r σk δ` satisfies `r (prefProduct σk ℓ) < δ ℓ`.
-/
theorem lt_of_thresholdIdx_lt {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    {δ : Fin (numPreferred σk + 1) → ℝ} {ℓ : Fin (numPreferred σk + 1)}
    (hlt : thresholdIdx r σk δ < ℓ) :
    r (prefProduct σk ℓ) < δ ℓ := by
  by_contra! hle
  exact not_le_of_gt hlt (le_thresholdIdx_of_le_prefRev r σk hle)

/-- Under `IsAssortmentRevenue r`, any `δ ∈ ChainDualFeasible r σk` with
`0 < δ (Fin.last (numPreferred σk))` satisfies
`thresholdIdx r σk δ < Fin.last (numPreferred σk)`. -/
theorem thresholdIdx_lt_last_of_pos {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hpos : 0 < δ (Fin.last (numPreferred σk))) :
    thresholdIdx r σk δ < Fin.last (numPreferred σk) := by
  refine lt_of_le_of_ne (Fin.le_last _) fun heq ↦ ?_
  have hne := thresholdSet_nonempty r σk hδ
  have hmax : (thresholdSet r σk δ).max' hne = Fin.last (numPreferred σk) := by
    have heq' : thresholdIdx r σk δ = (thresholdSet r σk δ).max' hne := by
      simp only [thresholdIdx_def, hne, ↓reduceDIte]
    rwa [← heq']
  have hle := mem_thresholdSet_iff.mp (hmax ▸ max'_mem _ hne)
  rw [prefProduct_last, hr.last_eq_zero] at hle
  exact not_lt_of_ge hle hpos

/-- Structural property ensuring the threshold index exceeds the first index:
`0 < thresholdIdx r σk δ` (in 1-based paper indexing, $T_k(\delta) > 1$). -/
def PropNotSpecial {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  (0 : Fin (numPreferred σk + 1)) < thresholdIdx r σk δ

lemma propNotSpecial_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    PropNotSpecial r σk δ = ((0 : Fin (numPreferred σk + 1)) < thresholdIdx r σk δ) := rfl

@[simp, grind =]
lemma propNotSpecial_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    PropNotSpecial r σk δ ↔ (0 : Fin (numPreferred σk + 1)) < thresholdIdx r σk δ := .rfl

/-- Forward-cap property at the first index: `δ 0 ≤ r (prefProduct σk 0)`. -/
def PropForward {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  δ 0 ≤ r (prefProduct σk 0)

lemma propForward_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    PropForward r σk δ = (δ 0 ≤ r (prefProduct σk 0)) := rfl

@[simp, grind =]
lemma propForward_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    PropForward r σk δ ↔ δ 0 ≤ r (prefProduct σk 0) := .rfl

/-- Gap-closure property at intermediate indices `ℓ : Fin (numPreferred σk)` with `0 < ℓ.val`:
whenever `δ ℓ.castSucc < r (prefProduct σk ℓ.castSucc)`, we have `δ ℓ.castSucc = δ ℓ.succ`. -/
def PropGap {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  ∀ ℓ : Fin (numPreferred σk),
    0 < ℓ.val → δ ℓ.castSucc < r (prefProduct σk ℓ.castSucc) → δ ℓ.castSucc = δ ℓ.succ

lemma propGap_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    PropGap r σk δ =
      (∀ ℓ : Fin (numPreferred σk),
        0 < ℓ.val → δ ℓ.castSucc < r (prefProduct σk ℓ.castSucc) → δ ℓ.castSucc = δ ℓ.succ) := rfl

@[simp, grind =]
lemma propGap_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    PropGap r σk δ ↔
      ∀ ℓ : Fin (numPreferred σk),
        0 < ℓ.val → δ ℓ.castSucc < r (prefProduct σk ℓ.castSucc) → δ ℓ.castSucc = δ ℓ.succ := .rfl

/-- Reverse-tail flattening property above the threshold index: for every `ℓ ≥ thresholdIdx r σk δ`,
`δ ℓ = δ (Fin.last (numPreferred σk))`. -/
def PropReverse {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  ∀ ℓ : Fin (numPreferred σk + 1), thresholdIdx r σk δ ≤ ℓ → δ ℓ = δ (Fin.last (numPreferred σk))

lemma propReverse_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    PropReverse r σk δ =
      (∀ ℓ : Fin (numPreferred σk + 1),
        thresholdIdx r σk δ ≤ ℓ → δ ℓ = δ (Fin.last (numPreferred σk))) := rfl

@[simp, grind =]
lemma propReverse_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    PropReverse r σk δ ↔
      ∀ ℓ : Fin (numPreferred σk + 1),
        thresholdIdx r σk δ ≤ ℓ → δ ℓ = δ (Fin.last (numPreferred σk)) := .rfl

/-- Combined four-property characterization of Pareto-structured chain cuts. -/
def IsParetoStructured {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Prop :=
  PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧ PropReverse r σk δ

lemma isParetoStructured_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    IsParetoStructured r σk δ =
      (PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧ PropReverse r σk δ) := rfl

@[simp, grind =]
lemma isParetoStructured_iff {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} :
    IsParetoStructured r σk δ ↔
      PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧ PropReverse r σk δ := .rfl

private lemma prefProduct_one_val {N : ℕ}
    (ℓ : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1)) :
    (prefProduct (1 : Equiv.Perm (Fin (N + 1))) ℓ).val = ℓ.val := rfl

private lemma maxConsideredRev_one_eq {N : ℕ} (r : Fin (N + 1) → ℝ) (m : ℝ)
    (hle : ∀ i : Fin (N + 1), r i ≤ m) (hmem : ∃ i : Fin (N + 1), r i = m) :
    maxConsideredRev r (1 : Equiv.Perm (Fin (N + 1))) = m := by
  refine le_antisymm ?_ ?_
  · rw [maxConsideredRev_def]
    refine Finset.max'_le _ _ _ fun v hv ↦ ?_
    obtain ⟨ℓ, rfl⟩ := mem_consideredRevenues_iff.mp hv
    exact hle _
  · obtain ⟨i, rfl⟩ := hmem
    have hL : numPreferred (1 : Equiv.Perm (Fin (N + 1))) = N := rfl
    let ℓ : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1) :=
      ⟨i.val, by omega⟩
    have hi : prefProduct (1 : Equiv.Perm (Fin (N + 1))) ℓ = i := Fin.ext rfl
    rw [← hi]
    exact le_maxConsideredRev r 1 ℓ

private lemma fin_chainDualFeasible_one {N : ℕ} (r : Fin (N + 1) → ℝ)
    (hrBar : maxConsideredRev r 1 = 10)
    (δ : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1) → ℝ)
    (h0 : 0 ≤ δ 0) (hmono : ∀ a b, a ≤ b → δ a ≤ δ b)
    (hlast : δ (Fin.last (numPreferred (1 : Equiv.Perm (Fin (N + 1))))) ≤ 10) :
    δ ∈ ChainDualFeasible r 1 :=
  ⟨h0, fun a b hab ↦ hmono a b hab, by rw [hrBar]; exact hlast⟩

private lemma fin_thresholdIdx_eq {N : ℕ} (r : Fin (N + 1) → ℝ)
    {δ : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r 1) (t : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1))
    (ht : δ t ≤ r (prefProduct 1 t))
    (hgt : ∀ ℓ, t < ℓ → r (prefProduct 1 ℓ) < δ ℓ) :
    thresholdIdx r 1 δ = t := by
  refine le_antisymm ?_ (le_thresholdIdx_of_le_prefRev r 1 ht)
  have hne := thresholdSet_nonempty r 1 hδ
  have heq : thresholdIdx r 1 δ = (thresholdSet r 1 δ).max' hne := by
    simp only [thresholdIdx_def, hne, ↓reduceDIte]
  rw [heq, Finset.max'_le_iff]
  intro ℓ hℓ
  by_contra! hlt
  exact not_le_of_gt (hgt ℓ hlt) (mem_thresholdSet_iff.mp hℓ)


private lemma fin_phase2FirstIdx_one_eq {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : x ∈ BinaryAssortment N)
    (idx : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1))
    (h1 : x (prefProduct 1 idx) = 1)
    (h0 : ∀ j : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1),
      j < idx → x (prefProduct 1 j) ≠ 1) :
    phase2FirstIdx 1 x = idx := by
  refine le_antisymm (phase2FirstIdx_le hx h1) ?_
  by_contra! hlt
  exact h0 (phase2FirstIdx 1 x) hlt (@phase2FirstIdx_mem_filter N 1 x hx)

private lemma fin_isOptimalChainCut_one {N : ℕ} {r x : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (hx : x ∈ BinaryAssortment N)
    (idx : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1))
    (h1 : x (prefProduct 1 idx) = 1)
    (h0 : ∀ j : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1),
      j < idx → x (prefProduct 1 j) ≠ 1)
    {δ : Fin (numPreferred (1 : Equiv.Perm (Fin (N + 1))) + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r 1)
    (hobj : chainDualObj r 1 x δ = r (prefProduct 1 idx)) :
    IsOptimalChainCut r 1 x δ := by
  refine ⟨hδ, fun γ hγ ↦ ?_⟩
  change chainDualObj r 1 x δ ≤ chainDualObj r 1 x γ
  have hinner := innerValue_le_chainDualObj hr 1
    (binaryAssortment_subset_relaxedAssortment N hx) hγ
  obtain ⟨_, _, hval, _⟩ := prop_phase2_optimal hr 1 hx
  have hidx := fin_phase2FirstIdx_one_eq hx idx h1 h0
  rw [hobj, ← hidx, hval]
  exact hinner

private lemma not_isParetoChainCut_of_dominates {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ δ' : Fin (numPreferred σk + 1) → ℝ}
    (hδ' : δ' ∈ ChainDualFeasible r σk) (hdom : DominatesChainCut r σk δ' δ) :
    ¬ IsParetoChainCut r σk δ :=
  fun hp ↦ hp.2 ⟨δ', hδ', hdom⟩

private lemma fin2_rev_10_5 :
    IsAssortmentRevenue (![10, 5, 0] : Fin 3 → ℝ) ∧
      maxConsideredRev (![10, 5, 0] : Fin 3 → ℝ) 1 = 10 :=
  ⟨⟨fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
    maxConsideredRev_one_eq _ 10 (fun i ↦ by fin_cases i <;> norm_num) ⟨0, rfl⟩⟩

/-- **Illustrative Example 1 (`example:property1:violated`)**: `N = 2`, `r = ![10, 5, 0]`, identity
ranking `σk = 1`, `x = ![1, 0, 1]`, `δ = ![10, 10, 10]`, `δ' = ![5, 5, 5]`. Both are feasible and
optimal at `x`; `δ` violates `PropNotSpecial` while satisfying `PropForward`, `PropGap`,
`PropReverse`; `δ'` satisfies `IsParetoStructured` and dominates `δ` (so `¬ IsParetoChainCut`). -/
theorem example_property1_violated :
    let r : Fin 3 → ℝ := ![10, 5, 0]
    let σk : Equiv.Perm (Fin 3) := 1
    let x : Fin 3 → ℝ := ![1, 0, 1]
    let δ : Fin (numPreferred σk + 1) → ℝ := ![10, 10, 10]
    let δ' : Fin (numPreferred σk + 1) → ℝ := ![5, 5, 5]
    IsAssortmentRevenue r ∧ x ∈ BinaryAssortment 2 ∧
      δ ∈ ChainDualFeasible r σk ∧ δ' ∈ ChainDualFeasible r σk ∧
      IsOptimalChainCut r σk x δ ∧ IsOptimalChainCut r σk x δ' ∧
      (¬ PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧ PropReverse r σk δ) ∧
      IsParetoStructured r σk δ' ∧ DominatesChainCut r σk δ' δ ∧ ¬ IsParetoChainCut r σk δ := by
  intro r σk x δ δ'
  obtain ⟨hr, hrBar⟩ := fin2_rev_10_5
  have hx : x ∈ BinaryAssortment 2 := ⟨fun i ↦ by fin_cases i <;> simp [x], rfl⟩
  have hδ_feas : δ ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ (by norm_num [δ])
      (fun (a b : Fin 3) _ ↦ by fin_cases a <;> fin_cases b <;> norm_num [δ])
      (by change δ 2 ≤ 10; norm_num [δ])
  have hδ'_feas : δ' ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ' (by norm_num [δ'])
      (fun (a b : Fin 3) _ ↦ by fin_cases a <;> fin_cases b <;> norm_num [δ'])
      (by change δ' 2 ≤ 10; norm_num [δ'])
  have hobj_δ : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ = 10 := fun y ↦ by
    change δ 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) * y ℓ.castSucc = 10
    rw [Fin.sum_univ_two]; norm_num [r, δ]
  have hobj_δ' : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ' = 5 + 5 * y 0 := fun y ↦ by
    change δ' 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ' ℓ.castSucc) - (δ' ℓ.succ - δ' ℓ.castSucc)) * y ℓ.castSucc =
        5 + 5 * y 0
    rw [Fin.sum_univ_two]; norm_num [r, δ']
  have h0_zero : ∀ j : Fin 3, j < 0 → x (prefProduct 1 j) ≠ 1 :=
    fun j hj ↦ absurd hj (not_lt_of_ge (Fin.zero_le j))
  have hopt_δ := fin_isOptimalChainCut_one hr hx 0 (by change x 0 = 1; norm_num [x]) h0_zero
    hδ_feas (by rw [hobj_δ]; rfl)
  have hopt_δ' := fin_isOptimalChainCut_one hr hx 0 (by change x 0 = 1; norm_num [x]) h0_zero
    hδ'_feas (by rw [hobj_δ']; change 5 + 5 * x 0 = r 0; norm_num [x, r])
  have hTδ : thresholdIdx r σk δ = 0 :=
    fin_thresholdIdx_eq r hδ_feas 0 (by change δ 0 ≤ r 0; norm_num [δ, r]) fun (ℓ : Fin 3) hlt ↦ by
      fin_cases ℓ
      · exact absurd hlt (by decide)
      · change r 1 < δ 1; norm_num [δ, r]
      · change r 2 < δ 2; norm_num [δ, r]
  have hTδ' : thresholdIdx r σk δ' = 1 :=
    fin_thresholdIdx_eq r hδ'_feas 1 (by change δ' 1 ≤ r 1; norm_num [δ', r])
      fun (ℓ : Fin 3) hlt ↦ by
        fin_cases ℓ
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · change r 2 < δ' 2; norm_num [δ', r]
  have hprops_δ : ¬ PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧
      PropReverse r σk δ :=
    ⟨by rw [propNotSpecial_iff, hTδ]; decide, by change δ 0 ≤ r 0; norm_num [δ, r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ 1 < r 1 at hlt; norm_num [δ, r] at hlt,
      fun (ℓ : Fin 3) _ ↦ by fin_cases ℓ <;> rfl⟩
  have hprops_δ' : IsParetoStructured r σk δ' :=
    ⟨by rw [propNotSpecial_iff, hTδ']; decide, by change δ' 0 ≤ r 0; norm_num [δ', r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ' 1 < r 1 at hlt; norm_num [δ', r] at hlt,
      fun (ℓ : Fin 3) _ ↦ by fin_cases ℓ <;> rfl⟩
  have hdom : DominatesChainCut r σk δ' δ :=
    ⟨fun y hy ↦ by rw [hobj_δ y, hobj_δ' y]; linarith [(hy.1 0).2],
      ![0, 0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
      by rw [hobj_δ, hobj_δ']; norm_num⟩
  exact ⟨hr, hx, hδ_feas, hδ'_feas, hopt_δ, hopt_δ', hprops_δ, hprops_δ', hdom,
    not_isParetoChainCut_of_dominates hδ'_feas hdom⟩

/-- **Illustrative Example 2 (`example:property2:violated`)**: `N = 2`, `r = ![5, 10, 0]`, identity
ranking `σk = 1`, `x = ![0, 1, 1]`, `δ = ![10, 10, 10]`, `δ' = ![5, 10, 10]`. Both are feasible and
optimal at `x`; `δ` violates `PropForward` while satisfying the other three properties; `δ'`
satisfies `IsParetoStructured` and dominates `δ`. -/
theorem example_property2_violated :
    let r : Fin 3 → ℝ := ![5, 10, 0]
    let σk : Equiv.Perm (Fin 3) := 1
    let x : Fin 3 → ℝ := ![0, 1, 1]
    let δ : Fin (numPreferred σk + 1) → ℝ := ![10, 10, 10]
    let δ' : Fin (numPreferred σk + 1) → ℝ := ![5, 10, 10]
    IsAssortmentRevenue r ∧ x ∈ BinaryAssortment 2 ∧
      δ ∈ ChainDualFeasible r σk ∧ δ' ∈ ChainDualFeasible r σk ∧
      IsOptimalChainCut r σk x δ ∧ IsOptimalChainCut r σk x δ' ∧
      (PropNotSpecial r σk δ ∧ ¬ PropForward r σk δ ∧ PropGap r σk δ ∧ PropReverse r σk δ) ∧
      IsParetoStructured r σk δ' ∧ DominatesChainCut r σk δ' δ ∧ ¬ IsParetoChainCut r σk δ := by
  intro r σk x δ δ'
  have hr : IsAssortmentRevenue r := ⟨fun i ↦ by fin_cases i <;> norm_num [r], rfl⟩
  have hx : x ∈ BinaryAssortment 2 := ⟨fun i ↦ by fin_cases i <;> simp [x], rfl⟩
  have hrBar : maxConsideredRev r σk = 10 :=
    maxConsideredRev_one_eq r 10 (fun i ↦ by fin_cases i <;> norm_num [r]) ⟨1, rfl⟩
  have hδ_feas : δ ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ (by norm_num [δ])
      (fun (a b : Fin 3) _ ↦ by fin_cases a <;> fin_cases b <;> norm_num [δ])
      (by change δ 2 ≤ 10; norm_num [δ])
  have hδ'_feas : δ' ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ' (by norm_num [δ'])
      (fun (a b : Fin 3) hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | norm_num [δ'])
      (by change δ' 2 ≤ 10; norm_num [δ'])
  have hobj_δ : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ = 10 := fun y ↦ by
    change δ 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) * y ℓ.castSucc = 10
    rw [Fin.sum_univ_two]; norm_num [r, δ]
  have hobj_δ' : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ' = 10 - 5 * y 0 := fun y ↦ by
    change δ' 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ' ℓ.castSucc) - (δ' ℓ.succ - δ' ℓ.castSucc)) * y ℓ.castSucc =
        10 - 5 * y 0
    rw [Fin.sum_univ_two]; norm_num [r, δ']; ring
  have h1_zero : ∀ j : Fin 3, j < 1 → x (prefProduct 1 j) ≠ 1 := fun j hj ↦ by
    fin_cases j
    · change x 0 ≠ 1; norm_num [x]
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hopt_δ := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ_feas (by rw [hobj_δ]; rfl)
  have hopt_δ' := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ'_feas (by rw [hobj_δ']; change 10 - 5 * x 0 = r 1; norm_num [x, r])
  have hTδ : thresholdIdx r σk δ = 1 :=
    fin_thresholdIdx_eq r hδ_feas 1 (by change δ 1 ≤ r 1; norm_num [δ, r]) fun (ℓ : Fin 3) hlt ↦ by
      fin_cases ℓ
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · change r 2 < δ 2; norm_num [δ, r]
  have hTδ' : thresholdIdx r σk δ' = 1 :=
    fin_thresholdIdx_eq r hδ'_feas 1 (by change δ' 1 ≤ r 1; norm_num [δ', r])
      fun (ℓ : Fin 3) hlt ↦ by
        fin_cases ℓ
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · change r 2 < δ' 2; norm_num [δ', r]
  have hprops_δ : PropNotSpecial r σk δ ∧ ¬ PropForward r σk δ ∧ PropGap r σk δ ∧
      PropReverse r σk δ :=
    ⟨by rw [propNotSpecial_iff, hTδ]; decide, by change ¬ (δ 0 ≤ r 0); norm_num [δ, r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ 1 < r 1 at hlt; norm_num [δ, r] at hlt,
      fun (ℓ : Fin 3) _ ↦ by fin_cases ℓ <;> rfl⟩
  have hprops_δ' : IsParetoStructured r σk δ' :=
    ⟨by rw [propNotSpecial_iff, hTδ']; decide, by change δ' 0 ≤ r 0; norm_num [δ', r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ' 1 < r 1 at hlt; norm_num [δ', r] at hlt,
      fun (ℓ : Fin 3) hℓ ↦ by
        rw [hTδ'] at hℓ
        fin_cases ℓ
        · exact absurd hℓ (by decide)
        · rfl
        · rfl⟩
  have hdom : DominatesChainCut r σk δ' δ :=
    ⟨fun y hy ↦ by rw [hobj_δ y, hobj_δ' y]; linarith [(hy.1 0).1],
      ![1, 0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
      by rw [hobj_δ, hobj_δ']; norm_num⟩
  exact ⟨hr, hx, hδ_feas, hδ'_feas, hopt_δ, hopt_δ', hprops_δ, hprops_δ', hdom,
    not_isParetoChainCut_of_dominates hδ'_feas hdom⟩

/-- **Illustrative Example 3 (`example:property3:violated`)**: `N = 3`, `r = ![10, 10, 10, 0]`,
identity ranking `σk = 1`, `x = ![0, 1, 1, 1]`, `δ = ![0, 0, 10, 10]`, `δ' = ![0, 10, 10, 10]`.
Both are feasible and optimal at `x`; `δ` violates `PropGap` while satisfying the other three
properties; `δ'` satisfies `IsParetoStructured` and dominates `δ`. -/
theorem example_property3_violated :
    let r : Fin 4 → ℝ := ![10, 10, 10, 0]
    let σk : Equiv.Perm (Fin 4) := 1
    let x : Fin 4 → ℝ := ![0, 1, 1, 1]
    let δ : Fin (numPreferred σk + 1) → ℝ := ![0, 0, 10, 10]
    let δ' : Fin (numPreferred σk + 1) → ℝ := ![0, 10, 10, 10]
    IsAssortmentRevenue r ∧ x ∈ BinaryAssortment 3 ∧
      δ ∈ ChainDualFeasible r σk ∧ δ' ∈ ChainDualFeasible r σk ∧
      IsOptimalChainCut r σk x δ ∧ IsOptimalChainCut r σk x δ' ∧
      (PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ ¬ PropGap r σk δ ∧ PropReverse r σk δ) ∧
      IsParetoStructured r σk δ' ∧ DominatesChainCut r σk δ' δ ∧ ¬ IsParetoChainCut r σk δ := by
  intro r σk x δ δ'
  have hr : IsAssortmentRevenue r := ⟨fun i ↦ by fin_cases i <;> norm_num [r], rfl⟩
  have hx : x ∈ BinaryAssortment 3 := ⟨fun i ↦ by fin_cases i <;> simp [x], rfl⟩
  have hrBar : maxConsideredRev r σk = 10 :=
    maxConsideredRev_one_eq r 10 (fun i ↦ by fin_cases i <;> norm_num [r]) ⟨0, rfl⟩
  have hδ_feas : δ ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ (by norm_num [δ])
      (fun (a b : Fin 4) hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | norm_num [δ])
      (by change δ 3 ≤ 10; norm_num [δ])
  have hδ'_feas : δ' ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ' (by norm_num [δ'])
      (fun (a b : Fin 4) hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | norm_num [δ'])
      (by change δ' 3 ≤ 10; norm_num [δ'])
  have hobj_δ : ∀ y : Fin 4 → ℝ, chainDualObj r σk y δ = 10 + 10 * y 0 := fun y ↦ by
    change δ 3 + ∑ ℓ : Fin 3,
      (max 0 (r ℓ.castSucc - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) * y ℓ.castSucc =
        10 + 10 * y 0
    rw [Fin.sum_univ_three]; norm_num [r, δ]
  have hobj_δ' : ∀ y : Fin 4 → ℝ, chainDualObj r σk y δ' = 10 := fun y ↦ by
    change δ' 3 + ∑ ℓ : Fin 3,
      (max 0 (r ℓ.castSucc - δ' ℓ.castSucc) - (δ' ℓ.succ - δ' ℓ.castSucc)) * y ℓ.castSucc = 10
    rw [Fin.sum_univ_three]; norm_num [r, δ']
  have h1_zero : ∀ j : Fin 4, j < 1 → x (prefProduct 1 j) ≠ 1 := fun j hj ↦ by
    fin_cases j
    · change x 0 ≠ 1; norm_num [x]
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hopt_δ := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ_feas (by rw [hobj_δ]; change 10 + 10 * x 0 = r 1; norm_num [x, r])
  have hopt_δ' := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ'_feas (by rw [hobj_δ']; rfl)
  have hTδ : thresholdIdx r σk δ = 2 :=
    fin_thresholdIdx_eq r hδ_feas 2 (by change δ 2 ≤ r 2; norm_num [δ, r]) fun (ℓ : Fin 4) hlt ↦ by
      fin_cases ℓ
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · change r 3 < δ 3; norm_num [δ, r]
  have hTδ' : thresholdIdx r σk δ' = 2 :=
    fin_thresholdIdx_eq r hδ'_feas 2 (by change δ' 2 ≤ r 2; norm_num [δ', r])
      fun (ℓ : Fin 4) hlt ↦ by
        fin_cases ℓ
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · change r 3 < δ' 3; norm_num [δ', r]
  have hprops_δ : PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ ¬ PropGap r σk δ ∧
      PropReverse r σk δ :=
    ⟨by rw [propNotSpecial_iff, hTδ]; decide, by change δ 0 ≤ r 0; norm_num [δ, r],
      fun hgap ↦ by
        have h1 := hgap (1 : Fin 3) (by decide) (by change δ 1 < r 1; norm_num [δ, r])
        change δ 1 = δ 2 at h1; norm_num [δ] at h1,
      fun (ℓ : Fin 4) hℓ ↦ by
        rw [hTδ] at hℓ
        fin_cases ℓ
        · exact absurd hℓ (by decide)
        · exact absurd hℓ (by decide)
        · rfl
        · rfl⟩
  have hprops_δ' : IsParetoStructured r σk δ' :=
    ⟨by rw [propNotSpecial_iff, hTδ']; decide, by change δ' 0 ≤ r 0; norm_num [δ', r],
      fun (ℓ : Fin 3) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ' 1 < r 1 at hlt; norm_num [δ', r] at hlt
        · change δ' 2 < r 2 at hlt; norm_num [δ', r] at hlt,
      fun (ℓ : Fin 4) hℓ ↦ by
        rw [hTδ'] at hℓ
        fin_cases ℓ
        · exact absurd hℓ (by decide)
        · exact absurd hℓ (by decide)
        · rfl
        · rfl⟩
  have hdom : DominatesChainCut r σk δ' δ :=
    ⟨fun y hy ↦ by rw [hobj_δ y, hobj_δ' y]; linarith [(hy.1 0).1],
      ![1, 0, 0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
      by rw [hobj_δ, hobj_δ']; norm_num⟩
  exact ⟨hr, hx, hδ_feas, hδ'_feas, hopt_δ, hopt_δ', hprops_δ, hprops_δ', hdom,
    not_isParetoChainCut_of_dominates hδ'_feas hdom⟩

/-- **Illustrative Example 4 (`example:property4:violated`)**: `N = 2`, `r = ![10, 5, 0]`, identity
ranking `σk = 1`, `x = ![0, 1, 1]`, `δ = ![5, 5, 10]`, `δ' = ![5, 5, 5]`. Both are feasible and
optimal at `x`; `δ` violates `PropReverse` while satisfying the other three properties; `δ'`
satisfies `IsParetoStructured` and dominates `δ`. -/
theorem example_property4_violated :
    let r : Fin 3 → ℝ := ![10, 5, 0]
    let σk : Equiv.Perm (Fin 3) := 1
    let x : Fin 3 → ℝ := ![0, 1, 1]
    let δ : Fin (numPreferred σk + 1) → ℝ := ![5, 5, 10]
    let δ' : Fin (numPreferred σk + 1) → ℝ := ![5, 5, 5]
    IsAssortmentRevenue r ∧ x ∈ BinaryAssortment 2 ∧
      δ ∈ ChainDualFeasible r σk ∧ δ' ∈ ChainDualFeasible r σk ∧
      IsOptimalChainCut r σk x δ ∧ IsOptimalChainCut r σk x δ' ∧
      (PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧ ¬ PropReverse r σk δ) ∧
      IsParetoStructured r σk δ' ∧ DominatesChainCut r σk δ' δ ∧ ¬ IsParetoChainCut r σk δ := by
  intro r σk x δ δ'
  obtain ⟨hr, hrBar⟩ := fin2_rev_10_5
  have hx : x ∈ BinaryAssortment 2 := ⟨fun i ↦ by fin_cases i <;> simp [x], rfl⟩
  have hδ_feas : δ ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ (by norm_num [δ])
      (fun (a b : Fin 3) hab ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | norm_num [δ])
      (by change δ 2 ≤ 10; norm_num [δ])
  have hδ'_feas : δ' ∈ ChainDualFeasible r σk :=
    fin_chainDualFeasible_one r hrBar δ' (by norm_num [δ'])
      (fun (a b : Fin 3) _ ↦ by fin_cases a <;> fin_cases b <;> norm_num [δ'])
      (by change δ' 2 ≤ 10; norm_num [δ'])
  have hobj_δ : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ = 10 + 5 * y 0 - 5 * y 1 := fun y ↦ by
    change δ 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc)) * y ℓ.castSucc =
        10 + 5 * y 0 - 5 * y 1
    rw [Fin.sum_univ_two]; norm_num [r, δ]; ring
  have hobj_δ' : ∀ y : Fin 3 → ℝ, chainDualObj r σk y δ' = 5 + 5 * y 0 := fun y ↦ by
    change δ' 2 + ∑ ℓ : Fin 2,
      (max 0 (r ℓ.castSucc - δ' ℓ.castSucc) - (δ' ℓ.succ - δ' ℓ.castSucc)) * y ℓ.castSucc =
        5 + 5 * y 0
    rw [Fin.sum_univ_two]; norm_num [r, δ']
  have h1_zero : ∀ j : Fin 3, j < 1 → x (prefProduct 1 j) ≠ 1 := fun j hj ↦ by
    fin_cases j
    · change x 0 ≠ 1; norm_num [x]
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hopt_δ := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ_feas (by rw [hobj_δ]; change 10 + 5 * x 0 - 5 * x 1 = r 1; norm_num [x, r])
  have hopt_δ' := fin_isOptimalChainCut_one hr hx 1 (by change x 1 = 1; norm_num [x]) h1_zero
    hδ'_feas (by rw [hobj_δ']; change 5 + 5 * x 0 = r 1; norm_num [x, r])
  have hTδ : thresholdIdx r σk δ = 1 :=
    fin_thresholdIdx_eq r hδ_feas 1 (by change δ 1 ≤ r 1; norm_num [δ, r]) fun (ℓ : Fin 3) hlt ↦ by
      fin_cases ℓ
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · change r 2 < δ 2; norm_num [δ, r]
  have hTδ' : thresholdIdx r σk δ' = 1 :=
    fin_thresholdIdx_eq r hδ'_feas 1 (by change δ' 1 ≤ r 1; norm_num [δ', r])
      fun (ℓ : Fin 3) hlt ↦ by
        fin_cases ℓ
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · change r 2 < δ' 2; norm_num [δ', r]
  have hprops_δ : PropNotSpecial r σk δ ∧ PropForward r σk δ ∧ PropGap r σk δ ∧
      ¬ PropReverse r σk δ :=
    ⟨by rw [propNotSpecial_iff, hTδ]; decide, by change δ 0 ≤ r 0; norm_num [δ, r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ 1 < r 1 at hlt; norm_num [δ, r] at hlt,
      fun hrev ↦ by
        have h1 := hrev (1 : Fin 3) hTδ.le
        change δ 1 = δ 2 at h1; norm_num [δ] at h1⟩
  have hprops_δ' : IsParetoStructured r σk δ' :=
    ⟨by rw [propNotSpecial_iff, hTδ']; decide, by change δ' 0 ≤ r 0; norm_num [δ', r],
      fun (ℓ : Fin 2) h0 hlt ↦ by
        fin_cases ℓ
        · exact absurd h0 (by decide)
        · change δ' 1 < r 1 at hlt; norm_num [δ', r] at hlt,
      fun (ℓ : Fin 3) _ ↦ by fin_cases ℓ <;> rfl⟩
  have hdom : DominatesChainCut r σk δ' δ :=
    ⟨fun y hy ↦ by rw [hobj_δ y, hobj_δ' y]; linarith [(hy.1 1).2],
      ![0, 0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, rfl⟩,
      by rw [hobj_δ, hobj_δ']; norm_num⟩
  exact ⟨hr, hx, hδ_feas, hδ'_feas, hopt_δ, hopt_δ', hprops_δ, hprops_δ', hdom,
    not_isParetoChainCut_of_dominates hδ'_feas hdom⟩

end Papers.arxiv_2510_00850
