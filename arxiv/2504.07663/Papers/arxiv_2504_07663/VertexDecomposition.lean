module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.LPRelaxation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiplicative Assignment with Upgrades: Vertex-Edge Matching Decomposition

Formalizes the Birkhoff convex-hull representation of the unconstrained perfect-matching polytope
`P`, the extreme-point decomposition of a convex polytope intersected with a single linear
halfspace, and the decomposition of any non-integral LP-optimal extreme point of `P(k)` into a
convex combination of two optimal perfect matchings differing along a single alternating cycle,
from Section 3 and Appendix C of Alexander Armbruster, Lars Rohwedder, Stefan Weltge,
Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.mem_convexHull_chiMatching_of_mem_matchingPolytope`: every fractional
  point of `matchingPolytope I J` in a balanced instance lies in the convex hull of integral
  perfect-matching characteristic vectors `chiMatching A M`.
* `Papers.arxiv_2504_07663.exists_two_vertices_of_extremePoint_halfspace`: any non-vertex extreme
  point `z` of `{x ∈ P | L x ≤ k}` in `convexHull ℝ V` is a strict convex combination of two
  vertices `v₁, v₂ ∈ V` with `L v₁ < k < L v₂` and `L z = k`.
* `Papers.arxiv_2504_07663.vertex_edge_matchings`: every non-integral LP-optimal vertex `z` of
  `lpPolytope inst` decomposes as `t • chiMatching A M_A + (1 - t) • chiMatching B M_B` with
  `|A| < k < |B|`, optimal matchings `M_A, M_B`, and a single alternating cycle containing
  `symmDiff A B`.
* `Papers.arxiv_2504_07663.suboptVertexInst`, `Papers.arxiv_2504_07663.suboptVertexVec`,
  `Papers.arxiv_2504_07663.suboptVertexVec_not_isIntegralVec`,
  `Papers.arxiv_2504_07663.suboptVertexVec_mem_extremePoints`,
  `Papers.arxiv_2504_07663.suboptVertexVec_not_isOptimalLP`,
  `Papers.arxiv_2504_07663.not_exists_opt_decomposition_suboptVertexVec`: concrete `2 × 2`
  instance and non-integral suboptimal vertex of `P(k)` admitting no decomposition into optimal
  matchings `M_A, M_B`.

## Source correspondence

* `main.tex`, Section 3 (`\label{secIntegrality}`, lines 408–431:
  `mem_convexHull_chiMatching_of_mem_matchingPolytope`, `vertex_edge_matchings`) and Appendix C
  (`\label{secDeferredProofs}`, lines 1660–1679:
  `exists_two_vertices_of_extremePoint_halfspace`, `vertex_edge_matchings`).

## Formalization Notes

* In `main.tex` (lines 424–430), the standalone restatable statement
  of `\label{lemVertexEdgeMatchings}` writes "Given a vertex `(x, y)` of `P(k)`..." without
  repeating from the preceding paragraph (lines 407–408, 418–422) that `(x, y)` is non-integral and
  LP-optimal, while asserting that `M_A` and `M_B` are optimal perfect matchings for upgrading `A`
  and `B`. For a non-integral LP-suboptimal vertex of `P(k)`, no such decomposition into optimal
  matchings `M_A, M_B` need exist (`not_exists_opt_decomposition_suboptVertexVec`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Birkhoff decomposition and extreme-point structure of `P(k)` -/

section BirkhoffDecomposition

private lemma exists_sum_indicator_of_unitCube {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    ∃ α : Finset I → ℝ, (∀ S, 0 ≤ α S) ∧ ∑ S : Finset I, α S = 1 ∧
      ∑ S : Finset I, α S • (fun i : I ↦ if i ∈ S then (1 : ℝ) else 0) = r := by
  let ind : Finset I → I → ℝ := fun S i ↦ if i ∈ S then 1 else 0
  have haux : ∀ d : ℕ, ∀ f : I → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      (Finset.univ.filter (fun i : I ↦ f i ≠ 0 ∧ f i ≠ 1)).card ≤ d →
      ∃ α : Finset I → ℝ, (∀ S, 0 ≤ α S) ∧ ∑ S : Finset I, α S = 1 ∧
        ∑ S : Finset I, α S • ind S = f := by
    intro d
    induction d with
    | zero =>
      intro f hf0 hf1 hd
      have hempty : Finset.univ.filter (fun i : I ↦ f i ≠ 0 ∧ f i ≠ 1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hd)
      let S : Finset I := Finset.univ.filter (fun i : I ↦ f i = 1)
      have hfeq : f = ind S := by
        ext i
        have hi_not : i ∉ Finset.univ.filter (fun i : I ↦ f i ≠ 0 ∧ f i ≠ 1) := by
          rw [hempty]
          exact Finset.notMem_empty i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi_not
        by_cases h0 : f i = 0
        · simp [ind, S, h0]
        · have h1 : f i = 1 := hi_not h0
          simp [ind, S, h1]
      refine ⟨fun T ↦ if T = S then 1 else 0, fun T ↦ ?_, by simp, ?_⟩
      · dsimp only
        split_ifs <;> norm_num
      · simp [ite_smul, hfeq]
    | succ d ih =>
      intro f hf0 hf1 hd
      let F : Finset I := Finset.univ.filter (fun i : I ↦ f i ≠ 0 ∧ f i ≠ 1)
      by_cases hF : F = ∅
      · exact ih f hf0 hf1 (by simp [F, hF])
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hF
        have hFne : F.Nonempty := ⟨i₀, hi₀⟩
        let M : ℝ := F.sup' hFne f
        obtain ⟨iM, hiM, hMeq⟩ := Finset.exists_mem_eq_sup' hFne f
        have hiM_spec : f iM ≠ 0 ∧ f iM ≠ 1 := (Finset.mem_filter.mp hiM).2
        have hM_pos : 0 < M := by
          change 0 < F.sup' hFne f
          rw [hMeq]
          exact lt_of_le_of_ne (hf0 iM) (Ne.symm hiM_spec.1)
        have hM_lt : M < 1 := by
          change F.sup' hFne f < 1
          rw [hMeq]
          exact lt_of_le_of_ne (hf1 iM) hiM_spec.2
        let S : Finset I := Finset.univ.filter (fun i : I ↦ f i = 1)
        let f' : I → ℝ := fun i ↦ if i ∈ S then 1 else f i / M
        have hf'_0 : ∀ i, 0 ≤ f' i := by
          intro i
          dsimp [f']
          split_ifs
          · exact zero_le_one
          · exact div_nonneg (hf0 i) hM_pos.le
        have hf'_1 : ∀ i, f' i ≤ 1 := by
          intro i
          dsimp [f']
          split_ifs with hiS
          · exact le_rfl
          · have hfi_ne1 : f i ≠ 1 :=
              fun h1 ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
            by_cases hfi0 : f i = 0
            · simp [hfi0]
            · have hiF : i ∈ F :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi0, hfi_ne1⟩
              exact (div_le_one hM_pos).mpr (Finset.le_sup' f hiF)
        have hF'_sub :
            Finset.univ.filter (fun i : I ↦ f' i ≠ 0 ∧ f' i ≠ 1) ⊆ F.erase iM := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hneM : i ≠ iM := by
            intro heqM
            rw [heqM] at hi
            have hiM_notS : iM ∉ S := fun hS ↦ hiM_spec.2 (Finset.mem_filter.mp hS).2
            have hf'M : f' iM = 1 := by
              dsimp [f']
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiM_notS,
                show f iM = M from hMeq.symm]
              exact div_self hM_pos.ne'
            exact hi.2 hf'M
          refine Finset.mem_erase.mpr
            ⟨hneM, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩⟩
          · intro h0
            simp [f', S, h0] at hi
          · intro h1
            simp [f', S, h1] at hi
        have hcard' :
            (Finset.univ.filter (fun i : I ↦ f' i ≠ 0 ∧ f' i ≠ 1)).card ≤ d := by
          have h1 := Finset.card_le_card hF'_sub
          rw [Finset.card_erase_of_mem hiM] at h1
          dsimp only [F] at h1
          omega
        obtain ⟨α', hα'0, hα'1, hα'eq⟩ := ih f' hf'_0 hf'_1 hcard'
        have hcomb : (1 - M) • ind S + M • f' = f := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, f', S]
          by_cases hi1 : f i = 1
          · simp [hi1]
          · simp only [mem_filter, mem_univ, true_and, hi1, ↓reduceIte, mul_zero,
              zero_add]
            exact mul_div_cancel₀ _ hM_pos.ne'
        refine ⟨fun T ↦ (if T = S then 1 - M else 0) + M * α' T, fun T ↦ ?_, ?_, ?_⟩
        · dsimp only
          split_ifs <;> nlinarith [hα'0 T]
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hα'1]
        · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_smul, ← Finset.smul_sum,
            hα'eq, hcomb]
  exact haux (Fintype.card I) r hr0 hr1 (by simpa using Finset.card_le_univ _)

/-- Every fractional matching in `matchingPolytope I J` for a balanced instance lies in the convex
hull of the characteristic vectors `chiMatching A M` of perfect matchings. -/
theorem mem_convexHull_chiMatching_of_mem_matchingPolytope {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hcard : Fintype.card I = Fintype.card J) {z : AssignEdge I J → ℝ}
    (hz : z ∈ matchingPolytope I J) :
    z ∈ convexHull ℝ
      (Set.range fun p : Finset I × (I ≃ J) ↦ chiMatching p.1 p.2) := by
  obtain ⟨hz_nn, hz_col, hz_row⟩ := mem_matchingPolytope_iff.mp hz
  let eCard : I ≃ J := Fintype.equivOfCardEq hcard
  let M : Matrix I I ℝ :=
    Matrix.of fun i i' ↦ z (redEdge i (eCard i')) + z (blueEdge i (eCard i'))
  have hM : M ∈ doublyStochastic ℝ I := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i i' ↦ add_nonneg (hz_nn _) (hz_nn _), fun i ↦ ?_, fun i' ↦ ?_⟩
    · simpa [M] using (Equiv.sum_comp eCard
        (fun j ↦ z (redEdge i j) + z (blueEdge i j))).trans (hz_row i)
    · simpa [M] using hz_col (eCard i')
  obtain ⟨w, hw0, hw1, hMw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hM_entry (i i' : I) :
      M i i' = ∑ σ : Equiv.Perm I, if σ i = i' then w σ else 0 := by
    have h := congrFun (congrFun hMw.symm i) i'
    rw [Matrix.sum_apply] at h
    simpa [M, Matrix.smul_apply, smul_eq_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] using h
  let r : Equiv.Perm I → I → ℝ := fun σ i ↦
    if M i (σ i) = 0 then 0 else z (redEdge i (eCard (σ i))) / M i (σ i)
  let ind : Finset I → I → ℝ := fun S i ↦ if i ∈ S then 1 else 0
  have hr_repr : ∀ σ : Equiv.Perm I, ∃ α : Finset I → ℝ,
      (∀ S, 0 ≤ α S) ∧ ∑ S : Finset I, α S = 1 ∧
        ∑ S : Finset I, α S • ind S = r σ := by
    intro σ
    refine exists_sum_indicator_of_unitCube (r σ) (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp [r]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (hz_nn _) (add_nonneg (hz_nn _) (hz_nn _))
    · dsimp [r]
      split_ifs with h0
      · exact zero_le_one
      · have hpos : 0 < M i (σ i) :=
          lt_of_le_of_ne (add_nonneg (hz_nn _) (hz_nn _)) (Ne.symm h0)
        rw [div_le_one hpos]
        exact le_add_of_nonneg_right (hz_nn _)
  let α : Equiv.Perm I → Finset I → ℝ := fun σ ↦ Classical.choose (hr_repr σ)
  have hα0 : ∀ σ S, 0 ≤ α σ S := fun σ ↦ (Classical.choose_spec (hr_repr σ)).1
  have hα1 : ∀ σ, ∑ S : Finset I, α σ S = 1 :=
    fun σ ↦ (Classical.choose_spec (hr_repr σ)).2.1
  have hαeq : ∀ σ, ∑ S : Finset I, α σ S • ind S = r σ :=
    fun σ ↦ (Classical.choose_spec (hr_repr σ)).2.2
  let V := Set.range fun p : Finset I × (I ≃ J) ↦ chiMatching p.1 p.2
  have hterm_mem (σ : Equiv.Perm I) :
      (∑ S : Finset I, α σ S • chiMatching S (σ.trans eCard)) ∈ convexHull ℝ V :=
    (convex_convexHull ℝ V).sum_mem (fun S _ ↦ hα0 σ S) (hα1 σ)
      (fun S _ ↦ subset_convexHull ℝ V ⟨(S, σ.trans eCard), rfl⟩)
  have hfull_mem :
      (∑ σ : Equiv.Perm I,
        w σ • ∑ S : Finset I, α σ S • chiMatching S (σ.trans eCard)) ∈
        convexHull ℝ V :=
    (convex_convexHull ℝ V).sum_mem (fun σ _ ↦ hw0 σ) hw1 (fun σ _ ↦ hterm_mem σ)
  have hsum_eq :
      (∑ σ : Equiv.Perm I,
        w σ • ∑ S : Finset I, α σ S • chiMatching S (σ.trans eCard)) = z := by
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hr_eval (σ : Equiv.Perm I) (i : I) :
        ∑ S : Finset I, α σ S * (if i ∈ S then (1 : ℝ) else 0) = r σ i := by
      have h := congrFun (hαeq σ) i
      simpa [ind, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    rcases e with ⟨i, j⟩ | ⟨i, j⟩
    · let i' : I := eCard.symm j
      have hj_eq : j = eCard i' := by simp [i']
      rw [hj_eq]
      have hstep : ∀ σ : Equiv.Perm I,
          w σ * ∑ S : Finset I,
            α σ S * chiMatching S (σ.trans eCard) (Sum.inl (i, eCard i')) =
          if σ i = i' then w σ * r σ i else 0 := by
        intro σ
        by_cases hσ : σ i = i'
        · simp only [chiMatching_inl, hσ, ↓reduceIte, Equiv.trans_apply, true_and]
          rw [hr_eval σ i]
        · have hne : eCard i' ≠ eCard (σ i) := fun h ↦ hσ (eCard.injective h).symm
          simp [hσ, hne]
      simp_rw [hstep]
      by_cases hM0 : M i i' = 0
      · have hle0 : z (Sum.inl (i, eCard i')) ≤ 0 := by
          have hdef : M i i' =
              z (Sum.inl (i, eCard i')) + z (Sum.inr (i, eCard i')) := rfl
          linarith [hz_nn (Sum.inr (i, eCard i'))]
        have hz0 : z (Sum.inl (i, eCard i')) = 0 :=
          le_antisymm hle0 (hz_nn (Sum.inl (i, eCard i')))
        have hzero : ∀ σ : Equiv.Perm I,
            (if σ i = i' then w σ * r σ i else 0) = 0 := by
          intro σ
          split_ifs with hσ
          · simp [r, hσ, hM0]
          · rfl
        simp [hzero, hz0]
      · have hconst : ∀ σ : Equiv.Perm I,
            (if σ i = i' then w σ * r σ i else 0) =
            (if σ i = i' then w σ else 0) * (z (Sum.inl (i, eCard i')) / M i i') := by
          intro σ
          split_ifs with hσ
          · simp [r, hσ, hM0]
          · ring
        simp_rw [hconst, ← Finset.sum_mul, ← hM_entry i i']
        exact mul_div_cancel₀ _ hM0
    · let i' : I := eCard.symm j
      have hj_eq : j = eCard i' := by simp [i']
      rw [hj_eq]
      have hstep : ∀ σ : Equiv.Perm I,
          w σ * ∑ S : Finset I,
            α σ S * chiMatching S (σ.trans eCard) (Sum.inr (i, eCard i')) =
          if σ i = i' then w σ * (1 - r σ i) else 0 := by
        intro σ
        by_cases hσ : σ i = i'
        · simp only [chiMatching_inr, hσ, ↓reduceIte, Equiv.trans_apply, true_and]
          have h1 : ∑ S : Finset I, α σ S * (if i ∉ S then (1 : ℝ) else 0) =
              (∑ S : Finset I, α σ S) -
                ∑ S : Finset I, α σ S * (if i ∈ S then (1 : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases hiS : i ∈ S <;> simp [hiS]
          rw [h1, hα1 σ, hr_eval σ i]
        · have hne : eCard i' ≠ eCard (σ i) := fun h ↦ hσ (eCard.injective h).symm
          simp [hσ, hne]
      simp_rw [hstep]
      by_cases hM0 : M i i' = 0
      · have hle0 : z (Sum.inr (i, eCard i')) ≤ 0 := by
          have hdef : M i i' =
              z (Sum.inl (i, eCard i')) + z (Sum.inr (i, eCard i')) := rfl
          linarith [hz_nn (Sum.inl (i, eCard i'))]
        have hz0 : z (Sum.inr (i, eCard i')) = 0 :=
          le_antisymm hle0 (hz_nn (Sum.inr (i, eCard i')))
        have hzero : ∀ σ : Equiv.Perm I,
            (if σ i = i' then w σ * (1 - r σ i) else 0) = 0 := by
          intro σ
          split_ifs with hσ
          · have hwσ0 : w σ = 0 := by
              have hle : w σ ≤ M i i' := by
                rw [hM_entry i i']
                exact (Finset.single_le_sum
                  (f := fun τ : Equiv.Perm I ↦ if τ i = i' then w τ else 0)
                  (fun τ _ ↦ by by_cases h : τ i = i' <;> simp [h, hw0 τ])
                  (Finset.mem_univ σ)).trans_eq' (by simp [hσ])
              linarith [hw0 σ]
            simp [hwσ0]
          · rfl
        simp [hzero, hz0]
      · have hsub : 1 - z (redEdge i (eCard i')) / M i i' =
            z (Sum.inr (i, eCard i')) / M i i' := by
          have hdef : M i i' =
              z (redEdge i (eCard i')) + z (Sum.inr (i, eCard i')) := rfl
          field_simp
          linarith
        have hconst : ∀ σ : Equiv.Perm I,
            (if σ i = i' then w σ * (1 - r σ i) else 0) =
            (if σ i = i' then w σ else 0) * (z (Sum.inr (i, eCard i')) / M i i') := by
          intro σ
          split_ifs with hσ
          · simp only [r, hσ, hM0, ↓reduceIte, hsub]
          · ring
        simp_rw [hconst, ← Finset.sum_mul, ← hM_entry i i']
        exact mul_div_cancel₀ _ hM0
  exact hsum_eq ▸ hfull_mem

/-- Any extreme point `z` of `{x ∈ P | L x ≤ k}` (for convex `P` and linear `L`) lying in
`convexHull ℝ V` with `z ∉ V` is a strict convex combination of two vertices `v₁, v₂ ∈ V` with
`L v₁ < k < L v₂` and `L z = k`. -/
theorem exists_two_vertices_of_extremePoint_halfspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] {P : Set E} (hP : Convex ℝ P) (L : E →ₗ[ℝ] ℝ) (k : ℝ) (V : Finset E)
    (hVP : (V : Set E) ⊆ P) {z : E}
    (hz_ext : z ∈ Set.extremePoints ℝ {x ∈ P | L x ≤ k})
    (hz_conv : z ∈ convexHull ℝ (V : Set E)) (hz_notMem : z ∉ V) :
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      z = t • v₁ + (1 - t) • v₂ ∧ L v₁ < k ∧ k < L v₂ ∧ L z = k := by
  classical
  have hmin_aux : ∀ m : ℕ, ∀ v : Fin m → E, ∀ t : Fin m → ℝ,
      Function.Injective v → (∀ r, v r ∈ V) → (∀ r, 0 < t r) → (∑ r, t r = 1) →
      (∑ r, t r • v r = z) →
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, ∃ s ∈ Set.Ioo (0 : ℝ) 1, z = s • v₁ + (1 - s) • v₂ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v t hvinj hvV htpos ht1 htz
      rcases lt_trichotomy m 2 with hm2 | rfl | hm2
      · have hm_cases : m = 0 ∨ m = 1 := by omega
        rcases hm_cases with rfl | rfl
        · simp at ht1
        · have ht0 : t 0 = 1 := by simpa using ht1
          have hz0 : z = v 0 := by simpa [ht0] using htz.symm
          exact absurd (hz0 ▸ hvV 0) hz_notMem
      · refine ⟨v 0, hvV 0, v 1, hvV 1, t 0, ⟨htpos 0, ?_⟩, ?_⟩
        · have ht1' : t 0 + t 1 = 1 := by simpa [Fin.sum_univ_two] using ht1
          linarith [htpos 1]
        · have ht1' : t 0 + t 1 = 1 := by simpa [Fin.sum_univ_two] using ht1
          have h1 : 1 - t 0 = t 1 := by linarith
          rw [h1, ← htz, Fin.sum_univ_two]
      · let Φ : (Fin m → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
          { toFun := fun δ ↦ (∑ r : Fin m, δ r, ∑ r : Fin m, δ r * L (v r))
            map_add' := fun δ₁ δ₂ ↦ by
              ext <;> simp [Finset.sum_add_distrib, add_mul]
            map_smul' := fun c δ ↦ by
              ext <;> simp [Finset.mul_sum, mul_assoc] }
        have hker : LinearMap.ker Φ ≠ ⊥ := by
          intro hbot
          have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          simp only [Module.finrank_fin_fun, Module.finrank_prod,
            Module.finrank_self] at hle
          omega
        obtain ⟨δ, hδker, hδne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        have hδsum : ∑ r : Fin m, δ r = 0 := (Prod.ext_iff.mp hδker).1
        have hδL : ∑ r : Fin m, δ r * L (v r) = 0 := (Prod.ext_iff.mp hδker).2
        have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        let maxAbs := Finset.univ.sup' hne_univ (fun r : Fin m ↦ |δ r|)
        have hmax_pos : 0 < maxAbs := by
          by_contra hle
          have h0 : ∀ r : Fin m, δ r = 0 := fun r ↦ abs_nonpos_iff.mp
            ((Finset.le_sup' (fun r : Fin m ↦ |δ r|)
              (Finset.mem_univ r)).trans (not_lt.mp hle))
          exact hδne (funext h0)
        let minT := Finset.univ.inf' hne_univ t
        obtain ⟨rmin, _, hrmin⟩ := Finset.exists_mem_eq_inf' hne_univ t
        have hmin_pos : 0 < minT := by
          rw [show minT = t rmin from hrmin]
          exact htpos rmin
        let ε : ℝ := minT / maxAbs
        have hε_pos : 0 < ε := div_pos hmin_pos hmax_pos
        have hε_abs : ∀ r : Fin m, ε * |δ r| ≤ t r := by
          intro r
          have h1 : ε * |δ r| ≤ minT := by
            dsimp [ε]
            rw [div_mul_comm]
            exact mul_le_of_le_one_left hmin_pos.le
              ((div_le_one hmax_pos).mpr
                (Finset.le_sup' (fun r : Fin m ↦ |δ r|) (Finset.mem_univ r)))
          exact h1.trans (Finset.inf'_le t (Finset.mem_univ r))
        have hpos_plus : ∀ r : Fin m, 0 ≤ t r + ε * δ r := fun r ↦ by
          nlinarith [hε_abs r, neg_abs_le (δ r), hε_pos]
        have hpos_minus : ∀ r : Fin m, 0 ≤ t r - ε * δ r := fun r ↦ by
          nlinarith [hε_abs r, le_abs_self (δ r), hε_pos]
        let zPlus : E := ∑ r : Fin m, (t r + ε * δ r) • v r
        let zMinus : E := ∑ r : Fin m, (t r - ε * δ r) • v r
        have hzPlus_P : zPlus ∈ P := hP.sum_mem (fun r _ ↦ hpos_plus r)
          (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ht1, hδsum])
          (fun r _ ↦ hVP (hvV r))
        have hzMinus_P : zMinus ∈ P := hP.sum_mem (fun r _ ↦ hpos_minus r)
          (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, ht1, hδsum])
          (fun r _ ↦ hVP (hvV r))
        have hzPlus_L : L zPlus ≤ k := by
          have hLeq : L zPlus = L z := by
            simp only [zPlus, map_sum, map_smul, smul_eq_mul, add_mul,
              Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hδL, mul_zero,
              add_zero, ← htz]
          exact hLeq ▸ hz_ext.1.2
        have hzMinus_L : L zMinus ≤ k := by
          have hLeq : L zMinus = L z := by
            simp only [zMinus, map_sum, map_smul, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hδL, mul_zero,
              sub_zero, ← htz]
          exact hLeq ▸ hz_ext.1.2
        have hmid : (1 / 2 : ℝ) • zPlus + (1 / 2 : ℝ) • zMinus = z := by
          simp only [zPlus, zMinus, Finset.smul_sum, ← Finset.sum_add_distrib,
            smul_smul, ← add_smul]
          rw [← htz]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring_nf
        have hseg : z ∈ openSegment ℝ zPlus zMinus :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
        have hzPlus_eq : zPlus = z :=
          hz_ext.2 ⟨hzPlus_P, hzPlus_L⟩ ⟨hzMinus_P, hzMinus_L⟩ hseg
        have hδv : ∑ r : Fin m, δ r • v r = 0 := by
          have hsub : zPlus - z = 0 := sub_eq_zero.mpr hzPlus_eq
          have hrew : zPlus - z = ε • ∑ r : Fin m, δ r • v r := by
            simp only [zPlus, ← htz, ← Finset.sum_sub_distrib, add_smul, smul_smul,
              add_sub_cancel_left, Finset.smul_sum]
          rw [hrew, smul_eq_zero] at hsub
          exact hsub.resolve_left hε_pos.ne'
        let negF : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ δ r < 0)
        have hnegF : negF.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hnn : ∀ r : Fin m, 0 ≤ δ r := by
            intro r
            have hr : r ∉ negF := hempty ▸ Finset.notMem_empty r
            simpa [negF] using hr
          have h0 : ∀ r ∈ (Finset.univ : Finset (Fin m)), δ r = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn r).mp hδsum
          exact hδne (funext fun r ↦ h0 r (Finset.mem_univ r))
        let ratio : Fin m → ℝ := fun r ↦ -t r / δ r
        obtain ⟨r₀, hr₀, hr₀_min⟩ := Finset.exists_min_image negF ratio hnegF
        have hδr₀ : δ r₀ < 0 := (Finset.mem_filter.mp hr₀).2
        let η : ℝ := ratio r₀
        have hη_pos : 0 < η :=
          div_pos_of_neg_of_neg (neg_lt_zero.mpr (htpos r₀)) hδr₀
        have hw_nn : ∀ r : Fin m, 0 ≤ t r + η * δ r := by
          intro r
          by_cases hr : δ r < 0
          · have hmem : r ∈ negF := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
            have hle : η ≤ ratio r := hr₀_min r hmem
            have hmul : ratio r * δ r ≤ η * δ r :=
              mul_le_mul_of_nonpos_right hle hr.le
            have hcancel : ratio r * δ r = -t r := div_mul_cancel₀ _ hr.ne
            linarith
          · exact add_nonneg (htpos r).le (mul_nonneg hη_pos.le (not_lt.mp hr))
        have hwr₀ : t r₀ + η * δ r₀ = 0 := by
          have hcancel : η * δ r₀ = -t r₀ := div_mul_cancel₀ _ hδr₀.ne
          linarith
        let posF : Finset (Fin m) :=
          Finset.univ.filter (fun r : Fin m ↦ 0 < t r + η * δ r)
        have hr₀_notMem : r₀ ∉ posF := by simp [posF, hwr₀]
        have hposF_sub : posF ⊆ Finset.univ.erase r₀ := fun r hr ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hr₀_notMem (h ▸ hr), Finset.mem_univ r⟩
        have hposF_lt : posF.card < m := by
          have h1 := Finset.card_le_card hposF_sub
          rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
            Fintype.card_fin] at h1
          omega
        let ePos : Fin posF.card ≃ posF := (Finset.equivFin posF).symm
        let v' : Fin posF.card → E := fun j ↦ v (ePos j).1
        let t' : Fin posF.card → ℝ := fun j ↦ t (ePos j).1 + η * δ (ePos j).1
        have hv'inj : Function.Injective v' :=
          fun a b h ↦ ePos.injective (Subtype.ext (hvinj h))
        have hv'V : ∀ j, v' j ∈ V := fun j ↦ hvV (ePos j).1
        have ht'pos : ∀ j, 0 < t' j := fun j ↦ (Finset.mem_filter.mp (ePos j).2).2
        have hsum_zero_out :
            ∀ r ∈ Finset.univ, r ∉ posF → t r + η * δ r = 0 := by
          intro r _ hr
          simp only [posF, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
          exact le_antisymm hr (hw_nn r)
        have ht'1 : ∑ j : Fin posF.card, t' j = 1 := by
          rw [Equiv.sum_comp ePos (fun x : posF ↦ t x.1 + η * δ x.1),
            Finset.sum_coe_sort posF (fun r ↦ t r + η * δ r)]
          rw [Finset.sum_subset (Finset.subset_univ posF) hsum_zero_out]
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, ht1, hδsum]
        have ht'z : ∑ j : Fin posF.card, t' j • v' j = z := by
          rw [Equiv.sum_comp ePos (fun x : posF ↦ (t x.1 + η * δ x.1) • v x.1),
            Finset.sum_coe_sort posF (fun r ↦ (t r + η * δ r) • v r)]
          rw [Finset.sum_subset (Finset.subset_univ posF) (fun r hr1 hr2 ↦ by
            simp [hsum_zero_out r hr1 hr2])]
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
            htz, hδv, smul_zero, add_zero]
        exact ih posF.card hposF_lt v' t' hv'inj hv'V ht'pos ht'1 ht'z
  rw [Finset.mem_convexHull'] at hz_conv
  obtain ⟨w, hw0, hw1, hwz⟩ := hz_conv
  let supp : Finset E := V.filter (fun v ↦ 0 < w v)
  let eSupp : Fin supp.card ≃ supp := (Finset.equivFin supp).symm
  let v : Fin supp.card → E := fun r ↦ (eSupp r).1
  let t : Fin supp.card → ℝ := fun r ↦ w (eSupp r).1
  have hvinj : Function.Injective v := fun a b h ↦ eSupp.injective (Subtype.ext h)
  have hvV : ∀ r, v r ∈ V := fun r ↦ (Finset.mem_filter.mp (eSupp r).2).1
  have htpos : ∀ r, 0 < t r := fun r ↦ (Finset.mem_filter.mp (eSupp r).2).2
  have hsupp_out : ∀ x ∈ V, x ∉ supp → w x = 0 := by
    intro x hxV hxs
    simp only [supp, Finset.mem_filter, hxV, true_and, not_lt] at hxs
    exact le_antisymm hxs (hw0 x hxV)
  have ht1 : ∑ r : Fin supp.card, t r = 1 := by
    rw [Equiv.sum_comp eSupp (fun x : supp ↦ w x.1), Finset.sum_coe_sort supp w,
      Finset.sum_subset (Finset.filter_subset _ V) hsupp_out]
    exact hw1
  have htz : ∑ r : Fin supp.card, t r • v r = z := by
    rw [Equiv.sum_comp eSupp (fun x : supp ↦ w x.1 • x.1),
      Finset.sum_coe_sort supp (fun y ↦ w y • y),
      Finset.sum_subset (Finset.filter_subset _ V) (fun x hx1 hx2 ↦ by
        simp [hsupp_out x hx1 hx2])]
    exact hwz
  obtain ⟨u₁, hu₁, u₂, hu₂, s, hs, hzu⟩ :=
    hmin_aux supp.card v t hvinj hvV htpos ht1 htz
  have hu_ne : u₁ ≠ u₂ := by
    rintro rfl
    have h1 : s • u₁ + (1 - s) • u₁ = u₁ := by
      rw [← add_smul, add_sub_cancel, one_smul]
    rw [h1] at hzu
    exact hz_notMem (hzu ▸ hu₁)
  have hL_eq : s * L u₁ + (1 - s) * L u₂ = L z := by
    rw [hzu, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hnot_both_le : ¬ (L u₁ ≤ k ∧ L u₂ ≤ k) := by
    rintro ⟨h1, h2⟩
    have hseg : z ∈ openSegment ℝ u₁ u₂ :=
      ⟨s, 1 - s, hs.1, sub_pos.mpr hs.2, add_sub_cancel s 1, hzu.symm⟩
    exact hz_notMem ((hz_ext.2 ⟨hVP hu₁, h1⟩ ⟨hVP hu₂, h2⟩ hseg) ▸ hu₁)
  have hLz_eq : L z = k := by
    by_contra hne
    have hlt : L z < k := lt_of_le_of_ne hz_ext.1.2 hne
    have hne_L : L u₁ ≠ L u₂ := by
      intro heq
      have hle1 : L u₁ ≤ k := by nlinarith [hs.1, sub_pos.mpr hs.2]
      exact hnot_both_le ⟨hle1, heq ▸ hle1⟩
    have hpert : ∀ a b : E, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        z = r • a + (1 - r) • b → a ∈ V → b ∈ V → a ≠ b → L a < L b → False := by
      intro a b r hr hzab haV hbV hab hLab
      let ε : ℝ := min (min (r / 2) ((1 - r) / 2)) ((k - L z) / (L b - L a))
      have hε_pos : 0 < ε :=
        lt_min (lt_min (half_pos hr.1) (half_pos (sub_pos.mpr hr.2)))
          (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hLab))
      have hr_plus_lt : r + ε < 1 := by
        have h1 : ε ≤ (1 - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [hr.2]
      have hr_minus_pos : 0 < r - ε := by
        have h1 : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [hr.1]
      let w₁ : E := (r + ε) • a + (1 - r - ε) • b
      let w₂ : E := (r - ε) • a + (1 - r + ε) • b
      have hw₁_P : w₁ ∈ P :=
        hP (hVP haV) (hVP hbV) (by linarith [hr.1]) (by linarith) (by ring)
      have hw₂_P : w₂ ∈ P :=
        hP (hVP haV) (hVP hbV) hr_minus_pos.le (by linarith [hr.2]) (by ring)
      have hLz_ab : L z = r * L a + (1 - r) * L b := by
        rw [hzab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hε_bound : ε * (L b - L a) ≤ k - L z :=
        (le_div_iff₀ (sub_pos.mpr hLab)).mp (min_le_right _ _)
      have hw₁_L : L w₁ ≤ k := by
        have h1 : L w₁ = L z - ε * (L b - L a) := by
          simp [w₁, map_add, map_smul, smul_eq_mul, hLz_ab]
          ring
        have h2 : 0 ≤ ε * (L b - L a) := mul_nonneg hε_pos.le (sub_pos.mpr hLab).le
        linarith
      have hw₂_L : L w₂ ≤ k := by
        have h1 : L w₂ = L z + ε * (L b - L a) := by
          simp [w₂, map_add, map_smul, smul_eq_mul, hLz_ab]
          ring
        linarith
      have hseg : z ∈ openSegment ℝ w₁ w₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hzab]
        calc (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
            = (1 / 2 * (r + ε) + 1 / 2 * (r - ε)) • a +
                (1 / 2 * (1 - r - ε) + 1 / 2 * (1 - r + ε)) • b := by
              rw [add_smul, add_smul]
              simp only [w₁, w₂, smul_add, smul_smul]
              abel
          _ = r • a + (1 - r) • b := by
              congr 1 <;> congr 1 <;> ring
      have hw₁z : w₁ = z := hz_ext.2 ⟨hw₁_P, hw₁_L⟩ ⟨hw₂_P, hw₂_L⟩ hseg
      have hab_eq : ε • a = ε • b := by
        have hsub : w₁ - z = 0 := sub_eq_zero.mpr hw₁z
        have hrew : w₁ - z = ε • a - ε • b := by
          dsimp only [w₁]
          rw [hzab, add_smul, sub_smul]
          abel
        exact sub_eq_zero.mp (hrew ▸ hsub)
      exact hab (smul_right_injective E hε_pos.ne' hab_eq)
    rcases lt_or_gt_of_ne hne_L with h12 | h21
    · exact hpert u₁ u₂ s hs hzu hu₁ hu₂ hu_ne h12
    · exact hpert u₂ u₁ (1 - s) ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
        (by rw [hzu, sub_sub_cancel, add_comm]) hu₂ hu₁ hu_ne.symm h21
  rcases lt_or_gt_of_ne (show L u₁ ≠ L u₂ by
      intro heq
      have hle1 : L u₁ ≤ k := by nlinarith [hs.1, sub_pos.mpr hs.2]
      exact hnot_both_le ⟨hle1, heq ▸ hle1⟩) with h12 | h21
  · have hu₁_lt : L u₁ < k := by nlinarith [hs.1, sub_pos.mpr hs.2]
    have hu₂_gt : k < L u₂ := by nlinarith [hs.1, sub_pos.mpr hs.2]
    exact ⟨u₁, hu₁, u₂, hu₂, s, hs, hzu, hu₁_lt, hu₂_gt, hLz_eq⟩
  · have hu₂_lt : L u₂ < k := by nlinarith [hs.1, sub_pos.mpr hs.2]
    have hu₁_gt : k < L u₁ := by nlinarith [hs.1, sub_pos.mpr hs.2]
    exact ⟨u₂, hu₂, u₁, hu₁, 1 - s, ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩,
      by rw [hzu, sub_sub_cancel, add_comm], hu₂_lt, hu₁_gt, hLz_eq⟩

private lemma not_add_eq_add_of_extremePoint_halfspace {E : Type*} [AddCommGroup E]
    [Module ℝ E] {P : Set E} (hP : Convex ℝ P) (L : E →ₗ[ℝ] ℝ) (k : ℝ)
    {z v₁ v₂ v₃ v₄ : E} (hv₁ : v₁ ∈ P) (hv₂ : v₂ ∈ P) (hv₃ : v₃ ∈ P) (hv₄ : v₄ ∈ P)
    (hz_ext : z ∈ Set.extremePoints ℝ {x ∈ P | L x ≤ k})
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hzt : z = t • v₁ + (1 - t) • v₂)
    (hadd : v₁ + v₂ = v₃ + v₄)
    (hker_uniq : ∀ c : Fin 4 → ℝ,
      c 0 • v₁ + c 1 • v₂ + c 2 • v₃ + c 3 • v₄ = 0 →
        c 0 = c 1 ∧ c 0 = -c 2 ∧ c 0 = -c 3) :
    False := by
  let δ : ℝ := min (t / 2) ((1 - t) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  let u : Fin 4 → E := ![v₁, v₂, v₃, v₄]
  let w : Fin 4 → ℝ := ![t - δ, 1 - t - δ, δ, δ]
  have hw_pos : ∀ i : Fin 4, 0 < w i := by
    intro i
    fin_cases i
    · have : δ ≤ t / 2 := min_le_left _ _
      dsimp [w]; linarith [ht.1]
    · have : δ ≤ (1 - t) / 2 := min_le_right _ _
      dsimp [w]; linarith [ht.2]
    · exact hδ_pos
    · exact hδ_pos
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    simp [w, Fin.sum_univ_four]
    ring
  have hw_z : ∑ i : Fin 4, w i • u i = z := by
    simp only [w, u, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hrew : (t - δ) • v₁ + (1 - t - δ) • v₂ + δ • v₃ + δ • v₄ =
        t • v₁ + (1 - t) • v₂ + δ • (v₃ + v₄ - (v₁ + v₂)) := by
      simp only [sub_smul, smul_add, smul_sub]
      abel
    rw [hrew, hadd, sub_self, smul_zero, add_zero, hzt]
  let Ψ : (Fin 4 → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun c ↦ (∑ i : Fin 4, c i, ∑ i : Fin 4, c i * L (u i))
      map_add' := fun c₁ c₂ ↦ by ext <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c ↦ by ext <;> simp [Finset.mul_sum, mul_assoc] }
  let S : (Fin 4 → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ i : Fin 4, c i • u i
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hS_le : Module.finrank ℝ (LinearMap.ker S) ≤ 1 := by
    let φ : LinearMap.ker S →ₗ[ℝ] ℝ :=
      { toFun := fun c ↦ c.1 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ h12
      ext i
      have hsub : S (c₁.1 - c₂.1) = 0 := by rw [map_sub, c₁.2, c₂.2, sub_self]
      have hcomb : (c₁.1 0 - c₂.1 0) • v₁ + (c₁.1 1 - c₂.1 1) • v₂ +
          (c₁.1 2 - c₂.1 2) • v₃ + (c₁.1 3 - c₂.1 3) • v₄ = 0 := by
        simpa [S, u, Fin.sum_univ_four] using hsub
      obtain ⟨h01, h02, h03⟩ := hker_uniq (c₁.1 - c₂.1) hcomb
      simp only [Pi.sub_apply] at h01 h02 h03
      have h0 : c₁.1 0 - c₂.1 0 = 0 := sub_eq_zero.mpr h12
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    simpa using LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hΨ_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker Ψ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrng : Module.finrank ℝ (LinearMap.range Ψ) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.range Ψ)
    have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
    omega
  have hnot_sub : ¬ LinearMap.ker Ψ ≤ LinearMap.ker S := by
    intro hle
    have hle_rk := Submodule.finrank_mono hle
    omega
  obtain ⟨c, hcΨ, hcS⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_sub
  have hc_sum : ∑ i : Fin 4, c i = 0 := (Prod.ext_iff.mp hcΨ).1
  have hc_L : ∑ i : Fin 4, c i * L (u i) = 0 := (Prod.ext_iff.mp hcΨ).2
  have hc_vec : ∑ i : Fin 4, c i • u i ≠ 0 := fun h ↦ hcS h
  let maxC := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ |c i|)
  have hmaxC_pos : 0 < maxC := by
    by_contra hle
    have h0 : ∀ i : Fin 4, c i = 0 := fun i ↦ abs_nonpos_iff.mp
      ((Finset.le_sup' (fun i : Fin 4 ↦ |c i|)
        (Finset.mem_univ i)).trans (not_lt.mp hle))
    exact hc_vec (by simp [h0])
  let minW := Finset.univ.inf' Finset.univ_nonempty w
  obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  have hminW_pos : 0 < minW := by
    rw [show minW = w imin from himin]
    exact hw_pos imin
  let ε : ℝ := minW / maxC
  have hε_pos : 0 < ε := div_pos hminW_pos hmaxC_pos
  have hu_P : ∀ i : Fin 4, u i ∈ P := fun i ↦ by fin_cases i <;> assumption
  have hε_abs : ∀ i : Fin 4, ε * |c i| ≤ w i := by
    intro i
    have h1 : ε * |c i| ≤ minW := by
      dsimp [ε]
      rw [div_mul_comm]
      exact mul_le_of_le_one_left hminW_pos.le
        ((div_le_one hmaxC_pos).mpr
          (Finset.le_sup' (fun i : Fin 4 ↦ |c i|) (Finset.mem_univ i)))
    exact h1.trans (Finset.inf'_le w (Finset.mem_univ i))
  have hpos1 : ∀ i : Fin 4, 0 ≤ w i + ε * c i := fun i ↦ by
    nlinarith [hε_abs i, neg_abs_le (c i), hε_pos]
  have hpos2 : ∀ i : Fin 4, 0 ≤ w i - ε * c i := fun i ↦ by
    nlinarith [hε_abs i, le_abs_self (c i), hε_pos]
  let z₁ : E := ∑ i : Fin 4, (w i + ε * c i) • u i
  let z₂ : E := ∑ i : Fin 4, (w i - ε * c i) • u i
  have hz₁_P : z₁ ∈ P := hP.sum_mem (fun i _ ↦ hpos1 i)
    (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hc_sum])
    (fun i _ ↦ hu_P i)
  have hz₂_P : z₂ ∈ P := hP.sum_mem (fun i _ ↦ hpos2 i)
    (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hc_sum])
    (fun i _ ↦ hu_P i)
  have hz₁_L : L z₁ ≤ k := by
    have h1 : L z₁ = L z := by
      simp only [z₁, map_sum, map_smul, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, hc_L, mul_zero, add_zero, ← hw_z]
    exact h1 ▸ hz_ext.1.2
  have hz₂_L : L z₂ ≤ k := by
    have h1 : L z₂ = L z := by
      simp only [z₂, map_sum, map_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, hc_L, mul_zero, sub_zero, ← hw_z]
    exact h1 ▸ hz_ext.1.2
  have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ = z := by
    simp only [z₁, z₂, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    rw [← hw_z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring_nf
  have hseg : z ∈ openSegment ℝ z₁ z₂ :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have hz₁_eq : z₁ = z := hz_ext.2 ⟨hz₁_P, hz₁_L⟩ ⟨hz₂_P, hz₂_L⟩ hseg
  have hsub : z₁ - z = 0 := sub_eq_zero.mpr hz₁_eq
  have hrew : z₁ - z = ε • ∑ i : Fin 4, c i • u i := by
    simp only [z₁, ← hw_z, ← Finset.sum_sub_distrib, add_smul, smul_smul,
      add_sub_cancel_left, Finset.smul_sum]
  rw [hrew, smul_eq_zero] at hsub
  exact hc_vec (hsub.resolve_left hε_pos.ne')

private def flipCycleMatching {I J : Type*} [DecidableEq I]
    (M_A M_B : I ≃ J) (C : Finset I) (hC : ∀ v, v ∈ C ↔ M_B.symm (M_A v) ∈ C) :
    I ≃ J :=
  { toFun := fun v ↦ if v ∈ C then M_B v else M_A v
    invFun := fun j ↦ if M_B.symm j ∈ C then M_B.symm j else M_A.symm j
    left_inv := by
      intro v
      by_cases hv : v ∈ C
      · simp [hv]
      · have hnot : M_B.symm (M_A v) ∉ C := fun h ↦ hv ((hC v).mpr h)
        simp [hv, hnot]
    right_inv := by
      intro j
      by_cases hj : M_B.symm j ∈ C
      · simp [hj]
      · have hnot : M_A.symm j ∉ C := by
          intro h
          have h1 : M_B.symm (M_A (M_A.symm j)) ∈ C := (hC (M_A.symm j)).mp h
          simp only [Equiv.apply_symm_apply] at h1
          exact hj h1
        simp [hj, hnot] }

private lemma chiMatching_flipCycle_add {I J : Type*} [DecidableEq I] [DecidableEq J]
    (A B : Finset I) (M_A M_B : I ≃ J) (C : Finset I)
    (hC : ∀ v, v ∈ C ↔ M_B.symm (M_A v) ∈ C) :
    let M₁ := flipCycleMatching M_A M_B C hC
    let M₂ := flipCycleMatching M_B M_A C (fun v ↦ by
      simpa using (hC (M_A.symm (M_B v))).symm)
    let A₁ := (A \ C) ∪ (B ∩ C)
    let B₂ := (B \ C) ∪ (A ∩ C)
    chiMatching A₁ M₁ + chiMatching B₂ M₂ = chiMatching A M_A + chiMatching B M_B := by
  intro M₁ M₂ A₁ B₂
  ext e
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> by_cases hiC : i ∈ C <;>
    simp [M₁, M₂, flipCycleMatching, A₁, B₂, hiC] <;> ring

/-- Given a non-integral LP-optimal extreme point `z` of `lpPolytope inst` in a balanced instance,
there exist supplier subsets `A, B ⊆ I` with `|A| < k < |B|`, optimal perfect matchings `M_A, M_B`
for upgrading `A, B`, and `t ∈ (0, 1)` such that
`z = t • chiMatching A M_A + (1 - t) • chiMatching B M_B`. Moreover, all differing edges between
`M_A` and `M_B` form a single alternating cycle containing `symmDiff A B`. -/
theorem vertex_edge_matchings {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    {z : AssignEdge I J → ℝ} (hz_ext : z ∈ Set.extremePoints ℝ (lpPolytope inst))
    (hz_nonint : ¬ isIntegralVec z) (hz_opt : IsOptimalLP inst z) :
    ∃ (A B : Finset I) (M_A M_B : I ≃ J) (t : ℝ),
      A.card < inst.k ∧ inst.k < B.card ∧
      t ∈ Set.Ioo (0 : ℝ) 1 ∧
      t = ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) ∧
      z = t • chiMatching A M_A + (1 - t) • chiMatching B M_B ∧
      inst.matchingObj A M_A = inst.cost A ∧
      inst.matchingObj B M_B = inst.cost B ∧
      (∀ v ∈ symmDiff A B, M_A v ≠ M_B v) ∧
      (∀ v₁ v₂ : I, M_A v₁ ≠ M_B v₁ → M_A v₂ ≠ M_B v₂ →
        Equiv.Perm.SameCycle (M_A.trans M_B.symm) v₁ v₂) := by
  classical
  rw [lpPolytope_eq_sep inst] at hz_ext
  let V : Finset (AssignEdge I J → ℝ) :=
    Finset.univ.image (fun p : Finset I × (I ≃ J) ↦ chiMatching p.1 p.2)
  have hVP : (V : Set (AssignEdge I J → ℝ)) ⊆ matchingPolytope I J := by
    intro v hv
    rw [Finset.coe_image, Set.mem_image] at hv
    obtain ⟨p, _, rfl⟩ := hv
    exact chiMatching_mem_matchingPolytope p.1 p.2
  have hz_conv : z ∈ convexHull ℝ (V : Set (AssignEdge I J → ℝ)) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact mem_convexHull_chiMatching_of_mem_matchingPolytope hcard hz_ext.1.1
  have hz_notMem : z ∉ V := by
    intro hzV
    rw [Finset.mem_image] at hzV
    obtain ⟨p, _, rfl⟩ := hzV
    exact hz_nonint (isIntegralVec_chiMatching p.1 p.2)
  obtain ⟨v₁, hv₁, v₂, hv₂, t, ht, hzt, hv₁L, hv₂L, hzL⟩ :=
    exists_two_vertices_of_extremePoint_halfspace convex_matchingPolytope
      redWeightLinearMap (inst.k : ℝ) V hVP hz_ext hz_conv hz_notMem
  rw [Finset.mem_image] at hv₁ hv₂
  obtain ⟨⟨A, M_A⟩, _, rfl⟩ := hv₁
  obtain ⟨⟨B, M_B⟩, _, rfl⟩ := hv₂
  dsimp only at hzt hv₁L hv₂L
  have hAk : A.card < inst.k := by
    have h1 : (A.card : ℝ) < inst.k := by
      simpa [redWeight_chiMatching] using hv₁L
    exact Nat.cast_lt.mp h1
  have hkB : inst.k < B.card := by
    have h1 : (inst.k : ℝ) < B.card := by
      simpa [redWeight_chiMatching] using hv₂L
    exact Nat.cast_lt.mp h1
  have ht_comb :
      t * (A.card : ℝ) + (1 - t) * (B.card : ℝ) = (inst.k : ℝ) := by
    have h1 : redWeightLinearMap (t • chiMatching A M_A + (1 - t) • chiMatching B M_B) =
        (inst.k : ℝ) := by
      rw [← hzt, hzL]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    simpa [redWeight_chiMatching] using h1
  have ht_formula : t = ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) := by
    have hBA : (B.card : ℝ) - A.card ≠ 0 := by
      have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
      linarith
    field_simp
    linarith
  have hz_opt_le : ∀ w ∈ lpPolytope inst, lpObj inst z ≤ lpObj inst w :=
    ((isOptimalLP_iff inst z).mp hz_opt).2
  have hMA_opt : inst.matchingObj A M_A = inst.cost A := by
    refine le_antisymm ?_ (inst.cost_le A M_A)
    by_contra! hlt
    obtain ⟨M_A', hM_A'⟩ := inst.exists_matchingObj_eq_cost hcard A
    let z' := t • chiMatching A M_A' + (1 - t) • chiMatching B M_B
    have hz'_mem : z' ∈ lpPolytope inst := by
      rw [mem_lpPolytope_iff]
      refine ⟨convex_matchingPolytope (chiMatching_mem_matchingPolytope A M_A')
        (chiMatching_mem_matchingPolytope B M_B) ht.1.le (sub_nonneg.mpr ht.2.le)
        (add_sub_cancel t 1), ?_⟩
      rw [redWeight_add, redWeight_smul, redWeight_smul, redWeight_chiMatching,
        redWeight_chiMatching]
      linarith
    have hobj_lt : lpObj inst z' < lpObj inst z := by
      simp only [hzt, z', lpObj_add, lpObj_smul, lpObj_chiMatching, hM_A']
      nlinarith [ht.1]
    linarith [hz_opt_le z' hz'_mem]
  have hMB_opt : inst.matchingObj B M_B = inst.cost B := by
    refine le_antisymm ?_ (inst.cost_le B M_B)
    by_contra! hlt
    obtain ⟨M_B', hM_B'⟩ := inst.exists_matchingObj_eq_cost hcard B
    let z' := t • chiMatching A M_A + (1 - t) • chiMatching B M_B'
    have hz'_mem : z' ∈ lpPolytope inst := by
      rw [mem_lpPolytope_iff]
      refine ⟨convex_matchingPolytope (chiMatching_mem_matchingPolytope A M_A)
        (chiMatching_mem_matchingPolytope B M_B') ht.1.le (sub_nonneg.mpr ht.2.le)
        (add_sub_cancel t 1), ?_⟩
      rw [redWeight_add, redWeight_smul, redWeight_smul, redWeight_chiMatching,
        redWeight_chiMatching]
      linarith
    have hobj_lt : lpObj inst z' < lpObj inst z := by
      simp only [hzt, z', lpObj_add, lpObj_smul, lpObj_chiMatching, hM_B']
      nlinarith [sub_pos.mpr ht.2]
    linarith [hz_opt_le z' hz'_mem]
  let τ : Equiv.Perm I := M_A.trans M_B.symm
  have hcycle_inv : ∀ v₀ : I, ∀ v : I,
      v ∈ (τ.cycleOf v₀).support ↔ τ v ∈ (τ.cycleOf v₀).support := by
    intro v₀ v
    simp only [Equiv.Perm.mem_support_cycleOf_iff, Equiv.Perm.sameCycle_apply_right]
  have hno_fixed_symdiff : ∀ v ∈ symmDiff A B, M_A v ≠ M_B v := by
    intro v hv heq
    have hcard_diff : 2 ≤ (symmDiff A B).card := by
      have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have hsym : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have hA_eq : A.card = (A ∩ B).card + (A \ B).card :=
        (Finset.card_inter_add_card_sdiff A B).symm
      have hB_eq : B.card = (B ∩ A).card + (B \ A).card :=
        (Finset.card_inter_add_card_sdiff B A).symm
      rw [Finset.inter_comm B A] at hB_eq
      omega
    obtain ⟨v', hv', hvv'⟩ :=
      Finset.exists_mem_ne (show 1 < (symmDiff A B).card by omega) v
    let A₁ : Finset I := if v ∈ A then A.erase v else insert v A
    let B₁ : Finset I := if v ∈ B then B.erase v else insert v B
    have hmem_A₁ : ∀ i : I, i ∈ A₁ ↔ (if i = v then v ∉ A else i ∈ A) := by
      intro i
      dsimp [A₁]
      by_cases hvA : v ∈ A <;> by_cases hiv : i = v <;> simp [hvA, hiv]
    have hmem_B₁ : ∀ i : I, i ∈ B₁ ↔ (if i = v then v ∉ B else i ∈ B) := by
      intro i
      dsimp [B₁]
      by_cases hvB : v ∈ B <;> by_cases hiv : i = v <;> simp [hvB, hiv]
    have hadd₁ : chiMatching A M_A + chiMatching B M_B =
        chiMatching A₁ M_A + chiMatching B₁ M_B := by
      ext e
      rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> by_cases hiv : i = v
      · subst hiv
        rcases Finset.mem_symmDiff.mp hv with ⟨hvA, hvB⟩ | ⟨hvB, hvA⟩ <;>
          simp [hmem_A₁, hmem_B₁, hvA, hvB, heq]
      · simp [hmem_A₁, hmem_B₁, hiv]
      · subst hiv
        rcases Finset.mem_symmDiff.mp hv with ⟨hvA, hvB⟩ | ⟨hvB, hvA⟩ <;>
          simp [hmem_A₁, hmem_B₁, hvA, hvB, heq]
      · simp [hmem_A₁, hmem_B₁, hiv]
    refine not_add_eq_add_of_extremePoint_halfspace convex_matchingPolytope
      redWeightLinearMap (inst.k : ℝ) (chiMatching_mem_matchingPolytope A M_A)
      (chiMatching_mem_matchingPolytope B M_B)
      (chiMatching_mem_matchingPolytope A₁ M_A)
      (chiMatching_mem_matchingPolytope B₁ M_B) hz_ext ht hzt hadd₁ ?_
    intro c hc
    have hred_v := congrFun hc (redEdge v (M_A v))
    have hblue_v := congrFun hc (blueEdge v (M_A v))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hred_v hblue_v
    have h02 : c 0 + c 2 = 0 := by
      rcases Finset.mem_symmDiff.mp hv' with ⟨hv'A, hv'B⟩ | ⟨hv'B, hv'A⟩
      · have hred_v' := congrFun hc (redEdge v' (M_A v'))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hred_v'
        simp [hmem_A₁, hmem_B₁, hvv', hv'A, hv'B] at hred_v'
        linarith
      · have hblue_v' := congrFun hc (blueEdge v' (M_A v'))
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hblue_v'
        simp [hmem_A₁, hmem_B₁, hvv', hv'A, hv'B] at hblue_v'
        linarith
    rcases Finset.mem_symmDiff.mp hv with ⟨hvA, hvB⟩ | ⟨hvB, hvA⟩ <;>
      simp [hmem_A₁, hmem_B₁, hvA, hvB, heq] at hred_v hblue_v <;>
      refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨A, B, M_A, M_B, t, hAk, hkB, ht, ht_formula, hzt, hMA_opt, hMB_opt,
    hno_fixed_symdiff, fun v₁ v₂ h1 h2 ↦ ?_⟩
  by_contra hnot
  let C₁ := (τ.cycleOf v₁).support
  let C₂ := (τ.cycleOf v₂).support
  have hτ1 : τ v₁ ≠ v₁ := fun h ↦ h1 (by simpa [τ] using congrArg M_B h)
  have hτ2 : τ v₂ ≠ v₂ := fun h ↦ h2 (by simpa [τ] using congrArg M_B h)
  have hv₁_C₁ : v₁ ∈ C₁ := by
    simp [C₁, hτ1]
  have hv₂_C₂ : v₂ ∈ C₂ := by
    simp [C₂, hτ2]
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [C₁, C₂, Equiv.Perm.mem_support_cycleOf_iff] at hx1 hx2
    exact hnot (hx1.1.trans hx2.1.symm)
  have hC₁ : ∀ v, v ∈ C₁ ↔ M_B.symm (M_A v) ∈ C₁ := hcycle_inv v₁
  let M₁ := flipCycleMatching M_A M_B C₁ hC₁
  let M₂ := flipCycleMatching M_B M_A C₁ (fun v ↦ by
    have h := (hC₁ (M_A.symm (M_B v))).symm
    rwa [M_A.apply_symm_apply, M_B.symm_apply_apply] at h)
  let A₁ := (A \ C₁) ∪ (B ∩ C₁)
  let B₂ := (B \ C₁) ∪ (A ∩ C₁)
  refine not_add_eq_add_of_extremePoint_halfspace convex_matchingPolytope
    redWeightLinearMap (inst.k : ℝ) (chiMatching_mem_matchingPolytope A M_A)
    (chiMatching_mem_matchingPolytope B M_B)
    (chiMatching_mem_matchingPolytope A₁ M₁)
    (chiMatching_mem_matchingPolytope B₂ M₂) hz_ext ht hzt
    (chiMatching_flipCycle_add A B M_A M_B C₁ hC₁).symm ?_
  intro c hc
  have hv₂_notC₁ : v₂ ∉ C₁ := Finset.disjoint_right.mp hdisj hv₂_C₂
  have hA_v₁ : c 0 • chiMatching A M_A (redEdge v₁ (M_A v₁)) +
      c 1 • chiMatching B M_B (redEdge v₁ (M_A v₁)) +
      c 2 • chiMatching A₁ M₁ (redEdge v₁ (M_A v₁)) +
      c 3 • chiMatching B₂ M₂ (redEdge v₁ (M_A v₁)) +
      (c 0 • chiMatching A M_A (blueEdge v₁ (M_A v₁)) +
      c 1 • chiMatching B M_B (blueEdge v₁ (M_A v₁)) +
      c 2 • chiMatching A₁ M₁ (blueEdge v₁ (M_A v₁)) +
      c 3 • chiMatching B₂ M₂ (blueEdge v₁ (M_A v₁))) = 0 := by
    have ha := congrFun hc (redEdge v₁ (M_A v₁))
    have hb := congrFun hc (blueEdge v₁ (M_A v₁))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb ⊢
    linarith
  have hB_v₁ : c 0 • chiMatching A M_A (redEdge v₁ (M_B v₁)) +
      c 1 • chiMatching B M_B (redEdge v₁ (M_B v₁)) +
      c 2 • chiMatching A₁ M₁ (redEdge v₁ (M_B v₁)) +
      c 3 • chiMatching B₂ M₂ (redEdge v₁ (M_B v₁)) +
      (c 0 • chiMatching A M_A (blueEdge v₁ (M_B v₁)) +
      c 1 • chiMatching B M_B (blueEdge v₁ (M_B v₁)) +
      c 2 • chiMatching A₁ M₁ (blueEdge v₁ (M_B v₁)) +
      c 3 • chiMatching B₂ M₂ (blueEdge v₁ (M_B v₁))) = 0 := by
    have ha := congrFun hc (redEdge v₁ (M_B v₁))
    have hb := congrFun hc (blueEdge v₁ (M_B v₁))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb ⊢
    linarith
  have hA_v₂ : c 0 • chiMatching A M_A (redEdge v₂ (M_A v₂)) +
      c 1 • chiMatching B M_B (redEdge v₂ (M_A v₂)) +
      c 2 • chiMatching A₁ M₁ (redEdge v₂ (M_A v₂)) +
      c 3 • chiMatching B₂ M₂ (redEdge v₂ (M_A v₂)) +
      (c 0 • chiMatching A M_A (blueEdge v₂ (M_A v₂)) +
      c 1 • chiMatching B M_B (blueEdge v₂ (M_A v₂)) +
      c 2 • chiMatching A₁ M₁ (blueEdge v₂ (M_A v₂)) +
      c 3 • chiMatching B₂ M₂ (blueEdge v₂ (M_A v₂))) = 0 := by
    have ha := congrFun hc (redEdge v₂ (M_A v₂))
    have hb := congrFun hc (blueEdge v₂ (M_A v₂))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha hb ⊢
    linarith
  have h03 : c 0 + c 3 = 0 := by
    by_cases hA : v₁ ∈ A <;> by_cases hB : v₁ ∈ B <;>
      simp [A₁, B₂, M₁, M₂, flipCycleMatching, hv₁_C₁, h1, hA, hB] at hA_v₁ <;> linarith
  have h12 : c 1 + c 2 = 0 := by
    by_cases hA : v₁ ∈ A <;> by_cases hB : v₁ ∈ B <;>
      simp [A₁, B₂, M₁, M₂, flipCycleMatching, hv₁_C₁, h1.symm, hA, hB] at hB_v₁ <;>
      linarith
  have h02 : c 0 + c 2 = 0 := by
    by_cases hA : v₂ ∈ A <;> by_cases hB : v₂ ∈ B <;>
      simp [A₁, B₂, M₁, M₂, flipCycleMatching, hv₂_notC₁, h2, hA, hB] at hA_v₂ <;>
      linarith
  exact ⟨by linarith, by linarith, by linarith⟩

end BirkhoffDecomposition

/-! ### Disproof witness for suboptimal non-integral vertices of `P(k)` -/

section SuboptimalVertexDisproof

/-- Balanced `2 × 2` instance with upgraded costs `b = ![0, 2]`, regular costs `c = ![1, 3]`,
customer demands `d = ![2, 1]`, and upgrade budget `k = 1`. -/
def suboptVertexInst : AssignmentInstance (Fin 2) (Fin 2) where
  b := ![0, 2]
  c := ![1, 3]
  d := ![2, 1]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- Midpoint of `chiMatching ∅ (Equiv.swap 0 1)` and `chiMatching Finset.univ (Equiv.refl (Fin 2))`
on `Fin 2 × Fin 2`. -/
noncomputable def suboptVertexVec : AssignEdge (Fin 2) (Fin 2) → ℝ :=
  (1 / 2 : ℝ) • chiMatching ∅ (Equiv.swap 0 1) +
    (1 / 2 : ℝ) • chiMatching Finset.univ (Equiv.refl (Fin 2))

private lemma suboptVertexVec_mem_lpPolytope :
    suboptVertexVec ∈ lpPolytope suboptVertexInst := by
  rw [mem_lpPolytope_iff]
  refine ⟨convex_matchingPolytope
    (chiMatching_mem_matchingPolytope ∅ (Equiv.swap 0 1))
    (chiMatching_mem_matchingPolytope Finset.univ (Equiv.refl (Fin 2)))
    (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [suboptVertexVec, redWeight_add, redWeight_smul, redWeight_smul,
    redWeight_chiMatching, redWeight_chiMatching]
  simp [suboptVertexInst]

/-- The fractional edge vector `suboptVertexVec` is not `{0, 1}`-integral. -/
theorem suboptVertexVec_not_isIntegralVec : ¬ isIntegralVec suboptVertexVec := by
  rw [isIntegralVec_iff]
  intro hint
  have hval : suboptVertexVec (redEdge 0 0) = 1 / 2 := by
    simp [suboptVertexVec]
  rcases hint (redEdge 0 0) with h0 | h1 <;> linarith

/-- The fractional edge vector `suboptVertexVec` is an extreme point (vertex) of
`lpPolytope suboptVertexInst`. -/
theorem suboptVertexVec_mem_extremePoints :
    suboptVertexVec ∈ Set.extremePoints ℝ (lpPolytope suboptVertexInst) := by
  refine ⟨suboptVertexVec_mem_lpPolytope, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  obtain ⟨hx_mp, hx_red⟩ := mem_lpPolytope_iff.mp hx
  obtain ⟨hy_mp, hy_red⟩ := mem_lpPolytope_iff.mp hy
  obtain ⟨hx_nn, hx_col, hx_row⟩ := mem_matchingPolytope_iff.mp hx_mp
  obtain ⟨hy_nn, _, _⟩ := mem_matchingPolytope_iff.mp hy_mp
  have hzero : ∀ e, suboptVertexVec e = 0 → x e = 0 := by
    intro e he
    have hcomb_e : a * x e + b * y e = 0 := by
      have h := congrFun hcomb e
      simpa [he] using h
    nlinarith [hx_nn e, hy_nn e]
  have hred_subopt : redWeight suboptVertexVec = 1 := by
    rw [suboptVertexVec, redWeight_add, redWeight_smul, redWeight_smul,
      redWeight_chiMatching, redWeight_chiMatching]
    simp
  have hred_comb : a * redWeight x + b * redWeight y = 1 := by
    have h1 : redWeight (a • x + b • y) = redWeight suboptVertexVec :=
      congrArg redWeight hcomb
    rw [redWeight_add, redWeight_smul, redWeight_smul, hred_subopt] at h1
    exact h1
  have hred_x : redWeight x = 1 := by
    have hle_x : redWeight x ≤ 1 := by simpa [suboptVertexInst] using hx_red
    have hle_y : redWeight y ≤ 1 := by simpa [suboptVertexInst] using hy_red
    have ha_le : a * redWeight x ≤ a * 1 := mul_le_mul_of_nonneg_left hle_x ha.le
    have hb_le : b * redWeight y ≤ b * 1 := mul_le_mul_of_nonneg_left hle_y hb.le
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have hr01 : x (Sum.inl (0, 1)) = 0 := hzero _ (by simp [suboptVertexVec])
  have hr10 : x (Sum.inl (1, 0)) = 0 := hzero _ (by simp [suboptVertexVec])
  have hb00 : x (Sum.inr (0, 0)) = 0 := hzero _ (by simp [suboptVertexVec])
  have hb11 : x (Sum.inr (1, 1)) = 0 := hzero _ (by simp [suboptVertexVec])
  have hc0 : x (Sum.inl (0, 0)) + x (Sum.inr (0, 0)) +
      (x (Sum.inl (1, 0)) + x (Sum.inr (1, 0))) = 1 := by
    simpa [Fin.sum_univ_two] using hx_col 0
  have hr0 : x (Sum.inl (0, 0)) + x (Sum.inr (0, 0)) +
      (x (Sum.inl (0, 1)) + x (Sum.inr (0, 1))) = 1 := by
    simpa [Fin.sum_univ_two] using hx_row 0
  have hr1 : x (Sum.inl (1, 0)) + x (Sum.inr (1, 0)) +
      (x (Sum.inl (1, 1)) + x (Sum.inr (1, 1))) = 1 := by
    simpa [Fin.sum_univ_two] using hx_row 1
  have hred : x (Sum.inl (0, 0)) + x (Sum.inl (0, 1)) +
      (x (Sum.inl (1, 0)) + x (Sum.inl (1, 1))) = 1 := by
    rw [redWeight_def] at hred_x
    simpa [Fin.sum_univ_two] using hred_x
  ext e
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [suboptVertexVec] <;> linarith

/-- The vertex `suboptVertexVec` is not LP-optimal for `suboptVertexInst`. -/
theorem suboptVertexVec_not_isOptimalLP :
    ¬ IsOptimalLP suboptVertexInst suboptVertexVec := by
  rw [isOptimalLP_iff]
  rintro ⟨_, hmin⟩
  let w := chiMatching ({1} : Finset (Fin 2)) (Equiv.refl (Fin 2))
  have hw : w ∈ lpPolytope suboptVertexInst :=
    (chiMatching_mem_lpPolytope_iff suboptVertexInst {1} (Equiv.refl (Fin 2))).mpr
      (by decide)
  have hle := hmin w hw
  have hobj_subopt : lpObj suboptVertexInst suboptVertexVec = 9 / 2 := by
    rw [suboptVertexVec, lpObj_add, lpObj_smul, lpObj_smul, lpObj_chiMatching,
      lpObj_chiMatching, AssignmentInstance.matchingObj_def,
      AssignmentInstance.matchingObj_def]
    simp [suboptVertexInst, Fin.sum_univ_two]
    norm_num
  have hobj_w : lpObj suboptVertexInst w = 4 := by
    rw [lpObj_chiMatching, AssignmentInstance.matchingObj_def]
    simp [suboptVertexInst, Fin.sum_univ_two]
    norm_num
  linarith

private lemma suboptVertexInst_matchingObj_ne_cost_of_notMem_zero
    {S : Finset (Fin 2)} {M : Fin 2 ≃ Fin 2} (h0S : (0 : Fin 2) ∉ S)
    (hM0 : M 0 = 1) :
    suboptVertexInst.matchingObj S M ≠ suboptVertexInst.cost S := by
  have hM1 : M 1 = 0 := by
    have hne : M 1 ≠ M 0 := fun h ↦
      (by decide : (1 : Fin 2) ≠ 0) (M.injective h)
    rw [hM0] at hne
    have h01 : ∀ y : Fin 2, y ≠ 1 → y = 0 := by decide
    exact h01 (M 1) hne
  have hle := suboptVertexInst.cost_le S (Equiv.refl (Fin 2))
  have hlt :
      suboptVertexInst.matchingObj S (Equiv.refl (Fin 2)) <
        suboptVertexInst.matchingObj S M := by
    rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Equiv.refl_apply, hM0, hM1,
      AssignmentInstance.effCost_of_notMem suboptVertexInst h0S]
    by_cases h1S : (1 : Fin 2) ∈ S <;> simp [suboptVertexInst, h1S] <;> norm_num
  linarith

/-- The non-integral vertex `suboptVertexVec` of `lpPolytope suboptVertexInst` admits no convex
decomposition `t • chiMatching A M_A + (1 - t) • chiMatching B M_B` (`t ∈ (0, 1)`) in which both
`M_A` and `M_B` are optimal matchings for `A` and `B`, confirming that LP optimality of `z` is
essential in `vertex_edge_matchings`. -/
theorem not_exists_opt_decomposition_suboptVertexVec :
    ¬ ∃ (A B : Finset (Fin 2)) (M_A M_B : Fin 2 ≃ Fin 2) (t : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧
      suboptVertexVec = t • chiMatching A M_A + (1 - t) • chiMatching B M_B ∧
      suboptVertexInst.matchingObj A M_A = suboptVertexInst.cost A ∧
      suboptVertexInst.matchingObj B M_B = suboptVertexInst.cost B := by
  rintro ⟨A, B, M_A, M_B, t, ht, hcomb, hMA, hMB⟩
  have hblue :
      (1 / 2 : ℝ) = t * chiMatching A M_A (blueEdge 0 1) +
        (1 - t) * chiMatching B M_B (blueEdge 0 1) := by
    have h := congrFun hcomb (blueEdge 0 1)
    have hval : suboptVertexVec (blueEdge 0 1) = 1 / 2 := by
      simp [suboptVertexVec]
    rw [hval] at h
    exact h
  by_cases hA0 : (0 : Fin 2) ∉ A ∧ M_A 0 = 1
  · exact suboptVertexInst_matchingObj_ne_cost_of_notMem_zero hA0.1 hA0.2 hMA
  · by_cases hB0 : (0 : Fin 2) ∉ B ∧ M_B 0 = 1
    · exact suboptVertexInst_matchingObj_ne_cost_of_notMem_zero hB0.1 hB0.2 hMB
    · have hA_zero : chiMatching A M_A (blueEdge 0 1) = 0 := by
        rw [chiMatching_blueEdge, ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd ⟨h2, h1.symm⟩ hA0
      have hB_zero : chiMatching B M_B (blueEdge 0 1) = 0 := by
        rw [chiMatching_blueEdge, ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd ⟨h2, h1.symm⟩ hB0
      rw [hA_zero, hB_zero] at hblue
      linarith

end SuboptimalVertexDisproof

end Papers.arxiv_2504_07663
