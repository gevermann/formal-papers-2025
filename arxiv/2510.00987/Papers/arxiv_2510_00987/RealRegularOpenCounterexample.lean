module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Arrieta, "Joins of closed sublocales
   are not always a coframe", arXiv:2510.00987, https://arxiv.org/abs/2510.00987, DOI:
   https://doi.org/10.1007/s11083-025-09725-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2510_00987.MurchistonStanley

/-!
# Regular Open Approximation and Counterexample Sublocales on `K(Ω(ℝ))`

This module formalizes the real-analytic approximation lemma and counterexample sublocale
properties on `MurchistonStanley (TopologicalSpace.Opens ℝ)` from Section 3.1 of Igor Arrieta,
*Joins of closed sublocales are not always a coframe* (`arXiv:2510.00987v2`,
`joinscoframe.tex`).

Specifically, for any regular open set `U` in `Ω(ℝ)` (`TopologicalSpace.Opens ℝ`) and positive
integers `n : ℕ+`, we show that `U ∪ {0}` equals `⋂ n, interior (closure U ∪ [-1/n, 1/n])` and
`⋂ n, ↑((U ⊔ (-1/n, 1/n))ᶜᶜ)`, so `U` is the interior of that intersection — i.e., the meet
`⨅ n, (U ⊔ (-1/n, 1/n))ᶜᶜ` in both `Ω(ℝ)` and its Booleanization `Heyting.Regular (Opens ℝ)`.
From this we establish the two key sublocale facts in `K(Ω(ℝ))`: `(ℝ \ {0}, ℝ)` does not lie in
`⨆ n : ℕ+, closedSublocale ((-1/n, 1/n), (-1/n, 1/n))`, while joining `closedSublocale (ℝ \ {0}, ℝ)`
with that supremum covers all of `K(Ω(ℝ))`.

## Main declarations

- `Papers.arxiv_2510_00987.coe_compl_compl_opens`,
  `Papers.arxiv_2510_00987.heytingIsRegular_opens_iff`,
  `Papers.arxiv_2510_00987.iInf_opens_eq_interior_iInter`: double-negation regularization and
  infinite meet formulas in `TopologicalSpace.Opens`.
- `Papers.arxiv_2510_00987.symmOpenBall`,
  `Papers.arxiv_2510_00987.symmOpenBallReg`,
  `Papers.arxiv_2510_00987.puncturedRealOpen`,
  `Papers.arxiv_2510_00987.puncturedRealElem`,
  `Papers.arxiv_2510_00987.symmBallElem`: the canonical open intervals `(-1/n, 1/n)` and the
  elements `(ℝ \ {0}, ℝ)` and `((-1/n, 1/n), (-1/n, 1/n))` in `MurchistonStanley (Opens ℝ)`.
- `Papers.arxiv_2510_00987.union_singleton_zero_eq_iInter_interior`,
  `Papers.arxiv_2510_00987.union_singleton_zero_eq_iInter_compl_compl`,
  `Papers.arxiv_2510_00987.opens_eq_interior_iInter_compl_compl`,
  `Papers.arxiv_2510_00987.opens_eq_iInf_sup_symmOpenBall_compl_compl`,
  `Papers.arxiv_2510_00987.regular_eq_iInf_sup_symmOpenBallReg`: regular open approximation in
  `Ω(ℝ)` and `B_{Ω(ℝ)}`.
- `Papers.arxiv_2510_00987.puncturedRealElem_notMem_iSup_closedSublocale`,
  `Papers.arxiv_2510_00987.closedSublocale_puncturedRealElem_sup_iSup`,
  `Papers.arxiv_2510_00987.openSublocale_puncturedRealElem_le_iSup`,
  `Papers.arxiv_2510_00987.iSup_closedSublocale_symmBallElem_ne_top`: properties of the
  counterexample join of closed sublocales in `K(Ω(ℝ))`.

## Source correspondence

- `joinscoframe.tex` (`sec:sec3`, Section 3.1):
  - Lemma (`mainlemma`): `union_singleton_zero_eq_iInter_interior`,
    `union_singleton_zero_eq_iInter_compl_compl`,
    `opens_eq_interior_iInter_compl_compl`, `opens_eq_iInf_sup_symmOpenBall_compl_compl`,
    `regular_eq_iInf_sup_symmOpenBallReg`.
  - Proposition (`mainprop`): `puncturedRealElem_notMem_iSup_closedSublocale`,
    `closedSublocale_puncturedRealElem_sup_iSup`.
-/

@[expose] public section

namespace Papers.arxiv_2510_00987

section OpensAlgebra

open TopologicalSpace

/-- In `TopologicalSpace.Opens X`, the double pseudocomplement `Uᶜᶜ` has carrier
`interior (closure (U : Set X))`. -/
theorem coe_compl_compl_opens {X : Type*} [TopologicalSpace X] (U : Opens X) :
    ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  have h1 : interior (U : Set X)ᶜ = (closure (U : Set X))ᶜ := interior_compl
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl, h1, compl_compl]

/-- An open set `U : TopologicalSpace.Opens X` is Heyting-regular if and only if its underlying
subset `(U : Set X)` is regular open (`interior (closure U) = U`). -/
theorem heytingIsRegular_opens_iff {X : Type*} [TopologicalSpace X] (U : Opens X) :
    Heyting.IsRegular U ↔ IsRegularOpen (U : Set X) := by
  rw [Heyting.IsRegular, ← Opens.coe_inj, coe_compl_compl_opens, isRegularOpen_iff]

/-- Arbitrary indexed infimum in `TopologicalSpace.Opens X` is the `Opens.interior` of the
set-theoretic intersection. -/
theorem iInf_opens_eq_interior_iInter {X : Type*} [TopologicalSpace X] {ι : Sort*}
    (W : ι → Opens X) :
    ⨅ i, W i = Opens.interior (⋂ i, (W i : Set X)) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ ?_)
  · exact Opens.gc.le_iff_le.mp (Set.subset_iInter fun i ↦ SetLike.coe_subset_coe.mpr (iInf_le W i))
  · exact SetLike.coe_subset_coe.mp (interior_subset.trans (Set.iInter_subset _ i))

/-- Coercion of an arbitrary indexed infimum in `TopologicalSpace.Opens X` equals
`interior (⋂ i, (W i : Set X))`. -/
theorem coe_iInf_opens {X : Type*} [TopologicalSpace X] {ι : Sort*} (W : ι → Opens X) :
    ((⨅ i, W i : Opens X) : Set X) = interior (⋂ i, (W i : Set X)) := by
  rw [iInf_opens_eq_interior_iInter]
  exact Set.ext fun _ ↦ Opens.mem_interior

end OpensAlgebra

section CounterexampleElements

open TopologicalSpace

/-- The symmetric open interval `(-1/n, 1/n)` as an element of `TopologicalSpace.Opens ℝ` for
`n : ℕ+`. -/
noncomputable def symmOpenBall (n : ℕ+) : Opens ℝ :=
  ⟨Set.Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)), isOpen_Ioo⟩

/-- Definitional formula for `symmOpenBall`. -/
theorem symmOpenBall_def (n : ℕ+) :
    symmOpenBall n = ⟨Set.Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)), isOpen_Ioo⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_symmOpenBall (n : ℕ+) :
    (symmOpenBall n : Set ℝ) = Set.Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)) := rfl

private lemma inv_pnat_pos (n : ℕ+) : (0 : ℝ) < 1 / (n : ℝ) :=
  div_pos one_pos (Nat.cast_pos.mpr n.pos)

/-- Membership of `0` in `symmOpenBall n`. -/
theorem zero_mem_symmOpenBall (n : ℕ+) : (0 : ℝ) ∈ symmOpenBall n := by
  have hpos := inv_pnat_pos n
  exact ⟨neg_lt_zero.mpr hpos, hpos⟩

/-- `symmOpenBall n` as a regular element of `Heyting.Regular (TopologicalSpace.Opens ℝ)`. -/
noncomputable def symmOpenBallReg (n : ℕ+) : Heyting.Regular (Opens ℝ) :=
  ⟨symmOpenBall n, (heytingIsRegular_opens_iff _).mpr
    (isRegularOpen_Ioo (by have h := inv_pnat_pos n; linarith))⟩

/-- Definitional formula for `symmOpenBallReg`. -/
theorem symmOpenBallReg_def (n : ℕ+) :
    symmOpenBallReg n =
      ⟨symmOpenBall n, (heytingIsRegular_opens_iff _).mpr
        (isRegularOpen_Ioo (by have h := inv_pnat_pos n; linarith))⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_symmOpenBallReg (n : ℕ+) :
    (symmOpenBallReg n : Opens ℝ) = symmOpenBall n := rfl

/-- The punctured real line `ℝ \ {0}` (`{0}ᶜ`) in `TopologicalSpace.Opens ℝ`. -/
def puncturedRealOpen : Opens ℝ :=
  ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩

/-- Definitional formula for `puncturedRealOpen`. -/
theorem puncturedRealOpen_def :
    puncturedRealOpen = ⟨({0} : Set ℝ)ᶜ, isClosed_singleton.isOpen_compl⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_puncturedRealOpen : (puncturedRealOpen : Set ℝ) = ({0} : Set ℝ)ᶜ := rfl

/-- The origin `0` does not belong to `puncturedRealOpen`. -/
theorem zero_notMem_puncturedRealOpen : (0 : ℝ) ∉ puncturedRealOpen := by
  change (0 : ℝ) ∉ ({0} : Set ℝ)ᶜ
  simp

/-- `puncturedRealOpen` is a proper open subset of `ℝ` (`≠ ⊤`). -/
theorem puncturedRealOpen_ne_top : puncturedRealOpen ≠ ⊤ := fun h ↦
  zero_notMem_puncturedRealOpen (h ▸ Opens.mem_top 0)

/-- The element `(ℝ \ {0}, ℝ)` of `MurchistonStanley (TopologicalSpace.Opens ℝ)`. -/
def puncturedRealElem : MurchistonStanley (Opens ℝ) :=
  ⟨puncturedRealOpen, ⊤, le_top⟩

/-- Definitional formula for `puncturedRealElem`. -/
theorem puncturedRealElem_def :
    puncturedRealElem = ⟨puncturedRealOpen, ⊤, le_top⟩ := rfl

@[simp, grind =]
theorem puncturedRealElem_fst : puncturedRealElem.fst = puncturedRealOpen := rfl

@[simp, grind =]
theorem puncturedRealElem_snd : puncturedRealElem.snd = ⊤ := rfl

/-- `puncturedRealElem` is a proper element of `MurchistonStanley (TopologicalSpace.Opens ℝ)`. -/
theorem puncturedRealElem_ne_top : puncturedRealElem ≠ ⊤ := fun h ↦
  puncturedRealOpen_ne_top (congrArg MurchistonStanley.fst h)

/-- The element `((-1/n, 1/n), (-1/n, 1/n))` of `MurchistonStanley (TopologicalSpace.Opens ℝ)`
for `n : ℕ+`. -/
noncomputable def symmBallElem (n : ℕ+) : MurchistonStanley (Opens ℝ) :=
  ⟨symmOpenBall n, symmOpenBallReg n, le_rfl⟩

/-- Definitional formula for `symmBallElem`. -/
theorem symmBallElem_def (n : ℕ+) :
    symmBallElem n = ⟨symmOpenBall n, symmOpenBallReg n, le_rfl⟩ := rfl

@[simp, grind =]
theorem symmBallElem_fst (n : ℕ+) : (symmBallElem n).fst = symmOpenBall n := rfl

@[simp, grind =]
theorem symmBallElem_snd (n : ℕ+) : (symmBallElem n).snd = symmOpenBallReg n := rfl

end CounterexampleElements

section MainLemma

open TopologicalSpace

/-- For any open set `U : TopologicalSpace.Opens ℝ` and `n : ℕ+`, the carrier of
`(U ⊔ symmOpenBall n)ᶜᶜ` equals `interior (closure (U : Set ℝ) ∪ [-1/n, 1/n])`. -/
theorem coe_sup_symmOpenBall_compl_compl (U : Opens ℝ) (n : ℕ+) :
    (((U ⊔ symmOpenBall n)ᶜᶜ : Opens ℝ) : Set ℝ) =
      interior (closure (U : Set ℝ) ∪ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) := by
  have hne : -(1 / (n : ℝ)) ≠ 1 / (n : ℝ) := by have h := inv_pnat_pos n; linarith
  rw [coe_compl_compl_opens, Opens.coe_sup, coe_symmOpenBall, closure_union, closure_Ioo hne]

/-- For every regular open `U : TopologicalSpace.Opens ℝ`,
`U ∪ {0} = ⋂ n : ℕ+, interior (closure U ∪ [-1/n, 1/n])`. -/
theorem union_singleton_zero_eq_iInter_interior (U : Opens ℝ) (hU : Heyting.IsRegular U) :
    (U : Set ℝ) ∪ {0} =
      ⋂ n : ℕ+, interior (closure (U : Set ℝ) ∪ Set.Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) := by
  refine Set.Subset.antisymm (Set.subset_iInter fun n x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx_sup : x ∈ ((U ⊔ symmOpenBall n : Opens ℝ) : Set ℝ) := by
      rcases hx with hxU | rfl
      · exact Or.inl hxU
      · exact Or.inr (zero_mem_symmOpenBall n)
    have hx_reg : x ∈ (((U ⊔ symmOpenBall n)ᶜᶜ : Opens ℝ) : Set ℝ) :=
      SetLike.coe_subset_coe.mpr (le_compl_compl (a := U ⊔ symmOpenBall n)) hx_sup
    rwa [coe_sup_symmOpenBall_compl_compl] at hx_reg
  · by_contra hx_not
    have hxU : x ∉ (U : Set ℝ) := fun h ↦ hx_not (Or.inl h)
    have hx0 : x ≠ 0 := fun h ↦ hx_not (Or.inr h)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hx0)
    let N : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hN : 1 / (N : ℝ) < |x| := by
      simpa [N, Nat.cast_add, Nat.cast_one] using hk
    have hxN : x ∈ interior (closure (U : Set ℝ) ∪ Set.Icc (-(1 / (N : ℝ))) (1 / (N : ℝ))) :=
      (Set.mem_iInter.mp hx) N
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxN
    obtain ⟨ε, hε, hball⟩ := hxN
    let ε' : ℝ := min ε (|x| - 1 / (N : ℝ))
    have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hN)
    have hsub_closure : Metric.ball x ε' ⊆ closure (U : Set ℝ) := by
      intro t ht
      have ht_ball : t ∈ Metric.ball x ε :=
        Metric.ball_subset_ball (min_le_left _ _) ht
      have ht_dist : |x - t| < |x| - 1 / (N : ℝ) := by
        rw [Real.ball_eq_Ioo] at ht
        have h1 : x - ε' < t := ht.1
        have h2 : t < x + ε' := ht.2
        have hle : ε' ≤ |x| - 1 / (N : ℝ) := min_le_right _ _
        rw [abs_lt]
        constructor <;> linarith
      have ht_abs : 1 / (N : ℝ) < |t| := by
        have hrev : |x| - |t| ≤ |x - t| := abs_sub_abs_le_abs_sub x t
        linarith
      have ht_notIcc : t ∉ Set.Icc (-(1 / (N : ℝ))) (1 / (N : ℝ)) := by
        intro hmem
        have habs : |t| ≤ 1 / (N : ℝ) := abs_le.mpr hmem
        linarith
      exact (hball ht_ball).resolve_right ht_notIcc
    have hx_int : x ∈ interior (closure (U : Set ℝ)) :=
      mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε', hε', hsub_closure⟩)
    rw [((heytingIsRegular_opens_iff U).mp hU).interior_closure] at hx_int
    exact hxU hx_int

/-- For every regular open `U : TopologicalSpace.Opens ℝ`,
`U ∪ {0} = ⋂ n : ℕ+, ↑((U ⊔ (-1/n, 1/n))ᶜᶜ)`. -/
theorem union_singleton_zero_eq_iInter_compl_compl (U : Opens ℝ) (hU : Heyting.IsRegular U) :
    (U : Set ℝ) ∪ {0} = ⋂ n : ℕ+, (((U ⊔ symmOpenBall n)ᶜᶜ : Opens ℝ) : Set ℝ) := by
  rw [union_singleton_zero_eq_iInter_interior U hU]
  exact Set.iInter_congr fun n ↦ (coe_sup_symmOpenBall_compl_compl U n).symm

/-- For every regular open `U : TopologicalSpace.Opens ℝ`,
`interior (U ∪ {0}) = U`. -/
theorem interior_union_singleton_zero_eq (U : Opens ℝ) (hU : Heyting.IsRegular U) :
    interior ((U : Set ℝ) ∪ {0}) = (U : Set ℝ) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal Set.subset_union_left U.isOpen)
  by_cases hx0 : x = 0
  · subst hx0
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hleft : Set.Ioo (-ε) 0 ⊆ (U : Set ℝ) := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.2.ne
      exact (hball ⟨ht.1, ht.2.trans hε⟩).resolve_right (by simpa using ht_ne)
    have hright : Set.Ioo 0 ε ⊆ (U : Set ℝ) := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.1.ne'
      exact (hball ⟨(neg_lt_zero.mpr hε).trans ht.1, ht.2⟩).resolve_right
        (by simpa using ht_ne)
    have hcl_left : Set.Icc (-ε) 0 ⊆ closure (U : Set ℝ) := by
      rw [← closure_Ioo (neg_lt_zero.mpr hε).ne]
      exact closure_mono hleft
    have hcl_right : Set.Icc 0 ε ⊆ closure (U : Set ℝ) := by
      rw [← closure_Ioo hε.ne]
      exact closure_mono hright
    have hIoo_sub : Set.Ioo (-ε) ε ⊆ closure (U : Set ℝ) := by
      intro t ht
      rcases le_or_gt t 0 with ht0 | ht0
      · exact hcl_left ⟨ht.1.le, ht0⟩
      · exact hcl_right ⟨ht0.le, ht.2.le⟩
    have h0_int : (0 : ℝ) ∈ interior (closure (U : Set ℝ)) :=
      mem_interior_iff_mem_nhds.mpr <| Metric.mem_nhds_iff.mpr
        ⟨ε, hε, by rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact hIoo_sub⟩
    rwa [((heytingIsRegular_opens_iff U).mp hU).interior_closure] at h0_int
  · exact (interior_subset hx).resolve_right (by simpa using hx0)

/-- For every regular open `U : TopologicalSpace.Opens ℝ`,
`U = Opens.interior (⋂ n : ℕ+, ↑((U ⊔ (-1/n, 1/n))ᶜᶜ))`. -/
theorem opens_eq_interior_iInter_compl_compl (U : Opens ℝ) (hU : Heyting.IsRegular U) :
    U = Opens.interior (⋂ n : ℕ+, (((U ⊔ symmOpenBall n)ᶜᶜ : Opens ℝ) : Set ℝ)) := by
  refine SetLike.ext fun x ↦ ?_
  rw [Opens.mem_interior, ← union_singleton_zero_eq_iInter_compl_compl U hU,
    interior_union_singleton_zero_eq U hU]
  rfl

/-- For every regular open `U : TopologicalSpace.Opens ℝ`,
`U = ⨅ n : ℕ+, (U ⊔ (-1/n, 1/n))ᶜᶜ` in `TopologicalSpace.Opens ℝ`. -/
theorem opens_eq_iInf_sup_symmOpenBall_compl_compl (U : Opens ℝ) (hU : Heyting.IsRegular U) :
    U = ⨅ n : ℕ+, (U ⊔ symmOpenBall n)ᶜᶜ := by
  rw [iInf_opens_eq_interior_iInter]
  exact opens_eq_interior_iInter_compl_compl U hU

/-- Equivalently, in the Booleanization `Heyting.Regular (TopologicalSpace.Opens ℝ)`, every
element `U` satisfies `U = ⨅ n : ℕ+, (U ⊔ symmOpenBallReg n)`. -/
theorem regular_eq_iInf_sup_symmOpenBallReg (U : Heyting.Regular (Opens ℝ)) :
    U = ⨅ n : ℕ+, U ⊔ symmOpenBallReg n := by
  apply Heyting.Regular.coe_injective
  rw [Heyting.Regular.coe_iInf]
  conv_lhs => rw [opens_eq_iInf_sup_symmOpenBall_compl_compl (U : Opens ℝ) U.prop]
  refine iInf_congr fun n ↦ ?_
  rw [Heyting.Regular.coe_sup, coe_symmOpenBallReg]

end MainLemma

section MainProposition

open TopologicalSpace

/-- The element `(ℝ \ {0}, ℝ)` does not belong to the sublocale join
`⨆ n : ℕ+, Sublocale.closedSublocale ((-1/n, 1/n), (-1/n, 1/n))` in
`MurchistonStanley (TopologicalSpace.Opens ℝ)`. -/
theorem puncturedRealElem_notMem_iSup_closedSublocale :
    puncturedRealElem ∉ ⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n) := by
  rw [Sublocale.mem_iSup_iff]
  rintro ⟨M, hM_sub, hM_inf⟩
  have hM_top : ∀ m ∈ M, m = ⊤ := by
    intro m hm
    obtain ⟨n, hmn⟩ := hM_sub m hm
    rw [Sublocale.mem_closedSublocale_iff] at hmn
    have hle_m : puncturedRealElem ≤ m := hM_inf ▸ sInf_le hm
    have hfst_top : m.fst = ⊤ := by
      refine top_unique ?_
      intro x _
      by_cases hx0 : x = 0
      · subst hx0
        exact SetLike.coe_subset_coe.mpr hmn.1 (zero_mem_symmOpenBall n)
      · exact SetLike.coe_subset_coe.mpr hle_m.1 (by simpa [coe_puncturedRealOpen] using hx0)
    have hsnd_top : m.snd = ⊤ := Heyting.Regular.coe_injective <| by
      refine top_unique ?_
      rw [← hfst_top]
      exact m.fst_le_snd
    exact MurchistonStanley.ext hfst_top hsnd_top
  have htop : puncturedRealElem = ⊤ := hM_inf.trans (le_antisymm le_top (le_sInf fun m hm ↦
    (hM_top m hm).ge))
  exact puncturedRealElem_ne_top htop

/-- In `TopologicalSpace.Opens ℝ`, `⨅ n : ℕ+, ((ℝ \ {0} ⊓ (-1/n, 1/n)) ⊔ U) = U`. -/
private lemma iInf_puncturedReal_inter_symmBall_sup (U : Opens ℝ) :
    ⨅ n : ℕ+, ((puncturedRealOpen ⊓ symmOpenBall n) ⊔ U) = U := by
  rw [iInf_opens_eq_interior_iInter]
  have hInter :
      (⋂ n : ℕ+, (((puncturedRealOpen ⊓ symmOpenBall n) ⊔ U : Opens ℝ) : Set ℝ)) =
        (U : Set ℝ) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun n x hxU ↦ Or.inr hxU)
    by_cases hxU : x ∈ (U : Set ℝ)
    · exact hxU
    · by_cases hx0 : x = 0
      · subst hx0
        have hx1 := (Set.mem_iInter.mp hx) 1
        rcases hx1 with ⟨hx_ne, _⟩ | hxU'
        · exact absurd rfl hx_ne
        · exact hxU'
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hx0)
        let N : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        have hN : 1 / (N : ℝ) < |x| := by
          simpa [N, Nat.cast_add, Nat.cast_one] using hk
        have hxN := (Set.mem_iInter.mp hx) N
        rcases hxN with ⟨_, hxIoo⟩ | hxU'
        · have habs : |x| < 1 / (N : ℝ) := abs_lt.mpr hxIoo
          linarith
        · exact hxU'
  rw [hInter]
  exact Opens.ext (U.isOpen.interior_eq)

/-- Joining `Sublocale.closedSublocale (ℝ \ {0}, ℝ)` with
`⨆ n : ℕ+, Sublocale.closedSublocale ((-1/n, 1/n), (-1/n, 1/n))` yields all of `K(Ω(ℝ))`. -/
theorem closedSublocale_puncturedRealElem_sup_iSup :
    Sublocale.closedSublocale puncturedRealElem ⊔
        (⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n)) = ⊤ := by
  have hsup_eq :
      Sublocale.closedSublocale puncturedRealElem ⊔
          (⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n)) =
        ⨆ n : ℕ+, Sublocale.closedSublocale (puncturedRealElem ⊓ symmBallElem n) := by
    refine le_antisymm (sup_le ?_ (iSup_le fun n ↦ ?_)) (iSup_le fun n ↦ ?_)
    · refine le_iSup_of_le 1 ?_
      rw [← Sublocale.closedSublocale_sup_closedSublocale]
      exact le_sup_left
    · refine le_iSup_of_le n ?_
      rw [← Sublocale.closedSublocale_sup_closedSublocale]
      exact le_sup_right
    · rw [← Sublocale.closedSublocale_sup_closedSublocale]
      exact sup_le le_sup_left
        (le_sup_of_le_right (le_iSup (fun m ↦ Sublocale.closedSublocale (symmBallElem m)) n))
  rw [hsup_eq]
  refine top_unique fun p _ ↦ ?_
  rw [Sublocale.mem_iSup_iff]
  let f : ℕ+ → MurchistonStanley (Opens ℝ) := fun n ↦
    ⟨(puncturedRealOpen ⊓ symmOpenBall n) ⊔ p.fst, symmOpenBallReg n ⊔ p.snd, by
      refine sup_le ?_ ?_
      · refine inf_le_right.trans ?_
        exact (Heyting.Regular.coe_le_coe.mpr le_sup_left :
          (symmOpenBallReg n : Opens ℝ) ≤ (symmOpenBallReg n ⊔ p.snd : Heyting.Regular (Opens ℝ)))
      · exact p.fst_le_snd.trans (Heyting.Regular.coe_le_coe.mpr le_sup_right)⟩
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨n, Sublocale.mem_closedSublocale_iff.mpr ⟨?_, ?_⟩⟩
    · exact le_sup_left
    · change (⊤ ⊓ symmOpenBallReg n : Heyting.Regular (Opens ℝ)) ≤ symmOpenBallReg n ⊔ p.snd
      rw [top_inf_eq]
      exact le_sup_left
  · have hinf : sInf (Set.range f) = ⨅ n : ℕ+, f n := rfl
    rw [hinf]
    refine MurchistonStanley.ext ?_ ?_
    · rw [MurchistonStanley.iInf_fst]
      exact (iInf_puncturedReal_inter_symmBall_sup p.fst).symm
    · rw [MurchistonStanley.iInf_snd]
      have hcomm : (⨅ n : ℕ+, (symmOpenBallReg n ⊔ p.snd)) =
          ⨅ n : ℕ+, (p.snd ⊔ symmOpenBallReg n) :=
        iInf_congr fun n ↦ sup_comm _ _
      rw [hcomm]
      exact regular_eq_iInf_sup_symmOpenBallReg p.snd

/-- The proper open sublocale `Sublocale.openSublocale (ℝ \ {0}, ℝ)` is contained in the
join of closed sublocales `⨆ n : ℕ+, Sublocale.closedSublocale ((-1/n, 1/n), (-1/n, 1/n))`. -/
theorem openSublocale_puncturedRealElem_le_iSup :
    Sublocale.openSublocale puncturedRealElem ≤
      ⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n) := by
  let S : Sublocale (MurchistonStanley (Opens ℝ)) :=
    ⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n)
  calc Sublocale.openSublocale puncturedRealElem
      = Sublocale.openSublocale puncturedRealElem ⊓ ⊤ := (inf_top_eq _).symm
    _ = Sublocale.openSublocale puncturedRealElem ⊓
          (Sublocale.closedSublocale puncturedRealElem ⊔ S) := by
        rw [closedSublocale_puncturedRealElem_sup_iSup]
    _ = (Sublocale.openSublocale puncturedRealElem ⊓
            Sublocale.closedSublocale puncturedRealElem) ⊔
          (Sublocale.openSublocale puncturedRealElem ⊓ S) := inf_sup_left _ _ _
    _ = Sublocale.openSublocale puncturedRealElem ⊓ S := by
        rw [inf_comm (Sublocale.openSublocale puncturedRealElem),
          Sublocale.closedSublocale_inf_openSublocale, bot_sup_eq]
    _ ≤ S := inf_le_right

/-- The join `⨆ n : ℕ+, Sublocale.closedSublocale ((-1/n, 1/n), (-1/n, 1/n))` is a proper
sublocale of `K(Ω(ℝ))`. -/
theorem iSup_closedSublocale_symmBallElem_ne_top :
    (⨆ n : ℕ+, Sublocale.closedSublocale (symmBallElem n)) ≠ ⊤ := fun htop ↦
  puncturedRealElem_notMem_iSup_closedSublocale (htop ▸ Sublocale.mem_top puncturedRealElem)

end MainProposition

end Papers.arxiv_2510_00987
