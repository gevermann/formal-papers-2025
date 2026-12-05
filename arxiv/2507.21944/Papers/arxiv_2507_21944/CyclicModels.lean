module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.CustomerStable
public import Papers.arxiv_2507_21944.CyclicCoalition
public import Papers.arxiv_2507_21944.Example2Table4
public import Papers.arxiv_2507_21944.RoundFillFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cyclic-Coalition Stable Formulations `(CFLCP)_CC` and `(CFLCP)_CC^R`

Formalizes Section 6.1 and Section 6.2 of Domínguez and Jaime-Alcántara, *Stable formulations for
the Capacitated Facility Location Problem with Customer Preferences* (`arXiv:2507.21944v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Model `(CFLCP)_CC` (`IsCFLCPCCFeasible`, `cflcpCCObj`), objective alignment
  (`cflcpCCObj_eq_cflcpObj`), forward soundness (`IsCFLCPCCFeasible.isCyclicCoalitionStableSol`)
  for all `c : J → ℕ`, completeness (`exists_isCFLCPCCFeasible_of_isCyclicCoalitionStableSol`)
  under positive plant capacities (`∀ j, 0 < c j`), and a zero-capacity sharpness counterexample
  (`cflcpCC_zero_cap_infeasible`) demonstrating that `∀ j, 0 < c j` is genuinely required.
- Reduced model `(CFLCP)_CC^R` (`IsCFLCPCCRRelaxedFeasible`, `IsCFLCPCCRFeasible`), forward
  soundness (`IsCFLCPCCRFeasible.isCyclicCoalitionStableSol`), unconditional completeness
  (`exists_isCFLCPCCRFeasible_of_isCyclicCoalitionStableSol`,
  `exists_isCFLCPCCRFeasible_iff_isCyclicCoalitionStableSol`) for all `c : J → ℕ` via direct
  cycle extraction on the saturated-plant preference digraph, and Proposition 6
  (`isCFLCPCCR_x_relaxation_integral`, `exists_isCFLCPCCRFeasible_le_of_relaxed`).
- Example 2 plant-order realizations (`ex2Y`, `ex2U_P1`, `ex2U_P2`,
  `ex2_plantOrder_P1_feasible_rows`, `ex2_plantOrder_P2_feasible_rows`,
  `ex2_plantOrder_P3_infeasible`) and non-degenerate witnesses (`cflcpCC_nondegenerate_witness`,
  `cflcpCCR_nondegenerate_witness`).

## Source correspondence

`CFLP_with_preferences-FINAL.tex`, Section 6 (`L521–644`):
- `\eqref{CFLCProunds}` (`L522–535`): `IsCFLCPCCFeasible`, `cflcpCCObj`,
  `IsCFLCPCCFeasible.isCyclicCoalitionStableSol`,
  `exists_isCFLCPCCFeasible_of_isCyclicCoalitionStableSol`, `cflcpCC_zero_cap_infeasible`.
- Example 2 (`L576`): `ex2Y`, `ex2U_P1`, `ex2U_P2`, `ex2_plantOrder_P1_feasible_rows`,
  `ex2_plantOrder_P2_feasible_rows`, `ex2_plantOrder_P3_infeasible`.
- Reduced `\eqref{CFLCProunds}` (`L612–627`) and Proposition 6 (`L634–644`):
  `IsCFLCPCCRRelaxedFeasible`, `IsCFLCPCCRFeasible`,
  `IsCFLCPCCRFeasible.isCyclicCoalitionStableSol`,
  `exists_isCFLCPCCRFeasible_of_isCyclicCoalitionStableSol`,
  `exists_isCFLCPCCRFeasible_iff_isCyclicCoalitionStableSol`,
  `isCFLCPCCR_x_relaxation_integral`, `exists_isCFLCPCCRFeasible_le_of_relaxed`.

## Formalization Notes

In `exists_isCFLCPCCFeasible_of_isCyclicCoalitionStableSol`, positive capacities (`∀ j, 0 < c j`)
are genuinely necessary for `(CFLCP)_CC`: if `c j = 0` and `y j = 1`, the fill-round capacity
constraint at `r = 0` forces `u j 0 = 1`, consuming the unique round-0 fill slot
(`cflcpCC_zero_cap_infeasible`). By contrast, `(CFLCP)_CC^R` indexes rounds over `J`, so
`exists_isCFLCPCCRFeasible_of_isCyclicCoalitionStableSol` holds unconditionally for all `c : J → ℕ`.
See `Papers/arxiv_2507_21944/README.md`.
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization
open scoped Matrix

/-! ### Customer-round model `(CFLCP)_CC` (`\eqref{CFLCProunds}`) -/

section ModelCC

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Full binary feasibility for `(CFLCP)_CC` (`\eqref{CFLCPBrounds_allocation}`–
`\eqref{CFLCPBrounds_binarias}`), indexing allocation rounds `r : Fin (Fintype.card I)`. -/
def IsCFLCPCCFeasible (c : J → ℕ) (pref : I → LinearOrder J) (y : J → ℝ)
    (u : J → Fin (Fintype.card I) → ℝ) (x : I → J → Fin (Fintype.card I) → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i j, IsBinaryVec (x i j)) ∧ (∀ j, IsBinaryVec (u j)) ∧
    (∀ i, ∑ j, ∑ r, x i j r = 1) ∧ (∀ r, ∑ i, ∑ j, x i j r = 1) ∧ (∀ i j, ∑ r, x i j r ≤ y j) ∧
    (∀ j, ∑ r, u j r ≤ y j) ∧ (∀ r, ∑ j, u j r ≤ 1) ∧ (∀ j r, ∑ i, ∑ r' ∈ Finset.Iic r,
      x i j r' ≤ ((c j : ℝ) - 1) * y j + ∑ r' ∈ Finset.Iic r, u j r') ∧
    (∀ j r, (c j : ℝ) * ∑ r' ∈ Finset.Iic r, u j r' ≤ ∑ i, ∑ r' ∈ Finset.Iic r, x i j r') ∧
    ∀ i r j, y j - ∑ r' ∈ Finset.Iio r, u j r' ≤ (let _ := pref i;
      ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic r, x i j' r') + ∑ j', ∑ r' ∈ Finset.Ioi r, x i j' r'

lemma isCFLCPCCFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y : J → ℝ)
    (u : J → Fin (Fintype.card I) → ℝ) (x : I → J → Fin (Fintype.card I) → ℝ) :
    IsCFLCPCCFeasible c pref y u x = (IsBinaryVec y ∧ (∀ i j, IsBinaryVec (x i j)) ∧
      (∀ j, IsBinaryVec (u j)) ∧ (∀ i, ∑ j, ∑ r, x i j r = 1) ∧ (∀ r, ∑ i, ∑ j, x i j r = 1) ∧
      (∀ i j, ∑ r, x i j r ≤ y j) ∧ (∀ j, ∑ r, u j r ≤ y j) ∧ (∀ r, ∑ j, u j r ≤ 1) ∧
      (∀ j r, ∑ i, ∑ r' ∈ Finset.Iic r, x i j r' ≤
        ((c j : ℝ) - 1) * y j + ∑ r' ∈ Finset.Iic r, u j r') ∧
      (∀ j r, (c j : ℝ) * ∑ r' ∈ Finset.Iic r, u j r' ≤ ∑ i, ∑ r' ∈ Finset.Iic r, x i j r') ∧
      ∀ i r j, y j - ∑ r' ∈ Finset.Iio r, u j r' ≤ (let _ := pref i;
        ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic r, x i j' r') +
          ∑ j', ∑ r' ∈ Finset.Ioi r, x i j' r') := by rfl

@[simp, grind =]
lemma isCFLCPCCFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y : J → ℝ}
    {u : J → Fin (Fintype.card I) → ℝ} {x : I → J → Fin (Fintype.card I) → ℝ} :
    IsCFLCPCCFeasible c pref y u x ↔ IsBinaryVec y ∧ (∀ i j, IsBinaryVec (x i j)) ∧
      (∀ j, IsBinaryVec (u j)) ∧ (∀ i, ∑ j, ∑ r, x i j r = 1) ∧ (∀ r, ∑ i, ∑ j, x i j r = 1) ∧
      (∀ i j, ∑ r, x i j r ≤ y j) ∧ (∀ j, ∑ r, u j r ≤ y j) ∧ (∀ r, ∑ j, u j r ≤ 1) ∧
      (∀ j r, ∑ i, ∑ r' ∈ Finset.Iic r, x i j r' ≤
        ((c j : ℝ) - 1) * y j + ∑ r' ∈ Finset.Iic r, u j r') ∧
      (∀ j r, (c j : ℝ) * ∑ r' ∈ Finset.Iic r, u j r' ≤ ∑ i, ∑ r' ∈ Finset.Iic r, x i j r') ∧
      ∀ i r j, y j - ∑ r' ∈ Finset.Iio r, u j r' ≤ (let _ := pref i;
        ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic r, x i j' r') +
          ∑ j', ∑ r' ∈ Finset.Ioi r, x i j' r' := Iff.rfl

/-- Objective function `\eqref{CFLCPBrounds_OF1}` for `(CFLCP)_CC`. -/
def cflcpCCObj (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ)
    (x : I → J → Fin (Fintype.card I) → ℝ) : ℝ :=
  (∑ j, f j * y j) + ∑ i, ∑ j, ∑ r, g i j * x i j r

lemma cflcpCCObj_def (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ)
    (x : I → J → Fin (Fintype.card I) → ℝ) :
    cflcpCCObj f g y x = (∑ j, f j * y j) + ∑ i, ∑ j, ∑ r, g i j * x i j r := by rfl

@[simp, grind =]
lemma cflcpCCObj_apply (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ)
    (x : I → J → Fin (Fintype.card I) → ℝ) :
    cflcpCCObj f g y x = (∑ j, f j * y j) + ∑ i, ∑ j, ∑ r, g i j * x i j r := by rfl

/-- Objective alignment between `(CFLCP)_CC` and the aggregated assignment `∑ r, x i j r`. -/
theorem cflcpCCObj_eq_cflcpObj (f : J → ℝ) (g : I → J → ℝ) (y : J → ℝ)
    (x : I → J → Fin (Fintype.card I) → ℝ) :
    cflcpCCObj f g y x = cflcpObj f g y (fun i j ↦ ∑ r, x i j r) := by
  rw [cflcpCCObj_def, cflcpObj_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm

/-- Forward soundness of `(CFLCP)_CC` (for all `c : J → ℕ`): any feasible `(y, u, x)` projects
to a cyclic-coalition stable location-allocation `(y, fun i j ↦ ∑ r, x i j r)`. -/
theorem IsCFLCPCCFeasible.isCyclicCoalitionStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {u : J → Fin (Fintype.card I) → ℝ}
    {x : I → J → Fin (Fintype.card I) → ℝ} (h : IsCFLCPCCFeasible c pref y u x) :
    IsCyclicCoalitionStableSol c pref y (fun i j ↦ ∑ r, x i j r) := by
  classical
  obtain ⟨hy, hxbin, hu, hrowI, hrowR, hopen, huseab, -, hcap0, hcap1, hpref⟩ :=
    isCFLCPCCFeasible_iff.mp h
  let xAgg : I → J → ℝ := fun i j ↦ ∑ r, x i j r
  have hxAgg_bin : ∀ i, IsBinaryVec (xAgg i) := fun i j ↦ (sum_binary_eq_zero_or_one Finset.univ
    (fun r _ ↦ hxbin i j r) ((Finset.single_le_sum (fun j'' _ ↦ Finset.sum_nonneg fun r _ ↦
      (hxbin i j'' r).nonneg) (Finset.mem_univ j)).trans (hrowI i).le)).elim
    (fun h0 ↦ by dsimp [xAgg]; rw [h0]; exact isBinary_zero)
    (fun h1 ↦ by dsimp [xAgg]; rw [h1]; exact isBinary_one)
  have hcapAgg (j) : ∑ i, xAgg i j ≤ (c j : ℝ) * y j := by
    rcases hy j with hy0 | hy1
    · rw [Finset.sum_eq_zero fun i _ ↦ le_antisymm ((hopen i j).trans hy0.le)
        (hxAgg_bin i j).nonneg, hy0, mul_zero]
    · by_cases hI : Nonempty I
      · have h0 := hcap0 j ⟨Fintype.card I - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
        rw [Finset.eq_univ_iff_forall.mpr fun r ↦
            Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.2)), hy1, mul_one] at h0
        rw [hy1, mul_one]; linarith [(huseab j).trans hy1.le]
      · have : IsEmpty I := not_nonempty_iff.mp hI; simp [hy1]
  have hloc : IsBinaryLocAlloc c y xAgg :=
    isBinaryLocAlloc_iff.mpr ⟨hy, hxAgg_bin, hrowI, hcapAgg, hopen⟩
  obtain ⟨assign, ⟨hassign, hfeas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hloc
  have hround_ex (i : I) : ∃ r : Fin (Fintype.card I),
      x i (assign i) r = 1 ∧ ∀ j' r', (j', r') ≠ (assign i, r) → x i j' r' = 0 := by
    obtain ⟨⟨pj, pr⟩, -, hp1, hp0⟩ := existsUnique_of_sum_binary_eq_one Finset.univ
      (fun p : J × Fin (Fintype.card I) ↦ fun _ ↦ hxbin i p.1 p.2)
      (by simpa [Fintype.sum_prod_type] using hrowI i)
    have hpj : pj = assign i := by_contra fun hne ↦ by
      have hx0 : xAgg i pj = 0 := hassign ▸ assignIndicator_apply_ne (R := ℝ) (Ne.symm hne)
      linarith [Finset.single_le_sum (fun r _ ↦ (hxbin i pj r).nonneg) (Finset.mem_univ pr)]
    subst hpj; exact ⟨pr, hp1, fun j' r' hne ↦ hp0 (j', r') (Finset.mem_univ _) hne⟩
  choose roundOf hround1 hround0 using hround_ex
  have hround_inj : Function.Injective roundOf := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (show ({(i₁, assign i₁), (i₂, assign i₂)} :
        Finset (I × J)) ⊆ Finset.univ from Finset.subset_univ _)
      fun q _ _ ↦ (hxbin q.1 q.2 (roundOf i₁)).nonneg
    rw [Finset.sum_pair (fun e ↦ hne (congrArg Prod.fst e)), hround1 i₁,
      show x i₂ (assign i₂) (roundOf i₁) = 1 from heq ▸ hround1 i₂] at hle
    linarith [show ∑ p : I × J, x p.1 p.2 (roundOf i₁) = 1 by
      simpa [Fintype.sum_prod_type] using hrowR (roundOf i₁)]
  have hpref_zero (i j) (hlt : (pref i).lt j (assign i)) :
      (let _ := pref i; ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic (roundOf i), x i j' r') +
        ∑ j', ∑ r' ∈ Finset.Ioi (roundOf i), x i j' r' = 0 := by
    let _ := pref i
    rw [Finset.sum_eq_zero fun j' hj' ↦ Finset.sum_eq_zero fun r' _ ↦ hround0 i j' r' fun e ↦
        not_le_of_gt hlt ((Prod.mk.inj e).1 ▸ (Finset.mem_filter.mp hj').2),
      Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun r' hr' ↦ hround0 i j' r' fun e ↦
        ne_of_gt (Finset.mem_Ioi.mp hr') (Prod.mk.inj e).2, add_zero]
  have hstep_mono {i₁ i₂ : I} (hrlt : roundOf i₁ < roundOf i₂) :
      ¬ (pref i₁).lt (assign i₂) (assign i₁) := fun hlt ↦ by
    let j := assign i₂; have hyj : y j = 1 := (isFeasibleAlloc_iff.mp hfeas).1 i₂
    have hpi := hpref i₁ (roundOf i₁) j; rw [hyj, hpref_zero i₁ j hlt] at hpi
    obtain ⟨r₀, hr₀_mem, hr₀_nz⟩ : ∃ r₀ ∈ Finset.Iio (roundOf i₁), u j r₀ ≠ 0 := by_contra
      fun h ↦ by push Not at h; linarith [Finset.sum_eq_zero h]
    have hge1 : 1 ≤ ∑ r' ∈ Finset.Iic r₀, u j r' := ((hu j r₀).resolve_left hr₀_nz).symm.le.trans
      (Finset.single_le_sum (fun r' _ ↦ (hu j r').nonneg) (Finset.mem_Iic.mpr le_rfl))
    have hnot_mem : roundOf i₂ ∉ Finset.Iic r₀ :=
      Finset.mem_Iic.not.mpr (not_le_of_gt ((Finset.mem_Iio.mp hr₀_mem).trans hrlt))
    have hsum_le : (∑ i', ∑ r' ∈ Finset.Iic r₀, x i' j r') + x i₂ j (roundOf i₂) ≤
        ∑ i', xAgg i' j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₂), add_right_comm,
        ← Finset.add_sum_erase _ (fun i' ↦ xAgg i' j) (Finset.mem_univ i₂)]
      refine add_le_add ?_ (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ ↦ (hxbin ..).nonneg)
      rw [add_comm, ← Finset.sum_insert hnot_mem]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        (hxbin ..).nonneg
    linarith [mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg (c j)), hcap1 j r₀, hround1 i₂,
      by simpa [hyj] using hcapAgg j]
  refine isCyclicCoalitionStableSol_iff.mpr ⟨assign, hassign, hloc,
    cyclicCoalitionStable_of_no_perm (isCustomerStable_iff.mpr ⟨hfeas, fun i hbc ↦ ?_⟩)
      fun S hS γ hγ ↦ ?_⟩
  · obtain ⟨j', hlt, hyj', hcard⟩ := isBlockingCustomer_iff.mp hbc
    have hpi := hpref i (roundOf i) j'; rw [hyj', hpref_zero i j' hlt] at hpi
    have hge1 : 1 ≤ ∑ r' ∈ Finset.Iic (roundOf i), u j' r' := by
      linarith [Finset.sum_le_sum_of_subset_of_nonneg
        (show Finset.Iio (roundOf i) ⊆ Finset.Iic (roundOf i) from fun _ hr' ↦
          Finset.mem_Iic.mpr (Finset.mem_Iio.mp hr').le) fun r' _ _ ↦ (hu j' r').nonneg]
    have hsum_le : ∑ i', ∑ r' ∈ Finset.Iic (roundOf i), x i' j' r' ≤ ∑ i', xAgg i' j' :=
      Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (Finset.Iic (roundOf i))) fun _ _ _ ↦ (hxbin ..).nonneg
    linarith [mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg (c j')), hcap1 j' (roundOf i),
      colSum_assignIndicator hassign j', (Nat.cast_lt (α := ℝ)).mpr hcard]
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (S.image roundOf) (hS.image _))
    have hle : roundOf i₀ ≤ roundOf (γ ⟨i₀, hi₀⟩).1 :=
      hi₀_eq.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem roundOf (γ ⟨i₀, hi₀⟩).2)
    refine hstep_mono (lt_of_le_of_ne hle fun heq ↦ ?_) (hγ ⟨i₀, hi₀⟩)
    have hbad := hγ ⟨i₀, hi₀⟩; rw [← hround_inj heq] at hbad
    exact @lt_irrefl J (pref i₀).toPreorder _ hbad

/-- Converse to soundness of `(CFLCP)_CC` (under `∀ j, 0 < c j`): every cyclic-coalition stable
location-allocation `(y, x)` lifts to a feasible solution `(y, u, x3)` of `(CFLCP)_CC` with
`∑ r, x3 i j r = x i j`. -/
theorem exists_isCFLCPCCFeasible_of_isCyclicCoalitionStableSol [DecidableEq J] {c : J → ℕ}
    (hc : ∀ j, 0 < c j) {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ}
    (h : IsCyclicCoalitionStableSol c pref y x) :
    ∃ (u : J → Fin (Fintype.card I) → ℝ) (x3 : I → J → Fin (Fintype.card I) → ℝ),
      IsCFLCPCCFeasible c pref y u x3 ∧ ∀ i j, ∑ r, x3 i j r = x i j := by
  classical
  obtain ⟨assign, hassign, hloc, hcyc⟩ := isCyclicCoalitionStableSol_iff.mp h
  obtain ⟨hy, -, -, -, -⟩ := isBinaryLocAlloc_iff.mp hloc
  let openSet : Finset J := Finset.univ.filter fun j ↦ y j = 1
  obtain ⟨σ, hcap, hgreedy_eq⟩ := exists_equiv_greedyOrderAlloc_of_isCyclicCoalitionStable c pref
    openSet assign ((show (· ∈ openSet) = (fun j ↦ y j = 1) by funext j; simp [openSet]) ▸ hcyc)
  have hfeas : IsFeasibleAlloc c (fun j ↦ y j = 1) assign := (isCustomerStable_iff.mp
    (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hcyc).1).1).1
  let R (j : J) : Finset (Fin (Fintype.card I)) := Finset.univ.filter fun r' ↦ assign (σ r') = j
  let x3 : I → J → Fin (Fintype.card I) → ℝ := fun i j r ↦ if σ r = i ∧ assign i = j then 1 else 0
  let u : J → Fin (Fintype.card I) → ℝ := fun j r ↦ if h : (R j).card = c j then
    (if r = (R j).max' (Finset.card_pos.mp (h ▸ hc j)) then 1 else 0) else 0
  have hu_bin (j r) : IsBinary (u j r) := by
    dsimp only [u]; split_ifs; exacts [isBinary_one, isBinary_zero, isBinary_zero]
  have hx3_agg (i j) : ∑ r, x3 i j r = x i j := by
    rw [← hassign, assignIndicator_apply, Finset.sum_eq_single (σ.symm i) (fun r _ hne ↦ by
      simp [x3, show σ r ≠ i from fun heq ↦ hne (σ.symm_apply_eq.mpr heq.symm).symm])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [x3]
  have hR_card (j) : (R j).card ≤ c j := by
    rw [show (R j).card = (Finset.univ.filter fun i : I ↦ assign i = j).card from
      Finset.card_bij (fun r' _ ↦ σ r') (fun _ hr' ↦ by simpa [R] using hr')
        (fun _ _ _ _ h ↦ σ.injective h)
        fun i hi ↦ ⟨σ.symm i, by simpa [R] using hi, σ.apply_symm_apply i⟩]
    exact (isFeasibleAlloc_iff.mp hfeas).2 j
  have hR0_of_hy0 (j) (hy0 : y j = 0) : R j = ∅ := Finset.filter_eq_empty_iff.mpr fun r _ ha ↦ by
    linarith [ha ▸ (isFeasibleAlloc_iff.mp hfeas).1 (σ r)]
  have hL_sum (j r) :
      ∑ i, ∑ r' ∈ Finset.Iic r, x3 i j r' = (((R j).filter (· ≤ r)).card : ℝ) := by
    rw [Finset.sum_comm, show ((R j).filter (· ≤ r)).card = ((Finset.Iic r).filter fun r' ↦
        assign (σ r') = j).card from congrArg Finset.card (by ext r'; simp [R, and_comm]),
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.sum_eq_single (σ r') (fun i _ hne ↦ by simp [x3, hne.symm])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [x3]
  have hsum_u (j r) : ∑ r' ∈ Finset.Iic r, u j r' =
      if ((R j).filter (· ≤ r)).card = c j then 1 else 0 := by
    split_ifs with hcard
    · have hfull : (R j).card = c j :=
        le_antisymm (hR_card j) (hcard ▸ Finset.card_le_card (Finset.filter_subset _ _))
      let rm := (R j).max' (Finset.card_pos.mp (hfull ▸ hc j))
      have hsub : (R j).filter (· ≤ r) = R j :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hfull.trans hcard.symm).le
      have hm : rm ∈ (R j).filter (· ≤ r) := by rw [hsub]; exact Finset.max'_mem (R j) _
      rw [Finset.sum_eq_single rm (fun _ _ hne ↦ by simp [u, hfull, rm, hne])
        fun hni ↦ absurd (Finset.mem_Iic.mpr (Finset.mem_filter.mp hm).2) hni]
      simp [u, hfull, rm]
    · exact Finset.sum_eq_zero fun r' hr' ↦ by
        dsimp only [u]; split_ifs with hfull heq
        · exfalso; apply hcard
          have hsub : (R j).filter (· ≤ r) = R j := Finset.filter_true_of_mem fun q hq ↦
            (Finset.le_max' (R j) q hq).trans (by subst heq; exact Finset.mem_Iic.mp hr')
          rw [hsub, hfull]
        exacts [rfl, rfl]
  refine ⟨u, x3, isCFLCPCCFeasible_iff.mpr ⟨hy, fun _ _ _ ↦ isBinary_ite _, hu_bin,
      fun i ↦ by simp [hx3_agg, (isBinaryLocAlloc_iff.mp hloc).2.2.1 i], fun r ↦ ?_,
      fun i j ↦ by rw [hx3_agg]; exact (isBinaryLocAlloc_iff.mp hloc).2.2.2.2 i j,
      fun j ↦ ?_, fun r ↦ ?_, fun j r ↦ ?_, fun j r ↦ ?_, fun i r j ↦ ?_⟩, hx3_agg⟩
  · rw [Finset.sum_eq_single (σ r) (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [x3, hne.symm]) fun hm ↦ absurd (Finset.mem_univ _) hm,
      Finset.sum_eq_single (assign (σ r)) (fun j _ hne ↦ by simp [x3, hne.symm])
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [x3]
  · by_cases hfull : (R j).card = c j
    · let rm := (R j).max' (Finset.card_pos.mp (hfull ▸ hc j))
      rw [Finset.sum_eq_single rm (fun _ _ hne ↦ by simp [u, hfull, rm, hne])
        fun hm ↦ absurd (Finset.mem_univ _) hm]
      rcases hy j with hy0 | hy1
      exacts [absurd (by simpa [hR0_of_hy0 j hy0] using hfull) (hc j).ne,
        by simp [u, hfull, rm, hy1]]
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [u, hfull]]; exact (hy j).nonneg
  · refine (Finset.sum_le_sum fun j _ ↦ show u j r ≤ if assign (σ r) = j then 1 else 0 from by
      dsimp only [u]; split_ifs with h1 h2 h3 <;> norm_num
      have hm : r ∈ R j := h2.symm ▸ Finset.max'_mem (R j) (Finset.card_pos.mp (h1 ▸ hc j))
      exact absurd (Finset.mem_filter.mp hm).2 h3).trans (by simp)
  · rw [hL_sum j r, hsum_u j r]; rcases hy j with hy0 | hy1
    · simp [hR0_of_hy0 j hy0, hy0, ite_eq_right_iff.mpr fun h' ↦ absurd h' (hc j).ne]
    · rw [hy1, mul_one]; split_ifs with hfull
      · rw [hfull]; linarith
      · have hlt : (((R j).filter (· ≤ r)).card : ℝ) + 1 ≤ (c j : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_ne ((Finset.card_le_card
            (Finset.filter_subset _ _)).trans (hR_card j)) hfull)
        linarith
  · rw [hL_sum j r, hsum_u j r]; split_ifs with hfull
    exacts [by rw [mul_one, hfull], by rw [mul_zero]; exact Nat.cast_nonneg _]
  · have hx3_nn (j' r') : 0 ≤ x3 i j' r' := (isBinary_ite _).nonneg
    have h1_nn : 0 ≤ (let _ := pref i; ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic r, x3 i j' r') :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hx3_nn _ _
    have h2_nn : 0 ≤ ∑ j', ∑ r' ∈ Finset.Ioi r, x3 i j' r' :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hx3_nn _ _
    rcases hy j with hy0 | hy1
    · linarith [Finset.sum_nonneg (s := Finset.Iio r) fun r' _ ↦ (hu_bin j r').nonneg]
    · by_cases hfp : ∃ r₀ ∈ Finset.Iio r, u j r₀ = 1
      · obtain ⟨r₀, hr₀, hu1⟩ := hfp
        linarith [hu1.symm.le.trans (Finset.single_le_sum (fun r' _ ↦ (hu_bin j r').nonneg) hr₀)]
      · rw [hy1, Finset.sum_eq_zero fun r' hr' ↦ (hu_bin j r').resolve_right fun h1 ↦
          hfp ⟨r', hr', h1⟩, sub_zero]
        let ri := σ.symm i; have hx3_self : x3 i (assign i) ri = 1 := by simp [x3, ri]
        rcases lt_or_ge r ri with hlt | hle
        · have hle1 : 1 ≤ ∑ j', ∑ r' ∈ Finset.Ioi r, x3 i j' r' :=
            (hx3_self.symm.le.trans (Finset.single_le_sum (fun r' _ ↦ hx3_nn _ r')
              (Finset.mem_Ioi.mpr hlt))).trans (Finset.single_le_sum (f := fun j' ↦
                ∑ r' ∈ Finset.Ioi r, x3 i j' r') (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                hx3_nn _ _) (Finset.mem_univ (assign i)))
          linarith
        · have hlt_c : ((R j).filter (· < ri)).card < c j := Nat.lt_of_le_of_ne
            ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hR_card j)) fun heq ↦ by
              have hfull : (R j).card = c j :=
                le_antisymm (hR_card j) (heq ▸ Finset.card_le_card (Finset.filter_subset _ _))
              have hsub : (R j).filter (· < ri) = R j := Finset.eq_of_subset_of_card_le
                (Finset.filter_subset _ _) (hfull.trans heq.symm).le
              have hm : (R j).max' (Finset.card_pos.mp (hfull ▸ hc j)) ∈ (R j).filter (· < ri) :=
                by rw [hsub]; exact Finset.max'_mem (R j) _
              exact hfp ⟨_, Finset.mem_Iio.mpr ((Finset.mem_filter.mp hm).2.trans_le hle),
                by simp [u, hfull]⟩
          have hpref_le : (pref i).le (assign i) j := by
            have hm := greedyOrderAlloc_min_available c pref openSet σ hcap ri
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hy1⟩) (by rwa [hgreedy_eq,
                show (Finset.univ.filter fun r' ↦ r' < ri ∧ assign (σ r') = j) =
                  (R j).filter (· < ri) from by ext r'; simp [R, and_comm]])
            rwa [hgreedy_eq, σ.apply_symm_apply] at hm
          let _ := pref i
          have hle1 : 1 ≤ ∑ j' with j' ≤ j, ∑ r' ∈ Finset.Iic r, x3 i j' r' :=
            (hx3_self.symm.le.trans (Finset.single_le_sum (fun r' _ ↦ hx3_nn _ r')
              (Finset.mem_Iic.mpr hle))).trans (Finset.single_le_sum
              (s := Finset.univ.filter fun j' ↦ j' ≤ j)
              (f := fun j' ↦ ∑ r' ∈ Finset.Iic r, x3 i j' r')
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hx3_nn _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref_le⟩))
          linarith

/-- Sharpness counterexample showing that positive plant capacities (`∀ j, 0 < c j`) are genuinely
necessary for `(CFLCP)_CC`: with `I = Fin 1`, `J = Fin 2`, `c = ![0, 1]`, `y = ![1, 1]`, and
`x = assignIndicator (R := ℝ) (fun _ ↦ 1)`, `(y, x)` is cyclic-coalition stable yet admits no
feasible `(CFLCP)_CC` lift `(u, x3)`. -/
theorem cflcpCC_zero_cap_infeasible :
    let c : Fin 2 → ℕ := ![0, 1]
    let pref : Fin 1 → LinearOrder (Fin 2) := fun _ ↦ inferInstance
    let y : Fin 2 → ℝ := ![1, 1]
    let x : Fin 1 → Fin 2 → ℝ := assignIndicator (R := ℝ) (fun _ : Fin 1 ↦ (1 : Fin 2))
    IsCyclicCoalitionStableSol c pref y x ∧ ∀ u x3, ¬ IsCFLCPCCFeasible c pref y u x3 := by
  intro c pref y x
  let assign : Fin 1 → Fin 2 := fun _ ↦ 1
  have hy : IsBinaryVec y := fun j ↦ by fin_cases j <;> simp [y]
  have hfeas : IsFeasibleAlloc c (fun j ↦ y j = 1) assign := by
    refine isFeasibleAlloc_iff.mpr ⟨fun i ↦ by fin_cases i; simp [assign, y], fun j ↦ ?_⟩
    fin_cases j
    · simp [c, assign]
    · simp [c, assign]
  have hloc : IsBinaryLocAlloc c y x :=
    (isBinaryLocAlloc_assignIndicator_iff assign).mpr ⟨hy, hfeas⟩
  have hstab : IsCyclicCoalitionStable c pref (fun j ↦ y j = 1) assign := by
    refine cyclicCoalitionStable_of_no_perm (isCustomerStable_iff.mpr ⟨hfeas, fun i hbc ↦ ?_⟩)
      fun S hS γ hγ ↦ ?_
    · obtain ⟨j', hlt, -, hcard⟩ := isBlockingCustomer_iff.mp hbc
      fin_cases i; fin_cases j'
      · have h0 : (Finset.univ.filter fun i' : Fin 1 ↦ assign i' = 0).card = 0 := by decide
        change (Finset.univ.filter fun i' : Fin 1 ↦ assign i' = 0).card < c 0 at hcard
        rw [h0] at hcard; exact Nat.not_lt_zero _ hcard
      · exact absurd hlt (by decide)
    · obtain ⟨i₀, hi₀⟩ := hS
      have hi_eq : (γ ⟨i₀, hi₀⟩).1 = i₀ := Subsingleton.elim _ _
      have hlt := hγ ⟨i₀, hi₀⟩
      rw [hi_eq] at hlt
      exact @lt_irrefl (Fin 2) _ _ hlt
  refine ⟨isCyclicCoalitionStableSol_iff.mpr ⟨assign, rfl, hloc, hstab⟩, fun u x3 h ↦ ?_⟩
  obtain ⟨-, hxbin, hu, -, hrowR, -, -, hur, hcap0, -, -⟩ := isCFLCPCCFeasible_iff.mp h
  let r₀ : Fin (Fintype.card (Fin 1)) := ⟨0, Fintype.card_pos⟩
  have hiic : Finset.Iic r₀ = {r₀} := by
    ext r'; simp only [Finset.mem_Iic, Finset.mem_singleton]
    have hr' : r'.1 < 1 := by simpa only [Fintype.card_fin] using r'.2
    exact ⟨fun _ ↦ Fin.ext (by dsimp only [r₀]; omega), fun heq ↦ heq ▸ le_rfl⟩
  have hrR := hrowR r₀
  simp only [Fin.sum_univ_one, Fin.sum_univ_two] at hrR
  have hc0 : x3 0 0 r₀ ≤ -1 + u 0 r₀ := by
    simpa [hiic, c, y] using hcap0 0 r₀
  have hu0 : u 0 r₀ = 1 := by linarith [(hxbin 0 0 r₀).nonneg, (hu 0 r₀).le_one]
  have hx0 : x3 0 0 r₀ = 0 := by linarith [(hxbin 0 0 r₀).nonneg, (hu 0 r₀).le_one]
  have hx1 : x3 0 1 r₀ = 1 := by linarith
  have hc1 : x3 0 1 r₀ ≤ u 1 r₀ := by
    simpa [hiic, c, y] using hcap0 1 r₀
  have hu_sum := hur r₀
  simp only [Fin.sum_univ_two] at hu_sum
  linarith

end ModelCC

/-! ### Reduced model `(CFLCP)_CC^R` (`\eqref{CFLCProunds}`) and Proposition 6 -/

section ModelCCR

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial linear relaxation of `(CFLCP)_CC^R` (`\eqref{CFLCProunds_allocation}`–
`\eqref{CFLCProunds_binarias}`) with fill-round indicators `u : J → Fin (Fintype.card J) → ℝ`. -/
def IsCFLCPCCRRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ j, IsBinaryVec (u j)) ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
    (∀ i, ∑ j, x i j = 1) ∧ (∀ i j, x i j ≤ y j) ∧ (∀ j, ∑ r, u j r ≤ y j) ∧
    (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧ (∀ r : Fin (Fintype.card J),
      0 < r.1 → ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
    (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
    (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r, u j r' +
      (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
    ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')

lemma isCFLCPCCRRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) :
    IsCFLCPCCRRelaxedFeasible c pref y u x = (IsBinaryVec y ∧ (∀ j, IsBinaryVec (u j)) ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ i j, x i j ≤ y j) ∧
      (∀ j, ∑ r, u j r ≤ y j) ∧ (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧
      (∀ r : Fin (Fintype.card J), 0 < r.1 →
        ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
      ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j')) := by rfl

@[simp, grind =]
lemma isCFLCPCCRRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} :
    IsCFLCPCCRRelaxedFeasible c pref y u x ↔ IsBinaryVec y ∧ (∀ j, IsBinaryVec (u j)) ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ i j, x i j ≤ y j) ∧
      (∀ j, ∑ r, u j r ≤ y j) ∧ (∀ r : Fin (Fintype.card J), r.1 = 0 → ∑ j, u j r ≤ 1) ∧
      (∀ r : Fin (Fintype.card J), 0 < r.1 →
        ∑ j, u j r ≤ ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + ∑ r, u j r) ∧
      (∀ j, (c j : ℝ) * ∑ r, u j r ≤ ∑ i, x i j) ∧ (∀ i j r, x i j + ∑ r' ∈ Finset.Iio r,
        u j r' + (let _ := pref i; ∑ j' with j' < j, u j' r) ≤ 1 + y j) ∧
      ∀ i j, y j - ∑ r, u j r ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j') := Iff.rfl

/-- Full binary feasibility for `(CFLCP)_CC^R` (`\eqref{CFLCProunds_allocation}`–
`\eqref{CFLCProunds_binarias}`). -/
def IsCFLCPCCRFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCCRRelaxedFeasible c pref y u x

lemma isCFLCPCCRFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (u : J → Fin (Fintype.card J) → ℝ) (x : I → J → ℝ) :
    IsCFLCPCCRFeasible c pref y u x =
      ((∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCCRRelaxedFeasible c pref y u x) := by rfl

@[simp, grind =]
lemma isCFLCPCCRFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ} :
    IsCFLCPCCRFeasible c pref y u x ↔
      (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCCRRelaxedFeasible c pref y u x := Iff.rfl

/-- Every feasible solution to `(CFLCP)_CC^R` satisfies `IsBinaryLocAlloc`. -/
theorem IsCFLCPCCRFeasible.isBinaryLocAlloc {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPCCRFeasible c pref y u x) : IsBinaryLocAlloc c y x := by
  obtain ⟨hxbin, hy, -, hx01, hrow, hopen, huseab, -, -, hcap0, -, -, -⟩ :=
    isCFLCPCCRFeasible_iff.mp h
  refine isBinaryLocAlloc_iff.mpr ⟨hy, hxbin, hrow, fun j ↦ ?_, hopen⟩
  rcases hy j with hy0 | hy1
  · rw [Finset.sum_eq_zero fun i _ ↦ le_antisymm ((hopen i j).trans hy0.le) (hx01 i j).1,
      hy0, mul_zero]
  · have := (huseab j).trans hy1.le; have := hcap0 j; rw [hy1, mul_one] at *; linarith

/-- Forward soundness of `(CFLCP)_CC^R` (for all `c : J → ℕ`): every feasible `(y, u, x)` yields a
cyclic-coalition stable allocation `(y, x)`. -/
theorem IsCFLCPCCRFeasible.isCyclicCoalitionStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPCCRFeasible c pref y u x) : IsCyclicCoalitionStableSol c pref y x := by
  classical
  have hloc := h.isBinaryLocAlloc
  obtain ⟨assign, ⟨hassign, hfeas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hloc
  obtain ⟨-, hy, hu, -, -, -, huseab, hur0, hurs, hcap0, hcap1, hprefFull, hprefEmpty⟩ :=
    isCFLCPCCRFeasible_iff.mp h
  have hcol := colSum_assignIndicator hassign
  have hnobc (i : I) : ¬ IsBlockingCustomer c pref (fun j ↦ y j = 1) assign i := fun hbc ↦ by
    obtain ⟨j', hlt, hyj', hcard⟩ := isBlockingCustomer_iff.mp hbc
    have hu0 : ∑ r, u j' r = 0 := (sum_binary_eq_zero_or_one Finset.univ (fun r _ ↦ hu j' r)
      ((huseab j').trans hyj'.le)).resolve_right fun h1 ↦ by
      have hc1 := hcap1 j'; rw [h1, mul_one, hcol j'] at hc1
      linarith [(Nat.cast_lt (α := ℝ)).mpr hcard]
    have hsum0 : (let _ := pref i; ∑ j'' with j'' ≤ j', x i j'') = 0 := by
      let _ := pref i; rw [← hassign]; exact Finset.sum_eq_zero fun j'' hj'' ↦
        assignIndicator_apply_ne (ne_of_lt ((Finset.mem_filter.mp hj'').2.trans_lt hlt)).symm
    linarith [hprefEmpty i j']
  refine isCyclicCoalitionStableSol_iff.mpr ⟨assign, hassign, hloc,
    cyclicCoalitionStable_of_no_perm (isCustomerStable_iff.mpr ⟨hfeas, hnobc⟩) fun S hS γ hγ ↦
      round_prefFull_contra hu (sum_u_le_one hur0 hurs) hprefFull (S.image assign)
        (hS.image assign) (fun j hj ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have hk := hγ (γ.symm ⟨i, hi⟩); rw [γ.apply_symm_apply] at hk
          have hyj := (isFeasibleAlloc_iff.mp hfeas).1 i
          have hge_c : c (assign i) ≤
              (Finset.univ.filter fun i' : I ↦ assign i' = assign i).card :=
            by_contra fun hlt_c ↦ hnobc (γ.symm ⟨i, hi⟩).1
              (isBlockingCustomer_iff.mpr ⟨assign i, hk, hyj, not_le.mp hlt_c⟩)
          have h0 := hcap0 (assign i); rw [hyj, mul_one] at h0
          linarith [(huseab (assign i)).trans hyj.le, hcol (assign i) ▸ Nat.cast_le.mpr hge_c])
        fun j hj ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨i, assign (γ ⟨i, hi⟩).1, Finset.mem_image_of_mem assign (γ ⟨i, hi⟩).2,
            by rw [← hassign, assignIndicator_apply_self], (isFeasibleAlloc_iff.mp hfeas).1 i,
            hγ ⟨i, hi⟩⟩⟩

/-- Unconditional completeness of `(CFLCP)_CC^R` (for all `c : J → ℕ`, including zero-capacity
facilities): every cyclic-coalition stable location-allocation `(y, x)` admits fill-round
indicators `u` making `(y, u, x)` feasible for `(CFLCP)_CC^R`. -/
theorem exists_isCFLCPCCRFeasible_of_isCyclicCoalitionStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ}
    (h : IsCyclicCoalitionStableSol c pref y x) :
    ∃ u : J → Fin (Fintype.card J) → ℝ, IsCFLCPCCRFeasible c pref y u x := by
  classical
  obtain ⟨assign, hassign, hloc, hcyc⟩ := isCyclicCoalitionStableSol_iff.mp h
  obtain ⟨hy, hxbin, hrow, -, hopen⟩ := isBinaryLocAlloc_iff.mp hloc
  have hfeas : IsFeasibleAlloc c (fun j ↦ y j = 1) assign := (isCustomerStable_iff.mp
    (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hcyc).1).1).1
  let J_full : Finset J := Finset.univ.filter fun j ↦
    y j = 1 ∧ (Finset.univ.filter fun i : I ↦ assign i = j).card = c j
  let D : Digraph J_full := ⟨fun j₁ j₂ ↦ ∃ i : I, assign i = j₂.1 ∧ (pref i).lt j₁.1 j₂.1⟩
  have hD_acyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]; rintro ⟨v₀, cwalk, hcycle⟩
    let L : List J_full := cwalk.vertices.tail
    have hL_nodup : L.Nodup := (TauCeti.ArrowWalk.isCycle_def cwalk).mp hcycle |>.2
    have hveq : cwalk.vertices = v₀ :: L := by
      have hv := cwalk.vertices_eq_cons_map_target_arrows; rwa [cwalk.map_target_arrows] at hv
    have hL_pos : 0 < L.length := by
      have h1 := (TauCeti.ArrowWalk.isCycle_def cwalk).mp hcycle |>.1
      rw [← cwalk.length_arrows] at h1; dsimp [L]
      rw [cwalk.vertices_eq_cons_map_target_arrows, List.tail_cons, List.length_map]; exact h1
    have hchain := (List.isChain_iff_getElem).mp (hveq ▸ Digraph.isChain_vertices cwalk)
    have hL_last : L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos) = v₀ := by
      have hne := List.ne_nil_of_length_pos hL_pos; have hg := cwalk.vertices_getLast?
      rw [hveq, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
        Option.some.injEq] at hg; rwa [← List.getLast_eq_getElem]
    let next : Equiv.Perm (Fin L.length) :=
      ⟨fun t ↦ ⟨if t.1 + 1 < L.length then t.1 + 1 else 0, by split_ifs <;> omega⟩,
       fun t ↦ ⟨if t.1 = 0 then L.length - 1 else t.1 - 1, by split_ifs <;> omega⟩,
       fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega),
       fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega)⟩
    have hL_adj (t : Fin L.length) : D.Adj L[t.1] L[(next t).1] := by
      by_cases hlt : t.1 + 1 < L.length
      · exact (congrArg (fun k : Fin L.length ↦ D.Adj L[t.1] L[k.1])
          (Fin.ext (by simp [next, hlt]) : next t = ⟨t.1 + 1, hlt⟩)).mpr
          (hchain (t.1 + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hlt))
      · have h1 : t.1 = L.length - 1 := by have := t.2; omega
        have h2 : (next t).1 = 0 := by simp [next, hlt]
        simpa [h1, h2, hL_last] using hchain 0 (by simp [hL_pos])
    choose f hf_assign hf_lt using hL_adj
    let v : Fin L.length → J_full := fun t ↦ L[t.1]
    have hf_assign' (t : Fin L.length) : assign (f t) = (v (next t)).1 := hf_assign t
    have hf_lt' (t : Fin L.length) : (pref (f t)).lt (v t).1 (v (next t)).1 := hf_lt t
    have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
      have ha := (hf_assign t₁).symm.trans ((congrArg assign heq).trans (hf_assign t₂))
      simpa using congrArg next.symm (Fin.ext
        ((List.Nodup.getElem_inj_iff hL_nodup).mp (Subtype.ext ha)))
    by_cases hlen3 : L.length < 3
    · rcases (by omega : L.length = 1 ∨ L.length = 2) with h1 | h2
      · let t₀ : Fin L.length := ⟨0, hL_pos⟩
        have hnt : next t₀ = t₀ := Fin.ext (by dsimp only [next, t₀]; simp [h1])
        have hlt := hf_lt' t₀; rw [hnt] at hlt
        exact @lt_irrefl J (pref (f t₀)).toPreorder _ hlt
      · let t₀ : Fin L.length := ⟨0, hL_pos⟩
        let t₁ : Fin L.length := ⟨1, by omega⟩
        have hnt₀ : next t₀ = t₁ := Fin.ext (by dsimp only [next, t₀, t₁]; simp [h2])
        have hnt₁ : next t₁ = t₀ := Fin.ext (by dsimp only [next, t₀, t₁]; simp [h2])
        have hne_v : (v t₀).1 ≠ (v t₁).1 := fun heq ↦ by
          have := (List.Nodup.getElem_inj_iff hL_nodup).mp (Subtype.ext heq)
          dsimp only [t₀, t₁] at this; omega
        refine (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hcyc).1).2
          (f t₀) (f t₁) (isBlockingPair_iff.mpr ⟨?_, ?_, ?_⟩)
        · rw [hf_assign' t₀, hf_assign' t₁, hnt₀, hnt₁]; exact hne_v.symm
        · have hlt := hf_lt' t₀; rw [hnt₀] at hlt
          rw [hf_assign' t₁, hf_assign' t₀, hnt₀, hnt₁]; exact hlt
        · have hlt := hf_lt' t₁; rw [hnt₁] at hlt
          rw [hf_assign' t₀, hf_assign' t₁, hnt₀, hnt₁]; exact hlt
    · let S : Finset I := Finset.univ.image f
      let e : Fin L.length ≃ S := Equiv.ofBijective
        (fun t ↦ ⟨f t, Finset.mem_image_of_mem f (Finset.mem_univ t)⟩)
        ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨_, hi⟩ ↦ by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hi; exact ⟨t, rfl⟩⟩
      have he_val (x : Fin L.length) : (e x).1 = f x := rfl
      have hScard : 3 ≤ S.card := by
        simp only [S, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        omega
      refine (isCyclicCoalitionStable_iff.mp hcyc).2 S
        (isBlockingSet_iff.mpr ⟨hScard, e.symm.trans (next.symm.trans e), fun i ↦ ?_⟩)
      obtain ⟨t, rfl⟩ := e.surjective i
      have heq : (e.symm.trans (next.symm.trans e)) (e t) = e (next.symm t) := by simp
      change (pref (e t).1).lt (assign ((e.symm.trans (next.symm.trans e)) (e t)).1)
        (assign (e t).1)
      rw [heq, he_val, he_val, hf_assign' (next.symm t), hf_assign' t, next.apply_symm_apply]
      exact hf_lt' t
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD_acyc
  have hcol := colSum_assignIndicator hassign
  obtain ⟨hrel, huseab⟩ := roundIndicator_roundPrefRelaxed true c pref J_full σ hxbin hy
    (fun i ↦ by simpa using hrow i) hopen (fun j hj ↦ (Finset.mem_filter.mp hj).2.1)
    (fun j hy1 ↦ by rw [hcol j, Nat.cast_inj]; simp [J_full, hy1])
    (fun j _ ↦ by rw [hcol j]; exact Nat.cast_le.mpr ((isFeasibleAlloc_iff.mp hfeas).2 j))
    (fun i j _ j' _ _ hlt_j ↦ hσ ⟨i, by
      by_contra hne; linarith [hassign ▸ assignIndicator_apply_ne (R := ℝ) hne], hlt_j⟩)
    fun i j hy1 hj ↦ by
      have hlt_c := Nat.lt_of_le_of_ne ((isFeasibleAlloc_iff.mp hfeas).2 j)
        fun heq ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, heq⟩)
      have hle_pref : (pref i).le (assign i) j := by_contra fun hnot ↦ (isCustomerStable_iff.mp
        (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hcyc).1).1).2 i
        (isBlockingCustomer_iff.mpr ⟨j, @lt_of_not_ge J (pref i) _ _ hnot, hy1, hlt_c⟩)
      let _ := pref i; exact (by rw [← hassign, assignIndicator_apply_self] :
        (1 : ℝ) = x i (assign i)).trans_le (Finset.single_le_sum (fun j' _ ↦ (hxbin i j').nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_pref⟩))
  obtain ⟨h01, hrow', hopen', hc0, hc1, hpf, hpe⟩ := roundPrefRelaxed_iff.mp hrel
  exact ⟨roundIndicator J_full σ, hxbin, hy, roundIndicator_binary J_full σ, h01,
    fun i ↦ by simpa using hrow' i, hopen', huseab, roundIndicator_r0 J_full σ,
    roundIndicator_rs J_full σ, hc0, hc1, hpf, hpe⟩

/-- Exact unconditional equivalence between `(CFLCP)_CC^R` feasibility and cyclic-coalition
stability for all `c : J → ℕ`. -/
theorem exists_isCFLCPCCRFeasible_iff_isCyclicCoalitionStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    (∃ u : J → Fin (Fintype.card J) → ℝ, IsCFLCPCCRFeasible c pref y u x) ↔
      IsCyclicCoalitionStableSol c pref y x :=
  ⟨fun ⟨_, hu⟩ ↦ hu.isCyclicCoalitionStableSol,
    exists_isCFLCPCCRFeasible_of_isCyclicCoalitionStableSol⟩

/-- **Proposition 6:** For fixed binary `(y, u)` admitting a relaxed feasible allocation, the
`x`-relaxation of `(CFLCP)_CC^R` attains its minimum over `cflcpObj f g y` at a binary
allocation `x` satisfying `IsCFLCPCCRFeasible c pref y u x`. -/
theorem isCFLCPCCR_x_relaxation_integral {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ}
    (hy : IsBinaryVec y) (hu : ∀ j, IsBinaryVec (u j))
    (hne : ∃ x₀ : I → J → ℝ, IsCFLCPCCRRelaxedFeasible c pref y u x₀)
    (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ, IsCFLCPCCRFeasible c pref y u x ∧
        ∀ x' : I → J → ℝ, IsCFLCPCCRRelaxedFeasible c pref y u x' →
          cflcpObj f g y x ≤ cflcpObj f g y x' := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨-, -, -, -, -, hu_open, hu_r0, hu_rs, -, -, -, -⟩ :=
    isCFLCPCCRRelaxedFeasible_iff.mp hx₀
  let toRPR (w) (hw : IsCFLCPCCRRelaxedFeasible c pref y u w) :
      RoundPrefRelaxed true c pref y u w := by
    obtain ⟨-, -, h01, hrow, hopen, -, -, -, hc0, hc1, hpf, hpe⟩ :=
      isCFLCPCCRRelaxedFeasible_iff.mp hw
    exact roundPrefRelaxed_iff.mpr ⟨h01, fun i ↦ by simpa using hrow i, hopen, hc0, hc1, hpf, hpe⟩
  obtain ⟨x, hxbin, hrel, hx_min⟩ :=
    exists_binary_min_roundPref_box true c pref hy hu hu_open (sum_u_le_one hu_r0 hu_rs)
      ⟨x₀, toRPR x₀ hx₀⟩ g
  obtain ⟨h01, hrow, hopen, hc0, hc1, hpf, hpe⟩ := roundPrefRelaxed_iff.mp hrel
  refine ⟨x, isCFLCPCCRFeasible_iff.mpr ⟨hxbin, hy, hu, h01, fun i ↦ by simpa using hrow i,
    hopen, hu_open, hu_r0, hu_rs, hc0, hc1, hpf, hpe⟩, fun x' hx' ↦ ?_⟩
  have hmin := hx_min x' (toRPR x' hx'); rw [cflcpObj_def, cflcpObj_def]; linarith

/-- Corollary of Proposition 6: any relaxed feasible `(y, u, x')` of `(CFLCP)_CC^R` is dominated
in objective value by a binary feasible `(y, u, x)`. -/
theorem exists_isCFLCPCCRFeasible_le_of_relaxed {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {u : J → Fin (Fintype.card J) → ℝ} {x' : I → J → ℝ}
    (h : IsCFLCPCCRRelaxedFeasible c pref y u x') (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ,
      IsCFLCPCCRFeasible c pref y u x ∧ cflcpObj f g y x ≤ cflcpObj f g y x' :=
  let hrel := isCFLCPCCRRelaxedFeasible_iff.mp h
  let ⟨x, hx, hmin⟩ :=
    isCFLCPCCR_x_relaxation_integral (c := c) (pref := pref) hrel.1 hrel.2.1 ⟨x', h⟩ f g
  ⟨x, hx, hmin x' h⟩

end ModelCCR

/-! ### Example 2 plant-order realizations in `(CFLCP)_CC^R` and non-degenerate witnesses -/

section Example2CCR

/-- Open-plant vector `y = (1, 1, 1)` for Example 2. -/
def ex2Y : Fin 3 → ℝ := fun _ ↦ 1

lemma ex2Y_def : ex2Y = fun _ ↦ (1 : ℝ) := by rfl

@[simp, grind =]
lemma ex2Y_apply (j : Fin 3) : ex2Y j = 1 := by rfl

/-- Fill-round indicator matrix for plant order `P_1 = (1, 2, 3)` (`0`-indexed `0, 1`): plant `0`
fills in round `0`, plant `1` fills in round `1`, and plant `2` never fills. -/
def ex2U_P1 : Fin 3 → Fin (Fintype.card (Fin 3)) → ℝ :=
  fun j r ↦ (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
    j (r.cast (Fintype.card_fin 3))

lemma ex2U_P1_def : ex2U_P1 =
    fun j r ↦ (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
      j (r.cast (Fintype.card_fin 3)) := by rfl

@[simp, grind =]
lemma ex2U_P1_apply (j : Fin 3) (r : Fin (Fintype.card (Fin 3))) :
    ex2U_P1 j r = (![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
      j (r.cast (Fintype.card_fin 3)) := by rfl

/-- Fill-round indicator matrix for plant order `P_2 = (2, 1, 3)` (`0`-indexed `1, 0`): plant `1`
fills in round `0`, plant `0` fills in round `1`, and plant `2` never fills. -/
def ex2U_P2 : Fin 3 → Fin (Fintype.card (Fin 3)) → ℝ :=
  fun j r ↦ (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
    j (r.cast (Fintype.card_fin 3))

lemma ex2U_P2_def : ex2U_P2 =
    fun j r ↦ (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
      j (r.cast (Fintype.card_fin 3)) := by rfl

@[simp, grind =]
lemma ex2U_P2_apply (j : Fin 3) (r : Fin (Fintype.card (Fin 3))) :
    ex2U_P2 j r = (![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)
      j (r.cast (Fintype.card_fin 3)) := by rfl

private def prefLtFinset {J : Type*} [Fintype J] (o : LinearOrder J) (j : J) : Finset J :=
  let _ := o; Finset.univ.filter (· < j)

private def prefLeFinset {J : Type*} [Fintype J] (o : LinearOrder J) (j : J) : Finset J :=
  let _ := o; Finset.univ.filter (· ≤ j)

private lemma sum_pref_lt_eq {J : Type*} [Fintype J] (o : LinearOrder J) (j : J) (f : J → ℝ) :
    (let _ := o; ∑ j' with j' < j, f j') = ∑ j' ∈ prefLtFinset o j, f j' := rfl

private lemma sum_pref_le_eq {J : Type*} [Fintype J] (o : LinearOrder J) (j : J) (f : J → ℝ) :
    (let _ := o; ∑ j' with j' ≤ j, f j') = ∑ j' ∈ prefLeFinset o j, f j' := rfl

private lemma mem_prefLtFinset {J : Type*} [Fintype J] (o : LinearOrder J) (j j' : J) :
    j' ∈ prefLtFinset o j ↔ o.lt j' j := by
  let _ := o
  change j' ∈ Finset.univ.filter (· < j) ↔ j' < j
  simp

private lemma mem_prefLeFinset {J : Type*} [Fintype J] (o : LinearOrder J) (j j' : J) :
    j' ∈ prefLeFinset o j ↔ o.le j' j := by
  let _ := o
  change j' ∈ Finset.univ.filter (· ≤ j) ↔ j' ≤ j
  simp

private lemma sum_fin_card3 (f : Fin (Fintype.card (Fin 3)) → ℝ) :
    ∑ r, f r = f 0 + f 1 + f 2 := by
  rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _
    (fun r ↦ f (r.cast (Fintype.card_fin 3).symm)) (fun r ↦ by simp), Fin.sum_univ_three]
  rfl

private lemma ex2_isCFLCPCCRFeasible_of_decide
    (u : Fin 3 → Fin (Fintype.card (Fin 3)) → ℝ) (uB : Fin 3 → Fin 3 → Bool)
    (hu_eq : ∀ j r, u j r = if uB j (r.cast (Fintype.card_fin 3)) then 1 else 0)
    (hu_r0 : (Finset.univ.filter fun j : Fin 3 ↦ uB j 0 = true).card ≤ 1)
    (hu_r1 : (Finset.univ.filter fun j : Fin 3 ↦ uB j 1 = true).card ≤
      (Finset.univ.filter fun j : Fin 3 ↦ uB j 0 = true).card)
    (hu_r2 : (Finset.univ.filter fun j : Fin 3 ↦ uB j 2 = true).card ≤
      (Finset.univ.filter fun j : Fin 3 ↦ uB j 1 = true).card)
    (hu_row : ∀ j : Fin 3, (Finset.univ.filter fun r : Fin 3 ↦ uB j r = true).card ≤ 1)
    (assign : Fin 8 → Fin 3)
    (hcap0 : ∀ j : Fin 3, (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card ≤
      2 + (Finset.univ.filter fun r : Fin 3 ↦ uB j r = true).card)
    (hcap1 : ∀ j : Fin 3, 3 * (Finset.univ.filter fun r : Fin 3 ↦ uB j r = true).card ≤
      (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card)
    (hpf : ∀ (i : Fin 8) (j r : Fin 3),
      ¬ (assign i = j ∧ (∃ r' : Fin 3, r' < r ∧ uB j r' = true) ∧
        (∃ j' : Fin 3, ex2Rank i j' < ex2Rank i j ∧ uB j' r = true)))
    (hpe : ∀ (i : Fin 8) (j : Fin 3),
      (∀ r : Fin 3, uB j r = false) → ex2Rank i (assign i) ≤ ex2Rank i j) :
    IsCFLCPCCRFeasible ex2Cap ex2Pref ex2Y u (assignIndicator (R := ℝ) assign) := by
  have hxbin : ∀ i, IsBinaryVec (assignIndicator (R := ℝ) assign i) := fun i j ↦ by
    rw [assignIndicator_apply]; split_ifs; exacts [isBinary_one, isBinary_zero]
  have hu_bin : ∀ j, IsBinaryVec (u j) := fun j r ↦ by
    rw [hu_eq]; split_ifs; exacts [isBinary_one, isBinary_zero]
  have hsum_u (j : Fin 3) :
      ∑ r, u j r = ((Finset.univ.filter fun r : Fin 3 ↦ uB j r = true).card : ℝ) := by
    rw [Fintype.sum_equiv (finCongr (Fintype.card_fin 3)) _
      (fun r ↦ if uB j r = true then (1 : ℝ) else 0) (fun r ↦ by simp [hu_eq]),
      Finset.sum_boole]
  have hsum_ur (r : Fin (Fintype.card (Fin 3))) : ∑ j, u j r =
      ((Finset.univ.filter fun j : Fin 3 ↦
        uB j (r.cast (Fintype.card_fin 3)) = true).card : ℝ) := by
    simp only [hu_eq, Finset.sum_boole]
  have hur0 : ∀ r : Fin (Fintype.card (Fin 3)), r.1 = 0 → ∑ j, u j r ≤ 1 := fun r hr0 ↦ by
    rw [hsum_ur, show r.cast (Fintype.card_fin 3) = (0 : Fin 3) from Fin.ext hr0]
    exact_mod_cast hu_r0
  have hurs : ∀ r : Fin (Fintype.card (Fin 3)), 0 < r.1 → ∑ j, u j r ≤
      ∑ j, u j ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ := fun r hr0 ↦ by
    fin_cases r
    · exact absurd hr0 (by decide)
    · rw [hsum_ur, hsum_ur]; exact_mod_cast hu_r1
    · rw [hsum_ur, hsum_ur]; exact_mod_cast hu_r2
  have hur_le : ∀ r, ∑ j, u j r ≤ 1 := sum_u_le_one hur0 hurs
  refine isCFLCPCCRFeasible_iff.mpr ⟨hxbin, fun _ ↦ isBinary_one, hu_bin,
    fun i j ↦ ⟨(hxbin i j).nonneg, (hxbin i j).le_one⟩, rowSum_assignIndicator assign,
    fun i j ↦ (hxbin i j).le_one, fun j ↦ by rw [hsum_u, ex2Y_apply]; exact_mod_cast hu_row j,
    hur0, hurs, fun j ↦ ?_, fun j ↦ ?_, fun i j r ↦ ?_, fun i j ↦ ?_⟩
  · rw [colSum_assignIndicator rfl j, hsum_u, ex2Cap_apply, ex2Y_apply]
    have hc : ((Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card : ℝ) ≤
        2 + ((Finset.univ.filter fun r : Fin 3 ↦ uB j r = true).card : ℝ) := by
      exact_mod_cast hcap0 j
    norm_num; linarith
  · rw [colSum_assignIndicator rfl j, hsum_u, ex2Cap_apply]
    exact_mod_cast hcap1 j
  · rw [sum_pref_lt_eq]
    by_contra hgt; push Not at hgt; rw [ex2Y_apply] at hgt
    have hsr : ∑ r' ∈ Finset.Iio r, u j r' ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ (hu_bin j _).nonneg).trans (by rw [hsum_u]; exact_mod_cast hu_row j)
    have hsj : ∑ j' ∈ prefLtFinset (ex2Pref i) j, u j' r ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ (hu_bin _ r).nonneg).trans (hur_le r)
    have hx1 : assignIndicator (R := ℝ) assign i j = 1 :=
      (hxbin i j).resolve_left (ne_of_gt (by linarith))
    have hai : assign i = j := by_contra fun hne ↦ by
      have : assignIndicator (R := ℝ) assign i j = 0 := assignIndicator_apply_ne hne; linarith
    obtain ⟨r', hr', hr'nz⟩ : ∃ r' ∈ Finset.Iio r, u j r' ≠ 0 := by_contra fun h ↦ by
      push Not at h; linarith [Finset.sum_eq_zero h]
    obtain ⟨j', hj', hj'nz⟩ :
        ∃ j' ∈ prefLtFinset (ex2Pref i) j, u j' r ≠ 0 := by_contra fun h ↦ by
      push Not at h; linarith [Finset.sum_eq_zero h]
    have huBr' : uB j (r'.cast (Fintype.card_fin 3)) = true := by
      by_contra hfalse; apply hr'nz; simp [hu_eq, hfalse]
    have huBj' : uB j' (r.cast (Fintype.card_fin 3)) = true := by
      by_contra hfalse; apply hj'nz; simp [hu_eq, hfalse]
    exact hpf i j (r.cast (Fintype.card_fin 3)) ⟨hai, ⟨r'.cast (Fintype.card_fin 3),
      Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hr')), huBr'⟩,
      ⟨j', (ex2Pref_lt_iff i j' j).mp ((mem_prefLtFinset (ex2Pref i) j j').mp hj'), huBj'⟩⟩
  · rw [ex2Y_apply, sum_pref_le_eq]
    by_cases hex : ∃ r : Fin 3, uB j r = true
    · obtain ⟨r, hr⟩ := hex
      have hge1 : 1 ≤ ∑ r', u j r' := by
        rw [hsum_u]; exact_mod_cast Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hr⟩⟩
      have hnn : 0 ≤ ∑ j' ∈ prefLeFinset (ex2Pref i) j, assignIndicator (R := ℝ) assign i j' :=
        Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg
      linarith
    · push Not at hex
      have hfalse : ∀ r : Fin 3, uB j r = false := fun r ↦ Bool.eq_false_iff.mpr (hex r)
      have hu0 : ∑ r, u j r = 0 := by
        rw [hsum_u, Finset.filter_eq_empty_iff.mpr fun r _ ↦ hex r, Finset.card_empty,
          Nat.cast_zero]
      have hle_pref : (ex2Pref i).le (assign i) j := (ex2Pref_le_iff i (assign i) j).mpr
        (hpe i j hfalse)
      have hle1 : 1 ≤ ∑ j' ∈ prefLeFinset (ex2Pref i) j, assignIndicator (R := ℝ) assign i j' :=
        (assignIndicator_apply_self assign i).symm.trans_le
          (Finset.single_le_sum (fun j' _ ↦ (hxbin i j').nonneg)
            ((mem_prefLeFinset (ex2Pref i) j (assign i)).mpr hle_pref))
      linarith

/-- In Example 2, the first 5 allocations in Table 4 (`ex2Table4List.take 5`, allocations 1–5) are
all feasible for `(CFLCP)_CC^R` under plant order `P_1 = (1, 2, 3)` (`ex2U_P1`). -/
theorem ex2_plantOrder_P1_feasible_rows :
    ∀ assign ∈ ex2Table4List.take 5,
      IsCFLCPCCRFeasible ex2Cap ex2Pref ex2Y ex2U_P1 (assignIndicator (R := ℝ) assign) := by
  let uB : Fin 3 → Fin 3 → Bool :=
    ![![true, false, false], ![false, true, false], ![false, false, false]]
  have hu : ∀ j r, ex2U_P1 j r = if uB j (r.cast (Fintype.card_fin 3)) then 1 else 0 := by
    intro j r; fin_cases j <;> fin_cases r <;> rfl
  intro assign hmem
  rw [ex2Table4List_def] at hmem
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
    exact ex2_isCFLCPCCRFeasible_of_decide ex2U_P1 uB hu (by decide) (by decide) (by decide)
      (by decide) _ (by decide) (by decide)
      (fun i j r ↦ by simp only [ex2Rank_apply]; revert i j r; decide)
      (fun i j ↦ by simp only [ex2Rank_apply]; revert i j; decide)

/-- In Example 2, allocations 1, 2, 6, and 10 in Table 4 (0-indexed rows `0, 1, 5, 9`) are feasible
for `(CFLCP)_CC^R` under plant order `P_2 = (2, 1, 3)` (`ex2U_P2`). -/
theorem ex2_plantOrder_P2_feasible_rows :
    ∀ assign ∈ ([ex2Table4List[0]'(by rw [ex2Table4List_def]; decide),
        ex2Table4List[1]'(by rw [ex2Table4List_def]; decide),
        ex2Table4List[5]'(by rw [ex2Table4List_def]; decide),
        ex2Table4List[9]'(by rw [ex2Table4List_def]; decide)] : List (Fin 8 → Fin 3)),
      IsCFLCPCCRFeasible ex2Cap ex2Pref ex2Y ex2U_P2 (assignIndicator (R := ℝ) assign) := by
  let uB : Fin 3 → Fin 3 → Bool :=
    ![![false, true, false], ![true, false, false], ![false, false, false]]
  have hu : ∀ j r, ex2U_P2 j r = if uB j (r.cast (Fintype.card_fin 3)) then 1 else 0 := by
    intro j r; fin_cases j <;> fin_cases r <;> rfl
  intro assign hmem
  simp only [ex2Table4List_def, List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;>
    exact ex2_isCFLCPCCRFeasible_of_decide ex2U_P2 uB hu (by decide) (by decide) (by decide)
      (by decide) _ (by decide) (by decide)
      (fun i j r ↦ by simp only [ex2Rank_apply]; revert i j r; decide)
      (fun i j ↦ by simp only [ex2Rank_apply]; revert i j; decide)

/-- In Example 2, no allocation is feasible for `(CFLCP)_CC^R` when plant `2` (Plant 3) fills
first in round `0` (`u 2 0 = 1`, corresponding to plant order `P_3 = (3, 1, 2)`). -/
theorem ex2_plantOrder_P3_infeasible {u : Fin 3 → Fin (Fintype.card (Fin 3)) → ℝ}
    (hu20 : u 2 0 = 1) :
    ∀ x : Fin 8 → Fin 3 → ℝ, ¬ IsCFLCPCCRFeasible ex2Cap ex2Pref ex2Y u x := by
  intro x h
  obtain ⟨-, -, hu, hx01, hrow, -, huseab, hur0, hurs, hcap0, hcap1, hprefFull, hprefEmpty⟩ :=
    isCFLCPCCRFeasible_iff.mp h
  have hu2_sum : ∑ r, u 2 r = 1 := le_antisymm (by simpa using huseab 2)
    (hu20 ▸ Finset.single_le_sum (fun r _ ↦ (hu 2 r).nonneg) (Finset.mem_univ 0))
  have hu21 : u 2 1 = 0 := by
    have hs := hu2_sum; rw [sum_fin_card3] at hs
    linarith [(hu 2 1).nonneg, (hu 2 2).nonneg]
  have hx2_ge : 3 ≤ ∑ i, x i 2 := by
    have hc := hcap1 2; rw [ex2Cap_apply, hu2_sum] at hc; norm_num at hc; exact hc
  have hu0_ne0 : ∑ r, u 0 r ≠ 0 := fun hu0_0 ↦ by
    have hx_fav : ∀ i : Fin 8, (∀ j' : Fin 3, ex2Rank i j' ≤ ex2Rank i 0 → j' = 0) →
        1 ≤ x i 0 := fun i huniq ↦ by
      have hpe := hprefEmpty i 0; rw [ex2Y_apply, hu0_0, sub_zero, sum_pref_le_eq] at hpe
      have hsq : ∑ j' ∈ prefLeFinset (ex2Pref i) 0, x i j' = x i 0 :=
        Finset.sum_eq_single 0
          (fun j' hj' hne ↦ absurd (huniq j' ((ex2Pref_le_iff i j' 0).mp
            ((mem_prefLeFinset (ex2Pref i) 0 j').mp hj'))) hne)
          fun hm ↦ absurd ((mem_prefLeFinset (ex2Pref i) 0 0).mpr
            (@le_rfl (Fin 3) (ex2Pref i).toPreorder 0)) hm
      rwa [hsq] at hpe
    have h0 := hx_fav 0 (by simp only [ex2Rank_apply]; decide)
    have h5 := hx_fav 5 (by simp only [ex2Rank_apply]; decide)
    have h6 := hx_fav 6 (by simp only [ex2Rank_apply]; decide)
    have h7 := hx_fav 7 (by simp only [ex2Rank_apply]; decide)
    have hc0 := hcap0 0; rw [ex2Cap_apply, ex2Y_apply, hu0_0, Fin.sum_univ_eight] at hc0
    norm_num at hc0
    linarith [(hx01 1 0).1, (hx01 2 0).1, (hx01 3 0).1, (hx01 4 0).1]
  have hu0_sum1 : ∑ r, u 0 r = 1 := (sum_binary_eq_zero_or_one Finset.univ
    (fun r _ ↦ hu 0 r) (by simpa using huseab 0)).resolve_left hu0_ne0
  have hu1_sum0 : ∑ r, u 1 r = 0 := by_contra fun hu1_ne0 ↦ by
    have hu1_sum1 : ∑ r, u 1 r = 1 := (sum_binary_eq_zero_or_one Finset.univ
      (fun r _ ↦ hu 1 r) (by simpa using huseab 1)).resolve_left hu1_ne0
    have hc0 := hcap1 0; rw [ex2Cap_apply, hu0_sum1] at hc0; norm_num at hc0
    have hc1 := hcap1 1; rw [ex2Cap_apply, hu1_sum1] at hc1; norm_num at hc1
    have htot : ∑ j : Fin 3, ∑ i : Fin 8, x i j = 8 := by
      rw [Finset.sum_comm]; simp [hrow]
    rw [Fin.sum_univ_three] at htot; linarith
  have hu10 : u 1 0 = 0 := by
    have hs := hu1_sum0; rw [sum_fin_card3] at hs
    linarith [(hu 1 0).nonneg, (hu 1 1).nonneg, (hu 1 2).nonneg]
  have hu11 : u 1 1 = 0 := by
    have hs := hu1_sum0; rw [sum_fin_card3] at hs
    linarith [(hu 1 0).nonneg, (hu 1 1).nonneg, (hu 1 2).nonneg]
  have hu00 : u 0 0 = 0 := by
    have hr0 := hur0 0 rfl; rw [Fin.sum_univ_three] at hr0; linarith [(hu 0 0).nonneg]
  have hu01 : u 0 1 = 1 := (hu 0 1).resolve_left fun hu01_0 ↦ by
    have hrs := hurs 2 (by decide)
    have hidx : (⟨(2 : Fin (Fintype.card (Fin 3))).1 - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (2 : Fin (Fintype.card (Fin 3))).2⟩ :
        Fin (Fintype.card (Fin 3))) = 1 := Fin.ext rfl
    rw [hidx] at hrs
    have hr1 : ∑ j, u j 1 = 0 := by rw [Fin.sum_univ_three, hu01_0, hu11, hu21]; norm_num
    rw [hr1, Fin.sum_univ_three] at hrs
    have hu02 : u 0 2 = 0 := by linarith [(hu 0 2).nonneg, (hu 1 2).nonneg, (hu 2 2).nonneg]
    have hs := hu0_sum1; rw [sum_fin_card3, hu00, hu01_0, hu02] at hs; norm_num at hs
  have hx2_zero : ∀ i : Fin 8, ex2Rank i 0 < ex2Rank i 2 → x i 2 = 0 := fun i hlt ↦ by
    have hpf := hprefFull i 2 1; rw [ex2Y_apply, sum_pref_lt_eq] at hpf
    have hle_r : 1 ≤ ∑ r' ∈ Finset.Iio (1 : Fin (Fintype.card (Fin 3))), u 2 r' :=
      hu20 ▸ Finset.single_le_sum (fun r' _ ↦ (hu 2 r').nonneg) (Finset.mem_Iio.mpr (by decide))
    have hle_j : 1 ≤ ∑ j' ∈ prefLtFinset (ex2Pref i) 2, u j' 1 :=
      hu01 ▸ Finset.single_le_sum (fun j' _ ↦ (hu j' 1).nonneg)
        ((mem_prefLtFinset (ex2Pref i) 2 0).mpr ((ex2Pref_lt_iff i 0 2).mpr hlt))
    linarith [(hx01 i 2).1]
  have h0 := hx2_zero 0 (by simp only [ex2Rank_apply]; decide)
  have h1 := hx2_zero 1 (by simp only [ex2Rank_apply]; decide)
  have h4 := hx2_zero 4 (by simp only [ex2Rank_apply]; decide)
  have h5 := hx2_zero 5 (by simp only [ex2Rank_apply]; decide)
  have h6 := hx2_zero 6 (by simp only [ex2Rank_apply]; decide)
  have h7 := hx2_zero 7 (by simp only [ex2Rank_apply]; decide)
  rw [Fin.sum_univ_eight] at hx2_ge
  linarith [(hx01 2 2).2, (hx01 3 2).2]

/-- Explicit non-degenerate witness showing `IsCFLCPCCFeasible` is inhabited on Example 2 (row 0 of
Table 4, `![0, 1, 2, 1, 1, 0, 0, 2]`). -/
theorem cflcpCC_nondegenerate_witness :
    ∃ (u : Fin 3 → Fin (Fintype.card (Fin 8)) → ℝ)
      (x3 : Fin 8 → Fin 3 → Fin (Fintype.card (Fin 8)) → ℝ),
      IsCFLCPCCFeasible ex2Cap ex2Pref ex2Y u x3 ∧
        ∀ i j, ∑ r, x3 i j r =
          assignIndicator (R := ℝ) (![0, 1, 2, 1, 1, 0, 0, 2] : Fin 8 → Fin 3) i j := by
  let assign : Fin 8 → Fin 3 := ![0, 1, 2, 1, 1, 0, 0, 2]
  have hstab : IsCyclicCoalitionStable ex2Cap ex2Pref ex2Open assign :=
    (ex2_isCyclicCoalitionStable_iff_mem_table4 assign).mpr
      (by rw [ex2Table4List_def]; simp [assign])
  have hfeas : IsFeasibleAlloc ex2Cap (fun j ↦ ex2Y j = 1) assign := by
    have hf := (isCustomerStable_iff.mp (isPairwiseStable_iff.mp
      (isCyclicCoalitionStable_iff.mp hstab).1).1).1
    simpa [ex2Open_def, ex2Y_apply] using hf
  have hloc : IsBinaryLocAlloc ex2Cap ex2Y (assignIndicator (R := ℝ) assign) :=
    (isBinaryLocAlloc_assignIndicator_iff assign).mpr ⟨fun _ ↦ isBinary_one, hfeas⟩
  have hsol : IsCyclicCoalitionStableSol ex2Cap ex2Pref ex2Y (assignIndicator (R := ℝ) assign) :=
    isCyclicCoalitionStableSol_iff.mpr ⟨assign, rfl, hloc, by
      simpa [ex2Open_def, ex2Y_apply] using hstab⟩
  exact exists_isCFLCPCCFeasible_of_isCyclicCoalitionStableSol
    (fun j ↦ by rw [ex2Cap_apply]; omega) hsol

/-- Explicit non-degenerate witness showing `IsCFLCPCCRFeasible` is inhabited on Example 2 (row 0 of
Table 4 with plant order `P_1 = (1, 2, 3)`). -/
theorem cflcpCCR_nondegenerate_witness :
    IsCFLCPCCRFeasible ex2Cap ex2Pref ex2Y ex2U_P1
      (assignIndicator (R := ℝ) (![0, 1, 2, 1, 1, 0, 0, 2] : Fin 8 → Fin 3)) :=
  ex2_plantOrder_P1_feasible_rows ![0, 1, 2, 1, 1, 0, 0, 2]
    (by rw [ex2Table4List_def]; simp)

end Example2CCR

end Papers.arxiv_2507_21944

end
