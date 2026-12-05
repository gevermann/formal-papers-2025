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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pairwise Stable Formulations for the CFLCP

Formalizes Section 5 of Domínguez and Jaime-Alcántara (`arXiv:2507.21944v1`):
- `(CFLCP)_PW` (`IsCFLCPPWRelaxedFeasible`, `IsCFLCPPWFeasible`), inclusion into `(CFLCP)_CS`
  (`IsCFLCPPWFeasible.isCFLCPCSFeasible`), and pairwise stability
  (`isCFLCPPWFeasible_iff_isPairwiseStableSol`, `IsCFLCPPWFeasible.isPairwiseStableSol`).
- Prop. 4 on Table 2 (`table2PWWitnessY`, `table2PWWitnessX`, `table2PWWitness_relaxed_feasible`,
  `table2PWWitness_obj`, `table2IntOpt_pw_feasible`, `table2_pw_int_obj_ge_19`,
  `table2_pw_relaxed_obj_ge`, `table2_pw_relaxed_obj_ne_18_8`, `table2_pw_integrality_gap`).
- Reduced model `(CFLCP)_PW^R` (`IsCFLCPPWRRelaxedFeasible`, `IsCFLCPPWRFeasible`), equivalence
  (`exists_isCFLCPPWRFeasible_iff_isPairwiseStableSol`, `IsCFLCPPWRFeasible.isPairwiseStableSol`),
  Prop. 5 (`isCFLCPPWR_x_relaxation_integral`, `exists_isCFLCPPWRFeasible_le_of_relaxed`), and
  Table 2 witness (`table2IntOptV`, `table2IntOpt_pwr_feasible`).

## Source correspondence

`CFLP_with_preferences-FINAL.tex`, Section 5 (`L428-482`):
`\eqref{CFLCP_PAIRS}`, Prop. 4 (`L447-452`), `\eqref{CFLCP_PAIRSR}`, and Prop. 5 (`L471-480`).

## Formalization notes

In the proof of Proposition 4 (`L451`), the fractional `(CFLCP)_PW` LP optimum on Table 2 is
reported as `18.8`, whereas the exact LP minimum is `170 / 9` (`18.888...`), as verified by
`table2PWWitness_obj`, `table2_pw_relaxed_obj_ge`, and `table2_pw_relaxed_obj_ne_18_8`; the
theorem still holds (`170 / 9 < 19`).
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization

/-! ### Model `(CFLCP)_PW` and pairwise stability equivalence -/

section ModelPW

private lemma sum_filter_le_assignIndicator_eq_one_pw {I J : Type*} [Fintype J]
    {_inst : DecidableEq J} (pref : I → LinearOrder J) {assign : I → J} {x : I → J → ℝ}
    (h : assignIndicator (R := ℝ) assign = x) {i : I} {j : J}
    (hle : (pref i).le (assign i) j) :
    (let _ := pref i; ∑ j' with j' ≤ j, x i j') = 1 := by
  dsimp only; rw [← h, Finset.sum_eq_single (assign i)]
  · simp [assignIndicator_apply]
  · intro j' _ hj'; simp [assignIndicator_apply, hj'.symm]
  · intro hn; let _ := pref i
    exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))

private lemma pwSum_eq_sum_decide {I J : Type*} [Fintype I]
    (pref : I → LinearOrder J) (x : I → J → ℝ) (i : I) (j j' : J)
    (p : I → Prop) [DecidablePred p] (hp : ∀ i', p i' ↔ i' ≠ i ∧ (pref i').lt j j') :
    (let _ := Classical.propDecidable;
      ∑ i' ∈ Finset.univ.erase i with (pref i').lt j j', x i' j) =
      ∑ i' : I, if p i' then x i' j else 0 := by
  classical
  rw [← Finset.sum_filter (s := Finset.univ) (p := p)]
  refine Finset.sum_congr (Finset.ext fun a ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  exact (hp a).symm

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial linear relaxation of `(CFLCP)_PW` (`\eqref{CFLCP_PAIRS}`). -/
def IsCFLCPPWRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
    (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
    ∀ i j j', (pref i).lt j j' → (c j : ℝ) * (y j + x i j' - 1) ≤
      (let _ := Classical.propDecidable;
        ∑ i' ∈ Finset.univ.erase i with (pref i').lt j j', x i' j)

lemma isCFLCPPWRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y : J → ℝ)
    (x : I → J → ℝ) : IsCFLCPPWRelaxedFeasible c pref y x = (IsBinaryVec y ∧
    (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧
    (∀ i j, x i j ≤ y j) ∧ ∀ i j j', (pref i).lt j j' → (c j : ℝ) * (y j + x i j' - 1) ≤
      (let _ := Classical.propDecidable;
        ∑ i' ∈ Finset.univ.erase i with (pref i').lt j j', x i' j)) := by rfl

@[simp, grind =]
lemma isCFLCPPWRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y : J → ℝ}
    {x : I → J → ℝ} : IsCFLCPPWRelaxedFeasible c pref y x ↔ IsBinaryVec y ∧
    (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧
    (∀ i j, x i j ≤ y j) ∧ ∀ i j j', (pref i).lt j j' → (c j : ℝ) * (y j + x i j' - 1) ≤
      (let _ := Classical.propDecidable;
        ∑ i' ∈ Finset.univ.erase i with (pref i').lt j j', x i' j) := by exact Iff.rfl

/-- Full binary feasibility for `(CFLCP)_PW` (`\eqref{CFLCP_PAIRS}`). -/
def IsCFLCPPWFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRelaxedFeasible c pref y x

lemma isCFLCPPWFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y : J → ℝ) (x : I → J → ℝ) :
    IsCFLCPPWFeasible c pref y x =
      ((∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRelaxedFeasible c pref y x) := by rfl

@[simp, grind =]
lemma isCFLCPPWFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPPWFeasible c pref y x ↔
      (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRelaxedFeasible c pref y x := by exact Iff.rfl

/-- Every feasible solution to `(CFLCP)_PW` satisfies `IsBinaryLocAlloc`. -/
theorem IsCFLCPPWFeasible.isBinaryLocAlloc {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} (h : IsCFLCPPWFeasible c pref y x) :
    IsBinaryLocAlloc c y x := by
  rw [isCFLCPPWFeasible_iff, isCFLCPPWRelaxedFeasible_iff] at h
  exact isBinaryLocAlloc_iff.mpr ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- Every binary feasible solution of `(CFLCP)_PW` is binary feasible for `(CFLCP)_CS`. -/
theorem IsCFLCPPWFeasible.isCFLCPCSFeasible {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} (h : IsCFLCPPWFeasible c pref y x) :
    IsCFLCPCSFeasible c pref y x := by
  classical
  obtain ⟨assign, ⟨hassign, -⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc h.isBinaryLocAlloc
  obtain ⟨hxbin, hrel⟩ := isCFLCPPWFeasible_iff.mp h
  obtain ⟨hy, hx01, hrow, hcap, hopen, hpw⟩ := isCFLCPPWRelaxedFeasible_iff.mp hrel
  refine isCFLCPCSFeasible_iff.mpr
    ⟨hxbin, isCFLCPCSRelaxedFeasible_iff.mpr ⟨hy, hx01, hrow, hcap, hopen, fun i j ↦ ?_⟩⟩
  have hsub : 0 ≤ (∑ i' : I, x i' j) - x i j :=
    sub_nonneg.mpr (Finset.single_le_sum (fun i' _ ↦ (hx01 i' j).1) (Finset.mem_univ i))
  rcases hy j with hy0 | hy1
  · rw [hy0, mul_zero]; exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun j' _ ↦ (hx01 i j').1)) hsub
  · rw [hy1, mul_one]
    by_cases hle : (pref i).le (assign i) j
    · rw [sum_filter_le_assignIndicator_eq_one_pw pref hassign hle, mul_one]; linarith
    · have hlt : (pref i).lt j (assign i) := let _ := pref i; lt_of_not_ge hle
      have hx1 : x i (assign i) = 1 := hassign ▸ assignIndicator_apply_self assign i
      have hpw_ij := hpw i j (assign i) hlt; rw [hy1, hx1] at hpw_ij
      have hpw_le : (let _ := Classical.propDecidable;
          ∑ i' ∈ Finset.univ.erase i with (pref i').lt j (assign i), x i' j) ≤
          (∑ i' : I, x i' j) - x i j := by
        dsimp only; refine (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ha ↦ by
          rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)] at ha
          exact ha.1) fun i' _ _ ↦ (hx01 i' j).1).trans ?_; rw [sum_erase_eq_sum_sub]
      have hpn : 0 ≤ (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j' _ ↦ (hx01 i j').1)
      linarith

/-- Binary `(y, x)` is feasible for `(CFLCP)_PW` if and only if it represents a pairwise stable
allocation. -/
theorem isCFLCPPWFeasible_iff_isPairwiseStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPPWFeasible c pref y x ↔ IsPairwiseStableSol c pref y x := by
  classical
  constructor
  · intro h
    obtain ⟨assign, hassign, hloc, hcust⟩ :=
      isCustomerStableSol_iff.mp h.isCFLCPCSFeasible.isCustomerStableSol
    obtain ⟨hy, hx01, -, hcap, -, hpw⟩ :=
      isCFLCPPWRelaxedFeasible_iff.mp (isCFLCPPWFeasible_iff.mp h).2
    refine isPairwiseStableSol_iff.mpr
      ⟨assign, hassign, hloc, isPairwiseStable_iff.mpr ⟨hcust, fun i₁ i₂ hblk ↦ ?_⟩⟩
    obtain ⟨hne, hlt₁, hlt₂⟩ := isBlockingPair_iff.mp hblk
    let j := assign i₂; let j' := assign i₁
    have hyj : y j = 1 := ((isFeasibleAlloc_iff.mp (isCustomerStable_iff.mp hcust).1).1 i₂)
    have hx₁ : x i₁ j' = 1 := hassign ▸ assignIndicator_apply_self assign i₁
    have hx₂ : x i₂ j = 1 := hassign ▸ assignIndicator_apply_self assign i₂
    have hpw_i := hpw i₁ j j' hlt₁; rw [hyj, hx₁] at hpw_i
    have hsum_le : x i₂ j + (let _ := Classical.propDecidable;
        ∑ i' ∈ Finset.univ.erase i₁ with (pref i').lt j j', x i' j) ≤ ∑ i' : I, x i' j := by
      dsimp only; rw [← Finset.sum_insert (f := fun i' ↦ x i' j)]
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i' _ _ ↦ (hx01 i' j).1
      · intro hm; rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)] at hm
        exact (let _ := pref i₂; lt_asymm hlt₂) hm.2
    have hcapj := hcap j; rw [hyj, mul_one] at hcapj; linarith
  · intro h
    obtain ⟨assign, hassign, hloc, hpw⟩ := isPairwiseStableSol_iff.mp h
    obtain ⟨hxbin, hrel_cs⟩ := isCFLCPCSFeasible_iff.mp
      (isCFLCPCSFeasible_iff_isCustomerStableSol.mpr
        (isCustomerStableSol_iff.mpr ⟨assign, hassign, hloc, hpw.isCustomerStable⟩))
    obtain ⟨hy, hx01, hrow, hcap, hopen, -⟩ := isCFLCPCSRelaxedFeasible_iff.mp hrel_cs
    refine isCFLCPPWFeasible_iff.mpr
      ⟨hxbin, isCFLCPPWRelaxedFeasible_iff.mpr ⟨hy, hx01, hrow, hcap, hopen, fun i j j' hlt ↦ ?_⟩⟩
    by_cases hsum1 : y j = 1 ∧ x i j' = 1
    · obtain ⟨hy1, hx1⟩ := hsum1
      have hai : assign i = j' := by
        by_contra hne; have h0 : x i j' = 0 := hassign ▸ assignIndicator_apply_ne hne; linarith
      have hnocust := (isCustomerStable_iff.mp hpw.isCustomerStable).2 i
      rw [isBlockingCustomer_iff] at hnocust; push Not at hnocust
      have hsum_le : ∑ i' ∈ Finset.univ.filter (fun i' : I ↦ assign i' = j), x i' j ≤
          (let _ := Classical.propDecidable;
            ∑ i' ∈ Finset.univ.erase i with (pref i').lt j j', x i' j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i' hi' ↦ by
          have hai' : assign i' = j := (Finset.mem_filter.mp hi').2
          have hne_jj' : j ≠ j' := let _ := pref i; ne_of_lt hlt
          have hlt' : (pref i').lt j j' := by
            rcases (let _ := pref i'; lt_trichotomy j j') with hlt_i' | heq_i' | hgt_i'
            · exact hlt_i'
            · exact absurd heq_i' hne_jj'
            · exact absurd (isBlockingPair_iff.mpr ⟨hai.symm ▸ hai'.symm ▸ hne_jj'.symm,
                hai ▸ hai' ▸ hlt, hai ▸ hai' ▸ hgt_i'⟩) ((isPairwiseStable_iff.mp hpw).2 i i')
          rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _), Finset.mem_erase]
          exact ⟨⟨fun heq ↦ hne_jj' (hai'.symm.trans (heq ▸ hai)), Finset.mem_univ _⟩, hlt'⟩)
          fun i' _ _ ↦ (hx01 i' j).1
      have hsum_eq : ∑ i' ∈ Finset.univ.filter (fun i' : I ↦ assign i' = j), x i' j =
          ((Finset.univ.filter fun i' : I ↦ assign i' = j).card : ℝ) := by
        rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun i' hi' ↦ hassign ▸
          (Finset.mem_filter.mp hi').2 ▸ assignIndicator_apply_self assign i',
          nsmul_eq_mul, mul_one]
      have hc_leR : (c j : ℝ) ≤ ((Finset.univ.filter fun i' : I ↦ assign i' = j).card : ℝ) :=
        Nat.cast_le.mpr (hnocust j (hai ▸ hlt) hy1)
      rw [hy1, hx1]; linarith
    · have hle0 : y j + x i j' - 1 ≤ 0 := by
        rcases hy j with hy0 | hy1
        · linarith [(hx01 i j').2]
        · rcases hxbin i j' with hx0 | hx1
          · linarith [(hy j).le_one]
          · exact absurd ⟨hy1, hx1⟩ hsum1
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle0).trans
        (Finset.sum_nonneg fun i' _ ↦ (hx01 i' j).1)

/-- Corollary: every `(CFLCP)_PW`-feasible `(y, x)` represents a pairwise stable allocation. -/
theorem IsCFLCPPWFeasible.isPairwiseStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPPWFeasible c pref y x) : IsPairwiseStableSol c pref y x :=
  isCFLCPPWFeasible_iff_isPairwiseStableSol.mp h

end ModelPW

/-! ### Proposition 4: Table 2 integrality gap for `(CFLCP)_PW` -/

/-- Fractional LP location witness `y = (1, 0, 1, 1)` for `(CFLCP)_PW` on Table 2. -/
def table2PWWitnessY : Fin 4 → ℝ := table2CSWitnessY

lemma table2PWWitnessY_def : table2PWWitnessY = table2CSWitnessY := by rfl

/-- Fractional LP allocation witness `x` achieving objective value `170 / 9` (`18.888...`). -/
noncomputable def table2PWWitnessX : Fin 8 → Fin 4 → ℝ :=
  ![![0, 0, 0, 1], ![8 / 9, 0, 1 / 9, 0], ![0, 0, 0, 1], ![1, 0, 0, 0],
    ![1 / 9, 0, 8 / 9, 0], ![0, 0, 1, 0], ![0, 0, 2 / 3, 1 / 3], ![1 / 3, 0, 0, 2 / 3]]

lemma table2PWWitnessX_def : table2PWWitnessX =
    (![![0, 0, 0, 1], ![8 / 9, 0, 1 / 9, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![1 / 9, 0, 8 / 9, 0],
      ![0, 0, 1, 0], ![0, 0, 2 / 3, 1 / 3], ![1 / 3, 0, 0, 2 / 3]] : Fin 8 → Fin 4 → ℝ) := by rfl

private def table2PrefNat : Fin 8 → Fin 4 → ℕ :=
  ![![3, 4, 2, 1], ![3, 2, 4, 1], ![2, 3, 4, 1], ![1, 2, 3, 4],
    ![4, 1, 3, 2], ![3, 1, 2, 4], ![2, 3, 1, 4], ![4, 1, 3, 2]]

private def table2PWY1 : Fin 4 → ℕ := ![1, 0, 1, 1]

private def table2PWX9 : Fin 8 → Fin 4 → ℕ :=
  ![![0, 0, 0, 9], ![8, 0, 1, 0], ![0, 0, 0, 9], ![9, 0, 0, 0],
    ![1, 0, 8, 0], ![0, 0, 9, 0], ![0, 0, 6, 3], ![3, 0, 0, 6]]

private lemma table2Pref_lt_nat_iff (i : Fin 8) (j j' : Fin 4) :
    (table2Pref i).lt j j' ↔ table2PrefNat i j < table2PrefNat i j' := by
  have h : ∀ i' j₀, table2PrefMat i' j₀ = (table2PrefNat i' j₀ : ℝ) := fun i' j₀ ↦ by
    fin_cases i' <;> fin_cases j₀ <;> simp [table2PrefMat_def, table2PrefNat]
  rw [← (isPrefMatrix_iff.mp isPrefMatrix_table2Pref i j j'), h, h, Nat.cast_lt]

/-- `(table2PWWitnessY, table2PWWitnessX)` is feasible for the `x`-relaxation of `(CFLCP)_PW`. -/
theorem table2PWWitness_relaxed_feasible :
    IsCFLCPPWRelaxedFeasible table2Cap table2Pref table2PWWitnessY table2PWWitnessX := by
  have hy_eq : ∀ j : Fin 4, table2PWWitnessY j = (table2PWY1 j : ℝ) := fun j ↦ by
    fin_cases j <;> simp [table2PWWitnessY_def, table2CSWitnessY_def, table2PWY1]
  have hx_eq : ∀ i : Fin 8, ∀ j : Fin 4, 9 * table2PWWitnessX i j = (table2PWX9 i j : ℝ) :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [table2PWWitnessX_def, table2PWX9] <;> norm_num
  rw [isCFLCPPWRelaxedFeasible_iff]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i j j' hlt ↦ ?_⟩
  · rw [hy_eq, isBinary_iff]
    exact_mod_cast (by decide : ∀ j : Fin 4, table2PWY1 j = 0 ∨ table2PWY1 j = 1) j
  · have h9 := hx_eq i j; have hb : (table2PWX9 i j : ℝ) ≤ 9 :=
      Nat.cast_le.mpr ((by decide : ∀ i j, table2PWX9 i j ≤ 9) i j)
    exact ⟨by linarith [show (0 : ℝ) ≤ table2PWX9 i j from Nat.cast_nonneg _], by linarith⟩
  · have hmul : 9 * ∑ j : Fin 4, table2PWWitnessX i j = 9 := by
      rw [Finset.mul_sum]; simp_rw [hx_eq]
      exact_mod_cast (by decide : ∀ i : Fin 8, ∑ j : Fin 4, table2PWX9 i j = 9) i
    linarith
  · have hcap9 : ((∑ i : Fin 8, table2PWX9 i j : ℕ) : ℝ) ≤ 27 * (table2PWY1 j : ℝ) := by
      exact_mod_cast (by decide : ∀ j, ∑ i : Fin 8, table2PWX9 i j ≤ 27 * table2PWY1 j) j
    have hmul : 9 * ∑ i : Fin 8, table2PWWitnessX i j = (∑ i : Fin 8, table2PWX9 i j : ℕ) := by
      rw [Finset.mul_sum]; simp_rw [hx_eq, Nat.cast_sum]
    rw [table2Cap_apply, hy_eq]; norm_num; linarith
  · have hle9 : (table2PWX9 i j : ℝ) ≤ 9 * (table2PWY1 j : ℝ) := by
      exact_mod_cast (by decide : ∀ i j, table2PWX9 i j ≤ 9 * table2PWY1 j) i j
    have h9 := hx_eq i j; rw [hy_eq]; linarith
  · rw [table2Pref_lt_nat_iff] at hlt
    let p : Fin 8 → Prop := fun i' ↦ i' ≠ i ∧ table2PrefNat i' j < table2PrefNat i' j'
    have hpw_r : (3 : ℝ) * (9 * (table2PWY1 j : ℝ) + (table2PWX9 i j' : ℝ) - 9) ≤
        ∑ i' : Fin 8, if p i' then (table2PWX9 i' j : ℝ) else 0 := by
      exact_mod_cast (by decide : ∀ (i₀ : Fin 8) (j₀ j₀' : Fin 4),
        table2PrefNat i₀ j₀ < table2PrefNat i₀ j₀' →
          (3 : ℤ) * (9 * (table2PWY1 j₀ : ℤ) + (table2PWX9 i₀ j₀' : ℤ) - 9) ≤
            ∑ i' : Fin 8, if i' ≠ i₀ ∧ table2PrefNat i' j₀ < table2PrefNat i' j₀' then
              (table2PWX9 i' j₀ : ℤ) else 0) i j j' hlt
    have hsum := pwSum_eq_sum_decide table2Pref table2PWWitnessX i j j' p
      (fun i' ↦ by rw [table2Pref_lt_nat_iff])
    have hrhs9 : 9 * ∑ i' : Fin 8, (if p i' then table2PWWitnessX i' j else 0) =
        ∑ i' : Fin 8, (if p i' then (table2PWX9 i' j : ℝ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i' _ ↦ by split_ifs <;> [exact hx_eq i' j; exact mul_zero 9]
    have h9' := hx_eq i j'; rw [hsum, table2Cap_apply, hy_eq]; norm_num; linarith

/-- The fractional LP witness achieves objective value `170 / 9` (`18.888...`). -/
theorem table2PWWitness_obj :
    cflcpObj table2OpenCost table2Costs table2PWWitnessY table2PWWitnessX = 170 / 9 := by
  rw [cflcpObj_def, Fin.sum_univ_four, Fin.sum_univ_eight]
  simp only [Fin.sum_univ_four, table2OpenCost_apply, table2Costs_def, table2PWWitnessY_def,
    table2CSWitnessY_def, table2PWWitnessX_def]; norm_num

/-- The Table 2 integer optimal solution is pairwise-stable feasible for `(CFLCP)_PW`. -/
theorem table2IntOpt_pw_feasible :
    IsCFLCPPWFeasible table2Cap table2Pref table2IntOptY
      (assignIndicator (R := ℝ) table2IntOptAssign) := by
  let x : Fin 8 → Fin 4 → ℝ := assignIndicator (R := ℝ) table2IntOptAssign
  change IsCFLCPPWFeasible table2Cap table2Pref table2IntOptY x
  rw [isCFLCPPWFeasible_iff_isPairwiseStableSol, isPairwiseStableSol_iff]
  obtain ⟨assign, hassign, hloc, hcust⟩ :=
    isCustomerStableSol_iff.mp table2IntOpt_feasible.isCustomerStableSol
  have heq : assign = table2IntOptAssign := assignIndicator_injective hassign; subst heq
  refine ⟨table2IntOptAssign, hassign, hloc, isPairwiseStable_iff.mpr ⟨hcust, fun i₁ i₂ hblk ↦ ?_⟩⟩
  obtain ⟨hne, hlt₁, hlt₂⟩ := isBlockingPair_iff.mp hblk; rw [table2Pref_lt_nat_iff] at hlt₁ hlt₂
  fin_cases i₁ <;> fin_cases i₂ <;> first
    | (simp only [table2IntOptAssign_def] at hne; exact False.elim (hne (by decide)))
    | (simp only [table2IntOptAssign_def] at hlt₁ hlt₂; revert hlt₁ hlt₂; decide)

/-- Every binary feasible solution of `(CFLCP)_PW` on Table 2 has objective value at least `19`. -/
theorem table2_pw_int_obj_ge_19 (y : Fin 4 → ℝ) (x : Fin 8 → Fin 4 → ℝ)
    (h : IsCFLCPPWFeasible table2Cap table2Pref y x) :
    19 ≤ cflcpObj table2OpenCost table2Costs y x :=
  table2_cs_int_obj_ge_19 y x h.isCFLCPCSFeasible

private lemma sum_toFinset_le_list_sum {α : Type*} [DecidableEq α]
    (L : List α) (f : α → ℝ) (hf : ∀ a ∈ L, 0 ≤ f a) :
    ∑ a ∈ L.toFinset, f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    have ht : ∀ b ∈ t, 0 ≤ f b := fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]; linarith [hf a List.mem_cons_self, ih ht]
    · rw [Finset.sum_insert ha]; linarith [ih ht]

private lemma pw_table2_list_le {y : Fin 4 → ℝ} {x : Fin 8 → Fin 4 → ℝ}
    (h : IsCFLCPPWRelaxedFeasible table2Cap table2Pref y x) (i : Fin 8) (j j' : Fin 4)
    (L : List (Fin 8)) (hpref : table2PrefNat i j < table2PrefNat i j')
    (hL : ∀ i' : Fin 8, i' ≠ i → table2PrefNat i' j < table2PrefNat i' j' → i' ∈ L) :
    3 * (y j + x i j' - 1) ≤ (L.map fun i' ↦ x i' j).sum := by
  have hrel := isCFLCPPWRelaxedFeasible_iff.mp h
  have hpw := hrel.2.2.2.2.2 i j j' ((table2Pref_lt_nat_iff i j j').mpr hpref)
  rw [table2Cap_apply] at hpw
  refine hpw.trans ((Finset.sum_le_sum_of_subset_of_nonneg (fun i' hi' ↦ ?_)
    fun i' _ _ ↦ (hrel.2.1 i' j).1).trans
    (sum_toFinset_le_list_sum L (fun i' ↦ x i' j) fun a _ ↦ (hrel.2.1 a j).1))
  simp only [Finset.mem_filter, Finset.mem_erase] at hi'
  exact List.mem_toFinset.mpr (hL i' hi'.1.1 ((table2Pref_lt_nat_iff i' j j').mp hi'.2))

/-- Every `x`-relaxed feasible solution of `(CFLCP)_PW` on Table 2 has objective value at least
`170 / 9`, proving that `table2PWWitness` attains the exact LP minimum (and `18.8 < 170 / 9` is
unattainable). -/
theorem table2_pw_relaxed_obj_ge (y : Fin 4 → ℝ) (x : Fin 8 → Fin 4 → ℝ)
    (h : IsCFLCPPWRelaxedFeasible table2Cap table2Pref y x) :
    170 / 9 ≤ cflcpObj table2OpenCost table2Costs y x := by
  obtain ⟨hy, hx01, hrow, hcap, hopen, -⟩ := isCFLCPPWRelaxedFeasible_iff.mp h
  have hn : ∀ i j, 0 ≤ x i j := fun i j ↦ (hx01 i j).1
  have hr : ∀ i : Fin 8, x i 0 + x i 1 + x i 2 + x i 3 = 1 := fun i ↦ by
    simpa [Fin.sum_univ_four] using hrow i
  have hobj : cflcpObj table2OpenCost table2Costs y x = 2 * (y 0 + y 1 + y 2 + y 3) + 12 +
      (2 * x 2 0 + 2 * x 2 1 + x 3 1 + 2 * x 3 3 + 2 * x 4 0 + x 4 1 + 2 * x 4 3 + 2 * x 5 1 +
        x 5 3 + 2 * x 6 0 + x 6 2 + x 7 1 + 2 * x 7 2) := by
    rw [cflcpObj_def, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp [Fin.sum_univ_four, table2OpenCost_apply, table2Costs_def]
    linarith [hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7]
  have hsum_y : 8 ≤ 3 * (y 0 + y 1 + y 2 + y 3) := by
    have h8 : (8 : ℝ) = ∑ i : Fin 8, ∑ j : Fin 4, x i j := by simp [hrow]
    rw [Finset.sum_comm] at h8; have hle := h8.le.trans (Finset.sum_le_sum fun j _ ↦ hcap j)
    norm_num [Fin.sum_univ_four, table2Cap_apply] at hle; linarith
  have halloc_ex : 0 ≤ 2 * x 2 0 + 2 * x 2 1 + x 3 1 + 2 * x 3 3 + 2 * x 4 0 + x 4 1 +
      2 * x 4 3 + 2 * x 5 1 + x 5 3 + 2 * x 6 0 + x 6 2 + x 7 1 + 2 * x 7 2 := by
    linarith [hn 2 0, hn 2 1, hn 3 1, hn 3 3, hn 4 0, hn 4 1, hn 4 3,
      hn 5 1, hn 5 3, hn 6 0, hn 6 2, hn 7 1, hn 7 2]
  rw [hobj]
  rcases hy 0 with hy0 | hy0 <;> rcases hy 1 with hy1 | hy1 <;> rcases hy 2 with hy2 | hy2 <;>
    rcases hy 3 with hy3 | hy3 <;> try linarith
  · -- (0, 1, 1, 1)
    have hx0 : ∀ i : Fin 8, x i 0 ≤ 0 := fun i ↦ (hopen i 0).trans (le_of_eq hy0)
    have hcap2 : x 0 2 + x 1 2 + x 2 2 + x 3 2 + x 4 2 + x 5 2 + x 6 2 + x 7 2 ≤ 3 := by
      simpa [Fin.sum_univ_eight, table2Cap_apply, hy2] using hcap 2
    have hpw512 := pw_table2_list_le h 5 1 2 [1, 2, 3, 4, 7] (by decide) (by decide)
    have hpw621 := pw_table2_list_le h 6 2 1 [0] (by decide) (by decide)
    have hpw623 := pw_table2_list_le h 6 2 3 [3, 5] (by decide) (by decide)
    have hpw312 := pw_table2_list_le h 3 1 2 [1, 2, 4, 5, 7] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hpw512 hpw621 hpw623 hpw312
    linarith [hx0 1, hx0 2, hx0 3, hx0 4, hx0 5, hx0 6, hx0 7, hr 1, hr 2, hr 3, hr 4, hr 5,
      hr 6, hr 7, hn 0 2, hn 1 0, hn 1 1, hn 1 2, hn 1 3, hn 2 0, hn 2 1, hn 2 2, hn 2 3, hn 3 0,
      hn 3 1, hn 3 2, hn 3 3, hn 4 0, hn 4 1, hn 4 2, hn 4 3, hn 5 0, hn 5 1, hn 5 2, hn 5 3,
      hn 6 0, hn 6 1, hn 6 2, hn 6 3, hn 7 0, hn 7 1, hn 7 2, hn 7 3]
  · -- (1, 0, 1, 1)
    have hx1 : ∀ i : Fin 8, x i 1 ≤ 0 := fun i ↦ (hopen i 1).trans (le_of_eq hy1)
    have hcap3 : x 0 3 + x 1 3 + x 2 3 + x 3 3 + x 4 3 + x 5 3 + x 6 3 + x 7 3 ≤ 3 := by
      simpa [Fin.sum_univ_eight, table2Cap_apply, hy3] using hcap 3
    have hpw432 := pw_table2_list_le h 4 3 2 [0, 1, 2, 7] (by decide) (by decide)
    have hpw603 := pw_table2_list_le h 6 0 3 [3, 5] (by decide) (by decide)
    have hpw623 := pw_table2_list_le h 6 2 3 [3, 5] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hpw432 hpw603 hpw623
    linarith [hx1 3, hx1 4, hx1 5, hx1 6, hr 3, hr 4, hr 5, hr 6, hn 2 0, hn 2 1, hn 3 1,
      hn 3 3, hn 4 0, hn 4 1, hn 4 3, hn 5 1, hn 5 3, hn 6 0, hn 6 1, hn 6 2, hn 7 1, hn 7 2]
  · -- (1, 1, 0, 1)
    have hx42 : x 4 2 ≤ 0 := (hopen 4 2).trans (le_of_eq hy2)
    linarith [hx42, hr 4, hn 2 0, hn 2 1, hn 3 1, hn 3 3, hn 4 0, hn 4 1, hn 4 3,
      hn 5 1, hn 5 3, hn 6 0, hn 6 2, hn 7 1, hn 7 2]
  · -- (1, 1, 1, 0)
    have hx3 : ∀ i : Fin 8, x i 3 ≤ 0 := fun i ↦ (hopen i 3).trans (le_of_eq hy3)
    have hcap2 : x 0 2 + x 1 2 + x 2 2 + x 3 2 + x 4 2 + x 5 2 + x 6 2 + x 7 2 ≤ 3 := by
      simpa [Fin.sum_univ_eight, table2Cap_apply, hy2] using hcap 2
    have hpw202 := pw_table2_list_le h 2 0 2 [1, 3] (by decide) (by decide)
    have hpw621 := pw_table2_list_le h 6 2 1 [0] (by decide) (by decide)
    have hpw710 := pw_table2_list_le h 7 1 0 [1, 4, 5] (by decide) (by decide)
    have hpw510 := pw_table2_list_le h 5 1 0 [1, 4, 7] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at hpw202 hpw621 hpw710 hpw510
    linarith [hx3 1, hx3 2, hx3 3, hx3 4, hx3 5, hx3 6, hx3 7, hr 1, hr 2, hr 3, hr 4, hr 5,
      hr 6, hr 7, hn 0 2, hn 1 0, hn 1 1, hn 1 2, hn 1 3, hn 2 0, hn 2 1, hn 2 2, hn 2 3, hn 3 0,
      hn 3 1, hn 3 2, hn 3 3, hn 4 0, hn 4 1, hn 4 2, hn 4 3, hn 5 0, hn 5 1, hn 5 2, hn 5 3,
      hn 6 0, hn 6 1, hn 6 2, hn 6 3, hn 7 0, hn 7 1, hn 7 2, hn 7 3]

/-- Because the minimum relaxed `(CFLCP)_PW` objective on Table 2 is `170 / 9 > 94 / 5`, the
value `18.8 = 94 / 5` reported in the proof of Proposition 4 (`L451`) is not attained by any
`x`-relaxed feasible solution. -/
theorem table2_pw_relaxed_obj_ne_18_8 (y : Fin 4 → ℝ) (x : Fin 8 → Fin 4 → ℝ)
    (h : IsCFLCPPWRelaxedFeasible table2Cap table2Pref y x) :
    cflcpObj table2OpenCost table2Costs y x ≠ 94 / 5 := by
  have hge := table2_pw_relaxed_obj_ge y x h
  linarith

/-- **Proposition 4:** The integrality constraints on the `x`-variables cannot be relaxed in
`(CFLCP)_PW`: on Table 2, the `x`-relaxed model achieves minimum objective value `170 / 9`,
strictly below the integer minimum `19`. -/
theorem table2_pw_integrality_gap :
    IsCFLCPPWRelaxedFeasible table2Cap table2Pref table2PWWitnessY table2PWWitnessX ∧
      cflcpObj table2OpenCost table2Costs table2PWWitnessY table2PWWitnessX = 170 / 9 ∧
      (∀ y x, IsCFLCPPWRelaxedFeasible table2Cap table2Pref y x →
        170 / 9 ≤ cflcpObj table2OpenCost table2Costs y x) ∧
      IsCFLCPPWFeasible table2Cap table2Pref table2IntOptY
        (assignIndicator (R := ℝ) table2IntOptAssign) ∧
      cflcpObj table2OpenCost table2Costs table2IntOptY
        (assignIndicator (R := ℝ) table2IntOptAssign) = 19 ∧
      (∀ y x, IsCFLCPPWFeasible table2Cap table2Pref y x →
        19 ≤ cflcpObj table2OpenCost table2Costs y x) ∧
      (∀ y x, IsCFLCPPWFeasible table2Cap table2Pref y x →
        cflcpObj table2OpenCost table2Costs table2PWWitnessY table2PWWitnessX <
          cflcpObj table2OpenCost table2Costs y x) := by
  refine ⟨table2PWWitness_relaxed_feasible, table2PWWitness_obj, table2_pw_relaxed_obj_ge,
    table2IntOpt_pw_feasible, table2IntOpt_obj, table2_pw_int_obj_ge_19, fun y x hx ↦ ?_⟩
  rw [table2PWWitness_obj]; have h19 := table2_pw_int_obj_ge_19 y x hx; linarith

/-! ### Reduced model `(CFLCP)_PW^R` and Proposition 5 -/

section ModelPWR

open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial linear relaxation of `(CFLCP)_PW^R` (`\eqref{CFLCP_PAIRSR}`). -/
def IsCFLCPPWRRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (v : J → J → ℝ) (x : I → J → ℝ) : Prop :=
  IsCFLCPCSRRelaxedFeasible c pref y u x ∧ (∀ j j', j ≠ j' → IsBinary (v j j')) ∧
    (∀ j j', j ≠ j' → v j j' + v j' j ≤ 1) ∧ ∀ i j j', (pref i).lt j j' → x i j' ≤ v j j'

lemma isCFLCPPWRRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y u : J → ℝ)
    (v : J → J → ℝ) (x : I → J → ℝ) : IsCFLCPPWRRelaxedFeasible c pref y u v x =
    (IsCFLCPCSRRelaxedFeasible c pref y u x ∧ (∀ j j', j ≠ j' → IsBinary (v j j')) ∧
      (∀ j j', j ≠ j' → v j j' + v j' j ≤ 1) ∧
      ∀ i j j', (pref i).lt j j' → x i j' ≤ v j j') := by rfl

@[simp, grind =]
lemma isCFLCPPWRRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y u : J → ℝ}
    {v : J → J → ℝ} {x : I → J → ℝ} : IsCFLCPPWRRelaxedFeasible c pref y u v x ↔
    IsCFLCPCSRRelaxedFeasible c pref y u x ∧ (∀ j j', j ≠ j' → IsBinary (v j j')) ∧
      (∀ j j', j ≠ j' → v j j' + v j' j ≤ 1) ∧
      ∀ i j j', (pref i).lt j j' → x i j' ≤ v j j' := by exact Iff.rfl

/-- Full binary feasibility for `(CFLCP)_PW^R` (`\eqref{CFLCP_PAIRSR}`). -/
def IsCFLCPPWRFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (v : J → J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRRelaxedFeasible c pref y u v x

lemma isCFLCPPWRFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y u : J → ℝ)
    (v : J → J → ℝ) (x : I → J → ℝ) : IsCFLCPPWRFeasible c pref y u v x =
    ((∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRRelaxedFeasible c pref y u v x) := by rfl

@[simp, grind =]
lemma isCFLCPPWRFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y u : J → ℝ}
    {v : J → J → ℝ} {x : I → J → ℝ} : IsCFLCPPWRFeasible c pref y u v x ↔
    (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPPWRRelaxedFeasible c pref y u v x := by exact Iff.rfl

/-- Every feasible solution to `(CFLCP)_PW^R` yields a feasible solution to `(CFLCP)_CS^R`. -/
theorem IsCFLCPPWRFeasible.isCFLCPCSRFeasible {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {v : J → J → ℝ} {x : I → J → ℝ} (h : IsCFLCPPWRFeasible c pref y u v x) :
    IsCFLCPCSRFeasible c pref y u x :=
  let h' := isCFLCPPWRFeasible_iff.mp h
  isCFLCPCSRFeasible_iff.mpr ⟨h'.1, (isCFLCPPWRRelaxedFeasible_iff.mp h'.2).1⟩

/-- Every feasible solution to `(CFLCP)_PW^R` satisfies `IsBinaryLocAlloc`. -/
theorem IsCFLCPPWRFeasible.isBinaryLocAlloc {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {v : J → J → ℝ} {x : I → J → ℝ} (h : IsCFLCPPWRFeasible c pref y u v x) :
    IsBinaryLocAlloc c y x :=
  h.isCFLCPCSRFeasible.isBinaryLocAlloc

/-- Binary `(y, x)` admits indicators `(u, v)` making `(y, u, v, x)` feasible for
`(CFLCP)_PW^R` if and only if `(y, x)` represents a pairwise stable allocation. -/
theorem exists_isCFLCPPWRFeasible_iff_isPairwiseStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    (∃ u : J → ℝ, ∃ v : J → J → ℝ, IsCFLCPPWRFeasible c pref y u v x) ↔
      IsPairwiseStableSol c pref y x := by
  classical
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨assign, hassign, hloc, hcust⟩ := isCustomerStableSol_iff.mp
      (exists_isCFLCPCSRFeasible_iff_isCustomerStableSol.mp ⟨u, h.isCFLCPCSRFeasible⟩)
    obtain ⟨-, -, hvsum, hpw⟩ := isCFLCPPWRRelaxedFeasible_iff.mp (isCFLCPPWRFeasible_iff.mp h).2
    refine isPairwiseStableSol_iff.mpr
      ⟨assign, hassign, hloc, isPairwiseStable_iff.mpr ⟨hcust, fun i₁ i₂ hblk ↦ ?_⟩⟩
    obtain ⟨hne, hlt₁, hlt₂⟩ := isBlockingPair_iff.mp hblk
    linarith [hpw i₁ (assign i₂) (assign i₁) hlt₁, hpw i₂ (assign i₁) (assign i₂) hlt₂,
      hvsum (assign i₂) (assign i₁) hne.symm,
      show x i₁ (assign i₁) = 1 from hassign ▸ assignIndicator_apply_self assign i₁,
      show x i₂ (assign i₂) = 1 from hassign ▸ assignIndicator_apply_self assign i₂]
  · intro h
    obtain ⟨assign, hassign, hloc, hpw⟩ := isPairwiseStableSol_iff.mp h
    obtain ⟨u, hcsr⟩ := exists_isCFLCPCSRFeasible_iff_isCustomerStableSol.mpr
      (isCustomerStableSol_iff.mpr ⟨assign, hassign, hloc, hpw.isCustomerStable⟩)
    obtain ⟨hxbin, hrel_cs⟩ := isCFLCPCSRFeasible_iff.mp hcsr
    let v : J → J → ℝ := fun j j' ↦ if ∃ i : I, (pref i).lt j j' ∧ assign i = j' then 1 else 0
    refine ⟨u, v, isCFLCPPWRFeasible_iff.mpr ⟨hxbin, isCFLCPPWRRelaxedFeasible_iff.mpr
      ⟨hrel_cs, fun _ _ _ ↦ isBinary_ite _, fun j j' hne ↦ ?_, fun i j j' hlt ↦ ?_⟩⟩⟩
    · by_cases h1 : ∃ i : I, (pref i).lt j j' ∧ assign i = j'
      · by_cases h2 : ∃ i : I, (pref i).lt j' j ∧ assign i = j
        · obtain ⟨i₁, hlt₁, ha₁⟩ := h1; obtain ⟨i₂, hlt₂, ha₂⟩ := h2
          exact absurd (isBlockingPair_iff.mpr ⟨ha₁.symm ▸ ha₂.symm ▸ hne.symm,
            ha₁ ▸ ha₂ ▸ hlt₁, ha₁ ▸ ha₂ ▸ hlt₂⟩) ((isPairwiseStable_iff.mp hpw).2 i₁ i₂)
        · simp [v, h1, h2]
      · simp [v, h1, (isBinary_ite _).le_one]
    · by_cases ha : assign i = j'
      · simp [v, show ∃ i₀ : I, (pref i₀).lt j j' ∧ assign i₀ = j' from ⟨i, hlt, ha⟩,
          hassign ▸ ha ▸ assignIndicator_apply_self assign i]
      · have hv0 : 0 ≤ v j j' := (isBinary_ite _).nonneg
        linarith [show x i j' = 0 from hassign ▸ assignIndicator_apply_ne ha]

/-- Corollary: every `(CFLCP)_PW^R`-feasible `(y, u, v, x)` represents a pairwise stable
allocation. -/
theorem IsCFLCPPWRFeasible.isPairwiseStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y u : J → ℝ} {v : J → J → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPPWRFeasible c pref y u v x) : IsPairwiseStableSol c pref y x :=
  exists_isCFLCPPWRFeasible_iff_isPairwiseStableSol.mp ⟨u, v, h⟩

/-- **Proposition 5:** For fixed binary `(y, u)` and off-diagonal binary `v` admitting at least
one relaxed feasible allocation, the `x`-relaxation of `(CFLCP)_PW^R` attains its minimum over
`cflcpObj f g y` at a binary allocation `x` satisfying `IsCFLCPPWRFeasible c pref y u v x`. -/
theorem isCFLCPPWR_x_relaxation_integral {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {v : J → J → ℝ}
    (hy : IsBinaryVec y) (hu : IsBinaryVec u) (hv : ∀ j j', j ≠ j' → IsBinary (v j j'))
    (hne : ∃ x₀ : I → J → ℝ, IsCFLCPPWRRelaxedFeasible c pref y u v x₀)
    (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ,
      IsCFLCPPWRFeasible c pref y u v x ∧
        ∀ x' : I → J → ℝ, IsCFLCPPWRRelaxedFeasible c pref y u v x' →
          cflcpObj f g y x ≤ cflcpObj f g y x' := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hv_sum : ∀ j j', j ≠ j' → v j j' + v j' j ≤ 1 :=
    (isCFLCPPWRRelaxedFeasible_iff.mp hx₀).2.2.1
  let J₂ : Finset J := Finset.univ.filter fun j ↦ y j = 1 ∧ u j = 0
  let fav : ∀ (i : I) (hJ₂ : J₂.Nonempty), J := fun i hJ₂ ↦ let _ := pref i; J₂.min' hJ₂
  let u_box : I × J → ℤ := fun e ↦
    if y e.2 = 1 ∧ (∀ hJ₂ : J₂.Nonempty, (pref e.1).le e.2 (fav e.1 hJ₂)) ∧
        ∀ j : J, (pref e.1).lt j e.2 → v j e.2 ≠ 0 then 1 else 0
  let A₁ : Matrix I (I × J) ℤ := Matrix.of fun i e ↦ if i = e.1 then 1 else 0
  let A₂ : Matrix J (I × J) ℤ := Matrix.of fun j e ↦ if j = e.2 then 1 else 0
  let A : Matrix (I ⊕ J) (I × J) ℤ := Matrix.fromRows A₁ A₂
  let b₁ : I ⊕ J → ℤ := Sum.elim (fun _ ↦ 1) (fun j ↦ if u j = 1 then (c j : ℤ) else 0)
  let b₂ : I ⊕ J → ℤ := Sum.elim (fun _ ↦ 1)
    (fun j ↦ (if y j = 1 then (c j : ℤ) - 1 else 0) + (if u j = 1 then 1 else 0))
  have hA_TU : A.IsTotallyUnimodular := Matrix.isTotallyUnimodular_fromRows_of_colUnique
    (fun i e ↦ by by_cases h : i = e.1 <;> simp [A₁, h])
    (fun j e ↦ by by_cases h : j = e.2 <;> simp [A₂, h])
    (fun e i₁ i₂ h₁ h₂ ↦ by by_contra h; simp [A₁] at h₁ h₂; exact h (h₁.trans h₂.symm))
    (fun e j₁ j₂ h₁ h₂ ↦ by by_contra h; simp [A₂] at h₁ h₂; exact h (h₁.trans h₂.symm))
  have hmul_row (w : I × J → ℝ) (i : I) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ w) (Sum.inl i) = ∑ j : J, w (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp [A, A₁, apply_ite]
  have hmul_col (w : I × J → ℝ) (j : J) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ w) (Sum.inr j) = ∑ i : I, w (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; simp [A, A₂, apply_ite]
  have hb₁_inr (j : J) : (b₁ (Sum.inr j) : ℝ) = (c j : ℝ) * u j := by
    rcases hu j with h0 | h1 <;> [simp [b₁, h0]; simp [b₁, h1]]
  have hb₂_inr (j : J) : (b₂ (Sum.inr j) : ℝ) = ((c j : ℝ) - 1) * y j + u j := by
    rcases hy j with hy' | hy' <;> rcases hu j with hu' | hu' <;> simp [b₂, hy', hu']
  have hu_le1 (e : I × J) : (u_box e : ℝ) ≤ 1 := by dsimp only [u_box]; split_ifs <;> norm_num
  have hiff (w : I × J → ℝ) : IsCFLCPPWRRelaxedFeasible c pref y u v (Function.curry w) ↔
      (fun _ : I × J ↦ ((0 : ℤ) : ℝ)) ≤ w ∧ w ≤ (fun e ↦ (u_box e : ℝ)) ∧
        (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ w ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ (fun r ↦ (b₂ r : ℝ)) := by
    rw [isCFLCPPWRRelaxedFeasible_iff, isCFLCPCSRRelaxedFeasible_iff]
    constructor
    · rintro ⟨⟨-, -, hw01, hrow, hcap1, hcap0, hopen, hpref⟩, -, -, hpw⟩
      refine ⟨fun e ↦ by simpa using (hw01 e.1 e.2).1, fun e ↦ ?_, ?_, ?_⟩
      · dsimp only [u_box]; split_ifs with hcond
        · simpa using (hw01 e.1 e.2).2
        · rw [Int.cast_zero]
          by_cases hy1 : y e.2 = 1
          · by_cases hfav : ∀ hJ₂ : J₂.Nonempty, (pref e.1).le e.2 (fav e.1 hJ₂)
            · obtain ⟨j, hlt, hvj⟩ : ∃ j : J, (pref e.1).lt j e.2 ∧ v j e.2 = 0 := by
                by_contra hall; push Not at hall; exact hcond ⟨hy1, hfav, hall⟩
              exact (hpw e.1 j e.2 hlt).trans (le_of_eq hvj)
            · obtain ⟨hJ₂, hnot_le⟩ : ∃ hJ₂ : J₂.Nonempty, ¬ (pref e.1).le e.2 (fav e.1 hJ₂) := by
                by_contra hall; push Not at hall; exact hfav hall
              have hmem := Finset.mem_filter.mp (let _ := pref e.1; J₂.min'_mem hJ₂)
              have hpi := hpref e.1 (fav e.1 hJ₂); rw [hmem.2.1, hmem.2.2, zero_add] at hpi
              dsimp only [Function.curry] at hpi; let _ := pref e.1
              have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun j' : J ↦ j' ≤ fav e.1 hJ₂) (fun j' ↦ w (e.1, j'))
              have hle0 : ∑ j' with ¬ j' ≤ fav e.1 hJ₂, w (e.1, j') ≤ 0 := by
                linarith [show ∑ j : J, w (e.1, j) = 1 from hrow e.1]
              exact (Finset.single_le_sum (fun j' _ ↦ (hw01 e.1 j').1)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_le⟩)).trans hle0
          · exact (hopen e.1 e.2).trans (le_of_eq ((hy e.2).resolve_right hy1))
      · rintro (i | j) <;> [simpa [b₁, hmul_row] using (hrow i).ge;
          simpa [hmul_col, hb₁_inr] using hcap0 j]
      · rintro (i | j) <;> [simpa [b₂, hmul_row] using (hrow i).le;
          simpa [hmul_col, hb₂_inr] using hcap1 j]
    · rintro ⟨hw0, hw_box, hlo, hhi⟩
      have hw0_pt : ∀ i j, 0 ≤ w (i, j) := fun i j ↦ by simpa using hw0 (i, j)
      have hw_box0 i j (hc : u_box (i, j) = 0) : w (i, j) ≤ 0 := by simpa [hc] using hw_box (i, j)
      have hrow_eq : ∀ i, ∑ j : J, w (i, j) = 1 := fun i ↦ le_antisymm
        (by simpa [b₂, hmul_row] using hhi (Sum.inl i))
        (by simpa [b₁, hmul_row] using hlo (Sum.inl i))
      refine ⟨⟨hy, hu, fun i j ↦ ⟨hw0_pt i j, (hw_box (i, j)).trans (hu_le1 (i, j))⟩,
        hrow_eq, fun j ↦ by simpa [hmul_col, hb₂_inr] using hhi (Sum.inr j),
        fun j ↦ by simpa [hmul_col, hb₁_inr] using hlo (Sum.inr j), fun i j ↦ ?_, fun i j ↦ ?_⟩,
        hv, hv_sum, fun i j j' hlt ↦ ?_⟩
      · rcases hy j with hy0 | hy1
        · exact (hw_box0 i j (by simp [u_box, hy0])).trans (le_of_eq hy0.symm)
        · rw [hy1]; exact (hw_box (i, j)).trans (hu_le1 (i, j))
      · dsimp only [Function.curry]; let _ := pref i
        rcases hy j with hy0 | hy1
        · rw [hy0]; exact add_nonneg (hu j).nonneg (Finset.sum_nonneg fun j' _ ↦ hw0_pt i j')
        · rcases hu j with hu0 | hu1
          · rw [hy1, hu0, zero_add]
            have hj_mem : j ∈ J₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hu0⟩
            have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j' : J ↦ j' ≤ j) (fun j' ↦ w (i, j'))
            have hother0 : ∑ j' with ¬ j' ≤ j, w (i, j') = 0 := Finset.sum_eq_zero fun j' hj' ↦
              le_antisymm (hw_box0 i j' (by
                simp only [u_box, ite_eq_right_iff]; exact fun hc ↦ False.elim
                  ((Finset.mem_filter.mp hj').2
                    (le_trans (hc.2.1 ⟨j, hj_mem⟩) (J₂.min'_le j hj_mem))))) (hw0_pt i j')
            linarith [hrow_eq i]
          · rw [hy1, hu1]; linarith [show 0 ≤ ∑ j' with j' ≤ j, w (i, j') from
              Finset.sum_nonneg fun j' _ ↦ hw0_pt i j']
      · rcases hv j j' (let _ := pref i; ne_of_lt hlt) with hv0 | hv1
        · exact (hw_box0 i j' (by
            simp only [u_box, ite_eq_right_iff]
            exact fun hc ↦ False.elim (hc.2.2 j hlt hv0))).trans (le_of_eq hv0.symm)
        · rw [hv1]; exact (hw_box (i, j')).trans (hu_le1 (i, j'))
  have hneP : {w : I × J → ℝ | (fun _ : I × J ↦ ((0 : ℤ) : ℝ)) ≤ w ∧
      w ≤ (fun e ↦ (u_box e : ℝ)) ∧ (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ w ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ (fun r ↦ (b₂ r : ℝ))}.Nonempty :=
    ⟨Function.uncurry x₀, (hiff _).mp (by simpa [Function.curry_uncurry] using hx₀)⟩
  obtain ⟨w, hwP, hwInt, hwMin⟩ :=
    exists_int_isMinOn_box_inter hA_TU 0 u_box b₁ b₂ hneP (Function.uncurry g)
  have hx_bin : ∀ i, IsBinaryVec (Function.curry w i) := fun i j ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hwInt (i, j)
    have hz0 : 0 ≤ z := by simpa [← hz] using hwP.1 (i, j)
    have hz1 : z ≤ 1 := by exact_mod_cast hz.symm ▸ (hwP.2.1 (i, j)).trans (hu_le1 (i, j))
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simp [← hz]
  refine ⟨Function.curry w, isCFLCPPWRFeasible_iff.mpr ⟨hx_bin, (hiff w).mpr hwP⟩, fun x' hx' ↦ ?_⟩
  have hobj (z : I → J → ℝ) : cflcpObj f g y z =
      (∑ j : J, f j * y j) + Function.uncurry g ⬝ᵥ Function.uncurry z := by
    rw [cflcpObj_def]; congr 1; rw [dotProduct, Fintype.sum_prod_type]; rfl
  have hdot : Function.uncurry g ⬝ᵥ w ≤ Function.uncurry g ⬝ᵥ Function.uncurry x' :=
    hwMin ((hiff (Function.uncurry x')).mp hx')
  rw [hobj (Function.curry w), hobj x', Function.uncurry_curry]; linarith

/-- Corollary of Proposition 5: any relaxed feasible `(y, u, v, x')` of `(CFLCP)_PW^R` is
dominated in objective value by a binary feasible `(y, u, v, x)`. -/
theorem exists_isCFLCPPWRFeasible_le_of_relaxed {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {v : J → J → ℝ} {x' : I → J → ℝ}
    (h : IsCFLCPPWRRelaxedFeasible c pref y u v x') (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ,
      IsCFLCPPWRFeasible c pref y u v x ∧ cflcpObj f g y x ≤ cflcpObj f g y x' := by
  have hrel := isCFLCPPWRRelaxedFeasible_iff.mp h
  have hcs := isCFLCPCSRRelaxedFeasible_iff.mp hrel.1
  obtain ⟨x, hx, hmin⟩ := isCFLCPPWR_x_relaxation_integral hcs.1 hcs.2.1 hrel.2.1 ⟨x', h⟩ f g
  exact ⟨x, hx, hmin x' h⟩

/-- Pairwise preference indicator `v_{jj'}` for the Table 2 integer optimal solution. -/
def table2IntOptV : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]]

lemma table2IntOptV_def : table2IntOptV =
    (![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]] : Fin 4 → Fin 4 → ℝ) := by
  rfl

@[simp, grind =]
lemma table2IntOptV_apply (j j' : Fin 4) : table2IntOptV j j' =
    (![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]] :
      Fin 4 → Fin 4 → ℝ) j j' := by
  rfl

private def table2PWVNat : Fin 4 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]]

private def table2IntOptAssignNat : Fin 8 → Fin 4 := ![0, 3, 3, 0, 2, 2, 2, 3]

/-- Explicit non-vacuity witness for `(CFLCP)_PW^R`: the Table 2 integer optimal allocation
`(table2IntOptY, table2IntOptU, table2IntOptV, assignIndicator table2IntOptAssign)` is binary
feasible. -/
theorem table2IntOpt_pwr_feasible :
    IsCFLCPPWRFeasible table2Cap table2Pref table2IntOptY table2IntOptU table2IntOptV
      (assignIndicator (R := ℝ) table2IntOptAssign) := by
  obtain ⟨hxbin, hrel_cs⟩ := isCFLCPCSRFeasible_iff.mp table2IntOpt_csr_feasible
  have hv_eq : ∀ j j' : Fin 4, table2IntOptV j j' = (table2PWVNat j j' : ℝ) := fun j j' ↦ by
    fin_cases j <;> fin_cases j' <;> simp [table2IntOptV_def, table2PWVNat]
  have ha_eq : ∀ i : Fin 8, table2IntOptAssign i = table2IntOptAssignNat i := fun i ↦ by
    fin_cases i <;> simp [table2IntOptAssign_def, table2IntOptAssignNat]
  refine isCFLCPPWRFeasible_iff.mpr
    ⟨hxbin, isCFLCPPWRRelaxedFeasible_iff.mpr ⟨hrel_cs, fun j j' _ ↦ ?_, fun j j' hne ↦ ?_,
      fun i j j' hlt ↦ ?_⟩⟩
  · rw [hv_eq, isBinary_iff]
    exact_mod_cast (by decide : ∀ a b : Fin 4, table2PWVNat a b = 0 ∨ table2PWVNat a b = 1) j j'
  · rw [hv_eq, hv_eq]
    exact_mod_cast (by decide : ∀ a b : Fin 4,
      a ≠ b → table2PWVNat a b + table2PWVNat b a ≤ 1) j j' hne
  · rw [table2Pref_lt_nat_iff] at hlt
    rw [hv_eq, assignIndicator_apply, ha_eq]
    have hnat : (if table2IntOptAssignNat i = j' then 1 else 0) ≤ table2PWVNat j j' := by
      exact (by decide : ∀ (i₀ : Fin 8) (j₀ j₀' : Fin 4),
        table2PrefNat i₀ j₀ < table2PrefNat i₀ j₀' →
          (if table2IntOptAssignNat i₀ = j₀' then 1 else 0) ≤ table2PWVNat j₀ j₀') i j j' hlt
    split_ifs with hij
    · exact_mod_cast (by simpa [hij] using hnat : 1 ≤ table2PWVNat j j')
    · exact Nat.cast_nonneg _

end ModelPWR

end Papers.arxiv_2507_21944
