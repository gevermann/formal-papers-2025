module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12717.GapLevelInverse

/-!
# Denert Bijection $\phi_n^{\mathrm{den}}$, Denert's Conjecture, and Concrete Examples

This module specializes the $(g, h)$-gap level bijection `phiGapLevelDen` and its explicit inverse
`psiGapLevelDen` to $g = 1$, $h = 1$ under standard Lean axioms (Sections 1 and 2 of
`arxiv-2508.12717`, `New_r_Euler_Mahonian_statistics.tex`):

1. **The bijection $\phi_{m+1}^{\mathrm{den}}$ and $\psi_{m+1}^{\mathrm{den}}$ (Section 2)**:
   `phiDen m` and `psiDen m` realize $\phi_{m+1}^{\mathrm{den}}$ and $\psi_{m+1}^{\mathrm{den}}$
   in $0$-indexed `Fin` coordinates, with Case 1--3 formulas (`phiDen_case1`, `phiDen_case2`,
   `phiDen_case3`), two-sided inverse proofs (`psiDen_phiDen`, `phiDen_psiDen`), the bundled
   equivalence `phiDenEquiv m`, the critical non-excedance letter characterizations across the
   three cases (including `maxCriticalNonGGapVal_phiDen_case2` establishing $z < a = e_d$), the
   `excedanceSet` / `excedanceCount` / `denert` update equations, `newBijection_denert`, and
   bijective proofs of Denert's conjecture (`excedanceCount_denert_isEulerMahonian` and
   `denert_isMahonian`).
2. **Inline Section 1 and Section 2 examples**:
   `section1_denert_example`, `section1_rLevel_example`, `example_case2_phiDen`, and
   `example_case3_phiDen` verify the concrete permutations and step-bijection evaluations in
   Sections 1 and 2.

## Main declarations

* `Papers.arxiv_2508_12717.phiDen`, `Papers.arxiv_2508_12717.phiDen_def`,
  `Papers.arxiv_2508_12717.phiDen_case1`, `Papers.arxiv_2508_12717.phiDen_case2`,
  `Papers.arxiv_2508_12717.phiDen_case3`: forward bijection $\phi_{m+1}^{\mathrm{den}}$ and case
  specializations.
* `Papers.arxiv_2508_12717.psiDen`, `Papers.arxiv_2508_12717.psiDen_def`,
  `Papers.arxiv_2508_12717.psiDen_phiDen`, `Papers.arxiv_2508_12717.phiDen_injective`,
  `Papers.arxiv_2508_12717.phiDen_bijective`, `Papers.arxiv_2508_12717.phiDenEquiv`,
  `Papers.arxiv_2508_12717.phiDenEquiv_apply`,
  `Papers.arxiv_2508_12717.phiDenEquiv_symm_apply`, `Papers.arxiv_2508_12717.phiDen_psiDen`:
  inverse map $\psi_{m+1}^{\mathrm{den}}$, bijectivity, and bundled equivalence.
* `Papers.arxiv_2508_12717.symm_last_phiDen_case1`,
  `Papers.arxiv_2508_12717.symm_last_lt_maxCriticalNonGGapVal_phiDen_case2`,
  `Papers.arxiv_2508_12717.maxCriticalNonGGapVal_phiDen_case2`,
  `Papers.arxiv_2508_12717.maxCriticalNonGGapVal_le_symm_last_phiDen_case3`: critical
  non-excedance letter characterizations across the three cases.
* `Papers.arxiv_2508_12717.excedanceSet_phiDen_le`,
  `Papers.arxiv_2508_12717.excedanceSet_phiDen_gt`,
  `Papers.arxiv_2508_12717.excedanceSet_phiDen`,
  `Papers.arxiv_2508_12717.excedanceCount_phiDen`,
  `Papers.arxiv_2508_12717.denert_phiDen`, `Papers.arxiv_2508_12717.newBijection_denert`,
  `Papers.arxiv_2508_12717.excedanceCount_denert_isEulerMahonian`,
  `Papers.arxiv_2508_12717.denert_isMahonian`:
  update identities and bijective proof of Denert's conjecture.
* `Papers.arxiv_2508_12717.section1_denert_example`,
  `Papers.arxiv_2508_12717.section1_rLevel_example`,
  `Papers.arxiv_2508_12717.example_case2_phiDen`,
  `Papers.arxiv_2508_12717.example_case3_phiDen`: Section 1 and Section 2 concrete examples.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`:
  - Section 1 inline examples (lines 213--215 and 270--292): `section1_denert_example`,
    `section1_rLevel_example`.
  - `\label{section-new-proof}`, `\label{lemma:bijection}` (including line 730 $z < a = e_d$):
    `phiDen`, `psiDen`, `phiDenEquiv`, `symm_last_phiDen_case1`,
    `symm_last_lt_maxCriticalNonGGapVal_phiDen_case2`, `maxCriticalNonGGapVal_phiDen_case2`,
    `maxCriticalNonGGapVal_le_symm_last_phiDen_case3`, `excedanceSet_phiDen`,
    `excedanceCount_phiDen`, `denert_phiDen`, `newBijection_denert`,
    `excedanceCount_denert_isEulerMahonian`, `denert_isMahonian`.
  - `\label{example-Case2}` (`\label{Fig_exm_1}`, lines 511--546) and `\label{example-Case3}`
    (`\label{Fig_exm_2}`, lines 553--575): `example_case2_phiDen`, `example_case3_phiDen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Section 2: The bijection $\phi_n^{\mathrm{den}}$ and $\psi_n^{\mathrm{den}}$ -/

section DenertMap

private lemma list_getElem_congr {α : Type*} {L₁ L₂ : List α} {i₁ i₂ : ℕ}
    (hL : L₁ = L₂) (hi : i₁ = i₂) (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length) :
    L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
  subst hL; subst hi; rfl

/-- The forward bijection
$\phi_{m+1}^{\mathrm{den}} : \mathfrak{S}_m \times \mathrm{Fin}\ (m + 1) \to \mathfrak{S}_{m+1}$
in $0$-indexed coordinates, obtained as `phiGapLevelDen 1 1 m`. -/
def phiDen (m : ℕ) (σ : Perm (Fin m)) (c : Fin (m + 1)) : Perm (Fin (m + 1)) :=
  phiGapLevelDen 1 1 m σ c

/-- Definitional expansion of `phiDen`. -/
lemma phiDen_def (m : ℕ) (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    phiDen m σ c = phiGapLevelDen 1 1 m σ c := rfl

/-- Case 1 specialization of `phiDen` when `(c : ℕ) = 0`: appends `Fin.last m` at the end via
`insertMaxPerm (Fin.last m) σ`. -/
theorem phiDen_case1 {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc : (c : ℕ) = 0) :
    phiDen m σ c = insertMaxPerm (Fin.last m) σ := by
  have hc_lt : (c : ℕ) < 1 := by omega
  have hrev : c.rev = Fin.last m := Fin.ext (by simp [Fin.val_rev, hc])
  rw [phiDen_def, phiGapLevelDen_case1 σ hc_lt, hrev]

/-- Case 2 specialization of `phiDen` when `1 ≤ (c : ℕ)` and `(c : ℕ) ≤ σ.excedanceCount`. -/
theorem phiDen_case2 {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc1 : 1 ≤ (c : ℕ)) (hc2 : (c : ℕ) ≤ σ.excedanceCount) :
    phiDen m σ c =
      let P := σ.excedanceSet
      let s := σ.excedanceCount
      let ed := ((P.image σ).sort (· ≤ ·))[s - (c : ℕ)]'(by
        rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective, ← excedanceCount_def]
        omega)
      let B := P.filter fun i : Fin m ↦ i < ed ∧ ed ≤ σ i
      let Qright := Pᶜ.filter fun i : Fin m ↦ ed ≤ i
      let Bcast := (sortedByValPosList σ B).map Fin.castSucc
      let Qcast := (sortedPosList Qright).map Fin.castSucc
      (insertMaxPerm (Fin.last m) σ * (Bcast ++ [Fin.last m]).formPerm) *
        (Qcast ++ [Fin.last m]).reverse.formPerm := by
  have hP : σ.gGapLevelExcedanceLetterPos 1 1 = σ.excedanceSet := by
    rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one]
  have hc2' : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 := by
    rw [hP, ← excedanceCount_def]; omega
  rw [phiDen_def, phiGapLevelDen_case2 le_rfl σ hc1 hc2']
  dsimp only
  have hed :
      (((σ.gGapLevelExcedanceLetterPos 1 1).image σ).sort (· ≤ ·))[
          (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 - 1 - (c : ℕ)]'(by
            rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; omega) =
        ((σ.excedanceSet.image σ).sort (· ≤ ·))[σ.excedanceCount - (c : ℕ)]'(by
          rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective,
            ← excedanceCount_def]
          omega) :=
    list_getElem_congr (by rw [hP]) (by rw [hP, ← excedanceCount_def]; omega) _ _
  have hB :
      (σ.gGapLevelExcedanceLetterPos 1 1).filter (fun i : Fin m ↦
          (i : ℕ) < ((((σ.gGapLevelExcedanceLetterPos 1 1).image σ).sort (· ≤ ·))[
            (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 - 1 - (c : ℕ)]'(by
              rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; omega) : ℕ) +
            1 - 1 ∧
          (((σ.gGapLevelExcedanceLetterPos 1 1).image σ).sort (· ≤ ·))[
            (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 - 1 - (c : ℕ)]'(by
              rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; omega) ≤
            σ i) =
        σ.excedanceSet.filter fun i : Fin m ↦
          i < ((σ.excedanceSet.image σ).sort (· ≤ ·))[σ.excedanceCount - (c : ℕ)]'(by
            rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective,
              ← excedanceCount_def]
            omega) ∧
          ((σ.excedanceSet.image σ).sort (· ≤ ·))[σ.excedanceCount - (c : ℕ)]'(by
            rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective,
              ← excedanceCount_def]
            omega) ≤ σ i := by
    ext i
    simp only [Finset.mem_filter]
    rw [hed, hP]
    simp only [Nat.add_sub_cancel, Fin.lt_def]
  have hQ :
      (σ.gGapLevelExcedanceLetterPos 1 1)ᶜ.filter (fun i : Fin m ↦
          ((((σ.gGapLevelExcedanceLetterPos 1 1).image σ).sort (· ≤ ·))[
            (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 - 1 - (c : ℕ)]'(by
              rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective]; omega) : ℕ) +
            1 - 1 ≤ (i : ℕ)) =
        σ.excedanceSetᶜ.filter fun i : Fin m ↦
          ((σ.excedanceSet.image σ).sort (· ≤ ·))[σ.excedanceCount - (c : ℕ)]'(by
            rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective,
              ← excedanceCount_def]
            omega) ≤ i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl]
    rw [hed, hP]
    simp only [Nat.add_sub_cancel, Fin.le_def]
  rw [hB, hQ]

/-- Case 3 specialization of `phiDen` when `σ.excedanceCount < (c : ℕ)`. -/
theorem phiDen_case3 {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : σ.excedanceCount < (c : ℕ)) :
    phiDen m σ c =
      let d0 := (c : ℕ) - σ.excedanceCount - 1
      let Qtail := (sortedPosList σ.excedanceSetᶜ).drop d0
      insertMaxPerm (Fin.last m) σ *
        (Qtail.map Fin.castSucc ++ [Fin.last m]).reverse.formPerm := by
  have hP : σ.gGapLevelExcedanceLetterPos 1 1 = σ.excedanceSet := by
    rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one]
  have hc' : (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 ≤ (c : ℕ) := by
    rw [hP, ← excedanceCount_def]; omega
  rw [phiDen_def, phiGapLevelDen_case3 le_rfl σ hc']
  simp_rw [hP, ← excedanceCount_def]

/-- The explicit inverse map
$\psi_{m+1}^{\mathrm{den}} : \mathfrak{S}_{m+1} \to \mathfrak{S}_m \times \mathrm{Fin}\ (m + 1)$
to `phiDen m`, obtained as `psiGapLevelDen 1 1 m`. -/
def psiDen (m : ℕ) (w : Perm (Fin (m + 1))) : Perm (Fin m) × Fin (m + 1) :=
  psiGapLevelDen 1 1 m w

/-- Definitional expansion of `psiDen`. -/
lemma psiDen_def (m : ℕ) (w : Perm (Fin (m + 1))) :
    psiDen m w = psiGapLevelDen 1 1 m w := rfl

/-- Left-inverse property of `psiDen` with respect to `phiDen`. -/
theorem psiDen_phiDen {m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    psiDen m (phiDen m σ c) = (σ, c) := by
  rw [psiDen_def, phiDen_def]
  exact psiGapLevelDen_phiGapLevelDen (g := 1) (h := 1) le_rfl (Nat.le_add_left 1 m) σ c

/-- Injectivity of `Function.uncurry (phiDen m)`. -/
theorem phiDen_injective {m : ℕ} :
    Function.Injective (Function.uncurry (phiDen m)) := by
  intro ⟨σ₁, c₁⟩ ⟨σ₂, c₂⟩ heq
  have h1 := congrArg (psiDen m) heq
  simpa only [Function.uncurry_apply_pair, psiDen_phiDen] using h1

/-- Bijectivity of `Function.uncurry (phiDen m)`. -/
theorem phiDen_bijective {m : ℕ} :
    Function.Bijective (Function.uncurry (phiDen m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨phiDen_injective, ?_⟩
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    mul_comm, Nat.factorial_succ]

/-- Bundled equivalence `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))` realizing
$\phi_{m+1}^{\mathrm{den}}$ and its inverse $\psi_{m+1}^{\mathrm{den}}$. -/
noncomputable def phiDenEquiv (m : ℕ) : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) where
  toFun := Function.uncurry (phiDen m)
  invFun := psiDen m
  left_inv x := psiDen_phiDen x.1 x.2
  right_inv w := by
    obtain ⟨x, rfl⟩ := phiDen_bijective.surjective w
    exact congrArg (Function.uncurry (phiDen m)) (psiDen_phiDen x.1 x.2)

/-- Forward evaluation of `phiDenEquiv`. -/
@[simp, grind =]
theorem phiDenEquiv_apply (m : ℕ) (x : Perm (Fin m) × Fin (m + 1)) :
    phiDenEquiv m x = phiDen m x.1 x.2 := rfl

/-- Inverse evaluation of `phiDenEquiv`. -/
@[simp, grind =]
theorem phiDenEquiv_symm_apply (m : ℕ) (w : Perm (Fin (m + 1))) :
    (phiDenEquiv m).symm w = psiDen m w := rfl

/-- Right-inverse property of `phiDen` with respect to `psiDen`. -/
theorem phiDen_psiDen {m : ℕ} (w : Perm (Fin (m + 1))) :
    phiDen m (psiDen m w).1 (psiDen m w).2 = w :=
  (phiDenEquiv m).apply_symm_apply w

/-- In Case 1 (`(c : ℕ) = 0`), `phiDen m σ c` maps `Fin.last m` to `Fin.last m`, i.e.,
`(phiDen m σ c).symm (Fin.last m) = Fin.last m`. -/
theorem symm_last_phiDen_case1 {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)} (hc : (c : ℕ) = 0) :
    (phiDen m σ c).symm (Fin.last m) = Fin.last m := by
  rw [phiDen_case1 σ hc, insertMaxPerm_symm_last]

/-- In Case 2 (`1 ≤ (c : ℕ)` and `(c : ℕ) ≤ σ.excedanceCount`), the position of `Fin.last m` in
`phiDen m σ c` is strictly less than the rightmost critical non-excedance letter. -/
theorem symm_last_lt_maxCriticalNonGGapVal_phiDen_case2 {m : ℕ} (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc1 : 1 ≤ (c : ℕ)) (hc2 : (c : ℕ) ≤ σ.excedanceCount) :
    let w := phiDen m σ c
    w.symm (Fin.last m) < maxCriticalNonGGapVal (g := 1) le_rfl (Nat.succ_pos m) w := by
  intro w
  have hc2' : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 := by
    rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one, ← excedanceCount_def]
    omega
  have hcrit := maxCriticalNonGGapVal_phiGapLevelDen_case2 (g := 1) (h := 1) le_rfl
    (Nat.le_add_left 1 m) σ hc1 hc2'
  dsimp only [w]
  rw [phiDen_def]
  exact Fin.lt_def.mpr (Nat.succ_le_iff.mp hcrit.2.2.2.1)

/-- In Case 2 (`1 ≤ (c : ℕ)` and `(c : ℕ) ≤ σ.excedanceCount`), the position of `Fin.last m` in
`phiDen m σ c` is strictly less than the rightmost critical non-excedance letter, and this letter
equals the `(σ.excedanceCount - c)`-th sorted excedance-letter of `σ` embedded via `Fin.castSucc`.
-/
theorem maxCriticalNonGGapVal_phiDen_case2 {m : ℕ} (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc1 : 1 ≤ (c : ℕ)) (hc2 : (c : ℕ) ≤ σ.excedanceCount) :
    let w := phiDen m σ c
    w.symm (Fin.last m) < maxCriticalNonGGapVal (g := 1) le_rfl (Nat.succ_pos m) w ∧
      maxCriticalNonGGapVal (g := 1) le_rfl (Nat.succ_pos m) w =
        (((σ.excedanceSet.image σ).sort (· ≤ ·))[σ.excedanceCount - (c : ℕ)]'(by
          rw [Finset.length_sort, Finset.card_image_of_injective _ σ.injective,
            ← excedanceCount_def]
          omega)).castSucc := by
  intro w
  refine ⟨symm_last_lt_maxCriticalNonGGapVal_phiDen_case2 σ hc1 hc2, ?_⟩
  have hP : σ.gGapLevelExcedanceLetterPos 1 1 = σ.excedanceSet := by
    rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one]
  have hc2' : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 := by
    rw [hP, ← excedanceCount_def]; omega
  have hcrit := (maxCriticalNonGGapVal_phiGapLevelDen_case2 (g := 1) (h := 1) le_rfl
    (Nat.le_add_left 1 m) σ hc1 hc2').2.1
  dsimp only [w]
  rw [phiDen_def, hcrit, case2Ed_def]
  exact congrArg Fin.castSucc
    (list_getElem_congr (by rw [hP]) (by rw [hP, ← excedanceCount_def]; omega) _ _)

/-- In Case 3 (`σ.excedanceCount < (c : ℕ)`), the rightmost critical non-excedance letter of
`phiDen m σ c` is at most the position of `Fin.last m`, which is strictly less than `Fin.last m`.
-/
theorem maxCriticalNonGGapVal_le_symm_last_phiDen_case3 {m : ℕ} (σ : Perm (Fin m))
    {c : Fin (m + 1)} (hc : σ.excedanceCount < (c : ℕ)) :
    let w := phiDen m σ c
    maxCriticalNonGGapVal (g := 1) le_rfl (Nat.succ_pos m) w ≤ w.symm (Fin.last m) ∧
      w.symm (Fin.last m) < Fin.last m := by
  intro w
  have hc' : (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 ≤ (c : ℕ) := by
    rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one, ← excedanceCount_def]
    omega
  obtain ⟨hz_lt, hnot⟩ := phiGapLevelDen_case3_not_case2Cond (g := 1) (h := 1) le_rfl
    (Nat.le_add_left 1 m) σ hc'
  dsimp only [w]
  rw [phiDen_def]
  refine ⟨Fin.le_def.mpr ?_, Fin.lt_def.mpr ?_⟩
  · by_contra hlt
    exact hnot ⟨by omega, Nat.succ_le_succ (Nat.zero_le _)⟩
  · rw [Fin.val_last]; omega

/-- In Cases 1 and 2 (`(c : ℕ) ≤ σ.excedanceCount`), `phiDen m σ c` preserves the excedance
finset under `Fin.castSuccEmb`. -/
theorem excedanceSet_phiDen_le {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : (c : ℕ) ≤ σ.excedanceCount) :
    (phiDen m σ c).excedanceSet = σ.excedanceSet.map Fin.castSuccEmb := by
  have hP : ∀ {n : ℕ} (τ : Perm (Fin n)), τ.excedanceSet = τ.gGapLevelExcedanceLetterPos 1 1 :=
    fun τ ↦ by rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one]
  have hc' : (c : ℕ) < (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 := by
    rw [← hP σ, ← excedanceCount_def]; omega
  rw [hP (phiDen m σ c), hP σ, phiDen_def]
  exact gGapLevelExcedanceLetterPos_phiGapLevelDen_lt (g := 1) (h := 1) le_rfl
    (Nat.le_add_left 1 m) σ hc'

/-- In Case 3 (`σ.excedanceCount < (c : ℕ)`), `phiDen m σ c` adjoins the
`((c : ℕ) - σ.excedanceCount - 1)`-th non-excedance position of `σ` (embedded via
`Fin.castSucc`) to `σ.excedanceSet.map Fin.castSuccEmb`. -/
theorem excedanceSet_phiDen_gt {m : ℕ} (σ : Perm (Fin m)) {c : Fin (m + 1)}
    (hc : σ.excedanceCount < (c : ℕ)) :
    (phiDen m σ c).excedanceSet =
      insert ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
        rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
        have := Nat.le_of_lt_succ c.isLt
        omega)).castSucc
        (σ.excedanceSet.map Fin.castSuccEmb) := by
  have hP : ∀ {n : ℕ} (τ : Perm (Fin n)), τ.gGapLevelExcedanceLetterPos 1 1 = τ.excedanceSet :=
    fun τ ↦ by rw [gGapLevelExcedanceLetterPos_one_right, rExcedanceSet_one]
  have hc' : (σ.gGapLevelExcedanceLetterPos 1 1).card + 1 ≤ (c : ℕ) := by
    rw [hP σ, ← excedanceCount_def]; omega
  rw [← hP (phiDen m σ c), phiDen_def,
    gGapLevelExcedanceLetterPos_phiGapLevelDen_ge (g := 1) (h := 1) le_rfl (Nat.le_add_left 1 m)
      σ hc']
  have h_get :
      (sortedPosList (σ.gGapLevelExcedanceLetterPos 1 1)ᶜ)[
          (c : ℕ) - (σ.gGapLevelExcedanceLetterPos 1 1).card - 1]'(by
            rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin]
            have := Nat.le_of_lt_succ c.isLt; omega) =
        (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have := Nat.le_of_lt_succ c.isLt; omega) :=
    list_getElem_congr (by rw [hP σ]) (by rw [hP σ, ← excedanceCount_def]) _ _
  rw [h_get, hP σ]

/-- Unified excedance-finset update equation for `phiDen`. -/
theorem excedanceSet_phiDen {m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).excedanceSet =
      if hc : (c : ℕ) ≤ σ.excedanceCount then
        σ.excedanceSet.map Fin.castSuccEmb
      else
        insert ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have := Nat.le_of_lt_succ c.isLt
          omega)).castSucc
          (σ.excedanceSet.map Fin.castSuccEmb) := by
  by_cases hc : (c : ℕ) ≤ σ.excedanceCount
  · rw [dite_eq_left hc]; exact excedanceSet_phiDen_le σ hc
  · rw [dite_eq_right hc]; exact excedanceSet_phiDen_gt σ (not_le.mp hc)

/-- Excedance-count update equation for `phiDen`. -/
theorem excedanceCount_phiDen {m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).excedanceCount =
      if (c : ℕ) ≤ σ.excedanceCount then σ.excedanceCount else σ.excedanceCount + 1 := by
  rw [excedanceCount_def]
  by_cases hc : (c : ℕ) ≤ σ.excedanceCount
  · rw [ite_eq_left hc, excedanceSet_phiDen_le σ hc, Finset.card_map, ← excedanceCount_def]
  · rw [ite_eq_right hc, excedanceSet_phiDen_gt σ (not_le.mp hc)]
    have hnot :
        ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have := Nat.le_of_lt_succ c.isLt
          omega)).castSucc ∉ σ.excedanceSet.map Fin.castSuccEmb := by
      rw [Finset.mem_map]
      rintro ⟨i, hi, heq⟩
      have hi' : i ∈ σ.excedanceSetᶜ :=
        (mem_sortedPosList_iff σ.excedanceSetᶜ i).mp
          ((Fin.castSucc_inj.mp heq) ▸ List.getElem_mem _)
      exact Finset.mem_compl.mp hi' hi
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ← excedanceCount_def]

/-- Exact Denert-statistic shift under `phiDen`: `(phiDen m σ c).denert = σ.denert + (c : ℕ)`. -/
theorem denert_phiDen {m : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).denert = σ.denert + (c : ℕ) := by
  have hden : ∀ {n : ℕ} (τ : Perm (Fin n)), τ.denert = τ.gGapLevelDenert 1 1 := fun τ ↦ by
    rw [gGapLevelDenert_one_right, rDenert_one]
  rw [hden (phiDen m σ c), hden σ, phiDen_def]
  exact gGapLevelDenert_phiGapLevelDen (g := 1) (h := 1) le_rfl (Nat.le_add_left 1 m) σ c

/-- For every `m : ℕ`, there exists a bijection `Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1))`
realizing the exact `excedanceSet` and `denert` update equations (witnessed by `phiDenEquiv m`). -/
theorem newBijection_denert (m : ℕ) :
    ∃ φ : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)),
      ∀ (σ : Perm (Fin m)) (c : Fin (m + 1)),
        (φ (σ, c)).excedanceSet =
          (if hc : (c : ℕ) ≤ σ.excedanceCount then
            σ.excedanceSet.map Fin.castSuccEmb
          else
            insert ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
              rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
              have := Nat.le_of_lt_succ c.isLt
              omega)).castSucc
              (σ.excedanceSet.map Fin.castSuccEmb)) ∧
        (φ (σ, c)).denert = σ.denert + (c : ℕ) :=
  ⟨phiDenEquiv m, fun σ c ↦ ⟨excedanceSet_phiDen σ c, denert_phiDen σ c⟩⟩

/-- **Denert's conjecture**: the pair `(excedanceCount, denert)` is Euler--Mahonian. -/
theorem excedanceCount_denert_isEulerMahonian :
    IsEulerMahonian (fun _ σ ↦ (σ.excedanceCount, σ.denert)) := by
  refine isEulerMahonian_of_step_bijection (fun _ σ ↦ (σ.excedanceCount, σ.denert))
    (fun σ ↦ by simp [denert_zero])
    (fun σ ↦ by simp [Subsingleton.elim σ 1, denert_one])
    (fun n _ ↦ ⟨phiDenEquiv n, fun σ c ↦ ?_⟩)
  simp only [phiDenEquiv_apply, Nat.lt_succ_iff]
  exact ⟨excedanceCount_phiDen σ c, denert_phiDen σ c⟩

/-- Denert's statistic `denert` is Mahonian over `Perm (Fin n)` for every `n : ℕ`. -/
theorem denert_isMahonian : IsMahonian (fun _ σ ↦ σ.denert) := by
  have heq : (fun (n : ℕ) (σ : Perm (Fin n)) ↦ σ.denert) =
      fun _ σ ↦ σ.gGapLevelDenert 1 1 := by
    ext n σ
    rw [gGapLevelDenert_one_right, rDenert_one]
  rw [heq]
  exact gGapLevelDenert_isMahonian le_rfl le_rfl

end DenertMap

/-! ### Section 1 and Section 2 concrete examples -/

section Examples

private lemma sortedPosList_eq_of_toFinset {m : ℕ} {S : Finset (Fin m)} {L : List (Fin m)}
    (hS : S = L.toFinset) (hpw : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) :
    sortedPosList S = L := by
  rw [sortedPosList_def, hS]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

private lemma sortedByValPosList_eq_of_toFinset {m : ℕ} {σ : Perm (Fin m)} {S : Finset (Fin m)}
    {V L : List (Fin m)} (hV : S.image σ = V.toFinset) (hpw : V.Pairwise (· ≤ ·))
    (hnd : V.Nodup) (hmap : V.map σ.symm = L) :
    sortedByValPosList σ S = L := by
  rw [sortedByValPosList_def, hV, (List.toFinset_sort (· ≤ ·) hnd).mpr hpw, hmap]

/-- Evaluation of `excedanceSet` and `denert` on
`σ = ofWord [6, 0, 4, 3, 8, 1, 5, 2, 7] (by decide) : Perm (Fin 9)` ($715492638$ in $1$-indexed
one-line notation). -/
theorem section1_denert_example :
    let σ : Perm (Fin 9) := ofWord [6, 0, 4, 3, 8, 1, 5, 2, 7] (by decide)
    σ.excedanceSet = {0, 2, 4} ∧ σ.denert = 13 := by
  intro σ
  refine ⟨by decide, ?_⟩
  simp only [denert_def, Finset.inversions_eq_filter]
  decide

/-- Evaluation of `rLevelExcedanceCount 1..6`, `rLevelExcedanceLetterPos 3`, `rLevelDenert 3`,
`rLevelExcedanceLetterPos 6`, and `rLevelDenert 6` on
`σ = ofWord [1, 6, 0, 4, 5, 3, 2] (by decide) : Perm (Fin 7)` ($2715643$ in $1$-indexed one-line
notation). -/
theorem section1_rLevel_example :
    let σ : Perm (Fin 7) := ofWord [1, 6, 0, 4, 5, 3, 2] (by decide)
    σ.rLevelExcedanceCount 1 = 4 ∧ σ.rLevelExcedanceCount 2 = 3 ∧
      σ.rLevelExcedanceCount 3 = 2 ∧ σ.rLevelExcedanceCount 4 = 2 ∧
      σ.rLevelExcedanceCount 5 = 1 ∧ σ.rLevelExcedanceCount 6 = 0 ∧
      σ.rLevelExcedanceLetterPos 3 = {1, 3, 4} ∧ σ.rLevelDenert 3 = 15 ∧
      σ.rLevelExcedanceLetterPos 6 = {1, 4} ∧ σ.rLevelDenert 6 = 12 := by
  intro σ
  simp only [rLevelDenert_def, Finset.inversions_eq_filter]
  decide

/-- Concrete Case 2 evaluation of `phiDen 14 σ 6` and inverse recovery `psiDen 14` on
`σ = ofWord [2, 9, 0, 13, 6, 1, 7, 8, 4, 3, 12, 5, 11, 10] (by decide) : Perm (Fin 14)`
($3\ 10\ 1\ 14\ 7\ 2\ 8\ 9\ 5\ 4\ 13\ 6\ 12\ 11$ in $1$-indexed notation). -/
theorem example_case2_phiDen :
    let σ : Perm (Fin 14) :=
      ofWord [2, 9, 0, 13, 6, 1, 7, 8, 4, 3, 12, 5, 11, 10] (by decide)
    σ.excedanceCount = 7 ∧
      (phiDen 14 σ 6).toWord = [2, 13, 0, 14, 9, 1, 7, 8, 6, 4, 12, 3, 5, 11, 10] ∧
      (phiDen 14 σ 6).excedanceCount = 7 ∧
      (phiDen 14 σ 6).denert = σ.denert + 6 ∧
      psiDen 14 (phiDen 14 σ 6) = (σ, 6) := by
  intro σ
  have hexc : σ.excedanceCount = 7 := by decide
  have hw : (phiDen 14 σ 6).toWord = [2, 13, 0, 14, 9, 1, 7, 8, 6, 4, 12, 3, 5, 11, 10] := by
    have hsortP : (σ.excedanceSet.image σ).sort (· ≤ ·) = [2, 6, 7, 8, 9, 12, 13] := by
      rw [show σ.excedanceSet.image σ =
        ([2, 6, 7, 8, 9, 12, 13] : List (Fin 14)).toFinset by decide]
      exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
    rw [phiDen_case2 σ (by decide) (by rw [hexc]; decide)]
    dsimp only
    simp_rw [hsortP, hexc]
    have hB : sortedByValPosList σ
        (σ.excedanceSet.filter fun i : Fin 14 ↦
          i < [2, 6, 7, 8, 9, 12, 13][7 - ((6 : Fin 15) : ℕ)] ∧
            [2, 6, 7, 8, 9, 12, 13][7 - ((6 : Fin 15) : ℕ)] ≤ σ i) = [4, 1, 3] :=
      sortedByValPosList_eq_of_toFinset (V := [6, 9, 13])
        (by decide) (by decide) (by decide) (by decide)
    have hQ : sortedPosList (σ.excedanceSetᶜ.filter fun i : Fin 14 ↦
        [2, 6, 7, 8, 9, 12, 13][7 - ((6 : Fin 15) : ℕ)] ≤ i) = [8, 9, 11, 12, 13] :=
      sortedPosList_eq_of_toFinset (by decide) (by decide) (by decide)
    rw [hB, hQ]
    decide
  have hexc_w : (phiDen 14 σ 6).excedanceCount = 7 := by
    rw [excedanceCount_phiDen, hexc]; decide
  exact ⟨hexc, hw, hexc_w, denert_phiDen σ 6, psiDen_phiDen σ 6⟩

/-- Concrete Case 3 evaluation of `phiDen 14 σ 9` and inverse recovery `psiDen 14` on
`σ = ofWord [2, 9, 0, 13, 6, 1, 7, 8, 4, 3, 12, 5, 11, 10] (by decide) : Perm (Fin 14)`
($3\ 10\ 1\ 14\ 7\ 2\ 8\ 9\ 5\ 4\ 13\ 6\ 12\ 11$ in $1$-indexed notation). -/
theorem example_case3_phiDen :
    let σ : Perm (Fin 14) :=
      ofWord [2, 9, 0, 13, 6, 1, 7, 8, 4, 3, 12, 5, 11, 10] (by decide)
    (phiDen 14 σ 9).toWord = [2, 9, 0, 13, 6, 14, 7, 8, 1, 4, 12, 3, 5, 11, 10] ∧
      (phiDen 14 σ 9).excedanceCount = 8 ∧
      (phiDen 14 σ 9).denert = σ.denert + 9 ∧
      psiDen 14 (phiDen 14 σ 9) = (σ, 9) := by
  intro σ
  have hexc : σ.excedanceCount = 7 := by decide
  have hw : (phiDen 14 σ 9).toWord = [2, 9, 0, 13, 6, 14, 7, 8, 1, 4, 12, 3, 5, 11, 10] := by
    have hQ : sortedPosList σ.excedanceSetᶜ = [2, 5, 8, 9, 11, 12, 13] :=
      sortedPosList_eq_of_toFinset (by decide) (by decide) (by decide)
    rw [phiDen_case3 σ (by rw [hexc]; decide)]
    dsimp only
    rw [hexc, hQ]
    decide
  have hexc_w : (phiDen 14 σ 9).excedanceCount = 8 := by
    rw [excedanceCount_phiDen, hexc]; decide
  exact ⟨hw, hexc_w, denert_phiDen σ 9, psiDen_phiDen σ 9⟩

end Examples

end Papers.arxiv_2508_12717
