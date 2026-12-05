module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14788.DualGarnir
public import Papers.arxiv_2508_14788.MultilinearSpaces
public import Papers.arxiv_2508_14788.Tableaux

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Group
import Papers.arxiv_2508_14788.CosetReps

/-!
# Dual Garnir Relations Lie in the Kernel of the Wedge Map

Proof that every dual Garnir relation (and hence every dual snake relation) evaluates to zero
under `wedgeMap : LowerSymPowerSpace R μ V →ₗ[R] ExtPowerSpace R μ V`, establishing the
inclusions `dualSnakeSubmodule b μ ≤ dualGarnirSubmodule b μ ≤ LinearMap.ker (wedgeMap R μ V)`,
under standard Lean axioms.

## Main declarations

* `wedgeMap_dualGarnirRel_eq_zero`: every dual Garnir relation `dualGarnirRel b t A B` lies in the
  kernel of `wedgeMap R μ V`.
* `wedgeMap_dualSnakeRel_eq_zero`: every dual snake relation `dualSnakeRel b t i j j'` lies in
  the kernel of `wedgeMap R μ V`.
* `dualGarnirSubmodule_le_ker_wedgeMap`:
  `dualGarnirSubmodule b μ ≤ LinearMap.ker (wedgeMap R μ V)`.
* `dualSnakeSubmodule_le_ker_wedgeMap`:
  `dualSnakeSubmodule b μ ≤ LinearMap.ker (wedgeMap R μ V)`.

## Source correspondence

Formalizes Proposition 5.2 (`prop:row_Garnir_relations_evaluate_to_zero`) of `arXiv:2508.14788`,
following the paper's double-coset, subgroup-tower, commuting-product, pigeonhole, and
column-transposition involution proof via Lemma 5.1 (`CosetReps.lean`), together with its
immediate corollaries for dual snake relations and the submodules they span.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram

/-! ### Subgroup and conjugation helpers -/

private theorem stabTableau_placeAct_eq_conjSubgroup {μ : YoungDiagram} {ι : Type*}
    (t : Tableau μ ι) (τ : Perm (Cell μ)) :
    stabTableau (placeAct t τ) = conjSubgroup (stabTableau t) τ := by
  ext σ
  rw [mem_stabTableau_placeAct, mem_conjSubgroup]

private theorem rowPermsIn_sup_eq_RPP_inf_prodSupport {μ : YoungDiagram}
    {C Z : Finset (Cell μ)} (hCZ : Disjoint C Z) :
    rowPermsIn μ C ⊔ rowPermsIn μ Z = RPP μ ⊓ prodSupportSubgroup C Z := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rw [rowPermsIn_def, prodSupportSubgroup_def]
      exact le_inf inf_le_left (inf_le_right.trans le_sup_left)
    · rw [rowPermsIn_def, prodSupportSubgroup_def]
      exact le_inf inf_le_left (inf_le_right.trans le_sup_right)
  · intro σ hσ
    obtain ⟨hσ_RPP, hσ_prod⟩ := Subgroup.mem_inf.mp hσ
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_prodSupportSubgroup_iff_exists hCZ).mp hσ_prod
    have ha_RPP : a ∈ RPP μ := by
      rw [mem_RPP] at hσ_RPP ⊢
      intro x
      by_cases hx : x ∈ C
      · have hxZ : x ∉ Z := Finset.disjoint_left.mp hCZ hx
        have hbx : b x = x := mem_supportPermSubgroup.mp hb x hxZ
        have heq : a x = (a * b) x := by simp [Perm.mul_apply, hbx]
        rw [heq]
        exact hσ_RPP x
      · rw [mem_supportPermSubgroup.mp ha x hx]
    have hb_RPP : b ∈ RPP μ := by
      rw [mem_RPP] at hσ_RPP ⊢
      intro x
      by_cases hx : x ∈ Z
      · have hbxZ : b x ∈ Z := supportPermSubgroup_apply_mem hb hx
        have hbxC : b x ∉ C := Finset.disjoint_right.mp hCZ hbxZ
        have habx : a (b x) = b x := mem_supportPermSubgroup.mp ha (b x) hbxC
        have heq : b x = (a * b) x := by simp [Perm.mul_apply, habx]
        rw [heq]
        exact hσ_RPP x
      · rw [mem_supportPermSubgroup.mp hb x hx]
    have ha_row : a ∈ rowPermsIn μ C := by
      rw [rowPermsIn_def]
      exact ⟨ha_RPP, ha⟩
    have hb_row : b ∈ rowPermsIn μ Z := by
      rw [rowPermsIn_def]
      exact ⟨hb_RPP, hb⟩
    exact (rowPermsIn μ C ⊔ rowPermsIn μ Z).mul_mem
      (Subgroup.mem_sup_left ha_row) (Subgroup.mem_sup_right hb_row)

private theorem rstab_inf_prodSupport_eq {μ : YoungDiagram} {ι : Type*}
    (u : Tableau μ ι) (C : Finset (Cell μ)) :
    rstab u ⊓ prodSupportSubgroup C Cᶜ =
      stabTableau u ⊓ (rowPermsIn μ C ⊔ rowPermsIn μ Cᶜ) := by
  rw [rowPermsIn_sup_eq_RPP_inf_prodSupport disjoint_compl_right, rstab_def, inf_assoc]

private theorem conjSubgroup_inf_rowPermsIn_eq_of_mem_support {μ : YoungDiagram}
    {C Z : Finset (Cell μ)} (hCZ : Disjoint C Z) (H : Subgroup (Perm (Cell μ)))
    {τ : Perm (Cell μ)} (hτ : τ ∈ supportPermSubgroup C) :
    conjSubgroup H τ ⊓ rowPermsIn μ Z = H ⊓ rowPermsIn μ Z := by
  ext σ
  simp only [Subgroup.mem_inf, mem_conjSubgroup]
  constructor <;> rintro ⟨h1, h2⟩
  · have hσZ : σ ∈ supportPermSubgroup Z := by
      rw [rowPermsIn_def] at h2
      exact h2.2
    have hcomm : τ * σ = σ * τ := (supportPermSubgroup_disjoint_commute hCZ hτ hσZ).eq
    rw [hcomm, mul_inv_cancel_right] at h1
    exact ⟨h1, h2⟩
  · have hσZ : σ ∈ supportPermSubgroup Z := by
      rw [rowPermsIn_def] at h2
      exact h2.2
    have hcomm : τ * σ = σ * τ := (supportPermSubgroup_disjoint_commute hCZ hτ hσZ).eq
    rw [hcomm, mul_inv_cancel_right]
    exact ⟨h1, h2⟩

private theorem conjSubgroup_inf_support_inf_rowPermsIn {μ : YoungDiagram}
    (C : Finset (Cell μ)) (H : Subgroup (Perm (Cell μ)))
    {τ : Perm (Cell μ)} (hτ : τ ∈ supportPermSubgroup C) :
    conjSubgroup (H ⊓ supportPermSubgroup C) τ ⊓ rowPermsIn μ C =
      conjSubgroup H τ ⊓ rowPermsIn μ C := by
  ext σ
  simp only [Subgroup.mem_inf, mem_conjSubgroup]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hσC : σ ∈ supportPermSubgroup C := by
      rw [rowPermsIn_def] at h2
      exact h2.2
    exact ⟨⟨h1, (supportPermSubgroup C).mul_mem ((supportPermSubgroup C).mul_mem hτ hσC)
      ((supportPermSubgroup C).inv_mem hτ)⟩, h2⟩

/-! ### Pigeonhole and column-transposition involution -/

private theorem exists_same_col_image_of_card_gt_rowLen {μ : YoungDiagram}
    {i i' : ℕ} (hii' : i < i') {A B : Finset (Cell μ)}
    (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hcard : μ.rowLen i < A.card + B.card) {ρ : Perm (Cell μ)} (hρ : ρ ∈ RPP μ) :
    ∃ a ∈ A, ∃ c ∈ B, (ρ a).1.2 = (ρ c).1.2 := by
  let colOf : Cell μ → ℕ := fun x ↦ (ρ x).1.2
  have hA_sub : A.image colOf ⊆ Finset.range (μ.rowLen i) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    have ha_row : a.1.1 = i := mem_rowBoxes.mp (hA ha)
    have hρa_row : (ρ a).1.1 = i := (mem_RPP.mp hρ a).trans ha_row
    have hlt : (ρ a).1.2 < μ.rowLen (ρ a).1.1 := μ.mem_iff_lt_rowLen.mp (ρ a).2
    exact Finset.mem_range.mpr (hρa_row ▸ hlt)
  have hB_sub : B.image colOf ⊆ Finset.range (μ.rowLen i) := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    have hc_row : c.1.1 = i' := mem_rowBoxes.mp (hB hc)
    have hρc_row : (ρ c).1.1 = i' := (mem_RPP.mp hρ c).trans hc_row
    have hlt : (ρ c).1.2 < μ.rowLen i' := hρc_row ▸ μ.mem_iff_lt_rowLen.mp (ρ c).2
    have hle : μ.rowLen i' ≤ μ.rowLen i := μ.rowLen_anti i i' (le_of_lt hii')
    exact Finset.mem_range.mpr (lt_of_lt_of_le hlt hle)
  have hA_inj : Set.InjOn colOf (A : Set (Cell μ)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hrow₁ : (ρ a₁).1.1 = i := (mem_RPP.mp hρ a₁).trans (mem_rowBoxes.mp (hA ha₁))
    have hrow₂ : (ρ a₂).1.1 = i := (mem_RPP.mp hρ a₂).trans (mem_rowBoxes.mp (hA ha₂))
    exact ρ.injective (Subtype.ext (Prod.ext (hrow₁.trans hrow₂.symm) heq))
  have hB_inj : Set.InjOn colOf (B : Set (Cell μ)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hrow₁ : (ρ c₁).1.1 = i' := (mem_RPP.mp hρ c₁).trans (mem_rowBoxes.mp (hB hc₁))
    have hrow₂ : (ρ c₂).1.1 = i' := (mem_RPP.mp hρ c₂).trans (mem_rowBoxes.mp (hB hc₂))
    exact ρ.injective (Subtype.ext (Prod.ext (hrow₁.trans hrow₂.symm) heq))
  have hnot_disj : ¬ Disjoint (A.image colOf) (B.image colOf) := by
    intro hdisj
    have hle := Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hA_inj,
      Finset.card_image_of_injOn hB_inj, Finset.card_range] at hle
    omega
  obtain ⟨k, hkA, hkB⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨a, ha, hka⟩ := Finset.mem_image.mp hkA
  obtain ⟨c, hc, hkc⟩ := Finset.mem_image.mp hkB
  exact ⟨a, ha, c, hc, hka.trans hkc.symm⟩

private theorem inv_mul_swap_mul {α : Type*} [DecidableEq α] (ρ : Perm α) (a c : α) :
    ρ⁻¹ * Equiv.swap a c * ρ = Equiv.swap (ρ⁻¹ a) (ρ⁻¹ c) := by
  ext x
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hxa : x = ρ⁻¹ a
  · subst hxa
    simp
  · by_cases hxc : x = ρ⁻¹ c
    · subst hxc
      have hca : c ≠ a := fun h ↦ hxa (by rw [h])
      simp [hca]
    · have h1 : ρ x ≠ a := fun h ↦ hxa (by rw [← h]; exact (Equiv.symm_apply_apply ρ x).symm)
      have h2 : ρ x ≠ c := fun h ↦ hxc (by rw [← h]; exact (Equiv.symm_apply_apply ρ x).symm)
      have hxa' : x ≠ ρ.symm a := hxa
      have hxc' : x ≠ ρ.symm c := hxc
      simp [h1, h2, hxa', hxc']

private theorem swap_mem_supportPermSubgroup {μ : YoungDiagram} {C : Finset (Cell μ)}
    {a c : Cell μ} (ha : a ∈ C) (hc : c ∈ C) :
    Equiv.swap a c ∈ supportPermSubgroup C := by
  rw [mem_supportPermSubgroup]
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx (h ▸ ha)) (fun h ↦ hx (h ▸ hc))

private theorem swap_mem_CPP_of_col_eq {μ : YoungDiagram} {x y : Cell μ}
    (hcol : x.1.2 = y.1.2) : Equiv.swap x y ∈ CPP μ := by
  rw [mem_CPP]
  intro b
  by_cases hbx : b = x
  · subst hbx
    simp [hcol]
  · by_cases hby : b = y
    · subst hby
      simp [hcol]
    · simp [Equiv.swap_apply_of_ne_of_ne hbx hby]

private theorem sum_rightTransversal_colTabloid_eq_zero {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i i' : ℕ} (hii' : i < i')
    {A B : Finset (Cell μ)} (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hcard : μ.rowLen i < A.card + B.card)
    {R_C : Finset (Perm (Cell μ))}
    (hR_C : IsRightTransversalIn (stabTableau t ⊓ supportPermSubgroup (A ∪ B))
      (supportPermSubgroup (A ∪ B)) (R_C : Set _))
    {ρ : Perm (Cell μ)} (hρ : ρ ∈ RPP μ) :
    ∑ τ ∈ R_C, colTabloid b (placeAct t (τ * ρ)) = 0 := by
  classical
  let C : Finset (Cell μ) := A ∪ B
  obtain ⟨a, ha, c, hc, hcol⟩ :=
    exists_same_col_image_of_card_gt_rowLen hii' hA hB hcard ((RPP μ).inv_mem hρ)
  have hac : a ≠ c := by
    intro heq
    have hi : a.1.1 = i := mem_rowBoxes.mp (hA ha)
    have hi' : c.1.1 = i' := mem_rowBoxes.mp (hB hc)
    rw [heq] at hi
    exact ne_of_lt hii' (hi.symm.trans hi')
  have hρac : ρ⁻¹ a ≠ ρ⁻¹ c := fun h ↦ hac (ρ⁻¹.injective h)
  let ω : Perm (Cell μ) := Equiv.swap a c
  let ω' : Perm (Cell μ) := ρ⁻¹ * ω * ρ
  have hω_supp : ω ∈ supportPermSubgroup C :=
    swap_mem_supportPermSubgroup (Finset.mem_union_left B ha) (Finset.mem_union_right A hc)
  have hω_inv : ω⁻¹ = ω := Equiv.symm_swap a c
  have hω'_eq : ω' = Equiv.swap (ρ⁻¹ a) (ρ⁻¹ c) := inv_mul_swap_mul ρ a c
  have hω'_CPP : ω' ∈ CPP μ := hω'_eq ▸ swap_mem_CPP_of_col_eq hcol
  have hω'_sign : Perm.sign ω' = -1 := hω'_eq ▸ Perm.sign_swap hρac
  let g : ∀ τ ∈ R_C, Perm (Cell μ) := fun τ hτ ↦
    (hR_C.existsUnique ((supportPermSubgroup C).mul_mem (hR_C.subset hτ) hω_supp)).exists.choose
  have hg_spec : ∀ τ (hτ : τ ∈ R_C),
      g τ hτ ∈ R_C ∧ (τ * ω) * (g τ hτ)⁻¹ ∈ stabTableau t ⊓ supportPermSubgroup C := fun τ hτ ↦
    (hR_C.existsUnique ((supportPermSubgroup C).mul_mem
      (hR_C.subset hτ) hω_supp)).exists.choose_spec
  have hg_placeAct : ∀ τ (hτ : τ ∈ R_C), placeAct t (g τ hτ) = placeAct t (τ * ω) := by
    intro τ hτ
    have hstab : (τ * ω) * (g τ hτ)⁻¹ ∈ stabTableau t := (hg_spec τ hτ).2.1
    have hfac : ((τ * ω) * (g τ hτ)⁻¹) * g τ hτ = τ * ω := by group
    rw [← hfac, ← placeAct_mul, mem_stabTableau.mp hstab]
  have hg_neg : ∀ τ (hτ : τ ∈ R_C),
      colTabloid b (placeAct t (g τ hτ * ρ)) = -colTabloid b (placeAct t (τ * ρ)) := by
    intro τ hτ
    have hact : placeAct t (g τ hτ * ρ) = placeAct (placeAct t (τ * ρ)) ω' := by
      rw [← placeAct_mul, hg_placeAct τ hτ, placeAct_mul, placeAct_mul]
      congr 1
      change τ * ω * ρ = τ * ρ * (ρ⁻¹ * ω * ρ)
      group
    rw [hact, colTabloid_placeAct_of_mem_CPP b (placeAct t (τ * ρ)) hω'_CPP, hω'_sign]
    change (-1 : ℤ) • colTabloid b (placeAct t (τ * ρ)) = -colTabloid b (placeAct t (τ * ρ))
    exact neg_one_zsmul _
  have hg_fix : ∀ τ (hτ : τ ∈ R_C), g τ hτ = τ → colTabloid b (placeAct t (τ * ρ)) = 0 := by
    intro τ hτ hfix
    have hact : placeAct t τ = placeAct t (τ * ω) :=
      (congrArg (placeAct t) hfix.symm).trans (hg_placeAct τ hτ)
    have heq : placeAct t (τ * ρ) (ρ⁻¹ a) = placeAct t (τ * ρ) (ρ⁻¹ c) := by
      have h1 : placeAct t (τ * ρ) (ρ⁻¹ a) = placeAct t τ a := by
        simp [placeAct_apply, Perm.mul_apply]
      have h2 : placeAct t (τ * ρ) (ρ⁻¹ c) = placeAct t (τ * ω) a := by
        simp [placeAct_apply, Perm.mul_apply, ω]
      rw [h1, h2, hact]
    exact colTabloid_eq_zero_of_col_eq b (placeAct t (τ * ρ)) hρac hcol heq
  refine Finset.sum_involution g ?_ ?_ (fun τ hτ ↦ (hg_spec τ hτ).1) ?_
  · intro τ hτ
    rw [hg_neg τ hτ, add_neg_cancel]
  · intro τ hτ hne hfix
    exact hne (hg_fix τ hτ hfix)
  · intro τ hτ
    set τ' := g τ hτ
    have hτ' : τ' ∈ R_C := (hg_spec τ hτ).1
    have hmem : (τ * ω) * τ'⁻¹ ∈ stabTableau t ⊓ supportPermSubgroup C := (hg_spec τ hτ).2
    have hinv_mem : (τ' * ω) * τ⁻¹ ∈ stabTableau t ⊓ supportPermSubgroup C := by
      have heq : (τ' * ω) * τ⁻¹ = ((τ * ω) * τ'⁻¹)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, hω_inv, mul_assoc]
      rw [heq]
      exact (stabTableau t ⊓ supportPermSubgroup C).inv_mem hmem
    exact (hR_C.existsUnique ((supportPermSubgroup C).mul_mem (hR_C.subset hτ') hω_supp)).unique
      (hg_spec τ' hτ') ⟨hτ, hinv_mem⟩

/-! ### Per-representative expansion via tower and commuting-product factorizations -/

private theorem dualGarnirCoeff_smul_copolytabloid_eq_sum {R : Type} [CommRing R] {V ι : Type*}
    [AddCommGroup V] [Module R V] (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {A B : Finset (Cell μ)}
    {τ : Perm (Cell μ)} (hτ : τ ∈ supportPermSubgroup (A ∪ B))
    {T_χ T_ψ T_σ : Finset (Perm (Cell μ))}
    (hT_χ : IsRightTransversalIn
      (stabTableau (placeAct t τ) ⊓ rowPermsIn μ (A ∪ B))
      (rowPermsIn μ (A ∪ B)) (T_χ : Set _))
    (hT_ψ : IsRightTransversalIn
      (stabTableau t ⊓ rowPermsIn μ (A ∪ B)ᶜ)
      (rowPermsIn μ (A ∪ B)ᶜ) (T_ψ : Set _))
    (hT_σ : IsRightTransversalIn
      (rowPermsIn μ (A ∪ B) ⊔ rowPermsIn μ (A ∪ B)ᶜ)
      (RPP μ) (T_σ : Set _)) :
    (dualGarnirCoeff (placeAct t τ) A B : R) • copolytabloid b (placeAct t τ) =
      ∑ χ ∈ T_χ, ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ,
        colTabloid b (placeAct t ((τ * χ) * (ψ * σ))) := by
  let C : Finset (Cell μ) := A ∪ B
  let Z : Finset (Cell μ) := Cᶜ
  let u : Tableau μ ι := placeAct t τ
  let RC : Subgroup (Perm (Cell μ)) := rowPermsIn μ C
  let RZ : Subgroup (Perm (Cell μ)) := rowPermsIn μ Z
  let RRCZ : Subgroup (Perm (Cell μ)) := RC ⊔ RZ
  have hRRCZ_le : RRCZ ≤ RPP μ := by
    rw [show RRCZ = RPP μ ⊓ prodSupportSubgroup C Z from
      rowPermsIn_sup_eq_RPP_inf_prodSupport disjoint_compl_right]
    exact inf_le_left
  have hI_le_rstab : stabTableau u ⊓ RRCZ ≤ rstab u := by
    rw [rstab_def]
    exact inf_le_inf_left (stabTableau u) hRRCZ_le
  obtain ⟨T_r, hT_r⟩ := isRightTransversalIn_finset (rstab u) (RPP μ)
  obtain ⟨T_π, hT_π⟩ := isRightTransversalIn_finset (stabTableau u ⊓ RRCZ) (RPP μ)
  obtain ⟨T_φ, hT_φ⟩ := isRightTransversalIn_finset (stabTableau u ⊓ RRCZ) RRCZ
  let f : Perm (Cell μ) → ExtPowerSpace R μ V := fun x ↦ colTabloid b (placeAct t (τ * x))
  have hf_stab : ∀ j ∈ stabTableau u, ∀ x : Perm (Cell μ), f (j * x) = f x := by
    intro j hj x
    change colTabloid b (placeAct t (τ * (j * x))) = colTabloid b (placeAct t (τ * x))
    rw [← mul_assoc, ← placeAct_mul, ← placeAct_mul, mem_stabTableau.mp hj, placeAct_mul]
  have hstep1 :
      (dualGarnirCoeff u A B : R) • copolytabloid b u = ∑ π ∈ T_π, f π := by
    rw [Nat.cast_smul_eq_nsmul R, dualGarnirCoeff_def, rstab_inf_prodSupport_eq u C,
      copolytabloid_eq_sum_rightTransversal b u hT_r]
    have hsum_r : ∑ r ∈ T_r, colTabloid b (placeAct u r) = ∑ r ∈ T_r, f r :=
      Finset.sum_congr rfl fun r _ ↦ congrArg (colTabloid b) (placeAct_mul t τ r)
    rw [hsum_r]
    exact (sum_rightTransversal_eq_relIndex_smul hI_le_rstab (rstab_le_RPP u) hT_π hT_r
      (fun j hj x _ ↦ hf_stab j (rstab_le_stabTableau u hj) x)).symm
  have hstep2 : ∑ π ∈ T_π, f π = ∑ φ ∈ T_φ, ∑ σ ∈ T_σ, f (φ * σ) :=
    sum_rightTransversal_eq_mul_of_le inf_le_right hRRCZ_le hT_π hT_φ hT_σ
      (fun j hj x _ ↦ hf_stab j hj.1 x)
  have hstab_RZ : stabTableau u ⊓ RZ = stabTableau t ⊓ RZ := by
    rw [stabTableau_placeAct_eq_conjSubgroup t τ]
    exact conjSubgroup_inf_rowPermsIn_eq_of_mem_support disjoint_compl_right (stabTableau t) hτ
  have hT_ψ' : IsRightTransversalIn (stabTableau u ⊓ RZ) RZ (T_ψ : Set _) :=
    hstab_RZ.symm ▸ hT_ψ
  have hstep3 :
      ∑ φ ∈ T_φ, ∑ σ ∈ T_σ, f (φ * σ) =
        ∑ χ ∈ T_χ, ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ, f ((χ * ψ) * σ) :=
    sum_rightTransversal_eq_commuting_prod
      (fun x hx y hy ↦ (rowPermsIn_disjoint_commute disjoint_compl_right hx hy).eq)
      (rowPermsIn_inf_eq_bot disjoint_compl_right)
      (stab_inf_prod_rowPermsIn_eq disjoint_compl_right u)
      hT_φ hT_χ hT_ψ'
      (fun g hg φ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
        rw [mul_assoc]
        exact hf_stab g hg.1 (φ * σ))
  rw [hstep1, hstep2, hstep3]
  refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_congr rfl fun ψ _ ↦
    Finset.sum_congr rfl fun σ _ ↦ ?_
  change colTabloid b (placeAct t (τ * ((χ * ψ) * σ))) =
    colTabloid b (placeAct t ((τ * χ) * (ψ * σ)))
  rw [mul_assoc, mul_assoc]

/-! ### Main theorems: dual Garnir and dual snake relations lie in `ker (wedgeMap R μ V)` -/

section MainTheorems

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- Every dual Garnir relation evaluates to zero under `wedgeMap R μ V`. -/
theorem wedgeMap_dualGarnirRel_eq_zero (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i i' : ℕ} (hii' : i < i')
    {A B : Finset (Cell μ)} (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i')
    (hcard : μ.rowLen i < A.card + B.card) :
    wedgeMap R μ V (dualGarnirRel b t A B) = 0 := by
  classical
  let C : Finset (Cell μ) := A ∪ B
  let Z : Finset (Cell μ) := Cᶜ
  let H : Subgroup (Perm (Cell μ)) := stabTableau t
  let RC : Subgroup (Perm (Cell μ)) := rowPermsIn μ C
  let RZ : Subgroup (Perm (Cell μ)) := rowPermsIn μ Z
  let RRCZ : Subgroup (Perm (Cell μ)) := RC ⊔ RZ
  have hRC_eq : RC = prodSupportSubgroup A B :=
    rowPermsIn_union_eq_prodSupport (ne_of_lt hii') hA hB
  have hRC_le : RC ≤ supportPermSubgroup C := by
    rw [show RC = RPP μ ⊓ supportPermSubgroup C from rowPermsIn_def μ C]
    exact inf_le_right
  obtain ⟨S, hS⟩ := isDoubleTransversalIn_finset
    (H ⊓ supportPermSubgroup C) RC (supportPermSubgroup C)
  obtain ⟨R_C, hR_C⟩ := isRightTransversalIn_finset
    (H ⊓ supportPermSubgroup C) (supportPermSubgroup C)
  obtain ⟨T_ψ, hT_ψ⟩ := isRightTransversalIn_finset (H ⊓ RZ) RZ
  obtain ⟨T_σ, hT_σ⟩ := isRightTransversalIn_finset RRCZ (RPP μ)
  let T_χ : Perm (Cell μ) → Finset (Perm (Cell μ)) := fun τ ↦
    (isRightTransversalIn_finset (stabTableau (placeAct t τ) ⊓ RC) RC).choose
  have hT_χ : ∀ τ, IsRightTransversalIn
      (stabTableau (placeAct t τ) ⊓ RC) RC (T_χ τ : Set _) := fun τ ↦
    (isRightTransversalIn_finset (stabTableau (placeAct t τ) ⊓ RC) RC).choose_spec
  have hS_prod : IsDoubleTransversalIn
      (H ⊓ supportPermSubgroup C) (prodSupportSubgroup A B)
      (supportPermSubgroup C) (S : Set _) := hRC_eq ▸ hS
  rw [dualGarnirRel_eq_sum_doubleCoset b t hii' hA hB hS_prod, map_sum]
  have hmap :
      ∑ τ ∈ S, wedgeMap R μ V
          ((dualGarnirCoeff (placeAct t τ) A B : R) • rsym b (placeAct t τ)) =
        ∑ τ ∈ S, ∑ χ ∈ T_χ τ, ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ,
          colTabloid b (placeAct t ((τ * χ) * (ψ * σ))) := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [map_smul, ← copolytabloid_def b (placeAct t τ)]
    exact dualGarnirCoeff_smul_copolytabloid_eq_sum b t
      (hS.subset (Finset.mem_coe.mpr hτ)) (hT_χ τ) hT_ψ hT_σ
  rw [hmap]
  let F : Perm (Cell μ) → ExtPowerSpace R μ V := fun x ↦
    ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ, colTabloid b (placeAct t (x * (ψ * σ)))
  have hT_χ_double : ∀ τ ∈ S,
      IsRightTransversalIn
        (conjSubgroup (H ⊓ supportPermSubgroup C) τ ⊓ RC) RC (T_χ τ : Set _) := by
    intro τ hτ
    have hτC : τ ∈ supportPermSubgroup C := hS.subset (Finset.mem_coe.mpr hτ)
    rw [conjSubgroup_inf_support_inf_rowPermsIn C H hτC,
      ← stabTableau_placeAct_eq_conjSubgroup t τ]
    exact hT_χ τ
  have hF_inv : ∀ h ∈ H ⊓ supportPermSubgroup C, ∀ x ∈ supportPermSubgroup C,
      F (h * x) = F x := by
    intro h hh x _
    refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_assoc, ← placeAct_mul, mem_stabTableau.mp hh.1]
  have hrecombine :
      ∑ τ ∈ S, ∑ χ ∈ T_χ τ, F (τ * χ) = ∑ τ ∈ R_C, F τ :=
    (sum_rightTransversal_eq_doubleCoset hRC_le hR_C hS hT_χ_double hF_inv).symm
  change ∑ τ ∈ S, ∑ χ ∈ T_χ τ, F (τ * χ) = 0
  rw [hrecombine]
  have hswap :
      ∑ τ ∈ R_C, F τ =
        ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ, ∑ τ ∈ R_C, colTabloid b (placeAct t (τ * (ψ * σ))) := by
    change ∑ τ ∈ R_C, ∑ ψ ∈ T_ψ, ∑ σ ∈ T_σ, colTabloid b (placeAct t (τ * (ψ * σ))) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_eq_zero fun ψ hψ ↦ Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hψ_RPP : ψ ∈ RPP μ := by
    have hψ_RZ : ψ ∈ rowPermsIn μ Z := hT_ψ.subset (Finset.mem_coe.mpr hψ)
    rw [rowPermsIn_def] at hψ_RZ
    exact hψ_RZ.1
  have hσ_RPP : σ ∈ RPP μ := hT_σ.subset (Finset.mem_coe.mpr hσ)
  exact sum_rightTransversal_colTabloid_eq_zero b t hii' hA hB hcard hR_C
    ((RPP μ).mul_mem hψ_RPP hσ_RPP)

/-- Every dual snake relation evaluates to zero under `wedgeMap R μ V`. -/
theorem wedgeMap_dualSnakeRel_eq_zero (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {i j j' : ℕ} (hjj' : j ≤ j') (hj' : j' < μ.rowLen (i + 1)) :
    wedgeMap R μ V (dualSnakeRel b t i j j') = 0 := by
  rw [dualSnakeRel_def]
  exact wedgeMap_dualGarnirRel_eq_zero b t (Nat.lt_succ_self i)
    (snakeA_subset_rowBoxes μ i j) (snakeB_subset_rowBoxes μ i j')
    (snake_card_gt_rowLen μ hjj' hj')

/-- The submodule generated by all dual Garnir relations lies in the kernel of
`wedgeMap R μ V`. -/
theorem dualGarnirSubmodule_le_ker_wedgeMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualGarnirSubmodule b μ ≤ LinearMap.ker (wedgeMap R μ V) := by
  rw [dualGarnirSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, i, i', A, B, hii', _, hA, hB, hcard, rfl⟩
  exact LinearMap.mem_ker.mpr (wedgeMap_dualGarnirRel_eq_zero b t hii' hA hB hcard)

/-- The submodule generated by all dual snake relations lies in the kernel of
`wedgeMap R μ V`. -/
theorem dualSnakeSubmodule_le_ker_wedgeMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    dualSnakeSubmodule b μ ≤ LinearMap.ker (wedgeMap R μ V) :=
  (dualSnakeSubmodule_le_dualGarnirSubmodule b μ).trans
    (dualGarnirSubmodule_le_ker_wedgeMap b μ)

end MainTheorems

end Papers.arxiv_2508_14788
