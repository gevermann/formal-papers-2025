module

/- Source paper attribution (adapted work):
Title: Counting records in a random, non-uniform, permutation
Authors: Boris Pittel
Source: arXiv:2501.06905 (v1), https://arxiv.org/abs/2501.06905
Copyright: Copyright (c) 2025 Boris Pittel
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2501_06905.Model

/-!
# Repaired Combinatorial Record Probabilities (`arXiv:2501.06905v1`)

Exact combinatorial fiber-sum identities for the unmarked-record event $A_k$ and the marked
value-at-position record event $B_{\ell, k}$, tracking the number $m_{1,1}$ of marked positions in
$N_{1,1}$ (and, for $B_{\ell, k}$, the $\bar x_k \ne \ell$ marking constraint and indicator
offsets for $\bar x^{-1}(\ell) < k$ and $\bar x_k < \ell$).

## Main declarations

- `Papers.arxiv_2501_06905.mem_quadN₁₁_iff`, `Papers.arxiv_2501_06905.mem_quadN₁₂_iff`,
  `Papers.arxiv_2501_06905.mem_quadN₂₁_iff`, `Papers.arxiv_2501_06905.mem_quadN₂₂_iff`:
  membership characterizations for the index quadrants $N_{i,j}$.
- `Papers.arxiv_2501_06905.probReal_unmarkedRecordEvent_eq`: repaired exact formula for
  $\mathbb{P}(A_k)$ replacing `\eqref{new1}` and `\eqref{0.86new}`.
- `Papers.arxiv_2501_06905.probReal_markedValueRecordAtEvent_eq`: repaired exact formula for
  $\mathbb{P}(B_{\ell, k})$ replacing `\eqref{new2}`.

## Source correspondence

- `main.tex` (`arXiv:2501.06905v1`):
  lines 120–208 (`\eqref{new1}`, `\eqref{0.86new}`), lines 337–381 (`\eqref{new2}`).

## Formalization Notes

- Repaired exact formulas for Errata 2 and 3; concrete counterexamples showing that the original
  preprint formulas `\eqref{new1}`, `\eqref{0.86new}`, `\eqref{0.69new}`, and `\eqref{new2}`
  deviate from these exact values are proved in `Papers.arxiv_2501_06905.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06905

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

section QuadrantMembership

/-- Membership characterization for `quadN₁₁ xbar k ℓ`. -/
@[simp, grind =]
theorem mem_quadN₁₁_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ a : Fin n) :
    a ∈ quadN₁₁ xbar k ℓ ↔ a < k ∧ xbar a < ℓ :=
  ⟨fun ha ↦ (Finset.mem_filter.mp ha).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩

/-- Membership characterization for `quadN₁₂ xbar k ℓ`. -/
@[simp, grind =]
theorem mem_quadN₁₂_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ a : Fin n) :
    a ∈ quadN₁₂ xbar k ℓ ↔ a < k ∧ ℓ < xbar a :=
  ⟨fun ha ↦ (Finset.mem_filter.mp ha).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩

/-- Membership characterization for `quadN₂₁ xbar k ℓ`. -/
@[simp, grind =]
theorem mem_quadN₂₁_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ a : Fin n) :
    a ∈ quadN₂₁ xbar k ℓ ↔ k < a ∧ xbar a < ℓ :=
  ⟨fun ha ↦ (Finset.mem_filter.mp ha).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩

/-- Membership characterization for `quadN₂₂ xbar k ℓ`. -/
@[simp, grind =]
theorem mem_quadN₂₂_iff {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ a : Fin n) :
    a ∈ quadN₂₂ xbar k ℓ ↔ k < a ∧ ℓ < xbar a :=
  ⟨fun ha ↦ (Finset.mem_filter.mp ha).2,
    fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩⟩

end QuadrantMembership

section CombinatorialHelpers

private lemma quadN_pairwise_disjoint {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ : Fin n) :
    Disjoint (quadN₁₁ xbar k ℓ) (quadN₁₂ xbar k ℓ) ∧
      Disjoint (quadN₁₁ xbar k ℓ) (quadN₂₁ xbar k ℓ) ∧
      Disjoint (quadN₁₁ xbar k ℓ) (quadN₂₂ xbar k ℓ) ∧
      Disjoint (quadN₁₂ xbar k ℓ) (quadN₂₁ xbar k ℓ) ∧
      Disjoint (quadN₁₂ xbar k ℓ) (quadN₂₂ xbar k ℓ) ∧
      Disjoint (quadN₂₁ xbar k ℓ) (quadN₂₂ xbar k ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro a h1 h2
  · exact lt_asymm ((mem_quadN₁₁_iff _ _ _ _).mp h1).2 ((mem_quadN₁₂_iff _ _ _ _).mp h2).2
  · exact lt_asymm ((mem_quadN₁₁_iff _ _ _ _).mp h1).1 ((mem_quadN₂₁_iff _ _ _ _).mp h2).1
  · exact lt_asymm ((mem_quadN₁₁_iff _ _ _ _).mp h1).1 ((mem_quadN₂₂_iff _ _ _ _).mp h2).1
  · exact lt_asymm ((mem_quadN₁₂_iff _ _ _ _).mp h1).1 ((mem_quadN₂₁_iff _ _ _ _).mp h2).1
  · exact lt_asymm ((mem_quadN₁₂_iff _ _ _ _).mp h1).1 ((mem_quadN₂₂_iff _ _ _ _).mp h2).1
  · exact lt_asymm ((mem_quadN₂₁_iff _ _ _ _).mp h1).2 ((mem_quadN₂₂_iff _ _ _ _).mp h2).2

private lemma quadN_notMem_of_eq {n : ℕ} (xbar : Equiv.Perm (Fin n)) (k ℓ a : Fin n)
    (h : a = k ∨ xbar a = ℓ) :
    a ∉ quadN₁₁ xbar k ℓ ∧ a ∉ quadN₁₂ xbar k ℓ ∧
      a ∉ quadN₂₁ xbar k ℓ ∧ a ∉ quadN₂₂ xbar k ℓ := by
  rcases h with rfl | hxa
  · refine ⟨fun h1 ↦ lt_irrefl _ ((mem_quadN₁₁_iff _ _ _ _).mp h1).1,
      fun h1 ↦ lt_irrefl _ ((mem_quadN₁₂_iff _ _ _ _).mp h1).1,
      fun h1 ↦ lt_irrefl _ ((mem_quadN₂₁_iff _ _ _ _).mp h1).1,
      fun h1 ↦ lt_irrefl _ ((mem_quadN₂₂_iff _ _ _ _).mp h1).1⟩
  · refine ⟨fun h1 ↦ lt_irrefl _ (hxa ▸ ((mem_quadN₁₁_iff _ _ _ _).mp h1).2),
      fun h1 ↦ lt_irrefl _ (hxa ▸ ((mem_quadN₁₂_iff _ _ _ _).mp h1).2),
      fun h1 ↦ lt_irrefl _ (hxa ▸ ((mem_quadN₂₁_iff _ _ _ _).mp h1).2),
      fun h1 ↦ lt_irrefl _ (hxa ▸ ((mem_quadN₂₂_iff _ _ _ _).mp h1).2)⟩

private lemma sigma_permMapsTo_ext {α : Type*}
    {A B : Finset α} {T₁ T₂ : B.powersetCard #A} (hT : T₁.1 = T₂.1)
    {e₁ : A ≃ T₁.1} {e₁' : A ≃ T₂.1} (he₁ : ∀ x : A, (e₁ x).1 = (e₁' x).1)
    {e₂ : {x : α // x ∉ A} ≃ {y : α // y ∉ T₁.1}}
    {e₂' : {x : α // x ∉ A} ≃ {y : α // y ∉ T₂.1}}
    (he₂ : ∀ x : {x : α // x ∉ A}, (e₂ x).1 = (e₂' x).1) :
    (⟨T₁, (e₁, e₂)⟩ :
      Σ T : B.powersetCard #A, (A ≃ T.1) × ({x : α // x ∉ A} ≃ {y : α // y ∉ T.1})) =
      ⟨T₂, (e₁', e₂')⟩ := by
  obtain ⟨T₁, hT₁⟩ := T₁
  obtain ⟨T₂, hT₂⟩ := T₂
  dsimp only at hT
  subst hT
  congr 1
  ext x
  · exact he₁ x
  · exact he₂ x

private noncomputable def permMapsToEquiv {α : Type*} [DecidableEq α]
    (A B : Finset α) :
    {σ : Equiv.Perm α // ∀ x ∈ A, σ x ∈ B} ≃
      Σ T : B.powersetCard #A, (A ≃ T.1) × ({x : α // x ∉ A} ≃ {y : α // y ∉ T.1}) where
  toFun σ :=
    let T : Finset α := A.image σ.1
    have hT : T ∈ B.powersetCard #A := Finset.mem_powersetCard.mpr
      ⟨fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact σ.2 x hx,
      Finset.card_image_of_injective A σ.1.injective⟩
    ⟨⟨T, hT⟩,
      { toFun := fun x ↦ ⟨σ.1 x.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨σ.1.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
          rwa [← hxy, σ.1.symm_apply_apply]⟩
        left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) },
      { toFun := fun x ↦ ⟨σ.1 x.1, fun hy ↦ by
          obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hy
          exact x.2 (σ.1.injective hzx ▸ hz)⟩
        invFun := fun y ↦ ⟨σ.1.symm y.1, fun hx ↦
          y.2 (Finset.mem_image.mpr ⟨σ.1.symm y.1, hx, σ.1.apply_symm_apply y.1⟩)⟩
        left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }⟩
  invFun p :=
    let T := p.1.1
    have hTB : T ⊆ B := (Finset.mem_powersetCard.mp p.1.2).1
    let e₁ := p.2.1
    let e₂ := p.2.2
    ⟨{ toFun := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
       invFun := fun y ↦ if hy : y ∈ T then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x ∈ A
         · have hmem : (e₁ ⟨x, hx⟩).1 ∈ T := (e₁ ⟨x, hx⟩).2
           simp [hx, hmem]
         · have hnot : (e₂ ⟨x, hx⟩).1 ∉ T := (e₂ ⟨x, hx⟩).2
           simp [hx, hnot]
       right_inv := fun y ↦ by
         by_cases hy : y ∈ T
         · have hmem : (e₁.symm ⟨y, hy⟩).1 ∈ A := (e₁.symm ⟨y, hy⟩).2
           simp [hy, hmem]
         · have hnot : (e₂.symm ⟨y, hy⟩).1 ∉ A := (e₂.symm ⟨y, hy⟩).2
           simp [hy, hnot] },
      fun x hx ↦ by
        simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
        exact hTB (e₁ ⟨x, hx⟩).2⟩
  left_inv σ := by
    ext x
    by_cases hx : x ∈ A <;> simp
  right_inv p := by
    rcases p with ⟨⟨T, hT⟩, ⟨e₁, e₂⟩⟩
    have himg : A.image (fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1) = T := by
      ext y
      simp only [Finset.mem_image]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · simp only [hx, ↓reduceDIte] at hxy
        exact hxy ▸ (e₁ ⟨x, hx⟩).2
      · refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
        simp [(e₁.symm ⟨y, hy⟩).2]
    exact sigma_permMapsTo_ext himg
      (fun x ↦ by simp)
      (fun x ↦ by simp [x.2])

private lemma card_perm_mapsTo_finset {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    #{σ : Equiv.Perm α | ∀ x ∈ A, σ x ∈ B} =
      (#A).factorial * (Fintype.card α - #A).factorial * (#B).choose #A := by
  rw [← Fintype.card_subtype, Fintype.card_congr (permMapsToEquiv A B), Fintype.card_sigma]
  have hterm (T : B.powersetCard #A) :
      Fintype.card ((A ≃ T.1) × ({x : α // x ∉ A} ≃ {y : α // y ∉ T.1})) =
        (#A).factorial * (Fintype.card α - #A).factorial := by
    have hTcard : #T.1 = #A := (Finset.mem_powersetCard.mp T.2).2
    have he₁ : Fintype.card A = Fintype.card T.1 := by
      simp only [Fintype.card_coe, hTcard]
    have he₂ : Fintype.card {x : α // x ∉ A} = Fintype.card {y : α // y ∉ T.1} := by
      rw [Fintype.card_of_subtype Aᶜ (fun _ ↦ Finset.mem_compl),
        Fintype.card_of_subtype T.1ᶜ (fun _ ↦ Finset.mem_compl),
        Finset.card_compl, Finset.card_compl, hTcard]
    rw [Fintype.card_prod, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq he₁).symm),
      Fintype.card_perm, Fintype.card_coe,
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq he₂).symm),
      Fintype.card_perm, Fintype.card_of_subtype Aᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
    smul_eq_mul, mul_comm ((#B).choose #A)]

private lemma uniformMeasure_real_mapsTo_finset {α : Type*} [Fintype α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (A B : Finset α) :
    (Equiv.Perm.uniformMeasure α).real {σ : Equiv.Perm α | ∀ x ∈ A, σ x ∈ B} =
      ((Fintype.card α).choose #A : ℝ)⁻¹ * ((#B).choose #A : ℝ) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf, card_perm_mapsTo_finset, Nat.cast_mul, Nat.cast_mul]
  have hfac : ((#A).factorial : ℝ) * ((Fintype.card α - #A).factorial : ℝ) *
      (((Fintype.card α).choose #A : ℕ) : ℝ) = ((Fintype.card α).factorial : ℝ) := by
    exact_mod_cast (calc
      (#A).factorial * (Fintype.card α - #A).factorial * (Fintype.card α).choose #A =
          (Fintype.card α).choose #A * (#A).factorial * (Fintype.card α - #A).factorial := by
        ring
      _ = (Fintype.card α).factorial :=
        Nat.choose_mul_factorial_mul_factorial (Finset.card_le_univ A))
  have hpos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hchoose_pos : (0 : ℝ) < ((Fintype.card α).choose #A : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Finset.card_le_univ A))
  field_simp [hpos.ne', hchoose_pos.ne']
  rw [← hfac]
  ring

private lemma card_perm_apply_eq_and_mapsTo_finset {α : Type*} [Fintype α] [DecidableEq α]
    (k a₀ : α) (A B : Finset α) (hkA : k ∉ A) (ha₀B : a₀ ∉ B) :
    #{σ : Equiv.Perm α | σ k = a₀ ∧ ∀ x ∈ A, σ x ∈ B} =
      (#A).factorial * (Fintype.card α - 1 - #A).factorial * (#B).choose #A := by
  let B' : Finset α := B.image (Equiv.swap a₀ k)
  let A₀ : Finset {x : α // x ≠ k} := A.subtype (· ≠ k)
  let B₀ : Finset {x : α // x ≠ k} := B'.subtype (· ≠ k)
  have hkB' : k ∉ B' := by
    intro hk
    obtain ⟨y, hyB, hyk⟩ := Finset.mem_image.mp hk
    have hya : y = a₀ := (Equiv.swap a₀ k).injective (by simpa using hyk)
    exact ha₀B (hya ▸ hyB)
  have hcardA₀ : #A₀ = #A := by
    rw [Finset.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxk ↦ hkA (hxk ▸ hx)⟩⟩
  have hcardB₀ : #B₀ = #B := by
    have hB' : #B' = #B := Finset.card_image_of_injective B (Equiv.swap a₀ k).injective
    rw [Finset.card_subtype, ← hB']
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxk ↦ hkB' (hxk ▸ hx)⟩⟩
  let e : {σ : Equiv.Perm α // σ k = a₀ ∧ ∀ x ∈ A, σ x ∈ B} ≃
      {ρ : Equiv.Perm {x : α // x ≠ k} // ∀ x ∈ A₀, ρ x ∈ B₀} :=
    { toFun := fun ⟨σ, hσk, hσAB⟩ ↦
        let τ := Equiv.swap a₀ k * σ
        have hτk : τ k = k := by simp [τ, hσk]
        ⟨{ toFun := fun x ↦ ⟨τ x.1, fun h ↦ x.2 (τ.injective (h.trans hτk.symm))⟩
           invFun := fun y ↦ ⟨τ.symm y.1, fun h ↦ y.2 (by
             have := congrArg τ h
             simpa [hτk] using this)⟩
           left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
           right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) },
          fun x hx ↦ Finset.mem_subtype.mpr (Finset.mem_image_of_mem _
            (hσAB x.1 (Finset.mem_subtype.mp hx)))⟩
      invFun := fun ⟨ρ, hρ⟩ ↦
        let τ : Equiv.Perm α :=
          { toFun := fun x ↦ if hx : x = k then k else (ρ ⟨x, hx⟩).1
            invFun := fun y ↦ if hy : y = k then k else (ρ.symm ⟨y, hy⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x = k
              · simp [hx]
              · have hne : (ρ ⟨x, hx⟩).1 ≠ k := (ρ ⟨x, hx⟩).2
                simp [hx, hne]
            right_inv := fun y ↦ by
              by_cases hy : y = k
              · simp [hy]
              · have hne : (ρ.symm ⟨y, hy⟩).1 ≠ k := (ρ.symm ⟨y, hy⟩).2
                simp [hy, hne] }
        ⟨Equiv.swap a₀ k * τ,
          by simp [τ],
          fun x hx ↦ by
            have hxk : x ≠ k := fun h ↦ hkA (h ▸ hx)
            have hmem : ρ ⟨x, hxk⟩ ∈ B₀ := hρ ⟨x, hxk⟩ (Finset.mem_subtype.mpr hx)
            obtain ⟨y, hyB, hy⟩ := Finset.mem_image.mp (Finset.mem_subtype.mp hmem)
            have hτx : τ x = (ρ ⟨x, hxk⟩).1 := by simp [τ, hxk]
            simpa [Equiv.Perm.mul_apply, hτx, ← hy] using hyB⟩
      left_inv := fun ⟨σ, hσk, hσAB⟩ ↦ Subtype.ext <| Equiv.Perm.ext fun x ↦ by
        by_cases hx : x = k
        · subst hx
          simp [hσk]
        · simp [hx]
      right_inv := fun ⟨ρ, hρ⟩ ↦ Subtype.ext <| Equiv.Perm.ext fun x ↦ by
        simp [x.2] }
  have hcard_sub : Fintype.card {x : α // x ≠ k} = Fintype.card α - 1 := by
    rw [Fintype.card_of_subtype ({k}ᶜ : Finset α) (fun x ↦ by simp),
      Finset.card_compl, Finset.card_singleton]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype,
    card_perm_mapsTo_finset A₀ B₀, hcardA₀, hcardB₀, hcard_sub]

private lemma uniformMeasure_real_apply_eq_and_mapsTo_finset {α : Type*} [Fintype α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (k a₀ : α) (A B : Finset α) (hkA : k ∉ A) (ha₀B : a₀ ∉ B) :
    (Equiv.Perm.uniformMeasure α).real {σ : Equiv.Perm α | σ k = a₀ ∧ ∀ x ∈ A, σ x ∈ B} =
      (((Fintype.card α : ℝ) * ((Fintype.card α - 1).choose #A : ℝ))⁻¹ *
        ((#B).choose #A : ℝ)) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf,
    card_perm_apply_eq_and_mapsTo_finset k a₀ A B hkA ha₀B, Nat.cast_mul, Nat.cast_mul]
  have hnpos : 1 ≤ Fintype.card α := Finset.card_pos.mpr ⟨k, Finset.mem_univ k⟩
  have hAle : #A ≤ Fintype.card α - 1 := by
    have hsub : A ⊆ Finset.univ.erase k := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hkA (h ▸ hx), Finset.mem_univ x⟩
    simpa [Finset.card_erase_of_mem (Finset.mem_univ k)] using Finset.card_le_card hsub
  have hfac1 : ((#A).factorial : ℝ) * ((Fintype.card α - 1 - #A).factorial : ℝ) *
      (((Fintype.card α - 1).choose #A : ℕ) : ℝ) = ((Fintype.card α - 1).factorial : ℝ) := by
    exact_mod_cast (calc
      (#A).factorial * (Fintype.card α - 1 - #A).factorial * (Fintype.card α - 1).choose #A =
          (Fintype.card α - 1).choose #A * (#A).factorial *
            (Fintype.card α - 1 - #A).factorial := by ring
      _ = (Fintype.card α - 1).factorial := Nat.choose_mul_factorial_mul_factorial hAle)
  have hfac2 : (Fintype.card α : ℝ) * ((Fintype.card α - 1).factorial : ℝ) =
      ((Fintype.card α).factorial : ℝ) := by
    exact_mod_cast (calc
      Fintype.card α * (Fintype.card α - 1).factorial =
          (Fintype.card α - 1 + 1) * (Fintype.card α - 1).factorial := by
        rw [Nat.sub_add_cancel hnpos]
      _ = (Fintype.card α).factorial := by
        rw [← Nat.factorial_succ, Nat.sub_add_cancel hnpos])
  have hpos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hnpos
  have hchoose_pos : (0 : ℝ) < ((Fintype.card α - 1).choose #A : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hAle)
  field_simp [hpos.ne', hn_pos.ne', hchoose_pos.ne']
  rw [← hfac2, ← hfac1]
  ring

private lemma sum_powerset_eq_sum_range_choose {α : Type*}
    (T : Finset α) (f : ℕ → ℝ) :
    ∑ S ∈ T.powerset, f #S = ∑ m ∈ Finset.range (#T + 1), (#T).choose m * f m := by
  classical
  have hmaps : ∀ S ∈ T.powerset, #S ∈ Finset.range (#T + 1) := fun S hS ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfib : T.powerset.filter (fun S ↦ #S = m) = T.powersetCard m := by
    ext S
    simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hfib, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma sum_powerset_three {α : Type*}
    (N₁ N₂ N₃ : Finset α) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ M₁ ∈ N₁.powerset, ∑ M₂ ∈ N₂.powerset, ∑ M₃ ∈ N₃.powerset, f #M₁ #M₂ #M₃ =
      ∑ m₁ ∈ Finset.range (#N₁ + 1), ∑ m₂ ∈ Finset.range (#N₂ + 1),
        ∑ m₃ ∈ Finset.range (#N₃ + 1),
          ((#N₁).choose m₁ : ℝ) * ((#N₂).choose m₂ : ℝ) * ((#N₃).choose m₃ : ℝ) *
            f m₁ m₂ m₃ := by
  have h₃ (M₁ M₂ : Finset α) :
      ∑ M₃ ∈ N₃.powerset, f #M₁ #M₂ #M₃ =
        ∑ m₃ ∈ Finset.range (#N₃ + 1), ((#N₃).choose m₃ : ℝ) * f #M₁ #M₂ m₃ :=
    sum_powerset_eq_sum_range_choose N₃ (fun m₃ ↦ f #M₁ #M₂ m₃)
  simp_rw [h₃]
  have h₂ (M₁ : Finset α) :
      (∑ M₂ ∈ N₂.powerset, ∑ m₃ ∈ Finset.range (#N₃ + 1),
          ((#N₃).choose m₃ : ℝ) * f #M₁ #M₂ m₃) =
        ∑ m₂ ∈ Finset.range (#N₂ + 1), ∑ m₃ ∈ Finset.range (#N₃ + 1),
          ((#N₂).choose m₂ : ℝ) * ((#N₃).choose m₃ : ℝ) * f #M₁ m₂ m₃ := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m₃ _ ↦ ?_).trans Finset.sum_comm
    have hsub : (∑ M₂ ∈ N₂.powerset, ((#N₃).choose m₃ : ℝ) * f #M₁ #M₂ m₃) =
        ((#N₃).choose m₃ : ℝ) * ∑ M₂ ∈ N₂.powerset, f #M₁ #M₂ m₃ := by
      rw [← Finset.mul_sum]
    rw [hsub, sum_powerset_eq_sum_range_choose N₂ (fun m₂ ↦ f #M₁ m₂ m₃), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ by ring
  simp_rw [h₂]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m₂ _ ↦ ?_).trans Finset.sum_comm
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m₃ _ ↦ ?_).trans Finset.sum_comm
  have hsub : (∑ M₁ ∈ N₁.powerset, ((#N₂).choose m₂ : ℝ) * ((#N₃).choose m₃ : ℝ) *
      f #M₁ m₂ m₃) = ((#N₂).choose m₂ : ℝ) * ((#N₃).choose m₃ : ℝ) *
        ∑ M₁ ∈ N₁.powerset, f #M₁ m₂ m₃ := by
    rw [← Finset.mul_sum]
  rw [hsub, sum_powerset_eq_sum_range_choose N₁ (fun m₁ ↦ f m₁ m₂ m₃), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ by ring

private lemma sum_adm_subsets_eq_sum_three {n : ℕ}
    (C_in C_out N₁₁ N₁₂ N₂₁ N₂₂ : Finset (Fin n))
    (hdjInOut : Disjoint C_in C_out)
    (hdjIn11 : Disjoint C_in N₁₁) (hdjIn12 : Disjoint C_in N₁₂)
    (hdjIn21 : Disjoint C_in N₂₁) (hdjIn22 : Disjoint C_in N₂₂)
    (hdjOut11 : Disjoint C_out N₁₁) (hdjOut12 : Disjoint C_out N₁₂)
    (hdjOut21 : Disjoint C_out N₂₁) (hdjOut22 : Disjoint C_out N₂₂)
    (hdj11_12 : Disjoint N₁₁ N₁₂) (hdj11_21 : Disjoint N₁₁ N₂₁)
    (hdj11_22 : Disjoint N₁₁ N₂₂) (hdj12_21 : Disjoint N₁₂ N₂₁)
    (hdj12_22 : Disjoint N₁₂ N₂₂) (hdj21_22 : Disjoint N₂₁ N₂₂)
    (hcov : ∀ a : Fin n, a ∉ C_in → a ∉ C_out → a ∈ N₁₁ ∨ a ∈ N₁₂ ∨ a ∈ N₂₁ ∨ a ∈ N₂₂)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) ↦ C_in ⊆ M ∧ Disjoint C_out M ∧ N₁₂ ⊆ M),
        F #M #(M ∩ N₁₁) #(M ∩ N₂₁) #(M ∩ N₂₂) =
      ∑ m₁₁ ∈ Finset.range (#N₁₁ + 1),
        ∑ m₂₁ ∈ Finset.range (#N₂₁ + 1),
          ∑ m₂₂ ∈ Finset.range (#N₂₂ + 1),
            ((#N₁₁).choose m₁₁ : ℝ) * ((#N₂₁).choose m₂₁ : ℝ) * ((#N₂₂).choose m₂₂ : ℝ) *
              F (#C_in + #N₁₂ + m₁₁ + m₂₁ + m₂₂) m₁₁ m₂₁ m₂₂ := by
  classical
  let S_adm :=
    Finset.univ.filter (fun M : Finset (Fin n) ↦ C_in ⊆ M ∧ Disjoint C_out M ∧ N₁₂ ⊆ M)
  let T : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    N₁₁.powerset ×ˢ N₂₁.powerset ×ˢ N₂₂.powerset
  let φ : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
    fun t ↦ C_in ∪ N₁₂ ∪ t.1 ∪ t.2.1 ∪ t.2.2
  have hproj (t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) (ht : t ∈ T) :
      (φ t) ∩ N₁₁ = t.1 ∧ (φ t) ∩ N₂₁ = t.2.1 ∧ (φ t) ∩ N₂₂ = t.2.2 := by
    simp only [T, Finset.mem_product, Finset.mem_powerset] at ht
    refine ⟨?_, ?_, ?_⟩
    · ext a
      simp only [φ, Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨ha, ha11⟩ ↦ ?_, fun ha ↦ ⟨Or.inl (Or.inl (Or.inr ha)), ht.1 ha⟩⟩
      rcases ha with (((h | h) | h) | h) | h
      · exact absurd ha11 (Finset.disjoint_left.mp hdjIn11 h)
      · exact absurd ha11 (Finset.disjoint_left.mp hdj11_12.symm h)
      · exact h
      · exact absurd (ht.2.1 h) (Finset.disjoint_left.mp hdj11_21 ha11)
      · exact absurd (ht.2.2 h) (Finset.disjoint_left.mp hdj11_22 ha11)
    · ext a
      simp only [φ, Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨ha, ha21⟩ ↦ ?_, fun ha ↦ ⟨Or.inl (Or.inr ha), ht.2.1 ha⟩⟩
      rcases ha with (((h | h) | h) | h) | h
      · exact absurd ha21 (Finset.disjoint_left.mp hdjIn21 h)
      · exact absurd h (Finset.disjoint_left.mp hdj12_21.symm ha21)
      · exact absurd (ht.1 h) (Finset.disjoint_left.mp hdj11_21.symm ha21)
      · exact h
      · exact absurd (ht.2.2 h) (Finset.disjoint_left.mp hdj21_22 ha21)
    · ext a
      simp only [φ, Finset.mem_inter, Finset.mem_union]
      refine ⟨fun ⟨ha, ha22⟩ ↦ ?_, fun ha ↦ ⟨Or.inr ha, ht.2.2 ha⟩⟩
      rcases ha with (((h | h) | h) | h) | h
      · exact absurd ha22 (Finset.disjoint_left.mp hdjIn22 h)
      · exact absurd h (Finset.disjoint_left.mp hdj12_22.symm ha22)
      · exact absurd (ht.1 h) (Finset.disjoint_left.mp hdj11_22.symm ha22)
      · exact absurd (ht.2.1 h) (Finset.disjoint_left.mp hdj21_22.symm ha22)
      · exact h
  have hbij :
      (∑ M ∈ S_adm, F #M #(M ∩ N₁₁) #(M ∩ N₂₁) #(M ∩ N₂₂)) =
        ∑ t ∈ T, F #(φ t) #((φ t) ∩ N₁₁) #((φ t) ∩ N₂₁) #((φ t) ∩ N₂₂) := by
    refine (Finset.sum_bij (fun t _ ↦ φ t) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun M hM ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [T, Finset.mem_product, Finset.mem_powerset] at ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩⟩
      · intro a ha; simp only [φ, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl ha)))
      · rw [Finset.disjoint_left]
        intro a haOut haφ
        simp only [φ, Finset.mem_union] at haφ
        rcases haφ with (((h | h) | h) | h) | h
        · exact Finset.disjoint_left.mp hdjInOut h haOut
        · exact Finset.disjoint_left.mp hdjOut12 haOut h
        · exact Finset.disjoint_left.mp hdjOut11 haOut (ht.1 h)
        · exact Finset.disjoint_left.mp hdjOut21 haOut (ht.2.1 h)
        · exact Finset.disjoint_left.mp hdjOut22 haOut (ht.2.2 h)
      · intro a ha; simp only [φ, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
    · have p₁ := hproj t₁ ht₁
      have p₂ := hproj t₂ ht₂
      have e1 : t₁.1 = t₂.1 := p₁.1.symm.trans ((congrArg (· ∩ N₁₁) heq).trans p₂.1)
      have e2 : t₁.2.1 = t₂.2.1 := p₁.2.1.symm.trans ((congrArg (· ∩ N₂₁) heq).trans p₂.2.1)
      have e3 : t₁.2.2 = t₂.2.2 := p₁.2.2.symm.trans ((congrArg (· ∩ N₂₂) heq).trans p₂.2.2)
      exact Prod.ext e1 (Prod.ext e2 e3)
    · have hMspec := (Finset.mem_filter.mp hM).2
      refine ⟨(M ∩ N₁₁, M ∩ N₂₁, M ∩ N₂₂), ?_, ?_⟩
      · simp [T, Finset.mem_product, Finset.mem_powerset]
      · ext a
        simp only [φ, Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ ?_, fun haM ↦ ?_⟩
        · rcases h with (((hIn | h12) | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩
          · exact hMspec.1 hIn
          · exact hMspec.2.2 h12
          · exact ha
          · exact ha
          · exact ha
        · by_cases haIn : a ∈ C_in
          · exact Or.inl (Or.inl (Or.inl (Or.inl haIn)))
          · have haOut : a ∉ C_out := fun h ↦ Finset.disjoint_left.mp hMspec.2.1 h haM
            rcases hcov a haIn haOut with h11 | h12 | h21 | h22
            · exact Or.inl (Or.inl (Or.inr ⟨haM, h11⟩))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h12)))
            · exact Or.inl (Or.inr ⟨haM, h21⟩)
            · exact Or.inr ⟨haM, h22⟩
  have hcongr :
      (∑ t ∈ T, F #(φ t) #((φ t) ∩ N₁₁) #((φ t) ∩ N₂₁) #((φ t) ∩ N₂₂)) =
        ∑ M₁ ∈ N₁₁.powerset, ∑ M₂ ∈ N₂₁.powerset, ∑ M₃ ∈ N₂₂.powerset,
          F (#C_in + #N₁₂ + #M₁ + #M₂ + #M₃) #M₁ #M₂ #M₃ := by
    rw [show T = N₁₁.powerset ×ˢ (N₂₁.powerset ×ˢ N₂₂.powerset) from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl fun M₁ hM₁ ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun M₂ hM₂ ↦ Finset.sum_congr rfl fun M₃ hM₃ ↦ ?_
    have ht : (M₁, M₂, M₃) ∈ T :=
      Finset.mem_product.mpr ⟨hM₁, Finset.mem_product.mpr ⟨hM₂, hM₃⟩⟩
    have h11 : M₁ ⊆ N₁₁ := Finset.mem_powerset.mp hM₁
    have h21 : M₂ ⊆ N₂₁ := Finset.mem_powerset.mp hM₂
    have h22 : M₃ ⊆ N₂₂ := Finset.mem_powerset.mp hM₃
    have hφ_card : #(φ (M₁, M₂, M₃)) = #C_in + #N₁₂ + #M₁ + #M₂ + #M₃ := by
      dsimp [φ]
      have d1 : Disjoint C_in N₁₂ := hdjIn12
      have d2 : Disjoint (C_in ∪ N₁₂) M₁ := Finset.disjoint_union_left.mpr
        ⟨hdjIn11.mono_right h11, hdj11_12.symm.mono_right h11⟩
      have d3 : Disjoint (C_in ∪ N₁₂ ∪ M₁) M₂ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hdjIn21.mono_right h21, hdj12_21.mono_right h21⟩,
          hdj11_21.mono h11 h21⟩
      have d4 : Disjoint (C_in ∪ N₁₂ ∪ M₁ ∪ M₂) M₃ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hdjIn22.mono_right h22, hdj12_22.mono_right h22⟩,
            hdj11_22.mono h11 h22⟩,
          hdj21_22.mono h21 h22⟩
      rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
        Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
    have hp := hproj (M₁, M₂, M₃) ht
    rw [hφ_card, hp.1, hp.2.1, hp.2.2]
  rw [hbij, hcongr, sum_powerset_three N₁₁ N₂₁ N₂₂
    (fun m₁₁ m₂₁ m₂₂ ↦ F (#C_in + #N₁₂ + m₁₁ + m₂₁ + m₂₂) m₁₁ m₂₁ m₂₂)]

end CombinatorialHelpers

section RepairedIdentities

/-- Repaired exact formula for $\mathbb{P}(A_k)$ tracking the number $m_{1,1}$ of marked elements
in $N_{1,1}$, so that $r = m_{1,1} + n_{1,2}$ marked positions strictly before $k$ are mapped
by $\tau$ into $M_{1,1} \cup M_{2,1}$. -/
theorem probReal_unmarkedRecordEvent_eq (n : ℕ) (xbar : Equiv.Perm (Fin n)) (k : Fin n)
    (p : unitInterval) :
    (markedPermMeasure n p).real (unmarkedRecordEvent xbar k) =
      let N₁₁ := quadN₁₁ xbar k (xbar k)
      let N₁₂ := quadN₁₂ xbar k (xbar k)
      let N₂₁ := quadN₂₁ xbar k (xbar k)
      let N₂₂ := quadN₂₂ xbar k (xbar k)
      ∑ m₁₁ ∈ Finset.range (#N₁₁ + 1),
        ∑ m₂₁ ∈ Finset.range (#N₂₁ + 1),
          ∑ m₂₂ ∈ Finset.range (#N₂₂ + 1),
            ((#N₁₁).choose m₁₁ : ℝ) * ((#N₂₁).choose m₂₁ : ℝ) * ((#N₂₂).choose m₂₂ : ℝ) *
              (((m₁₁ + #N₁₂ + m₂₁ + m₂₂).choose (m₁₁ + #N₁₂) : ℝ)⁻¹ *
                ((m₁₁ + m₂₁).choose (m₁₁ + #N₁₂) : ℝ)) *
              (p : ℝ) ^ (m₁₁ + #N₁₂ + m₂₁ + m₂₂) *
              (1 - (p : ℝ)) ^ (n - (m₁₁ + #N₁₂ + m₂₁ + m₂₂)) := by
  classical
  let N₁₁ := quadN₁₁ xbar k (xbar k)
  let N₁₂ := quadN₁₂ xbar k (xbar k)
  let N₂₁ := quadN₂₁ xbar k (xbar k)
  let N₂₂ := quadN₂₂ xbar k (xbar k)
  have hdisj_k := quadN_notMem_of_eq xbar k (xbar k) k (Or.inl rfl)
  obtain ⟨hdj11_12, hdj11_21, hdj11_22, hdj12_21, hdj12_22, hdj21_22⟩ :=
    quadN_pairwise_disjoint xbar k (xbar k)
  have hdjOut11 : Disjoint ({k} : Finset (Fin n)) N₁₁ :=
    Finset.disjoint_singleton_left.mpr hdisj_k.1
  have hdjOut12 : Disjoint ({k} : Finset (Fin n)) N₁₂ :=
    Finset.disjoint_singleton_left.mpr hdisj_k.2.1
  have hdjOut21 : Disjoint ({k} : Finset (Fin n)) N₂₁ :=
    Finset.disjoint_singleton_left.mpr hdisj_k.2.2.1
  have hdjOut22 : Disjoint ({k} : Finset (Fin n)) N₂₂ :=
    Finset.disjoint_singleton_left.mpr hdisj_k.2.2.2
  have huniv_part : ∀ a : Fin n, a ∉ (∅ : Finset (Fin n)) →
      a ∉ ({k} : Finset (Fin n)) → a ∈ N₁₁ ∨ a ∈ N₁₂ ∨ a ∈ N₂₁ ∨ a ∈ N₂₂ := by
    intro a _ haC
    have hak : a ≠ k := Finset.notMem_singleton.mp haC
    simp only [N₁₁, N₁₂, N₂₁, N₂₂, mem_quadN₁₁_iff, mem_quadN₁₂_iff, mem_quadN₂₁_iff,
      mem_quadN₂₂_iff]
    rcases lt_trichotomy a k with hlt | heq | hgt
    · rcases lt_trichotomy (xbar a) (xbar k) with hxlt | hxeq | hxgt
      · exact Or.inl ⟨hlt, hxlt⟩
      · exact absurd (xbar.injective hxeq) hak
      · exact Or.inr (Or.inl ⟨hlt, hxgt⟩)
    · exact absurd heq hak
    · rcases lt_trichotomy (xbar a) (xbar k) with hxlt | hxeq | hxgt
      · exact Or.inr (Or.inr (Or.inl ⟨hgt, hxlt⟩))
      · exact absurd (xbar.injective hxeq) hak
      · exact Or.inr (Or.inr (Or.inr ⟨hgt, hxgt⟩))
  rw [probReal_markedPermMeasure_eq_sum_uniformMeasure]
  let S_adm : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun M : Finset (Fin n) ↦
      (∅ : Finset (Fin n)) ⊆ M ∧ Disjoint ({k} : Finset (Fin n)) M ∧ N₁₂ ⊆ M)
  have hsum_filter :
      (∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k}) =
        ∑ M ∈ S_adm, (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k} := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun M ↦ (∅ : Finset (Fin n)) ⊆ M ∧ Disjoint ({k} : Finset (Fin n)) M ∧ N₁₂ ⊆ M)]
    have hzero :
        (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) ↦
            ¬((∅ : Finset (Fin n)) ⊆ M ∧ Disjoint ({k} : Finset (Fin n)) M ∧ N₁₂ ⊆ M)),
          (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
            (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
              {τ : Equiv.Perm {i : Fin n // i ∈ M} |
                (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k}) = 0 := by
      refine Finset.sum_eq_zero fun M hM ↦ ?_
      have hbad : ¬((∅ : Finset (Fin n)) ⊆ M ∧ Disjoint ({k} : Finset (Fin n)) M ∧ N₁₂ ⊆ M) :=
        (Finset.mem_filter.mp hM).2
      have hset : {τ : Equiv.Perm {i : Fin n // i ∈ M} |
          (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k} = ∅ := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hq := (mem_unmarkedRecordEvent_iff_quad xbar k ⟨M, τ⟩).mp hmem
        exact hbad ⟨Finset.empty_subset M, Finset.disjoint_singleton_left.mpr hq.1, hq.2.1⟩
      rw [hset, measureReal_empty, mul_zero]
    rw [hzero, add_zero]
  rw [hsum_filter]
  have hfiber (M : Finset (Fin n)) (hM : M ∈ S_adm) :
      (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ M} |
            (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k} =
        ((#M).choose (#(M ∩ N₁₁) + #N₁₂) : ℝ)⁻¹ *
          ((#(M ∩ N₁₁) + #(M ∩ N₂₁)).choose (#(M ∩ N₁₁) + #N₁₂) : ℝ) := by
    have hMspec := (Finset.mem_filter.mp hM).2
    have hkM : k ∉ M := Finset.disjoint_singleton_left.mp hMspec.2.1
    let A : Finset {i : Fin n // i ∈ M} := (M.filter (· < k)).subtype (· ∈ M)
    let B : Finset {i : Fin n // i ∈ M} := (M.filter (fun a ↦ xbar a < xbar k)).subtype (· ∈ M)
    have hcardA : #A = #(M ∩ N₁₁) + #N₁₂ := by
      have hsub : M.filter (· < k) = (M ∩ N₁₁) ∪ N₁₂ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, N₁₁, N₁₂,
          mem_quadN₁₁_iff, mem_quadN₁₂_iff]
        refine ⟨fun ⟨haM, hak⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy (xbar a) (xbar k) with hxlt | hxeq | hxgt
          · exact Or.inl ⟨haM, hak, hxlt⟩
          · exact absurd (xbar.injective hxeq) hak.ne
          · exact Or.inr ⟨hak, hxgt⟩
        · rcases h with ⟨haM, hak, _⟩ | ⟨hak, _⟩
          · exact ⟨haM, hak⟩
          · exact ⟨hMspec.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak, ‹_›⟩), hak⟩
      have hdj : Disjoint (M ∩ N₁₁) N₁₂ :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right hdj11_12
      have hcard_filter : #(M.filter (· < k)) = #(M ∩ N₁₁) + #N₁₂ := by
        rw [hsub, Finset.card_union_of_disjoint hdj]
      rw [← hcard_filter, Finset.card_subtype]
      congr 1
      ext a
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ ha.1
    have hcardB : #B = #(M ∩ N₁₁) + #(M ∩ N₂₁) := by
      have hsub : M.filter (fun a ↦ xbar a < xbar k) = (M ∩ N₁₁) ∪ (M ∩ N₂₁) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, N₁₁, N₂₁,
          mem_quadN₁₁_iff, mem_quadN₂₁_iff]
        refine ⟨fun ⟨haM, hxa⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy a k with hlt | rfl | hgt
          · exact Or.inl ⟨haM, hlt, hxa⟩
          · exact absurd hxa (lt_irrefl _)
          · exact Or.inr ⟨haM, hgt, hxa⟩
        · rcases h with ⟨haM, _, hxa⟩ | ⟨haM, _, hxa⟩
          · exact ⟨haM, hxa⟩
          · exact ⟨haM, hxa⟩
      have hdj : Disjoint (M ∩ N₁₁) (M ∩ N₂₁) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdj11_21)
      have hcard_filter : #(M.filter (fun a ↦ xbar a < xbar k)) = #(M ∩ N₁₁) + #(M ∩ N₂₁) := by
        rw [hsub, Finset.card_union_of_disjoint hdj]
      rw [← hcard_filter, Finset.card_subtype]
      congr 1
      ext a
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ ha.1
    have hset_eq : {τ : Equiv.Perm {i : Fin n // i ∈ M} |
        (⟨M, τ⟩ : MarkedPerm n) ∈ unmarkedRecordEvent xbar k} =
          {τ : Equiv.Perm {i : Fin n // i ∈ M} | ∀ x ∈ A, τ x ∈ B} := by
      ext τ
      simp only [Set.mem_ofPred_eq, mem_unmarkedRecordEvent_iff_quad]
      refine ⟨fun ⟨_, _, hperm⟩ x hx ↦ ?_, fun hτ ↦ ⟨hkM, hMspec.2.2, fun j hj hjk ↦ ?_⟩⟩
      · have hxlt : x.1 < k := (Finset.mem_filter.mp (Finset.mem_subtype.mp hx)).2
        have hnot := hperm x.1 x.2 hxlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have hne : (τ x).1 ≠ k := fun heq ↦ hkM (heq ▸ (τ x).2)
        have hlt : xbar (τ x).1 < xbar k :=
          lt_of_le_of_ne hnot (fun heq ↦ hne (xbar.injective heq))
        exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨(τ x).2, hlt⟩)
      · have hmem : τ ⟨j, hj⟩ ∈ B := hτ ⟨j, hj⟩ (Finset.mem_subtype.mpr
          (Finset.mem_filter.mpr ⟨hj, hjk⟩))
        have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp hmem)).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact hlt.le
    let _ : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ M}) := ⊤
    let _ : MeasurableSingletonClass (Equiv.Perm {i : Fin n // i ∈ M}) := ⟨fun _ ↦ trivial⟩
    rw [hset_eq, uniformMeasure_real_mapsTo_finset A B, Fintype.card_coe, hcardA, hcardB]
  rw [Finset.sum_congr rfl (fun M hM ↦ by rw [hfiber M hM])]
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun m m₁₁ m₂₁ _ ↦
    (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) *
      (((m).choose (m₁₁ + #N₁₂) : ℝ)⁻¹ * ((m₁₁ + m₂₁).choose (m₁₁ + #N₁₂) : ℝ))
  have hsum_eq := sum_adm_subsets_eq_sum_three (∅ : Finset (Fin n)) {k} N₁₁ N₁₂ N₂₁ N₂₂
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    hdjOut11 hdjOut12 hdjOut21 hdjOut22
    hdj11_12 hdj11_21 hdj11_22 hdj12_21 hdj12_22 hdj21_22 huniv_part F
  rw [Finset.card_empty, zero_add] at hsum_eq
  refine hsum_eq.trans ?_
  refine Finset.sum_congr rfl fun m₁₁ _ ↦ Finset.sum_congr rfl fun m₂₁ _ ↦
    Finset.sum_congr rfl fun m₂₂ _ ↦ ?_
  dsimp only [F]
  have hsum1 : #N₁₂ + m₁₁ + m₂₁ + m₂₂ = m₁₁ + #N₁₂ + m₂₁ + m₂₂ := by omega
  rw [hsum1]
  ring

/-- Repaired exact formula for $\mathbb{P}(B_{\ell, k})$ tracking $m_{1,1}$, the
$\bar x_k \ne \ell$ marking requirement, and the position of $\bar x^{-1}(\ell)$ and value of
$\bar x_k$ relative to $k$ and $\ell$. -/
theorem probReal_markedValueRecordAtEvent_eq (n : ℕ) (xbar : Equiv.Perm (Fin n)) (ℓ k : Fin n)
    (p : unitInterval) :
    (markedPermMeasure n p).real (markedValueRecordAtEvent xbar ℓ k) =
      let N₁₁ := quadN₁₁ xbar k ℓ
      let N₁₂ := quadN₁₂ xbar k ℓ
      let N₂₁ := quadN₂₁ xbar k ℓ
      let N₂₂ := quadN₂₂ xbar k ℓ
      let c₀ : ℕ := if xbar k = ℓ then 0 else 1
      let δ₁ : ℕ := if xbar⁻¹ ℓ < k then 1 else 0
      let δ₂ : ℕ := if xbar k < ℓ then 1 else 0
      ∑ m₁₁ ∈ Finset.range (#N₁₁ + 1),
        ∑ m₂₁ ∈ Finset.range (#N₂₁ + 1),
          ∑ m₂₂ ∈ Finset.range (#N₂₂ + 1),
            ((#N₁₁).choose m₁₁ : ℝ) * ((#N₂₁).choose m₂₁ : ℝ) * ((#N₂₂).choose m₂₂ : ℝ) *
              ((((c₀ + m₁₁ + #N₁₂ + m₂₁ + m₂₂ + 1 : ℕ) : ℝ) *
                  ((c₀ + m₁₁ + #N₁₂ + m₂₁ + m₂₂).choose (m₁₁ + #N₁₂ + δ₁) : ℝ))⁻¹ *
                ((m₁₁ + m₂₁ + δ₂).choose (m₁₁ + #N₁₂ + δ₁) : ℝ)) *
              (p : ℝ) ^ (c₀ + m₁₁ + #N₁₂ + m₂₁ + m₂₂ + 1) *
              (1 - (p : ℝ)) ^ (n - 1 - (c₀ + m₁₁ + #N₁₂ + m₂₁ + m₂₂)) := by
  classical
  let a₀ : Fin n := xbar⁻¹ ℓ
  let N₁₁ := quadN₁₁ xbar k ℓ
  let N₁₂ := quadN₁₂ xbar k ℓ
  let N₂₁ := quadN₂₁ xbar k ℓ
  let N₂₂ := quadN₂₂ xbar k ℓ
  let C : Finset (Fin n) := {k, a₀}
  have hC_card : #C = (if xbar k = ℓ then 0 else 1) + 1 := by
    by_cases h : xbar k = ℓ
    · have ha : a₀ = k := xbar.symm_apply_eq.mpr h.symm
      simp [C, h, ha]
    · have ha : k ≠ a₀ := fun hka ↦ h (by rw [hka]; simp [a₀])
      simp [C, h, Finset.card_pair ha]
  have hdisj_k := quadN_notMem_of_eq xbar k ℓ k (Or.inl rfl)
  have hdisj_a₀ := quadN_notMem_of_eq xbar k ℓ a₀ (Or.inr (xbar.apply_symm_apply ℓ))
  obtain ⟨hdj11_12, hdj11_21, hdj11_22, hdj12_21, hdj12_22, hdj21_22⟩ :=
    quadN_pairwise_disjoint xbar k ℓ
  have hdjC11 : Disjoint C N₁₁ := Finset.disjoint_left.mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hdisj_k.1
    · rw [Finset.mem_singleton.mp ha']; exact hdisj_a₀.1
  have hdjC12 : Disjoint C N₁₂ := Finset.disjoint_left.mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hdisj_k.2.1
    · rw [Finset.mem_singleton.mp ha']; exact hdisj_a₀.2.1
  have hdjC21 : Disjoint C N₂₁ := Finset.disjoint_left.mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hdisj_k.2.2.1
    · rw [Finset.mem_singleton.mp ha']; exact hdisj_a₀.2.2.1
  have hdjC22 : Disjoint C N₂₂ := Finset.disjoint_left.mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hdisj_k.2.2.2
    · rw [Finset.mem_singleton.mp ha']; exact hdisj_a₀.2.2.2
  have huniv_part : ∀ a : Fin n, a ∉ C → a ∉ (∅ : Finset (Fin n)) →
      a ∈ N₁₁ ∨ a ∈ N₁₂ ∨ a ∈ N₂₁ ∨ a ∈ N₂₂ := by
    intro a haC _
    have hak : a ≠ k := fun h ↦ haC (Finset.mem_insert.mpr (Or.inl h))
    have haa₀ : a ≠ a₀ := fun h ↦ haC (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have hxaℓ : xbar a ≠ ℓ := fun h ↦ haa₀ (xbar.symm_apply_eq.mpr h.symm).symm
    simp only [N₁₁, N₁₂, N₂₁, N₂₂, mem_quadN₁₁_iff, mem_quadN₁₂_iff, mem_quadN₂₁_iff,
      mem_quadN₂₂_iff]
    rcases lt_trichotomy a k with hlt | heq | hgt
    · rcases lt_trichotomy (xbar a) ℓ with hxlt | hxeq | hxgt
      · exact Or.inl ⟨hlt, hxlt⟩
      · exact absurd hxeq hxaℓ
      · exact Or.inr (Or.inl ⟨hlt, hxgt⟩)
    · exact absurd heq hak
    · rcases lt_trichotomy (xbar a) ℓ with hxlt | hxeq | hxgt
      · exact Or.inr (Or.inr (Or.inl ⟨hgt, hxlt⟩))
      · exact absurd hxeq hxaℓ
      · exact Or.inr (Or.inr (Or.inr ⟨hgt, hxgt⟩))
  have hadm_iff (M : Finset (Fin n)) (τ : Equiv.Perm {i : Fin n // i ∈ M}) :
      (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k ↔
        ∃ (hkM : k ∈ M) (ha₀M : a₀ ∈ M), N₁₂ ⊆ M ∧
          τ ⟨k, hkM⟩ = ⟨a₀, ha₀M⟩ ∧
          ∀ j : {i : Fin n // i ∈ M}, j.1 < k → xbar (τ j).1 < ℓ := by
    rw [mem_markedValueRecordAtEvent_iff, isLTRMax_iff]
    refine ⟨fun ⟨hkM, hval, hmax⟩ ↦ ?_, fun ⟨hkM, ha₀M, hN₁₂, hτk, hperm⟩ ↦ ⟨hkM, ?_, ?_⟩⟩
    · have hτk_eq : (τ ⟨k, hkM⟩).1 = a₀ := by
        rw [markedPermApply_of_mem _ hkM] at hval
        exact (xbar.symm_apply_eq.mpr hval.symm).symm
      have ha₀M : a₀ ∈ M := hτk_eq ▸ (τ ⟨k, hkM⟩).2
      refine ⟨hkM, ha₀M, ?_, Subtype.ext hτk_eq, fun j hj ↦ ?_⟩
      · intro a ha
        obtain ⟨hak, hxa⟩ := (mem_quadN₁₂_iff _ _ _ _).mp ha
        by_contra haM
        have hlt := hmax a hak
        rw [markedPermApply_of_notMem _ haM, hval] at hlt
        exact lt_asymm hlt hxa
      · have hlt := hmax j.1 hj
        rw [markedPermApply_of_mem _ j.2, hval] at hlt
        exact hlt
    · rw [markedPermApply_of_mem _ hkM, hτk]
      simp [a₀]
    · intro j hj
      have hxa₀ : xbar a₀ = ℓ := xbar.apply_symm_apply ℓ
      by_cases hjM : j ∈ M
      · rw [markedPermApply_of_mem _ hjM, markedPermApply_of_mem _ hkM, hτk, hxa₀]
        exact hperm ⟨j, hjM⟩ hj
      · rw [markedPermApply_of_notMem _ hjM, markedPermApply_of_mem _ hkM, hτk, hxa₀]
        by_contra hle
        simp only [not_lt] at hle
        rcases eq_or_lt_of_le hle with heq | hgt
        · have hj_eq : j = a₀ := xbar.injective (heq.symm.trans hxa₀.symm)
          exact hjM (hj_eq ▸ ha₀M)
        · exact hjM (hN₁₂ ((mem_quadN₁₂_iff _ _ _ _).mpr ⟨hj, hgt⟩))
  rw [probReal_markedPermMeasure_eq_sum_uniformMeasure]
  let S_adm : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun M : Finset (Fin n) ↦
      C ⊆ M ∧ Disjoint (∅ : Finset (Fin n)) M ∧ N₁₂ ⊆ M)
  have hsum_filter :
      (∑ M : Finset (Fin n), (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k}) =
        ∑ M ∈ S_adm, (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
          (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
            {τ : Equiv.Perm {i : Fin n // i ∈ M} |
              (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun M ↦ C ⊆ M ∧ Disjoint (∅ : Finset (Fin n)) M ∧ N₁₂ ⊆ M)]
    have hzero :
        (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin n) ↦
            ¬(C ⊆ M ∧ Disjoint (∅ : Finset (Fin n)) M ∧ N₁₂ ⊆ M)),
          (p : ℝ) ^ #M * (1 - (p : ℝ)) ^ (n - #M) *
            (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
              {τ : Equiv.Perm {i : Fin n // i ∈ M} |
                (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k}) = 0 := by
      refine Finset.sum_eq_zero fun M hM ↦ ?_
      have hbad : ¬(C ⊆ M ∧ Disjoint (∅ : Finset (Fin n)) M ∧ N₁₂ ⊆ M) :=
        (Finset.mem_filter.mp hM).2
      have hset : {τ : Equiv.Perm {i : Fin n // i ∈ M} |
          (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} = ∅ := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        obtain ⟨hkM, ha₀M, hN₁₂, _, _⟩ := (hadm_iff M τ).mp hmem
        refine hbad ⟨?_, Finset.disjoint_empty_left M, hN₁₂⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hkM
        · exact Finset.mem_singleton.mp ha' ▸ ha₀M
      rw [hset, measureReal_empty, mul_zero]
    rw [hzero, add_zero]
  rw [hsum_filter]
  have hfiber (M : Finset (Fin n)) (hM : M ∈ S_adm) :
      (@Equiv.Perm.uniformMeasure {i : Fin n // i ∈ M} ⊤).real
          {τ : Equiv.Perm {i : Fin n // i ∈ M} |
            (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} =
        (((#M : ℝ) * ((#M - 1).choose (#(M ∩ N₁₁) + #N₁₂ + if a₀ < k then 1 else 0) : ℝ))⁻¹ *
          ((#(M ∩ N₁₁) + #(M ∩ N₂₁) + if xbar k < ℓ then 1 else 0).choose
            (#(M ∩ N₁₁) + #N₁₂ + if a₀ < k then 1 else 0) : ℝ)) := by
    have hMspec := (Finset.mem_filter.mp hM).2
    have hkM : k ∈ M := hMspec.1 (Finset.mem_insert_self k _)
    have ha₀M : a₀ ∈ M := hMspec.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₀))
    let k' : {i : Fin n // i ∈ M} := ⟨k, hkM⟩
    let a₀' : {i : Fin n // i ∈ M} := ⟨a₀, ha₀M⟩
    let A : Finset {i : Fin n // i ∈ M} := (M.filter (· < k)).subtype (· ∈ M)
    let B : Finset {i : Fin n // i ∈ M} := (M.filter (fun a ↦ xbar a < ℓ)).subtype (· ∈ M)
    have hk'A : k' ∉ A := fun h ↦ lt_irrefl k (Finset.mem_filter.mp (Finset.mem_subtype.mp h)).2
    have ha₀'B : a₀' ∉ B := by
      intro h
      have hlt := (Finset.mem_filter.mp (Finset.mem_subtype.mp h)).2
      have hxa₀ : xbar a₀ = ℓ := xbar.apply_symm_apply ℓ
      simp only [a₀'] at hlt
      rw [hxa₀] at hlt
      exact lt_irrefl ℓ hlt
    have hcardA : #A = #(M ∩ N₁₁) + #N₁₂ + if a₀ < k then 1 else 0 := by
      have hsub : M.filter (· < k) =
          (M ∩ N₁₁) ∪ N₁₂ ∪ (if a₀ < k then ({a₀} : Finset (Fin n)) else ∅) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, N₁₁, N₁₂,
          mem_quadN₁₁_iff, mem_quadN₁₂_iff]
        split_ifs with ha₀k
        · simp only [Finset.mem_singleton]
          refine ⟨fun ⟨haM, hak⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_trichotomy (xbar a) ℓ with hxlt | hxeq | hxgt
            · exact Or.inl (Or.inl ⟨haM, hak, hxlt⟩)
            · exact Or.inr (xbar.symm_apply_eq.mpr hxeq.symm).symm
            · exact Or.inl (Or.inr ⟨hak, hxgt⟩)
          · rcases h with (⟨haM, hak, _⟩ | ⟨hak, _⟩) | rfl
            · exact ⟨haM, hak⟩
            · exact ⟨hMspec.2.2 ((mem_quadN₁₂_iff _ _ _ _).mpr ⟨hak, ‹_›⟩), hak⟩
            · exact ⟨ha₀M, ha₀k⟩
        · simp only [Finset.notMem_empty, or_false]
          refine ⟨fun ⟨haM, hak⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_trichotomy (xbar a) ℓ with hxlt | hxeq | hxgt
            · exact Or.inl ⟨haM, hak, hxlt⟩
            · have ha_eq : a = a₀ := (xbar.symm_apply_eq.mpr hxeq.symm).symm
              exact absurd (ha_eq ▸ hak) ha₀k
            · exact Or.inr ⟨hak, hxgt⟩
          · rcases h with ⟨haM, hak, _⟩ | ⟨hak, _⟩
            · exact ⟨haM, hak⟩
            · exact ⟨hMspec.2.2 ((mem_quadN₁₂_iff _ _ _ _).mpr ⟨hak, ‹_›⟩), hak⟩
      have hd1 : Disjoint (M ∩ N₁₁) N₁₂ :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right hdj11_12
      have hd2 : Disjoint ((M ∩ N₁₁) ∪ N₁₂) (if a₀ < k then ({a₀} : Finset (Fin n)) else ∅) := by
        split_ifs
        · simp only [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_inter, not_or]
          exact ⟨fun h ↦ hdisj_a₀.1 h.2, hdisj_a₀.2.1⟩
        · exact Finset.disjoint_empty_right _
      have hcard_if : #(if a₀ < k then ({a₀} : Finset (Fin n)) else ∅) =
          if a₀ < k then 1 else 0 := by split_ifs <;> simp
      have hcard_filter : #(M.filter (· < k)) = #(M ∩ N₁₁) + #N₁₂ + if a₀ < k then 1 else 0 := by
        rw [hsub, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_if]
      rw [← hcard_filter, Finset.card_subtype]
      congr 1
      ext a
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ ha.1
    have hcardB : #B = #(M ∩ N₁₁) + #(M ∩ N₂₁) + if xbar k < ℓ then 1 else 0 := by
      have hsub : M.filter (fun a ↦ xbar a < ℓ) =
          (M ∩ N₁₁) ∪ (M ∩ N₂₁) ∪ (if xbar k < ℓ then ({k} : Finset (Fin n)) else ∅) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, N₁₁, N₂₁,
          mem_quadN₁₁_iff, mem_quadN₂₁_iff]
        split_ifs with hxk
        · simp only [Finset.mem_singleton]
          refine ⟨fun ⟨haM, hxa⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_trichotomy a k with hlt | rfl | hgt
            · exact Or.inl (Or.inl ⟨haM, hlt, hxa⟩)
            · exact Or.inr rfl
            · exact Or.inl (Or.inr ⟨haM, hgt, hxa⟩)
          · rcases h with (⟨haM, _, hxa⟩ | ⟨haM, _, hxa⟩) | rfl
            · exact ⟨haM, hxa⟩
            · exact ⟨haM, hxa⟩
            · exact ⟨hkM, hxk⟩
        · simp only [Finset.notMem_empty, or_false]
          refine ⟨fun ⟨haM, hxa⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases lt_trichotomy a k with hlt | rfl | hgt
            · exact Or.inl ⟨haM, hlt, hxa⟩
            · exact absurd hxa hxk
            · exact Or.inr ⟨haM, hgt, hxa⟩
          · rcases h with ⟨haM, _, hxa⟩ | ⟨haM, _, hxa⟩
            · exact ⟨haM, hxa⟩
            · exact ⟨haM, hxa⟩
      have hd1 : Disjoint (M ∩ N₁₁) (M ∩ N₂₁) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdj11_21)
      have hd2 : Disjoint ((M ∩ N₁₁) ∪ (M ∩ N₂₁))
          (if xbar k < ℓ then ({k} : Finset (Fin n)) else ∅) := by
        split_ifs
        · simp only [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_inter, not_or]
          exact ⟨fun h ↦ hdisj_k.1 h.2, fun h ↦ hdisj_k.2.2.1 h.2⟩
        · exact Finset.disjoint_empty_right _
      have hcard_if : #(if xbar k < ℓ then ({k} : Finset (Fin n)) else ∅) =
          if xbar k < ℓ then 1 else 0 := by split_ifs <;> simp
      have hcard_filter : #(M.filter (fun a ↦ xbar a < ℓ)) =
          #(M ∩ N₁₁) + #(M ∩ N₂₁) + if xbar k < ℓ then 1 else 0 := by
        rw [hsub, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_if]
      rw [← hcard_filter, Finset.card_subtype]
      congr 1
      ext a
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun ha ↦ ha.1
    have hset_eq : {τ : Equiv.Perm {i : Fin n // i ∈ M} |
        (⟨M, τ⟩ : MarkedPerm n) ∈ markedValueRecordAtEvent xbar ℓ k} =
          {τ : Equiv.Perm {i : Fin n // i ∈ M} | τ k' = a₀' ∧ ∀ x ∈ A, τ x ∈ B} := by
      ext τ
      simp only [Set.mem_ofPred_eq, hadm_iff]
      refine ⟨fun ⟨_, _, _, hτk, hperm⟩ ↦ ⟨?_, fun x hx ↦ ?_⟩,
        fun ⟨hτk, hperm⟩ ↦ ⟨hkM, ha₀M, hMspec.2.2, hτk, fun j hj ↦ ?_⟩⟩
      · exact hτk
      · have hxlt : x.1 < k := (Finset.mem_filter.mp (Finset.mem_subtype.mp hx)).2
        exact Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨(τ x).2, hperm x hxlt⟩)
      · have hmem : τ j ∈ B :=
          hperm j (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨j.2, hj⟩))
        exact (Finset.mem_filter.mp (Finset.mem_subtype.mp hmem)).2
    let _ : MeasurableSpace (Equiv.Perm {i : Fin n // i ∈ M}) := ⊤
    let _ : MeasurableSingletonClass (Equiv.Perm {i : Fin n // i ∈ M}) := ⟨fun _ ↦ trivial⟩
    rw [hset_eq, uniformMeasure_real_apply_eq_and_mapsTo_finset k' a₀' A B hk'A ha₀'B,
      Fintype.card_coe, hcardA, hcardB]
  rw [Finset.sum_congr rfl (fun M hM ↦ by rw [hfiber M hM])]
  let δ₁ : ℕ := if a₀ < k then 1 else 0
  let δ₂ : ℕ := if xbar k < ℓ then 1 else 0
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun m m₁₁ m₂₁ _ ↦
    (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) *
      ((((m : ℝ) * ((m - 1).choose (m₁₁ + #N₁₂ + δ₁) : ℝ))⁻¹ *
        ((m₁₁ + m₂₁ + δ₂).choose (m₁₁ + #N₁₂ + δ₁) : ℝ)))
  have hsum_eq := sum_adm_subsets_eq_sum_three C (∅ : Finset (Fin n)) N₁₁ N₁₂ N₂₁ N₂₂
    (Finset.disjoint_empty_right _) hdjC11 hdjC12 hdjC21 hdjC22
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    hdj11_12 hdj11_21 hdj11_22 hdj12_21 hdj12_22 hdj21_22 huniv_part F
  refine hsum_eq.trans ?_
  refine Finset.sum_congr rfl fun m₁₁ _ ↦ Finset.sum_congr rfl fun m₂₁ _ ↦
    Finset.sum_congr rfl fun m₂₂ _ ↦ ?_
  dsimp only [F, a₀, δ₁, δ₂]
  rw [hC_card]
  have h1 : (if xbar k = ℓ then 0 else 1) + 1 + #N₁₂ + m₁₁ + m₂₁ + m₂₂ =
      (if xbar k = ℓ then 0 else 1) + m₁₁ + #N₁₂ + m₂₁ + m₂₂ + 1 := by omega
  have h2 : ((if xbar k = ℓ then 0 else 1) + m₁₁ + #N₁₂ + m₂₁ + m₂₂ + 1) - 1 =
      (if xbar k = ℓ then 0 else 1) + m₁₁ + #N₁₂ + m₂₁ + m₂₂ := by omega
  have h3 : n - ((if xbar k = ℓ then 0 else 1) + m₁₁ + #N₁₂ + m₂₁ + m₂₂ + 1) =
      n - 1 - ((if xbar k = ℓ then 0 else 1) + m₁₁ + #N₁₂ + m₂₁ + m₂₂) := by omega
  rw [h1, h2, h3]
  ring

end RepairedIdentities

end Papers.arxiv_2501_06905
