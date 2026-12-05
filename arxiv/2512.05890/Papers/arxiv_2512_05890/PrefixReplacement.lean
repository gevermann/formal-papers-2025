module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.ShiftStart

/-!
# Prefix-Replacement Counting Equivalences (`CompStartsWith`)

This module formalizes prefix predicates `CompStartsWith` on `Composition n` together with the
indexed and unindexed prefix-replacement counting equivalences derived from Theorem 2.4, from
Kassie Archer, Aaron Geary, and Robert P. Laudone, *Seaweed
algebras with restricted part sizes* (`arXiv:2512.05890v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_05890.CompStartsWith`,
  `Papers.arxiv_2512_05890.exists_of_compStartsWith`: composition prefix predicate and
  exact prefix/suffix decomposition.
- `Papers.arxiv_2512_05890.shiftStart_card_filter_unindexed_eq`,
  `Papers.arxiv_2512_05890.shiftStart_card_filter_eq`,
  `Papers.arxiv_2512_05890.shiftStart_card_filter_sub_eq`: general prefix-replacement counting
  equivalences on restricted indecomposable meanders.

## Source correspondence

- Section 2 (`lines 355–423`), Section 3 (`lines 603–615`, `748–765`), Section 4, and Section 5:
  `CompStartsWith`, `shiftStart_card_filter_*`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Prefix-replacement predicate `CompStartsWith` and counting equivalences -/

/-- Predicate that a composition `c : Composition n` begins with prefix `p : Composition a`. -/
@[expose] def CompStartsWith {n a : ℕ} (c : Composition n) (p : Composition a) : Prop :=
  p.blocks <+: c.blocks

@[simp]
theorem compStartsWith_iff {n a : ℕ} (c : Composition n) (p : Composition a) :
    CompStartsWith c p ↔ p.blocks <+: c.blocks :=
  Iff.rfl

theorem compStartsWith_append {a b : ℕ} (p : Composition a) (q : Composition b) :
    CompStartsWith (p.append q) p := by
  simp [CompStartsWith, Composition.append]

theorem compStartsWith_cast_iff {m n a : ℕ} (c : Composition m) (hmn : m = n)
    (p : Composition a) :
    CompStartsWith (c.cast hmn) p ↔ CompStartsWith c p := by
  subst hmn; rfl

/-- Splitting a composition `c : Composition n` along a prefix `p : Composition a`. -/
theorem exists_of_compStartsWith {n a : ℕ} {c : Composition n} {p : Composition a}
    (h : CompStartsWith c p) :
    ∃ (hle : a ≤ n) (q : Composition (n - a)), (p.append q).cast (Nat.add_sub_of_le hle) = c := by
  rcases h with ⟨rest, hrest⟩
  have hsum : a + rest.sum = n := by
    have := congr_arg List.sum hrest
    simpa [List.sum_append, p.blocks_sum, c.blocks_sum] using this
  let q : Composition (n - a) :=
    { blocks := rest
      blocks_pos := fun hx ↦ c.blocks_pos (by rw [← hrest]; simp [hx])
      blocks_sum := by omega }
  exact ⟨by omega, q, by ext1; simpa [q, Composition.append] using hrest⟩

private lemma comp_append_cast_inj {a b n : ℕ} {p : Composition a} {q₁ q₂ : Composition b}
    (h : a + b = n) (heq : (p.append q₁).cast h = (p.append q₂).cast h) : q₁ = q₂ := by
  ext1; simpa [Composition.append] using congr_arg Composition.blocks heq

private lemma isIndecomposable_cast_iff {m n : ℕ} (M : Meander m) (hmn : m = n) :
    (M.cast hmn).IsIndecomposable ↔ M.IsIndecomposable := by
  subst hmn; simp

private lemma shiftStart_card_filter_general
    {J : Set ℕ} {k₁ ℓ₁ k₂ ℓ₂ m n : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂) (hkn : k₁ ≤ n)
    (hlam₁ : HasPartsIn J lam₁) (hmu₁ : HasPartsIn J mu₁)
    (hlam₂ : HasPartsIn J lam₂) (hmu₂ : HasPartsIn J mu₂)
    (hindec : ∀ (alpha : Composition (n - k₁)) (beta : Composition (n - ℓ₁)),
      HasPartsIn J alpha → HasPartsIn J beta →
      ((⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ :
          Meander (k₁ + (n - k₁))).IsIndecomposable ↔
       (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ :
          Meander (k₂ + (n - k₁))).IsIndecomposable))
    (Q₁ : Meander n → Prop) (Q₂ : Meander (n - k₁ + k₂) → Prop)
    (hQ : ∀ (α : Composition (n - k₁)) (β : Composition (n - ℓ₁)),
      Q₁ ((⟨lam₁.append α, (mu₁.append β).cast (by omega)⟩ : Meander (k₁ + (n - k₁))).cast
          (by omega)) ↔
      Q₂ ((⟨lam₂.append α, (mu₂.append β).cast (by omega)⟩ : Meander (k₂ + (n - k₁))).cast
          (by omega)))
    [DecidablePred fun M : Meander n ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ Q₁ M]
    [DecidablePred fun M' : Meander (n - k₁ + k₂) ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧ Q₂ M'] :
    ((restrictedIndecompMeanders J n).filter fun M ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ Q₁ M).card =
    ((restrictedIndecompMeanders J (n - k₁ + k₂)).filter fun M' ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧ Q₂ M').card := by
  classical
  let split₁ : Meander n → Composition (n - k₁) × Composition (n - ℓ₁) := fun M ↦
    if h : CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ then
      (Classical.choose (exists_of_compStartsWith h.1).2,
       Classical.choose (exists_of_compStartsWith h.2).2)
    else (Composition.ones (n - k₁), Composition.ones (n - ℓ₁))
  let build₁ : Composition (n - k₁) × Composition (n - ℓ₁) → Meander n := fun p ↦
    (⟨lam₁.append p.1, (mu₁.append p.2).cast (by omega)⟩ : Meander (k₁ + (n - k₁))).cast (by omega)
  let build₂ : Composition (n - k₁) × Composition (n - ℓ₁) → Meander (n - k₁ + k₂) := fun p ↦
    (⟨lam₂.append p.1, (mu₂.append p.2).cast (by omega)⟩ : Meander (k₂ + (n - k₁))).cast (by omega)
  have hsplit₁_spec : ∀ M : Meander n, CompStartsWith M.upper lam₁ → CompStartsWith M.lower mu₁ →
      (lam₁.append (split₁ M).1).cast (by omega) = M.upper ∧
      (mu₁.append (split₁ M).2).cast (by omega) = M.lower := fun M hu hl ↦ by
    have h := And.intro hu hl; simp only [split₁, h]
    exact ⟨Classical.choose_spec (exists_of_compStartsWith h.1).2,
      Classical.choose_spec (exists_of_compStartsWith h.2).2⟩
  apply Finset.card_bij (fun M _ ↦ build₂ (split₁ M))
  · intro M hM
    simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff]
      at hM ⊢
    rcases hM with ⟨⟨hInd, hPu, hPl⟩, hSu, hSl, hQ1⟩
    have hsp := hsplit₁_spec M hSu hSl
    have hα : HasPartsIn J (split₁ M).1 := by
      rw [← hsp.1, hasPartsIn_cast_iff, hasPartsIn_append_iff] at hPu; exact hPu.2
    have hβ : HasPartsIn J (split₁ M).2 := by
      rw [← hsp.2, hasPartsIn_cast_iff, hasPartsIn_append_iff] at hPl; exact hPl.2
    have hM_eq : M = build₁ (split₁ M) := by
      refine Meander.ext (by simp [build₁, hsp.1]) ?_; rw [← hsp.2]; ext1; simp [build₁]
    have hQ' : Q₁ (build₁ (split₁ M)) ↔ Q₂ (build₂ (split₁ M)) := hQ _ _
    have hQ2 := hQ'.mp (by rwa [← hM_eq])
    rw [hM_eq] at hInd; simp only [build₁, isIndecomposable_cast_iff] at hInd
    refine ⟨⟨?_, by simp [build₂, hlam₂, hα], by simp [build₂, hmu₂, hβ]⟩,
      by simp [build₂], by simp [build₂], hQ2⟩
    dsimp [build₂]; rw [isIndecomposable_cast_iff]; exact (hindec _ _ hα hβ).mp hInd
  · intro M₁ h₁ M₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
    have hsp₁ := hsplit₁_spec M₁ h₁.2.1 h₁.2.2.1; have hsp₂ := hsplit₁_spec M₂ h₂.2.1 h₂.2.2.1
    have h1 : (split₁ M₁).1 = (split₁ M₂).1 :=
      comp_append_cast_inj _ (by simpa [build₂] using congr_arg Meander.upper heq)
    have hl := congr_arg Meander.lower heq; simp only [build₂, Meander.cast_lower] at hl
    have h2 : (split₁ M₁).2 = (split₁ M₂).2 :=
      comp_append_cast_inj (p := mu₂) (by omega : ℓ₂ + (n - ℓ₁) = n - k₁ + k₂)
        (by ext1; simpa [Composition.append] using congr_arg Composition.blocks hl)
    exact Meander.ext (by rw [← hsp₁.1, ← hsp₂.1, h1]) (by rw [← hsp₁.2, ← hsp₂.2, h2])
  · intro M' hM'
    simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff] at hM'
    rcases hM' with ⟨⟨hInd', hPu', hPl'⟩, hSu', hSl', hQ2⟩
    rcases exists_of_compStartsWith hSu' with ⟨_, α, hα_eq⟩
    rcases exists_of_compStartsWith hSl' with ⟨_, β, hβ_eq⟩
    let α' : Composition (n - k₁) := α.cast (by omega)
    let β' : Composition (n - ℓ₁) := β.cast (by omega)
    have hα_parts : HasPartsIn J α' := by
      rw [← hα_eq, hasPartsIn_cast_iff, hasPartsIn_append_iff] at hPu'; simpa [α'] using hPu'.2
    have hβ_parts : HasPartsIn J β' := by
      rw [← hβ_eq, hasPartsIn_cast_iff, hasPartsIn_append_iff] at hPl'; simpa [β'] using hPl'.2
    have hM'_eq : M' = build₂ (α', β') := by
      refine Meander.ext ?_ ?_ <;> [rw [← hα_eq]; rw [← hβ_eq]] <;>
        exact Composition.ext (by simp [build₂, α', β', Composition.append])
    have hInd_M : (build₁ (α', β')).IsIndecomposable := by
      dsimp [build₁]; rw [isIndecomposable_cast_iff, hindec α' β' hα_parts hβ_parts,
        ← isIndecomposable_cast_iff _ (by omega : k₂ + (n - k₁) = n - k₁ + k₂)]
      simpa [build₂, ← hM'_eq] using hInd'
    have hQ' : Q₁ (build₁ (α', β')) ↔ Q₂ (build₂ (α', β')) := hQ _ _
    refine ⟨build₁ (α', β'), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff, Meander.hasPartsIn_iff]
      exact ⟨⟨hInd_M, by simp [build₁, hlam₁, hα_parts], by simp [build₁, hmu₁, hβ_parts]⟩,
        by simp [build₁], by simp [build₁], hQ'.mpr (by rwa [← hM'_eq])⟩
    · have hsp := hsplit₁_spec (build₁ (α', β')) (by simp [build₁]) (by simp [build₁])
      have h1 : (split₁ (build₁ (α', β'))).1 = α' :=
        comp_append_cast_inj _ (by simpa [build₁] using hsp.1)
      have h2 : (split₁ (build₁ (α', β'))).2 = β' :=
        comp_append_cast_inj (p := mu₁) (by omega : ℓ₁ + (n - ℓ₁) = n) (by
          ext1; simpa [build₁, Composition.append] using congr_arg Composition.blocks hsp.2)
      rw [hM'_eq]; congr 1; exact Prod.ext h1 h2

/-- Unindexed prefix-replacement counting equivalence (used e.g. for Section 5 `{1, 6}`). -/
theorem shiftStart_card_filter_unindexed_eq
    {J : Set ℕ} {k₁ ℓ₁ k₂ ℓ₂ m n : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂) (hkn : k₁ ≤ n)
    (hlam₁ : HasPartsIn J lam₁) (hmu₁ : HasPartsIn J mu₁)
    (hlam₂ : HasPartsIn J lam₂) (hmu₂ : HasPartsIn J mu₂)
    (hindec : ∀ (alpha : Composition (n - k₁)) (beta : Composition (n - ℓ₁)),
      HasPartsIn J alpha → HasPartsIn J beta →
      ((⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ :
          Meander (k₁ + (n - k₁))).IsIndecomposable ↔
       (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ :
          Meander (k₂ + (n - k₁))).IsIndecomposable))
    [DecidablePred fun M : Meander n ↦ CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁]
    [DecidablePred fun M' : Meander (n - k₁ + k₂) ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂] :
    ((restrictedIndecompMeanders J n).filter fun M ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁).card =
    ((restrictedIndecompMeanders J (n - k₁ + k₂)).filter fun M' ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂).card := by
  classical
  have hgen := shiftStart_card_filter_general hkm₁ hkm₂ hkn hlam₁ hmu₁ hlam₂ hmu₂ hindec
    (fun _ ↦ True) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  convert hgen using 2 <;> ext M <;> simp

/-- Theorem 2.4 prefix-replacement counting equivalence (equality form). -/
theorem shiftStart_card_filter_eq
    {J : Set ℕ} {k₁ ℓ₁ k₂ ℓ₂ m n k : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂) (hkn : k₁ ≤ n)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (hlam₁ : HasPartsIn J lam₁) (hmu₁ : HasPartsIn J mu₁)
    (hlam₂ : HasPartsIn J lam₂) (hmu₂ : HasPartsIn J mu₂)
    (hindec : ∀ (alpha : Composition (n - k₁)) (beta : Composition (n - ℓ₁)),
      HasPartsIn J alpha → HasPartsIn J beta →
      ((⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ :
          Meander (k₁ + (n - k₁))).IsIndecomposable ↔
       (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ :
          Meander (k₂ + (n - k₁))).IsIndecomposable))
    [DecidablePred fun M : Meander n ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ M.meanderIndex = k]
    [DecidablePred fun M' : Meander (n - k₁ + k₂) ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧
      M'.meanderIndex +
        (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderIndex =
        k +
        (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderIndex] :
    ((restrictedIndecompMeanders J n).filter fun M ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ M.meanderIndex = k).card =
    ((restrictedIndecompMeanders J (n - k₁ + k₂)).filter fun M' ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧
      M'.meanderIndex +
        (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderIndex =
        k +
        (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderIndex).card := by
  classical
  refine shiftStart_card_filter_general hkm₁ hkm₂ hkn hlam₁ hmu₁ hlam₂ hmu₂ hindec _ _ fun α β ↦ ?_
  have hs := shiftStart_meanderIndex hkm₁ hkm₂ hword α β (by omega)
  simp only [Meander.meanderIndex_cast]; omega

/-- Theorem 2.4 prefix-replacement counting equivalence (subtraction form). -/
theorem shiftStart_card_filter_sub_eq
    {J : Set ℕ} {k₁ ℓ₁ k₂ ℓ₂ m n k : ℕ}
    {lam₁ : Composition k₁} {mu₁ : Composition ℓ₁}
    {lam₂ : Composition k₂} {mu₂ : Composition ℓ₂}
    (hkm₁ : ℓ₁ + m = k₁) (hkm₂ : ℓ₂ + m = k₂) (hkn : k₁ ≤ n)
    (hword : connectivityWord ⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ m (by omega) =
             connectivityWord ⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ m (by omega))
    (hlam₁ : HasPartsIn J lam₁) (hmu₁ : HasPartsIn J mu₁)
    (hlam₂ : HasPartsIn J lam₂) (hmu₂ : HasPartsIn J mu₂)
    (hindec : ∀ (alpha : Composition (n - k₁)) (beta : Composition (n - ℓ₁)),
      HasPartsIn J alpha → HasPartsIn J beta →
      ((⟨lam₁.append alpha, (mu₁.append beta).cast (by omega)⟩ :
          Meander (k₁ + (n - k₁))).IsIndecomposable ↔
       (⟨lam₂.append alpha, (mu₂.append beta).cast (by omega)⟩ :
          Meander (k₂ + (n - k₁))).IsIndecomposable))
    [DecidablePred fun M : Meander n ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ M.meanderIndex = k]
    [DecidablePred fun M' : Meander (n - k₁ + k₂) ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧
      M'.meanderIndex = k +
        (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderIndex -
        (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderIndex] :
    ((restrictedIndecompMeanders J n).filter fun M ↦
      CompStartsWith M.upper lam₁ ∧ CompStartsWith M.lower mu₁ ∧ M.meanderIndex = k).card =
    ((restrictedIndecompMeanders J (n - k₁ + k₂)).filter fun M' ↦
      CompStartsWith M'.upper lam₂ ∧ CompStartsWith M'.lower mu₂ ∧
      M'.meanderIndex = k +
        (⟨lam₂, (mu₂.append (Composition.ones m)).cast hkm₂⟩ : Meander k₂).meanderIndex -
        (⟨lam₁, (mu₁.append (Composition.ones m)).cast hkm₁⟩ : Meander k₁).meanderIndex).card := by
  classical
  rw [shiftStart_card_filter_eq hkm₁ hkm₂ hkn hword hlam₁ hmu₁ hlam₂ hmu₂ hindec]
  congr 1; ext M'; simp only [Finset.mem_filter, mem_restrictedIndecompMeanders_iff]
  refine ⟨fun ⟨h, hSu, hSl, hIdx⟩ ↦ ⟨h, hSu, hSl, by omega⟩, fun ⟨h, hSu, hSl, hIdx⟩ ↦ ?_⟩
  have hpos : 1 ≤ M'.meanderIndex :=
    M'.one_le_meanderIndex ((Meander.isIndecomposable_def M').mp h.1).1
  exact ⟨h, hSu, hSl, by omega⟩

end Papers.arxiv_2512_05890
end
