module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.MainDecompHelpers

/-!
# Non-Spectral and Exception-Fiber (`S_E`) Upper Bound for Section 3 Decomposition

This module proves the sharp Section 3 upper bound on the sum over all `D ∈ (S' + S' + S') \ S'`:
`∑ D ∈ (S' + S' + S').filter (· ∉ S'), ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D,`
`l6Term c' t u` for any finite subset `S' ⊆ lacunarySpec lam` (`IsLacunaryThree lam`), combining
the Cauchy–Schwarz bound `l6Term_le_ampVal_mul`, the `P(3)` exception structure (`p3Points`,
`p3ExceptionsOneRep`, `p3ExceptionsBothRep`), and `2xy ≤ x²/ε + ε y²` with `ε ∈ {1, 2, 7 / 25}`,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.sum_exc_l6Term_le`.

## Source correspondence

Supports `SFE.tex` (`arXiv:2510.20934v1`), Section 3, bound for `S_E` via Systems (7)–(11).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

open scoped Pointwise

private def repElem (t : ℤ × ℤ × ℤ) : ℤ :=
  if t.1 = t.2.1 then t.1 else if t.1 = t.2.2 then t.1 else t.2.1

private def otherElem (t : ℤ × ℤ × ℤ) : ℤ :=
  if t.1 = t.2.1 then t.2.2 else if t.1 = t.2.2 then t.2.1 else t.1

private noncomputable def excCoeff (t : ℤ × ℤ × ℤ) : ℝ :=
  if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then 12
  else if t.1 = t.2.1 ∧ t.2.1 = t.2.2 then 3
  else if otherElem t = 0 then (if (repElem t).natAbs < 3 then (96 / 25 : ℝ) else 6)
  else if ((repElem t).natAbs = 1 ∧ (otherElem t).natAbs = 4) ∨
      ((repElem t).natAbs = 2 ∧ (otherElem t).natAbs = 8) then (96 / 7 : ℝ)
  else 9

private lemma excCoeff_nonneg (t : ℤ × ℤ × ℤ) : 0 ≤ excCoeff t := by
  dsimp [excCoeff]; split_ifs <;> norm_num

private lemma multiset_aba (a b : ℤ) : ({a, b, a} : Multiset ℤ) = {a, a, b} :=
  congrArg (insert a) (Multiset.pair_comm b a)

private lemma multiset_baa (a b : ℤ) : ({b, a, a} : Multiset ℤ) = {a, a, b} := by
  have h1 : ({b, a, a} : Multiset ℤ) = ({a, b, a} : Multiset ℤ) := by
    simp only [Multiset.insert_eq_cons]
    exact Multiset.cons_swap b a {a}
  exact h1.trans (multiset_aba a b)

private lemma excCoeff_eq_12_of_nodup {m : Multiset ℤ} (hnd : m.Nodup) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m) : excCoeff t = 12 := by
  have htnd : ({t.1, t.2.1, t.2.2} : Multiset ℤ).Nodup := hm ▸ hnd
  simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
    Multiset.mem_singleton, not_or, Multiset.nodup_singleton, and_true] at htnd
  dsimp [excCoeff]; simp [htnd.1.1, htnd.1.2, htnd.2]

private lemma excCoeff_eq_3_of_aaa {a : ℤ} {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, a}) : excCoeff t = 3 := by
  have ht := filter_multiset_eq_aaa_subset {t} a
    (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, hm⟩)
  rw [Finset.mem_singleton] at ht
  subst ht
  dsimp [excCoeff]; simp

private lemma repElem_otherElem_of_aab {a b : ℤ} (hab : a ≠ b) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b}) :
    repElem t = a ∧ otherElem t = b ∧
      ¬ (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) := by
  have ht := filter_multiset_eq_aab_subset {t} a b
    (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, hm⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    simp [repElem, otherElem, hab, hab.symm]

private lemma excCoeff_aab_zero {a : ℤ} (ha0 : a ≠ 0) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, 0}) :
    excCoeff t = if a.natAbs < 3 then (96 / 25 : ℝ) else 6 := by
  rcases repElem_otherElem_of_aab ha0 hm with ⟨hr, ho, hnd, h3⟩
  dsimp [excCoeff]; simp only [hnd, h3, hr, ho, ↓reduceIte]

private lemma excCoeff_aab_nonzero {a b : ℤ} (hab : a ≠ b) (hb0 : b ≠ 0) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b}) :
    excCoeff t =
      if (a.natAbs = 1 ∧ b.natAbs = 4) ∨ (a.natAbs = 2 ∧ b.natAbs = 8)
      then (96 / 7 : ℝ) else 9 := by
  rcases repElem_otherElem_of_aab hab hm with ⟨hr, ho, hnd, h3⟩
  dsimp [excCoeff]; simp only [hnd, h3, hr, ho, hb0, ↓reduceIte]

private lemma nine_le_excCoeff_aab_nonzero {a b : ℤ} (hab : a ≠ b) (hb0 : b ≠ 0) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b}) : (9 : ℝ) ≤ excCoeff t := by
  rw [excCoeff_aab_nonzero hab hb0 hm]; split_ifs <;> norm_num

private lemma three_le_excCoeff_aab {a b : ℤ} (hab : a ≠ b) {t : ℤ × ℤ × ℤ}
    (hm : ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b}) : (3 : ℝ) ≤ excCoeff t := by
  by_cases hb0 : b = 0
  · subst hb0; rw [excCoeff_aab_zero hab hm]; split_ifs <;> norm_num
  · exact (by norm_num : (3 : ℝ) ≤ 9).trans (nine_le_excCoeff_aab_nonzero hab hb0 hm)

private lemma const_mul_sum_le_sum_excCoeff {c' : ℤ → ℂ} {F : Finset (ℤ × ℤ × ℤ)} {C : ℝ}
    (hC : ∀ t ∈ F, C ≤ excCoeff t) :
    C * ∑ t ∈ F, diagTerm c' t ≤ ∑ t ∈ F, excCoeff t * diagTerm c' t := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hC t ht) (diagTerm_nonneg c' t)

private lemma exists_eq_aaa_or_aab_of_not_nodup {m : Multiset ℤ} (hmc : m.card = 3)
    (hnd : ¬ m.Nodup) : ∃ a : ℤ, m = {a, a, a} ∨ ∃ b : ℤ, a ≠ b ∧ m = {a, a, b} := by
  rcases Multiset.card_eq_three.mp hmc with ⟨x, y, z, rfl⟩
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz; exact ⟨x, Or.inl rfl⟩
    · exact ⟨x, Or.inr ⟨z, hxz, rfl⟩⟩
  · by_cases hxz : x = z
    · subst hxz; exact ⟨x, Or.inr ⟨y, hxy, multiset_aba x y⟩⟩
    · by_cases hyz : y = z
      · subst hyz; exact ⟨y, Or.inr ⟨x, fun h ↦ hxy h.symm, multiset_baa y x⟩⟩
      · exfalso; apply hnd; simp [Multiset.insert_eq_cons, hxy, hxz, hyz]

private lemma sum_l6Term_le_sq_sum_ampVal (c' : ℤ → ℂ) (F : Finset (ℤ × ℤ × ℤ)) :
    ∑ t ∈ F, ∑ u ∈ F, l6Term c' t u ≤ (∑ t ∈ F, ampVal c' t) ^ 2 := by
  calc ∑ t ∈ F, ∑ u ∈ F, l6Term c' t u
      ≤ ∑ t ∈ F, ∑ u ∈ F, ampVal c' t * ampVal c' u :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun u _ ↦ l6Term_le_ampVal_mul c' t u
    _ = (∑ t ∈ F, ampVal c' t) ^ 2 := by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum F (ampVal c') (ampVal c' t)).symm

private lemma sq_sum_ampVal_eq_card_mul_sum_diagTerm (c' : ℤ → ℂ) (F : Finset (ℤ × ℤ × ℤ))
    (m₀ : Multiset ℤ) (hm : ∀ t ∈ F, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₀) :
    (∑ t ∈ F, ampVal c' t) ^ 2 = (F.card : ℝ) * ∑ t ∈ F, diagTerm c' t := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  · have hamp : ∀ t ∈ F, ampVal c' t = ampVal c' t₀ := fun t ht ↦
      ampVal_eq_of_multiset_eq c' ((hm t ht).trans (hm t₀ ht₀).symm)
    have hdiag : ∀ t ∈ F, diagTerm c' t = diagTerm c' t₀ := fun t ht ↦
      diagTerm_eq_of_multiset_eq c' ((hm t ht).trans (hm t₀ ht₀).symm)
    rw [Finset.sum_congr rfl hamp, Finset.sum_congr rfl hdiag]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_pow, ampVal_sq]
    ring

private lemma sum_l6Term_split_two_le (c' : ℤ → ℂ) (F F₁ F₂ : Finset (ℤ × ℤ × ℤ))
    (huni : F = F₁ ∪ F₂) (hdisj : Disjoint F₁ F₂) (m₁ m₂ : Multiset ℤ)
    (hm₁ : ∀ t ∈ F₁, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁)
    (hm₂ : ∀ t ∈ F₂, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂)
    {ε c₁ c₂ : ℝ} (hε : 0 < ε)
    (hc₁ : (1 + 1 / ε) * (F₁.card : ℝ) ≤ c₁) (hc₂ : (1 + ε) * (F₂.card : ℝ) ≤ c₂) :
    ∑ t ∈ F, ∑ u ∈ F, l6Term c' t u ≤
      c₁ * (∑ t ∈ F₁, diagTerm c' t) + c₂ * (∑ t ∈ F₂, diagTerm c' t) := by
  let X : ℝ := ∑ t ∈ F₁, ampVal c' t
  let Y : ℝ := ∑ t ∈ F₂, ampVal c' t
  have hsum_amp : ∑ t ∈ F, ampVal c' t = X + Y := by
    rw [huni, Finset.sum_union hdisj]
  have hineq : (X + Y) ^ 2 ≤ (1 + 1 / ε) * X ^ 2 + (1 + ε) * Y ^ 2 := by
    have hsq : 0 ≤ (X - ε * Y) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have hid : (1 + 1 / ε) * X ^ 2 + (1 + ε) * Y ^ 2 - (X + Y) ^ 2 = (X - ε * Y) ^ 2 / ε := by
      field_simp [hε.ne']; ring
    linarith
  have hX2 : X ^ 2 = (F₁.card : ℝ) * ∑ t ∈ F₁, diagTerm c' t :=
    sq_sum_ampVal_eq_card_mul_sum_diagTerm c' F₁ m₁ hm₁
  have hY2 : Y ^ 2 = (F₂.card : ℝ) * ∑ t ∈ F₂, diagTerm c' t :=
    sq_sum_ampVal_eq_card_mul_sum_diagTerm c' F₂ m₂ hm₂
  have hs₁ : 0 ≤ ∑ t ∈ F₁, diagTerm c' t :=
    Finset.sum_nonneg fun t _ ↦ diagTerm_nonneg c' t
  have hs₂ : 0 ≤ ∑ t ∈ F₂, diagTerm c' t :=
    Finset.sum_nonneg fun t _ ↦ diagTerm_nonneg c' t
  calc ∑ t ∈ F, ∑ u ∈ F, l6Term c' t u
      ≤ (∑ t ∈ F, ampVal c' t) ^ 2 := sum_l6Term_le_sq_sum_ampVal c' F
    _ = (X + Y) ^ 2 := by rw [hsum_amp]
    _ ≤ (1 + 1 / ε) * X ^ 2 + (1 + ε) * Y ^ 2 := hineq
    _ = ((1 + 1 / ε) * (F₁.card : ℝ)) * (∑ t ∈ F₁, diagTerm c' t) +
          ((1 + ε) * (F₂.card : ℝ)) * (∑ t ∈ F₂, diagTerm c' t) := by
        rw [hX2, hY2]; ring
    _ ≤ c₁ * (∑ t ∈ F₁, diagTerm c' t) + c₂ * (∑ t ∈ F₂, diagTerm c' t) :=
        add_le_add (mul_le_mul_of_nonneg_right hc₁ hs₁) (mul_le_mul_of_nonneg_right hc₂ hs₂)

private lemma card_le_of_not_nodup {m : Multiset ℤ} (hmc : m.card = 3) (hnd : ¬ m.Nodup)
    (F : Finset (ℤ × ℤ × ℤ)) (hm : ∀ t ∈ F, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m) :
    (∃ a : ℤ, m = {a, a, a} ∧ F.card ≤ 1) ∨
    (∃ a b : ℤ, a ≠ b ∧ m = {a, a, b} ∧ F.card ≤ 3) := by
  rcases exists_eq_aaa_or_aab_of_not_nodup hmc hnd with ⟨a, rfl | ⟨b, hab, rfl⟩⟩
  · left
    refine ⟨a, rfl, ?_⟩
    have hsub : F ⊆ (F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, a})) :=
      fun t ht ↦ Finset.mem_filter.mpr ⟨ht, hm t ht⟩
    exact (Finset.card_le_card hsub).trans (card_filter_multiset_eq_aaa_le F a)
  · right
    refine ⟨a, b, hab, rfl, ?_⟩
    have hsub : F ⊆ (F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b})) :=
      fun t ht ↦ Finset.mem_filter.mpr ⟨ht, hm t ht⟩
    exact (Finset.card_le_card hsub).trans (card_filter_multiset_eq_aab_le F a b)

private lemma card_le_of_nodup {m : Multiset ℤ} (hmc : m.card = 3)
    (F : Finset (ℤ × ℤ × ℤ)) (hm : ∀ t ∈ F, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m) :
    F.card ≤ 6 := by
  rcases Multiset.card_eq_three.mp hmc with ⟨a, b, c, rfl⟩
  have hsub : F ⊆ (F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, b, c})) :=
    fun t ht ↦ Finset.mem_filter.mpr ⟨ht, hm t ht⟩
  exact (Finset.card_le_card hsub).trans (card_filter_multiset_eq_abc_le F a b c)

private lemma tripleFiber_eq_union_two {lam : ℕ → ℕ}
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) {D : ℤ} {m₁ m₂ : Multiset ℤ}
    (hm₁₂ : m₁ ≠ m₂) (hrep : rep3 (lacunarySpec lam) D = {m₁, m₂}) :
    let F := tripleFiber S' D
    let F₁ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁)
    let F₂ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂)
    F = F₁ ∪ F₂ ∧ Disjoint F₁ F₂ ∧
      (∀ t ∈ F₁, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁) ∧
      (∀ t ∈ F₂, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂) := by
  classical
  intro F F₁ F₂
  refine ⟨?_, ?_, fun _ ht ↦ (Finset.mem_filter.mp ht).2,
    fun _ ht ↦ (Finset.mem_filter.mp ht).2⟩
  · ext t
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      rcases mem_tripleFiber.mp ht with ⟨h1, h2, h3, hsum⟩
      have hmem : ({t.1, t.2.1, t.2.2} : Multiset ℤ) ∈ rep3 (lacunarySpec lam) D :=
        triple_mem_rep3_iff.mpr ⟨hS' h1, hS' h2, hS' h3, hsum⟩
      rw [hrep] at hmem
      rcases hmem with h | h
      · left; exact ⟨ht, h⟩
      · right; exact ⟨ht, h⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  · exact Finset.disjoint_left.mpr fun t h1 h2 ↦
      hm₁₂ ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma sum_exc_fiber_bothRep_two_zero {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ)
    {D a₁ a₂ b₂ : ℤ} (ha₂b₂ : a₂ ≠ b₂) (hb₂0 : b₂ ≠ 0)
    (m₁ m₂ : Multiset ℤ) (hm₁eq : m₁ = {a₁, a₁, 0}) (hm₂eq : m₂ = {a₂, a₂, b₂})
    (hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D) (hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D)
    (hm₁₂ : m₁ ≠ m₂) (hrep : rep3 (lacunarySpec lam) D = {m₁, m₂}) :
    ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t := by
  classical
  let F := tripleFiber S' D
  let F₁ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁)
  let F₂ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂)
  rcases tripleFiber_eq_union_two hS' hm₁₂ hrep with ⟨huni, hdisj, hf₁, hf₂⟩
  have hrel := rep3_two_zero_eq_two_other hlam (hm₁eq ▸ hm₁) (hm₂eq ▸ hm₂)
    (hm₁eq ▸ hm₂eq ▸ hm₁₂)
  rcases hrel with ⟨ha₂eq, hb₂eq, _⟩
  have ha₁0 : a₁ ≠ 0 := fun h0 ↦ by subst h0; simp [hb₂eq] at hb₂0
  have hc₁ : (F₁.card : ℝ) ≤ 3 := by
    have hsub : F₁ ⊆ F₁.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a₁, a₁, 0}) :=
      fun t ht ↦ Finset.mem_filter.mpr ⟨ht, (hf₁ t ht).trans hm₁eq⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_multiset_eq_aab_le F₁ a₁ 0)
  have hc₂ : (F₂.card : ℝ) ≤ 3 := by
    have hsub : F₂ ⊆ F₂.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a₂, a₂, b₂}) :=
      fun t ht ↦ Finset.mem_filter.mpr ⟨ht, (hf₂ t ht).trans hm₂eq⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_multiset_eq_aab_le F₂ a₂ b₂)
  have hsum_split : ∑ t ∈ F, excCoeff t * diagTerm c' t =
      (∑ t ∈ F₁, excCoeff t * diagTerm c' t) + (∑ t ∈ F₂, excCoeff t * diagTerm c' t) := by
    dsimp only [F]; rw [huni, Finset.sum_union hdisj]
  by_cases ha₁3 : a₁.natAbs < 3
  · have hsp : (a₂.natAbs = 1 ∧ b₂.natAbs = 4) ∨ (a₂.natAbs = 2 ∧ b₂.natAbs = 8) := by
      have ha₁12 : a₁.natAbs = 1 ∨ a₁.natAbs = 2 := by omega
      rcases ha₁12 with h | h
      · left; exact ⟨by rw [ha₂eq, Int.natAbs_neg, h], by rw [hb₂eq, Int.natAbs_mul, h]; norm_num⟩
      · right; exact ⟨by rw [ha₂eq, Int.natAbs_neg, h], by rw [hb₂eq, Int.natAbs_mul, h]; norm_num⟩
    have hsplit := sum_l6Term_split_two_le c' F F₂ F₁
      (huni.trans (Finset.union_comm F₁ F₂)) hdisj.symm m₂ m₁ hf₂ hf₁
      (ε := (7 / 25 : ℝ)) (c₁ := (96 / 7 : ℝ)) (c₂ := (96 / 25 : ℝ)) (by norm_num)
      (by rw [show (1 + 1 / (7 / 25 : ℝ)) = 32 / 7 by norm_num]; linarith) (by linarith)
    have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := (96 / 25 : ℝ))
      fun t ht ↦ by
        rw [excCoeff_aab_zero ha₁0 ((hf₁ t ht).trans hm₁eq), ite_eq_left_iff.mpr fun h ↦
          absurd ha₁3 h]
    have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := (96 / 7 : ℝ))
      fun t ht ↦ by
        rw [excCoeff_aab_nonzero ha₂b₂ hb₂0 ((hf₂ t ht).trans hm₂eq), ite_eq_left_iff.mpr fun h ↦
          absurd hsp h]
    exact hsplit.trans (by rw [hsum_split, add_comm (∑ t ∈ F₁, _)]; exact add_le_add he₂ he₁)
  · have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
      (ε := (1 : ℝ)) (c₁ := 6) (c₂ := 9) (by norm_num) (by linarith) (by linarith)
    have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := 6) fun t ht ↦ by
      rw [excCoeff_aab_zero ha₁0 ((hf₁ t ht).trans hm₁eq), ite_eq_right_iff.mpr fun h ↦
        absurd h ha₁3]
    have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 9) fun t ht ↦
      nine_le_excCoeff_aab_nonzero ha₂b₂ hb₂0 ((hf₂ t ht).trans hm₂eq)
    exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)

private lemma sum_exc_fiber_unique {lam : ℕ → ℕ}
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ)
    {D : ℤ} (huniq : IsUniqueP3Point (lacunarySpec lam) D) :
    ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t := by
  classical
  let F := tripleFiber S' D
  rcases isUniqueP3Point_iff.mp huniq with ⟨m₀, hm₀, hm₀_uniq⟩
  have hm₀_card : m₀.card = 3 := (mem_rep3.mp hm₀).1
  have hf : ∀ t ∈ F, ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₀ := fun t ht ↦ by
    rcases mem_tripleFiber.mp ht with ⟨h1, h2, h3, hsum⟩
    exact hm₀_uniq _ (triple_mem_rep3_iff.mpr ⟨hS' h1, hS' h2, hS' h3, hsum⟩)
  have hsq : ∑ t ∈ F, ∑ u ∈ F, l6Term c' t u ≤ (F.card : ℝ) * ∑ t ∈ F, diagTerm c' t :=
    (sum_l6Term_le_sq_sum_ampVal c' F).trans_eq
      (sq_sum_ampVal_eq_card_mul_sum_diagTerm c' F m₀ hf)
  refine hsq.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (diagTerm_nonneg c' t)
  by_cases hnd : m₀.Nodup
  · have hcard : (F.card : ℝ) ≤ 6 := by exact_mod_cast card_le_of_nodup hm₀_card F hf
    rw [excCoeff_eq_12_of_nodup hnd (hf t ht)]; linarith
  · rcases card_le_of_not_nodup hm₀_card hnd F hf with
        ⟨a, rfl, hc⟩ | ⟨a, b, hab, rfl, hc⟩
    · have hcard : (F.card : ℝ) ≤ 1 := by exact_mod_cast hc
      rw [excCoeff_eq_3_of_aaa (hf t ht)]; linarith
    · have hcard : (F.card : ℝ) ≤ 3 := by exact_mod_cast hc
      exact hcard.trans (three_le_excCoeff_aab hab (hf t ht))

private lemma sum_exc_fiber_oneRep {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ)
    {D : ℤ} (hD : D ∈ p3ExceptionsOneRep (lacunarySpec lam)) :
    ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t := by
  classical
  rcases exists_nodup_and_not_nodup_of_mem_p3ExceptionsOneRep hlam hD with
    ⟨m₁, m₂, hm₁₂, hnd₁, hnd₂, hrep⟩
  have hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert m₁ {m₂}
  have hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert_of_mem m₁ rfl
  let F := tripleFiber S' D
  let F₁ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁)
  let F₂ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂)
  rcases tripleFiber_eq_union_two hS' hm₁₂ hrep with ⟨huni, hdisj, hf₁, hf₂⟩
  have hc₁ : (F₁.card : ℝ) ≤ 6 := by
    exact_mod_cast card_le_of_nodup (mem_rep3.mp hm₁).1 F₁ hf₁
  have hsum_split : ∑ t ∈ F, excCoeff t * diagTerm c' t =
      (∑ t ∈ F₁, excCoeff t * diagTerm c' t) + (∑ t ∈ F₂, excCoeff t * diagTerm c' t) := by
    dsimp only [F]; rw [huni, Finset.sum_union hdisj]
  have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := 12) fun t ht ↦
    le_of_eq (excCoeff_eq_12_of_nodup hnd₁ (hf₁ t ht)).symm
  rcases card_le_of_not_nodup (mem_rep3.mp hm₂).1 hnd₂ F₂ hf₂ with
      ⟨a, hm₂eq, hc₂⟩ | ⟨a, b, hab, hm₂eq, hc₂⟩
  · have hc₂' : (F₂.card : ℝ) ≤ 1 := by exact_mod_cast hc₂
    have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
      (ε := (2 : ℝ)) (c₁ := 12) (c₂ := 3) (by norm_num)
      (by rw [show (1 + 1 / (2 : ℝ)) = 3 / 2 by norm_num]; linarith) (by linarith)
    have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 3) fun t ht ↦
      le_of_eq (excCoeff_eq_3_of_aaa ((hf₂ t ht).trans hm₂eq)).symm
    exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)
  · have hc₂' : (F₂.card : ℝ) ≤ 3 := by exact_mod_cast hc₂
    by_cases hb0 : b = 0
    · subst hb0
      have ha3 := three_lt_natAbs_of_mem_p3ExceptionsOneRep_two_zero hlam hD (hm₂eq ▸ hm₂)
      have hna3 : ¬ a.natAbs < 3 := by omega
      have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
        (ε := (1 : ℝ)) (c₁ := 12) (c₂ := 6) (by norm_num) (by linarith) (by linarith)
      have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 6) fun t ht ↦ by
        rw [excCoeff_aab_zero hab ((hf₂ t ht).trans hm₂eq), ite_eq_right_iff.mpr fun h ↦
          absurd h hna3]
      exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)
    · have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
        (ε := (2 : ℝ)) (c₁ := 12) (c₂ := 9) (by norm_num)
        (by rw [show (1 + 1 / (2 : ℝ)) = 3 / 2 by norm_num]; linarith) (by linarith)
      have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 9) fun t ht ↦
        nine_le_excCoeff_aab_nonzero hab hb0 ((hf₂ t ht).trans hm₂eq)
      exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)

private lemma sum_exc_fiber_bothRep {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ)
    {D : ℤ} (hD : D ∈ p3ExceptionsBothRep (lacunarySpec lam)) :
    ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t := by
  classical
  rcases mem_p3ExceptionsBothRep.mp hD with ⟨hDp3, hDnd⟩
  rcases (mem_p3Exceptions_iff_exists_two_rep3 hlam).mp hDp3 with ⟨m₁, m₂, hm₁₂, hrep⟩
  have hm₁ : m₁ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert m₁ {m₂}
  have hm₂ : m₂ ∈ rep3 (lacunarySpec lam) D := hrep ▸ Set.mem_insert_of_mem m₁ rfl
  have hnd₁ : ¬ m₁.Nodup := hDnd m₁ hm₁
  have hnd₂ : ¬ m₂.Nodup := hDnd m₂ hm₂
  let F := tripleFiber S' D
  let F₁ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₁)
  let F₂ := F.filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Multiset ℤ) = m₂)
  rcases tripleFiber_eq_union_two hS' hm₁₂ hrep with ⟨huni, hdisj, hf₁, hf₂⟩
  have hsum_split : ∑ t ∈ F, excCoeff t * diagTerm c' t =
      (∑ t ∈ F₁, excCoeff t * diagTerm c' t) + (∑ t ∈ F₂, excCoeff t * diagTerm c' t) := by
    dsimp only [F]; rw [huni, Finset.sum_union hdisj]
  have hDnotA : D ∉ lacunarySpec lam := not_mem_lacunarySpec_of_mem_p3Exceptions hlam hDp3
  rcases card_le_of_not_nodup (mem_rep3.mp hm₁).1 hnd₁ F₁ hf₁ with
      ⟨a₁, hm₁eq, hc₁⟩ | ⟨a₁, b₁, ha₁b₁, hm₁eq, hc₁⟩ <;>
    rcases card_le_of_not_nodup (mem_rep3.mp hm₂).1 hnd₂ F₂ hf₂ with
      ⟨a₂, hm₂eq, hc₂⟩ | ⟨a₂, b₂, ha₂b₂, hm₂eq, hc₂⟩
  · have haeq := eq_of_rep3_triple_eq_triple (hm₁eq ▸ hm₁) (hm₂eq ▸ hm₂)
    subst haeq; exact absurd (hm₁eq.trans hm₂eq.symm) hm₁₂
  · have ha₁0 : a₁ ≠ 0 := fun h0 ↦ by
      have hDsum := (triple_mem_rep3_iff.mp (hm₁eq ▸ hm₁)).2.2.2
      exact hDnotA ((by omega : D = 0) ▸ zero_mem_lacunarySpec hlam)
    have hb₂0 := ne_zero_of_rep3_two_eq_three hlam (hm₂eq ▸ hm₂) (hm₁eq ▸ hm₁) ha₁0
    have hc₁' : (F₁.card : ℝ) ≤ 1 := by exact_mod_cast hc₁
    have hc₂' : (F₂.card : ℝ) ≤ 3 := by exact_mod_cast hc₂
    have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
      (ε := (1 : ℝ)) (c₁ := 3) (c₂ := 9) (by norm_num) (by linarith) (by linarith)
    have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := 3) fun t ht ↦
      le_of_eq (excCoeff_eq_3_of_aaa ((hf₁ t ht).trans hm₁eq)).symm
    have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 9) fun t ht ↦
      nine_le_excCoeff_aab_nonzero ha₂b₂ hb₂0 ((hf₂ t ht).trans hm₂eq)
    exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)
  · have ha₂0 : a₂ ≠ 0 := fun h0 ↦ by
      have hDsum := (triple_mem_rep3_iff.mp (hm₂eq ▸ hm₂)).2.2.2
      exact hDnotA ((by omega : D = 0) ▸ zero_mem_lacunarySpec hlam)
    have hb₁0 := ne_zero_of_rep3_two_eq_three hlam (hm₁eq ▸ hm₁) (hm₂eq ▸ hm₂) ha₂0
    have hc₁' : (F₁.card : ℝ) ≤ 3 := by exact_mod_cast hc₁
    have hc₂' : (F₂.card : ℝ) ≤ 1 := by exact_mod_cast hc₂
    have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
      (ε := (1 : ℝ)) (c₁ := 9) (c₂ := 3) (by norm_num) (by linarith) (by linarith)
    have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := 9) fun t ht ↦
      nine_le_excCoeff_aab_nonzero ha₁b₁ hb₁0 ((hf₁ t ht).trans hm₁eq)
    have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 3) fun t ht ↦
      le_of_eq (excCoeff_eq_3_of_aaa ((hf₂ t ht).trans hm₂eq)).symm
    exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)
  · by_cases hb₁0 : b₁ = 0
    · subst hb₁0
      have hb₂0 : b₂ ≠ 0 := fun h0 ↦ by
        subst h0
        have haeq := eq_of_rep3_two_zero_eq_two_zero (hm₁eq ▸ hm₁) (hm₂eq ▸ hm₂)
        exact hm₁₂ (hm₁eq.trans (haeq ▸ hm₂eq.symm))
      exact sum_exc_fiber_bothRep_two_zero hlam hS' c' ha₂b₂ hb₂0 m₁ m₂ hm₁eq hm₂eq hm₁ hm₂
        hm₁₂ hrep
    · by_cases hb₂0 : b₂ = 0
      · subst hb₂0
        exact sum_exc_fiber_bothRep_two_zero hlam hS' c' ha₁b₁ hb₁0 m₂ m₁ hm₂eq hm₁eq hm₂ hm₁
          hm₁₂.symm (hrep.trans (Set.pair_comm m₁ m₂))
      · have hc₁' : (F₁.card : ℝ) ≤ 3 := by exact_mod_cast hc₁
        have hc₂' : (F₂.card : ℝ) ≤ 3 := by exact_mod_cast hc₂
        have hsplit := sum_l6Term_split_two_le c' F F₁ F₂ huni hdisj m₁ m₂ hf₁ hf₂
          (ε := (1 : ℝ)) (c₁ := 9) (c₂ := 9) (by norm_num) (by linarith) (by linarith)
        have he₁ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₁) (C := 9) fun t ht ↦
          nine_le_excCoeff_aab_nonzero ha₁b₁ hb₁0 ((hf₁ t ht).trans hm₁eq)
        have he₂ := const_mul_sum_le_sum_excCoeff (c' := c') (F := F₂) (C := 9) fun t ht ↦
          nine_le_excCoeff_aab_nonzero ha₂b₂ hb₂0 ((hf₂ t ht).trans hm₂eq)
        exact hsplit.trans (by rw [hsum_split]; exact add_le_add he₁ he₂)

private lemma multiset_eq_repElem_otherElem {t : ℤ × ℤ × ℤ}
    (hq1 : ¬ (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2))
    (hq2 : ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)) :
    repElem t ≠ otherElem t ∧
      ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {repElem t, repElem t, otherElem t} := by
  by_cases h12 : t.1 = t.2.1
  · have h13 : t.1 ≠ t.2.2 := fun h ↦ hq2 ⟨h12, h12 ▸ h⟩
    refine ⟨?_, ?_⟩ <;> dsimp [repElem, otherElem] <;> split_ifs
    · exact h13
    · rw [← h12]
  · by_cases h13 : t.1 = t.2.2
    · refine ⟨?_, ?_⟩ <;> dsimp [repElem, otherElem] <;> split_ifs
      · omega
      · rw [← h13]; exact multiset_aba _ _
    · have h23 : t.2.1 = t.2.2 := by tauto
      refine ⟨?_, ?_⟩ <;> dsimp [repElem, otherElem] <;> split_ifs
      · exact fun h ↦ h12 h.symm
      · rw [← h23]; exact multiset_baa _ _

/-- Sharp Section 3 upper bound on the non-spectral and exception-fiber sum `S_E` using
Cauchy–Schwarz, the `P(3)` exception structure, and `ε ∈ {1, 2, 7 / 25}` decoupling. -/
theorem sum_exc_l6Term_le {lam : ℕ → ℕ} (hlam : IsLacunaryThree lam)
    {S' : Finset ℤ} (hS' : (S' : Set ℤ) ⊆ lacunarySpec lam) (c' : ℤ → ℂ) :
    ∑ D ∈ (S' + S' + S').filter (· ∉ S'),
        ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      12 * (∑ t ∈ tripleDistinctSet S', diagTerm c' t) +
      3 * (∑ n ∈ S'.erase 0, diagTerm c' (n, n, n)) +
      ∑ n ∈ S'.erase 0,
        3 * (if n.natAbs < 3 then (96 / 25 : ℝ) else 6) * diagTerm c' (n, n, 0) +
      ∑ n₁ ∈ S'.erase 0, ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        3 * (if (n₁.natAbs = 1 ∧ n₂.natAbs = 4) ∨ (n₁.natAbs = 2 ∧ n₂.natAbs = 8)
          then (96 / 7 : ℝ) else 9) * diagTerm c' (n₁, n₁, n₂) := by
  classical
  have hfib : ∑ D ∈ (S' + S' + S').filter (· ∉ S'),
        ∑ t ∈ tripleFiber S' D, ∑ u ∈ tripleFiber S' D, l6Term c' t u ≤
      ∑ D ∈ (S' + S' + S').filter (· ∉ S'),
        ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t := by
    refine Finset.sum_le_sum fun D hD ↦ ?_
    rcases Finset.mem_filter.mp hD with ⟨hD3, hDnotS⟩
    have hDnotA : D ∉ lacunarySpec lam := fun hA ↦
      hDnotS (mem_of_mem_add3_of_mem_lacunarySpec hlam hS' hD3 hA)
    rcases Finset.mem_add.mp hD3 with ⟨d₁₂, hd₁₂, t₃, ht₃, hsum3⟩
    rcases Finset.mem_add.mp hd₁₂ with ⟨t₁, ht₁, t₂, ht₂, hsum12⟩
    have hDsum3 : D ∈ sumset3 (lacunarySpec lam) :=
      mem_sumset3.mpr ⟨t₁, hS' ht₁, t₂, hS' ht₂, t₃, hS' ht₃, by omega⟩
    by_cases hDp3 : IsP3Point (lacunarySpec lam) D
    · rcases (isP3Point_iff.mp hDp3).2 with huniq | htriv
      · exact sum_exc_fiber_unique hS' c' huniq
      · exact absurd (isTrivialP3Point_iff.mp htriv).1 hDnotA
    · have hDexc : D ∈ p3Exceptions (lacunarySpec lam) := mem_p3Exceptions.mpr ⟨hDsum3, hDp3⟩
      rw [← p3ExceptionsBothRep_union_p3ExceptionsOneRep] at hDexc
      rcases hDexc with hboth | hone
      · exact sum_exc_fiber_bothRep hlam hS' c' hboth
      · exact sum_exc_fiber_oneRep hlam hS' c' hone
  let Tout : Finset (ℤ × ℤ × ℤ) :=
    (S' ×ˢ S' ×ˢ S').filter (fun t ↦ t.1 + t.2.1 + t.2.2 ∉ S')
  have hresum : ∑ D ∈ (S' + S' + S').filter (· ∉ S'),
        ∑ t ∈ tripleFiber S' D, excCoeff t * diagTerm c' t =
      ∑ t ∈ Tout, excCoeff t * diagTerm c' t := by
    have hmaps : ∀ t ∈ Tout, t.1 + t.2.1 + t.2.2 ∈ (S' + S' + S').filter (· ∉ S') := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htP, htnot⟩
      rcases Finset.mem_product.mp htP with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.add_mem_add (Finset.add_mem_add h1 h2) h3, htnot⟩
    have hfw := Finset.sum_fiberwise_of_maps_to hmaps
      (fun t ↦ excCoeff t * diagTerm c' t)
    refine (Finset.sum_congr rfl fun D hD ↦ ?_).trans hfw
    congr 1; ext t
    simp only [Tout, tripleFiber_def, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨ht, heq⟩ ↦ ⟨⟨ht, heq ▸ (Finset.mem_filter.mp hD).2⟩, heq⟩,
      fun ⟨⟨ht, _⟩, heq⟩ ↦ ⟨ht, heq⟩⟩
  let Q₁ : ℤ × ℤ × ℤ → Prop := fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let Q₂ : ℤ × ℤ × ℤ → Prop := fun t ↦ t.1 = t.2.1 ∧ t.2.1 = t.2.2
  let Q₃ : ℤ × ℤ × ℤ → Prop := fun t ↦ ¬ Q₁ t ∧ ¬ Q₂ t ∧ otherElem t = 0
  let Q₄ : ℤ × ℤ × ℤ → Prop := fun t ↦ ¬ Q₁ t ∧ ¬ Q₂ t ∧ otherElem t ≠ 0
  have hpart : ∑ t ∈ Tout, excCoeff t * diagTerm c' t =
      (∑ t ∈ Tout.filter Q₁, excCoeff t * diagTerm c' t) +
      (∑ t ∈ Tout.filter Q₂, excCoeff t * diagTerm c' t) +
      (∑ t ∈ Tout.filter Q₃, excCoeff t * diagTerm c' t) +
      (∑ t ∈ Tout.filter Q₄, excCoeff t * diagTerm c' t) := by
    have hpt : ∀ t : ℤ × ℤ × ℤ, excCoeff t * diagTerm c' t =
        (if Q₁ t then excCoeff t * diagTerm c' t else 0) +
        (if Q₂ t then excCoeff t * diagTerm c' t else 0) +
        (if Q₃ t then excCoeff t * diagTerm c' t else 0) +
        (if Q₄ t then excCoeff t * diagTerm c' t else 0) := fun t ↦ by
      by_cases h1 : Q₁ t <;> by_cases h2 : Q₂ t <;> by_cases h3 : otherElem t = 0
      · simp only [Q₁, Q₂] at h1 h2; exact absurd h2.1 h1.1
      · simp only [Q₁, Q₂] at h1 h2; exact absurd h2.1 h1.1
      all_goals simp [Q₃, Q₄, h1, h2, h3]
    calc ∑ t ∈ Tout, excCoeff t * diagTerm c' t
        = ∑ t ∈ Tout, ((if Q₁ t then excCoeff t * diagTerm c' t else 0) +
            (if Q₂ t then excCoeff t * diagTerm c' t else 0) +
            (if Q₃ t then excCoeff t * diagTerm c' t else 0) +
            (if Q₄ t then excCoeff t * diagTerm c' t else 0)) :=
          Finset.sum_congr rfl fun t _ ↦ hpt t
      _ = (∑ t ∈ Tout.filter Q₁, excCoeff t * diagTerm c' t) +
          (∑ t ∈ Tout.filter Q₂, excCoeff t * diagTerm c' t) +
          (∑ t ∈ Tout.filter Q₃, excCoeff t * diagTerm c' t) +
          (∑ t ∈ Tout.filter Q₄, excCoeff t * diagTerm c' t) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
  have hnc : ∀ {t : ℤ × ℤ × ℤ}, t ∈ Tout →
      t.1 ∈ S' ∧ t.2.1 ∈ S' ∧ t.2.2 ∈ S' ∧
        t.1 + t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0 ∧ t.2.1 + t.2.2 ≠ 0 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htP, htnot⟩
    rcases Finset.mem_product.mp htP with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    refine ⟨h1, h2, h3, fun h ↦ htnot ?_, fun h ↦ htnot ?_, fun h ↦ htnot ?_⟩
    · rw [show t.1 + t.2.1 + t.2.2 = t.2.2 by omega]; exact h3
    · rw [show t.1 + t.2.1 + t.2.2 = t.2.1 by omega]; exact h2
    · rw [show t.1 + t.2.1 + t.2.2 = t.1 by omega]; exact h1
  have hQ₁ : ∑ t ∈ Tout.filter Q₁, excCoeff t * diagTerm c' t ≤
      12 * ∑ t ∈ tripleDistinctSet S', diagTerm c' t := by
    have hsub : Tout.filter Q₁ ⊆ tripleDistinctSet S' := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htout, hq1⟩
      rcases hnc htout with ⟨h1, h2, h3, h12, h13, h23⟩
      refine mem_tripleDistinctSet.mpr ⟨h1, h2, h3, ?_, ?_, ?_⟩
      · have := hq1.1; omega
      · have := hq1.2.1; omega
      · have := hq1.2.2; omega
    have heq : ∑ t ∈ Tout.filter Q₁, excCoeff t * diagTerm c' t =
        12 * ∑ t ∈ Tout.filter Q₁, diagTerm c' t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hq1 := (Finset.mem_filter.mp ht).2
      dsimp [Q₁] at hq1; dsimp [excCoeff]; simp [hq1]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun t _ _ ↦ diagTerm_nonneg c' t) (by norm_num)
  have hQ₂ : ∑ t ∈ Tout.filter Q₂, excCoeff t * diagTerm c' t ≤
      3 * ∑ n ∈ S'.erase 0, diagTerm c' (n, n, n) := by
    have hsub : Tout.filter Q₂ ⊆ (S'.erase 0).image (fun n ↦ (n, n, n)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htout, hq2⟩
      rcases hnc htout with ⟨h1, _, _, h12, _, _⟩
      refine Finset.mem_image.mpr ⟨t.1, Finset.mem_erase.mpr ⟨by omega, h1⟩, ?_⟩
      ext <;> simp [hq2.1, hq2.2]
    have heq : ∑ t ∈ Tout.filter Q₂, excCoeff t * diagTerm c' t =
        3 * ∑ t ∈ Tout.filter Q₂, diagTerm c' t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hq2 := (Finset.mem_filter.mp ht).2
      dsimp [Q₂] at hq2; dsimp [excCoeff]; simp [hq2]
    have himg : ∑ t ∈ (S'.erase 0).image (fun n ↦ (n, n, n)), diagTerm c' t =
        ∑ n ∈ S'.erase 0, diagTerm c' (n, n, n) :=
      Finset.sum_image fun a _ b _ h ↦ (Prod.mk.inj h).1
    rw [heq, ← himg]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun t _ _ ↦ diagTerm_nonneg c' t) (by norm_num)
  have hQ₃ : ∑ t ∈ Tout.filter Q₃, excCoeff t * diagTerm c' t ≤
      ∑ n ∈ S'.erase 0,
        3 * (if n.natAbs < 3 then (96 / 25 : ℝ) else 6) * diagTerm c' (n, n, 0) := by
    let G : ℤ → Finset (ℤ × ℤ × ℤ) := fun n ↦ {(n, n, 0), (n, 0, n), (0, n, n)}
    have hsub : Tout.filter Q₃ ⊆ (S'.erase 0).biUnion G := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htout, hq3⟩
      rcases hnc htout with ⟨h1, h2, h3, _, _, _⟩
      rcases multiset_eq_repElem_otherElem hq3.1 hq3.2.1 with ⟨hne, hm⟩
      rw [hq3.2.2] at hm hne
      have hrS : repElem t ∈ S' := by
        have hmem : repElem t ∈ ({t.1, t.2.1, t.2.2} : Multiset ℤ) := hm ▸ by simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> rw [h] <;> assumption
      refine Finset.mem_biUnion.mpr ⟨repElem t, Finset.mem_erase.mpr ⟨hne, hrS⟩, ?_⟩
      simpa [G] using filter_multiset_eq_aab_subset {t} (repElem t) 0
        (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, hm⟩)
    have hdisj : ((S'.erase 0 : Finset ℤ) : Set ℤ).PairwiseDisjoint G := by
      intro n₁ hn₁ n₂ hn₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      have h10 : n₁ ≠ 0 := (Finset.mem_erase.mp hn₁).1
      have h20 : n₂ ≠ 0 := (Finset.mem_erase.mp hn₂).1
      simp only [G, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
      rcases ht₁ with rfl | rfl | rfl <;> rcases ht₂ with h | h | h <;>
        simp only [Prod.ext_iff] at h <;> omega
    have hle : ∑ t ∈ Tout.filter Q₃, excCoeff t * diagTerm c' t ≤
        ∑ t ∈ (S'.erase 0).biUnion G, excCoeff t * diagTerm c' t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        mul_nonneg (excCoeff_nonneg t) (diagTerm_nonneg c' t)
    refine hle.trans_eq ?_
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hG : ∑ t ∈ G n, excCoeff t * diagTerm c' t =
        (excCoeff (n, n, 0) * diagTerm c' (n, n, 0)) +
        (excCoeff (n, 0, n) * diagTerm c' (n, 0, n)) +
        (excCoeff (0, n, n) * diagTerm c' (0, n, n)) := by
      dsimp [G]
      rw [Finset.sum_insert (by simp [Prod.ext_iff]; omega),
        Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_singleton, add_assoc]
    have hm1 : ({n, n, 0} : Multiset ℤ) = {n, n, 0} := rfl
    have hm2 := multiset_aba n 0
    have hm3 := multiset_baa n 0
    rw [hG, excCoeff_aab_zero hn0 hm1, excCoeff_aab_zero hn0 hm2, excCoeff_aab_zero hn0 hm3,
      diagTerm_eq_of_multiset_eq c' (t := (n, 0, n)) (u := (n, n, 0)) hm2,
      diagTerm_eq_of_multiset_eq c' (t := (0, n, n)) (u := (n, n, 0)) hm3]
    ring
  have hQ₄ : ∑ t ∈ Tout.filter Q₄, excCoeff t * diagTerm c' t ≤
      ∑ n₁ ∈ S'.erase 0, ∑ n₂ ∈ (S'.erase 0).filter (fun m ↦ m.natAbs ≠ n₁.natAbs),
        3 * (if (n₁.natAbs = 1 ∧ n₂.natAbs = 4) ∨ (n₁.natAbs = 2 ∧ n₂.natAbs = 8)
          then (96 / 7 : ℝ) else 9) * diagTerm c' (n₁, n₁, n₂) := by
    let P₄ := (S'.erase 0).sigma (fun a ↦ (S'.erase 0).filter (fun b ↦ b.natAbs ≠ a.natAbs))
    let G : (Σ _ : ℤ, ℤ) → Finset (ℤ × ℤ × ℤ) :=
      fun p ↦ {(p.1, p.1, p.2), (p.1, p.2, p.1), (p.2, p.1, p.1)}
    have hsub : Tout.filter Q₄ ⊆ P₄.biUnion G := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htout, hq4⟩
      rcases hnc htout with ⟨h1, h2, h3, h12, h13, h23⟩
      rcases multiset_eq_repElem_otherElem hq4.1 hq4.2.1 with ⟨hne, hm⟩
      have hr0 : repElem t ≠ 0 := by
        intro h0
        have hsub' := filter_multiset_eq_aab_subset {t} 0 (otherElem t)
          (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, h0 ▸ hm⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsub'
        rcases hsub' with h | h | h <;>
          rw [h] at h12 h13 h23 <;> dsimp at h12 h13 h23 <;> omega
      have hne_abs : (otherElem t).natAbs ≠ (repElem t).natAbs := by
        intro habs
        rcases Int.natAbs_eq_natAbs_iff.mp habs with heq | heq
        · exact hne heq.symm
        · have hsub' := filter_multiset_eq_aab_subset {t} (repElem t) (-(repElem t))
            (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, heq ▸ hm⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub'
          rcases hsub' with h | h | h <;>
            rw [h] at h12 h13 h23 <;> dsimp at h12 h13 h23 <;> omega
      have hmem_pair : ∀ z : ℤ, z ∈ ({t.1, t.2.1, t.2.2} : Multiset ℤ) → z ∈ S' := fun z hz ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hrS : repElem t ∈ S' := hmem_pair _ (hm ▸ by simp)
      have hoS : otherElem t ∈ S' := hmem_pair _ (hm ▸ by simp)
      refine Finset.mem_biUnion.mpr ⟨⟨repElem t, otherElem t⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_erase.mpr ⟨hr0, hrS⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq4.2.2, hoS⟩, hne_abs⟩⟩, ?_⟩
      simpa [G] using filter_multiset_eq_aab_subset {t} (repElem t) (otherElem t)
        (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self t, hm⟩)
    have hdisj : (P₄ : Set (Σ _ : ℤ, ℤ)).PairwiseDisjoint G := by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      have hm_of : ∀ {a b : ℤ}, t ∈ G ⟨a, b⟩ → ({t.1, t.2.1, t.2.2} : Multiset ℤ) = {a, a, b} := by
        intro a b hmem
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · rfl
        · exact multiset_aba a b
        · exact multiset_baa a b
      have heq : ({a₁, a₁, b₁} : Multiset ℤ) = {a₂, a₂, b₂} :=
        (hm_of ht₁).symm.trans (hm_of ht₂)
      have haeq : a₁ = a₂ := by
        by_contra ha
        have hc := congrArg (Multiset.count a₁) heq
        simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
          ↓reduceIte] at hc
        split_ifs at hc <;> omega
      subst haeq
      have hbeq : b₁ = b₂ := by
        simp only [Multiset.insert_eq_cons] at heq
        simpa using (Multiset.cons_inj_right a₁).mp ((Multiset.cons_inj_right a₁).mp heq)
      subst hbeq; exact hne rfl
    have hle : ∑ t ∈ Tout.filter Q₄, excCoeff t * diagTerm c' t ≤
        ∑ t ∈ P₄.biUnion G, excCoeff t * diagTerm c' t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦
        mul_nonneg (excCoeff_nonneg t) (diagTerm_nonneg c' t)
    refine hle.trans_eq ?_
    rw [Finset.sum_biUnion hdisj]
    dsimp only [P₄]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂0, hne_abs⟩
    have hn₂nz : n₂ ≠ 0 := (Finset.mem_erase.mp hn₂0).1
    have hne : n₁ ≠ n₂ := by omega
    have hG : ∑ t ∈ G ⟨n₁, n₂⟩, excCoeff t * diagTerm c' t =
        (excCoeff (n₁, n₁, n₂) * diagTerm c' (n₁, n₁, n₂)) +
        (excCoeff (n₁, n₂, n₁) * diagTerm c' (n₁, n₂, n₁)) +
        (excCoeff (n₂, n₁, n₁) * diagTerm c' (n₂, n₁, n₁)) := by
      dsimp [G]
      rw [Finset.sum_insert (by simp [Prod.ext_iff, hne]),
        Finset.sum_insert (by simp [Prod.ext_iff, hne]), Finset.sum_singleton, add_assoc]
    have hm1 : ({n₁, n₁, n₂} : Multiset ℤ) = {n₁, n₁, n₂} := rfl
    have hm2 := multiset_aba n₁ n₂
    have hm3 := multiset_baa n₁ n₂
    rw [hG, excCoeff_aab_nonzero hne hn₂nz hm1, excCoeff_aab_nonzero hne hn₂nz hm2,
      excCoeff_aab_nonzero hne hn₂nz hm3,
      diagTerm_eq_of_multiset_eq c' (t := (n₁, n₂, n₁)) (u := (n₁, n₁, n₂)) hm2,
      diagTerm_eq_of_multiset_eq c' (t := (n₂, n₁, n₁)) (u := (n₁, n₁, n₂)) hm3]
    ring
  exact hfib.trans (hresum ▸ hpart ▸ (add_le_add (add_le_add (add_le_add hQ₁ hQ₂) hQ₃) hQ₄))

end Papers.arxiv_2510_20934
