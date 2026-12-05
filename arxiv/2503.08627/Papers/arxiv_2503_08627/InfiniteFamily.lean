module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.Defs

/-!
# Section 4.2 Infinite Family `Q(a, b, c)`: Construction, Lemma 17, and Lemma 18

This module formalizes the infinite family of regular orthogonal matrices `Q(a, b, c)` from
Section 4.2 (`sec:infinitefam`, lines 648–702) of Abiad, van de Berg, and Simoens,
*Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **Block-cyclic construction & matrix properties**: `blockEquiv`, `blockSet`, `cycNext`,
   `qInfFamProd`, `qInfFam`, regularity and orthogonality (`qInfFam_isRegularOrthogonal`,
   `qInfFam_rowSum_eq_one`), absence of integral columns for `2 ≤ a`
   (`qInfFam_hasNoIntegralCols`, `qInfFam_isQSwitchingMatrix`), and permutation equivalence
   `Q(2, b, 1) ~ Q(2, b, -1)` (`qInfFam_two_areMatrixEquivalent`).
2. **Lemma 17 (`lem:qrespinffam`)**: `mem_respectingVecs_qInfFam_iff` characterizing
   `Q(a, b, c)`-respecting vectors by block-sum congruences `S r ≡ c * S (r + 1) [ZMOD a]`,
   along with `blockIntSum` and `a_mul_transpose_qInfFam_mulVec`.
3. **Lemma 18 (`lem:rqinffam`)**: `card_respectingVecs_qInfFam` proving the 3-case exact
   cardinality formula for `(qInfFam a b c).respectingVecs`.

Lemma 19 (`lem:distinffam`) is formalized in
`Papers.«arxiv-2503.08627».InfiniteFamilyDistinguishing`.

## Main declarations

- `Papers.«arxiv-2503.08627».blockEquiv`, `Papers.«arxiv-2503.08627».blockSet`,
  `Papers.«arxiv-2503.08627».cycNext`, `Papers.«arxiv-2503.08627».qInfFamProd`,
  `Papers.«arxiv-2503.08627».qInfFam`
- `Papers.«arxiv-2503.08627».qInfFam_isRegularOrthogonal`,
  `Papers.«arxiv-2503.08627».qInfFam_hasNoIntegralCols`,
  `Papers.«arxiv-2503.08627».qInfFam_isQSwitchingMatrix`,
  `Papers.«arxiv-2503.08627».qInfFam_two_areMatrixEquivalent`
- `Papers.«arxiv-2503.08627».blockIntSum`,
  `Papers.«arxiv-2503.08627».a_mul_transpose_qInfFam_mulVec`,
  `Papers.«arxiv-2503.08627».mem_respectingVecs_qInfFam_iff`
- `Papers.«arxiv-2503.08627».card_respectingVecs_qInfFam`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Section 4.2 (`sec:infinitefam`, lines 665–677): `Q(a, b, c)` definition, regular
  orthogonality, and equivalence `Q(2, b, 1) ~ Q(2, b, -1)`.
- Lemma 17 (`lem:qrespinffam`, lines 680–685): `mem_respectingVecs_qInfFam_iff`.
- Lemma 18 (`lem:rqinffam`, lines 687–702): `card_respectingVecs_qInfFam`.

-/

public section

namespace Papers.arxiv_2503_08627

open scoped Matrix

/-! ### 1. Block Indexing and Definition of `Q(a, b, c)` -/

/-- Canonical equivalence `Fin b × Fin a ≃ Fin (a * b)` mapping `(r, s)` to `a * r + s`. -/
def blockEquiv (a b : ℕ) : Fin b × Fin a ≃ Fin (a * b) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm b a))

@[simp]
theorem blockEquiv_apply (a b : ℕ) (r : Fin b) (s : Fin a) :
    (blockEquiv a b (r, s) : ℕ) = a * r.1 + s.1 := by
  simp [blockEquiv, finProdFinEquiv, add_comm]

/-- The `r`-th contiguous block `C_r = {r * a, ..., r * a + a - 1}` inside `Fin (a * b)`. -/
def blockSet (a b : ℕ) (r : Fin b) : Finset (Fin (a * b)) :=
  Finset.univ.image fun s : Fin a ↦ blockEquiv a b (r, s)

theorem blockSet_def (a b : ℕ) (r : Fin b) :
    blockSet a b r = Finset.univ.image fun s : Fin a ↦ blockEquiv a b (r, s) := by rfl

@[simp]
theorem mem_blockSet_iff (a b : ℕ) (r : Fin b) (i : Fin (a * b)) :
    i ∈ blockSet a b r ↔ ∃ s : Fin a, blockEquiv a b (r, s) = i := by
  simp [blockSet_def]

@[simp]
theorem card_blockSet (a b : ℕ) (r : Fin b) : (blockSet a b r).card = a := by
  rw [blockSet_def, Finset.card_image_of_injective _ fun s₁ s₂ h ↦
    congrArg Prod.snd ((blockEquiv a b).injective h), Finset.card_fin]

/-- Cyclic predecessor mod `b` on `Fin b`. -/
def cycPrev {b : ℕ} (r : Fin b) : Fin b :=
  if r.1 = 0 then ⟨b - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.2) Nat.one_pos⟩
  else ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩

/-- Definitional unfolding lemma for `cycPrev`. -/
theorem cycPrev_def {b : ℕ} (r : Fin b) :
    cycPrev r =
      if r.1 = 0 then ⟨b - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.2) Nat.one_pos⟩
      else ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩ := by rfl

/-- Cyclic successor mod `b` on `Fin b`. -/
def cycNext {b : ℕ} (r : Fin b) : Fin b :=
  if h : r.1 + 1 < b then ⟨r.1 + 1, h⟩
  else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.2⟩

private lemma cycPrev_cycNext {b : ℕ} (r : Fin b) : cycPrev (cycNext r) = r := by
  apply Fin.ext; have := r.2
  by_cases h : r.1 + 1 < b
  · simp [cycNext, cycPrev, h]
  · simp [cycNext, cycPrev, show b = r.1 + 1 by omega]

private lemma cycNext_cycPrev {b : ℕ} (r : Fin b) : cycNext (cycPrev r) = r := by
  apply Fin.ext; have := r.2
  by_cases h : r.1 = 0
  · simp [cycPrev, cycNext, h, show ¬ b - 1 + 1 < b by omega]
  · simp [cycPrev, cycNext, h, show r.1 - 1 + 1 < b by omega]; omega

private lemma cycPrev_ne_self {b : ℕ} (hb : 2 ≤ b) (r : Fin b) : cycPrev r ≠ r := by
  intro h; have hv := congrArg Fin.val h; have := r.2
  by_cases h0 : r.1 = 0 <;> simp [cycPrev, h0] at hv <;> omega

/-- For `2 ≤ b`, `cycNext r ≠ r`. -/
theorem cycNext_ne_self {b : ℕ} (hb : 2 ≤ b) (r : Fin b) : cycNext r ≠ r := by
  intro h; have hv := congrArg Fin.val h; have := r.2
  by_cases hlt : r.1 + 1 < b <;> simp [cycNext, hlt] at hv
  omega

/-- For even `b`, `cycNext` flips the parity of the block index. -/
theorem cycNext_even_iff_not_even {b : ℕ} (hb : Even b) (r : Fin b) :
    Even (cycNext r).1 ↔ ¬ Even r.1 := by
  dsimp [cycNext]; split_ifs with hlt
  · simp [Nat.even_add_one]
  · obtain ⟨m, hm⟩ := hb
    have hrodd : Odd r.1 := ⟨m - 1, by have := r.2; omega⟩
    simp [Nat.not_even_iff_odd.mpr hrodd]

private lemma cycNext_iterate_zero {b : ℕ} (hb : 2 ≤ b) :
    ∀ m < b, (cycNext^[m] (⟨0, by omega⟩ : Fin b)).1 = m := by
  intro m hm; induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have ihm := ih (by omega)
    dsimp [cycNext]; split_ifs <;> [exact congrArg (· + 1) ihm; omega]

private lemma cycNext_iterate_b_zero {b : ℕ} (hb : 2 ≤ b) :
    cycNext^[b] (⟨0, by omega⟩ : Fin b) = ⟨0, by omega⟩ := by
  have h1 : cycNext^[b] (⟨0, by omega⟩ : Fin b) =
      cycNext (cycNext^[b - 1] (⟨0, by omega⟩ : Fin b)) := by
    rw [← Function.iterate_succ_apply' cycNext (b - 1),
      Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hm := cycNext_iterate_zero hb (b - 1) (by omega)
  have hlt : ¬ (cycNext^[b - 1] (⟨0, by omega⟩ : Fin b)).1 + 1 < b := by omega
  rw [h1]; apply Fin.ext; simp [cycNext, hlt]

/-- Block-indexed form of `Q(a, b, c)` on `Fin b × Fin a`. -/
noncomputable def qInfFamProd (a b : ℕ) (c : ℤ) : Matrix (Fin b × Fin a) (Fin b × Fin a) ℝ :=
  Matrix.of fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ↦
    if r₁ = r₂ then 1 / (a : ℝ)
    else if r₂ = cycPrev r₁ then
      if s₁ = s₂ then (c : ℝ) * ((a : ℝ) - 1) / (a : ℝ) else -(c : ℝ) / (a : ℝ)
    else 0

theorem qInfFamProd_def (a b : ℕ) (c : ℤ) :
    qInfFamProd a b c = Matrix.of fun ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ↦
      if r₁ = r₂ then 1 / (a : ℝ)
      else if r₂ = cycPrev r₁ then
        if s₁ = s₂ then (c : ℝ) * ((a : ℝ) - 1) / (a : ℝ) else -(c : ℝ) / (a : ℝ)
      else 0 := by rfl

@[simp]
theorem qInfFamProd_apply (a b : ℕ) (c : ℤ) (r₁ r₂ : Fin b) (s₁ s₂ : Fin a) :
    qInfFamProd a b c (r₁, s₁) (r₂, s₂) =
      if r₁ = r₂ then 1 / (a : ℝ)
      else if r₂ = cycPrev r₁ then
        if s₁ = s₂ then (c : ℝ) * ((a : ℝ) - 1) / (a : ℝ) else -(c : ℝ) / (a : ℝ)
      else 0 := by rfl

/-- The infinite family matrix `Q(a, b, c)` of size `(a * b) × (a * b)` (lines 665–675). -/
noncomputable def qInfFam (a b : ℕ) (c : ℤ) : Matrix (Fin (a * b)) (Fin (a * b)) ℝ :=
  Matrix.reindex (blockEquiv a b) (blockEquiv a b) (qInfFamProd a b c)

theorem qInfFam_def (a b : ℕ) (c : ℤ) :
    qInfFam a b c = Matrix.reindex (blockEquiv a b) (blockEquiv a b) (qInfFamProd a b c) := by rfl

@[simp]
theorem qInfFam_apply_blockEquiv (a b : ℕ) (c : ℤ) (r₁ r₂ : Fin b) (s₁ s₂ : Fin a) :
    qInfFam a b c (blockEquiv a b (r₁, s₁)) (blockEquiv a b (r₂, s₂)) =
      qInfFamProd a b c (r₁, s₁) (r₂, s₂) := by
  simp [qInfFam_def]

/-! ### 2. Regular Orthogonality, No Integral Columns, and `a = 2` Equivalence -/

private lemma sum_ite_eq_val {a : ℕ} (s₀ : Fin a) (x y : ℝ) :
    ∑ s : Fin a, (if s₀ = s then x else y) = x + ((a : ℝ) - 1) * y := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  simp only [↓reduceIte]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Fin.pos s₀).ne'
  have hcongr : ∑ s ∈ Finset.univ.erase s₀, (if s₀ = s then x else y) =
      ∑ _s ∈ Finset.univ.erase s₀, y :=
    Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1.symm]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s₀),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub ha1, Nat.cast_one]

private lemma sum_y_mul_y {a : ℕ} (s₁ s₂ : Fin a) (u v : ℝ) :
    ∑ s : Fin a, (if s₁ = s then u else v) * (if s₂ = s then u else v) =
      if s₁ = s₂ then u * u + ((a : ℝ) - 1) * (v * v)
      else 2 * u * v + ((a : ℝ) - 2) * (v * v) := by
  by_cases h12 : s₁ = s₂
  · subst h12
    simp only [↓reduceIte]
    have hfun : (fun s : Fin a ↦ (if s₁ = s then u else v) * (if s₁ = s then u else v)) =
        fun s ↦ if s₁ = s then u * u else v * v := funext fun s ↦ by split_ifs <;> rfl
    rw [hfun, sum_ite_eq_val s₁]
  · simp only [h12, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)]
    have h2 : s₂ ∈ Finset.univ.erase s₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h2]
    simp only [↓reduceIte, h12, Ne.symm h12]
    have hrest : ∑ s ∈ (Finset.univ.erase s₁).erase s₂,
        (if s₁ = s then u else v) * (if s₂ = s then u else v) = ((a : ℝ) - 2) * (v * v) := by
      have hcongr : ∑ s ∈ (Finset.univ.erase s₁).erase s₂,
          (if s₁ = s then u else v) * (if s₂ = s then u else v) =
          ∑ _s ∈ (Finset.univ.erase s₁).erase s₂, v * v :=
        Finset.sum_congr rfl fun s hs ↦ by
          simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1.symm,
            (Finset.mem_erase.mp hs).1.symm]
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have : Subsingleton (Fin a) := Fin.subsingleton_iff_le_one.mpr (by omega)
        exact h12 (Subsingleton.elim s₁ s₂)
      have hcard : ((Finset.univ.erase s₁).erase s₂).card = a - 2 := by
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ s₁),
          Finset.card_fin]; omega
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub ha2, Nat.cast_ofNat]
    rw [hrest]; ring

private lemma qInfFamProd_rowSum {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (c : ℤ)
    (r₁ : Fin b) (s₁ : Fin a) :
    ∑ x : Fin b × Fin a, qInfFamProd a b c (r₁, s₁) x = 1 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprev : cycPrev r₁ ≠ r₁ := cycPrev_ne_self hb r₁
  rw [Fintype.sum_prod_type]
  have hr : ∀ r₂ : Fin b,
      (∑ s₂ : Fin a, qInfFamProd a b c (r₁, s₁) (r₂, s₂)) = if r₂ = r₁ then 1 else 0 := by
    intro r₂
    by_cases hr1 : r₂ = r₁
    · subst hr1; simp [qInfFamProd_apply, ha0]
    · by_cases hr2 : r₂ = cycPrev r₁
      · subst hr2
        simp only [qInfFamProd_apply, hprev.symm, ↓reduceIte, hr1]
        rw [sum_ite_eq_val s₁]; field_simp [ha0]; ring
      · simp [qInfFamProd_apply, Ne.symm hr1, hr2, hr1]
  simp_rw [hr]
  simp

private lemma qInfFamProd_diag {a b : ℕ} (c : ℤ) (r : Fin b) (s₁ s₂ : Fin a) :
    qInfFamProd a b c (r, s₁) (r, s₂) = 1 / (a : ℝ) := by
  simp [qInfFamProd_apply]

private lemma qInfFamProd_prev {a b : ℕ} (hb : 2 ≤ b) (c : ℤ) {r₁ r₂ : Fin b}
    (h : r₂ = cycPrev r₁) (s₁ s₂ : Fin a) :
    qInfFamProd a b c (r₁, s₁) (r₂, s₂) =
      if s₁ = s₂ then (c : ℝ) * ((a : ℝ) - 1) / (a : ℝ) else -(c : ℝ) / (a : ℝ) := by
  subst h
  have hne : r₁ ≠ cycPrev r₁ := (cycPrev_ne_self hb r₁).symm
  simp [qInfFamProd_apply, hne]

private lemma qInfFamProd_zero {a b : ℕ} (c : ℤ) {r₁ r₂ : Fin b}
    (h1 : r₁ ≠ r₂) (h2 : r₂ ≠ cycPrev r₁) (s₁ s₂ : Fin a) :
    qInfFamProd a b c (r₁, s₁) (r₂, s₂) = 0 := by
  simp [qInfFamProd_apply, h1, h2]

private lemma qInfFamProd_mul_transpose_block {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (r₁ r₂ r : Fin b) (s₁ s₂ : Fin a) :
    (∑ s : Fin a, qInfFamProd a b c (r₁, s₁) (r, s) * qInfFamProd a b c (r₂, s₂) (r, s)) =
      if r = r₁ ∧ r = r₂ then 1 / (a : ℝ)
      else if r = cycPrev r₁ ∧ r = cycPrev r₂ then
        (if s₁ = s₂ then (a : ℝ) - 1 else -1) / (a : ℝ)
      else 0 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc2 : (c : ℝ) ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hrow0 : ∀ t : Fin a, ∑ s : Fin a, (if t = s then (c : ℝ) * ((a : ℝ) - 1) / (a : ℝ)
      else -(c : ℝ) / (a : ℝ)) = 0 := fun t ↦ by rw [sum_ite_eq_val t]; field_simp [ha0]; ring
  have hne_p : ∀ u : Fin b, u ≠ cycPrev u := fun u ↦ (cycPrev_ne_self hb u).symm
  by_cases h1 : r = r₁ <;> by_cases h2 : r = r₂
  · rcases h1 with rfl; rcases h2 with rfl
    simp only [qInfFamProd_diag, ↓reduceIte, one_div, and_self]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ha0]
  · rcases h1 with rfl
    have hnr12 : ¬ (r = r ∧ r = r₂) := fun h ↦ h2 h.2
    have hnp : ¬ (r = cycPrev r ∧ r = cycPrev r₂) := fun h ↦ hne_p r h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr12),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnp)]
    by_cases hp2 : r = cycPrev r₂
    · simp_rw [qInfFamProd_diag, qInfFamProd_prev hb c hp2, ← Finset.mul_sum, hrow0 s₂, mul_zero]
    · simp_rw [qInfFamProd_zero c (Ne.symm h2) hp2, mul_zero, Finset.sum_const_zero]
  · rcases h2 with rfl
    have hnr12 : ¬ (r = r₁ ∧ r = r) := fun h ↦ h1 h.1
    have hnp : ¬ (r = cycPrev r₁ ∧ r = cycPrev r) := fun h ↦ hne_p r h.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr12),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnp)]
    by_cases hp1 : r = cycPrev r₁
    · simp_rw [qInfFamProd_prev hb c hp1, qInfFamProd_diag, ← Finset.sum_mul, hrow0 s₁, zero_mul]
    · simp_rw [qInfFamProd_zero c (Ne.symm h1) hp1, zero_mul, Finset.sum_const_zero]
  · have hnr12 : ¬ (r = r₁ ∧ r = r₂) := fun h ↦ h1 h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr12)]
    by_cases hp1 : r = cycPrev r₁ <;> by_cases hp2 : r = cycPrev r₂
    · simp_rw [qInfFamProd_prev hb c hp1, qInfFamProd_prev hb c hp2, sum_y_mul_y s₁ s₂]
      have hpp : (r = cycPrev r₁ ∧ r = cycPrev r₂) ↔ True := iff_true_intro ⟨hp1, hp2⟩
      simp only [hpp, ↓reduceIte]
      by_cases hs12 : s₁ = s₂
      · simp only [hs12, ↓reduceIte]; field_simp [ha0]
        linear_combination ((a : ℝ) ^ 2 - (a : ℝ)) * hc2
      · simp only [hs12, ↓reduceIte]; field_simp [ha0]
        linear_combination -((a : ℝ) * hc2)
    · simp_rw [qInfFamProd_zero c (Ne.symm h2) hp2, mul_zero, Finset.sum_const_zero]; simp [hp2]
    · simp_rw [qInfFamProd_zero c (Ne.symm h1) hp1, zero_mul, Finset.sum_const_zero]; simp [hp1]
    · simp_rw [qInfFamProd_zero c (Ne.symm h1) hp1, zero_mul, Finset.sum_const_zero]; simp [hp1]

private lemma qInfFamProd_mul_transpose {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) :
    qInfFamProd a b c * (qInfFamProd a b c)ᵀ = 1 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  let g : Fin b → ℝ := fun r ↦
    if r = r₁ ∧ r = r₂ then 1 / (a : ℝ)
    else if r = cycPrev r₁ ∧ r = cycPrev r₂ then
      (if s₁ = s₂ then (a : ℝ) - 1 else -1) / (a : ℝ)
    else 0
  have hblk : ∀ r : Fin b, (∑ s : Fin a,
      qInfFamProd a b c (r₁, s₁) (r, s) * qInfFamProd a b c (r₂, s₂) (r, s)) = g r :=
    fun r ↦ qInfFamProd_mul_transpose_block ha hb hc r₁ r₂ r s₁ s₂
  simp_rw [hblk]
  by_cases hr12 : r₁ = r₂
  · subst hr12
    have hprev1 := cycPrev_ne_self hb r₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
    have hp_mem : cycPrev r₁ ∈ Finset.univ.erase r₁ :=
      Finset.mem_erase.mpr ⟨hprev1, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hp_mem]
    have hrest : ∑ r ∈ (Finset.univ.erase r₁).erase (cycPrev r₁), g r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1, (Finset.mem_erase.mp hr).1]
    rw [hrest, add_zero]
    simp only [g, hprev1, and_self, ↓reduceIte]
    by_cases hs12 : s₁ = s₂ <;> simp [hs12] <;> field_simp [ha0] <;> ring
  · have hzero : ∑ r : Fin b, g r = 0 := Finset.sum_eq_zero fun r _ ↦ by
      have h12 : ¬ (r = r₁ ∧ r = r₂) := fun ⟨a1, a2⟩ ↦ hr12 (a1.symm.trans a2)
      have hp12 : ¬ (r = cycPrev r₁ ∧ r = cycPrev r₂) := fun ⟨a1, a2⟩ ↦
        hr12 (by simpa [cycNext_cycPrev] using congrArg cycNext (a1.symm.trans a2))
      simp [g, h12, hp12]
    rw [hzero]; simp [hr12]

/-- Every row of `qInfFam a b c` sums to `1`. -/
theorem qInfFam_rowSum_eq_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (c : ℤ)
    (i : Fin (a * b)) : ∑ j : Fin (a * b), qInfFam a b c i j = 1 := by
  rw [← (blockEquiv a b).sum_comp]
  obtain ⟨⟨r₁, s₁⟩, rfl⟩ := (blockEquiv a b).surjective i
  simpa [qInfFam_def] using qInfFamProd_rowSum ha hb c r₁ s₁

/-- Every `qInfFam a b c` (`1 ≤ a`, `2 ≤ b`, `c = ±1`) is regular orthogonal with row sum `1`. -/
theorem qInfFam_isRegularOrthogonal {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) : (qInfFam a b c).IsRegularOrthogonal := by
  refine ⟨?_, 1, qInfFam_rowSum_eq_one ha hb c⟩
  rw [qInfFam_def, Matrix.reindex_apply, Matrix.submatrix_equiv_mem_unitary]
  exact (Matrix.mem_orthogonalGroup_iff (Fin b × Fin a) ℝ).mpr
    (qInfFamProd_mul_transpose ha hb hc)

/-- For `2 ≤ a`, `qInfFam a b c` has no integral columns (every column meets a `1 / a` entry). -/
theorem qInfFam_hasNoIntegralCols {a b : ℕ} (ha : 2 ≤ a) (c : ℤ) :
    (qInfFam a b c).HasNoIntegralCols := by
  intro j hj
  obtain ⟨⟨r, s⟩, rfl⟩ := (blockEquiv a b).surjective j
  obtain ⟨z, hz⟩ := hj (blockEquiv a b (r, s))
  simp only [qInfFam_apply_blockEquiv, qInfFamProd_apply, ↓reduceIte] at hz
  have hgt : (0 : ℝ) < 1 / (a : ℝ) := by positivity
  have hlt : 1 / (a : ℝ) < 1 := by
    have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    exact (div_lt_one (by positivity)).mpr ha1
  rw [hz] at hgt hlt
  have h0z : (0 : ℤ) < z := by exact_mod_cast hgt
  have hz1 : z < 1 := by exact_mod_cast hlt
  omega

/-- For `2 ≤ a`, `2 ≤ b`, `c = ±1`, `qInfFam a b c` is a `Q`-switching matrix. -/
theorem qInfFam_isQSwitchingMatrix {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) : IsQSwitchingMatrix (qInfFam a b c) :=
  (isQSwitchingMatrix_iff _).mpr
    ⟨(qInfFam_isRegularOrthogonal (by omega) hb hc).mem_orthogonalGroup,
      qInfFam_hasNoIntegralCols ha c⟩

/-- For `a = 2` and any `b ≥ 2`, `Q(2, b, 1)` and `Q(2, b, -1)` are permutation equivalent
via left-multiplication by the involution swapping the two indices inside every block. -/
theorem qInfFam_two_areMatrixEquivalent {b : ℕ} (_hb : 2 ≤ b) :
    Matrix.AreMatrixEquivalent (qInfFam 2 b 1) (qInfFam 2 b (-1)) := by
  let swapProd : Equiv.Perm (Fin b × Fin 2) :=
    (Equiv.refl (Fin b)).prodCongr (Equiv.swap (0 : Fin 2) 1)
  let p : Equiv.Perm (Fin (2 * b)) :=
    ((blockEquiv 2 b).symm.trans swapProd).trans (blockEquiv 2 b)
  refine ⟨p, 1, ?_⟩
  ext i j
  obtain ⟨⟨r₁, s₁⟩, rfl⟩ := (blockEquiv 2 b).surjective i
  obtain ⟨⟨r₂, s₂⟩, rfl⟩ := (blockEquiv 2 b).surjective j
  rw [Matrix.permMatrix_one, Matrix.mul_one]
  have hp_inv : p⁻¹ (blockEquiv 2 b (r₁, s₁)) =
      blockEquiv 2 b (r₁, Equiv.swap 0 1 s₁) := by
    change p.symm (blockEquiv 2 b (r₁, s₁)) = _
    simp [p, swapProd]
  have hp_mul : ((p.permMatrix ℝ)ᵀ * qInfFam 2 b (-1))
      (blockEquiv 2 b (r₁, s₁)) (blockEquiv 2 b (r₂, s₂)) =
      qInfFam 2 b (-1) (p⁻¹ (blockEquiv 2 b (r₁, s₁))) (blockEquiv 2 b (r₂, s₂)) := by
    rw [Matrix.transpose_permMatrix, Matrix.mul_apply,
      Finset.sum_eq_single (p⁻¹ (blockEquiv 2 b (r₁, s₁)))]
    · simp [Equiv.Perm.permMatrix]
    · intro k _ hk
      have hne : p.symm (blockEquiv 2 b (r₁, s₁)) ≠ k := hk.symm
      simp [Equiv.Perm.permMatrix, hne]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
  rw [hp_mul, hp_inv, qInfFam_apply_blockEquiv,
    qInfFam_apply_blockEquiv, qInfFamProd_apply, qInfFamProd_apply]
  by_cases hr12 : r₁ = r₂
  · simp [hr12]
  · by_cases hrp : r₂ = cycPrev r₁
    · simp only [↓reduceIte, hrp]
      fin_cases s₁ <;> fin_cases s₂ <;> simp <;> norm_num
    · simp [hr12, hrp]

/-! ### 3. Lemma 17 (`lem:qrespinffam`): Characterization of `Q(a, b, c)`-Respecting Vectors -/

/-- Integer sum of entries of `v` in block `r : Fin b`. -/
noncomputable def blockIntSum {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) : ℤ :=
  ∑ s : Fin a, if v (blockEquiv a b (r, s)) = 1 then (1 : ℤ) else 0

/-- Definitional expansion of `blockIntSum`. -/
theorem blockIntSum_def {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) :
    blockIntSum v r = ∑ s : Fin a, if v (blockEquiv a b (r, s)) = 1 then (1 : ℤ) else 0 := by
  rfl

private lemma blockIntSum_nonneg {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) :
    0 ≤ blockIntSum v r :=
  Finset.sum_nonneg fun s _ ↦ by split_ifs <;> omega

private lemma blockIntSum_le {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) :
    blockIntSum v r ≤ a := by
  calc blockIntSum v r
      ≤ ∑ _s : Fin a, (1 : ℤ) := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
    _ = a := by simp

private lemma blockIntSum_cast_eq {a b : ℕ} {v : Fin (a * b) → ℝ} (hv : Matrix.IsBinaryVec v)
    (r : Fin b) :
    (blockIntSum v r : ℝ) = ∑ s : Fin a, v (blockEquiv a b (r, s)) := by
  simp only [blockIntSum_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases hv (blockEquiv a b (r, s)) with h0 | h1 <;> simp [*]

/-- Scaling `((qInfFam a b c)ᵀ *ᵥ v)` by `a` at `(r, s)` reduces to block integer sums
`blockIntSum v r - c * blockIntSum v (cycNext r)` plus `c * a * v (cycNext r, s)`. -/
theorem a_mul_transpose_qInfFam_mulVec {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (c : ℤ)
    {v : Fin (a * b) → ℝ} (hv : Matrix.IsBinaryVec v) (r : Fin b) (s : Fin a) :
    (a : ℝ) * ((qInfFam a b c)ᵀ *ᵥ v) (blockEquiv a b (r, s)) =
      (blockIntSum v r - c * blockIntSum v (cycNext r) : ℤ) +
        (c : ℝ) * (a : ℝ) * v (blockEquiv a b (cycNext r, s)) := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnext : cycNext r ≠ r := cycNext_ne_self hb r
  have hsum : ((qInfFam a b c)ᵀ *ᵥ v) (blockEquiv a b (r, s)) =
      ∑ r₁ : Fin b, ∑ s₁ : Fin a,
        qInfFamProd a b c (r₁, s₁) (r, s) * v (blockEquiv a b (r₁, s₁)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← (blockEquiv a b).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [qInfFam_apply_blockEquiv]
  let g : Fin b → ℝ := fun r₁ ↦
    if r₁ = r then (1 / (a : ℝ)) * ∑ s₁ : Fin a, v (blockEquiv a b (r, s₁))
    else if r₁ = cycNext r then
      (c : ℝ) * v (blockEquiv a b (cycNext r, s)) -
        ((c : ℝ) / (a : ℝ)) * ∑ s₁ : Fin a, v (blockEquiv a b (cycNext r, s₁))
    else 0
  have hr : ∀ r₁ : Fin b, (∑ s₁ : Fin a,
      qInfFamProd a b c (r₁, s₁) (r, s) * v (blockEquiv a b (r₁, s₁))) = g r₁ := by
    intro r₁
    by_cases hr_eq : r₁ = r
    · rcases hr_eq with rfl; simp [g, qInfFamProd_apply, ← Finset.mul_sum]
    · by_cases hr_nx : r₁ = cycNext r
      · rcases hr_nx with rfl
        have hprev : r = cycPrev (cycNext r) := (cycPrev_cycNext r).symm
        have hterm_s : ∀ s₁ : Fin a,
            qInfFamProd a b c (cycNext r, s₁) (r, s) * v (blockEquiv a b (cycNext r, s₁)) =
              (if s₁ = s then (c : ℝ) * v (blockEquiv a b (cycNext r, s)) else 0) -
                ((c : ℝ) / (a : ℝ)) * v (blockEquiv a b (cycNext r, s₁)) := by
          intro s₁
          simp only [qInfFamProd_apply, hnext, ↓reduceIte, ← hprev]
          by_cases hs1 : s₁ = s
          · subst hs1; simp only [↓reduceIte]; field_simp [ha0]
          · simp only [hs1, ↓reduceIte]; ring
        simp only [g, hr_eq, ↓reduceIte]
        simp_rw [hterm_s]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      · have hnot_prev : r ≠ cycPrev r₁ := fun heq ↦ hr_nx (by rw [heq, cycNext_cycPrev])
        have hz : ∀ s₁ : Fin a, qInfFamProd a b c (r₁, s₁) (r, s) = 0 :=
          fun s₁ ↦ qInfFamProd_zero c hr_eq hnot_prev s₁ s
        simp [g, hz, hr_eq, hr_nx]
  rw [hsum]
  simp_rw [hr]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hnx_mem : cycNext r ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hnext, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hnx_mem]
  have hrest : ∑ r₁ ∈ (Finset.univ.erase r).erase (cycNext r), g r₁ = 0 :=
    Finset.sum_eq_zero fun r₁ hr₁ ↦ by
      simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hr₁).2).1, (Finset.mem_erase.mp hr₁).1]
  rw [hrest, add_zero]
  simp only [g, hnext, ↓reduceIte]
  rw [← blockIntSum_cast_eq hv r, ← blockIntSum_cast_eq hv (cycNext r)]
  push_cast
  field_simp [ha0]
  ring

private lemma blockIntSum_ge_one_of_eq_one {a b : ℕ} {v : Fin (a * b) → ℝ}
    {r : Fin b} {s : Fin a} (h : v (blockEquiv a b (r, s)) = 1) :
    1 ≤ blockIntSum v r := by
  let f : Fin a → ℤ := fun s' ↦ if v (blockEquiv a b (r, s')) = 1 then 1 else 0
  have hle : f s ≤ ∑ s' : Fin a, f s' :=
    Finset.single_le_sum (fun s' _ ↦ by dsimp [f]; split_ifs <;> omega) (Finset.mem_univ s)
  simpa [blockIntSum_def, f, h] using hle

private lemma blockIntSum_le_sub_one_of_eq_zero {a b : ℕ} {v : Fin (a * b) → ℝ}
    {r : Fin b} {s : Fin a} (h : v (blockEquiv a b (r, s)) = 0) :
    blockIntSum v r ≤ (a : ℤ) - 1 := by
  have hsum : blockIntSum v r =
      (if v (blockEquiv a b (r, s)) = 1 then (1 : ℤ) else 0) +
        ∑ s' ∈ Finset.univ.erase s, if v (blockEquiv a b (r, s')) = 1 then (1 : ℤ) else 0 := by
    rw [blockIntSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
  have hrest : (∑ s' ∈ Finset.univ.erase s,
      if v (blockEquiv a b (r, s')) = 1 then (1 : ℤ) else 0) ≤ (a : ℤ) - 1 := by
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Fin.pos s).ne'
    calc _ ≤ ∑ _s' ∈ Finset.univ.erase s, (1 : ℤ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = (a : ℤ) - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ s), Nat.cast_sub ha1]
  rw [hsum, h]; simp only [zero_ne_one, ↓reduceIte, zero_add]; exact hrest

/-- **Lemma 17 (`lem:qrespinffam`, lines 680–685)**: a real vector `v` on `Fin (a * b)` is
`Q(a, b, c)`-respecting if and only if `v` is binary and each block sum satisfies
`S r ≡ c * S (r + 1) [ZMOD a]`. -/
theorem mem_respectingVecs_qInfFam_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) (v : Fin (a * b) → ℝ) :
    v ∈ (qInfFam a b c).respectingVecs ↔
      Matrix.IsBinaryVec v ∧ ∀ r : Fin b,
        (∑ s : Fin a, if v (blockEquiv a b (r, s)) = 1 then (1 : ℤ) else 0) ≡
          c * (∑ s : Fin a, if v (blockEquiv a b (cycNext r, s)) = 1 then (1 : ℤ) else 0)
            [ZMOD (a : ℤ)] := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.mem_respectingVecs]
  refine and_congr_right fun hv ↦ ?_
  change Matrix.IsBinaryVec ((qInfFam a b c)ᵀ *ᵥ v) ↔
    ∀ r : Fin b, blockIntSum v r ≡ c * blockIntSum v (cycNext r) [ZMOD (a : ℤ)]
  constructor
  · intro hbin r
    let s0 : Fin a := ⟨0, by omega⟩
    have hmul := a_mul_transpose_qInfFam_mulVec ha hb c hv r s0
    rw [Int.modEq_iff_dvd]
    rcases hbin (blockEquiv a b (r, s0)) with h0 | h1 <;>
      rcases hv (blockEquiv a b (cycNext r, s0)) with hv0 | hv1
    · rw [h0, mul_zero, hv0, mul_zero, add_zero] at hmul
      have hdz : (blockIntSum v r - c * blockIntSum v (cycNext r) : ℤ) = 0 := by
        exact_mod_cast hmul.symm
      exact ⟨0, by linarith⟩
    · rw [h0, mul_zero, hv1, mul_one] at hmul
      have hdz : (blockIntSum v r - c * blockIntSum v (cycNext r) : ℤ) + c * a = 0 := by
        exact_mod_cast hmul.symm
      exact ⟨c, by linarith⟩
    · rw [h1, mul_one, hv0, mul_zero, add_zero] at hmul
      have hdz : (blockIntSum v r - c * blockIntSum v (cycNext r) : ℤ) = a := by
        exact_mod_cast hmul.symm
      exact ⟨-1, by linarith⟩
    · rw [h1, mul_one, hv1, mul_one] at hmul
      have hdz : (blockIntSum v r - c * blockIntSum v (cycNext r) : ℤ) + c * a = a := by
        exact_mod_cast hmul.symm
      exact ⟨c - 1, by linarith⟩
  · intro hmod i
    obtain ⟨⟨r, s⟩, rfl⟩ := (blockEquiv a b).surjective i
    have hmul := a_mul_transpose_qInfFam_mulVec ha hb c hv r s
    have hSr0 := blockIntSum_nonneg v r
    have hSra := blockIntSum_le v r
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hmod r)
    let z : ℤ := -k + c * if v (blockEquiv a b (cycNext r, s)) = 1 then 1 else 0
    have hmul_z : (a : ℝ) * ((qInfFam a b c)ᵀ *ᵥ v) (blockEquiv a b (r, s)) =
        (a : ℝ) * (z : ℝ) := by
      have hdiff : blockIntSum v r - c * blockIntSum v (cycNext r) = (a : ℤ) * (-k) := by linarith
      rw [hmul, hdiff]
      rcases hv (blockEquiv a b (cycNext r, s)) with hv0 | hv1
      · simp [z, hv0]
      · simp [z, hv1]; ring
    have hval : ((qInfFam a b c)ᵀ *ᵥ v) (blockEquiv a b (r, s)) = (z : ℝ) :=
      mul_left_cancel₀ ha0 hmul_z
    have hz_bounds : -(a : ℤ) < (a : ℤ) * z ∧ (a : ℤ) * z < 2 * (a : ℤ) := by
      have haz : (a : ℤ) * z = blockIntSum v r - c * blockIntSum v (cycNext r) +
          c * (a : ℤ) * if v (blockEquiv a b (cycNext r, s)) = 1 then 1 else 0 := by
        simp only [z]; linarith
      rw [haz]
      rcases hv (blockEquiv a b (cycNext r, s)) with hv0 | hv1
      · have hSn0 := blockIntSum_nonneg v (cycNext r)
        have hSna := blockIntSum_le_sub_one_of_eq_zero hv0
        rcases hc with rfl | rfl <;> simp [hv0] <;> constructor <;> omega
      · have hSn1 := blockIntSum_ge_one_of_eq_one hv1
        have hSna := blockIntSum_le v (cycNext r)
        rcases hc with rfl | rfl <;> simp [hv1] <;> constructor <;> omega
    have hz01 : z = 0 ∨ z = 1 := by
      zify at ha
      have h1 : 0 ≤ z := by by_contra!; nlinarith
      have h2 : z ≤ 1 := by by_contra!; nlinarith
      omega
    rcases hz01 with hz0 | hz1
    · left; simpa [hz0] using hval
    · right; simpa [hz1] using hval

/-! ### 4. Lemma 18 (`lem:rqinffam`): Cardinality of `𝒱_{Q(a, b, c)}` -/

private noncomputable def blockSubset {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) :
    Finset (Fin a) :=
  Finset.univ.filter fun s : Fin a ↦ v (blockEquiv a b (r, s)) = 1

private lemma blockIntSum_eq_card_blockSubset {a b : ℕ} (v : Fin (a * b) → ℝ) (r : Fin b) :
    blockIntSum v r = ((blockSubset v r).card : ℤ) := by
  simp only [blockIntSum_def, blockSubset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl

private noncomputable def equivBlockFinsets {a b : ℕ} :
    {v : Fin (a * b) → ℝ // Matrix.IsBinaryVec v} ≃ (Fin b → Finset (Fin a)) where
  toFun v := fun r ↦ blockSubset v.1 r
  invFun f :=
    ⟨fun i ↦ let p := (blockEquiv a b).symm i; if p.2 ∈ f p.1 then 1 else 0,
      fun i ↦ by dsimp; split_ifs <;> simp⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    obtain ⟨⟨r, s⟩, rfl⟩ := (blockEquiv a b).surjective i
    simp only [Equiv.symm_apply_apply, blockSubset, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v.2 (blockEquiv a b (r, s)) with h | h <;> simp [h]
  right_inv f := funext fun r ↦ by ext s; simp [blockSubset]

private lemma card_resp_eq_card_finsetTuple {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) :
    Nat.card (qInfFam a b c).respectingVecs =
      (Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
        ∀ r : Fin b, ((f r).card : ℤ) ≡ c * ((f (cycNext r)).card : ℤ) [ZMOD (a : ℤ)]).card := by
  let T : Finset (Fin b → Finset (Fin a)) := Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
    ∀ r : Fin b, ((f r).card : ℤ) ≡ c * ((f (cycNext r)).card : ℤ) [ZMOD (a : ℤ)]
  have himg : ∀ v : {v : Fin (a * b) → ℝ // Matrix.IsBinaryVec v},
      v.1 ∈ (qInfFam a b c).respectingVecs ↔ equivBlockFinsets v ∈ T := fun v ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_respectingVecs_qInfFam_iff ha hb hc, and_iff_right v.2]
    refine forall_congr' fun r ↦ ?_
    change blockIntSum v.1 r ≡ c * blockIntSum v.1 (cycNext r) [ZMOD (a : ℤ)] ↔ _
    rw [blockIntSum_eq_card_blockSubset, blockIntSum_eq_card_blockSubset]; rfl
  let e : (qInfFam a b c).respectingVecs ≃ T :=
    ⟨fun v ↦ ⟨equivBlockFinsets ⟨v.1, v.2.1⟩, (himg ⟨v.1, v.2.1⟩).mp v.2⟩,
     fun f ↦ ⟨(equivBlockFinsets.symm f.1).1, (himg _).mpr (by simp [f.2])⟩,
     fun v ↦ Subtype.ext <|
       show (equivBlockFinsets.symm (equivBlockFinsets ⟨v.1, v.2.1⟩)).1 = v.1 from
         congrArg Subtype.val (equivBlockFinsets.symm_apply_apply ⟨v.1, v.2.1⟩),
     fun f ↦ Subtype.ext (equivBlockFinsets.apply_symm_apply f.1)⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma card_filter_zeroMod {a b : ℕ} (ha : 1 ≤ a) :
    (Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
      ∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a).card = 2 ^ b := by
  let g : (Fin b → Bool) ≃
      {f : Fin b → Finset (Fin a) // ∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a} :=
    { toFun := fun w ↦ ⟨fun r ↦ if w r then Finset.univ else ∅,
        fun r ↦ by by_cases hw : w r <;> simp [hw]⟩
      invFun := fun f r ↦ decide ((f.1 r).card = a)
      left_inv := fun w ↦ funext fun r ↦ by cases hw : w r <;> simp [hw]; omega
      right_inv := fun f ↦ Subtype.ext <| funext fun r ↦ by
        rcases f.2 r with h0 | ha'
        · simp [show 0 ≠ a by omega, Finset.card_eq_zero.mp h0]
        · simp [Finset.eq_univ_of_card (f.1 r) (ha'.trans (Fintype.card_fin a).symm)] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr g]; simp

private lemma card_tuple_powersetCard {a b : ℕ} (t : Fin b → ℕ) :
    (Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
      ∀ r : Fin b, (f r).card = t r).card = ∏ r : Fin b, a.choose (t r) := by
  rw [show (Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
      ∀ r : Fin b, (f r).card = t r) =
      Fintype.piFinset fun r : Fin b ↦ (Finset.univ : Finset (Fin a)).powersetCard (t r) by
    ext f; simp [Fintype.mem_piFinset, Finset.mem_powersetCard], Fintype.card_piFinset]
  simp [Finset.card_powersetCard]

private lemma modEq_cycNext_const {a b : ℕ} (hb : 2 ≤ b)
    {k : Fin b → ℕ} (hk : ∀ r : Fin b, (k r : ℤ) ≡ (k (cycNext r) : ℤ) [ZMOD (a : ℤ)])
    (r₁ r₂ : Fin b) : (k r₁ : ℤ) ≡ (k r₂ : ℤ) [ZMOD (a : ℤ)] := by
  have hstep : ∀ n : ℕ, (k r₁ : ℤ) ≡ (k (cycNext^[n] r₁) : ℤ) [ZMOD (a : ℤ)] := by
    intro n; induction n with
    | zero => exact Int.ModEq.rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hk _)
  have hm : cycNext^[b - r₁.1] r₁ = ⟨0, by omega⟩ := by
    calc cycNext^[b - r₁.1] r₁
        = cycNext^[b - r₁.1] (cycNext^[r₁.1] ⟨0, by omega⟩) := by
            rw [Fin.ext (cycNext_iterate_zero hb r₁.1 r₁.2)]
      _ = cycNext^[b - r₁.1 + r₁.1] ⟨0, by omega⟩ := (Function.iterate_add_apply _ _ _ _).symm
      _ = ⟨0, by omega⟩ := by rw [show b - r₁.1 + r₁.1 = b by omega, cycNext_iterate_b_zero hb]
  have hn : cycNext^[r₂.1 + (b - r₁.1)] r₁ = r₂ := by
    rw [Function.iterate_add_apply, hm]; exact Fin.ext (cycNext_iterate_zero hb r₂.1 r₂.2)
  rw [← hn]; exact hstep _

private lemma modEq_cycNext_neg_step {a b : ℕ}
    {k : Fin b → ℕ} (hk : ∀ r : Fin b, (k r : ℤ) ≡ -(k (cycNext r) : ℤ) [ZMOD (a : ℤ)]) :
    ∀ n : ℕ, ∀ r : Fin b,
      (k r : ℤ) ≡ (-1 : ℤ) ^ n * (k (cycNext^[n] r) : ℤ) [ZMOD (a : ℤ)] := by
  intro n; induction n with
  | zero => intro r; simp
  | succ n ih =>
    intro r; rw [Function.iterate_succ_apply']
    refine (ih r).trans ?_
    have h2 := (hk (cycNext^[n] r)).mul_left ((-1 : ℤ) ^ n)
    rwa [show (-1 : ℤ) ^ n * -(k (cycNext (cycNext^[n] r)) : ℤ) =
      (-1 : ℤ) ^ (n + 1) * (k (cycNext (cycNext^[n] r)) : ℤ) by ring] at h2

private lemma card_eq_of_modEq_zero_or_a {a x : ℕ} (ha : 1 ≤ a) (hx : x ≤ a)
    (hmod : (x : ℤ) ≡ 0 [ZMOD (a : ℤ)]) : x = 0 ∨ x = a := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have : k = 0 ∨ k = -1 := by
    zify at ha hx; have : -1 ≤ k := by by_contra!; nlinarith
    have : k ≤ 0 := by by_contra!; nlinarith
    omega
  rcases this with rfl | rfl <;> omega

private lemma card_eq_of_modEq_val {a x y : ℕ} (_ha : 1 ≤ a) (hx : x ≤ a) (hy1 : 1 ≤ y)
    (hya : y < a) (hmod : (x : ℤ) ≡ (y : ℤ) [ZMOD (a : ℤ)]) : x = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hk0 : k = 0 := by
    zify at hx hy1 hya; have : 0 ≤ k := by by_contra!; nlinarith
    have : k ≤ 0 := by by_contra!; nlinarith
    omega
  rw [hk0, mul_zero] at hk; omega

private lemma card_eq_of_modEq_neg {a x y : ℕ} (_ha : 1 ≤ a) (hx : x ≤ a) (hy1 : 1 ≤ y)
    (hya : y < a) (hmod : (x : ℤ) ≡ -(y : ℤ) [ZMOD (a : ℤ)]) : x = a - y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hk1 : k = -1 := by
    zify at hx hy1 hya; have : -1 ≤ k := by by_contra!; nlinarith
    have : k ≤ -1 := by by_contra!; nlinarith
    omega
  rw [hk1, mul_neg_one] at hk; omega

private lemma modEq_zero_of_eq_zero_or_eq {a x : ℕ} (hx : x = 0 ∨ x = a) :
    (x : ℤ) ≡ 0 [ZMOD (a : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  rcases hx with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨-1, by simp⟩

private lemma neg_odd_block_congr {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hb_odd : Odd b)
    {f : Fin b → Finset (Fin a)} (hr_le : ∀ r : Fin b, (f r).card ≤ a)
    (hf : ∀ r : Fin b, ((f r).card : ℤ) ≡ -((f (cycNext r)).card : ℤ) [ZMOD (a : ℤ)]) :
    (∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a) ∨
      (Even a ∧ ∀ r : Fin b, (f r).card = a / 2) := by
  let r0 : Fin b := ⟨0, by omega⟩
  have hstep : ∀ r : Fin b,
      ((f r0).card : ℤ) ≡ (-1 : ℤ) ^ r.1 * ((f r).card : ℤ) [ZMOD (a : ℤ)] := fun r ↦ by
    have h := modEq_cycNext_neg_step hf r.1 r0
    rwa [show cycNext^[r.1] r0 = r from Fin.ext (cycNext_iterate_zero hb r.1 r.2)] at h
  have hloop : ((f r0).card : ℤ) ≡ -((f r0).card : ℤ) [ZMOD (a : ℤ)] := by
    have h := modEq_cycNext_neg_step hf b r0
    rw [cycNext_iterate_b_zero hb, Odd.neg_one_pow hb_odd] at h
    simpa using h
  have hcon : ∀ r : Fin b, ((f r).card : ℤ) ≡ ((f r0).card : ℤ) [ZMOD (a : ℤ)] := fun r ↦ by
    have h1 := hstep r
    rcases Nat.even_or_odd r.1 with hr_e | hr_o
    · rw [Even.neg_one_pow hr_e, one_mul] at h1; exact h1.symm
    · rw [Odd.neg_one_pow hr_o, neg_one_mul] at h1
      rw [Int.modEq_iff_dvd] at h1 hloop ⊢
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := hloop
      exact ⟨k1 - k2, by linarith⟩
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hloop
  have hm_cases : m = 0 ∨ m = -1 ∨ m = -2 := by
    have hle := hr_le r0
    zify at ha hle
    have h1 : -2 ≤ m := by by_contra!; nlinarith
    have h2 : m ≤ 0 := by by_contra!; nlinarith
    omega
  rcases hm_cases with rfl | rfl | rfl
  · left; intro r
    have h0 : (f r0).card = 0 := by omega
    have hr := hcon r; rw [h0] at hr
    exact card_eq_of_modEq_zero_or_a ha (hr_le r) hr
  · right
    refine ⟨⟨(f r0).card, by omega⟩, fun r ↦ ?_⟩
    have h0 : (f r0).card = a / 2 := by omega
    have hr := hcon r; rw [h0] at hr
    exact card_eq_of_modEq_val ha (hr_le r) (by omega) (by omega) hr
  · left; intro r
    have h0 : (f r0).card = a := by omega
    exact card_eq_of_modEq_zero_or_a ha (hr_le r)
      ((hcon r).trans (modEq_zero_of_eq_zero_or_eq (Or.inr h0)))

private lemma card_union_Ico_blocks {a b : ℕ} (ha : 1 ≤ a) (r0 : Fin b)
    (t : ℕ → Fin b → ℕ) (ht0 : ∀ i, 1 ≤ i → i < a → t i r0 = i)
    (hch : ∀ i, 1 ≤ i → i < a → ∀ r : Fin b, a.choose (t i r) = a.choose i) :
    (Finset.univ.filter (fun f : Fin b → Finset (Fin a) ↦
        ∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a) ∪
      (Finset.Ico 1 a).biUnion fun i ↦
        Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
          ∀ r : Fin b, (f r).card = t i r).card =
      2 ^ b + ∑ i ∈ Finset.Ico 1 a, (a.choose i) ^ b := by
  let F0 : Finset (Fin b → Finset (Fin a)) := Finset.univ.filter fun f ↦
    ∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a
  let Fi : ℕ → Finset (Fin b → Finset (Fin a)) := fun i ↦
    Finset.univ.filter fun f ↦ ∀ r : Fin b, (f r).card = t i r
  have hdisj : Disjoint F0 ((Finset.Ico 1 a).biUnion Fi) := by
    rw [Finset.disjoint_left]; intro f hf0 hfu
    simp only [F0, Fi, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Ico] at hf0 hfu
    obtain ⟨i, hi, hfi⟩ := hfu
    have h1 := hfi r0; rw [ht0 i hi.1 hi.2] at h1
    rcases hf0 r0 with h0 | ha' <;> omega
  have hpair : Set.PairwiseDisjoint (Finset.Ico 1 a : Set ℕ) Fi := by
    intro i hi j hj hij; rw [Function.onFun, Finset.disjoint_left]; intro f hfi hfj
    simp only [Fi, Finset.mem_filter, Finset.mem_univ, true_and] at hfi hfj
    have hi' := Finset.mem_Ico.mp hi; have hj' := Finset.mem_Ico.mp hj
    have h1 := hfi r0; have h2 := hfj r0
    rw [ht0 i hi'.1 hi'.2] at h1; rw [ht0 j hj'.1 hj'.2] at h2
    exact hij (h1.symm.trans h2)
  change (F0 ∪ (Finset.Ico 1 a).biUnion Fi).card = _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair, card_filter_zeroMod ha]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_Ico.mp hi
  rw [show Fi i = Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
    ∀ r : Fin b, (f r).card = t i r from rfl, card_tuple_powersetCard]
  simp [hch i hi'.1 hi'.2]

/-- **Lemma 18 (`lem:rqinffam`, lines 687–702)**: exact 3-case formula for `|𝒱_{Q(a, b, c)}|`. -/
theorem card_respectingVecs_qInfFam {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) {c : ℤ}
    (hc : c = 1 ∨ c = -1) :
    Nat.card (qInfFam a b c).respectingVecs =
      if Even a ∧ Odd b ∧ c = -1 then 2 ^ b + (a.choose (a / 2)) ^ b
      else if Odd a ∧ Odd b ∧ c = -1 then 2 ^ b
      else 2 ^ b + ∑ i ∈ Finset.Ico 1 a, (a.choose i) ^ b := by
  rw [card_resp_eq_card_finsetTuple ha hb hc]
  let F : Finset (Fin b → Finset (Fin a)) :=
    Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
      ∀ r : Fin b, ((f r).card : ℤ) ≡ c * ((f (cycNext r)).card : ℤ) [ZMOD (a : ℤ)]
  let F0 : Finset (Fin b → Finset (Fin a)) :=
    Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
      ∀ r : Fin b, (f r).card = 0 ∨ (f r).card = a
  have hF0_sub : F0 ⊆ F := fun f hf ↦ by
    simp only [F0, F, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact fun r ↦ (modEq_zero_of_eq_zero_or_eq (hf r)).trans
      (by simpa using ((modEq_zero_of_eq_zero_or_eq (hf (cycNext r))).mul_left c).symm)
  let r0 : Fin b := ⟨0, by omega⟩
  have hr_le : ∀ (f : Fin b → Finset (Fin a)) (r : Fin b), (f r).card ≤ a := fun f r ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin a)
  rcases hc with rfl | rfl
  · simp only [show (1 : ℤ) ≠ -1 by omega, and_false, ↓reduceIte]
    let Fi : ℕ → Finset (Fin b → Finset (Fin a)) := fun i ↦
      Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦ ∀ r : Fin b, (f r).card = i
    have hF_eq : F = F0 ∪ (Finset.Ico 1 a).biUnion Fi := by
      ext f
      simp only [F, F0, Fi, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, one_mul, Finset.mem_Ico]
      constructor
      · intro hf
        have hconst := fun r ↦ modEq_cycNext_const hb hf r r0
        by_cases hdiv : (f r0).card = 0 ∨ (f r0).card = a
        · left; intro r
          exact card_eq_of_modEq_zero_or_a ha (hr_le f r)
            ((hconst r).trans (modEq_zero_of_eq_zero_or_eq hdiv))
        · right
          have hlt : (f r0).card < a := lt_of_le_of_ne (hr_le f r0) (fun h ↦ hdiv (Or.inr h))
          have hpos : 1 ≤ (f r0).card := Nat.pos_of_ne_zero (fun h ↦ hdiv (Or.inl h))
          exact ⟨(f r0).card, ⟨hpos, hlt⟩, fun r ↦
            card_eq_of_modEq_val ha (hr_le f r) hpos hlt (hconst r)⟩
      · rintro (hf0 | ⟨i, _, hfi⟩)
        · simpa using (Finset.mem_filter.mp (hF0_sub (Finset.mem_filter.mpr
            ⟨Finset.mem_univ f, hf0⟩))).2
        · intro r; rw [hfi r, hfi (cycNext r)]
    change F.card = _
    rw [hF_eq]
    exact card_union_Ico_blocks ha r0 (fun i _ ↦ i) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
  · by_cases hb_even : Even b
    · have hb_nodd : ¬ Odd b := Nat.not_odd_iff_even.mpr hb_even
      simp only [hb_nodd, false_and, and_false, ↓reduceIte]
      let Fi : ℕ → Finset (Fin b → Finset (Fin a)) := fun i ↦
        Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
          ∀ r : Fin b, (f r).card = if Even r.1 then i else a - i
      have hF_eq : F = F0 ∪ (Finset.Ico 1 a).biUnion Fi := by
        ext f
        simp only [F, F0, Fi, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, neg_one_mul, Finset.mem_Ico]
        constructor
        · intro hf
          have hstep : ∀ r : Fin b,
              ((f r0).card : ℤ) ≡ (-1 : ℤ) ^ r.1 * ((f r).card : ℤ) [ZMOD (a : ℤ)] := fun r ↦ by
            have h := modEq_cycNext_neg_step hf r.1 r0
            rwa [show cycNext^[r.1] r0 = r from Fin.ext (cycNext_iterate_zero hb r.1 r.2)] at h
          by_cases hdiv : (f r0).card = 0 ∨ (f r0).card = a
          · left; intro r
            have hr0_mod : ((f r).card : ℤ) ≡ 0 [ZMOD (a : ℤ)] := by
              have hs := (hstep r).symm.trans (modEq_zero_of_eq_zero_or_eq hdiv)
              rcases Nat.even_or_odd r.1 with hr_e | hr_o
              · rwa [Even.neg_one_pow hr_e, one_mul] at hs
              · simpa [Odd.neg_one_pow hr_o] using hs.neg
            exact card_eq_of_modEq_zero_or_a ha (hr_le f r) hr0_mod
          · right
            have hlt : (f r0).card < a := lt_of_le_of_ne (hr_le f r0) (fun h ↦ hdiv (Or.inr h))
            have hpos : 1 ≤ (f r0).card := Nat.pos_of_ne_zero (fun h ↦ hdiv (Or.inl h))
            refine ⟨(f r0).card, ⟨hpos, hlt⟩, fun r ↦ ?_⟩
            rcases Nat.even_or_odd r.1 with hr_e | hr_o
            · simp only [hr_e, ↓reduceIte]
              exact card_eq_of_modEq_val ha (hr_le f r) hpos hlt
                (by simpa [Even.neg_one_pow hr_e] using (hstep r).symm)
            · simp only [Nat.not_even_iff_odd.mpr hr_o, ↓reduceIte]
              exact card_eq_of_modEq_neg ha (hr_le f r) hpos hlt
                (by simpa [Odd.neg_one_pow hr_o] using (hstep r).symm.neg)
        · rintro (hf0 | ⟨i, hi, hfi⟩)
          · simpa using (Finset.mem_filter.mp (hF0_sub (Finset.mem_filter.mpr
              ⟨Finset.mem_univ f, hf0⟩))).2
          · intro r; rw [hfi r, hfi (cycNext r), Int.modEq_iff_dvd]
            have hpar := cycNext_even_iff_not_even hb_even r
            by_cases hre : Even r.1
            · simp only [hpar, hre, ↓reduceIte, not_true_eq_false]; exact ⟨-1, by omega⟩
            · simp only [hpar, hre, not_false_eq_true, ↓reduceIte]; exact ⟨-1, by omega⟩
      change F.card = _
      rw [hF_eq]
      refine card_union_Ico_blocks ha r0 (fun i r ↦ if Even r.1 then i else a - i)
        (fun i _ _ ↦ by simp [r0]) (fun i _ hi r ↦ ?_)
      split_ifs <;> [rfl; exact Nat.choose_symm hi.le]
    · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_even
      by_cases ha_even : Even a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_even, hb_odd, rfl⟩ h)]
        let Fh : Finset (Fin b → Finset (Fin a)) :=
          Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦ ∀ r : Fin b, (f r).card = a / 2
        have hF_eq : F = F0 ∪ Fh := by
          ext f
          simp only [Finset.mem_union, F0, Fh, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hf
            exact (neg_odd_block_congr ha hb hb_odd (hr_le f)
              (by simpa [F] using hf)).imp id And.right
          · rintro (hf0 | hfh)
            · exact hF0_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf0⟩)
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, neg_one_mul]
              intro r; rw [hfh r, hfh (cycNext r), Int.modEq_iff_dvd]
              obtain ⟨k, hk⟩ := ha_even; exact ⟨-1, by omega⟩
        have hdisj : Disjoint F0 Fh := Finset.disjoint_left.mpr fun f hf0 hfh ↦ by
          simp only [F0, Fh, Finset.mem_filter, Finset.mem_univ, true_and] at hf0 hfh
          have h1 := hfh r0; obtain ⟨m, hm⟩ := ha_even; rcases hf0 r0 with h0 | ha' <;> omega
        change F.card = _
        rw [hF_eq, Finset.card_union_of_disjoint hdisj, card_filter_zeroMod ha,
          show Fh = Finset.univ.filter fun f : Fin b → Finset (Fin a) ↦
            ∀ r : Fin b, (f r).card = a / 2 from rfl, card_tuple_powersetCard]
        simp
      · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_even
        have hno1 : ¬ (Even a ∧ Odd b ∧ (-1 : ℤ) = -1) := fun h ↦ ha_even h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno1),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_odd, hb_odd, rfl⟩ h)]
        have hF_eq : F = F0 := by
          apply Finset.Subset.antisymm _ hF0_sub
          intro f hf
          simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases neg_odd_block_congr ha hb hb_odd (hr_le f) (by simpa [F] using hf) with
            h0 | ⟨he, _⟩
          · exact h0
          · exact absurd he ha_even
        change F.card = _
        rw [hF_eq, card_filter_zeroMod ha]

end Papers.arxiv_2503_08627
