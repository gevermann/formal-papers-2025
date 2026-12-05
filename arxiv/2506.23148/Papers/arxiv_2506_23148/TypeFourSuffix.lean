module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.Ring

/-!
# Adjacent Suffix-Extremal Generating Polynomial Symmetry (`arXiv:2506.23148`)

Establishes bivariate symmetry `swapXY (polyP actL actR B) = polyP actL actR B` (and hence joint
equidistribution `adjCounts_symm`) for the statistics `(adj12Count, adj21Count)` of adjacent
suffix-extremal ascents and descents on `Equiv.Perm (Fin m)` with lower/upper endpoint activities
`(actL, actR)` and downward-bounded prefix-forbidden sets `B c ⊆ {y | y < c}`.

This single inductive `(P, Q, R)` engine drives both:
- **Theorem 5.4 (`X^(4)_4` and `Y^(4)_4`)** via prefix-fiber localization at `0` (`actR = true`),
  and
- **Theorems 3.3 & 3.4 (`X^(2)_11, Y^(2)_11` and `X^(2)_12, Y^(2)_12`, with or without `(3, 0)`)**
  via inverse-reverse transformation `τ u = σ.symm u.rev` (`B = ∅`).
-/

public section

namespace Papers.arxiv_2506_23148

open scoped Finset

/-- Adjacent index `a : Fin m` (`a.val + 1 < m`) is suffix-extremal good in `σ` wrt
`(actL, actR, B)` if `{σ a, σ (a+1)}` are the minimum and maximum of `σ[a:]`, `actL (min)` and
`actR (max)` hold, and `σ[0..a-1]` avoids `B (min)`. -/
@[expose] def IsAdjGood {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : Fin m) : Prop :=
  ∃ h : a.val + 1 < m,
    let a' : Fin m := ⟨a.val + 1, h⟩
    let mn := min (σ a) (σ a')
    let mx := max (σ a) (σ a')
    (∀ b : Fin m, a ≤ b → mn ≤ σ b ∧ σ b ≤ mx) ∧
      actL mn = true ∧ actR mx = true ∧
      ∀ b : Fin m, b < a → σ b ∉ B mn

theorem isAdjGood_def {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : Fin m) :
    IsAdjGood actL actR B σ a ↔
      ∃ h : a.val + 1 < m,
        let a' : Fin m := ⟨a.val + 1, h⟩
        let mn := min (σ a) (σ a')
        let mx := max (σ a) (σ a')
        (∀ b : Fin m, a ≤ b → mn ≤ σ b ∧ σ b ≤ mx) ∧
          actL mn = true ∧ actR mx = true ∧
          ∀ b : Fin m, b < a → σ b ∉ B mn := by
  rfl

instance instDecidableIsAdjGood {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (a : Fin m) : Decidable (IsAdjGood actL actR B σ a) :=
  decidable_of_iff _ (isAdjGood_def actL actR B σ a).symm

/-- Count of suffix-extremal good ascents `σ a < σ (a + 1)`. -/
def adj12Count {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : ℕ :=
  #{a : Fin m | ∃ h : IsAdjGood actL actR B σ a, σ a < σ ⟨a.val + 1, h.1⟩}

theorem adj12Count_def {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    adj12Count actL actR B σ =
      #{a : Fin m | ∃ h : IsAdjGood actL actR B σ a, σ a < σ ⟨a.val + 1, h.1⟩} := by
  rfl

/-- Count of suffix-extremal good descents `σ (a + 1) < σ a`. -/
def adj21Count {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : ℕ :=
  #{a : Fin m | ∃ h : IsAdjGood actL actR B σ a, σ ⟨a.val + 1, h.1⟩ < σ a}

theorem adj21Count_def {m : ℕ} (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    adj21Count actL actR B σ =
      #{a : Fin m | ∃ h : IsAdjGood actL actR B σ a, σ ⟨a.val + 1, h.1⟩ < σ a} := by
  rfl

private noncomputable def polyP {m : ℕ} (actL actR : Fin m → Bool)
    (B : Fin m → Finset (Fin m)) : MvPolynomial (Fin 2) ℤ :=
  ∑ σ : Equiv.Perm (Fin m),
    MvPolynomial.X 0 ^ adj12Count actL actR B σ * MvPolynomial.X 1 ^ adj21Count actL actR B σ

private noncomputable def polyQ {d : ℕ} (actL actR : Fin (d + 1) → Bool)
    (B : Fin (d + 1) → Finset (Fin (d + 1))) : MvPolynomial (Fin 2) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0 = Fin.last d),
    MvPolynomial.X 0 ^ adj12Count actL actR B σ * MvPolynomial.X 1 ^ adj21Count actL actR B σ

private noncomputable def polyR {d : ℕ} (actL actR : Fin (d + 1) → Bool)
    (B : Fin (d + 1) → Finset (Fin (d + 1))) : MvPolynomial (Fin 2) ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0 = 0),
    MvPolynomial.X 0 ^ adj12Count actL actR B σ * MvPolynomial.X 1 ^ adj21Count actL actR B σ

private noncomputable def swapXY : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom

@[simp] private lemma swapXY_X0 :
    swapXY (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0) = _
  rw [MvPolynomial.rename_X]; rfl

@[simp] private lemma swapXY_X1 :
    swapXY (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1) = _
  rw [MvPolynomial.rename_X]; rfl

private def peelActL {d : ℕ} (v₀ : Fin (d + 1)) (actL : Fin (d + 1) → Bool)
    (B : Fin (d + 1) → Finset (Fin (d + 1))) (c : Fin d) : Bool :=
  actL (v₀.succAbove c) && decide (v₀ ∉ B (v₀.succAbove c))

private def peelActR {d : ℕ} (v₀ : Fin (d + 1)) (actR : Fin (d + 1) → Bool) (c : Fin d) : Bool :=
  actR (v₀.succAbove c)

private def peelB {d : ℕ} (v₀ : Fin (d + 1))
    (B : Fin (d + 1) → Finset (Fin (d + 1))) (c : Fin d) : Finset (Fin d) :=
  Finset.univ.filter (fun y : Fin d ↦ v₀.succAbove y ∈ B (v₀.succAbove c))

private lemma peelB_lt {d : ℕ} (v₀ : Fin (d + 1)) {B : Fin (d + 1) → Finset (Fin (d + 1))}
    (hB : ∀ c, ∀ y ∈ B c, y < c) : ∀ c : Fin d, ∀ y ∈ peelB v₀ B c, y < c := by
  intro c y hy
  rw [peelB, Finset.mem_filter] at hy
  exact v₀.succAbove_lt_succAbove_iff.mp (hB _ _ hy.2)

private lemma succAbove_min {d : ℕ} (v₀ : Fin (d + 1)) (x y : Fin d) :
    v₀.succAbove (min x y) = min (v₀.succAbove x) (v₀.succAbove y) :=
  v₀.succAboveOrderEmb.monotone.map_min

private lemma succAbove_max {d : ℕ} (v₀ : Fin (d + 1)) (x y : Fin d) :
    v₀.succAbove (max x y) = max (v₀.succAbove x) (v₀.succAbove y) :=
  v₀.succAboveOrderEmb.monotone.map_max

private def consPerm {d : ℕ} (v₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (d + 1)) :=
  (finSuccEquiv d).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' v₀).symm)

@[simp] private lemma consPerm_zero {d : ℕ} (v₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d)) :
    consPerm v₀ τ 0 = v₀ := by
  simp [consPerm]

@[simp] private lemma consPerm_succ {d : ℕ} (v₀ : Fin (d + 1)) (τ : Equiv.Perm (Fin d))
    (j : Fin d) : consPerm v₀ τ j.succ = v₀.succAbove (τ j) := by
  simp [consPerm]

private lemma consPerm_bijective (d : ℕ) :
    Function.Bijective (fun p : Fin (d + 1) × Equiv.Perm (Fin d) ↦ consPerm p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨v₁, τ₁⟩ ⟨v₂, τ₂⟩ h
    have hv : v₁ = v₂ := by simpa using congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ 0) h
    subst hv
    refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    have hj := congrArg (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ j.succ) h
    simp only [consPerm_succ] at hj
    exact Fin.succAbove_right_injective hj
  · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma isAdjGood_consPerm_succ {d : ℕ} (v₀ : Fin (d + 1))
    (actL actR : Fin (d + 1) → Bool) (B : Fin (d + 1) → Finset (Fin (d + 1)))
    (τ : Equiv.Perm (Fin d)) (b : Fin d) :
    IsAdjGood actL actR B (consPerm v₀ τ) b.succ ↔
      IsAdjGood (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) τ b := by
  constructor
  · rintro ⟨h, htail, hactL, hactR, hB⟩
    have hb : b.val + 1 < d := by simp only [Fin.val_succ] at h; omega
    have hsucc : (⟨b.succ.val + 1, h⟩ : Fin (d + 1)) = (⟨b.val + 1, hb⟩ : Fin d).succ :=
      Fin.ext rfl
    refine ⟨hb, ?_, ?_, ?_, ?_⟩
    · intro k hbk
      have hk := htail k.succ (Fin.succ_le_succ_iff.mpr hbk)
      rw [hsucc, consPerm_succ, consPerm_succ, consPerm_succ,
        ← succAbove_min, ← succAbove_max] at hk
      exact ⟨v₀.succAboveOrderEmb.le_iff_le.mp hk.1, v₀.succAboveOrderEmb.le_iff_le.mp hk.2⟩
    · rw [hsucc, consPerm_succ, consPerm_succ, ← succAbove_min] at hactL hB
      have hv0 := hB 0 (Fin.succ_pos b)
      rw [consPerm_zero] at hv0
      simp [peelActL, hactL, hv0]
    · rw [hsucc, consPerm_succ, consPerm_succ, ← succAbove_max] at hactR
      exact hactR
    · intro k hkb
      have hk := hB k.succ (Fin.succ_lt_succ_iff.mpr hkb)
      rw [hsucc, consPerm_succ, consPerm_succ, consPerm_succ, ← succAbove_min] at hk
      simp [peelB, hk]
  · rintro ⟨hb, htail, hactL, hactR, hB⟩
    have h : b.succ.val + 1 < d + 1 := by simp only [Fin.val_succ]; omega
    have hsucc : (⟨b.succ.val + 1, h⟩ : Fin (d + 1)) = (⟨b.val + 1, hb⟩ : Fin d).succ :=
      Fin.ext rfl
    simp only [peelActL, Bool.and_eq_true, decide_eq_true_eq] at hactL
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · intro k hbk
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt ((Fin.succ_pos b).trans_le hbk))
      have hk' := htail k' (Fin.succ_le_succ_iff.mp hbk)
      rw [hsucc, consPerm_succ, consPerm_succ, consPerm_succ, ← succAbove_min, ← succAbove_max]
      exact ⟨v₀.succAboveOrderEmb.le_iff_le.mpr hk'.1, v₀.succAboveOrderEmb.le_iff_le.mpr hk'.2⟩
    · rw [hsucc, consPerm_succ, consPerm_succ, ← succAbove_min]
      exact hactL.1
    · rw [hsucc, consPerm_succ, consPerm_succ, ← succAbove_max]
      exact hactR
    · intro k hkb
      rw [hsucc, consPerm_succ, consPerm_succ, ← succAbove_min]
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simpa using hactL.2
      · have hk' := hB k' (Fin.succ_lt_succ_iff.mp hkb)
        rw [peelB, Finset.mem_filter] at hk'
        exact fun hm ↦ hk' ⟨Finset.mem_univ _, hm⟩

private lemma isAdjGood_consPerm_zero_iff {e : ℕ} (v₀ : Fin (e + 2))
    (actL actR : Fin (e + 2) → Bool) (B : Fin (e + 2) → Finset (Fin (e + 2)))
    (τ : Equiv.Perm (Fin (e + 1))) :
    IsAdjGood actL actR B (consPerm v₀ τ) 0 ↔
      (actL 0 && actR (Fin.last (e + 1))) = true ∧
        ((v₀ = 0 ∧ τ 0 = Fin.last e) ∨ (v₀ = Fin.last (e + 1) ∧ τ 0 = 0)) := by
  have h01 : (0 : Fin (e + 2)).val + 1 < e + 2 := by simp
  have ha' : (⟨(0 : Fin (e + 2)).val + 1, h01⟩ : Fin (e + 2)) = (0 : Fin (e + 1)).succ :=
    Fin.ext rfl
  constructor
  · rintro ⟨_, htail, hactL, hactR, _⟩
    rw [ha', consPerm_zero, consPerm_succ] at htail hactL hactR
    have hmn_le : min v₀ (v₀.succAbove (τ 0)) ≤ 0 := by
      obtain ⟨b, hb⟩ := (consPerm v₀ τ).surjective 0
      simpa [hb] using (htail b (Fin.zero_le b)).1
    have hmx_ge : Fin.last (e + 1) ≤ max v₀ (v₀.succAbove (τ 0)) := by
      obtain ⟨b, hb⟩ := (consPerm v₀ τ).surjective (Fin.last (e + 1))
      simpa [hb] using (htail b (Fin.zero_le b)).2
    have hmn : min v₀ (v₀.succAbove (τ 0)) = 0 := le_antisymm hmn_le (Fin.zero_le _)
    have hmx : max v₀ (v₀.succAbove (τ 0)) = Fin.last (e + 1) :=
      le_antisymm (Fin.le_last _) hmx_ge
    rw [hmn] at hactL
    rw [hmx] at hactR
    refine ⟨by simp [hactL, hactR], ?_⟩
    rcases min_choice v₀ (v₀.succAbove (τ 0)) with hv0 | hv1
    · rw [hv0] at hmn
      subst hmn
      rw [max_eq_right (Fin.zero_le _), Fin.succAbove_zero] at hmx
      exact Or.inl ⟨rfl, Fin.succ_injective _ hmx⟩
    · have hv0_max : max v₀ (v₀.succAbove (τ 0)) = v₀ := by
        rw [hv1] at hmn; rw [hmn]; exact max_eq_left (Fin.zero_le _)
      rw [hv0_max] at hmx
      rw [hv1, hmx, Fin.succAbove_last] at hmn
      exact Or.inr ⟨hmx, Fin.castSucc_injective _ hmn⟩
  · rintro ⟨hact, ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩⟩
    · simp only [Bool.and_eq_true] at hact
      rcases hact with ⟨hactL, hactR⟩
      refine ⟨h01, ?_, ?_, ?_, fun b hb ↦ absurd hb (Fin.not_lt_zero b)⟩
      · intro b _
        rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_zero, Fin.succ_last,
          min_eq_left (Fin.zero_le _), max_eq_right (Fin.zero_le _)]
        exact ⟨Fin.zero_le _, Fin.le_last _⟩
      · rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_zero, Fin.succ_last,
          min_eq_left (Fin.zero_le _)]
        exact hactL
      · rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_zero, Fin.succ_last,
          max_eq_right (Fin.zero_le _)]
        exact hactR
    · simp only [Bool.and_eq_true] at hact
      rcases hact with ⟨hactL, hactR⟩
      refine ⟨h01, ?_, ?_, ?_, fun b hb ↦ absurd hb (Fin.not_lt_zero b)⟩
      · intro b _
        rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_last, Fin.castSucc_zero,
          min_eq_right (Fin.zero_le _), max_eq_left (Fin.zero_le _)]
        exact ⟨Fin.zero_le _, Fin.le_last _⟩
      · rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_last, Fin.castSucc_zero,
          min_eq_right (Fin.zero_le _)]
        exact hactL
      · rw [ha', consPerm_zero, consPerm_succ, hτ, Fin.succAbove_last, Fin.castSucc_zero,
          max_eq_left (Fin.zero_le _)]
        exact hactR

private lemma counts_consPerm {e : ℕ} (v₀ : Fin (e + 2))
    (actL actR : Fin (e + 2) → Bool) (B : Fin (e + 2) → Finset (Fin (e + 2)))
    (τ : Equiv.Perm (Fin (e + 1))) :
    adj12Count actL actR B (consPerm v₀ τ) =
        adj12Count (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) τ +
          (if (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = 0 ∧ τ 0 = Fin.last e
            then 1 else 0) ∧
      adj21Count actL actR B (consPerm v₀ τ) =
        adj21Count (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) τ +
          (if (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = Fin.last (e + 1) ∧ τ 0 = 0
            then 1 else 0) := by
  let S12 := Finset.univ.filter fun a : Fin (e + 2) ↦
    ∃ h : IsAdjGood actL actR B (consPerm v₀ τ) a, consPerm v₀ τ a < consPerm v₀ τ ⟨a.val + 1, h.1⟩
  let S21 := Finset.univ.filter fun a : Fin (e + 2) ↦
    ∃ h : IsAdjGood actL actR B (consPerm v₀ τ) a, consPerm v₀ τ ⟨a.val + 1, h.1⟩ < consPerm v₀ τ a
  have hpart12 : #S12 = #{a ∈ S12 | a ≠ 0} + #{a ∈ S12 | a = 0} := by
    have h := Finset.card_filter_add_card_filter_not (s := S12) (p := fun a ↦ a = 0)
    change #{a ∈ S12 | a = 0} + #{a ∈ S12 | a ≠ 0} = #S12 at h
    omega
  have hpart21 : #S21 = #{a ∈ S21 | a ≠ 0} + #{a ∈ S21 | a = 0} := by
    have h := Finset.card_filter_add_card_filter_not (s := S21) (p := fun a ↦ a = 0)
    change #{a ∈ S21 | a = 0} + #{a ∈ S21 | a ≠ 0} = #S21 at h
    omega
  have hsucc12 :
      #{a ∈ S12 | a ≠ 0} = adj12Count (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) τ := by
    rw [adj12Count_def]
    symm
    refine Finset.card_bij (fun b _ ↦ b.succ) (fun b hb ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) fun a ha ↦ ?_
    · rw [Finset.mem_filter] at hb
      rcases hb.2 with ⟨hgood, hlt⟩
      have hgood' := (isAdjGood_consPerm_succ v₀ actL actR B τ b).mpr hgood
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood', ?_⟩⟩,
        Fin.succ_ne_zero b⟩
      have hsucc : (⟨b.succ.val + 1, hgood'.1⟩ : Fin (e + 2)) =
          (⟨b.val + 1, hgood.1⟩ : Fin _).succ := Fin.ext rfl
      rw [hsucc, consPerm_succ, consPerm_succ]
      exact v₀.succAbove_lt_succAbove_iff.mpr hlt
    · rw [Finset.mem_filter] at ha
      obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero ha.2
      rcases (Finset.mem_filter.mp ha.1).2 with ⟨hgood', hlt'⟩
      have hgood := (isAdjGood_consPerm_succ v₀ actL actR B τ b).mp hgood'
      have hsucc : (⟨b.succ.val + 1, hgood'.1⟩ : Fin (e + 2)) =
          (⟨b.val + 1, hgood.1⟩ : Fin _).succ := Fin.ext rfl
      rw [hsucc, consPerm_succ, consPerm_succ, v₀.succAbove_lt_succAbove_iff] at hlt'
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood, hlt'⟩⟩, rfl⟩
  have hsucc21 :
      #{a ∈ S21 | a ≠ 0} = adj21Count (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) τ := by
    rw [adj21Count_def]
    symm
    refine Finset.card_bij (fun b _ ↦ b.succ) (fun b hb ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h) fun a ha ↦ ?_
    · rw [Finset.mem_filter] at hb
      rcases hb.2 with ⟨hgood, hlt⟩
      have hgood' := (isAdjGood_consPerm_succ v₀ actL actR B τ b).mpr hgood
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood', ?_⟩⟩,
        Fin.succ_ne_zero b⟩
      have hsucc : (⟨b.succ.val + 1, hgood'.1⟩ : Fin (e + 2)) =
          (⟨b.val + 1, hgood.1⟩ : Fin _).succ := Fin.ext rfl
      rw [hsucc, consPerm_succ, consPerm_succ]
      exact v₀.succAbove_lt_succAbove_iff.mpr hlt
    · rw [Finset.mem_filter] at ha
      obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero ha.2
      rcases (Finset.mem_filter.mp ha.1).2 with ⟨hgood', hlt'⟩
      have hgood := (isAdjGood_consPerm_succ v₀ actL actR B τ b).mp hgood'
      have hsucc : (⟨b.succ.val + 1, hgood'.1⟩ : Fin (e + 2)) =
          (⟨b.val + 1, hgood.1⟩ : Fin _).succ := Fin.ext rfl
      rw [hsucc, consPerm_succ, consPerm_succ, v₀.succAbove_lt_succAbove_iff] at hlt'
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hgood, hlt'⟩⟩, rfl⟩
  have h0_12 : (0 : Fin (e + 2)) ∈ S12 ↔
      (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = 0 ∧ τ 0 = Fin.last e := by
    simp only [S12, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hgood, hlt⟩
      have hiff := (isAdjGood_consPerm_zero_iff v₀ actL actR B τ).mp hgood
      rcases hiff with ⟨hact, hcase | ⟨hv0, _⟩⟩
      · exact ⟨hact, hcase.1, hcase.2⟩
      · rw [consPerm_zero, hv0] at hlt
        exact absurd hlt (not_lt_of_ge (Fin.le_last _))
    · rintro ⟨hact, hv0, hτ⟩
      have hgood := (isAdjGood_consPerm_zero_iff v₀ actL actR B τ).mpr ⟨hact, Or.inl ⟨hv0, hτ⟩⟩
      refine ⟨hgood, ?_⟩
      have ha' : (⟨(0 : Fin (e + 2)).val + 1, hgood.1⟩ : Fin (e + 2)) = (0 : Fin (e + 1)).succ :=
        Fin.ext rfl
      rw [ha', consPerm_zero, consPerm_succ, hv0, hτ, Fin.succAbove_zero, Fin.succ_last]
      exact Fin.pos_iff_ne_zero.mpr Fin.last_pos.ne'
  have h0_21 : (0 : Fin (e + 2)) ∈ S21 ↔
      (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = Fin.last (e + 1) ∧ τ 0 = 0 := by
    simp only [S21, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hgood, hlt⟩
      have hiff := (isAdjGood_consPerm_zero_iff v₀ actL actR B τ).mp hgood
      rcases hiff with ⟨hact, ⟨hv0, _⟩ | hcase⟩
      · rw [consPerm_zero, hv0] at hlt
        exact absurd hlt (Fin.not_lt_zero _)
      · exact ⟨hact, hcase.1, hcase.2⟩
    · rintro ⟨hact, hv0, hτ⟩
      have hgood := (isAdjGood_consPerm_zero_iff v₀ actL actR B τ).mpr ⟨hact, Or.inr ⟨hv0, hτ⟩⟩
      refine ⟨hgood, ?_⟩
      have ha' : (⟨(0 : Fin (e + 2)).val + 1, hgood.1⟩ : Fin (e + 2)) = (0 : Fin (e + 1)).succ :=
        Fin.ext rfl
      rw [ha', consPerm_zero, consPerm_succ, hv0, hτ, Fin.succAbove_last, Fin.castSucc_zero]
      exact Fin.last_pos
  have hc12 : #{a ∈ S12 | a = 0} =
      if (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = 0 ∧ τ 0 = Fin.last e then 1 else 0 := by
    split_ifs with h
    · have heq : S12.filter (· = 0) = {0} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨ha ▸ h0_12.mpr h, ha⟩⟩
      rw [heq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha ha0; exact h (h0_12.mp (ha0 ▸ ha))
  have hc21 : #{a ∈ S21 | a = 0} =
      if (actL 0 && actR (Fin.last (e + 1))) = true ∧ v₀ = Fin.last (e + 1) ∧ τ 0 = 0
        then 1 else 0 := by
    split_ifs with h
    · have heq : S21.filter (· = 0) = {0} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨ha ▸ h0_21.mpr h, ha⟩⟩
      rw [heq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha ha0; exact h (h0_21.mp (ha0 ▸ ha))
  exact ⟨by rw [adj12Count_def]; change #S12 = _; rw [hpart12, hsucc12, hc12],
    by rw [adj21Count_def]; change #S21 = _; rw [hpart21, hsucc21, hc21]⟩

private lemma polyR_rec {e : ℕ} (actL actR : Fin (e + 2) → Bool)
    (B : Fin (e + 2) → Finset (Fin (e + 2))) :
    polyR actL actR B = polyP (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B) +
      (if (actL 0 && actR (Fin.last (e + 1))) = true then MvPolynomial.X 0 - 1 else 0) *
        polyQ (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B) := by
  have hbij : polyR actL actR B =
      ∑ τ : Equiv.Perm (Fin (e + 1)),
        MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm 0 τ) *
          MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm 0 τ) := by
    rw [polyR]
    symm
    refine Finset.sum_bij (fun τ _ ↦ consPerm 0 τ) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj ((consPerm_bijective (e + 1)).1 h)).2)
      (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨⟨v₀, τ⟩, rfl⟩ := (consPerm_bijective (e + 1)).2 σ
    have hv0 : v₀ = 0 := by simpa using (Finset.mem_filter.mp hσ).2
    subst hv0
    exact ⟨τ, Finset.mem_univ _, rfl⟩
  rw [hbij, polyP, polyQ, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  obtain ⟨h12, h21⟩ := counts_consPerm 0 actL actR B τ
  have hne : (0 : Fin (e + 2)) ≠ Fin.last (e + 1) := Fin.last_pos.ne
  simp only [hne, false_and, and_false, ↓reduceIte, add_zero] at h21
  rw [h12, h21]
  cases ha : actL 0 && actR (Fin.last (e + 1)) <;>
    by_cases hτ : τ 0 = Fin.last e <;>
    simp [hτ, pow_add]
  ring

private lemma polyQ_rec {e : ℕ} (actL actR : Fin (e + 2) → Bool)
    (B : Fin (e + 2) → Finset (Fin (e + 2))) :
    polyQ actL actR B =
      polyP (peelActL (Fin.last (e + 1)) actL B) (peelActR (Fin.last (e + 1)) actR)
          (peelB (Fin.last (e + 1)) B) +
        (if (actL 0 && actR (Fin.last (e + 1))) = true then MvPolynomial.X 1 - 1 else 0) *
          polyR (peelActL (Fin.last (e + 1)) actL B) (peelActR (Fin.last (e + 1)) actR)
            (peelB (Fin.last (e + 1)) B) := by
  have hbij : polyQ actL actR B =
      ∑ τ : Equiv.Perm (Fin (e + 1)),
        MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm (Fin.last (e + 1)) τ) *
          MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm (Fin.last (e + 1)) τ) := by
    rw [polyQ]
    symm
    refine Finset.sum_bij (fun τ _ ↦ consPerm (Fin.last (e + 1)) τ) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj ((consPerm_bijective (e + 1)).1 h)).2)
      (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨⟨v₀, τ⟩, rfl⟩ := (consPerm_bijective (e + 1)).2 σ
    have hv0 : v₀ = Fin.last (e + 1) := by simpa using (Finset.mem_filter.mp hσ).2
    subst hv0
    exact ⟨τ, Finset.mem_univ _, rfl⟩
  rw [hbij, polyP, polyR, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  obtain ⟨h12, h21⟩ := counts_consPerm (Fin.last (e + 1)) actL actR B τ
  have hne : (Fin.last (e + 1) : Fin (e + 2)) ≠ 0 := Fin.last_pos.ne'
  simp only [hne, false_and, and_false, ↓reduceIte, add_zero] at h12
  rw [h12, h21]
  cases ha : actL 0 && actR (Fin.last (e + 1)) <;>
    by_cases hτ : τ 0 = 0 <;>
    simp [hτ, pow_add]
  ring

private lemma polyP_decomp {e : ℕ} (actL actR : Fin (e + 2) → Bool)
    (B : Fin (e + 2) → Finset (Fin (e + 2))) :
    polyP actL actR B = polyR actL actR B + polyQ actL actR B +
      ∑ v₀ ∈ Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)),
        polyP (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) := by
  have hbij : polyP actL actR B =
      ∑ v₀ : Fin (e + 2), ∑ τ : Equiv.Perm (Fin (e + 1)),
        MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm v₀ τ) *
          MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm v₀ τ) := by
    rw [polyP, ← Finset.sum_product']
    symm
    exact Finset.sum_bij (fun p _ ↦ consPerm p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ (consPerm_bijective (e + 1)).1 h)
      (fun σ _ ↦ ⟨_, Finset.mem_univ _, ((consPerm_bijective (e + 1)).2 σ).choose_spec⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  have h0L : (0 : Fin (e + 2)) ≠ Fin.last (e + 1) := Fin.last_pos.ne
  have hsplit : (Finset.univ : Finset (Fin (e + 2))) =
      insert 0 (insert (Fin.last (e + 1))
        (Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)))) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert (by simp [h0L]), Finset.sum_insert (by simp)]
  have hR : (∑ τ : Equiv.Perm (Fin (e + 1)),
      MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm 0 τ) *
        MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm 0 τ)) = polyR actL actR B := by
    rw [polyR]
    refine Finset.sum_bij (fun τ _ ↦ consPerm 0 τ) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj ((consPerm_bijective (e + 1)).1 h)).2)
      (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨⟨v₀, τ⟩, rfl⟩ := (consPerm_bijective (e + 1)).2 σ
    have hv0 : v₀ = 0 := by simpa using (Finset.mem_filter.mp hσ).2
    subst hv0; exact ⟨τ, Finset.mem_univ _, rfl⟩
  have hQ : (∑ τ : Equiv.Perm (Fin (e + 1)),
      MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm (Fin.last (e + 1)) τ) *
        MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm (Fin.last (e + 1)) τ)) =
      polyQ actL actR B := by
    rw [polyQ]
    refine Finset.sum_bij (fun τ _ ↦ consPerm (Fin.last (e + 1)) τ) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj ((consPerm_bijective (e + 1)).1 h)).2)
      (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨⟨v₀, τ⟩, rfl⟩ := (consPerm_bijective (e + 1)).2 σ
    have hv0 : v₀ = Fin.last (e + 1) := by simpa using (Finset.mem_filter.mp hσ).2
    subst hv0; exact ⟨τ, Finset.mem_univ _, rfl⟩
  have hmid : ∑ v₀ ∈ Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)),
      (∑ τ : Equiv.Perm (Fin (e + 1)),
        MvPolynomial.X 0 ^ adj12Count actL actR B (consPerm v₀ τ) *
          MvPolynomial.X 1 ^ adj21Count actL actR B (consPerm v₀ τ)) =
      ∑ v₀ ∈ Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)),
        polyP (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) := by
    refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
    rw [Finset.mem_filter] at hv₀
    rw [polyP]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    obtain ⟨h12, h21⟩ := counts_consPerm v₀ actL actR B τ
    simp only [hv₀.2.1, hv₀.2.2, false_and, and_false, ↓reduceIte, add_zero] at h12 h21
    rw [h12, h21]
  rw [hR, hQ, hmid, add_assoc]

private lemma peel_zero_last_comm {f : ℕ} (actL actR : Fin (f + 3) → Bool)
    {B : Fin (f + 3) → Finset (Fin (f + 3))} (hB : ∀ c, ∀ y ∈ B c, y < c) :
    peelActL (Fin.last (f + 1)) (peelActL 0 actL B) (peelB 0 B) =
        peelActL 0 (peelActL (Fin.last (f + 2)) actL B) (peelB (Fin.last (f + 2)) B) ∧
      peelActR (Fin.last (f + 1)) (peelActR 0 actR) =
        peelActR 0 (peelActR (Fin.last (f + 2)) actR) ∧
      peelB (Fin.last (f + 1)) (peelB 0 B) = peelB 0 (peelB (Fin.last (f + 2)) B) := by
  have hnot_last : ∀ y : Fin (f + 3), Fin.last (f + 2) ∉ B y := fun y hm ↦
    not_lt_of_ge (Fin.le_last y) (hB y _ hm)
  have hemb : ∀ c : Fin (f + 1),
      (0 : Fin (f + 3)).succAbove ((Fin.last (f + 1)).succAbove c) =
        (Fin.last (f + 2)).succAbove ((0 : Fin (f + 2)).succAbove c) := fun c ↦ by
    ext; simp [Fin.succAbove_last]
  refine ⟨funext fun c ↦ ?_, funext fun c ↦ ?_, funext fun c ↦ ?_⟩
  · simp only [peelActL, peelB, Finset.mem_filter, Finset.mem_univ, true_and, hemb]
    have hL1 : (0 : Fin (f + 3)).succAbove (Fin.last (f + 1)) = Fin.last (f + 2) := by ext; simp
    have hL2 : (Fin.last (f + 2)).succAbove (0 : Fin (f + 2)) = 0 := by ext; simp
    rw [hL1, hL2]
    have hnl := hnot_last ((Fin.last (f + 2)).succAbove ((0 : Fin (f + 2)).succAbove c))
    simp only [hnl, not_false_eq_true, decide_true, Bool.and_true]
  · simp only [peelActR, hemb]
  · ext y
    simp only [peelB, Finset.mem_filter, Finset.mem_univ, true_and, hemb]

private lemma polyP_one (actL actR : Fin 1 → Bool) (B : Fin 1 → Finset (Fin 1)) :
    polyP actL actR B = 1 ∧ polyQ actL actR B = 1 ∧ polyR actL actR B = 1 := by
  have hc0 : ∀ σ : Equiv.Perm (Fin 1),
      adj12Count actL actR B σ = 0 ∧ adj21Count actL actR B σ = 0 := by
    intro σ
    refine ⟨?_, ?_⟩
    · rw [adj12Count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, ha⟩ _ ⟨⟨h, _⟩, _⟩; omega
    · rw [adj21Count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, ha⟩ _ ⟨⟨h, _⟩, _⟩; omega
  have hfilt : ∀ v : Fin 1,
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) ↦ σ 0 = v) = Finset.univ := by
    intro v; ext σ; simp [Fin.eq_zero (σ 0), Fin.eq_zero v]
  refine ⟨?_, ?_, ?_⟩
  · simp [polyP, (hc0 _).1, (hc0 _).2]
  · simp [polyQ, hfilt, (hc0 _).1, (hc0 _).2]
  · simp [polyR, hfilt, (hc0 _).1, (hc0 _).2]

private lemma swapXY_polyP (m : ℕ) :
    ∀ (actL actR : Fin m → Bool) (B : Fin m → Finset (Fin m)),
      (∀ c, ∀ y ∈ B c, y < c) → swapXY (polyP actL actR B) = polyP actL actR B := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro actL actR B hB
    match m with
    | 0 =>
      have hc0 : ∀ σ : Equiv.Perm (Fin 0),
          adj12Count actL actR B σ = 0 ∧ adj21Count actL actR B σ = 0 :=
        fun σ ↦ ⟨by simp [adj12Count_def], by simp [adj21Count_def]⟩
      simp [polyP, (hc0 _).1, (hc0 _).2]
    | 1 => rw [(polyP_one actL actR B).1, map_one]
    | e + 2 =>
      rw [polyP_decomp actL actR B]
      have hmid_symm :
          swapXY (∑ v₀ ∈ Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)),
            polyP (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B)) =
          ∑ v₀ ∈ Finset.univ.filter (fun v : Fin (e + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (e + 1)),
            polyP (peelActL v₀ actL B) (peelActR v₀ actR) (peelB v₀ B) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun v₀ _ ↦
          ih (e + 1) (by omega) _ _ _ (peelB_lt v₀ hB)
      suffices hRQ :
          swapXY (polyR actL actR B + polyQ actL actR B) =
            polyR actL actR B + polyQ actL actR B by
        rw [map_add, hRQ, hmid_symm]
      rw [polyR_rec, polyQ_rec]
      have hP0 := ih (e + 1) (by omega)
        (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B) (peelB_lt 0 hB)
      have hPL := ih (e + 1) (by omega)
        (peelActL (Fin.last (e + 1)) actL B) (peelActR (Fin.last (e + 1)) actR)
        (peelB (Fin.last (e + 1)) B) (peelB_lt (Fin.last (e + 1)) hB)
      cases ha0 : actL 0 && actR (Fin.last (e + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
        rw [map_add, hP0, hPL]
      · simp only [eq_self, ↓reduceIte]
        match e with
        | 0 =>
          rw [(polyP_one _ _ _).2.1, (polyP_one _ _ _).2.2]
          simp only [map_add, map_mul, map_sub, map_one, swapXY_X0, swapXY_X1, hP0, hPL]
          ring
        | f + 1 =>
          have ha0' : actL 0 = true ∧ actR (Fin.last (f + 2)) = true := by
            simpa [Bool.and_eq_true] using ha0
          rcases ha0' with ⟨hactL0, hactR_last⟩
          obtain ⟨hactL_comm, hactR_comm, hB_comm⟩ := peel_zero_last_comm actL actR hB
          let actL'' :=
            peelActL 0 (peelActL (Fin.last (f + 2)) actL B) (peelB (Fin.last (f + 2)) B)
          let actR'' := peelActR 0 (peelActR (Fin.last (f + 2)) actR)
          let B'' := peelB 0 (peelB (Fin.last (f + 2)) B)
          have hB'' : ∀ c, ∀ y ∈ B'' c, y < c :=
            peelB_lt 0 (peelB_lt (Fin.last (f + 2)) hB)
          have hR0_last : peelActR 0 actR (Fin.last (f + 1)) = true := by
            have hL1 : (0 : Fin (f + 3)).succAbove (Fin.last (f + 1)) = Fin.last (f + 2) := by
              ext; simp
            simp only [peelActR, hL1, hactR_last]
          have hLL_zero : peelActL (Fin.last (f + 2)) actL B 0 = true := by
            have hnot : Fin.last (f + 2) ∉ B 0 :=
              fun hm ↦ not_lt_of_ge (Fin.le_last _) (hB 0 _ hm)
            have hL2 : (Fin.last (f + 2)).succAbove (0 : Fin (f + 2)) = 0 := by ext; simp
            simp only [peelActL, hL2, hactL0, hnot, not_false_eq_true, decide_true, Bool.and_self]
          have hQ0 : polyQ (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B) =
              polyP actL'' actR'' B'' +
                (if peelActL 0 actL B 0 = true then MvPolynomial.X 1 - 1 else 0) *
                  polyR actL'' actR'' B'' := by
            rw [polyQ_rec, hR0_last, Bool.and_true, hactL_comm, hactR_comm, hB_comm]
          have hRL : polyR (peelActL (Fin.last (f + 2)) actL B)
              (peelActR (Fin.last (f + 2)) actR) (peelB (Fin.last (f + 2)) B) =
              polyP actL'' actR'' B'' +
                (if peelActR (Fin.last (f + 2)) actR (Fin.last (f + 1)) = true
                  then MvPolynomial.X 0 - 1 else 0) * polyQ actL'' actR'' B'' := by
            rw [polyR_rec, hLL_zero, Bool.true_and]
          have hP'' := ih (f + 1) (by omega) actL'' actR'' B'' hB''
          rw [hRL, hQ0]
          rcases f with _ | g
          · rw [(polyP_one actL'' actR'' B'').2.1, (polyP_one actL'' actR'' B'').2.2]
            cases peelActL 0 actL B 0 <;>
              cases peelActR (Fin.last 2) actR (Fin.last 1) <;>
              simp only [Bool.false_eq_true, eq_self, ↓reduceIte, map_add, map_mul, map_sub,
                map_one, map_zero, swapXY_X0, swapXY_X1, hP0, hPL, hP''] <;>
              ring
          · cases ha1 : peelActL 0 actL B 0 <;>
              cases hb1 : peelActR (Fin.last (g + 3)) actR (Fin.last (g + 2))
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
              set P0 := polyP (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B)
              set PL := polyP (peelActL (Fin.last (g + 3)) actL B)
                (peelActR (Fin.last (g + 3)) actR) (peelB (Fin.last (g + 3)) B)
              have halg :
                  P0 + (MvPolynomial.X 0 - 1) * polyP actL'' actR'' B'' +
                    (PL + (MvPolynomial.X 1 - 1) * polyP actL'' actR'' B'') =
                  P0 + PL + (MvPolynomial.X 0 + MvPolynomial.X 1 - 2) *
                    polyP actL'' actR'' B'' := by
                ring
              rw [halg]
              simp only [map_add, map_mul, map_sub, map_ofNat, swapXY_X0, swapXY_X1,
                hP0, hPL, hP'']
              ring
            · simp only [Bool.false_eq_true, eq_self, ↓reduceIte, zero_mul, add_zero]
              have hQ''_symm : swapXY (polyQ actL'' actR'' B'') = polyQ actL'' actR'' B'' := by
                have ha''0 : actL'' 0 = false := by
                  have hnot : Fin.last (g + 3) ∉ B 1 :=
                    fun hm ↦ not_lt_of_ge (Fin.le_last _) (hB 1 _ hm)
                  have h1 : (Fin.last (g + 3)).succAbove ((0 : Fin (g + 3)).succAbove 0) = 1 := by
                    ext; simp [Fin.succAbove_last]
                  have h2 : (Fin.last (g + 3)).succAbove 0 = 0 := by ext; simp
                  have h3 : (0 : Fin (g + 4)).succAbove 0 = 1 := by ext; simp
                  have heq0 : actL'' 0 = peelActL 0 actL B 0 := by
                    simp only [actL'', peelActL, peelB, Finset.mem_filter, Finset.mem_univ,
                      true_and, h1, h2, h3, hnot, not_false_eq_true, decide_true, Bool.and_true]
                  rw [heq0, ha1]
                rw [polyQ_rec, ha''0, Bool.false_and]
                simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
                exact ih (g + 1) (by omega) _ _ _ (peelB_lt _ hB'')
              set P0 := polyP (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B)
              set PL := polyP (peelActL (Fin.last (g + 3)) actL B)
                (peelActR (Fin.last (g + 3)) actR) (peelB (Fin.last (g + 3)) B)
              have halg :
                  P0 + (MvPolynomial.X 0 - 1) * polyP actL'' actR'' B'' +
                    (PL + (MvPolynomial.X 1 - 1) * (polyP actL'' actR'' B'' +
                      (MvPolynomial.X 0 - 1) * polyQ actL'' actR'' B'')) =
                  P0 + PL + (MvPolynomial.X 0 + MvPolynomial.X 1 - 2) * polyP actL'' actR'' B'' +
                    (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) * polyQ actL'' actR'' B'' := by
                ring
              rw [halg]
              simp only [map_add, map_mul, map_sub, map_ofNat, map_one, swapXY_X0, swapXY_X1,
                hP0, hPL, hP'', hQ''_symm]
              ring
            · simp only [Bool.false_eq_true, eq_self, ↓reduceIte, zero_mul, add_zero]
              have hR''_symm : swapXY (polyR actL'' actR'' B'') = polyR actL'' actR'' B'' := by
                have hb'' : actR'' (Fin.last (g + 1)) = false := by
                  have h0s : (0 : Fin (g + 3)).succAbove (Fin.last (g + 1)) = Fin.last (g + 2) := by
                    ext; simp
                  have heqR : actR'' (Fin.last (g + 1)) =
                      peelActR (Fin.last (g + 3)) actR (Fin.last (g + 2)) := by
                    simp only [actR'', peelActR, h0s]
                  rw [heqR, hb1]
                rw [polyR_rec, hb'', Bool.and_false]
                simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
                exact ih (g + 1) (by omega) _ _ _ (peelB_lt _ hB'')
              set P0 := polyP (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B)
              set PL := polyP (peelActL (Fin.last (g + 3)) actL B)
                (peelActR (Fin.last (g + 3)) actR) (peelB (Fin.last (g + 3)) B)
              have halg :
                  P0 + (MvPolynomial.X 0 - 1) * (polyP actL'' actR'' B'' +
                      (MvPolynomial.X 1 - 1) * polyR actL'' actR'' B'') +
                    (PL + (MvPolynomial.X 1 - 1) * polyP actL'' actR'' B'') =
                  P0 + PL + (MvPolynomial.X 0 + MvPolynomial.X 1 - 2) * polyP actL'' actR'' B'' +
                    (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) * polyR actL'' actR'' B'' := by
                ring
              rw [halg]
              simp only [map_add, map_mul, map_sub, map_ofNat, map_one, swapXY_X0, swapXY_X1,
                hP0, hPL, hP'', hR''_symm]
              ring
            · simp only [eq_self, ↓reduceIte]
              have hQR'' : swapXY (polyR actL'' actR'' B'' + polyQ actL'' actR'' B'') =
                  polyR actL'' actR'' B'' + polyQ actL'' actR'' B'' := by
                have htot := ih (g + 2) (by omega) actL'' actR'' B'' hB''
                have hdec := polyP_decomp actL'' actR'' B''
                have hm'' : swapXY (∑ v₀ ∈ Finset.univ.filter
                    (fun v : Fin (g + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (g + 1)),
                    polyP (peelActL v₀ actL'' B'') (peelActR v₀ actR'') (peelB v₀ B'')) =
                    ∑ v₀ ∈ Finset.univ.filter
                    (fun v : Fin (g + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (g + 1)),
                    polyP (peelActL v₀ actL'' B'') (peelActR v₀ actR'') (peelB v₀ B'') := by
                  rw [map_sum]
                  exact Finset.sum_congr rfl fun v₀ _ ↦
                    ih (g + 1) (by omega) _ _ _ (peelB_lt v₀ hB'')
                have hlin : polyR actL'' actR'' B'' + polyQ actL'' actR'' B'' =
                    polyP actL'' actR'' B'' -
                      ∑ v₀ ∈ Finset.univ.filter
                        (fun v : Fin (g + 2) ↦ v ≠ 0 ∧ v ≠ Fin.last (g + 1)),
                        polyP (peelActL v₀ actL'' B'') (peelActR v₀ actR'') (peelB v₀ B'') := by
                  rw [hdec]; ring
                rw [hlin, map_sub, htot, hm'']
              set P0 := polyP (peelActL 0 actL B) (peelActR 0 actR) (peelB 0 B)
              set PL := polyP (peelActL (Fin.last (g + 3)) actL B)
                (peelActR (Fin.last (g + 3)) actR) (peelB (Fin.last (g + 3)) B)
              have halg :
                  P0 + (MvPolynomial.X 0 - 1) * (polyP actL'' actR'' B'' +
                      (MvPolynomial.X 1 - 1) * polyR actL'' actR'' B'') +
                    (PL + (MvPolynomial.X 1 - 1) * (polyP actL'' actR'' B'' +
                      (MvPolynomial.X 0 - 1) * polyQ actL'' actR'' B'')) =
                  P0 + PL + (MvPolynomial.X 0 + MvPolynomial.X 1 - 2) * polyP actL'' actR'' B'' +
                    (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) *
                      (polyR actL'' actR'' B'' + polyQ actL'' actR'' B'') := by ring
              rw [halg]
              simp only [map_add, map_mul, map_sub, map_ofNat, map_one, swapXY_X0, swapXY_X1,
                hP0, hPL, hP'', hQR'']
              ring

private lemma coeff_X0_pow_mul_X1_pow (a b k ℓ : ℕ) :
    (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℤ).coeff
        (Finsupp.single 0 k + Finsupp.single 1 ℓ) =
      if a = k ∧ b = ℓ then 1 else 0 := by
  have hm : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hm, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 k + Finsupp.single 1 ℓ ↔ a = k ∧ b = ℓ := by
    refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  simp [hiff]

/-- Joint equidistribution of `(adj12Count actL actR B, adj21Count actL actR B)` on
`Equiv.Perm (Fin m)` whenever every forbidden set `B c` lies strictly below `c`. -/
theorem adjCounts_symm {m : ℕ} (actL actR : Fin m → Bool) {B : Fin m → Finset (Fin m)}
    (hB : ∀ c, ∀ y ∈ B c, y < c) (k ℓ : ℕ) :
    #{σ : Equiv.Perm (Fin m) |
        adj12Count actL actR B σ = k ∧ adj21Count actL actR B σ = ℓ} =
      #{σ : Equiv.Perm (Fin m) |
        adj12Count actL actR B σ = ℓ ∧ adj21Count actL actR B σ = k} := by
  have hsym := swapXY_polyP m actL actR B hB
  have hswap : swapXY (polyP actL actR B) =
      ∑ σ : Equiv.Perm (Fin m),
        MvPolynomial.X 0 ^ adj21Count actL actR B σ *
          MvPolynomial.X 1 ^ adj12Count actL actR B σ := by
    simp only [polyP, map_sum, map_mul, map_pow, swapXY_X0, swapXY_X1]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hswap] at hsym
  have hc := congrArg
    (fun P : MvPolynomial (Fin 2) ℤ ↦ P.coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ)) hsym
  simp only [polyP, MvPolynomial.coeff_sum, coeff_X0_pow_mul_X1_pow] at hc
  have hlhs : (∑ x : Equiv.Perm (Fin m),
      if adj21Count actL actR B x = k ∧ adj12Count actL actR B x = ℓ then (1 : ℤ) else 0) =
      (#{σ : Equiv.Perm (Fin m) |
        adj12Count actL actR B σ = ℓ ∧ adj21Count actL actR B σ = k} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h1 : adj21Count actL actR B σ = k <;>
      by_cases h2 : adj12Count actL actR B σ = ℓ <;> simp [h1, h2]
  have hrhs : (∑ x : Equiv.Perm (Fin m),
      if adj12Count actL actR B x = k ∧ adj21Count actL actR B x = ℓ then (1 : ℤ) else 0) =
      (#{σ : Equiv.Perm (Fin m) |
        adj12Count actL actR B σ = k ∧ adj21Count actL actR B σ = ℓ} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp
  rw [hlhs, hrhs] at hc
  exact Int.ofNat.inj hc.symm

end Papers.arxiv_2506_23148
