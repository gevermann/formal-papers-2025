module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Congruences
   on posets, relatively pseudocomplemented and Boolean posets", arXiv:2503.17433,
   https://arxiv.org/abs/2503.17433v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17433.BooleanPoset
public import Papers.arxiv_2503_17433.Defs
public import Papers.arxiv_2503_17433.PosetCongruence

/-!
# Congruences and Kernel Obstructions on `PosetTen`

This module formalizes Example 5.2 (Figures 4–5) and the `PosetTen` kernel obstructions of
Lemma 5.4 from Ivan Chajda and Helmut Länger, *"Congruences on posets, relatively
pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), proved under standard Lean axioms.

## Main declarations

- **Ten-element Boolean poset `PosetTen` (Example 5.2, Figures 4–5)**: `PosetTen.delta`,
  `PosetTen.theta1` through `PosetTen.theta4`, `PosetTen.nabla`,
  `PosetTen.booleanPosetCon_eq_cases`, `PosetTen.theta_hasse_relations`,
  `PosetTen.theta1_inf_theta2`, and `PosetTen.not_ker_eq_Ici`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

namespace PosetTen

/-- Predicate asserting that `x` and `y` both belong to the closed interval `[l, u]`. -/
def sameIcc (x y l u : PosetTen) : Prop :=
  l ≤ x ∧ x ≤ u ∧ l ≤ y ∧ y ≤ u

private instance instDecidableSameIcc (x y l u : PosetTen) : Decidable (sameIcc x y l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Executable list of maximal lower bounds of `x` and `y` in `PosetTen`. -/
def maxLList (x y : PosetTen) : List PosetTen :=
  [zero, a, b, c, d, d', c', b', a', one].filter fun m ↦
    decide (m ≤ x ∧ m ≤ y ∧ ∀ z : PosetTen, z ≤ x → z ≤ y → m ≤ z → z = m)

/-- Membership in `maxLList x y` coincides with membership in `maxLowerBounds x y`. -/
theorem mem_maxLList_iff (x y m : PosetTen) :
    m ∈ maxLList x y ↔ m ∈ maxLowerBounds x y := by
  simp only [maxLList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_maxLowerBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

/-- Executable list of minimal upper bounds of `x` and `y` in `PosetTen`. -/
def minUList (x y : PosetTen) : List PosetTen :=
  [zero, a, b, c, d, d', c', b', a', one].filter fun m ↦
    decide (x ≤ m ∧ y ≤ m ∧ ∀ z : PosetTen, x ≤ z → y ≤ z → z ≤ m → z = m)

/-- Membership in `minUList x y` coincides with membership in `minUpperBounds x y`. -/
theorem mem_minUList_iff (x y m : PosetTen) :
    m ∈ minUList x y ↔ m ∈ minUpperBounds x y := by
  simp only [minUList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_minUpperBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

private lemma exists_maxL_iff (x y : PosetTen) (P : PosetTen → Prop) [DecidablePred P] :
    (∃ u ∈ maxLowerBounds x y, P u) ↔ ((maxLList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_maxLList_iff, decide_eq_true_eq]

private lemma exists_minU_iff (x y : PosetTen) (P : PosetTen → Prop) [DecidablePred P] :
    (∃ u ∈ minUpperBounds x y, P u) ↔ ((minUList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_minUList_iff, decide_eq_true_eq]

/-- Constructor for a two-interval congruence on the Boolean poset `PosetTen`. -/
def mkBooleanPosetConOfTwoIcc (l₁ u₁ l₂ u₂ : PosetTen)
    (h_part : ∀ x : PosetTen, (l₁ ≤ x ∧ x ≤ u₁) ↔ ¬ (l₂ ≤ x ∧ x ≤ u₂))
    (h_maxL : ∀ a₁ b₁ a₂ b₂ : PosetTen,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ maxLowerBounds a₁ a₂, ∃ v ∈ maxLowerBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂)
    (h_minU : ∀ a₁ b₁ a₂ b₂ : PosetTen,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ minUpperBounds a₁ a₂, ∃ v ∈ minUpperBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂)
    (h_compl : ∀ x y : PosetTen,
      (sameIcc x y l₁ u₁ ∨ sameIcc x y l₂ u₂) →
      (sameIcc xᶜ yᶜ l₁ u₁ ∨ sameIcc xᶜ yᶜ l₂ u₂)) :
    BooleanPosetCon PosetTen where
  r x y := sameIcc x y l₁ u₁ ∨ sameIcc x y l₂ u₂
  iseqv :=
    { refl := fun x ↦ by
        by_cases h : l₁ ≤ x ∧ x ≤ u₁
        · exact Or.inl ⟨h.1, h.2, h.1, h.2⟩
        · have h' : l₂ ≤ x ∧ x ≤ u₂ := Classical.byContradiction fun hn ↦ h ((h_part x).mpr hn)
          exact Or.inr ⟨h'.1, h'.2, h'.1, h'.2⟩
      symm := fun {x y} h ↦ by
        rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h3, h4, h1, h2⟩
        · exact Or.inr ⟨h3, h4, h1, h2⟩
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with ⟨hx1, hx2, hy1, hy2⟩ | ⟨hx1, hx2, hy1, hy2⟩
        · rcases h₂ with ⟨_, _, hz1, hz2⟩ | ⟨hy1', hy2', _, _⟩
          · exact Or.inl ⟨hx1, hx2, hz1, hz2⟩
          · exact False.elim ((h_part y).mp ⟨hy1, hy2⟩ ⟨hy1', hy2'⟩)
        · rcases h₂ with ⟨hy1', hy2', _, _⟩ | ⟨_, _, hz1, hz2⟩
          · exact False.elim ((h_part y).mp ⟨hy1', hy2'⟩ ⟨hy1, hy2⟩)
          · exact Or.inr ⟨hx1, hx2, hz1, hz2⟩ }
  maxL h₁ h₂ := h_maxL _ _ _ _ h₁ h₂
  minU h₁ h₂ := h_minU _ _ _ _ h₁ h₂
  compl h := h_compl _ _ h

/-- The diagonal congruence `Δ` on `PosetTen`. -/
def delta : BooleanPosetCon PosetTen where
  toPosetCon := PosetCon.diag
    (fun x y ↦ by
      have h : (maxLList x y).isEmpty = false := by cases x <;> cases y <;> decide
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
      exact ⟨u, (mem_maxLList_iff x y u).mp hu⟩)
    (fun x y ↦ by
      have h : (minUList x y).isEmpty = false := by cases x <;> cases y <;> decide
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
      exact ⟨u, (mem_minUList_iff x y u).mp hu⟩)
  compl := by
    rintro x y rfl
    rfl

/-- Evaluation of `PosetTen.delta`. -/
@[simp]
theorem delta_apply (x y : PosetTen) : delta x y ↔ x = y :=
  Iff.rfl

/-- Congruence `Θ₁ := [0, a']² ∪ [a, 1]²` on `PosetTen`. -/
def theta1 : BooleanPosetCon PosetTen :=
  mkBooleanPosetConOfTwoIcc zero a' a one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTen.theta1`. -/
@[simp]
theorem theta1_apply (x y : PosetTen) :
    theta1 x y ↔ sameIcc x y zero a' ∨ sameIcc x y a one :=
  Iff.rfl

/-- Congruence `Θ₂ := [0, b']² ∪ [b, 1]²` on `PosetTen`. -/
def theta2 : BooleanPosetCon PosetTen :=
  mkBooleanPosetConOfTwoIcc zero b' b one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTen.theta2`. -/
@[simp]
theorem theta2_apply (x y : PosetTen) :
    theta2 x y ↔ sameIcc x y zero b' ∨ sameIcc x y b one :=
  Iff.rfl

/-- Congruence `Θ₃ := [0, c']² ∪ [c, 1]²` on `PosetTen`. -/
def theta3 : BooleanPosetCon PosetTen :=
  mkBooleanPosetConOfTwoIcc zero c' c one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTen.theta3`. -/
@[simp]
theorem theta3_apply (x y : PosetTen) :
    theta3 x y ↔ sameIcc x y zero c' ∨ sameIcc x y c one :=
  Iff.rfl

/-- Congruence `Θ₄ := [0, d']² ∪ [d, 1]²` on `PosetTen`. -/
def theta4 : BooleanPosetCon PosetTen :=
  mkBooleanPosetConOfTwoIcc zero d' d one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTen.theta4`. -/
@[simp]
theorem theta4_apply (x y : PosetTen) :
    theta4 x y ↔ sameIcc x y zero d' ∨ sameIcc x y d one :=
  Iff.rfl

/-- The universal congruence `∇` on `PosetTen`. -/
def nabla : BooleanPosetCon PosetTen where
  toPosetCon := PosetCon.univ
    (fun x y ↦ by
      have h : (maxLList x y).isEmpty = false := by cases x <;> cases y <;> decide
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
      exact ⟨u, (mem_maxLList_iff x y u).mp hu⟩)
    (fun x y ↦ by
      have h : (minUList x y).isEmpty = false := by cases x <;> cases y <;> decide
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp h)
      exact ⟨u, (mem_minUList_iff x y u).mp hu⟩)
  compl _ := trivial

/-- Evaluation of `PosetTen.nabla`. -/
@[simp]
theorem nabla_apply (x y : PosetTen) : nabla x y ↔ True :=
  Iff.rfl

private instance instDecidableDelta (x y : PosetTen) : Decidable (delta x y) :=
  inferInstanceAs (Decidable (x = y))

private instance instDecidableTheta1 (x y : PosetTen) : Decidable (theta1 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta2 (x y : PosetTen) : Decidable (theta2 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta3 (x y : PosetTen) : Decidable (theta3 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta4 (x y : PosetTen) : Decidable (theta4 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma booleanPosetCon_ext_of_le (Θ Φ : BooleanPosetCon PosetTen)
    (h : ∀ x y : PosetTen, x ≤ y → (Θ x y ↔ Φ x y)) : Θ = Φ :=
  BooleanPosetCon.ext (PosetCon.ext_iff.mp ((Θ.toPosetCon.eq_iff_eq_of_le Φ.toPosetCon).mpr h))

private lemma zero_le_of_zero_rel {Θ : BooleanPosetCon PosetTen} {x y : PosetTen}
    (hxy : x ≤ y) (h0y : Θ zero y) : Θ zero x :=
  (Θ.toPosetCon.ordConnected_eqClass zero).out (Θ.toPosetCon.refl zero) h0y ⟨bot_le, hxy⟩

private lemma eq_nabla_of_zero_one (Θ : BooleanPosetCon PosetTen) (h : Θ zero one) : Θ = nabla := by
  apply booleanPosetCon_ext_of_le
  intro x y _
  simp only [nabla_apply, iff_true]
  exact Θ.toPosetCon.trans (Θ.toPosetCon.symm (zero_le_of_zero_rel le_top h))
    (zero_le_of_zero_rel le_top h)

private lemma eq_delta_of_not_atoms (Θ : BooleanPosetCon PosetTen)
    (ha : ¬ Θ zero a) (hb : ¬ Θ zero b) (hc : ¬ Θ zero c) (hd : ¬ Θ zero d) :
    Θ = delta := by
  have h0_not : ∀ y : PosetTen, y ≠ zero → ¬ Θ zero y := by
    intro y hy h0y
    cases y with
    | zero => exact hy rfl
    | a => exact ha h0y
    | b => exact hb h0y
    | c => exact hc h0y
    | d => exact hd h0y
    | d' => exact ha (zero_le_of_zero_rel (by decide : a ≤ d') h0y)
    | c' => exact ha (zero_le_of_zero_rel (by decide : a ≤ c') h0y)
    | b' => exact ha (zero_le_of_zero_rel (by decide : a ≤ b') h0y)
    | a' => exact hb (zero_le_of_zero_rel (by decide : b ≤ a') h0y)
    | one => exact ha (zero_le_of_zero_rel (by decide : a ≤ one) h0y)
  have h1_not : ∀ x : PosetTen, x ≠ one → ¬ Θ x one := by
    intro x hx hx1
    have h0 := Θ.toPosetCon.symm (Θ.compl hx1)
    rw [show (one : PosetTen)ᶜ = zero from rfl] at h0
    exact h0_not xᶜ (by cases x <;> first | exact False.elim (hx rfl) | decide) h0
  have h_ac : ∀ (z : PosetTen) {x y : PosetTen},
      z ≤ y → maxLowerBounds x z = {zero} → ¬ Θ zero z → ¬ Θ x y := by
    intro z x y hzy hxz h0z hxy
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hxy (Θ.toPosetCon.refl z)
    rw [hxz, Set.mem_singleton_iff] at hu
    rw [maxLowerBounds_eq_singleton_of_ge hzy, Set.mem_singleton_iff] at hv
    rw [hu, hv] at huv
    exact h0z huv
  apply booleanPosetCon_ext_of_le
  intro x y hxy
  cases x <;> cases y <;> simp only [delta_apply]
  all_goals first
    | exact iff_true_intro (Θ.toPosetCon.refl _)
    | exact False.elim (by revert hxy; decide)
    | exact ⟨fun h ↦ False.elim (h0_not _ (by decide) h), fun h ↦ by cases h⟩
    | exact ⟨fun h ↦ False.elim (h1_not _ (by decide) h), fun h ↦ by cases h⟩
    | refine ⟨fun h ↦ False.elim (h_ac a (by decide) ?_ ha h), fun h ↦ by cases h⟩
      ext w; simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]; revert w; decide
    | refine ⟨fun h ↦ False.elim (h_ac b (by decide) ?_ hb h), fun h ↦ by cases h⟩
      ext w; simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]; revert w; decide
    | refine ⟨fun h ↦ False.elim (h_ac c (by decide) ?_ hc h), fun h ↦ by cases h⟩
      ext w; simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]; revert w; decide

private lemma eq_twoIcc_of_zero_compl (Θ : BooleanPosetCon PosetTen) (u : PosetTen)
    (hu_atom : u = a ∨ u = b ∨ u = c ∨ u = d)
    (hnu : ¬ Θ zero u) (h0u' : Θ zero uᶜ) :
    ∀ x y : PosetTen, x ≤ y → (Θ x y ↔ sameIcc x y zero uᶜ ∨ sameIcc x y u one) := by
  have hu1 : Θ u one := by
    have h := Θ.compl h0u'
    have h1 : (zero : PosetTen)ᶜ = one := rfl
    have h2 : uᶜᶜ = u := by rcases hu_atom with rfl | rfl | rfl | rfl <;> rfl
    rw [h1, h2] at h
    exact Θ.toPosetCon.symm h
  intro x y hxy
  constructor
  · intro hΘxy
    by_cases h1 : sameIcc x y zero uᶜ
    · exact Or.inl h1
    by_cases h2 : sameIcc x y u one
    · exact Or.inr h2
    have hxu' : x ≤ uᶜ ∧ u ≤ y := by
      rcases hu_atom with rfl | rfl | rfl | rfl <;>
        cases x <;> cases y <;> revert hxy h1 h2 <;> decide
    have h0x : Θ zero x :=
      (Θ.toPosetCon.ordConnected_eqClass zero).out (Θ.toPosetCon.refl zero) h0u' ⟨bot_le, hxu'.1⟩
    have h1y : Θ one y :=
      (Θ.toPosetCon.ordConnected_eqClass one).out (Θ.toPosetCon.symm hu1)
        (Θ.toPosetCon.refl one) ⟨hxu'.2, le_top⟩
    have hyu : Θ y u := Θ.toPosetCon.trans (Θ.toPosetCon.symm h1y) (Θ.toPosetCon.symm hu1)
    exact False.elim (hnu (Θ.toPosetCon.trans (Θ.toPosetCon.trans h0x hΘxy) hyu))
  · rintro (⟨_, _, _, hyu'⟩ | ⟨hxu, _, _, _⟩)
    · exact Θ.toPosetCon.trans
        (Θ.toPosetCon.symm (zero_le_of_zero_rel (hxy.trans hyu') h0u'))
        (zero_le_of_zero_rel hyu' h0u')
    · have h1x : Θ one x :=
        (Θ.toPosetCon.ordConnected_eqClass one).out (Θ.toPosetCon.symm hu1)
          (Θ.toPosetCon.refl one) ⟨hxu, le_top⟩
      have h1y : Θ one y :=
        (Θ.toPosetCon.ordConnected_eqClass one).out (Θ.toPosetCon.symm hu1)
          (Θ.toPosetCon.refl one) ⟨hxu.trans hxy, le_top⟩
      exact Θ.toPosetCon.trans (Θ.toPosetCon.symm h1x) h1y

/-- Every congruence on the Boolean poset `PosetTen` equals one of `Δ, Θ₁, Θ₂, Θ₃, Θ₄, ∇`
(Example 5.2). -/
theorem booleanPosetCon_eq_cases (Θ : BooleanPosetCon PosetTen) :
    Θ = delta ∨ Θ = theta1 ∨ Θ = theta2 ∨ Θ = theta3 ∨ Θ = theta4 ∨ Θ = nabla := by
  have h_imp : ∀ {x y z w : PosetTen},
      (x = a ∨ x = b ∨ x = c ∨ x = d) →
      (y = a ∨ y = b ∨ y = c ∨ y = d) →
      (z = a ∨ z = b ∨ z = c ∨ z = d) →
      (w = a ∨ w = b ∨ w = c ∨ w = d) →
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ¬ Θ zero x → Θ zero y → Θ zero xᶜ := by
    intro x y z w hx hy hz hw hxy hxz hxw hyz hyw hzw hnx h0y
    have hy1 : Θ one yᶜ := Θ.compl h0y
    have hmax : maxLowerBounds yᶜ xᶜ = {z, w} := by
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) | exact False.elim (hxw rfl)
        | exact False.elim (hyz rfl) | exact False.elim (hyw rfl) | exact False.elim (hzw rfl)
        | (ext t; simp only [mem_maxLowerBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff];
           revert t; decide)
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hy1 (Θ.toPosetCon.refl xᶜ)
    change u ∈ maxLowerBounds ⊤ xᶜ at hu
    rw [maxLowerBounds_eq_singleton_of_ge le_top, Set.mem_singleton_iff] at hu
    rw [hmax, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rw [hu] at huv
    have h0zw : Θ zero z ∨ Θ zero w := by
      rcases hv with hv_eq | hv_eq
      · rw [hv_eq] at huv
        have hwx' : w ≤ xᶜ := by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hxw rfl) | decide
        have hzw0 : maxLowerBounds z w = {zero} := by
          rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hzw rfl) |
              (ext t; simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]; revert t; decide)
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Θ.maxL huv (Θ.toPosetCon.refl w)
        rw [maxLowerBounds_eq_singleton_of_ge hwx', Set.mem_singleton_iff] at hu₁
        rw [hzw0, Set.mem_singleton_iff] at hv₁
        rw [hu₁, hv₁] at huv₁
        exact Or.inr (Θ.toPosetCon.symm huv₁)
      · rw [hv_eq] at huv
        have hzx' : z ≤ xᶜ := by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hxz rfl) | decide
        have hwz0 : maxLowerBounds w z = {zero} := by
          rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hzw rfl) |
              (ext t; simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]; revert t; decide)
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Θ.maxL huv (Θ.toPosetCon.refl z)
        rw [maxLowerBounds_eq_singleton_of_ge hzx', Set.mem_singleton_iff] at hu₁
        rw [hwz0, Set.mem_singleton_iff] at hv₁
        rw [hu₁, hv₁] at huv₁
        exact Or.inl (Θ.toPosetCon.symm huv₁)
    have hmin_z : Θ zero z → minUpperBounds y z = {xᶜ, wᶜ} := by
      intro _
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) | exact False.elim (hxw rfl)
        | exact False.elim (hyz rfl) | exact False.elim (hyw rfl) | exact False.elim (hzw rfl)
        | (ext q; simp only [mem_minUpperBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff];
           revert q; decide)
    have hmin_w : Θ zero w → minUpperBounds y w = {xᶜ, zᶜ} := by
      intro _
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first
        | exact False.elim (hxy rfl) | exact False.elim (hxz rfl) | exact False.elim (hxw rfl)
        | exact False.elim (hyz rfl) | exact False.elim (hyw rfl) | exact False.elim (hzw rfl)
        | (ext q; simp only [mem_minUpperBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff];
           revert q; decide)
    rcases h0zw with h0z | h0w
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU h0y h0z
      rw [minUpperBounds_self, Set.mem_singleton_iff] at hu₂
      rw [hmin_z h0z, Set.mem_insert_iff, Set.mem_singleton_iff] at hv₂
      rw [hu₂] at huv₂
      rcases hv₂ with rfl | rfl
      · exact huv₂
      · have hxw' : x ≤ wᶜ := by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hxw rfl) | decide
        exact False.elim (hnx (zero_le_of_zero_rel hxw' huv₂))
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU h0y h0w
      rw [minUpperBounds_self, Set.mem_singleton_iff] at hu₂
      rw [hmin_w h0w, Set.mem_insert_iff, Set.mem_singleton_iff] at hv₂
      rw [hu₂] at huv₂
      rcases hv₂ with rfl | rfl
      · exact huv₂
      · have hxz' : x ≤ zᶜ := by
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
            first | exact False.elim (hxz rfl) | decide
        exact False.elim (hnx (zero_le_of_zero_rel hxz' huv₂))
  by_cases ha : Θ zero a
  · by_cases hb : Θ zero b
    · by_cases hc : Θ zero c
      · by_cases hd : Θ zero d
        · right; right; right; right; right
          have ha1 : Θ a' one := Θ.toPosetCon.symm (Θ.compl ha)
          have hb1 : Θ b' one := Θ.toPosetCon.symm (Θ.compl hb)
          have ha'b' : Θ a' b' := Θ.toPosetCon.trans ha1 (Θ.toPosetCon.symm hb1)
          obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL ha'b' (Θ.toPosetCon.refl a')
          rw [maxLowerBounds_self, Set.mem_singleton_iff] at hu
          have hmax : maxLowerBounds a' b' = {c, d} := by
            ext t; simp only [mem_maxLowerBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            revert t; decide
          rw [maxLowerBounds_comm, hmax, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rw [hu] at huv
          have h0a' : Θ zero a' := by
            rcases hv with rfl | rfl
            · exact Θ.toPosetCon.trans hc (Θ.toPosetCon.symm huv)
            · exact Θ.toPosetCon.trans hd (Θ.toPosetCon.symm huv)
          exact eq_nabla_of_zero_one Θ (Θ.toPosetCon.trans h0a' ha1)
        · right; right; right; right; left
          have h0d' := h_imp (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd ha
          exact booleanPosetCon_ext_of_le Θ theta4
            (eq_twoIcc_of_zero_compl Θ d (Or.inr (Or.inr (Or.inr rfl))) hd h0d')
      · right; right; right; left
        have h0c' := h_imp (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc ha
        exact booleanPosetCon_ext_of_le Θ theta3
          (eq_twoIcc_of_zero_compl Θ c (Or.inr (Or.inr (Or.inl rfl))) hc h0c')
    · right; right; left
      have h0b' := h_imp (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb ha
      exact booleanPosetCon_ext_of_le Θ theta2
        (eq_twoIcc_of_zero_compl Θ b (Or.inr (Or.inl rfl)) hb h0b')
  · by_cases hb : Θ zero b
    · right; left
      have h0a' := h_imp (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      exact booleanPosetCon_ext_of_le Θ theta1
        (eq_twoIcc_of_zero_compl Θ a (Or.inl rfl) ha h0a')
    · by_cases hc : Θ zero c
      · right; left
        have h0a' := h_imp (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hc
        exact booleanPosetCon_ext_of_le Θ theta1
          (eq_twoIcc_of_zero_compl Θ a (Or.inl rfl) ha h0a')
      · by_cases hd : Θ zero d
        · right; left
          have h0a' := h_imp (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha hd
          exact booleanPosetCon_ext_of_le Θ theta1
            (eq_twoIcc_of_zero_compl Θ a (Or.inl rfl) ha h0a')
        · exact Or.inl (eq_delta_of_not_atoms Θ ha hb hc hd)

/-- Figure 5 Hasse diagram order relations among the congruences on `PosetTen`. -/
theorem theta_hasse_relations :
    (delta < theta1 ∧ delta < theta2 ∧ delta < theta3 ∧ delta < theta4) ∧
    (theta1 < nabla ∧ theta2 < nabla ∧ theta3 < nabla ∧ theta4 < nabla) ∧
    (¬ (theta1 ≤ theta2) ∧ ¬ (theta2 ≤ theta1) ∧ ¬ (theta1 ≤ theta3) ∧ ¬ (theta3 ≤ theta1) ∧
     ¬ (theta1 ≤ theta4) ∧ ¬ (theta4 ≤ theta1) ∧ ¬ (theta2 ≤ theta3) ∧ ¬ (theta3 ≤ theta2) ∧
     ¬ (theta2 ≤ theta4) ∧ ¬ (theta4 ≤ theta2) ∧ ¬ (theta3 ≤ theta4) ∧ ¬ (theta4 ≤ theta3)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨fun x y h ↦ by simp only [delta_apply] at h; subst h; exact theta1.toPosetCon.refl x,
      fun h ↦ absurd (h (by decide : theta1 zero b)) (by decide)⟩
  · exact ⟨fun x y h ↦ by simp only [delta_apply] at h; subst h; exact theta2.toPosetCon.refl x,
      fun h ↦ absurd (h (by decide : theta2 zero a)) (by decide)⟩
  · exact ⟨fun x y h ↦ by simp only [delta_apply] at h; subst h; exact theta3.toPosetCon.refl x,
      fun h ↦ absurd (h (by decide : theta3 zero a)) (by decide)⟩
  · exact ⟨fun x y h ↦ by simp only [delta_apply] at h; subst h; exact theta4.toPosetCon.refl x,
      fun h ↦ absurd (h (by decide : theta4 zero a)) (by decide)⟩
  · exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero a)) (by decide)⟩
  · exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero b)) (by decide)⟩
  · exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero c)) (by decide)⟩
  · exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero d)) (by decide)⟩
  · exact fun h ↦ absurd (h (by decide : theta1 zero b)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta2 zero a)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta1 zero c)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta3 zero a)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta1 zero d)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta4 zero a)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta2 zero c)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta3 zero b)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta2 zero d)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta4 zero b)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta3 zero d)) (by decide)
  · exact fun h ↦ absurd (h (by decide : theta4 zero c)) (by decide)

/-- In `(Con P, ⊆)` for `PosetTen`, `Θ₁ ∧ Θ₂ = Δ`, whereas the set-theoretic intersection
`Θ₁ ∩ Θ₂` equals `{0, c, d}² ∪ [a, b']² ∪ [b, a']² ∪ {c', d', 1}² ≠ Δ` (Example 5.2). -/
theorem theta1_inf_theta2 :
    IsGLB ({theta1, theta2} : Set (BooleanPosetCon PosetTen)) delta ∧
    ({p : PosetTen × PosetTen | theta1 p.1 p.2 ∧ theta2 p.1 p.2} =
      ({zero, c, d} : Set PosetTen) ×ˢ ({zero, c, d} : Set PosetTen) ∪
      Set.Icc a b' ×ˢ Set.Icc a b' ∪
      Set.Icc b a' ×ˢ Set.Icc b a' ∪
      ({c', d', one} : Set PosetTen) ×ˢ ({c', d', one} : Set PosetTen)) ∧
    ({p : PosetTen × PosetTen | theta1 p.1 p.2 ∧ theta2 p.1 p.2} ≠
      {p : PosetTen × PosetTen | delta p.1 p.2}) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro Ψ hΨ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΨ
    rcases hΨ with rfl | rfl
    · exact theta_hasse_relations.1.1.le
    · exact theta_hasse_relations.1.2.1.le
  · intro Ψ hΨ
    have h1 : Ψ ≤ theta1 := hΨ (Set.mem_insert theta1 {theta2})
    have h2 : Ψ ≤ theta2 := hΨ (Set.mem_insert_of_mem theta1 rfl)
    rcases booleanPosetCon_eq_cases Ψ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact False.elim (absurd (h2 (by decide : theta1 zero b)) (by decide))
    · exact False.elim (absurd (h1 (by decide : theta2 zero a)) (by decide))
    · exact False.elim (absurd (h1 (by decide : theta3 zero a)) (by decide))
    · exact False.elim (absurd (h1 (by decide : theta4 zero a)) (by decide))
    · exact False.elim (absurd (h1 (by trivial : nabla zero a)) (by decide))
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_Icc, theta1_apply, theta2_apply, sameIcc]
    revert x y
    decide
  · intro h_eq
    have hcd : (c, d) ∈ {p : PosetTen × PosetTen | theta1 p.1 p.2 ∧ theta2 p.1 p.2} := by
      simp only [Set.mem_ofPred_eq, theta1_apply, theta2_apply, sameIcc]
      decide
    rw [h_eq] at hcd
    simp only [Set.mem_ofPred_eq, delta_apply] at hcd
    cases hcd

/-- On `PosetTen`, `Max L(a', b') = {c, d}`. -/
theorem maxLowerBounds_a'_b' : maxLowerBounds a' b' = {c, d} := by
  ext x
  simp only [mem_maxLowerBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- On `PosetTen`, `d' ∈ U(c) \ [a', 1]`. -/
theorem d'_mem_upperBounds_c_sdiff_Ici_a' : d' ∈ upperBounds {c} \ Set.Ici a' := by
  simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_Ici]
  decide

/-- On `PosetTen`, `b' ∨ d' = 1`. -/
theorem isLUB_b'_d'_one : IsLUB {b', d'} one := by
  simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
  revert z hz1 hz2
  decide

/-- On `PosetTen`, `c' ∈ U(d) \ [a', 1]`. -/
theorem c'_mem_upperBounds_d_sdiff_Ici_a' : c' ∈ upperBounds {d} \ Set.Ici a' := by
  simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_Ici]
  decide

/-- On `PosetTen`, `b' ∨ c' = 1`. -/
theorem isLUB_b'_c'_one : IsLUB {b', c'} one := by
  simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
  revert z hz1 hz2
  decide

/-- None of the principal filters `[a', 1]`, `[b', 1]`, `[c', 1]`, or `[d', 1]` is the kernel of
a congruence on `PosetTen` (Lemma 5.4). -/
theorem not_ker_eq_Ici :
    (¬ ∃ Θ : BooleanPosetCon PosetTen, Θ.ker = Set.Ici a') ∧
    (¬ ∃ Θ : BooleanPosetCon PosetTen, Θ.ker = Set.Ici b') ∧
    (¬ ∃ Θ : BooleanPosetCon PosetTen, Θ.ker = Set.Ici c') ∧
    (¬ ∃ Θ : BooleanPosetCon PosetTen, Θ.ker = Set.Ici d') := by
  have h_lub : ∀ {x y : PosetTen}, x ≤ one → y ≤ one →
      (∀ z : PosetTen, x ≤ z → y ≤ z → one ≤ z) → IsLUB {x, y} one := by
    intro x y hx hy h
    simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hx, hy⟩, fun z ⟨hz1, hz2⟩ ↦ h z hz1 hz2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds
    refine ⟨b', fun x hx ↦ ?_⟩
    rw [maxLowerBounds_a'_b', Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨d', d'_mem_upperBounds_c_sdiff_Ici_a', isLUB_b'_d'_one⟩
    · exact ⟨c', c'_mem_upperBounds_d_sdiff_Ici_a', isLUB_b'_c'_one⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds
    refine ⟨a', fun x hx ↦ ?_⟩
    have hmax : maxLowerBounds b' a' = {c, d} := by
      rw [maxLowerBounds_comm]; exact maxLowerBounds_a'_b'
    rw [hmax, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨d',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩
    · exact ⟨c',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds
    refine ⟨d', fun x hx ↦ ?_⟩
    have hmax : maxLowerBounds c' d' = {a, b} := by
      ext t; simp only [mem_maxLowerBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert t; decide
    rw [hmax, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨b',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩
    · exact ⟨a',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds
    refine ⟨c', fun x hx ↦ ?_⟩
    have hmax : maxLowerBounds d' c' = {a, b} := by
      ext t; simp only [mem_maxLowerBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert t; decide
    rw [hmax, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨b',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩
    · exact ⟨a',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        h_lub (by decide) (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)⟩

end PosetTen

end Papers.arxiv_2503_17433
