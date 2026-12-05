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

public import Papers.arxiv_2503_17433.PosetCongruence

/-!
# Congruences on the Six-Element Non-Lattice Poset `PosetSix`

This module formalizes Example 3.4 and Figure 2 of Ivan Chajda and Helmut Länger, *"Congruences on
posets, relatively pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), analyzing the
congruence lattice `(Con P, ⊆)` of the six-element bounded non-lattice poset `PosetSix`.

## Main declarations

- `PosetSix.boundCompatibleRel`, `PosetSix.not_posetCon_of_compatible_bounds`: an equivalence
  relation compatible with the lower- and upper-cone operators `L` and `U` that fails to be
  compatible with `Max L`.
- `PosetSix.theta1` through `PosetSix.theta8`, `PosetSix.delta`, `PosetSix.nabla`: all ten
  congruences on `PosetSix`.
- `PosetSix.posetCon_eq_cases`: complete classification showing `Con PosetSix` has exactly ten
  elements (`Δ`, `Θ₁`–`Θ₈`, `∇`).
- `PosetSix.theta_le_relations`: Hasse diagram order relations among the ten congruences (Figure 2).
- `PosetSix.theta5_theta8_greatest_lower_bound`: proof that `Θ₅ ∧ Θ₈ = Δ` in `(Con P, ⊆)` even
  though `Θ₅ ∩ Θ₈ = Δ ∪ {c, d, 1}² ≠ Δ`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

namespace PosetSix

/-- Equivalence relation `R = Δ ∪ {(a, b), (b, a)}` on `PosetSix`, which is compatible with `L`
and `U` but not a poset congruence. -/
def boundCompatibleRel (x y : PosetSix) : Prop :=
  x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- `boundCompatibleRel` is an equivalence relation on `PosetSix`. -/
theorem boundCompatibleRel_iseqv : Equivalence boundCompatibleRel where
  refl _ := Or.inl rfl
  symm := by
    intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  trans := by
    intro x y z h₁ h₂
    rcases h₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h
      · exact Or.inl rfl
    · rcases h₂ with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · cases h

/-- Compatibility with `L` and `U` does not imply compatibility with `Max L` and `Min U`. -/
theorem not_posetCon_of_compatible_bounds :
    ∃ S : Setoid PosetSix,
      IsCompatibleBinOp S (fun x y ↦ lowerBounds {x, y}) ∧
      IsCompatibleBinOp S (fun x y ↦ upperBounds {x, y}) ∧
      ¬ IsCompatibleBinOp S maxLowerBounds := by
  refine ⟨⟨boundCompatibleRel, boundCompatibleRel_iseqv⟩, ?_, ?_, ?_⟩
  · intro a₁ b₁ a₂ b₂ _ _
    refine ⟨zero, ?_, zero, ?_, Or.inl rfl⟩
    · intro x hx
      rcases hx with rfl | rfl <;> exact bot_le
    · intro x hx
      rcases hx with rfl | rfl <;> exact bot_le
  · intro a₁ b₁ a₂ b₂ _ _
    refine ⟨one, ?_, one, ?_, Or.inl rfl⟩
    · intro x hx
      rcases hx with rfl | rfl <;> exact le_top
    · intro x hx
      rcases hx with rfl | rfl <;> exact le_top
  · intro hmax
    have h₁ : boundCompatibleRel a a := Or.inl rfl
    have h₂ : boundCompatibleRel a b := Or.inr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨u, hu, v, hv, huv⟩ := hmax a a a b h₁ h₂
    have hu' : u = a := by
      have : ∀ x : PosetSix, x ∈ maxLowerBounds a a → x = a := by
        intro x
        simp only [mem_maxLowerBounds_iff]
        revert x; decide
      exact this u hu
    have hv' : v = zero := by
      have : ∀ x : PosetSix, x ∈ maxLowerBounds a b → x = zero := by
        intro x
        simp only [mem_maxLowerBounds_iff]
        revert x; decide
      exact this v hv
    subst hu' hv'
    simp only [boundCompatibleRel] at huv
    revert huv
    decide

/-- Predicate asserting that `x` and `y` both belong to the closed interval `[l, u]`. -/
def sameIcc (x y l u : PosetSix) : Prop :=
  l ≤ x ∧ x ≤ u ∧ l ≤ y ∧ y ≤ u

private instance instDecidableSameIcc (x y l u : PosetSix) : Decidable (sameIcc x y l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Constructor for a two-interval poset congruence on `PosetSix`. -/
def mkPosetConOfTwoIcc (l₁ u₁ l₂ u₂ : PosetSix)
    (h_part : ∀ x : PosetSix,
      (l₁ ≤ x ∧ x ≤ u₁) ↔ ¬ (l₂ ≤ x ∧ x ≤ u₂))
    (h_maxL : ∀ a₁ b₁ a₂ b₂ : PosetSix,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ maxLowerBounds a₁ a₂, ∃ v ∈ maxLowerBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂)
    (h_minU : ∀ a₁ b₁ a₂ b₂ : PosetSix,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂) →
      ∃ u ∈ minUpperBounds a₁ a₂, ∃ v ∈ minUpperBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂) :
    PosetCon PosetSix where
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

/-- Constructor for a three-interval poset congruence on `PosetSix`. -/
def mkPosetConOfThreeIcc (l₁ u₁ l₂ u₂ l₃ u₃ : PosetSix)
    (h_part : ∀ x : PosetSix,
      ((l₁ ≤ x ∧ x ≤ u₁) ∧ ¬ (l₂ ≤ x ∧ x ≤ u₂) ∧ ¬ (l₃ ≤ x ∧ x ≤ u₃)) ∨
      (¬ (l₁ ≤ x ∧ x ≤ u₁) ∧ (l₂ ≤ x ∧ x ≤ u₂) ∧ ¬ (l₃ ≤ x ∧ x ≤ u₃)) ∨
      (¬ (l₁ ≤ x ∧ x ≤ u₁) ∧ ¬ (l₂ ≤ x ∧ x ≤ u₂) ∧ (l₃ ≤ x ∧ x ≤ u₃)))
    (h_maxL : ∀ a₁ b₁ a₂ b₂ : PosetSix,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂ ∨ sameIcc a₁ b₁ l₃ u₃) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂ ∨ sameIcc a₂ b₂ l₃ u₃) →
      ∃ u ∈ maxLowerBounds a₁ a₂, ∃ v ∈ maxLowerBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂ ∨ sameIcc u v l₃ u₃)
    (h_minU : ∀ a₁ b₁ a₂ b₂ : PosetSix,
      (sameIcc a₁ b₁ l₁ u₁ ∨ sameIcc a₁ b₁ l₂ u₂ ∨ sameIcc a₁ b₁ l₃ u₃) →
      (sameIcc a₂ b₂ l₁ u₁ ∨ sameIcc a₂ b₂ l₂ u₂ ∨ sameIcc a₂ b₂ l₃ u₃) →
      ∃ u ∈ minUpperBounds a₁ a₂, ∃ v ∈ minUpperBounds b₁ b₂,
        sameIcc u v l₁ u₁ ∨ sameIcc u v l₂ u₂ ∨ sameIcc u v l₃ u₃) :
    PosetCon PosetSix where
  r x y := sameIcc x y l₁ u₁ ∨ sameIcc x y l₂ u₂ ∨ sameIcc x y l₃ u₃
  iseqv :=
    { refl := fun x ↦ by
        rcases h_part x with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
        · exact Or.inl ⟨h.1, h.2, h.1, h.2⟩
        · exact Or.inr (Or.inl ⟨h.1, h.2, h.1, h.2⟩)
        · exact Or.inr (Or.inr ⟨h.1, h.2, h.1, h.2⟩)
      symm := fun {x y} h ↦ by
        rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h3, h4, h1, h2⟩
        · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h3, h4, h1, h2⟩)
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h_part y with ⟨_, hny2, hny3⟩ | ⟨hny1, _, hny3⟩ | ⟨hny1, hny2, _⟩
        · rcases h₁ with ⟨hx1, hx2, _, _⟩ | ⟨_, _, hy21, hy22⟩ | ⟨_, _, hy31, hy32⟩
          · rcases h₂ with ⟨_, _, hz1, hz2⟩ | ⟨hy21, hy22, _⟩ | ⟨hy31, hy32, _⟩
            · exact Or.inl ⟨hx1, hx2, hz1, hz2⟩
            · exact False.elim (hny2 ⟨hy21, hy22⟩)
            · exact False.elim (hny3 ⟨hy31, hy32⟩)
          · exact False.elim (hny2 ⟨hy21, hy22⟩)
          · exact False.elim (hny3 ⟨hy31, hy32⟩)
        · rcases h₁ with ⟨_, _, hy11, hy12⟩ | ⟨hx1, hx2, _, _⟩ | ⟨_, _, hy31, hy32⟩
          · exact False.elim (hny1 ⟨hy11, hy12⟩)
          · rcases h₂ with ⟨hy11, hy12, _⟩ | ⟨_, _, hz1, hz2⟩ | ⟨hy31, hy32, _⟩
            · exact False.elim (hny1 ⟨hy11, hy12⟩)
            · exact Or.inr (Or.inl ⟨hx1, hx2, hz1, hz2⟩)
            · exact False.elim (hny3 ⟨hy31, hy32⟩)
          · exact False.elim (hny3 ⟨hy31, hy32⟩)
        · rcases h₁ with ⟨_, _, hy11, hy12⟩ | ⟨_, _, hy21, hy22⟩ | ⟨hx1, hx2, _, _⟩
          · exact False.elim (hny1 ⟨hy11, hy12⟩)
          · exact False.elim (hny2 ⟨hy21, hy22⟩)
          · rcases h₂ with ⟨hy11, hy12, _⟩ | ⟨hy21, hy22, _⟩ | ⟨_, _, hz1, hz2⟩
            · exact False.elim (hny1 ⟨hy11, hy12⟩)
            · exact False.elim (hny2 ⟨hy21, hy22⟩)
            · exact Or.inr (Or.inr ⟨hx1, hx2, hz1, hz2⟩) }
  maxL h₁ h₂ := h_maxL _ _ _ _ h₁ h₂
  minU h₁ h₂ := h_minU _ _ _ _ h₁ h₂

/-- Executable list of maximal lower bounds of `x` and `y` in `PosetSix`. -/
def maxLList (x y : PosetSix) : List PosetSix :=
  [zero, a, b, c, d, one].filter fun m ↦
    decide (m ≤ x ∧ m ≤ y ∧ ∀ z : PosetSix, z ≤ x → z ≤ y → m ≤ z → z = m)

/-- Membership in `maxLList x y` coincides with membership in `maxLowerBounds x y`. -/
theorem mem_maxLList_iff (x y m : PosetSix) :
    m ∈ maxLList x y ↔ m ∈ maxLowerBounds x y := by
  simp only [maxLList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_maxLowerBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

/-- Executable list of minimal upper bounds of `x` and `y` in `PosetSix`. -/
def minUList (x y : PosetSix) : List PosetSix :=
  [zero, a, b, c, d, one].filter fun m ↦
    decide (x ≤ m ∧ y ≤ m ∧ ∀ z : PosetSix, x ≤ z → y ≤ z → z ≤ m → z = m)

/-- Membership in `minUList x y` coincides with membership in `minUpperBounds x y`. -/
theorem mem_minUList_iff (x y m : PosetSix) :
    m ∈ minUList x y ↔ m ∈ minUpperBounds x y := by
  simp only [minUList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_minUpperBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

private lemma exists_maxL_iff (x y : PosetSix) (P : PosetSix → Prop) [DecidablePred P] :
    (∃ u ∈ maxLowerBounds x y, P u) ↔ ((maxLList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_maxLList_iff, decide_eq_true_eq]

private lemma exists_minU_iff (x y : PosetSix) (P : PosetSix → Prop) [DecidablePred P] :
    (∃ u ∈ minUpperBounds x y, P u) ↔ ((minUList x y).any fun u ↦ decide (P u)) = true := by
  simp only [List.any_eq_true, mem_minUList_iff, decide_eq_true_eq]

/-- Congruence `Θ₁ := [0, a]² ∪ [b, c]² ∪ [d, 1]²` on `PosetSix`. -/
def theta1 : PosetCon PosetSix :=
  mkPosetConOfThreeIcc zero a b c d one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta1`. -/
@[simp]
theorem theta1_apply (x y : PosetSix) :
    theta1 x y ↔ sameIcc x y zero a ∨ sameIcc x y b c ∨ sameIcc x y d one :=
  Iff.rfl

/-- Congruence `Θ₂ := [0, a]² ∪ [b, d]² ∪ [c, 1]²` on `PosetSix`. -/
def theta2 : PosetCon PosetSix :=
  mkPosetConOfThreeIcc zero a b d c one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta2`. -/
@[simp]
theorem theta2_apply (x y : PosetSix) :
    theta2 x y ↔ sameIcc x y zero a ∨ sameIcc x y b d ∨ sameIcc x y c one :=
  Iff.rfl

/-- Congruence `Θ₃ := [0, b]² ∪ [a, c]² ∪ [d, 1]²` on `PosetSix`. -/
def theta3 : PosetCon PosetSix :=
  mkPosetConOfThreeIcc zero b a c d one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta3`. -/
@[simp]
theorem theta3_apply (x y : PosetSix) :
    theta3 x y ↔ sameIcc x y zero b ∨ sameIcc x y a c ∨ sameIcc x y d one :=
  Iff.rfl

/-- Congruence `Θ₄ := [0, b]² ∪ [a, d]² ∪ [c, 1]²` on `PosetSix`. -/
def theta4 : PosetCon PosetSix :=
  mkPosetConOfThreeIcc zero b a d c one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta4`. -/
@[simp]
theorem theta4_apply (x y : PosetSix) :
    theta4 x y ↔ sameIcc x y zero b ∨ sameIcc x y a d ∨ sameIcc x y c one :=
  Iff.rfl

/-- Congruence `Θ₅ := [0, a]² ∪ [b, 1]²` on `PosetSix`. -/
def theta5 : PosetCon PosetSix :=
  mkPosetConOfTwoIcc zero a b one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta5`. -/
@[simp]
theorem theta5_apply (x y : PosetSix) :
    theta5 x y ↔ sameIcc x y zero a ∨ sameIcc x y b one :=
  Iff.rfl

/-- Congruence `Θ₆ := [0, c]² ∪ [d, 1]²` on `PosetSix`. -/
def theta6 : PosetCon PosetSix :=
  mkPosetConOfTwoIcc zero c d one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta6`. -/
@[simp]
theorem theta6_apply (x y : PosetSix) :
    theta6 x y ↔ sameIcc x y zero c ∨ sameIcc x y d one :=
  Iff.rfl

/-- Congruence `Θ₇ := [0, d]² ∪ [c, 1]²` on `PosetSix`. -/
def theta7 : PosetCon PosetSix :=
  mkPosetConOfTwoIcc zero d c one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta7`. -/
@[simp]
theorem theta7_apply (x y : PosetSix) :
    theta7 x y ↔ sameIcc x y zero d ∨ sameIcc x y c one :=
  Iff.rfl

/-- Congruence `Θ₈ := [0, b]² ∪ [a, 1]²` on `PosetSix`. -/
def theta8 : PosetCon PosetSix :=
  mkPosetConOfTwoIcc zero b a one (by decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_maxL_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      simp only [exists_minU_iff, sameIcc] at h₁ h₂ ⊢
      cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)

/-- Evaluation of `PosetSix.theta8`. -/
@[simp]
theorem theta8_apply (x y : PosetSix) :
    theta8 x y ↔ sameIcc x y zero b ∨ sameIcc x y a one :=
  Iff.rfl

/-- The diagonal congruence `Δ` on `PosetSix`. -/
def delta : PosetCon PosetSix :=
  PosetCon.diag
    (fun x y ↦ by
      cases x <;> cases y <;> first
        | exact ⟨zero, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨a, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨b, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨c, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨d, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨one, by simp only [mem_maxLowerBounds_iff]; decide⟩)
    (fun x y ↦ by
      cases x <;> cases y <;> first
        | exact ⟨zero, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨a, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨b, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨c, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨d, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨one, by simp only [mem_minUpperBounds_iff]; decide⟩)

/-- Evaluation of `PosetSix.delta`. -/
@[simp]
theorem delta_apply (x y : PosetSix) :
    delta x y ↔ x = y :=
  Iff.rfl

/-- The universal congruence `∇` on `PosetSix`. -/
def nabla : PosetCon PosetSix :=
  PosetCon.univ
    (fun x y ↦ by
      cases x <;> cases y <;> first
        | exact ⟨zero, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨a, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨b, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨c, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨d, by simp only [mem_maxLowerBounds_iff]; decide⟩
        | exact ⟨one, by simp only [mem_maxLowerBounds_iff]; decide⟩)
    (fun x y ↦ by
      cases x <;> cases y <;> first
        | exact ⟨zero, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨a, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨b, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨c, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨d, by simp only [mem_minUpperBounds_iff]; decide⟩
        | exact ⟨one, by simp only [mem_minUpperBounds_iff]; decide⟩)

/-- Evaluation of `PosetSix.nabla`. -/
@[simp]
theorem nabla_apply (x y : PosetSix) :
    nabla x y ↔ True :=
  Iff.rfl

private instance instDecidableTheta1 (x y : PosetSix) : Decidable (theta1 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private instance instDecidableTheta2 (x y : PosetSix) : Decidable (theta2 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private instance instDecidableTheta3 (x y : PosetSix) : Decidable (theta3 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private instance instDecidableTheta4 (x y : PosetSix) : Decidable (theta4 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private instance instDecidableTheta5 (x y : PosetSix) : Decidable (theta5 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta6 (x y : PosetSix) : Decidable (theta6 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta7 (x y : PosetSix) : Decidable (theta7 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableTheta8 (x y : PosetSix) : Decidable (theta8 x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance instDecidableDelta (x y : PosetSix) : Decidable (delta x y) :=
  inferInstanceAs (Decidable (x = y))

private instance instDecidableNabla (x y : PosetSix) : Decidable (nabla x y) :=
  inferInstanceAs (Decidable True)

private lemma posetCon_ext_six (Θ Φ : PosetCon PosetSix)
    (h0a : Θ zero a ↔ Φ zero a) (h0b : Θ zero b ↔ Φ zero b)
    (h0c : Θ zero c ↔ Φ zero c) (h0d : Θ zero d ↔ Φ zero d)
    (h01 : Θ zero one ↔ Φ zero one)
    (hac : Θ a c ↔ Φ a c) (had : Θ a d ↔ Φ a d) (ha1 : Θ a one ↔ Φ a one)
    (hbc : Θ b c ↔ Φ b c) (hbd : Θ b d ↔ Φ b d) (hb1 : Θ b one ↔ Φ b one)
    (hc1 : Θ c one ↔ Φ c one) (hd1 : Θ d one ↔ Φ d one) :
    Θ = Φ := by
  rw [Θ.eq_iff_eq_of_le Φ]
  intro x y hxy
  cases x <;> cases y
  all_goals first
    | exact ⟨fun _ ↦ Φ.refl _, fun _ ↦ Θ.refl _⟩
    | exact False.elim (by revert hxy; decide)
    | exact h0a | exact h0b | exact h0c | exact h0d | exact h01
    | exact hac | exact had | exact ha1
    | exact hbc | exact hbd | exact hb1
    | exact hc1 | exact hd1

private lemma eq_delta_of_not_pairs (Θ : PosetCon PosetSix)
    (h0a : ¬ Θ zero a) (h0b : ¬ Θ zero b) (hac : ¬ Θ a c) (had : ¬ Θ a d)
    (hbc : ¬ Θ b c) (hbd : ¬ Θ b d) (hc1 : ¬ Θ c one) (hd1 : ¬ Θ d one) :
    Θ = delta := by
  have h0c : ¬ Θ zero c := fun h ↦
    h0a ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h ⟨bot_le, by decide⟩)
  have h0d : ¬ Θ zero d := fun h ↦
    h0a ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h ⟨bot_le, by decide⟩)
  have ha1 : ¬ Θ a one := fun h ↦
    hc1 (Θ.symm (show c ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm h) (Θ.refl one) ⟨by decide, by decide⟩))
  have hb1 : ¬ Θ b one := fun h ↦
    hc1 (Θ.symm (show c ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm h) (Θ.refl one) ⟨by decide, by decide⟩))
  have h01 : ¬ Θ zero one := fun h ↦
    h0a ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h ⟨bot_le, le_top⟩)
  exact posetCon_ext_six Θ delta
    ⟨fun h ↦ absurd h h0a, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0b, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0c, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0d, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hac, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h had, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hbc, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hbd, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hc1, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hd1, fun h ↦ absurd h (by decide)⟩

private lemma maxL_aa (x : PosetSix) (hx : x ∈ maxLowerBounds a a) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_bb (x : PosetSix) (hx : x ∈ maxLowerBounds b b) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_cc (x : PosetSix) (hx : x ∈ maxLowerBounds c c) : x = c := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_dd (x : PosetSix) (hx : x ∈ maxLowerBounds d d) : x = d := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_1a (x : PosetSix) (hx : x ∈ maxLowerBounds one a) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_1b (x : PosetSix) (hx : x ∈ maxLowerBounds one b) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_1c (x : PosetSix) (hx : x ∈ maxLowerBounds one c) : x = c := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_1d (x : PosetSix) (hx : x ∈ maxLowerBounds one d) : x = d := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ab (x : PosetSix) (hx : x ∈ maxLowerBounds a b) : x = zero := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ba (x : PosetSix) (hx : x ∈ maxLowerBounds b a) : x = zero := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ac (x : PosetSix) (hx : x ∈ maxLowerBounds a c) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ad (x : PosetSix) (hx : x ∈ maxLowerBounds a d) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_bc (x : PosetSix) (hx : x ∈ maxLowerBounds b c) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_bd (x : PosetSix) (hx : x ∈ maxLowerBounds b d) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_ca (x : PosetSix) (hx : x ∈ maxLowerBounds c a) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_cb (x : PosetSix) (hx : x ∈ maxLowerBounds c b) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_da (x : PosetSix) (hx : x ∈ maxLowerBounds d a) : x = a := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_db (x : PosetSix) (hx : x ∈ maxLowerBounds d b) : x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_cd (x : PosetSix) (hx : x ∈ maxLowerBounds c d) : x = a ∨ x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma maxL_dc (x : PosetSix) (hx : x ∈ maxLowerBounds d c) : x = a ∨ x = b := by
  simp only [mem_maxLowerBounds_iff] at hx; revert x; decide

private lemma minU_aa (x : PosetSix) (hx : x ∈ minUpperBounds a a) : x = a := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_bb (x : PosetSix) (hx : x ∈ minUpperBounds b b) : x = b := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_cc (x : PosetSix) (hx : x ∈ minUpperBounds c c) : x = c := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_dd (x : PosetSix) (hx : x ∈ minUpperBounds d d) : x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_0a (x : PosetSix) (hx : x ∈ minUpperBounds zero a) : x = a := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_0b (x : PosetSix) (hx : x ∈ minUpperBounds zero b) : x = b := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_0c (x : PosetSix) (hx : x ∈ minUpperBounds zero c) : x = c := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_0d (x : PosetSix) (hx : x ∈ minUpperBounds zero d) : x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_ac (x : PosetSix) (hx : x ∈ minUpperBounds a c) : x = c := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_ad (x : PosetSix) (hx : x ∈ minUpperBounds a d) : x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_bc (x : PosetSix) (hx : x ∈ minUpperBounds b c) : x = c := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_bd (x : PosetSix) (hx : x ∈ minUpperBounds b d) : x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_ab (x : PosetSix) (hx : x ∈ minUpperBounds a b) : x = c ∨ x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_ba (x : PosetSix) (hx : x ∈ minUpperBounds b a) : x = c ∨ x = d := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_cd (x : PosetSix) (hx : x ∈ minUpperBounds c d) : x = one := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma minU_dc (x : PosetSix) (hx : x ∈ minUpperBounds d c) : x = one := by
  simp only [mem_minUpperBounds_iff] at hx; revert x; decide

private lemma eq_nabla_of_zero_one (Θ : PosetCon PosetSix) (h01 : Θ zero one) :
    Θ = nabla := by
  ext x y
  simp only [nabla_apply, iff_true]
  have hx : x ∈ Θ.eqClass zero :=
    (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h01 ⟨bot_le, le_top⟩
  have hy : y ∈ Θ.eqClass zero :=
    (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h01 ⟨bot_le, le_top⟩
  exact Θ.trans (Θ.symm hx) hy

private lemma eq_nabla_of_ab_and_cd (Θ : PosetCon PosetSix) (hab : Θ a b) (hcd : Θ c d) :
    Θ = nabla := by
  apply eq_nabla_of_zero_one
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hab (Θ.refl b)
  obtain rfl := maxL_ab u hu
  obtain rfl := maxL_bb v hv
  have h0a : Θ zero a := Θ.trans huv (Θ.symm hab)
  obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU hcd (Θ.refl c)
  obtain rfl := minU_cc u₂ hu₂
  obtain rfl := minU_dc v₂ hv₂
  have hc1 : Θ c one := huv₂
  obtain ⟨u₃, hu₃, v₃, hv₃, huv₃⟩ := Θ.minU hab (Θ.refl a)
  obtain rfl := minU_aa u₃ hu₃
  rcases minU_ba v₃ hv₃ with rfl | rfl
  · exact Θ.trans (Θ.trans h0a huv₃) hc1
  · have hd1 : Θ d one := Θ.trans (Θ.symm hcd) hc1
    exact Θ.trans (Θ.trans h0a huv₃) hd1

private lemma eq_theta6_of_ab_ac (Θ : PosetCon PosetSix) (hne : Θ ≠ nabla)
    (hab : Θ a b) (hac : Θ a c) :
    Θ = theta6 := by
  have h01 : ¬ Θ zero one := fun h ↦ hne (eq_nabla_of_zero_one Θ h)
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hab (Θ.refl b)
  obtain rfl := maxL_ab u hu
  obtain rfl := maxL_bb v hv
  have h0b : Θ zero b := huv
  have h0a : Θ zero a := Θ.trans h0b (Θ.symm hab)
  have h0c : Θ zero c := Θ.trans h0a hac
  have hbc : Θ b c := Θ.trans (Θ.symm hab) hac
  have hd1 : Θ d one := by
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU h0c (Θ.refl d)
    obtain rfl := minU_0d u₂ hu₂
    obtain rfl := minU_cd v₂ hv₂
    exact huv₂
  have hc1 : ¬ Θ c one := fun h ↦ h01 (Θ.trans h0c h)
  have h0d : ¬ Θ zero d := fun h ↦ h01 (Θ.trans h hd1)
  have had : ¬ Θ a d := fun h ↦ h0d (Θ.trans h0a h)
  have hbd : ¬ Θ b d := fun h ↦ h0d (Θ.trans h0b h)
  have ha1 : ¬ Θ a one := fun h ↦ hc1 (Θ.trans (Θ.symm hac) h)
  have hb1 : ¬ Θ b one := fun h ↦ hc1 (Θ.trans (Θ.symm hbc) h)
  exact posetCon_ext_six Θ theta6
    ⟨fun _ ↦ by decide, fun _ ↦ h0a⟩
    ⟨fun _ ↦ by decide, fun _ ↦ h0b⟩
    ⟨fun _ ↦ by decide, fun _ ↦ h0c⟩
    ⟨fun h ↦ absurd h h0d, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hac⟩
    ⟨fun h ↦ absurd h had, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
    ⟨fun h ↦ absurd h hbd, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hc1, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hd1⟩

private lemma eq_theta7_of_ab_ad (Θ : PosetCon PosetSix) (hne : Θ ≠ nabla)
    (hab : Θ a b) (had : Θ a d) :
    Θ = theta7 := by
  have h01 : ¬ Θ zero one := fun h ↦ hne (eq_nabla_of_zero_one Θ h)
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hab (Θ.refl b)
  obtain rfl := maxL_ab u hu
  obtain rfl := maxL_bb v hv
  have h0b : Θ zero b := huv
  have h0a : Θ zero a := Θ.trans h0b (Θ.symm hab)
  have h0d : Θ zero d := Θ.trans h0a had
  have hbd : Θ b d := Θ.trans (Θ.symm hab) had
  have hc1 : Θ c one := by
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU h0d (Θ.refl c)
    obtain rfl := minU_0c u₂ hu₂
    obtain rfl := minU_dc v₂ hv₂
    exact huv₂
  have hd1 : ¬ Θ d one := fun h ↦ h01 (Θ.trans h0d h)
  have h0c : ¬ Θ zero c := fun h ↦ h01 (Θ.trans h hc1)
  have hac : ¬ Θ a c := fun h ↦ h0c (Θ.trans h0a h)
  have hbc : ¬ Θ b c := fun h ↦ h0c (Θ.trans h0b h)
  have ha1 : ¬ Θ a one := fun h ↦ hd1 (Θ.trans (Θ.symm had) h)
  have hb1 : ¬ Θ b one := fun h ↦ hd1 (Θ.trans (Θ.symm hbd) h)
  exact posetCon_ext_six Θ theta7
    ⟨fun _ ↦ by decide, fun _ ↦ h0a⟩
    ⟨fun _ ↦ by decide, fun _ ↦ h0b⟩
    ⟨fun h ↦ absurd h h0c, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ h0d⟩
    ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hac, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ had⟩
    ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hbc, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hbd⟩
    ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hc1⟩
    ⟨fun h ↦ absurd h hd1, fun h ↦ absurd h (by decide)⟩

private lemma eq_theta8_of_cd_ca (Θ : PosetCon PosetSix) (hne : Θ ≠ nabla)
    (hcd : Θ c d) (hca : Θ c a) :
    Θ = theta8 := by
  have h01 : ¬ Θ zero one := fun h ↦ hne (eq_nabla_of_zero_one Θ h)
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.minU hcd (Θ.refl c)
  obtain rfl := minU_cc u hu
  obtain rfl := minU_dc v hv
  have hc1 : Θ c one := huv
  have hd1 : Θ d one := Θ.trans (Θ.symm hcd) hc1
  have hac : Θ a c := Θ.symm hca
  have ha1 : Θ a one := Θ.trans hac hc1
  have had : Θ a d := Θ.trans ha1 (Θ.symm hd1)
  have h0b : Θ zero b := by
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL ha1 (Θ.refl b)
    obtain rfl := maxL_ab u₂ hu₂
    obtain rfl := maxL_1b v₂ hv₂
    exact huv₂
  have h0a : ¬ Θ zero a := fun h ↦ h01 (Θ.trans h ha1)
  have hb1 : ¬ Θ b one := fun h ↦ h01 (Θ.trans h0b h)
  have h0c : ¬ Θ zero c := fun h ↦ h01 (Θ.trans h hc1)
  have h0d : ¬ Θ zero d := fun h ↦ h01 (Θ.trans h hd1)
  have hbc : ¬ Θ b c := fun h ↦ hb1 (Θ.trans h hc1)
  have hbd : ¬ Θ b d := fun h ↦ hb1 (Θ.trans h hd1)
  exact posetCon_ext_six Θ theta8
    ⟨fun h ↦ absurd h h0a, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ h0b⟩
    ⟨fun h ↦ absurd h h0c, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0d, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hac⟩
    ⟨fun _ ↦ by decide, fun _ ↦ had⟩
    ⟨fun _ ↦ by decide, fun _ ↦ ha1⟩
    ⟨fun h ↦ absurd h hbc, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hbd, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hc1⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hd1⟩

private lemma eq_theta5_of_cd_cb (Θ : PosetCon PosetSix) (hne : Θ ≠ nabla)
    (hcd : Θ c d) (hcb : Θ c b) :
    Θ = theta5 := by
  have h01 : ¬ Θ zero one := fun h ↦ hne (eq_nabla_of_zero_one Θ h)
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.minU hcd (Θ.refl c)
  obtain rfl := minU_cc u hu
  obtain rfl := minU_dc v hv
  have hc1 : Θ c one := huv
  have hd1 : Θ d one := Θ.trans (Θ.symm hcd) hc1
  have hbc : Θ b c := Θ.symm hcb
  have hb1 : Θ b one := Θ.trans hbc hc1
  have hbd : Θ b d := Θ.trans hb1 (Θ.symm hd1)
  have h0a : Θ zero a := by
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL hb1 (Θ.refl a)
    obtain rfl := maxL_ba u₂ hu₂
    obtain rfl := maxL_1a v₂ hv₂
    exact huv₂
  have h0b : ¬ Θ zero b := fun h ↦ h01 (Θ.trans h hb1)
  have ha1 : ¬ Θ a one := fun h ↦ h01 (Θ.trans h0a h)
  have h0c : ¬ Θ zero c := fun h ↦ h01 (Θ.trans h hc1)
  have h0d : ¬ Θ zero d := fun h ↦ h01 (Θ.trans h hd1)
  have hac : ¬ Θ a c := fun h ↦ ha1 (Θ.trans h hc1)
  have had : ¬ Θ a d := fun h ↦ ha1 (Θ.trans h hd1)
  exact posetCon_ext_six Θ theta5
    ⟨fun _ ↦ by decide, fun _ ↦ h0a⟩
    ⟨fun h ↦ absurd h h0b, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0c, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h0d, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h hac, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h had, fun h ↦ absurd h (by decide)⟩
    ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hbd⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hb1⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hc1⟩
    ⟨fun _ ↦ by decide, fun _ ↦ hd1⟩

/-- Complete classification of congruences on `PosetSix`: there are exactly ten congruences
(`Δ`, `Θ₁`–`Θ₈`, `∇`), of which eight are non-trivial. -/
theorem posetCon_eq_cases (Θ : PosetCon PosetSix) :
    Θ = delta ∨ Θ = theta1 ∨ Θ = theta2 ∨ Θ = theta3 ∨ Θ = theta4 ∨
    Θ = theta5 ∨ Θ = theta6 ∨ Θ = theta7 ∨ Θ = theta8 ∨ Θ = nabla := by
  by_cases hnabla : Θ = nabla
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hnabla))))))))
  by_cases hab : Θ a b
  · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU hab (Θ.refl a)
    obtain rfl := minU_aa u₂ hu₂
    rcases minU_ba v₂ hv₂ with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_theta6_of_ab_ac Θ hnabla hab huv₂)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_theta7_of_ab_ad Θ hnabla hab huv₂))))))))
  by_cases hcd : Θ c d
  · obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hcd (Θ.refl c)
    obtain rfl := maxL_cc u hu
    rcases maxL_dc v hv with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_theta8_of_cd_ca Θ hnabla hcd huv)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_theta5_of_cd_cb Θ hnabla hcd huv))))))
  have h01 : ¬ Θ zero one := fun h ↦ hnabla (eq_nabla_of_zero_one Θ h)
  have h0a_h0b : ¬ (Θ zero a ∧ Θ zero b) := fun ⟨h1, h2⟩ ↦ hab (Θ.trans (Θ.symm h1) h2)
  have hc1_hd1 : ¬ (Θ c one ∧ Θ d one) := fun ⟨h1, h2⟩ ↦ hcd (Θ.trans h1 (Θ.symm h2))
  have had_hbc : ¬ (Θ a d ∧ Θ b c) := by
    rintro ⟨had, hbc⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL had hbc
    obtain rfl := maxL_ab u hu
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU had hbc
    obtain rfl := minU_dc v₂ hv₂
    rcases maxL_dc v hv with rfl | rfl
    · have h0d : Θ zero d := Θ.trans huv had
      have h0b : Θ zero b := (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d
        ⟨bot_le, by decide⟩
      have h0c : Θ zero c := Θ.trans h0b hbc
      rcases minU_ab u₂ hu₂ with rfl | rfl
      · exact h01 (Θ.trans h0c huv₂)
      · exact h01 (Θ.trans h0d huv₂)
    · have h0c : Θ zero c := Θ.trans huv hbc
      have h0a : Θ zero a := (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c
        ⟨bot_le, by decide⟩
      have h0d : Θ zero d := Θ.trans h0a had
      rcases minU_ab u₂ hu₂ with rfl | rfl
      · exact h01 (Θ.trans h0c huv₂)
      · exact h01 (Θ.trans h0d huv₂)
  have hac_hbd : ¬ (Θ a c ∧ Θ b d) := by
    rintro ⟨hac, hbd⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hac hbd
    obtain rfl := maxL_ab u hu
    obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU hac hbd
    obtain rfl := minU_cd v₂ hv₂
    rcases maxL_cd v hv with rfl | rfl
    · have h0c : Θ zero c := Θ.trans huv hac
      have h0b : Θ zero b := (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c
        ⟨bot_le, by decide⟩
      have h0d : Θ zero d := Θ.trans h0b hbd
      rcases minU_ab u₂ hu₂ with rfl | rfl
      · exact h01 (Θ.trans h0c huv₂)
      · exact h01 (Θ.trans h0d huv₂)
    · have h0d : Θ zero d := Θ.trans huv hbd
      have h0a : Θ zero a := (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d
        ⟨bot_le, by decide⟩
      have h0c : Θ zero c := Θ.trans h0a hac
      rcases minU_ab u₂ hu₂ with rfl | rfl
      · exact h01 (Θ.trans h0c huv₂)
      · exact h01 (Θ.trans h0d huv₂)
  have h0a_impl : Θ zero a → Θ d one ∨ Θ c one := by
    intro h0a
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.minU h0a (Θ.refl b)
    obtain rfl := minU_0b u hu
    rcases minU_ab v hv with rfl | rfl
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU huv (Θ.refl d)
      obtain rfl := minU_bd u₂ hu₂
      obtain rfl := minU_cd v₂ hv₂
      exact Or.inl huv₂
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU huv (Θ.refl c)
      obtain rfl := minU_bc u₂ hu₂
      obtain rfl := minU_dc v₂ hv₂
      exact Or.inr huv₂
  have h0b_impl : Θ zero b → Θ d one ∨ Θ c one := by
    intro h0b
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.minU h0b (Θ.refl a)
    obtain rfl := minU_0a u hu
    rcases minU_ba v hv with rfl | rfl
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU huv (Θ.refl d)
      obtain rfl := minU_ad u₂ hu₂
      obtain rfl := minU_cd v₂ hv₂
      exact Or.inl huv₂
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.minU huv (Θ.refl c)
      obtain rfl := minU_ac u₂ hu₂
      obtain rfl := minU_dc v₂ hv₂
      exact Or.inr huv₂
  have hc1_impl : Θ c one → Θ zero a ∨ Θ zero b := by
    intro hc1
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hc1 (Θ.refl d)
    obtain rfl := maxL_1d v hv
    rcases maxL_cd u hu with rfl | rfl
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL huv (Θ.refl b)
      obtain rfl := maxL_ab u₂ hu₂
      obtain rfl := maxL_db v₂ hv₂
      exact Or.inr huv₂
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL huv (Θ.refl a)
      obtain rfl := maxL_ba u₂ hu₂
      obtain rfl := maxL_da v₂ hv₂
      exact Or.inl huv₂
  have hd1_impl : Θ d one → Θ zero a ∨ Θ zero b := by
    intro hd1
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hd1 (Θ.refl c)
    obtain rfl := maxL_1c v hv
    rcases maxL_dc u hu with rfl | rfl
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL huv (Θ.refl b)
      obtain rfl := maxL_ab u₂ hu₂
      obtain rfl := maxL_cb v₂ hv₂
      exact Or.inr huv₂
    · obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Θ.maxL huv (Θ.refl a)
      obtain rfl := maxL_ba u₂ hu₂
      obtain rfl := maxL_ca v₂ hv₂
      exact Or.inl huv₂
  have h_mid : ∀ {u v : PosetSix}, (u = a ∨ u = b) → (v = c ∨ v = d) → Θ u v →
      (Θ zero a ∨ Θ zero b) ∧ (Θ c one ∨ Θ d one) := by
    intro u v hu hv huv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.maxL huv (Θ.refl b)
        obtain rfl := maxL_ab x hx
        obtain rfl := maxL_cb y hy
        exact Or.inr hxy
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.minU huv (Θ.refl d)
        obtain rfl := minU_ad x hx
        obtain rfl := minU_cd y hy
        exact Or.inr hxy
    · refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.maxL huv (Θ.refl b)
        obtain rfl := maxL_ab x hx
        obtain rfl := maxL_db y hy
        exact Or.inr hxy
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.minU huv (Θ.refl c)
        obtain rfl := minU_ac x hx
        obtain rfl := minU_dc y hy
        exact Or.inl hxy
    · refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.maxL huv (Θ.refl a)
        obtain rfl := maxL_ba x hx
        obtain rfl := maxL_ca y hy
        exact Or.inl hxy
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.minU huv (Θ.refl d)
        obtain rfl := minU_bd x hx
        obtain rfl := minU_cd y hy
        exact Or.inr hxy
    · refine ⟨?_, ?_⟩
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.maxL huv (Θ.refl a)
        obtain rfl := maxL_ba x hx
        obtain rfl := maxL_da y hy
        exact Or.inl hxy
      · obtain ⟨x, hx, y, hy, hxy⟩ := Θ.minU huv (Θ.refl c)
        obtain rfl := minU_bc x hx
        obtain rfl := minU_dc y hy
        exact Or.inl hxy
  have not_0c_of_not_0b : ¬ Θ zero b → ¬ Θ zero c := fun h0b h0c ↦
    h0b ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c ⟨bot_le, by decide⟩)
  have not_0c_of_not_0a : ¬ Θ zero a → ¬ Θ zero c := fun h0a h0c ↦
    h0a ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c ⟨bot_le, by decide⟩)
  have not_0d_of_not_0b : ¬ Θ zero b → ¬ Θ zero d := fun h0b h0d ↦
    h0b ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d ⟨bot_le, by decide⟩)
  have not_0d_of_not_0a : ¬ Θ zero a → ¬ Θ zero d := fun h0a h0d ↦
    h0a ((Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d ⟨bot_le, by decide⟩)
  have not_a1_of_not_c1 : ¬ Θ c one → ¬ Θ a one := fun hc1 ha1 ↦
    hc1 (Θ.symm (show c ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm ha1) (Θ.refl one) ⟨by decide, by decide⟩))
  have not_a1_of_not_d1 : ¬ Θ d one → ¬ Θ a one := fun hd1 ha1 ↦
    hd1 (Θ.symm (show d ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm ha1) (Θ.refl one) ⟨by decide, by decide⟩))
  have not_b1_of_not_c1 : ¬ Θ c one → ¬ Θ b one := fun hc1 hb1 ↦
    hc1 (Θ.symm (show c ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm hb1) (Θ.refl one) ⟨by decide, by decide⟩))
  have not_b1_of_not_d1 : ¬ Θ d one → ¬ Θ b one := fun hd1 hb1 ↦
    hd1 (Θ.symm (show d ∈ Θ.eqClass one from
      (Θ.ordConnected_eqClass one).out (Θ.symm hb1) (Θ.refl one) ⟨by decide, by decide⟩))
  by_cases h0a : Θ zero a
  · have h0b : ¬ Θ zero b := fun h ↦ h0a_h0b ⟨h0a, h⟩
    rcases h0a_impl h0a with hd1 | hc1
    · have hc1 : ¬ Θ c one := fun h ↦ hc1_hd1 ⟨h, hd1⟩
      by_cases hbc : Θ b c
      · by_cases hb1 : Θ b one
        · exact False.elim (hc1 (Θ.trans (Θ.symm hbc) hb1))
        · right; left
          exact posetCon_ext_six Θ theta1
            ⟨fun _ ↦ by decide, fun _ ↦ h0a⟩
            ⟨fun h ↦ absurd h h0b, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_0c_of_not_0b h0b h), fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_0d_of_not_0b h0b h), fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd (Θ.trans h (Θ.symm hbc)) hab, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd ⟨h, hbc⟩ had_hbc, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_a1_of_not_c1 hc1 h), fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
            ⟨fun h ↦ absurd (Θ.trans h hd1) hb1, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd h hc1, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ hd1⟩
      · have h0c : Θ zero c := by
          obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL (Θ.symm hd1) (Θ.refl c)
          obtain rfl := maxL_1c u hu
          rcases maxL_dc v hv with rfl | rfl
          · exact Θ.trans h0a (Θ.symm huv)
          · exact False.elim (hbc (Θ.symm huv))
        have h0b' : b ∈ Θ.eqClass zero :=
          (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c ⟨by decide, by decide⟩
        exact False.elim (hab (Θ.trans (Θ.symm h0a) h0b'))
    · have hd1 : ¬ Θ d one := fun h ↦ hc1_hd1 ⟨hc1, h⟩
      by_cases hbd : Θ b d
      · by_cases hb1 : Θ b one
        · exact False.elim (hd1 (Θ.trans (Θ.symm hbd) hb1))
        · right; right; left
          exact posetCon_ext_six Θ theta2
            ⟨fun _ ↦ by decide, fun _ ↦ h0a⟩
            ⟨fun h ↦ absurd h h0b, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_0c_of_not_0b h0b h), fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_0d_of_not_0b h0b h), fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd ⟨h, hbd⟩ hac_hbd, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd (Θ.trans h (Θ.symm hbd)) hab, fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ False.elim (not_a1_of_not_d1 hd1 h), fun h ↦ absurd h (by decide)⟩
            ⟨fun h ↦ absurd (Θ.trans h hc1) hb1, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ hbd⟩
            ⟨fun h ↦ absurd h hb1, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ hc1⟩
            ⟨fun h ↦ absurd h hd1, fun h ↦ absurd h (by decide)⟩
      · have h0d : Θ zero d := by
          obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL (Θ.symm hc1) (Θ.refl d)
          obtain rfl := maxL_1d u hu
          rcases maxL_cd v hv with rfl | rfl
          · exact Θ.trans h0a (Θ.symm huv)
          · exact False.elim (hbd (Θ.symm huv))
        have h0b' : b ∈ Θ.eqClass zero :=
          (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d ⟨by decide, by decide⟩
        exact False.elim (hab (Θ.trans (Θ.symm h0a) h0b'))
  · by_cases h0b : Θ zero b
    · rcases h0b_impl h0b with hd1 | hc1
      · have hc1 : ¬ Θ c one := fun h ↦ hc1_hd1 ⟨h, hd1⟩
        by_cases hac : Θ a c
        · by_cases ha1 : Θ a one
          · exact False.elim (hc1 (Θ.trans (Θ.symm hac) ha1))
          · right; right; right; left
            exact posetCon_ext_six Θ theta3
              ⟨fun h ↦ absurd h h0a, fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ h0b⟩
              ⟨fun h ↦ False.elim (not_0c_of_not_0a h0a h), fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ False.elim (not_0d_of_not_0a h0a h), fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ hac⟩
              ⟨fun h ↦ absurd (Θ.trans h hd1) ha1, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd (Θ.trans hac (Θ.symm h)) hab, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd ⟨hac, h⟩ hac_hbd, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ False.elim (not_b1_of_not_c1 hc1 h), fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd h hc1, fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ hd1⟩
        · have hbc : Θ b c := by
            obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hd1 (Θ.refl c)
            obtain rfl := maxL_1c v hv
            rcases maxL_dc u hu with rfl | rfl
            · exact False.elim (hac huv)
            · exact huv
          have h0c : Θ zero c := Θ.trans h0b hbc
          have h0a' : a ∈ Θ.eqClass zero :=
            (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0c ⟨by decide, by decide⟩
          exact False.elim (hab (Θ.trans (Θ.symm h0a') h0b))
      · have hd1 : ¬ Θ d one := fun h ↦ hc1_hd1 ⟨hc1, h⟩
        by_cases had : Θ a d
        · by_cases ha1 : Θ a one
          · exact False.elim (hd1 (Θ.trans (Θ.symm had) ha1))
          · right; right; right; right; left
            exact posetCon_ext_six Θ theta4
              ⟨fun h ↦ absurd h h0a, fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ h0b⟩
              ⟨fun h ↦ False.elim (not_0c_of_not_0a h0a h), fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ False.elim (not_0d_of_not_0a h0a h), fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd h h01, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd (Θ.trans h hc1) ha1, fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ had⟩
              ⟨fun h ↦ absurd h ha1, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd ⟨had, h⟩ had_hbc, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ absurd (Θ.trans had (Θ.symm h)) hab, fun h ↦ absurd h (by decide)⟩
              ⟨fun h ↦ False.elim (not_b1_of_not_d1 hd1 h), fun h ↦ absurd h (by decide)⟩
              ⟨fun _ ↦ by decide, fun _ ↦ hc1⟩
              ⟨fun h ↦ absurd h hd1, fun h ↦ absurd h (by decide)⟩
        · have hbd : Θ b d := by
            obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hc1 (Θ.refl d)
            obtain rfl := maxL_1d v hv
            rcases maxL_cd u hu with rfl | rfl
            · exact False.elim (had huv)
            · exact huv
          have h0d : Θ zero d := Θ.trans h0b hbd
          have h0a' : a ∈ Θ.eqClass zero :=
            (Θ.ordConnected_eqClass zero).out (Θ.refl zero) h0d ⟨by decide, by decide⟩
          exact False.elim (hab (Θ.trans (Θ.symm h0a') h0b))
    · have hc1 : ¬ Θ c one := fun h ↦ by
        rcases hc1_impl h with h1 | h2
        · exact h0a h1
        · exact h0b h2
      have hd1 : ¬ Θ d one := fun h ↦ by
        rcases hd1_impl h with h1 | h2
        · exact h0a h1
        · exact h0b h2
      have hac : ¬ Θ a c := fun h ↦ by
        rcases (h_mid (Or.inl rfl) (Or.inl rfl) h).1 with h1 | h2
        · exact h0a h1
        · exact h0b h2
      have had : ¬ Θ a d := fun h ↦ by
        rcases (h_mid (Or.inl rfl) (Or.inr rfl) h).1 with h1 | h2
        · exact h0a h1
        · exact h0b h2
      have hbc : ¬ Θ b c := fun h ↦ by
        rcases (h_mid (Or.inr rfl) (Or.inl rfl) h).1 with h1 | h2
        · exact h0a h1
        · exact h0b h2
      have hbd : ¬ Θ b d := fun h ↦ by
        rcases (h_mid (Or.inr rfl) (Or.inr rfl) h).1 with h1 | h2
        · exact h0a h1
        · exact h0b h2
      exact Or.inl (eq_delta_of_not_pairs Θ h0a h0b hac had hbc hbd hc1 hd1)

/-- Hasse diagram inclusion relations among the ten congruences on `PosetSix` (Figure 2). -/
theorem theta_le_relations :
    (delta ≤ theta1 ∧ delta ≤ theta2 ∧ delta ≤ theta3 ∧ delta ≤ theta4) ∧
    (theta1 ≤ theta5 ∧ theta1 ≤ theta6 ∧ theta2 ≤ theta5 ∧ theta2 ≤ theta7) ∧
    (theta3 ≤ theta6 ∧ theta3 ≤ theta8 ∧ theta4 ≤ theta7 ∧ theta4 ≤ theta8) ∧
    (theta5 ≤ nabla ∧ theta6 ≤ nabla ∧ theta7 ≤ nabla ∧ theta8 ≤ nabla) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro x y h
    simp only [delta_apply, theta1_apply, theta2_apply, theta3_apply, theta4_apply,
      theta5_apply, theta6_apply, theta7_apply, theta8_apply, nabla_apply, sameIcc] at h ⊢
    first | done | (revert x y h; decide)

/-- In `(Con P, ⊆)` for `PosetSix`, `Θ₅ ∧ Θ₈ = Δ` whereas `Θ₅ ∩ Θ₈ = Δ ∪ {c, d, 1}² ≠ Δ`. -/
theorem theta5_theta8_greatest_lower_bound :
    (∀ Ψ : PosetCon PosetSix, Ψ ≤ theta5 → Ψ ≤ theta8 → Ψ = delta) ∧
    (∀ x y : PosetSix, (theta5 x y ∧ theta8 x y) ↔
      (x = y ∨ (x ∈ ({c, d, one} : Set PosetSix) ∧ y ∈ ({c, d, one} : Set PosetSix)))) ∧
    (theta5 c d ∧ theta8 c d ∧ ¬ delta c d) := by
  refine ⟨?_, ?_, by simp only [theta5_apply, theta8_apply, delta_apply, sameIcc]; decide⟩
  · intro Ψ h5 h8
    rcases posetCon_eq_cases Ψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h8 (by decide : theta1 b c)) (by decide)
    · exact absurd (h8 (by decide : theta2 b d)) (by decide)
    · exact absurd (h5 (by decide : theta3 a c)) (by decide)
    · exact absurd (h5 (by decide : theta4 a d)) (by decide)
    · exact absurd (h8 (by decide : theta5 b c)) (by decide)
    · exact absurd (h5 (by decide : theta6 a c)) (by decide)
    · exact absurd (h5 (by decide : theta7 a d)) (by decide)
    · exact absurd (h5 (by decide : theta8 a c)) (by decide)
    · exact absurd (h5 (by decide : nabla a b)) (by decide)
  · intro x y
    simp only [theta5_apply, theta8_apply, sameIcc, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x y
    decide

end PosetSix

end Papers.arxiv_2503_17433
