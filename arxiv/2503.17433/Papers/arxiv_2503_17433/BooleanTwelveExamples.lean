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
# Congruences, Kernel Obstructions, and Counterexamples on `PosetTwelve`

This module formalizes Example 5.3 (Figures 6–7), the `PosetTwelve` kernel obstructions of
Lemma 5.4, Remark 5.6, and Remark 5.9 from Ivan Chajda and Helmut Länger, *"Congruences on
posets, relatively pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), proved under
standard Lean axioms.

## Main declarations

- **Twelve-element Boolean poset `PosetTwelve` (Example 5.3, Figures 6–7)**:
  `PosetTwelve.candTheta1`, `PosetTwelve.candTheta2`,
  `PosetTwelve.not_compatible_maxL_candTheta1`, `PosetTwelve.not_compatible_maxL_candTheta2`,
  `PosetTwelve.delta`, `PosetTwelve.theta3` through `PosetTwelve.theta8`, `PosetTwelve.nabla`,
  `PosetTwelve.booleanPosetCon_eq_cases`, and `PosetTwelve.theta_hasse_relations`.
- **Lemma 5.4, Remark 5.6, and Remark 5.9 on `PosetTwelve`**: `PosetTwelve.not_ker_eq_Ici`,
  `PosetTwelve.congruence_regular`, `PosetTwelve.not_congruence_permutable`,
  `PosetTwelve.not_congruence_uniform`, `PosetTwelve.exists_filter_not_ker`,
  `PosetTwelve.not_isLUB_compl_eq`, and
  `PosetTwelve.lowerBounds_upperBounds_compl_inter_ker_nonempty`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

namespace PosetTwelve

/-- Predicate asserting that `x` and `y` both belong to the closed interval `[l, u]`. -/
def sameIcc (x y l u : PosetTwelve) : Prop :=
  l ≤ x ∧ x ≤ u ∧ l ≤ y ∧ y ≤ u

private instance instDecidableSameIcc (x y l u : PosetTwelve) : Decidable (sameIcc x y l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Executable list of maximal lower bounds of `x` and `y` in `PosetTwelve`. -/
def maxLList (x y : PosetTwelve) : List PosetTwelve :=
  [zero, a, b, c, d, e, e', d', c', b', a', one].filter fun m ↦
    decide (m ≤ x ∧ m ≤ y ∧ ∀ z : PosetTwelve, z ≤ x → z ≤ y → m ≤ z → z = m)

/-- Membership in `maxLList x y` coincides with membership in `maxLowerBounds x y`. -/
theorem mem_maxLList_iff (x y m : PosetTwelve) :
    m ∈ maxLList x y ↔ m ∈ maxLowerBounds x y := by
  simp only [maxLList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_maxLowerBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

/-- Executable list of minimal upper bounds of `x` and `y` in `PosetTwelve`. -/
def minUList (x y : PosetTwelve) : List PosetTwelve :=
  [zero, a, b, c, d, e, e', d', c', b', a', one].filter fun m ↦
    decide (x ≤ m ∧ y ≤ m ∧ ∀ z : PosetTwelve, x ≤ z → y ≤ z → z ≤ m → z = m)

/-- Membership in `minUList x y` coincides with membership in `minUpperBounds x y`. -/
theorem mem_minUList_iff (x y m : PosetTwelve) :
    m ∈ minUList x y ↔ m ∈ minUpperBounds x y := by
  simp only [minUList, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, mem_minUpperBounds_iff]
  constructor
  · exact fun ⟨_, hm⟩ ↦ hm
  · intro hm
    refine ⟨?_, hm⟩
    cases m <;> simp

/-- First candidate relation `[0, a]² ∪ [b, e]² ∪ [c, d']² ∪ [d, c']² ∪ [e', b']² ∪ [a', 1]²`
listed as `Θ₁` in Example 5.3. -/
def candTheta1 (x y : PosetTwelve) : Prop :=
  sameIcc x y zero a ∨ sameIcc x y b e ∨ sameIcc x y c d' ∨
  sameIcc x y d c' ∨ sameIcc x y e' b' ∨ sameIcc x y a' one

private instance instDecidableCandTheta1 (x y : PosetTwelve) : Decidable (candTheta1 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- Second candidate relation `[0, d]² ∪ [c, e']² ∪ [b, a']² ∪ [a, b']² ∪ [e, c']² ∪ [d', 1]²`
listed as `Θ₂` in Example 5.3. -/
def candTheta2 (x y : PosetTwelve) : Prop :=
  sameIcc x y zero d ∨ sameIcc x y c e' ∨ sameIcc x y b a' ∨
  sameIcc x y a b' ∨ sameIcc x y e c' ∨ sameIcc x y d' one

private instance instDecidableCandTheta2 (x y : PosetTwelve) : Decidable (candTheta2 x y) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- `candTheta1` is not compatible with `Max L` (`(b, e), (c, d') ∈ candTheta1`,
`Max L(b, c) = {0}`, `Max L(e, d') = {e}`, and `(0, e) ∉ candTheta1`). -/
theorem not_compatible_maxL_candTheta1 : ¬ IsCompatibleBinOp candTheta1 maxLowerBounds := by
  intro hmax
  obtain ⟨u, hu, v, hv, huv⟩ := hmax b e c d' (by decide) (by decide)
  have hu' : u = zero := by
    have : ∀ t : PosetTwelve, t ∈ maxLowerBounds b c → t = zero := by
      intro t; simp only [mem_maxLowerBounds_iff]; revert t; decide
    exact this u hu
  have hv' : v = e := by
    have : ∀ t : PosetTwelve, t ∈ maxLowerBounds e d' → t = e := by
      intro t; simp only [mem_maxLowerBounds_iff]; revert t; decide
    exact this v hv
  subst hu' hv'
  revert huv; decide

/-- `candTheta2` is not compatible with `Max L` (`(c, e'), (b, a') ∈ candTheta2`,
`Max L(c, b) = {0}`, `Max L(e', a') = {e'}`, and `(0, e') ∉ candTheta2`). -/
theorem not_compatible_maxL_candTheta2 : ¬ IsCompatibleBinOp candTheta2 maxLowerBounds := by
  intro hmax
  obtain ⟨u, hu, v, hv, huv⟩ := hmax c e' b a' (by decide) (by decide)
  have hu' : u = zero := by
    have : ∀ t : PosetTwelve, t ∈ maxLowerBounds c b → t = zero := by
      intro t; simp only [mem_maxLowerBounds_iff]; revert t; decide
    exact this u hu
  have hv' : v = e' := by
    have : ∀ t : PosetTwelve, t ∈ maxLowerBounds e' a' → t = e' := by
      intro t; simp only [mem_maxLowerBounds_iff]; revert t; decide
    exact this v hv
  subst hu' hv'
  revert huv; decide

/-- Constructor for a congruence on `PosetTwelve` from a class-index partition `cls`. -/
def mkBooleanPosetConOfClassId (cls : PosetTwelve → Fin 4)
    (h_maxL : ∀ a₁ b₁ a₂ b₂ : PosetTwelve, cls a₁ = cls b₁ → cls a₂ = cls b₂ →
      ((maxLList a₁ a₂).any fun u ↦ (maxLList b₁ b₂).any fun v ↦
        decide (cls u = cls v)) = true)
    (h_minU : ∀ a₁ b₁ a₂ b₂ : PosetTwelve, cls a₁ = cls b₁ → cls a₂ = cls b₂ →
      ((minUList a₁ a₂).any fun u ↦ (minUList b₁ b₂).any fun v ↦
        decide (cls u = cls v)) = true)
    (h_compl : ∀ x y : PosetTwelve, cls x = cls y → cls xᶜ = cls yᶜ) :
    BooleanPosetCon PosetTwelve where
  r x y := cls x = cls y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  maxL {a₁ b₁ a₂ b₂} h₁ h₂ := by
    have h := h_maxL a₁ b₁ a₂ b₂ h₁ h₂
    simp only [List.any_eq_true, mem_maxLList_iff, decide_eq_true_eq] at h
    exact h
  minU {a₁ b₁ a₂ b₂} h₁ h₂ := by
    have h := h_minU a₁ b₁ a₂ b₂ h₁ h₂
    simp only [List.any_eq_true, mem_minUList_iff, decide_eq_true_eq] at h
    exact h
  compl {x y} h := h_compl x y h

/-- Class-index partition for `PosetTwelve.theta3`. -/
def clsTheta3 : PosetTwelve → Fin 4
  | zero | a | b | e => 0
  | c | d' => 1
  | d | c' => 2
  | e' | b' | a' | one => 3

/-- Class-index partition for `PosetTwelve.theta4`. -/
def clsTheta4 : PosetTwelve → Fin 4
  | zero | c | d | e' => 0
  | b | a' => 1
  | a | b' => 2
  | e | d' | c' | one => 3

/-- Class-index partition for `PosetTwelve.theta5`. -/
def clsTheta5 : PosetTwelve → Fin 4
  | zero | a | b | d | e | c' => 0
  | c | e' | d' | b' | a' | one => 1

/-- Class-index partition for `PosetTwelve.theta6`. -/
def clsTheta6 : PosetTwelve → Fin 4
  | zero | a | b | c | e | d' => 0
  | d | e' | c' | b' | a' | one => 1

/-- Class-index partition for `PosetTwelve.theta7`. -/
def clsTheta7 : PosetTwelve → Fin 4
  | zero | b | c | d | e' | a' => 0
  | a | e | d' | c' | b' | one => 1

/-- Class-index partition for `PosetTwelve.theta8`. -/
def clsTheta8 : PosetTwelve → Fin 4
  | zero | a | c | d | e' | b' => 0
  | b | e | d' | c' | a' | one => 1

/-- The diagonal congruence `Δ` on `PosetTwelve`. -/
def delta : BooleanPosetCon PosetTwelve where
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

/-- Evaluation of `PosetTwelve.delta`. -/
@[simp]
theorem delta_apply (x y : PosetTwelve) : delta x y ↔ x = y :=
  Iff.rfl

/-- Congruence `Θ₃ := [0, e]² ∪ [c, d']² ∪ [d, c']² ∪ [e', 1]²` on `PosetTwelve`. -/
def theta3 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta3
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta3`. -/
@[simp]
theorem theta3_apply (x y : PosetTwelve) :
    theta3 x y ↔
      sameIcc x y zero e ∨ sameIcc x y c d' ∨ sameIcc x y d c' ∨ sameIcc x y e' one := by
  change clsTheta3 x = clsTheta3 y ↔ _
  cases x <;> cases y <;> decide

/-- Congruence `Θ₄ := [0, e']² ∪ [b, a']² ∪ [a, b']² ∪ [e, 1]²` on `PosetTwelve`. -/
def theta4 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta4
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta4`. -/
@[simp]
theorem theta4_apply (x y : PosetTwelve) :
    theta4 x y ↔
      sameIcc x y zero e' ∨ sameIcc x y b a' ∨ sameIcc x y a b' ∨ sameIcc x y e one := by
  change clsTheta4 x = clsTheta4 y ↔ _
  cases x <;> cases y <;> decide

/-- Congruence `Θ₅ := [0, c']² ∪ [c, 1]²` on `PosetTwelve`. -/
def theta5 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta5
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta5`. -/
@[simp]
theorem theta5_apply (x y : PosetTwelve) :
    theta5 x y ↔ sameIcc x y zero c' ∨ sameIcc x y c one := by
  change clsTheta5 x = clsTheta5 y ↔ _
  cases x <;> cases y <;> decide

/-- Congruence `Θ₆ := [0, d']² ∪ [d, 1]²` on `PosetTwelve`. -/
def theta6 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta6
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta6`. -/
@[simp]
theorem theta6_apply (x y : PosetTwelve) :
    theta6 x y ↔ sameIcc x y zero d' ∨ sameIcc x y d one := by
  change clsTheta6 x = clsTheta6 y ↔ _
  cases x <;> cases y <;> decide

/-- Congruence `Θ₇ := [0, a']² ∪ [a, 1]²` on `PosetTwelve`. -/
def theta7 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta7
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta7`. -/
@[simp]
theorem theta7_apply (x y : PosetTwelve) :
    theta7 x y ↔ sameIcc x y zero a' ∨ sameIcc x y a one := by
  change clsTheta7 x = clsTheta7 y ↔ _
  cases x <;> cases y <;> decide

/-- Congruence `Θ₈ := [0, b']² ∪ [b, 1]²` on `PosetTwelve`. -/
def theta8 : BooleanPosetCon PosetTwelve :=
  mkBooleanPosetConOfClassId clsTheta8
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by cases a₁ <;> cases b₁ <;> revert a₂ b₂ h₁ h₂ <;> decide)
    (by decide)

/-- Evaluation of `PosetTwelve.theta8`. -/
@[simp]
theorem theta8_apply (x y : PosetTwelve) :
    theta8 x y ↔ sameIcc x y zero b' ∨ sameIcc x y b one := by
  change clsTheta8 x = clsTheta8 y ↔ _
  cases x <;> cases y <;> decide

/-- The universal congruence `∇` on `PosetTwelve`. -/
def nabla : BooleanPosetCon PosetTwelve where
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

/-- Evaluation of `PosetTwelve.nabla`. -/
@[simp]
theorem nabla_apply (x y : PosetTwelve) : nabla x y ↔ True :=
  Iff.rfl

private instance instDecidableDelta (x y : PosetTwelve) : Decidable (delta x y) :=
  decidable_of_iff _ (delta_apply x y).symm

private instance instDecidableNabla (x y : PosetTwelve) : Decidable (nabla x y) :=
  decidable_of_iff _ (nabla_apply x y).symm

private instance instDecidableTheta3 (x y : PosetTwelve) : Decidable (theta3 x y) :=
  decidable_of_iff _ (theta3_apply x y).symm

private instance instDecidableTheta4 (x y : PosetTwelve) : Decidable (theta4 x y) :=
  decidable_of_iff _ (theta4_apply x y).symm

private instance instDecidableTheta5 (x y : PosetTwelve) : Decidable (theta5 x y) :=
  decidable_of_iff _ (theta5_apply x y).symm

private instance instDecidableTheta6 (x y : PosetTwelve) : Decidable (theta6 x y) :=
  decidable_of_iff _ (theta6_apply x y).symm

private instance instDecidableTheta7 (x y : PosetTwelve) : Decidable (theta7 x y) :=
  decidable_of_iff _ (theta7_apply x y).symm

private instance instDecidableTheta8 (x y : PosetTwelve) : Decidable (theta8 x y) :=
  decidable_of_iff _ (theta8_apply x y).symm

private lemma booleanPosetCon_ext_of_le (Θ Φ : BooleanPosetCon PosetTwelve)
    (h : ∀ x y : PosetTwelve, x ≤ y → (Θ x y ↔ Φ x y)) : Θ = Φ :=
  BooleanPosetCon.ext (PosetCon.ext_iff.mp ((Θ.toPosetCon.eq_iff_eq_of_le Φ.toPosetCon).mpr h))

private lemma zero_le_of_zero_rel {Θ : BooleanPosetCon PosetTwelve} {x y : PosetTwelve}
    (hxy : x ≤ y) (h0y : Θ zero y) : Θ zero x :=
  (Θ.toPosetCon.ordConnected_eqClass zero).out (Θ.toPosetCon.refl zero) h0y ⟨bot_le, hxy⟩

private lemma compl_rel_iff (Θ : BooleanPosetCon PosetTwelve) (x y : PosetTwelve) :
    Θ x y ↔ Θ xᶜ yᶜ := by
  refine ⟨fun h ↦ Θ.compl h, fun h ↦ ?_⟩
  have h' := Θ.compl h
  have hx : xᶜᶜ = x := by cases x <;> rfl
  have hy : yᶜᶜ = y := by cases y <;> rfl
  rwa [hx, hy] at h'

private lemma maxL_singleton {x y z : PosetTwelve}
    (h : ∀ t : PosetTwelve, t ∈ maxLowerBounds x y ↔ t = z) :
    maxLowerBounds x y = {z} :=
  Set.ext h

private lemma minU_singleton {x y z : PosetTwelve}
    (h : ∀ t : PosetTwelve, t ∈ minUpperBounds x y ↔ t = z) :
    minUpperBounds x y = {z} :=
  Set.ext h

private lemma maxL_eq_of_con (Θ : BooleanPosetCon PosetTwelve) {x y z u v : PosetTwelve}
    (hxz : maxLowerBounds x z = {u}) (hyz : maxLowerBounds y z = {v}) (hxy : Θ x y) :
    Θ u v := by
  obtain ⟨u', hu', v', hv', huv'⟩ := Θ.maxL hxy (Θ.toPosetCon.refl z)
  rw [hxz, Set.mem_singleton_iff] at hu'
  rw [hyz, Set.mem_singleton_iff] at hv'
  rwa [← hu', ← hv']

private lemma minU_eq_of_con (Θ : BooleanPosetCon PosetTwelve) {x y z u v : PosetTwelve}
    (hxz : minUpperBounds x z = {u}) (hyz : minUpperBounds y z = {v}) (hxy : Θ x y) :
    Θ u v := by
  obtain ⟨u', hu', v', hv', huv'⟩ := Θ.minU hxy (Θ.toPosetCon.refl z)
  rw [hxz, Set.mem_singleton_iff] at hu'
  rw [hyz, Set.mem_singleton_iff] at hv'
  rwa [← hu', ← hv']

private lemma maxL_singleton_of_list {x y z : PosetTwelve} (h : maxLList x y = [z]) :
    maxLowerBounds x y = {z} := by
  ext t
  rw [← mem_maxLList_iff, h, List.mem_singleton, Set.mem_singleton_iff]

private lemma maxL_pair_branch (Θ : BooleanPosetCon PosetTwelve)
    {x₁ y₁ x₂ y₂ p q : PosetTwelve} (u₀ v₁ v₂ : PosetTwelve)
    (hx : Θ x₁ y₁) (hy : Θ x₂ y₂)
    (hlists : maxLList x₁ x₂ = [u₀] ∧ maxLList y₁ y₂ = [v₁, v₂] ∧
      maxLList v₁ q = [zero] ∧ maxLList u₀ q = [q] ∧
      maxLList v₂ p = [zero] ∧ maxLList u₀ p = [p]) :
    Θ zero p ∨ Θ zero q := by
  rcases hlists with ⟨hu₀, hv, hp₁, hp₂, hq₁, hq₂⟩
  obtain ⟨u, hu, v, hv', huv⟩ := Θ.maxL hx hy
  rw [← mem_maxLList_iff, hu₀, List.mem_singleton] at hu
  subst hu
  rw [← mem_maxLList_iff, hv, List.mem_pair] at hv'
  rcases hv' with rfl | rfl
  · exact Or.inr (maxL_eq_of_con Θ
      (maxL_singleton_of_list hp₁) (maxL_singleton_of_list hp₂) (Θ.toPosetCon.symm huv))
  · exact Or.inl (maxL_eq_of_con Θ
      (maxL_singleton_of_list hq₁) (maxL_singleton_of_list hq₂) (Θ.toPosetCon.symm huv))

private lemma zero_a_imp (Θ : BooleanPosetCon PosetTwelve) (h0a : Θ zero a) :
    Θ zero b ∨ Θ zero c :=
  maxL_pair_branch Θ d' b c (Θ.compl h0a) (Θ.toPosetCon.refl d') (by decide)

private lemma zero_b_imp (Θ : BooleanPosetCon PosetTwelve) (h0b : Θ zero b) :
    Θ zero a ∨ Θ zero d :=
  maxL_pair_branch Θ c' a d (Θ.compl h0b) (Θ.toPosetCon.refl c') (by decide)

private lemma zero_c_imp (Θ : BooleanPosetCon PosetTwelve) (h0c : Θ zero c) :
    Θ zero a ∨ Θ zero d :=
  maxL_pair_branch Θ b' a d (Θ.compl h0c) (Θ.toPosetCon.refl b') (by decide)

private lemma zero_d_imp (Θ : BooleanPosetCon PosetTwelve) (h0d : Θ zero d) :
    Θ zero b ∨ Θ zero c :=
  maxL_pair_branch Θ a' b c (Θ.compl h0d) (Θ.toPosetCon.refl a') (by decide)

private lemma zero_a_c_imp (Θ : BooleanPosetCon PosetTwelve)
    (h0a : Θ zero a) (h0c : Θ zero c) : Θ zero b ∨ Θ zero d :=
  maxL_pair_branch Θ a' b d
    (Θ.toPosetCon.trans (Θ.toPosetCon.symm (Θ.compl h0a)) (Θ.compl h0c))
    (Θ.toPosetCon.refl a') (by decide)

private lemma zero_b_d_imp (Θ : BooleanPosetCon PosetTwelve)
    (h0b : Θ zero b) (h0d : Θ zero d) : Θ zero a ∨ Θ zero c :=
  maxL_pair_branch Θ b' a c
    (Θ.toPosetCon.trans (Θ.toPosetCon.symm (Θ.compl h0b)) (Θ.compl h0d))
    (Θ.toPosetCon.refl b') (by decide)

private def atomCond (Θ : BooleanPosetCon PosetTwelve) : PosetTwelve → PosetTwelve → Prop
  | zero, a | b, e | e', b' | a', one => Θ zero a
  | zero, b | a, e | e', a' | b', one => Θ zero b
  | zero, c | d, e' | e, d' | c', one => Θ zero c
  | zero, d | c, e' | e, c' | d', one => Θ zero d
  | zero, e | c, d' | d, c' | e', one => Θ zero a ∧ Θ zero b
  | zero, e' | b, a' | a, b' | e, one => Θ zero c ∧ Θ zero d
  | a, d' | d, a' => Θ zero b ∧ Θ zero c
  | a, c' | c, a' => Θ zero b ∧ Θ zero d
  | b, d' | d, b' => Θ zero a ∧ Θ zero c
  | b, c' | c, b' => Θ zero a ∧ Θ zero d
  | zero, d' | d, one => Θ zero a ∧ Θ zero b ∧ Θ zero c
  | zero, c' | c, one => Θ zero a ∧ Θ zero b ∧ Θ zero d
  | zero, b' | b, one => Θ zero a ∧ Θ zero c ∧ Θ zero d
  | zero, a' | a, one => Θ zero b ∧ Θ zero c ∧ Θ zero d
  | zero, one => Θ zero a ∧ Θ zero b ∧ Θ zero c ∧ Θ zero d
  | _, _ => True

private lemma pair_iff_atoms (Θ : BooleanPosetCon PosetTwelve) :
    ∀ x y : PosetTwelve, x ≤ y → (Θ x y ↔ atomCond Θ x y) := by
  have h_ae : Θ a e ↔ Θ zero b :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := b) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := e) (y := b) (z := b)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := a) (z := a)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := b) (y := a) (z := e)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_be : Θ b e ↔ Θ zero a :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := a) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := e) (y := a) (z := a)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := b) (z := b)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := a) (y := b) (z := e)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_ce' : Θ c e' ↔ Θ zero d :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := c) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := e') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := c) (z := c)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := d) (y := c) (z := e')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_de' : Θ d e' ↔ Θ zero c :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := d) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := e') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := d) (z := d)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := c) (y := d) (z := e')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_0e : Θ zero e ↔ Θ zero a ∧ Θ zero b :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : a ≤ e) h,
        zero_le_of_zero_rel (by decide : b ≤ e) h⟩,
     fun ⟨ha, hb⟩ ↦ Θ.toPosetCon.trans ha (h_ae.mpr hb)⟩
  have h_0e' : Θ zero e' ↔ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : c ≤ e') h,
        zero_le_of_zero_rel (by decide : d ≤ e') h⟩,
     fun ⟨hc, hd⟩ ↦ Θ.toPosetCon.trans hc (h_ce'.mpr hd)⟩
  have h_cd' : Θ c d' ↔ Θ zero a ∧ Θ zero b :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := c) (y := a) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := a) (z := a)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := c) (y := b) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := b) (z := b)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun hab ↦ minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := c) (z := c)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := e) (y := c) (z := d')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide)) (h_0e.mpr hab)⟩
  have h_dc' : Θ d c' ↔ Θ zero a ∧ Θ zero b :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := d) (y := a) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := a) (z := a)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := d) (y := b) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := b) (z := b)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun hab ↦ minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := d) (z := d)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := e) (y := d) (z := c')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide)) (h_0e.mpr hab)⟩
  have h_ba' : Θ b a' ↔ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := a') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := a') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun hcd ↦ minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := b) (z := b)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := e') (y := b) (z := a')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide)) (h_0e'.mpr hcd)⟩
  have h_ab' : Θ a b' ↔ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := b') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := b') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun hcd ↦ minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := a) (z := a)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := e') (y := a) (z := b')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide)) (h_0e'.mpr hcd)⟩
  have h_ed' : Θ e d' ↔ Θ zero c :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := e) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := e) (z := e)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := c) (y := e) (z := d')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_ec' : Θ e c' ↔ Θ zero d :=
    ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := e) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)),
     minU_eq_of_con Θ
        (minU_singleton (x := zero) (y := e) (z := e)
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))
        (minU_singleton (x := d) (y := e) (z := c')
          (fun t ↦ by simp only [mem_minUpperBounds_iff]; revert t; decide))⟩
  have h_e'b' : Θ e' b' ↔ Θ zero a :=
    ⟨fun h ↦ h_be.mp (Θ.toPosetCon.symm ((compl_rel_iff Θ e' b').mp h)),
     fun h ↦ (compl_rel_iff Θ e' b').mpr (Θ.toPosetCon.symm (h_be.mpr h))⟩
  have h_e'a' : Θ e' a' ↔ Θ zero b :=
    ⟨fun h ↦ h_ae.mp (Θ.toPosetCon.symm ((compl_rel_iff Θ e' a').mp h)),
     fun h ↦ (compl_rel_iff Θ e' a').mpr (Θ.toPosetCon.symm (h_ae.mpr h))⟩
  have h_0c' : Θ zero c' ↔ Θ zero a ∧ Θ zero b ∧ Θ zero d :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : a ≤ c') h,
        zero_le_of_zero_rel (by decide : b ≤ c') h,
        zero_le_of_zero_rel (by decide : d ≤ c') h⟩,
     fun ⟨ha, hb, hd⟩ ↦ Θ.toPosetCon.trans (h_0e.mpr ⟨ha, hb⟩) (h_ec'.mpr hd)⟩
  have h_0d' : Θ zero d' ↔ Θ zero a ∧ Θ zero b ∧ Θ zero c :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : a ≤ d') h,
        zero_le_of_zero_rel (by decide : b ≤ d') h,
        zero_le_of_zero_rel (by decide : c ≤ d') h⟩,
     fun ⟨ha, hb, hc⟩ ↦ Θ.toPosetCon.trans (h_0e.mpr ⟨ha, hb⟩) (h_ed'.mpr hc)⟩
  have h_0a' : Θ zero a' ↔ Θ zero b ∧ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : b ≤ a') h,
        zero_le_of_zero_rel (by decide : c ≤ a') h,
        zero_le_of_zero_rel (by decide : d ≤ a') h⟩,
     fun ⟨hb, hc, hd⟩ ↦ Θ.toPosetCon.trans (h_0e'.mpr ⟨hc, hd⟩) (h_e'a'.mpr hb)⟩
  have h_0b' : Θ zero b' ↔ Θ zero a ∧ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : a ≤ b') h,
        zero_le_of_zero_rel (by decide : c ≤ b') h,
        zero_le_of_zero_rel (by decide : d ≤ b') h⟩,
     fun ⟨ha, hc, hd⟩ ↦ Θ.toPosetCon.trans (h_0e'.mpr ⟨hc, hd⟩) (h_e'b'.mpr ha)⟩
  have h_01 : Θ zero one ↔ Θ zero a ∧ Θ zero b ∧ Θ zero c ∧ Θ zero d :=
    ⟨fun h ↦ ⟨zero_le_of_zero_rel (by decide : a ≤ one) h,
        zero_le_of_zero_rel (by decide : b ≤ one) h,
        zero_le_of_zero_rel (by decide : c ≤ one) h,
        zero_le_of_zero_rel (by decide : d ≤ one) h⟩,
     fun ⟨ha, hb, hc, hd⟩ ↦
        Θ.toPosetCon.trans (h_0c'.mpr ⟨ha, hb, hd⟩) (Θ.toPosetCon.symm (Θ.compl hc))⟩
  have h_ad' : Θ a d' ↔ Θ zero b ∧ Θ zero c :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := b) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := b) (z := b)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun ⟨hb, hc⟩ ↦ Θ.toPosetCon.trans (h_ae.mpr hb) (h_ed'.mpr hc)⟩
  have h_ac' : Θ a c' ↔ Θ zero b ∧ Θ zero d :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := b) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := b) (z := b)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := a) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun ⟨hb, hd⟩ ↦ Θ.toPosetCon.trans (h_ae.mpr hb) (h_ec'.mpr hd)⟩
  have h_bd' : Θ b d' ↔ Θ zero a ∧ Θ zero c :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := a) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := a) (z := a)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := c) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := d') (y := c) (z := c)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun ⟨ha, hc⟩ ↦ Θ.toPosetCon.trans (h_be.mpr ha) (h_ed'.mpr hc)⟩
  have h_bc' : Θ b c' ↔ Θ zero a ∧ Θ zero d :=
    ⟨fun h ↦ ⟨maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := a) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := a) (z := a)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h,
      maxL_eq_of_con Θ
        (maxL_singleton (x := b) (y := d) (z := zero)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide))
        (maxL_singleton (x := c') (y := d) (z := d)
          (fun t ↦ by simp only [mem_maxLowerBounds_iff]; revert t; decide)) h⟩,
     fun ⟨ha, hd⟩ ↦ Θ.toPosetCon.trans (h_be.mpr ha) (h_ec'.mpr hd)⟩
  let hsym {u v : PosetTwelve} : Θ u v ↔ Θ v u :=
    ⟨fun h ↦ Θ.toPosetCon.symm h, fun h ↦ Θ.toPosetCon.symm h⟩
  intro x y hxy
  cases x <;> cases y <;> dsimp only [atomCond]
  all_goals first
    | exact False.elim (by revert hxy; decide)
    | exact iff_of_true (Θ.toPosetCon.refl _) trivial
    | exact Iff.rfl
    | exact h_ae
    | exact h_be
    | exact h_ce'
    | exact h_de'
    | exact h_0e
    | exact h_0e'
    | exact h_cd'
    | exact h_dc'
    | exact h_ba'
    | exact h_ab'
    | exact h_ed'
    | exact h_ec'
    | exact h_e'b'
    | exact h_e'a'
    | exact h_0c'
    | exact h_0d'
    | exact h_0a'
    | exact h_0b'
    | exact h_01
    | exact h_ad'
    | exact h_ac'
    | exact h_bd'
    | exact h_bc'
    | exact (compl_rel_iff Θ _ _).trans hsym
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0e)
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0e')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0c')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0d')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0a')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_0b')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_ad')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_ac')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_bd')
    | exact (compl_rel_iff Θ _ _).trans (hsym.trans h_bc')

private lemma eq_of_zero_atoms_eq (Θ Φ : BooleanPosetCon PosetTwelve)
    (ha : Θ zero a ↔ Φ zero a) (hb : Θ zero b ↔ Φ zero b)
    (hc : Θ zero c ↔ Φ zero c) (hd : Θ zero d ↔ Φ zero d) : Θ = Φ := by
  apply booleanPosetCon_ext_of_le
  intro x y hxy
  rw [pair_iff_atoms Θ x y hxy, pair_iff_atoms Φ x y hxy]
  cases x <;> cases y <;> simp only [atomCond, ha, hb, hc, hd]

/-- Every congruence on the Boolean poset `PosetTwelve` equals one of
`Δ, Θ₃, Θ₄, Θ₅, Θ₆, Θ₇, Θ₈, ∇` (Example 5.3, repaired). -/
theorem booleanPosetCon_eq_cases (Θ : BooleanPosetCon PosetTwelve) :
    Θ = delta ∨ Θ = theta3 ∨ Θ = theta4 ∨ Θ = theta5 ∨
    Θ = theta6 ∨ Θ = theta7 ∨ Θ = theta8 ∨ Θ = nabla := by
  by_cases ha : Θ zero a <;> by_cases hb : Θ zero b <;>
    by_cases hc : Θ zero c <;> by_cases hd : Θ zero d
  all_goals first
    | exact False.elim ((zero_a_imp Θ ha).elim hb hc)
    | exact False.elim ((zero_b_imp Θ hb).elim ha hd)
    | exact False.elim ((zero_c_imp Θ hc).elim ha hd)
    | exact False.elim ((zero_d_imp Θ hd).elim hb hc)
    | exact False.elim ((zero_a_c_imp Θ ha hc).elim hb hd)
    | exact False.elim ((zero_b_d_imp Θ hb hd).elim ha hc)
    | exact Or.inl (eq_of_zero_atoms_eq Θ delta
        (iff_of_false ha (by decide)) (iff_of_false hb (by decide))
        (iff_of_false hc (by decide)) (iff_of_false hd (by decide)))
    | exact Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta3
        (iff_of_true ha (by decide)) (iff_of_true hb (by decide))
        (iff_of_false hc (by decide)) (iff_of_false hd (by decide))))
    | exact Or.inr (Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta4
        (iff_of_false ha (by decide)) (iff_of_false hb (by decide))
        (iff_of_true hc (by decide)) (iff_of_true hd (by decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta5
        (iff_of_true ha (by decide)) (iff_of_true hb (by decide))
        (iff_of_false hc (by decide)) (iff_of_true hd (by decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta6
        (iff_of_true ha (by decide)) (iff_of_true hb (by decide))
        (iff_of_true hc (by decide)) (iff_of_false hd (by decide)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta7
        (iff_of_false ha (by decide)) (iff_of_true hb (by decide))
        (iff_of_true hc (by decide)) (iff_of_true hd (by decide))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_zero_atoms_eq Θ theta8
        (iff_of_true ha (by decide)) (iff_of_false hb (by decide))
        (iff_of_true hc (by decide)) (iff_of_true hd (by decide)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_zero_atoms_eq Θ nabla
        (iff_of_true ha (by decide)) (iff_of_true hb (by decide))
        (iff_of_true hc (by decide)) (iff_of_true hd (by decide)))))))))

/-- Figure 7 Hasse diagram order relations among the congruences on `PosetTwelve`. -/
theorem theta_hasse_relations :
    (delta < theta3 ∧ theta3 < theta5 ∧ theta3 < theta6 ∧
     theta5 < nabla ∧ theta6 < nabla) ∧
    (delta < theta4 ∧ theta4 < theta7 ∧ theta4 < theta8 ∧
     theta7 < nabla ∧ theta8 < nabla) ∧
    (¬ (theta3 ≤ theta4) ∧ ¬ (theta4 ≤ theta3) ∧
     ¬ (theta5 ≤ theta6) ∧ ¬ (theta6 ≤ theta5) ∧ ¬ (theta7 ≤ theta8) ∧ ¬ (theta8 ≤ theta7) ∧
     ¬ (theta5 ≤ theta7) ∧ ¬ (theta7 ≤ theta5) ∧ ¬ (theta5 ≤ theta8) ∧ ¬ (theta8 ≤ theta5) ∧
     ¬ (theta6 ≤ theta7) ∧ ¬ (theta7 ≤ theta6) ∧ ¬ (theta6 ≤ theta8) ∧ ¬ (theta8 ≤ theta6)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta3 zero b)) (by decide)⟩
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta5 zero d)) (by decide)⟩
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta6 zero c)) (by decide)⟩
    | exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero c)) (by decide)⟩
    | exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero d)) (by decide)⟩
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta4 zero c)) (by decide)⟩
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta7 zero b)) (by decide)⟩
    | exact ⟨fun x y h ↦ by cases x <;> cases y <;> revert h <;> decide,
        fun h ↦ absurd (h (by decide : theta8 zero a)) (by decide)⟩
    | exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero a)) (by decide)⟩
    | exact ⟨fun _ _ _ ↦ trivial, fun h ↦ absurd (h (by trivial : nabla zero b)) (by decide)⟩
    | (intro h; first
        | exact absurd (h (x := zero) (y := a) (by decide)) (by decide)
        | exact absurd (h (x := zero) (y := b) (by decide)) (by decide)
        | exact absurd (h (x := zero) (y := c) (by decide)) (by decide)
        | exact absurd (h (x := zero) (y := d) (by decide)) (by decide))

/-- On `PosetTwelve`, `Min U(b, c) = {a', d'}`. -/
theorem minUpperBounds_b_c : minUpperBounds b c = {a', d'} := by
  ext x
  simp only [mem_minUpperBounds_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- On `PosetTwelve`, `d' ∈ U(c) \ [b', 1]`. -/
theorem d'_mem_upperBounds_c_sdiff_Ici_b' : d' ∈ upperBounds {c} \ Set.Ici b' := by
  simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_Ici]
  decide

/-- On `PosetTwelve`, `e' ∈ U(c) \ [b', 1]`. -/
theorem e'_mem_upperBounds_c_sdiff_Ici_b' : e' ∈ upperBounds {c} \ Set.Ici b' := by
  simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq, Set.mem_Ici]
  decide

/-- On `PosetTwelve`, `a' ∨ d' = 1`. -/
theorem isLUB_a'_d'_one : IsLUB {a', d'} one := by
  simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
  revert z hz1 hz2
  decide

/-- On `PosetTwelve`, `d' ∨ e' = 1`. -/
theorem isLUB_d'_e'_one : IsLUB {d', e'} one := by
  simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
  revert z hz1 hz2
  decide

/-- Neither `[b', 1]` nor `[c', 1]` is the kernel of a congruence on `PosetTwelve` (Lemma 5.4). -/
theorem not_ker_eq_Ici :
    (¬ ∃ Θ : BooleanPosetCon PosetTwelve, Θ.ker = Set.Ici b') ∧
    (¬ ∃ Θ : BooleanPosetCon PosetTwelve, Θ.ker = Set.Ici c') := by
  refine ⟨?_, ?_⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds
    refine ⟨c, fun x hx ↦ ?_⟩
    change x ∈ minUpperBounds b c at hx
    rw [minUpperBounds_b_c, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨d', d'_mem_upperBounds_c_sdiff_Ici_b', isLUB_a'_d'_one⟩
    · exact ⟨e', e'_mem_upperBounds_c_sdiff_Ici_b', isLUB_d'_e'_one⟩
  · apply not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds
    refine ⟨b, fun x hx ↦ ?_⟩
    change x ∈ minUpperBounds c b at hx
    rw [minUpperBounds_comm, minUpperBounds_b_c, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨e,
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        ?_⟩
      simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
      revert z hz1 hz2; decide
    · refine ⟨a',
        by simp only [Set.mem_sdiff, mem_upperBounds, Set.mem_singleton_iff, forall_eq,
          Set.mem_Ici]; decide,
        ?_⟩
      simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.mem_insert_iff,
        Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      refine ⟨⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
      revert z hz1 hz2; decide

/-- Remark 5.6 (non-permutability): `PosetTwelve` is not congruence permutable, since
`(a, c) ∈ Θ₃ ○ Θ₄` via `0`, whereas `(a, c) ∉ Θ₄ ○ Θ₃`. -/
theorem not_congruence_permutable :
    (theta3 a zero ∧ theta4 zero c) ∧
    ¬ ∃ x : PosetTwelve, theta4 a x ∧ theta3 x c := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨x, hx1, hx2⟩
  cases x <;> revert hx1 hx2 <;> decide

/-- Remark 5.6 (congruence regularity of `PosetTwelve`): no two distinct congruences on
`PosetTwelve` share a congruence class. -/
theorem congruence_regular :
    ∀ Θ Φ : BooleanPosetCon PosetTwelve,
      (∃ x : PosetTwelve, Θ.eqClass x = Φ.eqClass x) → Θ = Φ := by
  intro Θ Φ ⟨x, hx⟩
  have hrel : ∀ y : PosetTwelve, Θ x y ↔ Φ x y := fun y ↦ by
    change y ∈ Θ.eqClass x ↔ y ∈ Φ.eqClass x
    rw [hx]
  clear hx
  rcases booleanPosetCon_eq_cases Θ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases booleanPosetCon_eq_cases Φ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact False.elim (by revert x hrel; decide)

/-- Remark 5.6 (non-uniformity): `PosetTwelve` is not congruence uniform, since `Θ₃` and `Θ₄`
have congruence classes of cardinalities `4` and `2`. -/
theorem not_congruence_uniform :
    (theta3.eqClass zero = ({zero, a, b, e} : Finset PosetTwelve) ∧
     theta3.eqClass c = ({c, d'} : Finset PosetTwelve) ∧
     ({zero, a, b, e} : Finset PosetTwelve).card = 4 ∧
     ({c, d'} : Finset PosetTwelve).card = 2) ∧
    (theta4.eqClass zero = ({zero, c, d, e'} : Finset PosetTwelve) ∧
     theta4.eqClass b = ({b, a'} : Finset PosetTwelve) ∧
     ({zero, c, d, e'} : Finset PosetTwelve).card = 4 ∧
     ({b, a'} : Finset PosetTwelve).card = 2) := by
  refine ⟨⟨?_, ?_, by decide, by decide⟩, ⟨?_, ?_, by decide, by decide⟩⟩
  · ext x
    simp only [BooleanPosetCon.mem_eqClass_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide
  · ext x
    simp only [BooleanPosetCon.mem_eqClass_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide
  · ext x
    simp only [BooleanPosetCon.mem_eqClass_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide
  · ext x
    simp only [BooleanPosetCon.mem_eqClass_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    cases x <;> decide

/-- Remark 5.6 (non-representable principal filter): `[b', 1]` is not the kernel of any congruence
on `PosetTwelve`. -/
theorem exists_filter_not_ker :
    ¬ ∃ Θ : BooleanPosetCon PosetTwelve, Θ.ker = Set.Ici b' :=
  not_ker_eq_Ici.1

/-- Remark 5.9 (first assertion): the pairs `(x, y)` with `x ≤ y` in `PosetTwelve` for which
`x ∨ y'` is undefined equal `({a, b} × {c', d'}) ∪ ({c, d} × {a', b'})`. -/
theorem not_isLUB_compl_eq :
    {p : PosetTwelve × PosetTwelve | p.1 ≤ p.2 ∧ ¬ ∃ m : PosetTwelve, IsLUB {p.1, p.2ᶜ} m} =
      ({a, b} : Set PosetTwelve) ×ˢ ({c', d'} : Set PosetTwelve) ∪
      ({c, d} : Set PosetTwelve) ×ˢ ({a', b'} : Set PosetTwelve) := by
  have hlub_iff : ∀ u v : PosetTwelve,
      (∃ m : PosetTwelve, IsLUB {u, v} m) ↔
        ([zero, a, b, c, d, e, e', d', c', b', a', one].any fun m ↦
          decide ((u ≤ m ∧ v ≤ m) ∧ ∀ z : PosetTwelve, u ≤ z ∧ v ≤ z → m ≤ z)) = true := by
    intro u v
    simp only [List.any_eq_true, decide_eq_true_eq, IsLUB, IsLeast, mem_upperBounds,
      mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by cases m <;> simp, hm⟩
    · rintro ⟨m, _, hm⟩
      exact ⟨m, hm⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, hlub_iff, Set.mem_union, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases x <;> cases y <;> decide

/-- Remark 5.9 (second assertion): `LU(x, y') ∩ [1]Θ ≠ ∅` for every `Θ ∈ Con PosetTwelve` and
every `(x, y) ∈ Θ` with `x ≤ y`. -/
theorem lowerBounds_upperBounds_compl_inter_ker_nonempty
    (Θ : BooleanPosetCon PosetTwelve) (x y : PosetTwelve) (hxy : x ≤ y) (hΘ : Θ x y) :
    (lowerBounds (upperBounds {x, yᶜ}) ∩ Θ.ker).Nonempty := by
  have h_mem_iff : ∀ (Φ : BooleanPosetCon PosetTwelve) [DecidableRel Φ.r] (u v : PosetTwelve),
      (lowerBounds (upperBounds {u, vᶜ}) ∩ Φ.ker).Nonempty ↔
        ([zero, a, b, c, d, e, e', d', c', b', a', one].any fun z ↦
          decide ((∀ w : PosetTwelve, u ≤ w ∧ vᶜ ≤ w → z ≤ w) ∧ Φ.r ⊤ z)) = true := by
    intro Φ _ u v
    simp only [Set.Nonempty, Set.mem_inter_iff, mem_lowerBounds, mem_upperBounds,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      BooleanPosetCon.mem_ker_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by cases z <;> simp, hz⟩
    · rintro ⟨z, _, hz⟩
      exact ⟨z, hz⟩
  rcases booleanPosetCon_eq_cases Θ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [h_mem_iff]
    cases x <;> cases y <;> revert hxy hΘ <;> decide

end PosetTwelve

end Papers.arxiv_2503_17433
