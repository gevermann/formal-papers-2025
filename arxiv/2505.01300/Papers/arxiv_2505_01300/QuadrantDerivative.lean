module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.JointDerivative

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Coordinate Reflections and Quadrant Joint Derivatives

This module develops coordinate reflection bridges `quadrantReflect` and `quadrantSign` together
with quadrant joint derivatives `HasQuadrantJointDerivAt`, `QuadrantJointDifferentiableAt`, and
`quadrantJointDeriv`. It reduces differentiation in an arbitrary quadrant `ε : Fin n → Bool` to
positive-quadrant differentiation of the signed reflected function.

## Main declarations

* `Papers.arxiv_2505_01300.quadrantReflect`, `Papers.arxiv_2505_01300.quadrantSign`,
  `Papers.arxiv_2505_01300.measurePreserving_quadrantReflect`,
  `Papers.arxiv_2505_01300.jointIncrement_comp_quadrantReflect`,
  `Papers.arxiv_2505_01300.isJointMonotoneOn_quadrantReflect_Icc`.
* `Papers.arxiv_2505_01300.HasQuadrantJointDerivAt`,
  `Papers.arxiv_2505_01300.QuadrantJointDifferentiableAt`,
  `Papers.arxiv_2505_01300.quadrantJointDeriv`.
* `Papers.arxiv_2505_01300.hasQuadrantJointDerivAt_iff_hasJointDerivAt`,
  `Papers.arxiv_2505_01300.quadrantJointDeriv_eq_jointDeriv`.

## Source correspondence

Formalized from `main.tex` (Section 1, Definition 1.6 at
lines 124–130, and reflection reduction for Section 2.2 at lines 497–572).
-/

public section

open Filter Set MeasureTheory
open scoped Topology Function

namespace Papers.arxiv_2505_01300

section QuadrantJointDeriv

variable {n : ℕ}

/-! ### Coordinate reflection bridge and quadrant joint derivatives -/

/-- Coordinate reflection across the axes where `ε i = false`. -/
def quadrantReflect (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if ε i then x i else -x i

/-- Sign `(-1) ^ #{i | !ε i}` associated to a quadrant reflection `ε`. -/
def quadrantSign (ε : Fin n → Bool) : ℝ :=
  (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ !ε i).card

@[simp, grind =]
theorem quadrantReflect_apply (ε : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) :
    quadrantReflect ε x i = if ε i then x i else -x i := by
  rw [quadrantReflect]

@[simp]
theorem quadrantReflect_quadrantReflect (ε : Fin n → Bool) (x : Fin n → ℝ) :
    quadrantReflect ε (quadrantReflect ε x) = x := by ext i; cases hε : ε i <;> simp [hε]

/-- `quadrantReflect ε` is an involution on `Fin n → ℝ`. -/
theorem quadrantReflect_involutive (ε : Fin n → Bool) :
    Function.Involutive (quadrantReflect ε) :=
  quadrantReflect_quadrantReflect ε

@[simp]
theorem quadrantReflect_true (x : Fin n → ℝ) : quadrantReflect (fun _ ↦ true) x = x := by
  ext i; simp

theorem quadrantSign_def (ε : Fin n → Bool) :
    quadrantSign ε = (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ !ε i).card := by
  rw [quadrantSign]

@[simp]
theorem quadrantSign_true (n : ℕ) : quadrantSign (fun _ : Fin n ↦ true) = 1 := by
  simp [quadrantSign]

@[simp]
theorem quadrantSign_mul_self (ε : Fin n → Bool) : quadrantSign ε * quadrantSign ε = 1 := by
  rw [quadrantSign, ← pow_add, ← two_mul, pow_mul]; simp

@[simp]
theorem quadrantSign_sq (ε : Fin n → Bool) : quadrantSign ε ^ 2 = 1 := by
  rw [sq, quadrantSign_mul_self]

/-- `quadrantSign ε` is nonzero. -/
theorem quadrantSign_ne_zero (ε : Fin n → Bool) : quadrantSign ε ≠ 0 := by simp [quadrantSign]

@[simp]
theorem abs_quadrantSign (ε : Fin n → Bool) : |quadrantSign ε| = 1 := by simp [quadrantSign]

/-- Characterization of `quadrantReflect ε x` lying in the reflected closed rectangle. -/
theorem quadrantReflect_mem_Icc_iff (ε : Fin n → Bool) (a b x : Fin n → ℝ) :
    quadrantReflect ε x ∈
        Icc (fun i ↦ if ε i then a i else -b i) (fun i ↦ if ε i then b i else -a i) ↔
      x ∈ Icc a b := by
  simp only [mem_Icc, Pi.le_def, quadrantReflect_apply]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    have h₁i := h₁ i <;> have h₂i := h₂ i <;>
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at h₁i h₂i ⊢ <;> linarith

/-- Characterization of `quadrantReflect ε x` lying in the interior of the reflected closed
rectangle. -/
theorem quadrantReflect_mem_interior_Icc_iff (ε : Fin n → Bool) (a b x : Fin n → ℝ) :
    quadrantReflect ε x ∈ interior
        (Icc (fun i ↦ if ε i then a i else -b i) (fun i ↦ if ε i then b i else -a i)) ↔
      x ∈ interior (Icc a b) := by
  rw [← pi_univ_Icc, ← pi_univ_Icc, interior_pi_set Set.finite_univ,
    interior_pi_set Set.finite_univ]
  simp only [mem_univ_pi, interior_Icc, mem_Ioo, quadrantReflect_apply]
  constructor <;> intro h i <;> have hi := h i <;>
    cases hε : ε i <;> simp only [hε, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
    exact ⟨by linarith, by linarith⟩

/-- `quadrantReflect ε` preserves Lebesgue measure `volume` on `Fin n → ℝ`. -/
theorem measurePreserving_quadrantReflect (ε : Fin n → Bool) :
    MeasurePreserving (quadrantReflect ε) volume volume := by
  have hcoord : ∀ i : Fin n,
      MeasurePreserving (fun t : ℝ ↦ if ε i then t else -t) volume volume := fun i ↦ by
    cases hε : ε i
    · simpa [hε] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · convert MeasurePreserving.id (volume : Measure ℝ); simp
  convert volume_preserving_pi hcoord
  rfl

/-- Composition of `f` with `quadrantReflect ε` transforms `jointIncrement` by `quadrantSign ε`
and reflects the endpoints. -/
theorem jointIncrement_comp_quadrantReflect (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (a b : Fin n → ℝ) :
    jointIncrement (fun y ↦ f (quadrantReflect ε y)) a b =
      quadrantSign ε *
        jointIncrement f (fun i ↦ if ε i then a i else -b i)
          (fun i ↦ if ε i then b i else -a i) := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ !ε i
  rw [jointIncrement_def, jointIncrement_def, quadrantSign, Finset.mul_sum]
  refine Fintype.sum_equiv
    { toFun := fun s ↦ symmDiff s F, invFun := fun s ↦ symmDiff s F,
      left_inv := fun s ↦ symmDiff_symmDiff_cancel_right F s,
      right_inv := fun s ↦ symmDiff_symmDiff_cancel_right F s } _ _ fun s ↦ ?_
  have hpt : quadrantReflect ε (fun i ↦ if i ∈ s then b i else a i) =
      fun i ↦ if i ∈ symmDiff s F then (if ε i then b i else -a i)
        else (if ε i then a i else -b i) := by
    ext i; cases hε : ε i <;> by_cases his : i ∈ s <;> simp [F, hε, his, Finset.mem_symmDiff]
  have hcard : (symmDiff s F).card + 2 * (s ∩ F).card = s.card + F.card := by
    have hcs := Finset.card_sdiff_add_card_inter s F
    have hcF := Finset.card_sdiff_add_card_inter F s
    rw [Finset.inter_comm F s] at hcF
    have hcsd : (symmDiff s F).card = (s \ F).card + (F \ s).card :=
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff
    omega
  have hsign : (-1 : ℝ) ^ (n + s.card) =
      (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ (n + (symmDiff s F).card) := by
    have hsq : (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hpow : (-1 : ℝ) ^ (n + s.card + F.card) = (-1 : ℝ) ^ (n + (symmDiff s F).card) := by
      rw [show n + s.card + F.card = n + (symmDiff s F).card + 2 * (s ∩ F).card by omega,
        pow_add, pow_mul]; simp
    calc (-1 : ℝ) ^ (n + s.card)
        = (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ (n + s.card) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ (n + s.card + F.card) := by
        rw [mul_assoc, ← pow_add, add_comm F.card]
      _ = (-1 : ℝ) ^ F.card * (-1 : ℝ) ^ (n + (symmDiff s F).card) := by rw [hpow]
  change (-1 : ℝ) ^ (n + s.card) * f (quadrantReflect ε (fun i ↦ if i ∈ s then b i else a i)) =
    (-1 : ℝ) ^ F.card * ((-1 : ℝ) ^ (n + (symmDiff s F).card) *
      f (fun i ↦ if i ∈ symmDiff s F then (if ε i then b i else -a i)
        else (if ε i then a i else -b i)))
  rw [hpt, hsign, mul_assoc]

/-- Signed reflection of `f` cancels `quadrantSign ε` in `jointIncrement`. -/
theorem jointIncrement_quadrantSign_comp_quadrantReflect (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (a b : Fin n → ℝ) :
    jointIncrement (fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) a b =
      jointIncrement f (fun i ↦ if ε i then a i else -b i)
        (fun i ↦ if ε i then b i else -a i) := by
  have hsmul : (fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) =
      quadrantSign ε • (fun y ↦ f (quadrantReflect ε y)) := rfl
  rw [hsmul, jointIncrement_smul, jointIncrement_comp_quadrantReflect, ← mul_assoc,
    quadrantSign_mul_self, one_mul]

/-- Exact equality between a quadrant cube increment of `f` at `x` and the positive-quadrant
cube increment of the signed reflected function at `quadrantReflect ε x`. -/
theorem jointIncrement_quadrant_eq (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) (h : ℝ) :
    jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) =
      jointIncrement (fun y ↦ quadrantSign ε * f (quadrantReflect ε y))
        (quadrantReflect ε x) (quadrantReflect ε x + fun _ ↦ h) := by
  rw [jointIncrement_quadrantSign_comp_quadrantReflect]
  congr 1
  · ext i; by_cases hε : ε i
    · simp [hε]
    · simp [hε]; ring
  · ext i; by_cases hε : ε i <;> simp [hε]

/-- Coordinate reflection preserves joint monotonicity on closed rectangles. -/
theorem isJointMonotoneOn_quadrantReflect_Icc {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointMonotoneOn f (Icc a b)) (ε : Fin n → Bool) :
    IsJointMonotoneOn (fun y ↦ quadrantSign ε * f (quadrantReflect ε y))
      (Icc (fun i ↦ if ε i then a i else -b i) (fun i ↦ if ε i then b i else -a i)) := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  rw [jointIncrement_quadrantSign_comp_quadrantReflect]
  have hmem : ∀ w z, w ∈ Icc (fun i ↦ if ε i then a i else -b i)
        (fun i ↦ if ε i then b i else -a i) →
      z ∈ Icc (fun i ↦ if ε i then a i else -b i) (fun i ↦ if ε i then b i else -a i) →
      (fun i ↦ if ε i then w i else -z i) ∈ Icc a b := by
    intro w z hw hz
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> cases hε : ε i
    · have h := hz.2 i; simp only [hε, Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
    · simpa [hε] using hw.1 i
    · have h := hz.1 i; simp only [hε, Bool.false_eq_true, ↓reduceIte] at h ⊢; linarith
    · simpa [hε] using hw.2 i
  have huv' : (fun i ↦ if ε i then u i else -v i) ≤ (fun i ↦ if ε i then v i else -u i) :=
    fun i ↦ by cases hε : ε i <;> simp [hε, huv i]
  exact hf.nonneg (hmem u v hu hv) (hmem v u hv hu) huv'

/-- `f` has joint derivative `d` in quadrant `ε` at `x`. -/
def HasQuadrantJointDerivAt (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (d : ℝ) (x : Fin n → ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n)
    (𝓝[>] (0 : ℝ)) (𝓝 d)

theorem hasQuadrantJointDerivAt_def (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (d : ℝ) (x : Fin n → ℝ) :
    HasQuadrantJointDerivAt f ε d x ↔
      Tendsto (fun h : ℝ ↦ jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n)
        (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

@[simp, grind =]
theorem hasQuadrantJointDerivAt_iff (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (d : ℝ) (x : Fin n → ℝ) :
    HasQuadrantJointDerivAt f ε d x ↔
      Tendsto (fun h : ℝ ↦ jointIncrement f (quadrantLower x ε h) (quadrantUpper x ε h) / h ^ n)
        (𝓝[>] (0 : ℝ)) (𝓝 d) := Iff.rfl

/-- Equivalence between `HasQuadrantJointDerivAt` and `HasJointDerivAt` of the signed reflected
function. -/
theorem hasQuadrantJointDerivAt_iff_hasJointDerivAt (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (d : ℝ) (x : Fin n → ℝ) :
    HasQuadrantJointDerivAt f ε d x ↔
      HasJointDerivAt (fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) d
        (quadrantReflect ε x) := by
  simp only [HasQuadrantJointDerivAt, hasJointDerivAt_iff, jointIncrement_quadrant_eq]

/-- In the positive quadrant `fun _ ↦ true`, `HasQuadrantJointDerivAt` coincides with
`HasJointDerivAt`. -/
theorem hasQuadrantJointDerivAt_true_iff (f : (Fin n → ℝ) → ℝ) (d : ℝ) (x : Fin n → ℝ) :
    HasQuadrantJointDerivAt f (fun _ ↦ true) d x ↔ HasJointDerivAt f d x := by
  simp [HasQuadrantJointDerivAt, hasJointDerivAt_iff]

/-- `f` is quadrant jointly differentiable in quadrant `ε` at `x`. -/
def QuadrantJointDifferentiableAt (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) : Prop := ∃ d, HasQuadrantJointDerivAt f ε d x

theorem quadrantJointDifferentiableAt_def (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) :
    QuadrantJointDifferentiableAt f ε x ↔ ∃ d, HasQuadrantJointDerivAt f ε d x := Iff.rfl

@[simp, grind =]
theorem quadrantJointDifferentiableAt_iff (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) :
    QuadrantJointDifferentiableAt f ε x ↔ ∃ d, HasQuadrantJointDerivAt f ε d x := Iff.rfl

/-- Equivalence between `QuadrantJointDifferentiableAt` and `JointDifferentiableAt` of the
signed reflected function. -/
theorem quadrantJointDifferentiableAt_iff_jointDifferentiableAt (f : (Fin n → ℝ) → ℝ)
    (ε : Fin n → Bool) (x : Fin n → ℝ) :
    QuadrantJointDifferentiableAt f ε x ↔
      JointDifferentiableAt (fun y ↦ quadrantSign ε * f (quadrantReflect ε y))
        (quadrantReflect ε x) := by
  simp only [QuadrantJointDifferentiableAt, jointDifferentiableAt_iff,
    hasQuadrantJointDerivAt_iff_hasJointDerivAt]

/-- In the positive quadrant `fun _ ↦ true`, `QuadrantJointDifferentiableAt` coincides with
`JointDifferentiableAt`. -/
theorem quadrantJointDifferentiableAt_true_iff (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    QuadrantJointDifferentiableAt f (fun _ ↦ true) x ↔ JointDifferentiableAt f x := by
  simp [QuadrantJointDifferentiableAt, jointDifferentiableAt_iff]

/-- The `ε`-quadrant joint derivative of `f` at `x`, defaulting to `0` when not differentiable. -/
noncomputable def quadrantJointDeriv (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) : ℝ := by
  classical exact if h : QuadrantJointDifferentiableAt f ε x then h.choose else 0

/-- Uniqueness of the `ε`-quadrant joint derivative at `x`. -/
theorem HasQuadrantJointDerivAt.unique {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool} {d₁ d₂ : ℝ}
    {x : Fin n → ℝ} (hf₁ : HasQuadrantJointDerivAt f ε d₁ x)
    (hf₂ : HasQuadrantJointDerivAt f ε d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique hf₁ hf₂

/-- `HasQuadrantJointDerivAt` implies `QuadrantJointDifferentiableAt`. -/
theorem HasQuadrantJointDerivAt.quadrantJointDifferentiableAt {f : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {d : ℝ} {x : Fin n → ℝ} (hf : HasQuadrantJointDerivAt f ε d x) :
    QuadrantJointDifferentiableAt f ε x := ⟨d, hf⟩

/-- A function quadrant jointly differentiable at `x` has quadrant joint derivative
`quadrantJointDeriv f ε x`. -/
theorem QuadrantJointDifferentiableAt.hasQuadrantJointDerivAt {f : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x) :
    HasQuadrantJointDerivAt f ε (quadrantJointDeriv f ε x) x := by
  classical
  have h : ∃ d, HasQuadrantJointDerivAt f ε d x := hf
  rw [quadrantJointDeriv, dite_eq_left hf]
  exact h.choose_spec

/-- If `HasQuadrantJointDerivAt f ε d x`, then `quadrantJointDeriv f ε x = d`. -/
theorem HasQuadrantJointDerivAt.quadrantJointDeriv_eq {f : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {d : ℝ} {x : Fin n → ℝ} (hf : HasQuadrantJointDerivAt f ε d x) :
    quadrantJointDeriv f ε x = d :=
  hf.quadrantJointDifferentiableAt.hasQuadrantJointDerivAt.unique hf

/-- At points where `f` is not `ε`-quadrant differentiable, `quadrantJointDeriv f ε x = 0`. -/
theorem quadrantJointDeriv_zero_of_not_quadrantJointDifferentiableAt
    {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool} {x : Fin n → ℝ}
    (hf : ¬QuadrantJointDifferentiableAt f ε x) : quadrantJointDeriv f ε x = 0 := by
  classical rw [quadrantJointDeriv, dite_eq_right hf]

/-- `quadrantJointDeriv` equals `jointDeriv` of the signed reflected function. -/
theorem quadrantJointDeriv_eq_jointDeriv (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) :
    quadrantJointDeriv f ε x =
      jointDeriv (fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) (quadrantReflect ε x) := by
  by_cases hf : QuadrantJointDifferentiableAt f ε x
  · exact ((hasQuadrantJointDerivAt_iff_hasJointDerivAt f ε _ x).mp
      hf.hasQuadrantJointDerivAt).jointDeriv_eq.symm
  · have hns := (quadrantJointDifferentiableAt_iff_jointDifferentiableAt f ε x).not.mp hf
    rw [quadrantJointDeriv_zero_of_not_quadrantJointDifferentiableAt hf,
      jointDeriv_zero_of_not_jointDifferentiableAt hns]

@[simp]
theorem quadrantJointDeriv_true (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    quadrantJointDeriv f (fun _ ↦ true) x = jointDeriv f x := by
  simp [quadrantJointDeriv_eq_jointDeriv]

/-- Quadrant joint derivatives add under pointwise addition. -/
theorem HasQuadrantJointDerivAt.add {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {d₁ d₂ : ℝ} {x : Fin n → ℝ}
    (hf : HasQuadrantJointDerivAt f ε d₁ x) (hg : HasQuadrantJointDerivAt g ε d₂ x) :
    HasQuadrantJointDerivAt (f + g) ε (d₁ + d₂) x := by
  simpa only [HasQuadrantJointDerivAt, jointIncrement_add, add_div] using Filter.Tendsto.add hf hg

/-- Quadrant joint derivatives subtract under pointwise subtraction. -/
theorem HasQuadrantJointDerivAt.sub {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {d₁ d₂ : ℝ} {x : Fin n → ℝ}
    (hf : HasQuadrantJointDerivAt f ε d₁ x) (hg : HasQuadrantJointDerivAt g ε d₂ x) :
    HasQuadrantJointDerivAt (f - g) ε (d₁ - d₂) x := by
  simpa only [HasQuadrantJointDerivAt, jointIncrement_sub, sub_div] using Filter.Tendsto.sub hf hg

/-- Negation negates quadrant joint derivatives. -/
theorem HasQuadrantJointDerivAt.neg {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {d : ℝ} {x : Fin n → ℝ} (hf : HasQuadrantJointDerivAt f ε d x) :
    HasQuadrantJointDerivAt (-f) ε (-d) x := by
  simpa only [HasQuadrantJointDerivAt, jointIncrement_neg, neg_div] using Filter.Tendsto.neg hf

/-- Scalar multiplication scales quadrant joint derivatives. -/
theorem HasQuadrantJointDerivAt.smul {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {d : ℝ} {x : Fin n → ℝ} (hf : HasQuadrantJointDerivAt f ε d x) (c : ℝ) :
    HasQuadrantJointDerivAt (c • f) ε (c * d) x := by
  simpa only [HasQuadrantJointDerivAt, jointIncrement_smul, mul_div_assoc] using hf.const_mul c

/-- Constant functions have quadrant joint derivative `0` when `0 < n`. -/
theorem HasQuadrantJointDerivAt.const (hn : 0 < n) (c : ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) : HasQuadrantJointDerivAt (fun _ ↦ c) ε 0 x := by
  simpa only [HasQuadrantJointDerivAt, jointIncrement_const hn, zero_div] using tendsto_const_nhds

/-- Quadrant joint derivative of a jointly monotone function is nonnegative at interior points. -/
theorem HasQuadrantJointDerivAt.nonneg_of_isJointMonotoneOn {f : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {d : ℝ} {x : Fin n → ℝ} {s : Set (Fin n → ℝ)}
    (hd : HasQuadrantJointDerivAt f ε d x) (hf : IsJointMonotoneOn f s) (hx : x ∈ interior s) :
    0 ≤ d := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hsub := (quadrant_Icc_subset_ball x ε hh.1 hh.2).trans hball
  have hle := quadrantLower_le_quadrantUpper x ε hh.1.le
  exact div_nonneg (hf.nonneg (hsub (left_mem_Icc.mpr hle)) (hsub (right_mem_Icc.mpr hle)) hle)
    (pow_pos hh.1 n).le

/-- Local equality on a neighborhood preserves `HasQuadrantJointDerivAt`. -/
theorem HasQuadrantJointDerivAt.congr_of_eqOn {f g : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {d : ℝ} {x : Fin n → ℝ} {s : Set (Fin n → ℝ)}
    (hf : HasQuadrantJointDerivAt f ε d x) (hfg : EqOn f g s) (hx : x ∈ interior s) :
    HasQuadrantJointDerivAt g ε d x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hsub := (quadrant_Icc_subset_ball x ε hh.1 hh.2).trans hball
  rw [jointIncrement_congr (quadrantLower_le_quadrantUpper x ε hh.1.le) (hfg.mono hsub)]

/-- Sum of `ε`-quadrant differentiable functions is `ε`-quadrant differentiable. -/
theorem QuadrantJointDifferentiableAt.add {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x)
    (hg : QuadrantJointDifferentiableAt g ε x) :
    QuadrantJointDifferentiableAt (f + g) ε x :=
  (hf.hasQuadrantJointDerivAt.add hg.hasQuadrantJointDerivAt).quadrantJointDifferentiableAt

/-- Difference of `ε`-quadrant differentiable functions is `ε`-quadrant differentiable. -/
theorem QuadrantJointDifferentiableAt.sub {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x)
    (hg : QuadrantJointDifferentiableAt g ε x) :
    QuadrantJointDifferentiableAt (f - g) ε x :=
  (hf.hasQuadrantJointDerivAt.sub hg.hasQuadrantJointDerivAt).quadrantJointDifferentiableAt

/-- Negation preserves `ε`-quadrant differentiability. -/
theorem QuadrantJointDifferentiableAt.neg {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x) :
    QuadrantJointDifferentiableAt (-f) ε x :=
  hf.hasQuadrantJointDerivAt.neg.quadrantJointDifferentiableAt

/-- Scalar multiplication preserves `ε`-quadrant differentiability. -/
theorem QuadrantJointDifferentiableAt.smul {f : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x) (c : ℝ) :
    QuadrantJointDifferentiableAt (c • f) ε x :=
  (hf.hasQuadrantJointDerivAt.smul c).quadrantJointDifferentiableAt

/-- Constant functions are `ε`-quadrant differentiable when `0 < n`. -/
theorem QuadrantJointDifferentiableAt.const (hn : 0 < n) (c : ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) : QuadrantJointDifferentiableAt (fun _ ↦ c) ε x :=
  (HasQuadrantJointDerivAt.const hn c ε x).quadrantJointDifferentiableAt

/-- Local equality on a neighborhood preserves `QuadrantJointDifferentiableAt`. -/
theorem QuadrantJointDifferentiableAt.congr_of_eqOn {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {s : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x)
    (hfg : EqOn f g s) (hx : x ∈ interior s) : QuadrantJointDifferentiableAt g ε x :=
  (hf.hasQuadrantJointDerivAt.congr_of_eqOn hfg hx).quadrantJointDifferentiableAt

/-- `quadrantJointDeriv` is additive on `ε`-quadrant differentiable functions. -/
theorem quadrantJointDeriv_add {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x)
    (hg : QuadrantJointDifferentiableAt g ε x) :
    quadrantJointDeriv (f + g) ε x = quadrantJointDeriv f ε x + quadrantJointDeriv g ε x :=
  (hf.hasQuadrantJointDerivAt.add hg.hasQuadrantJointDerivAt).quadrantJointDeriv_eq

/-- `quadrantJointDeriv` distributes over subtraction on `ε`-quadrant differentiable functions. -/
theorem quadrantJointDeriv_sub {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {x : Fin n → ℝ} (hf : QuadrantJointDifferentiableAt f ε x)
    (hg : QuadrantJointDifferentiableAt g ε x) :
    quadrantJointDeriv (f - g) ε x = quadrantJointDeriv f ε x - quadrantJointDeriv g ε x :=
  (hf.hasQuadrantJointDerivAt.sub hg.hasQuadrantJointDerivAt).quadrantJointDeriv_eq

@[simp]
theorem quadrantJointDeriv_neg (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool) (x : Fin n → ℝ) :
    quadrantJointDeriv (-f) ε x = -quadrantJointDeriv f ε x := by
  have hfun : (fun y ↦ quadrantSign ε * (-f) (quadrantReflect ε y)) =
      -(fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) := by ext y; simp
  rw [quadrantJointDeriv_eq_jointDeriv, quadrantJointDeriv_eq_jointDeriv, hfun, jointDeriv_neg]

@[simp]
theorem quadrantJointDeriv_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (ε : Fin n → Bool)
    (x : Fin n → ℝ) : quadrantJointDeriv (c • f) ε x = c * quadrantJointDeriv f ε x := by
  have hfun : (fun y ↦ quadrantSign ε * (c • f) (quadrantReflect ε y)) =
      c • (fun y ↦ quadrantSign ε * f (quadrantReflect ε y)) := by ext y; simp [mul_left_comm]
  rw [quadrantJointDeriv_eq_jointDeriv, quadrantJointDeriv_eq_jointDeriv, hfun, jointDeriv_smul]

@[simp]
theorem quadrantJointDeriv_const (hn : 0 < n) (c : ℝ) (ε : Fin n → Bool) (x : Fin n → ℝ) :
    quadrantJointDeriv (fun _ ↦ c) ε x = 0 :=
  (HasQuadrantJointDerivAt.const hn c ε x).quadrantJointDeriv_eq

/-- `quadrantJointDeriv` agrees for functions coinciding on a neighborhood of `x`. -/
theorem quadrantJointDeriv_congr_of_eqOn {f g : (Fin n → ℝ) → ℝ} {ε : Fin n → Bool}
    {s : Set (Fin n → ℝ)} (hfg : EqOn f g s) {x : Fin n → ℝ} (hx : x ∈ interior s) :
    quadrantJointDeriv f ε x = quadrantJointDeriv g ε x := by
  by_cases hf : QuadrantJointDifferentiableAt f ε x
  · exact (hf.hasQuadrantJointDerivAt.congr_of_eqOn hfg hx).quadrantJointDeriv_eq.symm
  · have hg : ¬QuadrantJointDifferentiableAt g ε x :=
      fun ⟨d, hd⟩ ↦ hf ⟨d, hd.congr_of_eqOn hfg.symm hx⟩
    rw [quadrantJointDeriv_zero_of_not_quadrantJointDifferentiableAt hf,
      quadrantJointDeriv_zero_of_not_quadrantJointDifferentiableAt hg]

/-- `quadrantJointDeriv` of a jointly monotone function is nonnegative at interior points. -/
theorem quadrantJointDeriv_nonneg_of_isJointMonotoneOn {f : (Fin n → ℝ) → ℝ}
    {ε : Fin n → Bool} {s : Set (Fin n → ℝ)} (hf : IsJointMonotoneOn f s) {x : Fin n → ℝ}
    (hx : x ∈ interior s) : 0 ≤ quadrantJointDeriv f ε x := by
  by_cases hd : QuadrantJointDifferentiableAt f ε x
  · exact hd.hasQuadrantJointDerivAt.nonneg_of_isJointMonotoneOn hf hx
  · rw [quadrantJointDeriv_zero_of_not_quadrantJointDifferentiableAt hd]

end QuadrantJointDeriv

end Papers.arxiv_2505_01300
