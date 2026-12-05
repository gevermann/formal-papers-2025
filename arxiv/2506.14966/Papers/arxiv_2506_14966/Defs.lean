module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brooks, Mary Jenkins, Samuel
   Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson,
   "Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions",
   arXiv:2506.14966 (v1), https://arxiv.org/abs/2506.14966. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.RightHalfPlane
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Definitions for Complex-Valued Harmonic Families

Core definitions and unfolding/`@[simp]` API lemmas for Brooks et al., *Using Real-Variable
Techniques to Study Zeros of Complex-Valued Harmonic Functions* (`arXiv:2506.14966v1`),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_14966

open scoped ComplexConjugate

/-- Combined one-parameter complex-valued harmonic family
`p(z) = z ^ m + c * (z ^ k + conj z ^ k) - 1` for `m : ℕ`, `k : ℤ`, and `c : ℝ`. -/
noncomputable def harmonicFamily (m : ℕ) (k : ℤ) (c : ℝ) (z : ℂ) : ℂ :=
  z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1

lemma harmonicFamily_def (m : ℕ) (k : ℤ) (c : ℝ) :
    harmonicFamily m k c =
      fun z ↦ z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1 := by rfl

@[simp, grind =]
lemma harmonicFamily_apply (m : ℕ) (k : ℤ) (c : ℝ) (z : ℂ) :
    harmonicFamily m k c z = z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1 := by rfl

/-- One-parameter complex-valued harmonic polynomial family
`p(z) = z ^ m + c * (z ^ k + conj z ^ k) - 1` for `m k : ℕ` and `c : ℝ`. -/
noncomputable def harmonicPoly (m k : ℕ) (c : ℝ) (z : ℂ) : ℂ :=
  z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1

lemma harmonicPoly_def (m k : ℕ) (c : ℝ) :
    harmonicPoly m k c =
      fun z ↦ z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1 := by rfl

@[simp, grind =]
lemma harmonicPoly_apply (m k : ℕ) (c : ℝ) (z : ℂ) :
    harmonicPoly m k c z = z ^ m + (c : ℂ) * (z ^ k + (starRingEnd ℂ z) ^ k) - 1 := by rfl

@[simp]
lemma harmonicFamily_natCast_fn (m k : ℕ) (c : ℝ) :
    harmonicFamily m (k : ℤ) c = harmonicPoly m k c := by ext z; simp

lemma harmonicFamily_natCast (m k : ℕ) (c : ℝ) (z : ℂ) :
    harmonicFamily m (k : ℤ) c z = harmonicPoly m k c z := by simp

/-- Complex zero set of `harmonicPoly m k c`. -/
def polyZeroSet (m k : ℕ) (c : ℝ) : Set ℂ := {z : ℂ | harmonicPoly m k c z = 0}

lemma polyZeroSet_def (m k : ℕ) (c : ℝ) :
    polyZeroSet m k c = {z : ℂ | harmonicPoly m k c z = 0} := by rfl

@[simp, grind =]
lemma mem_polyZeroSet_iff {m k : ℕ} {c : ℝ} {z : ℂ} :
    z ∈ polyZeroSet m k c ↔ harmonicPoly m k c z = 0 := by rfl

/-- Complex zero set of `harmonicFamily m k c` on `ℂ \ {0}`. -/
def laurentZeroSet (m : ℕ) (k : ℤ) (c : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ harmonicFamily m k c z = 0}

lemma laurentZeroSet_def (m : ℕ) (k : ℤ) (c : ℝ) :
    laurentZeroSet m k c = {z : ℂ | z ≠ 0 ∧ harmonicFamily m k c z = 0} := by rfl

@[simp, grind =]
lemma mem_laurentZeroSet_iff {m : ℕ} {k : ℤ} {c : ℝ} {z : ℂ} :
    z ∈ laurentZeroSet m k c ↔ z ≠ 0 ∧ harmonicFamily m k c z = 0 := by rfl

/-- Point at radius `r` along the ray of angle `j * π / m` in `ℂ`. -/
noncomputable def rayPoint (m j : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * ((j : ℂ) * Real.pi / (m : ℂ)))

lemma rayPoint_def (m j : ℕ) :
    rayPoint m j =
      fun (r : ℝ) ↦ (r : ℂ) * Complex.exp (Complex.I * ((j : ℂ) * Real.pi / (m : ℂ))) := by rfl

@[simp, grind =]
lemma rayPoint_apply (m j : ℕ) (r : ℝ) :
    rayPoint m j r = (r : ℂ) * Complex.exp (Complex.I * ((j : ℂ) * Real.pi / (m : ℂ))) := by rfl

/-- Open ray `{r * exp (i * j * π / m) | r > 0}` in `ℂ`. -/
def openRay (m j : ℕ) : Set ℂ := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = rayPoint m j r}

lemma openRay_def (m j : ℕ) :
    openRay m j = {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = rayPoint m j r} := by rfl

@[simp, grind =]
lemma mem_openRay_iff {m j : ℕ} {z : ℂ} :
    z ∈ openRay m j ↔ ∃ r : ℝ, 0 < r ∧ z = rayPoint m j r := by rfl

/-- Real radial function `(-1) ^ j * r ^ m + 2 * c * α * r ^ k - 1`. -/
noncomputable def radialFunc (m : ℕ) (k : ℤ) (j : ℕ) (c α r : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * r ^ m + 2 * c * α * r ^ k - 1

lemma radialFunc_def (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) :
    radialFunc m k j c α = fun r ↦ (-1 : ℝ) ^ j * r ^ m + 2 * c * α * r ^ k - 1 := by rfl

@[simp, grind =]
lemma radialFunc_apply (m : ℕ) (k : ℤ) (j : ℕ) (c α r : ℝ) :
    radialFunc m k j c α r = (-1 : ℝ) ^ j * r ^ m + 2 * c * α * r ^ k - 1 := by rfl

/-- Real radial function along the `j`-th ray, with `α = cos (k * j * π / m)`. -/
noncomputable def rayRadialFunc (m : ℕ) (k : ℤ) (j : ℕ) (c r : ℝ) : ℝ :=
  radialFunc m k j c (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) r

lemma rayRadialFunc_def (m : ℕ) (k : ℤ) (j : ℕ) (c : ℝ) :
    rayRadialFunc m k j c =
      radialFunc m k j c (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) := by rfl

@[simp, grind =]
lemma rayRadialFunc_apply (m : ℕ) (k : ℤ) (j : ℕ) (c r : ℝ) :
    rayRadialFunc m k j c r =
      (-1 : ℝ) ^ j * r ^ m +
        2 * c * Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) * r ^ k - 1 := by rfl

lemma rayRadialFunc_eq_radialFunc (m : ℕ) (k : ℤ) (j : ℕ) (c r : ℝ) :
    rayRadialFunc m k j c r =
      radialFunc m k j c (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) r := by rfl

/-- Set of positive real zeros of `radialFunc m k j c α`. -/
def radialPosZeroSet (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) : Set ℝ :=
  {r : ℝ | 0 < r ∧ radialFunc m k j c α r = 0}

lemma radialPosZeroSet_def (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) :
    radialPosZeroSet m k j c α = {r : ℝ | 0 < r ∧ radialFunc m k j c α r = 0} := by rfl

@[simp, grind =]
lemma mem_radialPosZeroSet_iff {m : ℕ} {k : ℤ} {j : ℕ} {c α r : ℝ} :
    r ∈ radialPosZeroSet m k j c α ↔ 0 < r ∧ radialFunc m k j c α r = 0 := by rfl

/-- Set of positive real zeros of `rayRadialFunc m k j c` along the `j`-th ray. -/
noncomputable def rayPosZeroSet (m : ℕ) (k : ℤ) (j : ℕ) (c : ℝ) : Set ℝ :=
  radialPosZeroSet m k j c (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)))

lemma rayPosZeroSet_def (m : ℕ) (k : ℤ) (j : ℕ) (c : ℝ) :
    rayPosZeroSet m k j c =
      radialPosZeroSet m k j c (Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))) := by rfl

@[simp, grind =]
lemma mem_rayPosZeroSet_iff {m : ℕ} {k : ℤ} {j : ℕ} {c r : ℝ} :
    r ∈ rayPosZeroSet m k j c ↔ 0 < r ∧ rayRadialFunc m k j c r = 0 := by rfl

/-- Critical parameter threshold `c₀ > 0` for positive `k` (`0 < k < m`), odd `j`, and `α > 0`. -/
noncomputable def posCritParam (m k : ℕ) (α : ℝ) : ℝ :=
  ((((k : ℝ) / ((m - k : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ (m - k) +
      ((((k : ℝ) / ((m - k : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ k)⁻¹) / (2 * α)

lemma posCritParam_def (m k : ℕ) (α : ℝ) :
    posCritParam m k α =
      ((((k : ℝ) / ((m - k : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ (m - k) +
          ((((k : ℝ) / ((m - k : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ k)⁻¹) / (2 * α) := by rfl

/-- Critical parameter threshold `c₀ > 0` for negative `k = -(n : ℤ)`, even `j`, and `α > 0`. -/
noncomputable def negCritParam (m n : ℕ) (α : ℝ) : ℝ :=
  ((((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ n -
      (((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ (m + n)) / (2 * α)

lemma negCritParam_def (m n : ℕ) (α : ℝ) :
    negCritParam m n α =
      ((((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ n -
          (((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ (m + n)) / (2 * α) := by rfl

/-- Base unit-circle point `ω = exp (i * k * π / m)` governing ray-cosine signs. -/
noncomputable def rayBaseOmega (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((k : ℂ) * Real.pi / (m : ℂ)))

lemma rayBaseOmega_def (m : ℕ) (k : ℤ) :
    rayBaseOmega m k = Complex.exp (Complex.I * ((k : ℂ) * Real.pi / (m : ℂ))) := by rfl

/-- Two `q`-th roots of unity are adjacent on the unit circle if one differs from the other by
multiplication by `exp (i * 2π / q)`. -/
public abbrev AreAdjacentRootsOfUnity (q : ℕ) (z w : ℂ) : Prop :=
  Complex.AreAdjacentRootsOfUnity q z w

@[grind =]
lemma areAdjacentRootsOfUnity_iff {q : ℕ} {z w : ℂ} :
    AreAdjacentRootsOfUnity q z w ↔
      z ^ q = 1 ∧ w ^ q = 1 ∧
        (z = w * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ))) ∨
         w = z * Complex.exp (Complex.I * (2 * Real.pi / (q : ℂ)))) :=
  Complex.areAdjacentRootsOfUnity_iff

/-- Number of even indices `j ∈ {0, ..., 2m - 1}` with `cos (k * j * π / m) > 0`. -/
noncomputable def evenPosRayCount (m : ℕ) (k : ℤ) : ℕ :=
  ((Finset.range (2 * m)).filter
    (fun j : ℕ ↦ Even j ∧ 0 < Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)))).card

/-- Number of even indices `j ∈ {0, ..., 2m - 1}` with `cos (k * j * π / m) ≤ 0`. -/
noncomputable def evenNonposRayCount (m : ℕ) (k : ℤ) : ℕ :=
  ((Finset.range (2 * m)).filter
    (fun j : ℕ ↦ Even j ∧ Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) ≤ 0)).card

/-- Number of odd indices `j ∈ {0, ..., 2m - 1}` with `cos (k * j * π / m) > 0`. -/
noncomputable def oddPosRayCount (m : ℕ) (k : ℤ) : ℕ :=
  ((Finset.range (2 * m)).filter
    (fun j : ℕ ↦ Odd j ∧ 0 < Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)))).card

/-- Number of odd indices `j ∈ {0, ..., 2m - 1}` with `cos (k * j * π / m) ≤ 0`. -/
noncomputable def oddNonposRayCount (m : ℕ) (k : ℤ) : ℕ :=
  ((Finset.range (2 * m)).filter
    (fun j : ℕ ↦ Odd j ∧ Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) ≤ 0)).card

lemma evenPosRayCount_def (m : ℕ) (k : ℤ) :
    evenPosRayCount m k =
      ((Finset.range (2 * m)).filter fun j : ℕ ↦
        Even j ∧ 0 < Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))).card := by rfl

lemma evenNonposRayCount_def (m : ℕ) (k : ℤ) :
    evenNonposRayCount m k =
      ((Finset.range (2 * m)).filter fun j : ℕ ↦
        Even j ∧ Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) ≤ 0).card := by rfl

lemma oddPosRayCount_def (m : ℕ) (k : ℤ) :
    oddPosRayCount m k =
      ((Finset.range (2 * m)).filter fun j : ℕ ↦
        Odd j ∧ 0 < Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ))).card := by rfl

lemma oddNonposRayCount_def (m : ℕ) (k : ℤ) :
    oddNonposRayCount m k =
      ((Finset.range (2 * m)).filter fun j : ℕ ↦
        Odd j ∧ Real.cos ((k : ℝ) * (j : ℝ) * Real.pi / (m : ℝ)) ≤ 0).card := by rfl

/-- Additional complex zeros `N` gained by `harmonicPoly m k c` as `c` increases over `(0, ∞)`. -/
def polyExtraZeros (m k : ℕ) : ℕ :=
  if m % 4 = 0 then m
  else if m % 4 = 1 then (if Odd k then m - 1 else m + 1)
  else if m % 4 = 2 then m - 2
  else if Odd k then m + 1 else m - 1

lemma polyExtraZeros_def (m k : ℕ) :
    polyExtraZeros m k =
      if m % 4 = 0 then m
      else if m % 4 = 1 then (if Odd k then m - 1 else m + 1)
      else if m % 4 = 2 then m - 2
      else if Odd k then m + 1 else m - 1 := by rfl

/-- Minimum complex zero count `M` attained by `harmonicFamily m k c` (`k < 0`) for large `c`. -/
def laurentMinZeros (m : ℕ) (k : ℤ) : ℕ :=
  if m % 4 = 0 then m + 1
  else if m % 4 = 1 then (if Odd k then m - 1 else m)
  else if m % 4 = 2 then m - 1
  else if Odd k then m + 1 else m

lemma laurentMinZeros_def (m : ℕ) (k : ℤ) :
    laurentMinZeros m k =
      if m % 4 = 0 then m + 1
      else if m % 4 = 1 then (if Odd k then m - 1 else m)
      else if m % 4 = 2 then m - 1
      else if Odd k then m + 1 else m := by rfl

/-- Additional complex zeros `N` above `laurentMinZeros m k` for `harmonicFamily m k c`
(`k < 0`). -/
def laurentExtraZeros (m : ℕ) : ℕ :=
  if m % 4 = 0 then m - 2
  else if m % 4 = 1 then m + 1
  else if m % 4 = 2 then m
  else m - 1

lemma laurentExtraZeros_def (m : ℕ) :
    laurentExtraZeros m =
      if m % 4 = 0 then m - 2
      else if m % 4 = 1 then m + 1
      else if m % 4 = 2 then m
      else m - 1 := by rfl

end Papers.arxiv_2506_14966
