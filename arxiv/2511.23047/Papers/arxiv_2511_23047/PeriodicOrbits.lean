module

/- Source paper attribution (adapted work):
   Adapted from: Eldar Sultanow and Andreas Hatziiliou,
   "Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues",
   arXiv:2511.23047 (v2, 2025-12-19), https://arxiv.org/abs/2511.23047.
   Copyright (c) 2025 Eldar Sultanow, Andreas Hatziiliou. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Billiard Orbits and Side-Length Recovery

Formalizes the periodic-orbit length family $L_{M_1,M_2} = 2\sqrt{(M_1 a)^2 + (M_2 b)^2}$ of a
planar rectangular billiard $\Omega_{a,b} = (0, a) \times (0, b)$, shortest-orbit ordering
theorems, and side-length recovery via the area-compatibility criterion from Eldar Sultanow and
Andreas Hatziiliou, *Hearing the Sides: Recovering a Planar Rectangle from Eigenvalues*
(`arXiv:2511.23047v2`).

## Main declarations

* `Papers.«arxiv-2511.23047».rectOrbitLength`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_one_zero`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_zero_one`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_mul_zero`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_zero_mul`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_mul_left`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_pos_iff`,
  `Papers.«arxiv-2511.23047».rectOrbitLengthSet`,
  `Papers.«arxiv-2511.23047».rectPrimitiveOrbitLengthSet`: rectangular billiard periodic-orbit
  length formula $2\sqrt{(M_1 a)^2 + (M_2 b)^2}$, bouncing-ball fundamentals $2a$ and $2b$, axial
  harmonics $2ka$ and $2lb$, positive-integer scaling, positivity criterion, full nonzero
  periodic-orbit length set, and primitive ($\gcd(M_1, M_2) = 1$) periodic-orbit length set.
* `Papers.«arxiv-2511.23047».isLeast_rectOrbitLengthSet`,
  `Papers.«arxiv-2511.23047».rectOrbitLength_one_three_two_zero_lt_zero_one`,
  `Papers.«arxiv-2511.23047».two_mul_le_other_rectOrbitLength_iff`,
  `Papers.«arxiv-2511.23047».one_le_of_coprime_of_ne`,
  `Papers.«arxiv-2511.23047».two_mul_sqrt_add_sq_le_rectOrbitLength_of_coprime`,
  `Papers.«arxiv-2511.23047».max_two_mul_lt_rectOrbitLength_of_coprime`: global minimum
  $2\min(a, b)$ of nonzero periodic-orbit lengths, working-example harmonic ordering
  $L_{2,0}(1, 3) = 4 < 6 = L_{0,1}(1, 3)$, sharp $b \le 2a$ characterization among all nonzero
  orbits, and unconditional separation of $2a$ and $2b$ below $2\sqrt{a^2 + b^2}$ among primitive
  periodic orbits.
* `Papers.«arxiv-2511.23047».recoverSideFromOrbit`,
  `Papers.«arxiv-2511.23047».IsAreaCompatibleOrbitPair`,
  `Papers.«arxiv-2511.23047».isAreaCompatibleOrbitPair_two_mul`,
  `Papers.«arxiv-2511.23047».exists_spurious_areaCompatibleOrbitPair_one_six`,
  `Papers.«arxiv-2511.23047».areaCompatibleOrbitPair_classification`,
  `Papers.«arxiv-2511.23047».eq_two_mul_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`,
  `recoverSideFromOrbit_eq_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`,
  `Papers.«arxiv-2511.23047».unique_areaCompatibleOrbitPair_iff_not_composite_ratio`,
  `Papers.«arxiv-2511.23047».isLeast_fst_areaCompatibleOrbitPair`: half-length side recovery
  $L / 2$, area-compatibility predicate $\frac{L_1}{2}\cdot\frac{L_2}{2} = ab$,
  composite-aspect-ratio harmonic witness on $\Omega_{1,6}$, complete algebraic classification of
  area-compatible orbit pairs, unconditional uniqueness on primitive orbits, exact
  non-composite-ratio criterion across all orbits, and unconditional uniqueness of the
  minimum-$L_1$ area-compatible orbit pair.

## Source correspondence

- `main.tex`, Section 4 (lines 149–161,
  `\label{sec:recovering-sides-fourier}`) and Appendix B (lines 322–328,
  `\label{eq:periodic-orbit-length}`): `rectOrbitLength`, `rectOrbitLength_one_zero`,
  `rectOrbitLength_zero_one`, `rectOrbitLength_mul_zero`, `rectOrbitLength_zero_mul`,
  `rectOrbitLength_mul_left`, `rectOrbitLength_pos_iff`, `rectOrbitLengthSet`,
  `rectPrimitiveOrbitLengthSet`, `isLeast_rectOrbitLengthSet`,
  `rectOrbitLength_one_three_two_zero_lt_zero_one`, `two_mul_le_other_rectOrbitLength_iff`,
  `two_mul_sqrt_add_sq_le_rectOrbitLength_of_coprime`,
  `max_two_mul_lt_rectOrbitLength_of_coprime`.
- `main.tex`, Section 4 (lines 152–166, `\label{eq:side_length}`):
  `recoverSideFromOrbit`, `IsAreaCompatibleOrbitPair`, `isAreaCompatibleOrbitPair_two_mul`,
  `exists_spurious_areaCompatibleOrbitPair_one_six`, `areaCompatibleOrbitPair_classification`,
  `eq_two_mul_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`,
  `recoverSideFromOrbit_eq_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible`,
  `unique_areaCompatibleOrbitPair_iff_not_composite_ratio`,
  `isLeast_fst_areaCompatibleOrbitPair`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_23047

open Set

/-! ### Rectangular Billiard Periodic-Orbit Lengths -/

section RectangularOrbitLengths

/-- Classical periodic-orbit length $L_{M_1,M_2}(a, b) = 2\sqrt{(M_1 a)^2 + (M_2 b)^2}$ in the
planar rectangular billiard $\Omega_{a,b} = (0, a) \times (0, b)$. -/
def rectOrbitLength (a b : ℝ) (M₁ M₂ : ℕ) : ℝ :=
  2 * Real.sqrt (((M₁ : ℝ) * a) ^ 2 + ((M₂ : ℝ) * b) ^ 2)

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectOrbitLength`. -/
theorem rectOrbitLength_def (a b : ℝ) (M₁ M₂ : ℕ) :
    rectOrbitLength a b M₁ M₂ = 2 * Real.sqrt (((M₁ : ℝ) * a) ^ 2 + ((M₂ : ℝ) * b) ^ 2) := by rfl

/-- Nonnegativity $0 \le L_{M_1,M_2}(a, b)$ of `Papers.«arxiv-2511.23047».rectOrbitLength`. -/
theorem rectOrbitLength_nonneg (a b : ℝ) (M₁ M₂ : ℕ) :
    0 ≤ rectOrbitLength a b M₁ M₂ := by
  rw [rectOrbitLength_def]
  positivity

/-- Symmetry $L_{M_2,M_1}(b, a) = L_{M_1,M_2}(a, b)$ under simultaneous exchange of side lengths
and winding numbers. -/
theorem rectOrbitLength_swap (a b : ℝ) (M₁ M₂ : ℕ) :
    rectOrbitLength b a M₂ M₁ = rectOrbitLength a b M₁ M₂ := by
  rw [rectOrbitLength_def, rectOrbitLength_def, add_comm]

/-- Monotonicity of `Papers.«arxiv-2511.23047».rectOrbitLength` in both winding indices for
$0 \le a$ and $0 \le b$. -/
theorem rectOrbitLength_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {M₁ M₂ N₁ N₂ : ℕ} (h₁ : M₁ ≤ N₁) (h₂ : M₂ ≤ N₂) :
    rectOrbitLength a b M₁ M₂ ≤ rectOrbitLength a b N₁ N₂ := by
  rw [rectOrbitLength_def, rectOrbitLength_def]
  have hM₁ : (M₁ : ℝ) * a ≤ (N₁ : ℝ) * a :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) ha
  have hM₂ : (M₂ : ℝ) * b ≤ (N₂ : ℝ) * b :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hb
  have hsq₁ : ((M₁ : ℝ) * a) ^ 2 ≤ ((N₁ : ℝ) * a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM₁ 2
  have hsq₂ : ((M₂ : ℝ) * b) ^ 2 ≤ ((N₂ : ℝ) * b) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM₂ 2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hsq₁ hsq₂)) zero_le_two

/-- Degenerate zero-winding orbit length $L_{0,0}(a, b) = 0$. -/
@[simp, grind =]
theorem rectOrbitLength_zero_zero (a b : ℝ) :
    rectOrbitLength a b 0 0 = 0 := by
  rw [rectOrbitLength_def]
  simp

/-- Fundamental horizontal bouncing-ball orbit length $L_{1,0}(a, b) = 2a$ for $0 \le a$. -/
theorem rectOrbitLength_one_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    rectOrbitLength a b 1 0 = 2 * a := by
  rw [rectOrbitLength_def]
  simp [Real.sqrt_sq ha]

/-- Fundamental vertical bouncing-ball orbit length $L_{0,1}(a, b) = 2b$ for $0 \le b$. -/
theorem rectOrbitLength_zero_one (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    rectOrbitLength a b 0 1 = 2 * b := by
  rw [← rectOrbitLength_swap, rectOrbitLength_one_zero hb a]

/-- Horizontal bouncing-ball harmonic length $L_{k,0}(a, b) = 2ka$ for $0 \le a$. -/
theorem rectOrbitLength_mul_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (k : ℕ) :
    rectOrbitLength a b k 0 = 2 * (k : ℝ) * a := by
  rw [rectOrbitLength_def]
  have hka : 0 ≤ (k : ℝ) * a := mul_nonneg (Nat.cast_nonneg k) ha
  simp [Real.sqrt_sq hka, mul_assoc]

/-- Vertical bouncing-ball harmonic length $L_{0,l}(a, b) = 2lb$ for $0 \le b$. -/
theorem rectOrbitLength_zero_mul (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (l : ℕ) :
    rectOrbitLength a b 0 l = 2 * (l : ℝ) * b := by
  rw [← rectOrbitLength_swap, rectOrbitLength_mul_zero hb a l]

/-- Primitive diagonal periodic-orbit length $L_{1,1}(a, b) = 2\sqrt{a^2 + b^2}$. -/
theorem rectOrbitLength_one_one (a b : ℝ) :
    rectOrbitLength a b 1 1 = 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [rectOrbitLength_def]
  simp

/-- Homogeneous scaling $L_{d M_1, d M_2}(a, b) = d \, L_{M_1, M_2}(a, b)$ of rectangular
periodic-orbit lengths under repetition $d \in \mathbb{N}$. -/
theorem rectOrbitLength_mul_left (a b : ℝ) (d M₁ M₂ : ℕ) :
    rectOrbitLength a b (d * M₁) (d * M₂) = (d : ℝ) * rectOrbitLength a b M₁ M₂ := by
  rw [rectOrbitLength_def, rectOrbitLength_def]
  have hfactor : (((d * M₁ : ℕ) : ℝ) * a) ^ 2 + (((d * M₂ : ℕ) : ℝ) * b) ^ 2 =
      (d : ℝ) ^ 2 * (((M₁ : ℝ) * a) ^ 2 + ((M₂ : ℝ) * b) ^ 2) := by
    push_cast
    ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg (d : ℝ)), Real.sqrt_sq (Nat.cast_nonneg d)]
  ring

/-- For $0 < a$ and $0 < b$, `rectOrbitLength a b M₁ M₂` is strictly positive if and only if
$(M_1, M_2) \neq (0, 0)$. -/
theorem rectOrbitLength_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {M₁ M₂ : ℕ} :
    0 < rectOrbitLength a b M₁ M₂ ↔ (M₁, M₂) ≠ (0, 0) := by
  refine ⟨fun hpos hzero ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq M₁ M₂ 0 0 ▸ hzero
    rw [rectOrbitLength_zero_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [rectOrbitLength_def]
    have hsum_pos : 0 < ((M₁ : ℝ) * a) ^ 2 + ((M₂ : ℝ) * b) ^ 2 := by
      rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
      · have hM₂ : 0 < M₂ := Nat.pos_of_ne_zero fun h₂ ↦ hne (by rw [h₂])
        have hpos₂ : 0 < ((M₂ : ℝ) * b) ^ 2 :=
          sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr hM₂) hb)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos₂
      · have hpos₁ : 0 < ((M₁ : ℝ) * a) ^ 2 :=
          sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr hM₁) ha)
        exact add_pos_of_pos_of_nonneg hpos₁ (sq_nonneg _)
    exact mul_pos two_pos (Real.sqrt_pos.mpr hsum_pos)

/-- Set of all nonzero classical periodic-orbit lengths
$\{L_{M_1,M_2}(a, b) \mid (M_1, M_2) \in \mathbb{N}^2 \setminus \{(0, 0)\}\}$ on $\Omega_{a,b}$,
including higher harmonics / multiple traversals. -/
def rectOrbitLengthSet (a b : ℝ) : Set ℝ :=
  {L : ℝ | ∃ M₁ M₂ : ℕ, (M₁, M₂) ≠ (0, 0) ∧ rectOrbitLength a b M₁ M₂ = L}

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectOrbitLengthSet`. -/
theorem rectOrbitLengthSet_def (a b : ℝ) :
    rectOrbitLengthSet a b =
      {L : ℝ | ∃ M₁ M₂ : ℕ, (M₁, M₂) ≠ (0, 0) ∧ rectOrbitLength a b M₁ M₂ = L} := by rfl

/-- Membership characterization for `Papers.«arxiv-2511.23047».rectOrbitLengthSet`. -/
@[simp, grind =]
theorem mem_rectOrbitLengthSet_iff {a b L : ℝ} :
    L ∈ rectOrbitLengthSet a b ↔
      ∃ M₁ M₂ : ℕ, (M₁, M₂) ≠ (0, 0) ∧ rectOrbitLength a b M₁ M₂ = L := Iff.rfl

/-- Set of primitive periodic-orbit lengths
$\{L_{M_1,M_2}(a, b) \mid M_1, M_2 \in \mathbb{N},\; \gcd(M_1, M_2) = 1\}$ on $\Omega_{a,b}$
(single-traversal closed trajectories). -/
def rectPrimitiveOrbitLengthSet (a b : ℝ) : Set ℝ :=
  {L : ℝ | ∃ M₁ M₂ : ℕ, Nat.Coprime M₁ M₂ ∧ rectOrbitLength a b M₁ M₂ = L}

/-- Definitional expansion of `Papers.«arxiv-2511.23047».rectPrimitiveOrbitLengthSet`. -/
theorem rectPrimitiveOrbitLengthSet_def (a b : ℝ) :
    rectPrimitiveOrbitLengthSet a b =
      {L : ℝ | ∃ M₁ M₂ : ℕ, Nat.Coprime M₁ M₂ ∧ rectOrbitLength a b M₁ M₂ = L} := by rfl

/-- Membership characterization for `Papers.«arxiv-2511.23047».rectPrimitiveOrbitLengthSet`. -/
@[simp, grind =]
theorem mem_rectPrimitiveOrbitLengthSet_iff {a b L : ℝ} :
    L ∈ rectPrimitiveOrbitLengthSet a b ↔
      ∃ M₁ M₂ : ℕ, Nat.Coprime M₁ M₂ ∧ rectOrbitLength a b M₁ M₂ = L := Iff.rfl

/-- Every primitive periodic-orbit length is a nonzero periodic-orbit length. -/
theorem rectPrimitiveOrbitLengthSet_subset_rectOrbitLengthSet (a b : ℝ) :
    rectPrimitiveOrbitLengthSet a b ⊆ rectOrbitLengthSet a b := by
  rintro L ⟨M₁, M₂, hcop, rfl⟩
  refine ⟨M₁, M₂, ?_, rfl⟩
  rintro hzero
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq M₁ M₂ 0 0 ▸ hzero
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (dvd_zero 2) (dvd_zero 2) hcop

/-- The fundamental horizontal orbit length $2a$ belongs to `rectPrimitiveOrbitLengthSet a b` for
$0 \le a$. -/
theorem two_mul_left_mem_rectPrimitiveOrbitLengthSet {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    2 * a ∈ rectPrimitiveOrbitLengthSet a b :=
  ⟨1, 0, Nat.coprime_one_left 0, rectOrbitLength_one_zero ha b⟩

/-- The fundamental vertical orbit length $2b$ belongs to `rectPrimitiveOrbitLengthSet a b` for
$0 \le b$. -/
theorem two_mul_right_mem_rectPrimitiveOrbitLengthSet (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    2 * b ∈ rectPrimitiveOrbitLengthSet a b :=
  ⟨0, 1, Nat.coprime_one_right 0, rectOrbitLength_zero_one a hb⟩

/-- The fundamental horizontal orbit length $2a$ belongs to `rectOrbitLengthSet a b` for
$0 \le a$. -/
theorem two_mul_left_mem_rectOrbitLengthSet {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    2 * a ∈ rectOrbitLengthSet a b :=
  rectPrimitiveOrbitLengthSet_subset_rectOrbitLengthSet a b
    (two_mul_left_mem_rectPrimitiveOrbitLengthSet ha b)

/-- The fundamental vertical orbit length $2b$ belongs to `rectOrbitLengthSet a b` for
$0 \le b$. -/
theorem two_mul_right_mem_rectOrbitLengthSet (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    2 * b ∈ rectOrbitLengthSet a b :=
  rectPrimitiveOrbitLengthSet_subset_rectOrbitLengthSet a b
    (two_mul_right_mem_rectPrimitiveOrbitLengthSet a hb)

end RectangularOrbitLengths

/-! ### Shortest Periodic-Orbit Ordering -/

section ShortestPeriodicOrbitOrdering

/-- Across all nonzero periodic orbits on $\Omega_{a,b}$ ($a, b > 0$), the shortest periodic-orbit
length is attained and equals $2 \min(a, b)$. -/
theorem isLeast_rectOrbitLengthSet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLeast (rectOrbitLengthSet a b) (2 * min a b) := by
  have hmin0 : 0 ≤ min a b := le_min ha.le hb.le
  refine ⟨?_, ?_⟩
  · rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      exact two_mul_left_mem_rectOrbitLengthSet ha.le b
    · rw [min_eq_right hba]
      exact two_mul_right_mem_rectOrbitLengthSet a hb.le
  · rintro L ⟨M₁, M₂, hne, rfl⟩
    rw [rectOrbitLength_def, ← Real.sqrt_sq hmin0]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
    · have hM₂ : 1 ≤ M₂ := Nat.pos_of_ne_zero fun h₂ ↦ hne (by rw [h₂])
      have hle : min a b ≤ (M₂ : ℝ) * b :=
        (min_le_right a b).trans (le_mul_of_one_le_left hb.le (Nat.one_le_cast.mpr hM₂))
      exact (pow_le_pow_left₀ hmin0 hle 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · have hle : min a b ≤ (M₁ : ℝ) * a :=
        (min_le_left a b).trans (le_mul_of_one_le_left ha.le (Nat.one_le_cast.mpr hM₁))
      exact (pow_le_pow_left₀ hmin0 hle 2).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- On the working-example rectangle $a = 1, b = 3$, the second harmonic $(2, 0)$ of the short
bouncing-ball orbit has length $L_{2,0}(1, 3) = 4$, strictly shorter than the fundamental long-side
orbit $L_{0,1}(1, 3) = 6$. -/
theorem rectOrbitLength_one_three_two_zero_lt_zero_one :
    rectOrbitLength 1 3 2 0 = 4 ∧
      rectOrbitLength 1 3 0 1 = 6 ∧
      rectOrbitLength 1 3 2 0 < rectOrbitLength 1 3 0 1 := by
  have h₁ : rectOrbitLength 1 3 2 0 = 4 := by
    rw [rectOrbitLength_mul_zero (by norm_num) 3 2]
    norm_num
  have h₂ : rectOrbitLength 1 3 0 1 = 6 := by
    rw [rectOrbitLength_zero_one 1 (by norm_num)]
    norm_num
  exact ⟨h₁, h₂, by rw [h₁, h₂]; norm_num⟩

/-- For $0 < a \le b$, the long-side fundamental length $2b$ is less than or equal to every nonzero
periodic-orbit length other than $L_{1,0}(a, b) = 2a$ if and only if $b \le 2a$. -/
theorem two_mul_le_other_rectOrbitLength_iff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ M₁ M₂ : ℕ, (M₁, M₂) ≠ (0, 0) → (M₁, M₂) ≠ (1, 0) →
      2 * b ≤ rectOrbitLength a b M₁ M₂) ↔ b ≤ 2 * a := by
  have hb0 : 0 ≤ b := ha.le.trans hab
  refine ⟨fun h ↦ ?_, fun hb2a M₁ M₂ h00 h10 ↦ ?_⟩
  · have h20 := h 2 0 (by decide) (by decide)
    rw [rectOrbitLength_mul_zero ha.le b 2] at h20
    norm_num at h20
    linarith
  · rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
    · have hM₁ : 2 ≤ M₁ := by
        have hne0 : M₁ ≠ 0 := fun h0 ↦ h00 (by rw [h0])
        have hne1 : M₁ ≠ 1 := fun h1 ↦ h10 (by rw [h1])
        omega
      rw [rectOrbitLength_mul_zero ha.le b M₁]
      have hcast : (2 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
      nlinarith
    · calc 2 * b = rectOrbitLength a b 0 1 := (rectOrbitLength_zero_one a hb0).symm
        _ ≤ rectOrbitLength a b M₁ M₂ :=
            rectOrbitLength_mono ha.le hb0 (Nat.zero_le M₁) hM₂

/-- Every coprime pair $(M_1, M_2) \in \mathbb{N}^2$ distinct from $(1, 0)$ and $(0, 1)$ has both
winding numbers $\ge 1$. -/
theorem one_le_of_coprime_of_ne {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (h10 : (M₁, M₂) ≠ (1, 0)) (h01 : (M₁, M₂) ≠ (0, 1)) :
    1 ≤ M₁ ∧ 1 ≤ M₂ := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos M₁ with rfl | hM₁
    · exfalso
      exact h01 (by rw [(Nat.coprime_zero_left M₂).mp hcop])
    · exact hM₁
  · rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
    · exfalso
      exact h10 (by rw [(Nat.coprime_zero_right M₁).mp hcop])
    · exact hM₂

/-- Every primitive periodic orbit other than $(1, 0)$ and $(0, 1)$ has length at least the
primitive diagonal length $2\sqrt{a^2 + b^2}$ for $0 \le a$ and $0 \le b$. -/
theorem two_mul_sqrt_add_sq_le_rectOrbitLength_of_coprime {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (h10 : (M₁, M₂) ≠ (1, 0)) (h01 : (M₁, M₂) ≠ (0, 1)) :
    2 * Real.sqrt (a ^ 2 + b ^ 2) ≤ rectOrbitLength a b M₁ M₂ := by
  obtain ⟨hM₁, hM₂⟩ := one_le_of_coprime_of_ne hcop h10 h01
  rw [← rectOrbitLength_one_one]
  exact rectOrbitLength_mono ha hb hM₁ hM₂

/-- Among primitive periodic orbits ($\gcd(M_1, M_2) = 1$) on $\Omega_{a,b}$ with $0 < a$ and
$0 < b$, both fundamental bouncing-ball lengths $2a$ and $2b$ are strictly smaller than every other
primitive periodic-orbit length. -/
theorem max_two_mul_lt_rectOrbitLength_of_coprime {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) (h10 : (M₁, M₂) ≠ (1, 0)) (h01 : (M₁, M₂) ≠ (0, 1)) :
    max (2 * a) (2 * b) < rectOrbitLength a b M₁ M₂ := by
  refine lt_of_lt_of_le (max_lt ?_ ?_)
    (two_mul_sqrt_add_sq_le_rectOrbitLength_of_coprime ha.le hb.le hcop h10 h01)
  · have hlt : a < Real.sqrt (a ^ 2 + b ^ 2) := by
      calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
        _ < Real.sqrt (a ^ 2 + b ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right (a ^ 2) (sq_pos_of_pos hb))
    linarith
  · have hlt : b < Real.sqrt (a ^ 2 + b ^ 2) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ < Real.sqrt (a ^ 2 + b ^ 2) :=
            Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_left (b ^ 2) (sq_pos_of_pos ha))
    linarith

end ShortestPeriodicOrbitOrdering

/-! ### Side-Length Recovery and Area-Compatibility Criterion -/

section SideLengthRecoveryAndAreaCompatibility

/-- Reconstructs a rectangle side length $L / 2$ from a fundamental bouncing-ball periodic-orbit
length $L$. -/
def recoverSideFromOrbit (L : ℝ) : ℝ :=
  L / 2

/-- Definitional expansion of `Papers.«arxiv-2511.23047».recoverSideFromOrbit`. -/
theorem recoverSideFromOrbit_def (L : ℝ) :
    recoverSideFromOrbit L = L / 2 := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2511.23047».recoverSideFromOrbit`. -/
@[grind =]
theorem recoverSideFromOrbit_apply (L : ℝ) :
    recoverSideFromOrbit L = L / 2 := by rfl

/-- Exact left-inverse identity `recoverSideFromOrbit (2 * x) = x`. -/
@[simp, grind =]
theorem recoverSideFromOrbit_two_mul (x : ℝ) :
    recoverSideFromOrbit (2 * x) = x := by
  rw [recoverSideFromOrbit_def]
  ring

/-- Applying `recoverSideFromOrbit` to the horizontal fundamental orbit $L_{1,0}(a, b)$ recovers
$a$ when $0 \le a$. -/
@[simp]
theorem recoverSideFromOrbit_rectOrbitLength_one_zero {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    recoverSideFromOrbit (rectOrbitLength a b 1 0) = a := by
  rw [rectOrbitLength_one_zero ha b, recoverSideFromOrbit_two_mul]

/-- Applying `recoverSideFromOrbit` to the vertical fundamental orbit $L_{0,1}(a, b)$ recovers
$b$ when $0 \le b$. -/
@[simp]
theorem recoverSideFromOrbit_rectOrbitLength_zero_one (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    recoverSideFromOrbit (rectOrbitLength a b 0 1) = b := by
  rw [rectOrbitLength_zero_one a hb, recoverSideFromOrbit_two_mul]

/-- Ordered area-compatibility criterion $L_1 \le L_2 \wedge \frac{L_1}{2}\cdot\frac{L_2}{2} =
\mathrm{area}$ for candidate periodic-orbit pairs $(L_1, L_2)$. -/
def IsAreaCompatibleOrbitPair (area L₁ L₂ : ℝ) : Prop :=
  L₁ ≤ L₂ ∧ recoverSideFromOrbit L₁ * recoverSideFromOrbit L₂ = area

/-- Definitional expansion of `Papers.«arxiv-2511.23047».IsAreaCompatibleOrbitPair`. -/
theorem isAreaCompatibleOrbitPair_def (area L₁ L₂ : ℝ) :
    IsAreaCompatibleOrbitPair area L₁ L₂ ↔
      L₁ ≤ L₂ ∧ recoverSideFromOrbit L₁ * recoverSideFromOrbit L₂ = area := Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2511.23047».IsAreaCompatibleOrbitPair`. -/
@[simp, grind =]
theorem isAreaCompatibleOrbitPair_iff {area L₁ L₂ : ℝ} :
    IsAreaCompatibleOrbitPair area L₁ L₂ ↔
      L₁ ≤ L₂ ∧ recoverSideFromOrbit L₁ * recoverSideFromOrbit L₂ = area := Iff.rfl

/-- Division-free characterization $L_1 \le L_2 \wedge L_1 L_2 = 4\,\mathrm{area}$ of
`Papers.«arxiv-2511.23047».IsAreaCompatibleOrbitPair`. -/
theorem isAreaCompatibleOrbitPair_iff_mul_eq {area L₁ L₂ : ℝ} :
    IsAreaCompatibleOrbitPair area L₁ L₂ ↔ L₁ ≤ L₂ ∧ L₁ * L₂ = 4 * area := by
  rw [isAreaCompatibleOrbitPair_def, recoverSideFromOrbit_def, recoverSideFromOrbit_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $a \le b$, the fundamental orbit pair $(2a, 2b)$ satisfies
`IsAreaCompatibleOrbitPair (a * b) (2 * a) (2 * b)`. -/
theorem isAreaCompatibleOrbitPair_two_mul {a b : ℝ} (hab : a ≤ b) :
    IsAreaCompatibleOrbitPair (a * b) (2 * a) (2 * b) := by
  rw [isAreaCompatibleOrbitPair_iff_mul_eq]
  exact ⟨mul_le_mul_of_nonneg_left hab zero_le_two, by ring⟩

/-- On $\Omega_{1,6}$ (composite integer aspect ratio $b / a = 6 = 2 \cdot 3$), the short-side
harmonics $L_{2,0}(1, 6) = 4$ and $L_{3,0}(1, 6) = 6$ belong to `rectOrbitLengthSet 1 6` and satisfy
`IsAreaCompatibleOrbitPair (1 * 6) 4 6`, yet recover $(2, 3) \neq (1, 6)$. -/
theorem exists_spurious_areaCompatibleOrbitPair_one_six :
    4 ∈ rectOrbitLengthSet 1 6 ∧
      6 ∈ rectOrbitLengthSet 1 6 ∧
      IsAreaCompatibleOrbitPair (1 * 6) 4 6 ∧
      (recoverSideFromOrbit 4, recoverSideFromOrbit 6) ≠ (1, 6) := by
  refine ⟨⟨2, 0, by decide, ?_⟩, ⟨3, 0, by decide, ?_⟩, ?_, ?_⟩
  · rw [rectOrbitLength_mul_zero (by norm_num) 6 2]
    norm_num
  · rw [rectOrbitLength_mul_zero (by norm_num) 6 3]
    norm_num
  · rw [isAreaCompatibleOrbitPair_iff_mul_eq]
    norm_num
  · rw [recoverSideFromOrbit_def, recoverSideFromOrbit_def, ne_eq, Prod.mk.injEq]
    norm_num

private lemma eq_of_le_of_le_of_mul_eq {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : u ≤ x) (hy : v ≤ y) (hmul : x * y = u * v) :
    x = u ∧ y = v := by
  refine ⟨le_antisymm (not_lt.mp fun hlt ↦ ?_) hx, le_antisymm (not_lt.mp fun hlt ↦ ?_) hy⟩
  · have h₁ : u * v < x * v := mul_lt_mul_of_pos_right hlt hv
    have h₂ : x * v ≤ x * y := mul_le_mul_of_nonneg_left hy (hu.trans hlt).le
    linarith
  · have h₁ : u * v < u * y := mul_lt_mul_of_pos_left hlt hu
    have h₂ : u * y ≤ x * y := mul_le_mul_of_nonneg_right hx (hv.trans hlt).le
    linarith

/-- Complete algebraic classification of area-compatible pairs in `rectOrbitLengthSet a b` for
$0 < a \le b$: every pair $(L_1, L_2)$ of nonzero periodic-orbit lengths satisfying
`IsAreaCompatibleOrbitPair (a * b) L₁ L₂` is either the fundamental pair $(2a, 2b)$ or a short-side
harmonic pair $(2 m_1 a, 2 m_2 a)$ with $2 \le m_1 \le m_2$ and $b = m_1 m_2 a$. -/
theorem areaCompatibleOrbitPair_classification {a b L₁ L₂ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL₁ : L₁ ∈ rectOrbitLengthSet a b) (hL₂ : L₂ ∈ rectOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair (a * b) L₁ L₂) :
    (L₁ = 2 * a ∧ L₂ = 2 * b) ∨
      ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ m₁ ≤ m₂ ∧
        L₁ = 2 * (m₁ : ℝ) * a ∧ L₂ = 2 * (m₂ : ℝ) * a ∧ b = (m₁ * m₂ : ℝ) * a := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨h12, hmul⟩ := isAreaCompatibleOrbitPair_iff_mul_eq.mp hcompat
  have hmul' : L₁ * L₂ = (2 * a) * (2 * b) := by linarith
  have h2a_le_L₁ : 2 * a ≤ L₁ := by
    have hleast := (isLeast_rectOrbitLengthSet ha hb).2 hL₁
    rwa [min_eq_left hab] at hleast
  obtain ⟨M₁, M₂, hM, hM_eq⟩ := hL₁
  obtain ⟨N₁, N₂, hN, hN_eq⟩ := hL₂
  rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
  · rcases Nat.eq_zero_or_pos M₂ with rfl | hM₂
    · have hM₁_pos : 1 ≤ M₁ := Nat.pos_of_ne_zero fun h0 ↦ hM (by rw [h0])
      have hL₁_eq : L₁ = 2 * (M₁ : ℝ) * a := by
        rw [← hM_eq, rectOrbitLength_mul_zero ha.le b M₁]
      have hL₂_eq : L₂ = 2 * (N₁ : ℝ) * a := by
        rw [← hN_eq, rectOrbitLength_mul_zero ha.le b N₁]
      have hMN_le : M₁ ≤ N₁ := by
        have hle_real : 2 * (M₁ : ℝ) * a ≤ 2 * (N₁ : ℝ) * a := by linarith
        have hcast : (M₁ : ℝ) ≤ (N₁ : ℝ) := by nlinarith
        exact Nat.cast_le.mp hcast
      have hb_eq : b = (M₁ * N₁ : ℝ) * a := by
        have hprod : (2 * (M₁ : ℝ) * a) * (2 * (N₁ : ℝ) * a) = (2 * a) * (2 * b) := by
          rw [← hL₁_eq, ← hL₂_eq, hmul']
        have hzero : (4 * a) * ((M₁ * N₁ : ℝ) * a - b) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with h4a | hsub
        · exfalso
          linarith
        · linarith
      rcases eq_or_lt_of_le hM₁_pos with rfl | hM₁_gt
      · left
        refine ⟨by simpa using hL₁_eq, ?_⟩
        rw [hL₂_eq, hb_eq]
        simp
        ring
      · right
        exact ⟨M₁, N₁, hM₁_gt, hMN_le, hL₁_eq, hL₂_eq, hb_eq⟩
    · left
      have h2b_le_L₁ : 2 * b ≤ L₁ := by
        rw [← hM_eq, ← rectOrbitLength_zero_one a hb.le]
        exact rectOrbitLength_mono ha.le hb.le (Nat.zero_le M₁) hM₂
      exact eq_of_le_of_le_of_mul_eq (mul_pos two_pos ha) (mul_pos two_pos hb)
        h2a_le_L₁ (h2b_le_L₁.trans h12) hmul'
  · left
    have h2b_le_L₂ : 2 * b ≤ L₂ := by
      rw [← hN_eq, ← rectOrbitLength_zero_one a hb.le]
      exact rectOrbitLength_mono ha.le hb.le (Nat.zero_le N₁) hN₂
    exact eq_of_le_of_le_of_mul_eq (mul_pos two_pos ha) (mul_pos two_pos hb)
      h2a_le_L₁ h2b_le_L₂ hmul'

/-- Among primitive periodic orbits (`rectPrimitiveOrbitLengthSet a b`) for $0 < a \le b$, the
area-compatibility criterion unconditionally isolates $(L_1, L_2) = (2a, 2b)$ without any
restriction on the aspect ratio $b / a$. -/
theorem eq_two_mul_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible {a b L₁ L₂ : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hL₁ : L₁ ∈ rectPrimitiveOrbitLengthSet a b)
    (hL₂ : L₂ ∈ rectPrimitiveOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair (a * b) L₁ L₂) :
    L₁ = 2 * a ∧ L₂ = 2 * b := by
  rcases areaCompatibleOrbitPair_classification ha hab
      (rectPrimitiveOrbitLengthSet_subset_rectOrbitLengthSet a b hL₁)
      (rectPrimitiveOrbitLengthSet_subset_rectOrbitLengthSet a b hL₂) hcompat with
    hfund | ⟨m₁, m₂, hm₁, hm₁₂, hL₁_eq, _, hb_eq⟩
  · exact hfund
  · exfalso
    have hb : 0 < b := ha.trans_le hab
    obtain ⟨P₁, P₂, hcop, hP_eq⟩ := hL₁
    rcases Nat.eq_zero_or_pos P₂ with rfl | hP₂
    · rw [(Nat.coprime_zero_right P₁).mp hcop, rectOrbitLength_one_zero ha.le b] at hP_eq
      have hm₁_cast : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
      nlinarith
    · have h2b_le : 2 * b ≤ L₁ := by
        rw [← hP_eq, ← rectOrbitLength_zero_one a hb.le]
        exact rectOrbitLength_mono ha.le hb.le (Nat.zero_le P₁) hP₂
      have hm₂_ge : (2 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₁.trans hm₁₂
      have hm₁_pos : 0 < (m₁ : ℝ) := by
        have hm₁_ge : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
        linarith
      have hL₁_lt_2b : L₁ < 2 * b := by
        rw [hL₁_eq, hb_eq]
        nlinarith
      linarith

/-- Side-length recovery corollary on `rectPrimitiveOrbitLengthSet a b` for $0 < a \le b$: any
area-compatible primitive periodic-orbit pair $(L_1, L_2)$ recovers $(a, b)$ via
`recoverSideFromOrbit`. -/
theorem recoverSideFromOrbit_eq_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible
    {a b L₁ L₂ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL₁ : L₁ ∈ rectPrimitiveOrbitLengthSet a b)
    (hL₂ : L₂ ∈ rectPrimitiveOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair (a * b) L₁ L₂) :
    recoverSideFromOrbit L₁ = a ∧ recoverSideFromOrbit L₂ = b := by
  obtain ⟨rfl, rfl⟩ :=
    eq_two_mul_of_mem_rectPrimitiveOrbitLengthSet_of_isAreaCompatible ha hab hL₁ hL₂ hcompat
  exact ⟨recoverSideFromOrbit_two_mul a, recoverSideFromOrbit_two_mul b⟩

/-- Across all nonzero periodic orbits (including harmonics) on $\Omega_{a,b}$ with $0 < a \le b$,
$(2a, 2b)$ is the unique area-compatible orbit pair if and only if $b / a$ is not a composite
natural-number product $m_1 m_2$ with $m_1, m_2 \ge 2$. -/
theorem unique_areaCompatibleOrbitPair_iff_not_composite_ratio {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∀ L₁ ∈ rectOrbitLengthSet a b, ∀ L₂ ∈ rectOrbitLengthSet a b,
      IsAreaCompatibleOrbitPair (a * b) L₁ L₂ → L₁ = 2 * a ∧ L₂ = 2 * b) ↔
      ¬ ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ b = ((m₁ * m₂ : ℕ) : ℝ) * a := by
  refine ⟨fun huniq ⟨m₁, m₂, hm₁, hm₂, hb_eq⟩ ↦ ?_, fun hnot L₁ hL₁ L₂ hL₂ hcompat ↦ ?_⟩
  · let k₁ : ℕ := min m₁ m₂
    let k₂ : ℕ := max m₁ m₂
    have hk₁ : 2 ≤ k₁ := le_min hm₁ hm₂
    have hk₂ : 2 ≤ k₂ := hm₁.trans (le_max_left m₁ m₂)
    have hk₁₂ : k₁ ≤ k₂ := min_le_max
    have hprod_nat : k₁ * k₂ = m₁ * m₂ := min_mul_max m₁ m₂
    let L₁ : ℝ := 2 * (k₁ : ℝ) * a
    let L₂ : ℝ := 2 * (k₂ : ℝ) * a
    have hL₁_mem : L₁ ∈ rectOrbitLengthSet a b :=
      ⟨k₁, 0, fun h0 ↦ by
        have hk0 : k₁ = 0 := congrArg Prod.fst h0
        omega, rectOrbitLength_mul_zero ha.le b k₁⟩
    have hL₂_mem : L₂ ∈ rectOrbitLengthSet a b :=
      ⟨k₂, 0, fun h0 ↦ by
        have hk0 : k₂ = 0 := congrArg Prod.fst h0
        omega, rectOrbitLength_mul_zero ha.le b k₂⟩
    have hcompat : IsAreaCompatibleOrbitPair (a * b) L₁ L₂ := by
      rw [isAreaCompatibleOrbitPair_iff_mul_eq]
      refine ⟨?_, ?_⟩
      · have hk_cast : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk₁₂
        nlinarith
      · dsimp only [L₁, L₂]
        rw [hb_eq, ← hprod_nat]
        push_cast
        ring
    have hL₁_eq := (huniq L₁ hL₁_mem L₂ hL₂_mem hcompat).1
    dsimp only [L₁] at hL₁_eq
    have hk₁_cast : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
    nlinarith
  · rcases areaCompatibleOrbitPair_classification ha hab hL₁ hL₂ hcompat with
      hfund | ⟨m₁, m₂, hm₁, hm₁₂, _, _, hb_eq⟩
    · exact hfund
    · exfalso
      refine hnot ⟨m₁, m₂, hm₁, hm₁.trans hm₁₂, ?_⟩
      push_cast
      exact hb_eq

/-- Across all nonzero periodic orbits (including harmonics) on $\Omega_{a,b}$ with $0 < a \le b$,
selecting an area-compatible orbit pair $(L_1, L_2)$ with minimal $L_1$ unconditionally isolates
$(L_1, L_2) = (2a, 2b)$ and recovers $(\mathrm{recoverSideFromOrbit}(L_1),
\mathrm{recoverSideFromOrbit}(L_2)) = (a, b)$ for every aspect ratio. -/
theorem isLeast_fst_areaCompatibleOrbitPair {a b L₁ L₂ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL₁ : L₁ ∈ rectOrbitLengthSet a b) (hL₂ : L₂ ∈ rectOrbitLengthSet a b)
    (hcompat : IsAreaCompatibleOrbitPair (a * b) L₁ L₂)
    (hmin : ∀ L₁' ∈ rectOrbitLengthSet a b, ∀ L₂' ∈ rectOrbitLengthSet a b,
      IsAreaCompatibleOrbitPair (a * b) L₁' L₂' → L₁ ≤ L₁') :
    (L₁ = 2 * a ∧ L₂ = 2 * b) ∧ (recoverSideFromOrbit L₁, recoverSideFromOrbit L₂) = (a, b) := by
  have hfund : L₁ = 2 * a ∧ L₂ = 2 * b := by
    rcases areaCompatibleOrbitPair_classification ha hab hL₁ hL₂ hcompat with
      hfund | ⟨m₁, _, hm₁, _, hL₁_eq, _, _⟩
    · exact hfund
    · exfalso
      have hle : L₁ ≤ 2 * a :=
        hmin (2 * a) (two_mul_left_mem_rectOrbitLengthSet ha.le b)
          (2 * b) (two_mul_right_mem_rectOrbitLengthSet a (ha.le.trans hab))
          (isAreaCompatibleOrbitPair_two_mul hab)
      have hm₁_cast : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
      nlinarith
  refine ⟨hfund, ?_⟩
  rw [hfund.1, hfund.2, recoverSideFromOrbit_two_mul, recoverSideFromOrbit_two_mul]

end SideLengthRecoveryAndAreaCompatibility

end Papers.arxiv_2511_23047

end
