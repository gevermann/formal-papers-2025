module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S. Dey, Frédéric Meunier, Diego
   Moran Ramirez, "Geoffrion's theorem beyond finiteness and rationality", arXiv:2510.10966,
   https://arxiv.org/abs/2510.10966. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10966.Counterexamples
public import Papers.arxiv_2510_10966.Defs
public import Papers.arxiv_2510_10966.SlaterAndLocallyPolyhedral

import Mathlib.NumberTheory.Real.Irrational

/-!
# Example 3.1: Strong Duality Without a Rational Separating Hyperplane (`arXiv:2510.10966`)

This module formalizes Example 3.1 (Section 3, concluding remarks) of Santanu S. Dey, Frédéric
Meunier, and Diego A. Morán R., *Geoffrion's theorem beyond finiteness and rationality*
(`arXiv:2510.10966`), under standard Lean axioms.

The example considers the rational half-line
$P = \{(x, y, z) \in \mathbb{R}^3 \mid x = 1,\, y = 1,\, z \ge 1\}$ and the integer points
$X = T \cap \mathbb{Z}^3$ of the irrational half-space
$T = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2}(x - y) + z \le 1\}$.
Although $\overline{\mathrm{conv}}(X) = T$ and the unique separating hyperplane between $P$ and
$T$ is the irrational hyperplane $\sqrt{2}(x - y) + z = 1$, the polyhedrality of $T$ together
with attainment of the closed convex-hull relaxation at $(1, 1, 1)$ yields strong Lagrangian
duality $v^L = \bar v^\star = v^\star = 1$ via Theorem 1.2 (`geoffrion_of_locallyPolyhedral`).

## Main declarations

- `Papers.arxiv_2510_10966.ex3P`, `Papers.arxiv_2510_10966.ex3T`,
  `Papers.arxiv_2510_10966.ex3X`, `Papers.arxiv_2510_10966.ex3A`,
  `Papers.arxiv_2510_10966.ex3b`, `Papers.arxiv_2510_10966.ex3c`:
  the half-line, irrational half-space, integer ground set, and linear program data.
- `Papers.arxiv_2510_10966.ex3_constraintSet_eq_ex3P`,
  `Papers.arxiv_2510_10966.ex3_isRationalSystem`:
  exact representation of $P$ as a rational system $A x \ge b$.
- `Papers.arxiv_2510_10966.ex3_closure_convexHull_eq`:
  $\overline{\mathrm{conv}}(X) = T$.
- `Papers.arxiv_2510_10966.ex3_separating_hyperplane_eq_smul`,
  `Papers.arxiv_2510_10966.ex3_no_rational_separating_hyperplane`:
  uniqueness and irrationality of the hyperplane separating $T$ and $P$.
- `Papers.arxiv_2510_10966.ex3_closedGeoffrionFeasible_eq`,
  `Papers.arxiv_2510_10966.ex3_geoffrionFeasible_eq`,
  `Papers.arxiv_2510_10966.ex3_geoffrionVal_eq`,
  `Papers.arxiv_2510_10966.ex3_closedGeoffrionVal_eq`,
  `Papers.arxiv_2510_10966.ex3_isClosedGeoffrionOptimal`,
  `Papers.arxiv_2510_10966.ex3_isLocallyPolyhedral`,
  `Papers.arxiv_2510_10966.ex3_lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal`:
  exact feasible regions, local polyhedrality of $\overline{\mathrm{conv}}(X)$, optimality of
  $(1, 1, 1)$, and strong duality $v^L = \bar v^\star = v^\star = 1$.

## Source correspondence

- Example 3.1 and `\label{eq:ex3}` (`main.tex:487-502`):
  all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10966

open Matrix Set

section Data

/-- The rational half-line $P = \{(x, y, z) \in \mathbb{R}^3 \mid x = 1,\, y = 1,\, z \ge 1\}$. -/
def ex3P : Set (Fin 3 → ℝ) :=
  {p | p 0 = 1 ∧ p 1 = 1 ∧ 1 ≤ p 2}

lemma ex3P_def : ex3P = {p : Fin 3 → ℝ | p 0 = 1 ∧ p 1 = 1 ∧ 1 ≤ p 2} := by rfl

@[simp]
lemma mem_ex3P_iff {p : Fin 3 → ℝ} :
    p ∈ ex3P ↔ p 0 = 1 ∧ p 1 = 1 ∧ 1 ≤ p 2 := by rfl

/-- The non-rational half-space
$T = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2}(x - y) + z \le 1\}$. -/
def ex3T : Set (Fin 3 → ℝ) :=
  {p | Real.sqrt 2 * (p 0 - p 1) + p 2 ≤ 1}

lemma ex3T_def : ex3T = {p : Fin 3 → ℝ | Real.sqrt 2 * (p 0 - p 1) + p 2 ≤ 1} := by rfl

@[simp]
lemma mem_ex3T_iff {p : Fin 3 → ℝ} :
    p ∈ ex3T ↔ Real.sqrt 2 * (p 0 - p 1) + p 2 ≤ 1 := by rfl

/-- The integer-point ground set $X = T \cap \mathbb{Z}^3$. -/
def ex3X : Set (Fin 3 → ℝ) :=
  ex3T ∩ intPoints (Fin 3)

lemma ex3X_def : ex3X = ex3T ∩ intPoints (Fin 3) := by rfl

@[simp]
lemma mem_ex3X_iff {p : Fin 3 → ℝ} :
    p ∈ ex3X ↔ p ∈ ex3T ∧ p ∈ intPoints (Fin 3) := by rfl

/-- Constraint matrix $A$ encoding $x \ge 1$, $-x \ge -1$, $y \ge 1$, $-y \ge -1$, $z \ge 1$. -/
def ex3A : Matrix (Fin 5) (Fin 3) ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1]]

lemma ex3A_def :
    ex3A = ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1]] := by rfl

/-- Right-hand side vector $b = (1, -1, 1, -1, 1)$ of the linear system defining $P$. -/
def ex3b : Fin 5 → ℝ :=
  ![1, -1, 1, -1, 1]

lemma ex3b_def : ex3b = ![1, -1, 1, -1, 1] := by rfl

/-- Objective vector $c = (0, 0, 1)$ minimizing $z$. -/
def ex3c : Fin 3 → ℝ :=
  ![0, 0, 1]

lemma ex3c_def : ex3c = ![0, 0, 1] := by rfl

@[simp]
lemma ex3A_mulVec_zero (p : Fin 3 → ℝ) : (ex3A *ᵥ p) 0 = p 0 := by
  simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex3A_mulVec_one (p : Fin 3 → ℝ) : (ex3A *ᵥ p) 1 = -p 0 := by
  simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex3A_mulVec_two (p : Fin 3 → ℝ) : (ex3A *ᵥ p) 2 = p 1 := by
  simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex3A_mulVec_three (p : Fin 3 → ℝ) : (ex3A *ᵥ p) 3 = -p 1 := by
  simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex3A_mulVec_four (p : Fin 3 → ℝ) : (ex3A *ᵥ p) 4 = p 2 := by
  simp [ex3A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex3b_zero : ex3b 0 = 1 := by simp [ex3b_def]

@[simp]
lemma ex3b_one : ex3b 1 = -1 := by simp [ex3b_def]

@[simp]
lemma ex3b_two : ex3b 2 = 1 := by simp [ex3b_def]

@[simp]
lemma ex3b_three : ex3b 3 = -1 := by simp [ex3b_def]

@[simp]
lemma ex3b_four : ex3b 4 = 1 := by simp [ex3b_def]

@[simp]
lemma ex3c_zero : ex3c 0 = 0 := by simp [ex3c_def]

@[simp]
lemma ex3c_one : ex3c 1 = 0 := by simp [ex3c_def]

@[simp]
lemma ex3c_two : ex3c 2 = 1 := by simp [ex3c_def]

@[simp]
lemma ex3c_dotProduct (p : Fin 3 → ℝ) : ex3c ⬝ᵥ p = p 2 := by
  simp [ex3c_def, dotProduct, Fin.sum_univ_three]

/-- The inequality system `ex3b ≤ ex3A *ᵥ p` cuts out exactly the half-line `ex3P`. -/
theorem ex3_constraintSet_eq_ex3P :
    {p : Fin 3 → ℝ | ex3b ≤ ex3A *ᵥ p} = ex3P := by
  ext p
  simp only [mem_ofPred_eq, mem_ex3P_iff]
  constructor
  · intro h
    have h0 : 1 ≤ p 0 := by simpa using h 0
    have h1 : -1 ≤ -p 0 := by simpa using h 1
    have h2 : 1 ≤ p 1 := by simpa using h 2
    have h3 : -1 ≤ -p 1 := by simpa using h 3
    have h4 : 1 ≤ p 2 := by simpa using h 4
    exact ⟨by linarith, by linarith, h4⟩
  · rintro ⟨hp0, hp1, hp2⟩ i
    fin_cases i <;> simp [hp0, hp1, hp2]

/-- The linear constraint system `(ex3A, ex3b)` has rational data. -/
theorem ex3_isRationalSystem : IsRationalSystem ex3A ex3b := by
  rw [isRationalSystem_iff]
  have h0 : (0 : ℝ) = ((0 : ℚ) : ℝ) := by norm_num
  have h1 : (1 : ℝ) = ((1 : ℚ) : ℝ) := by norm_num
  have hm1 : (-1 : ℝ) = ((-1 : ℚ) : ℝ) := by norm_num
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [ex3A_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact ⟨0, h0⟩
      | exact ⟨1, h1⟩
      | exact ⟨-1, hm1⟩
  · fin_cases i <;> simp only [ex3b_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first
      | exact ⟨1, h1⟩
      | exact ⟨-1, hm1⟩

end Data

section ClosureConvexHull

private lemma isClosed_ex3T : IsClosed ex3T := by
  rw [ex3T_def]
  have hcont : Continuous (fun p : Fin 3 → ℝ ↦ Real.sqrt 2 * (p 0 - p 1) + p 2) :=
    (continuous_const.mul ((continuous_apply 0).sub (continuous_apply 1))).add (continuous_apply 2)
  exact isClosed_le hcont continuous_const

private lemma convex_ex3T : Convex ℝ ex3T := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ex3T_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp₁ hp₂ ⊢
  have hcomb :
      Real.sqrt 2 * (a * p₁ 0 + b * p₂ 0 - (a * p₁ 1 + b * p₂ 1)) + (a * p₁ 2 + b * p₂ 2) =
        a * (Real.sqrt 2 * (p₁ 0 - p₁ 1) + p₁ 2) + b * (Real.sqrt 2 * (p₂ 0 - p₂ 1) + p₂ 2) := by
    ring
  rw [hcomb]
  nlinarith

private lemma int3_mem_intPoints (a b c : ℤ) :
    ![(a : ℝ), (b : ℝ), (c : ℝ)] ∈ intPoints (Fin 3) := by
  rw [mem_intPoints_iff]
  intro i
  fin_cases i
  · exact ⟨a, by simp⟩
  · exact ⟨b, by simp⟩
  · exact ⟨c, by simp⟩

private lemma convex_preimage_add_convexHull_ex3X (v : Fin 3 → ℝ) :
    Convex ℝ {q : Fin 3 → ℝ | q + v ∈ convexHull ℝ ex3X} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  change (a • q₁ + b • q₂) + v ∈ convexHull ℝ ex3X
  have heq : (a • q₁ + b • q₂) + v = a • (q₁ + v) + b • (q₂ + v) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(v i) * hab
  rw [heq]
  exact (convex_convexHull ℝ ex3X) hq₁ hq₂ ha hb hab

private lemma convexHull_ex3X_add_int_smul_diag {q : Fin 3 → ℝ} (hq : q ∈ convexHull ℝ ex3X)
    (k : ℤ) : q + (k : ℝ) • ![1, 1, 0] ∈ convexHull ℝ ex3X := by
  refine convexHull_min ?_ (convex_preimage_add_convexHull_ex3X ((k : ℝ) • ![1, 1, 0])) hq
  intro x hx
  refine subset_convexHull ℝ ex3X ⟨?_, ?_⟩
  · simp only [mem_ex3T_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, add_zero]
    linarith [mem_ex3T_iff.mp hx.1]
  · rw [mem_intPoints_iff]
    intro i
    rcases (mem_intPoints_iff.mp hx.2) i with ⟨z, hz⟩
    fin_cases i
    · exact ⟨z + k, by simp [hz]⟩
    · exact ⟨z + k, by simp [hz]⟩
    · exact ⟨z, by simp [hz]⟩

private lemma convexHull_ex3X_add_smul_diag {q : Fin 3 → ℝ} (hq : q ∈ convexHull ℝ ex3X)
    (r : ℝ) : q + r • ![1, 1, 0] ∈ convexHull ℝ ex3X := by
  let k : ℤ := ⌊r⌋
  let s : ℝ := r - (k : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le r)
  have hs1 : s ≤ 1 := by
    have hlt : r < (k : ℝ) + 1 := Int.lt_floor_add_one r
    change r - (k : ℝ) ≤ 1
    linarith
  have h1 : q + (k : ℝ) • ![1, 1, 0] ∈ convexHull ℝ ex3X :=
    convexHull_ex3X_add_int_smul_diag hq k
  have h2 : q + ((k + 1 : ℤ) : ℝ) • ![1, 1, 0] ∈ convexHull ℝ ex3X :=
    convexHull_ex3X_add_int_smul_diag hq (k + 1)
  have heq :
      q + r • ![1, 1, 0] =
        (1 - s) • (q + (k : ℝ) • ![1, 1, 0]) + s • (q + ((k + 1 : ℤ) : ℝ) • ![1, 1, 0]) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_one, s]
    ring
  rw [heq]
  exact (convex_convexHull ℝ ex3X) h1 h2 (by linarith) hs0 (by ring)

private lemma convexHull_ex3X_sub_nat_smul_e3 {q : Fin 3 → ℝ} (hq : q ∈ convexHull ℝ ex3X)
    (n : ℕ) : q - (n : ℝ) • ![0, 0, 1] ∈ convexHull ℝ ex3X := by
  have hsub_eq :
      q - (n : ℝ) • ![0, 0, 1] = q + (-(n : ℝ)) • ![0, 0, 1] := by
    ext i
    fin_cases i <;> simp [sub_eq_add_neg]
  rw [hsub_eq]
  refine convexHull_min ?_ (convex_preimage_add_convexHull_ex3X ((-(n : ℝ)) • ![0, 0, 1])) hq
  intro x hx
  refine subset_convexHull ℝ ex3X ⟨?_, ?_⟩
  · simp only [mem_ex3T_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, mul_one, add_zero]
    linarith [mem_ex3T_iff.mp hx.1, Nat.cast_nonneg (α := ℝ) n]
  · rw [mem_intPoints_iff]
    intro i
    rcases (mem_intPoints_iff.mp hx.2) i with ⟨z, hz⟩
    fin_cases i
    · exact ⟨z, by simp [hz]⟩
    · exact ⟨z, by simp [hz]⟩
    · exact ⟨z - (n : ℤ), by simp [hz, sub_eq_add_neg]⟩

private lemma convexHull_ex3X_sub_smul_e3 {q : Fin 3 → ℝ} (hq : q ∈ convexHull ℝ ex3X)
    {s : ℝ} (hs : 0 ≤ s) : q - s • ![0, 0, 1] ∈ convexHull ℝ ex3X := by
  let n : ℕ := ⌊s⌋₊
  let t : ℝ := s - (n : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hs)
  have ht1 : t ≤ 1 := by
    have hlt := Nat.lt_floor_add_one s
    dsimp [t, n]
    linarith
  have h1 : q - (n : ℝ) • ![0, 0, 1] ∈ convexHull ℝ ex3X :=
    convexHull_ex3X_sub_nat_smul_e3 hq n
  have h2 : q - ((n + 1 : ℕ) : ℝ) • ![0, 0, 1] ∈ convexHull ℝ ex3X :=
    convexHull_ex3X_sub_nat_smul_e3 hq (n + 1)
  have heq :
      q - s • ![0, 0, 1] =
        (1 - t) • (q - (n : ℝ) • ![0, 0, 1]) + t • (q - ((n + 1 : ℕ) : ℝ) • ![0, 0, 1]) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      t]
    ring
  rw [heq]
  exact (convex_convexHull ℝ ex3X) h1 h2 (by linarith) ht0 (by ring)

/-- The closed convex hull of $X = T \cap \mathbb{Z}^3$ equals the full irrational
half-space $T$. -/
theorem ex3_closure_convexHull_eq : closure (convexHull ℝ ex3X) = ex3T := by
  refine Subset.antisymm
    (closure_minimal (convexHull_min inter_subset_left convex_ex3T) isClosed_ex3T) ?_
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δBound : ℝ := min (ε / 2) (1 / 2)
  have hδBound_pos : 0 < δBound := lt_min (half_pos hε) (by norm_num)
  have hδBound_lt_eps : δBound < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδBound_le_half : δBound ≤ 1 / 2 := min_le_right _ _
  rcases exists_pell_sqrt_two_approx (|p 0 - p 1| + 1) δBound hδBound_pos with
    ⟨x_k, y_k, hx_gt, hδ_pos, hδ_lt⟩
  let δ_k : ℝ := Real.sqrt 2 * (x_k : ℝ) - (y_k : ℝ)
  have hδk_pos : 0 < δ_k := hδ_pos
  have hδk_lt : δ_k < δBound := hδ_lt
  have hδk_lt_half : δ_k < 1 / 2 := lt_of_lt_of_le hδk_lt hδBound_le_half
  let m : ℕ := ⌊1 / δ_k⌋₊
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 / δ_k := by
      rw [le_div_iff₀ hδk_pos]
      linarith
    have hm_nat : 1 ≤ m := Nat.le_floor (by simpa using h1)
    exact_mod_cast hm_nat
  have hmδ_le : (m : ℝ) * δ_k ≤ 1 := by
    have hfl : (m : ℝ) ≤ 1 / δ_k := Nat.floor_le (by positivity)
    exact (le_div_iff₀ hδk_pos).mp hfl
  have hmδ_gt : 1 - δBound < (m : ℝ) * δ_k := by
    have hfl : 1 / δ_k < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ_k)
    have hmul : 1 < ((m : ℝ) + 1) * δ_k := (div_lt_iff₀ hδk_pos).mp hfl
    linarith
  let v₁ : Fin 3 → ℝ := ![((m * x_k : ℕ) : ℝ), 0, -((m * y_k : ℕ) : ℝ)]
  let v₂ : Fin 3 → ℝ := ![-(x_k : ℝ), 0, 1 + (y_k : ℝ)]
  have hv₁_val : Real.sqrt 2 * (v₁ 0 - v₁ 1) + v₁ 2 = (m : ℝ) * δ_k := by
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_mul, δ_k]
    ring
  have hv₂_val : Real.sqrt 2 * (v₂ 0 - v₂ 1) + v₂ 2 = 1 - δ_k := by
    simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, δ_k]
    ring
  have hv₁_mem : v₁ ∈ ex3X := by
    refine ⟨?_, ?_⟩
    · rw [mem_ex3T_iff, hv₁_val]
      exact hmδ_le
    · simpa [v₁] using int3_mem_intPoints ((m * x_k : ℕ) : ℤ) 0 (-((m * y_k : ℕ) : ℤ))
  have hv₂_mem : v₂ ∈ ex3X := by
    refine ⟨?_, ?_⟩
    · rw [mem_ex3T_iff, hv₂_val]
      linarith
    · simpa [v₂] using int3_mem_intPoints (-(x_k : ℤ)) 0 (1 + (y_k : ℤ))
  have hv₂_lt : v₂ 0 < p 0 - p 1 := by
    have habs : -(p 0 - p 1) ≤ |p 0 - p 1| := neg_le_abs (p 0 - p 1)
    simp only [v₂, Matrix.cons_val_zero]
    linarith
  have hv₁_gt : p 0 - p 1 < v₁ 0 := by
    have habs : p 0 - p 1 ≤ |p 0 - p 1| := le_abs_self (p 0 - p 1)
    have hxk_nonneg : (0 : ℝ) ≤ (x_k : ℝ) := Nat.cast_nonneg x_k
    have hmx : (x_k : ℝ) ≤ (m : ℝ) * (x_k : ℝ) := by nlinarith
    simp only [v₁, Matrix.cons_val_zero, Nat.cast_mul]
    linarith
  have hden_pos : 0 < v₁ 0 - v₂ 0 := by linarith
  let t : ℝ := ((p 0 - p 1) - v₂ 0) / (v₁ 0 - v₂ 0)
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  let w₀ : Fin 3 → ℝ := t • v₁ + (1 - t) • v₂
  have hw₀_mem : w₀ ∈ convexHull ℝ ex3X :=
    (convex_convexHull ℝ ex3X) (subset_convexHull ℝ ex3X hv₁_mem)
      (subset_convexHull ℝ ex3X hv₂_mem) ht_pos.le (by linarith) (by ring)
  have hw₀_0 : w₀ 0 = p 0 - p 1 := by
    simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
    field_simp [hden_pos.ne']
    ring
  have hw₀_1 : w₀ 1 = 0 := by
    simp [w₀, v₁, v₂]
  have hw₀_val :
      Real.sqrt 2 * (w₀ 0 - w₀ 1) + w₀ 2 = t * ((m : ℝ) * δ_k) + (1 - t) * (1 - δ_k) := by
    have hlin :
        Real.sqrt 2 * (w₀ 0 - w₀ 1) + w₀ 2 =
          t * (Real.sqrt 2 * (v₁ 0 - v₁ 1) + v₁ 2) +
            (1 - t) * (Real.sqrt 2 * (v₂ 0 - v₂ 1) + v₂ 2) := by
      simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin, hv₁_val, hv₂_val]
  have hw₀_le1 : Real.sqrt 2 * (w₀ 0 - w₀ 1) + w₀ 2 ≤ 1 := by
    rw [hw₀_val]
    nlinarith
  have hw₀_gt : 1 - δBound < Real.sqrt 2 * (w₀ 0 - w₀ 1) + w₀ 2 := by
    rw [hw₀_val]
    nlinarith
  let w₁ : Fin 3 → ℝ := w₀ + p 1 • ![1, 1, 0]
  have hw₁_mem : w₁ ∈ convexHull ℝ ex3X := convexHull_ex3X_add_smul_diag hw₀_mem (p 1)
  let gap : ℝ := 1 - (Real.sqrt 2 * (p 0 - p 1) + p 2)
  have hgap_nonneg : 0 ≤ gap := sub_nonneg.mpr (mem_ex3T_iff.mp hp)
  let w : Fin 3 → ℝ := w₁ - gap • ![0, 0, 1]
  have hw_mem : w ∈ convexHull ℝ ex3X := convexHull_ex3X_sub_smul_e3 hw₁_mem hgap_nonneg
  refine ⟨w, hw_mem, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · have hw0 : w 0 = p 0 := by
      simp only [w, w₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one, mul_zero, sub_zero, hw₀_0]
      ring
    simpa [Real.dist_eq, hw0] using hε
  · have hw1 : w 1 = p 1 := by
      simp only [w, w₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero, sub_zero, hw₀_1, zero_add]
    simpa [Real.dist_eq, hw1] using hε
  · have hw2 : p 2 - w 2 = 1 - (Real.sqrt 2 * (w₀ 0 - w₀ 1) + w₀ 2) := by
      simp only [w, w₁, gap, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero,
        hw₀_0, hw₀_1, sub_zero]
      ring
    change dist (p 2) (w 2) < ε
    rw [Real.dist_eq, hw2, abs_of_nonneg (by linarith)]
    linarith

end ClosureConvexHull

section SeparatingHyperplane

/-- Any nonzero hyperplane `(a, β)` separating `ex3T` from `ex3P` is a positive scalar multiple
of `(![Real.sqrt 2, -Real.sqrt 2, 1], 1)`. -/
theorem ex3_separating_hyperplane_eq_smul
    {a : Fin 3 → ℝ} {β : ℝ} (ha : a ≠ 0)
    (hT : ∀ u ∈ ex3T, a ⬝ᵥ u ≤ β) (hP : ∀ u ∈ ex3P, β ≤ a ⬝ᵥ u) :
    0 < a 2 ∧ a = a 2 • ![Real.sqrt 2, -Real.sqrt 2, 1] ∧ β = a 2 := by
  have h111_T : (![1, 1, 1] : Fin 3 → ℝ) ∈ ex3T := by simp
  have h111_P : (![1, 1, 1] : Fin 3 → ℝ) ∈ ex3P := by simp
  have hβ_eq : β = a 0 + a 1 + a 2 := by
    have h1 := hT ![1, 1, 1] h111_T
    have h2 := hP ![1, 1, 1] h111_P
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at h1 h2
    linarith
  have hdiag : ∀ t : ℝ, t * (a 0 + a 1) ≤ 0 := by
    intro t
    have hu : (![1 + t, 1 + t, 1] : Fin 3 → ℝ) ∈ ex3T := by simp
    have hle := hT ![1 + t, 1 + t, 1] hu
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hle
    linarith
  have ha01 : a 0 + a 1 = 0 := by
    have hpos := hdiag 1
    have hneg := hdiag (-1)
    linarith
  have hβ_a2 : β = a 2 := by linarith
  have hslope : ∀ t : ℝ, t * (a 0 - Real.sqrt 2 * a 2) ≤ 0 := by
    intro t
    have hv : (![1 + t, 1, 1 - Real.sqrt 2 * t] : Fin 3 → ℝ) ∈ ex3T := by
      simp only [mem_ex3T_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linarith
    have hle := hT ![1 + t, 1, 1 - Real.sqrt 2 * t] hv
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hle
    linarith
  have ha0 : a 0 = Real.sqrt 2 * a 2 := by
    have hpos := hslope 1
    have hneg := hslope (-1)
    linarith
  have ha1 : a 1 = -Real.sqrt 2 * a 2 := by linarith
  have ha_eq : a = a 2 • ![Real.sqrt 2, -Real.sqrt 2, 1] := by
    ext i
    fin_cases i
    · simp [ha0, mul_comm]
    · simp [ha1, mul_comm]
    · simp
  have ha2_nonneg : 0 ≤ a 2 := by
    have h112 : (![1, 1, 2] : Fin 3 → ℝ) ∈ ex3P := by
      simp only [mem_ex3P_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num
    have hle := hP ![1, 1, 2] h112
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hle
    linarith
  have ha2_ne : a 2 ≠ 0 := by
    intro h0
    apply ha
    rw [ha_eq, h0, zero_smul]
  exact ⟨lt_of_le_of_ne ha2_nonneg ha2_ne.symm, ha_eq, hβ_a2⟩

/-- No rational hyperplane separates `ex3T` and `ex3P`. -/
theorem ex3_no_rational_separating_hyperplane
    {a : Fin 3 → ℝ} {β : ℝ} (ha : a ≠ 0)
    (hT : ∀ u ∈ ex3T, a ⬝ᵥ u ≤ β) (hP : ∀ u ∈ ex3P, β ≤ a ⬝ᵥ u) :
    ¬ ∀ j : Fin 3, ∃ q : ℚ, a j = (q : ℝ) := by
  intro hrat
  obtain ⟨ha2_pos, ha_eq, _⟩ := ex3_separating_hyperplane_eq_smul ha hT hP
  obtain ⟨q₀, hq₀⟩ := hrat 0
  obtain ⟨q₂, hq₂⟩ := hrat 2
  have ha0 : a 0 = a 2 * Real.sqrt 2 := by
    have h := congrFun ha_eq 0
    simpa using h
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := by linarith
  have hsqrt : ((q₀ / q₂ : ℚ) : ℝ) = Real.sqrt 2 := by
    rw [Rat.cast_div, div_eq_iff hq₂_ne, ← hq₀, ← hq₂, ha0, mul_comm]
  exact irrational_sqrt_two ⟨q₀ / q₂, hsqrt⟩

end SeparatingHyperplane

section DualityAndValues

private lemma one_mem_ex3X : (![1, 1, 1] : Fin 3 → ℝ) ∈ ex3X := by
  refine ⟨by simp, ?_⟩
  simpa using int3_mem_intPoints 1 1 1

/-- The closed convex-hull relaxation feasible region is the singleton $\{(1, 1, 1)\}$. -/
theorem ex3_closedGeoffrionFeasible_eq :
    closedGeoffrionFeasible ex3A ex3b ex3X = {![1, 1, 1]} := by
  ext p
  rw [mem_closedGeoffrionFeasible_iff, ex3_closure_convexHull_eq]
  have hA : ex3b ≤ ex3A *ᵥ p ↔ p ∈ ex3P := by
    simpa [mem_ofPred_eq] using Set.ext_iff.mp ex3_constraintSet_eq_ex3P p
  rw [hA, mem_ex3T_iff, mem_ex3P_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hT, hp0, hp1, hp2⟩
    have hp2_eq : p 2 = 1 := by
      rw [hp0, hp1, sub_self, mul_zero, zero_add] at hT
      linarith
    ext i
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2_eq
  · rintro rfl
    simp

/-- The convex-hull relaxation feasible region is the singleton $\{(1, 1, 1)\}$. -/
theorem ex3_geoffrionFeasible_eq :
    geoffrionFeasible ex3A ex3b ex3X = {![1, 1, 1]} := by
  refine Subset.antisymm ?_ ?_
  · exact (geoffrionFeasible_subset_closedGeoffrionFeasible ex3A ex3b ex3X).trans
      ex3_closedGeoffrionFeasible_eq.subset
  · rw [singleton_subset_iff, mem_geoffrionFeasible_iff]
    refine ⟨subset_convexHull ℝ ex3X one_mem_ex3X, ?_⟩
    have hP : (![1, 1, 1] : Fin 3 → ℝ) ∈ ex3P := by simp
    exact (Set.ext_iff.mp ex3_constraintSet_eq_ex3P ![1, 1, 1]).mpr hP

/-- The convex-hull relaxation optimal value is $v^\star = 1$. -/
theorem ex3_geoffrionVal_eq : geoffrionVal ex3A ex3b ex3c ex3X = 1 := by
  rw [geoffrionVal_def, ex3_geoffrionFeasible_eq]
  simp

/-- The closed convex-hull relaxation optimal value is $\bar v^\star = 1$. -/
theorem ex3_closedGeoffrionVal_eq : closedGeoffrionVal ex3A ex3b ex3c ex3X = 1 := by
  rw [closedGeoffrionVal_def, ex3_closedGeoffrionFeasible_eq]
  simp

/-- The point $(1, 1, 1)$ is an optimal solution of the closed convex-hull relaxation. -/
theorem ex3_isClosedGeoffrionOptimal :
    IsClosedGeoffrionOptimal ex3A ex3b ex3c ex3X ![1, 1, 1] := by
  rw [isClosedGeoffrionOptimal_iff, ex3_closedGeoffrionFeasible_eq]
  exact ⟨rfl, fun x hx ↦ by rw [mem_singleton_iff.mp hx]⟩

/-- The closed convex hull $\overline{\mathrm{conv}}(X)$ is a half-space and therefore locally
polyhedral. -/
theorem ex3_isLocallyPolyhedral : IsLocallyPolyhedral (closure (convexHull ℝ ex3X)) := by
  rw [ex3_closure_convexHull_eq]
  let D : Matrix (Fin 1) (Fin 3) ℝ := ![![-Real.sqrt 2, Real.sqrt 2, -1]]
  let e : Fin 1 → ℝ := ![-1]
  have hT : ex3T = {x : Fin 3 → ℝ | e ≤ D *ᵥ x} := by
    ext x
    simp only [mem_ex3T_iff, mem_ofPred_eq, Pi.le_def, Fin.forall_fin_one,
      D, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro h <;> linarith
  rw [hT]
  exact isLocallyPolyhedral_of_halfspace D e

/-- Strong Lagrangian duality holds for `(ex3A, ex3b, ex3c, ex3X)` with
$v^L = \bar v^\star = v^\star = 1$. -/
theorem ex3_lagrangianVal_eq_closedGeoffrionVal_eq_geoffrionVal :
    lagrangianVal ex3A ex3b ex3c ex3X = closedGeoffrionVal ex3A ex3b ex3c ex3X ∧
      closedGeoffrionVal ex3A ex3b ex3c ex3X = geoffrionVal ex3A ex3b ex3c ex3X ∧
      geoffrionVal ex3A ex3b ex3c ex3X = 1 := by
  refine ⟨geoffrion_of_locallyPolyhedral ex3A ex3b ex3c ex3X ex3_isLocallyPolyhedral
    ⟨![1, 1, 1], ex3_isClosedGeoffrionOptimal⟩, ?_, ex3_geoffrionVal_eq⟩
  rw [ex3_closedGeoffrionVal_eq, ex3_geoffrionVal_eq]

end DualityAndValues

end Papers.arxiv_2510_10966
