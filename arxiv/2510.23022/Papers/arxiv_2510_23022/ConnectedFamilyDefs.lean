module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc
public import Papers.arxiv_2510_23022.ComponentGenFuncs
public import Papers.arxiv_2510_23022.SparseProductFormulas
public import Papers.arxiv_2510_23022.SparseProductBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected Family Definitions, Hypercube Decoding, and Corner Evaluation

Definitions and basic structural lemmas for Section 4.3.4 (`\ref{sssection: finish}`) of
Isaac Rajagopal, *Possible Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026):

* `IsConnectedFamily` and union closure `IsConnectedFamily.union` for overlapping intervals.
* Hypercube parameter bounds `abBounds`, coordinate decoding (`abS`, `abT`, `abJ`, `abTh`,
  `abPoint`), the parameterized family `abFamily h b c`, and its boundary corners `abCornerOne`,
  `abCornerLast`.
* Parameter admissibility (`abPoint_params`), corner membership/formulas, and single-coordinate
  increment equations (`abPoint_update_even`, `abPoint_update_odd`, `abPoint_update_last`).

## Main declarations

* `Papers.arxiv_2510_23022.IsConnectedFamily`, `Papers.arxiv_2510_23022.IsConnectedFamily.union`
* `Papers.arxiv_2510_23022.abBounds`, `Papers.arxiv_2510_23022.abS`,
  `Papers.arxiv_2510_23022.abT`, `Papers.arxiv_2510_23022.abJ`,
  `Papers.arxiv_2510_23022.abTh`, `Papers.arxiv_2510_23022.abPoint`,
  `Papers.arxiv_2510_23022.abFamily`
* `Papers.arxiv_2510_23022.abCornerOne`, `Papers.arxiv_2510_23022.abCornerLast`
* `Papers.arxiv_2510_23022.c_ge_pow_of_le_sub_floor`,
  `Papers.arxiv_2510_23022.abPoint_params`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.4:
* Definition of connected family (L694–696): `IsConnectedFamily`.
* Construction of `\cala_b` and coordinate bounds `\eqref{eqxi}`–`\eqref{eqvalni}` (L554–559,
  L698–701): `abBounds`, `abPoint`, `abFamily`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section ConnectedFamilyDef

/-- A finite family `𝒜` of `k`-element subsets of `X` is `h`-connected if its `h`-fold sumset
cardinalities `{|h A| : A ∈ 𝒜}` form an integer interval `[a, b]`. -/
def IsConnectedFamily {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h k : ℕ) (𝒜 : Finset (Finset X)) : Prop :=
  (∀ A ∈ 𝒜, A.card = k) ∧
    ∃ a b : ℕ, {n : ℕ | ∃ A ∈ 𝒜, (h • A).card = n} = Set.Icc a b

theorem isConnectedFamily_def {X : Type*} [AddCommMonoid X] [DecidableEq X]
    (h k : ℕ) (𝒜 : Finset (Finset X)) :
    IsConnectedFamily h k 𝒜 =
      ((∀ A ∈ 𝒜, A.card = k) ∧
        ∃ a b : ℕ, {n : ℕ | ∃ A ∈ 𝒜, (h • A).card = n} = Set.Icc a b) := by
  rfl

@[simp, grind =]
theorem isConnectedFamily_iff {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {h k : ℕ} {𝒜 : Finset (Finset X)} :
    IsConnectedFamily h k 𝒜 ↔
      (∀ A ∈ 𝒜, A.card = k) ∧
        ∃ a b : ℕ, {n : ℕ | ∃ A ∈ 𝒜, (h • A).card = n} = Set.Icc a b := by
  rfl

/-- Two `h`-connected families of `k`-element sets whose `h`-fold sumset size intervals overlap
form an `h`-connected union. -/
theorem IsConnectedFamily.union {X : Type*} [AddCommMonoid X] [DecidableEq X]
    {h k : ℕ} {𝒜 ℬ : Finset (Finset X)} (h𝒜 : IsConnectedFamily h k 𝒜)
    (hℬ : IsConnectedFamily h k ℬ)
    (hinter : ∃ A ∈ 𝒜, ∃ B ∈ ℬ, (h • A).card = (h • B).card) :
    IsConnectedFamily h k (𝒜 ∪ ℬ) := by
  classical
  refine ⟨fun A hA ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hA with hA1 | hA2
    · exact h𝒜.1 A hA1
    · exact hℬ.1 A hA2
  · obtain ⟨a₁, b₁, hI₁⟩ := h𝒜.2
    obtain ⟨a₂, b₂, hI₂⟩ := hℬ.2
    obtain ⟨A, hA, B, hB, hcard⟩ := hinter
    have hm₁ : (h • A).card ∈ Set.Icc a₁ b₁ := by rw [← hI₁]; exact ⟨A, hA, rfl⟩
    have hm₂ : (h • A).card ∈ Set.Icc a₂ b₂ := by rw [← hI₂]; exact ⟨B, hB, hcard.symm⟩
    rw [Set.mem_Icc] at hm₁ hm₂
    refine ⟨min a₁ a₂, max b₁ b₂, ?_⟩
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_Icc]
    constructor
    · rintro ⟨C, hC | hC, rfl⟩
      · have hc : (h • C).card ∈ Set.Icc a₁ b₁ := by rw [← hI₁]; exact ⟨C, hC, rfl⟩
        rw [Set.mem_Icc] at hc
        exact ⟨le_trans (min_le_left _ _) hc.1, le_trans hc.2 (le_max_left _ _)⟩
      · have hc : (h • C).card ∈ Set.Icc a₂ b₂ := by rw [← hI₂]; exact ⟨C, hC, rfl⟩
        rw [Set.mem_Icc] at hc
        exact ⟨le_trans (min_le_right _ _) hc.1, le_trans hc.2 (le_max_right _ _)⟩
    · rintro ⟨hmin, hmax⟩
      rcases le_or_gt n b₁ with hnb₁ | hnb₁
      · rcases le_or_gt a₁ n with ha₁n | ha₁n
        · have hn : n ∈ {m : ℕ | ∃ A ∈ 𝒜, (h • A).card = m} := by
            rw [hI₁]; exact ⟨ha₁n, hnb₁⟩
          obtain ⟨C, hC, hCn⟩ := hn; exact ⟨C, Or.inl hC, hCn⟩
        · have hn : n ∈ {m : ℕ | ∃ B ∈ ℬ, (h • B).card = m} := by
            rw [hI₂]; exact ⟨by omega, by omega⟩
          obtain ⟨C, hC, hCn⟩ := hn; exact ⟨C, Or.inr hC, hCn⟩
      · have hn : n ∈ {m : ℕ | ∃ B ∈ ℬ, (h • B).card = m} := by
          rw [hI₂]; exact ⟨by omega, by omega⟩
        obtain ⟨C, hC, hCn⟩ := hn; exact ⟨C, Or.inr hC, hCn⟩

end ConnectedFamilyDef

section FamilyConstruction

/-- Upper bounds `n_i` on the `(2 * h - 3)` hypercube coordinates in `\eqref{eqvalni}`
(indexed `0`-based by `Fin (2 * h - 3)`). -/
noncomputable def abBounds (h b c : ℕ) (i : Fin (2 * h - 3)) : ℕ :=
  if i.1 = 2 * h - 4 then (h - 1) * (b - 2) + 1
  else if i.1 % 2 = 0 then Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1
  else Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1

/-- Sparse `S`-parameters `s_m = x_{2*(h-m)} + 1` for `m ∈ [3, h]` decoded from `x`. -/
def abS (h : ℕ) (x : Fin (2 * h - 3) → ℕ) (m : ℕ) : ℕ :=
  if hm : 2 * (h - m) < 2 * h - 3 ∧ 3 ≤ m ∧ m ≤ h then x ⟨2 * (h - m), hm.1⟩ + 1 else 2

/-- Sparse `T`-parameters `t_m = x_{2*(h-1-m)+1} + 1` for `m ∈ [2, h - 1]` decoded from `x`. -/
def abT (h : ℕ) (x : Fin (2 * h - 3) → ℕ) (m : ℕ) : ℕ :=
  if hm : 2 * (h - 1 - m) + 1 < 2 * h - 3 ∧ 2 ≤ m ∧ m ≤ h - 1 then
    x ⟨2 * (h - 1 - m) + 1, hm.1⟩ + 1
  else 2

/-- Dense index `j = x_{2*h-4}` decoded from the last hypercube coordinate. -/
def abJ (h : ℕ) (x : Fin (2 * h - 3) → ℕ) : ℕ :=
  if hj : 2 * h - 4 < 2 * h - 3 then x ⟨2 * h - 4, hj⟩ else 1

/-- Remainder parameter `t_h = c - (∑_{m=3}^h s_m + ∑_{m=2}^{h-1} t_m)`. -/
def abTh (h c : ℕ) (x : Fin (2 * h - 3) → ℕ) : ℕ :=
  c - ((∑ m ∈ Finset.Icc 3 h, abS h x m) + (∑ m ∈ Finset.Icc 2 (h - 1), abT h x m))

/-- Set `A = B_{j, b} ⊔ C` associated to hypercube point `x : Fin (2 * h - 3) → ℕ`. -/
def abPoint (h b c : ℕ) (x : Fin (2 * h - 3) → ℕ) : Finset (Fin (compADim h) → ℤ) :=
  abSet h (abJ h x) b (abS h x) (abT h x) (abTh h c x)

/-- Connected family `𝒜_b` of sparse–dense sets with `|B| = b` and `|C| = c`. -/
noncomputable def abFamily (h b c : ℕ) : Finset (Finset (Fin (compADim h) → ℤ)) := by
  classical
  exact (hypercubeBox (abBounds h b c)).image (abPoint h b c)

/-- Minimal-parameter corner `abPoint h b c (fun _ ↦ 1)` in `abFamily h b c`. -/
def abCornerOne (h b c : ℕ) : Finset (Fin (compADim h) → ℤ) :=
  abPoint h b c (fun _ ↦ 1)

/-- Maximal-`j` corner `(1, …, 1, (h - 1) * (b - 2) + 1)` in `abFamily h b c`. -/
def abCornerLast (h b c : ℕ) : Finset (Fin (compADim h) → ℤ) :=
  if hj : 2 * h - 4 < 2 * h - 3 then
    abPoint h b c (Function.update (fun _ ↦ 1) ⟨2 * h - 4, hj⟩ ((h - 1) * (b - 2) + 1))
  else abCornerOne h b c

theorem abBounds_def (h b c : ℕ) (i : Fin (2 * h - 3)) :
    abBounds h b c i =
      if i.1 = 2 * h - 4 then (h - 1) * (b - 2) + 1
      else if i.1 % 2 = 0 then Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1
      else Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1 := by
  rfl

theorem abBounds_last {h b c : ℕ} {i : Fin (2 * h - 3)} (hi : i.1 = 2 * h - 4) :
    abBounds h b c i = (h - 1) * (b - 2) + 1 := by
  rw [abBounds_def]; split_ifs; rfl

theorem abBounds_even {h b c : ℕ} {i : Fin (2 * h - 3)} (hi : i.1 ≠ 2 * h - 4)
    (hev : i.1 % 2 = 0) :
    abBounds h b c i = Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1 := by
  rw [abBounds_def]; split_ifs <;> first | contradiction | rfl

theorem abBounds_odd {h b c : ℕ} {i : Fin (2 * h - 3)} (hi : i.1 ≠ 2 * h - 4)
    (hodd : i.1 % 2 ≠ 0) :
    abBounds h b c i = Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1 := by
  rw [abBounds_def]; split_ifs <;> first | contradiction | rfl

theorem abS_def (h : ℕ) (x : Fin (2 * h - 3) → ℕ) (m : ℕ) :
    abS h x m =
      if hm : 2 * (h - m) < 2 * h - 3 ∧ 3 ≤ m ∧ m ≤ h then x ⟨2 * (h - m), hm.1⟩ + 1 else 2 := by
  rfl

theorem abT_def (h : ℕ) (x : Fin (2 * h - 3) → ℕ) (m : ℕ) :
    abT h x m =
      if hm : 2 * (h - 1 - m) + 1 < 2 * h - 3 ∧ 2 ≤ m ∧ m ≤ h - 1 then
        x ⟨2 * (h - 1 - m) + 1, hm.1⟩ + 1
      else 2 := by
  rfl

theorem abJ_def (h : ℕ) (x : Fin (2 * h - 3) → ℕ) :
    abJ h x = if hj : 2 * h - 4 < 2 * h - 3 then x ⟨2 * h - 4, hj⟩ else 1 := by
  rfl

theorem abTh_def (h c : ℕ) (x : Fin (2 * h - 3) → ℕ) :
    abTh h c x =
      c - ((∑ m ∈ Finset.Icc 3 h, abS h x m) + (∑ m ∈ Finset.Icc 2 (h - 1), abT h x m)) := by
  rfl

theorem abPoint_def (h b c : ℕ) (x : Fin (2 * h - 3) → ℕ) :
    abPoint h b c x = abSet h (abJ h x) b (abS h x) (abT h x) (abTh h c x) := by
  rfl

@[simp]
theorem mem_abFamily_iff {h b c : ℕ} {A : Finset (Fin (compADim h) → ℤ)} :
    A ∈ abFamily h b c ↔ ∃ x ∈ hypercubeBox (abBounds h b c), abPoint h b c x = A := by
  classical
  rw [abFamily, Finset.mem_image]

theorem abCornerOne_def (h b c : ℕ) :
    abCornerOne h b c = abPoint h b c (fun _ ↦ 1) := by
  rfl

theorem abCornerLast_def (h b c : ℕ) :
    abCornerLast h b c =
      if hj : 2 * h - 4 < 2 * h - 3 then
        abPoint h b c (Function.update (fun _ ↦ 1) ⟨2 * h - 4, hj⟩ ((h - 1) * (b - 2) + 1))
      else abCornerOne h b c := by
  rfl

theorem abS_eval {h : ℕ} (hh : 4 ≤ h) (x : Fin (2 * h - 3) → ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 3 h) :
    abS h x m = x ⟨2 * (h - m), by rw [Finset.mem_Icc] at hm; omega⟩ + 1 := by
  rw [Finset.mem_Icc] at hm
  rw [abS]; split_ifs with h'
  · rfl
  · exact absurd ⟨by omega, hm.1, hm.2⟩ h'

theorem abT_eval {h : ℕ} (hh : 4 ≤ h) (x : Fin (2 * h - 3) → ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 2 (h - 1)) :
    abT h x m = x ⟨2 * (h - 1 - m) + 1, by rw [Finset.mem_Icc] at hm; omega⟩ + 1 := by
  rw [Finset.mem_Icc] at hm
  rw [abT]; split_ifs with h'
  · rfl
  · exact absurd ⟨by omega, hm.1, hm.2⟩ h'

theorem abJ_eval {h : ℕ} (hh : 4 ≤ h) (x : Fin (2 * h - 3) → ℕ) :
    abJ h x = x ⟨2 * h - 4, by omega⟩ := by
  rw [abJ]; split_ifs with h'
  · rfl
  · exact absurd (by omega : 2 * h - 4 < 2 * h - 3) h'

theorem floor_rpow_seven_tenths_le {k : ℕ} (hk : 1 ≤ k) :
    Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) ≤ k := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) ^ (7 / 10 : ℝ) ≤ (k : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (7 / 10 : ℝ) ≤ 1)
  exact (Nat.floor_le_floor hle).trans_eq (Nat.floor_natCast k)

/-- Lower bound `c = k - b ≥ 2 ^ (14 * h ^ 2)` when `k ≥ 2 ^ (20 * h ^ 2)` and `b ≤ k - ⌊k^0.7⌋`. -/
theorem c_ge_pow_of_le_sub_floor {h k b : ℕ} (hk : 2 ^ (20 * h ^ 2) ≤ k)
    (hb : b ≤ k - Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ))) :
    2 ^ (14 * h ^ 2) ≤ k - b := by
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ 2 (by norm_num)) hk
  have hfl_le : Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) ≤ k := floor_rpow_seven_tenths_le hk1
  have hk_r : (2 : ℝ) ^ (20 * h ^ 2) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (2 : ℝ) ^ (14 * h ^ 2) ≤ (k : ℝ) ^ (7 / 10 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (20 * h ^ 2)) ^ (7 / 10 : ℝ) ≤ (k : ℝ) ^ (7 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hk_r (by norm_num)
    have h2 : ((2 : ℝ) ^ (20 * h ^ 2)) ^ (7 / 10 : ℝ) = (2 : ℝ) ^ (14 * h ^ 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (20 * h ^ 2), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) (14 * h ^ 2)]
      congr 1; push_cast; ring
    exact h2 ▸ h1
  have hfl : 2 ^ (14 * h ^ 2) ≤ Nat.floor ((k : ℝ) ^ (7 / 10 : ℝ)) :=
    Nat.le_floor (by exact_mod_cast hpow)
  omega

theorem rpow_eight_tenths_ge_16 {h c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    (16 : ℝ) ≤ (c : ℝ) ^ (8 / 10 : ℝ) := by
  have hc32 : (32 : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast le_trans
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by nlinarith : 5 ≤ 14 * h ^ 2)) hc
  have h32 : (16 : ℝ) ≤ (32 : ℝ) ^ (8 / 10 : ℝ) := by
    have h1 : ((2 : ℝ) ^ 5) ^ (8 / 10 : ℝ) = (16 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, h1]
  exact h32.trans (Real.rpow_le_rpow (by norm_num) hc32 (by norm_num))

theorem abBounds_ge_one {h b c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    ∀ i : Fin (2 * h - 3), 1 ≤ abBounds h b c i := by
  have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
  have hcr89 : (c : ℝ) ^ (8 / 10 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) :=
    (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
  have h16 := rpow_eight_tenths_ge_16 hh hc
  have hfl8 : 2 ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) := Nat.le_floor (by norm_num; linarith)
  have hfl9 : 2 ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) := Nat.le_floor (by norm_num; linarith)
  intro i; dsimp [abBounds]; split_ifs <;> omega

/-- Admissibility of decoded parameters `(abJ, abS, abT, abTh)` for any `x ∈ hypercubeBox
(abBounds h b c)`. -/
theorem abPoint_params {h b c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c)
    {x : Fin (2 * h - 3) → ℕ} (hx : x ∈ hypercubeBox (abBounds h b c)) :
    1 ≤ abJ h x ∧ abJ h x ≤ (h - 1) * (b - 2) + 1 ∧
      (∀ m ∈ Finset.Icc 3 h,
        2 ≤ abS h x m ∧ abS h x m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ))) ∧
      (∀ m ∈ Finset.Icc 2 (h - 1),
        2 ≤ abT h x m ∧ abT h x m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ))) ∧
      (∑ m ∈ Finset.Icc 3 h, abS h x m) + (∑ m ∈ Finset.Icc 2 (h - 1), abT h x m) +
        abTh h c x = c := by
  rw [mem_hypercubeBox_iff] at hx
  have hj_idx := hx ⟨2 * h - 4, by omega⟩
  have hj_bnd : abBounds h b c ⟨2 * h - 4, by omega⟩ = (h - 1) * (b - 2) + 1 := by
    simp [abBounds]
  have hs_bnd : ∀ m ∈ Finset.Icc 3 h,
      2 ≤ abS h x m ∧ abS h x m ≤ Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) := by
    intro m hm; rw [abS_eval hh x hm]
    have hm' := Finset.mem_Icc.mp hm
    let idx : Fin (2 * h - 3) := ⟨2 * (h - m), by omega⟩
    have hxi := hx idx
    have hbnd : abBounds h b c idx = Nat.floor ((c : ℝ) ^ (9 / 10 : ℝ)) - 1 := by
      simp [abBounds, idx, show 2 * (h - m) ≠ 2 * h - 4 by omega]
    have hge1 := abBounds_ge_one (b := b) hh hc idx
    dsimp only [idx] at hxi hbnd
    omega
  have ht_bnd : ∀ m ∈ Finset.Icc 2 (h - 1),
      2 ≤ abT h x m ∧ abT h x m ≤ Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) := by
    intro m hm; rw [abT_eval hh x hm]
    have hm' := Finset.mem_Icc.mp hm
    let idx : Fin (2 * h - 3) := ⟨2 * (h - 1 - m) + 1, by omega⟩
    have hxi := hx idx
    have hbnd : abBounds h b c idx = Nat.floor ((c : ℝ) ^ (8 / 10 : ℝ)) - 1 := by
      simp [abBounds, idx, show 2 * (h - 1 - m) + 1 ≠ 2 * h - 4 by omega]
    have hge1 := abBounds_ge_one (b := b) hh hc idx
    dsimp only [idx] at hxi hbnd
    omega
  have hsum_le : (∑ m ∈ Finset.Icc 3 h, abS h x m) +
      (∑ m ∈ Finset.Icc 2 (h - 1), abT h x m) ≤ c := by
    have hc_lt : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by norm_num)) hc
    have hc_pos : 0 < c := by omega
    have hcr89 : (c : ℝ) ^ (8 / 10 : ℝ) ≤ (c : ℝ) ^ (9 / 10 : ℝ) :=
      (Real.rpow_le_rpow_left_iff (by exact_mod_cast hc_lt)).mpr (by norm_num)
    have h1 : ∑ m ∈ Finset.Icc 3 h, (abS h x m : ℝ) ≤ (h : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
      calc ∑ m ∈ Finset.Icc 3 h, (abS h x m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc 3 h, (c : ℝ) ^ (9 / 10 : ℝ) :=
            Finset.sum_le_sum fun m hm ↦ le_trans (by exact_mod_cast (hs_bnd m hm).2)
              (Nat.floor_le (by positivity))
        _ = ((Finset.Icc 3 h).card : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (h : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega :
              (Finset.Icc 3 h).card ≤ h)) (by positivity)
    have h2 : ∑ m ∈ Finset.Icc 2 (h - 1), (abT h x m : ℝ) ≤ (h : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
      calc ∑ m ∈ Finset.Icc 2 (h - 1), (abT h x m : ℝ)
          ≤ ∑ _m ∈ Finset.Icc 2 (h - 1), (c : ℝ) ^ (9 / 10 : ℝ) :=
            Finset.sum_le_sum fun m hm ↦ le_trans (by exact_mod_cast (ht_bnd m hm).2)
              ((Nat.floor_le (by positivity)).trans hcr89)
        _ = ((Finset.Icc 2 (h - 1)).card : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (h : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega :
              (Finset.Icc 2 (h - 1)).card ≤ h)) (by positivity)
    have hrpow1 : 8 * (h : ℝ) ≤ (c : ℝ) ^ (1 / 10 : ℝ) := by
      have h4 : (h : ℝ) ≤ (h : ℝ) ^ 4 := by
        exact_mod_cast Nat.le_self_pow (by norm_num : 4 ≠ 0) h
      linarith [eight_mul_pow_four_le_c_rpow hh hc]
    have hmul_c : (c : ℝ) ^ (9 / 10 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ) = (c : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast hc_pos),
        show (9 / 10 : ℝ) + (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
    have htot : ((∑ m ∈ Finset.Icc 3 h, abS h x m : ℕ) : ℝ) +
        ((∑ m ∈ Finset.Icc 2 (h - 1), abT h x m : ℕ) : ℝ) ≤ (c : ℝ) := by
      push_cast
      have h2h : 2 * (h : ℝ) * (c : ℝ) ^ (9 / 10 : ℝ) ≤
          ((1 / 4 : ℝ) * (c : ℝ) ^ (1 / 10 : ℝ)) * (c : ℝ) ^ (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [hmul_c, show (0 : ℝ) ≤ (c : ℝ) by positivity]
    exact_mod_cast htot
  refine ⟨by rw [abJ_eval hh x]; exact hj_idx.1, by rw [abJ_eval hh x, ← hj_bnd]; exact hj_idx.2,
    hs_bnd, ht_bnd, ?_⟩
  rw [abTh]; omega

theorem abCornerOne_mem_abFamily {h b c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    abCornerOne h b c ∈ abFamily h b c := by
  classical
  rw [abFamily, Finset.mem_image]
  exact ⟨fun _ ↦ 1, mem_hypercubeBox_one (abBounds_ge_one hh hc), rfl⟩

theorem abCornerLast_mem_abFamily {h b c : ℕ} (hh : 4 ≤ h) (hc : 2 ^ (14 * h ^ 2) ≤ c) :
    abCornerLast h b c ∈ abFamily h b c := by
  classical
  rw [abFamily, Finset.mem_image]
  have hj : 2 * h - 4 < 2 * h - 3 := by omega
  have hmem : Function.update (fun _ ↦ 1) ⟨2 * h - 4, hj⟩ ((h - 1) * (b - 2) + 1) ∈
      hypercubeBox (abBounds h b c) := by
    refine update_mem_hypercubeBox (mem_hypercubeBox_one (abBounds_ge_one hh hc))
      (Nat.succ_pos _) ?_
    simp [abBounds]
  refine ⟨_, hmem, ?_⟩
  rw [abCornerLast]; split_ifs; rfl

theorem abCornerOne_eq_abSet {h b c : ℕ} (hh : 4 ≤ h) :
    abCornerOne h b c = abSet h 1 b (fun _ ↦ 2) (fun _ ↦ 2) (c - 4 * (h - 2)) := by
  have hs : ∀ m ∈ Finset.Icc 3 h, abS h (fun _ ↦ 1) m = 2 := fun m hm ↦ by
    rw [abS_eval hh _ hm]
  have ht : ∀ m ∈ Finset.Icc 2 (h - 1), abT h (fun _ ↦ 1) m = 2 := fun m hm ↦ by
    rw [abT_eval hh _ hm]
  have hth : abTh h c (fun _ ↦ 1) = c - 4 * (h - 2) := by
    rw [abTh, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht, Finset.sum_const,
      Finset.sum_const, Nat.card_Icc, Nat.card_Icc, smul_eq_mul, smul_eq_mul]
    congr 1; omega
  exact abSet_congr hh (by rw [abJ_eval hh]) hs ht hth

theorem abCornerLast_eq_abSet {h b c : ℕ} (hh : 4 ≤ h) :
    abCornerLast h b c =
      abSet h ((h - 1) * (b - 2) + 1) b (fun _ ↦ 2) (fun _ ↦ 2) (c - 4 * (h - 2)) := by
  have hj : 2 * h - 4 < 2 * h - 3 := by omega
  rw [abCornerLast]; split_ifs
  let x :=
    Function.update (fun _ : Fin (2 * h - 3) ↦ 1) ⟨2 * h - 4, hj⟩ ((h - 1) * (b - 2) + 1)
  have hs : ∀ m ∈ Finset.Icc 3 h, abS h x m = 2 := fun m hm ↦ by
    rw [abS_eval hh x hm]
    have hne : (⟨2 * (h - m), by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠
        ⟨2 * h - 4, hj⟩ := by
      intro heq
      have hval : 2 * (h - m) = 2 * h - 4 := congrArg Fin.val heq
      rw [Finset.mem_Icc] at hm; omega
    simp [x, hne]
  have ht : ∀ m ∈ Finset.Icc 2 (h - 1), abT h x m = 2 := fun m hm ↦ by
    rw [abT_eval hh x hm]
    have hne : (⟨2 * (h - 1 - m) + 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠
        ⟨2 * h - 4, hj⟩ := by
      intro heq
      have hval : 2 * (h - 1 - m) + 1 = 2 * h - 4 := congrArg Fin.val heq
      rw [Finset.mem_Icc] at hm; omega
    simp [x, hne]
  have hth : abTh h c x = c - 4 * (h - 2) := by
    rw [abTh, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht, Finset.sum_const,
      Finset.sum_const, Nat.card_Icc, Nat.card_Icc, smul_eq_mul, smul_eq_mul]
    congr 1; omega
  have hj_val : abJ h x = (h - 1) * (b - 2) + 1 := by
    rw [abJ_eval hh x]; simp [x]
  exact abSet_congr hh hj_val hs ht hth

end FamilyConstruction

section UpdateFormulas

theorem abPoint_update_even {h b c : ℕ} (hh : 4 ≤ h) (x : Fin (2 * h - 3) → ℕ)
    {i : Fin (2 * h - 3)} (hi_lt : i.1 < 2 * h - 4) (hi_even : i.1 % 2 = 0) :
    let μ := h - i.1 / 2
    3 ≤ μ ∧ μ ≤ h ∧
      abPoint h b c (Function.update x i (x i + 1)) =
        abSet h (abJ h x) b (Function.update (abS h x) μ (abS h x μ + 1)) (abT h x)
          (abTh h c x - 1) := by
  intro μ
  have hμ3 : 3 ≤ μ := by dsimp only [μ]; omega
  have hμh : μ ≤ h := by dsimp only [μ]; omega
  have hi_eq : (⟨2 * (h - μ), by omega⟩ : Fin (2 * h - 3)) = i := by
    apply Fin.ext; dsimp only [μ]; omega
  have hj : abJ h (Function.update x i (x i + 1)) = abJ h x := by
    rw [abJ_eval hh, abJ_eval hh]
    have hne : (⟨2 * h - 4, by omega⟩ : Fin (2 * h - 3)) ≠ i := fun heq ↦ by
      have hval : 2 * h - 4 = i.1 := congrArg Fin.val heq
      omega
    simp [hne]
  have hs : ∀ m ∈ Finset.Icc 3 h,
      abS h (Function.update x i (x i + 1)) m =
        Function.update (abS h x) μ (abS h x μ + 1) m := fun m hm ↦ by
    rw [abS_eval hh _ hm]
    by_cases hmμ : m = μ
    · subst hmμ; rw [Function.update_self, abS_eval hh x hm, hi_eq, Function.update_self]
    · rw [Function.update_of_ne hmμ, abS_eval hh x hm]
      have hne : (⟨2 * (h - m), by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠ i := by
        intro heq
        have hval : 2 * (h - m) = i.1 := congrArg Fin.val heq
        rw [Finset.mem_Icc] at hm; dsimp only [μ] at hmμ; omega
      rw [Function.update_of_ne hne]
  have ht : ∀ m ∈ Finset.Icc 2 (h - 1), abT h (Function.update x i (x i + 1)) m = abT h x m := by
    intro m hm; rw [abT_eval hh _ hm, abT_eval hh x hm]
    have hne : (⟨2 * (h - 1 - m) + 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠
        i := by
      intro heq
      have hval : 2 * (h - 1 - m) + 1 = i.1 := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  have hth : abTh h c (Function.update x i (x i + 1)) = abTh h c x - 1 := by
    have hμ_mem : μ ∈ Finset.Icc 3 h := Finset.mem_Icc.mpr ⟨hμ3, hμh⟩
    have hsum_upd : ∑ m ∈ Finset.Icc 3 h, Function.update (abS h x) μ (abS h x μ + 1) m =
        (∑ m ∈ Finset.Icc 3 h, abS h x m) + 1 := by
      have h1 := Finset.add_sum_erase (Finset.Icc 3 h)
        (Function.update (abS h x) μ (abS h x μ + 1)) hμ_mem
      have h2 := Finset.add_sum_erase (Finset.Icc 3 h) (abS h x) hμ_mem
      have hrest : ∑ m ∈ (Finset.Icc 3 h).erase μ,
          Function.update (abS h x) μ (abS h x μ + 1) m =
          ∑ m ∈ (Finset.Icc 3 h).erase μ, abS h x m :=
        Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [Function.update_self, hrest] at h1
      omega
    rw [abTh, abTh, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht, hsum_upd, Nat.sub_sub]
    congr 1
    exact add_right_comm _ 1 _
  exact ⟨hμ3, hμh, abSet_congr hh hj hs ht hth⟩

theorem abPoint_update_odd {h b c : ℕ} (hh : 4 ≤ h) (x : Fin (2 * h - 3) → ℕ)
    {i : Fin (2 * h - 3)} (hi_lt : i.1 < 2 * h - 4) (hi_odd : i.1 % 2 = 1) :
    let μ := h - 1 - i.1 / 2
    2 ≤ μ ∧ μ ≤ h - 1 ∧ abT h x μ - 1 = x i ∧
      abPoint h b c (Function.update x i (x i + 1)) =
        abSet h (abJ h x) b (abS h x) (Function.update (abT h x) μ (abT h x μ + 1))
          (abTh h c x - 1) := by
  intro μ
  have hμ2 : 2 ≤ μ := by dsimp only [μ]; omega
  have hμh : μ ≤ h - 1 := by dsimp only [μ]; omega
  have hi_eq : (⟨2 * (h - 1 - μ) + 1, by omega⟩ : Fin (2 * h - 3)) = i := by
    apply Fin.ext; dsimp only [μ]; omega
  have hμ_mem : μ ∈ Finset.Icc 2 (h - 1) := Finset.mem_Icc.mpr ⟨hμ2, hμh⟩
  have ht_val : abT h x μ - 1 = x i := by
    rw [abT_eval hh x hμ_mem, hi_eq]; omega
  have hj : abJ h (Function.update x i (x i + 1)) = abJ h x := by
    rw [abJ_eval hh, abJ_eval hh]
    have hne : (⟨2 * h - 4, by omega⟩ : Fin (2 * h - 3)) ≠ i := fun heq ↦ by
      have hval : 2 * h - 4 = i.1 := congrArg Fin.val heq
      omega
    simp [hne]
  have hs : ∀ m ∈ Finset.Icc 3 h, abS h (Function.update x i (x i + 1)) m = abS h x m := by
    intro m hm; rw [abS_eval hh _ hm, abS_eval hh x hm]
    have hne : (⟨2 * (h - m), by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠ i := by
      intro heq
      have hval : 2 * (h - m) = i.1 := congrArg Fin.val heq
      omega
    rw [Function.update_of_ne hne]
  have ht : ∀ m ∈ Finset.Icc 2 (h - 1),
      abT h (Function.update x i (x i + 1)) m =
        Function.update (abT h x) μ (abT h x μ + 1) m := fun m hm ↦ by
    rw [abT_eval hh _ hm]
    by_cases hmμ : m = μ
    · subst hmμ; rw [Function.update_self, abT_eval hh x hm, hi_eq, Function.update_self]
    · rw [Function.update_of_ne hmμ, abT_eval hh x hm]
      have hne : (⟨2 * (h - 1 - m) + 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠
          i := by
        intro heq
        have hval : 2 * (h - 1 - m) + 1 = i.1 := congrArg Fin.val heq
        rw [Finset.mem_Icc] at hm; dsimp only [μ] at hmμ; omega
      rw [Function.update_of_ne hne]
  have hth : abTh h c (Function.update x i (x i + 1)) = abTh h c x - 1 := by
    have hsum_upd : ∑ m ∈ Finset.Icc 2 (h - 1),
          Function.update (abT h x) μ (abT h x μ + 1) m =
        (∑ m ∈ Finset.Icc 2 (h - 1), abT h x m) + 1 := by
      have h1 := Finset.add_sum_erase (Finset.Icc 2 (h - 1))
        (Function.update (abT h x) μ (abT h x μ + 1)) hμ_mem
      have h2 := Finset.add_sum_erase (Finset.Icc 2 (h - 1)) (abT h x) hμ_mem
      have hrest : ∑ m ∈ (Finset.Icc 2 (h - 1)).erase μ,
          Function.update (abT h x) μ (abT h x μ + 1) m =
          ∑ m ∈ (Finset.Icc 2 (h - 1)).erase μ, abT h x m :=
        Finset.sum_congr rfl fun m hm ↦ Function.update_of_ne (Finset.ne_of_mem_erase hm) _ _
      rw [Function.update_self, hrest] at h1
      omega
    rw [abTh, abTh, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht, hsum_upd, Nat.sub_sub,
      add_assoc]
  exact ⟨hμ2, hμh, ht_val, abSet_congr hh hj hs ht hth⟩

theorem abPoint_update_last {h b c : ℕ} (hh : 4 ≤ h) {x : Fin (2 * h - 3) → ℕ}
    {i : Fin (2 * h - 3)} (hi : i.1 = 2 * h - 4) :
    abPoint h b c (Function.update x i (x i + 1)) =
      abSet h (abJ h x + 1) b (abS h x) (abT h x) (abTh h c x) := by
  have hi_eq : (⟨2 * h - 4, by omega⟩ : Fin (2 * h - 3)) = i := Fin.ext hi.symm
  have hj : abJ h (Function.update x i (x i + 1)) = abJ h x + 1 := by
    rw [abJ_eval hh, abJ_eval hh, hi_eq, Function.update_self]
  have hs : ∀ m ∈ Finset.Icc 3 h, abS h (Function.update x i (x i + 1)) m = abS h x m := by
    intro m hm; rw [abS_eval hh _ hm, abS_eval hh x hm]
    have hne : (⟨2 * (h - m), by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠ i := by
      intro heq
      have hval : 2 * (h - m) = i.1 := congrArg Fin.val heq
      rw [Finset.mem_Icc] at hm; omega
    rw [Function.update_of_ne hne]
  have ht : ∀ m ∈ Finset.Icc 2 (h - 1), abT h (Function.update x i (x i + 1)) m = abT h x m := by
    intro m hm; rw [abT_eval hh _ hm, abT_eval hh x hm]
    have hne : (⟨2 * (h - 1 - m) + 1, by rw [Finset.mem_Icc] at hm; omega⟩ : Fin (2 * h - 3)) ≠
        i := by
      intro heq
      have hval : 2 * (h - 1 - m) + 1 = i.1 := congrArg Fin.val heq
      rw [Finset.mem_Icc] at hm; omega
    rw [Function.update_of_ne hne]
  have hth : abTh h c (Function.update x i (x i + 1)) = abTh h c x := by
    rw [abTh, abTh, Finset.sum_congr rfl hs, Finset.sum_congr rfl ht]
  exact abSet_congr hh hj hs ht hth

end UpdateFormulas

end Papers.arxiv_2510_23022
