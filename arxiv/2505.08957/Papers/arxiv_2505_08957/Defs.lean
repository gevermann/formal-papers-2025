module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Even Faster Algorithm for the Chamfer Distance"

Core geometric, combinatorial, and probabilistic definitions for the Lean 4 formalization of
Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`).

## Main definitions

* `Papers.arxiv_2505_08957.l1Dist`: the `ℓ₁` distance `∑ i, |x i - y i|` on `Fin d → ℝ`.
* `Papers.arxiv_2505_08957.optDist`: nearest-neighbor `ℓ₁` distance `opt_q^P` from `q` to a
  nonempty finite set `P`.
* `Papers.arxiv_2505_08957.chamferDist`: the Chamfer distance `CH(A, B) = ∑ a ∈ A, opt_a^B`.
* `Papers.arxiv_2505_08957.distortionBound`: the QuadTree distortion parameter
  `D = min(d, 3 log n)`.
* `Papers.arxiv_2505_08957.quadHashFloor`, `Papers.arxiv_2505_08957.quadHashCeil`:
  level-`k` shifted grid hashes (repaired floor variant and literal paper ceiling variant).
* `Papers.arxiv_2505_08957.bitMatrixRow`, `Papers.arxiv_2505_08957.quadHashTransposeString`,
  `Papers.arxiv_2505_08957.lcpLen`: bit-matrix representation of `h(x)`, its row-major
  transposed bit string `h(x)ᵀ`, and longest common prefix length.
* `Papers.arxiv_2505_08957.IsChamferDist`: `f`-Chamfer probability distributions on `A`.

## Main results

* Basic metric properties of `l1Dist`, nearest-neighbor attainability (`exists_nearestNeighbor`),
  nonnegativity and subadditivity of `chamferDist`, and basic properties of `lcpLen`.
-/

public section

namespace Papers.arxiv_2505_08957

open Finset

/-! ### `ℓ₁` Distance, Nearest Neighbors, and Chamfer Distance -/

/-- The `ℓ₁` distance `‖x - y‖₁ = ∑ i : Fin d, |x i - y i|` between points in `ℝ^d`. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i|

/-- Explicit sum representation of `l1Dist`. -/
theorem l1Dist_eq_sum {d : ℕ} (x y : Fin d → ℝ) :
    l1Dist x y = ∑ i : Fin d, |x i - y i| := by rfl

/-- `l1Dist` is nonnegative. -/
theorem l1Dist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `l1Dist` of a point with itself is zero. -/
@[simp]
theorem l1Dist_self {d : ℕ} (x : Fin d → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- `l1Dist` is symmetric. -/
theorem l1Dist_comm {d : ℕ} (x y : Fin d → ℝ) : l1Dist x y = l1Dist y x :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- `l1Dist` satisfies the triangle inequality. -/
theorem l1Dist_triangle {d : ℕ} (x y z : Fin d → ℝ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_sub_le (x i) (y i) (z i)

/-- `l1Dist x y = 0` iff `x = y`. -/
theorem l1Dist_eq_zero {d : ℕ} {x y : Fin d → ℝ} : l1Dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi : |x i - y i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (x j - y j)).mp h i
        (Finset.mem_univ i)
    exact sub_eq_zero.mp (abs_eq_zero.mp hi)
  · rintro rfl
    exact l1Dist_self x

/-- `l1Dist x y > 0` iff `x ≠ y`. -/
theorem l1Dist_pos {d : ℕ} {x y : Fin d → ℝ} : 0 < l1Dist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (l1Dist_nonneg x y), ne_comm, not_iff_not, l1Dist_eq_zero]

/-- `l1Dist` on `[0, α]^d` is bounded by `d * α`. -/
theorem l1Dist_le_mul_of_mem_Icc {d : ℕ} {α : ℝ} {x y : Fin d → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 α) (hy : ∀ i, y i ∈ Set.Icc 0 α) :
    l1Dist x y ≤ (d : ℝ) * α := by
  unfold l1Dist
  have hcoord : ∀ i : Fin d, |x i - y i| ≤ α := fun i ↦ by
    rw [abs_le]
    have hx1 := (hx i).1
    have hx2 := (hx i).2
    have hy1 := (hy i).1
    have hy2 := (hy i).2
    constructor <;> linarith
  calc ∑ i : Fin d, |x i - y i|
      ≤ ∑ _i : Fin d, α := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) * α := by simp

/-- Nearest-neighbor `ℓ₁` distance `opt_q^P = min_{p ∈ P} ‖q - p‖₁` from `q` to a nonempty finite
point set `P ⊂ ℝ^d`. -/
def optDist {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty) (q : Fin d → ℝ) : ℝ :=
  P.inf' hP (fun p ↦ l1Dist q p)

/-- Explicit infimum representation of `optDist`. -/
theorem optDist_eq_inf' {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty) (q : Fin d → ℝ) :
    optDist P hP q = P.inf' hP (fun p ↦ l1Dist q p) := by rfl

/-- `optDist` is nonnegative. -/
theorem optDist_nonneg {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty) (q : Fin d → ℝ) :
    0 ≤ optDist P hP q :=
  Finset.le_inf' hP _ fun p _ ↦ l1Dist_nonneg q p

/-- `optDist` is at most the distance to any point `p ∈ P`. -/
theorem optDist_le {d : ℕ} {P : Finset (Fin d → ℝ)} (hP : P.Nonempty) (q : Fin d → ℝ)
    {p : Fin d → ℝ} (hp : p ∈ P) : optDist P hP q ≤ l1Dist q p :=
  Finset.inf'_le _ hp

/-- Every query point `q` has a nearest neighbor `p* ∈ P` attaining `optDist P hP q`. -/
theorem exists_nearestNeighbor {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty)
    (q : Fin d → ℝ) : ∃ p ∈ P, l1Dist q p = optDist P hP q := by
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image P (fun p ↦ l1Dist q p) hP
  refine ⟨p, hp, le_antisymm ?_ (optDist_le hP q hp)⟩
  exact Finset.le_inf' hP _ fun y hy ↦ hmin y hy

/-- `optDist P hP q = 0` iff `q ∈ P`. -/
theorem optDist_eq_zero_iff {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty) (q : Fin d → ℝ) :
    optDist P hP q = 0 ↔ q ∈ P := by
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := exists_nearestNeighbor P hP q
    rw [h, l1Dist_eq_zero] at heq
    rwa [heq]
  · intro hq
    exact le_antisymm ((optDist_le hP q hq).trans_eq (l1Dist_self q)) (optDist_nonneg P hP q)

/-- For distinct integer-valued points `q` and `p`, `1 ≤ l1Dist q p`. -/
theorem one_le_l1Dist_of_int {d : ℕ} {q p : Fin d → ℤ} (hne : q ≠ p) :
    (1 : ℝ) ≤ l1Dist (fun i ↦ (q i : ℝ)) (fun i ↦ (p i : ℝ)) := by
  have hex : ∃ i, q i ≠ p i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(q i : ℝ) - (p i : ℝ)| := by
    have hint : (1 : ℤ) ≤ |q i - p i| := Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast hint
  exact h1.trans (Finset.single_le_sum (f := fun j ↦ |(q j : ℝ) - (p j : ℝ)|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- The Chamfer distance `CH(A, B) = ∑ a ∈ A, opt_a^B` from finite point set `A` to nonempty
finite point set `B` in `(ℝ^d, ‖·‖₁)`. -/
def chamferDist {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty) : ℝ :=
  ∑ a ∈ A, optDist B hB a

/-- Explicit sum representation of `chamferDist`. -/
theorem chamferDist_eq_sum {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty) :
    chamferDist A B hB = ∑ a ∈ A, optDist B hB a := by rfl

/-- The Chamfer distance is nonnegative. -/
theorem chamferDist_nonneg {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty) :
    0 ≤ chamferDist A B hB :=
  Finset.sum_nonneg fun a _ ↦ optDist_nonneg B hB a

/-- Every summand `optDist B hB a` for `a ∈ A` is bounded by `chamferDist A B hB`. -/
theorem optDist_le_chamferDist {d : ℕ} {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    {a : Fin d → ℝ} (ha : a ∈ A) : optDist B hB a ≤ chamferDist A B hB :=
  Finset.single_le_sum (fun x _ ↦ optDist_nonneg B hB x) ha

/-- The QuadTree distortion factor `D := min(d, 3 log n)` (Section 3, L536; Section 4, L741). -/
noncomputable def distortionBound (d n : ℕ) : ℝ :=
  min (d : ℝ) (3 * Real.log n)

/-- Explicit minimum representation of `distortionBound`. -/
theorem distortionBound_eq_min (d n : ℕ) :
    distortionBound d n = min (d : ℝ) (3 * Real.log n) := by rfl

/-- `distortionBound d n ≤ d`. -/
theorem distortionBound_le_dim (d n : ℕ) : distortionBound d n ≤ d :=
  min_le_left _ _

/-- `distortionBound d n ≤ 3 * Real.log n`. -/
theorem distortionBound_le_three_log (d n : ℕ) : distortionBound d n ≤ 3 * Real.log n :=
  min_le_right _ _

/-- `distortionBound d n > 0` for `d ≥ 1` and `n ≥ 2`. -/
theorem distortionBound_pos {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) : 0 < distortionBound d n := by
  unfold distortionBound
  refine lt_min (by positivity) ?_
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  positivity

/-! ### Shifted Grid Hashes and Transposed Bit Strings (Section 3) -/

/-- Level-`k` shifted grid hash using floor: `h_k(x)_j = ⌊(x_j + z_j) / 2^k⌋`.
This is the repaired hash definition for Section 3 under which Claim 3.1 holds identically. -/
noncomputable def quadHashFloor {d : ℕ} (k : ℕ) (z x : Fin d → ℝ) : Fin d → ℤ :=
  fun j ↦ ⌊(x j + z j) / (2 : ℝ) ^ k⌋

/-- Coordinatewise formula for `quadHashFloor`. -/
theorem quadHashFloor_apply {d : ℕ} (k : ℕ) (z x : Fin d → ℝ) (j : Fin d) :
    quadHashFloor k z x j = ⌊(x j + z j) / (2 : ℝ) ^ k⌋ := by rfl

/-- Level-`k` shifted grid hash using ceiling: `h_k(x)_j = ⌈(x_j + z_j) / 2^k⌉`.
This matches the literal LaTeX definition in Section 3 (L413, L446), retained to formalize the
counterexample to literal Claim 3.1 in `QuadTree.lean`. -/
noncomputable def quadHashCeil {d : ℕ} (k : ℕ) (z x : Fin d → ℝ) : Fin d → ℤ :=
  fun j ↦ ⌈(x j + z j) / (2 : ℝ) ^ k⌉

/-- Coordinatewise formula for `quadHashCeil`. -/
theorem quadHashCeil_apply {d : ℕ} (k : ℕ) (z x : Fin d → ℝ) (j : Fin d) :
    quadHashCeil k z x j = ⌈(x j + z j) / (2 : ℝ) ^ k⌉ := by rfl

/-- The `j`-th most significant bit (`0`-indexed from MSB to LSB) of a `t`-bit natural number. -/
def bitMatrixRow (t : ℕ) (v : ℕ) (j : Fin t) : Bool :=
  v.testBit (t - 1 - j.val)

/-- Evaluation lemma for `bitMatrixRow`. -/
theorem bitMatrixRow_apply (t v : ℕ) (j : Fin t) :
    bitMatrixRow t v j = v.testBit (t - 1 - j.val) := by rfl

/-- View a `d`-tuple of `t`-bit integers `h : Fin d → ℕ` as a `d × t` binary matrix whose
`(i, j)`-th entry is the `j`-th most significant bit of `h i`. -/
def quadHashMatrix {d : ℕ} (t : ℕ) (h : Fin d → ℕ) (i : Fin d) (j : Fin t) : Bool :=
  bitMatrixRow t (h i) j

/-- Evaluation lemma for `quadHashMatrix`. -/
theorem quadHashMatrix_apply {d : ℕ} (t : ℕ) (h : Fin d → ℕ) (i : Fin d) (j : Fin t) :
    quadHashMatrix t h i j = (h i).testBit (t - 1 - j.val) := by rfl

/-- The transposed and row-major concatenated bit string `h(x)ᵀ` of length `d * t`:
its `(c * d + r)`-th bit (`0 ≤ c < t`, `0 ≤ r < d`) is the `c`-th most significant bit
of `h r`. -/
def quadHashTransposeString {d : ℕ} (t : ℕ) (h : Fin d → ℕ) (idx : Fin (d * t)) : Bool :=
  if hd : 0 < d then
    let c : ℕ := idx.val / d
    let r : ℕ := idx.val % d
    have hc : c < t := Nat.div_lt_of_lt_mul (by exact idx.isLt)
    have hr : r < d := Nat.mod_lt idx.val hd
    quadHashMatrix t h ⟨r, hr⟩ ⟨c, hc⟩
  else
    false

/-- Evaluation of `quadHashTransposeString` at bit index `c * d + r` (`c < t`, `r < d`). -/
theorem quadHashTransposeString_apply {d t : ℕ} (h : Fin d → ℕ) {c r : ℕ}
    (hc : c < t) (hr : r < d) :
    quadHashTransposeString t h
        ⟨c * d + r, by
          have h1 : c * d + r < (c + 1) * d := by rw [add_mul, one_mul]; omega
          have h2 : (c + 1) * d ≤ t * d := Nat.mul_le_mul_right d hc
          have h3 : c * d + r < t * d := lt_of_lt_of_le h1 h2
          rw [Nat.mul_comm d t]
          exact h3⟩ =
      (h ⟨r, hr⟩).testBit (t - 1 - c) := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  unfold quadHashTransposeString quadHashMatrix bitMatrixRow
  simp only [hd, ↓reduceDIte]
  have hdiv : (c * d + r) / d = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (c * d + r) % d = r := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [hdiv, hmod]

/-- Length of the longest common prefix of two `m`-bit binary strings `u, v : Fin m → Bool`. -/
def lcpLen {m : ℕ} (u v : Fin m → Bool) : ℕ :=
  if h : ∃ i : Fin m, u i ≠ v i then
    (Finset.univ.filter fun i : Fin m ↦ u i ≠ v i).min'
      (by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      |>.val
  else
    m

/-- `lcpLen u v ≤ m`. -/
theorem lcpLen_le {m : ℕ} (u v : Fin m → Bool) : lcpLen u v ≤ m := by
  unfold lcpLen
  split_ifs with h
  · exact le_of_lt (Fin.isLt _)
  · exact le_rfl

/-- `lcpLen` is symmetric. -/
theorem lcpLen_comm {m : ℕ} (u v : Fin m → Bool) : lcpLen u v = lcpLen v u := by
  have heq : (∃ i : Fin m, u i ≠ v i) ↔ (∃ i : Fin m, v i ≠ u i) :=
    exists_congr fun _ ↦ ne_comm
  unfold lcpLen
  by_cases h : ∃ i : Fin m, u i ≠ v i
  · have h' : ∃ i : Fin m, v i ≠ u i := heq.mp h
    simp only [h, h', ↓reduceDIte]
    congr 2
    ext i
    simp [ne_comm]
  · have h' : ¬ ∃ i : Fin m, v i ≠ u i := mt heq.mpr h
    simp [h, h']

/-- `lcpLen u u = m`. -/
@[simp]
theorem lcpLen_self {m : ℕ} (u : Fin m → Bool) : lcpLen u u = m := by
  simp [lcpLen]

/-- `L ≤ lcpLen u v` iff `u` and `v` agree on all indices `< L`. -/
theorem le_lcpLen_iff {m : ℕ} (u v : Fin m → Bool) {L : ℕ} (hL : L ≤ m) :
    L ≤ lcpLen u v ↔ ∀ i : Fin m, i.val < L → u i = v i := by
  unfold lcpLen
  split_ifs with h
  · let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ u i ≠ v i
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    change L ≤ (s.min' hs).val ↔ _
    constructor
    · intro hle i hi
      by_contra hne
      have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hmin : (s.min' hs).val ≤ i.val := Finset.min'_le s i hmem
      omega
    · intro hall
      have hmin_mem : s.min' hs ∈ s := Finset.min'_mem s hs
      have hmin_ne : u (s.min' hs) ≠ v (s.min' hs) := (Finset.mem_filter.mp hmin_mem).2
      by_contra hlt
      exact hmin_ne (hall (s.min' hs) (by omega))
  · push Not at h
    simp [hL, h]

/-- `lcpLen u v < L` iff there exists an index `< L` where `u` and `v` differ. -/
theorem lcpLen_lt_iff {m : ℕ} (u v : Fin m → Bool) {L : ℕ} (hL : L ≤ m) :
    lcpLen u v < L ↔ ∃ i : Fin m, i.val < L ∧ u i ≠ v i := by
  rw [← not_le, le_lcpLen_iff u v hL]
  push Not
  rfl

/-! ### `f`-Chamfer Distributions (Section 5, L904–905) -/

/-- A probability distribution `P` on a finite point set `A` is an `f`-Chamfer distribution
with respect to a nonempty target set `B` if for every `a ∈ A`,
`f * (opt_a^B / CH(A, B)) ≤ P(a)` (Section 5, L904–905).
Written in division-free form `f * opt_a^B ≤ P(a) * CH(A, B)` when `CH(A, B) ≥ 0`, which is
equivalent to `f * (opt_a^B / CH(A, B)) ≤ P(a)` whenever `0 < CH(A, B)`. -/
def IsChamferDist {d : ℕ} (A B : Finset (Fin d → ℝ)) (hB : B.Nonempty)
    (f : ℝ) (P : PMF {a // a ∈ A}) : Prop :=
  ∀ a : {a // a ∈ A}, f * optDist B hB a.1 ≤ (P a).toReal * chamferDist A B hB

/-- Equivalence of `IsChamferDist` with the fractional inequality `f * (opt_a / CH) ≤ P(a)` when
`0 < chamferDist A B hB`. -/
theorem isChamferDist_iff_div {d : ℕ} {A B : Finset (Fin d → ℝ)} {hB : B.Nonempty}
    {f : ℝ} {P : PMF {a // a ∈ A}} (hCH : 0 < chamferDist A B hB) :
    IsChamferDist A B hB f P ↔
      ∀ a : {a // a ∈ A}, f * (optDist B hB a.1 / chamferDist A B hB) ≤ (P a).toReal := by
  unfold IsChamferDist
  refine forall_congr' fun a ↦ ?_
  rw [mul_div_assoc', div_le_iff₀ hCH]

end Papers.arxiv_2505_08957
