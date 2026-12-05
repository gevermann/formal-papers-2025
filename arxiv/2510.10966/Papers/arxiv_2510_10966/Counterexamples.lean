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

public import Papers.arxiv_2510_10966.Defs
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Counterexamples to Geoffrion's Theorem Beyond Finiteness and Rationality (`arXiv:2510.10966`)

This module formalizes the two counterexamples of Section 1.2 of Santanu S. Dey, Frédéric Meunier,
and Diego A. Morán R., *Geoffrion's theorem beyond finiteness and rationality*
(`arXiv:2510.10966`), under standard Lean axioms:

- **Example 1.1**: an unbounded non-rational integer program in $\mathbb{R}^2$ for which
  $v^L = \bar v^\star = -\infty < 0 = v^\star$, showing that Geoffrion's theorem for the unclosed
  convex-hull relaxation `(2)` fails without rationality.
- **Example 1.2**: an unbounded non-rational integer program in $\mathbb{R}^3$ for which
  $v^L = -1 < 0 = \bar v^\star$, showing that even the closed convex-hull relaxation `(3)` can have
  a strictly positive duality gap when $X$ is the set of integer points of an unbounded non-rational
  polyhedron.

## Main declarations

- `Papers.arxiv_2510_10966.exists_pell_sqrt_two_approx`: arbitrarily large positive integer
  approximations $(x, y)$ to $\sqrt{2} x - y > 0$ via the Pell recurrence.
- `Papers.arxiv_2510_10966.ex1_lagrangianVal_lt_geoffrionVal`,
  `Papers.arxiv_2510_10966.ex1_lagrangianVal_eq_closedGeoffrionVal`:
  separation $v^L < v^\star$ and equality $v^L = \bar v^\star$ for Example 1.1.
- `Papers.arxiv_2510_10966.ex2_closure_convexHull_P2_eq_convexHull`,
  `Papers.arxiv_2510_10966.ex2_recessionCone_P2_eq_P1`:
  closedness and recession-cone identity for $\mathrm{conv}(P^2 \cap \mathbb{Z}^3)$.
- `Papers.arxiv_2510_10966.ex2_inters_literal_ne`,
  `Papers.arxiv_2510_10966.ex2_closedGeoffrionFeasible_eq`,
  `Papers.arxiv_2510_10966.ex2_lagrangianVal_lt_closedGeoffrionVal`:
  disproof of the literal display lacking $y \ge 0$, exact characterization of the feasible region
  with $y \ge 0$, and the strict gap $v^L = -1 < 0 = \bar v^\star$ for Example 1.2.

## Source correspondence

- `\label{ex:ex1}`, `\label{eq:ex1}` (`main.tex:175-201`):
  `ex1A`, `ex1b`, `ex1c`, `ex1P`, `ex1X`, `ex1P_eq_halfspacePolyhedron`,
  `zero_mem_ex1_masterFeasible`, `ex1_masterFeasible_nonempty`, `ex1_dualFun_eq_bot`,
  `ex1_lagrangianVal_eq_bot`, `ex1_convexHull_eq`, `ex1_geoffrionFeasible_eq`,
  `ex1_geoffrionVal_eq`, `ex1_lagrangianVal_lt_geoffrionVal`, `ex1_closure_convexHull_eq`,
  `ex1_closedGeoffrionVal_eq_bot`, `ex1_lagrangianVal_eq_closedGeoffrionVal`.
- `\label{ex:ex2}`, `\label{eq:inters}` (`main.tex:208-253`):
  `ex2P1`, `ex2P2`, `ex2P`, `ex2X`, `ex2A`, `ex2b`, `ex2c`, `ex2P_eq`,
  `ex2P_eq_halfspacePolyhedron`, `zero_mem_ex2_masterFeasible`, `ex2_masterFeasible_nonempty`,
  `ex2X_eq_union`, `ex2_dualFun_eq`, `ex2_lagrangianVal_eq`, `ex2_closure_convexHull_P1`,
  `ex2_separating_ineq`, `ex2_closure_convexHull_P2_disjoint`,
  `ex2_closure_convexHull_P2_eq_convexHull`, `ex2_recessionCone_P2_eq_P1`,
  `ex2_inters_literal_ne`, `ex2_closedGeoffrionFeasible_eq`,
  `ex2_closedGeoffrionVal_eq`, `ex2_lagrangianVal_lt_closedGeoffrionVal`.

## Formalization Notes

In `main.tex:236` and `main.tex:241`, the right-hand side
$\{(x, y, z) : \sqrt{2} x - y = 0,\, z = 0\}$ omits the nonnegativity condition $y \ge 0$ (which
holds everywhere on $P^1 \cup P^2$ and hence on $\overline{\mathrm{conv}}(X)$). The point
$(-1, -\sqrt{2}, 0)$ witnesses that the literal equality fails (`ex2_inters_literal_ne`). Adding
$y \ge 0$ restores the exact feasible set (`ex2_closedGeoffrionFeasible_eq`) and preserves all
downstream conclusions (`ex2_closedGeoffrionVal_eq`, `ex2_lagrangianVal_lt_closedGeoffrionVal`).
-/

public section

namespace Papers.arxiv_2510_10966

open Matrix Set

section PellAndHelpers

/-- Pell recurrence generating solutions $(x_k, y_k)$ to $2 x_k^2 - y_k^2 = 1$. -/
private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let p := pellPair k; (3 * p.1 + 2 * p.2, 4 * p.1 + 3 * p.2)

private lemma pellPair_eq (k : ℕ) :
    (2 : ℤ) * ((pellPair k).1 : ℤ) ^ 2 - ((pellPair k).2 : ℤ) ^ 2 = 1 := by
  induction k with
  | zero => norm_num [pellPair]
  | succ k ih =>
    simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ih

private lemma pellPair_fst_ge (k : ℕ) : k + 1 ≤ (pellPair k).1 := by
  induction k with
  | zero => simp [pellPair]
  | succ k ih => simp only [pellPair]; omega

private lemma pellPair_sqrt_two_bounds (k : ℕ) :
    0 < Real.sqrt 2 * ((pellPair k).1 : ℝ) - ((pellPair k).2 : ℝ) ∧
      Real.sqrt 2 * ((pellPair k).1 : ℝ) - ((pellPair k).2 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hx_ge : ((k + 1 : ℕ) : ℝ) ≤ ((pellPair k).1 : ℝ) := Nat.cast_le.mpr (pellPair_fst_ge k)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsum_ge : ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (pellPair k).2]
  have hsum_pos : 0 < Real.sqrt 2 * ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ) :=
    lt_of_lt_of_le hk_pos hsum_ge
  have hZ : (2 : ℝ) * ((pellPair k).1 : ℝ) ^ 2 - ((pellPair k).2 : ℝ) ^ 2 = 1 := by
    have := congrArg (Int.cast (R := ℝ)) (pellPair_eq k)
    push_cast at this
    exact this
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.sqrt 2 * ((pellPair k).1 : ℝ) - ((pellPair k).2 : ℝ)) *
      (Real.sqrt 2 * ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ)) = 1 := by nlinarith
  have hdiff : Real.sqrt 2 * ((pellPair k).1 : ℝ) - ((pellPair k).2 : ℝ) =
      1 / (Real.sqrt 2 * ((pellPair k).1 : ℝ) + ((pellPair k).2 : ℝ)) := by
    field_simp [hsum_pos.ne']; linarith
  rw [hdiff]
  exact ⟨by positivity, one_div_le_one_div_of_le hk_pos hsum_ge⟩

/-- For every lower bound $M \in \mathbb{R}$ and tolerance $\varepsilon > 0$, there exist natural
numbers $x, y$ with $M < x$ and $0 < \sqrt{2} x - y < \varepsilon$. -/
theorem exists_pell_sqrt_two_approx (M ε : ℝ) (hε : 0 < ε) :
    ∃ x y : ℕ, M < (x : ℝ) ∧ 0 < Real.sqrt 2 * (x : ℝ) - (y : ℝ) ∧
      Real.sqrt 2 * (x : ℝ) - (y : ℝ) < ε := by
  let k : ℕ := ⌊max M 0⌋₊ + ⌊1 / ε⌋₊ + 1
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨(pellPair k).1, (pellPair k).2, ?_, (pellPair_sqrt_two_bounds k).1, ?_⟩
  · have h1 : M < ((k + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (max M 0)
      have hk : (⌊max M 0⌋₊ : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) ⌊1 / ε⌋₊]
      linarith [le_max_left M 0]
    exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (pellPair_fst_ge k))
  · refine lt_of_le_of_lt (pellPair_sqrt_two_bounds k).2 ?_
    have hinv : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / ε)
      have hk : (⌊1 / ε⌋₊ : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) ⌊max M 0⌋₊]
      linarith
    rw [div_lt_iff₀ hk_pos]
    linarith [(div_lt_iff₀ hε).mp hinv]

private lemma ereal_eq_bot_of_forall_le_coe {a : EReal} (h : ∀ r : ℝ, a ≤ (r : EReal)) :
    a = ⊥ := by
  cases a using EReal.rec with
  | bot => rfl
  | top => exact absurd (top_le_iff.mp (h 0)) (EReal.coe_ne_top 0)
  | coe x => linarith [EReal.coe_le_coe_iff.mp (h (x - 1))]

private lemma ereal_le_coe_of_forall_pos {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((c + ε : ℝ) : EReal)) : a ≤ (c : EReal) := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (top_le_iff.mp (h 1 zero_lt_one)) (EReal.coe_ne_top _)
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    linarith [EReal.coe_le_coe_iff.mp (h ((x - c) / 2) (by linarith))]

private lemma nat2_mem_intPoints (a b : ℕ) : ![(a : ℝ), (b : ℝ)] ∈ intPoints (Fin 2) := by
  rw [mem_intPoints_iff]
  intro i
  fin_cases i
  · exact ⟨(a : ℤ), by simp⟩
  · exact ⟨(b : ℤ), by simp⟩

private lemma nat3_mem_intPoints (a b c : ℕ) :
    ![(a : ℝ), (b : ℝ), (c : ℝ)] ∈ intPoints (Fin 3) := by
  rw [mem_intPoints_iff]
  intro i
  fin_cases i
  · exact ⟨(a : ℤ), by simp⟩
  · exact ⟨(b : ℤ), by simp⟩
  · exact ⟨(c : ℤ), by simp⟩

private lemma isClosed_intPoints (n : ℕ) : IsClosed (intPoints (Fin n)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  rw [mem_intPoints_iff]
  intro i
  have hi : Filter.Tendsto (fun k ↦ u k i) Filter.atTop (nhds (x i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim
  have hev : ∀ᶠ k in Filter.atTop, |u k i - x i| < (1 / 2 : ℝ) := by
    filter_upwards [hi (Metric.ball_mem_nhds (x i) (show (0 : ℝ) < 1 / 2 by norm_num))] with k hk
    simpa [Real.dist_eq] using hk
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  rcases (mem_intPoints_iff.mp (hu N)) i with ⟨z₀, hz₀⟩
  refine ⟨z₀, ?_⟩
  have hconst : ∀ᶠ k in Filter.atTop, u k i = (z₀ : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    rcases (mem_intPoints_iff.mp (hu k)) i with ⟨zk, hzk⟩
    have h1 := hN k hk; rw [← hzk] at h1
    have h2 := hN N le_rfl; rw [← hz₀] at h2
    have hdist : |(zk : ℝ) - (z₀ : ℝ)| < 1 := by
      have htri := abs_sub_le (zk : ℝ) (x i) (z₀ : ℝ)
      rw [abs_sub_comm (x i) (z₀ : ℝ)] at htri
      linarith
    have hlt1 : (-1 : ℝ) < (zk - z₀ : ℤ) ∧ ((zk - z₀ : ℤ) : ℝ) < 1 := by
      simpa [Int.cast_sub] using abs_lt.mp hdist
    have heq : zk = z₀ := by
      have hL : (-1 : ℤ) < zk - z₀ := by exact_mod_cast hlt1.1
      have hR : zk - z₀ < 1 := by exact_mod_cast hlt1.2
      omega
    rw [← hzk, heq]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hi

end PellAndHelpers

section Example1

/-- Constraint matrix $A = \begin{pmatrix} -\sqrt{2} & 1 \end{pmatrix}$ for the planar
irrational-ray instance. -/
noncomputable def ex1A : Matrix (Fin 1) (Fin 2) ℝ := ![![-Real.sqrt 2, 1]]

lemma ex1A_def : ex1A = ![![-Real.sqrt 2, 1]] := by rfl

/-- Right-hand side vector $b = (0)$ for the planar irrational-ray instance. -/
def ex1b : Fin 1 → ℝ := ![0]

lemma ex1b_def : ex1b = ![0] := by rfl

/-- Objective vector $c = (-1, 0)$ for the planar irrational-ray instance. -/
def ex1c : Fin 2 → ℝ := ![-1, 0]

lemma ex1c_def : ex1c = ![-1, 0] := by rfl

/-- Underlying non-rational polyhedron
$\{(x, y) \in \mathbb{R}_+^2 \mid -\sqrt{2} x + y \le 0\}$. -/
def ex1P : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ -Real.sqrt 2 * p 0 + p 1 ≤ 0}

lemma ex1P_def :
    ex1P = {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ -Real.sqrt 2 * p 0 + p 1 ≤ 0} := by rfl

@[simp]
lemma mem_ex1P_iff {p : Fin 2 → ℝ} :
    p ∈ ex1P ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ -Real.sqrt 2 * p 0 + p 1 ≤ 0 := by rfl

/-- Integer-point ground set $X = P \cap \mathbb{Z}^2$ for the planar irrational-ray instance. -/
def ex1X : Set (Fin 2 → ℝ) := ex1P ∩ intPoints (Fin 2)

lemma ex1X_def : ex1X = ex1P ∩ intPoints (Fin 2) := by rfl

@[simp]
lemma mem_ex1X_iff {p : Fin 2 → ℝ} :
    p ∈ ex1X ↔ p ∈ ex1P ∧ p ∈ intPoints (Fin 2) := by rfl

@[simp]
lemma ex1A_mulVec_zero (p : Fin 2 → ℝ) :
    (ex1A *ᵥ p) 0 = -Real.sqrt 2 * p 0 + p 1 := by
  simp [ex1A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma ex1b_zero : ex1b 0 = 0 := by simp [ex1b_def]

@[simp]
lemma ex1c_zero : ex1c 0 = -1 := by simp [ex1c_def]

@[simp]
lemma ex1c_one : ex1c 1 = 0 := by simp [ex1c_def]

lemma ex1c_dotProduct (p : Fin 2 → ℝ) : ex1c ⬝ᵥ p = -p 0 := by
  simp [ex1c_def, dotProduct, Fin.sum_univ_two]

/-- The set `ex1P` is a half-space polyhedron in $\mathbb{R}^2$. -/
theorem ex1P_eq_halfspacePolyhedron :
    ∃ (M : Matrix (Fin 3) (Fin 2) ℝ) (d : Fin 3 → ℝ), ex1P = M.halfspacePolyhedron d := by
  let M : Matrix (Fin 3) (Fin 2) ℝ := ![![-1, 0], ![0, -1], ![-Real.sqrt 2, 1]]
  let d : Fin 3 → ℝ := ![0, 0, 0]
  refine ⟨M, d, ?_⟩
  ext p
  rw [mem_ex1P_iff, Matrix.mem_halfspacePolyhedron_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simp [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · intro h
    have h0 : 0 ≤ p 0 := by
      simpa [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
    have h1 : 0 ≤ p 1 := by
      simpa [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 1
    have h2 : p 1 ≤ Real.sqrt 2 * p 0 := by
      simpa [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 2
    exact ⟨h0, h1, by linarith⟩

/-- The origin is feasible for the planar irrational-ray master program. -/
theorem zero_mem_ex1_masterFeasible :
    (0 : Fin 2 → ℝ) ∈ masterFeasible ex1A ex1b ex1X := by
  rw [mem_masterFeasible_iff]
  refine ⟨⟨by simp, zero_mem_intPoints⟩, fun i ↦ ?_⟩
  fin_cases i; simp

/-- The planar irrational-ray master program is feasible. -/
theorem ex1_masterFeasible_nonempty : (masterFeasible ex1A ex1b ex1X).Nonempty :=
  ⟨0, zero_mem_ex1_masterFeasible⟩

/-- For the planar irrational-ray instance, the Lagrangian dual function satisfies
$\mathcal{G}(\lambda) = -\infty$ for every $\lambda \in \mathbb{R}_+$. -/
theorem ex1_dualFun_eq_bot (lam : Fin 1 → ℝ) (hlam : 0 ≤ lam) :
    dualFun ex1A ex1b ex1c ex1X lam = ⊥ := by
  apply ereal_eq_bot_of_forall_le_coe
  intro r
  rw [dualFun_def]
  let x : ℕ := ⌊max (lam 0 - r) 0⌋₊ + 1
  let y : ℕ := ⌊Real.sqrt 2 * (x : ℝ)⌋₊
  let p : Fin 2 → ℝ := ![(x : ℝ), (y : ℝ)]
  have hp_mem : p ∈ ex1X := by
    refine ⟨?_, nat2_mem_intPoints x y⟩
    simp only [mem_ex1P_iff, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hyle := Nat.floor_le (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg x))
    exact ⟨Nat.cast_nonneg x, Nat.cast_nonneg y, by linarith⟩
  refine (sInf_le (Set.mem_image_of_mem _ hp_mem)).trans ?_
  rw [EReal.coe_le_coe_iff]
  have hobj : ex1c ⬝ᵥ p + lam ⬝ᵥ (ex1b - ex1A *ᵥ p) =
      -(x : ℝ) + lam 0 * (Real.sqrt 2 * (x : ℝ) - (y : ℝ)) := by
    rw [ex1c_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, ex1b_zero,
      ex1A_mulVec_zero, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hobj]
  have hdiff : Real.sqrt 2 * (x : ℝ) - (y : ℝ) < 1 := by
    linarith [Nat.lt_floor_add_one (Real.sqrt 2 * (x : ℝ))]
  have hx_ge : lam 0 - r < (x : ℝ) := by
    have h2 := Nat.lt_floor_add_one (max (lam 0 - r) 0)
    have hx_eq : (x : ℝ) = (⌊max (lam 0 - r) 0⌋₊ : ℝ) + 1 := by simp [x]
    linarith [le_max_left (lam 0 - r) 0]
  have hlam0 : 0 ≤ lam 0 := hlam 0
  nlinarith

/-- For the planar irrational-ray instance, the Lagrangian dual optimal value is
$v^L = -\infty$. -/
theorem ex1_lagrangianVal_eq_bot : lagrangianVal ex1A ex1b ex1c ex1X = ⊥ := by
  rw [lagrangianVal_def]
  refine le_bot_iff.mp (sSup_le ?_)
  rintro _ ⟨lam, hlam, rfl⟩
  rw [ex1_dualFun_eq_bot lam hlam]

/-- Exact description of $\mathrm{conv}(X)$ for the planar irrational-ray instance: the
polyhedron $P$ minus the open irrational boundary ray $\{(x, \sqrt{2} x) : x > 0\}$. -/
theorem ex1_convexHull_eq :
    convexHull ℝ ex1X =
      {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ -Real.sqrt 2 * p 0 + p 1 ≤ 0} \
      {p : Fin 2 → ℝ | p 1 = Real.sqrt 2 * p 0 ∧ 0 < p 0} := by
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · intro p hp
      refine ⟨hp.1, ?_⟩
      rintro ⟨heq, hpos⟩
      rcases (mem_intPoints_iff.mp hp.2) 0 with ⟨a, ha⟩
      rcases (mem_intPoints_iff.mp hp.2) 1 with ⟨b, hb⟩
      have ha_ne : (a : ℝ) ≠ 0 := by linarith
      have hrat : ((b / a : ℚ) : ℝ) = Real.sqrt 2 := by
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff ha_ne, ha, hb]
        linarith
      exact irrational_sqrt_two ⟨b / a, hrat⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      refine ⟨⟨add_nonneg (mul_nonneg ha hp₁.1.1) (mul_nonneg hb hp₂.1.1),
        add_nonneg (mul_nonneg ha hp₁.1.2.1) (mul_nonneg hb hp₂.1.2.1), ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hp₁.1.2.2, hp₂.1.2.2]
      · rintro ⟨heq, hpos⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq hpos
        have h1 : 0 ≤ Real.sqrt 2 * p₁ 0 - p₁ 1 := by linarith [hp₁.1.2.2]
        have h2 : 0 ≤ Real.sqrt 2 * p₂ 0 - p₂ 1 := by linarith [hp₂.1.2.2]
        have ht1 : a * (Real.sqrt 2 * p₁ 0 - p₁ 1) = 0 := by
          nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]
        have ht2 : b * (Real.sqrt 2 * p₂ 0 - p₂ 1) = 0 := by
          nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]
        by_cases h1pos : 0 < a * p₁ 0
        · have ha_pos : 0 < a := by nlinarith [hp₁.1.1]
          have hp1_eq := (mul_eq_zero.mp ht1).resolve_left ha_pos.ne'
          exact hp₁.2 ⟨by linarith, by nlinarith⟩
        · have hb_pos : 0 < b := by nlinarith [hp₂.1.1]
          have hp2_eq := (mul_eq_zero.mp ht2).resolve_left hb_pos.ne'
          exact hp₂.2 ⟨by linarith, by nlinarith⟩
  · intro p ⟨⟨hx0, hy0, hle⟩, hnot⟩
    have h0X : (0 : Fin 2 → ℝ) ∈ ex1X := (mem_masterFeasible_iff.mp zero_mem_ex1_masterFeasible).1
    by_cases hzero : p 0 = 0
    · have hp_eq : p = 0 := by
        ext i; fin_cases i
        · exact hzero
        · change p 1 = 0; nlinarith [Real.sqrt_nonneg 2]
      rw [hp_eq]
      exact subset_convexHull ℝ ex1X h0X
    · have hx_pos : 0 < p 0 := lt_of_le_of_ne hx0 (Ne.symm hzero)
      have hlt : p 1 < Real.sqrt 2 * p 0 := by
        by_contra hge; push Not at hge; exact hnot ⟨by linarith, hx_pos⟩
      rcases exists_rat_btwn ((div_lt_iff₀ hx_pos).mpr hlt) with ⟨q, hq_gt, hq_lt⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (div_nonneg hy0 hx_pos.le) hq_gt
      have hq_num_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq_pos)
      let d : ℕ := q.den
      let m : ℕ := q.num.toNat
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr q.den_pos
      have hm_eq : (m : ℝ) = (q.num : ℝ) := by
        have : (m : ℤ) = q.num := Int.toNat_of_nonneg hq_num_pos.le
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < (m : ℝ) := by rw [hm_eq]; exact_mod_cast hq_num_pos
      have hq_eq : (q : ℝ) = (m : ℝ) / (d : ℝ) := by rw [hm_eq, Rat.cast_def]
      let k : ℕ := ⌊p 0⌋₊ + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hkd_pos : 0 < (k : ℝ) * (d : ℝ) := mul_pos hk_pos hd_pos
      have hkd_gt : p 0 < (k : ℝ) * (d : ℝ) := by
        have h1 : p 0 < (k : ℝ) := by
          simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (p 0)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast q.den_pos
        nlinarith
      let v₁ : Fin 2 → ℝ := ![((k * d : ℕ) : ℝ), 0]
      let v₂ : Fin 2 → ℝ := ![((k * d : ℕ) : ℝ), ((k * m : ℕ) : ℝ)]
      have hv₁ : v₁ ∈ convexHull ℝ ex1X := by
        refine subset_convexHull ℝ ex1X ⟨?_, by simpa [v₁] using nat2_mem_intPoints (k * d) 0⟩
        simp only [mem_ex1P_iff, v₁, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨Nat.cast_nonneg _, le_rfl,
          by nlinarith [Real.sqrt_nonneg 2, Nat.cast_nonneg (α := ℝ) (k * d)]⟩
      have hv₂ : v₂ ∈ convexHull ℝ ex1X := by
        refine subset_convexHull ℝ ex1X ⟨?_, nat2_mem_intPoints (k * d) (k * m)⟩
        simp only [mem_ex1P_iff, v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]
        have hmd : (m : ℝ) < Real.sqrt 2 * (d : ℝ) := (div_lt_iff₀ hd_pos).mp (hq_eq ▸ hq_lt)
        exact ⟨by positivity, by positivity, by nlinarith⟩
      let s : ℝ := (p 1 / p 0) / (q : ℝ)
      let u : Fin 2 → ℝ := (1 - s) • v₁ + s • v₂
      have hu : u ∈ convexHull ℝ ex1X :=
        (convex_convexHull ℝ ex1X) hv₁ hv₂ (by linarith [(div_le_one hq_pos).mpr hq_gt.le])
          (div_nonneg (div_nonneg hy0 hx_pos.le) hq_pos.le) (by ring)
      let t : ℝ := p 0 / ((k : ℝ) * (d : ℝ))
      have hp_comb : (1 - t) • (0 : Fin 2 → ℝ) + t • u = p := by
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            u, v₁, v₂, Matrix.cons_val_zero, Nat.cast_mul, t]
          field_simp [hkd_pos.ne']
          ring
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            u, v₁, v₂, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_mul, t, s, hq_eq]
          field_simp [hkd_pos.ne', hx_pos.ne', hm_pos.ne', hd_pos.ne']
          ring
      rw [← hp_comb]
      exact (convex_convexHull ℝ ex1X) (subset_convexHull ℝ ex1X h0X) hu
        (by linarith [(div_le_one hkd_pos).mpr hkd_gt.le]) (div_nonneg hx0 hkd_pos.le) (by ring)

/-- For the planar irrational-ray instance, the only feasible point of the convex-hull relaxation
is the origin. -/
theorem ex1_geoffrionFeasible_eq : geoffrionFeasible ex1A ex1b ex1X = {0} := by
  ext p
  simp only [mem_geoffrionFeasible_iff, ex1_convexHull_eq, mem_sdiff, mem_ofPred_eq, Pi.le_def,
    Fin.forall_fin_one, ex1b_zero, ex1A_mulVec_zero, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨hx0, _, hle⟩, hnot⟩, hge⟩
    have heq : p 1 = Real.sqrt 2 * p 0 := by linarith
    have hx_eq : p 0 = 0 := by
      by_contra hne
      exact hnot ⟨heq, lt_of_le_of_ne hx0 (Ne.symm hne)⟩
    ext i; fin_cases i
    · exact hx_eq
    · simp [heq, hx_eq]
  · rintro rfl; simp

/-- For the planar irrational-ray instance, the convex-hull relaxation optimal value is
$v^\star = 0$. -/
theorem ex1_geoffrionVal_eq : geoffrionVal ex1A ex1b ex1c ex1X = 0 := by
  rw [geoffrionVal_def, ex1_geoffrionFeasible_eq]; simp

/-- The planar irrational-ray instance exhibits a strict duality gap $v^L < v^\star$. -/
theorem ex1_lagrangianVal_lt_geoffrionVal :
    lagrangianVal ex1A ex1b ex1c ex1X < geoffrionVal ex1A ex1b ex1c ex1X := by
  rw [ex1_lagrangianVal_eq_bot, ex1_geoffrionVal_eq]
  exact EReal.bot_lt_coe 0

/-- For the planar irrational-ray instance, the closure of $\mathrm{conv}(X)$ equals $P$. -/
theorem ex1_closure_convexHull_eq : closure (convexHull ℝ ex1X) = ex1P := by
  refine Subset.antisymm ?_ ?_
  · rcases ex1P_eq_halfspacePolyhedron with ⟨M, d, hP⟩
    refine closure_minimal (ex1_convexHull_eq ▸ sdiff_subset) ?_
    rw [hP]; exact M.isClosed_halfspacePolyhedron d
  · intro p hp
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ![p 0 + 1 / ((n : ℝ) + 1), p 1], ?_, ?_⟩
    · intro n
      rw [ex1_convexHull_eq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      refine ⟨⟨by simp only [Matrix.cons_val_zero]; linarith [hp.1], hp.2.1, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [hp.2.2]
      · rintro ⟨heq, _⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
        nlinarith [hp.2.2]
    · rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · simpa [one_div] using
          (tendsto_const_nhds (x := p 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · simp

/-- For the planar irrational-ray instance, the closed convex-hull relaxation has optimal value
$\bar v^\star = -\infty$. -/
theorem ex1_closedGeoffrionVal_eq_bot : closedGeoffrionVal ex1A ex1b ex1c ex1X = ⊥ := by
  apply ereal_eq_bot_of_forall_le_coe
  intro r
  rw [closedGeoffrionVal_def]
  let t : ℝ := max (-r) 0
  let p : Fin 2 → ℝ := ![t, Real.sqrt 2 * t]
  have hp_mem : p ∈ closedGeoffrionFeasible ex1A ex1b ex1X := by
    rw [mem_closedGeoffrionFeasible_iff, ex1_closure_convexHull_eq]
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [mem_ex1P_iff, p, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨le_max_right _ _, mul_nonneg (Real.sqrt_nonneg 2) (le_max_right _ _), by linarith⟩
    · fin_cases i; simp [p]
  refine (sInf_le (Set.mem_image_of_mem _ hp_mem)).trans ?_
  rw [EReal.coe_le_coe_iff]
  simp only [ex1c_dotProduct, p, Matrix.cons_val_zero]
  linarith [le_max_left (-r) 0]

/-- For the planar irrational-ray instance, taking the closure restores equality
$v^L = \bar v^\star$. -/
theorem ex1_lagrangianVal_eq_closedGeoffrionVal :
    lagrangianVal ex1A ex1b ex1c ex1X = closedGeoffrionVal ex1A ex1b ex1c ex1X := by
  rw [ex1_lagrangianVal_eq_bot, ex1_closedGeoffrionVal_eq_bot]

end Example1

section Example2

/-- Lower slice $P^1 = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2} x - y \ge 0,\, y \ge 0,\,
z = 0\}$ of the two-slice three-dimensional instance. -/
def ex2P1 : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ p 2 = 0}

lemma ex2P1_def :
    ex2P1 = {p : Fin 3 → ℝ | 0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ p 2 = 0} := by rfl

@[simp]
lemma mem_ex2P1_iff {p : Fin 3 → ℝ} :
    p ∈ ex2P1 ↔ 0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ p 2 = 0 := by rfl

/-- Upper slice $P^2 = \{(x, y, z) \in \mathbb{R}^3 \mid \sqrt{2} x - y \ge 0,\, y \ge 0,\,
x \ge 1/2,\, z = 1\}$ of the two-slice three-dimensional instance. -/
def ex2P2 : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ (1 / 2 : ℝ) ≤ p 0 ∧ p 2 = 1}

lemma ex2P2_def :
    ex2P2 = {p : Fin 3 → ℝ |
      0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ (1 / 2 : ℝ) ≤ p 0 ∧ p 2 = 1} := by rfl

@[simp]
lemma mem_ex2P2_iff {p : Fin 3 → ℝ} :
    p ∈ ex2P2 ↔
      0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ (1 / 2 : ℝ) ≤ p 0 ∧ p 2 = 1 := by rfl

/-- Polyhedron $P = \mathrm{conv}(P^1 \cup P^2)$ of the two-slice three-dimensional instance. -/
def ex2P : Set (Fin 3 → ℝ) := convexHull ℝ (ex2P1 ∪ ex2P2)

lemma ex2P_def : ex2P = convexHull ℝ (ex2P1 ∪ ex2P2) := by rfl

/-- Integer-point ground set $X = P \cap \mathbb{Z}^3$ of the two-slice three-dimensional
instance. -/
def ex2X : Set (Fin 3 → ℝ) := ex2P ∩ intPoints (Fin 3)

lemma ex2X_def : ex2X = ex2P ∩ intPoints (Fin 3) := by rfl

@[simp]
lemma mem_ex2X_iff {p : Fin 3 → ℝ} :
    p ∈ ex2X ↔ p ∈ ex2P ∧ p ∈ intPoints (Fin 3) := by rfl

/-- Constraint matrix $A = \begin{pmatrix} -\sqrt{2} & 1 & 0 \end{pmatrix}$ of the two-slice
three-dimensional instance. -/
noncomputable def ex2A : Matrix (Fin 1) (Fin 3) ℝ := ![![-Real.sqrt 2, 1, 0]]

lemma ex2A_def : ex2A = ![![-Real.sqrt 2, 1, 0]] := by rfl

/-- Right-hand side vector $b = (0)$ of the two-slice three-dimensional instance. -/
def ex2b : Fin 1 → ℝ := ![0]

lemma ex2b_def : ex2b = ![0] := by rfl

/-- Objective vector $c = (0, 0, -1)$ of the two-slice three-dimensional instance. -/
def ex2c : Fin 3 → ℝ := ![0, 0, -1]

lemma ex2c_def : ex2c = ![0, 0, -1] := by rfl

@[simp]
lemma ex2A_mulVec_zero (p : Fin 3 → ℝ) :
    (ex2A *ᵥ p) 0 = -Real.sqrt 2 * p 0 + p 1 := by
  simp [ex2A_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
lemma ex2b_zero : ex2b 0 = 0 := by simp [ex2b_def]

@[simp]
lemma ex2c_dotProduct (p : Fin 3 → ℝ) : ex2c ⬝ᵥ p = -p 2 := by
  simp [ex2c_def, dotProduct, Fin.sum_univ_three]

/-- Explicit half-space characterization of $P = \mathrm{conv}(P^1 \cup P^2)$ for the two-slice
three-dimensional instance. -/
theorem ex2P_eq :
    ex2P =
      {p : Fin 3 → ℝ |
        0 ≤ Real.sqrt 2 * p 0 - p 1 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 ∧ p 2 ≤ 2 * p 0} := by
  refine Subset.antisymm ?_ ?_
  · rw [ex2P_def]
    refine convexHull_min ?_ ?_
    · rintro p (hp | hp)
      · have hx0 : 0 ≤ p 0 := by
          have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          nlinarith [hp.1, hp.2.1]
        exact ⟨hp.1, hp.2.1, by linarith [hp.2.2], by linarith [hp.2.2], by linarith [hp.2.2]⟩
      · exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.2], by linarith [hp.2.2.2],
          by linarith [hp.2.2.1, hp.2.2.2]⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hp₁.1, hp₂.1], by nlinarith [hp₁.2.1, hp₂.2.1],
        by nlinarith [hp₁.2.2.1, hp₂.2.2.1], by nlinarith [hp₁.2.2.2.1, hp₂.2.2.2.1],
        by nlinarith [hp₁.2.2.2.2, hp₂.2.2.2.2]⟩
  · intro p ⟨h1, h2, h3, h4, h5⟩
    rw [ex2P_def]
    by_cases hz0 : p 2 = 0
    · exact subset_convexHull ℝ _ (Or.inl ⟨h1, h2, hz0⟩)
    · by_cases hz1 : p 2 = 1
      · exact subset_convexHull ℝ _ (Or.inr ⟨h1, h2, by linarith, hz1⟩)
      · have ht_pos : 0 < p 2 := lt_of_le_of_ne h3 (Ne.symm hz0)
        have hq₁ : (0 : Fin 3 → ℝ) ∈ convexHull ℝ (ex2P1 ∪ ex2P2) :=
          subset_convexHull ℝ _ (Or.inl (by simp))
        let q₂ : Fin 3 → ℝ := ![p 0 / p 2, p 1 / p 2, 1]
        have hq₂ : q₂ ∈ convexHull ℝ (ex2P1 ∪ ex2P2) := by
          refine subset_convexHull ℝ _ (Or.inr ?_)
          simp only [mem_ex2P2_iff, q₂, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          refine ⟨?_, div_nonneg h2 ht_pos.le,
            (div_le_div_iff₀ (by norm_num) ht_pos).mpr (by linarith), rfl⟩
          have : Real.sqrt 2 * (p 0 / p 2) - p 1 / p 2 = (Real.sqrt 2 * p 0 - p 1) / p 2 := by ring
          rw [this]
          exact div_nonneg h1 ht_pos.le
        have hcomb : (1 - p 2) • (0 : Fin 3 → ℝ) + p 2 • q₂ = p := by
          ext i; fin_cases i <;> simp [q₂, mul_div_cancel₀ _ ht_pos.ne']
        rw [← hcomb]
        exact (convex_convexHull ℝ _) hq₁ hq₂ (by linarith) ht_pos.le (by ring)

/-- The set `ex2P` is a half-space polyhedron in $\mathbb{R}^3$. -/
theorem ex2P_eq_halfspacePolyhedron :
    ∃ (M : Matrix (Fin 5) (Fin 3) ℝ) (d : Fin 5 → ℝ), ex2P = M.halfspacePolyhedron d := by
  let M : Matrix (Fin 5) (Fin 3) ℝ :=
    ![![-Real.sqrt 2, 1, 0], ![0, -1, 0], ![0, 0, -1], ![0, 0, 1], ![-2, 0, 1]]
  let d : Fin 5 → ℝ := ![0, 0, 0, 1, 0]
  refine ⟨M, d, ?_⟩
  rw [ex2P_eq]
  ext p
  rw [mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> simp [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    simp [M, d, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma closure_convexHull_ex2X_subset_ex2P :
    closure (convexHull ℝ ex2X) ⊆ ex2P := by
  rcases ex2P_eq_halfspacePolyhedron with ⟨M, d, hP⟩
  have hclosed : IsClosed ex2P := hP ▸ M.isClosed_halfspacePolyhedron d
  have hconv : Convex ℝ ex2P := hP ▸ M.convex_halfspacePolyhedron d
  exact closure_minimal (convexHull_min inter_subset_left hconv) hclosed

/-- The origin is feasible for the two-slice three-dimensional master program. -/
theorem zero_mem_ex2_masterFeasible :
    (0 : Fin 3 → ℝ) ∈ masterFeasible ex2A ex2b ex2X := by
  rw [mem_masterFeasible_iff]
  refine ⟨⟨by rw [ex2P_eq]; simp, zero_mem_intPoints⟩, fun i ↦ ?_⟩
  fin_cases i; simp

/-- The two-slice three-dimensional master program is feasible. -/
theorem ex2_masterFeasible_nonempty : (masterFeasible ex2A ex2b ex2X).Nonempty :=
  ⟨0, zero_mem_ex2_masterFeasible⟩

/-- Every integer point of $P$ lies on either the lower slice $P^1$ or the upper slice $P^2$. -/
theorem ex2X_eq_union : ex2X = (ex2P1 ∪ ex2P2) ∩ intPoints (Fin 3) := by
  ext p
  simp only [mem_ex2X_iff, mem_inter_iff, mem_union]
  refine ⟨fun ⟨hp, hint⟩ ↦ ⟨?_, hint⟩, fun ⟨hp, hint⟩ ↦ ⟨ex2P_def ▸ subset_convexHull ℝ _ hp, hint⟩⟩
  rw [ex2P_eq] at hp
  rcases hp with ⟨h1, h2, h3, h4, h5⟩
  rcases (mem_intPoints_iff.mp hint) 2 with ⟨z, hz⟩
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ h3)
  have hz1 : z ≤ 1 := by exact_mod_cast (hz ▸ h4)
  rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
  · exact Or.inl ⟨h1, h2, by simpa using hz.symm⟩
  · have hp2 : p 2 = 1 := by simpa using hz.symm
    exact Or.inr ⟨h1, h2, by linarith, hp2⟩

/-- For the two-slice three-dimensional instance, the Lagrangian dual function is identically $-1$
on $\mathbb{R}_+$. -/
theorem ex2_dualFun_eq (lam : Fin 1 → ℝ) (hlam : 0 ≤ lam) :
    dualFun ex2A ex2b ex2c ex2X lam = (-1 : EReal) := by
  have hlam0 : 0 ≤ lam 0 := hlam 0
  refine le_antisymm ?_ ?_
  · apply ereal_le_coe_of_forall_pos
    intro ε hε
    rw [dualFun_def]
    have hden_pos : 0 < lam 0 + 1 := by linarith
    rcases exists_pell_sqrt_two_approx 0 (ε / (lam 0 + 1)) (div_pos hε hden_pos) with
      ⟨x, y, hx_pos, hdiff_pos, hdiff_lt⟩
    have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hx_pos)
    let p : Fin 3 → ℝ := ![(x : ℝ), (y : ℝ), 1]
    have hp_mem : p ∈ ex2X := by
      rw [ex2X_eq_union]
      refine ⟨Or.inr ?_, by simpa [p] using nat3_mem_intPoints x y 1⟩
      simp only [mem_ex2P2_iff, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact ⟨hdiff_pos.le, Nat.cast_nonneg y, by linarith, rfl⟩
    refine (sInf_le (Set.mem_image_of_mem _ hp_mem)).trans ?_
    rw [EReal.coe_le_coe_iff]
    have hobj : ex2c ⬝ᵥ p + lam ⬝ᵥ (ex2b - ex2A *ᵥ p) =
        -1 + lam 0 * (Real.sqrt 2 * (x : ℝ) - (y : ℝ)) := by
      rw [ex2c_dotProduct]
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, ex2b_zero, ex2A_mulVec_zero]
      change -(1 : ℝ) + lam 0 * (0 - (-Real.sqrt 2 * (x : ℝ) + (y : ℝ))) = _
      ring
    rw [hobj]
    have hmul := mul_le_mul_of_nonneg_left hdiff_lt.le hlam0
    have hfrac : lam 0 * (ε / (lam 0 + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hden_pos]; nlinarith
    linarith
  · rw [dualFun_def]
    refine le_sInf ?_
    rintro _ ⟨p, hp, rfl⟩
    change ((-1 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff]
    have hpP : p ∈ ex2P := hp.1
    rw [ex2P_eq] at hpP
    have hobj : ex2c ⬝ᵥ p + lam ⬝ᵥ (ex2b - ex2A *ᵥ p) =
        -p 2 + lam 0 * (Real.sqrt 2 * p 0 - p 1) := by
      rw [ex2c_dotProduct]
      simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, ex2b_zero, ex2A_mulVec_zero]
      ring
    rw [hobj]
    linarith [hpP.2.2.2.1, mul_nonneg hlam0 hpP.1]

/-- For the two-slice three-dimensional instance, the Lagrangian dual optimal value is
$v^L = -1$. -/
theorem ex2_lagrangianVal_eq : lagrangianVal ex2A ex2b ex2c ex2X = (-1 : EReal) := by
  rw [lagrangianVal_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨0, mem_ofPred_eq.mpr le_rfl, ex2_dualFun_eq 0 le_rfl⟩)
  rintro _ ⟨lam, hlam, rfl⟩
  rw [ex2_dualFun_eq lam hlam]

private lemma isClosed_ex2P1 : IsClosed ex2P1 := by
  rw [ex2P1_def]
  have h1 : IsClosed {p : Fin 3 → ℝ | 0 ≤ Real.sqrt 2 * p 0 - p 1} :=
    isClosed_le continuous_const
      ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1))
  have h2 : IsClosed {p : Fin 3 → ℝ | 0 ≤ p 1} := isClosed_le continuous_const (continuous_apply 1)
  have h3 : IsClosed {p : Fin 3 → ℝ | p 2 = 0} := isClosed_eq (continuous_apply 2) continuous_const
  simpa [ofPred_and] using h1.inter (h2.inter h3)

private lemma convex_ex2P1 : Convex ℝ ex2P1 := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ex2P1_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hp₁.1, hp₂.1], by nlinarith [hp₁.2.1, hp₂.2.1],
    by nlinarith [hp₁.2.2, hp₂.2.2]⟩

private lemma isClosed_ex2P2 : IsClosed ex2P2 := by
  rw [ex2P2_def]
  have h1 : IsClosed {p : Fin 3 → ℝ | 0 ≤ Real.sqrt 2 * p 0 - p 1} :=
    isClosed_le continuous_const
      ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1))
  have h2 : IsClosed {p : Fin 3 → ℝ | 0 ≤ p 1} := isClosed_le continuous_const (continuous_apply 1)
  have h3 : IsClosed {p : Fin 3 → ℝ | (1 / 2 : ℝ) ≤ p 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  have h4 : IsClosed {p : Fin 3 → ℝ | p 2 = 1} := isClosed_eq (continuous_apply 2) continuous_const
  simpa [ofPred_and] using h1.inter (h2.inter (h3.inter h4))

private lemma convex_ex2P2 : Convex ℝ ex2P2 := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ex2P2_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [hp₁.1, hp₂.1], by nlinarith [hp₁.2.1, hp₂.2.1],
    by nlinarith [hp₁.2.2.1, hp₂.2.2.1], by nlinarith [hp₁.2.2.2, hp₂.2.2.2]⟩

/-- For the lower slice $P^1$, $\overline{\mathrm{conv}}(P^1 \cap \mathbb{Z}^3) = P^1$. -/
theorem ex2_closure_convexHull_P1 :
    closure (convexHull ℝ (ex2P1 ∩ intPoints (Fin 3))) = ex2P1 := by
  refine Subset.antisymm
    (closure_minimal (convexHull_min inter_subset_left convex_ex2P1) isClosed_ex2P1) ?_
  let emb : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q ↦ ![q 0, q 1, 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  have himg_sub : emb '' ex1X ⊆ ex2P1 ∩ intPoints (Fin 3) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [mem_ex2P1_iff, emb, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
      exact ⟨by linarith [hq.1.2.2], hq.1.2.1, rfl⟩
    · rw [mem_intPoints_iff]
      intro i; fin_cases i
      · exact (mem_intPoints_iff.mp hq.2) 0
      · exact (mem_intPoints_iff.mp hq.2) 1
      · exact ⟨0, by simp [emb]⟩
  intro p hp
  let q : Fin 2 → ℝ := ![p 0, p 1]
  have hq_mem : q ∈ closure (convexHull ℝ ex1X) := by
    rw [ex1_closure_convexHull_eq]
    have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [mem_ex1P_iff, q, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by nlinarith [hp.1, hp.2.1], hp.2.1, by linarith [hp.1]⟩
  have hp_eq : p = emb q := by ext i; fin_cases i <;> simp [emb, q, hp.2.2]
  rw [hp_eq]
  have h1 := image_closure_subset_closure_image emb.continuous_of_finiteDimensional ⟨q, hq_mem, rfl⟩
  have h2 : emb '' convexHull ℝ ex1X ⊆ convexHull ℝ (ex2P1 ∩ intPoints (Fin 3)) := by
    rw [LinearMap.image_convexHull]
    exact convexHull_mono himg_sub
  exact closure_mono h2 h1

/-- Separating linear inequality on $\overline{\mathrm{conv}}(X)$ for the two-slice instance:
for every $R \ge 1$, there exists $\eta > 0$ such that every $p \in \overline{\mathrm{conv}}(X)$
satisfies $\eta z \le (\sqrt{2} + \eta / R) x - y$. -/
theorem ex2_separating_ineq {R : ℝ} (hR : 1 ≤ R) :
    ∃ η : ℝ, 0 < η ∧
      ∀ p ∈ closure (convexHull ℝ ex2X),
        η * p 2 ≤ (Real.sqrt 2 + η / R) * p 0 - p 1 := by
  let N : ℕ := ⌊R⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by simpa using hR)
  let f : ℕ → ℝ := fun k ↦ Real.sqrt 2 * (k : ℝ) - (⌊Real.sqrt 2 * (k : ℝ)⌋₊ : ℝ)
  have hf_pos : ∀ k ∈ Finset.Icc 1 N, 0 < f k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle := Nat.floor_le (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg k))
    have hne : Real.sqrt 2 * (k : ℝ) ≠ (⌊Real.sqrt 2 * (k : ℝ)⌋₊ : ℝ) := by
      intro heq
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hrat : ((((⌊Real.sqrt 2 * (k : ℝ)⌋₊ : ℕ) : ℚ) / (k : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff hk_ne]; linarith
      exact irrational_sqrt_two ⟨_, hrat⟩
    exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
  have hIcc_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN_pos⟩⟩
  let η : ℝ := (Finset.Icc 1 N).inf' hIcc_ne f
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hIcc_ne).mpr hf_pos
  have hR_pos : 0 < R := by linarith
  refine ⟨η, hη_pos, ?_⟩
  let H : Set (Fin 3 → ℝ) := {p | η * p 2 ≤ (Real.sqrt 2 + η / R) * p 0 - p 1}
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_const.mul (continuous_apply 2))
      ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1))
  have hH_conv : Convex ℝ H := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    dsimp only [H, mem_ofPred_eq] at hp₁ hp₂ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  refine closure_minimal (convexHull_min ?_ hH_conv) hH_closed
  intro p hp
  rw [ex2X_eq_union] at hp
  rcases hp with ⟨hp1 | hp2, hint⟩
  · have hx0 : 0 ≤ p 0 := by
      have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [hp1.1, hp1.2.1]
    have hε0 : 0 ≤ η / R := div_nonneg hη_pos.le hR_pos.le
    dsimp only [H, mem_ofPred_eq]
    rw [hp1.2.2, mul_zero]
    nlinarith [hp1.1]
  · rcases (mem_intPoints_iff.mp hint) 0 with ⟨a, ha⟩
    rcases (mem_intPoints_iff.mp hint) 1 with ⟨b, hb⟩
    have ha_pos : 1 ≤ a := by
      have : (1 / 2 : ℝ) ≤ (a : ℝ) := ha ▸ hp2.2.2.1
      by_contra h
      have ha0 : (a : ℝ) ≤ 0 := by exact_mod_cast (show a ≤ 0 by omega)
      linarith
    have hb_nonneg : 0 ≤ b := by exact_mod_cast (hb ▸ hp2.2.1 : (0 : ℝ) ≤ (b : ℝ))
    let k : ℕ := a.toNat
    let m : ℕ := b.toNat
    have hk_eq : (k : ℝ) = p 0 := by
      rw [← ha, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hm_eq : (m : ℝ) = p 1 := by
      rw [← hb, ← Int.cast_natCast, Int.toNat_of_nonneg hb_nonneg]
    have hgap0 : 0 ≤ Real.sqrt 2 * (k : ℝ) - (m : ℝ) := by
      have := hp2.1; rw [← hk_eq, ← hm_eq] at this; exact this
    dsimp only [H, mem_ofPred_eq]
    rw [hp2.2.2.2, mul_one, ← hk_eq, ← hm_eq]
    by_cases hkN : k ≤ N
    · have hη_le : η ≤ f k := Finset.inf'_le f (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
      have hm_le : (m : ℝ) ≤ (⌊Real.sqrt 2 * (k : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.le_floor (by linarith : (m : ℝ) ≤ Real.sqrt 2 * (k : ℝ))
      have hε_term : 0 ≤ (η / R) * (k : ℝ) := by positivity
      dsimp only [f] at hη_le
      nlinarith
    · have hk_gt_R : R < (k : ℝ) := by
        have h1 := Nat.lt_floor_add_one R
        have h2 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show N + 1 ≤ k by omega)
        linarith
      have hε_ge : η ≤ (η / R) * (k : ℝ) := by
        have : η = (η / R) * R := by field_simp [hR_pos.ne']
        nlinarith [div_nonneg hη_pos.le hR_pos.le]
      nlinarith

/-- For the upper slice $P^2$, $\overline{\mathrm{conv}}(P^2 \cap \mathbb{Z}^3)$ is disjoint from
the half-space $-\sqrt{2} x + y \ge 0$. -/
theorem ex2_closure_convexHull_P2_disjoint :
    closure (convexHull ℝ (ex2P2 ∩ intPoints (Fin 3))) ∩
      {p : Fin 3 → ℝ | 0 ≤ -Real.sqrt 2 * p 0 + p 1} = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hp hge
  have hp2 : p ∈ ex2P2 :=
    closure_minimal (convexHull_min inter_subset_left convex_ex2P2) isClosed_ex2P2 hp
  have hpX : p ∈ closure (convexHull ℝ ex2X) :=
    closure_mono (convexHull_mono (ex2X_eq_union ▸ inter_subset_inter_left _ subset_union_right)) hp
  let R : ℝ := max (p 0 + 1) 1
  rcases ex2_separating_ineq (le_max_right (p 0 + 1) 1) with ⟨η, hη, hineq⟩
  have h1 := hineq p hpX; rw [hp2.2.2.2, mul_one] at h1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_gt : p 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h2 : η ≤ (η / R) * p 0 := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hR_pos.le
  field_simp [hR_pos.ne'] at h3
  nlinarith

private lemma ex2_add_ray_mem_convexHull_P2 {a w : Fin 3 → ℝ}
    (ha : a ∈ convexHull ℝ (ex2P2 ∩ intPoints (Fin 3)))
    (hw0 : 0 < w 0) (hw1 : 0 ≤ w 1) (hw_slope : w 1 ≤ Real.sqrt 2 * w 0) (hw2 : w 2 = 0) :
    a + w ∈ convexHull ℝ (ex2P2 ∩ intPoints (Fin 3)) := by
  set S : Set (Fin 3 → ℝ) := ex2P2 ∩ intPoints (Fin 3)
  have ha2 : a ∈ ex2P2 := convexHull_min inter_subset_left convex_ex2P2 ha
  have hγ : 0 < Real.sqrt 2 * a 0 - a 1 := by
    by_contra hle; push Not at hle
    have hmem : a ∈ closure (convexHull ℝ S) ∩ {p | 0 ≤ -Real.sqrt 2 * p 0 + p 1} :=
      ⟨subset_closure ha, by simp only [mem_ofPred_eq]; linarith⟩
    rw [ex2_closure_convexHull_P2_disjoint] at hmem
    exact hmem
  set γ : ℝ := Real.sqrt 2 * a 0 - a 1
  rcases exists_pell_sqrt_two_approx 0 γ hγ with ⟨x₁, y₁, hx₁_pos, hdiff₁_pos, hdiff₁_lt⟩
  have hx₁_ge1 : (1 : ℝ) ≤ (x₁ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hx₁_pos)
  set δ : ℝ := γ - (Real.sqrt 2 * (x₁ : ℝ) - (y₁ : ℝ))
  have hδ_pos : 0 < δ := sub_pos.mpr hdiff₁_lt
  let k : ℝ := max 2 (((x₁ : ℝ) - a 0 + 1) / w 0)
  have hk_gt1 : 1 < k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk_pos : 0 < k := by linarith
  let q : Fin 3 → ℝ := a + k • w
  have hq0_gt : (x₁ : ℝ) < q 0 := by
    have hmul := (div_le_iff₀ hw0).mp (le_max_right 2 (((x₁ : ℝ) - a 0 + 1) / w 0))
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hq1_nonneg : 0 ≤ q 1 := by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha2.2.1]
  have hq2_eq : q 2 = 1 := by simp [q, ha2.2.2.2, hw2]
  have hq_gap : γ ≤ Real.sqrt 2 * q 0 - q 1 := by
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ]; nlinarith
  let x₂ : ℕ := ⌊max (q 0) ((x₁ : ℝ) + (q 0 - (x₁ : ℝ)) / δ)⌋₊ + 1
  let y₂ : ℕ := ⌊Real.sqrt 2 * (x₂ : ℝ)⌋₊
  have hx₂_gt : max (q 0) ((x₁ : ℝ) + (q 0 - (x₁ : ℝ)) / δ) < (x₂ : ℝ) := by
    simpa [x₂, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (max (q 0) ((x₁ : ℝ) + (q 0 - (x₁ : ℝ)) / δ))
  have hx₂_gt_q0 : q 0 < (x₂ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hx₂_gt
  have hx₂_gt_gap : (x₁ : ℝ) + (q 0 - (x₁ : ℝ)) / δ < (x₂ : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hx₂_gt
  have hy₂_le := Nat.floor_le (mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg x₂))
  have hy₂_gt : Real.sqrt 2 * (x₂ : ℝ) - 1 < (y₂ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt 2 * (x₂ : ℝ))]
  have hv_mem : ∀ (u v : ℕ), (1 / 2 : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ Real.sqrt 2 * (u : ℝ) →
      (![(u : ℝ), (v : ℝ), 1] : Fin 3 → ℝ) ∈ convexHull ℝ S := fun u v hu hv ↦
    subset_convexHull ℝ S ⟨by
      simp only [mem_ex2P2_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact ⟨by linarith, Nat.cast_nonneg v, hu, rfl⟩,
      by simpa using nat3_mem_intPoints u v 1⟩
  let v₁ : Fin 3 → ℝ := ![(x₁ : ℝ), 0, 1]
  let v₂ : Fin 3 → ℝ := ![(x₁ : ℝ), (y₁ : ℝ), 1]
  let v₃ : Fin 3 → ℝ := ![(x₂ : ℝ), 0, 1]
  let v₄ : Fin 3 → ℝ := ![(x₂ : ℝ), (y₂ : ℝ), 1]
  have hv₁ : v₁ ∈ convexHull ℝ S := by
    simpa [v₁] using hv_mem x₁ 0 (by linarith) (by simp)
  have hv₂ : v₂ ∈ convexHull ℝ S := hv_mem x₁ y₁ (by linarith) (by linarith)
  have hv₃ : v₃ ∈ convexHull ℝ S := by
    simpa [v₃] using hv_mem x₂ 0 (by linarith) (by simp)
  have hv₄ : v₄ ∈ convexHull ℝ S := hv_mem x₂ y₂ (by linarith) hy₂_le
  have hden_pos : 0 < (x₂ : ℝ) - (x₁ : ℝ) := by linarith
  let t : ℝ := (q 0 - (x₁ : ℝ)) / ((x₂ : ℝ) - (x₁ : ℝ))
  have ht_pos : 0 < t := div_pos (by linarith) hden_pos
  have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have ht_lt_δ : t < δ := by
    rw [div_lt_iff₀ hden_pos]
    linarith [(div_lt_iff₀ hδ_pos).mp (show (q 0 - (x₁ : ℝ)) / δ < (x₂ : ℝ) - (x₁ : ℝ) by linarith)]
  let p_bot : Fin 3 → ℝ := (1 - t) • v₁ + t • v₃
  let p_top : Fin 3 → ℝ := (1 - t) • v₂ + t • v₄
  have hp_bot : p_bot ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hv₁ hv₃ (by linarith) ht_pos.le (by ring)
  have hp_top : p_top ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hv₂ hv₄ (by linarith) ht_pos.le (by ring)
  set Y : ℝ := (1 - t) * (y₁ : ℝ) + t * (y₂ : ℝ)
  have hq1_lt_Y : q 1 < Y := by
    have h1 : Real.sqrt 2 * ((x₂ : ℝ) - (x₁ : ℝ)) - 1 < (y₂ : ℝ) - (y₁ : ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 ht_pos
    have h3 : t * ((x₂ : ℝ) - (x₁ : ℝ)) = q 0 - (x₁ : ℝ) := div_mul_cancel₀ _ hden_pos.ne'
    have h4 : Y - (y₁ : ℝ) = t * ((y₂ : ℝ) - (y₁ : ℝ)) := by ring
    have h5 : t * (Real.sqrt 2 * ((x₂ : ℝ) - (x₁ : ℝ)) - 1) =
        Real.sqrt 2 * (q 0 - (x₁ : ℝ)) - t := by
      calc t * (Real.sqrt 2 * ((x₂ : ℝ) - (x₁ : ℝ)) - 1)
          = Real.sqrt 2 * (t * ((x₂ : ℝ) - (x₁ : ℝ))) - t := by ring
        _ = Real.sqrt 2 * (q 0 - (x₁ : ℝ)) - t := by rw [h3]
    linarith
  have hY_pos : 0 < Y := lt_of_le_of_lt hq1_nonneg hq1_lt_Y
  let s : ℝ := q 1 / Y
  have hq_mem : q ∈ convexHull ℝ S := by
    have hq_eq : (1 - s) • p_bot + s • p_top = q := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, p_bot, p_top,
          v₁, v₂, v₃, v₄, Matrix.cons_val_zero]
        have hx_comb : (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ) = q 0 := by
          have : (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ) = (x₁ : ℝ) + t * ((x₂ : ℝ) - (x₁ : ℝ)) := by ring
          rw [this, div_mul_cancel₀ _ hden_pos.ne']; ring
        linarith [show (1 - s) * ((1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ)) +
          s * ((1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ)) = (1 - t) * (x₁ : ℝ) + t * (x₂ : ℝ) by ring]
      · change (1 - s) * ((1 - t) * 0 + t * 0) + s * ((1 - t) * (y₁ : ℝ) + t * (y₂ : ℝ)) = q 1
        simp only [mul_zero, add_zero, zero_add]
        exact div_mul_cancel₀ (q 1) hY_pos.ne'
      · change (1 - s) * ((1 - t) * 1 + t * 1) + s * ((1 - t) * 1 + t * 1) = q 2
        rw [hq2_eq]; ring
    rw [← hq_eq]
    exact (convex_convexHull ℝ S) hp_bot hp_top
      (by linarith [(div_le_one hY_pos).mpr hq1_lt_Y.le])
      (div_nonneg hq1_nonneg hY_pos.le) (by ring)
  have haw_eq : (1 - 1 / k) • a + (1 / k) • q = a + w := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]
    field_simp [hk_pos.ne']; ring
  rw [← haw_eq]
  exact (convex_convexHull ℝ S) ha hq_mem
    (by linarith [(div_le_one hk_pos).mpr hk_gt1.le]) (by positivity) (by ring)

private lemma mem_convexHull_fin4_of_mem {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ S) :
    ∃ (w : Fin 4 → ℝ) (q : Fin 4 → (Fin 3 → ℝ)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, q i ∈ S) ∧ (∑ i, w i • q i = x) := by
  classical
  rcases eq_pos_convex_span_of_mem_convexHull hx with
    ⟨ι, _, z, w₀, hzS, hind, hw₀_pos, hw₀_sum, hw₀_comb⟩
  have hcard : Fintype.card ι ≤ 4 := by
    have h1 := hind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin 3 → ℝ) :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
    omega
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hw₀_sum
  let q₀ : Fin 3 → ℝ := z (Classical.arbitrary ι)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let w : Fin 4 → ℝ := fun j ↦
    if hj : j.1 < Fintype.card ι then w₀ (e.symm ⟨j.1, hj⟩) else 0
  let q : Fin 4 → (Fin 3 → ℝ) := fun j ↦
    if hj : j.1 < Fintype.card ι then z (e.symm ⟨j.1, hj⟩) else q₀
  have hsum_cast : ∀ {M : Type} [AddCommMonoid M] (g : Fin 4 → M) (g₀ : ι → M),
      (∀ j : Fin 4, (¬ j.1 < Fintype.card ι) → g j = 0) →
      (∀ j : Fin 4, (hj : j.1 < Fintype.card ι) → g j = g₀ (e.symm ⟨j.1, hj⟩)) →
      ∑ j : Fin 4, g j = ∑ i : ι, g₀ i := by
    intro M _ g g₀ h0 h1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 ↦ j.1 < Fintype.card ι),
      Finset.sum_eq_zero (fun j hj ↦ h0 j (Finset.mem_filter.mp hj).2), add_zero]
    trans ∑ k : Fin (Fintype.card ι), g₀ (e.symm k)
    · refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, by ext; rfl⟩)
        (fun j hj ↦ h1 j (Finset.mem_filter.mp hj).2)
    · exact Fintype.sum_equiv e.symm (fun k ↦ g₀ (e.symm k)) g₀ (fun _ ↦ rfl)
  refine ⟨w, q, fun j ↦ by dsimp only [w]; split_ifs; exacts [(hw₀_pos _).le, le_rfl],
    ?_, fun j ↦ by dsimp only [q]; split_ifs; exacts [hzS ⟨_, rfl⟩, hzS ⟨_, rfl⟩], ?_⟩
  · rw [← hw₀_sum]
    exact hsum_cast w w₀ (fun j hj ↦ by simp [w, hj]) (fun j hj ↦ by simp [w, hj])
  · rw [← hw₀_comb]
    exact hsum_cast (fun j ↦ w j • q j) (fun i ↦ w₀ i • z i)
      (fun j hj ↦ by simp [w, hj]) (fun j hj ↦ by simp [w, q, hj])

/-- For the upper slice $P^2$, the convex hull $\mathrm{conv}(P^2 \cap \mathbb{Z}^3)$ is already
closed. -/
theorem ex2_closure_convexHull_P2_eq_convexHull :
    closure (convexHull ℝ (ex2P2 ∩ intPoints (Fin 3))) =
      convexHull ℝ (ex2P2 ∩ intPoints (Fin 3)) := by
  classical
  set S : Set (Fin 3 → ℝ) := ex2P2 ∩ intPoints (Fin 3)
  refine Subset.antisymm ?_ subset_closure
  intro p hp
  rcases mem_closure_iff_seq_limit.mp hp with ⟨seq, hseq_mem, hseq_lim⟩
  choose W Q hW0 hWsum hQS hWQ using fun m ↦ mem_convexHull_fin4_of_mem (hseq_mem m)
  have hseq0_lim : Filter.Tendsto (fun m ↦ seq m 0) Filter.atTop (nhds (p 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp hseq_lim
  rcases hseq0_lim.isBoundedUnder_le with ⟨C₀, hC₀⟩
  let C : ℝ := max C₀ 0
  rcases Filter.eventually_atTop.mp (hC₀.mono fun _ hm ↦ le_trans hm (le_max_left _ _)) with
    ⟨M₀, hM₀⟩
  let K : Set ((Fin 4 → ℝ) × (Fin 4 → Fin 3 → ℝ)) :=
    (Set.Icc (0 : Fin 4 → ℝ) (fun _ ↦ 1)) ×ˢ
      (Set.Icc (0 : Fin 4 → Fin 3 → ℝ) (fun _ ↦ ![C, Real.sqrt 2 * C, 1]))
  let Xm : ℕ → (Fin 4 → ℝ) × (Fin 4 → Fin 3 → ℝ) :=
    fun m ↦ (W (m + M₀), fun i ↦ W (m + M₀) i • Q (m + M₀) i)
  have hXm_mem : ∀ m, Xm m ∈ K := by
    intro m
    have hm_le : seq (m + M₀) 0 ≤ C := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
    have hWle1 : ∀ i, W (m + M₀) i ≤ 1 := fun i ↦ by
      have := Finset.single_le_sum (fun j _ ↦ hW0 (m + M₀) j) (Finset.mem_univ i)
      linarith [hWsum (m + M₀)]
    refine ⟨⟨fun i ↦ hW0 (m + M₀) i, hWle1⟩, ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
    · have hqP2 := (hQS (m + M₀) i).1
      have hw := hW0 (m + M₀) i
      fin_cases j
      · change 0 ≤ W (m + M₀) i * Q (m + M₀) i 0
        exact mul_nonneg hw (by linarith [hqP2.2.2.1])
      · change 0 ≤ W (m + M₀) i * Q (m + M₀) i 1
        exact mul_nonneg hw hqP2.2.1
      · change 0 ≤ W (m + M₀) i * Q (m + M₀) i 2; rw [hqP2.2.2.2, mul_one]; exact hw
    · have hqP2 := (hQS (m + M₀) i).1
      have hw := hW0 (m + M₀) i
      have hterm0 : W (m + M₀) i * Q (m + M₀) i 0 ≤ C := by
        refine le_trans ?_ hm_le
        rw [← hWQ (m + M₀)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.single_le_sum (f := fun k ↦ W (m + M₀) k * Q (m + M₀) k 0)
          (fun k _ ↦ mul_nonneg (hW0 (m + M₀) k) (by linarith [(hQS (m + M₀) k).1.2.2.1]))
          (Finset.mem_univ i)
      fin_cases j
      · exact hterm0
      · change W (m + M₀) i * Q (m + M₀) i 1 ≤ Real.sqrt 2 * C
        have h1 : Q (m + M₀) i 1 ≤ Real.sqrt 2 * Q (m + M₀) i 0 := by linarith [hqP2.1]
        nlinarith [mul_le_mul_of_nonneg_left h1 hw, Real.sqrt_nonneg 2]
      · change W (m + M₀) i * Q (m + M₀) i 2 ≤ 1
        rw [hqP2.2.2.2, mul_one]; exact hWle1 i
  rcases (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hXm_mem with
    ⟨⟨w, u⟩, _, φ, hφ_mono, hφ_lim⟩
  have hw_lim : ∀ i, Filter.Tendsto (fun m ↦ W (φ m + M₀) i) Filter.atTop (nhds (w i)) := fun i ↦
    ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.comp hφ_lim
  have hu_lim : ∀ i, Filter.Tendsto (fun m ↦ W (φ m + M₀) i • Q (φ m + M₀) i)
      Filter.atTop (nhds (u i)) := fun i ↦
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ ge_of_tendsto' (hw_lim i) (fun m ↦ hW0 (φ m + M₀) i)
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    have h1 : Filter.Tendsto (fun m ↦ ∑ i : Fin 4, W (φ m + M₀) i) Filter.atTop
        (nhds (∑ i : Fin 4, w i)) := by
      simp only [Fin.sum_univ_four]
      exact (((hw_lim 0).add (hw_lim 1)).add (hw_lim 2)).add (hw_lim 3)
    have h2 : (fun m ↦ ∑ i : Fin 4, W (φ m + M₀) i) = fun _ ↦ (1 : ℝ) :=
      funext fun m ↦ hWsum (φ m + M₀)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hu_sum : ∑ i : Fin 4, u i = p := by
    have h1 : Filter.Tendsto (fun m ↦ ∑ i : Fin 4, W (φ m + M₀) i • Q (φ m + M₀) i)
        Filter.atTop (nhds (∑ i : Fin 4, u i)) := by
      simp only [Fin.sum_univ_four]
      exact (((hu_lim 0).add (hu_lim 1)).add (hu_lim 2)).add (hu_lim 3)
    have h2 : (fun m ↦ ∑ i : Fin 4, W (φ m + M₀) i • Q (φ m + M₀) i) =
        fun m ↦ seq (φ m + M₀) := funext fun m ↦ hWQ (φ m + M₀)
    rw [h2] at h1
    exact tendsto_nhds_unique h1
      (hseq_lim.comp ((Filter.tendsto_add_atTop_nat M₀).comp hφ_mono.tendsto_atTop))
  have hS_closed : IsClosed S := isClosed_ex2P2.inter (isClosed_intPoints 3)
  let I : Finset (Fin 4) := Finset.univ.filter (fun i ↦ 0 < w i)
  have hq_mem : ∀ i ∈ I, (w i)⁻¹ • u i ∈ S := by
    intro i hi
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hlim_q : Filter.Tendsto (fun m ↦ Q (φ m + M₀) i) Filter.atTop (nhds ((w i)⁻¹ • u i)) := by
      refine (((hw_lim i).inv₀ hwi_pos.ne').smul (hu_lim i)).congr' ?_
      filter_upwards [(hw_lim i).eventually (Ioi_mem_nhds hwi_pos)] with m hm
      rw [inv_smul_smul₀ hm.ne']
    exact hS_closed.mem_of_tendsto hlim_q (Filter.Eventually.of_forall fun m ↦ hQS (φ m + M₀) i)
  have hu_P1 : ∀ i ∈ Iᶜ, u i ∈ ex2P1 := by
    intro i hi
    have hwi_zero : w i = 0 := by
      simp [I] at hi
      linarith [hw0 i]
    have hlim0 : Filter.Tendsto (fun m ↦ (W (φ m + M₀) i • Q (φ m + M₀) i) 0)
        Filter.atTop (nhds (u i 0)) := (continuous_apply 0).continuousAt.tendsto.comp (hu_lim i)
    have hlim1 : Filter.Tendsto (fun m ↦ (W (φ m + M₀) i • Q (φ m + M₀) i) 1)
        Filter.atTop (nhds (u i 1)) := (continuous_apply 1).continuousAt.tendsto.comp (hu_lim i)
    have hlim2 : Filter.Tendsto (fun m ↦ (W (φ m + M₀) i • Q (φ m + M₀) i) 2)
        Filter.atTop (nhds (u i 2)) := (continuous_apply 2).continuousAt.tendsto.comp (hu_lim i)
    refine ⟨ge_of_tendsto' ((tendsto_const_nhds.mul hlim0).sub hlim1) fun m ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg (hW0 (φ m + M₀) i) (hQS (φ m + M₀) i).1.1],
      ge_of_tendsto' hlim1 fun m ↦ mul_nonneg (hW0 (φ m + M₀) i) (hQS (φ m + M₀) i).1.2.1, ?_⟩
    have h2_eq : (fun m ↦ (W (φ m + M₀) i • Q (φ m + M₀) i) 2) = fun m ↦ W (φ m + M₀) i := by
      ext m; simp only [Pi.smul_apply, smul_eq_mul, (hQS (φ m + M₀) i).1.2.2.2, mul_one]
    rw [h2_eq] at hlim2
    rw [← hwi_zero]
    exact tendsto_nhds_unique hlim2 (hw_lim i)
  have hI_sum : ∑ i ∈ I, w i = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_
    simp [I] at hi
    linarith [hw0 i]
  let a : Fin 3 → ℝ := ∑ i ∈ I, w i • ((w i)⁻¹ • u i)
  let v : Fin 3 → ℝ := ∑ i ∈ Iᶜ, u i
  have ha_mem : a ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw0 i) hI_sum
      (fun i hi ↦ subset_convexHull ℝ S (hq_mem i hi))
  have ha_eq : a = ∑ i ∈ I, u i :=
    Finset.sum_congr rfl fun i hi ↦ smul_inv_smul₀ (Finset.mem_filter.mp hi).2.ne' _
  have hv_P1 : v ∈ ex2P1 := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [v, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun i hi ↦ (hu_P1 i hi).1
    · simp only [v, Finset.sum_apply]
      exact Finset.sum_nonneg fun i hi ↦ (hu_P1 i hi).2.1
    · simp only [v, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi ↦ (hu_P1 i hi).2.2
  rw [show p = a + v by rw [← hu_sum, ha_eq]; exact (Finset.sum_add_sum_compl I u).symm]
  by_cases hv0 : v = 0
  · simpa [hv0] using ha_mem
  · have hv_x_pos : 0 < v 0 := by
      by_contra hle; push Not at hle
      have hv1 : v 1 = 0 := by nlinarith [hv_P1.1, hv_P1.2.1, Real.sqrt_nonneg 2]
      have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hv0' : v 0 = 0 := by nlinarith [hv_P1.1, hv1]
      apply hv0; ext i; fin_cases i
      · exact hv0'
      · exact hv1
      · exact hv_P1.2.2
    exact ex2_add_ray_mem_convexHull_P2 ha_mem hv_x_pos hv_P1.2.1 (by linarith [hv_P1.1]) hv_P1.2.2

/-- For the upper slice $P^2$, the recession cone of
$\overline{\mathrm{conv}}(P^2 \cap \mathbb{Z}^3)$ equals $P^1$. -/
theorem ex2_recessionCone_P2_eq_P1 :
    (Set.recessionCone ℝ (closure (convexHull ℝ (ex2P2 ∩ intPoints (Fin 3)))) :
      Set (Fin 3 → ℝ)) = ex2P1 := by
  rw [ex2_closure_convexHull_P2_eq_convexHull]
  set S : Set (Fin 3 → ℝ) := ex2P2 ∩ intPoints (Fin 3)
  ext d
  simp only [SetLike.mem_coe, Set.mem_recessionCone]
  constructor
  · intro hd
    let a₀ : Fin 3 → ℝ := ![1, 0, 1]
    have ha₀ : a₀ ∈ convexHull ℝ S := by
      refine subset_convexHull ℝ S ⟨?_, by simpa [a₀] using nat3_mem_intPoints 1 0 1⟩
      simp only [mem_ex2P2_iff, a₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact ⟨by linarith [Real.sqrt_nonneg 2], le_rfl, by norm_num, rfl⟩
    have hstep : ∀ t : ℝ, 0 ≤ t → a₀ + t • d ∈ ex2P2 := fun t ht ↦
      convexHull_min inter_subset_left convex_ex2P2 (hd a₀ ha₀ t ht)
    have h1y : 0 ≤ d 1 := by
      have := (hstep 1 zero_le_one).2.1
      change 0 ≤ 0 + 1 * d 1 at this
      linarith
    have h1z : d 2 = 0 := by
      have := (hstep 1 zero_le_one).2.2.2
      change 1 + 1 * d 2 = 1 at this
      linarith
    refine ⟨?_, h1y, h1z⟩
    by_contra hneg; push Not at hneg
    let t : ℝ := (Real.sqrt 2 + 1) / (-(Real.sqrt 2 * d 0 - d 1))
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    have hgap := (hstep t ht_pos.le).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a₀, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hgap
    have hmul : t * (-(Real.sqrt 2 * d 0 - d 1)) = Real.sqrt 2 + 1 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  · intro hd a ha t ht
    by_cases htd : t • d = 0
    · simpa [htd] using ha
    · have htd_P1 : t • d ∈ ex2P1 := by
        simp only [mem_ex2P1_iff, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hd.1], mul_nonneg ht hd.2.1, by simp [hd.2.2]⟩
      have htd0_pos : 0 < (t • d) 0 := by
        by_contra hle; push Not at hle
        have h1 : (t • d) 1 = 0 := by nlinarith [htd_P1.1, htd_P1.2.1, Real.sqrt_nonneg 2]
        have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have h0 : (t • d) 0 = 0 := by nlinarith [htd_P1.1, h1]
        apply htd; ext i; fin_cases i
        · exact h0
        · exact h1
        · exact htd_P1.2.2
      exact ex2_add_ray_mem_convexHull_P2 ha htd0_pos htd_P1.2.1 (by linarith [htd_P1.1])
        htd_P1.2.2

/-- Disproof of the literal feasible-set equation omitting $y \ge 0$: the point
$(-1, -\sqrt{2}, 0)$ lies in $\{(x, y, z) \mid \sqrt{2} x - y = 0,\, z = 0\}$ but not in
$\overline{\mathrm{conv}}(X) \cap \{-\sqrt{2} x + y \ge 0\}$. -/
theorem ex2_inters_literal_ne :
    closedGeoffrionFeasible ex2A ex2b ex2X ≠
      {p : Fin 3 → ℝ | Real.sqrt 2 * p 0 - p 1 = 0 ∧ p 2 = 0} := by
  intro heq
  let q : Fin 3 → ℝ := ![-1, -Real.sqrt 2, 0]
  have hq_rhs : q ∈ {p : Fin 3 → ℝ | Real.sqrt 2 * p 0 - p 1 = 0 ∧ p 2 = 0} := by
    simp only [mem_ofPred_eq, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ⟨by ring, rfl⟩
  rw [← heq, mem_closedGeoffrionFeasible_iff] at hq_rhs
  have hq_P : q ∈ ex2P := closure_convexHull_ex2X_subset_ex2P hq_rhs.1
  rw [ex2P_eq] at hq_P
  have hneg : 0 ≤ -Real.sqrt 2 := by simpa [q] using hq_P.2.1
  linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]

/-- Exact characterization of the feasible set of the closed convex-hull relaxation for the
two-slice three-dimensional instance, including the nonnegativity condition $y \ge 0$. -/
theorem ex2_closedGeoffrionFeasible_eq :
    closedGeoffrionFeasible ex2A ex2b ex2X =
      {p : Fin 3 → ℝ | Real.sqrt 2 * p 0 - p 1 = 0 ∧ 0 ≤ p 1 ∧ p 2 = 0} := by
  ext p
  simp only [mem_closedGeoffrionFeasible_iff, Pi.le_def, Fin.forall_fin_one, ex2b_zero,
    ex2A_mulVec_zero, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hge⟩
    have hpP : p ∈ ex2P := closure_convexHull_ex2X_subset_ex2P hp
    rw [ex2P_eq] at hpP
    have hline : Real.sqrt 2 * p 0 - p 1 = 0 := by linarith [hpP.1]
    have hz0 : p 2 = 0 := by
      by_contra hne
      have hz_pos : 0 < p 2 := lt_of_le_of_ne hpP.2.2.1 (Ne.symm hne)
      let R : ℝ := max (2 * p 0 / p 2 + 1) 1
      rcases ex2_separating_ineq (le_max_right _ 1) with ⟨η, hη, hineq⟩
      have h1 := hineq p hp
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
      have h2 : η * p 2 ≤ η * (p 0 / R) := by
        have : (η / R) * p 0 = η * (p 0 / R) := by ring
        linarith
      have h4 : p 2 * R ≤ p 0 := (le_div_iff₀ hR_pos).mp (le_of_mul_le_mul_left h2 hη)
      have hx0 : 0 ≤ p 0 := by
        have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith [hpP.2.1]
      have h5 : 2 * p 0 + p 2 ≤ p 2 * R := by
        have := mul_le_mul_of_nonneg_left (le_max_left (2 * p 0 / p 2 + 1) 1) hz_pos.le
        have hmul : p 2 * (2 * p 0 / p 2 + 1) = 2 * p 0 + p 2 := by field_simp [hz_pos.ne']
        linarith
      linarith
    exact ⟨hline, hpP.2.1, hz0⟩
  · rintro ⟨hline, hy0, hz0⟩
    refine ⟨?_, by linarith⟩
    have hp1 : p ∈ closure (convexHull ℝ (ex2P1 ∩ intPoints (Fin 3))) := by
      rw [ex2_closure_convexHull_P1]; exact ⟨by linarith, hy0, hz0⟩
    have hsub : ex2P1 ∩ intPoints (Fin 3) ⊆ ex2X :=
      ex2X_eq_union ▸ inter_subset_inter_left _ subset_union_left
    exact closure_mono (convexHull_mono hsub) hp1

/-- For the two-slice three-dimensional instance, the closed convex-hull relaxation has optimal
value $\bar v^\star = 0$. -/
theorem ex2_closedGeoffrionVal_eq : closedGeoffrionVal ex2A ex2b ex2c ex2X = 0 := by
  rw [closedGeoffrionVal_def, ex2_closedGeoffrionFeasible_eq]
  refine le_antisymm (sInf_le ⟨0, by simp, by simp⟩) (le_sInf ?_)
  rintro _ ⟨p, hp, rfl⟩
  simp [hp.2.2]

/-- The two-slice three-dimensional instance exhibits a strict duality gap $v^L < \bar v^\star$,
showing that Geoffrion's theorem can fail even for the closed convex-hull relaxation. -/
theorem ex2_lagrangianVal_lt_closedGeoffrionVal :
    lagrangianVal ex2A ex2b ex2c ex2X < closedGeoffrionVal ex2A ex2b ex2c ex2X := by
  rw [ex2_lagrangianVal_eq, ex2_closedGeoffrionVal_eq]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

end Example2

end Papers.arxiv_2510_10966
