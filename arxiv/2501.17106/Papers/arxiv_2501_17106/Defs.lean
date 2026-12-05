module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Stencils and Smoothness Indicators

Core one-dimensional definitions and algebraic APIs for greedy stencil selection, weighted
Lagrange extrapolation recurrences, and modified global and local Jiang–Shu smoothness
indicators (`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Sections 4.1–4.6), formalized under
standard Lean axioms.

## Main declarations

- **Greedy stencils and weighted Lagrange recurrence**: `greedyNextIdx`, `greedyStencil`,
  `greedyIndexSeq`, `greedyLeft`, `extrapPoly`, `weightedExtrapRec`, `weightedExtrap`.
- **Smoothness indicators**: `jiangShuInd`, `globalSmoothInd`, `subSmoothInd`, `minSubSmoothInd`,
  `maxSubSmoothInd`, `localSubSmoothInd`, `minLocalSmoothInd`, `avgLocalSmoothInd`,
  `harmLocalSmoothInd`.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`).

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_17106

/-! ### 1. Greedy Stencil Selection and Weighted Lagrange Recurrence -/

section GreedyStencil

/-- Deterministic greedy next node index in `rem`: chooses the smallest index in `rem` minimizing
the distance `|x j - xStar|` (returning `0` when `rem = ∅`). -/
noncomputable def greedyNextIdx (x : ℕ → ℝ) (xStar : ℝ) (rem : Finset ℕ) : ℕ :=
  if h : rem.Nonempty then
    let m : ℝ := rem.inf' h (fun i ↦ |x i - xStar|)
    let cands : Finset ℕ :=
      @Finset.filter ℕ (fun j ↦ |x j - xStar| = m) (Classical.decPred _) rem
    have hc : cands.Nonempty := by
      obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' h (fun i ↦ |x i - xStar|)
      exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hjm.symm⟩⟩
    cands.min' hc
  else 0

theorem greedyNextIdx_def (x : ℕ → ℝ) (xStar : ℝ) (rem : Finset ℕ) :
    greedyNextIdx x xStar rem =
      if h : rem.Nonempty then
        let m : ℝ := rem.inf' h (fun i ↦ |x i - xStar|)
        let cands : Finset ℕ :=
          @Finset.filter ℕ (fun j ↦ |x j - xStar| = m) (Classical.decPred _) rem
        have hc : cands.Nonempty := by
          obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' h (fun i ↦ |x i - xStar|)
          exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hjm.symm⟩⟩
        cands.min' hc
      else 0 := by rfl

@[simp, grind =] theorem greedyNextIdx_empty (x : ℕ → ℝ) (xStar : ℝ) :
    greedyNextIdx x xStar ∅ = 0 := by
  simp [greedyNextIdx_def]

private lemma greedyNextIdx_mem_and_eq {x : ℕ → ℝ} {xStar : ℝ} {rem : Finset ℕ}
    (h : rem.Nonempty) :
    greedyNextIdx x xStar rem ∈ rem ∧
      |x (greedyNextIdx x xStar rem) - xStar| = rem.inf' h (fun i ↦ |x i - xStar|) := by
  classical
  rw [greedyNextIdx_def]
  split_ifs
  have hmin := Finset.min'_mem _ (by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_inf' h (fun i ↦ |x i - xStar|)
    exact ⟨j, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hj, hjm.symm⟩⟩)
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmin

/-- For a nonempty candidate set `rem`, `greedyNextIdx x xStar rem` belongs to `rem`. -/
theorem greedyNextIdx_mem {x : ℕ → ℝ} {xStar : ℝ} {rem : Finset ℕ} (h : rem.Nonempty) :
    greedyNextIdx x xStar rem ∈ rem :=
  (greedyNextIdx_mem_and_eq h).1

/-- For a nonempty candidate set `rem`, `greedyNextIdx x xStar rem` minimizes `|x j - xStar|`
over `j ∈ rem`. -/
theorem greedyNextIdx_dist_le {x : ℕ → ℝ} {xStar : ℝ} {rem : Finset ℕ} (h : rem.Nonempty)
    {j : ℕ} (hj : j ∈ rem) :
    |x (greedyNextIdx x xStar rem) - xStar| ≤ |x j - xStar| := by
  rw [(greedyNextIdx_mem_and_eq h).2]
  exact Finset.inf'_le (fun i ↦ |x i - xStar|) hj

/-- Among distance minimizers in `rem`, `greedyNextIdx x xStar rem` is the smallest index. -/
theorem greedyNextIdx_le_of_eq {x : ℕ → ℝ} {xStar : ℝ} {rem : Finset ℕ} (h : rem.Nonempty)
    {j : ℕ} (hj : j ∈ rem) (heq : |x j - xStar| = |x (greedyNextIdx x xStar rem) - xStar|) :
    greedyNextIdx x xStar rem ≤ j := by
  classical
  have hmin_eq : |x (greedyNextIdx x xStar rem) - xStar| =
      rem.inf' h (fun i ↦ |x i - xStar|) :=
    (greedyNextIdx_mem_and_eq h).2
  rw [greedyNextIdx_def]
  split_ifs
  exact Finset.min'_le _ _ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨hj, heq.trans hmin_eq⟩)

/-- Inductively constructed greedy stencil $J_k \subseteq \{0, \dots, r\}$ around `xStar`. -/
noncomputable def greedyStencil (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) : ℕ → Finset ℕ
  | 0 => {greedyNextIdx x xStar (Finset.Icc 0 r)}
  | k + 1 =>
    let Jk := greedyStencil x r xStar k
    insert (greedyNextIdx x xStar (Finset.Icc 0 r \ Jk)) Jk

@[simp, grind =] theorem greedyStencil_zero (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    greedyStencil x r xStar 0 = {greedyNextIdx x xStar (Finset.Icc 0 r)} := by rfl

@[simp, grind =] theorem greedyStencil_succ (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyStencil x r xStar (k + 1) =
      insert (greedyNextIdx x xStar (Finset.Icc 0 r \ greedyStencil x r xStar k))
        (greedyStencil x r xStar k) := by rfl

/-- Sequence of indices $j_k$ added at step $k$ of the greedy stencil construction. -/
noncomputable def greedyIndexSeq (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) : ℕ → ℕ
  | 0 => greedyNextIdx x xStar (Finset.Icc 0 r)
  | k + 1 => greedyNextIdx x xStar (Finset.Icc 0 r \ greedyStencil x r xStar k)

@[simp, grind =] theorem greedyIndexSeq_zero (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    greedyIndexSeq x r xStar 0 = greedyNextIdx x xStar (Finset.Icc 0 r) := by rfl

@[simp, grind =] theorem greedyIndexSeq_succ (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyIndexSeq x r xStar (k + 1) =
      greedyNextIdx x xStar (Finset.Icc 0 r \ greedyStencil x r xStar k) := by rfl

/-- Step relation `J_{k+1} = insert j_{k+1} J_k`. -/
theorem greedyStencil_succ_eq_insert (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyStencil x r xStar (k + 1) =
      insert (greedyIndexSeq x r xStar (k + 1)) (greedyStencil x r xStar k) := by rfl

/-- Every greedy stencil `greedyStencil x r xStar k` is nonempty. -/
theorem greedyStencil_nonempty (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    (greedyStencil x r xStar k).Nonempty := by
  induction k with
  | zero => simp
  | succ _ _ => rw [greedyStencil_succ]; exact Finset.insert_nonempty _ _

/-- Every greedy stencil `greedyStencil x r xStar k` is a subset of `Finset.Icc 0 r`. -/
theorem greedyStencil_subset_Icc (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyStencil x r xStar k ⊆ Finset.Icc 0 r := by
  induction k with
  | zero =>
      rw [greedyStencil_zero, Finset.singleton_subset_iff]
      exact greedyNextIdx_mem ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le r)⟩
  | succ k ih =>
      rw [greedyStencil_succ, Finset.insert_subset_iff]
      refine ⟨?_, ih⟩
      by_cases hrem : (Finset.Icc 0 r \ greedyStencil x r xStar k).Nonempty
      · exact Finset.sdiff_subset (greedyNextIdx_mem hrem)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hrem, greedyNextIdx_empty]
        exact Finset.left_mem_Icc.mpr (Nat.zero_le r)

/-- Leftmost index $i_k = \min J_k$ of the $k$-th greedy stencil, guarded to `0` if empty. -/
noncomputable def greedyLeft (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) : ℕ :=
  if h : (greedyStencil x r xStar k).Nonempty then
    (greedyStencil x r xStar k).min' h
  else 0

theorem greedyLeft_def (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyLeft x r xStar k =
      if h : (greedyStencil x r xStar k).Nonempty then
        (greedyStencil x r xStar k).min' h
      else 0 := by rfl

/-- Direct minimum characterization of `greedyLeft`. -/
theorem greedyLeft_eq_min' (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyLeft x r xStar k =
      (greedyStencil x r xStar k).min' (greedyStencil_nonempty x r xStar k) := by
  rw [greedyLeft_def]
  split_ifs
  · rfl
  · next h => exact absurd (greedyStencil_nonempty x r xStar k) h

@[simp, grind =] theorem greedyLeft_zero (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    greedyLeft x r xStar 0 = greedyNextIdx x xStar (Finset.Icc 0 r) := by
  rw [greedyLeft_eq_min']; simp

/-- `greedyLeft x r xStar k` belongs to `greedyStencil x r xStar k`. -/
theorem greedyLeft_mem_stencil (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyLeft x r xStar k ∈ greedyStencil x r xStar k := by
  rw [greedyLeft_eq_min']; exact Finset.min'_mem _ _

/-- `greedyLeft x r xStar k ≤ r` for all `k`. -/
theorem greedyLeft_le_r (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    greedyLeft x r xStar k ≤ r :=
  (Finset.mem_Icc.mp
    (greedyStencil_subset_Icc x r xStar k (greedyLeft_mem_stencil x r xStar k))).2

/-- The Lagrange interpolating polynomial on the consecutive nodes $x_i, \dots, x_{i+k}$ with
nodal values $u_i, \dots, u_{i+k}$. -/
noncomputable def extrapPoly (x u : ℕ → ℝ) (i k : ℕ) : ℝ[X] :=
  Lagrange.interpolate (Finset.Icc i (i + k)) x u

theorem extrapPoly_def (x u : ℕ → ℝ) (i k : ℕ) :
    extrapPoly x u i k = Lagrange.interpolate (Finset.Icc i (i + k)) x u := by rfl

@[simp, grind =] theorem extrapPoly_zero (x u : ℕ → ℝ) (i : ℕ) :
    extrapPoly x u i 0 = Polynomial.C (u i) := by
  rw [extrapPoly_def, add_zero, Finset.Icc_self]
  simp [Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor]

/-- `extrapPoly x u i k` has degree at most `k` when `x` is injective on
`Finset.Icc i (i + k)`. -/
theorem extrapPoly_natDegree_le {x u : ℕ → ℝ} {i k : ℕ}
    (hx : Set.InjOn x (Finset.Icc i (i + k))) :
    (extrapPoly x u i k).natDegree ≤ k := by
  rw [extrapPoly_def]
  have hcard : (Finset.Icc i (i + k)).card = k + 1 := by rw [Nat.card_Icc]; omega
  by_cases h0 : Lagrange.interpolate (Finset.Icc i (i + k)) x u = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le k
  · have hdeg := Lagrange.degree_interpolate_lt u hx
    rw [hcard] at hdeg
    exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg)

/-- Nodal interpolation property of `extrapPoly`. -/
theorem eval_extrapPoly_node {x u : ℕ → ℝ} {i k j : ℕ}
    (hx : Set.InjOn x (Finset.Icc i (i + k))) (hj : j ∈ Finset.Icc i (i + k)) :
    (extrapPoly x u i k).eval (x j) = u j :=
  Lagrange.eval_interpolate_at_node u hx hj

/-- Uniqueness of polynomial reproduction: any polynomial `P` of degree at most `k` matches
`extrapPoly` on its nodal values. -/
theorem extrapPoly_eq_of_natDegree_le {x : ℕ → ℝ} {i k : ℕ} {P : ℝ[X]}
    (hx : Set.InjOn x (Finset.Icc i (i + k))) (hP : P.natDegree ≤ k) :
    extrapPoly x (fun j ↦ P.eval (x j)) i k = P := by
  rw [extrapPoly_def]
  refine (Lagrange.eq_interpolate hx ?_).symm
  have hcard : (Finset.Icc i (i + k)).card = k + 1 := by rw [Nat.card_Icc]; omega
  rw [hcard]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))

/-- Constant data yields the constant polynomial `Polynomial.C c` under `extrapPoly`. -/
theorem extrapPoly_const {x u : ℕ → ℝ} {i k : ℕ} {c : ℝ}
    (hx : Set.InjOn x (Finset.Icc i (i + k))) (hu : ∀ j ∈ Finset.Icc i (i + k), u j = c) :
    extrapPoly x u i k = Polynomial.C c := by
  have hcongr : Lagrange.interpolate (Finset.Icc i (i + k)) x u =
      Lagrange.interpolate (Finset.Icc i (i + k)) x (fun j ↦ (Polynomial.C c).eval (x j)) := by
    simp only [Lagrange.interpolate_apply]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hu j hj]
  rw [extrapPoly_def, hcongr, ← extrapPoly_def]
  exact extrapPoly_eq_of_natDegree_le hx (by simp)

/-- Vertical shift equivariance of `extrapPoly`. -/
theorem extrapPoly_add_const {x u : ℕ → ℝ} {i k : ℕ} (c : ℝ)
    (hx : Set.InjOn x (Finset.Icc i (i + k))) :
    extrapPoly x (fun j ↦ u j + c) i k = extrapPoly x u i k + Polynomial.C c := by
  rw [extrapPoly_def]
  have hadd : Lagrange.interpolate (Finset.Icc i (i + k)) x (fun j ↦ u j + c) =
      Lagrange.interpolate (Finset.Icc i (i + k)) x u +
        Lagrange.interpolate (Finset.Icc i (i + k)) x (fun _ ↦ c) := by
    simp [Lagrange.interpolate_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, ← extrapPoly_def, ← extrapPoly_def, extrapPoly_const hx (fun _ _ ↦ rfl)]

/-- Scalar homogeneity of `extrapPoly`. -/
theorem extrapPoly_smul {x u : ℕ → ℝ} {i k : ℕ} (c : ℝ) :
    extrapPoly x (fun j ↦ c * u j) i k = c • extrapPoly x u i k := by
  rw [extrapPoly_def, extrapPoly_def, Lagrange.interpolate_apply, Lagrange.interpolate_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.smul_eq_C_mul, mul_assoc]

/-- Weighted extrapolation recurrence $u_*^{(0)} = p_0$,
$u_*^{(k)} = (1 - \omega_k) u_*^{(k-1)} + \omega_k p_k$. -/
def weightedExtrapRec (p ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => p 0
  | k + 1 => (1 - ω (k + 1)) * weightedExtrapRec p ω k + ω (k + 1) * p (k + 1)

@[simp, grind =] theorem weightedExtrapRec_zero (p ω : ℕ → ℝ) :
    weightedExtrapRec p ω 0 = p 0 := by rfl

@[simp, grind =] theorem weightedExtrapRec_succ (p ω : ℕ → ℝ) (k : ℕ) :
    weightedExtrapRec p ω (k + 1) =
      (1 - ω (k + 1)) * weightedExtrapRec p ω k + ω (k + 1) * p (k + 1) := by rfl

/-- Constant sequences are preserved by `weightedExtrapRec`. -/
theorem weightedExtrapRec_const {p ω : ℕ → ℝ} {k : ℕ} {c : ℝ} (hp : ∀ j ≤ k, p j = c) :
    weightedExtrapRec p ω k = c := by
  induction k with
  | zero => exact hp 0 (le_refl 0)
  | succ k ih =>
      rw [weightedExtrapRec_succ, ih (fun j hj ↦ hp j (Nat.le_succ_of_le hj)), hp (k + 1) le_rfl]
      ring

/-- Shift equivariance of `weightedExtrapRec`. -/
theorem weightedExtrapRec_add_const (p ω : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    weightedExtrapRec (fun j ↦ p j + c) ω k = weightedExtrapRec p ω k + c := by
  induction k with
  | zero => simp
  | succ k ih => rw [weightedExtrapRec_succ, weightedExtrapRec_succ, ih]; ring

/-- Weighted extrapolation output $u_* = u_*^{(r)}$ for stencil nodes `x`, values `u`, order
parameter `r`, evaluation point `xStar`, and weights `ω`. -/
noncomputable def weightedExtrap (x u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (ω : ℕ → ℝ) : ℝ :=
  weightedExtrapRec (fun k ↦ (extrapPoly x u (greedyLeft x r xStar k) k).eval xStar) ω r

theorem weightedExtrap_def (x u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (ω : ℕ → ℝ) :
    weightedExtrap x u r xStar ω =
      weightedExtrapRec (fun k ↦ (extrapPoly x u (greedyLeft x r xStar k) k).eval xStar) ω r :=
  by rfl

@[simp, grind =] theorem weightedExtrap_zero (x u : ℕ → ℝ) (xStar : ℝ) (ω : ℕ → ℝ) :
    weightedExtrap x u 0 xStar ω = u 0 := by
  rw [weightedExtrap_def, weightedExtrapRec_zero, extrapPoly_zero, Polynomial.eval_C]
  rw [Nat.le_zero.mp (greedyLeft_le_r x 0 xStar 0)]

end GreedyStencil

/-! ### 2. Modified Jiang–Shu Smoothness Indicators -/

section SmoothnessIndicators

/-- Modified Jiang–Shu smoothness indicator of order `m` on interval `[a, b]` with mesh scale
`h` and scaling factor `1 / r`:
$\frac{1}{r} \sum_{\ell=1}^m \int_a^b h^{2\ell - 1} (p^{(\ell)}(t))^2\, dt$. -/
noncomputable def jiangShuInd (r : ℕ) (a b h : ℝ) (p : ℝ[X]) (m : ℕ) : ℝ :=
  (1 / (r : ℝ)) *
    ∑ ℓ ∈ Finset.Icc 1 m,
      ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2

theorem jiangShuInd_def (r : ℕ) (a b h : ℝ) (p : ℝ[X]) (m : ℕ) :
    jiangShuInd r a b h p m =
      (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 m,
        ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2 := by rfl

@[simp, grind =] theorem jiangShuInd_zero_deg (r : ℕ) (a b h : ℝ) (p : ℝ[X]) :
    jiangShuInd r a b h p 0 = 0 := by
  simp [jiangShuInd_def]

@[simp, grind =] theorem jiangShuInd_zero_grid (a b h : ℝ) (p : ℝ[X]) (m : ℕ) :
    jiangShuInd 0 a b h p m = 0 := by
  simp [jiangShuInd_def]

@[simp, grind =] theorem jiangShuInd_const (r : ℕ) (a b h c : ℝ) (m : ℕ) :
    jiangShuInd r a b h (Polynomial.C c) m = 0 := by
  rw [jiangShuInd_def]
  have hsum : ∑ ℓ ∈ Finset.Icc 1 m,
      ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (Polynomial.C c)).eval t) ^ 2 =
      0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hℓ).1)
    simp [Function.iterate_succ_apply]
  rw [hsum, mul_zero]

@[simp, grind =] theorem jiangShuInd_add_const (r : ℕ) (a b h c : ℝ) (p : ℝ[X]) (m : ℕ) :
    jiangShuInd r a b h (p + Polynomial.C c) m = jiangShuInd r a b h p m := by
  rw [jiangShuInd_def, jiangShuInd_def]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hℓ).1)
  simp [Function.iterate_succ_apply]

/-- Nonnegativity of `jiangShuInd` when `0 ≤ h` and `a ≤ b`. -/
theorem jiangShuInd_nonneg (r : ℕ) {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) (p : ℝ[X]) (m : ℕ) :
    0 ≤ jiangShuInd r a b h p m := by
  rw [jiangShuInd_def]
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg r)) ?_
  exact Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg hab fun _ _ ↦ mul_nonneg (pow_nonneg hh _) (sq_nonneg _)

/-- Quadratic scaling of `jiangShuInd` under scalar multiplication of the polynomial. -/
theorem jiangShuInd_smul (r : ℕ) (a b h c : ℝ) (p : ℝ[X]) (m : ℕ) :
    jiangShuInd r a b h (c • p) m = c ^ 2 * jiangShuInd r a b h p m := by
  have hder : ∀ ℓ : ℕ, Polynomial.derivative^[ℓ] (c • p) = c • Polynomial.derivative^[ℓ] p := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
          Function.iterate_succ_apply']
  rw [jiangShuInd_def, jiangShuInd_def]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 m,
      ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (c • p)).eval t) ^ 2 =
        c ^ 2 * ∫ t in a..b, h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2 := by
    intro ℓ _
    simp_rw [hder ℓ, Polynomial.eval_smul, smul_eq_mul]
    have hfun : (fun t ↦ h ^ (2 * ℓ - 1) * (c * (Polynomial.derivative^[ℓ] p).eval t) ^ 2) =
        fun t ↦ c ^ 2 * (h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2) := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring

/-- Global smoothness indicator $I_k$ for the greedy stencil $J_k$ on $[x_0, x_r]$ with
step $h = x_1 - x_0$. -/
noncomputable def globalSmoothInd (x u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) : ℝ :=
  jiangShuInd r (x 0) (x r) (x 1 - x 0) (extrapPoly x u (greedyLeft x r xStar k) k) k

theorem globalSmoothInd_def (x u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    globalSmoothInd x u r xStar k =
      jiangShuInd r (x 0) (x r) (x 1 - x 0)
        (extrapPoly x u (greedyLeft x r xStar k) k) k := by rfl

@[simp, grind =] theorem globalSmoothInd_zero (x u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    globalSmoothInd x u r xStar 0 = 0 := by
  simp [globalSmoothInd_def]

@[simp, grind =] theorem globalSmoothInd_zero_grid (x u : ℕ → ℝ) (xStar : ℝ) (k : ℕ) :
    globalSmoothInd x u 0 xStar k = 0 := by
  simp [globalSmoothInd_def]

/-- Nonnegativity of `globalSmoothInd` when `x 0 ≤ x r` and `x 0 ≤ x 1`. -/
theorem globalSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ)
    (hxr : x 0 ≤ x r) (hx1 : x 0 ≤ x 1) :
    0 ≤ globalSmoothInd x u r xStar k :=
  jiangShuInd_nonneg r hxr (sub_nonneg.mpr hx1) _ k

/-- Substencil smoothness indicator of order `r0` on $[x_0, x_r]$ associated to the polynomial
$q_{k,j}$ interpolating $(x_{j+i}, u_{j+i})_{i=0}^k$. -/
noncomputable def subSmoothInd (x u : ℕ → ℝ) (r r0 k j : ℕ) : ℝ :=
  jiangShuInd r (x 0) (x r) (x 1 - x 0) (extrapPoly x u j k) r0

theorem subSmoothInd_def (x u : ℕ → ℝ) (r r0 k j : ℕ) :
    subSmoothInd x u r r0 k j =
      jiangShuInd r (x 0) (x r) (x 1 - x 0) (extrapPoly x u j k) r0 := by rfl

@[simp, grind =] theorem subSmoothInd_zero_order (x u : ℕ → ℝ) (r k j : ℕ) :
    subSmoothInd x u r 0 k j = 0 := by
  simp [subSmoothInd_def]

@[simp, grind =] theorem subSmoothInd_zero_grid (x u : ℕ → ℝ) (r0 k j : ℕ) :
    subSmoothInd x u 0 r0 k j = 0 := by
  simp [subSmoothInd_def]

/-- Nonnegativity of `subSmoothInd` when `x 0 ≤ x r` and `x 0 ≤ x 1`. -/
theorem subSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 k j : ℕ)
    (hxr : x 0 ≤ x r) (hx1 : x 0 ≤ x 1) :
    0 ≤ subSmoothInd x u r r0 k j :=
  jiangShuInd_nonneg r hxr (sub_nonneg.mpr hx1) _ r0

/-- Minimum substencil smoothness indicator $IS_k = \min_{0 \le j \le r - k} \dots$ over
$k \le r$, safely returning `0` when $r < k$. -/
noncomputable def minSubSmoothInd (x u : ℕ → ℝ) (r r0 k : ℕ) : ℝ :=
  if _hkr : k ≤ r then
    (Finset.Icc 0 (r - k)).inf' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      (fun j ↦ subSmoothInd x u r r0 k j)
  else 0

theorem minSubSmoothInd_def (x u : ℕ → ℝ) (r r0 k : ℕ) :
    minSubSmoothInd x u r r0 k =
      if _hkr : k ≤ r then
        (Finset.Icc 0 (r - k)).inf' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
          (fun j ↦ subSmoothInd x u r r0 k j)
      else 0 := by rfl

@[simp, grind =] theorem minSubSmoothInd_zero_order (x u : ℕ → ℝ) (r k : ℕ) :
    minSubSmoothInd x u r 0 k = 0 := by
  rw [minSubSmoothInd_def]
  split_ifs with hkr
  · refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ by simp)
    exact (Finset.inf'_le _ (Finset.left_mem_Icc.mpr (Nat.zero_le _))).trans (by simp)
  · rfl

/-- When `r < k`, `minSubSmoothInd` returns `0`. -/
theorem minSubSmoothInd_eq_zero_of_lt {x u : ℕ → ℝ} {r r0 k : ℕ} (h : r < k) :
    minSubSmoothInd x u r r0 k = 0 := by
  rw [minSubSmoothInd_def]; split_ifs with hkr
  · exact absurd hkr (not_le.mpr h)
  · rfl

/-- Upper bound `minSubSmoothInd ≤ subSmoothInd` for each admissible `j ≤ r - k`. -/
theorem minSubSmoothInd_le (x u : ℕ → ℝ) {r r0 k j : ℕ} (hkr : k ≤ r) (hj : j ≤ r - k) :
    minSubSmoothInd x u r r0 k ≤ subSmoothInd x u r r0 k j := by
  rw [minSubSmoothInd_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)

/-- Lower bound characterization for `minSubSmoothInd` when `k ≤ r`. -/
theorem le_minSubSmoothInd {x u : ℕ → ℝ} {r r0 k : ℕ} {c : ℝ} (hkr : k ≤ r)
    (hc : ∀ j ≤ r - k, c ≤ subSmoothInd x u r r0 k j) :
    c ≤ minSubSmoothInd x u r r0 k := by
  rw [minSubSmoothInd_def]; split_ifs
  exact Finset.le_inf' _ _ fun j hj ↦ hc j (Finset.mem_Icc.mp hj).2

/-- Nonnegativity of `minSubSmoothInd` when `x 0 ≤ x r` and `x 0 ≤ x 1`. -/
theorem minSubSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 k : ℕ)
    (hxr : x 0 ≤ x r) (hx1 : x 0 ≤ x 1) :
    0 ≤ minSubSmoothInd x u r r0 k := by
  by_cases hkr : k ≤ r
  · exact le_minSubSmoothInd hkr fun j _ ↦ subSmoothInd_nonneg u r r0 k j hxr hx1
  · rw [minSubSmoothInd_eq_zero_of_lt (not_le.mp hkr)]

/-- Maximum substencil smoothness indicator $IM_k = \max_{0 \le j \le r - k} \dots$ over
$k \le r$, safely returning `0` when $r < k$. -/
noncomputable def maxSubSmoothInd (x u : ℕ → ℝ) (r r0 k : ℕ) : ℝ :=
  if _hkr : k ≤ r then
    (Finset.Icc 0 (r - k)).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      (fun j ↦ subSmoothInd x u r r0 k j)
  else 0

theorem maxSubSmoothInd_def (x u : ℕ → ℝ) (r r0 k : ℕ) :
    maxSubSmoothInd x u r r0 k =
      if _hkr : k ≤ r then
        (Finset.Icc 0 (r - k)).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
          (fun j ↦ subSmoothInd x u r r0 k j)
      else 0 := by rfl

@[simp, grind =] theorem maxSubSmoothInd_zero_order (x u : ℕ → ℝ) (r k : ℕ) :
    maxSubSmoothInd x u r 0 k = 0 := by
  rw [maxSubSmoothInd_def]
  split_ifs with hkr
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by simp) ?_
    have h0 : (0 : ℝ) ≤ subSmoothInd x u r 0 k 0 := by simp
    exact h0.trans (Finset.le_sup' (fun j ↦ subSmoothInd x u r 0 k j)
      (Finset.left_mem_Icc.mpr (Nat.zero_le _)))
  · rfl

/-- When `r < k`, `maxSubSmoothInd` returns `0`. -/
theorem maxSubSmoothInd_eq_zero_of_lt {x u : ℕ → ℝ} {r r0 k : ℕ} (h : r < k) :
    maxSubSmoothInd x u r r0 k = 0 := by
  rw [maxSubSmoothInd_def]; split_ifs with hkr
  · exact absurd hkr (not_le.mpr h)
  · rfl

/-- Lower bound `subSmoothInd ≤ maxSubSmoothInd` for each admissible `j ≤ r - k`. -/
theorem le_maxSubSmoothInd (x u : ℕ → ℝ) {r r0 k j : ℕ} (hkr : k ≤ r) (hj : j ≤ r - k) :
    subSmoothInd x u r r0 k j ≤ maxSubSmoothInd x u r r0 k := by
  rw [maxSubSmoothInd_def]; split_ifs
  exact Finset.le_sup' (fun t ↦ subSmoothInd x u r r0 k t)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)

/-- Ordering `minSubSmoothInd ≤ maxSubSmoothInd`. -/
theorem minSubSmoothInd_le_maxSubSmoothInd (x u : ℕ → ℝ) (r r0 k : ℕ) :
    minSubSmoothInd x u r r0 k ≤ maxSubSmoothInd x u r r0 k := by
  by_cases hkr : k ≤ r
  · exact (minSubSmoothInd_le x u hkr (Nat.zero_le _)).trans
      (le_maxSubSmoothInd x u hkr (Nat.zero_le _))
  · rw [minSubSmoothInd_eq_zero_of_lt (not_le.mp hkr),
      maxSubSmoothInd_eq_zero_of_lt (not_le.mp hkr)]

/-- Local substencil smoothness indicator $I_{r_0, j}$ of order `r0` integrated over the
local interval $[x_j, x_{j + r_0}]$ with normalization `1 / r0`. -/
noncomputable def localSubSmoothInd (x u : ℕ → ℝ) (r0 j : ℕ) : ℝ :=
  jiangShuInd r0 (x j) (x (j + r0)) (x 1 - x 0) (extrapPoly x u j r0) r0

theorem localSubSmoothInd_def (x u : ℕ → ℝ) (r0 j : ℕ) :
    localSubSmoothInd x u r0 j =
      jiangShuInd r0 (x j) (x (j + r0)) (x 1 - x 0) (extrapPoly x u j r0) r0 := by rfl

@[simp, grind =] theorem localSubSmoothInd_zero (x u : ℕ → ℝ) (j : ℕ) :
    localSubSmoothInd x u 0 j = 0 := by
  simp [localSubSmoothInd_def]

/-- Nonnegativity of `localSubSmoothInd` when `x j ≤ x (j + r0)` and `x 0 ≤ x 1`. -/
theorem localSubSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r0 j : ℕ)
    (hxj : x j ≤ x (j + r0)) (hx1 : x 0 ≤ x 1) :
    0 ≤ localSubSmoothInd x u r0 j :=
  jiangShuInd_nonneg r0 hxj (sub_nonneg.mpr hx1) _ r0

/-- Minimum local substencil smoothness indicator $IS_{r_0}^{\mathrm{loc}} =
\min_{0 \le j \le r - r_0} I_{r_0, j}$ for $r_0 \le r$, returning `0` when $r < r_0$. -/
noncomputable def minLocalSmoothInd (x u : ℕ → ℝ) (r r0 : ℕ) : ℝ :=
  if _hr : r0 ≤ r then
    (Finset.Icc 0 (r - r0)).inf' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
      (fun j ↦ localSubSmoothInd x u r0 j)
  else 0

theorem minLocalSmoothInd_def (x u : ℕ → ℝ) (r r0 : ℕ) :
    minLocalSmoothInd x u r r0 =
      if _hr : r0 ≤ r then
        (Finset.Icc 0 (r - r0)).inf' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
          (fun j ↦ localSubSmoothInd x u r0 j)
      else 0 := by rfl

/-- Upper bound `minLocalSmoothInd ≤ localSubSmoothInd` for each `j ≤ r - r0`. -/
theorem minLocalSmoothInd_le (x u : ℕ → ℝ) {r r0 j : ℕ} (hr : r0 ≤ r) (hj : j ≤ r - r0) :
    minLocalSmoothInd x u r r0 ≤ localSubSmoothInd x u r0 j := by
  rw [minLocalSmoothInd_def]; split_ifs
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)

/-- Nonnegativity of `minLocalSmoothInd` when `x` is monotone. -/
theorem minLocalSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 : ℕ) (hx : Monotone x) :
    0 ≤ minLocalSmoothInd x u r r0 := by
  rw [minLocalSmoothInd_def]
  split_ifs with hr
  · exact Finset.le_inf' _ _ fun j _ ↦
      localSubSmoothInd_nonneg u r0 j (hx (Nat.le_add_right j r0)) (hx (Nat.zero_le 1))
  · exact le_rfl

/-- Average local smoothness indicator $I_r^* = \frac{1}{r - r_0 + 1} \sum_{j=0}^{r - r_0}
I_{r_0, j}$ for $r_0 \le r$, safely returning `0` when $r < r_0$. -/
noncomputable def avgLocalSmoothInd (x u : ℕ → ℝ) (r r0 : ℕ) : ℝ :=
  if _hr : r0 ≤ r then
    (1 / ((r - r0 + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 0 (r - r0), localSubSmoothInd x u r0 j
  else 0

theorem avgLocalSmoothInd_def (x u : ℕ → ℝ) (r r0 : ℕ) :
    avgLocalSmoothInd x u r r0 =
      if _hr : r0 ≤ r then
        (1 / ((r - r0 + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 0 (r - r0), localSubSmoothInd x u r0 j
      else 0 := by rfl

@[simp, grind =] theorem avgLocalSmoothInd_zero_r0 (x u : ℕ → ℝ) (r : ℕ) :
    avgLocalSmoothInd x u r 0 = 0 := by
  rw [avgLocalSmoothInd_def]; split_ifs <;> simp

/-- `minLocalSmoothInd` never exceeds `avgLocalSmoothInd`. -/
theorem minLocalSmoothInd_le_avgLocalSmoothInd (x u : ℕ → ℝ) (r r0 : ℕ) :
    minLocalSmoothInd x u r r0 ≤ avgLocalSmoothInd x u r r0 := by
  by_cases hr : r0 ≤ r
  · rw [avgLocalSmoothInd_def]
    split_ifs
    have hsum : ∑ _ ∈ Finset.Icc 0 (r - r0), minLocalSmoothInd x u r r0 ≤
        ∑ j ∈ Finset.Icc 0 (r - r0), localSubSmoothInd x u r0 j :=
      Finset.sum_le_sum fun j hj ↦ minLocalSmoothInd_le x u hr (Finset.mem_Icc.mp hj).2
    have hN : (0 : ℝ) < ((r - r0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul] at hsum
    exact (le_div_iff₀' hN).mpr hsum |>.trans_eq (by ring)
  · rw [minLocalSmoothInd_def, avgLocalSmoothInd_def]; split_ifs; rfl

/-- Nonnegativity of `avgLocalSmoothInd` when `x` is monotone. -/
theorem avgLocalSmoothInd_nonneg {x : ℕ → ℝ} (u : ℕ → ℝ) (r r0 : ℕ) (hx : Monotone x) :
    0 ≤ avgLocalSmoothInd x u r r0 :=
  (minLocalSmoothInd_nonneg u r r0 hx).trans (minLocalSmoothInd_le_avgLocalSmoothInd x u r r0)

/-- Harmonic-mean local smoothness indicator $IS_{r_0}^*(m)$ of the $m$-th powers
$(I_{r_0, j} + \varepsilon)^m$ for $r_0 \le r$, guarded to `0` when $r < r_0$ or any term is
nonpositive. -/
noncomputable def harmLocalSmoothInd (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) : ℝ :=
  if _hr : r0 ≤ r then
    if _hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m then
      1 / ((1 / ((r - r0 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m)
    else 0
  else 0

theorem harmLocalSmoothInd_def (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) :
    harmLocalSmoothInd x u r r0 m ε =
      if _hr : r0 ≤ r then
        if _hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m then
          1 / ((1 / ((r - r0 + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m)
        else 0
      else 0 := by rfl

/-- Explicit formula for `harmLocalSmoothInd` when `r0 ≤ r` and all terms are positive. -/
theorem harmLocalSmoothInd_eq_of_pos {x u : ℕ → ℝ} {r r0 m : ℕ} {ε : ℝ} (hr : r0 ≤ r)
    (hpos : ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m) :
    harmLocalSmoothInd x u r r0 m ε =
      1 / ((1 / ((r - r0 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 0 (r - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m) := by
  rw [harmLocalSmoothInd_def]; split_ifs; rfl

/-- `harmLocalSmoothInd` returns `0` when some term `(localSubSmoothInd x u r0 j + ε) ^ m` is
nonpositive. -/
theorem harmLocalSmoothInd_eq_zero_of_not_pos {x u : ℕ → ℝ} {r r0 m : ℕ} {ε : ℝ}
    (hnot : ¬ ∀ j ∈ Finset.Icc 0 (r - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m) :
    harmLocalSmoothInd x u r r0 m ε = 0 := by
  rw [harmLocalSmoothInd_def]; split_ifs <;> rfl

/-- Nonnegativity of `harmLocalSmoothInd`. -/
theorem harmLocalSmoothInd_nonneg (x u : ℕ → ℝ) (r r0 m : ℕ) (ε : ℝ) :
    0 ≤ harmLocalSmoothInd x u r r0 m ε := by
  rw [harmLocalSmoothInd_def]
  split_ifs with hr hpos
  · refine div_nonneg zero_le_one (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) ?_)
    exact Finset.sum_nonneg fun j hj ↦ div_nonneg zero_le_one (hpos j hj).le
  · exact le_rfl
  · exact le_rfl

end SmoothnessIndicators

end Papers.arxiv_2501_17106
