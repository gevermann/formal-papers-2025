module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.BatchChannelCircuit
public import Papers.arxiv_2509_15691.RationalCurves
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Analysis.Polynomial.Bernstein
import Papers.arxiv_2509_15691.PolynomialSurfaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Fast FFT-Based Subdivision of Rectangular Rational Bézier Surfaces

Formalization under standard Lean axioms of the rational surface subdivision results in
Section 5.3 of `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), extending the
scaled FFT subdivision method to `O(d (m + 1) n log n)` left subdivision of bidegree-`(n, m)`
rectangular rational Bézier patches in $\mathbb{E}^d$.

## Main declarations

- `Papers.arxiv_2509_15691.rationalBezierSurfaceDenominator`,
  `Papers.arxiv_2509_15691.rationalBezierSurfaceDenominator_def`,
  `Papers.arxiv_2509_15691.rationalBezierSurfaceDenominator_pos`
- `Papers.arxiv_2509_15691.rationalBezierSurface`,
  `Papers.arxiv_2509_15691.rationalBezierSurface_def`,
  `Papers.arxiv_2509_15691.rationalBezierSurface_apply`,
  `Papers.arxiv_2509_15691.rationalBezierSurface_coord`,
  `Papers.arxiv_2509_15691.continuousOn_rationalBezierSurface`
- `Papers.arxiv_2509_15691.rationalSurfaceLeftWeights`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftWeights_def`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftWeights_apply`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftWeights_pos`
- `Papers.arxiv_2509_15691.rationalSurfaceLeftControlPoints`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftControlPoints_def`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftControlPoints_apply`,
  `Papers.arxiv_2509_15691.rationalSurfaceLeftControlPoints_coord`
- `Papers.arxiv_2509_15691.rationalLeftSubdivisionSurface_eq`,
  `Papers.arxiv_2509_15691.image_rationalLeftSubdivisionSurface_Icc`,
  `Papers.arxiv_2509_15691.fastRationalSurfaceSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.fastRationalSurfaceSubdivisionCircuit_eval`,
  `Papers.arxiv_2509_15691.fastRationalSurfaceSubdivisionCircuit_size_bound_all`,
  `Papers.arxiv_2509_15691.fastRationalSurfaceSubdivisionCircuit_size_bound`, and
  `Papers.arxiv_2509_15691.fastRationalSurfaceSubdivisionCircuit_isBigO`.

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 5.3, Remark 5.1:
  `rationalBezierSurfaceDenominator`, `rationalBezierSurface`, `rationalSurfaceLeftWeights`,
  `rationalSurfaceLeftControlPoints`, `rationalLeftSubdivisionSurface_eq`,
  `image_rationalLeftSubdivisionSurface_Icc`, and `fastRationalSurfaceSubdivisionCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Helper Lemmas -/

private theorem continuous_finset_sum_app {ι α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem pos_sum_of_nonneg_sum_one_app {m : ℕ} {u w : Fin (m + 1) → ℝ}
    (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin (m + 1), u i = 1)
    (hw : ∀ i, 0 < w i) :
    0 < ∑ i : Fin (m + 1), w i * u i := by
  by_contra! hle
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), w i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu_nonneg i)).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu_nonneg i)))
  have hu0 : ∀ i : Fin (m + 1), u i = 0 := fun i ↦
    (mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hw i).ne'
  simp [hu0] at hu_sum

/-! ### Rectangular Rational Bézier Surfaces -/

/-- Scalar weight denominator $\sum_{i = 0}^{n} \sum_{j = 0}^{m} \omega_{ij} B_i^n(t) B_j^m(u)$
of a rectangular rational Bézier surface of bidegree `(n, m)`. -/
@[expose]
noncomputable def rationalBezierSurfaceDenominator (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ) (t u : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u

/-- Function-level definitional unfolding of `rationalBezierSurfaceDenominator`. -/
theorem rationalBezierSurfaceDenominator_def (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ) :
    rationalBezierSurfaceDenominator n m w = fun t u ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u :=
  rfl

/-- Strict positivity of `rationalBezierSurfaceDenominator n m w t u` on `[0, 1] × [0, 1]` when all
weights `w i j` are strictly positive. -/
theorem rationalBezierSurfaceDenominator_pos (n m : ℕ)
    {w : Fin (n + 1) → Fin (m + 1) → ℝ} (hw : ∀ i j, 0 < w i j)
    {t u : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < rationalBezierSurfaceDenominator n m w t u := by
  rw [rationalBezierSurfaceDenominator]
  have hcol : ∀ i : Fin (n + 1), 0 < ∑ j : Fin (m + 1), w i j * bernsteinBasis m j.val u :=
    fun i ↦ pos_sum_of_nonneg_sum_one_app
      (fun j ↦ bernsteinBasis_nonneg hu.1 hu.2) (sum_bernsteinBasis m u) (hw i)
  have hrow :
      (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u) =
        ∑ i : Fin (n + 1),
          (∑ j : Fin (m + 1), w i j * bernsteinBasis m j.val u) * bernsteinBasis n i.val t := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrow]
  exact pos_sum_of_nonneg_sum_one_app
    (fun i ↦ bernsteinBasis_nonneg ht.1 ht.2) (sum_bernsteinBasis n t) hcol

/-- A rectangular rational Bézier surface $\mathbf{R}_{nm}(t, u)$ of bidegree `(n, m)` in
`EuclideanSpace ℝ (Fin d)` determined by weights `w` and control net `W`. -/
@[expose]
noncomputable def rationalBezierSurface {d : ℕ} (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (rationalBezierSurfaceDenominator n m w t u)⁻¹ •
    ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j

/-- Function-level definitional unfolding of `rationalBezierSurface`. -/
theorem rationalBezierSurface_def {d : ℕ} (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalBezierSurface n m w W = fun t u ↦
      (rationalBezierSurfaceDenominator n m w t u)⁻¹ •
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          (w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j :=
  rfl

/-- Pointwise definitional unfolding of `rationalBezierSurface n m w W t u`. -/
theorem rationalBezierSurface_apply {d : ℕ} (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    rationalBezierSurface n m w W t u =
      (rationalBezierSurfaceDenominator n m w t u)⁻¹ •
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          (w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j :=
  rfl

/-- Coordinatewise expansion of `rationalBezierSurface n m w W t u` in `EuclideanSpace ℝ (Fin d)`.
-/
theorem rationalBezierSurface_coord {d : ℕ} (n m : ℕ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) (r : Fin d) :
    (rationalBezierSurface n m w W t u) r =
      (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        w i j * bernsteinBasis n i.val t * bernsteinBasis m j.val u * W i j r) /
        rationalBezierSurfaceDenominator n m w t u := by
  rw [rationalBezierSurface_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, mul_assoc]
  rw [div_eq_inv_mul]

/-- Continuity of `rationalBezierSurface n m w W` on `[0, 1] × [0, 1]` when all `w i j > 0`. -/
theorem continuousOn_rationalBezierSurface {d : ℕ} (n m : ℕ)
    {w : Fin (n + 1) → Fin (m + 1) → ℝ} (hw : ∀ i j, 0 < w i j)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rationalBezierSurface n m w W p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  simp_rw [rationalBezierSurface_apply]
  have hden : Continuous (fun p : ℝ × ℝ ↦ rationalBezierSurfaceDenominator n m w p.1 p.2) := by
    simp_rw [rationalBezierSurfaceDenominator, bernsteinBasis_def]
    refine continuous_finset_sum_app Finset.univ _ fun i _ ↦
      continuous_finset_sum_app Finset.univ _ fun j _ ↦ ?_
    exact (continuous_const.mul
      ((bernsteinPolynomial ℝ n i.val).continuous.comp continuous_fst)).mul
      ((bernsteinPolynomial ℝ m j.val).continuous.comp continuous_snd)
  have hnum : Continuous (fun p : ℝ × ℝ ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (w i j * bernsteinBasis n i.val p.1 * bernsteinBasis m j.val p.2) • W i j) := by
    simp_rw [bernsteinBasis_def]
    refine continuous_finset_sum_app Finset.univ _ fun i _ ↦
      continuous_finset_sum_app Finset.univ _ fun j _ ↦ ?_
    exact ((continuous_const.mul
      ((bernsteinPolynomial ℝ n i.val).continuous.comp continuous_fst)).mul
      ((bernsteinPolynomial ℝ m j.val).continuous.comp continuous_snd)).smul continuous_const
  exact (hden.continuousOn.inv₀ fun p hp ↦
    (rationalBezierSurfaceDenominator_pos n m hw
      (Set.mem_prod.mp hp).1 (Set.mem_prod.mp hp).2).ne').smul hnum.continuousOn

/-- Left subdivision weights $\nu_{ij}(c) = \sum_{k = 0}^{i} \omega_{kj} B_k^i(c)$ for a
rectangular rational Bézier surface subdivided at $t = c$. -/
@[expose]
noncomputable def rationalSurfaceLeftWeights (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ) :
    Fin (n + 1) → Fin (m + 1) → ℝ :=
  fun i j ↦ rationalLeftWeights n c (fun k ↦ w k j) i

/-- Function-level definitional unfolding of `rationalSurfaceLeftWeights`. -/
theorem rationalSurfaceLeftWeights_def (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ) :
    rationalSurfaceLeftWeights n m c w =
      fun i j ↦ rationalLeftWeights n c (fun k ↦ w k j) i :=
  rfl

/-- Pointwise definitional unfolding of `rationalSurfaceLeftWeights n m c w i j`. -/
theorem rationalSurfaceLeftWeights_apply (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    rationalSurfaceLeftWeights n m c w i j = ∑ k : Fin (i.val + 1),
      w ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
        (Nat.lt_succ_iff.mp i.isLt))⟩ j * bernsteinBasis i.val k.val c :=
  rfl

/-- Strict positivity of `rationalSurfaceLeftWeights n m c w i j` for `c ∈ [0, 1]` when all
`w k j > 0`. -/
theorem rationalSurfaceLeftWeights_pos (n m : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    {w : Fin (n + 1) → Fin (m + 1) → ℝ} (hw : ∀ k j, 0 < w k j)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    0 < rationalSurfaceLeftWeights n m c w i j :=
  rationalLeftWeights_pos n hc (fun k ↦ hw k j) i

/-- Left subdivision control net
$\mathbf{V}_{ij}(c) = \frac{1}{\nu_{ij}(c)} \sum_{k = 0}^{i} \omega_{kj} B_k^i(c)\, \mathbf{W}_{kj}$
of a rectangular rational Bézier surface subdivided at $t = c$. -/
@[expose]
noncomputable def rationalSurfaceLeftControlPoints {d : ℕ} (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i j ↦ rationalLeftControlPoints n c (fun k ↦ w k j) (fun k ↦ W k j) i

/-- Function-level definitional unfolding of `rationalSurfaceLeftControlPoints`. -/
theorem rationalSurfaceLeftControlPoints_def {d : ℕ} (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    rationalSurfaceLeftControlPoints n m c w W =
      fun i j ↦ rationalLeftControlPoints n c (fun k ↦ w k j) (fun k ↦ W k j) i :=
  rfl

/-- Pointwise definitional unfolding of `rationalSurfaceLeftControlPoints n m c w W i j`. -/
theorem rationalSurfaceLeftControlPoints_apply {d : ℕ} (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    rationalSurfaceLeftControlPoints n m c w W i j =
      (rationalSurfaceLeftWeights n m c w i j)⁻¹ •
        ∑ k : Fin (i.val + 1),
          (w ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
            (Nat.lt_succ_iff.mp i.isLt))⟩ j * bernsteinBasis i.val k.val c) •
          W ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
            (Nat.lt_succ_iff.mp i.isLt))⟩ j :=
  rfl

/-- Coordinatewise expansion of `rationalSurfaceLeftControlPoints n m c w W i j`. -/
theorem rationalSurfaceLeftControlPoints_coord {d : ℕ} (n m : ℕ) (c : ℝ)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) (r : Fin d) :
    (rationalSurfaceLeftControlPoints n m c w W i j) r =
      (∑ k : Fin (i.val + 1),
        w ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
          (Nat.lt_succ_iff.mp i.isLt))⟩ j * bernsteinBasis i.val k.val c *
        W ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
          (Nat.lt_succ_iff.mp i.isLt))⟩ j r) /
        rationalSurfaceLeftWeights n m c w i j :=
  rationalLeftControlPoints_coord n c (fun k ↦ w k j) (fun k ↦ W k j) i r

/-- Reparameterization identity for rectangular rational Bézier surface left subdivision: for
`c ∈ [0, 1]`, positive weights `w`, and any `t, u : ℝ`, the left subdivided rational surface at
`(t, u)` equals `rationalBezierSurface n m w W (c * t) u`. -/
theorem rationalLeftSubdivisionSurface_eq {d : ℕ} (n m : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) {w : Fin (n + 1) → Fin (m + 1) → ℝ}
    (hw : ∀ k j, 0 < w k j)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    rationalBezierSurface n m (rationalSurfaceLeftWeights n m c w)
        (rationalSurfaceLeftControlPoints n m c w W) t u =
      rationalBezierSurface n m w W (c * t) u := by
  rw [rationalBezierSurface_apply, rationalBezierSurface_apply]
  let Wtilde : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    fun k j ↦ w k j • W k j
  let W1 : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin 1) :=
    fun k j ↦ WithLp.toLp 2 (fun _ ↦ w k j)
  have hnum :
      (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (rationalSurfaceLeftWeights n m c w i j * bernsteinBasis n i.val t *
          bernsteinBasis m j.val u) • rationalSurfaceLeftControlPoints n m c w W i j) =
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          (w i j * bernsteinBasis n i.val (c * t) * bernsteinBasis m j.val u) • W i j := by
    have hsurf := leftSubdivisionSurface_eq n m c Wtilde t u
    rw [bezierSurface_apply, bezierSurface_apply] at hsurf
    trans ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (bernsteinBasis n i.val t * bernsteinBasis m j.val u) •
          leftSubdivisionSurfaceControlPoints n m c Wtilde i j
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hnu : rationalSurfaceLeftWeights n m c w i j ≠ 0 :=
        (rationalSurfaceLeftWeights_pos n m hc hw i j).ne'
      rw [rationalSurfaceLeftControlPoints_apply, smul_smul,
        show (rationalSurfaceLeftWeights n m c w i j * bernsteinBasis n i.val t *
            bernsteinBasis m j.val u) * (rationalSurfaceLeftWeights n m c w i j)⁻¹ =
            bernsteinBasis n i.val t * bernsteinBasis m j.val u from by
          rw [mul_comm, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hnu, one_mul],
        leftSubdivisionSurfaceControlPoints_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Wtilde]
      rw [smul_smul, mul_comm (w _ j) (bernsteinBasis i.val k.val c)]
    · rw [hsurf]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Wtilde]
      rw [smul_smul]; congr 1; ring
  have hden :
      rationalBezierSurfaceDenominator n m (rationalSurfaceLeftWeights n m c w) t u =
        rationalBezierSurfaceDenominator n m w (c * t) u := by
    have hsurf1 := congrArg (fun p : EuclideanSpace ℝ (Fin 1) ↦ p 0)
      (leftSubdivisionSurface_eq n m c W1 t u)
    rw [bezierSurface_apply, bezierSurface_apply] at hsurf1
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsurf1
    simp only [rationalBezierSurfaceDenominator]
    trans ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        bernsteinBasis n i.val t * bernsteinBasis m j.val u *
          (leftSubdivisionSurfaceControlPoints n m c W1 i j) 0
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rationalSurfaceLeftWeights_apply, leftSubdivisionSurfaceControlPoints_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, W1]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · rw [hsurf1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [W1]; ring
  rw [hnum, hden]

/-- Geometric patch identity for rectangular rational Bézier surface left subdivision: for
`c ∈ (0, 1)` and positive weights `w`, the image of `[0, 1] × [0, 1]` under the left subdivided
rational surface equals the image of `[0, c] × [0, 1]` under `rationalBezierSurface n m w W`. -/
theorem image_rationalLeftSubdivisionSurface_Icc {d : ℕ} (n m : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) {w : Fin (n + 1) → Fin (m + 1) → ℝ}
    (hw : ∀ k j, 0 < w k j)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (fun p : ℝ × ℝ ↦ rationalBezierSurface n m (rationalSurfaceLeftWeights n m c w)
        (rationalSurfaceLeftControlPoints n m c w W) p.1 p.2) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) =
      (fun p : ℝ × ℝ ↦ rationalBezierSurface n m w W p.1 p.2) ''
        (Set.Icc 0 c ×ˢ Set.Icc 0 1) := by
  have hfun :
      (fun p : ℝ × ℝ ↦ rationalBezierSurface n m (rationalSurfaceLeftWeights n m c w)
          (rationalSurfaceLeftControlPoints n m c w W) p.1 p.2) =
        (fun p : ℝ × ℝ ↦ rationalBezierSurface n m w W p.1 p.2) ∘
          (fun p : ℝ × ℝ ↦ (c * p.1, p.2)) :=
    funext fun p ↦ rationalLeftSubdivisionSurface_eq n m ⟨hc.1.le, hc.2.le⟩ hw W p.1 p.2
  rw [hfun, Set.image_comp]
  congr 1
  ext ⟨x, u⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.ext_iff]
  constructor
  · rintro ⟨⟨t, u'⟩, ⟨⟨ht0, ht1⟩, hu'⟩, rfl, rfl⟩
    exact ⟨⟨mul_nonneg hc.1.le ht0, mul_le_of_le_one_right hc.1.le ht1⟩, hu'⟩
  · rintro ⟨⟨hx0, hxc⟩, hu⟩
    exact ⟨⟨x / c, u⟩, ⟨⟨div_nonneg hx0 hc.1.le, (div_le_one hc.1).mpr hxc⟩, hu⟩,
      mul_div_cancel₀ x hc.1.ne', rfl⟩

private noncomputable def ratSurfPreCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)))
      ((Unit ⊕ Unit) ⊕ (Fin ((m + 1) * (d + 1)) × Fin (n + 1))) :=
  let consts := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d))) (Unit ⊕ Unit)
    (fun (u : Unit ⊕ Unit) ↦ .inr (.inl u))
  let chans := gateLayer fun (p : Fin ((m + 1) * (d + 1)) × Fin (n + 1)) ↦
    let j : Fin (m + 1) :=
      ⟨p.1.val / (d + 1), Nat.div_lt_of_lt_mul (by nlinarith [p.1.isLt])⟩
    let q : ℕ := p.1.val % (d + 1)
    if hq : q = 0 then
      ⟨.mul, .const 1, .input (.inr (p.2, j, .inl ()))⟩
    else
      ⟨.mul, .input (.inr (p.2, j, .inl ())),
        .input (.inr (p.2, j, .inr
          ⟨q - 1, by have := Nat.mod_lt p.1.val (by omega : 0 < d + 1); omega⟩))⟩
  consts.prod chans

private theorem ratSurfPreCircuit_size (d n m : ℕ) :
    (ratSurfPreCircuit d n m).size = (m + 1) * (d + 1) * (n + 1) := by
  rw [ratSurfPreCircuit, NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size, zero_add, gateLayer_size,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private noncomputable def ratSurfPostCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin ((m + 1) * (d + 1)) × Fin (n + 1))
      (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)) :=
  gateLayer fun (x : Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)) ↦
    let i := x.1
    let j := x.2.1
    match x.2.2 with
    | .inl () =>
      ⟨.mul, .const 1, .input (⟨j.val * (d + 1), by nlinarith [j.isLt]⟩, i)⟩
    | .inr r =>
      ⟨.div,
        .input (⟨j.val * (d + 1) + (r.val + 1), by nlinarith [j.isLt, r.isLt]⟩, i),
        .input (⟨j.val * (d + 1), by nlinarith [j.isLt]⟩, i)⟩

private theorem ratSurfPostCircuit_size (d n m : ℕ) :
    (ratSurfPostCircuit d n m).size = (m + 1) * (d + 1) * (n + 1) := by
  rw [ratSurfPostCircuit, gateLayer_size, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Scaled FFT-based real straight-line arithmetic circuit computing all left subdivision weights
`rationalSurfaceLeftWeights n m c w i j` (`.inl ()`) and rational surface control point coordinates
`rationalSurfaceLeftControlPoints n m c w W i j r` (`.inr r`) in `O(d (m + 1) n log n)` gates
using a single shared radix-2 FFT across all `(m + 1) * (d + 1)` channels. -/
noncomputable def fastRationalSurfaceSubdivisionCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)))
      (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)) :=
  (ratSurfPostCircuit d n m).comp
    ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).comp (ratSurfPreCircuit d n m))

/-- Exact evaluation of `fastRationalSurfaceSubdivisionCircuit d n m` on subdivision point `c`,
nonzero scaling `s`, weights `w`, and control net `W`. -/
theorem fastRationalSurfaceSubdivisionCircuit_eval {d n m : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (w : Fin (n + 1) → Fin (m + 1) → ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) (q : Unit ⊕ Fin d) :
    (fastRationalSurfaceSubdivisionCircuit d n m).eval
        (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d) ↦
            match p.2.2 with | .inl () => w p.1 p.2.1 | .inr r => W p.1 p.2.1 r))
        (i, j, q) =
      match q with
      | .inl () => rationalSurfaceLeftWeights n m c w i j
      | .inr r => rationalSurfaceLeftControlPoints n m c w W i j r := by
  let env : (Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d)) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
      (fun p : Fin (n + 1) × Fin (m + 1) × (Unit ⊕ Fin d) ↦
        match p.2.2 with | .inl () => w p.1 p.2.1 | .inr r => W p.1 p.2.1 r)
  let chan : Fin ((m + 1) * (d + 1)) → Fin (n + 1) → ℝ := fun ℓ k ↦
    let j' : Fin (m + 1) :=
      ⟨ℓ.val / (d + 1), Nat.div_lt_of_lt_mul (by nlinarith [ℓ.isLt])⟩
    let q' : ℕ := ℓ.val % (d + 1)
    if hq : q' = 0 then w k j'
    else w k j' * W k j' ⟨q' - 1, by have := Nat.mod_lt ℓ.val (by omega : 0 < d + 1); omega⟩
  have hpre :
      (ratSurfPreCircuit d n m).eval env =
        Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin ((m + 1) * (d + 1)) × Fin (n + 1) ↦ chan p.1 p.2) := by
    ext x
    rcases x with (u | v) | ⟨ℓ, k⟩
    · rw [ratSurfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [ratSurfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [ratSurfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr, gateLayer_eval]
      by_cases hq : ℓ.val % (d + 1) = 0
      · rw [dite_eq_left hq]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_const,
          NumericalAnalysis.ArithmeticWire.evalVal_input, one_mul]
        dsimp only [Sum.elim, env, chan]
        rw [dite_eq_left hq]
      · rw [dite_eq_right hq]
        simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
          NumericalAnalysis.ArithmeticWire.evalVal_input]
        dsimp only [Sum.elim, env, chan]
        rw [dite_eq_right hq]
  change (fastRationalSurfaceSubdivisionCircuit d n m).eval env (i, j, q) = _
  rw [fastRationalSurfaceSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp,
    ratSurfPostCircuit, gateLayer_eval]
  have hbatch :
      ∀ (ℓ : Fin ((m + 1) * (d + 1))) (i' : Fin (n + 1)),
        ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).comp
            (ratSurfPreCircuit d n m)).eval env (ℓ, i') =
          ∑ k : Fin (i'.val + 1),
            bernsteinBasis i'.val k.val c *
              chan ℓ ⟨k.val, Nat.lt_succ_of_le
                (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp i'.isLt))⟩ := by
    intro ℓ i'
    rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpre]
    exact batchScaledChannelCircuit_eval ((m + 1) * (d + 1)) n c hs chan ℓ i'
  have hj_lt : j.val * (d + 1) < (m + 1) * (d + 1) := by nlinarith [j.isLt]
  have hweight :
      ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).comp
          (ratSurfPreCircuit d n m)).eval env (⟨j.val * (d + 1), hj_lt⟩, i) =
        rationalSurfaceLeftWeights n m c w i j := by
    rw [hbatch ⟨j.val * (d + 1), hj_lt⟩ i, rationalSurfaceLeftWeights_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let k' : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp i.isLt))⟩
    have hchan0 : chan ⟨j.val * (d + 1), hj_lt⟩ k' = w k' j := by
      dsimp only [chan]
      rw [dite_eq_left (Nat.mul_mod_left j.val (d + 1))]
      exact congrArg (w k') (Fin.ext (Nat.mul_div_cancel j.val (Nat.zero_lt_succ d)))
    rw [hchan0, mul_comm]
  rcases q with ⟨⟩ | r
  · simp only [NumericalAnalysis.ArithmeticOp.eval_mul,
      NumericalAnalysis.ArithmeticWire.evalVal_const,
      NumericalAnalysis.ArithmeticWire.evalVal_input, one_mul]
    exact hweight
  · simp only [NumericalAnalysis.ArithmeticOp.eval_div,
      NumericalAnalysis.ArithmeticWire.evalVal_input]
    have hjr_lt : j.val * (d + 1) + (r.val + 1) < (m + 1) * (d + 1) := by
      nlinarith [j.isLt, r.isLt]
    rw [hweight, rationalSurfaceLeftControlPoints_coord,
      hbatch ⟨j.val * (d + 1) + (r.val + 1), hjr_lt⟩ i]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let k' : Fin (n + 1) := ⟨k.val, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp i.isLt))⟩
    have hlt : r.val + 1 < d + 1 := Nat.succ_lt_succ r.isLt
    have hdiv : (j.val * (d + 1) + (r.val + 1)) / (d + 1) = j.val := by
      rw [Nat.add_div_of_dvd_right (dvd_mul_left (d + 1) j.val),
        Nat.mul_div_cancel j.val (Nat.zero_lt_succ d), Nat.div_eq_of_lt hlt, add_zero]
    have hmod : (j.val * (d + 1) + (r.val + 1)) % (d + 1) = r.val + 1 :=
      Nat.mul_add_mod_of_lt hlt
    have hne : (j.val * (d + 1) + (r.val + 1)) % (d + 1) ≠ 0 := by omega
    have hchanr : chan ⟨j.val * (d + 1) + (r.val + 1), hjr_lt⟩ k' = w k' j * W k' j r := by
      dsimp only [chan]
      rw [dite_eq_right hne]
      have hj_eq : (⟨(j.val * (d + 1) + (r.val + 1)) / (d + 1),
          Nat.div_lt_of_lt_mul (by nlinarith [hjr_lt])⟩ : Fin (m + 1)) = j := Fin.ext hdiv
      have hr_eq : (⟨(j.val * (d + 1) + (r.val + 1)) % (d + 1) - 1, by
          have := Nat.mod_lt (j.val * (d + 1) + (r.val + 1)) (by omega : 0 < d + 1); omega⟩ :
          Fin d) = r := Fin.ext (by dsimp only; omega)
      rw [hj_eq, hr_eq]
    rw [hchanr]; ring

/-- Explicit `O((d + 1) (m + 1) (n + 2) log (n + 2))` gate-count bound for
`fastRationalSurfaceSubdivisionCircuit d n m` valid for all `d, n, m : ℕ`. -/
theorem fastRationalSurfaceSubdivisionCircuit_size_bound_all :
    ∃ C > 0, ∀ d n m : ℕ,
      ((fastRationalSurfaceSubdivisionCircuit d n m).size : ℝ) ≤
        C * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hbatch⟩ := batchScaledChannelCircuit_size_bound_all
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 2 + C, by positivity, fun d n m ↦ ?_⟩
  rw [fastRationalSurfaceSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size, ratSurfPreCircuit_size, ratSurfPostCircuit_size]
  have hd_nonneg : (0 : ℝ) ≤ ((d : ℝ) + 1) * ((m : ℝ) + 1) := by positivity
  have hlin : (((m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1) : ℕ) : ℝ) ≤
      (2 / Real.log 2) * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) *
        Real.log ((n : ℝ) + 2) := by
    have hnat : (((m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1) : ℕ) : ℝ) ≤
        2 * (((d : ℝ) + 1) * ((m : ℝ) + 1)) * ((n : ℝ) + 2) := by
      exact_mod_cast (show (m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1) ≤
          2 * ((d + 1) * (m + 1)) * (n + 2) by
        calc (m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1)
            = 2 * ((d + 1) * (m + 1)) * (n + 1) := by ring
          _ ≤ 2 * ((d + 1) * (m + 1)) * (n + 2) := by gcongr; omega)
    calc
      (((m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1) : ℕ) : ℝ)
        ≤ 2 * (((d : ℝ) + 1) * ((m : ℝ) + 1)) * ((n : ℝ) + 2) := hnat
      _ ≤ 2 * (((d : ℝ) + 1) * ((m : ℝ) + 1)) *
            ((1 / Real.log 2) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
          gcongr; exact linear_le_mul_log n
      _ = (2 / Real.log 2) * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) *
            Real.log ((n : ℝ) + 2) := by ring
  have hb :
      ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).size : ℝ) ≤
        C * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
    have h1 := hbatch ((m + 1) * (d + 1)) n
    have hcast : (((m + 1) * (d + 1) : ℕ) : ℝ) = ((d : ℝ) + 1) * ((m : ℝ) + 1) := by
      push_cast; ring
    rw [hcast] at h1
    simpa [mul_assoc] using h1
  push_cast
  calc
    ((m : ℝ) + 1) * ((d : ℝ) + 1) * ((n : ℝ) + 1) +
        ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).size : ℝ) +
        ((m : ℝ) + 1) * ((d : ℝ) + 1) * ((n : ℝ) + 1)
      = (((m + 1) * (d + 1) * (n + 1) + (m + 1) * (d + 1) * (n + 1) : ℕ) : ℝ) +
          ((batchScaledChannelCircuit ((m + 1) * (d + 1)) n).size : ℝ) := by
        push_cast; ring
    _ ≤ (2 / Real.log 2) * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) *
            Real.log ((n : ℝ) + 2) +
          C * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
        add_le_add hlin hb
    _ = (2 / Real.log 2 + C) * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((n : ℝ) + 2) *
          Real.log ((n : ℝ) + 2) := by ring

/-- Explicit `O(d (m + 1) n log n)` gate-count bound for
`fastRationalSurfaceSubdivisionCircuit d n m` valid for all `1 ≤ d`, `m : ℕ`, and `2 ≤ n`. -/
theorem fastRationalSurfaceSubdivisionCircuit_size_bound :
    ∃ C > 0, ∀ d n m : ℕ, 1 ≤ d → 2 ≤ n →
      ((fastRationalSurfaceSubdivisionCircuit d n m).size : ℝ) ≤
        C * (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hall⟩ := fastRationalSurfaceSubdivisionCircuit_size_bound_all
  refine ⟨8 * C, by positivity, fun d n m hd hn ↦ ?_⟩
  have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  have hstep : ∀ k : ℕ,
      ((fastRationalSurfaceSubdivisionCircuit d k m).size : ℝ) ≤
        (2 * C * (d : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by
    intro k
    have hk := hall d k m
    have hlogk : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    calc
      ((fastRationalSurfaceSubdivisionCircuit d k m).size : ℝ)
        ≤ C * ((d : ℝ) + 1) * ((m : ℝ) + 1) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := hk
      _ ≤ C * (2 * (d : ℝ)) * ((m : ℝ) + 1) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by
          gcongr
      _ = (2 * C * (d : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) := by ring
  have h := log_bound_two_le
    (fun k ↦ ((fastRationalSurfaceSubdivisionCircuit d k m).size : ℝ))
    (2 * C * (d : ℝ) * ((m : ℝ) + 1)) (by positivity) hstep n hn
  calc
    ((fastRationalSurfaceSubdivisionCircuit d n m).size : ℝ)
      ≤ 4 * (2 * C * (d : ℝ) * ((m : ℝ) + 1)) * (n : ℝ) * Real.log (n : ℝ) := h
    _ = (8 * C) * (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Asymptotic `O(d (m + 1) n log n)` gate complexity of
`fastRationalSurfaceSubdivisionCircuit d n m` for every `1 ≤ d` and `m : ℕ`. -/
theorem fastRationalSurfaceSubdivisionCircuit_isBigO {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastRationalSurfaceSubdivisionCircuit d n m).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := fastRationalSurfaceSubdivisionCircuit_size_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) ≤ ((fastRationalSurfaceSubdivisionCircuit d n m).size : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  simpa [mul_assoc] using hbound d n m hd hn

end Papers.arxiv_2509_15691
