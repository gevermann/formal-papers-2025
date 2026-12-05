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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Fast FFT-Based Subdivision of Rectangular Polynomial Bézier Surfaces

Formalization under standard Lean axioms of the polynomial surface subdivision results in
Section 5.3 of `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), extending the scaled
FFT subdivision method to `O(d (m + 1) n log n)` left subdivision of bidegree-`(n, m)` rectangular
polynomial Bézier patches in $\mathbb{E}^d$.

## Main declarations

- `Papers.arxiv_2509_15691.bezierSurface`,
  `Papers.arxiv_2509_15691.bezierSurface_def`,
  `Papers.arxiv_2509_15691.bezierSurface_apply`,
  `Papers.arxiv_2509_15691.bezierSurface_coord`,
  `Papers.arxiv_2509_15691.continuous_bezierSurface`,
  `Papers.arxiv_2509_15691.bezierSurface_zero_zero`,
  `Papers.arxiv_2509_15691.bezierSurface_one_zero`,
  `Papers.arxiv_2509_15691.bezierSurface_zero_one`,
  `Papers.arxiv_2509_15691.bezierSurface_one_one`
- `Papers.arxiv_2509_15691.leftSubdivisionSurfaceControlPoints`,
  `Papers.arxiv_2509_15691.leftSubdivisionSurfaceControlPoints_def`,
  `Papers.arxiv_2509_15691.leftSubdivisionSurfaceControlPoints_apply`,
  `Papers.arxiv_2509_15691.leftSubdivisionSurfaceControlPoints_coord`,
  `Papers.arxiv_2509_15691.leftSubdivisionSurface_eq`,
  `Papers.arxiv_2509_15691.image_leftSubdivisionSurface_Icc`
- `Papers.arxiv_2509_15691.fastSurfaceSubdivisionCircuit`,
  `Papers.arxiv_2509_15691.fastSurfaceSubdivisionCircuit_eval`,
  `Papers.arxiv_2509_15691.fastSurfaceSubdivisionCircuit_size_bound_all`,
  `Papers.arxiv_2509_15691.fastSurfaceSubdivisionCircuit_size_bound`, and
  `Papers.arxiv_2509_15691.fastSurfaceSubdivisionCircuit_isBigO`.

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 5.3, Eq. (5.5), Remark 5.1:
  `bezierSurface`, `leftSubdivisionSurfaceControlPoints`, `leftSubdivisionSurface_eq`,
  `image_leftSubdivisionSurface_Icc`, and `fastSurfaceSubdivisionCircuit`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Rectangular Polynomial Bézier Surfaces -/

private theorem continuous_finset_sum_surf {ι α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A rectangular tensor-product Bézier surface $\mathbf{S}_{nm}(t, u)$ of bidegree `(n, m)` in
`EuclideanSpace ℝ (Fin d)` determined by control net
`W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def bezierSurface {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    (bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j

/-- Pointwise definitional unfolding of `bezierSurface n m W t u`. -/
theorem bezierSurface_apply {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    bezierSurface n m W t u = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j :=
  rfl

/-- Function-level definitional unfolding of `bezierSurface`. -/
theorem bezierSurface_def {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierSurface n m W = fun t u ↦ ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (bernsteinBasis n i.val t * bernsteinBasis m j.val u) • W i j :=
  rfl

/-- Coordinatewise expansion of `bezierSurface n m W t u` in `EuclideanSpace ℝ (Fin d)`. -/
theorem bezierSurface_coord {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) (r : Fin d) :
    (bezierSurface n m W t u) r =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        bernsteinBasis n i.val t * bernsteinBasis m j.val u * W i j r := by
  rw [bezierSurface_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

private theorem bezierSurface_eq_sum_bezierCurve {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    bezierSurface n m W t u =
      ∑ j : Fin (m + 1), bernsteinBasis m j.val u • bezierCurve n (fun i ↦ W i j) t := by
  rw [bezierSurface_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bezierCurve_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- Continuity of `bezierSurface n m W` everywhere on `ℝ × ℝ`. -/
theorem continuous_bezierSurface {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : ℝ × ℝ ↦ bezierSurface n m W p.1 p.2) := by
  simp_rw [bezierSurface_apply, bernsteinBasis_def]
  refine continuous_finset_sum_surf Finset.univ _ fun i _ ↦
    continuous_finset_sum_surf Finset.univ _ fun j _ ↦ ?_
  exact (((bernsteinPolynomial ℝ n i.val).continuous.comp continuous_fst).mul
    ((bernsteinPolynomial ℝ m j.val).continuous.comp continuous_snd)).smul continuous_const

/-- Corner interpolation at `(0, 0)`: `bezierSurface n m W 0 0 = W 0 0`. -/
@[grind =]
theorem bezierSurface_zero_zero {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierSurface n m W 0 0 = W 0 0 := by
  rw [bezierSurface_eq_sum_bezierCurve, Fin.sum_univ_succ]
  have htail : (∑ j : Fin m,
      bernsteinBasis m j.succ.val 0 • bezierCurve n (fun i ↦ W i j.succ) 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [bernsteinBasis_eval_zero]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_smul]
  rw [htail, add_zero, Fin.val_zero, bernsteinBasis_eval_zero, ite_eq_left rfl, one_smul,
    bezierCurve_zero]

/-- Corner interpolation at `(1, 0)`: `bezierSurface n m W 1 0 = W n 0`. -/
@[grind =]
theorem bezierSurface_one_zero {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierSurface n m W 1 0 = W ⟨n, Nat.lt_succ_self n⟩ 0 := by
  rw [bezierSurface_eq_sum_bezierCurve, Fin.sum_univ_succ]
  have htail : (∑ j : Fin m,
      bernsteinBasis m j.succ.val 0 • bezierCurve n (fun i ↦ W i j.succ) 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [bernsteinBasis_eval_zero]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_smul]
  rw [htail, add_zero, Fin.val_zero, bernsteinBasis_eval_zero, ite_eq_left rfl, one_smul,
    bezierCurve_one]

/-- Corner interpolation at `(0, 1)`: `bezierSurface n m W 0 1 = W 0 m`. -/
@[grind =]
theorem bezierSurface_zero_one {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierSurface n m W 0 1 = W 0 ⟨m, Nat.lt_succ_self m⟩ := by
  rw [bezierSurface_eq_sum_bezierCurve, Fin.sum_univ_castSucc]
  have hhead : (∑ j : Fin m,
      bernsteinBasis m j.castSucc.val 1 • bezierCurve n (fun i ↦ W i j.castSucc) 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [bernsteinBasis_eval_one]
      have hne : j.val ≠ m := Nat.ne_of_lt j.isLt
      simp only [Fin.val_castSucc, hne, ↓reduceIte, zero_smul]
  rw [hhead, zero_add, Fin.val_last, bernsteinBasis_eval_one, ite_eq_left rfl, one_smul,
    bezierCurve_zero]
  rfl

/-- Corner interpolation at `(1, 1)`: `bezierSurface n m W 1 1 = W n m`. -/
@[grind =]
theorem bezierSurface_one_one {d : ℕ} (n m : ℕ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    bezierSurface n m W 1 1 = W ⟨n, Nat.lt_succ_self n⟩ ⟨m, Nat.lt_succ_self m⟩ := by
  rw [bezierSurface_eq_sum_bezierCurve, Fin.sum_univ_castSucc]
  have hhead : (∑ j : Fin m,
      bernsteinBasis m j.castSucc.val 1 • bezierCurve n (fun i ↦ W i j.castSucc) 1) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [bernsteinBasis_eval_one]
      have hne : j.val ≠ m := Nat.ne_of_lt j.isLt
      simp only [Fin.val_castSucc, hne, ↓reduceIte, zero_smul]
  rw [hhead, zero_add, Fin.val_last, bernsteinBasis_eval_one, ite_eq_left rfl, one_smul,
    bezierCurve_one]
  rfl

/-- Left subdivision control net $\mathbf{V}_{ij}(c) = \sum_{k = 0}^{i} B_k^i(c)\, \mathbf{W}_{kj}$
of a rectangular Bézier patch subdivided at $t = c$. -/
@[expose]
noncomputable def leftSubdivisionSurfaceControlPoints {d : ℕ} (n m : ℕ) (c : ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i j ↦ leftSubdivisionControlPoints n c (fun k ↦ W k j) i

/-- Function-level definitional unfolding of `leftSubdivisionSurfaceControlPoints`. -/
theorem leftSubdivisionSurfaceControlPoints_def {d : ℕ} (n m : ℕ) (c : ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    leftSubdivisionSurfaceControlPoints n m c W =
      fun i j ↦ leftSubdivisionControlPoints n c (fun k ↦ W k j) i :=
  rfl

/-- Pointwise definitional unfolding of `leftSubdivisionSurfaceControlPoints n m c W i j`. -/
theorem leftSubdivisionSurfaceControlPoints_apply {d : ℕ} (n m : ℕ) (c : ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    leftSubdivisionSurfaceControlPoints n m c W i j =
      ∑ k : Fin (i.val + 1), bernsteinBasis i.val k.val c •
        W ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
          (Nat.lt_succ_iff.mp i.isLt))⟩ j :=
  rfl

/-- Coordinatewise expansion of `leftSubdivisionSurfaceControlPoints n m c W i j`. -/
theorem leftSubdivisionSurfaceControlPoints_coord {d : ℕ} (n m : ℕ) (c : ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) (r : Fin d) :
    (leftSubdivisionSurfaceControlPoints n m c W i j) r =
      ∑ k : Fin (i.val + 1), bernsteinBasis i.val k.val c *
        W ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.isLt)
          (Nat.lt_succ_iff.mp i.isLt))⟩ j r := by
  rw [leftSubdivisionSurfaceControlPoints_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]

/-- Reparameterization identity for rectangular Bézier surface left subdivision: for all
`t, u : ℝ`, `bezierSurface n m (leftSubdivisionSurfaceControlPoints n m c W) t u =`
`bezierSurface n m W (c * t) u`. -/
theorem leftSubdivisionSurface_eq {d : ℕ} (n m : ℕ) (c : ℝ)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (t u : ℝ) :
    bezierSurface n m (leftSubdivisionSurfaceControlPoints n m c W) t u =
      bezierSurface n m W (c * t) u := by
  rw [bezierSurface_eq_sum_bezierCurve, bezierSurface_eq_sum_bezierCurve]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change bernsteinBasis m j.val u • leftSubdivisionCurve n c (fun k ↦ W k j) t =
    bernsteinBasis m j.val u • bezierCurve n (fun k ↦ W k j) (c * t)
  rw [leftSubdivisionCurve_eq]

/-- Geometric patch identity for rectangular Bézier surface left subdivision: for `c ∈ (0, 1)`,
the image of `[0, 1] × [0, 1]` under the left subdivided surface equals the image of
`[0, c] × [0, 1]` under `bezierSurface n m W`. -/
theorem image_leftSubdivisionSurface_Icc {d : ℕ} (n m : ℕ) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    (fun p : ℝ × ℝ ↦ bezierSurface n m (leftSubdivisionSurfaceControlPoints n m c W) p.1 p.2) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) =
      (fun p : ℝ × ℝ ↦ bezierSurface n m W p.1 p.2) '' (Set.Icc 0 c ×ˢ Set.Icc 0 1) := by
  have hfun :
      (fun p : ℝ × ℝ ↦ bezierSurface n m (leftSubdivisionSurfaceControlPoints n m c W) p.1 p.2) =
        (fun p : ℝ × ℝ ↦ bezierSurface n m W p.1 p.2) ∘ (fun p : ℝ × ℝ ↦ (c * p.1, p.2)) :=
    funext fun p ↦ leftSubdivisionSurface_eq n m c W p.1 p.2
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

private noncomputable def surfPreCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × Fin d))
      ((Unit ⊕ Unit) ⊕ (Fin ((m + 1) * d) × Fin (n + 1))) :=
  let consts := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × Fin d)) (Unit ⊕ Unit)
    (fun (u : Unit ⊕ Unit) ↦ .inr (.inl u))
  let chans := NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × Fin d))
    (Fin ((m + 1) * d) × Fin (n + 1))
    (fun (ℓ, k) ↦
      if hd : d = 0 then
        Fin.elim0 ⟨ℓ.val, by subst hd; have := ℓ.isLt; simp at this⟩
      else
        .inr (Sum.inr (k, ⟨ℓ.val / d, Nat.div_lt_of_lt_mul (by nlinarith [ℓ.isLt])⟩,
          ⟨ℓ.val % d, Nat.mod_lt _ (by omega)⟩)))
  consts.prod chans

private theorem surfPreCircuit_size (d n m : ℕ) :
    (surfPreCircuit d n m).size = 0 := by
  rw [surfPreCircuit, NumericalAnalysis.ArithmeticCircuit.prod_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size,
    NumericalAnalysis.ArithmeticCircuit.wireMap_size]

private noncomputable def surfPostCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      (Fin ((m + 1) * d) × Fin (n + 1)) (Fin (n + 1) × Fin (m + 1) × Fin d) :=
  NumericalAnalysis.ArithmeticCircuit.wireMap ℝ
    (Fin ((m + 1) * d) × Fin (n + 1)) (Fin (n + 1) × Fin (m + 1) × Fin d)
    (fun (i, j, r) ↦ .inr (⟨j.val * d + r.val, by nlinarith [j.isLt, r.isLt]⟩, i))

private theorem surfPostCircuit_size (d n m : ℕ) :
    (surfPostCircuit d n m).size = 0 :=
  NumericalAnalysis.ArithmeticCircuit.wireMap_size _ _ _ _

/-- Scaled FFT-based real straight-line arithmetic circuit computing all left subdivision control
points `leftSubdivisionSurfaceControlPoints n m c W i j` of a bidegree-`(n, m)` rectangular Bézier
surface in `ℝ^d` in `O(d (m + 1) n log n)` gates using a single shared radix-2 FFT across all `d`
coordinates and all `m + 1` columns. -/
noncomputable def fastSurfaceSubdivisionCircuit (d n m : ℕ) :
    NumericalAnalysis.ArithmeticCircuit ℝ
      ((Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × Fin d))
      (Fin (n + 1) × Fin (m + 1) × Fin d) :=
  (surfPostCircuit d n m).comp
    ((batchScaledChannelCircuit ((m + 1) * d) n).comp (surfPreCircuit d n m))

/-- Exact evaluation of `fastSurfaceSubdivisionCircuit d n m` on subdivision point `c`, nonzero
scaling `s`, and surface control net `W`. -/
theorem fastSurfaceSubdivisionCircuit_eval {d n m : ℕ} (c : ℝ) {s : ℝ} (hs : s ≠ 0)
    (W : Fin (n + 1) → Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (n + 1)) (j : Fin (m + 1)) (r : Fin d) :
    (fastSurfaceSubdivisionCircuit d n m).eval
        (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin (n + 1) × Fin (m + 1) × Fin d ↦ W p.1 p.2.1 p.2.2))
        (i, j, r) =
      (leftSubdivisionSurfaceControlPoints n m c W i j) r := by
  have hd : d ≠ 0 := Nat.ne_of_gt r.pos
  let env : (Unit ⊕ Unit) ⊕ (Fin (n + 1) × Fin (m + 1) × Fin d) → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
      (fun p : Fin (n + 1) × Fin (m + 1) × Fin d ↦ W p.1 p.2.1 p.2.2)
  let chan : Fin ((m + 1) * d) → Fin (n + 1) → ℝ := fun ℓ k ↦
    W k ⟨ℓ.val / d, Nat.div_lt_of_lt_mul (by nlinarith [ℓ.isLt])⟩ ⟨ℓ.val % d, Nat.mod_lt _ r.pos⟩
  have hpre :
      (surfPreCircuit d n m).eval env =
        Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ s))
          (fun p : Fin ((m + 1) * d) × Fin (n + 1) ↦ chan p.1 p.2) := by
    ext x
    rcases x with (u | v) | ⟨ℓ, k⟩
    · rw [surfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [surfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inl,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]; rfl
    · rw [surfPreCircuit, NumericalAnalysis.ArithmeticCircuit.eval_prod_inr,
        NumericalAnalysis.ArithmeticCircuit.eval_wireMap]
      simp [hd, chan, env]
  change (fastSurfaceSubdivisionCircuit d n m).eval env (i, j, r) = _
  rw [fastSurfaceSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.eval_comp,
    surfPostCircuit, NumericalAnalysis.ArithmeticCircuit.eval_wireMap]
  simp only [Sum.elim_inr]
  rw [NumericalAnalysis.ArithmeticCircuit.eval_comp, hpre,
    batchScaledChannelCircuit_eval ((m + 1) * d) n c hs chan
      ⟨j.val * d + r.val, by nlinarith [j.isLt, r.isLt]⟩ i,
    leftSubdivisionSurfaceControlPoints_coord]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiv : (j.val * d + r.val) / d = j.val := by
    rw [Nat.add_div_of_dvd_right (dvd_mul_left d j.val), Nat.mul_div_cancel j.val r.pos,
      Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod : (j.val * d + r.val) % d = r.val := by
    rw [Nat.mul_add_mod_of_lt r.isLt]
  have hj_eq :
      (⟨(⟨j.val * d + r.val, by nlinarith [j.isLt, r.isLt]⟩ : Fin ((m + 1) * d)).val / d,
        Nat.div_lt_of_lt_mul (by nlinarith [j.isLt, r.isLt])⟩ : Fin (m + 1)) = j := Fin.ext hdiv
  have hr_eq :
      (⟨(⟨j.val * d + r.val, by nlinarith [j.isLt, r.isLt]⟩ : Fin ((m + 1) * d)).val % d,
        Nat.mod_lt _ r.pos⟩ : Fin d) = r := Fin.ext hmod
  simp only [chan, hj_eq, hr_eq]

/-- Explicit `O(d (m + 1) (n + 2) log (n + 2))` gate-count bound for
`fastSurfaceSubdivisionCircuit d n m` valid for all `d, n, m : ℕ`. -/
theorem fastSurfaceSubdivisionCircuit_size_bound_all :
    ∃ C > 0, ∀ d n m : ℕ,
      ((fastSurfaceSubdivisionCircuit d n m).size : ℝ) ≤
        C * (d : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C, hC, hbatch⟩ := batchScaledChannelCircuit_size_bound_all
  refine ⟨C, hC, fun d n m ↦ ?_⟩
  rw [fastSurfaceSubdivisionCircuit, NumericalAnalysis.ArithmeticCircuit.comp_size,
    NumericalAnalysis.ArithmeticCircuit.comp_size, surfPreCircuit_size, surfPostCircuit_size,
    zero_add, add_zero]
  have hb := hbatch ((m + 1) * d) n
  have hcast : (((m + 1) * d : ℕ) : ℝ) = ((m : ℝ) + 1) * (d : ℝ) := by
    push_cast
    ring
  rw [hcast] at hb
  calc
    ((batchScaledChannelCircuit ((m + 1) * d) n).size : ℝ)
      ≤ C * (((m : ℝ) + 1) * (d : ℝ)) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := hb
    _ = C * (d : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by ring

/-- Explicit `O(d (m + 1) n log n)` gate-count bound for `fastSurfaceSubdivisionCircuit d n m`
valid for all `d, m : ℕ` and `2 ≤ n`. -/
theorem fastSurfaceSubdivisionCircuit_size_bound :
    ∃ C > 0, ∀ d n m : ℕ, 2 ≤ n →
      ((fastSurfaceSubdivisionCircuit d n m).size : ℝ) ≤
        C * (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨C, hC, hall⟩ := fastSurfaceSubdivisionCircuit_size_bound_all
  refine ⟨4 * C, by positivity, fun d n m hn ↦ ?_⟩
  have h := log_bound_two_le
    (fun k ↦ ((fastSurfaceSubdivisionCircuit d k m).size : ℝ))
    (C * (d : ℝ) * ((m : ℝ) + 1)) (by positivity)
    (fun k ↦ by simpa [mul_assoc] using hall d k m) n hn
  simpa [mul_assoc] using h

/-- Asymptotic `O(d (m + 1) n log n)` gate complexity of `fastSurfaceSubdivisionCircuit d n m` for
every `d, m : ℕ`. -/
theorem fastSurfaceSubdivisionCircuit_isBigO (d m : ℕ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((fastSurfaceSubdivisionCircuit d n m).size : ℝ))
      (fun n : ℕ ↦ (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := fastSurfaceSubdivisionCircuit_size_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have h1 : (0 : ℝ) ≤ ((fastSurfaceSubdivisionCircuit d n m).size : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  simpa [mul_assoc] using hbound d n m hn

end Papers.arxiv_2509_15691
