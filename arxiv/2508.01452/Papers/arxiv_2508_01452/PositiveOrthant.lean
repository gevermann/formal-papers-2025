module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the regularity of
   generic Hausdorff-type transformations", arXiv:2508.01452, https://arxiv.org/abs/2508.01452,
   DOI: https://doi.org/10.1134/S1995080225616108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2508_01452.Regularity

import Papers.arxiv_2508_01452.GroupsAndNets
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Positive-Orthant Affine Matrix Hausdorff Operators

This module formalizes the unnumbered positive-orthant (`ℝ^n_{>0}`) corollary at the end of
Section 2 of A. R. Mirotin, "On the regularity of generic Hausdorff-type transformations"
(`arXiv:2508.01452v1`), together with the counterexample under the subspace cocompact filter,
the repaired filter/sequential regularity characterizations along `‖x‖ → ∞`, and a non-degenerate
positive joint-hypothesis witness, in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2508.01452».PosOrthant`, `Papers.«arxiv-2508.01452».posOrthantAffine`,
  `Papers.«arxiv-2508.01452».posOrthantAffine_def`,
  `Papers.«arxiv-2508.01452».posOrthantAffine_apply`: the positive orthant `(0, ∞)^n` and
  affine maps `x ↦ A x + b` with entrywise positive `A` and `b ∈ (0, ∞)^n`.
- `Papers.«arxiv-2508.01452».posOrthantAtTop`,
  `Papers.«arxiv-2508.01452».posOrthantAtTop_def`,
  `Papers.«arxiv-2508.01452».posOrthantAtTop_eq_comap_norm`,
  `Papers.«arxiv-2508.01452».mem_posOrthantAtTop_iff_norm`,
  `Papers.«arxiv-2508.01452».posOrthantAtTop_neBot`,
  `Papers.«arxiv-2508.01452».posOrthantAtTop_isCountablyGenerated`,
  `Papers.«arxiv-2508.01452».tendsto_posOrthantAffine_posOrthantAtTop`,
  `Papers.«arxiv-2508.01452».measurable_posOrthantAffine`, and
  `Papers.«arxiv-2508.01452».tendsto_posOrthantAtTop_iff_seq`: the ambient Euclidean
  norm-infinity filter `posOrthantAtTop n` and its invariance, measurability, and sequential
  characterizations.
- `Papers.«arxiv-2508.01452».counterexample_posOrthant_cocompact`: counterexample refuting
  the literal `\mathbb{R}^n_{>0}` Corollary under `cocompact (PosOrthant n)`.
- `Papers.«arxiv-2508.01452».posOrthant_affine_isRegular`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_tendsto_of_stronglyMeasurable`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_tendsto_of_measurable`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_isRegular_iff_of_nontrivial`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_isRegular_iff`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_tendsto_iff_of_nontrivial`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_tendsto_iff`,
  `Papers.«arxiv-2508.01452».posOrthant_affine_tendsto_measurable_iff_of_nontrivial`, and
  `Papers.«arxiv-2508.01452».posOrthant_affine_nontrivial_witness`: repaired positive-orthant
  regularity theorems, Borel/strongly-measurable `↔` characterizations (both filter and
  sequential), and non-degenerate `n = 2` witness.

## Source correspondence

Corresponds to the unnumbered `\mathbb{R}^n_{>0}` Corollary at the end of Section 2 of
A. R. Mirotin (`arXiv:2508.01452v1`).

## Formalization notes

In the `\mathbb{R}^n_{>0}` Corollary, defining `x → +∞` via `cocompact (0, ∞)^n` fails because
sequences approaching the boundary `∂(0, ∞)^n` exit every compact subset of `(0, ∞)^n` while
`A_u x_k + b(u)` remains in a compact subset of `(0, ∞)^n`
(`counterexample_posOrthant_cocompact`). The repaired corollary uses the ambient Euclidean
norm-infinity filter `posOrthantAtTop n` (`posOrthant_affine_isRegular_iff`,
`posOrthant_affine_tendsto_iff`, `posOrthant_affine_tendsto_measurable_iff_of_nontrivial`).
-/

@[expose] public section

namespace Papers.arxiv_2508_01452

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix Topology

section PositiveOrthantAffine

/-- The open positive orthant `ℝ^n_{>0} = (0, +∞)^n` inside `EuclideanSpace ℝ (Fin n)`. -/
abbrev PosOrthant (n : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin n) // ∀ i : Fin n, 0 < x i}

/-- Affine positive-orthant map `x ↦ A x + b` induced by an entrywise positive matrix `A` and a
shift `b : PosOrthant n` when `n ≥ 1`. -/
def posOrthantAffine {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j : Fin n, 0 < A i j) (b x : PosOrthant n) : PosOrthant n :=
  ⟨WithLp.toLp 2 (A.mulVec x.1.ofLp) + b.1, fun i ↦ by
    have hsum_pos : 0 < A.mulVec x.1.ofLp i :=
      Finset.sum_pos (fun j _ ↦ mul_pos (hA i j) (x.2 j)) Finset.univ_nonempty
    exact add_pos hsum_pos (b.2 i)⟩

/-- Definitional unfolding of `posOrthantAffine`. -/
theorem posOrthantAffine_def {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j : Fin n, 0 < A i j) (b x : PosOrthant n) :
    (posOrthantAffine A hA b x).1 = WithLp.toLp 2 (A.mulVec x.1.ofLp) + b.1 :=
  rfl

/-- Coordinatewise evaluation of `posOrthantAffine`. -/
@[simp, grind =]
theorem posOrthantAffine_apply {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j : Fin n, 0 < A i j) (b x : PosOrthant n) (i : Fin n) :
    (posOrthantAffine A hA b x).1 i = (∑ j : Fin n, A i j * x.1 j) + b.1 i := by
  simp [posOrthantAffine_def, Matrix.mulVec, dotProduct]

/-- The ambient Euclidean norm-infinity filter `posOrthantAtTop n` on `PosOrthant n`, defined as
the pullback of `cocompact (EuclideanSpace ℝ (Fin n))` under `Subtype.val`. -/
def posOrthantAtTop (n : ℕ) : Filter (PosOrthant n) :=
  Filter.comap Subtype.val (cocompact (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `posOrthantAtTop`. -/
theorem posOrthantAtTop_def (n : ℕ) :
    posOrthantAtTop n = Filter.comap Subtype.val (cocompact (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Characterization of `posOrthantAtTop n` as the pullback of `atTop : Filter ℝ` along the
Euclidean norm `x ↦ ‖x.1‖`. -/
theorem posOrthantAtTop_eq_comap_norm (n : ℕ) :
    posOrthantAtTop n = Filter.comap (fun x : PosOrthant n ↦ ‖x.1‖) atTop := by
  have _ : ProperSpace (EuclideanSpace ℝ (Fin n)) :=
    FiniteDimensional.proper ℝ (EuclideanSpace ℝ (Fin n))
  rw [posOrthantAtTop_def, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, Filter.comap_comap]
  rfl

/-- Explicit norm characterization of membership in `posOrthantAtTop n`. -/
theorem mem_posOrthantAtTop_iff_norm {n : ℕ} {s : Set (PosOrthant n)} :
    s ∈ posOrthantAtTop n ↔ ∃ R : ℝ, ∀ x : PosOrthant n, R ≤ ‖x.1‖ → x ∈ s := by
  rw [posOrthantAtTop_eq_comap_norm, Filter.mem_comap]
  refine ⟨fun ⟨t, ht, hsub⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp ht
    exact ⟨R, fun x hx ↦ hsub (hR ‖x.1‖ hx)⟩
  · exact ⟨Set.Ici R, Filter.Ici_mem_atTop R, fun x hx ↦ hR x hx⟩

/-- For `[NeZero n]`, `posOrthantAtTop n` is proper (`NeBot`). -/
theorem posOrthantAtTop_neBot (n : ℕ) [NeZero n] : (posOrthantAtTop n).NeBot := by
  rw [posOrthantAtTop_eq_comap_norm]
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by positivity
  let x : PosOrthant n := ⟨WithLp.toLp 2 (fun _ ↦ r), fun _ ↦ hr_pos⟩
  have hnorm_ge : r ≤ ‖x.1‖ := by
    have h0 : r = |x.1 0| := by simp [x, abs_of_pos hr_pos]
    rw [h0]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 0
  exact ⟨x, hR ‖x.1‖ ((le_max_left R 0 |>.trans (by linarith)).trans hnorm_ge)⟩

/-- `posOrthantAtTop n` is countably generated. -/
theorem posOrthantAtTop_isCountablyGenerated (n : ℕ) :
    (posOrthantAtTop n).IsCountablyGenerated := by
  rw [posOrthantAtTop_eq_comap_norm]
  infer_instance

/-- Every affine map `x ↦ M x + b` with `M ∈ GL (Fin n) ℝ`, entrywise `M > 0`, and
`b ∈ PosOrthant n` preserves `posOrthantAtTop n`. -/
theorem tendsto_posOrthantAffine_posOrthantAtTop {n : ℕ} [NeZero n] (M : GL (Fin n) ℝ)
    (hM : ∀ i j : Fin n, 0 < (M : Matrix (Fin n) (Fin n) ℝ) i j) (b : PosOrthant n) :
    Tendsto (posOrthantAffine (M : Matrix (Fin n) (Fin n) ℝ) hM b)
      (posOrthantAtTop n) (posOrthantAtTop n) := by
  open scoped Matrix.Norms.L2Operator in
  rw [posOrthantAtTop_eq_comap_norm, Filter.tendsto_comap_iff, Filter.tendsto_atTop]
  intro R
  let A : Matrix (Fin n) (Fin n) ℝ := (M : Matrix (Fin n) (Fin n) ℝ)
  let Ainv : Matrix (Fin n) (Fin n) ℝ := ((M⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  rw [← posOrthantAtTop_eq_comap_norm, Filter.eventually_iff, mem_posOrthantAtTop_iff_norm]
  refine ⟨‖Ainv‖ * max R 0 + 1, fun x hx ↦ ?_⟩
  have h_id : Ainv * A = 1 := by
    change ((M⁻¹ * M : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    simp
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A.mulVec x.1.ofLp)
  have hx_eq : x.1 = (EuclideanSpace.equiv (Fin n) ℝ).symm (Ainv.mulVec y.ofLp) := by
    ext i
    change x.1.ofLp i = (Ainv.mulVec (A.mulVec x.1.ofLp)) i
    rw [Matrix.mulVec_mulVec, h_id, Matrix.one_mulVec]
  have hnorm_lin : ‖x.1‖ ≤ ‖Ainv‖ * ‖y‖ := by
    conv_lhs => rw [hx_eq]
    exact Ainv.l2_opNorm_mulVec y
  have hsolid : ‖y‖ ≤ ‖(posOrthantAffine A hM b x).1‖ := by
    refine HasSolidNorm.solid fun i ↦ ?_
    change |A.mulVec x.1.ofLp i| ≤ |A.mulVec x.1.ofLp i + b.1 i|
    have hAx_pos : 0 ≤ A.mulVec x.1.ofLp i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j).le (x.2 j).le
    have hsum_pos : 0 ≤ A.mulVec x.1.ofLp i + b.1 i := add_nonneg hAx_pos (b.2 i).le
    rw [abs_of_nonneg hAx_pos, abs_of_nonneg hsum_pos]
    exact le_add_of_nonneg_right (b.2 i).le
  have hbound : ‖x.1‖ ≤ ‖Ainv‖ * ‖(posOrthantAffine A hM b x).1‖ :=
    hnorm_lin.trans (mul_le_mul_of_nonneg_left hsolid (norm_nonneg Ainv))
  by_contra hlt
  have hle : ‖(posOrthantAffine A hM b x).1‖ ≤ max R 0 := (not_le.mp hlt).le.trans (le_max_left R 0)
  have hcontra := hbound.trans (mul_le_mul_of_nonneg_left hle (norm_nonneg Ainv))
  linarith

/-- Borel measurability of `u ↦ posOrthantAffine (A u) (b u) x` when `A : Ω → GL (Fin n) ℝ` and
`b : Ω → PosOrthant n` are Borel measurable. -/
theorem measurable_posOrthantAffine {Ω : Type*} {n : ℕ} [NeZero n] [MeasurableSpace Ω]
    [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) (x : PosOrthant n) :
    Measurable fun u : Ω ↦
      posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x := by
  have hmat : Measurable fun u : Ω ↦ (A u : Matrix (Fin n) (Fin n) ℝ) :=
    Units.continuous_val.measurable.comp hA_meas
  have hb_coord : ∀ i : Fin n, Measurable fun u : Ω ↦ (b u).1 i := fun i ↦
    (measurable_pi_apply i).comp
      ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp (measurable_subtype_coe.comp hb_meas))
  have hsum : ∀ i : Fin n,
      Measurable fun u : Ω ↦ ∑ j : Fin n, (A u : Matrix (Fin n) (Fin n) ℝ) i j * x.1 j := fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_iff.mp hmat i j).mul_const (x.1 j))
  have hvec : Measurable fun u : Ω ↦
      WithLp.toLp 2 fun i : Fin n ↦
        (∑ j : Fin n, (A u : Matrix (Fin n) (Fin n) ℝ) i j * x.1 j) + (b u).1 i :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (Measurable.of_eval (δ := Fin n) (X := fun _ ↦ ℝ) fun i ↦ (hsum i).add (hb_coord i))
  exact Measurable.subtype_mk hvec

private lemma posOrthant_counterexample_step (n : ℕ) [NeZero n]
    (hA_pos : ∀ (_ : Unit) (i j : Fin n),
      0 < ((1 + Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ)) i j) :
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
    let c₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
    let ones : PosOrthant n := ⟨c₁, fun _ ↦ zero_lt_one⟩
    let f : PosOrthant n → ℝ := fun y ↦ min 1 (2 * dist y.1 c₁)
    let x : ℕ → PosOrthant n := fun k ↦
      ⟨WithLp.toLp 2 (fun _ ↦ 1 / ((k : ℝ) + 1)), fun _ ↦ by positivity⟩
    Tendsto (fun k ↦ hausdorffTypeOp (fun (_ : Unit) (_ : PosOrthant n) ↦ (1 : ℝ))
      (fun u y ↦ posOrthantAffine (1 + J) (hA_pos u) ones y) (Measure.dirac ()) f (x k))
      atTop (𝓝 0) := by
  intro J c₁ ones f x
  have hstep : ∀ k : ℕ,
      hausdorffTypeOp (fun (_ : Unit) (_ : PosOrthant n) ↦ (1 : ℝ))
        (fun u y ↦ posOrthantAffine (1 + J) (hA_pos u) ones y) (Measure.dirac ()) f (x k) =
      min 1 (2 * (√(n : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1)))) := by
    intro k
    rw [hausdorffTypeOp_apply]
    simp only [smul_eq_mul, one_mul, integral_dirac]
    have hcoord : ∀ i : Fin n,
        (posOrthantAffine (1 + J) (hA_pos ()) ones (x k)).1 i - c₁ i =
          ((n : ℝ) + 1) / ((k : ℝ) + 1) := by
      intro i
      rw [posOrthantAffine_apply]
      have hsum : (∑ j : Fin n, ((1 + J : Matrix (Fin n) (Fin n) ℝ) i j) * (x k).1 j) =
          ((n : ℝ) + 1) / ((k : ℝ) + 1) := by
        change (∑ j : Fin n, ((1 + J : Matrix (Fin n) (Fin n) ℝ) i j) *
          (1 / ((k : ℝ) + 1))) = _
        simp only [Matrix.add_apply, Matrix.one_apply, J, Matrix.of_apply, add_mul, one_mul,
          ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hsum]
      simp [ones, c₁]
    have hdist : dist (posOrthantAffine (1 + J) (hA_pos ()) ones (x k)).1 c₁ =
        √(n : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1)) := by
      rw [EuclideanSpace.dist_eq]
      simp_rw [Real.dist_eq, hcoord]
      have hpos : 0 < ((n : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg n), abs_of_pos hpos, Real.sqrt_sq hpos.le]
    simp only [f, hdist]
  have hlim_zero : Tendsto (fun k : ℕ ↦
      min 1 (2 * (√(n : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1))))) atTop (𝓝 0) := by
    have hfrac : Tendsto (fun k : ℕ ↦
        2 * (√(n : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * (√(n : ℝ) * ((n : ℝ) + 1)))
      rw [mul_zero] at h1
      have heq : (fun k : ℕ ↦ 2 * (√(n : ℝ) * ((n : ℝ) + 1)) * (1 / ((k : ℝ) + 1))) =
          (fun k : ℕ ↦ 2 * (√(n : ℝ) * (((n : ℝ) + 1) / ((k : ℝ) + 1)))) := by
        ext k
        ring
      rwa [heq] at h1
    have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hfrac
    rwa [min_eq_right zero_le_one] at hmin
  exact hlim_zero.congr fun k ↦ (hstep k).symm

/-- Counterexample refuting the literal `\mathbb{R}^n_{>0}` Corollary when `x → +∞` is taken as
`cocompact (PosOrthant n)` (the subspace cocompact filter of `(0, +∞)^n`): for every `n ≥ 1`,
with `Ω = Unit`, `μ = dirac ()`, `Φ ≡ 1`, `A () = 1 + J` (invertible with all entries `≥ 1 > 0`),
`b () = (1, ..., 1)`, `x k = (1 / (k + 1), ..., 1 / (k + 1))`, and `f y = min 1 (2 * dist y 1)`,
every assumption of the corollary holds, `x k → ∞` in `cocompact (PosOrthant n)`, and
`Tendsto f (cocompact (PosOrthant n)) (𝓝 1)`, yet `(H f)(x k) → 0 ≠ 1` and
`¬ Tendsto (H f) (cocompact (PosOrthant n)) (𝓝 1)`. -/
theorem counterexample_posOrthant_cocompact (n : ℕ) [NeZero n] :
    let Ω := Unit
    let μ : Measure Ω := Measure.dirac ()
    let _ : MeasurableSpace (GL (Fin n) ℝ) := borel (GL (Fin n) ℝ)
    have _ : BorelSpace (GL (Fin n) ℝ) := ⟨rfl⟩
    ∃ (A : Ω → GL (Fin n) ℝ)
      (hA_pos : ∀ u i j, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
      (b : Ω → PosOrthant n) (f : PosOrthant n → ℝ) (x : ℕ → PosOrthant n),
      let Φ : Ω → PosOrthant n → ℝ := fun _ _ ↦ 1
      let Aop : Ω → PosOrthant n → PosOrthant n :=
        fun u y ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) y
      IsFiniteMeasure μ ∧ SigmaFinite μ ∧ Measurable A ∧ Measurable b ∧
        (∀ y, AEStronglyMeasurable (fun u ↦ Φ u y) μ) ∧
        HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ (cocompact (PosOrthant n)) ∧
        HasHausdorffCondIII Φ μ ∧
        Tendsto (fun y ↦ ∫ u, Φ u y ∂μ) (cocompact (PosOrthant n)) (𝓝 1) ∧
        (∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) ∧ Continuous f ∧ Measurable f ∧
        Tendsto x atTop (cocompact (PosOrthant n)) ∧
        Tendsto f (cocompact (PosOrthant n)) (𝓝 1) ∧
        Tendsto (fun k ↦ hausdorffTypeOp Φ Aop μ f (x k)) atTop (𝓝 0) ∧
        ¬ Tendsto (fun k ↦ hausdorffTypeOp Φ Aop μ f (x k)) atTop (𝓝 1) ∧
        ¬ Tendsto (hausdorffTypeOp Φ Aop μ f) (cocompact (PosOrthant n)) (𝓝 1) := by
  intro Ω μ mGL hBGL
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + J
  let c : ℝ := 1 / ((n : ℝ) + 1)
  let N : Matrix (Fin n) (Fin n) ℝ := 1 - c • J
  have hJJ : J * J = (n : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hc_eq : 1 - c - c * (n : ℝ) = 0 := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [c]
    field_simp
    ring
  have hMN : M * N = 1 := by
    dsimp only [M, N]
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.mul_smul, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, J, Matrix.of_apply]
    linarith [hc_eq]
  have hNM : N * M = 1 := by
    dsimp only [M, N]
    rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Matrix.smul_mul, hJJ, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, J, Matrix.of_apply]
    linarith [hc_eq]
  let gM : GL (Fin n) ℝ := ⟨M, N, hMN, hNM⟩
  let A : Ω → GL (Fin n) ℝ := fun _ ↦ gM
  have hA_pos : ∀ u i j, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j := fun _ i j ↦ by
    change 0 < (1 + J : Matrix (Fin n) (Fin n) ℝ) i j
    simp only [Matrix.add_apply, Matrix.one_apply, J, Matrix.of_apply]
    split_ifs <;> norm_num
  let c₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  let ones : PosOrthant n := ⟨c₁, fun _ ↦ zero_lt_one⟩
  let b : Ω → PosOrthant n := fun _ ↦ ones
  let f : PosOrthant n → ℝ := fun y ↦ min 1 (2 * dist y.1 c₁)
  let x : ℕ → PosOrthant n := fun k ↦
    ⟨WithLp.toLp 2 (fun _ ↦ 1 / ((k : ℝ) + 1)), fun _ ↦ by positivity⟩
  have hlim0 := posOrthant_counterexample_step n hA_pos
  have hxt : Tendsto x atTop (cocompact (PosOrthant n)) := by
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · let K0 : Set ℝ := (fun y : PosOrthant n ↦ y.1 0) '' K
      have hK0_comp : IsCompact K0 :=
        hK.image ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
      obtain ⟨m, ⟨y₀, _, rfl⟩, hm_le⟩ := hK0_comp.exists_isLeast (hKne.image _)
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (y₀.2 0)
      rw [eventually_atTop]
      refine ⟨N₀, fun k hk hkK ↦ ?_⟩
      have hle := hm_le ⟨x k, hkK, rfl⟩
      have hlt : 1 / ((k : ℝ) + 1) < y₀.1 0 :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt
          hN₀
      linarith
  refine ⟨A, hA_pos, b, f, x, inferInstance, inferInstance, measurable_const, measurable_const,
    fun _ ↦ aestronglyMeasurable_const, ?_, hasHausdorffCondII_of_isFiniteMeasure _ _,
    hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by norm_num⟩, ?_, ?_, ?_, ?_, hxt, ?_, hlim0,
    fun h1 ↦ zero_ne_one (tendsto_nhds_unique hlim0 h1),
    fun hcov ↦ zero_ne_one (tendsto_nhds_unique hlim0 (hcov.comp hxt))⟩
  · refine ⟨?_, (hasHausdorffCondIb_iff_exists _).mpr fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩⟩
    rw [hasHausdorffCondIa_iff]
    simp only [eNorm_one, lintegral_const, measure_univ, mul_one]
    exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top
  · simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one]
    exact tendsto_const_nhds
  · refine ⟨1, fun y ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left 1 _
  · exact continuous_const.min (continuous_const.mul (continuous_subtype_val.dist continuous_const))
  · exact (continuous_const.min (continuous_const.mul
      (continuous_subtype_val.dist continuous_const))).measurable
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let K : Set (PosOrthant n) := Subtype.val ⁻¹' Metric.closedBall c₁ (1 / 2)
    have hK_sub : Metric.closedBall c₁ (1 / 2) ⊆ Set.range (Subtype.val : PosOrthant n → _) := by
      intro z hz
      refine ⟨⟨z, fun i ↦ ?_⟩, rfl⟩
      have hdist : dist (z i) (c₁ i) ≤ dist z c₁ := PiLp.dist_apply_le z c₁ i
      have hle : |z i - 1| ≤ 1 / 2 := by simpa [c₁, Real.dist_eq] using hdist.trans hz
      linarith [(abs_le.mp hle).1]
    have _ : ProperSpace (EuclideanSpace ℝ (Fin n)) :=
      FiniteDimensional.proper ℝ (EuclideanSpace ℝ (Fin n))
    have hK_comp : IsCompact K :=
      (IsEmbedding.subtypeVal.isCompact_preimage_iff hK_sub).mpr (isCompact_closedBall c₁ (1 / 2))
    filter_upwards [hK_comp.compl_mem_cocompact] with y hy
    have hgt : 1 / 2 < dist y.1 c₁ := by
      by_contra hle
      exact hy (not_lt.mp hle)
    have hf_one : f y = 1 := min_eq_left (by linarith)
    simpa [hf_one] using hε

/-- Repaired positive-orthant affine matrix regularity theorem (`IsRegularHausdorff` along
`posOrthantAtTop n` for `n ≥ 1`). -/
theorem posOrthant_affine_isRegular {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n] [MeasurableSpace Ω]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ}
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    (b : Ω → PosOrthant n) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1)) :
    IsRegularHausdorff Φ
      (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x)
      μ (posOrthantAtTop n) (posOrthantAtTop n) V := by
  have _ := posOrthantAtTop_isCountablyGenerated n
  rw [isRegularHausdorff_iff]
  intro f hf_bdd hf_meas l hfl
  exact tendsto_hausdorffTypeOp_of_ae_tendsto hΦ_meas hi_a hi_b hii hiii hiv hf_bdd hf_meas
    (ae_of_all _ fun u ↦ hfl.comp (tendsto_posOrthantAffine_posOrthantAtTop (A u) (hA_pos u) (b u)))

/-- Strongly measurable specialization of `posOrthant_affine_isRegular` using Borel measurability
of `A : Ω → GL (Fin n) ℝ` and `b : Ω → PosOrthant n`. -/
theorem posOrthant_affine_tendsto_of_stronglyMeasurable {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1))
    {f : PosOrthant n → V} (hf_bdd : ∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C)
    (hf_sm : StronglyMeasurable f) {l : V} (hfl : Tendsto f (posOrthantAtTop n) (𝓝 l)) :
    Tendsto (hausdorffTypeOp Φ
      (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
      (posOrthantAtTop n) (𝓝 l) := by
  have hreg := posOrthant_affine_isRegular (V := V) hA_pos b hΦ_meas hi_a hi_b hii hiii hiv
  refine hreg f hf_bdd (fun x ↦ ?_) l hfl
  have hm := measurable_posOrthantAffine hA_meas hA_pos hb_meas x
  exact (hf_sm.comp_measurable hm).aestronglyMeasurable

/-- Borel-measurable specialization of `posOrthant_affine_isRegular` for second-countable target
Banach spaces `V`. -/
theorem posOrthant_affine_tendsto_of_measurable {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
    {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1))
    {f : PosOrthant n → V} (hf_bdd : ∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C)
    (hf_meas : Measurable f) {l : V} (hfl : Tendsto f (posOrthantAtTop n) (𝓝 l)) :
    Tendsto (hausdorffTypeOp Φ
      (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
      (posOrthantAtTop n) (𝓝 l) :=
  posOrthant_affine_tendsto_of_stronglyMeasurable hA_meas hA_pos hb_meas hΦ_meas hi_a hi_b hii hiii
    hiv hf_bdd hf_meas.stronglyMeasurable hfl

/-- Repaired positive-orthant regularity equivalence for any fixed nontrivial Banach space `V`. -/
theorem posOrthant_affine_isRegular_iff_of_nontrivial {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
    [CompleteSpace V] [Nontrivial V] {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ}
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    (b : Ω → PosOrthant n) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ) :
    IsRegularHausdorff Φ
        (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x)
        μ (posOrthantAtTop n) (posOrthantAtTop n) V ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1) := by
  have _ := posOrthantAtTop_neBot n
  exact ⟨fun hreg ↦ hreg.tendsto_integral_one,
    fun hiv ↦ posOrthant_affine_isRegular hA_pos b hΦ_meas hi_a hi_b hii hiii hiv⟩

universe u_p in
/-- Repaired positive-orthant regularity equivalence across all Banach spaces `V`. -/
theorem posOrthant_affine_isRegular_iff {Ω : Type*} {𝕜 : Type u_p} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [RCLike 𝕜] {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ}
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    (b : Ω → PosOrthant n) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_p) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularHausdorff Φ
        (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x)
        μ (posOrthantAtTop n) (posOrthantAtTop n) V) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1) := by
  have _ := posOrthantAtTop_neBot n
  exact ⟨fun h ↦ (h 𝕜).tendsto_integral_one,
    fun hiv V _ _ _ _ ↦ posOrthant_affine_isRegular (V := V) hA_pos b hΦ_meas hi_a hi_b hii hiii
      hiv⟩

/-- Sequential characterization of convergence along `posOrthantAtTop n`: a map
`g : PosOrthant n → E` tends to `l` along `posOrthantAtTop n` iff `g (x k) → l` for every
sequence `x : ℕ → PosOrthant n` with `‖(x k).1‖ → +∞`. -/
theorem tendsto_posOrthantAtTop_iff_seq {E : Type*} [TopologicalSpace E] {n : ℕ}
    {g : PosOrthant n → E} {l : E} :
    Tendsto g (posOrthantAtTop n) (𝓝 l) ↔
      ∀ x : ℕ → PosOrthant n, Tendsto (fun k ↦ ‖(x k).1‖) atTop atTop →
        Tendsto (g ∘ x) atTop (𝓝 l) := by
  have _ := posOrthantAtTop_isCountablyGenerated n
  rw [posOrthantAtTop_eq_comap_norm, tendsto_iff_seq_tendsto]
  refine forall_congr' fun x ↦ ?_
  rw [Filter.tendsto_comap_iff]
  rfl

private lemma tendsto_integral_one_of_const_smul {Ω S 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {g : Ω → S → 𝕜} {μ : Measure Ω} {F : Filter S} {l : V} (hl : l ≠ 0)
    (hconst : Tendsto (fun x ↦ (∫ u, g u x ∂μ) • l) F (𝓝 l)) :
    Tendsto (fun x ↦ ∫ u, g u x ∂μ) F (𝓝 1) := by
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hzero : Tendsto (fun x ↦ ‖(∫ u, g u x ∂μ - 1) • l‖) F (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp hconst).congr fun x ↦ ?_
    rw [dist_eq_norm, sub_smul, one_smul]
  have hnorm_tend : Tendsto (fun x ↦ ‖∫ u, g u x ∂μ - 1‖) F (𝓝 0) := by
    have hdiv := hzero.div_const ‖l‖
    simp only [norm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne', zero_div] at hdiv
    exact hdiv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

/-- Borel/strongly-measurable positive-orthant regularity equivalence for any fixed nontrivial
Banach space `V`. -/
theorem posOrthant_affine_tendsto_iff_of_nontrivial {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [Nontrivial V] {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (f : PosOrthant n → V), (∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C) →
        StronglyMeasurable f → ∀ l : V, Tendsto f (posOrthantAtTop n) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ
          (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
          (posOrthantAtTop n) (𝓝 l)) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1) := by
  have _ := posOrthantAtTop_neBot n
  refine ⟨fun hreg ↦ ?_, fun hiv f hf_bdd hf_sm l hfl ↦
    posOrthant_affine_tendsto_of_stronglyMeasurable hA_meas hA_pos hb_meas hΦ_meas hi_a hi_b hii
      hiii hiv hf_bdd hf_sm hfl⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩ stronglyMeasurable_const l
    tendsto_const_nhds
  exact tendsto_integral_one_of_const_smul hl
    (hconst.congr fun x ↦ hausdorffTypeOp_const Φ _ μ l x)

universe u_pm in
/-- Borel/strongly-measurable positive-orthant regularity equivalence across all Banach spaces
`V`. -/
theorem posOrthant_affine_tendsto_iff {Ω : Type*} {𝕜 : Type u_pm} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [RCLike 𝕜] {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_pm) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
        (f : PosOrthant n → V), (∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C) →
        StronglyMeasurable f → ∀ l : V, Tendsto f (posOrthantAtTop n) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ
          (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
          (posOrthantAtTop n) (𝓝 l)) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1) :=
  ⟨fun h ↦ (posOrthant_affine_tendsto_iff_of_nontrivial (V := 𝕜) hA_meas hA_pos hb_meas hΦ_meas
      hi_a hi_b hii hiii).mp (h 𝕜),
    fun hiv _V _ _ _ _ _f hf_bdd hf_sm _l hfl ↦
      posOrthant_affine_tendsto_of_stronglyMeasurable hA_meas hA_pos hb_meas hΦ_meas hi_a hi_b hii
        hiii hiv hf_bdd hf_sm hfl⟩

/-- Borel-measurable positive-orthant regularity equivalence for any second-countable nontrivial
Banach space `V`, showing equivalence with both the filter normalization along
`posOrthantAtTop n` and the sequential normalization along all sequences `x : ℕ → PosOrthant n`
with `‖(x k).1‖ → +∞`. -/
theorem posOrthant_affine_tendsto_measurable_iff_of_nontrivial {Ω 𝕜 V : Type*} {n : ℕ} [NeZero n]
    [MeasurableSpace Ω] [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V] [Nontrivial V]
    {Φ : Ω → PosOrthant n → 𝕜} {A : Ω → GL (Fin n) ℝ} (hA_meas : Measurable A)
    (hA_pos : ∀ u : Ω, ∀ i j : Fin n, 0 < (A u : Matrix (Fin n) (Fin n) ℝ) i j)
    {b : Ω → PosOrthant n} (hb_meas : Measurable b) {μ : Measure Ω}
    (hΦ_meas : ∀ x : PosOrthant n, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (posOrthantAtTop n)) (hiii : HasHausdorffCondIII Φ μ) :
    ((∀ (f : PosOrthant n → V), (∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C) →
        Measurable f → ∀ l : V, Tendsto f (posOrthantAtTop n) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ
          (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
          (posOrthantAtTop n) (𝓝 l)) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1)) ∧
    ((∀ (f : PosOrthant n → V), (∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C) →
        Measurable f → ∀ l : V, Tendsto f (posOrthantAtTop n) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ
          (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
          (posOrthantAtTop n) (𝓝 l)) ↔
      ∀ x : ℕ → PosOrthant n, Tendsto (fun k ↦ ‖(x k).1‖) atTop atTop →
        Tendsto (fun k ↦ ∫ u, Φ u (x k) ∂μ) atTop (𝓝 1)) := by
  have _ := posOrthantAtTop_neBot n
  have hiff1 :
      (∀ (f : PosOrthant n → V), (∃ C : ℝ, ∀ y : PosOrthant n, ‖f y‖ ≤ C) →
          Measurable f → ∀ l : V, Tendsto f (posOrthantAtTop n) (𝓝 l) →
          Tendsto (hausdorffTypeOp Φ
            (fun u x ↦ posOrthantAffine (A u : Matrix (Fin n) (Fin n) ℝ) (hA_pos u) (b u) x) μ f)
            (posOrthantAtTop n) (𝓝 l)) ↔
        Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop n) (𝓝 1) := by
    refine ⟨fun hreg ↦ ?_, fun hiv f hf_bdd hf_meas l hfl ↦
      posOrthant_affine_tendsto_of_measurable hA_meas hA_pos hb_meas hΦ_meas hi_a hi_b hii hiii
        hiv hf_bdd hf_meas hfl⟩
    obtain ⟨l, hl⟩ := exists_ne (0 : V)
    have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩ measurable_const l tendsto_const_nhds
    exact tendsto_integral_one_of_const_smul hl
      (hconst.congr fun x ↦ hausdorffTypeOp_const Φ _ μ l x)
  exact ⟨hiff1, hiff1.trans tendsto_posOrthantAtTop_iff_seq⟩

/-- Non-degenerate positive joint-hypothesis witness for the positive-orthant affine matrix
regularity corollary: for `n = 2`, `Ω = Set.Icc (1 : ℝ) 2` with Lebesgue probability measure
`μ = Measure.comap Subtype.val volume`, non-constant Borel measurable `A : Ω → GL (Fin 2) ℝ` given
by `!![u.1 + 1, 1; 1, u.1 + 1]`, non-constant Borel measurable `b u = (u.1, u.1)`, and `Φ ≡ 1`,
every hypothesis of `posOrthant_affine_tendsto_measurable_iff_of_nontrivial` holds, yielding
regularity along `posOrthantAtTop 2` for every bounded Borel measurable `f : PosOrthant 2 → ℝ`. -/
theorem posOrthant_affine_nontrivial_witness :
    let Ω := Set.Icc (1 : ℝ) 2
    let μ : Measure Ω := Measure.comap Subtype.val volume
    let _ : MeasurableSpace (GL (Fin 2) ℝ) := borel (GL (Fin 2) ℝ)
    have _ : BorelSpace (GL (Fin 2) ℝ) := ⟨rfl⟩
    let M : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ !![u.1 + 1, 1; 1, u.1 + 1]
    let N : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
      (u.1 * (u.1 + 2))⁻¹ • !![u.1 + 1, -1; -1, u.1 + 1]
    have hMN : ∀ u : Ω, M u * N u = 1 := fun u ↦ by
      have hu1 : (0 : ℝ) < u.1 := lt_of_lt_of_le zero_lt_one u.2.1
      have hu2 : (0 : ℝ) < u.1 + 2 := by linarith
      have hu : u.1 * (u.1 + 2) ≠ 0 := mul_ne_zero hu1.ne' hu2.ne'
      rw [Matrix.mul_smul, inv_smul_eq_iff₀ hu]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hNM : ∀ u : Ω, N u * M u = 1 := fun u ↦ by
      have hu1 : (0 : ℝ) < u.1 := lt_of_lt_of_le zero_lt_one u.2.1
      have hu2 : (0 : ℝ) < u.1 + 2 := by linarith
      have hu : u.1 * (u.1 + 2) ≠ 0 := mul_ne_zero hu1.ne' hu2.ne'
      rw [Matrix.smul_mul, inv_smul_eq_iff₀ hu]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    let A : Ω → GL (Fin 2) ℝ := fun u ↦ ⟨M u, N u, hMN u, hNM u⟩
    have hA_pos : ∀ u : Ω, ∀ i j : Fin 2, 0 < (A u : Matrix (Fin 2) (Fin 2) ℝ) i j :=
      fun u i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [A, M] <;> linarith [u.2.1]
    let b : Ω → PosOrthant 2 := fun u ↦
      ⟨WithLp.toLp 2 (fun _ ↦ u.1), fun _ ↦ by linarith [u.2.1]⟩
    let Φ : Ω → PosOrthant 2 → ℝ := fun _ _ ↦ 1
    let Aop : Ω → PosOrthant 2 → PosOrthant 2 :=
      fun u x ↦ posOrthantAffine (A u : Matrix (Fin 2) (Fin 2) ℝ) (hA_pos u) (b u) x
    IsProbabilityMeasure μ ∧ SigmaFinite μ ∧ Measurable A ∧ Measurable b ∧
      (∀ x : PosOrthant 2, AEStronglyMeasurable (fun u ↦ Φ u x) μ) ∧
      HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ (posOrthantAtTop 2) ∧
      HasHausdorffCondIII Φ μ ∧ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop 2) (𝓝 1) ∧
      A ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ A ⟨2, ⟨by norm_num, le_rfl⟩⟩ ∧
      b ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ b ⟨2, ⟨by norm_num, le_rfl⟩⟩ ∧
      ∀ (f : PosOrthant 2 → ℝ), (∃ C : ℝ, ∀ y : PosOrthant 2, ‖f y‖ ≤ C) →
        Measurable f → ∀ l : ℝ, Tendsto f (posOrthantAtTop 2) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ Aop μ f) (posOrthantAtTop 2) (𝓝 l) := by
  intro Ω μ mGL hBGL M N hMN hNM A hA_pos b Φ Aop
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hM_cont : Continuous M := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_subtype_val.add continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_subtype_val.add continuous_const
  have hN_cont : Continuous N := by
    have hne : ∀ u : Ω, u.1 * (u.1 + 2) ≠ 0 := fun u ↦ by
      have hu1 : (0 : ℝ) < u.1 := lt_of_lt_of_le zero_lt_one u.2.1
      have hu2 : (0 : ℝ) < u.1 + 2 := by linarith
      exact mul_ne_zero hu1.ne' hu2.ne'
    have hinv_cont : Continuous fun u : Ω ↦ (u.1 * (u.1 + 2))⁻¹ :=
      Continuous.inv₀
        (continuous_subtype_val.mul (continuous_subtype_val.add continuous_const)) hne
    have hmat_cont : Continuous fun u : Ω ↦ (!![u.1 + 1, -1; -1, u.1 + 1] : Matrix _ _ ℝ) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · exact continuous_subtype_val.add continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_subtype_val.add continuous_const
    exact hinv_cont.smul hmat_cont
  have hA_cont : Continuous A := by
    rw [Units.continuous_iff]
    exact ⟨hM_cont, hN_cont⟩
  have hb_cont : Continuous b := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_subtype_val)
  have hΦ_meas : ∀ x : PosOrthant 2, AEStronglyMeasurable (fun u ↦ Φ u x) μ :=
    fun _ ↦ aestronglyMeasurable_const
  have hia : HasHausdorffCondIa Φ μ := by
    rw [hasHausdorffCondIa_iff]
    simp only [Φ, eNorm_one, lintegral_const, measure_univ, mul_one]
    exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top
  have hib : HasHausdorffCondIb Φ :=
    (hasHausdorffCondIb_iff_exists Φ).mpr fun _ ↦ ⟨1, fun _ ↦ by simp [Φ]⟩
  have hii : HasHausdorffCondII Φ μ (posOrthantAtTop 2) :=
    hasHausdorffCondII_of_isFiniteMeasure Φ (posOrthantAtTop 2)
  have hiii : HasHausdorffCondIII Φ μ := hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp [Φ]⟩
  have hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (posOrthantAtTop 2) (𝓝 1) := by
    simp only [Φ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact tendsto_const_nhds
  have hAne : A ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ A ⟨2, ⟨by norm_num, le_rfl⟩⟩ := by
    intro heq
    have h00 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) heq
    simp [A, M] at h00
  have hbne : b ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ b ⟨2, ⟨by norm_num, le_rfl⟩⟩ := by
    intro heq
    have h0 := congrArg (fun y : PosOrthant 2 ↦ y.1 0) heq
    simp [b] at h0
  refine ⟨hprob, inferInstance, hA_cont.measurable, hb_cont.measurable, hΦ_meas, ⟨hia, hib⟩, hii,
    hiii, hiv, hAne, hbne, fun f hf_bdd hf_meas l hfl ↦ ?_⟩
  exact posOrthant_affine_tendsto_of_measurable hA_cont.measurable hA_pos hb_cont.measurable
    hΦ_meas hia hib hii hiii hiv hf_bdd hf_meas hfl

end PositiveOrthantAffine

end Papers.arxiv_2508_01452
