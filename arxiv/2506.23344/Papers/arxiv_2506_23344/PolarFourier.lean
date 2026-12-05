module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Paulina Sepúlveda,
   "Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial
   Differential Equations", arXiv:2506.23344 (v1), https://arxiv.org/abs/2506.23344v1. Original
   paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23344.PlanarBases
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar Fourier Basis and Polar Singularity Analysis

Formalizes the polar coordinate map, literal and reduced polar Fourier bases, zero-root
non-vanishing analysis, polar `X`-shape root locus, and polar concentric semicircle benchmark
from Difeng Cai and Paulina Sepúlveda, *Data-Driven Self-Supervised Learning for the Discovery of
Solution Singularity for Partial Differential Equations* (`arXiv:2506.23344v1`), proved under
standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2506_23344`:
* Polar coordinates: `polarToCartesian`, `norm_polarToCartesian`, `norm_polarToCartesian_of_nonneg`,
  `polarRadius`, `polarAngle`, `polarToCartesian_polarRadius_polarAngle`,
  `polarRadius_polarToCartesian_of_nonneg`, `polarAngle_polarToCartesian`.
* Literal polar Fourier basis & counterexample: `literalPolarFourierEval`,
  `literalPolarIndexEquiv`, `literalPolarFourierBasis`, `literalPolarPack`,
  `detectionFun_literalPolarFourierBasis_eq`,
  `exists_unitSphere_literalPolarFourier_identically_zero`.
* Reduced polar Fourier basis & non-vanishing: `reducedPolarFourierDim`,
  `instNeZeroReducedPolarFourierDim`, `reducedPolarIndexEquiv`, `reducedPolarFourierEval`,
  `reducedPolarFourierBasis`, `detectionFun_reducedPolarFourierBasis_eq`,
  `exists_polar_ne_zero_of_mem_unitSphere`, `reducedPolarFourier_ne_zero_of_mem_unitSphere`.
* Polar `X`-shape root locus & witnesses: `polarXShapeFun`,
  `polarXShape_counterexample_three_pi_div_four`, `polarXShapeFun_eq_zero_iff_Ioc`,
  `polarXShapeFun_cartesian_iff`, `polarXShapeUnitCoeffs`, `polarXShapeUnitCoeffs_mem_unitSphere`,
  `singularitySet_polarXShapeUnitCoeffs`.
* Polar concentric semicircles: `polarSemicircleUnitCoeffs`,
  `polarSemicircleUnitCoeffs_mem_unitSphere`, `polarSemicircleUnitCoeffs_three_digit_bounds`,
  `detectionFun_polarSemicircleUnitCoeffs_eq`, `singularitySet_polarSemicircleUnitCoeffs`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Real
open Function Metric Set

namespace Papers.arxiv_2506_23344

/-! ### Polar Coordinates in `ℝ²` -/

/-- Polar-to-Cartesian coordinate map `(r, θ) ↦ (r cos θ, r sin θ)` in `ℝ²`. -/
noncomputable def polarToCartesian (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

theorem polarToCartesian_def (r θ : ℝ) :
    polarToCartesian r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := rfl

@[simp, grind =] theorem polarToCartesian_apply_zero (r θ : ℝ) :
    (polarToCartesian r θ).ofLp 0 = r * Real.cos θ := rfl

@[simp, grind =] theorem polarToCartesian_apply_one (r θ : ℝ) :
    (polarToCartesian r θ).ofLp 1 = r * Real.sin θ := rfl

/-- Euclidean norm of `polarToCartesian r θ`: `‖polarToCartesian r θ‖ = |r|`. -/
theorem norm_polarToCartesian (r θ : ℝ) : ‖polarToCartesian r θ‖ = |r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [polarToCartesian_apply_zero, polarToCartesian_apply_one]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = |r| ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, sq_abs]

/-- For `0 ≤ r`, `‖polarToCartesian r θ‖ = r`. -/
theorem norm_polarToCartesian_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarToCartesian r θ‖ = r := by
  rw [norm_polarToCartesian, abs_of_nonneg hr]

/-- Polar radius `r(x) = ‖x‖` of `x ∈ ℝ²`. -/
noncomputable def polarRadius (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖

theorem polarRadius_def (x : EuclideanSpace ℝ (Fin 2)) : polarRadius x = ‖x‖ := rfl

/-- Polar angle `θ(x) = Complex.arg (x₀ + i x₁) ∈ (-π, π]` of `x ∈ ℝ²`. -/
noncomputable def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ⟨x.ofLp 0, x.ofLp 1⟩

theorem polarAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle x = Complex.arg ⟨x.ofLp 0, x.ofLp 1⟩ := rfl

/-- Polar reconstruction identity `polarToCartesian (polarRadius x) (polarAngle x) = x`. -/
@[simp] theorem polarToCartesian_polarRadius_polarAngle (x : EuclideanSpace ℝ (Fin 2)) :
    polarToCartesian (polarRadius x) (polarAngle x) = x := by
  let z : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  have hz_norm : ‖z‖ = polarRadius x := by
    rw [polarRadius_def]; exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp hz_sq
  ext i; fin_cases i
  · change polarRadius x * Real.cos (Complex.arg z) = x.ofLp 0
    rw [← hz_norm, Complex.norm_mul_cos_arg z]
  · change polarRadius x * Real.sin (Complex.arg z) = x.ofLp 1
    rw [← hz_norm, Complex.norm_mul_sin_arg z]

@[simp] theorem polarRadius_polarToCartesian_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarRadius (polarToCartesian r θ) = r :=
  norm_polarToCartesian_of_nonneg hr θ

@[simp] theorem polarAngle_polarToCartesian {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    polarAngle (polarToCartesian r θ) = θ := by
  rw [polarAngle_def]
  have hz : (⟨(polarToCartesian r θ).ofLp 0, (polarToCartesian r θ).ofLp 1⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hz]; exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

/-! ### Literal Polar Fourier Basis and Zero-Root Counterexample -/

/-- Literal polar Fourier evaluation
`∑ j ≤ J, ∑ m ≤ M, (a_{j,m} r^j cos(m θ) + b_{j,m} r^j sin(m θ))`. -/
noncomputable def literalPolarFourierEval (J M : ℕ) (a b : Fin (J + 1) → Fin (M + 1) → ℝ)
    (r θ : ℝ) : ℝ :=
  ∑ j : Fin (J + 1), ∑ m : Fin (M + 1),
    (a j m * r ^ j.val * Real.cos (m.val * θ) + b j m * r ^ j.val * Real.sin (m.val * θ))

theorem literalPolarFourierEval_def (J M : ℕ) (a b : Fin (J + 1) → Fin (M + 1) → ℝ) (r θ : ℝ) :
    literalPolarFourierEval J M a b r θ =
      ∑ j : Fin (J + 1), ∑ m : Fin (M + 1),
        (a j m * r ^ j.val * Real.cos (m.val * θ) + b j m * r ^ j.val * Real.sin (m.val * θ)) := rfl

/-- Indexing equivalence `Fin 2 × Fin (J + 1) × Fin (M + 1) ≃ Fin (2 * (J + 1) * (M + 1))`. -/
def literalPolarIndexEquiv (J M : ℕ) :
    Fin 2 × Fin (J + 1) × Fin (M + 1) ≃ Fin (2 * (J + 1) * (M + 1)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (mul_assoc 2 (J + 1) (M + 1)).symm))

/-- Literal Cartesian realization of the unreduced polar Fourier basis on `ℝ²`. -/
noncomputable def literalPolarFourierBasis (J M : ℕ) (k : Fin (2 * (J + 1) * (M + 1)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match (literalPolarIndexEquiv J M).symm k with
  | (0, j, m) => polarRadius x ^ j.val * Real.cos (m.val * polarAngle x)
  | (1, j, m) => polarRadius x ^ j.val * Real.sin (m.val * polarAngle x)

/-- Packs `a, b : Fin (J + 1) → Fin (M + 1) → ℝ` into `ℝ^{2(J+1)(M+1)}`. -/
noncomputable def literalPolarPack (J M : ℕ) (a b : Fin (J + 1) → Fin (M + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (J + 1) * (M + 1))) :=
  WithLp.toLp 2 fun k ↦
    match (literalPolarIndexEquiv J M).symm k with
    | (0, j, m) => a j m
    | (1, j, m) => b j m

/-- Evaluation of `detectionFun (literalPolarFourierBasis J M) (literalPolarPack J M a b)`. -/
theorem detectionFun_literalPolarFourierBasis_eq (J M : ℕ)
    (a b : Fin (J + 1) → Fin (M + 1) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (literalPolarFourierBasis J M) (literalPolarPack J M a b) x =
      literalPolarFourierEval J M a b (polarRadius x) (polarAngle x) := by
  rw [detectionFun_def, literalPolarFourierEval_def, ← (literalPolarIndexEquiv J M).sum_comp]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [literalPolarPack, literalPolarFourierBasis, Equiv.symm_apply_apply]; ring

/-- **Counterexample (literal polar Fourier zero-root pathology)**: setting `b_{0,0} = 1`
and all other entries `0` yields `c₀ ∈ Metric.sphere 0 1` whose detection function vanishes
identically on `ℝ²`, predicting all of `closure Ω` as singular with `type1Loss = 0`. -/
theorem exists_unitSphere_literalPolarFourier_identically_zero (J M : ℕ) :
    ∃ c₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (J + 1) * (M + 1)))) 1,
      (∀ x : EuclideanSpace ℝ (Fin 2), detectionFun (literalPolarFourierBasis J M) c₀ x = 0) ∧
      (∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
        singularitySet Ω (detectionFun (literalPolarFourierBasis J M) c₀) = closure Ω) ∧
      (∀ (σ : ℝ) (X : Finset (EuclideanSpace ℝ (Fin 2))),
        type1Loss (literalPolarFourierBasis J M) σ X c₀ = 0) := by
  let a : Fin (J + 1) → Fin (M + 1) → ℝ := fun _ _ ↦ 0
  let b : Fin (J + 1) → Fin (M + 1) → ℝ := fun j m ↦ if j = 0 ∧ m = 0 then 1 else 0
  let c₀ := literalPolarPack J M a b
  have hc₀_sphere : c₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (J + 1) * (M + 1)))) 1 := by
    rw [mem_unitSphere_iff_sum_sq_eq_one, ← (literalPolarIndexEquiv J M).sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [c₀, literalPolarPack, Equiv.symm_apply_apply, a, b, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single (0 : Fin (J + 1))
      (fun j _ hj ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    rw [Finset.sum_eq_single (0 : Fin (M + 1))
      (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 2),
      detectionFun (literalPolarFourierBasis J M) c₀ x = 0 := by
    intro x
    rw [detectionFun_literalPolarFourierBasis_eq, literalPolarFourierEval_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [a, b, zero_mul, zero_add]
    split_ifs with hjm
    · rcases hjm with ⟨_, rfl⟩; simp
    · simp
  refine ⟨c₀, hc₀_sphere, hzero, fun Ω ↦ by ext x; simp [hzero x],
    fun σ X ↦ by rw [type1Loss_def]; exact Finset.sum_eq_zero fun x _ ↦ by simp [hzero x]⟩

/-! ### Reduced Polar Fourier Basis and Non-Vanishing on Balls -/

/-- Dimension `1 + J * (2 * M + 1)` of the reduced polar Fourier basis (`6` for `J=1, M=2`;
`11` for `J=2, M=2`). -/
def reducedPolarFourierDim (J M : ℕ) : ℕ := 1 + J * (2 * M + 1)

theorem reducedPolarFourierDim_def (J M : ℕ) :
    reducedPolarFourierDim J M = 1 + J * (2 * M + 1) := rfl

@[simp, grind =] theorem reducedPolarFourierDim_one_two : reducedPolarFourierDim 1 2 = 6 := rfl
@[simp, grind =] theorem reducedPolarFourierDim_two_two : reducedPolarFourierDim 2 2 = 11 := rfl

instance instNeZeroReducedPolarFourierDim (J M : ℕ) :
    NeZero (reducedPolarFourierDim J M) :=
  ⟨by rw [reducedPolarFourierDim_def]; omega⟩

/-- Indexing equivalence between `Unit ⊕ (Fin J × (Unit ⊕ (Fin M × Fin 2)))` and
`Fin (reducedPolarFourierDim J M)`. -/
def reducedPolarIndexEquiv (J M : ℕ) :
    Unit ⊕ (Fin J × (Unit ⊕ (Fin M × Fin 2))) ≃ Fin (reducedPolarFourierDim J M) :=
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Fin.ext (Fin.val_eq_zero x).symm }
  let eAngular : Unit ⊕ (Fin M × Fin 2) ≃ Fin (2 * M + 1) :=
    (Equiv.sumCongr eUnit (finProdFinEquiv.trans (finCongr (mul_comm M 2)))).trans
      (finSumFinEquiv.trans (finCongr (add_comm 1 (2 * M))))
  (Equiv.sumCongr eUnit
    ((Equiv.prodCongr (Equiv.refl (Fin J)) eAngular).trans finProdFinEquiv)).trans
    finSumFinEquiv

private lemma reducedPolarIndexEquiv_inl_val (J M : ℕ) :
    (reducedPolarIndexEquiv J M (Sum.inl ())).val = 0 := rfl

private lemma reducedPolarIndexEquiv_inr_inl_val (J M : ℕ) (j : Fin J) :
    (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inl ()))).val = 1 + (2 * M + 1) * j.val := by
  change 1 + (0 + (2 * M + 1) * j.val) = 1 + (2 * M + 1) * j.val; ring

private lemma reducedPolarIndexEquiv_inr_inr_val (J M : ℕ) (j : Fin J) (m : Fin M) (p : Fin 2) :
    (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, p)))).val =
      1 + (1 + (p.val + 2 * m.val) + (2 * M + 1) * j.val) := rfl

private lemma reducedPolarIndexEquiv_inl_eq (J M : ℕ) :
    reducedPolarIndexEquiv J M (Sum.inl ()) = 0 := Fin.ext rfl

private lemma reducedPolarIndexEquiv_inr_inl_eq (J M : ℕ) (j : Fin J) :
    reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inl ())) =
      ⟨1 + (2 * M + 1) * j.val, by rw [← reducedPolarIndexEquiv_inr_inl_val]; exact Fin.isLt _⟩ :=
  Fin.ext (reducedPolarIndexEquiv_inr_inl_val J M j)

private lemma reducedPolarIndexEquiv_inr_inr_eq (J M : ℕ) (j : Fin J) (m : Fin M) (p : Fin 2) :
    reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, p))) =
      ⟨1 + (1 + (p.val + 2 * m.val) + (2 * M + 1) * j.val),
        by rw [← reducedPolarIndexEquiv_inr_inr_val]; exact Fin.isLt _⟩ :=
  Fin.ext (reducedPolarIndexEquiv_inr_inr_val J M j m p)

/-- Evaluation of the reduced polar Fourier linear combination at `(r, θ)`. -/
noncomputable def reducedPolarFourierEval (J M : ℕ)
    (c : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))) (r θ : ℝ) : ℝ :=
  c.ofLp (reducedPolarIndexEquiv J M (Sum.inl ())) +
    ∑ j : Fin J,
      (c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inl ()))) * r ^ (j.val + 1) +
        ∑ m : Fin M,
          (c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, 0)))) *
              r ^ (j.val + 1) * Real.cos ((m.val + 1 : ℕ) * θ) +
            c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, 1)))) *
              r ^ (j.val + 1) * Real.sin ((m.val + 1 : ℕ) * θ)))

/-- Reduced polar Fourier basis function on `ℝ²` indexed by `Fin (reducedPolarFourierDim J M)`. -/
noncomputable def reducedPolarFourierBasis (J M : ℕ) (k : Fin (reducedPolarFourierDim J M))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  match (reducedPolarIndexEquiv J M).symm k with
  | Sum.inl () => 1
  | Sum.inr (j, Sum.inl ()) => polarRadius x ^ (j.val + 1)
  | Sum.inr (j, Sum.inr (m, 0)) =>
      polarRadius x ^ (j.val + 1) * Real.cos ((m.val + 1 : ℕ) * polarAngle x)
  | Sum.inr (j, Sum.inr (m, 1)) =>
      polarRadius x ^ (j.val + 1) * Real.sin ((m.val + 1 : ℕ) * polarAngle x)

/-- Exact identity equating `detectionFun (reducedPolarFourierBasis J M) c x` with
`reducedPolarFourierEval J M c (polarRadius x) (polarAngle x)`. -/
theorem detectionFun_reducedPolarFourierBasis_eq (J M : ℕ)
    (c : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))) (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (reducedPolarFourierBasis J M) c x =
      reducedPolarFourierEval J M c (polarRadius x) (polarAngle x) := by
  rw [detectionFun_def, reducedPolarFourierEval, ← (reducedPolarIndexEquiv J M).sum_comp]
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hconst : reducedPolarFourierBasis J M (reducedPolarIndexEquiv J M (Sum.inl ())) x = 1 := by
    simp [reducedPolarFourierBasis]
  rw [hconst, mul_one]; congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
  have hrad :
      reducedPolarFourierBasis J M (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inl ()))) x =
        polarRadius x ^ (j.val + 1) := by simp [reducedPolarFourierBasis]
  rw [hrad]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [reducedPolarFourierBasis, Equiv.symm_apply_apply]; ring

private lemma trigPoly_coeffs_eq_zero_of_forall_eq_zero {M : ℕ} (a₀ : ℝ) (a b : Fin M → ℝ)
    (h : ∀ θ : ℝ, a₀ + ∑ m : Fin M,
      (a m * Real.cos ((m.val + 1 : ℕ) * θ) + b m * Real.sin ((m.val + 1 : ℕ) * θ)) = 0) :
    a₀ = 0 ∧ (∀ m : Fin M, a m = 0 ∧ b m = 0) := by
  let N : ℕ := 2 * M + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let α : ℤ → ℂ := fun z ↦
    if z = 0 then (a₀ : ℂ)
    else if hpos : ∃ m : Fin M, z = (m.val + 1 : ℤ) then
      let m := Classical.choose hpos; ((a m : ℂ) - (b m : ℂ) * Complex.I) / 2
    else if hneg : ∃ m : Fin M, z = -((m.val + 1 : ℤ)) then
      let m := Classical.choose hneg; ((a m : ℂ) + (b m : ℂ) * Complex.I) / 2
    else 0
  have hα0 : α 0 = (a₀ : ℂ) := by simp [α]
  have hα_pos : ∀ m : Fin M, α (m.val + 1 : ℤ) = ((a m : ℂ) - (b m : ℂ) * Complex.I) / 2 := by
    intro m
    have hne0 : ((m.val + 1 : ℤ) = 0) = False := eq_false (by omega)
    have hex : ∃ m' : Fin M, (m.val + 1 : ℤ) = (m'.val + 1 : ℤ) := ⟨m, rfl⟩
    have hm_eq : Classical.choose hex = m := Fin.ext (by have := Classical.choose_spec hex; omega)
    simp only [α, hne0, ↓reduceIte, hex, ↓reduceDIte, hm_eq]
  have hα_neg : ∀ m : Fin M, α (-((m.val + 1 : ℤ))) = ((a m : ℂ) + (b m : ℂ) * Complex.I) / 2 := by
    intro m
    have hne0 : (-((m.val + 1 : ℤ)) = 0) = False := eq_false (by omega)
    have hnpos : ¬ ∃ m' : Fin M, -((m.val + 1 : ℤ)) = (m'.val + 1 : ℤ) := fun ⟨_, hm'⟩ ↦ by omega
    have hex : ∃ m' : Fin M, -((m.val + 1 : ℤ)) = -((m'.val + 1 : ℤ)) := ⟨m, rfl⟩
    have hm_eq : Classical.choose hex = m := Fin.ext (by have := Classical.choose_spec hex; omega)
    simp only [α, hne0, ↓reduceIte, hnpos, ↓reduceDIte, hex, hm_eq]
  have hexp_zero : ∀ θ : ℝ,
      ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), α z * Complex.exp ((z : ℂ) * θ * Complex.I) = 0 := by
    intro θ
    let fz : ℤ → ℂ := fun z ↦ α z * Complex.exp ((z : ℂ) * θ * Complex.I)
    have hdecomp :
        ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), fz z =
          fz 0 + ∑ m : Fin M, (fz (m.val + 1 : ℤ) + fz (-((m.val + 1 : ℤ)))) := by
      have himg_pos : Finset.Icc (1 : ℤ) M =
          Finset.univ.image (fun m : Fin M ↦ (m.val + 1 : ℤ)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(z - 1).toNat, by omega⟩, by dsimp; omega⟩,
          fun ⟨m, hm⟩ ↦ by omega⟩
      have himg_neg : Finset.Icc (-(M : ℤ)) (-1) =
          Finset.univ.image (fun m : Fin M ↦ -((m.val + 1 : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(-z - 1).toNat, by omega⟩, by dsimp; omega⟩,
          fun ⟨m, hm⟩ ↦ by omega⟩
      have hsplit : Finset.Icc (-(M : ℤ)) (M : ℤ) =
          insert 0 (Finset.Icc 1 (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-1)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr (by
        intro z hz₁ hz₂; simp only [Finset.mem_Icc] at hz₁ hz₂; omega)), himg_pos, himg_neg,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by omega)),
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext (by omega)), ← Finset.sum_add_distrib]
    rw [hdecomp]
    have hpair : ∀ m : Fin M,
        fz (m.val + 1 : ℤ) + fz (-((m.val + 1 : ℤ))) =
          ((a m * Real.cos ((m.val + 1 : ℕ) * θ) +
              b m * Real.sin ((m.val + 1 : ℕ) * θ) : ℝ) : ℂ) := by
      intro m
      simp only [fz, hα_pos, hα_neg]
      have hp : ((m.val + 1 : ℤ) : ℂ) * θ * Complex.I =
          (((m.val + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hn : ((-((m.val + 1 : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          (-(((m.val + 1 : ℕ) * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hp, hn, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hLHS :
          ((a m : ℂ) - (b m : ℂ) * Complex.I) / 2 *
              ((Real.cos ((m.val + 1 : ℕ) * θ) : ℂ) +
                (Real.sin ((m.val + 1 : ℕ) * θ) : ℂ) * Complex.I) +
            ((a m : ℂ) + (b m : ℂ) * Complex.I) / 2 *
              ((Real.cos ((m.val + 1 : ℕ) * θ) : ℂ) +
                -(Real.sin ((m.val + 1 : ℕ) * θ) : ℂ) * Complex.I) =
          (a m : ℂ) * (Real.cos ((m.val + 1 : ℕ) * θ) : ℂ) +
            (b m : ℂ) * (Real.sin ((m.val + 1 : ℕ) * θ) : ℂ) := by
        linear_combination (-(b m : ℂ) * (Real.sin ((m.val + 1 : ℕ) * θ) : ℂ)) * Complex.I_sq
      rw [hLHS]; push_cast; rfl
    simp_rw [hpair]
    have hcast :
        fz 0 + ∑ m : Fin M,
            ((a m * Real.cos ((m.val + 1 : ℕ) * θ) +
                b m * Real.sin ((m.val + 1 : ℕ) * θ) : ℝ) : ℂ) =
          ((a₀ + ∑ m : Fin M,
            (a m * Real.cos ((m.val + 1 : ℕ) * θ) +
              b m * Real.sin ((m.val + 1 : ℕ) * θ)) : ℝ) : ℂ) := by
      simp only [fz, hα0, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]; push_cast; rfl
    rw [hcast, h θ, Complex.ofReal_zero]
  have hα_zero : ∀ z₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), α z₀ = 0 := by
    intro z₀ hz₀
    let θt : Fin N → ℝ := fun t ↦ 2 * Real.pi * (t.val : ℝ) / (N : ℝ)
    let ωfn : ℤ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * ((z - z₀ : ℤ) : ℂ) / N)
    have hsum0 : ∑ t : Fin N, Complex.exp (-(z₀ : ℂ) * (θt t : ℂ) * Complex.I) *
        ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          α z * Complex.exp ((z : ℂ) * (θt t : ℂ) * Complex.I) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hexp_zero (θt t), mul_zero]
    have hswap :
        ∑ t : Fin N, Complex.exp (-(z₀ : ℂ) * (θt t : ℂ) * Complex.I) *
            ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              α z * Complex.exp ((z : ℂ) * (θt t : ℂ) * Complex.I) =
          ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), α z * ∑ t : Fin N, (ωfn z) ^ t.val := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have he : Complex.exp (-(z₀ : ℂ) * (θt t : ℂ) * Complex.I) *
            Complex.exp ((z : ℂ) * (θt t : ℂ) * Complex.I) = (ωfn z) ^ t.val := by
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; simp only [θt]; push_cast; ring
      rw [mul_left_comm, he]
    rw [hswap] at hsum0
    have horth : ∀ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ t : Fin N, (ωfn z) ^ t.val = if z = z₀ then (N : ℂ) else 0 := by
      intro z hz; by_cases hzz : z = z₀
      · subst hzz; simp [ωfn]
      · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hω_ne : ωfn z ≠ 1 := by
          intro hω1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hω1
          have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hdiff : ((z - z₀ : ℤ) : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
            refine mul_left_cancel₀ h2piI ?_
            calc 2 * (Real.pi : ℂ) * Complex.I * ((z - z₀ : ℤ) : ℂ)
                = (2 * Real.pi * Complex.I * ((z - z₀ : ℤ) : ℂ) / N) * N := by field_simp [hN_ne]
              _ = (k * (2 * Real.pi * Complex.I)) * N := by rw [hk]
              _ = 2 * (Real.pi : ℂ) * Complex.I * ((k * (N : ℤ) : ℤ) : ℂ) := by push_cast; ring
          have hint : z - z₀ = k * (N : ℤ) := Int.cast_injective hdiff
          rw [Finset.mem_Icc] at hz hz₀
          have hN_eq : (N : ℤ) = 2 * M + 1 := by simp [N]
          have habs : |z - z₀| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
          rw [hint, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)] at habs
          have hk_eq : k = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg k])
          rw [hk_eq, zero_mul] at hint; exact hzz (sub_eq_zero.mp hint)
        have hωN : (ωfn z) ^ N = 1 := by
          rw [← Complex.exp_nat_mul]
          have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((z - z₀ : ℤ) : ℂ) / N) =
              ((z - z₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN_ne]
          rw [harg, Complex.exp_int_mul_two_pi_mul_I]
        have hgeom : (∑ t : Fin N, (ωfn z) ^ t.val) * (ωfn z - 1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range, geom_sum_mul, hωN, sub_self]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzz)]
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
    have hcongr :
        ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), α z * ∑ t : Fin N, (ωfn z) ^ t.val =
          ∑ z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), if z = z₀ then α z * (N : ℂ) else 0 :=
      Finset.sum_congr rfl fun z hz ↦ by rw [horth z hz]; split_ifs <;> simp
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hz₀ h)] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_right (Nat.cast_ne_zero.mpr hN_pos.ne')
  refine ⟨by have := hα_zero 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); rwa [hα0,
      Complex.ofReal_eq_zero] at this, fun m ↦ ?_⟩
  have hp := hα_zero (m.val + 1 : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hn := hα_zero (-((m.val + 1 : ℤ))) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hα_pos] at hp; rw [hα_neg] at hn
  have hsum_ab : ((a m : ℂ)) = 0 := by linear_combination hp + hn
  have hdiff_ab : ((b m : ℂ)) * Complex.I = 0 := by linear_combination hn - hp
  exact ⟨Complex.ofReal_eq_zero.mp hsum_ab,
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff_ab).resolve_right Complex.I_ne_zero)⟩

private lemma real_poly_coeffs_eq_zero_of_Ioo {J : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a₀ : ℝ) (a : Fin J → ℝ)
    (h : ∀ r ∈ Ioo (0 : ℝ) ε, a₀ + ∑ j : Fin J, a j * r ^ (j.val + 1) = 0) :
    a₀ = 0 ∧ ∀ j : Fin J, a j = 0 := by
  let P : Polynomial ℝ :=
    Polynomial.C a₀ + ∑ j : Fin J, Polynomial.C (a j) * Polynomial.X ^ (j.val + 1)
  have heval : ∀ r : ℝ, Polynomial.eval r P = a₀ + ∑ j : Fin J, a j * r ^ (j.val + 1) :=
    fun r ↦ by simp [P, Polynomial.eval_finsetSum]
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.Ioo_infinite hε).mono fun r hr ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, heval r]; exact h r hr)
  have hcoeff : ∀ k : ℕ, P.coeff k = 0 := fun k ↦ by rw [hP0, Polynomial.coeff_zero]
  refine ⟨by simpa [P] using hcoeff 0, fun j ↦ ?_⟩
  have hj := hcoeff (j.val + 1)
  have hsingle : (∑ j' : Fin J, if j.val = j'.val then a j' else 0) = a j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; have hne : j.val ≠ j'.val := fun heq ↦ hj' (Fin.ext heq.symm); simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.add_right_cancel_iff] at hj
  exact hsingle.symm.trans hj

/-- **Polar non-vanishing on the reduced basis**: for every `J M : ℕ`, `ε > 0`, and
`c ∈ Metric.sphere 0 1`, `reducedPolarFourierEval J M c` cannot vanish identically on
`(0, ε) × (-π, π]`. -/
theorem exists_polar_ne_zero_of_mem_unitSphere (J M : ℕ) {ε : ℝ} (hε : 0 < ε)
    {c : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))) 1) :
    ∃ r ∈ Ioo (0 : ℝ) ε, ∃ θ ∈ Ioc (-Real.pi) Real.pi,
      reducedPolarFourierEval J M c r θ ≠ 0 := by
  by_contra hvan
  push Not at hvan
  let c0 := c.ofLp (reducedPolarIndexEquiv J M (Sum.inl ()))
  let cr : Fin J → ℝ := fun j ↦ c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inl ())))
  let cc : Fin M → Fin J → ℝ :=
    fun m j ↦ c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, 0))))
  let cs : Fin M → Fin J → ℝ :=
    fun m j ↦ c.ofLp (reducedPolarIndexEquiv J M (Sum.inr (j, Sum.inr (m, 1))))
  have h_all_theta : ∀ r ∈ Ioo (0 : ℝ) ε, ∀ θ : ℝ, reducedPolarFourierEval J M c r θ = 0 := by
    intro r hr θ
    obtain ⟨N, hN, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos θ (-Real.pi)
    rw [two_mul, neg_add_cancel_left, ← two_mul, zsmul_eq_mul] at hN
    have h0 := hvan r hr (θ + (N : ℤ) * (2 * Real.pi)) hN
    have hper : reducedPolarFourierEval J M c r (θ + (N : ℤ) * (2 * Real.pi)) =
        reducedPolarFourierEval J M c r θ := by
      simp only [reducedPolarFourierEval]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have harg : ((m.val + 1 : ℕ) : ℝ) * (θ + (N : ℤ) * (2 * Real.pi)) =
          ((m.val + 1 : ℕ) : ℝ) * θ + (((m.val + 1 : ℤ) * N : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact hper ▸ h0
  have htrig : ∀ r ∈ Ioo (0 : ℝ) ε,
      (c0 + ∑ j : Fin J, cr j * r ^ (j.val + 1) = 0) ∧
      (∀ m : Fin M,
        (∑ j : Fin J, cc m j * r ^ (j.val + 1)) = 0 ∧
        (∑ j : Fin J, cs m j * r ^ (j.val + 1)) = 0) := by
    intro r hr
    refine trigPoly_coeffs_eq_zero_of_forall_eq_zero _ _ _ fun θ ↦ ?_
    have hform :
        (c0 + ∑ j : Fin J, cr j * r ^ (j.val + 1)) +
        ∑ m : Fin M,
          ((∑ j : Fin J, cc m j * r ^ (j.val + 1)) * Real.cos ((m.val + 1 : ℕ) * θ) +
            (∑ j : Fin J, cs m j * r ^ (j.val + 1)) * Real.sin ((m.val + 1 : ℕ) * θ)) =
        reducedPolarFourierEval J M c r θ := by
      simp_rw [Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun m j ↦ cc m j * r ^ (j.val + 1) * _),
        Finset.sum_comm (f := fun m j ↦ cs m j * r ^ (j.val + 1) * _), add_assoc]
      congr 1; simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hform]; exact h_all_theta r hr θ
  obtain ⟨hc0, hcr⟩ := real_poly_coeffs_eq_zero_of_Ioo hε c0 cr fun r hr ↦ (htrig r hr).1
  have hc_cos : ∀ m : Fin M, ∀ j : Fin J, cc m j = 0 := fun m ↦
    (real_poly_coeffs_eq_zero_of_Ioo hε 0 (cc m)
      (fun r hr ↦ by rw [zero_add]; exact ((htrig r hr).2 m).1)).2
  have hc_sin : ∀ m : Fin M, ∀ j : Fin J, cs m j = 0 := fun m ↦
    (real_poly_coeffs_eq_zero_of_Ioo hε 0 (cs m)
      (fun r hr ↦ by rw [zero_add]; exact ((htrig r hr).2 m).2)).2
  have hc_all : ∀ k : Fin (reducedPolarFourierDim J M), c.ofLp k = 0 := by
    intro k; rw [← (reducedPolarIndexEquiv J M).apply_symm_apply k]
    rcases (reducedPolarIndexEquiv J M).symm k with ⟨⟩ | ⟨j, ⟨⟩ | ⟨m, p⟩⟩
    · exact hc0
    · exact hcr j
    · fin_cases p <;> [exact hc_cos m j; exact hc_sin m j]
  have hsum0 : ∑ k : Fin (reducedPolarFourierDim J M), c.ofLp k ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hc_all k, zero_pow two_ne_zero]
  have hsum1 := mem_unitSphere_iff_sum_sq_eq_one.mp hc
  linarith

/-- For every `J M : ℕ`, `ε > 0`, and `c ∈ Metric.sphere 0 1`,
`detectionFun (reducedPolarFourierBasis J M) c` is nonzero somewhere in `Metric.ball 0 ε`. -/
theorem reducedPolarFourier_ne_zero_of_mem_unitSphere (J M : ℕ) {ε : ℝ} (hε : 0 < ε)
    {c : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (reducedPolarFourierDim J M))) 1) :
    ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε,
      detectionFun (reducedPolarFourierBasis J M) c x ≠ 0 := by
  obtain ⟨r, hr, θ, hθ, hne⟩ := exists_polar_ne_zero_of_mem_unitSphere J M hε hc
  refine ⟨polarToCartesian r θ, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_polarToCartesian_of_nonneg hr.1.le]
    exact hr.2
  · rwa [detectionFun_reducedPolarFourierBasis_eq, polarRadius_polarToCartesian_of_nonneg hr.1.le,
      polarAngle_polarToCartesian hr.1 hθ]

/-! ### Polar `X`-Shape Root Locus and Exact Witnesses -/

/-- Polar `X`-shape defining function `F_*(r, θ) = r cos(2θ)`. -/
noncomputable def polarXShapeFun (r θ : ℝ) : ℝ := r * Real.cos (2 * θ)

theorem polarXShapeFun_def (r θ : ℝ) : polarXShapeFun r θ = r * Real.cos (2 * θ) := rfl

/-- **Counterexample (polar `X`-shape root locus)**: `(r, θ) = (1/2, 3π/4)` has
`r > 0`, `θ ∈ (-π, π]`, lies in `unitSquareOpen` and the `X`-shaped singularity set, and satisfies
`polarXShapeFun r θ = 0` with `θ ≠ ±π/4`. Moreover, `r' ≥ 0` and `θ' ∈ {-π/4, π/4}` always imply
`x₀ ≥ 0`, missing the open left half-plane of `X`. -/
theorem polarXShape_counterexample_three_pi_div_four :
    let r : ℝ := 1 / 2
    let θ : ℝ := 3 * Real.pi / 4
    0 < r ∧ θ ∈ Ioc (-Real.pi) Real.pi ∧
      polarToCartesian r θ ∈ unitSquareOpen ∧
      polarToCartesian r θ ∈
        singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) xShapeUnitCoeffs) ∧
      polarXShapeFun r θ = 0 ∧ θ ≠ Real.pi / 4 ∧ θ ≠ -(Real.pi / 4) ∧
      (polarToCartesian r θ).ofLp 0 < 0 ∧
      ∀ r' : ℝ, 0 ≤ r' → ∀ θ' ∈ ({-(Real.pi / 4), Real.pi / 4} : Set ℝ),
        0 ≤ (polarToCartesian r' θ').ofLp 0 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmem : polarToCartesian (1 / 2) (3 * Real.pi / 4) ∈ unitSquareOpen := by
    rw [mem_unitSquareOpen_iff, polarToCartesian_apply_zero, polarToCartesian_apply_one,
      hcos3, hsin3]
    constructor <;> constructor <;> linarith
  have hsing : polarToCartesian (1 / 2) (3 * Real.pi / 4) ∈
      singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) xShapeUnitCoeffs) := by
    rw [mem_singularitySet_xShapeUnitCoeffs_iff]
    refine ⟨subset_closure hmem, ?_⟩
    rw [polarToCartesian_apply_zero, polarToCartesian_apply_one, hcos3, hsin3]
    simp only [abs_mul, abs_neg]
  have hpol0 : polarXShapeFun (1 / 2) (3 * Real.pi / 4) = 0 := by
    rw [polarXShapeFun_def, show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  refine ⟨by norm_num, ⟨by linarith, by linarith⟩, hmem, hsing, hpol0,
    by linarith, by linarith, ?_, ?_⟩
  · rw [polarToCartesian_apply_zero, hcos3]; linarith
  · intro r' hr' θ' hθ'
    rw [polarToCartesian_apply_zero]
    rcases hθ' with rfl | rfl
    · rw [Real.cos_neg, Real.cos_pi_div_four]; positivity
    · rw [Real.cos_pi_div_four]; positivity

/-- For `r : ℝ` and `θ ∈ (-π, π]`, `polarXShapeFun r θ = 0` iff
`r = 0` or `θ ∈ {-3π/4, -π/4, π/4, 3π/4}`. -/
theorem polarXShapeFun_eq_zero_iff_Ioc {r θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    polarXShapeFun r θ = 0 ↔
      r = 0 ∨ θ = -3 * Real.pi / 4 ∨ θ = -(Real.pi / 4) ∨
        θ = Real.pi / 4 ∨ θ = 3 * Real.pi / 4 := by
  rw [polarXShapeFun_def, mul_eq_zero, Real.cos_eq_zero_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hpi_half : 0 < Real.pi / 2 := Real.pi_div_two_pos
    have hlo : -4 * (Real.pi / 2) < ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
      have : -2 * Real.pi < 2 * θ := by linarith [hθ.1]
      push_cast; linarith
    have hhi : ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) ≤ 4 * (Real.pi / 2) := by
      have : 2 * θ ≤ 2 * Real.pi := by linarith [hθ.2]
      push_cast; linarith
    have hlo_int : (-4 : ℤ) < 2 * k + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hlo hpi_half.le
    have hhi_int : 2 * k + 1 ≤ (4 : ℤ) := by
      exact_mod_cast le_of_mul_le_mul_right hhi hpi_half
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; norm_num at hk; linarith
    · right; left; norm_num at hk; linarith
    · right; right; left; norm_num at hk; linarith
    · right; right; right; norm_num at hk; linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨-2, by norm_num; ring⟩
    · exact ⟨-1, by norm_num; ring⟩
    · exact ⟨0, by norm_num; ring⟩
    · exact ⟨1, by norm_num; ring⟩

/-- In Cartesian coordinates, `r * polarXShapeFun r θ = x₀² - x₁²`, so
`polarXShapeFun r θ = 0 ↔ |(polarToCartesian r θ).ofLp 0| = |(polarToCartesian r θ).ofLp 1|`
for all `(r, θ) ∈ ℝ²`, and signed `r : ℝ` with `θ ∈ {-π/4, π/4}` sweeps out `{x | |x₀| = |x₁|}`. -/
theorem polarXShapeFun_cartesian_iff :
    (∀ r θ : ℝ, r * polarXShapeFun r θ =
      (polarToCartesian r θ).ofLp 0 ^ 2 - (polarToCartesian r θ).ofLp 1 ^ 2) ∧
    (∀ r θ : ℝ, polarXShapeFun r θ = 0 ↔
      |(polarToCartesian r θ).ofLp 0| = |(polarToCartesian r θ).ofLp 1|) ∧
    {polarToCartesian r θ | (r : ℝ) (θ ∈ ({-(Real.pi / 4), Real.pi / 4} : Set ℝ))} =
      {x : EuclideanSpace ℝ (Fin 2) | |x.ofLp 0| = |x.ofLp 1|} := by
  have hid : ∀ r θ : ℝ, r * polarXShapeFun r θ =
      (polarToCartesian r θ).ofLp 0 ^ 2 - (polarToCartesian r θ).ofLp 1 ^ 2 := by
    intro r θ
    rw [polarXShapeFun_def, polarToCartesian_apply_zero, polarToCartesian_apply_one,
      Real.cos_two_mul]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hiff : ∀ r θ : ℝ, polarXShapeFun r θ = 0 ↔
      |(polarToCartesian r θ).ofLp 0| = |(polarToCartesian r θ).ofLp 1| := by
    intro r θ
    rw [← sq_eq_sq_iff_abs_eq_abs, ← sub_eq_zero (a := (polarToCartesian r θ).ofLp 0 ^ 2),
      ← hid r θ, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun hr ↦ by rw [hr, polarXShapeFun_def, zero_mul]) id⟩
  refine ⟨hid, hiff, ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨r, θ, hθ, rfl⟩
    have hcos_sin : |Real.cos θ| = |Real.sin θ| := by
      rcases hθ with rfl | rfl <;> simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [polarToCartesian_apply_zero, polarToCartesian_apply_one, abs_mul, abs_mul, hcos_sin]
  · intro hx
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
    rcases abs_eq_abs.mp hx with h | h
    · refine ⟨Real.sqrt 2 * x.ofLp 0, Real.pi / 4, Or.inr rfl, ?_⟩
      ext i; fin_cases i
      · change Real.sqrt 2 * x.ofLp 0 * Real.cos (Real.pi / 4) = x.ofLp 0
        rw [Real.cos_pi_div_four, mul_assoc, mul_comm (x.ofLp 0), ← mul_assoc, hsq2, one_mul]
      · change Real.sqrt 2 * x.ofLp 0 * Real.sin (Real.pi / 4) = x.ofLp 1
        rw [Real.sin_pi_div_four, mul_assoc, mul_comm (x.ofLp 0), ← mul_assoc, hsq2, one_mul, h]
    · refine ⟨Real.sqrt 2 * x.ofLp 0, -(Real.pi / 4), Or.inl rfl, ?_⟩
      ext i; fin_cases i
      · change Real.sqrt 2 * x.ofLp 0 * Real.cos (-(Real.pi / 4)) = x.ofLp 0
        rw [Real.cos_neg, Real.cos_pi_div_four, mul_assoc, mul_comm (x.ofLp 0), ← mul_assoc,
          hsq2, one_mul]
      · change Real.sqrt 2 * x.ofLp 0 * Real.sin (-(Real.pi / 4)) = x.ofLp 1
        rw [Real.sin_neg, Real.sin_pi_div_four, mul_neg, mul_assoc, mul_comm (x.ofLp 0),
          ← mul_assoc, hsq2, one_mul]; linarith

/-- Exact unit-norm coefficient vector `(0, 0, 0, 0, 1, 0)` selecting `r cos(2θ)`. -/
noncomputable def polarXShapeUnitCoeffs :
    EuclideanSpace ℝ (Fin (reducedPolarFourierDim 1 2)) :=
  WithLp.toLp 2 fun k : Fin (reducedPolarFourierDim 1 2) ↦ if k.val = 4 then 1 else 0

/-- `polarXShapeUnitCoeffs` lies on `Metric.sphere 0 1`. -/
theorem polarXShapeUnitCoeffs_mem_unitSphere :
    polarXShapeUnitCoeffs ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (reducedPolarFourierDim 1 2))) 1 := by
  rw [mem_unitSphere_iff_sum_sq_eq_one]
  change (∑ k : Fin 6, (polarXShapeUnitCoeffs.ofLp k) ^ 2) = 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, polarXShapeUnitCoeffs]; norm_num

/-- On `reducedPolarFourierBasis 1 2`, `polarXShapeUnitCoeffs` induces the exact `X`-shaped
singularity set on `unitSquareOpen`. -/
theorem singularitySet_polarXShapeUnitCoeffs :
    singularitySet unitSquareOpen
        (detectionFun (reducedPolarFourierBasis 1 2) polarXShapeUnitCoeffs) =
      singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) xShapeUnitCoeffs) := by
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      detectionFun (reducedPolarFourierBasis 1 2) polarXShapeUnitCoeffs x =
        polarXShapeFun (polarRadius x) (polarAngle x) := by
    intro x
    rw [detectionFun_reducedPolarFourierBasis_eq, reducedPolarFourierEval]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, polarXShapeUnitCoeffs,
      reducedPolarIndexEquiv_inl_eq, reducedPolarIndexEquiv_inr_inl_eq,
      reducedPolarIndexEquiv_inr_inr_eq, polarXShapeFun]
    norm_num
  ext x
  rw [mem_singularitySet_iff, mem_singularitySet_xShapeUnitCoeffs_iff, heval x]
  refine and_congr_right fun _ ↦ ?_
  rw [(polarXShapeFun_cartesian_iff.2.1) (polarRadius x) (polarAngle x),
    polarToCartesian_polarRadius_polarAngle]

/-! ### Polar Concentric Semicircles Benchmark -/

/-- Exact radial quadratic coefficient vector `(3/√173, -10/√173, 8/√173)` in `ℝ¹¹`. -/
noncomputable def polarSemicircleUnitCoeffs :
    EuclideanSpace ℝ (Fin (reducedPolarFourierDim 2 2)) :=
  WithLp.toLp 2 fun k : Fin 11 ↦
    match k.val with
    | 0 => 3 / Real.sqrt 173 | 1 => -10 / Real.sqrt 173 | 6 => 8 / Real.sqrt 173 | _ => 0

/-- `polarSemicircleUnitCoeffs` lies on `Metric.sphere 0 1` in `ℝ¹¹`. -/
theorem polarSemicircleUnitCoeffs_mem_unitSphere :
    polarSemicircleUnitCoeffs ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (reducedPolarFourierDim 2 2))) 1 := by
  rw [mem_unitSphere_iff_sum_sq_eq_one]
  have hsum : (∑ k : Fin 11, (polarSemicircleUnitCoeffs.ofLp k) ^ 2) =
      (3 / Real.sqrt 173) ^ 2 + ((-10 / Real.sqrt 173) ^ 2 + (8 / Real.sqrt 173) ^ 2) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, polarSemicircleUnitCoeffs]; norm_num
  change (∑ k : Fin 11, (polarSemicircleUnitCoeffs.ofLp k) ^ 2) = 1
  rw [hsum]; have hsq : Real.sqrt 173 ^ 2 = 173 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 173)]; linarith

private lemma abs_div_sqrt_sub_lt_of_sq {a b S ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hS : 0 < S) (hlo : (b - ε) ^ 2 * S < a ^ 2) (hhi : a ^ 2 < (b + ε) ^ 2 * S) :
    |a / Real.sqrt S - b| < ε := by
  have hs_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hs_sq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have h1 : (b - ε) * Real.sqrt S < a := by
    nlinarith [ha, show ((b - ε) * Real.sqrt S) ^ 2 = (b - ε) ^ 2 * S by rw [mul_pow, hs_sq]]
  have h2 : a < (b + ε) * Real.sqrt S := by
    nlinarith [mul_nonneg (add_nonneg hb hε) hs_pos.le,
      show ((b + ε) * Real.sqrt S) ^ 2 = (b + ε) ^ 2 * S by rw [mul_pow, hs_sq]]
  rw [abs_lt]
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hs_pos]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]; linarith⟩

/-- Three-decimal-place bounds (`0.228, -0.760, 0.608`) for `polarSemicircleUnitCoeffs`. -/
theorem polarSemicircleUnitCoeffs_three_digit_bounds :
    |3 / Real.sqrt 173 - 0.228| < (5e-4 : ℝ) ∧
    |-10 / Real.sqrt 173 - (-0.760)| < (5e-4 : ℝ) ∧
    |8 / Real.sqrt 173 - 0.608| < (5e-4 : ℝ) := by
  refine ⟨abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), ?_,
    abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩
  rw [show -10 / Real.sqrt 173 - (-0.760) = -(10 / Real.sqrt 173 - 0.760) by ring, abs_neg]
  exact abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Exact factored evaluation `(8 / √173) * (‖x‖ - 1/2) * (‖x‖ - 3/4)`. -/
theorem detectionFun_polarSemicircleUnitCoeffs_eq (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (reducedPolarFourierBasis 2 2) polarSemicircleUnitCoeffs x =
      (8 / Real.sqrt 173) * ((‖x‖ - 1 / 2) * (‖x‖ - 3 / 4)) := by
  rw [detectionFun_reducedPolarFourierBasis_eq, reducedPolarFourierEval]
  simp only [Fin.sum_univ_two, polarSemicircleUnitCoeffs, polarRadius_def,
    reducedPolarIndexEquiv_inl_eq, reducedPolarIndexEquiv_inr_inl_eq,
    reducedPolarIndexEquiv_inr_inr_eq]
  norm_num; ring

/-- `polarSemicircleUnitCoeffs` vanishes on `polarToCartesian r θ` (`0 ≤ r`) iff
`r = 1 / 2 ∨ r = 3 / 4`, and recovers `singularitySet_semicircleUnitCoeffs` on
`rightHalfRectOpen`. -/
theorem singularitySet_polarSemicircleUnitCoeffs :
    (∀ {r : ℝ}, 0 ≤ r → ∀ θ : ℝ,
      detectionFun (reducedPolarFourierBasis 2 2) polarSemicircleUnitCoeffs
        (polarToCartesian r θ) = 0 ↔ r = 1 / 2 ∨ r = 3 / 4) ∧
    singularitySet rightHalfRectOpen
        (detectionFun (reducedPolarFourierBasis 2 2) polarSemicircleUnitCoeffs) =
      singularitySet rightHalfRectOpen (detectionFun (planarPolyBasis 4) semicircleUnitCoeffs) := by
  have hne : (8 / Real.sqrt 173 : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  constructor
  · intro r hr θ
    rw [detectionFun_polarSemicircleUnitCoeffs_eq, norm_polarToCartesian_of_nonneg hr,
      mul_eq_zero, or_iff_right hne, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [singularitySet_semicircleUnitCoeffs]
    ext x
    rw [mem_singularitySet_iff, closure_rightHalfRectOpen,
      detectionFun_polarSemicircleUnitCoeffs_eq]
    simp only [Set.mem_ofPred_eq, mul_eq_zero, hne, false_or, sub_eq_zero, and_assoc]

end Papers.arxiv_2506_23344
