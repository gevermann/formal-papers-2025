module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, M. S. Al Ghafri, "Composition
   operators on some semi-Hilbert spaces", arXiv:2508.05042 (v1),
   https://arxiv.org/abs/2508.05042v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05042.MultiplicationWeight

/-!
# Composition Operators on `C_ψ`-Semi-Hilbert Spaces

This module formalizes the characterizations of `C_ψ`-self-adjointness, `C_ψ`-isometries,
`C_ψ`-partial isometries, and `C_ψ`-unitarity for bounded composition operators `C_φ` on `L²(μ)`
with respect to a positive composition operator `C_ψ`, together with the resulting range and
`σ`-algebra inclusion properties, from Section 2 of Y. Estaremi and M. S. Al Ghafri, *Composition
operators on some semi-Hilbert spaces* (`arXiv:2508.05042v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2508_05042.compOp_eq_realMulOp_sqrt_of_nonneg`,
  `Papers.arxiv_2508_05042.realMulOp_rpow_quarter_sq`,
  `Papers.arxiv_2508_05042.sqrt_compOp_eq_realMulOp_rpow_quarter`:
  identification `C_ψ = |C_ψ| = M_{√h_ψ}` and `CFC.sqrt C_ψ = M_{h_ψ^{1/4}}` when `0 ≤ C_ψ`.
* `Papers.arxiv_2508_05042.isSemiSelfAdjoint_compOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiSelfAdjoint_compOp_compOp_iff_countablySeparated`:
  characterizations of `C_ψ`-self-adjointness of `C_φ` via `J := weightedJacobian μ φ √h_ψ =ᵐ √h_ψ`
  and period-two invariance of `φ` on `S_J`.
* `Papers.arxiv_2508_05042.isSemiIsometry_compOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiIsometry_compOp_compOp_iff_condExpQuotL2`,
  `Papers.arxiv_2508_05042.isSemiPartialIsometry_compOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiUnitary_compOp_compOp_iff`,
  `Papers.arxiv_2508_05042.isSemiUnitary_compOp_compOp_iff_unpacked`,
  `Papers.arxiv_2508_05042.not_isSemiUnitary_id_doublingMap`,
  `Papers.arxiv_2508_05042.exists_not_isSemiUnitary_compOp_of_coGram_eq_nat`,
  `Papers.arxiv_2508_05042.exists_compOp_semiSelfAdjoint_and_semiUnitary_witness`:
  characterizations of `C_ψ`-isometries, `C_ψ`-partial isometries, and `C_ψ`-unitary composition
  operators `C_φ`, counterexamples showing neither line 585 nor line 589 alone suffices for
  `C_ψ`-unitarity (together with a strict `C_ψ`-partial isometry witness on `ℕ`), and a
  non-degenerate joint witness on `Fin 3`.
* `Papers.arxiv_2508_05042.range_compOp_le_range_compOp_of_isSemiUnitary`,
  `Papers.arxiv_2508_05042.comap_le_null_of_isSemiUnitary_compOp`,
  `Papers.arxiv_2508_05042.not_isSemiUnitary_compOp_of_not_comap_le_null`,
  `Papers.arxiv_2508_05042.exists_isSemiUnitary_compOp_not_comap_le`,
  `Papers.arxiv_2508_05042.exists_not_comap_le_null_not_isSemiUnitary_witness`:
  range inclusion `ran C_ψ ≤ ran C_φ ≤ L²(φ⁻¹(Σ))`, `σ`-algebra inclusion `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` modulo
  `μ`-null sets, a non-degenerate counting-measure witness for Corollary 2.12, and a Dirac-measure
  counterexample to strict set-theoretic inclusion.

## Source correspondence

* Section 2, Theorem 2.9 (`e.a.tex`, lines 534–564): `C_ψ = M_{√h_ψ}`, `C_ψ^{1/2} = M_{h_ψ^{1/4}}`,
  and characterization of `C_ψ`-self-adjoint composition operators `C_φ`.
* Section 2, Theorem 2.10 (`e.a.tex`, lines 565–596): characterizations of `C_ψ`-isometries,
  `C_ψ`-partial isometries, and `C_ψ`-unitary composition operators `C_φ`.
* Section 2, Remark 2.11 and Corollary 2.12 (`e.a.tex`, lines 597–620): range and pull-back
  `σ`-algebra inclusion when `C_φ` is `C_ψ`-unitary.

## Formalization Notes

* In Theorem 2.10(c) (`e.a.tex`, lines 585–589, `arXiv:2508.05042v1`), neither the scalar equations
  in line 585 (`√h_ψ = J` and `(√h_ψ · h_φ) ∘ φ = √h_ψ`) nor the co-Gram conditional-expectation
  equation in line 589 (`((√h_ψ · h_φ) ∘ φ) · E^φ f = √h_ψ · f`) alone suffices for
  `C_ψ`-unitarity:
  - on `(I, volume)` with `ψ = id` (`C_id = I` positive) and `φ = doublingMap`, both scalar
    equations in line 585 hold identically while `E^{doublingMap} ≠ I`, so `C_{doublingMap}` is not
    `C_{id}`-unitary (`not_isSemiUnitary_id_doublingMap`);
  - conversely, on `(ℕ, Measure.count)` with `ψ = id` and the backward shift `φ = Nat.succ`,
    `E^{Nat.succ} = I`, `h_{id} = 1`, and `h_{Nat.succ}(n + 1) = 1`, so line 589 holds identically
    for all `f ∈ L²(ℕ)`, whereas `h_{Nat.succ}(0) = 0` gives nontrivial `C_{id}`-kernel
    (`semiKer ≠ ⊥`), making `C_{Nat.succ}` a strict `C_{id}`-partial isometry that is neither a
    `C_{id}`-isometry nor `C_{id}`-unitary (`exists_not_isSemiUnitary_compOp_of_coGram_eq_nat`).
* In Remark 2.11 and Corollary 2.12 (`e.a.tex`, lines 604–620, `arXiv:2508.05042v1`),
  `ran C_ψ ≤ ran C_φ ≤ L²(φ⁻¹(Σ))` implies `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` **modulo `μ`-null sets**
  (`comap_le_null_of_isSemiUnitary_compOp`), whereas strict set-theoretic inclusion
  `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` can fail: on `(Fin 2, Measure.dirac 0)` with `ψ = id` and `φ = fun _ ↦ 0`,
  `C_ψ = I` is positive and `C_φ = I` is `C_ψ`-unitary, yet `{0} ∈ ψ⁻¹(Σ) \ φ⁻¹(Σ)`
  (`exists_isSemiUnitary_compOp_not_comap_le`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_05042

open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal ComplexInnerProductSpace InnerProduct InnerProductSpace unitInterval

private theorem condExpL2Op_apply_of_mem_lpMeas {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} {φ : X → X} (hφ : Measurable φ) {g : Lp ℂ 2 μ}
    (hg : g ∈ lpMeas ℂ ℂ (mX.comap φ) 2 μ) :
    condExpL2Op μ φ hφ g = g := by
  let _ : Fact (mX.comap φ ≤ mX) := ⟨hφ.comap_le⟩
  rw [condExpL2Op_def]
  exact (Submodule.starProjection_eq_self_iff (K := lpMeas ℂ ℂ (mX.comap φ) 2 μ)).mpr hg

/-! ### Part A: Positive Composition Operators (`C_ψ = M_{√h_ψ}`) -/

section PositiveCompOp

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- If `C_ψ` is a positive composition operator on `L²(μ)` (`0 ≤ C_ψ`), then
`C_ψ = |C_ψ| = M_{√h_ψ}` (`e.a.tex`, line 545). -/
theorem compOp_eq_realMulOp_sqrt_of_nonneg [SigmaFinite μ] {ψ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hsqrt : MemLp (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∞ μ :=
      memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top) :
    compOp μ ψ hψ = realMulOp μ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) hsqrt := by
  rw [← (nonneg_iff_isPositive.mp hψ_pos).modulus_eq, modulus_compOp hψ hsqrt]

/-- For `h_ψ ∈ L^∞(μ)`, the fourth-root weight `x ↦ (h_ψ x)^{1/4}` belongs to `L^∞(μ)`. -/
theorem memLp_rpow_quarter_top_of_memLp_top {h : X → ℝ} (hh : MemLp h ∞ μ) :
    MemLp (fun x ↦ (h x) ^ ((1 : ℝ) / 4)) ∞ μ := by
  let u := hh.toLp h
  refine memLp_top_of_bound
    ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hh.aestronglyMeasurable)
    (‖u‖ ^ ((1 : ℝ) / 4)) ?_
  filter_upwards [hh.coeFn_toLp, Lp.ae_norm_le_norm_top u] with x hcoe hle
  by_cases hx : 0 ≤ h x
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
    refine Real.rpow_le_rpow hx ?_ (by norm_num)
    calc h x ≤ ‖h x‖ := Real.le_norm_self _
      _ = ‖u x‖ := by rw [hcoe]
      _ ≤ ‖u‖ := hle
  · push Not at hx
    rw [Real.rpow_def_of_neg hx, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (Real.log (h x) * ((1 : ℝ) / 4)) * |Real.cos ((1 : ℝ) / 4 * Real.pi)|
        ≤ Real.exp (Real.log (h x) * ((1 : ℝ) / 4)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = (-h x) ^ ((1 : ℝ) / 4) := by
          rw [mul_one, ← Real.log_neg_eq_log, ← Real.rpow_def_of_pos (neg_pos.mpr hx)]
      _ ≤ ‖u‖ ^ ((1 : ℝ) / 4) := by
          refine Real.rpow_le_rpow (neg_nonneg.mpr hx.le) ?_ (by norm_num)
          calc -h x ≤ |-h x| := le_abs_self _
            _ = ‖h x‖ := by rw [abs_neg, Real.norm_eq_abs]
            _ = ‖u x‖ := by rw [hcoe]
            _ ≤ ‖u‖ := hle

/-- The multiplication operator `M_{h_ψ^{1/4}}` is positive on `L²(μ)`. -/
theorem realMulOp_rpow_quarter_nonneg [SigmaFinite μ] {ψ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ)
    (hq : MemLp (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) ∞ μ :=
      memLp_rpow_quarter_top_of_memLp_top hψ.memLp_rnDensity_top) :
    0 ≤ realMulOp μ (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) hq :=
  nonneg_realMulOp_of_ae_nonneg hq
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (rnDensity_nonneg μ ψ x) _)

/-- When `0 ≤ C_ψ`, the positive multiplication operator `M_{h_ψ^{1/4}}` satisfies
`M_{h_ψ^{1/4}} ∘L M_{h_ψ^{1/4}} = C_ψ`, identifying `C_ψ^{1/2} = M_{h_ψ^{1/4}}`
(`e.a.tex`, line 545). -/
theorem realMulOp_rpow_quarter_sq [SigmaFinite μ] {ψ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hq : MemLp (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) ∞ μ :=
      memLp_rpow_quarter_top_of_memLp_top hψ.memLp_rnDensity_top) :
    realMulOp μ (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) hq ∘L
        realMulOp μ (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) hq =
      compOp μ ψ hψ := by
  rw [realMulOp_comp_realMulOp, compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos]
  refine realMulOp_congr_ae _ _ (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  have hnn : 0 ≤ rnDensity μ ψ x := rnDensity_nonneg μ ψ x
  rw [← Real.rpow_add_of_nonneg hnn (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

/-- When `0 ≤ C_ψ`, the positive square root of `C_ψ` in the continuous functional calculus
equals `M_{h_ψ^{1/4}}` (`e.a.tex`, line 545). -/
theorem sqrt_compOp_eq_realMulOp_rpow_quarter [SigmaFinite μ] {ψ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hq : MemLp (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) ∞ μ :=
      memLp_rpow_quarter_top_of_memLp_top hψ.memLp_rnDensity_top) :
    CFC.sqrt (compOp μ ψ hψ) =
      realMulOp μ (fun x ↦ (rnDensity μ ψ x) ^ ((1 : ℝ) / 4)) hq := by
  refine CFC.sqrt_unique ?_ (realMulOp_rpow_quarter_nonneg hψ hq)
  rw [ContinuousLinearMap.mul_def]
  exact realMulOp_rpow_quarter_sq hψ hψ_pos hq

end PositiveCompOp

/-! ### Part B: `C_ψ`-Self-Adjointness of `C_φ` (Theorem 2.9, lines 534–564) -/

section SemiSelfAdjointCompOp

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Characterization of `C_ψ`-self-adjoint composition operators (`e.a.tex`, Theorem 2.9)**: for a
positive composition operator `C_ψ` and bounded composition operator `C_φ` on `L²(μ)`, `C_φ` is
`C_ψ`-self-adjoint if and only if `J := weightedJacobian μ φ √h_ψ =ᵐ[μ] √h_ψ` and `φ ∘ φ` preserves
every measurable set `μ`-almost everywhere on `S_J = {x | J x ≠ 0}`. -/
theorem isSemiSelfAdjoint_compOp_compOp_iff [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    (compOp μ ψ hψ).IsSemiSelfAdjoint (compOp μ φ hφ) ↔
      weightedJacobian μ φ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) =ᵐ[μ]
          (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∧
        ∀ s : Set X, MeasurableSet s →
          ∀ᵐ x ∂μ,
            x ∈ {x | weightedJacobian μ φ (fun y ↦ Real.sqrt (rnDensity μ ψ y)) x ≠ 0} →
              (φ (φ x) ∈ s ↔ x ∈ s) := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiSelfAdjoint_realMulOp_compOp_iff huψ huψ_nn hφ

/-- **Countably separated characterization of `C_ψ`-self-adjoint composition operators
(`e.a.tex`, Theorem 2.9)**: under `[MeasurableSpace.CountablySeparated X]`, `C_φ` is
`C_ψ`-self-adjoint if and only if `J := weightedJacobian μ φ √h_ψ =ᵐ[μ] √h_ψ` and `φ (φ x) = x`
almost everywhere where `J x ≠ 0`. -/
theorem isSemiSelfAdjoint_compOp_compOp_iff_countablySeparated
    [MeasurableSpace.CountablySeparated X] [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    (compOp μ ψ hψ).IsSemiSelfAdjoint (compOp μ φ hφ) ↔
      weightedJacobian μ φ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) =ᵐ[μ]
          (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∧
        ∀ᵐ x ∂μ,
          weightedJacobian μ φ (fun y ↦ Real.sqrt (rnDensity μ ψ y)) x ≠ 0 → φ (φ x) = x := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiSelfAdjoint_realMulOp_compOp_iff_countablySeparated huψ huψ_nn hφ

end SemiSelfAdjointCompOp

/-! ### Part C: `C_ψ`-Isometries, Partial Isometries, and Unitarity (Theorem 2.10, lines 565–596) -/

section SemiIsometryPartialUnitaryCompOp

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Characterization of `C_ψ`-isometric composition operators (`e.a.tex`, Theorem 2.10(a))**:
for positive `C_ψ` and bounded `C_φ` on `L²(μ)`, `C_φ` is a `C_ψ`-isometry if and only if
`weightedJacobian μ φ √h_ψ =ᵐ[μ] √h_ψ`. -/
theorem isSemiIsometry_compOp_compOp_iff [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiIsometry (compOp μ ψ hψ) (compOp μ φ hφ) ↔
      weightedJacobian μ φ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) =ᵐ[μ]
        fun x ↦ Real.sqrt (rnDensity μ ψ x) := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiIsometry_realMulOp_compOp_iff huψ huψ_nn hφ

/-- Conditional-expectation form of the `C_ψ`-isometry criterion (`e.a.tex`, Theorem 2.10(a)) when
`√h_ψ ∈ L²(μ)`: `C_φ` is a `C_ψ`-isometry if and only if `h_φ · (E^φ(√h_ψ) ∘ φ⁻¹) =ᵐ[μ] √h_ψ`. -/
theorem isSemiIsometry_compOp_compOp_iff_condExpQuotL2 [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (huψ2 : MemLp (fun x ↦ Real.sqrt (rnDensity μ ψ x)) 2 μ)
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiIsometry (compOp μ ψ hψ) (compOp μ φ hφ) ↔
      (fun x ↦ rnDensity μ φ x *
        (condExpQuotL2 μ φ hφ.1
          ((Complex.ofRealCLM.comp_memLp' huψ2).toLp
            (Complex.ofRealCLM ∘ fun x ↦ Real.sqrt (rnDensity μ ψ x))) x).re) =ᵐ[μ]
        fun x ↦ Real.sqrt (rnDensity μ ψ x) := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiIsometry_realMulOp_compOp_iff_condExpQuotL2 huψ huψ2 huψ_nn hφ

/-- **Characterization of `C_ψ`-partial isometric composition operators
(`e.a.tex`, Theorem 2.10(b))**: for positive `C_ψ` and bounded `C_φ` on `L²(μ)`, `C_φ` is a
`C_ψ`-partial isometry if and only if `∫ (J - √h_ψ) ‖f‖² dμ = 0` for every
`f ∈ (C_ψ · L²(X \setminus S_J))ᗮ`. -/
theorem isSemiPartialIsometry_compOp_compOp_iff [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiPartialIsometry (compOp μ ψ hψ) (compOp μ φ hφ) ↔
      ∀ f ∈ ((l2Outside μ
          {x : X | weightedJacobian μ φ (fun y ↦ Real.sqrt (rnDensity μ ψ y)) x ≠ 0}).map
          (compOp μ ψ hψ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ))ᗮ,
        ∫ x, (weightedJacobian μ φ (fun y ↦ Real.sqrt (rnDensity μ ψ y)) x -
          Real.sqrt (rnDensity μ ψ x)) * ‖f x‖ ^ 2 ∂μ = 0 := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiPartialIsometry_realMulOp_compOp_iff huψ huψ_nn hφ

/-- **Pointwise characterization of `C_ψ`-unitary composition operators
(`e.a.tex`, Theorem 2.10(c), line 589)**: `C_φ` is `C_ψ`-unitary if and only if
`weightedJacobian μ φ √h_ψ =ᵐ[μ] √h_ψ` and `((√h_ψ · h_φ) ∘ φ) · E^φ f =ᵐ[μ] √h_ψ · f` for every
`f ∈ L²(μ)`. -/
theorem isSemiUnitary_compOp_compOp_iff [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiUnitary (compOp μ ψ hψ) (compOp μ φ hφ) ↔
      weightedJacobian μ φ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) =ᵐ[μ]
          (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∧
        ∀ f : Lp ℂ 2 μ,
          (fun x ↦ ((Real.sqrt (rnDensity μ ψ (φ x)) * rnDensity μ φ (φ x) : ℝ) : ℂ) *
            condExpL2Op μ φ hφ.1 f x) =ᵐ[μ]
            fun x ↦ (Real.sqrt (rnDensity μ ψ x) : ℂ) * f x := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiUnitary_realMulOp_compOp_iff huψ huψ_nn hφ

/-- **Unpacked characterization of `C_ψ`-unitary composition operators
(`e.a.tex`, Theorem 2.10(c))**: `C_φ` is `C_ψ`-unitary if and only if
`weightedJacobian μ φ √h_ψ =ᵐ[μ] √h_ψ`, `(√h_ψ · h_φ) ∘ φ =ᵐ[μ] √h_ψ`, and
`√h_ψ · E^φ f =ᵐ[μ] √h_ψ · f` for every `f ∈ L²(μ)`. -/
theorem isSemiUnitary_compOp_compOp_iff_unpacked [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ) :
    IsSemiUnitary (compOp μ ψ hψ) (compOp μ φ hφ) ↔
      weightedJacobian μ φ (fun x ↦ Real.sqrt (rnDensity μ ψ x)) =ᵐ[μ]
          (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∧
        (fun x ↦ Real.sqrt (rnDensity μ ψ (φ x)) * rnDensity μ φ (φ x)) =ᵐ[μ]
          (fun x ↦ Real.sqrt (rnDensity μ ψ x)) ∧
        ∀ f : Lp ℂ 2 μ,
          (fun x ↦ (Real.sqrt (rnDensity μ ψ x) : ℂ) * condExpL2Op μ φ hφ.1 f x) =ᵐ[μ]
            fun x ↦ (Real.sqrt (rnDensity μ ψ x) : ℂ) * f x := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ]
  exact isSemiUnitary_realMulOp_compOp_iff_unpacked huψ huψ_nn hφ

/-- Counterexample showing that the two scalar equations in Theorem 2.10(c) (`e.a.tex`, line 585)
do not suffice without `√h_ψ · E^φ f =ᵐ √h_ψ · f`: on `(I, volume)` with `ψ = id` (`C_id = I` is
positive) and `φ = doublingMap`, both `weightedJacobian volume φ √h_id =ᵐ √h_id` and
`(√h_id · h_φ) ∘ φ =ᵐ √h_id` hold, yet `C_{doublingMap}` is not `C_{id}`-unitary. -/
theorem not_isSemiUnitary_id_doublingMap
    (hid : HasBoundedCompositionOp (volume : Measure I) id := .id (volume : Measure I))
    (hφ : HasBoundedCompositionOp (volume : Measure I) doublingMap :=
      hasBoundedCompositionOp_doublingMap) :
    let uψ : I → ℝ := fun x ↦ Real.sqrt (rnDensity (volume : Measure I) id x)
    (0 ≤ compOp (volume : Measure I) id hid) ∧
      weightedJacobian (volume : Measure I) doublingMap uψ =ᵐ[volume] uψ ∧
      (fun x ↦ uψ (doublingMap x) *
        rnDensity (volume : Measure I) doublingMap (doublingMap x)) =ᵐ[volume] uψ ∧
      ¬ IsSemiUnitary (compOp (volume : Measure I) id hid)
          (compOp (volume : Measure I) doublingMap hφ) := by
  intro uψ
  have hid_pos : 0 ≤ compOp (volume : Measure I) id hid := by
    rw [compOp_id]
    exact zero_le_one
  have h1 : rnDensity (volume : Measure I) id =ᵐ[volume] 1 := by
    have hrn : ((volume : Measure I).map id).rnDeriv (volume : Measure I) =ᵐ[volume] 1 := by
      rw [Measure.map_id]
      exact Measure.rnDeriv_self _
    filter_upwards [hrn] with x hx
    change (((volume : Measure I).map id).rnDeriv (volume : Measure I) x).toReal = 1
    rw [hx, Pi.one_apply, ENNReal.toReal_one]
  have huψ_one : uψ =ᵐ[volume] fun _ : I ↦ (1 : ℝ) := by
    filter_upwards [h1] with x hx
    change Real.sqrt (rnDensity (volume : Measure I) id x) = 1
    rw [hx, Pi.one_apply, Real.sqrt_one]
  have huψ_comp_one : (fun x : I ↦ uψ (doublingMap x)) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) :=
    measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp huψ_one
  have hJ_one := (not_isSemiUnitary_realMulOp_one_compOp_doublingMap).1
  have hw_one := (not_isSemiUnitary_realMulOp_one_compOp_doublingMap).2.1
  have hnot_one := (not_isSemiUnitary_realMulOp_one_compOp_doublingMap).2.2
  have hJ : weightedJacobian (volume : Measure I) doublingMap uψ =ᵐ[volume] uψ := by
    filter_upwards [weightedJacobian_doublingMap_ae_eq
      ((measurable_rnDensity (volume : Measure I) id).sqrt.aemeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      hasBoundedCompositionOp_doublingLeft.quasiMeasurePreserving.ae_eq_comp huψ_one,
      hasBoundedCompositionOp_doublingRight.quasiMeasurePreserving.ae_eq_comp huψ_one,
      huψ_one] with x hx hxl hxr hxu
    dsimp only [Function.comp_apply, uψ] at hxl hxr
    rw [hx, hxl, hxr, hxu]
    norm_num
  have hw : (fun x ↦ uψ (doublingMap x) *
      rnDensity (volume : Measure I) doublingMap (doublingMap x)) =ᵐ[volume] uψ := by
    filter_upwards [huψ_comp_one, huψ_one,
      measurePreserving_doublingMap.quasiMeasurePreserving.ae_eq_comp
        rnDensity_doublingMap_ae_eq_one] with x hxc hxu hhr
    dsimp only [Function.comp_apply, Pi.one_apply] at hhr
    rw [hxc, hxu, hhr]
    norm_num
  refine ⟨hid_pos, hJ, hw, fun hunit ↦ hnot_one ?_⟩
  have hcid : compOp (volume : Measure I) id hid =
      realMulOp (volume : Measure I) (fun _ : I ↦ (1 : ℝ)) (memLp_top_const 1) := by
    rw [compOp_eq_realMulOp_sqrt_of_nonneg hid hid_pos]
    exact realMulOp_congr_ae _ _ huψ_one
  rwa [← hcid]

/-- Counterexample showing that the co-Gram conditional-expectation equation in Theorem 2.10(c)
(`e.a.tex`, line 589) alone does not imply `C_ψ`-unitarity, together with a strict
`C_ψ`-partial isometry witness (`e.a.tex`, Theorem 2.7 & Theorem 2.10(b)): on `(ℕ, Measure.count)`
with `ψ = id` (`0 ≤ C_id = I`) and the backward shift `φ = Nat.succ`, `E^{Nat.succ} = I`,
`h_{Nat.succ}(0) = 0`, and `h_{Nat.succ}(n + 1) = 1`, so line 589 holds identically for all
`f ∈ L²(ℕ)`, while `C_{Nat.succ}` has nontrivial `C_{id}`-kernel (`span{e₀}`), is a strict
`C_{id}`-partial isometry, and is neither a `C_{id}`-isometry nor `C_{id}`-unitary. -/
theorem exists_not_isSemiUnitary_compOp_of_coGram_eq_nat :
    ∃ (hid : HasBoundedCompositionOp (Measure.count : Measure ℕ) id)
      (hφ : HasBoundedCompositionOp (Measure.count : Measure ℕ) Nat.succ),
      0 ≤ compOp (Measure.count : Measure ℕ) id hid ∧
        (∀ f : Lp ℂ 2 (Measure.count : Measure ℕ),
          (fun x ↦ ((Real.sqrt (rnDensity Measure.count id (Nat.succ x)) *
            rnDensity Measure.count Nat.succ (Nat.succ x) : ℝ) : ℂ) *
            condExpL2Op Measure.count Nat.succ hφ.1 f x) =ᵐ[Measure.count]
            fun x ↦ (Real.sqrt (rnDensity Measure.count id x) : ℂ) * f x) ∧
        IsSemiPartialIsometry (compOp (Measure.count : Measure ℕ) id hid)
          (compOp (Measure.count : Measure ℕ) Nat.succ hφ) ∧
        semiKer (compOp (Measure.count : Measure ℕ) id hid)
          (compOp (Measure.count : Measure ℕ) Nat.succ hφ) ≠ ⊥ ∧
        ¬ IsSemiIsometry (compOp (Measure.count : Measure ℕ) id hid)
          (compOp (Measure.count : Measure ℕ) Nat.succ hφ) ∧
        ¬ IsSemiUnitary (compOp (Measure.count : Measure ℕ) id hid)
          (compOp (Measure.count : Measure ℕ) Nat.succ hφ) := by
  let μc : Measure ℕ := Measure.count
  have hid : HasBoundedCompositionOp μc id := .id μc
  have hφ : HasBoundedCompositionOp μc Nat.succ := by
    rw [hasBoundedCompositionOp_iff]
    refine ⟨Measurable.of_discrete, 1, ENNReal.one_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hs, one_smul,
      ← Measure.count_injective_image Nat.succ_injective (Nat.succ ⁻¹' s)]
    exact measure_mono (Set.image_preimage_subset Nat.succ s)
  have hrn_eq := Measure.ae_count_iff.mp (ofReal_rnDensity_ae_eq_rnDeriv hφ)
  have hval : ∀ i : ℕ, ENNReal.ofReal (rnDensity μc Nat.succ i) = μc (Nat.succ ⁻¹' {i}) :=
    fun i ↦ by
      calc ENNReal.ofReal (rnDensity μc Nat.succ i)
          = ∫⁻ x in ({i} : Set ℕ), ENNReal.ofReal (rnDensity μc Nat.succ x) ∂μc := by
            simp [μc]
        _ = ∫⁻ x in ({i} : Set ℕ), (μc.map Nat.succ).rnDeriv μc x ∂μc :=
            setLIntegral_congr_fun (MeasurableSet.singleton i) (fun x _ ↦ hrn_eq x)
        _ = (μc.map Nat.succ) {i} :=
            Measure.setLIntegral_rnDeriv hφ.absolutelyContinuous {i}
        _ = μc (Nat.succ ⁻¹' {i}) :=
            Measure.map_apply hφ.measurable (MeasurableSet.singleton i)
  have hrn0 : rnDensity μc Nat.succ 0 = 0 := by
    have hpre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by
      ext x
      simp
    have h0 : ENNReal.ofReal (rnDensity μc Nat.succ 0) = 0 := by
      rw [hval 0, hpre, measure_empty]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (rnDensity_nonneg μc Nat.succ 0)
  have hrn_succ : ∀ n : ℕ, rnDensity μc Nat.succ (n + 1) = 1 := fun n ↦ by
    have hpre : Nat.succ ⁻¹' ({n + 1} : Set ℕ) = {n} := by
      ext x
      simp
    have h1 : ENNReal.ofReal (rnDensity μc Nat.succ (n + 1)) = 1 := by
      rw [hval (n + 1), hpre]
      simp [μc]
    simpa [ENNReal.toReal_ofReal (rnDensity_nonneg μc Nat.succ (n + 1))] using
      congrArg ENNReal.toReal h1
  have hid_rn : rnDensity μc id =ᵐ[μc] 1 := by
    have hrn : (μc.map id).rnDeriv μc =ᵐ[μc] 1 := by
      rw [Measure.map_id]
      exact Measure.rnDeriv_self μc
    filter_upwards [hrn] with x hx
    change ((μc.map id).rnDeriv μc x).toReal = 1
    rw [hx, Pi.one_apply, ENNReal.toReal_one]
  have hid_rn_pt : ∀ x : ℕ, rnDensity μc id x = 1 := Measure.ae_count_iff.mp hid_rn
  have hcond_id : condExpL2Op μc Nat.succ Measurable.of_discrete =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    have hm0 : MeasurableSpace.comap Nat.succ (inferInstance : MeasurableSpace ℕ) =
        (inferInstance : MeasurableSpace ℕ) := by
      refine le_antisymm Measurable.of_discrete.comap_le fun s _ ↦ ?_
      exact ⟨Nat.pred ⁻¹' s, MeasurableSet.of_discrete, by ext x; simp⟩
    ext1 f
    rw [id_apply]
    refine condExpL2Op_apply_of_mem_lpMeas Measurable.of_discrete ?_
    rw [mem_lpMeas_iff_aestronglyMeasurable, hm0]
    exact Lp.aestronglyMeasurable f
  have hid_pos : 0 ≤ compOp μc id hid := by
    rw [compOp_id]
    exact zero_le_one
  have hcogram : ∀ f : Lp ℂ 2 μc,
      (fun x ↦ ((Real.sqrt (rnDensity μc id (Nat.succ x)) *
        rnDensity μc Nat.succ (Nat.succ x) : ℝ) : ℂ) *
        condExpL2Op μc Nat.succ hφ.1 f x) =ᵐ[μc]
        fun x ↦ (Real.sqrt (rnDensity μc id x) : ℂ) * f x := fun f ↦ by
    have hcf : condExpL2Op μc Nat.succ hφ.1 f = f := by
      have heq : hφ.1 = Measurable.of_discrete := Subsingleton.elim _ _
      rw [heq, hcond_id, id_apply]
    rw [hcf]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [hid_rn_pt (Nat.succ x), hid_rn_pt x, hrn_succ x]
    simp
  let A := compOp μc id hid
  let T := compOp μc Nat.succ hφ
  have hμ0 : μc ({0} : Set ℕ) ≠ ∞ := by simp [μc]
  let e₀ : Lp ℂ 2 μc := indicatorConstLp 2 (MeasurableSet.singleton 0) hμ0 (1 : ℂ)
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have hcoe := Measure.ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 2) (μ := μc) (hs := MeasurableSet.singleton 0)
        (hμs := hμ0) (c := (1 : ℂ))) 0
    have hz := Measure.ae_count_iff.mp (Lp.coeFn_zero ℂ 2 μc) 0
    have h10 : (e₀ : ℕ → ℂ) 0 = (0 : Lp ℂ 2 μc) 0 := by rw [h0]
    rw [hcoe, hz] at h10
    simp at h10
  have hTe0 : T e₀ = 0 := by
    refine Lp.ext_iff.mpr (Measure.ae_count_iff.mpr fun n ↦ ?_)
    have hc := Measure.ae_count_iff.mp (coeFn_compOp μc Nat.succ hφ e₀) n
    have hcoe := Measure.ae_count_iff.mp
      (indicatorConstLp_coeFn (p := 2) (μ := μc) (hs := MeasurableSet.singleton 0)
        (hμs := hμ0) (c := (1 : ℂ))) (Nat.succ n)
    have hz := Measure.ae_count_iff.mp (Lp.coeFn_zero ℂ 2 μc) n
    rw [hc, Function.comp_apply, hcoe, hz]
    simp
  have he0_ker : e₀ ∈ semiKer A T := by
    rw [semiKer_eq_ker_comp hid_pos, LinearMap.mem_ker, coe_coe, comp_apply, hTe0, map_zero]
  have hker_ne : semiKer A T ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at he0_ker
    exact he0_ne ((Submodule.mem_bot ℂ).mp he0_ker)
  have hA_deformed : ∀ f : Lp ℂ 2 μc, A.deformedNorm f = ‖f‖ := fun f ↦ by
    refine (sq_eq_sq₀ (A.deformedNorm_nonneg f) (norm_nonneg f)).mp ?_
    rw [A.sq_deformedNorm hid_pos f]
    have hAf : A f = f := by
      change compOp μc id hid f = f
      rw [compOp_id, id_apply]
    rw [hAf, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hT_norm_sq : ∀ f : Lp ℂ 2 μc,
      ‖T f‖ ^ 2 = ∫ x, rnDensity μc Nat.succ x * ‖f x‖ ^ 2 ∂μc := fun f ↦ by
    have hJ_nn : 0 ≤ᵐ[μc] rnDensity μc Nat.succ :=
      Filter.Eventually.of_forall (rnDensity_nonneg μc Nat.succ)
    have hMJ := nonneg_realMulOp_of_ae_nonneg hφ.memLp_rnDensity_top hJ_nn
    have hinner_eq : ‖T f‖ ^ 2 =
        RCLike.re ⟪((compOp μc Nat.succ hφ).adjoint ∘L compOp μc Nat.succ hφ) f, f⟫_ℂ := by
      rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [hinner_eq, adjoint_compOp_comp_compOp hφ,
      (isSelfAdjoint_realMulOp μc (rnDensity μc Nat.succ)
        hφ.memLp_rnDensity_top).isSymmetric.apply_clm,
      ← (realMulOp μc (rnDensity μc Nat.succ) hφ.memLp_rnDensity_top).sq_deformedNorm hMJ f,
      sq_deformedNorm_realMulOp hφ.memLp_rnDensity_top hJ_nn f]
  have hid_norm_sq : ∀ f : Lp ℂ 2 μc, ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μc := fun f ↦ by
    have h1_nn : 0 ≤ᵐ[μc] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Filter.Eventually.of_forall fun _ ↦ zero_le_one
    have h1_eq : realMulOp μc (fun _ : ℕ ↦ (1 : ℝ)) (memLp_top_const 1) =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
      ext g
      filter_upwards [coeFn_realMulOp μc (fun _ : ℕ ↦ (1 : ℝ)) (memLp_top_const 1) g]
        with x hx
      simp [hx]
    have hsq := sq_deformedNorm_realMulOp (memLp_top_const (1 : ℝ)) h1_nn f
    rw [h1_eq, (ContinuousLinearMap.id ℂ (Lp ℂ 2 μc)).sq_deformedNorm zero_le_one f,
      id_apply, inner_self_eq_norm_sq (𝕜 := ℂ)] at hsq
    simpa using hsq
  have hpartial : IsSemiPartialIsometry A T := by
    rw [isSemiPartialIsometry_iff]
    intro f hf
    rw [hA_deformed (T f), hA_deformed f]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hinner0 : ⟪e₀, f⟫_ℂ = 0 := by
      have hdef0 : A.deformedInner f e₀ = 0 := hf e₀ he0_ker
      rw [deformedInner_apply] at hdef0
      have hAe0 : A e₀ = e₀ := by
        change compOp μc id hid e₀ = e₀
        rw [compOp_id, id_apply]
      rw [hAe0] at hdef0
      exact inner_eq_zero_symm.mp hdef0
    rw [L2.inner_indicatorConstLp_one (MeasurableSet.singleton 0) hμ0, integral_singleton]
      at hinner0
    simp only [μc, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      at hinner0
    rw [hT_norm_sq f, hid_norm_sq f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rcases x with _ | n
    · rw [hrn0, zero_mul, hinner0, norm_zero, sq, mul_zero]
    · rw [hrn_succ n, one_mul]
  have hnot_iso : ¬ IsSemiIsometry A T := by
    intro hiso
    have h0 := hiso e₀
    rw [hA_deformed (T e₀), hA_deformed e₀, hTe0, norm_zero, eq_comm, norm_eq_zero] at h0
    exact he0_ne h0
  have hnot_unit : ¬ IsSemiUnitary A T := fun hunit ↦ hnot_iso hunit.1
  exact ⟨hid, hφ, hid_pos, hcogram, hpartial, hker_ne, hnot_iso, hnot_unit⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorems 2.9, 2.10(a,b,c), and
Remark 2.11**: on `(Fin 3, Measure.count)` with `ψ = id` (`0 ≤ C_id = I`) and nontrivial
involution `φ = Equiv.swap (0 : Fin 3) 1`, `φ ≠ id` and `C_φ` is simultaneously `C_ψ`-self-adjoint,
`C_ψ`-isometric, `C_ψ`-partial isometric, and `C_ψ`-unitary. -/
theorem exists_compOp_semiSelfAdjoint_and_semiUnitary_witness :
    ∃ (ψ φ : Fin 3 → Fin 3)
      (hψ : HasBoundedCompositionOp (Measure.count : Measure (Fin 3)) ψ)
      (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 3)) φ),
      φ ≠ id ∧
        0 ≤ compOp Measure.count ψ hψ ∧
        (compOp Measure.count ψ hψ).IsSemiSelfAdjoint (compOp Measure.count φ hφ) ∧
        IsSemiIsometry (compOp Measure.count ψ hψ) (compOp Measure.count φ hφ) ∧
        IsSemiPartialIsometry (compOp Measure.count ψ hψ) (compOp Measure.count φ hφ) ∧
        IsSemiUnitary (compOp Measure.count ψ hψ) (compOp Measure.count φ hφ) := by
  let μc : Measure (Fin 3) := Measure.count
  let ψ : Fin 3 → Fin 3 := id
  let φ : Fin 3 → Fin 3 := Equiv.swap (0 : Fin 3) 1
  have hψ : HasBoundedCompositionOp μc ψ := .id μc
  have hmp : MeasurePreserving φ μc μc := by
    refine ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ ?_⟩
    have hpre : φ ⁻¹' s = (Equiv.swap (0 : Fin 3) 1).symm '' s := by
      ext x
      simp [φ]
    rw [Measure.map_apply Measurable.of_discrete hs, hpre]
    exact Measure.count_injective_image (Equiv.swap (0 : Fin 3) 1).symm.injective s
  have hφ : HasBoundedCompositionOp μc φ :=
    ⟨Measurable.of_discrete, 1, ENNReal.one_ne_top, by simp [hmp.map_eq]⟩
  have hφ_ne_id : φ ≠ id := fun h ↦ by
    have h0 := congrFun h 0
    simp [φ] at h0
  have hψ_pos : 0 ≤ compOp μc ψ hψ := by
    change 0 ≤ compOp μc id hψ
    rw [compOp_id]
    exact zero_le_one
  have hrn1 : rnDensity μc φ =ᵐ[μc] 1 := by
    have hrn : (μc.map φ).rnDeriv μc =ᵐ[μc] 1 := by
      rw [hmp.map_eq]
      exact Measure.rnDeriv_self μc
    filter_upwards [hrn] with x hx
    change ((μc.map φ).rnDeriv μc x).toReal = 1
    rw [hx, Pi.one_apply, ENNReal.toReal_one]
  let T := compOp μc φ hφ
  have hTT : T ∘L T = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    ext f
    have hcomp := hφ.quasiMeasurePreserving.ae_eq_comp (coeFn_compOp μc φ hφ f)
    filter_upwards [coeFn_compOp μc φ hφ (T f), hcomp] with x h1 h2
    rw [comp_apply, h1]
    change ((compOp μc φ hφ f : Fin 3 → ℂ) ∘ φ) x = f x
    rw [h2]
    change f (Equiv.swap (0 : Fin 3) 1 (Equiv.swap (0 : Fin 3) 1 x)) = f x
    rw [Equiv.swap_apply_self]
  have hTadj_T : T.adjoint ∘L T = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    rw [adjoint_compOp_comp_compOp hφ]
    ext f
    filter_upwards [coeFn_realMulOp μc (rnDensity μc φ) hφ.memLp_rnDensity_top f, hrn1]
      with x hm hrn
    rw [hm, hrn, Pi.one_apply, Complex.ofReal_one, one_mul, id_apply]
  have hTadj : T.adjoint = T := by
    calc T.adjoint = T.adjoint ∘L ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := (comp_id _).symm
      _ = T.adjoint ∘L (T ∘L T) := by rw [hTT]
      _ = (T.adjoint ∘L T) ∘L T := (comp_assoc _ _ _).symm
      _ = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) ∘L T := by rw [hTadj_T]
      _ = T := id_comp _
  have hT_Tadj : T ∘L T.adjoint = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := by
    rw [hTadj, hTT]
  have hψ_id : compOp μc ψ hψ = ContinuousLinearMap.id ℂ (Lp ℂ 2 μc) := compOp_id μc hψ
  have hsa : (compOp μc ψ hψ).IsSemiSelfAdjoint T := by
    rw [isSemiSelfAdjoint_def, hψ_id, id_comp]
    exact isSelfAdjoint_iff'.mpr hTadj
  have hiso : IsSemiIsometry (compOp μc ψ hψ) T := by
    rw [isSemiIsometry_iff_adjoint_comp_eq hψ_pos, hψ_id, id_comp]
    exact hTadj_T
  have hpart : IsSemiPartialIsometry (compOp μc ψ hψ) T := hiso.isSemiPartialIsometry
  have hunit : IsSemiUnitary (compOp μc ψ hψ) T := by
    rw [isSemiUnitary_iff_comp_eq hψ_pos, hψ_id, id_comp]
    exact ⟨hTadj_T, hT_Tadj⟩
  exact ⟨ψ, φ, hψ, hφ, hφ_ne_id, hψ_pos, hsa, hiso, hpart, hunit⟩

end SemiIsometryPartialUnitaryCompOp

/-! ### Part D: Range and Pull-Back `σ`-Algebra Inclusion (Remark 2.11 & Corollary 2.12) -/

section RangeAndComapInclusion

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}

/-- **Range inclusion when `C_φ` is `C_ψ`-unitary (`e.a.tex`, Remark 2.11)**: if `C_ψ` is positive
and `C_φ` is `C_ψ`-unitary, then `ran C_ψ ≤ ran C_φ ≤ lpMeas ℂ ℂ (mX.comap φ) 2 μ`. -/
theorem range_compOp_le_range_compOp_of_isSemiUnitary [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ)
    (hunit : IsSemiUnitary (compOp μ ψ hψ) (compOp μ φ hφ)) :
    LinearMap.range (compOp μ ψ hψ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ≤
        LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ∧
      LinearMap.range (compOp μ φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ≤
        lpMeas ℂ ℂ (mX.comap φ) 2 μ := by
  let uψ : X → ℝ := fun x ↦ Real.sqrt (rnDensity μ ψ x)
  have huψ : MemLp uψ ∞ μ := memLp_sqrt_top_of_memLp_top hψ.memLp_rnDensity_top
  have huψ_nn : 0 ≤ᵐ[μ] uψ := Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [compOp_eq_realMulOp_sqrt_of_nonneg hψ hψ_pos huψ] at hunit ⊢
  exact ⟨(range_realMulOp_le_range_compOp_of_isSemiUnitary huψ huψ_nn hφ hunit).1,
    (range_realMulOp_le_range_compOp_of_isSemiUnitary huψ huψ_nn hφ hunit).2.1⟩

/-- **Pull-back `σ`-algebra inclusion modulo `μ`-null sets (`e.a.tex`, Remark 2.11)**: on a
`σ`-finite measure space `(X, μ)`, if `C_ψ` is positive and `C_φ` is `C_ψ`-unitary, then every
`ψ⁻¹(Σ)`-measurable set `A` agrees `μ`-almost everywhere with some `φ⁻¹(Σ)`-measurable set `C`. -/
theorem comap_le_null_of_isSemiUnitary_compOp [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ)
    (hunit : IsSemiUnitary (compOp μ ψ hψ) (compOp μ φ hφ))
    {A : Set X} (hA : MeasurableSet[mX.comap ψ] A) :
    ∃ C : Set X, MeasurableSet[mX.comap φ] C ∧ μ (symmDiff A C) = 0 := by
  rcases hA with ⟨B, hB, rfl⟩
  have hle : LinearMap.range (compOp μ ψ hψ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) ≤
      lpMeas ℂ ℂ (mX.comap φ) 2 μ :=
    (range_compOp_le_range_compOp_of_isSemiUnitary hψ hψ_pos hφ hunit).1.trans
      (range_compOp_le_range_compOp_of_isSemiUnitary hψ hψ_pos hφ hunit).2
  have hex_n : ∀ n : ℕ, ∃ Cn : Set X, MeasurableSet[mX.comap φ] Cn ∧
      μ (symmDiff (ψ ⁻¹' (B ∩ spanningSets μ n)) Cn) = 0 := fun n ↦ by
    let Bn : Set X := B ∩ spanningSets μ n
    have hBn : MeasurableSet Bn := hB.inter (measurableSet_spanningSets μ n)
    have hμBn : μ Bn ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
    let en : Lp ℂ 2 μ := indicatorConstLp 2 hBn hμBn (1 : ℂ)
    have hmem : compOp μ ψ hψ en ∈ lpMeas ℂ ℂ (mX.comap φ) 2 μ := hle ⟨en, rfl⟩
    have haesm : AEStronglyMeasurable[mX.comap φ] (compOp μ ψ hψ en : X → ℂ) μ :=
      (mem_lpMeas_iff_aestronglyMeasurable).mp hmem
    let gn : X → ℂ := haesm.mk (compOp μ ψ hψ en)
    have hgn_meas : @Measurable X ℂ (mX.comap φ) _ gn := haesm.stronglyMeasurable_mk.measurable
    have hgn_ae : (compOp μ ψ hψ en : X → ℂ) =ᵐ[μ] gn := haesm.ae_eq_mk
    have hen_pull : (fun x ↦ (en : X → ℂ) (ψ x)) =ᵐ[μ]
        (ψ ⁻¹' Bn).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hBn) (hμs := hμBn) (c := (1 : ℂ)))]
        with x hx
      dsimp only [Function.comp_apply] at hx
      rw [hx]
      by_cases h : ψ x ∈ Bn <;> simp [h]
    refine ⟨gn ⁻¹' ({1} : Set ℂ),
      @measurableSet_eq_fun _ _ (mX.comap φ) _ _ _ _ hgn_meas measurable_const, ?_⟩
    rw [Filter.EventuallyEq, ae_iff] at hgn_ae hen_pull
    have hcoe_ae := coeFn_compOp μ ψ hψ en
    rw [Filter.EventuallyEq, ae_iff] at hcoe_ae
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_union_null hgn_ae hcoe_ae) hen_pull)
    by_contra hok
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hok
    rcases hok with ⟨⟨h1, h2⟩, h3⟩
    have hval : gn x = (ψ ⁻¹' Bn).indicator (fun _ ↦ (1 : ℂ)) x :=
      h1.symm.trans (h2.trans h3)
    simp only [mem_symmDiff, mem_preimage, mem_singleton_iff] at hx
    rcases hx with ⟨hmemB, hne1⟩ | ⟨heq1, hnotB⟩
    · have hmemBn : x ∈ ψ ⁻¹' Bn := hmemB
      rw [Set.indicator_of_mem hmemBn] at hval
      exact hne1 hval
    · have hnotBn : x ∉ ψ ⁻¹' Bn := hnotB
      rw [Set.indicator_of_notMem hnotBn] at hval
      exact zero_ne_one (hval.symm.trans heq1)
  choose Cn hCn_meas hCn_null using hex_n
  refine ⟨⋃ n : ℕ, Cn n, MeasurableSet.iUnion hCn_meas, ?_⟩
  have hpre_eq : ψ ⁻¹' B = ⋃ n : ℕ, ψ ⁻¹' (B ∩ spanningSets μ n) := by
    rw [← preimage_iUnion, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hpre_eq]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hCn_null)
  simp only [mem_symmDiff, mem_iUnion, not_exists] at hx ⊢
  rcases hx with ⟨⟨n, hxn⟩, hnot⟩ | ⟨⟨n, hxn⟩, hnot⟩
  · exact ⟨n, Or.inl ⟨hxn, hnot n⟩⟩
  · exact ⟨n, Or.inr ⟨hxn, hnot n⟩⟩

/-- **Necessary condition for `C_ψ`-unitarity (`e.a.tex`, Corollary 2.12)**: if `C_ψ` is positive
and there exists a `ψ⁻¹(Σ)`-measurable set not `μ`-almost everywhere equal to any
`φ⁻¹(Σ)`-measurable set, then `C_φ` cannot be `C_ψ`-unitary. -/
theorem not_isSemiUnitary_compOp_of_not_comap_le_null [SigmaFinite μ] {ψ φ : X → X}
    (hψ : HasBoundedCompositionOp μ ψ) (hψ_pos : 0 ≤ compOp μ ψ hψ)
    (hφ : HasBoundedCompositionOp μ φ)
    (hnot : ∃ A : Set X, MeasurableSet[mX.comap ψ] A ∧
      ∀ C : Set X, MeasurableSet[mX.comap φ] C → μ (symmDiff A C) ≠ 0) :
    ¬ IsSemiUnitary (compOp μ ψ hψ) (compOp μ φ hφ) := by
  intro hunit
  rcases hnot with ⟨A, hA, hnotC⟩
  rcases comap_le_null_of_isSemiUnitary_compOp hψ hψ_pos hφ hunit hA with ⟨C, hC, hnull⟩
  exact hnotC C hC hnull

/-- **Counterexample to strict `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` in Remark 2.11 and Corollary 2.12**: on
`(Fin 2, Measure.dirac 0)` with `ψ = id` and `φ = fun _ ↦ 0`, `C_ψ = I` is positive and
`C_φ = I` is `C_ψ`-unitary, yet `{0} ∈ ψ⁻¹(Σ)` while `φ⁻¹(Σ) = ⊥`, so `ψ⁻¹(Σ) ⊈ φ⁻¹(Σ)`. -/
theorem exists_isSemiUnitary_compOp_not_comap_le :
    let μd : Measure (Fin 2) := Measure.dirac 0
    ∃ (ψ φ : Fin 2 → Fin 2)
      (hψ : HasBoundedCompositionOp μd ψ) (hφ : HasBoundedCompositionOp μd φ),
      0 ≤ compOp μd ψ hψ ∧
        IsSemiUnitary (compOp μd ψ hψ) (compOp μd φ hφ) ∧
        ¬ (MeasurableSpace.comap ψ inferInstance ≤ MeasurableSpace.comap φ inferInstance) := by
  intro μd
  let ψ : Fin 2 → Fin 2 := id
  let φ : Fin 2 → Fin 2 := fun _ ↦ 0
  have hψ : HasBoundedCompositionOp μd ψ := .id μd
  have hmp_φ : MeasurePreserving φ μd μd := by
    refine ⟨Measurable.of_discrete, ?_⟩
    ext s _
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    by_cases h0 : (0 : Fin 2) ∈ s
    · have hpre : φ ⁻¹' s = Set.univ := by
        ext i
        simp [φ, h0]
      rw [hpre]
      simp [μd, h0]
    · have hpre : φ ⁻¹' s = ∅ := by
        ext i
        simp [φ, h0]
      rw [hpre]
      simp [μd, h0]
  have hφ : HasBoundedCompositionOp μd φ :=
    (hasBoundedCompositionOp_iff μd φ).mpr
      ⟨hmp_φ.measurable, 1, ENNReal.one_ne_top, fun s ↦ by simp [hmp_φ.map_eq]⟩
  have hψ_pos : 0 ≤ compOp μd ψ hψ := by
    change 0 ≤ compOp μd id hψ
    rw [compOp_id]
    exact zero_le_one
  have hφ_eq_id : compOp μd φ hφ = ContinuousLinearMap.id ℂ (Lp ℂ 2 μd) := by
    ext f
    rw [id_apply]
    have hcoe := coeFn_compOp μd φ hφ f
    rw [Filter.EventuallyEq, ae_dirac_iff MeasurableSet.of_discrete] at hcoe
    exact (ae_dirac_iff MeasurableSet.of_discrete).mpr (by simpa [φ] using hcoe)
  have hunit : IsSemiUnitary (compOp μd ψ hψ) (compOp μd φ hφ) := by
    rw [isSemiUnitary_iff]
    have hψ_eq_id : compOp μd ψ hψ = ContinuousLinearMap.id ℂ (Lp ℂ 2 μd) := compOp_id μd hψ
    rw [hψ_eq_id, hφ_eq_id, ContinuousLinearMap.adjoint_id]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨ψ, φ, hψ, hφ, hψ_pos, hunit, fun hle ↦ ?_⟩
  have h0_mem : MeasurableSet[MeasurableSpace.comap ψ inferInstance]
      ({(0 : Fin 2)} : Set (Fin 2)) :=
    ⟨{(0 : Fin 2)}, MeasurableSet.of_discrete, rfl⟩
  rcases hle _ h0_mem with ⟨B, _, hB⟩
  have h01 : (0 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) ↔
      (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := by
    rw [← hB]
    simp [φ]
  simp at h01

/-- **Unconditional non-degenerate joint-hypothesis witness for Corollary 2.12**: on
`(Fin 2, Measure.count)` with `ψ = id` (`0 ≤ C_id = I`) and `φ = fun _ ↦ (1 : Fin 2)`,
`{0} ∈ ψ⁻¹(Σ)` has `Measure.count (symmDiff {0} C) ≠ 0` for every `C ∈ φ⁻¹(Σ)`, and hence
`C_φ` is not `C_ψ`-unitary. -/
theorem exists_not_comap_le_null_not_isSemiUnitary_witness :
    ∃ (ψ φ : Fin 2 → Fin 2)
      (hψ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) ψ)
      (hφ : HasBoundedCompositionOp (Measure.count : Measure (Fin 2)) φ),
      0 ≤ compOp Measure.count ψ hψ ∧
        (∃ A : Set (Fin 2), MeasurableSet[MeasurableSpace.comap ψ inferInstance] A ∧
          ∀ C : Set (Fin 2), MeasurableSet[MeasurableSpace.comap φ inferInstance] C →
            (Measure.count : Measure (Fin 2)) (symmDiff A C) ≠ 0) ∧
        ¬ IsSemiUnitary (compOp Measure.count ψ hψ) (compOp Measure.count φ hφ) := by
  let μc : Measure (Fin 2) := Measure.count
  let ψ : Fin 2 → Fin 2 := id
  let φ : Fin 2 → Fin 2 := fun _ ↦ (1 : Fin 2)
  have hψ : HasBoundedCompositionOp μc ψ := .id μc
  have hφ : HasBoundedCompositionOp μc φ := by
    rw [hasBoundedCompositionOp_iff]
    refine ⟨Measurable.of_discrete, 2, ENNReal.ofNat_ne_top, Measure.le_iff.mpr fun s hs ↦ ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hs, smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have h1 : (1 : ℝ≥0∞) ≤ μc s := by
        calc (1 : ℝ≥0∞) = μc {x} := by simp [μc]
          _ ≤ μc s := measure_mono (Set.singleton_subset_iff.mpr hx)
      have h2 : μc (φ ⁻¹' s) ≤ 2 := by
        calc μc (φ ⁻¹' s) ≤ μc Set.univ := measure_mono (Set.subset_univ _)
          _ = 2 := by simp [μc]
      exact h2.trans (by simpa using mul_le_mul_right h1 2)
  have hψ_pos : 0 ≤ compOp μc ψ hψ := by
    change 0 ≤ compOp μc id hψ
    rw [compOp_id]
    exact zero_le_one
  have hnot : ∃ A : Set (Fin 2), MeasurableSet[MeasurableSpace.comap ψ inferInstance] A ∧
      ∀ C : Set (Fin 2), MeasurableSet[MeasurableSpace.comap φ inferInstance] C →
        μc (symmDiff A C) ≠ 0 := by
    refine ⟨{(0 : Fin 2)}, ⟨{(0 : Fin 2)}, MeasurableSet.singleton 0, rfl⟩, fun C hC ↦ ?_⟩
    rcases hC with ⟨B, _, rfl⟩
    by_cases h1 : (1 : Fin 2) ∈ B
    · have hpre : φ ⁻¹' B = Set.univ := by
        ext i
        simp [φ, h1]
      have hsymm : symmDiff ({(0 : Fin 2)} : Set (Fin 2)) (φ ⁻¹' B) = {(1 : Fin 2)} := by
        rw [hpre]
        ext i
        fin_cases i <;> simp [Set.mem_symmDiff]
      rw [hsymm]
      simp [μc]
    · have hpre : φ ⁻¹' B = ∅ := by
        ext i
        simp [φ, h1]
      have hsymm : symmDiff ({(0 : Fin 2)} : Set (Fin 2)) (φ ⁻¹' B) = {(0 : Fin 2)} := by
        rw [hpre]
        ext i
        fin_cases i <;> simp [Set.mem_symmDiff]
      rw [hsymm]
      simp [μc]
  exact ⟨ψ, φ, hψ, hφ, hψ_pos, hnot,
    not_isSemiUnitary_compOp_of_not_comap_le_null hψ hψ_pos hφ hnot⟩

end RangeAndComapInclusion

end Papers.arxiv_2508_05042
