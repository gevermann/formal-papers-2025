module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Learning parameter-dependent shear viscosity from data, with application to sea and land
   ice", arXiv:2511.10452, https://arxiv.org/abs/2511.10452. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_10452.Isotropy
public import Papers.arxiv_2511_10452.Variational

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Witnesses and Counterexamples for the Stokes Variational Formulation

Non-vacuity instantiation of Tonelli's direct method and Lean-verified counterexamples for the
variational statements in Subsection 2.1 (lines 253–288 and 307–314) of Gonzalo G. de Diego and
Georg Stadler, *"Learning parameter-dependent shear viscosity from data, with application to sea
and land ice"*, `arXiv:2511.10452`, under standard Lean axioms.

## Main declarations

- **Benchmark domains and fields**: `unitSquare2`, `poiseuilleStokes`, `bubbleTest2`.
- **Non-vacuity witness**: `exists_stokesFieldEnergy_nontrivial_witness`.
- **Source discrepancy witnesses**: `stokes_variation_eq259_factor_two_counterexample`,
  `stokes_energy_convex_phi_not_convex_counterexample`,
  `comp_principalInvariants2_not_convex_without_mono_counterexample`.

## Formalization Notes

1. **Factor-of-2 convention in the dissipation-potential shear derivative (eq. 259 vs. eq. 281)**:
   Under `|A|^2 = (1 / 2) tr(A^2)` (line 227), `|dev A|` has directional derivative
   `(dev A : dev B) / (2 |dev A|)`. Thus eq. (259) (`∂ j / ∂(|Su|) = ψ_2 |Su|`) produces
   `(1 / 2) ψ_2 (Su : Sv)` in the first variation instead of `ψ_2 (Su : Sv)` (eq. 281),
   witnessed by `stokes_variation_eq259_factor_two_counterexample`.
2. **Sign of `Φ` and monotonicity in `|dev A|` for strict convexity of `J` (line 287 vs.
   eq. 274)**: Because eq. (274) subtracts `Φ(u)`, convexity of `J` requires `Φ` to be **concave**
   (`stokes_energy_convex_phi_not_convex_counterexample`), and strict convexity of `j(t, s)`
   transfers to `A ↦ j(tr A, |dev A|)` only when `j(t, ·)` is nondecreasing on `[0, ∞)`
   (`comp_principalInvariants2_not_convex_without_mono_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2511_10452

open MeasureTheory Set Topology Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 3. Benchmark Non-Vacuity Witness and Subsection 2.1 Counterexamples -/

section WitnessesAndCounterexamples21

/-- Open unit square `(0, 1)²` in `ℝ²`. -/
def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

/-- Benchmark Poiseuille Stokes solution `((1/2) x₁ (1 - x₁), 0)` on `unitSquare2`. -/
noncomputable def poiseuilleStokes : VelocityField2 :=
  fun x ↦ !₂[(1 / 2 : ℝ) * x 1 * (1 - x 1), 0]

/-- Smooth Dirichlet bubble velocity field `(x₀ (1 - x₀) x₁ (1 - x₁), 0)` on `unitSquare2`. -/
noncomputable def bubbleTest2 : VelocityField2 :=
  fun x ↦ !₂[x 0 * (1 - x 0) * x 1 * (1 - x 1), 0]

private lemma isOpen_unitSquare2 : IsOpen unitSquare2 :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)

private noncomputable def fin2ToEucl : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun q ↦ !₂[q.1, q.2]

private lemma fin2ToEucl_measurePreserving : MeasurePreserving fin2ToEucl volume volume := by
  have hcomp := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (@WithLp.toLp 2 (Fin 2 → ℝ)) ∘ ⇑(MeasurableEquiv.finTwoArrow (α := ℝ)).symm =
      fin2ToEucl := by ext q i; fin_cases i <;> rfl
  rwa [← hfun]

private lemma fin2ToEucl_measurableEmbedding : MeasurableEmbedding fin2ToEucl := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  exact (show (e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) = fin2ToEucl by
    ext q i; fin_cases i <;> rfl) ▸ e.measurableEmbedding

private lemma setIntegral_unitSquare2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IntegrableOn f unitSquare2) :
    ∫ x in unitSquare2, f x = ∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, f !₂[x₀, x₁] := by
  have hpre : fin2ToEucl ⁻¹' unitSquare2 = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext q; simp [fin2ToEucl, unitSquare2]
  have hf' : IntegrableOn (fun q ↦ f (fin2ToEucl q)) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [← hpre]; exact (fin2ToEucl_measurePreserving.integrableOn_comp_preimage
      fin2ToEucl_measurableEmbedding).mpr hf
  have h1 : ∫ x in unitSquare2, f x =
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, f (fin2ToEucl q) := by
    rw [← hpre, ← fin2ToEucl_measurePreserving.setIntegral_preimage_emb
      fin2ToEucl_measurableEmbedding]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [h1, hvol, setIntegral_prod _ hf']
  simp only [fin2ToEucl, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_unitSquare2_of_continuous {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) : IntegrableOn f unitSquare2 := by
  have hcompact : IsCompact (closure unitSquare2) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
    refine (isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩).closure
    have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hn0 : 0 ≤ |x 0| := abs_nonneg _
    have hn1 : 0 ≤ |x 1| := abs_nonneg _
    have hx0 : |x 0| ^ 2 ≤ 1 := by nlinarith
    have hx1 : |x 1| ^ 2 ≤ 1 := by nlinarith
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2) = Real.sqrt (|x 0| ^ 2 + |x 1| ^ 2) := by
          simp [Fin.sum_univ_two, Real.norm_eq_abs]
      _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set subset_closure

private lemma integral_quad_bubble_01 : ∫ r in (0 : ℝ)..1, r * (1 - r) = 1 / 6 := by
  have hG : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3) (r * (1 - r)) r := fun r _ ↦ by
    convert ((hasDerivAt_pow 2 r).div_const 2).sub ((hasDerivAt_pow 3 r).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma integral_one_sub_two_sq_01 : ∫ r in (0 : ℝ)..1, (1 - 2 * r) ^ 2 = 1 / 3 := by
  have hG : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -(1 / 6 : ℝ) * (1 - 2 * y) ^ 3) ((1 - 2 * r) ^ 2) r :=
    fun r _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) r := by
        convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).const_mul 2) using 1; ring
      convert (hl.pow 3).const_mul (-(1 / 6 : ℝ)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

private lemma strictConvexOn_quad2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ a * p.1 ^ 2 + b * p.2 ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ hpq c d hc hd hcd ↦ ?_⟩
  have hsq_pos : 0 < a * (p.1 - q.1) ^ 2 + b * (p.2 - q.2) ^ 2 := by
    have h1 : 0 ≤ a * (p.1 - q.1) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have h2 : 0 ≤ b * (p.2 - q.2) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
    by_contra hle; push Not at hle
    have hx : p.1 = q.1 := by
      by_contra hne
      have hpos : 0 < a * (p.1 - q.1) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    have hy : p.2 = q.2 := by
      by_contra hne
      have hpos : 0 < b * (p.2 - q.2) ^ 2 := mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    exact hpq (Prod.ext hx hy)
  have hdiff : c * (a * p.1 ^ 2 + b * p.2 ^ 2) + d * (a * q.1 ^ 2 + b * q.2 ^ 2) -
      (a * (c * p.1 + d * q.1) ^ 2 + b * (c * p.2 + d * q.2) ^ 2) =
      c * d * (a * (p.1 - q.1) ^ 2 + b * (p.2 - q.2) ^ 2) := by
    rw [show c = 1 - d by linarith]; ring
  have hpos : 0 < c * d * (a * (p.1 - q.1) ^ 2 + b * (p.2 - q.2) ^ 2) := by positivity
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; linarith

private lemma hasDerivAt_poiseuille_coord (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z * (1 - z)) ((1 / 2 : ℝ) * (1 - 2 * y)) y := by
  rw [show (fun z : ℝ ↦ (1 / 2 : ℝ) * z * (1 - z)) = fun z ↦ (1 / 2 : ℝ) * z - (1 / 2 : ℝ) * z ^ 2
    by ext z; ring]
  convert ((hasDerivAt_id' y).const_mul (1 / 2 : ℝ)).sub
    ((hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)) using 1; ring

private lemma hasFDerivAt_poiseuille (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt poiseuilleStokes
      (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) ((1 / 2 : ℝ) * (1 - 2 * x 1)))) x := by
  rw [show ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) ((1 / 2 : ℝ) * (1 - 2 * x 1))) =
      (((1 / 2 : ℝ) * (1 - 2 * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) by
    ext v i; fin_cases i <;> simp [EuclideanSpace.single, smul_eq_mul, mul_comm]]
  have h0 := (hasDerivAt_poiseuille_coord (x 1)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  rw [show poiseuilleStokes = fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((1 / 2 : ℝ) * z 1 * (1 - z 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
    ext z i; fin_cases i <;> simp [poiseuilleStokes, PiLp.smul_apply, EuclideanSpace.single]]
  exact h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma velocityGrad2_poiseuille (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 poiseuilleStokes x =
      Matrix.of ![![0, (1 / 2 : ℝ) * (1 - 2 * x 1)], ![0, 0]] := by
  ext i j; rw [velocityGrad2_apply, (hasFDerivAt_poiseuille x).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

private lemma strainRate2_poiseuille (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 poiseuilleStokes x =
      Matrix.of ![![0, (1 / 4 : ℝ) * (1 - 2 * x 1)], ![(1 / 4 : ℝ) * (1 - 2 * x 1), 0]] := by
  ext i j; rw [strainRate2_apply, velocityGrad2_poiseuille x]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma hasFDerivAt_bubbleTest2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt bubbleTest2
      (ContinuousLinearMap.smulRight
        (((1 - 2 * x 0) * (x 1 * (1 - x 1))) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
          (x 0 * (1 - x 0) * (1 - 2 * x 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x := by
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 0))
      ((1 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 - 2 * x 0) (x 0) := by
      rw [show (fun r : ℝ ↦ r * (1 - r)) = fun r ↦ r - r ^ 2 by ext r; ring]
      convert (hasDerivAt_id' (x 0)).sub (hasDerivAt_pow 2 (x 0)) using 1; ring
    exact hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * (1 - z 1))
      ((1 - 2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    have hd : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 - 2 * x 1) (x 1) := by
      rw [show (fun r : ℝ ↦ r * (1 - r)) = fun r ↦ r - r ^ 2 by ext r; ring]
      convert (hasDerivAt_id' (x 1)).sub (hasDerivAt_pow 2 (x 1)) using 1; ring
    exact hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  rw [show bubbleTest2 = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (z 0 * (1 - z 0) * (z 1 * (1 - z 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
    ext z i; fin_cases i <;> simp [bubbleTest2, PiLp.smul_apply, EuclideanSpace.single]; ring]
  convert (hp0.mul hp1).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) using 1
  ext v i; fin_cases i <;> simp [EuclideanSpace.single, smul_eq_mul]; ring

private lemma velocityGrad2_bubbleTest2 (x : EuclideanSpace ℝ (Fin 2)) :
    velocityGrad2 bubbleTest2 x =
      Matrix.of ![![(1 - 2 * x 0) * (x 1 * (1 - x 1)), x 0 * (1 - x 0) * (1 - 2 * x 1)],
        ![0, 0]] := by
  ext i j; rw [velocityGrad2_apply, (hasFDerivAt_bubbleTest2 x).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

private lemma strainRate2_bubbleTest2 (x : EuclideanSpace ℝ (Fin 2)) :
    strainRate2 bubbleTest2 x =
      Matrix.of ![![(1 - 2 * x 0) * (x 1 * (1 - x 1)),
        (1 / 2 : ℝ) * (x 0 * (1 - x 0) * (1 - 2 * x 1))],
        ![(1 / 2 : ℝ) * (x 0 * (1 - x 0) * (1 - 2 * x 1)), 0]] := by
  ext i j; rw [strainRate2_apply, velocityGrad2_bubbleTest2 x]
  fin_cases i <;> fin_cases j <;> simp; ring

/-- **Non-vacuity benchmark instantiation of Tonelli's direct method for the Stokesian energy** on
`unitSquare2` with `j(t, s) = (1 / 2) t² + 2 s²` (`c = 2`, `ψ₁ = t`, `ψ₂ = 2`) and the 1D span of
`bubbleTest2`. -/
theorem exists_stokesFieldEnergy_nontrivial_witness :
    let D : ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :=
      { toFun := fun c x ↦ c • strainRate2 bubbleTest2 x
        map_add' := fun a b ↦ funext fun x ↦ add_smul a b (strainRate2 bubbleTest2 x)
        map_smul' := fun r a ↦ funext fun x ↦ mul_smul r a (strainRate2 bubbleTest2 x) }
    let j : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 ^ 2 + 2 * p.2 ^ 2
    let Φ : ℝ → ℝ := fun c ↦ c * (∫ x in unitSquare2, (bubbleTest2 x) 0) - c ^ 2
    ∃! c₀ : ℝ, c₀ ∈ (Set.univ : Set ℝ) ∧
      IsMinOn (stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ) Set.univ c₀ ∧ c₀ ≠ 0 ∧
      ∀ v : ℝ, (∫ x in unitSquare2, doubleContract2
        (cauchyStress2 0 (isotropicModel2 (fun q ↦ q.1) (fun _ ↦ 2)) (D c₀ x)) (D v x)) =
        v * (∫ x in unitSquare2, (bubbleTest2 x) 0) - 2 * c₀ * v := by
  intro D j Φ
  have hD_symm : ∀ c x, (D c x).IsSymm := fun c x ↦ by
    change (c • strainRate2 bubbleTest2 x).IsSymm; exact (isSymm_strainRate2 bubbleTest2 x).smul c
  have hcont_b : Continuous bubbleTest2 := by
    rw [show bubbleTest2 = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (z 0 * (1 - z 0) * (z 1 * (1 - z 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext z i; fin_cases i <;> simp [bubbleTest2, PiLp.smul_apply, EuclideanSpace.single]; ring]
    have hx0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hx1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    fun_prop
  have hcont_D : Continuous (strainRate2 bubbleTest2) := by
    rw [show strainRate2 bubbleTest2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.of ![![(1 - 2 * x 0) * (x 1 * (1 - x 1)),
          (1 / 2 : ℝ) * (x 0 * (1 - x 0) * (1 - 2 * x 1))],
          ![(1 / 2 : ℝ) * (x 0 * (1 - x 0) * (1 - 2 * x 1)), 0]] by
      ext x i j; exact congrFun (congrFun (strainRate2_bubbleTest2 x) i) j]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
    have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
    fin_cases i <;> fin_cases j <;> fun_prop
  have hopen_pos : IsOpen {x ∈ unitSquare2 | 0 < (strainRate2 bubbleTest2 x) 0 0} :=
    isOpen_unitSquare2.inter
      (isOpen_lt continuous_const ((continuous_apply 0).comp ((continuous_apply 0).comp hcont_D)))
  have hmeas_pos : 0 < (volume.restrict unitSquare2)
      {x ∈ unitSquare2 | 0 < (strainRate2 bubbleTest2 x) 0 0} := by
    rw [Measure.restrict_apply hopen_pos.measurableSet,
      inter_eq_left.mpr (by rintro _ ⟨hx1, _⟩; exact hx1)]
    exact hopen_pos.measure_pos volume ⟨!₂[1 / 4, 1 / 2],
      ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        by rw [strainRate2_bubbleTest2]; norm_num⟩⟩
  have hD_inj : ∀ c : ℝ, (∀ᵐ x ∂volume.restrict unitSquare2, D c x = 0) → c = 0 := fun c hc ↦ by
    by_contra hc0
    have hsub : ({x ∈ unitSquare2 | 0 < (strainRate2 bubbleTest2 x) 0 0} :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆ {x | D c x ≠ 0} := by
      rintro x ⟨_, hx2⟩ hDx
      have h00 : c * (strainRate2 bubbleTest2 x) 0 0 = 0 := by
        simpa [D] using congrFun (congrFun hDx 0) 0
      exact (mul_eq_zero.mp h00).elim hc0 hx2.ne'
    exact hmeas_pos.ne' (measure_mono_null hsub (ae_iff.mp hc))
  have hj_strict : StrictConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) j :=
    ⟨convex_univ.prod (convex_Ici 0), fun p _ q _ hpq a b ha hb hab ↦
      (strictConvexOn_quad2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)).2
        (mem_univ p) (mem_univ q) hpq ha hb hab⟩
  have hj_min0 : ∀ t s : ℝ, 0 ≤ s → j (t, 0) ≤ j (t, s) := fun t s _ ↦ by
    dsimp only [j]; nlinarith [sq_nonneg s]
  have hΦ_concave : ConcaveOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun c₁ _ c₂ _ a b ha hb hab ↦ ?_⟩
    have hdiff : Φ (a • c₁ + b • c₂) - (a • Φ c₁ + b • Φ c₂) = a * b * (c₁ - c₂) ^ 2 := by
      dsimp only [Φ]; simp only [smul_eq_mul]; rw [show a = 1 - b by linarith]; ring
    linarith [show 0 ≤ a * b * (c₁ - c₂) ^ 2 by positivity]
  let I_b : ℝ := ∫ x in unitSquare2, (bubbleTest2 x) 0
  let K_j : ℝ := ∫ x in unitSquare2, j (principalInvariants2 (strainRate2 bubbleTest2 x))
  have hK_int : IntegrableOn (fun x ↦ j (principalInvariants2 (strainRate2 bubbleTest2 x)))
      unitSquare2 := by
    refine integrableOn_unitSquare2_of_continuous ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        j (principalInvariants2 (strainRate2 bubbleTest2 x))) =
        fun x ↦ (1 / 2 : ℝ) * ((strainRate2 bubbleTest2 x) 0 0 +
          (strainRate2 bubbleTest2 x) 1 1) ^ 2 +
          2 * ((((strainRate2 bubbleTest2 x) 0 0 - (strainRate2 bubbleTest2 x) 1 1) / 2) ^ 2 +
            (strainRate2 bubbleTest2 x) 0 1 ^ 2) by
      ext x; dsimp only [j, principalInvariants2_def]
      rw [tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 bubbleTest2 x)]
      simp [Matrix.trace, Fin.sum_univ_two]]
    have hc00 : Continuous fun x ↦ (strainRate2 bubbleTest2 x) 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp hcont_D)
    have hc11 : Continuous fun x ↦ (strainRate2 bubbleTest2 x) 1 1 :=
      (continuous_apply 1).comp ((continuous_apply 1).comp hcont_D)
    have hc01 : Continuous fun x ↦ (strainRate2 bubbleTest2 x) 0 1 :=
      (continuous_apply 1).comp ((continuous_apply 0).comp hcont_D)
    exact (continuous_const.mul ((hc00.add hc11).pow 2)).add
      (continuous_const.mul ((((hc00.sub hc11).div_const 2).pow 2).add (hc01.pow 2)))
  have hj_scale : ∀ c : ℝ, ∀ x, j (principalInvariants2 (D c x)) =
      c ^ 2 * j (principalInvariants2 (strainRate2 bubbleTest2 x)) := fun c x ↦ by
    have hDx : D c x = c • strainRate2 bubbleTest2 x := rfl
    dsimp only [j]
    rw [principalInvariants2_def, principalInvariants2_def, hDx]
    dsimp only
    rw [Matrix.trace_smul, deviatoric2_smul, tensorHalfNorm2_smul, smul_eq_mul, mul_pow, mul_pow,
      sq_abs]
    ring
  have hint_j : ∀ c : ℝ, IntegrableOn (fun x ↦ j (principalInvariants2 (D c x))) unitSquare2 :=
    fun c ↦ by
      change Integrable (fun x ↦ j (principalInvariants2 (D c x))) (volume.restrict unitSquare2)
      simp_rw [hj_scale c]
      exact hK_int.const_mul (c ^ 2)
  have hint_p : ∀ c : ℝ, IntegrableOn (fun x ↦ (0 : ℝ) * (D c x).trace) unitSquare2 := fun c ↦ by
    simp only [zero_mul]; exact integrableOn_zero
  have hE_eq : ∀ c : ℝ, stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ c =
      (K_j + 1) * c ^ 2 - I_b * c := fun c ↦ by
    rw [stokesFieldEnergy_def]; simp only [zero_mul, sub_zero]
    have hint : (∫ x in unitSquare2, j (principalInvariants2 (D c x))) = c ^ 2 * K_j := by
      simp_rw [hj_scale c]; exact integral_const_mul (c ^ 2) _
    rw [hint]; change c ^ 2 * K_j - (c * I_b - c ^ 2) = (K_j + 1) * c ^ 2 - I_b * c; ring
  have hK_nn : 0 ≤ K_j := setIntegral_nonneg isOpen_unitSquare2.measurableSet fun x _ ↦ by
    dsimp only [j]; positivity
  have hlsc : LowerSemicontinuous (stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ) := by
    rw [show stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ =
        fun c ↦ (K_j + 1) * c ^ 2 - I_b * c from funext hE_eq]
    exact ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)).lowerSemicontinuous
  have hcoerc : TauCeti.IsNormCoercive
      (fun c : ℝ ↦ (stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ c : EReal)) := by
    refine TauCeti.isNormCoercive_of_rpow_norm_le (α := 1 / 2) (β := I_b ^ 2 / 2) (p := 2)
      (by norm_num) (by norm_num) fun c ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [hE_eq c, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (c - I_b)]
  obtain ⟨c₀, hc₀, hc₀_uniq⟩ := existsUnique_isMinOn_stokesFieldEnergy
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hD_symm hD_inj
    hj_strict hj_min0 hΦ_concave hint_j hint_p hlsc hcoerc
  have hIb_val : I_b = 1 / 36 := by
    have hcont_b0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (bubbleTest2 x) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp hcont_b
    change ∫ x in unitSquare2, (bubbleTest2 x) 0 = 1 / 36
    rw [setIntegral_unitSquare2 (integrableOn_unitSquare2_of_continuous hcont_b0)]
    have hfn : ∀ x₀ x₁ : ℝ, (bubbleTest2 !₂[x₀, x₁]) 0 = (x₀ * (1 - x₀)) * (x₁ * (1 - x₁)) :=
      fun x₀ x₁ ↦ by simp [bubbleTest2]; ring
    simp_rw [hfn, intervalIntegral.integral_const_mul, integral_quad_bubble_01,
      intervalIntegral.integral_mul_const, integral_quad_bubble_01]
    norm_num
  have hc₀_ne : c₀ ≠ 0 := by
    intro hzero
    have hden : 0 < K_j + 1 := by linarith
    have hc1 : stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ (I_b / (2 * (K_j + 1))) <
        stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ 0 := by
      rw [hE_eq, hE_eq]
      have hval : (K_j + 1) * (I_b / (2 * (K_j + 1))) ^ 2 -
          I_b * (I_b / (2 * (K_j + 1))) = - (I_b ^ 2 / (4 * (K_j + 1))) := by
        field_simp [hden.ne']; ring
      rw [hval, hIb_val]; norm_num; positivity
    linarith [isMinOn_iff.mp (hzero ▸ hc₀.2) (I_b / (2 * (K_j + 1))) (mem_univ _)]
  have hconv_E : ConvexOn ℝ Set.univ (stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ) :=
    (strictConvexOn_stokesFieldEnergy hD_symm hD_inj hj_strict hj_min0 hΦ_concave hint_j
      hint_p).convexOn
  have hderiv_E : ∀ u v : ℝ, HasDerivAt
      (fun ε : ℝ ↦ stokesFieldEnergy unitSquare2 D j (fun _ ↦ 0) Φ (u + ε • v))
      ((∫ x in unitSquare2, doubleContract2
        (cauchyStress2 0 (isotropicModel2 (fun q ↦ q.1) (fun _ ↦ 2)) (D u x)) (D v x)) -
        (v * I_b - 2 * u * v)) 0 := fun u v ↦ by
    have hdc_id : ∀ x : EuclideanSpace ℝ (Fin 2),
        doubleContract2 (cauchyStress2 0 (isotropicModel2 (fun q ↦ q.1) (fun _ ↦ 2)) (D u x))
          (D v x) = 2 * u * v * j (principalInvariants2 (strainRate2 bubbleTest2 x)) := fun x ↦ by
      rw [cauchyStress2_def, isotropicModel2_def, neg_zero, zero_smul, zero_add,
        doubleContract2_add_left, doubleContract2_smul_left, doubleContract2_smul_left,
        doubleContract2_one_left]
      have hdc_self : doubleContract2 (deviatoric2 (strainRate2 bubbleTest2 x))
          (deviatoric2 (strainRate2 bubbleTest2 x)) =
          2 * tensorHalfNorm2 (deviatoric2 (strainRate2 bubbleTest2 x)) ^ 2 := by
        rw [doubleContract2_deviatoric2_right,
          doubleContract2_deviatoric2_self (isSymm_strainRate2 _ _)]
      have htr : (D u x).trace = u * (strainRate2 bubbleTest2 x).trace := by
        simp [D, Matrix.trace_smul]
      have htrv : (D v x).trace = v * (strainRate2 bubbleTest2 x).trace := by
        simp [D, Matrix.trace_smul]
      have hdc_dev : doubleContract2 (deviatoric2 (D u x)) (D v x) =
          u * v * (2 * tensorHalfNorm2 (deviatoric2 (strainRate2 bubbleTest2 x)) ^ 2) := by
        change doubleContract2 (deviatoric2 (u • strainRate2 bubbleTest2 x))
            (v • strainRate2 bubbleTest2 x) = _
        rw [← doubleContract2_deviatoric2_right, deviatoric2_smul, deviatoric2_smul,
          doubleContract2_smul_left, doubleContract2_smul_right, hdc_self]; ring
      rw [principalInvariants2_fst, htr, htrv, hdc_dev]
      dsimp only [j]; simp only [principalInvariants2_def]; ring
    have hint_dc : (∫ x in unitSquare2, doubleContract2
        (cauchyStress2 0 (isotropicModel2 (fun q ↦ q.1) (fun _ ↦ 2)) (D u x)) (D v x)) =
        2 * u * v * K_j := by
      simp_rw [hdc_id]; exact integral_const_mul (2 * u * v) _
    simp_rw [smul_eq_mul, hE_eq, hint_dc]
    have hd_arg : HasDerivAt (fun ε : ℝ ↦ u + ε * v) v 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add u using 1; ring
    convert ((hd_arg.pow 2).const_mul (K_j + 1)).sub (hd_arg.const_mul I_b) using 1; ring
  exact ⟨c₀, ⟨hc₀.1, hc₀.2, hc₀_ne,
      (isMinOn_stokesFieldEnergy_iff_weakStokes hconv_E hderiv_E c₀).mp hc₀.2⟩,
    fun y ⟨hy1, hy2, _, _⟩ ↦ hc₀_uniq y ⟨hy1, hy2⟩⟩

/-- **Counterexample for the factor-of-2 discrepancy in the unrescaled shear derivative.**
On `unitSquare2` with
`ψ₁ = 0`, `ψ₂ = 2`, `f₀ = (1, 0)`, `poiseuilleStokes` solves strong and weak Stokes balance, yet
under `j(t, s) = s²` (`∂_2 j = ψ₂ s`), `J'(poiseuilleStokes)(bubbleTest2) < 0` and
`J(2 • poiseuilleStokes) < J(poiseuilleStokes)`. -/
theorem stokes_variation_eq259_factor_two_counterexample :
    let ψ₁ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ψ₂ : ℝ × ℝ → ℝ := fun _ ↦ 2
    let j : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
    let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let Φ : VelocityField2 → ℝ := fun u ↦ ∫ x in unitSquare2, ⟪f₀, u x⟫_ℝ
    (∀ t s : ℝ, HasDerivAt (fun r : ℝ ↦ j (r, s)) (ψ₁ (t, s)) t ∧
      HasDerivAt (fun r : ℝ ↦ j (t, r)) (ψ₂ (t, s) * s) s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      -(WithLp.toLp 2 fun i : Fin 2 ↦
          ∑ k : Fin 2, fderiv ℝ (fun z ↦
            cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) i k) x
            (EuclideanSpace.single k 1)) = f₀) ∧
    (∫ x in unitSquare2, (doubleContract2
        (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
        (strainRate2 bubbleTest2 x) - ⟪f₀, bubbleTest2 x⟫_ℝ)) = 0 ∧
    (∃ d : ℝ, d < 0 ∧
      HasDerivAt (fun ε : ℝ ↦
        stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ (poiseuilleStokes + ε • bubbleTest2)) d 0) ∧
    stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ ((2 : ℝ) • poiseuilleStokes) <
      stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ poiseuilleStokes := by
  intro ψ₁ ψ₂ j f₀ Φ
  have hσ_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) =
        Matrix.of ![![0, (1 / 2 : ℝ) * (1 - 2 * z 1)],
          ![(1 / 2 : ℝ) * (1 - 2 * z 1), 0]] := fun z ↦ by
    rw [cauchyStress2_def, isotropicModel2_def, neg_zero, zero_smul, zero_add]
    have hdev : deviatoric2 (strainRate2 poiseuilleStokes z) = strainRate2 poiseuilleStokes z := by
      rw [deviatoric2_eq_self_iff, strainRate2_poiseuille]; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hdev, strainRate2_poiseuille]
    ext i k; fin_cases i <;> fin_cases k <;> simp [ψ₂] <;> ring
  have hx0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hx1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hint_b0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪f₀, bubbleTest2 x⟫_ℝ)
      unitSquare2 := by
    refine integrableOn_unitSquare2_of_continuous ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪f₀, bubbleTest2 x⟫_ℝ) =
        fun x ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1) by
      ext x; simp [f₀, bubbleTest2, PiLp.inner_apply, Fin.sum_univ_two]]
    fun_prop
  have hIb : ∫ x in unitSquare2, ⟪f₀, bubbleTest2 x⟫_ℝ = 1 / 36 := by
    rw [setIntegral_unitSquare2 hint_b0]
    have hfn : ∀ x₀ x₁ : ℝ, ⟪f₀, bubbleTest2 !₂[x₀, x₁]⟫_ℝ =
        (x₀ * (1 - x₀)) * (x₁ * (1 - x₁)) := fun x₀ x₁ ↦ by
      simp [f₀, bubbleTest2, PiLp.inner_apply, Fin.sum_univ_two]; ring
    simp_rw [hfn, intervalIntegral.integral_const_mul, integral_quad_bubble_01,
      intervalIntegral.integral_mul_const, integral_quad_bubble_01]; norm_num
  have hweak_0 : (∫ x in unitSquare2, (doubleContract2
      (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
      (strainRate2 bubbleTest2 x) - ⟪f₀, bubbleTest2 x⟫_ℝ)) = 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        doubleContract2 (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
          (strainRate2 bubbleTest2 x) - ⟪f₀, bubbleTest2 x⟫_ℝ) =
        fun x ↦ x 0 * (1 - x 0) * ((1 / 2 : ℝ) * (1 - 2 * x 1) ^ 2 - x 1 * (1 - x 1)) := by
      ext x; rw [hσ_eq, strainRate2_bubbleTest2, doubleContract2_def]
      rw [show ⟪f₀, bubbleTest2 x⟫_ℝ = x 0 * (1 - x 0) * x 1 * (1 - x 1) by
        simp [f₀, bubbleTest2, PiLp.inner_apply, Fin.sum_univ_two]]
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hint_w : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        doubleContract2 (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
          (strainRate2 bubbleTest2 x) - ⟪f₀, bubbleTest2 x⟫_ℝ) unitSquare2 := by
      rw [heq]; exact integrableOn_unitSquare2_of_continuous (by fun_prop)
    rw [setIntegral_unitSquare2 hint_w]
    have hpt : ∀ x₀ x₁ : ℝ,
        doubleContract2 (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂)
            (strainRate2 poiseuilleStokes !₂[x₀, x₁]))
          (strainRate2 bubbleTest2 !₂[x₀, x₁]) - ⟪f₀, bubbleTest2 !₂[x₀, x₁]⟫_ℝ =
        (x₀ * (1 - x₀)) * ((1 / 2 : ℝ) * (1 - 2 * x₁) ^ 2 - x₁ * (1 - x₁)) := fun x₀ x₁ ↦ by
      simpa using congrFun heq !₂[x₀, x₁]
    have hsub : ∀ x₀ : ℝ, ∫ x₁ in (0 : ℝ)..1,
        (x₀ * (1 - x₀)) * ((1 / 2 : ℝ) * (1 - 2 * x₁) ^ 2 - x₁ * (1 - x₁)) = 0 := fun x₀ ↦ by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, integral_one_sub_two_sq_01, integral_quad_bubble_01]
      ring
    simp_rw [hpt, hsub]; simp
  have hint_j : IntegrableOn (fun x ↦ j (principalInvariants2 (strainRate2 poiseuilleStokes x)))
      unitSquare2 := by
    refine integrableOn_unitSquare2_of_continuous ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        j (principalInvariants2 (strainRate2 poiseuilleStokes x))) =
        fun x ↦ (1 / 16 : ℝ) * (1 - 2 * x 1) ^ 2 by
      ext x; dsimp only [j, principalInvariants2_def]
      rw [tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 _ _), strainRate2_poiseuille]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
    fun_prop
  have hint_p0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪f₀, poiseuilleStokes x⟫_ℝ)
      unitSquare2 := by
    refine integrableOn_unitSquare2_of_continuous ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪f₀, poiseuilleStokes x⟫_ℝ) =
        fun x ↦ (1 / 2 : ℝ) * x 1 * (1 - x 1) by
      ext x; simp [f₀, poiseuilleStokes, PiLp.inner_apply, Fin.sum_univ_two]]
    fun_prop
  refine ⟨fun t s ↦ ⟨by simpa [ψ₁, j] using hasDerivAt_const t (s ^ 2),
      by convert hasDerivAt_pow 2 s using 1; dsimp [ψ₂]; ring⟩, ?_, hweak_0, ?_, ?_⟩
  · intro x
    have hd0 : ∀ z : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (1 - 2 * w 1)) z =
          (-1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := fun z ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (1 - 2 * r)) (-1) (z 1) := by
        rw [show (fun r : ℝ ↦ (1 / 2 : ℝ) * (1 - 2 * r)) = fun r ↦ 1 / 2 - r by ext r; ring]
        convert (hasDerivAt_const (z 1) (1 / 2 : ℝ)).sub (hasDerivAt_id' (z 1)) using 1; ring
      exact (hd.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt).fderiv
    have h00 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) 0 0) =
        fun _ ↦ 0 := by ext z; rw [hσ_eq]; rfl
    have h01 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) 0 1) =
        fun z ↦ (1 / 2 : ℝ) * (1 - 2 * z 1) := by ext z; rw [hσ_eq]; rfl
    have h10 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) 1 0) =
        fun z ↦ (1 / 2 : ℝ) * (1 - 2 * z 1) := by ext z; rw [hσ_eq]; rfl
    have h11 : (fun z : EuclideanSpace ℝ (Fin 2) ↦
        cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes z) 1 1) =
        fun _ ↦ 0 := by ext z; rw [hσ_eq]; rfl
    ext i; rw [PiLp.neg_apply, PiLp.toLp_apply, Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [h00, h01, hd0 x, fderiv_const_apply]; simp [f₀]
    · simp only [Fin.mk_one]; rw [h10, h11, hd0 x, fderiv_const_apply]; simp [f₀]
  · have hpoly : ∀ ε : ℝ,
        stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ (poiseuilleStokes + ε • bubbleTest2) =
          ((∫ x in unitSquare2, j (principalInvariants2 (strainRate2 poiseuilleStokes x))) -
            ∫ x in unitSquare2, ⟪f₀, poiseuilleStokes x⟫_ℝ) + ε * -(1 / 72 : ℝ) +
            ε ^ 2 * ∫ x in unitSquare2, tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2 := by
      intro ε
      have hu : ∀ x, DifferentiableAt ℝ poiseuilleStokes x :=
        fun x ↦ (hasFDerivAt_poiseuille x).differentiableAt
      have hv : ∀ x, DifferentiableAt ℝ bubbleTest2 x :=
        fun x ↦ (hasFDerivAt_bubbleTest2 x).differentiableAt
      have hj_exp : ∀ x,
          j (principalInvariants2 (strainRate2 (poiseuilleStokes + ε • bubbleTest2) x)) =
          j (principalInvariants2 (strainRate2 poiseuilleStokes x)) +
            ε * doubleContract2 (devStrainRate2 poiseuilleStokes x) (devStrainRate2 bubbleTest2 x) +
            ε ^ 2 * tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2 := fun x ↦ by
        have hsym := (isSymm_strainRate2 poiseuilleStokes x).add
          ((isSymm_strainRate2 bubbleTest2 x).smul ε)
        have hdev : deviatoric2 (strainRate2 (poiseuilleStokes + ε • bubbleTest2) x) =
            devStrainRate2 poiseuilleStokes x + ε • devStrainRate2 bubbleTest2 x := by
          rw [strainRate2_add_smul (hu x) (hv x) ε, deviatoric2_add, deviatoric2_smul,
            devStrainRate2_def, devStrainRate2_def]
        have hdc := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hsym)
        rw [← strainRate2_add_smul (hu x) (hv x) ε, hdev] at hdc
        have hdp := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq
          (isSymm_devStrainRate2 poiseuilleStokes x)
        have hdb := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq
          (isSymm_devStrainRate2 bubbleTest2 x)
        have hexp : doubleContract2 (devStrainRate2 poiseuilleStokes x +
            ε • devStrainRate2 bubbleTest2 x)
            (devStrainRate2 poiseuilleStokes x + ε • devStrainRate2 bubbleTest2 x) =
            doubleContract2 (devStrainRate2 poiseuilleStokes x)
                (devStrainRate2 poiseuilleStokes x) +
              2 * ε * doubleContract2 (devStrainRate2 poiseuilleStokes x)
                (devStrainRate2 bubbleTest2 x) +
              ε ^ 2 * doubleContract2 (devStrainRate2 bubbleTest2 x)
                (devStrainRate2 bubbleTest2 x) := by
          rw [doubleContract2_add_left, doubleContract2_add_right, doubleContract2_add_right,
            doubleContract2_smul_left, doubleContract2_smul_right, doubleContract2_smul_left,
            doubleContract2_smul_right,
            doubleContract2_comm (devStrainRate2 bubbleTest2 x) (devStrainRate2 poiseuilleStokes x)]
          ring
        dsimp only [j, principalInvariants2_def]
        rw [devStrainRate2_def, hdev, ← devStrainRate2_def]
        rw [hdc, hdp, hdb] at hexp
        linear_combination hexp / 2
      have hcross : (∫ x in unitSquare2, doubleContract2 (devStrainRate2 poiseuilleStokes x)
          (devStrainRate2 bubbleTest2 x)) = 1 / 72 := by
        have hEq : (fun x ↦ doubleContract2 (devStrainRate2 poiseuilleStokes x)
            (devStrainRate2 bubbleTest2 x)) =
            fun x ↦ (1 / 2 : ℝ) * doubleContract2 (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂)
              (strainRate2 poiseuilleStokes x)) (strainRate2 bubbleTest2 x) := by
          ext x; rw [cauchyStress2_def, isotropicModel2_def, neg_zero, zero_smul, zero_add,
            doubleContract2_add_left, doubleContract2_smul_left,
            ← doubleContract2_deviatoric2_right, devStrainRate2_def, devStrainRate2_def]
          simp only [ψ₂, doubleContract2_zero_left]; ring
        have hint_c : IntegrableOn (fun x ↦ doubleContract2
            (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
            (strainRate2 bubbleTest2 x)) unitSquare2 := by
          refine integrableOn_unitSquare2_of_continuous ?_
          rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ doubleContract2
              (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
              (strainRate2 bubbleTest2 x)) =
              fun x ↦ (1 / 2 : ℝ) * (1 - 2 * x 1) * (x 0 * (1 - x 0) * (1 - 2 * x 1)) by
            ext x; rw [hσ_eq, strainRate2_bubbleTest2, doubleContract2_def]
            simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            ring]
          fun_prop
        have hdiff0 : (∫ x in unitSquare2, doubleContract2
            (cauchyStress2 0 (isotropicModel2 ψ₁ ψ₂) (strainRate2 poiseuilleStokes x))
            (strainRate2 bubbleTest2 x)) = ∫ x in unitSquare2, ⟪f₀, bubbleTest2 x⟫_ℝ := by
          linarith [integral_sub hint_c hint_b0, hweak_0]
        rw [hEq, integral_const_mul, hdiff0, hIb]; norm_num
      have hint2 : IntegrableOn (fun x ↦ doubleContract2 (devStrainRate2 poiseuilleStokes x)
          (devStrainRate2 bubbleTest2 x)) unitSquare2 := by
        refine integrableOn_unitSquare2_of_continuous ?_
        rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ doubleContract2
            (devStrainRate2 poiseuilleStokes x) (devStrainRate2 bubbleTest2 x)) =
            fun x ↦ (1 / 4 : ℝ) * (1 - 2 * x 1) * (x 0 * (1 - x 0) * (1 - 2 * x 1)) by
          ext x; rw [devStrainRate2_def, devStrainRate2_def, doubleContract2_deviatoric2_right]
          have hdev : deviatoric2 (strainRate2 poiseuilleStokes x) =
              strainRate2 poiseuilleStokes x := by
            rw [deviatoric2_eq_self_iff, strainRate2_poiseuille]
            simp [Matrix.trace, Fin.sum_univ_two]
          rw [hdev, strainRate2_poiseuille, strainRate2_bubbleTest2, doubleContract2_def]
          simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]; ring]
        fun_prop
      have hint3 : IntegrableOn (fun x ↦ tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2)
          unitSquare2 := by
        refine integrableOn_unitSquare2_of_continuous ?_
        rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
            tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2) =
            fun x ↦ (((1 - 2 * x 0) * (x 1 * (1 - x 1))) / 2) ^ 2 +
              ((1 / 2 : ℝ) * (x 0 * (1 - x 0) * (1 - 2 * x 1))) ^ 2 by
          ext x; rw [devStrainRate2_def,
            tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 _ _),
            strainRate2_bubbleTest2]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
        fun_prop
      have hint12 : Integrable (fun x ↦
          j (principalInvariants2 (strainRate2 poiseuilleStokes x)) +
            ε * doubleContract2 (devStrainRate2 poiseuilleStokes x) (devStrainRate2 bubbleTest2 x))
          (volume.restrict unitSquare2) := hint_j.integrable.add (hint2.integrable.const_mul ε)
      have hint_j_split : (∫ x in unitSquare2,
          j (principalInvariants2 (strainRate2 (poiseuilleStokes + ε • bubbleTest2) x))) =
          (∫ x in unitSquare2, j (principalInvariants2 (strainRate2 poiseuilleStokes x))) +
            ε * (1 / 72 : ℝ) +
            ε ^ 2 * ∫ x in unitSquare2, tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2 := by
        simp_rw [hj_exp]
        rw [integral_add hint12 (hint3.integrable.const_mul (ε ^ 2)),
          integral_add hint_j.integrable (hint2.integrable.const_mul ε),
          integral_const_mul, integral_const_mul, hcross]
      rw [stokesEnergy_def]; simp only [zero_mul, sub_zero]; rw [hint_j_split]
      dsimp only [Φ]
      have hΦ_exp : (∫ x in unitSquare2, ⟪f₀, (poiseuilleStokes + ε • bubbleTest2) x⟫_ℝ) =
          (∫ x in unitSquare2, ⟪f₀, poiseuilleStokes x⟫_ℝ) + ε * (1 / 36 : ℝ) := by
        have hfn : (fun x ↦ ⟪f₀, (poiseuilleStokes + ε • bubbleTest2) x⟫_ℝ) =
            fun x ↦ ⟪f₀, poiseuilleStokes x⟫_ℝ + ε * ⟪f₀, bubbleTest2 x⟫_ℝ := by
          ext x; simp [inner_add_right, inner_smul_right]
        rw [hfn, integral_add hint_p0 (hint_b0.const_mul ε), integral_const_mul, hIb]
      rw [hΦ_exp]; ring
    refine ⟨-(1 / 72 : ℝ), by norm_num, ?_⟩
    simp_rw [hpoly]
    have h1 : HasDerivAt (fun ε : ℝ ↦ ((∫ x in unitSquare2, j (principalInvariants2
        (strainRate2 poiseuilleStokes x))) - ∫ x in unitSquare2, ⟪f₀, poiseuilleStokes x⟫_ℝ) +
        ε * -(1 / 72 : ℝ)) (-(1 / 72 : ℝ)) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).mul_const (-(1 / 72 : ℝ))).const_add _ using 1; ring
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 *
        ∫ x in unitSquare2, tensorHalfNorm2 (devStrainRate2 bubbleTest2 x) ^ 2) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const _ using 1; ring
    convert h1.add h2 using 1; ring
  · have hK_val : (∫ x in unitSquare2, j (principalInvariants2 (strainRate2 poiseuilleStokes x))) =
        1 / 48 := by
      rw [setIntegral_unitSquare2 hint_j]
      have heq : ∀ x₀ x₁ : ℝ, j (principalInvariants2 (strainRate2 poiseuilleStokes !₂[x₀, x₁])) =
          (1 / 16 : ℝ) * (1 - 2 * x₁) ^ 2 := fun x₀ x₁ ↦ by
        dsimp only [j, principalInvariants2_def]
        rw [tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 _ _),
          strainRate2_poiseuille]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      simp_rw [heq, intervalIntegral.integral_const_mul, integral_one_sub_two_sq_01]; simp; norm_num
    have hP_val : Φ poiseuilleStokes = 1 / 12 := by
      change ∫ x in unitSquare2, ⟪f₀, poiseuilleStokes x⟫_ℝ = 1 / 12
      rw [setIntegral_unitSquare2 hint_p0]
      have heq : ∀ x₀ x₁ : ℝ, ⟪f₀, poiseuilleStokes !₂[x₀, x₁]⟫_ℝ =
          (1 / 2 : ℝ) * (x₁ * (1 - x₁)) := fun x₀ x₁ ↦ by
        simp [f₀, poiseuilleStokes, PiLp.inner_apply, Fin.sum_univ_two]; ring
      simp_rw [heq, intervalIntegral.integral_const_mul, integral_quad_bubble_01]; simp; norm_num
    have h2_scale : ∀ x : EuclideanSpace ℝ (Fin 2),
        j (principalInvariants2 (strainRate2 ((2 : ℝ) • poiseuilleStokes) x)) =
          4 * j (principalInvariants2 (strainRate2 poiseuilleStokes x)) := fun x ↦ by
      have hs2 : strainRate2 ((2 : ℝ) • poiseuilleStokes) x =
          (2 : ℝ) • strainRate2 poiseuilleStokes x := by
        have hf := ((hasFDerivAt_poiseuille x).const_smul (2 : ℝ)).fderiv
        have hvg : velocityGrad2 ((2 : ℝ) • poiseuilleStokes) x =
            (2 : ℝ) • velocityGrad2 poiseuilleStokes x := by
          ext i k; rw [velocityGrad2_apply, hf, velocityGrad2_poiseuille x]
          fin_cases i <;> fin_cases k <;> simp [smul_apply, smul_eq_mul]
        rw [strainRate2_def, hvg, strainRate2_def, Matrix.transpose_smul, ← smul_add,
          smul_comm]
      dsimp only [j, principalInvariants2_def]
      rw [hs2, deviatoric2_smul, tensorHalfNorm2_smul, abs_of_nonneg (by norm_num)]; ring
    have h2_Φ : Φ ((2 : ℝ) • poiseuilleStokes) = 2 * Φ poiseuilleStokes := by
      dsimp only [Φ]
      rw [show (fun x ↦ ⟪f₀, ((2 : ℝ) • poiseuilleStokes) x⟫_ℝ) =
          fun x ↦ 2 * ⟪f₀, poiseuilleStokes x⟫_ℝ by
        ext x; simp [inner_smul_right], integral_const_mul]
    rw [stokesEnergy_def, stokesEnergy_def]; simp only [zero_mul, sub_zero]
    simp_rw [h2_scale]; rw [integral_const_mul, h2_Φ, hK_val, hP_val]; norm_num

/-- **Counterexample for the sign of `Φ` in the Stokes energy functional.** Since
`stokesEnergy` subtracts `Φ(u)`, a strictly convex potential `j` together with a strictly
convex `Φ(u) = 100 ∫_Ω ‖u‖²` renders `stokesEnergy Ω j 0 Φ` non-convex. -/
theorem stokes_energy_convex_phi_not_convex_counterexample :
    let j : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.1 ^ 2 + p.2 ^ 2
    let Φ : VelocityField2 → ℝ := fun u ↦ 100 * ∫ x in unitSquare2, ‖u x‖ ^ 2
    StrictConvexOn ℝ Set.univ j ∧
      (∀ t s : ℝ, 0 ≤ s → j (t, 0) ≤ j (t, s)) ∧
      (∀ u v : VelocityField2, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        Continuous u → Continuous v → (∃ x ∈ unitSquare2, u x ≠ v x) →
        Φ (a • u + b • v) < a * Φ u + b * Φ v) ∧
      ¬ ConvexOn ℝ Set.univ (stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ) := by
  intro j Φ
  have hj_sc : StrictConvexOn ℝ Set.univ j := by
    convert strictConvexOn_quad2 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) using 1
    ext p; simp [j]
  refine ⟨hj_sc, fun t s _ ↦ by dsimp [j]; nlinarith [sq_nonneg s], ?_, ?_⟩
  · intro u v a b ha hb hab hu hv ⟨x₀, hx₀, hne⟩
    have hpt : ∀ x, ‖(a • u + b • v) x‖ ^ 2 =
        a * ‖u x‖ ^ 2 + b * ‖v x‖ ^ 2 - a * b * ‖u x - v x‖ ^ 2 := fun x ↦ by
      have h1 : ‖a • u x + b • v x‖ ^ 2 =
          a ^ 2 * ‖u x‖ ^ 2 + 2 * a * b * ⟪u x, v x⟫_ℝ + b ^ 2 * ‖v x‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ha, abs_of_pos hb, mul_pow, mul_pow, real_inner_smul_left,
          real_inner_smul_right]; ring
      have h2 : 2 * ⟪u x, v x⟫_ℝ = ‖u x‖ ^ 2 + ‖v x‖ ^ 2 - ‖u x - v x‖ ^ 2 := by
        linarith [norm_sub_sq_real (u x) (v x)]
      have h3 : (a • u + b • v) x = a • u x + b • v x := rfl
      have hsub : 2 * a * b * ⟪u x, v x⟫_ℝ =
          a * b * (‖u x‖ ^ 2 + ‖v x‖ ^ 2 - ‖u x - v x‖ ^ 2) := by
        calc 2 * a * b * ⟪u x, v x⟫_ℝ = a * b * (2 * ⟪u x, v x⟫_ℝ) := by ring
          _ = _ := by rw [h2]
      rw [h3, h1, hsub, show a = 1 - b by linarith]; ring
    have hcont_diff : Continuous (fun x ↦ ‖u x - v x‖ ^ 2) := (hu.sub hv).norm.pow 2
    have hopen : IsOpen {x ∈ unitSquare2 | 0 < ‖u x - v x‖ ^ 2} :=
      isOpen_unitSquare2.inter (isOpen_lt continuous_const hcont_diff)
    have hpos_m : 0 < (volume.restrict unitSquare2) {x ∈ unitSquare2 | 0 < ‖u x - v x‖ ^ 2} := by
      rw [Measure.restrict_apply hopen.measurableSet,
        inter_eq_left.mpr (by rintro _ ⟨hx1, _⟩; exact hx1)]
      exact hopen.measure_pos volume
        ⟨x₀, hx₀, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))⟩
    have hsub : ({x ∈ unitSquare2 | 0 < ‖u x - v x‖ ^ 2} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {x | ‖u x - v x‖ ^ 2 ≠ 0} := fun _ hx ↦ hx.2.ne'
    have hdiff_pos : 0 < ∫ x in unitSquare2, ‖u x - v x‖ ^ 2 :=
      (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrableOn_unitSquare2_of_continuous hcont_diff)).mpr
        (hpos_m.trans_le (measure_mono hsub))
    have hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) unitSquare2 :=
      integrableOn_unitSquare2_of_continuous (hu.norm.pow 2)
    have hint_v : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) unitSquare2 :=
      integrableOn_unitSquare2_of_continuous (hv.norm.pow 2)
    have hint_d : IntegrableOn (fun x ↦ ‖u x - v x‖ ^ 2) unitSquare2 :=
      integrableOn_unitSquare2_of_continuous hcont_diff
    have hint_ab : Integrable (fun x ↦ a * ‖u x‖ ^ 2 + b * ‖v x‖ ^ 2)
        (volume.restrict unitSquare2) :=
      (hint_u.integrable.const_mul a).add (hint_v.integrable.const_mul b)
    dsimp only [Φ]; simp_rw [hpt]
    rw [integral_sub hint_ab (hint_d.integrable.const_mul (a * b)),
      integral_add (hint_u.integrable.const_mul a) (hint_v.integrable.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hpos_ab : 0 < a * b := mul_pos ha hb
    nlinarith
  · intro hconv
    let u₁ : VelocityField2 := fun x ↦ !₂[x 0, 0]
    have hu₁_fderiv : ∀ x, HasFDerivAt u₁ (ContinuousLinearMap.smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x := fun x ↦ by
      rw [show u₁ = fun z : EuclideanSpace ℝ (Fin 2) ↦
          z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
        ext z i; fin_cases i <;> simp [u₁, PiLp.smul_apply, EuclideanSpace.single]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.smul_const _
    have hDu₁ : ∀ x, strainRate2 u₁ x = Matrix.of ![![1, 0], ![0, 0]] := fun x ↦ by
      ext i k; rw [strainRate2_apply, velocityGrad2_apply, velocityGrad2_apply,
        (hu₁_fderiv x).fderiv]
      fin_cases i <;> fin_cases k <;> simp [EuclideanSpace.single]; norm_num
    have hj_u₁ : ∀ x, j (principalInvariants2 (strainRate2 u₁ x)) = 3 / 4 := fun x ↦ by
      dsimp only [j, principalInvariants2_def]
      rw [tensorHalfNorm2_deviatoric2_sq_of_isSymm (isSymm_strainRate2 _ _), hDu₁]
      simp [Matrix.trace, Fin.sum_univ_two]; norm_num
    have hint_n1 : IntegrableOn (fun x ↦ ‖u₁ x‖ ^ 2) unitSquare2 := by
      refine integrableOn_unitSquare2_of_continuous ?_
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖u₁ x‖ ^ 2) = fun x ↦ x 0 ^ 2 by
        ext x; rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.pow 2
    have hnorm_u₁ : ∫ x in unitSquare2, ‖u₁ x‖ ^ 2 = 1 / 3 := by
      rw [setIntegral_unitSquare2 hint_n1]
      simp_rw [show ∀ x₀ x₁ : ℝ, ‖u₁ !₂[x₀, x₁]‖ ^ 2 = x₀ ^ 2 by
        intro x₀ x₁; rw [EuclideanSpace.norm_sq_eq]; simp [u₁, Fin.sum_univ_two],
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      have hG : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (r ^ 2) r :=
        fun r _ ↦ by convert (hasDerivAt_pow 3 r).div_const 3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    have hvol_Ω : (volume unitSquare2).toReal = 1 := by
      have h1 : (∫ _ in unitSquare2, (1 : ℝ)) = (volume unitSquare2).toReal := by
        simp [Measure.real_def]
      rw [← h1, setIntegral_unitSquare2 (integrableOn_unitSquare2_of_continuous continuous_const)]
      simp
    have h0D : ∀ x, strainRate2 (0 : VelocityField2) x = 0 := fun x ↦ by
      ext i k; simp [strainRate2_apply, velocityGrad2_apply]
    have hE0 : stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ 0 = 0 := by
      rw [stokesEnergy_def]; simp_rw [← trace_strainRate2_eq_divergence2, h0D]; simp [Φ, j]
    have hE1 : stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ u₁ = 3 / 4 - 100 / 3 := by
      rw [stokesEnergy_def]; simp only [zero_mul, sub_zero]; simp_rw [hj_u₁]
      rw [show (∫ _ in unitSquare2, (3 / 4 : ℝ)) = (volume unitSquare2).toReal * (3 / 4 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, Measure.real], hvol_Ω]
      dsimp only [Φ]; rw [hnorm_u₁]; norm_num
    have hE2 : stokesEnergy unitSquare2 j (fun _ ↦ 0) Φ ((2 : ℝ) • u₁) = 3 - 400 / 3 := by
      rw [stokesEnergy_def]; simp only [zero_mul, sub_zero]
      have hj2 : ∀ x, j (principalInvariants2 (strainRate2 ((2 : ℝ) • u₁) x)) = 3 := fun x ↦ by
        have hf := ((hu₁_fderiv x).const_smul (2 : ℝ)).fderiv
        have hD2 : strainRate2 ((2 : ℝ) • u₁) x = (2 : ℝ) • strainRate2 u₁ x := by
          ext i k; rw [strainRate2_apply, velocityGrad2_apply, velocityGrad2_apply, hf]
          fin_cases i <;> fin_cases k <;> simp [smul_apply, smul_eq_mul, hDu₁]; norm_num
        dsimp only [j, principalInvariants2_def]
        rw [hD2, Matrix.trace_smul, deviatoric2_smul, tensorHalfNorm2_smul,
          abs_of_nonneg (by norm_num), smul_eq_mul]
        have h1 := hj_u₁ x; dsimp only [j, principalInvariants2_def] at h1; linarith
      simp_rw [hj2]
      rw [show (∫ _ in unitSquare2, (3 : ℝ)) = (volume unitSquare2).toReal * (3 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, Measure.real], hvol_Ω]
      dsimp only [Φ]
      rw [show (∫ x in unitSquare2, ‖((2 : ℝ) • u₁) x‖ ^ 2) = 4 * ∫ x in unitSquare2, ‖u₁ x‖ ^ 2 by
        rw [show (fun x ↦ ‖((2 : ℝ) • u₁) x‖ ^ 2) = fun x ↦ 4 * ‖u₁ x‖ ^ 2 by
          ext x; rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
            mul_pow]; norm_num, integral_const_mul], hnorm_u₁]; norm_num
    have hc := hconv.2 (mem_univ (0 : VelocityField2)) (mem_univ ((2 : ℝ) • u₁))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : VelocityField2) + (1 / 2 : ℝ) • ((2 : ℝ) • u₁) = u₁ by
      rw [smul_zero, zero_add, smul_smul]; norm_num, hE0, hE1, hE2] at hc
    norm_num at hc

/-- **Necessity of nondecreasing dependence on `|dev A|`:** `j(t, s) = t² + (s - 1)²` is globally
strictly convex on `ℝ × ℝ`, yet `A ↦ j(tr A, |dev A|)` is not convex on `Elasticity.SymmMatrix2`. -/
theorem comp_principalInvariants2_not_convex_without_mono_counterexample :
    let j : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + (p.2 - 1) ^ 2
    StrictConvexOn ℝ Set.univ j ∧
      ¬ ConvexOn ℝ Elasticity.SymmMatrix2 (fun A ↦ j (principalInvariants2 A)) := by
  intro j
  refine ⟨⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩, fun hconv ↦ ?_⟩
  · have hsq : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
      by_contra hle; push Not at hle
      exact hpq (Prod.ext (by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)])
        (by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]))
    have hdiff : a * j p + b * j q - j (a • p + b • q) =
        a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
      dsimp only [j]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      rw [show a = 1 - b by linarith]; ring
    have hpos : 0 < a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    change j (a • p + b • q) < a * j p + b * j q; linarith
  · let A₁ : Matrix (Fin 2) (Fin 2) ℝ := canonicalSymm2 0 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := canonicalSymm2 0 (-1)
    have hA₁ : A₁ ∈ Elasticity.SymmMatrix2 :=
      Elasticity.mem_symmMatrix2_iff.mpr (isSymm_canonicalSymm2 0 1)
    have hA₂ : A₂ ∈ Elasticity.SymmMatrix2 :=
      Elasticity.mem_symmMatrix2_iff.mpr (isSymm_canonicalSymm2 0 (-1))
    have hmid : (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ = 0 := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [A₁, A₂, canonicalSymm2_def]
    have hinv₁ : principalInvariants2 A₁ = (0, 1) := principalInvariants2_canonicalSymm2 zero_le_one
    have hinv₂ : principalInvariants2 A₂ = (0, 1) := by
      have hneg : A₂ = (-1 : ℝ) • A₁ := by
        ext i k; fin_cases i <;> fin_cases k <;> simp [A₁, A₂, canonicalSymm2_def]
      have htr1 : A₁.trace = 0 := congrArg Prod.fst hinv₁
      have hnd1 : tensorHalfNorm2 (deviatoric2 A₁) = 1 := congrArg Prod.snd hinv₁
      rw [hneg, principalInvariants2_def, Matrix.trace_smul, deviatoric2_smul, tensorHalfNorm2_smul,
        smul_eq_mul, htr1, hnd1, show |(-1 : ℝ)| = 1 by norm_num]; norm_num
    have hc := hconv.2 hA₁ hA₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    dsimp only at hc; rw [hmid, principalInvariants2_zero, hinv₁, hinv₂] at hc
    dsimp only [j, smul_eq_mul] at hc; norm_num at hc

end WitnessesAndCounterexamples21

end Papers.arxiv_2511_10452
