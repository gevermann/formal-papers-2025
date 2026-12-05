module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyConservativeFlux
public import Papers.arxiv_2508_21427.FluxAndEntropy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of the Entropy-Conservative Flux and Rusanov Entropy-Stable Flux

Formalization of local consistency and differentiability of `ecFlux`, together with the local
Lax–Friedrichs / Rusanov entropy-stable flux (`lines 742`, `773`, `1437`) of Ferdinand Thein and
Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler
Equations with Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Smoothness and local consistency**: `differentiableAt_consPressure`,
  `differentiableAt_consVelocity`, `differentiableAt_ecFlux_uncurry`,
  `differentiableOn_ecFlux_uncurry`, `two_smul_fderiv_left_ecFlux_eq_fderiv_consFlux`,
  `two_smul_fderiv_right_ecFlux_eq_fderiv_consFlux`.
* **Rusanov flux and 2D/3D witnesses**: `rusanovECFlux`, `rusanovECFlux_eq`,
  `isConsistentFlux_rusanovECFlux`, `isEntropyStableFlux_rusanovECFlux`,
  `interfaceEntropyProd_rusanovECFlux_eq`, `interfaceEntropyProd_rusanovECFlux_nonpos`,
  `witness_2D_rusanovECFlux_dissipation`, `witness_3D_rusanovECFlux_dissipation`,
  `not_isEntropyConservativeFlux_arithmeticMean_consFlux`,
  `not_isEntropyConservativeFlux_arithmeticMean_consFlux_phys`,
  `not_isEntropyStableFlux_rusanovECFlux_negDiss`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`:
  - Section 3: smoothness and local consistency of
    `ecFlux`.
  - `lines 742, 773, 1437`: `rusanovECFlux`, `isEntropyStableFlux_rusanovECFlux`,
    `interfaceEntropyProd_rusanovECFlux_nonpos`, `witness_2D_rusanovECFlux_dissipation`,
    `witness_3D_rusanovECFlux_dissipation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology
open NumericalAnalysis.SummationByParts

/-! ### 4. Smoothness and Local Consistency of `ecFlux` -/

section SmoothnessAndLocalConsistency

private def momentumVecCLM (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := momentumVec
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_apply j.castSucc)

/-- Differentiability of recovered pressure `consPressure` on `consAdmissibleSet d`. -/
theorem differentiableAt_consPressure {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : DifferentiableAt ℝ (consPressure (d := d)) w :=
  (hasFDerivAt_consPressure hw).differentiableAt

/-- Differentiability of recovered dimensionless velocity `consVelocity` on
`consAdmissibleSet d`. -/
theorem differentiableAt_consVelocity {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : DifferentiableAt ℝ (consVelocity (d := d)) w := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hp_d := differentiableAt_consPressure hw
  have hE_d : DifferentiableAt ℝ (energyComp (d := d)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ)
      (Fin.last d)).differentiableAt
  have hrad_pos : 0 < 4 * consPressure w * (energyComp w + consPressure w) := by positivity
  have hrad_d := ((differentiableAt_const (4 : ℝ)).mul hp_d).mul (hE_d.add hp_d)
  have hinv_d := (hrad_d.sqrt hrad_pos.ne').inv (Real.sqrt_pos.mpr hrad_pos).ne'
  rw [consVelocity_def]
  exact hinv_d.smul (momentumVecCLM d).differentiableAt

private lemma differentiableAt_rpow_neg_quarter_consPressure {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    DifferentiableAt ℝ (fun w' ↦ (consPressure w') ^ (-(1 / 4 : ℝ))) w :=
  (differentiableAt_consPressure hw).rpow_const (Or.inl (consPressure_pos_of_mem hw).ne')

private lemma differentiableAt_velScaled {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (j : Fin d) :
    DifferentiableAt ℝ (fun w' ↦ consVelocity w' j * (consPressure w') ^ (-(1 / 4 : ℝ))) w :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp w
    (differentiableAt_consVelocity hw)).mul (differentiableAt_rpow_neg_quarter_consPressure hw)

private lemma differentiableAt_lorentzScaled {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    DifferentiableAt ℝ
      (fun w' ↦ (consPressure w') ^ (-(1 / 4 : ℝ)) * lorentzFactor (consVelocity w')) w := by
  have hv := differentiableAt_consVelocity hw
  have hnormsq : DifferentiableAt ℝ (fun w' ↦ ‖consVelocity w'‖ ^ 2) w := by
    have hfn : (fun w' ↦ ‖consVelocity w'‖ ^ 2) = fun w' ↦ ∑ j : Fin d, (consVelocity w' j) ^ 2 :=
      funext fun w' ↦ EuclideanSpace.real_norm_sq_eq (consVelocity w')
    rw [hfn]
    exact DifferentiableAt.fun_sum fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp w hv).pow 2
  have hΓ : DifferentiableAt ℝ (fun w' ↦ lorentzFactor (consVelocity w')) w := by
    rw [lorentzFactor_def]
    exact ((differentiableAt_const (1 : ℝ)).add hnormsq).sqrt
      (by positivity : 0 < 1 + ‖consVelocity w‖ ^ 2).ne'
  exact (differentiableAt_rpow_neg_quarter_consPressure hw).mul hΓ

private lemma differentiableAt_ecPressureTerm_uncurry {d : ℕ}
    {z : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)}
    (hz : z ∈ consAdmissibleSet d ×ˢ consAdmissibleSet d) :
    DifferentiableAt ℝ (fun z' : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦
      ecPressureTerm (consPressure z'.1) (consPressure z'.2)) z := by
  have hp₁ := differentiableAt_consPressure hz.1
  have hp₂ := differentiableAt_consPressure hz.2
  have hs₁ := hp₁.sqrt (consPressure_pos_of_mem hz.1).ne'
  have hs₂ := hp₂.sqrt (consPressure_pos_of_mem hz.2).ne'
  refine ((differentiableAt_const (2 : ℝ)).mul
    (((hp₁.comp z differentiableAt_fst).mul (hs₂.comp z differentiableAt_snd)).add
      ((hp₂.comp z differentiableAt_snd).mul
        (hs₁.comp z differentiableAt_fst)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ ecPressureTerm_apply _ _)

private lemma differentiableAt_twoPointMean_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {z : E × E} (hf₁ : DifferentiableAt ℝ f z.1)
    (hf₂ : DifferentiableAt ℝ f z.2) :
    DifferentiableAt ℝ (fun z' : E × E ↦ twoPointMean (f z'.1) (f z'.2)) z :=
  (((hf₂.comp z differentiableAt_snd).add (hf₁.comp z differentiableAt_fst)).mul_const
    (2⁻¹ : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [twoPointMean_apply, div_eq_mul_inv])

/-- Fréchet differentiability of `Function.uncurry (ecFlux k)` on
`consAdmissibleSet d ×ˢ consAdmissibleSet d`. -/
theorem differentiableAt_ecFlux_uncurry {d : ℕ} (k : Fin d)
    {z : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)}
    (hz : z ∈ consAdmissibleSet d ×ˢ consAdmissibleSet d) :
    DifferentiableAt ℝ (Function.uncurry (ecFlux k)) z := by
  rw [differentiableAt_pi]
  intro i
  have hP := differentiableAt_ecPressureTerm_uncurry hz
  have hmk := differentiableAt_twoPointMean_pair
    (differentiableAt_velScaled hz.1 k) (differentiableAt_velScaled hz.2 k)
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact ((hP.mul (differentiableAt_twoPointMean_pair (differentiableAt_lorentzScaled hz.1)
      (differentiableAt_lorentzScaled hz.2))).mul hmk).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z' ↦ ecFlux_last k z'.1 z'.2)
  · have hmj := differentiableAt_twoPointMean_pair
      (differentiableAt_velScaled hz.1 j) (differentiableAt_velScaled hz.2 j)
    have hpress : DifferentiableAt ℝ (fun z' : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦
        if j = k then twoPointMean (consPressure z'.1) (consPressure z'.2) else 0) z := by
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte]
        exact differentiableAt_twoPointMean_pair
          (differentiableAt_consPressure hz.1) (differentiableAt_consPressure hz.2)
      · simp only [hjk, ↓reduceIte]; exact differentiableAt_const (0 : ℝ)
    exact (((hP.mul hmj).mul hmk).add hpress).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z' ↦ ecFlux_castSucc k z'.1 z'.2 j)

/-- Fréchet differentiability of `Function.uncurry (ecFlux k)` on the open product set
`consAdmissibleSet d ×ˢ consAdmissibleSet d`. -/
theorem differentiableOn_ecFlux_uncurry {d : ℕ} (k : Fin d) :
    DifferentiableOn ℝ (Function.uncurry (ecFlux k))
      (consAdmissibleSet d ×ˢ consAdmissibleSet d) := fun _ hz ↦
  (differentiableAt_ecFlux_uncurry k hz).differentiableWithinAt

/-- Local consistency of the first-argument Fréchet derivative of `ecFlux k` on
`consAdmissibleSet d`: `2 • ∂₁ ecFlux_k(w, w) = ∂ consFlux_k(w)`. -/
theorem two_smul_fderiv_left_ecFlux_eq_fderiv_consFlux {d : ℕ} (k : Fin d)
    {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    (2 : ℝ) • fderiv ℝ (fun a ↦ ecFlux k a w) w = fderiv ℝ (consFlux k) w :=
  two_smul_fderiv_left_eq_fderiv ((isOpen_consAdmissibleSet d).mem_nhds hw)
    (isConsistentFlux_ecFlux k) (isSymmetricFlux_ecFlux k)
    (differentiableAt_ecFlux_uncurry k ⟨hw, hw⟩)

/-- Local consistency of the second-argument Fréchet derivative of `ecFlux k` on
`consAdmissibleSet d`: `2 • ∂₂ ecFlux_k(w, w) = ∂ consFlux_k(w)`. -/
theorem two_smul_fderiv_right_ecFlux_eq_fderiv_consFlux {d : ℕ} (k : Fin d)
    {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    (2 : ℝ) • fderiv ℝ (fun b ↦ ecFlux k w b) w = fderiv ℝ (consFlux k) w :=
  two_smul_fderiv_right_eq_fderiv ((isOpen_consAdmissibleSet d).mem_nhds hw)
    (isConsistentFlux_ecFlux k) (isSymmetricFlux_ecFlux k)
    (differentiableAt_ecFlux_uncurry k ⟨hw, hw⟩)

end SmoothnessAndLocalConsistency

/-! ### 5. Entropy-Stable Rusanov Flux and Concrete 2D/3D Witnesses -/

section RusanovAndWitnesses

/-- Local Lax–Friedrichs / Rusanov entropy-stable two-point numerical flux (`lines 742`, `773`,
`1437`) built from `ecFlux k` and scalar dissipation coefficient `lamMax`. -/
noncomputable def rusanovECFlux {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ)
    (wL wR : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  entropyStableFlux mathEntropyVars (ecFlux k)
    (fun a b ↦ lamMax a b • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) wL wR

theorem rusanovECFlux_def {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) :
    rusanovECFlux k lamMax = entropyStableFlux mathEntropyVars (ecFlux k)
      (fun a b ↦ lamMax a b • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) := rfl

@[simp, grind =]
theorem rusanovECFlux_apply {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) (wL wR : Fin (d + 1) → ℝ) :
    rusanovECFlux k lamMax wL wR = entropyStableFlux mathEntropyVars (ecFlux k)
      (fun a b ↦ lamMax a b • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) wL wR := rfl

/-- Explicit jump-dissipation form of `rusanovECFlux k lamMax wL wR`. -/
theorem rusanovECFlux_eq {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) (wL wR : Fin (d + 1) → ℝ) :
    rusanovECFlux k lamMax wL wR =
      ecFlux k wL wR - (2⁻¹ * lamMax wL wR) • (mathEntropyVars wR - mathEntropyVars wL) := by
  rw [rusanovECFlux_apply, entropyStableFlux_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]

/-- Consistency of `rusanovECFlux` with `consFlux k` on `consAdmissibleSet d`. -/
theorem isConsistentFlux_rusanovECFlux {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ) :
    IsConsistentFlux (consAdmissibleSet d) (consFlux k) (rusanovECFlux k lamMax) :=
  isConsistentFlux_entropyStableFlux _ (isConsistentFlux_ecFlux k)

/-- Entropy stability of `rusanovECFlux` with respect to `mathEntropy` whenever
`0 ≤ lamMax wL wR` on `consAdmissibleSet d`. -/
theorem isEntropyStableFlux_rusanovECFlux {d : ℕ} (k : Fin d)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    (hlam : ∀ wL ∈ consAdmissibleSet d, ∀ wR ∈ consAdmissibleSet d, 0 ≤ lamMax wL wR) :
    IsEntropyStableFlux (consAdmissibleSet d) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (rusanovECFlux k lamMax) := by
  refine isEntropyStableFlux_entropyStableFlux_of_quad_nonneg
    (isEntropyConservativeFlux_ecFlux_math k) fun wL hwL wR hwR v ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (hlam wL hwL wR hwR) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Exact interface entropy dissipation formula for `rusanovECFlux`. -/
theorem interfaceEntropyProd_rusanovECFlux_eq {d : ℕ} (k : Fin d)
    (lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ)
    {wL wR : Fin (d + 1) → ℝ} (hwL : wL ∈ consAdmissibleSet d) (hwR : wR ∈ consAdmissibleSet d) :
    interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
        (rusanovECFlux k lamMax) wL wR =
      -((2⁻¹ : ℝ) * (lamMax wL wR *
        ∑ i : Fin (d + 1), (mathEntropyVars wR i - mathEntropyVars wL i) ^ 2)) := by
  rw [rusanovECFlux_def, interfaceEntropyProd_entropyStableFlux_eq _
    (isEntropyConservativeFlux_ecFlux_math k) hwL hwR, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct]
  simp only [Pi.sub_apply, sq]

/-- Nonpositivity of the interface entropy production for `rusanovECFlux` whenever
`0 ≤ lamMax wL wR`. -/
theorem interfaceEntropyProd_rusanovECFlux_nonpos {d : ℕ} (k : Fin d)
    {lamMax : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ}
    {wL wR : Fin (d + 1) → ℝ} (hwL : wL ∈ consAdmissibleSet d) (hwR : wR ∈ consAdmissibleSet d)
    (hlam : 0 ≤ lamMax wL wR) :
    interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
      (rusanovECFlux k lamMax) wL wR ≤ 0 := by
  rw [interfaceEntropyProd_rusanovECFlux_eq k lamMax hwL hwR]
  have hsum : 0 ≤ ∑ i : Fin (d + 1), (mathEntropyVars wR i - mathEntropyVars wL i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_nonneg hlam hsum]

private lemma mathEntropyVars_primToCons_zero_castSucc {d : ℕ} (j : Fin d) :
    mathEntropyVars (primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin d))) j.castSucc = 0 := by
  rw [mathEntropyVars_apply, Pi.neg_apply, physEntropyVars_primToCons one_pos,
    physEntropyVarsPrim_castSucc_eq one_pos]
  simp

private lemma sum_sq_pos_of_castSucc_ne {d : ℕ} {v₁ v₂ : Fin (d + 1) → ℝ} (j : Fin d)
    (hne : v₁ j.castSucc ≠ v₂ j.castSucc) : 0 < ∑ i : Fin (d + 1), (v₁ i - v₂ i) ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hle : (v₁ j.castSucc - v₂ j.castSucc) ^ 2 ≤
      ∑ i : Fin d, (v₁ i.castSucc - v₂ i.castSucc) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin d ↦ (v₁ i.castSucc - v₂ i.castSucc) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  linarith [sq_nonneg (v₁ (Fin.last d) - v₂ (Fin.last d))]

private lemma witness2D_mathEntropyVars_ne :
    mathEntropyVars witnessConsState2D (0 : Fin 2).castSucc ≠
      mathEntropyVars (primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2).castSucc := by
  rw [witnessConsState2D_def, mathEntropyVars_apply, Pi.neg_apply,
    physEntropyVars_primToCons one_pos, physEntropyVarsPrim_castSucc_eq one_pos,
    witnessPrimVel2D_apply, mathEntropyVars_primToCons_zero_castSucc]
  norm_num

/-- Concrete 2D positive-dissipation witness on `witnessConsState2D`: `rusanovECFlux` with unit
dissipation is entropy-stable on `consAdmissibleSet 2` and produces strictly negative interface
mathematical entropy production between the rest state `primToCons 1 0` and
`witnessConsState2D`. -/
theorem witness_2D_rusanovECFlux_dissipation (k : Fin 2) :
    let w₀ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
    w₀ ∈ consAdmissibleSet 2 ∧ witnessConsState2D ∈ consAdmissibleSet 2 ∧
      IsEntropyStableFlux (consAdmissibleSet 2) (consFlux k) (mathEntropyFlux k)
        mathEntropyVars (rusanovECFlux k (fun _ _ ↦ 1)) ∧
      interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
        (rusanovECFlux k (fun _ _ ↦ 1)) w₀ witnessConsState2D < 0 := by
  intro w₀
  have hw₀ : w₀ ∈ consAdmissibleSet 2 := primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState2D ∈ consAdmissibleSet 2 := witness_2D_admissible.2.1
  refine ⟨hw₀, hw₁, isEntropyStableFlux_rusanovECFlux k fun _ _ _ _ ↦ zero_le_one, ?_⟩
  rw [interfaceEntropyProd_rusanovECFlux_eq k (fun _ _ ↦ 1) hw₀ hw₁, one_mul]
  linarith [sum_sq_pos_of_castSucc_ne (0 : Fin 2) witness2D_mathEntropyVars_ne]

/-- Concrete 3D positive-dissipation witness on `witnessConsState3D`: `rusanovECFlux` with unit
dissipation is entropy-stable on `consAdmissibleSet 3` and produces strictly negative interface
mathematical entropy production between the rest state `primToCons 1 0` and
`witnessConsState3D`. -/
theorem witness_3D_rusanovECFlux_dissipation (k : Fin 3) :
    let w₀ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))
    w₀ ∈ consAdmissibleSet 3 ∧ witnessConsState3D ∈ consAdmissibleSet 3 ∧
      IsEntropyStableFlux (consAdmissibleSet 3) (consFlux k) (mathEntropyFlux k)
        mathEntropyVars (rusanovECFlux k (fun _ _ ↦ 1)) ∧
      interfaceEntropyProd (consFlux k) (mathEntropyFlux k) mathEntropyVars
        (rusanovECFlux k (fun _ _ ↦ 1)) w₀ witnessConsState3D < 0 := by
  intro w₀
  have hw₀ : w₀ ∈ consAdmissibleSet 3 := primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState3D ∈ consAdmissibleSet 3 := witness_3D_admissible.2.1
  have hne : mathEntropyVars witnessConsState3D (0 : Fin 3).castSucc ≠
      mathEntropyVars w₀ (0 : Fin 3).castSucc := by
    rw [witnessConsState3D_def, mathEntropyVars_apply, Pi.neg_apply,
      physEntropyVars_primToCons one_pos, physEntropyVarsPrim_castSucc_eq one_pos,
      witnessPrimVel3D_apply, mathEntropyVars_primToCons_zero_castSucc]
    norm_num
  refine ⟨hw₀, hw₁, isEntropyStableFlux_rusanovECFlux k fun _ _ _ _ ↦ zero_le_one, ?_⟩
  rw [interfaceEntropyProd_rusanovECFlux_eq k (fun _ _ ↦ 1) hw₀ hw₁, one_mul]
  linarith [sum_sq_pos_of_castSucc_ne (0 : Fin 3) hne]

/-- Negative witness: the arithmetic-mean two-point flux of `consFlux k` fails Tadmor's
mathematical entropy-conservation condition on `consAdmissibleSet 2`. -/
theorem not_isEntropyConservativeFlux_arithmeticMean_consFlux (k : Fin 2) :
    ¬ IsEntropyConservativeFlux (consAdmissibleSet 2) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (arithmeticMeanFlux (consFlux k)) := by
  intro hEC
  let w₀ : Fin 3 → ℝ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
  have hw₀ : w₀ ∈ consAdmissibleSet 2 := primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState2D ∈ consAdmissibleSet 2 := witness_2D_admissible.2.1
  have hphys := ((isEntropyConservativeFlux_phys_iff_math k
    (arithmeticMeanFlux (consFlux k))).mpr hEC).tadmor_eq hw₀ hw₁
  rw [← physFluxPotential_apply, ← physFluxPotential_apply,
    physFluxPotential_eq_prim k one_pos (0 : EuclideanSpace ℝ (Fin 2)), witnessConsState2D_def,
    physFluxPotential_eq_prim k one_pos witnessPrimVel2D] at hphys
  have hΓ₂ : lorentzFactor witnessPrimVel2D = 3 := by
    have hnorm : ‖witnessPrimVel2D‖ ^ 2 = 8 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [lorentzFactor_apply, hnorm, show (1 + 8 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [physEntropyVars_primToCons one_pos, physEntropyVars_primToCons one_pos,
    arithmeticMeanFlux_apply, consFlux_primToCons k one_pos (0 : EuclideanSpace ℝ (Fin 2)),
    consFlux_primToCons k one_pos witnessPrimVel2D, dotProduct, Fin.sum_univ_castSucc,
    Fin.sum_univ_two] at hphys
  fin_cases k <;>
  · simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      physEntropyVarsPrim_castSucc_eq one_pos, physEntropyVarsPrim_last_eq one_pos,
      primFlux_castSucc, primFlux_last, physEntropyPrim_apply, lorentzFactor_zero, hΓ₂,
      witnessPrimVel2D_apply] at hphys
    norm_num at hphys

/-- Negative witness for physical entropy: the arithmetic-mean two-point flux of `consFlux k`
also fails Tadmor's physical entropy-conservation condition on `consAdmissibleSet 2`. -/
theorem not_isEntropyConservativeFlux_arithmeticMean_consFlux_phys (k : Fin 2) :
    ¬ IsEntropyConservativeFlux (consAdmissibleSet 2) (consFlux k) (physEntropyFlux k)
      physEntropyVars (arithmeticMeanFlux (consFlux k)) := fun h ↦
  not_isEntropyConservativeFlux_arithmeticMean_consFlux k
    ((isEntropyConservativeFlux_phys_iff_math k _).mp h)

/-- Sharpness witness: negative dissipation `lamMax = -1` in `rusanovECFlux` violates
mathematical entropy stability on `consAdmissibleSet 2`. -/
theorem not_isEntropyStableFlux_rusanovECFlux_negDiss (k : Fin 2) :
    ¬ IsEntropyStableFlux (consAdmissibleSet 2) (consFlux k) (mathEntropyFlux k)
      mathEntropyVars (rusanovECFlux k (fun _ _ ↦ -1)) := by
  intro hES
  let w₀ : Fin 3 → ℝ := primToCons (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))
  have hw₀ : w₀ ∈ consAdmissibleSet 2 := primToCons_mem_consAdmissibleSet one_pos 0
  have hw₁ : witnessConsState2D ∈ consAdmissibleSet 2 := witness_2D_admissible.2.1
  have hineq := interfaceEntropyProd_nonpos_of_isEntropyStable hES hw₀ hw₁
  rw [interfaceEntropyProd_rusanovECFlux_eq k (fun _ _ ↦ -1) hw₀ hw₁] at hineq
  linarith [sum_sq_pos_of_castSucc_ne (0 : Fin 2) witness2D_mathEntropyVars_ne]

end RusanovAndWitnesses

end Papers.arxiv_2508_21427
