module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regional Counterexample and Higher-Dimensional Regional Conjecture

Formalizes Sections 3.2 and 3.3 of Andrews and Chen, *Modulus of continuity for solutions of
non-local heat equations* (`arXiv:2507.19023v5`): the higher-dimensional regional modulus
conjecture, together with the fixed-diameter thin-rectangle
counterexample showing that the first nonzero eigenvalue `λ₂` of the regional fractional Laplacian
is strictly positive on each thin rectangle yet cannot admit a positive diameter-only lower bound.

## Main declarations

* `Papers.arxiv_2507_19023.thinRect`, `Papers.arxiv_2507_19023.fixedDiamEps`,
  `Papers.arxiv_2507_19023.fixedDiamRect`, `Papers.arxiv_2507_19023.u_rect`,
  `Papers.arxiv_2507_19023.regionalRayleighQuotient`,
  `Papers.arxiv_2507_19023.regionalLambdaTwo`: thin rectangle `[0, L] × [-ε, ε]`,
  fixed-diameter rectangle `[0, L] × [-ε_L, ε_L]` of diameter `D`, test function `u(x, y) = y`,
  Rayleigh quotient, and variational `λ₂`.
* `Papers.arxiv_2507_19023.regionalRayleighQuotient_ge_of_admissible`,
  `Papers.arxiv_2507_19023.regionalLambdaTwo_ge_of_bdd`,
  `Papers.arxiv_2507_19023.regionalLambdaTwo_pos_of_bdd`,
  `Papers.arxiv_2507_19023.thinRect_lambdaTwo_pos`,
  `Papers.arxiv_2507_19023.fixedDiamRect_lambdaTwo_pos`: general diameter-based lower bound
  and strict positivity `0 < λ₂` on bounded measurable domains, `thinRect L ε`, and
  `fixedDiamRect D L`.
* `Papers.arxiv_2507_19023.integral_Icc_sub_eq_tent`,
  `Papers.arxiv_2507_19023.integral_Icc_symm_sub_eq_tent`,
  `Papers.arxiv_2507_19023.thinRect_energy_eq_shear`,
  `Papers.arxiv_2507_19023.thinRect_energy_le_shear`,
  `Papers.arxiv_2507_19023.thinRect_shear_integral_three_regime_le`,
  `Papers.arxiv_2507_19023.thinRect_rayleigh_three_regime_le`: exact shear change-of-variables
  identities and three-regime energy/Rayleigh bounds on `0 < s < 1/2`, `s = 1/2`, and
  `1/2 < s < 1`.
* `Papers.arxiv_2507_19023.thinRect_rayleigh_tendsto_zero`,
  `Papers.arxiv_2507_19023.thinRect_lambdaTwo_tendsto_zero`,
  `Papers.arxiv_2507_19023.fixedDiamRect_rayleigh_tendsto_zero`,
  `Papers.arxiv_2507_19023.fixedDiamRect_lambdaTwo_tendsto_zero`,
  `Papers.arxiv_2507_19023.no_positive_diameter_lower_bound_rayleigh`,
  `Papers.arxiv_2507_19023.no_positive_diameter_lower_bound`: `λ₂(Ω_L) → 0` as `L → 0⁺` at
  constant diameter `D`, refuting any positive diameter-only lower bound.
* `Papers.arxiv_2507_19023.domainSlice`, `Papers.arxiv_2507_19023.sliceKernel`,
  `Papers.arxiv_2507_19023.NonlocalRegionalModulusConjecture`: slice coordinates, projected
  kernel, and the higher-dimensional regional modulus conjecture.

## Source correspondence

* `main.tex`:
  Section 3.2 and Section 3.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open MeasureTheory Set Filter
open scoped Topology ENNReal

section ThinRectangle

/-- Thin rectangular domain `[0, L] × [-ε, ε]` in `ℝ²`. -/
@[expose] def thinRect (L ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc 0 L ∧ p 1 ∈ Icc (-ε) ε}

/-- Definitional expansion of `thinRect`. -/
theorem thinRect_def (L ε : ℝ) :
    thinRect L ε = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc 0 L ∧ p 1 ∈ Icc (-ε) ε} := rfl

@[simp]
theorem mem_thinRect_iff (L ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ thinRect L ε ↔ p 0 ∈ Icc 0 L ∧ p 1 ∈ Icc (-ε) ε := Iff.rfl

/-- Linear test function `u(x, y) = y` on `ℝ²`. -/
@[expose] def u_rect (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

/-- Definitional expansion of `u_rect`. -/
theorem u_rect_def : u_rect = fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 := rfl

@[simp]
theorem u_rect_apply (p : EuclideanSpace ℝ (Fin 2)) : u_rect p = p 1 := rfl

private theorem continuous_u_rect : Continuous u_rect :=
  PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1

/-- Measurability of the thin rectangle `thinRect L ε`. -/
theorem measurableSet_thinRect (L ε : ℝ) : MeasurableSet (thinRect L ε) := by
  have h0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

/-- Closedness of `thinRect L ε`. -/
theorem isClosed_thinRect (L ε : ℝ) : IsClosed (thinRect L ε) := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

/-- Nonemptiness of `thinRect L ε` when `0 ≤ L` and `0 ≤ ε`. -/
theorem thinRect_nonempty {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    (thinRect L ε).Nonempty := by
  refine ⟨0, ?_⟩
  simp [mem_thinRect_iff, hL, hε]

/-- Boundedness of `thinRect L ε`. -/
theorem isBounded_thinRect (L ε : ℝ) : Bornology.IsBounded (thinRect L ε) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (L ^ 2 + ε ^ 2), fun p hp ↦ ?_⟩
  rw [mem_thinRect_iff] at hp
  have hp0 : (p 0) ^ 2 ≤ L ^ 2 := by
    rw [← sq_abs (p 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hp.1.1, hp.1.2], hp.1.2⟩) 2
  have hp1 : (p 1) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs (p 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hp.2) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linarith

/-- Compactness of `thinRect L ε`. -/
theorem isCompact_thinRect (L ε : ℝ) : IsCompact (thinRect L ε) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_thinRect L ε) (isBounded_thinRect L ε)

/-- Exact Euclidean diameter `√(L² + 4ε²)` of `thinRect L ε` when `0 ≤ L` and `0 ≤ ε`. -/
theorem diam_thinRect {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    Metric.diam (thinRect L ε) = Real.sqrt (L ^ 2 + 4 * ε ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p hp q hq ↦ ?_
    rw [mem_thinRect_iff] at hp hq
    have hdx : (p 0 - q 0) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (p 0 - q 0)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩) 2
    have hdy : (p 1 - q 1) ^ 2 ≤ 4 * ε ^ 2 := by
      rw [← sq_abs (p 1 - q 1), show 4 * ε ^ 2 = (2 * ε) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩) 2
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply]
    linarith
  · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -ε]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L, ε]
    have hp : p ∈ thinRect L ε := by simp [mem_thinRect_iff, p, hL, hε]
    have hq : q ∈ thinRect L ε := by simp [mem_thinRect_iff, q, hL, hε]
    have hle := Metric.dist_le_diam_of_mem (isBounded_thinRect L ε) hp hq
    have hsq : ‖p - q‖ ^ 2 = L ^ 2 + 4 * ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [p, q]
      ring
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq] at hle
    exact hle

/-- Lower bound `2ε ≤ diam (thinRect L ε)` when `0 ≤ L` and `0 ≤ ε`. -/
theorem two_mul_le_diam_thinRect {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    2 * ε ≤ Metric.diam (thinRect L ε) := by
  rw [diam_thinRect hL hε]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Half-height `ε_L = √(D² - L²) / 2` maintaining `diam ([0, L] × [-ε_L, ε_L]) = D`. -/
@[expose] def fixedDiamEps (D L : ℝ) : ℝ := Real.sqrt (D ^ 2 - L ^ 2) / 2

/-- Definitional expansion of `fixedDiamEps`. -/
theorem fixedDiamEps_def : fixedDiamEps = fun D L : ℝ ↦ Real.sqrt (D ^ 2 - L ^ 2) / 2 := rfl

@[simp]
theorem fixedDiamEps_apply (D L : ℝ) :
    fixedDiamEps D L = Real.sqrt (D ^ 2 - L ^ 2) / 2 := rfl

/-- Fixed-diameter thin rectangle `Ω_L = [0, L] × [-ε_L, ε_L]` of diameter `D`. -/
@[expose] def fixedDiamRect (D L : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  thinRect L (fixedDiamEps D L)

/-- Definitional expansion of `fixedDiamRect`. -/
theorem fixedDiamRect_def :
    fixedDiamRect = fun D L : ℝ ↦ thinRect L (fixedDiamEps D L) := rfl

@[simp]
theorem fixedDiamRect_apply (D L : ℝ) :
    fixedDiamRect D L = thinRect L (fixedDiamEps D L) := rfl

theorem mem_fixedDiamRect_iff (D L : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ fixedDiamRect D L ↔
      p 0 ∈ Icc 0 L ∧ p 1 ∈ Icc (-fixedDiamEps D L) (fixedDiamEps D L) :=
  Iff.rfl

theorem fixedDiamEps_nonneg (D L : ℝ) : 0 ≤ fixedDiamEps D L :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

theorem fixedDiamEps_pos {D L : ℝ} (hL0 : 0 ≤ L) (hLD : L < D) : 0 < fixedDiamEps D L := by
  rw [fixedDiamEps_apply]
  exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))) (by norm_num)

/-- Exact Euclidean diameter `diam (fixedDiamRect D L) = D` for `0 ≤ L ≤ D`. -/
theorem diam_fixedDiamRect {D L : ℝ} (hL0 : 0 ≤ L) (hLD : L ≤ D) :
    Metric.diam (fixedDiamRect D L) = D := by
  rw [fixedDiamRect_apply, diam_thinRect hL0 (fixedDiamEps_nonneg D L), fixedDiamEps_apply]
  have hsub : 0 ≤ D ^ 2 - L ^ 2 := by nlinarith
  have h4 : 4 * (Real.sqrt (D ^ 2 - L ^ 2) / 2) ^ 2 = D ^ 2 - L ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsub]; ring
  rw [h4, show L ^ 2 + (D ^ 2 - L ^ 2) = D ^ 2 by ring, Real.sqrt_sq (hL0.trans hLD)]

theorem fixedDiamEps_tendsto {D : ℝ} (hD : 0 < D) :
    Tendsto (fixedDiamEps D) (𝓝[>] 0) (𝓝 (D / 2)) := by
  have hcont : Continuous (fun L : ℝ ↦ Real.sqrt (D ^ 2 - L ^ 2) / 2) :=
    ((continuous_const.sub (continuous_pow 2)).sqrt).div_const 2
  have h0 : Real.sqrt (D ^ 2 - (0 : ℝ) ^ 2) / 2 = D / 2 := by
    rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq hD.le]
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  rw [h0] at ht
  exact ht

private theorem lt_two_mul_fixedDiamEps {D L : ℝ} (hL0 : 0 ≤ L) (hL : L < D / 2) :
    L < 2 * fixedDiamEps D L := by
  rw [fixedDiamEps_apply, mul_div_cancel₀ _ (by norm_num)]
  exact Real.lt_sqrt_of_sq_lt (by nlinarith)

end ThinRectangle

section RayleighAndLambdaTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Rayleigh quotient `E_{reg}[u, u] / ‖u‖_{L²(Ω)}²` for the regional fractional Laplacian. -/
@[expose] def regionalRayleighQuotient (c s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  regionalFracEnergy c s Ω u / ∫ p in Ω, (u p) ^ 2

/-- Definitional expansion of `regionalRayleighQuotient`. -/
theorem regionalRayleighQuotient_def (c s : ℝ) (Ω : Set E) (u : E → ℝ) :
    regionalRayleighQuotient c s Ω u =
      regionalFracEnergy c s Ω u / ∫ p in Ω, (u p) ^ 2 := rfl

@[simp]
theorem regionalRayleighQuotient_apply (c s : ℝ) (Ω : Set E) (u : E → ℝ) :
    regionalRayleighQuotient c s Ω u =
      regionalFracEnergy c s Ω u / ∫ p in Ω, (u p) ^ 2 := rfl

/-- Admissibility predicate for the variational characterization of `λ₂(Ω)`: `u ∈ H^s(Ω) \ {0}`
with vanishing mean `∫_Ω u = 0`. -/
@[expose] def IsAdmissibleRegionalTest (s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  IntegrableOn u Ω ∧ (∫ p in Ω, u p = 0) ∧
    IntegrableOn (fun p ↦ (u p) ^ 2) Ω ∧ (0 < ∫ p in Ω, (u p) ^ 2) ∧
    Integrable
      (Function.uncurry fun p q : E ↦
        (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
      ((volume.restrict Ω).prod (volume.restrict Ω))

theorem isAdmissibleRegionalTest_iff (s : ℝ) (Ω : Set E) (u : E → ℝ) :
    IsAdmissibleRegionalTest s Ω u ↔
      IntegrableOn u Ω ∧ (∫ p in Ω, u p = 0) ∧
        IntegrableOn (fun p ↦ (u p) ^ 2) Ω ∧ (0 < ∫ p in Ω, (u p) ^ 2) ∧
        Integrable
          (Function.uncurry fun p q : E ↦
            (u p - u q) ^ 2 / ‖p - q‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))
          ((volume.restrict Ω).prod (volume.restrict Ω)) := Iff.rfl

/-- Variational first nonzero regional fractional eigenvalue
`λ₂ = inf { E_{reg}[u, u] / ‖u‖_{L²(Ω)}² : u ∈ H^s(Ω) \ {0}, ∫_Ω u = 0 }`. -/
@[expose] def regionalLambdaTwo (c s : ℝ) (Ω : Set E) : ℝ :=
  sInf {r : ℝ | ∃ u : E → ℝ,
    IsAdmissibleRegionalTest s Ω u ∧ r = regionalRayleighQuotient c s Ω u}

/-- Definitional expansion of `regionalLambdaTwo`. -/
theorem regionalLambdaTwo_def (c s : ℝ) (Ω : Set E) :
    regionalLambdaTwo c s Ω =
      sInf {r : ℝ | ∃ u : E → ℝ,
        IsAdmissibleRegionalTest s Ω u ∧ r = regionalRayleighQuotient c s Ω u} := rfl

/-- Nonnegativity of the regional fractional energy `regionalFracEnergy` when `0 ≤ c`. -/
theorem regionalFracEnergy_nonneg {c s : ℝ} (hc : 0 ≤ c) (Ω : Set E) (u : E → ℝ) :
    0 ≤ regionalFracEnergy c s Ω u := by
  rw [regionalFracEnergy_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
  exact integral_nonneg fun q ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Nonnegativity of the regional Rayleigh quotient when `0 ≤ c`. -/
theorem regionalRayleighQuotient_nonneg {c s : ℝ} (hc : 0 ≤ c) (Ω : Set E) (u : E → ℝ) :
    0 ≤ regionalRayleighQuotient c s Ω u := by
  rw [regionalRayleighQuotient_apply]
  exact div_nonneg (regionalFracEnergy_nonneg hc Ω u) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `regionalLambdaTwo` when `0 ≤ c`. -/
theorem regionalLambdaTwo_nonneg {c s : ℝ} (hc : 0 ≤ c) (Ω : Set E) :
    0 ≤ regionalLambdaTwo c s Ω := by
  rw [regionalLambdaTwo_def]
  by_cases hne : ({r : ℝ | ∃ u : E → ℝ,
      IsAdmissibleRegionalTest s Ω u ∧ r = regionalRayleighQuotient c s Ω u}).Nonempty
  · refine le_csInf hne ?_
    rintro r ⟨u, _, rfl⟩
    exact regionalRayleighQuotient_nonneg hc Ω u
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Variational upper bound on `regionalLambdaTwo` by any admissible regional test function. -/
theorem regionalLambdaTwo_le {c s : ℝ} (hc : 0 ≤ c) {Ω : Set E} {u : E → ℝ}
    (hu : IsAdmissibleRegionalTest s Ω u) :
    regionalLambdaTwo c s Ω ≤ regionalRayleighQuotient c s Ω u := by
  rw [regionalLambdaTwo_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro r ⟨v, _, rfl⟩
  exact regionalRayleighQuotient_nonneg hc Ω v

/-- Diameter lower bound on the regional Rayleigh quotient for any admissible mean-zero test
function on a bounded measurable domain `Ω` with `0 < volume.real Ω` and `0 < Metric.diam Ω`. -/
theorem regionalRayleighQuotient_ge_of_admissible {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_vol : 0 < volume.real Ω) (hdiam : 0 < Metric.diam Ω) {u : E → ℝ}
    (hu : IsAdmissibleRegionalTest s Ω u) :
    c * volume.real Ω / (Metric.diam Ω) ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤
      regionalRayleighQuotient c s Ω u := by
  rcases hu with ⟨hu_int, hu_mean, hu_sq_int, hu_sq_pos, hu_ker_int⟩
  set D : ℝ := Metric.diam Ω
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hD_pow_pos : 0 < D ^ α := Real.rpow_pos_of_pos hdiam α
  have hΩ_lt_top : volume Ω < ⊤ := (ENNReal.toReal_pos_iff.mp hΩ_vol).2
  let μ : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ_lt_top⟩
  have h1 : Integrable (fun z : E × E ↦ (u z.1) ^ 2 * (1 : ℝ)) (μ.prod μ) :=
    hu_sq_int.mul_prod (integrable_const (1 : ℝ))
  have h2 : Integrable (fun z : E × E ↦ u z.1 * u z.2) (μ.prod μ) :=
    hu_int.mul_prod hu_int
  have h3 : Integrable (fun z : E × E ↦ (1 : ℝ) * (u z.2) ^ 2) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod hu_sq_int
  have hdiff_int : Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) (μ.prod μ) := by
    have heq : (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) =
        fun z : E × E ↦
          (u z.1) ^ 2 * (1 : ℝ) - 2 * (u z.1 * u z.2) + (1 : ℝ) * (u z.2) ^ 2 := by
      ext z; ring
    rw [heq]
    exact (h1.sub (h2.const_mul 2)).add h3
  have hdom_int : Integrable (fun z : E × E ↦ (u z.1 - u z.2) ^ 2 / D ^ α) (μ.prod μ) :=
    hdiff_int.div_const (D ^ α)
  have hint_diff :
      ∫ z : E × E, (u z.1 - u z.2) ^ 2 ∂(μ.prod μ) =
        2 * volume.real Ω * ∫ p in Ω, (u p) ^ 2 := by
    have heq : (fun z : E × E ↦ (u z.1 - u z.2) ^ 2) =
        fun z : E × E ↦
          (u z.1) ^ 2 * (1 : ℝ) - 2 * (u z.1 * u z.2) + (1 : ℝ) * (u z.2) ^ 2 := by
      ext z; ring
    have hone : ∫ _ : E, (1 : ℝ) ∂μ = volume.real Ω := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have h2m : Integrable (fun z : E × E ↦ 2 * (u z.1 * u z.2)) (μ.prod μ) := h2.const_mul 2
    have h12 : Integrable (fun z : E × E ↦ (u z.1) ^ 2 * (1 : ℝ) - 2 * (u z.1 * u z.2))
        (μ.prod μ) := h1.sub h2m
    rw [heq, integral_add h12 h3, integral_sub h1 h2m,
      integral_const_mul, integral_prod_mul (fun p ↦ (u p) ^ 2) (fun _ : E ↦ (1 : ℝ)),
      integral_prod_mul u u, integral_prod_mul (fun _ : E ↦ (1 : ℝ)) (fun q ↦ (u q) ^ 2),
      hone, hu_mean]
    ring
  have hae_mem : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Ω ∧ z.2 ∈ Ω := by
    change ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict Ω)), z ∈ Ω ×ˢ Ω
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hΩ_meas.prod hΩ_meas)
  have hae_le : ∀ᵐ z ∂(μ.prod μ),
      (u z.1 - u z.2) ^ 2 / D ^ α ≤ (u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ α := by
    filter_upwards [hae_mem] with z hz
    by_cases hpq : z.1 = z.2
    · simp [hpq]
    · have hnorm_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      have hdist : ‖z.1 - z.2‖ ≤ D := by
        simpa [D, dist_eq_norm] using Metric.dist_le_diam_of_mem hΩ_bdd hz.1 hz.2
      have hα : 0 ≤ α := by dsimp [α]; positivity
      have hrpow_le : ‖z.1 - z.2‖ ^ α ≤ D ^ α :=
        Real.rpow_le_rpow (norm_nonneg _) hdist hα
      exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hnorm_pos α) hrpow_le
  have hmono :
      (2 * volume.real Ω * ∫ p in Ω, (u p) ^ 2) / D ^ α ≤
        ∫ p in Ω, ∫ q in Ω, (u p - u q) ^ 2 / ‖p - q‖ ^ α := by
    have hm := integral_mono_ae hdom_int hu_ker_int hae_le
    rw [integral_div, hint_diff] at hm
    rwa [integral_prod _ hu_ker_int] at hm
  have hE :
      c * volume.real Ω * (∫ p in Ω, (u p) ^ 2) / D ^ α ≤ regionalFracEnergy c s Ω u := by
    rw [regionalFracEnergy_def]
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ c / 2)
    refine le_trans ?_ hmul
    apply le_of_eq
    ring
  rw [regionalRayleighQuotient_apply]
  refine le_trans ?_ (div_le_div_of_nonneg_right hE hu_sq_pos.le)
  have hu_sq_ne : (∫ p in Ω, (u p) ^ 2) ≠ 0 := hu_sq_pos.ne'
  apply le_of_eq
  field_simp [hu_sq_ne]

/-- Diameter lower bound on `regionalLambdaTwo` for a bounded measurable domain `Ω` admitting
an admissible mean-zero test function. -/
theorem regionalLambdaTwo_ge_of_bdd {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_vol : 0 < volume.real Ω) (hdiam : 0 < Metric.diam Ω)
    (hne : ∃ u : E → ℝ, IsAdmissibleRegionalTest s Ω u) :
    c * volume.real Ω / (Metric.diam Ω) ^ ((Module.finrank ℝ E : ℝ) + 2 * s) ≤
      regionalLambdaTwo c s Ω := by
  rw [regionalLambdaTwo_def]
  obtain ⟨u₀, hu₀⟩ := hne
  refine le_csInf ⟨regionalRayleighQuotient c s Ω u₀, u₀, hu₀, rfl⟩ ?_
  rintro r ⟨u, hu, rfl⟩
  exact regionalRayleighQuotient_ge_of_admissible hc hs hΩ_meas hΩ_bdd hΩ_vol hdiam hu

/-- Strict positivity of `regionalLambdaTwo` on any bounded measurable domain `Ω` of positive
measure and diameter admitting an admissible test function. -/
theorem regionalLambdaTwo_pos_of_bdd {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_vol : 0 < volume.real Ω) (hdiam : 0 < Metric.diam Ω)
    (hne : ∃ u : E → ℝ, IsAdmissibleRegionalTest s Ω u) :
    0 < regionalLambdaTwo c s Ω :=
  lt_of_lt_of_le (by positivity)
    (regionalLambdaTwo_ge_of_bdd hc.le hs hΩ_meas hΩ_bdd hΩ_vol hdiam hne)

end RayleighAndLambdaTwo

section CounterexampleSec33

private def rectEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem volume_preserving_rectEquiv :
    MeasurePreserving rectEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private theorem rectEquiv_symm_apply (z : ℝ × ℝ) :
    rectEquiv.symm z = WithLp.toLp 2 ![z.1, z.2] := rfl

private theorem rectEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rectEquiv p = (p 0, p 1) := rfl

private theorem rectEquiv_preimage_box (L ε : ℝ) :
    rectEquiv ⁻¹' (Icc 0 L ×ˢ Icc (-ε) ε) = thinRect L ε := by
  ext p
  simp only [mem_preimage, mem_prod, mem_Icc, rectEquiv_apply, mem_thinRect_iff]

private theorem setIntegral_thinRect_eq {L ε : ℝ} (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p in thinRect L ε, f p =
      ∫ z in Icc 0 L ×ˢ Icc (-ε) ε, f (WithLp.toLp 2 ![z.1, z.2]) := by
  rw [← rectEquiv_preimage_box L ε]
  have h := volume_preserving_rectEquiv.setIntegral_preimage_emb
    rectEquiv.measurableEmbedding (fun z ↦ f (rectEquiv.symm z)) (Icc 0 L ×ˢ Icc (-ε) ε)
  simp only [MeasurableEquiv.symm_apply_apply, rectEquiv_symm_apply] at h
  exact h

/-- Mean-zero property of the linear test function `u_rect(x, y) = y` on `thinRect L ε`. -/
theorem thinRect_integral_u_eq_zero {L ε : ℝ} (hε : 0 < ε) :
    ∫ p in thinRect L ε, u_rect p = 0 := by
  rw [setIntegral_thinRect_eq]
  have heq : (fun z : ℝ × ℝ ↦ u_rect (WithLp.toLp 2 ![z.1, z.2])) =
      fun z : ℝ × ℝ ↦ (1 : ℝ) * z.2 := by ext z; simp [u_rect_apply]
  rw [heq, Measure.volume_eq_prod, setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y)]
  have hy : ∫ y in Icc (-ε) ε, y = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    simp
  rw [hy, mul_zero]

/-- Exact `L²` squared norm `(2 / 3) * L * ε ^ 3` of `u_rect` on `thinRect L ε`. -/
theorem thinRect_l2_sq_eq {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∫ p in thinRect L ε, (u_rect p) ^ 2 = (2 / 3 : ℝ) * L * ε ^ 3 := by
  rw [setIntegral_thinRect_eq]
  have heq : (fun z : ℝ × ℝ ↦ (u_rect (WithLp.toLp 2 ![z.1, z.2])) ^ 2) =
      fun z : ℝ × ℝ ↦ (1 : ℝ) * (z.2 ^ 2) := by ext z; simp [u_rect_apply]
  rw [heq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)]
  have hx : ∫ _ in Icc (0 : ℝ) L, (1 : ℝ) = L := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]; simp
  have hy : ∫ y in Icc (-ε) ε, y ^ 2 = (2 / 3 : ℝ) * ε ^ 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_pow]
    ring
  rw [hx, hy]
  ring

private theorem am_gm_rpow_integrand_bound {s : ℝ} (hs0 : 0 < s)
    {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≠ x₂) :
    (y₁ - y₂) ^ 2 /
        ‖WithLp.toLp 2 ![x₁, y₁] - WithLp.toLp 2 ![x₂, y₂]‖ ^ ((2 : ℝ) + 2 * s) ≤
      2 ^ (-s) * (|x₁ - x₂| ^ (-s) * |y₁ - y₂| ^ (-s)) := by
  by_cases hy : y₁ = y₂
  · rw [hy, sub_self, sq, mul_zero, zero_div]; positivity
  · set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₁]
    set q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, y₂]
    have hnsq : ‖p - q‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p, q]
    have hnpos : 0 < ‖p - q‖ :=
      norm_pos_iff.mpr fun h0 ↦ by
        have hsq : 0 < ‖p - q‖ ^ 2 := by rw [hnsq]; positivity [sub_ne_zero.mpr hx]
        rw [h0, norm_zero] at hsq; norm_num at hsq
    have h1 : (y₁ - y₂) ^ 2 / ‖p - q‖ ^ ((2 : ℝ) + 2 * s) ≤
        ‖p - q‖ ^ 2 / ‖p - q‖ ^ ((2 : ℝ) + 2 * s) :=
      div_le_div_of_nonneg_right (by rw [hnsq]; linarith [sq_nonneg (x₁ - x₂)])
        (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : ‖p - q‖ ^ 2 / ‖p - q‖ ^ ((2 : ℝ) + 2 * s) = (‖p - q‖ ^ 2) ^ (-s) := by
      rw [← Real.rpow_two ‖p - q‖, Real.rpow_add hnpos 2 (2 * s),
        div_mul_cancel_left₀ (Real.rpow_pos_of_pos hnpos 2).ne',
        ← Real.rpow_mul hnpos.le, ← Real.rpow_neg hnpos.le]; ring_nf
    have hamgm : 2 * |x₁ - x₂| * |y₁ - y₂| ≤ ‖p - q‖ ^ 2 := by
      rw [hnsq, ← sq_abs (x₁ - x₂), ← sq_abs (y₁ - y₂)]
      nlinarith [sq_nonneg (|x₁ - x₂| - |y₁ - y₂|)]
    have h3 : (‖p - q‖ ^ 2) ^ (-s) ≤ (2 * |x₁ - x₂| * |y₁ - y₂|) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by
        have := abs_pos.mpr (sub_ne_zero.mpr hx)
        have := abs_pos.mpr (sub_ne_zero.mpr hy); positivity) hamgm (by linarith)
    have h4 : (2 * |x₁ - x₂| * |y₁ - y₂|) ^ (-s) =
        2 ^ (-s) * (|x₁ - x₂| ^ (-s) * |y₁ - y₂| ^ (-s)) := by
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by norm_num) (abs_nonneg _), mul_assoc]
    exact h1.trans (h2 ▸ h3.trans_eq h4)

private theorem interval_abs_rpow_integrable {A s : ℝ} (hA : 0 ≤ A) (hs1 : s < 1) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ (-s)) (Icc (-A) A) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ |t| ^ (-s)) (Icc 0 A) := by
    have h := (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -s) (by linarith) (a := 0) (b := A)))
    exact h.congr_fun (fun t ht ↦ by rw [abs_of_nonneg ht.1]) measurableSet_Icc
  have hneg : IntegrableOn (fun t : ℝ ↦ |t| ^ (-s)) (Icc (-A) 0) := by
    have hi : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ (-s)) volume (-A) 0 := by
      simpa only [neg_zero] using (IntervalIntegrable.iff_comp_neg (a := A) (b := 0)
        (f := fun x : ℝ ↦ x ^ (-s))).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -s) (by linarith))
    have h := (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -A ≤ 0)).mp hi)
    exact h.congr_fun (fun t ht ↦ by rw [abs_of_nonpos ht.2]) measurableSet_Icc
  rw [← Icc_union_Icc_eq_Icc (by linarith : -A ≤ 0) hA]
  exact hneg.union hpos

private def rectSwapEquiv :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 2)).symm.trans MeasurableEquiv.finTwoArrow)

private theorem volume_preserving_rectSwapEquiv :
    MeasurePreserving rectSwapEquiv (volume.prod volume) volume := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have h2 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 2)).symm
      (volume.prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 2)).symm
  exact ((MeasureTheory.volume_preserving_finTwoArrow (ℝ × ℝ)).comp h2).comp h1

private theorem rectSwapEquiv_apply (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    rectSwapEquiv z = ((z.1 0, z.2 0), (z.1 1, z.2 1)) := rfl

private theorem rectSwapEquiv_preimage (L ε : ℝ) :
    rectSwapEquiv ⁻¹' ((Icc 0 L ×ˢ Icc 0 L) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)) =
      thinRect L ε ×ˢ thinRect L ε := by
  ext ⟨p, q⟩
  simp only [mem_preimage, mem_prod, mem_Icc, rectSwapEquiv_apply, mem_thinRect_iff]
  tauto

private def shearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (continuous_fst.sub continuous_snd).measurable.prodMk measurable_snd
  measurable_invFun := (continuous_fst.add continuous_snd).measurable.prodMk measurable_snd

private theorem volume_preserving_shearEquiv :
    MeasurePreserving shearEquiv volume volume := by
  refine ⟨shearEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shearEquiv.measurable hs, Measure.volume_eq_prod,
    ← lintegral_indicator_one (hs.preimage shearEquiv.measurable)]
  have hind : (shearEquiv ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) =
      fun p ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (shearEquiv p) := by
    ext p; by_cases hp : shearEquiv p ∈ s <;> simp [Set.indicator, hp]
  have hm : AEMeasurable (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (shearEquiv p))
      (volume.prod volume) :=
    ((measurable_const.indicator hs).comp shearEquiv.measurable).aemeasurable
  rw [hind, lintegral_prod_symm (fun p ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (shearEquiv p)) hm]
  have hinner : ∀ y : ℝ, ∫⁻ x : ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (shearEquiv (x, y)) =
      ∫⁻ h : ℝ, s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (h, y) := fun y ↦ by
    simpa [shearEquiv, sub_eq_add_neg] using
      lintegral_add_right_eq_self (fun h : ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (h, y)) (-y)
  simp_rw [hinner]
  rw [← lintegral_prod_symm (fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ × ℝ → ℝ≥0∞) p)
      (measurable_const.indicator hs).aemeasurable,
    lintegral_indicator_one hs]

private def addConstEquiv (c : ℝ) : ℝ ≃ᵐ ℝ where
  toFun x := x + c
  invFun x := x - c
  left_inv x := by ring
  right_inv x := by ring
  measurable_toFun := (continuous_id.add continuous_const).measurable
  measurable_invFun := (continuous_id.sub continuous_const).measurable

private theorem shear_preimage_box (L : ℝ) :
    shearEquiv ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc (-L) L ∧ q.2 ∈ Icc (max 0 (-q.1)) (min L (L - q.1))} =
      Icc 0 L ×ˢ Icc 0 L := by
  ext ⟨x₁, x₂⟩
  change (x₁ - x₂ ∈ Icc (-L) L ∧ x₂ ∈ Icc (max 0 (-(x₁ - x₂))) (min L (L - (x₁ - x₂)))) ↔
    x₁ ∈ Icc 0 L ∧ x₂ ∈ Icc 0 L
  simp only [mem_Icc, max_le_iff, le_min_iff]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, h1, h3⟩,
    fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h3, by linarith⟩, h4, by linarith⟩⟩

private theorem integrableOn_sub_box {L : ℝ} {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc (-L) L)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ G (p.1 - p.2)) (Icc 0 L ×ˢ Icc 0 L) := by
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (-L) L ∧ q.2 ∈ Icc (max 0 (-q.1)) (min L (L - q.1))}
  have hS_sub : S ⊆ Icc (-L) L ×ˢ Icc 0 L := fun q hq ↦
    ⟨hq.1, (le_max_left 0 (-q.1)).trans hq.2.1, hq.2.2.trans (min_le_left L (L - q.1))⟩
  have hbox : IntegrableOn (fun q : ℝ × ℝ ↦ G q.1) (Icc (-L) L ×ˢ Icc 0 L) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 L) := continuousOn_const.integrableOn_Icc
    have hmp := hG.mul_prod h1
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmp
    simpa [IntegrableOn] using hmp
  rw [← shear_preimage_box L]
  exact (volume_preserving_shearEquiv.integrableOn_comp_preimage
    shearEquiv.measurableEmbedding).mpr (hbox.mono_set hS_sub)

private theorem integrableOn_symm_sub_box {ε : ℝ} {H : ℝ → ℝ}
    (hH : IntegrableOn H (Icc (-2 * ε) (2 * ε))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ H (p.1 - p.2)) (Icc (-ε) ε ×ˢ Icc (-ε) ε) := by
  let shift2 : ℝ × ℝ ≃ᵐ ℝ × ℝ := (addConstEquiv ε).prodCongr (addConstEquiv ε)
  have hmp : MeasurePreserving shift2 (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_add_right volume ε).prod (measurePreserving_add_right volume ε)
  have hshift : ∀ y₁ y₂ : ℝ, shift2 (y₁, y₂) = (y₁ + ε, y₂ + ε) := fun _ _ ↦ rfl
  have hpre : shift2 ⁻¹' (Icc 0 (2 * ε) ×ˢ Icc 0 (2 * ε)) = Icc (-ε) ε ×ˢ Icc (-ε) ε := by
    ext ⟨y₁, y₂⟩
    simp only [mem_preimage, hshift, mem_prod, mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have heq : (fun p : ℝ × ℝ ↦ H (p.1 - p.2)) = (fun q : ℝ × ℝ ↦ H (q.1 - q.2)) ∘ shift2 := by
    ext ⟨y₁, y₂⟩; simp [hshift]
  rw [IntegrableOn, Measure.volume_eq_prod, heq, ← hpre]
  exact (hmp.integrableOn_comp_preimage shift2.measurableEmbedding).mpr
    (by simpa [Measure.volume_eq_prod] using integrableOn_sub_box (by simpa [neg_mul] using hH))

/-- Product-domain integrability of the regional fractional energy kernel for `u_rect` on
`thinRect L ε × thinRect L ε` when `0 < s < 1`. -/
theorem thinRect_energy_integrable {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable
      (Function.uncurry fun p q : EuclideanSpace ℝ (Fin 2) ↦
        (u_rect p - u_rect q) ^ 2 /
          ‖p - q‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2 * s))
      ((volume.restrict (thinRect L ε)).prod (volume.restrict (thinRect L ε))) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (u_rect z.1 - u_rect z.2) ^ 2 /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2 * s)) :=
    (((continuous_u_rect.comp continuous_fst).sub
      (continuous_u_rect.comp continuous_snd)).pow 2).measurable.div
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)
  have h1 := integrableOn_sub_box (interval_abs_rpow_integrable hL.le hs1)
  have h2 := integrableOn_symm_sub_box
    (by simpa [neg_mul] using interval_abs_rpow_integrable (by linarith : 0 ≤ 2 * ε) hs1)
  have hmaj : Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (2 : ℝ) ^ (-s) * (|z.1 0 - z.2 0| ^ (-s) * |z.1 1 - z.2 1| ^ (-s)))
      ((volume.restrict (thinRect L ε)).prod (volume.restrict (thinRect L ε))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn _ (thinRect L ε ×ˢ thinRect L ε) (volume.prod volume)
    rw [← rectSwapEquiv_preimage L ε]
    have hcomp :
        (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (2 : ℝ) ^ (-s) * (|z.1 0 - z.2 0| ^ (-s) * |z.1 1 - z.2 1| ^ (-s))) =
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
          (2 : ℝ) ^ (-s) * (|w.1.1 - w.1.2| ^ (-s) * |w.2.1 - w.2.2| ^ (-s))) ∘
            rectSwapEquiv := rfl
    rw [hcomp, volume_preserving_rectSwapEquiv.integrableOn_comp_preimage
      rectSwapEquiv.measurableEmbedding]
    have hmp := ((h1.mul_prod h2).const_mul ((2 : ℝ) ^ (-s)))
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hmp
  have hnull : (volume.prod volume)
      {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 0 = z.2 0} = 0 := by
    have hm_set : MeasurableSet
        {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 0 = z.2 0} :=
      (isClosed_eq ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_fst)
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd)).measurableSet
    rw [Measure.measure_prod_null hm_set]
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only [Pi.zero_apply]
    have hpre : Prod.mk p ⁻¹'
        {z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | z.1 0 = z.2 0} =
        rectEquiv ⁻¹' ({p 0} ×ˢ univ) := by ext q; simp [rectEquiv_apply, eq_comm]
    rw [hpre, volume_preserving_rectEquiv.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ z ∂((volume.restrict (thinRect L ε)).prod (volume.restrict (thinRect L ε))),
      z.1 0 ≠ z.2 0 := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae (ae_iff.mpr (by simpa [not_not] using hnull))
  refine Integrable.mono' hmaj hm.aestronglyMeasurable ?_
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  filter_upwards [hae] with z hz
  rw [Function.uncurry_apply_pair, hfinrank, Real.norm_of_nonneg
    (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
  have hre1 : z.1 = WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> rfl
  have hre2 : z.2 = WithLp.toLp 2 ![z.2 0, z.2 1] := by ext i; fin_cases i <;> rfl
  rw [hre1, hre2]
  simpa [u_rect_apply] using am_gm_rpow_integrand_bound hs0 hz

/-- Admissibility of `u_rect` as a nonzero mean-zero test function on `thinRect L ε`. -/
theorem u_rect_admissible_thinRect {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IsAdmissibleRegionalTest s (thinRect L ε) u_rect := by
  rw [isAdmissibleRegionalTest_iff]
  refine ⟨continuous_u_rect.continuousOn.integrableOn_compact (isCompact_thinRect L ε),
    thinRect_integral_u_eq_zero hε,
    (continuous_u_rect.pow 2).continuousOn.integrableOn_compact (isCompact_thinRect L ε),
    ?_, thinRect_energy_integrable hL hε hs0 hs1⟩
  rw [thinRect_l2_sq_eq hL hε]; positivity

/-- Admissibility of `u_rect` on the fixed-diameter rectangle `fixedDiamRect D L`. -/
theorem u_rect_admissible_fixedDiamRect {D L s : ℝ} (hL : 0 < L) (hLD : L < D)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IsAdmissibleRegionalTest s (fixedDiamRect D L) u_rect :=
  u_rect_admissible_thinRect hL (fixedDiamEps_pos hL.le hLD) hs0 hs1

/-- Shear change-of-variables identity on `[0, L] × [0, L]`:
`∫ x₁ in Icc 0 L, ∫ x₂ in Icc 0 L, G (x₁ - x₂) = ∫ h in Icc (-L) L, (L - |h|) * G h`. -/
theorem integral_Icc_sub_eq_tent {L : ℝ} (hL : 0 ≤ L) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Icc (-L) L)) :
    ∫ x₁ in Icc 0 L, ∫ x₂ in Icc 0 L, G (x₁ - x₂) =
      ∫ h in Icc (-L) L, (L - |h|) * G h := by
  let S : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (-L) L ∧ q.2 ∈ Icc (max 0 (-q.1)) (min L (L - q.1))}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((isClosed_le (continuous_const.max continuous_fst.neg) continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd
          (continuous_const.min (continuous_const.sub continuous_fst))).measurableSet)
  have hP_int := integrableOn_sub_box hG
  have hS_int : IntegrableOn (fun q : ℝ × ℝ ↦ G q.1) S :=
    (volume_preserving_shearEquiv.integrableOn_comp_preimage
      shearEquiv.measurableEmbedding).mp (by rwa [shear_preimage_box L])
  rw [← setIntegral_prod (fun p : ℝ × ℝ ↦ G (p.1 - p.2))
      (by simpa [Measure.volume_eq_prod] using hP_int),
    ← Measure.volume_eq_prod, ← shear_preimage_box L]
  change ∫ z in shearEquiv ⁻¹' S, (fun q : ℝ × ℝ ↦ G q.1) (shearEquiv z) = _
  rw [volume_preserving_shearEquiv.setIntegral_preimage_emb shearEquiv.measurableEmbedding
      (fun q : ℝ × ℝ ↦ G q.1) S,
    ← integral_indicator hS_meas, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff hS_meas).mpr hS_int),
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  by_cases hh : h ∈ Icc (-L) L
  · have hslice : (fun r : ℝ ↦ S.indicator (fun q ↦ G q.1) (h, r)) =
        (Icc (max 0 (-h)) (min L (L - h))).indicator (fun _ ↦ G h) := by
      ext r; simp only [S, Set.indicator, mem_ofPred_eq]; split_ifs with h1 h2 h2 <;> simp_all
    have hle : max 0 (-h) ≤ min L (L - h) := by
      simp only [max_le_iff, le_min_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hL, hh.1, hh.2]
    have hlen : min L (L - h) - max 0 (-h) = L - |h| := by
      rcases le_total 0 h with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h0, max_eq_right (by linarith), min_eq_left (by linarith)]
    dsimp only
    rw [hslice, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le hle, smul_eq_mul, hlen, Set.indicator_of_mem hh]
  · have hzero : (fun r : ℝ ↦ S.indicator (fun q ↦ G q.1) (h, r)) = 0 := by
      ext r; simp only [S, Set.indicator, mem_ofPred_eq, Pi.zero_apply]
      split_ifs with h1 <;> [exact (hh h1.1).elim; rfl]
    dsimp only
    simp [hzero, Set.indicator_of_notMem hh]

/-- Shear change-of-variables identity on `[-ε, ε] × [-ε, ε]`:
`∫ y₁ in Icc (-ε) ε, ∫ y₂ in Icc (-ε) ε, H (y₁ - y₂) =
  ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * H k`. -/
theorem integral_Icc_symm_sub_eq_tent {ε : ℝ} (hε : 0 ≤ ε) {H : ℝ → ℝ}
    (hH : IntegrableOn H (Icc (-2 * ε) (2 * ε))) :
    ∫ y₁ in Icc (-ε) ε, ∫ y₂ in Icc (-ε) ε, H (y₁ - y₂) =
      ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * H k := by
  have hmp : MeasurePreserving (addConstEquiv ε) volume volume :=
    measurePreserving_add_right volume ε
  have hpre : addConstEquiv ε ⁻¹' Icc 0 (2 * ε) = Icc (-ε) ε := by
    ext y; simp only [addConstEquiv, mem_preimage, mem_Icc, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hstep : ∀ y₁ : ℝ,
      ∫ y₂ in Icc (-ε) ε, H (y₁ - y₂) =
        ∫ y₂' in Icc 0 (2 * ε), H ((y₁ + ε) - y₂') := fun y₁ ↦ by
    have heq : (fun y₂ : ℝ ↦ H (y₁ - y₂)) = fun y₂ ↦ H ((y₁ + ε) - addConstEquiv ε y₂) := by
      ext y₂; simp [addConstEquiv]
    rw [heq, ← hpre, hmp.setIntegral_preimage_emb (addConstEquiv ε).measurableEmbedding
      (fun y₂' ↦ H ((y₁ + ε) - y₂')) (Icc 0 (2 * ε))]
  simp_rw [hstep]
  have heq2 : (fun y₁ : ℝ ↦ ∫ y₂' in Icc 0 (2 * ε), H ((y₁ + ε) - y₂')) =
      fun y₁ ↦ (fun y₁' ↦ ∫ y₂' in Icc 0 (2 * ε), H (y₁' - y₂')) (addConstEquiv ε y₁) := rfl
  rw [heq2, ← hpre, hmp.setIntegral_preimage_emb (addConstEquiv ε).measurableEmbedding
    (fun y₁' ↦ ∫ y₂' in Icc 0 (2 * ε), H (y₁' - y₂')) (Icc 0 (2 * ε))]
  have heq := integral_Icc_sub_eq_tent (by linarith : 0 ≤ 2 * ε) (by simpa [neg_mul] using hH)
  simpa [neg_mul] using heq

private theorem integrableOn_shearKernel {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.2 ^ 2 / (z.1 ^ 2 + z.2 ^ 2) ^ (1 + s))
      (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε)) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ z.2 ^ 2 / (z.1 ^ 2 + z.2 ^ 2) ^ (1 + s)) :=
    (measurable_snd.pow_const 2).div
      (((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).pow_const _)
  have h1 := interval_abs_rpow_integrable hL.le hs1
  have h2 := interval_abs_rpow_integrable (by linarith : 0 ≤ 2 * ε) hs1
  have hmaj : IntegrableOn (fun z : ℝ × ℝ ↦ (2 : ℝ) ^ (-s) * (|z.1| ^ (-s) * |z.2| ^ (-s)))
      (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε)) := by
    have hmp := (h1.mul_prod h2).const_mul ((2 : ℝ) ^ (-s))
    simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod, neg_mul] using hmp
  refine Integrable.mono' hmaj hm.aestronglyMeasurable ?_
  have hnull : volume {z : ℝ × ℝ | z.1 = 0} = 0 := by
    rw [show {z : ℝ × ℝ | z.1 = 0} = ({0} : Set ℝ) ×ˢ univ by ext z; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hae : ∀ᵐ z ∂volume.restrict (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε)), z.1 ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa [not_not] using hnull))
  filter_upwards [hae] with z hz
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))]
  have hbd := am_gm_rpow_integrand_bound (y₁ := z.2) (x₂ := 0) (y₂ := 0) hs0 hz
  have hnorm : ‖WithLp.toLp 2 ![z.1, z.2] - WithLp.toLp 2 ![0, 0]‖ ^ ((2 : ℝ) + 2 * s) =
      (z.1 ^ 2 + z.2 ^ 2) ^ (1 + s) := by
    have hsq : ‖WithLp.toLp 2 ![z.1, z.2] - WithLp.toLp 2 ![0, 0]‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    rw [show (2 : ℝ) + 2 * s = 2 * (1 + s) by ring, Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      hsq]
  simpa [hnorm] using hbd

private theorem integral_Icc_symm_of_even {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-A) A)) (heven : ∀ x, f (-x) = f x) :
    ∫ x in Icc (-A) A, f x = 2 * ∫ x in Icc 0 A, f x := by
  have hi : IntervalIntegrable f volume (-A) A :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hf.mono_set Ioc_subset_Icc_self)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -A ≤ A),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le (by linarith) hA)))
      (hi.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le (by linarith) hA)))]
  have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := A) (f := f)
  simp only [neg_zero, heven] at hc
  rw [← hc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hA]; ring

private theorem continuous_shearKernel {h s : ℝ} (hh : h ≠ 0) (hs : 0 ≤ 1 + s) :
    Continuous (fun k : ℝ ↦ k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)) :=
  (continuous_pow 2).div ((continuous_const.add (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hs)
    fun k ↦ (Real.rpow_pos_of_pos (by positivity [sq_pos_of_ne_zero hh]) _).ne'

private def shearKernelFn (s h k : ℝ) : ℝ := k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)

private theorem thinRect_energy_step1 {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ p in thinRect L ε, ∫ q in thinRect L ε,
        (u_rect p - u_rect q) ^ 2 /
          ‖p - q‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2 * s) =
      ∫ x in Icc 0 L ×ˢ Icc 0 L, ∫ y in Icc (-ε) ε ×ˢ Icc (-ε) ε,
        shearKernelFn s (x.1 - x.2) (y.1 - y.2) := by
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    Function.uncurry fun p q ↦ (u_rect p - u_rect q) ^ 2 /
      ‖p - q‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) + 2 * s)
  have hint_prod : Integrable F ((volume.restrict (thinRect L ε)).prod
      (volume.restrict (thinRect L ε))) := thinRect_energy_integrable hL hε hs0 hs1
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have heq_fn : F = (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      shearKernelFn s (w.1.1 - w.1.2) (w.2.1 - w.2.2)) ∘ rectSwapEquiv := by
    ext ⟨p, q⟩
    have hsq : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    simp only [F, Function.uncurry_apply_pair, Function.comp_apply, rectSwapEquiv_apply,
      u_rect_apply, shearKernelFn, hfinrank, show (2 : ℝ) + 2 * s = 2 * (1 + s) by ring,
      Real.rpow_mul (norm_nonneg _), Real.rpow_two, hsq]
  have hint_swap : IntegrableOn
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ shearKernelFn s (w.1.1 - w.1.2) (w.2.1 - w.2.2))
      ((Icc 0 L ×ˢ Icc 0 L) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)) := by
    have hp : IntegrableOn F (thinRect L ε ×ˢ thinRect L ε) (volume.prod volume) := by
      simpa [IntegrableOn, Measure.prod_restrict] using hint_prod
    rw [heq_fn, ← rectSwapEquiv_preimage L ε] at hp
    exact (volume_preserving_rectSwapEquiv.integrableOn_comp_preimage
      rectSwapEquiv.measurableEmbedding).mp hp
  change ∫ p in thinRect L ε, ∫ q in thinRect L ε, F (p, q) = _
  rw [(integral_prod F hint_prod).symm, Measure.prod_restrict, ← rectSwapEquiv_preimage L ε,
    heq_fn]
  change ∫ z in rectSwapEquiv ⁻¹' ((Icc 0 L ×ˢ Icc 0 L) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)),
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ shearKernelFn s (w.1.1 - w.1.2) (w.2.1 - w.2.2))
        (rectSwapEquiv z) ∂(volume.prod volume) = _
  rw [volume_preserving_rectSwapEquiv.setIntegral_preimage_emb rectSwapEquiv.measurableEmbedding
      (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ shearKernelFn s (w.1.1 - w.1.2) (w.2.1 - w.2.2))
      ((Icc 0 L ×ˢ Icc 0 L) ×ˢ (Icc (-ε) ε ×ˢ Icc (-ε) ε)),
    Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hint_swap)]

private theorem thinRect_energy_step2 {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε) (hs0 : 0 < s)
    (hker_wt : IntegrableOn (fun z : ℝ × ℝ ↦ (2 * ε - |z.2|) * shearKernelFn s z.1 z.2)
      (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε))) :
    ∫ x in Icc 0 L ×ˢ Icc 0 L, ∫ y in Icc (-ε) ε ×ˢ Icc (-ε) ε,
        shearKernelFn s (x.1 - x.2) (y.1 - y.2) =
      ∫ h in Icc (-L) L, (L - |h|) *
        ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * shearKernelFn s h k := by
  let G : ℝ → ℝ := fun h ↦ ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * shearKernelFn s h k
  have hG_int : IntegrableOn G (Icc (-L) L) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hker_wt
    exact hker_wt.integral_prod_left
  have hy_eq : ∀ x : ℝ × ℝ, x.1 ≠ x.2 →
      ∫ y in Icc (-ε) ε ×ˢ Icc (-ε) ε, shearKernelFn s (x.1 - x.2) (y.1 - y.2) =
        G (x.1 - x.2) := fun x hx ↦ by
    have hc : Continuous (fun k : ℝ ↦ shearKernelFn s (x.1 - x.2) k) :=
      continuous_shearKernel (sub_ne_zero.mpr hx) (by linarith : 0 ≤ 1 + s)
    have hc2 : Continuous (fun y : ℝ × ℝ ↦ shearKernelFn s (x.1 - x.2) (y.1 - y.2)) :=
      hc.comp (continuous_fst.sub continuous_snd)
    have hc2_int : IntegrableOn (fun y : ℝ × ℝ ↦ shearKernelFn s (x.1 - x.2) (y.1 - y.2))
        (Icc (-ε) ε ×ˢ Icc (-ε) ε) (volume.prod volume) := by
      simpa [Measure.volume_eq_prod] using
        hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hc2_int]; dsimp only
    exact integral_Icc_symm_sub_eq_tent hε.le hc.continuousOn.integrableOn_Icc
  have hnull2 : volume {x : ℝ × ℝ | x.1 = x.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null
      (isClosed_eq continuous_fst continuous_snd).measurableSet]
    refine Filter.Eventually.of_forall fun a ↦ ?_
    have hpre : Prod.mk a ⁻¹' {x : ℝ × ℝ | x.1 = x.2} = {a} := by ext b; simp [eq_comm]
    simp [hpre]
  have hae_x : ∀ᵐ x : ℝ × ℝ, x ∈ Icc 0 L ×ˢ Icc 0 L → x.1 ≠ x.2 :=
    (ae_iff.mpr (by simpa [not_not] using hnull2)).mono fun _ hx _ ↦ hx
  rw [setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc)
      (hae_x.mono fun x hx hmem ↦ hy_eq x (hx hmem)),
    Measure.volume_eq_prod, setIntegral_prod (fun x : ℝ × ℝ ↦ G (x.1 - x.2))
      (by simpa [Measure.volume_eq_prod] using integrableOn_sub_box hG_int)]
  exact integral_Icc_sub_eq_tent hL.le hG_int

private theorem thinRect_energy_step3 {L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε) (hs0 : 0 < s)
    (hker_wt : IntegrableOn (fun z : ℝ × ℝ ↦ (2 * ε - |z.2|) * shearKernelFn s z.1 z.2)
      (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε))) :
    ∫ h in Icc (-L) L, (L - |h|) *
        ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * shearKernelFn s h k =
      4 * ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε),
        (L - h) * (2 * ε - k) * shearKernelFn s h k := by
  let G : ℝ → ℝ := fun h ↦ ∫ k in Icc (-2 * ε) (2 * ε), (2 * ε - |k|) * shearKernelFn s h k
  let Gpos : ℝ → ℝ := fun h ↦ ∫ k in Icc 0 (2 * ε), (2 * ε - k) * shearKernelFn s h k
  have hGpos_int : IntegrableOn (fun h : ℝ ↦ (L - |h|) * Gpos h) (Icc (-L) L) := by
    have hsub : IntegrableOn (fun z : ℝ × ℝ ↦ (2 * ε - |z.2|) * shearKernelFn s z.1 z.2)
        (Icc (-L) L ×ˢ Icc 0 (2 * ε)) :=
      hker_wt.mono_set (Set.prod_mono_right (Icc_subset_Icc (by linarith : -2 * ε ≤ 0) le_rfl))
    have hwt2 : IntegrableOn
        (fun z : ℝ × ℝ ↦ (L - |z.1|) * ((2 * ε - |z.2|) * shearKernelFn s z.1 z.2))
        (Icc (-L) L ×ˢ Icc 0 (2 * ε)) := by
      refine hsub.bdd_mul (c := L)
        ((continuous_const.sub continuous_fst.abs).measurable).aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (by linarith [abs_le.mpr ⟨hz.1.1, hz.1.2⟩])]
      linarith [abs_nonneg z.1]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hwt2
    have hleft : IntegrableOn (fun h : ℝ ↦ ∫ k in Icc 0 (2 * ε),
        (L - |h|) * ((2 * ε - |k|) * shearKernelFn s h k)) (Icc (-L) L) := hwt2.integral_prod_left
    refine hleft.congr_fun (fun h _ ↦ ?_) measurableSet_Icc
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun k hk ↦ by rw [abs_of_nonneg hk.1]
  have hae_h : ∀ᵐ h : ℝ, h ∈ Icc (-L) L → h ≠ 0 := (ae_iff.mpr (by simp)).mono fun _ hx _ ↦ hx
  have hcongr : ∫ h in Icc (-L) L, (L - |h|) * G h =
      2 * ∫ h in Icc (-L) L, (L - |h|) * Gpos h := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Icc (hae_h.mono fun h hh hmem ↦ ?_)
    have hsym : G h = 2 * Gpos h := by
      have hkc : ContinuousOn (fun k : ℝ ↦ (2 * ε - |k|) * shearKernelFn s h k)
          (Icc (-(2 * ε)) (2 * ε)) := ((continuous_const.sub continuous_abs).mul
            (continuous_shearKernel (hh hmem) (by linarith : 0 ≤ 1 + s))).continuousOn
      rw [show G h = ∫ k in Icc (-(2 * ε)) (2 * ε), (2 * ε - |k|) * shearKernelFn s h k by
            simp only [G, neg_mul],
        integral_Icc_symm_of_even (by linarith) hkc.integrableOn_Icc
          fun k ↦ by simp [shearKernelFn, abs_neg]]
      congr 1; exact setIntegral_congr_fun measurableSet_Icc fun k hk ↦ by rw [abs_of_nonneg hk.1]
    rw [hsym]; ring
  rw [hcongr, integral_Icc_symm_of_even hL.le hGpos_int
    (fun h ↦ by simp [Gpos, shearKernelFn, abs_neg])]
  have hpos_eq : ∫ h in Icc 0 L, (L - |h|) * Gpos h =
      ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε), (L - h) * (2 * ε - k) * shearKernelFn s h k := by
    refine setIntegral_congr_fun measurableSet_Icc fun h hh ↦ ?_
    rw [abs_of_nonneg hh.1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun k _ ↦ by ring
  rw [hpos_eq]; ring

/-- Exact shear change-of-variables formula for the regional fractional energy of `u_rect` over
`thinRect L ε` (`main.tex:2649-2657`). -/
theorem thinRect_energy_eq_shear {c L ε s : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    regionalFracEnergy c s (thinRect L ε) u_rect =
      2 * c * ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε),
        (L - h) * (2 * ε - k) * (k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)) := by
  have hker := integrableOn_shearKernel hL hε hs0 hs1
  have hker_wt : IntegrableOn (fun z : ℝ × ℝ ↦ (2 * ε - |z.2|) * shearKernelFn s z.1 z.2)
      (Icc (-L) L ×ˢ Icc (-2 * ε) (2 * ε)) := by
    refine hker.bdd_mul (c := 2 * ε)
      ((continuous_const.sub continuous_snd.abs).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_)
    have hle : -(2 * ε) ≤ z.2 := by linarith [hz.2.1]
    rw [Real.norm_of_nonneg (by linarith [abs_le.mpr ⟨hle, hz.2.2⟩])]; linarith [abs_nonneg z.2]
  rw [regionalFracEnergy_def, thinRect_energy_step1 hL hε hs0 hs1,
    thinRect_energy_step2 hL hε hs0 hker_wt, thinRect_energy_step3 hL hε hs0 hker_wt]
  change (c / 2) * (4 * ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε),
      (L - h) * (2 * ε - k) * (k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s))) = _
  ring

/-- Upper bound `\eqref{reg_counterex1}` on the regional fractional energy of `u_rect` via the
sheared integral over `[0, L] × [0, 2ε]`. -/
theorem thinRect_energy_le_shear {c L ε s : ℝ} (hc : 0 ≤ c) (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    regionalFracEnergy c s (thinRect L ε) u_rect ≤
      4 * c * L * ε * ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε),
        k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s) := by
  rw [thinRect_energy_eq_shear hL hε hs0 hs1]
  let K : ℝ → ℝ → ℝ := fun h k ↦ k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)
  have hker : Integrable (fun z : ℝ × ℝ ↦ K z.1 z.2)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 (2 * ε)))) := by
    have hs := (integrableOn_shearKernel hL hε hs0 hs1).mono_set (Set.prod_mono
      (Icc_subset_Icc (by linarith : -L ≤ 0) le_rfl)
      (Icc_subset_Icc (by linarith : -2 * ε ≤ 0) le_rfl))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
  have hwt : Integrable (fun z : ℝ × ℝ ↦ (L - z.1) * (2 * ε - z.2) * K z.1 z.2)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 (2 * ε)))) := by
    refine hker.bdd_mul (c := 2 * L * ε)
      (((continuous_const.sub continuous_fst).mul
        (continuous_const.sub continuous_snd)).measurable).aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
    have hnn : 0 ≤ (L - z.1) * (2 * ε - z.2) :=
      mul_nonneg (sub_nonneg.mpr hz.1.2) (sub_nonneg.mpr hz.2.2)
    rw [Real.norm_of_nonneg hnn]
    calc (L - z.1) * (2 * ε - z.2) ≤ L * (2 * ε) :=
          mul_le_mul (by linarith [hz.1.1]) (by linarith [hz.2.1]) (sub_nonneg.mpr hz.2.2) hL.le
      _ = 2 * L * ε := by ring
  have hle : ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε), (L - h) * (2 * ε - k) * K h k ≤
      ∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε), (2 * L * ε) * K h k := by
    refine integral_mono_ae hwt.integral_prod_left
      (hker.const_mul (2 * L * ε)).integral_prod_left ?_
    filter_upwards [hwt.prod_right_ae, (hker.const_mul (2 * L * ε)).prod_right_ae,
      ae_restrict_mem measurableSet_Icc] with h hh1 hh2 hh
    refine integral_mono_ae hh1 hh2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with k hk
    have hKnn : 0 ≤ K h k := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    refine mul_le_mul_of_nonneg_right ?_ hKnn
    calc (L - h) * (2 * ε - k) ≤ L * (2 * ε) :=
          mul_le_mul (by linarith [hh.1]) (by linarith [hk.1]) (sub_nonneg.mpr hk.2) hL.le
      _ = 2 * L * ε := by ring
  simp_rw [integral_const_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private theorem integral_region_one_le {h s : ℝ} (hh : 0 < h) (hs0 : 0 < s) :
    ∫ k in (0 : ℝ)..h, k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s) ≤ (1 / 3 : ℝ) * h ^ (1 - 2 * s) := by
  have hcontL := continuous_shearKernel hh.ne' (by linarith : 0 ≤ 1 + s)
  have hcontR : Continuous (fun k : ℝ ↦ h ^ (-2 - 2 * s) * k ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  have hle := intervalIntegral.integral_mono_on hh.le
    (hcontL.intervalIntegrable (μ := volume) 0 h)
    (hcontR.intervalIntegrable (μ := volume) 0 h) fun k _ ↦ by
      have hden : h ^ (2 + 2 * s) ≤ (h ^ 2 + k ^ 2) ^ (1 + s) := by
        rw [show (2 : ℝ) + 2 * s = 2 * (1 + s) by ring, Real.rpow_mul hh.le, Real.rpow_two]
        exact Real.rpow_le_rpow (sq_nonneg h) (by linarith [sq_nonneg k]) (by linarith)
      have hdiv : k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s) ≤ k ^ 2 / h ^ (2 + 2 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg k) (Real.rpow_pos_of_pos hh _) hden
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg hh.le, mul_comm, show -(2 + 2 * s) = -2 - 2 * s by ring]
  refine hle.trans_eq ?_
  have h3 : h ^ (3 : ℕ) = h ^ (3 : ℝ) := by norm_num
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
  norm_num
  rw [h3, show h ^ (-2 - 2 * s) * (h ^ (3 : ℝ) / 3) = (1 / 3) * (h ^ (-2 - 2 * s) * h ^ (3 : ℝ))
      by ring,
    ← Real.rpow_add hh, show (-2 - 2 * s + 3 : ℝ) = 1 - 2 * s by ring]

private theorem integral_region_two_le_rpow {h ε s : ℝ} (hh : 0 < h) (hε : h < 2 * ε)
    (hs0 : 0 < s) :
    ∫ k in h..(2 * ε), k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s) ≤ ∫ k in h..(2 * ε), k ^ (-2 * s) := by
  have hcontL := continuous_shearKernel hh.ne' (by linarith : 0 ≤ 1 + s)
  have hcontR : ContinuousOn (fun k : ℝ ↦ k ^ (-2 * s)) (Set.uIcc h (2 * ε)) := by
    rw [Set.uIcc_of_le hε.le]
    exact continuousOn_id.rpow_const fun k hk ↦ Or.inl (lt_of_lt_of_le hh hk.1).ne'
  refine intervalIntegral.integral_mono_on hε.le (hcontL.intervalIntegrable h (2 * ε))
    hcontR.intervalIntegrable fun k hk ↦ ?_
  have hk0 : 0 < k := lt_of_lt_of_le hh hk.1
  have hden : k ^ (2 + 2 * s) ≤ (h ^ 2 + k ^ 2) ^ (1 + s) := by
    rw [show (2 : ℝ) + 2 * s = 2 * (1 + s) by ring, Real.rpow_mul hk0.le, Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg k) (by linarith [sq_nonneg h]) (by linarith)
  have hdiv : k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s) ≤ k ^ 2 / k ^ (2 + 2 * s) :=
    div_le_div_of_nonneg_left (sq_nonneg k) (Real.rpow_pos_of_pos hk0 _) hden
  refine hdiv.trans_eq ?_
  rw [← Real.rpow_two k, ← Real.rpow_sub hk0, show (2 : ℝ) - (2 + 2 * s) = -2 * s by ring]

/-- Three-regime upper bound (`\eqref{eq:counterexample_integral_bound}`) on the sheared double
integral over `[0, L] × [0, 2ε]` for `0 < L < 2ε` and `0 < s < 1`. -/
theorem thinRect_shear_integral_three_regime_le {L ε s : ℝ} (hL : 0 < L) (hLε : L < 2 * ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (∫ h in Icc 0 L, ∫ k in Icc 0 (2 * ε), k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)) ≤
      if s < 1 / 2 then
        (1 / (6 * (1 - s)) + 1 / (1 - 2 * s)) * L * (2 * ε) ^ (1 - 2 * s)
      else if s = 1 / 2 then
        L * (4 / 3 + Real.log (2 * ε / L))
      else
        (1 / (6 * (1 - s)) + 1 / (2 * (2 * s - 1) * (1 - s))) * L ^ (2 - 2 * s) := by
  let K : ℝ → ℝ → ℝ := fun h k ↦ k ^ 2 / (h ^ 2 + k ^ 2) ^ (1 + s)
  have hε0 : 0 < 2 * ε := by linarith
  have hker : Integrable (fun z : ℝ × ℝ ↦ K z.1 z.2)
      ((volume.restrict (Icc 0 L)).prod (volume.restrict (Icc 0 (2 * ε)))) := by
    have hs := (integrableOn_shearKernel hL (by linarith : 0 < ε) hs0 hs1).mono_set
      (Set.prod_mono (Icc_subset_Icc (by linarith : -L ≤ 0) le_rfl)
        (Icc_subset_Icc (by linarith : -2 * ε ≤ 0) le_rfl))
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hs
  have hint_lhs : IntegrableOn (fun h : ℝ ↦ ∫ k in Icc 0 (2 * ε), K h k) (Icc 0 L) :=
    hker.integral_prod_left
  have hsplit : ∀ h ∈ Ioc 0 L,
      ∫ k in Icc 0 (2 * ε), K h k = (∫ k in (0 : ℝ)..h, K h k) + ∫ k in h..(2 * ε), K h k := by
    intro h hh
    have hc := continuous_shearKernel hh.1.ne' (by linarith : 0 ≤ 1 + s)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε0.le,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 h) (hc.intervalIntegrable h (2 * ε))]
  have hi_r1 : IntervalIntegrable (fun h : ℝ ↦ (1 / 3 : ℝ) * h ^ (1 - 2 * s)) volume 0 L :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).const_mul _
  have hint_r1 : ∫ h in (0 : ℝ)..L, (1 / 3 : ℝ) * h ^ (1 - 2 * s) =
      L ^ (2 - 2 * s) / (6 * (1 - s)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero, show 1 - 2 * s + 1 = 2 - 2 * s by ring]
    have h1s : 1 - s ≠ 0 := by linarith
    field_simp; ring
  have hae_Ioc : ∀ᵐ h ∂volume.restrict (Icc 0 L), h ∈ Ioc 0 L :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)) ▸
      ae_restrict_mem measurableSet_Ioc
  rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs_lt).elim]
    let C₂ := (2 * ε) ^ (1 - 2 * s) / (1 - 2 * s)
    have hmono := integral_mono_ae hint_lhs ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hL.le).mp (hi_r1.add (intervalIntegrable_const (c := C₂)))) (hae_Ioc.mono fun h hh ↦ by
        dsimp only
        rw [hsplit h hh]
        refine add_le_add (integral_region_one_le hh.1 hs0)
          ((integral_region_two_le_rpow hh.1 (lt_of_le_of_lt hh.2 hLε) hs0).trans ?_)
        rw [integral_rpow (Or.inl (by linarith : -1 < -2 * s)), show -2 * s + 1 = 1 - 2 * s by ring]
        exact div_le_div_of_nonneg_right
          (sub_le_self ((2 * ε) ^ (1 - 2 * s)) (Real.rpow_nonneg hh.1.le _))
          (by linarith : 0 ≤ 1 - 2 * s))
    conv_rhs at hmono => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    rw [intervalIntegral.integral_add hi_r1 (intervalIntegrable_const (c := C₂)), hint_r1,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hLpow : L ^ (2 - 2 * s) ≤ L * (2 * ε) ^ (1 - 2 * s) := by
      rw [show (2 - 2 * s : ℝ) = 1 + (1 - 2 * s) by ring, Real.rpow_add hL, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLε.le (by linarith)) hL.le
    refine hmono.trans ?_
    have h1s : 0 < 6 * (1 - s) := by linarith
    calc L ^ (2 - 2 * s) / (6 * (1 - s)) + L * C₂
        ≤ (L * (2 * ε) ^ (1 - 2 * s)) / (6 * (1 - s)) + L * C₂ :=
          add_le_add (div_le_div_of_nonneg_right hLpow h1s.le) le_rfl
      _ = (1 / (6 * (1 - s)) + 1 / (1 - 2 * s)) * L * (2 * ε) ^ (1 - 2 * s) := by
          simp only [C₂]; ring
  · simp only [lt_irrefl, ite_false, ite_true]
    have hi_log : IntervalIntegrable (fun h : ℝ ↦ Real.log (2 * ε) - Real.log h) volume 0 L :=
      intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
    have hmono := integral_mono_ae hint_lhs ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hL.le).mp (hi_r1.add hi_log)) (hae_Ioc.mono fun h hh ↦ by
        dsimp only
        rw [hsplit h hh]
        refine add_le_add (integral_region_one_le hh.1 hs0)
          ((integral_region_two_le_rpow hh.1 (lt_of_le_of_lt hh.2 hLε) hs0).trans_eq ?_)
        simp_rw [show (-2 : ℝ) * (1 / 2) = -1 by ring, Real.rpow_neg_one]
        rw [integral_inv_of_pos hh.1 hε0, Real.log_div hε0.ne' hh.1.ne'])
    conv_rhs at hmono => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    rw [intervalIntegral.integral_add hi_r1 hi_log, hint_r1,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log',
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log_from_zero] at hmono
    refine hmono.trans_eq ?_
    rw [show (2 - 2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, Real.log_div hε0.ne' hL.ne']
    ring
  · simp only [not_lt.mpr hs_gt.le, hs_gt.ne', ite_false]
    have hi_r2 : IntervalIntegrable (fun h : ℝ ↦ h ^ (1 - 2 * s) / (2 * s - 1)) volume 0 L :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * s)).div_const _
    have hmono := integral_mono_ae hint_lhs ((intervalIntegrable_iff_integrableOn_Icc_of_le
      hL.le).mp (hi_r1.add hi_r2)) (hae_Ioc.mono fun h hh ↦ by
        dsimp only
        rw [hsplit h hh]
        refine add_le_add (integral_region_one_le hh.1 hs0)
          ((integral_region_two_le_rpow hh.1 (lt_of_le_of_lt hh.2 hLε) hs0).trans ?_)
        rw [integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hh.1 hε0⟩),
          show -2 * s + 1 = 1 - 2 * s by ring,
          show ((2 * ε) ^ (1 - 2 * s) - h ^ (1 - 2 * s)) / (1 - 2 * s) =
            (h ^ (1 - 2 * s) - (2 * ε) ^ (1 - 2 * s)) / (2 * s - 1) by
              rw [show 1 - 2 * s = -(2 * s - 1) by ring, div_neg]; ring]
        exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hε0.le _)) (by linarith))
    conv_rhs at hmono => rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    rw [intervalIntegral.integral_add hi_r1 hi_r2, hint_r1, intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith : -1 < 1 - 2 * s)), Real.zero_rpow (by linarith),
      sub_zero, show 1 - 2 * s + 1 = 2 - 2 * s by ring] at hmono
    refine hmono.trans_eq ?_
    have h1s : 1 - s ≠ 0 := by linarith
    have h2s : 2 * s - 1 ≠ 0 := by linarith
    field_simp

/-- Three-regime upper bound (`\eqref{eq:counterexample_rayleigh_bound}`) on the regional Rayleigh
quotient of `u_rect` over `thinRect L ε` for `0 < L < 2ε` and `0 < s < 1`. -/
theorem thinRect_rayleigh_three_regime_le {c L ε s : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (hLε : L < 2 * ε) (hs0 : 0 < s) (hs1 : s < 1) :
    regionalRayleighQuotient c s (thinRect L ε) u_rect ≤
      (6 * c / ε ^ 2) *
        if s < 1 / 2 then
          (1 / (6 * (1 - s)) + 1 / (1 - 2 * s)) * L * (2 * ε) ^ (1 - 2 * s)
        else if s = 1 / 2 then
          L * (4 / 3 + Real.log (2 * ε / L))
        else
          (1 / (6 * (1 - s)) + 1 / (2 * (2 * s - 1) * (1 - s))) * L ^ (2 - 2 * s) := by
  have hε : 0 < ε := by linarith
  rw [regionalRayleighQuotient_apply, thinRect_l2_sq_eq hL hε]
  have hE := (thinRect_energy_le_shear hc hL hε hs0 hs1).trans
    (mul_le_mul_of_nonneg_left (thinRect_shear_integral_three_regime_le hL hLε hs0 hs1)
      (by positivity))
  refine (div_le_div_of_nonneg_right hE (by positivity)).trans_eq ?_
  have hL0 : L ≠ 0 := hL.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  field_simp; ring

private theorem volume_real_thinRect {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    volume.real (thinRect L ε) = 2 * L * ε := by
  have h1 : volume.real (thinRect L ε) = ∫ _ in thinRect L ε, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, setIntegral_thinRect_eq]
  have heq : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ : ℝ × ℝ ↦ (1 : ℝ) * (1 : ℝ) := by ext; ring
  rw [heq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))]
  have hx : ∫ _ in Icc (0 : ℝ) L, (1 : ℝ) = L := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]; simp
  have hy : ∫ _ in Icc (-ε) ε, (1 : ℝ) = 2 * ε := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]; simp; ring
  rw [hx, hy]; ring

/-- Strict positivity of `λ₂(thinRect L ε)` (`main.tex:2774`). -/
theorem thinRect_lambdaTwo_pos {c L ε s : ℝ} (hc : 0 < c) (hL : 0 < L) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    0 < regionalLambdaTwo c s (thinRect L ε) := by
  have hvol : 0 < volume.real (thinRect L ε) := by
    rw [volume_real_thinRect hL hε]; positivity
  have hdiam : 0 < Metric.diam (thinRect L ε) :=
    lt_of_lt_of_le (by positivity) (two_mul_le_diam_thinRect hL.le hε.le)
  exact regionalLambdaTwo_pos_of_bdd hc hs0.le (measurableSet_thinRect L ε)
    (isBounded_thinRect L ε) hvol hdiam ⟨u_rect, u_rect_admissible_thinRect hL hε hs0 hs1⟩

/-- Strict positivity of `λ₂(fixedDiamRect D L)` (`main.tex:2774`). -/
theorem fixedDiamRect_lambdaTwo_pos {c D L s : ℝ} (hc : 0 < c) (hL : 0 < L) (hLD : L < D)
    (hs0 : 0 < s) (hs1 : s < 1) :
    0 < regionalLambdaTwo c s (fixedDiamRect D L) := by
  rw [fixedDiamRect_apply]
  exact thinRect_lambdaTwo_pos hc hL (fixedDiamEps_pos hL.le hLD) hs0 hs1

private theorem tendsto_three_regime_bound {c ε₀ s : ℝ} {ε : ℝ → ℝ} (hε₀ : 0 < ε₀)
    (hε_tend : Tendsto ε (𝓝[>] 0) (𝓝 ε₀)) (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun L : ℝ ↦
      (6 * c / (ε L) ^ 2) *
        if s < 1 / 2 then
          (1 / (6 * (1 - s)) + 1 / (1 - 2 * s)) * L * (2 * ε L) ^ (1 - 2 * s)
        else if s = 1 / 2 then
          L * (4 / 3 + Real.log (2 * ε L / L))
        else
          (1 / (6 * (1 - s)) + 1 / (2 * (2 * s - 1) * (1 - s))) * L ^ (2 - 2 * s))
      (𝓝[>] 0) (𝓝 0) := by
  have h2ε : Tendsto (fun L : ℝ ↦ 2 * ε L) (𝓝[>] 0) (𝓝 (2 * ε₀)) := hε_tend.const_mul 2
  have hpref : Tendsto (fun L : ℝ ↦ 6 * c / (ε L) ^ 2) (𝓝[>] 0) (𝓝 (6 * c / ε₀ ^ 2)) :=
    tendsto_const_nhds.div (hε_tend.pow 2) (by positivity)
  have hLid : Tendsto (fun L : ℝ ↦ L) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt.tendsto
  have htail : Tendsto (fun L : ℝ ↦
      if s < 1 / 2 then
        (1 / (6 * (1 - s)) + 1 / (1 - 2 * s)) * L * (2 * ε L) ^ (1 - 2 * s)
      else if s = 1 / 2 then
        L * (4 / 3 + Real.log (2 * ε L / L))
      else
        (1 / (6 * (1 - s)) + 1 / (2 * (2 * s - 1) * (1 - s))) * L ^ (2 - 2 * s))
      (𝓝[>] 0) (𝓝 0) := by
    rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
    · simp only [hs_lt, ite_true]
      simpa using ((tendsto_const_nhds.mul hLid).mul
        (h2ε.rpow_const (Or.inl (by positivity : 2 * ε₀ ≠ 0))))
    · simp only [lt_irrefl, ite_false, ite_true]
      have hlog_eps : Tendsto (fun L : ℝ ↦ Real.log (2 * ε L)) (𝓝[>] 0)
          (𝓝 (Real.log (2 * ε₀))) := (Real.continuousAt_log (by positivity)).tendsto.comp h2ε
      have hmul_log : Tendsto (fun L : ℝ ↦ L * Real.log L) (𝓝[>] 0) (𝓝 0) := by
        have ho := (isLittleO_log_rpow_nhdsGT_zero (r := -1) (by norm_num)).tendsto_div_nhds_zero
        refine ho.congr' (eventually_nhdsWithin_of_forall fun L (hL : 0 < L) ↦ ?_)
        rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
      have hdiff : Tendsto (fun L : ℝ ↦ L * (4 / 3 + Real.log (2 * ε L)) - L * Real.log L)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hLid.mul (tendsto_const_nhds.add hlog_eps)).sub hmul_log
      refine hdiff.congr' ?_
      have hev_pos : ∀ᶠ L in 𝓝[>] (0 : ℝ), 0 < 2 * ε L :=
        h2ε.eventually (lt_mem_nhds (by positivity))
      filter_upwards [hev_pos, self_mem_nhdsWithin] with L h2ε_pos hL_pos
      rw [Real.log_div h2ε_pos.ne' hL_pos.ne']; ring
    · simp only [not_lt.mpr hs_gt.le, hs_gt.ne', ite_false]
      have hpow : Tendsto (fun L : ℝ ↦ L ^ (2 - 2 * s)) (𝓝[>] 0) (𝓝 0) := by
        have ht := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - 2 * s)).tendsto 0
        rw [Real.zero_rpow (by linarith)] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.mul hpow
  simpa using hpref.mul htail

/-- The regional Rayleigh quotient of `u_rect` on `[0, L] × [-ε, ε]` tends to `0` as `L → 0⁺`. -/
theorem thinRect_rayleigh_tendsto_zero {c ε s : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun L ↦ regionalRayleighQuotient c s (thinRect L ε) u_rect)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_three_regime_bound (c := c) hε tendsto_const_nhds hs0 hs1)
    (eventually_nhdsWithin_of_forall fun L _ ↦
      regionalRayleighQuotient_nonneg hc (thinRect L ε) u_rect) ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < 2 * ε)] with L hL
  exact thinRect_rayleigh_three_regime_le hc hL.1 hL.2 hs0 hs1

/-- The first nontrivial regional eigenvalue `λ₂(thinRect L ε)` tends to `0` as `L → 0⁺`. -/
theorem thinRect_lambdaTwo_tendsto_zero {c ε s : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun L ↦ regionalLambdaTwo c s (thinRect L ε))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (thinRect_rayleigh_tendsto_zero hc hε hs0 hs1)
    (eventually_nhdsWithin_of_forall fun L _ ↦ regionalLambdaTwo_nonneg hc (thinRect L ε))
    (eventually_nhdsWithin_of_forall fun _ hL ↦
      regionalLambdaTwo_le hc (u_rect_admissible_thinRect hL hε hs0 hs1))

/-- The regional Rayleigh quotient of `u_rect` on the fixed-diameter rectangle `fixedDiamRect D L`
tends to `0` as `L → 0⁺` (`main.tex:2800-2810`). -/
theorem fixedDiamRect_rayleigh_tendsto_zero {c D s : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun L ↦ regionalRayleighQuotient c s (fixedDiamRect D L) u_rect)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_three_regime_bound (c := c) (half_pos hD) (fixedDiamEps_tendsto hD) hs0 hs1)
    (eventually_nhdsWithin_of_forall fun L _ ↦
      regionalRayleighQuotient_nonneg hc (fixedDiamRect D L) u_rect) ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hD)] with L hL
  exact thinRect_rayleigh_three_regime_le hc hL.1 (lt_two_mul_fixedDiamEps hL.1.le hL.2) hs0 hs1

/-- The first nontrivial regional eigenvalue `λ₂(fixedDiamRect D L)` tends to `0` as `L → 0⁺`
(`main.tex:2809`). -/
theorem fixedDiamRect_lambdaTwo_tendsto_zero {c D s : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto (fun L ↦ regionalLambdaTwo c s (fixedDiamRect D L)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (fixedDiamRect_rayleigh_tendsto_zero hc hD hs0 hs1) ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun L _ ↦ regionalLambdaTwo_nonneg hc (fixedDiamRect D L)
  · filter_upwards [Ioo_mem_nhdsGT hD] with L hL
    exact regionalLambdaTwo_le hc (u_rect_admissible_fixedDiamRect hL.1 hL.2 hs0 hs1)

/-- No positive diameter function `B(diam Ω)` can bound the Rayleigh quotients of `u_rect` from
below across fixed-diameter thin rectangles `fixedDiamRect D L` (`main.tex:2814-2828`). -/
theorem no_positive_diameter_lower_bound_rayleigh {c D s : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hs0 : 0 < s) (hs1 : s < 1) {B : ℝ → ℝ} (hBpos : 0 < B D) :
    ¬ ∀ L ∈ Ioo (0 : ℝ) D,
      B (Metric.diam (fixedDiamRect D L)) ≤
        regionalRayleighQuotient c s (fixedDiamRect D L) u_rect := by
  intro hbound
  have hev : ∀ᶠ L in 𝓝[>] (0 : ℝ),
      B D ≤ regionalRayleighQuotient c s (fixedDiamRect D L) u_rect := by
    filter_upwards [Ioo_mem_nhdsGT hD] with L hL
    have h := hbound L hL
    rwa [diam_fixedDiamRect hL.1.le hL.2.le] at h
  have hle : B D ≤ 0 :=
    ge_of_tendsto (fixedDiamRect_rayleigh_tendsto_zero hc hD hs0 hs1) hev
  linarith

/-- No positive diameter function `B(diam Ω)` can bound the regional eigenvalue
`regionalLambdaTwo` from below across fixed-diameter thin rectangles `fixedDiamRect D L` for
`L ∈ (0, D)` (`main.tex:2814-2828`). -/
theorem no_positive_diameter_lower_bound {c D s : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hs0 : 0 < s) (hs1 : s < 1) {B : ℝ → ℝ} (hBpos : 0 < B D) :
    ¬ ∀ L ∈ Ioo (0 : ℝ) D,
      B (Metric.diam (fixedDiamRect D L)) ≤ regionalLambdaTwo c s (fixedDiamRect D L) := by
  intro hbound
  refine no_positive_diameter_lower_bound_rayleigh hc hD hs0 hs1 hBpos fun L hL ↦ ?_
  exact (hbound L hL).trans
    (regionalLambdaTwo_le hc (u_rect_admissible_fixedDiamRect hL.1 hL.2 hs0 hs1))

end CounterexampleSec33

section RegionalModulusConjecture

/-- `z₁`-slice `Ω_{z₁} = {p ∈ ℝⁿ : (z₁, p) ∈ Ω}` of a domain `Ω ⊆ ℝⁿ⁺¹`. -/
@[expose] def domainSlice {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) z₁ fun i ↦ p i) ∈ Ω}

/-- Definitional expansion of `domainSlice`. -/
theorem domainSlice_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₁ : ℝ) :
    domainSlice Ω z₁ =
      {p | WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) z₁ fun i ↦ p i) ∈ Ω} := rfl

@[simp]
theorem mem_domainSlice_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (z₁ : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ domainSlice Ω z₁ ↔
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) z₁ fun i ↦ p i) ∈ Ω := Iff.rfl

/-- Projected slice kernel `ρ̃(z₁) = ∫_{Ω_{z₁}} ρ(z₁, p) dp`. -/
@[expose] def sliceKernel {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (z₁ : ℝ) : ℝ :=
  ∫ p in domainSlice Ω z₁,
    ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) z₁ fun i ↦ p i))

/-- Definitional expansion of `sliceKernel`. -/
theorem sliceKernel_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (z₁ : ℝ) :
    sliceKernel Ω ρ z₁ =
      ∫ p in domainSlice Ω z₁,
        ρ (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) z₁ fun i ↦ p i)) := rfl

/-- Higher-dimensional regional modulus-of-continuity conjecture (`\label{thm_nd_mod_cont_reg}` in
`arXiv:2507.19023v5`): preservation of a modulus of continuity for solutions of the regional
nonlocal heat equation on a bounded convex domain `Ω ⊆ ℝ^{n + 1}` whose one-dimensional profile
satisfies the slice-projected regional nonlocal heat equation on `[-D / 2, D / 2]`. -/
@[expose] def NonlocalRegionalModulusConjecture (n : ℕ) : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    Convex ℝ Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      (∀ z ∈ Ω, z 0 ∈ Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2)) →
      ∀ (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        IsRadialNonnegAntitoneKernel ρ → Integrable ρ volume →
        Tendsto ρ (cocompact _) (𝓝 0) →
        ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ),
          ContinuousOn (Function.uncurry u) (Ω ×ˢ Ici 0) →
          (∃ M < (1 : ℝ), ∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t → |u x t| ≤ M) →
          (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
            HasDerivAt (u x) (nonlocalOp Ω ρ (fun z ↦ u z t) x) t) →
          ∀ (φ : ℝ → ℝ → ℝ),
            ContinuousOn (Function.uncurry φ) (Icc 0 (Metric.diam Ω / 2) ×ˢ Ici 0) →
            (∀ r t : ℝ, 0 ≤ r → 0 ≤ t → 0 ≤ φ r t) →
            (∀ t : ℝ, 0 ≤ t →
              φ 0 t = 0 ∧ ContinuousWithinAt (fun r ↦ φ r t) (Ici 0) 0 ∧
                ∀ r ∈ Icc 0 (Metric.diam Ω / 2),
                  ∃ d > 0, HasDerivWithinAt (fun s ↦ φ s t) d (Icc 0 (Metric.diam Ω / 2)) r) →
            IsModulusOfContinuity (fun r ↦ φ r 0) Ω (fun x ↦ u x 0) →
            (∀ r ∈ Ioc 0 (Metric.diam Ω / 2), ∀ t : ℝ, 0 < t →
              ∃ φ_t : ℝ, HasDerivAt (fun τ ↦ φ r τ) φ_t t ∧
                (∫ w in Icc (-Metric.diam Ω / 2) (Metric.diam Ω / 2),
                  sliceKernel Ω ρ (w - r) *
                    (oddExtension (fun s ↦ φ s t) w -
                      oddExtension (fun s ↦ φ s t) r)) ≤ φ_t) →
            ∀ t : ℝ, 0 ≤ t → IsModulusOfContinuity (fun r ↦ φ r t) Ω (fun x ↦ u x t)

end RegionalModulusConjecture

end Papers.arxiv_2507_19023
