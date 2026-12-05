module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, "On certain subclasses of
   analytic and harmonic mappings", arXiv:2505.19160, https://arxiv.org/abs/2505.19160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
public import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
public import PaperLib.Analysis.UnivalentFunctions.QuadraticDiscMax
public import Papers.arxiv_2505_19160.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Logarithmic Inverse Hankel Identities and Key Lemmas for `arXiv:2505.19160`

Formalization of Sections 3 and 4 (`Biswas.tex`, lines 265–348) of Raju Biswas, *"On certain
subclasses of analytic and harmonic mappings"* (`arXiv:2505.19160`), under standard Lean axioms.

## Main declarations

* Section 3 (`Biswas.tex:286–310`): `invLogHankelDet_two_one_eq_taylorCoeffZero_biswas`,
  `invLogHankelDet_two_one_eq_localInv_repaired`, `invLogHankelDet_two_one_rotateNormalized`,
  `norm_invLogHankelDet_two_one_rotateNormalized`, and the local-inverse erratum counterexample
  `isSchlicht_z_div_one_sub`, `isLocalInverseAtZero_z_div_one_sub`,
  `invLogHankelDet_two_one_z_div_one_sub`,
  `not_invLogHankelDet_two_one_biswas_quarter_localInv`.
* Section 4, Lemma 4.1 (`\label{lem1}`, `Biswas.tex:318–328`):
  `IsNormalizedCaratheodory.exists_coeff_one_two_three_real_repr`,
  `eqOn_caratheodoryExtremalOne_of_coeff`, `eqOn_caratheodoryExtremalTwo_of_coeff`,
  `caratheodoryExtremalThree`, `isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `taylorCoeffZero_caratheodoryExtremalThree_{one,two,three}`, and
  `IsNormalizedCaratheodory.eqOn_caratheodoryExtremalThree_of_coeff`.
* Section 4, Lemma 4.2 (`\label{lem2}`, `Biswas.tex:329–348`): `choiKimSugawa_max_closedBall`,
  `norm_quad_closedBall_le_choiKimSugawaY`, branch characterizations for `choiKimSugawaY` and
  `choiKimSugawaR`, and the counterexample `not_choiKimSugawaR_biswas_first_branch` at
  `(2, 10, -1)` (`11 ≠ 13`).

## Formalization Notes

* `Biswas.tex:308` (`(\ref{eq3})`): writes `(1/4)*A_2^4` instead of `(1/12)*A_2^4`; refuted at
  `f(z) = z / (1 - z)` (`1/48 ≠ 1/16`).
* `Biswas.tex:344` (Lemma 4.2(ii)): writes `|A| + |B| + |C|` instead of `|A| + |B| - |C|` in the
  first branch of `R(A, B, C)`; refuted at `(2, 10, -1)` (`11 ≠ 13`).
-/

public section

namespace Papers.arxiv_2505_19160

open Complex Filter Metric Set Topology

/-! ### Section 3: Logarithmic inverse Hankel determinant, rotation, and erratum -/

section LogarithmicInverseHankel

/-- Taylor-coefficient expression for `H_{2,1}(F_{f⁻¹}/2)` of `f ∈ IsNormalizedAnalytic`:
`(13 a₂⁴ - 12 a₂² a₃ - 12 a₃² + 12 a₂ a₄) / 48`. -/
theorem invLogHankelDet_two_one_eq_taylorCoeffZero_biswas {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    invLogHankelDet f 2 1 =
      (13 * (taylorCoeffZero f 2) ^ 4 -
        12 * (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        12 * (taylorCoeffZero f 3) ^ 2 +
        12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) / 48 := by
  rw [hf.invLogHankelDet_two_one_eq_taylorCoeffZero]
  ring

/-- Repaired local-inverse expression for `H_{2,1}(F_{f⁻¹}/2)`:
`(1 / 4) * (A₂ A₄ - A₃² + (1 / 12) A₂⁴)` where `Aₖ = taylorCoeffZero g k`. -/
theorem invLogHankelDet_two_one_eq_localInv_repaired {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    invLogHankelDet f 2 1 =
      (1 / 4 : ℂ) *
        (taylorCoeffZero g 2 * taylorCoeffZero g 4 - (taylorCoeffZero g 3) ^ 2 +
          (1 / 12 : ℂ) * (taylorCoeffZero g 2) ^ 4) :=
  hf.invLogHankelDet_two_one_eq_localInv hg

/-- Rotational covariance: `H_{2,1}(F_{f_θ⁻¹}/2) = exp(4 i θ) * H_{2,1}(F_{f⁻¹}/2)`. -/
theorem invLogHankelDet_two_one_rotateNormalized {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    invLogHankelDet (Complex.rotateNormalized θ f) 2 1 =
      Complex.exp (4 * I * (θ : ℂ)) * invLogHankelDet f 2 1 :=
  hf.invLogHankelDet_rotateNormalized_two_one θ

/-- Rotational modulus invariance: `‖H_{2,1}(F_{f_θ⁻¹}/2)‖ = ‖H_{2,1}(F_{f⁻¹}/2)‖`. -/
theorem norm_invLogHankelDet_two_one_rotateNormalized {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (θ : ℝ) :
    ‖invLogHankelDet (Complex.rotateNormalized θ f) 2 1‖ = ‖invLogHankelDet f 2 1‖ :=
  hf.norm_invLogHankelDet_rotateNormalized_two_one θ

/-- The Möbius map `z ↦ z / (1 - z)` belongs to `IsSchlicht`. -/
theorem isSchlicht_z_div_one_sub : IsSchlicht (fun z : ℂ ↦ z / (1 - z)) :=
  (isBiUnivalent_div_one_sub_mul (c := 1) (by norm_num)).isSchlicht.congr fun _ _ ↦ by
    simp only [one_mul]

/-- The map `w ↦ w / (1 + w)` is a local holomorphic inverse at `0` of `z ↦ z / (1 - z)`. -/
theorem isLocalInverseAtZero_z_div_one_sub :
    IsLocalInverseAtZero (fun z : ℂ ↦ z / (1 - z)) (fun w : ℂ ↦ w / (1 + w)) := by
  simpa only [one_mul] using isLocalInverseAtZero_div_one_add_mul (1 : ℂ)

/-- Origin Taylor coefficients of `z ↦ z / (1 - z)`: `0` at `0` and `1` for `n ≥ 1`. -/
theorem taylorCoeffZero_z_div_one_sub (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) n = if n = 0 then 0 else 1 := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 0 else 1
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦ ?_) n
  have hmul : HasSum (fun k : ℕ ↦ z * z ^ k) (z / (1 - z)) := by
    simpa only [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
  have hshift : HasSum (fun k : ℕ ↦ a (k + 1) * z ^ (k + 1)) (z / (1 - z)) := by
    refine hmul.congr_fun fun k ↦ ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_mul, pow_succ]
    ring
  exact (hasSum_nat_add_iff' (f := fun k : ℕ ↦ a k * z ^ k) 1).mp (by simpa [a] using hshift)

/-- Exact value `H_{2,1}(F_{f⁻¹}/2) = 1 / 48` for `f(z) = z / (1 - z)`. -/
theorem invLogHankelDet_two_one_z_div_one_sub :
    invLogHankelDet (fun z : ℂ ↦ z / (1 - z)) 2 1 = 1 / 48 := by
  rw [invLogHankelDet_two_one_eq_taylorCoeffZero_biswas
    isSchlicht_z_div_one_sub.isNormalizedAnalytic]
  simp only [taylorCoeffZero_z_div_one_sub]
  norm_num

/-- **Erratum counterexample for the local-inverse coefficient formula**: for
`f(z) = z / (1 - z)` with local inverse `g(w) = w / (1 + w)` (`A₂ = -1, A₃ = 1, A₄ = -1`),
`invLogHankelDet f 2 1 = 1 / 48`, whereas `(1 / 4) * (A₂ A₄ - A₃² + (1 / 4) A₂⁴) = 1 / 16`. -/
theorem not_invLogHankelDet_two_one_biswas_quarter_localInv :
    ¬ ∀ f g : ℂ → ℂ, IsSchlicht f → IsLocalInverseAtZero f g →
      invLogHankelDet f 2 1 =
        (1 / 4 : ℂ) *
          (taylorCoeffZero g 2 * taylorCoeffZero g 4 - (taylorCoeffZero g 3) ^ 2 +
            (1 / 4 : ℂ) * (taylorCoeffZero g 2) ^ 4) := by
  intro h
  let f : ℂ → ℂ := fun z ↦ z / (1 - z)
  let g : ℂ → ℂ := fun w ↦ w / (1 + w)
  have hfA := isSchlicht_z_div_one_sub.isNormalizedAnalytic
  have hg := isLocalInverseAtZero_z_div_one_sub
  have heq := h f g isSchlicht_z_div_one_sub hg
  have hg2 : taylorCoeffZero g 2 = -1 := by
    rw [hfA.taylorCoeffZero_localInv_two hg, taylorCoeffZero_z_div_one_sub]; norm_num
  have hg3 : taylorCoeffZero g 3 = 1 := by
    rw [hfA.taylorCoeffZero_localInv_three hg, taylorCoeffZero_z_div_one_sub,
      taylorCoeffZero_z_div_one_sub]; norm_num
  have hg4 : taylorCoeffZero g 4 = -1 := by
    rw [hfA.taylorCoeffZero_localInv_four hg, taylorCoeffZero_z_div_one_sub,
      taylorCoeffZero_z_div_one_sub, taylorCoeffZero_z_div_one_sub]; norm_num
  rw [invLogHankelDet_two_one_z_div_one_sub, hg2, hg3, hg4] at heq
  norm_num at heq

end LogarithmicInverseHankel

/-! ### Section 4, Lemma 4.1: Carathéodory parameterization & extremals -/

section CaratheodoryLemmaOne

/-- Third-order Carathéodory coefficient parameterization for `p ∈ IsNormalizedCaratheodory` with
real nonnegative `c₁`. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_two_three_real_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) (hre : 0 ≤ (taylorCoeffZero p 1).re)
    (him : (taylorCoeffZero p 1).im = 0) :
    ∃ p₁ : ℝ, p₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ p₂ ∈ Metric.closedBall (0 : ℂ) 1,
        ∃ p₃ ∈ Metric.closedBall (0 : ℂ) 1,
          taylorCoeffZero p 1 = 2 * (p₁ : ℂ) ∧
          taylorCoeffZero p 2 = 2 * (p₁ : ℂ) ^ 2 + 2 * (1 - (p₁ : ℂ) ^ 2) * p₂ ∧
          taylorCoeffZero p 3 =
            2 * (p₁ : ℂ) ^ 3 + 4 * (1 - (p₁ : ℂ) ^ 2) * (p₁ : ℂ) * p₂ -
              2 * (1 - (p₁ : ℂ) ^ 2) * (p₁ : ℂ) * p₂ ^ 2 +
              2 * (1 - (p₁ : ℂ) ^ 2) * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃ := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hc1, hc2, hc3⟩ := hp.exists_coeff_one_two_three_repr
  rw [← Complex.taylorCoeffZero_one] at hc1
  rw [← taylorCoeffZero_two] at hc2
  rw [← taylorCoeffZero_three] at hc3
  let p₁ : ℝ := t₁.re
  have hp₁_eq : t₁ = (p₁ : ℂ) := by
    apply Complex.ext
    · rfl
    · have him' : (2 * t₁).im = 0 := by rw [← hc1, him]
      have him2 : 2 * t₁.im = 0 := by simpa using him'
      simp only [ofReal_im]
      linarith
  have hp₁_nonneg : 0 ≤ p₁ := by
    have hre' : 0 ≤ (2 * t₁).re := by rw [← hc1]; exact hre
    have hre2 : 0 ≤ 2 * p₁ := by simpa [p₁] using hre'
    linarith
  have hp₁_le : p₁ ≤ 1 := by
    have hn : ‖(p₁ : ℂ)‖ ≤ 1 := by rwa [← hp₁_eq]
    rwa [Complex.norm_real, Real.norm_of_nonneg hp₁_nonneg] at hn
  have hnorm_sq : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 1 - (p₁ : ℂ) ^ 2 := by
    rw [hp₁_eq, Complex.norm_real, Real.norm_of_nonneg hp₁_nonneg]
    push_cast
    ring
  have hconj : starRingEnd ℂ t₁ = (p₁ : ℂ) := by rw [hp₁_eq, conj_ofReal]
  refine ⟨p₁, ⟨hp₁_nonneg, hp₁_le⟩, t₂, mem_closedBall_zero_iff.mpr ht₂,
    t₃, mem_closedBall_zero_iff.mpr ht₃, ?_, ?_, ?_⟩
  · rw [hc1, hp₁_eq]
  · rw [hc2, hnorm_sq, hp₁_eq]
  · rw [hc3, hconj, hnorm_sq, hp₁_eq]

/-- Order-1 extremal uniqueness for Carathéodory functions on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalOne_of_coeff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {p₁ : ℂ} (hp₁ : ‖p₁‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * p₁) :
    Set.EqOn p (caratheodoryExtremalOne p₁) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  exact hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hp₁ hc₁

/-- Order-2 extremal uniqueness for Carathéodory functions on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalTwo_of_coeff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {p₁ p₂ : ℂ} (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * p₁)
    (hc₂ : taylorCoeffZero p 2 = 2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂) :
    Set.EqOn p (caratheodoryExtremalTwo p₁ p₂) (Metric.ball 0 1) := by
  rw [Complex.taylorCoeffZero_one] at hc₁
  rw [taylorCoeffZero_two] at hc₂
  exact hp.eqOn_caratheodoryExtremalTwo_of_coeff hp₁ hp₂ hc₁ hc₂

/-- Third-order rational extremal Carathéodory function parameterized by `p₁, p₂, p₃ : ℂ`. -/
@[expose] noncomputable def caratheodoryExtremalThree (p₁ p₂ p₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ + p₁) * z +
    (starRingEnd ℂ p₁ * p₃ + p₁ * starRingEnd ℂ p₂ * p₃ + p₂) * z ^ 2 +
    p₃ * z ^ 3) /
    (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ - p₁) * z +
      (starRingEnd ℂ p₁ * p₃ - p₁ * starRingEnd ℂ p₂ * p₃ - p₂) * z ^ 2 -
      p₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree p₁ p₂ p₃` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (p₁ p₂ p₃ : ℂ) :
    caratheodoryExtremalThree p₁ p₂ p₃ = fun z ↦
      (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ + p₁) * z +
        (starRingEnd ℂ p₁ * p₃ + p₁ * starRingEnd ℂ p₂ * p₃ + p₂) * z ^ 2 +
        p₃ * z ^ 3) /
        (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ - p₁) * z +
          (starRingEnd ℂ p₁ * p₃ - p₁ * starRingEnd ℂ p₂ * p₃ - p₂) * z ^ 2 -
          p₃ * z ^ 3) := rfl

/-- Pointwise evaluation formula for `caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (p₁ p₂ p₃ z : ℂ) :
    caratheodoryExtremalThree p₁ p₂ p₃ z =
      (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ + p₁) * z +
        (starRingEnd ℂ p₁ * p₃ + p₁ * starRingEnd ℂ p₂ * p₃ + p₂) * z ^ 2 +
        p₃ * z ^ 3) /
        (1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ - p₁) * z +
          (starRingEnd ℂ p₁ * p₃ - p₁ * starRingEnd ℂ p₂ * p₃ - p₂) * z ^ 2 -
          p₃ * z ^ 3) := rfl

/-- Every third-order extremal Carathéodory function evaluates to `1` at `0`. -/
theorem caratheodoryExtremalThree_zero (p₁ p₂ p₃ : ℂ) :
    caratheodoryExtremalThree p₁ p₂ p₃ 0 = 1 := by
  simp

private lemma one_add_conj_mul_ne_zero {a w : ℂ} (h : ‖a‖ * ‖w‖ < 1) :
    1 + starRingEnd ℂ a * w ≠ 0 := by
  have hprod : ‖starRingEnd ℂ a * w‖ < 1 := by rwa [norm_mul, Complex.norm_conj]
  intro h0
  have heq : -(starRingEnd ℂ a * w) = 1 := by linear_combination -h0
  have hn : ‖starRingEnd ℂ a * w‖ = 1 := by simpa [norm_neg] using congrArg norm heq
  linarith

private lemma moebius_shift_spec {a : ℂ} (ha : ‖a‖ < 1) {u : ℂ → ℂ}
    (hu_d : DifferentiableOn ℂ u (ball 0 1)) (hu_m : MapsTo u (ball 0 1) (ball 0 1)) :
    DifferentiableOn ℂ (fun z ↦ (a + u z) / (1 + starRingEnd ℂ a * u z)) (ball 0 1) ∧
      MapsTo (fun z ↦ (a + u z) / (1 + starRingEnd ℂ a * u z)) (ball 0 1) (ball 0 1) := by
  have heq : (fun z ↦ (a + u z) / (1 + starRingEnd ℂ a * u z)) =
      (fun w : ℂ ↦ (w - (-a)) / (1 - starRingEnd ℂ (-a) * w)) ∘ u := by
    ext z
    simp only [Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm a (u z)]
  have hneg : ‖-a‖ < 1 := by simpa using ha
  rw [heq]
  exact ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hu_d hu_m,
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg).comp hu_m⟩

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {p₁ p₂ p₃ z : ℂ}
    (hD₂ : 1 + starRingEnd ℂ p₂ * p₃ * z ≠ 0)
    (hD₁ : 1 + starRingEnd ℂ p₁ * (z * ((p₂ + p₃ * z) / (1 + starRingEnd ℂ p₂ * p₃ * z))) ≠ 0) :
    let g := z * ((p₂ + p₃ * z) / (1 + starRingEnd ℂ p₂ * p₃ * z))
    let ψ := (p₁ + g) / (1 + starRingEnd ℂ p₁ * g)
    let ω := z * ψ
    (1 + ω) / (1 - ω) = caratheodoryExtremalThree p₁ p₂ p₃ z := by
  intro g ψ ω
  let d₂ : ℂ := 1 + starRingEnd ℂ p₂ * p₃ * z
  let A : ℂ := p₁ * d₂ + z * (p₂ + p₃ * z)
  let B : ℂ := d₂ + starRingEnd ℂ p₁ * (z * (p₂ + p₃ * z))
  have hg_mul : g * d₂ = z * (p₂ + p₃ * z) := by
    dsimp only [g, d₂]; rw [mul_assoc, div_mul_cancel₀ _ hD₂]
  have hB_eq : (1 + starRingEnd ℂ p₁ * g) * d₂ = B := by
    dsimp only [B]; linear_combination starRingEnd ℂ p₁ * hg_mul
  have hA_eq : (p₁ + g) * d₂ = A := by dsimp only [A]; linear_combination hg_mul
  have hB_ne : B ≠ 0 := by rw [← hB_eq]; exact mul_ne_zero hD₁ hD₂
  have hω_eq : ω = z * A / B := by
    dsimp only [ω, ψ]
    rw [← mul_div_mul_right (p₁ + g) (1 + starRingEnd ℂ p₁ * g) hD₂,
      hA_eq, hB_eq, mul_div_assoc']
  have h1ω_plus : 1 + ω = (B + z * A) / B := by
    rw [hω_eq, eq_div_iff hB_ne]; field_simp [hB_ne]
  have h1ω_minus : 1 - ω = (B - z * A) / B := by
    rw [hω_eq, eq_div_iff hB_ne]; field_simp [hB_ne]
  have hnum : B + z * A =
      1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ + p₁) * z +
        (starRingEnd ℂ p₁ * p₃ + p₁ * starRingEnd ℂ p₂ * p₃ + p₂) * z ^ 2 + p₃ * z ^ 3 := by
    dsimp only [A, B, d₂]; ring
  have hden : B - z * A =
      1 + (starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ - p₁) * z +
        (starRingEnd ℂ p₁ * p₃ - p₁ * starRingEnd ℂ p₂ * p₃ - p₂) * z ^ 2 - p₃ * z ^ 3 := by
    dsimp only [A, B, d₂]; ring
  rw [h1ω_plus, h1ω_minus, div_div_div_cancel_right₀ hB_ne, hnum, hden,
    caratheodoryExtremalThree_apply]

/-- For every `p₁, p₂, p₃ : ℂ` with `‖p₁‖ < 1`, `‖p₂‖ < 1`, and `‖p₃‖ ≤ 1`,
`caratheodoryExtremalThree p₁ p₂ p₃` belongs to `IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {p₁ p₂ p₃ : ℂ}
    (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) (hp₃ : ‖p₃‖ ≤ 1) :
    IsNormalizedCaratheodory (caratheodoryExtremalThree p₁ p₂ p₃) := by
  have hlin_maps : MapsTo (fun z : ℂ ↦ p₃ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖p₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hp₃ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hφ := moebius_shift_spec hp₂ ((differentiableOn_const p₃).fun_mul differentiableOn_id)
    hlin_maps
  let φ : ℂ → ℂ := fun z ↦ (p₂ + p₃ * z) / (1 + starRingEnd ℂ p₂ * p₃ * z)
  have hφ' : DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1) := by
    simpa only [φ, mul_assoc, id_eq] using hφ
  let g : ℂ → ℂ := fun z ↦ z * φ z
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp only [g]; rw [norm_mul]
    have hlt := mem_ball_zero_iff.mp (hφ'.2 hz)
    have hz1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z, norm_nonneg (φ z)]
  obtain ⟨hψ_diff, hψ_maps⟩ :=
    moebius_shift_spec hp₁ (differentiableOn_id.fun_mul hφ'.1) hg_maps
  let ψ : ℂ → ℂ := fun z ↦ (p₁ + g z) / (1 + starRingEnd ℂ p₁ * g z)
  let ω : ℂ → ℂ := fun z ↦ z * ψ z
  refine isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, differentiableOn_id.fun_mul hψ_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [norm_mul]
    have hlt := mem_ball_zero_iff.mp (hψ_maps hz)
    calc ‖z‖ * ‖ψ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  · have hz1 := mem_ball_zero_iff.mp hz
    have hD₂ : 1 + starRingEnd ℂ p₂ * p₃ * z ≠ 0 := by
      rw [mul_assoc]; refine one_add_conj_mul_ne_zero ?_
      rw [norm_mul]
      have h23 : ‖p₂‖ * ‖p₃‖ < 1 := by nlinarith [norm_nonneg p₂, norm_nonneg p₃]
      nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg p₂) (norm_nonneg p₃)]
    have hg1 := mem_ball_zero_iff.mp (hg_maps hz)
    have hD₁ : 1 + starRingEnd ℂ p₁ * g z ≠ 0 :=
      one_add_conj_mul_ne_zero (by nlinarith [norm_nonneg p₁, norm_nonneg (g z)])
    exact (one_add_div_one_sub_eq_caratheodoryExtremalThree hD₂ hD₁).symm

private lemma hasDerivAt_iteratedDeriv_two {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f z) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f z) z := by
  have hfn : iteratedDeriv 2 f = deriv (deriv f) := by
    ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hfn, iteratedDeriv_succ, hfn]
  exact (((hf.deriv hU).deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_quad (c₀ c₁ c₂ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w + c₂ * w ^ 2) (c₁ + 2 * c₂ * z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  have h2 : HasDerivAt (fun w : ℂ ↦ c₂ * w ^ 2) (2 * c₂ * z) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 z).const_mul c₂
  exact h1.add h2

private lemma hasDerivAt_cubic (c₀ c₁ c₂ c₃ z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w + c₂ * w ^ 2 + c₃ * w ^ 3)
      (c₁ + 2 * c₂ * z + 3 * c₃ * z ^ 2) z := by
  have h3 : HasDerivAt (fun w : ℂ ↦ c₃ * w ^ 3) (3 * c₃ * z ^ 2) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 3 z).const_mul c₃
  exact (hasDerivAt_quad c₀ c₁ c₂ z).add h3

private lemma deriv_one_two_three_caratheodoryExtremalThree (p₁ p₂ p₃ : ℂ) :
    deriv (caratheodoryExtremalThree p₁ p₂ p₃) 0 = 2 * p₁ ∧
      iteratedDeriv 2 (caratheodoryExtremalThree p₁ p₂ p₃) 0 / 2 =
        2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂ ∧
      iteratedDeriv 3 (caratheodoryExtremalThree p₁ p₂ p₃) 0 / 6 =
        2 * p₁ ^ 3 + 4 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₁ * p₂ -
          2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * p₂ ^ 2 +
          2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃ := by
  let a₁ := starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ + p₁
  let a₂ := starRingEnd ℂ p₁ * p₃ + p₁ * starRingEnd ℂ p₂ * p₃ + p₂
  let b₁ := starRingEnd ℂ p₂ * p₃ + starRingEnd ℂ p₁ * p₂ - p₁
  let b₂ := starRingEnd ℂ p₁ * p₃ - p₁ * starRingEnd ℂ p₂ * p₃ - p₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + p₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-p₃) * z ^ 3
  let f : ℂ → ℂ := caratheodoryExtremalThree p₁ p₂ p₃
  let U : Set ℂ := {z : ℂ | D z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_cubic 1 b₁ b₂ (-p₃) z).continuousAt)
  have h0U : (0 : ℂ) ∈ U := by simp [U, D]
  have hf_eq : f = fun z ↦ N z / D z := by
    ext z; simp [f, N, D, a₁, a₂, b₁, b₂, sub_eq_add_neg, neg_mul]
  have hf_diff : DifferentiableOn ℂ f U := by
    rw [hf_eq]
    exact DifferentiableOn.div
      (fun z _ ↦ (hasDerivAt_cubic 1 a₁ a₂ p₃ z).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hasDerivAt_cubic 1 b₁ b₂ (-p₃) z).differentiableAt.differentiableWithinAt)
      fun _ hz ↦ hz
  have hprod_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [hf_eq, div_mul_cancel₀ _ hz]
  have hderiv1_ev :
      (fun z ↦ deriv f z * D z + f z * (b₁ + 2 * b₂ * z + 3 * (-p₃) * z ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ a₁ + 2 * a₂ * z + 3 * p₃ * z ^ 2 := by
    filter_upwards [hU_open.mem_nhds h0U, hprod_ev.eventuallyEq_nhds] with z hz heq
    have hfd := (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    exact (hfd.fun_mul (hasDerivAt_cubic 1 b₁ b₂ (-p₃) z)).deriv.symm.trans
      (heq.deriv_eq.trans (hasDerivAt_cubic 1 a₁ a₂ p₃ z).deriv)
  have hderiv2_ev :
      (fun z ↦ iteratedDeriv 2 f z * D z +
        2 * deriv f z * (b₁ + 2 * b₂ * z + 3 * (-p₃) * z ^ 2) +
        f z * (2 * b₂ + 2 * (3 * (-p₃)) * z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * a₂ + 2 * (3 * p₃) * z := by
    filter_upwards [hU_open.mem_nhds h0U, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hf1 := (hf_diff.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt
    have hf2 := hasDerivAt_iteratedDeriv_two hU_open hf_diff hz
    have hL := (hf2.fun_mul (hasDerivAt_cubic 1 b₁ b₂ (-p₃) z)).fun_add
      (hf1.fun_mul (hasDerivAt_quad b₁ (2 * b₂) (3 * (-p₃)) z))
    linear_combination hL.deriv.symm.trans
      (heq.deriv_eq.trans (hasDerivAt_quad a₁ (2 * a₂) (3 * p₃) z).deriv)
  have hf0 : f 0 = 1 := caratheodoryExtremalThree_zero p₁ p₂ p₃
  have hD0 : D 0 = 1 := by simp [D]
  have hc1 : deriv f 0 = 2 * p₁ := by
    have h0 := hderiv1_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, add_zero, zero_pow two_ne_zero] at h0
    dsimp only [a₁, b₁] at h0; linear_combination h0
  have hconj₁ : p₁ * starRingEnd ℂ p₁ = ((‖p₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast₁ : ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖p₁‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : iteratedDeriv 2 f 0 / 2 = 2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂ := by
    have h0 := hderiv2_ev.self_of_nhds
    simp only [hf0, hD0, mul_one, one_mul, mul_zero, add_zero, zero_pow two_ne_zero, hc1] at h0
    rw [hcast₁, ← hconj₁]; dsimp only [a₂, b₁, b₂] at h0; linear_combination h0 / 2
  refine ⟨hc1, hc2, ?_⟩
  have hD''_0 : HasDerivAt (fun w ↦ 2 * b₂ + 2 * (3 * (-p₃)) * w) (-(6 * p₃)) 0 := by
    simpa [mul_assoc] using
      (((hasDerivAt_id (0 : ℂ)).const_mul (2 * (3 * (-p₃)))).const_add (2 * b₂)).congr_deriv
        (by ring)
  have hN''_0 : HasDerivAt (fun w ↦ 2 * a₂ + 2 * (3 * p₃) * w) (6 * p₃) 0 := by
    simpa [mul_assoc] using
      (((hasDerivAt_id (0 : ℂ)).const_mul (2 * (3 * p₃))).const_add (2 * a₂)).congr_deriv
        (by ring)
  have hL0 := (((hasDerivAt_iteratedDeriv_three hU_open hf_diff h0U).fun_mul
    (hasDerivAt_cubic 1 b₁ b₂ (-p₃) 0)).fun_add
    (((hasDerivAt_iteratedDeriv_two hU_open hf_diff h0U).const_mul 2).fun_mul
      (hasDerivAt_quad b₁ (2 * b₂) (3 * (-p₃)) 0))).fun_add
    ((hf_diff.differentiableAt (hU_open.mem_nhds h0U)).hasDerivAt.fun_mul hD''_0)
  have hEq := hL0.deriv.symm.trans (hderiv2_ev.deriv_eq.trans hN''_0.deriv)
  have h2f : iteratedDeriv 2 f 0 =
      2 * (2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂) := by linear_combination 2 * hc2
  simp only [hf0, one_mul, mul_zero, add_zero, zero_pow two_ne_zero, hc1, h2f] at hEq
  have hconj₂ : p₂ * starRingEnd ℂ p₂ = ((‖p₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, conj_mul', ofReal_pow]
  have hcast₂ : ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) = 1 - ((‖p₂‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast₁, ← hconj₁] at hEq ⊢; rw [hcast₂, ← hconj₂]
  dsimp only [b₁, b₂] at hEq; linear_combination hEq / 6

/-- First Taylor coefficient at `0` of `caratheodoryExtremalThree p₁ p₂ p₃` equals `2 * p₁`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_one (p₁ p₂ p₃ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalThree p₁ p₂ p₃) 1 = 2 * p₁ := by
  rw [Complex.taylorCoeffZero_one, (deriv_one_two_three_caratheodoryExtremalThree p₁ p₂ p₃).1]

/-- Second Taylor coefficient at `0` of `caratheodoryExtremalThree p₁ p₂ p₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_two (p₁ p₂ p₃ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalThree p₁ p₂ p₃) 2 =
      2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂ := by
  rw [taylorCoeffZero_two, (deriv_one_two_three_caratheodoryExtremalThree p₁ p₂ p₃).2.1]

/-- Third Taylor coefficient at `0` of `caratheodoryExtremalThree p₁ p₂ p₃`. -/
theorem taylorCoeffZero_caratheodoryExtremalThree_three (p₁ p₂ p₃ : ℂ) :
    taylorCoeffZero (caratheodoryExtremalThree p₁ p₂ p₃) 3 =
      2 * p₁ ^ 3 + 4 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₁ * p₂ -
        2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * p₂ ^ 2 +
        2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃ := by
  rw [taylorCoeffZero_three, (deriv_one_two_three_caratheodoryExtremalThree p₁ p₂ p₃).2.2]

private lemma cayleySchwarzMap_deriv_one_two_three {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    let ω := cayleySchwarzMap p
    IsSchwarzMap ω ∧ deriv p 0 = 2 * deriv ω 0 ∧
      iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
          (deriv ω 0) ^ 3) := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff,
      fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  have hp_diff := (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
  have hp0 : p 0 = 1 := (isNormalizedCaratheodory_iff.mp hp).2
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    rw [hp_eq z hz, div_mul_cancel₀ _
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero]
  have hderiv1 : (fun z ↦ deriv p z * (1 - ω z) - p z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hrel.eventuallyEq_nhds] with z hz heq
    have hpd := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωd := (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    linear_combination (hpd.fun_mul (hωd.const_sub 1)).deriv.symm.trans
      (heq.deriv_eq.trans (hωd.const_add 1).deriv)
  have hderiv2 :
      (fun z ↦ iteratedDeriv 2 p z * (1 - ω z) - 2 * deriv p z * deriv ω z -
        p z * iteratedDeriv 2 ω z) =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 ω := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1.eventuallyEq_nhds] with z hz heq
    have hL := ((hasDerivAt_iteratedDeriv_two isOpen_ball hp_diff hz).fun_mul
      ((hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_sub
        1)).fun_sub
      ((hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_mul
        (hasDerivAt_iteratedDeriv_two isOpen_ball hω.differentiableOn hz))
    linear_combination hL.deriv.symm.trans
      (heq.deriv_eq.trans
        (hasDerivAt_iteratedDeriv_two isOpen_ball hω.differentiableOn hz).deriv)
  have hc1 : deriv p 0 = 2 * deriv ω 0 := by
    have h0 := hderiv1.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at h0; linear_combination h0
  have hc2 : iteratedDeriv 2 p 0 / 2 = 2 * (deriv ω 0) ^ 2 + 2 * (iteratedDeriv 2 ω 0 / 2) := by
    have h0 := hderiv2.self_of_nhds
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul, hc1] at h0
    linear_combination h0 / 2
  have hc3 : iteratedDeriv 3 p 0 / 6 =
      2 * (iteratedDeriv 3 ω 0 / 6 + 2 * deriv ω 0 * (iteratedDeriv 2 ω 0 / 2) +
        (deriv ω 0) ^ 3) := by
    have hL0 := (((hasDerivAt_iteratedDeriv_three isOpen_ball hp_diff h0_mem).fun_mul
      ((hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.const_sub
        1)).fun_sub
      (((hasDerivAt_iteratedDeriv_two isOpen_ball hp_diff h0_mem).const_mul 2).fun_mul
        (hasDerivAt_iteratedDeriv_two isOpen_ball hω.differentiableOn h0_mem))).fun_sub
      ((hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.fun_mul
        (hasDerivAt_iteratedDeriv_three isOpen_ball hω.differentiableOn h0_mem))
    have hEq := hL0.deriv.symm.trans (hderiv2.deriv_eq.trans
      (hasDerivAt_iteratedDeriv_three isOpen_ball hω.differentiableOn h0_mem).deriv)
    simp only [hp0, hω.map_zero, sub_zero, mul_one, one_mul] at hEq
    linear_combination hEq / 6 + deriv ω 0 * hc2 + (iteratedDeriv 2 ω 0 / 2) * hc1
  exact ⟨hω, hc1, hc2, hc3⟩

private lemma isSchwarzMap_dslope_one_two_three {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ (dslope ω 0) (ball 0 1) ∧ dslope ω 0 0 = deriv ω 0 ∧
      (∀ z : ℂ, ω z = z * dslope ω 0 z) ∧
      iteratedDeriv 2 ω 0 / 2 = deriv (dslope ω 0) 0 ∧
      iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 (dslope ω 0) 0 / 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hω.differentiableOn
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h; exact h.symm
  have hderiv1_ev : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hψz := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [show ω = fun w ↦ w * ψ w from funext hω_eq]
      exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hderiv2_ev : iteratedDeriv 2 ω =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * deriv ψ z + z * iteratedDeriv 2 ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hderiv1_ev.eventuallyEq_nhds] with z hz heq
    have hR := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_add
      ((hasDerivAt_id' z).fun_mul (hasDerivAt_iteratedDeriv_two isOpen_ball hψ_diff hz))
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hR.deriv]; ring
  have h2_eq : iteratedDeriv 2 ω 0 / 2 = deriv ψ 0 := by
    linear_combination hderiv2_ev.self_of_nhds / 2
  have h3_eq : iteratedDeriv 3 ω 0 / 6 = iteratedDeriv 2 ψ 0 / 2 := by
    have hR0 := ((hasDerivAt_iteratedDeriv_two isOpen_ball hψ_diff h0_mem).const_mul 2).fun_add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul
        (hasDerivAt_iteratedDeriv_three isOpen_ball hψ_diff h0_mem))
    rw [iteratedDeriv_succ, hderiv2_ev.deriv_eq, hR0.deriv]; ring
  exact ⟨hψ_diff, dslope_same ω 0, hω_eq, h2_eq, h3_eq⟩

private lemma isSchwarzMap_moebius_dslope_one_two {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (ht₁ : ‖deriv ω 0‖ < 1) :
    let t₁ := deriv ω 0
    let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - t₁) / (1 - starRingEnd ℂ t₁ * dslope ω 0 z)
    MapsTo (dslope ω 0) (ball 0 1) (ball 0 1) ∧ IsSchwarzMap g ∧
      iteratedDeriv 2 ω 0 / 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 ∧
      iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t₁ * (deriv g 0) ^ 2 := by
  intro t₁ g
  obtain ⟨hψ_diff, hψ0, _, hω2, hω3⟩ := isSchwarzMap_dslope_one_two_three hω
  let ψ : ℂ → ℂ := dslope ω 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hconst := eq_const_of_exists_max hψ_diff hz fun w hw ↦ by
      change ‖ψ w‖ ≤ ‖ψ z‖
      rw [hmax]
      exact hω.norm_dslope_le_one hw
    have h0 : ‖ψ 0‖ = 1 := by
      have hc0 : dslope ω 0 0 = dslope ω 0 z := hconst h0_mem
      change ψ 0 = ψ z at hc0
      rw [hc0, hmax]
    rw [show ψ 0 = deriv ω 0 from hψ0] at h0; linarith
  have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁).comp hψ_maps, by
        dsimp only [g, t₁]; rw [dslope_same]; simp⟩
  let c : ℂ := starRingEnd ℂ t₁
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t₁ + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have hψz_lt := mem_ball_zero_iff.mp (hψ_maps hz)
    have hden_ne : 1 - c * ψ z ≠ 0 := by
      simpa only [map_neg, neg_mul, sub_eq_add_neg] using
        one_add_conj_mul_ne_zero (a := -t₁) (w := ψ z)
          (by rw [norm_neg]; nlinarith [norm_nonneg (deriv ω 0), norm_nonneg (ψ z)])
    linear_combination -(div_mul_cancel₀ (ψ z - t₁) hden_ne)
  have hderiv1_ev :
      (fun z ↦ deriv ψ z * (1 + c * g z) + c * ψ z * deriv g z) =ᶠ[𝓝 (0 : ℂ)] deriv g := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem, hbilin.eventuallyEq_nhds] with z hz heq
    have hψd := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hgd := (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    linear_combination (hψd.fun_mul ((hgd.const_mul c).const_add 1)).deriv.symm.trans
      (heq.deriv_eq.trans (hgd.const_add t₁).deriv)
  have h1t₁_eq : 1 - c * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
  have hdψ0 : deriv ψ 0 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
    have h0 := hderiv1_ev.self_of_nhds
    simp only [hg.map_zero, mul_zero, add_zero, mul_one, show ψ 0 = t₁ from hψ0] at h0
    rw [← h1t₁_eq]; linear_combination h0
  have hd2ψ0 : iteratedDeriv 2 ψ 0 / 2 =
      ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * c * (deriv g 0) ^ 2 := by
    have hL := ((hasDerivAt_iteratedDeriv_two isOpen_ball hψ_diff h0_mem).fun_mul
      (((hg.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.const_mul c).const_add 1)).fun_add
      (((hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt.const_mul c).fun_mul
        (hasDerivAt_iteratedDeriv_two isOpen_ball hg.differentiableOn h0_mem))
    have hEq := hL.deriv.symm.trans (hderiv1_ev.deriv_eq.trans
      (hasDerivAt_iteratedDeriv_two isOpen_ball hg.differentiableOn h0_mem).deriv)
    simp only [hg.map_zero, mul_zero, add_zero, mul_one] at hEq
    change iteratedDeriv 2 ψ 0 + deriv ψ 0 * (c * deriv g 0) +
        (c * deriv ψ 0 * deriv g 0 + c * ψ 0 * iteratedDeriv 2 g 0) =
      iteratedDeriv 2 g 0 at hEq
    rw [show ψ 0 = t₁ from hψ0, hdψ0] at hEq
    rw [← h1t₁_eq] at hEq ⊢
    linear_combination hEq / 2
  exact ⟨hψ_maps, hg, hω2.trans hdψ0, hω3.trans hd2ψ0⟩

/-- Order-3 extremal uniqueness for Carathéodory functions: if `p ∈ IsNormalizedCaratheodory`
has `taylorCoeffZero p {1,2,3}` matching `(p₁, p₂, p₃)` with `‖p₁‖ < 1`, `‖p₂‖ < 1`, and
`‖p₃‖ = 1`, then `p` agrees with `caratheodoryExtremalThree p₁ p₂ p₃` on `Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.eqOn_caratheodoryExtremalThree_of_coeff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {p₁ p₂ p₃ : ℂ}
    (hp₁ : ‖p₁‖ < 1) (hp₂ : ‖p₂‖ < 1) (hp₃ : ‖p₃‖ = 1)
    (hc₁ : taylorCoeffZero p 1 = 2 * p₁)
    (hc₂ : taylorCoeffZero p 2 = 2 * p₁ ^ 2 + 2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂)
    (hc₃ : taylorCoeffZero p 3 =
      2 * p₁ ^ 3 + 4 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₁ * p₂ -
        2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * p₂ ^ 2 +
        2 * ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃) :
    Set.EqOn p (caratheodoryExtremalThree p₁ p₂ p₃) (Metric.ball 0 1) := by
  obtain ⟨hω, hpc1, hpc2, hpc3⟩ := cayleySchwarzMap_deriv_one_two_three hp
  set ω : ℂ → ℂ := cayleySchwarzMap p
  rw [Complex.taylorCoeffZero_one] at hc₁
  rw [taylorCoeffZero_two] at hc₂
  rw [taylorCoeffZero_three] at hc₃
  have hdω : deriv ω 0 = p₁ := by linear_combination -(hc₁.symm.trans hpc1) / 2
  have h1p₁_ne : ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by nlinarith [norm_nonneg p₁])
  have hω2 : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₂ := by
    have h := hc₂.symm.trans hpc2; rw [hdω] at h; linear_combination -h / 2
  have hω3 : iteratedDeriv 3 ω 0 / 6 =
      -((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * p₂ ^ 2 +
        ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃ := by
    have h := hc₃.symm.trans hpc3; rw [hdω, hω2] at h; linear_combination -h / 2
  obtain ⟨hψ_maps, hg, hg2, hg3⟩ := isSchwarzMap_moebius_dslope_one_two hω (by rwa [hdω])
  let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - p₁) / (1 - starRingEnd ℂ p₁ * dslope ω 0 z)
  have hg' : IsSchwarzMap g := by
    change IsSchwarzMap (fun z ↦ (dslope ω 0 z - p₁) / (1 - starRingEnd ℂ p₁ * dslope ω 0 z))
    rwa [← hdω]
  have hdg : deriv g 0 = p₂ := by
    have hg2' : iteratedDeriv 2 ω 0 / 2 = ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * deriv g 0 := by
      simpa only [hdω] using hg2
    rw [hω2] at hg2'; exact mul_left_cancel₀ h1p₁_ne hg2'.symm
  have hd2g : iteratedDeriv 2 g 0 / 2 = ((1 - ‖p₂‖ ^ 2 : ℝ) : ℂ) * p₃ := by
    have hg3' : iteratedDeriv 3 ω 0 / 6 =
        ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * (iteratedDeriv 2 g 0 / 2) -
          ((1 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * (deriv g 0) ^ 2 := by
      simpa only [hdω] using hg3
    rw [hω3, hdg] at hg3'
    exact mul_left_cancel₀ h1p₁_ne (by linear_combination -hg3')
  let Q : ℂ → ℂ := fun z ↦ (1 + g z) / (1 - g z)
  have hQ : IsNormalizedCaratheodory Q :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr ⟨g, hg'.differentiableOn, hg'.map_zero,
      fun z hz ↦ hg'.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hQ_cayley : Set.EqOn (cayleySchwarzMap Q) g (ball 0 1) := fun z hz ↦ by
    have h1g := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hg'.mapsTo hz))).ne_zero
    have hQ1 : Q z + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0
      simp only [add_re, one_re, zero_re] at hre; linarith [hQ.re_pos hz]
    rw [cayleySchwarzMap_apply]; dsimp only [Q] at hQ1 ⊢; field_simp [h1g, hQ1]; ring
  have hQ_ev := hQ_cayley.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  obtain ⟨_, hQc1, hQc2, _⟩ := cayleySchwarzMap_deriv_one_two_three hQ
  rw [hQ_ev.deriv_eq, hdg] at hQc1 hQc2
  rw [hQ_ev.iteratedDeriv_eq 2, hd2g, ← mul_assoc] at hQc2
  have hQ_eq := hQ.eqOn_caratheodoryExtremalTwo_of_coeff hp₂ hp₃ hQc1 hQc2
  have hω_dslope := (isSchwarzMap_dslope_one_two_three hω).2.2.1
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  intro z hz
  have hz1 := mem_ball_zero_iff.mp hz
  have hD₂ : 1 + starRingEnd ℂ p₂ * p₃ * z ≠ 0 := by
    rw [mul_assoc]; refine one_add_conj_mul_ne_zero ?_
    rw [norm_mul, hp₃, one_mul]; nlinarith [norm_nonneg p₂, norm_nonneg z]
  have hφ_maps : MapsTo (fun w ↦ (p₂ + p₃ * w) / (1 + starRingEnd ℂ p₂ * p₃ * w))
      (ball 0 1) (ball 0 1) := by
    have h := (moebius_shift_spec hp₂ ((differentiableOn_const p₃).fun_mul differentiableOn_id)
      fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, hp₃, one_mul]
        exact mem_ball_zero_iff.mp hw).2
    simpa only [mul_assoc, id_eq] using h
  let h : ℂ → ℂ := fun w ↦ w * ((p₂ + p₃ * w) / (1 + starRingEnd ℂ p₂ * p₃ * w))
  have hh_lt : ‖h z‖ < 1 := by
    have hlt := mem_ball_zero_iff.mp (hφ_maps hz)
    dsimp only [h]; rw [norm_mul]; nlinarith [norm_nonneg z]
  have h1h := (isUnit_one_sub_of_norm_lt_one hh_lt).ne_zero
  have h1g := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hg'.mapsTo hz))).ne_zero
  have hExt₂ : caratheodoryExtremalTwo p₂ p₃ z = (1 + h z) / (1 - h z) := by
    rw [caratheodoryExtremalTwo_apply]; dsimp only [h]; field_simp [hD₂, h1h]; ring
  have hgz_eq : g z = h z := by
    have hqeq : (1 + g z) / (1 - g z) = (1 + h z) / (1 - h z) := (hQ_eq hz).trans hExt₂
    rw [div_eq_div_iff h1g h1h] at hqeq; linear_combination hqeq / 2
  have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hp₁ (hψ_maps hz)
  have hψ_z : dslope ω 0 z = (p₁ + h z) / (1 + starRingEnd ℂ p₁ * h z) := by
    have hgz : (dslope ω 0 z - p₁) / (1 - starRingEnd ℂ p₁ * dslope ω 0 z) = h z := hgz_eq
    dsimp only at hinv; rw [hgz] at hinv
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (h z) p₁] using hinv.symm
  have hD₁ : 1 + starRingEnd ℂ p₁ * h z ≠ 0 :=
    one_add_conj_mul_ne_zero (by nlinarith [norm_nonneg p₁, norm_nonneg (h z)])
  have hω_z : ω z = z * ((p₁ + h z) / (1 + starRingEnd ℂ p₁ * h z)) := by rw [hω_dslope z, hψ_z]
  rw [hp_rep z hz, show cayleySchwarzMap p z = ω z from rfl, hω_z]
  exact one_add_div_one_sub_eq_caratheodoryExtremalThree hD₂ hD₁

end CaratheodoryLemmaOne

/-! ### Section 4, Lemma 4.2: Choi–Kim–Sugawa maximum & `R` erratum -/

section ChoiKimSugawaLemmaTwo

/-- Choi–Kim–Sugawa maximum characterization: `choiKimSugawaY A B C` is the maximum of
`‖A + B z + C z²‖ + 1 - ‖z‖²` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem choiKimSugawa_max_closedBall (A B C : ℝ) :
    IsGreatest
      ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1)
      (choiKimSugawaY A B C) :=
  Complex.isGreatest_norm_quad_closedBall A B C

/-- Quadratic upper bound on `Metric.closedBall (0 : ℂ) 1`. -/
theorem norm_quad_closedBall_le_choiKimSugawaY (A B C : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C :=
  Complex.norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz

/-- Closed-form evaluation of `choiKimSugawaY A B C` when `0 ≤ A * C`. -/
theorem choiKimSugawaY_nonneg_case {A B C : ℝ} (hAC : 0 ≤ A * C) :
    choiKimSugawaY A B C =
      if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
      else 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  split_ifs with hB
  · exact Complex.choiKimSugawaY_of_mul_nonneg_of_ge hAC hB
  · exact Complex.choiKimSugawaY_of_mul_nonneg_of_lt hAC (not_le.mp hB)

/-- Closed-form evaluation of `choiKimSugawaY A B C` when `A * C < 0`. -/
theorem choiKimSugawaY_neg_case {A B C : ℝ} (hAC : A * C < 0) :
    choiKimSugawaY A B C =
      if -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
        1 - |A| + B ^ 2 / (4 * (1 - |C|))
      else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) then
        1 + |A| + B ^ 2 / (4 * (1 + |C|))
      else choiKimSugawaR A B C := by
  split_ifs with h₁ h₂
  · exact Complex.choiKimSugawaY_of_mul_neg_of_first hAC h₁.1 h₁.2
  · exact Complex.choiKimSugawaY_of_mul_neg_of_second hAC h₂
  · exact Complex.choiKimSugawaY_of_mul_neg_of_otherwise hAC h₁ (not_lt.mp h₂)

/-- First branch of `choiKimSugawaR`: `|A| + |B| - |C|` when
`|C| * (|B| + 4 * |A|) ≤ |A * B|`. -/
theorem choiKimSugawaR_first_branch {A B C : ℝ} (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choiKimSugawaR A B C = |A| + |B| - |C| :=
  Complex.choiKimSugawaR_of_le_first h

/-- Second branch of `choiKimSugawaR` when `A * C < 0` and `|A * B| ≤ |C| * (|B| - 4 * |A|)`. -/
theorem choiKimSugawaR_second_branch {A B C : ℝ} (hAC : A * C < 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choiKimSugawaR A B C = -|A| + |B| + |C| :=
  Complex.choiKimSugawaR_of_le_second hAC h

/-- Interior unit-circle branch of `choiKimSugawaR`. -/
theorem choiKimSugawaR_otherwise_branch {A B C : ℝ}
    (h₁ : |A * B| < |C| * (|B| + 4 * |A|))
    (h₂ : |C| * (|B| - 4 * |A|) < |A * B|) :
    choiKimSugawaR A B C = (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) :=
  Complex.choiKimSugawaR_of_otherwise h₁ h₂

/-- Evaluation `choiKimSugawaR 2 10 (-1) = 11` (`18 ≤ 20`). -/
theorem choiKimSugawaR_two_ten_neg_one : choiKimSugawaR 2 10 (-1) = 11 := by
  rw [choiKimSugawaR_def]; norm_num

/-- Evaluation `choiKimSugawaY 2 10 (-1) = 11`. -/
theorem choiKimSugawaY_two_ten_neg_one : choiKimSugawaY 2 10 (-1) = 11 := by
  rw [choiKimSugawaY_def, choiKimSugawaR_def]; norm_num

/-- Exact closed-disc maximum `max_{‖z‖ ≤ 1} (‖2 + 10 z - z²‖ + 1 - ‖z‖²) = 11`. -/
theorem isGreatest_norm_quad_closedBall_two_ten_neg_one :
    IsGreatest
      ((fun z : ℂ ↦ ‖(2 : ℂ) + (10 : ℂ) * z + (-1 : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        Metric.closedBall (0 : ℂ) 1)
      11 := by
  have h := choiKimSugawa_max_closedBall 2 10 (-1)
  rw [choiKimSugawaY_two_ten_neg_one] at h
  simpa using h

/-- **Erratum counterexample for the first branch of `choiKimSugawaR`**: at `(2, 10, -1)`,
`A * C = -2 < 0` and `|C| * (|B| + 4 * |A|) = 18 ≤ 20 = |A * B|`, so the true maximum is
`|A| + |B| - |C| = 11`, refuting the misprinted first branch `|A| + |B| + |C| = 13`. -/
theorem not_choiKimSugawaR_biswas_first_branch :
    ¬ ∀ A B C : ℝ, A * C < 0 →
      ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) →
      min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2 →
      |C| * (|B| + 4 * |A|) ≤ |A * B| →
      IsGreatest
        ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
          Metric.closedBall (0 : ℂ) 1)
        (|A| + |B| + |C|) := by
  intro h
  have hmax := h 2 10 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heq : (11 : ℝ) = |(2 : ℝ)| + |(10 : ℝ)| + |(-1 : ℝ)| :=
    isGreatest_norm_quad_closedBall_two_ten_neg_one.unique (by simpa using hmax)
  norm_num at heq

end ChoiKimSugawaLemmaTwo

end Papers.arxiv_2505_19160
