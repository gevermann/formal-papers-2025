module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.MaxwellianBGK
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2510_04197.Model

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibrium and Conserved Moments of the Double-Distribution Model

Formalization of Appendix A (`Relevant equilibrium and conserved moments`, `_main.tex:1548-1678`)
of Strässle, Hosseini, and Karlin: conserved moments, higher-order tensor moments of `fEq` up to
order 4, contracted moments, energy-flux moments under splits `I` and `II`, explicit split `II`
moments of `gEq`, and the moment-generating differential operator `genMomentOp`.

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`, Appendix A, lines 1548--1678):
  - `\label{eq:Relevantmoments_E}` (`_main.tex:1551-1576`): conserved moments (`integral_fEq`,
    `integral_coord_mul_fEq`, `integral_energyIntegrand_eq`, `hasConservedMoments_of_moments`).
  - `\label{eq:f-equilibria-moments-MB}` (`_main.tex:1579-1595`): order 2--4 tensor moments
    (`cyc3`, `cyc6`, `cyc3Delta`).
  - `\label{eq:Relevantmoments_q}`, `\label{eq:Relevantmoments_R}` (`_main.tex:1599-1625`):
    first and second energy-flux moments of `(fEq, gEq)` under splits `I` and `II`.
  - Contracted moments of `fEq` (`_main.tex:1628-1641`), explicit split `II` moments of `gEq`
    (`_main.tex:1644-1671`), and `\mathcal{O}_\alpha` (`_main.tex:1673-1676`).

## Source notes

- At `_main.tex:1589`, the fourth-order moment integrand
  prints a silent typo `v_{i\delta}` for `v_\delta` (formalized with `v δ`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_04197

/-! ### 1. Cyclic tensor sums and Gaussian monomial helpers -/

/-- Cyclic three-term sum `[u_α δ_{βγ}]_{cyc} = u_α δ_{βγ} + u_β δ_{γα} + u_γ δ_{αβ}`. -/
def cyc3 {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (α β γ : Fin d) : ℝ :=
  u α * (if β = γ then 1 else 0) + u β * (if γ = α then 1 else 0) +
    u γ * (if α = β then 1 else 0)

theorem cyc3_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    cyc3 u = fun α β γ ↦ u α * (if β = γ then 1 else 0) + u β * (if γ = α then 1 else 0) +
      u γ * (if α = β then 1 else 0) := by ext α β γ; rfl

@[simp, grind =]
theorem cyc3_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (α β γ : Fin d) :
    cyc3 u α β γ = u α * (if β = γ then 1 else 0) + u β * (if γ = α then 1 else 0) +
      u γ * (if α = β then 1 else 0) := cyc3.eq_1 u α β γ

/-- Cyclic six-term sum `[u_α u_β δ_{γδ}]_{cyc}` over unordered index pairs. -/
def cyc6 {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (α β γ δ : Fin d) : ℝ :=
  u α * u β * (if γ = δ then 1 else 0) + u α * u γ * (if β = δ then 1 else 0) +
  u α * u δ * (if β = γ then 1 else 0) + u β * u γ * (if α = δ then 1 else 0) +
  u β * u δ * (if α = γ then 1 else 0) + u γ * u δ * (if α = β then 1 else 0)

theorem cyc6_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    cyc6 u = fun α β γ δ ↦ u α * u β * (if γ = δ then 1 else 0) +
      u α * u γ * (if β = δ then 1 else 0) + u α * u δ * (if β = γ then 1 else 0) +
      u β * u γ * (if α = δ then 1 else 0) + u β * u δ * (if α = γ then 1 else 0) +
      u γ * u δ * (if α = β then 1 else 0) := by ext α β γ δ; rfl

@[simp, grind =]
theorem cyc6_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (α β γ δ : Fin d) :
    cyc6 u α β γ δ = u α * u β * (if γ = δ then 1 else 0) +
      u α * u γ * (if β = δ then 1 else 0) + u α * u δ * (if β = γ then 1 else 0) +
      u β * u γ * (if α = δ then 1 else 0) + u β * u δ * (if α = γ then 1 else 0) +
      u γ * u δ * (if α = β then 1 else 0) := cyc6.eq_1 u α β γ δ

/-- Cyclic three-term Kronecker product `[δ_{αβ} δ_{γδ}]_{cyc}`. -/
def cyc3Delta {d : ℕ} (α β γ δ : Fin d) : ℝ :=
  (if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
  (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
  (if α = δ then 1 else 0) * (if β = γ then 1 else 0)

theorem cyc3Delta_def (d : ℕ) :
    cyc3Delta (d := d) = fun α β γ δ ↦ (if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
      (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
      (if α = δ then 1 else 0) * (if β = γ then 1 else 0) := by ext α β γ δ; rfl

@[simp, grind =]
theorem cyc3Delta_apply {d : ℕ} (α β γ δ : Fin d) :
    cyc3Delta α β γ δ = (if α = β then 1 else 0) * (if γ = δ then 1 else 0) +
      (if α = γ then 1 else 0) * (if β = δ then 1 else 0) +
      (if α = δ then 1 else 0) * (if β = γ then 1 else 0) := cyc3Delta.eq_1 α β γ δ

private lemma integral_add₄ {d : ℕ} {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    ∫ v, f₁ v + f₂ v + f₃ v + f₄ v = (∫ v, f₁ v) + (∫ v, f₂ v) + (∫ v, f₃ v) + (∫ v, f₄ v) := by
  have h₁₂ : Integrable (fun v ↦ f₁ v + f₂ v) := h₁.add h₂
  have h₁₂₃ : Integrable (fun v ↦ f₁ v + f₂ v + f₃ v) := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add₈ {d : ℕ} {f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄)
    (k₁ : Integrable g₁) (k₂ : Integrable g₂) (k₃ : Integrable g₃) (k₄ : Integrable g₄) :
    ∫ v, (f₁ v + f₂ v + f₃ v + f₄ v) + (g₁ v + g₂ v + g₃ v + g₄ v) =
      ((∫ v, f₁ v) + (∫ v, f₂ v) + (∫ v, f₃ v) + (∫ v, f₄ v)) +
        ((∫ v, g₁ v) + (∫ v, g₂ v) + (∫ v, g₃ v) + (∫ v, g₄ v)) := by
  have hf : Integrable (fun v ↦ f₁ v + f₂ v + f₃ v + f₄ v) := ((h₁.add h₂).add h₃).add h₄
  have hg : Integrable (fun v ↦ g₁ v + g₂ v + g₃ v + g₄ v) := ((k₁.add k₂).add k₃).add k₄
  rw [integral_add hf hg, integral_add₄ h₁ h₂ h₃ h₄, integral_add₄ k₁ k₂ k₃ k₄]

private lemma sum_smul_single_apply {d : ℕ} (c : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)) j = c j := by simp [Pi.single_apply]

private lemma integrable_pow_mul_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2 / (2 * θ))) := by
  set b : ℝ := (2 * θ)⁻¹
  have hb : 0 < b := inv_pos.mpr (mul_pos two_pos hθ)
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hk).congr_fun
      (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hInt : Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, hIoi⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
    have hIoi' : IntegrableOn (fun x : ℝ ↦ (-1 : ℝ) ^ k * (x ^ k * Real.exp (-b * x ^ 2)))
        (Ioi 0) := hIoi.const_mul ((-1 : ℝ) ^ k)
    exact hIoi'.congr_fun (fun x _ ↦ by
      dsimp only
      rw [neg_pow, neg_sq]
      ring) measurableSet_Ioi
  exact hInt.congr (Eventually.of_forall fun x ↦ by
    dsimp only [b]
    rw [show -x ^ 2 / (2 * θ) = -(2 * θ)⁻¹ * x ^ 2 by ring])

private lemma integral_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / (2 * θ)) = √(2 * Real.pi * θ) := by
  rw [show (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * θ))) =
      fun x ↦ Real.exp (-(2 * θ)⁻¹ * x ^ 2) by ext x; ring_nf, integral_gaussian]
  congr 1; field_simp

private lemma integral_odd_pow_mul_exp_neg_sq_div (θ : ℝ) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ)) = 0 := by
  have h := integral_neg_eq_self
    (fun x : ℝ ↦ x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ))) volume
  rw [show (fun x : ℝ ↦ (-x) ^ (2 * m + 1) * Real.exp (-(-x) ^ 2 / (2 * θ))) =
      fun x : ℝ ↦ -(x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ))) by
      ext x; rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_sq]; ring, integral_neg] at h
  linarith

private lemma integral_pow_add_two_mul_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∫ x : ℝ, x ^ (k + 2) * Real.exp (-x ^ 2 / (2 * θ)) =
      ((k : ℝ) + 1) * θ * ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2 / (2 * θ)) := by
  have hk := integrable_pow_mul_exp_neg_sq_div hθ k
  have hk2 := integrable_pow_mul_exp_neg_sq_div hθ (k + 2)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * Real.exp (-t ^ 2 / (2 * θ)))
      (((k : ℝ) + 1) * (x ^ k * Real.exp (-x ^ 2 / (2 * θ))) -
        θ⁻¹ * (x ^ (k + 2) * Real.exp (-x ^ 2 / (2 * θ)))) x := fun x ↦ by
    refine ((hasDerivAt_pow (k + 1) x).mul
      (((hasDerivAt_pow 2 x).neg.div_const (2 * θ)).exp)).congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, Nat.cast_ofNat,
      pow_one]
    rw [show x ^ (k + 2) = x ^ k * x * x by ring, show x ^ (k + 1) = x ^ k * x by ring]
    field_simp [hθ.ne']; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    ((hk.const_mul _).sub (hk2.const_mul θ⁻¹)) (integrable_pow_mul_exp_neg_sq_div hθ (k + 1))
  rw [integral_sub (hk.const_mul _) (hk2.const_mul θ⁻¹), integral_const_mul,
    integral_const_mul] at hzero
  have hθ0 : θ ≠ 0 := hθ.ne'; field_simp at hzero ⊢; linarith

private def gaussianMonomial {d : ℕ} (θ : ℝ) (p : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, (v k) ^ (p k) * Real.exp (-(v k) ^ 2 / (2 * θ))

private lemma gaussianMonomial_eq_mul_exp {d : ℕ} (θ : ℝ) (p : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gaussianMonomial θ p v = (∏ k : Fin d, (v k) ^ (p k)) * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  rw [gaussianMonomial, Finset.prod_mul_distrib]; congr 1
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]

private lemma prod_pow_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) (a : ℕ) :
    (∏ k : Fin d, (v k) ^ ((Pi.single i a : Fin d → ℕ) k)) = (v i) ^ a := by
  rw [Finset.prod_eq_single (f := fun k : Fin d ↦ (v k) ^ ((Pi.single i a : Fin d → ℕ) k)) i
    (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    Pi.single_eq_same]

private lemma prod_pow_add {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (p q : Fin d → ℕ) :
    (∏ k : Fin d, (v k) ^ ((p + q) k)) =
      (∏ k : Fin d, (v k) ^ (p k)) * (∏ k : Fin d, (v k) ^ (q k)) := by
  simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma prod_pow_sum_single {d n : ℕ} (v : EuclideanSpace ℝ (Fin d)) (idx : Fin n → Fin d)
    (s : Finset (Fin n)) :
    (∏ j : Fin d, v j ^ ((∑ k ∈ s, (Pi.single (idx k) 1 : Fin d → ℕ)) j)) =
      ∏ k ∈ s, v (idx k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, prod_pow_add, prod_pow_single, pow_one, ih, Finset.prod_insert ha]

private lemma integrable_gaussianMonomial {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (p : Fin d → ℕ) :
    Integrable (gaussianMonomial θ p) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
    (Integrable.fintype_prod fun k ↦ integrable_pow_mul_exp_neg_sq_div hθ (p k))

private lemma integral_gaussianMonomial {d : ℕ} (θ : ℝ) (p : Fin d → ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ p v =
      ∏ k : Fin d, ∫ x : ℝ, x ^ (p k) * Real.exp (-x ^ 2 / (2 * θ)) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, (x k) ^ (p k) * Real.exp (-(x k) ^ 2 / (2 * θ)))
  change ∫ v : EuclideanSpace ℝ (Fin d),
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, (x k) ^ (p k) * Real.exp (-(x k) ^ 2 / (2 * θ)))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v) = _
  rw [hmp]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun k (x : ℝ) ↦ x ^ (p k) * Real.exp (-x ^ 2 / (2 * θ)))

private lemma normFactor_eq_prod {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    (2 * Real.pi * θ) ^ ((d : ℝ) / 2) = ∏ _ : Fin d, √(2 * Real.pi * θ) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

private lemma integral_gaussianMonomial_eq_zero_of_odd {d : ℕ} (θ : ℝ)
    (p : Fin d → ℕ) (i : Fin d) (m : ℕ) (hp : p i = 2 * m + 1) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ p v = 0 := by
  rw [integral_gaussianMonomial θ]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hp]; exact integral_odd_pow_mul_exp_neg_sq_div θ m)

private lemma integral_gaussianMonomial_single_four {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ (Pi.single i 4) v =
      3 * θ ^ 2 * (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by
  have h2 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * θ)) = θ * √(2 * Real.pi * θ) := by
    simpa [integral_exp_neg_sq_div hθ] using integral_pow_add_two_mul_exp_neg_sq_div hθ 0
  have h4 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / (2 * θ)) = 3 * θ ^ 2 * √(2 * Real.pi * θ) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, integral_pow_add_two_mul_exp_neg_sq_div hθ 2, h2]
    norm_num
    ring
  rw [integral_gaussianMonomial θ, normFactor_eq_prod hθ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.single_eq_same, h4]; rw [mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun k hk ↦ by
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1, integral_exp_neg_sq_div hθ]

private lemma integral_gaussianMonomial_single_two_add_two {d : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {i j : Fin d} (hij : i ≠ j) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ (Pi.single i 2 + Pi.single j 2) v =
      θ ^ 2 * (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by
  have h2 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * θ)) = θ * √(2 * Real.pi * θ) := by
    simpa [integral_exp_neg_sq_div hθ] using integral_pow_add_two_mul_exp_neg_sq_div hθ 0
  rw [integral_gaussianMonomial θ, normFactor_eq_prod hθ]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
    add_zero, zero_add, h2]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      ∫ x : ℝ, x ^ ((Pi.single i 2 : Fin d → ℕ) k + (Pi.single j 2 : Fin d → ℕ) k) *
        Real.exp (-x ^ 2 / (2 * θ)) = ∏ _ ∈ (Finset.univ.erase i).erase j, √(2 * Real.pi * θ) :=
    Finset.prod_congr rfl fun k hk ↦ by
      have hp0 : (Pi.single i 2 : Fin d → ℕ) k + (Pi.single j 2 : Fin d → ℕ) k = 0 := by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
      rw [hp0]; simpa using integral_exp_neg_sq_div hθ
  rw [hrest]; ring

private lemma integrable_prod_coord_mul_maxwellian {d n : ℕ} (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) (idx : Fin n → Fin d) :
    Integrable (fun v ↦ (∏ k : Fin n, v (idx k)) * KineticTransport.maxwellian d ρ u θ v) := by
  rw [((measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) u).integrable_comp_emb
    (Homeomorph.addRight u).measurableEmbedding).symm]
  dsimp only [Function.comp_def]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (∏ k : Fin n, (v + u) (idx k)) * KineticTransport.maxwellian d ρ u θ (v + u)) =
      fun v ↦ ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (c * ∏ k ∈ Finset.univ \ s, u (idx k)) *
          gaussianMonomial θ (∑ k ∈ s, Pi.single (idx k) 1) v := by
    ext v
    have hm : KineticTransport.maxwellian d ρ u θ (v + u) =
        c * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by simp [KineticTransport.maxwellian_apply, c]
    have hadd : ∏ k : Fin n, (v + u) (idx k) = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ k ∈ s, v (idx k)) * ∏ k ∈ Finset.univ \ s, u (idx k) := by
      simpa [PiLp.add_apply] using Finset.prod_add (fun k : Fin n ↦ v (idx k))
        (fun k : Fin n ↦ u (idx k)) Finset.univ
    rw [hm, hadd, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [gaussianMonomial_eq_mul_exp, prod_pow_sum_single]; ring
  rw [heq]; exact integrable_finsetSum _ fun s _ ↦ (integrable_gaussianMonomial hθ _).const_mul _

private lemma integral_zeroMean_coord2 {d : ℕ} (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (i j : Fin d) :
    ∫ v, v i * v j * KineticTransport.maxwellian d ρ 0 θ v =
      ρ * θ * (if i = j then 1 else 0) := by
  rw [KineticTransport.integral_coord_mul_coord_mul_maxwellian d ρ 0 hθ i j]
  simp only [PiLp.zero_apply, mul_zero, zero_add]; split_ifs <;> ring

private lemma integrable_zeroMean_coord3 {d : ℕ} (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (α β γ : Fin d) :
    Integrable (fun v ↦ v α * v β * v γ * KineticTransport.maxwellian d ρ 0 θ v) := by
  simpa [Fin.prod_univ_three, mul_assoc] using
    integrable_prod_coord_mul_maxwellian (n := 3) ρ 0 hθ ![α, β, γ]

private lemma integral_zeroMean_coord3 {d : ℕ} (ρ θ : ℝ) (α β γ : Fin d) :
    ∫ v, v α * v β * v γ * KineticTransport.maxwellian d ρ 0 θ v = 0 := by
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦
        v α * v β * v γ * KineticTransport.maxwellian d ρ 0 θ v) =
      fun v ↦ c * gaussianMonomial θ (Pi.single α 1 + Pi.single β 1 + Pi.single γ 1) v by
      ext v; rw [gaussianMonomial_eq_mul_exp, prod_pow_add, prod_pow_add, prod_pow_single,
        prod_pow_single, prod_pow_single, KineticTransport.maxwellian_apply]; simp [c]; ring,
    integral_const_mul]
  have hzero : ∫ v, gaussianMonomial θ (Pi.single α 1 + Pi.single β 1 + Pi.single γ 1) v = 0 := by
    rcases eq_or_ne α β with rfl | hαβ <;> rcases eq_or_ne α γ with rfl | hαγ
    · exact integral_gaussianMonomial_eq_zero_of_odd θ _ α 1 (by simp)
    · exact integral_gaussianMonomial_eq_zero_of_odd θ _ γ 0 (by simp [Ne.symm hαγ])
    · exact integral_gaussianMonomial_eq_zero_of_odd θ _ β 0 (by simp [hαβ])
    · exact integral_gaussianMonomial_eq_zero_of_odd θ _ α 0 (by simp [hαβ, hαγ])
  rw [hzero, mul_zero]

private lemma integral_zeroMean_coord4 {d : ℕ} (ρ : ℝ) {θ : ℝ} (hθ : 0 < θ) (α β γ δ : Fin d) :
    ∫ v, v α * v β * v γ * v δ * KineticTransport.maxwellian d ρ 0 θ v =
      ρ * θ ^ 2 * cyc3Delta α β γ δ := by
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  set p : Fin d → ℕ := Pi.single α 1 + Pi.single β 1 + Pi.single γ 1 + Pi.single δ 1
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        v α * v β * v γ * v δ * KineticTransport.maxwellian d ρ 0 θ v) =
      fun v ↦ c * gaussianMonomial θ p v := by
    ext v; rw [gaussianMonomial_eq_mul_exp, prod_pow_add, prod_pow_add, prod_pow_add,
      prod_pow_single, prod_pow_single, prod_pow_single, prod_pow_single,
      KineticTransport.maxwellian_apply]; simp [c]; ring
  have hmain : ∫ v, gaussianMonomial θ p v =
      θ ^ 2 * (2 * Real.pi * θ) ^ ((d : ℝ) / 2) * cyc3Delta α β γ δ := by
    rcases eq_or_ne α β with rfl | hαβ
    · rcases eq_or_ne γ δ with rfl | hγδ
      · rcases eq_or_ne α γ with rfl | hαγ
        · rw [show p = Pi.single α 4 from by
              ext k; simp only [p, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega,
            integral_gaussianMonomial_single_four hθ α, cyc3Delta_apply]; simp; ring
        · rw [show p = Pi.single α 2 + Pi.single γ 2 from by
              ext k; simp only [p, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega,
            integral_gaussianMonomial_single_two_add_two hθ hαγ, cyc3Delta_apply]; simp [hαγ]
      · rcases eq_or_ne α γ with rfl | hαγ
        · rw [integral_gaussianMonomial_eq_zero_of_odd θ p δ 0
            (by simp [p, Ne.symm hγδ]), cyc3Delta_apply]; simp [hγδ]
        · rw [integral_gaussianMonomial_eq_zero_of_odd θ p γ 0
            (by simp [p, Ne.symm hαγ, hγδ]), cyc3Delta_apply]; simp [hαγ, hγδ]
    · rcases eq_or_ne α γ with rfl | hαγ
      · rcases eq_or_ne β δ with rfl | hβδ
        · rw [show p = Pi.single α 2 + Pi.single β 2 from by
              ext k; simp only [p, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega,
            integral_gaussianMonomial_single_two_add_two hθ hαβ, cyc3Delta_apply]
          simp [hαβ, Ne.symm hαβ]
        · rw [integral_gaussianMonomial_eq_zero_of_odd θ p β 0
            (by simp [p, Ne.symm hαβ, hβδ]), cyc3Delta_apply]; simp [hαβ, hβδ, Ne.symm hαβ]
      · rcases eq_or_ne α δ with rfl | hαδ
        · rcases eq_or_ne β γ with rfl | hβγ
          · rw [show p = Pi.single α 2 + Pi.single β 2 from by
                ext k; simp only [p, Pi.add_apply, Pi.single_apply]; split_ifs <;> omega,
              integral_gaussianMonomial_single_two_add_two hθ hαβ, cyc3Delta_apply]
            simp [hαβ, Ne.symm hαβ]
          · rw [integral_gaussianMonomial_eq_zero_of_odd θ p β 0
              (by simp [p, Ne.symm hαβ, hβγ]), cyc3Delta_apply]; simp [hαβ, hβγ, Ne.symm hαβ]
        · rw [integral_gaussianMonomial_eq_zero_of_odd θ p α 0
            (by simp [p, hαβ, hαγ, hαδ]), cyc3Delta_apply]; simp [hαβ, hαγ, hαδ]
  rw [heq, integral_const_mul, hmain]; simp only [c]; field_simp

private lemma cyc3Delta_rotate {d : ℕ} (α β γ δ : Fin d) :
    cyc3Delta δ α β γ = cyc3Delta α β γ δ := by
  rw [cyc3Delta_apply, cyc3Delta_apply]; simp only [eq_comm (a := δ)]; ring

/-! ### 2. Integrability and conserved moments of `fEq` and `gEq` -/

theorem integrable_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : Integrable (fEq d ρ u R T) := by
  rw [fEq_def]; exact KineticTransport.integrable_maxwellian d ρ u (mul_pos hR hT)

theorem integrable_coord_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α : Fin d) : Integrable (fun v ↦ v α * fEq d ρ u R T v) := by
  simp_rw [fEq_apply]
  exact KineticTransport.integrable_coord_mul_maxwellian d ρ u (mul_pos hR hT) α

theorem integrable_smul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : Integrable (fun v ↦ fEq d ρ u R T v • v) := by
  simp_rw [fEq_apply]; exact KineticTransport.integrable_smul_maxwellian d ρ u (mul_pos hR hT)

theorem integrable_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : Integrable (fun v ↦ ‖v‖ ^ 2 * fEq d ρ u R T v) := by
  simp_rw [fEq_apply]
  exact KineticTransport.integrable_norm_sq_mul_maxwellian d ρ u (mul_pos hR hT)

theorem integrable_gEq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (gEq split d ρ u R Cᵥ T) := by
  rw [gEq_def]; cases split
  · exact ((integrable_fEq d ρ u hR hT).const_mul _).add
      ((integrable_norm_sq_mul_fEq d ρ u hR hT).const_mul (1 / 2 : ℝ)) |>.congr
      (Eventually.of_forall fun v ↦ by rw [Pi.add_apply]; ring)
  · exact (integrable_fEq d ρ u hR hT).const_mul _

theorem integrable_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T)) :=
  ((integrable_fEq d ρ u hR hT).const_mul (specificNonTransEnergy d R Cᵥ T)).add
    ((integrable_norm_sq_mul_fEq d ρ u hR hT).const_mul (1 / 2 : ℝ)) |>.congr
    (Eventually.of_forall fun v ↦ by rw [Pi.add_apply, energyIntegrand_eq_of_split]; ring)

/-- Zeroth conserved moment of `fEq`: `∫ f^{eq} dv = ρ` (`_main.tex:1554-1555`). -/
theorem integral_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : ∫ v, fEq d ρ u R T v = ρ := by
  rw [fEq_def]; exact KineticTransport.integral_maxwellian d ρ u (mul_pos hR hT)

/-- First conserved coordinate moment of `fEq`: `∫ v_α f^{eq} dv = ρ u_α`
(`_main.tex:1559-1560`). -/
theorem integral_coord_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α : Fin d) : ∫ v, v α * fEq d ρ u R T v = ρ * u α := by
  simp_rw [fEq_apply]; exact KineticTransport.integral_coord_mul_maxwellian d ρ u (mul_pos hR hT) α

/-- First conserved vector moment of `fEq`: `∫ f^{eq} v dv = ρ u` (`_main.tex:1559-1560`). -/
theorem integral_smul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : ∫ v, fEq d ρ u R T v • v = ρ • u := by
  simp_rw [fEq_apply]; exact KineticTransport.integral_smul_maxwellian d ρ u (mul_pos hR hT)

/-- Conserved total energy moment of `(fEq, gEq)` under either energy split `I` or `II`
(`\label{eq:Relevantmoments_E}`, `_main.tex:1551-1576`). -/
theorem integral_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v =
      totalEnergy ρ Cᵥ T u := by
  rw [show (fun v ↦ energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v) =
      fun v ↦ specificNonTransEnergy d R Cᵥ T * fEq d ρ u R T v +
        (1 / 2 : ℝ) * (‖v‖ ^ 2 * fEq d ρ u R T v) by ext v; rw [energyIntegrand_eq_of_split]; ring,
    integral_add ((integrable_fEq d ρ u hR hT).const_mul _)
      ((integrable_norm_sq_mul_fEq d ρ u hR hT).const_mul _),
    integral_const_mul, integral_const_mul, integral_fEq d ρ u hR hT]
  simp_rw [fEq_apply]
  rw [KineticTransport.integral_norm_sq_mul_maxwellian d ρ u (mul_pos hR hT),
    specificNonTransEnergy_def, totalEnergy_def]; ring

/-- Split `I` total-energy moment: `∫ g^{eq} dv = E` (`_main.tex:1565-1566, 1575`). -/
theorem integral_gEq_totalEnergy (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, gEq .totalEnergy d ρ u R Cᵥ T v = totalEnergy ρ Cᵥ T u := by
  simpa only [energyIntegrand_totalEnergy] using
    integral_energyIntegrand_eq .totalEnergy d ρ u hR Cᵥ hT

/-- Split `II` total-energy moment: `∫ (g^{eq} + (‖v‖^2 / 2) f^{eq}) dv = E`
(`_main.tex:1568-1575`). -/
theorem integral_energyIntegrand_internalNonTranslational (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, (gEq .internalNonTranslational d ρ u R Cᵥ T v +
        (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq d ρ u R T v) = totalEnergy ρ Cᵥ T u := by
  simpa only [energyIntegrand_internalNonTranslational] using
    integral_energyIntegrand_eq .internalNonTranslational d ρ u hR Cᵥ hT

theorem totalEnergy_eq_sum {d : ℕ} (ρ Cᵥ T : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    totalEnergy ρ Cᵥ T u = ρ * (Cᵥ * T + (∑ γ : Fin d, u γ * u γ) / 2) := by
  rw [totalEnergy_def, EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]; ring

theorem hasConservedMoments_of_moments (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    {f g fStar gStar : EuclideanSpace ℝ (Fin d) → ℝ} (hf_mass : ∫ v, f v = ρ)
    (hfs_mass : ∫ v, fStar v = ρ) (hf_mom : ∫ v, f v • v = ρ • u)
    (hfs_mom : ∫ v, fStar v • v = ρ • u)
    (hf_energy : ∫ v, energyIntegrand split f g v = totalEnergy ρ Cᵥ T u)
    (hfs_energy : ∫ v, energyIntegrand split fStar gStar v = totalEnergy ρ Cᵥ T u) :
    HasConservedMoments split ρ u Cᵥ T f g (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T)
      fStar gStar := by
  rw [hasConservedMoments_def]
  exact ⟨⟨hfs_mass, hf_mass, integral_fEq d ρ u hR hT⟩,
    ⟨hfs_mom, hf_mom, integral_smul_fEq d ρ u hR hT⟩,
    ⟨hfs_energy, hf_energy, integral_energyIntegrand_eq split d ρ u hR Cᵥ hT⟩⟩

theorem hasConservedMoments_eq_self (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasConservedMoments split ρ u Cᵥ T (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T)
      (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) :=
  hasConservedMoments_of_moments split d ρ u hR Cᵥ hT (integral_fEq d ρ u hR hT)
    (integral_fEq d ρ u hR hT) (integral_smul_fEq d ρ u hR hT) (integral_smul_fEq d ρ u hR hT)
    (integral_energyIntegrand_eq split d ρ u hR Cᵥ hT)
    (integral_energyIntegrand_eq split d ρ u hR Cᵥ hT)

/-! ### 3. Higher-order tensor moments of `fEq` up to order 4 -/

theorem integrable_coord2_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β : Fin d) :
    Integrable (fun v ↦ v α * v β * fEq d ρ u R T v) := by
  simp_rw [fEq_apply]
  exact KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ u (mul_pos hR hT) α β

/-- Second-order velocity moment of `fEq`: `∫ v_α v_β f^{eq} dv = ρ u_α u_β + ρ R T δ_{αβ}`
(`\label{eq:f-equilibria-moments-MB}`, `_main.tex:1579-1582`). -/
theorem integral_coord2_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β : Fin d) :
    ∫ v, v α * v β * fEq d ρ u R T v = ρ * u α * u β + ρ * R * T * (if α = β then 1 else 0) := by
  simp_rw [fEq_apply]
  rw [KineticTransport.integral_coord_mul_coord_mul_maxwellian d ρ u (mul_pos hR hT) α β]
  split_ifs <;> ring

theorem integrable_coord3_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ : Fin d) :
    Integrable (fun v ↦ v α * v β * v γ * fEq d ρ u R T v) := by
  simp_rw [fEq_apply]; simpa [Fin.prod_univ_three, mul_assoc] using
    integrable_prod_coord_mul_maxwellian (n := 3) ρ u (mul_pos hR hT) ![α, β, γ]

/-- Third-order velocity moment of `fEq` (`_main.tex:1584-1586`):
`∫ v_α v_β v_γ f^{eq} dv = ρ u_α u_β u_γ + ρ R T [u_α δ_{βγ}]_{cyc}`. -/
theorem integral_coord3_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ : Fin d) :
    ∫ v, v α * v β * v γ * fEq d ρ u R T v = ρ * u α * u β * u γ + ρ * R * T * cyc3 u α β γ := by
  have hθ : 0 < R * T := mul_pos hR hT
  have hc2 := integrable_coord2_mul_fEq d ρ u hR hT α β
  have hsub : Integrable (fun v ↦ (v γ - u γ) * (v α * v β * fEq d ρ u R T v)) :=
    ((integrable_coord3_mul_fEq d ρ u hR hT α β γ).sub (hc2.const_mul (u γ))).congr
      (Eventually.of_forall fun v ↦ by rw [Pi.sub_apply]; ring)
  rw [show (fun v ↦ v α * v β * v γ * fEq d ρ u R T v) = fun v ↦
      (v γ - u γ) * (v α * v β * fEq d ρ u R T v) + u γ * (v α * v β * fEq d ρ u R T v) by
      ext v; ring, integral_add hsub (hc2.const_mul (u γ)), integral_const_mul,
    integral_coord2_mul_fEq d ρ u hR hT α β, ← integral_add_right_eq_self _ u]
  let M := KineticTransport.maxwellian d ρ 0 (R * T)
  rw [show (fun v ↦ ((v + u) γ - u γ) * ((v + u) α * (v + u) β * fEq d ρ u R T (v + u))) =
      fun v ↦ v γ * v α * v β * M v + u α * (v γ * v β * M v) + u β * (v γ * v α * M v) +
        (u α * u β) * (v γ * M v) by
      ext v; have hm : fEq d ρ u R T (v + u) = M v := by
        simp [M, fEq_apply, KineticTransport.maxwellian_apply]
      rw [hm, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]; ring,
    integral_add₄ (integrable_zeroMean_coord3 ρ hθ γ α β)
      ((KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ 0 hθ γ β).const_mul (u α))
      ((KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ 0 hθ γ α).const_mul (u β))
      ((KineticTransport.integrable_coord_mul_maxwellian d ρ 0 hθ γ).const_mul (u α * u β))]
  dsimp only [M]
  simp_rw [integral_const_mul, integral_zeroMean_coord3 ρ (R * T),
    integral_zeroMean_coord2 ρ hθ, KineticTransport.integral_coord_mul_maxwellian d ρ 0 hθ]
  simp only [PiLp.zero_apply, mul_zero, zero_add, add_zero, cyc3_apply,
    eq_comm (a := γ) (b := β)]; ring

theorem integrable_coord4_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ δ : Fin d) :
    Integrable (fun v ↦ v α * v β * v γ * v δ * fEq d ρ u R T v) := by
  simp_rw [fEq_apply]; simpa [Fin.prod_univ_four, mul_assoc] using
    integrable_prod_coord_mul_maxwellian (n := 4) ρ u (mul_pos hR hT) ![α, β, γ, δ]

/-- Fourth-order velocity moment of `fEq` (`_main.tex:1588-1595`, silent typo `v_{i\delta}` at
`:1589`): `∫ v_α v_β v_γ v_δ f^{eq} dv = ρ u_α u_β u_γ u_δ + ρ R T [u_α u_β δ_{γδ}]_{cyc}`
`+ ρ (R T)^2 [δ_{αβ} δ_{γδ}]_{cyc}`. -/
theorem integral_coord4_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ δ : Fin d) :
    ∫ v, v α * v β * v γ * v δ * fEq d ρ u R T v = ρ * u α * u β * u γ * u δ +
      ρ * R * T * cyc6 u α β γ δ + ρ * (R * T) ^ 2 * cyc3Delta α β γ δ := by
  have hθ : 0 < R * T := mul_pos hR hT
  have hc3 := integrable_coord3_mul_fEq d ρ u hR hT α β γ
  have hsub : Integrable (fun v ↦ (v δ - u δ) * (v α * v β * v γ * fEq d ρ u R T v)) :=
    ((integrable_coord4_mul_fEq d ρ u hR hT α β γ δ).sub (hc3.const_mul (u δ))).congr
      (Eventually.of_forall fun v ↦ by rw [Pi.sub_apply]; ring)
  rw [show (fun v ↦ v α * v β * v γ * v δ * fEq d ρ u R T v) = fun v ↦
      (v δ - u δ) * (v α * v β * v γ * fEq d ρ u R T v) +
        u δ * (v α * v β * v γ * fEq d ρ u R T v) by ext v; ring,
    integral_add hsub (hc3.const_mul (u δ)), integral_const_mul,
    integral_coord3_mul_fEq d ρ u hR hT α β γ, ← integral_add_right_eq_self _ u]
  let M := KineticTransport.maxwellian d ρ 0 (R * T)
  have hshift : (fun v ↦
        ((v + u) δ - u δ) * ((v + u) α * (v + u) β * (v + u) γ * fEq d ρ u R T (v + u))) =
      fun v ↦ (v δ * v α * v β * v γ * M v + u α * (v δ * v β * v γ * M v) +
          u β * (v δ * v α * v γ * M v) + u γ * (v δ * v α * v β * M v)) +
        (u α * u β * (v δ * v γ * M v) + u α * u γ * (v δ * v β * M v) +
          u β * u γ * (v δ * v α * M v) + u α * u β * u γ * (v δ * M v)) := by
    ext v; have hm : fEq d ρ u R T (v + u) = M v := by
      simp [M, fEq_apply, KineticTransport.maxwellian_apply]
    rw [hm, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]; ring
  rw [hshift, integral_add₈
    (by simpa [M, Fin.prod_univ_four, mul_assoc] using
      integrable_prod_coord_mul_maxwellian (n := 4) ρ 0 hθ ![δ, α, β, γ])
    ((integrable_zeroMean_coord3 ρ hθ δ β γ).const_mul (u α))
    ((integrable_zeroMean_coord3 ρ hθ δ α γ).const_mul (u β))
    ((integrable_zeroMean_coord3 ρ hθ δ α β).const_mul (u γ))
    ((KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ 0 hθ δ γ).const_mul _)
    ((KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ 0 hθ δ β).const_mul _)
    ((KineticTransport.integrable_coord_mul_coord_mul_maxwellian d ρ 0 hθ δ α).const_mul _)
    ((KineticTransport.integrable_coord_mul_maxwellian d ρ 0 hθ δ).const_mul _)]
  dsimp only [M]
  simp_rw [integral_const_mul, integral_zeroMean_coord4 ρ hθ, integral_zeroMean_coord3 ρ (R * T),
    integral_zeroMean_coord2 ρ hθ, KineticTransport.integral_coord_mul_maxwellian d ρ 0 hθ,
    cyc3Delta_rotate]
  simp only [PiLp.zero_apply, mul_zero, add_zero, cyc3_apply, cyc6_apply,
    eq_comm (a := δ), eq_comm (a := γ) (b := α)]; ring

/-! ### 4. Contracted higher-order moments of `fEq` -/

theorem integrable_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq d ρ u R T v) :=
  ((integrable_norm_sq_mul_fEq d ρ u hR hT).const_mul (1 / 2 : ℝ)).congr
    (Eventually.of_forall fun v ↦ by dsimp only; ring)

/-- Contracted second moment of `fEq` (`_main.tex:1628-1630`):
`∫ (‖v‖^2 / 2) f^{eq} dv = ρ ‖u‖^2 / 2 + ρ R T D / 2`. -/
theorem integral_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) :
    ∫ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq d ρ u R T v =
      ρ * (‖u‖ ^ 2 / 2) + ρ * (R * T) * ((d : ℝ) / 2) := by
  rw [show (fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 * fEq d ρ u R T v) =
    fun v ↦ (1 / 2 : ℝ) * (‖v‖ ^ 2 * fEq d ρ u R T v) by ext v; ring, integral_const_mul]
  simp_rw [fEq_apply]; rw [KineticTransport.integral_norm_sq_mul_maxwellian d ρ u (mul_pos hR hT)]
  ring

theorem integrable_coord_mul_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α : Fin d) :
    Integrable (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) := by
  rw [show (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
    fun v ↦ (1 / 2 : ℝ) * (v α * ‖v‖ ^ 2 * fEq d ρ u R T v) by ext v; ring]
  simp_rw [fEq_apply]; exact (KineticTransport.integrable_coord_mul_norm_sq_mul_maxwellian
    d ρ u (mul_pos hR hT) α).const_mul (1 / 2 : ℝ)

/-- Contracted third moment of `fEq` (`_main.tex:1632-1633`):
`∫ v_α (‖v‖^2 / 2) f^{eq} dv = ρ u_α (‖u‖^2 / 2) + ρ R T u_α (D + 2) / 2`. -/
theorem integral_coord_mul_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α : Fin d) :
    ∫ v, v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v =
      ρ * u α * (‖u‖ ^ 2 / 2) + ρ * (R * T) * (u α * ((d : ℝ) + 2) / 2) := by
  rw [show (fun v ↦ v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
    fun v ↦ (1 / 2 : ℝ) * (v α * ‖v‖ ^ 2 * fEq d ρ u R T v) by ext v; ring, integral_const_mul]
  simp_rw [fEq_apply]
  rw [KineticTransport.integral_coord_mul_norm_sq_mul_maxwellian d ρ u (mul_pos hR hT) α]; ring

private lemma sum_cyc6_diag {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    ∑ γ : Fin d, cyc6 u α β γ γ =
      u α * u β * ((d : ℝ) + 4) + ‖u‖ ^ 2 * (if α = β then 1 else 0) := by
  simp_rw [cyc6_apply]
  simp only [ite_true, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ γ : Fin d, u α * u γ * (if β = γ then 1 else 0) = u α * u β := by
    rw [Finset.sum_eq_single β (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  have h2 : ∑ γ : Fin d, u β * u γ * (if α = γ then 1 else 0) = u β * u α := by
    rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  have h3 : ∑ γ : Fin d, u γ * u γ * (if α = β then 1 else 0) =
      ‖u‖ ^ 2 * (if α = β then 1 else 0) := by
    rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]
  rw [h1, h2, h3]; ring

private lemma sum_cyc3Delta_diag {d : ℕ} (α β : Fin d) :
    ∑ γ : Fin d, cyc3Delta α β γ γ = (if α = β then 1 else 0) * ((d : ℝ) + 2) := by
  simp_rw [cyc3Delta_apply]
  simp only [ite_true, mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ γ : Fin d, (if α = γ then 1 else 0) * (if β = γ then (1 : ℝ) else 0) =
      if α = β then 1 else 0 := by
    rw [Finset.sum_eq_single α (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp [eq_comm]
  rw [h1]; ring

private lemma coord2_mul_half_norm_sq_eq_sum {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R T : ℝ) (α β : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v =
      ∑ γ : Fin d, (1 / 2 : ℝ) * (v α * v β * v γ * v γ * fEq d ρ u R T v) := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun γ _ ↦ by ring

theorem integrable_coord2_mul_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α β : Fin d) :
    Integrable (fun v ↦ v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) := by
  simp_rw [coord2_mul_half_norm_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun γ _ ↦
    (integrable_coord4_mul_fEq d ρ u hR hT α β γ γ).const_mul (1 / 2 : ℝ)

/-- Contracted fourth moment of `fEq` (`_main.tex:1635-1641`):
`∫ v_α v_β (‖v‖^2 / 2) f^{eq} dv = ρ u_α u_β (‖u‖^2 / 2) +`
`ρ R T (u_α u_β (D + 4) + ‖u‖^2 δ_{αβ}) / 2 + ρ (R T)^2 δ_{αβ} (D + 2) / 2`. -/
theorem integral_coord2_mul_half_norm_sq_mul_fEq (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α β : Fin d) :
    ∫ v, v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v =
      ρ * u α * u β * (‖u‖ ^ 2 / 2) +
      ρ * (R * T) * ((u α * u β * ((d : ℝ) + 4) + ‖u‖ ^ 2 * (if α = β then 1 else 0)) / 2) +
      ρ * (R * T) ^ 2 * ((if α = β then 1 else 0) * ((d : ℝ) + 2) / 2) := by
  simp_rw [coord2_mul_half_norm_sq_eq_sum]
  rw [integral_finsetSum Finset.univ fun γ _ ↦
    (integrable_coord4_mul_fEq d ρ u hR hT α β γ γ).const_mul (1 / 2 : ℝ)]
  simp_rw [integral_const_mul, integral_coord4_mul_fEq d ρ u hR hT]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    show ∑ γ : Fin d, ρ * u α * u β * u γ * u γ = ρ * u α * u β * ‖u‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ ↦ by ring,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_cyc6_diag, sum_cyc3Delta_diag]; ring

/-! ### 5. Energy-flux and second energy-flux tensor moments -/

private lemma energyFluxIntegrand_eq_sum (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) :
    energyFluxIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) = fun v ↦
      ∑ α : Fin d, (v α * energyIntegrand split (fEq d ρ u R T)
        (gEq split d ρ u R Cᵥ T) v) • EuclideanSpace.single α (1 : ℝ) := by
  ext v β; rw [energyFluxIntegrand_apply, PiLp.smul_apply, smul_eq_mul, sum_smul_single_apply]
  ring

theorem integrable_coord_mul_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) :
    Integrable (fun v ↦ v α * energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v) :=
  ((integrable_coord_mul_fEq d ρ u hR hT α).const_mul (specificNonTransEnergy d R Cᵥ T)).add
    (integrable_coord_mul_half_norm_sq_mul_fEq d ρ u hR hT α) |>.congr (Eventually.of_forall
      fun v ↦ by dsimp only; rw [Pi.add_apply, energyIntegrand_eq_of_split]; ring)

theorem integrable_energyFluxIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (energyFluxIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T)) := by
  rw [energyFluxIntegrand_eq_sum]
  exact integrable_finsetSum Finset.univ fun α _ ↦
    (integrable_coord_mul_energyIntegrand_eq split d ρ u hR Cᵥ hT α).smul_const _

/-- First energy-flux moment under split `I` or `II` (`\label{eq:Relevantmoments_q}`,
`_main.tex:1599-1610`): `∫ v_α energyIntegrand d v = u_α (E + ρ R T)`. -/
theorem integral_coord_mul_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) :
    ∫ v, v α * energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v =
      u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) := by
  rw [show (fun v ↦ v α * energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v) =
      fun v ↦ specificNonTransEnergy d R Cᵥ T * (v α * fEq d ρ u R T v) +
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v by
      ext v; rw [energyIntegrand_eq_of_split]; ring,
    integral_add ((integrable_coord_mul_fEq d ρ u hR hT α).const_mul _)
      (integrable_coord_mul_half_norm_sq_mul_fEq d ρ u hR hT α),
    integral_const_mul, integral_coord_mul_fEq d ρ u hR hT α,
    integral_coord_mul_half_norm_sq_mul_fEq d ρ u hR hT α, specificNonTransEnergy_def,
    totalEnergy_def]; ring

/-- Vector energy-flux moment under split `I` or `II` (`_main.tex:1599-1610`):
`∫ energyFluxIntegrand d v = (E + ρ R T) • u`. -/
theorem integral_energyFluxIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, energyFluxIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v =
      (totalEnergy ρ Cᵥ T u + ρ * R * T) • u := by
  rw [energyFluxIntegrand_eq_sum, integral_finsetSum Finset.univ fun α _ ↦
    (integrable_coord_mul_energyIntegrand_eq split d ρ u hR Cᵥ hT α).smul_const _]
  simp_rw [integral_smul_const, integral_coord_mul_energyIntegrand_eq split d ρ u hR Cᵥ hT]
  ext β; rw [sum_smul_single_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Split `I` energy-flux moment (`_main.tex:1601-1610`):
`∫ v_α g^{eq} dv = u_α (E + ρ R T)`. -/
theorem integral_coord_mul_gEq_totalEnergy (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (α : Fin d) :
    ∫ v, v α * gEq .totalEnergy d ρ u R Cᵥ T v = u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) := by
  simpa only [energyIntegrand_totalEnergy] using
    integral_coord_mul_energyIntegrand_eq .totalEnergy d ρ u hR Cᵥ hT α

/-- Split `II` energy-flux moment (`_main.tex:1604-1610`):
`∫ (v_α g^{eq} + v_α (‖v‖^2 / 2) f^{eq}) dv = u_α (E + ρ R T)`. -/
theorem integral_coord_mul_energyFlux_internalNonTranslational (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) :
    ∫ v, (v α * gEq .internalNonTranslational d ρ u R Cᵥ T v +
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
      u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) := by
  rw [show (fun v ↦ v α * gEq .internalNonTranslational d ρ u R Cᵥ T v +
        v α * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
      fun v ↦ v α * energyIntegrand .internalNonTranslational
        (fEq d ρ u R T) (gEq .internalNonTranslational d ρ u R Cᵥ T) v by
      ext v; rw [energyIntegrand_internalNonTranslational]; ring]
  exact integral_coord_mul_energyIntegrand_eq .internalNonTranslational d ρ u hR Cᵥ hT α

theorem integrable_coord2_mul_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) :
    Integrable (fun v ↦ v α * v β *
      energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v) :=
  ((integrable_coord2_mul_fEq d ρ u hR hT α β).const_mul (specificNonTransEnergy d R Cᵥ T)).add
    (integrable_coord2_mul_half_norm_sq_mul_fEq d ρ u hR hT α β) |>.congr (Eventually.of_forall
      fun v ↦ by dsimp only; rw [Pi.add_apply, energyIntegrand_eq_of_split]; ring)

/-- Second energy-flux tensor moment under split `I` or `II` (`\label{eq:Relevantmoments_R}`,
`_main.tex:1612-1625`):
`∫ v_α v_β energyIntegrand dv = ρ R T u_α u_β + (E + ρ R T)(u_α u_β + R T δ_{αβ})`. -/
theorem integral_coord2_mul_energyIntegrand_eq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) :
    ∫ v, v α * v β * energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v =
      ρ * R * T * u α * u β +
        (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  rw [show (fun v ↦ v α * v β * energyIntegrand split (fEq d ρ u R T) (gEq split d ρ u R Cᵥ T) v) =
      fun v ↦ specificNonTransEnergy d R Cᵥ T * (v α * v β * fEq d ρ u R T v) +
        v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v by
      ext v; rw [energyIntegrand_eq_of_split]; ring,
    integral_add ((integrable_coord2_mul_fEq d ρ u hR hT α β).const_mul _)
      (integrable_coord2_mul_half_norm_sq_mul_fEq d ρ u hR hT α β),
    integral_const_mul, integral_coord2_mul_fEq d ρ u hR hT α β,
    integral_coord2_mul_half_norm_sq_mul_fEq d ρ u hR hT α β, specificNonTransEnergy_def,
    totalEnergy_def]; ring

/-- Split `I` second energy-flux moment (`_main.tex:1614-1625`):
`∫ v_α v_β g^{eq} dv = ρ R T u_α u_β + (E + ρ R T)(u_α u_β + R T δ_{αβ})`. -/
theorem integral_coord2_mul_gEq_totalEnergy (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (α β : Fin d) :
    ∫ v, v α * v β * gEq .totalEnergy d ρ u R Cᵥ T v = ρ * R * T * u α * u β +
      (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  simpa only [energyIntegrand_totalEnergy] using
    integral_coord2_mul_energyIntegrand_eq .totalEnergy d ρ u hR Cᵥ hT α β

/-- Split `II` second energy-flux moment (`_main.tex:1617-1625`):
`∫ (v_α v_β g^{eq} + v_α v_β (‖v‖^2 / 2) f^{eq}) dv =`
`ρ R T u_α u_β + (E + ρ R T)(u_α u_β + R T δ_{αβ})`. -/
theorem integral_coord2_mul_energyFlux2_internalNonTranslational (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) :
    ∫ v, (v α * v β * gEq .internalNonTranslational d ρ u R Cᵥ T v +
        v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
      ρ * R * T * u α * u β +
        (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  rw [show (fun v ↦ v α * v β * gEq .internalNonTranslational d ρ u R Cᵥ T v +
        v α * v β * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * fEq d ρ u R T v) =
      fun v ↦ v α * v β * energyIntegrand .internalNonTranslational
        (fEq d ρ u R T) (gEq .internalNonTranslational d ρ u R Cᵥ T) v by
      ext v; rw [energyIntegrand_internalNonTranslational]; ring]
  exact integral_coord2_mul_energyIntegrand_eq .internalNonTranslational d ρ u hR Cᵥ hT α β

/-! ### 6. Explicit moments of `gEq` under internal non-translational split (`II`) -/

theorem integrable_coord_mul_gEq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) : Integrable (fun v ↦ v α * gEq split d ρ u R Cᵥ T v) := by
  cases split
  · exact (integrable_coord_mul_energyIntegrand_eq .totalEnergy d ρ u hR Cᵥ hT α).congr
      (Eventually.of_forall fun v ↦ by dsimp only; rw [energyIntegrand_totalEnergy])
  · simp_rw [gEq_internalNonTranslational]
    exact ((integrable_coord_mul_fEq d ρ u hR hT α).const_mul
      (specificNonTransEnergy d R Cᵥ T)).congr (Eventually.of_forall fun v ↦ by dsimp only; ring)

theorem integrable_coord2_mul_gEq (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) : Integrable (fun v ↦ v α * v β * gEq split d ρ u R Cᵥ T v) := by
  cases split
  · exact (integrable_coord2_mul_energyIntegrand_eq .totalEnergy d ρ u hR Cᵥ hT α β).congr
      (Eventually.of_forall fun v ↦ by dsimp only; rw [energyIntegrand_totalEnergy])
  · simp_rw [gEq_internalNonTranslational]
    exact ((integrable_coord2_mul_fEq d ρ u hR hT α β).const_mul
      (specificNonTransEnergy d R Cᵥ T)).congr (Eventually.of_forall fun v ↦ by dsimp only; ring)

/-- Zeroth moment of `g^{eq}` in split `II` (`_main.tex:1644-1651`):
`∫ g^{eq} dv = ρ (C_v T - R T D / 2)`. -/
theorem integral_gEq_internalNonTranslational (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, gEq .internalNonTranslational d ρ u R Cᵥ T v = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) := by
  simp_rw [gEq_internalNonTranslational]
  rw [integral_const_mul, integral_fEq d ρ u hR hT, specificNonTransEnergy_def]; ring

theorem integral_gEq_internalNonTranslational_eq_sub (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ v, gEq .internalNonTranslational d ρ u R Cᵥ T v =
      totalEnergy ρ Cᵥ T u - (ρ * (‖u‖ ^ 2 / 2) + ρ * (R * T) * ((d : ℝ) / 2)) := by
  rw [integral_gEq_internalNonTranslational d ρ u hR Cᵥ hT, totalEnergy_def]; ring

/-- First moment of `g^{eq}` in split `II` (`_main.tex:1653-1659`):
`∫ v_α g^{eq} dv = ρ (C_v T - R T D / 2) u_α`. -/
theorem integral_coord_mul_gEq_internalNonTranslational (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) :
    ∫ v, v α * gEq .internalNonTranslational d ρ u R Cᵥ T v =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * u α := by
  rw [show (fun v ↦ v α * gEq .internalNonTranslational d ρ u R Cᵥ T v) =
      fun v ↦ specificNonTransEnergy d R Cᵥ T * (v α * fEq d ρ u R T v) by
      ext v; rw [gEq_internalNonTranslational]; ring,
    integral_const_mul, integral_coord_mul_fEq d ρ u hR hT α, specificNonTransEnergy_def]; ring

theorem integral_coord_mul_gEq_internalNonTranslational_eq_sub (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) :
    ∫ v, v α * gEq .internalNonTranslational d ρ u R Cᵥ T v =
      u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) -
        (ρ * u α * (‖u‖ ^ 2 / 2) + ρ * (R * T) * (u α * ((d : ℝ) + 2) / 2)) := by
  rw [integral_coord_mul_gEq_internalNonTranslational d ρ u hR Cᵥ hT α, totalEnergy_def]; ring

/-- Second moment of `g^{eq}` in split `II` (`_main.tex:1661-1671`):
`∫ v_α v_β g^{eq} dv = ρ (C_v T - R T D / 2) (u_α u_β + R T δ_{αβ})`. -/
theorem integral_coord2_mul_gEq_internalNonTranslational (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) :
    ∫ v, v α * v β * gEq .internalNonTranslational d ρ u R Cᵥ T v =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  rw [show (fun v ↦ v α * v β * gEq .internalNonTranslational d ρ u R Cᵥ T v) =
      fun v ↦ specificNonTransEnergy d R Cᵥ T * (v α * v β * fEq d ρ u R T v) by
      ext v; rw [gEq_internalNonTranslational]; ring,
    integral_const_mul, integral_coord2_mul_fEq d ρ u hR hT α β, specificNonTransEnergy_def]; ring

theorem integral_coord2_mul_gEq_internalNonTranslational_eq_sub (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) :
    ∫ v, v α * v β * gEq .internalNonTranslational d ρ u R Cᵥ T v =
      (ρ * R * T * u α * u β +
        (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0))) -
      (ρ * u α * u β * (‖u‖ ^ 2 / 2) +
        ρ * (R * T) * ((u α * u β * ((d : ℝ) + 4) + ‖u‖ ^ 2 * (if α = β then 1 else 0)) / 2) +
        ρ * (R * T) ^ 2 * ((if α = β then 1 else 0) * ((d : ℝ) + 2) / 2)) := by
  rw [integral_coord2_mul_gEq_internalNonTranslational d ρ u hR Cᵥ hT α β, totalEnergy_def]; ring

/-! ### 7. Moment-generating differential operator `𝒪_α` -/

/-- Moment-generating operator `𝒪_α A(u) = R T ∂_{u_α} A(u) + u_α A(u)`
(`_main.tex:1673-1676`). -/
def genMomentOp {d : ℕ} (α : Fin d) (R T : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R * T * fderiv ℝ A u (EuclideanSpace.single α (1 : ℝ)) + u α * A u

theorem genMomentOp_def {d : ℕ} (α : Fin d) (R T : ℝ) (A : EuclideanSpace ℝ (Fin d) → ℝ) :
    genMomentOp α R T A = fun u ↦
      R * T * fderiv ℝ A u (EuclideanSpace.single α (1 : ℝ)) + u α * A u := by ext u; rfl

@[simp, grind =]
theorem genMomentOp_apply {d : ℕ} (α : Fin d) (R T : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp α R T A u =
      R * T * fderiv ℝ A u (EuclideanSpace.single α (1 : ℝ)) + u α * A u :=
  genMomentOp.eq_1 α R T A u

private lemma differentiableAt_coord {d : ℕ} (α : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x α) u :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).differentiableAt

private lemma fderiv_coord {d : ℕ} (α β : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x α) u (EuclideanSpace.single β (1 : ℝ)) =
      if α = β then 1 else 0 := by
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ x α) = PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) α from rfl,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) α).hasFDerivAt.fderiv]
  simp [PiLp.proj_apply, EuclideanSpace.single]

/-- Generating operator identity on the Maxwell--Boltzmann equilibrium:
`𝒪_α f^{eq}(v) = v_α f^{eq}(v)` for `R T ≠ 0`. -/
theorem genMomentOp_fEq {d : ℕ} (α : Fin d) (ρ : ℝ) {R T : ℝ} (hRT : R * T ≠ 0)
    (u v : EuclideanSpace ℝ (Fin d)) :
    genMomentOp α R T (fun u' ↦ fEq d ρ u' R T v) u = v α * fEq d ρ u R T v := by
  have hsub : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin d) ↦ v - u')
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u :=
    ((hasFDerivAt_const (𝕜 := ℝ) v u).sub (hasFDerivAt_id (𝕜 := ℝ) u)).congr_fderiv
      (by ext x; simp)
  have hexp_arg : HasFDerivAt (fun u' : EuclideanSpace ℝ (Fin d) ↦ -‖v - u'‖ ^ 2 / (2 * (R * T)))
      ((-(2 * (R * T))⁻¹) • ((2 • innerSL ℝ (v - u)).comp
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) u :=
    (hsub.norm_sq.neg.mul_const ((2 * (R * T))⁻¹)).congr_fderiv (by ext x; simp; ring)
  set c : ℝ := ρ / (2 * Real.pi * (R * T)) ^ ((d : ℝ) / 2)
  have hf : HasFDerivAt (fun u' ↦ fEq d ρ u' R T v)
      (c • (Real.exp (-‖v - u‖ ^ 2 / (2 * (R * T))) • ((-(2 * (R * T))⁻¹) •
        ((2 • innerSL ℝ (v - u)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))))) u := by
    simpa only [fEq_apply, KineticTransport.maxwellian_apply, c] using hexp_arg.exp.const_mul c
  rw [genMomentOp_apply, hf.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply, map_neg, EuclideanSpace.inner_single_right, conj_trivial,
    PiLp.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, one_mul, mul_neg]
  rw [fEq_apply, KineticTransport.maxwellian_apply]
  have hR0 : R ≠ 0 := left_ne_zero_of_mul hRT
  have hT0 : T ≠ 0 := right_ne_zero_of_mul hRT
  dsimp only [c]; field_simp; ring

theorem genMomentOp_const {d : ℕ} (α : Fin d) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp α R T (fun _ ↦ ρ) u = ρ * u α := by
  rw [genMomentOp_apply, fderiv_const_apply, zero_apply, mul_zero, zero_add, mul_comm]

theorem genMomentOp_firstMom {d : ℕ} (α β : Fin d) (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp β R T (genMomentOp α R T (fun _ ↦ ρ)) u =
      ρ * u α * u β + ρ * R * T * (if α = β then 1 else 0) := by
  rw [genMomentOp_apply, show genMomentOp α R T (fun _ ↦ ρ) = fun x ↦ ρ * x α from
      funext fun x ↦ genMomentOp_const α R T ρ x,
    fderiv_const_mul (differentiableAt_coord α u) ρ, smul_apply, smul_eq_mul, fderiv_coord]; ring

theorem genMomentOp_secondMom {d : ℕ} (α β γ : Fin d) (R T ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp γ R T (genMomentOp β R T (genMomentOp α R T (fun _ ↦ ρ))) u =
      ρ * u α * u β * u γ + ρ * R * T * cyc3 u α β γ := by
  rw [genMomentOp_apply, show genMomentOp β R T (genMomentOp α R T (fun _ ↦ ρ)) = fun x ↦
      (ρ * x α) * x β + ρ * R * T * (if α = β then 1 else 0) from
      funext fun x ↦ by rw [genMomentOp_firstMom, mul_assoc],
    fderiv_add_const,
    fderiv_fun_mul ((differentiableAt_coord α u).const_mul ρ) (differentiableAt_coord β u),
    fderiv_const_mul (differentiableAt_coord α u) ρ, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, fderiv_coord, fderiv_coord, cyc3_apply]
  simp only [eq_comm (a := γ) (b := α)]; ring

private lemma fderiv_cyc3 {d : ℕ} (α β γ δ : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ cyc3 x α β γ) u (EuclideanSpace.single δ (1 : ℝ)) = cyc3Delta α β γ δ := by
  have h1 := (differentiableAt_coord α u).const_mul (if β = γ then (1 : ℝ) else 0)
  have h2 := (differentiableAt_coord β u).const_mul (if γ = α then (1 : ℝ) else 0)
  have h3 := (differentiableAt_coord γ u).const_mul (if α = β then (1 : ℝ) else 0)
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ cyc3 x α β γ) = fun x ↦
      ((if β = γ then (1 : ℝ) else 0) * x α + (if γ = α then (1 : ℝ) else 0) * x β) +
      (if α = β then (1 : ℝ) else 0) * x γ by ext x; rw [cyc3_apply]; ring,
    fderiv_fun_add (h1.fun_add h2) h3, fderiv_fun_add h1 h2,
    fderiv_const_mul (differentiableAt_coord α u), fderiv_const_mul (differentiableAt_coord β u),
    fderiv_const_mul (differentiableAt_coord γ u)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_coord, cyc3Delta_apply,
    eq_comm (a := γ) (b := α)]; ring

theorem genMomentOp_thirdMom {d : ℕ} (α β γ δ : Fin d) (R T ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp δ R T (genMomentOp γ R T (genMomentOp β R T (genMomentOp α R T (fun _ ↦ ρ)))) u =
      ρ * u α * u β * u γ * u δ + ρ * R * T * cyc6 u α β γ δ +
        ρ * (R * T) ^ 2 * cyc3Delta α β γ δ := by
  have h1a := ((differentiableAt_coord α u).const_mul ρ).fun_mul (differentiableAt_coord β u)
  have hc3 : DifferentiableAt ℝ (fun x ↦ cyc3 x α β γ) u := by
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ cyc3 x α β γ) = fun x ↦
        ((if β = γ then (1 : ℝ) else 0) * x α + (if γ = α then (1 : ℝ) else 0) * x β) +
        (if α = β then (1 : ℝ) else 0) * x γ by ext x; rw [cyc3_apply]; ring]
    exact (((differentiableAt_coord α u).const_mul _).fun_add
      ((differentiableAt_coord β u).const_mul _)).fun_add ((differentiableAt_coord γ u).const_mul _)
  rw [genMomentOp_apply,
    show genMomentOp γ R T (genMomentOp β R T (genMomentOp α R T (fun _ ↦ ρ))) = fun x ↦
      ((ρ * x α) * x β) * x γ + (ρ * R * T) * cyc3 x α β γ from
      funext fun x ↦ by rw [genMomentOp_secondMom],
    fderiv_fun_add (h1a.fun_mul (differentiableAt_coord γ u)) (hc3.const_mul (ρ * R * T)),
    fderiv_fun_mul h1a (differentiableAt_coord γ u),
    fderiv_fun_mul ((differentiableAt_coord α u).const_mul ρ) (differentiableAt_coord β u),
    fderiv_const_mul (differentiableAt_coord α u) ρ, fderiv_const_mul hc3 (ρ * R * T),
    add_apply, smul_apply, fderiv_cyc3]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_coord, cyc3_apply, cyc6_apply,
    eq_comm (a := γ) (b := α)]; ring

private lemma hasFDerivAt_totalEnergy {d : ℕ} (ρ Cᵥ T : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (totalEnergy (d := d) ρ Cᵥ T) (ρ • ((1 / 2 : ℝ) • ((2 • innerSL ℝ u).comp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))))) u := by
  rw [show totalEnergy (d := d) ρ Cᵥ T = fun x ↦ ρ * (Cᵥ * T + (1 / 2 : ℝ) * ‖x‖ ^ 2) from
    funext fun x ↦ totalEnergy_def ρ Cᵥ T x]
  exact (((hasFDerivAt_const (𝕜 := ℝ) (Cᵥ * T) u).add
    ((hasFDerivAt_id (𝕜 := ℝ) u).norm_sq.const_mul (1 / 2 : ℝ))).const_mul ρ).congr_fderiv
    (by ext x; simp)

private lemma fderiv_totalEnergy {d : ℕ} (α : Fin d) (ρ Cᵥ T : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (totalEnergy ρ Cᵥ T) u (EuclideanSpace.single α (1 : ℝ)) = ρ * u α := by
  rw [(hasFDerivAt_totalEnergy ρ Cᵥ T u).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]; ring

/-- Generating operator applied once to `totalEnergy` yields the first energy-flux moment
(`_main.tex:1673-1677`): `𝒪_α E = u_α (E + ρ R T)`. -/
theorem genMomentOp_totalEnergy {d : ℕ} (α : Fin d) (R T ρ Cᵥ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp α R T (totalEnergy ρ Cᵥ T) u = u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) := by
  rw [genMomentOp_apply, fderiv_totalEnergy, totalEnergy_def]; ring

/-- Generating operator applied twice to `totalEnergy` yields the second energy-flux moment
(`_main.tex:1673-1677`): `𝒪_β (𝒪_α E) = ρ R T u_α u_β + (E + ρ R T)(u_α u_β + R T δ_{αβ})`. -/
theorem genMomentOp_energyFlux {d : ℕ} (α β : Fin d) (R T ρ Cᵥ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    genMomentOp β R T (genMomentOp α R T (totalEnergy ρ Cᵥ T)) u =
      ρ * R * T * u α * u β +
        (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  have hE : DifferentiableAt ℝ (fun x ↦ totalEnergy (d := d) ρ Cᵥ T x + ρ * R * T) u :=
    (hasFDerivAt_totalEnergy ρ Cᵥ T u).differentiableAt.add_const (ρ * R * T)
  rw [genMomentOp_apply, show genMomentOp α R T (totalEnergy ρ Cᵥ T) =
      fun x ↦ x α * (totalEnergy ρ Cᵥ T x + ρ * R * T) from
      funext fun x ↦ genMomentOp_totalEnergy α R T ρ Cᵥ x,
    fderiv_fun_mul (differentiableAt_coord α u) hE, fderiv_add_const]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_totalEnergy, fderiv_coord, totalEnergy_def]
  ring

end Papers.arxiv_2510_04197
