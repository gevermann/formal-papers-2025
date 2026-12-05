module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01015.CAPAndComparison
public import Papers.arxiv_2509_01015.ExactDiscriminants
public import Papers.arxiv_2509_01015.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2509_01015.JumpPointDiscriminant

/-!
# Exact Boyd–Mossinghoff Integrals and Numerical Enclosures for Section 3.3 Examples

Formalization of the exact Boyd–Mossinghoff / MBM integral evaluations, exact `arctan`
identities, and certified numerical enclosures for the three examples in Section 3.3
(lines 861–876) of Dragan Stankov's *Approximation of the number of nonunimodular zeros of a
self-reciprocal polynomial* (`arXiv:2509.01015`), all proved under standard Lean axioms:

* **Example 1 (`P^×_{2,3}`)**: exact external root counts at `x = ±1`, evaluation
  `bmIntegral P23InvC = arccos(3 / 4) / π = arctan(3√7) / (2π) = limitRatio P23InvC`, and
  separation `bmIntegral P23C ≠ limitRatio P23InvC`.
* **Example 2 (`P^×_{3,1}`)**: exact external root counts at `x ∈ {1, i, -1}` (combining IVT
  unimodular root bounds and a Rouché external-root ball), exact MBM evaluation
  `bmIntegral P31InvC = jump31First + jump31Second`, exact `arctan` identity, and certified
  enclosure `0.368 < bmIntegral P31InvC < 0.369`.
* **Example 3 (`P^×_{3,2}`)**: exact external root counts at `x ∈ {i, -1}`, exact MBM evaluation
  `bmIntegral P32InvC = (4 / 5) * jump32`, exact `arctan` identity, and certified enclosure
  `0.345 < bmIntegral P32InvC < 0.346`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 3.3, lines 861–862: `externalRootCountAt_P23InvC_one`,
    `externalRootCountAt_P23InvC_neg_one`, `bmIntegral_P23InvC`, `bmIntegral_P23InvC_eq_arctan`,
    `bmIntegral_P23InvC_eq_limitRatio`, `bmIntegral_P23C_ne_limitRatio_P23InvC`.
  * Section 3.3, lines 864–869: `externalRootCountAt_P31InvC_one`,
    `externalRootCountAt_P31InvC_I`, `externalRootCountAt_P31InvC_neg_one`, `bmIntegral_P31InvC`,
    `bmIntegral_P31InvC_eq_arctan`, `bmIntegral_P31InvC_bounds`.
  * Section 3.3, lines 871–876: `externalRootCountAt_P32InvC_I`,
    `externalRootCountAt_P32InvC_neg_one`, `bmIntegral_P32InvC`, `bmIntegral_P32InvC_eq_arctan`,
    `bmIntegral_P32InvC_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Finset Metric Polynomial Set

section SharedHelpers

private lemma map_ofReal_map_intCast (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.map Complex.ofRealHom (MvPolynomial.map (Int.castRingHom ℝ) P) =
      MvPolynomial.map (Int.castRingHom ℂ) P := by
  rw [MvPolynomial.map_map]
  have h : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [h]

private lemma map_ofReal_P23InvR : MvPolynomial.map Complex.ofRealHom P23InvR = P23InvC := by
  rw [P23InvR_def, P23InvC_def]; exact map_ofReal_map_intCast P23Inv

private lemma map_ofReal_P31InvR : MvPolynomial.map Complex.ofRealHom P31InvR = P31InvC := by
  rw [P31InvR_def, P31InvC_def]; exact map_ofReal_map_intCast P31Inv

private lemma map_ofReal_P32InvR : MvPolynomial.map Complex.ofRealHom P32InvR = P32InvC := by
  rw [P32InvR_def, P32InvC_def]; exact map_ofReal_map_intCast P32Inv

private lemma unitCircleParam_quarter : unitCircleParam (1 / 4) = Complex.I := by
  rw [unitCircleParam_def, show (2 : ℂ) * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) =
    (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

private lemma unitCircleParam_half : unitCircleParam (1 / 2) = -1 := by
  rw [unitCircleParam_def, show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma norm_lt_of_normSq_lt {z : ℂ} {M : ℝ} (hM : 0 < M)
    (h : Complex.normSq z < M ^ 2) : ‖z‖ < M := by
  rw [Complex.norm_def, Real.sqrt_lt' hM]; exact h

private lemma lt_norm_of_lt_normSq {z : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : M ^ 2 < Complex.normSq z) : M < ‖z‖ := by
  rw [Complex.norm_def, Real.lt_sqrt hM]; exact h

private lemma externalRootCount_X_sub_C_of_one_lt {α : ℂ} (h : 1 < ‖α‖) :
    externalRootCount (X - C α) = 1 := by
  rw [externalRootCount_def, Polynomial.roots_X_sub_C]
  change @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) (α ::ₘ 0) = 1
  rw [Multiset.countP_cons_of_pos (p := fun z : ℂ ↦ 1 < ‖z‖) _ h, Multiset.countP_zero]

private lemma externalRootCount_X_sub_C_of_le_one {α : ℂ} (h : ‖α‖ ≤ 1) :
    externalRootCount (X - C α) = 0 := by
  rw [externalRootCount_def, Polynomial.roots_X_sub_C]
  change @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) (α ::ₘ 0) = 0
  rw [Multiset.countP_cons_of_neg (p := fun z : ℂ ↦ 1 < ‖z‖) _ (not_lt.mpr h),
    Multiset.countP_zero]

private lemma externalRootCount_eq_zero_of_forall_norm_eq_one {Q : ℂ[X]} (hQ : Q ≠ 0)
    (h : ∀ y : ℂ, Q.IsRoot y → ‖y‖ = 1) : externalRootCount Q = 0 := by
  classical
  rw [externalRootCount_eq_sum_rootMultiplicity]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  obtain ⟨hzr, hgt⟩ := Finset.mem_filter.mp hz
  linarith [h z ((Polynomial.mem_roots hQ).mp (Multiset.mem_toFinset.mp hzr))]

private lemma card_le_unimodularRootCount {Q : ℂ[X]} (hQ : Q ≠ 0) {S : Finset ℂ}
    (hS : ∀ z ∈ S, Q.IsRoot z ∧ ‖z‖ = 1) :
    S.card ≤ unimodularRootCount Q := by
  classical
  rw [unimodularRootCount_eq_sum_rootMultiplicity]
  have hsub : S ⊆ Q.roots.toFinset.filter (fun z ↦ ‖z‖ = 1) := fun z hz ↦ by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hQ]; exact hS z hz
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ z ∈ S, Q.rootMultiplicity z := Finset.sum_le_sum fun z hz ↦
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQ).mpr (hS z hz).1)
    _ ≤ ∑ z ∈ Q.roots.toFinset with ‖z‖ = 1, Q.rootMultiplicity z :=
        Finset.sum_le_sum_of_subset hsub

private lemma exp_I_mul_ne_of_lt_of_mem_Ioo {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Set.Ioo 0 Real.pi)
    (h2 : θ₂ ∈ Set.Ioo 0 Real.pi) (hlt : θ₁ < θ₂) :
    Complex.exp (Complex.I * θ₁) ≠ Complex.exp (Complex.I * θ₂) := fun heq ↦ by
  have hre := congr_arg Complex.re heq
  rw [mul_comm Complex.I (θ₁ : ℂ), mul_comm Complex.I (θ₂ : ℂ),
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
  exact hlt.ne (Real.strictAntiOn_cos.injOn ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ hre)

private lemma externalRootCountAt_eq_of_left_endpoint
    {P : MvPolynomial (Fin 2) ℝ} (hrec : IsBivarReciprocal P) {a b : ℝ} (hab : a < b)
    (hlc : (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff = X ^ 2)
    (hdisc_a : (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam a) ≠ 0)
    (hdisc_oo : ∀ t ∈ Set.Ioo a b,
      (discY (MvPolynomial.map Complex.ofRealHom P)).eval (unitCircleParam t) ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam t) =
      externalRootCountAt (MvPolynomial.map Complex.ofRealHom P) (unitCircleParam a) := by
  have hlc_all : ∀ s : ℝ,
      (toPolyY (MvPolynomial.map Complex.ofRealHom P)).leadingCoeff.eval (unitCircleParam s) ≠ 0 :=
    fun s ↦ by rw [hlc, Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero 2 (by simp)
  have hev := eventually_externalRootCountAt_eq_of_discY_ne_zero hrec (hlc_all a) hdisc_a
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set s : ℝ := a + min (ε / 2) ((b - a) / 2)
  have hs_oo : s ∈ Set.Ioo a b :=
    ⟨by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))],
     by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩
  have hs_dist : dist s a < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_oo.1)]
    linarith [min_le_left (ε / 2) ((b - a) / 2)]
  exact (externalRootCountAt_eq_on_Ioo_of_discY_ne_zero hrec (fun x _ ↦ hlc_all x) hdisc_oo
    ht hs_oo).trans (hball hs_dist)

private lemma strictMono_fin4 {a b : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : b < 1) :
    StrictMono (![0, a, b, 1] : Fin 4 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma strictMono_fin6 {a b c d : ℝ} (h0 : 0 < a) (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < 1) :
    StrictMono (![0, a, b, c, d, 1] : Fin 6 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma arccos_eq_arctan_of_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Real.arccos u = Real.arctan (Real.sqrt (1 - u ^ 2) / u) := by
  have hlt : Real.arccos u < Real.pi / 2 := by
    rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) h0 h1.le
  have htan : Real.tan (Real.arccos u) = Real.sqrt (1 - u ^ 2) / u := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arccos, Real.cos_arccos (by linarith) h1.le]
  rw [← htan, Real.arctan_tan (by linarith [Real.arccos_nonneg u, Real.pi_pos]) hlt]

private lemma arccos_eq_arctan_add_pi_of_neg {u : ℝ} (h0 : -1 < u) (h1 : u < 0) :
    Real.arccos u = Real.arctan (Real.sqrt (1 - u ^ 2) / u) + Real.pi := by
  have hpos := arccos_eq_arctan_of_pos (u := -u) (by linarith) (by linarith)
  rw [neg_sq, div_neg, Real.arctan_neg, Real.arccos_neg] at hpos
  linarith

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t).deriv]; exact hf' t (le_of_lt (by simpa using ht)))
  exact le_trans hf0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (fun t ↦ (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub
      (by simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
        (hasDerivAt_pow 3 t).div_const 6)))
    (by simp) (fun t _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]) hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        simpa [show (4 : ℝ) * t ^ 3 / 24 = t ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 t).div_const 24
      refine ((((hasDerivAt_const t (1 : ℝ)).sub h1).add h2).sub
        (Real.hasDerivAt_cos t)).congr_deriv ?_; ring)
    (by simp) (fun t ht ↦ by linarith [sin_ge_taylor3 ht]) hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 t).div_const 6
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
        simpa [show (5 : ℝ) * t ^ 4 / 120 = t ^ 4 / 24 by ring] using
          (hasDerivAt_pow 5 t).div_const 120
      exact (((hasDerivAt_id t).sub h1).add h2).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht ↦ by linarith [cos_le_taylor4 ht]) hx
  linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        simpa [show (4 : ℝ) * t ^ 3 / 24 = t ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 t).div_const 24
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 720) (t ^ 5 / 120) t := by
        simpa [show (6 : ℝ) * t ^ 5 / 720 = t ^ 5 / 120 by ring] using
          (hasDerivAt_pow 6 t).div_const 720
      refine ((Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub h1).add h2).sub h3)).congr_deriv ?_; ring)
    (by simp) (fun t ht ↦ by linarith [sin_le_taylor5 ht]) hx
  linarith

end SharedHelpers

section ExampleP23Inv

private lemma externalRootCount_quad_unit_of_abs_le_two {c : ℝ} (hc : |c| ≤ 2) :
    externalRootCount (X ^ 2 + C (c : ℂ) * X + 1) = 0 := by
  have hsq : c ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (by simpa using hc : |c| ≤ |2|); linarith
  set b : ℝ := Real.sqrt (4 - c ^ 2) / 2
  set w₁ : ℂ := ((-c / 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I
  set w₂ : ℂ := ((-c / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I
  have hb_sq : b ^ 2 = (4 - c ^ 2) / 4 := by
    simp only [b, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 4 - c ^ 2)]; ring
  have hfac : X ^ 2 + C (c : ℂ) * X + 1 = (X - C w₁) * (X - C w₂) := by
    apply Polynomial.funext; intro y
    have hprod : w₁ * w₂ = 1 := by
      have hre : (-c / 2) ^ 2 + b ^ 2 = 1 := by rw [hb_sq]; ring
      have hC : ((-c / 2 : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hre
      calc w₁ * w₂ = ((-c / 2 : ℝ) : ℂ) ^ 2 - ((b : ℂ) * Complex.I) ^ 2 := by ring
        _ = ((-c / 2 : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
        _ = 1 := hC
    have hsum : w₁ + w₂ = -(c : ℂ) := by simp only [w₁, w₂]; push_cast; ring
    have hquad : (y - w₁) * (y - w₂) = y ^ 2 - (w₁ + w₂) * y + w₁ * w₂ := by ring
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, hquad, hsum, hprod]
    ring
  have hw₁ : ‖w₁‖ = 1 := by
    have hns : Complex.normSq w₁ = 1 := by
      simp only [w₁, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
      nlinarith [hb_sq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hw₂ : ‖w₂‖ = 1 := by
    have hns : Complex.normSq w₂ = 1 := by
      simp only [w₂, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im]
      nlinarith [hb_sq]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  rw [hfac, externalRootCount_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    externalRootCount_X_sub_C_of_le_one hw₁.le, externalRootCount_X_sub_C_of_le_one hw₂.le]

private lemma externalRootCount_quad_unit_of_two_lt {c : ℝ} (hc : 2 < c) :
    externalRootCount (X ^ 2 + C (c : ℂ) * X + 1) = 1 := by
  set d : ℝ := Real.sqrt (c ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd_sq : d ^ 2 = c ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set r₁ : ℝ := (-c - d) / 2
  set r₂ : ℝ := (-c + d) / 2
  have hfac : X ^ 2 + C (c : ℂ) * X + 1 = (X - C (r₁ : ℂ)) * (X - C (r₂ : ℂ)) := by
    apply Polynomial.funext; intro y
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = -(c : ℂ) := by
      have : r₁ + r₂ = -c := by simp only [r₁, r₂]; ring
      exact_mod_cast this
    have hprod : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by
      have : r₁ * r₂ = 1 := by simp only [r₁, r₂]; nlinarith
      exact_mod_cast this
    have hquad : (y - (r₁ : ℂ)) * (y - (r₂ : ℂ)) =
        y ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * y + (r₁ : ℂ) * (r₂ : ℂ) := by ring
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, hquad, hsum, hprod]
    ring
  have hr₁_lt : r₁ < -1 := by simp only [r₁]; linarith
  have hr_prod : r₁ * r₂ = 1 := by simp only [r₁, r₂]; nlinarith
  have hr₂_neg : r₂ < 0 := by nlinarith
  have hr₂_gt : -1 < r₂ := by nlinarith
  have hn₁ : 1 < ‖(r₁ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  have hn₂ : ‖(r₂ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr₂_neg]; linarith
  rw [hfac, externalRootCount_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    externalRootCount_X_sub_C_of_one_lt hn₁, externalRootCount_X_sub_C_of_le_one hn₂]

/-- At `x = 1`, `P^×_{2,3}(1, y) = y^4 + 2y^3 + y^2 + 2y + 1` has exactly one external root. -/
theorem externalRootCountAt_P23InvC_one : externalRootCountAt P23InvC 1 = 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hfac : evalX P23InvC 1 =
      (X ^ 2 + C ((1 - Real.sqrt 2 : ℝ) : ℂ) * X + 1) *
        (X ^ 2 + C ((1 + Real.sqrt 2 : ℝ) : ℂ) * X + 1) := by
    apply Polynomial.funext; intro y
    rw [eval_evalX, eval_P23InvC]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast; linear_combination y ^ 2 * hsq
  have hne₁ : (X ^ 2 + C ((1 - Real.sqrt 2 : ℝ) : ℂ) * X + 1 : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congr_arg (Polynomial.eval 0) h; simp at this
  have hne₂ : (X ^ 2 + C ((1 + Real.sqrt 2 : ℝ) : ℂ) * X + 1 : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congr_arg (Polynomial.eval 0) h; simp at this
  rw [externalRootCountAt_def, hfac, externalRootCount_mul hne₁ hne₂,
    externalRootCount_quad_unit_of_abs_le_two (abs_le.mpr ⟨by linarith, by linarith⟩),
    externalRootCount_quad_unit_of_two_lt (by linarith)]

/-- At `x = -1`, `P^×_{2,3}(-1, y) = y^4 - y^2 + 1` has only unimodular roots, so `ν(-1) = 0`. -/
theorem externalRootCountAt_P23InvC_neg_one : externalRootCountAt P23InvC (-1) = 0 := by
  rw [externalRootCountAt_def]
  have hne : evalX P23InvC (-1) ≠ 0 := fun h ↦ by
    have := congr_arg (Polynomial.eval 0) h; rw [eval_evalX, eval_P23InvC] at this; norm_num at this
  refine externalRootCount_eq_zero_of_forall_norm_eq_one hne fun y hy ↦ ?_
  rw [Polynomial.IsRoot.def, eval_evalX, eval_P23InvC] at hy
  have hy6 : y ^ 6 = -1 := by linear_combination (y ^ 2 + 1) * hy
  have hnorm6 : ‖y‖ ^ 6 = 1 ^ 6 := by rw [← norm_pow, hy6, norm_neg, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg y) zero_le_one (by norm_num : 6 ≠ 0)).mp hnorm6

/-- Exact evaluation of the Boyd–Mossinghoff integral for `P^×_{2,3}`:
`bmIntegral P23InvC = arccos(3 / 4) / π`. -/
theorem bmIntegral_P23InvC : bmIntegral P23InvC = Real.arccos (3 / 4) / Real.pi := by
  set t₁ : ℝ := Real.arccos (3 / 4) / Real.pi
  obtain ⟨ht₁_lo, ht₁_hi⟩ := arccos_three_fourths_div_pi_bounds
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₁_half : t₁ < 1 / 2 := by linarith
  have hdisc0 : (discY P23InvC).eval (unitCircleParam 0) ≠ 0 := fun h0 ↦ by
    rw [discY_P23InvC_eval_unitCircleParam_eq_zero_iff ⟨le_rfl, zero_lt_one⟩] at h0
    rcases h0 with h | h <;> linarith
  have h0 : ∀ t ∈ Set.Ioo 0 t₁, externalRootCountAt P23InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    have h := externalRootCountAt_eq_of_left_endpoint isBivarReciprocal_P23InvR ht₁_pos
      (map_ofReal_P23InvR.symm ▸ leadingCoeff_toPolyY_P23InvC)
      (map_ofReal_P23InvR.symm ▸ hdisc0)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P23InvR,
          discY_P23InvC_eval_unitCircleParam_eq_zero_iff ⟨hs.1.le, by linarith [hs.2]⟩] at h0
        rcases h0 with he | he <;> linarith [hs.1, hs.2]) ht
    rw [map_ofReal_P23InvR, unitCircleParam_zero, externalRootCountAt_P23InvC_one] at h
    exact h
  have h1 : ∀ t ∈ Set.Ioo t₁ (1 - t₁),
      externalRootCountAt P23InvC (unitCircleParam t) = 0 := fun t ht ↦ by
    have h := externalRootCountAt_eq_on_Ioo_of_discY_ne_zero isBivarReciprocal_P23InvR
      (fun s _ ↦ by
        rw [map_ofReal_P23InvR, leadingCoeff_toPolyY_P23InvC, Polynomial.eval_pow,
          Polynomial.eval_X]
        exact pow_ne_zero 2 (unitCircleParam_ne_zero s))
      (fun s hs h0 ↦ by
        rw [map_ofReal_P23InvR,
          discY_P23InvC_eval_unitCircleParam_eq_zero_iff ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          at h0
        rcases h0 with he | he <;> linarith [hs.1, hs.2]) ht
      (t₂ := 1 / 2) ⟨by linarith, by linarith⟩
    rw [map_ofReal_P23InvR, unitCircleParam_half, externalRootCountAt_P23InvC_neg_one] at h
    exact h
  have h2 : ∀ t ∈ Set.Ioo (1 - t₁) 1,
      externalRootCountAt P23InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    rw [← map_ofReal_P23InvR, ← externalRootCountAt_unitCircleParam_one_sub P23InvR t,
      map_ofReal_P23InvR]
    exact h0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let τ : Fin 4 → ℝ := ![0, t₁, 1 - t₁, 1]
  have hconst : ∀ i : Fin 3, ∀ t ∈ Set.Ioo (τ i.castSucc) (τ i.succ),
      externalRootCountAt P23InvC (unitCircleParam t) =
        externalRootCountAt P23InvC (unitCircleParam ((τ i.castSucc + τ i.succ) / 2)) := by
    intro i t ht
    fin_cases i
    · change t ∈ Set.Ioo 0 t₁ at ht
      change externalRootCountAt P23InvC (unitCircleParam t) =
        externalRootCountAt P23InvC (unitCircleParam ((0 + t₁) / 2))
      rw [h0 t ht, h0 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo t₁ (1 - t₁) at ht
      change externalRootCountAt P23InvC (unitCircleParam t) =
        externalRootCountAt P23InvC (unitCircleParam ((t₁ + (1 - t₁)) / 2))
      rw [h1 t ht, h1 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo (1 - t₁) 1 at ht
      change externalRootCountAt P23InvC (unitCircleParam t) =
        externalRootCountAt P23InvC (unitCircleParam ((1 - t₁ + 1) / 2))
      rw [h2 t ht, h2 _ ⟨by linarith, by linarith⟩]
  rw [bmIntegral_eq_mbmSum P23InvC (strictMono_fin4 ht₁_pos (by linarith) (by linarith))
    rfl rfl hconst, natDegree_toPolyY_P23InvC, Fin.sum_univ_three]
  change (2 / ((4 : ℕ) : ℝ)) *
      ((t₁ - 0) * (externalRootCountAt P23InvC (unitCircleParam ((0 + t₁) / 2)) : ℝ) +
        (1 - t₁ - t₁) * (externalRootCountAt P23InvC (unitCircleParam ((t₁ + (1 - t₁)) / 2)) : ℝ) +
        (1 - (1 - t₁)) * (externalRootCountAt P23InvC (unitCircleParam ((1 - t₁ + 1) / 2)) : ℝ)) =
    t₁
  rw [h0 _ ⟨by linarith, by linarith⟩, h1 _ ⟨by linarith, by linarith⟩,
    h2 _ ⟨by linarith, by linarith⟩]
  norm_num; ring

/-- Exact `arctan` form of the Boyd–Mossinghoff integral for `P^×_{2,3}`:
`bmIntegral P23InvC = arctan(3√7) / (2π)`. -/
theorem bmIntegral_P23InvC_eq_arctan :
    bmIntegral P23InvC = Real.arctan (3 * Real.sqrt 7) / (2 * Real.pi) := by
  rw [bmIntegral_P23InvC, arctan_three_sqrt_seven_div_two_pi]

/-- Agreement of the Boyd–Mossinghoff integral and exact limit ratio for `P^×_{2,3}`. -/
theorem bmIntegral_P23InvC_eq_limitRatio : bmIntegral P23InvC = limitRatio P23InvC := by
  rw [bmIntegral_P23InvC, limitRatio_P23InvC]

/-- Switching variables changes the Boyd–Mossinghoff integral / limit ratio:
`bmIntegral P23C ≠ limitRatio P23InvC`. -/
theorem bmIntegral_P23C_ne_limitRatio_P23InvC : bmIntegral P23C ≠ limitRatio P23InvC := by
  rw [limitRatio_P23InvC]; exact bmIntegral_P23C_ne_arccos_three_fourths_div_pi

end ExampleP23Inv

section ExampleP31Inv

private lemma evalX_P31InvC (x : ℂ) :
    evalX P31InvC x =
      C (x ^ 2) * X ^ 4 + C (x ^ 2) * X ^ 3 + C (x ^ 2 + x + 1) * X ^ 2 + X + 1 := by
  rw [evalX_def, P31InvC_def, ← map_toPolyY, toPolyY_P31Inv]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]

/-- At `x = 1`, `P^×_{3,1}(1, y) = y^4 + y^3 + 3y^2 + y + 1` has `2` external roots. -/
theorem externalRootCountAt_P31InvC_one : externalRootCountAt P31InvC 1 = 2 := by
  set Q : ℂ[X] := evalX P31InvC 1
  have hQeq : Q = X ^ 4 + X ^ 3 + C 3 * X ^ 2 + X + 1 := by
    simp only [Q, evalX_P31InvC]; norm_num
  have hdeg : Q.natDegree = 4 := by rw [hQeq]; compute_degree!
  have hQ0 : Q.eval 0 ≠ 0 := by rw [hQeq]; simp
  have hQne : Q ≠ 0 := fun h ↦ hQ0 (by rw [h, Polynomial.eval_zero])
  have hIO : internalRootCount Q = externalRootCount Q := by
    have h := internalRootCount_evalX_eq_externalRootCount_evalX isBivarReciprocal_P31InvR (t := 0)
      (by rwa [map_ofReal_P31InvR, unitCircleParam_zero])
    rwa [map_ofReal_P31InvR, unitCircleParam_zero] at h
  have hU : unimodularRootCount Q = 0 := by
    classical
    rw [unimodularRootCount_eq_sum_rootMultiplicity]
    refine Finset.sum_eq_zero fun y hy ↦ False.elim ?_
    obtain ⟨hyr, hnorm⟩ := Finset.mem_filter.mp hy
    have hroot : Q.eval y = 0 := (Polynomial.mem_roots hQne).mp (Multiset.mem_toFinset.mp hyr)
    have hy0 : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
    have hinv : y⁻¹ = starRingEnd ℂ y := by
      have hmul : y * starRingEnd ℂ y = 1 := by rw [Complex.mul_conj', hnorm]; norm_num
      exact inv_eq_of_mul_eq_one_right hmul
    have hsum : y + y⁻¹ = ((2 * y.re : ℝ) : ℂ) := by
      rw [hinv, Complex.add_conj]
    rw [hQeq] at hroot
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    have hquad : y ^ 2 * ((y + y⁻¹) ^ 2 + (y + y⁻¹) + 1) = 0 := by
      have hid : y ^ 2 * ((y + y⁻¹) ^ 2 + (y + y⁻¹) + 1) = y ^ 4 + y ^ 3 + 3 * y ^ 2 + y + 1 := by
        field_simp [hy0]; ring
      rw [hid, hroot]
    have hu0 : ((2 * y.re : ℝ) : ℂ) ^ 2 + ((2 * y.re : ℝ) : ℂ) + 1 = 0 := by
      rw [← hsum]; exact (mul_eq_zero.mp hquad).resolve_left (pow_ne_zero 2 hy0)
    have hre : (2 * y.re) ^ 2 + (2 * y.re) + 1 = 0 := by
      have := congr_arg Complex.re hu0; simpa [sq] using this
    nlinarith [sq_nonneg (2 * y.re + 1 / 2)]
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount Q
  rw [externalRootCountAt_def]
  change externalRootCount Q = 2
  omega

/-- At `x = i`, `P^×_{3,1}(i, y) = -y^4 - y^3 + i y^2 + y + 1` has exactly `1` external root. -/
theorem externalRootCountAt_P31InvC_I : externalRootCountAt P31InvC Complex.I = 1 := by
  set Q : ℂ[X] := evalX P31InvC Complex.I
  have hQeq : Q = -X ^ 4 - X ^ 3 + C Complex.I * X ^ 2 + X + 1 := by
    simp only [Q, evalX_P31InvC, Complex.I_sq, map_add, map_neg, map_one]; ring
  have hdeg : Q.natDegree = 4 := by
    rw [hQeq, show (-X ^ 4 - X ^ 3 + C Complex.I * X ^ 2 + X + 1 : ℂ[X]) =
      C (-1) * X ^ 4 + C (-1) * X ^ 3 + C Complex.I * X ^ 2 + X + 1 by simp; ring]
    compute_degree!
  have hQ0 : Q.eval 0 ≠ 0 := by rw [hQeq]; simp
  have hQne : Q ≠ 0 := fun h ↦ hQ0 (by rw [h, Polynomial.eval_zero])
  have hIO : internalRootCount Q = externalRootCount Q := by
    have h := internalRootCount_evalX_eq_externalRootCount_evalX isBivarReciprocal_P31InvR
      (t := 1 / 4) (by rwa [map_ofReal_P31InvR, unitCircleParam_quarter])
    rwa [map_ofReal_P31InvR, unitCircleParam_quarter] at h
  have hU_ge : 2 ≤ unimodularRootCount Q := by
    let h : ℝ → ℝ := fun θ ↦ 1 - 2 * Real.sin θ - 2 * Real.sin (2 * θ)
    have hcont : Continuous h := by fun_prop
    have h0 : h 0 = 1 := by simp [h]
    have hhalf : h (Real.pi / 2) = -1 := by
      simp only [h, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
      norm_num
    have hpi : h Real.pi = 1 := by simp [h]
    obtain ⟨θ₁, hθ₁_oo, hθ₁⟩ := intermediate_value_Ioo' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (h (Real.pi / 2)) (h 0) by rw [hhalf, h0]; norm_num)
    obtain ⟨θ₂, hθ₂_oo, hθ₂⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos])
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (h (Real.pi / 2)) (h Real.pi) by
        rw [hhalf, hpi]; norm_num)
    have hroot_of : ∀ θ : ℝ, h θ = 0 → Q.IsRoot (Complex.exp (Complex.I * θ)) := fun θ hθ ↦ by
      set u : ℂ := Complex.exp (Complex.I * θ)
      have hu : u ≠ 0 := Complex.exp_ne_zero _
      have hu_inv : u⁻¹ = Complex.exp (-(Complex.I * θ)) := (Complex.exp_neg _).symm
      have hsin1 : u - u⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
        rw [hu_inv, show u = Complex.exp ((θ : ℂ) * Complex.I) by simp [u, mul_comm],
          show -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I by ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      have hsin2 : u ^ 2 - u⁻¹ ^ 2 = 2 * Complex.I * (Real.sin (2 * θ) : ℂ) := by
        have h1 : u ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
          rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
        have h2 : u⁻¹ ^ 2 = Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
          rw [hu_inv, sq, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hid : u⁻¹ ^ 2 * Q.eval u = Complex.I * ((h θ : ℝ) : ℂ) := by
        rw [hQeq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one]
        have halg : u⁻¹ ^ 2 * (-u ^ 4 - u ^ 3 + Complex.I * u ^ 2 + u + 1) =
            -(u ^ 2 - u⁻¹ ^ 2) - (u - u⁻¹) + Complex.I := by field_simp [hu]; ring
        rw [halg, hsin1, hsin2]; simp only [h]; push_cast; ring
      rw [hθ, Complex.ofReal_zero, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 (inv_ne_zero hu))
    have hne : Complex.exp (Complex.I * θ₁) ≠ Complex.exp (Complex.I * θ₂) :=
      exp_I_mul_ne_of_lt_of_mem_Ioo ⟨hθ₁_oo.1, by linarith [hθ₁_oo.2, Real.pi_pos]⟩
        ⟨by linarith [hθ₂_oo.1, Real.pi_pos], hθ₂_oo.2⟩ (lt_trans hθ₁_oo.2 hθ₂_oo.1)
    have hcard : ({Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * θ₂)} : Finset ℂ).card =
        2 := Finset.card_pair hne
    rw [← hcard]
    refine card_le_unimodularRootCount hQne fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact ⟨hroot_of θ₁ hθ₁, Complex.norm_exp_I_mul_ofReal θ₁⟩
    · rcases Finset.mem_singleton.mp hz' with rfl
      exact ⟨hroot_of θ₂ hθ₂, Complex.norm_exp_I_mul_ofReal θ₂⟩
  have hO_ge : 1 ≤ externalRootCount Q := by
    let y₀ : ℂ := -9 / 8 - (3 / 4 : ℂ) * Complex.I
    let r : ℝ := 1 / 8
    let q₀ : ℂ := 271 / 4096 + (3 / 512 : ℂ) * Complex.I
    let q₁ : ℂ := -193 / 128 + (153 / 64 : ℂ) * Complex.I
    let q₂ : ℂ := -27 / 32 - (55 / 8 : ℂ) * Complex.I
    let q₃ : ℂ := 7 / 2 + (3 : ℂ) * Complex.I
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hQderiv : Q.derivative = -4 * X ^ 3 - 3 * X ^ 2 + C (2 * Complex.I) * X + 1 := by
      rw [hQeq]
      simp only [derivative_add, derivative_sub, derivative_neg, derivative_C_mul_X_pow,
        derivative_pow, derivative_X, derivative_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have hderiv_val : Q.derivative.eval y₀ = q₁ := by
      rw [hQderiv]; simp only [y₀, q₁, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      ring_nf; simp only [hI3, Complex.I_sq]; ring
    have hrouche : ∀ y ∈ Metric.sphere y₀ r,
        ‖Q.eval y - Q.derivative.eval y₀ * (y - y₀)‖ < ‖Q.derivative.eval y₀ * (y - y₀)‖ := by
      intro y hy
      set z : ℂ := y - y₀
      have hz_norm : ‖z‖ = r := by simpa [z, Metric.mem_sphere, dist_eq_norm] using hy
      have hexp : Q.eval y - Q.derivative.eval y₀ * z =
          q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 - z ^ 4 := by
        rw [show y = y₀ + z by simp [z], hderiv_val, hQeq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one, y₀, q₀, q₁, q₂, q₃]
        ring_nf; simp only [hI4, hI3, Complex.I_sq]; ring
      have hq0 : ‖q₀‖ < 1 / 10 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₀, Complex.normSq_apply]; norm_num)
      have hq2 : ‖q₂‖ < 7 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₂, Complex.normSq_apply]; norm_num)
      have hq3 : ‖q₃‖ < 5 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₃, Complex.normSq_apply]; norm_num)
      have hq1 : (5 / 2 : ℝ) < ‖q₁‖ := lt_norm_of_lt_normSq (by norm_num) (by
        simp [q₁, Complex.normSq_apply]; norm_num)
      have htri : ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 - z ^ 4‖ ≤
          ‖q₀‖ + ‖q₂‖ * r ^ 2 + ‖q₃‖ * r ^ 3 + r ^ 4 := by
        calc ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 - z ^ 4‖
            ≤ ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3‖ + ‖z ^ 4‖ := norm_sub_le _ _
          _ ≤ (‖q₀ + q₂ * z ^ 2‖ + ‖q₃ * z ^ 3‖) + ‖z ^ 4‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (‖q₀‖ + ‖q₂ * z ^ 2‖ + ‖q₃ * z ^ 3‖) + ‖z ^ 4‖ := by gcongr; exact norm_add_le _ _
          _ = ‖q₀‖ + ‖q₂‖ * r ^ 2 + ‖q₃‖ * r ^ 3 + r ^ 4 := by
                simp only [norm_mul, norm_pow, hz_norm]
      rw [hexp, hderiv_val, norm_mul, hz_norm]
      have hr : r = 1 / 8 := rfl
      rw [hr] at htri ⊢; linarith
    obtain ⟨y, hy_ball, hy_root⟩ := exists_root_in_ball_of_rouche_linear (by norm_num : 0 < r)
      hrouche
    have hy0_norm : (5 / 4 : ℝ) < ‖y₀‖ := lt_norm_of_lt_normSq (by norm_num) (by
      simp [y₀, Complex.normSq_apply]; norm_num)
    have hy_gt : 1 < ‖y‖ := by
      have hdist : ‖y₀ - y‖ < r := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hy_ball
      have htri : ‖y₀‖ - ‖y‖ ≤ ‖y₀ - y‖ := norm_sub_norm_le y₀ y
      change ‖y₀ - y‖ < 1 / 8 at hdist
      linarith
    exact externalRootCount_pos_of_root_gt_one hQne hy_root hy_gt
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount Q
  rw [externalRootCountAt_def]
  change externalRootCount Q = 1
  omega

/-- At `x = -1`, `P^×_{3,1}(-1, y) = y^4 + y^3 + y^2 + y + 1` has only unimodular roots, so
`ν(-1) = 0`. -/
theorem externalRootCountAt_P31InvC_neg_one : externalRootCountAt P31InvC (-1) = 0 := by
  rw [externalRootCountAt_def]
  have hne : evalX P31InvC (-1) ≠ 0 := fun h ↦ by
    have := congr_arg (Polynomial.eval 0) h; rw [evalX_P31InvC] at this; simp at this
  refine externalRootCount_eq_zero_of_forall_norm_eq_one hne fun y hy ↦ ?_
  rw [Polynomial.IsRoot.def, evalX_P31InvC] at hy
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one] at hy
  have hy5 : y ^ 5 = 1 := by linear_combination (y - 1) * hy
  have hnorm5 : ‖y‖ ^ 5 = 1 ^ 5 := by rw [← norm_pow, hy5, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg y) zero_le_one (by norm_num : 5 ≠ 0)).mp hnorm5

/-- Exact evaluation of the Boyd–Mossinghoff integral for `P^×_{3,1}`:
`bmIntegral P31InvC = jump31First + jump31Second`. -/
theorem bmIntegral_P31InvC : bmIntegral P31InvC = jump31First + jump31Second := by
  have ht1_pos : 0 < jump31First := jump31First_pos
  have ht1_q : jump31First < 1 / 4 := jump31First_lt_quarter
  have hq_t2 : 1 / 4 < jump31Second := quarter_lt_jump31Second
  have ht2_half : jump31Second < 1 / 2 := jump31Second_lt_half
  have hdisc0 : (discY P31InvC).eval (unitCircleParam 0) ≠ 0 := fun h0 ↦ by
    rw [discY_P31InvC_eval_unitCircleParam_eq_zero_iff ⟨le_rfl, zero_lt_one⟩] at h0
    rcases h0 with h | h | h | h <;> linarith
  have hlc_all : ∀ s : ℝ,
      (toPolyY (MvPolynomial.map Complex.ofRealHom P31InvR)).leadingCoeff.eval
        (unitCircleParam s) ≠ 0 := fun s ↦ by
    rw [map_ofReal_P31InvR, leadingCoeff_toPolyY_P31InvC, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero 2 (unitCircleParam_ne_zero s)
  have h0 : ∀ t ∈ Set.Ioo 0 jump31First,
      externalRootCountAt P31InvC (unitCircleParam t) = 2 := fun t ht ↦ by
    have h := externalRootCountAt_eq_of_left_endpoint isBivarReciprocal_P31InvR ht1_pos
      (map_ofReal_P31InvR.symm ▸ leadingCoeff_toPolyY_P31InvC)
      (map_ofReal_P31InvR.symm ▸ hdisc0)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P31InvR,
          discY_P31InvC_eval_unitCircleParam_eq_zero_iff ⟨hs.1.le, by linarith [hs.2]⟩] at h0
        rcases h0 with he | he | he | he <;> linarith [hs.1, hs.2]) ht
    rw [map_ofReal_P31InvR, unitCircleParam_zero, externalRootCountAt_P31InvC_one] at h
    exact h
  have h1 : ∀ t ∈ Set.Ioo jump31First jump31Second,
      externalRootCountAt P31InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    have h := externalRootCountAt_eq_on_Ioo_of_discY_ne_zero isBivarReciprocal_P31InvR
      (fun s _ ↦ hlc_all s)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P31InvR,
          discY_P31InvC_eval_unitCircleParam_eq_zero_iff ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          at h0
        rcases h0 with he | he | he | he <;> linarith [hs.1, hs.2]) ht ⟨ht1_q, hq_t2⟩
    rw [map_ofReal_P31InvR, unitCircleParam_quarter, externalRootCountAt_P31InvC_I] at h
    exact h
  have h2 : ∀ t ∈ Set.Ioo jump31Second (1 - jump31Second),
      externalRootCountAt P31InvC (unitCircleParam t) = 0 := fun t ht ↦ by
    have h := externalRootCountAt_eq_on_Ioo_of_discY_ne_zero isBivarReciprocal_P31InvR
      (fun s _ ↦ hlc_all s)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P31InvR,
          discY_P31InvC_eval_unitCircleParam_eq_zero_iff ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          at h0
        rcases h0 with he | he | he | he <;> linarith [hs.1, hs.2]) ht ⟨ht2_half, by linarith⟩
    rw [map_ofReal_P31InvR, unitCircleParam_half, externalRootCountAt_P31InvC_neg_one] at h
    exact h
  have h3 : ∀ t ∈ Set.Ioo (1 - jump31Second) (1 - jump31First),
      externalRootCountAt P31InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    rw [← map_ofReal_P31InvR, ← externalRootCountAt_unitCircleParam_one_sub P31InvR t,
      map_ofReal_P31InvR]
    exact h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h4 : ∀ t ∈ Set.Ioo (1 - jump31First) 1,
      externalRootCountAt P31InvC (unitCircleParam t) = 2 := fun t ht ↦ by
    rw [← map_ofReal_P31InvR, ← externalRootCountAt_unitCircleParam_one_sub P31InvR t,
      map_ofReal_P31InvR]
    exact h0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let τ : Fin 6 → ℝ := ![0, jump31First, jump31Second, 1 - jump31Second, 1 - jump31First, 1]
  have hconst : ∀ i : Fin 5, ∀ t ∈ Set.Ioo (τ i.castSucc) (τ i.succ),
      externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC (unitCircleParam ((τ i.castSucc + τ i.succ) / 2)) := by
    intro i t ht
    fin_cases i
    · change t ∈ Set.Ioo 0 jump31First at ht
      change externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC (unitCircleParam ((0 + jump31First) / 2))
      rw [h0 t ht, h0 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo jump31First jump31Second at ht
      change externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC (unitCircleParam ((jump31First + jump31Second) / 2))
      rw [h1 t ht, h1 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo jump31Second (1 - jump31Second) at ht
      change externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC (unitCircleParam ((jump31Second + (1 - jump31Second)) / 2))
      rw [h2 t ht, h2 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo (1 - jump31Second) (1 - jump31First) at ht
      change externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC
          (unitCircleParam ((1 - jump31Second + (1 - jump31First)) / 2))
      rw [h3 t ht, h3 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo (1 - jump31First) 1 at ht
      change externalRootCountAt P31InvC (unitCircleParam t) =
        externalRootCountAt P31InvC (unitCircleParam ((1 - jump31First + 1) / 2))
      rw [h4 t ht, h4 _ ⟨by linarith, by linarith⟩]
  rw [bmIntegral_eq_mbmSum P31InvC
    (strictMono_fin6 ht1_pos (by linarith) (by linarith) (by linarith) (by linarith))
    rfl rfl hconst, natDegree_toPolyY_P31InvC, Fin.sum_univ_five]
  change (2 / ((4 : ℕ) : ℝ)) *
      ((jump31First - 0) *
          (externalRootCountAt P31InvC (unitCircleParam ((0 + jump31First) / 2)) : ℝ) +
        (jump31Second - jump31First) *
          (externalRootCountAt P31InvC
            (unitCircleParam ((jump31First + jump31Second) / 2)) : ℝ) +
        (1 - jump31Second - jump31Second) *
          (externalRootCountAt P31InvC
            (unitCircleParam ((jump31Second + (1 - jump31Second)) / 2)) : ℝ) +
        (1 - jump31First - (1 - jump31Second)) *
          (externalRootCountAt P31InvC
            (unitCircleParam ((1 - jump31Second + (1 - jump31First)) / 2)) : ℝ) +
        (1 - (1 - jump31First)) *
          (externalRootCountAt P31InvC (unitCircleParam ((1 - jump31First + 1) / 2)) : ℝ)) =
    jump31First + jump31Second
  rw [h0 _ ⟨by linarith, by linarith⟩, h1 _ ⟨by linarith, by linarith⟩,
    h2 _ ⟨by linarith, by linarith⟩, h3 _ ⟨by linarith, by linarith⟩,
    h4 _ ⟨by linarith, by linarith⟩]
  norm_num; ring

/-- Exact `arctan` representation of `bmIntegral P31InvC`. -/
theorem bmIntegral_P31InvC_eq_arctan :
    bmIntegral P31InvC =
      (Real.arctan (Real.sqrt (1 - cos31Pos ^ 2) / cos31Pos) +
        Real.arctan (Real.sqrt (1 - cos31Neg ^ 2) / cos31Neg) + Real.pi) / (2 * Real.pi) := by
  rw [bmIntegral_P31InvC, jump31First_def, jump31Second_def,
    arccos_eq_arctan_of_pos (by linarith [cos31Pos_mem.1]) (by linarith [cos31Pos_mem.2]),
    arccos_eq_arctan_add_pi_of_neg (by linarith [cos31Neg_mem.1]) (by linarith [cos31Neg_mem.2])]
  ring

/-- Certified numerical enclosure `0.368 < bmIntegral P31InvC < 0.369`. -/
theorem bmIntegral_P31InvC_bounds :
    (0.368 : ℝ) < bmIntegral P31InvC ∧ bmIntegral P31InvC < 0.369 := by
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc1_lo : (0.8671 : ℝ) < cos31Pos := cos31Pos_mem.1
  have hc1_hi : cos31Pos < (0.8673 : ℝ) := cos31Pos_mem.2
  have hc2_lo : (-0.2206 : ℝ) < cos31Neg := cos31Neg_mem.1
  have hc2_hi : cos31Neg < (-0.2204 : ℝ) := cos31Neg_mem.2
  have ha1_gt : (0.5210 : ℝ) < Real.arccos cos31Pos := by
    have hcos : cos31Pos < Real.cos 0.5210 := by
      linarith [taylor6_le_cos (x := (0.5210 : ℝ)) (by norm_num),
        show (0.8673 : ℝ) < 1 - (0.5210 : ℝ) ^ 2 / 2 + (0.5210 : ℝ) ^ 4 / 24 -
          (0.5210 : ℝ) ^ 6 / 720 by norm_num]
    rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 0.5210) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) hcos (Real.cos_le_one _)
  have ha1_lt : Real.arccos cos31Pos < (0.5220 : ℝ) := by
    have hcos : Real.cos 0.5220 < cos31Pos := by
      linarith [cos_le_taylor4 (x := (0.5220 : ℝ)) (by norm_num),
        show 1 - (0.5220 : ℝ) ^ 2 / 2 + (0.5220 : ℝ) ^ 4 / 24 < (0.8671 : ℝ) by norm_num]
    rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 0.5220) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos (by linarith)
  have ha2_gt : Real.pi / 2 + 0.2220 < Real.arccos cos31Neg := by
    have hcos : cos31Neg < Real.cos (Real.pi / 2 + 0.2220) := by
      rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
      linarith [sin_le_taylor5 (x := (0.2220 : ℝ)) (by norm_num),
        show (0.2220 : ℝ) - (0.2220 : ℝ) ^ 3 / 6 + (0.2220 : ℝ) ^ 5 / 120 < 0.2204 by norm_num]
    rw [← Real.arccos_cos (by linarith : (0 : ℝ) ≤ Real.pi / 2 + 0.2220) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) hcos (Real.cos_le_one _)
  have ha2_lt : Real.arccos cos31Neg < Real.pi / 2 + 0.2226 := by
    have hcos : Real.cos (Real.pi / 2 + 0.2226) < cos31Neg := by
      rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
      linarith [sin_ge_taylor3 (x := (0.2226 : ℝ)) (by norm_num),
        show (0.2206 : ℝ) < (0.2226 : ℝ) - (0.2226 : ℝ) ^ 3 / 6 by norm_num]
    rw [← Real.arccos_cos (by linarith : (0 : ℝ) ≤ Real.pi / 2 + 0.2226) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos (by linarith)
  rw [bmIntegral_P31InvC, jump31First_def, jump31Second_def, ← add_div]
  exact ⟨(lt_div_iff₀ h2pi_pos).mpr (by linarith), (div_lt_iff₀ h2pi_pos).mpr (by linarith)⟩

end ExampleP31Inv

section ExampleP32Inv

private lemma evalX_P32InvC (x : ℂ) :
    evalX P32InvC x =
      C (x ^ 2) * X ^ 5 + C (x ^ 2) * X ^ 4 + C (x ^ 2 + x) * X ^ 3 +
        C (x + 1) * X ^ 2 + X + 1 := by
  rw [evalX_def, P32InvC_def, ← map_toPolyY, toPolyY_P32Inv]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_one, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]

/-- At `x = i`, `P^×_{3,2}(i, y) = -y^5 - y^4 + (-1 + i) y^3 + (1 + i) y^2 + y + 1` has
exactly `1` external root. -/
theorem externalRootCountAt_P32InvC_I : externalRootCountAt P32InvC Complex.I = 1 := by
  set Q : ℂ[X] := evalX P32InvC Complex.I
  have hQeq : Q = -X ^ 5 - X ^ 4 + C (-1 + Complex.I) * X ^ 3 +
      C (1 + Complex.I) * X ^ 2 + X + 1 := by
    simp only [Q, evalX_P32InvC, Complex.I_sq, map_add, map_neg, map_one]; ring
  have hdeg : Q.natDegree = 5 := by
    rw [hQeq, show (-X ^ 5 - X ^ 4 + C (-1 + Complex.I) * X ^ 3 +
        C (1 + Complex.I) * X ^ 2 + X + 1 : ℂ[X]) =
      C (-1) * X ^ 5 + C (-1) * X ^ 4 + C (-1 + Complex.I) * X ^ 3 +
        C (1 + Complex.I) * X ^ 2 + X + 1 by simp; ring]
    compute_degree!
  have hQ0 : Q.eval 0 ≠ 0 := by rw [hQeq]; simp
  have hQne : Q ≠ 0 := fun h ↦ hQ0 (by rw [h, Polynomial.eval_zero])
  have hIO : internalRootCount Q = externalRootCount Q := by
    have h := internalRootCount_evalX_eq_externalRootCount_evalX isBivarReciprocal_P32InvR
      (t := 1 / 4) (by rwa [map_ofReal_P32InvR, unitCircleParam_quarter])
    rwa [map_ofReal_P32InvR, unitCircleParam_quarter] at h
  have hU_ge : 3 ≤ unimodularRootCount Q := by
    let g : ℝ → ℝ := fun θ ↦
      Real.cos (θ / 2) - Real.sin (θ / 2) - Real.sin (3 * θ / 2) - Real.sin (5 * θ / 2)
    have hcont : Continuous g := by fun_prop
    have hg0 : g 0 = 1 := by simp [g]
    have hg_pi3 : g (Real.pi / 3) < 0 := by
      simp only [g, show Real.pi / 3 / 2 = Real.pi / 6 by ring,
        show 3 * (Real.pi / 3) / 2 = Real.pi / 2 by ring,
        show 5 * (Real.pi / 3) / 2 = Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_div_six, Real.sin_pi_div_six, Real.sin_pi_div_two, Real.sin_pi_sub]
      have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hg_2pi3 : g (2 * Real.pi / 3) = 1 / 2 := by
      simp only [g, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring,
        show 3 * (2 * Real.pi / 3) / 2 = Real.pi by ring,
        show 5 * (2 * Real.pi / 3) / 2 = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_div_three, Real.sin_pi, Real.sin_two_pi_sub]
      ring
    have hg_pi : g Real.pi = -1 := by
      simp only [g, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
        show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring,
        Real.cos_pi_div_two, Real.sin_add_pi, Real.sin_add_two_pi, Real.sin_pi_div_two]
      norm_num
    obtain ⟨θ₁, hθ₁_oo, hθ₁⟩ := intermediate_value_Ioo' (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (g (Real.pi / 3)) (g 0) by
        rw [hg0]; exact ⟨hg_pi3, zero_lt_one⟩)
    obtain ⟨θ₃, hθ₃_oo, hθ₃⟩ := intermediate_value_Ioo' (by linarith [Real.pi_pos])
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (g Real.pi) (g (2 * Real.pi / 3)) by
        rw [hg_pi, hg_2pi3]; norm_num)
    have hroot_of : ∀ θ : ℝ, g θ = 0 → Q.IsRoot (Complex.exp (Complex.I * θ)) := fun θ hθ ↦ by
      set v : ℂ := Complex.exp (Complex.I * (θ / 2 : ℝ))
      have hv : v ≠ 0 := Complex.exp_ne_zero _
      have hv_inv : v⁻¹ = Complex.exp (-(Complex.I * (θ / 2 : ℝ))) := (Complex.exp_neg _).symm
      have hv2 : v ^ 2 = Complex.exp (Complex.I * θ) := by
        rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
      have hcs : ∀ k : ℕ,
          v ^ k - v⁻¹ ^ k = 2 * Complex.I * (Real.sin (k * (θ / 2)) : ℂ) ∧
          v ^ k + v⁻¹ ^ k = 2 * (Real.cos (k * (θ / 2)) : ℂ) := fun k ↦ by
        have hp : v ^ k = Complex.exp ((((k : ℝ) * (θ / 2) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hm : v⁻¹ ^ k = Complex.exp (-((((k : ℝ) * (θ / 2) : ℝ) : ℂ)) * Complex.I) := by
          rw [hv_inv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; exact ⟨by ring, by ring⟩
      have h1 := hcs 1; have h3 := hcs 3; have h5 := hcs 5
      simp only [Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat] at h1 h3 h5
      have hid : v⁻¹ ^ 5 * Q.eval (v ^ 2) = 2 * Complex.I * ((g θ : ℝ) : ℂ) := by
        rw [hQeq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one]
        have halg : v⁻¹ ^ 5 * (-(v ^ 2) ^ 5 - (v ^ 2) ^ 4 + (-1 + Complex.I) * (v ^ 2) ^ 3 +
            (1 + Complex.I) * (v ^ 2) ^ 2 + v ^ 2 + 1) =
            -(v ^ 5 - v⁻¹ ^ 5) - (v ^ 3 - v⁻¹ ^ 3) - (v - v⁻¹) + Complex.I * (v + v⁻¹) := by
          field_simp [hv]; ring
        rw [halg, h5.1, h3.1, h1.1, h1.2,
          show (3 : ℝ) * (θ / 2) = 3 * θ / 2 by ring,
          show (5 : ℝ) * (θ / 2) = 5 * θ / 2 by ring]
        simp only [g]; push_cast; ring
      rw [hv2, hθ, Complex.ofReal_zero, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 5 (inv_ne_zero hv))
    let θ₂ : ℝ := Real.pi / 2
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hI5 : Complex.I ^ 5 = Complex.I := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one, hI4]; ring
    have hroot_pi2 : Q.IsRoot (Complex.exp (Complex.I * (θ₂ : ℂ))) := by
      have hexp : Complex.exp (Complex.I * (θ₂ : ℂ)) = Complex.I := by
        rw [show Complex.I * (θ₂ : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by simp [θ₂]; ring,
          Complex.exp_pi_div_two_mul_I]
      rw [Polynomial.IsRoot.def, hexp, hQeq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      ring_nf; simp only [hI5, Complex.I_sq]; ring
    have h1_oo : θ₁ ∈ Set.Ioo 0 Real.pi := ⟨hθ₁_oo.1, by linarith [hθ₁_oo.2, Real.pi_pos]⟩
    have h2_oo : θ₂ ∈ Set.Ioo 0 Real.pi :=
      ⟨by simp only [θ₂]; linarith [Real.pi_pos], by simp only [θ₂]; linarith [Real.pi_pos]⟩
    have h3_oo : θ₃ ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ₃_oo.1, Real.pi_pos], hθ₃_oo.2⟩
    have h12 : Complex.exp (Complex.I * θ₁) ≠ Complex.exp (Complex.I * (θ₂ : ℂ)) :=
      exp_I_mul_ne_of_lt_of_mem_Ioo h1_oo h2_oo
        (by simp only [θ₂]; linarith [hθ₁_oo.2, Real.pi_pos])
    have h13 : Complex.exp (Complex.I * θ₁) ≠ Complex.exp (Complex.I * θ₃) :=
      exp_I_mul_ne_of_lt_of_mem_Ioo h1_oo h3_oo (by linarith [hθ₁_oo.2, hθ₃_oo.1, Real.pi_pos])
    have h23 : Complex.exp (Complex.I * (θ₂ : ℂ)) ≠ Complex.exp (Complex.I * θ₃) :=
      exp_I_mul_ne_of_lt_of_mem_Ioo h2_oo h3_oo
        (by simp only [θ₂]; linarith [hθ₃_oo.1, Real.pi_pos])
    let S : Finset ℂ := {Complex.exp (Complex.I * θ₁), Complex.exp (Complex.I * (θ₂ : ℂ)),
      Complex.exp (Complex.I * θ₃)}
    have hcard : S.card = 3 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    rw [← hcard]
    refine card_le_unimodularRootCount hQne fun z hz ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hroot_of θ₁ hθ₁, Complex.norm_exp_I_mul_ofReal θ₁⟩
    · exact ⟨hroot_pi2, Complex.norm_exp_I_mul_ofReal θ₂⟩
    · exact ⟨hroot_of θ₃ hθ₃, Complex.norm_exp_I_mul_ofReal θ₃⟩
  have hO_ge : 1 ≤ externalRootCount Q := by
    let y₀ : ℂ := -13 / 16 - (21 / 16 : ℂ) * Complex.I
    let r : ℝ := 1 / 8
    let q₀ : ℂ := 67571 / 262144 + (31419 / 262144 : ℂ) * Complex.I
    let q₁ : ℂ := 20293 / 16384 + (10423 / 1024 : ℂ) * Complex.I
    let q₂ : ℂ := -23425 / 1024 - (7079 / 1024 : ℂ) * Complex.I
    let q₃ : ℂ := 103 / 8 - (965 / 64 : ℂ) * Complex.I
    let q₄ : ℂ := 49 / 16 + (105 / 16 : ℂ) * Complex.I
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
    have hI5 : Complex.I ^ 5 = Complex.I := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, pow_one, hI4]; ring
    have hQderiv : Q.derivative = -5 * X ^ 4 - 4 * X ^ 3 +
        C (3 * (-1 + Complex.I)) * X ^ 2 + C (2 * (1 + Complex.I)) * X + 1 := by
      rw [hQeq]
      simp only [derivative_add, derivative_sub, derivative_neg, derivative_C_mul_X_pow,
        derivative_pow, derivative_X, derivative_one, Nat.cast_ofNat, map_mul, map_ofNat]
      ring
    have hderiv_val : Q.derivative.eval y₀ = q₁ := by
      rw [hQderiv]; simp only [y₀, q₁, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      ring_nf; simp only [hI4, hI3, Complex.I_sq]; ring
    have hrouche : ∀ y ∈ Metric.sphere y₀ r,
        ‖Q.eval y - Q.derivative.eval y₀ * (y - y₀)‖ < ‖Q.derivative.eval y₀ * (y - y₀)‖ := by
      intro y hy
      set z : ℂ := y - y₀
      have hz_norm : ‖z‖ = r := by simpa [z, Metric.mem_sphere, dist_eq_norm] using hy
      have hexp : Q.eval y - Q.derivative.eval y₀ * z =
          q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 + q₄ * z ^ 4 - z ^ 5 := by
        rw [show y = y₀ + z by simp [z], hderiv_val, hQeq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
          Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_one, y₀, q₀, q₁, q₂, q₃, q₄]
        ring_nf; simp only [hI5, hI4, hI3, Complex.I_sq]; ring
      have hq0 : ‖q₀‖ < 1 / 3 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₀, Complex.normSq_apply]; norm_num)
      have hq2 : ‖q₂‖ < 24 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₂, Complex.normSq_apply]; norm_num)
      have hq3 : ‖q₃‖ < 20 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₃, Complex.normSq_apply]; norm_num)
      have hq4 : ‖q₄‖ < 8 := norm_lt_of_normSq_lt (by norm_num) (by
        simp [q₄, Complex.normSq_apply]; norm_num)
      have hq1 : (10 : ℝ) < ‖q₁‖ := lt_norm_of_lt_normSq (by norm_num) (by
        simp [q₁, Complex.normSq_apply]; norm_num)
      have htri : ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 + q₄ * z ^ 4 - z ^ 5‖ ≤
          ‖q₀‖ + ‖q₂‖ * r ^ 2 + ‖q₃‖ * r ^ 3 + ‖q₄‖ * r ^ 4 + r ^ 5 := by
        calc ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 + q₄ * z ^ 4 - z ^ 5‖
            ≤ ‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3 + q₄ * z ^ 4‖ + ‖z ^ 5‖ := norm_sub_le _ _
          _ ≤ (‖q₀ + q₂ * z ^ 2 + q₃ * z ^ 3‖ + ‖q₄ * z ^ 4‖) + ‖z ^ 5‖ := by
                gcongr; exact norm_add_le _ _
          _ ≤ ((‖q₀ + q₂ * z ^ 2‖ + ‖q₃ * z ^ 3‖) + ‖q₄ * z ^ 4‖) + ‖z ^ 5‖ := by
                gcongr; exact norm_add_le _ _
          _ ≤ ((‖q₀‖ + ‖q₂ * z ^ 2‖ + ‖q₃ * z ^ 3‖) + ‖q₄ * z ^ 4‖) + ‖z ^ 5‖ := by
                gcongr; exact norm_add_le _ _
          _ = ‖q₀‖ + ‖q₂‖ * r ^ 2 + ‖q₃‖ * r ^ 3 + ‖q₄‖ * r ^ 4 + r ^ 5 := by
                simp only [norm_mul, norm_pow, hz_norm]
      rw [hexp, hderiv_val, norm_mul, hz_norm]
      have hr : r = 1 / 8 := rfl
      rw [hr] at htri ⊢; linarith
    obtain ⟨y, hy_ball, hy_root⟩ := exists_root_in_ball_of_rouche_linear (by norm_num : 0 < r)
      hrouche
    have hy0_norm : (5 / 4 : ℝ) < ‖y₀‖ := lt_norm_of_lt_normSq (by norm_num) (by
      simp [y₀, Complex.normSq_apply]; norm_num)
    have hy_gt : 1 < ‖y‖ := by
      have hdist : ‖y₀ - y‖ < r := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hy_ball
      have htri : ‖y₀‖ - ‖y‖ ≤ ‖y₀ - y‖ := norm_sub_norm_le y₀ y
      change ‖y₀ - y‖ < 1 / 8 at hdist
      linarith
    exact externalRootCount_pos_of_root_gt_one hQne hy_root hy_gt
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount Q
  rw [externalRootCountAt_def]
  change externalRootCount Q = 1
  omega

/-- At `x = -1`, `P^×_{3,2}(-1, y) = (y + 1)(y^4 + 1)` has only unimodular roots, so `ν(-1) = 0`. -/
theorem externalRootCountAt_P32InvC_neg_one : externalRootCountAt P32InvC (-1) = 0 := by
  rw [externalRootCountAt_def]
  have hne : evalX P32InvC (-1) ≠ 0 := fun h ↦ by
    have := congr_arg (Polynomial.eval 0) h; rw [evalX_P32InvC] at this; simp at this
  refine externalRootCount_eq_zero_of_forall_norm_eq_one hne fun y hy ↦ ?_
  rw [Polynomial.IsRoot.def, evalX_P32InvC] at hy
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one] at hy
  have hfac : (y + 1) * (y ^ 4 + 1) = 0 := by linear_combination hy
  rcases mul_eq_zero.mp hfac with h1 | h4
  · rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_one]
  · have hy4 : y ^ 4 = -1 := eq_neg_of_add_eq_zero_left h4
    have hnorm4 : ‖y‖ ^ 4 = 1 ^ 4 := by rw [← norm_pow, hy4, norm_neg, norm_one, one_pow]
    exact (pow_left_inj₀ (norm_nonneg y) zero_le_one (by norm_num : 4 ≠ 0)).mp hnorm4

/-- Exact evaluation of the Boyd–Mossinghoff integral for `P^×_{3,2}`:
`bmIntegral P32InvC = (4 / 5) * jump32`. -/
theorem bmIntegral_P32InvC : bmIntegral P32InvC = (4 / 5 : ℝ) * jump32 := by
  have hq_t : 1 / 4 < jump32 := quarter_lt_jump32
  have ht_half : jump32 < 1 / 2 := jump32_lt_half
  have hlc_all : ∀ s : ℝ,
      (toPolyY (MvPolynomial.map Complex.ofRealHom P32InvR)).leadingCoeff.eval
        (unitCircleParam s) ≠ 0 := fun s ↦ by
    rw [map_ofReal_P32InvR, leadingCoeff_toPolyY_P32InvC, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_ne_zero 2 (unitCircleParam_ne_zero s)
  have h0 : ∀ t ∈ Set.Ioo 0 jump32,
      externalRootCountAt P32InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    have h := externalRootCountAt_eq_on_Ioo_of_discY_ne_zero isBivarReciprocal_P32InvR
      (fun s _ ↦ hlc_all s)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P32InvR,
          discY_P32InvC_eval_unitCircleParam_eq_zero_iff ⟨hs.1, by linarith [hs.2]⟩] at h0
        rcases h0 with he | he <;> linarith [hs.1, hs.2]) ht ⟨by norm_num, hq_t⟩
    rw [map_ofReal_P32InvR, unitCircleParam_quarter, externalRootCountAt_P32InvC_I] at h
    exact h
  have h1 : ∀ t ∈ Set.Ioo jump32 (1 - jump32),
      externalRootCountAt P32InvC (unitCircleParam t) = 0 := fun t ht ↦ by
    have h := externalRootCountAt_eq_on_Ioo_of_discY_ne_zero isBivarReciprocal_P32InvR
      (fun s _ ↦ hlc_all s)
      (fun s hs h0 ↦ by
        rw [map_ofReal_P32InvR,
          discY_P32InvC_eval_unitCircleParam_eq_zero_iff ⟨by linarith [hs.1], by linarith [hs.2]⟩]
          at h0
        rcases h0 with he | he <;> linarith [hs.1, hs.2]) ht ⟨ht_half, by linarith⟩
    rw [map_ofReal_P32InvR, unitCircleParam_half, externalRootCountAt_P32InvC_neg_one] at h
    exact h
  have h2 : ∀ t ∈ Set.Ioo (1 - jump32) 1,
      externalRootCountAt P32InvC (unitCircleParam t) = 1 := fun t ht ↦ by
    rw [← map_ofReal_P32InvR, ← externalRootCountAt_unitCircleParam_one_sub P32InvR t,
      map_ofReal_P32InvR]
    exact h0 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let τ : Fin 4 → ℝ := ![0, jump32, 1 - jump32, 1]
  have hconst : ∀ i : Fin 3, ∀ t ∈ Set.Ioo (τ i.castSucc) (τ i.succ),
      externalRootCountAt P32InvC (unitCircleParam t) =
        externalRootCountAt P32InvC (unitCircleParam ((τ i.castSucc + τ i.succ) / 2)) := by
    intro i t ht
    fin_cases i
    · change t ∈ Set.Ioo 0 jump32 at ht
      change externalRootCountAt P32InvC (unitCircleParam t) =
        externalRootCountAt P32InvC (unitCircleParam ((0 + jump32) / 2))
      rw [h0 t ht, h0 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo jump32 (1 - jump32) at ht
      change externalRootCountAt P32InvC (unitCircleParam t) =
        externalRootCountAt P32InvC (unitCircleParam ((jump32 + (1 - jump32)) / 2))
      rw [h1 t ht, h1 _ ⟨by linarith, by linarith⟩]
    · change t ∈ Set.Ioo (1 - jump32) 1 at ht
      change externalRootCountAt P32InvC (unitCircleParam t) =
        externalRootCountAt P32InvC (unitCircleParam ((1 - jump32 + 1) / 2))
      rw [h2 t ht, h2 _ ⟨by linarith, by linarith⟩]
  rw [bmIntegral_eq_mbmSum P32InvC
    (strictMono_fin4 (by linarith) (by linarith) (by linarith)) rfl rfl hconst,
    natDegree_toPolyY_P32InvC, Fin.sum_univ_three]
  change (2 / ((5 : ℕ) : ℝ)) *
      ((jump32 - 0) * (externalRootCountAt P32InvC (unitCircleParam ((0 + jump32) / 2)) : ℝ) +
        (1 - jump32 - jump32) *
          (externalRootCountAt P32InvC (unitCircleParam ((jump32 + (1 - jump32)) / 2)) : ℝ) +
        (1 - (1 - jump32)) *
          (externalRootCountAt P32InvC (unitCircleParam ((1 - jump32 + 1) / 2)) : ℝ)) =
    (4 / 5 : ℝ) * jump32
  rw [h0 _ ⟨by linarith, by linarith⟩, h1 _ ⟨by linarith, by linarith⟩,
    h2 _ ⟨by linarith, by linarith⟩]
  norm_num; ring

/-- Exact `arctan` representation of `bmIntegral P32InvC`. -/
theorem bmIntegral_P32InvC_eq_arctan :
    bmIntegral P32InvC =
      (4 / (5 * 2 * Real.pi)) * (Real.arctan (Real.sqrt (1 - cos32 ^ 2) / cos32) + Real.pi) := by
  rw [bmIntegral_P32InvC, jump32_def,
    arccos_eq_arctan_add_pi_of_neg (by linarith [cos32_mem.1]) (by linarith [cos32_mem.2])]
  ring

/-- Certified numerical enclosure `0.345 < bmIntegral P32InvC < 0.346`. -/
theorem bmIntegral_P32InvC_bounds :
    (0.345 : ℝ) < bmIntegral P32InvC ∧ bmIntegral P32InvC < 0.346 := by
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  have h5pi_pos : (0 : ℝ) < 5 * Real.pi := by positivity
  have hc_lo : (-0.9085 : ℝ) < cos32 := cos32_mem.1
  have hc_hi : cos32 < (-0.9084 : ℝ) := cos32_mem.2
  have ha_gt : Real.pi - 0.4318 < Real.arccos cos32 := by
    have hcos : cos32 < Real.cos (Real.pi - 0.4318) := by
      rw [Real.cos_pi_sub]
      linarith [cos_le_taylor4 (x := (0.4318 : ℝ)) (by norm_num),
        show 1 - (0.4318 : ℝ) ^ 2 / 2 + (0.4318 : ℝ) ^ 4 / 24 < 0.9084 by norm_num]
    rw [← Real.arccos_cos (by linarith : (0 : ℝ) ≤ Real.pi - 0.4318) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) hcos (Real.cos_le_one _)
  have ha_lt : Real.arccos cos32 < Real.pi - 0.4310 := by
    have hcos : Real.cos (Real.pi - 0.4310) < cos32 := by
      rw [Real.cos_pi_sub]
      linarith [taylor6_le_cos (x := (0.4310 : ℝ)) (by norm_num),
        show (0.9085 : ℝ) < 1 - (0.4310 : ℝ) ^ 2 / 2 + (0.4310 : ℝ) ^ 4 / 24 -
          (0.4310 : ℝ) ^ 6 / 720 by norm_num]
    rw [← Real.arccos_cos (by linarith : (0 : ℝ) ≤ Real.pi - 0.4310) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos (by linarith)
  rw [bmIntegral_P32InvC, jump32_def,
    show (4 / 5 : ℝ) * (Real.arccos cos32 / (2 * Real.pi)) =
      2 * Real.arccos cos32 / (5 * Real.pi) by ring]
  exact ⟨(lt_div_iff₀ h5pi_pos).mpr (by linarith), (div_lt_iff₀ h5pi_pos).mpr (by linarith)⟩

end ExampleP32Inv

end Papers.arxiv_2509_01015
