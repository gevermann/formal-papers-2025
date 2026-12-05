module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2511_05727.CharacteristicsAndAppendixB
public import Papers.arxiv_2511_05727.Defs
public import Papers.arxiv_2511_05727.HarmonicCase
public import Papers.arxiv_2511_05727.QuarticRayleighRefutation
public import Papers.arxiv_2511_05727.RefutationAndErrata
public import Papers.arxiv_2511_05727.StaticsAndBurgers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Statement Discrepancies, Counterexamples, and Sharp Repairs (`arXiv:2511.05727v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of local
statement discrepancies and sharp repairs in `mainNPB.tex`:

- `Eq. (9)` (`mainNPB.tex:172, 217`): unnormalized `Q(λ) √(a^2 - λ^2)` has mass `π ≠ 1` without
  `1 / π`.
- `Eq. (50)` (`mainNPB.tex:437`): `sinh χ'` vs `sinh χ` in the delta-transformed response prefactor.
- `Eq. (61)` (`mainNPB.tex:535–545`): `(4 π β N^2)⁻¹` vs repaired `(8 π^2 β N^2)⁻¹` in the full
  harmonic trigonometric density correlation.
- `Eq. (72)` (`mainNPB.tex:624–636`): `+` vs `×` before the 4-term hyperbolic bracket.
- `Eq. (73)` (`mainNPB.tex:639–641`): `√(a^2 - λ'^2)` vs repaired `√(a^2 - λ^2)` in the algebraic
  form of `Eq. (72)`.
- `L669` / `fig:flotoctic` (`mainNPB.tex:669, 683`): octic relaxation-rate bound `r₁ < -5.2`
  under `octicEdge ^ 8 = 128/35`, contrasting with the `-3.7` approximation tied to `a^8 = 64/35`.
- `Eqs. (89)–(90)` (`mainNPB.tex:769–777`): absolute integrability (`IntegrableOn ... (Set.Iic
  (min t t'))`) of `quarticAppendixBF` along explicit imaginary-axis backward quartic
  characteristics, refuting the divergence claim in `mainNPB.tex:776`.

## Source correspondence

`mainNPB.tex` (v1, compiled lines 172, 217, 437, 535–554,
624–641, 669–684, 769–777).
-/

public section

namespace Papers.arxiv_2511_05727

open Complex Filter MeasureTheory Polynomial Set
open scoped BigOperators Real Topology

private lemma ofReal_ne0_e {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr

private lemma eval_quarticQ_e (a : ℝ) (w : ℂ) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval w = w ^ 2 + (a : ℂ) ^ 2 / 2 := by
  rw [quarticQ_def]; simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]

private lemma notMem_cut_of_im_ne_e {a : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ Complex.ofReal '' Set.Icc (-a) a :=
  fun ⟨_, _, h⟩ ↦ hz (by simpa using (congrArg Complex.im h).symm)

/-- Unnormalized equilibrium density `Q(λ) √(a^2 - λ^2)` without the missing `1 / π` factor
(`Eq. (9)`, `mainNPB.tex:172, 217`). -/
noncomputable def paperUnnormDensity (Q : ℝ[X]) (a lam : ℝ) : ℝ :=
  if |lam| ≤ a then Q.eval lam * Real.sqrt (a ^ 2 - lam ^ 2) else 0

/-- Removing the `1 / π` normalization from `oneCutEquilibriumDensity` gives total mass `π ≠ 1`
for EVERY one-cut equilibrium (`Eq. (9)`, `mainNPB.tex:172, 217`). -/
theorem integral_paperUnnormDensity_eq_pi {Vp Q PW : ℝ[X]} {a : ℝ}
    (heq : IsOneCutEquilibrium Vp Q PW a) :
    ∫ lam in Set.Icc (-a) a, paperUnnormDensity Q a lam = Real.pi ∧
    ∫ lam in Set.Icc (-a) a, paperUnnormDensity Q a lam ≠ 1 := by
  have hmass : ∫ lam in Set.Icc (-a) a, paperUnnormDensity Q a lam = Real.pi := by
    have hmul : ∫ lam in Set.Icc (-a) a, (Real.pi)⁻¹ * paperUnnormDensity Q a lam = 1 := by
      refine (integral_congr_ae (ae_of_all _ fun lam ↦ ?_)).trans heq.unit_mass
      simp only [paperUnnormDensity, oneCutEquilibriumDensity_def]
      split_ifs <;> ring
    rw [integral_const_mul] at hmul
    exact ((inv_mul_eq_one₀ Real.pi_ne_zero).mp hmul).symm
  exact ⟨hmass, hmass ▸ (by linarith [Real.two_le_pi] : Real.pi ≠ 1)⟩

/-- Concrete `Eq. (9)` mass mismatch for the harmonic and quartic equilibrium densities. -/
theorem integral_paperUnnormDensity_harmonic_quartic_ne_one :
    (∫ lam in Set.Icc (-harmonicEdge) harmonicEdge,
        paperUnnormDensity 1 harmonicEdge lam = Real.pi ∧
      ∫ lam in Set.Icc (-harmonicEdge) harmonicEdge,
        paperUnnormDensity 1 harmonicEdge lam ≠ 1) ∧
    (∫ lam in Set.Icc (-quarticEdge) quarticEdge,
        paperUnnormDensity (quarticQ quarticEdge) quarticEdge lam = Real.pi ∧
      ∫ lam in Set.Icc (-quarticEdge) quarticEdge,
        paperUnnormDensity (quarticQ quarticEdge) quarticEdge lam ≠ 1) :=
  ⟨integral_paperUnnormDensity_eq_pi isOneCutEquilibrium_harmonic,
   integral_paperUnnormDensity_eq_pi isOneCutEquilibrium_quartic⟩

/-- Repaired angular prefactor `q(ξ) / (a sinh χ q(χ))` vs `Eq. (50)`'s
`q(ξ) / (a sinh χ' q(χ))` (`mainNPB.tex:437`). -/
noncomputable def eq50RepairedPrefactor (q : ℂ → ℂ) (a ξ χ : ℂ) : ℂ :=
  q ξ / (a * Complex.sinh χ * q χ)

/-- Angular prefactor `q(ξ) / (a sinh χ' q(χ))` printed with primed `sinh χ'` in `Eq. (50)`
(`mainNPB.tex:437`). -/
noncomputable def eq50PaperPrefactor (q : ℂ → ℂ) (a ξ χ χ' : ℂ) : ℂ :=
  q ξ / (a * Complex.sinh χ' * q χ)

/-- The Jacobian `δ(a cosh ξ - a cosh χ') = (a |sinh χ'|)⁻¹ δ(ξ - χ')` cancels `a sinh ξ` in `R`
(`Eq. (46)`) at `ξ = χ'`, leaving `sinh χ` (not `sinh χ'`) in the denominator (`Eq. (50)`). -/
theorem eq50_repaired_vs_paper_ne {q : ℂ → ℂ} {a ξ χ χ' : ℂ} (ha : a ≠ 0) (hqξ : q ξ ≠ 0)
    (hqχ : q χ ≠ 0) (hsχ : Complex.sinh χ ≠ 0) (hsχ' : Complex.sinh χ' ≠ 0)
    (hne : Complex.sinh χ ≠ Complex.sinh χ') :
    eq50RepairedPrefactor q a ξ χ ≠ eq50PaperPrefactor q a ξ χ χ' := by
  intro heq
  rw [eq50RepairedPrefactor, eq50PaperPrefactor] at heq
  have hden1 : a * Complex.sinh χ * q χ ≠ 0 := mul_ne_zero (mul_ne_zero ha hsχ) hqχ
  have hden2 : a * Complex.sinh χ' * q χ ≠ 0 := mul_ne_zero (mul_ne_zero ha hsχ') hqχ
  have hmul := (div_eq_div_iff hden1 hden2).mp heq
  have hmul' : q ξ * (a * (Complex.sinh χ' * q χ)) = q ξ * (a * (Complex.sinh χ * q χ)) := by
    linear_combination hmul
  have hden_eq : a * (Complex.sinh χ' * q χ) = a * (Complex.sinh χ * q χ) :=
    mul_left_cancel₀ hqξ hmul'
  exact hne (mul_right_cancel₀ hqχ (mul_left_cancel₀ ha hden_eq)).symm

/-- Concrete `Eq. (50)` counterexample at `q = 1, a = 1, χ = 1, χ' = 2`. -/
theorem eq50_repaired_vs_paper_concrete :
    eq50RepairedPrefactor (fun _ ↦ 1) 1 2 1 ≠ eq50PaperPrefactor (fun _ ↦ 1) 1 2 1 2 := by
  have hsh_pos : ∀ x : ℝ, 0 < x → 0 < Real.sinh x := fun x hx ↦ by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
  have hs1 : Complex.sinh (1 : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_one, Complex.sinh_ofReal_re, Complex.zero_re] at hre
    linarith [hsh_pos 1 zero_lt_one]
  have hs2 : Complex.sinh (2 : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_ofNat, Complex.sinh_ofReal_re, Complex.zero_re] at hre
    linarith [hsh_pos 2 zero_lt_two]
  have hne : Complex.sinh (1 : ℂ) ≠ Complex.sinh (2 : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_re] at hre
    have h12 : Real.sinh 1 < Real.sinh 2 := by
      rw [Real.sinh_eq, Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2),
        Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)]
    linarith
  exact eq50_repaired_vs_paper_ne one_ne_zero one_ne_zero one_ne_zero hs1 hs2 hne

/-- Paper's un-normalized `Eq. (61)` harmonic trigonometric formula (`(4 π β N^2)⁻¹` instead of
`(8 π^2 β N^2)⁻¹`, `mainNPB.tex:535–545`). -/
noncomputable def sec51PaperCorrTrig (β N t theta thetap : ℝ) : ℝ :=
  (4 * Real.pi * β * N ^ 2)⁻¹ * (Real.sin theta * Real.sin thetap)⁻¹ *
    (((Complex.sinh (((t : ℂ) + Complex.I * ((theta + thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re +
      ((Complex.sinh (((t : ℂ) + Complex.I * ((theta - thetap : ℝ) : ℂ)) / 2) ^ 2)⁻¹).re)

/-- `Eq. (61)` disagrees with the true harmonic density correlation `harmonicDensityCorr` whenever
`harmonicDensityCorr ≠ 0`, witnessed explicitly at `t = 1, θ = π/4, θ' = π/4`. -/
theorem sec51PaperCorrTrig_ne_harmonicDensityCorr {β N : ℝ} (hβ : 0 < β) (hN : 0 < N) :
    sec51PaperCorrTrig β N 1 (Real.pi / 4) (Real.pi / 4) ≠
      harmonicDensityCorr β N 1 (harmonicEdge * Real.cos (Real.pi / 4))
        (harmonicEdge * Real.cos (Real.pi / 4)) := by
  rw [← harmonicDensityCorrTrig_eq_harmonicDensityCorr
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ zero_le_one (Or.inl one_ne_zero)]
  intro heq
  set B : ℝ := (Real.sin (Real.pi / 4) * Real.sin (Real.pi / 4))⁻¹ *
    (((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 + Real.pi / 4 : ℝ) : ℂ)) / 2) ^
        2)⁻¹).re +
      ((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 - Real.pi / 4 : ℝ) : ℂ)) / 2) ^
        2)⁻¹).re)
  have hB : 0 < B := by
    have hpi2 : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    have htot : (((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 + Real.pi / 4 : ℝ) : ℂ)) /
        2) ^ 2)⁻¹).re + ((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 - Real.pi / 4 : ℝ) :
        ℂ)) / 2) ^ 2)⁻¹).re) > 0 := by
      have hre2 : (((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 + Real.pi / 4 : ℝ) : ℂ)) /
          2) ^ 2)⁻¹).re) = (-2 : ℝ) / Real.cosh 1 ^ 2 := by
        rw [hpi2]
        set z : ℂ := ((1 : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) / 2
        have hre : Complex.sinh z =
            (((Real.sinh (1 / 2) : ℝ) : ℂ) + Complex.I * ((Real.cosh (1 / 2) : ℝ) : ℂ)) *
              ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
          rw [show z = ((1 / 2 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
            dsimp [z]; push_cast; ring, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
            ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
          push_cast; ring
        have hsq : Complex.sinh z ^ 2 =
            (-(1 / 2 : ℂ) + (Complex.I / 2) * ((Real.sinh 1 : ℝ) : ℂ)) := by
          rw [hre, mul_pow]
          have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
            rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hsh : 2 * Real.sinh (1 / 2) * Real.cosh (1 / 2) = Real.sinh 1 := by
            have := Real.sinh_add (1 / 2 : ℝ) (1 / 2)
            rw [add_halves] at this
            linarith
          rw [hs2, add_sq, mul_pow, Complex.I_sq]
          have hre_c : ((Real.sinh (1 / 2) : ℝ) : ℂ) ^ 2 -
              ((Real.cosh (1 / 2) : ℝ) : ℂ) ^ 2 = -1 := by
            exact_mod_cast (by linarith [Real.cosh_sq_sub_sinh_sq (1 / 2)] :
              Real.sinh (1 / 2) ^ 2 - Real.cosh (1 / 2) ^ 2 = -1)
          have him_c : 2 * ((Real.sinh (1 / 2) : ℝ) : ℂ) * ((Real.cosh (1 / 2) : ℝ) : ℂ) =
              ((Real.sinh 1 : ℝ) : ℂ) := by exact_mod_cast hsh
          linear_combination (1 / 2 : ℂ) * hre_c + (Complex.I / 2) * him_c
        rw [Complex.inv_re, hsq]
        have hnorm : Complex.normSq (-(1 / 2 : ℂ) + (Complex.I / 2) * ((Real.sinh 1 : ℝ) : ℂ)) =
            Real.cosh 1 ^ 2 / 4 := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
            Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          linear_combination -(Real.cosh_sq_sub_sinh_sq 1) / 4
        rw [hnorm]
        simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have h0_val : ((Complex.sinh (((1 : ℂ) + Complex.I * ((Real.pi / 4 - Real.pi / 4 : ℝ) : ℂ)) /
          2) ^ 2)⁻¹).re = 2 / (Real.cosh 1 - 1) := by
        rw [sub_self, Complex.ofReal_zero, mul_zero, add_zero,
          show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sinh,
          ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
        have hch1 : Real.cosh 1 - 1 = 2 * Real.sinh (1 / 2) ^ 2 := by
          have := Real.cosh_add (1 / 2 : ℝ) (1 / 2)
          rw [add_halves] at this
          linear_combination this + Real.cosh_sq_sub_sinh_sq (1 / 2)
        have hsh_ne : Real.sinh (1 / 2 : ℝ) ≠ 0 := by
          rw [Real.sinh_eq]
          linarith [Real.exp_lt_exp.mpr (by norm_num : -(1 / 2 : ℝ) < 1 / 2)]
        rw [hch1]; field_simp [hsh_ne]
      have hc1_gt1 : 1 < Real.cosh 1 := by
        have he := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        have hpos_m1 : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
        rw [Real.cosh_eq]; linarith
      rw [hre2, h0_val]
      have hsub_pos : 0 < Real.cosh 1 - 1 := by linarith
      have hch_pos : 0 < Real.cosh 1 ^ 2 := by positivity
      rw [div_add_div _ _ hch_pos.ne' hsub_pos.ne']
      have hpos_num : 0 < (-2 : ℝ) * (Real.cosh 1 - 1) + Real.cosh 1 ^ 2 * 2 := by nlinarith
      exact div_pos hpos_num (mul_pos hch_pos hsub_pos)
    dsimp only [B]
    exact mul_pos (inv_pos.mpr (by rw [Real.sin_pi_div_four]; positivity)) htot
  have heq' : (4 * Real.pi * β * N ^ 2)⁻¹ * B = (8 * Real.pi ^ 2 * β * N ^ 2)⁻¹ * B := by
    simpa [sec51PaperCorrTrig, harmonicDensityCorrTrig_def, B, mul_assoc] using heq
  exact repaired_eq61_factor_ne_paper hβ.ne' hN.ne' (mul_right_cancel₀ hB.ne' heq').symm

/-- `Eq. (72)` (`mainNPB.tex:627`) prints `+` instead of `×` before the 4-term hyperbolic
bracket: at `θ = π/3, θ' = π/2` the bracket vanishes identically while the prefactor `P > 0`,
so `P + bracket ≠ P * bracket` for all `β > 0, N > 0, a > 0, t : ℝ`. -/
theorem sec52_eq72_plus_vs_mul_ne {β N a t : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a) :
    let χ₁ : ℂ := (Real.log ((1 + Real.sqrt 3) / Real.sqrt 2) : ℂ) - (Real.pi / 2 : ℂ) * Complex.I
    let θ : ℝ := Real.pi / 3
    let θ' : ℝ := Real.pi / 2
    let P : ℝ := 3 * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) /
      (8 * Real.pi ^ 2 * β * N ^ 2 * a ^ 2) / (Real.sin θ * Real.sin θ')
    let B : ℂ :=
      (Complex.sinh (-(Complex.I * (θ : ℂ)) + χ₁) ^ 2 *
        Complex.sinh ((χ₁ - Complex.I * (θ' : ℂ)) / 2) ^ 2)⁻¹ +
      (Complex.sinh (Complex.I * (θ : ℂ) + starRingEnd ℂ χ₁) ^ 2 *
        Complex.sinh ((starRingEnd ℂ χ₁ - Complex.I * (θ' : ℂ)) / 2) ^ 2)⁻¹ +
      (Complex.sinh (-(Complex.I * (θ : ℂ)) + χ₁) ^ 2 *
        Complex.sinh ((χ₁ + Complex.I * (θ' : ℂ)) / 2) ^ 2)⁻¹ +
      (Complex.sinh (Complex.I * (θ : ℂ) + starRingEnd ℂ χ₁) ^ 2 *
        Complex.sinh ((starRingEnd ℂ χ₁ + Complex.I * (θ' : ℂ)) / 2) ^ 2)⁻¹
    (P : ℂ) + B ≠ (P : ℂ) * B := by
  intro χ₁ θ θ' P B heq
  have hexp1 : Complex.exp χ₁ = -Complex.I * (((1 + Real.sqrt 3) / Real.sqrt 2 : ℝ) : ℂ) := by
    dsimp only [χ₁]
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (by positivity),
      show (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp; ring
  have h13 : 1 + (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + Real.sqrt 3).ne'
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne0_e (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hexp_inv : Complex.exp (-χ₁) =
      Complex.I * ((Real.sqrt 2 / (1 + Real.sqrt 3) : ℝ) : ℂ) := by
    rw [Complex.exp_neg, hexp1]; push_cast; field_simp [h13, h2ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hcosh1 : Complex.cosh χ₁ = -Complex.I / (Real.sqrt 2 : ℂ) := by
    have hc : Complex.cosh χ₁ = (Complex.exp χ₁ + Complex.exp (-χ₁)) / 2 := by
      linear_combination Complex.two_cosh χ₁ / 2
    rw [hc, hexp1, hexp_inv]; push_cast; field_simp [h13, h2ne]
    ring_nf; rw [hsq2, hsq3]; ring
  have hsinh1 : Complex.sinh χ₁ = -Complex.I * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)) := by
    have hs : Complex.sinh χ₁ = (Complex.exp χ₁ - Complex.exp (-χ₁)) / 2 := by
      linear_combination Complex.two_sinh χ₁ / 2
    rw [hs, hexp1, hexp_inv]; push_cast; field_simp [h13, h2ne]
    ring_nf; rw [hsq2, hsq3]; ring
  have hcos3 : Complex.cosh (Complex.I * (θ : ℂ)) = 1 / 2 := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    simp [θ, Real.cos_pi_div_three]
  have hsin3 : Complex.sinh (Complex.I * (θ : ℂ)) = Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    simp [θ, Real.sin_pi_div_three]; ring
  have hs_val : Complex.sinh (-(Complex.I * (θ : ℂ)) + χ₁) =
      -((Real.sqrt 3 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (1 + Complex.I) := by
    rw [show -(Complex.I * (θ : ℂ)) + χ₁ = χ₁ - Complex.I * (θ : ℂ) by ring, Complex.sinh_sub,
      hsinh1, hcosh1, hcos3, hsin3]
    push_cast
    field_simp [h2ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hs_sq : Complex.sinh (-(Complex.I * (θ : ℂ)) + χ₁) ^ 2 = (3 / 4 : ℂ) * Complex.I := by
    rw [hs_val, mul_pow, neg_sq, ← Complex.ofReal_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    have hi : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
    rw [hi]
    push_cast
    ring
  have hs_conj : Complex.sinh (Complex.I * (θ : ℂ) + starRingEnd ℂ χ₁) ^ 2 =
      -(3 / 4 : ℂ) * Complex.I := by
    have hc : Complex.I * (θ : ℂ) + starRingEnd ℂ χ₁ =
        starRingEnd ℂ (-(Complex.I * (θ : ℂ)) + χ₁) := by
      simp [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hc, Complex.sinh_conj, ← map_pow, hs_sq]
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_I]
  have hhalf_sq (w : ℂ) : Complex.sinh (w / 2) ^ 2 = (Complex.cosh w - 1) / 2 := by
    have h1 := Complex.cosh_two_mul (w / 2)
    have h2 := Complex.cosh_sq_sub_sinh_sq (w / 2)
    rw [show 2 * (w / 2) = w by ring] at h1
    linear_combination -(h1 + h2) / 2
  have hcos2 : Complex.cosh (Complex.I * (θ' : ℂ)) = 0 := by
    rw [mul_comm, Complex.cosh_mul_I, ← Complex.ofReal_cos]
    simp [θ', Real.cos_pi_div_two]
  have hsin2 : Complex.sinh (Complex.I * (θ' : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    simp [θ', Real.sin_pi_div_two]
  have hm_sq : Complex.sinh ((χ₁ - Complex.I * (θ' : ℂ)) / 2) ^ 2 =
      (-((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 := by
    rw [hhalf_sq, Complex.cosh_sub, hcosh1, hsinh1, hcos2, hsin2]
    push_cast
    field_simp [h2ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hp_sq : Complex.sinh ((χ₁ + Complex.I * (θ' : ℂ)) / 2) ^ 2 =
      (((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 := by
    rw [hhalf_sq, Complex.cosh_add, hcosh1, hsinh1, hcos2, hsin2]
    push_cast
    field_simp [h2ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hm_conj : Complex.sinh ((starRingEnd ℂ χ₁ - Complex.I * (θ' : ℂ)) / 2) ^ 2 =
      (((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 := by
    have hc : (starRingEnd ℂ χ₁ - Complex.I * (θ' : ℂ)) / 2 =
        starRingEnd ℂ ((χ₁ + Complex.I * (θ' : ℂ)) / 2) := by
      simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hc, Complex.sinh_conj, ← map_pow, hp_sq]
    simp [map_div₀, map_sub, map_ofNat, Complex.conj_ofReal]
  have hp_conj : Complex.sinh ((starRingEnd ℂ χ₁ + Complex.I * (θ' : ℂ)) / 2) ^ 2 =
      (-((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 := by
    have hc : (starRingEnd ℂ χ₁ + Complex.I * (θ' : ℂ)) / 2 =
        starRingEnd ℂ ((χ₁ - Complex.I * (θ' : ℂ)) / 2) := by
      simp [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    rw [hc, Complex.sinh_conj, ← map_pow, hm_sq]
    simp [map_div₀, map_sub, map_neg, map_ofNat, Complex.conj_ofReal]
  have hB0 : B = 0 := by
    dsimp only [B]
    rw [hs_sq, hs_conj, hm_sq, hp_sq, hm_conj, hp_conj]
    have hne1 : (-((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 ≠ 0 := by
      have hpos : (0 : ℝ) < Real.sqrt 3 / Real.sqrt 2 + 1 := by positivity
      have hne' : -((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      exact div_ne_zero hne' two_ne_zero
    have hne2 : (((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1) / 2 ≠ 0 := by
      have hgt : (1 : ℝ) < Real.sqrt 3 / Real.sqrt 2 := by
        rw [one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hne' : ((Real.sqrt 3 / Real.sqrt 2 : ℝ) : ℂ) - 1 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      exact div_ne_zero hne' two_ne_zero
    field_simp [Complex.I_ne_zero, hne1, hne2]
    ring
  rw [hB0, add_zero, mul_zero] at heq
  have hP0 : P ≠ 0 := by
    dsimp only [P, θ, θ']
    rw [Real.sin_pi_div_three, Real.sin_pi_div_two]
    have hexp_ne : Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) ≠ 0 := (Real.exp_pos _).ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    positivity
  exact hP0 (Complex.ofReal_eq_zero.mp heq)

/-- Repaired `Eq. (73)` algebraic right-hand side (`mainNPB.tex:639–641`), replacing `√(a^2 - λ'^2)`
in the second numerator term by `√(a^2 - λ^2)`. Note: this states only the exact trigonometric-to-
algebraic equivalence with `Eq. (72)`, not validity as a dynamical correlation. -/
noncomputable def sec52Eq73Repaired (β N a t lam lamp : ℝ) : ℝ :=
  12 * a ^ 3 / (β * N ^ 2 * Real.pi ^ 2) * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) *
    ((a * (4 * lam ^ 2 - a ^ 2) * (4 * lamp ^ 2 - a ^ 2) +
      Real.sqrt 6 * lam * lamp * Real.sqrt (a ^ 2 - lam ^ 2) * (5 * a ^ 2 - 2 * lamp ^ 2)) /
      (Real.sqrt (a ^ 2 - lam ^ 2) * Real.sqrt (a ^ 2 - lamp ^ 2) *
        (2 * lam ^ 2 + a ^ 2) ^ 2 * (2 * lamp ^ 2 + a ^ 2) ^ 2))

/-- Paper's misprinted `Eq. (73)` algebraic right-hand side with `√(a^2 - λ'^2)` instead of
`√(a^2 - λ^2)` in the second numerator term (`mainNPB.tex:639–641`). -/
noncomputable def sec52Eq73Paper (β N a t lam lamp : ℝ) : ℝ :=
  12 * a ^ 3 / (β * N ^ 2 * Real.pi ^ 2) * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) *
    ((a * (4 * lam ^ 2 - a ^ 2) * (4 * lamp ^ 2 - a ^ 2) +
      Real.sqrt 6 * lam * lamp * Real.sqrt (a ^ 2 - lamp ^ 2) * (5 * a ^ 2 - 2 * lamp ^ 2)) /
      (Real.sqrt (a ^ 2 - lam ^ 2) * Real.sqrt (a ^ 2 - lamp ^ 2) *
        (2 * lam ^ 2 + a ^ 2) ^ 2 * (2 * lamp ^ 2 + a ^ 2) ^ 2))

/-- Exact trigonometric-to-algebraic equivalence between `sec52AsympQuarticDensityTrig`
(`Eq. (72)`) and `sec52Eq73Repaired` under `λ = a cos θ, λ' = a cos θ'` for `θ, θ' ∈ (0, π)`. -/
theorem sec52Eq73Repaired_eq_eq72 {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a)
    (t : ℝ) {θ θ' : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (hθ' : θ' ∈ Set.Ioo 0 Real.pi) :
    sec52Eq73Repaired β N a t (a * Real.cos θ) (a * Real.cos θ') =
      sec52AsympQuarticDensityTrig β N a t θ θ' := by
  have hst := Real.sin_pos_of_mem_Ioo hθ
  have hstp := Real.sin_pos_of_mem_Ioo hθ'
  have hs1 : Real.sqrt (a ^ 2 - (a * Real.cos θ) ^ 2) = a * Real.sin θ := by
    rw [show a ^ 2 - (a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 by
      linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq θ,
      Real.sqrt_sq (mul_pos ha hst).le]
  have hs2 : Real.sqrt (a ^ 2 - (a * Real.cos θ') ^ 2) = a * Real.sin θ' := by
    rw [show a ^ 2 - (a * Real.cos θ') ^ 2 = (a * Real.sin θ') ^ 2 by
      linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq θ',
      Real.sqrt_sq (mul_pos ha hstp).le]
  have hc2t : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc2tp : Real.cos (2 * θ') = 2 * Real.cos θ' ^ 2 - 1 := Real.cos_two_mul θ'
  have h2c1 : 2 + (2 * Real.cos θ ^ 2 - 1) = 2 * Real.cos θ ^ 2 + 1 := by ring
  have h2c2 : 2 + (2 * Real.cos θ' ^ 2 - 1) = 2 * Real.cos θ' ^ 2 + 1 := by ring
  have h2a1 : 2 * (a * Real.cos θ) ^ 2 + a ^ 2 = a ^ 2 * (2 * Real.cos θ ^ 2 + 1) := by ring
  have h2a2 : 2 * (a * Real.cos θ') ^ 2 + a ^ 2 = a ^ 2 * (2 * Real.cos θ' ^ 2 + 1) := by ring
  have hc1_ne : 2 * Real.cos θ ^ 2 + 1 ≠ 0 := by positivity
  have hc2_ne : 2 * Real.cos θ' ^ 2 + 1 ≠ 0 := by positivity
  rw [sec52Eq73Repaired, sec52AsympQuarticDensityTrig_def, hs1, hs2, hc2t, hc2tp,
    h2c1, h2c2, h2a1, h2a2]
  field_simp [hβ.ne', hN.ne', ha.ne', Real.pi_ne_zero, hst.ne', hstp.ne', hc1_ne, hc2_ne]
  ring

/-- Counterexample showing `Eq. (73)` as printed (`sec52Eq73Paper`) disagrees with
`sec52Eq73Repaired` (and `Eq. (72)`) at `θ = π/3, θ' = π/4` (`λ = a/2, λ' = a/√2`). -/
theorem sec52Eq73Paper_ne_repaired {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a) (t : ℝ) :
    sec52Eq73Paper β N a t (a / 2) (a / Real.sqrt 2) ≠
      sec52Eq73Repaired β N a t (a / 2) (a / Real.sqrt 2) := by
  dsimp only [sec52Eq73Paper, sec52Eq73Repaired]
  intro heq
  have hpref : 12 * a ^ 3 / (β * N ^ 2 * Real.pi ^ 2) * Real.exp (-(a ^ 2 * Real.sqrt 3 * t)) ≠ 0
    := by positivity
  have hcan := mul_left_cancel₀ hpref heq
  have h1 : Real.sqrt (a ^ 2 - (a / 2) ^ 2) = a * Real.sqrt 3 / 2 := by
    rw [show a ^ 2 - (a / 2) ^ 2 = (a / 2) ^ 2 * 3 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]; ring
  have h2 : Real.sqrt (a ^ 2 - (a / Real.sqrt 2) ^ 2) = a / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hsq2, show a ^ 2 - a ^ 2 / 2 = a ^ 2 / 2 by ring, Real.sqrt_div (sq_nonneg a),
      Real.sqrt_sq ha.le]
  have hden0 : Real.sqrt (a ^ 2 - (a / 2) ^ 2) * Real.sqrt (a ^ 2 - (a / Real.sqrt 2) ^ 2) *
      (2 * (a / 2) ^ 2 + a ^ 2) ^ 2 * (2 * (a / Real.sqrt 2) ^ 2 + a ^ 2) ^ 2 ≠ 0 := by
    rw [h1, h2]; positivity
  have hnum := (div_eq_div_iff hden0 hden0).mp hcan
  have hnum_eq := mul_right_cancel₀ hden0 hnum
  have hdiff : Real.sqrt 6 * (a / 2) * (a / Real.sqrt 2) *
      (Real.sqrt (a ^ 2 - (a / Real.sqrt 2) ^ 2) - Real.sqrt (a ^ 2 - (a / 2) ^ 2)) *
      (5 * a ^ 2 - 2 * (a / Real.sqrt 2) ^ 2) = 0 := by
    linear_combination hnum_eq
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5_ne : 5 * a ^ 2 - 2 * (a / Real.sqrt 2) ^ 2 ≠ 0 := by
    rw [div_pow, hsq2]
    have hpos : 0 < 5 * a ^ 2 - 2 * (a ^ 2 / 2) := by linarith [sq_pos_of_pos ha]
    exact hpos.ne'
  have hfac := ((mul_eq_zero.mp hdiff).resolve_right h5_ne)
  have hsqrt_eq : Real.sqrt (a ^ 2 - (a / Real.sqrt 2) ^ 2) = Real.sqrt (a ^ 2 - (a / 2) ^ 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (by positivity))
  rw [h1, h2] at hsqrt_eq
  have hsq_eq := congrArg (· ^ 2) hsqrt_eq
  rw [div_pow, hsq2, div_pow, mul_pow, Real.sq_sqrt (by norm_num)] at hsq_eq
  nlinarith [sq_pos_of_pos ha]

/-- For the true octic cut half-width `octicEdge ^ 8 = 128/35`, the real imaginary-axis
relaxation rate `r₁` satisfies `r₁.re < -5.2 < -3.7`, showing why the `-3.7` numerical value at
`mainNPB.tex:669` corresponds to the `a^8 = 64/35` misprint of `mainNPB.tex:683` rather than
`128/35`. -/
theorem octicEdge_relaxation_rate_lt :
    ∃ (u₁ : ℝ) (z₁ : ℂ), u₁ ∈ Set.Ioo (-33 / 50 : ℝ) (-13 / 20) ∧
      ((octicQ octicEdge).map (algebraMap ℝ ℂ)).eval z₁ = 0 ∧
      let r₁ := ((octicQ octicEdge).derivative.map (algebraMap ℝ ℂ)).eval z₁ *
        cutSqrt octicEdge z₁
      r₁.im = 0 ∧ r₁.re < -52 / 10 ∧ r₁.re < -37 / 10 := by
  obtain ⟨u₁, z₁, _, _, hu₁, _, _, _, _, _, _, _, hfac, hr⟩ :=
    octicQ_factor_roots_and_scales octicEdge_pos
  have hroot₁ : ((octicQ octicEdge).map (algebraMap ℝ ℂ)).eval z₁ = 0 := by
    rw [hfac z₁, sub_self, zero_mul, zero_mul]
  have h6_gt : (26 / 10 : ℝ) < octicEdge ^ 6 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    have hpow : (octicEdge ^ 6) ^ 4 = (octicEdge ^ 8) ^ 3 := by ring
    rw [hpow, octicEdge_pow_eight]
    norm_num
  obtain ⟨him, hlt, _, _, _⟩ := hr
  exact ⟨u₁, z₁, hu₁, hroot₁, him, by linarith, by linarith⟩

/-- Real tanh-parameter `u(τ) ∈ [1/2, 1/√3)` along the lower imaginary-axis quartic
characteristic (`Eq. (89)`). -/
noncomputable def quarticImagCharU (a τ : ℝ) : ℝ :=
  let r₀ := (2 + Real.sqrt 3) / (2 - Real.sqrt 3)
  let e := r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * τ)
  (Real.sqrt 3)⁻¹ * ((e - 1) / (e + 1))

/-- Explicit global lower-imaginary-axis quartic characteristic
`ζ(τ) = -i a u(τ) / √(1 - u(τ)^2)` solving `dζ/dτ = Q(ζ) √(ζ^2 - a^2)` for all `τ ≥ 0`
and converging exponentially to `z₁ = -i a / √2`. -/
noncomputable def quarticImagChar (a τ : ℝ) : ℂ :=
  -Complex.I * ((a * quarticImagCharU a τ / Real.sqrt (1 - quarticImagCharU a τ ^ 2) : ℝ) : ℂ)

private lemma quarticImagCharU_bounds (a : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    1 / 2 ≤ quarticImagCharU a τ ∧ quarticImagCharU a τ < (Real.sqrt 3)⁻¹ ∧
    1 - 3 * quarticImagCharU a τ ^ 2 ≤
      4 * ((2 - Real.sqrt 3) / (2 + Real.sqrt 3)) * Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set r₀ := (2 + Real.sqrt 3) / (2 - Real.sqrt 3)
  set e := r₀ * Real.exp (a ^ 2 * Real.sqrt 3 * τ)
  have hr₀_pos : 0 < r₀ := div_pos (by linarith) (by linarith)
  have hexp_ge : 1 ≤ Real.exp (a ^ 2 * Real.sqrt 3 * τ) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (sq_nonneg a) h3_pos.le) hτ)
  have hr₀_ge : r₀ ≤ e := by nlinarith
  have he_pos : 0 < e := mul_pos hr₀_pos (Real.exp_pos _)
  have hlb : 1 / 2 ≤ quarticImagCharU a τ := by
    rw [quarticImagCharU]
    change 1 / 2 ≤ (Real.sqrt 3)⁻¹ * ((e - 1) / (e + 1))
    rw [← div_eq_inv_mul, le_div_iff₀ h3_pos, le_div_iff₀ (by linarith)]
    have h1 : (2 + Real.sqrt 3) ≤ (2 - Real.sqrt 3) * e := by
      have := mul_le_mul_of_nonneg_left hr₀_ge (by linarith : 0 ≤ 2 - Real.sqrt 3)
      dsimp only [r₀] at this
      rwa [mul_div_cancel₀ _ (by linarith : 2 - Real.sqrt 3 ≠ 0)] at this
    linarith
  have hub : quarticImagCharU a τ < (Real.sqrt 3)⁻¹ := by
    rw [quarticImagCharU]
    change (Real.sqrt 3)⁻¹ * ((e - 1) / (e + 1)) < (Real.sqrt 3)⁻¹
    rw [mul_lt_iff_lt_one_right (inv_pos.mpr h3_pos), div_lt_one (by linarith)]
    linarith
  have hdiff : 1 - 3 * quarticImagCharU a τ ^ 2 ≤
      4 * ((2 - Real.sqrt 3) / (2 + Real.sqrt 3)) * Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) := by
    have heq1 : 1 - 3 * quarticImagCharU a τ ^ 2 = 4 * e / (e + 1) ^ 2 := by
      rw [quarticImagCharU]
      change 1 - 3 * ((Real.sqrt 3)⁻¹ * ((e - 1) / (e + 1))) ^ 2 = 4 * e / (e + 1) ^ 2
      field_simp [h3_pos.ne', (by linarith : e + 1 ≠ 0)]
      rw [h3sq]
      ring
    have hle1 : 4 * e / (e + 1) ^ 2 ≤ 4 / e := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 2) he_pos]
      nlinarith
    have hinv : 4 / e =
        4 * ((2 - Real.sqrt 3) / (2 + Real.sqrt 3)) * Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) := by
      dsimp only [e, r₀]
      rw [Real.exp_neg]
      field_simp [(by linarith : 2 - Real.sqrt 3 ≠ 0), (by linarith : 2 + Real.sqrt 3 ≠ 0),
        (Real.exp_pos (a ^ 2 * Real.sqrt 3 * τ)).ne']
    exact heq1 ▸ hle1.trans_eq hinv
  exact ⟨hlb, hub, hdiff⟩

private lemma hasDerivAt_quarticImagCharU (a τ : ℝ) :
    HasDerivAt (quarticImagCharU a) ((a ^ 2 / 2) * (1 - 3 * quarticImagCharU a τ ^ 2)) τ := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set r₀ := (2 + Real.sqrt 3) / (2 - Real.sqrt 3)
  have hr₀ : 0 < r₀ := div_pos (by linarith) (by linarith)
  let κ := a ^ 2 * Real.sqrt 3
  let E : ℝ → ℝ := fun t ↦ r₀ * Real.exp (κ * t)
  have hE : ∀ t, HasDerivAt E (r₀ * (κ * Real.exp (κ * t))) t := fun t ↦ by
    have hd := (((hasDerivAt_id' t).const_mul κ).exp).const_mul r₀
    simpa [E, mul_comm, mul_assoc] using hd
  have hden : E τ + 1 ≠ 0 := by
    have : 0 < E τ := mul_pos hr₀ (Real.exp_pos _)
    linarith
  have hd := (((hE τ).sub_const 1).div ((hE τ).add_const 1) hden).const_mul (Real.sqrt 3)⁻¹
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hu_eq : quarticImagCharU a τ = (Real.sqrt 3)⁻¹ * ((E τ - 1) / (E τ + 1)) := rfl
  rw [hu_eq]
  dsimp only [E, κ] at hden ⊢
  rw [mul_pow, inv_pow, h3sq]
  field_simp [hden, h3_pos.ne']
  ring

private lemma quarticImagChar_props {a : ℝ} (ha : 0 < a) {τ : ℝ} (hτ : 0 ≤ τ) :
    (quarticImagChar a τ).im < 0 ∧
    quarticImagChar a τ ∉ Complex.ofReal '' Set.Icc (-a) a ∧
    HasDerivAt (quarticImagChar a) (charVectorField (quarticQ a) a (quarticImagChar a τ)) τ ∧
    ‖((quarticQ a).map (algebraMap ℝ ℂ)).eval (quarticImagChar a τ)‖ ≤
      3 * a ^ 2 * ((2 - Real.sqrt 3) / (2 + Real.sqrt 3)) *
        Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) ∧
    ‖cutSqrt a (quarticImagChar a τ)‖ ≤ Real.sqrt (3 / 2) * a ∧
    ‖quarticImagChar a τ / cutSqrt a (quarticImagChar a τ)‖ ≤ 1 := by
  obtain ⟨hu_lb, hu_ub, hu_exp⟩ := quarticImagCharU_bounds a hτ
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3inv : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, h3sq]; norm_num
  set u := quarticImagCharU a τ
  have hu_pos : 0 < u := by linarith
  have hu_sq_lt : u ^ 2 < 1 / 3 := by
    rw [← h3inv]
    exact sq_lt_sq' (by linarith [inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))])
      hu_ub
  have h1u : 0 < 1 - u ^ 2 := by linarith
  have h1u_ge : 2 / 3 ≤ 1 - u ^ 2 := by linarith
  set y := a * u / Real.sqrt (1 - u ^ 2)
  have hy_pos : 0 < y := div_pos (mul_pos ha hu_pos) (Real.sqrt_pos.mpr h1u)
  have him : (quarticImagChar a τ).im = -y := by
    simp [quarticImagChar, y, u, Complex.neg_im, Complex.mul_im]
  have hnot : quarticImagChar a τ ∉ Complex.ofReal '' Set.Icc (-a) a :=
    notMem_cut_of_im_ne_e (him ▸ neg_lt_zero.mpr hy_pos).ne
  have hcs : cutSqrt a (quarticImagChar a τ) = -Complex.I * (Real.sqrt (y ^ 2 + a ^ 2) : ℂ) := by
    have hsq1 : (Real.sqrt (y ^ 2 + a ^ 2) : ℂ) ^ 2 = ((y ^ 2 + a ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hζ_eq : quarticImagChar a τ = -Complex.I * (y : ℂ) := by
      simp [quarticImagChar, y, u]
    have hsq : cutSqrt a (-Complex.I * (y : ℂ)) ^ 2 =
        (-Complex.I * (Real.sqrt (y ^ 2 + a ^ 2) : ℂ)) ^ 2 := by
      rw [cutSqrt_sq ha.ne', mul_pow, mul_pow, neg_sq, Complex.I_sq, hsq1]
      push_cast; ring
    rw [hζ_eq]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun heq ↦ ?_
    have him' := im_cutSqrt_sub_mul_I_neg (lam := 0) ha hy_pos
    rw [Complex.ofReal_zero, zero_sub, ← neg_mul, heq] at him'
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_im, mul_zero,
      Complex.I_im, Complex.ofReal_re, zero_add] at him'
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < y ^ 2 + a ^ 2)]
  have hrad_eq : Real.sqrt (y ^ 2 + a ^ 2) = a / Real.sqrt (1 - u ^ 2) := by
    have hsq_rad : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    have hya : y ^ 2 + a ^ 2 = a ^ 2 / (1 - u ^ 2) := by
      dsimp only [y]; rw [div_pow, mul_pow, hsq_rad]; field_simp [h1u.ne']; ring
    rw [hya, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  have hy2_eq : y ^ 2 = a ^ 2 * u ^ 2 / (1 - u ^ 2) := by
    dsimp only [y]; rw [div_pow, mul_pow, Real.sq_sqrt h1u.le]
  have hd_real : HasDerivAt (fun s ↦ a * quarticImagCharU a s /
      Real.sqrt (1 - quarticImagCharU a s ^ 2))
      ((a ^ 2 / 2 - y ^ 2) * Real.sqrt (y ^ 2 + a ^ 2)) τ := by
    have hdu := hasDerivAt_quarticImagCharU a τ
    have hd_num := hdu.const_mul a
    have hd_sub : HasDerivAt (fun s ↦ 1 - quarticImagCharU a s ^ 2)
        (-(2 * u * ((a ^ 2 / 2) * (1 - 3 * u ^ 2)))) τ := by
      simpa [u] using ((hdu.pow 2).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hd_rad := hd_sub.sqrt h1u.ne'
    have hd_div := hd_num.div hd_rad (Real.sqrt_pos.mpr h1u).ne'
    refine hd_div.congr_deriv ?_
    have hsq_rad : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1u.le
    rw [hrad_eq, hy2_eq]
    change (a * (a ^ 2 / 2 * (1 - 3 * u ^ 2)) * Real.sqrt (1 - u ^ 2) -
        a * u * (-(2 * u * (a ^ 2 / 2 * (1 - 3 * u ^ 2))) / (2 * Real.sqrt (1 - u ^ 2)))) /
        Real.sqrt (1 - u ^ 2) ^ 2 =
      (a ^ 2 / 2 - a ^ 2 * u ^ 2 / (1 - u ^ 2)) * (a / Real.sqrt (1 - u ^ 2))
    rw [hsq_rad]
    field_simp [h1u.ne', (Real.sqrt_pos.mpr h1u).ne']
    rw [hsq_rad]
    ring
  have hd_c : HasDerivAt (quarticImagChar a)
      (charVectorField (quarticQ a) a (quarticImagChar a τ)) τ := by
    have hc := (hd_real.ofReal_comp).const_mul (-Complex.I)
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [quarticImagChar]
    · rw [charVectorField_def, eval_quarticQ_e, hcs, show quarticImagChar a τ = -Complex.I * (y : ℂ)
        by simp [quarticImagChar, y, u], mul_pow, neg_sq, Complex.I_sq, hrad_eq,
        ← Complex.ofReal_pow, hy2_eq]
      push_cast
      field_simp [ofReal_ne0_e h1u.ne']
      ring
  have hQ_norm : ‖((quarticQ a).map (algebraMap ℝ ℂ)).eval (quarticImagChar a τ)‖ ≤
      3 * a ^ 2 * ((2 - Real.sqrt 3) / (2 + Real.sqrt 3)) *
        Real.exp (-(a ^ 2 * Real.sqrt 3 * τ)) := by
    have hQ_eq : ((quarticQ a).map (algebraMap ℝ ℂ)).eval (quarticImagChar a τ) =
        ((a ^ 2 * (1 - 3 * u ^ 2) / (2 * (1 - u ^ 2)) : ℝ) : ℂ) := by
      rw [eval_quarticQ_e, show quarticImagChar a τ = -Complex.I * (y : ℂ) by
        simp [quarticImagChar, y, u], mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, hy2_eq]
      have h1uC : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1u.ne'
      push_cast; field_simp [h1uC]; ring
    rw [hQ_eq, Complex.norm_real, Real.norm_of_nonneg (by
      have h13 : 0 ≤ 1 - 3 * u ^ 2 := by linarith
      exact div_nonneg (mul_nonneg (sq_nonneg a) h13) (by linarith))]
    have h13 : 0 ≤ 1 - 3 * u ^ 2 := by linarith
    have hle_den : a ^ 2 * (1 - 3 * u ^ 2) / (2 * (1 - u ^ 2)) ≤
        (3 / 4 : ℝ) * a ^ 2 * (1 - 3 * u ^ 2) := by
      rw [div_le_iff₀ (by linarith)]
      have hcoeff : (1 : ℝ) ≤ (3 / 4) * (2 * (1 - u ^ 2)) := by linarith
      have := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (sq_nonneg a) h13)
      linarith
    have hle_exp := mul_le_mul_of_nonneg_left hu_exp (by positivity : 0 ≤ (3 / 4 : ℝ) * a ^ 2)
    nlinarith
  have hcs_norm : ‖cutSqrt a (quarticImagChar a τ)‖ ≤ Real.sqrt (3 / 2) * a := by
    rw [hcs, hrad_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ha.le (Real.sqrt_nonneg _))]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1u)]
    have h32 : a ≤ Real.sqrt (3 / 2) * a * Real.sqrt (1 - u ^ 2) := by
      have hmul : 1 ≤ Real.sqrt (3 / 2) * Real.sqrt (1 - u ^ 2) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.one_le_sqrt.mpr (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hmul ha.le]
    exact h32
  have hratio_norm : ‖quarticImagChar a τ / cutSqrt a (quarticImagChar a τ)‖ ≤ 1 := by
    have hr_eq : quarticImagChar a τ / cutSqrt a (quarticImagChar a τ) = (u : ℂ) := by
      rw [hcs, hrad_eq, show quarticImagChar a τ = -Complex.I * (y : ℂ) by
        simp [quarticImagChar, y, u]]
      dsimp only [y]
      push_cast
      field_simp [Complex.I_ne_zero, ofReal_ne0_e ha.ne',
        ofReal_ne0_e (Real.sqrt_pos.mpr h1u).ne']
    rw [hr_eq, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    have h3_gt1 : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    exact hu_ub.le.trans (inv_le_one_of_one_le₀ h3_gt1)
  exact ⟨him ▸ neg_lt_zero.mpr hy_pos, hnot, hd_c, hQ_norm, hcs_norm, hratio_norm⟩

/-- Convergence repair for `Eqs. (89)–(90)` (`mainNPB.tex:769–777`): contrary to the divergence
claim at `mainNPB.tex:776`, along off-real backward quartic characteristics
`ζ(s) = quarticImagChar a (t - s)` and `ζ'(s) = -quarticImagChar a (t' - s)`,
`appendixB_quartic_identity` holds everywhere on `(-∞, min t t']`, and
`s ↦ quarticAppendixBF a (ζ s) (ζ' s)` decays exponentially (`O(e^{2 a^2 √3 s})`) and is globally
`IntegrableOn` `Set.Iic (min t t')` for ALL `a > 0` and `t, t' : ℝ`. -/
theorem appendixB_quartic_integrableOn_Iic {a : ℝ} (ha : 0 < a) (t t' : ℝ) :
    let ζ : ℝ → ℂ := fun s ↦ quarticImagChar a (t - s)
    let ζ' : ℝ → ℂ := fun s ↦ -quarticImagChar a (t' - s)
    (∀ s ∈ Set.Iic (min t t'),
      ζ s ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      ζ' s ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      ζ s ≠ ζ' s ∧
      appendixBIntegrand (Polynomial.X ^ 3) (quarticQ a) a (ζ s) (ζ' s) =
        deriv (fun u ↦ appendixBH (quarticQ a) a (ζ u) (ζ' u)) s -
          quarticAppendixBF a (ζ s) (ζ' s)) ∧
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ quarticAppendixBF a (ζ s) (ζ' s))
      (Set.Iic (min t t')) MeasureTheory.volume := by
  intro ζ ζ'
  have hchar_neg {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) :
      charVectorField (quarticQ a) a (-z) = -charVectorField (quarticQ a) a z := by
    rw [charVectorField_def, charVectorField_def, eval_quarticQ_e, eval_quarticQ_e, neg_sq,
      cutSqrt_neg_of_one_lt (one_lt_norm_joukowskyOuter_of_notMem_Icc ha hz)]
    ring
  have hid : ∀ s ∈ Set.Iic (min t t'),
      ζ s ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      ζ' s ∉ Complex.ofReal '' Set.Icc (-a) a ∧
      ζ s ≠ ζ' s ∧
      appendixBIntegrand (Polynomial.X ^ 3) (quarticQ a) a (ζ s) (ζ' s) =
        deriv (fun u ↦ appendixBH (quarticQ a) a (ζ u) (ζ' u)) s -
          quarticAppendixBF a (ζ s) (ζ' s) := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_left t t'))
    have htps : 0 ≤ t' - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_right t t'))
    obtain ⟨him1, hnot1, hd1, _, _, _⟩ := quarticImagChar_props ha hts
    obtain ⟨him2, hnot2, hd2, _, _, _⟩ := quarticImagChar_props ha htps
    have hnot2' : ζ' s ∉ Complex.ofReal '' Set.Icc (-a) a := fun ⟨x, hx, hxeq⟩ ↦
      hnot2 ⟨-x, ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩, by
        dsimp only [ζ'] at hxeq; push_cast; linear_combination -hxeq⟩
    have hne : ζ s ≠ ζ' s := fun heq ↦ by
      have him_eq := congrArg Complex.im heq
      dsimp only [ζ, ζ'] at him_eq
      rw [Complex.neg_im] at him_eq
      linarith
    have hd_sub (u0 : ℝ) : HasDerivAt (fun u : ℝ ↦ u0 - u) (-1) s :=
      ((hasDerivAt_id s).const_sub u0).congr_deriv (by ring)
    have hdz : HasDerivAt ζ (-charVectorField (quarticQ a) a (ζ s)) s := by
      have h : HasDerivAt (quarticImagChar a ∘ fun u : ℝ ↦ t - u)
          ((-1 : ℝ) • charVectorField (quarticQ a) a (quarticImagChar a (t - s))) s :=
        hd1.scomp s (hd_sub t)
      exact h.congr_deriv (by simp [ζ])
    have hdz' : HasDerivAt ζ' (-charVectorField (quarticQ a) a (ζ' s)) s := by
      have h : HasDerivAt (fun u : ℝ ↦ -(quarticImagChar a ∘ fun v : ℝ ↦ t' - v) u)
          (-((-1 : ℝ) • charVectorField (quarticQ a) a (quarticImagChar a (t' - s)))) s :=
        (hd2.scomp s (hd_sub t')).neg
      refine h.congr_deriv ?_
      dsimp only [ζ']
      simp only [neg_smul, one_smul, neg_neg, hchar_neg hnot2]
    exact ⟨hnot1, hnot2', hne, appendixB_quartic_identity ha hnot1 hnot2' hne hdz hdz'⟩
  refine ⟨hid, ?_⟩
  let r_bd : ℝ := (2 - Real.sqrt 3) / (2 + Real.sqrt 3)
  have hr_nn : 0 ≤ r_bd :=
    div_nonneg (sub_nonneg.mpr (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)) (by positivity)
  let C : ℝ := 4 * (3 * a ^ 2 * r_bd) ^ 2 * (Real.sqrt (3 / 2) * a) ^ 2 *
    Real.exp (-(a ^ 2 * Real.sqrt 3 * (t + t')))
  have hdom : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ C * Real.exp (2 * a ^ 2 * Real.sqrt 3 * s))
      (Set.Iic (min t t')) MeasureTheory.volume :=
    (integrableOn_exp_mul_Iic (by positivity : 0 < 2 * a ^ 2 * Real.sqrt 3)
      (min t t')).const_mul C
  have hcont : ContinuousOn (fun s : ℝ ↦ quarticAppendixBF a (ζ s) (ζ' s))
      (Set.Iic (min t t')) := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_left t t'))
    have htps : 0 ≤ t' - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_right t t'))
    obtain ⟨_, hnot1, hd1, _, _, _⟩ := quarticImagChar_props ha hts
    obtain ⟨_, _, hd2, _, _, _⟩ := quarticImagChar_props ha htps
    have hnot2' : ζ' s ∉ Complex.ofReal '' Set.Icc (-a) a := (hid s hs).2.1
    have hd_sub (u0 : ℝ) : HasDerivAt (fun u : ℝ ↦ u0 - u) (-1) s :=
      ((hasDerivAt_id s).const_sub u0).congr_deriv (by ring)
    have hcζ : ContinuousAt ζ s := (hd1.scomp s (hd_sub t)).continuousAt
    have hcζ' : ContinuousAt ζ' s := (hd2.scomp s (hd_sub t')).neg.continuousAt
    have hcs1 : ContinuousAt (cutSqrt a ∘ ζ) s :=
      (continuousAt_cutSqrt_of_notMem_Icc (z₀ := ζ s) ha hnot1).comp (f := ζ) hcζ
    have hcs2 : ContinuousAt (cutSqrt a ∘ ζ') s :=
      (continuousAt_cutSqrt_of_notMem_Icc (z₀ := ζ' s) ha hnot2').comp (f := ζ') hcζ'
    have hQ1 : ContinuousAt (((quarticQ a).map (algebraMap ℝ ℂ)).eval ∘ ζ) s :=
      (((quarticQ a).map (algebraMap ℝ ℂ)).continuous.continuousAt (x := ζ s)).comp (f := ζ) hcζ
    have hQ2 : ContinuousAt (((quarticQ a).map (algebraMap ℝ ℂ)).eval ∘ ζ') s :=
      (((quarticQ a).map (algebraMap ℝ ℂ)).continuous.continuousAt (x := ζ' s)).comp (f := ζ') hcζ'
    have hcz1 : cutSqrt a (ζ s) ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hnot1
    have hcz2 : cutSqrt a (ζ' s) ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hnot2'
    have hcontAt : ContinuousAt (fun u ↦ quarticAppendixBF a (ζ u) (ζ' u)) s := by
      simp_rw [quarticAppendixBF_apply]
      exact ((((hQ1.mul hQ2).mul hcs1).mul hcs2).mul
        (((hcζ.div hcs1 hcz1).add (hcζ'.div hcs2 hcz2)).sub continuousAt_const))
    exact hcontAt.continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Iic) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  have hts : 0 ≤ t - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_left t t'))
  have htps : 0 ≤ t' - s := sub_nonneg.mpr ((Set.mem_Iic.mp hs).trans (min_le_right t t'))
  obtain ⟨_, _, _, hQ1, hS1, hR1⟩ := quarticImagChar_props ha hts
  obtain ⟨_, hnot2, _, hQ2, hS2, hR2⟩ := quarticImagChar_props ha htps
  have hQ2' : ‖((quarticQ a).map (algebraMap ℝ ℂ)).eval (ζ' s)‖ ≤
      3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s))) := by
    rw [show ζ' s = -quarticImagChar a (t' - s) from rfl, eval_quarticQ_e, neg_sq,
      ← eval_quarticQ_e]
    exact hQ2
  have hS2' : ‖cutSqrt a (ζ' s)‖ ≤ Real.sqrt (3 / 2) * a := by
    rw [show ζ' s = -quarticImagChar a (t' - s) from rfl,
      cutSqrt_neg_of_one_lt (one_lt_norm_joukowskyOuter_of_notMem_Icc ha hnot2), norm_neg]
    exact hS2
  have hR2' : ‖ζ' s / cutSqrt a (ζ' s)‖ ≤ 1 := by
    rw [show ζ' s = -quarticImagChar a (t' - s) from rfl,
      cutSqrt_neg_of_one_lt (one_lt_norm_joukowskyOuter_of_notMem_Icc ha hnot2), neg_div_neg_eq]
    exact hR2
  have hfac_norm : ‖ζ s / cutSqrt a (ζ s) + ζ' s / cutSqrt a (ζ' s) - 2‖ ≤ 4 := by
    calc ‖ζ s / cutSqrt a (ζ s) + ζ' s / cutSqrt a (ζ' s) - 2‖
        ≤ ‖ζ s / cutSqrt a (ζ s) + ζ' s / cutSqrt a (ζ' s)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖ζ s / cutSqrt a (ζ s)‖ + ‖ζ' s / cutSqrt a (ζ' s)‖) + 2 := by
          gcongr
          · exact norm_add_le _ _
          · norm_num
      _ ≤ (1 + 1) + 2 := by gcongr
      _ = 4 := by norm_num
  rw [quarticAppendixBF_apply, norm_mul, norm_mul, norm_mul, norm_mul]
  have hprod_le : ‖((quarticQ a).map (algebraMap ℝ ℂ)).eval (ζ s)‖ *
      ‖((quarticQ a).map (algebraMap ℝ ℂ)).eval (ζ' s)‖ *
      ‖cutSqrt a (ζ s)‖ * ‖cutSqrt a (ζ' s)‖ *
      ‖ζ s / cutSqrt a (ζ s) + ζ' s / cutSqrt a (ζ' s) - 2‖ ≤
      (3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t - s)))) *
      (3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s)))) *
      (Real.sqrt (3 / 2) * a) * (Real.sqrt (3 / 2) * a) * 4 := by
    have h01 : 0 ≤ 3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t - s))) := by positivity
    have h02 : 0 ≤ 3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s))) := by positivity
    have h03 : 0 ≤ Real.sqrt (3 / 2) * a := by positivity
    gcongr
  refine hprod_le.trans_eq ?_
  dsimp only [C]
  have hexp_eq : Real.exp (-(a ^ 2 * Real.sqrt 3 * (t - s))) *
      Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s))) =
      Real.exp (-(a ^ 2 * Real.sqrt 3 * (t + t'))) *
        Real.exp (2 * a ^ 2 * Real.sqrt 3 * s) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t - s)))) *
      (3 * a ^ 2 * r_bd * Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s)))) *
      (Real.sqrt (3 / 2) * a) * (Real.sqrt (3 / 2) * a) * 4
      = 4 * (3 * a ^ 2 * r_bd) ^ 2 * (Real.sqrt (3 / 2) * a) ^ 2 *
          (Real.exp (-(a ^ 2 * Real.sqrt 3 * (t - s))) *
            Real.exp (-(a ^ 2 * Real.sqrt 3 * (t' - s)))) := by ring
    _ = 4 * (3 * a ^ 2 * r_bd) ^ 2 * (Real.sqrt (3 / 2) * a) ^ 2 *
          Real.exp (-(a ^ 2 * Real.sqrt 3 * (t + t'))) *
          Real.exp (2 * a ^ 2 * Real.sqrt 3 * s) := by rw [hexp_eq]; ring

end Papers.arxiv_2511_05727
