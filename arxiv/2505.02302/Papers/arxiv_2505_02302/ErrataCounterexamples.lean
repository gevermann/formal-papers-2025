module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02302.Defs

/-!
# Counterexamples for Section 4 of `arXiv:2505.02302`

Formalizes concrete counterexamples on `TauCeti.Probability.rademacherMeasure`,
`piecewisePowerOrliczGen`, `powerOrliczGen`, and `karhunenLoeveModel` witnessing the two
mathematical discrepancies in Section 4 of Oleksandr Mokliachuk, *Modelling with given reliability
and accuracy in the space $L_p(T)$ of stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$
decomposable in series with independent elements* (`arXiv:2505.02302`), verified under standard
Lean axioms:

* `Papers.arxiv_2505_02302.erratum_thm9_missing_factor_two`: Theorem 9 omits the factor `2` from
  `(u + v)² ≤ 2(u² + v²)`.
* `Papers.arxiv_2505_02302.erratum_thm10_negative_eigenfunction`: Theorem 10 additionally uses
  a lower bound on `a_k(t)² / λ_k` that fails when `\hat{a}_k(t) < 0`.
* `Papers.arxiv_2505_02302.erratum_thm11_eigenvalue_exponent`: Theorem 11 writes `λ_k - η_k`
  instead of `\hat{λ}_k - η_k` and exponent `γ` instead of `γ / 2` in eigenvalue denominators.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

private lemma piecewisePowerOrliczGen_three_even (x : ℝ) :
    piecewisePowerOrliczGen 3 (-x) = piecewisePowerOrliczGen 3 x := by
  simp [piecewisePowerOrliczGen_apply, abs_neg]

private lemma piecewisePowerOrliczGen_three_continuous :
    Continuous (piecewisePowerOrliczGen 3) := by
  have h1 : Continuous (fun t : ℝ ↦ t ^ 2 / 3) := (continuous_pow 2).div_const 3
  have h2 : Continuous (fun t : ℝ ↦ |t| ^ (3 : ℝ) / 3) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).div_const 3
  refine Continuous.if (fun t ht ↦ ?_) h1 h2
  have hcl : t ∈ closure {x : ℝ | |x| < 1} := ht.1
  have hnot : t ∉ interior {x : ℝ | |x| < 1} := ht.2
  rw [(isOpen_lt continuous_abs continuous_const).interior_eq] at hnot
  have hle : |t| ≤ 1 :=
    (closure_minimal (s := {x : ℝ | |x| < 1}) (t := {x : ℝ | |x| ≤ 1})
      (fun x (hx : |x| < 1) ↦ hx.le) (isClosed_le continuous_abs continuous_const)) hcl
  have habs : |t| = 1 := le_antisymm hle (not_lt.mp hnot)
  have hsq : t ^ 2 = 1 := by
    rw [← sq_abs, habs]
    norm_num
  rw [hsq, habs]
  norm_num

private lemma subPhiENorm_piecewisePowerOrliczGen_three_id_lt_top :
    subPhiENorm (piecewisePowerOrliczGen 3) ⊤ id TauCeti.Probability.rademacherMeasure < ⊤ := by
  have hsubG : HasSubgaussianMGF id (1 ^ 2) TauCeti.Probability.rademacherMeasure :=
    subPhiENorm_subgaussianGen_le_iff.mp subPhiENorm_id_rademacherMeasure.le
  have hmgf :
      HasSubPhiMGF (piecewisePowerOrliczGen 3) ⊤ id 2 TauCeti.Probability.rademacherMeasure := by
    refine ⟨fun h0 ↦ absurd h0 (by norm_num), fun _ lam _ ↦ ?_⟩
    refine ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure lam, ?_⟩
    refine (hsubG.mgf_le lam).trans (Real.exp_le_exp.mpr ?_)
    simp only [piecewisePowerOrliczGen_apply, NNReal.coe_ofNat, NNReal.coe_one, one_pow, one_mul]
    split_ifs with hu
    · nlinarith [sq_nonneg lam]
    · have hge : 1 ≤ |lam * 2| := not_lt.mp hu
      have hrpow : |lam * 2| ^ (2 : ℝ) ≤ |lam * 2| ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
      rw [Real.rpow_two, sq_abs] at hrpow
      nlinarith [sq_nonneg lam]
  exact lt_of_le_of_lt (subPhiENorm_le_of_hasSubPhiMGF hmgf) ENNReal.coe_lt_top

private lemma tauPhi_piecewisePowerOrliczGen_three_id_pos :
    0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure := by
  rw [tauPhi_def]
  have hfin := subPhiENorm_piecewisePowerOrliczGen_three_id_lt_top
  refine ENNReal.toReal_pos ?_ hfin.ne
  intro hzero
  have hae : id =ᵐ[TauCeti.Probability.rademacherMeasure] (0 : ℝ → ℝ) :=
    (subPhiENorm_eq_zero_iff (by simp) (by simp [piecewisePowerOrliczGen_apply])
      piecewisePowerOrliczGen_three_continuous.continuousOn).mp hzero
  have hmgf_eq :
      mgf id TauCeti.Probability.rademacherMeasure 1 =
        mgf (0 : ℝ → ℝ) TauCeti.Probability.rademacherMeasure 1 :=
    mgf_congr hae
  rw [TauCeti.Probability.mgf_id_rademacherMeasure, mgf_zero_fun, probReal_univ, Real.cosh_eq]
    at hmgf_eq
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  linarith

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

public section

/-- **Erratum 1 (Theorem 9 missing factor of `2`)** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
lines 373–376, 396–400): expanding `a_k(t)/√λ_k - \hat{a}_k(t)/√\hat{λ}_k` into two summands and
applying `(u + v)² ≤ u² + v²` omits the factor `2` from `(u + v)² ≤ 2(u² + v²)`. On the canonical
Rademacher space with `N = 1`, `T = 1`, `p = 2`, `γ = 3`, `ξ₀ = id`, `λ₀ = 1`, `\hat{λ}₀ = 4`
(`η₀ = 3`), `a₀(t) = 2`, and `\hat{a}₀(t) = 1` (`δ₀(t) = 1`), the true squared `τ_φ` error is
`(9 / 4) * τ²`, strictly exceeding the Theorem 9 bound `(5 / 4) * τ²` (verified under standard
Lean axioms). -/
theorem erratum_thm9_missing_factor_two :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let φ : ℝ → ℝ := piecewisePowerOrliczGen 3
    let ξ : ℕ → ℝ → ℝ := fun _ ↦ id
    let lam : ℕ → ℝ := fun _ ↦ 1
    let lamHat : ℕ → ℝ := fun _ ↦ 4
    let eta : ℕ → ℝ := fun k ↦ |lam k - lamHat k|
    let a : ℕ → ℝ → ℝ := fun _ _ ↦ 2
    let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    let delta : ℕ → ℝ → ℝ := fun k t ↦ |a k t - aHat k t|
    let X : ℝ → ℝ → ℝ := karhunenLoeveModel ξ a lam 1
    let X1 : ℝ → ℝ → ℝ := karhunenLoeveModel ξ aHat lamHat 1
    let τ : ℝ := tauPhi φ id P
    let thm9Bound : ℝ :=
      ∫ t in (0 : ℝ)..1,
        (∑ k ∈ Finset.range 1,
          (tauPhi φ (ξ k) P) ^ 2 *
            (delta k t ^ 2 / (lamHat k - eta k) +
              aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
                (lamHat k * (lamHat k - eta k)))) ^ ((2 : ℝ) / 2)
    0 < τ ∧
      (∀ t : ℝ, (tauPhi φ (fun ω ↦ X t ω - X1 t ω) P) ^ 2 = (9 / 4 : ℝ) * τ ^ 2) ∧
      thm9Bound = (5 / 4 : ℝ) * τ ^ 2 ∧
      thm9Bound < ∫ t in (0 : ℝ)..1, (tauPhi φ (fun ω ↦ X t ω - X1 t ω) P) ^ (2 : ℝ) := by
  dsimp only
  have hτ : 0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure :=
    tauPhi_piecewisePowerOrliczGen_three_id_pos
  have hdiff : ∀ (t ω : ℝ),
      karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 2) (fun _ ↦ 1) 1 t ω -
        karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 4) 1 t ω =
      (3 / 2 : ℝ) * id ω := by
    intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      sqrt_four, id_eq]
    ring
  have htrue : ∀ t : ℝ,
      (tauPhi (piecewisePowerOrliczGen 3)
        (fun ω ↦
          karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 2) (fun _ ↦ 1) 1 t ω -
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 4) 1 t ω)
        TauCeti.Probability.rademacherMeasure) ^ 2 =
      (9 / 4 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    intro t
    simp_rw [hdiff t]
    rw [tauPhi_const_mul piecewisePowerOrliczGen_three_even (3 / 2 : ℝ),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    ring
  have hthm9 :
      (∫ t in (0 : ℝ)..1,
        (∑ k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(2 : ℝ) - 1| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              1 ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2)) =
      (5 / 4 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    have hinner :
        (∑ k ∈ Finset.range 1,
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 *
            (|(2 : ℝ) - 1| ^ 2 / (4 - |(1 : ℝ) - 4|) +
              1 ^ 2 * (Real.sqrt 4 - Real.sqrt (4 - |(1 : ℝ) - 4|)) ^ 2 /
                (4 * (4 - |(1 : ℝ) - 4|)))) ^ ((2 : ℝ) / 2) =
        (5 / 4 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      simp only [Finset.range_one, Finset.sum_singleton]
      have habs1 : |(2 : ℝ) - 1| = 1 := by norm_num
      have habs2 : |(1 : ℝ) - 4| = 3 := by norm_num
      rw [habs1, habs2, show (4 : ℝ) - 3 = 1 by norm_num, Real.sqrt_one, sqrt_four,
        show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const]
    norm_num
  have htrue_int :
      (∫ t in (0 : ℝ)..1,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 2) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 4) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ (2 : ℝ)) =
      (9 / 4 : ℝ) *
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    have hpt : ∀ t : ℝ,
        (tauPhi (piecewisePowerOrliczGen 3)
          (fun ω ↦
            karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 2) (fun _ ↦ 1) 1 t ω -
              karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ 1) (fun _ ↦ 4) 1 t ω)
          TauCeti.Probability.rademacherMeasure) ^ (2 : ℝ) =
        (9 / 4 : ℝ) *
          (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      intro t
      rw [Real.rpow_two, htrue t]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const]
    norm_num
  refine ⟨hτ, htrue, hthm9, ?_⟩
  rw [hthm9, htrue_int]
  have hτsq :
      0 < (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 :=
    sq_pos_of_pos hτ
  linarith

/-- **Erratum 1 (Theorem 10 negative-eigenfunction sign error)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 410–414, 434–439): besides omitting the factor `2`
from Theorem 9, Theorem 10 assumes
`a_k(t)² / λ_k ≥ (\hat{a}_k(t) - δ_k(t))² / (\hat{λ}_k + η_k)`, which reverses when
`\hat{a}_k(t) < 0`. On the canonical Rademacher space with `N = 1`, `T = 1`, `p = 2`, `γ = 3`,
`ξ₀ = id`, `λ₀ = \hat{λ}₀ = 1` (`η₀ = 0`), `a₀(t) = -9`, `\hat{a}₀(t) = -10` (`δ₀(t) = 1`), and
`B(t, t) = 81 = a₀(t)² / λ₀`, the unscaled Theorem 10 bracketed integrand is `-39 < 0` (making the
Theorem 10 expression `-39 * τ < 0`), whereas the true squared `τ_φ` error is `1 * τ² > 0`
(verified under standard Lean axioms). -/
theorem erratum_thm10_negative_eigenfunction :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let φ : ℝ → ℝ := piecewisePowerOrliczGen 3
    let ξ : ℕ → ℝ → ℝ := fun _ ↦ id
    let lam : ℕ → ℝ := fun _ ↦ 1
    let lamHat : ℕ → ℝ := fun _ ↦ 1
    let eta : ℕ → ℝ := fun k ↦ |lam k - lamHat k|
    let a : ℕ → ℝ → ℝ := fun _ _ ↦ -9
    let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ -10
    let delta : ℕ → ℝ → ℝ := fun k t ↦ |a k t - aHat k t|
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 81
    let X : ℝ → ℝ → ℝ := karhunenLoeveModel ξ a lam 1
    let X1 : ℝ → ℝ → ℝ := karhunenLoeveModel ξ aHat lamHat 1
    let τ : ℝ := tauPhi φ id P
    let thm10Bracket : ℝ → ℝ := fun t ↦
      (B t t - ∑ k ∈ Finset.range 1, (aHat k t - delta k t) ^ 2 / (lamHat k + eta k)) +
        ∑ k ∈ Finset.range 1,
          (delta k t ^ 2 / (lamHat k - eta k) +
            aHat k t ^ 2 * (Real.sqrt (lamHat k) - Real.sqrt (lamHat k - eta k)) ^ 2 /
              (lamHat k * (lamHat k - eta k)))
    0 < τ ∧
      (∀ t : ℝ, B t t = a 0 t ^ 2 / lam 0) ∧
      (∀ t : ℝ, thm10Bracket t = -39 ∧ thm10Bracket t < 0) ∧
      τ ^ ((2 : ℝ) / 2) * (∫ t in (0 : ℝ)..1, thm10Bracket t) = -39 * τ ∧
      τ ^ ((2 : ℝ) / 2) * (∫ t in (0 : ℝ)..1, thm10Bracket t) < 0 ∧
      (∀ t : ℝ,
        (tauPhi φ (fun ω ↦ X t ω - X1 t ω) P) ^ 2 = 1 * τ ^ 2 ∧
          0 < (tauPhi φ (fun ω ↦ X t ω - X1 t ω) P) ^ 2) := by
  dsimp only
  have hτ : 0 < tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure :=
    tauPhi_piecewisePowerOrliczGen_three_id_pos
  have hbr : ∀ t : ℝ,
      ((81 : ℝ) -
          ∑ k ∈ Finset.range 1, (-10 - |(-9 : ℝ) - -10|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
        ∑ k ∈ Finset.range 1,
          (|(-9 : ℝ) - -10| ^ 2 / (1 - |(1 : ℝ) - 1|) +
            (-10) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
              (1 * (1 - |(1 : ℝ) - 1|))) = -39 := by
    intro t
    simp only [Finset.range_one, Finset.sum_singleton]
    have h1 : |(-9 : ℝ) - -10| = 1 := by norm_num
    have h2 : |(1 : ℝ) - 1| = 0 := by norm_num
    rw [h1, h2]
    norm_num
  have hint :
      (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^
          ((2 : ℝ) / 2) *
        (∫ t in (0 : ℝ)..1,
          (((81 : ℝ) -
              ∑ k ∈ Finset.range 1, (-10 - |(-9 : ℝ) - -10|) ^ 2 / (1 + |(1 : ℝ) - 1|)) +
            ∑ k ∈ Finset.range 1,
              (|(-9 : ℝ) - -10| ^ 2 / (1 - |(1 : ℝ) - 1|) +
                (-10) ^ 2 * (Real.sqrt 1 - Real.sqrt (1 - |(1 : ℝ) - 1|)) ^ 2 /
                  (1 * (1 - |(1 : ℝ) - 1|))))) =
      -39 * tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hbr t,
      intervalIntegral.integral_const, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    norm_num
    ring
  have hdiff : ∀ (t ω : ℝ),
      karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -9) (fun _ ↦ 1) 1 t ω -
        karhunenLoeveModel (fun _ ↦ id) (fun _ _ ↦ -10) (fun _ ↦ 1) 1 t ω = id ω := by
    intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      id_eq]
    ring
  refine ⟨hτ, fun _ ↦ by norm_num, fun t ↦ ⟨hbr t, by rw [hbr t]; norm_num⟩, hint, ?_, fun t ↦ ?_⟩
  · rw [hint]
    linarith
  · simp_rw [hdiff t]
    have hsq :
        (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 =
          1 *
            (tauPhi (piecewisePowerOrliczGen 3) id TauCeti.Probability.rademacherMeasure) ^ 2 := by
      ring
    exact ⟨hsq, by rw [hsq]; nlinarith [sq_pos_of_pos hτ]⟩

/-- **Erratum 2 (Theorem 11 eigenvalue denominator and exponent errors)**
(`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 448–451): for `φ(t) = |t|^γ / γ` with `1 < γ < 2`,
Theorem 11 writes the eigenvalue denominators as `(λ_k - η_k)^γ`,
`(\hat{λ}_k (\hat{λ}_k - η_k))^γ`, and `λ_k^γ` instead of the half-integer exponents
`(\hat{λ}_k - η_k)^(γ/2)`, `(\hat{λ}_k (\hat{λ}_k - η_k))^(γ/2)`, and `λ_k^(γ/2)` (and omits
the `2^(γ - 1)` convexity factor). For `γ = 3 / 2`, `λ₀ = 1`, `\hat{λ}₀ = 2` (`η₀ = 1`), the
first denominator vanishes (`λ₀ - η₀ = 0`, `(λ₀ - η₀)^γ = 0`), whereas for `λ₀ = 1`,
`\hat{λ}₀ = 4` (`η₀ = 3`), `λ₀ - η₀ = -2 < 0` leaves the positive domain of real fractional
powers while `(\hat{λ}₀ (\hat{λ}₀ - η₀))^γ = 8 ≠ 4^(3/4) = (\hat{λ}₀ (\hat{λ}₀ - η₀))^(γ/2)`
(verified under standard Lean axioms). -/
theorem erratum_thm11_eigenvalue_exponent :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let γ : ℝ := 3 / 2
    let φ : ℝ → ℝ := powerOrliczGen γ
    let ξ : ℕ → ℝ → ℝ := fun _ ↦ id
    let a : ℕ → ℝ → ℝ := fun _ _ ↦ 2
    let aHat : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    let lam₁ : ℕ → ℝ := fun _ ↦ 1
    let lamHat₁ : ℕ → ℝ := fun _ ↦ 2
    let eta₁ : ℕ → ℝ := fun k ↦ |lam₁ k - lamHat₁ k|
    let lam₂ : ℕ → ℝ := fun _ ↦ 1
    let lamHat₂ : ℕ → ℝ := fun _ ↦ 4
    let eta₂ : ℕ → ℝ := fun k ↦ |lam₂ k - lamHat₂ k|
    let X₂ : ℝ → ℝ → ℝ := karhunenLoeveModel ξ a lam₂ 1
    let Xhat₂ : ℝ → ℝ → ℝ := karhunenLoeveModel ξ aHat lamHat₂ 1
    (1 < γ ∧ γ < 2) ∧
      (lam₁ 0 - eta₁ 0 = 0 ∧ (lam₁ 0 - eta₁ 0) ^ γ = 0 ∧
        0 < (lamHat₁ 0 - eta₁ 0) ^ (γ / 2)) ∧
      (lam₂ 0 - eta₂ 0 = -2 ∧ lam₂ 0 - eta₂ 0 < 0) ∧
      ((lamHat₂ 0 * (lamHat₂ 0 - eta₂ 0)) ^ γ = 8 ∧
        (lamHat₂ 0 * (lamHat₂ 0 - eta₂ 0)) ^ γ ≠
          (lamHat₂ 0 * (lamHat₂ 0 - eta₂ 0)) ^ (γ / 2)) ∧
      (∀ t ω, X₂ t ω - Xhat₂ t ω = (3 / 2 : ℝ) * ξ 0 ω) ∧
      0 ≤ tauPhi φ id P := by
  dsimp only
  have h1 : (1 : ℝ) - |(1 : ℝ) - 2| = 0 := by norm_num
  have h2 : (1 : ℝ) - |(1 : ℝ) - 4| = -2 := by norm_num
  have hprod : (4 : ℝ) * (4 - |(1 : ℝ) - 4|) = 4 := by norm_num
  have hpow8 : (4 : ℝ) ^ ((3 / 2 : ℝ)) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : (4 : ℝ) ^ ((3 / 2 : ℝ) / 2) < (4 : ℝ) ^ ((3 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨h1, ?_, ?_⟩, ⟨h2, by linarith⟩, ?_, ?_, tauPhi_nonneg _ _ _⟩
  · rw [h1, Real.zero_rpow (by norm_num)]
  · norm_num
  · rw [hprod]
    exact ⟨hpow8, ne_of_gt hlt⟩
  · intro t ω
    simp only [karhunenLoeveModel_apply, Finset.range_one, Finset.sum_singleton, Real.sqrt_one,
      sqrt_four, id_eq]
    ring

end

end Papers.arxiv_2505_02302
