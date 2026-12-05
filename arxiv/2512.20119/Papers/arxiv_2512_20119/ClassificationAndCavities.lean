module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2512_20119.LadderAlgebra
public import Papers.arxiv_2512_20119.SingularityDichotomy

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Group-Theoretical Classification and Electromagnetic Cavity Modes

Formalization of the group-theoretical classification of sectoral, tesseral, and zonal spherical
harmonics, the $(\nu, m)$ parameter-space structure, electromagnetic cavity boundary conditions
with spherical Bessel functions of continuous order, conducting-wedge azimuthal quantisation,
null-field behaviour at $(\nu, m) = (0, 0)$, and TE zonal mode survival from Mustafa Bakr and
Smain Amari, *Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical
Harmonics* (`arXiv:2512.20119v1`).

## Main Definitions and Results

- Casimir eigenvalue equivalence `angularCasimir_separableMode_eq_iff_assocLegendre` bridging the
  angular Laplacian on separable modes to `IsAssocLegendreSol`.
- Conjugate symmetry between iterated lowering `loweredSectoralMode` and iterated raising
  `raisedSectoralModeNeg`, yielding regularity of negative-$m$ tesseral modes
  (`raisedSectoralModeNeg_tesseral_regular`).
- Regular-mode spectrum characterization `hasRegularAngularMode_iff`, forbidden parameter region
  `not_hasRegularAngularMode_of_lt_abs`, full-sphere spectrum `full_sphere_mode_spectrum_iff`,
  and the complete classification `theorem_group_theoretical_classification`.
- Spherical Bessel function of continuous real order `sphericalBesselReal`, exact
  $j_0(x) = \sin(x)/x$ identity, radial scalar Helmholtz equation
  `radial_helmholtz_sphericalBesselReal_zero`, Debye-potential TE/TM electric field components,
  and the null-field theorem `null_field_at_zero_zero`.
- Conducting-wedge azimuthal quantisation (`tm_wedge_azimuthal_quantisation`,
  `te_wedge_azimuthal_quantisation`), explicit wedge indices (`wedge_ninety_deg_indices`,
  `wedge_half_sphere_indices`, `table_one_wedge_configurations`), dimensionless radial boundary
  rescaling (`tmRadialBC_iff_dimensionless`, `cavityResonantFreq`), and arbitrary-wedge survival
  of TE zonal modes (`te_zonal_modes_survive_arbitrary_wedge`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_20119

open Filter Topology Real

/-! ### Calculus and Pole-Regularity Helpers -/

private lemma deriv_conj_comp_local (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun t ↦ (starRingEnd ℂ) (f t)) x = (starRingEnd ℂ) (deriv f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hsf : ¬ DifferentiableAt ℝ (fun t ↦ (starRingEnd ℂ) (f t)) x := by
      intro h
      apply hf
      have h' := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).differentiableAt
      simpa [Function.comp_def] using h'
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hsf, map_zero]

private lemma deriv_ofReal_comp_local {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t ↦ (f t : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  hf.hasDerivAt.ofReal_comp.deriv

/-- Finite right-hand limit at `θ = 0⁺` implies north-pole regularity. -/
theorem isRegularAtNorthPole_of_tendsto {Θ : ℝ → ℝ} {L : ℝ}
    (h : Tendsto Θ (𝓝[>] 0) (𝓝 L)) : IsRegularAtNorthPole Θ := by
  rw [isRegularAtNorthPole_def]
  refine ⟨|L| + 1, ?_⟩
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), |Θ θ - L| < 1 := by
    have hmem : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
    filter_upwards [h.eventually hmem] with θ hθ
    simpa [Real.dist_eq] using hθ
  filter_upwards [hev] with θ hθ
  have htri := abs_sub_abs_le_abs_sub (Θ θ) L
  linarith

/-- Finite left-hand limit at `θ = π⁻` implies south-pole regularity. -/
theorem isRegularAtSouthPole_of_tendsto {Θ : ℝ → ℝ} {L : ℝ}
    (h : Tendsto Θ (𝓝[<] π) (𝓝 L)) : IsRegularAtSouthPole Θ := by
  rw [isRegularAtSouthPole_def]
  refine ⟨|L| + 1, ?_⟩
  have hev : ∀ᶠ θ in 𝓝[<] π, |Θ θ - L| < 1 := by
    have hmem : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
    filter_upwards [h.eventually hmem] with θ hθ
    simpa [Real.dist_eq] using hθ
  filter_upwards [hev] with θ hθ
  have htri := abs_sub_abs_le_abs_sub (Θ θ) L
  linarith

/-- Continuity on `ℝ` implies north-pole regularity. -/
theorem isRegularAtNorthPole_of_continuous {Θ : ℝ → ℝ} (hΘ : Continuous Θ) :
    IsRegularAtNorthPole Θ :=
  isRegularAtNorthPole_of_tendsto ((hΘ.tendsto 0).mono_left nhdsWithin_le_nhds)

/-- Continuity on `ℝ` implies south-pole regularity. -/
theorem isRegularAtSouthPole_of_continuous {Θ : ℝ → ℝ} (hΘ : Continuous Θ) :
    IsRegularAtSouthPole Θ :=
  isRegularAtSouthPole_of_tendsto ((hΘ.tendsto π).mono_left nhdsWithin_le_nhds)

private lemma exists_mem_Ioo_poly_eval_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x ≠ 0 := by
  have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨x, hxI, hxR⟩ := (hinf.sdiff (Finset.finite_toSet p.roots.toFinset)).nonempty
  refine ⟨x, hxI, fun hzero ↦ hxR ?_⟩
  simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def, hzero]

/-! ### Section 1: Casimir–Associated Legendre Bridge and Conjugate Raising Symmetry -/

/-- Equivalence between the angular Casimir eigenvalue equation on separable modes
$\Theta(\theta) e^{i m \phi}$ and the associated Legendre differential equation on $(0, \pi)$. -/
theorem angularCasimir_separableMode_eq_iff_assocLegendre (ν m : ℝ) {Θ : ℝ → ℝ}
    (hΘ : ContDiffOn ℝ 2 Θ (Set.Ioo 0 π)) :
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularCasimir (separableMode (fun s ↦ (Θ s : ℂ)) m) θ φ =
        ((ν * (ν + 1) : ℝ) : ℂ) * separableMode (fun s ↦ (Θ s : ℂ)) m θ φ) ↔
      IsAssocLegendreSol ν m Θ := by
  have hstep : ∀ θ ∈ Set.Ioo 0 π,
      deriv (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ (Θ u : ℂ)) s) θ =
        ((deriv (fun s ↦ Real.sin s * deriv Θ s) θ : ℝ) : ℂ) := by
    intro θ hθ
    have hdiff_on : ∀ s ∈ Set.Ioo 0 π, DifferentiableAt ℝ Θ s := fun s hs ↦
      (hΘ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have heq : (fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ (Θ u : ℂ)) s) =ᶠ[𝓝 θ]
        fun s ↦ ((Real.sin s * deriv Θ s : ℝ) : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
      rw [deriv_ofReal_comp_local (hdiff_on s hs), ← Complex.ofReal_mul]
    have hdiff_dΘ : DifferentiableAt ℝ (deriv Θ) θ :=
      ((hΘ.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds hθ)).differentiableAt (by norm_num)
    have hdiff_prod : DifferentiableAt ℝ (fun s ↦ Real.sin s * deriv Θ s) θ :=
      Real.differentiableAt_sin.mul hdiff_dΘ
    rw [heq.deriv_eq, deriv_ofReal_comp_local hdiff_prod]
  rw [isAssocLegendreSol_def]
  constructor
  · intro hcas
    refine ⟨hΘ, fun θ hθ ↦ ?_⟩
    have h0 := hcas θ hθ 0
    rw [angularCasimir_separableMode_sturmLiouville, hstep θ hθ, separableMode_def] at h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    have hreal : -(1 / Real.sin θ * deriv (fun s ↦ Real.sin s * deriv Θ s) θ) +
        m ^ 2 / Real.sin θ ^ 2 * Θ θ = ν * (ν + 1) * Θ θ := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul] using h0
    linarith
  · rintro ⟨-, hode⟩ θ hθ φ
    rw [angularCasimir_separableMode_sturmLiouville, hstep θ hθ, separableMode_def]
    have hreal : -(1 / Real.sin θ * deriv (fun s ↦ Real.sin s * deriv Θ s) θ) +
        m ^ 2 / Real.sin θ ^ 2 * Θ θ = ν * (ν + 1) * Θ θ := by
      linarith [hode θ hθ]
    have hc : (-(((1 / Real.sin θ : ℝ) : ℂ) *
        ((deriv (fun s ↦ Real.sin s * deriv Θ s) θ : ℝ) : ℂ)) +
        ((m ^ 2 / Real.sin θ ^ 2 : ℝ) : ℂ) * (Θ θ : ℂ)) =
        ((ν * (ν + 1) : ℝ) : ℂ) * (Θ θ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, hreal]
    rw [hc, mul_assoc]

/-- Complex conjugation exchanges `L_-` and `-L_+`. -/
theorem star_angularLMinus (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    star (angularLMinus ψ θ φ) = -angularLPlus (fun s t ↦ star (ψ s t)) θ φ := by
  have h := congrArg star (star_angularLPlus (fun s t ↦ star (ψ s t)) θ φ)
  simp only [star_star, star_neg] at h
  have hneg := congrArg Neg.neg h.symm
  simpa using hneg

/-- Complex conjugation negates the azimuthal operator `L_z`. -/
theorem star_angularLz (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    star (angularLz ψ θ φ) = -angularLz (fun s t ↦ star (ψ s t)) θ φ := by
  rw [angularLz_def, angularLz_def]
  simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I]
  rw [← deriv_conj_comp_local (fun t ↦ ψ θ t) φ]
  ring

/-- Complex conjugation commutes with the angular Casimir operator `L^2`. -/
theorem star_angularCasimir (ψ : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    star (angularCasimir ψ θ φ) = angularCasimir (fun s t ↦ star (ψ s t)) θ φ := by
  rw [angularCasimir_def, angularCasimir_def]
  simp only [star_sub, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
  have h1 : (fun s ↦ (starRingEnd ℂ) (((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ ψ u φ) s)) =
      fun s ↦ ((Real.sin s : ℝ) : ℂ) * deriv (fun u ↦ (starRingEnd ℂ) (ψ u φ)) s := by
    ext s
    rw [map_mul, Complex.conj_ofReal, deriv_conj_comp_local]
  have h2 : (fun t ↦ (starRingEnd ℂ) (deriv (fun u ↦ ψ θ u) t)) =
      fun t ↦ deriv (fun u ↦ (starRingEnd ℂ) (ψ θ u)) t := by
    ext t
    rw [deriv_conj_comp_local]
  rw [← deriv_conj_comp_local _ θ, h1, ← deriv_conj_comp_local _ φ, h2]

/-- Complex conjugation maps the highest-weight sectoral mode to the lowest-weight sectoral mode. -/
theorem star_sectoralMode (ν θ φ : ℝ) :
    star (sectoralMode ν θ φ) = sectoralModeNeg ν θ φ := by
  rw [sectoralMode_def, sectoralModeNeg_def]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I]

/-- Iterated raising of the lowest-weight sectoral mode equals $(-1)^k$ times the complex
conjugate of the iterated lowered highest-weight sectoral mode. -/
theorem raisedSectoralModeNeg_eq_star_lowered (ν : ℝ) (k : ℕ) (θ φ : ℝ) :
    raisedSectoralModeNeg ν k θ φ = (-1 : ℂ) ^ k * star (loweredSectoralMode ν k θ φ) := by
  induction k generalizing θ φ with
  | zero =>
    rw [raisedSectoralModeNeg_zero, loweredSectoralMode_zero, pow_zero, one_mul, star_sectoralMode]
  | succ k ih =>
    rw [raisedSectoralModeNeg_succ, loweredSectoralMode_succ]
    have hfun : raisedSectoralModeNeg ν k =
        fun s t ↦ (-1 : ℂ) ^ k * star (loweredSectoralMode ν k s t) := by
      ext s t
      exact ih s t
    rw [hfun, angularLPlus_const_mul]
    have hstar := star_angularLMinus (loweredSectoralMode ν k) θ φ
    have hlp : angularLPlus (fun s t ↦ star (loweredSectoralMode ν k s t)) θ φ =
        -star (angularLMinus (loweredSectoralMode ν k) θ φ) := by
      linear_combination hstar
    rw [hlp, pow_succ]
    ring

/-- Explicit Rodrigues formula for iterated raising of the lowest-weight sectoral mode. -/
theorem raisedSectoralModeNeg_eq_rodrigues (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (φ : ℝ) :
    raisedSectoralModeNeg ν k θ φ =
      (((-1 : ℝ) ^ k * rodriguesProfile ν k θ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((ν - (k : ℝ)) : ℂ) * (φ : ℂ)) := by
  rw [raisedSectoralModeNeg_eq_star_lowered, loweredSectoralMode_eq_rodrigues ν k hθ φ]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, map_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf

/-- Azimuthal eigenvalue relation $L_z ((L_+)^k \psi_{-\nu}) = -(\nu - k) (L_+)^k \psi_{-\nu}$
on $(0, \pi) \times \mathbb{R}$. -/
theorem angularLz_raisedSectoralModeNeg (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLz (raisedSectoralModeNeg ν k) θ φ =
      (-((ν - (k : ℝ) : ℝ) : ℂ)) * raisedSectoralModeNeg ν k θ φ := by
  have hfun : raisedSectoralModeNeg ν k =
      fun s t ↦ (-1 : ℂ) ^ k * star (loweredSectoralMode ν k s t) := by
    ext s t
    exact raisedSectoralModeNeg_eq_star_lowered ν k s t
  rw [hfun, angularLz_const_mul]
  have hstar := star_angularLz (loweredSectoralMode ν k) θ φ
  have hlz : angularLz (fun s t ↦ star (loweredSectoralMode ν k s t)) θ φ =
      -star (angularLz (loweredSectoralMode ν k) θ φ) := by
    linear_combination hstar
  rw [hlz, angularLz_loweredSectoralMode ν k hθ φ, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Casimir eigenvalue relation $\mathrm{L}^2 ((L_+)^k \psi_{-\nu}) =
\nu(\nu + 1) (L_+)^k \psi_{-\nu}$ on $(0, \pi) \times \mathbb{R}$. -/
theorem angularCasimir_raisedSectoralModeNeg (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (φ : ℝ) :
    angularCasimir (raisedSectoralModeNeg ν k) θ φ =
      ((ν * (ν + 1) : ℝ) : ℂ) * raisedSectoralModeNeg ν k θ φ := by
  have hfun : raisedSectoralModeNeg ν k =
      fun s t ↦ (-1 : ℂ) ^ k * star (loweredSectoralMode ν k s t) := by
    ext s t
    exact raisedSectoralModeNeg_eq_star_lowered ν k s t
  rw [hfun, angularCasimir_const_mul, ← star_angularCasimir,
    angularCasimir_loweredSectoralMode ν k hθ φ, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Regularity and spectral properties of the negative-$m$ continuous tesseral diagonal modes
$(L_+)^k \psi_{-(|m| + k)}$ for any real $m < 0$ and $k \in \mathbb{N}$. -/
theorem raisedSectoralModeNeg_tesseral_regular {m : ℝ} (hm : m < 0) (k : ℕ) :
    (∃ θ ∈ Set.Ioo 0 π, raisedSectoralModeNeg (|m| + (k : ℝ)) k θ 0 ≠ 0) ∧
    Tendsto (fun θ ↦ (-1 : ℝ) ^ k * rodriguesProfile (|m| + (k : ℝ)) k θ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun θ ↦ (-1 : ℝ) ^ k * rodriguesProfile (|m| + (k : ℝ)) k θ) (𝓝[<] π) (𝓝 0) ∧
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularLz (raisedSectoralModeNeg (|m| + (k : ℝ)) k) θ φ =
        (m : ℂ) * raisedSectoralModeNeg (|m| + (k : ℝ)) k θ φ) ∧
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularCasimir (raisedSectoralModeNeg (|m| + (k : ℝ)) k) θ φ =
        (((|m| + (k : ℝ)) * (|m| + (k : ℝ) + 1) : ℝ) : ℂ) *
          raisedSectoralModeNeg (|m| + (k : ℝ)) k θ φ) := by
  have habs_pos : 0 < |m| := abs_pos.mpr (ne_of_lt hm)
  have hlow := loweredSectoralMode_tesseral_regular habs_pos k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨θ, hθ, hne⟩ := hlow.1
    refine ⟨θ, hθ, ?_⟩
    rw [raisedSectoralModeNeg_eq_star_lowered]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (by simpa using hne)
  · simpa using hlow.2.1.const_mul ((-1 : ℝ) ^ k)
  · simpa using hlow.2.2.1.const_mul ((-1 : ℝ) ^ k)
  · intro θ hθ φ
    rw [angularLz_raisedSectoralModeNeg (|m| + (k : ℝ)) k hθ φ, add_sub_cancel_right,
      abs_of_neg hm]
    simp
  · intro θ hθ φ
    exact angularCasimir_raisedSectoralModeNeg (|m| + (k : ℝ)) k hθ φ

/-! ### Section 2: Group-Theoretical Classification and Parameter Space -/

/-- Existence of a nontrivial associated Legendre solution regular at both the north and south
poles for parameters $(\nu, m)$. -/
@[expose]
def HasRegularAngularMode (ν m : ℝ) : Prop :=
  ∃ Θ : ℝ → ℝ, IsAssocLegendreSol ν m Θ ∧ (∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0) ∧
    IsRegularAtNorthPole Θ ∧ IsRegularAtSouthPole Θ

/-- Definitional unfolding of `HasRegularAngularMode`. -/
theorem hasRegularAngularMode_def (ν m : ℝ) :
    HasRegularAngularMode ν m ↔
      ∃ Θ : ℝ → ℝ, IsAssocLegendreSol ν m Θ ∧ (∃ θ ∈ Set.Ioo 0 π, Θ θ ≠ 0) ∧
        IsRegularAtNorthPole Θ ∧ IsRegularAtSouthPole Θ :=
  Iff.rfl

/-- Exact spectral characterization of globally regular angular modes for $\nu \ge 0$: a nontrivial
both-pole regular associated Legendre solution exists if and only if $\nu = |m| + k$ for some
$k \in \mathbb{N}$. -/
theorem hasRegularAngularMode_iff {ν : ℝ} (hν : 0 ≤ ν) (m : ℝ) :
    HasRegularAngularMode ν m ↔ ∃ k : ℕ, ν = |m| + (k : ℝ) := by
  constructor
  · rintro ⟨Θ, hsol, hne, hN, hS⟩
    obtain ⟨k, hk⟩ := (proposition_singularity_dichotomy hν hsol hN hne).2.mp hS
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    refine ⟨assocLegendreHypergeom (|m| + (k : ℝ)) m,
      isAssocLegendreSol_assocLegendreHypergeom _ m,
      exists_assocLegendreHypergeom_ne_zero _ m,
      isRegularAtNorthPole_assocLegendreHypergeom _ m,
      isRegularAtSouthPole_assocLegendreHypergeom_of_terminating (Or.inl ⟨k, by ring⟩)⟩

/-- Forbidden parameter-space region: no nontrivial both-pole regular angular mode exists when
$0 \le \nu < |m|$. -/
theorem not_hasRegularAngularMode_of_lt_abs {ν m : ℝ} (hν : 0 ≤ ν) (h : ν < |m|) :
    ¬ HasRegularAngularMode ν m := by
  rw [hasRegularAngularMode_iff hν m]
  rintro ⟨k, hk⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Trivial constant-mode parameter locus $(\nu, m) = (0, 0)$. -/
@[expose]
def IsTrivialParam (ν m : ℝ) : Prop :=
  ν = 0 ∧ m = 0

/-- Definitional unfolding of `IsTrivialParam`. -/
theorem isTrivialParam_def (ν m : ℝ) : IsTrivialParam ν m ↔ ν = 0 ∧ m = 0 :=
  Iff.rfl

/-- Sectoral parameter locus $\nu = |m| > 0$. -/
@[expose]
def IsSectoralParam (ν m : ℝ) : Prop :=
  ν = |m| ∧ 0 < |m|

/-- Definitional unfolding of `IsSectoralParam`. -/
theorem isSectoralParam_def (ν m : ℝ) : IsSectoralParam ν m ↔ ν = |m| ∧ 0 < |m| :=
  Iff.rfl

/-- Tesseral parameter locus $0 < |m| < \nu$ with $\nu - |m| \in \mathbb{Z}_{>0}$. -/
@[expose]
def IsTesseralParam (ν m : ℝ) : Prop :=
  0 < |m| ∧ |m| < ν ∧ ∃ k : ℕ, 0 < k ∧ ν = |m| + (k : ℝ)

/-- Definitional unfolding of `IsTesseralParam`. -/
theorem isTesseralParam_def (ν m : ℝ) :
    IsTesseralParam ν m ↔ 0 < |m| ∧ |m| < ν ∧ ∃ k : ℕ, 0 < k ∧ ν = |m| + (k : ℝ) :=
  Iff.rfl

/-- Zonal parameter locus $m = 0$ with positive integer degree $\nu \in \mathbb{Z}_{>0}$. -/
@[expose]
def IsZonalParam (ν m : ℝ) : Prop :=
  m = 0 ∧ ∃ n : ℕ, 0 < n ∧ ν = (n : ℝ)

/-- Definitional unfolding of `IsZonalParam`. -/
theorem isZonalParam_def (ν m : ℝ) :
    IsZonalParam ν m ↔ m = 0 ∧ ∃ n : ℕ, 0 < n ∧ ν = (n : ℝ) :=
  Iff.rfl

private lemma contDiff_poly_eval (P : Polynomial ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ P.eval x) := by
  have heq : (fun x : ℝ ↦ P.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
    ext x
    exact P.eval_eq_sum_range x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma isAssocLegendreSol_legendre (n : ℕ) :
    IsAssocLegendreSol (n : ℝ) 0 (fun θ ↦ (Polynomial.legendre n).eval (Real.cos θ)) := by
  have hC : ContDiffOn ℝ 2 (fun θ ↦ (Polynomial.legendre n).eval (Real.cos θ)) (Set.Ioo 0 π) :=
    ((contDiff_poly_eval (Polynomial.legendre n)).comp
      (Real.contDiff_cos.of_le le_top)).contDiffOn
  rw [← angularCasimir_separableMode_eq_iff_assocLegendre (n : ℝ) 0 hC]
  obtain ⟨c, hc_ne, hc⟩ := zonal_loweredSectoralMode_eq_legendre n
  intro θ hθ φ
  have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
      loweredSectoralMode (n : ℝ) n s t =
        c * separableMode (fun u ↦ (((Polynomial.legendre n).eval (Real.cos u) : ℝ) : ℂ)) 0 s t :=
    fun s hs t ↦ by rw [hc s hs t, separableMode_zero_right]
  have hcas := angularCasimir_loweredSectoralMode (n : ℝ) n hθ φ
  rw [angularCasimir_congr_polar hθ hcongr, angularCasimir_const_mul, hcongr θ hθ φ] at hcas
  apply mul_left_cancel₀ hc_ne
  simpa [mul_assoc, mul_left_comm] using hcas

/-- For every real `m > 0` and `k : ℕ`, `rodriguesProfile (m + k) k` solves the associated
Legendre equation with parameters `(m + k, m)`. -/
theorem isAssocLegendreSol_rodriguesProfile_add {m : ℝ} (hm : 0 < m) (k : ℕ) :
    IsAssocLegendreSol (m + (k : ℝ)) m (rodriguesProfile (m + (k : ℝ)) k) := by
  obtain ⟨P, -, hP⟩ := exists_poly_rodriguesProfile_add m hm k
  have hsin_c2 : ContDiffOn ℝ 2 (fun θ : ℝ ↦ Real.sin θ ^ m) (Set.Ioo 0 π) :=
    (Real.contDiff_sin.of_le le_top).contDiffOn.rpow_const_of_ne fun θ hθ ↦
      (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hP_c2 : ContDiffOn ℝ 2 (fun θ : ℝ ↦ P.eval (Real.cos θ)) (Set.Ioo 0 π) :=
    ((contDiff_poly_eval P).comp (Real.contDiff_cos.of_le le_top)).contDiffOn
  have hC : ContDiffOn ℝ 2 (rodriguesProfile (m + (k : ℝ)) k) (Set.Ioo 0 π) :=
    (hsin_c2.mul hP_c2).congr hP
  rw [← angularCasimir_separableMode_eq_iff_assocLegendre (m + (k : ℝ)) m hC]
  have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
      loweredSectoralMode (m + (k : ℝ)) k s t =
        separableMode (fun u ↦ ((rodriguesProfile (m + (k : ℝ)) k u : ℝ) : ℂ)) m s t := by
    intro s hs t
    rw [loweredSectoralMode_eq_rodrigues (m + (k : ℝ)) k hs t, separableMode_def]
    congr 2
    push_cast
    ring
  intro θ hθ φ
  rw [← angularCasimir_congr_polar hθ hcongr, ← hcongr θ hθ φ]
  exact angularCasimir_loweredSectoralMode (m + (k : ℝ)) k hθ φ

private lemma sectoralModeNeg_periodic_two_pi_iff (m : ℝ) :
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
        sectoralModeNeg m θ (φ + 2 * π) = sectoralModeNeg m θ φ) ↔
      ∃ k : ℤ, m = k := by
  constructor
  · intro h
    have hpos : ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
        sectoralMode m θ (φ + 2 * π) = sectoralMode m θ φ := by
      intro θ hθ φ
      have h1 := congrArg star (h θ hθ φ)
      simpa only [← star_sectoralMode, star_star] using h1
    exact (sectoralMode_periodic_two_pi_iff m).mp hpos
  · intro hk θ hθ φ
    have hpos := (sectoralMode_periodic_two_pi_iff m).mpr hk θ hθ φ
    simpa only [star_sectoralMode] using congrArg star hpos

/-- Full-sphere mode spectrum: for $\nu \ge 0$, a regular angular mode with integer azimuthal
index $m \in \mathbb{Z}$ exists if and only if $\nu = \ell \in \mathbb{N}$ and $m = z \in
\mathbb{Z}$ with $|z| \le \ell$. -/
theorem full_sphere_mode_spectrum_iff {ν : ℝ} (hν : 0 ≤ ν) (m : ℝ) :
    (HasRegularAngularMode ν m ∧ ∃ z : ℤ, m = z) ↔
      ∃ (ℓ : ℕ) (z : ℤ), ν = (ℓ : ℝ) ∧ m = (z : ℝ) ∧ |z| ≤ (ℓ : ℤ) := by
  rw [hasRegularAngularMode_iff hν m]
  constructor
  · rintro ⟨⟨k, hνk⟩, ⟨z, rfl⟩⟩
    have hnat_eq : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
    refine ⟨z.natAbs + k, z, ?_, rfl, by omega⟩
    rw [hνk, Nat.cast_add, show |(z : ℝ)| = (z.natAbs : ℝ) by
      rw [← Int.cast_abs, hnat_eq, Int.cast_natCast]]
  · rintro ⟨ℓ, z, rfl, rfl, hle⟩
    have hnat_eq : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
    refine ⟨⟨ℓ - z.natAbs, ?_⟩, ⟨z, rfl⟩⟩
    have hnat : z.natAbs ≤ ℓ := by omega
    rw [show |(z : ℝ)| = (z.natAbs : ℝ) by rw [← Int.cast_abs, hnat_eq, Int.cast_natCast],
      Nat.cast_sub hnat]
    ring

/-- Group-Theoretical Classification of spherical harmonics and their continuous-parameter
extensions (`thm:classification`, repaired sharp statement):
1. For $\nu \ge 0$, `HasRegularAngularMode ν m` holds if and only if $(\nu, m)$ lies in exactly
   one of the four pairwise disjoint loci: trivial $(0,0)$, sectoral, tesseral, or zonal.
2. Sectoral modes ($\nu = |m| > 0$) arise for any real $|m| > 0$ from highest-weight ($m > 0$) or
   lowest-weight ($m < 0$) first-order annihilation, are regular at both poles, and are
   $2\pi$-periodic in $\phi$ if and only if $m \in \mathbb{Z}$.
3. Tesseral modes ($\nu > |m| > 0$, $\nu - |m| = k \in \mathbb{Z}_{>0}$) are realized by $k$-fold
   ladder lowering (`loweredSectoralMode`) for $m > 0$ or raising (`raisedSectoralModeNeg`) for
   $m < 0$, with discrete $\nu = |m| + k$ for fixed $m$.
4. Zonal modes ($m = 0$) admit a regular nontrivial solution for $\nu \ge 0$ if and only if
   $\nu = n \in \mathbb{N}$, realized by $n$-fold lowering proportional to $P_n(\cos\theta)$,
   and at $\nu = 0$ every north-pole regular solution is constant on $(0, \pi)$.
5. Under azimuthal $2\pi$-periodicity ($m \in \mathbb{Z}$), the regular spectrum for $\nu \ge 0$
   is precisely the integer spherical-harmonic lattice $\{(\ell, z) : \ell \in \mathbb{N},
   z \in \mathbb{Z}, |z| \le \ell\}$. -/
theorem theorem_group_theoretical_classification :
    (∀ {ν : ℝ}, 0 ≤ ν → ∀ m : ℝ,
      (HasRegularAngularMode ν m ↔
        IsTrivialParam ν m ∨ IsSectoralParam ν m ∨ IsTesseralParam ν m ∨ IsZonalParam ν m) ∧
      ¬ (IsTrivialParam ν m ∧ IsSectoralParam ν m) ∧
      ¬ (IsTrivialParam ν m ∧ IsTesseralParam ν m) ∧
      ¬ (IsTrivialParam ν m ∧ IsZonalParam ν m) ∧
      ¬ (IsSectoralParam ν m ∧ IsTesseralParam ν m) ∧
      ¬ (IsSectoralParam ν m ∧ IsZonalParam ν m) ∧
      ¬ (IsTesseralParam ν m ∧ IsZonalParam ν m)) ∧
    (∀ m : ℝ, m ≠ 0 →
      HasRegularAngularMode |m| m ∧
      (0 < m →
        (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, angularLPlus (sectoralMode m) θ φ = 0) ∧
        IsRegularAtNorthPole (fun θ ↦ Real.sin θ ^ m) ∧
        IsRegularAtSouthPole (fun θ ↦ Real.sin θ ^ m) ∧
        ((∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
            sectoralMode m θ (φ + 2 * π) = sectoralMode m θ φ) ↔ ∃ k : ℤ, m = k)) ∧
      (m < 0 →
        (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, angularLMinus (sectoralModeNeg |m|) θ φ = 0) ∧
        IsRegularAtNorthPole (fun θ ↦ Real.sin θ ^ |m|) ∧
        IsRegularAtSouthPole (fun θ ↦ Real.sin θ ^ |m|) ∧
        ((∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
            sectoralModeNeg |m| θ (φ + 2 * π) = sectoralModeNeg |m| θ φ) ↔
          ∃ k : ℤ, m = k))) ∧
    ((∀ {ν : ℝ}, 0 ≤ ν → ∀ m : ℝ,
        (HasRegularAngularMode ν m ∧ |m| < ν) ↔ ∃ k : ℕ, 0 < k ∧ ν = |m| + (k : ℝ)) ∧
      (∀ (m : ℝ) (k : ℕ), 0 < m → 0 < k →
        IsTesseralParam (m + (k : ℝ)) m ∧ HasRegularAngularMode (m + (k : ℝ)) m ∧
        (∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode (m + (k : ℝ)) k θ 0 ≠ 0) ∧
        IsRegularAtNorthPole (rodriguesProfile (m + (k : ℝ)) k) ∧
        IsRegularAtSouthPole (rodriguesProfile (m + (k : ℝ)) k)) ∧
      (∀ (m : ℝ) (k : ℕ), m < 0 → 0 < k →
        IsTesseralParam (|m| + (k : ℝ)) m ∧ HasRegularAngularMode (|m| + (k : ℝ)) m ∧
        (∃ θ ∈ Set.Ioo 0 π, raisedSectoralModeNeg (|m| + (k : ℝ)) k θ 0 ≠ 0) ∧
        IsRegularAtNorthPole (fun θ ↦ (-1 : ℝ) ^ k * rodriguesProfile (|m| + (k : ℝ)) k θ) ∧
        IsRegularAtSouthPole (fun θ ↦ (-1 : ℝ) ^ k * rodriguesProfile (|m| + (k : ℝ)) k θ))) ∧
    ((∀ {ν : ℝ}, 0 ≤ ν → (HasRegularAngularMode ν 0 ↔ ∃ n : ℕ, ν = (n : ℝ))) ∧
      (∀ n : ℕ,
        (∃ c : ℂ, c ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
          loweredSectoralMode (n : ℝ) n θ φ =
            c * (((Polynomial.legendre n).eval (Real.cos θ) : ℝ) : ℂ)) ∧
        IsAssocLegendreSol (n : ℝ) 0 (fun θ ↦ (Polynomial.legendre n).eval (Real.cos θ))) ∧
      (∀ Θ : ℝ → ℝ, IsAssocLegendreSol 0 0 Θ → IsRegularAtNorthPole Θ →
        ∃ C : ℝ, ∀ θ ∈ Set.Ioo 0 π, Θ θ = C)) ∧
    (∀ {ν : ℝ}, 0 ≤ ν → ∀ m : ℝ,
      (HasRegularAngularMode ν m ∧ ∃ z : ℤ, m = z) ↔
        ∃ (ℓ : ℕ) (z : ℤ), ν = (ℓ : ℝ) ∧ m = (z : ℝ) ∧ |z| ≤ (ℓ : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_, fun hν m ↦ full_sphere_mode_spectrum_iff hν m⟩
  · intro ν hν m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hasRegularAngularMode_iff hν m]
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hm : m = 0
        · subst hm
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · exact Or.inl ⟨by simp, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, k, hk, by simp⟩))
        · have habs : 0 < |m| := abs_pos.mpr hm
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · exact Or.inr (Or.inl ⟨by simp, habs⟩)
          · refine Or.inr (Or.inr (Or.inl ⟨habs, ?_, k, hk, rfl⟩))
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
            linarith
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, -, k, -, rfl⟩ | ⟨rfl, n, -, rfl⟩)
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨k, rfl⟩
        · exact ⟨n, by simp⟩
    · rintro ⟨⟨-, rfl⟩, ⟨-, hpos⟩⟩
      simp at hpos
    · rintro ⟨⟨-, rfl⟩, ⟨hpos, -⟩⟩
      simp at hpos
    · rintro ⟨⟨rfl, -⟩, ⟨-, n, hn, hνn⟩⟩
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      linarith
    · rintro ⟨⟨h1, -⟩, ⟨-, hlt, -⟩⟩
      linarith
    · rintro ⟨⟨-, hpos⟩, ⟨rfl, -⟩⟩
      simp at hpos
    · rintro ⟨⟨hpos, -⟩, ⟨rfl, -⟩⟩
      simp at hpos
  · intro m hm
    refine ⟨(hasRegularAngularMode_iff (abs_nonneg m) m).mpr ⟨0, by simp⟩, ?_, ?_⟩
    · intro hpos
      exact ⟨fun _ hθ φ ↦ angularLPlus_sectoralMode m hθ φ,
        isRegularAtNorthPole_of_tendsto (tendsto_sin_rpow_zero hpos),
        isRegularAtSouthPole_of_tendsto (tendsto_sin_rpow_pi hpos),
        sectoralMode_periodic_two_pi_iff m⟩
    · intro hneg
      have habs : 0 < |m| := abs_pos.mpr hm
      refine ⟨fun _ hθ φ ↦ angularLMinus_sectoralModeNeg |m| hθ φ,
        isRegularAtNorthPole_of_tendsto (tendsto_sin_rpow_zero habs),
        isRegularAtSouthPole_of_tendsto (tendsto_sin_rpow_pi habs), ?_⟩
      rw [sectoralModeNeg_periodic_two_pi_iff |m|, abs_of_neg hneg]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        push_cast
        linarith
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        push_cast
        linarith
  · refine ⟨?_, ?_, ?_⟩
    · intro ν hν m
      rw [hasRegularAngularMode_iff hν m]
      constructor
      · rintro ⟨⟨k, rfl⟩, hlt⟩
        have hk : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hlt
          · exact hk
        exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        exact ⟨⟨k, rfl⟩, by linarith⟩
    · intro m k hm hk
      have hreg := loweredSectoralMode_tesseral_regular hm k
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hlt : |m| < m + (k : ℝ) := by
        rw [abs_of_pos hm]
        linarith
      refine ⟨⟨by rwa [abs_of_pos hm], hlt, k, hk, by rw [abs_of_pos hm]⟩,
        (hasRegularAngularMode_iff (by linarith) m).mpr ⟨k, by rw [abs_of_pos hm]⟩,
        hreg.1, isRegularAtNorthPole_of_tendsto hreg.2.1,
        isRegularAtSouthPole_of_tendsto hreg.2.2.1⟩
    · intro m k hm hk
      have hreg := raisedSectoralModeNeg_tesseral_regular hm k
      have habs : 0 < |m| := abs_pos.mpr (ne_of_lt hm)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      refine ⟨⟨habs, by linarith, k, hk, rfl⟩,
        (hasRegularAngularMode_iff (by linarith) m).mpr ⟨k, rfl⟩,
        hreg.1, isRegularAtNorthPole_of_tendsto hreg.2.1,
        isRegularAtSouthPole_of_tendsto hreg.2.2.1⟩
  · refine ⟨?_, fun n ↦ ⟨zonal_loweredSectoralMode_eq_legendre n, isAssocLegendreSol_legendre n⟩,
      ?_⟩
    · intro ν hν
      rw [hasRegularAngularMode_iff hν 0]
      simp
    · intro Θ hsol hN
      obtain ⟨C, hC⟩ := eq_const_mul_assocLegendreHypergeom_of_isRegularAtNorthPole hsol hN
      refine ⟨C, fun θ hθ ↦ ?_⟩
      have h := hC θ hθ
      rw [assocLegendreHypergeom_sectoral_of_nonneg (le_refl (0 : ℝ)), Real.rpow_zero, mul_one] at h
      exact h

/-! ### Section 3: Spherical Bessel Functions and Electromagnetic Cavity Modes -/

/-- Spherical Bessel function of the first kind of continuous real order $\nu$:
$j_\nu(x) = \sqrt{\pi / (2x)}\, J_{\nu + 1/2}(x)$. -/
@[expose]
def sphericalBesselReal (ν x : ℝ) : ℝ :=
  Real.sqrt (π / (2 * x)) * Real.besselJ (ν + 1 / 2) x

/-- Unapplied definitional equation for `sphericalBesselReal`. -/
theorem sphericalBesselReal_def (ν : ℝ) :
    sphericalBesselReal ν = fun x ↦ Real.sqrt (π / (2 * x)) * Real.besselJ (ν + 1 / 2) x := by
  rfl

/-- Pointwise evaluation of `sphericalBesselReal`. -/
@[simp]
theorem sphericalBesselReal_apply (ν x : ℝ) :
    sphericalBesselReal ν x = Real.sqrt (π / (2 * x)) * Real.besselJ (ν + 1 / 2) x := by
  rfl

/-- Elementary formula $j_0(x) = \sin(x) / x$ for $x > 0$. -/
theorem sphericalBesselReal_zero {x : ℝ} (hx : 0 < x) :
    sphericalBesselReal 0 x = Real.sin x / x := by
  rw [sphericalBesselReal_apply, zero_add, Real.besselJ_one_half hx, ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ π / (2 * x))]
  have hprod : π / (2 * x) * (2 / (π * x)) = 1 / x ^ 2 := by
    field_simp [Real.pi_ne_zero, hx.ne']
  rw [hprod, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hx.le]
  ring

/-- The radial Debye potential $j_0(kr)$ solves the spherically symmetric scalar radial Helmholtz
equation $\frac{1}{r^2} \frac{d}{dr}\bigl(r^2 \frac{d}{dr} j_0(kr)\bigr) + k^2 j_0(kr) = 0$
on $(0, \infty)$ for every $k > 0$. -/
theorem radial_helmholtz_sphericalBesselReal_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun u ↦ sphericalBesselReal 0 (k * u)) s) r +
      k ^ 2 * sphericalBesselReal 0 (k * r) = 0 := by
  have hd1 : ∀ s > 0,
      s ^ 2 * deriv (fun u ↦ sphericalBesselReal 0 (k * u)) s =
        s * Real.cos (k * s) - k⁻¹ * Real.sin (k * s) := by
    intro s hs
    have hev1 : (fun u ↦ sphericalBesselReal 0 (k * u)) =ᶠ[𝓝 s]
        fun u ↦ k⁻¹ * (Real.sin (k * u) * u⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      rw [sphericalBesselReal_zero (mul_pos hk hu)]
      field_simp [hk.ne', hu.ne']
    have h1 : HasDerivAt (fun u : ℝ ↦ k * u) k s := by
      simpa using (hasDerivAt_id' s).const_mul k
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (k * u)) (Real.cos (k * s) * k) s :=
      (Real.hasDerivAt_sin (k * s)).comp s h1
    have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hmul : HasDerivAt (fun u : ℝ ↦ k⁻¹ * (Real.sin (k * u) * u⁻¹))
        (k⁻¹ * (Real.cos (k * s) * k * s⁻¹ + Real.sin (k * s) * -(s ^ 2)⁻¹)) s :=
      (hsin.mul hinv).const_mul k⁻¹
    rw [hev1.deriv_eq, hmul.deriv]
    field_simp [hk.ne', hs.ne']
    ring
  have hev2 : (fun s ↦ s ^ 2 * deriv (fun u ↦ sphericalBesselReal 0 (k * u)) s) =ᶠ[𝓝 r]
      fun s ↦ s * Real.cos (k * s) - k⁻¹ * Real.sin (k * s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hd1 s hs
  have h1 : HasDerivAt (fun s : ℝ ↦ k * s) k r := by
    simpa using (hasDerivAt_id' r).const_mul k
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * r) * k) r :=
    (Real.hasDerivAt_cos (k * r)).comp r h1
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (Real.cos (k * r) * k) r :=
    (Real.hasDerivAt_sin (k * r)).comp r h1
  have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.cos (k * s) - k⁻¹ * Real.sin (k * s))
      ((1 * Real.cos (k * r) + r * (-Real.sin (k * r) * k)) - k⁻¹ * (Real.cos (k * r) * k)) r :=
    ((hasDerivAt_id' r).mul hcos).sub (hsin.const_mul k⁻¹)
  rw [hev2.deriv_eq, h2.deriv, sphericalBesselReal_zero (mul_pos hk hr)]
  field_simp [hk.ne', hr.ne']
  ring

/-- The radial Debye potential $j_0(kr)$ is nontrivial on $(0, \infty)$ for every $k > 0$. -/
theorem sphericalBesselReal_zero_nontrivial {k : ℝ} (hk : 0 < k) :
    ∃ r > 0, sphericalBesselReal 0 (k * r) ≠ 0 := by
  refine ⟨π / (2 * k), by positivity, ?_⟩
  have hkr : k * (π / (2 * k)) = π / 2 := by field_simp [hk.ne']
  rw [hkr, sphericalBesselReal_zero (by positivity), Real.sin_pi_div_two]
  positivity

/-- Radial electric field component $E_r = 0$ for a TE cavity mode. -/
@[expose]
def teElectricR (_ω _μ _m : ℝ) (_R _Θ : ℝ → ℝ) (_r _θ _φ : ℝ) : ℂ :=
  0

/-- Definitional unfolding of `teElectricR`. -/
theorem teElectricR_def (ω μ m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    teElectricR ω μ m R Θ r θ φ = 0 := by
  rfl

/-- Polar electric field component $E_\theta$ of a TE Debye-potential cavity mode. -/
@[expose]
def teElectricTheta (ω μ m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) : ℂ :=
  ((Complex.I * (ω : ℂ) * (μ : ℂ) * (m : ℂ)) / (Real.sin θ : ℂ)) *
    (R r : ℂ) * (Θ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `teElectricTheta`. -/
theorem teElectricTheta_def (ω μ m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    teElectricTheta ω μ m R Θ r θ φ =
      ((Complex.I * (ω : ℂ) * (μ : ℂ) * (m : ℂ)) / (Real.sin θ : ℂ)) *
        (R r : ℂ) * (Θ θ : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rfl

/-- Azimuthal electric field component $E_\phi$ of a TE Debye-potential cavity mode. -/
@[expose]
def teElectricPhi (ω μ m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) : ℂ :=
  Complex.I * (ω : ℂ) * (μ : ℂ) * (R r : ℂ) * ((deriv Θ θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `teElectricPhi`. -/
theorem teElectricPhi_def (ω μ m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    teElectricPhi ω μ m R Θ r θ φ =
      Complex.I * (ω : ℂ) * (μ : ℂ) * (R r : ℂ) * ((deriv Θ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rfl

/-- Radial electric field component $E_r$ of a TM Debye-potential cavity mode. -/
@[expose]
def tmElectricR (ν m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) : ℂ :=
  ((ν * (ν + 1) / r : ℝ) : ℂ) * (R r : ℂ) * (Θ θ : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `tmElectricR`. -/
theorem tmElectricR_def (ν m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    tmElectricR ν m R Θ r θ φ =
      ((ν * (ν + 1) / r : ℝ) : ℂ) * (R r : ℂ) * (Θ θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rfl

/-- Polar electric field component $E_\theta$ of a TM Debye-potential cavity mode. -/
@[expose]
def tmElectricTheta (m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) : ℂ :=
  ((deriv (fun s ↦ s * R s) r / r : ℝ) : ℂ) * ((deriv Θ θ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `tmElectricTheta`. -/
theorem tmElectricTheta_def (m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    tmElectricTheta m R Θ r θ φ =
      ((deriv (fun s ↦ s * R s) r / r : ℝ) : ℂ) * ((deriv Θ θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rfl

/-- Azimuthal electric field component $E_\phi$ of a TM Debye-potential cavity mode. -/
@[expose]
def tmElectricPhi (m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) : ℂ :=
  ((Complex.I * (m : ℂ)) / ((r * Real.sin θ : ℝ) : ℂ)) *
    ((deriv (fun s ↦ s * R s) r : ℝ) : ℂ) * (Θ θ : ℂ) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))

/-- Definitional unfolding of `tmElectricPhi`. -/
theorem tmElectricPhi_def (m : ℝ) (R Θ : ℝ → ℝ) (r θ φ : ℝ) :
    tmElectricPhi m R Θ r θ φ =
      ((Complex.I * (m : ℂ)) / ((r * Real.sin θ : ℝ) : ℂ)) *
        ((deriv (fun s ↦ s * R s) r : ℝ) : ℂ) * (Θ θ : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  rfl

/-- Null field at $(\nu, m) = (0, 0)$: while the spherical Debye potential $j_0(kr)$ is nontrivial
on $(0, \infty)$ and solves the scalar radial Helmholtz equation, all six TE and TM electric field
components derived from it vanish identically. -/
theorem null_field_at_zero_zero (ω μ k : ℝ) (hk : 0 < k) :
    let R : ℝ → ℝ := fun r ↦ sphericalBesselReal 0 (k * r)
    let Θ : ℝ → ℝ := fun _ ↦ 1
    (∃ r > 0, R r ≠ 0) ∧
    (∀ r > 0, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      teElectricR ω μ 0 R Θ r θ φ = 0 ∧
      teElectricTheta ω μ 0 R Θ r θ φ = 0 ∧
      teElectricPhi ω μ 0 R Θ r θ φ = 0 ∧
      tmElectricR 0 0 R Θ r θ φ = 0 ∧
      tmElectricTheta 0 R Θ r θ φ = 0 ∧
      tmElectricPhi 0 R Θ r θ φ = 0) := by
  refine ⟨sphericalBesselReal_zero_nontrivial hk, fun r _ θ _ φ ↦ ?_⟩
  simp [teElectricR_def, teElectricTheta_def, teElectricPhi_def, tmElectricR_def,
    tmElectricTheta_def, tmElectricPhi_def]

/-! ### Section 4: Conducting Wedge Quantisation, Radial BCs, and TE Zonal Survival -/

/-- TM azimuthal quantisation in a conducting wedge of opening angle $\Phi > 0$: Dirichlet
boundary conditions $\sin(m\phi) = 0$ at $\phi = 0, \Phi$ admit a nontrivial mode for $m \ge 0$
if and only if $m = n \pi / \Phi$ for a positive integer $n$. -/
theorem tm_wedge_azimuthal_quantisation {Φ : ℝ} (hΦ : 0 < Φ) {m : ℝ} (hm : 0 ≤ m) :
    (Real.sin (m * 0) = 0 ∧ Real.sin (m * Φ) = 0 ∧
      ∃ φ ∈ Set.Ioo 0 Φ, Real.sin (m * φ) ≠ 0) ↔
      ∃ n : ℕ, 0 < n ∧ m = (n : ℝ) * π / Φ := by
  constructor
  · rintro ⟨-, hΦ0, ⟨φ, -, hne⟩⟩
    have hm_ne : m ≠ 0 := by
      rintro rfl
      simp at hne
    have hm_pos : 0 < m := lt_of_le_of_ne hm hm_ne.symm
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hΦ0
    have hk_pos : 0 < k := by
      have hmul : (0 : ℝ) < (k : ℝ) * π := by linarith [mul_pos hm_pos hΦ]
      have hk_r : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast hk_r
    refine ⟨k.toNat, by omega, ?_⟩
    have hk_eq : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hk_eq]
    field_simp [hΦ.ne']
    linarith
  · rintro ⟨n, hn, rfl⟩
    refine ⟨by simp, ?_, ?_⟩
    · have harg : (n : ℝ) * π / Φ * Φ = (n : ℝ) * π := by field_simp [hΦ.ne']
      rw [harg, Real.sin_nat_mul_pi]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      refine ⟨Φ / (2 * (n : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
        nlinarith
      · have harg : (n : ℝ) * π / Φ * (Φ / (2 * (n : ℝ))) = π / 2 := by
          field_simp [hΦ.ne', hn_pos.ne']
        rw [harg, Real.sin_pi_div_two]
        norm_num

/-- TE azimuthal quantisation in a conducting wedge of opening angle $\Phi > 0$: Neumann boundary
conditions $\frac{d}{d\phi}\cos(m\phi) = 0$ at $\phi = 0, \Phi$ hold for $m \ge 0$ if and only
if $m = n \pi / \Phi$ for a non-negative integer $n$. -/
theorem te_wedge_azimuthal_quantisation {Φ : ℝ} (hΦ : 0 < Φ) {m : ℝ} (hm : 0 ≤ m) :
    (deriv (fun φ ↦ Real.cos (m * φ)) 0 = 0 ∧ deriv (fun φ ↦ Real.cos (m * φ)) Φ = 0) ↔
      ∃ n : ℕ, m = (n : ℝ) * π / Φ := by
  have hderiv : ∀ φ₀ : ℝ, deriv (fun φ ↦ Real.cos (m * φ)) φ₀ = -Real.sin (m * φ₀) * m := by
    intro φ₀
    have h1 : HasDerivAt (fun φ : ℝ ↦ m * φ) m φ₀ := by
      simpa using (hasDerivAt_id φ₀).const_mul m
    exact ((Real.hasDerivAt_cos (m * φ₀)).comp φ₀ h1).deriv
  simp only [hderiv, mul_zero, Real.sin_zero, neg_zero, zero_mul, true_and, mul_eq_zero,
    neg_eq_zero]
  constructor
  · rintro (hsin | rfl)
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_nn : 0 ≤ k := by
        have hmul : (0 : ℝ) ≤ (k : ℝ) * π := by nlinarith [mul_nonneg hm hΦ.le]
        have hk_r : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast hk_r
      refine ⟨k.toNat, ?_⟩
      have hk_eq : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
      rw [hk_eq]
      field_simp [hΦ.ne']
      linarith
    · exact ⟨0, by simp⟩
  · rintro ⟨n, rfl⟩
    left
    have harg : (n : ℝ) * π / Φ * Φ = (n : ℝ) * π := by field_simp [hΦ.ne']
    rw [harg, Real.sin_nat_mul_pi]

/-- Explicit azimuthal and tesseral indices for the $90^\circ$ conducting wedge
($\Phi = 2\pi - \pi/2 = 3\pi/2$): $m_1 = 2/3$, $m_2 = 4/3$ are non-integer, and the $k = 1$
tesseral modes at $\nu = 5/3$ and $\nu = 7/3$ admit globally regular angular modes. -/
theorem wedge_ninety_deg_indices :
    let Φ : ℝ := 2 * π - π / 2
    (1 : ℝ) * π / Φ = 2 / 3 ∧
    (2 : ℝ) * π / Φ = 4 / 3 ∧
    (¬ ∃ k : ℤ, (2 / 3 : ℝ) = (k : ℝ)) ∧
    (¬ ∃ k : ℤ, (4 / 3 : ℝ) = (k : ℝ)) ∧
    HasRegularAngularMode (5 / 3) (2 / 3) ∧
    HasRegularAngularMode (7 / 3) (4 / 3) ∧
    IsTesseralParam (5 / 3) (2 / 3) ∧
    IsTesseralParam (7 / 3) (4 / 3) := by
  dsimp only
  have h1 : (1 : ℝ) * π / (2 * π - π / 2) = 2 / 3 := by
    field_simp [Real.pi_ne_zero]
    ring
  have h2_eq : (2 : ℝ) * π / (2 * π - π / 2) = 4 / 3 := by
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨h1, h2_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h2 : (2 : ℝ) = (3 * k : ℤ) := by
      push_cast
      linarith
    have h2' : (2 : ℤ) = 3 * k := by exact_mod_cast h2
    omega
  · rintro ⟨k, hk⟩
    have h4 : (4 : ℝ) = (3 * k : ℤ) := by
      push_cast
      linarith
    have h4' : (4 : ℤ) = 4 * 1 := rfl
    have h4'' : (4 : ℤ) = 3 * k := by exact_mod_cast h4
    omega
  · rw [hasRegularAngularMode_iff (by norm_num)]
    exact ⟨1, by norm_num⟩
  · rw [hasRegularAngularMode_iff (by norm_num)]
    exact ⟨1, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 1, Nat.one_pos, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, 1, Nat.one_pos, by norm_num⟩

/-- Explicit azimuthal indices for the $180^\circ$ half-sphere control configuration
($\Phi = 2\pi - \pi = \pi$): $m_1 = 1$ and $m_2 = 2$. -/
theorem wedge_half_sphere_indices :
    let Φ : ℝ := 2 * π - π
    (1 : ℝ) * π / Φ = 1 ∧ (2 : ℝ) * π / Φ = 2 := by
  dsimp only
  constructor
  · field_simp [Real.pi_ne_zero]
    ring
  · field_simp [Real.pi_ne_zero]
    ring

/-- Complete exact azimuthal and angular-mode classification across all five conducting-wedge
configurations of Table I (`tab:configurations`): $\theta_w = 27^\circ$ ($\Phi = 333^\circ$),
$47^\circ$ ($\Phi = 313^\circ$), $73^\circ$ ($\Phi = 287^\circ$), $90^\circ$ ($\Phi = 270^\circ$),
and $180^\circ$ ($\Phi = 180^\circ$), confirming exact rational $m_1 = \pi/\Phi$ and
$m_2 = 2\pi/\Phi$, non-integrality of $m_1$ for the first four wedges, integrality for $180^\circ$,
and existence of both sectoral ($k = 0$) and tesseral ($k = 1$) regular angular modes in every
configuration. -/
theorem table_one_wedge_configurations :
    ((1 : ℝ) * π / ((333 / 180 : ℝ) * π) = 20 / 37 ∧
      (2 : ℝ) * π / ((333 / 180 : ℝ) * π) = 40 / 37 ∧
      (¬ ∃ z : ℤ, (20 / 37 : ℝ) = (z : ℝ)) ∧
      HasRegularAngularMode (20 / 37) (20 / 37) ∧
      HasRegularAngularMode (20 / 37 + 1) (20 / 37)) ∧
    ((1 : ℝ) * π / ((313 / 180 : ℝ) * π) = 180 / 313 ∧
      (2 : ℝ) * π / ((313 / 180 : ℝ) * π) = 360 / 313 ∧
      (¬ ∃ z : ℤ, (180 / 313 : ℝ) = (z : ℝ)) ∧
      HasRegularAngularMode (180 / 313) (180 / 313) ∧
      HasRegularAngularMode (180 / 313 + 1) (180 / 313)) ∧
    ((1 : ℝ) * π / ((287 / 180 : ℝ) * π) = 180 / 287 ∧
      (2 : ℝ) * π / ((287 / 180 : ℝ) * π) = 360 / 287 ∧
      (¬ ∃ z : ℤ, (180 / 287 : ℝ) = (z : ℝ)) ∧
      HasRegularAngularMode (180 / 287) (180 / 287) ∧
      HasRegularAngularMode (180 / 287 + 1) (180 / 287)) ∧
    ((1 : ℝ) * π / ((270 / 180 : ℝ) * π) = 2 / 3 ∧
      (2 : ℝ) * π / ((270 / 180 : ℝ) * π) = 4 / 3 ∧
      (¬ ∃ z : ℤ, (2 / 3 : ℝ) = (z : ℝ)) ∧
      HasRegularAngularMode (2 / 3) (2 / 3) ∧
      HasRegularAngularMode (2 / 3 + 1) (2 / 3)) ∧
    ((1 : ℝ) * π / ((180 / 180 : ℝ) * π) = 1 ∧
      (2 : ℝ) * π / ((180 / 180 : ℝ) * π) = 2 ∧
      (∃ z : ℤ, (1 : ℝ) = (z : ℝ)) ∧
      HasRegularAngularMode 1 1 ∧
      HasRegularAngularMode (1 + 1) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero]
      ring
    · field_simp [Real.pi_ne_zero]
      ring
    · rintro ⟨z, hz⟩
      have h : (20 : ℝ) = (37 * z : ℤ) := by
        push_cast
        linarith
      have h' : (20 : ℤ) = 37 * z := by exact_mod_cast h
      omega
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨0, by norm_num⟩
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨1, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero]
    · field_simp [Real.pi_ne_zero]
      ring
    · rintro ⟨z, hz⟩
      have h : (180 : ℝ) = (313 * z : ℤ) := by
        push_cast
        linarith
      have h' : (180 : ℤ) = 313 * z := by exact_mod_cast h
      omega
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨0, by norm_num⟩
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨1, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero]
    · field_simp [Real.pi_ne_zero]
      ring
    · rintro ⟨z, hz⟩
      have h : (180 : ℝ) = (287 * z : ℤ) := by
        push_cast
        linarith
      have h' : (180 : ℤ) = 287 * z := by exact_mod_cast h
      omega
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨0, by norm_num⟩
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨1, by norm_num⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero]
      ring
    · field_simp [Real.pi_ne_zero]
      ring
    · exact wedge_ninety_deg_indices.2.2.1
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨0, by norm_num⟩
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨1, by norm_num⟩
  · refine ⟨?_, ?_, ⟨1, by norm_num⟩, ?_, ?_⟩
    · field_simp [Real.pi_ne_zero]
    · field_simp [Real.pi_ne_zero]
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨0, by norm_num⟩
    · rw [hasRegularAngularMode_iff (by norm_num)]
      exact ⟨1, by norm_num⟩

/-- TM radial boundary condition $\frac{d}{dr}[r\, j_\nu(kr)]\big|_{r=a} = 0$ at cavity radius
$a$. -/
@[expose]
def tmRadialBC (ν k a : ℝ) : Prop :=
  deriv (fun r ↦ r * sphericalBesselReal ν (k * r)) a = 0

/-- Definitional unfolding of `tmRadialBC`. -/
theorem tmRadialBC_def (ν k a : ℝ) :
    tmRadialBC ν k a ↔ deriv (fun r ↦ r * sphericalBesselReal ν (k * r)) a = 0 :=
  Iff.rfl

/-- TE radial boundary condition $j_\nu(ka) = 0$ at cavity radius $a$. -/
@[expose]
def teRadialBC (ν k a : ℝ) : Prop :=
  sphericalBesselReal ν (k * a) = 0

/-- Definitional unfolding of `teRadialBC`. -/
theorem teRadialBC_def (ν k a : ℝ) :
    teRadialBC ν k a ↔ sphericalBesselReal ν (k * a) = 0 :=
  Iff.rfl

/-- Dimensionless rescaling of the TM radial boundary condition: for $k \ne 0$,
$\frac{d}{dr}[r\, j_\nu(kr)]\big|_{r=a} = 0$ is equivalent to
$\frac{d}{dx}[x\, j_\nu(x)]\big|_{x=ka} = 0$. -/
theorem tmRadialBC_iff_dimensionless {ν k a : ℝ} (hk : k ≠ 0) :
    tmRadialBC ν k a ↔ deriv (fun x ↦ x * sphericalBesselReal ν x) (k * a) = 0 := by
  rw [tmRadialBC_def]
  let f : ℝ → ℝ := fun x ↦ x * sphericalBesselReal ν x
  have hfun : (fun r : ℝ ↦ r * sphericalBesselReal ν (k * r)) =
      fun r : ℝ ↦ k⁻¹ * f (k * r) := by
    ext r
    simp only [f, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left k, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hk, one_mul]

/-- Cavity resonant frequency $f = c x / (2\pi a)$ associated with speed of light $c$, spherical
radius $a$, and dimensionless radial eigenvalue $x = ka$. -/
@[expose]
def cavityResonantFreq (c a x : ℝ) : ℝ :=
  c * x / (2 * π * a)

/-- Definitional unfolding of `cavityResonantFreq`. -/
@[simp]
theorem cavityResonantFreq_def (c a x : ℝ) :
    cavityResonantFreq c a x = c * x / (2 * π * a) :=
  rfl

/-- At wavenumber $k = 2\pi f / c$ for $f = \mathrm{cavityResonantFreq}\, c\, a\, x$, the TE radial
boundary condition `teRadialBC ν k a` is equivalent to $j_\nu(x) = 0$. -/
theorem teRadialBC_at_cavityResonantFreq (ν : ℝ) {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (x : ℝ) :
    teRadialBC ν (2 * π * cavityResonantFreq c a x / c) a ↔ sphericalBesselReal ν x = 0 := by
  rw [teRadialBC_def, cavityResonantFreq_def]
  have hka : 2 * π * (c * x / (2 * π * a)) / c * a = x := by
    field_simp [hc, ha, Real.pi_ne_zero]
  rw [hka]

/-- At wavenumber $k = 2\pi f / c$ for $f = \mathrm{cavityResonantFreq}\, c\, a\, x$ with $x \ne 0$,
the TM radial boundary condition `tmRadialBC ν k a` is equivalent to
$\frac{d}{dy}[y\, j_\nu(y)]\big|_{y=x} = 0$. -/
theorem tmRadialBC_at_cavityResonantFreq (ν : ℝ) {c a x : ℝ}
    (hc : c ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) :
    tmRadialBC ν (2 * π * cavityResonantFreq c a x / c) a ↔
      deriv (fun y ↦ y * sphericalBesselReal ν y) x = 0 := by
  have hk_eq : 2 * π * cavityResonantFreq c a x / c = x / a := by
    rw [cavityResonantFreq_def]
    field_simp [hc, ha, Real.pi_ne_zero]
  rw [hk_eq, tmRadialBC_iff_dimensionless (div_ne_zero hx ha), div_mul_cancel₀ x ha]

/-- Survival of TE zonal modes in arbitrary conducting wedges: for every integer $\nu \ge 1$ and
nontrivial radial profile $R$, the zonal angular function $\Theta(\theta) = P_\nu(\cos\theta)$
solves the $m = 0$ associated Legendre equation, is regular at both poles, automatically
satisfies the PEC wedge-face tangential vanishing conditions $E_r = E_\theta = 0$ identically for
all $\phi$, and produces a non-null azimuthal electric field $E_\phi$. -/
theorem te_zonal_modes_survive_arbitrary_wedge {ν : ℕ} (hν : 0 < ν) {ω μ : ℝ}
    (hω : ω ≠ 0) (hμ : μ ≠ 0) (R : ℝ → ℝ) (hR : ∃ r > 0, R r ≠ 0) :
    let Θ : ℝ → ℝ := fun θ ↦ (Polynomial.legendre ν).eval (Real.cos θ)
    (IsAssocLegendreSol (ν : ℝ) 0 Θ ∧ IsRegularAtNorthPole Θ ∧ IsRegularAtSouthPole Θ) ∧
    (∀ r > 0, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      teElectricR ω μ 0 R Θ r θ φ = 0 ∧ teElectricTheta ω μ 0 R Θ r θ φ = 0) ∧
    (∃ r > 0, ∃ θ ∈ Set.Ioo 0 π, teElectricPhi ω μ 0 R Θ r θ 0 ≠ 0) := by
  dsimp only
  let Θ : ℝ → ℝ := fun θ ↦ (Polynomial.legendre ν).eval (Real.cos θ)
  have hcont : Continuous Θ := (Polynomial.legendre ν).continuous.comp Real.continuous_cos
  refine ⟨⟨isAssocLegendreSol_legendre ν, isRegularAtNorthPole_of_continuous hcont,
      isRegularAtSouthPole_of_continuous hcont⟩,
    fun r _ θ _ φ ↦ by simp [teElectricR_def, teElectricTheta_def], ?_⟩
  obtain ⟨r, hr_pos, hr_ne⟩ := hR
  have hderiv_ne : Polynomial.derivative (Polynomial.legendre ν) ≠ 0 := by
    intro hzero
    have hdeg := Polynomial.derivative_eq_zero.mp hzero
    rw [Polynomial.natDegree_legendre] at hdeg
    omega
  obtain ⟨x, hx, hx_ne⟩ := exists_mem_Ioo_poly_eval_ne_zero hderiv_ne
  let θ : ℝ := Real.arccos x
  have hθ : θ ∈ Set.Ioo 0 π := ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have hderiv_Θ : deriv Θ θ =
      (Polynomial.derivative (Polynomial.legendre ν)).eval x * (-Real.sin θ) := by
    have hd := (Polynomial.hasDerivAt (Polynomial.legendre ν) (Real.cos θ)).comp θ
      (Real.hasDerivAt_cos θ)
    have hd' : HasDerivAt Θ
        ((Polynomial.derivative (Polynomial.legendre ν)).eval (Real.cos θ) * (-Real.sin θ)) θ :=
      hd
    simpa only [θ, Real.cos_arccos hx.1.le hx.2.le] using hd'.deriv
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd_ne : deriv Θ θ ≠ 0 := by
    rw [hderiv_Θ]
    exact mul_ne_zero hx_ne (neg_ne_zero.mpr hsin_pos.ne')
  refine ⟨r, hr_pos, θ, hθ, ?_⟩
  rw [teElectricPhi_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω))
        (Complex.ofReal_ne_zero.mpr hμ))
      (Complex.ofReal_ne_zero.mpr hr_ne))
    (Complex.ofReal_ne_zero.mpr hd_ne)

end Papers.arxiv_2512_20119

