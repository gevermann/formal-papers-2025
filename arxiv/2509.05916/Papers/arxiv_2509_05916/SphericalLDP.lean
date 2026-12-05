module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05916.Defs

import PaperLib.Probability.Moments.SubgaussianParam
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_05916.MainBounds
import Papers.arxiv_2509_05916.SeparableSlepian
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Spherical Large Deviations and Ground State Energy Bounds

Formalization of Section 3.1 and the spherical concrete results of
Stojnic (`arXiv:2509.05916`):

1. Exact evaluation `⨆ x ∈ unitSphere n, ∑ i, g i * x i = ‖WithLp.toLp 2 g‖` (`eq:ldpeq3`).
2. Non-asymptotic upper bound and thermodynamic limit `eq:ldpeq4`–`eq:ldpeq5` for the normalized
   chi-norm log-MGF `(1 / n) log E[exp (a √n ‖g‖₂)] → φ_1(γ̂)` via `gammaHatOf`.
3. Critical-point identities (`eq:ldpeq8`–`eq:ldpeq17`) for `c3HatSph` and `phi2Sph`, and
   non-asymptotic / asymptotic `Theorem 3` (`\label{thm:thm3}`, `eq:thm3eq1`) upper bounds.
4. Strict anti-monotonicity of `phiSph` on `[uStar p, ∞)`, characterization of `uGSSph p` for all
   `2 ≤ p` (`eq:ldpeq18`–`eq:ldpeq18a`), spherical GSE upper bounds (`eq:ldpeq18a`–`eq:ldpeq19`),
   and the `c3 → 0+` first-lifting bound `xiSphOne p = p` (`Table 1`).

## Main declarations

* `Papers.arxiv_2509_05916.iSup_unitSphere_inner_eq_norm`, `gammaHatOf`, `isMinOn_phi1Sph`,
  `sphGammaHat_optimizes_phi1Sph`, `integrable_exp_mul_norm_stdGaussianOn`,
  `log_integral_exp_mul_norm_le`, `tendsto_inv_n_log_integral_exp_mul_norm`.
* `Papers.arxiv_2509_05916.phi2Sph`, `c3HatSph`, `c3HatSph_quad_eq`,
  `two_mul_sphGammaHat_c3HatSph_mul_sqrt`, `phi2Sph_eq_ldpeq12`, `phi2Sph_c3HatSph_eq_ldpeq13`,
  `phi2Sph_c3HatSph_eq_phiSph`, `phiSph_eq_ldpeq13`.
* `Papers.arxiv_2509_05916.measureReal_zeta_unitSphere_pos`, `theorem_3_finite`, `theorem_3`,
  `theorem_3_of_tendsto`.
* `Papers.arxiv_2509_05916.strictAntiOn_phiSph`, `uGSSph_two`, `phiSph_uStar_pos`,
  `phiSph_sqrt_p_neg`, `uGSSph_mem_Ioo`, `phiSph_eq_zero_iff_eq_uGSSph`, `uGSSph_eq_sInf_sphGSObj`,
  `sph_gse_upper_bound`, `xiSphOne`, `xiSphOne_eq_p`.

## Source correspondence

* `multpartsph.tex`: Section 3.1 (`\label{sec:ldpsph}`, L1324–1506),
  `Theorem 3` (`\label{thm:thm3}`, `(eq:thm3eq0)`–`(eq:thm3eq1)`, `(eq:ldpeq2)`–`(eq:ldpeq19)`),
  and concrete first-lifting evaluation (`Table 1`, L1726–1760).

## Formalization Notes

* In `(eq:ldpeq14)` (`multpartsph.tex:1451`), the prose intermediate expression writes
  `-(1/2) \hat{c}_3 u + (1/2) \log(\hat{c}_3(p - 1) + u) - (1/4) \log(p)`, whereas by
  `(eq:ldpeq9)` and `(eq:ldpeq13)` the logarithmic term is
  `\log(2\hat{\gamma}) = \log((\hat{c}_3(p - 1) + u) / \sqrt{p}) =
  \log(\hat{c}_3(p - 1) + u) - (1/2)\log(p)` (missing a factor of `2` on the logarithm).
  The next line `(eq:ldpeq15)` (`multpartsph.tex:1457`) reverts to the exact `\log(...)`
  coefficient and yields `(eq:ldpeq17)` matching `phiSph`; the formalization connects
  `(eq:ldpeq13)` directly to `(eq:ldpeq15)` and `(eq:ldpeq17)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2509_05916

/-! ### Spherical Inner Product Supremum and Chi-Norm MGF Asymptotics -/

private lemma real_sub_one_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < (p : ℝ) - 1 :=
  by linarith [show (2 : ℝ) ≤ p from mod_cast hp]

private lemma real_sub_two_pos {p : ℕ} (hp : 3 ≤ p) : (0 : ℝ) < (p : ℝ) - 2 :=
  by linarith [show (3 : ℝ) ≤ p from mod_cast hp]

private lemma norm_toLp_sq {n : ℕ} (g : Fin n → ℝ) :
    ‖WithLp.toLp 2 g‖ ^ 2 = ∑ i : Fin n, g i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Exact dual-norm evaluation on the unit sphere (`(eq:ldpeq3)`):
`⨆ x ∈ unitSphere n, ∑ i, g i * x i = ‖WithLp.toLp 2 g‖` for `1 ≤ n`. -/
theorem iSup_unitSphere_inner_eq_norm {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    (⨆ x : ↥(unitSphere n), ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) =
      ‖WithLp.toLp 2 g‖ := by
  obtain ⟨x₀, hx₀⟩ := unitSphere_nonempty hn
  have : Nonempty ↥(unitSphere n) := ⟨⟨x₀, hx₀⟩⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  have hle_pt (x : ↥(unitSphere n)) :
      ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i ≤ ‖v‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      g (fun i ↦ (x : EuclideanSpace ℝ (Fin n)) i)
    rw [mem_unitSphere_iff_sum_sq.mp x.2, mul_one, ← norm_toLp_sq g] at hcs
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by simpa only [sq_abs] using hcs))
  have hbdd : BddAbove (Set.range fun x : ↥(unitSphere n) ↦
      ∑ i : Fin n, g i * (x : EuclideanSpace ℝ (Fin n)) i) :=
    ⟨‖v‖, by rintro _ ⟨x, rfl⟩; exact hle_pt x⟩
  refine le_antisymm (ciSup_le hle_pt) ?_
  by_cases hv : ‖v‖ = 0
  · have hg0 (i : Fin n) : g i = 0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp (by rw [← norm_toLp_sq g, hv]; ring) i (Finset.mem_univ i))
    exact (show (∑ i, g i * x₀ i) = ‖v‖ by simp [hv, hg0]) ▸ le_ciSup hbdd ⟨x₀, hx₀⟩
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let x₁ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hx₁ : x₁ ∈ unitSphere n := by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hval : (∑ i : Fin n, g i * x₁ i) = ‖v‖ := by
      simp_rw [show ∀ i, g i * x₁ i = ‖v‖⁻¹ * g i ^ 2 from fun i ↦ by
        change g i * (‖v‖⁻¹ * g i) = _; ring, ← Finset.mul_sum, ← norm_toLp_sq g]
      change ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖; field_simp [hv_pos.ne']
    exact hval ▸ le_ciSup hbdd ⟨x₁, hx₁⟩

/-- Optimal inner tilt parameter `γ̂(a) = (a + √(a^2 + 4)) / 4` optimizing `phi1Sph a`. -/
def gammaHatOf (a : ℝ) : ℝ := (a + Real.sqrt (a ^ 2 + 4)) / 4

/-- Definitional unfolding of `gammaHatOf`. -/
theorem gammaHatOf_def (a : ℝ) : gammaHatOf a = (a + Real.sqrt (a ^ 2 + 4)) / 4 := by rfl

private lemma abs_lt_sqrt_sq_add_four (a : ℝ) : |a| < Real.sqrt (a ^ 2 + 4) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)

/-- `gammaHatOf a > a / 2` for every `a : ℝ`. -/
theorem gammaHatOf_gt_half (a : ℝ) : a / 2 < gammaHatOf a := by
  rw [gammaHatOf_def]; linarith [abs_lt_sqrt_sq_add_four a, le_abs_self a]

/-- `gammaHatOf a > 0` for every `a : ℝ`. -/
theorem gammaHatOf_pos (a : ℝ) : 0 < gammaHatOf a := by
  rw [gammaHatOf_def]; linarith [abs_lt_sqrt_sq_add_four a, neg_le_abs a]

/-- Stationary equation `2 * γ̂(a) * (2 * γ̂(a) - a) = 1` (`(eq:ldpeq4a)`). -/
theorem two_mul_gammaHatOf_mul (a : ℝ) : 2 * gammaHatOf a * (2 * gammaHatOf a - a) = 1 := by
  rw [gammaHatOf_def]; linear_combination (Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + 4)) / 4

/-- Specialization `gammaHatOf (c3 * √p) = sphGammaHat p c3` (`(eq:ldpeq5)`). -/
theorem gammaHatOf_mul_sqrt (p : ℕ) (c3 : ℝ) :
    gammaHatOf (c3 * Real.sqrt p) = sphGammaHat p c3 := by
  rw [gammaHatOf_def, sphGammaHat_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]

/-- `sphGammaHat p c3 > 0` for all `p : ℕ` and `c3 : ℝ`. -/
theorem sphGammaHat_pos (p : ℕ) (c3 : ℝ) : 0 < sphGammaHat p c3 := by
  rw [← gammaHatOf_mul_sqrt]; exact gammaHatOf_pos _

/-- `c3 * √p / 2 < sphGammaHat p c3` for all `p : ℕ` and `c3 : ℝ`. -/
theorem sphGammaHat_gt_half (p : ℕ) (c3 : ℝ) : c3 * Real.sqrt p / 2 < sphGammaHat p c3 := by
  rw [← gammaHatOf_mul_sqrt]; exact gammaHatOf_gt_half _

/-- Stationary equation `2 * γ̂ * (2 * γ̂ - c3 √p) = 1` for `sphGammaHat p c3`. -/
theorem two_mul_sphGammaHat_mul (p : ℕ) (c3 : ℝ) :
    2 * sphGammaHat p c3 * (2 * sphGammaHat p c3 - c3 * Real.sqrt p) = 1 := by
  rw [← gammaHatOf_mul_sqrt]; exact two_mul_gammaHatOf_mul _

/-- `gammaHatOf a` minimizes `phi1Sph a` on `Set.Ioi (a / 2)` when `0 < a` (`(eq:ldpeq4a)`). -/
theorem isMinOn_phi1Sph {a : ℝ} (ha : 0 < a) :
    IsMinOn (phi1Sph a) (Set.Ioi (a / 2)) (gammaHatOf a) := by
  let γ₀ := gammaHatOf a; have hγ₀ : γ₀ ∈ Set.Ioi (a / 2) := gammaHatOf_gt_half a
  have hdiff {γ : ℝ} (hγ : a / 2 < γ) :
      HasDerivAt (phi1Sph a) (a * (1 - (2 * γ * (2 * γ - a))⁻¹)) γ := by
    have hγ0 : 0 < γ := by linarith
    have hsub0 : 0 < 2 * γ - a := by linarith
    have harg0 : 0 < 1 - a / (2 * γ) := by
      rw [show 1 - a / (2 * γ) = (2 * γ - a) / (2 * γ) by field_simp [hγ0.ne']]
      exact div_pos hsub0 (by positivity)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - a / (2 * x)) (a / (2 * γ ^ 2)) γ := by
      convert (((hasDerivAt_id' γ).inv hγ0.ne').const_mul (a / 2)).const_sub 1 using 1
      · ext x; dsimp; ring
      · field_simp [hγ0.ne']
    convert ((hasDerivAt_id' γ).mul_const a).sub ((h2.log harg0.ne').const_mul (2⁻¹ : ℝ)) using 1
    · ext x; rw [phi1Sph_def]; rfl
    · field_simp [hγ0.ne', hsub0.ne', harg0.ne']
  have hcont : ContinuousOn (phi1Sph a) (Set.Ioi (a / 2)) :=
    fun γ hγ ↦ (hdiff hγ).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (phi1Sph a) (Set.Ioc (a / 2) γ₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (a / 2) γ₀)
      (hcont.mono Set.Ioc_subset_Ioi_self) fun γ hγ ↦ ?_
    rw [interior_Ioc] at hγ; rw [(hdiff hγ.1).deriv]
    have hlt : 2 * γ * (2 * γ - a) < 1 :=
      (by nlinarith [hγ.1, hγ.2] : 2 * γ * (2 * γ - a) < 2 * γ₀ * (2 * γ₀ - a)).trans_eq
        (two_mul_gammaHatOf_mul a)
    have hinv : 1 < (2 * γ * (2 * γ - a))⁻¹ :=
      (one_lt_inv₀ (mul_pos (by linarith [hγ.1]) (by linarith [hγ.1]))).mpr hlt
    nlinarith
  have hmono : StrictMonoOn (phi1Sph a) (Set.Ici γ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici γ₀)
      (hcont.mono (Set.Ici_subset_Ioi.mpr hγ₀)) fun γ hγ ↦ ?_
    rw [interior_Ici] at hγ; rw [(hdiff (lt_trans hγ₀ hγ)).deriv]
    have h1 : 0 < 2 * γ₀ := by linarith [show a / 2 < γ₀ from hγ₀]
    have h2 : 0 < 2 * γ₀ - a := by linarith [show a / 2 < γ₀ from hγ₀]
    have hinv : (2 * γ * (2 * γ - a))⁻¹ < 1 := inv_lt_one_iff₀.mpr (.inr
      ((two_mul_gammaHatOf_mul a).symm.trans_lt (by nlinarith [show γ₀ < γ from hγ])))
    nlinarith
  intro γ hγ; rcases le_total γ γ₀ with hle | hge
  · exact hanti.antitoneOn ⟨hγ, hle⟩ ⟨hγ₀, le_rfl⟩ hle
  · exact hmono.monotoneOn le_rfl hge hge

/-- `sphGammaHat p c3` minimizes `phi1Sph (c3 * √p)` on `(c3 * √p / 2, ∞)` for `1 ≤ p`,
`0 < c3` (`(eq:ldpeq4a)`–`(eq:ldpeq5)`). -/
theorem sphGammaHat_optimizes_phi1Sph {p : ℕ} (hp : 1 ≤ p) {c3 : ℝ} (hc3 : 0 < c3) :
    IsMinOn (phi1Sph (c3 * Real.sqrt p)) (Set.Ioi (c3 * Real.sqrt p / 2)) (sphGammaHat p c3) := by
  rw [← gammaHatOf_mul_sqrt]
  exact isMinOn_phi1Sph (mul_pos hc3 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))

private lemma continuous_norm_toLp (n : ℕ) :
    Continuous fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖ := by
  rw [show (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) = fun g ↦ Real.sqrt (∑ i : Fin n, g i ^ 2) by
    ext g; rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]]
  exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).pow 2)

private lemma norm_toLp_le_sum_abs {n : ℕ} (g : Fin n → ℝ) :
    ‖WithLp.toLp 2 g‖ ≤ ∑ i : Fin n, |g i| := by
  have hsq : ‖WithLp.toLp 2 g‖ ^ 2 ≤ (∑ i : Fin n, |g i|) ^ 2 := by
    rw [norm_toLp_sq, show ∑ i : Fin n, g i ^ 2 = ∑ i : Fin n, |g i| ^ 2 from
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (g i)).symm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (g i)
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq

/-- Integrability of `g ↦ exp (c * ‖WithLp.toLp 2 g‖)` under `stdGaussianOn (Fin n)`. -/
theorem integrable_exp_mul_norm_stdGaussianOn (n : ℕ) (c : ℝ) :
    Integrable (fun g : Fin n → ℝ ↦ Real.exp (c * ‖WithLp.toLp 2 g‖)) (stdGaussianOn (Fin n)) := by
  refine (integrable_prod_exp_mul_abs_stdGaussianOn |c|).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm_toLp n))).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 : c * ‖WithLp.toLp 2 g‖ ≤ |c| * ‖WithLp.toLp 2 g‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
  have h2 : |c| * ‖WithLp.toLp 2 g‖ ≤ ∑ i : Fin n, |c| * |g i| := by
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_toLp_le_sum_abs g) (abs_nonneg c)
  simpa only [Real.exp_sum] using Real.exp_le_exp.mpr (h1.trans h2)

private lemma integral_exp_mul_sum_sq_stdGaussianOn (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun g : Fin n → ℝ ↦ Real.exp (t * ∑ i : Fin n, g i ^ 2))
      (stdGaussianOn (Fin n)) ∧
      (∫ g : Fin n → ℝ, Real.exp (t * ∑ i : Fin n, g i ^ 2) ∂stdGaussianOn (Fin n)) =
        ((Real.sqrt (1 - 2 * t))⁻¹) ^ n := by
  obtain ⟨hint1, hint_val⟩ := integral_exp_mul_sq_gaussianReal_zero ht
  rw [show (fun g : Fin n → ℝ ↦ Real.exp (t * ∑ i : Fin n, g i ^ 2)) =
      fun g : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (t * g i ^ 2) by
    ext g; rw [Finset.mul_sum, Real.exp_sum], stdGaussianOn_def]
  refine ⟨Integrable.fintype_prod fun _ ↦ hint1, ?_⟩
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (x : ℝ) ↦ Real.exp (t * x ^ 2))]
  simp [hint_val]

/-- Non-asymptotic chi-norm log-MGF upper bound (`(eq:ldpeq4)`–`(eq:ldpeq4a)`):
for `1 ≤ n`, `0 < a`, and `a / 2 < γ`,
`(n : ℝ)⁻¹ * log E[exp (a √n ‖g‖₂)] ≤ phi1Sph a γ`. -/
theorem log_integral_exp_mul_norm_le {n : ℕ} (hn : 1 ≤ n) {a γ : ℝ} (ha : 0 < a)
    (hγ : a / 2 < γ) :
    (n : ℝ)⁻¹ * Real.log (∫ g : Fin n → ℝ,
        Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖) ∂stdGaussianOn (Fin n)) ≤
      phi1Sph a γ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by linarith
  let t : ℝ := a / (4 * γ)
  have ht : t < 1 / 2 := by dsimp [t]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  obtain ⟨hint_sq, heq_sq⟩ := integral_exp_mul_sum_sq_stdGaussianOn n ht
  have hpt (g : Fin n → ℝ) :
      Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖) ≤
        Real.exp ((n : ℝ) * γ * a) * Real.exp (t * ∑ i : Fin n, g i ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [← norm_toLp_sq g]
    have hdiff : 0 ≤ 4 * γ * ((n : ℝ) * γ * a + t * ‖WithLp.toLp 2 g‖ ^ 2 -
        a * Real.sqrt n * ‖WithLp.toLp 2 g‖) := by
      rw [show 4 * γ * ((n : ℝ) * γ * a + t * ‖WithLp.toLp 2 g‖ ^ 2 -
          a * Real.sqrt n * ‖WithLp.toLp 2 g‖) = a * (2 * γ * Real.sqrt n - ‖WithLp.toLp 2 g‖) ^ 2
        by dsimp [t]; field_simp [hγ_pos.ne']; nlinarith [Real.sq_sqrt hn_pos.le]]; positivity
    linarith [nonneg_of_mul_nonneg_right hdiff (by positivity : 0 < 4 * γ)]
  have hint_norm := integrable_exp_mul_norm_stdGaussianOn n (a * Real.sqrt n)
  have hmono : (∫ g : Fin n → ℝ, Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖)
      ∂stdGaussianOn (Fin n)) ≤ Real.exp ((n : ℝ) * γ * a) * ((Real.sqrt (1 - 2 * t))⁻¹) ^ n :=
    (integral_mono hint_norm (hint_sq.const_mul _) hpt).trans_eq
      (by rw [integral_const_mul, heq_sq])
  have hpos_lhs : 0 < ∫ g : Fin n → ℝ, Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖)
      ∂stdGaussianOn (Fin n) := by
    have hle := integral_mono (integrable_const (1 : ℝ)) hint_norm fun g ↦
      Real.one_le_exp (mul_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)) (norm_nonneg _))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hle; linarith
  have h1m_pos : 0 < 1 - 2 * t := sub_pos.mpr (by linarith)
  have hlog := Real.log_le_log hpos_lhs hmono
  rw [Real.log_mul (Real.exp_pos _).ne'
      (pow_ne_zero n (inv_ne_zero (Real.sqrt_pos.mpr h1m_pos).ne')),
    Real.log_exp, Real.log_pow, Real.log_inv, Real.log_sqrt h1m_pos.le,
    show 1 - 2 * t = 1 - a / (2 * γ) by dsimp [t]; field_simp [hγ_pos.ne']; ring] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
  rw [phi1Sph_def]; field_simp [hn_pos.ne']; ring

private lemma measurable_sum_sq (n : ℕ) :
    Measurable fun g : Fin n → ℝ ↦ ∑ i : Fin n, g i ^ 2 :=
  (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2).measurable

private lemma integral_indicator_exp_sum_sq_le (n : ℕ) {t t' c : ℝ} (ht : t < 1 / 2)
    (ht' : t' < 1 / 2) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hpt : ∀ g ∈ S, t * ∑ i : Fin n, g i ^ 2 ≤ c * n + t' * ∑ i : Fin n, g i ^ 2) :
    (∫ g, S.indicator (fun g : Fin n → ℝ ↦ Real.exp (t * ∑ i : Fin n, g i ^ 2)) g
        ∂stdGaussianOn (Fin n)) ≤ Real.exp (c * n) * ((Real.sqrt (1 - 2 * t'))⁻¹) ^ n := by
  obtain ⟨hint, heq⟩ := integral_exp_mul_sum_sq_stdGaussianOn n ht'
  refine (integral_mono ((integral_exp_mul_sum_sq_stdGaussianOn n ht).1.indicator hS)
    (hint.const_mul _) fun g ↦ ?_).trans_eq (by rw [integral_const_mul, heq])
  by_cases hg : g ∈ S
  · rw [Set.indicator_of_mem hg, ← Real.exp_add]; exact Real.exp_le_exp.mpr (hpt g hg)
  · rw [Set.indicator_of_notMem hg]; positivity

private lemma neg_log_one_add_le {s : ℝ} (hs : -1 < s) : -Real.log (1 + s) ≤ -s / (1 + s) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + s))
  rw [Real.log_inv, inv_eq_one_div, div_sub_one (by linarith)] at h; exact h.trans_eq (by ring)

private lemma lower_tail_exp_sum_sq_le (n : ℕ) {t δ : ℝ} (ht : t < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let σ := (Real.sqrt (1 - 2 * t))⁻¹
    let r := Real.exp (δ / 4 * (1 - δ)) / Real.sqrt (1 + δ / 2)
    0 < r ∧ r < 1 ∧
      (∫ g : Fin n → ℝ, Set.indicator {g : Fin n → ℝ | ∑ i : Fin n, g i ^ 2 < (1 - δ) * n * σ ^ 2}
        (fun g ↦ Real.exp (t * ∑ i : Fin n, g i ^ 2)) g ∂stdGaussianOn (Fin n)) ≤
        σ ^ n * r ^ n := by
  intro σ r
  have h12t : 0 < 1 - 2 * t := sub_pos.mpr (by linarith)
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr h12t)
  let ε := δ / (4 * σ ^ 2); have hε_pos : 0 < ε := div_pos hδ0 (by positivity)
  have hr_pos : 0 < r := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))
  have hr_lt : r < 1 := by
    rw [← Real.exp_log hr_pos, Real.exp_lt_one_iff,
      Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by linarith)).ne',
      Real.log_exp, Real.log_sqrt (by linarith)]
    have hlog := div_le_div_of_nonneg_right
      (neg_log_one_add_le (by linarith : -1 < δ / 2)) zero_le_two
    simp only [neg_div] at hlog
    have hhm := mul_lt_mul_of_pos_left (by rw [lt_div_iff₀ (by linarith)]; nlinarith :
      1 - δ < 1 / (1 + δ / 2)) (by linarith : 0 < δ / 4)
    rw [show δ / 4 * (1 / (1 + δ / 2)) = (δ / 2) / (1 + δ / 2) / 2 by ring] at hhm; linarith
  refine ⟨hr_pos, hr_lt, ?_⟩
  have hmono := integral_indicator_exp_sum_sq_le n ht (t' := t - ε) (c := ε * (1 - δ) * σ ^ 2)
    (by linarith) (measurableSet_lt (measurable_sum_sq n) measurable_const) fun g hg ↦ by
      have : ∑ i, g i ^ 2 < (1 - δ) * n * σ ^ 2 := hg; nlinarith
  have h12_eq : (Real.sqrt (1 - 2 * (t - ε)))⁻¹ = σ / Real.sqrt (1 + δ / 2) := by
    have hσ_sq : 1 - 2 * t = (σ ^ 2)⁻¹ := by dsimp [σ]; rw [inv_pow, Real.sq_sqrt h12t.le, inv_inv]
    rw [show 1 - 2 * (t - ε) = (1 + δ / 2) / σ ^ 2 by
      rw [show 1 - 2 * (t - ε) = (1 - 2 * t) + 2 * ε by ring, hσ_sq]; dsimp [ε]; ring,
      Real.sqrt_div (by linarith), Real.sqrt_sq hσ_pos.le, inv_eq_one_div, one_div_div]
  refine hmono.trans_eq ?_; dsimp only [r]
  rw [h12_eq, div_pow, div_pow, ← Real.exp_nat_mul,
    show ε * (1 - δ) * σ ^ 2 * n = (ε * σ ^ 2) * (1 - δ) * n by ring,
    show ε * σ ^ 2 = δ / 4 by dsimp [ε]; field_simp [hσ_pos.ne']]; ring

private lemma upper_tail_exp_sum_sq_le (n : ℕ) {t δ : ℝ} (ht : t < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let σ := (Real.sqrt (1 - 2 * t))⁻¹
    let r := Real.exp (-(δ / 4) * (1 + δ)) / Real.sqrt (1 - δ / 2)
    0 < r ∧ r < 1 ∧
      (∫ g : Fin n → ℝ, Set.indicator {g : Fin n → ℝ | (1 + δ) * n * σ ^ 2 < ∑ i : Fin n, g i ^ 2}
        (fun g ↦ Real.exp (t * ∑ i : Fin n, g i ^ 2)) g ∂stdGaussianOn (Fin n)) ≤
        σ ^ n * r ^ n := by
  intro σ r
  have h12t : 0 < 1 - 2 * t := sub_pos.mpr (by linarith)
  have hσ_pos : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr h12t)
  let ε := δ / (4 * σ ^ 2); have hε_pos : 0 < ε := div_pos hδ0 (by positivity)
  have hr_pos : 0 < r := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by linarith))
  have hr_lt : r < 1 := by
    rw [← Real.exp_log hr_pos, Real.exp_lt_one_iff,
      Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by linarith)).ne',
      Real.log_exp, Real.log_sqrt (by linarith)]
    have hlog : -Real.log (1 - δ / 2) ≤ (δ / 2) / (1 - δ / 2) := by
      simpa only [← sub_eq_add_neg, neg_neg] using neg_log_one_add_le (by linarith : -1 < -(δ / 2))
    have hhm := mul_lt_mul_of_pos_left (by rw [div_lt_iff₀ (by linarith)]; nlinarith :
      1 / (1 - δ / 2) < 1 + δ) (by linarith : 0 < δ / 2)
    rw [mul_one_div] at hhm; linarith
  refine ⟨hr_pos, hr_lt, ?_⟩
  have hσ_sq : 1 - 2 * t = (σ ^ 2)⁻¹ := by dsimp [σ]; rw [inv_pow, Real.sq_sqrt h12t.le, inv_inv]
  have harg : 1 - 2 * (t + ε) = (1 - δ / 2) / σ ^ 2 := by
    rw [show 1 - 2 * (t + ε) = (1 - 2 * t) - 2 * ε by ring, hσ_sq]; dsimp [ε]; ring
  have hmono := integral_indicator_exp_sum_sq_le n ht (t' := t + ε) (c := -ε * (1 + δ) * σ ^ 2)
    (by have : 0 < 1 - 2 * (t + ε) := harg ▸ div_pos (by linarith) (sq_pos_of_pos hσ_pos); linarith)
    (measurableSet_lt measurable_const (measurable_sum_sq n)) fun g hg ↦ by
      have : (1 + δ) * n * σ ^ 2 < ∑ i, g i ^ 2 := hg; nlinarith
  have h12_eq : (Real.sqrt (1 - 2 * (t + ε)))⁻¹ = σ / Real.sqrt (1 - δ / 2) := by
    rw [harg, Real.sqrt_div (by linarith), Real.sqrt_sq hσ_pos.le, inv_eq_one_div, one_div_div]
  refine hmono.trans_eq ?_; dsimp only [r]
  rw [h12_eq, div_pow, div_pow, ← Real.exp_nat_mul,
    show -ε * (1 + δ) * σ ^ 2 * n = -(ε * σ ^ 2) * (1 + δ) * n by ring,
    show ε * σ ^ 2 = δ / 4 by dsimp [ε]; field_simp [hσ_pos.ne']]; ring

/-- Thermodynamic limit of the chi-norm log-MGF (`(eq:ldpeq4)`–`(eq:ldpeq5)`):
for `0 < a`, `(n : ℝ)⁻¹ * log E[exp (a √n ‖g‖₂)] → phi1Sph a (gammaHatOf a)` as `n → ∞`. -/
theorem tendsto_inv_n_log_integral_exp_mul_norm {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ g : Fin n → ℝ,
        Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖) ∂stdGaussianOn (Fin n)))
      atTop (𝓝 (phi1Sph a (gammaHatOf a))) := by
  let γ := gammaHatOf a; let σ := 2 * γ
  have hγ_gt := gammaHatOf_gt_half a; have hσ_pos : 0 < σ := mul_pos two_pos (gammaHatOf_pos a)
  have hstat : σ * (σ - a) = 1 := two_mul_gammaHatOf_mul a
  have ha_eq : a = σ - σ⁻¹ := by field_simp [hσ_pos.ne']; linarith
  let t : ℝ := (1 - (σ ^ 2)⁻¹) / 2
  have ht_lt : t < 1 / 2 := by dsimp [t]; linarith [show 0 < (σ ^ 2)⁻¹ by positivity]
  have ht_nn : 0 ≤ t := by
    have : (σ ^ 2)⁻¹ ≤ 1 := (inv_le_one₀ (sq_pos_of_pos hσ_pos)).mpr (by nlinarith)
    dsimp [t]; linarith
  have hσ_inv_eq : (Real.sqrt (1 - 2 * t))⁻¹ = σ := by
    rw [show 1 - 2 * t = (σ ^ 2)⁻¹ by dsimp [t]; ring, Real.sqrt_inv, Real.sqrt_sq hσ_pos.le,
      inv_inv]
  have hphi_eq : phi1Sph a γ = a * σ - t * σ ^ 2 + Real.log σ := by
    rw [phi1Sph_def, show γ * a = (σ ^ 2 - 1) / 2 by
        rw [show γ = σ / 2 by dsimp [σ]; ring, ha_eq]; field_simp [hσ_pos.ne'],
      show 1 - a / (2 * γ) = (σ ^ 2)⁻¹ by
        rw [show 2 * γ = σ from rfl, ha_eq]; field_simp [hσ_pos.ne']; ring,
      Real.log_inv, Real.log_pow, ha_eq]; dsimp [t]; field_simp [hσ_pos.ne']; ring
  rw [Metric.tendsto_atTop]; intro η hη
  have hδ_lim : Tendsto (fun δ : ℝ ↦
      a * σ * Real.sqrt (1 - δ) - t * (1 + δ) * σ ^ 2 + Real.log σ)
      (𝓝 0) (𝓝 (phi1Sph a γ)) := by
    rw [hphi_eq]; simpa only [sub_zero, Real.sqrt_one, mul_one, add_zero] using
      (show Continuous fun δ : ℝ ↦ a * σ * Real.sqrt (1 - δ) - t * (1 + δ) * σ ^ 2 + Real.log σ by
        fun_prop).tendsto 0
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.mp hδ_lim (η / 2) (by linarith)
  let δ := min (1 / 2 : ℝ) (ρ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hρ_pos)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_close := abs_lt.mp (by
    simpa only [Real.dist_eq] using hρ (show dist δ 0 < ρ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)))
  obtain ⟨hr1_pos, hr1_lt, _⟩ := lower_tail_exp_sum_sq_le 0 ht_lt hδ0 hδ1
  obtain ⟨hr2_pos, hr2_lt, _⟩ := upper_tail_exp_sum_sq_le 0 ht_lt hδ0 hδ1
  let r1 := Real.exp (δ / 4 * (1 - δ)) / Real.sqrt (1 + δ / 2)
  let r2 := Real.exp (-(δ / 4) * (1 + δ)) / Real.sqrt (1 - δ / 2)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (by
    simpa only [add_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr1_pos.le hr1_lt).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_pos.le hr2_lt)) (1 / 2) (by norm_num)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log (1 / 2)))
    (η / 2) (by linarith)
  refine ⟨max 1 (max N1 N2), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hupper := log_integral_exp_mul_norm_le hn1 ha hγ_gt
  let E : Set (Fin n → ℝ) :=
    {g | (1 - δ) * n * σ ^ 2 ≤ ∑ i, g i ^ 2 ∧ ∑ i, g i ^ 2 ≤ (1 + δ) * n * σ ^ 2}
  let L : Set (Fin n → ℝ) := {g | ∑ i, g i ^ 2 < (1 - δ) * n * σ ^ 2}
  let U : Set (Fin n → ℝ) := {g | (1 + δ) * n * σ ^ 2 < ∑ i, g i ^ 2}
  have hL_meas : MeasurableSet L := measurableSet_lt (measurable_sum_sq n) measurable_const
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const (measurable_sum_sq n)
  have hE_meas : MeasurableSet E := (measurableSet_le measurable_const (measurable_sum_sq n)).inter
    (measurableSet_le (measurable_sum_sq n) measurable_const)
  obtain ⟨hint_t, heq_t⟩ := integral_exp_mul_sum_sq_stdGaussianOn n ht_lt
  rw [hσ_inv_eq] at heq_t; let f : (Fin n → ℝ) → ℝ := fun g ↦ Real.exp (t * ∑ i, g i ^ 2)
  have h_Ec_int : (∫ g, Eᶜ.indicator f g ∂stdGaussianOn (Fin n)) ≤ σ ^ n * (r1 ^ n + r2 ^ n) := by
    have h1 := (lower_tail_exp_sum_sq_le n ht_lt hδ0 hδ1).2.2
    have h2 := (upper_tail_exp_sum_sq_le n ht_lt hδ0 hδ1).2.2; rw [hσ_inv_eq] at h1 h2
    have hnn (s : Set (Fin n → ℝ)) (g : Fin n → ℝ) : 0 ≤ s.indicator f g :=
      Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) g
    have hpt (g : Fin n → ℝ) : Eᶜ.indicator f g ≤ L.indicator f g + U.indicator f g := by
      by_cases hg : g ∈ E
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg)]
        exact add_nonneg (hnn L g) (hnn U g)
      · refine (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) g).trans ?_
        rcases not_and_or.mp hg with hL | hU
        · exact le_add_of_le_of_nonneg (by rw [Set.indicator_of_mem (not_le.mp hL)]) (hnn U g)
        · exact le_add_of_nonneg_of_le (hnn L g) (by rw [Set.indicator_of_mem (not_le.mp hU)])
    have hle := (integral_mono (hint_t.indicator hE_meas.compl)
      ((hint_t.indicator hL_meas).add (hint_t.indicator hU_meas)) hpt).trans_eq
      (integral_add (hint_t.indicator hL_meas) (hint_t.indicator hU_meas))
    linarith
  have hsum_ind : (∫ g, E.indicator f g ∂stdGaussianOn (Fin n)) +
      (∫ g, Eᶜ.indicator f g ∂stdGaussianOn (Fin n)) = ∫ g, f g ∂stdGaussianOn (Fin n) := by
    rw [← integral_add (hint_t.indicator hE_meas) (hint_t.indicator hE_meas.compl)]
    congr 1; ext g; by_cases h : g ∈ E <;> simp [h, f]
  have hr_sum_lt : r1 ^ n + r2 ^ n < 1 / 2 := by
    have hd := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hE_int_lb : (1 / 2 : ℝ) * σ ^ n ≤ ∫ g, E.indicator f g ∂stdGaussianOn (Fin n) := by
    linarith [hsum_ind, h_Ec_int, heq_t,
      mul_le_mul_of_nonneg_left hr_sum_lt.le (pow_pos hσ_pos n).le]
  let c₀ : ℝ := a * σ * Real.sqrt (1 - δ) - t * (1 + δ) * σ ^ 2
  have hpt_E (g : Fin n → ℝ) :
      Real.exp (n * c₀) * E.indicator f g ≤ Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖) := by
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq : (Real.sqrt (1 - δ) * Real.sqrt n * σ) ^ 2 ≤ ‖WithLp.toLp 2 g‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn_pos.le, norm_toLp_sq]
        linarith [hg.1]
      have h1 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq)
        (mul_nonneg ha.le (Real.sqrt_nonneg n))
      have h2 := mul_le_mul_of_nonneg_left hg.2 ht_nn
      refine (show n * c₀ + t * ∑ i, g i ^ 2 ≤
          a * Real.sqrt n * (Real.sqrt (1 - δ) * Real.sqrt n * σ) by
        dsimp [c₀]
        linear_combination h2 - a * σ * Real.sqrt (1 - δ) * Real.mul_self_sqrt hn_pos.le).trans h1
    · rw [Set.indicator_of_notMem hg, mul_zero]; exact (Real.exp_pos _).le
  have hbig_lb : Real.exp (n * c₀) * ((1 / 2 : ℝ) * σ ^ n) ≤
      ∫ g : Fin n → ℝ, Real.exp (a * Real.sqrt n * ‖WithLp.toLp 2 g‖) ∂stdGaussianOn (Fin n) :=
    (mul_le_mul_of_nonneg_left hE_int_lb (Real.exp_pos _).le).trans
      ((integral_const_mul _ _).symm.trans_le
        (integral_mono ((hint_t.indicator hE_meas).const_mul _)
          (integrable_exp_mul_norm_stdGaussianOn n _) hpt_E))
  have hinv_lb := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (Real.exp_pos _)
    (mul_pos (by norm_num) (pow_pos hσ_pos n))) hbig_lb) (inv_nonneg.mpr hn_pos.le)
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos (by norm_num) (pow_pos hσ_pos n)).ne',
    Real.log_exp, Real.log_mul (by norm_num) (pow_ne_zero n hσ_pos.ne'), Real.log_pow,
    show (n : ℝ)⁻¹ * ((n : ℝ) * c₀ + (Real.log (1 / 2) + (n : ℝ) * Real.log σ)) =
      (c₀ + Real.log σ) + (n : ℝ)⁻¹ * Real.log (1 / 2) by field_simp [hn_pos.ne']; ring] at hinv_lb
  have hlog2 := hN2 n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero, abs_lt] at hlog2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hδ_close.1, hlog2.1], by linarith⟩

/-! ### Critical-Point Tilt `c3HatSph` and Rate-Function Identities (`eq:ldpeq6`–`eq:ldpeq17`) -/

/-- Second-level spherical rate objective `φ_2(c_3)` from `(eq:ldpeq7)`. -/
def phi2Sph (p : ℕ) (u c3 : ℝ) : ℝ :=
  -(c3 ^ 2 / 2) * ((p : ℝ) - 1) + phi1Sph (c3 * Real.sqrt p) (sphGammaHat p c3) - c3 * u

/-- Definitional unfolding of `phi2Sph`. -/
theorem phi2Sph_def (p : ℕ) (u c3 : ℝ) :
    phi2Sph p u c3 =
      -(c3 ^ 2 / 2) * ((p : ℝ) - 1) + phi1Sph (c3 * Real.sqrt p) (sphGammaHat p c3) - c3 * u := by
  rfl

/-- Connection between `phi2Sph` and `sphGSObj`: `phi2Sph p u c3 = c3 * (sphGSObj p c3 - u)`
when `c3 ≠ 0`. -/
theorem phi2Sph_eq_mul_sphGSObj {p : ℕ} {u c3 : ℝ} (hc3 : c3 ≠ 0) :
    phi2Sph p u c3 = c3 * (sphGSObj p c3 - u) := by
  rw [phi2Sph_def, phi1Sph_def, sphGSObj_def]; field_simp [hc3]; ring

/-- Optimal outer tilt parameter `ĉ_3(p, u)` from `(eq:ldpeq11)`. -/
def c3HatSph (p : ℕ) (u : ℝ) : ℝ :=
  (((p : ℝ) - 2) * u + Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ))) /
    (2 * ((p : ℝ) - 1))

/-- Definitional unfolding of `c3HatSph`. -/
theorem c3HatSph_def (p : ℕ) (u : ℝ) :
    c3HatSph p u =
      (((p : ℝ) - 2) * u + Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ))) /
        (2 * ((p : ℝ) - 1)) := by
  rfl

/-- Strict positivity of `uStar p` for `2 ≤ p`. -/
theorem uStar_pos {p : ℕ} (hp : 2 ≤ p) : 0 < uStar p := by
  rw [uStar_def]; exact mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (real_sub_one_pos hp)
    (by positivity)))

/-- Exact square `uStar p ^ 2 = 4 * (p - 1) / p` for `2 ≤ p`. -/
theorem uStar_sq {p : ℕ} (hp : 2 ≤ p) : uStar p ^ 2 = 4 * ((p : ℝ) - 1) / (p : ℝ) := by
  rw [uStar_def, mul_pow, Real.sq_sqrt (div_nonneg (real_sub_one_pos hp).le (Nat.cast_nonneg p))]
  ring

/-- Exact threshold value at `p = 2`: `uStar 2 = Real.sqrt 2`. -/
theorem uStar_two : uStar 2 = Real.sqrt 2 := by
  have hsq : uStar 2 ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [uStar_sq (le_refl 2), Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [uStar_pos (le_refl 2), Real.sqrt_nonneg 2]

/-- For `3 ≤ p`, `uStar p < Real.sqrt p`. -/
theorem uStar_lt_sqrt {p : ℕ} (hp : 3 ≤ p) : uStar p < Real.sqrt p := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hsq : uStar p ^ 2 < (Real.sqrt p) ^ 2 := by
    rw [uStar_sq (by omega), Real.sq_sqrt hp_pos.le, div_lt_iff₀ hp_pos]; nlinarith
  nlinarith [uStar_pos (by omega : 2 ≤ p), Real.sqrt_nonneg p]

private lemma radicand_eq_sq_sub {p : ℕ} (hp : 2 ≤ p) (u : ℝ) :
    ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) = (p : ℝ) ^ 2 * (u ^ 2 - uStar p ^ 2) := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  rw [uStar_sq hp]; field_simp [hp_ne]

private lemma sqrt_radicand_eq {p : ℕ} (hp : 2 ≤ p) (u : ℝ) :
    Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ)) =
      (p : ℝ) * Real.sqrt (u ^ 2 - uStar p ^ 2) := by
  rw [radicand_eq_sq_sub hp u, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg p)]

/-- Nonnegativity of `c3HatSph p u` for `2 ≤ p` and `uStar p ≤ u`. -/
theorem c3HatSph_nonneg {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    0 ≤ c3HatSph p u := by
  rw [c3HatSph_def]; have hp2 : (2 : ℝ) ≤ p := mod_cast hp
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hu0.le) (Real.sqrt_nonneg _)) (by linarith)

/-- Strict positivity of `c3HatSph p u` when `2 ≤ p` and `uStar p < u`. -/
theorem c3HatSph_pos_of_lt {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p < u) :
    0 < c3HatSph p u := by
  rw [c3HatSph_def, sqrt_radicand_eq hp u]
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp; have hp0 : (0 : ℝ) < p := by positivity
  have hu0 : 0 < u := lt_trans (uStar_pos hp) hu
  exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hu0.le)
    (mul_pos hp0 (Real.sqrt_pos.mpr (by nlinarith [uStar_pos hp])))) (by linarith)

/-- Strict positivity of `c3HatSph p u` when `3 ≤ p` and `uStar p ≤ u`. -/
theorem c3HatSph_pos_of_three_le {p : ℕ} (hp : 3 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    0 < c3HatSph p u := by
  rw [c3HatSph_def]; have hp3 : (3 : ℝ) ≤ p := mod_cast hp
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos (by omega)) hu
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) hu0) (Real.sqrt_nonneg _))
    (by linarith)

/-- Quadratic critical equation for `c3HatSph p u` (`(eq:ldpeq10)`):
`c3^2 (1 - p) + u (p - 2) c3 + (u^2 - p) = 0`. -/
theorem c3HatSph_quad_eq {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    c3HatSph p u ^ 2 * (1 - (p : ℝ)) + u * ((p : ℝ) - 2) * c3HatSph p u +
      (u ^ 2 - (p : ℝ)) = 0 := by
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := (real_sub_one_pos hp).ne'
  have hrad_nn : 0 ≤ ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) := by
    rw [radicand_eq_sq_sub hp u]; exact mul_nonneg (sq_nonneg _) (by nlinarith [uStar_pos hp])
  let s := Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ))
  have hrad_sq : s ^ 2 = ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) := Real.sq_sqrt hrad_nn
  rw [c3HatSph_def, show Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ)) = s from rfl]
  field_simp [hp1_ne]; linear_combination (1 - (p : ℝ)) * hrad_sq

/-- Saddle-point equation `(eq:ldpeq9)`:
`2 * sphGammaHat p (c3HatSph p u) * √p = c3HatSph p u * (p - 1) + u`. -/
theorem two_mul_sphGammaHat_c3HatSph_mul_sqrt {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    2 * sphGammaHat p (c3HatSph p u) * Real.sqrt p = c3HatSph p u * ((p : ℝ) - 1) + u := by
  let c3 := c3HatSph p u; have hc3_nn : 0 ≤ c3 := c3HatSph_nonneg hp hu
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp
  have hrhs_pos : 0 < 2 * (c3 * ((p : ℝ) - 1) + u) - c3 * (p : ℝ) := by
    nlinarith [mul_nonneg hc3_nn (by linarith : (0 : ℝ) ≤ (p : ℝ) - 2)]
  have hsqrt_eq : Real.sqrt (c3 ^ 2 * (p : ℝ) ^ 2 + 4 * (p : ℝ)) =
      2 * (c3 * ((p : ℝ) - 1) + u) - c3 * (p : ℝ) := by
    rw [← Real.sqrt_sq hrhs_pos.le]; congr 1; linear_combination -4 * c3HatSph_quad_eq hp hu
  have hmul_sr : Real.sqrt (c3 ^ 2 * (p : ℝ) + 4) * Real.sqrt p =
      Real.sqrt (c3 ^ 2 * (p : ℝ) ^ 2 + 4 * (p : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [sphGammaHat_def, show 2 * ((c3 * Real.sqrt p + Real.sqrt (c3 ^ 2 * (p : ℝ) + 4)) / 4) *
      Real.sqrt p = (c3 * (Real.sqrt p * Real.sqrt p) +
      Real.sqrt (c3 ^ 2 * (p : ℝ) + 4) * Real.sqrt p) / 2 by ring,
    Real.mul_self_sqrt (Nat.cast_nonneg p), hmul_sr, hsqrt_eq]; ring

/-- Log-simplification identity `(eq:ldpeq12)` for `phi2Sph`:
`phi2Sph p u c3 = -(c3^2 / 2)(p - 1) + sphGammaHat p c3 * c3 * √p +
log(2 * sphGammaHat p c3) - c3 * u`. -/
theorem phi2Sph_eq_ldpeq12 (p : ℕ) (u c3 : ℝ) :
    phi2Sph p u c3 =
      -(c3 ^ 2 / 2) * ((p : ℝ) - 1) + sphGammaHat p c3 * c3 * Real.sqrt p +
        Real.log (2 * sphGammaHat p c3) - c3 * u := by
  have h2γ_ne : 2 * sphGammaHat p c3 ≠ 0 := by linarith [sphGammaHat_pos p c3]
  have h1 : 1 - c3 * Real.sqrt p / (2 * sphGammaHat p c3) = (2 * sphGammaHat p c3) ^ (-2 : ℤ) := by
    have h2 : 2 * sphGammaHat p c3 - c3 * Real.sqrt p = (2 * sphGammaHat p c3)⁻¹ :=
      eq_inv_of_mul_eq_one_right (two_mul_sphGammaHat_mul p c3)
    rw [← div_self h2γ_ne, ← sub_div, h2, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ h2γ_ne]
    norm_num
  rw [phi2Sph_def, phi1Sph_def, h1, Real.log_zpow]; ring

/-- Simplified saddle-point value `(eq:ldpeq13)`:
`phi2Sph p u (c3HatSph p u) = -(c3HatSph p u * u / 2) + log (2 * sphGammaHat p (c3HatSph p u))`. -/
theorem phi2Sph_c3HatSph_eq_ldpeq13 {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    phi2Sph p u (c3HatSph p u) =
      -(c3HatSph p u * u / 2) + Real.log (2 * sphGammaHat p (c3HatSph p u)) := by
  rw [phi2Sph_eq_ldpeq12]
  linear_combination c3HatSph p u / 2 * two_mul_sphGammaHat_c3HatSph_mul_sqrt hp hu

/-- Direct link `(eq:ldpeq13)` → `(eq:ldpeq15)` → `(eq:ldpeq17)`:
for `2 ≤ p` and `uStar p ≤ u`, `phi2Sph p u (c3HatSph p u) = phiSph p u`. -/
theorem phi2Sph_c3HatSph_eq_phiSph {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    phi2Sph p u (c3HatSph p u) = phiSph p u := by
  rw [phi2Sph_c3HatSph_eq_ldpeq13 hp hu, phiSph_def]
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega); have hp1 := real_sub_one_pos hp
  have hsrp_pos := Real.sqrt_pos.mpr hp0; have hsrp1_pos := Real.sqrt_pos.mpr hp1
  have hu0 : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  have hc3_expr : c3HatSph p u =
      (((p : ℝ) - 2) * u + (p : ℝ) * Real.sqrt (u ^ 2 - uStar p ^ 2)) / (2 * ((p : ℝ) - 1)) := by
    rw [c3HatSph_def, sqrt_radicand_eq hp u]
  have hterm1 : -(c3HatSph p u * u / 2) = -((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) * u ^ 2 -
      Real.sqrt (u ^ 2 - uStar p ^ 2) / uStar p ^ 2 * u := by
    rw [hc3_expr, uStar_sq hp]; field_simp [hp1.ne', hp0.ne']; ring
  have h2γ_eq : 2 * sphGammaHat p (c3HatSph p u) =
      Real.sqrt ((p : ℝ) - 1) * ((u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p) := by
    have h9 := two_mul_sphGammaHat_c3HatSph_mul_sqrt hp hu
    have hnum : c3HatSph p u * ((p : ℝ) - 1) + u =
        (p : ℝ) * (u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / 2 := by
      rw [hc3_expr]; field_simp [hp1.ne']; ring
    have huStar_eq : uStar p = 2 * Real.sqrt ((p : ℝ) - 1) / Real.sqrt p := by
      rw [uStar_def, Real.sqrt_div hp1.le]; ring
    rw [← h9] at hnum
    have h1 : 2 * sphGammaHat p (c3HatSph p u) =
        ((p : ℝ) * (u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / 2) / Real.sqrt p :=
      eq_div_of_mul_eq hsrp_pos.ne' hnum
    rw [h1, huStar_eq]; field_simp [hsrp_pos.ne', hsrp1_pos.ne']; rw [Real.sq_sqrt hp0.le]
  have hpos_arg : 0 < (u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p :=
    div_pos (add_pos_of_pos_of_nonneg hu0 (Real.sqrt_nonneg _)) (uStar_pos hp)
  rw [h2γ_eq, Real.log_mul hsrp1_pos.ne' hpos_arg.ne', Real.log_sqrt hp1.le, hterm1]; ring

/-- Equivalent `(eq:ldpeq13)` representation of `phiSph p u` for `2 ≤ p` and `uStar p ≤ u`. -/
theorem phiSph_eq_ldpeq13 {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    phiSph p u = -(c3HatSph p u * u / 2) + Real.log (2 * sphGammaHat p (c3HatSph p u)) :=
  (phi2Sph_c3HatSph_eq_phiSph hp hu).symm.trans (phi2Sph_c3HatSph_eq_ldpeq13 hp hu)

/-! ### Theorem 3: Spherical Large Deviation Upper Bound -/

private lemma unitSphere_coord_abs_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitSphere n) (i : Fin n) : |x i| ≤ 1 := by
  have hsq : x i ^ 2 ≤ 1 := (mem_unitSphere_iff_sum_sq.mp hx) ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + 1)], by nlinarith [sq_nonneg (x i - 1)]⟩

private lemma bddAbove_singleSpinForm_unitSphere {p n : ℕ} (A : (Fin p → Fin n) → ℝ) :
    BddAbove (Set.range fun x : ↥(unitSphere n) ↦
      singleSpinForm A (x : EuclideanSpace ℝ (Fin n))) := by
  refine ⟨∑ idx : Fin p → Fin n, |A idx|, ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [singleSpinForm_def]; refine Finset.sum_le_sum fun idx _ ↦ ?_
  have hprod : |∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun k _ ↦ unitSphere_coord_abs_le_one x.2 (idx k)
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hprod)

private lemma integrable_zeta_and_exp_unitSphere {p n : ℕ} (hn : 1 ≤ n) :
    Integrable (zeta p n (unitSphere n)) (stdGaussianOn (Fin p → Fin n)) ∧
      ∀ c : ℝ, Integrable (fun A ↦ Real.exp (c * zeta p n (unitSphere n) A))
        (stdGaussianOn (Fin p → Fin n)) := by
  let S := unitSphere n; have hS_ne : S.Nonempty := unitSphere_nonempty hn
  have : Nonempty ↥S := ⟨⟨hS_ne.some, hS_ne.some_mem⟩⟩
  let C : ↥S → (Fin p → Fin n) → ℝ := fun x idx ↦
    ∏ k : Fin p, (x : EuclideanSpace ℝ (Fin n)) (idx k)
  have hC_cont (idx : Fin p → Fin n) : Continuous fun x : ↥S ↦ C x idx :=
    continuous_finsetProd Finset.univ fun k _ ↦
      (EuclideanSpace.proj (idx k)).continuous.comp continuous_subtype_val
  have hC_bound (x : ↥S) (idx : Fin p → Fin n) : |C x idx| ≤ 1 := by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
      fun k _ ↦ unitSphere_coord_abs_le_one x.2 (idx k)
  have hzeta_fn : zeta p n S =
      fun A ↦ (Real.sqrt n)⁻¹ * ⨆ x : ↥S, ∑ idx : Fin p → Fin n, C x idx * A idx := by
    ext A; rw [zeta_def]; simp_rw [singleSpinForm_def]
    congr 2; ext x; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨by rw [hzeta_fn]; exact (integrable_iSup_linear_pi C hC_cont hC_bound).const_mul _,
    fun c ↦ ?_⟩
  rw [show (fun A ↦ Real.exp (c * zeta p n S A)) = fun A ↦ Real.exp ((c * (Real.sqrt n)⁻¹) *
      ⨆ x : ↥S, ∑ idx : Fin p → Fin n, C x idx * A idx) by ext A; rw [hzeta_fn, mul_assoc]]
  exact integrable_exp_mul_iSup_linear_pi C hC_cont hC_bound (c * (Real.sqrt n)⁻¹)

private lemma measureReal_gaussian_le_zeta_unitSphere {p n : ℕ} (hn : 1 ≤ n) {u t : ℝ}
    (hut : u ≤ t) :
    (gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).real (Set.Ioi t) ≤
      (stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A} := by
  let idx₀ : Fin p → Fin n := fun _ ↦ ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then (1 : ℝ) else 0)
  have he₀ : e₀ ∈ unitSphere n := by rw [mem_unitSphere_iff_sum_sq]; simp [e₀]
  have hsingle (A : (Fin p → Fin n) → ℝ) : singleSpinForm A e₀ = A idx₀ := by
    rw [singleSpinForm_def]
    refine (Finset.sum_eq_single idx₀ (fun idx _ hne ↦ ?_) (by simp)).trans (by simp [e₀, idx₀])
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by dsimp [e₀]; exact ite_eq_right hk), mul_zero]
  have hle_zeta (A : (Fin p → Fin n) → ℝ) :
      (Real.sqrt n)⁻¹ * A idx₀ ≤ zeta p n (unitSphere n) A := by
    rw [← hsingle A, zeta_def]
    exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_singleSpinForm_unitSphere A) ⟨e₀, he₀⟩)
      (inv_nonneg.mpr (Real.sqrt_nonneg n))
  have hmp := measurePreserving_eval (fun _ : Fin p → Fin n ↦ gaussianReal 0 1) idx₀
  have hlaw := gaussianReal_const_mul
    (⟨hmp.measurable.aemeasurable, by rw [stdGaussianOn_def]; exact hmp.map_eq⟩ :
      HasLaw (fun A : (Fin p → Fin n) → ℝ ↦ A idx₀) (gaussianReal 0 1)
        (stdGaussianOn (Fin p → Fin n))) (Real.sqrt n)⁻¹
  have hvar : (.mk (((Real.sqrt n)⁻¹) ^ 2) (sq_nonneg _) * 1) = (n : ℝ)⁻¹.toNNReal := by
    ext; simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.coe_toNNReal _ (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [mul_zero, hvar] at hlaw
  rw [show (gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).real (Set.Ioi t) =
      (stdGaussianOn (Fin p → Fin n)).real {A | (Real.sqrt n)⁻¹ * A idx₀ ∈ Set.Ioi t} by
    rw [← hlaw.map_eq, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]; rfl]
  exact measureReal_mono fun A hA ↦ (hut.trans (Set.mem_Ioi.mp hA).le).trans (hle_zeta A)

/-- Strict positivity of the finite-`n` spherical tail probability
`(stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A}` for `1 ≤ n`,
ensuring `Real.log` is evaluated strictly inside `(0, ∞)`. -/
theorem measureReal_zeta_unitSphere_pos {p n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    0 < (stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv_ne : ((n : ℝ)⁻¹).toNNReal ≠ 0 := by
    intro h0; exact (inv_pos.mpr hn_pos).ne' (by
      simpa [Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le)] using congrArg NNReal.toReal h0)
  have hpos : 0 < (gaussianReal 0 ((n : ℝ)⁻¹.toNNReal)).real (Set.Ioi u) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv_ne u]
    exact div_pos (TauCeti.Real.erfc_pos _) zero_lt_two
  exact hpos.trans_le (measureReal_gaussian_le_zeta_unitSphere hn le_rfl)

private lemma log_integral_exp_n_zeta_unitSphere_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (n : ℝ)⁻¹ * Real.log (∫ A, Real.exp (c3 * (n : ℝ) * zeta p n (unitSphere n) A)
        ∂stdGaussianOn (Fin p → Fin n)) ≤
      phi2Sph p 0 c3 := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hcor := log_integral_exp_n_zeta_le (p := p) hp hn (unitSphere_nonempty hn) Subset.rfl hc3
  simp_rw [iSup_unitSphere_inner_eq_norm hn,
    show ∀ (g : Fin n → ℝ), c3 * Real.sqrt n * Real.sqrt p * ‖WithLp.toLp 2 g‖ =
      (c3 * Real.sqrt p) * Real.sqrt n * ‖WithLp.toLp 2 g‖ from fun g ↦ by ring] at hcor
  have hnorm := log_integral_exp_mul_norm_le hn (mul_pos hc3 hsrp_pos) (sphGammaHat_gt_half p c3)
  rw [phi2Sph_def, mul_zero, sub_zero]; linarith [hcor, hnorm]

/-- Finite-`n` Chernoff + `Corollary 2` upper bound `(eq:ldpeq6)` for any `1 ≤ p`, `1 ≤ n`, and
`0 < c3`: `(n : ℝ)⁻¹ * log P(zeta p n (unitSphere n) A ≥ u) ≤ phi2Sph p u c3`. -/
theorem inv_n_log_measureReal_zeta_unitSphere_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (u : ℝ)
    {c3 : ℝ} (hc3 : 0 < c3) :
    (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A}) ≤
      phi2Sph p u c3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μ := stdGaussianOn (Fin p → Fin n)
  let f : ((Fin p → Fin n) → ℝ) → ℝ := fun A ↦ Real.exp (c3 * (n : ℝ) * zeta p n (unitSphere n) A)
  have hf_int : Integrable f μ := by
    simpa only [f, mul_assoc] using (integrable_zeta_and_exp_unitSphere hn).2 (c3 * (n : ℝ))
  have hset : {A | u ≤ zeta p n (unitSphere n) A} = {A | Real.exp (c3 * (n : ℝ) * u) ≤ f A} := by
    ext A; simp only [Set.mem_ofPred_eq, f, Real.exp_le_exp]
    exact (mul_le_mul_iff_right₀ (mul_pos hc3 hn_pos)).symm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun A ↦ (Real.exp_pos _).le) hf_int (Real.exp (c3 * (n : ℝ) * u))
  rw [← hset] at hmarkov
  have hP_pos := measureReal_zeta_unitSphere_pos (p := p) hn u
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hP_pos) hmarkov
  rw [Real.log_mul (Real.exp_pos _).ne' hP_pos.ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)
  rw [show (n : ℝ)⁻¹ * (c3 * (n : ℝ) * u + Real.log (μ.real _)) =
    c3 * u + (n : ℝ)⁻¹ * Real.log (μ.real _) by field_simp [hn_pos.ne']] at hmul
  have hphi := log_integral_exp_n_zeta_unitSphere_le (p := p) hp hn hc3
  rw [phi2Sph_def] at hphi ⊢; linarith

/-- Finite-`n` **Theorem 3** (`\label{thm:thm3}`, `eq:thm3eq1`): for all `2 ≤ p`, `1 ≤ n`, and
`uStar p ≤ u`, `n⁻¹ log P(zeta p n (unitSphere n) A ≥ u) ≤ phiSph p u`. -/
theorem theorem_3_finite {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) {u : ℝ} (hu : uStar p ≤ u) :
    (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A}) ≤
      phiSph p u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  by_cases h0 : p = 2 ∧ u = uStar 2
  · rcases h0 with ⟨rfl, rfl⟩
    have hphi0 : phiSph 2 (uStar 2) = 0 := by
      rw [phiSph_def, uStar_two]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hlog_le : Real.log ((stdGaussianOn (Fin 2 → Fin n)).real
        {A | uStar 2 ≤ zeta 2 n (unitSphere n) A}) ≤ 0 := by
      simpa only [Real.log_one] using Real.log_le_log
        (measureReal_zeta_unitSphere_pos (p := 2) hn (uStar 2))
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [hphi0]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le) hlog_le
  · have hc3_pos : 0 < c3HatSph p u := by
      rcases eq_or_lt_of_le hp with rfl | hp3
      · exact c3HatSph_pos_of_lt (by omega) (lt_of_le_of_ne hu fun h ↦ h0 ⟨rfl, h.symm⟩)
      · exact c3HatSph_pos_of_three_le hp3 hu
    exact (inv_n_log_measureReal_zeta_unitSphere_le (by omega) hn u hc3_pos).trans_eq
      (phi2Sph_c3HatSph_eq_phiSph hp hu)

private lemma isCoboundedUnder_inv_n_log_zeta_unitSphere (p : ℕ) (u : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A})) := by
  let B : ℝ := -((max u 0 + 1) ^ 2 / 2)
  refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨B, Filter.eventually_map.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 8] with n hn8
  have hn : 1 ≤ n := le_trans (by decide) hn8
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let v : ℝ≥0 := ((n : ℝ)⁻¹).toNNReal
  have hv_coe : (v : ℝ) = (n : ℝ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hn_pos.le)
  have hpdf_le : gaussianPDFReal 0 v (max u 0 + 1) ≤
      (stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A} := by
    simpa only [one_mul] using
      (TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
        (m := 0) (s := max u 0) (t := 1) v (le_max_right u 0)).trans
        (measureReal_gaussian_le_zeta_unitSphere hn (le_max_left u 0))
  have hsqrt_le : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 1 := by
    rw [Real.sqrt_le_one, hv_coe]
    have hn_real : (8 : ℝ) ≤ n := mod_cast hn8; have hpi4 : Real.pi < 4 := Real.pi_lt_four
    exact (by gcongr : 2 * Real.pi * (n : ℝ)⁻¹ ≤ 2 * 4 * 8⁻¹).trans_eq (by norm_num)
  have hexp_le : Real.exp (-((max u 0 + 1) ^ 2 / 2) * n) ≤
      gaussianPDFReal 0 v (max u 0 + 1) := by
    rw [gaussianPDFReal_def]; dsimp only
    rw [sub_zero, show -((max u 0 + 1) ^ 2 / 2) * n = -(max u 0 + 1) ^ 2 / (2 * (v : ℝ)) by
      rw [hv_coe]; field_simp [hn_pos.ne']]
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      ((one_le_inv₀ (Real.sqrt_pos.mpr (by rw [hv_coe]; positivity))).mpr hsqrt_le)
  have hdiv := mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos _) (hexp_le.trans hpdf_le))
    (inv_nonneg.mpr hn_pos.le)
  rwa [Real.log_exp, show (n : ℝ)⁻¹ * (-((max u 0 + 1) ^ 2 / 2) * n) = B by
    dsimp only [B]; field_simp [hn_pos.ne']] at hdiv

/-- Asymptotic **Theorem 3** (`\label{thm:thm3}`, `eq:thm3eq1`, `multpartsph.tex:1345`): for all
`2 ≤ p` and `uStar p ≤ u`,
`limsup_{n → ∞} n⁻¹ log P(zeta p n (unitSphere n) A ≥ u) ≤ phiSph p u`. -/
theorem theorem_3 {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A}))
      Filter.atTop ≤ phiSph p u := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_inv_n_log_zeta_unitSphere p u) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact theorem_3_finite hp hn hu

/-- Limit form of `Theorem 3`: whenever the large-deviation limit `L` exists, `L ≤ phiSph p u`. -/
theorem theorem_3_of_tendsto {p : ℕ} (hp : 2 ≤ p) {u L : ℝ} (hu : uStar p ≤ u)
    (ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        ((stdGaussianOn (Fin p → Fin n)).real {A | u ≤ zeta p n (unitSphere n) A}))
      Filter.atTop (𝓝 L)) :
    L ≤ phiSph p u := by
  refine le_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn; exact theorem_3_finite hp hn hu

/-! ### Spherical Ground State Energy Characterization (`eq:ldpeq18`–`eq:ldpeq19`, `Table 1`) -/

/-- Exact value of `phiSph 2` at `uStar 2 = √2`: `phiSph 2 (uStar 2) = 0`. -/
theorem phiSph_two_uStar : phiSph 2 (uStar 2) = 0 := by
  rw [phiSph_def, uStar_two]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Value of `phiSph p` at `uStar p` for `2 ≤ p`:
`phiSph p (uStar p) = 2⁻¹ * (log (p - 1) - 2 * ((p - 1) - 1) / ((p - 1) + 1))`. -/
theorem phiSph_uStar_eq {p : ℕ} (hp : 2 ≤ p) :
    phiSph p (uStar p) =
      2⁻¹ * (Real.log ((p : ℝ) - 1) - 2 * (((p : ℝ) - 1) - 1) / (((p : ℝ) - 1) + 1)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega); have hp1 := real_sub_one_pos hp
  rw [phiSph_def, uStar_sq hp]; norm_num [div_self (uStar_pos hp).ne']
  field_simp [hp1.ne', hp0.ne']; ring

private lemma pos_of_one_lt_of_deriv_pos {f : ℝ → ℝ} (hf1 : f 1 = 0)
    (hc : ContinuousOn f (Set.Ici 1))
    (hd : ∀ x : ℝ, 1 < x → ∃ d : ℝ, 0 < d ∧ HasDerivAt f d x) {x : ℝ} (hx : 1 < x) :
    0 < f x := by
  have hm : StrictMonoOn f (Set.Ici 1) := strictMonoOn_of_deriv_pos (convex_Ici 1) hc fun y hy ↦ by
    rw [interior_Ici] at hy; obtain ⟨d, _, hdy⟩ := hd y hy; rwa [hdy.deriv]
  exact hf1 ▸ hm Set.self_mem_Ici hx.le hx

/-- Positivity `0 < phiSph p (uStar p)` for `3 ≤ p`. -/
theorem phiSph_uStar_pos {p : ℕ} (hp : 3 ≤ p) : 0 < phiSph p (uStar p) := by
  let g : ℝ → ℝ := fun x ↦ Real.log x - 2 * (x - 1) / (x + 1)
  have hc : ContinuousOn g (Set.Ici 1) := fun x (hx : 1 ≤ x) ↦
    ((Real.continuousAt_log (by linarith)).sub ((continuousAt_const.mul
      (continuousAt_id.sub continuousAt_const)).div (continuousAt_id.add continuousAt_const)
      (by change x + 1 ≠ 0; linarith))).continuousWithinAt
  have hd (x : ℝ) (hx : 1 < x) : ∃ d : ℝ, 0 < d ∧ HasDerivAt g d x := by
    have hx0 : 0 < x := by linarith
    have hx1 : x + 1 ≠ 0 := by linarith
    refine ⟨(x - 1) ^ 2 / (x * (x + 1) ^ 2), div_pos (pow_pos (sub_pos.mpr hx) 2) (by positivity),
      ?_⟩
    have hq : HasDerivAt (fun t : ℝ ↦ 2 * (t - 1) / (t + 1)) (4 / (x + 1) ^ 2) x := by
      convert (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' x).add_const 1) hx1 using 1; ring
    convert ((hasDerivAt_id' x).log hx0.ne').sub hq using 1; field_simp [hx0.ne', hx1]; ring
  rw [phiSph_uStar_eq (by omega)]
  exact mul_pos (by norm_num) (pos_of_one_lt_of_deriv_pos (by simp [g]) hc hd
    (by linarith [real_sub_two_pos hp]))

/-- Value of `phiSph p` at `√p` for `3 ≤ p`:
`phiSph p (√p) = log (p - 1) - ((p - 1) - (p - 1)⁻¹) / 2`. -/
theorem phiSph_sqrt_p_eq {p : ℕ} (hp : 3 ≤ p) :
    phiSph p (Real.sqrt p) =
      Real.log ((p : ℝ) - 1) - (((p : ℝ) - 1) - ((p : ℝ) - 1)⁻¹) / 2 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 := real_sub_one_pos (by omega : 2 ≤ p); have hp2 := real_sub_two_pos hp
  have hsrp_pos := Real.sqrt_pos.mpr hp0; have hsrp1_pos := Real.sqrt_pos.mpr hp1
  have hrad : Real.sqrt (Real.sqrt p ^ 2 - uStar p ^ 2) = ((p : ℝ) - 2) / Real.sqrt p := by
    rw [Real.sq_sqrt hp0.le, uStar_sq (by omega), show (p : ℝ) - 4 * ((p : ℝ) - 1) / p =
        (((p : ℝ) - 2) ^ 2) / p by field_simp [hp0.ne']; ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp2.le]
  have harg : (Real.sqrt p + Real.sqrt (Real.sqrt p ^ 2 - uStar p ^ 2)) / uStar p =
      Real.sqrt ((p : ℝ) - 1) := by
    rw [hrad, show uStar p = 2 * Real.sqrt ((p : ℝ) - 1) / Real.sqrt p by
      rw [uStar_def, Real.sqrt_div hp1.le]; ring]
    field_simp [hsrp_pos.ne', hsrp1_pos.ne']; rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hp1.le]; ring
  rw [phiSph_def, harg, Real.log_sqrt hp1.le, hrad, Real.sq_sqrt hp0.le, uStar_sq (by omega)]
  field_simp [hp0.ne', hp1.ne']; ring

/-- Negativity `phiSph p (√p) < 0` for `3 ≤ p`. -/
theorem phiSph_sqrt_p_neg {p : ℕ} (hp : 3 ≤ p) : phiSph p (Real.sqrt p) < 0 := by
  let h : ℝ → ℝ := fun x ↦ (x - x⁻¹) / 2 - Real.log x
  have hc : ContinuousOn h (Set.Ici 1) := fun x (hx : 1 ≤ x) ↦
    (((continuousAt_id.sub (continuousAt_inv₀ (by linarith))).div_const 2).sub
      (Real.continuousAt_log (by linarith))).continuousWithinAt
  have hd (x : ℝ) (hx : 1 < x) : ∃ d : ℝ, 0 < d ∧ HasDerivAt h d x := by
    have hx0 : 0 < x := by linarith
    refine ⟨(x - 1) ^ 2 / (2 * x ^ 2), div_pos (pow_pos (sub_pos.mpr hx) 2) (by positivity), ?_⟩
    convert ((((hasDerivAt_id' x).sub ((hasDerivAt_id' x).inv hx0.ne')).div_const 2).sub
      ((hasDerivAt_id' x).log hx0.ne')) using 1; field_simp [hx0.ne']; ring
  have hpos := pos_of_one_lt_of_deriv_pos (by simp [h]) hc hd (x := (p : ℝ) - 1)
    (by linarith [real_sub_two_pos hp])
  rw [phiSph_sqrt_p_eq hp]; dsimp only [h] at hpos; linarith

private lemma continuousOn_phiSph_Ici {p : ℕ} (hp : 2 ≤ p) :
    ContinuousOn (phiSph p) (Set.Ici (uStar p)) := by
  rw [show phiSph p = fun u ↦ 2⁻¹ * Real.log ((p : ℝ) - 1) -
      ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) * u ^ 2 -
      Real.sqrt (u ^ 2 - uStar p ^ 2) / uStar p ^ 2 * u +
      Real.log ((u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p) from funext (phiSph_def p)]
  intro u hu; have hu_pos : 0 < u := lt_of_lt_of_le (uStar_pos hp) hu
  have hr : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - uStar p ^ 2)) u := by fun_prop
  have hl := ContinuousAt.log ((continuousAt_id.add hr).div_const (uStar p))
    (div_pos (add_pos_of_pos_of_nonneg hu_pos (Real.sqrt_nonneg _)) (uStar_pos hp)).ne'
  exact (((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).sub
    ((hr.div_const _).mul continuousAt_id)).add hl).continuousWithinAt

private lemma hasDerivAt_phiSph {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p < u) :
    HasDerivAt (phiSph p) (-c3HatSph p u) u := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp1 := real_sub_one_pos hp; have huStar_pos := uStar_pos hp
  have hu_pos : 0 < u := lt_trans huStar_pos hu
  have hsub_pos : 0 < u ^ 2 - uStar p ^ 2 := by nlinarith
  let r : ℝ := Real.sqrt (u ^ 2 - uStar p ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsub_pos
  have hr_sq : r ^ 2 = u ^ 2 - uStar p ^ 2 := Real.sq_sqrt hsub_pos.le
  have hquad : HasDerivAt (fun x : ℝ ↦ ((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)) * x ^ 2)
      (((p : ℝ) - 2) / (2 * ((p : ℝ) - 1)) * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (((p : ℝ) - 2) / (4 * ((p : ℝ) - 1)))) using 1
    field_simp [hp1.ne']; ring
  have hrad : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - uStar p ^ 2)) (u / r) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x ^ 2 - uStar p ^ 2) (2 * u) u := by
      convert (hasDerivAt_pow 2 u).sub_const (uStar p ^ 2) using 1; ring
    convert hsub.sqrt hsub_pos.ne' using 1; dsimp only [r]; field_simp [hr_pos.ne']
  have hmix : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 - uStar p ^ 2) / uStar p ^ 2 * x)
      ((u / r * u + r) / uStar p ^ 2) u := by
    convert (hrad.div_const (uStar p ^ 2)).mul (hasDerivAt_id' u) using 1; dsimp only [r]; ring
  have hlog : HasDerivAt
      (fun x : ℝ ↦ Real.log ((x + Real.sqrt (x ^ 2 - uStar p ^ 2)) / uStar p)) (1 / r) u := by
    have harg : HasDerivAt (fun x : ℝ ↦ (x + Real.sqrt (x ^ 2 - uStar p ^ 2)) / uStar p)
        ((1 + u / r) / uStar p) u := by
      convert ((hasDerivAt_id' u).add hrad).div_const (uStar p) using 1
    convert harg.log (by positivity : (u + Real.sqrt (u ^ 2 - uStar p ^ 2)) / uStar p ≠ 0) using 1
    dsimp only [r]; field_simp [huStar_pos.ne', hr_pos.ne', (by positivity : u + r ≠ 0)]; ring
  have hmix_log :
      -((u / r * u + r) / uStar p ^ 2) + 1 / r = -(p : ℝ) * r / (2 * ((p : ℝ) - 1)) := by
    rw [show -((u / r * u + r) / uStar p ^ 2) + 1 / r =
        (-(u ^ 2 + r ^ 2) + uStar p ^ 2) / (r * uStar p ^ 2) by
      field_simp [huStar_pos.ne', hr_pos.ne'],
      show -(u ^ 2 + r ^ 2) + uStar p ^ 2 = -2 * r ^ 2 by linarith [hr_sq], uStar_sq hp]
    field_simp [hp0.ne', hp1.ne', hr_pos.ne']; ring
  convert (((hasDerivAt_const u (2⁻¹ * Real.log ((p : ℝ) - 1))).sub hquad).sub hmix).add hlog
    using 1
  · ext x; rw [phiSph_def]; rfl
  · rw [c3HatSph_def, sqrt_radicand_eq hp u]; linear_combination -hmix_log

/-- Strict anti-monotonicity of `phiSph p` on `[uStar p, ∞)` for all `2 ≤ p`. -/
theorem strictAntiOn_phiSph {p : ℕ} (hp : 2 ≤ p) :
    StrictAntiOn (phiSph p) (Set.Ici (uStar p)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (uStar p)) (continuousOn_phiSph_Ici hp) fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_phiSph hp hu).deriv]
  exact neg_lt_zero.mpr (c3HatSph_pos_of_lt hp hu)

/-- Exact threshold for `p = 2`: `uGSSph 2 = √2` (matching `Table 1`: `√2 * uGSSph 2 = 2`). -/
theorem uGSSph_two : uGSSph 2 = Real.sqrt 2 := by
  have hmem : uStar 2 ∈ {u : ℝ | uStar 2 ≤ u ∧ phiSph 2 u ≤ 0} := ⟨le_rfl, phiSph_two_uStar.le⟩
  refine (le_antisymm (by rw [uGSSph_def]; exact csInf_le ⟨uStar 2, fun _ hx ↦ hx.1⟩ hmem)
    (by rw [uGSSph_def]; exact le_csInf ⟨uStar 2, hmem⟩ fun _ hx ↦ hx.1)).trans uStar_two

private lemma uGSSph_mem_Ioo_and_zero {p : ℕ} (hp : 3 ≤ p) :
    uGSSph p ∈ Set.Ioo (uStar p) (Real.sqrt p) ∧ phiSph p (uGSSph p) = 0 := by
  have hpos := phiSph_uStar_pos hp; have hneg := phiSph_sqrt_p_neg hp
  obtain ⟨u₀, hu₀_Icc, hu₀_eq⟩ := intermediate_value_Icc' (uStar_lt_sqrt hp).le
    ((continuousOn_phiSph_Ici (by omega)).mono Set.Icc_subset_Ici_self) ⟨hneg.le, hpos.le⟩
  have hu₀_Ioo : u₀ ∈ Set.Ioo (uStar p) (Real.sqrt p) :=
    ⟨lt_of_le_of_ne hu₀_Icc.1 fun h ↦ by rw [h, hu₀_eq] at hpos; linarith,
     lt_of_le_of_ne hu₀_Icc.2 fun h ↦ by rw [← h, hu₀_eq] at hneg; linarith⟩
  have hanti := strictAntiOn_phiSph (p := p) (by omega)
  have huGS : uGSSph p = u₀ := by
    rw [uGSSph_def]; refine le_antisymm (csInf_le ⟨uStar p, fun _ hx ↦ hx.1⟩ ⟨hu₀_Icc.1, hu₀_eq.le⟩)
      (le_csInf ⟨u₀, hu₀_Icc.1, hu₀_eq.le⟩ fun u hu ↦ by
        by_contra hlt_u; have := hanti hu.1 hu₀_Icc.1 (not_le.mp hlt_u); linarith [hu.2, hu₀_eq])
  exact ⟨huGS ▸ hu₀_Ioo, huGS ▸ hu₀_eq⟩

/-- Localization `uGSSph p ∈ Set.Ioo (uStar p) (Real.sqrt p)` for `3 ≤ p`. -/
theorem uGSSph_mem_Ioo {p : ℕ} (hp : 3 ≤ p) :
    uGSSph p ∈ Set.Ioo (uStar p) (Real.sqrt p) := (uGSSph_mem_Ioo_and_zero hp).1

/-- `uStar p ≤ uGSSph p` for all `2 ≤ p`. -/
theorem uStar_le_uGSSph {p : ℕ} (hp : 2 ≤ p) : uStar p ≤ uGSSph p := by
  rcases eq_or_lt_of_le hp with rfl | hp3
  · rw [uGSSph_two, uStar_two]
  · exact (uGSSph_mem_Ioo hp3).1.le

/-- Zero-crossing identity `phiSph p (uGSSph p) = 0` for all `2 ≤ p`. -/
theorem phiSph_uGSSph_eq_zero {p : ℕ} (hp : 2 ≤ p) : phiSph p (uGSSph p) = 0 := by
  rcases eq_or_lt_of_le hp with rfl | hp3
  · rw [uGSSph_two, ← uStar_two]; exact phiSph_two_uStar
  · exact (uGSSph_mem_Ioo_and_zero hp3).2

/-- Uniqueness of the root `phiSph p u = 0 ↔ u = uGSSph p` on `[uStar p, ∞)` for `2 ≤ p`. -/
theorem phiSph_eq_zero_iff_eq_uGSSph {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    phiSph p u = 0 ↔ u = uGSSph p := by
  refine ⟨fun hphi ↦ ?_, fun h ↦ h ▸ phiSph_uGSSph_eq_zero hp⟩
  rw [← phiSph_uGSSph_eq_zero hp] at hphi
  exact (strictAntiOn_phiSph hp).injOn hu (uStar_le_uGSSph hp) hphi

/-- Sign characterization `phiSph p u ≤ 0 ↔ uGSSph p ≤ u` on `[uStar p, ∞)` for `2 ≤ p`. -/
theorem phiSph_le_zero_iff_uGSSph_le {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu : uStar p ≤ u) :
    phiSph p u ≤ 0 ↔ uGSSph p ≤ u := by
  have hanti := strictAntiOn_phiSph hp; have huGS := uStar_le_uGSSph hp
  have h0 := phiSph_uGSSph_eq_zero hp
  refine ⟨fun hle ↦ by by_contra hlt; have := hanti hu huGS (not_le.mp hlt); linarith, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h0.le
  · exact (hanti huGS hu hlt).le.trans h0.le

private lemma hasDerivAt_phi2Sph {p : ℕ} (hp : 1 ≤ p) (u c3 : ℝ) :
    HasDerivAt (phi2Sph p u) (-c3 * ((p : ℝ) - 1) + 2 * sphGammaHat p c3 * Real.sqrt p - u) c3 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let R : ℝ → ℝ := fun c ↦ Real.sqrt (c ^ 2 * (p : ℝ) + 4)
  have hR_pos : 0 < R c3 := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R c3 ^ 2 = c3 ^ 2 * (p : ℝ) + 4 := Real.sq_sqrt (by positivity)
  have hR : HasDerivAt R (c3 * (p : ℝ) / R c3) c3 := by
    convert (((hasDerivAt_pow 2 c3).mul_const (p : ℝ)).add_const 4).sqrt (by positivity) using 1
    dsimp only [R]; field_simp [hR_pos.ne']; ring
  have hG : HasDerivAt (fun c : ℝ ↦ 2 * sphGammaHat p c)
      ((Real.sqrt p + c3 * (p : ℝ) / R c3) / 2) c3 := by
    convert (((hasDerivAt_id' c3).mul_const (Real.sqrt p)).add hR).div_const 2 using 1
    · ext c; dsimp; rw [sphGammaHat_def]; ring
    · ring
  have hprod : HasDerivAt (fun c : ℝ ↦ sphGammaHat p c * c * Real.sqrt p)
      ((2 * c3 * (p : ℝ) + Real.sqrt p * R c3 + c3 * Real.sqrt p * (c3 * (p : ℝ) / R c3)) / 4)
      c3 := by
    have h2 : HasDerivAt (fun c : ℝ ↦ c * Real.sqrt p * R c)
        (Real.sqrt p * R c3 + c3 * Real.sqrt p * (c3 * (p : ℝ) / R c3)) c3 := by
      convert ((hasDerivAt_id' c3).mul_const (Real.sqrt p)).mul hR using 1; ring
    convert (((hasDerivAt_pow 2 c3).mul_const (p : ℝ)).add h2).div_const 4 using 1
    · ext c; dsimp; rw [sphGammaHat_def]
      rw [show (c * Real.sqrt p + R c) / 4 * c * Real.sqrt p =
        (c ^ 2 * (Real.sqrt p * Real.sqrt p) + c * Real.sqrt p * R c) / 4 by ring,
        Real.mul_self_sqrt hp0.le]
    · ring
  have hlog : HasDerivAt (fun c : ℝ ↦ Real.log (2 * sphGammaHat p c)) (Real.sqrt p / R c3) c3 := by
    have h2γ_ne : 2 * sphGammaHat p c3 ≠ 0 := by linarith [sphGammaHat_pos p c3]
    have h2γ_eq : 2 * sphGammaHat p c3 = (c3 * Real.sqrt p + R c3) / 2 := by
      rw [sphGammaHat_def]; ring
    have hnum_eq : (Real.sqrt p + c3 * (p : ℝ) / R c3) / 2 =
        Real.sqrt p / R c3 * ((c3 * Real.sqrt p + R c3) / 2) := by
      field_simp [hR_pos.ne']; linear_combination -(c3 * Real.mul_self_sqrt hp0.le)
    convert hG.log h2γ_ne using 1; rw [hnum_eq, ← h2γ_eq, mul_div_cancel_right₀ _ h2γ_ne]
  have hq : HasDerivAt (fun c : ℝ ↦ -(c ^ 2 / 2) * ((p : ℝ) - 1)) (-c3 * ((p : ℝ) - 1)) c3 := by
    convert (((hasDerivAt_pow 2 c3).div_const 2).neg).mul_const ((p : ℝ) - 1) using 1; ring
  have hid : (2 * c3 * (p : ℝ) + Real.sqrt p * R c3 + c3 * Real.sqrt p * (c3 * (p : ℝ) / R c3)) /
      4 + Real.sqrt p / R c3 = 2 * sphGammaHat p c3 * Real.sqrt p := by
    rw [sphGammaHat_def]; field_simp [hR_pos.ne']
    linear_combination -Real.sqrt p * hR_sq - 2 * c3 * R c3 * Real.mul_self_sqrt hp0.le
  convert (hq.add (hprod.add hlog)).sub ((hasDerivAt_id' c3).mul_const u) using 1
  · ext c; dsimp; rw [phi2Sph_eq_ldpeq12]; ring
  · rw [← hid]; ring

private lemma phi2Sph_deriv_factor {p : ℕ} (hp : 2 ≤ p) {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) :
    let D := -c * ((p : ℝ) - 1) + 2 * sphGammaHat p c * Real.sqrt p - u
    let A := Real.sqrt (c ^ 2 * (p : ℝ) ^ 2 + 4 * (p : ℝ))
    let B := c * ((p : ℝ) - 2) + 2 * u
    0 < A + B ∧ (A + B) * (2 * D) = 4 * (c ^ 2 * ((p : ℝ) - 1) - u * ((p : ℝ) - 2) * c -
      (u ^ 2 - (p : ℝ))) := by
  intro D A B
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega); have hp2 : (2 : ℝ) ≤ p := mod_cast hp
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have h2D : 2 * D = A - B := by
    have hmul_sr : Real.sqrt (c ^ 2 * (p : ℝ) + 4) * Real.sqrt p = A := by
      dsimp only [A]; rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    dsimp only [D, B]; rw [sphGammaHat_def, show 2 * (-c * ((p : ℝ) - 1) +
        2 * ((c * Real.sqrt p + Real.sqrt (c ^ 2 * (p : ℝ) + 4)) / 4) * Real.sqrt p - u) =
        -2 * c * ((p : ℝ) - 1) + c * (Real.sqrt p * Real.sqrt p) +
        Real.sqrt (c ^ 2 * (p : ℝ) + 4) * Real.sqrt p - 2 * u by ring,
      Real.mul_self_sqrt hp0.le, hmul_sr]; ring
  refine ⟨by linarith, ?_⟩
  rw [h2D]; linear_combination Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 * (p : ℝ) ^ 2 + 4 * (p : ℝ))

private lemma continuous_phi2Sph (p : ℕ) (u : ℝ) : Continuous (phi2Sph p u) := by
  rw [show phi2Sph p u = fun c ↦ -(c ^ 2 / 2) * ((p : ℝ) - 1) +
      sphGammaHat p c * c * Real.sqrt p + Real.log (2 * sphGammaHat p c) - c * u from
    funext (phi2Sph_eq_ldpeq12 p u)]
  have hγ : Continuous (sphGammaHat p) := by
    rw [show sphGammaHat p = fun c ↦ (c * Real.sqrt p + Real.sqrt (c ^ 2 * p + 4)) / 4 from
      funext (sphGammaHat_def p)]; fun_prop
  exact (((((continuous_pow 2).div_const 2).neg.mul continuous_const).add
    ((hγ.mul continuous_id).mul continuous_const)).add
    ((continuous_const.mul hγ).log fun c ↦ mul_ne_zero two_ne_zero (sphGammaHat_pos p c).ne')).sub
    (continuous_id.mul continuous_const)

private lemma phi2Sph_zero (p : ℕ) (u : ℝ) : phi2Sph p u 0 = 0 := by
  rw [phi2Sph_eq_ldpeq12, sphGammaHat_def]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num [h4]

private lemma phi2Sph_uGSSph_nonneg {p : ℕ} (hp : 2 ≤ p) {c3 : ℝ} (hc3 : 0 < c3) :
    0 ≤ phi2Sph p (uGSSph p) c3 := by
  let u := uGSSph p; have hcont := continuous_phi2Sph p u; have h0 := phi2Sph_zero p u
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have hu : u = Real.sqrt 2 := uGSSph_two
    have hu_pos : 0 < u := hu ▸ Real.sqrt_pos.mpr zero_lt_two
    have hu_sq : u ^ 2 = 2 := by rw [hu, Real.sq_sqrt zero_le_two]
    have hmono : StrictMonoOn (phi2Sph 2 u) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun c hc ↦ ?_
      rw [interior_Ici] at hc; rw [(hasDerivAt_phi2Sph (by omega) u c).deriv]
      obtain ⟨hAB_pos, hfac⟩ := phi2Sph_deriv_factor (by omega) hu_pos (le_of_lt hc)
      have hpos : 0 < 4 * (c ^ 2 * (((2 : ℕ) : ℝ) - 1) -
          u * (((2 : ℕ) : ℝ) - 2) * c - (u ^ 2 - (2 : ℕ))) := by
        rw [show c ^ 2 * (((2 : ℕ) : ℝ) - 1) - u * (((2 : ℕ) : ℝ) - 2) * c -
            (u ^ 2 - (2 : ℕ)) = c ^ 2 by rw [hu_sq]; push_cast; ring]
        exact mul_pos (by norm_num) (sq_pos_of_pos hc)
      linarith [pos_of_mul_pos_right (hfac.symm ▸ hpos) hAB_pos.le]
    exact h0 ▸ hmono.monotoneOn Set.self_mem_Ici hc3.le hc3.le
  · have hu_Ioo := uGSSph_mem_Ioo hp3; have hu_pos : 0 < u := lt_trans (uStar_pos hp) hu_Ioo.1
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp1 := real_sub_one_pos hp; have hp2 := real_sub_two_pos hp3
    have hrad_pos : 0 < ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) := by
      rw [radicand_eq_sq_sub hp u]
      exact mul_pos (sq_pos_of_pos hp0) (by nlinarith [hu_Ioo.1, uStar_pos hp])
    let s := Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
    have hs_sq : s ^ 2 = ((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ) := Real.sq_sqrt hrad_pos.le
    let r₁ : ℝ := (((p : ℝ) - 2) * u - s) / (2 * ((p : ℝ) - 1)); let r₂ : ℝ := c3HatSph p u
    have hr₁_pos : 0 < r₁ := by
      have hlt_p : u ^ 2 < (p : ℝ) := by
        simpa only [Real.sq_sqrt hp0.le] using
          sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hp0]) hu_Ioo.2
      have hdiff : (((p : ℝ) - 2) * u) ^ 2 - s ^ 2 = 4 * ((p : ℝ) - 1) * ((p : ℝ) - u ^ 2) := by
        rw [hs_sq]; ring
      have hsq_lt : s ^ 2 < (((p : ℝ) - 2) * u) ^ 2 := by
        nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hp1) (sub_pos.mpr hlt_p)]
      exact div_pos (sub_pos.mpr (by nlinarith [hs_pos.le, mul_pos hp2 hu_pos])) (by positivity)
    have hr₁_lt_r₂ : r₁ < r₂ := by
      dsimp only [r₁, r₂]; rw [c3HatSph_def]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hr₂_zero : phi2Sph p u r₂ = 0 := by
      dsimp only [r₂]; rw [phi2Sph_c3HatSph_eq_phiSph hp hu_Ioo.1.le, phiSph_uGSSph_eq_zero hp]
    have hD_sgn (c : ℝ) (hc : 0 ≤ c) : ∃ P : ℝ, 0 < P ∧
        P * (2 * deriv (phi2Sph p u) c) = 4 * ((p : ℝ) - 1) * (c - r₁) * (c - r₂) := by
      obtain ⟨hAB_pos, hfac⟩ := phi2Sph_deriv_factor hp hu_pos hc; refine ⟨_, hAB_pos, ?_⟩
      rw [(hasDerivAt_phi2Sph (by omega) u c).deriv, hfac, show c ^ 2 * ((p : ℝ) - 1) -
        u * ((p : ℝ) - 2) * c - (u ^ 2 - (p : ℝ)) = ((p : ℝ) - 1) * (c - r₁) * (c - r₂) by
        dsimp only [r₁, r₂]; rw [c3HatSph_def]
        rw [show Real.sqrt (((p : ℝ) * u) ^ 2 - 4 * ((p : ℝ) - 1) * (p : ℝ)) = s from rfl]
        field_simp [hp1.ne']; linear_combination hs_sq]; ring
    have hmono_of {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
        (hpos : ∀ c ∈ Set.Ioo a b, 0 < (c - r₁) * (c - r₂)) : phi2Sph p u a ≤ phi2Sph p u b :=
      (strictMonoOn_of_deriv_pos (convex_Icc a b) hcont.continuousOn fun c hc ↦ by
        rw [interior_Icc] at hc; obtain ⟨P, hP, hfac⟩ := hD_sgn c (ha.trans hc.1.le)
        have h1 : 0 < P * (2 * deriv (phi2Sph p u) c) := by
          rw [hfac, mul_assoc]; exact mul_pos (by positivity) (hpos c hc)
        linarith [pos_of_mul_pos_right h1 hP.le]).monotoneOn
        (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    rcases le_total c3 r₁ with hc1 | hc1
    · exact h0 ▸ hmono_of le_rfl hc3.le fun c hc ↦ mul_pos_of_neg_of_neg
        (sub_neg.mpr (lt_of_lt_of_le hc.2 hc1))
        (sub_neg.mpr (lt_trans (lt_of_lt_of_le hc.2 hc1) hr₁_lt_r₂))
    · rcases le_total c3 r₂ with hc2 | hc2
      · have hanti : StrictAntiOn (phi2Sph p u) (Set.Icc r₁ r₂) :=
          strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) hcont.continuousOn fun c hc ↦ by
            rw [interior_Icc] at hc; obtain ⟨P, hP, hfac⟩ := hD_sgn c (hr₁_pos.le.trans hc.1.le)
            have h1 : P * (2 * deriv (phi2Sph p u) c) < 0 := hfac ▸
              mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr hc.1)) (sub_neg.mpr hc.2)
            linarith [neg_of_mul_neg_right h1 hP.le]
        exact hr₂_zero ▸ hanti.antitoneOn ⟨hc1, hc2⟩ (Set.right_mem_Icc.mpr hr₁_lt_r₂.le) hc2
      · exact hr₂_zero ▸ hmono_of (hr₁_pos.le.trans hr₁_lt_r₂.le) hc2 fun c hc ↦
          mul_pos (sub_pos.mpr (lt_trans hr₁_lt_r₂ hc.1)) (sub_pos.mpr hc.1)

/-- Variational equivalence (`(eq:ldpeq18)` ↔ `(eq:ldpeq18a)`) for all `2 ≤ p`:
`uGSSph p = sInf (sphGSObj p '' Set.Ioi 0)`. -/
theorem uGSSph_eq_sInf_sphGSObj {p : ℕ} (hp : 2 ≤ p) :
    uGSSph p = sInf (sphGSObj p '' Set.Ioi 0) := by
  have hge_all : ∀ c3 ∈ Set.Ioi (0 : ℝ), uGSSph p ≤ sphGSObj p c3 := fun c3 hc3 ↦ by
    have hnn := phi2Sph_uGSSph_nonneg hp (show 0 < c3 from hc3)
    rw [phi2Sph_eq_mul_sphGSObj (ne_of_gt hc3)] at hnn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn hc3)
  have hge : uGSSph p ≤ sInf (sphGSObj p '' Set.Ioi 0) :=
    le_csInf ⟨sphGSObj p 1, 1, one_pos, rfl⟩ (by rintro _ ⟨c3, hc3, rfl⟩; exact hge_all c3 hc3)
  have hbdd : BddBelow (sphGSObj p '' Set.Ioi 0) :=
    ⟨uGSSph p, by rintro _ ⟨c3, hc3, rfl⟩; exact hge_all c3 hc3⟩
  rcases eq_or_lt_of_le hp with rfl | hp3
  · have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hd : HasDerivAt (phi2Sph 2 0) (uGSSph 2) 0 := by
      convert hasDerivAt_phi2Sph (p := 2) (by omega) 0 0 using 1
      rw [uGSSph_two, sphGammaHat_def]; norm_num [h4]
    have htend : Tendsto (sphGSObj 2) (𝓝[>] 0) (𝓝 (uGSSph 2)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) ↦ ne_of_gt hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc
      rw [slope_def_field, sub_zero, phi2Sph_zero, sub_zero,
        phi2Sph_eq_mul_sphGSObj (ne_of_gt hc), sub_zero, mul_div_cancel_left₀ _ (ne_of_gt hc)]
    exact le_antisymm hge (ge_of_tendsto htend (by
      filter_upwards [self_mem_nhdsWithin] with c hc; exact csInf_le hbdd ⟨c, hc, rfl⟩))
  · let c3 := c3HatSph p (uGSSph p)
    have hc3_pos : 0 < c3 := c3HatSph_pos_of_three_le hp3 (uStar_le_uGSSph hp)
    have hphi0 : phi2Sph p (uGSSph p) c3 = 0 :=
      (phi2Sph_c3HatSph_eq_phiSph hp (uStar_le_uGSSph hp)).trans (phiSph_uGSSph_eq_zero hp)
    rw [phi2Sph_eq_mul_sphGSObj hc3_pos.ne'] at hphi0
    exact le_antisymm hge ((sub_eq_zero.mp ((mul_eq_zero.mp hphi0).resolve_left hc3_pos.ne')) ▸
      csInf_le hbdd ⟨c3, hc3_pos, rfl⟩)

/-- Single-partite spherical GSE upper bound (`(eq:ldpeq18)`–`(eq:ldpeq18a)`):
for all `2 ≤ p` and `1 ≤ n`, `E[zeta p n (unitSphere n) A] ≤ uGSSph p`. -/
theorem expectation_zeta_unitSphere_le_uGSSph {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∫ A, zeta p n (unitSphere n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSph p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [uGSSph_eq_sInf_sphGSObj hp]; refine le_csInf ⟨sphGSObj p 1, 1, one_pos, rfl⟩ ?_
  rintro _ ⟨c3, hc3, rfl⟩
  have hexp_int : Integrable (fun A ↦ Real.exp (c3 * (n : ℝ) * zeta p n (unitSphere n) A))
      (stdGaussianOn (Fin p → Fin n)) := by
    simpa only [mul_assoc] using (integrable_zeta_and_exp_unitSphere hn).2 (c3 * (n : ℝ))
  have hjensen := integral_le_inv_mul_log_integral_exp
    (integrable_zeta_and_exp_unitSphere hn).1 (mul_pos hc3 hn_pos) hexp_int
  have hmul_c3 := mul_le_mul_of_nonneg_left
    (log_integral_exp_n_zeta_unitSphere_le (p := p) (by omega) hn hc3) (inv_nonneg.mpr hc3.le)
  rw [phi2Sph_eq_mul_sphGSObj hc3.ne', sub_zero, inv_mul_cancel_left₀ hc3.ne'] at hmul_c3
  rw [mul_inv, mul_assoc] at hjensen; exact hjensen.trans hmul_c3

/-- Multipartite spherical GSE upper bound (`(eq:ldpeq19)`): for `2 ≤ p` and `1 ≤ n`,
`(√n)⁻¹ E[varphi p n (fun _ ↦ unitSphere n) A] ≤ √p * uGSSph p`. -/
theorem expectation_varphi_unitSphere_le_sqrt_mul_uGSSph {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (Real.sqrt n)⁻¹ *
        ∫ A, varphi p n (fun _ ↦ unitSphere n) A ∂stdGaussianOn (Fin p → Fin n) ≤
      Real.sqrt p * uGSSph p := by
  have hsrp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hle_uGSSph : (Real.sqrt p)⁻¹ * ((Real.sqrt n)⁻¹ *
      ∫ A, varphi p n (fun _ ↦ unitSphere n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSph p := by
    rw [uGSSph_eq_sInf_sphGSObj hp]; refine le_csInf ⟨sphGSObj p 1, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨c3, hc3, rfl⟩; have hc3_pos : 0 < c3 := hc3
    have hsand := expectation_varphi_le_xiU0 (p := p) (by omega) (unitSphere_nonempty hn) Subset.rfl
      (mul_pos hc3_pos hsrn_pos)
    have hnorm := log_integral_exp_mul_norm_le hn (mul_pos hc3_pos hsrp_pos)
      (sphGammaHat_gt_half p c3)
    have hxi_le : (Real.sqrt p)⁻¹ * xiU0 p n (unitSphere n) (c3 * Real.sqrt n) ≤ sphGSObj p c3 := by
      rw [xiU0_def]; simp_rw [iSup_unitSphere_inner_eq_norm hn,
        show ∀ (g : Fin n → ℝ), c3 * Real.sqrt n * Real.sqrt p * ‖WithLp.toLp 2 g‖ =
          (c3 * Real.sqrt p) * Real.sqrt n * ‖WithLp.toLp 2 g‖ from fun g ↦ by ring]
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (-(c3 ^ 2 / 2) * ((p : ℝ) - 1))) hnorm) (inv_nonneg.mpr hc3_pos.le)
      rw [show -(c3 ^ 2 / 2) * ((p : ℝ) - 1) + phi1Sph (c3 * Real.sqrt p) (sphGammaHat p c3) =
          phi2Sph p 0 c3 by rw [phi2Sph_def, mul_zero, sub_zero],
        phi2Sph_eq_mul_sphGSObj hc3_pos.ne', sub_zero, inv_mul_cancel_left₀ hc3_pos.ne'] at h1
      refine le_of_eq_of_le ?_ h1
      field_simp [hsrp_pos.ne', hsrn_pos.ne', hc3_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    exact (mul_le_mul_of_nonneg_left hsand (inv_nonneg.mpr hsrp_pos.le)).trans hxi_le
  have h2 := mul_le_mul_of_nonneg_left hle_uGSSph hsrp_pos.le
  rwa [mul_inv_cancel_left₀ hsrp_pos.ne'] at h2

/-- Combined spherical GSE upper bounds (`(eq:ldpeq18)`–`(eq:ldpeq19)`): for `2 ≤ p` and `1 ≤ n`,
`E[zeta p n (unitSphere n) A] ≤ uGSSph p` and
`(√n)⁻¹ E[varphi p n (fun _ ↦ unitSphere n) A] ≤ √p * uGSSph p`. -/
theorem sph_gse_upper_bound {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∫ A, zeta p n (unitSphere n) A ∂stdGaussianOn (Fin p → Fin n)) ≤ uGSSph p ∧
      (Real.sqrt n)⁻¹ *
        ∫ A, varphi p n (fun _ ↦ unitSphere n) A ∂stdGaussianOn (Fin p → Fin n) ≤
          Real.sqrt p * uGSSph p :=
  ⟨expectation_zeta_unitSphere_le_uGSSph hp hn,
    expectation_varphi_unitSphere_le_sqrt_mul_uGSSph hp hn⟩

/-- First-lifting (replica symmetric, `c3 → 0+`) spherical bound `ξ^{(1)}_{sph}(p)` from
`Table 1` (`\label{tab:tab1}`, `multpartsph.tex:1728–1756`). -/
def xiSphOne (p : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ (Real.sqrt p / Real.sqrt n) *
    ∫ g : Fin n → ℝ, Real.sqrt p * ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n))

/-- Definitional unfolding of `xiSphOne`. -/
theorem xiSphOne_def (p : ℕ) :
    xiSphOne p = Filter.limUnder Filter.atTop (fun n : ℕ ↦ (Real.sqrt p / Real.sqrt n) *
      ∫ g : Fin n → ℝ, Real.sqrt p * ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n)) := by
  rfl

/-- Finite-`n` `c3 → 0+` limit of `xiU0 p n (unitSphere n) c3` equals the first-lifting
chi-norm expectation `(√p / √n) ∫ g, √p ‖g‖₂`. -/
theorem tendsto_xiU0_unitSphere_nhdsGT_zero {p n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun c3 : ℝ ↦ xiU0 p n (unitSphere n) c3) (𝓝[>] 0)
      (𝓝 ((Real.sqrt p / Real.sqrt n) *
        ∫ g : Fin n → ℝ, Real.sqrt p * ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n))) := by
  let Φ : (Fin n → ℝ) → ℝ := fun g ↦ Real.sqrt p * ‖WithLp.toLp 2 g‖
  have hΦ_bound (g : Fin n → ℝ) : |Φ g| ≤ Real.sqrt p * ∑ i : Fin n, |g i| := by
    dsimp only [Φ]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg p), abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_toLp_le_sum_abs g) (Real.sqrt_nonneg p)
  have ht_log := tendsto_inv_mul_log_integral_exp_nhdsGT_zero
    (continuous_const.mul (continuous_norm_toLp n)).measurable hΦ_bound
  have ht_lin : Tendsto (fun c3 : ℝ ↦ -(c3 / 2) * ((p : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun c3 : ℝ ↦ -(c3 / 2) * ((p : ℝ) - 1) := by fun_prop
    simpa only [neg_zero, zero_div, zero_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht_sum := (ht_lin.add ht_log).const_mul (Real.sqrt p / Real.sqrt n)
  rw [zero_add] at ht_sum; refine ht_sum.congr fun c3 ↦ ?_
  rw [xiU0_def]; simp_rw [iSup_unitSphere_inner_eq_norm hn, mul_assoc]; rfl

private lemma integral_sum_sq_stdGaussianOn (n : ℕ) :
    Integrable (fun g : Fin n → ℝ ↦ ∑ i : Fin n, g i ^ 2) (stdGaussianOn (Fin n)) ∧
      (∫ g : Fin n → ℝ, ∑ i : Fin n, g i ^ 2 ∂stdGaussianOn (Fin n)) = (n : ℝ) := by
  have heq1 : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa only [sub_zero, NNReal.coe_one] using hv
  have hint_i (i : Fin n) : Integrable (fun g : Fin n → ℝ ↦ g i ^ 2) (stdGaussianOn (Fin n)) := by
    simpa only [stdGaussianOn_def, Function.comp_def, id_eq] using
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)
  have heq_i (i : Fin n) : (∫ g : Fin n → ℝ, g i ^ 2 ∂stdGaussianOn (Fin n)) = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have him := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (continuous_pow 2).aestronglyMeasurable)
    rw [hmp.map_eq] at him; rw [stdGaussianOn_def]; exact him.symm.trans heq1
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hint_i i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]; simp [heq_i]

private lemma integrable_norm_toLp_stdGaussianOn (n : ℕ) :
    Integrable (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) (stdGaussianOn (Fin n)) :=
  (integrable_finsetSum Finset.univ fun i _ ↦ by
    simpa only [stdGaussianOn_def, Function.comp_def, id_eq] using
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
        (((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs)).mono'
    (continuous_norm_toLp n).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_toLp_le_sum_abs g)

/-- Thermodynamic limit `lim_{n → ∞} (√p / √n) E[√p ‖g‖₂] = p`
(`Table 1`, `ξ^{(1)}_{sph}(p) = p`). -/
theorem tendsto_xiSphOne_seq {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt p / Real.sqrt n) *
        ∫ g : Fin n → ℝ, Real.sqrt p * ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n))
      atTop (𝓝 (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hunit : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ *
      ∫ g : Fin n → ℝ, ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε; let η : ℝ := min ε 1
    have hη_pos : 0 < η := lt_min hε one_pos; have hη_le : η ≤ 1 := min_le_right _ _
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhds_nhds.mp (by
      simpa only [sub_zero, Real.sqrt_one] using
        (show Continuous fun δ : ℝ ↦ Real.sqrt (1 - δ) by fun_prop).tendsto 0) (η / 2) (by linarith)
    let δ := min (1 / 2 : ℝ) (ρ / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hρ_pos)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsr_lb : 1 - η / 2 < Real.sqrt (1 - δ) := by
      have hd : dist δ 0 < ρ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
      linarith [(abs_lt.mp (by simpa only [Real.dist_eq] using hρ hd)).1]
    let r : ℝ := Real.exp (δ / 4 * (1 - δ)) / Real.sqrt (1 + δ / 2)
    obtain ⟨hr_pos, hr_lt, _⟩ := lower_tail_exp_sum_sq_le 0 (t := 0) (by norm_num) hδ0 hδ1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt) (η / 2) (by linarith)
    refine ⟨max 1 N, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsrn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    let μ := stdGaussianOn (Fin n); have hint_n := integrable_norm_toLp_stdGaussianOn n
    obtain ⟨hint_sq, heq_sq⟩ := integral_sum_sq_stdGaussianOn n
    have hupper : (Real.sqrt n)⁻¹ * ∫ g, ‖WithLp.toLp 2 g‖ ∂μ ≤ 1 := by
      have hpt (g : Fin n → ℝ) : 2 * Real.sqrt n * ‖WithLp.toLp 2 g‖ ≤ (n : ℝ) + ∑ i, g i ^ 2 := by
        rw [← norm_toLp_sq g]
        nlinarith [sq_nonneg (Real.sqrt n - ‖WithLp.toLp 2 g‖), Real.sq_sqrt hn_pos.le]
      have him := (integral_mono (hint_n.const_mul _)
        ((integrable_const (n : ℝ)).add hint_sq) hpt).trans_eq
        (integral_add (integrable_const _) hint_sq)
      rw [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, heq_sq] at him
      have h1 := mul_le_mul_of_nonneg_left him (inv_nonneg.mpr (mul_pos two_pos hn_pos).le)
      refine le_of_eq_of_le ?_ (h1.trans_eq (by field_simp [hn_pos.ne']; ring))
      dsimp only [μ]; field_simp [hsrn_pos.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    have htail := (lower_tail_exp_sum_sq_le n (t := 0) (by norm_num) hδ0 hδ1).2.2
    let L : Set (Fin n → ℝ) := {g | ∑ i : Fin n, g i ^ 2 < (1 - δ) * n}
    have hL_meas : MeasurableSet L := measurableSet_lt (measurable_sum_sq n) measurable_const
    have htail_real : μ.real L ≤ r ^ n := by
      rw [← integral_indicator_one hL_meas]
      refine le_of_eq_of_le ?_ (htail.trans_eq (by norm_num [r]))
      congr 1; ext g; by_cases hg : g ∈ L <;> simp [L, hg]
    have hcompl : 1 - r ^ n ≤ μ.real Lᶜ := by
      have hc := measureReal_compl (μ := μ) hL_meas; rw [probReal_univ] at hc; linarith
    have hsub_ge :
        Lᶜ ⊆ {g : Fin n → ℝ | Real.sqrt (1 - δ) * Real.sqrt n ≤ ‖WithLp.toLp 2 g‖} :=
      fun g hg ↦ (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hn_pos.le, norm_toLp_sq]
        exact not_lt.mp hg)
    have hprod_lb : Real.sqrt (1 - δ) * (1 - r ^ n) ≤
        (Real.sqrt n)⁻¹ * ∫ g, ‖WithLp.toLp 2 g‖ ∂μ := by
      have h1 := (mul_le_mul_of_nonneg_left (hcompl.trans (measureReal_mono hsub_ge))
        (by positivity : 0 ≤ Real.sqrt (1 - δ) * Real.sqrt n)).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦ norm_nonneg _) hint_n
          (Real.sqrt (1 - δ) * Real.sqrt n))
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsrn_pos.le))
      field_simp [hsrn_pos.ne']
    have hrn1 : r ^ n < η / 2 := by
      have hd := hN n (le_trans (le_max_right _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_pos.le n)] at hd
    have hlb : 1 - η < (Real.sqrt n)⁻¹ * ∫ g, ‖WithLp.toLp 2 g‖ ∂μ := by
      have h1 : (1 - η / 2) * (1 - η / 2) ≤ Real.sqrt (1 - δ) * (1 - r ^ n) :=
        mul_le_mul hsr_lb.le (by linarith) (by linarith) (Real.sqrt_nonneg _)
      nlinarith [sq_pos_of_pos (by linarith : 0 < η / 2)]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left ε 1], by linarith [min_le_left ε 1]⟩
  have hres := hunit.const_mul (p : ℝ); rw [mul_one] at hres
  refine hres.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with n _
  rw [integral_const_mul, show Real.sqrt p / Real.sqrt n *
      (Real.sqrt p * ∫ g : Fin n → ℝ, ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n)) =
      (Real.sqrt p * Real.sqrt p) *
        ((Real.sqrt n)⁻¹ * ∫ g : Fin n → ℝ, ‖WithLp.toLp 2 g‖ ∂stdGaussianOn (Fin n)) by ring,
    Real.mul_self_sqrt hp_pos.le]

/-- Exact first-lifting evaluation `xiSphOne p = p` for `1 ≤ p` (`Table 1`, `ξ^{(1)}_{sph}(p)`). -/
theorem xiSphOne_eq_p {p : ℕ} (hp : 1 ≤ p) : xiSphOne p = (p : ℝ) := by
  rw [xiSphOne_def]; exact (tendsto_xiSphOne_seq hp).limUnder_eq

end Papers.arxiv_2509_05916
