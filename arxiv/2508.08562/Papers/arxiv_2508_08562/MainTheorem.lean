module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.AndersonSidak
public import Papers.arxiv_2508_08562.Defs
public import Papers.arxiv_2508_08562.LocalChartEntropy
public import Papers.arxiv_2508_08562.MetricGeometry
public import Papers.arxiv_2508_08562.SmallBall

public import Papers.arxiv_2508_08562.DyadicChartMidpoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Small-Ball Rate Degeneracy, Main Theorem Refutations, and Section 4 Radius Divergence

Formalizes the sharp critical-regime small-ball lower bound via a 2D dyadic Faber--Schauder
reconstruction on local spherical charts paired with Šidák's inequality, establishes the
resulting zero small-deviation rate for every fixed radius $r > 0$, deduces the refutations of
Proposition 3.1(ii) and Theorem 2.4 under the sound critical power spectrum hypothesis alone,
and formalizes the divergence of the Section 4 ratio $s_n / r_n \to +\infty$.

All proofs in this module use only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2508_08562.smallBall_lower_bound_no_log_small_radius`: uniform small-radius
  lower bound
  $\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A r^2 / \varepsilon^2 - B |\ln \varepsilon|)$.
* `Papers.arxiv_2508_08562.smallBall_lower_bound_no_log`: fixed-radius lower bound
  $\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A / \varepsilon^2 - B |\ln \varepsilon|)$
  for every $x \in \mathbb{S}^2$ and every $r > 0$.
* `Papers.arxiv_2508_08562.tendsto_small_deviation_rate_eq_zero`: proof that
  $\lim_{\varepsilon \to 0^+} -\varepsilon^2 |\ln \varepsilon|^{-1}
  \ln \mathbb{P}(M_r(x) < \varepsilon) = 0$ for every $x \in \mathbb{S}^2$ and $r > 0$.
* `Papers.arxiv_2508_08562.not_prop_weak_SD_part_ii`: refutation of Proposition 3.1(ii)
  for every critical isotropic spherical Gaussian field and every fixed radius $r > 0$.
* `Papers.arxiv_2508_08562.not_thm_main_new_small_deviations`: refutation of Theorem 2.4's
  positive small-deviation constant $r^2 p^2$ ($p > 0$) for every $r > 0$.
* `Papers.arxiv_2508_08562.sec4Radius`, `Papers.arxiv_2508_08562.sec4Radius_def`,
  `Papers.arxiv_2508_08562.tendsto_sec4Radius_div_chungSeqRadius_atTop`,
  `Papers.arxiv_2508_08562.not_bounded_sec4Radius_div_chungSeqRadius`: Section 4 radius
  sequence $s_n = \exp(-|\ln r_n|^{1/4})$ and proof that $s_n / r_n \to +\infty$.

## Source correspondence

* `Final_Paper.tex`:
  - Theorem 2.4 (`\label{thm.main.new}`, `\eqref{eqn.small.deviations}`, lines 267--275):
    `not_thm_main_new_small_deviations`.
  - Proposition 3.1(ii) (`\label{prop.weak.SD}`, `\eqref{eqn.small.ball.upper.bound}`,
    lines 301--306): `not_prop_weak_SD_part_ii`.
  - Section 4 (`Final_Paper.tex:629-652`): `sec4Radius`,
    `tendsto_sec4Radius_div_chungSeqRadius_atTop`, `not_bounded_sec4Radius_div_chungSeqRadius`.

## Formalization notes

* Under `IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C`, the dyadic
  Faber--Schauder lower bound (`smallBall_lower_bound_no_log`) eliminates the $|\ln \varepsilon|$
  factor multiplying $r^2 / \varepsilon^2$, forcing `tendsto_small_deviation_rate_eq_zero` and
  refuting Proposition 3.1(ii) and Theorem 2.4 even for fixed $r \in (0, \pi)$.
* In Section 4 (`Final_Paper.tex:629-652`), $s_n = \exp(-|\ln r_n|^{1/4})$ satisfies
  $s_n / r_n \to +\infty$ (`tendsto_sec4Radius_div_chungSeqRadius_atTop`), refuting the
  boundedness claim at `Final_Paper.tex:651`. See `Papers/arxiv_2508_08562/README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 3. 2D Dyadic Faber--Schauder Reconstruction and Single-Ball Bound -/

private def gridPt (k i j : ℕ) : ℝ × ℝ := ((i : ℝ) / (2 : ℝ) ^ k, (j : ℝ) / (2 : ℝ) ^ k)

private def dyadicParents (i j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if i % 2 = 0 then
    if j % 2 = 0 then ((i / 2, j / 2), (i / 2, j / 2))
    else ((i / 2, (j - 1) / 2), (i / 2, (j + 1) / 2))
  else
    if j % 2 = 0 then (((i - 1) / 2, j / 2), ((i + 1) / 2, j / 2))
    else (((i - 1) / 2, (j - 1) / 2), ((i + 1) / 2, (j + 1) / 2))

private lemma dyadicParents_le {k i j : ℕ} (hi : i ≤ 2 ^ (k + 1)) (hj : j ≤ 2 ^ (k + 1)) :
    (dyadicParents i j).1.1 ≤ 2 ^ k ∧ (dyadicParents i j).1.2 ≤ 2 ^ k ∧
    (dyadicParents i j).2.1 ≤ 2 ^ k ∧ (dyadicParents i j).2.2 ≤ 2 ^ k := by
  have hi' : i ≤ 2 * 2 ^ k := by simpa [pow_succ'] using hi
  have hj' : j ≤ 2 * 2 ^ k := by simpa [pow_succ'] using hj
  dsimp [dyadicParents]; split_ifs <;> dsimp only <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma dyadicParents_midpoint (k i j : ℕ) :
    let p₁ := (dyadicParents i j).1; let p₂ := (dyadicParents i j).2
    (((gridPt k p₁.1 p₁.2).1 + (gridPt k p₂.1 p₂.2).1) / 2,
     ((gridPt k p₁.1 p₁.2).2 + (gridPt k p₂.1 p₂.2).2) / 2) = gridPt (k + 1) i j := by
  dsimp [dyadicParents, gridPt]
  have hev (n : ℕ) (_ : n % 2 = 0) : ((n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : n / 2 + n / 2 = n)
  have hod (n : ℕ) (_ : n % 2 ≠ 0) :
      (((n - 1) / 2 : ℕ) : ℝ) + (((n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (by omega : (n - 1) / 2 + (n + 1) / 2 = n)
  split_ifs with h1 h2 h3 <;> ext <;> dsimp only <;> rw [← add_div] <;>
    (first | rw [hev i h1] | rw [hev j h2] | rw [hod j h2] | rw [hod i h1] |
      rw [hev j h3] | rw [hod j h3]) <;>
    rw [pow_succ', div_div, mul_comm 2 ((2 : ℝ) ^ k)]

private lemma dyadicParents_dist_sq_le (k i j : ℕ) :
    let p₁ := (dyadicParents i j).1; let p₂ := (dyadicParents i j).2
    ((gridPt k p₁.1 p₁.2).1 - (gridPt k p₂.1 p₂.2).1) ^ 2 +
      ((gridPt k p₁.1 p₁.2).2 - (gridPt k p₂.1 p₂.2).2) ^ 2 ≤ 8 * (1 / 4 : ℝ) ^ (k + 1) := by
  dsimp [dyadicParents, gridPt]
  have hodd_sq (n : ℕ) : ((((n - 1) / 2 : ℕ) : ℝ) - (((n + 1) / 2 : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    have h1 : (((n - 1) / 2 : ℕ) : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (n - 1) / 2 ≤ (n + 1) / 2)
    have h2 : (((n + 1) / 2 : ℕ) : ℝ) ≤ (((n - 1) / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : (n + 1) / 2 ≤ (n - 1) / 2 + 1)
    nlinarith
  have h4pow : (((2 : ℝ) ^ k) ^ 2)⁻¹ = 4 * (1 / 4 : ℝ) ^ (k + 1) := by
    rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← inv_pow, ← one_div, pow_succ', ← mul_assoc]; norm_num
  split_ifs with h1
  · simp only [sub_self, zero_pow two_ne_zero, add_zero]; positivity
  all_goals
    dsimp only
    conv_lhs =>
      simp only [← sub_div]; simp only [div_pow]; simp only [div_eq_mul_inv]; simp only [h4pow]
    have := hodd_sq i; have := hodd_sq j
    nlinarith [show 0 ≤ (1 / 4 : ℝ) ^ (k + 1) by positivity]

private abbrev DyadicIdx (K : ℕ) : Type :=
  (Fin 2 × Fin 2) ⊕ Σ k : Fin K, Fin (2 ^ (k.1 + 1) + 1) × Fin (2 ^ (k.1 + 1) + 1)

private def dyadicFieldVar {Ω : Type*} (T : Sphere2 → Ω → ℝ) (Φ : ℝ × ℝ → Sphere2)
    (x : Sphere2) (K : ℕ) : DyadicIdx K → Ω → ℝ
  | Sum.inl c, ω => T (Φ (gridPt 0 c.1 c.2)) ω - T x ω
  | Sum.inr ⟨k, (i, j)⟩, ω =>
      if i.1 % 2 = 0 ∧ j.1 % 2 = 0 then 0
      else
        let p₁ := (dyadicParents i.1 j.1).1; let p₂ := (dyadicParents i.1 j.1).2
        T (Φ (gridPt (k.1 + 1) i.1 j.1)) ω -
          (1 / 2 : ℝ) * (T (Φ (gridPt k.1 p₁.1 p₁.2)) ω + T (Φ (gridPt k.1 p₂.1 p₂.2)) ω)

private lemma dyadic_reconstruction {Ω : Type*} (T : Sphere2 → Ω → ℝ) (Φ : ℝ × ℝ → Sphere2)
    (x : Sphere2) (K : ℕ) {ε : ℝ} {δ : ℕ → ℝ} (hδ : ∀ k, 0 ≤ δ k)
    {ω : Ω} (hω_c : ∀ c : Fin 2 × Fin 2, |dyadicFieldVar T Φ x K (Sum.inl c) ω| ≤ ε / 4)
    (hω_d : ∀ (k : Fin K) (i j : Fin (2 ^ (k.1 + 1) + 1)),
      |dyadicFieldVar T Φ x K (Sum.inr ⟨k, (i, j)⟩) ω| ≤ δ (k.1 + 1)) :
    ∀ k : ℕ, k ≤ K → ∀ i j : ℕ, i ≤ 2 ^ k → j ≤ 2 ^ k →
      |T (Φ (gridPt k i j)) ω - T x ω| ≤ ε / 4 + ∑ m ∈ Finset.range k, δ (m + 1) := by
  intro k; induction k with
  | zero =>
    intro _ i j hi hj
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero] at hi hj ⊢
    simpa [dyadicFieldVar] using hω_c (⟨i, by omega⟩, ⟨j, by omega⟩)
  | succ k ih =>
    intro hk i j hi hj
    have hpar := dyadicParents_le hi hj
    let p₁ := (dyadicParents i j).1; let p₂ := (dyadicParents i j).2
    have h1 := ih (by omega) p₁.1 p₁.2 hpar.1 hpar.2.1
    have h2 := ih (by omega) p₂.1 p₂.2 hpar.2.2.1 hpar.2.2.2
    have hinc := hω_d ⟨k, by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩
    have hstep : |T (Φ (gridPt (k + 1) i j)) ω -
        (1 / 2 : ℝ) * (T (Φ (gridPt k p₁.1 p₁.2)) ω + T (Φ (gridPt k p₂.1 p₂.2)) ω)| ≤
        δ (k + 1) := by
      dsimp only [dyadicFieldVar] at hinc; split_ifs at hinc with hev
      · have hpt (n : ℕ) (hn : n % 2 = 0) :
            ((n / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k = (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
          have : ((n / 2 : ℕ) : ℝ) * 2 = (n : ℝ) := by exact_mod_cast (by omega : n / 2 * 2 = n)
          rw [← this, pow_succ']; ring
        have hp_eq : gridPt k p₁.1 p₁.2 = gridPt (k + 1) i j ∧
            gridPt k p₂.1 p₂.2 = gridPt (k + 1) i j := by
          dsimp [p₁, p₂, dyadicParents, gridPt]; simp only [hev.1, hev.2, ↓reduceIte]
          constructor <;> ext <;> dsimp <;> first | exact hpt i hev.1 | exact hpt j hev.2
        rw [hp_eq.1, hp_eq.2, show T (Φ (gridPt (k + 1) i j)) ω - (1 / 2 : ℝ) *
          (T (Φ (gridPt (k + 1) i j)) ω + T (Φ (gridPt (k + 1) i j)) ω) = 0 by ring, abs_zero]
        exact hδ (k + 1)
      · exact hinc
    rw [show T (Φ (gridPt (k + 1) i j)) ω - T x ω = (T (Φ (gridPt (k + 1) i j)) ω -
        (1 / 2 : ℝ) * (T (Φ (gridPt k p₁.1 p₁.2)) ω + T (Φ (gridPt k p₂.1 p₂.2)) ω)) +
        (1 / 2 : ℝ) * ((T (Φ (gridPt k p₁.1 p₁.2)) ω - T x ω) +
          (T (Φ (gridPt k p₂.1 p₂.2)) ω - T x ω)) by ring, Finset.sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    have hhalf : |(1 / 2 : ℝ) * ((T (Φ (gridPt k p₁.1 p₁.2)) ω - T x ω) +
        (T (Φ (gridPt k p₂.1 p₂.2)) ω - T x ω))| ≤ ε / 4 + ∑ m ∈ Finset.range k, δ (m + 1) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]
    linarith

private lemma ball_bound_of_dyadic_grid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    (x : Sphere2) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hg : g • northPole = x)
    {r M : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16) :
    let Φ : ℝ × ℝ → Sphere2 :=
      fun p ↦ g • northChart (-4 * r + 8 * r * p.1, -4 * r + 8 * r * p.2)
    ∀ {ω : Ω}, (∀ k i j : ℕ, i ≤ 2 ^ k → j ≤ 2 ^ k → |T (Φ (gridPt k i j)) ω - T x ω| ≤ M) →
      ∀ y ∈ closedGeodesicBall x r, |T y ω - T x ω| ≤ M := by
  intro Φ ω hω y hy
  obtain ⟨p, hp, rfl⟩ := closedGeodesicBall_subset_chart x g hg hr0 hr16 hy
  let seq : ℕ → ℝ × ℝ := fun k ↦
    gridPt k (Nat.floor ((2 : ℝ) ^ k * p.1)) (Nat.floor ((2 : ℝ) ^ k * p.2))
  have hpt_bd (k : ℕ) : |T (Φ (seq k)) ω - T x ω| ≤ M := hω k _ _
    (Nat.floor_le_of_le ((mul_le_mul_of_nonneg_left hp.1.2 (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ k)).trans_eq (by push_cast; ring)))
    (Nat.floor_le_of_le ((mul_le_mul_of_nonneg_left hp.2.2 (by positivity :
      (0 : ℝ) ≤ (2 : ℝ) ^ k)).trans_eq (by push_cast; ring)))
  have htend_seq : Tendsto seq atTop (𝓝 p) := by
    have hcoord (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        Tendsto (fun k : ℕ ↦ (Nat.floor ((2 : ℝ) ^ k * t) : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 t) := by
      have h0 : Tendsto (fun k : ℕ ↦ t - (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
        (fun k ↦ ?_) fun k ↦ ?_
      · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ k * t)
        rw [one_div, inv_pow, show t - ((2 : ℝ) ^ k)⁻¹ = (t * (2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k by
          field_simp [h2k.ne']]
        exact div_le_div_of_nonneg_right (by linarith [mul_comm t ((2 : ℝ) ^ k)]) h2k.le
      · exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr
          ((Nat.floor_le (mul_nonneg (by positivity) ht.1)).trans (by rw [mul_comm]))
    exact (hcoord p.1 hp.1).prodMk_nhds (hcoord p.2 hp.2)
  have hΦ_contAt : ContinuousAt Φ p := by
    let cC : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-4 * r + 8 * r * q.1, -4 * r + 8 * r * q.2)
    have hp_lt1 : ((cC p).1 / 4) ^ 2 + ((cC p).2 / 4) ^ 2 < 1 := by
      have h1 : |(cC p).1 / 4| ≤ r := abs_le.mpr
        ⟨by dsimp [cC]; nlinarith [hp.1.1, hr0], by dsimp [cC]; nlinarith [hp.1.2, hr0]⟩
      have h2 : |(cC p).2 / 4| ≤ r := abs_le.mpr
        ⟨by dsimp [cC]; nlinarith [hp.2.1, hr0], by dsimp [cC]; nlinarith [hp.2.2, hr0]⟩
      nlinarith [sq_abs ((cC p).1 / 4), sq_abs ((cC p).2 / 4),
        pow_le_pow_left₀ (abs_nonneg _) h1 2, pow_le_pow_left₀ (abs_nonneg _) h2 2]
    have hev : ∀ᶠ q in 𝓝 p, ((cC q).1 / 4) ^ 2 + ((cC q).2 / 4) ^ 2 ≤ 1 :=
      Filter.Eventually.mono ((isOpen_lt (by dsimp [cC]; fun_prop)
        continuous_const).mem_nhds hp_lt1) fun _ hq ↦ hq.le
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
    let Φ_raw : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ U (WithLp.toLp 2 ![(cC q).1 / 4,
      (cC q).2 / 4, Real.sqrt (1 - (((cC q).1 / 4) ^ 2 + ((cC q).2 / 4) ^ 2))])
    have hΦ_raw_cont : Continuous Φ_raw := U.continuous.comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> dsimp [cC] <;> fun_prop))
    rw [ContinuousAt, tendsto_subtype_rng]
    exact hΦ_raw_cont.continuousAt.congr_of_eventuallyEq (hev.mono fun q hq ↦ by
      dsimp only [Φ, Φ_raw, cC] at hq ⊢; rw [smul_so3_coe]
      rw [northChart_coe_of_le (p := (-4 * r + 8 * r * q.1, -4 * r + 8 * r * q.2)) hq])
  exact le_of_tendsto (((((hT.continuous_paths ω).continuousAt.comp hΦ_contAt).sub
    continuousAt_const).abs).tendsto.comp htend_seq) (.of_forall hpt_bd)

private def dyadicLlow : ℝ := 4 * (2 * (-Real.log dyadicCg) + Real.log 3) + 1
private def dyadicC₀ (D c : ℝ) : ℝ := 512 * ((D + 19 * c) / 4)
private def dyadicA₀ (D c : ℝ) : ℝ := 500000 * dyadicC₀ D c * dyadicLlow
private def dyadicB₀ (D : ℝ) : ℝ :=
  4 * (-Real.log (dyadicCg / (4 * Real.sqrt D)) + 1) + 32 * dyadicLlow

private lemma dyadic_consts_pos {D c : ℝ} (hD1 : 1 ≤ D) (hc1 : 1 ≤ c) :
    0 < dyadicLlow ∧ 0 < dyadicC₀ D c ∧ 0 < dyadicA₀ D c ∧ 0 < dyadicB₀ D := by
  obtain ⟨hcg_pos, hcg_lt1⟩ := dyadicCg_bounds
  have hD : 0 < D := by linarith
  have hc : 0 < c := by linarith
  have hL : 0 < dyadicLlow := by
    dsimp [dyadicLlow]
    linarith [neg_pos.mpr (Real.log_neg hcg_pos hcg_lt1),
      Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hC₀ : 0 < dyadicC₀ D c := by dsimp [dyadicC₀]; positivity
  have hB₀ : 0 < dyadicB₀ D := by
    have hp : 0 < dyadicCg / (4 * Real.sqrt D) := by positivity
    have hl1 : dyadicCg / (4 * Real.sqrt D) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := Real.one_le_sqrt.mpr hD1; linarith
    dsimp [dyadicB₀]; linarith [neg_nonneg.mpr (Real.log_nonpos hp.le hl1)]
  exact ⟨hL, hC₀, by dsimp [dyadicA₀]; positivity, hB₀⟩

private lemma dyadic_delta_sum_le (k₀ k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ m ∈ Finset.range k, (ε / 25) * (2 / 3 : ℝ) ^ Int.natAbs (((m + 1 : ℕ) : ℤ) - (k₀ : ℤ)) ≤
      ε / 5 := by
  have hsum_eq : ∑ m ∈ Finset.range k,
      (ε / 25) * (2 / 3 : ℝ) ^ Int.natAbs (((m + 1 : ℕ) : ℤ) - (k₀ : ℤ)) =
      (ε / 25) * ∑ n ∈ Finset.Icc 1 k, (2 / 3 : ℝ) ^ Int.natAbs ((n : ℤ) - (k₀ : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
        by have := Finset.mem_Icc.mp hn; omega⟩) (fun m _ ↦ by simp [Nat.cast_add])
  rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left (sum_abs_diff_two_thirds_le k₀ k)
    (by positivity)).trans_eq (by ring)

private lemma sum_ite_val_mul {α : Type*} [DecidableEq α] (V : Finset α) {z : α} (hz : z ∈ V)
    (a : ℝ) (f : α → ℝ) :
    (∑ v : V, (if v.1 = z then a else 0) * f v.1) = a * f z := by
  have heq : (∑ v : V, (if v.1 = z then a else 0) * f v.1) =
      ∑ v : V, if v = (⟨z, hz⟩ : V) then a * f z else 0 := Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : v.1 = z
    · have hv' : v = ⟨z, hz⟩ := Subtype.ext hv; simp [hv']
    · have hv' : v ≠ ⟨z, hz⟩ := fun h ↦ hv (congrArg Subtype.val h); simp [hv, hv']
  rw [heq]; simp

private lemma chart_small_radius_props {ε_cov : ℝ} (hε_cov : 0 < ε_cov) :
    let r₀ : ℝ := min (1 / 32) (min (ε_cov / 8) (Real.sqrt (ε_cov / 32)))
    r₀ ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧ r₀ < 1 / 16 ∧ 4 * r₀ ≤ ε_cov ∧ 16 * r₀ ^ 2 ≤ ε_cov ∧
      ∀ {r : ℝ}, r ∈ Set.Ioo 0 r₀ → r < 1 / 16 ∧ 4 * r ≤ ε_cov ∧ 16 * r ^ 2 ≤ ε_cov := by
  intro r₀
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith)))
  have hr₀_16 : r₀ < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h4 : 4 * r₀ ≤ ε_cov := by
    have : r₀ ≤ ε_cov / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h16 : 16 * r₀ ^ 2 ≤ ε_cov := by
    have hr_sq : r₀ ≤ Real.sqrt (ε_cov / 32) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : r₀ ^ 2 ≤ ε_cov / 32 := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ ε_cov / 32)]
    linarith
  refine ⟨⟨hr₀_pos, hr₀_16⟩, hr₀_16, h4, h16, fun {r} hr ↦
    ⟨lt_trans hr.2 hr₀_16, by linarith [hr.2], by nlinarith [hr.1, hr.2]⟩⟩

private lemma ballSup_lt_of_closedBall_le {Ω : Type*} (T : Sphere2 → Ω → ℝ) {x : Sphere2}
    {r M ε : ℝ} (hr : 0 < r) {ω : Ω} (hcont : Continuous fun y ↦ T y ω)
    (hball : ∀ y ∈ closedGeodesicBall x r, |T y ω - T x ω| ≤ M) (hM : M < ε) :
    ballSup T x r ω < ε := by
  rw [ballSup_eq_closedGeodesicBall T x hr ω hcont]
  refine lt_of_le_of_lt (b := M) (csSup_le ⟨|T x ω - T x ω|, ⟨x, by simp [hr.le], rfl⟩⟩ ?_) hM
  rintro _ ⟨y, hy, rfl⟩; exact hball y hy

private lemma clog2_ceil_bounds {x : ℝ} (hx : 0 < x) :
    let k₀ := Nat.clog 2 (Nat.ceil x + 1)
    x ≤ (2 : ℝ) ^ k₀ ∧ (4 : ℝ) ^ k₀ ≤ 8 * x ^ 2 + 32 := by
  intro k₀; set N := Nat.ceil x + 1
  have hk_lb : (N : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast Nat.le_pow_clog one_lt_two N
  have hN2 : 2 ≤ N := by have : 0 < Nat.ceil x := Nat.ceil_pos.mpr hx; omega
  have hk_pos : 1 ≤ k₀ := by
    by_contra h0; have := Nat.le_pow_clog one_lt_two N
    change _ ≤ 2 ^ k₀ at this; rw [show k₀ = 0 by omega, pow_zero] at this; omega
  have hlt : 2 ^ (k₀ - 1) < N := by
    by_contra hge; push Not at hge
    have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge; change k₀ ≤ k₀ - 1 at this; omega
  have hN_eq : (N : ℝ) = (Nat.ceil x : ℝ) + 1 := by dsimp [N]; push_cast; ring
  have h2k : (2 : ℝ) ^ k₀ ≤ 2 * x + 4 := by
    have hlt_r : (2 : ℝ) ^ (k₀ - 1) ≤ (N : ℝ) := by exact_mod_cast hlt.le
    have := Nat.ceil_lt_add_one hx.le
    rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ']; linarith
  have h4k : (4 : ℝ) ^ k₀ ≤ 8 * x ^ 2 + 32 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k₀) h2k 2
    rw [← pow_mul, mul_comm k₀ 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    nlinarith [sq_nonneg (2 * x - 4)]
  exact ⟨(Nat.le_ceil x).trans (by linarith), h4k⟩

private lemma dyadic_ball_system_data
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ} (hT : IsotropicSphericalGaussianField P T C)
    {D ε₁ c : ℝ} (hD1 : 1 ≤ D) (hc1 : 1 ≤ c)
    (hC_ub : ∀ ℓ : ℕ, 1 ≤ ℓ → C ℓ ≤ c * (ℓ : ℝ) ^ (-4 : ℝ))
    (h_ub : ∀ y z : Sphere2, geodesicDist y z ≤ ε₁ →
      canonicalMetric P T y z ^ 2 ≤ D * rho (geodesicDist y z) ^ 2)
    (y : Sphere2) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hg : g • northPole = y)
    {r ε : ℝ} (hr0 : 0 < r) (hr16 : r < 1 / 16) (h16r : 16 * r ^ 2 ≤ ε₁)
    (h4r : 4 * r ≤ ε₁) (hε0 : 0 < ε) (hε_exp : ε ≤ Real.exp (-1)) (K : ℕ) :
    let Φ : ℝ × ℝ → Sphere2 :=
      fun p ↦ g • northChart (-4 * r + 8 * r * p.1, -4 * r + 8 * r * p.2)
    let C₀ := dyadicC₀ D c; let A₀ := dyadicA₀ D c; let B₀ := dyadicB₀ D
    let k₀ : ℕ := Nat.clog 2 (Nat.ceil (250 * Real.sqrt C₀ * (r / ε)) + 1)
    let δ : ℕ → ℝ := fun k ↦ (ε / 25) * (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ))
    let σ : DyadicIdx K → ℝ := Sum.elim (fun _ ↦ Real.sqrt D)
      (fun p ↦ Real.sqrt C₀ * r * (1 / 2 : ℝ) ^ (p.1.1 + 1))
    let thresh : DyadicIdx K → ℝ := Sum.elim (fun _ ↦ ε / 4) (fun p ↦ δ (p.1.1 + 1))
    ∃ (V : Finset Sphere2) (A : DyadicIdx K → V → ℝ),
      (∀ α ω, dyadicFieldVar T Φ y K α ω = ∑ v : V, A α v * T v.1 ω) ∧
      (∀ α, 0 < σ α ∧ 0 ≤ thresh α ∧ ∫ ω, dyadicFieldVar T Φ y K α ω ^ 2 ∂P ≤ σ α ^ 2) ∧
      Real.exp (-A₀ * r ^ 2 / ε ^ 2 - B₀ * |Real.log ε|) ≤
        ∏ α : DyadicIdx K, (gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh α / σ α} := by
  classical
  intro Φ C₀ A₀ B₀ k₀ δ σ thresh
  let V : Finset Sphere2 := insert y (Finset.univ.biUnion fun k : Fin (K + 1) ↦
    ((Finset.range (2 ^ k.1 + 1)).product (Finset.range (2 ^ k.1 + 1))).image
      fun p ↦ Φ (gridPt k.1 p.1 p.2))
  have hyV : y ∈ V := Finset.mem_insert_self _ _
  have hptV (k i j : ℕ) (hk : k ≤ K) (hi : i ≤ 2 ^ k) (hj : j ≤ 2 ^ k) : Φ (gridPt k i j) ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by dsimp; omega), Finset.mem_range.mpr (by dsimp; omega)⟩, rfl⟩⟩)
  let A : DyadicIdx K → V → ℝ
    | Sum.inl c, v =>
        (if v.1 = Φ (gridPt 0 c.1 c.2) then 1 else 0) - (if v.1 = y then 1 else 0)
    | Sum.inr ⟨k, (i, j)⟩, v =>
        if i.1 % 2 = 0 ∧ j.1 % 2 = 0 then 0
        else
          let p₁ := (dyadicParents i.1 j.1).1; let p₂ := (dyadicParents i.1 j.1).2
          (if v.1 = Φ (gridPt (k.1 + 1) i.1 j.1) then 1 else 0) -
            (if v.1 = Φ (gridPt k.1 p₁.1 p₁.2) then 1 / 2 else 0) -
            (if v.1 = Φ (gridPt k.1 p₂.1 p₂.2) then 1 / 2 else 0)
  have hA_rep : ∀ α ω, dyadicFieldVar T Φ y K α ω = ∑ v : V, A α v * T v.1 ω := by
    rintro (c | ⟨k, ⟨i, j⟩⟩) ω
    · simp only [A, dyadicFieldVar, sub_mul, Finset.sum_sub_distrib]
      rw [sum_ite_val_mul V (hptV 0 c.1 c.2 (Nat.zero_le _) (by omega) (by omega)) 1 (T · ω),
        sum_ite_val_mul V hyV 1 (T · ω), one_mul, one_mul]
    · simp only [A, dyadicFieldVar]; split_ifs with hev
      · simp
      · have hpar := dyadicParents_le (show i.1 ≤ 2 ^ (k.1 + 1) by omega)
          (show j.1 ≤ 2 ^ (k.1 + 1) by omega)
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [sum_ite_val_mul V (hptV (k.1 + 1) i.1 j.1 (by omega) (by omega) (by omega)) 1 (T · ω),
          sum_ite_val_mul V (hptV k.1 _ _ (by omega) hpar.1 hpar.2.1) (1 / 2) (T · ω),
          sum_ite_val_mul V (hptV k.1 _ _ (by omega) hpar.2.2.1 hpar.2.2.2) (1 / 2) (T · ω)]
        ring
  obtain ⟨hcg_pos, hcg_lt1⟩ := dyadicCg_bounds
  obtain ⟨hL_low_pos, hC₀_pos, _, _⟩ := dyadic_consts_pos hD1 hc1
  have hsC₀_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀_pos
  have hD_pos : 0 < D := by linarith
  have hc_pos : 0 < c := by linarith
  have hvar : ∀ α, 0 < σ α ∧ 0 ≤ thresh α ∧ ∫ ω, dyadicFieldVar T Φ y K α ω ^ 2 ∂P ≤ σ α ^ 2 := by
    rintro (c_idx | ⟨k, ⟨i, j⟩⟩)
    · refine ⟨Real.sqrt_pos.mpr hD_pos, by dsimp [thresh]; linarith, ?_⟩
      dsimp only [dyadicFieldVar, σ, Sum.elim_inl]
      rw [Real.sq_sqrt hD_pos.le, ← canonicalMetric_sq]
      have hbox_c (n : Fin 2) : -4 * r + 8 * r * (n.1 : ℝ) ∈ Set.Icc (-4 * r) (4 * r) :=
        ⟨by nlinarith [(show (0 : ℝ) ≤ n.1 by positivity), hr0],
          by nlinarith [(show (n.1 : ℝ) ≤ 1 by exact_mod_cast (by omega : n.1 ≤ 1)), hr0]⟩
      have hdist_y : geodesicDist (Φ (gridPt 0 c_idx.1 c_idx.2)) y ≤ 4 * r := by
        simpa [Φ, gridPt] using corner_geodesicDist_le g hg hr0 hr16
          (p := (-4 * r + 8 * r * c_idx.1.1, -4 * r + 8 * r * c_idx.2.1))
          (hbox_c c_idx.1) (hbox_c c_idx.2)
      have hub := h_ub (Φ (gridPt 0 c_idx.1 c_idx.2)) y (hdist_y.trans h4r)
      have hrho1 : rho (geodesicDist (Φ (gridPt 0 c_idx.1 c_idx.2)) y) ^ 2 ≤ 1 := by
        rcases eq_or_lt_of_le (geodesicDist_nonneg (Φ (gridPt 0 c_idx.1 c_idx.2)) y) with h0 | hp
        · rw [← h0, rho_zero, zero_pow two_ne_zero]; norm_num
        · rw [rho_of_pos hp, mul_pow, Real.sq_sqrt (abs_nonneg _)]
          exact (t_sq_mul_abs_log_le_self hp.le (by linarith)).trans (by linarith)
      exact hub.trans (mul_le_of_le_one_right hD_pos.le hrho1)
    · refine ⟨by dsimp [σ]; positivity, by dsimp [thresh, δ]; positivity, ?_⟩
      dsimp only [dyadicFieldVar, σ, Sum.elim_inr]; split_ifs with hev
      · simp only [zero_pow two_ne_zero, integral_zero]; positivity
      · let p₁ := (dyadicParents i.1 j.1).1; let p₂ := (dyadicParents i.1 j.1).2
        have hpar := dyadicParents_le (show i.1 ≤ 2 ^ (k.1 + 1) by omega)
          (show j.1 ≤ 2 ^ (k.1 + 1) by omega)
        let u₁ : ℝ × ℝ := (-4 * r + 8 * r * (gridPt k.1 p₁.1 p₁.2).1,
          -4 * r + 8 * r * (gridPt k.1 p₁.1 p₁.2).2)
        let u₂ : ℝ × ℝ := (-4 * r + 8 * r * (gridPt k.1 p₂.1 p₂.2).1,
          -4 * r + 8 * r * (gridPt k.1 p₂.1 p₂.2).2)
        have hbox (a b : ℕ) (ha : a ≤ 2 ^ k.1) (hb : b ≤ 2 ^ k.1) :
            (-4 * r + 8 * r * (gridPt k.1 a b).1) ∈ Set.Icc (-4 * r) (4 * r) ∧
            (-4 * r + 8 * r * (gridPt k.1 a b).2) ∈ Set.Icc (-4 * r) (4 * r) := by
          have ha' : (a : ℝ) / (2 : ℝ) ^ k.1 ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
          have hb' : (b : ℝ) / (2 : ℝ) ^ k.1 ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast hb)
          dsimp [gridPt]
          exact ⟨⟨by nlinarith [show (0 : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ k.1 by positivity, hr0],
              by nlinarith [hr0]⟩,
            ⟨by nlinarith [show (0 : ℝ) ≤ (b : ℝ) / (2 : ℝ) ^ k.1 by positivity, hr0],
              by nlinarith [hr0]⟩⟩
        have hu₁ := hbox p₁.1 p₁.2 hpar.1 hpar.2.1
        have hu₂ := hbox p₂.1 p₂.2 hpar.2.2.1 hpar.2.2.2
        have hm := dyadicParents_midpoint k.1 i.1 j.1
        have hmid_u : ((u₁.1 + u₂.1) / 2, (u₁.2 + u₂.2) / 2) =
            (-4 * r + 8 * r * (gridPt (k.1 + 1) i.1 j.1).1,
             -4 * r + 8 * r * (gridPt (k.1 + 1) i.1 j.1).2) := by
          ext <;> dsimp [u₁, u₂]
          · rw [← congrArg Prod.fst hm]; ring
          · rw [← congrArg Prod.snd hm]; ring
        have hcm := chart_midpoint_var_le hT hD_pos hc_pos hC_ub h_ub g hr0 hr16 h16r
          (p := u₁) (q := u₂) hu₁.1 hu₁.2 hu₂.1 hu₂.2
        rw [hmid_u] at hcm
        have hdist_u : (u₁.1 - u₂.1) ^ 2 + (u₁.2 - u₂.2) ^ 2 ≤
            64 * r ^ 2 * (8 * (1 / 4 : ℝ) ^ (k.1 + 1)) := by
          rw [show (u₁.1 - u₂.1) ^ 2 + (u₁.2 - u₂.2) ^ 2 = 64 * r ^ 2 *
              (((gridPt k.1 p₁.1 p₁.2).1 - (gridPt k.1 p₂.1 p₂.2).1) ^ 2 +
              ((gridPt k.1 p₁.1 p₁.2).2 - (gridPt k.1 p₂.1 p₂.2).2) ^ 2) by
            dsimp [u₁, u₂]; ring]
          exact mul_le_mul_of_nonneg_left (dyadicParents_dist_sq_le k.1 i.1 j.1) (by positivity)
        have hrhs : ((D + 19 * c) / 4) * (64 * r ^ 2 * (8 * (1 / 4 : ℝ) ^ (k.1 + 1))) =
            (Real.sqrt C₀ * r * (1 / 2 : ℝ) ^ (k.1 + 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC₀_pos.le, ← pow_mul, mul_comm (k.1 + 1) 2, pow_mul]
          norm_num; dsimp [C₀, dyadicC₀]; ring
        exact hcm.trans ((mul_le_mul_of_nonneg_left hdist_u (by positivity)).trans_eq hrhs)
  refine ⟨V, A, hA_rep, hvar, ?_⟩
  have hlog_cg_pos : 0 < -Real.log dyadicCg := neg_pos.mpr (Real.log_neg hcg_pos hcg_lt1)
  have hlog_ε : 1 ≤ |Real.log ε| := by
    have h1 := Real.log_le_log hε0 hε_exp; rw [Real.log_exp] at h1
    rw [abs_of_neg (by linarith)]; linarith
  have hε_lt1 : ε < 1 := lt_of_le_of_lt hε_exp (Real.exp_lt_one_iff.mpr (by norm_num))
  have hcorner_bd (col : Fin 2 × Fin 2) :
      0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh (Sum.inl col) / σ (Sum.inl col)} ∧
      -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh (Sum.inl col) / σ (Sum.inl col)}) ≤
        (-Real.log (dyadicCg / (4 * Real.sqrt D)) + 1) * |Real.log ε| :=
    smallBall_gaussianReal_neg_log_le hε0 hε_lt1 hlog_ε (by norm_num) (Real.one_le_sqrt.mpr hD1)
  obtain ⟨hk₀_lb, h4k₀_raw⟩ :=
    clog2_ceil_bounds (by positivity : 0 < 250 * Real.sqrt C₀ * (r / ε))
  have h4k₀_ub : (4 : ℝ) ^ k₀ ≤ 500000 * C₀ * r ^ 2 / ε ^ 2 + 32 := by
    refine h4k₀_raw.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hC₀_pos.le, div_pow]; ring
  let t_lvl : ℕ → ℝ := fun n ↦ δ n / (Real.sqrt C₀ * r * (1 / 2 : ℝ) ^ n)
  have hbase_ge10 : 10 ≤ (ε / (25 * Real.sqrt C₀ * r)) * (2 : ℝ) ^ k₀ := by
    have h1 := mul_le_mul_of_nonneg_left hk₀_lb (by positivity : 0 ≤ ε / (25 * Real.sqrt C₀ * r))
    rwa [show ε / (25 * Real.sqrt C₀ * r) * (250 * Real.sqrt C₀ * (r / ε)) = 10 by
      field_simp [hsC₀_pos.ne', hr0.ne', hε0.ne']; ring] at h1
  have ht_low (n : ℕ) (hn : n ≤ k₀) : (1 / 3 : ℝ) ^ (k₀ - n) ≤ t_lvl n := by
    dsimp [t_lvl, δ]; rw [show Int.natAbs ((n : ℤ) - (k₀ : ℤ)) = k₀ - n by omega]
    have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (k₀ - n) = (2 : ℝ) ^ k₀ := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    have hteq : (ε / 25) * (2 / 3 : ℝ) ^ (k₀ - n) / (Real.sqrt C₀ * r * (1 / 2 : ℝ) ^ n) =
        ((ε / (25 * Real.sqrt C₀ * r)) * (2 : ℝ) ^ k₀) * (1 / 3 : ℝ) ^ (k₀ - n) := by
      simp only [div_pow, one_div, inv_pow]
      field_simp [hsC₀_pos.ne', hr0.ne', hε0.ne']; rw [← hpow2]; ring
    rw [hteq]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have ht_hi (n : ℕ) (hn : k₀ < n) : 10 * (4 / 3 : ℝ) ^ (n - k₀) ≤ t_lvl n := by
    dsimp [t_lvl, δ]; rw [show Int.natAbs ((n : ℤ) - (k₀ : ℤ)) = n - k₀ by omega]
    have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (n - k₀) := by
      rw [← pow_add, Nat.add_sub_of_le hn.le]
    have hteq : (ε / 25) * (2 / 3 : ℝ) ^ (n - k₀) / (Real.sqrt C₀ * r * (1 / 2 : ℝ) ^ n) =
        ((ε / (25 * Real.sqrt C₀ * r)) * (2 : ℝ) ^ k₀) * (4 / 3 : ℝ) ^ (n - k₀) := by
      rw [one_div, inv_pow, hpow2, div_pow, show (4 / 3 : ℝ) = (2 * 2) / 3 by norm_num, div_pow,
        mul_pow]
      field_simp [hsC₀_pos.ne', hr0.ne', hε0.ne']
    rw [hteq]; exact mul_le_mul_of_nonneg_right hbase_ge10 (by positivity)
  have hd_pos_bd (n : ℕ) :
      0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n} ∧
      (n ≤ k₀ → -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n}) ≤
        (-Real.log dyadicCg) + ((k₀ - n : ℕ) : ℝ) * Real.log 3) := by
    by_cases hn : n ≤ k₀
    · have hp3 : (0 : ℝ) < (1 / 3 : ℝ) ^ (k₀ - n) := by positivity
      have hsb := small_ball_gaussianReal_zero_one_lower_all (hp3.le.trans (ht_low n hn))
      rw [← dyadicCg_eq] at hsb
      have hlow := (mul_le_mul_of_nonneg_left
        (le_min (pow_le_one₀ (by norm_num) (by norm_num)) (ht_low n hn)) hcg_pos.le).trans hsb
      refine ⟨lt_of_lt_of_le (mul_pos hcg_pos hp3) hlow, fun _ ↦ ?_⟩
      have hlog := Real.log_le_log (mul_pos hcg_pos hp3) hlow
      rw [Real.log_mul hcg_pos.ne' hp3.ne', Real.log_pow, one_div, Real.log_inv] at hlog
      linarith
    · exact ⟨(tail_gaussian_neg_log_le (ht_hi n (not_le.mp hn))).1, fun h ↦ absurd h hn⟩
  have hprod_pos : ∀ α : DyadicIdx K,
      0 < (gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh α / σ α} := by
    rintro (col | ⟨k, ⟨i, j⟩⟩); exacts [(hcorner_bd col).1, (hd_pos_bd (k.1 + 1)).1]
  have hsum_neg_log :
      ∑ α : DyadicIdx K, -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh α / σ α}) ≤
        A₀ * r ^ 2 / ε ^ 2 + B₀ * |Real.log ε| := by
    rw [Fintype.sum_sum_type]
    have hcorners : ∑ col : Fin 2 × Fin 2, -Real.log
        ((gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh (Sum.inl col) / σ (Sum.inl col)}) ≤
        4 * (-Real.log (dyadicCg / (4 * Real.sqrt D)) + 1) * |Real.log ε| :=
      (Finset.sum_le_sum fun col _ ↦ (hcorner_bd col).2).trans_eq (by
        simp [Finset.sum_const, nsmul_eq_mul]; ring)
    have hdyadic_split : ∑ p : Σ k : Fin K, Fin (2 ^ (k.1 + 1) + 1) × Fin (2 ^ (k.1 + 1) + 1),
        -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh (Sum.inr p) / σ (Sum.inr p)}) ≤
        ∑ n ∈ Finset.Icc 1 K, 4 * (4 : ℝ) ^ n *
          (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n})) := by
      rw [Fintype.sum_sigma]
      have hcard_le (n : ℕ) : (((2 ^ n + 1) * (2 ^ n + 1) : ℕ) : ℝ) ≤ 4 * (4 : ℝ) ^ n := by
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 zero_lt_two
        have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        nlinarith
      have hIcc_eq : ∑ k : Fin K, ∑ _p : Fin (2 ^ (k.1 + 1) + 1) × Fin (2 ^ (k.1 + 1) + 1),
          -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl (k.1 + 1)}) =
          ∑ n ∈ Finset.Icc 1 K, (((2 ^ n + 1) * (2 ^ n + 1) : ℕ) : ℝ) *
            (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n})) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        exact Finset.sum_bij (fun k _ ↦ k.1 + 1)
          (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun n hn ↦ ⟨⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩, Finset.mem_univ _,
            by dsimp only; have := Finset.mem_Icc.mp hn; omega⟩) (fun _ _ ↦ rfl)
      rw [show (∑ k : Fin K, ∑ p : Fin (2 ^ (k.1 + 1) + 1) × Fin (2 ^ (k.1 + 1) + 1),
          -Real.log ((gaussianReal 0 1).real
            {z : ℝ | |z| ≤ thresh (Sum.inr ⟨k, p⟩) / σ (Sum.inr ⟨k, p⟩)})) =
          ∑ k : Fin K, ∑ _p : Fin (2 ^ (k.1 + 1) + 1) × Fin (2 ^ (k.1 + 1) + 1),
            -Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl (k.1 + 1)}) from rfl,
        hIcc_eq]
      refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hcard_le n)
        (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)))
    have hdyadic_sum : ∑ n ∈ Finset.Icc 1 K, 4 * (4 : ℝ) ^ n *
        (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n})) ≤
        dyadicLlow * (4 : ℝ) ^ k₀ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun n : ℕ ↦ n ≤ k₀)]
      have hlow_part : ∑ n ∈ (Finset.Icc 1 K).filter (fun n : ℕ ↦ n ≤ k₀), 4 * (4 : ℝ) ^ n *
          (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n})) ≤
          4 * ((4 : ℝ) ^ k₀ * (2 * (-Real.log dyadicCg) + Real.log 3)) := by
        have h1 : ∑ n ∈ (Finset.Icc 1 K).filter (fun n : ℕ ↦ n ≤ k₀), 4 * (4 : ℝ) ^ n *
            (-Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ t_lvl n})) ≤
            4 * ∑ n ∈ (Finset.Icc 1 K).filter (fun n : ℕ ↦ n ≤ k₀),
              (4 : ℝ) ^ n * ((-Real.log dyadicCg) + ((k₀ - n : ℕ) : ℝ) * Real.log 3) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hd_pos_bd n).2 (Finset.mem_filter.mp hn).2) (by positivity)) zero_le_four
        exact h1.trans (mul_le_mul_of_nonneg_left
          (sum_dyadic_low_le k₀ K hlog_cg_pos.le (Real.log_pos (by norm_num)).le) zero_le_four)
      have hhi_part := sum_dyadic_high_le k₀ K ht_hi
      have hsum_eq : 4 * ((4 : ℝ) ^ k₀ * (2 * (-Real.log dyadicCg) + Real.log 3)) + (4 : ℝ) ^ k₀ =
          dyadicLlow * (4 : ℝ) ^ k₀ := by dsimp [dyadicLlow]; ring
      linarith
    have hL_4k₀ : dyadicLlow * (4 : ℝ) ^ k₀ ≤
        A₀ * r ^ 2 / ε ^ 2 + 32 * dyadicLlow * |Real.log ε| := by
      have h1 := mul_le_mul_of_nonneg_left h4k₀_ub hL_low_pos.le
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ 32 * dyadicLlow) hlog_ε
      have h3 : dyadicLlow * (500000 * C₀ * r ^ 2 / ε ^ 2 + 32) =
          A₀ * r ^ 2 / ε ^ 2 + 32 * dyadicLlow := by dsimp [A₀, dyadicA₀]; ring
      linarith
    have hB_eq : 4 * (-Real.log (dyadicCg / (4 * Real.sqrt D)) + 1) * |Real.log ε| +
        32 * dyadicLlow * |Real.log ε| = B₀ * |Real.log ε| := by dsimp [B₀, dyadicB₀]; ring
    linarith
  rw [show (∏ α : DyadicIdx K, (gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh α / σ α}) =
      Real.exp (∑ α : DyadicIdx K,
        Real.log ((gaussianReal 0 1).real {z : ℝ | |z| ≤ thresh α / σ α})) by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun α _ ↦ (Real.exp_log (hprod_pos α)).symm]
  have hneg_eq : -(A₀ * r ^ 2 / ε ^ 2 + B₀ * |Real.log ε|) =
      -A₀ * r ^ 2 / ε ^ 2 - B₀ * |Real.log ε| := by ring
  rw [Finset.sum_neg_distrib] at hsum_neg_log
  exact Real.exp_le_exp.mpr (by linarith)

private lemma measureReal_ge_of_antitone_iInter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {S : Set Ω} {p : ℝ}
    (hE_meas : ∀ K, MeasurableSet (E K)) (hE_anti : Antitone E)
    (hE_lb : ∀ K, p ≤ P.real (E K)) (hsub : (⋂ K, E K) ⊆ S) : p ≤ P.real S := by
  have htend := MeasureTheory.tendsto_measure_iInter_atTop
    (fun K ↦ (hE_meas K).nullMeasurableSet) hE_anti ⟨0, measure_ne_top P _⟩
  have htend_real : Tendsto (fun K ↦ P.real (E K)) atTop (𝓝 (P.real (⋂ K, E K))) := by
    simpa only [Measure.real_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend
  exact (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_real hE_lb).trans
    (measureReal_mono hsub)

private lemma dyadic_grid_le_of_iInter_events {Ω : Type*} (T : Sphere2 → Ω → ℝ)
    (Φ : ℝ × ℝ → Sphere2) (y : Sphere2) {ε : ℝ} (δ : ℕ → ℝ)
    (hδ_pos : ∀ k, 0 ≤ δ k) (hδ_sum : ∀ k, ∑ m ∈ Finset.range k, δ (m + 1) ≤ ε / 5)
    {ω : Ω} (hω : ∀ K : ℕ, (∀ col : Fin 2 × Fin 2,
        |dyadicFieldVar T Φ y K (Sum.inl col) ω| ≤ ε / 4) ∧
      ∀ (k : Fin K) (i j : Fin (2 ^ (k.1 + 1) + 1)),
        |dyadicFieldVar T Φ y K (Sum.inr ⟨k, (i, j)⟩) ω| ≤ δ (k.1 + 1)) :
    ∀ k i j : ℕ, i ≤ 2 ^ k → j ≤ 2 ^ k → |T (Φ (gridPt k i j)) ω - T y ω| ≤ (9 / 20) * ε :=
  fun k i j hi hj ↦
    (dyadic_reconstruction T Φ y k hδ_pos (hω k).1 (hω k).2 k le_rfl i j hi hj).trans
      (by linarith [hδ_sum k])

/-- Sharp critical-regime small-ball lower bound for small radii: there exist $r_0 \in (0, 1/16)$,
$A > 0$, $B > 0$, and $\varepsilon_1 \in (0, 1/2)$ such that for every $x \in \mathbb{S}^2$,
$r \in (0, r_0)$, and $\varepsilon \in (0, \varepsilon_1)$,
$\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A r^2 / \varepsilon^2 - B |\ln \varepsilon|)$. -/
theorem smallBall_lower_bound_no_log_small_radius
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) (1 / 16), ∃ A > 0, ∃ B > 0, ∃ ε₁ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ (x : Sphere2) {r ε : ℝ}, r ∈ Set.Ioo 0 r₀ → ε ∈ Set.Ioo 0 ε₁ →
        Real.exp (-A * r ^ 2 / ε ^ 2 - B * |Real.log ε|) ≤ P.real {ω | ballSup T x r ω < ε} := by
  classical
  rcases hC with ⟨c, hc1, hC_b⟩
  obtain ⟨D, hD1, ε_cov, hε_cov, hequiv⟩ := canonicalMetric_equiv_rho hT ⟨c, hc1, hC_b⟩
  obtain ⟨hr₀_mem, _, _, _, hr_props⟩ := chart_small_radius_props hε_cov.1
  obtain ⟨_, _, hA_pos, hB_pos⟩ := dyadic_consts_pos hD1 hc1
  have hexp1_lt_half : Real.exp (-1) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two]; exact h1
  refine ⟨_, hr₀_mem, dyadicA₀ D c, hA_pos, dyadicB₀ D, hB_pos, Real.exp (-1),
    ⟨Real.exp_pos _, hexp1_lt_half⟩, fun x r ε hr hε ↦ ?_⟩
  obtain ⟨hr16, h4r, h16r⟩ := hr_props hr
  obtain ⟨g, hg⟩ := exists_so3_smul_northPole_eq x
  let Φ : ℝ × ℝ → Sphere2 :=
    fun p ↦ g • northChart (-4 * r + 8 * r * p.1, -4 * r + 8 * r * p.2)
  let k₀ : ℕ := Nat.clog 2 (Nat.ceil (250 * Real.sqrt (dyadicC₀ D c) * (r / ε)) + 1)
  let δ : ℕ → ℝ := fun k ↦ (ε / 25) * (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ))
  let thresh : ∀ K : ℕ, DyadicIdx K → ℝ :=
    fun _ ↦ Sum.elim (fun _ ↦ ε / 4) (fun p ↦ δ (p.1.1 + 1))
  let E : ℕ → Set Ω := fun K ↦ {ω | ∀ α : DyadicIdx K, |dyadicFieldVar T Φ x K α ω| ≤ thresh K α}
  have hsys (K : ℕ) := dyadic_ball_system_data hT hD1 hc1 (fun ℓ hℓ ↦ (hC_b ℓ hℓ).2)
    (fun y z h ↦ (hequiv y z h).2) x g hg hr.1 hr16 h16r h4r hε.1 hε.2.le K
  have hE_meas (K : ℕ) : MeasurableSet (E K) := by
    obtain ⟨V, A_mat, hA_rep, _, _⟩ := hsys K
    have hY_m (α : DyadicIdx K) : Measurable (dyadicFieldVar T Φ x K α) := by
      rw [show dyadicFieldVar T Φ x K α = fun ω ↦ ∑ v : V, A_mat α v * T v.1 ω from
        funext (hA_rep α)]
      exact Finset.measurable_sum _ fun v _ ↦ (hT.measurable v.1).const_mul _
    rw [show E K = ⋂ α : DyadicIdx K, {ω | |dyadicFieldVar T Φ x K α ω| ≤ thresh K α} by
      ext ω; simp [E]]
    exact MeasurableSet.iInter fun α ↦ measurableSet_le (hY_m α).norm measurable_const
  have hE_anti : Antitone E := fun K₁ K₂ hK ω hω ↦ by
    rintro (col | ⟨k, p⟩)
    · exact hω (Sum.inl col)
    · exact hω (Sum.inr ⟨⟨k.1, lt_of_lt_of_le k.2 hK⟩, p⟩)
  have hE_lb (K : ℕ) : Real.exp (-dyadicA₀ D c * r ^ 2 / ε ^ 2 - dyadicB₀ D * |Real.log ε|) ≤
      P.real (E K) := by
    obtain ⟨V, A_mat, hA_rep, hvar, hprod⟩ := hsys K
    exact hprod.trans (sidak_linear_gaussian_fintype hT V A_mat hA_rep _ (fun α ↦ (hvar α).1)
      (fun α ↦ (hvar α).2.2) (thresh K) (fun α ↦ (hvar α).2.1))
  have hsub : (⋂ K, E K) ⊆ {ω | ballSup T x r ω < ε} := fun ω hω ↦ by
    have hω' := Set.mem_iInter.mp hω
    have hgrid := dyadic_grid_le_of_iInter_events T Φ x (ε := ε) δ
      (fun _ ↦ by have := hε.1; dsimp [δ]; positivity)
      (fun k ↦ dyadic_delta_sum_le k₀ k hε.1.le)
      fun K ↦ ⟨fun col ↦ hω' K (Sum.inl col), fun k i j ↦ hω' K (Sum.inr ⟨k, (i, j)⟩)⟩
    exact ballSup_lt_of_closedBall_le T hr.1 (hT.continuous_paths ω)
      (ball_bound_of_dyadic_grid hT x g hg hr.1 hr16 hgrid) (by linarith [hε.1])
  exact measureReal_ge_of_antitone_iInter hE_meas hE_anti hE_lb hsub

/-! ### 4. Global Lower Bound, Zero Small-Deviation Rate, Refutations, and Section 4 Ratio -/

private lemma sum_subset_ite_eq {V₁ V₂ : Finset Sphere2} (hsub : V₁ ⊆ V₂) (f : V₁ → ℝ)
    (g : Sphere2 → ℝ) :
    (∑ v : V₂, (if hv : v.1 ∈ V₁ then f ⟨v.1, hv⟩ else 0) * g v.1) = ∑ v : V₁, f v * g v.1 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : V₂ ↦ w.1 ∈ V₁),
    Finset.sum_eq_zero (s := Finset.filter (fun w : V₂ ↦ ¬ w.1 ∈ V₁) Finset.univ)
      fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2], add_zero]
  exact (Finset.sum_bij (fun (v : V₁) _ ↦ (⟨v.1, hsub v.2⟩ : V₂))
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : V₂ → Sphere2) h))
    (fun w hw ↦ ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
    (fun v _ ↦ by dsimp; simp [v.2])).symm

/-- Fixed-radius Faber--Schauder small-ball lower bound for all $x \in \mathbb{S}^2$ and all
$r > 0$: there exist $A > 0$, $B > 0$, and $\varepsilon_1 \in (0, 1/2)$ such that
$\mathbb{P}(M_r(x) < \varepsilon) \ge \exp(-A / \varepsilon^2 - B |\ln \varepsilon|)$ for all
$\varepsilon \in (0, \varepsilon_1)$. -/
theorem smallBall_lower_bound_no_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x : Sphere2) {r : ℝ} (hr : 0 < r) :
    ∃ A > 0, ∃ B > 0, ∃ ε₁ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ioo 0 ε₁,
        Real.exp (-A / ε ^ 2 - B * |Real.log ε|) ≤ P.real {ω | ballSup T x r ω < ε} := by
  classical
  rcases hC with ⟨c, hc1, hC_b⟩
  obtain ⟨D, hD1, ε_cov, hε_cov, hequiv⟩ := canonicalMetric_equiv_rho hT ⟨c, hc1, hC_b⟩
  let r_sm : ℝ := min (1 / 32) (min (ε_cov / 8) (Real.sqrt (ε_cov / 32)))
  obtain ⟨hr_sm_mem, hr_sm16, h4r_sm, h16r_sm, _⟩ := chart_small_radius_props hε_cov.1
  have hr_sm_pos : 0 < r_sm := hr_sm_mem.1
  obtain ⟨F, hF_cov⟩ := (isCompact_closedGeodesicBall x r).elim_finite_subcover
    (fun y : Sphere2 ↦ geodesicBall y r_sm) (fun y ↦ isOpen_geodesicBall y r_sm)
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by simp [hr_sm_pos]⟩
  have hF_ne : F.Nonempty :=
    let ⟨y, hyF, _⟩ := Set.mem_iUnion₂.mp (hF_cov (by simp [hr.le] : x ∈ closedGeodesicBall x r))
    ⟨y, hyF⟩
  have hF_card_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF_ne)
  choose g hg using fun y : F ↦ exists_so3_smul_northPole_eq y.1
  let σ2 : ℝ := ∑' ℓ : ℕ, C ℓ * ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi))
  have hσ2_nn : 0 ≤ σ2 := tsum_nonneg fun ℓ ↦ mul_nonneg (hT.spectrum_nonneg ℓ) (by positivity)
  let σ_ctr : ℝ := Real.sqrt (4 * σ2 + 1)
  have hσ_ctr_ge1 : 1 ≤ σ_ctr := Real.one_le_sqrt.mpr (by linarith)
  have hvar_ctr (y : Sphere2) : ∫ ω, (T y ω - T x ω) ^ 2 ∂P ≤ σ_ctr ^ 2 := by
    have hself (z : Sphere2) : ∫ ω, T z ω * T z ω ∂P = σ2 := by
      have hz1 : @inner ℝ _ _ z.1 z.1 = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2, one_pow]
      rw [hT.covariance_eq z z, hz1]
      simp_rw [Polynomial.legendre_eval_one, mul_one]
      rfl
    have hyy : Integrable (fun ω ↦ T y ω * T y ω) P :=
      (hT.memLp_two y).integrable_mul (hT.memLp_two y)
    have hxx : Integrable (fun ω ↦ T x ω * T x ω) P :=
      (hT.memLp_two x).integrable_mul (hT.memLp_two x)
    have hsq : Integrable (fun ω ↦ (T y ω - T x ω) ^ 2) P :=
      ((hT.memLp_two y).sub (hT.memLp_two x)).integrable_sq
    have hsum : Integrable (fun ω ↦ 2 * (T y ω * T y ω) + 2 * (T x ω * T x ω)) P :=
      (hyy.const_mul 2).add (hxx.const_mul 2)
    have hmono := integral_mono hsq hsum fun ω ↦ by
      nlinarith [sq_nonneg (T y ω + T x ω)]
    rw [show ∫ ω, (2 * (T y ω * T y ω) + 2 * (T x ω * T x ω)) ∂P =
        ∫ ω, (2 * (T y ω * T y ω)) ∂P + ∫ ω, (2 * (T x ω * T x ω)) ∂P from
      integral_add (hyy.const_mul 2) (hxx.const_mul 2),
      integral_const_mul, integral_const_mul, hself y, hself x] at hmono
    rw [Real.sq_sqrt (by linarith)]; exact hmono.trans (by linarith)
  obtain ⟨hcg_pos, _⟩ := dyadicCg_bounds
  obtain ⟨_, hC₀_pos, hA₀_pos, hB₀_pos⟩ := dyadic_consts_pos hD1 hc1
  let B_ctr : ℝ := -Real.log (dyadicCg / (2 * σ_ctr)) + 1
  have hB_ctr_pos : 0 < B_ctr := by
    have hl1 : dyadicCg / (2 * σ_ctr) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [B_ctr]; linarith [neg_nonneg.mpr (Real.log_nonpos (by positivity) hl1)]
  let A_tot : ℝ := 4 * (F.card : ℝ) * dyadicA₀ D c * r_sm ^ 2
  let B_tot : ℝ := (F.card : ℝ) * (B_ctr + 2 * dyadicB₀ D)
  have hexp2_lt : Real.exp (-2) < 1 / 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 1) zero_lt_two]; exact h1
    exact (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)).trans h2
  refine ⟨A_tot, by positivity, B_tot, by positivity, Real.exp (-2), ⟨Real.exp_pos _, hexp2_lt⟩,
    fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε_half : ε / 2 ≤ Real.exp (-1) := by
    have : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num); linarith [hε.2]
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε.2 hexp2_lt.le |>.trans (by norm_num)
  have hlog_ε_ge2 : 2 ≤ |Real.log ε| := by
    have h1 := Real.log_le_log hε0 hε.2.le; rw [Real.log_exp] at h1
    rw [abs_of_neg (Real.log_neg hε0 hε_lt1)]; linarith
  have hlog_half_le : |Real.log (ε / 2)| ≤ 2 * |Real.log ε| := by
    rw [abs_of_neg (Real.log_neg (div_pos hε0 zero_lt_two) (by linarith)),
      Real.log_div hε0.ne' two_ne_zero, abs_of_neg (Real.log_neg hε0 hε_lt1)]
    have hlog2 := (Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp one_ne_zero] :
      (2 : ℝ) < Real.exp 1)).le; rw [Real.log_exp] at hlog2
    rw [abs_of_neg (Real.log_neg hε0 hε_lt1)] at hlog_ε_ge2; linarith
  let Φ : F → ℝ × ℝ → Sphere2 :=
    fun y p ↦ g y • northChart (-4 * r_sm + 8 * r_sm * p.1, -4 * r_sm + 8 * r_sm * p.2)
  let k₀ : ℕ := Nat.clog 2 (Nat.ceil (250 * Real.sqrt (dyadicC₀ D c) * (r_sm / (ε / 2))) + 1)
  let δ : ℕ → ℝ := fun k ↦ ((ε / 2) / 25) * (2 / 3 : ℝ) ^ Int.natAbs ((k : ℤ) - (k₀ : ℤ))
  let thresh_d : ∀ K : ℕ, DyadicIdx K → ℝ :=
    fun _ ↦ Sum.elim (fun _ ↦ (ε / 2) / 4) (fun p ↦ δ (p.1.1 + 1))
  let Y_tot : ∀ K : ℕ, F ⊕ (F × DyadicIdx K) → Ω → ℝ := fun K ↦
    Sum.elim (fun y ω ↦ T y.1 ω - T x ω) (fun p ω ↦ dyadicFieldVar T (Φ p.1) p.1.1 K p.2 ω)
  let c_tot : ∀ K : ℕ, F ⊕ (F × DyadicIdx K) → ℝ := fun K ↦
    Sum.elim (fun _ ↦ ε / 2) (fun p ↦ thresh_d K p.2)
  let E : ℕ → Set Ω := fun K ↦ {ω | ∀ i : F ⊕ (F × DyadicIdx K), |Y_tot K i ω| ≤ c_tot K i}
  have hsys_all (K : ℕ) (y : F) := dyadic_ball_system_data hT hD1 hc1
    (fun ℓ hℓ ↦ (hC_b ℓ hℓ).2) (fun a b h ↦ (hequiv a b h).2) y.1 (g y) (hg y)
    hr_sm_pos hr_sm16 h16r_sm h4r_sm (div_pos hε0 zero_lt_two) hε_half K
  have hE_meas (K : ℕ) : MeasurableSet (E K) := by
    have hY_m : ∀ i : F ⊕ (F × DyadicIdx K), Measurable (Y_tot K i) := by
      rintro (y | ⟨y, α⟩)
      · exact (hT.measurable y.1).sub (hT.measurable x)
      · obtain ⟨Vy, Ay, hAy, _⟩ := hsys_all K y
        rw [show Y_tot K (Sum.inr (y, α)) = fun ω ↦ ∑ v : Vy, Ay α v * T v.1 ω from
          funext (hAy α)]
        exact Finset.measurable_sum _ fun v _ ↦ (hT.measurable v.1).const_mul _
    exact (show E K = ⋂ i, {ω | |Y_tot K i ω| ≤ c_tot K i} by ext ω; simp [E]) ▸
      MeasurableSet.iInter fun i ↦ measurableSet_le (hY_m i).norm measurable_const
  have hE_anti : Antitone E := fun K₁ K₂ hK ω hω ↦ by
    rintro (y | ⟨y, col | ⟨k, p⟩⟩)
    · exact hω (Sum.inl y)
    · exact hω (Sum.inr (y, Sum.inl col))
    · exact hω (Sum.inr (y, Sum.inr ⟨⟨k.1, lt_of_lt_of_le k.2 hK⟩, p⟩))
  have hE_lb (K : ℕ) : Real.exp (-A_tot / ε ^ 2 - B_tot * |Real.log ε|) ≤ P.real (E K) := by
    choose Vy Ay hAy_rep hAy_var hAy_prod using hsys_all K
    let V_all : Finset Sphere2 := insert x (F ∪ Finset.univ.biUnion Vy)
    have hxV : x ∈ V_all := Finset.mem_insert_self _ _
    have hFV (y : F) : y.1 ∈ V_all := Finset.mem_insert_of_mem (Finset.mem_union_left _ y.2)
    have hVy_sub (y : F) : Vy y ⊆ V_all := fun z hz ↦ Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, hz⟩))
    let A_tot_m : F ⊕ (F × DyadicIdx K) → V_all → ℝ
      | Sum.inl y, v => (if v.1 = y.1 then 1 else 0) - (if v.1 = x then 1 else 0)
      | Sum.inr (y, α), v => if hv : v.1 ∈ Vy y then Ay y α ⟨v.1, hv⟩ else 0
    have hrep : ∀ i ω, Y_tot K i ω = ∑ v : V_all, A_tot_m i v * T v.1 ω := by
      rintro (y | ⟨y, α⟩) ω
      · simp only [Y_tot, Sum.elim_inl, A_tot_m, sub_mul, Finset.sum_sub_distrib]
        rw [sum_ite_val_mul V_all (hFV y) 1 (T · ω), sum_ite_val_mul V_all hxV 1 (T · ω),
          one_mul, one_mul]
      · simp only [Y_tot, Sum.elim_inr, A_tot_m]; rw [hAy_rep y α ω]
        exact (sum_subset_ite_eq (hVy_sub y) (Ay y α) (fun z ↦ T z ω)).symm
    let σ_d : DyadicIdx K → ℝ := Sum.elim (fun _ ↦ Real.sqrt D)
      (fun p ↦ Real.sqrt (dyadicC₀ D c) * r_sm * (1 / 2 : ℝ) ^ (p.1.1 + 1))
    let σ_tot : F ⊕ (F × DyadicIdx K) → ℝ := Sum.elim (fun _ ↦ σ_ctr) (fun p ↦ σ_d p.2)
    have hσ_pos : ∀ i, 0 < σ_tot i := by
      rintro (y | ⟨y, α⟩); exacts [lt_of_lt_of_le zero_lt_one hσ_ctr_ge1, (hAy_var y α).1]
    have hc_nn : ∀ i, 0 ≤ c_tot K i := by
      rintro (y | ⟨y, α⟩); exacts [by dsimp [c_tot]; linarith, (hAy_var y α).2.1]
    have hvar_all : ∀ i, ∫ ω, Y_tot K i ω ^ 2 ∂P ≤ σ_tot i ^ 2 := by
      rintro (y | ⟨y, α⟩); exacts [hvar_ctr y.1, (hAy_var y α).2.2]
    have hsidak :=
      sidak_linear_gaussian_fintype hT V_all A_tot_m hrep σ_tot hσ_pos hvar_all (c_tot K) hc_nn
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type] at hsidak
    have hctr_term (y : F) : Real.exp (-B_ctr * |Real.log ε|) ≤
        (gaussianReal 0 1).real {z : ℝ | |z| ≤ c_tot K (Sum.inl y) / σ_tot (Sum.inl y)} := by
      have h := smallBall_gaussianReal_neg_log_le (d := 2) hε0 hε_lt1 (by linarith)
        (by norm_num) hσ_ctr_ge1
      change Real.exp (-B_ctr * |Real.log ε|) ≤
        (gaussianReal 0 1).real {z : ℝ | |z| ≤ (ε / 2) / σ_ctr}
      exact (Real.exp_le_exp.mpr (by dsimp [B_ctr]; linarith [h.2])).trans_eq (Real.exp_log h.1)
    have hdy_term (y : F) :
        Real.exp (-(dyadicA₀ D c * r_sm ^ 2 / (ε / 2) ^ 2 + 2 * dyadicB₀ D * |Real.log ε|)) ≤
          ∏ α : DyadicIdx K, (gaussianReal 0 1).real
            {z : ℝ | |z| ≤ c_tot K (Sum.inr (y, α)) / σ_tot (Sum.inr (y, α))} := by
      refine (Real.exp_le_exp.mpr ?_).trans (hAy_prod y)
      rw [show -(dyadicA₀ D c * r_sm ^ 2 / (ε / 2) ^ 2 + 2 * dyadicB₀ D * |Real.log ε|) =
        -dyadicA₀ D c * r_sm ^ 2 / (ε / 2) ^ 2 - 2 * dyadicB₀ D * |Real.log ε| by ring]
      nlinarith [hB₀_pos.le, hlog_half_le]
    have hprod_ctr := Finset.prod_le_prod₀ (s := (Finset.univ : Finset F))
      (fun _ _ ↦ (Real.exp_pos _).le) fun y _ ↦ hctr_term y
    have hprod_dy := Finset.prod_le_prod₀ (s := (Finset.univ : Finset F))
      (fun _ _ ↦ (Real.exp_pos _).le) fun y _ ↦ hdy_term y
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hprod_ctr hprod_dy
    rw [show Real.exp (-A_tot / ε ^ 2 - B_tot * |Real.log ε|) =
        Real.exp (-B_ctr * |Real.log ε|) ^ F.card *
        Real.exp (-(dyadicA₀ D c * r_sm ^ 2 / (ε / 2) ^ 2 + 2 * dyadicB₀ D * |Real.log ε|)) ^
          F.card by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; dsimp [A_tot, B_tot]; field_simp [hε0.ne']; ring]
    exact (mul_le_mul hprod_ctr hprod_dy (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)).trans hsidak
  have hsub : (⋂ K, E K) ⊆ {ω | ballSup T x r ω < ε} := fun ω hω ↦ by
    have hω' := Set.mem_iInter.mp hω
    refine ballSup_lt_of_closedBall_le T hr (hT.continuous_paths ω)
      (M := (3 / 4 : ℝ) * ε) (fun z hz ↦ ?_) (by linarith)
    obtain ⟨y, hyF, hyz⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
    have hgrid := dyadic_grid_le_of_iInter_events T (Φ ⟨y, hyF⟩) y (ε := ε / 2) δ
      (fun _ ↦ by dsimp [δ]; positivity)
      (fun k ↦ dyadic_delta_sum_le k₀ k (div_nonneg hε0.le zero_le_two))
      fun K ↦ ⟨fun col ↦ hω' K (Sum.inr (⟨y, hyF⟩, Sum.inl col)),
        fun k i j ↦ hω' K (Sum.inr (⟨y, hyF⟩, Sum.inr ⟨k, (i, j)⟩))⟩
    have hzy_bd := (ball_bound_of_dyadic_grid hT y (g ⟨y, hyF⟩) (hg ⟨y, hyF⟩)
      hr_sm_pos hr_sm16 hgrid z (mem_closedGeodesicBall.mpr (mem_geodesicBall.mp hyz).le))
    have hctr : |T y ω - T x ω| ≤ ε / 2 := by simpa [Y_tot, c_tot] using hω' 0 (Sum.inl ⟨y, hyF⟩)
    exact (abs_sub_le (T z ω) (T y ω) (T x ω)).trans (by linarith)
  exact measureReal_ge_of_antitone_iInter hE_meas hE_anti hE_lb hsub

/-- Zero critical-regime small-deviation rate: for every isotropic spherical Gaussian field $T$
satisfying the critical $\ell^{-4}$ angular power spectrum decay condition, every
$x \in \mathbb{S}^2$, and every fixed radius $r > 0$,
$\lim_{\varepsilon \to 0^+} -\varepsilon^2 |\ln \varepsilon|^{-1}
\ln \mathbb{P}(M_r(x) < \varepsilon) = 0$. -/
theorem tendsto_small_deviation_rate_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x : Sphere2) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun ε : ℝ ↦ -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x r ω < ε}))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨A, _, B, _, ε₁, hε₁, hlb⟩ := smallBall_lower_bound_no_log hT hC x hr
  have hlog_inv : Tendsto (fun ε : ℝ ↦ |Real.log ε|⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_abs_atBot_atTop.comp
      (Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)))
  have hub_lim : Tendsto (fun ε : ℝ ↦ A * |Real.log ε|⁻¹ + B * ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hlog_inv).add (tendsto_const_nhds.mul
      ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₁.1] with ε hε
    have hp_pos := lt_of_lt_of_le (Real.exp_pos _) (hlb ε hε)
    have hlog_np := Real.log_nonpos hp_pos.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [show -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x r ω < ε}) =
      (ε ^ 2 * |Real.log ε|⁻¹) * (-Real.log (P.real {ω | ballSup T x r ω < ε})) by ring]
    exact mul_nonneg (by positivity) (neg_nonneg.mpr hlog_np)
  · filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁.1 (Real.exp_pos (-1)))] with ε hε
    have hε_sub : ε ∈ Set.Ioo 0 ε₁ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_sub.2 hε₁.2.le |>.trans (by norm_num)
    have hlog_lb : -A / ε ^ 2 - B * |Real.log ε| ≤
        Real.log (P.real {ω | ballSup T x r ω < ε}) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (hlb ε hε_sub); rwa [Real.log_exp] at h1
    have hlog_ne : |Real.log ε| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hε.1 hε_lt1).ne
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog_lb)
      (by positivity : 0 ≤ ε ^ 2 * |Real.log ε|⁻¹)
    rw [show ε ^ 2 * |Real.log ε|⁻¹ * -(-A / ε ^ 2 - B * |Real.log ε|) =
        A * |Real.log ε|⁻¹ + B * ε ^ 2 by field_simp [hε.1.ne', hlog_ne]; ring] at hmul
    simpa [mul_assoc, neg_mul] using hmul

/-- **Refutation of Proposition 3.1(ii)** (`\label{prop.weak.SD}`,
`\eqref{eqn.small.ball.upper.bound}`, `Final_Paper.tex:301-306`): under
`IsotropicSphericalGaussianField P T C` and `HasCriticalPowerSpectrum C` alone, no upper bound
$\mathbb{P}(M_r(x) < \varepsilon) \le \exp(-A_2 \psi(r, \varepsilon))$ with $A_2 > 0$ can hold
as $\varepsilon \to 0^+$, even for a fixed sphere point $x$ and fixed radius $r > 0$. -/
theorem not_prop_weak_SD_part_ii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x : Sphere2) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ A₂ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      P.real {ω | ballSup T x r ω < ε} ≤ Real.exp (-A₂ * psi r ε) := by
  rintro ⟨A₂, hA₂, ε₀, hε₀, hub⟩
  obtain ⟨A, _, B, _, ε₁, hε₁, hlb⟩ := smallBall_lower_bound_no_log hT hC x hr
  have hlt_ev := (tendsto_small_deviation_rate_eq_zero hT hC x hr).eventually
    (gt_mem_nhds (by positivity : 0 < r ^ 2 * A₂))
  obtain ⟨ε, hlt, hε⟩ := (hlt_ev.and
    (Ioo_mem_nhdsGT (lt_min hε₀ (lt_min hε₁.1 (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  have hε₀_mem : ε ∈ Set.Ioo 0 ε₀ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε₁_mem : ε ∈ Set.Ioo 0 ε₁ :=
    ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_ub : Real.log (P.real {ω | ballSup T x r ω < ε}) ≤ -A₂ * psi r ε := by
    have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (hlb ε hε₁_mem)) (hub ε hε₀_mem)
    rwa [Real.log_exp] at h1
  have hlog_ne : |Real.log ε| ≠ 0 := abs_ne_zero.mpr (Real.log_neg hε.1 (by linarith)).ne
  have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog_ub)
    (by positivity : 0 ≤ ε ^ 2 * |Real.log ε|⁻¹)
  rw [psi_eq_mul, show ε ^ 2 * |Real.log ε|⁻¹ * -(-A₂ * (r ^ 2 * |Real.log ε| / ε ^ 2)) =
      r ^ 2 * A₂ by field_simp [hε.1.ne', hlog_ne]] at hmul
  linarith

/-- **Refutation of Theorem 2.4** (`\label{thm.main.new}`, `\eqref{eqn.small.deviations}`,
`Final_Paper.tex:267-275`): under `IsotropicSphericalGaussianField P T C` and
`HasCriticalPowerSpectrum C`, the small-deviation limit vanishes for every fixed radius $r > 0$,
and hence cannot equal $r^2 p^2$ for any $p > 0$. -/
theorem not_thm_main_new_small_deviations
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Sphere2 → Ω → ℝ} {C : ℕ → ℝ}
    (hT : IsotropicSphericalGaussianField P T C) (hC : HasCriticalPowerSpectrum C)
    (x : Sphere2) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ p > 0, Filter.Tendsto
      (fun ε : ℝ ↦ -ε ^ 2 * |Real.log ε|⁻¹ * Real.log (P.real {ω | ballSup T x r ω < ε}))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (r ^ 2 * p ^ 2)) := by
  rintro ⟨p, hp, hlim⟩
  have heq : r ^ 2 * p ^ 2 = 0 :=
    tendsto_nhds_unique hlim (tendsto_small_deviation_rate_eq_zero hT hC x hr)
  nlinarith [sq_pos_of_pos hr, sq_pos_of_pos hp]

/-- The Section 4 (`Final_Paper.tex:629-652`) threshold radius sequence
$s_n = \exp(-|\ln r_n|^{1/4})$ paired with the Chung sequence $r_n$. -/
@[expose] def sec4Radius (n : ℕ) : ℝ :=
  Real.exp (-|Real.log (chungSeqRadius n)| ^ (1 / 4 : ℝ))

/-- Definitional unfolding of `sec4Radius`. -/
theorem sec4Radius_def (n : ℕ) :
    sec4Radius n = Real.exp (-|Real.log (chungSeqRadius n)| ^ (1 / 4 : ℝ)) := rfl

/-- Divergence of the Section 4 ratio (`Final_Paper.tex:651`):
$s_n / r_n \to +\infty$ as $n \to \infty$. -/
theorem tendsto_sec4Radius_div_chungSeqRadius_atTop :
    Filter.Tendsto (fun n : ℕ ↦ sec4Radius n / chungSeqRadius n) atTop atTop := by
  have hlin : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M; refine ⟨Nat.ceil (max 1 (2 * M)), fun n hn ↦ ?_⟩
    have hn_r : max 1 (2 * M) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [le_trans (le_max_left 1 (2 * M)) hn_r]
    linarith [le_trans (le_max_right 1 (2 * M)) hn_r]
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hr_lb, hr_ub⟩ := chungSeqRadius_bounds hn
  have hr_pos : 0 < chungSeqRadius n := lt_of_lt_of_le (Real.exp_pos _) hr_lb
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_lt1 : chungSeqRadius n < 1 := by
    have h6 : (6 : ℝ) < Real.exp ((n : ℝ) + (n : ℝ) ^ 2) := by
      have : (6 : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ 2 := by nlinarith
      linarith [Real.add_one_lt_exp (by linarith : ((n : ℝ) + (n : ℝ) ^ 2) ≠ 0)]
    rw [show -(n : ℝ) - (n : ℝ) ^ 2 = -((n : ℝ) + (n : ℝ) ^ 2) by ring, Real.exp_neg] at hr_ub
    exact lt_of_le_of_lt hr_ub ((mul_inv_lt_iff₀ (Real.exp_pos _)).mpr (by linarith))
  have habs_le : |Real.log (chungSeqRadius n)| ≤ (n : ℝ) ^ 4 := by
    rw [abs_of_neg (Real.log_neg hr_pos hr_lt1)]
    have h1 := Real.log_le_log (Real.exp_pos _) hr_lb; rw [Real.log_exp] at h1
    nlinarith [show 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 by nlinarith [sq_nonneg ((n : ℝ) ^ 2 - 2)]]
  have hrpow_le : |Real.log (chungSeqRadius n)| ^ (1 / 4 : ℝ) ≤ (n : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) habs_le (by norm_num)).trans_eq (by
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num)
  have hs_lb : Real.exp (-(n : ℝ)) ≤ sec4Radius n := by
    rw [sec4Radius_def]; exact Real.exp_le_exp.mpr (by linarith)
  have hden_ub : chungSeqRadius n ≤ 2 * Real.exp (-(n : ℝ)) * Real.exp (-((n : ℝ) ^ 2)) :=
    hr_ub.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
  have hrat_lb : (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ 2) ≤ sec4Radius n / chungSeqRadius n := by
    rw [show (1 / 2 : ℝ) * Real.exp ((n : ℝ) ^ 2) =
        Real.exp (-(n : ℝ)) / (2 * Real.exp (-(n : ℝ)) * Real.exp (-((n : ℝ) ^ 2))) by
      rw [Real.exp_neg, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']]
    exact div_le_div₀ (Real.exp_nonneg _) hs_lb hr_pos hden_ub
  linarith [Real.add_one_le_exp ((n : ℝ) ^ 2)]

/-- Refutation of the boundedness claim at `Final_Paper.tex:651`:
$s_n / r_n$ is unbounded above. -/
theorem not_bounded_sec4Radius_div_chungSeqRadius :
    ¬ ∃ M : ℝ, ∀ n : ℕ, sec4Radius n / chungSeqRadius n ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp tendsto_sec4Radius_div_chungSeqRadius_atTop (M + 1)).exists
  linarith [hM n]

end Papers.arxiv_2508_08562
