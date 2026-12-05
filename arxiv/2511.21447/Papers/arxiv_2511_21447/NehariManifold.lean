module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.Compactness
public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.SobolevFramework

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nehari Manifold Structural Lemmas for $(E_{\lambda,\mu})$

This module formalizes the four core Section 2 lemmas of Kazemipoor and Ebrahimi
(`arXiv:2511.21447v1`) together with their $p = 2$ specialization:

* **Lemma 2.1**: local minimizers of $J_{\lambda,\mu}$ on
  $M_{\lambda,\mu} \setminus M^0_{\lambda,\mu}$ are critical points of $J_{\lambda,\mu}$ on $W$
  and hence weak solutions of $(E_{\lambda,\mu})$.
* **Lemma 2.2**: $J_{\lambda,\mu}$ is coercive and bounded below on
  $M_{\lambda,\mu}$.
* **Lemma 2.3**: sign properties of
  $\lambda \int_\Omega f |u|^q + \mu \int_\Omega g |v|^q$ and $\int_\Omega h |u|^r |v|^s$ on
  $M^+_{\lambda,\mu}$, $M^0_{\lambda,\mu}$, and $M^-_{\lambda,\mu}$.
* **Lemma 2.4**: existence of $\lambda_0 > 0, \mu_0 > 0$ such that
  $M^0_{\lambda,\mu} = \emptyset$ whenever $0 < |\lambda| < \lambda_0$ and $0 < |\mu| < \mu_0$.
* **Semilinear ($p = 2$) specialization (`Kazemipoor,Ebrahimi.tex`, lines 276–310)**:
  coercivity and boundedness below of $J_\lambda$ on $M_\lambda(\Omega)$ and emptiness of
  $M^0_\lambda(\Omega)$ for $0 < \lambda < \lambda_1$.

## Main declarations

* `Papers.arxiv_2511_21447.isWeakSolutionSystem_of_nehari_localMin`
* `Papers.arxiv_2511_21447.energyJ_ge_of_mem_nehariManifold`
* `Papers.arxiv_2511_21447.energyJ_coercive_on_nehariManifold`
* `Papers.arxiv_2511_21447.bddBelow_energyJ_on_nehariManifold`
* `Papers.arxiv_2511_21447.nehariPlus_singlePower_pos`
* `Papers.arxiv_2511_21447.nehariZero_singlePower_and_coupled_pos`
* `Papers.arxiv_2511_21447.nehariMinus_coupled_pos`
* `Papers.arxiv_2511_21447.coupled_abs_integral_le_bestSobolevConst`
* `Papers.arxiv_2511_21447.exists_threshold_nehariZero_eq_empty`
* `Papers.arxiv_2511_21447.mem_nehariManifold_p2_iff`
* `Papers.arxiv_2511_21447.energyJ_p2_eq_of_mem_nehariManifold`
* `Papers.arxiv_2511_21447.energyJ_p2_coercive_and_bddBelow`
* `Papers.arxiv_2511_21447.exists_threshold_nehariZero_p2_eq_empty`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem0}` (Lemma 2.1):
  `Papers.arxiv_2511_21447.isWeakSolutionSystem_of_nehari_localMin`.
* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem8}` (Lemma 2.2):
  `Papers.arxiv_2511_21447.energyJ_ge_of_mem_nehariManifold`,
  `Papers.arxiv_2511_21447.energyJ_coercive_on_nehariManifold`,
  `Papers.arxiv_2511_21447.bddBelow_energyJ_on_nehariManifold`.
* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem3}` (Lemma 2.3):
  `Papers.arxiv_2511_21447.nehariPlus_singlePower_pos`,
  `Papers.arxiv_2511_21447.nehariZero_singlePower_and_coupled_pos`,
  `Papers.arxiv_2511_21447.nehariMinus_coupled_pos`.
* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem5}` (Lemma 2.4):
  `Papers.arxiv_2511_21447.exists_threshold_nehariZero_eq_empty`.
* `Kazemipoor,Ebrahimi.tex`, lines 187–204 & 276–310 ($p = 2$
  identities `(2.1)`–`(2.2)`, Theorem & Corollary):
  `Papers.arxiv_2511_21447.mem_nehariManifold_p2_iff`,
  `Papers.arxiv_2511_21447.energyJ_p2_eq_of_mem_nehariManifold`,
  `Papers.arxiv_2511_21447.energyJ_p2_coercive_and_bddBelow`,
  `Papers.arxiv_2511_21447.exists_threshold_nehariZero_p2_eq_empty`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section SectionTwoLemmas

variable {N : ℕ} [NeZero N]

/-- **Lemma 2.1.** If `(u₀, v₀)` is a local minimizer of `J_{λ,μ}` on
`M_{λ,μ}` and `(u₀, v₀) ∉ M^0_{λ,μ}`, then `J'_{λ,μ}(u₀, v₀) = 0` in `W'`, and hence `(u₀, v₀)`
is a weak solution of system `(E_{λ,μ})`. -/
theorem isWeakSolutionSystem_of_nehari_localMin
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) {lam mu : ℝ}
    {uv₀ : SystemSobolevSpace m Ω p} (hmem : uv₀ ∈ nehariManifold m Ω f g h p q r s lam mu)
    (hnot0 : uv₀ ∉ nehariZero m Ω f g h p q r s lam mu)
    (hmin : ∃ δ > 0, ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      ‖uv - uv₀‖ < δ → energyJ f g h p q r s lam mu uv₀ ≤ energyJ f g h p q r s lam mu uv) :
    IsWeakSolutionSystem f g h p q r s lam mu uv₀ := by
  have hJ_diff :=
    (hasFDerivAt_energyJ hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀).differentiableAt
  have hψ_diff :=
    (hasFDerivAt_nehariPsi hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀).differentiableAt
  have hψ_cont :=
    (contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu).continuous
  obtain ⟨huv₀_ne, hψ₀⟩ := mem_nehariManifold_iff.mp hmem
  have hJ0 : fderiv ℝ (energyJ f g h p q r s lam mu) uv₀ uv₀ = 0 := by
    rw [fderiv_energyJ_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀]; exact hψ₀
  have hψ' : fderiv ℝ (nehariPsi f g h p q r s lam mu) uv₀ uv₀ ≠ 0 := by
    rw [fderiv_nehariPsi_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀]
    exact fun h0 ↦ hnot0 (mem_nehariZero_iff.mpr ⟨hmem, h0⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := hmin
  have hcrit := fderiv_eq_zero_of_nehari_localMin huv₀_ne hJ_diff hψ_diff hψ_cont hJ0 hψ₀ hψ'
    ⟨δ, hδ_pos, fun uv huv hψuv hdist ↦ hδ uv (mem_nehariManifold_iff.mpr ⟨huv, hψuv⟩) hdist⟩
  exact (fderiv_energyJ_eq_zero_iff hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv₀).mp hcrit

private lemma integrable_abs_value_rpow
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hl0 : 0 < l)
    (hsub : IsSubcriticalExponent N p l)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    Integrable (fun x ↦ |W1p.value u.1 x| ^ l) (m.restrict Ω) := by
  have hsub' : (ENNReal.ofReal p)⁻¹ <
      (ENNReal.ofReal l)⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ := by
    rw [isSubcriticalExponent_def] at hsub
    simpa only [finrank_euclideanSpace_fin] using hsub
  have hmem := W1p0.memLp_value_of_subcritical (mu := m) (Omega := Ω)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal l) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top hsub' hΩ u
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hl0.le] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hl0) ENNReal.ofReal_ne_top

private lemma abs_weighted_rpow_integral_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_meas : AEStronglyMeasurable w (m.restrict Ω))
    {M : ℝ} (hM : ∀ᵐ x ∂m.restrict Ω, |w x| ≤ M)
    {p l : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hl0 : 0 < l)
    (hsub : IsSubcriticalExponent N p l)
    (u : W1p0 m Ω (ENNReal.ofReal p)) :
    |∫ x in Ω, w x * |W1p.value u.1 x| ^ l ∂m| ≤
      M * ∫ x in Ω, |W1p.value u.1 x| ^ l ∂m := by
  have hint := integrable_abs_value_rpow hΩ hl0 hsub u
  have hint_abs : Integrable (fun x ↦ |w x * |W1p.value u.1 x| ^ l|) (m.restrict Ω) := by
    refine (hint.const_mul M).mono' (hw_meas.mul hint.aestronglyMeasurable).norm ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
    exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) l)
  calc |∫ x in Ω, w x * |W1p.value u.1 x| ^ l ∂m|
      ≤ ∫ x in Ω, |w x * |W1p.value u.1 x| ^ l| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ω, M * |W1p.value u.1 x| ^ l ∂m := by
        refine integral_mono_ae hint_abs (hint.const_mul M) ?_
        filter_upwards [hM] with x hx
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) l)]
        exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) l)
    _ = M * ∫ x in Ω, |W1p.value u.1 x| ^ l ∂m := integral_const_mul _ _

/-- Quantitative lower bound for `J_{λ,μ}(u, v)` on `M_{λ,μ}` in terms of `‖(u, v)‖^p` and
`‖(u, v)‖^q`. -/
theorem energyJ_ge_of_mem_nehariManifold
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    ∃ Mf Mg : ℝ, 0 ≤ Mf ∧ 0 ≤ Mg ∧
      ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
        (r + s - p) / (p * (r + s)) * pGradNormPow p uv -
          (bestSobolevConst m Ω p q) ^ (-q / p) * ((r + s - q) / (q * (r + s))) *
            (|lam| * Mf + |mu| * Mg) * (pGradNormPow p uv) ^ (q / p) ≤
          energyJ f g h p q r s lam mu uv := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  obtain ⟨hf_meas, Mf, hMf_nn, hMf⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  obtain ⟨hg_meas, Mg, hMg_nn, hMg⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  refine ⟨Mf, Mg, hMf_nn, hMg_nn, fun uv huv ↦ ?_⟩
  have hS_pos : 0 < bestSobolevConst m Ω p q := bestSobolevConst_pos hne hΩ hp hq hsub_q
  have hsing_le : singlePowerTerm f g p q lam mu uv ≤
      (|lam| * Mf + |mu| * Mg) *
        ((∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) +
         (∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m)) := by
    have h1 : lam * ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m ≤
        |lam| * Mf * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m := by
      have habs := abs_weighted_rpow_integral_le hΩ hf_meas hMf hq0 hsub_q uv.1
      calc lam * ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m
          ≤ |lam * ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m| := le_abs_self _
        _ = |lam| * |∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m| := abs_mul _ _
        _ ≤ |lam| * (Mf * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |lam| * Mf * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m := by ring
    have h2 : mu * ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m ≤
        |mu| * Mg * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m := by
      have habs := abs_weighted_rpow_integral_le hΩ hg_meas hMg hq0 hsub_q uv.2
      calc mu * ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m
          ≤ |mu * ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m| := le_abs_self _
        _ = |mu| * |∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m| := abs_mul _ _
        _ ≤ |mu| * (Mg * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |mu| * Mg * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m := by ring
    have hi1 : 0 ≤ ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hi2 : 0 ≤ ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hc1 : 0 ≤ |lam| * Mf * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m :=
      mul_nonneg (mul_nonneg (abs_nonneg lam) hMf_nn) hi2
    have hc2 : 0 ≤ |mu| * Mg * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m :=
      mul_nonneg (mul_nonneg (abs_nonneg mu) hMg_nn) hi1
    rw [singlePowerTerm_def]
    calc lam * (∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m) +
          mu * (∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m)
        ≤ |lam| * Mf * (∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) +
          |mu| * Mg * (∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m) := add_le_add h1 h2
      _ ≤ (|lam| * Mf + |mu| * Mg) *
          ((∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) +
           (∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m)) := by linarith
  have hsob := integral_rpow_add_le_bestSobolevConst hne hΩ hp hq hsub_q uv
  have hcoef_pos : 0 < (r + s - q) / (q * (r + s)) := by
    have : 0 < r + s - q := by linarith
    positivity
  rw [energyJ_eq_of_mem_nehariManifold hp0 hq0 hrs0 huv]
  have hcomb : singlePowerTerm f g p q lam mu uv ≤
      (|lam| * Mf + |mu| * Mg) *
        ((bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNormPow p uv) ^ (q / p)) :=
    hsing_le.trans (mul_le_mul_of_nonneg_left hsob (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hcomb hcoef_pos.le
  linarith

/-- **Lemma 2.2 (`\label{maintheorem8}`, coercivity).** The energy functional `J_{λ,μ}` is
coercive on `M_{λ,μ}`: as `‖(u, v)‖ → ∞` in `M_{λ,μ}`, `J_{λ,μ}(u, v) → ∞`. -/
theorem energyJ_coercive_on_nehariManifold
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) (B : ℝ) :
    ∃ R > 0, ∀ uv ∈ nehariManifold m Ω f g h p q r s lam mu,
      R ≤ pGradNorm p uv → B ≤ energyJ f g h p q r s lam mu uv := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  obtain ⟨Mf, Mg, hMf_nn, hMg_nn, hbound⟩ :=
    energyJ_ge_of_mem_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu
  set c₁ : ℝ := (r + s - p) / (p * (r + s))
  have hc₁_pos : 0 < c₁ := div_pos (sub_pos.mpr hprs) (mul_pos hp0 hrs0)
  set c₂ : ℝ := (bestSobolevConst m Ω p q) ^ (-q / p) * ((r + s - q) / (q * (r + s))) *
    (|lam| * Mf + |mu| * Mg)
  have hS_pos : 0 < bestSobolevConst m Ω p q :=
    bestSobolevConst_pos hne hΩ hp hq
      (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp only [c₂]
    have hpos_rsq : 0 < r + s - q := by linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hS_pos.le _) (by positivity))
      (add_nonneg (mul_nonneg (abs_nonneg _) hMf_nn) (mul_nonneg (abs_nonneg _) hMg_nn))
  set R : ℝ := max 1 (max ((2 * c₂ / c₁) ^ (1 / (p - q))) ((2 * max B 0 / c₁) ^ (1 / p)))
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun uv huv hR ↦ ?_⟩
  have hn_ge1 : 1 ≤ pGradNorm p uv := (le_max_left _ _).trans hR
  have hn_pos : 0 < pGradNorm p uv := zero_lt_one.trans_le hn_ge1
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hpow_q : (pGradNormPow p uv) ^ (q / p) = (pGradNorm p uv) ^ q := by
    rw [hpow_p, ← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hp0.ne']
  have h1 : (2 * c₂ / c₁) ^ (1 / (p - q)) ≤ pGradNorm p uv :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have h1_pow : c₂ * (pGradNorm p uv) ^ q ≤ (c₁ / 2) * (pGradNorm p uv) ^ p := by
    have hbase_nn : 0 ≤ 2 * c₂ / c₁ := div_nonneg (mul_nonneg zero_le_two hc₂_nn) hc₁_pos.le
    have h1a := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h1 (sub_pos.mpr hqp).le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (sub_pos.mpr hqp).ne',
      Real.rpow_one, div_le_iff₀ hc₁_pos] at h1a
    have hsplit : (pGradNorm p uv) ^ p = (pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg hn_pos.le q)
    have hmul' : 2 * c₂ * (pGradNorm p uv) ^ q ≤ c₁ * (pGradNorm p uv) ^ p := by
      calc 2 * c₂ * (pGradNorm p uv) ^ q
          ≤ (pGradNorm p uv) ^ (p - q) * c₁ * (pGradNorm p uv) ^ q := hmul
        _ = c₁ * ((pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q) := by ring
        _ = c₁ * (pGradNorm p uv) ^ p := by rw [← hsplit]
    linarith
  have h2 : (2 * max B 0 / c₁) ^ (1 / p) ≤ pGradNorm p uv :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have h2_pow : max B 0 ≤ (c₁ / 2) * (pGradNorm p uv) ^ p := by
    have h2a := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h2 hp0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
      Real.rpow_one, div_le_iff₀ hc₁_pos] at h2a
    linarith
  have hJ := hbound uv huv
  dsimp only [c₁, c₂] at h1_pow h2_pow
  rw [hpow_q, hpow_p] at hJ
  linarith [le_max_left B 0]

/-- **Lemma 2.2 (`\label{maintheorem8}`, boundedness below).** The energy functional `J_{λ,μ}` is
bounded below on `M_{λ,μ}`. -/
theorem bddBelow_energyJ_on_nehariManifold
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    BddBelow (energyJ f g h p q r s lam mu '' nehariManifold m Ω f g h p q r s lam mu) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  obtain ⟨Mf, Mg, hMf_nn, hMg_nn, hbound⟩ :=
    energyJ_ge_of_mem_nehariManifold (m := m) hne hΩ hf hg hp hq hqp hprs hsub_rs lam mu
  set c₁ : ℝ := (r + s - p) / (p * (r + s))
  have hc₁_pos : 0 < c₁ := div_pos (sub_pos.mpr hprs) (mul_pos hp0 hrs0)
  set c₂ : ℝ := (bestSobolevConst m Ω p q) ^ (-q / p) * ((r + s - q) / (q * (r + s))) *
    (|lam| * Mf + |mu| * Mg)
  have hS_pos : 0 < bestSobolevConst m Ω p q :=
    bestSobolevConst_pos hne hΩ hp hq (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs)
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp only [c₂]
    have hpos_rsq : 0 < r + s - q := by linarith
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hS_pos.le _) (by positivity))
      (add_nonneg (mul_nonneg (abs_nonneg _) hMf_nn) (mul_nonneg (abs_nonneg _) hMg_nn))
  set R₀ : ℝ := max 1 ((c₂ / c₁) ^ (1 / (p - q)))
  refine ⟨-(c₂ * R₀ ^ q), ?_⟩
  rintro _ ⟨uv, huv, rfl⟩
  have hJ := hbound uv huv
  have hn_nn : 0 ≤ pGradNorm p uv := pGradNorm_nonneg p uv
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hpow_q : (pGradNormPow p uv) ^ (q / p) = (pGradNorm p uv) ^ q := by
    rw [hpow_p, ← Real.rpow_mul hn_nn, mul_div_cancel₀ _ hp0.ne']
  rw [hpow_q, hpow_p] at hJ
  rcases le_or_gt (pGradNorm p uv) R₀ with hle | hgt
  · have hq_le : (pGradNorm p uv) ^ q ≤ R₀ ^ q := Real.rpow_le_rpow hn_nn hle hq0.le
    have hc1_nn : 0 ≤ c₁ * (pGradNorm p uv) ^ p :=
      mul_nonneg hc₁_pos.le (Real.rpow_nonneg hn_nn p)
    dsimp only [c₁, c₂] at hc1_nn hJ
    nlinarith
  · have hn_pos : 0 < pGradNorm p uv := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hgt
    have h1 : (c₂ / c₁) ^ (1 / (p - q)) ≤ pGradNorm p uv := (le_max_right _ _).trans hgt.le
    have hbase_nn : 0 ≤ c₂ / c₁ := div_nonneg hc₂_nn hc₁_pos.le
    have h1a := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h1 (sub_pos.mpr hqp).le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (sub_pos.mpr hqp).ne',
      Real.rpow_one, div_le_iff₀ hc₁_pos] at h1a
    have hsplit : (pGradNorm p uv) ^ p = (pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg hn_pos.le q)
    have hmul' : c₂ * (pGradNorm p uv) ^ q ≤ c₁ * (pGradNorm p uv) ^ p := by
      calc c₂ * (pGradNorm p uv) ^ q
          ≤ (pGradNorm p uv) ^ (p - q) * c₁ * (pGradNorm p uv) ^ q := hmul
        _ = c₁ * ((pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q) := by ring
        _ = c₁ * (pGradNorm p uv) ^ p := by rw [← hsplit]
    have hR0_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hc2_R0 : 0 ≤ c₂ * R₀ ^ q := mul_nonneg hc₂_nn (Real.rpow_nonneg hR0_pos.le q)
    dsimp only [c₁, c₂] at hJ
    linarith

/-- **Lemma 2.3 (i).** For any `(u, v) ∈ M^+_{λ,μ}`,
`λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q > 0`. -/
theorem nehariPlus_singlePower_pos
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hqp : q < p) (hprs : p < r + s)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariPlus m Ω f g h p q r s lam mu) :
    0 < singlePowerTerm f g p q lam mu uv := by
  obtain ⟨hmem, hderiv⟩ := mem_nehariPlus_iff.mp huv
  have hgrad_pos : 0 < pGradNormPow p uv :=
    pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp hmem).1
  rw [nehariDerivSelf_eq_sub_singlePower hmem] at hderiv
  have h1 : 0 < r + s - p := sub_pos.mpr hprs
  have h2 : 0 < r + s - q := by linarith
  nlinarith

/-- **Lemma 2.3 (ii).** For any `(u, v) ∈ M^0_{λ,μ}`,
`λ ∫_Ω f |u|^q + μ ∫_Ω g |v|^q > 0` and `∫_Ω h |u|^r |v|^s > 0`. -/
theorem nehariZero_singlePower_and_coupled_pos
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hqp : q < p) (hprs : p < r + s)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariZero m Ω f g h p q r s lam mu) :
    0 < singlePowerTerm f g p q lam mu uv ∧ 0 < coupledPowerTerm h p r s uv := by
  obtain ⟨hmem, hd⟩ := mem_nehariZero_iff.mp huv
  have hgrad_pos : 0 < pGradNormPow p uv :=
    pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp hmem).1
  have h1 : 0 < r + s - p := sub_pos.mpr hprs
  have h2 : 0 < r + s - q := by linarith
  have h3 : 0 < p - q := sub_pos.mpr hqp
  constructor
  · have hd1 := hd
    rw [nehariDerivSelf_eq_sub_singlePower hmem] at hd1
    nlinarith
  · have hd2 := hd
    rw [nehariDerivSelf_eq_sub_coupled hmem] at hd2
    nlinarith

/-- **Lemma 2.3 (iii).** For any `(u, v) ∈ M^-_{λ,μ}`,
`∫_Ω h |u|^r |v|^s > 0`. -/
theorem nehariMinus_coupled_pos
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    {p q r s lam mu : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hqp : q < p) (hprs : p < r + s)
    {uv : SystemSobolevSpace m Ω p} (huv : uv ∈ nehariMinus m Ω f g h p q r s lam mu) :
    0 < coupledPowerTerm h p r s uv := by
  obtain ⟨hmem, hderiv⟩ := mem_nehariMinus_iff.mp huv
  have hgrad_pos : 0 < pGradNormPow p uv :=
    pGradNormPow_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp hmem).1
  rw [nehariDerivSelf_eq_sub_coupled hmem] at hderiv
  have h1 : 0 < p - q := sub_pos.mpr hqp
  have h2 : 0 < r + s - q := by linarith
  nlinarith

private lemma integrable_abs_rpow_mul_abs_rpow
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hr : 1 < r) (hs : 1 < s)
    (hsub_rs : IsSubcriticalExponent N p (r + s))
    (uv : SystemSobolevSpace m Ω p) :
    Integrable (fun x ↦ |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s)
      (m.restrict Ω) ∧
    ∫ x in Ω, |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m ≤
      (∫ x in Ω, |W1p.value uv.1.1 x| ^ (r + s) ∂m) +
      (∫ x in Ω, |W1p.value uv.2.1 x| ^ (r + s) ∂m) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hrs0 : 0 < r + s := by linarith
  have hint1 := integrable_abs_value_rpow hΩ hrs0 hsub_rs uv.1
  have hint2 := integrable_abs_value_rpow hΩ hrs0 hsub_rs uv.2
  have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
      |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ≤
        |W1p.value uv.1.1 x| ^ (r + s) + |W1p.value uv.2.1 x| ^ (r + s) := by
    intro x
    set a : ℝ := |W1p.value uv.1.1 x| ^ (r + s)
    set b : ℝ := |W1p.value uv.2.1 x| ^ (r + s)
    have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
    have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
    have har : a ^ (r / (r + s)) = |W1p.value uv.1.1 x| ^ r := by
      dsimp only [a]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs0.ne']
    have hbs : b ^ (s / (r + s)) = |W1p.value uv.2.1 x| ^ s := by
      dsimp only [b]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs0.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ r / (r + s))
      (by positivity : 0 ≤ s / (r + s)) ha hb (by field_simp)
    rw [har, hbs] at hgm
    have hw1 : r / (r + s) ≤ 1 := (div_le_one hrs0).mpr (by linarith)
    have hw2 : s / (r + s) ≤ 1 := (div_le_one hrs0).mpr (by linarith)
    nlinarith
  have hmeas1 : AEStronglyMeasurable (fun x ↦ |W1p.value uv.1.1 x| ^ r) (m.restrict Ω) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hr0.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value uv.1.1))
  have hmeas2 : AEStronglyMeasurable (fun x ↦ |W1p.value uv.2.1 x| ^ s) (m.restrict Ω) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs0.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value uv.2.1))
  have hint_prod : Integrable
      (fun x ↦ |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s) (m.restrict Ω) := by
    refine (hint1.add hint2).mono' (hmeas1.mul hmeas2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt x
  refine ⟨hint_prod, ?_⟩
  calc ∫ x in Ω, |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m
      ≤ ∫ x in Ω, (|W1p.value uv.1.1 x| ^ (r + s) + |W1p.value uv.2.1 x| ^ (r + s)) ∂m :=
        integral_mono_ae hint_prod (hint1.add hint2) (Eventually.of_forall hpt)
    _ = (∫ x in Ω, |W1p.value uv.1.1 x| ^ (r + s) ∂m) +
          (∫ x in Ω, |W1p.value uv.2.1 x| ^ (r + s) ∂m) := integral_add hint1 hint2

/-- Coupled Hölder–Sobolev bound:
`∫_Ω |u|^r |v|^s ≤ S_{r+s}^(-(r+s)/p) * ‖(u, v)‖^(r+s)`. -/
theorem coupled_abs_integral_le_bestSobolevConst
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (hsub_rs : IsSubcriticalExponent N p (r + s))
    (uv : SystemSobolevSpace m Ω p) :
    ∫ x in Ω, |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m ≤
      (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNormPow p uv) ^ ((r + s) / p) := by
  exact (integrable_abs_rpow_mul_abs_rpow hΩ hr hs hsub_rs uv).2.trans
    (integral_rpow_add_le_bestSobolevConst hne hΩ hp (by linarith : 1 < r + s) hsub_rs uv)

/-- **Lemma 2.4.** There exist `λ₀ > 0` and `μ₀ > 0` such that for
`0 < |λ| < λ₀` and `0 < |μ| < μ₀`, the degenerate Nehari set `M^0_{λ,μ}` is empty. -/
theorem exists_threshold_nehariZero_eq_empty
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s)
    (hprs : p < r + s) (hsub_rs : IsSubcriticalExponent N p (r + s)) :
    ∃ lam₀ > 0, ∃ mu₀ > 0, ∀ lam mu : ℝ,
      0 < |lam| → |lam| < lam₀ → 0 < |mu| → |mu| < mu₀ →
      nehariZero m Ω f g h p q r s lam mu = ∅ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrs0 : 0 < r + s := hp0.trans hprs
  have hsub_q := IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  obtain ⟨hf_meas, Mf, hMf_nn, hMf⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  obtain ⟨hg_meas, Mg, hMg_nn, hMg⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  obtain ⟨hh_meas, Mh, hMh_nn, hMh⟩ :=
    aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hSq_pos : 0 < bestSobolevConst m Ω p q := bestSobolevConst_pos hne hΩ hp hq hsub_q
  have hSrs_pos : 0 < bestSobolevConst m Ω p (r + s) :=
    bestSobolevConst_pos hne hΩ hp (by linarith : 1 < r + s) hsub_rs
  set C_low : ℝ := (p - q) / ((r + s - q) * (Mh + 1) *
    (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))
  have hC_low_pos : 0 < C_low := by
    have : 0 < p - q := sub_pos.mpr hqp
    have : 0 < r + s - q := by linarith
    positivity
  set C_up : ℝ := (r + s - q) / (r + s - p) * (bestSobolevConst m Ω p q) ^ (-q / p) *
    (Mf + Mg + 1)
  have hC_up_pos : 0 < C_up := by
    have : 0 < r + s - q := by linarith
    have : 0 < r + s - p := sub_pos.mpr hprs
    positivity
  set δ₀ : ℝ := C_low ^ ((p - q) / (r + s - p)) / (2 * C_up)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  refine ⟨δ₀, hδ₀_pos, δ₀, hδ₀_pos, fun lam mu _ hlam _ hmu ↦ ?_⟩
  ext uv
  simp only [mem_empty_iff_false, iff_false]
  intro huv0
  obtain ⟨huv_mem, huv_zero⟩ := mem_nehariZero_iff.mp huv0
  have hn_pos : 0 < pGradNorm p uv :=
    pGradNorm_pos_of_ne_zero hΩ hp (mem_nehariManifold_iff.mp huv_mem).1
  have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
    rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  have hd1 := huv_zero
  rw [nehariDerivSelf_eq_sub_coupled huv_mem] at hd1
  have hcoup_le : coupledPowerTerm h p r s uv ≤
      (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
        (pGradNorm p uv) ^ (r + s) := by
    have habs : coupledPowerTerm h p r s uv ≤
        (Mh + 1) * ∫ x in Ω, |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m := by
      rw [coupledPowerTerm_def]
      obtain ⟨hprod_int, _⟩ := integrable_abs_rpow_mul_abs_rpow hΩ hr hs hsub_rs uv
      have hint_lhs : Integrable
          (fun x ↦ h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s)
          (m.restrict Ω) := by
        have hmeas_prod : AEStronglyMeasurable
            (fun x ↦ h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s)
            (m.restrict Ω) :=
          (hh_meas.mul hprod_int.aestronglyMeasurable).congr
            (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
        refine (hprod_int.const_mul (Mh + 1)).mono' hmeas_prod ?_
        filter_upwards [hMh] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s)]
        have hnn : 0 ≤ |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s := by positivity
        calc |h x| * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s
            = |h x| * (|W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s) := by ring
          _ ≤ (Mh + 1) * (|W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s) :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
      calc ∫ x in Ω, h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m
          ≤ ∫ x in Ω, (Mh + 1) * (|W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s) ∂m := by
            refine integral_mono_ae hint_lhs (hprod_int.const_mul (Mh + 1)) ?_
            filter_upwards [hMh] with x hx
            calc h x * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s
                ≤ |h x| * |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s := by
                  gcongr; exact le_abs_self _
              _ ≤ (Mh + 1) * (|W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s) := by
                  have : 0 ≤ |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s := by positivity
                  nlinarith
        _ = (Mh + 1) * ∫ x in Ω, |W1p.value uv.1.1 x| ^ r * |W1p.value uv.2.1 x| ^ s ∂m :=
            integral_const_mul _ _
    have hsob := coupled_abs_integral_le_bestSobolevConst hne hΩ hp hr hs hsub_rs uv
    have hpow_rs : (pGradNormPow p uv) ^ ((r + s) / p) = (pGradNorm p uv) ^ (r + s) := by
      rw [hpow_p, ← Real.rpow_mul hn_pos.le, mul_div_cancel₀ (r + s) hp0.ne']
    rw [hpow_rs] at hsob
    calc coupledPowerTerm h p r s uv
        ≤ (Mh + 1) * ((bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
            (pGradNorm p uv) ^ (r + s)) :=
          habs.trans (mul_le_mul_of_nonneg_left hsob (by positivity))
      _ = (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
            (pGradNorm p uv) ^ (r + s) := by ring
  have hlow_bound : C_low ≤ (pGradNorm p uv) ^ (r + s - p) := by
    have hhrs_q : 0 < r + s - q := by linarith
    have heq : (p - q) * (pGradNorm p uv) ^ p =
        (r + s - q) * coupledPowerTerm h p r s uv := by
      rw [← hpow_p]; linear_combination hd1
    have h1 : (p - q) * (pGradNorm p uv) ^ p ≤
        (r + s - q) * ((Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) *
          (pGradNorm p uv) ^ (r + s)) :=
      heq.le.trans (mul_le_mul_of_nonneg_left hcoup_le hhrs_q.le)
    have hsplit : (pGradNorm p uv) ^ (r + s) =
        (pGradNorm p uv) ^ p * (pGradNorm p uv) ^ (r + s - p) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at h1
    have hden_pos : 0 < (r + s - q) * (Mh + 1) *
        (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p) := by positivity
    dsimp only [C_low]
    rw [div_le_iff₀ hden_pos]
    have hp_pow_pos : 0 < (pGradNorm p uv) ^ p := Real.rpow_pos_of_pos hn_pos p
    have h2 : (p - q) * (pGradNorm p uv) ^ p ≤
        ((pGradNorm p uv) ^ (r + s - p) *
          ((r + s - q) * (Mh + 1) * (bestSobolevConst m Ω p (r + s)) ^ (-(r + s) / p))) *
          (pGradNorm p uv) ^ p := by linarith
    exact le_of_mul_le_mul_right h2 hp_pow_pos
  have hd2 := huv_zero
  rw [nehariDerivSelf_eq_sub_singlePower huv_mem] at hd2
  have hsing_le : singlePowerTerm f g p q lam mu uv ≤
      (Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q := by
    have hsob := integral_rpow_add_le_bestSobolevConst hne hΩ hp hq hsub_q uv
    have hpow_q : (pGradNormPow p uv) ^ (q / p) = (pGradNorm p uv) ^ q := by
      rw [hpow_p, ← Real.rpow_mul hn_pos.le, mul_div_cancel₀ q hp0.ne']
    rw [hpow_q] at hsob
    have hi1 : 0 ≤ ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hi2 : 0 ≤ ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have habs1 : lam * ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m ≤
        (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m := by
      have ha := abs_weighted_rpow_integral_le hΩ hf_meas hMf hq0 hsub_q uv.1
      calc lam * ∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m
          ≤ |lam| * |∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ δ₀ * (Mf * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) :=
            mul_le_mul hlam.le ha (abs_nonneg _) hδ₀_pos.le
        _ ≤ (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m := by
            have h1_le : Mf ≤ Mf + Mg + 1 := by linarith
            calc δ₀ * (Mf * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m)
                ≤ δ₀ * ((Mf + Mg + 1) * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hi1) hδ₀_pos.le
              _ = (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m := by ring
    have habs2 : mu * ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m ≤
        (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m := by
      have ha := abs_weighted_rpow_integral_le hΩ hg_meas hMg hq0 hsub_q uv.2
      calc mu * ∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m
          ≤ |mu| * |∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ δ₀ * (Mg * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m) :=
            mul_le_mul hmu.le ha (abs_nonneg _) hδ₀_pos.le
        _ ≤ (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m := by
            have h2_le : Mg ≤ Mf + Mg + 1 := by linarith
            calc δ₀ * (Mg * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m)
                ≤ δ₀ * ((Mf + Mg + 1) * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_le hi2) hδ₀_pos.le
              _ = (Mf + Mg + 1) * δ₀ * ∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m := by ring
    rw [singlePowerTerm_def]
    calc lam * (∫ x in Ω, f x * |W1p.value uv.1.1 x| ^ q ∂m) +
          mu * (∫ x in Ω, g x * |W1p.value uv.2.1 x| ^ q ∂m)
        ≤ (Mf + Mg + 1) * δ₀ *
            ((∫ x in Ω, |W1p.value uv.1.1 x| ^ q ∂m) +
             (∫ x in Ω, |W1p.value uv.2.1 x| ^ q ∂m)) := by
          linarith
      _ ≤ (Mf + Mg + 1) * δ₀ *
            ((bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q) :=
          mul_le_mul_of_nonneg_left hsob (mul_nonneg (by positivity) hδ₀_pos.le)
      _ = (Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p) * (pGradNorm p uv) ^ q := by
          ring
  have hup_bound : (pGradNorm p uv) ^ (p - q) ≤ C_up * δ₀ := by
    have hhrs_p : 0 < r + s - p := sub_pos.mpr hprs
    have hhrs_q : 0 < r + s - q := by linarith
    have heq : (r + s - p) * (pGradNorm p uv) ^ p =
        (r + s - q) * singlePowerTerm f g p q lam mu uv := by
      rw [← hpow_p]; linear_combination -hd2
    have h1 := heq.le.trans (mul_le_mul_of_nonneg_left hsing_le hhrs_q.le)
    have hsplit : (pGradNorm p uv) ^ p =
        (pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at h1
    have hq_pow_pos : 0 < (pGradNorm p uv) ^ q := Real.rpow_pos_of_pos hn_pos q
    have hC_eq : (r + s - p) * (C_up * δ₀) =
        (r + s - q) * ((Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p)) := by
      dsimp only [C_up]; field_simp [hhrs_p.ne']
    have h2 : ((r + s - p) * (pGradNorm p uv) ^ (p - q)) * (pGradNorm p uv) ^ q ≤
        ((r + s - p) * (C_up * δ₀)) * (pGradNorm p uv) ^ q := by
      calc ((r + s - p) * (pGradNorm p uv) ^ (p - q)) * (pGradNorm p uv) ^ q
          = (r + s - p) * ((pGradNorm p uv) ^ (p - q) * (pGradNorm p uv) ^ q) := by ring
        _ ≤ (r + s - q) * ((Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p) *
            (pGradNorm p uv) ^ q) := h1
        _ = ((r + s - q) * ((Mf + Mg + 1) * δ₀ * (bestSobolevConst m Ω p q) ^ (-q / p))) *
            (pGradNorm p uv) ^ q := by ring
        _ = ((r + s - p) * (C_up * δ₀)) * (pGradNorm p uv) ^ q := by rw [← hC_eq]
    have h3 : (r + s - p) * (pGradNorm p uv) ^ (p - q) ≤ (r + s - p) * (C_up * δ₀) :=
      le_of_mul_le_mul_right h2 hq_pow_pos
    exact le_of_mul_le_mul_left h3 hhrs_p
  have hcombine := Real.rpow_le_rpow hC_low_pos.le hlow_bound
    (div_nonneg (sub_pos.mpr hqp).le (sub_pos.mpr hprs).le)
  rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ (p - q) (sub_pos.mpr hprs).ne'] at hcombine
  have hcontra : C_low ^ ((p - q) / (r + s - p)) ≤ C_up * δ₀ := hcombine.trans hup_bound
  have hhalf : C_up * δ₀ = C_low ^ ((p - q) / (r + s - p)) / 2 := by
    dsimp only [δ₀]; field_simp [hC_up_pos.ne']
  have hpow_pos : 0 < C_low ^ ((p - q) / (r + s - p)) := Real.rpow_pos_of_pos hC_low_pos _
  linarith

end SectionTwoLemmas

section SemilinearP2

variable {N : ℕ}

private lemma pGradNormPow_two_eq_integral_sq {m : Measure (EuclideanSpace ℝ (Fin N))}
    [m.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (uv : let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
      SystemSobolevSpace m Ω 2) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    pGradNormPow 2 uv =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖W1p.gradient (mu := m) uv.1.1 x‖ ^ (2 : ℕ) ∂m) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ‖W1p.gradient (mu := m) uv.2.1 x‖ ^ (2 : ℕ) ∂m) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ‖W1p.gradient (mu := m) uv.1.1 x‖ ^ (2 : ℕ) ∂m =
      ‖W1p.gradient (mu := m) uv.1.1‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] using
      Lp.integral_norm_rpow_eq_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top (W1p.gradient uv.1.1)
  have h2 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ‖W1p.gradient (mu := m) uv.2.1 x‖ ^ (2 : ℕ) ∂m =
      ‖W1p.gradient (mu := m) uv.2.1‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] using
      Lp.integral_norm_rpow_eq_norm_rpow
        (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two) ENNReal.ofReal_ne_top (W1p.gradient uv.2.1)
  rw [pGradNormPow_def, h1, h2]

/-- **Semilinear (`p = 2`) Nehari characterization `(2.1)` (`Kazemipoor,Ebrahimi.tex`, lines
189–193).** On `W \ {(0, 0)}`, `(u, v) ∈ M_λ(Ω)` iff
`(∫_Ω |∇u|^2 + ∫_Ω |∇v|^2) - λ (∫_Ω a |u|^q + ∫_Ω a |v|^q) - ∫_Ω b |u|^α |v|^β = 0`. -/
theorem mem_nehariManifold_p2_iff
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (a b : EuclideanSpace ℝ (Fin N) → ℝ) (q α β lam : ℝ)
    (uv : let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
      SystemSobolevSpace m Ω 2) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    uv ∈ nehariManifold m Ω a a b 2 q α β lam lam ↔
      uv ≠ 0 ∧
        ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖W1p.gradient (mu := m) uv.1.1 x‖ ^ (2 : ℕ) ∂m) +
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            ‖W1p.gradient (mu := m) uv.2.1 x‖ ^ (2 : ℕ) ∂m)) -
          lam * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              a x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              a x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)) -
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            b x * |W1p.value (mu := m) uv.1.1 x| ^ α *
              |W1p.value (mu := m) uv.2.1 x| ^ β ∂m) = 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  dsimp only
  rw [mem_nehariManifold_iff, nehariPsi_def, pGradNormPow_two_eq_integral_sq,
    singlePowerTerm_def, coupledPowerTerm_def]
  constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨h0, ?_⟩ <;> linarith

/-- **Semilinear (`p = 2`) Nehari energy identities `(2.2)` (`Kazemipoor,Ebrahimi.tex`, lines
198–204).** For `(u, v) ∈ M_λ(Ω)`,
`J_λ(u, v) = (1/2 - 1/q)(∫_Ω |∇u|^2 + ∫_Ω |∇v|^2) + (1/q - 1/(α+β)) ∫_Ω b |u|^α |v|^β` and
`J_λ(u, v) = (1/2 - 1/(α+β))(∫_Ω |∇u|^2 + ∫_Ω |∇v|^2)` minus
`λ(1/q - 1/(α+β))(∫_Ω a |u|^q + ∫_Ω a |v|^q)`. -/
theorem energyJ_p2_eq_of_mem_nehariManifold
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a b : EuclideanSpace ℝ (Fin N) → ℝ} {q α β lam : ℝ}
    (hq0 : 0 < q) (hab0 : 0 < α + β)
    (uv : let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
      SystemSobolevSpace m Ω 2)
    (huv : let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
      uv ∈ nehariManifold m Ω a a b 2 q α β lam lam) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    energyJ a a b 2 q α β lam lam uv =
      (1 / 2 - 1 / q) *
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ‖W1p.gradient (mu := m) uv.1.1 x‖ ^ (2 : ℕ) ∂m) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ‖W1p.gradient (mu := m) uv.2.1 x‖ ^ (2 : ℕ) ∂m)) +
        (1 / q - 1 / (α + β)) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
            b x * |W1p.value (mu := m) uv.1.1 x| ^ α *
              |W1p.value (mu := m) uv.2.1 x| ^ β ∂m) ∧
    energyJ a a b 2 q α β lam lam uv =
      (1 / 2 - 1 / (α + β)) *
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ‖W1p.gradient (mu := m) uv.1.1 x‖ ^ (2 : ℕ) ∂m) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              ‖W1p.gradient (mu := m) uv.2.1 x‖ ^ (2 : ℕ) ∂m)) -
        lam * (1 / q - 1 / (α + β)) *
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              a x * |W1p.value (mu := m) uv.1.1 x| ^ q ∂m) +
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              a x * |W1p.value (mu := m) uv.2.1 x| ^ q ∂m)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  constructor
  · rw [energyJ_eq_add_coupled_of_mem_nehariManifold huv, pGradNormPow_two_eq_integral_sq,
      coupledPowerTerm_def]
  · rw [energyJ_eq_of_mem_nehariManifold zero_lt_two hq0 hab0 huv,
      pGradNormPow_two_eq_integral_sq, singlePowerTerm_def]
    field_simp [hq0.ne', hab0.ne']

section

variable [NeZero N]

/-- **Semilinear (`p = 2`) coercivity & boundedness below (`Kazemipoor,Ebrahimi.tex`, line 276).**
The `p = 2` energy functional `J_λ = energyJ a a b 2 q α β lam lam` is coercive and bounded below
on `M_λ(Ω) = nehariManifold m Ω a a b 2 q α β lam lam` for `1 < q < 2 < α + β < 2*`. -/
theorem energyJ_p2_coercive_and_bddBelow
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a b : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : ContinuousOn a (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {q α β : ℝ} (hq : 1 < q) (hq2 : q < 2)
    (h2ab : 2 < α + β) (hsub_ab : IsSubcriticalExponent N 2 (α + β)) (lam : ℝ) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    (∀ B : ℝ, ∃ R > 0, ∀ uv ∈ nehariManifold m Ω a a b 2 q α β lam lam,
      R ≤ pGradNorm 2 uv → B ≤ energyJ a a b 2 q α β lam lam uv) ∧
    BddBelow (energyJ a a b 2 q α β lam lam '' nehariManifold m Ω a a b 2 q α β lam lam) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  exact ⟨fun B ↦ energyJ_coercive_on_nehariManifold hne hΩ ha ha one_lt_two hq hq2 h2ab hsub_ab
      lam lam B,
    bddBelow_energyJ_on_nehariManifold hne hΩ ha ha one_lt_two hq hq2 h2ab hsub_ab lam lam⟩

/-- **Semilinear (`p = 2`) degenerate-locus emptiness (`Kazemipoor,Ebrahimi.tex`, line 308).**
There exists `λ₁ > 0` such that `M^0_λ(Ω) = nehariZero m Ω a a b 2 q α β lam lam = ∅` whenever
`0 < λ < λ₁`. -/
theorem exists_threshold_nehariZero_p2_eq_empty
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a b : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : ContinuousOn a (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hb : ContinuousOn b (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {q α β : ℝ} (hq : 1 < q) (hq2 : q < 2)
    (hα : 1 < α) (hβ : 1 < β) (h2ab : 2 < α + β)
    (hsub_ab : IsSubcriticalExponent N 2 (α + β)) :
    let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
    ∃ lam₁ > 0, ∀ lam : ℝ, 0 < lam → lam < lam₁ →
      nehariZero m Ω a a b 2 q α β lam lam = ∅ := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [ENNReal.one_le_ofReal]; norm_num⟩
  obtain ⟨lam₀, hlam₀, mu₀, hmu₀, hemp⟩ :=
    exists_threshold_nehariZero_eq_empty (m := m) hne hΩ ha ha hb one_lt_two hq hq2 hα hβ h2ab
      hsub_ab
  refine ⟨min lam₀ mu₀, lt_min hlam₀ hmu₀, fun lam hlam_pos hlam_lt ↦ ?_⟩
  have habs_pos : 0 < |lam| := abs_pos.mpr hlam_pos.ne'
  have habs_eq : |lam| = lam := abs_of_pos hlam_pos
  exact hemp lam lam habs_pos (habs_eq.trans_lt (hlam_lt.trans_le (min_le_left _ _)))
    habs_pos (habs_eq.trans_lt (hlam_lt.trans_le (min_le_right _ _)))

end

end SemilinearP2

end Papers.arxiv_2511_21447
