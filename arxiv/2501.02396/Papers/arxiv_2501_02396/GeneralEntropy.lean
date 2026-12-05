module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.EntropyBasics

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Normal-Cone Optimality, Uniqueness, and Existence for Entropy Minimization (Section 4)

This module formalizes Lemmas 4.3–4.4 of Section 4 (*"Prerequisites from the general theory"*,
`Sonin_03.01.2025.tex`, lines 316–358) of Yuri Kabanov and Mikhail A. Sonin, *"On the
entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck stochastic volatility
model"* (`arXiv:2501.02396v1`), building on `Papers.«arxiv-2501.02396».EntropyBasics`:

1. **Normal-cone optimality criterion (`\label{A3}`) and uniqueness (Lemma 4.3)**: for
   $Z^o \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ with $J := \mathbb{E}[\varphi(Z^o)]$,
   $J^o = J \iff \exists \eta \in \mathcal{C}$ with $\mathbb{E}[\eta Z^o] = 0$ and
   $Z^o = e^{J - \eta}$ a.s., together with $P$-a.e. uniqueness of minimizers.
2. **Existence of an entropy-minimal density (Lemma 4.4)**: if $\mathcal{Z}$ is closed in
   convergence in probability and $\mathcal{Z}_\varphi \ne \emptyset$, there exists
   $Z^o \in \mathcal{Z}_\varphi$ with $\widehat{J}^o = \mathbb{E}[\varphi(Z^o)]$; when
   $\mathcal{Z}^e \cap \mathcal{Z}_\varphi \ne \emptyset$, Lemma 4.2 upgrades this to
   $Z^o \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ with $J^o = \mathbb{E}[\varphi(Z^o)]$.

## Main declarations

* `Papers.«arxiv-2501.02396».minEntropyOverEquiv_eq_iff_exists_normalCone`
* `Papers.«arxiv-2501.02396».ae_eq_of_isMin_entropy`
* `Papers.«arxiv-2501.02396».exists_minEntropyOverAll_of_isClosedInMeasure`
* `Papers.«arxiv-2501.02396».exists_minEntropy_of_isClosedInMeasure`

## Source correspondence

* Section 4, Lemma 4.3 (`\label{A3}`, lines 326–333) in `Sonin_03.01.2025.tex`:
  `minEntropyOverEquiv_eq_iff_exists_normalCone`, `ae_eq_of_isMin_entropy`.
* Section 4, Lemma 4.4 (lines 345–348) in `Sonin_03.01.2025.tex`:
  `exists_minEntropyOverAll_of_isClosedInMeasure`, `exists_minEntropy_of_isClosedInMeasure`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 6. Lemma 4.3 (`\label{A3}`): Normal-Cone Optimality Criterion and Uniqueness -/

/-- Normal-cone characterization of the entropy-minimal density (Lemma 4.3, `\label{A3}`): for
$Z^o \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ with $J := \mathbb{E}[\varphi(Z^o)]$,
$J^o = J$ if and only if there exists $\eta \in \mathcal{C}$ such that $\mathbb{E}[\eta Z^o] = 0$
and $Z^o = e^{J - \eta}$ $P$-a.s. -/
theorem minEntropyOverEquiv_eq_iff_exists_normalCone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z₀ : Ω → ℝ}
    (hZ₀ : Z₀ ∈ equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset) :
    minEntropyOverEquiv P Zset = ∫ ω, entropyPhi (Z₀ ω) ∂P ↔
      ∃ η ∈ entropyNormalCone P Zset,
        (∫ ω, η ω * Z₀ ω ∂P = 0) ∧
        (Z₀ =ᵐ[P] fun ω ↦ Real.exp ((∫ ω', entropyPhi (Z₀ ω') ∂P) - η ω)) := by
  let J : ℝ := ∫ ω, entropyPhi (Z₀ ω) ∂P
  rcases hZset.2.2 Z₀ hZ₀.1.1 with ⟨_, hZ₀_nn, hZ₀_one⟩
  have hZ₀_int := integrable_of_mem_probDensitySet hZset hZ₀.1.1
  constructor
  · intro hmin
    let η : Ω → ℝ := fun ω ↦ J - Real.log (Z₀ ω)
    have hZ₀_exp : Z₀ =ᵐ[P] fun ω ↦ Real.exp (J - η ω) := by
      filter_upwards [hZ₀.1.2] with ω hω
      dsimp [η]; rw [sub_sub_cancel, Real.exp_log hω]
    have hηZ₀_eq : (fun ω ↦ η ω * Z₀ ω) = fun ω ↦ J * Z₀ ω - entropyPhi (Z₀ ω) := by
      ext ω; dsimp only [η]; simp only [entropyPhi_apply]; ring
    have hηZ₀_zero : ∫ ω, η ω * Z₀ ω ∂P = 0 := by
      rw [hηZ₀_eq, integral_sub (hZ₀_int.const_mul J) hZ₀.2.2, integral_const_mul,
        hZ₀_one, mul_one]
      exact sub_self J
    refine ⟨η, fun Z hZ ↦ ?_, hηZ₀_zero, hZ₀_exp⟩
    rcases hZset.2.2 Z hZ.1 with ⟨_, hZ_nn, hZ_one⟩
    have hZ_int := integrable_of_mem_probDensitySet hZset hZ.1
    let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
    have ht_lt1 : ∀ n, t n < 1 := fun n ↦ by
      dsimp [t]; rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have ht_anti : Antitone t := fun m n hmn ↦
      one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hmn) 2)
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1) using 2
      funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    let g : ℕ → Ω → ℝ := fun n ω ↦
      (entropyPhi (Z ω) - entropyPhi (Z₀ ω)) -
        (entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω) - entropyPhi (Z₀ ω)) / t n
    let H : Ω → ℝ := fun ω ↦
      (entropyPhi (Z ω) - entropyPhi (Z₀ ω)) -
        (Z ω - Z₀ ω + Z ω * Real.log (Z₀ ω) - entropyPhi (Z₀ ω))
    have hg_nn : ∀ n, 0 ≤ᵐ[P] g n := fun n ↦ by
      filter_upwards [hZ_nn, hZ₀_nn] with ω h1 h2
      have hsl := entropyPhi_slope_mono h1 h2 (ht_pos n) (ht_lt1 n).le le_rfl
      simp only [one_mul, sub_self, zero_mul, add_zero, div_one] at hsl
      exact sub_nonneg.mpr hsl
    have hg_mono : ∀ᵐ ω ∂P, Monotone (fun n ↦ g n ω) := by
      filter_upwards [hZ_nn, hZ₀_nn] with ω h1 h2 m n hmn
      have hsl := entropyPhi_slope_mono h1 h2 (ht_pos n) (ht_anti hmn) (ht_lt1 m).le
      dsimp only [g]; linarith
    have hg_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ g n ω) atTop (𝓝 (H ω)) := by
      filter_upwards [hZ₀.1.2] with ω hω2_pos
      exact tendsto_const_nhds.sub (tendsto_slope_entropyPhi_interp hω2_pos ht_pos ht_lim)
    have hg_int : ∀ n, Integrable (g n) P := fun n ↦
      (hZ.2.sub hZ₀.2.2).sub
        (((integrable_entropyPhi_interp hZset hZ hZ₀.2 (ht_pos n).le (ht_lt1 n).le).sub
          hZ₀.2.2).div_const _)
    have hg_int_le : ∀ n, ∫ ω, g n ω ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P - J := by
      intro n
      have hZn_mem := convexCombo_mem_finiteEntropyDensitySet hZset hZ hZ₀.2
        (ht_pos n).le (ht_lt1 n).le
      have hZn_equiv : (fun ω ↦ t n * Z ω + (1 - t n) * Z₀ ω) ∈ equivDensitySet P Zset := by
        refine ⟨hZn_mem.1, ?_⟩
        filter_upwards [hZ_nn, hZ₀.1.2] with ω h1 h2
        exact add_pos_of_nonneg_of_pos (mul_nonneg (ht_pos n).le h1)
          (mul_pos (sub_pos.mpr (ht_lt1 n)) h2)
      have hJ_le : J ≤ ∫ ω, entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω) ∂P := by
        dsimp only [J]
        rw [← hmin]
        exact csInf_le (bddBelow_entropy_image hZset _ inter_subset_right)
          ⟨_, ⟨hZn_equiv, hZn_mem⟩, rfl⟩
      dsimp only [g]
      rw [integral_sub
          (f := fun ω ↦ entropyPhi (Z ω) - entropyPhi (Z₀ ω))
          (g := fun ω ↦ (entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω) - entropyPhi (Z₀ ω)) / t n)
          (hZ.2.sub hZ₀.2.2)
          (((integrable_entropyPhi_interp hZset hZ hZ₀.2 (ht_pos n).le (ht_lt1 n).le).sub
            hZ₀.2.2).div_const _),
        integral_div,
        integral_sub
          (f := fun ω ↦ entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω))
          (g := fun ω ↦ entropyPhi (Z₀ ω))
          (integrable_entropyPhi_interp hZset hZ hZ₀.2 (ht_pos n).le (ht_lt1 n).le)
          hZ₀.2.2,
        integral_sub
          (f := fun ω ↦ entropyPhi (Z ω))
          (g := fun ω ↦ entropyPhi (Z₀ ω))
          hZ.2 hZ₀.2.2]
      dsimp only [J] at hJ_le ⊢
      have hdiv_nn : 0 ≤ (∫ ω, entropyPhi (t n * Z ω + (1 - t n) * Z₀ ω) ∂P -
          ∫ ω, entropyPhi (Z₀ ω) ∂P) / t n :=
        div_nonneg (sub_nonneg.mpr hJ_le) (ht_pos n).le
      linarith
    have hH_aem : AEStronglyMeasurable H P :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hg_int n).aestronglyMeasurable) hg_tendsto
    have hH_nn : 0 ≤ᵐ[P] H := by
      filter_upwards [hg_nn 0, hg_mono, hg_tendsto] with ω h0 hmon hlim
      exact ge_of_tendsto' hlim fun n ↦ h0.trans (hmon (Nat.zero_le n))
    have hfatou := lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hg_int n).aemeasurable.ennreal_ofReal)
      (hg_mono.mono fun ω hmon m n hmn ↦ ENNReal.ofReal_le_ofReal (hmon hmn))
      (hg_tendsto.mono fun ω hlim ↦ ENNReal.tendsto_ofReal hlim)
    have hH_lint_le : ∫⁻ ω, ENNReal.ofReal (H ω) ∂P ≤
        ENNReal.ofReal (∫ ω, entropyPhi (Z ω) ∂P - J) := by
      refine le_of_tendsto' hfatou fun n ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nn n)]
      exact ENNReal.ofReal_le_ofReal (hg_int_le n)
    have hH_int : Integrable H P :=
      (lintegral_ofReal_ne_top_iff_integrable hH_aem hH_nn).mp
        (hH_lint_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hH_int_le : ∫ ω, H ω ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P - J := by
      have hJ_le_Z : 0 ≤ ∫ ω, entropyPhi (Z ω) ∂P - J := by
        linarith [integral_nonneg_of_ae (hg_nn 0), hg_int_le 0]
      rw [← ENNReal.ofReal_le_ofReal_iff hJ_le_Z,
        ofReal_integral_eq_lintegral_ofReal hH_int hH_nn]
      exact hH_lint_le
    have hZlog_eq : (fun ω ↦ Z ω * Real.log (Z₀ ω)) =
        fun ω ↦ entropyPhi (Z ω) - Z ω + Z₀ ω - H ω := by
      ext ω; dsimp [H]; ring
    have hZlog_int : Integrable (fun ω ↦ Z ω * Real.log (Z₀ ω)) P := by
      rw [hZlog_eq]; exact ((hZ.2.sub hZ_int).add hZ₀_int).sub hH_int
    have hηZ_eq : (fun ω ↦ η ω * Z ω) = fun ω ↦ J * Z ω - Z ω * Real.log (Z₀ ω) := by
      ext ω; dsimp [η]; ring
    refine ⟨by rw [hηZ_eq]; exact (hZ_int.const_mul J).sub hZlog_int, ?_⟩
    rw [hηZ_eq, integral_sub (hZ_int.const_mul J) hZlog_int, integral_const_mul,
      hZ_one, mul_one, hZlog_eq,
      integral_sub (f := fun ω ↦ entropyPhi (Z ω) - Z ω + Z₀ ω) (g := H)
        ((hZ.2.sub hZ_int).add hZ₀_int) hH_int,
      integral_add (f := fun ω ↦ entropyPhi (Z ω) - Z ω) (g := Z₀)
        (hZ.2.sub hZ_int) hZ₀_int,
      integral_sub (f := fun ω ↦ entropyPhi (Z ω)) (g := Z) hZ.2 hZ_int,
      hZ_one, hZ₀_one]
    linarith
  · rintro ⟨η, hη_cone, hηZ₀_zero, hZ₀_exp⟩
    refine le_antisymm
      (csInf_le (bddBelow_entropy_image hZset _ inter_subset_right) ⟨Z₀, hZ₀, rfl⟩)
      (le_csInf ⟨_, ⟨Z₀, hZ₀, rfl⟩⟩ ?_)
    rintro _ ⟨Z, hZ, rfl⟩
    rcases hZset.2.2 Z hZ.2.1 with ⟨_, hZ_nn, hZ_one⟩
    have hZ_int := integrable_of_mem_probDensitySet hZset hZ.2.1
    have hηZ := hη_cone Z hZ.2
    have hpt : ∀ᵐ ω ∂P,
        entropyPhi (Z₀ ω) + ((1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω + η ω * Z₀ ω) ≤
          entropyPhi (Z ω) := by
      filter_upwards [hZ₀.1.2, hZ_nn, hZ₀_exp] with ω hpos hnn hexp
      change Z₀ ω = Real.exp (J - η ω) at hexp
      have htan := entropyPhi_add_deriv_mul_sub_le hpos hnn
      rw [hexp, Real.log_exp] at htan
      rw [← hexp] at htan
      have halg : (J - η ω + 1) * (Z ω - Z₀ ω) =
          (1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω + η ω * Z₀ ω := by ring
      linarith
    have hdiff_int : Integrable (fun ω ↦
        (1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω + η ω * Z₀ ω) P :=
      ((((hZ_int.const_mul (1 + J)).sub (hZ₀_int.const_mul (1 + J))).sub hηZ.1).add
        (hη_cone Z₀ hZ₀.2).1)
    have hint : ∫ ω, (entropyPhi (Z₀ ω) +
        ((1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω + η ω * Z₀ ω)) ∂P ≤
        ∫ ω, entropyPhi (Z ω) ∂P :=
      integral_mono_ae (hZ₀.2.2.add hdiff_int) hZ.2.2 hpt
    rw [integral_add (f := fun ω ↦ entropyPhi (Z₀ ω))
        (g := fun ω ↦ (1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω + η ω * Z₀ ω)
        hZ₀.2.2 hdiff_int,
      integral_add (f := fun ω ↦ (1 + J) * Z ω - (1 + J) * Z₀ ω - η ω * Z ω)
        (g := fun ω ↦ η ω * Z₀ ω)
        (((hZ_int.const_mul (1 + J)).sub (hZ₀_int.const_mul (1 + J))).sub hηZ.1)
        (hη_cone Z₀ hZ₀.2).1,
      integral_sub (f := fun ω ↦ (1 + J) * Z ω - (1 + J) * Z₀ ω)
        (g := fun ω ↦ η ω * Z ω)
        ((hZ_int.const_mul (1 + J)).sub (hZ₀_int.const_mul (1 + J))) hηZ.1,
      integral_sub (f := fun ω ↦ (1 + J) * Z ω) (g := fun ω ↦ (1 + J) * Z₀ ω)
        (hZ_int.const_mul (1 + J)) (hZ₀_int.const_mul (1 + J)),
      integral_const_mul, integral_const_mul, hZ_one, hZ₀_one, hηZ₀_zero] at hint
    dsimp [J] at hint ⊢
    linarith [hηZ.2]

/-- $P$-a.e. uniqueness of entropy-minimal densities via strict convexity of $\varphi$. -/
theorem ae_eq_of_isMin_entropy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z₁ Z₂ : Ω → ℝ}
    (hZ₁ : Z₁ ∈ finiteEntropyDensitySet P Zset)
    (hZ₂ : Z₂ ∈ finiteEntropyDensitySet P Zset)
    (hmin₁ : ∀ Z ∈ finiteEntropyDensitySet P Zset,
      ∫ ω, entropyPhi (Z₁ ω) ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P)
    (hmin₂ : ∀ Z ∈ finiteEntropyDensitySet P Zset,
      ∫ ω, entropyPhi (Z₂ ω) ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P) :
    Z₁ =ᵐ[P] Z₂ := by
  have heq_val : ∫ ω, entropyPhi (Z₁ ω) ∂P = ∫ ω, entropyPhi (Z₂ ω) ∂P :=
    le_antisymm (hmin₁ Z₂ hZ₂) (hmin₂ Z₁ hZ₁)
  let Z_mid : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * Z₁ ω + (1 - (1 / 2 : ℝ)) * Z₂ ω
  have hZ_mid := convexCombo_mem_finiteEntropyDensitySet hZset hZ₁ hZ₂
    (t := 1 / 2) (by norm_num) (by norm_num)
  rcases hZset.2.2 Z₁ hZ₁.1 with ⟨_, hZ₁_nn, _⟩
  rcases hZset.2.2 Z₂ hZ₂.1 with ⟨_, hZ₂_nn, _⟩
  let gap : Ω → ℝ := fun ω ↦
    (1 / 2 : ℝ) * entropyPhi (Z₁ ω) + (1 / 2 : ℝ) * entropyPhi (Z₂ ω) - entropyPhi (Z_mid ω)
  have hgap_nn : 0 ≤ᵐ[P] gap := by
    filter_upwards [hZ₁_nn, hZ₂_nn] with ω h1 h2
    have h := entropyPhi_interp_le h1 h2 (t := 1 / 2) (by norm_num) (by norm_num)
    dsimp only [gap, Z_mid]
    norm_num at h ⊢
    exact h
  have hgap_int : Integrable gap P :=
    ((hZ₁.2.const_mul (1 / 2)).add (hZ₂.2.const_mul (1 / 2))).sub hZ_mid.2
  have hgap_le : ∫ ω, gap ω ∂P ≤ 0 := by
    dsimp only [gap]
    rw [integral_sub
        (f := fun ω ↦ (1 / 2 : ℝ) * entropyPhi (Z₁ ω) + (1 / 2 : ℝ) * entropyPhi (Z₂ ω))
        (g := fun ω ↦ entropyPhi (Z_mid ω))
        ((hZ₁.2.const_mul (1 / 2)).add (hZ₂.2.const_mul (1 / 2))) hZ_mid.2,
      integral_add
        (f := fun ω ↦ (1 / 2 : ℝ) * entropyPhi (Z₁ ω))
        (g := fun ω ↦ (1 / 2 : ℝ) * entropyPhi (Z₂ ω))
        (hZ₁.2.const_mul (1 / 2)) (hZ₂.2.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
    linarith [hmin₁ Z_mid hZ_mid]
  have hgap_zero : gap =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hgap_nn hgap_int).mp
      (le_antisymm hgap_le (integral_nonneg_of_ae hgap_nn))
  filter_upwards [hZ₁_nn, hZ₂_nn, hgap_zero] with ω h1 h2 h0
  by_contra hne
  have hstrict := strictConvexOn_entropyPhi.2 h1 h2 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • Z₁ ω + (1 / 2 : ℝ) • Z₂ ω = Z_mid ω := by
    dsimp [Z_mid, smul_eq_mul]; ring
  rw [hmid_eq] at hstrict
  simp only [Pi.zero_apply, gap, smul_eq_mul, entropyPhi_apply] at h0 hstrict
  linarith

/-! ### 7. Lemma 4.4: Existence of an Entropy-Minimal Density (lines 345–348) -/

private noncomputable def auxSqrtFn (x : ℝ) : ℝ :=
  x - Real.sqrt (x + 1)

private lemma auxSqrtFn_bounds {x : ℝ} (hx : 0 ≤ x) :
    -1 ≤ auxSqrtFn x ∧ auxSqrtFn x ≤ x := by
  have hsq : Real.sqrt (x + 1) ≤ x + 1 := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  dsimp [auxSqrtFn]
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg (x + 1)]⟩

private lemma auxSqrtFn_strongConvex {a b M : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) :
    (a - b) ^ 2 ≤ 32 * (M + 1) ^ 3 *
      ((auxSqrtFn a + auxSqrtFn b) / 2 - auxSqrtFn ((a + b) / 2)) := by
  let A : ℝ := Real.sqrt (a + 1)
  let B : ℝ := Real.sqrt (b + 1)
  let C : ℝ := Real.sqrt ((a + b) / 2 + 1)
  have hA2 : A ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = b + 1 := Real.sq_sqrt (by linarith)
  have hC2 : C ^ 2 = (a + b) / 2 + 1 := Real.sq_sqrt (by linarith)
  have hA_le : A ≤ M + 1 := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hB_le : B ≤ M + 1 := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hC_le : C ≤ M + 1 := by rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  have hgap : (auxSqrtFn a + auxSqrtFn b) / 2 - auxSqrtFn ((a + b) / 2) = C - (A + B) / 2 := by
    dsimp [auxSqrtFn, A, B, C]; ring
  have hprod1 : (C - (A + B) / 2) * (C + (A + B) / 2) = (A - B) ^ 2 / 4 := by
    calc (C - (A + B) / 2) * (C + (A + B) / 2)
        = C ^ 2 - (A + B) ^ 2 / 4 := by ring
      _ = ((a + b) / 2 + 1) - (A ^ 2 + 2 * A * B + B ^ 2) / 4 := by rw [hC2]; ring
      _ = (A ^ 2 + B ^ 2 - 2 * A * B) / 4 := by rw [hA2, hB2]; ring
      _ = (A - B) ^ 2 / 4 := by ring
  have hprod2 : (A - B) ^ 2 * (A + B) ^ 2 = (a - b) ^ 2 := by
    have hdiff : (A - B) * (A + B) = a - b := by
      calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        _ = a - b := by rw [hA2, hB2]; ring
    calc (A - B) ^ 2 * (A + B) ^ 2 = ((A - B) * (A + B)) ^ 2 := by ring
      _ = (a - b) ^ 2 := by rw [hdiff]
  have hgap_nn : 0 ≤ C - (A + B) / 2 := by
    have hpos : 0 < C + (A + B) / 2 := by
      have hC1 : 1 ≤ C := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith [Real.sqrt_nonneg (a + 1), Real.sqrt_nonneg (b + 1)]
    nlinarith [sq_nonneg (A - B)]
  have hAB_le : (A + B) ^ 2 ≤ 4 * (M + 1) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (a + 1), Real.sqrt_nonneg (b + 1)]
  have hCAB_le : C + (A + B) / 2 ≤ 2 * (M + 1) := by linarith
  rw [hgap]
  calc (a - b) ^ 2
      = (A - B) ^ 2 * (A + B) ^ 2 := hprod2.symm
    _ ≤ (A - B) ^ 2 * (4 * (M + 1) ^ 2) := mul_le_mul_of_nonneg_left hAB_le (sq_nonneg _)
    _ = 16 * (M + 1) ^ 2 * ((A - B) ^ 2 / 4) := by ring
    _ = 16 * (M + 1) ^ 2 * ((C - (A + B) / 2) * (C + (A + B) / 2)) := by rw [← hprod1]
    _ ≤ 16 * (M + 1) ^ 2 * ((C - (A + B) / 2) * (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCAB_le hgap_nn) (by positivity)
    _ = 32 * (M + 1) ^ 3 * (C - (A + B) / 2) := by ring

private lemma abs_sub_le_tail_add_quad {a b M δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) :
    |a - b| ≤
      (if M ≤ a then a else 0) + (if M ≤ b then b else 0) +
        (if a ≤ M ∧ b ≤ M then δ + (a - b) ^ 2 / δ else 0) := by
  by_cases hMa : M ≤ a
  · simp only [hMa, ↓reduceIte]
    have h1 : |a - b| ≤ a + b := by
      simpa [abs_of_nonneg ha, abs_of_nonneg hb] using abs_sub a b
    split_ifs with hMb hMab
    · linarith [div_nonneg (sq_nonneg (a - b)) hδ.le]
    · linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
      have h3 : 0 ≤ δ + (a - b) ^ 2 / δ := by positivity
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - b)]
      linarith
  · simp only [hMa, ↓reduceIte, zero_add]
    push Not at hMa
    by_cases hMb : b ≤ M
    · simp only [hMa.le, hMb, and_self, ↓reduceIte]
      have hsq : 0 ≤ (|a - b| - δ) ^ 2 := sq_nonneg _
      have habs2 : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
      have h2 : 2 * δ * |a - b| ≤ (a - b) ^ 2 + δ ^ 2 := by nlinarith
      have h3 : 0 ≤ (if M ≤ b then b else 0) := by split_ifs <;> linarith
      rw [← mul_le_mul_iff_of_pos_left hδ]
      calc δ * |a - b| ≤ 2 * δ * |a - b| := by nlinarith [abs_nonneg (a - b)]
        _ ≤ (a - b) ^ 2 + δ ^ 2 := h2
        _ = δ * (δ + (a - b) ^ 2 / δ) := by field_simp [hδ.ne']; ring
        _ ≤ δ * ((if M ≤ b then b else 0) + (δ + (a - b) ^ 2 / δ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ.le
    · push Not at hMb
      have hnot : ¬ (a ≤ M ∧ b ≤ M) := by rintro ⟨_, h2⟩; linarith
      simp only [hMb.le, hnot, ↓reduceIte, add_zero, abs_of_nonpos (by linarith : a - b ≤ 0)]
      linarith

private lemma tail_integral_le_of_entropyPhi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z : Ω → ℝ}
    (hZ : Z ∈ finiteEntropyDensitySet P Zset) {M : ℝ} (hM : 1 < M) :
    ∫ ω, (if M ≤ Z ω then Z ω else 0) ∂P ≤
      (∫ ω, entropyPhi (Z ω) ∂P + Real.exp (-1)) / Real.log M := by
  rcases hZset.2.2 Z hZ.1 with ⟨hZ_meas, hZ_nn, _⟩
  have hZ_int := integrable_of_mem_probDensitySet hZset hZ.1
  let Z' : Ω → ℝ := hZ_meas.mk Z
  have hZ_eq : Z =ᵐ[P] Z' := hZ_meas.ae_eq_mk
  let S : Set Ω := {ω | M ≤ Z' ω}
  have hS_meas : MeasurableSet S := measurableSet_Ici.preimage hZ_meas.measurable_mk
  have hind_int : Integrable (S.indicator Z') P :=
    (hZ_int.congr hZ_eq).indicator hS_meas
  have hae_eq : (fun ω ↦ if M ≤ Z ω then Z ω else 0) =ᵐ[P] S.indicator Z' := by
    filter_upwards [hZ_eq] with ω hω
    simp [S, Set.indicator, hω]
  have hle : ∫ ω, Real.log M * S.indicator Z' ω ∂P ≤
      ∫ ω, (entropyPhi (Z ω) + Real.exp (-1)) ∂P := by
    refine integral_mono_ae (hind_int.const_mul _) (hZ.2.add (integrable_const _)) ?_
    filter_upwards [hZ_nn, hZ_eq] with ω hω hωeq
    by_cases hωS : ω ∈ S
    · simp only [Set.indicator_of_mem hωS]
      have hM_Z : M ≤ Z ω := hωeq ▸ hωS
      have hlog : Real.log M ≤ Real.log (Z ω) := Real.log_le_log (zero_lt_one.trans hM) hM_Z
      have h1 : Real.log M * Z ω ≤ Z ω * Real.log (Z ω) := by nlinarith
      simp only [entropyPhi_apply, hωeq] at h1 ⊢
      linarith [Real.exp_pos (-1)]
    · simp only [Set.indicator_of_notMem hωS, mul_zero]
      linarith [neg_exp_neg_one_le_entropyPhi hω]
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ entropyPhi (Z ω)) (g := fun _ ↦ Real.exp (-1))
      hZ.2 (integrable_const _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, ← integral_congr_ae hae_eq] at hle
  rwa [le_div_iff₀ (Real.log_pos hM), mul_comm]

private lemma integrable_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fn {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; rw [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fn s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma convexHull_seq_entropy_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {Z_seq : ℕ → Ω → ℝ}
    (hZ_seq_mem : ∀ n, Z_seq n ∈ finiteEntropyDensitySet P Zset) {J_hat : ℝ}
    (hZ_seq_lt : ∀ n, ∫ ω, entropyPhi (Z_seq n ω) ∂P < J_hat + 1 / ((n : ℝ) + 1))
    {k : ℕ} {W : Ω → ℝ}
    (hW : W ∈ convexHull ℝ (range (fun i : ℕ ↦ Z_seq (k + i)))) :
    W ∈ finiteEntropyDensitySet P Zset ∧
      ∫ ω, entropyPhi (W ω) ∂P ≤ J_hat + 1 / ((k : ℝ) + 1) := by
  have hC_sub : convexHull ℝ (range (fun i : ℕ ↦ Z_seq (k + i))) ⊆ Zset :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact (hZ_seq_mem (k + i)).1) hZset.2.1
  have hW_Zset : W ∈ Zset := hC_sub hW
  rw [mem_convexHull_iff_exists_fintype] at hW
  rcases hW with ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, rfl⟩
  choose idx hidx using hz_mem
  rcases hZset.2.2 _ hW_Zset with ⟨hW_meas, hW_nn, _⟩
  have hgen_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ z i ω := fun i ↦
    (hZset.2.2 (z i) (hidx i ▸ (hZ_seq_mem (k + idx i)).1)).2.1
  have hgen_int : ∀ i, Integrable (fun ω ↦ entropyPhi (z i ω)) P := fun i ↦
    hidx i ▸ (hZ_seq_mem (k + idx i)).2
  have hpt : ∀ᵐ ω ∂P, entropyPhi ((∑ i, w i • z i) ω) ≤ ∑ i, w i * entropyPhi (z i ω) := by
    filter_upwards [ae_all_iff.mpr hgen_nn] with ω hω
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      convexOn_entropyPhi.map_sum_le (t := Finset.univ) (fun i _ ↦ hw_nn i) hw_sum (fun i _ ↦ hω i)
  have hsum_int : Integrable (fun ω ↦ ∑ i, w i * entropyPhi (z i ω)) P :=
    integrable_sum_fn _ _ fun i _ ↦ (hgen_int i).const_mul _
  have hdom : Integrable (fun ω ↦ max (Real.exp (-1)) (|∑ i, w i * entropyPhi (z i ω)|)) P :=
    (integrable_const _).sup hsum_int.norm
  have hW_ent_int : Integrable (fun ω ↦ entropyPhi ((∑ i, w i • z i) ω)) P := by
    refine hdom.mono' (continuous_entropyPhi.comp_aestronglyMeasurable hW_meas) ?_
    filter_upwards [hW_nn, hpt] with ω hω1 hω2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_exp_neg_one_le_entropyPhi hω1,
      le_max_left (Real.exp (-1)) (|∑ i, w i * entropyPhi (z i ω)|)],
      hω2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hint_le : ∫ ω, entropyPhi ((∑ i, w i • z i) ω) ∂P ≤ J_hat + 1 / ((k : ℝ) + 1) := by
    have h1 := (integral_mono_ae hW_ent_int hsum_int hpt).trans_eq
      (integral_sum_fn _ _ fun i _ ↦ (hgen_int i).const_mul _)
    have h2 : ∑ i, ∫ ω, w i * entropyPhi (z i ω) ∂P ≤
        ∑ i, w i * (J_hat + 1 / ((k : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
      rw [← hidx i]
      have hle_k : 1 / ((k + idx i : ℕ) + 1 : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (idx i)])
      linarith [hZ_seq_lt (k + idx i)]
    rw [← Finset.sum_mul, hw_sum, one_mul] at h2
    exact h1.trans h2
  exact ⟨⟨hW_Zset, hW_ent_int⟩, hint_le⟩

private lemma l1_cauchy_of_entropy_and_auxSqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset) {C : ℕ → Set (Ω → ℝ)}
    (hC_sub : ∀ k, C k ⊆ Zset) (hC_anti : Antitone C) (hC_conv : ∀ k, Convex ℝ (C k))
    {J_hat : ℝ} (hJ_nonneg : 0 ≤ J_hat + 1 + Real.exp (-1))
    {Z_tilde : ℕ → Ω → ℝ} (hZt_mem : ∀ k, Z_tilde k ∈ C k)
    (hZt_ent : ∀ k, Z_tilde k ∈ finiteEntropyDensitySet P Zset ∧
      ∫ ω, entropyPhi (Z_tilde k ω) ∂P ≤ J_hat + 1)
    (haux_int : ∀ W ∈ Zset, Integrable (fun ω ↦ auxSqrtFn (W ω)) P)
    {I : ℕ → ℝ} (hI_bdd : ∀ k, BddBelow ((fun W ↦ ∫ ω, auxSqrtFn (W ω) ∂P) '' C k))
    (hI_le_sInf : ∀ k, I k ≤ sInf ((fun W ↦ ∫ ω, auxSqrtFn (W ω) ∂P) '' C k))
    (hI_mono : Monotone I) (hI_cauchy : CauchySeq I)
    (hZt_lt : ∀ k, ∫ ω, auxSqrtFn (Z_tilde k ω) ∂P < I k + (1 / 2 : ℝ) ^ k) :
    CauchySeq (fun k ↦
      (integrable_of_mem_probDensitySet hZset (hC_sub k (hZt_mem k))).toL1 (Z_tilde k)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let B_const : ℝ := J_hat + 1 + Real.exp (-1)
  have hB_nn : 0 ≤ B_const := hJ_nonneg
  let M : ℝ := Real.exp (max 1 (8 * B_const / ε + 1))
  have hM_gt1 : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  have htail_bound : ∀ k, ∫ ω, (if M ≤ Z_tilde k ω then Z_tilde k ω else 0) ∂P ≤ ε / 8 := by
    intro k
    have hk1 : ∫ ω, entropyPhi (Z_tilde k ω) ∂P + Real.exp (-1) ≤ B_const := by
      dsimp only [B_const]
      linarith [(hZt_ent k).2]
    have hlog_gt : 8 * B_const / ε < Real.log M := by
      dsimp [M]; rw [Real.log_exp]; linarith [le_max_right (1 : ℝ) (8 * B_const / ε + 1)]
    refine (tail_integral_le_of_entropyPhi hZset (hZt_ent k).1 hM_gt1).trans ?_
    rw [div_le_iff₀ (Real.log_pos hM_gt1)]
    rw [div_lt_iff₀ hε] at hlog_gt
    linarith
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let C_quad : ℝ := 32 * (M + 1) ^ 3 / δ
  have hC_quad_pos : 0 < C_quad := by positivity
  rw [Metric.cauchySeq_iff] at hI_cauchy
  rcases hI_cauchy (δ / (3 * C_quad)) (by positivity) with ⟨N₁, hN₁⟩
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases ((tendsto_order.mp hpow_lim).2 (δ / (3 * C_quad)) (by positivity)).exists
    with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
  wlog hkm : k ≤ m generalizing k m
  · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hkm)
  have hI_diff : I m - I k ≤ δ / (3 * C_quad) := by
    have hdist := hN₁ m (le_of_max_le_left hm) k (le_of_max_le_left hk)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI_mono hkm))] at hdist
    exact hdist.le
  have hpow_k : (1 / 2 : ℝ) ^ k ≤ δ / (3 * C_quad) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hk)).trans hN₂.le
  have hpow_m : (1 / 2 : ℝ) ^ m ≤ δ / (3 * C_quad) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm).trans hpow_k
  let W_mid : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * Z_tilde k ω + (1 / 2 : ℝ) * Z_tilde m ω
  have hW_mid_mem : W_mid ∈ C k := by
    have h1 := (hC_conv k) (hZt_mem k) (hC_anti hkm (hZt_mem m))
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact h1
  have hI_le_mid : I k ≤ ∫ ω, auxSqrtFn (W_mid ω) ∂P :=
    (hI_le_sInf k).trans (csInf_le (hI_bdd k) ⟨W_mid, hW_mid_mem, rfl⟩)
  have hZk_int := integrable_of_mem_probDensitySet hZset (hC_sub k (hZt_mem k))
  have hZm_int := integrable_of_mem_probDensitySet hZset (hC_sub m (hZt_mem m))
  rcases hZset.2.2 _ (hC_sub k (hZt_mem k)) with ⟨hZk_meas, hZk_nn, _⟩
  rcases hZset.2.2 _ (hC_sub m (hZt_mem m)) with ⟨hZm_meas, hZm_nn, _⟩
  have haux_k := haux_int _ (hC_sub k (hZt_mem k))
  have haux_m := haux_int _ (hC_sub m (hZt_mem m))
  have haux_mid := haux_int _ (hC_sub k hW_mid_mem)
  let Zk' := hZk_meas.mk (Z_tilde k)
  let Zm' := hZm_meas.mk (Z_tilde m)
  let S_box : Set Ω := {ω | Zk' ω ≤ M ∧ Zm' ω ≤ M}
  have hS_box_meas : MeasurableSet S_box :=
    (measurableSet_Iic.preimage hZk_meas.measurable_mk).inter
      (measurableSet_Iic.preimage hZm_meas.measurable_mk)
  let fullQuad : Ω → ℝ := fun ω ↦
    δ + C_quad * ((auxSqrtFn (Z_tilde k ω) + auxSqrtFn (Z_tilde m ω)) / 2 - auxSqrtFn (W_mid ω))
  have hfullQuad_int : Integrable fullQuad P :=
    (integrable_const _).add ((((haux_k.add haux_m).div_const 2).sub haux_mid).const_mul _)
  have htail_k_int : Integrable (fun ω ↦ if M ≤ Z_tilde k ω then Z_tilde k ω else 0) P := by
    refine (hZk_int.indicator
      ((measurableSet_Ici (a := M)).preimage hZk_meas.measurable_mk)).congr ?_
    filter_upwards [hZk_meas.ae_eq_mk] with ω hω; simp [Set.indicator, hω]
  have htail_m_int : Integrable (fun ω ↦ if M ≤ Z_tilde m ω then Z_tilde m ω else 0) P := by
    refine (hZm_int.indicator
      ((measurableSet_Ici (a := M)).preimage hZm_meas.measurable_mk)).congr ?_
    filter_upwards [hZm_meas.ae_eq_mk] with ω hω; simp [Set.indicator, hω]
  have hpt_bound : ∀ᵐ ω ∂P,
      ‖Z_tilde m ω - Z_tilde k ω‖ ≤
        (if M ≤ Z_tilde k ω then Z_tilde k ω else 0) +
          (if M ≤ Z_tilde m ω then Z_tilde m ω else 0) + S_box.indicator fullQuad ω := by
    filter_upwards [hZk_nn, hZm_nn, hZk_meas.ae_eq_mk, hZm_meas.ae_eq_mk] with ω hk0 hm0 hkeq hmeq
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine (abs_sub_le_tail_add_quad (M := M) hk0 hm0 hδ).trans ?_
    gcongr
    by_cases hMkm : Z_tilde k ω ≤ M ∧ Z_tilde m ω ≤ M
    · have hωS : ω ∈ S_box := ⟨hkeq.symm.trans_le hMkm.1, hmeq.symm.trans_le hMkm.2⟩
      simp only [hMkm, and_self, ↓reduceIte, Set.indicator_of_mem hωS, fullQuad]
      gcongr
      have hsc := auxSqrtFn_strongConvex hk0 hMkm.1 hm0 hMkm.2
      have hmid_eq : (Z_tilde k ω + Z_tilde m ω) / 2 = W_mid ω := by dsimp [W_mid]; ring
      rw [hmid_eq] at hsc
      dsimp [C_quad]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
      exact hsc
    · have hωS : ω ∉ S_box := fun h ↦ hMkm ⟨by rw [hkeq]; exact h.1, by rw [hmeq]; exact h.2⟩
      simp [hMkm, Set.indicator_of_notMem hωS]
  have hquad_le : ∫ ω, S_box.indicator fullQuad ω ∂P ≤ ∫ ω, fullQuad ω ∂P := by
    refine integral_mono_ae (hfullQuad_int.indicator hS_box_meas) hfullQuad_int ?_
    filter_upwards [hZk_nn, hZm_nn] with ω hk0 hm0
    have hsc := auxSqrtFn_strongConvex hk0 (le_max_left (Z_tilde k ω) (Z_tilde m ω))
      hm0 (le_max_right (Z_tilde k ω) (Z_tilde m ω))
    have hmid_eq : (Z_tilde k ω + Z_tilde m ω) / 2 = W_mid ω := by dsimp [W_mid]; ring
    rw [hmid_eq] at hsc
    have hnn_gap : 0 ≤ (auxSqrtFn (Z_tilde k ω) + auxSqrtFn (Z_tilde m ω)) / 2 -
        auxSqrtFn (W_mid ω) := by
      have hpos : 0 < 32 * (max (Z_tilde k ω) (Z_tilde m ω) + 1) ^ 3 := by
        have : 0 ≤ max (Z_tilde k ω) (Z_tilde m ω) := hk0.trans (le_max_left _ _)
        positivity
      nlinarith [sq_nonneg (Z_tilde k ω - Z_tilde m ω)]
    have hfq_nn : 0 ≤ fullQuad ω := by dsimp [fullQuad]; positivity
    by_cases hωS : ω ∈ S_box
    · simp [Set.indicator_of_mem hωS]
    · simp [Set.indicator_of_notMem hωS, hfq_nn]
  have hdist_eq : dist (hZm_int.toL1 (Z_tilde m)) (hZk_int.toL1 (Z_tilde k)) =
      ∫ ω, ‖Z_tilde m ω - Z_tilde k ω‖ ∂P := by
    rw [dist_eq_norm, ← Integrable.toL1_sub,
      L1.norm_of_fun_eq_integral_norm (hZm_int.sub hZk_int)]
    rfl
  rw [hdist_eq]
  have hint_mono : ∫ ω, ‖Z_tilde m ω - Z_tilde k ω‖ ∂P ≤
      ∫ ω, ((if M ≤ Z_tilde k ω then Z_tilde k ω else 0) +
        (if M ≤ Z_tilde m ω then Z_tilde m ω else 0) + S_box.indicator fullQuad ω) ∂P :=
    integral_mono_ae (hZm_int.sub hZk_int).norm
      ((htail_k_int.add htail_m_int).add (hfullQuad_int.indicator hS_box_meas)) hpt_bound
  rw [integral_add
        (f := fun ω ↦ (if M ≤ Z_tilde k ω then Z_tilde k ω else 0) +
          (if M ≤ Z_tilde m ω then Z_tilde m ω else 0))
        (g := S_box.indicator fullQuad)
        (htail_k_int.add htail_m_int) (hfullQuad_int.indicator hS_box_meas),
      integral_add
        (f := fun ω ↦ if M ≤ Z_tilde k ω then Z_tilde k ω else 0)
        (g := fun ω ↦ if M ≤ Z_tilde m ω then Z_tilde m ω else 0)
        htail_k_int htail_m_int] at hint_mono
  have hint_all : ∫ ω, ‖Z_tilde m ω - Z_tilde k ω‖ ∂P ≤
      ε / 8 + ε / 8 + ∫ ω, fullQuad ω ∂P := by
    linarith [htail_bound k, htail_bound m]
  dsimp only [fullQuad] at hint_all
  rw [integral_add (f := fun _ ↦ δ) (g := fun ω ↦ C_quad *
        ((auxSqrtFn (Z_tilde k ω) + auxSqrtFn (Z_tilde m ω)) / 2 - auxSqrtFn (W_mid ω)))
      (integrable_const _) ((((haux_k.add haux_m).div_const 2).sub haux_mid).const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
    integral_sub (f := fun ω ↦ (auxSqrtFn (Z_tilde k ω) + auxSqrtFn (Z_tilde m ω)) / 2)
      (g := fun ω ↦ auxSqrtFn (W_mid ω))
      ((haux_k.add haux_m).div_const 2) haux_mid,
    integral_div,
    integral_add (f := fun ω ↦ auxSqrtFn (Z_tilde k ω))
      (g := fun ω ↦ auxSqrtFn (Z_tilde m ω)) haux_k haux_m] at hint_all
  have hthree : 3 * (δ / (3 * C_quad)) / 2 = δ / (2 * C_quad) := by
    field_simp [hC_quad_pos.ne']
  have hgap_int_le :
      (∫ ω, auxSqrtFn (Z_tilde k ω) ∂P + ∫ ω, auxSqrtFn (Z_tilde m ω) ∂P) / 2 -
        ∫ ω, auxSqrtFn (W_mid ω) ∂P ≤ δ / (2 * C_quad) := by
    linarith [hZt_lt k, hZt_lt m]
  have hC_quad_mul : C_quad * (δ / (2 * C_quad)) = δ / 2 := by field_simp [hC_quad_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hgap_int_le hC_quad_pos.le
  dsimp only [δ] at hint_all hC_quad_mul
  linarith

/-- Existence of an entropy-minimal density over $\mathcal{Z}_\varphi$ (Lemma 4.4, $\widehat{J}^o$
part): if $\mathcal{Z}$ is sequentially closed under convergence in probability and
$\mathcal{Z}_\varphi \ne \emptyset$, there exists $Z^o \in \mathcal{Z}_\varphi$ such that
$\widehat{J}^o = \mathbb{E}[\varphi(Z^o)]$. -/
theorem exists_minEntropyOverAll_of_isClosedInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset)
    (hfin_ne : (finiteEntropyDensitySet P Zset).Nonempty)
    (hclosed : ∀ (u : ℕ → Ω → ℝ) (Z : Ω → ℝ),
      (∀ n, u n ∈ Zset) → TendstoInMeasure P u atTop Z → AEStronglyMeasurable Z P → Z ∈ Zset) :
    ∃ Z₀ ∈ finiteEntropyDensitySet P Zset,
      minEntropyOverAll P Zset = ∫ ω, entropyPhi (Z₀ ω) ∂P := by
  let J_hat : ℝ := minEntropyOverAll P Zset
  have hbdd := bddBelow_entropy_image hZset _ Subset.rfl
  have hJ_lb : -Real.exp (-1) ≤ J_hat :=
    le_csInf (hfin_ne.image _) (by
      rintro _ ⟨W, hW, rfl⟩
      exact neg_exp_neg_one_le_integral_entropyPhi hZset hW)
  have hJ_nonneg : 0 ≤ J_hat + 1 + Real.exp (-1) := by linarith
  have hex_seq : ∀ n : ℕ, ∃ Z ∈ finiteEntropyDensitySet P Zset,
      ∫ ω, entropyPhi (Z ω) ∂P < J_hat + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rcases exists_lt_of_csInf_lt (hfin_ne.image _)
      (lt_add_of_pos_right J_hat (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      with ⟨_, ⟨Z, hZ, rfl⟩, hZ_lt⟩
    exact ⟨Z, hZ, hZ_lt⟩
  choose Z_seq hZ_seq_mem hZ_seq_lt using hex_seq
  let C : ℕ → Set (Ω → ℝ) := fun k ↦ convexHull ℝ (range (fun i : ℕ ↦ Z_seq (k + i)))
  have hC_sub_Zset : ∀ k, C k ⊆ Zset := fun k ↦
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact (hZ_seq_mem (k + i)).1) hZset.2.1
  have hC_anti : Antitone C := fun k m hkm ↦ convexHull_mono (by
    rintro _ ⟨i, rfl⟩
    refine ⟨(m - k) + i, ?_⟩
    have hnat : k + (m - k + i) = m + i := by omega
    exact congrArg Z_seq hnat)
  have hC_ne : ∀ k, (C k).Nonempty := fun k ↦ ⟨Z_seq k, subset_convexHull _ _ ⟨0, by simp⟩⟩
  have hC_ent_bound : ∀ k, ∀ W ∈ C k,
      W ∈ finiteEntropyDensitySet P Zset ∧
        ∫ ω, entropyPhi (W ω) ∂P ≤ J_hat + 1 / ((k : ℝ) + 1) := fun _ _ hW ↦
    convexHull_seq_entropy_bound hZset hZ_seq_mem hZ_seq_lt hW
  have haux_int : ∀ W ∈ Zset, Integrable (fun ω ↦ auxSqrtFn (W ω)) P ∧
      -1 ≤ ∫ ω, auxSqrtFn (W ω) ∂P ∧ ∫ ω, auxSqrtFn (W ω) ∂P ≤ 1 := by
    intro W hW
    rcases hZset.2.2 W hW with ⟨hW_meas, hW_nn, hW_one⟩
    have hW_int := integrable_of_mem_probDensitySet hZset hW
    have hcont : Continuous auxSqrtFn :=
      continuous_id.sub (Real.continuous_sqrt.comp (continuous_id.add continuous_const))
    have hint : Integrable (fun ω ↦ auxSqrtFn (W ω)) P := by
      refine ((integrable_const (1 : ℝ)).sup hW_int.norm).mono'
        (hcont.comp_aestronglyMeasurable hW_meas) ?_
      filter_upwards [hW_nn] with ω hω
      rcases auxSqrtFn_bounds hω with ⟨h1, h2⟩
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.sup_apply]
      exact ⟨by linarith [le_max_left (1 : ℝ) ‖W ω‖],
        h2.trans ((le_abs_self _).trans (le_max_right (1 : ℝ) ‖W ω‖))⟩
    have hlo : -1 ≤ ∫ ω, auxSqrtFn (W ω) ∂P := by
      have h1 := integral_mono_ae (integrable_const (-1 : ℝ)) hint
        (hW_nn.mono fun _ hω ↦ (auxSqrtFn_bounds hω).1)
      rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
    have hhi : ∫ ω, auxSqrtFn (W ω) ∂P ≤ 1 :=
      (integral_mono_ae hint hW_int (hW_nn.mono fun _ hω ↦ (auxSqrtFn_bounds hω).2)).trans_eq
        hW_one
    exact ⟨hint, hlo, hhi⟩
  let I : ℕ → ℝ := fun k ↦ sInf ((fun W ↦ ∫ ω, auxSqrtFn (W ω) ∂P) '' C k)
  have hI_bdd : ∀ k, BddBelow ((fun W ↦ ∫ ω, auxSqrtFn (W ω) ∂P) '' C k) := fun k ↦
    ⟨-1, by rintro _ ⟨W, hW, rfl⟩; exact (haux_int W (hC_sub_Zset k hW)).2.1⟩
  have hI_mono : Monotone I := fun _ _ hkm ↦
    csInf_le_csInf (hI_bdd _) ((hC_ne _).image _) (image_mono (hC_anti hkm))
  have hI_le1 : ∀ k, I k ≤ 1 := fun k ↦ by
    rcases hC_ne k with ⟨W, hW⟩
    exact (csInf_le (hI_bdd k) ⟨W, hW, rfl⟩).trans (haux_int W (hC_sub_Zset k hW)).2.2
  have hex_Ztilde : ∀ k : ℕ, ∃ W ∈ C k,
      ∫ ω, auxSqrtFn (W ω) ∂P < I k + (1 / 2 : ℝ) ^ k := fun k ↦ by
    rcases exists_lt_of_csInf_lt ((hC_ne k).image _)
      (lt_add_of_pos_right (I k) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))
      with ⟨_, ⟨W, hW, rfl⟩, hW_lt⟩
    exact ⟨W, hW, hW_lt⟩
  choose Z_tilde hZt_mem hZt_lt using hex_Ztilde
  have hI_cauchy : CauchySeq I :=
    (tendsto_atTop_ciSup hI_mono ⟨1, by rintro _ ⟨k, rfl⟩; exact hI_le1 k⟩).cauchySeq
  have hZt_cauchy := l1_cauchy_of_entropy_and_auxSqrt hZset hC_sub_Zset hC_anti
    (fun k ↦ convex_convexHull ℝ _) hJ_nonneg hZt_mem
    (fun k ↦ ⟨(hC_ent_bound k _ (hZt_mem k)).1, (hC_ent_bound k _ (hZt_mem k)).2.trans (by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      linarith)⟩)
    (fun W hW ↦ (haux_int W hW).1) hI_bdd (fun _ ↦ le_rfl) hI_mono hI_cauchy hZt_lt
  rcases cauchySeq_tendsto_of_complete hZt_cauchy with ⟨g_Lp, hg_lim⟩
  let Z₀ : Ω → ℝ := (g_Lp : Ω → ℝ)
  have hmeas_in_meas : TendstoInMeasure P Z_tilde atTop Z₀ :=
    (tendstoInMeasure_of_tendsto_Lp hg_lim).congr'
      (Eventually.of_forall fun k ↦ Integrable.coeFn_toL1 _) EventuallyEq.rfl
  have hZ₀_Zset : Z₀ ∈ Zset :=
    hclosed Z_tilde Z₀ (fun k ↦ hC_sub_Zset k (hZt_mem k)) hmeas_in_meas
      (Lp.aestronglyMeasurable g_Lp)
  rcases hmeas_in_meas.exists_seq_tendsto_ae with ⟨ns, hns_mono, hns_ae⟩
  let F_seq : ℕ → Ω → ℝ≥0∞ := fun i ω ↦
    ENNReal.ofReal (entropyPhi (Z_tilde (ns i) ω) + Real.exp (-1))
  let F_lim : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (entropyPhi (Z₀ ω) + Real.exp (-1))
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun i ↦ F_seq i ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [hns_ae] with ω hω
    exact ENNReal.tendsto_ofReal
      ((continuous_entropyPhi.continuousAt.tendsto.comp hω).add tendsto_const_nhds)
  have hF_aem : ∀ i, AEMeasurable (F_seq i) P := fun i ↦
    ((continuous_entropyPhi.comp_aestronglyMeasurable
      (hZset.2.2 _ (hC_sub_Zset (ns i) (hZt_mem (ns i)))).1).add
      aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
  have hfatou : ∫⁻ ω, F_lim ω ∂P ≤ liminf (fun i ↦ ∫⁻ ω, F_seq i ω ∂P) atTop :=
    (lintegral_congr_ae (hF_tendsto.mono fun _ hω ↦ hω.liminf_eq.symm)).trans_le
      (lintegral_liminf_le' (u := atTop) hF_aem)
  have hF_int_bound : ∀ i, ∫⁻ ω, F_seq i ω ∂P ≤
      ENNReal.ofReal (J_hat + 1 / ((ns i : ℝ) + 1) + Real.exp (-1)) := by
    intro i
    have hmem := (hC_ent_bound (ns i) (Z_tilde (ns i)) (hZt_mem (ns i))).1
    have hle := (hC_ent_bound (ns i) (Z_tilde (ns i)) (hZt_mem (ns i))).2
    have hnn : 0 ≤ᵐ[P] fun ω ↦ entropyPhi (Z_tilde (ns i) ω) + Real.exp (-1) := by
      filter_upwards [(hZset.2.2 _ hmem.1).2.1] with ω hω
      simp only [Pi.zero_apply]
      linarith [neg_exp_neg_one_le_entropyPhi hω]
    have hint_eq : ∫⁻ ω, F_seq i ω ∂P =
        ENNReal.ofReal (∫ ω, (entropyPhi (Z_tilde (ns i) ω) + Real.exp (-1)) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hmem.2.add (integrable_const _)) hnn).symm
    rw [hint_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (f := fun ω ↦ entropyPhi (Z_tilde (ns i) ω)) (g := fun _ ↦ Real.exp (-1))
      hmem.2 (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul]
    linarith
  have hrhs_tendsto : Tendsto
      (fun i ↦ ENNReal.ofReal (J_hat + 1 / ((ns i : ℝ) + 1) + Real.exp (-1)))
      atTop (𝓝 (ENNReal.ofReal (J_hat + Real.exp (-1)))) := by
    refine ENNReal.tendsto_ofReal ?_
    have hinv : Tendsto (fun i : ℕ ↦ 1 / ((ns i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop
    simpa using (tendsto_const_nhds.add hinv).add tendsto_const_nhds
  have hFlim_le : ∫⁻ ω, F_lim ω ∂P ≤ ENNReal.ofReal (J_hat + Real.exp (-1)) :=
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall hF_int_bound)
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq hrhs_tendsto.liminf_eq)
  have hZ₀_shift_nn : 0 ≤ᵐ[P] fun ω ↦ entropyPhi (Z₀ ω) + Real.exp (-1) := by
    filter_upwards [(hZset.2.2 Z₀ hZ₀_Zset).2.1] with ω hω
    simp only [Pi.zero_apply]
    linarith [neg_exp_neg_one_le_entropyPhi hω]
  have hZ₀_shift_aem : AEStronglyMeasurable (fun ω ↦ entropyPhi (Z₀ ω) + Real.exp (-1)) P :=
    (continuous_entropyPhi.comp_aestronglyMeasurable
      (hZset.2.2 Z₀ hZ₀_Zset).1).add aestronglyMeasurable_const
  have hZ₀_shift_int : Integrable (fun ω ↦ entropyPhi (Z₀ ω) + Real.exp (-1)) P :=
    (lintegral_ofReal_ne_top_iff_integrable hZ₀_shift_aem hZ₀_shift_nn).mp
      (hFlim_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hZ₀_ent_int : Integrable (fun ω ↦ entropyPhi (Z₀ ω)) P := by
    have heq : (fun ω ↦ entropyPhi (Z₀ ω)) =
        fun ω ↦ (entropyPhi (Z₀ ω) + Real.exp (-1)) - Real.exp (-1) := by ext ω; ring
    rw [heq]; exact hZ₀_shift_int.sub (integrable_const _)
  have hZ₀_fin : Z₀ ∈ finiteEntropyDensitySet P Zset := ⟨hZ₀_Zset, hZ₀_ent_int⟩
  have hZ₀_le_Jhat : ∫ ω, entropyPhi (Z₀ ω) ∂P ≤ J_hat := by
    have hnonneg_rhs : 0 ≤ J_hat + Real.exp (-1) := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hZ₀_shift_int hZ₀_shift_nn,
      ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
      integral_add (f := fun ω ↦ entropyPhi (Z₀ ω)) (g := fun _ ↦ Real.exp (-1))
        hZ₀_ent_int (integrable_const _),
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hFlim_le
    linarith
  exact ⟨Z₀, hZ₀_fin, le_antisymm (csInf_le hbdd ⟨Z₀, hZ₀_fin, rfl⟩) hZ₀_le_Jhat⟩

/-- Existence of an entropy-minimal equivalent density (Lemma 4.4): if $\mathcal{Z}$ is
sequentially closed under convergence in probability and $\mathcal{Z}^e \cap \mathcal{Z}_\varphi
\ne \emptyset$, there exists $Z^o \in \mathcal{Z}^e \cap \mathcal{Z}_\varphi$ such that
$J^o = \mathbb{E}[\varphi(Z^o)]$. -/
theorem exists_minEntropy_of_isClosedInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Zset : Set (Ω → ℝ)}
    (hZset : IsProbDensitySet P Zset)
    (heq_ne : (equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset).Nonempty)
    (hclosed : ∀ (u : ℕ → Ω → ℝ) (Z : Ω → ℝ),
      (∀ n, u n ∈ Zset) → TendstoInMeasure P u atTop Z → AEStronglyMeasurable Z P → Z ∈ Zset) :
    ∃ Z₀ ∈ equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset,
      minEntropyOverEquiv P Zset = ∫ ω, entropyPhi (Z₀ ω) ∂P := by
  rcases exists_minEntropyOverAll_of_isClosedInMeasure hZset
      (heq_ne.mono inter_subset_right) hclosed with ⟨Z₀, hZ₀_fin, hJhat_eq⟩
  have hmin_all : ∀ Z ∈ finiteEntropyDensitySet P Zset,
      ∫ ω, entropyPhi (Z₀ ω) ∂P ≤ ∫ ω, entropyPhi (Z ω) ∂P := fun Z hZ ↦
    hJhat_eq ▸ csInf_le (bddBelow_entropy_image hZset _ Subset.rfl) ⟨Z, hZ, rfl⟩
  rcases ae_pos_of_isMin_entropy hZset heq_ne hZ₀_fin hmin_all with ⟨hZ₀_equiv, _, hZ₀_eq_J⟩
  exact ⟨Z₀, ⟨hZ₀_equiv, hZ₀_fin⟩, hZ₀_eq_J.symm⟩

end Papers.arxiv_2501_02396

end
