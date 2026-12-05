module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_03867.MassConservation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Gelation Criterion and Upper Bound on Gelation Time

This module formalizes Theorem `mr` of Nicolas Fournier, *On gelation for the Smoluchowski
equation* (`arXiv:2501.03867v1`), establishing an explicit upper bound on the gelation time
$T_{\mathrm{gel}}(f)$ and finite-time gelation (`IsGelling f`) for weak solutions to the
Smoluchowski coagulation equation under the slab integrability condition
$\kappa := \int_{x_0}^\infty [H(a)]^{-1/2}\,da < \infty$, where
$H(a) = a \inf\{K(x, y) : x, y \in [a, ra]\}$.

## Main declarations

* `Papers.«arxiv-2501.03867».slabLowerBound`: the slab lower bound
  $H(a) = a \inf\{K(x, y) : x, y \in [a, ra]\}$, with nonnegativity, upper bound
  $H(a) \le a K(x, y)$ on $[a, ra]^2$, and monotonicity in the kernel $K$.
* `Papers.«arxiv-2501.03867».invSqrtSlabIntegral`,
  `Papers.«arxiv-2501.03867».HasGelationSlabCondition`,
  `Papers.«arxiv-2501.03867».gelationTimeBound`: the slab integral
  $\kappa = \int_{x_0}^\infty [H(a)]^{-1/2}\,da$, the gelation slab condition, and the upper
  bound $2 \kappa^2 \bigl(\frac{r}{r-1}\bigr)^2 M_1(f_0) /
  \bigl(\int_{(x_0, \infty)} (x - x_0)\,f_0(dx)\bigr)^2$.
* `Papers.«arxiv-2501.03867».IsWeakSolution.gelationTime_le`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.isGelling_of_hasGelationSlabCondition`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.isGelling_of_minorant`,
  `Papers.«arxiv-2501.03867».IsWeakSolution.isGelling_of_minorant_slabCondition`: the upper bound
  on the gelation time and finite-time gelation criteria under direct or minorant slab
  conditions.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Condition `\label{c2}` (lines 195–199): `slabLowerBound`, `invSqrtSlabIntegral`,
    `HasGelationSlabCondition`.
  * Theorem `\label{mr}` (lines 194–265) and equations `\label{uez}`, `\label{tac1}`,
    `\label{ib}`: `gelationTimeBound`, `IsWeakSolution.gelationTime_le`,
    `IsWeakSolution.isGelling_of_hasGelationSlabCondition`,
    `IsWeakSolution.isGelling_of_minorant`,
    `IsWeakSolution.isGelling_of_minorant_slabCondition`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Slab Lower Bound and Inverse Square-Root Integral -/

section SlabBound

/-- The slab lower bound $H(a) = a \inf\{K(x, y) : x, y \in [a, ra]\}$ associated with a binary
kernel $K$, scaling factor $r > 1$, and scale $a > 0$. -/
noncomputable def slabLowerBound (K : ℝ → ℝ → ℝ) (r a : ℝ) : ℝ :=
  a * sInf {z : ℝ | ∃ x ∈ Icc a (r * a), ∃ y ∈ Icc a (r * a), z = K x y}

/-- Definitional unfolding of `slabLowerBound`. -/
lemma slabLowerBound_def (K : ℝ → ℝ → ℝ) (r a : ℝ) :
    slabLowerBound K r a =
      a * sInf {z : ℝ | ∃ x ∈ Icc a (r * a), ∃ y ∈ Icc a (r * a), z = K x y} := rfl

@[simp, grind =]
lemma slabLowerBound_apply (K : ℝ → ℝ → ℝ) (r a : ℝ) :
    slabLowerBound K r a =
      a * sInf {z : ℝ | ∃ x, x ∈ Icc a (r * a) ∧ ∃ y, y ∈ Icc a (r * a) ∧ z = K x y} := rfl

private lemma slab_set_nonempty {K : ℝ → ℝ → ℝ} {r a : ℝ} (hr : 1 < r) (ha : 0 < a) :
    {z : ℝ | ∃ x ∈ Icc a (r * a), ∃ y ∈ Icc a (r * a), z = K x y}.Nonempty := by
  have har : a ≤ r * a := by nlinarith
  exact ⟨K a a, a, left_mem_Icc.mpr har, a, left_mem_Icc.mpr har, rfl⟩

private lemma slab_set_bddBelow {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    {r a : ℝ} (ha : 0 < a) :
    BddBelow {z : ℝ | ∃ x ∈ Icc a (r * a), ∃ y ∈ Icc a (r * a), z = K x y} :=
  ⟨0, by rintro z ⟨x, hx, y, hy, rfl⟩; exact hK.nonneg (ha.trans_le hx.1) (ha.trans_le hy.1)⟩

/-- Nonnegativity $0 \le H(a)$ of the slab lower bound for $a > 0$ and $r > 1$. -/
lemma slabLowerBound_nonneg {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    {r a : ℝ} (_hr : 1 < r) (ha : 0 < a) :
    0 ≤ slabLowerBound K r a := by
  rw [slabLowerBound_def]
  refine mul_nonneg ha.le (Real.sInf_nonneg ?_)
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact hK.nonneg (ha.trans_le hx.1) (ha.trans_le hy.1)

/-- Pointwise slab upper bound $H(a) \le a K(x, y)$ for all $x, y \in [a, ra]$ when $a > 0$. -/
theorem slabLowerBound_le_mul_kernel {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    {r a x y : ℝ} (ha : 0 < a) (hx : x ∈ Icc a (r * a)) (hy : y ∈ Icc a (r * a)) :
    slabLowerBound K r a ≤ a * K x y := by
  rw [slabLowerBound_def]
  exact mul_le_mul_of_nonneg_left
    (csInf_le (slab_set_bddBelow hK ha) ⟨x, hx, y, hy, rfl⟩) ha.le

/-- Monotonicity of `slabLowerBound` in the kernel: if $0 \le K_0 \le K$ on $(0, \infty)^2$, then
$H_{K_0}(a) \le H_K(a)$ for all $a > 0$ and $r > 1$. -/
theorem slabLowerBound_mono_kernel {K₀ K : ℝ → ℝ → ℝ} (hK₀ : IsMeasurableSymmKernel K₀)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {r a : ℝ} (hr : 1 < r) (ha : 0 < a) :
    slabLowerBound K₀ r a ≤ slabLowerBound K r a := by
  rw [slabLowerBound_def, slabLowerBound_def]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  refine le_csInf (slab_set_nonempty hr ha) ?_
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact (csInf_le (slab_set_bddBelow hK₀ ha) ⟨x, hx, y, hy, rfl⟩).trans
    (hK_le (ha.trans_le hx.1) (ha.trans_le hy.1))

/-- The inverse square-root slab integral $\kappa = \int_{x_0}^\infty [H(a)]^{-1/2}\,da$ in
$[0, \infty]$. -/
noncomputable def invSqrtSlabIntegral (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Ioi x₀, (ENNReal.ofReal (slabLowerBound K r a)) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `invSqrtSlabIntegral`. -/
lemma invSqrtSlabIntegral_def (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) :
    invSqrtSlabIntegral K x₀ r =
      ∫⁻ a in Ioi x₀, (ENNReal.ofReal (slabLowerBound K r a)) ^ (-(1 / 2 : ℝ)) := rfl

@[simp, grind =]
lemma invSqrtSlabIntegral_apply (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) :
    invSqrtSlabIntegral K x₀ r =
      ∫⁻ a in Ioi x₀, (ENNReal.ofReal (slabLowerBound K r a)) ^ (-2⁻¹ : ℝ) := by
  simp only [invSqrtSlabIntegral_def, one_div]

/-- Antitonicity of `invSqrtSlabIntegral` in the kernel: if $0 \le K_0 \le K$ on $(0, \infty)^2$,
then $\kappa_K \le \kappa_{K_0}$ for all $x_0 > 0$ and $r > 1$. -/
theorem invSqrtSlabIntegral_anti_kernel {K₀ K : ℝ → ℝ → ℝ} (hK₀ : IsMeasurableSymmKernel K₀)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {x₀ r : ℝ} (hx₀ : 0 < x₀) (hr : 1 < r) :
    invSqrtSlabIntegral K x₀ r ≤ invSqrtSlabIntegral K₀ x₀ r := by
  rw [invSqrtSlabIntegral_def, invSqrtSlabIntegral_def]
  refine setLIntegral_mono' measurableSet_Ioi fun a ha ↦ ?_
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (slabLowerBound_mono_kernel hK₀ hK_le hr (hx₀.trans ha)))
    (by norm_num)

/-- Finiteness of `invSqrtSlabIntegral` together with a.e.-measurability implies
$0 < H(a)$ for Lebesgue-almost every $a \in (x_0, \infty)$. -/
lemma ae_pos_slabLowerBound_of_invSqrtSlabIntegral_lt_top {K : ℝ → ℝ → ℝ} {x₀ r : ℝ}
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀)))
    (hκ : invSqrtSlabIntegral K x₀ r < ⊤) :
    ∀ᵐ a ∂volume.restrict (Ioi x₀), 0 < slabLowerBound K r a := by
  filter_upwards [ae_lt_top' (hH_meas.ennreal_ofReal.pow_const _) hκ.ne] with a ha
  by_contra! hle
  rw [ENNReal.ofReal_of_nonpos hle, ENNReal.zero_rpow_of_neg (by norm_num)] at ha
  exact lt_irrefl ⊤ ha

/-- Identification of `invSqrtSlabIntegral` with the Bochner integral
$\int_{x_0}^\infty [H(a)]^{-1/2}\,da$ when $H$ is a.e.-measurable and $\kappa < \infty$. -/
theorem ofReal_setIntegral_rpow_slabLowerBound {K : ℝ → ℝ → ℝ} {x₀ r : ℝ}
    (hH_meas : AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀)))
    (hκ : invSqrtSlabIntegral K x₀ r < ⊤) :
    ENNReal.ofReal (∫ a in Ioi x₀, (slabLowerBound K r a) ^ (-(1 / 2 : ℝ))) =
      invSqrtSlabIntegral K x₀ r := by
  have hae_pos := ae_pos_slabLowerBound_of_invSqrtSlabIntegral_lt_top hH_meas hκ
  have hae_eq :
      (fun a ↦ ENNReal.ofReal ((slabLowerBound K r a) ^ (-(1 / 2 : ℝ))))
        =ᵐ[volume.restrict (Ioi x₀)]
      fun a ↦ (ENNReal.ofReal (slabLowerBound K r a)) ^ (-(1 / 2 : ℝ)) :=
    hae_pos.mono fun _ ha ↦ (ENNReal.ofReal_rpow_of_pos ha).symm
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioi x₀)]
      fun a ↦ (slabLowerBound K r a) ^ (-(1 / 2 : ℝ)) :=
    hae_pos.mono fun _ ha ↦ Real.rpow_nonneg ha.le _
  have hint : IntegrableOn
      (fun a ↦ (slabLowerBound K r a) ^ (-(1 / 2 : ℝ))) (Ioi x₀) volume := by
    refine ⟨(hH_meas.pow_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hae_nonneg.mono fun _ ha ↦ Real.eNorm_eq_ofReal ha),
      lintegral_congr_ae hae_eq]
    exact hκ
  rw [ofReal_integral_eq_lintegral_ofReal hint hae_nonneg, lintegral_congr_ae hae_eq,
    invSqrtSlabIntegral_def]

/-- Fournier's slab integrability condition (`\label{c2}`): there exist $x_0 > 0$ and $r > 1$ such
that $a \mapsto H(a)$ is a.e.-measurable on $(x_0, \infty)$ and
$\kappa = \int_{x_0}^\infty [H(a)]^{-1/2}\,da < \infty$. -/
def HasGelationSlabCondition (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) : Prop :=
  0 < x₀ ∧ 1 < r ∧ AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀)) ∧
    invSqrtSlabIntegral K x₀ r < ⊤

/-- Definitional unfolding of `HasGelationSlabCondition`. -/
lemma hasGelationSlabCondition_def (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) :
    HasGelationSlabCondition K x₀ r ↔
      0 < x₀ ∧ 1 < r ∧ AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀)) ∧
        invSqrtSlabIntegral K x₀ r < ⊤ := Iff.rfl

@[simp, grind =]
lemma hasGelationSlabCondition_iff {K : ℝ → ℝ → ℝ} {x₀ r : ℝ} :
    HasGelationSlabCondition K x₀ r ↔
      0 < x₀ ∧ 1 < r ∧ AEMeasurable (slabLowerBound K r) (volume.restrict (Ioi x₀)) ∧
        invSqrtSlabIntegral K x₀ r < ⊤ := Iff.rfl

/-- Explicit upper bound on the gelation time in Theorem `mr`:
$2 \kappa^2 \bigl(\frac{r}{r - 1}\bigr)^2 M_1(f_0) /
\bigl(\int_{(x_0, \infty)} (x - x_0)\,f_0(dx)\bigr)^2$. -/
noncomputable def gelationTimeBound (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) (f₀ : Measure ℝ) : ℝ≥0∞ :=
  2 * (invSqrtSlabIntegral K x₀ r) ^ 2 * (ENNReal.ofReal (r / (r - 1))) ^ 2 *
    moment 1 f₀ / (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂f₀) ^ 2

/-- Definitional unfolding of `gelationTimeBound`. -/
lemma gelationTimeBound_def (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) (f₀ : Measure ℝ) :
    gelationTimeBound K x₀ r f₀ =
      2 * (invSqrtSlabIntegral K x₀ r) ^ 2 * (ENNReal.ofReal (r / (r - 1))) ^ 2 *
        moment 1 f₀ / (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂f₀) ^ 2 := rfl

@[simp, grind =]
lemma gelationTimeBound_apply (K : ℝ → ℝ → ℝ) (x₀ r : ℝ) (f₀ : Measure ℝ) :
    gelationTimeBound K x₀ r f₀ =
      2 * (invSqrtSlabIntegral K x₀ r) ^ 2 * (ENNReal.ofReal (r / (r - 1))) ^ 2 *
        moment 1 f₀ / (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂f₀) ^ 2 := rfl

private lemma excess_lintegral_pos {x₀ : ℝ} {μ : Measure ℝ} (hpos : 0 < μ (Ioi x₀)) :
    0 < ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ := by
  have hcover : Ioi x₀ = ⋃ n : ℕ, Ioi (x₀ + ((n : ℝ) + 1)⁻¹) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦
      lt_trans (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (x - x₀)⁻¹
    refine ⟨n, ?_⟩
    have hinv : ((n : ℝ) + 1)⁻¹ < x - x₀ :=
      (inv_lt_comm₀ (sub_pos.mpr hx) (by positivity)).mp (hn.trans_le (by linarith))
    linarith
  have hex : ∃ n : ℕ, 0 < μ (Ioi (x₀ + ((n : ℝ) + 1)⁻¹)) := by
    by_contra! hall
    exact hpos.ne' (hcover ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n))
  obtain ⟨n, hn⟩ := hex
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal δ * μ (Ioi (x₀ + δ)) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hn.ne'
    _ = ∫⁻ _ in Ioi (x₀ + δ), ENNReal.ofReal δ ∂μ := by simp
    _ ≤ ∫⁻ x in Ioi (x₀ + δ), ENNReal.ofReal (x - x₀) ∂μ :=
        setLIntegral_mono' measurableSet_Ioi fun x hx ↦
          ENNReal.ofReal_le_ofReal (by dsimp [δ] at hx ⊢; linarith [mem_Ioi.mp hx])
    _ ≤ ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ :=
        lintegral_mono_set (Ioi_subset_Ioi (by linarith [hδ]))

private lemma excess_lintegral_lt_top {x₀ : ℝ} (hx₀ : 0 < x₀) {μ : Measure ℝ}
    (hm : moment 1 μ < ⊤) :
    ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ < ⊤ := by
  calc ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ
      ≤ ∫⁻ x in Ioi x₀, ENNReal.ofReal x ∂μ :=
        setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂μ := lintegral_mono_set (Ioi_subset_Ioi hx₀.le)
    _ = moment 1 μ := (moment_one_eq μ).symm
    _ < ⊤ := hm

/-- Finiteness of `gelationTimeBound` under `HasGelationSlabCondition`, finite initial mass
$M_1(f_0) < \infty$, and positive tail mass $f_0((x_0, \infty)) > 0$. -/
theorem gelationTimeBound_lt_top {K : ℝ → ℝ → ℝ} {x₀ r : ℝ} {f₀ : Measure ℝ}
    (hSlab : HasGelationSlabCondition K x₀ r) (hm : moment 1 f₀ < ⊤)
    (hpos : 0 < f₀ (Ioi x₀)) :
    gelationTimeBound K x₀ r f₀ < ⊤ := by
  rcases hSlab with ⟨_, _, _, hκ⟩
  rw [gelationTimeBound_def]
  exact ENNReal.div_lt_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.pow_ne_top hκ.ne)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hm.ne)
    (pow_ne_zero 2 (excess_lintegral_pos hpos).ne')

end SlabBound

/-! ### Section 2: Slab Truncation, Tonelli, and Moment-Decomposition Estimates -/

section SlabEstimates

private lemma abs_testDiff_min_le_right {a x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) :
    |testDiff (fun u ↦ min u a) x y| ≤ a := by
  rw [abs_of_nonpos (testDiff_min_nonpos hx hy ha), testDiff_apply]
  have h1 : min x a ≤ min (x + y) a := min_le_min_right a (by linarith)
  have h2 : min y a ≤ a := min_le_right y a
  linarith

private lemma measurable_indicator_Ici {β : Type*} [MeasurableSpace β] [Zero β]
    {g : Ici (0 : ℝ) → β} (hg : Measurable g) :
    Measurable ((Ici (0 : ℝ)).indicator fun s : ℝ ↦ g ⟨max s 0, le_max_right _ _⟩) :=
  (hg.comp (measurable_id'.max measurable_const).subtype_mk).indicator measurableSet_Ici

private lemma setIntegral_Ioi_min_eq_toReal (μ : Measure ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi 0, min x a ∂μ = (∫⁻ x in Ioi 0, ENNReal.ofReal (min x a) ∂μ).toReal := by
  have haesm : AEStronglyMeasurable (fun x ↦ min x a) (μ.restrict (Ioi 0)) :=
    (isBoundedNonnegTestFun_min ha).measurable_indicator.stronglyMeasurable
      |>.aestronglyMeasurable.congr
      (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet)
  exact integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ le_min hx.le ha) haesm

private lemma ofReal_mul_measure_Icc_le_moment_one {μ : Measure ℝ} {r a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * μ (Icc a (r * a)) ≤ moment 1 μ := by
  calc ENNReal.ofReal a * μ (Icc a (r * a))
      = ∫⁻ _ in Icc a (r * a), ENNReal.ofReal a ∂μ := by simp
    _ ≤ ∫⁻ x in Icc a (r * a), ENNReal.ofReal x ∂μ :=
        setLIntegral_mono' measurableSet_Icc fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.1
    _ ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂μ := lintegral_mono_set fun _ hx ↦ ha.trans_le hx.1
    _ = moment 1 μ := (moment_one_eq μ).symm

private lemma measure_Icc_lt_top_of_moment_one_lt_top {μ : Measure ℝ} (hm : moment 1 μ < ⊤)
    {r a : ℝ} (ha : 0 < a) :
    μ (Icc a (r * a)) < ⊤ := by
  have hle := (ofReal_mul_measure_Icc_le_moment_one (r := r) ha).trans_lt hm
  rw [lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hle
  exact lt_irrefl ⊤ hle

private lemma isSFiniteKernel_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α γ) [IsSFiniteKernel κ] :
    IsSFiniteKernel (Kernel.mk (fun p : α × β ↦ κ p.1) (κ.measurable.comp measurable_fst)) := by
  refine ⟨⟨fun n ↦ Kernel.mk (fun p : α × β ↦ Kernel.seq κ n p.1)
      ((Kernel.seq κ n).measurable.comp measurable_fst),
    fun n ↦ ⟨⟨(Kernel.seq κ n).bound, (Kernel.seq κ n).bound_lt_top,
      fun p ↦ Kernel.measure_le_bound (Kernel.seq κ n) p.1 univ⟩⟩, ?_⟩⟩
  ext1 p; simp only [Kernel.coe_mk, Kernel.sum_apply, Kernel.measure_sum_seq]

private lemma isSFiniteKernel_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) [IsSFiniteKernel κ] :
    IsSFiniteKernel (Kernel.mk (fun p : α × β ↦ κ p.2) (κ.measurable.comp measurable_snd)) := by
  refine ⟨⟨fun n ↦ Kernel.mk (fun p : α × β ↦ Kernel.seq κ n p.2)
      ((Kernel.seq κ n).measurable.comp measurable_snd),
    fun n ↦ ⟨⟨(Kernel.seq κ n).bound, (Kernel.seq κ n).bound_lt_top,
      fun p ↦ Kernel.measure_le_bound (Kernel.seq κ n) p.2 univ⟩⟩, ?_⟩⟩
  ext1 p; simp only [Kernel.coe_mk, Kernel.sum_apply, Kernel.measure_sum_seq]

private lemma measurable_measure_Icc_slab {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    (r : ℝ) :
    Measurable (fun p : ℝ × Ici (0 : ℝ) ↦ f p.2 (Icc p.1 (r * p.1))) := by
  let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun s : Ici (0 : ℝ) ↦ f s) hf.measurable_on_Ici
  have : IsSFiniteKernel κ := hf.isSFiniteKernel hK hm
  let η : Kernel (ℝ × Ici (0 : ℝ)) ℝ :=
    Kernel.mk (fun p : ℝ × Ici (0 : ℝ) ↦ κ p.2) (κ.measurable.comp measurable_snd)
  have : IsSFiniteKernel η := isSFiniteKernel_snd κ
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.2 ≤ r * q.1}
  have hS : MeasurableSet S := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
  let g : (ℝ × Ici (0 : ℝ)) → ℝ → ℝ≥0∞ := fun p x ↦ S.indicator 1 (p.1, x)
  have hm_int : Measurable (fun p : ℝ × Ici (0 : ℝ) ↦ ∫⁻ x, g p x ∂(η p)) :=
    Measurable.lintegral_kernel_prod_right
      ((measurable_const.indicator hS).comp ((measurable_fst.fst).prodMk measurable_snd))
  have heq : (fun p : ℝ × Ici (0 : ℝ) ↦ f p.2 (Icc p.1 (r * p.1))) =
      fun p : ℝ × Ici (0 : ℝ) ↦ ∫⁻ x, g p x ∂(η p) := by
    ext p
    have hind : (fun x : ℝ ↦ g p x) = (Icc p.1 (r * p.1)).indicator 1 := by
      ext x; by_cases hx : x ∈ Icc p.1 (r * p.1)
      · have hq : (p.1, x) ∈ S := hx; simp [g, hx, hq]
      · have hq : (p.1, x) ∉ S := hx; simp [g, hx, hq]
    simp only [η, κ, Kernel.coe_mk]
    rw [hind, lintegral_indicator_one measurableSet_Icc]
  rwa [heq]

private lemma measurable_testDiff_min_mul_kernel {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) {a : ℝ} (ha : 0 ≤ a) :
    Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ ↦ testDiff (fun u ↦ min u a) p.1 p.2 * K p.1 p.2)) := by
  let ψi := (Ioi (0 : ℝ)).indicator (fun u ↦ min u a)
  have hψi : Measurable ψi := (isBoundedNonnegTestFun_min ha).measurable_indicator
  have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦ testDiff (fun u ↦ min u a) p.1 p.2 * K p.1 p.2) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p ↦
        (ψi (p.1 + p.2) - ψi p.1 - ψi p.2) *
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p) := by
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · rcases hxy with ⟨hx, hy⟩
      have hsum : x + y ∈ Ioi (0 : ℝ) := add_pos hx hy
      simp [ψi, hx, hy, hsum, testDiff_apply]
    · simp [hxy]
  rw [heq]
  exact (((((hψi.comp (measurable_fst.add measurable_snd)).sub
    (hψi.comp measurable_fst)).sub (hψi.comp measurable_snd)).mul
    hK.measurable_indicator)).indicator (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma measurable_ofReal_kernel_indicator {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) :
    Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2)) := by
  have heq : ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2)) =
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p ↦ ENNReal.ofReal ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p)) := by
    ext ⟨x, y⟩
    by_cases hxy : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · simp only [indicator_of_mem hxy, uncurry_apply_pair]
    · simp only [indicator_of_notMem hxy]
  rw [heq]
  exact (hK.measurable_indicator.ennreal_ofReal).indicator
    (measurableSet_Ioi.prod measurableSet_Ioi)

private lemma measurable_slice_kernel_lintegral {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (μ : Measure ℝ) [SigmaFinite μ] :
    Measurable ((Ioi (0 : ℝ)).indicator fun x ↦ ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂μ) := by
  let Gi : ℝ × ℝ → ℝ≥0∞ := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
    fun p ↦ ENNReal.ofReal (K p.1 p.2)
  have heq : ((Ioi (0 : ℝ)).indicator fun x ↦ ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂μ) =
      fun x : ℝ ↦ ∫⁻ y in Ioi 0, Gi (x, y) ∂μ := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
        (indicator_of_mem (mk_mem_prod hx hy) (fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2))).symm
    · rw [indicator_of_notMem hx, setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦
        indicator_of_notMem (fun h : (x, y) ∈ Ioi 0 ×ˢ Ioi 0 ↦ hx h.1) _, lintegral_zero]
  rw [heq]
  exact (measurable_ofReal_kernel_indicator hK).lintegral_prod_right'

private lemma integrableOn_collision_slice_of_lintegral_lt_top {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K) (μ : Measure ℝ) [SigmaFinite μ]
    {a : ℝ} (ha : 0 < a)
    (hfin : ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂μ ∂μ < ⊤) :
    IntegrableOn
      (fun x ↦ ∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂μ)
      (Ioi 0) μ := by
  let B : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun x ↦
    ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂μ
  have hB_fin : ∫⁻ x in Ioi 0, B x ∂μ < ⊤ := by
    rwa [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ indicator_of_mem hx _]
  have haesm : AEStronglyMeasurable
      (fun x ↦ ∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂μ) (μ.restrict (Ioi 0)) := by
    have hm := (measurable_testDiff_min_mul_kernel hK ha.le).stronglyMeasurable.integral_prod_right'
      (ν := μ.restrict (Ioi 0))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ indicator_of_mem (mk_mem_prod hx hy) _
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∀ x ∈ Ioi (0 : ℝ),
      ‖∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂μ‖ₑ ≤ ENNReal.ofReal a * B x := by
    intro x hx
    simp only [B, indicator_of_mem hx]
    calc ‖∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂μ‖ₑ
        ≤ ∫⁻ y in Ioi 0, ‖testDiff (fun u ↦ min u a) x y * K x y‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal a * ENNReal.ofReal (K x y) ∂μ := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy),
            ← ENNReal.ofReal_mul ha.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (abs_testDiff_min_le_right hx.le hy.le ha.le) (hK.nonneg hx hy))
      _ = ENNReal.ofReal a * ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂μ :=
          lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top
  calc ∫⁻ x in Ioi 0, ‖∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂μ‖ₑ ∂μ
      ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal a * B x ∂μ := setLIntegral_mono' measurableSet_Ioi hle
    _ = ENNReal.ofReal a * ∫⁻ x in Ioi 0, B x ∂μ :=
        lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fin

private lemma collision_slice_le_neg_slab {K₀ K : ℝ → ℝ → ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {f : ℝ → Measure ℝ} (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {r a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hfin_s : ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) < ⊤) :
    ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff (fun u ↦ min u a) x y * K x y ∂(f s) ∂(f s) ≤
      -(slabLowerBound K₀ r a * ((f s (Icc a (r * a))).toReal) ^ 2) := by
  have : SigmaFinite (f s) := hf.sigmaFinite hK hm hs
  let ind : ℝ → ℝ := (Icc a (r * a)).indicator (fun _ ↦ (1 : ℝ))
  have hfin := measure_Icc_lt_top_of_moment_one_lt_top (r := r) (a := a)
    ((hf.moment_one_le hK hs).trans_lt hm) ha
  have hind_int : IntegrableOn ind (Ioi 0) (f s) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const ((Measure.restrict_apply_le _ _).trans_lt hfin).ne
  have h1 : ∫ x in Ioi 0, ind x ∂(f s) = (f s (Icc a (r * a))).toReal := by
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr fun _ hx ↦ ha.trans_le (mem_Icc.mp hx).1,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hRHS_eq : ∫ x in Ioi 0, ∫ y in Ioi 0,
      -(slabLowerBound K₀ r a * (ind x * ind y)) ∂(f s) ∂(f s) =
      -(slabLowerBound K₀ r a * ((f s (Icc a (r * a))).toReal) ^ 2) := by
    simp_rw [integral_neg, integral_const_mul]
    rw [h1, integral_mul_const, h1, ← sq]
  have hRHS_int : IntegrableOn
      (fun x ↦ ∫ y in Ioi 0, -(slabLowerBound K₀ r a * (ind x * ind y)) ∂(f s))
      (Ioi 0) (f s) := by
    simp_rw [integral_neg, integral_const_mul]
    exact ((hind_int.mul_const _).const_mul _).neg
  rw [← hRHS_eq]
  refine integral_mono_ae
    (integrableOn_collision_slice_of_lintegral_lt_top hK (f s) ha hfin_s) hRHS_int ?_
  let Bx : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun x ↦
    ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s)
  have hBx_fin : ∫⁻ x, Bx x ∂(f s) < ⊤ := by
    rwa [lintegral_indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi]
  have hae_Bx : ∀ᵐ x ∂(f s).restrict (Ioi 0), Bx x < ⊤ :=
    ae_restrict_of_ae (ae_lt_top (measurable_slice_kernel_lintegral hK (f s)) hBx_fin.ne)
  refine hae_Bx.mp ((ae_restrict_mem measurableSet_Ioi).mono fun x hx hbx ↦ ?_)
  simp only [Bx, indicator_of_mem hx] at hbx
  have hy_int1 : IntegrableOn
      (fun y ↦ testDiff (fun u ↦ min u a) x y * K x y) (Ioi 0) (f s) := by
    have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator
        (fun y ↦ testDiff (fun u ↦ min u a) x y * K x y)) := by
      have heq : ((Ioi (0 : ℝ)).indicator (fun y ↦ testDiff (fun u ↦ min u a) x y * K x y)) =
          fun y ↦ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ ↦ testDiff (fun u ↦ min u a) p.1 p.2 * K p.1 p.2) (x, y) := by
        ext y; by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hx, hy]
      rw [heq]
      exact (measurable_testDiff_min_mul_kernel hK ha.le).comp
        (measurable_const.prodMk measurable_id)
    refine ⟨hm_ind.stronglyMeasurable.aestronglyMeasurable.congr
      (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet), ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y in Ioi 0, ‖testDiff (fun u ↦ min u a) x y * K x y‖ₑ ∂(f s)
        ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal a * ENNReal.ofReal (K x y) ∂(f s) := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy),
            ← ENNReal.ofReal_mul ha.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (abs_testDiff_min_le_right hx.le hy.le ha.le) (hK.nonneg hx hy))
      _ = ENNReal.ofReal a * ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) :=
          lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbx
  refine setIntegral_mono_on hy_int1
    ((hind_int.const_mul (ind x)).const_mul (slabLowerBound K₀ r a)).neg
    measurableSet_Ioi fun y hy ↦ ?_
  by_cases hxy : x ∈ Icc a (r * a) ∧ y ∈ Icc a (r * a)
  · have hdiff := testDiff_min_eq_neg ha.le hxy.1.1 hxy.2.1
    have hK_bound : slabLowerBound K₀ r a ≤ a * K x y :=
      (slabLowerBound_le_mul_kernel hK₀ ha hxy.1 hxy.2).trans
        (mul_le_mul_of_nonneg_left (hK_le hx hy) ha.le)
    simp only [ind, indicator_of_mem hxy.1, indicator_of_mem hxy.2, hdiff, mul_one]
    linarith
  · have hzero : ind x * ind y = 0 := by
      rw [not_and_or] at hxy
      rcases hxy with hx' | hy' <;> simp [ind, indicator_of_notMem ‹_›]
    rw [hzero, mul_zero, neg_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (testDiff_min_nonpos hx.le hy.le ha.le) (hK.nonneg hx hy)

private lemma integrableOn_slab_measure_sq {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {r a t : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s ↦ ((f s (Icc a (r * a))).toReal) ^ 2) (Ioc 0 t) volume ∧
      ENNReal.ofReal (∫ s in Ioc 0 t, ((f s (Icc a (r * a))).toReal) ^ 2) =
        ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2 := by
  have hsq_sub : Measurable (fun s : Ici (0 : ℝ) ↦ ((f s (Icc a (r * a))).toReal) ^ 2) :=
    (((measurable_measure_Icc_slab hK hf hm r).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal).pow_const 2
  have hsq_aesm : AEStronglyMeasurable
      (fun s ↦ ((f s (Icc a (r * a))).toReal) ^ 2) (volume.restrict (Ioc 0 t)) :=
    (measurable_indicator_Ici hsq_sub).stronglyMeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ by simp [hs.1.le])
  have hcongr : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (((f s (Icc a (r * a))).toReal) ^ 2) =
      ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hfin_s := measure_Icc_lt_top_of_moment_one_lt_top (r := r) (a := a)
      ((hf.moment_one_le hK hs.1.le).trans_lt hm) ha
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin_s.ne]
  have hfin_sq : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (((f s (Icc a (r * a))).toReal) ^ 2) < ⊤ := by
    rw [hcongr]
    have hbound_s : ∀ s ∈ Ioc (0 : ℝ) t,
        (f s (Icc a (r * a))) ^ 2 ≤ (moment 1 (f 0) / ENNReal.ofReal a) ^ 2 := by
      intro s hs
      refine pow_le_pow_left' ?_ 2
      have hle1 := (ofReal_mul_measure_Icc_le_moment_one (μ := f s) (r := r) ha).trans
        (hf.moment_one_le hK hs.1.le)
      rwa [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ha).ne')
        (Or.inl ENNReal.ofReal_ne_top)] at hle1
    calc ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2
        ≤ ∫⁻ _ in Ioc 0 t, (moment 1 (f 0) / ENNReal.ofReal a) ^ 2 :=
          setLIntegral_mono' measurableSet_Ioc hbound_s
      _ = (moment 1 (f 0) / ENNReal.ofReal a) ^ 2 * volume (Ioc 0 t) := by simp
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.pow_lt_top (ENNReal.div_lt_top hm.ne (ENNReal.ofReal_pos.mpr ha).ne'))
          measure_Ioc_lt_top
  have hint_sq : IntegrableOn
      (fun s ↦ ((f s (Icc a (r * a))).toReal) ^ 2) (Ioc 0 t) volume := by
    refine ⟨hsq_aesm, ?_⟩
    rw [HasFiniteIntegral,
      setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact hfin_sq
  exact ⟨hint_sq,
    (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hcongr⟩

private lemma measurable_double_setLIntegral_kernel_Ioi {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤) :
    Measurable (fun s : Ici (0 : ℝ) ↦
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s)) := by
  let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun s : Ici (0 : ℝ) ↦ f s) hf.measurable_on_Ici
  have : IsSFiniteKernel κ := hf.isSFiniteKernel hK hm
  let κ' : Kernel (Ici (0 : ℝ)) ℝ := κ.restrict (s := Ioi (0 : ℝ)) measurableSet_Ioi
  let η : Kernel (Ici (0 : ℝ) × ℝ) ℝ :=
    Kernel.mk (fun p : Ici (0 : ℝ) × ℝ ↦ κ' p.1) (κ'.measurable.comp measurable_fst)
  have : IsSFiniteKernel η := isSFiniteKernel_fst κ'
  let Gi := (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2)
  have hin : Measurable (fun p : Ici (0 : ℝ) × ℝ ↦ ∫⁻ y, Gi (p.2, y) ∂(η p)) :=
    Measurable.lintegral_kernel_prod_right
      ((measurable_ofReal_kernel_indicator hK).comp (measurable_fst.snd.prodMk measurable_snd))
  have hout : Measurable (fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s)) :=
    hin.lintegral_kernel_prod_right'
  have heq : (fun s : Ici (0 : ℝ) ↦
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s)) =
      fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s) := by
    ext s
    simp only [κ', κ, Kernel.restrict_apply, Kernel.coe_mk]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      (indicator_of_mem (mk_mem_prod hx hy) (fun p : ℝ × ℝ ↦ ENNReal.ofReal (K p.1 p.2))).symm
  rwa [heq]

private lemma slab_truncation_estimates {K₀ K : ℝ → ℝ → ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {f : ℝ → Measure ℝ} (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {r a t : ℝ} (hr : 1 < r) (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ x in Ioi 0, min x a ∂(f t) ≤ ∫ x in Ioi 0, min x a ∂(f 0)) ∧
      ENNReal.ofReal (slabLowerBound K₀ r a) * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2 ≤
        2 * moment 1 (f 0) := by
  have hH0 : 0 ≤ slabLowerBound K₀ r a := slabLowerBound_nonneg hK₀ hr ha
  obtain ⟨hsq_int, hlint_sq⟩ := integrableOn_slab_measure_sq hK hf hm (r := r) (t := t) ha
  have hcol_le :
      ∫ s in Ioc 0 t, ∫ x in Ioi 0, ∫ y in Ioi 0,
        testDiff (fun u ↦ min u a) x y * K x y ∂(f s) ∂(f s) ≤
      -(slabLowerBound K₀ r a * ∫ s in Ioc 0 t, ((f s (Icc a (r * a))).toReal) ^ 2) := by
    have hRHS_eq : ∫ s in Ioc 0 t,
        -(slabLowerBound K₀ r a * ((f s (Icc a (r * a))).toReal) ^ 2) =
        -(slabLowerBound K₀ r a * ∫ s in Ioc 0 t, ((f s (Icc a (r * a))).toReal) ^ 2) := by
      rw [integral_neg, integral_const_mul]
    rw [← hRHS_eq]
    refine integral_mono_ae
      (hf.integrableOn_collision_of_moment_one_lt_top hK hm (isBoundedNonnegTestFun_min ha.le) ht)
      (hsq_int.const_mul (slabLowerBound K₀ r a)).neg ?_
    let C : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator fun s : ℝ ↦
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f (max s 0)) ∂(f (max s 0))
    have hC_meas : Measurable C :=
      measurable_indicator_Ici (measurable_double_setLIntegral_kernel_Ioi hK hf hm)
    have hC_fin : ∫⁻ s in Ioc 0 t, C s < ⊤ := by
      have hcongr : ∫⁻ s in Ioc 0 t, C s =
          ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
          simp only [C, indicator_of_mem hs0, max_eq_left hs.1.le]
      rw [hcongr]
      exact hf.collision_lintegral_lt_top ht
    have hae_C : ∀ᵐ s ∂volume.restrict (Ioc 0 t), C s < ⊤ :=
      ae_lt_top' hC_meas.aemeasurable hC_fin.ne
    refine hae_C.mp ((ae_restrict_mem measurableSet_Ioc).mono fun s hs hcs ↦ ?_)
    have hs0 : s ∈ Ici (0 : ℝ) := hs.1.le
    simp only [C, indicator_of_mem hs0, max_eq_left hs.1.le] at hcs
    exact collision_slice_le_neg_slab hK₀ hK hK_le hf hm ha hs.1.le hcs
  have hwe := hf.integral_min_eq hm ha.le ht
  have hsq_nonneg : 0 ≤ ∫ s in Ioc 0 t, ((f s (Icc a (r * a))).toReal) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hmin_t_nonneg : 0 ≤ ∫ x in Ioi 0, min x a ∂(f t) :=
    setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ le_min hx.le ha.le
  have hmin_0_le : ∫ x in Ioi 0, min x a ∂(f 0) ≤ (moment 1 (f 0)).toReal := by
    rw [setIntegral_Ioi_min_eq_toReal (f 0) ha.le]
    refine ENNReal.toReal_mono hm.ne ?_
    rw [moment_one_eq]
    exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ a)
  refine ⟨by linarith [mul_nonneg hH0 hsq_nonneg], ?_⟩
  have henn_bound := ENNReal.ofReal_le_ofReal (by linarith :
    slabLowerBound K₀ r a * ∫ s in Ioc 0 t, ((f s (Icc a (r * a))).toReal) ^ 2 ≤
      2 * (moment 1 (f 0)).toReal)
  rwa [ENNReal.ofReal_mul hH0, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_toReal hm.ne, hlint_sq] at henn_bound

private lemma tonelli_sqrt_slab_lintegral_le {K₀ K : ℝ → ℝ → ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {x₀ r : ℝ} (hSlab₀ : HasGelationSlabCondition K₀ x₀ r)
    {f : ℝ → Measure ℝ} (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, ∫⁻ a in Ioi x₀,
        (ENNReal.ofReal (slabLowerBound K₀ r a)) ^ (1 / 2 : ℝ) *
          (f s (Icc a (r * a))) ^ 2 ≤
      2 * invSqrtSlabIntegral K₀ x₀ r * moment 1 (f 0) := by
  rcases hSlab₀ with ⟨hx₀, hr, hH_meas, hκ⟩
  let H : ℝ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (slabLowerBound K₀ r a)
  have hH_aem : AEMeasurable H (volume.restrict (Ioi x₀)) := hH_meas.ennreal_ofReal
  have hae_pos := ae_pos_slabLowerBound_of_invSqrtSlabIntegral_lt_top hH_meas hκ
  have hae_step :
      (fun a ↦ H a ^ (1 / 2 : ℝ) * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2) ≤ᵐ[
        volume.restrict (Ioi x₀)]
      fun a ↦ H a ^ (-(1 / 2 : ℝ)) * (2 * moment 1 (f 0)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_pos] with a ha ha_pos
    have hpow_eq : H a ^ (-(1 / 2 : ℝ)) * H a = H a ^ (1 / 2 : ℝ) := by
      dsimp [H]; rw [← slabLowerBound_def]
      conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal (slabLowerBound K₀ r a))]
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ha_pos).ne' ENNReal.ofReal_ne_top]
      norm_num
    have htrunc : H a * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2 ≤ 2 * moment 1 (f 0) :=
      (slab_truncation_estimates hK₀ hK hK_le hf hm hr (hx₀.trans ha) ht).2
    calc H a ^ (1 / 2 : ℝ) * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2
        = H a ^ (-(1 / 2 : ℝ)) * (H a * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2) := by
          rw [← mul_assoc, hpow_eq]
      _ ≤ H a ^ (-(1 / 2 : ℝ)) * (2 * moment 1 (f 0)) :=
          mul_le_mul_of_nonneg_left htrunc zero_le
  have hmeas_slab_prod : AEMeasurable
      (fun p : ℝ × ℝ ↦ (f p.2 (Icc p.1 (r * p.1))) ^ 2)
      ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioc 0 t))) := by
    let φ : ℝ × Ici (0 : ℝ) → ℝ≥0∞ := fun q ↦ (f q.2 (Icc q.1 (r * q.1))) ^ 2
    let S : Set (ℝ × ℝ) := univ ×ˢ Ici (0 : ℝ)
    let ψ : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p : ℝ × ℝ ↦ φ (p.1, ⟨max p.2 0, le_max_right _ _⟩)
    have hψ : Measurable ψ :=
      (((measurable_measure_Icc_slab hK hf hm r).pow_const 2).comp
        (measurable_fst.prodMk (measurable_snd.max measurable_const).subtype_mk)).indicator
        (MeasurableSet.univ.prod measurableSet_Ici)
    refine hψ.aemeasurable.congr ?_
    have hae_snd : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi x₀)).prod (volume.restrict (Ioc 0 t)),
        p.2 ∈ Ioc (0 : ℝ) t := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ p.2 ∈ Ioc (0 : ℝ) t} = univ ×ˢ (Ioc (0 : ℝ) t)ᶜ by
        ext ⟨_, _⟩; simp, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hae_snd] with p hp
    have hmem : p ∈ S := ⟨mem_univ _, hp.1.le⟩
    dsimp [ψ]; rw [indicator_of_mem hmem]; dsimp [φ]; simp [max_eq_left hp.1.le]
  have hmeas_joint : AEMeasurable
      (Function.uncurry fun a s ↦ H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2)
      ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioc 0 t))) :=
    ((hH_aem.pow_const _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      hmeas_slab_prod
  calc ∫⁻ s in Ioc 0 t, ∫⁻ a in Ioi x₀, H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2
      = ∫⁻ a in Ioi x₀, ∫⁻ s in Ioc 0 t, H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2 :=
        (lintegral_lintegral_swap hmeas_joint).symm
    _ = ∫⁻ a in Ioi x₀, H a ^ (1 / 2 : ℝ) * ∫⁻ s in Ioc 0 t, (f s (Icc a (r * a))) ^ 2 :=
        setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    _ ≤ ∫⁻ a in Ioi x₀, H a ^ (-(1 / 2 : ℝ)) * (2 * moment 1 (f 0)) := lintegral_mono_ae hae_step
    _ = (∫⁻ a in Ioi x₀, H a ^ (-(1 / 2 : ℝ))) * (2 * moment 1 (f 0)) :=
        lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by norm_num) hm.ne)
    _ = 2 * invSqrtSlabIntegral K₀ x₀ r * moment 1 (f 0) := by
        rw [← invSqrtSlabIntegral_def]; ring

private lemma moment_one_eq_trunc_add_excess {μ : Measure ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀) :
    moment 1 μ =
      (∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂μ) +
        (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ) := by
  have hind : (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂μ) =
      ∫⁻ x in Ioi 0, (Ioi x₀).indicator (fun u ↦ ENNReal.ofReal (u - x₀)) x ∂μ := by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx₀.le)]
  rw [moment_one_eq, hind,
    ← lintegral_add_left ((measurable_id'.min measurable_const).ennreal_ofReal)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  by_cases hxx₀ : x ∈ Ioi x₀
  · have hlt : x₀ < x := hxx₀
    rw [indicator_of_mem hxx₀, min_eq_right hlt.le,
      ← ENNReal.ofReal_add hx₀.le (sub_nonneg.mpr hlt.le)]
    ring_nf
  · rw [indicator_of_notMem hxx₀, min_eq_left (not_lt.mp hxx₀), add_zero]

private lemma excess_mass_ge_of_lt_gelationTime {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {x₀ s : ℝ} (hx₀ : 0 < x₀) (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < gelationTime f) :
    ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f 0) ≤
      ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s) := by
  have hmom_eq := hf.moment_one_eq_of_lt_gelationTime hK hs hlt
  rw [moment_one_eq_trunc_add_excess hx₀, moment_one_eq_trunc_add_excess hx₀] at hmom_eq
  have hA0_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f 0) < ⊤ := by
    calc ∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f 0)
        ≤ moment 1 (f 0) := by
          rw [moment_one_eq]
          exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < ⊤ := hm
  have hAs_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f s) < ⊤ := by
    calc ∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f s)
        ≤ moment 1 (f s) := by
          rw [moment_one_eq]
          exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < ⊤ := (hf.moment_one_le hK hs).trans_lt hm
  have hreal_le := (slab_truncation_estimates hK hK (fun _ _ _ _ ↦ le_rfl) hf hm
    (by norm_num : (1 : ℝ) < 2) hx₀ hs).1
  rw [setIntegral_Ioi_min_eq_toReal (f s) hx₀.le,
    setIntegral_Ioi_min_eq_toReal (f 0) hx₀.le] at hreal_le
  have hA_le := (ENNReal.toReal_le_toReal hAs_fin.ne hA0_fin.ne).mp hreal_le
  have hsum_le :
      (∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f 0)) +
        (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f 0)) ≤
      (∫⁻ x in Ioi 0, ENNReal.ofReal (min x x₀) ∂(f 0)) +
        (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) := by
    rw [← hmom_eq]; gcongr
  exact (ENNReal.add_le_add_iff_left hA0_fin.ne).mp hsum_le

private lemma slab_overlap_lintegral_ge {x₀ r x : ℝ} (hx₀ : 0 < x₀) (hr : 1 < r) (hx : x₀ < x) :
    ENNReal.ofReal ((r - 1) / r) * ENNReal.ofReal (x - x₀) ≤
      ∫⁻ a in Ioi x₀, (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x := by
  have hr0 : 0 < r := by linarith
  let c : ℝ := max x₀ (x / r)
  have hcx : c ≤ x := max_le hx.le ((div_le_iff₀ hr0).mpr (by nlinarith [hx₀.trans hx]))
  have hvol : ENNReal.ofReal (x - c) ≤
      ∫⁻ a in Ioi x₀, (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x := by
    calc ENNReal.ofReal (x - c)
        = volume (Ioc c x) := (Real.volume_Ioc).symm
      _ = ∫⁻ _ in Ioc c x, (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ a in Ioc c x, (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x :=
          setLIntegral_mono' measurableSet_Ioc fun a ha ↦ by
            have hmem : x ∈ Icc a (r * a) :=
              ⟨ha.2, (div_le_iff₀' hr0).mp ((le_max_right x₀ (x / r)).trans ha.1.le)⟩
            simp [indicator_of_mem hmem]
      _ ≤ ∫⁻ a in Ioi x₀, (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x :=
          lintegral_mono_set fun _ ha ↦ (le_max_left x₀ (x / r)).trans_lt ha.1
  have hreal : ((r - 1) / r) * (x - x₀) ≤ x - c := by
    dsimp [c]
    rcases le_total x₀ (x / r) with hle | hle
    · rw [max_eq_right hle, show x - x / r = ((r - 1) / r) * x by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hr0.le)
    · rw [max_eq_left hle]
      have hcoef : (r - 1) / r ≤ 1 := (div_le_one hr0).mpr (by linarith)
      nlinarith [sub_pos.mpr hx]
  rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) hr0.le)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans hvol

private lemma lintegral_measure_Icc_slab_ge {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {x₀ r s : ℝ} (hx₀ : 0 < x₀) (hr : 1 < r) (hs : 0 ≤ s) :
    ENNReal.ofReal ((r - 1) / r) * (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ≤
      ∫⁻ a in Ioi x₀, f s (Icc a (r * a)) := by
  have : SigmaFinite (f s) := hf.sigmaFinite hK hm hs
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ q.2 ∧ q.2 ≤ r * q.1}
  have hS : MeasurableSet S := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
  have hmeas_ind : Measurable (Function.uncurry fun (x a : ℝ) ↦
      (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x) := by
    have heq : (Function.uncurry fun (x a : ℝ) ↦ (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x) =
        fun p : ℝ × ℝ ↦ S.indicator 1 (p.2, p.1) := by
      ext ⟨x, a⟩
      by_cases hx : x ∈ Icc a (r * a)
      · have hq : (a, x) ∈ S := hx; simp [S, hx, hq]
      · have hq : (a, x) ∉ S := hx; simp [S, hx, hq]
    rw [heq]
    exact (measurable_const.indicator hS).comp (measurable_snd.prodMk measurable_fst)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae_step :
      (fun x ↦ ENNReal.ofReal ((r - 1) / r) * ENNReal.ofReal (x - x₀))
        ≤ᵐ[(f s).restrict (Ioi x₀)]
      fun x ↦ ∫⁻ a in Ioi x₀, (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact slab_overlap_lintegral_ge hx₀ hr hx
  have hmeas_ind' : AEMeasurable
      (Function.uncurry fun x a ↦ (Icc a (r * a)).indicator (1 : ℝ → ℝ≥0∞) x)
      (((f s).restrict (Ioi x₀)).prod (volume.restrict (Ioi x₀))) :=
    hmeas_ind.aemeasurable
  refine (lintegral_mono_ae hae_step).trans ((lintegral_lintegral_swap hmeas_ind').trans_le ?_)
  refine setLIntegral_mono' measurableSet_Ioi fun a _ ↦ ?_
  exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator_one measurableSet_Icc)

private lemma cauchy_schwarz_slab_sq_le {K₀ K : ℝ → ℝ → ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    {x₀ r : ℝ} (hSlab₀ : HasGelationSlabCondition K₀ x₀ r)
    {f : ℝ → Measure ℝ} (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (ENNReal.ofReal ((r - 1) / r)) ^ 2 *
        ∫⁻ s in Ioc 0 t, (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 ≤
      2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * moment 1 (f 0) := by
  rcases hSlab₀ with ⟨hx₀, hr, hH_meas, hκ⟩
  let H : ℝ → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (slabLowerBound K₀ r a)
  have hH_aem : AEMeasurable H (volume.restrict (Ioi x₀)) := hH_meas.ennreal_ofReal
  have hae_pos := ae_pos_slabLowerBound_of_invSqrtSlabIntegral_lt_top hH_meas hκ
  have hpointwise_s : ∀ s ∈ Ioc (0 : ℝ) t,
      (ENNReal.ofReal ((r - 1) / r)) ^ 2 *
          (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 ≤
        invSqrtSlabIntegral K₀ x₀ r *
          ∫⁻ a in Ioi x₀, H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2 := by
    intro s hs
    have hF_meas : Measurable (fun a : ℝ ↦ f s (Icc a (r * a))) :=
      (measurable_measure_Icc_slab hK hf hm r).comp
        (measurable_id.prodMk (measurable_const (a := (⟨s, hs.1.le⟩ : Ici (0 : ℝ)))))
    let u : ℝ → ℝ≥0∞ := fun a ↦ H a ^ (-(1 / 2 : ℝ))
    let v : ℝ → ℝ≥0∞ := fun a ↦ H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2
    have hae_uv : (fun a ↦ f s (Icc a (r * a))) =ᵐ[volume.restrict (Ioi x₀)]
        fun a ↦ u a ^ (1 / 2 : ℝ) * v a ^ (1 / 2 : ℝ) := by
      filter_upwards [hae_pos] with a ha_pos
      dsimp [u, v]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      rw [← mul_assoc,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ha_pos).ne' ENNReal.ofReal_ne_top]
      norm_num
    have hcs : ∫⁻ a in Ioi x₀, f s (Icc a (r * a)) ≤
        (∫⁻ a in Ioi x₀, u a) ^ (1 / 2 : ℝ) * (∫⁻ a in Ioi x₀, v a) ^ (1 / 2 : ℝ) := by
      rw [lintegral_congr_ae hae_uv]
      exact ENNReal.lintegral_mul_norm_pow_le (hH_aem.pow_const _)
        ((hH_aem.pow_const _).mul (hF_meas.aemeasurable.pow_const 2))
        (by norm_num) (by norm_num) (by norm_num)
    have hsq := pow_le_pow_left'
      ((lintegral_measure_Icc_slab_ge hK hf hm hx₀ hr hs.1.le).trans hcs) 2
    rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul] at hsq
    norm_num at hsq
    exact hsq
  calc (ENNReal.ofReal ((r - 1) / r)) ^ 2 *
          ∫⁻ s in Ioc 0 t, (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2
      = ∫⁻ s in Ioc 0 t, (ENNReal.ofReal ((r - 1) / r)) ^ 2 *
          (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 :=
        (lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).symm
    _ ≤ ∫⁻ s in Ioc 0 t, invSqrtSlabIntegral K₀ x₀ r *
          ∫⁻ a in Ioi x₀, H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2 :=
        setLIntegral_mono' measurableSet_Ioc hpointwise_s
    _ = invSqrtSlabIntegral K₀ x₀ r *
          ∫⁻ s in Ioc 0 t, ∫⁻ a in Ioi x₀, H a ^ (1 / 2 : ℝ) * (f s (Icc a (r * a))) ^ 2 :=
        lintegral_const_mul' _ _ hκ.ne
    _ ≤ invSqrtSlabIntegral K₀ x₀ r * (2 * invSqrtSlabIntegral K₀ x₀ r * moment 1 (f 0)) :=
        mul_le_mul_of_nonneg_left
          (tonelli_sqrt_slab_lintegral_le hK₀ hK hK_le ⟨hx₀, hr, hH_meas, hκ⟩ hf hm ht)
          zero_le
    _ = 2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * moment 1 (f 0) := by ring

end SlabEstimates

/-! ### Section 3: Main Gelation Theorems -/

section GelationTheorems

private lemma le_of_forall_ofReal_lt {T B : ℝ≥0∞}
    (h : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ENNReal.ofReal t ≤ B) :
    T ≤ B := by
  by_contra! hBT
  have hB_lt : B < ⊤ := hBT.trans_le le_top
  have hB_eq : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB_lt.ne).symm
  rcases eq_top_or_lt_top T with rfl | hT_lt
  · have h1 := h (B.toReal + 1) (by positivity) ENNReal.ofReal_lt_top
    nth_rw 2 [hB_eq] at h1
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  · have hlt_real : B.toReal < T.toReal := (ENNReal.toReal_lt_toReal hB_lt.ne hT_lt.ne).mpr hBT
    let s : ℝ := (B.toReal + T.toReal) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith [ENNReal.toReal_nonneg (a := B)]
    have hBs : B < ENNReal.ofReal s := by
      rw [hB_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by dsimp [s]; linarith)
    have hsT : ENNReal.ofReal s < T := by
      rw [← ENNReal.ofReal_toReal hT_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (ENNReal.toReal_pos (pos_of_gt hBT).ne' hT_lt.ne)).mpr (by dsimp [s]; linarith)
    exact not_lt_of_ge (h s hs_pos.le hsT) hBs

/-- Upper bound on the gelation time via a minorant kernel $K_0 \le K$: if
`HasGelationSlabCondition K₀ x₀ r` holds, $M_1(f_0) < \infty$, and $f_0((x_0, \infty)) > 0$, then
$T_{\mathrm{gel}}(f)$ is bounded above by `gelationTimeBound K₀ x₀ r (f 0)`. -/
theorem IsWeakSolution.gelationTime_le_of_minorant {K₀ K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {x₀ r : ℝ} (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    (hSlab₀ : HasGelationSlabCondition K₀ x₀ r)
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    (hpos : 0 < f 0 (Ioi x₀)) :
    gelationTime f ≤ gelationTimeBound K₀ x₀ r (f 0) := by
  rcases hSlab₀ with ⟨hx₀, hr, hH_meas, hκ⟩
  let D : ℝ≥0∞ := ∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f 0)
  have hD2_ne_zero : D ^ 2 ≠ 0 := pow_ne_zero 2 (excess_lintegral_pos hpos).ne'
  have hD2_ne_top : D ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (excess_lintegral_lt_top hx₀ hm).ne
  have hr_sub_pos : 0 < (r - 1) / r := div_pos (by linarith) (by linarith)
  let c : ℝ≥0∞ := ENNReal.ofReal ((r - 1) / r)
  have hc2_ne_zero : c ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr_sub_pos).ne'
  have hc2_ne_top : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine le_of_forall_ofReal_lt fun t ht hlt ↦ ?_
  have htime_int : ENNReal.ofReal t * D ^ 2 ≤
      ∫⁻ s in Ioc 0 t, (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 := by
    calc ENNReal.ofReal t * D ^ 2
        = D ^ 2 * volume (Ioc 0 t) := by rw [mul_comm, Real.volume_Ioc, sub_zero]
      _ = ∫⁻ _ in Ioc 0 t, D ^ 2 := by simp
      _ ≤ ∫⁻ s in Ioc 0 t, (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦ pow_le_pow_left'
            (excess_mass_ge_of_lt_gelationTime hK hf hm hx₀ hs.1.le
              ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hlt)) 2
  have hprod_le : (c ^ 2 * D ^ 2) * ENNReal.ofReal t ≤
      2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * moment 1 (f 0) := by
    calc (c ^ 2 * D ^ 2) * ENNReal.ofReal t
        = c ^ 2 * (ENNReal.ofReal t * D ^ 2) := by ring
      _ ≤ c ^ 2 * ∫⁻ s in Ioc 0 t, (∫⁻ x in Ioi x₀, ENNReal.ofReal (x - x₀) ∂(f s)) ^ 2 :=
          mul_le_mul_of_nonneg_left htime_int zero_le
      _ ≤ 2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * moment 1 (f 0) :=
          cauchy_schwarz_slab_sq_le hK₀ hK hK_le ⟨hx₀, hr, hH_meas, hκ⟩ hf hm ht
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hc2_ne_zero hD2_ne_zero))
    (Or.inl (ENNReal.mul_ne_top hc2_ne_top hD2_ne_top))] at hprod_le
  have hinv_c : c⁻¹ = ENNReal.ofReal (r / (r - 1)) := by
    dsimp [c]; rw [← ENNReal.ofReal_inv_of_pos hr_sub_pos, inv_div]
  refine hprod_le.trans_eq ?_
  rw [gelationTimeBound_def, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc2_ne_zero) (Or.inl hc2_ne_top), ENNReal.inv_pow, hinv_c]
  change 2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * moment 1 (f 0) *
      ((ENNReal.ofReal (r / (r - 1))) ^ 2 * (D ^ 2)⁻¹) =
    2 * (invSqrtSlabIntegral K₀ x₀ r) ^ 2 * (ENNReal.ofReal (r / (r - 1))) ^ 2 *
      moment 1 (f 0) * (D ^ 2)⁻¹
  ring

/-- Fournier's main gelation time bound (Theorem `mr`): under `HasGelationSlabCondition K x₀ r`,
finite initial mass $M_1(f_0) < \infty$, and $f_0((x_0, \infty)) > 0$, any weak solution
$(f_t)_{t \ge 0}$ satisfies
$$T_{\mathrm{gel}}(f) \le 2 \kappa^2 \Bigl(\frac{r}{r - 1}\Bigr)^2
\frac{M_1(f_0)}{\bigl(\int_{(x_0, \infty)} (x - x_0)\,f_0(dx)\bigr)^2}.$$ -/
theorem IsWeakSolution.gelationTime_le {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {x₀ r : ℝ} (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hSlab : HasGelationSlabCondition K x₀ r)
    (hm : moment 1 (f 0) < ⊤) (hpos : 0 < f 0 (Ioi x₀)) :
    gelationTime f ≤ gelationTimeBound K x₀ r (f 0) :=
  hf.gelationTime_le_of_minorant hK hK (fun _ _ _ _ ↦ le_rfl) hSlab hm hpos

/-- Finite-time gelation criterion: under `HasGelationSlabCondition K x₀ r`,
$M_1(f_0) < \infty$, and $f_0((x_0, \infty)) > 0$, any weak solution $(f_t)_{t \ge 0}$ is
gelling (`IsGelling f`). -/
theorem IsWeakSolution.isGelling_of_hasGelationSlabCondition {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {x₀ r : ℝ} (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hSlab : HasGelationSlabCondition K x₀ r)
    (hm : moment 1 (f 0) < ⊤) (hpos : 0 < f 0 (Ioi x₀)) :
    IsGelling f :=
  (hf.gelationTime_le hK hSlab hm hpos).trans_lt (gelationTimeBound_lt_top hSlab hm hpos)

/-- Finite-time gelation via a minorant kernel at a fixed threshold $x_0$: if $0 \le K_0 \le K$ on
$(0, \infty)^2$, `HasGelationSlabCondition K₀ x₀ r`, $M_1(f_0) < \infty$, and
$f_0((x_0, \infty)) > 0$, then any weak solution $(f_t)_{t \ge 0}$ with kernel $K$ is gelling. -/
theorem IsWeakSolution.isGelling_of_minorant {K₀ K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    {x₀ r : ℝ} (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    (hSlab₀ : HasGelationSlabCondition K₀ x₀ r)
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) < ⊤)
    (hpos : 0 < f 0 (Ioi x₀)) :
    IsGelling f :=
  (hf.gelationTime_le_of_minorant hK₀ hK hK_le hSlab₀ hm hpos).trans_lt
    (gelationTimeBound_lt_top hSlab₀ hm hpos)

/-- Finite-time gelation via a minorant kernel satisfying the slab condition at every scale
$x_0 > 0$: if $0 \le K_0 \le K$ on $(0, \infty)^2$, for every $x_0 > 0$ there exists $r > 1$ with
`HasGelationSlabCondition K₀ x₀ r`, and $0 < M_1(f_0) < \infty$, then any weak solution
$(f_t)_{t \ge 0}$ with kernel $K$ is gelling. -/
theorem IsWeakSolution.isGelling_of_minorant_slabCondition {K₀ K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK₀ : IsMeasurableSymmKernel K₀) (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K₀ x y ≤ K x y)
    (hSlab₀ : ∀ ⦃x₀ : ℝ⦄, 0 < x₀ → ∃ r > 1, HasGelationSlabCondition K₀ x₀ r)
    (hf : IsWeakSolution K f) (hm_pos : 0 < moment 1 (f 0)) (hm : moment 1 (f 0) < ⊤) :
    IsGelling f := by
  obtain ⟨x₀, hx₀, hpos⟩ := exists_pos_measure_Ioi_of_moment_one_pos hm_pos
  obtain ⟨r, _, hSlab_x₀⟩ := hSlab₀ hx₀
  exact hf.isGelling_of_minorant hK₀ hK hK_le hSlab_x₀ hm hpos

end GelationTheorems

end Papers.arxiv_2501_03867
