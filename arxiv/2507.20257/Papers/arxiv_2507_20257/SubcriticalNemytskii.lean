module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.Defs

import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Higher-Order Sobolev Embedding and Subcritical Nemytskii Estimates

Analytic foundations under standard Lean axioms for the $2m$-th order Sobolev embedding
$H_0^m(\Omega) \hookrightarrow L^{2^*}(\Omega)$ ($2m < N$, $2^* = \frac{2N}{N - 2m}$) and the
Carathéodory reaction/primitive Nemytskii estimates on `TauCeti.Wkp0 volume Ω 2 m`:

1. Iterated Gagliardo–Nirenberg–Sobolev inequality on test functions `𝓓(Ω, ℝ)` and density
   transfer to `TauCeti.Wkp0 volume Ω 2 m` (`exists_eLpNorm_wkp0ValueL2_le_sobolevCritical`),
   yielding $L^q(\Omega)$ integrability for all $1 \le q \le 2^*$ on bounded domains
   (`integrable_rpow_abs_wkp0ValueL2`).
2. Joint measurability of Carathéodory reaction and primitive compositions
   (`aestronglyMeasurable_caratheodory_comp`,
   `aestronglyMeasurable_primitive_comp_of_caratheodory`), together with subcritical pointwise
   bounds, primitive integrability, dominated line-segment bounds, and $L^1(\Omega)$ reaction
   pairing (`integrable_primitive_of_subcritical`,
   `exists_dominated_line_bound_of_subcritical`, `integrable_reaction_mul_of_subcritical`).
3. Quadratic upper bounds on the reaction primitive from dissipativity and Ambrosetti–Rabinowitz
   superlinearity (`primitive_le_of_dissipative`, `primitive_le_of_ar_and_dissipative`).

## Main declarations

- `Papers.arxiv_2507_20257.sobolevCriticalExp`,
  `Papers.arxiv_2507_20257.two_lt_sobolevCriticalExp`: critical exponent
  $2^* = \frac{2N}{N - 2m} > 2$ for $1 \le m$ and $2m < N$.
- `Papers.arxiv_2507_20257.exists_eLpNorm_wkp0ValueL2_le_sobolevCritical`,
  `Papers.arxiv_2507_20257.integrable_rpow_abs_wkp0ValueL2`: continuous higher-order Sobolev
  embedding $H_0^m(\Omega) \hookrightarrow L^{2^*}(\Omega)$ and $L^q(\Omega)$ integrability.
- `Papers.arxiv_2507_20257.integrable_primitive_of_subcritical`,
  `Papers.arxiv_2507_20257.exists_dominated_line_bound_of_subcritical`,
  `Papers.arxiv_2507_20257.integrable_reaction_mul_of_subcritical`: subcritical Nemytskii
  estimates for the energy functional and its directional derivative.
- `Papers.arxiv_2507_20257.primitive_le_of_dissipative`,
  `Papers.arxiv_2507_20257.primitive_le_of_ar_and_dissipative`: quadratic primitive bounds
  under dissipativity and Ambrosetti–Rabinowitz conditions.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 1, pp. 4–5 (`\eqref{CCondf1}`, `\eqref{CCCCCondf2}`): `sobolevCriticalExp`,
  `exists_eLpNorm_wkp0ValueL2_le_sobolevCritical`, `abs_reaction_le_of_subcritical`,
  `primitive_le_of_dissipative`.
- Section 3, pp. 13–14 (`\eqref{EDswa}`, `\eqref{Eq01LocalEEESemt}`, display before Theorem 3.2):
  `integrable_primitive_of_subcritical`, `exists_dominated_line_bound_of_subcritical`,
  `primitive_le_of_ar_and_dissipative`.

## Formalization Notes

See `README.md#formalization-notes` for sign and growth assumptions relating
`\eqref{CCCCCondf2}`, `\eqref{EDswa}`, and the quadratic upper bound `F x y ≤ c₂ * y ^ 2 + b₀`.
-/

public section

namespace Papers.arxiv_2507_20257

open Bornology Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Higher-order Sobolev embedding $H_0^m(\Omega) \hookrightarrow L^{2^*}(\Omega)$ -/

section HigherOrderSobolev

/-- The $m$-th order $L^2$ Sobolev critical exponent $2^* = \frac{2N}{N - 2m}$. -/
noncomputable def sobolevCriticalExp (N m : ℕ) : ℝ :=
  (2 * N : ℝ) / ((N : ℝ) - 2 * (m : ℝ))

/-- Definitional unfolding of `sobolevCriticalExp`. -/
theorem sobolevCriticalExp_def (N m : ℕ) :
    sobolevCriticalExp N m = (2 * N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) := by
  rfl

private lemma two_le_sobolevCriticalExp {N d : ℕ} (hN : 2 * d < N) :
    2 ≤ sobolevCriticalExp N d := by
  rw [sobolevCriticalExp_def]
  have hden : 0 < (N : ℝ) - 2 * (d : ℝ) := by
    have : (2 * d : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [le_div_iff₀ hden]
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Strict supercriticality $2 < \frac{2N}{N - 2m}$ whenever $1 \le m$ and $2m < N$. -/
theorem two_lt_sobolevCriticalExp {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) :
    2 < sobolevCriticalExp N m := by
  rw [sobolevCriticalExp_def]
  have hden : 0 < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [lt_div_iff₀ hden]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma sobolevCriticalExp_zero {N : ℕ} (hN : 0 < N) :
    sobolevCriticalExp N 0 = 2 := by
  rw [sobolevCriticalExp_def, Nat.cast_zero, mul_zero, sub_zero]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN']

private lemma inv_sobolevCriticalExp_succ {N d : ℕ} (hN : 2 * (d + 1) < N) :
    (sobolevCriticalExp N (d + 1))⁻¹ =
      (sobolevCriticalExp N d)⁻¹ - (N : ℝ)⁻¹ := by
  have hN_pos : 0 < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hlt1 : (2 * (d + 1) : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt0 : (2 * d : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 * d < N)
  have hden1 : (N : ℝ) - 2 * ((d : ℝ) + 1) ≠ 0 := by linarith
  have hden0 : (N : ℝ) - 2 * (d : ℝ) ≠ 0 := by linarith
  rw [sobolevCriticalExp_def, sobolevCriticalExp_def]
  push_cast
  field_simp [hN_ne, hden1, hden0]
  ring

private noncomputable def sobolevExpNNReal (N d : ℕ) : ℝ≥0 :=
  Real.toNNReal (sobolevCriticalExp N d)

private lemma coe_sobolevExpNNReal {N d : ℕ} (hN : 2 * d < N) :
    (sobolevExpNNReal N d : ℝ) = sobolevCriticalExp N d :=
  Real.coe_toNNReal _ ((by norm_num : (0 : ℝ) ≤ 2).trans (two_le_sobolevCriticalExp hN))

private lemma one_le_sobolevExpNNReal {N d : ℕ} (hN : 2 * d < N) :
    1 ≤ sobolevExpNNReal N d := by
  rw [← NNReal.coe_le_coe, coe_sobolevExpNNReal hN, NNReal.coe_one]
  linarith [two_le_sobolevCriticalExp hN]

private lemma coe_ennreal_sobolevExpNNReal {N d : ℕ} :
    (sobolevExpNNReal N d : ℝ≥0∞) = ENNReal.ofReal (sobolevCriticalExp N d) := by
  rw [sobolevExpNNReal, ENNReal.ofReal]

private lemma eLpNorm_iteratedGradientTestFunction_step {N j d : ℕ}
    (hN : 2 * (d + 1) < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))} :
    ∃ C : ℝ≥0, ∀ φ : 𝓓(Ω, ℝ),
      eLpNorm (TauCeti.iteratedGradientTestFunction φ j)
          (sobolevExpNNReal N (d + 1)) volume ≤
        C * eLpNorm (TauCeti.iteratedGradientTestFunction φ (j + 1))
          (sobolevExpNNReal N d) volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN_pos : 0 < finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hp : 1 ≤ sobolevExpNNReal N d := one_le_sobolevExpNNReal (by omega)
  have hp' : (sobolevExpNNReal N (d + 1) : ℝ)⁻¹ =
      (sobolevExpNNReal N d : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    rw [coe_sobolevExpNNReal hN, coe_sobolevExpNNReal (by omega), finrank_euclideanSpace_fin]
    exact inv_sobolevCriticalExp_succ hN
  refine ⟨SNormLESNormFDerivOfEqConst (TauCeti.IteratedGradient E j)
    (volume : Measure E) (sobolevExpNNReal N d), fun φ ↦ ?_⟩
  have hu : ContDiff ℝ 1 (TauCeti.iteratedGradientTestFunction φ j) :=
    (TauCeti.contDiff_iteratedGradientTestFunction φ j).of_le (by simp)
  have hsupp : HasCompactSupport (TauCeti.iteratedGradientTestFunction φ j) :=
    TauCeti.hasCompactSupport_iteratedGradientTestFunction φ j
  simpa only [← TauCeti.iteratedGradientTestFunction_succ φ j] using
    MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E) hu hsupp hp hN_pos hp'

private lemma eLpNorm_iteratedGradientTestFunction_chain {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} :
    ∀ (r j : ℕ), 2 * r < N →
      ∃ C : ℝ≥0, ∀ φ : 𝓓(Ω, ℝ),
        eLpNorm (TauCeti.iteratedGradientTestFunction φ j)
            (sobolevExpNNReal N r) volume ≤
          C * eLpNorm (TauCeti.iteratedGradientTestFunction φ (j + r))
            (sobolevExpNNReal N 0) volume
  | 0, j, _ => ⟨1, fun φ ↦ by simp⟩
  | r + 1, j, hN => by
    obtain ⟨C₁, h₁⟩ := eLpNorm_iteratedGradientTestFunction_step (d := r) (j := j) (Ω := Ω) hN
    obtain ⟨C₂, h₂⟩ :=
      eLpNorm_iteratedGradientTestFunction_chain (N := N) (Ω := Ω) r (j + 1) (by omega)
    refine ⟨C₁ * C₂, fun φ ↦ ?_⟩
    have hrw : j + 1 + r = j + (r + 1) := by omega
    have h₂φ := h₂ φ
    rw [hrw] at h₂φ
    calc eLpNorm (TauCeti.iteratedGradientTestFunction φ j)
            (sobolevExpNNReal N (r + 1)) volume
        ≤ C₁ * eLpNorm (TauCeti.iteratedGradientTestFunction φ (j + 1))
            (sobolevExpNNReal N r) volume := h₁ φ
      _ ≤ C₁ * (C₂ * eLpNorm (TauCeti.iteratedGradientTestFunction φ (j + (r + 1)))
            (sobolevExpNNReal N 0) volume) := by gcongr
      _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) *
            eLpNorm (TauCeti.iteratedGradientTestFunction φ (j + (r + 1)))
              (sobolevExpNNReal N 0) volume := by
          rw [ENNReal.coe_mul, mul_assoc]

private lemma eLpNorm_testFunction_le_wkp_enorm {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    ∃ C : ℝ≥0, ∀ φ : 𝓓(Ω, ℝ),
      eLpNorm (φ : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal (sobolevCriticalExp N m)) volume ≤
        C * ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) m φ‖ₑ := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_add_of_le' hm
  have hN_pos : 0 < N := by omega
  have hN_finrank : 0 < finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hN_pos
  have hp : 1 ≤ sobolevExpNNReal N k := one_le_sobolevExpNNReal (by omega)
  have hp' : (sobolevExpNNReal N (k + 1) : ℝ)⁻¹ =
      (sobolevExpNNReal N k : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    rw [coe_sobolevExpNNReal hN, coe_sobolevExpNNReal (by omega), finrank_euclideanSpace_fin]
    exact inv_sobolevCriticalExp_succ hN
  obtain ⟨C_chain, hchain⟩ :=
    eLpNorm_iteratedGradientTestFunction_chain (N := N) (Ω := Ω) k 0 (by omega)
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) (sobolevExpNNReal N k)
  refine ⟨C₀ * C_chain, fun φ ↦ ?_⟩
  have hu : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hstep0 := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E) hu
    φ.hasCompactSupport hp hN_finrank hp'
  have hfderiv_eq_grad :
      eLpNorm (fderiv ℝ (φ : E → ℝ)) (sobolevExpNNReal N k) volume =
        eLpNorm (TauCeti.iteratedGradientTestFunction φ 0) (sobolevExpNNReal N k) volume := by
    refine eLpNorm_congr_norm_ae
      ((hu.continuous_fderiv one_ne_zero).aestronglyMeasurable)
      ((TauCeti.contDiff_iteratedGradientTestFunction φ 0).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [TauCeti.iteratedGradientTestFunction_zero]
    exact ((InnerProductSpace.toDual ℝ E).symm.norm_map _).symm
  have htop_eq :
      eLpNorm (TauCeti.iteratedGradientTestFunction φ k) (sobolevExpNNReal N 0) volume =
        ‖TauCeti.Wkp.iteratedGradient k
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) (k + 1) φ)‖ₑ := by
    have h0_two : (sobolevExpNNReal N 0 : ℝ≥0∞) = 2 := by
      rw [coe_ennreal_sobolevExpNNReal, sobolevCriticalExp_zero hN_pos]
      norm_num
    rw [h0_two, TauCeti.Wkp.enorm_iteratedGradient_ofTestFunctionₗ]
    refine eLpNorm_congr_norm_ae
      ((TauCeti.contDiff_iteratedGradientTestFunction φ k).continuous.aestronglyMeasurable)
      ((φ.contDiff.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [TauCeti.iteratedGradientTestFunction_def, TauCeti.norm_iteratedGradientChain]
  have hgrad_le_norm :
      ‖TauCeti.Wkp.iteratedGradient k
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) (k + 1) φ)‖ₑ ≤
        ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) (k + 1) φ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (TauCeti.Wkp.norm_iteratedGradient_le k _)
  have hchain_φ := hchain φ
  rw [Nat.zero_add] at hchain_φ
  rw [← coe_ennreal_sobolevExpNNReal]
  calc eLpNorm (φ : E → ℝ) (sobolevExpNNReal N (k + 1)) volume
      ≤ C₀ * eLpNorm (fderiv ℝ (φ : E → ℝ)) (sobolevExpNNReal N k) volume := hstep0
    _ = C₀ * eLpNorm (TauCeti.iteratedGradientTestFunction φ 0)
          (sobolevExpNNReal N k) volume := by rw [hfderiv_eq_grad]
    _ ≤ C₀ * (C_chain * eLpNorm (TauCeti.iteratedGradientTestFunction φ k)
          (sobolevExpNNReal N 0) volume) := by gcongr
    _ = ((C₀ * C_chain : ℝ≥0) : ℝ≥0∞) *
          ‖TauCeti.Wkp.iteratedGradient k
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) (k + 1) φ)‖ₑ := by
        rw [htop_eq, ENNReal.coe_mul, mul_assoc]
    _ ≤ ((C₀ * C_chain : ℝ≥0) : ℝ≥0∞) *
          ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) (k + 1) φ‖ₑ := by
        gcongr

private lemma isClosed_setOf_eLpNorm_wkp_value_le {N m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (q : ℝ≥0∞) (C : ℝ≥0) :
    IsClosed {w : TauCeti.Wkp volume Ω 2 m |
      eLpNorm (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin N) → ℝ) q
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤ C * ‖w‖ₑ} := by
  refine IsSeqClosed.isClosed fun v w hv hvw ↦ ?_
  have hval : Tendsto (fun j ↦ TauCeti.Wkp.value m (v j)) atTop
      (𝓝 (TauCeti.Wkp.value m w)) := by
    simpa only [TauCeti.Wkp.valueL_apply, Function.comp_def] using
      ((map_continuous
        (TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m)).tendsto w).comp hvw
  have hbound : Tendsto (fun j ↦ (C : ℝ≥0∞) * ‖v j‖ₑ) atTop (𝓝 ((C : ℝ≥0∞) * ‖w‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto w).comp hvw)
      (Or.inr ENNReal.coe_ne_top)
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  calc eLpNorm (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin N) → ℝ) q
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
      ≤ atTop.liminf fun i ↦
          eLpNorm (TauCeti.Wkp.value m (v (ns i)) : EuclideanSpace ℝ (Fin N) → ℝ) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i ↦ (C : ℝ≥0∞) * ‖v (ns i)‖ₑ :=
        liminf_le_liminf (Eventually.of_forall fun i ↦ hv (ns i))
    _ = (C : ℝ≥0∞) * ‖w‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq

/-- Higher-order Sobolev embedding $H_0^m(\Omega) \hookrightarrow L^{2^*}(\Omega)$ for $1 \le m$
and $2m < N$: there exists a constant $C \ge 0$ such that every $u \in H_0^m(\Omega)$ satisfies
$\|u\|_{L^{2^*}(\Omega)} \le C \|u\|_{H_0^m(\Omega)}$. -/
theorem exists_eLpNorm_wkp0ValueL2_le_sobolevCritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    ∃ C : ℝ≥0, ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      eLpNorm (wkp0ValueL2 N m Ω u : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal (sobolevCriticalExp N m))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ≤
        C * ‖u‖ₑ := by
  let q := ENNReal.ofReal (sobolevCriticalExp N m)
  obtain ⟨C, hC⟩ := eLpNorm_testFunction_le_wkp_enorm hm hN Ω
  refine ⟨C, fun u ↦ ?_⟩
  have hmem := TauCeti.wkp0Submodule_subset_of_isClosed (mu := volume) (Omega := Ω) (p := 2) m
    (isClosed_setOf_eLpNorm_wkp_value_le Ω q C) (fun φ ↦ ?_) u.2
  · rw [wkp0ValueL2_apply]
    exact hmem
  · rw [Set.mem_ofPred_eq, TauCeti.Wkp.value_ofTestFunctionₗ,
      eLpNorm_congr_ae (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ),
      eLpNorm_restrict_eq_of_support_subset φ.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset)]
    exact hC φ

/-- Every element of $H_0^m(\Omega)$ on a bounded open set $\Omega \subset \mathbb{R}^N$
($1 \le m$, $2m < N$) belongs to $L^q(\Omega)$ for all $q \le 2^*$. -/
theorem memLp_wkp0ValueL2_of_le_sobolevCritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ} (hq : q ≤ sobolevCriticalExp N m)
    (u : TauCeti.Wkp0 volume Ω 2 m) :
    MemLp (wkp0ValueL2 N m Ω u : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have _ : IsFiniteMeasure μ := IsFiniteMeasure.mk (by
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top)
  obtain ⟨C, hC⟩ := exists_eLpNorm_wkp0ValueL2_le_sobolevCritical hm hN Ω
  have hlt : eLpNorm (wkp0ValueL2 N m Ω u : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (sobolevCriticalExp N m)) μ < (∞ : ℝ≥0∞) :=
    (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  have hcrit : MemLp (wkp0ValueL2 N m Ω u : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (sobolevCriticalExp N m)) μ := hlt
  exact hcrit.mono_exponent (ENNReal.ofReal_le_ofReal hq)

/-- On any bounded open set $\Omega \subset \mathbb{R}^N$ ($1 \le m$, $2m < N$) and any exponent
$1 \le q \le 2^*$, $|u|^q$ is integrable on $\Omega$ for every $u \in H_0^m(\Omega)$. -/
theorem integrable_rpow_abs_wkp0ValueL2 {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ} (hq_lo : 1 ≤ q) (hq_hi : q ≤ sobolevCriticalExp N m)
    (u : TauCeti.Wkp0 volume Ω 2 m) :
    Integrable (fun x ↦ |wkp0ValueL2 N m Ω u x| ^ q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hq_pos : 0 < q := by linarith
  have hmem := memLp_wkp0ValueL2_of_le_sobolevCritical hm hN hΩ hq_hi u
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint := hmem.integrable_norm_rpow hp0 hptop
  rwa [ENNReal.toReal_ofReal hq_pos.le] at hint

end HigherOrderSobolev

/-! ### 2. Carathéodory measurability and subcritical Nemytskii estimates -/

section CaratheodoryAndSubcritical

private lemma exists_stronglyMeasurable_caratheodory_rep {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y) μ) :
    ∃ f' : α → ℝ → ℝ,
      (∀ x, Continuous (f' x)) ∧
      StronglyMeasurable (uncurry f') ∧
      (∀ᵐ x ∂μ, f' x = f x) := by
  classical
  have hae_rat : ∀ᵐ x ∂μ, ∀ q : ℚ, f x (q : ℝ) = (hf_meas (q : ℝ)).mk _ x :=
    ae_all_iff.mpr fun q ↦ (hf_meas (q : ℝ)).ae_eq_mk
  have hae_good : ∀ᵐ x ∂μ, Continuous (f x) ∧
      ∀ q : ℚ, f x (q : ℝ) = (hf_meas (q : ℝ)).mk _ x := hf_cont.and hae_rat
  let S : Set α := {x | Continuous (f x) ∧ ∀ q : ℚ, f x (q : ℝ) = (hf_meas (q : ℝ)).mk _ x}
  let B : Set α := toMeasurable μ Sᶜ
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ Sᶜ
  have hBc_meas : MeasurableSet Bᶜ := hB_meas.compl
  have hB_null : μ B = 0 := by
    rw [measure_toMeasurable]
    exact mem_ae_iff.mp hae_good
  have hBc_sub : Bᶜ ⊆ S := compl_subset_comm.mp (subset_toMeasurable μ Sᶜ)
  let f' : α → ℝ → ℝ := fun x y ↦ if x ∉ B then f x y else 0
  have hf'_cont : ∀ x, Continuous (f' x) := fun x ↦ by
    by_cases hx : x ∈ B
    · have hfx : f' x = fun _ ↦ 0 :=
        funext fun y ↦ ite_eq_right_iff.mpr fun h ↦ (h hx).elim
      rw [hfx]
      exact continuous_const
    · have hfx : f' x = f x :=
        funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim
      rw [hfx]
      exact (hBc_sub hx).1
  have hf'_sm_rat : ∀ q : ℚ, StronglyMeasurable (fun x ↦ f' x (q : ℝ)) := fun q ↦ by
    have heq : (fun x ↦ f' x (q : ℝ)) = Bᶜ.indicator ((hf_meas (q : ℝ)).mk _) := by
      ext x
      by_cases hx : x ∈ B
      · have hxc : x ∉ Bᶜ := fun h ↦ h hx
        rw [Set.indicator_of_notMem hxc]
        exact ite_eq_right_iff.mpr fun h ↦ (h hx).elim
      · have hxc : x ∈ Bᶜ := hx
        rw [Set.indicator_of_mem hxc]
        exact (ite_eq_left_iff.mpr fun h ↦ (h hx).elim).trans ((hBc_sub hxc).2 q)
    rw [heq]
    exact (hf_meas (q : ℝ)).stronglyMeasurable_mk.indicator hBc_meas
  have hf'_sm : ∀ y : ℝ, StronglyMeasurable (fun x ↦ f' x y) := fun y ↦ by
    have hy_cl : y ∈ closure (range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast y
    obtain ⟨rseq, hr_mem, hr_lim⟩ := mem_closure_iff_seq_limit.mp hy_cl
    choose qseq hqseq using hr_mem
    have hq_lim : Tendsto (fun n ↦ (qseq n : ℝ)) atTop (𝓝 y) := by
      simpa only [funext hqseq] using hr_lim
    refine stronglyMeasurable_of_tendsto atTop (fun n ↦ hf'_sm_rat (qseq n)) ?_
    rw [tendsto_pi_nhds]
    exact fun x ↦ ((hf'_cont x).tendsto y).comp hq_lim
  have huncurry_swap : StronglyMeasurable (uncurry fun y x ↦ f' x y) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hf'_cont hf'_sm
  have huncurry : StronglyMeasurable (uncurry f') :=
    huncurry_swap.comp_measurable measurable_swap
  have hae_eq : ∀ᵐ x ∂μ, f' x = f x := by
    have hBc_ae : ∀ᵐ x ∂μ, x ∉ B := compl_mem_ae_iff.mpr hB_null
    filter_upwards [hBc_ae] with x hx
    exact funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ (h hx).elim
  exact ⟨f', hf'_cont, huncurry, hae_eq⟩

/-- Composition of a Carathéodory integrand `f : α → ℝ → ℝ` (`f x` continuous a.e. and `x ↦ f x y`
a.e. strongly measurable for each `y`) with an a.e. strongly measurable function `g : α → ℝ` is a.e.
strongly measurable. -/
theorem aestronglyMeasurable_caratheodory_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ → ℝ} (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y) μ)
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x (g x)) μ := by
  obtain ⟨f', -, huncurry, hae_eq⟩ :=
    exists_stronglyMeasurable_caratheodory_rep hf_cont hf_meas
  have hcomp : StronglyMeasurable (fun x ↦ f' x (hg.mk g x)) :=
    huncurry.comp_measurable (measurable_id.prodMk hg.stronglyMeasurable_mk.measurable)
  refine hcomp.aestronglyMeasurable.congr ?_
  filter_upwards [hae_eq, hg.ae_eq_mk] with x hfx hgx
  rw [hfx, hgx]

/-- Almost-everywhere continuity of the reaction primitive
$y \mapsto F(x, y) = \int_0^y f(x, \theta)\,d\theta$ when $f(x, \cdot)$ is continuous a.e. -/
theorem ae_continuous_primitive_of_caratheodory {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f F : α → ℝ → ℝ} (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hF_prim : ∀ᵐ x ∂μ, ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ) :
    ∀ᵐ x ∂μ, Continuous (F x) := by
  filter_upwards [hf_cont, hF_prim] with x hcont hprim
  have heq : F x = fun y ↦ ∫ θ in (0 : ℝ)..y, f x θ := funext hprim
  rw [heq]
  exact intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0

/-- Almost-everywhere strong measurability of the Nemytskii primitive composition
$x \mapsto F(x, g(x))$ when $f$ is Carathéodory and $F(x, y) = \int_0^y f(x, \theta)\,d\theta$
almost everywhere. -/
theorem aestronglyMeasurable_primitive_comp_of_caratheodory {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f F : α → ℝ → ℝ}
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y) μ)
    (hF_prim : ∀ᵐ x ∂μ, ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ F x (g x)) μ := by
  obtain ⟨f', -, huncurry, hae_eq⟩ :=
    exists_stronglyMeasurable_caratheodory_rep hf_cont hf_meas
  have hF_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ F x y) μ := fun y ↦ by
    have hsm_int : StronglyMeasurable (fun x ↦ ∫ θ in (0 : ℝ)..y, f' x θ) := by
      rcases le_total 0 y with hy | hy
      · simp only [intervalIntegral.integral_of_le hy]
        exact huncurry.integral_prod_right
      · simp only [intervalIntegral.integral_of_ge hy]
        exact huncurry.integral_prod_right.neg
    refine hsm_int.aestronglyMeasurable.congr ?_
    filter_upwards [hae_eq, hF_prim] with x hfx hprim
    rw [hprim y, hfx]
  exact aestronglyMeasurable_caratheodory_comp
    (ae_continuous_primitive_of_caratheodory hf_cont hF_prim) hF_meas hg

private lemma zero_rpow_sub_one_le_one {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (0 : ℝ) ^ (ρ - 1) ≤ 1 := by
  rcases eq_or_lt_of_le hρ with rfl | hlt
  · simp
  · rw [Real.zero_rpow (by linarith)]
    norm_num

private lemma abs_mul_abs_rpow_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) (y : ℝ) :
    |y| * |y| ^ (ρ - 1) = |y| ^ ρ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow (by linarith : ρ ≠ 0)]
  · have hpos : 0 < |y| := abs_pos.mpr hy
    calc |y| * |y| ^ (ρ - 1) = |y| ^ (1 : ℝ) * |y| ^ (ρ - 1) := by rw [Real.rpow_one]
      _ = |y| ^ (1 + (ρ - 1)) := (Real.rpow_add hpos 1 (ρ - 1)).symm
      _ = |y| ^ ρ := by ring_nf

/-- Pointwise subcritical bound on $|f(x, y)|$ derived from boundedness at $y = 0$ and the
polynomial local Lipschitz condition $|f(x, y_1) - f(x, y_2)| \le c |y_1 - y_2| (|y_1|^{\rho - 1} +
|y_2|^{\rho - 1} + 1)$ for $\rho \ge 1$. -/
theorem abs_reaction_le_of_subcritical {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ → ℝ} {M₀ c ρ : ℝ} (hρ : 1 ≤ ρ)
    (hf0_bdd : ∀ᵐ x ∂μ, |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂μ, ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1)) :
    ∀ᵐ x ∂μ, ∀ y : ℝ,
      |f x y| ≤ max M₀ 0 + max c 0 * (|y| ^ ρ + 2 * |y|) := by
  filter_upwards [hf0_bdd, hf_lip] with x h0 hlip y
  have hsplit : |f x y| ≤ |f x 0| + |f x y - f x 0| :=
    (congrArg abs (by ring : f x y = f x 0 + (f x y - f x 0))).trans_le
      (abs_add_le (f x 0) (f x y - f x 0))
  have h0_le : |f x 0| ≤ max M₀ 0 := h0.trans (le_max_left M₀ 0)
  have hsum_nn : (0 : ℝ) ≤ |y| ^ (ρ - 1) + |(0 : ℝ)| ^ (ρ - 1) + 1 :=
    add_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg y) _)
      (Real.rpow_nonneg (abs_nonneg 0) _)) zero_le_one
  have hfactor_nn : 0 ≤ |y| * (|y| ^ (ρ - 1) + |(0 : ℝ)| ^ (ρ - 1) + 1) :=
    mul_nonneg (abs_nonneg y) hsum_nn
  have hlip0 : |f x y - f x 0| ≤
      max c 0 * (|y| * (|y| ^ (ρ - 1) + |(0 : ℝ)| ^ (ρ - 1) + 1)) := by
    have h1 := hlip y 0
    rw [sub_zero, mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hfactor_nn)
  have hpow : |y| * (|y| ^ (ρ - 1) + |(0 : ℝ)| ^ (ρ - 1) + 1) ≤ |y| ^ ρ + 2 * |y| := by
    rw [abs_zero]
    have hz : (0 : ℝ) ^ (ρ - 1) ≤ 1 := zero_rpow_sub_one_le_one hρ
    calc |y| * (|y| ^ (ρ - 1) + (0 : ℝ) ^ (ρ - 1) + 1)
        ≤ |y| * (|y| ^ (ρ - 1) + 1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg y)
      _ = |y| * |y| ^ (ρ - 1) + 2 * |y| := by ring
      _ = |y| ^ ρ + 2 * |y| := by rw [abs_mul_abs_rpow_sub_one hρ y]
  linarith [mul_le_mul_of_nonneg_left hpow (le_max_right c 0)]

/-- Pointwise subcritical bound on the primitive $|F(x, y)| = |\int_0^y f(x, \theta)\,d\theta|$. -/
theorem abs_primitive_le_of_subcritical {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f F : α → ℝ → ℝ} {M₀ c ρ : ℝ} (hρ : 1 ≤ ρ)
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    (hf0_bdd : ∀ᵐ x ∂μ, |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂μ, ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (hF_prim : ∀ᵐ x ∂μ, ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ) :
    ∀ᵐ x ∂μ, ∀ y : ℝ,
      |F x y| ≤ max M₀ 0 * |y| + max c 0 * (|y| ^ (ρ + 1) / (ρ + 1) + |y| ^ 2) := by
  filter_upwards [hf_cont, abs_reaction_le_of_subcritical hρ hf0_bdd hf_lip, hF_prim] with
    x hcont hreact hprim y
  rw [hprim y]
  have hρ1_pos : 0 < ρ + 1 := by linarith
  let ψ : ℝ → ℝ := fun θ ↦ max M₀ 0 + max c 0 * (|θ| ^ ρ + 2 * |θ|)
  have hψ_cont : Continuous ψ := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).add
      (continuous_const.mul continuous_abs)
  have hint_pos : ∀ R : ℝ, 0 ≤ R →
      ∫ θ in (0 : ℝ)..R, ψ θ =
        max M₀ 0 * R + max c 0 * (R ^ (ρ + 1) / (ρ + 1) + R ^ 2) := fun R hR ↦ by
    have heq_on : EqOn ψ (fun θ : ℝ ↦ max M₀ 0 + max c 0 * (θ ^ ρ + 2 * θ)) (uIcc 0 R) := by
      intro θ hθ
      rw [uIcc_of_le hR] at hθ
      simp [ψ, abs_of_nonneg hθ.1]
    rw [intervalIntegral.integral_congr heq_on]
    have hd : ∀ θ ∈ uIcc 0 R,
        HasDerivAt (fun s : ℝ ↦ max M₀ 0 * s + max c 0 * (s ^ (ρ + 1) / (ρ + 1) + s ^ 2))
          (max M₀ 0 + max c 0 * (θ ^ ρ + 2 * θ)) θ := fun θ _ ↦ by
      have hrp : HasDerivAt (fun s : ℝ ↦ s ^ (ρ + 1) / (ρ + 1)) (θ ^ ρ) θ := by
        have h1 := (Real.hasDerivAt_rpow_const (x := θ) (p := ρ + 1)
          (Or.inr (by linarith : 1 ≤ ρ + 1))).div_const (ρ + 1)
        have hsimp : (ρ + 1) * θ ^ (ρ + 1 - 1) / (ρ + 1) = θ ^ ρ := by
          rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hρ1_pos.ne']
        rwa [hsimp] at h1
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      have hlin : HasDerivAt (fun s : ℝ ↦ max M₀ 0 * s) (max M₀ 0) θ := by
        simpa using (hasDerivAt_id θ).const_mul (max M₀ 0)
      exact hlin.add ((hrp.add hsq).const_mul (max c 0))
    have hcont_rhs : Continuous (fun θ : ℝ ↦ max M₀ 0 + max c 0 * (θ ^ ρ + 2 * θ)) :=
      continuous_const.add <| continuous_const.mul <|
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).add
          (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_rhs.intervalIntegrable 0 R)]
    simp [Real.zero_rpow hρ1_pos.ne']
  rcases le_total 0 y with hy | hy
  · calc |∫ θ in (0 : ℝ)..y, f x θ|
        ≤ ∫ θ in (0 : ℝ)..y, |f x θ| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := f x) hy
      _ ≤ ∫ θ in (0 : ℝ)..y, ψ θ :=
          intervalIntegral.integral_mono_on hy (hcont.abs.intervalIntegrable 0 y)
            (hψ_cont.intervalIntegrable 0 y) fun θ _ ↦ hreact θ
      _ = max M₀ 0 * |y| + max c 0 * (|y| ^ (ρ + 1) / (ρ + 1) + |y| ^ 2) := by
          rw [hint_pos y hy, abs_of_nonneg hy]
  · rw [intervalIntegral.integral_symm y 0, abs_neg]
    have hneg_y : 0 ≤ -y := neg_nonneg.mpr hy
    have hchg : (∫ θ in y..(0 : ℝ), ψ θ) = ∫ θ in (0 : ℝ)..(-y), ψ θ := by
      have h1 := intervalIntegral.integral_comp_neg ψ (a := 0) (b := -y)
      simpa [ψ, abs_neg] using h1.symm
    calc |∫ θ in y..(0 : ℝ), f x θ|
        ≤ ∫ θ in y..(0 : ℝ), |f x θ| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := f x) hy
      _ ≤ ∫ θ in y..(0 : ℝ), ψ θ :=
          intervalIntegral.integral_mono_on hy (hcont.abs.intervalIntegrable y 0)
            (hψ_cont.intervalIntegrable y 0) fun θ _ ↦ hreact θ
      _ = max M₀ 0 * |y| + max c 0 * (|y| ^ (ρ + 1) / (ρ + 1) + |y| ^ 2) := by
          rw [hchg, hint_pos (-y) hneg_y, abs_of_nonpos hy]

/-- Subcritical integrability of the primitive $x \mapsto F(x, u(x))$ on a bounded domain
$\Omega \subset \mathbb{R}^N$ ($1 \le m$, $2m < N$) for every $u \in H_0^m(\Omega)$ when
$1 \le \rho$ and $\rho + 1 \le 2^*$. -/
theorem integrable_primitive_of_subcritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M₀ c ρ : ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf0_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (hF_prim : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y : ℝ, F x y = ∫ θ in (0 : ℝ)..y, f x θ)
    (w : TauCeti.Wkp0 volume Ω 2 m) :
    Integrable (fun x ↦ F x (wkp0ValueL2 N m Ω w x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have h2_le : 2 ≤ sobolevCriticalExp N m := (two_lt_sobolevCriticalExp hm hN).le
  have hint1 : Integrable (fun x ↦ |wkp0ValueL2 N m Ω w x|) μ := by
    simpa only [Real.rpow_one] using
      integrable_rpow_abs_wkp0ValueL2 hm hN hΩ le_rfl (by linarith) w
  have hint2 : Integrable (fun x ↦ |wkp0ValueL2 N m Ω w x| ^ 2) μ := by
    simpa only [Real.rpow_two] using
      integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by norm_num) h2_le w
  have hint_rho : Integrable (fun x ↦ |wkp0ValueL2 N m Ω w x| ^ (ρ + 1)) μ :=
    integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by linarith) hρ_hi w
  have hdom_int : Integrable (fun x ↦
      max M₀ 0 * |wkp0ValueL2 N m Ω w x| +
        max c 0 * (|wkp0ValueL2 N m Ω w x| ^ (ρ + 1) / (ρ + 1) +
          |wkp0ValueL2 N m Ω w x| ^ 2)) μ :=
    (hint1.const_mul (max M₀ 0)).add
      (((hint_rho.div_const (ρ + 1)).add hint2).const_mul (max c 0))
  have hmeas := aestronglyMeasurable_primitive_comp_of_caratheodory hf_cont hf_meas hF_prim
    (Lp.aestronglyMeasurable (wkp0ValueL2 N m Ω w))
  refine hdom_int.mono' hmeas ?_
  filter_upwards [abs_primitive_le_of_subcritical hρ_lo hf_cont hf0_bdd hf_lip hF_prim] with x hx
  simpa only [Real.norm_eq_abs] using hx (wkp0ValueL2 N m Ω w x)

private lemma add_rpow_le_two_rpow_mul_add {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) :
    (A + B) ^ ρ ≤ 2 ^ ρ * (A ^ ρ + B ^ ρ) := by
  have hmax : A + B ≤ 2 * max A B := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmax_pow : (max A B) ^ ρ ≤ A ^ ρ + B ^ ρ := by
    rcases le_total A B with h | h
    · rw [max_eq_right h]
      linarith [Real.rpow_nonneg hA ρ]
    · rw [max_eq_left h]
      linarith [Real.rpow_nonneg hB ρ]
  calc (A + B) ^ ρ ≤ (2 * max A B) ^ ρ := Real.rpow_le_rpow (add_nonneg hA hB) hmax hρ
    _ = 2 ^ ρ * (max A B) ^ ρ := Real.mul_rpow (by norm_num) (le_max_of_le_left hA)
    _ ≤ 2 ^ ρ * (A ^ ρ + B ^ ρ) :=
        mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg (by norm_num) ρ)

private lemma rpow_mul_le_weighted_rpow_succ {A B ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ : 1 ≤ ρ) :
    A ^ ρ * B ≤ (ρ / (ρ + 1)) * A ^ (ρ + 1) + (1 / (ρ + 1)) * B ^ (ρ + 1) := by
  have hρ1 : 0 < ρ + 1 := by linarith
  have hw₁ : 0 ≤ ρ / (ρ + 1) := div_nonneg (by linarith) hρ1.le
  have hw₂ : 0 ≤ 1 / (ρ + 1) := div_nonneg zero_le_one hρ1.le
  have hw : ρ / (ρ + 1) + 1 / (ρ + 1) = 1 := by field_simp [hρ1.ne']
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
    (Real.rpow_nonneg hA (ρ + 1)) (Real.rpow_nonneg hB (ρ + 1)) hw
  have hp₁ : (A ^ (ρ + 1)) ^ (ρ / (ρ + 1)) = A ^ ρ := by
    rw [← Real.rpow_mul hA, mul_div_cancel₀ _ hρ1.ne']
  have hp₂ : (B ^ (ρ + 1)) ^ (1 / (ρ + 1)) = B := by
    rw [← Real.rpow_mul hB, mul_one_div_cancel hρ1.ne', Real.rpow_one]
  rwa [hp₁, hp₂] at hyoung

/-- Existence of an integrable dominating bound on `[-1, 1]` for the directional difference
quotient integrand $t \mapsto f(x, u(x) + t v(x)) v(x)$ under subcritical Lipschitz growth. -/
theorem exists_dominated_line_bound_of_subcritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M₀ c ρ : ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf0_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (u v : TauCeti.Wkp0 volume Ω 2 m) :
    ∃ bound : EuclideanSpace ℝ (Fin N) → ℝ,
      Integrable bound (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ t ∈ Icc (-1 : ℝ) 1,
          ‖f x (wkp0ValueL2 N m Ω u x + t * wkp0ValueL2 N m Ω v x) *
            wkp0ValueL2 N m Ω v x‖ ≤ bound x := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let u₀ : EuclideanSpace ℝ (Fin N) → ℝ := wkp0ValueL2 N m Ω u
  let v₀ : EuclideanSpace ℝ (Fin N) → ℝ := wkp0ValueL2 N m Ω v
  have h2_le : 2 ≤ sobolevCriticalExp N m := (two_lt_sobolevCriticalExp hm hN).le
  have hv1 : Integrable (fun x ↦ |v₀ x|) μ := by
    simpa only [Real.rpow_one, v₀] using
      integrable_rpow_abs_wkp0ValueL2 hm hN hΩ le_rfl (by linarith) v
  have hu2 : Integrable (fun x ↦ |u₀ x| ^ 2) μ := by
    simpa only [Real.rpow_two, u₀] using
      integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by norm_num) h2_le u
  have hv2 : Integrable (fun x ↦ |v₀ x| ^ 2) μ := by
    simpa only [Real.rpow_two, v₀] using
      integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by norm_num) h2_le v
  have hu_rho : Integrable (fun x ↦ |u₀ x| ^ (ρ + 1)) μ :=
    integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by linarith) hρ_hi u
  have hv_rho : Integrable (fun x ↦ |v₀ x| ^ (ρ + 1)) μ :=
    integrable_rpow_abs_wkp0ValueL2 hm hN hΩ (by linarith) hρ_hi v
  let bound : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    max M₀ 0 * |v₀ x| +
      max c 0 * 2 ^ ρ *
        ((ρ / (ρ + 1)) * |u₀ x| ^ (ρ + 1) +
          ((1 / (ρ + 1)) + 1) * |v₀ x| ^ (ρ + 1)) +
      max c 0 * (|u₀ x| ^ 2 + 3 * |v₀ x| ^ 2)
  have hbound_int : Integrable bound μ := by
    refine ((hv1.const_mul (max M₀ 0)).add ?_).add
      ((hu2.add (hv2.const_mul 3)).const_mul (max c 0))
    exact ((hu_rho.const_mul (ρ / (ρ + 1))).add
      (hv_rho.const_mul ((1 / (ρ + 1)) + 1))).const_mul (max c 0 * 2 ^ ρ)
  refine ⟨bound, hbound_int, ?_⟩
  filter_upwards [abs_reaction_le_of_subcritical hρ_lo hf0_bdd hf_lip] with x hreact t ht
  rw [Real.norm_eq_abs, abs_mul]
  have ht_abs : |t| ≤ 1 := abs_le.mpr ht
  have hlin : |u₀ x + t * v₀ x| ≤ |u₀ x| + |v₀ x| := by
    calc |u₀ x + t * v₀ x| ≤ |u₀ x| + |t * v₀ x| := abs_add_le _ _
      _ = |u₀ x| + |t| * |v₀ x| := by rw [abs_mul]
      _ ≤ |u₀ x| + 1 * |v₀ x| := by gcongr
      _ = |u₀ x| + |v₀ x| := by ring
  have hrpow : |u₀ x + t * v₀ x| ^ ρ ≤ 2 ^ ρ * (|u₀ x| ^ ρ + |v₀ x| ^ ρ) :=
    (Real.rpow_le_rpow (abs_nonneg _) hlin (by linarith)).trans
      (add_rpow_le_two_rpow_mul_add (abs_nonneg _) (abs_nonneg _) (by linarith))
  have hyoung1 : |u₀ x| ^ ρ * |v₀ x| ≤
      (ρ / (ρ + 1)) * |u₀ x| ^ (ρ + 1) + (1 / (ρ + 1)) * |v₀ x| ^ (ρ + 1) :=
    rpow_mul_le_weighted_rpow_succ (abs_nonneg _) (abs_nonneg _) hρ_lo
  have hv_succ : |v₀ x| ^ ρ * |v₀ x| = |v₀ x| ^ (ρ + 1) := by
    rcases eq_or_ne (v₀ x) 0 with hv0 | hv0
    · simp [hv0, Real.zero_rpow (by linarith : ρ + 1 ≠ 0)]
    · rw [← Real.rpow_add_one (abs_pos.mpr hv0).ne' ρ]
  have hyoung2 : 2 * (|u₀ x| * |v₀ x|) ≤ |u₀ x| ^ 2 + |v₀ x| ^ 2 := by
    nlinarith [sq_nonneg (|u₀ x| - |v₀ x|)]
  have hfx := hreact (u₀ x + t * v₀ x)
  calc |f x (u₀ x + t * v₀ x)| * |v₀ x|
      ≤ (max M₀ 0 + max c 0 * (|u₀ x + t * v₀ x| ^ ρ + 2 * |u₀ x + t * v₀ x|)) * |v₀ x| :=
        mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
    _ ≤ (max M₀ 0 + max c 0 * (2 ^ ρ * (|u₀ x| ^ ρ + |v₀ x| ^ ρ) +
          2 * (|u₀ x| + |v₀ x|))) * |v₀ x| := by gcongr
    _ = max M₀ 0 * |v₀ x| +
          max c 0 * 2 ^ ρ * (|u₀ x| ^ ρ * |v₀ x| + |v₀ x| ^ ρ * |v₀ x|) +
          max c 0 * (2 * (|u₀ x| * |v₀ x|) + 2 * |v₀ x| ^ 2) := by ring
    _ = max M₀ 0 * |v₀ x| +
          max c 0 * 2 ^ ρ * (|u₀ x| ^ ρ * |v₀ x| + |v₀ x| ^ (ρ + 1)) +
          max c 0 * (2 * (|u₀ x| * |v₀ x|) + 2 * |v₀ x| ^ 2) := by rw [hv_succ]
    _ ≤ max M₀ 0 * |v₀ x| +
          max c 0 * 2 ^ ρ *
            (((ρ / (ρ + 1)) * |u₀ x| ^ (ρ + 1) + (1 / (ρ + 1)) * |v₀ x| ^ (ρ + 1)) +
              |v₀ x| ^ (ρ + 1)) +
          max c 0 * ((|u₀ x| ^ 2 + |v₀ x| ^ 2) + 2 * |v₀ x| ^ 2) := by
        have hpos_c2 : 0 ≤ max c 0 * 2 ^ ρ :=
          mul_nonneg (le_max_right c 0) (Real.rpow_nonneg (by norm_num) ρ)
        gcongr
    _ = bound x := by dsimp only [bound]; ring

/-- Subcritical integrability of the reaction pairing $x \mapsto f(x, u(x)) v(x)$ on a bounded
domain $\Omega \subset \mathbb{R}^N$ ($1 \le m$, $2m < N$) for all $u, v \in H_0^m(\Omega)$. -/
theorem integrable_reaction_mul_of_subcritical {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M₀ c ρ : ℝ}
    (hρ_lo : 1 ≤ ρ) (hρ_hi : ρ + 1 ≤ sobolevCriticalExp N m)
    (hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), Continuous (f x))
    (hf_meas : ∀ y : ℝ, AEStronglyMeasurable (fun x ↦ f x y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hf0_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |f x 0| ≤ M₀)
    (hf_lip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y₁ y₂ : ℝ,
      |f x y₁ - f x y₂| ≤ c * |y₁ - y₂| * (|y₁| ^ (ρ - 1) + |y₂| ^ (ρ - 1) + 1))
    (u v : TauCeti.Wkp0 volume Ω 2 m) :
    Integrable (fun x ↦ f x (wkp0ValueL2 N m Ω u x) * wkp0ValueL2 N m Ω v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  obtain ⟨bound, hbound_int, hbound⟩ :=
    exists_dominated_line_bound_of_subcritical hm hN hΩ hρ_lo hρ_hi hf0_bdd hf_lip u v
  have hmeas_f := aestronglyMeasurable_caratheodory_comp hf_cont hf_meas
    (Lp.aestronglyMeasurable (wkp0ValueL2 N m Ω u))
  have hmeas := hmeas_f.mul (Lp.aestronglyMeasurable (wkp0ValueL2 N m Ω v))
  refine hbound_int.mono' hmeas ?_
  filter_upwards [hbound] with x hx
  simpa using hx 0 (by norm_num)

end CaratheodoryAndSubcritical

/-! ### 3. Dissipativity and Ambrosetti–Rabinowitz primitive upper bounds -/

section DissipativeAndARBounds

private lemma primitive_le_of_dissipative_abs_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    {C₀ C₁ : ℝ} (hdiss : ∀ θ : ℝ, θ * g θ ≤ -C₀ * θ ^ 2 + C₁ * |θ|) {y : ℝ} (hy : 0 ≤ y) :
    (∫ θ in (0 : ℝ)..y, g θ) ≤ -(C₀ / 2) * y ^ 2 + C₁ * |y| := by
  have hle_pos : ∀ θ : ℝ, 0 < θ → g θ ≤ -C₀ * θ + C₁ := fun θ hθ ↦ by
    have h := hdiss θ
    rw [abs_of_pos hθ] at h
    have hdiv : g θ ≤ (-C₀ * θ ^ 2 + C₁ * θ) / θ := (le_div_iff₀' hθ).mpr h
    have hsimp : (-C₀ * θ ^ 2 + C₁ * θ) / θ = -C₀ * θ + C₁ := by field_simp [hθ.ne']
    linarith
  have hg0 : g 0 ≤ C₁ := by
    let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n ↦ g (seq n)) atTop (𝓝 (g 0)) := (hg.tendsto 0).comp hseq_lim
    have h2 : Tendsto (fun n ↦ -C₀ * seq n + C₁) atTop (𝓝 (-C₀ * 0 + C₁)) :=
      ((continuous_const.mul continuous_id).add continuous_const |>.tendsto 0).comp hseq_lim
    simpa using le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n ↦ hle_pos (seq n) (by positivity))
  have hle_nonneg : ∀ θ : ℝ, 0 ≤ θ → g θ ≤ -C₀ * θ + C₁ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ with rfl | hpos
    · simpa using hg0
    · exact hle_pos θ hpos
  have hlin : ∫ θ in (0 : ℝ)..y, (-C₀ * θ + C₁) = -(C₀ / 2) * y ^ 2 + C₁ * y := by
    have hd : ∀ θ ∈ uIcc 0 y,
        HasDerivAt (fun s : ℝ ↦ -(C₀ / 2) * s ^ 2 + C₁ * s) (-C₀ * θ + C₁) θ := fun θ _ ↦ by
      have h1 := ((hasDerivAt_pow 2 θ).const_mul (-(C₀ / 2))).add
        ((hasDerivAt_id θ).const_mul C₁)
      have hsimp : -(C₀ / 2) * ((2 : ℕ) * θ ^ (2 - 1)) + C₁ * 1 = -C₀ * θ + C₁ := by
        push_cast; ring
      rwa [hsimp] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 y)]
    ring
  rw [abs_of_nonneg hy, ← hlin]
  exact intervalIntegral.integral_mono_on hy (hg.intervalIntegrable 0 y)
    (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 y)
    fun θ hθ ↦ hle_nonneg θ hθ.1

/-- From the dissipativity condition $\theta g(\theta) \le -C_0 \theta^2 + C_1 \theta$ with
$C_1 \ge 0$, the primitive $\int_0^y g(\theta)\,d\theta$ is bounded above by
$-(C_0 / 2) y^2 + C_1 |y|$ for all $y \in \mathbb{R}$. -/
theorem primitive_le_of_dissipative {g : ℝ → ℝ} (hg : Continuous g) {C₀ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hdiss : ∀ θ : ℝ, θ * g θ ≤ -C₀ * θ ^ 2 + C₁ * θ) (y : ℝ) :
    (∫ θ in (0 : ℝ)..y, g θ) ≤ -(C₀ / 2) * y ^ 2 + C₁ * |y| := by
  have hdiss_abs : ∀ θ : ℝ, θ * g θ ≤ -C₀ * θ ^ 2 + C₁ * |θ| := fun θ ↦ by
    linarith [hdiss θ, mul_le_mul_of_nonneg_left (le_abs_self θ) hC₁]
  rcases le_or_gt 0 y with hy | hy
  · exact primitive_le_of_dissipative_abs_nonneg hg hdiss_abs hy
  · have hdiss_neg : ∀ θ : ℝ, θ * (-g (-θ)) ≤ -C₀ * θ ^ 2 + C₁ * |θ| := fun θ ↦ by
      simpa [abs_neg] using hdiss_abs (-θ)
    have hneg := primitive_le_of_dissipative_abs_nonneg (hg.comp continuous_neg).neg hdiss_neg
      (neg_nonneg.mpr hy.le)
    have hchg : (∫ θ in (0 : ℝ)..(-y), -g (-θ)) = ∫ θ in (0 : ℝ)..y, g θ := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero, neg_neg,
        intervalIntegral.integral_symm, neg_neg]
    simpa [hchg, abs_neg] using hneg

/-- Combining dissipativity $y g(y) \le -C_0 y^2 + C_1 y$ ($C_1 \ge 0$) with the
Ambrosetti–Rabinowitz condition $0 < \mu_{\mathrm{ar}} \int_0^y g(\theta)\,d\theta \le y g(y)$ for
$|y| \ge R > 0$ yields a global quadratic upper bound on $\int_0^y g(\theta)\,d\theta$ with an
explicit constant depending only on $(C_0, C_1, \mu_{\mathrm{ar}}, R, \varepsilon)$. -/
theorem primitive_le_of_ar_and_dissipative {g : ℝ → ℝ} (hg : Continuous g)
    {C₀ C₁ μ_ar R ε : ℝ} (hμ : 0 < μ_ar) (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hε : 0 < ε)
    (hdiss : ∀ y : ℝ, y * g y ≤ -C₀ * y ^ 2 + C₁ * y)
    (har : ∀ y : ℝ, R ≤ |y| →
      0 < μ_ar * (∫ θ in (0 : ℝ)..y, g θ) ∧
        μ_ar * (∫ θ in (0 : ℝ)..y, g θ) ≤ y * g y)
    (y : ℝ) :
    (∫ θ in (0 : ℝ)..y, g θ) ≤
      (-(C₀ / μ_ar) + ε) * y ^ 2 +
        max (|C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 + C₁ * R)
          ((C₁ / μ_ar) ^ 2 / (4 * ε)) := by
  rcases le_or_gt R |y| with hyR | hyR
  · have har_le : μ_ar * (∫ θ in (0 : ℝ)..y, g θ) ≤ -C₀ * y ^ 2 + C₁ * |y| := by
      linarith [(har y hyR).2, hdiss y, mul_le_mul_of_nonneg_left (le_abs_self y) hC₁]
    have hdiv : (∫ θ in (0 : ℝ)..y, g θ) ≤ -(C₀ / μ_ar) * y ^ 2 + (C₁ / μ_ar) * |y| := by
      have h1 : (∫ θ in (0 : ℝ)..y, g θ) ≤ (-C₀ * y ^ 2 + C₁ * |y|) / μ_ar :=
        (le_div_iff₀' hμ).mpr har_le
      have h2 : (-C₀ * y ^ 2 + C₁ * |y|) / μ_ar = -(C₀ / μ_ar) * y ^ 2 + (C₁ / μ_ar) * |y| := by
        ring
      linarith
    have hyoung : (C₁ / μ_ar) * |y| ≤ ε * y ^ 2 + (C₁ / μ_ar) ^ 2 / (4 * ε) := by
      have hsq : 0 ≤ (2 * ε * |y| - C₁ / μ_ar) ^ 2 / (4 * ε) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have hexp : (2 * ε * |y| - C₁ / μ_ar) ^ 2 / (4 * ε) =
          ε * y ^ 2 - (C₁ / μ_ar) * |y| + (C₁ / μ_ar) ^ 2 / (4 * ε) := by
        have h4 : (4 * ε : ℝ) ≠ 0 := by positivity
        have hnum : (2 * ε * |y| - C₁ / μ_ar) ^ 2 =
            4 * ε ^ 2 * |y| ^ 2 - 4 * ε * (C₁ / μ_ar) * |y| + (C₁ / μ_ar) ^ 2 := by ring
        rw [hnum, sq_abs]
        field_simp [h4]
      linarith
    have hmax := le_max_right (|C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 + C₁ * R)
      ((C₁ / μ_ar) ^ 2 / (4 * ε))
    linarith
  · have hprim := primitive_le_of_dissipative hg hC₁ hdiss y
    have hy_sq : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hR]; exact hyR.le)
    have hquad_diff :
        (C₀ / μ_ar - C₀ / 2 - ε) * y ^ 2 ≤ |C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 := by
      calc (C₀ / μ_ar - C₀ / 2 - ε) * y ^ 2
          ≤ |C₀ / μ_ar - C₀ / 2 - ε| * y ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg y)
        _ ≤ |C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 :=
            mul_le_mul_of_nonneg_left hy_sq (abs_nonneg _)
    have hlin_R : C₁ * |y| ≤ C₁ * R := mul_le_mul_of_nonneg_left hyR.le hC₁
    have hmax := le_max_left (|C₀ / μ_ar - C₀ / 2 - ε| * R ^ 2 + C₁ * R)
      ((C₁ / μ_ar) ^ 2 / (4 * ε))
    linarith

end DissipativeAndARBounds

end Papers.arxiv_2507_20257
