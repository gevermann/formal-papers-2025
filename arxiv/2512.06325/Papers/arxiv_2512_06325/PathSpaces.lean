module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import PaperLib.Probability.LargeDeviations.InverseContraction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Data.EReal.Operations

/-!
# Function Spaces on `[0, 1]`, LDP Definitions, and Continuous Contraction Lemma

This module introduces Lebesgue measure on `[0, 1]` (`unitLebesgue`), the canonical Borel
structure and integral metric formula on `Lp ℝ p unitLebesgue`, the continuous linear
$1$-Lipschitz injections `C([0, 1], ℝ) →L[ℝ] Lp ℝ p unitLebesgue` (`continuousToLp`,
`continuousToLpOne`) and `Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue` (`lpToLpOne`) for
`1 ≤ p`, the paper's local large deviation principle (`HasLocalLDP`, Definition 1), exponential
tightness and Borel-set LDP characterizations (Definitions 2 and 3), the Dembo–Zeitouni upgrade
`ET ∧ LLDP ⇒ LDP` (`hasLDP_of_isExponentiallyTight_of_hasLocalLDP`), and Auxiliary Lemma 1
(`hasLDP_lpOne_of_continuous`, `hasLDP_lp_of_continuous`).

## Main declarations

- `Papers.«arxiv-2512.06325».unitLebesgue`,
  `Papers.«arxiv-2512.06325».instIsProbabilityMeasureUnitLebesgue`,
  `Papers.«arxiv-2512.06325».instMeasurableSpaceLpUnitLebesgue`,
  `Papers.«arxiv-2512.06325».instBorelSpaceLpUnitLebesgue`,
  `Papers.«arxiv-2512.06325».dist_lpOne_eq_integral_abs_sub`: Lebesgue measure on `[0, 1]`,
  Borel measurable structure on `Lp ℝ p unitLebesgue`, and the `L¹([0, 1])` integral metric.
- `Papers.«arxiv-2512.06325».extendUnitInterval`, `Papers.«arxiv-2512.06325».continuousToLp`,
  `Papers.«arxiv-2512.06325».continuousToLpOne`, `Papers.«arxiv-2512.06325».lpToLpOne`:
  canonical $1$-Lipschitz injective continuous linear embeddings.
- `Papers.«arxiv-2512.06325».HasLocalLDP`,
  `Papers.«arxiv-2512.06325».isExponentiallyTight_invSpeed_iff_forall_pos`,
  `Papers.«arxiv-2512.06325».hasLDP_borel_bounds`,
  `Papers.«arxiv-2512.06325».hasLDP_of_isExponentiallyTight_of_hasLocalLDP`: Definitions 1–3
  (`\label{d1.1}`, `\label{d1.2}`, `\label{d1.3}`) and `ET ∧ LLDP ⇒ LDP`.
- `Papers.«arxiv-2512.06325».hasLDP_lpOne_of_continuous`,
  `Papers.«arxiv-2512.06325».hasLDP_lp_of_continuous`: Lemma 1 (`\label{l.1}`).

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 2 (`\label{dmr}`, lines 293–357): `unitLebesgue`, `dist_lpOne_eq_integral_abs_sub`,
    `continuousToLpOne`, `continuousToLp`, `HasLocalLDP`,
    `isExponentiallyTight_invSpeed_iff_forall_pos`, `hasLDP_borel_bounds`.
  - Section 3.1 (lines 428–431): `hasLDP_of_isExponentiallyTight_of_hasLocalLDP`.
  - Lemma `\label{l.1}` (lines 932–948): `hasLDP_lpOne_of_continuous`, `hasLDP_lp_of_continuous`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Lebesgue Measure and `L^p([0, 1])` Borel Space -/

/-- Lebesgue measure on `ℝ` restricted to the closed unit interval `[0, 1]`. -/
@[expose] noncomputable def unitLebesgue : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `unitLebesgue`. -/
theorem unitLebesgue_def : unitLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUnitLebesgue : IsProbabilityMeasure unitLebesgue where
  measure_univ := by simp [unitLebesgue]

theorem unitLebesgue_univ : unitLebesgue Set.univ = 1 := measure_univ

/-- Borel measurable space on `L^p([0, 1])` for `1 ≤ p`. -/
noncomputable instance instMeasurableSpaceLpUnitLebesgue (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasurableSpace (Lp ℝ p unitLebesgue) :=
  borel (Lp ℝ p unitLebesgue)

instance instBorelSpaceLpUnitLebesgue (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BorelSpace (Lp ℝ p unitLebesgue) :=
  ⟨rfl⟩

/-- The metric `ρ_L(u, v)` on `L¹([0, 1])` equals `∫ t in [0, 1], |u(t) - v(t)| dt`
(`wr1.tex`, lines 295–297). -/
theorem dist_lpOne_eq_integral_abs_sub (u v : Lp ℝ 1 unitLebesgue) :
    dist u v = ∫ t in Set.Icc (0 : ℝ) 1, |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t| := by
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (u - v))]
  have hu : Integrable (u : ℝ → ℝ) unitLebesgue := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hv : Integrable (v : ℝ → ℝ) unitLebesgue := memLp_one_iff_integrable.mp (Lp.memLp v)
  have hint : Integrable (fun t ↦ |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|) unitLebesgue :=
    (hu.sub hv).abs
  have hae : (fun t ↦ ‖((u - v : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) t‖ₑ) =ᵐ[unitLebesgue]
      fun t ↦ ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t| := by
    filter_upwards [Lp.coeFn_sub u v] with t ht
    rw [ht, Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rfl

/-! ### Continuous Embeddings `C([0, 1], ℝ) ↪ L^p([0, 1]) ↪ L¹([0, 1])` -/

/-- Zero-extended extension of a function on `unitInterval` to `ℝ`. -/
@[expose] noncomputable def extendUnitInterval (f : unitInterval → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val f 0

/-- Definitional expansion of `extendUnitInterval`. -/
theorem extendUnitInterval_def (f : unitInterval → ℝ) :
    extendUnitInterval f = Function.extend Subtype.val f 0 := rfl

@[simp]
theorem extendUnitInterval_apply (f : unitInterval → ℝ) (t : unitInterval) :
    extendUnitInterval f t.1 = f t :=
  Subtype.val_injective.extend_apply f 0 t

theorem extendUnitInterval_eq_zero_of_not_mem {f : unitInterval → ℝ} {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : extendUnitInterval f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨t, ht⟩ ↦ hx (ht ▸ t.2)

private lemma continuousOn_extendUnitInterval (f : C(unitInterval, ℝ)) :
    ContinuousOn (extendUnitInterval f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (Set.Icc (0 : ℝ) 1).domRestrict (extendUnitInterval f) = f :=
    funext fun t ↦ extendUnitInterval_apply f t
  rw [hEq]
  exact f.continuous

lemma memLp_extendUnitInterval (f : C(unitInterval, ℝ)) (p : ℝ≥0∞) :
    MemLp (extendUnitInterval f) p unitLebesgue := by
  refine MemLp.of_bound
    (ContinuousOn.aestronglyMeasurable (continuousOn_extendUnitInterval f) measurableSet_Icc)
    ‖f‖ ?_
  rw [unitLebesgue, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun x hx ↦ by
    rw [extendUnitInterval_apply f ⟨x, hx⟩, Real.norm_eq_abs]
    exact f.norm_coe_le_norm ⟨x, hx⟩

/-- Canonical $1$-Lipschitz continuous linear inclusion `C([0, 1], ℝ) →L[ℝ] Lp ℝ p unitLebesgue`
for `1 ≤ p`. -/
noncomputable def continuousToLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    C(unitInterval, ℝ) →L[ℝ] Lp ℝ p unitLebesgue :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_extendUnitInterval f p).toLp (extendUnitInterval f)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [(memLp_extendUnitInterval (f + g) p).coeFn_toLp,
          Lp.coeFn_add ((memLp_extendUnitInterval f p).toLp (extendUnitInterval f))
            ((memLp_extendUnitInterval g p).toLp (extendUnitInterval g)),
          (memLp_extendUnitInterval f p).coeFn_toLp,
          (memLp_extendUnitInterval g p).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hfg hadd hf hg hx
        rw [hfg, hadd, Pi.add_apply, hf, hg,
          extendUnitInterval_apply (f + g : C(unitInterval, ℝ)) ⟨x, hx⟩,
          extendUnitInterval_apply f ⟨x, hx⟩, extendUnitInterval_apply g ⟨x, hx⟩]
        rfl
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(memLp_extendUnitInterval (c • f) p).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extendUnitInterval f p).toLp (extendUnitInterval f)),
          (memLp_extendUnitInterval f p).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with x hcf hsmul hf hx
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf,
          extendUnitInterval_apply (c • f : C(unitInterval, ℝ)) ⟨x, hx⟩,
          extendUnitInterval_apply f ⟨x, hx⟩]
        rfl }
    1 fun f ↦ by
      rw [one_mul]
      have hae : ∀ᵐ x ∂unitLebesgue, ‖extendUnitInterval f x‖ ≤ ‖f‖ := by
        rw [unitLebesgue, ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun x hx ↦ by
          rw [extendUnitInterval_apply f ⟨x, hx⟩, Real.norm_eq_abs]
          exact f.norm_coe_le_norm ⟨x, hx⟩
      have hbound : eLpNorm (extendUnitInterval f) p unitLebesgue ≤ ENNReal.ofReal ‖f‖ := by
        have hasm : AEStronglyMeasurable (extendUnitInterval f) unitLebesgue :=
          ContinuousOn.aestronglyMeasurable (continuousOn_extendUnitInterval f) measurableSet_Icc
        simpa using eLpNorm_le_of_ae_bound hasm hae
      change ‖(memLp_extendUnitInterval f p).toLp (extendUnitInterval f)‖ ≤ ‖f‖
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg f))

theorem continuousToLp_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(unitInterval, ℝ)) :
    ((continuousToLp p f : Lp ℝ p unitLebesgue) : ℝ → ℝ) =ᵐ[unitLebesgue]
      extendUnitInterval f := by
  exact MemLp.coeFn_toLp (memLp_extendUnitInterval f p)

theorem continuousToLp_eq_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(unitInterval, ℝ)) :
    continuousToLp p f = (memLp_extendUnitInterval f p).toLp (extendUnitInterval f) := by rfl

/-- `continuousToLp p` is $1$-Lipschitz. -/
theorem lipschitzWith_continuousToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LipschitzWith 1 (continuousToLp p) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    have hnorm : ‖continuousToLp p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)

/-- `continuousToLp p` is continuous. -/
theorem continuous_continuousToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (continuousToLp p) :=
  (continuousToLp p).continuous

/-- `continuousToLp p` is Borel measurable. -/
@[fun_prop]
theorem measurable_continuousToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Measurable (continuousToLp p) :=
  (continuous_continuousToLp p).measurable

/-- `continuousToLp p` is injective: distinct continuous functions on `[0, 1]` define distinct
`L^p([0, 1])` classes. -/
theorem continuousToLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (continuousToLp p) := by
  intro f g hfg
  have hae : extendUnitInterval f =ᵐ[unitLebesgue] extendUnitInterval g :=
    (continuousToLp_coeFn p f).symm.trans
      ((EventuallyEq.of_eq (congrArg (fun u : Lp ℝ p unitLebesgue ↦ (u : ℝ → ℝ)) hfg)).trans
        (continuousToLp_coeFn p g))
  ext t
  by_contra hne
  have hpos : 0 < |f t - g t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (((f.continuous.sub g.continuous).abs).continuousAt (x := t)) (|f t - g t| / 2) (half_pos hpos)
  have ht0 : 0 ≤ (t : ℝ) := unitInterval.nonneg t
  have ht1 : (t : ℝ) ≤ 1 := unitInterval.le_one t
  let a : ℝ := max 0 (t.1 - δ / 2)
  let b : ℝ := min 1 (t.1 + δ / 2)
  have hab : a < b := by
    dsimp only [a, b]
    exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
  have hsub : Set.Ioo a b ⊆
      {x | extendUnitInterval f x ≠ extendUnitInterval g x} ∩ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left 0 _).trans hx.1.le, hx.2.le.trans (min_le_left 1 _)⟩
    refine ⟨?_, hxIcc⟩
    have hdist : dist (⟨x, hxIcc⟩ : unitInterval) t < δ := by
      change |x - t.1| < δ
      rw [abs_lt]; constructor <;>
        linarith [(le_max_right 0 _).trans_lt hx.1, hx.2.trans_le (min_le_right 1 _)]
    have hdiff := hball hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    change extendUnitInterval f x ≠ extendUnitInterval g x
    rw [extendUnitInterval_apply f ⟨x, hxIcc⟩, extendUnitInterval_apply g ⟨x, hxIcc⟩]
    have h1 : (⇑f - ⇑g) t = f t - g t := rfl
    have h2 : (⇑f - ⇑g) ⟨x, hxIcc⟩ = f ⟨x, hxIcc⟩ - g ⟨x, hxIcc⟩ := rfl
    rw [h1, h2] at hdiff
    have hpos' : 0 < |f ⟨x, hxIcc⟩ - g ⟨x, hxIcc⟩| := by linarith
    exact sub_ne_zero.mp (abs_pos.mp hpos')
  have hzero : unitLebesgue {x | extendUnitInterval f x ≠ extendUnitInterval g x} = 0 :=
    ae_iff.mp hae
  rw [unitLebesgue, Measure.restrict_apply' measurableSet_Icc] at hzero
  have hpos_meas : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by simp [Real.volume_Ioo, hab]
  exact hpos_meas.ne' (le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le)

/-- Canonical $1$-Lipschitz continuous linear inclusion `C([0, 1], ℝ) →L[ℝ] Lp ℝ 1 unitLebesgue`. -/
@[expose] noncomputable def continuousToLpOne : C(unitInterval, ℝ) →L[ℝ] Lp ℝ 1 unitLebesgue :=
  continuousToLp 1

theorem continuousToLpOne_def : continuousToLpOne = continuousToLp 1 := by rfl

theorem continuousToLpOne_coeFn (f : C(unitInterval, ℝ)) :
    ((continuousToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) =ᵐ[unitLebesgue]
      extendUnitInterval f := by
  exact continuousToLp_coeFn 1 f

/-- `continuousToLpOne` is $1$-Lipschitz. -/
theorem lipschitzWith_continuousToLpOne : LipschitzWith 1 continuousToLpOne :=
  lipschitzWith_continuousToLp 1

/-- `continuousToLpOne` is continuous. -/
theorem continuous_continuousToLpOne : Continuous continuousToLpOne :=
  continuous_continuousToLp 1

/-- `continuousToLpOne` is Borel measurable. -/
@[fun_prop]
theorem measurable_continuousToLpOne : Measurable continuousToLpOne :=
  measurable_continuousToLp 1

/-- `continuousToLpOne` is injective: distinct continuous functions on `[0, 1]` define distinct
`L¹([0, 1])` classes. -/
theorem continuousToLpOne_injective : Function.Injective continuousToLpOne :=
  continuousToLp_injective 1

private lemma memLp_one_of_memLp (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (u : Lp ℝ p unitLebesgue) :
    MemLp (u : ℝ → ℝ) 1 unitLebesgue :=
  (Lp.memLp u).mono_exponent hp.out

/-- Canonical $1$-Lipschitz continuous linear inclusion
`Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue` for `1 ≤ p`. -/
noncomputable def lpToLpOne (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    Lp ℝ p unitLebesgue →L[ℝ] Lp ℝ 1 unitLebesgue :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_one_of_memLp p u).toLp (u : ℝ → ℝ)
      map_add' := fun u v ↦ by
        ext1
        filter_upwards [(memLp_one_of_memLp p (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_one_of_memLp p u).toLp (u : ℝ → ℝ))
            ((memLp_one_of_memLp p v).toLp (v : ℝ → ℝ)),
          (memLp_one_of_memLp p u).coeFn_toLp,
          (memLp_one_of_memLp p v).coeFn_toLp,
          Lp.coeFn_add u v] with x huv hadd hu hv hpadd
        rw [huv, hpadd, hadd, Pi.add_apply, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ by
        ext1
        filter_upwards [(memLp_one_of_memLp p (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_one_of_memLp p u).toLp (u : ℝ → ℝ)),
          (memLp_one_of_memLp p u).coeFn_toLp,
          Lp.coeFn_smul c u] with x hcu hsmul hu hpsmul
        rw [hcu, hpsmul, RingHom.id_apply, hsmul, Pi.smul_apply, Pi.smul_apply, hu] }
    1 fun u ↦ by
      rw [one_mul]
      change ‖(memLp_one_of_memLp p u).toLp (u : ℝ → ℝ)‖ ≤ ‖u‖
      rw [Lp.norm_toLp]
      have hle : eLpNorm (u : ℝ → ℝ) 1 unitLebesgue ≤ eLpNorm (u : ℝ → ℝ) p unitLebesgue :=
        eLpNorm_le_eLpNorm_of_exponent_le hp.out
      calc (eLpNorm (u : ℝ → ℝ) 1 unitLebesgue).toReal
          ≤ (eLpNorm (u : ℝ → ℝ) p unitLebesgue).toReal :=
            ENNReal.toReal_mono (Lp.eLpNorm_lt_top u).ne hle
        _ = ‖u‖ := by rw [Lp.norm_def]

theorem lpToLpOne_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp ℝ p unitLebesgue) :
    ((lpToLpOne p u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) =ᵐ[unitLebesgue] u := by
  exact MemLp.coeFn_toLp (memLp_one_of_memLp p u)

theorem lpToLpOne_continuousToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(unitInterval, ℝ)) :
    lpToLpOne p (continuousToLp p f) = continuousToLpOne f := by
  ext1
  exact (lpToLpOne_coeFn p _).trans
    ((continuousToLp_coeFn p f).trans (continuousToLpOne_coeFn f).symm)

theorem lipschitzWith_lpToLpOne (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LipschitzWith 1 (lpToLpOne p) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    have hnorm : ‖lpToLpOne p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)

theorem continuous_lpToLpOne (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (lpToLpOne p) :=
  (lpToLpOne p).continuous

@[fun_prop]
theorem measurable_lpToLpOne (p : ℝ≥0∞) [Fact (1 ≤ p)] : Measurable (lpToLpOne p) :=
  (continuous_lpToLpOne p).measurable

theorem lpToLpOne_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (lpToLpOne p) := by
  intro u v huv
  have hae : (u : ℝ → ℝ) =ᵐ[unitLebesgue] (v : ℝ → ℝ) :=
    (lpToLpOne_coeFn p u).symm.trans
      ((EventuallyEq.of_eq (congrArg (fun w : Lp ℝ 1 unitLebesgue ↦ (w : ℝ → ℝ)) huv)).trans
        (lpToLpOne_coeFn p v))
  exact Lp.ext hae

/-! ### Definitions 1–3 (LLDP, ET, LDP) and `ET ∧ LLDP ⇒ LDP` -/

/-- **Definition 1 (`\label{d1.1}` of `wr1.tex`)**:
a sequence of probability laws `μ n` on a metric space `X` satisfies the *local large deviation
principle* (`LLDP`) with normalizing speed `ψ(n)` and rate function `J : X → ℝ≥0∞` if for every
`x : X`, both the scaled logarithmic `limsup` and `liminf` on open `ε`-balls around `x` converge to
`-J(x)` as `ε ↓ 0`. -/
def HasLocalLDP {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (ψ : ℕ → ℝ) (μ : ℕ → Measure X) (J : X → ℝ≥0∞) : Prop :=
  ∀ x : X,
    Tendsto (fun ε : ℝ ↦
      limsup (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x ε))) atTop)
      (𝓝[>] 0) (𝓝 (-(J x : EReal))) ∧
    Tendsto (fun ε : ℝ ↦
      liminf (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x ε))) atTop)
      (𝓝[>] 0) (𝓝 (-(J x : EReal)))

/-- **Definition 2 (`\label{d1.2}` of `wr1.tex`)**:
equivalence between `IsExponentiallyTight atTop (invSpeed ψ) μ` and the paper's positive-threshold
formulation `∀ N > 0, ∃ K compact, limsup_{n → ∞} (ψ n)⁻¹ log μ_n(Kᶜ) ≤ -N`. -/
theorem isExponentiallyTight_invSpeed_iff_forall_pos {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {ψ : ℕ → ℝ} (hψ : Tendsto ψ atTop atTop) {μ : ℕ → Measure X} :
    IsExponentiallyTight atTop (invSpeed ψ) μ ↔
      ∀ N : ℝ, 0 < N → ∃ K : Set X, IsCompact K ∧
        limsup (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n Kᶜ)) atTop ≤
          (-N : EReal) := by
  rw [isExponentiallyTight_iff_forall_real]
  have hcongr (K : Set X) :
      limsup (fun n : ℕ ↦ ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n Kᶜ)) atTop =
      limsup (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n Kᶜ)) atTop :=
    limsup_congr ((hψ.eventually_gt_atTop 0).mono fun n hn ↦ invSpeed_mul_log_eq_of_pos hn _)
  simp_rw [hcongr]
  refine ⟨fun h N _ ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨K, hK, hlt⟩ := h N
    exact ⟨K, hK, hlt.le⟩
  · obtain ⟨K, hK, hle⟩ := h (max M 0 + 1) (by positivity)
    refine ⟨K, hK, hle.trans_lt ?_⟩
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith [le_max_left M 0]

/-- **Definition 3 (`\label{d1.3}` of `wr1.tex`)**:
for any Borel set `B` in `X`, `HasLDP atTop (invSpeed ψ) μ J` (with `ψ n → +∞`) implies the
closure upper bound `limsup ≤ -J([B])` and interior lower bound `liminf ≥ -J((B))`. -/
theorem hasLDP_borel_bounds {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ψ : ℕ → ℝ} (hψ : Tendsto ψ atTop atTop) {μ : ℕ → Measure X} {J : X → ℝ≥0∞}
    (hLDP : HasLDP atTop (invSpeed ψ) μ J) (B : Set X) :
    limsup (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n B)) atTop ≤
        -(↑(sInf (J '' closure B)) : EReal) ∧
      -(↑(sInf (J '' interior B)) : EReal) ≤
        liminf (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n B)) atTop := by
  obtain ⟨_, hlow, hub⟩ := (hasLDP_invSpeed_iff hψ).mp hLDP
  refine ⟨?_, ?_⟩
  · refine (limsup_le_limsup ((hψ.eventually_gt_atTop 0).mono fun n hn ↦ ?_)).trans
      (hub (closure B) isClosed_closure)
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono subset_closure))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn.le))
  · refine (hlow (interior B) isOpen_interior).trans
      (liminf_le_liminf ((hψ.eventually_gt_atTop 0).mono fun n hn ↦ ?_))
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono interior_subset))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn.le))

/-- **Dembo–Zeitouni Lemma 4.1.23 (`ET ∧ LLDP ⇒ LDP`, `wr1.tex` line 430)**:
on any metric measurable space `X`, exponential tightness together with the local large deviation
principle (`HasLocalLDP`) implies both `HasLDP` and `IsGoodRateFunction J` (without assuming lower
semicontinuity of `J` a priori). -/
theorem hasLDP_of_isExponentiallyTight_of_hasLocalLDP {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {ψ : ℕ → ℝ} (hψ : Tendsto ψ atTop atTop) {μ : ℕ → Measure X}
    {J : X → ℝ≥0∞} (ht : IsExponentiallyTight atTop (invSpeed ψ) μ)
    (hloc : HasLocalLDP ψ μ J) :
    HasLDP atTop (invSpeed ψ) μ J ∧ IsGoodRateFunction J := by
  have hε : Tendsto (invSpeed ψ) atTop (𝓝 0) := tendsto_invSpeed_zero hψ
  have hε_pos : ∀ᶠ n in atTop, 0 < invSpeed ψ n := eventually_invSpeed_pos hψ
  have hsup_eq (x : X) (δ : ℝ) :
      limsup (fun n : ℕ ↦
        ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop =
      limsup (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop :=
    limsup_congr ((hψ.eventually_gt_atTop 0).mono fun n hn ↦ invSpeed_mul_log_eq_of_pos hn _)
  have hinf_eq (x : X) (δ : ℝ) :
      liminf (fun n : ℕ ↦
        ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop =
      liminf (fun n : ℕ ↦ (((ψ n)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop :=
    liminf_congr ((hψ.eventually_gt_atTop 0).mono fun n hn ↦ invSpeed_mul_log_eq_of_pos hn _)
  have hlow (x : X) (δ : ℝ) (hδ : 0 < δ) :
      -(J x : EReal) ≤
        liminf (fun n : ℕ ↦
          ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop := by
    rw [hinf_eq]
    refine le_of_tendsto (hloc x).2 ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε'
    exact liminf_le_liminf ((hψ.eventually_gt_atTop 0).mono fun n hn ↦
      mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono (Metric.ball_subset_ball hε'.2.le)))
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn.le)))
  have hub (x : X) :
      (⨅ (δ : ℝ) (_ : 0 < δ),
        limsup (fun n : ℕ ↦
          ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop) ≤
        -(J x : EReal) := by
    refine ge_of_tendsto (hloc x).1 ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε' : 0 < ε)
    rw [← hsup_eq]
    exact iInf₂_le ε hε'
  have hJ_eq : J = optimalLDUpperRate atTop (invSpeed ψ) μ := by
    ext x
    rw [optimalLDUpperRate_eq_iSup_ball]
    refine le_antisymm ?_ (iSup₂_le fun δ hδ ↦ ?_)
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      have hc' : -(J x : EReal) < -(c : EReal) :=
        EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc)
      have hev := (tendsto_order.mp (hloc x).1).2 _ hc'
      obtain ⟨δ, hδ_lt, hδ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      rw [← hsup_eq] at hδ_lt
      refine le_iSup₂_of_le δ hδ_pos ?_
      have hle : (c : EReal) ≤
          -limsup (fun n : ℕ ↦
            ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop :=
        EReal.le_neg_of_le_neg hδ_lt.le
      simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hle
    · have hle :
          -limsup (fun n : ℕ ↦
            ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop ≤
          (J x : EReal) := by
        have hinf_le : -(J x : EReal) ≤
            limsup (fun n : ℕ ↦
              ((invSpeed ψ n : ℝ) : EReal) * ENNReal.log (μ n (Metric.ball x δ))) atTop :=
          (hlow x δ hδ).trans liminf_le_limsup
        exact EReal.neg_le.mp hinf_le
      simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal hle
  have hJ_lsc : LowerSemicontinuous J := by
    rw [hJ_eq]
    exact lowerSemicontinuous_optimalLDUpperRate _ _ _
  exact ⟨hasLDP_of_ball_bounds_of_isExponentiallyTight hε hε_pos hJ_lsc ht hlow hub,
    isGoodRateFunction_of_ball_bounds_of_isExponentiallyTight hε hε_pos hJ_lsc ht hlow hub⟩

/-! ### Auxiliary Lemma 1: Contraction from `C([0, 1], ℝ)` to `L¹([0, 1])` and `L^p([0, 1])` -/

@[simp]
theorem contractedRate_continuousToLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : C(unitInterval, ℝ) → ℝ≥0∞) (f : C(unitInterval, ℝ)) :
    contractedRate (continuousToLp p) J (continuousToLp p f) = J f := by
  refine le_antisymm contractedRate_le (le_contractedRate_iff.mpr fun g hg ↦ ?_)
  rw [continuousToLp_injective p hg]

theorem contractedRate_continuousToLp_of_not_mem_range (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : C(unitInterval, ℝ) → ℝ≥0∞) {u : Lp ℝ p unitLebesgue}
    (hu : u ∉ Set.range (continuousToLp p)) :
    contractedRate (continuousToLp p) J u = ⊤ := by
  rw [contractedRate_apply]
  exact iInf_eq_top.mpr fun g ↦ iInf_eq_top.mpr fun hg ↦ absurd ⟨g, hg⟩ hu

@[simp]
theorem contractedRate_continuousToLpOne_apply (J : C(unitInterval, ℝ) → ℝ≥0∞)
    (f : C(unitInterval, ℝ)) :
    contractedRate continuousToLpOne J (continuousToLpOne f) = J f :=
  contractedRate_continuousToLp_apply 1 J f

theorem contractedRate_continuousToLpOne_of_not_mem_range (J : C(unitInterval, ℝ) → ℝ≥0∞)
    {u : Lp ℝ 1 unitLebesgue} (hu : u ∉ Set.range continuousToLpOne) :
    contractedRate continuousToLpOne J u = ⊤ :=
  contractedRate_continuousToLp_of_not_mem_range 1 J hu

/-- **Auxiliary Lemma 1 (`L^p([0, 1])` form, `\label{l.1}` of `wr1.tex`)**:
any sequence of random processes on `C([0, 1], ℝ)` satisfying an LDP with a good rate function `J`
also satisfies an LDP in `L^p([0, 1])` (`1 ≤ p`) with the same speed and contracted rate
functional `contractedRate (continuousToLp p) J` (which agrees with `J` on `C([0, 1], ℝ)` and
is `∞` outside). -/
theorem hasLDP_lp_of_continuous {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure C(unitInterval, ℝ)} {J : C(unitInterval, ℝ) → ℝ≥0∞}
    (hLDP : HasLDP l ε μ J) (hJ : IsGoodRateFunction J) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasLDP l ε (fun i ↦ (μ i).map (continuousToLp p))
      (contractedRate (continuousToLp p) J) ∧
      IsGoodRateFunction (contractedRate (continuousToLp p) J) :=
  ⟨hLDP.map hJ (continuous_continuousToLp p),
    hJ.contractedRate (continuous_continuousToLp p)⟩

/-- **Auxiliary Lemma 1 (`\label{l.1}` of `wr1.tex`)**:
any sequence of random processes satisfying an LDP in `(C([0, 1], ℝ), ρ)` with speed `ε` and a
good rate function `J` also satisfies an LDP in `(L¹([0, 1]), ρ_L)` with the same speed and
good contracted rate function `contractedRate continuousToLpOne J`. -/
theorem hasLDP_lpOne_of_continuous {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}
    {μ : ι → Measure C(unitInterval, ℝ)} {J : C(unitInterval, ℝ) → ℝ≥0∞}
    (hLDP : HasLDP l ε μ J) (hJ : IsGoodRateFunction J) :
    HasLDP l ε (fun i ↦ (μ i).map continuousToLpOne)
      (contractedRate continuousToLpOne J) ∧
      IsGoodRateFunction (contractedRate continuousToLpOne J) :=
  hasLDP_lp_of_continuous hLDP hJ 1

end Papers.arxiv_2512_06325
