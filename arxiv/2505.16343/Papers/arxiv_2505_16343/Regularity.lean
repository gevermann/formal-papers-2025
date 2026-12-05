/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16343.KernelHypotheses
public import Papers.arxiv_2505_16343.SolutionBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim

/-!
# `L^p`-Regularity and Sub-`σ`-Algebra Measurability of Solutions (§4.2)

Formalizes the `L^p`-regularity theorem (`thm:LpRegularity`), the exponential-moment linear
remark (`manuscript.tex:2208-2214`), and the sub-`σ`-algebra measurability corollary
(`cor:subSigma`) from Section 4.2 of *Neural Field Equations with random data*
(`arXiv:2505.16343`, `manuscript.tex:2090-2246, 4933-4948`) under standard Lean axioms:

1. **Input norm `L^p`-regularity**: `memLp_κg`, `memLp_κv`, `memLp_κf_of_memLp_toBCF`, and
   `memLp_κf_of_memLp`.
2. **Bound `L^p`-regularity (`M₀`, `M₁`)**:
   `memLp_solC0Bound_linear_of_hasExponentialKernelMoments`,
   `memLp_solC1Bound_linear_of_hasExponentialKernelMoments`,
   `memLp_solC0Bound_nonlinear`, and `memLp_solC1Bound_nonlinear`.
3. **Solution `L^p`-regularity (`thm:LpRegularity` and exponential remark)**:
   `memLp_nrnfSol_linear_of_hasExponentialKernelMoments`, `lpRegularity_linear`,
   `lpRegularity_nonlinear`, and `lpRegularity_nonlinear_of_memLp`.
4. **Sub-`σ`-algebra measurability (`cor:subSigma`)**:
   `subSigma_linear_of_aestronglyMeasurable`, `subSigma_nonlinear_of_aestronglyMeasurable`,
   `subSigma_linear_of_aemeasurable`, `subSigma_nonlinear_of_aemeasurable`,
   `subSigma_linear`, and `subSigma_nonlinear`.

## Main declarations

* `Papers.arxiv_2505_16343.memLp_κg`, `Papers.arxiv_2505_16343.memLp_κv`,
  `Papers.arxiv_2505_16343.memLp_κf_of_memLp_toBCF`,
  `Papers.arxiv_2505_16343.memLp_κf_of_memLp`.
* `Papers.arxiv_2505_16343.memLp_solC0Bound_linear_of_hasExponentialKernelMoments`,
  `Papers.arxiv_2505_16343.memLp_solC1Bound_linear_of_hasExponentialKernelMoments`,
  `Papers.arxiv_2505_16343.memLp_solC0Bound_nonlinear`,
  `Papers.arxiv_2505_16343.memLp_solC1Bound_nonlinear`.
* `Papers.arxiv_2505_16343.memLp_nrnfSol_linear_of_hasExponentialKernelMoments`,
  `Papers.arxiv_2505_16343.lpRegularity_linear`,
  `Papers.arxiv_2505_16343.lpRegularity_nonlinear`,
  `Papers.arxiv_2505_16343.lpRegularity_nonlinear_of_memLp`.
* `Papers.arxiv_2505_16343.subSigma_linear_of_aestronglyMeasurable`,
  `Papers.arxiv_2505_16343.subSigma_nonlinear_of_aestronglyMeasurable`,
  `Papers.arxiv_2505_16343.subSigma_linear`,
  `Papers.arxiv_2505_16343.subSigma_nonlinear`.

## Source correspondence

* `manuscript.tex:2125-2127`: `memLp_κg`, `memLp_κv`, `memLp_κf_of_memLp_toBCF`.
* `thm:LpRegularity` (`manuscript.tex:2102-2206`): `lpRegularity_linear`,
  `lpRegularity_nonlinear`, `lpRegularity_nonlinear_of_memLp`.
* Remark (`manuscript.tex:2208-2214`):
  `memLp_nrnfSol_linear_of_hasExponentialKernelMoments`.
* `cor:subSigma` (`manuscript.tex:2222-2246, 4933-4948`): `subSigma_linear`,
  `subSigma_nonlinear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

/-! ### Section 1: Input-data norm `L^p`-regularity -/

section InputNormLp

/-- `eLpNorm` of `κ_g` equals `eLpNorm` of `g` whenever `g` is strongly `μ_g`-measurable. -/
theorem eLpNorm_κg_eq {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} {Ωg : Type*} [MeasurableSpace Ωg] (μg : Measure Ωg)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} (hg : IsStrongRandomVariable μg g)
    (p : ℝ≥0∞) :
    eLpNorm (κg g) p μg = eLpNorm g p μg :=
  eLpNorm_norm g hg

/-- If `g ∈ L^p(Ω_g, C⁰(J, X))`, then `κ_g ∈ L^p(Ω_g, ℝ)`. -/
theorem memLp_κg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} {Ωg : Type*} [MeasurableSpace Ωg] {μg : Measure Ωg}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {p : ℝ≥0∞} (hg : MemLp g p μg) :
    MemLp (κg g) p μg := by
  rw [memLp_iff, eLpNorm_κg_eq μg hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

/-- `eLpNorm` of `κ_v` equals `eLpNorm` of `v` whenever `v` is strongly `μ_v`-measurable. -/
theorem eLpNorm_κv_eq {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωv : Type*} [MeasurableSpace Ωv] (μv : Measure Ωv)
    {v : Ωv → PhaseSpace D c} (hv : IsStrongRandomVariable μv v) (p : ℝ≥0∞) :
    eLpNorm (κv v) p μv = eLpNorm v p μv :=
  eLpNorm_norm v hv

/-- If `v ∈ L^p(Ω_v, X)`, then `κ_v ∈ L^p(Ω_v, ℝ)`. -/
theorem memLp_κv {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {c : PhaseChoice} {Ωv : Type*} [MeasurableSpace Ωv] {μv : Measure Ωv}
    {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞} (hv : MemLp v p μv) :
    MemLp (κv v) p μv := by
  rw [memLp_iff, eLpNorm_κv_eq μv hv.aestronglyMeasurable]
  exact hv.eLpNorm_lt_top

/-- `eLpNorm` of `κ_f` equals `eLpNorm` of `ω ↦ (f ω).toBCF` under strong measurability. -/
theorem eLpNorm_κf_eq_toBCF {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    {f : Ωf → BoundedContDiffOne}
    (hf : IsStrongRandomVariable μf (fun ω ↦ (f ω).toBCF)) (p : ℝ≥0∞) :
    eLpNorm (κf f) p μf = eLpNorm (fun ω ↦ (f ω).toBCF) p μf :=
  eLpNorm_norm (fun ω ↦ (f ω).toBCF) hf

/-- If `ω ↦ (f ω).toBCF` belongs to `L^p(Ω_f, BC(ℝ))`, then `κ_f ∈ L^p(Ω_f, ℝ)`. -/
theorem memLp_κf_of_memLp_toBCF {Ωf : Type*} [MeasurableSpace Ωf] {μf : Measure Ωf}
    {f : Ωf → BoundedContDiffOne} {p : ℝ≥0∞}
    (hf : MemLp (fun ω ↦ (f ω).toBCF) p μf) :
    MemLp (κf f) p μf := by
  rw [memLp_iff, eLpNorm_κf_eq_toBCF μf hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

/-- If `f ∈ L^p(Ω_f, BC¹(ℝ))`, then `ω ↦ (f ω).toBCF` belongs to `L^p(Ω_f, BC(ℝ))`. -/
theorem memLp_toBCF_of_memLp {Ωf : Type*} [MeasurableSpace Ωf] {μf : Measure Ωf}
    {f : Ωf → BoundedContDiffOne} {p : ℝ≥0∞} (hf : MemLp f p μf) :
    MemLp (fun ω ↦ (f ω).toBCF) p μf :=
  BoundedContDiffOne.toBCFCLM.comp_memLp' hf

/-- If `f ∈ L^p(Ω_f, BC¹(ℝ))`, then `κ_f ∈ L^p(Ω_f, ℝ)`. -/
theorem memLp_κf_of_memLp {Ωf : Type*} [MeasurableSpace Ωf] {μf : Measure Ωf}
    {f : Ωf → BoundedContDiffOne} {p : ℝ≥0∞} (hf : MemLp f p μf) :
    MemLp (κf f) p μf :=
  memLp_κf_of_memLp_toBCF (memLp_toBCF_of_memLp hf)

end InputNormLp

/-! ### Section 2: `L^p`-regularity of the bounds `M₀` and `M₁` -/

section BoundLp

/-- Linear `C⁰` bound `M₀ ∈ L^p(Ω)` under `HasExponentialKernelMoments`, for all `p : ℝ≥0∞`. -/
theorem memLp_solC0Bound_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solC0Bound .linear c w f g v) p (eventMeasure .linear μw μf μg μv) := by
  have hgv : MemLp (fun z : Ωg × Ωv ↦ κv v z.2 + κg g z.1 * T) p (μg.prod μv) :=
    ((memLp_κv hv).comp_measurePreserving measurePreserving_snd).add
      (((memLp_κg hg).comp_measurePreserving measurePreserving_fst).mul_const T)
  have hprod := memLp_mul_prod_of_memLp (hw.memLp_exp hT.le) hgv
  have heq :
      (fun z : Ωw × (Ωg × Ωv) ↦ Real.exp (κw w z.1 * T) * (κv v z.2.2 + κg g z.2.1 * T)) =
        solC0Bound .linear c w f g v := by
    ext ω
    rw [solC0Bound_linear, mul_comm]
    rfl
  rw [← heq]
  exact hprod

/-- Linear `C¹` bound `M₁ ∈ L^p(Ω)` under `HasExponentialKernelMoments`, for all `p : ℝ≥0∞`. -/
theorem memLp_solC1Bound_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solC1Bound .linear c w f g v) p (eventMeasure .linear μw μf μg μv) := by
  have hg_ev :
      MemLp (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦ κg g (eventG .linear ω)) p
        (eventMeasure .linear μw μf μg μv) :=
    (memLp_κg hg).comp_measurePreserving (measurePreserving_eventG .linear μw μf μg μv)
  have hc0 :
      MemLp (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦ 2 * solC0Bound .linear c w f g v ω) p
        (eventMeasure .linear μw μf μg μv) :=
    (memLp_solC0Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv f hw hg hv).const_mul
      2
  have hgv : MemLp (fun z : Ωg × Ωv ↦ κv v z.2 + κg g z.1 * T) p (μg.prod μv) :=
    ((memLp_κv hv).comp_measurePreserving measurePreserving_snd).add
      (((memLp_κg hg).comp_measurePreserving measurePreserving_fst).mul_const T)
  have hmul :
      MemLp
        (fun z : Ωw × (Ωg × Ωv) ↦
          (κw w z.1 * Real.exp (κw w z.1 * T)) * (κv v z.2.2 + κg g z.2.1 * T))
        p (μw.prod (μg.prod μv)) :=
    memLp_mul_prod_of_memLp (hw.memLp_mul_exp hT.le) hgv
  have hsum := hg_ev.add (hc0.add hmul)
  have heq :
      (fun ω : EventOmega .linear Ωw Ωf Ωg Ωv ↦
        κg g (eventG .linear ω) +
          (2 * solC0Bound .linear c w f g v ω +
            (κw w ω.1 * Real.exp (κw w ω.1 * T)) * (κv v ω.2.2 + κg g ω.2.1 * T))) =
        solC1Bound .linear c w f g v := by
    ext ω
    rw [solC1Bound_linear, solC0Bound_linear]
    change κg g (eventG .linear ω) +
        (2 * ((κv v (eventV .linear ω) + κg g (eventG .linear ω) * T) *
            Real.exp (κw w (eventW .linear ω) * T)) +
          (κw w (eventW .linear ω) * Real.exp (κw w (eventW .linear ω) * T)) *
            (κv v (eventV .linear ω) + κg g (eventG .linear ω) * T)) =
      κg g (eventG .linear ω) +
        (2 + κw w (eventW .linear ω)) *
          ((κv v (eventV .linear ω) + κg g (eventG .linear ω) * T) *
            Real.exp (κw w (eventW .linear ω) * T))
    ring
  rw [← heq]
  exact hsum

/-- Nonlinear `C⁰` bound `M₀ ∈ L^p(Ω)` for all `p : ℝ≥0∞`. -/
theorem memLp_solC0Bound_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solC0Bound .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hwκ : MemLp (κw w) p μw := memLp_κw hw
  have hfκ : MemLp (κf f) p μf := memLp_κf_of_memLp_toBCF hf
  have hgκ : MemLp (κg g) p μg := memLp_κg hg
  have hvκ : MemLp (κv v) p μv := memLp_κv hv
  have hf_prod : MemLp (fun z : Ωf × (Ωg × Ωv) ↦ κf f z.1) p (μf.prod (μg.prod μv)) :=
    hfκ.comp_measurePreserving measurePreserving_fst
  have hwf :
      MemLp
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κw w (eventW .nonlinear ω) * κf f (eventF ω))
        p (eventMeasure .nonlinear μw μf μg μv) :=
    memLp_mul_prod_of_memLp hwκ hf_prod
  have hDwf :
      MemLp
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω))
        p (eventMeasure .nonlinear μw μf μg μv) := by
    have hmul := hwf.const_mul (κD D)
    have heq :
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κD D * (κw w (eventW .nonlinear ω) * κf f (eventF ω))) =
          fun ω ↦ κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) := by
      ext ω
      rw [mul_assoc]
    rwa [← heq]
  have hg_ev :
      MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦ κg g (eventG .nonlinear ω)) p
        (eventMeasure .nonlinear μw μf μg μv) :=
    hgκ.comp_measurePreserving (measurePreserving_eventG .nonlinear μw μf μg μv)
  have hv_ev :
      MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦ κv v (eventV .nonlinear ω)) p
        (eventMeasure .nonlinear μw μf μg μv) :=
    hvκ.comp_measurePreserving (measurePreserving_eventV .nonlinear μw μf μg μv)
  have hsum :
      MemLp
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          2 * (κv v (eventV .nonlinear ω) +
            (κg g (eventG .nonlinear ω) + κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω))))
        p (eventMeasure .nonlinear μw μf μg μv) :=
    (hv_ev.add (hg_ev.add hDwf)).const_mul 2
  have hmeas :
      AEStronglyMeasurable (solC0Bound .nonlinear c w f g v)
        (eventMeasure .nonlinear μw μf μg μv) := by
    have hmax := continuous_max.comp_aestronglyMeasurable
      (hv_ev.aestronglyMeasurable.prodMk (hg_ev.add hDwf).aestronglyMeasurable)
    exact ((aestronglyMeasurable_const (b := (2 : ℝ))).mul hmax).congr
      (.of_forall fun ω ↦ (solC0Bound_nonlinear c w f g v ω).symm)
  refine hsum.mono' hmeas (.of_forall fun ω ↦ ?_)
  rw [solC0Bound_nonlinear]
  have ha : 0 ≤ κv v (eventV .nonlinear ω) := nonneg_κv v _
  have hb :
      0 ≤ κg g (eventG .nonlinear ω) + κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) :=
    add_nonneg (nonneg_κg g _)
      (mul_nonneg (mul_nonneg (pos_κD D).le (nonneg_κw w _)) (nonneg_κf f _))
  have hmax_nonneg :
      0 ≤ 2 * max (κv v (eventV .nonlinear ω))
        (κg g (eventG .nonlinear ω) + κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω)) :=
    mul_nonneg (by norm_num) (le_max_of_le_left ha)
  rw [Real.norm_of_nonneg hmax_nonneg]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)) (by norm_num)

/-- Nonlinear `C¹` bound `M₁ ∈ L^p(Ω)` for all `p : ℝ≥0∞`. -/
theorem memLp_solC1Bound_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solC1Bound .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hm0 := memLp_solC0Bound_nonlinear c μw μf μg μv hw hf hg hv
  have hg_ev :
      MemLp (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦ κg g (eventG .nonlinear ω)) p
        (eventMeasure .nonlinear μw μf μg μv) :=
    (memLp_κg hg).comp_measurePreserving (measurePreserving_eventG .nonlinear μw μf μg μv)
  have hf_prod : MemLp (fun z : Ωf × (Ωg × Ωv) ↦ κf f z.1) p (μf.prod (μg.prod μv)) :=
    (memLp_κf_of_memLp_toBCF hf).comp_measurePreserving measurePreserving_fst
  have hwf :
      MemLp
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κw w (eventW .nonlinear ω) * κf f (eventF ω))
        p (eventMeasure .nonlinear μw μf μg μv) :=
    memLp_mul_prod_of_memLp (memLp_κw hw) hf_prod
  have hDwf :
      MemLp
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω))
        p (eventMeasure .nonlinear μw μf μg μv) := by
    have hmul := hwf.const_mul (κD D)
    have heq :
        (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
          κD D * (κw w (eventW .nonlinear ω) * κf f (eventF ω))) =
          fun ω ↦ κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω) := by
      ext ω
      rw [mul_assoc]
    rwa [← heq]
  have hsum := ((hm0.const_mul 2).add hg_ev).add hDwf
  have heq :
      (fun ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv ↦
        2 * solC0Bound .nonlinear c w f g v ω + κg g (eventG .nonlinear ω) +
          κD D * κw w (eventW .nonlinear ω) * κf f (eventF ω)) =
        solC1Bound .nonlinear c w f g v := by
    ext ω
    rw [solC1Bound_nonlinear]
  rw [← heq]
  exact hsum

end BoundLp

/-! ### Section 3: `L^p`-regularity of solutions (`thm:LpRegularity` and exponential remark) -/

section SolutionLpRegularity

/-- Linear exponential-moment regularity: for the linear neural field (`L = 1`), under
`HasExponentialKernelMoments μw w p` (instead of `w ∈ L^∞`), `g ∈ L^p`, and `v ∈ L^p`, the
canonical solution and every solution of `prob:NRNF` lie in `L^p(Ω, C¹(J, X))` and
`L^p(Ω, C⁰(J, X))` for every exponent `p : ℝ≥0∞`. -/
theorem memLp_nrnfSol_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w)
    (hw_exp : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfSol hT .linear c w f g v) p (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfSol hT .linear c w f g v ω).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
      MemLp u p (eventMeasure .linear μw μf μg μv) ∧
        MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .linear μw μf μg μv) := by
  have hf_vac : ModelMode.linear = .nonlinear → IsStrongRandomVariable μf f := fun h ↦ by cases h
  have hsol := isNRNFSolution_nrnfSol hT .linear c μw μf μg μv
    hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc0_bdd := memLp_solC0Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv f
    hw_exp hg hv
  have hc1_bdd := memLp_solC1Bound_linear_of_hasExponentialKernelMoments hT c μw μf μg μv f
    hw_exp hg hv
  have hmeas_c1 := aestronglyMeasurable_nrnfSol hT .linear c μw μf μg μv
    hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hmeas_c0 := aestronglyMeasurable_nrnfSol_toFun hT .linear c μw μf μg μv
    hw_strong hf_vac hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc1_nrnf :
      MemLp (nrnfSol hT .linear c w f g v) p (eventMeasure .linear μw μf μg μv) :=
    hc1_bdd.mono' hmeas_c1 (ae_norm_le_solC1Bound hT .linear c μw μf μg μv hsol)
  have hc0_nrnf :
      MemLp (fun ω ↦ (nrnfSol hT .linear c w f g v ω).toFun) p
        (eventMeasure .linear μw μf μg μv) :=
    hc0_bdd.mono' hmeas_c0 (ae_norm_toFun_le_solC0Bound hT .linear c μw μf μg μv hsol)
  refine ⟨hc1_nrnf, hc0_nrnf, fun u hu ↦ ?_⟩
  have hae : u =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v :=
    nrnfSol_ae_unique hT .linear c μw μf μg μv hu
  have hae_toFun :
      (fun ω ↦ (u ω).toFun) =ᵐ[eventMeasure .linear μw μf μg μv]
        fun ω ↦ (nrnfSol hT .linear c w f g v ω).toFun :=
    hae.mono fun ω hω ↦ congrArg ContDiffOneIcc.toFun hω
  exact ⟨hc1_nrnf.ae_eq hae.symm, hc0_nrnf.ae_eq hae_toFun.symm⟩

/-- **Theorem `thm:LpRegularity` (part 1, linear case)**: if `1 ≤ p < ∞`, `w ∈ L^∞(Ω_w, W)`,
`g ∈ L^p(Ω_g, C⁰(J, X))`, and `v ∈ L^p(Ω_v, X)`, then the unique solution `u` to the linear random
neural field equation (`L = 1`) lies in `L^p(Ω, C¹(J, X))` (and `L^p(Ω, C⁰(J, X))`). -/
theorem lpRegularity_linear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (_hp1 : 1 ≤ p) (_hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfSol hT .linear c w f g v) p (eventMeasure .linear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfSol hT .linear c w f g v ω).toFun) p
      (eventMeasure .linear μw μf μg μv) ∧
    ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
      MemLp u p (eventMeasure .linear μw μf μg μv) ∧
        MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .linear μw μf μg μv) :=
  memLp_nrnfSol_linear_of_hasExponentialKernelMoments hT c μw μf μg μv f
    hw.aestronglyMeasurable (hasExponentialKernelMoments_of_memLp_top μw hw p) hg hv

/-- General-exponent `L^p`-regularity of the nonlinear neural-field solution (`L = 0`), valid for
every `p : ℝ≥0∞`. -/
theorem memLp_nrnfSol_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞}
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfSol hT .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfSol hT .nonlinear c w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
        MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) := by
  have hsol := isNRNFSolution_nrnfSol hT .nonlinear c μw μf μg μv
    hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc0_bdd := memLp_solC0Bound_nonlinear c μw μf μg μv hw hf_bcf hg hv
  have hc1_bdd := memLp_solC1Bound_nonlinear c μw μf μg μv hw hf_bcf hg hv
  have hmeas_c1 := aestronglyMeasurable_nrnfSol hT .nonlinear c μw μf μg μv
    hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hmeas_c0 := aestronglyMeasurable_nrnfSol_toFun hT .nonlinear c μw μf μg μv
    hw.aestronglyMeasurable (fun _ ↦ hf_strong) hg.aestronglyMeasurable hv.aestronglyMeasurable
  have hc1_nrnf :
      MemLp (nrnfSol hT .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) :=
    hc1_bdd.mono' hmeas_c1 (ae_norm_le_solC1Bound hT .nonlinear c μw μf μg μv hsol)
  have hc0_nrnf :
      MemLp (fun ω ↦ (nrnfSol hT .nonlinear c w f g v ω).toFun) p
        (eventMeasure .nonlinear μw μf μg μv) :=
    hc0_bdd.mono' hmeas_c0 (ae_norm_toFun_le_solC0Bound hT .nonlinear c μw μf μg μv hsol)
  refine ⟨hc1_nrnf, hc0_nrnf, fun u hu ↦ ?_⟩
  have hae : u =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v :=
    nrnfSol_ae_unique hT .nonlinear c μw μf μg μv hu
  have hae_toFun :
      (fun ω ↦ (u ω).toFun) =ᵐ[eventMeasure .nonlinear μw μf μg μv]
        fun ω ↦ (nrnfSol hT .nonlinear c w f g v ω).toFun :=
    hae.mono fun ω hω ↦ congrArg ContDiffOneIcc.toFun hω
  exact ⟨hc1_nrnf.ae_eq hae.symm, hc0_nrnf.ae_eq hae_toFun.symm⟩

/-- **Theorem `thm:LpRegularity` (part 2, nonlinear case)**: if `1 ≤ p < ∞`, `w ∈ L^p(Ω_w, W)`,
`f` is a strongly `μ_f`-measurable `BC¹(ℝ)`-valued random variable with `f ∈ L^p(Ω_f, BC(ℝ))`,
`g ∈ L^p(Ω_g, C⁰(J, X))`, and `v ∈ L^p(Ω_v, X)`, then the unique solution `u` to the nonlinear
random neural field equation (`L = 0`) lies in `L^p(Ω, C¹(J, X))` and `L^p(Ω, C⁰(J, X))`. -/
theorem lpRegularity_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (_hp1 : 1 ≤ p) (_hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfSol hT .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfSol hT .nonlinear c w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
        MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) :=
  memLp_nrnfSol_nonlinear hT c μw μf μg μv hw hf_strong hf_bcf hg hv

/-- Corollary of `lpRegularity_nonlinear` assuming `f ∈ L^p(Ω_f, BC¹(ℝ))` directly. -/
theorem lpRegularity_nonlinear_of_memLp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf : MemLp f p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (nrnfSol hT .nonlinear c w f g v) p (eventMeasure .nonlinear μw μf μg μv) ∧
    MemLp (fun ω ↦ (nrnfSol hT .nonlinear c w f g v ω).toFun) p
      (eventMeasure .nonlinear μw μf μg μv) ∧
    ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
      MemLp u p (eventMeasure .nonlinear μw μf μg μv) ∧
        MemLp (fun ω ↦ (u ω).toFun) p (eventMeasure .nonlinear μw μf μg μv) :=
  lpRegularity_nonlinear hT c μw μf μg μv hp1 hptop hw hf.aestronglyMeasurable
    (memLp_toBCF_of_memLp hf) hg hv

end SolutionLpRegularity

/-! ### Section 4: Sub-`σ`-algebra measurability (`cor:subSigma`) -/

section SubSigmaMeasurability

private theorem isProbabilityMeasure_trim {Ω : Type*} {G m : MeasurableSpace Ω}
    (μ : @Measure Ω m) [@IsProbabilityMeasure Ω m μ] (hm : G ≤ m) :
    @IsProbabilityMeasure Ω G (μ.trim hm) :=
  ⟨by rw [@trim_measurableSet_eq Ω G m μ Set.univ hm (@MeasurableSet.univ Ω G), measure_univ]⟩

private theorem aestronglyMeasurable_of_aemeasurable_borel
    {Ω Y : Type*} (G : MeasurableSpace Ω) [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {μ : @Measure Ω G} {u : Ω → Y}
    (hu : @AEMeasurable Ω Y (borel Y) G u μ) :
    AEStronglyMeasurable[G] u μ := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  exact hu.aestronglyMeasurable

private theorem aestronglyMeasurable_of_measurable_borel
    {Ω Y : Type*} (G : MeasurableSpace Ω) [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {μ : @Measure Ω G} {u : Ω → Y}
    (hu : @Measurable Ω Y G (borel Y) u) :
    AEStronglyMeasurable[G] u μ := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  exact hu.aestronglyMeasurable

/-- **`cor:subSigma` (part 1, linear case, strong measurability form)**: if `w`, `g`, `v` are
strongly measurable for sub-`σ`-algebras `G_w`, `G_g`, `G_v` with respect to the trimmed
measures, then `nrnfSol` is strongly measurable and `L^p` for `prodSubSigma` on the trimmed
product measure, and agrees a.e. with a `prodSubSigma`-measurable `C¹(J, X)`-valued random
variable `u₀` that coincides `ℙ`-a.s. with every solution of `prob:NRNF`. -/
theorem subSigma_linear_of_aestronglyMeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : AEStronglyMeasurable[Gw] w (μw.trim hmw))
    (hg_sub : AEStronglyMeasurable[Gg] g (μg.trim hmg))
    (hv_sub : AEStronglyMeasurable[Gv] v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfSol hT .linear c w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfSol hT .linear c w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfSol hT .linear c w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ := by
  have hpw := isProbabilityMeasure_trim μw hmw
  have hpf := isProbabilityMeasure_trim μf (le_rfl : mf ≤ mf)
  have hpg := isProbabilityMeasure_trim μg hmg
  have hpv := isProbabilityMeasure_trim μv hmv
  have hw_trim : MemLp (m0 := Gw) w ∞ (μw.trim hmw) := by
    rw [memLp_iff, eLpNorm_trim_ae hmw hw_sub]
    exact hw
  have hg_trim : MemLp (m0 := Gg) g p (μg.trim hmg) := by
    rw [memLp_iff, eLpNorm_trim_ae hmg hg_sub]
    exact hg
  have hv_trim : MemLp (m0 := Gv) v p (μv.trim hmv) := by
    rw [memLp_iff, eLpNorm_trim_ae hmv hv_sub]
    exact hv
  have hreg := @lpRegularity_linear d D _ T hT c Ωw Ωf Ωg Ωv Gw mf Gg Gv
    (μw.trim hmw) (μf.trim le_rfl) (μg.trim hmg) (μv.trim hmv)
    hpw hpf hpg hpv w f g v p hp1 hptop hw_trim hg_trim hv_trim
  have hevent := eventMeasure_trim_eq .linear μw μf μg μv hmw le_rfl hmg hmv
  have hmem_trim :
      MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfSol hT .linear c w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)) := by
    rw [memLp_iff, hevent]
    exact hreg.1
  have hstrong_trim :
      @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfSol hT .linear c w f g v) :=
    hmem_trim.aestronglyMeasurable
  obtain ⟨u₀, hu₀_meas, hu₀_ae⟩ :=
    (@isStrongRandomVariable_iff_ae_isRandomVariable
      (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
      (prodSubSigma .linear Gw mf Gg Gv) _ _ _ _ _
      ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
      (nrnfSol hT .linear c w f g v)).mp hstrong_trim
  have hu₀_ae_trim :
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
        (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfSol hT .linear c w f g v :=
    hu₀_ae.symm
  have hu₀_ae_amb :
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v :=
    ae_of_ae_trim (prodSubSigma_le .linear hmw le_rfl hmg hmv) hu₀_ae_trim
  refine ⟨hstrong_trim, hmem_trim, u₀, hu₀_meas, hu₀_ae_trim, hu₀_ae_amb, fun u hu ↦ ?_⟩
  exact (nrnfSol_ae_unique hT .linear c μw μf μg μv hu).trans hu₀_ae_amb.symm

/-- **`cor:subSigma` (part 2, nonlinear case, strong/a.e.-measurability form)**: if `w`, `g`, `v`
are strongly measurable for `G_w`, `G_g`, `G_v` and `f` is `G_f`-a.e.-measurable (and strongly
`μ_f`-measurable in `BC¹(ℝ)`), then `nrnfSol` is strongly measurable and `L^p` for `prodSubSigma`
on the trimmed product measure, and agrees a.e. with a `prodSubSigma`-measurable `C¹(J, X)`-valued
random variable `u₀` that coincides `ℙ`-a.s. with every solution of `prob:NRNF`. -/
theorem subSigma_nonlinear_of_aestronglyMeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : AEStronglyMeasurable[Gw] w (μw.trim hmw))
    (hf_sub : AEMeasurable[Gf] f (μf.trim hmf))
    (hg_sub : AEStronglyMeasurable[Gg] g (μg.trim hmg))
    (hv_sub : AEStronglyMeasurable[Gv] v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfSol hT .nonlinear c w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfSol hT .nonlinear c w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfSol hT .nonlinear c w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ := by
  have hpw := isProbabilityMeasure_trim μw hmw
  have hpf := isProbabilityMeasure_trim μf hmf
  have hpg := isProbabilityMeasure_trim μg hmg
  have hpv := isProbabilityMeasure_trim μv hmv
  have hw_trim : MemLp (m0 := Gw) w p (μw.trim hmw) := by
    rw [memLp_iff, eLpNorm_trim_ae hmw hw_sub]
    exact hw
  have hf_trim_strong : AEStronglyMeasurable[Gf] f (μf.trim hmf) :=
    aestronglyMeasurable_trim_of_aestronglyMeasurable_of_aemeasurable hmf hf_strong hf_sub
  have hf_bcf_trim_strong :
      AEStronglyMeasurable[Gf] (fun ω ↦ (f ω).toBCF) (μf.trim hmf) :=
    BoundedContDiffOne.toBCFCLM.continuous.comp_aestronglyMeasurable hf_trim_strong
  have hf_bcf_trim : MemLp (m0 := Gf) (fun ω ↦ (f ω).toBCF) p (μf.trim hmf) := by
    rw [memLp_iff, eLpNorm_trim_ae hmf hf_bcf_trim_strong]
    exact hf_bcf
  have hg_trim : MemLp (m0 := Gg) g p (μg.trim hmg) := by
    rw [memLp_iff, eLpNorm_trim_ae hmg hg_sub]
    exact hg
  have hv_trim : MemLp (m0 := Gv) v p (μv.trim hmv) := by
    rw [memLp_iff, eLpNorm_trim_ae hmv hv_sub]
    exact hv
  have hreg := @lpRegularity_nonlinear d D _ T hT c Ωw Ωf Ωg Ωv Gw Gf Gg Gv
    (μw.trim hmw) (μf.trim hmf) (μg.trim hmg) (μv.trim hmv)
    hpw hpf hpg hpv w f g v p hp1 hptop hw_trim hf_trim_strong hf_bcf_trim hg_trim hv_trim
  have hevent := eventMeasure_trim_eq .nonlinear μw μf μg μv hmw hmf hmg hmv
  have hmem_trim :
      MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfSol hT .nonlinear c w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) := by
    rw [memLp_iff, hevent]
    exact hreg.1
  have hstrong_trim :
      @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfSol hT .nonlinear c w f g v) :=
    hmem_trim.aestronglyMeasurable
  obtain ⟨u₀, hu₀_meas, hu₀_ae⟩ :=
    (@isStrongRandomVariable_iff_ae_isRandomVariable
      (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
      (prodSubSigma .nonlinear Gw Gf Gg Gv) _ _ _ _ _
      ((eventMeasure .nonlinear μw μf μg μv).trim (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
      (nrnfSol hT .nonlinear c w f g v)).mp hstrong_trim
  have hu₀_ae_trim :
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
        (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfSol hT .nonlinear c w f g v :=
    hu₀_ae.symm
  have hu₀_ae_amb :
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v :=
    ae_of_ae_trim (prodSubSigma_le .nonlinear hmw hmf hmg hmv) hu₀_ae_trim
  refine ⟨hstrong_trim, hmem_trim, u₀, hu₀_meas, hu₀_ae_trim, hu₀_ae_amb, fun u hu ↦ ?_⟩
  exact (nrnfSol_ae_unique hT .nonlinear c μw μf μg μv hu).trans hu₀_ae_amb.symm

/-- **`cor:subSigma` (part 1, linear case, Borel a.e.-measurability form)**. -/
theorem subSigma_linear_of_aemeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : @AEMeasurable Ωw (KernelSpace D c) (borel _) Gw w (μw.trim hmw))
    (hg_sub :
      @AEMeasurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) (borel _) Gg g (μg.trim hmg))
    (hv_sub : @AEMeasurable Ωv (PhaseSpace D c) (borel _) Gv v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfSol hT .linear c w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfSol hT .linear c w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfSol hT .linear c w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ :=
  subSigma_linear_of_aestronglyMeasurable hT c Gw Gg Gv μw μf μg μv hmw hmg hmv f hp1 hptop
    hw hg hv
    (aestronglyMeasurable_of_aemeasurable_borel Gw hw_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gg hg_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gv hv_sub)

/-- **`cor:subSigma` (part 2, nonlinear case, Borel a.e.-measurability form)**. -/
theorem subSigma_nonlinear_of_aemeasurable
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_sub : @AEMeasurable Ωw (KernelSpace D c) (borel _) Gw w (μw.trim hmw))
    (hf_sub : AEMeasurable[Gf] f (μf.trim hmf))
    (hg_sub :
      @AEMeasurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) (borel _) Gg g (μg.trim hmg))
    (hv_sub : @AEMeasurable Ωv (PhaseSpace D c) (borel _) Gv v (μv.trim hmv)) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfSol hT .nonlinear c w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfSol hT .nonlinear c w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfSol hT .nonlinear c w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ :=
  subSigma_nonlinear_of_aestronglyMeasurable hT c Gw Gf Gg Gv μw μf μg μv hmw hmf hmg hmv
    hp1 hptop hw hf_strong hf_bcf hg hv
    (aestronglyMeasurable_of_aemeasurable_borel Gw hw_sub)
    hf_sub
    (aestronglyMeasurable_of_aemeasurable_borel Gg hg_sub)
    (aestronglyMeasurable_of_aemeasurable_borel Gv hv_sub)

/-- **`cor:subSigma` (part 1, linear case)**: if `w`, `g`, `v` are measurable with respect to
sub-`σ`-algebras `G_w ⊆ F_w`, `G_g ⊆ F_g`, `G_v ⊆ F_v` under the hypotheses of
`lpRegularity_linear`, then `nrnfSol` is strongly measurable and `L^p` with respect to the
product sub-`σ`-algebra `G_w × G_g × G_v`, and agrees a.e. with a `G_w × G_g × G_v`-measurable
solution `u₀` that coincides `ℙ`-a.s. with every solution of `prob:NRNF`. -/
theorem subSigma_linear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w ∞ μw) (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_meas : @Measurable Ωw (KernelSpace D c) Gw (borel _) w)
    (hg_meas : @Measurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) Gg (borel _) g)
    (hv_meas : @Measurable Ωv (PhaseSpace D c) Gv (borel _) v) :
    @IsStrongRandomVariable (EventOmega .linear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .linear Gw mf Gg Gv) _
        ((eventMeasure .linear μw μf μg μv).trim (prodSubSigma_le .linear hmw le_rfl hmg hmv))
        (nrnfSol hT .linear c w f g v) ∧
    MemLp (m0 := prodSubSigma .linear Gw mf Gg Gv) (nrnfSol hT .linear c w f g v) p
        ((eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)) ∧
    ∃ u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .linear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .linear Gw mf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .linear μw μf μg μv).trim
          (prodSubSigma_le .linear hmw le_rfl hmg hmv)]
        nrnfSol hT .linear c w f g v ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ :=
  subSigma_linear_of_aestronglyMeasurable hT c Gw Gg Gv μw μf μg μv hmw hmg hmv f hp1 hptop
    hw hg hv
    (aestronglyMeasurable_of_measurable_borel Gw hw_meas)
    (aestronglyMeasurable_of_measurable_borel Gg hg_meas)
    (aestronglyMeasurable_of_measurable_borel Gv hv_meas)

/-- **`cor:subSigma` (part 2, nonlinear case)**: if `w`, `f`, `g`, `v` are measurable with
respect to sub-`σ`-algebras `G_w ⊆ F_w`, `G_f ⊆ F_f`, `G_g ⊆ F_g`, `G_v ⊆ F_v` under the
hypotheses of `lpRegularity_nonlinear`, then `nrnfSol` is strongly measurable and `L^p` with
respect to the product sub-`σ`-algebra `G_w × G_f × G_g × G_v`, and agrees a.e. with a
`G_w × G_f × G_g × G_v`-measurable solution `u₀` that coincides `ℙ`-a.s. with every solution
of `prob:NRNF`. -/
theorem subSigma_nonlinear
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    (Gw : MeasurableSpace Ωw) (Gf : MeasurableSpace Ωf)
    (Gg : MeasurableSpace Ωg) (Gv : MeasurableSpace Ωv)
    [mw : MeasurableSpace Ωw] [mf : MeasurableSpace Ωf]
    [mg : MeasurableSpace Ωg] [mv : MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (hmw : Gw ≤ mw) (hmf : Gf ≤ mf) (hmg : Gg ≤ mg) (hmv : Gv ≤ mv)
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hw : MemLp w p μw) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf)
    (hg : MemLp g p μg) (hv : MemLp v p μv)
    (hw_meas : @Measurable Ωw (KernelSpace D c) Gw (borel _) w)
    (hf_meas : @Measurable Ωf BoundedContDiffOne Gf _ f)
    (hg_meas : @Measurable Ωg C(Set.Icc (0 : ℝ) T, PhaseSpace D c) Gg (borel _) g)
    (hv_meas : @Measurable Ωv (PhaseSpace D c) Gv (borel _) v) :
    @IsStrongRandomVariable (EventOmega .nonlinear Ωw Ωf Ωg Ωv)
        (ContDiffOneIcc T hT (PhaseSpace D c)) (prodSubSigma .nonlinear Gw Gf Gg Gv) _
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv))
        (nrnfSol hT .nonlinear c w f g v) ∧
    MemLp (m0 := prodSubSigma .nonlinear Gw Gf Gg Gv) (nrnfSol hT .nonlinear c w f g v) p
        ((eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)) ∧
    ∃ u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
      @Measurable (EventOmega .nonlinear Ωw Ωf Ωg Ωv) (ContDiffOneIcc T hT (PhaseSpace D c))
          (prodSubSigma .nonlinear Gw Gf Gg Gv) _ u₀ ∧
      u₀ =ᵐ[(eventMeasure .nonlinear μw μf μg μv).trim
          (prodSubSigma_le .nonlinear hmw hmf hmg hmv)]
        nrnfSol hT .nonlinear c w f g v ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ :=
  subSigma_nonlinear_of_aestronglyMeasurable hT c Gw Gf Gg Gv μw μf μg μv hmw hmf hmg hmv
    hp1 hptop hw hf_strong hf_bcf hg hv
    (aestronglyMeasurable_of_measurable_borel Gw hw_meas)
    (Measurable.aemeasurable (μ := μf.trim hmf) hf_meas)
    (aestronglyMeasurable_of_measurable_borel Gg hg_meas)
    (aestronglyMeasurable_of_measurable_borel Gv hv_meas)

end SubSigmaMeasurability

end Papers.arxiv_2505_16343
