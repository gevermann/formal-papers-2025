module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2511_07650.DensityLaws
public import Papers.arxiv_2511_07650.FiniteBufferVolterra
public import Papers.arxiv_2511_07650.FiniteBufferVolterraDet
public import Papers.arxiv_2511_07650.ZeroBufferVolterra
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2511_07650.Volterra
import TauCeti.Probability.Cdf
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Domain Witnesses and Discontinuous Exponential-Service Solutions

Formalizes the joint non-vacuity domain witness and explicit exponential-service Volterra
solutions in `arXiv:2511.07650v2` (`queue_loss_v2.tex`):

1. **Joint domain non-vacuity witness** (`hasDensityOnPos_expMeasure`,
   `lossSystem_nonvacuity_witness`): constructs a probability space carrying independent Poisson
   arrival processes (`Measure.poissonLaw`, `λ ≡ 2`) and i.i.d. `expMeasure 1` service times
   jointly satisfying all hypotheses of `zeroBuffer_fluidLimit`,
   `zeroBuffer_fluidLimit_of_cap_empty`, `finiteBuffer_fluidLimit`, and
   `finiteBuffer_fluidLimit_of_cap_empty` on `[0, 1]` with `c = 1`, `β = 1`, `r₀ = 0`.
2. **Closed-form exponential-service solutions and discontinuity witnesses**: solves the empty-start
   `M_t/M/c_n/c_n` (`zbExampleRho`, `zbExampleW`) and `M_t/M/c_n/(c_n+b_n)` (`fbScaled*`,
   `fbExample*`) Volterra equations on `[0, 1]` with `λ ≡ 2` and `expMeasure 1` service,
   witnessing `\label{rk:wdiscontinuous}` (`zeroBuffer_canonical_discontinuous_continuous_lambda`)
   and `\label{rk:w3discontinuous}` (`finiteBuffer_canonical_discontinuous_continuous_lambda`).

## Formalization notes

None (see `Papers/arxiv-2511.07650/OperationalOptimization.lean` and
`README.md#formalization-notes` for Section 5.2.1–5.2.2 operational optimization errata).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section DomainWitness

private lemma indepFun_comp_of_map {Ω γ δ₁ δ₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    [MeasurableSpace δ₁] [MeasurableSpace δ₂] {P : Measure Ω} {Q : Measure γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {π : Ω → γ}
    (hπ : Measurable π) (hmap : P.map π = Q) {f : γ → δ₁} {g : γ → δ₂} (hf : Measurable f)
    (hg : Measurable g) (hInd : IndepFun f g Q) : IndepFun (f ∘ π) (g ∘ π) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hπ).aemeasurable (hg.comp hπ).aemeasurable]
  change P.map ((fun x ↦ (f x, g x)) ∘ π) = (P.map (f ∘ π)).prod (P.map (g ∘ π))
  rw [← Measure.map_map (hf.prodMk hg) hπ, ← Measure.map_map hf hπ, ← Measure.map_map hg hπ, hmap]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hInd

private lemma infinitePi_coord_indep_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_m : ∀ i, Measurable (X i))
    (hX_map : P.map (fun ω i ↦ X i ω) = Measure.infinitePi fun _ : ℕ ↦ μ) :
    iIndepFun X P ∧ ∀ i, HasLaw (X i) μ P := by
  have hlaw (i : ℕ) : HasLaw (X i) μ P := ⟨(hX_m i).aemeasurable, by
    rw [show X i = Function.eval i ∘ fun ω j ↦ X j ω from rfl, ← Measure.map_map
      (measurable_pi_apply i) (measurable_pi_iff.mpr hX_m), hX_map, Measure.infinitePi_map_eval]⟩
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hX_m).mpr
    ((funext fun i ↦ (hlaw i).map_eq.symm) ▸ hX_map), hlaw⟩

private lemma max_one_div_tendsto_one :
    Tendsto (fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    dsimp only; rw [max_eq_right hn, div_self (by exact_mod_cast (by omega : n ≠ 0))]⟩)

private lemma div_self_tendsto_one : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
    (div_self (by exact_mod_cast (by omega : n ≠ 0))).symm⟩)

/-- An exponential measure `expMeasure r` with rate `r > 0` satisfies `HasDensityOnPos` with
Lebesgue density `exponentialPDFReal r`. -/
theorem hasDensityOnPos_expMeasure {r : ℝ} (hr : 0 < r) :
    HasDensityOnPos (expMeasure r) (exponentialPDFReal r) := by
  refine ⟨exponentialPDFReal_nonneg hr, measurable_exponentialPDFReal r, ?_⟩
  let ν : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal r x))
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine Measure.ext_of_Iic (expMeasure r) ν fun a ↦ ?_
  rw [← ofReal_cdf (expMeasure r) a, cdf_expMeasure_eq hr a]
  dsimp only [ν]
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rcases le_or_gt a 0 with ha | ha
  · have hinter : Iic a ∩ Ioi 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro hx; linarith
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure]
    split_ifs with h0
    · have : a = 0 := le_antisymm ha h0; simp [this]
    · simp
  · have hinter : Iic a ∩ Ioi 0 = Ioc 0 a := by ext x; simp [and_comm]
    have hl : ∫⁻ x in Ioc 0 a, ENNReal.ofReal (exponentialPDFReal r x) =
        ∫⁻ x in Iic a, exponentialPDF r x := by
      have heq : (fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) = exponentialPDF r := rfl
      rw [heq, lintegral_Iic_eq_lintegral_Iio_add_Icc _ ha.le,
        lintegral_exponentialPDF_of_nonpos le_rfl, zero_add, ← restrict_Ioc_eq_restrict_Icc]
    rw [hinter, hl, lintegral_exponentialPDF_eq_antiDeriv hr a]

/-- **Joint domain non-vacuity witness**: constructs a genuine probability space with constant
arrival rate `λ ≡ 2`, Poisson random arrival measures `A n` (`Measure.poissonLaw`), and i.i.d.
unit-rate exponential service times `V n i` (`expMeasure 1`), jointly satisfying all hypotheses of
`zeroBuffer_fluidLimit`, `zeroBuffer_fluidLimit_of_cap_empty`, `finiteBuffer_fluidLimit`, and
`finiteBuffer_fluidLimit_of_cap_empty` on `[0, 1]` with `c = 1`, `β = 1`, and `r₀ = 0`. -/
theorem lossSystem_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : ℕ → Ω → Measure ℝ) (V V0srv V0buf : ℕ → ℕ → Ω → ℝ) (N0 : ℕ → Ω → ℕ)
      (buf : ℕ → ℕ),
      (∀ n, TauCeti.Probability.IsPoissonRandomMeasure P (A n)
        (volume.withDensity fun _ ↦ ENNReal.ofReal ((n : ℝ) * 2))) ∧
      (∀ n i, Measurable (V n i)) ∧ (∀ n, iIndepFun (V n) P) ∧
      (∀ n i, HasLaw (V n i) (expMeasure 1) P) ∧
      (∀ n r, Measurable (V0srv n r)) ∧ (∀ n, iIndepFun (V0srv n) P) ∧
      (∀ n r, HasLaw (V0srv n r) (expMeasure 1) P) ∧
      (∀ n, IndepFun (N0 n) (fun ω r ↦ V0srv n r ω) P) ∧
      (∀ n r, Measurable (V0buf n r)) ∧ (∀ n, iIndepFun (V0buf n) P) ∧
      (∀ n r, HasLaw (V0buf n r) (expMeasure 1) P) ∧
      (∀ n, Measurable (N0 n)) ∧ (∀ n ω, N0 n ω ≤ n) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n ω : ℝ) / (n : ℝ)) atTop (𝓝 0)) ∧
      (∀ n, 0 < buf n) ∧ Tendsto (fun n : ℕ ↦ (buf n : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      (∀ n, IndepFun (A n) (fun ω i ↦ V n i ω) P) ∧
      (∀ n, IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P) ∧
      (∀ n, IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P) ∧
      (∀ n, IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
        (fun ω i ↦ V n i ω) P) ∧
      (∀ S ≥ 0, IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 S) volume) ∧
      HasDensityOnPos (expMeasure 1) (exponentialPDFReal 1) ∧
      (∃ ρ D w, ContinuousOn ρ (Icc 0 1) ∧ ContinuousOn D (Icc 0 1) ∧ Measurable w ∧
        (∀ t, w t ∈ Icc 0 1) ∧
        (∀ t ∈ Icc 0 1, ρ t =
          ∫ u in Ioc 0 t, w u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) ∧
        (∀ t ∈ Icc 0 1, D t =
          ∫ u in Ioc 0 t, w u * (cdf (expMeasure 1) (t - u) : ℝ) * 2) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferCount n (N0 n ω) (fun j ↦ V0srv n j ω) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 1)) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferCount n 0 (fun _ ↦ 0) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 1)) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (zeroBufferDeparted n 0 (fun _ ↦ 0) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) D atTop (Icc 0 1))) ∧
      (∃ ρ η D d w₁ w₂ w₃,
        IsFiniteBufferVolterraSol 1 1 1 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
          ρ η D d w₁ w₂ w₃ ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (fbSrvCount n (buf n) (N0 n ω) (fun r ↦ V0srv n r ω) (fun r ↦ V0buf n r ω)
            (A n ω) (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 1)) ∧
        (∀ᵐ ω ∂P, TendstoUniformlyOn
          (fun n t ↦ (fbSrvCount n (buf n) 0 (fun _ ↦ 0) (fun _ ↦ 0) (A n ω)
            (fun i ↦ V n i ω) t : ℝ) / (n : ℝ)) ρ atTop (Icc 0 1))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hG := hasDensityOnPos_expMeasure zero_lt_one
  let Λ (n : ℕ) : Measure ℝ := volume.withDensity fun _ : ℝ ↦ ENNReal.ofReal ((n : ℝ) * 2)
  let P_init : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).prod
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
  let P_row (n : ℕ) : Measure ((((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ)) :=
    (P_init.prod (Λ n).poissonLaw).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
  let Ω := ℕ → ((((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ))
  let P : Measure Ω := Measure.infinitePi P_row
  let buf (n : ℕ) : ℕ := max 1 n
  let N0 (_ : ℕ) (_ : Ω) : ℕ := 0
  let V0srv n r (ω : Ω) : ℝ := (ω n).1.1.1 r
  let V0buf n r (ω : Ω) : ℝ := (ω n).1.1.2 r
  let A n (ω : Ω) : Measure ℝ := (ω n).1.2
  let V n i (ω : Ω) : ℝ := (ω n).2 i
  have hmap {γ : Type} [MeasurableSpace γ]
      {φ : (((ℕ → ℝ) × (ℕ → ℝ)) × Measure ℝ) × (ℕ → ℝ) → γ} (hφ : Measurable φ) (n : ℕ) :
      P.map (fun ω ↦ φ (ω n)) = (P_row n).map φ := by
    rw [show (fun ω : Ω ↦ φ (ω n)) = φ ∘ fun ω ↦ ω n from rfl,
      ← Measure.map_map hφ (measurable_pi_apply n), Measure.infinitePi_map_eval]
  have hV0srv_m n r : Measurable (V0srv n r) :=
    (measurable_pi_apply r).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n))))
  have hV0buf_m n r : Measurable (V0buf n r) :=
    (measurable_pi_apply r).comp
      (measurable_snd.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply n))))
  have hA_m n : Measurable (A n) :=
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply n))
  have hV_m n i : Measurable (V n i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply n))
  have hA_prm (n : ℕ) : TauCeti.Probability.IsPoissonRandomMeasure P (A n) (Λ n) :=
    (TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (Λ n)).of_identDistrib (hA_m n)
      ⟨measurable_id.aemeasurable, (hA_m n).aemeasurable, by
        rw [Measure.map_id]; symm
        have h1 : P.map (fun ω ↦ (ω n).1.2) = (P_row n).map (Prod.snd ∘ Prod.fst) :=
          hmap (φ := Prod.snd ∘ Prod.fst) (by fun_prop) n
        change P.map (fun ω ↦ (ω n).1.2) = _
        rw [h1, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hV_p (n : ℕ) := infinitePi_coord_indep_law (P := P) (expMeasure 1) (hV_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).2) = (P_row n).map Prod.snd :=
      hmap (φ := Prod.snd) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).2) = _
    rw [h1, Measure.map_snd_prod, measure_univ, one_smul])
  have hV0srv_p (n : ℕ) := infinitePi_coord_indep_law (P := P) (expMeasure 1) (hV0srv_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).1.1.1) = (P_row n).map (Prod.fst ∘ Prod.fst ∘ Prod.fst) :=
      hmap (φ := Prod.fst ∘ Prod.fst ∘ Prod.fst) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).1.1.1) = _
    rw [h1, ← Measure.map_map measurable_fst (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod,
      measure_univ, one_smul])
  have hV0buf_p (n : ℕ) := infinitePi_coord_indep_law (P := P) (expMeasure 1) (hV0buf_m n) (by
    have h1 : P.map (fun ω ↦ (ω n).1.1.2) = (P_row n).map (Prod.snd ∘ Prod.fst ∘ Prod.fst) :=
      hmap (φ := Prod.snd ∘ Prod.fst ∘ Prod.fst) (by fun_prop) n
    change P.map (fun ω ↦ (ω n).1.1.2) = _
    rw [h1, ← Measure.map_map measurable_snd (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_snd_prod,
      measure_univ, one_smul])
  have hAV_indep (n : ℕ) : IndepFun (A n) (fun ω i ↦ V n i ω) P :=
    indepFun_comp_of_map (measurable_pi_apply n) (Measure.infinitePi_map_eval P_row n)
      (measurable_snd.comp measurable_fst) measurable_snd
      (indepFun_prod measurable_snd measurable_id)
  have hInit_V0buf (n : ℕ) :
      IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (fun ω r ↦ V0buf n r ω) P :=
    indepFun_comp_of_map ((measurable_fst.comp measurable_fst).comp (measurable_pi_apply n))
      (by
        have h1 : P.map (fun ω ↦ (ω n).1.1) = (P_row n).map (Prod.fst ∘ Prod.fst) :=
          hmap (φ := Prod.fst ∘ Prod.fst) (by fun_prop) n
        change P.map (fun ω ↦ (ω n).1.1) = _
        rw [h1, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul])
      (measurable_const.prodMk measurable_fst) measurable_snd
      (indepFun_prod (measurable_const.prodMk measurable_id) measurable_id)
  have hInitA_zb (n : ℕ) : IndepFun (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω)) (A n) P :=
    indepFun_comp_of_map (measurable_fst.comp (measurable_pi_apply n))
      (by
        have h1 : P.map (fun ω ↦ (ω n).1) = (P_row n).map Prod.fst :=
          hmap (φ := Prod.fst) (by fun_prop) n
        change P.map (fun ω ↦ (ω n).1) = _
        rw [h1, Measure.map_fst_prod, measure_univ, one_smul])
      ((measurable_const.prodMk measurable_fst).comp measurable_fst) measurable_snd
      (indepFun_prod (measurable_const.prodMk measurable_fst) measurable_id)
  have hInitA_V_zb (n : ℕ) :
      IndepFun (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω), A n ω)) (fun ω i ↦ V n i ω) P :=
    indepFun_comp_of_map (measurable_pi_apply n) (Measure.infinitePi_map_eval P_row n)
      (((measurable_const.prodMk measurable_fst).comp measurable_fst).prodMk measurable_snd
        |>.comp measurable_fst)
      measurable_snd (indepFun_prod
        ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
        measurable_id)
  have hInitA_fb (n : ℕ) : IndepFun
      (fun ω ↦ (N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω)) (A n) P :=
    indepFun_comp_of_map (measurable_fst.comp (measurable_pi_apply n))
      (by
        have h1 : P.map (fun ω ↦ (ω n).1) = (P_row n).map Prod.fst :=
          hmap (φ := Prod.fst) (by fun_prop) n
        change P.map (fun ω ↦ (ω n).1) = _
        rw [h1, Measure.map_fst_prod, measure_univ, one_smul])
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd) |>.comp measurable_fst)
      measurable_snd
      (indepFun_prod (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) measurable_id)
  have hInitA_V_fb (n : ℕ) : IndepFun
      (fun ω ↦ ((N0 n ω, fun r ↦ V0srv n r ω, fun r ↦ V0buf n r ω), A n ω))
      (fun ω i ↦ V n i ω) P :=
    indepFun_comp_of_map (measurable_pi_apply n) (Measure.infinitePi_map_eval P_row n)
      (((measurable_const.prodMk (measurable_fst.prodMk measurable_snd)).comp
        measurable_fst).prodMk measurable_snd |>.comp measurable_fst)
      measurable_snd (indepFun_prod
        ((measurable_const.prodMk
          ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))).prodMk
            measurable_snd)
        measurable_id)
  have hlam_int : ∀ S ≥ 0, IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 S) volume :=
    fun _ _ ↦ integrableOn_const (by simp)
  have hN0_lim : ∀ᵐ _ω ∂P, Tendsto (fun n : ℕ ↦ (N0 n _ω : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ae_of_all P fun _ ↦ by simp [N0]
  have hF0 : expMeasure 1 (Iic 0) = 0 := by
    rw [← ofReal_cdf (expMeasure 1) 0, cdf_expMeasure_eq zero_lt_one 0]; simp
  obtain ⟨ρz, wz, hρz_c, hwz_m, hwz_mem, hρz_eq, hρz_bd, hwz_env, _, hDz_eq, hDz_c,
      hzb_e_lim⟩ :=
    zeroBuffer_fluidLimit_of_cap_empty measurable_const (fun _ ↦ by norm_num) hlam_int hG
      hA_prm hV_m (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i) zero_lt_one div_self_tendsto_one
      hAV_indep zero_le_one
  obtain ⟨ρz₂, wz₂, _, hwz₂_m, _, hρz₂_eq, hρz₂_bd, hwz₂_env, _, hzb_f_lim⟩ :=
    zeroBuffer_fluidLimit measurable_const (fun _ ↦ by norm_num) hlam_int hG
      hA_prm hV_m (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i) (fun _ ↦ measurable_const)
      hN0_lim hV0srv_m (fun n ↦ (hV0srv_p n).1) (fun _ ↦ indepFun_const_left _ _)
      (fun n k ↦ (hV0srv_p n).2 k) hG
      (fun _ hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩) hInitA_zb
      hInitA_V_zb zero_le_one ⟨le_rfl, zero_le_one⟩ (fun _ _ ↦ Nat.zero_le _)
  have hρz_eq' : ∀ t ∈ Icc 0 1, ρz t = 0 * (1 - (cdf (expMeasure 1) t : ℝ)) +
      ∫ u in Ioc 0 t, wz u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 := fun t ht ↦ by
    simpa using hρz_eq t ht
  have hρz_uniq := (zeroBuffer_volterra_unique_of_cap zero_le_one measurable_const
    (fun _ ↦ by norm_num) (hlam_int 1 zero_le_one) hG 1 0 (expMeasure 1) hρz₂_bd
    hwz₂_m.aestronglyMeasurable hwz₂_env hρz₂_eq hρz_bd hwz_m.aestronglyMeasurable hwz_env
    hρz_eq').1
  obtain ⟨ρf, ηf, Df, df, w₁f, w₂f, w₃f, _, _, _, _, _, _, _, _, _, _, _, hsol_fb, _,
      hfb_f_lim⟩ :=
    finiteBuffer_fluidLimit measurable_const (fun _ ↦ by norm_num) hlam_int hG hA_prm hV_m
      (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i) zero_lt_one ⟨le_rfl, by norm_num⟩
      (fun _ ↦ Nat.zero_lt_one.trans_le (le_max_left 1 _)) max_one_div_tendsto_one
      (fun _ ↦ measurable_const) (fun _ _ ↦ Nat.zero_le _) hN0_lim hV0srv_m
      (fun n ↦ (hV0srv_p n).1) (fun _ ↦ indepFun_const_left _ _) (fun _ ↦ hF0)
      (fun n r ↦ (hV0srv_p n).2 r) hG
      (fun _ hε ↦ eventually_atTop.mpr ⟨0, fun _ _ _ ↦ by simpa using hε.le⟩) hV0buf_m
      (fun n ↦ (hV0buf_p n).1) (fun n r ↦ (hV0buf_p n).2 r) hInit_V0buf hInitA_fb hInitA_V_fb
      zero_le_one
  obtain ⟨ρfe, ηfe, Dfe, dfe, w₁fe, w₂fe, w₃fe, _, _, _, _, _, _, _, _, _, _, _, hsol_fbe, _,
      hfb_e_lim⟩ :=
    finiteBuffer_fluidLimit_of_cap_empty measurable_const (fun _ ↦ by norm_num) hlam_int hG
      hA_prm hV_m (fun n ↦ (hV_p n).1) (fun n i ↦ (hV_p n).2 i) zero_lt_one zero_lt_one
      (fun _ ↦ Nat.zero_lt_one.trans_le (le_max_left 1 _)) div_self_tendsto_one
      max_one_div_tendsto_one hAV_indep zero_le_one
  have hρf_uniq := (finiteBuffer_volterra_unique_of_cap zero_le_one (fun _ ↦ by norm_num)
    (hlam_int 1 zero_le_one) hG zero_lt_one hsol_fbe hsol_fb).1
  exact ⟨Ω, inferInstance, P, inferInstance, A, V, V0srv, V0buf, N0, buf, hA_prm, hV_m,
    fun n ↦ (hV_p n).1, fun n i ↦ (hV_p n).2 i, hV0srv_m, fun n ↦ (hV0srv_p n).1,
    fun n r ↦ (hV0srv_p n).2 r, fun _ ↦ indepFun_const_left _ _, hV0buf_m,
    fun n ↦ (hV0buf_p n).1, fun n r ↦ (hV0buf_p n).2 r, fun _ ↦ measurable_const,
    fun _ _ ↦ Nat.zero_le _, hN0_lim, fun _ ↦ Nat.zero_lt_one.trans_le (le_max_left 1 _),
    max_one_div_tendsto_one, hAV_indep, hInit_V0buf, hInitA_fb, hInitA_V_fb, hlam_int, hG,
    ⟨ρz, fun t ↦ ∫ v in Ioc 0 t, ∫ u in Ioc 0 v, wz u * exponentialPDFReal 1 (v - u) * 2, wz,
      hρz_c, hDz_c, hwz_m, hwz_mem, hρz_eq, hDz_eq,
      hzb_f_lim.mono fun ω hω ↦ hω.1.congr_right fun t ht ↦ hρz_uniq t ht,
      hzb_e_lim.mono fun ω hω ↦ hω.1, hzb_e_lim.mono fun ω hω ↦ hω.2.1⟩,
    ⟨ρf, ηf, Df, df, w₁f, w₂f, w₃f, hsol_fb, hfb_f_lim.mono fun ω hω ↦ hω.1,
      hfb_e_lim.mono fun ω hω ↦ hω.1.congr_right fun t ht ↦ (hρf_uniq t ht).1⟩⟩

end DomainWitness

section ClosedFormExamples

/-- Closed-form empty-start zero-buffer fluid trajectory `ρ_c(t) = min (2 (1 - exp (-t))) c`
for `λ ≡ 2` and `expMeasure 1` service times. -/
def zbExampleRho (c t : ℝ) : ℝ :=
  min (2 * (1 - Real.exp (-t))) c

/-- Closed-form empty-start zero-buffer canonical acceptance probability `w_c(t)` for `λ ≡ 2`
and `expMeasure 1` service times. -/
def zbExampleW (c t : ℝ) : ℝ :=
  if zbExampleRho c t < c then 1 else min (zbExampleRho c t / 2) 1

theorem zbExampleRho_def (c t : ℝ) :
    zbExampleRho c t = min (2 * (1 - Real.exp (-t))) c := by rfl

theorem zbExampleW_def (c t : ℝ) :
    zbExampleW c t = if zbExampleRho c t < c then 1 else min (zbExampleRho c t / 2) 1 := by rfl

/-- Closed-form empty-start finite-buffer buffer occupancy `η_{c,β}(t)` for `0 < c < 2*(1 - e⁻¹)`,
`λ ≡ 2`, and `expMeasure 1` service times. -/
def fbScaledEta (c β t : ℝ) : ℝ :=
  min (max ((2 - c) * (t - (-Real.log (1 - c / 2)))) 0) β

/-- Closed-form empty-start finite-buffer cumulative departures `D_c(t)` for `λ ≡ 2` and
`expMeasure 1` service times. -/
def fbScaledD (c t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, zbExampleRho c u

/-- Closed-form finite-buffer selector `z^1_c(t)` for `0 < c < 2*(1 - e⁻¹)`. -/
def fbScaledZ1 (c t : ℝ) : ℝ :=
  if t < -Real.log (1 - c / 2) then 1 else 0

/-- Closed-form finite-buffer selector `z^2_c(t)` for `0 < c < 2*(1 - e⁻¹)`. -/
def fbScaledZ2 (c t : ℝ) : ℝ :=
  if -Real.log (1 - c / 2) < t then 1 else 0

/-- Closed-form finite-buffer acceptance selector `z^3_{c,β}(t)` for `0 < c < 2*(1 - e⁻¹)`. -/
def fbScaledZ3 (c β t : ℝ) : ℝ :=
  if -Real.log (1 - c / 2) + β / (2 - c) ≤ t then min (c / 2) 1 else 1

theorem fbScaledEta_def (c β t : ℝ) :
    fbScaledEta c β t = min (max ((2 - c) * (t - (-Real.log (1 - c / 2)))) 0) β := by rfl

theorem fbScaledD_def (c t : ℝ) :
    fbScaledD c t = ∫ u in Ioc 0 t, zbExampleRho c u := by rfl

theorem fbScaledZ1_def (c t : ℝ) :
    fbScaledZ1 c t = if t < -Real.log (1 - c / 2) then 1 else 0 := by rfl

theorem fbScaledZ2_def (c t : ℝ) :
    fbScaledZ2 c t = if -Real.log (1 - c / 2) < t then 1 else 0 := by rfl

theorem fbScaledZ3_def (c β t : ℝ) :
    fbScaledZ3 c β t =
      if -Real.log (1 - c / 2) + β / (2 - c) ≤ t then min (c / 2) 1 else 1 := by rfl

/-- Closed-form empty-start finite-buffer server occupancy `ρ(t)` for `c = 1`, `λ ≡ 2`, and
`expMeasure 1` service times. -/
def fbExampleRho (t : ℝ) : ℝ :=
  zbExampleRho 1 t

/-- Closed-form empty-start finite-buffer queue occupancy `η_β(t) = min (max (t - log 2) 0) β`
for `c = 1`, `λ ≡ 2`, and `expMeasure 1` service times. -/
def fbExampleEta (β t : ℝ) : ℝ :=
  min (max (t - Real.log 2) 0) β

/-- Closed-form empty-start finite-buffer cumulative departures `D(t)` for `c = 1`, `λ ≡ 2`, and
`expMeasure 1` service times. -/
def fbExampleD (t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, fbExampleRho u

/-- Closed-form finite-buffer selector `z^1(t) = 1_{t < log 2}` for `c = 1`, `λ ≡ 2`, and
`expMeasure 1` service times. -/
def fbExampleZ1 (t : ℝ) : ℝ :=
  if t < Real.log 2 then 1 else 0

/-- Closed-form finite-buffer selector `z^2(t) = 1_{log 2 < t}` for `c = 1`, `λ ≡ 2`, and
`expMeasure 1` service times. -/
def fbExampleZ2 (t : ℝ) : ℝ :=
  if Real.log 2 < t then 1 else 0

/-- Closed-form finite-buffer acceptance selector `z^3_{1,β}(t)` for `c = 1`, `λ ≡ 2`, and
`expMeasure 1` service times. -/
def fbExampleZ3 (β t : ℝ) : ℝ :=
  if Real.log 2 + β ≤ t then 1 / 2 else 1

theorem fbExampleRho_def (t : ℝ) : fbExampleRho t = zbExampleRho 1 t := by rfl

theorem fbExampleEta_def (β t : ℝ) :
    fbExampleEta β t = min (max (t - Real.log 2) 0) β := by rfl

theorem fbExampleD_def (t : ℝ) : fbExampleD t = ∫ u in Ioc 0 t, fbExampleRho u := by rfl

theorem fbExampleZ1_def (t : ℝ) : fbExampleZ1 t = if t < Real.log 2 then 1 else 0 := by rfl

theorem fbExampleZ2_def (t : ℝ) : fbExampleZ2 t = if Real.log 2 < t then 1 else 0 := by rfl

theorem fbExampleZ3_def (β t : ℝ) :
    fbExampleZ3 β t = if Real.log 2 + β ≤ t then 1 / 2 else 1 := by rfl

private lemma exp_survival_one {x : ℝ} (hx : 0 ≤ x) :
    1 - (cdf (expMeasure 1) x : ℝ) = Real.exp (-x) := by
  rw [cdf_expMeasure_eq zero_lt_one x]; simp [hx]

private lemma exponentialPDFReal_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal 1 x = Real.exp (-x) := by
  have heq : ENNReal.ofReal (exponentialPDFReal 1 x) = ENNReal.ofReal (Real.exp (-x)) := by
    change exponentialPDF 1 x = ENNReal.ofReal (Real.exp (-x))
    simp [exponentialPDF_of_nonneg hx]
  exact (ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg zero_lt_one x)
    (Real.exp_pos _).le).mp heq

private lemma integral_Ioc_exp_sub {a b t : ℝ} (hab : a ≤ b) :
    (∫ u in Ioc a b, Real.exp (-(t - u))) = Real.exp (-(t - b)) - Real.exp (-(t - a)) := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ Real.exp (-(t - u)))
    (fun u _ ↦ ?_)
    (((continuous_const : Continuous fun _ : ℝ ↦ t).sub continuous_id).neg.rexp.intervalIntegrable
      a b)
  have h1 : HasDerivAt (fun x : ℝ ↦ -(t - x)) 1 u :=
    ((hasDerivAt_id u).sub_const t).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [id]; ring)
  exact (h1.exp).congr_deriv (by ring)

private lemma log_two_pos_lt_one : 0 < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨by linarith [Real.log_two_gt_d9], Real.log_two_lt_d9.trans (by norm_num)⟩

private lemma exp_one_bound_thirds :
    (1 : ℝ) / 3 < Real.exp (-1) ∧ 2 * (1 - Real.exp (-1)) < 4 / 3 ∧
      1 < 2 * (1 - Real.exp (-1)) := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h1 : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [hexp_inv, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr he1
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [hexp_inv, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he2
  exact ⟨h1, by linarith, by linarith⟩

private lemma zb_two_one_sub_exp_lt_iff {c u : ℝ} (hc2 : c < 2) :
    2 * (1 - Real.exp (-u)) < c ↔ u < -Real.log (1 - c / 2) := by
  have hpos : 0 < 1 - c / 2 := by linarith
  rw [show 2 * (1 - Real.exp (-u)) < c ↔ 1 - c / 2 < Real.exp (-u) by
    constructor <;> intro h <;> linarith]
  conv_lhs => rw [← Real.exp_log hpos]
  rw [Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

private lemma zb_two_one_sub_exp_le_iff {c u : ℝ} (hc2 : c < 2) :
    c ≤ 2 * (1 - Real.exp (-u)) ↔ -Real.log (1 - c / 2) ≤ u := by
  simpa only [not_lt] using (zb_two_one_sub_exp_lt_iff hc2).not

private lemma zbExampleRho_nonneg {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ zbExampleRho c t := by
  rw [zbExampleRho_def]
  refine le_min (mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)) hc.le
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma zbExampleW_bounds {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (if zbExampleRho c t < c then (1 : ℝ) else 0) ≤ zbExampleW c t ∧
      zbExampleW c t ∈ Icc 0 1 := by
  rw [zbExampleW_def]; split_ifs with hlt
  · exact ⟨le_rfl, zero_le_one, le_rfl⟩
  · have hnn := div_nonneg (zbExampleRho_nonneg hc ht) (by norm_num : (0 : ℝ) ≤ 2)
    exact ⟨le_min hnn zero_le_one, le_min hnn zero_le_one, min_le_right _ _⟩

private lemma zbExample_volterra_integral {c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc 0 1) :
    (∫ u in Ioc 0 t, zbExampleW c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) =
      zbExampleRho c t := by
  have hsub (u : ℝ) (hu : u ∈ Ioc 0 t) :
      zbExampleW c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 =
        zbExampleW c u * 2 * Real.exp (-(t - u)) := by
    rw [exp_survival_one (sub_nonneg.mpr hu.2)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hsub]
  rcases le_or_gt (2 * (1 - Real.exp (-t))) c with hle | hlt
  · have hae : (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) =ᵐ[volume.restrict (Ioo 0 t)]
        fun u ↦ 2 * Real.exp (-(t - u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hlt_u : 2 * (1 - Real.exp (-u)) < 2 * (1 - Real.exp (-t)) := by
        have : Real.exp (-t) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith [hu.2])
        linarith
      have hρ_lt : zbExampleRho c u < c := by
        rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (hlt_u.trans_le hle)
      simp [zbExampleW_def, hρ_lt]
    rw [← restrict_Ioo_eq_restrict_Ioc, integral_congr_ae hae, restrict_Ioo_eq_restrict_Ioc,
      integral_const_mul, integral_Ioc_exp_sub ht.1, sub_self, sub_zero, neg_zero, Real.exp_zero,
      zbExampleRho_def, min_eq_left hle]
  · have hc2 : c < 2 := by
      have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      linarith
    let t_c : ℝ := -Real.log (1 - c / 2)
    have h1mc : 0 < 1 - c / 2 := by linarith
    have h1mc_lt : 1 - c / 2 < 1 := by linarith
    have ht_c_pos : 0 < t_c := by
      dsimp only [t_c]; rw [neg_pos]; exact Real.log_neg h1mc h1mc_lt
    have ht_c_lt : t_c < t := not_le.mp fun hle ↦ by
      rcases eq_or_lt_of_le hle with rfl | hlt_t
      · have hzero : 2 * (1 - Real.exp (-t_c)) = c := by
          dsimp only [t_c]; rw [neg_neg, Real.exp_log h1mc]; ring
        linarith
      · exact hlt.not_gt ((zb_two_one_sub_exp_lt_iff hc2).mpr hlt_t)
    have h1_int : IntegrableOn (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) (Ioc 0 t_c)
        volume := by
      have heq : EqOn (fun u ↦ 2 * Real.exp (-(t - u)))
          (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) (Ioo 0 t_c) := fun u hu ↦ by
        have hρ : zbExampleRho c u < c := by
          rw [zbExampleRho_def, min_lt_iff]; exact Or.inl ((zb_two_one_sub_exp_lt_iff hc2).mpr hu.2)
        simp [zbExampleW_def, hρ]
      have hi : IntegrableOn (fun u ↦ 2 * Real.exp (-(t - u))) (Ioo 0 t_c) volume := by
        rw [IntegrableOn, restrict_Ioo_eq_restrict_Ioc]
        exact (continuous_const.mul
          ((continuous_const : Continuous fun _ : ℝ ↦ t).sub
            continuous_id).neg.rexp).integrableOn_Ioc (a := 0) (b := t_c)
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
      exact hi.congr_fun heq measurableSet_Ioo
    have h2_int : IntegrableOn (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) (Ioc t_c t)
        volume := by
      have heq : EqOn (fun u ↦ c * Real.exp (-(t - u)))
          (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) (Ioc t_c t) := fun u hu ↦ by
        have hge : c ≤ 2 * (1 - Real.exp (-u)) := (zb_two_one_sub_exp_le_iff hc2).mpr hu.1.le
        have hρ : zbExampleRho c u = c := by rw [zbExampleRho_def, min_eq_right hge]
        have hc_div : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
        simp [zbExampleW_def, hρ, hc_div]
      have hi : IntegrableOn (fun u ↦ c * Real.exp (-(t - u))) (Ioc t_c t) volume :=
        (continuous_const.mul (continuous_const.sub continuous_id).neg.rexp).integrableOn_Ioc
          (a := t_c) (b := t)
      exact hi.congr_fun heq measurableSet_Ioc
    have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1_int h2_int
    rw [Ioc_union_Ioc_eq_Ioc ht_c_pos.le ht_c_lt.le] at hun
    have hi1 : (∫ u in Ioc 0 t_c, zbExampleW c u * 2 * Real.exp (-(t - u))) =
        2 * (Real.exp (-(t - t_c)) - Real.exp (-t)) := by
      have hae : (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u))) =ᵐ[volume.restrict (Ioo 0 t_c)]
          fun u ↦ 2 * Real.exp (-(t - u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hρ : zbExampleRho c u < c := by
          rw [zbExampleRho_def, min_lt_iff]; exact Or.inl ((zb_two_one_sub_exp_lt_iff hc2).mpr hu.2)
        simp [zbExampleW_def, hρ]
      rw [← restrict_Ioo_eq_restrict_Ioc, integral_congr_ae hae, restrict_Ioo_eq_restrict_Ioc,
        integral_const_mul, integral_Ioc_exp_sub ht_c_pos.le, sub_zero]
    have hi2 : (∫ u in Ioc t_c t, zbExampleW c u * 2 * Real.exp (-(t - u))) =
        c * (1 - Real.exp (-(t - t_c))) := by
      have heq : EqOn (fun u ↦ zbExampleW c u * 2 * Real.exp (-(t - u)))
          (fun u ↦ c * Real.exp (-(t - u))) (Ioc t_c t) := fun u hu ↦ by
        have hge : c ≤ 2 * (1 - Real.exp (-u)) := (zb_two_one_sub_exp_le_iff hc2).mpr hu.1.le
        have hρ : zbExampleRho c u = c := by rw [zbExampleRho_def, min_eq_right hge]
        have hc_div : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
        simp [zbExampleW_def, hρ, hc_div]
      rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
        integral_Ioc_exp_sub ht_c_lt.le, sub_self, neg_zero, Real.exp_zero]
    have hexp_tc : Real.exp (-t_c) = 1 - c / 2 := by
      dsimp only [t_c]; rw [neg_neg, Real.exp_log h1mc]
    have hexp_split : Real.exp (-t) = Real.exp (-(t - t_c)) * (1 - c / 2) := by
      rw [← hexp_tc, ← Real.exp_add]; congr 1; ring
    rw [hun, hi1, hi2, hexp_split, zbExampleRho_def, min_eq_right hlt.le]; ring

/-- Closed-form verification for `zbExampleRho c` and `zbExampleW c` (`c > 0`): solves the
empty-start `c`-scaled zero-buffer Volterra equation on `[0, 1]` with `λ ≡ 2` and `expMeasure 1`
service, with canonical departure rate `d t = zbExampleRho c t`. -/
theorem zbExample_solves_volterra {c : ℝ} (hc : 0 < c) :
    (∀ t ∈ Icc 0 1, 0 ≤ zbExampleRho c t ∧ zbExampleRho c t ≤ c) ∧
      Measurable (zbExampleW c) ∧
      (∀ t ∈ Icc 0 1, (if zbExampleRho c t < c then (1 : ℝ) else 0) ≤ zbExampleW c t ∧
        zbExampleW c t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, zbExampleRho c t = ∫ u in Ioc 0 t,
        zbExampleW c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) ∧
      (∀ t ∈ Icc 0 1, (∫ u in Ioc 0 t,
        zbExampleW c u * 2 * exponentialPDFReal 1 (t - u)) = zbExampleRho c t) := by
  have hρ_m : Measurable (zbExampleRho c) := by
    rw [show zbExampleRho c = fun t ↦ min (2 * (1 - Real.exp (-t))) c from
      funext (zbExampleRho_def c)]
    exact ((continuous_const.mul (continuous_const.sub continuous_id.neg.rexp)).min
      continuous_const).measurable
  have hw_m : Measurable (zbExampleW c) := by
    rw [show zbExampleW c = fun t ↦ if zbExampleRho c t < c then 1 else
      min (zbExampleRho c t / 2) 1 from funext (zbExampleW_def c)]
    exact Measurable.ite (measurableSet_lt hρ_m measurable_const) measurable_const
      ((hρ_m.div_const 2).min measurable_const)
  refine ⟨fun t ht ↦
      ⟨zbExampleRho_nonneg hc ht.1, by rw [zbExampleRho_def]; exact min_le_right _ _⟩,
    hw_m, fun t ht ↦ zbExampleW_bounds hc ht.1, fun t ht ↦ (zbExample_volterra_integral hc ht).symm,
    fun t ht ↦ ?_⟩
  rw [← zbExample_volterra_integral hc ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
    rw [exp_survival_one (sub_nonneg.mpr hu.2),
      exponentialPDFReal_one_of_nonneg (sub_nonneg.mpr hu.2)]
    ring

/-- **Remark `\label{rk:wdiscontinuous}`**: for `c = 1`, constant arrival rate `λ ≡ 2`, and
`expMeasure 1` service times on `[0, 1]`, the canonical acceptance probability `w_1 = zbExampleW 1`
jumps from `1` on `[0, log 2)` to `1/2` on `[log 2, 1]` and is discontinuous at `log 2 ∈ (0, 1)`. -/
theorem zeroBuffer_canonical_discontinuous_continuous_lambda :
    Continuous (fun _ : ℝ ↦ (2 : ℝ)) ∧
      Real.log 2 ∈ Ioo 0 1 ∧
      (∀ t ∈ Ico 0 (Real.log 2), zbExampleW 1 t = 1) ∧
      (∀ t ∈ Icc (Real.log 2) 1, zbExampleW 1 t = 1 / 2) ∧
      ¬ ContinuousAt (zbExampleW 1) (Real.log 2) := by
  have hlog := log_two_pos_lt_one
  have hlt (t : ℝ) (ht : t < Real.log 2) : zbExampleW 1 t = 1 := by
    have hρ : zbExampleRho 1 t < 1 := by
      rw [zbExampleRho_def, min_lt_iff]
      refine Or.inl ((zb_two_one_sub_exp_lt_iff (c := 1) (by norm_num)).mpr ?_)
      have heq : -Real.log (1 - (1 : ℝ) / 2) = Real.log 2 := by
        rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
      rwa [heq]
    simp [zbExampleW_def, hρ]
  have hge (t : ℝ) (ht : Real.log 2 ≤ t) : zbExampleW 1 t = 1 / 2 := by
    have h2 : 1 ≤ 2 * (1 - Real.exp (-t)) := by
      refine (zb_two_one_sub_exp_le_iff (c := 1) (by norm_num)).mpr ?_
      rwa [show -Real.log (1 - (1 : ℝ) / 2) = Real.log 2 by
        rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]]
    have hρ : zbExampleRho 1 t = 1 := by rw [zbExampleRho_def, min_eq_right h2]
    simp [zbExampleW_def, hρ]; norm_num
  refine ⟨continuous_const, hlog, fun t ht ↦ hlt t ht.2, fun t ht ↦ hge t ht.1, fun hc ↦ ?_⟩
  have hlim : Tendsto (zbExampleW 1) (𝓝[<] (Real.log 2)) (𝓝 (zbExampleW 1 (Real.log 2))) :=
    hc.continuousWithinAt
  rw [hge (Real.log 2) le_rfl] at hlim
  have h1 : Tendsto (zbExampleW 1) (𝓝[<] (Real.log 2)) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hlog.1) fun t ht ↦ (hlt t ht.2).symm)
  have : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique h1 hlim
  norm_num at this

/-- Closed-form verification for `(zbExampleRho c, fbScaledEta c β, fbScaledD c, zbExampleRho c,
fbScaledZ1 c, fbScaledZ2 c, fbScaledZ3 c β)` (`0 < c < 2*(1 - e⁻¹)`, `β > 0`): solves
`IsFiniteBufferVolterraSol` on `[0, 1]` with `λ ≡ 2` and `expMeasure 1` service, and coincides
pointwise with canonical `fbCanonicalZ3`. -/
theorem fbScaled_solves_volterra {c β : ℝ} (hc : 0 < c)
    (hc_lt : c < 2 * (1 - Real.exp (-1))) (hβ : 0 < β) :
    IsFiniteBufferVolterraSol 1 c β 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
      (zbExampleRho c) (fbScaledEta c β) (fbScaledD c) (zbExampleRho c)
      (fbScaledZ1 c) (fbScaledZ2 c) (fbScaledZ3 c β) ∧
      ∀ t ∈ Icc 0 1,
        fbCanonicalZ3 c β (fun _ ↦ 2) (zbExampleRho c) (fbScaledEta c β) (zbExampleRho c) t =
          fbScaledZ3 c β t := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hG := hasDensityOnPos_expMeasure zero_lt_one
  have hc43 : c < 4 / 3 := hc_lt.trans exp_one_bound_thirds.2.1
  have hc2 : c < 2 := by linarith
  have h2mc : 0 < 2 - c := by linarith
  have hcdiv : min (c / 2) 1 = c / 2 := min_eq_left (by linarith)
  let t_c : ℝ := -Real.log (1 - c / 2)
  have h1mc : 0 < 1 - c / 2 := by linarith
  have ht_c_pos : 0 < t_c := by
    dsimp only [t_c]; rw [neg_pos]; exact Real.log_neg h1mc (by linarith)
  have hρ_lt_iff (u : ℝ) : zbExampleRho c u < c ↔ u < t_c := by
    rw [zbExampleRho_def, min_lt_iff, lt_self_iff_false, or_false, zb_two_one_sub_exp_lt_iff hc2]
  have hη_pos_iff (u : ℝ) : 0 < fbScaledEta c β u ↔ t_c < u := by
    rw [fbScaledEta_def]
    simp only [lt_min_iff, hβ, and_true, lt_max_iff, lt_self_iff_false, or_false,
      mul_pos_iff_of_pos_left h2mc, sub_pos, t_c]
  have hη_lt_iff (u : ℝ) : fbScaledEta c β u < β ↔ u < t_c + β / (2 - c) := by
    rw [fbScaledEta_def]
    simp only [min_lt_iff, lt_self_iff_false, or_false, max_lt_iff, hβ, and_true, t_c]
    rw [← lt_div_iff₀' h2mc, sub_lt_iff_lt_add']
  have hρ_c : Continuous (zbExampleRho c) := by
    rw [show zbExampleRho c = fun t ↦ min (2 * (1 - Real.exp (-t))) c from
      funext (zbExampleRho_def c)]
    exact (continuous_const.mul (continuous_const.sub continuous_id.neg.rexp)).min continuous_const
  have hd_int : IntegrableOn (zbExampleRho c) (Ioc 0 1) volume :=
    hρ_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz₁_m : Measurable (fbScaledZ1 c) := by
    rw [show fbScaledZ1 c = fun t ↦ if t < -Real.log (1 - c / 2) then 1 else 0 from
      funext (fbScaledZ1_def c)]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hz₂_m : Measurable (fbScaledZ2 c) := by
    rw [show fbScaledZ2 c = fun t ↦ if -Real.log (1 - c / 2) < t then 1 else 0 from
      funext (fbScaledZ2_def c)]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hz₃_m : Measurable (fbScaledZ3 c β) := by
    rw [show fbScaledZ3 c β = fun t ↦
      if -Real.log (1 - c / 2) + β / (2 - c) ≤ t then min (c / 2) 1 else 1 from
      funext (fbScaledZ3_def c β)]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const
  have hz_env (u : ℝ) :
      ((if zbExampleRho c u < c then (1 : ℝ) else 0) ≤ fbScaledZ1 c u ∧ fbScaledZ1 c u ≤ 1) ∧
        ((if 0 < fbScaledEta c β u then (1 : ℝ) else 0) ≤ fbScaledZ2 c u ∧
          fbScaledZ2 c u ≤ 1) ∧
        ((if fbScaledEta c β u < β then (1 : ℝ) else 0) ≤ fbScaledZ3 c β u ∧
          fbScaledZ3 c β u ≤ 1) := by
    simp only [hρ_lt_iff, hη_pos_iff, hη_lt_iff, fbScaledZ1_def, fbScaledZ2_def, fbScaledZ3_def,
      t_c, hcdiv]
    refine ⟨⟨le_rfl, by split_ifs <;> norm_num⟩, ⟨le_rfl, by split_ifs <;> norm_num⟩, ⟨?_, ?_⟩⟩
    · split_ifs with h1 h2 <;> norm_num <;> linarith
    · split_ifs <;> norm_num; linarith
  have hst (t : ℝ) (ht : t ∈ Icc 0 1) :
      0 ≤ zbExampleRho c t ∧ zbExampleRho c t ≤ c ∧ 0 ≤ fbScaledEta c β t ∧
        fbScaledEta c β t ≤ β ∧ fbScaledEta c β t * (c - zbExampleRho c t) = 0 := by
    refine ⟨zbExampleRho_nonneg hc ht.1, by rw [zbExampleRho_def]; exact min_le_right _ _,
      by rw [fbScaledEta_def]; exact le_min (le_max_right _ _) hβ.le,
      by rw [fbScaledEta_def]; exact min_le_right _ _, ?_⟩
    rcases le_or_gt t t_c with hle | hgt
    · have h0 : fbScaledEta c β t = 0 := by
        rw [fbScaledEta_def,
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos h2mc.le (sub_nonpos.mpr hle)),
          min_eq_left hβ.le]
      rw [h0, zero_mul]
    · have hc_eq : zbExampleRho c t = c := by
        rw [zbExampleRho_def, min_eq_right ((zb_two_one_sub_exp_le_iff hc2).mpr hgt.le)]
      rw [hc_eq, sub_self, mul_zero]
  have hq_ae : ∀ᵐ u ∂volume,
      fbScaledZ1 c u * 2 + fbScaledZ2 c u * zbExampleRho c u = zbExampleW c u * 2 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t_c := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hρ : zbExampleRho c u < c := (hρ_lt_iff u).mpr hlt
      simp [fbScaledZ1_def, fbScaledZ2_def, zbExampleW_def, hlt, hlt.not_gt, hρ, t_c]
    · have hρ : zbExampleRho c u = c := by
        rw [zbExampleRho_def, min_eq_right ((zb_two_one_sub_exp_le_iff hc2).mpr hgt.le)]
      simp [fbScaledZ1_def, fbScaledZ2_def, zbExampleW_def, hgt, hgt.not_gt, hρ, hcdiv, t_c]
  have hzb := zbExample_solves_volterra hc
  have hρ_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
      zbExampleRho c t = min 0 c * (1 - (cdf (expMeasure 1) t : ℝ)) +
        (∫ u in Ioc 0 t, fbScaledZ1 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) +
        ∫ u in Ioc 0 t,
          fbScaledZ2 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * zbExampleRho c u := by
    have h1 : IntegrableOn
        (fun u ↦ fbScaledZ1 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) (Ioc 0 t) volume :=
      ((continuousOn_const (c := (2 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
        ((hz₁_m.mul (measurable_const.sub ((monotone_cdf (expMeasure 1)).measurable.comp
          (measurable_const.sub measurable_id)))).mul measurable_const).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hz1 : |fbScaledZ1 c u| ≤ 1 := by
            simp only [fbScaledZ1_def]; split_ifs <;> norm_num
          have hcdf : |1 - (cdf (expMeasure 1) (t - u) : ℝ)| ≤ 1 := abs_le.mpr
            ⟨by linarith [cdf_le_one (expMeasure 1) (t - u)],
              by linarith [cdf_nonneg (expMeasure 1) (t - u)]⟩
          nlinarith [abs_nonneg (1 - (cdf (expMeasure 1) (t - u) : ℝ))])
    have h2 : IntegrableOn
        (fun u ↦ fbScaledZ2 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * zbExampleRho c u)
        (Ioc 0 t) volume :=
      (hd_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        ((hz₂_m.mul (measurable_const.sub ((monotone_cdf (expMeasure 1)).measurable.comp
          (measurable_const.sub measurable_id)))).mul hρ_c.measurable).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hρu : 0 ≤ zbExampleRho c u := zbExampleRho_nonneg hc hu.1.le
          have hz2 : |fbScaledZ2 c u| ≤ 1 := by
            simp only [fbScaledZ2_def]; split_ifs <;> norm_num
          have hcdf : |1 - (cdf (expMeasure 1) (t - u) : ℝ)| ≤ 1 := abs_le.mpr
            ⟨by linarith [cdf_le_one (expMeasure 1) (t - u)],
              by linarith [cdf_nonneg (expMeasure 1) (t - u)]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρu]
          calc |fbScaledZ2 c u| * |1 - (cdf (expMeasure 1) (t - u) : ℝ)| * zbExampleRho c u
              ≤ 1 * 1 * zbExampleRho c u :=
                mul_le_mul_of_nonneg_right (mul_le_mul hz2 hcdf (abs_nonneg _) zero_le_one) hρu
            _ = zbExampleRho c u := by ring)
    have hadd := integral_add h1 h2
    have hcomb : (∫ u in Ioc 0 t,
        fbScaledZ1 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 +
          fbScaledZ2 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * zbExampleRho c u) =
        ∫ u in Ioc 0 t, zbExampleW c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hq_ae] with u hu
      calc fbScaledZ1 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 +
            fbScaledZ2 c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * zbExampleRho c u
          = (fbScaledZ1 c u * 2 + fbScaledZ2 c u * zbExampleRho c u) *
              (1 - (cdf (expMeasure 1) (t - u) : ℝ)) := by ring
        _ = (zbExampleW c u * 2) * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) := by rw [hu]
        _ = zbExampleW c u * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2 := by ring
    simp only [min_eq_left hc.le, zero_mul, zero_add]
    rw [← hadd, hcomb, ← hzb.2.2.2.1 t ht]
  have hη_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
      fbScaledEta c β t = max (0 - c) 0 +
        (∫ u in Ioc 0 t, (fbScaledZ3 c β u - fbScaledZ1 c u) * 2) -
        ∫ u in Ioc 0 t, fbScaledZ2 c u * zbExampleRho c u := by
    let b := t_c + β / (2 - c)
    have hbc : (2 - c) * (b - t_c) = β := by
      dsimp only [b]; rw [add_sub_cancel_left, mul_div_cancel₀ _ h2mc.ne']
    have h31 : IntegrableOn (fun u ↦ (fbScaledZ3 c β u - fbScaledZ1 c u) * 2) (Ioc 0 t) volume :=
      ((continuousOn_const (c := (2 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
        ((hz₃_m.sub hz₁_m).mul measurable_const).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have : |fbScaledZ3 c β u - fbScaledZ1 c u| ≤ 1 := by
            simp only [fbScaledZ3_def, fbScaledZ1_def, hcdiv]
            split_ifs <;> norm_num <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith)
    have h2 : IntegrableOn (fun u ↦ fbScaledZ2 c u * zbExampleRho c u) (Ioc 0 t) volume :=
      (hd_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        (hz₂_m.mul hρ_c.measurable).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zbExampleRho_nonneg hc hu.1.le)]
          have hz2 : |fbScaledZ2 c u| ≤ 1 := by simp only [fbScaledZ2_def]; split_ifs <;> norm_num
          exact mul_le_of_le_one_left (zbExampleRho_nonneg hc hu.1.le) hz2)
    have hae : (fun u ↦ (fbScaledZ3 c β u - fbScaledZ1 c u) * 2 - fbScaledZ2 c u * zbExampleRho c u)
        =ᵐ[volume.restrict (Ioc 0 t)] (Ioc t_c b).indicator (fun _ ↦ (2 - c : ℝ)) := by
      have hne1 : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), u ≠ t_c :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have hne2 : ∀ᵐ u ∂(volume.restrict (Ioc 0 t)), u ≠ b :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hne1, hne2] with u hu1 hu2
      rcases lt_or_gt_of_ne hu1 with hlt | hgt
      · have hnot : u ∉ Ioc t_c b := fun hm ↦ hlt.not_gt hm.1
        have hltb : ¬ b ≤ u := by dsimp only [b]; linarith [div_pos hβ h2mc]
        simp [fbScaledZ3_def, fbScaledZ1_def, fbScaledZ2_def, hlt, hlt.not_gt, hltb, hnot, t_c, b]
      · have hρu : zbExampleRho c u = c := by
          rw [zbExampleRho_def, min_eq_right ((zb_two_one_sub_exp_le_iff hc2).mpr hgt.le)]
        rcases lt_or_gt_of_ne hu2 with hltb | hgtb
        · have hmem : u ∈ Ioc t_c b := ⟨hgt, hltb.le⟩
          simp [fbScaledZ3_def, fbScaledZ1_def, fbScaledZ2_def, hgt, hgt.not_gt, hltb.not_ge,
            hρu, hmem, t_c, b]
        · have hnot : u ∉ Ioc t_c b := fun hm ↦ hgtb.not_ge hm.2
          simp [fbScaledZ3_def, fbScaledZ1_def, fbScaledZ2_def, hgt, hgt.not_gt, hgtb.le,
            hρu, hnot, hcdiv, t_c, b]
    have hinter : Ioc t_c b ∩ Ioc 0 t = Ioc t_c (min b t) := by
      rw [Ioc_inter_Ioc, max_eq_left ht_c_pos.le]
    have hint_eq : (∫ u in Ioc 0 t, (Ioc t_c b).indicator (fun _ ↦ (2 - c : ℝ)) u) =
        (2 - c) * max (min b t - t_c) 0 := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc,
        ENNReal.toReal_ofReal', mul_comm]
    rw [max_eq_right (sub_nonpos.mpr hc.le), zero_add, ← integral_sub h31 h2,
      integral_congr_ae hae, hint_eq]
    rcases le_or_gt t t_c with hle | hgt
    · have hmin : min b t = t := min_eq_right (hle.trans (by dsimp [b]; linarith [div_pos hβ h2mc]))
      rw [hmin, max_eq_right (sub_nonpos.mpr hle), mul_zero, fbScaledEta_def,
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos h2mc.le (sub_nonpos.mpr hle)),
        min_eq_left hβ.le]
    · rcases le_or_gt t b with htb | hbt
      · have hleβ : (2 - c) * (t - t_c) ≤ β := by
          calc (2 - c) * (t - t_c) ≤ (2 - c) * (b - t_c) := by gcongr
            _ = β := hbc
        rw [min_eq_right htb, max_eq_left (sub_nonneg.mpr hgt.le), fbScaledEta_def,
          max_eq_left (mul_nonneg h2mc.le (sub_nonneg.mpr hgt.le)), min_eq_left hleβ]
      · have hβle : β ≤ (2 - c) * (t - t_c) := by
          calc β = (2 - c) * (b - t_c) := hbc.symm
            _ ≤ (2 - c) * (t - t_c) := by gcongr
        rw [min_eq_left hbt.le,
          max_eq_left (by dsimp [b]; linarith [div_pos hβ h2mc]), hbc, fbScaledEta_def,
          max_eq_left (mul_nonneg h2mc.le (sub_nonneg.mpr (by linarith [hbt, div_pos hβ h2mc]))),
          min_eq_right hβle]
  have hD_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
      fbScaledD c t = min 0 c * (cdf (expMeasure 1) t : ℝ) +
        (∫ u in Ioc 0 t, fbScaledZ1 c u * (cdf (expMeasure 1) (t - u) : ℝ) * 2) +
        ∫ u in Ioc 0 t, fbScaledZ2 c u * (cdf (expMeasure 1) (t - u) : ℝ) * zbExampleRho c u := by
    have hk_int : IntegrableOn (fun u ↦ zbExampleW c u * 2) (Ioc 0 1) volume :=
      ((continuousOn_const (c := (2 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
        (hzb.2.1.mul measurable_const).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hw := hzb.2.2.1 u ⟨hu.1.le, hu.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.2.1, abs_of_nonneg (by norm_num)]
          nlinarith [hw.2.2])
    have hstep1 : fbScaledD c t =
        ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, (zbExampleW c u * 2) * exponentialPDFReal 1 (s - u) := by
      rw [fbScaledD_def]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      exact (hzb.2.2.2.2 s ⟨hs.1.le, hs.2.trans ht.2⟩).symm
    have hstep2 := (integral_Ioc_mul_kernelIntegral_eq hk_int (hG.integrableOn_Ioc 1) ht).symm
    have hstep3 : (∫ u in Ioc 0 t, (zbExampleW c u * 2) * ∫ x in Ioc 0 (t - u),
        exponentialPDFReal 1 x) = ∫ u in Ioc 0 t,
          (fbScaledZ1 c u * 2 + fbScaledZ2 c u * zbExampleRho c u) *
            (cdf (expMeasure 1) (t - u) : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hq_ae] with u hu hqu
      rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2), ← hqu]
    have hcdf_m : Measurable (fun u ↦ (cdf (expMeasure 1) (t - u) : ℝ)) :=
      (monotone_cdf (expMeasure 1)).measurable.comp (measurable_const.sub measurable_id)
    have hi1 : IntegrableOn
        (fun u ↦ fbScaledZ1 c u * (cdf (expMeasure 1) (t - u) : ℝ) * 2) (Ioc 0 t) volume :=
      ((continuousOn_const (c := (2 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
        ((hz₁_m.mul hcdf_m).mul measurable_const).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          have hz1 : |fbScaledZ1 c u| ≤ 1 := by simp only [fbScaledZ1_def]; split_ifs <;> norm_num
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (cdf_nonneg (expMeasure 1) _)]
          nlinarith [cdf_le_one (expMeasure 1) (t - u), cdf_nonneg (expMeasure 1) (t - u)])
    have hi2 : IntegrableOn
        (fun u ↦ fbScaledZ2 c u * (cdf (expMeasure 1) (t - u) : ℝ) * zbExampleRho c u)
        (Ioc 0 t) volume :=
      (hd_int.mono_set (Ioc_subset_Ioc_right ht.2)).mono'
        ((hz₂_m.mul hcdf_m).mul hρ_c.measurable).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hz2 : |fbScaledZ2 c u| ≤ 1 := by simp only [fbScaledZ2_def]; split_ifs <;> norm_num
          have hρu : 0 ≤ zbExampleRho c u := zbExampleRho_nonneg hc hu.1.le
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρu,
            abs_of_nonneg (cdf_nonneg (expMeasure 1) _)]
          calc |fbScaledZ2 c u| * (cdf (expMeasure 1) (t - u) : ℝ) * zbExampleRho c u
              ≤ 1 * 1 * zbExampleRho c u := mul_le_mul_of_nonneg_right
                (mul_le_mul hz2 (cdf_le_one (expMeasure 1) (t - u))
                  (cdf_nonneg (expMeasure 1) _) zero_le_one) hρu
            _ = zbExampleRho c u := by ring)
    rw [hstep1, hstep2, hstep3, min_eq_left hc.le, zero_mul, zero_add, ← integral_add hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  refine ⟨(isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hd_int,
    (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ zbExampleRho_nonneg hc hu.1,
    fun _ _ ↦ rfl, hz₁_m.aestronglyMeasurable, hz₂_m.aestronglyMeasurable,
    hz₃_m.aestronglyMeasurable, ae_of_all _ hz_env, hst, hρ_eq, hη_eq, hD_eq⟩, fun t _ ↦ ?_⟩
  rw [fbCanonicalZ3_def, fbScaledZ3_def]
  by_cases hb : t_c + β / (2 - c) ≤ t
  · have hlt : t_c < t := lt_of_lt_of_le (lt_add_of_pos_right _ (div_pos hβ h2mc)) hb
    have hρt : zbExampleRho c t = c := by
      rw [zbExampleRho_def, min_eq_right ((zb_two_one_sub_exp_le_iff hc2).mpr hlt.le)]
    have hηt : fbScaledEta c β t = β := by
      have hle : β ≤ (2 - c) * (t - t_c) := by
        calc β = (2 - c) * (β / (2 - c)) := by rw [mul_div_cancel₀ _ h2mc.ne']
          _ ≤ (2 - c) * (t - t_c) := by gcongr; linarith
      rw [fbScaledEta_def, max_eq_left (hβ.le.trans hle), min_eq_right hle]
    have hcond : zbExampleRho c t = c ∧ fbScaledEta c β t = β := ⟨hρt, hηt⟩
    simp [hcond, hb, t_c, hcdiv]
  · have hηlt : fbScaledEta c β t < β := (hη_lt_iff t).mpr (not_le.mp hb)
    simp [hηlt.ne, hb, t_c]

/-- Closed-form verification when `2 * (1 - e⁻¹) ≤ c` and `β > 0`: `zbExampleRho c` with `η ≡ 0`,
`z¹ ≡ 1`, `z² ≡ 0`, `z³ ≡ 1` solves `IsFiniteBufferVolterraSol` on `[0, 1]` with `λ ≡ 2` and
`expMeasure 1` service, and `fbCanonicalZ3 ≡ 1` on `[0, 1]`. -/
theorem fbScaled_solves_volterra_ge {c β : ℝ}
    (hc_ge : 2 * (1 - Real.exp (-1)) ≤ c) (hβ : 0 < β) :
    IsFiniteBufferVolterraSol 1 c β 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
      (zbExampleRho c) (fun _ ↦ 0) (fbScaledD c) (zbExampleRho c)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      ∀ t ∈ Icc 0 1,
        fbCanonicalZ3 c β (fun _ ↦ 2) (zbExampleRho c) (fun _ ↦ 0) (zbExampleRho c) t = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hG := hasDensityOnPos_expMeasure zero_lt_one
  have hc : 0 < c := lt_of_lt_of_le (by linarith [exp_one_bound_thirds.2.2]) hc_ge
  have hzb := zbExample_solves_volterra hc
  have hρ_c : Continuous (zbExampleRho c) := by
    rw [show zbExampleRho c = fun t ↦ min (2 * (1 - Real.exp (-t))) c from
      funext (zbExampleRho_def c)]
    exact (continuous_const.mul (continuous_const.sub continuous_id.neg.rexp)).min continuous_const
  have hd_int : IntegrableOn (zbExampleRho c) (Ioc 0 1) volume :=
    hρ_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw_ae : ∀ᵐ u ∂volume, u ∈ Icc 0 1 → zbExampleW c u = 1 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu huI
    have hlt1 : u < 1 := lt_of_le_of_ne huI.2 hu
    have hexp : Real.exp (-1) < Real.exp (-u) := Real.exp_lt_exp.mpr (by linarith)
    have hρlt : zbExampleRho c u < c := by
      rw [zbExampleRho_def, min_lt_iff]; exact Or.inl (by linarith)
    simp [zbExampleW_def, hρlt]
  have hρ_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
      zbExampleRho c t = min 0 c * (1 - (cdf (expMeasure 1) t : ℝ)) +
        (∫ u in Ioc 0 t, (1 : ℝ) * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * 2) +
        ∫ u in Ioc 0 t, (0 : ℝ) * (1 - (cdf (expMeasure 1) (t - u) : ℝ)) * zbExampleRho c u := by
    simp only [min_eq_left hc.le, zero_mul, zero_add, integral_zero, add_zero, one_mul]
    rw [hzb.2.2.2.1 t ht]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hw_ae] with u hu huI
    rw [hu ⟨huI.1.le, huI.2.trans ht.2⟩, one_mul]
  have hD_eq (t : ℝ) (ht : t ∈ Icc 0 1) :
      fbScaledD c t = min 0 c * (cdf (expMeasure 1) t : ℝ) +
        (∫ u in Ioc 0 t, (1 : ℝ) * (cdf (expMeasure 1) (t - u) : ℝ) * 2) +
        ∫ u in Ioc 0 t, (0 : ℝ) * (cdf (expMeasure 1) (t - u) : ℝ) * zbExampleRho c u := by
    simp only [min_eq_left hc.le, zero_mul, zero_add, integral_zero, add_zero, one_mul]
    have hk_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Ioc 0 1) volume :=
      (continuousOn_const (c := (2 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hstep1 : fbScaledD c t =
        ∫ s in Ioc 0 t, ∫ u in Ioc 0 s, (2 : ℝ) * exponentialPDFReal 1 (s - u) := by
      rw [fbScaledD_def]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsI : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [← hzb.2.2.2.2 s hsI]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hw_ae] with u hu huI
      rw [hu ⟨huI.1.le, huI.2.trans hsI.2⟩, one_mul]
    rw [hstep1, ← integral_Ioc_mul_kernelIntegral_eq hk_int (hG.integrableOn_Ioc 1) ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      rw [hG.cdf_eq_integral (sub_nonneg.mpr hu.2)]; ring
  refine ⟨(isFiniteBufferVolterraSol_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hd_int,
    (ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ zbExampleRho_nonneg hc hu.1,
    fun _ _ ↦ rfl, measurable_const.aestronglyMeasurable, measurable_const.aestronglyMeasurable,
    measurable_const.aestronglyMeasurable, ae_of_all _ fun _ ↦ ⟨⟨by split_ifs <;> norm_num, le_rfl⟩,
      ⟨by simp, zero_le_one⟩, ⟨by simp [hβ], le_rfl⟩⟩,
    fun t ht ↦ ⟨zbExampleRho_nonneg hc ht.1, by rw [zbExampleRho_def]; exact min_le_right _ _,
      le_rfl, hβ.le, zero_mul _⟩,
    hρ_eq, fun _ _ ↦ by simp [hc.le], hD_eq⟩, fun t _ ↦ ?_⟩
  simp [fbCanonicalZ3_def, hβ.ne]

/-- Closed-form verification for `(fbExampleRho, fbExampleEta β, fbExampleD, fbExampleRho,
fbExampleZ1, fbExampleZ2, fbExampleZ3 β)` (`β > 0`): solves the `(1, β)`-scaled empty-start
finite-buffer Volterra system on `[0, 1]` with `λ ≡ 2` and `expMeasure 1` service, and coincides
pointwise with canonical `fbCanonicalZ3`. -/
theorem fbExample_solves_volterra {β : ℝ} (hβ : 0 < β) :
    IsFiniteBufferVolterraSol 1 1 β 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
      fbExampleRho (fbExampleEta β) fbExampleD fbExampleRho fbExampleZ1 fbExampleZ2
      (fbExampleZ3 β) ∧
      ∀ t ∈ Icc 0 1,
        fbCanonicalZ3 1 β (fun _ ↦ 2) fbExampleRho (fbExampleEta β) fbExampleRho t =
          fbExampleZ3 β t := by
  have ht₁ : -Real.log (1 - (1 : ℝ) / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  have hρ_eq : fbExampleRho = zbExampleRho 1 := rfl
  have hη_eq : fbExampleEta β = fbScaledEta 1 β := by
    ext t; simp only [fbExampleEta_def, fbScaledEta_def, ht₁]; ring_nf
  have hD_eq : fbExampleD = fbScaledD 1 := rfl
  have hz₁_eq : fbExampleZ1 = fbScaledZ1 1 := by
    ext t; simp only [fbExampleZ1_def, fbScaledZ1_def, ht₁]
  have hz₂_eq : fbExampleZ2 = fbScaledZ2 1 := by
    ext t; simp only [fbExampleZ2_def, fbScaledZ2_def, ht₁]
  have hz₃_eq : fbExampleZ3 β = fbScaledZ3 1 β := by
    ext t; simp only [fbExampleZ3_def, fbScaledZ3_def, ht₁]; norm_num
  rw [hρ_eq, hη_eq, hD_eq, hz₁_eq, hz₂_eq, hz₃_eq]
  exact fbScaled_solves_volterra zero_lt_one exp_one_bound_thirds.2.2 hβ

/-- **Remark `\label{rk:w3discontinuous}`**: for `c = 1`, `β = 1/5`, constant arrival rate
`λ ≡ 2`, and `expMeasure 1` service times on `[0, 1]`, the canonical acceptance probability `w^3`
equals `fbExampleZ3 (1/5)`, jumps from `1` on `[0, log 2 + 1/5)` to `1/2` on `[log 2 + 1/5, 1]`,
and is discontinuous at `log 2 + 1/5 ∈ (0, 1)`. -/
theorem finiteBuffer_canonical_discontinuous_continuous_lambda :
    Continuous (fun _ : ℝ ↦ (2 : ℝ)) ∧
      Real.log 2 + 1 / 5 ∈ Ioo 0 1 ∧
      IsFiniteBufferVolterraSol 1 1 (1 / 5) 0 (fun _ ↦ 2) (expMeasure 1) (expMeasure 1)
        fbExampleRho (fbExampleEta (1 / 5)) fbExampleD fbExampleRho fbExampleZ1 fbExampleZ2
        (fbExampleZ3 (1 / 5)) ∧
      (∀ t ∈ Icc 0 1,
        fbCanonicalZ3 1 (1 / 5) (fun _ ↦ 2) fbExampleRho (fbExampleEta (1 / 5))
          fbExampleRho t = fbExampleZ3 (1 / 5) t) ∧
      (∀ t ∈ Ico 0 (Real.log 2 + 1 / 5), fbExampleZ3 (1 / 5) t = 1) ∧
      (∀ t ∈ Icc (Real.log 2 + 1 / 5) 1, fbExampleZ3 (1 / 5) t = 1 / 2) ∧
      ¬ ContinuousAt (fbExampleZ3 (1 / 5)) (Real.log 2 + 1 / 5) := by
  have hlog := log_two_pos_lt_one
  have hmem : Real.log 2 + 1 / 5 ∈ Ioo 0 1 :=
    ⟨by linarith, by linarith [Real.log_two_lt_d9]⟩
  have hsol := fbExample_solves_volterra (β := 1 / 5) (by norm_num)
  have hlt (t : ℝ) (ht : t < Real.log 2 + 1 / 5) : fbExampleZ3 (1 / 5) t = 1 := by
    rw [fbExampleZ3_def]
    split_ifs with h
    · exfalso; linarith
    · rfl
  have hge (t : ℝ) (ht : Real.log 2 + 1 / 5 ≤ t) : fbExampleZ3 (1 / 5) t = 1 / 2 := by
    rw [fbExampleZ3_def]
    split_ifs
    rfl
  refine ⟨continuous_const, hmem, hsol.1, hsol.2, fun t ht ↦ hlt t ht.2, fun t ht ↦ hge t ht.1,
    fun hc ↦ ?_⟩
  have hlim : Tendsto (fbExampleZ3 (1 / 5)) (𝓝[<] (Real.log 2 + 1 / 5))
      (𝓝 (fbExampleZ3 (1 / 5) (Real.log 2 + 1 / 5))) := hc.continuousWithinAt
  rw [hge (Real.log 2 + 1 / 5) le_rfl] at hlim
  have h1 : Tendsto (fbExampleZ3 (1 / 5)) (𝓝[<] (Real.log 2 + 1 / 5)) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hmem.1) fun t ht ↦ (hlt t ht.2).symm)
  have : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique h1 hlim
  norm_num at this

end ClosedFormExamples

end Papers.arxiv_2511_07650
