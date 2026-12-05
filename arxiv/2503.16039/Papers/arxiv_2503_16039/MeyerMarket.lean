module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Papers.arxiv_2503_16039.Defs

import all Papers.arxiv_2503_16039.Defs
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Independence.Limit
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Meyer Measurability, Signal Disintegration, Admissible Strategies, and Driver Models

Sections 2.1–2.2 of arXiv:2503.16039v4: Meyer `σ`-field factorization
(`\eqref{eq:strategy_form}`, `main.tex` L160–165; BK22 Cor. 2.2), canonical signal
disintegration (`signalKernel_disintegration`), Poisson time-simplicity, uniform jump bounds
(Lemma 2.4, `main.tex` L282–293), admissible wealth positivity
(Proposition 2.1, `main.tex` L208–214), and joint driver
witnesses (`exists_hasMultiAgentDrivers`, `exists_hasMeanFieldDrivers`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 1. Meyer `σ`-Field Factorization -/
section MeyerSigmaField
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- The Meyer `σ`-field `𝒫(ℱ) ⊔ σ(Z)` equals the pullback of `𝒫(ℱ) ⊗ ℬ(ℝ)` along the graph map. -/
theorem meyerSigmaField_eq_comap_prodMk (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ) :
    meyerSigmaField ℱ Z =
      (ℱ.predictable.prod (inferInstance : MeasurableSpace ℝ)).comap fun p ↦ (p, Z p.1 p.2) := by
  conv_lhs => rw [meyerSigmaField_def, ← MeasurableSpace.comap_id (m := ℱ.predictable)]
  exact (@MeasurableSpace.comap_prodMk (ℝ≥0 × Ω) (ℝ≥0 × Ω) ℝ ℱ.predictable inferInstance id
    (Function.uncurry Z)).symm
/-- Composing a `𝒫(ℱ) ⊗ ℬ(ℝ)`-measurable field with `(p, Z p.1 p.2)` is Meyer-measurable. -/
theorem measurable_comp_meyerSigmaField {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hφ : Measurable[ℱ.predictable.prod inferInstance] φ_hat) :
    Measurable[meyerSigmaField ℱ Z] (fun p : ℝ≥0 × Ω ↦ φ_hat (p, Z p.1 p.2)) := by
  rw [measurable_iff_comap_le, meyerSigmaField_eq_comap_prodMk]
  exact MeasurableSpace.comap_le_comap_of_eq_comp φ_hat hφ rfl
/-- Every `meyerSigmaField ℱ Z`-measurable real process factors through a `𝒫(ℱ) ⊗ ℬ(ℝ)` field. -/
theorem exists_predictable_prod_of_measurable_meyerSigmaField {ℱ : Filtration ℝ≥0 mΩ}
    {Z : ℝ≥0 → Ω → ℝ} {φ_tilde : ℝ≥0 × Ω → ℝ} (hφ : Measurable[meyerSigmaField ℱ Z] φ_tilde) :
    ∃ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ, Measurable[ℱ.predictable.prod inferInstance] φ_hat ∧
      ∀ t ω, φ_tilde (t, ω) = φ_hat ((t, ω), Z t ω) := by
  obtain ⟨φ_hat, hmeas, heq⟩ := (@MeasurableSpace.comap_le_comap_iff_exists_measurable_comp
    (ℝ≥0 × Ω) ((ℝ≥0 × Ω) × ℝ) ℝ (ℱ.predictable.prod inferInstance) inferInstance _ _
    (fun p ↦ (p, Z p.1 p.2)) φ_tilde).mp
    (meyerSigmaField_eq_comap_prodMk ℱ Z ▸ measurable_iff_comap_le.mp hφ)
  exact ⟨φ_hat, hmeas, fun t ω ↦ congrFun heq (t, ω)⟩
/-- Doob–Dynkin characterization of Meyer-measurable processes (`\eqref{eq:strategy_form}`,
`main.tex` L160–165). -/
theorem measurable_meyerSigmaField_iff (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ)
    (φ_tilde : ℝ≥0 × Ω → ℝ) : Measurable[meyerSigmaField ℱ Z] φ_tilde ↔
      ∃ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ, Measurable[ℱ.predictable.prod inferInstance] φ_hat ∧
        ∀ t ω, φ_tilde (t, ω) = φ_hat ((t, ω), Z t ω) :=
  ⟨exists_predictable_prod_of_measurable_meyerSigmaField, fun ⟨φ_hat, hmeas, heq⟩ ↦
    (funext fun ⟨t, ω⟩ ↦ heq t ω : φ_tilde = fun p ↦ φ_hat (p, Z p.1 p.2)) ▸
      measurable_comp_meyerSigmaField hmeas⟩
end MeyerSigmaField

/-! ### 2. Canonical Signal Kernel Disintegration -/
section SignalDisintegration
private instance instIsFiniteKernelParamSignalJointKernel {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] (ν : Measure E) [IsFiniteMeasure ν] (ζ : T → E → ℝ)
    (hζ : Measurable (Function.uncurry ζ)) : IsFiniteKernel (paramSignalJointKernel ν ζ hζ) :=
  isFiniteKernel_paramSignalJointKernel ν ζ hζ
private lemma isProbabilityMeasure_inv_smul_restrict {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] {S : Set E} (hpos : 0 < ν S) :
    IsProbabilityMeasure ((ν S)⁻¹ • ν.restrict S) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ν S)]⟩
/-- `signalMeasure ν ζ` is finite whenever `ν` is a finite measure. -/
scoped instance instIsFiniteMeasureSignalMeasure {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] (ζ : E → ℝ) : IsFiniteMeasure (signalMeasure ν ζ) := by
  rw [signalMeasure_def]; infer_instance

section Param
variable {T E : Type*} [MeasurableSpace T] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  (ν : Measure E) [IsFiniteMeasure ν] (η ζ : T → E → ℝ)
  (hη : Measurable (Function.uncurry η)) (hζ : Measurable (Function.uncurry ζ))
private lemma paramSignalKernel_apply (p : T × ℝ) : paramSignalKernel ν η ζ hη hζ p =
    if p.2 ≠ 0 ∧ 0 < ν {e | ζ p.1 e = p.2} then
      (ν {e | ζ p.1 e = p.2})⁻¹ • ν.restrict {e | ζ p.1 e = p.2}
    else if ν {e | ζ p.1 e ≠ 0 ∧ ν {e' | ζ p.1 e' = ζ p.1 e} = 0} = 0 ∧
        0 < ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0} then
      (ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0})⁻¹ • ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}
    else Kernel.condKernel (paramSignalJointKernel ν ζ hζ) p := by
  classical
  let s1 : Set (T × ℝ) := {q | q.2 ≠ 0 ∧ 0 < ν {e | ζ q.1 e = q.2}}
  let s2 : Set (T × ℝ) := {q | ν {e | ζ q.1 e ≠ 0 ∧ ν {e' | ζ q.1 e' = ζ q.1 e} = 0} = 0 ∧
    0 < ν {e | ζ q.1 e = 0 ∧ η q.1 e ≠ 0}}
  change (if p ∈ s1 then if p ∈ s1 then (ν {e | ζ p.1 e = p.2})⁻¹ • ν.restrict {e | ζ p.1 e = p.2}
      else Kernel.condKernel (paramSignalJointKernel ν ζ hζ) p
    else if p ∈ s2 then (ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0})⁻¹ •
      ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}
    else Kernel.condKernel (paramSignalJointKernel ν ζ hζ) p) = _
  by_cases hp : p.2 ≠ 0 ∧ 0 < ν {e | ζ p.1 e = p.2} <;> simp [s1, s2, hp]
/-- Every fiber of `paramSignalKernel` is a probability measure on `E`. -/
theorem isProbabilityMeasure_paramSignalKernel (p : T × ℝ) :
    IsProbabilityMeasure (paramSignalKernel ν η ζ hη hζ p) := by
  classical
  rw [paramSignalKernel_apply]; split_ifs with hp h0
  · exact isProbabilityMeasure_inv_smul_restrict ν hp.2
  · exact isProbabilityMeasure_inv_smul_restrict ν h0.2
  · infer_instance
/-- `paramSignalKernel` is a Markov kernel from `T × ℝ` to `E`. -/
scoped instance instIsMarkovKernelParamSignalKernel :
    IsMarkovKernel (paramSignalKernel ν η ζ hη hζ) :=
  ⟨isProbabilityMeasure_paramSignalKernel ν η ζ hη hζ⟩
/-- On active nonzero signal atoms `p.2 ≠ 0`, `paramSignalKernel` is the normalized restriction. -/
theorem paramSignalKernel_eq_atom_of_pos {p : T × ℝ} (hz : p.2 ≠ 0)
    (hpos : 0 < ν {e | ζ p.1 e = p.2}) : paramSignalKernel ν η ζ hη hζ p =
      (ν {e | ζ p.1 e = p.2})⁻¹ • ν.restrict {e | ζ p.1 e = p.2} := by
  classical rw [paramSignalKernel_apply]; simp [hz, hpos]
/-- On a null signal atom under a purely atomic signal law with unsignaled jumps,
`paramSignalKernel` equals the normalized unsignaled-jump restriction. -/
theorem paramSignalKernel_eq_unsignaled_fallback {p : T × ℝ}
    (h0 : ν {e | ζ p.1 e = p.2} = 0)
    (hna : ν {e | ζ p.1 e ≠ 0 ∧ ν {e' | ζ p.1 e' = ζ p.1 e} = 0} = 0)
    (hpos0 : 0 < ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0}) :
    paramSignalKernel ν η ζ hη hζ p =
      (ν {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0})⁻¹ • ν.restrict {e | ζ p.1 e = 0 ∧ η p.1 e ≠ 0} := by
  classical rw [paramSignalKernel_apply]; simp [h0, hna, hpos0]
end Param

private lemma fst_paramSignalJointKernel_unit {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsFiniteMeasure ν] {ζ : E → ℝ} (hζ : Measurable ζ) :
    (paramSignalJointKernel (T := Unit) ν (fun _ ↦ ζ) (hζ.comp measurable_snd) ()).fst =
      (signalMeasure ν ζ).restrict {0}ᶜ := by
  ext B hB; have hm : Measurable (fun e : E ↦ (ζ e, e)) := hζ.prodMk measurable_id
  rw [Measure.fst_apply hB, show paramSignalJointKernel (T := Unit) ν (fun _ ↦ ζ)
      (hζ.comp measurable_snd) () = (ν.restrict {e | ζ e ≠ 0}).map (fun e ↦ (ζ e, e)) from rfl,
    Measure.map_apply hm (hB.preimage measurable_fst),
    Measure.restrict_apply ((hB.preimage measurable_fst).preimage hm), Measure.restrict_apply hB,
    signalMeasure_apply ν hζ.aemeasurable (hB.inter (measurableSet_singleton 0).compl)]; rfl

section Single
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] (ν : Measure E)
  [IsFiniteMeasure ν] (η ζ : E → ℝ) (hη : Measurable η) (hζ : Measurable ζ)
/-- Every fiber `signalKernel ν η ζ hη hζ z` is a probability measure on `E`. -/
theorem isProbabilityMeasure_signalKernel (z : ℝ) :
    IsProbabilityMeasure (signalKernel ν η ζ hη hζ z) := by
  rw [signalKernel_def]; exact isProbabilityMeasure_paramSignalKernel ν _ _ _ _ ((), z)
/-- Probability-measure instance on each fiber of `signalKernel`. -/
scoped instance instIsProbabilityMeasureSignalKernel (z : ℝ) :
    IsProbabilityMeasure (signalKernel ν η ζ hη hζ z) :=
  isProbabilityMeasure_signalKernel ν η ζ hη hζ z
/-- On active nonzero signal atoms `z ≠ 0`, `signalKernel` is the normalized fiber restriction. -/
theorem signalKernel_eq_atom_of_pos {z : ℝ} (hz : z ≠ 0) (hpos : 0 < ν {e | ζ e = z}) :
    signalKernel ν η ζ hη hζ z = (ν {e | ζ e = z})⁻¹ • ν.restrict {e | ζ e = z} := by
  rw [signalKernel_def]; exact paramSignalKernel_eq_atom_of_pos ν _ _ _ _ hz hpos
/-- On active nonzero signal atoms `z ≠ 0`, `signalKernel` assigns unit mass to `{ζ = z}`. -/
theorem signalKernel_fiber_eq_one_of_pos {z : ℝ} (hz : z ≠ 0) (hpos : 0 < ν {e | ζ e = z}) :
    signalKernel ν η ζ hη hζ z {e | ζ e = z} = 1 := by
  rw [signalKernel_eq_atom_of_pos ν η ζ hη hζ hz hpos, smul_apply, smul_eq_mul,
    Measure.restrict_apply_self, ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top ν _)]
/-- Disintegration of `ν|_{ζ ≠ 0}` along `signalMeasure ν ζ = ν.map ζ` via `signalKernel`. -/
theorem signalKernel_disintegration :
    (∀ {A : Set E}, MeasurableSet A →
      ∫⁻ z in {0}ᶜ, signalKernel ν η ζ hη hζ z A ∂(signalMeasure ν ζ) = ν (A ∩ {e | ζ e ≠ 0})) ∧
    (∀ᵐ z ∂(signalMeasure ν ζ).restrict {0}ᶜ, signalKernel ν η ζ hη hζ z {e | ζ e = z} = 1) := by
  classical
  let hη' : Measurable (Function.uncurry fun _ : Unit ↦ η) := hη.comp measurable_snd
  let hζ' : Measurable (Function.uncurry fun _ : Unit ↦ ζ) := hζ.comp measurable_snd
  let κ := paramSignalJointKernel (T := Unit) ν (fun _ ↦ ζ) hζ'; let ρ : Measure (ℝ × E) := κ ()
  have hρfin : IsFiniteMeasure ρ := inferInstance
  let ρCond : Kernel ℝ E := Kernel.sectR κ.condKernel ()
  let K : Kernel ℝ E := Kernel.sectR (paramSignalKernel ν (fun _ ↦ η) (fun _ ↦ ζ) hη' hζ') ()
  let μ_nz : Measure ℝ := (signalMeasure ν ζ).restrict {0}ᶜ
  have hm : Measurable (fun e : E ↦ (ζ e, e)) := hζ.prodMk measurable_id
  have hK_apply (z : ℝ) : K z = signalKernel ν η ζ hη hζ z := rfl
  have hfst : ρ.fst = μ_nz := fst_paramSignalJointKernel_unit ν hζ
  have hdis : ρ.fst ⊗ₘ ρCond = ρ := by
    have h1 := congrArg (fun k : Kernel Unit (ℝ × E) ↦ k ()) (Kernel.disintegrate κ κ.condKernel)
    rwa [Kernel.compProd_apply_eq_compProd_sectR, Kernel.fst_apply, ← Measure.fst] at h1
  have hCond : ρ.IsCondKernel ρCond := ⟨hdis⟩
  have hatom_eq {z : ℝ} (hz : z ≠ 0) (hpos : 0 < ν {e | ζ e = z}) : K z = ρCond z := by
    have hfst_z : ρ.fst {z} = ν {e | ζ e = z} := by
      rw [hfst, Measure.restrict_apply (measurableSet_singleton z), Set.inter_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr hz), signalMeasure_apply ν hζ.aemeasurable
        (measurableSet_singleton z)]; rfl
    ext A hA; rw [hK_apply, signalKernel_eq_atom_of_pos ν η ζ hη hζ hz hpos, smul_apply,
      smul_eq_mul, Measure.restrict_apply hA,
      Measure.IsCondKernel.apply_of_ne_zero ρ ρCond (hfst_z ▸ hpos.ne') A, hfst_z,
      show ρ = (ν.restrict {e | ζ e ≠ 0}).map (fun e ↦ (ζ e, e)) from rfl,
      Measure.map_apply hm ((measurableSet_singleton z).prod hA),
      Measure.restrict_apply (((measurableSet_singleton z).prod hA).preimage hm)]; congr 2; ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1⟩, h2 ▸ hz⟩, fun ⟨⟨h2, h1⟩, _⟩ ↦ ⟨h1, h2⟩⟩
  have hae_cond : ∀ᵐ z ∂μ_nz, K z = ρCond z := by
    by_cases hfb : ν {e | ζ e ≠ 0 ∧ ν {e' | ζ e' = ζ e} = 0} = 0 ∧ 0 < ν {e | ζ e = 0 ∧ η e ≠ 0}
    · let Sbad : Set ℝ := {z | z = 0 ∨ ν {e | ζ e = z} = 0}
      have hSm : MeasurableSet Sbad := (measurableSet_singleton 0).union
        (((measurable_nu_fiber (T := Unit) ν (fun _ ↦ ζ) hζ').comp
          ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id))
          (measurableSet_singleton 0))
      have hnull : μ_nz Sbad = 0 := by
        rw [Measure.restrict_apply hSm,
          signalMeasure_apply ν hζ.aemeasurable (hSm.inter (measurableSet_singleton 0).compl)]
        exact measure_mono_null (t := {e | ζ e ≠ 0 ∧ ν {e' | ζ e' = ζ e} = 0})
          (fun e (he : ζ e ∈ Sbad ∩ {0}ᶜ) ↦
            show ζ e ≠ 0 ∧ ν {e' | ζ e' = ζ e} = 0 from ⟨he.2, he.1.resolve_left he.2⟩) hfb.1
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
      simp only [Sbad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hz
      exact hatom_eq hz.1 (pos_iff_ne_zero.mpr hz.2)
    · refine Eventually.of_forall fun z ↦ ?_
      by_cases hp : z ≠ 0 ∧ 0 < ν {e | ζ e = z}
      · exact hatom_eq hp.1 hp.2
      · change paramSignalKernel ν (fun _ ↦ η) (fun _ ↦ ζ) hη' hζ' ((), z) = _
        rw [paramSignalKernel_apply]; simp [hp, hfb]; rfl
  have hcomp : μ_nz ⊗ₘ K = ρ := by
    ext S hS; rw [Measure.compProd_apply hS, ← hdis, hfst, Measure.compProd_apply hS]
    exact lintegral_congr_ae (hae_cond.mono fun z hz ↦ by dsimp only; rw [hz])
  refine ⟨fun {A} hA ↦ ?_, ?_⟩
  · have hprod := congrArg (fun m : Measure (ℝ × E) ↦ m (Set.univ ×ˢ A)) hcomp
    rw [Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ] at hprod
    simp only [hK_apply, μ_nz] at hprod
    rw [hprod, show ρ = (ν.restrict {e | ζ e ≠ 0}).map (fun e ↦ (ζ e, e)) from rfl,
      Measure.map_apply hm (MeasurableSet.univ.prod hA),
      Measure.restrict_apply ((MeasurableSet.univ.prod hA).preimage hm)]; congr 1; ext e; simp
  · let D : Set (ℝ × E) := {q | ζ q.2 = q.1}
    have hD : MeasurableSet D := measurableSet_eq_fun (hζ.comp measurable_snd) measurable_fst
    have hDc : (μ_nz ⊗ₘ K) Dᶜ = 0 := by
      rw [hcomp, show ρ = (ν.restrict {e | ζ e ≠ 0}).map (fun e ↦ (ζ e, e)) from rfl,
        Measure.map_apply hm hD.compl, show (fun e ↦ (ζ e, e)) ⁻¹' Dᶜ = ∅ by ext e; simp [D],
        measure_empty]
    rw [Measure.compProd_apply hD.compl] at hDc
    filter_upwards [(lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hD.compl)).mp hDc]
      with z hz
    simp only [Pi.zero_apply] at hz
    rw [show Prod.mk z ⁻¹' Dᶜ = {e | ζ e = z}ᶜ by ext e; simp [D], hK_apply] at hz
    have huniv : signalKernel ν η ζ hη hζ z Set.univ = 1 := measure_univ
    have hfib : MeasurableSet {e | ζ e = z} := hζ (measurableSet_singleton z)
    rwa [← Set.union_compl_self {e | ζ e = z},
      measure_union disjoint_compl_right hfib.compl, hz, add_zero] at huniv
end Single
end SignalDisintegration

/-! ### 3. Poisson Time-Simplicity and Signal Process Marks -/
section PoissonSimplicity
/-- A Poisson random measure `N` with intensity `nnvolume ⊗ ν` (`ν` finite) a.s. has no mass at `0`
and at most one atom in every time slice `{t} ×ˢ Set.univ`. -/
theorem ae_poisson_slice_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    ∀ᵐ ω ∂P, N ω ({0} ×ˢ Set.univ) = 0 ∧ ∀ t : ℝ≥0, N ω ({t} ×ˢ Set.univ) ≤ 1 := by
  let r : ℝ≥0 := (ν Set.univ).toNNReal
  have hlf : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hpre (B : Set ℝ≥0) : Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set E) := by ext ⟨s, e⟩; simp
  have hmap_int : (nnvolume.prod ν).map Prod.fst = (r : ℝ≥0∞) • nnvolume := by
    ext B hB; rw [Measure.map_apply measurable_fst hB, smul_apply, smul_eq_mul, hpre B,
      Measure.prod_prod, mul_comm]; simp [r, ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]
  let M : Ω → Measure ℝ≥0 := fun ω ↦ (N ω).map Prod.fst
  have hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume) := hmap_int ▸ hN.map measurable_fst
  have hslice0 (t : ℝ≥0) : ∀ᵐ ω ∂P, M ω {t} = 0 := by
    have hb := congrArg (fun m : Measure ℝ≥0 ↦ m {t}) hM.bind_eq
    rw [Measure.bind_apply (measurableSet_singleton t) hM.measurable.aemeasurable,
      show ((r : ℝ≥0∞) • nnvolume) ({t} : Set ℝ≥0) = 0 by simp] at hb
    exact (lintegral_eq_zero_iff
      ((Measure.measurable_coe (measurableSet_singleton t)).comp hM.measurable)).mp hb
  have hK (K : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (K : ℝ≥0), M ω {t} ≤ 1 := by
    let B : Set ℝ≥0 := Set.Iic (K : ℝ≥0)
    let g0 : ℝ≥0 × ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := {q | q.2.1 = q.1}.indicator 1
    have hg0 : Measurable g0 := measurable_one.indicator
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst)
    let F : ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := fun p ↦
      {p | p.2 B < ∞}.indicator (fun p ↦ ∫⁻ x in B, g0 (p.1, x, p.2) ∂p.2) p
    let g : ℝ≥0 × Measure ℝ≥0 → ℝ≥0∞ := (B ×ˢ Set.univ).indicator fun p ↦ F p - 1
    have hg : Measurable g := ((Measure.measurable_indicator_lt_top_setLIntegral_param
      measurableSet_Iic hg0).sub measurable_const).indicator (measurableSet_Iic.prod .univ)
    have hF_eq {t : ℝ≥0} {ξ : Measure ℝ≥0} (ht : t ∈ B) (hξ : ξ B < ∞) : g (t, ξ) = ξ {t} - 1 := by
      have hpt : (fun x ↦ g0 (t, x, ξ)) = ({t} : Set ℝ≥0).indicator 1 := by
        ext s; by_cases hs : s = t <;> simp [g0, hs]
      dsimp only [g, F]; rw [Set.indicator_of_mem (⟨ht, trivial⟩ : (t, ξ) ∈ B ×ˢ Set.univ),
        Set.indicator_of_mem (hξ : (t, ξ) ∈ {p | p.2 B < ∞}), hpt, lintegral_indicator_one
        (measurableSet_singleton t), Measure.restrict_apply (measurableSet_singleton t),
        Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ht)]
    have hmecke : ∫⁻ ω, ∫⁻ t, g (t, M ω) ∂M ω ∂P = 0 := by
      rw [hM.lintegral_mecke hg]; refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall
        fun t ↦ lintegral_eq_zero_of_ae_eq_zero ?_)
      by_cases ht : t ∈ B
      · filter_upwards [hM.ae_lt_top measurableSet_Iic measure_Iic_lt_top, hslice0 t] with ω hf h0
        have hfinB : (M ω + Measure.dirac t) B < ∞ :=
          ENNReal.add_lt_top.mpr ⟨hf, by simp [Set.indicator_of_mem ht]⟩
        rw [Pi.zero_apply, hF_eq ht hfinB, add_apply, h0, zero_add,
          Measure.dirac_apply_of_mem (Set.mem_singleton t), tsub_self]
      · exact Eventually.of_forall fun _ ↦ by simp [g, ht]
    let Ψ : Measure ℝ≥0 → ℝ≥0∞ := fun ξ ↦ {ξ | ξ B < ∞}.indicator (fun ξ ↦ ∫⁻ t in B, g (t, ξ) ∂ξ) ξ
    have hΨ_le : ∫⁻ ω, Ψ (M ω) ∂P ≤ 0 :=
      (lintegral_mono fun ω ↦ Set.indicator_le
        (fun ξ _ ↦ setLIntegral_le_lintegral B (fun t ↦ g (t, ξ))) (M ω)).trans_eq hmecke
    have hΨ0 : ∀ᵐ ω ∂P, Ψ (M ω) = 0 := (lintegral_eq_zero_iff
      ((Measure.measurable_indicator_lt_top_setLIntegral (B := B) measurableSet_Iic hg).comp
        hM.measurable)).mp (le_antisymm hΨ_le bot_le)
    filter_upwards [hM.ae_lt_top measurableSet_Iic measure_Iic_lt_top, hM.ae_isIntegerValued,
      hΨ0] with ω hfin hInt h0 t ht
    by_contra hgt; push Not at hgt
    obtain ⟨m, hm⟩ := hInt.exists_eq_natCast (measurableSet_singleton t)
      ((measure_mono (Set.singleton_subset_iff.mpr ht)).trans_lt hfin)
    have h2 : (2 : ℝ≥0∞) ≤ M ω {t} := by
      rw [hm] at hgt ⊢; have hm1 : 1 < m := by exact_mod_cast hgt
      exact_mod_cast (show 2 ≤ m by omega)
    have hge : M ω {t} ≤ Ψ (M ω) := by
      dsimp only [Ψ]; rw [Set.indicator_of_mem (hfin : M ω ∈ {ξ | ξ B < ∞}), ← setLIntegral_one]
      refine (setLIntegral_mono' (measurableSet_singleton t) fun s hs ↦ ?_).trans
        (lintegral_mono' (Measure.restrict_mono (Set.singleton_subset_iff.mpr ht) le_rfl) le_rfl)
      rw [Set.mem_singleton_iff.mp hs, hF_eq ht hfin]
      exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top
        ((by norm_num : (1 : ℝ≥0∞) + 1 = 2).trans_le h2)
    exact absurd (h2.trans (hge.trans_eq h0)) (by norm_num)
  filter_upwards [hslice0 0, ae_all_iff.mpr hK] with ω h0 hall
  refine ⟨by rwa [← hpre {0}, ← Measure.map_apply measurable_fst (measurableSet_singleton 0)],
    fun t ↦ ?_⟩
  rw [← hpre {t}, ← Measure.map_apply measurable_fst (measurableSet_singleton t)]
  obtain ⟨K, hKt⟩ := exists_nat_ge t; exact hall K t hKt
/-- Almost surely, simultaneously for every signal map `ζ : E → ℝ`, at every atom `(s, e)` of
`N ω`, `signalProcess N ζ s ω = ζ e`. -/
theorem ae_forall_jump_signalProcess_eq_mark {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) :
    ∀ᵐ ω ∂P, ∀ (ζ : E → ℝ), ∀ᵐ p ∂(N ω), signalProcess N ζ p.1 ω = ζ p.2 := by
  filter_upwards [hN.ae_sigmaFinite, hN.ae_isIntegerValued, ae_poisson_slice_le_one hN]
    with ω hSF hInt ⟨_, hslice⟩
  obtain ⟨x, hx⟩ := hInt.exists_eq_sum_dirac
  intro ζ
  have hae : ∀ᵐ p ∂Measure.sum (fun n ↦ (x n).elim 0 Measure.dirac),
      signalProcess N ζ p.1 ω = ζ p.2 := Measure.ae_sum_iff.mpr fun n ↦ by
    cases hxn : x n with
    | none => simp
    | some p₀ =>
        have hle : ((x n).elim 0 Measure.dirac : Measure (ℝ≥0 × E)) {p₀} ≤ N ω {p₀} := by
          conv_rhs => rw [hx]
          exact Measure.le_sum (fun k ↦ (x k).elim 0 Measure.dirac) n {p₀}
        rw [hxn, Option.elim_some, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hle
        filter_upwards [compl_mem_ae_iff.mpr
          (show Measure.dirac p₀ ({p₀}ᶜ : Set (ℝ≥0 × E)) = 0 by simp)] with p hp
        rcases Set.mem_singleton_iff.mp (not_not.mp hp) with rfl
        let S : Set (ℝ≥0 × E) := {p.1} ×ˢ Set.univ
        have hSm : MeasurableSet S := (measurableSet_singleton p.1).prod MeasurableSet.univ
        have hsub : ({p} : Set (ℝ≥0 × E)) ⊆ S := Set.singleton_subset_iff.mpr ⟨rfl, trivial⟩
        have hse : N ω {p} = 1 :=
          le_antisymm ((measure_mono hsub).trans (hslice p.1))
            (hInt.one_le_apply (zero_lt_one.trans_le hle).ne')
        have hdiff : N ω (S \ {p}) = 0 := by
          rw [measure_sdiff hsub (measurableSet_singleton _).nullMeasurableSet (by simp [hse]),
            hse, tsub_eq_zero_iff_le]
          exact hslice p.1
        rw [signalProcess_apply]; change ∫ q in S, ζ q.2 ∂N ω = ζ p.2
        rw [← Set.union_sdiff_cancel hsub,
          Measure.restrict_union disjoint_sdiff_self_right (hSm.diff (measurableSet_singleton _)),
          Measure.restrict_singleton, hse, one_smul, Measure.restrict_eq_zero.mpr hdiff, add_zero,
          integral_dirac]
  rwa [← hx] at hae
/-- Almost surely, at every atom `(s, e)` of `N ω`, `signalProcess N ζ s ω = ζ e`. -/
theorem ae_jump_signalProcess_eq_mark {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
    [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (ζ : E → ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂(N ω), signalProcess N ζ p.1 ω = ζ p.2 :=
  (ae_forall_jump_signalProcess_eq_mark hN).mono fun _ h ↦ h ζ
end PoissonSimplicity

/-! ### 4. Uniform Jump Return Bounds and Admissible Strategies -/
section AdmissibleStrategies
private lemma pos_and_le_of_lt_neg_erealInvReal {a : EReal} {u : ℝ} (hu0 : 0 < u)
    (hua : u < -(erealInvReal a)) :
    0 < 1 + u * a.toReal ∧ ∀ {y : ℝ}, a ≤ (y : EReal) → 1 + u * a.toReal ≤ 1 + u * y := by
  induction a using EReal.rec with
  | bot | top => simp at hua; linarith
  | coe r =>
      simp only [erealInvReal_coe, EReal.toReal_coe] at hua ⊢
      have hnr : 0 < -r := neg_pos.mpr (inv_lt_zero.mp (by linarith))
      have hmul := (mul_lt_mul_of_pos_right (by rwa [inv_neg] : u < (-r)⁻¹) hnr).trans_eq
        (inv_mul_cancel₀ hnr.ne')
      exact ⟨by linarith, fun hry ↦
        by linarith [mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hry) hu0.le]⟩
private lemma pos_and_le_of_neg_erealInvReal_lt {b : EReal} {l : ℝ} (hl0 : l < 0)
    (hlb : -(erealInvReal b) < l) :
    0 < 1 + l * b.toReal ∧ ∀ {y : ℝ}, (y : EReal) ≤ b → 1 + l * b.toReal ≤ 1 + l * y := by
  induction b using EReal.rec with
  | bot | top => simp at hlb; linarith
  | coe r =>
      simp only [erealInvReal_coe, EReal.toReal_coe] at hlb ⊢
      have hr : 0 < r := inv_pos.mp (by linarith)
      have hmul : -1 < l * r := by
        have hlt := mul_lt_mul_of_pos_right hlb hr; rwa [neg_mul, inv_mul_cancel₀ hr.ne'] at hlt
      exact ⟨by linarith, fun hyb ↦
        by linarith [mul_le_mul_of_nonpos_left (EReal.coe_le_coe_iff.mp hyb) hl0.le]⟩

section PointwiseBounds
variable {E : Type*} [MeasurableSpace E] (ν : Measure E)
private lemma mem_interior_admissiblePosRange_cases (η ζ : E → ℝ) (K : ℝ → Measure E) {z w : ℝ}
    (hw : w ∈ interior (admissiblePosRange ν η ζ K z))
    (hact : z ≠ 0 ∨ ν {e | ζ e = 0 ∧ η e ≠ 0} ≠ 0) :
    (-(erealInvReal (etaOver ν η ζ K z)) < w ∨ etaOver ν η ζ K z ≤ 0) ∧
      (w < -(erealInvReal (etaUnder ν η ζ K z)) ∨ 0 ≤ etaUnder ν η ζ K z) := by
  let a := etaUnder ν η ζ K z; let b := etaOver ν η ζ K z; by_cases hz0 : z = 0
  · subst hz0; have hμ0 := hact.resolve_left (not_not.mpr rfl)
    rw [admissiblePosRange_def] at hw; simp only [↓reduceIte, hμ0] at hw
    change w ∈ interior (if a < 0 ∧ 0 < b then Set.Icc (-(erealInvReal b)) (-(erealInvReal a))
      else if 0 ≤ a then Set.Ici (-(erealInvReal b)) else Set.Iic (-(erealInvReal a))) at hw
    split_ifs at hw with hab0 ha0
    · rw [interior_Icc] at hw; exact ⟨Or.inl hw.1, Or.inl hw.2⟩
    · rw [interior_Ici] at hw; exact ⟨Or.inl hw, Or.inr ha0⟩
    · rw [interior_Iic] at hw
      exact ⟨Or.inr (not_lt.mp fun hb0 ↦ hab0 ⟨not_le.mp ha0, hb0⟩), Or.inl hw⟩
  · simp only [admissiblePosRange_def, hz0, ↓reduceIte, interior_Icc] at hw
    exact ⟨Or.inl hw.1, Or.inl hw.2⟩
private lemma endpoint_pos_bound (η ζ : E → ℝ) (K : ℝ → Measure E) {z w : ℝ}
    (hw : w ∈ insert 0 (interior (admissiblePosRange ν η ζ K z)))
    (hact : z ≠ 0 ∨ ν {e | ζ e = 0 ∧ η e ≠ 0} ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {y : ℝ}, etaUnder ν η ζ K z ≤ (y : EReal) → (y : EReal) ≤ etaOver ν η ζ K z →
        δ ≤ 1 + w * y := by
  rcases lt_trichotomy w 0 with hwneg | rfl | hwpos
  · rcases (mem_interior_admissiblePosRange_cases ν η ζ K (hw.resolve_left hwneg.ne) hact).1
      with hlb | hb0
    · obtain ⟨hp, hle⟩ := pos_and_le_of_neg_erealInvReal_lt hwneg hlb
      exact ⟨min 1 (1 + w * (etaOver ν η ζ K z).toReal), lt_min zero_lt_one hp, min_le_left _ _,
        fun _ hyb ↦ (min_le_right _ _).trans (hle hyb)⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun _ hyb ↦
        by linarith [mul_nonneg_of_nonpos_of_nonpos hwneg.le (EReal.coe_nonpos.mp (hyb.trans hb0))]⟩
  · exact ⟨1, zero_lt_one, le_rfl, fun _ _ ↦ by simp⟩
  · rcases (mem_interior_admissiblePosRange_cases ν η ζ K (hw.resolve_left hwpos.ne') hact).2
      with hua | ha0
    · obtain ⟨hp, hle⟩ := pos_and_le_of_lt_neg_erealInvReal hwpos hua
      exact ⟨min 1 (1 + w * (etaUnder ν η ζ K z).toReal), lt_min zero_lt_one hp, min_le_left _ _,
        fun hay _ ↦ (min_le_right _ _).trans (hle hay)⟩
    · exact ⟨1, zero_lt_one, le_rfl, fun hay _ ↦
        by linarith [mul_nonneg hwpos.le (EReal.coe_nonneg.mp (ha0.trans hay))]⟩
/-- Pointwise-in-signal jump factor lower bound on `insert 0 (Set.range ζ)`. -/
theorem signal_jump_factor_lower_bound {η : E → ℝ} (ζ : E → ℝ) (hη : Measurable η)
    (K : ℝ → Measure E) {barPhi : ℝ → Set ℝ} (hPhi : IsAdmissiblePosIntervals ν η ζ K barPhi)
    {z : ℝ} (hz : z ∈ insert 0 (Set.range ζ)) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ x ∈ barPhi z, ∀ {y : ℝ}, etaUnder ν η ζ K z ≤ (y : EReal) →
        (y : EReal) ≤ etaOver ν η ζ K z → (z = 0 → ν {e | ζ e = 0 ∧ η e ≠ 0} ≠ 0) →
        δ ≤ 1 + x * y) ∧
      (z = 0 → ∀ᵐ e ∂(ν.restrict {e | ζ e = 0}), ∀ x ∈ barPhi 0, δ ≤ 1 + x * η e) ∧
      (z ≠ 0 → ∀ᵐ e ∂(K z), ∀ x ∈ barPhi z, δ ≤ 1 + x * η e) := by
  obtain ⟨l, u, hlu, hbar, hsub⟩ := hPhi z hz
  have hcoe : Measurable (fun e : E ↦ (η e : EReal)) := measurable_coe_real_ereal.comp hη
  by_cases hact : z ≠ 0 ∨ ν {e | ζ e = 0 ∧ η e ≠ 0} ≠ 0
  · obtain ⟨δl, hδl0, hδl1, hδl⟩ := endpoint_pos_bound ν η ζ K (hsub ⟨le_rfl, hlu⟩) hact
    obtain ⟨δu, hδu0, _, hδu⟩ := endpoint_pos_bound ν η ζ K (hsub ⟨hlu, le_rfl⟩) hact
    have hδ_ineq (x) (hx : x ∈ Set.Icc l u) {y : ℝ} (hay : etaUnder ν η ζ K z ≤ (y : EReal))
        (hyb : (y : EReal) ≤ etaOver ν η ζ K z) : min δl δu ≤ 1 + x * y := by
      rcases le_total 0 y with hy | hy
      · exact (min_le_left _ _).trans ((hδl hay hyb).trans
          (by linarith [mul_le_mul_of_nonneg_right hx.1 hy]))
      · exact (min_le_right _ _).trans ((hδu hay hyb).trans
          (by linarith [mul_le_mul_of_nonpos_right hx.2 hy]))
    refine ⟨min δl δu, lt_min hδl0 hδu0, (min_le_left _ _).trans hδl1,
      fun x hx {y} hay hyb _ ↦ hδ_ineq x (hbar ▸ hx) hay hyb, fun hz0 ↦ ?_, fun hnz ↦ ?_⟩
    · subst hz0; let a := etaUnder ν η ζ K 0; let b := etaOver ν η ζ K 0
      have hae_ab : ∀ᵐ e ∂(ν.restrict {e | ζ e = 0 ∧ η e ≠ 0}),
          a ≤ (η e : EReal) ∧ (η e : EReal) ≤ b := by
        simp only [a, b, etaUnder_zero, etaOver_zero, jumpEssInf_def, jumpEssSup_def]
        exact (ae_essInf_le (f := fun e ↦ (η e : EReal))).and
          (ae_le_essSup (f := fun e ↦ (η e : EReal)))
      have hm_in : MeasurableSet {e : E | a ≤ (η e : EReal) ∧ (η e : EReal) ≤ b} :=
        (measurableSet_le measurable_const hcoe).inter (measurableSet_le hcoe measurable_const)
      have hbad0 := ae_iff.mp hae_ab
      rw [Measure.restrict_apply
        (show MeasurableSet {e | ¬(a ≤ (η e : EReal) ∧ (η e : EReal) ≤ b)} from hm_in.compl)]
        at hbad0
      have hae_z0 : ∀ᵐ e ∂(ν.restrict {e | ζ e = 0}),
          η e = 0 ∨ a ≤ (η e : EReal) ∧ (η e : EReal) ≤ b := by
        rw [ae_iff, Measure.restrict_apply (show MeasurableSet
          {e | ¬(η e = 0 ∨ a ≤ (η e : EReal) ∧ (η e : EReal) ≤ b)} from
          ((hη (measurableSet_singleton 0)).union hm_in).compl)]
        convert hbad0 using 2; ext e
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, not_or]; tauto
      filter_upwards [hae_z0] with e he x hx; rcases he with he0 | ⟨hay, hyb⟩
      · rw [he0, mul_zero, add_zero]; exact (min_le_left _ _).trans hδl1
      · exact hδ_ineq x (hbar ▸ hx) hay hyb
    · have hae_K : ∀ᵐ e ∂(K z),
          etaUnder ν η ζ K z ≤ (η e : EReal) ∧ (η e : EReal) ≤ etaOver ν η ζ K z := by
        simp only [etaUnder_of_ne_zero _ _ _ _ hnz, etaOver_of_ne_zero _ _ _ _ hnz,
          jumpEssInf_def, jumpEssSup_def]
        exact (ae_essInf_le (f := fun e ↦ (η e : EReal))).and
          (ae_le_essSup (f := fun e ↦ (η e : EReal)))
      filter_upwards [hae_K] with e ⟨hay, hyb⟩ x hx; exact hδ_ineq x (hbar ▸ hx) hay hyb
  · push Not at hact; obtain ⟨hz0, hμ0⟩ := hact; subst hz0
    refine ⟨1, zero_lt_one, le_rfl, fun _ _ {_} _ _ hne ↦ absurd hμ0 (hne rfl), fun _ ↦ ?_,
      fun hne ↦ absurd rfl hne⟩
    have hae0 : ∀ᵐ e ∂(ν.restrict {e | ζ e = 0}), η e = 0 := by
      rw [ae_iff, Measure.restrict_apply
        (show MeasurableSet {e : E | ¬η e = 0} from (hη (measurableSet_singleton 0)).compl)]
      convert hμ0 using 2; ext e; simp [and_comm]
    filter_upwards [hae0] with e he _ _; simp [he]
end PointwiseBounds

/-- Uniform shield from ruin. -/
theorem uniform_jump_return_lower_bound {n : ℕ} {Ω E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] {ν : Measure E} [IsFiniteMeasure ν]
    {ty : Fin (n + 1) → InvestorType E} (hTy : IsAdmissibleTypeTuple ν ty)
    {barPhi : Fin (n + 1) → ℝ → Set ℝ} (hPhi : ∀ i, IsAdmissiblePosIntervals ν (ty i).η (ty i).ζ
      (signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas) (barPhi i))
    (T : ℝ≥0) (i : Fin (n + 1)) {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ : ∀ t ≤ T, ∀ ω z, φ_hat ((t, ω), z) ∈ barPhi i z) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t ≤ T, ∀ ω, ∀ᵐ e ∂ν, δ ≤ 1 + φ_hat ((t, ω), (ty i).ζ e) * (ty i).η e) ∧
      (∀ t ≤ T, ∀ ω,
        (δ : EReal) ≤ jumpEssInf ν (fun e ↦ 1 + φ_hat ((t, ω), (ty i).ζ e) * (ty i).η e)) := by
  classical
  let ηi := (ty i).η; let ζi := (ty i).ζ
  let Ki := signalKernel ν ηi ζi (ty i).η_meas (ty i).ζ_meas
  have hfin_range : (insert (0 : ℝ) (Set.range ζi)).Finite := Set.Finite.insert 0 (hTy.2.2.2.1 i)
  let S : Finset ℝ := hfin_range.toFinset
  have hSne : S.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr ⟨0, hfin_range.mem_toFinset.mpr (Set.mem_insert 0 _)⟩
  choose δz hδz_pos _ _ hδz_zero hδz_nz using fun z : {z // z ∈ S} ↦
    signal_jump_factor_lower_bound ν ζi (ty i).η_meas Ki (hPhi i) (hfin_range.mem_toFinset.mp z.2)
  let δ : ℝ := S.attach.inf' hSne δz
  have hfib_ae : ∀ z ∈ S.attach, ∀ᵐ e ∂ν, ζi e = z.1 → ∀ x ∈ barPhi i z.1, δ ≤ 1 + x * ηi e := by
    intro z hzS; have hle_δ : δ ≤ δz z := Finset.inf'_le δz hzS
    have hmeas_fib : MeasurableSet {e : E | ζi e = z.1} :=
      (ty i).ζ_meas (measurableSet_singleton z.1)
    by_cases hz0 : z.1 = 0
    · filter_upwards [(ae_restrict_iff' hmeas_fib).mp (hz0 ▸ hδz_zero z hz0)] with e he hze x hx
      exact hle_δ.trans (he hze x (hz0 ▸ hx))
    · by_cases hν_pos : 0 < ν {e | ζi e = z.1}
      · have hKeq := signalKernel_eq_atom_of_pos ν ηi ζi (ty i).η_meas (ty i).ζ_meas hz0 hν_pos
        have haeK := hδz_nz z hz0
        have hae_res : ∀ᵐ e ∂(ν.restrict {e | ζi e = z.1}),
            ∀ x ∈ barPhi i z.1, δz z ≤ 1 + x * ηi e := by
          rw [ae_iff] at haeK ⊢
          rw [show Ki z.1 = _ from hKeq, smul_apply, smul_eq_mul, mul_eq_zero] at haeK
          exact haeK.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _))
        filter_upwards [(ae_restrict_iff' hmeas_fib).mp hae_res] with e he hze x hx
        exact hle_δ.trans (he hze x hx)
      · filter_upwards [compl_mem_ae_iff.mpr (le_antisymm (le_of_not_gt hν_pos) bot_le)]
          with e he hze; exact absurd hze he
  have h_ae (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : ∀ᵐ e ∂ν, δ ≤ 1 + φ_hat ((t, ω), ζi e) * ηi e := by
    filter_upwards [(ae_ball_iff S.attach.countable_toSet).mpr hfib_ae] with e he
    exact he ⟨ζi e, hfin_range.mem_toFinset.mpr (Set.mem_insert_of_mem _ ⟨e, rfl⟩)⟩
      (Finset.mem_attach _ _) rfl _ (hφ t ht ω (ζi e))
  exact ⟨δ, (Finset.lt_inf'_iff hSne).mpr fun z _ ↦ hδz_pos z, h_ae, fun t ht ω ↦ by
    rw [jumpEssInf_def]
    exact le_essInf_of_ae_le (δ : EReal) ((h_ae t ht ω).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)⟩

private lemma exists_measurable_null_bad_marks {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (ν : Measure E) [IsFiniteMeasure ν] {η ζ : E → ℝ}
    (hη : Measurable η) (hζ : Measurable ζ) {barPhi : ℝ → Set ℝ}
    (hPhi : IsAdmissiblePosIntervals ν η ζ (signalKernel ν η ζ hη hζ) barPhi) :
    ∃ B : Set E, MeasurableSet B ∧ ν B = 0 ∧ ∀ e ∉ B, ∀ x ∈ barPhi (ζ e), 0 < 1 + x * η e := by
  let K := signalKernel ν η ζ hη hζ
  let Kker : Kernel ℝ E := Kernel.sectR (paramSignalKernel (T := Unit) ν (fun _ ↦ η) (fun _ ↦ ζ)
    (hη.comp measurable_snd) (hζ.comp measurable_snd)) ()
  obtain ⟨δ0, hδ0_pos, _, _, hδ0_z0, _⟩ :=
    signal_jump_factor_lower_bound ν ζ hη K hPhi (Set.mem_insert 0 _)
  let B0 : Set E := toMeasurable ν {e | ¬(ζ e = 0 → ∀ x ∈ barPhi 0, δ0 ≤ 1 + x * η e)}
  have hB0_null : ν B0 = 0 := (measure_toMeasurable _).trans
    (ae_iff.mp ((ae_restrict_iff' (hζ (measurableSet_singleton 0))).mp (hδ0_z0 rfl)))
  obtain ⟨hdis_int, hdis_fib⟩ := signalKernel_disintegration ν η ζ hη hζ
  have hM_null {M : Set E} (hM : MeasurableSet M) :
      MeasurableSet {e | ζ e ≠ 0 ∧ e ∈ M ∧ K (ζ e) M = 0} ∧
        ν {e | ζ e ≠ 0 ∧ e ∈ M ∧ K (ζ e) M = 0} = 0 := by
    let S : Set E := {e | ζ e ≠ 0 ∧ e ∈ M ∧ K (ζ e) M = 0}
    have hS_meas : MeasurableSet S := (hζ (measurableSet_singleton 0).compl).inter
      (hM.inter (((Kernel.measurable_coe Kker hM).comp hζ) (measurableSet_singleton 0)))
    refine ⟨hS_meas, ?_⟩; change ν S = 0
    rw [← (Set.inter_eq_self_of_subset_left fun _ he ↦ he.1 : S ∩ {e | ζ e ≠ 0} = S),
      ← hdis_int hS_meas]; refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hdis_fib] with z hz; simp only [Pi.zero_apply]
    have hfib : MeasurableSet {e : E | ζ e = z} := hζ (measurableSet_singleton z)
    have huniv : K z Set.univ = 1 := measure_univ
    rw [← Set.union_compl_self {e : E | ζ e = z},
      measure_union disjoint_compl_right hfib.compl, hz] at huniv
    have hfib_c : K z {e | ζ e = z}ᶜ = 0 := nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
        (by simpa only [add_zero] using huniv.le))
    by_cases hKz : K z M = 0
    · exact measure_mono_null (fun _ he ↦ he.2.1) hKz
    · exact measure_mono_null (show S ⊆ {e | ζ e = z}ᶜ from
        fun e he hze ↦ hKz (hze ▸ he.2.2)) hfib_c
  let Br : Set E := ⋃ q : ℚ, ({e | ζ e ≠ 0 ∧ e ∈ {e' | η e' < (q : ℝ)} ∧
    K (ζ e) {e' | η e' < (q : ℝ)} = 0} ∪ {e | ζ e ≠ 0 ∧ e ∈ {e' | (q : ℝ) < η e'} ∧
    K (ζ e) {e' | (q : ℝ) < η e'} = 0})
  refine ⟨B0 ∪ Br, (measurableSet_toMeasurable ν _).union (MeasurableSet.iUnion fun _ ↦
      ((hM_null (hη measurableSet_Iio)).1).union ((hM_null (hη measurableSet_Ioi)).1)),
    measure_union_null hB0_null (measure_iUnion_null_iff.mpr fun _ ↦ measure_union_null
      (hM_null (hη measurableSet_Iio)).2 (hM_null (hη measurableSet_Ioi)).2), fun e he x hx ↦ ?_⟩
  simp only [Set.mem_union, not_or] at he; obtain ⟨he0, her⟩ := he
  by_cases hze0 : ζ e = 0
  · exact hδ0_pos.trans_le
      ((not_not.mp fun hn ↦ he0 (subset_toMeasurable ν _ hn)) hze0 x (hze0 ▸ hx))
  · obtain ⟨δ, hδ_pos, _, hδ_pt, _, _⟩ := signal_jump_factor_lower_bound ν ζ hη K hPhi
      (Set.mem_insert_of_mem _ ⟨e, rfl⟩)
    have hay : etaUnder ν η ζ K (ζ e) ≤ (η e : EReal) := by
      rw [etaUnder_of_ne_zero _ _ _ _ hze0, jumpEssInf_def]
      by_contra hlt; push Not at hlt; obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
      exact her (Set.mem_iUnion.mpr ⟨q, Or.inl ⟨hze0, EReal.coe_lt_coe_iff.mp (by simpa using hq1),
        measure_mono_null (show {e' : E | η e' < (q : ℝ)} ⊆
            {e' | ¬((q : ℝ) : EReal) < (η e' : EReal)} from
          fun _ he' hgt ↦ (EReal.coe_lt_coe_iff.mp hgt).not_gt he')
          (ae_iff.mp (ae_lt_of_lt_essInf (by simpa using hq2)))⟩⟩)
    have hyb : (η e : EReal) ≤ etaOver ν η ζ K (ζ e) := by
      rw [etaOver_of_ne_zero _ _ _ _ hze0, jumpEssSup_def]
      by_contra hlt; push Not at hlt; obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hlt
      exact her (Set.mem_iUnion.mpr ⟨q, Or.inr ⟨hze0, EReal.coe_lt_coe_iff.mp (by simpa using hq2),
        measure_mono_null (show {e' : E | (q : ℝ) < η e'} ⊆
            {e' | ¬(η e' : EReal) < ((q : ℝ) : EReal)} from
          fun _ he' hlt' ↦ (EReal.coe_lt_coe_iff.mp hlt').not_gt he')
          (ae_iff.mp (ae_lt_of_essSup_lt (by simpa using hq1)))⟩⟩)
    exact hδ_pos.trans_le (hδ_pt x hx hay hyb fun h0 ↦ absurd h0 hze0)

/-- Jump-factor positivity for admissible strategies. -/
theorem jump_factor_pos_ae_of_admissible {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {ℱ : Filtration ℝ≥0 mΩ}
    (ν : Measure E) [IsFiniteMeasure ν] (ty : InvestorType E) {T : ℝ≥0} {barPhi : ℝ → Set ℝ}
    (hPhi : IsAdmissiblePosIntervals ν ty.η ty.ζ
      (signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas) barPhi)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hAdm : IsAdmissibleTypeStrategy ℱ T barPhi φ_hat)
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : ∀ᵐ e ∂ν, 0 < 1 + φ_hat ((t, ω), ty.ζ e) * ty.η e := by
  obtain ⟨B, _, hB_null, hB_pos⟩ := exists_measurable_null_bad_marks ν ty.η_meas ty.ζ_meas hPhi
  filter_upwards [compl_mem_ae_iff.mpr hB_null] with e he
  exact hB_pos e he _ (hAdm.2.1 t ht ω (ty.ζ e))

/-- Wealth positivity and Meyer-signal jump consistency. -/
theorem multiAgentWealth_pos_of_admissible {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W W0 : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW0 : IsFilteredPreBrownianReal ℱ W0 P) {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}
    [IsFiniteMeasure ν] (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν)) (ty : InvestorType E)
    {T : ℝ≥0} {barPhi : ℝ → Set ℝ} (hPhi : IsAdmissiblePosIntervals ν ty.η ty.ζ
      (signalKernel ν ty.η ty.ζ ty.η_meas ty.ζ_meas) barPhi)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ} (hAdm : IsAdmissibleTypeStrategy ℱ T barPhi φ_hat) :
    (∀ t ω, 0 < multiAgentWealth hW hW0 N ty φ_hat t ω) ∧
    Measurable[meyerSigmaField ℱ (signalProcess N ty.ζ)]
      (fun p : ℝ≥0 × Ω ↦ φ_hat (p, signalProcess N ty.ζ p.1 p.2)) ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T, ∀ᵐ p ∂((N ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)),
      0 < 1 + φ_hat ((p.1, ω), ty.ζ p.2) * ty.η p.2 ∧
        φ_hat ((p.1, ω), signalProcess N ty.ζ p.1 ω) = φ_hat ((p.1, ω), ty.ζ p.2)) := by
  refine ⟨fun t ω ↦ multiAgentWealth_pos_of_pos_exp hW hW0 N ty φ_hat t ω,
    measurable_comp_meyerSigmaField hAdm.1, ?_⟩
  obtain ⟨B, hB_meas, hB_null, hB_pos⟩ :=
    exists_measurable_null_bad_marks ν ty.η_meas ty.ζ_meas hPhi
  have hNB_zero : ∀ᵐ ω ∂P, N ω (Set.univ ×ˢ B) = 0 := by
    have hb := congrArg (fun m ↦ m (Set.univ ×ˢ B)) hN.bind_eq
    rw [Measure.bind_apply (MeasurableSet.univ.prod hB_meas) hN.measurable.aemeasurable,
      Measure.prod_prod, hB_null, mul_zero] at hb
    exact (lintegral_eq_zero_iff
      ((Measure.measurable_coe (MeasurableSet.univ.prod hB_meas)).comp hN.measurable)).mp hb
  filter_upwards [hNB_zero, ae_jump_signalProcess_eq_mark hN ty.ζ] with ω hωB hωZ t ht
  have hresB : ((N ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)) (Set.univ ×ˢ B) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hωB) bot_le
  filter_upwards [compl_mem_ae_iff.mpr hresB,
    ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ), ae_restrict_of_ae hωZ]
    with ⟨s, e⟩ heB hsIoc hZe
  exact ⟨hB_pos e (fun hb ↦ heB ⟨trivial, hb⟩) _ (hAdm.2.1 s (hsIoc.1.2.trans ht) ω (ty.ζ e)),
    by rw [hZe]⟩
end AdmissibleStrategies

/-! ### 5. Concrete Joint Driver Witnesses -/
section ConcreteJointDrivers
private lemma measurable_restrict_set {α : Type*} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) : Measurable (fun ξ : Measure α ↦ ξ.restrict W) := by
  rw [Measure.measurable_measure]; intro B hB; simp_rw [Measure.restrict_apply hB]
  exact Measure.measurable_coe (hB.inter hW)
private lemma indep_prod_of_indep {Ω₁ Ω₂ : Type*} {m₁ n₁ : MeasurableSpace Ω₁}
    {m₂ n₂ : MeasurableSpace Ω₂} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hm₁ : m₁ ≤ mΩ₁) (hn₁ : n₁ ≤ mΩ₁) (hm₂ : m₂ ≤ mΩ₂) (hn₂ : n₂ ≤ mΩ₂)
    (h₁ : Indep m₁ n₁ P₁) (h₂ : Indep m₂ n₂ P₂) :
    Indep (m₁.comap Prod.fst ⊔ m₂.comap Prod.snd)
      (n₁.comap Prod.fst ⊔ n₂.comap Prod.snd) (P₁.prod P₂) := by
  let R (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) : Set (Set (Ω₁ × Ω₂)) :=
    {s | ∃ A B, MeasurableSet[a] A ∧ MeasurableSet[b] B ∧ s = A ×ˢ B}
  have hpi (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) : IsPiSystem (R a b) := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
  have hgen (a : MeasurableSpace Ω₁) (b : MeasurableSpace Ω₂) :
      a.comap Prod.fst ⊔ b.comap Prod.snd = MeasurableSpace.generateFrom (R a b) := by
    rw [MeasurableSpace.sup_eq_generateFrom_inter_measurableSet]; congr 1; ext s; constructor
    · rintro ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩
      exact ⟨Prod.fst ⁻¹' A, Prod.snd ⁻¹' B, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, rfl⟩
  refine IndepSets.indep
    (sup_le ((MeasurableSpace.comap_mono hm₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le))
    (sup_le ((MeasurableSpace.comap_mono hn₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hn₂).trans measurable_snd.comap_le))
    (hpi m₁ m₂) (hpi n₁ n₂) (hgen m₁ m₂) (hgen n₁ n₂) ?_
  rw [IndepSets_iff]; rintro _ _ ⟨A₁, A₂, hA₁, hA₂, rfl⟩ ⟨C₁, C₂, hC₁, hC₂, rfl⟩
  rw [Set.prod_inter_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    (Indep_iff _ _ _).mp h₁ A₁ C₁ hA₁ hC₁, (Indep_iff _ _ _).mp h₂ A₂ C₂ hA₂ hC₂]; ring
private lemma indep_comap_pi_of_finset {Ω S : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓧 : S → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {X : (i : S) → Ω → 𝓧 i} (hm : m ≤ mΩ) (hX : ∀ i, Measurable (X i))
    (h : ∀ I : Finset S, Indep (.comap (fun ω (i : I) ↦ X i ω) inferInstance) m P) :
    Indep (.comap (fun ω i ↦ X i ω) MeasurableSpace.pi) m P := by
  let πX := {s : Set Ω | ∃ t ∈ squareCylinders (fun i ↦ {s : Set (𝓧 i) | MeasurableSet s}),
    (fun ω i ↦ X i ω) ⁻¹' t = s}
  have πX_pi : IsPiSystem πX := IsPiSystem.comap (isPiSystem_squareCylinders
    (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet (𝓧 i) _) (by simp)) _
  have πX_gen : (MeasurableSpace.pi.comap fun ω i ↦ X i ω) = MeasurableSpace.generateFrom πX := by
    rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]; rfl
  refine IndepSets.indep (measurable_pi_iff.2 hX).comap_le hm πX_pi
    (@MeasurableSpace.isPiSystem_measurableSet Ω m) πX_gen
    (@MeasurableSpace.generateFrom_measurableSet Ω m).symm ?_
  rw [IndepSets_iff]; rintro _ E ⟨_, ⟨I, s, hs, rfl⟩, rfl⟩ hE
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const] at hs
  rw [show (fun ω i ↦ X i ω) ⁻¹' Set.pi I s =
      (fun ω (i : I) ↦ X i ω) ⁻¹' Set.pi (Finset.univ : Finset I) (fun i ↦ s i) by ext; simp]
  exact (Indep_iff _ _ _).mp (h I) _ E
    ⟨_, MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ ↦ hs _), rfl⟩ hE
private abbrev DriverSpace (κ X : Type*) [MeasurableSpace X] :=
  MultiWienerSpace κ × Measure (ℝ≥0 × X)
private def rawWienerFiltr (κ X : Type*) [MeasurableSpace X] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (DriverSpace κ X)) where
  seq s := (multiWienerFiltration κ s).comap Prod.fst
  mono' _ _ hst := MeasurableSpace.comap_mono ((multiWienerFiltration κ).mono hst)
  le' s := (MeasurableSpace.comap_mono ((multiWienerFiltration κ).le s)).trans
    measurable_fst.comap_le
private def rawPoissonFiltr (κ X : Type*) [MeasurableSpace X] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (DriverSpace κ X)) where
  seq s := (MeasurableSpace.comap
    (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc 0 s ×ˢ Set.univ)) inferInstance).comap Prod.snd
  mono' u v huv := MeasurableSpace.comap_mono <| by
    rw [show (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc 0 u ×ˢ Set.univ)) =
        (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc 0 u ×ˢ Set.univ)) ∘
          (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc 0 v ×ˢ Set.univ)) by
      ext ξ A hA; simp [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
        Set.inter_eq_self_of_subset_left (Set.prod_mono (Set.Ioc_subset_Ioc_right huv) .rfl)]]
    exact ((measurable_restrict_set (measurableSet_Ioc.prod .univ)).comp
      (comap_measurable _)).comap_le
  le' s := (MeasurableSpace.comap_mono
    (measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)).comap_le).trans
    measurable_snd.comap_le
private def driverMeasure (κ : Type*) [Fintype κ] {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] : Measure (DriverSpace κ X) :=
  (multiWienerMeasure κ).prod (nnvolume.prod ν).poissonLaw
private def driverFiltration (κ : Type*) [Fintype κ] {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (DriverSpace κ X)) :=
  ((Filtration.join₂ (rawWienerFiltr κ X) (rawPoissonFiltr κ X)).ambientNullAugmentation
    (driverMeasure κ ν)).rightCont
private lemma canonical_joint_drivers (κ : Type*) [Fintype κ] {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] :
    IsProbabilityMeasure (driverMeasure κ ν) ∧
      (driverFiltration κ ν).SatisfiesStandardHypotheses (driverMeasure κ ν) ∧
      IsFilteredIndepPreBrownian (driverFiltration κ ν)
        (fun k t (ω : DriverSpace κ X) ↦ multiWienerCoord k t ω.1) (driverMeasure κ ν) ∧
      (∀ k, ∀ᵐ ω ∂driverMeasure κ ν, Continuous (fun t ↦ multiWienerCoord k t ω.1)) ∧
      IsPoissonRandomMeasure (driverMeasure κ ν) Prod.snd (nnvolume.prod ν) ∧
      (∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × X), MeasurableSet A → A ⊆ Set.Ioc 0 s ×ˢ Set.univ →
        Measurable[driverFiltration κ ν s] (fun ω ↦ ω.2 A)) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
        (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance)
        (driverFiltration κ ν s) (driverMeasure κ ν)) ∧
      IndepFun (fun (ω : DriverSpace κ X) k t ↦ multiWienerCoord k t ω.1) Prod.snd
        (driverMeasure κ ν) ∧
      (∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep ((MeasurableSpace.comap
          (fun (ω : DriverSpace κ X) k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1)
          inferInstance) ⊔ (MeasurableSpace.comap
            (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance))
        (driverFiltration κ ν s) (driverMeasure κ ν)) := by
  let P := driverMeasure κ ν; let ℱ := driverFiltration κ ν
  let ℱ₀ := Filtration.join₂ (rawWienerFiltr κ X) (rawPoissonFiltr κ X)
  let P₁ := multiWienerMeasure κ; let Λ : Measure (ℝ≥0 × X) := nnvolume.prod ν
  let P₂ := Λ.poissonLaw
  have hprobP : IsProbabilityMeasure P := by dsimp [P, driverMeasure]; infer_instance
  have hmp₁ : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hmp₂ : MeasurePreserving Prod.snd P P₂ := measurePreserving_snd
  have hN_id : IsPoissonRandomMeasure P₂ id Λ := isPoissonRandomMeasure_poissonLaw Λ
  have hN : IsPoissonRandomMeasure P Prod.snd Λ := hN_id.of_identDistrib measurable_snd
    ⟨aemeasurable_id, measurable_snd.aemeasurable, by rw [Measure.map_id, hmp₂.map_eq]⟩
  have hle_ℱ (s : ℝ≥0) : ℱ₀ s ≤ ℱ s :=
    (ℱ₀.le_ambientNullAugmentation P s).trans ((ℱ₀.ambientNullAugmentation P).le_rightCont s)
  have hm_res {u v : ℝ≥0} :
      Measurable (fun ξ : Measure (ℝ≥0 × X) ↦ ξ.restrict (Set.Ioc u v ×ˢ Set.univ)) :=
    measurable_restrict_set (measurableSet_Ioc.prod MeasurableSet.univ)
  have hm_coord (k : κ) (v : ℝ≥0) : Measurable (multiWienerCoord k v) :=
    (adapted_multiWienerCoord k v).mono ((multiWienerFiltration κ).le v) le_rfl
  have hlaug {m : MeasurableSpace (DriverSpace κ X)} {u : ℝ≥0} (h0 : Indep m (ℱ₀ u) P) :
      Indep m ((ℱ₀.ambientNullAugmentation P) u) P := by
    refine indep_of_indep_of_le_right h0.eventuallyMeasurableSpace_right ?_
    rw [Filtration.ambientNullAugmentation_apply, Filtration.nullAugment_apply]; exact inf_le_right
  have hind_joint_raw {u t : ℝ≥0} (hut : u ≤ t) : Indep ((MeasurableSpace.comap
      (fun (ω : DriverSpace κ X) k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k u ω.1)
      inferInstance) ⊔ (MeasurableSpace.comap
        (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc u t ×ˢ Set.univ)) inferInstance))
      ((ℱ₀.ambientNullAugmentation P) u) P := by
    let inc₁ : MultiWienerSpace κ → (κ → ℝ) :=
      fun ω₁ k ↦ multiWienerCoord k t ω₁ - multiWienerCoord k u ω₁
    have hcomap_eq : MeasurableSpace.comap inc₁ inferInstance =
        ⨆ k : κ, MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k u)
          inferInstance := by
      change MeasurableSpace.comap inc₁ (⨆ k : κ, MeasurableSpace.comap (Function.eval k)
        inferInstance) = _; simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]; rfl
    exact hlaug (indep_of_indep_of_le_left (indep_prod_of_indep (P₁ := P₁) (P₂ := P₂)
      (measurable_pi_iff.mpr fun k ↦ (hm_coord k t).sub (hm_coord k u)).comap_le
      ((multiWienerFiltration κ).le u) hm_res.comap_le hm_res.comap_le
      (hcomap_eq ▸ indep_iSup_comap_sub_multiWienerFiltration hut)
      (hN_id.indepFun_restrict (measurableSet_Ioc.prod .univ) (measurableSet_Ioc.prod .univ)
        (Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le le_rfl).symm))))
      (sup_le_sup (by rw [MeasurableSpace.comap_comp]; exact le_rfl)
        (by rw [MeasurableSpace.comap_comp]; exact le_rfl)))
  have hind_B_raw {u t : ℝ≥0} (hut : u ≤ t) : Indep (MeasurableSpace.comap
      (fun (ω : DriverSpace κ X) k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k u ω.1)
      inferInstance) ((ℱ₀.ambientNullAugmentation P) u) P :=
    indep_of_indep_of_le_left (hind_joint_raw hut) le_sup_left
  have hind_N_raw {u t : ℝ≥0} (hut : u ≤ t) : Indep (MeasurableSpace.comap
      (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc u t ×ˢ Set.univ)) inferInstance)
      ((ℱ₀.ambientNullAugmentation P) u) P :=
    indep_of_indep_of_le_left (hind_joint_raw hut) le_sup_right
  refine ⟨hprobP, Filtration.satisfiesStandardHypotheses_rightCont_ambientNullAugmentation ℱ₀ P,
    ?_, fun k ↦ Eventually.of_forall fun ω ↦ continuous_multiWienerCoord k ω.1, hN, ?_, ?_, ?_,
    ?_⟩
  · refine ⟨hprobP, fun k ↦ ⟨fun I ↦
      ((isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal.hasLaw I).comp
        hmp₁.hasLaw⟩, fun k t ↦ (((adapted_multiWienerCoord k t).comp
        (comap_measurable Prod.fst)).mono (Filtration.le_join₂_left (rawWienerFiltr κ X)
        (rawPoissonFiltr κ X) t) le_rfl).mono (hle_ℱ t) le_rfl, fun s t hst ↦ ⟨?_, ?_⟩⟩
    · have hi := @iIndepFun_sub_multiWienerCoord κ _ s t
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢; intro S sets hsets
      have hm_diff (i : κ) : Measurable (fun ω₁ : MultiWienerSpace κ ↦
          multiWienerCoord i t ω₁ - multiWienerCoord i s ω₁) := (hm_coord i t).sub (hm_coord i s)
      rw [show (⋂ i ∈ S, (fun ω : DriverSpace κ X ↦
            multiWienerCoord i t ω.1 - multiWienerCoord i s ω.1) ⁻¹' sets i) = Prod.fst ⁻¹'
          (⋂ i ∈ S, (fun ω₁ ↦ multiWienerCoord i t ω₁ - multiWienerCoord i s ω₁) ⁻¹' sets i) by
          ext ω; simp,
        hmp₁.measure_preimage ((Finset.measurableSet_biInter S fun i hiS ↦
          hm_diff i (hsets i hiS)).nullMeasurableSet), hi S hsets]
      exact Finset.prod_congr rfl fun i hiS ↦
        (hmp₁.measure_preimage ((hm_diff i (hsets i hiS)).nullMeasurableSet)).symm
    · rcases hst.eq_or_lt with rfl | hlt
      · rw [show (fun (ω : DriverSpace κ X) (k : κ) ↦
            multiWienerCoord k s ω.1 - multiWienerCoord k s ω.1) = fun _ _ ↦ 0 by ext; simp,
          MeasurableSpace.comap_const]; exact indep_bot_left _
      · obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hlt
        have hm_inc (v : ℝ≥0) : Measurable (fun (ω : DriverSpace κ X) (k : κ) ↦
            multiWienerCoord k t ω.1 - multiWienerCoord k v ω.1) :=
          measurable_pi_iff.mpr fun k ↦ (((hm_coord k t).sub (hm_coord k v)).comp measurable_fst)
        exact (indep_comap_of_ae_tendsto (ℱ.le s) (fun m ↦ (hm_inc (u m)).aemeasurable)
          (hm_inc s).aemeasurable (fun m ↦ (indep_of_indep_of_le_right (hind_B_raw (hu m).2.le)
            ((ℱ₀.ambientNullAugmentation P).rightCont_le_of_lt (hu m).1)).symm)
          (Eventually.of_forall fun ω ↦ tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.sub
            (((continuous_multiWienerCoord k ω.1).continuousAt).tendsto.comp hlim))).symm
  · intro s A hA hAsub
    rw [show (fun ω : DriverSpace κ X ↦ ω.2 A) = (fun ξ : Measure (ℝ≥0 × X) ↦ ξ A) ∘
        (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc 0 s ×ˢ Set.univ)) by
      ext ω; simp [Measure.restrict_apply hA, Set.inter_eq_self_of_subset_left hAsub]]
    exact ((Measure.measurable_coe hA).comp (((comap_measurable _).comp
      (comap_measurable Prod.snd)).mono
      (Filtration.le_join₂_right (rawWienerFiltr κ X) (rawPoissonFiltr κ X) s) le_rfl)).mono
      (hle_ℱ s) le_rfl
  · intro s t hst; rcases hst.eq_or_lt with rfl | hlt
    · rw [show (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s s ×ˢ Set.univ)) =
          fun _ ↦ 0 by ext; simp, MeasurableSpace.comap_const]; exact indep_bot_left _
    · rw [Measure.measurableSpace_comap_eq_comap_eval]
      refine indep_comap_pi_of_finset (ℱ.le s) (fun A ↦ (Measure.measurable_coe A.2).comp
        (hm_res.comp measurable_snd)) fun I ↦ ?_
      obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hlt
      let Y (v : ℝ≥0) (ω : DriverSpace κ X) (A : I) : ℝ≥0∞ :=
        (ω.2.restrict (Set.Ioc v t ×ˢ Set.univ)) A.1.1
      have hY_meas (v : ℝ≥0) : Measurable (Y v) := measurable_pi_iff.mpr fun A ↦
        (Measure.measurable_coe A.1.2).comp (hm_res.comp measurable_snd)
      refine (indep_comap_of_ae_tendsto (ℱ.le s) (fun m ↦ (hY_meas (u m)).aemeasurable)
        (hY_meas s).aemeasurable (fun m ↦ (indep_of_indep_of_le_left
          (indep_of_indep_of_le_right (hind_N_raw (hu m).2.le)
            ((ℱ₀.ambientNullAugmentation P).rightCont_le_of_lt (hu m).1))
          (((measurable_pi_iff.mpr fun A : I ↦ Measure.measurable_coe A.1.2).comp
            (comap_measurable _)).comap_le)).symm) ?_).symm
      refine Eventually.of_forall fun ω ↦ tendsto_pi_nhds.mpr fun A ↦ ?_
      simp_rw [show ∀ v, Y v ω A = ω.2 (A.1.1 ∩ (Set.Ioc v t ×ˢ Set.univ)) from
        fun _ ↦ Measure.restrict_apply A.1.2]
      have hiUnion : (⋃ m : ℕ, A.1.1 ∩ (Set.Ioc (u m) t ×ˢ Set.univ)) =
          A.1.1 ∩ (Set.Ioc s t ×ˢ Set.univ) := by
        ext ⟨r, x⟩; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
          Set.mem_univ, and_true]
        exact ⟨fun ⟨m, hrA, hru, hrt⟩ ↦ ⟨hrA, (hu m).1.trans hru, hrt⟩,
          fun ⟨hrA, hrs, hrt⟩ ↦ let ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hrs)).exists
            ⟨m, hrA, hm, hrt⟩⟩
      rw [← hiUnion]
      exact tendsto_measure_iUnion_atTop fun _ _ hij ↦ Set.inter_subset_inter_right _
        (Set.prod_mono (Set.Ioc_subset_Ioc_left (hanti.antitone hij)) Set.Subset.rfl)
  · have hfst_snd : IndepFun (Prod.fst : DriverSpace κ X → MultiWienerSpace κ) Prod.snd P := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
      change P (s ×ˢ t) = P (Prod.fst ⁻¹' s) * P (Prod.snd ⁻¹' t)
      rw [show P (s ×ˢ t) = P₁ s * P₂ t from Measure.prod_prod s t,
        hmp₁.measure_preimage hs.nullMeasurableSet, hmp₂.measure_preimage ht.nullMeasurableSet]
    exact hfst_snd.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply k)) measurable_id
  · intro s t hst; rcases hst.eq_or_lt with rfl | hlt
    · have h1 : (fun (ω : DriverSpace κ X) k ↦
          multiWienerCoord k s ω.1 - multiWienerCoord k s ω.1) = fun _ _ ↦ 0 := by ext; simp
      have h2 : (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s s ×ˢ Set.univ)) =
          fun _ ↦ 0 := by ext; simp
      rw [h1, h2, MeasurableSpace.comap_const, MeasurableSpace.comap_const, sup_idem]
      exact indep_bot_left _
    · have hm_B (v : ℝ≥0) : Measurable (fun (ω : DriverSpace κ X) (k : κ) ↦
          multiWienerCoord k t ω.1 - multiWienerCoord k v ω.1) :=
        measurable_pi_iff.mpr fun k ↦ ((hm_coord k t).sub (hm_coord k v)).comp measurable_fst
      have hN_eval : MeasurableSpace.comap
          (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance =
          MeasurableSpace.comap (fun ω (A : {A : Set (ℝ≥0 × X) // MeasurableSet A}) ↦
            (ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) A.1) MeasurableSpace.pi :=
        Measure.measurableSpace_comap_eq_comap_eval _
      let C_N : Set (Set (DriverSpace κ X)) :=
        {E | ∃ (I : Finset {A : Set (ℝ≥0 × X) // MeasurableSet A})
          (T : Set (I → ℝ≥0∞)), MeasurableSet T ∧
            (fun ω (A : I) ↦ (ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) A.1) ⁻¹' T = E}
      let C_sup : Set (Set (DriverSpace κ X)) :=
        {E | ∃ A B, MeasurableSet[MeasurableSpace.comap (fun (ω : DriverSpace κ X) k ↦
          multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1) inferInstance] A ∧ B ∈ C_N ∧
            E = A ∩ B}
      have hCN_le : ∀ B ∈ C_N, MeasurableSet[MeasurableSpace.comap
          (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance] B := by
        rintro _ ⟨I, T, hT, rfl⟩
        rw [hN_eval]
        refine ⟨(fun f : {A : Set (ℝ≥0 × X) // MeasurableSet A} → ℝ≥0∞ ↦
          fun i : I ↦ f i) ⁻¹' T, ?_, by ext; simp⟩
        exact hT.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
      have hCsup_pi : IsPiSystem C_sup := by
        rintro _ ⟨A₁, _, hA₁, ⟨I₁, T₁, hT₁, rfl⟩, rfl⟩
          _ ⟨A₂, _, hA₂, ⟨I₂, T₂, hT₂, rfl⟩, rfl⟩ _
        classical
        let I := I₁ ∪ I₂
        let T : Set (I → ℝ≥0∞) :=
          (fun f : I → ℝ≥0∞ ↦ fun i : I₁ ↦ f ⟨i.1, Finset.mem_union_left I₂ i.2⟩) ⁻¹' T₁ ∩
          (fun f : I → ℝ≥0∞ ↦ fun i : I₂ ↦ f ⟨i.1, Finset.mem_union_right I₁ i.2⟩) ⁻¹' T₂
        have hT : MeasurableSet T :=
          (hT₁.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)).inter
            (hT₂.preimage (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))
        refine ⟨A₁ ∩ A₂, _, hA₁.inter hA₂, ⟨I, T, hT, rfl⟩, ?_⟩
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, T]; tauto
      have hCsup_gen : (MeasurableSpace.comap (fun (ω : DriverSpace κ X) k ↦
            multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1) inferInstance) ⊔
            (MeasurableSpace.comap (fun ω : DriverSpace κ X ↦
              ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) =
          MeasurableSpace.generateFrom C_sup := by
        refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
        · intro A hA
          exact MeasurableSpace.measurableSet_generateFrom ⟨A, Set.univ, hA,
            ⟨∅, Set.univ, MeasurableSet.univ, by ext; simp⟩, (Set.inter_univ A).symm⟩
        · rw [hN_eval]
          refine MeasurableSpace.comap_le_iff_le_map.mpr ?_
          rw [← generateFrom_squareCylinders]
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨I, S, hS, rfl⟩
          have hmS : MeasurableSet (Set.pi (Set.univ : Set I) (fun i : I ↦ S i.1)) :=
            MeasurableSet.pi (Set.to_countable _) (fun i _ ↦ hS i.1 (by trivial))
          exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, _, .univ,
            ⟨I, Set.pi Set.univ (fun i : I ↦ S i.1), hmS, rfl⟩, by ext ω; simp⟩
        · rintro _ ⟨A, B, hA, hB, rfl⟩
          exact (le_sup_left (a := MeasurableSpace.comap _ _) A hA).inter
            (le_sup_right (b := MeasurableSpace.comap _ _) B (hCN_le B hB))
      refine IndepSets.indep (sup_le (hm_B s).comap_le (hm_res.comp measurable_snd).comap_le)
        (ℱ.le s) hCsup_pi (@MeasurableSpace.isPiSystem_measurableSet _ (ℱ s)) hCsup_gen
        (@MeasurableSpace.generateFrom_measurableSet _ (ℱ s)).symm ?_
      rw [IndepSets_iff]; rintro _ F ⟨A, _, hA, ⟨I, T, hT, rfl⟩, rfl⟩ hF
      rcases hA with ⟨A₀, hA₀, rfl⟩
      have hI_ind : Indep (MeasurableSpace.comap (fun ω : DriverSpace κ X ↦
            (fun k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1,
              fun i : I ↦ (ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) i.1)) inferInstance)
          (ℱ s) P := by
        obtain ⟨u, hanti, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hlt
        let Y (v : ℝ≥0) (ω : DriverSpace κ X) : (κ → ℝ) × (I → ℝ≥0∞) :=
          (fun k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k v ω.1,
            fun i : I ↦ (ω.2.restrict (Set.Ioc v t ×ˢ Set.univ)) i.1)
        have hY_meas (v : ℝ≥0) : Measurable (Y v) :=
          (hm_B v).prodMk (measurable_pi_iff.mpr fun i ↦
            (Measure.measurable_coe i.1.2).comp (hm_res.comp measurable_snd))
        have hY_ind (m : ℕ) : Indep (ℱ s) (MeasurableSpace.comap (Y (u m)) inferInstance) P := by
          have hY_le : MeasurableSpace.comap (Y (u m)) inferInstance ≤
              (MeasurableSpace.comap (fun (ω : DriverSpace κ X) k ↦
                multiWienerCoord k t ω.1 - multiWienerCoord k (u m) ω.1) inferInstance) ⊔
                (MeasurableSpace.comap (fun ω : DriverSpace κ X ↦
                  ω.2.restrict (Set.Ioc (u m) t ×ˢ Set.univ)) inferInstance) := by
            rw [← MeasurableSpace.comap_prodMk (fun (ω : DriverSpace κ X) k ↦
              multiWienerCoord k t ω.1 - multiWienerCoord k (u m) ω.1)
              (fun ω : DriverSpace κ X ↦ ω.2.restrict (Set.Ioc (u m) t ×ˢ Set.univ))]
            exact MeasurableSpace.comap_le_comap_of_eq_comp
              (fun p : (κ → ℝ) × Measure (ℝ≥0 × X) ↦
                (p.1, fun i : I ↦ p.2 i.1.1))
              (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
                (Measure.measurable_coe i.1.2).comp measurable_snd)) rfl
          exact (indep_of_indep_of_le_left
            (indep_of_indep_of_le_right (hind_joint_raw (hu m).2.le)
              ((ℱ₀.ambientNullAugmentation P).rightCont_le_of_lt (hu m).1)) hY_le).symm
        refine (indep_comap_of_ae_tendsto (ℱ.le s) (fun m ↦ (hY_meas (u m)).aemeasurable)
          (hY_meas s).aemeasurable hY_ind ?_).symm
        refine Eventually.of_forall fun ω ↦ Tendsto.prodMk_nhds ?_ ?_
        · exact tendsto_pi_nhds.mpr fun k ↦ tendsto_const_nhds.sub
            (((continuous_multiWienerCoord k ω.1).continuousAt).tendsto.comp hlim)
        · refine tendsto_pi_nhds.mpr fun i ↦ ?_
          simp_rw [show ∀ v, (ω.2.restrict (Set.Ioc v t ×ˢ Set.univ)) i.1.1 =
              ω.2 (i.1.1 ∩ (Set.Ioc v t ×ˢ Set.univ)) from fun _ ↦ Measure.restrict_apply i.1.2]
          have hiUnion : (⋃ m : ℕ, i.1.1 ∩ (Set.Ioc (u m) t ×ˢ Set.univ)) =
              i.1.1 ∩ (Set.Ioc s t ×ˢ Set.univ) := by
            ext ⟨r, x⟩; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
              Set.mem_univ, and_true]
            exact ⟨fun ⟨m, hrA, hru, hrt⟩ ↦ ⟨hrA, (hu m).1.trans hru, hrt⟩,
              fun ⟨hrA, hrs, hrt⟩ ↦ let ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hrs)).exists
                ⟨m, hrA, hm, hrt⟩⟩
          rw [← hiUnion]
          exact tendsto_measure_iUnion_atTop fun _ _ hij ↦ Set.inter_subset_inter_right _
            (Set.prod_mono (Set.Ioc_subset_Ioc_left (hanti.antitone hij)) Set.Subset.rfl)
      have hE_meas : MeasurableSet[MeasurableSpace.comap (fun ω : DriverSpace κ X ↦
            (fun k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1,
              fun i : I ↦ (ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) i.1)) inferInstance]
          ((fun (ω : DriverSpace κ X) k ↦ multiWienerCoord k t ω.1 - multiWienerCoord k s ω.1) ⁻¹'
            A₀ ∩ (fun ω (i : I) ↦ (ω.2.restrict (Set.Ioc s t ×ˢ Set.univ)) i.1) ⁻¹' T) :=
        ⟨A₀ ×ˢ T, hA₀.prod hT, by ext ω; simp⟩
      exact (Indep_iff _ _ P).mp hI_ind _ F hE_meas hF
/-- Concrete joint inhabitation of `HasMultiAgentDrivers`. -/
theorem exists_hasMultiAgentDrivers.{u} (n : ℕ) {E : Type u} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × E)), HasMultiAgentDrivers P ℱ B N ν :=
  ⟨DriverSpace (Option (Fin (n + 1))) E, inferInstance, driverMeasure _ ν, driverFiltration _ ν,
    fun k t ω ↦ multiWienerCoord k t ω.1, Prod.snd,
    (hasMultiAgentDrivers_iff _ _ _ _ _).mpr (canonical_joint_drivers (Option (Fin (n + 1))) ν)⟩
/-- Concrete joint inhabitation of `HasMeanFieldDrivers`. -/
theorem exists_hasMeanFieldDrivers.{u, v} {Ec : Type u} {Ei : Type v} [MeasurableSpace Ec]
    [MeasurableSpace Ei] (ν : Measure (Ec × Ei)) [SigmaFinite ν] :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Bool → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × (Ec × Ei))), HasMeanFieldDrivers P ℱ B N ν :=
  ⟨DriverSpace Bool (Ec × Ei), inferInstance, driverMeasure Bool ν, driverFiltration Bool ν,
    fun k t ω ↦ multiWienerCoord k t ω.1, Prod.snd,
    (hasMeanFieldDrivers_iff _ _ _ _ _).mpr (canonical_joint_drivers Bool ν)⟩
end ConcreteJointDrivers
end Papers.arxiv_2503_16039
end
