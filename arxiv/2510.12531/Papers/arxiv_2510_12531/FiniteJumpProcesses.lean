module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import PaperLib.Probability.GeneratingFunction.Laurent.Multivariate
public import Papers.arxiv_2510_12531.SkellamProcesses
public import TauCeti.Probability.Independence.Process.HasIndepIncrements

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.LeftRight
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Finite-Jump Integer Vector Point Processes

Core multivariate infinitesimal-jump ODE machinery for $\mathbb{Z}^\iota$-valued
independent-increment processes (`Section 2.1`, Cinque and Orsingher, *Interacting point
processes*, `arXiv:2510.12531`):
- complex torus Laurent PGFs of Poisson and Skellam measures (`poissonMeasure_complexPGF`,
  `skellamMeasure_complexLaurentPGF`);
- forward ODE derivation of the joint complex Laurent PGF directly from infinitesimal jump and stay
  rates (`mvComplexLaurentPGF_of_infinitesimal_jumps`);
- converse infinitesimal jump rates for finite linear combinations of independent non-homogeneous
  Poisson processes (`infinitesimal_jumps_of_iIndepFun_poisson`);
- finite-dimensional and marginal equality in law via `HasIndepIncrements`
  (`identDistrib_finset_of_hasIndepIncrements_init`,
  `identDistrib_eval_of_hasIndepIncrements_init`) and block-independence helpers
  (`iIndepFun_fin_of_disjoint_blocks`).

## Source correspondence

- Infinitesimal transition framework supporting Section 2.1 (`arXiv:2510.12531`), lines 370–452.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

lemma poissonMeasure_complexPGF (r : ℝ≥0) (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  have hint : Integrable (fun n : ℕ ↦ z ^ n) (poissonMeasure r) :=
    (integrable_pow_poissonMeasure_real r ‖z‖).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by simp [norm_pow])
  have hsum : HasSum (fun n : ℕ ↦ (poissonMeasure r).real {n} • z ^ n)
      (Complex.exp ((r : ℂ) * (z - 1))) := by
    have hexp : HasSum (fun n : ℕ ↦ ((r : ℂ) * z) ^ n / (n.factorial : ℂ))
        (Complex.exp ((r : ℂ) * z)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)
    have hmul := hexp.mul_left (Complex.exp (-(r : ℂ)))
    rw [← Complex.exp_add, show -(r : ℂ) + (r : ℂ) * z = (r : ℂ) * (z - 1) by ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    rw [poissonMeasure_real_singleton, Complex.real_smul]; push_cast; rw [mul_pow]; ring
  rw [integral_countable hint, hsum.tsum_eq]

lemma skellamMeasure_complexLaurentPGF (r₁ r₂ : ℝ≥0) {z : ℂ} (hz : z ≠ 0) :
    complexLaurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂) z =
      Complex.exp ((r₁ : ℂ) * (z - 1) + (r₂ : ℂ) * (z⁻¹ - 1)) := by
  rw [complexLaurentPGF_apply]
  simp only [id_eq]
  rw [TauCeti.Probability.skellamMeasure_def,
    integral_map .of_discrete Measurable.of_discrete.aestronglyMeasurable]
  have hfun : (fun p : ℕ × ℕ ↦ z ^ ((p.1 : ℤ) - (p.2 : ℤ))) =
      fun p : ℕ × ℕ ↦ z ^ p.1 * (z⁻¹) ^ p.2 := by
    ext p; rw [sub_eq_add_neg, zpow_add₀ hz, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
  rw [hfun, integral_prod_mul (fun n : ℕ ↦ z ^ n) (fun m : ℕ ↦ (z⁻¹) ^ m),
    poissonMeasure_complexPGF r₁ z, poissonMeasure_complexPGF r₂ z⁻¹, ← Complex.exp_add]

lemma complex_zpow_sum {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℤ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

lemma hasDerivWithinAt_ofReal_complex {f : ℝ → ℝ} {d : ℝ} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f d s x) :
    HasDerivWithinAt (fun t ↦ (f t : ℂ)) (d : ℂ) s x :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hf).congr_deriv (by simp)

lemma hasDerivWithinAt_zero_of_norm_le_two {R : ℝ → ℂ} {g : ℝ → ℝ}
    (hR0 : R 0 = 0) (hg0 : g 0 = 0) (hle : ∀ δ ≥ 0, ‖R δ‖ ≤ 2 * g δ)
    (hg : HasDerivWithinAt g 0 (Ici 0) 0) :
    HasDerivWithinAt R 0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hg ⊢
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg2 : Tendsto (fun δ ↦ 2 * slope g 0 δ) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) := by
    simpa using hg.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hg2
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδpos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ.2)
  rw [slope_def_module, slope_def_field, hR0, hg0, sub_zero, sub_zero, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hδpos, div_eq_inv_mul]
  linarith [mul_le_mul_of_nonneg_left (hle δ hδ.1) (inv_nonneg.mpr hδpos.le)]

lemma indepFun_eval_sub_of_hasIndepIncrements {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    {P : Measure Ω} {X : ℝ → Ω → E} {x₀ : E} (h0 : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hii : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (X s) (fun ω ↦ X t ω - X s ω) P := by
  let u : Fin 3 → ℝ≥0 := fun
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ⟨s, hs⟩
    | ⟨2, _⟩ => ⟨t, hs.trans hst⟩
  have hu : Monotone u := fun i j hij ↦ by
    change (u i).1 ≤ (u j).1; fin_cases i <;> fin_cases j <;> simp [u] at hij ⊢ <;> linarith
  have hind := (hii 2 u hu).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hshift : IndepFun (fun ω ↦ x₀ + (X s ω - X 0 ω)) (fun ω ↦ X t ω - X s ω) P :=
    hind.comp (measurable_const.add measurable_id) measurable_id
  refine hshift.congr ?_ EventuallyEq.rfl
  filter_upwards [h0] with ω hω; simp [hω]

theorem mvComplexLaurentPGF_of_infinitesimal_jumps {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → (ι → ℤ)} {x₀ : ι → ℤ} {J : Finset (ι → ℤ)} {r : (ι → ℤ) → ℝ → ℝ}
    (h0J : (0 : ι → ℤ) ∉ J) (hcont : ∀ v ∈ J, ContinuousOn (r v) (Ici 0))
    (hmX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x₀)
    (hii : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hleft : ∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | X t ω ≠ X s ω}) (𝓝[<] t) (𝓝 0))
    (hjump : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ v ∈ J,
      HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω - X t ω = v}) (r v t) (Ici 0) 0)
    (hstay : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω = X t ω}) (-∑ v ∈ J, r v t) (Ici 0) 0)
    {z : ι → ℂ} (hz : ∀ i : ι, ‖z i‖ = 1) :
    (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      mvComplexLaurentPGF (fun ω ↦ X t ω - X s ω) P z =
        Complex.exp (-∑ v ∈ J, (cumulativeRate (r v) s t : ℂ) * (1 - ∏ i : ι, z i ^ (v i)))) ∧
    (∀ ⦃t : ℝ⦄, 0 ≤ t →
      mvComplexLaurentPGF (X t) P z =
        (∏ i : ι, z i ^ (x₀ i)) * Complex.exp (-∑ v ∈ J,
          (cumulativeRate (r v) 0 t : ℂ) * (1 - ∏ i : ι, z i ^ (v i)))) := by
  classical
  have hz_ne : ∀ i : ι, z i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (by rw [hz i]; exact one_ne_zero)
  let φ : (ι → ℤ) → ℂ := fun k ↦ ∏ i : ι, z i ^ (k i)
  have hφ_zero : φ 0 = 1 := by simp [φ]
  have hφ_add : ∀ a b : ι → ℤ, φ (a + b) = φ a * φ b := fun a b ↦ by
    simp only [φ, Pi.add_apply, zpow_add₀ (hz_ne _), Finset.prod_mul_distrib]
  have hφ_norm : ∀ k : ι → ℤ, ‖φ k‖ = 1 := fun k ↦ by simp [φ, norm_prod, norm_zpow, hz]
  let G : ℝ → ℂ := fun t ↦ mvComplexLaurentPGF (X t) P z
  let H : ℝ → ℝ → ℂ := fun t δ ↦ mvComplexLaurentPGF (fun ω ↦ X (t + δ) ω - X t ω) P z
  have hG_mul : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      G t = G s * mvComplexLaurentPGF (fun ω ↦ X t ω - X s ω) P z := by
    intro s t hs hst
    have hind_φ : IndepFun (fun ω ↦ φ (X s ω)) (fun ω ↦ φ (X t ω - X s ω)) P :=
      (indepFun_eval_sub_of_hasIndepIncrements hX0 hii hs hst).comp
        (Measurable.of_discrete (f := φ)) (Measurable.of_discrete (f := φ))
    have hcongr : ∀ ω, φ (X t ω) = φ (X s ω) * φ (X t ω - X s ω) := fun ω ↦ by
      rw [← hφ_add, add_sub_cancel]
    change (∫ ω, φ (X t ω) ∂P) = (∫ ω, φ (X s ω) ∂P) * ∫ ω, φ (X t ω - X s ω) ∂P
    simp_rw [hcongr]
    exact hind_φ.integral_fun_mul_eq_mul_integral
      ((Measurable.of_discrete (f := φ)).comp (hmX hs)).aestronglyMeasurable
      ((Measurable.of_discrete (f := φ)).comp
        ((hmX (hs.trans hst)).sub (hmX hs))).aestronglyMeasurable
  have hH_deriv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (H t) (∑ v ∈ J, (r v t : ℂ) * (φ v - 1)) (Ici 0) 0 := by
    intro t ht
    let pOther : ℝ → ℝ := fun δ ↦
      P.real {ω | X (t + δ) ω - X t ω ≠ 0 ∧ X (t + δ) ω - X t ω ∉ J}
    have hpOther_eq : ∀ δ ≥ 0, pOther δ = 1 - P.real {ω | X (t + δ) ω = X t ω} -
        ∑ v ∈ J, P.real {ω | X (t + δ) ω - X t ω = v} := by
      intro δ hδ
      let Δ : Ω → ι → ℤ := fun ω ↦ X (t + δ) ω - X t ω
      have hmΔ : Measurable Δ := (hmX (by linarith)).sub (hmX ht)
      let A0 : Set Ω := Δ ⁻¹' {0}
      let Av : (ι → ℤ) → Set Ω := fun v ↦ Δ ⁻¹' {v}
      have hdisj_J : Set.Pairwise (↑J : Set (ι → ℤ)) (fun u v ↦ Disjoint (Av u) (Av v)) :=
        fun u _ v _ huv ↦ Set.disjoint_left.mpr fun ω (hu : Δ ω = u) (hv : Δ ω = v) ↦
          huv (hu.symm.trans hv)
      have hdisj_0 : Disjoint A0 (⋃ v ∈ J, Av v) :=
        Set.disjoint_left.mpr fun ω (h0 : Δ ω = 0) hv ↦ by
          rcases Set.mem_iUnion₂.mp hv with ⟨v, hvJ, hv' : Δ ω = v⟩
          exact h0J ((hv'.symm.trans h0) ▸ hvJ)
      have hmA0 : MeasurableSet A0 := hmΔ (measurableSet_singleton 0)
      have hmAv : ∀ v, MeasurableSet (Av v) := fun v ↦ hmΔ (measurableSet_singleton v)
      have hmU : MeasurableSet (⋃ v ∈ J, Av v) := J.measurableSet_biUnion fun v _ ↦ hmAv v
      have hcompl : {ω | Δ ω ≠ 0 ∧ Δ ω ∉ J} = (A0 ∪ ⋃ v ∈ J, Av v)ᶜ := by ext ω; simp [A0, Av]
      have hA0_rw : {ω | X (t + δ) ω = X t ω} = A0 := by ext ω; simp [A0, Δ, sub_eq_zero]
      have hAv_rw : ∀ v, Av v = {ω | X (t + δ) ω - X t ω = v} := fun _ ↦ rfl
      change P.real {ω | Δ ω ≠ 0 ∧ Δ ω ∉ J} = _
      rw [hcompl, measureReal_compl (hmA0.union hmU), probReal_univ,
        measureReal_union hdisj_0 hmU (measure_ne_top P _) (measure_ne_top P _),
        measureReal_biUnion_finset hdisj_J (fun v _ ↦ hmAv v), hA0_rw]
      simp_rw [hAv_rw]; ring
    have hpOther0 : pOther 0 = 0 := by
      have hempty : {ω : Ω | X (t + 0) ω - X t ω ≠ 0 ∧ X (t + 0) ω - X t ω ∉ J} = ∅ := by
        ext ω; simp
      dsimp [pOther]; rw [hempty, measureReal_empty]
    have hpOther_d : HasDerivWithinAt pOther 0 (Ici 0) 0 := by
      have h1 := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub (hstay ht)).sub
        (HasDerivWithinAt.fun_sum fun v hv ↦ hjump ht v hv)
      refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ); exact hpOther_eq δ hδ
    let R : ℝ → ℂ := fun δ ↦
      ∫ ω in {ω | X (t + δ) ω - X t ω ≠ 0 ∧ X (t + δ) ω - X t ω ∉ J},
        (φ (X (t + δ) ω - X t ω) - 1) ∂P
    have hR0 : R 0 = 0 := by
      have hempty : {ω : Ω | X (t + 0) ω - X t ω ≠ 0 ∧ X (t + 0) ω - X t ω ∉ J} = ∅ := by
        ext ω; simp
      dsimp [R]; rw [hempty, Measure.restrict_empty, integral_zero_measure]
    have hR_le : ∀ δ ≥ 0, ‖R δ‖ ≤ 2 * pOther δ := fun δ _ ↦ by
      have hb : ∀ ω, ‖φ (X (t + δ) ω - X t ω) - 1‖ ≤ (2 : ℝ) := fun ω ↦
        calc ‖φ (X (t + δ) ω - X t ω) - 1‖
            ≤ ‖φ (X (t + δ) ω - X t ω)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hφ_norm, norm_one]; norm_num
      simpa [R, pOther] using norm_setIntegral_le_of_norm_le_const (μ := P)
        (s := {ω | X (t + δ) ω - X t ω ≠ 0 ∧ X (t + δ) ω - X t ω ∉ J}) (C := 2)
        (measure_lt_top P _) fun ω _ ↦ hb ω
    have hR_d : HasDerivWithinAt R 0 (Ici 0) 0 :=
      hasDerivWithinAt_zero_of_norm_le_two hR0 hpOther0 hR_le hpOther_d
    have hsum_d : HasDerivWithinAt
        (fun δ ↦ (1 : ℂ) +
          ∑ v ∈ J, (P.real {ω | X (t + δ) ω - X t ω = v} : ℂ) * (φ v - 1) + R δ)
        (∑ v ∈ J, (r v t : ℂ) * (φ v - 1)) (Ici 0) 0 := by
      have hj := HasDerivWithinAt.fun_sum (u := J) fun v hv ↦
        (hasDerivWithinAt_ofReal_complex (hjump ht v hv)).mul_const (φ v - 1)
      exact (((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℂ)).add hj).add hR_d).congr_deriv
        (by simp)
    refine hsum_d.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 ≤ δ)
    let Δ : Ω → ι → ℤ := fun ω ↦ X (t + δ) ω - X t ω
    have hmΔ : Measurable Δ := (hmX (by linarith)).sub (hmX ht)
    have hint : Integrable (fun ω ↦ φ (Δ ω) - 1) P :=
      (integrable_const (2 : ℝ)).mono'
        ((Measurable.of_discrete (f := fun k ↦ φ k - 1)).comp hmΔ).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          calc ‖φ (Δ ω) - 1‖ ≤ ‖φ (Δ ω)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [hφ_norm, norm_one]; norm_num)
    let A0 : Set Ω := {ω | Δ ω = 0}
    let Av : (ι → ℤ) → Set Ω := fun v ↦ {ω | Δ ω = v}
    let S : Set Ω := {ω | Δ ω ≠ 0 ∧ Δ ω ∉ J}
    have hmA0 : MeasurableSet A0 := hmΔ (measurableSet_singleton 0)
    have hmAv : ∀ v, MeasurableSet (Av v) := fun v ↦ hmΔ (measurableSet_singleton v)
    have hmU : MeasurableSet (⋃ v ∈ J, Av v) := J.measurableSet_biUnion fun v _ ↦ hmAv v
    have hmS : MeasurableSet S := by
      rw [show S = (A0 ∪ ⋃ v ∈ J, Av v)ᶜ by ext ω; simp [S, A0, Av]]
      exact (hmA0.union hmU).compl
    have hdisj_J : Set.Pairwise (↑J : Set (ι → ℤ)) (fun u v ↦ Disjoint (Av u) (Av v)) :=
      fun u _ v _ huv ↦ Set.disjoint_left.mpr fun ω (hu : Δ ω = u) (hv : Δ ω = v) ↦
        huv (hu.symm.trans hv)
    have hdisj_0 : Disjoint A0 (⋃ v ∈ J, Av v) :=
      Set.disjoint_left.mpr fun ω (h0 : Δ ω = 0) hv ↦ by
        rcases Set.mem_iUnion₂.mp hv with ⟨v, hvJ, hv' : Δ ω = v⟩
        exact h0J ((hv'.symm.trans h0) ▸ hvJ)
    have hdisj_S : Disjoint (A0 ∪ ⋃ v ∈ J, Av v) S :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        rcases h1 with h0 | hv
        · exact h2.1 h0
        · rcases Set.mem_iUnion₂.mp hv with ⟨v, hvJ, rfl⟩; exact h2.2 hvJ
    have huniv : (A0 ∪ ⋃ v ∈ J, Av v) ∪ S = Set.univ := by
      ext ω; simp only [mem_union, mem_iUnion, mem_univ, iff_true, A0, Av, S, mem_ofPred_eq]
      by_cases h0 : Δ ω = 0
      · exact Or.inl (Or.inl h0)
      · exact if hJ : Δ ω ∈ J then Or.inl (Or.inr ⟨Δ ω, hJ, rfl⟩) else Or.inr ⟨h0, hJ⟩
    have hint_diff : (∫ ω, (φ (Δ ω) - 1) ∂P) =
        ∑ v ∈ J, (P.real (Av v) : ℂ) * (φ v - 1) + R δ := by
      rw [← setIntegral_univ, ← huniv,
        setIntegral_union hdisj_S hmS hint.integrableOn hint.integrableOn,
        setIntegral_union hdisj_0 hmU hint.integrableOn hint.integrableOn,
        integral_biUnion_finset J (fun v _ ↦ hmAv v) hdisj_J fun v _ ↦ hint.integrableOn]
      have h0_int : ∫ ω in A0, (φ (Δ ω) - 1) ∂P = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun ω (hω : Δ ω = 0) ↦ by simp [hω, hφ_zero]
      have hv_int : ∀ v ∈ J, ∫ ω in Av v, (φ (Δ ω) - 1) ∂P =
          (P.real (Av v) : ℂ) * (φ v - 1) := fun v _ ↦ by
        have hcongr : EqOn (fun ω ↦ φ (Δ ω) - 1) (fun _ ↦ φ v - 1) (Av v) :=
          fun ω (hω : Δ ω = v) ↦ by simp [hω]
        rw [setIntegral_congr_fun (hmAv v) hcongr, setIntegral_const, Complex.real_smul]
      rw [h0_int, zero_add, Finset.sum_congr rfl hv_int]
    have hH_sub : H t δ - 1 = ∫ ω, (φ (Δ ω) - 1) ∂P := by
      have hint_φ : Integrable (fun ω ↦ φ (Δ ω)) P :=
        integrable_prod_zpow_complex_of_norm_eq_one hmΔ.aemeasurable hz
      rw [integral_sub hint_φ (integrable_const (1 : ℂ)), integral_const, probReal_univ, one_smul]
      rfl
    linear_combination hH_sub.trans hint_diff
  have hG_deriv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt G (G t * ∑ v ∈ J, (r v t : ℂ) * (φ v - 1)) (Ici t) t := by
    intro t ht
    have h0 : HasDerivWithinAt (H t) (∑ v ∈ J, (r v t : ℂ) * (φ v - 1)) (Ici 0) (t - t) := by
      rw [sub_self]; exact hH_deriv ht
    have hH_t : HasDerivWithinAt (fun τ ↦ H t (τ - t))
        (∑ v ∈ J, (r v t : ℂ) * (φ v - 1)) (Ici t) t :=
      (HasDerivWithinAt.scomp (h := fun τ ↦ τ - t) t h0
        ((hasDerivWithinAt_id t (Ici t)).sub_const t)
        (fun τ (hτ : t ≤ τ) ↦ sub_nonneg.mpr hτ)).congr_deriv (one_smul ℝ _)
    refine (hH_t.const_mul (G t)).congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : t ≤ τ)
    dsimp only [H]; rw [show t + (τ - t) = τ by ring]; exact hG_mul ht hτ
  have hG_cont : ContinuousOn G (Ici 0) := by
    intro t (ht : 0 ≤ t)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact (hG_deriv le_rfl).continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      rw [continuousAt_iff_continuous_left'_right']
      refine ⟨?_, (hG_deriv ht).continuousWithinAt.mono Ioi_subset_Ici_self⟩
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h2 : Tendsto (fun s ↦ 2 * P.real {ω | X t ω ≠ X s ω}) (𝓝[<] t) (𝓝 0) := by
        simpa using (hleft hpos).const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hst hs0
      have hs_nn : 0 ≤ s := le_of_lt hs0
      have hint_s : Integrable (fun ω ↦ φ (X s ω)) P :=
        integrable_prod_zpow_complex_of_norm_eq_one (hmX hs_nn).aemeasurable hz
      have hint_t : Integrable (fun ω ↦ φ (X t ω)) P :=
        integrable_prod_zpow_complex_of_norm_eq_one (hmX ht).aemeasurable hz
      change ‖G s - G t‖ ≤ _
      have hsub : G s - G t = ∫ ω in {ω | X t ω ≠ X s ω}, (φ (X s ω) - φ (X t ω)) ∂P := by
        have h1 : G s - G t = ∫ ω, (φ (X s ω) - φ (X t ω)) ∂P := (integral_sub hint_s hint_t).symm
        have hmEq : MeasurableSet {ω | X t ω = X s ω} := by
          rw [show {ω | X t ω = X s ω} = (fun ω ↦ X t ω - X s ω) ⁻¹' {0} by
            ext ω; simp [sub_eq_zero]]
          exact ((hmX ht).sub (hmX hs_nn)) (measurableSet_singleton 0)
        have hdiff_int : Integrable (fun ω ↦ φ (X s ω) - φ (X t ω)) P := hint_s.sub hint_t
        rw [h1, ← setIntegral_univ,
          ← Set.union_compl_self {ω | X t ω = X s ω},
          setIntegral_union disjoint_compl_right hmEq.compl
            hdiff_int.integrableOn hdiff_int.integrableOn,
          setIntegral_eq_zero_of_forall_eq_zero fun ω (hω : X t ω = X s ω) ↦ by simp [hω], zero_add]
        rfl
      rw [hsub]
      simpa using norm_setIntegral_le_of_norm_le_const (μ := P)
        (s := {ω | X t ω ≠ X s ω}) (C := 2) (measure_lt_top P _) fun ω _ ↦
        calc ‖φ (X s ω) - φ (X t ω)‖ ≤ ‖φ (X s ω)‖ + ‖φ (X t ω)‖ := norm_sub_le _ _
          _ = 2 := by rw [hφ_norm, hφ_norm]; norm_num
  let E : ℝ → ℂ := fun t ↦ Complex.exp (∑ v ∈ J, (cumulativeRate (r v) 0 t : ℂ) * (1 - φ v))
  have hE_cont : ContinuousOn E (Ici 0) :=
    Complex.continuous_exp.comp_continuousOn <| continuousOn_finsetSum J fun v hv ↦
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_cumulativeRate fun t _ ↦
          integrableOn_Ioc_of_continuousOn_Ici (hcont v hv) t)).mul continuousOn_const
  have hE_deriv : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt E (E t * ∑ v ∈ J, (r v t : ℂ) * (1 - φ v)) (Ici t) t := fun t ht ↦
    (HasDerivWithinAt.fun_sum fun v hv ↦
      (hasDerivWithinAt_ofReal_complex
        (hasDerivWithinAt_cumulativeRate (hcont v hv) ht)).mul_const (1 - φ v)).cexp
  have hG_formula : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      G t = φ x₀ * Complex.exp (-∑ v ∈ J, (cumulativeRate (r v) 0 t : ℂ) * (1 - φ v)) := by
    intro t ht
    have hconst := eq_const_of_hasDerivWithinAt_Ici_zero_complex (f := fun τ ↦ G τ * E τ) ht
      ((hG_cont.mono Icc_subset_Ici_self).mul (hE_cont.mono Icc_subset_Ici_self)) fun τ hτ ↦ by
        refine ((hG_deriv hτ.1).mul (hE_deriv hτ.1)).congr_deriv ?_
        rw [show (∑ v ∈ J, (r v τ : ℂ) * (1 - φ v)) = -∑ v ∈ J, (r v τ : ℂ) * (φ v - 1) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        ring
    have hG0 : G 0 = φ x₀ := by
      change (∫ ω, φ (X 0 ω) ∂P) = φ x₀
      rw [integral_congr_ae (hX0.mono fun ω hω ↦ by rw [hω]), integral_const, probReal_univ,
        one_smul]
    have hE0 : E 0 = 1 := by simp [E]
    have hGE : G t * E t = φ x₀ := by rw [hconst, hG0, hE0, mul_one]
    have h1 := congrArg (· * Complex.exp (-∑ v ∈ J, (cumulativeRate (r v) 0 t : ℂ) * (1 - φ v))) hGE
    dsimp only [E] at h1
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] at h1
    exact h1
  refine ⟨?_, hG_formula⟩
  intro s t hs hst
  have hmul := hG_mul hs hst
  rw [hG_formula (hs.trans hst), hG_formula hs] at hmul
  have hGs_ne : φ x₀ * Complex.exp (-∑ v ∈ J, (cumulativeRate (r v) 0 s : ℂ) * (1 - φ v)) ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp (by rw [hφ_norm]; exact one_ne_zero)) (Complex.exp_ne_zero _)
  have hsplit : (-∑ v ∈ J, (cumulativeRate (r v) 0 t : ℂ) * (1 - φ v)) =
      (-∑ v ∈ J, (cumulativeRate (r v) 0 s : ℂ) * (1 - φ v)) +
        (-∑ v ∈ J, (cumulativeRate (r v) s t : ℂ) * (1 - φ v)) := by
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [← cumulativeRate_add hs hst (integrableOn_Ioc_of_continuousOn_Ici (hcont v hv) t)]
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← mul_assoc] at hmul
  exact (mul_right_inj' hGs_ne).mp hmul.symm

theorem infinitesimal_jumps_of_iIndepFun_poisson {Ω κ ι : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : κ → ℝ → Ω → ℕ} {ρ : κ → ℝ → ℝ} (step : κ → (ι → ℤ)) (x₀ : ι → ℤ)
    (hstep : ∀ c : κ, step c ≠ 0) (hρ_nn : ∀ c : κ, ∀ r ≥ 0, 0 ≤ ρ c r)
    (hρ_cont : ∀ c : κ, ContinuousOn (ρ c) (Ici 0))
    (hM : ∀ c : κ, IsNonhomogeneousPoissonProcess P (M c) (ρ c))
    (hind : iIndepFun (fun (c : κ) ω (t : ℝ≥0) ↦ M c t ω) P) :
    let X : ℝ → Ω → (ι → ℤ) := fun t ω i ↦ x₀ i + ∑ c : κ, (M c t ω : ℤ) * step c i
    (∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) ∧
      (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
      HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P ∧
      (∀ ⦃t : ℝ⦄, 0 < t → Tendsto (fun s ↦ P.real {ω | X t ω ≠ X s ω}) (𝓝[<] t) (𝓝 0)) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ v : ι → ℤ, v ≠ 0 →
        HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω - X t ω = v})
          (∑ c : κ, if step c = v then ρ c t else 0) (Ici 0) 0) ∧
      (∀ ⦃t : ℝ⦄, 0 ≤ t →
        HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω = X t ω})
          (-∑ c : κ, ρ c t) (Ici 0) 0) := by
  classical
  intro X
  have hρ_int : ∀ c : κ, ∀ t ≥ 0, IntegrableOn (ρ c) (Ioc 0 t) := fun c t _ ↦
    integrableOn_Ioc_of_continuousOn_Ici (hρ_cont c) t
  have hmX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t) := fun t ht ↦
    measurable_pi_iff.mpr fun i ↦ measurable_const.add
      (Finset.measurable_sum Finset.univ fun c _ ↦
        (Measurable.of_discrete.comp ((hM c).measurable_eval ht)).mul measurable_const)
  have hderiv_at : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      (∀ v : ι → ℤ, v ≠ 0 →
        HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω - X t ω = v})
          (∑ c : κ, if step c = v then ρ c t else 0) (Ici 0) 0) ∧
      HasDerivWithinAt (fun δ ↦ P.real {ω | X (t + δ) ω = X t ω}) (-∑ c : κ, ρ c t) (Ici 0) 0 := by
    intro t ht
    let q : κ → ℝ → ℝ := fun c δ ↦ cumulativeRate (ρ c) t (t + δ)
    have hq0 : ∀ c, q c 0 = 0 := fun c ↦ by simp [q]
    have hq_nn : ∀ c δ, 0 ≤ δ → 0 ≤ q c δ := fun c δ _ ↦
      cumulativeRate_nonneg_of_nonnegOn (hρ_nn c) ht (t + δ)
    have hq_d : ∀ c, HasDerivWithinAt (q c) (ρ c t) (Ici 0) 0 := fun c ↦
      hasDerivWithinAt_cumulativeRate_add (hρ_cont c) ht
    let Q : ℝ → ℝ := fun δ ↦ ∑ c : κ, q c δ
    have hQ0 : Q 0 = 0 := by simp [Q, hq0]
    have hQ_d : HasDerivWithinAt Q (∑ c : κ, ρ c t) (Ici 0) 0 :=
      HasDerivWithinAt.fun_sum fun c _ ↦ hq_d c
    have hexp_d : HasDerivWithinAt (fun δ ↦ Real.exp (-Q δ)) (-(∑ c : κ, ρ c t)) (Ici 0) 0 := by
      simpa [hQ0] using hQ_d.neg.exp
    have hF_d : HasDerivWithinAt (fun δ ↦ 1 - (1 + Q δ) * Real.exp (-Q δ)) 0 (Ici 0) 0 := by
      have h1Q := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).add hQ_d).congr_deriv
        (zero_add _)
      exact ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ)).sub (h1Q.mul hexp_d)).congr_deriv
        (by simp [hQ0])
    let E0 : ℝ → Set Ω := fun δ ↦ {ω | ∀ c, M c (t + δ) ω - M c t ω = 0}
    let Ec : ℝ → κ → Set Ω := fun δ c₀ ↦
      {ω | ∀ c, M c (t + δ) ω - M c t ω = if c = c₀ then 1 else 0}
    let F : ℝ → Set Ω := fun δ ↦ (E0 δ ∪ ⋃ c₀ : κ, Ec δ c₀)ᶜ
    have hmE0 : ∀ δ ≥ 0, MeasurableSet (E0 δ) := fun δ _ ↦ by
      rw [show E0 δ = ⋂ c : κ, (fun ω ↦ M c (t + δ) ω - M c t ω) ⁻¹' {0} by ext ω; simp [E0]]
      exact MeasurableSet.iInter fun c ↦
        (((hM c).measurable_eval (by linarith)).sub ((hM c).measurable_eval ht))
          (measurableSet_singleton 0)
    have hmEc : ∀ δ ≥ 0, ∀ c₀, MeasurableSet (Ec δ c₀) := fun δ _ c₀ ↦ by
      rw [show Ec δ c₀ = ⋂ c : κ,
          (fun ω ↦ M c (t + δ) ω - M c t ω) ⁻¹' {if c = c₀ then 1 else 0} by ext ω; simp [Ec]]
      exact MeasurableSet.iInter fun c ↦
        (((hM c).measurable_eval (by linarith)).sub ((hM c).measurable_eval ht))
          (measurableSet_singleton _)
    have hdisj_c : ∀ δ, Pairwise fun a b ↦ Disjoint (Ec δ a) (Ec δ b) := fun δ a b hab ↦
      Set.disjoint_left.mpr fun ω (ha : ∀ _, _) (hb : ∀ _, _) ↦ by
        have := (ha a).symm.trans (hb a); simp [hab] at this
    have hdisj_0 : ∀ δ, Disjoint (E0 δ) (⋃ c₀, Ec δ c₀) := fun δ ↦
      Set.disjoint_left.mpr fun ω (h0 : ∀ _, _) h1 ↦ by
        rcases Set.mem_iUnion.mp h1 with ⟨c₀, hc₀ : ∀ _, _⟩
        have := (h0 c₀).symm.trans (hc₀ c₀); simp at this
    have hprob_inc : ∀ δ ≥ 0, ∀ k : κ → ℕ,
        P.real {ω | ∀ c : κ, M c (t + δ) ω - M c t ω = k c} =
          ∏ c : κ, (poissonMeasure (q c δ).toNNReal).real {k c} := by
      intro δ hδ k
      let t₁ : ℝ≥0 := ⟨t, ht⟩
      let t₂ : ℝ≥0 := ⟨t + δ, by linarith⟩
      have hind_sub : iIndepFun (fun (c : κ) ω ↦ M c (t + δ) ω - M c t ω) P :=
        hind.comp (fun _ f ↦ f t₂ - f t₁) fun _ ↦
          (measurable_pi_apply t₂).sub (measurable_pi_apply t₁)
      rw [show {ω | ∀ c : κ, M c (t + δ) ω - M c t ω = k c} =
          ⋂ c ∈ (Finset.univ : Finset κ), (fun ω ↦ M c (t + δ) ω - M c t ω) ⁻¹' {k c} by
          ext ω; simp,
        measureReal_def,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_sub) Finset.univ
          fun _ _ ↦ measurableSet_singleton _,
        ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      have hlaw := (hM c).hasLaw_sub ht (by linarith : t ≤ t + δ)
      have hm_sub : Measurable (fun ω ↦ M c (t + δ) ω - M c t ω) :=
        ((hM c).measurable_eval (by linarith)).sub ((hM c).measurable_eval ht)
      rw [← measureReal_def, measureReal_def (poissonMeasure _), ← hlaw.map_eq,
        Measure.map_apply hm_sub (measurableSet_singleton (k c))]
      rfl
    have hE0_prob : ∀ δ ≥ 0, P.real (E0 δ) = Real.exp (-Q δ) := fun δ hδ ↦ by
      rw [hprob_inc δ hδ (fun _ ↦ 0)]
      simp_rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
        Real.coe_toNNReal _ (hq_nn _ δ hδ), ← Real.exp_sum]
      dsimp [Q]; rw [Finset.sum_neg_distrib]
    have hEc_prob : ∀ (c₀ : κ) (δ : ℝ), 0 ≤ δ →
        P.real (Ec δ c₀) = q c₀ δ * Real.exp (-Q δ) := fun c₀ δ hδ ↦ by
      rw [hprob_inc δ hδ (fun c ↦ if c = c₀ then 1 else 0)]
      have hterm : ∀ c : κ,
          (poissonMeasure (q c δ).toNNReal).real {if c = c₀ then 1 else 0} =
            (if c = c₀ then q c₀ δ else 1) * Real.exp (-q c δ) := fun c ↦ by
        split_ifs with hcc
        · subst hcc; rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (hq_nn c δ hδ)]
          simp [mul_comm]
        · rw [TauCeti.Probability.poissonMeasure_real_singleton_zero,
            Real.coe_toNNReal _ (hq_nn c δ hδ), one_mul]
      simp only [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Real.exp_sum]
      dsimp [Q]; rw [Finset.sum_neg_distrib]
    have hF_prob : ∀ δ ≥ 0, P.real (F δ) = 1 - (1 + Q δ) * Real.exp (-Q δ) := fun δ hδ ↦ by
      dsimp only [F]
      rw [measureReal_compl ((hmE0 δ hδ).union (MeasurableSet.iUnion (hmEc δ hδ))), probReal_univ,
        measureReal_union (hdisj_0 δ) (MeasurableSet.iUnion (hmEc δ hδ)),
        measureReal_iUnion_fintype (hdisj_c δ) (hmEc δ hδ), hE0_prob δ hδ]
      simp_rw [hEc_prob _ δ hδ, ← Finset.sum_mul]; dsimp [Q]; ring
    refine ⟨fun v hv_ne ↦ ?_, ?_⟩
    · let Bv : Finset κ := Finset.univ.filter fun c ↦ step c = v
      have hstep_le : ∀ δ ≥ 0,
          (∑ c ∈ Bv, q c δ) * Real.exp (-Q δ) ≤ P.real {ω | X (t + δ) ω - X t ω = v} ∧
            P.real {ω | X (t + δ) ω - X t ω = v} ≤
              (∑ c ∈ Bv, q c δ) * Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)) := by
        intro δ hδ
        have hUB_prob : P.real (⋃ c₀ ∈ Bv, Ec δ c₀) = (∑ c ∈ Bv, q c δ) * Real.exp (-Q δ) := by
          rw [measureReal_biUnion_finset (fun a _ b _ hab ↦ hdisj_c δ hab) fun c _ ↦ hmEc δ hδ c]
          simp_rw [hEc_prob _ δ hδ, ← Finset.sum_mul]
        have hle_M : ∀ᵐ ω ∂P, ∀ c : κ, M c t ω ≤ M c (t + δ) ω :=
          ae_all_iff.mpr fun c ↦ (hM c).ae_le ht (by linarith)
        have hlo : (⋃ c₀ ∈ Bv, Ec δ c₀) ≤ᵐ[P] {ω | X (t + δ) ω - X t ω = v} := by
          filter_upwards [hle_M] with ω hle hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨c₀, hc₀Bv, hc₀⟩
          have hdiff : ∀ c, (M c (t + δ) ω : ℤ) - (M c t ω : ℤ) =
              if c = c₀ then 1 else 0 := fun c ↦ by
            rw [← Int.ofNat_sub (hle c), hc₀ c]; split_ifs <;> rfl
          ext i; simp [X, Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_mul, hdiff,
            (Finset.mem_filter.mp hc₀Bv).2]
        have hhi : {ω | X (t + δ) ω - X t ω = v} ≤ᵐ[P] ((⋃ c₀ ∈ Bv, Ec δ c₀) ∪ F δ) := by
          filter_upwards [hle_M] with ω hle hA
          by_cases h0 : ω ∈ E0 δ
          · exfalso
            have hdiff : ∀ c, (M c (t + δ) ω : ℤ) - (M c t ω : ℤ) = 0 := fun c ↦ by
              rw [← Int.ofNat_sub (hle c), h0 c]; rfl
            exact hv_ne (hA.symm.trans
              (by ext i; simp [X, ← Finset.sum_sub_distrib, ← sub_mul, hdiff]))
          · by_cases h1 : ∃ c₀, ω ∈ Ec δ c₀
            · obtain ⟨c₀, hc₀⟩ := h1
              have hdiff : ∀ c, (M c (t + δ) ω : ℤ) - (M c t ω : ℤ) =
                  if c = c₀ then 1 else 0 := fun c ↦ by
                rw [← Int.ofNat_sub (hle c), hc₀ c]; split_ifs <;> rfl
              have hstep_eq : step c₀ = v := by
                ext i; simpa [X, ← Finset.sum_sub_distrib, ← sub_mul, hdiff] using congrFun hA i
              exact Or.inl (Set.mem_iUnion₂.mpr ⟨c₀,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstep_eq⟩, hc₀⟩)
            · exact Or.inr fun hu ↦ hu.elim h0 fun hm ↦ h1 (Set.mem_iUnion.mp hm)
        refine ⟨hUB_prob ▸ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hlo), ?_⟩
        have hle1 := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hhi)).trans
          (measureReal_union_le _ (F δ))
        rwa [hUB_prob, hF_prob δ hδ] at hle1
      rw [← show (∑ c ∈ Bv, ρ c t) = ∑ c : κ, if step c = v then ρ c t else 0 by
        simp [Bv, Finset.sum_filter]]
      have hg_d : HasDerivWithinAt (fun δ ↦ (∑ c ∈ Bv, q c δ) * Real.exp (-Q δ))
          (∑ c ∈ Bv, ρ c t) (Ici 0) 0 :=
        ((HasDerivWithinAt.fun_sum fun c _ ↦ hq_d c).mul hexp_d).congr_deriv (by simp [hq0, hQ0])
      have hh_d := (hg_d.add hF_d).congr_deriv (add_zero _)
      have hf0 : P.real {ω | X (t + 0) ω - X t ω = v} = 0 := by
        rw [show {ω : Ω | X (t + 0) ω - X t ω = v} = ∅ by ext ω; simp [hv_ne.symm],
          measureReal_empty]
      exact hasDerivWithinAt_Ici_of_squeeze
        (by rw [hf0]; simp [hq0]) (by rw [hf0]; simp [hq0, hQ0])
        (fun δ hδ ↦ (hstep_le δ hδ).1) (fun δ hδ ↦ (hstep_le δ hδ).2) hg_d hh_d
    · have h0_le : ∀ δ ≥ 0,
          Real.exp (-Q δ) ≤ P.real {ω | X (t + δ) ω = X t ω} ∧
            P.real {ω | X (t + δ) ω = X t ω} ≤
              Real.exp (-Q δ) + (1 - (1 + Q δ) * Real.exp (-Q δ)) := by
        intro δ hδ
        have hle_M : ∀ᵐ ω ∂P, ∀ c : κ, M c t ω ≤ M c (t + δ) ω :=
          ae_all_iff.mpr fun c ↦ (hM c).ae_le ht (by linarith)
        have hlo : E0 δ ≤ᵐ[P] {ω | X (t + δ) ω = X t ω} := by
          filter_upwards [hle_M] with ω hle hE0
          have heq : ∀ c, M c (t + δ) ω = M c t ω := fun c ↦
            le_antisymm (Nat.sub_eq_zero_iff_le.mp (hE0 c)) (hle c)
          ext i; simp [X, heq]
        have hhi : {ω | X (t + δ) ω = X t ω} ≤ᵐ[P] (E0 δ ∪ F δ) := by
          filter_upwards [hle_M] with ω hle hA0
          by_cases h0 : ω ∈ E0 δ
          · exact Or.inl h0
          · by_cases h1 : ∃ c₀, ω ∈ Ec δ c₀
            · exfalso
              obtain ⟨c₀, hc₀⟩ := h1
              have hdiff : ∀ c, (M c (t + δ) ω : ℤ) - (M c t ω : ℤ) =
                  if c = c₀ then 1 else 0 := fun c ↦ by
                rw [← Int.ofNat_sub (hle c), hc₀ c]; split_ifs <;> rfl
              exact hstep c₀ (by ext i; simpa [X, ← Finset.sum_sub_distrib, ← sub_mul, hdiff]
                using sub_eq_zero.mpr (congrFun hA0 i))
            · exact Or.inr fun hu ↦ hu.elim h0 fun hm ↦ h1 (Set.mem_iUnion.mp hm)
        refine ⟨hE0_prob δ hδ ▸ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hlo), ?_⟩
        have hle1 := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hhi)).trans
          (measureReal_union_le (E0 δ) (F δ))
        rwa [hE0_prob δ hδ, hF_prob δ hδ] at hle1
      have hh_d := (hexp_d.add hF_d).congr_deriv (add_zero _)
      have hf0 : P.real {ω | X (t + 0) ω = X t ω} = 1 := by simp [probReal_univ]
      exact hasDerivWithinAt_Ici_of_squeeze
        (by rw [hf0]; simp [hQ0]) (by rw [hf0]; simp [hQ0])
        (fun δ hδ ↦ (h0_le δ hδ).1) (fun δ hδ ↦ (h0_le δ hδ).2) hexp_d hh_d
  refine ⟨hmX, ?_, ?_, ?_, fun _ ht ↦ (hderiv_at ht).1, fun _ ht ↦ (hderiv_at ht).2⟩
  · filter_upwards [ae_all_iff.mpr fun c ↦ (hM c).ae_zero] with ω hω; ext i; simp [X, hω]
  · have hind_int : iIndepFun (fun (c : κ) ω (t : ℝ≥0) ↦ (M c t ω : ℤ)) P :=
      hind.comp (fun _ f t ↦ (f t : ℤ)) fun _ ↦
        measurable_pi_iff.mpr fun t ↦ Measurable.of_discrete.comp (measurable_pi_apply t)
    have hpi := hasIndepIncrements_pi_of_iIndepFun
      (fun c t ht ↦ Measurable.of_discrete.comp ((hM c).measurable_eval ht))
      (fun c ↦ (hM c).hasIndepIncrements) hind_int
    let ψ : (κ → ℤ) →+ (ι → ℤ) :=
      { toFun := fun f i ↦ ∑ c : κ, f c * step c i
        map_zero' := by ext i; simp
        map_add' := fun f g ↦ by ext i; simp [add_mul, Finset.sum_add_distrib] }
    have hmap := hpi.map' (f := ψ) Measurable.of_discrete
    intro n t ht
    refine (hmap n t ht).congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
    ext i; dsimp [ψ, X]; ring
  · intro t ht
    have hcont_sum : Tendsto
        (fun s ↦ ∑ c : κ, (1 - Real.exp (-cumulativeRate (ρ c) s t))) (𝓝[<] t) (𝓝 0) := by
      have hterm : ∀ c : κ,
          Tendsto (fun s ↦ 1 - Real.exp (-cumulativeRate (ρ c) s t)) (𝓝[<] t) (𝓝 0) := fun c ↦ by
        have hc := (continuousOn_cumulativeRate (hρ_int c)).continuousWithinAt (mem_Ici.mpr ht.le)
        have hsub : Tendsto (fun s ↦ cumulativeRate (ρ c) 0 t - cumulativeRate (ρ c) 0 s)
            (𝓝[Ico 0 t] t) (𝓝 (cumulativeRate (ρ c) 0 t - cumulativeRate (ρ c) 0 t)) :=
          tendsto_const_nhds.sub (hc.mono fun s hs ↦ hs.1)
        rw [sub_self] at hsub
        have hIco : Ico 0 t ∈ 𝓝[<] t := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s h1 h2
          exact ⟨le_of_lt h2, h1⟩
        have hlim := hsub.mono_left (nhdsWithin_le_iff.mpr hIco)
        have heq : (fun s ↦ cumulativeRate (ρ c) s t) =ᶠ[𝓝[<] t]
            fun s ↦ cumulativeRate (ρ c) 0 t - cumulativeRate (ρ c) 0 s := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s h1 h2
          exact (cumulativeRate_sub (le_of_lt h2) (le_of_lt h1) (hρ_int c t ht.le)).symm
        have h0neg : Tendsto (fun s ↦ -cumulativeRate (ρ c) s t) (𝓝[<] t) (𝓝 0) := by
          simpa only [neg_zero] using (hlim.congr' heq.symm).neg
        have hexp0 : Tendsto (fun s ↦ Real.exp (-cumulativeRate (ρ c) s t))
            (𝓝[<] t) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp h0neg
        rw [Real.exp_zero] at hexp0
        have h1sub : Tendsto (fun s ↦ (1 : ℝ) - Real.exp (-cumulativeRate (ρ c) s t))
            (𝓝[<] t) (𝓝 (1 - 1)) := tendsto_const_nhds.sub hexp0
        rwa [sub_self] at h1sub
      have hsum : ∀ s : Finset κ,
          Tendsto (fun r ↦ ∑ c ∈ s, (1 - Real.exp (-cumulativeRate (ρ c) r t)))
            (𝓝[<] t) (𝓝 0) := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp_rw [Finset.sum_cons]; simpa only [add_zero] using (hterm a).add ih
      exact hsum Finset.univ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcont_sum
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hst hs0
    have hhs : 0 ≤ s := le_of_lt hs0
    have hsub_ae : {ω | X t ω ≠ X s ω} ≤ᵐ[P]
        (⋃ c : κ, {ω | M c t ω - M c s ω ≠ 0} : Set Ω) := by
      filter_upwards [ae_all_iff.mpr fun c ↦ (hM c).ae_le hhs hst.le] with ω hω hne
      by_contra hnone
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnone
      exact hne (funext fun i ↦ by
        simp [X, fun c ↦ le_antisymm (Nat.sub_eq_zero_iff_le.mp (hnone c)) (hω c)])
    calc P.real {ω | X t ω ≠ X s ω}
        ≤ P.real (⋃ c : κ, {ω | M c t ω - M c s ω ≠ 0}) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
      _ ≤ ∑ c : κ, P.real {ω | M c t ω - M c s ω ≠ 0} := measureReal_iUnion_fintype_le _
      _ = ∑ c : κ, (1 - Real.exp (-cumulativeRate (ρ c) s t)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hlaw := (hM c).hasLaw_sub hhs hst.le
          have hm_sub : Measurable (fun ω ↦ M c t ω - M c s ω) :=
            ((hM c).measurable_eval ht.le).sub ((hM c).measurable_eval hhs)
          have hm0 : MeasurableSet {ω | M c t ω - M c s ω = 0} :=
            hm_sub (measurableSet_singleton 0)
          rw [show {ω | M c t ω - M c s ω ≠ 0} = {ω | M c t ω - M c s ω = 0}ᶜ by ext ω; simp,
            measureReal_compl hm0, probReal_univ]
          have h1 : P.real ((fun ω ↦ M c t ω - M c s ω) ⁻¹' {0}) =
              (poissonMeasure (cumulativeRate (ρ c) s t).toNNReal).real {0} := by
            rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
              Measure.map_apply hm_sub (measurableSet_singleton 0)]
          rw [show {ω | M c t ω - M c s ω = 0} = (fun ω ↦ M c t ω - M c s ω) ⁻¹' {0} from rfl,
            h1, TauCeti.Probability.poissonMeasure_real_singleton_zero,
            Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn (hρ_nn c) hhs t)]

theorem identDistrib_finset_of_hasIndepIncrements_init {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} {Q : Measure Ω'} {X : ℝ → Ω → E} {Y : ℝ → Ω' → E} {x₀ : E}
    (hX : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hY : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) Q)
    (hmX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (hmY : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (Y t))
    (h0X : ∀ᵐ ω ∂P, X 0 ω = x₀) (h0Y : ∀ᵐ ω' ∂Q, Y 0 ω' = x₀)
    (hlaw : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω' ↦ Y t ω' - Y s ω') P Q)
    (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) ↦ X (t : ℝ) ω) (fun ω' (t : I) ↦ Y (t : ℝ) ω') P Q := by
  let X₀ : ℝ≥0 → Ω → E := fun t ω ↦ X (t : ℝ) ω - x₀
  let Y₀ : ℝ≥0 → Ω' → E := fun t ω' ↦ Y (t : ℝ) ω' - x₀
  have hX₀ : HasIndepIncrements X₀ P := fun n t ht ↦
    (hX n t ht).congr fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp [X₀]; abel
  have hY₀ : HasIndepIncrements Y₀ Q := fun n t ht ↦
    (hY n t ht).congr fun _ ↦ Eventually.of_forall fun _ ↦ by dsimp [Y₀]; abel
  have hid₀ := hX₀.identDistrib_finset hY₀
    (fun t ↦ (hmX t.2).sub measurable_const) (fun t ↦ (hmY t.2).sub measurable_const)
    (h0X.mono fun ω hω ↦ sub_eq_zero.mpr hω) (h0Y.mono fun ω' hω' ↦ sub_eq_zero.mpr hω')
    (fun s t hst ↦ by convert hlaw s.2 hst using 1 <;> (ext; dsimp [X₀, Y₀]; abel)) I
  convert hid₀.comp (measurable_pi_iff.mpr fun t : I ↦
    (measurable_pi_apply t).add measurable_const) using 1 <;> (ext ω t; dsimp [X₀, Y₀]; abel)

theorem identDistrib_eval_of_hasIndepIncrements_init {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [AddCommGroup E]
    [MeasurableAdd₂ E] [MeasurableSub₂ E]
    {P : Measure Ω} {Q : Measure Ω'} {X : ℝ → Ω → E} {Y : ℝ → Ω' → E} {x₀ : E}
    (hX : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hY : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) Q)
    (hmX : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t)) (hmY : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (Y t))
    (h0X : ∀ᵐ ω ∂P, X 0 ω = x₀) (h0Y : ∀ᵐ ω' ∂Q, Y 0 ω' = x₀)
    (hlaw : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω' ↦ Y t ω' - Y s ω') P Q)
    {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (X t) (Y t) P Q := by
  let t₀ : ℝ≥0 := ⟨t, ht⟩
  exact (identDistrib_finset_of_hasIndepIncrements_init hX hY hmX hmY h0X h0Y hlaw {t₀}).comp
    (measurable_pi_apply ⟨t₀, Finset.mem_singleton_self t₀⟩)

lemma iIndepFun_fin_of_disjoint_blocks {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β]
    {Z : ι → Ω → β} (hZ : iIndepFun Z P) (hmZ : ∀ i, Measurable (Z i)) :
    ∀ {m : ℕ} {γ : Fin m → Type*} [∀ k, MeasurableSpace (γ k)]
      (B : Fin m → Set ι) (g : ∀ k : Fin m, (B k → β) → γ k),
      Pairwise (fun a b ↦ Disjoint (B a) (B b)) → (∀ k, Measurable (g k)) →
      iIndepFun (fun (k : Fin m) ω ↦ g k (fun i : B k ↦ Z i.1 ω)) P
  | 0, _, _, _, _, _, _ => by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ Fin.elim0 k).mpr
      ((Measure.pi_eq fun s _ ↦ ?_).symm)
    rw [Finset.univ_eq_empty, Finset.prod_empty, show Set.univ.pi s = Set.univ by ext x; simp,
      Measure.map_apply (measurable_pi_iff.mpr fun k ↦ Fin.elim0 k) MeasurableSet.univ,
      preimage_univ, measure_univ]
  | m + 1, γ, _, B, g, hdisj, hmg => by
    let Y : ∀ k : Fin (m + 1), Ω → γ k := fun k ω ↦ g k (fun i : B k ↦ Z i.1 ω)
    have hmY : ∀ k, Measurable (Y k) := fun k ↦ (hmg k).comp (measurable_pi_iff.mpr fun i ↦ hmZ i.1)
    have htail : iIndepFun (fun j : Fin m ↦ Y j.succ) P :=
      iIndepFun_fin_of_disjoint_blocks hZ hmZ (fun j ↦ B j.succ) (fun j ↦ g j.succ)
        (fun _ _ hab ↦ hdisj (Fin.succ_injective m |>.ne hab)) (fun j ↦ hmg j.succ)
    let T : Set ι := ⋃ j : Fin m, B j.succ
    have hind_BT := hZ.indepFun_set (B 0) T
      (Set.disjoint_iUnion_right.mpr fun j ↦ hdisj (Fin.succ_ne_zero j).symm) hmZ
    let ψ : (T → β) → ∀ j : Fin m, γ j.succ :=
      fun f j ↦ g j.succ (fun i : B j.succ ↦ f ⟨i.1, Set.mem_iUnion.mpr ⟨j, i.2⟩⟩)
    have hmψ : Measurable ψ := measurable_pi_iff.mpr fun j ↦ (hmg j.succ).comp
      (measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨i.1, Set.mem_iUnion.mpr ⟨j, i.2⟩⟩ : T))
    have hind_0_tail : IndepFun (Y 0) (fun ω (j : Fin m) ↦ Y j.succ ω) P :=
      hind_BT.comp (hmg 0) hmψ
    refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hmY k).aemeasurable).mpr
      ((Measure.pi_eq fun s hs ↦ ?_).symm)
    rw [Measure.map_apply (measurable_pi_iff.mpr hmY) (MeasurableSet.univ_pi hs),
      show ((fun ω k ↦ Y k ω) ⁻¹' Set.univ.pi s) =
        Y 0 ⁻¹' s 0 ∩ (fun ω (j : Fin m) ↦ Y j.succ ω) ⁻¹' Set.univ.pi (fun j ↦ s j.succ) by
        ext ω; simp only [mem_preimage, mem_univ_pi, mem_inter_iff]
        exact ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨h0, hs'⟩ k ↦ Fin.cases h0 hs' k⟩,
      hind_0_tail.measure_inter_preimage_eq_mul (s 0) (Set.univ.pi fun j ↦ s j.succ) (hs 0)
        (MeasurableSet.univ_pi fun j ↦ hs j.succ), Fin.prod_univ_succ]
    congr 1
    · rw [Measure.map_apply (hmY 0) (hs 0)]
    · rw [← Measure.map_apply (measurable_pi_iff.mpr fun j ↦ hmY j.succ)
        (MeasurableSet.univ_pi fun j ↦ hs j.succ),
        htail.map_fun_eq_pi_map fun j ↦ (hmY j.succ).aemeasurable, Measure.pi_pi]


end Papers.arxiv_2510_12531
