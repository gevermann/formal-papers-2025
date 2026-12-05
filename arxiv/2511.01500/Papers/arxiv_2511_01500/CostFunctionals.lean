module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.PDMPDynamics

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Cost Functionals (`\eqref{def_jn}`, `\eqref{e:defG}`, `\eqref{e:J}`) and $N$-Agent Jensen Bound

Formalization of the individual expected path cost, aggregate consumption profile in $L^2([0, T])$,
mean-field cost functional, $N$-agent empirical expected cost functional, and the $N$-agent Jensen
lower bound from `main.tex` (with standard Lean axioms):

1. **Individual and aggregate cost functionals**: `MeanFieldPDMP.indivLawCost`,
   `MeanFieldPDMP.aggConsumptionRaw`, `MeanFieldPDMP.continuousOn_aggConsumptionRaw_of_bdd`,
   `MeanFieldPDMP.aggConsumptionProfile`, `MeanFieldPDMP.aggConsumptionProfile_ae_eq`,
   `MeanFieldPDMP.norm_aggConsumptionProfile_le`, and
   `MeanFieldPDMP.aggConsumptionProfile_eq_of_eq`.
2. **Mean-field and $N$-agent empirical objectives**: `MeanFieldPDMP.meanFieldCost`,
   `MeanFieldPDMP.nAgentEmpiricalCost`, `MeanFieldPDMP.expected_emp_consumption_eq`, and
   `MeanFieldPDMP.meanFieldCost_le_nAgentEmpiricalCost`.

## Source correspondence

- `main.tex`, Section III (`\label{s:Prob}`, L189–265): $N$-agent
  empirical cost `\eqref{def_jn}`, individual path cost `\eqref{e:defG}`, mean-field cost
  `\eqref{e:J}`, and confinement `(A1)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### Cost Functionals (`\eqref{def_jn}`, `\eqref{e:defG}`, `\eqref{e:J}`) & Jensen Bound -/

section CostFunctionals

private lemma continuousOn_prod_discrete {I : Type*} {S : Set ℝ}
    {F : DiscreteIdx I → ℝ × ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, ContinuousOn (F d) (S ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × (DiscreteIdx I × ℝ) ↦ F p.2.1 (p.1, p.2.2))
      (S ×ˢ Set.univ) := by
  rintro ⟨t, d, θ⟩ ⟨ht, _⟩
  have hnhds : S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝[S ×ˢ Set.univ] (t, d, θ) := by
    rw [nhdsWithin_prod_eq]
    refine Filter.prod_mem_prod self_mem_nhdsWithin ?_
    rw [nhdsWithin_univ, nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hmap : ContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦ (q.1, q.2.2))
      (S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ))) :=
    continuous_fst.continuousOn.prodMk (continuous_snd.comp continuous_snd).continuousOn
  have hres : ContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦ F q.2.1 (q.1, q.2.2))
      (S ×ˢ ({d} ×ˢ (Set.univ : Set ℝ))) := by
    refine ((hF d).comp hmap fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩).congr fun q hq ↦ ?_
    have hd : q.2.1 = d := hq.2.1
    simp [hd]
  exact (hres.continuousWithinAt ⟨ht, rfl, Set.mem_univ _⟩).mono_of_mem_nhdsWithin hnhds

private lemma continuous_discrete_prod {I : Type*} {F : DiscreteIdx I → ℝ → ℝ}
    (hF : ∀ d : DiscreteIdx I, Continuous (F d)) :
    Continuous (fun x : DiscreteIdx I × ℝ ↦ F x.1 x.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨d, θ⟩
  have hnhds : ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (d, θ) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem
  have hres : ContinuousOn (fun z : DiscreteIdx I × ℝ ↦ F z.1 z.2)
      ({d} ×ˢ (Set.univ : Set ℝ)) := by
    refine ((hF d).comp continuous_snd).continuousOn.congr fun z hz ↦ ?_
    have hd : z.1 = d := hz.1
    simp [hd]
  exact hres.continuousAt hnhds

/-- Individual running + terminal expected cost functional `\mathcal{J}_{\mathrm{indiv}}`
(`\eqref{e:defG}`, `\eqref{e:J}`):
`∫₀ᵀ ∫_𝒳 [c(t, i, θ) + ∑_j l(α_{i,j}(t, θ))] m_t(d(i, θ)) dt + ∫_𝒳 g(i, θ) m_T(d(i, θ))`. -/
@[expose] noncomputable def indivLawCost {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) : ℝ :=
  if hT : 0 ≤ T then
    (∫ t in Set.Icc (0 : ℝ) T,
      ∫ x, (c t ((equivDiscreteIdx I).symm x.1) x.2 +
        ∑ j : I, l (α (Set.projIcc 0 T hT t, x.2) ((equivDiscreteIdx I).symm x.1) j))
        ∂((m (Set.projIcc 0 T hT t) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) +
    ∫ x, g ((equivDiscreteIdx I).symm x.1) x.2
      ∂((m ⟨T, right_mem_Icc.mpr hT⟩ :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))
  else 0

/-- Defining formula for `indivLawCost`. -/
theorem indivLawCost_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (l : ℝ → ℝ) (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) :
    indivLawCost T l c g α m =
      if hT : 0 ≤ T then
        (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x, (c t ((equivDiscreteIdx I).symm x.1) x.2 +
            ∑ j : I, l (α (Set.projIcc 0 T hT t, x.2) ((equivDiscreteIdx I).symm x.1) j))
            ∂((m (Set.projIcc 0 T hT t) :
              MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
              MeasureTheory.Measure (DiscreteIdx I × ℝ))) +
        ∫ x, g ((equivDiscreteIdx I).symm x.1) x.2
          ∂((m ⟨T, right_mem_Icc.mpr hT⟩ :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ))
      else 0 := rfl

/-- Pointwise aggregate expected consumption `𝔼_{m_t}[p(t, X_t)]` at time `t`. -/
@[expose] noncomputable def aggConsumptionRaw {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (m : FlowLawPath I T) (t : ℝ) : ℝ :=
  if hT : 0 ≤ T then
    ∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
      ∂((m (Set.projIcc 0 T hT t) :
        MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
        MeasureTheory.Measure (DiscreteIdx I × ℝ))
  else 0

/-- Defining formula for `aggConsumptionRaw`. -/
theorem aggConsumptionRaw_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (m : FlowLawPath I T) (t : ℝ) :
    aggConsumptionRaw T p m t =
      if hT : 0 ≤ T then
        ∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
          ∂((m (Set.projIcc 0 T hT t) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ))
      else 0 := rfl

private lemma continuousOn_aggConsumptionRaw {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C_p) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m : FlowLawPath I T) :
    ContinuousOn (aggConsumptionRaw T p m) (Set.Icc (0 : ℝ) T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let μ : ℝ → MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ) := fun t ↦
    (m (Set.projIcc 0 T hT t) : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ))
  have hμ_cont : Continuous μ :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
      (m.continuous.comp continuous_projIcc)
  let g₀ : BoundedContinuousFunction (DiscreteIdx I × ℝ) ℝ :=
    { toFun := fun x ↦ p t₀ ((equivDiscreteIdx I).symm x.1) x.2
      continuous_toFun := continuous_discrete_prod fun d ↦
        (hp_cont ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
      map_bounded' := ⟨2 * C_p, fun x y ↦ by
        rw [Real.dist_eq]
        have h1 := hp_bdd t₀ ht₀ ((equivDiscreteIdx I).symm x.1) x.2
        have h2 := hp_bdd t₀ ht₀ ((equivDiscreteIdx I).symm y.1) y.2
        have htri := abs_sub_le (p t₀ ((equivDiscreteIdx I).symm x.1) x.2) 0
          (p t₀ ((equivDiscreteIdx I).symm y.1) y.2)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith⟩ }
  let χ : ℕ → BoundedContinuousFunction (DiscreteIdx I × ℝ) ℝ := fun N ↦
    { toFun := fun x ↦ min 1 (max 0 (|x.2| - (N : ℝ)))
      continuous_toFun := continuous_const.min (continuous_const.max
        ((continuous_abs.comp continuous_snd).sub continuous_const))
      map_bounded' := ⟨1, fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ min (1 : ℝ) (max 0 (|x.2| - (N : ℝ))) :=
          le_min zero_le_one (le_max_left _ _)
        have hx1 : min (1 : ℝ) (max 0 (|x.2| - (N : ℝ))) ≤ 1 := min_le_left _ _
        have hy0 : 0 ≤ min (1 : ℝ) (max 0 (|y.2| - (N : ℝ))) :=
          le_min zero_le_one (le_max_left _ _)
        have hy1 : min (1 : ℝ) (max 0 (|y.2| - (N : ℝ))) ≤ 1 := min_le_left _ _
        constructor <;> linarith⟩ }
  have hχ_lim : Tendsto
      (fun N : ℕ ↦ ∫ x, χ N x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
      simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (χ N).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun N ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |x.2| + 1)] with N hN
      have hle : |x.2| ≤ (N : ℝ) := (Nat.le_ceil |x.2|).trans (Nat.cast_le.2 (by omega))
      simp [χ, max_eq_left (sub_nonpos.2 hle)]
  have hη : 0 < ε / (8 * (C_p + 1)) := by positivity
  obtain ⟨N, hN_all⟩ := Metric.tendsto_atTop.1 hχ_lim (ε / (8 * (C_p + 1))) hη
  have hN := hN_all N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
    le_min zero_le_one (le_max_left _ _))] at hN
  have hχ_cont : Continuous
      (fun t ↦ ∫ x, χ N x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))) :=
    (MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction (χ N)).comp
      hμ_cont
  have hg₀_cont : Continuous
      (fun t ↦ ∫ x, g₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))) :=
    (MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction g₀).comp
      hμ_cont
  have hg₀_apply : ∀ x, g₀ x = p t₀ ((equivDiscreteIdx I).symm x.1) x.2 := fun _ ↦ rfl
  obtain ⟨δ₁, hδ₁, hχ_near⟩ :=
    Metric.tendsto_nhds_nhds.1 (hχ_cont.tendsto t₀) (ε / (8 * (C_p + 1))) hη
  obtain ⟨δ₂, hδ₂, hg₀_near⟩ :=
    Metric.tendsto_nhds_nhds.1 (hg₀_cont.tendsto t₀) (ε / 4) (by linarith)
  let K : Set (DiscreteIdx I × ℝ) := Set.univ ×ˢ Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ K) :=
    isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
  have hp_glob : Continuous (fun q : ℝ × (DiscreteIdx I × ℝ) ↦
      p q.1 ((equivDiscreteIdx I).symm q.2.1) q.2.2) := by
    refine continuousOn_univ.1 ?_
    simpa only [Set.univ_prod_univ] using continuousOn_prod_discrete (S := Set.univ) fun d ↦
      (hp_cont ((equivDiscreteIdx I).symm d)).continuousOn
  have hp_unif : UniformContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦
      p q.1 ((equivDiscreteIdx I).symm q.2.1) q.2.2) (Set.Icc (0 : ℝ) T ×ˢ K) :=
    hK_comp.uniformContinuousOn_of_continuous hp_glob.continuousOn
  obtain ⟨δ₃, hδ₃, hδ₃_unif⟩ := Metric.uniformContinuousOn_iff.1 hp_unif (ε / 4) (by linarith)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun {t} ht hdist ↦ ?_⟩
  have hdist₁ : dist t t₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist₂ : dist t t₀ < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist₃ : dist t t₀ < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hχ_t_lt : ∫ x, χ N x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) <
      2 * (ε / (8 * (C_p + 1))) := by
    have h1 := hχ_near hdist₁
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2]
  have hpt_bound : ∀ x : DiscreteIdx I × ℝ,
      |p t ((equivDiscreteIdx I).symm x.1) x.2 - g₀ x| ≤ ε / 4 + 2 * C_p * χ N x := by
    intro x
    rw [hg₀_apply]
    have hχ_nn : 0 ≤ χ N x := le_min zero_le_one (le_max_left _ _)
    by_cases hxK : x ∈ K
    · have hpair_dist : dist (t, x) (t₀, x) < δ₃ := by simpa [Prod.dist_eq] using hdist₃
      have hu := hδ₃_unif (t, x) ⟨ht, hxK⟩ (t₀, x) ⟨ht₀, hxK⟩ hpair_dist
      rw [Real.dist_eq] at hu
      have hterm : 0 ≤ 2 * C_p * χ N x := by positivity
      linarith
    · have hx2 : x.2 ∉ Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) := fun h ↦ hxK ⟨Set.mem_univ _, h⟩
      have habs_gt : (N : ℝ) + 1 < |x.2| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx2
        rcases hx2 with hlt | hgt
        · linarith [neg_le_abs x.2]
        · linarith [le_abs_self x.2]
      have hχ_eq : χ N x = 1 := min_eq_left (le_max_of_le_right (by linarith))
      have h1 := hp_bdd t ht ((equivDiscreteIdx I).symm x.1) x.2
      have h2 := hp_bdd t₀ ht₀ ((equivDiscreteIdx I).symm x.1) x.2
      have htri := abs_sub_le (p t ((equivDiscreteIdx I).symm x.1) x.2) 0
        (p t₀ ((equivDiscreteIdx I).symm x.1) x.2)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      rw [hχ_eq, mul_one]
      linarith
  have hcont_t : Continuous (fun x : DiscreteIdx I × ℝ ↦
      p t ((equivDiscreteIdx I).symm x.1) x.2) :=
    continuous_discrete_prod fun d ↦
      (hp_cont ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
  have hint_pt : Integrable (fun x : DiscreteIdx I × ℝ ↦
      p t ((equivDiscreteIdx I).symm x.1) x.2)
      (μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
    Integrable.of_bound hcont_t.aestronglyMeasurable C_p
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hp_bdd t ht ((equivDiscreteIdx I).symm x.1) x.2)
  have hint_g₀ : Integrable (fun x : DiscreteIdx I × ℝ ↦ g₀ x)
      (μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
    Integrable.of_bound (g₀.continuous.aestronglyMeasurable) C_p
      (Eventually.of_forall fun x ↦ by
        rw [hg₀_apply]
        simpa only [Real.norm_eq_abs] using hp_bdd t₀ ht₀ ((equivDiscreteIdx I).symm x.1) x.2)
  have hint_χ : Integrable (fun x : DiscreteIdx I × ℝ ↦ χ N x)
      (μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
    Integrable.of_bound ((χ N).continuous.aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _)
  have hdiff1 : |∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
      ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) -
      ∫ x, g₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))| ≤ 3 * ε / 4 := by
    rw [← integral_sub hint_pt hint_g₀]
    calc |∫ x, (p t ((equivDiscreteIdx I).symm x.1) x.2 - g₀ x)
          ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ))|
        ≤ ∫ x, |p t ((equivDiscreteIdx I).symm x.1) x.2 - g₀ x|
          ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (ε / 4 + 2 * C_p * χ N x)
          ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
          integral_mono (hint_pt.sub hint_g₀).norm ((integrable_const _).add (hint_χ.const_mul _))
            hpt_bound
      _ = ε / 4 + 2 * C_p * ∫ x, χ N x
          ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
          rw [integral_add (integrable_const _) (hint_χ.const_mul _),
            integral_const_mul, integral_const]
          simp
      _ ≤ ε / 4 + 2 * C_p * (2 * (ε / (8 * (C_p + 1)))) := by gcongr
      _ ≤ ε / 4 + ε / 2 := by
          have hDen : 0 < 8 * (C_p + 1) := by positivity
          have hfrac : 2 * C_p * (2 * (ε / (8 * (C_p + 1)))) ≤ ε / 2 := by
            have heq : 2 * C_p * (2 * (ε / (8 * (C_p + 1)))) =
                (4 * C_p * ε) / (8 * (C_p + 1)) := by ring
            rw [heq, div_le_div_iff₀ hDen (by norm_num)]
            nlinarith
          linarith
      _ = 3 * ε / 4 := by ring
  have hdiff2 : |∫ x, g₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) -
      ∫ x, g₀ x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ))| < ε / 4 := by
    simpa only [Real.dist_eq] using hg₀_near hdist₂
  have hraw_t : aggConsumptionRaw T p m t =
      ∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
        ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    rw [aggConsumptionRaw_def, dite_eq_left hT]
  have hraw_t₀ : aggConsumptionRaw T p m t₀ =
      ∫ x, g₀ x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
    rw [aggConsumptionRaw_def, dite_eq_left hT]
    rfl
  rw [Real.dist_eq, hraw_t, hraw_t₀]
  have htri := abs_sub_le
    (∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
      ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
    (∫ x, g₀ x ∂(μ t : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
    (∫ x, g₀ x ∂(μ t₀ : MeasureTheory.Measure (DiscreteIdx I × ℝ)))
  linarith

/-- Continuity of `t ↦ aggConsumptionRaw T p m t` on `[0, T]` when `p` is continuous and uniformly
bounded on `[0, T]`. -/
theorem continuousOn_aggConsumptionRaw_of_bdd {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ} {p : ℝ → I → ℝ → ℝ}
    (h : 0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      ∃ C_p : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m : FlowLawPath I T) :
    ContinuousOn (aggConsumptionRaw T p m) (Set.Icc (0 : ℝ) T) := by
  obtain ⟨hT, hp_cont, C_p, hp_bdd⟩ := h
  exact continuousOn_aggConsumptionRaw hT (le_max_right C_p 0) hp_cont
    (fun t ht i θ ↦ (hp_bdd t ht i θ).trans (le_max_left _ _)) m

/-- Aggregate expected consumption profile `t ↦ 𝔼_{m_t}[p(t, X_t)]` as an element of `L²([0, T])`.
-/
@[expose] noncomputable def aggConsumptionProfile {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (m : FlowLawPath I T) : L2Interval T := by
  classical
  exact dite (0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      ∃ C_p : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (fun h ↦ continuousMapToLpIcc T
      ⟨(Set.Icc (0 : ℝ) T).domRestrict (aggConsumptionRaw T p m),
        (continuousOn_aggConsumptionRaw_of_bdd h m).domRestrict⟩)
    (fun _ ↦ 0)

/-- Defining formula for `aggConsumptionProfile`. -/
theorem aggConsumptionProfile_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (m : FlowLawPath I T) :
    aggConsumptionProfile T p m = by
      classical
      exact dite (0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
          ∃ C_p : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
        (fun h ↦ continuousMapToLpIcc T
          ⟨(Set.Icc (0 : ℝ) T).domRestrict (aggConsumptionRaw T p m),
            (continuousOn_aggConsumptionRaw_of_bdd h m).domRestrict⟩)
        (fun _ ↦ 0) := rfl

/-- Almost-everywhere pointwise identification of `aggConsumptionProfile T p m` on `[0, T]` with
`t ↦ 𝔼_{m_t}[p(t, X_t)]`. -/
theorem aggConsumptionProfile_ae_eq {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m : FlowLawPath I T) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)),
      aggConsumptionProfile T p m t =
        ∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
          ∂((m (Set.projIcc 0 T hT t) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
  classical
  have hex : 0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C := ⟨hT, hp_cont, C_p, hp_bdd⟩
  rw [aggConsumptionProfile_def, dite_eq_left hex]
  filter_upwards [continuousMapToLpIcc_ae_eq hT _, ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change aggConsumptionRaw T p m (Set.projIcc 0 T hT t : ℝ) = _
  rw [aggConsumptionRaw_def, dite_eq_left hT, Set.projIcc_of_mem hT hmem]
  simp only [Set.projIcc_of_mem hT hmem]

/-- `L²([0, T])` norm bound `‖aggConsumptionProfile T p m‖ ≤ √T * C_p`. -/
theorem norm_aggConsumptionProfile_le {I : Type*} [Fintype I] [DecidableEq I]
    {T C_p : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C_p) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (m : FlowLawPath I T) :
    ‖aggConsumptionProfile T p m‖ ≤ Real.sqrt T * C_p := by
  classical
  have hex : 0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C := ⟨hT, hp_cont, C_p, hp_bdd⟩
  rw [aggConsumptionProfile_def, dite_eq_left hex]
  let f : C(Set.Icc (0 : ℝ) T, ℝ) :=
    ⟨(Set.Icc (0 : ℝ) T).domRestrict (aggConsumptionRaw T p m),
      (continuousOn_aggConsumptionRaw_of_bdd hex m).domRestrict⟩
  have hf_norm : ‖f‖ ≤ C_p := by
    refine (ContinuousMap.norm_le f hC).2 fun t ↦ ?_
    rw [Real.norm_eq_abs]
    change |aggConsumptionRaw T p m t.1| ≤ C_p
    rw [aggConsumptionRaw_def, dite_eq_left hT]
    have hcont_t : Continuous (fun x : DiscreteIdx I × ℝ ↦
        p t.1 ((equivDiscreteIdx I).symm x.1) x.2) :=
      continuous_discrete_prod fun d ↦
        (hp_cont ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
    have hint_t : Integrable (fun x : DiscreteIdx I × ℝ ↦
        p t.1 ((equivDiscreteIdx I).symm x.1) x.2)
        ((m (Set.projIcc 0 T hT t.1) :
          MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
      Integrable.of_bound hcont_t.aestronglyMeasurable C_p
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using hp_bdd t.1 t.2 ((equivDiscreteIdx I).symm x.1) x.2)
    calc |∫ x, p t.1 ((equivDiscreteIdx I).symm x.1) x.2
          ∂((m (Set.projIcc 0 T hT t.1) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ))|
        ≤ ∫ x, |p t.1 ((equivDiscreteIdx I).symm x.1) x.2|
          ∂((m (Set.projIcc 0 T hT t.1) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x, C_p
          ∂((m (Set.projIcc 0 T hT t.1) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) :=
          integral_mono hint_t.norm (integrable_const C_p) fun x ↦
            hp_bdd t.1 t.2 ((equivDiscreteIdx I).symm x.1) x.2
      _ = C_p := by simp
  calc ‖continuousMapToLpIcc T f‖ ≤ Real.sqrt (max T 0) * ‖f‖ :=
        norm_continuousMapToLpIcc_apply_le T f
    _ = Real.sqrt T * ‖f‖ := by rw [max_eq_left hT]
    _ ≤ Real.sqrt T * C_p := mul_le_mul_of_nonneg_left hf_norm (Real.sqrt_nonneg T)

/-- Congruence of `aggConsumptionProfile` with respect to pointwise equality of law paths. -/
theorem aggConsumptionProfile_eq_of_eq {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) {m₁ m₂ : FlowLawPath I T} (hm : ∀ t, m₁ t = m₂ t) :
    aggConsumptionProfile T p m₁ = aggConsumptionProfile T p m₂ := by
  have heq : m₁ = m₂ := DFunLike.ext _ _ hm
  subst heq
  rfl

/-- Mean-field objective functional `J(α) = F(𝔼[p(·, X_·)]) + 𝒥_indiv(α, m)` (`\eqref{e:J}`,
L212–215). -/
@[expose] noncomputable def meanFieldCost {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (m : FlowLawPath I T) : ℝ :=
  aggCost T f (aggConsumptionProfile T p m) + indivLawCost T l c g α m

/-- Defining formula for `meanFieldCost`. -/
theorem meanFieldCost_def {I : Type*} [Fintype I] [DecidableEq I]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (m : FlowLawPath I T) :
    meanFieldCost T f p l c g α m =
      aggCost T f (aggConsumptionProfile T p m) + indivLawCost T l c g α m := rfl

/-- $N$-agent empirical expected cost functional `J_N(α)` (`\eqref{def_jn}`, L190–195) for
trajectories `X : Fin N → Ω → Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ` on `(Ω, P)`. -/
@[expose] noncomputable def nAgentEmpiricalCost {I : Type*} [Fintype I]
    {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (N : ℕ) (P : MeasureTheory.Measure Ω)
    (X : Fin N → Ω → Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ) : ℝ :=
  if hT : 0 ≤ T then
    ∫ ω, ((∫ t in Set.Icc (0 : ℝ) T,
        f t ((1 / (N : ℝ)) * ∑ n : Fin N,
          p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1)
            (X n ω (Set.projIcc 0 T hT t)).2)) +
      (1 / (N : ℝ)) * ∑ n : Fin N,
        ((∫ t in Set.Icc (0 : ℝ) T,
          (c t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1)
              (X n ω (Set.projIcc 0 T hT t)).2 +
            ∑ j : I, l (α (Set.projIcc 0 T hT t, (X n ω (Set.projIcc 0 T hT t)).2)
              ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1) j))) +
          g ((equivDiscreteIdx I).symm (X n ω ⟨T, right_mem_Icc.mpr hT⟩).1)
            (X n ω ⟨T, right_mem_Icc.mpr hT⟩).2)) ∂P
  else 0

/-- Defining formula for `nAgentEmpiricalCost`. -/
theorem nAgentEmpiricalCost_def {I : Type*} [Fintype I]
    {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → I → ℝ → ℝ) (l : ℝ → ℝ)
    (c : ℝ → I → ℝ → ℝ) (g : I → ℝ → ℝ) (α : ControlMap I T)
    (N : ℕ) (P : MeasureTheory.Measure Ω)
    (X : Fin N → Ω → Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ) :
    nAgentEmpiricalCost T f p l c g α N P X =
      if hT : 0 ≤ T then
        ∫ ω, ((∫ t in Set.Icc (0 : ℝ) T,
            f t ((1 / (N : ℝ)) * ∑ n : Fin N,
              p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1)
                (X n ω (Set.projIcc 0 T hT t)).2)) +
          (1 / (N : ℝ)) * ∑ n : Fin N,
            ((∫ t in Set.Icc (0 : ℝ) T,
              (c t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1)
                  (X n ω (Set.projIcc 0 T hT t)).2 +
                ∑ j : I, l (α (Set.projIcc 0 T hT t, (X n ω (Set.projIcc 0 T hT t)).2)
                  ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1) j))) +
              g ((equivDiscreteIdx I).symm (X n ω ⟨T, right_mem_Icc.mpr hT⟩).1)
                (X n ω ⟨T, right_mem_Icc.mpr hT⟩).2)) ∂P
      else 0 := rfl

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : MeasureTheory.Measure α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : MeasureTheory.Measure α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Linearity of expectation for the $N$-agent empirical consumption at time `t ∈ [0, T]` when
each agent trajectory has marginal law `m t`. -/
theorem expected_emp_consumption_eq {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {N : ℕ} (hN : 1 ≤ N)
    {m : FlowLawPath I T}
    {X : Fin N → Ω → Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ}
    (hX_meas : ∀ (n : Fin N) (t : Set.Icc (0 : ℝ) T), Measurable (fun ω ↦ X n ω t))
    (hmarg : ∀ (n : Fin N) (t : Set.Icc (0 : ℝ) T),
      P.map (fun ω ↦ X n ω t) =
        ((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ ω, (1 / (N : ℝ)) * ∑ n : Fin N,
        p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT t)).1)
          (X n ω (Set.projIcc 0 T hT t)).2 ∂P) =
      aggConsumptionRaw T p m t := by
  let s : Set.Icc (0 : ℝ) T := Set.projIcc 0 T hT t
  have hpt_cont : Continuous (fun x : DiscreteIdx I × ℝ ↦
      p t ((equivDiscreteIdx I).symm x.1) x.2) :=
    continuous_discrete_prod fun d ↦
      (hp_cont ((equivDiscreteIdx I).symm d)).comp (continuous_const.prodMk continuous_id)
  have hint_n : ∀ n : Fin N, Integrable (fun ω ↦
      p t ((equivDiscreteIdx I).symm (X n ω s).1) (X n ω s).2) P := fun n ↦
    Integrable.of_bound (hpt_cont.measurable.comp (hX_meas n s)).aestronglyMeasurable (max C_p 0)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using
          (hp_bdd t ht ((equivDiscreteIdx I).symm (X n ω s).1) (X n ω s).2).trans
            (le_max_left _ _))
  have hexp_n : ∀ n : Fin N, (∫ ω,
      p t ((equivDiscreteIdx I).symm (X n ω s).1) (X n ω s).2 ∂P) =
      aggConsumptionRaw T p m t := fun n ↦ by
    rw [aggConsumptionRaw_def, dite_eq_left hT, ← hmarg n s,
      integral_map (hX_meas n s).aemeasurable hpt_cont.aestronglyMeasurable]
  rw [integral_const_mul, integral_finset_sum_real _ fun n _ ↦ hint_n n]
  simp only [hexp_n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
  field_simp [hN_ne]

private lemma ae_prod_snd_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (T : ℝ) :
    ∀ᵐ q ∂(P.prod (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T))),
      q.2 ∈ Set.Icc (0 : ℝ) T :=
  ((MeasureTheory.Measure.ae_prod_mem_iff_ae_ae_mem
    (MeasurableSet.univ.prod measurableSet_Icc)).2
    (Eventually.of_forall fun _ ↦ (ae_restrict_mem measurableSet_Icc).mono
      fun _ ht ↦ ⟨Set.mem_univ _, ht⟩)).mono fun _ h ↦ h.2

private lemma abs_coupling_le_of_bdd {T μ_f L_f M_p : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t e : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (he : |e| ≤ M_p) :
    ‖f t e‖ ≤ |f t 0| + |deriv (f t) 0| * M_p + (L_f / 2) * M_p ^ 2 := by
  have hs : TauCeti.HasLipschitzGrad L_f (f t) (deriv (f t)) :=
    ⟨hf.pos_L.le, fun z ↦ ((hf.contDiff ht).differentiable (by norm_num) z).hasDerivAt,
      fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs] using hf.deriv_lipschitz ht z₁ z₂⟩
  have hbound := hs.abs_sub_sub_inner_le 0 e
  simp only [sub_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs] at hbound
  have htri1 := abs_sub_abs_le_abs_sub (f t e - f t 0) (deriv (f t) 0 * e)
  rw [abs_mul] at htri1
  have htri2 := abs_sub_abs_le_abs_sub (f t e) (f t 0)
  have hsq : e ^ 2 ≤ M_p ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have hmul : |deriv (f t) 0| * |e| ≤ |deriv (f t) 0| * M_p :=
    mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hL_nn : 0 ≤ L_f / 2 := div_nonneg hf.pos_L.le zero_le_two
  rw [Real.norm_eq_abs]
  nlinarith

/-- **$N$-agent Jensen lower bound** (`\eqref{def_jn}` vs `\eqref{e:J}`): for $N \ge 1$ identically
distributed agent trajectories with time-`t` marginal `m t`, convexity of `e ↦ f(t, e)` yields
`J(α) ≤ J_N(α)`. -/
theorem meanFieldCost_le_nAgentEmpiricalCost {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {T μ_f L_f C_p C_c C_g : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
    {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {l : ℝ → ℝ} (hl_cont : ContinuousOn l (Set.Ici 0))
    {c : ℝ → I → ℝ → ℝ}
    (hc_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ c q.1 i q.2))
    (hc_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |c t i θ| ≤ C_c)
    {g : I → ℝ → ℝ}
    (hg_cont : ∀ i : I, Continuous (g i))
    (hg_bdd : ∀ i θ, |g i θ| ≤ C_g)
    {α : ControlMap I T} (hα : α ∈ admissibleControlSet I T)
    {N : ℕ} (hN : 1 ≤ N)
    {m : FlowLawPath I T}
    {X : Fin N → Ω → Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ}
    (hX_meas : ∀ n : Fin N, Measurable (Function.uncurry (X n)))
    (hmarg : ∀ (n : Fin N) (t : Set.Icc (0 : ℝ) T),
      P.map (fun ω ↦ X n ω t) =
        ((m t : MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
          MeasureTheory.Measure (DiscreteIdx I × ℝ))) :
    meanFieldCost T f p l c g α m ≤ nAgentEmpiricalCost T f p l c g α N P X := by
  have hT : 0 < T := hf.pos_T
  have hT0 : 0 ≤ T := hT.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let μT : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)
  have hproj_meas : Measurable (Set.projIcc 0 T hT0) :=
    continuous_projIcc (a := 0) (b := T) (h := hT0) |>.measurable
  have hX_meas_t : ∀ (n : Fin N) (t : Set.Icc (0 : ℝ) T), Measurable (fun ω ↦ X n ω t) :=
    fun n t ↦ (hX_meas n).comp (measurable_id.prodMk measurable_const)
  have hX_meas_proj : ∀ n : Fin N,
      Measurable (fun q : Ω × ℝ ↦ X n q.1 (Set.projIcc 0 T hT0 q.2)) :=
    fun n ↦ (hX_meas n).comp (measurable_fst.prodMk (hproj_meas.comp measurable_snd))
  -- Part A: Aggregate coupling cost Jensen bound via Fubini + `ConvexOn.map_integral_le`
  let empP : Ω → ℝ → ℝ := fun ω t ↦
    (1 / (N : ℝ)) * ∑ n : Fin N,
      p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT0 t)).1)
        (X n ω (Set.projIcc 0 T hT0 t)).2
  let M_p : ℝ := max C_p 0
  have hM_p : 0 ≤ M_p := le_max_right _ _
  have hempP_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω : Ω, |empP ω t| ≤ M_p := by
    intro t ht ω
    dsimp only [empP]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (N : ℝ)) * |∑ n : Fin N,
          p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT0 t)).1)
            (X n ω (Set.projIcc 0 T hT0 t)).2|
        ≤ (1 / (N : ℝ)) * ∑ n : Fin N,
          |p t ((equivDiscreteIdx I).symm (X n ω (Set.projIcc 0 T hT0 t)).1)
            (X n ω (Set.projIcc 0 T hT0 t)).2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (N : ℝ)) * ∑ _n : Fin N, M_p := by
          gcongr with n _
          exact (hp_bdd t ht _ _).trans (le_max_left _ _)
      _ = M_p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_ne]
  have hp_joint_meas : Measurable (fun q : ℝ × (DiscreteIdx I × ℝ) ↦
      p q.1 ((equivDiscreteIdx I).symm q.2.1) q.2.2) := by
    refine Continuous.measurable (continuousOn_univ.1 ?_)
    simpa only [Set.univ_prod_univ] using continuousOn_prod_discrete (S := Set.univ) fun d ↦
      (hp_cont ((equivDiscreteIdx I).symm d)).continuousOn
  have hempP_joint_meas : Measurable (Function.uncurry empP) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun n _ ↦
      hp_joint_meas.comp (measurable_snd.prodMk (hX_meas_proj n)))
  let domF : ℝ → ℝ := fun t ↦ |f t 0| + |deriv (f t) 0| * M_p + (L_f / 2) * M_p ^ 2
  have hdomF_int : Integrable domF μT :=
    ((hf.integrableOn_zero.norm).add
      ((hf.memLp_deriv_zero.integrable one_le_two).norm.mul_const M_p)).add
      (integrable_const _)
  have hf_emp_aemeas : AEStronglyMeasurable
      (fun q : Ω × ℝ ↦ f q.2 (empP q.1 q.2)) (P.prod μT) := by
    let g_f : Set.Icc (0 : ℝ) T × ℝ → ℝ :=
      Function.uncurry fun (t : Set.Icc (0 : ℝ) T) (e : ℝ) ↦ f t e
    let h_approx : Ω × ℝ → ℝ := fun q ↦ g_f (Set.projIcc 0 T hT0 q.2, Function.uncurry empP q)
    refine ⟨h_approx, (hf.lowerSemicontinuous.measurable.comp
      ((hproj_meas.comp measurable_snd).prodMk hempP_joint_meas)).stronglyMeasurable, ?_⟩
    filter_upwards [ae_prod_snd_mem_Icc P T] with q hq
    have hcl : (Set.projIcc 0 T hT0 q.2 : ℝ) = q.2 :=
      congrArg Subtype.val (Set.projIcc_of_mem hT0 hq)
    simp only [h_approx, g_f, Function.uncurry, hcl]
  have hf_emp_int : Integrable (fun q : Ω × ℝ ↦ f q.2 (empP q.1 q.2)) (P.prod μT) := by
    refine (hdomF_int.comp_snd P).mono hf_emp_aemeas ?_
    filter_upwards [ae_prod_snd_mem_Icc P T] with q hq
    have hdom_nn : 0 ≤ domF q.2 := by
      have hL : 0 ≤ L_f := hf.pos_L.le
      dsimp only [domF]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdom_nn]
    simpa only [Real.norm_eq_abs] using abs_coupling_le_of_bdd hf hq (hempP_bdd q.2 hq q.1)
  have hA_int : Integrable (fun ω ↦ ∫ t in Set.Icc (0 : ℝ) T, f t (empP ω t)) P :=
    hf_emp_int.integral_prod_left
  have hJensen_t : ∀ t ∈ Set.Icc (0 : ℝ) T,
      f t (aggConsumptionRaw T p m t) ≤ ∫ ω, f t (empP ω t) ∂P := by
    intro t ht
    have hemp_t_meas : Measurable (fun ω ↦ empP ω t) :=
      hempP_joint_meas.comp (measurable_id.prodMk measurable_const)
    have hemp_t_int : Integrable (fun ω ↦ empP ω t) P :=
      Integrable.of_bound hemp_t_meas.aestronglyMeasurable M_p
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using hempP_bdd t ht ω)
    have hf_t_int : Integrable (fun ω ↦ f t (empP ω t)) P :=
      Integrable.of_bound
        ((hf.contDiff ht).continuous.measurable.comp hemp_t_meas).aestronglyMeasurable
        (domF t) (Eventually.of_forall fun ω ↦
          abs_coupling_le_of_bdd hf ht (hempP_bdd t ht ω))
    have hφ_nn : (0 : ℝ → ℝ) ≤ fun r ↦ μ_f / 2 * r ^ 2 := fun r ↦ by
      have hμ : 0 ≤ μ_f := hf.pos_mu.le
      positivity
    have hj := ConvexOn.map_integral_le ((hf.strongConvexOn ht).convexOn hφ_nn)
      (hf.contDiff ht).continuous.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hemp_t_int hf_t_int
    rwa [expected_emp_consumption_eq hT0 hp_cont hp_bdd hN hX_meas_t hmarg ht] at hj
  have hPartA : aggCost T f (aggConsumptionProfile T p m) ≤
      ∫ ω, (∫ t in Set.Icc (0 : ℝ) T, f t (empP ω t)) ∂P := by
    rw [MeasureTheory.integral_integral_swap hf_emp_int, aggCost_def]
    refine integral_mono_ae (integrable_aggCost hf (aggConsumptionProfile T p m))
      hf_emp_int.integral_prod_right ?_
    filter_upwards [aggConsumptionProfile_ae_eq hT0 hp_cont hp_bdd m,
      ae_restrict_mem measurableSet_Icc] with t ht_eq ht_mem
    have hraw : aggConsumptionRaw T p m t =
        ∫ x, p t ((equivDiscreteIdx I).symm x.1) x.2
          ∂((m (Set.projIcc 0 T hT0 t) :
            MeasureTheory.ProbabilityMeasure (DiscreteIdx I × ℝ)) :
            MeasureTheory.Measure (DiscreteIdx I × ℝ)) := by
      rw [aggConsumptionRaw_def, dite_eq_left hT0]
    rw [ht_eq, ← hraw]
    exact hJensen_t t ht_mem
  -- Part B: Linearity of expectation for the individual running + terminal costs
  let runCost : ℝ → DiscreteIdx I × ℝ → ℝ := fun t x ↦
    c t ((equivDiscreteIdx I).symm x.1) x.2 +
      ∑ j : I, l (α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j)
  let termCost : DiscreteIdx I × ℝ → ℝ := fun x ↦ g ((equivDiscreteIdx I).symm x.1) x.2
  have hrun_cont : Continuous (Function.uncurry runCost) := by
    refine continuousOn_univ.1 ?_
    have huniv : (Set.univ : Set (ℝ × (DiscreteIdx I × ℝ))) = Set.univ ×ˢ Set.univ :=
      Set.univ_prod_univ.symm
    rw [huniv]
    exact continuousOn_prod_discrete (S := Set.univ)
      (F := fun d q ↦ runCost q.1 (d, q.2)) fun d ↦ by
      let i : I := (equivDiscreteIdx I).symm d
      have hl_j : ∀ j : I, Continuous (fun q : ℝ × ℝ ↦
          l (α (Set.projIcc 0 T hT0 q.1, q.2) i j)) := fun j ↦ by
        have hα_j : Continuous (fun q : ℝ × ℝ ↦ α (Set.projIcc 0 T hT0 q.1, q.2) i j) :=
          (continuous_apply j).comp ((continuous_apply i).comp
            (α.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)))
        exact hl_cont.comp_continuous hα_j fun q ↦
          controlMap_nonneg hα (Set.projIcc 0 T hT0 q.1, q.2) i j
      have hl_i : Continuous (fun q : ℝ × ℝ ↦
          ∑ j : I, l (α (Set.projIcc 0 T hT0 q.1, q.2) i j)) := by
        induction (Finset.univ : Finset I) using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hl_j a).add ih
      exact ((hc_cont i).add hl_i).continuousOn
  have hterm_cont : Continuous termCost :=
    continuous_discrete_prod fun d ↦ hg_cont ((equivDiscreteIdx I).symm d)
  obtain ⟨M_l, hM_l⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ‖α‖)).exists_bound_of_continuousOn
    (hl_cont.mono fun y hy ↦ hy.1)
  let M_run : ℝ := max C_c 0 + (Fintype.card I : ℝ) * max M_l 0
  have hrun_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : DiscreteIdx I × ℝ, |runCost t x| ≤ M_run := by
    intro t ht x
    have h1 : |c t ((equivDiscreteIdx I).symm x.1) x.2| ≤ max C_c 0 :=
      (hc_bdd t ht _ _).trans (le_max_left _ _)
    have h2 : |∑ j : I, l (α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j)| ≤
        (Fintype.card I : ℝ) * max M_l 0 := by
      calc |∑ j : I, l (α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j)|
          ≤ ∑ j : I, |l (α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : I, max M_l 0 := by
            gcongr with j _
            have hmem_l : α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j ∈
                Set.Icc (0 : ℝ) ‖α‖ :=
              ⟨controlMap_nonneg hα _ _ _, (le_abs_self _).trans (abs_controlMap_le_norm α _ _ _)⟩
            simpa only [Real.norm_eq_abs] using (hM_l _ hmem_l).trans (le_max_left _ _)
        _ = (Fintype.card I : ℝ) * max M_l 0 := by simp
    linarith [abs_add_le (c t ((equivDiscreteIdx I).symm x.1) x.2)
      (∑ j : I, l (α (Set.projIcc 0 T hT0 t, x.2) ((equivDiscreteIdx I).symm x.1) j))]
  let indivTraj : Fin N → Ω → ℝ := fun n ω ↦
    (∫ t in Set.Icc (0 : ℝ) T, runCost t (X n ω (Set.projIcc 0 T hT0 t))) +
      termCost (X n ω ⟨T, right_mem_Icc.mpr hT0⟩)
  have hindiv_n : ∀ n : Fin N,
      Integrable (indivTraj n) P ∧ (∫ ω, indivTraj n ω ∂P) = indivLawCost T l c g α m := by
    intro n
    have hrun_n_int : Integrable
        (fun q : Ω × ℝ ↦ runCost q.2 (X n q.1 (Set.projIcc 0 T hT0 q.2))) (P.prod μT) := by
      refine Integrable.of_bound
        (hrun_cont.measurable.comp (measurable_snd.prodMk (hX_meas_proj n))).aestronglyMeasurable
        M_run ?_
      filter_upwards [ae_prod_snd_mem_Icc P T] with q hq
      simpa only [Real.norm_eq_abs] using hrun_bdd q.2 hq _
    have hterm_n_int : Integrable
        (fun ω ↦ termCost (X n ω ⟨T, right_mem_Icc.mpr hT0⟩)) P :=
      Integrable.of_bound
        (hterm_cont.measurable.comp (hX_meas_t n ⟨T, right_mem_Icc.mpr hT0⟩)).aestronglyMeasurable
        (max C_g 0) (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using (hg_bdd _ _).trans (le_max_left _ _))
    refine ⟨hrun_n_int.integral_prod_left.add hterm_n_int, ?_⟩
    rw [integral_add hrun_n_int.integral_prod_left hterm_n_int,
      MeasureTheory.integral_integral_swap hrun_n_int,
      indivLawCost_def, dite_eq_left hT0]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      have hcont_t : Continuous (runCost t) :=
        hrun_cont.comp (continuous_const.prodMk continuous_id)
      rw [← hmarg n (Set.projIcc 0 T hT0 t),
        integral_map (hX_meas_t n (Set.projIcc 0 T hT0 t)).aemeasurable
          hcont_t.aestronglyMeasurable]
    · rw [← hmarg n ⟨T, right_mem_Icc.mpr hT0⟩,
        integral_map (hX_meas_t n ⟨T, right_mem_Icc.mpr hT0⟩).aemeasurable
          hterm_cont.aestronglyMeasurable]
  have hB_int : Integrable (fun ω ↦ (1 / (N : ℝ)) * ∑ n : Fin N, indivTraj n ω) P :=
    (integrable_finset_sum_real _ fun n _ ↦ (hindiv_n n).1).const_mul _
  have hPartB : (∫ ω, (1 / (N : ℝ)) * ∑ n : Fin N, indivTraj n ω ∂P) =
      indivLawCost T l c g α m := by
    rw [integral_const_mul, integral_finset_sum_real _ fun n _ ↦ (hindiv_n n).1]
    simp only [fun n ↦ (hindiv_n n).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hN_ne]
  rw [meanFieldCost_def, nAgentEmpiricalCost_def, dite_eq_left hT0,
    integral_add hA_int hB_int, hPartB]
  exact add_le_add_left hPartA _

end CostFunctionals

end Papers.arxiv_2511_01500.MeanFieldPDMP
