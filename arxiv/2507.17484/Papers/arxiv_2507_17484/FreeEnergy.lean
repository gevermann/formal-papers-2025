module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import Papers.arxiv_2507_17484.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.HomDensity
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import PaperLib.Combinatorics.DenseGraphLimits.ChatterjeeVaradhan
import PaperLib.Probability.LargeDeviations.Varadhan
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Chatterjee–Diaconis Free-Energy Limits and Scalar Variational Reductions

Formalization under standard Lean axioms of the limiting free-energy theorems for ERGMs used in
`arXiv:2507.17484v1` (*A standard CLT for triangles in a class of ERGs*, E. Magnanini and
G. Passuello).

## Main declarations

* `ergGraphonObj`, `ergGraphonObj_mk`, `tendsto_div_sq_log_sum_exp_of_graphonPotential`,
  `tendsto_ergFreeEnergy`, `tendsto_ergFreeEnergy_eq_sSup_graphon`: graphon Varadhan limit.
* `homDensity_le_integral_pow_card_edgeFinset`,
  `homDensity_eq_integral_of_card_edgeFinset_eq_one`, `sSup_ergGraphonObj_eq_of_nonneg`,
  `tendsto_ergFreeEnergy_of_nonneg`, `exists_maximizer_scalar`: nonnegative scalar reduction.
* `sSup_edgeTriangleGraphonObj_eq`, `tendsto_edgeTriangleFreeEnergy`, `tendsto_modFreeEnergy`,
  `exists_maximizer_edgeTriangle`: edge-triangle limits ($\alpha > -2$).
* `tendsto_freeEnergy_three_graphs`, `tendsto_ergFreeEnergy3p`, `tendsto_modFreeEnergy3p`,
  `exists_maximizer_threeParam`: 3-parameter ERGM limits.

## Source correspondence

* Section 2.1
  — `tendsto_edgeTriangleFreeEnergy`, `tendsto_modFreeEnergy`, `exists_maximizer_edgeTriangle`.
* Section 2.2 (lines 344–352) —
  `tendsto_freeEnergy_three_graphs`, `tendsto_ergFreeEnergy3p`, `tendsto_modFreeEnergy3p`,
  `exists_maximizer_threeParam`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.DenseGraphLimits
  TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_17484

/-! ### Section 1: Graphon Variational Functional and General Varadhan Limit -/

section VaradhanLimit

private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem one_half_mem_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num

private theorem halfI_mem_Ioo : (halfI : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [halfI]; norm_num

private theorem bernoulliRate_half_eq (u : ℝ) :
    bernoulliRate (1 / 2 : ℝ) u =
      Real.log 2 / 2 + (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  rw [bernoulliRate_half, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change (1 / 2 : ℝ) * (Real.log 2 - (-u * Real.log u + -(1 - u) * Real.log (1 - u))) = _; ring

private theorem integrable_negBinEntropy_graphon (W : Graphon I (volume : Measure I)) :
    Integrable (fun z : I × I ↦ W z.1 z.2 * Real.log (W z.1 z.2) +
      (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) (volume.prod volume) := by
  have hcont : Continuous (fun u : ℝ ↦ u * Real.log u + (1 - u) * Real.log (1 - u)) :=
    Real.continuous_mul_log.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact (integrable_const C).mono' (hcont.measurable.comp W.measurable).aestronglyMeasurable
    (ae_of_all _ fun z ↦ hC (W z.1 z.2) (W.mem_Icc z.1 z.2))

private theorem graphonRate_half_eq (W : Graphon I (volume : Measure I)) :
    graphonRate (1 / 2 : ℝ) W = Real.log 2 / 2 + (1 / 2 : ℝ) * ∫ z : I × I,
      (W z.1 z.2 * Real.log (W z.1 z.2) +
        (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume) := by
  rw [graphonRate_def]
  have hcongr : (fun z : I × I ↦ bernoulliRate (1 / 2 : ℝ) (W z.1 z.2)) = fun z : I × I ↦
      Real.log 2 / 2 + (1 / 2 : ℝ) * (W z.1 z.2 * Real.log (W z.1 z.2) +
        (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) :=
    funext fun z ↦ bernoulliRate_half_eq (W z.1 z.2)
  rw [hcongr, integral_add (integrable_const _)
    ((integrable_negBinEntropy_graphon W).const_mul (1 / 2 : ℝ)), integral_const_mul]; simp

private theorem tendsto_choose_two_div_sq :
    Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hhalf : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (1 : ℝ) / (2 * (n : ℝ))) atTop
      (𝓝 ((1 : ℝ) / 2 - 0 / 2)) := tendsto_const_nhds.sub
    ((tendsto_one_div_atTop_nhds_zero_nat.div_const 2).congr fun n ↦ by ring)
  rw [zero_div, sub_zero] at hhalf
  refine hhalf.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := (by exact_mod_cast hnat : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ))
    rwa [Nat.cast_sub hn, Nat.cast_one] at h
  field_simp [hn0]; linarith

private theorem tendsto_inv_sq_nnreal :
    Tendsto (fun n : ℕ ↦ ((n : NNReal) ^ 2)⁻¹) atTop (𝓝 (0 : ℝ≥0)) := by
  rw [← NNReal.tendsto_coe]
  have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    tendsto_one_div_atTop_nhds_zero_nat.pow 2
  rw [zero_pow two_ne_zero] at h2; exact h2.congr fun n ↦ by simp [one_div, inv_pow]

private theorem sum_eq_two_pow_mul_integral_binomialRandom_half (n : ℕ)
    (f : SimpleGraph (Fin n) → ℝ) : ∑ G : SimpleGraph (Fin n), f G =
      (2 : ℝ) ^ (n.choose 2) * ∫ G, f G ∂(SimpleGraph.binomialRandom (Fin n) halfI) := by
  classical
  have hsingle : ∀ G : SimpleGraph (Fin n),
      (SimpleGraph.binomialRandom (Fin n) halfI).real {G} = (2 : ℝ)⁻¹ ^ (n.choose 2) := fun G ↦ by
    have hp_val : (halfI : ℝ) = (2 : ℝ)⁻¹ := by norm_num [halfI]
    have hsig_val : (σ halfI : ℝ) = (2 : ℝ)⁻¹ := by rw [unitInterval.coe_symm_eq, hp_val]; norm_num
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq
        (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
    rw [Measure.real, SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, hp_val, hsig_val, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_add, Nat.add_sub_of_le hle]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, hsingle, ← Finset.mul_sum, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (n.choose 2) ≠ 0), one_mul]

private theorem varadhanDual_graphonRate_half_eq_coe (Φ : GraphonSpaceI →ᵇ ℝ) :
    varadhanDual (graphonRateENNReal halfI) Φ = ((sSup (Set.range fun x : GraphonSpaceI ↦
      Φ x - graphonRateOnSpace (1 / 2 : ℝ) x) : ℝ) : EReal) := by
  let f : GraphonSpaceI → ℝ := fun x ↦ Φ x - graphonRateOnSpace (1 / 2 : ℝ) x
  have hbdd : BddAbove (Set.range f) := ⟨‖Φ‖, by
    rintro _ ⟨x, rfl⟩
    have h1 := (abs_le.mp (Φ.norm_coe_le_norm x)).2
    have h2 := graphonRateOnSpace_nonneg one_half_mem_Ioo x
    dsimp only [f]; linarith⟩
  rw [varadhanDual_eq_sSup_range, show (fun x : GraphonSpaceI ↦
      (Φ x : EReal) - (graphonRateENNReal halfI x : EReal)) = fun x ↦ (f x : EReal) from
    funext fun x ↦ by
      rw [graphonRateENNReal_of_mem_Ioo halfI_mem_Ioo x, EReal.coe_ennreal_ofReal,
        show (halfI : ℝ) = 1 / 2 from rfl,
        max_eq_left (graphonRateOnSpace_nonneg one_half_mem_Ioo x), ← EReal.coe_sub]]
  refine le_antisymm
    (sSup_le fun _ ⟨x, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨x, rfl⟩)) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨a, ha_lo, ha_hi⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨_, ⟨x, rfl⟩, hax⟩ := (lt_csSup_iff hbdd
    ⟨f (SeparationQuotient.mk (Graphon.const volume 0)), ⟨_, rfl⟩⟩).1
    (EReal.coe_lt_coe_iff.1 ha_hi)
  exact not_lt.2 hax.le (EReal.coe_lt_coe_iff.1
    ((le_sSup (s := Set.range fun x : GraphonSpaceI ↦ (f x : EReal)) ⟨x, rfl⟩).trans_lt ha_lo))

private theorem add_sSup_range {α : Type*} [Nonempty α] (c : ℝ) (f : α → ℝ)
    (hbdd : BddAbove (Set.range f)) :
    c + sSup (Set.range f) = sSup (Set.range fun x ↦ c + f x) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove (Set.range fun x ↦ c + f x) :=
    ⟨c + M, by rintro _ ⟨x, rfl⟩; linarith [hM ⟨x, rfl⟩]⟩
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨x, hEq⟩ ↦ hEq ▸
    add_le_add_right (le_csSup ⟨M, hM⟩ ⟨x, rfl⟩) c)
  have hle : sSup (Set.range f) ≤ sSup (Set.range fun x ↦ c + f x) - c :=
    csSup_le (Set.range_nonempty _) fun _ ⟨x, hEq⟩ ↦ (hEq ▸ by linarith [le_csSup hbdd' ⟨x, rfl⟩])
  linarith

/-- **Graphon-space Varadhan limit**: if $\mathcal{H}_n(G) = n^2 \Phi([W_G])$ eventually for a
bounded continuous potential $\Phi$ on `GraphonSpaceI`, then $\frac{1}{n^2}\ln \sum_G
e^{\mathcal{H}_n(G)}$ converges to $\sup_{[W]}(\Phi([W]) + \frac{1}{2}\ln 2 - I_{1/2}([W]))$. -/
theorem tendsto_div_sq_log_sum_exp_of_graphonPotential
    (Φ : GraphonSpaceI →ᵇ ℝ) (ℋ : ∀ n : ℕ, SimpleGraph (Fin n) → ℝ)
    (hℋ : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      ℋ n G = (n : ℝ) ^ 2 * Φ (SeparationQuotient.mk (finiteGraphGraphon G))) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        Real.log (∑ G : SimpleGraph (Fin n), Real.exp (ℋ n G))) atTop
      (𝓝 (sSup (Set.range fun x : GraphonSpaceI ↦
        Φ x + Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x))) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n : NNReal) ^ 2)⁻¹
  let J : ℕ → ℝ := fun n ↦
    ∫ W : GraphonSpaceI, Real.exp (Φ W / (ε n : ℝ)) ∂(binomialRandomGraphonLaw halfI n)
  have hJ_eq (n : ℕ) : J n = ∫ G : SimpleGraph (Fin n),
      Real.exp (Φ (SeparationQuotient.mk (finiteGraphGraphon G)) / (ε n : ℝ))
        ∂(SimpleGraph.binomialRandom (Fin n) halfI) := by
    dsimp only [J]; rw [binomialRandomGraphonLaw_def]
    exact integral_map (measurable_mk_finiteGraphGraphon n).aemeasurable
      (Real.continuous_exp.comp (Φ.continuous.div_const (ε n : ℝ))).measurable.aestronglyMeasurable
  have hvar := (hasLDP_binomialRandomGraphonLaw halfI).tendsto_varadhan_integral_boundedContinuous
    tendsto_inv_sq_nnreal ((eventually_ge_atTop 1).mono fun _ hn ↦
      inv_pos.2 (pow_pos (Nat.cast_pos.2 hn) 2)) Φ
  rw [varadhanDual_graphonRate_half_eq_coe] at hvar
  have hJ_pos : ∀ᶠ n : ℕ in atTop, 0 < J n := (eventually_ge_atTop 1).mono fun n _ ↦ by
    have hsum := sum_eq_two_pow_mul_integral_binomialRandom_half n
      (fun G ↦ Real.exp (Φ (SeparationQuotient.mk (finiteGraphGraphon G)) / (ε n : ℝ)))
    rw [hJ_eq n]; exact pos_of_mul_pos_right
      (hsum ▸ Finset.sum_pos (fun G _ ↦ Real.exp_pos _) Finset.univ_nonempty) (by positivity)
  have hvar_real : Tendsto (fun n ↦ (ε n : ℝ) * Real.log (J n)) atTop
      (𝓝 (sSup (Set.range fun x : GraphonSpaceI ↦ Φ x - graphonRateOnSpace (1 / 2 : ℝ) x))) := by
    rw [← EReal.tendsto_coe]; refine hvar.congr' (hJ_pos.mono fun n hn ↦ ?_)
    dsimp only [J] at hn ⊢; rw [ENNReal.log_ofReal_of_pos hn, ← EReal.coe_mul]
  have hsum_lim := (tendsto_choose_two_div_sq.mul_const (Real.log 2)).add hvar_real
  have hbdd_f : BddAbove (Set.range fun x : GraphonSpaceI ↦
      Φ x - graphonRateOnSpace (1 / 2 : ℝ) x) := ⟨‖Φ‖, by
    rintro _ ⟨x, rfl⟩
    linarith [(abs_le.mp (Φ.norm_coe_le_norm x)).2, graphonRateOnSpace_nonneg one_half_mem_Ioo x]⟩
  rw [@add_sSup_range GraphonSpaceI ⟨SeparationQuotient.mk (Graphon.const volume 0)⟩
      ((1 / 2 : ℝ) * Real.log 2) _ hbdd_f,
    show (fun x : GraphonSpaceI ↦ (1 / 2 : ℝ) * Real.log 2 +
        (Φ x - graphonRateOnSpace (1 / 2 : ℝ) x)) =
      fun x ↦ Φ x + Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x from
      funext fun _ ↦ by ring] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [hℋ, hJ_pos, eventually_ge_atTop 1] with n hnℋ hnJ _hn1
  have hint_eq : J n = ∫ G : SimpleGraph (Fin n),
      Real.exp (ℋ n G) ∂(SimpleGraph.binomialRandom (Fin n) halfI) := by
    rw [hJ_eq n]; refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
    dsimp only; rw [hnℋ G, show (ε n : ℝ) = ((n : ℝ) ^ 2)⁻¹ by simp [ε], div_inv_eq_mul, mul_comm]
  have hpart : ∑ G : SimpleGraph (Fin n), Real.exp (ℋ n G) = (2 : ℝ) ^ (n.choose 2) * J n := by
    rw [hint_eq, sum_eq_two_pow_mul_integral_binomialRandom_half]
  rw [hpart, Real.log_mul (by positivity) hnJ.ne', Real.log_pow,
    show (ε n : ℝ) = 1 / (n : ℝ) ^ 2 by simp [ε, one_div]]; ring

/-- Graphon-space variational free-energy objective for the $k$-parameter ERGM. -/
noncomputable def ergGraphonObj {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ)
    (x : GraphonSpaceI) : ℝ :=
  (∑ j, β j * homDensityOnSpace (H j) x) + Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x

theorem ergGraphonObj_def {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ)
    (x : GraphonSpaceI) : ergGraphonObj H β x =
      (∑ j, β j * homDensityOnSpace (H j) x) + Real.log 2 / 2 -
        graphonRateOnSpace (1 / 2 : ℝ) x := by rfl

/-- Representative evaluation of `ergGraphonObj` via the binary entropy integral. -/
theorem ergGraphonObj_mk {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ)
    (W : Graphon I (volume : Measure I)) :
    ergGraphonObj H β (SeparationQuotient.mk W) = (∑ j, β j * homDensity (H j) W) -
      (1 / 2 : ℝ) * ∫ z : I × I, (W z.1 z.2 * Real.log (W z.1 z.2) +
        (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume) := by
  rw [ergGraphonObj_def, graphonRateOnSpace_mk, graphonRate_half_eq]; simp_rw [homDensityOnSpace_mk]
  ring

/-- **General Chatterjee–Diaconis variational limit (graphon-space form)**. -/
theorem tendsto_ergFreeEnergy {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ) :
    Tendsto (fun n ↦ ergFreeEnergy n H β) atTop (𝓝 (sSup (Set.range (ergGraphonObj H β)))) := by
  let Φ : GraphonSpaceI →ᵇ ℝ := ∑ j : Fin k, β j • homDensityBCF (H j)
  have hΦ : ∀ x : GraphonSpaceI, Φ x = ∑ j : Fin k, β j * homDensityOnSpace (H j) x := fun x ↦ by
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, homDensityBCF_apply]
  have hlim := tendsto_div_sq_log_sum_exp_of_graphonPotential Φ
    (fun n G ↦ ergHamiltonian n H β G) ((eventually_ge_atTop 1).mono fun n hn G ↦ by
      rw [ergHamiltonian_def, hΦ]; exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [homDensityOnSpace_mk, homDensity_finiteGraphGraphon (H j) hn G]))
  rw [show (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
      Real.log (∑ G : SimpleGraph (Fin n), Real.exp (ergHamiltonian n H β G))) =
    fun n ↦ ergFreeEnergy n H β from funext fun n ↦ by
      rw [ergFreeEnergy_def, ergPartitionFun_def],
    show (Set.range fun x : GraphonSpaceI ↦
      Φ x + Real.log 2 / 2 - graphonRateOnSpace (1 / 2 : ℝ) x) =
    Set.range (ergGraphonObj H β) from by ext y; simp [ergGraphonObj_def, hΦ]] at hlim
  exact hlim

/-- **General Chatterjee–Diaconis variational limit (integral form over `Graphon I volume`)**. -/
theorem tendsto_ergFreeEnergy_eq_sSup_graphon {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ) :
    Tendsto (fun n ↦ ergFreeEnergy n H β) atTop
      (𝓝 (sSup (Set.range fun W : Graphon I (volume : Measure I) ↦
        (∑ j, β j * homDensity (H j) W) - (1 / 2 : ℝ) * ∫ z : I × I,
          (W z.1 z.2 * Real.log (W z.1 z.2) +
            (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume)))) := by
  rw [← show Set.range (ergGraphonObj H β) =
      Set.range fun W : Graphon I (volume : Measure I) ↦ (∑ j, β j * homDensity (H j) W) -
        (1 / 2 : ℝ) * ∫ z : I × I, (W z.1 z.2 * Real.log (W z.1 z.2) +
          (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume) from by
    ext y; constructor
    · rintro ⟨x, rfl⟩; obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
      exact ⟨W, (ergGraphonObj_mk H β W).symm⟩
    · rintro ⟨W, rfl⟩; exact ⟨SeparationQuotient.mk W, ergGraphonObj_mk H β W⟩]
  exact tendsto_ergFreeEnergy H β

end VaradhanLimit

/-! ### Section 2: Scalar Reduction for Nonnegative Higher-Order Couplings -/

section NonnegReduction

/-- **Edge-power AM–GM inequality for graphon homomorphism densities**:
$t(F, W) \le \iint W(x, y)^{|E(F)|}\,d\mu(x)\,d\mu(y)$. -/
theorem homDensity_le_integral_pow_card_edgeFinset
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon Ω μ) :
    homDensity F W ≤ ∫ z : Ω × Ω, (W z.1 z.2) ^ F.edgeFinset.card ∂(μ.prod μ) := by
  set m : ℕ := F.edgeFinset.card
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [homDensity_def]; simp [hm0, Finset.card_eq_zero.1 hm0]
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hpt : ∀ x : V → Ω, ∏ e ∈ F.edgeFinset, edgeFactor W x e ≤
      (1 / (m : ℝ)) * ∑ e ∈ F.edgeFinset, (edgeFactor W x e) ^ m := fun x ↦ by
    have hgm := Real.geom_mean_le_arith_mean_weighted F.edgeFinset
      (fun _ ↦ (1 : ℝ) / (m : ℝ)) (fun e ↦ (edgeFactor W x e) ^ m) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; change (m : ℝ) * (1 / (m : ℝ)) = 1; field_simp)
      (fun e _ ↦ pow_nonneg (edgeFactor_nonneg W x e) m)
    have hprod : ∏ e ∈ F.edgeFinset, ((edgeFactor W x e) ^ m) ^ ((1 : ℝ) / (m : ℝ)) =
        ∏ e ∈ F.edgeFinset, edgeFactor W x e := Finset.prod_congr rfl fun e _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (edgeFactor_nonneg W x e),
        mul_one_div_cancel hm_real.ne', Real.rpow_one]
    rw [hprod, ← Finset.mul_sum] at hgm; exact hgm
  have hint_edge : ∀ e : Sym2 V,
      Integrable (fun x : V → Ω ↦ (edgeFactor W x e) ^ m) (Measure.pi fun _ : V ↦ μ) := fun e ↦
    (integrable_const (1 : ℝ)).mono' ((measurable_edgeFactor W e).pow_const m).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (edgeFactor_nonneg W x e) m)]
        exact pow_le_one₀ (edgeFactor_nonneg W x e) (edgeFactor_le_one W x e))
  have heach : ∀ e ∈ F.edgeFinset,
      ∫ x : V → Ω, (edgeFactor W x e) ^ m ∂(Measure.pi fun _ : V ↦ μ) =
        ∫ z : Ω × Ω, (W z.1 z.2) ^ m ∂(μ.prod μ) := fun e he ↦ by
    have hnd : ¬e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset he
    induction e using Sym2.ind with
    | _ a b =>
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : V ↦ μ)
        (fun h ↦ hnd (Sym2.mk_isDiag_iff.2 h))
      have hmeas : AEStronglyMeasurable (fun z : Ω × Ω ↦ (W z.1 z.2) ^ m) (μ.prod μ) :=
        (W.measurable.pow_const m).aestronglyMeasurable
      rw [show (fun x : V → Ω ↦ (edgeFactor W x s(a, b)) ^ m) = fun x ↦ (W (x a) (x b)) ^ m from
        funext fun x ↦ by rw [edgeFactor_mk], ← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
  calc homDensity F W
      ≤ ∫ x : V → Ω, (1 / (m : ℝ)) * ∑ e ∈ F.edgeFinset, (edgeFactor W x e) ^ m
          ∂(Measure.pi fun _ : V ↦ μ) := by
        rw [homDensity_def]; exact integral_mono (integrable_homDensity_integrand F W)
          ((integrable_finsetSum _ fun e _ ↦ hint_edge e).const_mul _) hpt
    _ = (1 / (m : ℝ)) * ∑ e ∈ F.edgeFinset,
          ∫ x : V → Ω, (edgeFactor W x e) ^ m ∂(Measure.pi fun _ : V ↦ μ) := by
        rw [integral_const_mul, integral_finsetSum _ fun e _ ↦ hint_edge e]
    _ = ∫ z : Ω × Ω, (W z.1 z.2) ^ m ∂(μ.prod μ) := by
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        change (1 / (m : ℝ) * (m : ℝ)) * ∫ z : Ω × Ω, (W z.1 z.2) ^ m ∂(μ.prod μ) = _
        rw [one_div_mul_cancel hm_real.ne', one_mul]

/-- When `F` has exactly one edge, $t(F, W) = \iint W(x, y)\,d\mu(x)\,d\mu(y)$. -/
theorem homDensity_eq_integral_of_card_edgeFinset_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Type*} [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : F.edgeFinset.card = 1) (W : Graphon Ω μ) :
    homDensity F W = ∫ z : Ω × Ω, W z.1 z.2 ∂(μ.prod μ) := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hF
  have hnd : ¬e.IsDiag :=
    SimpleGraph.not_isDiag_of_mem_edgeFinset (by rw [he]; exact Finset.mem_singleton_self e)
  induction e using Sym2.ind with
  | _ a b =>
    have hmp := TauCeti.measurePreserving_eval_pair (fun _ : V ↦ μ)
      (fun h ↦ hnd (Sym2.mk_isDiag_iff.2 h))
    have hmeas : AEStronglyMeasurable (fun z : Ω × Ω ↦ W z.1 z.2) (μ.prod μ) :=
      W.measurable.aestronglyMeasurable
    rw [homDensity_def, he]; simp_rw [Finset.prod_singleton, edgeFactor_mk]; rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

private theorem homDensity_eq_integral_of_card_edgeFinset_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Type*} [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj]
    (hF : F.edgeFinset.card = 0) (W : Graphon Ω μ) :
    homDensity F W = ∫ z : Ω × Ω, (W z.1 z.2) ^ 0 ∂(μ.prod μ) := by
  rw [homDensity_def]; simp [Finset.card_eq_zero.1 hF]

private theorem integrable_graphon_pow (W : Graphon I (volume : Measure I)) (m : ℕ) :
    Integrable (fun z : I × I ↦ (W z.1 z.2) ^ m) (volume.prod volume) :=
  (integrable_const (1 : ℝ)).mono' (W.measurable.pow_const m).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (W.nonneg z.1 z.2) m)]
      exact pow_le_one₀ (W.nonneg z.1 z.2) (W.le_one z.1 z.2))

private theorem continuous_scalarObj {k : ℕ} (e : Fin k → ℕ) (β : Fin k → ℝ) :
    Continuous (fun u : ℝ ↦ (∑ j, β j * u ^ e j) -
      (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) :=
  (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_pow (e j))).sub
    (continuous_const.mul (Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))))

/-- Scalar reduction for `ergGraphonObj` when all couplings of graphs with $\ge 2$ edges are
nonnegative. -/
theorem sSup_ergGraphonObj_eq_of_nonneg {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ)
    (hβ : ∀ j, (H j).edgeFinset.card ≤ 1 ∨ 0 ≤ β j) :
    sSup (Set.range (ergGraphonObj H β)) =
      sSup ((fun u : ℝ ↦ (∑ j, β j * u ^ (H j).edgeFinset.card) -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1) := by
  let e : Fin k → ℕ := fun j ↦ (H j).edgeFinset.card
  let g : ℝ → ℝ := fun u ↦ (∑ j, β j * u ^ e j) -
    (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))
  have hg_bdd : BddAbove (g '' Set.Icc 0 1) :=
    (isCompact_Icc.image (continuous_scalarObj e β)).bddAbove
  have hS_bdd : BddAbove (Set.range (ergGraphonObj H β)) := ⟨(∑ j, |β j|) + Real.log 2 / 2, by
    rintro _ ⟨x, rfl⟩; rw [ergGraphonObj_def]
    have h1 : ∑ j, β j * homDensityOnSpace (H j) x ≤ ∑ j, |β j| :=
      Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg (homDensityOnSpace_nonneg (H j) x)]
        exact mul_le_of_le_one_right (abs_nonneg _) (homDensityOnSpace_le_one (H j) x)
    linarith [graphonRateOnSpace_nonneg one_half_mem_Ioo x]⟩
  refine le_antisymm
    (csSup_le ⟨_, ⟨SeparationQuotient.mk (Graphon.const volume 0), rfl⟩⟩ ?_)
    (csSup_le (Set.Nonempty.image g ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) ?_)
  · rintro _ ⟨x, rfl⟩; obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x; rw [ergGraphonObj_mk]
    have hterm : ∀ j : Fin k, β j * homDensity (H j) W ≤
        β j * ∫ z : I × I, (W z.1 z.2) ^ e j ∂(volume.prod volume) := fun j ↦ by
      rcases hβ j with hcard | hnn
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
        · rw [homDensity_eq_integral_of_card_edgeFinset_eq_zero h0 W]; simp [e, h0]
        · rw [homDensity_eq_integral_of_card_edgeFinset_eq_one h1 W]; simp [e, h1]
      · exact mul_le_mul_of_nonneg_left (homDensity_le_integral_pow_card_edgeFinset (H j) W) hnn
    have hint_sum : Integrable (fun z : I × I ↦ ∑ j : Fin k, β j * (W z.1 z.2) ^ e j)
        (volume.prod volume) :=
      integrable_finsetSum _ fun j _ ↦ (integrable_graphon_pow W (e j)).const_mul _
    have hint_ent := (integrable_negBinEntropy_graphon W).const_mul (1 / 2 : ℝ)
    have hsum_eq : (∑ j, β j * ∫ z : I × I, (W z.1 z.2) ^ e j ∂(volume.prod volume)) =
        ∫ z : I × I, (∑ j, β j * (W z.1 z.2) ^ e j) ∂(volume.prod volume) := by
      rw [integral_finsetSum _ fun j _ ↦ (integrable_graphon_pow W (e j)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    calc (∑ j, β j * homDensity (H j) W) - (1 / 2 : ℝ) * ∫ z : I × I,
          (W z.1 z.2 * Real.log (W z.1 z.2) +
            (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume)
        ≤ ∫ z : I × I, g (W z.1 z.2) ∂(volume.prod volume) := by
          rw [show ∫ z : I × I, g (W z.1 z.2) ∂(volume.prod volume) =
            (∑ j, β j * ∫ z : I × I, (W z.1 z.2) ^ e j ∂(volume.prod volume)) -
              (1 / 2 : ℝ) * ∫ z : I × I, (W z.1 z.2 * Real.log (W z.1 z.2) +
                (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume) by
            dsimp only [g]; rw [integral_sub hint_sum hint_ent, integral_const_mul, ← hsum_eq]]
          exact sub_le_sub_right (Finset.sum_le_sum fun j _ ↦ hterm j) _
      _ ≤ sSup (g '' Set.Icc 0 1) := (integral_mono (hint_sum.sub hint_ent) (integrable_const _)
          fun z ↦ le_csSup hg_bdd ⟨W z.1 z.2, W.mem_Icc z.1 z.2, rfl⟩).trans_eq (by simp)
  · rintro _ ⟨u, hu, rfl⟩
    have hval : ergGraphonObj H β (SeparationQuotient.mk (Graphon.const volume (⟨u, hu⟩ : I))) =
        g u := by rw [ergGraphonObj_mk]; simp [g, e]
    change g u ≤ sSup (Set.range (ergGraphonObj H β)); rw [← hval]; exact le_csSup hS_bdd ⟨_, rfl⟩

/-- **Chatterjee–Diaconis scalar variational limit**: when every graph with $\ge 2$ edges has
$\beta_j \ge 0$, `ergFreeEnergy n H β` converges to the 1-dimensional supremum over $[0, 1]$. -/
theorem tendsto_ergFreeEnergy_of_nonneg {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj] (β : Fin k → ℝ)
    (hβ : ∀ j, (H j).edgeFinset.card ≤ 1 ∨ 0 ≤ β j) :
    Tendsto (fun n ↦ ergFreeEnergy n H β) atTop
      (𝓝 (sSup ((fun u : ℝ ↦ (∑ j, β j * u ^ (H j).edgeFinset.card) -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  rw [← sSup_ergGraphonObj_eq_of_nonneg H β hβ]; exact tendsto_ergFreeEnergy H β

end NonnegReduction

/-! ### Section 3: General Scalar Maximizer and Euler–Lagrange Fixed-Point Equation -/

section ScalarMaximizer

private lemma scalarObj_not_max_at_zero {k : ℕ} (e : Fin k → ℕ) (β : Fin k → ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ((∑ j, β j * (0 : ℝ) ^ e j) -
        (1 / 2 : ℝ) * ((0 : ℝ) * Real.log 0 + (1 - 0) * Real.log (1 - 0))) <
      ((∑ j, β j * δ ^ e j) - (1 / 2 : ℝ) * (δ * Real.log δ + (1 - δ) * Real.log (1 - δ))) := by
  let C : ℝ := ∑ j, |β j|; let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-2 * (C + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hpoly : |(∑ j, β j * δ ^ e j) - (∑ j, β j * (0 : ℝ) ^ e j)| ≤ C * δ := by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [C]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_sub, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases Nat.eq_zero_or_pos (e j) with hj0 | hj_pos
    · rw [hj0, pow_zero, pow_zero, sub_self, abs_zero]; exact hδ0.le
    · rw [zero_pow hj_pos.ne', sub_zero, abs_of_nonneg (pow_nonneg hδ0.le _)]
      exact pow_le_of_le_one hδ0.le hδ1.le hj_pos.ne'
  have h1mδ := Real.mul_log_nonpos (by linarith : 0 ≤ 1 - δ) (by linarith)
  have hln := mul_le_mul_of_nonneg_left
    ((Real.log_le_log hδ0 (min_le_right _ _)).trans_eq (Real.log_exp _)) hδ0.le
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩; simp only [zero_mul, sub_zero, Real.log_one, mul_zero, add_zero]
  linarith [(abs_le.mp hpoly).1]

private lemma scalarObj_not_max_at_one {k : ℕ} (e : Fin k → ℕ) (β : Fin k → ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ((∑ j, β j * (1 : ℝ) ^ e j) -
        (1 / 2 : ℝ) * ((1 : ℝ) * Real.log 1 + (1 - 1) * Real.log (1 - 1))) <
      ((∑ j, β j * (1 - δ) ^ e j) - (1 / 2 : ℝ) *
        ((1 - δ) * Real.log (1 - δ) + (1 - (1 - δ)) * Real.log (1 - (1 - δ)))) := by
  let C : ℝ := ∑ j, |β j| * (e j : ℝ); let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-2 * (C + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hpow : ∀ m : ℕ, |((1 - δ) ^ m : ℝ) - 1| ≤ (m : ℝ) * δ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hle1 : |1 - δ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      rw [show (1 - δ) ^ (m + 1) - 1 = (1 - δ) * ((1 - δ) ^ m - 1) - δ by ring]
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_pos hδ0]
        calc |1 - δ| * |(1 - δ) ^ m - 1| + δ ≤ 1 * ((m : ℝ) * δ) + δ :=
              add_le_add (mul_le_mul hle1 ih (abs_nonneg _) zero_le_one) le_rfl
          _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring)
  have hpoly : |(∑ j, β j * (1 - δ) ^ e j) - (∑ j, β j * (1 : ℝ) ^ e j)| ≤ C * δ := by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [C]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, one_pow]
    exact (mul_le_mul_of_nonneg_left (hpow (e j)) (abs_nonneg _)).trans_eq (by ring)
  have h1mδ := Real.mul_log_nonpos (by linarith : 0 ≤ 1 - δ) (by linarith)
  have hln := mul_le_mul_of_nonneg_left
    ((Real.log_le_log hδ0 (min_le_right _ _)).trans_eq (Real.log_exp _)) hδ0.le
  refine ⟨δ, ⟨hδ0, hδ1⟩, ?_⟩
  rw [show 1 - (1 - δ) = δ by ring]
  simp only [Real.log_one, mul_zero, sub_self]; linarith [(abs_le.mp hpoly).1]

/-- **Existence of an interior scalar maximizer and Euler–Lagrange fixed-point equation**. -/
theorem exists_maximizer_scalar {k : ℕ} (e : Fin k → ℕ) (β : Fin k → ℝ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1)) /
        (1 + Real.exp (2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1))) = u ∧
      sSup ((fun v : ℝ ↦ (∑ j, β j * v ^ e j) -
        (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v))) '' Set.Icc 0 1) =
        (∑ j, β j * u ^ e j) - (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  let g : ℝ → ℝ := fun v ↦
    (∑ j, β j * v ^ e j) - (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v))
  have hg_cont : Continuous g := continuous_scalarObj e β
  obtain ⟨u, hu_mem, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ hg_cont.continuousOn
  have hu_ne0 : u ≠ 0 := by
    rintro rfl; obtain ⟨δ, hδ, hlt⟩ := scalarObj_not_max_at_zero e β
    exact absurd (hu_max ⟨hδ.1.le, hδ.2.le⟩) (not_le.2 hlt)
  have hu_ne1 : u ≠ 1 := by
    rintro rfl; obtain ⟨δ, hδ, hlt⟩ := scalarObj_not_max_at_one e β
    exact absurd (hu_max ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) (not_le.2 hlt)
  have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu_mem.1 hu_ne0.symm, lt_of_le_of_ne hu_mem.2 hu_ne1⟩
  have hderiv_poly : HasDerivAt (fun v : ℝ ↦ ∑ j, β j * v ^ e j)
      (∑ j, β j * (e j : ℝ) * u ^ (e j - 1)) u :=
    (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hasDerivAt_pow (e j) u).const_mul (β j))).congr_deriv
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  have h2 : HasDerivAt (fun v : ℝ ↦ (1 - v) * Real.log (1 - v)) (-(Real.log (1 - u) + 1)) u :=
    ((Real.hasDerivAt_mul_log (sub_ne_zero.2 hu_ne1.symm)).comp u
      ((hasDerivAt_id u).const_sub 1)).congr_deriv (by ring)
  have hderiv_ent : HasDerivAt (fun v : ℝ ↦ v * Real.log v + (1 - v) * Real.log (1 - v))
      (Real.log u - Real.log (1 - u)) u :=
    ((Real.hasDerivAt_mul_log hu_ne0).add h2).congr_deriv (by ring)
  have hdz := (hu_max.isLocalMax (Icc_mem_nhds hu_Ioo.1 hu_Ioo.2)).hasDerivAt_eq_zero
    (hderiv_poly.sub (hderiv_ent.const_mul (1 / 2 : ℝ)))
  have hexp_eq : Real.exp (2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1)) = u / (1 - u) := by
    rw [← show Real.log (u / (1 - u)) = 2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1) by
      rw [Real.log_div hu_Ioo.1.ne' (sub_pos.2 hu_Ioo.2).ne']; linarith,
      Real.exp_log (div_pos hu_Ioo.1 (sub_pos.2 hu_Ioo.2))]
  have hfp : Real.exp (2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1)) /
      (1 + Real.exp (2 * ∑ j, β j * (e j : ℝ) * u ^ (e j - 1))) = u := by
    rw [hexp_eq]; have h1u : 1 - u ≠ 0 := (sub_pos.2 hu_Ioo.2).ne'; field_simp; ring
  exact ⟨u, hu_Ioo, hfp, le_antisymm
    (csSup_le (Set.Nonempty.image g ⟨u, hu_mem⟩) (by rintro _ ⟨v, hv, rfl⟩; exact hu_max hv))
    (le_csSup (isCompact_Icc.image hg_cont).bddAbove ⟨u, hu_mem, rfl⟩)⟩

end ScalarMaximizer

/-! ### Section 4: Chatterjee–Diaconis Theorem 6.1 and Edge-Triangle Free Energy -/

section EdgeTriangleNegativeAlpha

private noncomputable def logistic (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

private theorem logistic_mem_Ioo (z : ℝ) : logistic z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hexp : 0 < Real.exp z := Real.exp_pos z
  dsimp only [logistic]; refine ⟨by positivity, ?_⟩; rw [div_lt_one (by positivity)]; linarith

private theorem log_logistic_div_one_sub (z : ℝ) :
    Real.log (logistic z / (1 - logistic z)) = z := by
  have hden : 1 + Real.exp z ≠ 0 := by positivity
  have h1 : 1 - logistic z = 1 / (1 + Real.exp z) := by rw [logistic]; field_simp; ring
  have h2 : logistic z / (1 - logistic z) = Real.exp z := by rw [h1, logistic]; field_simp
  rw [h2, Real.log_exp]

private theorem abs_logistic_sub_le (a b : ℝ) :
    |logistic a - logistic b| ≤ (1 / 4 : ℝ) * |a - b| := by
  have hderiv : ∀ x : ℝ, HasDerivAt logistic (logistic x * (1 - logistic x)) x := fun x ↦ by
    have hden : 1 + Real.exp x ≠ 0 := by positivity
    refine ((Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1) hden).congr_deriv ?_
    simp only [logistic]; field_simp
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖logistic x * (1 - logistic x)‖ ≤ (1 / 4 : ℝ) :=
    fun x _ ↦ by
      have hx := logistic_mem_Ioo x
      rw [Real.norm_of_nonneg (mul_nonneg hx.1.le (sub_pos.2 hx.2).le)]
      nlinarith [sq_nonneg (logistic x - 1 / 2)]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)

private noncomputable def edgeTriangleGraphonObj (α h : ℝ) (W : Graphon I (volume : Measure I)) :
    ℝ :=
  (α / 6 : ℝ) * homDensity (⊤ : SimpleGraph (Fin 3)) W +
    (h / 2 : ℝ) * homDensity (⊤ : SimpleGraph (Fin 2)) W -
    (1 / 2 : ℝ) * ∫ z : I × I, (W z.1 z.2 * Real.log (W z.1 z.2) +
      (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume)

private theorem edgeTriangleGraphonObj_eq_ergGraphonObj (α h : ℝ)
    (W : Graphon I (volume : Measure I)) :
    edgeTriangleGraphonObj α h W =
      ergGraphonObj (fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))) ![h / 2, α / 6]
        (SeparationQuotient.mk W) := by
  rw [ergGraphonObj_mk, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [edgeTriangleGraphonObj]; ring

private theorem cutDist_eq_zero_of_aeEq_unitInterval {U W : Graphon I (volume : Measure I)}
    (h : (fun z : I × I ↦ U z.1 z.2) =ᵐ[volume.prod volume] fun z ↦ W z.1 z.2) :
    cutDist U W = 0 := by
  have hint :
      ∫ z : I × I, |(U.toSymmKernel - W.toSymmKernel) z.1 z.2| ∂(volume.prod volume) = 0 := by
    have h0 : (fun z : I × I ↦ |(U.toSymmKernel - W.toSymmKernel) z.1 z.2|) =ᵐ[volume.prod volume]
        0 := h.mono fun z hz ↦ by simp [SymmKernel.coe_sub, hz]
    rw [integral_congr_ae h0]; simp
  exact le_antisymm
    ((cutDist_le_cutNorm_sub U W).trans ((cutNorm_le_integral_abs volume _).trans_eq hint))
    (cutDist_nonneg U W)

private theorem edgeTriangleGraphonObj_eq_of_cutDist_zero {α h : ℝ}
    {U W : Graphon I (volume : Measure I)} (hUW : cutDist U W = 0) :
    edgeTriangleGraphonObj α h U = edgeTriangleGraphonObj α h W := by
  rw [edgeTriangleGraphonObj_eq_ergGraphonObj, edgeTriangleGraphonObj_eq_ergGraphonObj,
    (graphonSpace_mk_eq_mk_iff U W).2 hUW]

private theorem upperSemicontinuous_ergGraphonObj {k : ℕ} {V : Fin k → Type*}
    [∀ j, Fintype (V j)] (H : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (H j).Adj]
    (β : Fin k → ℝ) : UpperSemicontinuous (ergGraphonObj H β) := by
  have h1 : Continuous (fun x : GraphonSpaceI ↦
      (∑ j, β j * homDensityOnSpace (H j) x) + Real.log 2 / 2) :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_homDensityOnSpace (H j))).add continuous_const
  have hfun : ergGraphonObj H β = fun x : GraphonSpaceI ↦
      ((∑ j, β j * homDensityOnSpace (H j) x) + Real.log 2 / 2) +
        (-graphonRateOnSpace (1 / 2 : ℝ) x) :=
    funext fun x ↦ by rw [ergGraphonObj_def, sub_eq_add_neg]
  rw [hfun]
  exact h1.upperSemicontinuous.add (lowerSemicontinuous_graphonRateOnSpace (1 / 2 : ℝ)).neg

private noncomputable def clampDeltaGraphon (W : Graphon I (volume : Measure I)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) : Graphon I (volume : Measure I) where
  toSymmKernel :=
    { toFun := fun x y ↦ max δ (min (1 - δ) (W x y))
      symm' := fun x y ↦ by rw [W.symm x y]
      meas' := measurable_const.max (measurable_const.min W.measurable)
      bdd' := ⟨1, fun x y ↦ by
        rw [abs_of_nonneg (hδ0.trans (le_max_left _ _))]
        exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩ }
  mem01' := fun x y ↦
    ⟨hδ0.trans (le_max_left _ _), max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩

private theorem negBinEntropy_clamp_gain {u v δ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hv : v = max δ (min (1 - δ) u)) :
    -(1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v)) -
      (-(1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) ≥
      (1 / 2 : ℝ) * |v - u| * (Real.log (1 - δ) - Real.log δ) := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hbase : ∀ a ∈ Set.Icc (0 : ℝ) 1, (δ * Real.log δ + (1 - δ) * Real.log (1 - δ)) -
      (a * Real.log a + (1 - a) * Real.log (1 - a)) ≤
      -(δ - a) * (Real.log (1 - δ) - Real.log δ) := fun a ha ↦ by
    linarith [Real.mul_log_sub_mul_log_ge hδ0 ha.1,
      Real.mul_log_sub_mul_log_ge h1mδ (sub_nonneg.2 ha.2)]
  rcases le_total u δ with hud | hdu
  · rw [hv, min_eq_right (hud.trans (by linarith)), max_eq_left hud,
      abs_of_nonneg (sub_nonneg.2 hud)]
    linarith [hbase u hu]
  · rcases le_total (1 - δ) u with hdu1 | hu1d
    · rw [hv, min_eq_left hdu1, max_eq_right (by linarith), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hdu1)]
      have hb := hbase (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self 1 hu.1⟩
      have hsu : (1 - u) * Real.log (1 - u) + (1 - (1 - u)) * Real.log (1 - (1 - u)) =
          u * Real.log u + (1 - u) * Real.log (1 - u) := by
        rw [show (1 : ℝ) - (1 - u) = u by ring, add_comm]
      have hsv : (1 - δ) * Real.log (1 - δ) + (1 - (1 - δ)) * Real.log (1 - (1 - δ)) =
          δ * Real.log δ + (1 - δ) * Real.log (1 - δ) := by
        rw [show (1 : ℝ) - (1 - δ) = δ by ring, add_comm]
      rw [hsu, ← hsv] at hb; linarith [show δ - (1 - u) = u - (1 - δ) by ring]
    · rw [hv, min_eq_right hu1d, max_eq_right hdu, sub_self]; simp

private theorem integrable_abs_sub_graphon (V W : Graphon I (volume : Measure I)) :
    Integrable (fun z : I × I ↦ |V z.1 z.2 - W z.1 z.2|) (volume.prod volume) :=
  ((integrable_edge_integrand V).sub (integrable_edge_integrand W)).abs

private theorem abs_homDensity_sub_le_integral {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (U W : Graphon I (volume : Measure I)) :
    |homDensity F U - homDensity F W| ≤
      (F.edgeFinset.card : ℝ) * ∫ z : I × I, |U z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) := by
  have hcn := cutNorm_le_integral_abs (volume : Measure I) (U.toSymmKernel - W.toSymmKernel)
  have heq : (fun p : I × I ↦ |(U.toSymmKernel - W.toSymmKernel) p.1 p.2|) =
      fun z : I × I ↦ |U z.1 z.2 - W z.1 z.2| := funext fun _ ↦ rfl
  rw [heq] at hcn
  exact (abs_homDensity_sub_le_cutDist F U W).trans
    (mul_le_mul_of_nonneg_left ((cutDist_le_cutNorm_sub U W).trans hcn) (Nat.cast_nonneg _))

private theorem exists_clamp_maximizer_edgeTriangle (α h : ℝ)
    (W : Graphon I (volume : Measure I))
    (hmax : ∀ U : Graphon I (volume : Measure I),
      edgeTriangleGraphonObj α h U ≤ edgeTriangleGraphonObj α h W) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ W₀ : Graphon I (volume : Measure I),
      (∀ x y : I, W₀ x y ∈ Set.Icc δ (1 - δ)) ∧
      (∀ U : Graphon I (volume : Measure I),
        edgeTriangleGraphonObj α h U ≤ edgeTriangleGraphonObj α h W₀) := by
  let δ : ℝ := min (1 / 8 : ℝ) (Real.exp (-(|α| + |h| + 2)) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (Real.exp_pos _) two_pos)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog_gap : |α| + |h| + 2 ≤ Real.log (1 - δ) - Real.log δ := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (1 - δ) := Real.log_le_log (by norm_num)
      (by linarith [min_le_left (1 / 8 : ℝ) (Real.exp (-(|α| + |h| + 2)) / 2)])
    have h2 : Real.log δ ≤ -(|α| + |h| + 2) + Real.log (1 / 2 : ℝ) := by
      calc Real.log δ ≤ Real.log (Real.exp (-(|α| + |h| + 2)) * (1 / 2 : ℝ)) :=
            Real.log_le_log hδ0
              (by linarith [min_le_right (1 / 8 : ℝ) (Real.exp (-(|α| + |h| + 2)) / 2)])
        _ = -(|α| + |h| + 2) + Real.log (1 / 2 : ℝ) := by
            rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    linarith
  let W₀ := clampDeltaGraphon W hδ0.le hδ1.le; have hV_le := hmax W₀
  have htri := abs_homDensity_sub_le_integral (⊤ : SimpleGraph (Fin 3)) W₀ W
  have hedg := abs_homDensity_sub_le_integral (⊤ : SimpleGraph (Fin 2)) W₀ W
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at htri hedg
  norm_num at htri hedg
  have h1 : |(α / 6 : ℝ) * (homDensity (⊤ : SimpleGraph (Fin 3)) W₀ -
      homDensity (⊤ : SimpleGraph (Fin 3)) W)| ≤
      (|α| / 2) * ∫ z : I × I, |W₀ z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ |α| / 6)]
  have h2 : |(h / 2 : ℝ) * (homDensity (⊤ : SimpleGraph (Fin 2)) W₀ -
      homDensity (⊤ : SimpleGraph (Fin 2)) W)| ≤
      (|h| / 2) * ∫ z : I × I, |W₀ z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hedg (by positivity)
  have hent_int : -(1 / 2 : ℝ) * ∫ z : I × I, (W₀ z.1 z.2 * Real.log (W₀ z.1 z.2) +
        (1 - W₀ z.1 z.2) * Real.log (1 - W₀ z.1 z.2)) ∂(volume.prod volume) -
      -(1 / 2 : ℝ) * ∫ z : I × I, (W z.1 z.2 * Real.log (W z.1 z.2) +
        (1 - W z.1 z.2) * Real.log (1 - W z.1 z.2)) ∂(volume.prod volume) ≥
      (1 / 2 : ℝ) * (Real.log (1 - δ) - Real.log δ) *
        ∫ z : I × I, |W₀ z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) := by
    have he₁ := (integrable_negBinEntropy_graphon W₀).const_mul (-(1 / 2 : ℝ))
    have he₂ := (integrable_negBinEntropy_graphon W).const_mul (-(1 / 2 : ℝ))
    rw [← integral_const_mul (-(1 / 2 : ℝ)), ← integral_const_mul (-(1 / 2 : ℝ)),
      ← integral_sub he₁ he₂, ← integral_const_mul]
    refine integral_mono ((integrable_abs_sub_graphon W₀ W).const_mul _) (he₁.sub he₂) fun z ↦ ?_
    have hpt := negBinEntropy_clamp_gain (W.mem_Icc z.1 z.2) hδ0 hδ1 (rfl : W₀ z.1 z.2 = _)
    dsimp only; linarith
  have hzero_int : ∫ z : I × I, |W₀ z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) = 0 := by
    have hnn : 0 ≤ ∫ z : I × I, |W₀ z.1 z.2 - W z.1 z.2| ∂(volume.prod volume) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hlin1 := (abs_le.mp h1).1; have hlin2 := (abs_le.mp h2).1
    dsimp only [edgeTriangleGraphonObj] at hV_le; nlinarith
  have hae : (fun z : I × I ↦ W₀ z.1 z.2) =ᵐ[volume.prod volume] fun z ↦ W z.1 z.2 :=
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_abs_sub_graphon W₀ W)).1 hzero_int).mono fun _ hz ↦
      sub_eq_zero.1 (abs_eq_zero.1 hz)
  exact ⟨δ, hδ0, hδ1, W₀, fun _ _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    fun U ↦ (hmax U).trans_eq (edgeTriangleGraphonObj_eq_of_cutDist_zero
      (cutDist_eq_zero_of_aeEq_unitInterval hae)).symm⟩

private noncomputable def mixGraphon (W U : Graphon I (volume : Measure I)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Graphon I (volume : Measure I) where
  toSymmKernel :=
    { toFun := fun x y ↦ (1 - t) * W x y + t * U x y
      symm' := fun x y ↦ by rw [W.symm x y, U.symm x y]
      meas' := (W.measurable.const_mul (1 - t)).add (U.measurable.const_mul t)
      bdd' := ⟨1, fun x y ↦ by
        rw [abs_of_nonneg (by nlinarith [W.nonneg x y, U.nonneg x y])]
        nlinarith [W.le_one x y, U.le_one x y]⟩ }
  mem01' := fun x y ↦ ⟨by nlinarith [W.nonneg x y, U.nonneg x y],
    by nlinarith [W.le_one x y, U.le_one x y]⟩

private theorem measurable_codegree (W : Graphon I (volume : Measure I)) :
    Measurable (fun p : I × I ↦ ∫ z : I, W p.1 z * W p.2 z ∂volume) :=
  ((W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    |>.stronglyMeasurable.integral_prod_right'.measurable

private theorem abs_codegree_le_one (W : Graphon I (volume : Measure I)) (p : I × I) :
    |∫ z : I, W p.1 z * W p.2 z ∂volume| ≤ 1 := by
  have hb : ‖∫ z : I, W p.1 z * W p.2 z ∂volume‖ ≤ 1 * (volume : Measure I).real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _ _) (W.nonneg _ _))]
      nlinarith [W.nonneg p.1 z, W.le_one p.1 z, W.nonneg p.2 z, W.le_one p.2 z])
  simpa using hb

private noncomputable def bestResponseGraphon (α h : ℝ) (W : Graphon I (volume : Measure I)) :
    Graphon I (volume : Measure I) where
  toSymmKernel :=
    { toFun := fun x y ↦ logistic (α * (∫ z : I, W x z * W y z ∂volume) + h)
      symm' := fun x y ↦ by
        rw [show (∫ z : I, W x z * W y z ∂volume) = ∫ z : I, W y z * W x z ∂volume from
          integral_congr_ae (ae_of_all _ fun z ↦ mul_comm (W x z) (W y z))]
      meas' := (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
        (fun x ↦ (by positivity : 0 < 1 + Real.exp x).ne')).measurable.comp
        ((measurable_const.mul (measurable_codegree W)).add measurable_const)
      bdd' := ⟨1, fun x y ↦ by
        have hm := Set.Ioo_subset_Icc_self
          (logistic_mem_Ioo (α * (∫ z : I, W x z * W y z ∂volume) + h))
        rw [abs_of_nonneg hm.1]; exact hm.2⟩ }
  mem01' := fun x y ↦ Set.Ioo_subset_Icc_self (logistic_mem_Ioo _)

private theorem integral_finThree_perm (e : Equiv.Perm (Fin 3)) (f : (Fin 3 → I) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))) :
    ∫ x : Fin 3 → I, f (fun i ↦ x (e i)) ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) =
      ∫ x : Fin 3 → I, f x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := by
  have hmp : MeasurePreserving (fun x : Fin 3 → I ↦ fun i ↦ x (e i))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := by
    simpa only [Equiv.toEmbedding_apply] using
      TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin 3 ↦ (volume : Measure I))
        e.toEmbedding
  have him := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf)
  rw [hmp.map_eq] at him; exact him.symm

private theorem abs_prod3_le_one {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u * v * w| ≤ 1 := by
  rw [abs_mul, abs_mul]; have h12 : |u| * |v| ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
  nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private theorem integrable_finThree_edgeProd {A B C : I → I → ℝ}
    (hAm : Measurable (Function.uncurry A)) (hAb : ∀ x y : I, |A x y| ≤ 1)
    (hBm : Measurable (Function.uncurry B)) (hBb : ∀ x y : I, |B x y| ≤ 1)
    (hCm : Measurable (Function.uncurry C)) (hCb : ∀ x y : I, |C x y| ≤ 1) :
    Integrable (fun x : Fin 3 → I ↦ A (x 0) (x 1) * B (x 0) (x 2) * C (x 1) (x 2))
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := by
  have hp (a b : Fin 3) : Measurable (fun x : Fin 3 → I ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact (integrable_const (1 : ℝ)).mono'
    (((hAm.comp (hp 0 1)).mul (hBm.comp (hp 0 2))).mul (hCm.comp (hp 1 2))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_prod3_le_one (hAb _ _) (hBb _ _) (hCb _ _))

private theorem integral_finThree_eq_integral_codegree (D : I → I → ℝ)
    (hD_meas : Measurable (Function.uncurry D)) (hD_bnd : ∀ x y : I, |D x y| ≤ 1)
    (W : Graphon I (volume : Measure I)) :
    ∫ x : Fin 3 → I, D (x 0) (x 1) * W (x 0) (x 2) * W (x 1) (x 2)
        ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) =
      ∫ p : I × I, D p.1 p.2 * (∫ z : I, W p.1 z * W p.2 z ∂volume) ∂(volume.prod volume) := by
  have hmp3 := TauCeti.measurePreserving_finThreeArrow (volume : Measure I)
  have hw (x y : I) : |W x y| ≤ 1 := by rw [abs_of_nonneg (W.nonneg _ _)]; exact W.le_one _ _
  have hint3 : Integrable (fun q : I × I × I ↦ D q.1 q.2.1 * (W q.1 q.2.2 * W q.2.1 q.2.2))
      (volume.prod (volume.prod volume)) :=
    (integrable_const (1 : ℝ)).mono'
      (((hD_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((W.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
          (W.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp measurable_snd))))).aestronglyMeasurable)
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, ← mul_assoc]; exact abs_prod3_le_one (hD_bnd _ _) (hw _ _) (hw _ _))
  have htrans : ∫ x : Fin 3 → I, D (x 0) (x 1) * W (x 0) (x 2) * W (x 1) (x 2)
        ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) =
      ∫ q : I × I × I, D q.1 q.2.1 * (W q.1 q.2.2 * W q.2.1 q.2.2)
        ∂(volume.prod (volume.prod volume)) := by
    rw [← hmp3.map_eq, integral_map hmp3.measurable.aemeasurable
      (by rw [hmp3.map_eq]; exact hint3.aestronglyMeasurable)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [TauCeti.finThreeArrow_apply, mul_assoc])
  have hint_yz : ∀ x : I, Integrable (fun r : I × I ↦ D x r.1 * (W x r.2 * W r.1 r.2))
      (volume.prod volume) := fun x ↦
    (integrable_const (1 : ℝ)).mono'
      (((hD_meas.comp (measurable_const.prodMk measurable_fst)).mul
        ((W.measurable.comp (measurable_const.prodMk measurable_snd)).mul W.measurable))
        |>.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ by
        rw [Real.norm_eq_abs, ← mul_assoc]; exact abs_prod3_le_one (hD_bnd _ _) (hw _ _) (hw _ _))
  have hint_outer : Integrable (fun p : I × I ↦ D p.1 p.2 * (∫ z : I, W p.1 z * W p.2 z ∂volume))
      (volume.prod volume) :=
    (integrable_const (1 : ℝ)).mono' (hD_meas.mul (measurable_codegree W)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_le_one (hD_bnd _ _) (abs_codegree_le_one W p))
  rw [htrans, integral_prod _ hint3]
  simp_rw [fun x : I ↦ (integral_prod _ (hint_yz x)).trans
    (integral_congr_ae (ae_of_all _ fun y ↦ integral_const_mul (D x y) _))]
  exact (integral_prod _ hint_outer).symm

private theorem homDensity_triangle_mix_expansion (W₀ U : Graphon I (volume : Measure I)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ R : ℝ, |R| ≤ 4 ∧
      homDensity (⊤ : SimpleGraph (Fin 3)) (mixGraphon W₀ U ht0 ht1) -
        homDensity (⊤ : SimpleGraph (Fin 3)) W₀ =
      3 * t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume)
          ∂(volume.prod volume) + t ^ 2 * R := by
  let Wt := mixGraphon W₀ U ht0 ht1
  let D : I → I → ℝ := fun x y ↦ U x y - W₀ x y
  have hD_meas : Measurable (Function.uncurry D) := U.measurable.sub W₀.measurable
  have hD_bnd : ∀ x y : I, |D x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [U.nonneg x y, W₀.le_one x y], by linarith [U.le_one x y, W₀.nonneg x y]⟩
  have hW_bnd : ∀ x y : I, |W₀ x y| ≤ 1 := fun x y ↦ by
    rw [abs_of_nonneg (W₀.nonneg _ _)]; exact W₀.le_one _ _
  have hprod_eq (V : Graphon I (volume : Measure I)) (x : Fin 3 → I) :
      ∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, edgeFactor V x e =
        V (x 0) (x 1) * V (x 0) (x 2) * V (x 1) (x 2) := by
    have hedge : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by decide
    rw [hedge, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]; simp only [edgeFactor_mk]; ring
  have hWt_eq : ∀ x y : I, Wt x y = W₀ x y + t * D x y := fun x y ↦ by
    change (1 - t) * W₀ x y + t * U x y = W₀ x y + t * (U x y - W₀ x y); ring
  let term1 : (Fin 3 → I) → ℝ := fun x ↦ D (x 0) (x 1) * W₀ (x 0) (x 2) * W₀ (x 1) (x 2)
  let term2 : (Fin 3 → I) → ℝ := fun x ↦ W₀ (x 0) (x 1) * D (x 0) (x 2) * W₀ (x 1) (x 2)
  let term3 : (Fin 3 → I) → ℝ := fun x ↦ W₀ (x 0) (x 1) * W₀ (x 0) (x 2) * D (x 1) (x 2)
  let rem : (Fin 3 → I) → ℝ := fun x ↦
    D (x 0) (x 1) * D (x 0) (x 2) * W₀ (x 1) (x 2) +
    D (x 0) (x 1) * W₀ (x 0) (x 2) * D (x 1) (x 2) +
    W₀ (x 0) (x 1) * D (x 0) (x 2) * D (x 1) (x 2) +
    (t * D (x 0) (x 1)) * D (x 0) (x 2) * D (x 1) (x 2)
  have hexpand : ∀ x : Fin 3 → I,
      (∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, edgeFactor Wt x e) -
        (∏ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, edgeFactor W₀ x e) =
        t * (term1 x + term2 x + term3 x) + t ^ 2 * rem x := fun x ↦ by
    rw [hprod_eq Wt x, hprod_eq W₀ x, hWt_eq, hWt_eq, hWt_eq]
    dsimp only [term1, term2, term3, rem]; ring
  have hi1 := integrable_finThree_edgeProd hD_meas hD_bnd W₀.measurable hW_bnd W₀.measurable hW_bnd
  have hi2 := integrable_finThree_edgeProd W₀.measurable hW_bnd hD_meas hD_bnd W₀.measurable hW_bnd
  have hi3 := integrable_finThree_edgeProd W₀.measurable hW_bnd W₀.measurable hW_bnd hD_meas hD_bnd
  have htD_meas : Measurable (Function.uncurry fun x y : I ↦ t * D x y) := by
    change Measurable fun q : I × I ↦ t * Function.uncurry D q
    exact hD_meas.const_mul t
  have htD_bnd : ∀ x y : I, |t * D x y| ≤ 1 := fun x y ↦
    abs_mul_le_one (abs_le.2 ⟨by linarith, ht1⟩) (hD_bnd x y)
  have hrem_bnd : ∀ x : Fin 3 → I, |rem x| ≤ 4 := fun x ↦ by
    have h1 := abs_prod3_le_one (hD_bnd (x 0) (x 1)) (hD_bnd (x 0) (x 2)) (hW_bnd (x 1) (x 2))
    have h2 := abs_prod3_le_one (hD_bnd (x 0) (x 1)) (hW_bnd (x 0) (x 2)) (hD_bnd (x 1) (x 2))
    have h3 := abs_prod3_le_one (hW_bnd (x 0) (x 1)) (hD_bnd (x 0) (x 2)) (hD_bnd (x 1) (x 2))
    have h4 := abs_prod3_le_one (htD_bnd (x 0) (x 1)) (hD_bnd (x 0) (x 2)) (hD_bnd (x 1) (x 2))
    let a := D (x 0) (x 1) * D (x 0) (x 2) * W₀ (x 1) (x 2)
    let b := D (x 0) (x 1) * W₀ (x 0) (x 2) * D (x 1) (x 2)
    let c := W₀ (x 0) (x 1) * D (x 0) (x 2) * D (x 1) (x 2)
    let d := (t * D (x 0) (x 1)) * D (x 0) (x 2) * D (x 1) (x 2)
    change |a + b + c + d| ≤ 4
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hint_rem : Integrable rem (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) :=
    (((integrable_finThree_edgeProd hD_meas hD_bnd hD_meas hD_bnd W₀.measurable hW_bnd).add
      (integrable_finThree_edgeProd hD_meas hD_bnd W₀.measurable hW_bnd hD_meas hD_bnd)).add
      (integrable_finThree_edgeProd W₀.measurable hW_bnd hD_meas hD_bnd hD_meas hD_bnd)).add
      (integrable_finThree_edgeProd htD_meas htD_bnd hD_meas hD_bnd hD_meas hD_bnd)
  have h12 : ∫ x, term2 x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) =
      ∫ x, term1 x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := by
    rw [← integral_finThree_perm (Equiv.swap 1 2) term1 hi1.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [term1, term2, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      W₀.symm (x 2) (x 1)]; ring
  have h13 : ∫ x, term3 x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) =
      ∫ x, term1 x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := by
    let e : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
    rw [← integral_finThree_perm e term1 hi1.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [term1, term3, show e 0 = 1 by decide, show e 1 = 2 by decide,
      show e 2 = 0 by decide, W₀.symm (x 1) (x 0), W₀.symm (x 2) (x 0)]; ring
  have hint_12 : Integrable (fun x : Fin 3 → I ↦ term1 x + term2 x)
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := hi1.add hi2
  have hint_123 : Integrable (fun x : Fin 3 → I ↦ term1 x + term2 x + term3 x)
      (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)) := hint_12.add hi3
  refine ⟨∫ x : Fin 3 → I, rem x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)), ?_, ?_⟩
  · have hnorm : ‖∫ x : Fin 3 → I, rem x ∂(Measure.pi fun _ : Fin 3 ↦ (volume : Measure I))‖ ≤
        4 * (Measure.pi fun _ : Fin 3 ↦ (volume : Measure I)).real Set.univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hrem_bnd x)
    simpa [Real.norm_eq_abs] using hnorm
  · rw [homDensity_def, homDensity_def,
      ← integral_sub (integrable_homDensity_integrand ⊤ Wt) (integrable_homDensity_integrand ⊤ W₀),
      integral_congr_ae (ae_of_all _ hexpand),
      integral_add (hint_123.const_mul t) (hint_rem.const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul, integral_add hint_12 hi3,
      integral_add hi1 hi2, h12, h13, (by rfl : (∫ x : Fin 3 → I, term1 x ∂_) = _),
      integral_finThree_eq_integral_codegree D hD_meas hD_bnd W₀]; ring

private theorem integrable_log_ratio_clamp {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (W₀ : Graphon I (volume : Measure I)) (hW₀ : ∀ x y : I, W₀ x y ∈ Set.Icc δ (1 - δ))
    (D : I → I → ℝ) (hD_meas : Measurable (Function.uncurry D)) (hD_bnd : ∀ x y : I, |D x y| ≤ 1) :
    Integrable (fun p : I × I ↦ D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)))
      (volume.prod volume) := by
  have mlog : Measurable fun p : I × I ↦ Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)) :=
    Real.measurable_log.comp (W₀.measurable.div (measurable_const.sub W₀.measurable))
  refine (integrable_const (2 * |Real.log δ|)).mono'
    (hD_meas.mul mlog).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hp := hW₀ p.1 p.2; have hw0 : 0 < W₀ p.1 p.2 := lt_of_lt_of_le hδ0 hp.1
  have hw1 : 0 < 1 - W₀ p.1 p.2 := by linarith [hp.2, hδ1]
  have l1 : |Real.log (W₀ p.1 p.2)| ≤ |Real.log δ| := by
    rw [abs_of_nonpos (Real.log_nonpos hw0.le (W₀.le_one _ _)),
      abs_of_nonpos (Real.log_nonpos hδ0.le (by linarith))]
    exact neg_le_neg (Real.log_le_log hδ0 hp.1)
  have l2 : |Real.log (1 - W₀ p.1 p.2)| ≤ |Real.log δ| := by
    rw [abs_of_nonpos (Real.log_nonpos hw1.le (by linarith [W₀.nonneg p.1 p.2])),
      abs_of_nonpos (Real.log_nonpos hδ0.le (by linarith))]
    exact neg_le_neg (Real.log_le_log hδ0 (by linarith [hp.2]))
  have hlb : |Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))| ≤ 2 * |Real.log δ| := by
    rw [Real.log_div hw0.ne' hw1.ne']; exact (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hD_bnd p.1 p.2) hlb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem ent_diff_mix_ge {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (W₀ U : Graphon I (volume : Measure I)) (hW₀ : ∀ x y : I, W₀ x y ∈ Set.Icc δ (1 - δ))
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    -(1 / 2 : ℝ) * (∫ p : I × I, (mixGraphon W₀ U ht0.le ht1 p.1 p.2 *
          Real.log (mixGraphon W₀ U ht0.le ht1 p.1 p.2) +
          (1 - mixGraphon W₀ U ht0.le ht1 p.1 p.2) *
            Real.log (1 - mixGraphon W₀ U ht0.le ht1 p.1 p.2)) ∂(volume.prod volume) -
        ∫ p : I × I, (W₀ p.1 p.2 * Real.log (W₀ p.1 p.2) +
          (1 - W₀ p.1 p.2) * Real.log (1 - W₀ p.1 p.2)) ∂(volume.prod volume)) ≥
      -(1 / 2 : ℝ) * t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) *
          Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)) ∂(volume.prod volume) - t ^ 2 / δ := by
  let Wt := mixGraphon W₀ U ht0.le ht1
  let D : I → I → ℝ := fun x y ↦ U x y - W₀ x y
  have hD_bnd : ∀ x y : I, |D x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [U.nonneg x y, W₀.le_one x y], by linarith [U.le_one x y, W₀.nonneg x y]⟩
  have hint_log :=
    integrable_log_ratio_clamp hδ0 hδ1 W₀ hW₀ D (U.measurable.sub W₀.measurable) hD_bnd
  have hent_pt : ∀ p : I × I, -(1 / 2 : ℝ) * ((Wt p.1 p.2 * Real.log (Wt p.1 p.2) +
        (1 - Wt p.1 p.2) * Real.log (1 - Wt p.1 p.2)) -
      (W₀ p.1 p.2 * Real.log (W₀ p.1 p.2) + (1 - W₀ p.1 p.2) * Real.log (1 - W₀ p.1 p.2))) ≥
      (-(1 / 2 : ℝ) * t) * (D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))) - t ^ 2 / δ := by
    intro p; have hp := hW₀ p.1 p.2
    have hw0 : 0 < W₀ p.1 p.2 := lt_of_lt_of_le hδ0 hp.1
    have hw1 : 0 < 1 - W₀ p.1 p.2 := by linarith [hp.2, hδ1]
    have hdiff_w : Wt p.1 p.2 - W₀ p.1 p.2 = t * D p.1 p.2 := by
      change (1 - t) * W₀ p.1 p.2 + t * U p.1 p.2 - W₀ p.1 p.2 = t * (U p.1 p.2 - W₀ p.1 p.2); ring
    have hnum : t ^ 2 * D p.1 p.2 ^ 2 ≤ t ^ 2 := by
      have hd2 := sq_le_sq' (abs_le.mp (hD_bnd p.1 p.2)).1 (abs_le.mp (hD_bnd p.1 p.2)).2
      nlinarith [sq_nonneg t]
    have h1 := TauCeti.mul_log_sub_mul_log_sub_le_sq_div hw0 (Wt.nonneg p.1 p.2)
    have h2 := TauCeti.mul_log_sub_mul_log_sub_le_sq_div hw1 (sub_nonneg.2 (Wt.le_one p.1 p.2))
    rw [hdiff_w, mul_pow] at h1
    rw [show (1 - Wt p.1 p.2) - (1 - W₀ p.1 p.2) = -(t * D p.1 p.2) by linarith, neg_sq, mul_pow]
      at h2
    have hsq1 : t ^ 2 * D p.1 p.2 ^ 2 / W₀ p.1 p.2 ≤ t ^ 2 / δ :=
      div_le_div₀ (sq_nonneg t) hnum hδ0 hp.1
    have hsq2 : t ^ 2 * D p.1 p.2 ^ 2 / (1 - W₀ p.1 p.2) ≤ t ^ 2 / δ :=
      div_le_div₀ (sq_nonneg t) hnum hδ0 (by linarith [hp.2])
    rw [Real.log_div hw0.ne' hw1.ne']; linarith
  have hlhs : ∫ p : I × I, (-(1 / 2 : ℝ) * t) *
        (D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))) - t ^ 2 / δ
        ∂(volume.prod volume) = -(1 / 2 : ℝ) * t * ∫ p : I × I,
      D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)) ∂(volume.prod volume) - t ^ 2 / δ := by
    rw [integral_sub (hint_log.const_mul _) (integrable_const _), integral_const_mul]; simp
  rw [← integral_sub (integrable_negBinEntropy_graphon Wt) (integrable_negBinEntropy_graphon W₀),
    ← integral_const_mul, ← hlhs]
  exact integral_mono ((hint_log.const_mul (-(1 / 2 : ℝ) * t)).sub (integrable_const _))
    (((integrable_negBinEntropy_graphon Wt).sub (integrable_negBinEntropy_graphon W₀)).const_mul _)
    hent_pt

private theorem eulerLagrange_of_clamp_maximizer {α h δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (W₀ : Graphon I (volume : Measure I)) (hW₀ : ∀ x y : I, W₀ x y ∈ Set.Icc δ (1 - δ))
    (hmax : ∀ V : Graphon I (volume : Measure I),
      edgeTriangleGraphonObj α h V ≤ edgeTriangleGraphonObj α h W₀) :
    ∀ᵐ p ∂(volume.prod volume), W₀ p.1 p.2 = bestResponseGraphon α h W₀ p.1 p.2 := by
  let U := bestResponseGraphon α h W₀; let D : I → I → ℝ := fun x y ↦ U x y - W₀ x y
  have hD_meas : Measurable (Function.uncurry D) := U.measurable.sub W₀.measurable
  have hD_bnd : ∀ x y : I, |D x y| ≤ 1 := fun x y ↦
    abs_le.2 ⟨by linarith [U.nonneg x y, W₀.le_one x y], by linarith [U.le_one x y, W₀.nonneg x y]⟩
  have hint_log := integrable_log_ratio_clamp hδ0 hδ1 W₀ hW₀ D hD_meas hD_bnd
  have hD_int : Integrable (fun p : I × I ↦ D p.1 p.2) (volume.prod volume) :=
    (integrable_edge_integrand U).sub (integrable_edge_integrand W₀)
  have hcodeg_int : Integrable
      (fun p : I × I ↦ D p.1 p.2 * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume))
      (volume.prod volume) :=
    (integrable_const (1 : ℝ)).mono' (hD_meas.mul (measurable_codegree W₀)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_le_one (hD_bnd p.1 p.2) (abs_codegree_le_one W₀ p))
  have hcodeg_D : Integrable (fun p : I × I ↦
      α * (D p.1 p.2 * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume)) + h * D p.1 p.2)
      (volume.prod volume) := (hcodeg_int.const_mul α).add (hD_int.const_mul h)
  have hfun : (fun p : I × I ↦ D p.1 p.2 * (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h -
        Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)))) =
      fun p ↦ (α * (D p.1 p.2 * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume)) + h * D p.1 p.2) -
        D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)) := funext fun p ↦ by ring
  let I₀ : ℝ := ∫ p : I × I, D p.1 p.2 * (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h -
    Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))) ∂(volume.prod volume)
  have hI₀_split :
      I₀ = α * ∫ p : I × I, D p.1 p.2 * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume)
          ∂(volume.prod volume) + h * ∫ p : I × I, D p.1 p.2 ∂(volume.prod volume) -
        ∫ p : I × I, D p.1 p.2 * Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))
          ∂(volume.prod volume) := by
    dsimp only [I₀]; rw [hfun, integral_sub hcodeg_D hint_log,
      integral_add (hcodeg_int.const_mul α) (hD_int.const_mul h),
      integral_const_mul, integral_const_mul]
  have hvar_ineq : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1),
      0 ≥ (1 / 2 : ℝ) * t * I₀ - ((2 * |α| / 3) + 1 / δ) * t ^ 2 := by
    intro t ht0 ht1; let Wt := mixGraphon W₀ U ht0.le ht1
    obtain ⟨R, hR, hk3⟩ := homDensity_triangle_mix_expansion W₀ U ht0.le ht1
    have hk2 : homDensity (⊤ : SimpleGraph (Fin 2)) Wt -
        homDensity (⊤ : SimpleGraph (Fin 2)) W₀ =
        t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) ∂(volume.prod volume) := by
      rw [homDensity_top_fin_two, homDensity_top_fin_two,
        ← integral_sub (integrable_edge_integrand Wt) (integrable_edge_integrand W₀),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by
        change (1 - t) * W₀ p.1 p.2 + t * U p.1 p.2 - W₀ p.1 p.2 = t * (U p.1 p.2 - W₀ p.1 p.2)
        ring)
    have hent := ent_diff_mix_ge hδ0 hδ1 W₀ U hW₀ ht0 ht1
    have hαR : (α / 6 : ℝ) * (t ^ 2 * R) ≥ -(2 * |α| / 3) * t ^ 2 := by
      have habs : |(α / 6 : ℝ) * (t ^ 2 * R)| ≤ (2 * |α| / 3) * t ^ 2 := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_of_nonneg (sq_nonneg t)]
        calc (|α| / 6) * (t ^ 2 * |R|) ≤ (|α| / 6) * (t ^ 2 * 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (sq_nonneg t)) (by positivity)
          _ = (2 * |α| / 3) * t ^ 2 := by ring
      linarith [(abs_le.mp habs).1]
    have hsub_le := sub_nonpos.2 (hmax Wt)
    have hrew : edgeTriangleGraphonObj α h Wt - edgeTriangleGraphonObj α h W₀ =
        (α / 6 : ℝ) * (homDensity (⊤ : SimpleGraph (Fin 3)) Wt -
          homDensity (⊤ : SimpleGraph (Fin 3)) W₀) +
        (h / 2 : ℝ) * (homDensity (⊤ : SimpleGraph (Fin 2)) Wt -
          homDensity (⊤ : SimpleGraph (Fin 2)) W₀) +
        -(1 / 2 : ℝ) * (∫ z : I × I, (Wt z.1 z.2 * Real.log (Wt z.1 z.2) +
            (1 - Wt z.1 z.2) * Real.log (1 - Wt z.1 z.2)) ∂(volume.prod volume) -
          ∫ z : I × I, (W₀ z.1 z.2 * Real.log (W₀ z.1 z.2) +
            (1 - W₀ z.1 z.2) * Real.log (1 - W₀ z.1 z.2)) ∂(volume.prod volume)) := by
      dsimp only [edgeTriangleGraphonObj]; ring
    rw [hrew, hk3, hk2] at hsub_le; dsimp only [D] at hI₀_split
    have hsplit_eq : (1 / 2 : ℝ) * t * I₀ - ((2 * |α| / 3) + 1 / δ) * t ^ 2 =
        (α / 6 : ℝ) * (3 * t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) *
            (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) ∂(volume.prod volume)) +
        (h / 2 : ℝ) * (t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) ∂(volume.prod volume)) -
        (1 / 2 : ℝ) * t * ∫ p : I × I, (U p.1 p.2 - W₀ p.1 p.2) *
            Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2)) ∂(volume.prod volume) -
        t ^ 2 / δ - (2 * |α| / 3) * t ^ 2 := by rw [hI₀_split]; ring
    linarith
  have hI₀_nonpos : I₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    let C : ℝ := (2 * |α| / 3) + 1 / δ; let t : ℝ := min 1 ((1 / 4 : ℝ) * I₀ / C)
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have hCt : C * t ≤ (1 / 4 : ℝ) * I₀ :=
      (le_div_iff₀' (by positivity : 0 < C)).1 (min_le_right _ _)
    have hv := hvar_ineq t ht_pos (min_le_left _ _)
    have hv' : 0 ≥ t * ((1 / 2 : ℝ) * I₀ - C * t) := by dsimp only [C]; linarith
    linarith [mul_pos ht_pos (by linarith : 0 < (1 / 2 : ℝ) * I₀ - C * t)]
  have hratio_mono : ∀ {a b : ℝ}, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 → a < b →
      Real.log (a / (1 - a)) < Real.log (b / (1 - b)) := fun {a b} ha hb hab ↦ by
    refine Real.log_lt_log (div_pos ha.1 (sub_pos.2 ha.2)) ?_
    rw [div_lt_div_iff₀ (sub_pos.2 ha.2) (sub_pos.2 hb.2)]; nlinarith
  have hpt_nonneg : ∀ p : I × I, 0 ≤ D p.1 p.2 * (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) +
      h - Real.log (W₀ p.1 p.2 / (1 - W₀ p.1 p.2))) := fun p ↦ by
    rw [(log_logistic_div_one_sub (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h)).symm]
    have hUp := logistic_mem_Ioo (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h)
    have hWp : W₀ p.1 p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hδ0 (hW₀ p.1 p.2).1, by linarith [(hW₀ p.1 p.2).2, hδ0]⟩
    rcases lt_trichotomy (W₀ p.1 p.2) (U p.1 p.2) with hlt | heq | hgt
    · exact mul_nonneg (sub_pos.2 hlt).le (sub_pos.2 (hratio_mono hWp hUp hlt)).le
    · simp [D, heq]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_neg.2 hgt).le (sub_neg.2 (hratio_mono hUp hWp hgt)).le
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hpt_nonneg)
    (by rw [hfun]; exact hcodeg_D.sub hint_log)).1
    (le_antisymm hI₀_nonpos (integral_nonneg hpt_nonneg))
  refine hae_zero.mono fun p hp ↦ ?_; dsimp only at hp
  rw [Pi.zero_apply, (log_logistic_div_one_sub
    (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h)).symm, mul_eq_zero] at hp
  have hUp := logistic_mem_Ioo (α * (∫ z : I, W₀ p.1 z * W₀ p.2 z ∂volume) + h)
  have hWp : W₀ p.1 p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hδ0 (hW₀ p.1 p.2).1, by linarith [(hW₀ p.1 p.2).2, hδ0]⟩
  rcases hp with hD0 | hlog0
  · exact (sub_eq_zero.1 hD0).symm
  · rcases lt_trichotomy (W₀ p.1 p.2) (U p.1 p.2) with hlt | heq | hgt
    · exact absurd (sub_eq_zero.1 hlog0) (hratio_mono hWp hUp hlt).ne'
    · exact heq
    · exact absurd (sub_eq_zero.1 hlog0) (hratio_mono hUp hWp hgt).ne

private theorem ae_eq_const_of_contraction {α h u : ℝ} (hα : |α| < 2)
    (W₀ : Graphon I (volume : Measure I)) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hfp : logistic (α * u ^ 2 + h) = u)
    (hEL : ∀ᵐ p ∂(volume.prod volume), W₀ p.1 p.2 = bestResponseGraphon α h W₀ p.1 p.2) :
    (fun p : I × I ↦ W₀ p.1 p.2) =ᵐ[volume.prod volume] fun _ ↦ u := by
  let U := bestResponseGraphon α h W₀
  let S : Set I := {x : I | ∀ᵐ z ∂volume, W₀ x z = U x z}
  have hS_ae : ∀ᵐ x ∂volume, x ∈ S := Measure.ae_ae_of_ae_prod hEL
  have hSc_zero : (volume : Measure I) Sᶜ = 0 := ae_iff.1 hS_ae
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty, measure_univ] at hSc_zero; exact one_ne_zero hSc_zero
  let SS : Set (I × I) := S ×ˢ S; have hSS_ne : SS.Nonempty := hS_ne.prod hS_ne
  let M : ℝ := sSup ((fun p : I × I ↦ |U p.1 p.2 - u|) '' SS)
  have hbdd : BddAbove ((fun p : I × I ↦ |U p.1 p.2 - u|) '' SS) := ⟨1, by
    rintro _ ⟨p, _, rfl⟩
    exact abs_le.2 ⟨by linarith [U.nonneg p.1 p.2, hu.2], by linarith [U.le_one p.1 p.2, hu.1]⟩⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p, hp⟩ := hSS_ne; exact (abs_nonneg (U p.1 p.2 - u)).trans (le_csSup hbdd ⟨p, hp, rfl⟩)
  have hbound_pair : ∀ p ∈ SS, |U p.1 p.2 - u| ≤ (|α| / 2 : ℝ) * M := by
    rintro ⟨x, y⟩ ⟨hxS, hyS⟩
    have hae_z : ∀ᵐ z ∂volume, |W₀ x z - u| ≤ M ∧ |W₀ y z - u| ≤ M := by
      filter_upwards [hxS, hyS, hS_ae] with z hzx hzy hzS
      exact ⟨by rw [hzx]; exact le_csSup hbdd ⟨(x, z), ⟨hxS, hzS⟩, rfl⟩,
        by rw [hzy]; exact le_csSup hbdd ⟨(y, z), ⟨hyS, hzS⟩, rfl⟩⟩
    have hae_prod_diff : ∀ᵐ z ∂volume, |W₀ x z * W₀ y z - u ^ 2| ≤ 2 * M := by
      filter_upwards [hae_z] with z ⟨hzx, hzy⟩
      rw [show W₀ x z * W₀ y z - u ^ 2 = (W₀ x z - u) * W₀ y z + u * (W₀ y z - u) by ring]
      have h1 : |(W₀ x z - u) * W₀ y z| ≤ M := by
        rw [abs_mul, abs_of_nonneg (W₀.nonneg y z)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (W₀.le_one y z)).trans hzx
      have h2 : |u * (W₀ y z - u)| ≤ M := by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hzy
      exact (abs_add_le _ _).trans (by linarith)
    have hint_diff : Integrable (fun z : I ↦ W₀ x z * W₀ y z - u ^ 2) volume :=
      (integrable_const (1 : ℝ)).mono'
        ((((W₀.measurable.comp (measurable_const.prodMk measurable_id)).mul
          (W₀.measurable.comp (measurable_const.prodMk measurable_id))).sub
          measurable_const).aestronglyMeasurable) (ae_of_all _ fun z ↦ by
            have hu2 := (sq_le_one_iff_abs_le_one u).2 (by rw [abs_of_nonneg hu.1]; exact hu.2)
            rw [Real.norm_eq_abs]; exact abs_le.2
              ⟨by linarith [mul_nonneg (W₀.nonneg x z) (W₀.nonneg y z)],
               by nlinarith [W₀.nonneg x z, W₀.le_one x z, W₀.nonneg y z, W₀.le_one y z]⟩)
    have hcodeg_diff : |(∫ z : I, W₀ x z * W₀ y z ∂volume) - u ^ 2| ≤ 2 * M := by
      have hint_prod := (hint_diff.add (integrable_const (u ^ 2))).congr
        (ae_of_all _ fun z ↦ sub_add_cancel _ _)
      have hc : ∫ _z : I, u ^ 2 ∂volume = u ^ 2 := by simp
      rw [← hc, ← integral_sub hint_prod (integrable_const _)]
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae hint_diff.abs (integrable_const _)
        hae_prod_diff).trans_eq (by simp))
    change |logistic (α * (∫ z : I, W₀ x z * W₀ y z ∂volume) + h) - u| ≤ (|α| / 2 : ℝ) * M
    rw [← hfp]
    calc |logistic (α * (∫ z : I, W₀ x z * W₀ y z ∂volume) + h) - logistic (α * u ^ 2 + h)|
        ≤ (1 / 4 : ℝ) * |(α * (∫ z : I, W₀ x z * W₀ y z ∂volume) + h) - (α * u ^ 2 + h)| :=
          abs_logistic_sub_le _ _
      _ = (1 / 4 : ℝ) * (|α| * |(∫ z : I, W₀ x z * W₀ y z ∂volume) - u ^ 2|) := by
          rw [← abs_mul]; congr 2; ring
      _ ≤ (1 / 4 : ℝ) * (|α| * (2 * M)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcodeg_diff (abs_nonneg _)) (by norm_num)
      _ = (|α| / 2 : ℝ) * M := by ring
  have hM_le : M ≤ (|α| / 2 : ℝ) * M :=
    csSup_le (Set.Nonempty.image _ hSS_ne) (by rintro _ ⟨p, hp, rfl⟩; exact hbound_pair p hp)
  have hM_zero : M = 0 := by nlinarith
  have hSS_ae : ∀ᵐ p ∂(volume.prod volume), p ∈ SS := by
    rw [ae_iff]; exact Measure.measure_prod_compl_eq_zero hSc_zero hSc_zero
  filter_upwards [hEL, hSS_ae] with p hpEL hpSS
  have hU_eq : |U p.1 p.2 - u| ≤ 0 := by
    have hle := hbound_pair p hpSS; rwa [hM_zero, mul_zero] at hle
  exact hpEL.trans (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hU_eq (abs_nonneg _))))

/-- **Replica-symmetric scalar reduction for the edge-triangle ERGM**
($\alpha > -2$, $h \in \mathbb{R}$). -/
theorem sSup_edgeTriangleGraphonObj_eq {α h : ℝ} (hα : -2 < α) :
    sSup (Set.range (ergGraphonObj
        (fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))) ![h / 2, α / 6])) =
      sSup ((fun u : ℝ ↦ (α / 6 : ℝ) * u ^ 3 + (h / 2 : ℝ) * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1) := by
  by_cases hα0 : 0 ≤ α
  · have hβ : ∀ j : Fin 2,
        ((fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))) j).edgeFinset.card ≤ 1 ∨
          0 ≤ ![h / 2, α / 6] j := fun j ↦ by
      fin_cases j
      · left; dsimp only; rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        norm_num
      · right; exact div_nonneg hα0 (by norm_num)
    rw [sSup_ergGraphonObj_eq_of_nonneg _ _ hβ]; congr 1; ext y
    simp only [Set.mem_image, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by norm_num; ring⟩
  · have hα_abs : |α| < 2 := abs_lt.2 ⟨hα, by linarith⟩
    let H := fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))
    let β : Fin 2 → ℝ := ![h / 2, α / 6]
    have hneg_lsc : LowerSemicontinuous (fun x : GraphonSpaceI ↦ -ergGraphonObj H β x) :=
      (upperSemicontinuous_ergGraphonObj H β).neg
    obtain ⟨x_star, -, hx_min⟩ := (hneg_lsc.lowerSemicontinuousOn Set.univ).exists_isMinOn
      ⟨SeparationQuotient.mk (Graphon.const volume 0), Set.mem_univ _⟩ isCompact_univ
    obtain ⟨W_star, rfl⟩ := SeparationQuotient.surjective_mk x_star
    have hmax_W : ∀ V : Graphon I (volume : Measure I),
        edgeTriangleGraphonObj α h V ≤ edgeTriangleGraphonObj α h W_star := fun V ↦ by
      have h1 : -ergGraphonObj H β (SeparationQuotient.mk W_star) ≤
          -ergGraphonObj H β (SeparationQuotient.mk V) := hx_min (Set.mem_univ _)
      dsimp only [H, β] at h1
      rw [← edgeTriangleGraphonObj_eq_ergGraphonObj,
        ← edgeTriangleGraphonObj_eq_ergGraphonObj] at h1; linarith
    obtain ⟨δ, hδ0, hδ1, W₀, hW₀_mem, hmax_W₀⟩ :=
      exists_clamp_maximizer_edgeTriangle α h W_star hmax_W
    have hEL := eulerLagrange_of_clamp_maximizer hδ0 hδ1 W₀ hW₀_mem hmax_W₀
    obtain ⟨u_star, hu_Ioo, hfp_raw, hsup_scal⟩ := exists_maximizer_scalar ![1, 3] ![h / 2, α / 6]
    have hfp : logistic (α * u_star ^ 2 + h) = u_star := by
      have harg : 2 * ∑ j : Fin 2, ![h / 2, α / 6] j * ((![1, 3] j : ℕ) : ℝ) *
          u_star ^ (![1, 3] j - 1) = α * u_star ^ 2 + h := by simp [Fin.sum_univ_two]; ring
      dsimp only [logistic]; rwa [← harg]
    have hae_const := ae_eq_const_of_contraction hα_abs W₀ (Set.Ioo_subset_Icc_self hu_Ioo) hfp hEL
    let uI : I := ⟨u_star, Set.Ioo_subset_Icc_self hu_Ioo⟩
    have hcut : cutDist W₀ (Graphon.const volume uI) = 0 :=
      cutDist_eq_zero_of_aeEq_unitInterval (hae_const.mono fun p hp ↦ by
        change W₀ p.1 p.2 = Graphon.const volume uI p.1 p.2
        simpa [uI] using hp)
    have hobj_const := edgeTriangleGraphonObj_eq_of_cutDist_zero (α := α) (h := h) hcut
    have hconst_val : edgeTriangleGraphonObj α h (Graphon.const volume uI) =
        (α / 6 : ℝ) * u_star ^ 3 + (h / 2 : ℝ) * u_star -
          (1 / 2 : ℝ) * (u_star * Real.log u_star + (1 - u_star) * Real.log (1 - u_star)) := by
      dsimp only [edgeTriangleGraphonObj]
      rw [homDensity_const, homDensity_const, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Fintype.card_fin]
      simp [uI]
    have hfn : (fun v : ℝ ↦ ∑ j : Fin 2, ![h / 2, α / 6] j * v ^ ![1, 3] j -
          1 / 2 * (v * Real.log v + (1 - v) * Real.log (1 - v))) =
        fun v ↦ (α / 6 : ℝ) * v ^ 3 + (h / 2 : ℝ) * v -
          (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v)) := funext fun v ↦ by
      simp [Fin.sum_univ_two]; ring
    have hsup_graphon : sSup (Set.range (ergGraphonObj H β)) = edgeTriangleGraphonObj α h W₀ := by
      refine le_antisymm (csSup_le ⟨_, ⟨SeparationQuotient.mk W₀, rfl⟩⟩ (by
        rintro _ ⟨x, rfl⟩; obtain ⟨V, rfl⟩ := SeparationQuotient.surjective_mk x
        rw [← edgeTriangleGraphonObj_eq_ergGraphonObj]; exact hmax_W₀ V)) ?_
      rw [edgeTriangleGraphonObj_eq_ergGraphonObj]
      refine le_csSup ⟨|h / 2| + |α / 6| + Real.log 2 / 2, ?_⟩ ⟨_, rfl⟩
      rintro _ ⟨x, rfl⟩; rw [ergGraphonObj_def]
      have h0 := homDensityOnSpace_le_one (H 0) x; have h0n := homDensityOnSpace_nonneg (H 0) x
      have h1 := homDensityOnSpace_le_one (H 1) x; have h1n := homDensityOnSpace_nonneg (H 1) x
      have hr := graphonRateOnSpace_nonneg one_half_mem_Ioo x
      simp only [Fin.sum_univ_two, β, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [le_abs_self (h / 2), neg_le_abs (h / 2), le_abs_self (α / 6), neg_le_abs (α / 6)]
    rw [hsup_graphon, hobj_const, hconst_val, ← congrFun hfn u_star, ← hsup_scal, hfn]

/-- **Limiting free energy of the edge-triangle ERGM**: for all $\alpha > -2$ and
$h \in \mathbb{R}$,
$f_{n;\alpha,h} \to \sup_{u \in [0, 1]} \left(\frac{\alpha}{6} u^3 + \frac{h}{2} u -
\frac{1}{2}(u \ln u + (1 - u)\ln(1 - u))\right)$. -/
theorem tendsto_edgeTriangleFreeEnergy (α h : ℝ) (hα : -2 < α) :
    Tendsto (fun n ↦ edgeTriangleFreeEnergy n α h) atTop
      (𝓝 (sSup ((fun u : ℝ ↦ (α / 6 : ℝ) * u ^ 3 + (h / 2 : ℝ) * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  have hlim := tendsto_ergFreeEnergy
    (fun j : Fin 2 ↦ (⊤ : SimpleGraph (Fin (j.val + 2)))) ![h / 2, α / 6]
  rw [sSup_edgeTriangleGraphonObj_eq hα] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_); dsimp only
  rw [ergFreeEnergy_def, edgeTriangleFreeEnergy_def, ergPartitionFun_def,
    edgeTrianglePartitionFun_def]
  congr 2; exact Finset.sum_congr rfl fun G _ ↦
    congrArg Real.exp (edgeTriangleHamiltonian_eq_ergHamiltonian hn α h G).symm

/-- **Limiting free energy of the floor-modified edge-triangle ERGM**:
$\hat{f}_{n;\alpha,h}$ has the exact same limit as $f_{n;\alpha,h}$ for all $\alpha > -2$ and
$h \in \mathbb{R}$. -/
theorem tendsto_modFreeEnergy (α h : ℝ) (hα : -2 < α) :
    Tendsto (fun n ↦ modFreeEnergy n α h) atTop
      (𝓝 (sSup ((fun u : ℝ ↦ (α / 6 : ℝ) * u ^ 3 + (h / 2 : ℝ) * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  have hdiff : Tendsto (fun n : ℕ ↦ modFreeEnergy n α h - edgeTriangleFreeEnergy n α h)
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 <| squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ abs_modFreeEnergy_sub_edgeTriangleFreeEnergy_le n α h) <| by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := |α|)).mul (tendsto_one_div_atTop_nhds_zero_nat.pow 2)
  simpa only [add_zero, add_sub_cancel] using (tendsto_edgeTriangleFreeEnergy α h hα).add hdiff

/-- **Interior maximizer and fixed-point equation for the edge-triangle ERGM**. -/
theorem exists_maximizer_edgeTriangle (α h : ℝ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (α * u ^ 2 + h) / (1 + Real.exp (α * u ^ 2 + h)) = u ∧
      sSup ((fun v : ℝ ↦ (α / 6 : ℝ) * v ^ 3 + (h / 2 : ℝ) * v -
        (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v))) '' Set.Icc 0 1) =
        (α / 6 : ℝ) * u ^ 3 + (h / 2 : ℝ) * u -
          (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  obtain ⟨u, hu_Ioo, hfp, hsup⟩ := exists_maximizer_scalar ![1, 3] ![h / 2, α / 6]
  have harg : 2 * ∑ j : Fin 2, ![h / 2, α / 6] j * ((![1, 3] j : ℕ) : ℝ) *
      u ^ (![1, 3] j - 1) = α * u ^ 2 + h := by simp [Fin.sum_univ_two]; ring
  have hfn : (fun v : ℝ ↦ ∑ j : Fin 2, ![h / 2, α / 6] j * v ^ ![1, 3] j -
        1 / 2 * (v * Real.log v + (1 - v) * Real.log (1 - v))) =
      fun v ↦ (α / 6 : ℝ) * v ^ 3 + (h / 2 : ℝ) * v -
        (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v)) := funext fun v ↦ by
    simp [Fin.sum_univ_two]; ring
  exact ⟨u, hu_Ioo, by rwa [← harg], by rw [← hfn, hsup, congrFun hfn u]⟩

end EdgeTriangleNegativeAlpha

/-! ### Section 5: 3-Parameter Free-Energy Limits and Fixed-Point Equation -/

section ThreeParameterFreeEnergy

private theorem card_edgeFinset_map {U W : Type*} (F : SimpleGraph U) (e : U ↪ W)
    {inst : Fintype (F.map e).edgeSet} :
    (@SimpleGraph.edgeFinset _ (F.map e) inst).card = Nat.card F.edgeSet := by
  classical
  have h1 : (@SimpleGraph.edgeFinset _ (F.map e) inst).card = (F.edgeSet).ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ e.sym2Map.injective]
  exact h1.trans (Nat.card_coe_set_eq F.edgeSet)

private theorem homDensityFin_map_embedding {U W : Type*} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (e : U ↪ W) {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    homDensityFin (F.map e) G = homDensityFin F G := by
  classical
  rw [← homDensity_finiteGraphGraphon (F.map e) hn G,
    ← homDensity_finiteGraphGraphon F hn G]
  exact TauCeti.DenseGraphLimits.homDensity_map_embedding (finiteGraphGraphon G) F e

/-- **Limiting free energy for arbitrary 3-graph models** with edge counts $1, p, q$ and
couplings $\beta_1 \in \mathbb{R}$, $\beta_2, \beta_3 \ge 0$. -/
theorem tendsto_freeEnergy_three_graphs
    {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (H₃ : SimpleGraph V₃)
    {p q : ℕ} (hH₁ : Nat.card H₁.edgeSet = 1)
    (hH₂ : Nat.card H₂.edgeSet = p) (hH₃ : Nat.card H₃.edgeSet = q)
    (β₁ β₂ β₃ : ℝ) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log (∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * (β₃ * homDensityFin H₃ G +
        β₂ * homDensityFin H₂ G + β₁ * homDensityFin H₁ G))))
      atTop
      (𝓝 (sSup ((fun u : ℝ ↦ β₃ * u ^ q + β₂ * u ^ p + β₁ * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  classical
  let N := Fintype.card V₁ + Fintype.card V₂ + Fintype.card V₃
  let e₁ : V₁ ↪ Fin N := (Fintype.equivFin V₁).toEmbedding.trans (Fin.castLEEmb (by omega))
  let e₂ : V₂ ↪ Fin N := (Fintype.equivFin V₂).toEmbedding.trans (Fin.castLEEmb (by omega))
  let e₃ : V₃ ↪ Fin N := (Fintype.equivFin V₃).toEmbedding.trans (Fin.castLEEmb (by omega))
  let H' : Fin 3 → SimpleGraph (Fin N) := fun j ↦ match j with
    | 0 => H₁.map e₁ | 1 => H₂.map e₂ | 2 => H₃.map e₃
  let β' : Fin 3 → ℝ := fun j ↦ match j with | 0 => β₁ | 1 => β₂ | 2 => β₃
  have hβ : ∀ j : Fin 3, (H' j).edgeFinset.card ≤ 1 ∨ 0 ≤ β' j := fun j ↦ by
    fin_cases j <;> dsimp only [H', β']
    · exact Or.inl ((card_edgeFinset_map H₁ e₁).trans hH₁).le
    · exact Or.inr hβ₂
    · exact Or.inr hβ₃
  have hlim := tendsto_ergFreeEnergy_of_nonneg H' β' hβ
  rw [show (fun u : ℝ ↦ ∑ j : Fin 3, β' j * u ^ (H' j).edgeFinset.card -
        1 / 2 * (u * Real.log u + (1 - u) * Real.log (1 - u))) =
      fun u ↦ β₃ * u ^ q + β₂ * u ^ p + β₁ * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) from funext fun u ↦ by
    rw [Fin.sum_univ_three]; dsimp only [H', β']
    rw [(card_edgeFinset_map H₁ e₁).trans hH₁, (card_edgeFinset_map H₂ e₂).trans hH₂,
      (card_edgeFinset_map H₃ e₃).trans hH₃]; ring] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [ergFreeEnergy_def, ergPartitionFun_def]; congr 2
  refine Finset.sum_congr rfl fun G _ ↦ congrArg Real.exp ?_
  rw [ergHamiltonian_def, Fin.sum_univ_three]
  change (n : ℝ) ^ 2 * (β₁ * homDensityFin (H₁.map e₁) G + β₂ * homDensityFin (H₂.map e₂) G +
    β₃ * homDensityFin (H₃.map e₃) G) = _
  rw [homDensityFin_map_embedding H₁ e₁ hn G, homDensityFin_map_embedding H₂ e₂ hn G,
    homDensityFin_map_embedding H₃ e₃ hn G]; ring

/-- **Limiting free energy of the unmodified 3-parameter ERGM**. -/
theorem tendsto_ergFreeEnergy3p {V₃ : Type*} [Fintype V₃] (H₃ : SimpleGraph V₃)
    {q : ℕ} (hH₃ : Nat.card H₃.edgeSet = q) (β₁ β₂ β₃ : ℝ) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    Tendsto (fun n ↦ ergFreeEnergy3p n H₃ β₁ β₂ β₃) atTop
      (𝓝 (sSup ((fun u : ℝ ↦ β₃ * u ^ q + β₂ * u ^ 3 + β₁ * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  have hc₂ : Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
  have hc₃ : Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num
  refine (tendsto_freeEnergy_three_graphs (⊤ : SimpleGraph (Fin 2))
    (⊤ : SimpleGraph (Fin 3)) H₃ hc₂ hc₃ hH₃ β₁ β₂ β₃ hβ₂ hβ₃).congr fun n ↦ ?_
  rw [ergFreeEnergy3p_def, ergPartitionFun3p_def]; congr 2
  exact Finset.sum_congr rfl fun G _ ↦ by rw [ergHamiltonian3p_def]; congr 1; ring

/-- **Limiting free energy of the floor-modified 3-parameter ERGM**. -/
theorem tendsto_modFreeEnergy3p {V₃ : Type*} [Fintype V₃] (H₃ : SimpleGraph V₃)
    {q : ℕ} (hH₃ : Nat.card H₃.edgeSet = q) (β₁ β₂ β₃ : ℝ) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    Tendsto (fun n ↦ modFreeEnergy3p n H₃ β₁ β₂ β₃) atTop
      (𝓝 (sSup ((fun u : ℝ ↦ β₃ * u ^ q + β₂ * u ^ 3 + β₁ * u -
        (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))) '' Set.Icc 0 1))) := by
  have hdiff : Tendsto
      (fun n : ℕ ↦ modFreeEnergy3p n H₃ β₁ β₂ β₃ - ergFreeEnergy3p n H₃ β₁ β₂ β₃)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ abs_modFreeEnergy3p_sub_ergFreeEnergy3p_le n H₃ β₁ β₂ β₃) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := |β₂|)).mul (tendsto_one_div_atTop_nhds_zero_nat.pow 2)
  simpa only [add_zero, add_sub_cancel] using
    (tendsto_ergFreeEnergy3p H₃ hH₃ β₁ β₂ β₃ hβ₂ hβ₃).add hdiff

/-- **Interior maximizer and fixed-point equation for 3-parameter ERGMs**. -/
theorem exists_maximizer_threeParam (p q : ℕ) (β₁ β₂ β₃ : ℝ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (2 * β₃ * (q : ℝ) * u ^ (q - 1) +
          2 * β₂ * (p : ℝ) * u ^ (p - 1) + 2 * β₁) /
        (1 + Real.exp (2 * β₃ * (q : ℝ) * u ^ (q - 1) +
          2 * β₂ * (p : ℝ) * u ^ (p - 1) + 2 * β₁)) = u ∧
      sSup ((fun v : ℝ ↦ β₃ * v ^ q + β₂ * v ^ p + β₁ * v -
        (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v))) '' Set.Icc 0 1) =
        β₃ * u ^ q + β₂ * u ^ p + β₁ * u -
          (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) := by
  obtain ⟨u, hu_Ioo, hfp, hsup⟩ := exists_maximizer_scalar ![1, p, q] ![β₁, β₂, β₃]
  have harg : 2 * ∑ j : Fin 3, ![β₁, β₂, β₃] j * ((![1, p, q] j : ℕ) : ℝ) *
      u ^ (![1, p, q] j - 1) =
      2 * β₃ * (q : ℝ) * u ^ (q - 1) + 2 * β₂ * (p : ℝ) * u ^ (p - 1) + 2 * β₁ := by
    simp [Fin.sum_univ_three]; ring
  have hfn : (fun v : ℝ ↦ ∑ j : Fin 3, ![β₁, β₂, β₃] j * v ^ ![1, p, q] j -
        1 / 2 * (v * Real.log v + (1 - v) * Real.log (1 - v))) =
      fun v ↦ β₃ * v ^ q + β₂ * v ^ p + β₁ * v -
        (1 / 2 : ℝ) * (v * Real.log v + (1 - v) * Real.log (1 - v)) := funext fun v ↦ by
    simp [Fin.sum_univ_three]; ring
  exact ⟨u, hu_Ioo, by rwa [← harg], by rw [← hfn, hsup, congrFun hfn u]⟩

end ThreeParameterFreeEnergy

end Papers.arxiv_2507_17484
end
