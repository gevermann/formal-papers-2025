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

public import Papers.arxiv_2510_12531.BirthDeathMigration
public import Papers.arxiv_2510_12531.InteractingSkellam
public import Papers.arxiv_2510_12531.TimeChanged

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2510_12531.FiniteJumpProcesses
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Time-Changed Interacting Skellam, BDM, and Waiting-Time Applications

Formalizes Section 4 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 898–918) of Cinque
and Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- **Corollary 4.1 (i)** (lines 900–911): time-changed homogeneous two-group interacting Skellam
  processes solve the Volterra and pointwise Caputo–Bernstein state equations `(2.2)`
  (`volterra_interactingSkellam_timeChanged`, `bernsteinCaputoDeriv_interactingSkellam_timeChanged`,
  concrete witnesses `exists_interactingSkellam_timeChanged_witnesses`).
- **Corollary 4.1 (ii)** (lines 900–911): time-changed homogeneous two-population BDM processes
  solve the Volterra and pointwise Caputo–Bernstein state equations `(3.2)`
  (`volterra_bdm_timeChanged`, `bernsteinCaputoDeriv_bdm_timeChanged`, concrete witnesses
  `exists_bdm_timeChanged_witnesses`).
- **Remark 4.1** (lines 913–917): waiting-time survival function
  `P{J_f > t} = \tilde{l}(t, \bar{\lambda})` for time-changed homogeneous Poisson counters
  (`firstJumpTime`, `timeChanged_firstJumpTime_tail_eq_laplace`), solving `(4.4)` with eigenvalue
  $-\bar{\lambda}$ and concrete witnesses (`exists_remark41_waitingTime_witnesses`).

## Formalization Notes

None for the formalized statements.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Path Regularity, Joint Measurability, and Shared Subordination Helpers -/

private lemma cumulativeRate_const {c t : ℝ} (ht : 0 ≤ t) :
    cumulativeRate (fun _ ↦ c) 0 t = c * t := by
  rw [cumulativeRate_def, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le ht, sub_zero, mul_comm]

private lemma continuousWithinAt_Ici_of_isCadlag_nonneg {h : ℝ → ℝ}
    (hh : IsCadlag (fun x : ℝ≥0 ↦ h (x : ℝ))) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt h (Ici x) x := by
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ h (s : ℝ)) (Ici (Real.toNNReal x))
      (Real.toNNReal x) := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hh.isRightContinuous _, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, Real.coe_toNNReal x hx] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : x ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : x ≤ s) ↦ by
      simp [Real.coe_toNNReal s (hx.trans hs)])

private lemma eventually_eq_right_unitPoissonTimeChange {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hcont : ContinuousOn lam (Ici 0))
    (ω : Measure (ℝ × ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ s in 𝓝[Ici t] t, unitPoissonTimeChange lam s ω = unitPoissonTimeChange lam t ω := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hint : ∀ r ≥ 0, IntegrableOn lam (Ioc 0 r) :=
    fun r _ ↦ integrableOn_Ioc_of_continuousOn_Ici hcont r
  have hmono_cum := cumulativeRate_monoOn hlam hint
  let u : ℝ → ℝ := fun r ↦ cumulativeRate lam 0 r
  have hu_nn : ∀ r ≥ 0, 0 ≤ u r := fun r _ ↦ cumulativeRate_nonneg_of_nonnegOn hlam le_rfl r
  have hf_rc : ContinuousWithinAt (fun x ↦ unitPoissonProcess x ω) (Ici (u t)) (u t) := by
    rw [unitPoissonProcess_def]
    exact continuousWithinAt_Ici_of_isCadlag_nonneg (hsub.1.isCadlag ω) (hu_nn t ht)
  have hcomp_rc : Tendsto (fun s ↦ unitPoissonProcess (u s) ω) (𝓝[Ici t] t)
      (𝓝 (unitPoissonProcess (u t) ω)) :=
    hf_rc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuousOn_cumulativeRate hint).continuousWithinAt ht).mono (Ici_subset_Ici.mpr ht),
       eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ hmono_cum ht (ht.trans hs) hs⟩)
  have hle_k : (⌊unitPoissonProcess (u t) ω⌋₊ : ℝ) ≤ unitPoissonProcess (u t) ω := Nat.floor_le <|
    by rw [← hsub.1.zero_apply ω]; exact hsub.monotoneOn ω le_rfl (hu_nn t ht) (hu_nn t ht)
  filter_upwards [self_mem_nhdsWithin, hcomp_rc.eventually (Iio_mem_nhds (Nat.lt_floor_add_one _))]
    with s hts hs_lt
  have hmono_s := hsub.monotoneOn ω (hu_nn t ht) (hu_nn s (ht.trans hts))
    (hmono_cum ht (ht.trans hts) hts)
  rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (hle_k.trans hmono_s))).mpr
    ⟨hle_k.trans hmono_s, hs_lt⟩

private lemma measurable_uncurry_unitPoissonTimeChange {lam : ℝ → ℝ}
    (hlam : ∀ r ≥ 0, 0 ≤ lam r) (hcont : ContinuousOn lam (Ici 0)) :
    Measurable (fun p : ℝ × Measure (ℝ × ℝ) ↦ unitPoissonTimeChange lam (max p.1 0) p.2) :=
  measurable_uncurry_of_eventually_eq_right
    (fun _ ht ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange hlam
      fun r _ ↦ integrableOn_Ioc_of_continuousOn_Ici hcont r).measurable_eval ht)
    (fun ω _ ht ↦ eventually_eq_right_unitPoissonTimeChange hlam hcont ω ht)

private lemma timeChanged_pair_pmf_eq {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (N₁ : ℝ → Ω → α) (N₂ : ℝ → Ω → β) (H : ℝ → Ω' → ℝ)
    (P : Measure Ω) (Q : Measure Ω') (τ : ℝ) (h : α) (k : β) :
    (P.prod Q).real {z | timeChangedProcess (fun r ω ↦ (N₁ r ω, N₂ r ω)) H τ z = (h, k)} =
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k} :=
  congrArg (P.prod Q).real (by ext z; simp [timeChangedProcess_def, Prod.ext_iff])

private lemma driftOne_pair_pmf_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {N₁ : ℝ → Ω → α} {N₂ : ℝ → Ω → β}
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {τ : ℝ} (hτ : 0 ≤ τ) (h : α) (k : β) :
    (P.prod (expMeasure (1 : ℝ))).real {z | timeChangedProcess N₁ (fun s (_ : ℝ) ↦ s) τ z = h ∧
        timeChangedProcess N₂ (fun s (_ : ℝ) ↦ s) τ z = k} =
      P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k} := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [← timeChanged_pair_pmf_eq,
    timeChanged_pmf_eq_expectation (N := fun r ω ↦ (N₁ r ω, N₂ r ω)) hmN
      (fun r _ ↦ hasBernsteinSubordinatorLaw_driftOne_id.1.measurable_inverseSubordinator r)
      hτ (h, k)]
  simp_rw [inverseSubordinator_id hτ, integral_const, probReal_univ, one_smul]
  exact congrArg P.real (by ext ω; exact Prod.ext_iff)

private lemma integral_halfStable_tail_eq (f : ℝ → ℝ) (t : ℝ) :
    ∫ s in Ioc 0 t, f s * (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
      ∫ s in Ioc 0 t, f s * bernsteinTail 0 (alphaStableBernsteinMeasure (1 / 2)) s :=
  setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [bernsteinTail_alphaStableBernsteinMeasure (by norm_num) (by norm_num) hs.1]

private lemma driftOne_caputo_reg_of_hasDerivAt_bound {u u' : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ r > 0, HasDerivAt u (u' r) r)
    (hu'_cont : ContinuousOn u' (Ioi 0)) (hu'_bdd : ∀ r > 0, |u' r| ≤ C) :
    (∀ r > 0, DifferentiableAt ℝ u r) ∧
    IntegrableOn (fun r ↦ Real.exp (-(1 * r)) * deriv u r) (Ioi 0) ∧
    ContinuousOn (bernsteinCaputoDeriv 0 1 0 u) (Ioi 0) := by
  have hu'_eq : ∀ r > 0, deriv u r = u' r := fun r hr ↦ (hderiv r hr).deriv
  have hm_cont : ContinuousOn (fun r : ℝ ↦ Real.exp (-(1 * r)) * u' r) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul hu'_cont
  refine ⟨fun r hr ↦ (hderiv r hr).differentiableAt,
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mul_const C).mono'
      ((hm_cont.aestronglyMeasurable measurableSet_Ioi).congr (ae_restrict_of_forall_mem
        measurableSet_Ioi fun r (hr : 0 < r) ↦ by dsimp only; rw [hu'_eq r hr]))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, one_mul, hu'_eq r hr]
        exact mul_le_mul_of_nonneg_left (hu'_bdd r hr) (Real.exp_pos _).le),
    hu'_cont.congr fun r hr ↦ by rw [bernsteinCaputoDeriv_def, one_mul, hu'_eq r hr,
      setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by rw [bernsteinTail_zero_measure, mul_zero],
      add_zero]⟩

section PairStencil

variable {Ω Ω' α₁ α₂ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N₁ : ℝ → Ω → α₁} {N₂ : ℝ → Ω → α₂} {rhs : (ℝ → α₁ → α₂ → ℝ) → ℝ → α₁ → α₂ → ℝ}
  {S : Finset ι} {c : ι → α₁ × α₂ → ℝ} {shift : ι → α₁ × α₂ → α₁ × α₂} {q : α₁ × α₂ → ℝ}

private lemma ops_setup_pair
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x) :
    (∀ m, P.real {ω | (N₁ 0 ω, N₂ 0 ω) = m} = q m) ∧
    (∀ m, ContinuousOn (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m}) (Ici 0)) ∧
    (∀ m, HasDerivWithinAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) 0 m)
      (Ici 0) 0) ∧
    (∀ m, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) x m) x) := by
  have hpeq : ∀ x (m : α₁ × α₂),
      P.real {ω | (N₁ x ω, N₂ x ω) = m} = P.real {ω | N₁ x ω = m.1 ∧ N₂ x ω = m.2} :=
    fun x m ↦ congrArg P.real (by ext ω; exact Prod.ext_iff)
  have hd0' : ∀ m, HasDerivWithinAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) 0 m)
      (Ici 0) 0 := fun m ↦ by
    simp_rw [hpeq _ _]; exact (hd0 m.1 m.2).congr_deriv (hrhs_eq _ 0 m).symm
  have hd_pos' : ∀ m, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m})
      (finiteStencilOp S c shift (fun x m' ↦ P.real {ω | (N₁ x ω, N₂ x ω) = m'}) x m) x :=
    fun m x hx ↦ by simp_rw [hpeq _ _]; exact (hd_pos m.1 m.2 x hx).congr_deriv (hrhs_eq _ x m).symm
  exact ⟨fun m ↦ (hpeq 0 m).trans (hp0 m.1 m.2), fun m x (hx : 0 ≤ x) ↦
    (eq_or_lt_of_le hx).elim (fun hx0 ↦ hx0 ▸ (hd0' m).continuousWithinAt)
      (fun hpos ↦ (hd_pos' m x hpos).continuousAt.continuousWithinAt), hd0', hd_pos'⟩

private lemma volterra_pair_of_finiteStencil [MeasurableSpace Ω'] [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    [IsProbabilityMeasure P] {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ b * (pf t h k - pf 0 h k) +
        ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t, rhs pf s h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have hm := volterra_timeChanged_pointProcess_of_finiteStencil (P := P) hH hne hmN
    S c shift q hp0' hp_cont hd0' hd_pos' (h, k) ht
  dsimp only at hm ⊢; simp_rw [timeChanged_pair_pmf_eq N₁ N₂ H P Q] at hm
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
  refine ⟨hm.1, ?_⟩; rw [hm.1]
  exact hm.2.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hrhs_eq pf s (h, k))

private lemma bernsteinCaputoDeriv_pair_of_finiteStencil [MeasurableSpace Ω']
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSingletonClass α₁]
    [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    {Q : Measure Ω'} {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  obtain ⟨hp0', hp_cont, hd0', hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  have heq : (fun τ ↦ (P.prod Q).real {z |
        timeChangedProcess (fun r ω ↦ (N₁ r ω, N₂ r ω)) H τ z = (h, k)}) =
      fun τ ↦ (P.prod Q).real
        {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k} :=
    funext fun τ ↦ timeChanged_pair_pmf_eq N₁ N₂ H P Q τ h k
  have hm := bernsteinCaputoDeriv_timeChanged_pointProcess_of_finiteStencil (P := P) hH hne hs₀
    hmN S c shift q hp0' hp_cont hd0' hd_pos' (h, k) (heq ▸ hu_diff) (heq ▸ hu'_int)
    (heq ▸ hD_cont) ht
  let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
    (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
  dsimp only at hm ⊢; simp_rw [timeChanged_pair_pmf_eq N₁ N₂ H P Q] at hm
  exact ⟨hm.1, hm.2.trans (hrhs_eq pf t (h, k))⟩

private lemma driftOne_caputo_pair_of_finiteStencil [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂] [IsProbabilityMeasure P]
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    (hrhs_eq : ∀ u t x, finiteStencilOp S c shift (fun τ m ↦ u τ m.1 m.2) t x = rhs u t x.1 x.2)
    (hp0 : ∀ h k, P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = q (h, k))
    (hd0 : ∀ h k, HasDerivWithinAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) 0 h k) (Ici 0) 0)
    (hd_pos : ∀ h k, ∀ x > 0, HasDerivAt (fun x ↦ P.real {ω | N₁ x ω = h ∧ N₂ x ω = k})
      (rhs (fun x a b ↦ P.real {ω | N₁ x ω = a ∧ N₂ x ω = b}) x h k) x)
    (h : α₁) (k : α₂) {t : ℝ} (ht : 0 < t) :
    let Q : Measure ℝ := expMeasure 1
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    let pf : ℝ → α₁ → α₂ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = q (h, k) ∧ bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t = rhs pf t h k := by
  have := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨_, hp_cont', _, hd_pos'⟩ := ops_setup_pair hrhs_eq hp0 hd0 hd_pos
  let p : ℝ → α₁ × α₂ → ℝ := fun τ m ↦ P.real {ω | (N₁ τ ω, N₂ τ ω) = m}
  have hEq : Set.EqOn (fun τ ↦ (P.prod (expMeasure 1)).real
      {z | timeChangedProcess N₁ (fun s _ ↦ s) τ z = h ∧
        timeChangedProcess N₂ (fun s _ ↦ s) τ z = k}) (fun τ ↦ p τ (h, k)) (Ici 0) :=
    fun τ hτ ↦ (driftOne_pair_pmf_eq hmN hτ h k).trans
      (congrArg P.real (by ext ω; simp [Prod.ext_iff]))
  obtain ⟨hu_diff, hu'_int, hD_cont⟩ := driftOne_caputo_reg_of_hasDerivAt_bound
    (u' := fun r ↦ finiteStencilOp S c shift p r (h, k))
    (fun r hr ↦
      (hd_pos' (h, k) r hr).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    ((continuousOn_finiteStencilOp S c shift (h, k) fun j _ ↦ hp_cont' _).mono Ioi_subset_Ici_self)
    (fun r hr ↦ by
      simpa [mul_one] using abs_finiteStencilOp_le S c shift (u := p) (C := 1)
        (fun m x _ ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        (h, k) hr.le)
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hasBernsteinSubordinatorLaw_driftOne_id
    (Or.inl one_pos) one_pos hmN hrhs_eq hp0 hd0 hd_pos h k hu_diff hu'_int hD_cont ht

end PairStencil

/-! ### 2. Corollary 4.1 (i): Time-Changed Interacting Skellam Processes -/

section Corollary41_Skellam

/-- Homogeneous right-hand side of the Kolmogorov forward state equation `(2.2)` for a
two-group interacting Skellam-type vector process. -/
def interactingSkellamStateRHS (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (p : ℝ → ℤ → ℤ → ℝ) (t : ℝ) (h k : ℤ) : ℝ :=
  -(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t) * p t h k +
    lam₁ * lam₂ * p t (h - 1) (k - 1) + mu₁ * mu₂ * p t (h + 1) (k + 1) +
    lam₁ * delta₂ * p t (h - 1) k + delta₁ * lam₂ * p t h (k - 1) +
    mu₁ * delta₂ * p t (h + 1) k + delta₁ * mu₂ * p t h (k + 1) +
    (lam₁ * mu₂ + eta₂₁) * p t (h - 1) (k + 1) +
    (mu₁ * lam₂ + eta₁₂) * p t (h + 1) (k - 1)

/-- Definitional unfolding of `interactingSkellamStateRHS`. -/
lemma interactingSkellamStateRHS_def (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (p : ℝ → ℤ → ℤ → ℝ) (t : ℝ) (h k : ℤ) :
    interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ p t h k =
      -(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) t) * p t h k +
        lam₁ * lam₂ * p t (h - 1) (k - 1) + mu₁ * mu₂ * p t (h + 1) (k + 1) +
        lam₁ * delta₂ * p t (h - 1) k + delta₁ * lam₂ * p t h (k - 1) +
        mu₁ * delta₂ * p t (h + 1) k + delta₁ * mu₂ * p t h (k + 1) +
        (lam₁ * mu₂ + eta₂₁) * p t (h - 1) (k + 1) +
        (mu₁ * lam₂ + eta₁₂) * p t (h + 1) (k - 1) := rfl

private def skellamStencilCoeff (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ)
    (j : Fin 9) (_ : ℤ × ℤ) : ℝ :=
  ![-(interactingSkellamTotalRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) 0),
    lam₁ * lam₂, mu₁ * mu₂, lam₁ * delta₂, delta₁ * lam₂,
    mu₁ * delta₂, delta₁ * mu₂, lam₁ * mu₂ + eta₂₁, mu₁ * lam₂ + eta₁₂] j

private def skellamStencilShift (j : Fin 9) (x : ℤ × ℤ) : ℤ × ℤ :=
  ![x, (x.1 - 1, x.2 - 1), (x.1 + 1, x.2 + 1), (x.1 - 1, x.2), (x.1, x.2 - 1),
    (x.1 + 1, x.2), (x.1, x.2 + 1), (x.1 - 1, x.2 + 1), (x.1 + 1, x.2 - 1)] j

private lemma interactingSkellamStateRHS_eq_finiteStencilOp
    (lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ) (u : ℝ → ℤ → ℤ → ℝ) (t : ℝ)
    (x : ℤ × ℤ) :
    finiteStencilOp Finset.univ
        (skellamStencilCoeff lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
        skellamStencilShift (fun τ m ↦ u τ m.1 m.2) t x =
      interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ u t x.1 x.2 := by
  simp only [finiteStencilOp_def, skellamStencilCoeff, skellamStencilShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    interactingSkellamStateRHS_def, interactingSkellamTotalRate_eq]; ring

private lemma interactingSkellam_prob_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)) (h k : ℤ) :
    P.real {ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} = if h = n₁ ∧ k = n₂ then 1 else 0 := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, _, h0, _, _, _⟩
  have hae : ({ω | N₁ 0 ω = h ∧ N₂ 0 ω = k} : Set Ω) =ᵐ[P] {ω | h = n₁ ∧ k = n₂} := by
    filter_upwards [h0] with ω hω; simp [hω.1, hω.2, eq_comm]
  rw [measureReal_congr hae]; by_cases hm : h = n₁ ∧ k = n₂ <;> simp [hm]

private lemma interactingSkellam_hasDerivAt_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)) (h k : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun τ ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k})
      (interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁
        (fun τ a b ↦ P.real {ω | N₁ τ ω = a ∧ N₂ τ ω = b}) x h k) x :=
  hasDerivAt_interactingSkellam_pmf hproc continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    h k hx

/-- **Corollary 4.1 (i) (unconditional Volterra form)**: for a homogeneous
`IsInteractingSkellamProcess`, the subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of
`(2.2)` for all $t \ge 0$ and $h, k \in \mathbb{Z}$. -/
theorem volterra_interactingSkellam_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t,
          interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  exact volterra_pair_of_finiteStencil hH hne hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (interactingSkellamStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (interactingSkellam_prob_zero hproc)
    (fun h' k' ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h' k' le_rfl)
    (fun h' k' _ hx ↦ interactingSkellam_hasDerivAt_const hproc h' k' hx) h k ht

/-- **Corollary 4.1 (i) (pointwise Caputo–Bernstein form `(2.2)`)**: under regularity of
$t \mapsto p^f_{h,k}(t)$, $\mathcal{D}_t^f p^f_{h,k}(t)$ equals `(2.2)` for all $t > 0$. -/
theorem bernsteinCaputoDeriv_interactingSkellam_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℤ} {n₁ n₂ : ℤ} {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (h k : ℤ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k := by
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hH hne hs₀ hmN
    (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (interactingSkellamStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (interactingSkellam_prob_zero hproc)
    (fun h' k' ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h' k' le_rfl)
    (fun h' k' _ hx ↦ interactingSkellam_hasDerivAt_const hproc h' k' hx)
    h k hu_diff hu'_int hD_cont ht

private lemma exists_homog_interactingSkellam_jointMeas (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)) := by
  have := isProbabilityMeasure_unitPoissonLaw
  let rates := interactingSkellamRate (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
    (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁)
  have hr_nn : ∀ j : Fin 8, ∀ r ≥ 0, 0 ≤ rates j r := fun j r _ ↦ by
    rcases interactingSkellamRate_eq (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
      (fun _ ↦ delta₁) (fun _ ↦ delta₂) (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) r
      with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    fin_cases j <;> dsimp [rates] <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> positivity
  have hr_cont : ∀ j : Fin 8, ContinuousOn (rates j) (Ici 0) := interactingSkellamRate_continuousOn
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const
  have hr_int : ∀ j : Fin 8, ∀ t ≥ 0, IntegrableOn (rates j) (Ioc 0 t) :=
    fun j t _ ↦ integrableOn_Ioc_of_continuousOn_Ici (hr_cont j) t
  let Ω := Fin 8 → Measure (ℝ × ℝ); let P : Measure Ω := Measure.pi fun _ ↦ unitPoissonLaw
  let U : Fin 8 → Measure (ℝ × ℝ) → ℝ≥0 → ℕ := fun j x t ↦ unitPoissonTimeChange (rates j) t x
  let M : Fin 8 → ℝ → Ω → ℕ := fun j t ω ↦ unitPoissonTimeChange (rates j) t (ω j)
  have hM : ∀ j, IsNonhomogeneousPoissonProcess P (M j) (rates j) :=
    fun j ↦ isNonhomogeneousPoissonProcess_comp_eval hr_nn hr_int j
  have hind_M : iIndepFun (fun (j : Fin 8) ω (t : ℝ≥0) ↦ M j t ω) P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp U fun j ↦ measurable_pi_iff.mpr fun t ↦
      (isNonhomogeneousPoissonProcess_unitPoissonTimeChange (hr_nn j)
        (hr_int j)).measurable_eval t.2
  let step : Fin 8 → Fin 2 → ℤ := fun j ↦
    ![(interactingSkellamStep j).1, (interactingSkellamStep j).2]
  obtain ⟨hmX, hX0, hiiX, hleftX, hjumpX, hstayX⟩ := infinitesimal_jumps_of_iIndepFun_poisson step
    ![n₁, n₂] (fun j h0 ↦ interactingSkellamStep_ne_zero j (Prod.ext (congrFun h0 0)
      (congrFun h0 1))) hr_nn hr_cont hM hind_M
  let N₁ : ℝ → Ω → ℤ := fun t ω ↦ n₁ + ∑ j : Fin 8, (M j t ω : ℤ) * (interactingSkellamStep j).1
  let N₂ : ℝ → Ω → ℤ := fun t ω ↦ n₂ + ∑ j : Fin 8, (M j t ω : ℤ) * (interactingSkellamStep j).2
  let X : ℝ → Ω → Fin 2 → ℤ := fun t ω i ↦ (![n₁, n₂] : Fin 2 → ℤ) i +
    ∑ j : Fin 8, (M j t ω : ℤ) * step j i
  have hX_eq : ∀ t ω, X t ω 0 = N₁ t ω ∧ X t ω 1 = N₂ t ω := fun t ω ↦
    ⟨by simp [X, N₁, step], by simp [X, N₂, step]⟩
  have hmN₁₂ : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (fun ω ↦ (N₁ t ω, N₂ t ω)) := fun t ht ↦ by
    rw [show (fun ω ↦ (N₁ t ω, N₂ t ω)) = (fun v : Fin 2 → ℤ ↦ (v 0, v 1)) ∘ X t by
      ext ω <;> simp [(hX_eq t ω).1, (hX_eq t ω).2]]
    exact Measurable.of_discrete.comp (hmX ht)
  have hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
      (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) := by
    rw [isInteractingSkellamProcess_iff]
    refine ⟨inferInstance, fun t ht ↦ ⟨(hmN₁₂ ht).fst, (hmN₁₂ ht).snd⟩,
      hX0.mono fun ω hω ↦ ⟨(hX_eq 0 ω).1.symm.trans (congrFun hω 0),
        (hX_eq 0 ω).2.symm.trans (congrFun hω 1)⟩, fun k grid hmono ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · let ψ : (Fin 2 → ℤ) →+ ℤ × ℤ := ⟨⟨fun v ↦ (v 0, v 1), rfl⟩, fun _ _ ↦ rfl⟩
      exact ((hiiX.map' (f := ψ) Measurable.of_discrete) k grid hmono).congr fun i ↦
        Eventually.of_forall fun ω ↦ Prod.ext (by simp [ψ, N₁, step]) (by simp [ψ, N₂, step])
    · refine (hleftX ht).congr fun s ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
      simp only [mem_ofPred_eq, ne_eq, funext_iff, Fin.forall_fin_two, N₁, N₂, step,
        Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    · let v : Fin 2 → ℤ := ![(interactingSkellamStep j).1, (interactingSkellamStep j).2]
      have hset : ∀ δ, {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).2} =
          {ω | X (t + δ) ω - X t ω = v} := fun δ ↦ Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, Pi.sub_apply,
          (hX_eq _ ω).1, (hX_eq _ ω).2, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrate : (∑ c : Fin 8, if step c = v then rates c t else 0) = rates j t := by
        rw [Finset.sum_eq_single j (fun c _ hcj ↦ ite_eq_right_iff.mpr fun hcv ↦ absurd
          (interactingSkellamStep_injective (Prod.ext (congrFun hcv 0) (congrFun hcv 1))) hcj)
          fun hj' ↦ absurd (Finset.mem_univ j) hj']
        exact ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
      simpa only [hset, hrate] using hjumpX ht v fun h0 ↦
        interactingSkellamStep_ne_zero j (Prod.ext (congrFun h0 0) (congrFun h0 1))
    · have hset : ∀ δ, {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} =
          {ω | X (t + δ) ω = X t ω} := fun δ ↦ Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, (hX_eq _ ω).1, (hX_eq _ ω).2]
      simpa only [hset, interactingSkellamTotalRate_def] using hstayX ht
  refine ⟨Ω, inferInstance, P, N₁, N₂, hproc,
    measurable_uncurry_of_eventually_eq_right hmN₁₂ fun ω t ht ↦ ?_⟩
  filter_upwards [eventually_all.mpr fun j ↦
    eventually_eq_right_unitPoissonTimeChange (hr_nn j) (hr_cont j) (ω j) ht] with s hs
  exact Prod.ext (by simp [N₁, M, hs]) (by simp [N₂, M, hs])

/-- **Concrete Corollary 4.1 (i) witnesses**: for any nonnegative constant rates and initial
state $(n_1, n_2) \in \mathbb{Z}^2$, constructs an explicit $8$-Poisson homogeneous
`IsInteractingSkellamProcess` `(N₁, N₂)` satisfying BOTH the $\frac{1}{2}$-stable Volterra
state equation and the positive unit-drift Caputo–Bernstein state equation `(2.2)`. -/
theorem exists_interactingSkellam_timeChanged_witnesses (n₁ n₂ : ℤ)
    {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmu₁ : 0 ≤ mu₁) (hmu₂ : 0 ≤ mu₂)
    (hdelta₁ : 0 ≤ delta₁) (hdelta₂ : 0 ≤ delta₂) (heta₁₂ : 0 ≤ eta₁₂) (heta₂₁ : 0 ≤ eta₂₁) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℤ),
      IsInteractingSkellamProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ delta₁) (fun _ ↦ delta₂)
        (fun _ ↦ eta₁₂) (fun _ ↦ eta₂₁) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
       ∀ (h k : ℤ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t,
               interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf s h k) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℤ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℤ → ℤ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
           bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t =
             interactingSkellamStateRHS lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ pf t h k) := by
  obtain ⟨Ω, _, P, N₁, N₂, hproc, hmN⟩ := exists_homog_interactingSkellam_jointMeas n₁ n₂
    hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
  have := (isInteractingSkellamProcess_iff ..).mp hproc |>.1
  refine ⟨Ω, inferInstance, P, N₁, N₂, hproc, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H h k t ht
    have hv := volterra_interactingSkellam_timeChanged hproc hmN hH (Or.inr htop) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H h k t ht
    exact driftOne_caputo_pair_of_finiteStencil hmN
      (q := fun m : ℤ × ℤ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
      (interactingSkellamStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
      (interactingSkellam_prob_zero hproc)
      (fun h' k' ↦ hasDerivWithinAt_interactingSkellam_pmf hproc h' k' le_rfl)
      (fun h' k' _ hx ↦ interactingSkellam_hasDerivAt_const hproc h' k' hx) h k ht

end Corollary41_Skellam

/-! ### 3. Corollary 4.1 (ii): Time-Changed Birth-Death-Migration Processes -/

section Corollary41_BDM

private def bdmStencilCoeff (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ) (j : Fin 7) (x : ℕ × ℕ) : ℝ :=
  ![-((lam₁ + mu₁ + eta₁) * (x.1 : ℝ) + (lam₂ + mu₂ + eta₂) * (x.2 : ℝ)),
    if x.1 = 0 then 0 else lam₁ * ((x.1 - 1 : ℕ) : ℝ),
    if x.2 = 0 then 0 else lam₂ * ((x.2 - 1 : ℕ) : ℝ),
    mu₁ * ((x.1 + 1 : ℕ) : ℝ), mu₂ * ((x.2 + 1 : ℕ) : ℝ),
    if x.2 = 0 then 0 else eta₁ * ((x.1 + 1 : ℕ) : ℝ),
    if x.1 = 0 then 0 else eta₂ * ((x.2 + 1 : ℕ) : ℝ)] j

private def bdmStencilShift (j : Fin 7) (x : ℕ × ℕ) : ℕ × ℕ :=
  ![x, (x.1 - 1, x.2), (x.1, x.2 - 1), (x.1 + 1, x.2), (x.1, x.2 + 1),
    (x.1 + 1, x.2 - 1), (x.1 - 1, x.2 + 1)] j

private lemma bdmStateRHS_eq_finiteStencilOp (lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ)
    (u : ℝ → ℕ → ℕ → ℝ) (t : ℝ) (x : ℕ × ℕ) :
    finiteStencilOp Finset.univ (bdmStencilCoeff lam₁ lam₂ mu₁ mu₂ eta₁ eta₂) bdmStencilShift
        (fun τ m ↦ u τ m.1 m.2) t x =
      bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
        (fun _ ↦ eta₁) (fun _ ↦ eta₂) u t x.1 x.2 := by
  simp only [finiteStencilOp_def, bdmStencilCoeff, bdmStencilShift, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, bdmStateRHS_def]
  split_ifs <;> ring

/-- **Corollary 4.1 (ii) (unconditional Volterra form)**: for a homogeneous BDM process, the
subordinated PMF $p^f_{h,k}(t)$ solves the Volterra form of `(3.2)` for all $t \ge 0$. -/
theorem volterra_bdm_timeChanged {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (h k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      b * (pf t h k - pf 0 h k) +
          ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) * bernsteinTail 0 ν s =
        ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁)
          (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf s h k := by
  have := hP.isProbabilityMeasure
  exact volterra_pair_of_finiteStencil hH hne hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

/-- **Corollary 4.1 (ii) (pointwise Caputo–Bernstein form `(3.2)`)**: under regularity of
$t \mapsto p^f_{h,k}(t)$, $\mathcal{D}_t^f p^f_{h,k}(t)$ equals `bdmStateRHS` `(3.2)`. -/
theorem bernsteinCaputoDeriv_bdm_timeChanged {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ} {lam₁ lam₂ mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ lam₁) (fun _ ↦ lam₂)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hmN : Measurable (fun p : ℝ × Ω ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)))
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (h k : ℕ)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ ↦ (P.prod Q).real
      {z | timeChangedProcess N₁ H τ z = h ∧ timeChangedProcess N₂ H τ z = k})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
      (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
    pf 0 h k = (if h = n₁ ∧ k = n₂ then 1 else 0) ∧
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ pf τ h k) t =
        bdmStateRHS (fun _ ↦ lam₁) (fun _ ↦ lam₂) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) pf t h k := by
  have := hP.isProbabilityMeasure
  exact bernsteinCaputoDeriv_pair_of_finiteStencil hH hne hs₀ hmN
    (q := fun m : ℕ × ℕ ↦ if m.1 = n₁ ∧ m.2 = n₂ then 1 else 0)
    (bdmStateRHS_eq_finiteStencilOp lam₁ lam₂ mu₁ mu₂ eta₁ eta₂)
    hP.prob_zero (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
    (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k hu_diff hu'_int hD_cont ht

/-- **Concrete Corollary 4.1 (ii) witnesses**: pure-death process on $(\mathbb{R}, \mathrm{Exp}(r))$
satisfying the $\frac{1}{2}$-stable Volterra and unit-drift Caputo–Bernstein `(3.2)` equations. -/
theorem exists_bdm_timeChanged_witnesses {r : ℝ} (hr : 0 < r) :
    let P : Measure ℝ := expMeasure r
    let N₁ : ℝ → ℝ → ℕ := fun τ x ↦ if τ < x then 1 else 0
    let N₂ : ℝ → ℝ → ℕ := fun _ _ ↦ 0
    IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun s ω ↦ prmSubordinator Q₀ s ω + 0 * s
       ∀ (h k : ℕ) {t : ℝ}, 0 ≤ t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           ∫ s in Ioc 0 t, (pf (t - s) h k - pf 0 h k) *
               (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             ∫ s in Ioc 0 t, bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf s h k) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ (h k : ℕ) {t : ℝ}, 0 < t →
         let pf : ℝ → ℕ → ℕ → ℝ := fun τ h' k' ↦
           (P.prod Q).real {z | timeChangedProcess N₁ H τ z = h' ∧ timeChangedProcess N₂ H τ z = k'}
         pf 0 h k = (if h = 1 ∧ k = 0 then 1 else 0) ∧
           bernsteinCaputoDeriv 0 1 0 (fun τ ↦ pf τ h k) t =
             bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
               (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) pf t h k) := by
  intro P N₁ N₂; have := isProbabilityMeasure_expMeasure hr
  have hprob_val : ∀ (h k : ℕ) {τ : ℝ}, 0 ≤ τ → P.real {x | N₁ τ x = h ∧ N₂ τ x = k} =
      if k = 0 then (if h = 0 then 1 - Real.exp (-(r * τ)) else
        if h = 1 then Real.exp (-(r * τ)) else 0) else 0 := by
    intro h k τ hτ; rcases k with _ | m
    · rcases h with _ | _ | m
      · rw [show {x : ℝ | N₁ τ x = 0 ∧ N₂ τ x = 0} = (Ioi τ)ᶜ by ext x; simp [N₁, N₂],
          measureReal_compl measurableSet_Ioi, probReal_univ,
          TauCeti.Probability.measureReal_Ioi_expMeasure hr τ]; simp [hτ]
      · rw [show {x : ℝ | N₁ τ x = 0 + 1 ∧ N₂ τ x = 0} = Ioi τ by ext x; simp [N₁, N₂],
          TauCeti.Probability.measureReal_Ioi_expMeasure hr τ]; simp [hτ]
      · rw [show {x : ℝ | N₁ τ x = m + 1 + 1 ∧ N₂ τ x = 0} = ∅ by
          ext x; by_cases hx : τ < x <;> simp [N₁, N₂, hx], measureReal_empty]; simp
    · rw [show {x : ℝ | N₁ τ x = h ∧ N₂ τ x = m + 1} = ∅ by ext x; simp [N₂],
        measureReal_empty]; simp
  have hP : IsBirthDeathMigrationProcess P N₁ N₂ 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isBirthDeathMigrationProcess_iff]
    refine ⟨inferInstance, fun t _ ↦ ⟨Measurable.ite measurableSet_Ioi measurable_const
        measurable_const, measurable_const⟩,
      by filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx; simp [N₁, N₂, hx],
      fun h k t ht ↦ ?_⟩
    have hd_base : HasDerivWithinAt (fun τ ↦ if k = 0 then (if h = 0 then 1 - Real.exp (-(r * τ))
          else if h = 1 then Real.exp (-(r * τ)) else 0) else 0)
        (bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ r) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun τ h' k' ↦ P.real {x | N₁ τ x = h' ∧ N₂ τ x = k'}) t h k) (Ici 0) t := by
      rw [bdmStateRHS_def]; rcases k with _ | m
      · rcases h with _ | _ | m
        · have hd : HasDerivAt (fun τ ↦ 1 - Real.exp (-r * τ)) (r * Real.exp (-r * t)) t :=
            ((hasDerivAt_const t (1 : ℝ)).sub
              ((hasDerivAt_id' t).const_mul (-r)).exp).congr_deriv (by ring)
          simpa [neg_mul, hprob_val 1 0 ht] using hd.hasDerivWithinAt
        · have hd : HasDerivAt (fun τ ↦ Real.exp (-r * τ)) (-r * Real.exp (-r * t)) t :=
            (((hasDerivAt_id' t).const_mul (-r)).exp).congr_deriv (by ring)
          simpa [neg_mul, hprob_val 1 0 ht, hprob_val 2 0 ht] using hd.hasDerivWithinAt
        · simpa [hprob_val (m + 2) 0 ht, hprob_val (m + 3) 0 ht] using
            hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
      · simpa [hprob_val h (m + 1) ht, hprob_val (h + 1) (m + 1) ht] using
          hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    exact hd_base.congr_of_eventuallyEq_of_mem
      (by filter_upwards [self_mem_nhdsWithin] with τ hτ using hprob_val h k hτ) ht
  have hmN : Measurable (fun p : ℝ × ℝ ↦ (N₁ (max p.1 0) p.2, N₂ (max p.1 0) p.2)) := by
    refine measurable_uncurry_of_eventually_eq_right
      (fun _ ht ↦ (hP.measurable_eval ht).1.prodMk (hP.measurable_eval ht).2) fun x t ht ↦ ?_
    by_cases htx : t < x
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htx)] with s (hs : s < x)
      simp [N₁, N₂, htx, hs]
    · filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
      simp [N₁, N₂, htx, show ¬ s < x from fun hlt ↦ htx (hs.trans_lt hlt)]
  refine ⟨hP, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H h k t ht
    have hv := volterra_bdm_timeChanged hP hmN hH (Or.inr htop) h k ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H h k t ht
    exact driftOne_caputo_pair_of_finiteStencil hmN
      (q := fun m : ℕ × ℕ ↦ if m.1 = 1 ∧ m.2 = 0 then 1 else 0)
      (bdmStateRHS_eq_finiteStencilOp 0 0 r 0 0 0) hP.prob_zero
      (fun h' k' ↦ hP.hasDerivWithinAt_prob h' k' le_rfl)
      (fun h' k' _ hx ↦ hP.hasDerivAt_prob h' k' hx) h k ht

end Corollary41_BDM

/-! ### 4. Remark 4.1: Waiting-Time Tail Laplace Identity and Eigenfunction Equations -/

section Remark41

/-- First-jump waiting time $J(\omega) = \inf \{s \ge 0 : N(s, \omega) \ne 0\}$ in `EReal`. -/
def firstJumpTime {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω) : EReal :=
  sInf ((↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0})

/-- Definitional unfolding of `firstJumpTime`. -/
lemma firstJumpTime_def {Ω : Type*} (N : ℝ → Ω → ℕ) (ω : Ω) :
    firstJumpTime N ω = sInf ((↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0}) := rfl

/-- Homogeneous Poisson zero-count probability $P\{N(t) = 0\} = e^{-\bar{\lambda} t}$. -/
theorem prob_eval_zero_const_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N t ω = 0} = Real.exp (-lam_bar * t) := by
  rw [measureReal_def, show {ω | N t ω = 0} = N t ⁻¹' {0} from rfl,
    ← Measure.map_apply (hN.measurable_eval ht) (measurableSet_singleton 0),
    (hN.hasLaw_eval ht).map_eq, ← measureReal_def,
    TauCeti.Probability.poissonMeasure_real_singleton_zero,
    cumulativeRate_const ht, Real.coe_toNNReal _ (mul_nonneg hlam ht), neg_mul]

/-- Pathwise equivalence $\{J > t\} = \{N(t) = 0\}$ for non-decreasing locally right-constant
paths. -/
theorem firstJumpTime_gt_iff_eval_zero {Ω : Type*} {N : ℝ → Ω → ℕ} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hmono : MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᶠ s in 𝓝[Ici t] t, N s ω = N t ω) :
    (t : EReal) < firstJumpTime N ω ↔ N t ω = 0 := by
  rw [firstJumpTime_def]; constructor
  · intro hlt; by_contra hne
    have hmem : (t : EReal) ∈ (↑) '' {s : ℝ | 0 ≤ s ∧ N s ω ≠ 0} := ⟨t, ⟨ht, hne⟩, rfl⟩
    exact not_lt.mpr (sInf_le hmem) hlt
  · intro h0; change {s | N s ω = N t ω} ∈ 𝓝[Ici t] t at hrc
    rw [Metric.mem_nhdsWithin_iff] at hrc; obtain ⟨δ, hδ, hball⟩ := hrc
    refine (EReal.coe_lt_coe_iff.mpr (by linarith : t < t + δ / 2)).trans_le (le_sInf ?_)
    rintro _ ⟨s, ⟨hs0, hs_ne⟩, rfl⟩; rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
    rcases le_or_gt s t with hst | hts
    · exact hs_ne (Nat.eq_zero_of_le_zero (h0 ▸ hmono hs0 ht hst))
    · have hbm : s ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]; linarith
      exact hs_ne ((hball ⟨hbm, hts.le⟩).trans h0)

/-- Almost-sure equivalence $\{J_f > t\} = \{N(L_H(t)) = 0\}$ on `P.prod Q`. -/
theorem timeChanged_firstJumpTime_tail_ae_eq {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ({z : Ω × Ω' | (t : EReal) < firstJumpTime (timeChangedProcess N H) z} : Set (Ω × Ω'))
      =ᵐ[P.prod Q] {z : Ω × Ω' | timeChangedProcess N H t z = 0} := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae (hmono.and hrc),
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).ae
      ((hH.ae_continuousOn_inverseSubordinator hne).and (hH.ae_unboundedAbove hne'))]
    with z ⟨hz_mono, hz_rc⟩ ⟨hLz_cont, hLz_unb⟩
  have hLz_mono := inversePath_monotoneOn (fun x ↦ H x z.2) hLz_unb
  exact firstJumpTime_gt_iff_eval_zero ht
    (fun a ha b' hb hab ↦ hz_mono (inverseSubordinator_nonneg H a z.2)
      (inverseSubordinator_nonneg H b' z.2) (hLz_mono ha hb hab))
    ((tendsto_nhdsWithin_iff.mpr
      ⟨((hLz_cont.continuousWithinAt ht).mono (Ici_subset_Ici.mpr ht)).tendsto,
        by filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
           exact hLz_mono ht (ht.trans hts) hts⟩).eventually
      (hz_rc _ (inverseSubordinator_nonneg H t z.2)))

/-- **Remark 4.1 (Laplace tail identity for $N \circ L_H$)**:
$(P \otimes Q)\{N(L_H(t)) = 0\} = \tilde{l}(t, \bar{\lambda})$ for all $t \ge 0$. -/
theorem timeChanged_poisson_zero_prob_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | timeChangedProcess N H t z = 0} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have := hN.isProbabilityMeasure; have := hH.1.isLevyProcess.isProbabilityMeasure
  rw [timeChanged_pmf_eq_expectation hmN (fun r _ ↦ hH.1.measurable_inverseSubordinator r) ht 0,
    inverseSubordinatorLaplace_def]
  exact integral_congr_ae (ae_of_all _ fun ω' ↦
    prob_eval_zero_const_of_isNonhomogeneousPoissonProcess hN hlam
      (inverseSubordinator_nonneg H t ω'))

/-- **Remark 4.1 (Waiting-time tail identity)**:
$(P \otimes Q)\{J_f > t\} = \tilde{l}(t, \bar{\lambda})$ for all $t \ge 0$. -/
theorem timeChanged_firstJumpTime_tail_eq_laplace {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    (P.prod Q).real {z | (t : EReal) < firstJumpTime (timeChangedProcess N H) z} =
      inverseSubordinatorLaplace H Q t lam_bar := by
  have := hN.isProbabilityMeasure
  rw [measureReal_congr (timeChanged_firstJumpTime_tail_ae_eq hH hne hmono hrc ht)]
  exact timeChanged_poisson_zero_prob_eq_laplace hN hlam hmN hH ht

/-- **Remark 4.1 (Volterra eigenfunction equation `(4.4)` for $P\{J_f > t\}$)**. -/
theorem volterra_timeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
    S 0 = 1 ∧
      b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s =
        -lam_bar * ∫ s in Ioc 0 t, S s := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let S : ℝ → ℝ := fun τ ↦
    (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
  have hS : Set.EqOn S (fun τ ↦ inverseSubordinatorLaplace H Q τ lam_bar) (Ici 0) :=
    fun r hr ↦ timeChanged_firstJumpTime_tail_eq_laplace hN hlam hmN hmono hrc hH hne hr
  refine ⟨(hS le_rfl).trans (inverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply _), ?_⟩
  have h1 : ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s = ∫ s in Ioc 0 t,
      (inverseSubordinatorLaplace H Q (t - s) lam_bar - 1) * bernsteinTail 0 ν s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hS (sub_nonneg.mpr hs.2)]
  have h2 : ∫ s in Ioc 0 t, S s = ∫ s in Ioc 0 t, inverseSubordinatorLaplace H Q s lam_bar :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hS hs.1.le
  change b * (S t - 1) + ∫ s in Ioc 0 t, (S (t - s) - 1) * bernsteinTail 0 ν s =
    -lam_bar * ∫ s in Ioc 0 t, S s
  rw [hS ht, h1, h2]; exact volterra_inverseSubordinatorLaplace hH hne hlam ht

/-- **Remark 4.1 (Caputo–Bernstein eigenfunction equation `(4.4)` for $P\{J_f > t\}$)**. -/
theorem bernsteinCaputoDeriv_timeChanged_firstJumpTime_tail {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 ≤ lam_bar)
    (hmN : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2))
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {H : ℝ → Ω' → ℝ} {b s₀ : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw Q H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀)
    (hu_diff : ∀ r > 0, DifferentiableAt ℝ (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) r)
    (hu'_int : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * deriv (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}) r) (Ioi 0))
    (hD_cont : ContinuousOn (bernsteinCaputoDeriv 0 b ν (fun τ : ℝ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z})) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    let S : ℝ → ℝ := fun τ ↦
      (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
    S 0 = 1 ∧ bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  let S : ℝ → ℝ := fun τ ↦
    (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
  have hS : Set.EqOn S (fun τ ↦ inverseSubordinatorLaplace H Q τ lam_bar) (Ici 0) :=
    fun r hr ↦ timeChanged_firstJumpTime_tail_eq_laplace hN hlam hmN hmono hrc hH hne hr
  have hD_eq : ∀ r > 0, bernsteinCaputoDeriv 0 b ν S r =
      bernsteinCaputoDeriv 0 b ν (fun τ ↦ inverseSubordinatorLaplace H Q τ lam_bar) r :=
    fun r hr ↦ by
      rw [bernsteinCaputoDeriv_def, bernsteinCaputoDeriv_def, integral_Ioc_eq_integral_Ioo,
        (hS.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq, integral_Ioc_eq_integral_Ioo]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [(hS.eventuallyEq_of_mem (Ici_mem_nhds (sub_pos.mpr hs.2))).deriv_eq]
  refine ⟨(hS le_rfl).trans (inverseSubordinatorLaplace_zero hH.1.isLevyProcess.zero_apply _), ?_⟩
  change bernsteinCaputoDeriv 0 b ν S t = -lam_bar * S t; rw [hD_eq t ht, hS ht.le]
  exact bernsteinCaputoDeriv_inverseSubordinatorLaplace hH hne hs₀ hlam
    (fun r hr ↦ (hu_diff r hr).congr_of_eventuallyEq
      (hS.symm.eventuallyEq_of_mem (Ici_mem_nhds hr)))
    (hu'_int.congr_fun (fun r (hr : 0 < r) ↦ by
      dsimp only; rw [(hS.eventuallyEq_of_mem (Ici_mem_nhds hr)).deriv_eq]) measurableSet_Ioi)
    (hD_cont.congr fun r hr ↦ (hD_eq r hr).symm) ht

/-- **Concrete Remark 4.1 witnesses**: canonical Poisson counter solving both the
$\frac{1}{2}$-stable Volterra and unit-drift Caputo–Bernstein waiting-time equations `(4.4)`. -/
theorem exists_remark41_waitingTime_witnesses {lam_bar : ℝ} (hlam : 0 < lam_bar) :
    let P := unitPoissonLaw
    let N := unitPoissonTimeChange (fun _ ↦ lam_bar)
    IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar) ∧
      (let ν := alphaStableBernsteinMeasure (1 / 2)
       let Q₀ := ν.map ((↑) : ℝ≥0 → ℝ)
       let _ : SigmaFinite Q₀ := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
         (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
       let Q := ((volume.restrict (Ioi (0 : ℝ))).prod Q₀).poissonLaw
       let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun r ω ↦ prmSubordinator Q₀ r ω + 0 * r
       ∀ {t : ℝ}, 0 ≤ t →
         let S : ℝ → ℝ := fun τ ↦
           (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
         S 0 = 1 ∧
           ∫ s in Ioc 0 t, (S (t - s) - 1) * (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
             -lam_bar * ∫ s in Ioc 0 t, S s) ∧
      (let Q : Measure ℝ := expMeasure 1
       let H : ℝ → ℝ → ℝ := fun s _ ↦ s
       ∀ {t : ℝ}, 0 < t →
         let S : ℝ → ℝ := fun τ ↦
           (P.prod Q).real {z | (τ : EReal) < firstJumpTime (timeChangedProcess N H) z}
         S 0 = 1 ∧ S t = Real.exp (-lam_bar * t) ∧
           bernsteinCaputoDeriv 0 1 0 S t = -lam_bar * S t) := by
  have := isProbabilityMeasure_unitPoissonLaw
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  have hint : ∀ t ≥ 0, IntegrableOn (fun _ : ℝ ↦ lam_bar) (Ioc 0 t) :=
    fun t _ ↦ integrableOn_Ioc_of_continuousOn_Ici continuousOn_const t
  have hN := isNonhomogeneousPoissonProcess_unitPoissonTimeChange (fun _ _ ↦ hlam.le) hint
  have hmN := measurable_uncurry_unitPoissonTimeChange (fun _ _ ↦ hlam.le) continuousOn_const
  have hmono : ∀ᵐ ω ∂unitPoissonLaw, MonotoneOn (fun s ↦ unitPoissonTimeChange
      (fun _ ↦ lam_bar) s ω) (Ici 0) := ae_of_all _ fun ω s hs t' ht' hst ↦ by
    dsimp only; rw [unitPoissonTimeChange_def, unitPoissonTimeChange_def]
    exact Nat.floor_mono <| hsub.monotoneOn ω
      (cumulativeRate_nonneg_of_nonnegOn (fun _ _ ↦ hlam.le) le_rfl s)
      (cumulativeRate_nonneg_of_nonnegOn (fun _ _ ↦ hlam.le) le_rfl t')
      (cumulativeRate_monoOn (fun _ _ ↦ hlam.le) hint hs ht' hst)
  have hrc : ∀ᵐ ω ∂unitPoissonLaw, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x,
      unitPoissonTimeChange (fun _ ↦ lam_bar) r ω = unitPoissonTimeChange (fun _ ↦ lam_bar) x ω :=
    ae_of_all _ fun ω _ hx ↦ eventually_eq_right_unitPoissonTimeChange
      (fun _ _ ↦ hlam.le) continuousOn_const ω hx
  refine ⟨hN, ?_, ?_⟩
  · obtain ⟨hH, htop, _, _, _⟩ := exists_hasBernsteinSubordinatorLaw_half_stable_volterra
    intro ν Q₀ instQ₀ Q H t ht
    have hv := volterra_timeChanged_firstJumpTime_tail hN hlam.le hmN hmono hrc hH (Or.inr htop) ht
    dsimp only at hv ⊢; rw [zero_mul, zero_add] at hv
    exact ⟨hv.1, (integral_halfStable_tail_eq _ t).trans hv.2⟩
  · intro Q H t ht
    have := isProbabilityMeasure_expMeasure one_pos
    have hH : HasBernsteinSubordinatorLaw Q H 1 0 := hasBernsteinSubordinatorLaw_driftOne_id
    let S : ℝ → ℝ := fun τ ↦ (unitPoissonLaw.prod Q).real {z | (τ : EReal) <
      firstJumpTime (timeChangedProcess (unitPoissonTimeChange fun _ ↦ lam_bar) H) z}
    have hS : Set.EqOn S (fun τ ↦ Real.exp (-lam_bar * τ)) (Ici 0) := fun r (hr : 0 ≤ r) ↦ by
      have h1 := timeChanged_firstJumpTime_tail_eq_laplace hN hlam.le hmN hmono hrc
        hH (Or.inl one_pos) hr
      rw [inverseSubordinatorLaplace_def] at h1
      simp_rw [show ∀ z, inverseSubordinator H r z = r from fun z ↦ inverseSubordinator_id hr z]
        at h1
      simpa [S, integral_const, probReal_univ] using h1
    obtain ⟨hu_diff, hu'_int, hD_cont⟩ := driftOne_caputo_reg_of_hasDerivAt_bound
      (u' := fun r ↦ -lam_bar * Real.exp (-lam_bar * r))
      (fun r hr ↦ ((((hasDerivAt_id' r).const_mul (-lam_bar)).exp).congr_deriv
        (by ring)).congr_of_eventuallyEq (hS.eventuallyEq_of_mem (Ici_mem_nhds hr)))
      (by fun_prop) (fun r hr ↦ by
        rw [abs_mul, abs_neg, abs_of_pos hlam, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hcap := bernsteinCaputoDeriv_timeChanged_firstJumpTime_tail hN hlam.le hmN hmono hrc
      hH (Or.inl one_pos) one_pos hu_diff hu'_int hD_cont ht
    exact ⟨hcap.1, hS ht.le, hcap.2⟩

end Remark41

end Papers.arxiv_2510_12531
