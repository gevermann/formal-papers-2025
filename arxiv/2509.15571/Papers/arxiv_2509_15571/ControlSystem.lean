module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Sachin Shivakumar,
   "Uniform Sampling from the Reachable Set Using Optimal Transport", arXiv:2509.15571,
   https://arxiv.org/abs/2509.15571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Control-Affine Dynamics, Admissible Controls, and Reachable Set

This module formalizes the dynamical system and topological/measure-theoretic foundations from
Section II and Appendix D of Karthik Elamvazhuthi and Sachin Shivakumar, *Uniform Sampling from
the Reachable Set Using Optimal Transport* (`arXiv:2509.15571`).

## Main declarations

* `State`, `Ctrl`, `L2Ctrl`, `WeakL2Ctrl`, `controlAffineField`: Euclidean state and control
  carriers and the control-affine vector field $f(x, u) = f_0(x) + \sum_{i=1}^m u_i f_i(x)$.
* `HasSmoothLinearGrowth`, `IsCompactInitialSet`, `IsCompactConvexCtrlSet`,
  `HasPosFiniteLebesgueReachable`: standing regularity, compactness, and nondegeneracy assumptions.
* `admissibleControlSet`, `AdmissibleCtrl`: the set $\mathcal{U}$ of a.e. $U$-valued $L^2$ controls
  in the weak $L^2$ topology, with compactness, metrizability, Polishness, and weak lower
  semicontinuity of the squared $L^2$ norm (`lowerSemicontinuous_norm_sq_weakL2`).
* `IsControlAffineSol`, `existsUnique_controlAffineSol`, `traj`, `endpointMap`,
  `admissibleTrajectories`, `reachableSet`: global Carathéodory ODE well-posedness under linear
  growth, trajectory construction, and the reachable set $\mathcal{R}^T_\Omega$.
* `seqContinuous_endpointMap`, `continuousOn_endpointMap_of_isBounded`,
  `continuous_endpointMap_subtype`, `isCompact_reachableSet`, `nonempty_reachableSet`,
  `uniformReachableMeasure`, `uniformReachableMeasureSubtype`: Appendix D continuity of the
  endpoint map, compactness of $\mathcal{R}^T_\Omega$, and the uniform target probability measure
  $m_R$.

## Source correspondence

* Section II (`\eqref{eq:ctrsys}`–`\eqref{eq:reachableset}`): `controlAffineField`,
  `admissibleControlSet`, `admissibleTrajectories`, `reachableSet`, `endpointMap`,
  `HasSmoothLinearGrowth`, `IsCompactInitialSet`, `IsCompactConvexCtrlSet`,
  `HasPosFiniteLebesgueReachable`, `uniformReachableMeasure`.
* Appendix D (`Proof of Continuity of the End-point Map`): `seqContinuous_endpointMap`,
  `continuousOn_endpointMap_of_isBounded`, `continuous_endpointMap_subtype`.

## Formalization Notes

* Appendix D asserts topological continuity of $E : \mathbb{R}^d \times \mathcal{U} \to
  \mathbb{R}^d$ under Assumption 1 alone; this holds sequentially under Assumption 1
  (`seqContinuous_endpointMap`) and topologically on norm-bounded control sets
  (`continuousOn_endpointMap_of_isBounded`, `continuous_endpointMap_subtype`), while on unbounded
  weak $L^2$ spaces sequential continuity does not imply topological continuity.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2509_15571

/-! ### Euclidean Carriers and Control-Affine Dynamics -/

section CarriersAndAssumptions

/-- State space $\mathbb{R}^d$ equipped with the Euclidean inner product and norm. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Control input space $\mathbb{R}^m$ equipped with the Euclidean inner product and norm. -/
abbrev Ctrl (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Hilbert space $L^2([0, T]; \mathbb{R}^m)$ of square-integrable controls on `[0, T]`. -/
noncomputable abbrev L2Ctrl (m : ℕ) (T : ℝ) := Lp (Ctrl m) 2 (volume.restrict (Icc 0 T))

/-- Weak topology on $L^2([0, T]; \mathbb{R}^m)$. -/
noncomputable abbrev WeakL2Ctrl (m : ℕ) (T : ℝ) := WeakSpace ℝ (L2Ctrl m T)

/-- Control-affine vector field $f(x, u) = f_0(x) + \sum_{i=1}^m u_i f_i(x)$. -/
def controlAffineField {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (x : State d) (u : Ctrl m) : State d :=
  f₀ x + ∑ i : Fin m, u i • f i x

@[simp, grind =]
theorem controlAffineField_def {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (x : State d) (u : Ctrl m) :
    controlAffineField f₀ f x u = f₀ x + ∑ i : Fin m, u i • f i x := rfl

/-- Assumption 1 (Smoothness and Linear Growth): each vector field $f_i$ ($0 \le i \le m$) is
$C^1$ on $\mathbb{R}^d$ and satisfies $\|f_i(x)\| \le C(1 + \|x\|)$ for some $C > 0$. -/
structure HasSmoothLinearGrowth {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) : Prop where
  /-- Continuous differentiability of the drift vector field $f_0$. -/
  contDiff_drift : ContDiff ℝ 1 f₀
  /-- Continuous differentiability of each control vector field $f_i$. -/
  contDiff_ctrl : ∀ i : Fin m, ContDiff ℝ 1 (f i)
  /-- Uniform linear growth bound $\|f_i(x)\| \le C(1 + \|x\|)$ with $C > 0$. -/
  linear_growth :
    ∃ C > 0, (∀ x : State d, ‖f₀ x‖ ≤ C * (1 + ‖x‖)) ∧
      (∀ (i : Fin m) (x : State d), ‖f i x‖ ≤ C * (1 + ‖x‖))

/-- Assumption 2(1): the set $\Omega \subseteq \mathbb{R}^d$ of initial states is nonempty and
compact. -/
def IsCompactInitialSet {d : ℕ} (Ω : Set (State d)) : Prop :=
  Ω.Nonempty ∧ IsCompact Ω

@[simp, grind =]
theorem isCompactInitialSet_def {d : ℕ} (Ω : Set (State d)) :
    IsCompactInitialSet Ω = (Ω.Nonempty ∧ IsCompact Ω) := rfl

/-- Assumption 2(2): the control constraint set $U \subseteq \mathbb{R}^m$ is nonempty, compact,
and convex. -/
def IsCompactConvexCtrlSet {m : ℕ} (U : Set (Ctrl m)) : Prop :=
  U.Nonempty ∧ IsCompact U ∧ Convex ℝ U

@[simp, grind =]
theorem isCompactConvexCtrlSet_def {m : ℕ} (U : Set (Ctrl m)) :
    IsCompactConvexCtrlSet U = (U.Nonempty ∧ IsCompact U ∧ Convex ℝ U) := rfl

end CarriersAndAssumptions

/-! ### Admissible Controls and Weak $L^2$ Topology -/

section AdmissibleControls

/-- The set $\mathcal{U}$ of weak-$L^2$ admissible controls taking values in $U$ a.e. on
$[0, T]$. -/
def admissibleControlSet (m : ℕ) (T : ℝ) (U : Set (Ctrl m)) : Set (WeakL2Ctrl m T) :=
  {u | ∀ᵐ t ∂volume.restrict (Icc 0 T),
    ((toWeakSpace ℝ (L2Ctrl m T)).symm u : ℝ → Ctrl m) t ∈ U}

theorem admissibleControlSet_def (m : ℕ) (T : ℝ) (U : Set (Ctrl m)) :
    admissibleControlSet m T U =
      {u | ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ((toWeakSpace ℝ (L2Ctrl m T)).symm u : ℝ → Ctrl m) t ∈ U} := rfl

@[simp, grind =]
theorem mem_admissibleControlSet_iff {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} {u : WeakL2Ctrl m T} :
    u ∈ admissibleControlSet m T U ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        ((toWeakSpace ℝ (L2Ctrl m T)).symm u : ℝ → Ctrl m) t ∈ U := Iff.rfl

/-- Subtype $\mathcal{U}$ of admissible controls equipped with the subspace weak-$L^2$ topology. -/
noncomputable abbrev AdmissibleCtrl (m : ℕ) (T : ℝ) (U : Set (Ctrl m)) : Type :=
  ↥(admissibleControlSet m T U)

namespace AdmissibleCtrl

noncomputable instance instMeasurableSpace {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} :
    MeasurableSpace (AdmissibleCtrl m T U) :=
  borel (AdmissibleCtrl m T U)

instance instBorelSpace {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} :
    BorelSpace (AdmissibleCtrl m T U) :=
  ⟨rfl⟩

@[ext]
theorem ext {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} {u v : AdmissibleCtrl m T U}
    (h : (u : WeakL2Ctrl m T) = (v : WeakL2Ctrl m T)) : u = v :=
  Subtype.ext h

theorem prop_ae {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} (u : AdmissibleCtrl m T U) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ((toWeakSpace ℝ (L2Ctrl m T)).symm u.1 : ℝ → Ctrl m) t ∈ U := u.2

end AdmissibleCtrl

private lemma norm_l2Ctrl_le_of_ae_mem_closedBall {m : ℕ} {T R : ℝ} (hR : 0 ≤ R)
    {u : L2Ctrl m T} (hu : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖u t‖ ≤ R) :
    ‖u‖ ≤ (max T 0) ^ (2 : ℝ)⁻¹ * R := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hle := Lp.norm_le_of_ae_bound hR hu
  have hmeas : (measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ) = max T 0 := by
    change ((measureUnivNNReal (volume.restrict (Icc 0 T)) : ℝ≥0∞).toReal) = max T 0
    rw [coe_measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rcases le_total 0 T with hT | hT
    · rw [max_eq_left hT, ENNReal.toReal_ofReal hT]
    · rw [max_eq_right hT, ENNReal.ofReal_of_nonpos hT, ENNReal.toReal_zero]
  simpa only [ENNReal.toReal_ofNat, hmeas] using hle

private lemma l2Ctrl_ae_bound_of_compact {m : ℕ} {U : Set (Ctrl m)} (hU : IsCompact U) :
    ∃ R, 0 ≤ R ∧ ∀ u ∈ U, ‖u‖ ≤ R := by
  obtain ⟨C, hC⟩ := hU.isBounded.subset_closedBall (0 : Ctrl m)
  refine ⟨max C 0, le_max_right C 0, fun u hu ↦ ?_⟩
  exact (dist_zero_right u ▸ Metric.mem_closedBall.mp (hC hu)).trans (le_max_left C 0)

/-- The preimage of `admissibleControlSet` in $L^2([0, T]; \mathbb{R}^m)$ is norm-closed. -/
theorem isClosed_preimage_admissibleControlSet {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU : IsClosed U) :
    IsClosed ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' admissibleControlSet m T U) := by
  refine isSeqClosed_iff_isClosed.mp fun u v hu huv ↦ ?_
  rw [mem_preimage, mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply]
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hu_ae : ∀ n, ∀ᵐ t ∂volume.restrict (Icc 0 T), u (φ n) t ∈ U := fun n ↦ by
    have hn := hu (φ n)
    rwa [mem_preimage, mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply] at hn
  filter_upwards [hφ, ae_all_iff.mpr hu_ae] with t hvt hut
  exact hU.mem_of_tendsto hvt (Eventually.of_forall hut)

/-- The preimage of `admissibleControlSet` in $L^2([0, T]; \mathbb{R}^m)$ is convex when $U$ is
convex. -/
theorem convex_preimage_admissibleControlSet {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU : Convex ℝ U) :
    Convex ℝ ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' admissibleControlSet m T U) := by
  intro u hu v hv a b ha hb hab
  rw [mem_preimage, mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply] at hu hv ⊢
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v, hu, hv]
    with t hadd hsu hsv htu htv
  rw [hadd, Pi.add_apply, hsu, hsv, Pi.smul_apply, Pi.smul_apply]
  exact hU htu htv ha hb hab

/-- Any norm-bounded, weak-$L^2$-closed subset of `WeakL2Ctrl` is weakly compact and metrizable. -/
theorem isCompact_and_metrizable_of_isClosed_of_isBounded_weakL2 {m : ℕ} {T : ℝ}
    {S : Set (WeakL2Ctrl m T)} (hS_closed : IsClosed S)
    (hS_bdd : Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' S)) :
    IsCompact S ∧ TopologicalSpace.MetrizableSpace S := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS_bdd
  have hsub : S ⊆ toWeakSpace ℝ (L2Ctrl m T) '' Metric.closedBall 0 (max R 0) := by
    intro w hw
    refine ⟨(toWeakSpace ℝ (L2Ctrl m T)).symm w, ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR _ hw).trans (le_max_left R 0)
  have hball_comp : IsCompact (toWeakSpace ℝ (L2Ctrl m T) '' Metric.closedBall 0 (max R 0)) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (by norm_num) (by norm_num))
      0 (max R 0)
  have hS_comp : IsCompact S := hball_comp.of_isClosed_subset hS_closed hsub
  have : SecondCountableTopology (L2Ctrl m T) :=
    @Lp.SecondCountableTopology ℝ (Ctrl m) _ _ (volume.restrict (Icc 0 T)) 2 _ ⟨by norm_num⟩ _ _
  have hS_sep : TopologicalSpace.IsSeparable ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' S) :=
    TopologicalSpace.IsSeparable.of_separableSpace _
  have himg : toWeakSpace ℝ (L2Ctrl m T) '' ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' S) = S :=
    (toWeakSpace ℝ (L2Ctrl m T)).surjective.image_preimage S
  have hmet : TopologicalSpace.MetrizableSpace S := by
    have hmet' := TauCeti.metrizableSpace_toWeakSpace_of_isSeparable_of_isCompact hS_sep
      (by rwa [himg])
    rwa [himg] at hmet'
  exact ⟨hS_comp, hmet⟩

/-- When $U \subseteq \mathbb{R}^m$ is compact and convex, the admissible control set
$\mathcal{U}$ is compact in the weak $L^2$ topology. -/
theorem isCompact_admissibleControlSet {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    IsCompact (admissibleControlSet m T U) := by
  obtain ⟨R, hR_nn, hU_bdd⟩ := l2Ctrl_ae_bound_of_compact hU_comp
  let K : Set (L2Ctrl m T) := (toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' admissibleControlSet m T U
  have hK_closed : IsClosed K := isClosed_preimage_admissibleControlSet hU_comp.isClosed
  have hK_conv : Convex ℝ K := convex_preimage_admissibleControlSet hU_conv
  have hK_bdd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(max T 0) ^ (2 : ℝ)⁻¹ * R, fun u hu ↦ ?_⟩
    rw [mem_preimage, mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply] at hu
    exact norm_l2Ctrl_le_of_ae_mem_closedBall hR_nn (hu.mono fun t ht ↦ hU_bdd _ ht)
  have h_eq : toWeakSpace ℝ (L2Ctrl m T) '' K = admissibleControlSet m T U :=
    (toWeakSpace ℝ (L2Ctrl m T)).surjective.image_preimage _
  rw [← h_eq]
  exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (by norm_num) (by norm_num))
    hK_closed hK_conv hK_bdd

theorem nonempty_admissibleCtrl {m : ℕ} {T : ℝ} {U : Set (Ctrl m)} (hU : U.Nonempty) :
    Nonempty (AdmissibleCtrl m T U) := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hmem : MemLp (fun _ : ℝ ↦ u₀) 2 (volume.restrict (Icc 0 T)) := memLp_const u₀
  refine ⟨⟨toWeakSpace ℝ (L2Ctrl m T) (hmem.toLp _), ?_⟩⟩
  rw [mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply]
  filter_upwards [hmem.coeFn_toLp] with t ht
  rwa [ht]

theorem compactSpace_admissibleCtrl {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    CompactSpace (AdmissibleCtrl m T U) :=
  isCompact_iff_compactSpace.mp (isCompact_admissibleControlSet hU_comp hU_conv)

theorem metrizableSpace_admissibleCtrl {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    TopologicalSpace.MetrizableSpace (AdmissibleCtrl m T U) := by
  obtain ⟨R, hR_nn, hU_bdd⟩ := l2Ctrl_ae_bound_of_compact hU_comp
  have hK_closed : IsClosed (admissibleControlSet m T U) :=
    (isCompact_admissibleControlSet hU_comp hU_conv).isClosed
  have hK_bdd :
      Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' admissibleControlSet m T U) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(max T 0) ^ (2 : ℝ)⁻¹ * R, fun u hu ↦ ?_⟩
    rw [mem_preimage, mem_admissibleControlSet_iff, LinearEquiv.symm_apply_apply] at hu
    exact norm_l2Ctrl_le_of_ae_mem_closedBall hR_nn (hu.mono fun t ht ↦ hU_bdd _ ht)
  exact (isCompact_and_metrizable_of_isClosed_of_isBounded_weakL2 hK_closed hK_bdd).2

theorem polishSpace_admissibleCtrl {m : ℕ} {T : ℝ} {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    PolishSpace (AdmissibleCtrl m T U) := by
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  have : TopologicalSpace.MetrizableSpace (AdmissibleCtrl m T U) :=
    metrizableSpace_admissibleCtrl hU_comp hU_conv
  let _ : MetricSpace (AdmissibleCtrl m T U) := TopologicalSpace.metrizableSpaceMetric _
  have : CompleteSpace (AdmissibleCtrl m T U) := completeSpace_iff_isComplete_univ.mpr
    isCompact_univ.isComplete
  have : SecondCountableTopology (AdmissibleCtrl m T U) := inferInstance
  exact PolishSpace.mk

/-- Weak lower semicontinuity of the squared $L^2$ control energy on `WeakL2Ctrl m T`. -/
theorem lowerSemicontinuous_norm_sq_weakL2 {m : ℕ} {T : ℝ} :
    LowerSemicontinuous (fun u : WeakL2Ctrl m T ↦ ‖(toWeakSpace ℝ (L2Ctrl m T)).symm u‖ ^ 2) := by
  have hconv : ConvexOn ℝ univ (fun v : L2Ctrl m T ↦ ‖v‖ ^ 2) :=
    (convexOn_univ_norm (E := L2Ctrl m T)).pow (fun _ _ ↦ norm_nonneg _) 2
  exact hconv.quasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm
    ((continuous_norm (E := L2Ctrl m T)).pow 2).lowerSemicontinuous

/-- The squared $L^2$ norm of `u : L2Ctrl m T` equals $\int_0^T \|u(t)\|^2\,dt$ for $0 \le T$. -/
theorem norm_sq_eq_intervalIntegral_l2Ctrl {m : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : L2Ctrl m T) :
    ‖u‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq u, intervalIntegral.integral_of_le hT,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

end AdmissibleControls

/-! ### Global Carathéodory ODE Well-Posedness -/

section WellPosedness

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^d$ solves the control-affine Carathéodory ODE on
$[0, T]$ from initial condition $x_0$ under control $u$ if $x$ is continuous on $[0, T]$ and
satisfies $x(t) = x_0 + \int_0^t (f_0(x(s)) + \sum_i u_i(s) f_i(x(s)))\,ds$ on $[0, T]$. -/
def IsControlAffineSol {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (x₀ : State d) (u : ℝ → Ctrl m) (x : ℝ → State d) : Prop :=
  ContinuousOn x (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x s) (u s)

@[simp, grind =]
theorem isControlAffineSol_def {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (x₀ : State d) (u : ℝ → Ctrl m) (x : ℝ → State d) :
    IsControlAffineSol f₀ f T x₀ u x ↔
      ContinuousOn x (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x s) (u s) :=
  Iff.rfl

private lemma integrableOn_controlAffine_of_l2_of_continuousOn {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ}
    (hf : HasSmoothLinearGrowth f₀ f) (u : L2Ctrl m T) {x : ℝ → State d}
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun s ↦ controlAffineField f₀ f (x s) (u s)) (Icc 0 T) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  obtain ⟨C, _, hC₀, hCf⟩ := hf.linear_growth
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  set R : ℝ := max M 0
  have hF₀_cont : Continuous f₀ := hf.contDiff_drift.continuous
  have hF_cont : ∀ i, Continuous (f i) := fun i ↦ (hf.contDiff_ctrl i).continuous
  have hmeas : AEStronglyMeasurable (fun s ↦ controlAffineField f₀ f (x s) (u s))
      (volume.restrict (Icc 0 T)) := by
    have hm₀ : AEStronglyMeasurable (fun s ↦ f₀ (x s)) (volume.restrict (Icc 0 T)) :=
      (hF₀_cont.comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc
    have hm_sum : AEStronglyMeasurable (fun s ↦ ∑ i : Fin m, u s i • f i (x s))
        (volume.restrict (Icc 0 T)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      have hcoord : AEStronglyMeasurable (fun s ↦ u s i) (volume.restrict (Icc 0 T)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)
      exact hcoord.smul
        (((hF_cont i).comp_continuousOn hx).aestronglyMeasurable measurableSet_Icc)
    exact hm₀.add hm_sum
  have hdom : IntegrableOn (fun s ↦ C * (1 + R) + (m : ℝ) * (C * (1 + R)) * ‖u s‖)
      (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hu_int.const_mul _)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hxR : ‖x s‖ ≤ R := (hM s hs).trans (le_max_left M 0)
  have hf₀_le : ‖f₀ (x s)‖ ≤ C * (1 + R) := (hC₀ (x s)).trans (by gcongr)
  have hsum_le : ‖∑ i : Fin m, u s i • f i (x s)‖ ≤ (m : ℝ) * (C * (1 + R)) * ‖u s‖ := by
    calc ‖∑ i : Fin m, u s i • f i (x s)‖
      _ ≤ ∑ i : Fin m, ‖u s i • f i (x s)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (C * (1 + R) * ‖u s‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul ((hCf i (x s)).trans (by gcongr))
            (PiLp.norm_apply_le (u s) i) (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * (C * (1 + R)) * ‖u s‖ := by simp [mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hf₀_le hsum_le)

/-- A priori Grönwall radius for a control-affine solution on `[0, T]` with initial state `x₀`
and control `u ∈ L2Ctrl m T` (depending only on `‖x₀‖`, `‖u‖`, `T`, `C`, `m`). -/
noncomputable def gronwallRadius (m : ℕ) (T C x0Norm uNorm : ℝ) : ℝ :=
  (x0Norm + C * T + (m : ℝ) * C * Real.sqrt (max T 0) * uNorm) *
    Real.exp (C * T + (m : ℝ) * C * Real.sqrt (max T 0) * uNorm)

private lemma intervalIntegral_norm_l2Ctrl_le {m : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : L2Ctrl m T) :
    ∫ s in (0 : ℝ)..T, ‖u s‖ ≤ Real.sqrt (max T 0) * ‖u‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hle := Lp.integral_norm_le_mul_norm u
  have hpow : (volume.restrict (Icc 0 T) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (max T 0) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT, max_eq_left hT, Real.sqrt_eq_rpow]
    norm_num
  simpa only [hpow] using hle

private lemma norm_le_gronwallRadius_of_growth {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hC₀ : ∀ x : State d, ‖f₀ x‖ ≤ C * (1 + ‖x‖))
    (hCf : ∀ (i : Fin m) (x : State d), ‖f i x‖ ≤ C * (1 + ‖x‖))
    {x₀ : State d} {u : L2Ctrl m T} {x : ℝ → State d}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x s) (u s)) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ gronwallRadius m T C ‖x₀‖ ‖u‖ := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hu_L1_le := intervalIntegral_norm_l2Ctrl_le hT u
  let k : ℝ → ℝ := fun s ↦ C * (1 + (m : ℝ) * ‖u s‖)
  have hk_int : IntegrableOn k (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hu_int.const_mul (m : ℝ))).const_mul C
  have hk_nn : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ k s :=
    Eventually.of_forall fun s ↦ by positivity
  have hint_k_le : ∀ t ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..t, k s ≤ C * T + (m : ℝ) * C * Real.sqrt (max T 0) * ‖u‖ := by
    intro t ht
    have hk_ii_T : IntervalIntegrable k volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hk_int
    have hmono : ∫ s in (0 : ℝ)..t, k s ≤ ∫ s in (0 : ℝ)..T, k s :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s ↦ by positivity) hk_ii_T
    have hT_eq : ∫ s in (0 : ℝ)..T, k s = C * T + (m : ℝ) * C * ∫ s in (0 : ℝ)..T, ‖u s‖ := by
      have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T := intervalIntegrable_const
      have h2 : IntervalIntegrable (fun s ↦ (m : ℝ) * ‖u s‖) volume 0 T :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu_int).const_mul _
      simp only [k, intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      ring
    refine hmono.trans (hT_eq ▸ ?_)
    have hmc : 0 ≤ (m : ℝ) * C := by positivity
    nlinarith [hu_L1_le]
  let A : ℝ := ‖x₀‖ + C * T + (m : ℝ) * C * Real.sqrt (max T 0) * ‖u‖
  have hgr_le : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ A + ∫ s in (0 : ℝ)..t, k s * ‖x s‖ := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have h_k_ii : IntervalIntegrable k volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk_int.mono_set hsub)
    have h_kx_ii : IntervalIntegrable (fun s ↦ k s * ‖x s‖) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      refine ((hk_int.mono_set hsub).mul_const (max M 0)).mono'
        (((hk_int.mono_set hsub).aestronglyMeasurable).mul
          ((hx_cont.mono hsub).norm.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, Real.norm_of_nonneg (by positivity), norm_norm]
      exact mul_le_mul_of_nonneg_left ((hM s (hsub hs)).trans (le_max_left M 0)) (by positivity)
    have hpt : ∀ᵐ s, s ∈ Ioc 0 t →
        ‖controlAffineField f₀ f (x s) (u s)‖ ≤ k s + k s * ‖x s‖ := by
      refine Eventually.of_forall fun s _ ↦ ?_
      have hf₀_b : ‖f₀ (x s)‖ ≤ C * (1 + ‖x s‖) := hC₀ (x s)
      have hsum_b : ‖∑ i : Fin m, u s i • f i (x s)‖ ≤
          (m : ℝ) * C * ‖u s‖ * (1 + ‖x s‖) := by
        calc ‖∑ i : Fin m, u s i • f i (x s)‖
          _ ≤ ∑ i : Fin m, ‖u s i • f i (x s)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin m, (C * ‖u s‖ * (1 + ‖x s‖)) := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              calc |u s i| * ‖f i (x s)‖
                _ ≤ ‖u s‖ * (C * (1 + ‖x s‖)) :=
                    mul_le_mul (PiLp.norm_apply_le (u s) i) (hCf i (x s))
                      (norm_nonneg _) (norm_nonneg _)
                _ = C * ‖u s‖ * (1 + ‖x s‖) := by ring
          _ = (m : ℝ) * C * ‖u s‖ * (1 + ‖x s‖) := by simp [mul_assoc]
      calc ‖controlAffineField f₀ f (x s) (u s)‖
        _ ≤ ‖f₀ (x s)‖ + ‖∑ i : Fin m, u s i • f i (x s)‖ := norm_add_le _ _
        _ ≤ C * (1 + ‖x s‖) + (m : ℝ) * C * ‖u s‖ * (1 + ‖x s‖) := add_le_add hf₀_b hsum_b
        _ = k s + k s * ‖x s‖ := by dsimp only [k]; ring
    calc ‖x t‖
      _ = ‖x₀ + ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x s) (u s)‖ := by rw [hx_eq t ht]
      _ ≤ ‖x₀‖ + ‖∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x s) (u s)‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ∫ s in (0 : ℝ)..t, (k s + k s * ‖x s‖) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt (h_k_ii.add h_kx_ii)
      _ = ‖x₀‖ + (∫ s in (0 : ℝ)..t, k s) + ∫ s in (0 : ℝ)..t, k s * ‖x s‖ := by
          rw [intervalIntegral.integral_add h_k_ii h_kx_ii]; ring
      _ ≤ A + ∫ s in (0 : ℝ)..t, k s * ‖x s‖ := by linarith [hint_k_le t ht]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hx_cont.norm hk_int hk_nn hgr_le
  intro t ht
  calc ‖x t‖
    _ ≤ A * Real.exp (∫ s in (0 : ℝ)..t, k s) := hres t ht
    _ ≤ gronwallRadius m T C ‖x₀‖ ‖u‖ := by
        dsimp only [gronwallRadius, A]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_k_le t ht)) (by positivity)

/-- A priori Grönwall uniform norm bound for any `IsControlAffineSol` with `u ∈ L2Ctrl m T`. -/
theorem norm_le_gronwallRadius_of_isControlAffineSol {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T)
    {C : ℝ} (hC_pos : 0 < C)
    (hC₀ : ∀ x : State d, ‖f₀ x‖ ≤ C * (1 + ‖x‖))
    (hCf : ∀ (i : Fin m) (x : State d), ‖f i x‖ ≤ C * (1 + ‖x‖))
    {x₀ : State d} {u : L2Ctrl m T} {x : ℝ → State d}
    (hx : IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) x) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ gronwallRadius m T C ‖x₀‖ ‖u‖ :=
  norm_le_gronwallRadius_of_growth hT hC_pos.le hC₀ hCf hx.1 hx.2

private lemma lipschitzWith_comp_radialRetraction_of_contDiff {d : ℕ} {g : State d → State d}
    (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzWith L (g ∘ TauCeti.radialRetraction R) := by
  have hcontOn : ContDiffOn ℝ 1 g (Metric.closedBall (0 : State d) R) := hg.contDiffOn
  obtain ⟨K, hK⟩ := hcontOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)
  exact ⟨K * 2, hK.comp_radialRetraction hR⟩

/-- Global existence and uniqueness of Carathéodory solutions for the control-affine system
under Assumption 1 for all `(x₀ : State d)` and `(u : L2Ctrl m T)` (`0 ≤ T`). -/
theorem existsUnique_controlAffineSol {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    ∃! x : ℝ → State d, IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) x ∧
      (∀ t ∉ Icc 0 T, x t = IccExtend hT (fun s : Icc 0 T ↦ x s.1) t) := by
  obtain ⟨C, hC_pos, hC₀, hCf⟩ := hf.linear_growth
  set R : ℝ := gronwallRadius m T C ‖x₀‖ ‖u‖
  have hR_nn : 0 ≤ R := by dsimp only [R, gronwallRadius]; positivity
  set R₁ : ℝ := R + 1
  have hR₁_nn : 0 ≤ R₁ := by positivity
  let π : State d → State d := TauCeti.radialRetraction R₁
  let f₀_cut : State d → State d := f₀ ∘ π
  let f_cut : Fin m → State d → State d := fun i ↦ f i ∘ π
  obtain ⟨L₀, hL₀⟩ := lipschitzWith_comp_radialRetraction_of_contDiff hf.contDiff_drift hR₁_nn
  choose Lf hLf using fun i : Fin m ↦
    lipschitzWith_comp_radialRetraction_of_contDiff (hf.contDiff_ctrl i) hR₁_nn
  let F_cut : ℝ → State d → State d := fun t z ↦ controlAffineField f₀_cut f_cut z (u t)
  let k : ℝ → ℝ := fun t ↦ (L₀ : ℝ) + ∑ i : Fin m, |u t i| * (Lf i : ℝ)
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc 0 T) := ((Lp.memLp u).integrable one_le_two).norm
  have hF_lip : ODE.IsCaratheodoryLipschitzOn F_cut 0 T k := by
    refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
    · refine (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (integrable_finsetSum _ fun i _ ↦ ?_)
      refine (hu_int.mul_const (Lf i : ℝ)).mono'
        (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)).norm.mul_const _) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _),
        abs_of_nonneg (Lf i).coe_nonneg]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u t) i) (Lf i).coe_nonneg
    · exact Eventually.of_forall fun t ↦ add_nonneg L₀.coe_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Lf i).coe_nonneg)
    · intro z
      refine aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
      have hcoord : AEStronglyMeasurable (fun t ↦ u t i) (volume.restrict (Icc 0 T)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u)
      exact hcoord.smul aestronglyMeasurable_const
    · have h0_int : IntegrableOn (fun _ : ℝ ↦ ‖f₀_cut 0‖) (Icc 0 T) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hsum_int : IntegrableOn (fun t ↦ ∑ i : Fin m, ‖u t‖ * ‖f_cut i 0‖) (Icc 0 T) :=
        integrable_finsetSum Finset.univ fun i _ ↦ hu_int.mul_const ‖f_cut i 0‖
      refine (h0_int.add hsum_int).mono' ?_ ?_
      · refine aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_)
        have hcoord : AEStronglyMeasurable (fun t ↦ u t i) (volume.restrict (Icc 0 T)) :=
          (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable u)
        exact hcoord.smul aestronglyMeasurable_const
      · filter_upwards with t
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u t) i) (norm_nonneg _)
    · refine Eventually.of_forall fun t z y ↦ ?_
      dsimp only [F_cut, controlAffineField]
      have h0 : ‖f₀_cut z - f₀_cut y‖ ≤ (L₀ : ℝ) * ‖z - y‖ := by
        simpa only [dist_eq_norm] using hL₀.dist_le_mul z y
      have hsum : ‖∑ i : Fin m, u t i • f_cut i z - ∑ i : Fin m, u t i • f_cut i y‖ ≤
          (∑ i : Fin m, |u t i| * (Lf i : ℝ)) * ‖z - y‖ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using (hLf i).dist_le_mul z y) (abs_nonneg _)
      calc ‖(f₀_cut z + ∑ i : Fin m, u t i • f_cut i z) -
            (f₀_cut y + ∑ i : Fin m, u t i • f_cut i y)‖
        _ = ‖(f₀_cut z - f₀_cut y) +
              (∑ i : Fin m, u t i • f_cut i z - ∑ i : Fin m, u t i • f_cut i y)‖ := by abel_nf
        _ ≤ ‖f₀_cut z - f₀_cut y‖ +
              ‖∑ i : Fin m, u t i • f_cut i z - ∑ i : Fin m, u t i • f_cut i y‖ :=
            norm_add_le _ _
        _ ≤ (L₀ : ℝ) * ‖z - y‖ + (∑ i : Fin m, |u t i| * (Lf i : ℝ)) * ‖z - y‖ :=
            add_le_add h0 hsum
        _ = k t * ‖z - y‖ := by dsimp only [k]; ring
  let x : ℝ → State d := IccExtend hT (fun s : Icc 0 T ↦ hF_lip.forwardSol x₀ s.1)
  have hx_eqOn_fwd : EqOn x (hF_lip.forwardSol x₀) (Icc 0 T) := fun s hs ↦
    IccExtend_of_mem hT (fun r : Icc 0 T ↦ hF_lip.forwardSol x₀ r.1) hs
  have hpi_norm_le : ∀ z : State d, ‖π z‖ ≤ ‖z‖ := fun z ↦ by
    simpa only [π, TauCeti.norm_radialRetraction hR₁_nn] using min_le_left ‖z‖ R₁
  have hC₀_cut : ∀ z : State d, ‖f₀_cut z‖ ≤ C * (1 + ‖z‖) := fun z ↦
    (hC₀ (π z)).trans (by gcongr; exact hpi_norm_le z)
  have hCf_cut : ∀ (i : Fin m) (z : State d), ‖f_cut i z‖ ≤ C * (1 + ‖z‖) := fun i z ↦
    (hCf i (π z)).trans (by gcongr; exact hpi_norm_le z)
  have hx_bound : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ by
    rw [hx_eqOn_fwd ht]
    exact norm_le_gronwallRadius_of_growth hT hC_pos.le hC₀_cut hCf_cut
      (hF_lip.continuousOn_forwardSol x₀)
      (fun r hr ↦ hF_lip.forwardSol_eq_add_intervalIntegral x₀ r hr) t ht
  have hx_sol : IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) x := by
    refine ⟨(hF_lip.continuousOn_forwardSol x₀).congr hx_eqOn_fwd, fun t ht ↦ ?_⟩
    have hx_cut := hF_lip.forwardSol_eq_add_intervalIntegral x₀ t ht
    rw [hx_eqOn_fwd ht, hx_cut]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)
    have hpi_eq : π (x s) = x s :=
      TauCeti.radialRetraction_of_norm_le ((hx_bound s hs_Icc).trans (by linarith))
    have hxs : hF_lip.forwardSol x₀ s = x s := (hx_eqOn_fwd hs_Icc).symm
    change F_cut s (hF_lip.forwardSol x₀ s) = controlAffineField f₀ f (x s) (u s)
    rw [hxs]
    simp only [F_cut, f₀_cut, f_cut, controlAffineField, Function.comp_apply, hpi_eq]
  have hx_ext : ∀ t ∉ Icc 0 T, x t = IccExtend hT (fun s : Icc 0 T ↦ x s.1) t := by
    intro t _
    dsimp only [x]
    congr 1
    funext s
    exact (hx_eqOn_fwd s.2).symm
  refine ⟨x, ⟨hx_sol, hx_ext⟩, fun y ⟨hy_sol, hy_ext⟩ ↦ ?_⟩
  have hy_bound : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R :=
    norm_le_gronwallRadius_of_isControlAffineSol hT hC_pos hC₀ hCf hy_sol
  have hy_eqOn : EqOn y x (Icc 0 T) := by
    intro t ht
    rw [hx_eqOn_fwd ht]
    refine hF_lip.eqOn_forwardSol_of_eq_add_intervalIntegral hy_sol.1 (fun r hr ↦ ?_) ht
    rw [hy_sol.2 r hr]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := Icc_subset_Icc_right hr.2 (uIcc_of_le hr.1 ▸ hs)
    have hpi_eq : π (y s) = y s :=
      TauCeti.radialRetraction_of_norm_le ((hy_bound s hs_Icc).trans (by linarith))
    simp only [F_cut, f₀_cut, f_cut, controlAffineField, Function.comp_apply, hpi_eq]
  funext t
  by_cases ht : t ∈ Icc 0 T
  · exact hy_eqOn ht
  · rw [hy_ext t ht, hx_ext t ht]
    congr 1
    funext s
    exact hy_eqOn s.2

/-- Unique global trajectory on `[0, T]` solving the control-affine ODE from initial condition `x₀`
with control `u ∈ L2Ctrl m T`. -/
noncomputable def traj {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (x₀ : State d) (u : L2Ctrl m T) : ℝ → State d :=
  @dite _ (0 ≤ T ∧ HasSmoothLinearGrowth f₀ f) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_controlAffineSol h.1 h.2 x₀ u).choose)
    (fun _ ↦ fun _ ↦ x₀)

section TrajAPI

variable {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ}

private lemma traj_eq_choose (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    traj f₀ f T x₀ u = (existsUnique_controlAffineSol hT hf x₀ u).choose := by
  dsimp only [traj]
  exact dite_eq_left ⟨hT, hf⟩

theorem traj_spec (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) (traj f₀ f T x₀ u) := by
  rw [traj_eq_choose hT hf x₀ u]
  exact (existsUnique_controlAffineSol hT hf x₀ u).choose_spec.1.1

theorem traj_continuousOn (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) : ContinuousOn (traj f₀ f T x₀ u) (Icc 0 T) :=
  (traj_spec hT hf x₀ u).1

theorem traj_eq_integral (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    ∀ t ∈ Icc 0 T, traj f₀ f T x₀ u t =
      x₀ + ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (traj f₀ f T x₀ u s) (u s) :=
  (traj_spec hT hf x₀ u).2

@[simp, grind =]
theorem traj_initial (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) : traj f₀ f T x₀ u 0 = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using
    traj_eq_integral hT hf x₀ u 0 (left_mem_Icc.mpr hT)

theorem traj_absolutelyContinuous (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    AbsolutelyContinuousOnInterval (traj f₀ f T x₀ u) 0 T :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_controlAffine_of_l2_of_continuousOn hf u
      (traj_continuousOn hT hf x₀ u))).mpr
    (fun t ht ↦ by rw [traj_initial hT hf x₀ u]; exact traj_eq_integral hT hf x₀ u t ht) |>.1

theorem traj_ae_hasDerivAt (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (traj f₀ f T x₀ u) (controlAffineField f₀ f (traj f₀ f T x₀ u t) (u t)) t :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    (integrableOn_controlAffine_of_l2_of_continuousOn hf u
      (traj_continuousOn hT hf x₀ u))).mpr
    (fun t ht ↦ by rw [traj_initial hT hf x₀ u]; exact traj_eq_integral hT hf x₀ u t ht) |>.2

theorem eqOn_traj_of_isControlAffineSol (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) {x : ℝ → State d}
    (hx : IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) x) :
    EqOn x (traj f₀ f T x₀ u) (Icc 0 T) := by
  let x_ext : ℝ → State d := IccExtend hT (fun s : Icc 0 T ↦ x s.1)
  have hx_ext_on : EqOn x_ext x (Icc 0 T) := fun t ht ↦ IccExtend_of_mem hT _ ht
  have hx_ext_sol : IsControlAffineSol f₀ f T x₀ (fun t ↦ u t) x_ext := by
    refine ⟨hx.1.congr hx_ext_on, fun t ht ↦ ?_⟩
    rw [hx_ext_on ht, hx.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)
    rw [hx_ext_on hs_Icc]
  have hx_ext_out : ∀ t ∉ Icc 0 T, x_ext t = IccExtend hT (fun s : Icc 0 T ↦ x_ext s.1) t := by
    intro t _
    dsimp only [x_ext]
    congr 1
    funext s
    exact (hx_ext_on s.2).symm
  have h_uniq := (existsUnique_controlAffineSol hT hf x₀ u).choose_spec.2 x_ext
    ⟨hx_ext_sol, hx_ext_out⟩
  rw [traj_eq_choose hT hf x₀ u]
  intro t ht
  rw [← hx_ext_on ht, h_uniq]

theorem norm_traj_le_gronwallRadius (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    (x₀ : State d) (u : L2Ctrl m T) {C : ℝ} (hC_pos : 0 < C)
    (hC₀ : ∀ x : State d, ‖f₀ x‖ ≤ C * (1 + ‖x‖))
    (hCf : ∀ (i : Fin m) (x : State d), ‖f i x‖ ≤ C * (1 + ‖x‖)) :
    ∀ t ∈ Icc 0 T, ‖traj f₀ f T x₀ u t‖ ≤ gronwallRadius m T C ‖x₀‖ ‖u‖ :=
  norm_le_gronwallRadius_of_isControlAffineSol hT hC_pos hC₀ hCf (traj_spec hT hf x₀ u)

end TrajAPI

/-- The endpoint map $E : \mathbb{R}^d \times L^2_{\mathrm{weak}}([0, T]; \mathbb{R}^m) \to
\mathbb{R}^d$ sending $(x_0, u)$ to $x(T)$. -/
noncomputable def endpointMap {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (p : State d × WeakL2Ctrl m T) : State d :=
  traj f₀ f T p.1 ((toWeakSpace ℝ (L2Ctrl m T)).symm p.2) T

@[simp, grind =]
theorem endpointMap_apply {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (x₀ : State d) (u : WeakL2Ctrl m T) :
    endpointMap f₀ f T (x₀, u) = traj f₀ f T x₀ ((toWeakSpace ℝ (L2Ctrl m T)).symm u) T := rfl

/-- Set $\Gamma$ of admissible trajectories in $C([0, T]; \mathbb{R}^d)$ corresponding to
controls $u \in \mathcal{U}$. -/
def admissibleTrajectories {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (hT : 0 ≤ T) (U : Set (Ctrl m)) : Set (C(Icc (0 : ℝ) T, State d)) :=
  {γ | ∃ u ∈ admissibleControlSet m T U,
    IsControlAffineSol f₀ f T (γ ⟨0, left_mem_Icc.mpr hT⟩)
      (fun t ↦ ((toWeakSpace ℝ (L2Ctrl m T)).symm u : ℝ → Ctrl m) t)
      (IccExtend hT γ)}

/-- The reachable set $\mathcal{R}^T_\Omega$ at time $T$ from initial set $\Omega$ under controls
in $U$, matching `\eqref{eq:reachableset}`: terminal states $\gamma(T)$ of admissible trajectories
starting in $\Omega$. -/
def reachableSet {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) : Set (State d) :=
  {xT | ∃ x₀ ∈ Ω, ∃ u ∈ admissibleControlSet m T U, endpointMap f₀ f T (x₀, u) = xT}

theorem reachableSet_def {d m : ℕ} (f₀ : State d → State d) (f : Fin m → State d → State d)
    (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) :
    reachableSet f₀ f T Ω U =
      {xT | ∃ x₀ ∈ Ω, ∃ u ∈ admissibleControlSet m T U, endpointMap f₀ f T (x₀, u) = xT} := rfl

@[simp, grind =]
theorem mem_reachableSet_iff {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)} {xT : State d} :
    xT ∈ reachableSet f₀ f T Ω U ↔
      ∃ x₀ ∈ Ω, ∃ u ∈ admissibleControlSet m T U, endpointMap f₀ f T (x₀, u) = xT := Iff.rfl

theorem mem_reachableSet_iff_exists_admissibleTrajectory {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)} {U : Set (Ctrl m)} {xT : State d} :
    xT ∈ reachableSet f₀ f T Ω U ↔
      ∃ γ ∈ admissibleTrajectories f₀ f T hT U,
        γ ⟨0, left_mem_Icc.mpr hT⟩ ∈ Ω ∧ γ ⟨T, right_mem_Icc.mpr hT⟩ = xT := by
  constructor
  · rintro ⟨x₀, hx₀, u, hu, rfl⟩
    let v := (toWeakSpace ℝ (L2Ctrl m T)).symm u
    let γ : C(Icc (0 : ℝ) T, State d) :=
      ⟨fun t ↦ traj f₀ f T x₀ v t.1,
        (traj_continuousOn hT hf x₀ v).comp_continuous continuous_subtype_val Subtype.prop⟩
    refine ⟨γ, ⟨u, hu, ?_⟩, ?_, rfl⟩
    · have h0 : γ ⟨0, left_mem_Icc.mpr hT⟩ = x₀ := traj_initial hT hf x₀ v
      rw [h0]
      have hext : EqOn (IccExtend hT γ) (traj f₀ f T x₀ v) (Icc 0 T) := fun t ht ↦ by
        simp [IccExtend_of_mem hT _ ht, γ]
      refine ⟨(traj_continuousOn hT hf x₀ v).congr hext, fun t ht ↦ ?_⟩
      rw [hext ht, traj_eq_integral hT hf x₀ v t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs)
      rw [hext hs_Icc]
    · change traj f₀ f T x₀ v 0 ∈ Ω
      rwa [traj_initial hT hf x₀ v]
  · rintro ⟨γ, ⟨u, hu, hsol⟩, hx₀, hxT⟩
    refine ⟨γ ⟨0, left_mem_Icc.mpr hT⟩, hx₀, u, hu, ?_⟩
    have heq := eqOn_traj_of_isControlAffineSol hT hf (γ ⟨0, left_mem_Icc.mpr hT⟩)
      ((toWeakSpace ℝ (L2Ctrl m T)).symm u) hsol (right_mem_Icc.mpr hT)
    change traj f₀ f T (γ ⟨0, left_mem_Icc.mpr hT⟩) ((toWeakSpace ℝ (L2Ctrl m T)).symm u) T = xT
    rw [← heq, IccExtend_of_mem hT _ (right_mem_Icc.mpr hT)]
    exact hxT

end WellPosedness

/-! ### Appendix D: Sequential and Topological Continuity of the Endpoint Map -/

section EndpointContinuity

private lemma equicontinuous_of_l2Ctrl_bound {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T R B : ℝ} (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) :
    ∃ C_eq ≥ 0, ∀ (x₀ : State d) (u : L2Ctrl m T),
      (∀ t ∈ Icc 0 T, ‖traj f₀ f T x₀ u t‖ ≤ R) → ‖u‖ ≤ B →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖traj f₀ f T x₀ u t - traj f₀ f T x₀ u s‖ ≤
          C_eq * (|t - s| + Real.sqrt |t - s|) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hF₀ : Continuous f₀ := hf.contDiff_drift.continuous
  have hF : ∀ i : Fin m, Continuous (f i) := fun i ↦ (hf.contDiff_ctrl i).continuous
  have hball : IsCompact (Metric.closedBall (0 : State d) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  obtain ⟨M₀, hM₀⟩ := hball.exists_bound_of_continuousOn hF₀.continuousOn
  choose Mf hMf using fun i : Fin m ↦ hball.exists_bound_of_continuousOn (hF i).continuousOn
  let M : ℝ := max (max M₀ 0) (∑ i : Fin m, max (Mf i) 0)
  have hM_nn : 0 ≤ M := le_trans (le_max_right M₀ 0) (le_max_left _ _)
  have hM₀_le : ∀ z : State d, ‖z‖ ≤ R → ‖f₀ z‖ ≤ M := fun z hz ↦
    (hM₀ z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.trans (le_max_left R 0))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hMf_sum_le : ∀ (z : State d) (v : Ctrl m), ‖z‖ ≤ R →
      ‖∑ i : Fin m, v i • f i z‖ ≤ M * ‖v‖ := fun z v hz ↦ by
    calc ‖∑ i : Fin m, v i • f i z‖
      _ ≤ ∑ i : Fin m, ‖v i • f i z‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, (max (Mf i) 0 * ‖v‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul ((hMf i z (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hz.trans (le_max_left R 0))).trans
            (le_max_left _ _)) (PiLp.norm_apply_le v i) (abs_nonneg _) (le_max_right _ _)
      _ = (∑ i : Fin m, max (Mf i) 0) * ‖v‖ := by rw [← Finset.sum_mul]
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨max M (M * B), by positivity, fun x₀ u hx_bdd hu_bdd s hs t ht ↦ ?_⟩
  have hstep : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      ‖traj f₀ f T x₀ u b - traj f₀ f T x₀ u a‖ ≤ M * (b - a) + M * B * Real.sqrt (b - a) := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
    have hf_int := integrableOn_controlAffine_of_l2_of_continuousOn hf u
      (traj_continuousOn hT hf x₀ u)
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right ha.2))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf_int.mono_set hsub)
    have hdiff : traj f₀ f T x₀ u b - traj f₀ f T x₀ u a =
        ∫ τ in a..b, controlAffineField f₀ f (traj f₀ f T x₀ u τ) (u τ) := by
      rw [traj_eq_integral hT hf x₀ u b hb, traj_eq_integral hT hf x₀ u a ha,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        add_sub_cancel_left]
    have hu_int : IntegrableOn (fun τ ↦ ‖u τ‖) (Icc a b) :=
      ((Lp.memLp u).integrable one_le_two).norm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hdom_ii : IntervalIntegrable (fun τ ↦ M + M * ‖u τ‖) volume a b :=
      intervalIntegrable_const.add
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu_int).const_mul M)
    have hpt : ∀ᵐ τ, τ ∈ Ioc a b →
        ‖controlAffineField f₀ f (traj f₀ f T x₀ u τ) (u τ)‖ ≤ M + M * ‖u τ‖ := by
      refine Eventually.of_forall fun τ hτ ↦ ?_
      have hτ_Icc : τ ∈ Icc 0 T := ⟨ha.1.trans hτ.1.le, hτ.2.trans hb.2⟩
      exact (norm_add_le _ _).trans
        (add_le_add (hM₀_le _ (hx_bdd τ hτ_Icc)) (hMf_sum_le _ _ (hx_bdd τ hτ_Icc)))
    have hcs : ∫ τ in a..b, ‖u τ‖ ≤ Real.sqrt (b - a) * ‖u‖ := by
      rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hsub_u : MemLp (fun τ ↦ ‖u τ‖) 2 (volume.restrict (Icc a b)) :=
        ((Lp.memLp u).norm).mono_measure (Measure.restrict_mono hsub le_rfl)
      have hle := hsub_u.integral_norm_le_mul_eLpNorm (p := 2) (by norm_num)
      have hpow : ((volume.restrict (Icc a b)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
          Real.sqrt (b - a) := by
        rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofNat,
          show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
        norm_num
      have heLp : (eLpNorm (fun τ ↦ ‖u τ‖) 2 (volume.restrict (Icc a b))).toReal ≤ ‖u‖ := by
        rw [Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable u |>.mono_measure
          (Measure.restrict_mono hsub le_rfl))]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
      calc ∫ τ in Icc a b, ‖u τ‖
        _ = ∫ τ in Icc a b, ‖‖u τ‖‖ := by simp_rw [Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ ((volume.restrict (Icc a b)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal *
              (eLpNorm (fun τ ↦ ‖u τ‖) 2 (volume.restrict (Icc a b))).toReal := hle
        _ ≤ Real.sqrt (b - a) * ‖u‖ :=
            mul_le_mul (le_of_eq hpow) heLp ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    calc ‖traj f₀ f T x₀ u b - traj f₀ f T x₀ u a‖
      _ ≤ ∫ τ in a..b, (M + M * ‖u τ‖) := by
          rw [hdiff]
          exact intervalIntegral.norm_integral_le_of_norm_le hab hpt hdom_ii
      _ = M * (b - a) + M * ∫ τ in a..b, ‖u τ‖ := by
          have ha1 : IntervalIntegrable (fun _ : ℝ ↦ M) volume a b := intervalIntegrable_const
          have ha2 : IntervalIntegrable (fun τ ↦ M * ‖u τ‖) volume a b :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu_int).const_mul M
          rw [intervalIntegral.integral_add ha1 ha2, intervalIntegral.integral_const, smul_eq_mul,
            intervalIntegral.integral_const_mul]
          ring
      _ ≤ M * (b - a) + M * (Real.sqrt (b - a) * B) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_left hu_bdd (Real.sqrt_nonneg _))
      _ = M * (b - a) + M * B * Real.sqrt (b - a) := by ring
  rcases le_total s t with hst | hts
  · have hs1 := hstep s hs t ht hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    calc ‖traj f₀ f T x₀ u t - traj f₀ f T x₀ u s‖
      _ ≤ M * (t - s) + M * B * Real.sqrt (t - s) := hs1
      _ ≤ max M (M * B) * (t - s) + max M (M * B) * Real.sqrt (t - s) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      _ = max M (M * B) * ((t - s) + Real.sqrt (t - s)) := by ring
  · have hs1 := hstep t ht s hs hts
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    calc ‖traj f₀ f T x₀ u s - traj f₀ f T x₀ u t‖
      _ ≤ M * (s - t) + M * B * Real.sqrt (s - t) := hs1
      _ ≤ max M (M * B) * (s - t) + max M (M * B) * Real.sqrt (s - t) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hts))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
      _ = max M (M * B) * ((s - t) + Real.sqrt (s - t)) := by ring

private lemma tendsto_intervalIntegral_controlAffine_of_weakL2 {d m : ℕ}
    {f₀ : State d → State d} {f : Fin m → State d → State d} {T R : ℝ} (hT : 0 ≤ T)
    (hf : HasSmoothLinearGrowth f₀ f) {x_seq : ℕ → ℝ → State d} {x_lim : ℝ → State d}
    (hx_cont : ∀ n, ContinuousOn (x_seq n) (Icc 0 T))
    (hx_bdd : ∀ n, ∀ t ∈ Icc 0 T, ‖x_seq n t‖ ≤ R)
    (hx_unif : TendstoUniformlyOn x_seq x_lim atTop (Icc 0 T))
    {u_seq : ℕ → L2Ctrl m T} {u_lim : L2Ctrl m T}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (L2Ctrl m T) (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (L2Ctrl m T) u_lim)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x_seq n s) (u_seq n s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x_lim s) (u_lim s))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set B : ℝ := max (max B₀ 0) ‖u_lim‖
  have hu_bdd : ∀ n, ‖u_seq n‖ ≤ B := fun n ↦
    (hB₀ _ (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hx_lim_cont : ContinuousOn x_lim (Icc 0 T) :=
    hx_unif.continuousOn (Eventually.of_forall hx_cont).frequently
  have hx_lim_bdd : ∀ s ∈ Icc 0 T, ‖x_lim s‖ ≤ R := fun s hs ↦
    le_of_tendsto (hx_unif.tendsto_at hs).norm (Eventually.of_forall fun n ↦ hx_bdd n s hs)
  have hF₀ : Continuous f₀ := hf.contDiff_drift.continuous
  have hF : ∀ i : Fin m, Continuous (f i) := fun i ↦ (hf.contDiff_ctrl i).continuous
  have hball : IsCompact (Metric.closedBall (0 : State d) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  obtain ⟨M₀, hM₀⟩ := hball.exists_bound_of_continuousOn hF₀.continuousOn
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsub_ioc : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hsub
  have h_ctrl_int : ∀ (i : Fin m) (z : ℝ → State d) (w : L2Ctrl m T),
      ContinuousOn z (Icc 0 T) → IntervalIntegrable (fun s ↦ w s i • f i (z s)) volume 0 t := by
    intro i z w hz
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hF i).comp_continuousOn hz)
    have hcoord : AEStronglyMeasurable (fun s ↦ w s i) (volume.restrict (Icc 0 t)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable w)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hf_meas : AEStronglyMeasurable (fun s ↦ f i (z s)) (volume.restrict (Icc 0 t)) :=
      ((hF i).comp_continuousOn (hz.mono hsub)).aestronglyMeasurable measurableSet_Icc
    have hw_int : IntegrableOn (fun s ↦ ‖w s‖) (Icc 0 t) :=
      ((Lp.memLp w).integrable one_le_two).norm.mono_measure (Measure.restrict_mono hsub le_rfl)
    refine (hw_int.const_mul (max Mz 0)).mono' (hcoord.smul hf_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul ((hMz s (hsub hs)).trans (le_max_left _ _))
      (PiLp.norm_apply_le (w s) i) (abs_nonneg _) (le_max_right _ _)
  have hsplit : ∀ (z : ℝ → State d) (w : L2Ctrl m T), ContinuousOn z (Icc 0 T) →
      (∫ s in (0 : ℝ)..t, controlAffineField f₀ f (z s) (w s)) =
        (∫ s in (0 : ℝ)..t, f₀ (z s)) +
          ∑ i : Fin m, ∫ s in (0 : ℝ)..t, w s i • f i (z s) := fun z w hz ↦ by
    have hdrift : IntervalIntegrable (fun s ↦ f₀ (z s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hF₀.comp_continuousOn hz).integrableOn_Icc.mono_set hsub)
    have hsum_ii : IntervalIntegrable (fun s ↦ ∑ i : Fin m, w s i • f i (z s)) volume 0 t := by
      rw [show (fun s ↦ ∑ i : Fin m, w s i • f i (z s)) =
        ∑ i : Fin m, (fun s ↦ w s i • f i (z s)) by ext s; simp]
      exact IntervalIntegrable.sum Finset.univ fun i _ ↦ h_ctrl_int i z w hz
    rw [show (fun s ↦ controlAffineField f₀ f (z s) (w s)) =
        fun s ↦ f₀ (z s) + ∑ i : Fin m, w s i • f i (z s) from rfl,
      intervalIntegral.integral_add hdrift hsum_ii,
      intervalIntegral.integral_finsetSum fun i _ ↦ h_ctrl_int i z w hz]
  simp_rw [hsplit (x_seq _) (u_seq _) (hx_cont _), hsplit x_lim u_lim hx_lim_cont]
  have hdrift_tend : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, f₀ (x_seq n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, f₀ (x_lim s))) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0)
      (fun n ↦ (((hF₀.comp_continuousOn (hx_cont n)).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hM₀ _ (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hx_bdd n s (hsub_ioc hs)).trans (le_max_left R 0))).trans (le_max_left _ _))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hF₀.tendsto (x_lim s)).comp (hx_unif.tendsto_at (hsub_ioc hs)))
  refine hdrift_tend.add (tendsto_finsetSum _ fun i _ ↦ ?_)
  have hweak_x : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, u_seq n s i • f i (x_lim s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, u_lim s i • f i (x_lim s))) := by
    let basis := EuclideanSpace.basisFun (Fin d) ℝ
    have hcoord_tend : ∀ j : Fin d,
        Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, u_seq n s i * f i (x_lim s) j) atTop
          (𝓝 (∫ s in (0 : ℝ)..t, u_lim s i * f i (x_lim s) j)) := by
      intro j
      obtain ⟨Mlim, hMlim⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hF i).comp_continuousOn hx_lim_cont)
      let φ : ℝ → Ctrl m := fun s ↦
        ((Ioc 0 t).indicator (fun τ ↦ f i (x_lim τ) j) s) • EuclideanSpace.single i (1 : ℝ)
      have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Icc 0 T)) := by
        have hsc : AEStronglyMeasurable (fun τ ↦ f i (x_lim τ) j) (volume.restrict (Icc 0 T)) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn
            ((hF i).comp_continuousOn hx_lim_cont)).aestronglyMeasurable measurableSet_Icc
        exact (hsc.indicator measurableSet_Ioc).smul aestronglyMeasurable_const
      have hφ_mem : MemLp φ 2 (volume.restrict (Icc 0 T)) := by
        refine MemLp.of_bound hφ_meas (max Mlim 0 * ‖EuclideanSpace.single i (1 : ℝ)‖) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        dsimp only [φ]
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst]
          exact ((PiLp.norm_apply_le _ j).trans (hMlim s hs)).trans (le_max_left _ _)
        · rw [indicator_of_notMem hst, abs_zero]
          exact le_max_right _ _
      let g : L2Ctrl m T := hφ_mem.toLp φ
      let dual_g : StrongDual ℝ (L2Ctrl m T) := InnerProductSpace.toDual ℝ (L2Ctrl m T) g
      have hdual_lim : Tendsto (fun n ↦ dual_g (u_seq n)) atTop (𝓝 (dual_g u_lim)) :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ (L2Ctrl m T)).flip dual_g).tendsto
          (toWeakSpace ℝ (L2Ctrl m T) u_lim)).comp hu_weak
      have hval : ∀ w : L2Ctrl m T, dual_g w = ∫ s in (0 : ℝ)..t, w s i * f i (x_lim s) j := by
        intro w
        change ⟪g, w⟫_ℝ = _
        rw [L2.inner_def, intervalIntegral.integral_of_le ht.1,
          ← setIntegral_univ (μ := volume.restrict (Icc 0 T))]
        simp only [Measure.restrict_univ]
        have h_rhs : (∫ s in Ioc 0 t, w s i * f i (x_lim s) j) =
            ∫ s in Icc 0 T, (Ioc 0 t).indicator (fun τ ↦ w τ i * f i (x_lim τ) j) s := by
          rw [setIntegral_indicator measurableSet_Ioc, inter_comm,
            inter_eq_self_of_subset_left hsub_ioc]
        rw [h_rhs]
        refine integral_congr_ae ?_
        have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
            ⟪g s, w s⟫_ℝ = (Ioc 0 t).indicator (fun τ ↦ w τ i * f i (x_lim τ) j) s := by
          filter_upwards [hφ_mem.coeFn_toLp] with s hs
          rw [hs]
          dsimp only [φ]
          by_cases hst : s ∈ Ioc 0 t
          · simp [hst, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
          · simp [hst]
        exact hae.mono fun s hs ↦ hs
      simpa only [hval] using hdual_lim
    have hdecomp : ∀ (w : L2Ctrl m T),
        (∫ s in (0 : ℝ)..t, w s i • f i (x_lim s)) =
          ∑ j : Fin d, (∫ s in (0 : ℝ)..t, w s i * f i (x_lim s) j) • basis j := by
      intro w
      have hterm_int : ∀ j : Fin d,
          IntervalIntegrable (fun s ↦ (w s i * f i (x_lim s) j) • basis j) volume 0 t := by
        intro j
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
        obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hF i).comp_continuousOn hx_lim_cont)
        have hcoord : AEStronglyMeasurable (fun s ↦ w s i) (volume.restrict (Icc 0 t)) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable w)).mono_measure (Measure.restrict_mono hsub le_rfl)
        have hf_j : AEStronglyMeasurable (fun s ↦ f i (x_lim s) j) (volume.restrict (Icc 0 t)) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn
            ((hF i).comp_continuousOn (hx_lim_cont.mono hsub))).aestronglyMeasurable
            measurableSet_Icc
        have hw_int : IntegrableOn (fun s ↦ ‖w s‖) (Icc 0 t) :=
          ((Lp.memLp w).integrable one_le_two).norm.mono_measure (Measure.restrict_mono hsub le_rfl)
        have hdom_j : IntegrableOn (fun s ↦ max Mz 0 * ‖w s‖) (Icc 0 t) :=
          hw_int.const_mul (max Mz 0)
        refine hdom_j.mono' ((hcoord.mul hf_j).smul_const _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, basis.norm_eq_one, mul_one,
          mul_comm]
        exact mul_le_mul
          ((PiLp.norm_apply_le _ j).trans ((hMz s (hsub hs)).trans (le_max_left _ _)))
          (PiLp.norm_apply_le (w s) i) (abs_nonneg _) (le_max_right _ _)
      have hfun : (fun s ↦ w s i • f i (x_lim s)) =
          fun s ↦ ∑ j : Fin d, (w s i * f i (x_lim s) j) • basis j := by
        ext s j
        have hsmul : w s i • f i (x_lim s) =
            ∑ k : Fin d, (w s i * (basis.repr (f i (x_lim s))) k) • basis k := by
          conv_lhs => rw [← basis.sum_repr (f i (x_lim s)), Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
        rw [hsmul]
        simp [basis, EuclideanSpace.basisFun_repr]
      rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦ hterm_int j]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul_const _ (basis j)
    simp_rw [hdecomp]
    exact tendsto_finsetSum _ fun j _ ↦ (hcoord_tend j).smul_const (basis j)
  have hdiff_tend : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..t, u_seq n s i • (f i (x_seq n s) - f i (x_lim s)))
      atTop (𝓝 0) := by
    have hsup_tend : Tendsto (fun n ↦ B * Real.sqrt (max T 0) *
        (⨆ s ∈ Icc 0 T, ‖f i (x_seq n s) - f i (x_lim s)‖)) atTop (𝓝 0) := by
      have hcomp_ball : IsCompact (Metric.closedBall (0 : State d) (max R 0)) :=
        isCompact_closedBall 0 (max R 0)
      have hunif_cont : UniformContinuousOn (f i) (Metric.closedBall (0 : State d) (max R 0)) :=
        hcomp_ball.uniformContinuousOn_of_continuous (hF i).continuousOn
      have hzero : Tendsto (fun n ↦ ⨆ s ∈ Icc 0 T, ‖f i (x_seq n s) - f i (x_lim s)‖)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.uniformContinuousOn_iff.mp hunif_cont (ε / 2) (half_pos hε)
        have hx_ev := Metric.tendstoUniformlyOn_iff.mp hx_unif δ hδ_pos
        rw [Filter.eventually_atTop] at hx_ev
        obtain ⟨N, hN⟩ := hx_ev
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun s ↦ by
          by_cases hs : s ∈ Icc 0 T
          · simp [hs]
          · simp [hs])]
        have hle : (⨆ s ∈ Icc 0 T, ‖f i (x_seq n s) - f i (x_lim s)‖) ≤ ε / 2 := by
          refine ciSup_le fun s ↦ ?_
          by_cases hs : s ∈ Icc 0 T
          · simp only [ciSup_pos hs]
            have hx_m : x_seq n s ∈ Metric.closedBall (0 : State d) (max R 0) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (hx_bdd n s hs).trans (le_max_left R 0)
            have hl_m : x_lim s ∈ Metric.closedBall (0 : State d) (max R 0) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (hx_lim_bdd s hs).trans (le_max_left R 0)
            have hdist : dist (x_seq n s) (x_lim s) < δ := by
              rw [dist_comm]; exact hN n hn s hs
            exact (dist_eq_norm (f i (x_seq n s)) (f i (x_lim s)) ▸ (hδ _ hx_m _ hl_m hdist)).le
          · simp [hs, (half_pos hε).le]
        exact hle.trans_lt (half_lt_self hε)
      simpa only [mul_zero] using hzero.const_mul (B * Real.sqrt (max T 0))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hsup_tend)
    let E_n : ℝ := ⨆ s ∈ Icc 0 T, ‖f i (x_seq n s) - f i (x_lim s)‖
    have hE_nn : 0 ≤ E_n := Real.iSup_nonneg fun s ↦ by
      by_cases hs : s ∈ Icc 0 T <;> simp [hs]
    have hE_bdd_above :
        BddAbove (range fun s ↦ ⨆ (_ : s ∈ Icc 0 T), ‖f i (x_seq n s) - f i (x_lim s)‖) := by
      obtain ⟨Mn, hMn⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (((hF i).comp_continuousOn (hx_cont n)).sub ((hF i).comp_continuousOn hx_lim_cont))
      refine ⟨max Mn 0, ?_⟩
      rintro _ ⟨s, rfl⟩
      by_cases hs : s ∈ Icc 0 T
      · simp only [ciSup_pos hs]; exact (hMn s hs).trans (le_max_left _ _)
      · simp [hs]
    have hpt : ∀ᵐ s, s ∈ Ioc 0 t → ‖u_seq n s i • (f i (x_seq n s) - f i (x_lim s))‖ ≤
        E_n * ‖u_seq n s‖ := by
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc 0 T := hsub_ioc hs
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul ?_ (PiLp.norm_apply_le (u_seq n s) i) (abs_nonneg _) hE_nn
      have hle_s := le_ciSup hE_bdd_above s
      simpa only [ciSup_pos hs_Icc] using hle_s
    have hu_int_t : IntegrableOn (fun s ↦ ‖u_seq n s‖) (Icc 0 t) :=
      ((Lp.memLp (u_seq n)).integrable one_le_two).norm.mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hdom_ii : IntervalIntegrable (fun s ↦ E_n * ‖u_seq n s‖) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hu_int_t).const_mul E_n
    calc ‖∫ s in (0 : ℝ)..t, u_seq n s i • (f i (x_seq n s) - f i (x_lim s))‖
      _ ≤ ∫ s in (0 : ℝ)..t, E_n * ‖u_seq n s‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom_ii
      _ = E_n * ∫ s in (0 : ℝ)..t, ‖u_seq n s‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ E_n * ∫ s in (0 : ℝ)..T, ‖u_seq n s‖ := by
          gcongr
          exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
              ((Lp.memLp (u_seq n)).integrable one_le_two).norm)
      _ ≤ E_n * (Real.sqrt (max T 0) * ‖u_seq n‖) := by
          gcongr; exact intervalIntegral_norm_l2Ctrl_le hT (u_seq n)
      _ ≤ E_n * (Real.sqrt (max T 0) * B) := by gcongr; exact hu_bdd n
      _ = B * Real.sqrt (max T 0) * E_n := by ring
  have hcombine := hdiff_tend.add hweak_x
  rw [zero_add] at hcombine
  refine hcombine.congr fun n ↦ ?_
  have hi1 := h_ctrl_int i (x_seq n) (u_seq n) (hx_cont n)
  have hi2 := h_ctrl_int i x_lim (u_seq n) hx_lim_cont
  have hsm : (fun s ↦ u_seq n s i • (f i (x_seq n s) - f i (x_lim s))) =
      fun s ↦ u_seq n s i • f i (x_seq n s) - u_seq n s i • f i (x_lim s) := by
    funext s
    exact smul_sub _ _ _
  rw [hsm, intervalIntegral.integral_sub hi1 hi2]
  simp only [sub_add_cancel]

/-- **Appendix D (Sequential continuity of the endpoint map)**:
If `x₀ n → x₀` in $\mathbb{R}^d$ and `u n → u` weakly in $L^2([0, T]; \mathbb{R}^m)$ (`0 ≤ T`),
then `endpointMap f₀ f T (x₀ n, u n) → endpointMap f₀ f T (x₀, u)` in $\mathbb{R}^d$ (and the
trajectories converge uniformly on `[0, T]`). -/
theorem seqContinuous_endpointMap {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) :
    SeqContinuous (endpointMap f₀ f T) := by
  intro p_seq p_lim hp_lim
  rcases hT.eq_or_lt with rfl | hT_pos
  · have h1 : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 p_lim.1) :=
      (continuous_fst.tendsto p_lim).comp hp_lim
    change Tendsto (fun n ↦ endpointMap f₀ f 0 (p_seq n)) atTop (𝓝 (endpointMap f₀ f 0 p_lim))
    simpa only [endpointMap, traj_initial le_rfl hf] using h1
  let x₀_seq : ℕ → State d := fun n ↦ (p_seq n).1
  let u_seq : ℕ → L2Ctrl m T := fun n ↦ (toWeakSpace ℝ (L2Ctrl m T)).symm (p_seq n).2
  let x₀_lim : State d := p_lim.1
  let u_lim : L2Ctrl m T := (toWeakSpace ℝ (L2Ctrl m T)).symm p_lim.2
  have hx₀_tend : Tendsto x₀_seq atTop (𝓝 x₀_lim) :=
    (continuous_fst.tendsto p_lim).comp hp_lim
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (L2Ctrl m T) (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ (L2Ctrl m T) u_lim)) := by
    have h2 : Tendsto (fun n ↦ (p_seq n).2) atTop (𝓝 p_lim.2) :=
      (continuous_snd.tendsto p_lim).comp hp_lim
    simpa only [u_seq, u_lim, LinearEquiv.apply_symm_apply] using h2
  obtain ⟨Rx₀, hRx₀⟩ := isBounded_iff_forall_norm_le.mp hx₀_tend.cauchySeq.isBounded_range
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
  set M_x₀ : ℝ := max Rx₀ 0
  set B : ℝ := max (max B₀ 0) ‖u_lim‖
  have hx₀_bdd : ∀ n, ‖x₀_seq n‖ ≤ M_x₀ := fun n ↦
    (hRx₀ _ (mem_range_self n)).trans (le_max_left Rx₀ 0)
  have hu_bdd : ∀ n, ‖u_seq n‖ ≤ B := fun n ↦
    (hB₀ _ (mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C, hC_pos, hC₀, hCf⟩ := hf.linear_growth
  set R : ℝ := gronwallRadius m T C M_x₀ B
  have hx_bdd : ∀ n, ∀ t ∈ Icc 0 T, ‖traj f₀ f T (x₀_seq n) (u_seq n) t‖ ≤ R := by
    intro n t ht
    refine (norm_traj_le_gronwallRadius hT hf (x₀_seq n) (u_seq n) hC_pos hC₀ hCf t ht).trans ?_
    dsimp only [R, gronwallRadius]
    have hx := hx₀_bdd n
    have hu := hu_bdd n
    have hmc : 0 ≤ (m : ℝ) * C * Real.sqrt (max T 0) := by positivity
    exact mul_le_mul (by gcongr) (Real.exp_le_exp.mpr (by gcongr)) (by positivity) (by positivity)
  obtain ⟨C_eq, _, hC_eq⟩ := equicontinuous_of_l2Ctrl_bound hT hf (R := R) (B := B)
  let Y (n : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) T) (State d) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ traj f₀ f T (x₀_seq n) (u_seq n) t.1,
        (traj_continuousOn hT hf (x₀_seq n) (u_seq n)).comp_continuous
          continuous_subtype_val Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : State d) R)
      (isCompact_closedBall 0 R) (range Y) ?_ ?_
    · rintro _ t ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx_bdd n t.1 t.2
    · rw [Equicontinuous]; intro t₀; rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      let δ : ℝ := min ((ε / (2 * (C_eq + 1))) / 2) ((ε / (2 * (C_eq + 1))) ^ 2 / 4)
      have hδ_pos : 0 < δ := by positivity
      refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ hδ_pos, fun t₁ ht₁ t₂ ht₂ ⟨_, n, rfl⟩ ↦ ?_⟩
      change dist (traj f₀ f T (x₀_seq n) (u_seq n) t₁.1)
        (traj f₀ f T (x₀_seq n) (u_seq n) t₂.1) < ε
      rw [dist_eq_norm]
      have h1 : |t₁.1 - t₀.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
      have h2 : |t₂.1 - t₀.1| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
      have htri : |t₁.1 - t₂.1| < 2 * δ := by
        have := abs_sub (t₁.1 - t₀.1) (t₂.1 - t₀.1)
        simp only [sub_sub_sub_cancel_right] at this
        linarith
      set η : ℝ := ε / (2 * (C_eq + 1))
      have hη_pos : 0 < η := by positivity
      have h_lin : |t₁.1 - t₂.1| < η :=
        htri.trans_le (by dsimp only [δ]; linarith [min_le_left (η / 2) (η ^ 2 / 4)])
      have h_sq : |t₁.1 - t₂.1| < η ^ 2 / 2 :=
        htri.trans_le (by dsimp only [δ]; linarith [min_le_right (η / 2) (η ^ 2 / 4)])
      have h_sqrt : Real.sqrt |t₁.1 - t₂.1| < η := by
        rw [Real.sqrt_lt' hη_pos]
        exact h_sq.trans_le (by linarith [sq_nonneg η])
      calc ‖traj f₀ f T (x₀_seq n) (u_seq n) t₁.1 - traj f₀ f T (x₀_seq n) (u_seq n) t₂.1‖
        _ ≤ C_eq * (|t₁.1 - t₂.1| + Real.sqrt |t₁.1 - t₂.1|) :=
            hC_eq (x₀_seq n) (u_seq n) (hx_bdd n) (hu_bdd n) t₂.1 t₂.2 t₁.1 t₁.2
        _ ≤ (C_eq + 1) * (|t₁.1 - t₂.1| + Real.sqrt |t₁.1 - t₂.1|) := by
            nlinarith [abs_nonneg (t₁.1 - t₂.1), Real.sqrt_nonneg |t₁.1 - t₂.1|]
        _ < (C_eq + 1) * (η + η) := mul_lt_mul_of_pos_left (add_lt_add h_lin h_sqrt) (by positivity)
        _ = ε := by dsimp only [η]; field_simp; ring
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨Y_lim, _, ψ, hψ_mono, hψ_lim⟩ := hY_compact.isSeqCompact fun k ↦
    subset_closure (mem_range_self (ns k))
  let x_lim : ℝ → State d := IccExtend hT Y_lim.toContinuousMap
  have hx_unif : TendstoUniformlyOn (fun k ↦ traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))))
      x_lim atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    rw [dist_comm]
    calc dist (traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))) t) (x_lim t)
      _ = dist (Y (ns (ψ k)) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) := by
          simp [Y, x_lim, IccExtend_of_mem hT _ ht]
      _ ≤ dist (Y (ns (ψ k))) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
      _ < ε := hN k hk
  have hx_lim_sol : IsControlAffineSol f₀ f T x₀_lim (fun s ↦ u_lim s) x_lim := by
    refine ⟨(Continuous.Icc_extend' Y_lim.continuous).continuousOn, fun t ht ↦ ?_⟩
    have hsub_mono : Tendsto (fun k ↦ ns (ψ k)) atTop atTop := hns.comp hψ_mono.tendsto_atTop
    have h_lhs : Tendsto (fun k ↦ traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))) t)
        atTop (𝓝 (x_lim t)) := hx_unif.tendsto_at ht
    have h_rhs_0 : Tendsto (fun k ↦ x₀_seq (ns (ψ k))) atTop (𝓝 x₀_lim) :=
      hx₀_tend.comp hsub_mono
    have h_rhs_int : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t,
        controlAffineField f₀ f (traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))) s)
          (u_seq (ns (ψ k)) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, controlAffineField f₀ f (x_lim s) (u_lim s))) :=
      tendsto_intervalIntegral_controlAffine_of_weakL2 hT hf
        (fun k ↦ traj_continuousOn hT hf (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))))
        (fun k ↦ hx_bdd (ns (ψ k))) hx_unif (hu_weak.comp hsub_mono) ht
    have heq_k : ∀ k, traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))) t =
        x₀_seq (ns (ψ k)) + ∫ s in (0 : ℝ)..t,
          controlAffineField f₀ f (traj f₀ f T (x₀_seq (ns (ψ k))) (u_seq (ns (ψ k))) s)
            (u_seq (ns (ψ k)) s) :=
      fun k ↦ traj_eq_integral hT hf _ _ t ht
    exact tendsto_nhds_unique h_lhs ((h_rhs_0.add h_rhs_int).congr fun k ↦ (heq_k k).symm)
  have hx_eq_traj : x_lim T = traj f₀ f T x₀_lim u_lim T :=
    eqOn_traj_of_isControlAffineSol hT hf x₀_lim u_lim hx_lim_sol (right_mem_Icc.mpr hT)
  refine ⟨ψ, ?_⟩
  change Tendsto (fun k ↦ endpointMap f₀ f T (p_seq (ns (ψ k)))) atTop
    (𝓝 (endpointMap f₀ f T p_lim))
  simpa only [endpointMap, x₀_seq, u_seq, x₀_lim, u_lim, hx_eq_traj] using
    hx_unif.tendsto_at (right_mem_Icc.mpr hT)

/-- **Appendix D (Topological continuity of the endpoint map on norm-bounded control sets)**:
For any norm-bounded subset $S \subseteq L^2_{\mathrm{weak}}([0, T]; \mathbb{R}^m)$ (`0 ≤ T`), the
endpoint map $E : \mathbb{R}^d \times L^2_{\mathrm{weak}}([0, T]; \mathbb{R}^m) \to \mathbb{R}^d$
is continuous on $\mathbb{R}^d \times S$. -/
theorem continuousOn_endpointMap_of_isBounded {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {S : Set (WeakL2Ctrl m T)}
    (hS : Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' S)) :
    ContinuousOn (endpointMap f₀ f T) (univ ×ˢ S) := by
  have hcls : IsClosed (closure S) := isClosed_closure
  have hS_bdd' : Bornology.IsBounded ((toWeakSpace ℝ (L2Ctrl m T)) ⁻¹' closure S) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
    refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun u hu ↦ ?_⟩
    have hball_comp : IsCompact (toWeakSpace ℝ (L2Ctrl m T) '' Metric.closedBall 0 (max R 0)) :=
      TauCeti.isCompact_toWeakSpace_closedBall
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (by norm_num) (by norm_num))
        0 (max R 0)
    have hsub : S ⊆ toWeakSpace ℝ (L2Ctrl m T) '' Metric.closedBall 0 (max R 0) := by
      intro w hw
      refine ⟨(toWeakSpace ℝ (L2Ctrl m T)).symm w, ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR _ hw).trans (le_max_left R 0)
    have hcl_sub : closure S ⊆ toWeakSpace ℝ (L2Ctrl m T) '' Metric.closedBall 0 (max R 0) :=
      closure_minimal hsub hball_comp.isClosed
    rcases hcl_sub hu with ⟨v, hv_ball, hv_eq⟩
    have huv : u = v := (toWeakSpace ℝ (L2Ctrl m T)).injective hv_eq.symm
    rw [huv]
    simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
  obtain ⟨_, hmet⟩ := isCompact_and_metrizable_of_isClosed_of_isBounded_weakL2 hcls hS_bdd'
  have : TopologicalSpace.MetrizableSpace (State d × (closure S)) := inferInstance
  have hseq : SeqContinuous (fun p : State d × (closure S) ↦ endpointMap f₀ f T (p.1, p.2.1)) := by
    intro p_seq p_lim hp_lim
    have h1 : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 p_lim.1) :=
      (continuous_fst.tendsto p_lim).comp hp_lim
    have h2 : Tendsto (fun n ↦ ((p_seq n).2 : WeakL2Ctrl m T)) atTop
        (𝓝 (p_lim.2 : WeakL2Ctrl m T)) :=
      (continuous_subtype_val.tendsto p_lim.2).comp ((continuous_snd.tendsto p_lim).comp hp_lim)
    exact seqContinuous_endpointMap hT hf (x := fun n ↦ ((p_seq n).1, (p_seq n).2.1))
      (by rw [nhds_prod_eq]; exact h1.prodMk h2)
  have hcont : Continuous (fun p : State d × (closure S) ↦ endpointMap f₀ f T (p.1, p.2.1)) :=
    hseq.continuous
  refine ContinuousOn.mono ?_ (prod_mono_right subset_closure)
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  let incl : ↥(univ ×ˢ closure S) → State d × (closure S) :=
    fun p ↦ (p.1.1, ⟨p.1.2, p.2.2⟩)
  have hincl : Continuous incl :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (hcont.comp hincl).congr fun p ↦ rfl

/-- On $\mathbb{R}^d \times \mathcal{U}$ with compact convex $U$, the restricted endpoint map is
continuous. -/
theorem continuous_endpointMap_subtype {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    Continuous (fun p : State d × AdmissibleCtrl m T U ↦ endpointMap f₀ f T (p.1, p.2.1)) := by
  have : TopologicalSpace.MetrizableSpace (AdmissibleCtrl m T U) :=
    metrizableSpace_admissibleCtrl hU_comp hU_conv
  have : TopologicalSpace.MetrizableSpace (State d × AdmissibleCtrl m T U) := inferInstance
  refine SeqContinuous.continuous fun p_seq p_lim hp_lim ↦ ?_
  have h1 : Tendsto (fun n ↦ (p_seq n).1) atTop (𝓝 p_lim.1) :=
    (continuous_fst.tendsto p_lim).comp hp_lim
  have h2 : Tendsto (fun n ↦ ((p_seq n).2 : WeakL2Ctrl m T)) atTop
      (𝓝 (p_lim.2 : WeakL2Ctrl m T)) :=
    (continuous_subtype_val.tendsto p_lim.2).comp ((continuous_snd.tendsto p_lim).comp hp_lim)
  exact seqContinuous_endpointMap hT hf (x := fun n ↦ ((p_seq n).1, (p_seq n).2.1))
    (by rw [nhds_prod_eq]; exact h1.prodMk h2)

end EndpointContinuity

/-! ### Compactness and Lebesgue Normalization of the Reachable Set -/

section ReachableSetAndMeasure

/-- The reachable set $\mathcal{R}^T_\Omega$ is compact under Assumptions 1 and 2. -/
theorem isCompact_reachableSet {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f) {Ω : Set (State d)}
    (hΩ_comp : IsCompact Ω) {U : Set (Ctrl m)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    IsCompact (reachableSet f₀ f T Ω U) := by
  have : CompactSpace (AdmissibleCtrl m T U) := compactSpace_admissibleCtrl hU_comp hU_conv
  let S : Set (State d × AdmissibleCtrl m T U) := Ω ×ˢ univ
  have hS_comp : IsCompact S := hΩ_comp.prod isCompact_univ
  have hcont := continuous_endpointMap_subtype (f₀ := f₀) (f := f) hT hf hU_comp hU_conv
  have himg : (fun p : State d × AdmissibleCtrl m T U ↦ endpointMap f₀ f T (p.1, p.2.1)) '' S =
      reachableSet f₀ f T Ω U := by
    ext xT
    simp only [mem_image, S, mem_prod, mem_univ, and_true, Prod.exists, Subtype.exists,
      mem_reachableSet_iff]
    exact ⟨fun ⟨x₀, u, hu, hx₀, heq⟩ ↦ ⟨x₀, hx₀, u, hu, heq⟩,
      fun ⟨x₀, hx₀, u, hu, heq⟩ ↦ ⟨x₀, u, hu, hx₀, heq⟩⟩
  rw [← himg]
  exact hS_comp.image hcont

/-- The reachable set $\mathcal{R}^T_\Omega$ is nonempty when $\Omega$ and $U$ are nonempty. -/
theorem nonempty_reachableSet {d m : ℕ} {f₀ : State d → State d} {f : Fin m → State d → State d}
    {T : ℝ} {Ω : Set (State d)} (hΩ_ne : Ω.Nonempty) {U : Set (Ctrl m)} (hU_ne : U.Nonempty) :
    (reachableSet f₀ f T Ω U).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨⟨u, hu⟩⟩ := nonempty_admissibleCtrl (m := m) (T := T) hU_ne
  exact ⟨endpointMap f₀ f T (x₀, u), x₀, hx₀, u, hu, rfl⟩

/-- Assumption 2(3): the reachable set $\mathcal{R}^T_\Omega$ has positive and finite Lebesgue
measure (`0 < volume R ∧ volume R < ⊤`). -/
def HasPosFiniteLebesgueReachable {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) : Prop :=
  0 < volume (reachableSet f₀ f T Ω U) ∧ volume (reachableSet f₀ f T Ω U) < ⊤

@[simp, grind =]
theorem hasPosFiniteLebesgueReachable_def {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m)) :
    HasPosFiniteLebesgueReachable f₀ f T Ω U =
      (0 < volume (reachableSet f₀ f T Ω U) ∧ volume (reachableSet f₀ f T Ω U) < ⊤) := rfl

/-- Under Assumptions 1 and 2, compactness of $\mathcal{R}^T_\Omega$ guarantees finiteness of its
Lebesgue measure automatically. -/
theorem hasPosFiniteLebesgueReachable_iff_volume_pos {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} (hT : 0 ≤ T) (hf : HasSmoothLinearGrowth f₀ f)
    {Ω : Set (State d)} (hΩ_comp : IsCompact Ω) {U : Set (Ctrl m)}
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U) :
    HasPosFiniteLebesgueReachable f₀ f T Ω U ↔ 0 < volume (reachableSet f₀ f T Ω U) :=
  ⟨fun h ↦ h.1, fun h ↦
    ⟨h, (isCompact_reachableSet hT hf hΩ_comp hU_comp hU_conv).measure_lt_top⟩⟩

/-- Uniform target probability measure $m_R = \frac{1}{|R^T_\Omega|} \mathbf{1}_{R^T_\Omega}\,dx$
on $\mathbb{R}^d$, represented as a `ProbabilityMeasure (State d)`. -/
noncomputable def uniformReachableMeasure {d m : ℕ} (f₀ : State d → State d)
    (f : Fin m → State d → State d) (T : ℝ) (Ω : Set (State d)) (U : Set (Ctrl m))
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) : ProbabilityMeasure (State d) :=
  let R := reachableSet f₀ f T Ω U
  let μ : Measure (State d) := volume.restrict R
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have : NeZero μ := ⟨fun h ↦ by
    have h0 : μ Set.univ = 0 := by simp [h]
    simp only [μ, Measure.restrict_apply_univ] at h0
    exact hpos.ne' h0⟩
  ⟨(μ Set.univ)⁻¹ • μ, isProbabilityMeasureSMul⟩

theorem uniformReachableMeasure_toMeasure {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)}
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) :
    ((uniformReachableMeasure f₀ f T Ω U hpos hfin : ProbabilityMeasure (State d)) :
      Measure (State d)) =
      (volume (reachableSet f₀ f T Ω U))⁻¹ • volume.restrict (reachableSet f₀ f T Ω U) := by
  simp [uniformReachableMeasure]

theorem uniformReachableMeasure_apply {d m : ℕ} {f₀ : State d → State d}
    {f : Fin m → State d → State d} {T : ℝ} {Ω : Set (State d)} {U : Set (Ctrl m)}
    (hpos : 0 < volume (reachableSet f₀ f T Ω U))
    (hfin : volume (reachableSet f₀ f T Ω U) < ⊤) {A : Set (State d)} (hA : MeasurableSet A) :
    (uniformReachableMeasure f₀ f T Ω U hpos hfin : Measure (State d)) A =
      (volume (reachableSet f₀ f T Ω U))⁻¹ * volume (A ∩ reachableSet f₀ f T Ω U) := by
  rw [uniformReachableMeasure_toMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply hA]

end ReachableSetAndMeasure

end Papers.arxiv_2509_15571
