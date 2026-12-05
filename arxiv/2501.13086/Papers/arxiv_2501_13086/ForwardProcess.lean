module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2501_13086.Model
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Continuous-Time Forward Gossip Poisson Process, Uniformization, and Dynamics

This module constructs the genuine continuous-time forward gossip communication model from
Section II-A (`\label{sec:model}`, lines 107--116) and Section III (lines 152--185) of
Maranzatto, Srivastava, and Ulukus, *"Information Degradation and Misinformation in Gossip
Networks"* (`arXiv:2501.13086v1`), on canonical `TauCeti` Poisson point process carriers:

1. **Forward directed communication channels & Poisson point processes**:
   - `IsFwdEdge`, `FwdEdge`, `fwdToAux`, `fwdEdgeRate`, `fwdTotalRate`: source-to-node links
     $(n_0, v)$ of rate $\frac{\lambda}{n}$ and network edges $(u, v)$ of rate
     $\frac{\lambda}{\mathrm{deg}_G(u)}$.
   - `edgePoissonIntensity` and `forwardPoissonMeasure`: product Poisson random measure on
     $\mathrm{FwdEdge}\, G \to \mathrm{Measure}\, \mathbb{R}_{\ge 0}$ with intensity
     `fwdEdgeRate G rate e • nnvolume` along each directed channel `e`.
2. **Chronological arrival extraction and forward gossip state dynamics**:
   - `collectTimedEventsOn`, `orderedTimedEvents`: extraction of chronologically sorted
     `(time, edge)` arrival pairs in $(a, b]$ via `Measure.occurrenceTime`.
   - `freshStep`, `freshRun`, `freshRun_congr_of_gt`:
     continuous-timestamp fresh-packet gossip dynamics ($\lambda_e = \infty$ regime of Section III)
     and exact tail reset invariance on $(a, b]$.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Forward Directed Communication Edges, Rates, and Poisson Measure -/

section ForwardEdges

variable {V : Type*}

/-- Directed forward communication relation on $\mathcal{N} \cup \{n_0\}$:
source links $(\mathrm{none}, \mathrm{some}\, v)$ and network edges
$(\mathrm{some}\, u, \mathrm{some}\, v)$ with $G.\mathrm{Adj}\, u\, v$. -/
@[expose] def IsFwdEdge (G : SimpleGraph V) : AuxVertex V → AuxVertex V → Prop
  | none, some _ => True
  | some u, some v => G.Adj u v
  | _, none => False

@[simp]
lemma isFwdEdge_none_some (G : SimpleGraph V) (v : V) :
    IsFwdEdge G none (some v) := trivial

@[simp, grind =]
lemma isFwdEdge_some_some (G : SimpleGraph V) (u v : V) :
    IsFwdEdge G (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp]
lemma not_isFwdEdge_none (G : SimpleGraph V) (x : AuxVertex V) :
    ¬ IsFwdEdge G x none := by
  cases x <;> exact False.elim

instance instDecidableRelIsFwdEdge (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (IsFwdEdge G)
  | none, some _ => isTrue trivial
  | some u, some v => inferInstanceAs (Decidable (G.Adj u v))
  | _, none => isFalse (not_isFwdEdge_none G _)

/-- Directed forward communication links in the gossip network with source $n_0$. -/
@[ext]
structure FwdEdge (G : SimpleGraph V) where
  /-- Pair of source/target vertices `(tail, head)` in $\mathcal{N} \cup \{n_0\}$. -/
  val : AuxVertex V × AuxVertex V
  /-- Proof that `val` is a valid forward directed edge in `G`. -/
  prop : IsFwdEdge G val.1 val.2
  deriving DecidableEq

/-- Equivalence between `FwdEdge G` and the underlying subtype. -/
@[expose] def FwdEdge.equivSubtype (G : SimpleGraph V) :
    FwdEdge G ≃ {e : AuxVertex V × AuxVertex V // IsFwdEdge G e.1 e.2} where
  toFun e := ⟨e.val, e.prop⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeFwdEdge (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype (FwdEdge G) :=
  Fintype.ofEquiv _ (FwdEdge.equivSubtype G).symm

instance instMeasurableSpaceFwdEdge (G : SimpleGraph V) : MeasurableSpace (FwdEdge G) := ⊤

instance instDiscreteMeasurableSpaceFwdEdge (G : SimpleGraph V) :
    DiscreteMeasurableSpace (FwdEdge G) :=
  ⟨fun _ ↦ trivial⟩

/-- Source-to-node communication channel $(\mathrm{none}, \mathrm{some}\, v)$. -/
@[expose] def FwdEdge.fromSource (G : SimpleGraph V) (v : V) : FwdEdge G :=
  ⟨(none, some v), trivial⟩

/-- Internal gossip channel $(\mathrm{some}\, u, \mathrm{some}\, v)$ for adjacent $u, v$. -/
@[expose] def FwdEdge.internal {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : FwdEdge G :=
  ⟨(some u, some v), h⟩

@[simp, grind =]
lemma FwdEdge.fromSource_val (G : SimpleGraph V) (v : V) :
    (FwdEdge.fromSource G v).val = (none, some v) := rfl

@[simp, grind =]
lemma FwdEdge.internal_val {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (FwdEdge.internal h).val = (some u, some v) := rfl

@[simp]
lemma FwdEdge.fromSource_ne_internal {G : SimpleGraph V} {u v w : V} (h : G.Adj u v) :
    FwdEdge.fromSource G w ≠ FwdEdge.internal h := by
  intro heq
  have h1 := congrArg (fun e : FwdEdge G ↦ e.val.1) heq
  simp at h1

/-- Case eliminator splitting a forward edge into source-to-node or internal edges. -/
lemma fwdEdge_cases (G : SimpleGraph V) {P : FwdEdge G → Prop}
    (hsrc : ∀ v, P (FwdEdge.fromSource G v))
    (hint : ∀ u v (h : G.Adj u v), P (FwdEdge.internal h))
    (e : FwdEdge G) : P e := by
  rcases e with ⟨⟨x, y⟩, hxy⟩
  cases x with
  | none => cases y with | none => exact False.elim hxy | some v => exact hsrc v
  | some u => cases y with | none => exact False.elim hxy | some v => exact hint u v hxy

/-- Canonical orientation-reversing equivalence `FwdEdge G ≃ AuxEdge G`. -/
@[expose] def fwdToAux (G : SimpleGraph V) : FwdEdge G ≃ AuxEdge G where
  toFun e := ⟨(e.val.2, e.val.1), by
    rcases e with ⟨⟨x, y⟩, hxy⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some v => exact trivial
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v => exact hxy⟩
  invFun e := ⟨(e.val.2, e.val.1), by
    rcases e with ⟨⟨x, y⟩, hxy⟩
    cases x with
    | none => exact False.elim hxy
    | some u =>
      cases y with
      | none => exact trivial
      | some v => exact hxy⟩
  left_inv e := by rcases e with ⟨⟨x, y⟩, h⟩; rfl
  right_inv e := by rcases e with ⟨⟨x, y⟩, h⟩; rfl

@[simp]
lemma fwdToAux_fromSource (G : SimpleGraph V) (v : V) :
    fwdToAux G (FwdEdge.fromSource G v) = AuxEdge.toSource G v := rfl

@[simp]
lemma fwdToAux_internal {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    fwdToAux G (FwdEdge.internal h) = AuxEdge.internal h.symm := rfl

section ForwardRates

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Forward Poisson transmission rate along `e : FwdEdge G`:
$\frac{\lambda}{n}$ for $(n_0, v)$ and $\frac{\lambda}{\mathrm{deg}_G(u)}$ for $(u, v)$. -/
noncomputable def fwdEdgeRate (rate : ℝ) (e : FwdEdge G) : ℝ :=
  match e.val.1 with
  | none => rate / (Fintype.card V : ℝ)
  | some u => rate / (G.degree u : ℝ)

lemma fwdEdgeRate_def (rate : ℝ) (e : FwdEdge G) :
    fwdEdgeRate G rate e =
      match e.val.1 with
      | none => rate / (Fintype.card V : ℝ)
      | some u => rate / (G.degree u : ℝ) := (rfl)

@[simp, grind =]
lemma fwdEdgeRate_fromSource (rate : ℝ) (v : V) :
    fwdEdgeRate G rate (FwdEdge.fromSource G v) = rate / (Fintype.card V : ℝ) := (rfl)

@[simp, grind =]
lemma fwdEdgeRate_internal (rate : ℝ) {u v : V} (h : G.Adj u v) :
    fwdEdgeRate G rate (FwdEdge.internal h) = rate / (G.degree u : ℝ) := (rfl)

lemma fwdEdgeRate_eq_auxEdgeRate (rate : ℝ) (e : FwdEdge G) :
    fwdEdgeRate G rate e = auxEdgeRate G rate (fwdToAux G e) := by
  rw [fwdEdgeRate_def, auxEdgeRate_def]
  rcases e with ⟨⟨x, y⟩, hxy⟩
  cases x with
  | none =>
    cases y with
    | none => exact False.elim hxy
    | some v => rfl
  | some u =>
    cases y with
    | none => exact False.elim hxy
    | some v => rfl

/-- Every forward directed channel has strictly positive rate when `0 < rate`. -/
theorem fwdEdgeRate_pos {rate : ℝ} (hrate : 0 < rate) (e : FwdEdge G) :
    0 < fwdEdgeRate G rate e := by
  rw [fwdEdgeRate_eq_auxEdgeRate]
  exact auxEdgeRate_pos G hrate (fwdToAux G e)

/-- Total Poisson event rate $R = \sum_{e \in E_{\mathrm{fwd}}} \lambda_e$. -/
noncomputable def fwdTotalRate (rate : ℝ) : ℝ :=
  ∑ e : FwdEdge G, fwdEdgeRate G rate e

lemma fwdTotalRate_def (rate : ℝ) :
    fwdTotalRate G rate = ∑ e : FwdEdge G, fwdEdgeRate G rate e := (rfl)

theorem fwdTotalRate_pos [Nonempty V] {rate : ℝ} (hrate : 0 < rate) :
    0 < fwdTotalRate G rate := by
  rw [fwdTotalRate_def]
  exact Finset.sum_pos (fun e _ ↦ fwdEdgeRate_pos G hrate e)
    ⟨FwdEdge.fromSource G (Classical.arbitrary V), Finset.mem_univ _⟩

/-- For a connected nontrivial graph $G$, total rate equals $\lambda + n \lambda$. -/
theorem fwdTotalRate_eq_of_connected [Nontrivial V] (hG : G.Connected) (rate : ℝ) :
    fwdTotalRate G rate = rate + (Fintype.card V : ℝ) * rate := by
  classical
  let sSrc : Finset (FwdEdge G) :=
    Finset.univ.image (FwdEdge.fromSource G)
  let sInt : Finset (FwdEdge G) :=
    (Finset.univ : Finset (Σ u : V, G.neighborFinset u)).image
      fun p ↦ FwdEdge.internal ((mem_neighborFinset G p.1 p.2.1).mp p.2.2)
  have hdisj : Disjoint sSrc sInt := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p, _, heq⟩
    exact FwdEdge.fromSource_ne_internal _ heq.symm
  have hunion : (Finset.univ : Finset (FwdEdge G)) = sSrc ∪ sInt := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_union, true_iff, sSrc, sInt, Finset.mem_image]
    rcases e with ⟨⟨x, y⟩, hxy⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        refine Or.inl ⟨v, trivial, FwdEdge.ext rfl⟩
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        refine Or.inr ⟨⟨u, ⟨v, (mem_neighborFinset G u v).mpr hxy⟩⟩, trivial, FwdEdge.ext rfl⟩
  rw [fwdTotalRate_def, hunion, Finset.sum_union hdisj]
  have hsum1 : ∑ e ∈ sSrc, fwdEdgeRate G rate e = rate := by
    rw [Finset.sum_image]
    · simp only [fwdEdgeRate_fromSource, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      exact mul_div_cancel₀ rate hne
    · intro a _ b _ h
      have hval := congrArg (fun e : FwdEdge G ↦ e.val.2) h
      simpa using hval
  have hsum2 : ∑ e ∈ sInt, fwdEdgeRate G rate e = (Fintype.card V : ℝ) * rate := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_sigma]
      have hcongr : ∀ u : V,
          (∑ v : G.neighborFinset u,
            fwdEdgeRate G rate (FwdEdge.internal ((mem_neighborFinset G u v.1).mp v.2))) =
          rate := by
        intro u
        simp only [fwdEdgeRate_internal, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          card_neighborFinset_eq_degree, nsmul_eq_mul]
        have hdeg : (G.degree u : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (degree_pos_of_connected hG u).ne'
        exact mul_div_cancel₀ rate hdeg
      simp_rw [hcongr]
      simp [Finset.sum_const, nsmul_eq_mul]
    · rintro ⟨u₁, ⟨v₁, hv₁⟩⟩ _ ⟨u₂, ⟨v₂, hv₂⟩⟩ _ h
      have hu : u₁ = u₂ := by
        have := congrArg (fun e : FwdEdge G ↦ e.val.1) h
        simpa using this
      have hv : v₁ = v₂ := by
        have := congrArg (fun e : FwdEdge G ↦ e.val.2) h
        simpa using this
      subst hu; subst hv; rfl
  rw [hsum1, hsum2]

end ForwardRates

section PoissonMeasure

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Intensity measure `ENNReal.ofReal (fwdEdgeRate G rate e) • nnvolume` on $\mathbb{R}_{\ge 0}$
for directed edge `e : FwdEdge G`. -/
noncomputable def edgePoissonIntensity (rate : ℝ) (e : FwdEdge G) : Measure ℝ≥0 :=
  ENNReal.ofReal (fwdEdgeRate G rate e) • nnvolume

lemma edgePoissonIntensity_def (rate : ℝ) (e : FwdEdge G) :
    edgePoissonIntensity G rate e = ENNReal.ofReal (fwdEdgeRate G rate e) • nnvolume := (rfl)

instance instIsLocallyFiniteEdgePoissonIntensity (rate : ℝ) (e : FwdEdge G) :
    IsLocallyFiniteMeasure (edgePoissonIntensity G rate e) := by
  rw [edgePoissonIntensity_def]
  exact Measure.isLocallyFiniteMeasure_smul nnvolume ENNReal.ofReal_ne_top

instance instSigmaFiniteEdgePoissonIntensity (rate : ℝ) (e : FwdEdge G) :
    SigmaFinite (edgePoissonIntensity G rate e) :=
  inferInstance

instance instNullSingletonEdgePoissonIntensity (rate : ℝ) (e : FwdEdge G) :
    NullSingletonClass (edgePoissonIntensity G rate e) := by
  rw [edgePoissonIntensity_def]
  refine ⟨fun x ↦ ?_⟩
  simp [NullSingletonClass.measure_singleton]

/-- Continuous-time forward gossip probability measure on `FwdEdge G → Measure ℝ≥0`:
independent Poisson random measures for every source and internal directed edge. -/
noncomputable def forwardPoissonMeasure (rate : ℝ) :
    Measure (FwdEdge G → Measure ℝ≥0) :=
  Measure.pi fun e ↦ (edgePoissonIntensity G rate e).poissonLaw

lemma forwardPoissonMeasure_def (rate : ℝ) :
    forwardPoissonMeasure G rate =
      Measure.pi fun e ↦ (edgePoissonIntensity G rate e).poissonLaw := (rfl)

instance instIsProbabilityMeasureForwardPoissonMeasure (rate : ℝ) :
    IsProbabilityMeasure (forwardPoissonMeasure G rate) := by
  rw [forwardPoissonMeasure_def]
  infer_instance

theorem iIndepFun_forwardPoissonMeasure (rate : ℝ) :
    iIndepFun (fun (e : FwdEdge G) (ω : FwdEdge G → Measure ℝ≥0) ↦ ω e)
      (forwardPoissonMeasure G rate) := by
  rw [forwardPoissonMeasure_def]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

theorem isPoissonRandomMeasure_forwardPoissonMeasure (rate : ℝ) (e : FwdEdge G) :
    IsPoissonRandomMeasure (forwardPoissonMeasure G rate)
      (fun ω : FwdEdge G → Measure ℝ≥0 ↦ ω e) (edgePoissonIntensity G rate e) := by
  have hlaw : IsPoissonRandomMeasure (edgePoissonIntensity G rate e).poissonLaw id
      (edgePoissonIntensity G rate e) :=
    Measure.isPoissonRandomMeasure_poissonLaw _
  have hm : MeasurePreserving (fun ω : FwdEdge G → Measure ℝ≥0 ↦ ω e)
      (forwardPoissonMeasure G rate) (edgePoissonIntensity G rate e).poissonLaw :=
    measurePreserving_eval _ e
  exact hlaw.of_identDistrib (measurable_pi_apply e) ⟨aemeasurable_id,
    (measurable_pi_apply e).aemeasurable, by rw [Measure.map_id, hm.map_eq]⟩

/-- Discrete edge-selection probability mass function for uniformization of
`forwardPoissonMeasure`. -/
noncomputable def fwdEdgeMarkPMF (rate : ℝ) (hrate : 0 < rate) [Nonempty V] :
    PMF (FwdEdge G) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (fwdEdgeRate G rate e / fwdTotalRate G rate)) <| by
    have hR : 0 < fwdTotalRate G rate := fwdTotalRate_pos G hrate
    have hsum : ∑ e : FwdEdge G, fwdEdgeRate G rate e / fwdTotalRate G rate = 1 := by
      rw [← Finset.sum_div, ← fwdTotalRate_def, div_self hR.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦
        div_nonneg (fwdEdgeRate_pos G hrate e).le hR.le), hsum, ENNReal.ofReal_one]

/-- Discrete probability measure on `FwdEdge G` induced by `fwdEdgeMarkPMF`. -/
noncomputable def fwdEdgeMarkMeasure (rate : ℝ) (hrate : 0 < rate) [Nonempty V] :
    Measure (FwdEdge G) :=
  (fwdEdgeMarkPMF G rate hrate).toMeasure

instance instIsProbabilityMeasureFwdEdgeMarkMeasure (rate : ℝ) (hrate : 0 < rate)
    [Nonempty V] :
    IsProbabilityMeasure (fwdEdgeMarkMeasure G rate hrate) := by
  rw [fwdEdgeMarkMeasure]
  infer_instance

lemma fwdEdgeMarkMeasure_singleton (rate : ℝ) (hrate : 0 < rate) [Nonempty V] (e : FwdEdge G) :
    fwdEdgeMarkMeasure G rate hrate {e} =
      ENNReal.ofReal (fwdEdgeRate G rate e / fwdTotalRate G rate) := by
  rw [fwdEdgeMarkMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e),
    fwdEdgeMarkPMF, PMF.ofFintype_apply]

end PoissonMeasure

end ForwardEdges

/-! ### 2. Ordered Arrival Streams and Forward Gossip State Dynamics -/

section OrderedStreams

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Collects all point-process occurrence times `(τ, e)` of `η : FwdEdge G → Measure ℝ≥0` inside
`Ioc a b` using `Measure.occurrenceTime`. -/
noncomputable def collectTimedEventsOn (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    List (ℝ≥0 × FwdEdge G) :=
  (Finset.univ : Finset (FwdEdge G)).toList.flatMap fun e ↦
    let μ := (η e).restrict (Ioc a b)
    let N := ⌊(μ Set.univ).toNNReal⌋₊
    (List.range N).map fun k ↦ ((μ.occurrenceTime k).toNNReal, e)

lemma collectTimedEventsOn_def (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    collectTimedEventsOn G a b η =
      (Finset.univ : Finset (FwdEdge G)).toList.flatMap fun e ↦
        let μ := (η e).restrict (Ioc a b)
        let N := ⌊(μ Set.univ).toNNReal⌋₊
        (List.range N).map fun k ↦ ((μ.occurrenceTime k).toNNReal, e) := (rfl)

/-- Chronologically sorted arrival stream of `(time, edge)` events in `Ioc a b`. -/
noncomputable def orderedTimedEventsOn (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    List (ℝ≥0 × FwdEdge G) :=
  (collectTimedEventsOn G a b η).mergeSort (fun p q ↦ decide (p.1 ≤ q.1))

lemma orderedTimedEventsOn_def (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    orderedTimedEventsOn G a b η =
      (collectTimedEventsOn G a b η).mergeSort (fun p q ↦ decide (p.1 ≤ q.1)) := (rfl)

/-- Chronologically sorted arrival stream of `(time, edge)` events in `(0, t]`. -/
noncomputable def orderedTimedEvents (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    List (ℝ≥0 × FwdEdge G) :=
  orderedTimedEventsOn G 0 t η

lemma orderedTimedEvents_def (t : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    orderedTimedEvents G t η = orderedTimedEventsOn G 0 t η := (rfl)

end OrderedStreams

section ForwardDynamics

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Deterministic per-node state `(timestamp, hopCount)` in the fresh-packet ($\lambda_e = \infty$)
forward gossip dynamics (`(0, 0)` represents no packet received yet). -/
abbrev FreshNodeState := ℝ × ℕ

/-- One step of the fresh-packet ($\lambda_e = \infty$) forward gossip dynamics upon event `(τ, e)`.
A source edge `(none, some v)` installs a fresh packet `(τ, 1)` at `v` whenever `τ > ts v`; an
internal edge `(some u, some v)` propagates `(ts u, hop u + 1)` to `v` whenever `ts u > ts v`. -/
@[expose] noncomputable def freshStep (st : V → FreshNodeState) (ev : ℝ≥0 × FwdEdge G) :
    V → FreshNodeState :=
  match ev.2.val with
  | (none, some v) =>
      if (st v).1 < (ev.1 : ℝ) then Function.update st v ((ev.1 : ℝ), 1) else st
  | (some u, some v) =>
      if (st v).1 < (st u).1 then Function.update st v ((st u).1, (st u).2 + 1) else st
  | _ => st

@[simp, grind =]
lemma freshStep_fromSource (st : V → FreshNodeState) (τ : ℝ≥0) (v : V) :
    freshStep G st (τ, FwdEdge.fromSource G v) =
      if (st v).1 < (τ : ℝ) then Function.update st v ((τ : ℝ), 1) else st := rfl

@[simp, grind =]
lemma freshStep_internal (st : V → FreshNodeState) (τ : ℝ≥0) {u v : V} (h : G.Adj u v) :
    freshStep G st (τ, FwdEdge.internal h) =
      if (st v).1 < (st u).1 then Function.update st v ((st u).1, (st u).2 + 1) else st := rfl

/-- Initial empty fresh-packet state before any arrivals. -/
@[expose] def freshInit : V → FreshNodeState := fun _ ↦ (0, 0)

omit [DecidableEq V] in
@[simp, grind =]
lemma freshInit_apply (v : V) : (freshInit : V → FreshNodeState) v = (0, 0) := rfl

/-- Multi-step fresh-packet trajectory along a timed list of events. -/
@[expose] noncomputable def freshRun (events : List (ℝ≥0 × FwdEdge G))
    (init : V → FreshNodeState := freshInit) : V → FreshNodeState :=
  events.foldl (freshStep G) init

@[simp]
lemma freshRun_nil (init : V → FreshNodeState) : freshRun G [] init = init := rfl

@[simp]
lemma freshRun_cons (ev : ℝ≥0 × FwdEdge G) (rest : List (ℝ≥0 × FwdEdge G))
    (init : V → FreshNodeState) :
    freshRun G (ev :: rest) init = freshRun G rest (freshStep G init ev) := rfl

@[simp]
lemma freshRun_append (l₁ l₂ : List (ℝ≥0 × FwdEdge G)) (init : V → FreshNodeState) :
    freshRun G (l₁ ++ l₂) init = freshRun G l₂ (freshRun G l₁ init) :=
  List.foldl_append

private lemma ite_update_apply_self {α : Type*} (c : Prop) [Decidable c]
    (f : V → α) (v : V) (val : α) :
    (if c then Function.update f v val else f) v = if c then val else f v := by
  split_ifs <;> simp

private lemma ite_update_apply_ne {α : Type*} (c : Prop) [Decidable c]
    (f : V → α) (v : V) (val : α) {w : V} (hw : w ≠ v) :
    (if c then Function.update f v val else f) w = f w := by
  split_ifs <;> simp [Function.update_of_ne hw]

private lemma freshStep_congr_of_gt (c : ℝ) (ev : ℝ≥0 × FwdEdge G) (hτ : c < (ev.1 : ℝ))
    {stA stB : V → FreshNodeState}
    (hiff : ∀ v, (c < (stA v).1 ↔ c < (stB v).1))
    (heq : ∀ v, c < (stA v).1 → stA v = stB v) :
    (∀ v, (c < (freshStep G stA ev v).1 ↔ c < (freshStep G stB ev v).1)) ∧
      (∀ v, c < (freshStep G stA ev v).1 → freshStep G stA ev v = freshStep G stB ev v) := by
  rcases ev with ⟨τ, e⟩
  refine fwdEdge_cases G (P := fun e ↦
    (∀ v, (c < (freshStep G stA (τ, e) v).1 ↔ c < (freshStep G stB (τ, e) v).1)) ∧
      (∀ v, c < (freshStep G stA (τ, e) v).1 →
        freshStep G stA (τ, e) v = freshStep G stB (τ, e) v)) ?_ ?_ e
  · intro v
    simp only [freshStep_fromSource]
    have hv_same :
        (c < (if (stA v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stA v).1 ↔
          c < (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v).1) ∧
        (c < (if (stA v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stA v).1 →
          (if (stA v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stA v) =
            (if (stB v).1 < (τ : ℝ) then ((τ : ℝ), 1) else stB v)) := by
      by_cases hcA : c < (stA v).1
      · have hv := heq v hcA
        rw [hv]
        exact ⟨Iff.rfl, fun _ ↦ rfl⟩
      · have hcB : ¬ c < (stB v).1 := fun h ↦ hcA ((hiff v).mpr h)
        have hltA : (stA v).1 < (τ : ℝ) := lt_of_le_of_lt (not_lt.mp hcA) hτ
        have hltB : (stB v).1 < (τ : ℝ) := lt_of_le_of_lt (not_lt.mp hcB) hτ
        rw [ite_eq_left hltA, ite_eq_left hltB]
        exact ⟨Iff.rfl, fun _ ↦ rfl⟩
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self, ite_update_apply_self]
        exact hv_same.1
      · rw [ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]
        exact hiff w
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self] at hw ⊢
        rw [ite_update_apply_self]
        exact hv_same.2 hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]
        exact heq w hw
  · intro u v hxy
    simp only [freshStep_internal]
    have hsame_v :
        (c < (if (stA v).1 < (stA u).1 then ((stA u).1, (stA u).2 + 1) else stA v).1 ↔
          c < (if (stB v).1 < (stB u).1 then ((stB u).1, (stB u).2 + 1) else stB v).1) ∧
        (c < (if (stA v).1 < (stA u).1 then ((stA u).1, (stA u).2 + 1) else stA v).1 →
          (if (stA v).1 < (stA u).1 then ((stA u).1, (stA u).2 + 1) else stA v) =
            (if (stB v).1 < (stB u).1 then ((stB u).1, (stB u).2 + 1) else stB v)) := by
      by_cases hcu : c < (stA u).1
      · have hcBu : c < (stB u).1 := (hiff u).mp hcu
        have hu : stA u = stB u := heq u hcu
        by_cases hcv : c < (stA v).1
        · have hv : stA v = stB v := heq v hcv
          rw [hu, hv]
          exact ⟨Iff.rfl, fun _ ↦ rfl⟩
        · have hcBv : ¬ c < (stB v).1 := fun h ↦ hcv ((hiff v).mpr h)
          have hA : (stA v).1 < (stA u).1 := (not_lt.mp hcv).trans_lt hcu
          have hB : (stB v).1 < (stB u).1 := (not_lt.mp hcBv).trans_lt hcBu
          rw [ite_eq_left hA, ite_eq_left hB, hu]
          exact ⟨Iff.rfl, fun _ ↦ rfl⟩
      · have hcBu : ¬ c < (stB u).1 := fun h ↦ hcu ((hiff u).mpr h)
        by_cases hcv : c < (stA v).1
        · have hcBv : c < (stB v).1 := (hiff v).mp hcv
          have hnA : ¬ (stA v).1 < (stA u).1 := fun h ↦ hcu (hcv.trans h)
          have hnB : ¬ (stB v).1 < (stB u).1 := fun h ↦ hcBu (hcBv.trans h)
          rw [ite_eq_right hnA, ite_eq_right hnB]
          exact ⟨⟨fun _ ↦ hcBv, fun _ ↦ hcv⟩, fun h ↦ heq v h⟩
        · have hcBv : ¬ c < (stB v).1 := fun h ↦ hcv ((hiff v).mpr h)
          have hn_left : ¬ c < (if (stA v).1 < (stA u).1 then
              ((stA u).1, (stA u).2 + 1) else stA v).1 := by
            split_ifs <;> assumption
          have hn_right : ¬ c < (if (stB v).1 < (stB u).1 then
              ((stB u).1, (stB u).2 + 1) else stB v).1 := by
            split_ifs <;> assumption
          exact ⟨⟨fun h ↦ False.elim (hn_left h), fun h ↦ False.elim (hn_right h)⟩,
            fun h ↦ False.elim (hn_left h)⟩
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self, ite_update_apply_self]
        exact hsame_v.1
      · rw [ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]
        exact hiff w
    · by_cases hwv : w = v
      · subst hwv
        rw [ite_update_apply_self] at hw ⊢
        rw [ite_update_apply_self]
        exact hsame_v.2 hw
      · rw [ite_update_apply_ne _ _ _ _ hwv] at hw ⊢
        rw [ite_update_apply_ne _ _ _ _ hwv]
        exact heq w hw

/-- Reset-invariance lemma on `(a, b]`: if every event in `l₂` has timestamp strictly exceeding
`c` (`∀ ev ∈ l₂, c < (ev.1 : ℝ)`) and `stA`, `stB` agree on all vertices whose timestamps exceed
`c`, then after running `l₂`, `stA` and `stB` still agree on all vertices whose timestamps exceed
`c`. -/
theorem freshRun_congr_of_gt (c : ℝ) (l₂ : List (ℝ≥0 × FwdEdge G))
    (hl₂ : ∀ ev ∈ l₂, c < (ev.1 : ℝ)) :
    ∀ (stA stB : V → FreshNodeState),
      (∀ v, (c < (stA v).1 ↔ c < (stB v).1)) →
      (∀ v, c < (stA v).1 → stA v = stB v) →
      (∀ v, (c < (freshRun G l₂ stA v).1 ↔ c < (freshRun G l₂ stB v).1)) ∧
        (∀ v, c < (freshRun G l₂ stA v).1 → freshRun G l₂ stA v = freshRun G l₂ stB v) := by
  induction l₂ with
  | nil =>
    intro stA stB hiff heq
    exact ⟨hiff, heq⟩
  | cons ev rest ih =>
    intro stA stB hiff heq
    have hstep := freshStep_congr_of_gt G c ev (hl₂ ev (by simp)) hiff heq
    exact ih (fun e he ↦ hl₂ e (by simp [he])) (freshStep G stA ev) (freshStep G stB ev)
      hstep.1 hstep.2

theorem freshStep_ts_nonneg (st : V → FreshNodeState) (ev : ℝ≥0 × FwdEdge G)
    (hst : ∀ v, 0 ≤ (st v).1) :
    ∀ v, 0 ≤ (freshStep G st ev v).1 := by
  rcases ev with ⟨τ, e⟩
  refine fwdEdge_cases G (P := fun e ↦ ∀ w, 0 ≤ (freshStep G st (τ, e) w).1) ?_ ?_ e
  · intro v w
    rw [freshStep_fromSource]
    by_cases hw : w = v
    · subst hw; rw [ite_update_apply_self]; split_ifs <;> [exact τ.coe_nonneg; exact hst w]
    · rw [ite_update_apply_ne _ _ _ _ hw]; exact hst w
  · intro u v hxy w
    rw [freshStep_internal]
    by_cases hw : w = v
    · subst hw; rw [ite_update_apply_self]; split_ifs <;> [exact hst u; exact hst w]
    · rw [ite_update_apply_ne _ _ _ _ hw]; exact hst w

theorem freshRun_ts_nonneg (l : List (ℝ≥0 × FwdEdge G)) (init : V → FreshNodeState)
    (hinit : ∀ v, 0 ≤ (init v).1) :
    ∀ v, 0 ≤ (freshRun G l init v).1 := by
  induction l generalizing init with
  | nil => exact hinit
  | cons ev rest ih => exact ih (freshStep G init ev) (freshStep_ts_nonneg G init ev hinit)

theorem freshStep_ts_le_max (st : V → FreshNodeState) (ev : ℝ≥0 × FwdEdge G) (B : ℝ)
    (hst : ∀ v, (st v).1 ≤ B) (hev : (ev.1 : ℝ) ≤ B) :
    ∀ v, (freshStep G st ev v).1 ≤ B := by
  rcases ev with ⟨τ, e⟩
  refine fwdEdge_cases G (P := fun e ↦ ∀ w, (freshStep G st (τ, e) w).1 ≤ B) ?_ ?_ e
  · intro v w
    rw [freshStep_fromSource]
    by_cases hw : w = v
    · subst hw; rw [ite_update_apply_self]; split_ifs <;> [exact hev; exact hst w]
    · rw [ite_update_apply_ne _ _ _ _ hw]; exact hst w
  · intro u v hxy w
    rw [freshStep_internal]
    by_cases hw : w = v
    · subst hw; rw [ite_update_apply_self]; split_ifs <;> [exact hst u; exact hst w]
    · rw [ite_update_apply_ne _ _ _ _ hw]; exact hst w

theorem freshRun_ts_le_max (l : List (ℝ≥0 × FwdEdge G)) (init : V → FreshNodeState) (B : ℝ)
    (hinit : ∀ v, (init v).1 ≤ B) (hl : ∀ ev ∈ l, (ev.1 : ℝ) ≤ B) :
    ∀ v, (freshRun G l init v).1 ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons ev rest ih =>
    exact ih (freshStep G init ev)
      (freshStep_ts_le_max G init ev B hinit (hl ev (by simp)))
      (fun e he ↦ hl e (by simp [he]))

theorem freshRun_map_time (φ : ℝ≥0 → ℝ≥0) (hφ0 : φ 0 = 0) (hφ : StrictMono φ) :
    ∀ (l : List (ℝ≥0 × FwdEdge G)) (stA stB : V → FreshNodeState),
      (∀ v, (stA v).2 = (stB v).2) →
      (∀ v, (stA v).1 = 0 ↔ (stB v).1 = 0) →
      (∀ u v, (stA u).1 < (stA v).1 ↔ (stB u).1 < (stB v).1) →
      (∀ v (τ : ℝ≥0), (stA v).1 < (τ : ℝ) ↔ (stB v).1 < (φ τ : ℝ)) →
      (∀ v (τ : ℝ≥0), (τ : ℝ) < (stA v).1 ↔ (φ τ : ℝ) < (stB v).1) →
      (∀ v, (freshRun G (l.map fun p ↦ (φ p.1, p.2)) stB v).2 = (freshRun G l stA v).2) ∧
        (∀ v, (freshRun G (l.map fun p ↦ (φ p.1, p.2)) stB v).1 = 0 ↔
          (freshRun G l stA v).1 = 0) := by
  have h0_iff : ∀ τ : ℝ≥0, (τ : ℝ) = 0 ↔ (φ τ : ℝ) = 0 := by
    intro τ
    rw [NNReal.coe_eq_zero, NNReal.coe_eq_zero]
    nth_rw 2 [← hφ0]
    exact hφ.injective.eq_iff.symm
  intro l
  induction l with
  | nil =>
    intro stA stB h2 h0 _ _ _
    exact ⟨fun v ↦ (h2 v).symm, fun v ↦ (h0 v).symm⟩
  | cons ev rest ih =>
    intro stA stB h2 h0 hlt hτ1 hτ2
    rcases ev with ⟨τ₀, ⟨⟨x, y⟩, hxy⟩⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        let e : FwdEdge G := ⟨(none, some v), hxy⟩
        have he : e = FwdEdge.fromSource G v := rfl
        simp only [List.map_cons, freshRun_cons]
        change (∀ w, (freshRun G (rest.map fun p ↦ (φ p.1, p.2))
            (freshStep G stB (φ τ₀, e)) w).2 =
            (freshRun G rest (freshStep G stA (τ₀, e)) w).2) ∧
          (∀ w, (freshRun G (rest.map fun p ↦ (φ p.1, p.2))
              (freshStep G stB (φ τ₀, e)) w).1 = 0 ↔
            (freshRun G rest (freshStep G stA (τ₀, e)) w).1 = 0)
        rw [he, freshStep_fromSource, freshStep_fromSource]
        have hcond : (stA v).1 < (τ₀ : ℝ) ↔ (stB v).1 < (φ τ₀ : ℝ) := hτ1 v τ₀
        refine ih _ _ ?_ ?_ ?_ ?_ ?_
        · intro w
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact h2 w
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact h2 w
        · intro w
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact h0_iff τ₀
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact h0 w
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact h0 w
        · intro u w
          by_cases huv : u = v <;> by_cases hwv : w = v
          · subst huv; subst hwv; simp
          · subst huv
            rw [ite_update_apply_self, ite_update_apply_self,
              ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]
            by_cases hA : (stA u).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hτ2 w τ₀
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hlt u w
          · subst hwv
            rw [ite_update_apply_ne _ _ _ _ huv, ite_update_apply_ne _ _ _ _ huv,
              ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hτ1 u τ₀
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hlt u w
          · rw [ite_update_apply_ne _ _ _ _ huv, ite_update_apply_ne _ _ _ _ huv,
              ite_update_apply_ne _ _ _ _ hwv, ite_update_apply_ne _ _ _ _ hwv]
            exact hlt u w
        · intro w τ
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact_mod_cast hφ.lt_iff_lt.symm
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hτ1 w τ
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact hτ1 w τ
        · intro w τ
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (τ₀ : ℝ)
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact_mod_cast hφ.lt_iff_lt.symm
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hτ2 w τ
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact hτ2 w τ
    | some u =>
      cases y with
      | none => exact False.elim hxy
      | some v =>
        change G.Adj u v at hxy
        let e : FwdEdge G := ⟨(some u, some v), hxy⟩
        have he : e = FwdEdge.internal hxy := rfl
        simp only [List.map_cons, freshRun_cons]
        change (∀ w, (freshRun G (rest.map fun p ↦ (φ p.1, p.2))
            (freshStep G stB (φ τ₀, e)) w).2 =
            (freshRun G rest (freshStep G stA (τ₀, e)) w).2) ∧
          (∀ w, (freshRun G (rest.map fun p ↦ (φ p.1, p.2))
              (freshStep G stB (φ τ₀, e)) w).1 = 0 ↔
            (freshRun G rest (freshStep G stA (τ₀, e)) w).1 = 0)
        rw [he, freshStep_internal, freshStep_internal]
        have hcond : (stA v).1 < (stA u).1 ↔ (stB v).1 < (stB u).1 := hlt v u
        refine ih _ _ ?_ ?_ ?_ ?_ ?_
        · intro w
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact congrArg (· + 1) (h2 u)
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact h2 w
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact h2 w
        · intro w
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact h0 u
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact h0 w
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact h0 w
        · intro a b
          by_cases hav : a = v <;> by_cases hbv : b = v
          · subst hav; subst hbv; simp
          · subst hav
            rw [ite_update_apply_self, ite_update_apply_self,
              ite_update_apply_ne _ _ _ _ hbv, ite_update_apply_ne _ _ _ _ hbv]
            by_cases hA : (stA a).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hlt u b
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hlt a b
          · subst hbv
            rw [ite_update_apply_ne _ _ _ _ hav, ite_update_apply_ne _ _ _ _ hav,
              ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA b).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hlt a u
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hlt a b
          · rw [ite_update_apply_ne _ _ _ _ hav, ite_update_apply_ne _ _ _ _ hav,
              ite_update_apply_ne _ _ _ _ hbv, ite_update_apply_ne _ _ _ _ hbv]
            exact hlt a b
        · intro w τ
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hτ1 u τ
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hτ1 w τ
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact hτ1 w τ
        · intro w τ
          by_cases hw : w = v
          · subst hw
            rw [ite_update_apply_self, ite_update_apply_self]
            by_cases hA : (stA w).1 < (stA u).1
            · rw [ite_eq_left hA, ite_eq_left (hcond.mp hA)]; exact hτ2 u τ
            · rw [ite_eq_right hA, ite_eq_right (fun h ↦ hA (hcond.mpr h))]; exact hτ2 w τ
          · rw [ite_update_apply_ne _ _ _ _ hw, ite_update_apply_ne _ _ _ _ hw]
            exact hτ2 w τ

theorem freshRun_map_time_freshInit (φ : ℝ≥0 → ℝ≥0) (hφ0 : φ 0 = 0) (hφ : StrictMono φ)
    (l : List (ℝ≥0 × FwdEdge G)) :
    (∀ v, (freshRun G (l.map fun p ↦ (φ p.1, p.2)) freshInit v).2 =
        (freshRun G l freshInit v).2) ∧
      (∀ v, (freshRun G (l.map fun p ↦ (φ p.1, p.2)) freshInit v).1 = 0 ↔
        (freshRun G l freshInit v).1 = 0) := by
  refine freshRun_map_time G φ hφ0 hφ l freshInit freshInit (fun _ ↦ rfl) (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ τ ↦ ?_) (fun _ τ ↦ ?_)
  · simp only [freshInit, NNReal.coe_pos]
    nth_rw 2 [← hφ0]
    exact hφ.lt_iff_lt.symm
  · simp [freshInit, not_lt.mpr τ.coe_nonneg, not_lt.mpr (φ τ).coe_nonneg]

end ForwardDynamics

section StreamBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every `(τ, e)` extracted by `orderedTimedEventsOn G a b η` satisfies `a < τ ≤ b`. -/
theorem mem_orderedTimedEventsOn_Ioc (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0)
    {ev : ℝ≥0 × FwdEdge G} (hev : ev ∈ orderedTimedEventsOn G a b η) :
    a < ev.1 ∧ ev.1 ≤ b := by
  rw [orderedTimedEventsOn, List.Perm.mem_iff (List.mergeSort_perm _ _)] at hev
  rw [collectTimedEventsOn, List.mem_flatMap] at hev
  rcases hev with ⟨e, _, he'⟩
  rw [List.mem_map] at he'
  rcases he' with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  set μ := (η e).restrict (Ioc a b)
  have hlt_top : μ Set.univ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [htop] at hk
  have hk_le : (k + 1 : ℝ≥0∞) ≤ μ Set.univ := by
    have h1 : ((k + 1 : ℕ) : ℝ≥0) ≤ (μ Set.univ).toNNReal :=
      (Nat.cast_le.mpr hk).trans (Nat.floor_le zero_le)
    have h2 : (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ ((μ Set.univ).toNNReal : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr h1
    simpa [ENNReal.coe_toNNReal hlt_top.ne] using h2
  have hle_b : μ.occurrenceTime k ≤ (b : ℝ≥0∞) := by
    refine μ.occurrenceTime_le_of_le ?_
    have hsub : μ Set.univ ≤ μ (Iic b) := by
      rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_Iic,
        Set.univ_inter]
      exact measure_mono (Set.subset_inter Set.Ioc_subset_Iic_self Subset.rfl)
    exact hk_le.trans hsub
  have hfin : μ.occurrenceTime k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle_b
  have hcoe : ((μ.occurrenceTime k).toNNReal : ℝ≥0∞) = μ.occurrenceTime k :=
    ENNReal.coe_toNNReal hfin
  have hgt_a : (a : ℝ≥0∞) < μ.occurrenceTime k := by
    by_contra hle_a
    rw [not_lt] at hle_a
    have hiff := μ.occurrenceTime_le_iff_of_measure_Iic_ne_top k a
      ⟨a + 1, lt_add_one a, ne_top_of_le_ne_top hlt_top.ne (measure_mono (Set.subset_univ _))⟩
    have hzero : μ (Iic a) = 0 := by
      have hempty : Iic a ∩ Ioc a b = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx2.1 hx1)
      rw [Measure.restrict_apply measurableSet_Iic, hempty, measure_empty]
    have hpos := (hiff.mp hle_a).trans hzero.le
    exact absurd hpos (by simp)
  exact ⟨ENNReal.coe_lt_coe.mp (hcoe.symm ▸ hgt_a),
    ENNReal.coe_le_coe.mp (hcoe.symm ▸ hle_b)⟩

theorem freshRun_orderedTimedEventsOn_ts_le [DecidableEq V] (a b : ℝ≥0)
    (η : FwdEdge G → Measure ℝ≥0) :
    ∀ v, (freshRun G (orderedTimedEventsOn G a b η) freshInit v).1 ≤ (b : ℝ) := by
  refine freshRun_ts_le_max G _ freshInit (b : ℝ) (fun _ ↦ b.coe_nonneg) fun ev hev ↦ ?_
  exact_mod_cast (mem_orderedTimedEventsOn_Ioc G a b η hev).2

end StreamBounds

end Papers.arxiv_2501_13086
