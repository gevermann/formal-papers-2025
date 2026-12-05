module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.Uniformization

import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.PointProcess.OccurrenceTime.Basic

/-!
# Channel-Order Measurability and the Finite-$\lambda_e$ Version-Counter Gossip Model

This module develops two components of `arXiv:2501.13086v1`:

1. **Order-invariant stream measurability (`measurable_comp_orderedChannelEventsOn_of_order`)**:
   any observable depending only on the chronological sequence of fired channels and the relative
   `0`-equality / `≤`-order of arrival timestamps in `orderedChannelEventsOn a b η` is measurable
   on `ι → Measure ℝ≥0`, yielding `measurable_comp_orderedChannelEventsOn_snd` as an immediate
   corollary.
2. **Finite-$\lambda_e$ source-update version-counter gossip model (Section II-A, lines 107--115)**:
   - `FiniteFwdChannel`, `finiteFwdRate`, `finiteFwdTotalRate`, `finiteFwdPoissonMeasure`.
   - `finiteStep`, `finiteRun`, `finiteQualityProb` (1-step source mutation) and
     `finiteQualityProbZeroStep` (0-step direct source mutation), together with Poisson power-series
     uniformization `finiteQualityProb_eq_tsum_poisson`.
   - Exact $m = 4$ uniformization coefficient computation on $K_2$ at $\lambda = 1, \lambda_e = 1$:
     `finiteDiscreteQualityCoeff_K2_four` gives $\frac{1647}{4096} M_0(1)(s) +
     \frac{241}{2048} M_0(2)(s)$ (vs. $\frac{1643}{4096} M_0(1)(s) + \frac{243}{2048} M_0(2)(s)$
     in $G'$), demonstrating a genuine finite-$\lambda_e$ mismatch under both 1-step and 0-step
     conventions.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Generic Order-Invariant Stream Measurability -/

section GenericStreamOrderMeasurability

private lemma measurable_measure_restrict_Ioc (a b : ℝ≥0) :
    Measurable fun μ : Measure ℝ≥0 ↦ μ.restrict (Ioc a b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simpa [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter measurableSet_Ioc)

private lemma measurable_natFloor_nnreal : Measurable (Nat.floor : ℝ≥0 → ℕ) := by
  refine measurable_to_countable' fun n ↦ ?_
  have hpre : ((Nat.floor : ℝ≥0 → ℕ) ⁻¹' {n}) =
      (Set.Ico (n : ℝ≥0) ((n : ℝ≥0) + 1) : Set ℝ≥0) := by
    ext x
    change ⌊x⌋₊ = n ↔ (n : ℝ≥0) ≤ x ∧ x < (n : ℝ≥0) + 1
    exact Nat.floor_eq_iff zero_le
  rw [hpre]
  exact measurableSet_Ico

private lemma list_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private lemma list_map_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap fun a ↦ (f a).map g := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, ih]

private noncomputable def channelPairsOfCounts {ι : Type*} [Fintype ι] (N : ι → ℕ) :
    List (ι × ℕ) :=
  (Finset.univ : Finset ι).toList.flatMap fun e ↦
    (List.range (N e)).map fun k ↦ (e, k)

private lemma list_getElem_fst_eq_of_eq_map {α β : Type*} {l : List (ℝ≥0 × α)} {s : List β}
    {g : β → ℝ≥0 × α} (h : l = s.map g) (k : Fin l.length) (hk : k.1 < s.length) :
    (l[k]).1 = (g (s[k.1]'hk)).1 := by
  subst h
  simp

private noncomputable def chanCount {ι : Type*} (a b : ℝ≥0) (η : ι → Measure ℝ≥0) (e : ι) : ℕ :=
  ⌊(((η e).restrict (Ioc a b)) Set.univ).toNNReal⌋₊

private lemma measurable_chanCount {ι : Type*} (a b : ℝ≥0) (e : ι) :
    Measurable fun η : ι → Measure ℝ≥0 ↦ chanCount a b η e :=
  measurable_natFloor_nnreal.comp
    (ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_coe MeasurableSet.univ).comp
        ((measurable_measure_restrict_Ioc a b).comp (measurable_pi_apply e))))

private noncomputable def chanTimeAt {ι : Type*} (a b : ℝ≥0) (η : ι → Measure ℝ≥0)
    (p : ι × ℕ) : ℝ≥0 :=
  (((η p.1).restrict (Ioc a b)).occurrenceTime p.2).toNNReal

private lemma measurable_chanTimeAt {ι : Type*} (a b : ℝ≥0) (p : ι × ℕ) :
    Measurable fun η : ι → Measure ℝ≥0 ↦ chanTimeAt a b η p :=
  ENNReal.measurable_toNNReal.comp
    ((Measure.measurable_occurrenceTime p.2).comp
      ((measurable_measure_restrict_Ioc a b).comp (measurable_pi_apply p.1)))

private abbrev ChannelOrderIdx (ι : Type*) [Fintype ι] : Type _ :=
  Σ (N : ι → ℕ),
    (Fin (channelPairsOfCounts N).length → Bool) ×
    (Fin (channelPairsOfCounts N).length → Fin (channelPairsOfCounts N).length → Bool)

private noncomputable def channelOrderCell {ι : Type*} [Fintype ι] (a b : ℝ≥0)
    (c : ChannelOrderIdx ι) : Set (ι → Measure ℝ≥0) :=
  let ⟨N, z, cmp⟩ := c
  {η | (∀ e, chanCount a b η e = N e) ∧
    (∀ idx : Fin (channelPairsOfCounts N).length,
      decide (chanTimeAt a b η (channelPairsOfCounts N)[idx] = 0) = z idx) ∧
    ∀ idx₁ idx₂ : Fin (channelPairsOfCounts N).length,
      decide (chanTimeAt a b η (channelPairsOfCounts N)[idx₁] ≤
        chanTimeAt a b η (channelPairsOfCounts N)[idx₂]) = cmp idx₁ idx₂}

private lemma measurableSet_channelOrderCell {ι : Type*} [Fintype ι] (a b : ℝ≥0)
    (c : ChannelOrderIdx ι) : MeasurableSet (channelOrderCell a b c) := by
  classical
  rcases c with ⟨N, z, cmp⟩
  have h1 : MeasurableSet {η : ι → Measure ℝ≥0 | ∀ e, chanCount a b η e = N e} := by
    rw [show {η : ι → Measure ℝ≥0 | ∀ e, chanCount a b η e = N e} =
        ⋂ e : ι, {η : ι → Measure ℝ≥0 | chanCount a b η e = N e} from by ext η; simp]
    exact MeasurableSet.iInter fun e ↦
      (measurable_chanCount a b e) (MeasurableSingletonClass.measurableSet_singleton (N e))
  have h2 : MeasurableSet {η : ι → Measure ℝ≥0 |
      ∀ idx : Fin (channelPairsOfCounts N).length,
        decide (chanTimeAt a b η (channelPairsOfCounts N)[idx] = 0) = z idx} := by
    rw [show {η : ι → Measure ℝ≥0 | ∀ idx : Fin (channelPairsOfCounts N).length,
          decide (chanTimeAt a b η (channelPairsOfCounts N)[idx] = 0) = z idx} =
        ⋂ idx : Fin (channelPairsOfCounts N).length,
          {η : ι → Measure ℝ≥0 |
            decide (chanTimeAt a b η (channelPairsOfCounts N)[idx] = 0) = z idx} from by
      ext η; simp]
    refine MeasurableSet.iInter fun idx ↦ ?_
    have hz0 : MeasurableSet {η : ι → Measure ℝ≥0 |
        chanTimeAt a b η (channelPairsOfCounts N)[idx] = 0} :=
      (measurable_chanTimeAt a b _) (MeasurableSingletonClass.measurableSet_singleton 0)
    cases hzidx : z idx
    · convert hz0.compl using 1; ext η; simp
    · convert hz0 using 1; ext η; simp
  have h3 : MeasurableSet {η : ι → Measure ℝ≥0 |
      ∀ idx₁ idx₂ : Fin (channelPairsOfCounts N).length,
        decide (chanTimeAt a b η (channelPairsOfCounts N)[idx₁] ≤
          chanTimeAt a b η (channelPairsOfCounts N)[idx₂]) = cmp idx₁ idx₂} := by
    rw [show {η : ι → Measure ℝ≥0 |
          ∀ idx₁ idx₂ : Fin (channelPairsOfCounts N).length,
            decide (chanTimeAt a b η (channelPairsOfCounts N)[idx₁] ≤
              chanTimeAt a b η (channelPairsOfCounts N)[idx₂]) = cmp idx₁ idx₂} =
        ⋂ idx₁ : Fin (channelPairsOfCounts N).length,
          ⋂ idx₂ : Fin (channelPairsOfCounts N).length,
            {η : ι → Measure ℝ≥0 | decide (chanTimeAt a b η (channelPairsOfCounts N)[idx₁] ≤
              chanTimeAt a b η (channelPairsOfCounts N)[idx₂]) = cmp idx₁ idx₂} from by
      ext η; simp]
    refine MeasurableSet.iInter fun idx₁ ↦ MeasurableSet.iInter fun idx₂ ↦ ?_
    have hle : MeasurableSet {η : ι → Measure ℝ≥0 |
        chanTimeAt a b η (channelPairsOfCounts N)[idx₁] ≤
          chanTimeAt a b η (channelPairsOfCounts N)[idx₂]} :=
      measurableSet_le (measurable_chanTimeAt a b _) (measurable_chanTimeAt a b _)
    cases hcmp : cmp idx₁ idx₂
    · convert hle.compl using 1; ext η; simp
    · convert hle using 1; ext η; simp
  exact h1.inter (h2.inter h3)

private lemma iUnion_channelOrderCell {ι : Type*} [Fintype ι] (a b : ℝ≥0) :
    ⋃ c : ChannelOrderIdx ι, channelOrderCell a b c = Set.univ := by
  ext η
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨⟨chanCount a b η,
    fun idx ↦ decide (chanTimeAt a b η (channelPairsOfCounts (chanCount a b η))[idx] = 0),
    fun idx₁ idx₂ ↦ decide (chanTimeAt a b η (channelPairsOfCounts (chanCount a b η))[idx₁] ≤
      chanTimeAt a b η (channelPairsOfCounts (chanCount a b η))[idx₂])⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma orderedChannelEventsOn_eq_map_cell {ι : Type*} [Fintype ι] (a b : ℝ≥0)
    (N : ι → ℕ) (z : Fin (channelPairsOfCounts N).length → Bool)
    (cmp : Fin (channelPairsOfCounts N).length → Fin (channelPairsOfCounts N).length → Bool)
    {η : ι → Measure ℝ≥0} (hη : η ∈ channelOrderCell a b ⟨N, z, cmp⟩) :
    orderedChannelEventsOn a b η =
      ((List.finRange (channelPairsOfCounts N).length).mergeSort (fun x y ↦ cmp x y)).map
        fun idx ↦ (chanTimeAt a b η (channelPairsOfCounts N)[idx],
          (channelPairsOfCounts N)[idx].1) := by
  rcases hη with ⟨hN', _, hcmp'⟩
  have hcollect : collectChannelEventsOn a b η =
      (channelPairsOfCounts N).map fun p ↦ (chanTimeAt a b η p, p.1) := by
    rw [collectChannelEventsOn_def, channelPairsOfCounts, list_map_flatMap]
    congr 1; funext e; dsimp only
    rw [List.map_map,
      show ⌊(((η e).restrict (Ioc a b)) Set.univ).toNNReal⌋₊ = N e from hN' e]
    rfl
  have hfin : (channelPairsOfCounts N).map (fun p ↦ (chanTimeAt a b η p, p.1)) =
      (List.finRange (channelPairsOfCounts N).length).map
        fun idx ↦ (chanTimeAt a b η (channelPairsOfCounts N)[idx],
          (channelPairsOfCounts N)[idx].1) := by
    rw [list_map_finRange]
    apply List.ext_getElem
    · simp
    · intro k _ _; simp
  rw [orderedChannelEventsOn_def, hcollect, hfin]
  exact list_mergeSort_map (fun x y ↦ cmp x y) (fun p q ↦ decide (p.1 ≤ q.1))
    (fun idx ↦ (chanTimeAt a b η (channelPairsOfCounts N)[idx], (channelPairsOfCounts N)[idx].1))
    hcmp' _

/-- Any observable `f (orderedChannelEventsOn a b η)` that depends only on the sequence of fired
channels, which timestamps vanish, and the pairwise `≤`-order of timestamps is measurable on
`ι → Measure ℝ≥0`. -/
theorem measurable_comp_orderedChannelEventsOn_of_order {ι α : Type*} [Fintype ι]
    [MeasurableSpace α]
    (f : List (ℝ≥0 × ι) → α) (a b : ℝ≥0)
    (hinv : ∀ (l₁ l₂ : List (ℝ≥0 × ι)) (h : l₁.length = l₂.length),
      l₁.map Prod.snd = l₂.map Prod.snd →
      (∀ k : Fin l₁.length, decide (l₁[k].1 = 0) = decide (l₂[k.cast h].1 = 0)) →
      (∀ i j : Fin l₁.length,
        decide (l₁[i].1 ≤ l₁[j].1) = decide (l₂[i.cast h].1 ≤ l₂[j.cast h].1)) →
      f l₁ = f l₂) :
    Measurable fun η : ι → Measure ℝ≥0 ↦ f (orderedChannelEventsOn a b η) := by
  classical
  let cellVal : ChannelOrderIdx ι → α := fun c ↦
    if hne : (channelOrderCell a b c).Nonempty then f (orderedChannelEventsOn a b hne.some)
    else f []
  refine measurable_of_countable_cover (channelOrderCell a b) (measurableSet_channelOrderCell a b)
    (iUnion_channelOrderCell a b) _ (fun c _ ↦ cellVal c) (fun _ ↦ measurable_const)
    (fun c η hη ↦ ?_)
  rcases c with ⟨N, z, cmp⟩
  have hne : (channelOrderCell a b ⟨N, z, cmp⟩).Nonempty := ⟨η, hη⟩
  dsimp only [cellVal]
  rw [dite_eq_left hne]
  have hmem0 := hne.some_mem
  have h1 := orderedChannelEventsOn_eq_map_cell a b N z cmp hη
  have h2 := orderedChannelEventsOn_eq_map_cell a b N z cmp hmem0
  let sorted :=
    (List.finRange (channelPairsOfCounts N).length).mergeSort (fun x y ↦ cmp x y)
  have hlen1 : (orderedChannelEventsOn a b η).length = sorted.length := by
    rw [h1, List.length_map]
  have hlen2 : (orderedChannelEventsOn a b hne.some).length = sorted.length := by
    rw [h2, List.length_map]
  have hlen : (orderedChannelEventsOn a b η).length =
      (orderedChannelEventsOn a b hne.some).length := hlen1.trans hlen2.symm
  refine hinv _ _ hlen ?_ ?_ ?_
  · rw [h1, h2, List.map_map, List.map_map]
    simp [Function.comp_def]
  · intro k
    have hk : k.1 < sorted.length := hlen1 ▸ k.isLt
    have hfst1 := list_getElem_fst_eq_of_eq_map h1 k hk
    have hfst2 := list_getElem_fst_eq_of_eq_map h2 (k.cast hlen) hk
    dsimp only at hfst1 hfst2
    rw [hfst1, hfst2]
    exact (hη.2.1 _).trans (hmem0.2.1 _).symm
  · intro i j
    have hi : i.1 < sorted.length := hlen1 ▸ i.isLt
    have hj : j.1 < sorted.length := hlen1 ▸ j.isLt
    have hfst1i := list_getElem_fst_eq_of_eq_map h1 i hi
    have hfst1j := list_getElem_fst_eq_of_eq_map h1 j hj
    have hfst2i := list_getElem_fst_eq_of_eq_map h2 (i.cast hlen) hi
    have hfst2j := list_getElem_fst_eq_of_eq_map h2 (j.cast hlen) hj
    dsimp only at hfst1i hfst1j hfst2i hfst2j
    rw [hfst1i, hfst1j, hfst2i, hfst2j]
    exact (hη.2.2 _ _).trans (hmem0.2.2 _ _).symm

/-- Any function of the chronological sequence of fired channels
`(orderedChannelEventsOn a b η).map Prod.snd` is measurable on `ι → Measure ℝ≥0`. -/
theorem measurable_comp_orderedChannelEventsOn_snd {ι α : Type*} [Fintype ι]
    [MeasurableSpace α]
    (h : List ι → α) (a b : ℝ≥0) :
    Measurable fun η : ι → Measure ℝ≥0 ↦ h ((orderedChannelEventsOn a b η).map Prod.snd) :=
  measurable_comp_orderedChannelEventsOn_of_order (fun l ↦ h (l.map Prod.snd)) a b
    fun _ _ _ hsnd _ _ ↦ congrArg h hsnd

end GenericStreamOrderMeasurability

/-! ### 2. Finite-$\lambda_e$ Source-Update Version-Counter Gossip Model -/

section FiniteVersionModel

/-- Channels of the finite-$\lambda_e$ continuous-time gossip model (§II-A, lines 107--110):
`sourceUpdate` is the source version-increment process (rate $\lambda_e$), and `edge e` is a
forward transmission along `e : FwdEdge G` (rate `fwdEdgeRate G rate e`). -/
inductive FiniteFwdChannel {V : Type*} (G : SimpleGraph V) : Type _ where
  /-- Source version-increment Poisson channel (rate $\lambda_e$). -/
  | sourceUpdate : FiniteFwdChannel G
  /-- Forward gossip edge channel (rate `fwdEdgeRate G rate e`). -/
  | edge : FwdEdge G → FiniteFwdChannel G
  deriving DecidableEq

/-- Canonical equivalence between `FiniteFwdChannel G` and `Option (FwdEdge G)`. -/
@[expose] def FiniteFwdChannel.equivOption {V : Type*} (G : SimpleGraph V) :
    FiniteFwdChannel G ≃ Option (FwdEdge G) where
  toFun
    | .sourceUpdate => none
    | .edge e => some e
  invFun
    | none => .sourceUpdate
    | some e => .edge e
  left_inv c := by cases c <;> rfl
  right_inv o := by cases o <;> rfl

instance instFintypeFiniteFwdChannel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fintype (FiniteFwdChannel G) :=
  Fintype.ofEquiv _ (FiniteFwdChannel.equivOption G).symm

instance instNonemptyFiniteFwdChannel {V : Type*} (G : SimpleGraph V) :
    Nonempty (FiniteFwdChannel G) :=
  ⟨.sourceUpdate⟩

instance instMeasurableSpaceFiniteFwdChannel {V : Type*} (G : SimpleGraph V) :
    MeasurableSpace (FiniteFwdChannel G) := ⊤

instance instDiscreteMeasurableSpaceFiniteFwdChannel {V : Type*} (G : SimpleGraph V) :
    DiscreteMeasurableSpace (FiniteFwdChannel G) :=
  ⟨fun _ ↦ trivial⟩

section FiniteRatesAndMeasure

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Poisson arrival rate of a finite-$\lambda_e$ channel: $\lambda_e$ for `sourceUpdate`,
and `fwdEdgeRate G rate e` for `edge e`. -/
noncomputable def finiteFwdRate (rate rateE : ℝ) : FiniteFwdChannel G → ℝ
  | .sourceUpdate => rateE
  | .edge e => fwdEdgeRate G rate e

lemma finiteFwdRate_def (rate rateE : ℝ) :
    finiteFwdRate G rate rateE = fun c ↦
      match c with | .sourceUpdate => rateE | .edge e => fwdEdgeRate G rate e := (rfl)

@[simp, grind =]
lemma finiteFwdRate_sourceUpdate (rate rateE : ℝ) :
    finiteFwdRate G rate rateE .sourceUpdate = rateE := (rfl)

@[simp, grind =]
lemma finiteFwdRate_edge (rate rateE : ℝ) (e : FwdEdge G) :
    finiteFwdRate G rate rateE (.edge e) = fwdEdgeRate G rate e := (rfl)

theorem finiteFwdRate_pos {rate rateE : ℝ} (hrate : 0 < rate) (hrateE : 0 < rateE)
    (c : FiniteFwdChannel G) : 0 < finiteFwdRate G rate rateE c := by
  cases c with
  | sourceUpdate => exact hrateE
  | edge e => exact fwdEdgeRate_pos G hrate e

/-- Total arrival rate in the finite-$\lambda_e$ gossip model:
$\lambda_e + \sum_{e \in E_{\mathrm{fwd}}} \lambda_e$. -/
noncomputable def finiteFwdTotalRate (rate rateE : ℝ) : ℝ :=
  ∑ c : FiniteFwdChannel G, finiteFwdRate G rate rateE c

lemma finiteFwdTotalRate_def (rate rateE : ℝ) :
    finiteFwdTotalRate G rate rateE =
      ∑ c : FiniteFwdChannel G, finiteFwdRate G rate rateE c := (rfl)

theorem finiteFwdTotalRate_eq (rate rateE : ℝ) :
    finiteFwdTotalRate G rate rateE = rateE + fwdTotalRate G rate := by
  rw [finiteFwdTotalRate_def]
  rw [Fintype.sum_equiv (FiniteFwdChannel.equivOption G) _
    (fun o ↦ match o with | none => rateE | some e => fwdEdgeRate G rate e)
    (fun c ↦ by cases c <;> rfl)]
  rw [Fintype.sum_option]
  simp [fwdTotalRate_def]

theorem finiteFwdTotalRate_pos {rate rateE : ℝ} (hrate : 0 < rate) (hrateE : 0 < rateE) :
    0 < finiteFwdTotalRate G rate rateE :=
  Finset.sum_pos (fun c _ ↦ finiteFwdRate_pos G hrate hrateE c)
    ⟨.sourceUpdate, Finset.mem_univ _⟩

/-- Genuine continuous-time Poisson point-process product measure for the finite-$\lambda_e$
gossip model of Section II-A. -/
noncomputable def finiteFwdPoissonMeasure (rate rateE : ℝ) :
    Measure (FiniteFwdChannel G → Measure ℝ≥0) :=
  poissonPiMeasure (finiteFwdRate G rate rateE)

lemma finiteFwdPoissonMeasure_def (rate rateE : ℝ) :
    finiteFwdPoissonMeasure G rate rateE = poissonPiMeasure (finiteFwdRate G rate rateE) := (rfl)

instance instIsProbabilityMeasureFiniteFwdPoisson (rate rateE : ℝ) :
    IsProbabilityMeasure (finiteFwdPoissonMeasure G rate rateE) := by
  rw [finiteFwdPoissonMeasure_def]
  infer_instance

end FiniteRatesAndMeasure

/-- Discrete version/hop state of the finite-$\lambda_e$ gossip model:
the source's current version counter `srcVer : ℕ` together with each node's stored
`Option (ℕ × ℕ)` (`none` if no packet received, `some (version, hopCount)` otherwise). -/
abbrev FiniteState (V : Type*) := ℕ × (V → Option (ℕ × ℕ))

/-- Initial state at $t = 0$: source holds version `0` and no node has received a packet. -/
@[expose] def finiteInit (V : Type*) : FiniteState V :=
  (0, fun _ ↦ none)

section FiniteDynamics

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- One deterministic version/hop transition step along channel `c : FiniteFwdChannel G`
(Section II-A, lines 108--114). -/
@[expose] def finiteStep (st : FiniteState V) (c : FiniteFwdChannel G) : FiniteState V :=
  match c with
  | .sourceUpdate => (st.1 + 1, st.2)
  | .edge e =>
    match e.val with
    | (none, some v) =>
      let accept := match st.2 v with | none => true | some (ver, _) => decide (ver < st.1)
      if accept then (st.1, Function.update st.2 v (some (st.1, 1))) else st
    | (some u, some v) =>
      match st.2 u with
      | none => st
      | some (verU, hopU) =>
        let accept := match st.2 v with | none => true | some (verV, _) => decide (verV < verU)
        if accept then (st.1, Function.update st.2 v (some (verU, hopU + 1))) else st
    | _ => st

/-- Multi-step execution of the finite-$\lambda_e$ version-counter model over a channel sequence. -/
@[expose] def finiteRun (cs : List (FiniteFwdChannel G)) (st : FiniteState V) : FiniteState V :=
  cs.foldl (fun s c ↦ finiteStep G s c) st

@[simp]
lemma finiteRun_nil (st : FiniteState V) : finiteRun G [] st = st := rfl

@[simp]
lemma finiteRun_cons (c : FiniteFwdChannel G) (cs : List (FiniteFwdChannel G))
    (st : FiniteState V) :
    finiteRun G (c :: cs) st = finiteRun G cs (finiteStep G st c) := rfl

end FiniteDynamics

section FiniteQuality

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} [NeZero k]

/-- Conditional quality probability in the finite-$\lambda_e$ model given hop-offset `hopOffset`:
`1` for 1-step direct source mutation (`M.qualityDist 0 hop`), `0` for 0-step direct source
mutation (`M.qualityDist 0 (hop - 1)`). -/
noncomputable def finiteQualityEval (M : QualityChain k) (hopOffset : ℕ)
    (state : Option (ℕ × ℕ)) (q : Option (Fin k)) : ℝ :=
  match q, state with
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some s, some (_, hop) =>
    if hopOffset = 0 then M.qualityDist 0 (hop - 1) s else M.qualityDist 0 hop s

lemma finiteQualityEval_def (M : QualityChain k) (hopOffset : ℕ)
    (state : Option (ℕ × ℕ)) (q : Option (Fin k)) :
    finiteQualityEval M hopOffset state q =
      match q, state with
      | none, none => 1
      | none, some _ => 0
      | some _, none => 0
      | some s, some (_, hop) =>
        if hopOffset = 0 then M.qualityDist 0 (hop - 1) s else M.qualityDist 0 hop s := (rfl)

theorem finiteQualityEval_abs_le_one (M : QualityChain k) (hopOffset : ℕ)
    (state : Option (ℕ × ℕ)) (q : Option (Fin k)) :
    |finiteQualityEval M hopOffset state q| ≤ 1 := by
  rw [finiteQualityEval_def]
  cases q with
  | none =>
    cases state with
    | none => norm_num
    | some _ => norm_num
  | some s =>
    cases state with
    | none => norm_num
    | some p =>
      split_ifs
      · rw [abs_of_nonneg (M.qualityDist_nonneg 0 (p.2 - 1) s)]
        exact M.qualityDist_le_one 0 (p.2 - 1) s
      · rw [abs_of_nonneg (M.qualityDist_nonneg 0 p.2 s)]
        exact M.qualityDist_le_one 0 p.2 s

/-- Marginal quality probability at node `i` at time `t` in the finite-$\lambda_e$ continuous-time
gossip model (1-step direct source mutation). -/
noncomputable def finiteQualityProb (rate rateE : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) : ℝ :=
  ∫ η : FiniteFwdChannel G → Measure ℝ≥0,
    finiteQualityEval M 1 ((finiteRun G ((orderedChannelEventsOn 0 t η).map Prod.snd)
      (finiteInit V)).2 i) q ∂(finiteFwdPoissonMeasure G rate rateE)

lemma finiteQualityProb_def (rate rateE : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    finiteQualityProb G rate rateE M i t q =
      ∫ η : FiniteFwdChannel G → Measure ℝ≥0,
        finiteQualityEval M 1 ((finiteRun G ((orderedChannelEventsOn 0 t η).map Prod.snd)
          (finiteInit V)).2 i) q ∂(finiteFwdPoissonMeasure G rate rateE) := (rfl)

/-- Marginal quality probability at node `i` at time `t` in the finite-$\lambda_e$ continuous-time
gossip model under 0-step direct source mutation (`M_0(hop - 1)`). -/
noncomputable def finiteQualityProbZeroStep (rate rateE : ℝ) (M : QualityChain k) (i : V)
    (t : ℝ≥0) (q : Option (Fin k)) : ℝ :=
  ∫ η : FiniteFwdChannel G → Measure ℝ≥0,
    finiteQualityEval M 0 ((finiteRun G ((orderedChannelEventsOn 0 t η).map Prod.snd)
      (finiteInit V)).2 i) q ∂(finiteFwdPoissonMeasure G rate rateE)

lemma finiteQualityProbZeroStep_def (rate rateE : ℝ) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    finiteQualityProbZeroStep G rate rateE M i t q =
      ∫ η : FiniteFwdChannel G → Measure ℝ≥0,
        finiteQualityEval M 0 ((finiteRun G ((orderedChannelEventsOn 0 t η).map Prod.snd)
          (finiteInit V)).2 i) q ∂(finiteFwdPoissonMeasure G rate rateE) := (rfl)

/-- Uniformized $m$-jump coefficient in the finite-$\lambda_e$ model for quality state `q` at
node `i` with hop-offset `hopOffset`. -/
noncomputable def finiteDiscreteQualityCoeff (rate rateE : ℝ) (M : QualityChain k)
    (hopOffset : ℕ) (i : V) (q : Option (Fin k)) (m : ℕ) : ℝ :=
  discreteJumpCoeff (finiteFwdRate G rate rateE)
    (fun l ↦ finiteQualityEval M hopOffset
      ((finiteRun G (l.map Prod.snd) (finiteInit V)).2 i) q) m

lemma finiteDiscreteQualityCoeff_def (rate rateE : ℝ) (M : QualityChain k)
    (hopOffset : ℕ) (i : V) (q : Option (Fin k)) (m : ℕ) :
    finiteDiscreteQualityCoeff G rate rateE M hopOffset i q m =
      discreteJumpCoeff (finiteFwdRate G rate rateE)
        (fun l ↦ finiteQualityEval M hopOffset
          ((finiteRun G (l.map Prod.snd) (finiteInit V)).2 i) q) m := (rfl)

theorem finiteQualityProb_eq_tsum_poisson {rate rateE : ℝ} (hrate : 0 < rate)
    (hrateE : 0 < rateE) (M : QualityChain k) (i : V) (t : ℝ≥0) (q : Option (Fin k)) :
    finiteQualityProb G rate rateE M i t q =
      ∑' m : ℕ,
        Real.exp (-(finiteFwdTotalRate G rate rateE * (t : ℝ))) *
          ((finiteFwdTotalRate G rate rateE * (t : ℝ)) ^ m / (m.factorial : ℝ)) *
          finiteDiscreteQualityCoeff G rate rateE M 1 i q m := by
  let f : List (ℝ≥0 × FiniteFwdChannel G) → ℝ := fun l ↦
    finiteQualityEval M 1 ((finiteRun G (l.map Prod.snd) (finiteInit V)).2 i) q
  have hf_bound : ∀ l, |f l| ≤ 1 := fun l ↦ finiteQualityEval_abs_le_one M 1 _ q
  have hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l := by
    intro gtime _ _ l
    simp only [f, List.map_map, Function.comp_def]
  have hf_meas : ∀ s : ℝ≥0,
      Measurable fun η : FiniteFwdChannel G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η) :=
    fun s ↦ measurable_comp_orderedChannelEventsOn_snd
      (fun cs ↦ finiteQualityEval M 1 ((finiteRun G cs (finiteInit V)).2 i) q) 0 s
  have hmain := integral_orderedChannelEventsOn_poissonPiMeasure
    (finiteFwdRate G rate rateE) (finiteFwdRate_pos G hrate hrateE) f 1
    hf_bound hf_scale hf_meas t
  rw [finiteQualityProb_def, finiteFwdPoissonMeasure_def]
  have hcoeff : ∀ m : ℕ,
      discreteJumpCoeff (finiteFwdRate G rate rateE) f m =
        finiteDiscreteQualityCoeff G rate rateE M 1 i q m := fun _ ↦ rfl
  simp_rw [← finiteFwdTotalRate_def, hcoeff] at hmain
  exact hmain

theorem finiteQualityProbZeroStep_eq_tsum_poisson {rate rateE : ℝ} (hrate : 0 < rate)
    (hrateE : 0 < rateE) (M : QualityChain k) (i : V) (t : ℝ≥0) (q : Option (Fin k)) :
    finiteQualityProbZeroStep G rate rateE M i t q =
      ∑' m : ℕ,
        Real.exp (-(finiteFwdTotalRate G rate rateE * (t : ℝ))) *
          ((finiteFwdTotalRate G rate rateE * (t : ℝ)) ^ m / (m.factorial : ℝ)) *
          finiteDiscreteQualityCoeff G rate rateE M 0 i q m := by
  let f : List (ℝ≥0 × FiniteFwdChannel G) → ℝ := fun l ↦
    finiteQualityEval M 0 ((finiteRun G (l.map Prod.snd) (finiteInit V)).2 i) q
  have hf_bound : ∀ l, |f l| ≤ 1 := fun l ↦ finiteQualityEval_abs_le_one M 0 _ q
  have hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l := by
    intro gtime _ _ l
    simp only [f, List.map_map, Function.comp_def]
  have hf_meas : ∀ s : ℝ≥0,
      Measurable fun η : FiniteFwdChannel G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η) :=
    fun s ↦ measurable_comp_orderedChannelEventsOn_snd
      (fun cs ↦ finiteQualityEval M 0 ((finiteRun G cs (finiteInit V)).2 i) q) 0 s
  have hmain := integral_orderedChannelEventsOn_poissonPiMeasure
    (finiteFwdRate G rate rateE) (finiteFwdRate_pos G hrate hrateE) f 1
    hf_bound hf_scale hf_meas t
  rw [finiteQualityProbZeroStep_def, finiteFwdPoissonMeasure_def]
  have hcoeff : ∀ m : ℕ,
      discreteJumpCoeff (finiteFwdRate G rate rateE) f m =
        finiteDiscreteQualityCoeff G rate rateE M 0 i q m := fun _ ↦ rfl
  simp_rw [← finiteFwdTotalRate_def, hcoeff] at hmain
  exact hmain

end FiniteQuality

section K2FiniteWitness

private abbrev K2Graph : SimpleGraph (Fin 2) := completeGraph (Fin 2)

private lemma K2Graph_adj_01 : K2Graph.Adj 0 1 := by decide
private lemma K2Graph_adj_10 : K2Graph.Adj 1 0 := by decide

private noncomputable def evalFiniteRec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rate rateE : ℝ)
    (g : FiniteState V → ℝ) : ℕ → FiniteState V → ℝ
  | 0, st => g st
  | m + 1, st =>
      ∑ c : FiniteFwdChannel G,
        (finiteFwdRate G rate rateE c / finiteFwdTotalRate G rate rateE) *
          evalFiniteRec G rate rateE g m (finiteStep G st c)

private lemma discreteJumpCoeff_finiteRun_eq_evalFiniteRec {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rate rateE : ℝ) (g : FiniteState V → ℝ) :
    ∀ (m : ℕ) (st : FiniteState V),
      discreteJumpCoeff (finiteFwdRate G rate rateE)
        (fun l ↦ g (finiteRun G (l.map Prod.snd) st)) m =
        evalFiniteRec G rate rateE g m st
  | 0, st => by
    rw [discreteJumpCoeff_zero, List.map_nil, finiteRun_nil]
    rfl
  | m + 1, st => by
    rw [discreteJumpCoeff_def]
    simp only [List.map_ofFn, Function.comp_def, ← finiteFwdTotalRate_def]
    let e : (Fin (m + 1) → FiniteFwdChannel G) ≃
        FiniteFwdChannel G × (Fin m → FiniteFwdChannel G) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ Fin.cons_self_tail f
        right_inv := fun p ↦ by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p ↦
        (finiteFwdRate G rate rateE p.1 / finiteFwdTotalRate G rate rateE *
          ∏ j : Fin m, finiteFwdRate G rate rateE (p.2 j) /
            finiteFwdTotalRate G rate rateE) *
          g (finiteRun G (p.1 :: (List.ofFn p.2)) st)) ?_]
    · rw [Fintype.sum_prod_type]
      simp only [evalFiniteRec, finiteRun_cons]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub :=
        discreteJumpCoeff_finiteRun_eq_evalFiniteRec G rate rateE g m (finiteStep G st c)
      rw [discreteJumpCoeff_def] at hsub
      simp only [List.map_ofFn, Function.comp_def] at hsub
      rw [← hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun es _ ↦ ?_
      rw [← finiteFwdTotalRate_def]
      ring
    · intro f
      simp only [e, Fin.prod_univ_succ, List.ofFn_succ]
      rfl

private def addWeightedState {α : Type*} [DecidableEq α] (a : α) (w : ℕ) :
    List (α × ℕ) → List (α × ℕ)
  | [] => [(a, w)]
  | (b, wb) :: rest =>
      if a = b then (b, wb + w) :: rest else (b, wb) :: addWeightedState a w rest

private lemma sum_addWeightedState {α : Type*} [DecidableEq α] (f : α → ℝ) (a : α) (w : ℕ) :
    ∀ l : List (α × ℕ),
      ((addWeightedState a w l).map fun p ↦ (p.2 : ℝ) * f p.1).sum =
        (w : ℝ) * f a + (l.map fun p ↦ (p.2 : ℝ) * f p.1).sum
  | [] => by simp [addWeightedState]
  | (b, wb) :: rest => by
    dsimp only [addWeightedState]
    split_ifs with hab
    · subst hab
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      ring
    · simp only [List.map_cons, List.sum_cons, sum_addWeightedState f a w rest]
      ring

private def k2Channels : List (FiniteFwdChannel K2Graph × ℕ) :=
  [ (.sourceUpdate, 2),
    (.edge (FwdEdge.fromSource K2Graph 0), 1),
    (.edge (FwdEdge.fromSource K2Graph 1), 1),
    (.edge (FwdEdge.internal K2Graph_adj_01), 2),
    (.edge (FwdEdge.internal K2Graph_adj_10), 2) ]

private abbrev K2CompactState := ℕ × Option (ℕ × ℕ) × Option (ℕ × ℕ)

private def toCompact (st : FiniteState (Fin 2)) : K2CompactState :=
  (st.1, st.2 0, st.2 1)

private def ofCompact (c : K2CompactState) : FiniteState (Fin 2) :=
  (c.1, fun i ↦ if i = 0 then c.2.1 else c.2.2)

private lemma ofCompact_toCompact (st : FiniteState (Fin 2)) :
    ofCompact (toCompact st) = st := by
  ext1
  · rfl
  · funext i
    fin_cases i <;> simp [toCompact, ofCompact]

private def k2StepCompact (st : K2CompactState) (c : FiniteFwdChannel K2Graph) : K2CompactState :=
  toCompact (finiteStep K2Graph (ofCompact st) c)

private def k2StepDP (dist : List (K2CompactState × ℕ)) : List (K2CompactState × ℕ) :=
  dist.foldl (fun acc ⟨st, w⟩ ↦
    k2Channels.foldl (fun acc2 ⟨c, wc⟩ ↦
      addWeightedState (k2StepCompact st c) (w * wc) acc2) acc) []

private lemma k2StepDP_inner_eq (g : K2CompactState → ℝ) (st : K2CompactState) (w : ℕ)
    (acc : List (K2CompactState × ℕ)) :
    ((k2Channels.foldl (fun acc2 ⟨c, wc⟩ ↦
        addWeightedState (k2StepCompact st c) (w * wc) acc2) acc).map
        fun p ↦ (p.2 : ℝ) * g p.1).sum =
      (acc.map fun p ↦ (p.2 : ℝ) * g p.1).sum +
        (w : ℝ) * (k2Channels.map fun cw ↦ (cw.2 : ℝ) * g (k2StepCompact st cw.1)).sum := by
  simp only [k2Channels, List.foldl_cons, List.foldl_nil, sum_addWeightedState, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil, add_zero, Nat.cast_mul]
  ring

private lemma k2TotalRate_one_one : finiteFwdTotalRate K2Graph 1 1 = 4 := by
  rw [finiteFwdTotalRate_eq, fwdTotalRate_eq_of_connected K2Graph SimpleGraph.connected_top]
  norm_num [Fintype.card_fin]

private lemma k2Channels_eval_sum (g : FiniteState (Fin 2) → ℝ) (st : K2CompactState) :
    ((k2Channels.map fun cw ↦ (cw.2 : ℝ) * g (ofCompact (k2StepCompact st cw.1))).sum) / 8 =
      ∑ c : FiniteFwdChannel K2Graph,
        (finiteFwdRate K2Graph 1 1 c / finiteFwdTotalRate K2Graph 1 1) *
          g (finiteStep K2Graph (ofCompact st) c) := by
  rw [k2TotalRate_one_one,
    Fintype.sum_equiv (FiniteFwdChannel.equivOption K2Graph) _
      (fun o ↦ match o with
        | none => (finiteFwdRate K2Graph 1 1 .sourceUpdate / 4) *
            g (finiteStep K2Graph (ofCompact st) .sourceUpdate)
        | some e => (finiteFwdRate K2Graph 1 1 (.edge e) / 4) *
            g (finiteStep K2Graph (ofCompact st) (.edge e)))
      (fun c ↦ by cases c <;> rfl),
    Fintype.sum_option]
  have hfwd_eq : ∀ c : FiniteFwdChannel K2Graph,
      g (ofCompact (toCompact (finiteStep K2Graph (ofCompact st) c))) =
        g (finiteStep K2Graph (ofCompact st) c) := fun c ↦ by
    rw [ofCompact_toCompact]
  have hsum_fwd :
      (∑ e : FwdEdge K2Graph,
        (finiteFwdRate K2Graph 1 1 (.edge e) / 4) *
          g (finiteStep K2Graph (ofCompact st) (.edge e))) =
      ((1 : ℝ) / 8) *
        g (finiteStep K2Graph (ofCompact st) (.edge (FwdEdge.fromSource K2Graph 0))) +
      ((1 : ℝ) / 8) *
        g (finiteStep K2Graph (ofCompact st) (.edge (FwdEdge.fromSource K2Graph 1))) +
      ((1 : ℝ) / 4) *
        g (finiteStep K2Graph (ofCompact st) (.edge (FwdEdge.internal K2Graph_adj_01))) +
      ((1 : ℝ) / 4) *
        g (finiteStep K2Graph (ofCompact st) (.edge (FwdEdge.internal K2Graph_adj_10))) := by
    have hsplit : (Finset.univ : Finset (FwdEdge K2Graph)) =
        {FwdEdge.fromSource K2Graph 0, FwdEdge.fromSource K2Graph 1,
          FwdEdge.internal K2Graph_adj_01, FwdEdge.internal K2Graph_adj_10} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases x with _ | u <;> rcases y with _ | v
      · exact False.elim hxy
      · fin_cases v
        · exact Or.inl (by ext <;> rfl)
        · exact Or.inr (Or.inl (by ext <;> rfl))
      · exact False.elim hxy
      · fin_cases u <;> fin_cases v
        · exact False.elim (hxy rfl)
        · exact Or.inr (Or.inr (Or.inl (by ext <;> rfl)))
        · exact Or.inr (Or.inr (Or.inr (by ext <;> rfl)))
        · exact False.elim (hxy rfl)
    rw [hsplit]
    have hd1 : FwdEdge.fromSource K2Graph 0 ∉
        ({FwdEdge.fromSource K2Graph 1, FwdEdge.internal K2Graph_adj_01,
          FwdEdge.internal K2Graph_adj_10} : Finset (FwdEdge K2Graph)) := by
      simp [FwdEdge.ext_iff]
    have hd2 : FwdEdge.fromSource K2Graph 1 ∉
        ({FwdEdge.internal K2Graph_adj_01,
          FwdEdge.internal K2Graph_adj_10} : Finset (FwdEdge K2Graph)) := by
      simp [FwdEdge.ext_iff]
    have hd3 : FwdEdge.internal K2Graph_adj_01 ∉
        ({FwdEdge.internal K2Graph_adj_10} : Finset (FwdEdge K2Graph)) := by
      simp [FwdEdge.ext_iff]
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
    have hdeg0 : K2Graph.degree 0 = 1 := by decide
    have hdeg1 : K2Graph.degree 1 = 1 := by decide
    simp only [finiteFwdRate_edge, fwdEdgeRate_fromSource, fwdEdgeRate_internal, hdeg0, hdeg1,
      Fintype.card_fin]
    norm_num
    ring
  simp only [k2Channels, k2StepCompact, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    add_zero, hfwd_eq, Nat.cast_ofNat]
  rw [hsum_fwd, finiteFwdRate_sourceUpdate]
  ring

private lemma k2StepDP_eval (g : FiniteState (Fin 2) → ℝ) (m : ℕ)
    (dist : List (K2CompactState × ℕ)) :
    ((k2StepDP dist).map fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g m (ofCompact p.1)).sum /
        (8 : ℝ) =
      (dist.map fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g (m + 1) (ofCompact p.1)).sum := by
  have hfold : ∀ (l acc : List (K2CompactState × ℕ)),
      ((l.foldl (fun a ⟨st, w⟩ ↦ k2Channels.foldl
        (fun a2 ⟨c, wc⟩ ↦ addWeightedState (k2StepCompact st c) (w * wc) a2) a) acc).map
          fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g m (ofCompact p.1)).sum / 8 =
        (acc.map fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g m (ofCompact p.1)).sum / 8 +
          (l.map fun p ↦
            (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g (m + 1) (ofCompact p.1)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      have h1 := k2StepDP_inner_eq (fun c ↦ evalFiniteRec K2Graph 1 1 g m (ofCompact c))
        p.1 p.2 acc
      rw [h1, add_div, mul_div_assoc, k2Channels_eval_sum]
      simp only [evalFiniteRec, List.map_cons, List.sum_cons]
      ring
  have h := hfold dist []
  simpa [k2StepDP] using h

private def k2DP (m : ℕ) : List (K2CompactState × ℕ) :=
  Nat.iterate k2StepDP m [(toCompact (finiteInit (Fin 2)), 1)]

private lemma evalFiniteRec_eq_k2DP (g : FiniteState (Fin 2) → ℝ) :
    ∀ m : ℕ, evalFiniteRec K2Graph 1 1 g m (finiteInit (Fin 2)) =
      ((k2DP m).map fun p ↦ (p.2 : ℝ) * g (ofCompact p.1)).sum / (8 : ℝ) ^ m := by
  intro m
  have hiter : ∀ k r : ℕ, ∀ dist : List (K2CompactState × ℕ),
      (dist.map fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g (k + r) (ofCompact p.1)).sum =
        ((Nat.iterate k2StepDP k dist).map
          fun p ↦ (p.2 : ℝ) * evalFiniteRec K2Graph 1 1 g r (ofCompact p.1)).sum / (8 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => intro r dist; simp
    | succ k ih =>
      intro r dist
      rw [show k + 1 + r = k + (r + 1) by omega, ih (r + 1) dist,
        ← k2StepDP_eval (g := g) r (Nat.iterate k2StepDP k dist),
        ← Function.iterate_succ_apply' k2StepDP k dist, div_div, ← pow_succ']
  have h0 := hiter m 0 [(toCompact (finiteInit (Fin 2)), 1)]
  simpa [k2DP, ofCompact_toCompact, evalFiniteRec] using h0

private def k2SumNode0Eq (hopVal : ℕ) (dist : List (K2CompactState × ℕ)) : ℕ :=
  (dist.map fun p ↦
    match p.1.2.1 with | some (_, h) => if h = hopVal then p.2 else 0 | _ => 0).sum

private lemma k2DP4_hop1 : k2SumNode0Eq 1 (k2DP 4) = 1647 := by decide
private lemma k2DP4_hop2 : k2SumNode0Eq 2 (k2DP 4) = 482 := by decide

private def okHop (o : Option (ℕ × ℕ)) : Bool :=
  match o with
  | none => true
  | some (_, h) => h == 1 || h == 2

private lemma k2DP4_all_hop : (k2DP 4).all (fun p ↦ okHop p.1.2.1) = true := by
  decide

private lemma sum_k2DP4_eval (a b : ℝ) (f : Option (ℕ × ℕ) → ℝ) (hf0 : f none = 0)
    (hf1 : ∀ v, f (some (v, 1)) = a) (hf2 : ∀ v, f (some (v, 2)) = b)
    (l : List (K2CompactState × ℕ))
    (hl : l.all (fun p ↦ okHop p.1.2.1) = true) :
    (l.map fun p ↦ (p.2 : ℝ) * f p.1.2.1).sum =
      (k2SumNode0Eq 1 l : ℝ) * a + (k2SumNode0Eq 2 l : ℝ) * b := by
  induction l with
  | nil => simp [k2SumNode0Eq]
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have hrest := ih hl.2
    rw [List.map_cons, List.sum_cons, hrest]
    cases hst : p.1.2.1 with
    | none =>
      simp only [k2SumNode0Eq, List.map_cons, List.sum_cons, hst, hf0, mul_zero, zero_add]
    | some vh =>
      rcases vh with ⟨v, h⟩
      have hok := hl.1
      rw [hst, okHop] at hok
      simp only [Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | rfl
      · simp only [k2SumNode0Eq, List.map_cons, List.sum_cons, hst, hf1, Nat.cast_add]
        norm_num
        ring
      · simp only [k2SumNode0Eq, List.map_cons, List.sum_cons, hst, hf2, Nat.cast_add]
        norm_num
        ring

/-- Exact $m = 4$ Poisson uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$
in the finite-$\lambda_e$ model under 1-step direct source mutation:
$$\frac{1647}{4096} M_0(1)(s) + \frac{241}{2048} M_0(2)(s).$$ -/
theorem finiteDiscreteQualityCoeff_K2_four {k : ℕ} [NeZero k] (M : QualityChain k) (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M 1 0 (some s) 4 =
      (1647 : ℝ) / 4096 * M.qualityDist 0 1 s + (241 : ℝ) / 2048 * M.qualityDist 0 2 s := by
  let g : FiniteState (Fin 2) → ℝ := fun st ↦ finiteQualityEval M 1 (st.2 0) (some s)
  change discreteJumpCoeff (finiteFwdRate K2Graph 1 1)
    (fun l ↦ g (finiteRun K2Graph (l.map Prod.snd) (finiteInit (Fin 2)))) 4 = _
  rw [discreteJumpCoeff_finiteRun_eq_evalFiniteRec K2Graph 1 1 g 4 (finiteInit (Fin 2)),
    evalFiniteRec_eq_k2DP]
  have hterm : ((k2DP 4).map fun p ↦ (p.2 : ℝ) * g (ofCompact p.1)).sum =
      (k2SumNode0Eq 1 (k2DP 4) : ℝ) * M.qualityDist 0 1 s +
        (k2SumNode0Eq 2 (k2DP 4) : ℝ) * M.qualityDist 0 2 s := by
    have hfun : (fun p : K2CompactState × ℕ ↦ (p.2 : ℝ) * g (ofCompact p.1)) =
        fun p ↦ (p.2 : ℝ) * finiteQualityEval M 1 p.1.2.1 (some s) := rfl
    rw [hfun]
    exact sum_k2DP4_eval (M.qualityDist 0 1 s) (M.qualityDist 0 2 s)
      (fun o ↦ finiteQualityEval M 1 o (some s))
      (by simp [finiteQualityEval_def])
      (fun v ↦ by simp [finiteQualityEval_def])
      (fun v ↦ by simp [finiteQualityEval_def])
      (k2DP 4) k2DP4_all_hop
  rw [hterm, k2DP4_hop1, k2DP4_hop2]
  norm_num
  ring

/-- Exact $m = 4$ Poisson uniformization coefficient on $K_2$ at $\lambda = 1, \lambda_e = 1$
in the finite-$\lambda_e$ model under 0-step direct source mutation:
$$\frac{1647}{4096} M_0(0)(s) + \frac{241}{2048} M_0(1)(s).$$ -/
theorem finiteDiscreteQualityCoeff_K2_four_zeroStep {k : ℕ} [NeZero k] (M : QualityChain k)
    (s : Fin k) :
    finiteDiscreteQualityCoeff (completeGraph (Fin 2)) 1 1 M 0 0 (some s) 4 =
      (1647 : ℝ) / 4096 * M.qualityDist 0 0 s + (241 : ℝ) / 2048 * M.qualityDist 0 1 s := by
  let g : FiniteState (Fin 2) → ℝ := fun st ↦ finiteQualityEval M 0 (st.2 0) (some s)
  change discreteJumpCoeff (finiteFwdRate K2Graph 1 1)
    (fun l ↦ g (finiteRun K2Graph (l.map Prod.snd) (finiteInit (Fin 2)))) 4 = _
  rw [discreteJumpCoeff_finiteRun_eq_evalFiniteRec K2Graph 1 1 g 4 (finiteInit (Fin 2)),
    evalFiniteRec_eq_k2DP]
  have hterm : ((k2DP 4).map fun p ↦ (p.2 : ℝ) * g (ofCompact p.1)).sum =
      (k2SumNode0Eq 1 (k2DP 4) : ℝ) * M.qualityDist 0 0 s +
        (k2SumNode0Eq 2 (k2DP 4) : ℝ) * M.qualityDist 0 1 s := by
    have hfun : (fun p : K2CompactState × ℕ ↦ (p.2 : ℝ) * g (ofCompact p.1)) =
        fun p ↦ (p.2 : ℝ) * finiteQualityEval M 0 p.1.2.1 (some s) := rfl
    rw [hfun]
    exact sum_k2DP4_eval (M.qualityDist 0 0 s) (M.qualityDist 0 1 s)
      (fun o ↦ finiteQualityEval M 0 o (some s))
      (by simp [finiteQualityEval_def])
      (fun v ↦ by simp [finiteQualityEval_def])
      (fun v ↦ by simp [finiteQualityEval_def])
      (k2DP 4) k2DP4_all_hop
  rw [hterm, k2DP4_hop1, k2DP4_hop2]
  norm_num
  split_ifs <;> ring

end K2FiniteWitness

end FiniteVersionModel

end Papers.arxiv_2501_13086
