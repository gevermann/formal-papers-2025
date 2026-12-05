module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Daniel Delahaye, "A Sequential
   Planning Framework for the Operational Reality of Interacting Air Traffic Flow Regulations
   and Traffic Flow Programs", arXiv:2510.23402, https://arxiv.org/abs/2510.23402v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.CoordinateMedian
public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2510_23402.Regulations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regulation Proposal Engine: Footprint Jaccard Metric, Flow Heuristics, and Rate Grid

Hotspot-relevant flight extraction, footprint Jaccard metric (recalled from
`PaperLib.Topology.MetricSpace.JaccardMetric` with the Figure 5 comparison), flight-similarity
graphs and modularity, flow heuristics (pressure, canonical sample-median travel-time offsets via
`ProbabilityTheory.finsetSampleMedian`, slacks with complement-demand identity, and score $\Phi$),
and rate perturbation grids for Sections 3.4 and 3.5 of Hoang and Delahaye (`arXiv:2510.23402v1`).

## Main declarations

- `Papers.arxiv_2510_23402.Hotspot.influenceBins`,
  `Papers.arxiv_2510_23402.TrafficSchedule.hotspotFlights`,
  `Papers.arxiv_2510_23402.finsetJaccardDist`,
  `Papers.arxiv_2510_23402.finsetJaccardDist_triangle`,
  `Papers.arxiv_2510_23402.TrafficSchedule.demandImpactDist`,
  `Papers.arxiv_2510_23402.TrafficSchedule.demandImpactPseudoMetricSpace`,
  `Papers.arxiv_2510_23402.jaccardExampleSchedule_demandImpactDist_eq`.
- `Papers.arxiv_2510_23402.TrafficSchedule.similarityGraph`,
  `Papers.arxiv_2510_23402.TrafficSchedule.communityModularity`,
  `Papers.arxiv_2510_23402.proposalCandidate`, `Papers.arxiv_2510_23402.flowPressure`,
  `Papers.arxiv_2510_23402.exists_flowHeuristics_pressure_gt`.
- `Papers.arxiv_2510_23402.TrafficSchedule.referenceTravelTime`,
  `Papers.arxiv_2510_23402.TrafficSchedule.signedOffset`,
  `Papers.arxiv_2510_23402.flowSlack`,
  `Papers.arxiv_2510_23402.residualCapacity_eq_cap_sub_compl_demand`,
  `Papers.arxiv_2510_23402.flowSelectionScore`, `Papers.arxiv_2510_23402.flowDemandShare`,
  `Papers.arxiv_2510_23402.nominalRate`, `Papers.arxiv_2510_23402.candidateRateGrid`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.23402v1`), Sections 3.4–3.5
(lines 351–572, `eq:jaccard`, `eq:flow_pressure`, `eq:flow_slack`, `eq:flow_selection_heuristic`),
`jaccard_example.tex` (`fig:jaccardexample`), and `flow_heuristics.tex` (`fig:flowheuristics`).

## Formalization Notes

In `main.tex` line 378 and `jaccard_example.tex` line 79 (`arXiv:2510.23402v1`), the `EGLMU`
example computes Jaccard similarity $|L_f \cap L_g| / |L_f \cup L_g| = 2 / 6 = 1 / 3$ and labels it
$d_h(f, g)$, whereas `eq:jaccard` (`main.tex` line 374) defines $d_h(f, g) = 1 - |L_f \cap L_g| /
|L_f \cup L_g| = 2 / 3$; see `jaccardExampleSchedule_sim_eq` and
`jaccardExampleSchedule_demandImpactDist_eq`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_23402

/-! ### 1. Hotspot Influence Interval and Effective Window -/

namespace Hotspot
variable {V : Type*}

/-- Influence interval $I_h = [t_{i,h} - \Delta_h, t_{f,h}]_{\mathbb{Z}} \cap \mathcal{T}$. -/
def influenceBins (h : Hotspot V) (deltaH : ℕ) : Finset ℤ :=
  Finset.Icc (h.tStart - (deltaH : ℤ)) h.tEnd ∩ planningBins

@[simp, grind =] lemma mem_influenceBins_iff (h : Hotspot V) (deltaH : ℕ) (t : ℤ) :
    t ∈ h.influenceBins deltaH ↔
      (h.tStart - (deltaH : ℤ) ≤ t ∧ t ≤ h.tEnd) ∧ (0 ≤ t ∧ t ≤ 95) := by
  rw [influenceBins, Finset.mem_inter, Finset.mem_Icc, mem_planningBins_iff]

/-- Every bin of a hotspot segment contained in $\mathcal{T}$ belongs to $I_h$. -/
theorem bins_subset_influenceBins {h : Hotspot V} (hsub : h.bins ⊆ planningBins) (deltaH : ℕ) :
    h.bins ⊆ h.influenceBins deltaH := fun t ht ↦ by
  have htP := mem_planningBins_iff.mp (hsub ht)
  rw [mem_bins_iff] at ht; exact (mem_influenceBins_iff h deltaH t).mpr ⟨⟨by omega, ht.2⟩, htP⟩

/-- Effective window $I_h^{\mathrm{eff}} = [t_{i,h} - \Delta_e, t_{f,h} + \Delta_r]_{\mathbb{Z}}
\cap \mathcal{T}$. -/
def effectiveBins (h : Hotspot V) (m : RegulationMargins) : Finset ℤ :=
  Finset.Icc (h.tStart - (m.deltaEarly : ℤ)) (h.tEnd + (m.deltaRelease : ℤ)) ∩ planningBins

@[simp, grind =] lemma mem_effectiveBins_iff (h : Hotspot V) (m : RegulationMargins) (t : ℤ) :
    t ∈ h.effectiveBins m ↔
      (h.tStart - (m.deltaEarly : ℤ) ≤ t ∧ t ≤ h.tEnd + (m.deltaRelease : ℤ)) ∧
        (0 ≤ t ∧ t ≤ 95) := by
  rw [effectiveBins, Finset.mem_inter, Finset.mem_Icc, mem_planningBins_iff]

end Hotspot

/-! ### 2. Footprint Jaccard Distance Metric (Canonical Recall) -/

section JaccardMetric
variable {V : Type*} [DecidableEq V]

/-- Jaccard similarity $|A \cap B| / |A \cup B| \in [0, 1]$ ($1$ on $(\emptyset, \emptyset)$),
recalled from `Finset.jaccardSimilarity`. -/
abbrev finsetJaccardSim (A B : Finset V) : ℝ := Finset.jaccardSimilarity A B

/-- Jaccard distance $1 - |A \cap B| / |A \cup B| \in [0, 1]$ ($0$ on $(\emptyset, \emptyset)$),
recalled from `Finset.jaccardDist`. -/
abbrev finsetJaccardDist (A B : Finset V) : ℝ := Finset.jaccardDist A B

/-- Jaccard distance equals $1 - \mathrm{sim}(A, B)$ on all finite sets. -/
theorem finsetJaccardDist_eq_one_sub_sim (A B : Finset V) :
    finsetJaccardDist A B = 1 - finsetJaccardSim A B :=
  Finset.jaccardDist_eq_one_sub A B

/-- Jaccard distance is nonnegative on all finite sets. -/
theorem finsetJaccardDist_nonneg (A B : Finset V) : 0 ≤ finsetJaccardDist A B :=
  Finset.jaccardDist_nonneg A B

/-- Jaccard distance is bounded above by $1$ on all finite sets. -/
theorem finsetJaccardDist_le_one (A B : Finset V) : finsetJaccardDist A B ≤ 1 :=
  Finset.jaccardDist_le_one A B

/-- Jaccard distance of any finite set with itself vanishes. -/
theorem finsetJaccardDist_self (A : Finset V) : finsetJaccardDist A A = 0 :=
  Finset.jaccardDist_self A

/-- Jaccard distance is symmetric. -/
theorem finsetJaccardDist_comm (A B : Finset V) :
    finsetJaccardDist A B = finsetJaccardDist B A :=
  Finset.jaccardDist_comm A B

/-- Jaccard distance vanishes if and only if the two finite sets are equal. -/
theorem finsetJaccardDist_eq_zero_iff {A B : Finset V} :
    finsetJaccardDist A B = 0 ↔ A = B :=
  Finset.jaccardDist_eq_zero_iff

/-- Exact metric triangle inequality for the Jaccard distance on `Finset V`. -/
theorem finsetJaccardDist_triangle (A B C : Finset V) :
    finsetJaccardDist A C ≤ finsetJaccardDist A B + finsetJaccardDist B C :=
  Finset.jaccardDist_triangle A B C

end JaccardMetric

/-- Geometric fallback travel time $\mathrm{dist}(\mathrm{centroid}(p), \mathrm{centroid}(q)) /
V_{\mathrm{ref}}$. -/
def centroidTravelTime {V X : Type*} [Dist X] (centroid : V → X) (vRef : ℝ) (p q : V) : ℝ :=
  dist (centroid p) (centroid q) / vRef

lemma centroidTravelTime_comm {V X : Type*} [PseudoMetricSpace X] (centroid : V → X) (vRef : ℝ)
    (p q : V) : centroidTravelTime centroid vRef p q = centroidTravelTime centroid vRef q p := by
  simp [centroidTravelTime, dist_comm]

/-- Aligned bin map $\phi(v, t; M) = b(t\Delta + M - \Delta_{v,h})$. -/
def alignedBin (offset M : ℝ) (t : ℤ) : ℤ := entryBin ((t : ℝ) * binWidth + M - offset)

/-- Flow-scoped regulation candidate $\rho(\mathcal{C}, [t_i, t_f], \tau) = (v_h, \mathcal{C},
t_i, t_f, \tau)$. -/
@[simps]
def proposalCandidate {V F : Type*} (h : Hotspot V) (flow : Finset F) (tStart tEnd : ℤ)
    (rate : ℕ) : FlowRegulation V F := ⟨h.volume, flow, tStart, tEnd, rate⟩

/-! ### 3. Schedule-Level Similarity Graph, Modularity, Flow Demand, and Offsets -/

namespace TrafficSchedule
section ScheduleOps
variable {V F : Type*} [DecidableEq V]

/-- Hotspot-relevant flight set
$\mathcal{F}_h = \{f \in \mathcal{F} : v_h \in \mathcal{V}(f) \wedge b(e_{v_h, f}) \in I_h\}$. -/
def hotspotFlights [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) (deltaH : ℕ) : Finset F :=
  Finset.univ.filter fun f ↦
    h.volume ∈ S.footprint f ∧ entryBin (S.entryTime h.volume f) ∈ h.influenceBins deltaH

@[simp, grind =]
lemma mem_hotspotFlights_iff [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) (deltaH : ℕ)
    (f : F) : f ∈ S.hotspotFlights h deltaH ↔
      h.volume ∈ S.footprint f ∧ entryBin (S.entryTime h.volume f) ∈ h.influenceBins deltaH := by
  simp [hotspotFlights]

/-- Any flight traversing $v_h$ with entry bin in $[t_{i,h}, t_{f,h}]_{\mathbb{Z}} \subseteq
\mathcal{T}$ belongs to $\mathcal{F}_h$. -/
theorem mem_hotspotFlights_of_mem_bins [Fintype F] (S : TrafficSchedule V F) {h : Hotspot V}
    (hsub : h.bins ⊆ planningBins) (deltaH : ℕ) {f : F} (hv : h.volume ∈ S.footprint f)
    (hb : entryBin (S.entryTime h.volume f) ∈ h.bins) : f ∈ S.hotspotFlights h deltaH :=
  (S.mem_hotspotFlights_iff h deltaH f).mpr ⟨hv, h.bins_subset_influenceBins hsub deltaH hb⟩

/-- Demand-impact distance $d_h(f, g)$ between two flights' footprints. -/
def demandImpactDist (S : TrafficSchedule V F) (f g : F) : ℝ :=
  finsetJaccardDist (S.footprint f) (S.footprint g)

theorem demandImpactDist_nonneg (S : TrafficSchedule V F) (f g : F) :
    0 ≤ S.demandImpactDist f g := finsetJaccardDist_nonneg _ _
theorem demandImpactDist_le_one (S : TrafficSchedule V F) (f g : F) :
    S.demandImpactDist f g ≤ 1 := finsetJaccardDist_le_one _ _
@[simp] theorem demandImpactDist_self (S : TrafficSchedule V F) (f : F) :
    S.demandImpactDist f f = 0 := finsetJaccardDist_self _
theorem demandImpactDist_comm (S : TrafficSchedule V F) (f g : F) :
    S.demandImpactDist f g = S.demandImpactDist g f := finsetJaccardDist_comm _ _
theorem demandImpactDist_eq_zero_iff (S : TrafficSchedule V F) {f g : F} :
    S.demandImpactDist f g = 0 ↔ S.footprint f = S.footprint g := finsetJaccardDist_eq_zero_iff

/-- Demand-impact distance satisfies the pseudometric triangle inequality on flights. -/
theorem demandImpactDist_triangle (S : TrafficSchedule V F) (f g k : F) :
    S.demandImpactDist f k ≤ S.demandImpactDist f g + S.demandImpactDist g k :=
  finsetJaccardDist_triangle _ _ _

/-- Canonical Jaccard pseudometric on flights induced by `S.footprint` via
`Finset.jaccardPseudoMetricSpaceComap`. -/
@[instance_reducible]
def demandImpactPseudoMetricSpace (S : TrafficSchedule V F) : PseudoMetricSpace F :=
  Finset.jaccardPseudoMetricSpaceComap S.footprint

/-- The distance of `S.demandImpactPseudoMetricSpace` agrees with `S.demandImpactDist`. -/
lemma demandImpactPseudoMetricSpace_dist_eq (S : TrafficSchedule V F) (f g : F) :
    @dist F S.demandImpactPseudoMetricSpace.toDist f g = S.demandImpactDist f g :=
  Finset.jaccardPseudoMetricSpaceComap_dist_eq S.footprint f g

/-- Thresholded pairwise edge weight $w_{fg} = 1$ if $d_h(f, g) > \tau_{\min}$ and $0$ otherwise. -/
def similarityEdgeWeight (S : TrafficSchedule V F) (tauMin : ℝ) (f g : F) : ℝ :=
  if S.demandImpactDist f g > tauMin then 1 else 0

theorem similarityEdgeWeight_comm (S : TrafficSchedule V F) (tauMin : ℝ) (f g : F) :
    S.similarityEdgeWeight tauMin f g = S.similarityEdgeWeight tauMin g f := by
  simp only [similarityEdgeWeight, S.demandImpactDist_comm]

/-- Undirected flight-similarity graph $G_h$ on $\mathcal{F}_h$ for threshold $\tau_{\min}$. -/
def similarityGraph [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) (deltaH : ℕ)
    (tauMin : ℝ) : SimpleGraph ↥(S.hotspotFlights h deltaH) where
  Adj u v := u ≠ v ∧ S.demandImpactDist u.1 v.1 > tauMin
  symm := ⟨fun _ _ huv ↦ ⟨huv.1.symm, S.demandImpactDist_comm _ _ ▸ huv.2⟩⟩
  loopless := ⟨fun _ huu ↦ huu.1 rfl⟩

@[simp]
lemma similarityGraph_adj [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) (deltaH : ℕ)
    (tauMin : ℝ) (u v : ↥(S.hotspotFlights h deltaH)) :
    (S.similarityGraph h deltaH tauMin).Adj u v ↔
      u ≠ v ∧ S.demandImpactDist u.1 v.1 > tauMin := Iff.rfl

/-- When $\tau_{\min} \ge 0$, two vertices in $G_h$ are adjacent iff $d_h(u, v) > \tau_{\min}$. -/
theorem similarityGraph_adj_iff_of_nonneg [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V)
    (deltaH : ℕ) {tauMin : ℝ} (htau : 0 ≤ tauMin) (u v : ↥(S.hotspotFlights h deltaH)) :
    (S.similarityGraph h deltaH tauMin).Adj u v ↔ S.demandImpactDist u.1 v.1 > tauMin := by
  rw [similarityGraph_adj]; refine ⟨fun hp ↦ hp.2, fun hgt ↦ ⟨?_, hgt⟩⟩
  rintro rfl; rw [S.demandImpactDist_self] at hgt; linarith

/-- Weighted vertex degree $k_u = \sum_{v \in \mathcal{F}_h} w_{uv}$ in $G_h$. -/
def similarityDegree [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) (deltaH : ℕ)
    (tauMin : ℝ) (u : F) : ℝ :=
  ∑ v ∈ S.hotspotFlights h deltaH, S.similarityEdgeWeight tauMin u v

/-- Leiden/Newman modularity $Q(\mathcal{P}, \gamma_{\mathrm{res}})$ of a `Finpartition` of
$\mathcal{F}_h$, guarded to $0$ when $2m = 0$. -/
def communityModularity [DecidableEq F] [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V)
    (deltaH : ℕ) (tauMin gammaRes : ℝ) (P : Finpartition (S.hotspotFlights h deltaH)) : ℝ :=
  let twoM := ∑ u ∈ S.hotspotFlights h deltaH, S.similarityDegree h deltaH tauMin u
  if twoM = 0 then 0
  else twoM⁻¹ * ∑ C ∈ P.parts, ∑ u ∈ C, ∑ v ∈ C,
    (S.similarityEdgeWeight tauMin u v -
      gammaRes *
        (S.similarityDegree h deltaH tauMin u * S.similarityDegree h deltaH tauMin v / twoM))

/-- At $\gamma_{\mathrm{res}} = 1$, the 1-community partition $\{\mathcal{F}_h\}$ has modularity
$0$. -/
theorem communityModularity_indiscrete_one [DecidableEq F] [Fintype F] (S : TrafficSchedule V F)
    (h : Hotspot V) (deltaH : ℕ) (tauMin : ℝ) (hne : (S.hotspotFlights h deltaH).Nonempty) :
    S.communityModularity h deltaH tauMin 1 (Finpartition.indiscrete hne.ne_empty) = 0 := by
  dsimp [communityModularity]
  set Vh := S.hotspotFlights h deltaH
  set twoM := ∑ u ∈ Vh, S.similarityDegree h deltaH tauMin u
  split_ifs with hm
  · rfl
  · rw [Finpartition.indiscrete_parts, Finset.sum_singleton]
    have hfac : (∑ u ∈ Vh, ∑ v ∈ Vh, 1 * (S.similarityDegree h deltaH tauMin u *
        S.similarityDegree h deltaH tauMin v / twoM)) = twoM := by
      trans (twoM * twoM) / twoM
      · rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      · exact mul_div_cancel_right₀ twoM hm
    simp_rw [Finset.sum_sub_distrib]; change twoM⁻¹ * (twoM - _) = 0; rw [hfac, sub_self, mul_zero]

/-- Collective footprint $\mathcal{V}(\mathcal{C}) = \bigcup_{f \in \mathcal{C}} \mathcal{V}(f)$. -/
def flowFootprint (S : TrafficSchedule V F) (flow : Finset F) : Finset V :=
  flow.biUnion S.footprint

@[simp, grind =]
lemma mem_flowFootprint_iff (S : TrafficSchedule V F) (flow : Finset F) (v : V) :
    v ∈ S.flowFootprint flow ↔ ∃ f ∈ flow, v ∈ S.footprint f := Finset.mem_biUnion

/-- Flights $\mathcal{F}_{v,t}(\mathcal{C}) \subseteq \mathcal{C}$ entering $v$ in bin $t$. -/
def flowFlightsEnteringBin (S : TrafficSchedule V F) (flow : Finset F) (v : V) (t : ℤ) :
    Finset F := flow.filter fun f ↦ v ∈ S.footprint f ∧ entryBin (S.entryTime v f) = t

@[simp, grind =]
lemma mem_flowFlightsEnteringBin_iff (S : TrafficSchedule V F) (flow : Finset F) (v : V) (t : ℤ)
    (f : F) : f ∈ S.flowFlightsEnteringBin flow v t ↔
      f ∈ flow ∧ v ∈ S.footprint f ∧ entryBin (S.entryTime v f) = t := Finset.mem_filter

/-- Within-bin entry count $E_{v,t}(\mathcal{C}) = |\mathcal{F}_{v,t}(\mathcal{C})|$. -/
def flowBinEntryCount (S : TrafficSchedule V F) (flow : Finset F) (v : V) (t : ℤ) : ℕ :=
  (S.flowFlightsEnteringBin flow v t).card

@[simp] lemma flowBinEntryCount_univ [Fintype F] (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.flowBinEntryCount Finset.univ v t = S.binEntryCount v t := by
  rw [flowBinEntryCount, binEntryCount_def]; exact congrArg Finset.card (Finset.ext fun _ ↦ by simp)

/-- Rolling-hour entry demand $D_{v,t}(\mathcal{C}) = \sum_{k=0}^{3} E_{v, t + k}(\mathcal{C})$. -/
def flowRollingDemand (S : TrafficSchedule V F) (flow : Finset F) (v : V) (t : ℤ) : ℕ :=
  ∑ k ∈ Finset.range 4, S.flowBinEntryCount flow v (t + (k : ℤ))

@[simp] lemma flowRollingDemand_univ [Fintype F] (S : TrafficSchedule V F) (v : V) (t : ℤ) :
    S.flowRollingDemand Finset.univ v t = S.rollingDemand v t := by
  simp_rw [flowRollingDemand, flowBinEntryCount_univ, rollingDemand_def]

/-- A flow's rolling-hour demand never exceeds total rolling-hour demand. -/
theorem flowRollingDemand_le_rollingDemand [Fintype F] (S : TrafficSchedule V F) (flow : Finset F)
    (v : V) (t : ℤ) : S.flowRollingDemand flow v t ≤ S.rollingDemand v t := by
  rw [← S.flowRollingDemand_univ v t]
  exact Finset.sum_le_sum fun _ _ ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ flow))

/-- Flow rolling-hour demand is additive over disjoint flight sets. -/
theorem flowRollingDemand_union_disjoint [DecidableEq F] (S : TrafficSchedule V F)
    {flow₁ flow₂ : Finset F} (hdisj : Disjoint flow₁ flow₂) (v : V) (t : ℤ) :
    S.flowRollingDemand (flow₁ ∪ flow₂) v t =
      S.flowRollingDemand flow₁ v t + S.flowRollingDemand flow₂ v t := by
  simp_rw [flowRollingDemand, ← Finset.sum_add_distrib, flowBinEntryCount,
    flowFlightsEnteringBin, Finset.filter_union]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Summing flow rolling-hour demands across any `Finpartition` of `s` recovers `s`'s demand. -/
theorem sum_parts_flowRollingDemand_eq [DecidableEq F] (S : TrafficSchedule V F) {s : Finset F}
    (P : Finpartition s) (v : V) (t : ℤ) :
    ∑ C ∈ P.parts, S.flowRollingDemand C v t = S.flowRollingDemand s v t := by
  simp_rw [flowRollingDemand]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [flowBinEntryCount, flowFlightsEnteringBin]; rw [← Finset.card_biUnion]
  · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨C, hC, hfC, hp⟩ ↦ ⟨P.subset hC hfC, hp⟩,
      fun ⟨hfs, hp⟩ ↦ let ⟨C, hC, hfC⟩ := P.exists_mem hfs; ⟨C, hC, hfC, hp⟩⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    exact (P.disjoint hC₁ hC₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Flights traversing `p` strictly before `q` ($e_{p,f} < e_{q,f}$), indexing the empirical
directional travel-time set $\mathcal{T}_{p \to q}$. -/
def travelTimeFlights [Fintype F] (S : TrafficSchedule V F) (p q : V) : Finset F :=
  Finset.univ.filter fun f : F ↦
    p ∈ S.footprint f ∧ q ∈ S.footprint f ∧ S.entryTime p f < S.entryTime q f

@[simp, grind =]
lemma mem_travelTimeFlights_iff [Fintype F] (S : TrafficSchedule V F) (p q : V) (f : F) :
    f ∈ S.travelTimeFlights p q ↔
      p ∈ S.footprint f ∧ q ∈ S.footprint f ∧ S.entryTime p f < S.entryTime q f := by
  simp [travelTimeFlights]

/-- Reference directional inter-volume travel time $T(p \to q) = \mathrm{median}(\mathcal{T}_{p \to
q})$ via `ProbabilityTheory.finsetSampleMedian`. -/
def referenceTravelTime [Fintype F] (S : TrafficSchedule V F) (p q : V) : ℝ :=
  ProbabilityTheory.finsetSampleMedian (S.travelTimeFlights p q)
    (fun f ↦ S.entryTime q f - S.entryTime p f)

/-- Whenever at least one flight traverses `p` strictly before `q`, $T(p \to q) > 0$. -/
theorem referenceTravelTime_pos [Fintype F] (S : TrafficSchedule V F) {p q : V}
    (hne : (S.travelTimeFlights p q).Nonempty) : 0 < S.referenceTravelTime p q := by
  have hmin : 0 < (S.travelTimeFlights p q).inf' hne (fun f ↦ S.entryTime q f - S.entryTime p f) :=
    (Finset.lt_inf'_iff hne).mpr fun f hf ↦
      sub_pos.mpr ((S.mem_travelTimeFlights_iff p q f).mp hf).2.2
  exact hmin.trans_le (ProbabilityTheory.le_finsetSampleMedian_of_forall_le hne fun f hf ↦
    Finset.inf'_le (fun f ↦ S.entryTime q f - S.entryTime p f) hf)

/-- Signed inter-volume offset $\Delta_{v,h}$ relative to hotspot $h = (v_h, t_{i,h}, t_{f,h})$. -/
def signedOffset [Fintype F] (S : TrafficSchedule V F) (v : V) (h : Hotspot V) : ℝ :=
  if (S.travelTimeFlights h.volume v).card ≤ (S.travelTimeFlights v h.volume).card then
    S.referenceTravelTime v h.volume
  else -S.referenceTravelTime h.volume v

@[simp] lemma signedOffset_volume [Fintype F] (S : TrafficSchedule V F) (h : Hotspot V) :
    S.signedOffset h.volume h = 0 := by
  have hemp : S.travelTimeFlights h.volume h.volume = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦
      lt_irrefl _ ((S.mem_travelTimeFlights_iff h.volume h.volume f).mp hf).2.2
  simp [signedOffset, referenceTravelTime, hemp, ProbabilityTheory.finsetSampleMedian_empty]

/-- Sign convention (`main.tex` line 487): $\Delta_{v,h} > 0$ when $v$ is on average upstream of
$v_h$ with at least one flight traversing $v \to v_h$. -/
theorem signedOffset_pos_of_upstream [Fintype F] (S : TrafficSchedule V F) {v : V} {h : Hotspot V}
    (hup : (S.travelTimeFlights h.volume v).card ≤ (S.travelTimeFlights v h.volume).card)
    (hne : (S.travelTimeFlights v h.volume).Nonempty) : 0 < S.signedOffset v h := by
  rw [signedOffset, ite_eq_left hup]
  exact S.referenceTravelTime_pos hne

/-- Sign convention (`main.tex` line 487): $\Delta_{v,h} < 0$ when $v$ is on average downstream of
$v_h$. -/
theorem signedOffset_neg_of_downstream [Fintype F] (S : TrafficSchedule V F) {v : V}
    {h : Hotspot V}
    (hdown : (S.travelTimeFlights v h.volume).card < (S.travelTimeFlights h.volume v).card) :
    S.signedOffset v h < 0 := by
  rw [signedOffset, ite_eq_right (not_le_of_gt hdown)]
  have hne : (S.travelTimeFlights h.volume v).Nonempty :=
    Finset.card_pos.mp ((Nat.zero_le _).trans_lt hdown)
  exact neg_lt_zero.mpr (S.referenceTravelTime_pos hne)

end ScheduleOps
end TrafficSchedule

/-! ### 4. Flow Pressure, Flow Slacks, Selection Score, and Rate Grid -/

section HeuristicsAndRates
variable {V F : Type*} [DecidableEq V] [Fintype F]

/-- Flow pressure $P_h(\mathcal{C} \mid s) = \sum_{v \in \mathcal{V}(\mathcal{C})} \sum_{t \in I_h}
(D_{v,t}^{(s)} - C_{v,t})_+ \cdot \frac{D_{v,t}(\mathcal{C})}{|\mathcal{F}_{v,t}|}$. -/
def flowPressure (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (deltaH : ℕ)
    (flow : Finset F) : ℝ :=
  ∑ v ∈ S₀.flowFootprint flow, ∑ t ∈ h.influenceBins deltaH,
    max 0 (Ss.excessDemand C v t : ℝ) *
      ((S₀.flowRollingDemand flow v t : ℝ) / (S₀.binEntryCount v t : ℝ))

theorem flowPressure_nonneg (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (deltaH : ℕ) (flow : Finset F) : 0 ≤ flowPressure S₀ Ss C h deltaH flow :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (le_max_left 0 _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Worst-case $M$-shifted residual capacity $\mathrm{Slack}_M(\mathcal{C} \mid h, s)$ across
$\mathcal{V}(\mathcal{C}) \times I_h$, guarded to $0$ when empty. -/
def flowSlack (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (deltaH : ℕ) (M : ℝ)
    (flow : Finset F) : ℤ :=
  let dom := S₀.flowFootprint flow ×ˢ h.influenceBins deltaH
  if hne : dom.Nonempty then
    dom.inf' hne fun vt ↦
      let u := alignedBin (S₀.signedOffset vt.1 h) M vt.2
      (C vt.1 u : ℤ) - (Ss.rollingDemand vt.1 u : ℤ) + (S₀.flowRollingDemand flow vt.1 u : ℤ)
  else 0

/-- On any nonempty footprint-by-influence domain, `flowSlack` equals the `Finset.inf'` minimum. -/
theorem flowSlack_eq_inf' (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (deltaH : ℕ) (M : ℝ) {flow : Finset F}
    (hne : (S₀.flowFootprint flow ×ˢ h.influenceBins deltaH).Nonempty) :
    flowSlack S₀ Ss C h deltaH M flow =
      (S₀.flowFootprint flow ×ˢ h.influenceBins deltaH).inf' hne fun vt ↦
        let u := alignedBin (S₀.signedOffset vt.1 h) M vt.2
        (C vt.1 u : ℤ) - (Ss.rollingDemand vt.1 u : ℤ) +
          (S₀.flowRollingDemand flow vt.1 u : ℤ) := by
  simp [flowSlack, hne]

/-- Exact complement-demand identity for single-schedule residual capacity. -/
theorem residualCapacity_eq_cap_sub_compl_demand [DecidableEq F] (S : TrafficSchedule V F)
    (C : V → ℤ → ℕ) (flow : Finset F) (v : V) (u : ℤ) :
    (C v u : ℤ) - (S.rollingDemand v u : ℤ) + (S.flowRollingDemand flow v u : ℤ) =
      (C v u : ℤ) - (S.flowRollingDemand (Finset.univ \ flow) v u : ℤ) := by
  have hunion : flow ∪ (Finset.univ \ flow) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ flow)
  have hsplit : S.rollingDemand v u = S.flowRollingDemand (flow ∪ (Finset.univ \ flow)) v u := by
    rw [hunion, S.flowRollingDemand_univ]
  rw [S.flowRollingDemand_union_disjoint disjoint_sdiff_self_right] at hsplit; omega

/-- $15$-minute nominal-delay flow slack $\mathrm{Slack}_{15}(\mathcal{C} \mid h, s)$. -/
def slack15 (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (deltaH : ℕ)
    (flow : Finset F) : ℤ := flowSlack S₀ Ss C h deltaH 15 flow

/-- $30$-minute nominal-delay flow slack $\mathrm{Slack}_{30}(\mathcal{C} \mid h, s)$. -/
def slack30 (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (deltaH : ℕ)
    (flow : Finset F) : ℤ := flowSlack S₀ Ss C h deltaH 30 flow

/-- Surrogate flow selection score $\Phi(\mathcal{C})$. -/
def flowSelectionScore (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (deltaH : ℕ)
    (wPressure wSlack15 wSlack30 : ℝ) (flow : Finset F) : ℝ :=
  wPressure * flowPressure S₀ Ss C h deltaH flow +
    wSlack15 * (slack15 S₀ Ss C h deltaH flow : ℝ) +
    wSlack30 * (slack30 S₀ Ss C h deltaH flow : ℝ)

/-- Conservative per-hour capacity bound $C_{\min}(h) = \min_{t \in I_h^{\mathrm{eff}}} C_{v_h, t}$,
guarded to $0$ when empty. -/
def minEffectiveCapacity {V : Type*} (C : V → ℤ → ℕ) (h : Hotspot V) (m : RegulationMargins) : ℕ :=
  if hne : (h.effectiveBins m).Nonempty then (h.effectiveBins m).inf' hne (C h.volume) else 0

theorem minEffectiveCapacity_le {V : Type*} (C : V → ℤ → ℕ) (h : Hotspot V)
    (m : RegulationMargins) {t : ℤ} (ht : t ∈ h.effectiveBins m) :
    minEffectiveCapacity C h m ≤ C h.volume t := by
  dsimp [minEffectiveCapacity]; split_ifs with hne
  · exact Finset.inf'_le (C h.volume) ht
  · exact absurd ⟨t, ht⟩ hne

/-- Overload-emphasizing bin weight $\omega_t = (D_{v_h, t}^{(s)} - C_{v_h, t})_+ + \varepsilon$. -/
def overloadWeight (Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V) (eps : ℝ) (t : ℤ) :
    ℝ := max 0 (Ss.excessDemand C h.volume t : ℝ) + eps

theorem overloadWeight_nonneg (Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    {eps : ℝ} (heps : 0 ≤ eps) (t : ℤ) : 0 ≤ overloadWeight Ss C h eps t :=
  add_nonneg (le_max_left 0 _) heps

/-- Overload-weighted flow demand share $p(S \mid s)$ within $I_h^{\mathrm{eff}}$. -/
def flowDemandShare (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (m : RegulationMargins) (eps : ℝ) (flow : Finset F) : ℝ :=
  (∑ t ∈ h.effectiveBins m,
      overloadWeight Ss C h eps t * (S₀.flowRollingDemand flow h.volume t : ℝ)) /
    (∑ t ∈ h.effectiveBins m, overloadWeight Ss C h eps t * (Ss.rollingDemand h.volume t : ℝ))

/-- Evaluated on $S_s$ with $\varepsilon > 0$ and positive weighted total demand, the demand share
$p(S \mid s)$ lies in $[0, 1]$. -/
theorem flowDemandShare_mem_Icc (Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (m : RegulationMargins) {eps : ℝ} (heps : 0 < eps)
    (hden : 0 < ∑ t ∈ h.effectiveBins m,
      overloadWeight Ss C h eps t * (Ss.rollingDemand h.volume t : ℝ))
    (flow : Finset F) : flowDemandShare Ss Ss C h m eps flow ∈ Set.Icc 0 1 := by
  dsimp [flowDemandShare]; have hw := fun t ↦ overloadWeight_nonneg Ss C h heps.le t
  have hnum0 : 0 ≤ ∑ t ∈ h.effectiveBins m,
      overloadWeight Ss C h eps t * (Ss.flowRollingDemand flow h.volume t : ℝ) :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hw t) (Nat.cast_nonneg _)
  have hle := Finset.sum_le_sum fun t (_ : t ∈ h.effectiveBins m) ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Ss.flowRollingDemand_le_rollingDemand flow h.volume t)) (hw t)
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hle⟩

/-- Nominal baseline rate $\tau_0(S) = \lfloor p(S \mid s) + 1 / 2 \rfloor$. -/
def nominalRate (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (m : RegulationMargins) (eps : ℝ) (flow : Finset F) : ℤ :=
  ⌊flowDemandShare S₀ Ss C h m eps flow + 1 / 2⌋

/-- Candidate rate perturbation grid
$\mathcal{T}(S) = \{\tau_0(S) \cdot (1 + \gamma) : \gamma \in \Gamma \cup (-\Gamma)\}$. -/
def candidateRateGrid (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ) (h : Hotspot V)
    (m : RegulationMargins) (eps : ℝ) (Gamma : Finset ℝ) (flow : Finset F) : Finset ℝ :=
  by classical exact (Gamma ∪ Gamma.image Neg.neg).image fun gamma ↦
    (nominalRate S₀ Ss C h m eps flow : ℝ) * (1 + gamma)

@[simp] theorem mem_candidateRateGrid_iff (S₀ Ss : TrafficSchedule V F) (C : V → ℤ → ℕ)
    (h : Hotspot V) (m : RegulationMargins) (eps : ℝ) (Gamma : Finset ℝ) (flow : Finset F)
    (r : ℝ) : r ∈ candidateRateGrid S₀ Ss C h m eps Gamma flow ↔
      ∃ gamma, (gamma ∈ Gamma ∨ -gamma ∈ Gamma) ∧
        (nominalRate S₀ Ss C h m eps flow : ℝ) * (1 + gamma) = r := by
  classical simp only [candidateRateGrid, Finset.mem_image, Finset.mem_union]
  refine exists_congr fun gamma ↦ and_congr_left fun _ ↦ or_congr_right ?_
  exact ⟨fun ⟨g, hg, heq⟩ ↦ by simpa [← heq] using hg, fun hg ↦ ⟨-gamma, hg, neg_neg gamma⟩⟩

end HeuristicsAndRates

/-! ### 5. Worked Airspace Examples (Figure 5 and Figure 6) -/

/-- The six European traffic volumes in the `EGLMU` footprint example (`jaccard_example.tex`). -/
inductive JaccardExampleTV
  | /-- Traffic volume `LFMWMFDZ`. -/ LFMWMFDZ
  | /-- Hotspot traffic volume `EGLMU`. -/ EGLMU
  | /-- Traffic volume `LFMAIET`. -/ LFMAIET
  | /-- Traffic volume `LFMMFDZ`. -/ LFMMFDZ
  | /-- Traffic volume `LFMRAES`. -/ LFMRAES
  | /-- Traffic volume `LFFOPKZ`. -/ LFFOPKZ
  deriving DecidableEq

/-- Canonical `Fintype` instance enumerating the six `JaccardExampleTV` volumes. -/
instance instFintypeJaccardExampleTV : Fintype JaccardExampleTV where
  elems := {.LFMWMFDZ, .EGLMU, .LFMAIET, .LFMMFDZ, .LFMRAES, .LFFOPKZ}
  complete x := by cases x <;> decide

/-- Two-flight schedule realizing the exact routes `[LFMWMFDZ, EGLMU, LFMAIET, LFMMFDZ]` and
`[LFMWMFDZ, EGLMU, LFMRAES, LFFOPKZ]` from `jaccard_example.tex`. -/
def jaccardExampleSchedule : TrafficSchedule JaccardExampleTV Bool where
  route b := if b then [.LFMWMFDZ, .EGLMU, .LFMRAES, .LFFOPKZ]
    else [.LFMWMFDZ, .EGLMU, .LFMAIET, .LFMMFDZ]
  entryTime v _ := match v with
    | .LFMWMFDZ => 600 | .EGLMU => 615 | .LFMAIET | .LFMRAES => 630 | .LFMMFDZ | .LFFOPKZ => 645
  exitTime v _ := (match v with
    | .LFMWMFDZ => 600 | .EGLMU => 615 | .LFMAIET | .LFMRAES => 630
    | .LFMMFDZ | .LFFOPKZ => 645) + 10
  lt_exit _ _ _ := by linarith
  route_chain b := by cases b <;> simp [List.isChain_cons_cons] <;> norm_num

/-- `jaccardExampleSchedule` satisfies `IsInitialDaySchedule`. -/
theorem jaccardExampleSchedule_isInitialDaySchedule :
    jaccardExampleSchedule.IsInitialDaySchedule := by
  rw [TrafficSchedule.isInitialDaySchedule_def, planningHorizon_def]
  intro _ v _; cases v <;> norm_num [jaccardExampleSchedule]

/-- In the `EGLMU` footprint example, the Jaccard similarity equals $1 / 3$. -/
theorem jaccardExampleSchedule_sim_eq :
    finsetJaccardSim (jaccardExampleSchedule.footprint false)
      (jaccardExampleSchedule.footprint true) = 1 / 3 := by
  have hne : (jaccardExampleSchedule.footprint false ∪
      jaccardExampleSchedule.footprint true).Nonempty := by
    refine ⟨.EGLMU, Finset.mem_union_left _ ?_⟩
    simp [TrafficSchedule.footprint_def, jaccardExampleSchedule]
  have hc :
      (jaccardExampleSchedule.footprint false ∪ jaccardExampleSchedule.footprint true).card = 6 ∧
        (jaccardExampleSchedule.footprint false ∩ jaccardExampleSchedule.footprint true).card = 2 :=
    by simp only [TrafficSchedule.footprint_def]; decide
  rw [finsetJaccardSim, Finset.jaccardSimilarity_eq_div_union hne, hc.1, hc.2]; norm_num

/-- Under `eq:jaccard`, the `EGLMU` demand-impact distance equals $2 / 3$. -/
theorem jaccardExampleSchedule_demandImpactDist_eq :
    jaccardExampleSchedule.demandImpactDist false true = 2 / 3 := by
  rw [TrafficSchedule.demandImpactDist, finsetJaccardDist_eq_one_sub_sim,
    jaccardExampleSchedule_sim_eq]; norm_num

/-- Under `eq:jaccard`, $d_h(f, g) = 2 / 3$ differs from the similarity value $1 / 3$ displayed
in `jaccard_example.tex`. -/
theorem jaccardExampleSchedule_demandImpactDist_ne_one_third :
    jaccardExampleSchedule.demandImpactDist false true ≠ 1 / 3 := by
  rw [jaccardExampleSchedule_demandImpactDist_eq]; norm_num

/-- Four-volume airspace configuration from `flow_heuristics.tex` (`fig:flowheuristics`). -/
inductive FlowHeuristicTV
  | /-- Overloaded upstream traffic volume `TV A` traversed by `Flow X`. -/ TVA
  | /-- Shared overloaded hotspot traffic volume `TV B` traversed by `Flow X` and `Flow Y`. -/ TVB
  | /-- Uncongested upstream traffic volume `TV C` traversed by `Flow Y`. -/ TVC
  | /-- Adjacent uncongested traffic volume `TV D`. -/ TVD
  deriving DecidableEq

/-- Canonical `Fintype` instance enumerating the four `FlowHeuristicTV` volumes. -/
instance instFintypeFlowHeuristicTV : Fintype FlowHeuristicTV where
  elems := {.TVA, .TVB, .TVC, .TVD}
  complete x := by cases x <;> decide

/-- In the four-volume setting of `flow_heuristics.tex` where `TV A` and `TV B` are active hotspot
segments while `TV C` and `TV D` have spare capacity, `Flow X` traversing `[TV A, TV B]` has
strictly higher `flowPressure` than `Flow Y` traversing `[TV C, TV B]`. -/
theorem exists_flowHeuristics_pressure_gt :
    ∃ (S : TrafficSchedule FlowHeuristicTV (Fin 4)) (C : FlowHeuristicTV → ℤ → ℕ)
      (h : Hotspot FlowHeuristicTV) (flowX flowY : Finset (Fin 4)),
      S.IsInitialDaySchedule ∧ h = ⟨.TVB, 40, 40⟩ ∧
      S.IsHotspotSegment C h ∧ S.IsHotspotSegment C ⟨.TVA, 40, 40⟩ ∧
      (∀ t ∈ planningBins, S.excessDemand C .TVC t ≤ 0 ∧ S.excessDemand C .TVD t ≤ 0) ∧
      S.flowFootprint flowX = {.TVA, .TVB} ∧ S.flowFootprint flowY = {.TVC, .TVB} ∧
      flowPressure S S C h 0 flowY < flowPressure S S C h 0 flowX := by
  let et : FlowHeuristicTV → ℝ := fun | .TVA | .TVC => 600 | .TVB => 605 | .TVD => 610
  let S : TrafficSchedule FlowHeuristicTV (Fin 4) :=
    { route := fun f ↦ if f.val < 2 then [.TVA, .TVB] else [.TVC, .TVB]
      entryTime := fun v _ ↦ et v, exitTime := fun v _ ↦ et v + 3
      lt_exit := fun _ _ _ ↦ by linarith
      route_chain := fun f ↦ by fin_cases f <;> simp [et, List.isChain_cons_cons] <;> norm_num }
  let C : FlowHeuristicTV → ℤ → ℕ := fun v t ↦ match v with
    | .TVA => if t = 40 then 1 else 5 | .TVB => if t = 40 then 2 else 5 | .TVC | .TVD => 5
  let h : Hotspot FlowHeuristicTV := ⟨.TVB, 40, 40⟩
  let flowX : Finset (Fin 4) := {0, 1}; let flowY : Finset (Fin 4) := {2, 3}
  let fcard (fl : Finset (Fin 4)) v := (fl.filter fun f ↦ v ∈ S.footprint f).card
  have hle4 : ∀ v t, S.rollingDemand v t ≤ 4 := fun v t ↦ by
    rw [S.rollingDemand_eq_card_rollingWindowInterval v t]; exact Finset.card_le_univ _
  have hb40 : ∀ v : FlowHeuristicTV, v ≠ .TVD → ∀ f : Fin 4, entryBin (S.entryTime v f) = 40 := by
    intro v hv _; rw [entryBin_def, binWidth_def]
    cases v <;> first | exact absurd rfl hv | norm_num [S, et]
  have hfl_cnt : ∀ fl v, v ≠ .TVD → ∀ t : ℤ,
      S.flowBinEntryCount fl v t = if t = 40 then fcard fl v else 0 := fun fl v hv t ↦ by
    dsimp [TrafficSchedule.flowBinEntryCount, TrafficSchedule.flowFlightsEnteringBin, fcard]
    split_ifs with ht
    · subst ht; congr 1; ext f; simp [hb40 v hv f]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun f _ hp ↦ ht (hp.2.symm.trans (hb40 v hv f))
  have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  have hf40 : ∀ fl v, v ≠ .TVD → S.flowRollingDemand fl v 40 = fcard fl v :=
    fun fl v hv ↦ by simp [TrafficSchedule.flowRollingDemand, hr4, hfl_cnt fl v hv]
  obtain ⟨hcA, hcB, hcC, hdXA, hdXB, hdYC, hdYB⟩ :
      fcard Finset.univ .TVA = 2 ∧ fcard Finset.univ .TVB = 4 ∧ fcard Finset.univ .TVC = 2 ∧
      fcard flowX .TVA = 2 ∧ fcard flowX .TVB = 2 ∧ fcard flowY .TVC = 2 ∧ fcard flowY .TVB = 2 :=
    by simp only [fcard, TrafficSchedule.mem_footprint_iff]; decide
  have hfpX : S.flowFootprint flowX = {.TVA, .TVB} := by
    ext v; cases v <;> simp [TrafficSchedule.flowFootprint, TrafficSchedule.footprint_def, S, flowX]
  have hfpY : S.flowFootprint flowY = {.TVC, .TVB} := by
    ext v; cases v <;> simp [TrafficSchedule.flowFootprint, TrafficSchedule.footprint_def, S, flowY]
  have hnb : ∀ v, v = .TVA ∨ v = .TVB → ∀ t, t ≠ 40 → S.excessDemand C v t ≤ 0 := fun v hv t ht ↦ by
    have := hle4 v t; rcases hv with rfl | rfl <;>
      (simp only [TrafficSchedule.excessDemand_def, C, ht, ↓reduceIte]; omega)
  have hHot : ∀ v : FlowHeuristicTV, v = .TVA ∨ v = .TVB → S.IsHotspotSegment C ⟨v, 40, 40⟩ := by
    intro v hv; rw [TrafficSchedule.isHotspotSegment_def]
    refine ⟨le_rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, .inr (hnb v hv 39 (by decide)),
      .inr (hnb v hv 41 (by decide))⟩
    · rw [Hotspot.mem_bins_iff] at ht; rw [mem_planningBins_iff]; dsimp at ht; omega
    · rw [Hotspot.mem_bins_iff] at ht; dsimp at ht; obtain rfl : t = 40 := by omega
      rcases hv with rfl | rfl <;>
        (rw [TrafficSchedule.excessDemand_def, ← S.flowRollingDemand_univ, hf40 _ _ (by decide)]
         simp only [hcA, hcB]; decide)
  refine ⟨S, C, h, flowX, flowY, ?_, rfl, hHot .TVB (.inr rfl), hHot .TVA (.inl rfl), ?_,
    hfpX, hfpY, ?_⟩
  · rw [TrafficSchedule.isInitialDaySchedule_def, planningHorizon_def]
    intro _ v _; cases v <;> norm_num [S, et]
  · intro t _; have := hle4 .TVC t; have := hle4 .TVD t
    simp only [TrafficSchedule.excessDemand_def, C]; omega
  · have hinf : h.influenceBins 0 = {40} := by ext t; simp [Hotspot.mem_influenceBins_iff, h]; omega
    simp only [flowPressure, hfpX, hfpY, hinf, Finset.sum_insert, Finset.mem_singleton,
      reduceCtorEq, not_false_eq_true, Finset.sum_singleton, TrafficSchedule.excessDemand_def,
      ← S.flowRollingDemand_univ, ← S.flowBinEntryCount_univ]
    rw [hf40 _ .TVA (by decide), hf40 _ .TVB (by decide), hf40 _ .TVC (by decide),
      hf40 flowX .TVA (by decide), hf40 flowX .TVB (by decide), hf40 flowY .TVC (by decide),
      hf40 flowY .TVB (by decide), hfl_cnt _ .TVA (by decide) 40, hfl_cnt _ .TVB (by decide) 40,
      hfl_cnt _ .TVC (by decide) 40]
    simp only [↓reduceIte, hcA, hcB, hcC, hdXA, hdXB, hdYC, hdYB, C]; norm_num

end Papers.arxiv_2510_23402

end
