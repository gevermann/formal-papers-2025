module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of a
   perturbed one dimensional Mann's process", arXiv:2504.16154 (v2),
   https://arxiv.org/abs/2504.16154v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import Mathlib.Dynamics.OmegaLimit

import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete $\omega$-Limit Sets and Fixed Points on $[0, 1]$

This module develops the $\omega$-limit set of a real sequence $x : \mathbb{N} \to \mathbb{R}$,
its basic topological properties, and the one-dimensional fixed-point existence theorem on
$[0, 1]$ via the intermediate value theorem, supporting the discrete perturbed Mann iteration
formalization.

## Main declarations

- `seqOmegaLimit`: the $\omega$-limit set $\omega(\{x_n\})$ of a real sequence $x : \mathbb{N} \to
  \mathbb{R}$, realized as the `Mathlib` `omegaLimit` at `Filter.atTop`.
- `mem_seqOmegaLimit_iff`, `mem_seqOmegaLimit_iff_exists_subseq`,
  `mem_seqOmegaLimit_iff_forall_abs_sub_lt`: cluster-point, convergent-subsequence, and
  $\varepsilon$-$N$ characterizations of $\omega(\{x_n\})$.
- `seqOmegaLimit_eq_iInter_closure`: intersection-of-tail-closures formula
  $\omega(\{x_n\}) = \bigcap_{n \in \mathbb{N}} \overline{\{x_m : m \ge n\}}$.
- `nonempty_seqOmegaLimit_of_isBounded`, `isCompact_seqOmegaLimit_of_isBounded`: nonemptiness and
  compactness of $\omega(\{x_n\})$ for bounded sequences.
- `tendsto_iff_seqOmegaLimit_eq_singleton`: a bounded real sequence converges iff its
  $\omega$-limit set is a singleton.
- `isPreconnected_seqOmegaLimit_of_tendsto_succ_sub`,
  `exists_Icc_eq_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub`: connectedness and
  closed-interval characterization $\omega(\{x_n\}) = [a, b]$ when $x_{n+1} - x_n \to 0$.
- `exists_isFixedPt_Icc`, `nonempty_fixedPointsOn_Icc`: existence of a fixed point for any
  continuous self-map of $[0, 1]$.

## Source correspondence

- `GJM_2026.tex` (`arXiv:2504.16154v2`), Section 1 (IVT fixed-point
  existence on $[0, 1]$), Section 2 Definition 2.1 ($\omega(\{x_n\})$), and Lemma 2.1.
-/

public section

namespace Papers.arxiv_2504_16154

open Filter Set
open scoped Topology omegaLimit

section Basic

/-- The $\omega$-limit set $\omega(\{x_n\}) \subseteq \mathbb{R}$ of a real sequence
$x : \mathbb{N} \to \mathbb{R}$, defined via `Mathlib`'s `omegaLimit` along `Filter.atTop`. -/
def seqOmegaLimit (x : ℕ → ℝ) : Set ℝ :=
  ω atTop (fun n (_ : Unit) ↦ x n) {()}

/-- Definitional equality for `seqOmegaLimit`. -/
theorem seqOmegaLimit_def (x : ℕ → ℝ) :
    seqOmegaLimit x = ω atTop (fun n (_ : Unit) ↦ x n) {()} := (rfl)

/-- A real number $z$ lies in $\omega(\{x_n\})$ if and only if $z$ is a map cluster point of $x$
along `Filter.atTop`. -/
@[simp, grind =]
theorem mem_seqOmegaLimit_iff {x : ℕ → ℝ} {z : ℝ} :
    z ∈ seqOmegaLimit x ↔ MapClusterPt z atTop x :=
  mem_omegaLimit_singleton_iff_mapClusterPt (f := atTop) (ϕ := fun n (_ : Unit) ↦ x n) () z

/-- Membership in $\omega(\{x_n\})$ in terms of frequent visits to every neighborhood of $z$. -/
theorem mem_seqOmegaLimit_iff_frequently {x : ℕ → ℝ} {z : ℝ} :
    z ∈ seqOmegaLimit x ↔ ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, x n ∈ U :=
  mem_seqOmegaLimit_iff.trans mapClusterPt_iff_frequently

/-- Membership in $\omega(\{x_n\})$ in $\varepsilon$-$N$ form: $z \in \omega(\{x_n\})$ if and only
if $|x_n - z| < \varepsilon$ holds for arbitrarily large indices $n$. -/
theorem mem_seqOmegaLimit_iff_forall_abs_sub_lt {x : ℕ → ℝ} {z : ℝ} :
    z ∈ seqOmegaLimit x ↔ ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |x n - z| < ε := by
  rw [mem_seqOmegaLimit_iff, Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  simp only [frequently_atTop, Metric.mem_ball, Real.dist_eq]

/-- Sequential characterization of $\omega(\{x_n\})$: $z \in \omega(\{x_n\})$ if and only if $z$
is the limit of some subsequence $(x_{\varphi(k)})$ with $\varphi$ strictly increasing. -/
theorem mem_seqOmegaLimit_iff_exists_subseq {x : ℕ → ℝ} {z : ℝ} :
    z ∈ seqOmegaLimit x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by
  rw [mem_seqOmegaLimit_iff]
  refine ⟨fun hz ↦ hz.tendsto_subseq, ?_⟩
  rintro ⟨φ, hφ_mono, hφ_lim⟩
  exact hφ_lim.mapClusterPt.of_comp hφ_mono.tendsto_atTop

/-- Tail-closure intersection characterization: $\omega(\{x_n\})$ equals the intersection over
$n \in \mathbb{N}$ of the closures $\overline{\{x_m : m \ge n\}}$. -/
theorem seqOmegaLimit_eq_iInter_closure (x : ℕ → ℝ) :
    seqOmegaLimit x = ⋂ n : ℕ, closure (x '' Ici n) := by
  ext z
  rw [mem_seqOmegaLimit_iff, mem_iInter, mapClusterPt_atTop_iff_forall_mem_closure]

/-- The $\omega$-limit set of any real sequence is closed in $\mathbb{R}$. -/
theorem isClosed_seqOmegaLimit (x : ℕ → ℝ) : IsClosed (seqOmegaLimit x) :=
  isClosed_omegaLimit atTop (fun n (_ : Unit) ↦ x n) {()}

/-- Every $\omega$-limit set is contained in the closure of the tail image $\{x_m : m \ge n\}$. -/
theorem seqOmegaLimit_subset_closure_Ici (x : ℕ → ℝ) (n : ℕ) :
    seqOmegaLimit x ⊆ closure (x '' Ici n) := by
  rw [seqOmegaLimit_eq_iInter_closure]
  exact iInter_subset _ n

/-- Every $\omega$-limit set is contained in the closure of the range of $x$. -/
theorem seqOmegaLimit_subset_closure_range (x : ℕ → ℝ) :
    seqOmegaLimit x ⊆ closure (range x) := by
  simpa using seqOmegaLimit_subset_closure_Ici x 0

/-- If a sequence eventually stays in a closed set $s$, then $\omega(\{x_n\}) \subseteq s$. -/
theorem seqOmegaLimit_subset_of_isClosed_of_eventually_mem {x : ℕ → ℝ} {s : Set ℝ}
    (hs : IsClosed s) (hx : ∀ᶠ n in atTop, x n ∈ s) : seqOmegaLimit x ⊆ s :=
  fun _ hz ↦ hs.mem_of_mapClusterPt (mem_seqOmegaLimit_iff.mp hz) hx

/-- The limit of a convergent sequence belongs to its $\omega$-limit set. -/
theorem mem_seqOmegaLimit_of_tendsto {x : ℕ → ℝ} {z : ℝ} (h : Tendsto x atTop (𝓝 z)) :
    z ∈ seqOmegaLimit x :=
  mem_seqOmegaLimit_iff.mpr h.mapClusterPt

/-- The limit of any subsequence along a strictly increasing index map belongs to
$\omega(\{x_n\})$. -/
theorem mem_seqOmegaLimit_of_subseq {x : ℕ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : ℝ}
    (h : Tendsto (x ∘ φ) atTop (𝓝 z)) : z ∈ seqOmegaLimit x :=
  mem_seqOmegaLimit_iff_exists_subseq.mpr ⟨φ, hφ, h⟩

/-- Eventually equal sequences have identical $\omega$-limit sets. -/
theorem seqOmegaLimit_eq_of_eventuallyEq {x y : ℕ → ℝ} (hxy : x =ᶠ[atTop] y) :
    seqOmegaLimit x = seqOmegaLimit y := by
  ext z
  simp only [mem_seqOmegaLimit_iff, hxy.mapClusterPt_iff]

end Basic

section BoundedAndConvergence

/-- The $\omega$-limit set of a bounded real sequence is nonempty. -/
theorem nonempty_seqOmegaLimit_of_isBounded {x : ℕ → ℝ} (hbdd : Bornology.IsBounded (range x)) :
    (seqOmegaLimit x).Nonempty := by
  obtain ⟨z, _, φ, hφ_mono, hφ_lim⟩ := tendsto_subseq_of_bounded hbdd mem_range_self
  exact ⟨z, mem_seqOmegaLimit_of_subseq hφ_mono hφ_lim⟩

/-- The $\omega$-limit set of a bounded real sequence is compact. -/
theorem isCompact_seqOmegaLimit_of_isBounded {x : ℕ → ℝ} (hbdd : Bornology.IsBounded (range x)) :
    IsCompact (seqOmegaLimit x) :=
  hbdd.isCompact_closure.of_isClosed_subset (isClosed_seqOmegaLimit x)
    (seqOmegaLimit_subset_closure_range x)

/-- The $\omega$-limit set of a bounded real sequence is bounded below. -/
theorem bddBelow_seqOmegaLimit_of_isBounded {x : ℕ → ℝ} (hbdd : Bornology.IsBounded (range x)) :
    BddBelow (seqOmegaLimit x) :=
  (isCompact_seqOmegaLimit_of_isBounded hbdd).bddBelow

/-- The $\omega$-limit set of a bounded real sequence is bounded above. -/
theorem bddAbove_seqOmegaLimit_of_isBounded {x : ℕ → ℝ} (hbdd : Bornology.IsBounded (range x)) :
    BddAbove (seqOmegaLimit x) :=
  (isCompact_seqOmegaLimit_of_isBounded hbdd).bddAbove

/-- If $x$ is bounded and $\omega(\{x_n\}) = \{L\}$, then $x_n \to L$ as $n \to \infty$. -/
theorem tendsto_of_seqOmegaLimit_eq_singleton {x : ℕ → ℝ} (hbdd : Bornology.IsBounded (range x))
    {L : ℝ} (hω : seqOmegaLimit x = {L}) : Tendsto x atTop (𝓝 L) := by
  refine hbdd.isCompact_closure.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n)) fun z _ hz ↦ ?_
  have hzω : z ∈ seqOmegaLimit x := mem_seqOmegaLimit_iff.mpr hz
  rw [hω, mem_singleton_iff] at hzω
  exact hzω

/-- If $x_n \to L$ as $n \to \infty$, then $\omega(\{x_n\}) = \{L\}$. -/
theorem seqOmegaLimit_eq_singleton_of_tendsto {x : ℕ → ℝ} {L : ℝ}
    (h : Tendsto x atTop (𝓝 L)) : seqOmegaLimit x = {L} := by
  ext z
  rw [mem_seqOmegaLimit_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ h.mapClusterPt⟩
  exact eq_of_nhds_neBot (ClusterPt.mono hz h).neBot

/-- A bounded real sequence converges in $\mathbb{R}$ if and only if its $\omega$-limit set is a
singleton. -/
theorem tendsto_iff_seqOmegaLimit_eq_singleton {x : ℕ → ℝ}
    (hbdd : Bornology.IsBounded (range x)) :
    (∃ L : ℝ, Tendsto x atTop (𝓝 L)) ↔ ∃ L : ℝ, seqOmegaLimit x = {L} :=
  ⟨fun ⟨L, h⟩ ↦ ⟨L, seqOmegaLimit_eq_singleton_of_tendsto h⟩,
   fun ⟨L, h⟩ ↦ ⟨L, tendsto_of_seqOmegaLimit_eq_singleton hbdd h⟩⟩

end BoundedAndConvergence

section ConnectednessAndInterval

/-- If $x_{n+1} - x_n \to 0$ as $n \to \infty$, then $\omega(\{x_n\})$ is preconnected in
$\mathbb{R}$ (equivalently, order-connected). -/
theorem isPreconnected_seqOmegaLimit_of_tendsto_succ_sub {x : ℕ → ℝ}
    (hdiff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    IsPreconnected (seqOmegaLimit x) := by
  rw [isPreconnected_iff_ordConnected, ordConnected_iff]
  intro a ha b hb _hab c hc
  rcases eq_or_lt_of_le hc.1 with rfl | hac
  · exact ha
  rcases eq_or_lt_of_le hc.2 with rfl | hcb
  · exact hb
  rw [mem_seqOmegaLimit_iff_forall_abs_sub_lt] at ha hb ⊢
  intro ε hε N
  have hdiff' : ∀ᶠ n in atTop, |x (n + 1) - x n| < ε := by
    have ht := Metric.tendsto_atTop.mp hdiff ε hε
    refine eventually_atTop.mpr ?_
    obtain ⟨N₀, hN₀⟩ := ht
    exact ⟨N₀, fun n hn ↦ by simpa [Real.dist_eq] using hN₀ n hn⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdiff'
  obtain ⟨n₁, hn₁_ge, hn₁_lt⟩ := ha (c - a) (sub_pos.mpr hac) (max N N₀)
  obtain ⟨n₂, hn₂_ge, hn₂_lt⟩ := hb (b - c) (sub_pos.mpr hcb) n₁
  have hx₁_lt : x n₁ < c := by linarith [abs_lt.mp hn₁_lt]
  have hx₂_gt : c < x n₂ := by linarith [abs_lt.mp hn₂_lt]
  let P : ℕ → Prop := fun k ↦ n₁ ≤ k ∧ c < x k
  classical
  have hex : ∃ k, P k := ⟨n₂, hn₂_ge, hx₂_gt⟩
  let m : ℕ := Nat.find hex
  have hm_spec : P m := Nat.find_spec hex
  have hm_gt : n₁ < m := by
    rcases eq_or_lt_of_le hm_spec.1 with h_eq | h_lt
    · exfalso
      have hgt : c < x n₁ := h_eq ▸ hm_spec.2
      linarith
    · exact h_lt
  set k : ℕ := m - 1
  have hk_eq : k + 1 = m := Nat.sub_add_cancel hm_gt.pos
  have hk_ge_n₁ : n₁ ≤ k := Nat.le_sub_one_of_lt hm_gt
  have hk_not : ¬ P k := Nat.find_min hex (Nat.sub_lt (Nat.zero_lt_of_lt hm_gt) zero_lt_one)
  have hxk_le : x k ≤ c := by
    by_contra hnot
    push Not at hnot
    exact hk_not ⟨hk_ge_n₁, hnot⟩
  have hxk_succ_gt : c < x (k + 1) := by rw [hk_eq]; exact hm_spec.2
  have hk_ge_N : N ≤ k := (le_max_left N N₀).trans (hn₁_ge.trans hk_ge_n₁)
  have hk_ge_N₀ : N₀ ≤ k := (le_max_right N N₀).trans (hn₁_ge.trans hk_ge_n₁)
  have hstep : |x (k + 1) - x k| < ε := hN₀ k hk_ge_N₀
  refine ⟨k, hk_ge_N, ?_⟩
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp hstep]

/-- If $x$ is bounded and $x_{n+1} - x_n \to 0$, then $\omega(\{x_n\})$ is connected. -/
theorem isConnected_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub {x : ℕ → ℝ}
    (hbdd : Bornology.IsBounded (range x))
    (hdiff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    IsConnected (seqOmegaLimit x) :=
  ⟨nonempty_seqOmegaLimit_of_isBounded hbdd,
    isPreconnected_seqOmegaLimit_of_tendsto_succ_sub hdiff⟩

/-- If $x$ is bounded and $x_{n+1} - x_n \to 0$, then $\omega(\{x_n\})$ equals the closed
interval $[\inf \omega(\{x_n\}), \sup \omega(\{x_n\})]$. -/
theorem seqOmegaLimit_eq_Icc_sInf_sSup_of_isBounded_of_tendsto_succ_sub {x : ℕ → ℝ}
    (hbdd : Bornology.IsBounded (range x))
    (hdiff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    seqOmegaLimit x = Icc (sInf (seqOmegaLimit x)) (sSup (seqOmegaLimit x)) :=
  eq_Icc_of_connected_compact
    (isConnected_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub hbdd hdiff)
    (isCompact_seqOmegaLimit_of_isBounded hbdd)

/-- If $x$ is bounded and $x_{n+1} - x_n \to 0$, then there exist real numbers $a \le b$ such that
$\omega(\{x_n\}) = [a, b]$. -/
theorem exists_Icc_eq_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub {x : ℕ → ℝ}
    (hbdd : Bornology.IsBounded (range x))
    (hdiff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    ∃ a b : ℝ, a ≤ b ∧ seqOmegaLimit x = Icc a b := by
  refine ⟨sInf (seqOmegaLimit x), sSup (seqOmegaLimit x), ?_,
    seqOmegaLimit_eq_Icc_sInf_sSup_of_isBounded_of_tendsto_succ_sub hbdd hdiff⟩
  exact csInf_le_csSup (nonempty_seqOmegaLimit_of_isBounded hbdd)
    (bddBelow_seqOmegaLimit_of_isBounded hbdd) (bddAbove_seqOmegaLimit_of_isBounded hbdd)

end ConnectednessAndInterval

section UnitIntervalAndFixedPoint

/-- Any sequence taking values in a closed bounded interval $[a, b]$ has bounded range. -/
theorem isBounded_range_of_mem_Icc_bounds {a b : ℝ} {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc a b) :
    Bornology.IsBounded (range x) :=
  (Metric.isBounded_Icc a b).subset (range_subset_iff.mpr hx)

/-- Any sequence taking values in $[0, 1]$ has bounded range. -/
theorem isBounded_range_of_mem_Icc {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc 0 1) :
    Bornology.IsBounded (range x) :=
  isBounded_range_of_mem_Icc_bounds hx

/-- If a sequence takes values in $[a, b]$, then $\omega(\{x_n\}) \subseteq [a, b]$. -/
theorem seqOmegaLimit_subset_Icc_of_mem_Icc_bounds {a b : ℝ} {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Icc a b) : seqOmegaLimit x ⊆ Icc a b :=
  seqOmegaLimit_subset_of_isClosed_of_eventually_mem isClosed_Icc (Eventually.of_forall hx)

/-- If a sequence takes values in $[0, 1]$, then $\omega(\{x_n\}) \subseteq [0, 1]$. -/
theorem seqOmegaLimit_subset_Icc_of_mem_Icc {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc 0 1) :
    seqOmegaLimit x ⊆ Icc 0 1 :=
  seqOmegaLimit_subset_Icc_of_mem_Icc_bounds hx

/-- If $(x_n)$ lies in $[0, 1]$ and $x_{n+1} - x_n \to 0$, then $\omega(\{x_n\}) = [a, b]$ for
some $0 \le a \le b \le 1$. -/
theorem exists_Icc_subset_Icc_eq_seqOmegaLimit_of_mem_Icc_of_tendsto_succ_sub {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Icc 0 1) (hdiff : Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ seqOmegaLimit x = Icc a b := by
  obtain ⟨a, b, hab, hω⟩ := exists_Icc_eq_seqOmegaLimit_of_isBounded_of_tendsto_succ_sub
    (isBounded_range_of_mem_Icc hx) hdiff
  have hsub : Icc a b ⊆ Icc 0 1 := hω ▸ seqOmegaLimit_subset_Icc_of_mem_Icc hx
  have ha : 0 ≤ a := (hsub (left_mem_Icc.mpr hab)).1
  have hb : b ≤ 1 := (hsub (right_mem_Icc.mpr hab)).2
  exact ⟨a, b, ha, hab, hb, hω⟩

/-- Every continuous self-map $f : [0, 1] \to [0, 1]$ has at least one fixed point in $[0, 1]$. -/
theorem exists_isFixedPt_Icc {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) : ∃ p ∈ Icc 0 1, Function.IsFixedPt f p :=
  exists_mem_Icc_isFixedPt_of_mapsTo hf_cont zero_le_one hf_maps

/-- For every continuous self-map $f : [0, 1] \to [0, 1]$, the subset fixed-point locus
`fixedPointsOn (Icc 0 1) f` is nonempty. -/
theorem nonempty_fixedPointsOn_Icc {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) : (fixedPointsOn (Icc 0 1) f).Nonempty := by
  obtain ⟨p, hp, hfp⟩ := exists_isFixedPt_Icc hf_cont hf_maps
  exact ⟨p, hp, hfp⟩

end UnitIntervalAndFixedPoint

end Papers.arxiv_2504_16154
