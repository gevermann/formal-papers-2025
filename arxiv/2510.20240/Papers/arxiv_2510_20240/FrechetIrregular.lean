module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Papers.arxiv_2510_20240.ChaosHierarchy
public import Papers.arxiv_2510_20240.Hyperspace

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Real.Cardinality

/-!
# Fréchet-Space Linear Dynamics, Irregular Vectors, and Hypercyclic Shift Witness

This module formalizes the Fréchet-space linear dynamics foundations and external operator-chaos
pillars used in Section 5.2 of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and
Antoni López-Martínez (`arXiv:2510.20240v2`), together with a concrete infinite-dimensional
hypercyclic weighted-shift realization on $\ell^2(\mathbb{N}, \mathbb{R})$:
1. **Null-suborbit sets and equicontinuity**: `nullSuborbitSet`, its `proximalLimInf` equivalence,
   metric equicontinuity `IsEquicontinuousSys` (bridged to Mathlib's `UniformEquicontinuous`),
   reduction to neighborhoods of $0$, full-orbit convergence of null-suborbit vectors under
   equicontinuity, and uniform convergence to $0$ on $X$ and `NonemptyCompacts X` when
   $\mathrm{span}(NS(T))$ is dense and $(X, T)$ is equicontinuous.
2. **Irregular vectors and Bernardes--Bonilla--Müller--Peris criteria on Fréchet spaces**:
   seminorm characterization of von Neumann unboundedness, irregular vectors `IsIrregularVector`,
   the uncountable uniform Li-Yorke scrambled ray $\{\lambda x : \lambda \in (0, 1)\}$, and Baire /
   closed-cyclic-subspace existence of irregular vectors when $\mathrm{span}(NS(T))$ is dense and
   $(X, T)$ is not equicontinuous.
3. **Hypercyclicity consequences and Rolewicz's operator on $\ell^2(\mathbb{N}, \mathbb{R})$**:
   non-equicontinuity and shared subsequence density for hypercyclic operators on nontrivial Fréchet
   spaces, together with the hypercyclic doubled backward shift `rolewiczDoubledShift`.

## Main declarations

- `nullSuborbitSet`, `nullSuborbitSet_def`,
  `mem_nullSuborbitSet_iff`, `zero_mem_nullSuborbitSet`,
  `zero_mem_nullSuborbitSet_clm`,
  `mem_nullSuborbitSet_iff_proximalLimInf_eq_zero`,
  `IsEquicontinuousSys`, `isEquicontinuousSys_def`,
  `isEquicontinuousSys_iff`, `isEquicontinuousSys_iff_uniformEquicontinuous`, `dist_sub_zero_eq`,
  `isLiYorkePair_clm_iff`, `isLiYorkeChaotic_clm_iff`,
  `isEquicontinuousSys_clm_iff_at_zero`,
  `nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys`,
  `tendsto_zero_of_dense_nullSuborbitSet_of_isEquicontinuousSys`,
  `tendsto_hyperMap_zero_of_tendsto_zero_of_isEquicontinuousSys`,
  `tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys`.
- `IsIrregularVector`, `isIrregularVector_def`,
  `isIrregularVector_iff`, `IsIrregularVector.ne_zero`,
  `not_isVonNBounded_range_iff_exists_seminorm`,
  `IsIrregularVector.exists_isUniformLiYorkeScrambledSet_Ioo`,
  `IsIrregularVector.isUniformLiYorkeChaotic`,
  `exists_isIrregularVector_of_dense_not_isEquicontinuousSys`,
  `exists_isIrregularVector_of_dense_span_not_isEquicontinuousSys`,
  `isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys`.
- `exists_strictMono_dense_tendsto_zero_of_isHypercyclic`,
  `not_isEquicontinuousSys_of_isHypercyclic`,
  `isUniformLiYorkeChaotic_of_isHypercyclic`,
  `rolewiczDoubledShift`, `rolewiczDoubledShift_def`,
  `rolewiczDoubledShift_apply`, `rolewiczDoubledShift_pow_apply`,
  `not_finiteDimensional_lp_two_real`, `isHypercyclic_rolewiczShift`,
  `not_isEquicontinuousSys_rolewiczShift`,
  `exists_isIrregularVector_rolewiczShift`,
  `isUniformLiYorkeChaotic_rolewiczShift`.

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 5.2:
- Lines 1329–1334 ($NS(T)$ and equicontinuity): `nullSuborbitSet`,
  `mem_nullSuborbitSet_iff_proximalLimInf_eq_zero`, `IsEquicontinuousSys`, `dist_sub_zero_eq`,
  `isEquicontinuousSys_clm_iff_at_zero`.
- `\label{Lem:equicontinuous}` (lines 1337–1353):
  `nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys`,
  `tendsto_zero_of_dense_nullSuborbitSet_of_isEquicontinuousSys`,
  `tendsto_hyperMap_zero_of_tendsto_zero_of_isEquicontinuousSys`,
  `tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys`.
- Proof of `\label{The:operators}`(a) (lines 1427–1431): `IsIrregularVector`,
  `not_isVonNBounded_range_iff_exists_seminorm`,
  `IsIrregularVector.exists_isUniformLiYorkeScrambledSet_Ioo`,
  `IsIrregularVector.isUniformLiYorkeChaotic`,
  `exists_isIrregularVector_of_dense_not_isEquicontinuousSys`,
  `exists_isIrregularVector_of_dense_span_not_isEquicontinuousSys`,
  `isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys`.
- Lines 1451–1458 (hypercyclicity and weighted shifts):
  `exists_strictMono_dense_tendsto_zero_of_isHypercyclic`,
  `not_isEquicontinuousSys_of_isHypercyclic`, `isUniformLiYorkeChaotic_of_isHypercyclic`,
  `rolewiczDoubledShift`, `isHypercyclic_rolewiczShift`.

## Formalization Notes

None.
-/

@[expose] public section

open TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_20240

private lemma one_div_add_one_lt_of_ge {ε : ℝ} (hε : 0 < ε) {K k : ℕ}
    (hK : 1 / ε < (K : ℝ)) (hk : K ≤ k) : 1 / ((k : ℝ) + 1) < ε := by
  have hk_real : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have h1 : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### Null-suborbit vectors and metric equicontinuity -/

section NullSuborbitSet

/-- Set $NS(f)$ of points in $X$ whose forward $f$-orbit admits a subsequence converging to $0$. -/
def nullSuborbitSet {X : Type*} [TopologicalSpace X] [Zero X] (f : X → X) : Set X :=
  {x : X | ∃ n : ℕ → ℕ, StrictMono n ∧
    Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (nhds 0)}

/-- Definitional equality for `nullSuborbitSet`. -/
lemma nullSuborbitSet_def {X : Type*} [TopologicalSpace X] [Zero X] (f : X → X) :
    nullSuborbitSet f = {x : X | ∃ n : ℕ → ℕ, StrictMono n ∧
      Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (nhds 0)} := rfl

@[simp, grind =]
lemma mem_nullSuborbitSet_iff {X : Type*} [TopologicalSpace X] [Zero X] {f : X → X} {x : X} :
    x ∈ nullSuborbitSet f ↔ ∃ n : ℕ → ℕ, StrictMono n ∧
      Filter.Tendsto (fun k ↦ f^[n k] x) Filter.atTop (nhds 0) := Iff.rfl

/-- If $f(0) = 0$, then $0 \in NS(f)$. -/
theorem zero_mem_nullSuborbitSet {X : Type*} [TopologicalSpace X] [Zero X] {f : X → X}
    (hf : f 0 = 0) : (0 : X) ∈ nullSuborbitSet f :=
  ⟨id, strictMono_id, tendsto_const_nhds.congr fun k ↦ (Function.iterate_fixed hf k).symm⟩

/-- For any continuous linear endomorphism $T$, the zero vector belongs to $NS(T)$. -/
theorem zero_mem_nullSuborbitSet_clm {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) : (0 : X) ∈ nullSuborbitSet (⇑T) :=
  zero_mem_nullSuborbitSet T.map_zero

/-- On a metric space with $f(0) = 0$, a point $x$ belongs to $NS(f)$ if and only if
$\mathrm{proximalLimInf}\ f\ x\ 0 = 0$. -/
theorem mem_nullSuborbitSet_iff_proximalLimInf_eq_zero {X : Type*} [MetricSpace X] [Zero X]
    {f : X → X} (hf : f 0 = 0) {x : X} :
    x ∈ nullSuborbitSet f ↔ proximalLimInf f x 0 = 0 := by
  rw [mem_nullSuborbitSet_iff, proximalLimInf_eq_zero_iff]
  simp_rw [Function.iterate_fixed hf]
  constructor
  · rintro ⟨n, hn_mono, hlim⟩ δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    exact Filter.frequently_atTop.mpr fun N ↦
      ⟨n (max K N), (le_max_right K N).trans (hn_mono.id_le _), hK _ (le_max_left K N)⟩
  · intro hfreq
    have hstep : ∀ prev k : ℕ, ∃ m : ℕ, prev < m ∧ dist (f^[m] x) 0 < 1 / ((k : ℝ) + 1) :=
      fun prev k ↦ Filter.frequently_atTop.mp
        (hfreq (1 / ((k : ℝ) + 1)) (by positivity)) (prev + 1)
    let n : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hstep 0 0))
      (fun j prev ↦ Classical.choose (hstep prev (j + 1))) k
    have hn0 := Classical.choose_spec (hstep 0 0)
    have hnsucc : ∀ j : ℕ, n j < n (j + 1) ∧
        dist (f^[n (j + 1)] x) 0 < 1 / (((j + 1 : ℕ) : ℝ) + 1) :=
      fun j ↦ Classical.choose_spec (hstep (n j) (j + 1))
    refine ⟨n, strictMono_nat_of_lt_succ (fun j ↦ (hnsucc j).1),
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist_k : dist (f^[n k] x) 0 < 1 / ((k : ℝ) + 1) := by
      cases k with | zero => exact hn0.2 | succ j => exact (hnsucc j).2
    exact hdist_k.trans (one_div_add_one_lt_of_ge hε hK hk)

end NullSuborbitSet

section Equicontinuity

/-- Metric equicontinuity of the iterate family $\{f^n : n \ge 1\}$: for every $\varepsilon > 0$
there exists $\delta > 0$ such that $\mathrm{dist}(x, y) < \delta$ implies
$\mathrm{dist}(f^n x, f^n y) < \varepsilon$ for all $n \ge 1$. -/
def IsEquicontinuousSys {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, 1 ≤ n → dist (f^[n] x) (f^[n] y) < ε

/-- Definitional equality for `IsEquicontinuousSys`. -/
lemma isEquicontinuousSys_def {X : Type*} [MetricSpace X] (f : X → X) :
    IsEquicontinuousSys f = (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∀ n : ℕ, 1 ≤ n → dist (f^[n] x) (f^[n] y) < ε) := rfl

@[simp, grind =]
lemma isEquicontinuousSys_iff {X : Type*} [MetricSpace X] {f : X → X} :
    IsEquicontinuousSys f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∀ n : ℕ, 1 ≤ n → dist (f^[n] x) (f^[n] y) < ε := Iff.rfl

/-- Equivalence between `IsEquicontinuousSys f` and `UniformEquicontinuous` of the positive-iterate
family `fun n : {n : ℕ // 1 ≤ n} ↦ f^[n.1]`. -/
theorem isEquicontinuousSys_iff_uniformEquicontinuous {X : Type*} [MetricSpace X] (f : X → X) :
    IsEquicontinuousSys f ↔ UniformEquicontinuous (fun n : {n : ℕ // 1 ≤ n} ↦ f^[n.1]) := by
  rw [isEquicontinuousSys_iff, Metric.uniformEquicontinuous_iff]
  simp only [Subtype.forall]

/-- Translation invariance of distance on an additive commutative group with isometric translations:
$\mathrm{dist}(x, y) = \mathrm{dist}(x - y, 0)$. -/
theorem dist_sub_zero_eq {X : Type*} [AddCommGroup X] [MetricSpace X] [IsIsometricVAdd X X]
    (x y : X) : dist x y = dist (x - y) 0 := by
  rw [← dist_sub_right x y y, sub_self]

/-- Equivalence between metric `IsLiYorkePair (⇑T)` and topological `Dynamics.IsLiYorkePair T` on a
metric module with translation-invariant metric. -/
theorem isLiYorkePair_clm_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] [IsIsometricVAdd X X] (T : X →L[𝕜] X) (x y : X) :
    IsLiYorkePair (⇑T) x y ↔ Dynamics.IsLiYorkePair T x y := by
  rw [isLiYorkePair_iff, proximalLimInf_eq_zero_iff, pos_asymptoticLimSup_iff,
    Dynamics.isLiYorkePair_iff_frequently]
  refine and_congr ?_ ?_
  · refine ⟨fun h V hV ↦ ?_, fun h δ hδ ↦ ?_⟩
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hV
      exact (h δ hδ).mono fun n hn ↦ hsub (by
        rw [Metric.mem_ball, Dynamics.clm_pow_apply_eq_iterate,
          Dynamics.clm_pow_apply_eq_iterate, ← dist_sub_zero_eq]
        exact hn)
    · exact (h _ (Metric.ball_mem_nhds 0 hδ)).mono fun n hn ↦ by
        rw [Metric.mem_ball, Dynamics.clm_pow_apply_eq_iterate,
          Dynamics.clm_pow_apply_eq_iterate, ← dist_sub_zero_eq] at hn
        exact hn
  · refine ⟨fun ⟨δ, hδ, hfreq⟩ ↦ ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, ?_⟩,
        fun ⟨U, hU, hfreq⟩ ↦ ?_⟩
    · exact hfreq.mono fun n hn hmem ↦ not_lt_of_ge hn (by
        rw [Metric.mem_ball, Dynamics.clm_pow_apply_eq_iterate,
          Dynamics.clm_pow_apply_eq_iterate, ← dist_sub_zero_eq] at hmem
        exact hmem)
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
      refine ⟨δ, hδ, hfreq.mono fun n hn ↦ not_lt.mp fun hlt ↦ hn (hsub ?_)⟩
      rw [Metric.mem_ball, Dynamics.clm_pow_apply_eq_iterate,
        Dynamics.clm_pow_apply_eq_iterate, ← dist_sub_zero_eq]
      exact hlt

/-- Equivalence between metric `IsLiYorkeChaotic (⇑T)` and topological `Dynamics.IsLiYorkeChaotic T`
on a metric module with translation-invariant metric. -/
theorem isLiYorkeChaotic_clm_iff {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [MetricSpace X] [IsIsometricVAdd X X] (T : X →L[𝕜] X) :
    IsLiYorkeChaotic (⇑T) ↔ Dynamics.IsLiYorkeChaotic T := by
  simp only [isLiYorkeChaotic_iff, isLiYorkeScrambledSet_iff, Dynamics.isLiYorkeChaotic_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h _ hx _ hy hne ↦ (isLiYorkePair_clm_iff T _ _).mp (h hx hy hne),
     fun h _ hx _ hy hne ↦ (isLiYorkePair_clm_iff T _ _).mpr (h hx hy hne)⟩

private def tendstoZeroSubmodule {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousConstSMul 𝕜 X] (T : X →L[𝕜] X) :
    Submodule 𝕜 X where
  carrier := {x : X | Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] x) Filter.atTop (nhds 0)}
  zero_mem' := by
    change Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] (0 : X)) Filter.atTop (nhds 0)
    exact tendsto_const_nhds.congr fun n ↦ (Function.iterate_fixed T.map_zero n).symm
  add_mem' {u v} hu hv := by
    change Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] (u + v)) Filter.atTop (nhds 0)
    have hsum : Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] u + (⇑T)^[n] v) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hu.add hv
    exact hsum.congr fun n ↦ by
      rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate,
        ← map_add, Dynamics.clm_pow_apply_eq_iterate]
  smul_mem' c {u} hu := by
    change Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] (c • u)) Filter.atTop (nhds 0)
    have hsmul := ((continuous_const_smul c).tendsto (0 : X)).comp hu
    rw [smul_zero] at hsmul
    exact hsmul.congr fun n ↦ by
      rw [Function.comp_apply, ← Dynamics.clm_pow_apply_eq_iterate, ← map_smul,
        Dynamics.clm_pow_apply_eq_iterate]

/-- If $(T^n x)_{n \in \mathbb{N}}$ converges to $0$ for every $x \in X$ and $(X, T)$ is
equicontinuous, then $\overline{T}^n(K) \to \{0\}$ in Hausdorff distance for every
$K \in \mathcal{K}(X)$. -/
theorem tendsto_hyperMap_zero_of_tendsto_zero_of_isEquicontinuousSys
    {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X] {T : X →L[𝕜] X}
    (h0 : ∀ x : X, Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] x) Filter.atTop (nhds 0))
    (hT : IsEquicontinuousSys (⇑T)) (K : NonemptyCompacts X) :
    Filter.Tendsto
      (fun n : ℕ ↦ dist ((⇑(hyperMap (⟨T, T.continuous⟩ : C(X, X))))^[n] K) (singletonCompact 0))
      Filter.atTop (nhds 0) := by
  let f : C(X, X) := ⟨T, T.continuous⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hequi⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨F, hF_cov⟩ := K.isCompact.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : X) δ) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self hδ⟩)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (F.eventually_all.mpr fun x _ ↦
    (h0 (x : X)).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  obtain ⟨y, hy_mem, hdist_eq, -⟩ :=
    exists_mem_dist_singletonCompact_eq (0 : X) ((⇑(hyperMap f))^[n] K)
  have hy_set : y ∈ (((⇑(hyperMap f))^[n] K : NonemptyCompacts X) : Set X) := hy_mem
  rw [coe_iterate_hyperMap_apply] at hy_set
  obtain ⟨z, hzK, rfl⟩ := hy_set
  obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF_cov hzK)
  rw [hdist_eq, dist_comm]
  have h1 : dist ((⇑T)^[n] z) ((⇑T)^[n] (x : X)) < ε / 2 :=
    hequi z (x : X) (Metric.mem_ball.mp hzx) n ((le_max_right N₀ 1).trans hn)
  have h2 : dist ((⇑T)^[n] (x : X)) 0 < ε / 2 := hN₀ n ((le_max_left N₀ 1).trans hn) x hxF
  change dist ((⇑T)^[n] z) 0 < ε
  linarith [dist_triangle ((⇑T)^[n] z) ((⇑T)^[n] (x : X)) 0]

section LinearEquicontinuity

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsIsometricVAdd X X]

private lemma isTopologicalAddGroup_of_isIsometricVAdd : IsTopologicalAddGroup X where
  continuous_add := Metric.continuous_iff.mpr fun p ε hε ↦
    ⟨ε / 2, half_pos hε, fun q hq ↦ by
      rw [Prod.dist_eq, max_lt_iff] at hq
      calc dist (q.1 + q.2) (p.1 + p.2)
          ≤ dist (q.1 + q.2) (p.1 + q.2) + dist (p.1 + q.2) (p.1 + p.2) :=
            dist_triangle _ (p.1 + q.2) _
        _ = dist q.1 p.1 + dist q.2 p.2 := by rw [dist_add_right, dist_add_left]
        _ < ε / 2 + ε / 2 := add_lt_add hq.1 hq.2
        _ = ε := add_halves ε⟩
  continuous_neg := (IsometryEquiv.neg X).continuous

/-- For a continuous linear operator $T$ on a metric module with translation-invariant metric,
equicontinuity of $(X, T)$ is equivalent to equicontinuity at $0$. -/
theorem isEquicontinuousSys_clm_iff_at_zero (T : X →L[𝕜] X) :
    IsEquicontinuousSys (⇑T) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x 0 < δ → ∀ n : ℕ, 1 ≤ n → dist ((⇑T)^[n] x) 0 < ε := by
  rw [isEquicontinuousSys_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hdist⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx n hn ↦ by
      simpa only [Function.iterate_fixed T.map_zero n] using hdist x 0 hx n hn⟩
  · obtain ⟨δ, hδ, hdist⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hxy n hn ↦ ?_⟩
    rw [dist_sub_zero_eq] at hxy ⊢
    have hsub : (⇑T)^[n] x - (⇑T)^[n] y = (⇑T)^[n] (x - y) := by
      rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate,
        ← map_sub, Dynamics.clm_pow_apply_eq_iterate]
    rw [hsub]; exact hdist (x - y) hxy n hn

/-- Under equicontinuity of $(X, T)$, every vector in $NS(T)$ has its full forward orbit converging
to $0$. -/
theorem nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys {T : X →L[𝕜] X}
    (hT : IsEquicontinuousSys (⇑T)) :
    nullSuborbitSet (⇑T) =
      {x : X | Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] x) Filter.atTop (nhds 0)} := by
  ext x
  rw [mem_nullSuborbitSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ⟨id, strictMono_id, hx⟩⟩
  rintro ⟨seq, _, hlim⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hequi⟩ := (isEquicontinuousSys_clm_iff_at_zero T).mp hT ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (min δ ε) (lt_min hδ hε)
  refine ⟨seq K, fun N hN ↦ ?_⟩
  have hSK := hK K le_rfl
  rcases eq_or_lt_of_le hN with rfl | hlt
  · exact hSK.trans_le (min_le_right _ _)
  · rw [show (⇑T)^[N] x = (⇑T)^[N - seq K] ((⇑T)^[seq K] x) by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]]
    exact hequi _ (hSK.trans_le (min_le_left _ _)) (N - seq K) (Nat.sub_pos_of_lt hlt)

/-- If $NS(T)$ is dense in $X$ and $(X, T)$ is equicontinuous, then $(T^n x)_{n \in \mathbb{N}}$
converges to $0$ for every $x \in X$. -/
theorem tendsto_zero_of_dense_nullSuborbitSet_of_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (nullSuborbitSet (⇑T))) (hT : IsEquicontinuousSys (⇑T)) (x : X) :
    Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] x) Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hequi⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨y, hy_ball, hy_ns⟩ := Metric.dense_iff.mp hdense x δ hδ
  rw [Metric.mem_ball, dist_comm] at hy_ball
  rw [nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys hT] at hy_ns
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy_ns (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have h1 := hequi x y hy_ball n ((le_max_right N₀ 1).trans hn)
  have h2 := hN₀ n ((le_max_left N₀ 1).trans hn)
  linarith [dist_triangle ((⇑T)^[n] x) ((⇑T)^[n] y) 0]

/-- If $\mathrm{span}_{\mathbb{K}}(NS(T))$ is dense in $X$ and $(X, T)$ is equicontinuous, then
every vector orbit $(T^n x)_{n \in \mathbb{N}}$ converges to $0$ in $X$ and every compact-set orbit
$(\overline{T}^n(K))_{n \in \mathbb{N}}$ converges to $\{0\}$ in Hausdorff distance. -/
theorem tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys
    [ContinuousConstSMul 𝕜 X] {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hT : IsEquicontinuousSys (⇑T)) :
    (∀ x : X, Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] x) Filter.atTop (nhds 0)) ∧
      (∀ K : NonemptyCompacts X,
        Filter.Tendsto
          (fun n : ℕ ↦
            dist ((⇑(hyperMap (⟨T, T.continuous⟩ : C(X, X))))^[n] K) (singletonCompact 0))
          Filter.atTop (nhds 0)) := by
  have := isTopologicalAddGroup_of_isIsometricVAdd (X := X)
  have hspan_le : Submodule.span 𝕜 (nullSuborbitSet (⇑T)) ≤ tendstoZeroSubmodule T :=
    Submodule.span_le.mpr (nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys hT).subset
  have hsub : (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) ⊆ nullSuborbitSet (⇑T) :=
    (SetLike.coe_subset_coe.mpr hspan_le).trans
      (nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys hT).superset
  have h0 := tendsto_zero_of_dense_nullSuborbitSet_of_isEquicontinuousSys (hdense.mono hsub) hT
  exact ⟨h0, tendsto_hyperMap_zero_of_tendsto_zero_of_isEquicontinuousSys h0 hT⟩

end LinearEquicontinuity

end Equicontinuity

/-! ### Irregular vectors and Bernardes--Bonilla--Müller--Peris criteria on Fréchet spaces -/

section IrregularVectorDefs

/-- A vector $x \in X$ is an **irregular vector** for $T : X \to_L[\mathbb{K}] X$ if $x \in NS(T)$
and its forward orbit $\{T^n x : n \in \mathbb{N}\}$ is not von Neumann bounded in $X$. -/
def IsIrregularVector {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) : Prop :=
  x ∈ nullSuborbitSet (⇑T) ∧ ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)

/-- Definitional equality for `IsIrregularVector`. -/
lemma isIrregularVector_def {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (x : X) :
    IsIrregularVector T x = (x ∈ nullSuborbitSet (⇑T) ∧
      ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x)) := rfl

@[simp, grind =]
lemma isIrregularVector_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {x : X} :
    IsIrregularVector T x ↔
      x ∈ nullSuborbitSet (⇑T) ∧ ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) :=
  Iff.rfl

/-- Every irregular vector is nonzero. -/
theorem IsIrregularVector.ne_zero {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] {T : X →L[𝕜] X} {x : X} (hx : IsIrregularVector T x) : x ≠ 0 := by
  rintro rfl
  refine hx.2 ((Bornology.isVonNBounded_iff _).mpr fun V hV ↦ ?_)
  exact Filter.Eventually.of_forall fun c z ⟨n, hn⟩ ↦
    ⟨0, mem_of_mem_nhds hV, by simpa only [map_zero, smul_zero] using hn⟩

/-- On a polynormable space (in particular on any Fréchet space), the forward orbit of $x$ under $T$
fails to be von Neumann bounded if and only if some continuous $\mathbb{K}$-seminorm is unbounded
along $\{(T^n) x : n \in \mathbb{N}\}$. -/
theorem not_isVonNBounded_range_iff_exists_seminorm {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [PolynormableSpace 𝕜 X]
    (T : X →L[𝕜] X) (x : X) :
    ¬ Bornology.IsVonNBounded 𝕜 (Set.range fun n : ℕ ↦ (T ^ n) x) ↔
      ∃ p : Seminorm 𝕜 X, Continuous p ∧ ∀ M : ℝ, ∃ n : ℕ, M < p ((T ^ n) x) := by
  rw [(PolynormableSpace.withSeminorms 𝕜 X).isVonNBounded_iff_seminorm_bounded]
  push Not
  constructor
  · rintro ⟨⟨p, hp⟩, hunbdd⟩
    refine ⟨p, hp, fun M ↦ ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hle⟩ := hunbdd (max M 0 + 1) (by positivity)
    exact ⟨n, lt_of_lt_of_le (lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)) hle⟩
  · rintro ⟨p, hp, hunbdd⟩
    exact ⟨⟨p, hp⟩, fun r _ ↦ let ⟨n, hn⟩ := hunbdd r; ⟨(T ^ n) x, ⟨n, rfl⟩, hn.le⟩⟩

end IrregularVectorDefs

section FrechetIrregularAndChaos

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsFrechetSpace 𝕜 X] [IsIsometricVAdd X X]

/-- If $x \in X$ is an irregular vector for $T$, then the open scalar segment
$\{(\lambda : \mathbb{K}) \cdot x : \lambda \in (0, 1)\}$ is uncountable and uniformly Li-Yorke
$\varepsilon$-scrambled for some $\varepsilon > 0$. -/
theorem IsIrregularVector.exists_isUniformLiYorkeScrambledSet_Ioo {T : X →L[𝕜] X} {x : X}
    (hx : IsIrregularVector T x) :
    ∃ ε : ℝ, ¬ ((fun t : ℝ ↦ (t : 𝕜) • x) '' Set.Ioo (0 : ℝ) 1).Countable ∧
      IsUniformLiYorkeScrambledSet (⇑T) ε ((fun t : ℝ ↦ (t : 𝕜) • x) '' Set.Ioo (0 : ℝ) 1) := by
  have hx0 : x ≠ 0 := hx.ne_zero
  obtain ⟨seq, hseq_mono, hseq_lim⟩ := mem_nullSuborbitSet_iff.mp hx.1
  obtain ⟨p, hp_cont, hunbdd⟩ := (not_isVonNBounded_range_iff_exists_seminorm T x).mp hx.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (p.ball_mem_nhds hp_cont one_pos)
  let ε : ℝ := r / 2
  have hε_pos : 0 < ε := half_pos hr_pos
  have hp_dist : ∀ z : X, 1 ≤ p z → 2 * ε ≤ dist z 0 := fun z hpz ↦ by
    by_contra! hlt
    have hz_ball : z ∈ Metric.ball (0 : X) r := by
      rw [Metric.mem_ball]; dsimp only [ε] at hlt; linarith
    have hz_p : p z < 1 := by simpa only [Seminorm.mem_ball_zero] using hr_sub hz_ball
    linarith
  let φ : ℝ → X := fun t ↦ (t : 𝕜) • x
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hc0 : ((a - b : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hsmul0 : ((a - b : ℝ) : 𝕜) • x = 0 := by
      rw [RCLike.ofReal_sub, sub_smul, sub_eq_zero]; exact hab
    exact hx0 (by rw [← inv_smul_smul₀ hc0 x, hsmul0, smul_zero])
  have hpair : ∀ ⦃a : ℝ⦄, a ∈ Set.Ioo (0 : ℝ) 1 → ∀ ⦃b : ℝ⦄, b ∈ Set.Ioo (0 : ℝ) 1 → a ≠ b →
      a ≠ b → IsLiYorkeModulusPair (⇑T) ε (φ a) (φ b) := fun a _ b _ hab _ ↦ by
    let c : 𝕜 := ((a - b : ℝ) : 𝕜)
    have hc_pos : 0 < |a - b| := abs_sub_pos.mpr hab
    have hdiff : ∀ m : ℕ, dist ((⇑T)^[m] (φ a)) ((⇑T)^[m] (φ b)) = dist (c • (T ^ m) x) 0 :=
      fun m ↦ by
        rw [dist_sub_zero_eq, ← Dynamics.clm_pow_apply_eq_iterate,
          ← Dynamics.clm_pow_apply_eq_iterate, ← map_sub]
        dsimp only [φ, c]; rw [← sub_smul, RCLike.ofReal_sub, map_smul]
    refine isLiYorkeModulusPair_iff.mpr ⟨hε_pos, ?_, ?_⟩
    · refine proximalLimInf_eq_zero_iff.mpr fun δ hδ ↦ ?_
      have hc_comp := ((continuous_const_smul c).tendsto (0 : X)).comp hseq_lim
      rw [smul_zero] at hc_comp
      have hc_lim : Filter.Tendsto (fun k ↦ c • (T ^ seq k) x) Filter.atTop (nhds 0) :=
        hc_comp.congr fun k ↦ by rw [Function.comp_apply, Dynamics.clm_pow_apply_eq_iterate]
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc_lim δ hδ
      refine Filter.frequently_atTop.mpr fun N ↦
        ⟨seq (max K N), (le_max_right K N).trans (hseq_mono.id_le _), ?_⟩
      rw [hdiff]; exact hK _ (le_max_left K N)
    · refine (ofReal_le_asymptoticLimSup_iff hε_pos.le).mpr fun δ hδε ↦
        Filter.frequently_atTop.mpr fun N ↦ ?_
      have hne_range : (Finset.range (N + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      let M₀ : ℝ := (Finset.range (N + 1)).sup' hne_range (fun j ↦ p ((T ^ j) x))
      obtain ⟨m, hm⟩ := hunbdd (max M₀ (1 / |a - b|))
      have hmN : N ≤ m := by
        by_contra! hlt
        have hle : p ((T ^ m) x) ≤ M₀ :=
          Finset.le_sup' (fun j ↦ p ((T ^ j) x)) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
        linarith [le_max_left M₀ (1 / |a - b|)]
      have hp_one : 1 ≤ p (c • (T ^ m) x) := by
        rw [map_smul_eq_mul, RCLike.norm_ofReal, mul_comm]
        exact ((div_lt_iff₀ hc_pos).mp (lt_of_le_of_lt (le_max_right _ _) hm)).le
      refine ⟨m, hmN, ?_⟩
      rw [hdiff]; linarith [hp_dist (c • (T ^ m) x) hp_one]
  have hlift := image_pairwise_and_uncountable_of_inj hφ_inj hpair
  exact ⟨ε, hlift.2 (by simp), hε_pos, hlift.1 fun _ _ _ _ hne ↦ hne⟩

/-- On a Fréchet space, every continuous linear operator admitting an irregular vector is uniformly
Li-Yorke chaotic. -/
theorem IsIrregularVector.isUniformLiYorkeChaotic {T : X →L[𝕜] X} {x : X}
    (hx : IsIrregularVector T x) : IsUniformLiYorkeChaotic (⇑T) :=
  let ⟨ε, hunc, hscr⟩ := IsIrregularVector.exists_isUniformLiYorkeScrambledSet_Ioo 𝕜 hx
  ⟨ε, _, hunc, hscr⟩

/-- Baire-category existence of an irregular vector on a Fréchet space when $NS(T)$ itself is dense
and $(X, T)$ is not equicontinuous. -/
theorem exists_isIrregularVector_of_dense_not_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (nullSuborbitSet (⇑T))) (hnot : ¬ IsEquicontinuousSys (⇑T)) :
    ∃ x : X, IsIrregularVector T x := by
  have : BaireSpace X := IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := X)
  have hnot0 := hnot
  rw [isEquicontinuousSys_clm_iff_at_zero T] at hnot0; push Not at hnot0
  obtain ⟨ε₀, hε₀_pos, hbad⟩ := hnot0
  obtain ⟨p, hp_cont, hp_sub⟩ :=
    (PolynormableSpace.hasBasis_zero_ball 𝕜 X).mem_iff.mp (Metric.ball_mem_nhds (0 : X) hε₀_pos)
  have hp_ge_one : ∀ w : X, ε₀ ≤ dist w 0 → 1 ≤ p w := fun w hw ↦ by
    by_contra! hlt
    have hw_p : w ∈ p.ball 0 1 := by rwa [Seminorm.mem_ball_zero]
    linarith [Metric.mem_ball.mp (hp_sub hw_p)]
  let A : ℕ → Set X := fun m ↦
    ⋃ (n : ℕ) (_ : m ≤ n), {z : X | dist ((⇑T)^[n] z) 0 < 1 / ((m : ℝ) + 1)}
  let B : ℕ → Set X := fun M ↦ ⋃ n : ℕ, {z : X | (M : ℝ) < p ((T ^ n) z)}
  have hopenA : ∀ m : ℕ, IsOpen (A m) := fun m ↦
    isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦
      isOpen_Iio.preimage ((T.continuous.iterate n).dist continuous_const)
  have hdenseA : ∀ m : ℕ, Dense (A m) := fun m ↦
    hdense.mono fun z hz ↦ by
      obtain ⟨seq, hseq_mono, hlim⟩ := mem_nullSuborbitSet_iff.mp hz
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / ((m : ℝ) + 1)) (by positivity)
      exact Set.mem_iUnion₂.mpr
        ⟨seq (max K m), (le_max_right K m).trans (hseq_mono.id_le _), hK _ (le_max_left K m)⟩
  have hopenB : ∀ M : ℕ, IsOpen (B M) := fun M ↦
    isOpen_iUnion fun n ↦ isOpen_Ioi.preimage (hp_cont.comp (T ^ n).continuous)
  have hdenseB : ∀ M : ℕ, Dense (B M) := fun M ↦
    Metric.dense_iff.mpr fun z₀ η hη ↦ by
      let c : 𝕜 := ((2 * (M : ℝ) + 1 : ℝ) : 𝕜)
      have hc_nhds : (c • ·) ⁻¹' Metric.ball (0 : X) η ∈ nhds (0 : X) :=
        ((continuous_const_smul c).tendsto (0 : X))
          (by simpa only [smul_zero] using Metric.ball_mem_nhds (0 : X) hη)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hc_nhds
      obtain ⟨u, hu_lt, n, _, hu_far⟩ := hbad δ hδ_pos
      let v : X := c • u
      have hv_lt : dist v 0 < η := Metric.mem_ball.mp (hδ_sub (Metric.mem_ball.mpr hu_lt))
      have hp_u : 1 ≤ p ((T ^ n) u) :=
        hp_ge_one ((T ^ n) u) (by rwa [Dynamics.clm_pow_apply_eq_iterate])
      have hp_v : 2 * (M : ℝ) + 1 ≤ p ((T ^ n) v) := by
        dsimp only [v, c]
        rw [map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
        nlinarith
      by_cases hz₀ : (M : ℝ) < p ((T ^ n) z₀)
      · exact ⟨z₀, Metric.mem_ball_self hη, Set.mem_iUnion.mpr ⟨n, hz₀⟩⟩
      · refine ⟨z₀ + v, ?_, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
        · rw [Metric.mem_ball, dist_sub_zero_eq, add_sub_cancel_left]; exact hv_lt
        · rw [Set.mem_ofPred_eq]
          have hsub : p ((T ^ n) v) ≤ p ((T ^ n) (z₀ + v)) + p ((T ^ n) z₀) := by
            rw [show (T ^ n) v = (T ^ n) (z₀ + v) - (T ^ n) z₀ by
              rw [← map_sub, add_sub_cancel_left]]
            exact map_sub_le_add p _ _
          linarith [not_lt.mp hz₀]
  have : Nonempty X := ⟨0⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen_nat
    (fun m ↦ (hopenA m).inter (hopenB m))
    (fun m ↦ (hdenseA m).inter_of_isOpen_left (hdenseB m) (hopenA m))).nonempty
  refine ⟨x, isIrregularVector_iff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_nullSuborbitSet_iff_proximalLimInf_eq_zero T.map_zero, proximalLimInf_eq_zero_iff]
    intro δ hδ; simp_rw [Function.iterate_fixed T.map_zero]
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨n, hn_ge, hn_lt⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx (max N m₀)).1
    exact ⟨n, (le_max_left N m₀).trans hn_ge,
      hn_lt.trans (one_div_add_one_lt_of_ge hδ hm₀ (le_max_right N m₀))⟩
  · refine (not_isVonNBounded_range_iff_exists_seminorm T x).mpr ⟨p, hp_cont, fun R ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt R
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx M).2
    exact ⟨n, hM.trans hn⟩

/-- **Bernardes--Bonilla--Müller--Peris irregular-vector theorem on Fréchet spaces**: if
$\mathrm{span}_{\mathbb{K}}(NS(T))$ is dense in $X$ and $(X, T)$ is not equicontinuous, then $T$
admits an irregular vector in $X$. -/
theorem exists_isIrregularVector_of_dense_span_not_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hnot : ¬ IsEquicontinuousSys (⇑T)) :
    ∃ x : X, IsIrregularVector T x := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 X
  let Y₀ : X → Submodule 𝕜 X := fun y ↦ Submodule.span 𝕜 (Set.range fun r : ℕ ↦ (T ^ r) y)
  let Y : X → Submodule 𝕜 X := fun y ↦ (Y₀ y).topologicalClosure
  have hY₀_inv : ∀ (y w : X), w ∈ Y₀ y → T w ∈ Y₀ y := fun y w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, rfl⟩ := hz
      refine Submodule.subset_span ⟨r + 1, ?_⟩
      dsimp only; rw [pow_succ', mul_apply_eq_comp]
    | zero => simpa only [map_zero] using (Y₀ y).zero_mem
    | add u v _ _ hu hv => rw [map_add]; exact (Y₀ y).add_mem hu hv
    | smul c u _ hu => rw [map_smul]; exact (Y₀ y).smul_mem c hu
  have hY_inv : ∀ (y w : X), w ∈ Y y → T w ∈ Y y := fun y w hw ↦ by
    have hw_cl : w ∈ closure (Y₀ y : Set X) := (Y₀ y).topologicalClosure_coe ▸ hw
    have himg : T w ∈ closure (T '' (Y₀ y : Set X)) :=
      image_closure_subset_closure_image T.continuous ⟨w, hw_cl, rfl⟩
    have hsub : T '' (Y₀ y : Set X) ⊆ (Y₀ y : Set X) := by
      rintro _ ⟨u, hu, rfl⟩; exact hY₀_inv y u hu
    change T w ∈ (Y y : Set X); rw [(Y₀ y).topologicalClosure_coe]
    exact closure_mono hsub himg
  let Ty : ∀ y : X, Y y →L[𝕜] Y y := fun y ↦
    { toLinearMap := T.toLinearMap.restrict (hY_inv y)
      cont := (T.continuous.comp continuous_subtype_val).subtype_mk (fun z ↦ hY_inv y z.1 z.2) }
  have hTy_pow_coe : ∀ (y : X) (m : ℕ) (z : Y y), (((Ty y ^ m) z : Y y) : X) = (T ^ m) (z : X) :=
    fun y m z ↦ by
      induction m generalizing z with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg T (ih z)
  have hTy_iter_coe : ∀ (y : X) (m : ℕ) (z : Y y),
      (((⇑(Ty y))^[m] z : Y y) : X) = (⇑T)^[m] (z : X) := fun y m z ↦ by
    rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate]
    exact hTy_pow_coe y m z
  have hY₀_suborbit : ∀ {y : X}, y ∈ nullSuborbitSet (⇑T) →
      ∀ {w : X} (hw : w ∈ Y₀ y),
        (⟨w, (Y₀ y).le_topologicalClosure hw⟩ : Y y) ∈ nullSuborbitSet (⇑(Ty y)) := by
    intro y hy
    obtain ⟨seq, hseq_mono, hseq_lim⟩ := mem_nullSuborbitSet_iff.mp hy
    intro w hw
    refine mem_nullSuborbitSet_iff.mpr ⟨seq, hseq_mono, ?_⟩
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    have hlim_w : Filter.Tendsto (fun k ↦ (⇑T)^[seq k] w) Filter.atTop (nhds (0 : X)) := by
      induction hw using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, rfl⟩ := hz
        have hcomp := ((T ^ r).continuous.tendsto (0 : X)).comp hseq_lim
        rw [map_zero] at hcomp
        refine hcomp.congr fun k ↦ ?_; dsimp only
        rw [Function.comp_apply, Dynamics.clm_pow_apply_eq_iterate,
          Dynamics.clm_pow_apply_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm,
          Function.iterate_add_apply]
      | zero =>
        exact tendsto_const_nhds.congr fun k ↦ (Function.iterate_fixed T.map_zero (seq k)).symm
      | add u v _ _ hu hv =>
        have hsum :
            Filter.Tendsto (fun k ↦ (⇑T)^[seq k] u + (⇑T)^[seq k] v) Filter.atTop (nhds 0) := by
          simpa only [add_zero] using hu.add hv
        exact hsum.congr fun k ↦ by
          rw [← Dynamics.clm_pow_apply_eq_iterate, ← Dynamics.clm_pow_apply_eq_iterate,
            ← map_add, Dynamics.clm_pow_apply_eq_iterate]
      | smul c u _ hu =>
        have hsmul := ((continuous_const_smul c).tendsto (0 : X)).comp hu
        rw [smul_zero] at hsmul
        exact hsmul.congr fun k ↦ by
          rw [Function.comp_apply, ← Dynamics.clm_pow_apply_eq_iterate, ← map_smul,
            Dynamics.clm_pow_apply_eq_iterate]
    exact hlim_w.congr fun k ↦ (hTy_iter_coe y (seq k) _).symm
  have hdense_Ty : ∀ {y : X}, y ∈ nullSuborbitSet (⇑T) → Dense (nullSuborbitSet (⇑(Ty y))) :=
    fun {y} hy ↦ Metric.dense_iff.mpr fun z η hη ↦ by
      have hz_cl : (z : X) ∈ closure (Y₀ y : Set X) := (Y₀ y).topologicalClosure_coe ▸ z.2
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz_cl η hη
      refine ⟨⟨w, (Y₀ y).le_topologicalClosure hw⟩, ?_, hY₀_suborbit hy hw⟩
      rwa [Metric.mem_ball, Subtype.dist_eq, dist_comm]
  by_cases hcase : ∃ y ∈ nullSuborbitSet (⇑T), ¬ IsEquicontinuousSys (⇑(Ty y))
  · obtain ⟨y, hy, hnot_y⟩ := hcase
    have : IsFrechetSpace 𝕜 (Y y) :=
      IsFrechetSpace.submodule_of_isClosed (Y₀ y).isClosed_topologicalClosure
    have : IsIsometricVAdd (Y y) (Y y) := ⟨fun c a b ↦ edist_add_left (c : X) (a : X) (b : X)⟩
    obtain ⟨z, hz⟩ := exists_isIrregularVector_of_dense_not_isEquicontinuousSys 𝕜
      (hdense_Ty hy) hnot_y
    refine ⟨(z : X), isIrregularVector_iff.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨seq, hseq_mono, hlim⟩ := mem_nullSuborbitSet_iff.mp hz.1
      have hcomp := (continuous_subtype_val.tendsto (0 : Y y)).comp hlim
      exact ⟨seq, hseq_mono, hcomp.congr fun k ↦ by rw [Function.comp_apply, hTy_iter_coe]⟩
    · obtain ⟨pY, hpY_cont, hunbddY⟩ :=
        (not_isVonNBounded_range_iff_exists_seminorm (Ty y) z).mp hz.2
      obtain ⟨pX, hpX_cont, hp_le⟩ :=
        pY.exists_le_comp_of_isInducing hpY_cont (f := (Y y).subtype) Topology.IsInducing.subtypeVal
      refine (not_isVonNBounded_range_iff_exists_seminorm T (z : X)).mpr ⟨pX, hpX_cont, fun M ↦ ?_⟩
      obtain ⟨m, hm⟩ := hunbddY M
      exact ⟨m, hm.trans_le (by
        simpa only [Seminorm.comp_apply, Submodule.coe_subtype, hTy_pow_coe] using
          hp_le ((Ty y ^ m) z))⟩
  · push Not at hcase
    have hfull : nullSuborbitSet (⇑T) ⊆ (tendstoZeroSubmodule T : Set X) := fun y hy ↦ by
      have : IsIsometricVAdd (Y y) (Y y) := ⟨fun c a b ↦ edist_add_left (c : X) (a : X) (b : X)⟩
      have hyY₀ : y ∈ Y₀ y := Submodule.subset_span ⟨0, by simp⟩
      have hmemY := hY₀_suborbit hy hyY₀
      rw [nullSuborbitSet_eq_tendsto_zero_of_isEquicontinuousSys (hcase y hy)] at hmemY
      change Filter.Tendsto (fun n : ℕ ↦ (⇑T)^[n] y) Filter.atTop (nhds 0)
      exact ((continuous_subtype_val.tendsto (0 : Y y)).comp hmemY).congr fun n ↦ by
        rw [Function.comp_apply, hTy_iter_coe]
    have hspan_sub : (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) ⊆ nullSuborbitSet (⇑T) :=
      (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr hfull)).trans fun _ hx ↦
        ⟨id, strictMono_id, hx⟩
    exact exists_isIrregularVector_of_dense_not_isEquicontinuousSys 𝕜 (hdense.mono hspan_sub) hnot

/-- On a Fréchet space, if $\mathrm{span}_{\mathbb{K}}(NS(T))$ is dense in $X$ and $(X, T)$ is not
equicontinuous, then $(X, T)$ is uniformly Li-Yorke chaotic. -/
theorem isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys {T : X →L[𝕜] X}
    (hdense : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X))
    (hnot : ¬ IsEquicontinuousSys (⇑T)) :
    IsUniformLiYorkeChaotic (⇑T) :=
  let ⟨_, hx⟩ := exists_isIrregularVector_of_dense_span_not_isEquicontinuousSys 𝕜 hdense hnot
  IsIrregularVector.isUniformLiYorkeChaotic 𝕜 hx

end FrechetIrregularAndChaos

/-! ### Hypercyclic operators on Fréchet spaces -/

section HypercyclicFrechet

/-- Every hypercyclic continuous linear operator $T$ on a metric module admits a strictly increasing
sequence of positive integers $(n_k)_{k \in \mathbb{N}}$ for which
$\{x \in X : T^{n_k} x \to 0\}$ is dense in $X$. -/
theorem exists_strictMono_dense_tendsto_zero_of_isHypercyclic
    {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X] {T : X →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic T) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 1 ≤ n k) ∧
      Dense {x : X | Filter.Tendsto (fun k ↦ (⇑T)^[n k] x) Filter.atTop (nhds 0)} := by
  obtain ⟨x₀, hx₀⟩ := Dynamics.isHypercyclic_iff.mp hT
  rw [Dynamics.isHypercyclicVector_iff] at hx₀
  have hstep : ∀ prev k : ℕ, ∃ m : ℕ, prev < m ∧
      dist ((⇑T)^[m] x₀) 0 < 1 / ((k : ℝ) + 1) := fun prev k ↦ by
    by_cases hzero : ∃ j₀ : ℕ, (T ^ j₀) x₀ = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      let m : ℕ := max (prev + 1) j₀
      have hm_eq : (⇑T)^[m] x₀ = 0 := by
        rw [← Dynamics.clm_pow_apply_eq_iterate,
          show m = (m - j₀) + j₀ from (Nat.sub_add_cancel (le_max_right _ _)).symm,
          pow_add, mul_apply_eq_comp, hj₀, map_zero]
      exact ⟨m, le_max_left (prev + 1) j₀, by rw [hm_eq, dist_self]; positivity⟩
    · push Not at hzero
      let F : Set X := (fun j : ℕ ↦ (T ^ j) x₀) '' (Finset.range (prev + 1) : Set ℕ)
      have hF_closed : IsClosed F := ((Finset.range (prev + 1)).finite_toSet.image _).isClosed
      have h0_notMem : (0 : X) ∉ F := by rintro ⟨j, _, hj⟩; exact hzero j hj
      obtain ⟨_, ⟨hball, hnotF⟩, ⟨m, rfl⟩⟩ := hx₀.inter_open_nonempty
        (Metric.ball (0 : X) (1 / ((k : ℝ) + 1)) \ F) (Metric.isOpen_ball.sdiff hF_closed)
        ⟨0, Metric.mem_ball_self (by positivity), h0_notMem⟩
      have hgt : prev < m := by
        by_contra! hle
        exact hnotF ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)), rfl⟩
      dsimp only at hball; rw [Metric.mem_ball, Dynamics.clm_pow_apply_eq_iterate] at hball
      exact ⟨m, hgt, hball⟩
  let n : ℕ → ℕ := fun k ↦ Nat.rec (Classical.choose (hstep 0 0))
    (fun j prev ↦ Classical.choose (hstep prev (j + 1))) k
  have hn0 := Classical.choose_spec (hstep 0 0)
  have hnsucc : ∀ j : ℕ, n j < n (j + 1) ∧
      dist ((⇑T)^[n (j + 1)] x₀) 0 < 1 / (((j + 1 : ℕ) : ℝ) + 1) :=
    fun j ↦ Classical.choose_spec (hstep (n j) (j + 1))
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun j ↦ (hnsucc j).1
  have hx₀_lim : Filter.Tendsto (fun k ↦ (⇑T)^[n k] x₀) Filter.atTop (nhds 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hdist_k : dist ((⇑T)^[n k] x₀) 0 < 1 / ((k : ℝ) + 1) := by
      cases k with | zero => exact hn0.2 | succ j => exact (hnsucc j).2
    exact hdist_k.trans (one_div_add_one_lt_of_ge hε hK hk)
  refine ⟨n, hn_mono, fun k ↦ hn0.1.trans_le (hn_mono.monotone (Nat.zero_le k)), hx₀.mono ?_⟩
  rintro _ ⟨m, rfl⟩; rw [Set.mem_ofPred_eq]
  have hcomp := ((T ^ m).continuous.tendsto (0 : X)).comp hx₀_lim
  rw [map_zero] at hcomp
  exact hcomp.congr fun k ↦ by
    dsimp only
    rw [Function.comp_apply, Dynamics.clm_pow_apply_eq_iterate,
      Dynamics.clm_pow_apply_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm,
      Function.iterate_add_apply]

variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [MetricSpace X]
  [IsFrechetSpace 𝕜 X] [IsIsometricVAdd X X]

/-- On a nontrivial Fréchet space, no hypercyclic continuous linear operator is equicontinuous. -/
theorem not_isEquicontinuousSys_of_isHypercyclic [Nontrivial X] {T : X →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic T) : ¬ IsEquicontinuousSys (⇑T) := fun hequi ↦ by
  obtain ⟨n, hn_mono, _, hdense_X0⟩ := exists_strictMono_dense_tendsto_zero_of_isHypercyclic hT
  have hdense_span : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) :=
    hdense_X0.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩
  have h0 := (tendsto_zero_of_dense_span_nullSuborbitSet_of_isEquicontinuousSys
    hdense_span hequi).1
  exact Dynamics.not_isHypercyclic_of_tendsto_zero
    (fun x ↦ (h0 x).congr fun m ↦ (Dynamics.clm_pow_apply_eq_iterate T m x).symm) hT

/-- Every hypercyclic continuous linear operator on a nontrivial Fréchet space is uniformly Li-Yorke
chaotic. -/
theorem isUniformLiYorkeChaotic_of_isHypercyclic [Nontrivial X] {T : X →L[𝕜] X}
    (hT : Dynamics.IsHypercyclic T) : IsUniformLiYorkeChaotic (⇑T) := by
  obtain ⟨n, hn_mono, _, hdense_X0⟩ := exists_strictMono_dense_tendsto_zero_of_isHypercyclic hT
  have hdense_span : Dense (Submodule.span 𝕜 (nullSuborbitSet (⇑T)) : Set X) :=
    hdense_X0.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩
  exact isUniformLiYorkeChaotic_of_dense_span_not_isEquicontinuousSys 𝕜 hdense_span
    (not_isEquicontinuousSys_of_isHypercyclic 𝕜 hT)

end HypercyclicFrechet

/-! ### Concrete infinite-dimensional witness in $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section RolewiczShift

/-- Rolewicz's doubled backward shift $T : \ell^2(\mathbb{N}, \mathbb{R}) \to
\ell^2(\mathbb{N}, \mathbb{R})$ defined by $(T x)_k = 2 x_{k+1}$. -/
noncomputable def rolewiczDoubledShift :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨(fun k : ℕ ↦ 2 * x (k + 1) : PreLp (fun _ : ℕ ↦ ℝ)), by
        change Memℓp (fun k : ℕ ↦ 2 * x (k + 1)) 2
        rw [memℓp_gen_iff (by norm_num)]
        have hx : Summable fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ) := by
          simpa using (memℓp_gen_iff (by norm_num)).mp x.2
        have heq : (fun k : ℕ ↦ ‖2 * x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal) =
            fun k : ℕ ↦ (2 : ℝ) ^ (2 : ℝ) * ‖x (k + 1)‖ ^ (2 : ℝ) := by
          ext k
          rw [ENNReal.toReal_ofNat, norm_mul, Real.norm_of_nonneg (by positivity),
            Real.mul_rpow (by positivity) (norm_nonneg _)]
        rw [heq]; exact ((summable_nat_add_iff 1).mpr hx).mul_left _⟩
      map_add' := fun u v ↦ by
        ext k; change 2 * (u (k + 1) + v (k + 1)) = 2 * u (k + 1) + 2 * v (k + 1); ring
      map_smul' := fun c u ↦ by
        ext k; change 2 * (c * u (k + 1)) = c * (2 * u (k + 1)); ring }
    2 fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
      change ∑ k ∈ s, ‖2 * x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal ≤ (2 * ‖x‖) ^ (2 : ℝ≥0∞).toReal
      have hsum : ∑ k ∈ s, ‖2 * x (k + 1)‖ ^ (2 : ℝ≥0∞).toReal =
          (2 : ℝ) ^ (2 : ℝ≥0∞).toReal *
            ∑ j ∈ s.map ⟨(· + 1), Nat.succ_injective⟩, ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Function.Embedding.coeFn_mk, norm_mul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
      rw [hsum, Real.mul_rpow (by positivity) (norm_nonneg x)]
      exact mul_le_mul_of_nonneg_left
        (lp.sum_rpow_le_norm_rpow (by norm_num) x _) (by positivity)

/-- Definitional coordinate formula for `rolewiczDoubledShift`. -/
lemma rolewiczDoubledShift_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ⇑(rolewiczDoubledShift x) = fun k : ℕ ↦ 2 * x (k + 1) := rfl

@[simp, grind =]
lemma rolewiczDoubledShift_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    rolewiczDoubledShift x k = 2 * x (k + 1) := rfl

/-- Coordinate evaluation of the $n$-th power of `rolewiczDoubledShift`. -/
theorem rolewiczDoubledShift_pow_apply (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    (rolewiczDoubledShift ^ n) x k = (2 : ℝ) ^ n * x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, rolewiczDoubledShift_apply, ih,
      show k + 1 + n = k + (n + 1) by omega, pow_succ']
    ring

private noncomputable def rolewiczRightInverse :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨(fun k : ℕ ↦ if k = 0 then 0 else (1 / 2 : ℝ) * x (k - 1) : PreLp (fun _ : ℕ ↦ ℝ)), by
          change Memℓp (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (1 / 2 : ℝ) * x (k - 1)) 2
          rw [memℓp_gen_iff (by norm_num), ← summable_nat_add_iff 1]
          have hx : Summable fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ) := by
            simpa using (memℓp_gen_iff (by norm_num)).mp x.2
          have heq : (fun k : ℕ ↦
              ‖(if k + 1 = 0 then (0 : ℝ) else (1 / 2 : ℝ) * x (k + 1 - 1))‖ ^
                (2 : ℝ≥0∞).toReal) =
              fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 : ℝ) * ‖x k‖ ^ (2 : ℝ) := by
            ext k
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ENNReal.toReal_ofNat,
              norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
            exact Real.mul_rpow (by positivity) (norm_nonneg _)
          rw [heq]; exact hx.mul_left _⟩
      map_add' := fun u v ↦ by
        ext k
        change (if k = 0 then 0 else (1 / 2 : ℝ) * (u (k - 1) + v (k - 1))) =
          (if k = 0 then 0 else (1 / 2 : ℝ) * u (k - 1)) +
            (if k = 0 then 0 else (1 / 2 : ℝ) * v (k - 1))
        cases k <;> simp [mul_add]
      map_smul' := fun c u ↦ by
        ext k
        change (if k = 0 then 0 else (1 / 2 : ℝ) * (c * u (k - 1))) =
          c * (if k = 0 then 0 else (1 / 2 : ℝ) * u (k - 1))
        cases k <;> simp [mul_left_comm] }
    (1 / 2) fun x ↦ by
      refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
      change ∑ k ∈ s,
        ‖(if k = 0 then (0 : ℝ) else (1 / 2 : ℝ) * x (k - 1))‖ ^ (2 : ℝ≥0∞).toReal ≤
          ((1 / 2 : ℝ) * ‖x‖) ^ (2 : ℝ≥0∞).toReal
      let g : ℕ → ℝ := fun k ↦
        (1 / 2 : ℝ) ^ (2 : ℝ≥0∞).toReal * ‖x (k - 1)‖ ^ (2 : ℝ≥0∞).toReal
      have hterm : ∀ k : ℕ,
          ‖(if k = 0 then (0 : ℝ) else (1 / 2 : ℝ) * x (k - 1))‖ ^ (2 : ℝ≥0∞).toReal ≤
            if k = 0 then 0 else g k := fun k ↦ by
        cases k with
        | zero => simp
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), g]
          exact (Real.mul_rpow (by positivity) (norm_nonneg _)).le
      have hsub_inj : Set.InjOn (fun k : ℕ ↦ k - 1) (s.erase 0 : Set ℕ) :=
        fun a ha b hb (hab : a - 1 = b - 1) ↦ by
          have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
          have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
          omega
      have herase : ∑ k ∈ s, (if k = 0 then (0 : ℝ) else g k) = ∑ k ∈ s.erase 0, g k := by
        rw [← Finset.sum_filter_add_sum_filter_not s (· = 0)]
        have h1 : ∑ k ∈ s.filter (· = 0), (if k = 0 then (0 : ℝ) else g k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
        have h2 : s.filter (fun k ↦ ¬ k = 0) = s.erase 0 := by
          ext k; simp [Finset.mem_erase, and_comm]
        rw [h1, zero_add, h2]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
      calc ∑ k ∈ s, ‖(if k = 0 then (0 : ℝ) else (1 / 2 : ℝ) * x (k - 1))‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ k ∈ s, (if k = 0 then 0 else g k) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ∑ k ∈ s.erase 0, g k := herase
        _ = (1 / 2 : ℝ) ^ (2 : ℝ≥0∞).toReal *
              ∑ j ∈ (s.erase 0).image (fun k : ℕ ↦ k - 1), ‖x j‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [Finset.sum_image hsub_inj, Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) ^ (2 : ℝ≥0∞).toReal * ‖x‖ ^ (2 : ℝ≥0∞).toReal :=
            mul_le_mul_of_nonneg_left
              (lp.sum_rpow_le_norm_rpow (by norm_num) x _) (by positivity)
        _ = ((1 / 2 : ℝ) * ‖x‖) ^ (2 : ℝ≥0∞).toReal :=
            (Real.mul_rpow (by positivity) (norm_nonneg x)).symm

private lemma dense_span_lp_two_single :
    Dense (Submodule.span ℝ (Set.range fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) :
      Set (lp (fun _ : ℕ ↦ ℝ) 2)) := fun x ↦ by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun N : ℕ ↦ ∑ k ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k), fun N ↦ ?_,
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).tendsto_sum_nat⟩
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [show lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (x k) =
    (x k) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 by rw [← lp.single_smul, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma secondCountableTopology_lp_two_real :
    SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have hsep_span : TopologicalSpace.IsSeparable
      (Submodule.span ℝ (Set.range fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) := (Set.countable_range _).isSeparable.span
  have hsep_univ : TopologicalSpace.IsSeparable (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [← dense_span_lp_two_single.closure_eq]; exact hsep_span.closure
  rcases hsep_univ with ⟨d, hd_count, hd_sub⟩
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨d, hd_count, fun x ↦ hd_sub (Set.mem_univ x)⟩⟩
  exact UniformSpace.secondCountable_of_separable _

/-- The real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦ by
  have : Module.Finite ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := hfin
  have hli : LinearIndependent ℝ
      (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have heval := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z i) hg
    rw [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply, Finset.sum_eq_single i]
      at heval
    · simpa [lp.coeFn_smul, lp.single_apply] using heval
    · intro j _ hji
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j 1 hji.symm, mul_zero]
    · intro hi_not; exact (hi_not hi).elim
  exact Infinite.not_finite hli.finite

/-- Rolewicz's doubled backward shift on $\ell^2(\mathbb{N}, \mathbb{R})$ is hypercyclic. -/
theorem isHypercyclic_rolewiczShift : Dynamics.IsHypercyclic rolewiczDoubledShift := by
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ ℝ) 2) := secondCountableTopology_lp_two_real
  let S₁ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := rolewiczRightInverse
  have hS₁_norm : ‖S₁‖ ≤ 1 / 2 := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hS₁_pow_le : ∀ (k : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2),
      ‖(S₁ ^ k) y‖ ≤ (1 / 2 : ℝ) ^ k * ‖y‖ := fun k y ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
      exact (S₁.le_opNorm _).trans (mul_le_mul hS₁_norm ih (norm_nonneg _) (by positivity))
  have hTS₁ : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, rolewiczDoubledShift (S₁ z) = z := fun z ↦ by
    ext k
    simp only [rolewiczDoubledShift_apply, S₁, rolewiczRightInverse, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring
  have hTS_pow : ∀ (k : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2),
      (rolewiczDoubledShift ^ k) ((S₁ ^ k) y) = y := fun k y ↦ by
    induction k generalizing y with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hTS₁, ih]
  refine Dynamics.isHypercyclic_of_dense_tendsto_zero (n := id)
    dense_span_lp_two_single dense_span_lp_two_single (S := fun k y ↦ (S₁ ^ k) y) ?_ ?_ ?_
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨j + 1, fun k hk ↦ ?_⟩)
      dsimp only [id_eq]; ext m
      rw [lp.coeFn_zero, Pi.zero_apply, rolewiczDoubledShift_pow_apply,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j 1 (by omega), mul_zero]
    | zero => simp
    | add u v _ _ hu hv => simpa only [map_add, add_zero] using hu.add hv
    | smul c u _ hu => simpa only [map_smul, smul_zero] using hu.const_smul c
  · intro y _
    have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖y‖) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const ‖y‖
    exact squeeze_zero_norm (fun k ↦ hS₁_pow_le k y) hpow0
  · intro y _
    exact tendsto_const_nhds.congr fun k ↦ (hTS_pow k y).symm

/-- Rolewicz's doubled backward shift on $\ell^2(\mathbb{N}, \mathbb{R})$ is not equicontinuous. -/
theorem not_isEquicontinuousSys_rolewiczShift :
    ¬ IsEquicontinuousSys (⇑rolewiczDoubledShift) := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      simpa [lp.single_apply] using congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h⟩⟩
  exact not_isEquicontinuousSys_of_isHypercyclic ℝ isHypercyclic_rolewiczShift

/-- Rolewicz's doubled backward shift on $\ell^2(\mathbb{N}, \mathbb{R})$ admits an irregular
vector. -/
theorem exists_isIrregularVector_rolewiczShift :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, IsIrregularVector rolewiczDoubledShift x := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  obtain ⟨n, hn_mono, _, hdense_X0⟩ :=
    exists_strictMono_dense_tendsto_zero_of_isHypercyclic isHypercyclic_rolewiczShift
  have hdense_span : Dense
      (Submodule.span ℝ (nullSuborbitSet (⇑rolewiczDoubledShift)) :
        Set (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    hdense_X0.mono fun x hx ↦ Submodule.subset_span ⟨n, hn_mono, hx⟩
  exact exists_isIrregularVector_of_dense_span_not_isEquicontinuousSys ℝ
    hdense_span not_isEquicontinuousSys_rolewiczShift

/-- Rolewicz's doubled backward shift on $\ell^2(\mathbb{N}, \mathbb{R})$ is uniformly Li-Yorke
chaotic. -/
theorem isUniformLiYorkeChaotic_rolewiczShift :
    IsUniformLiYorkeChaotic (⇑rolewiczDoubledShift) := by
  have : IsFrechetSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := IsFrechetSpace.of_normed
  obtain ⟨_, hx⟩ := exists_isIrregularVector_rolewiczShift
  exact IsIrregularVector.isUniformLiYorkeChaotic ℝ hx

end RolewiczShift

end Papers.arxiv_2510_20240
