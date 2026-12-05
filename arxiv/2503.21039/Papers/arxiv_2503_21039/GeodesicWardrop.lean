module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_21039.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2503_21039.Poincare

/-!
# Geodesic Profiles, Congestion, and Potential Wardrop Equilibria

Formalization of Sections 2.1–2.3 of Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion"
(`arXiv:2503.21039`), covering dynamic programming and Pontryagin characterization of geodesics,
stochastic geodesic profiles, connectivity and efficient profile existence, congestion costs,
potential models via Poincaré's lemma, and Beckmann minimization equivalence for efficient Wardrop
equilibria.

## Main declarations

* Dynamic programming & Pontryagin principle (Section 2.1):
  `Papers.arxiv_2503_21039.edistWeight_dp_self`,
  `Papers.arxiv_2503_21039.edistWeight_dp_ne`,
  `Papers.arxiv_2503_21039.eq_edistWeight_of_dp`,
  `Papers.arxiv_2503_21039.isGeodesic_iff_pontryagin_dp`,
  `Papers.arxiv_2503_21039.isGeodesic_iff_pontryagin_of_dp`.
* Connects predicate & geodesic support characterization (`lem:char`, `rmk:MR3986796`,
  `rmk:capacity`): `ConnectsDist`, `connectsDist_iff_tsum`,
  `isGeodesic_support_iff_expected_walkLengthENN`, `isGeodesic_support_iff_expected_walkLength`,
  `piCouplings_iUnion_dst_subset`, `piCouplings_iUnion_src_dst_subset`.
* Connectivity, geodesic/simple profiles & efficiency (`lem:connect`, `lem:exis_geo`, `cor:3`,
  `cor:existence`): `transportPlan_mem_range_iff_four_equiv`,
  `exists_geodesic_profile_of_mem_range`, `exists_simple_profile_of_mem_range`,
  `IsEfficientProfile`, `isGeodesic_and_isEfficientProfile_iff`,
  `exists_efficient_geodesic_profile`.
* Congestion, potential models & Wardrop equilibria (`def:1`, `cor:1`): `IsLocalCost`,
  `IsPotentialFor`, `exists_contDiffTwo_isPotentialFor_iff_symm`,
  `exists_contDiffTwo_isPotentialFor_iff_symm_partial`, `isPotentialFor_radial_integral`,
  `exists_isPotentialFor_of_isLocalCost`, `IsWardropEquilibrium`, `WardropEquilibria`,
  `isWardropEquilibrium_iff_expected`, `mem_wardropEquilibria_iff_expected`.
* Main theorems of Section 2.3 (`thm:equiv_wardrop`, `cor:exis_wardrop`):
  `argmin_beckmann_subset_wardrop`, `argmin_beckmann_eq_wardrop_of_convex`,
  `exists_efficient_wardrop_equilibrium`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.21039v1`, Sections 2.1–2.3,
lines 113–543):
* Lines 149–160: DP equations and Pontryagin principle (`edistWeight_dp_self`, `edistWeight_dp_ne`,
  `eq_edistWeight_of_dp`, `isGeodesic_iff_pontryagin_dp`).
* Lines 185–228: `ConnectsDist`,
  `isGeodesic_support_iff_expected_walkLengthENN`, `isGeodesic_support_iff_expected_walkLength`.
* Lines 246–259:
  `piCouplings_iUnion_dst_subset`, `piCouplings_iUnion_src_dst_subset`.
* Lines 265–357: `transportPlan_mem_range_iff_four_equiv`,
  `exists_geodesic_profile_of_mem_range`, `exists_simple_profile_of_mem_range`,
  `IsEfficientProfile`, `isGeodesic_and_isEfficientProfile_iff`,
  `exists_efficient_geodesic_profile`.
* Lines 363–442 (`\label{def:1}`, Poincaré lemma): `IsLocalCost`,
  `IsPotentialFor`, `IsWardropEquilibrium`, `WardropEquilibria`,
  `isWardropEquilibrium_iff_expected`, `mem_wardropEquilibria_iff_expected`.
* Lines 445–540:
  `argmin_beckmann_subset_wardrop`, `argmin_beckmann_eq_wardrop_of_convex`,
  `exists_efficient_wardrop_equilibrium`.

## Standing conventions

In Section 2.1, uniqueness of the dynamic programming equation (`eq_edistWeight_of_dp`) uses
positivity `0 < ξ e` on `[Finite V]` (zero-weight cycles otherwise admit spurious solutions such
as `u ≡ 0` on disconnected components), and the Pontryagin equivalence
(`isGeodesic_iff_pontryagin_dp`) uses finite edge weights `ξ e ≠ ⊤`. In Section 2.2, `i[q]` uses
multiplicity-weighted `edgeFlow`, and `IsWardropEquilibrium` / Beckmann minimizers carry
`HasFiniteFlow` guards so real edge-flow sums do not collapse to `0` on non-summable series.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti
open scoped ContDiff ENNReal Topology Papers.arxiv_2503_21039

/-! ### 1. Dynamic Programming and Pontryagin Principle (Section 2.1) -/

section DynamicProgramming
variable {V : Type*} {G : Digraph V}

private theorem arrowWalk_eq_nil_or_exists_cons_comp {x y : V} (p : ArrowWalk G.AdjHom x y) :
    (∃ h : x = y, p = h ▸ ArrowWalk.nil x) ∨
      ∃ (z : V) (a : G.AdjHom x z) (q : ArrowWalk G.AdjHom z y),
        p = ((ArrowWalk.nil x).cons a).comp q := by
  induction p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons w z p a ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨u, b, q, rfl⟩
    · exact Or.inr ⟨z, a, ArrowWalk.nil z, rfl⟩
    · exact Or.inr ⟨u, b, q.cons a, rfl⟩

private theorem walk_eq_nil_or_exists_single_comp (w : Walk G) :
    w = Walk.nil w.src ∨
      ∃ (e : Edge G) (w' : Walk G) (h : e.dst = w'.src),
        w = (Walk.single e).comp w' (by simpa using h) := by
  rcases w with ⟨x, y, p⟩
  rcases arrowWalk_eq_nil_or_exists_cons_comp p with ⟨rfl, rfl⟩ | ⟨z, a, q, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨Edge.mk' a.down, ⟨z, y, q⟩, rfl, ?_⟩
    simp only [Walk.comp_def, Walk.single_def, Walk.src_def, Walk.dst_def, Walk.walk_def,
      Edge.mk'_def]
    rfl

private theorem walk_induction_front {motive : Walk G → Prop}
    (nil : ∀ x : V, motive (Walk.nil x))
    (cons_front : ∀ (e : Edge G) (w : Walk G) (h : e.dst = w.src),
      motive w → motive ((Walk.single e).comp w (by simpa using h))) :
    ∀ w : Walk G, motive w := by
  intro w
  suffices h : ∀ n : ℕ, ∀ u : Walk G, u.length = n → motive u from h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    rcases walk_eq_nil_or_exists_single_comp u with hu0 | ⟨e, w', h, rfl⟩
    · rw [hu0]; exact nil _
    · have hlen : w'.length < n := by rw [← hu, Walk.length_comp, Walk.length_single]; omega
      exact cons_front e w' h (ih w'.length hlen w' rfl)

/-- Dynamic programming base equation at the target vertex: `d_ξ(n, n) = 0`. -/
theorem edistWeight_dp_self (ξ : Edge G → ℝ≥0∞) (n : V) : edistWeight ξ n n = 0 :=
  edistWeight_self ξ n

/-- Dynamic programming Bellman equation away from the target vertex: for `x ≠ n`,
`d_ξ(x, n) = ⨅_{e⁻ = x} (ξ(e) + d_ξ(e⁺, n))`. -/
theorem edistWeight_dp_ne (ξ : Edge G → ℝ≥0∞) {x n : V} (hx : x ≠ n) :
    edistWeight ξ x n = ⨅ e : {e : Edge G // e.src = x}, ξ e.1 + edistWeight ξ e.1.dst n := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun e ↦ ?_
    have htri := edistWeight_triangle ξ x e.1.dst n
    have hedge : edistWeight ξ x e.1.dst ≤ ξ e.1 :=
      (congrArg (fun v ↦ edistWeight ξ v e.1.dst) e.2.symm).trans_le
        (edistWeight_le_of_edge ξ e.1)
    exact htri.trans (add_le_add hedge le_rfl)
  · rw [edistWeight_def]
    refine le_iInf fun w ↦ ?_
    rcases walk_eq_nil_or_exists_single_comp w.1 with hnil | ⟨e, w', h, hcomp⟩
    · exfalso; apply hx
      calc x = w.1.src := w.2.1.symm
        _ = (Walk.nil w.1.src : Walk G).dst := (Walk.dst_nil _).symm
        _ = w.1.dst := congrArg Walk.dst hnil.symm
        _ = n := w.2.2
    · have hsrc : e.src = x := by
        have hs := congrArg Walk.src hcomp
        rw [Walk.src_comp, Walk.src_single] at hs; exact hs.symm.trans w.2.1
      have hdst : w'.dst = n := by
        have hd := congrArg Walk.dst hcomp
        rw [Walk.dst_comp] at hd; exact hd.symm.trans w.2.2
      rw [hcomp, walkLengthENN_comp, walkLengthENN_single]
      exact (iInf_le (fun e' : {e' : Edge G // e'.src = x} ↦
          ξ e'.1 + edistWeight ξ e'.1.dst n) ⟨e, hsrc⟩).trans
        (add_le_add le_rfl (edistWeight_le_walkLengthENN ξ h.symm hdst))

/-- Any subsolution of the dynamic programming equations lies below `edistWeight`. -/
theorem le_edistWeight_of_dp (ξ : Edge G → ℝ≥0∞) {n : V} {u : V → ℝ≥0∞} (hun : u n = 0)
    (hdp : ∀ x ≠ n, u x ≤ ⨅ e : {e : Edge G // e.src = x}, ξ e.1 + u e.1.dst) (x : V) :
    u x ≤ edistWeight ξ x n := by
  rw [edistWeight_def]; refine le_iInf fun w ↦ ?_
  rcases w with ⟨w, hx, hn⟩; subst hx
  suffices hwalk : ∀ v : Walk G, v.dst = n → u v.src ≤ walkLengthENN ξ v from hwalk w hn
  intro v hv
  induction v using walk_induction_front with
  | nil y => rw [Walk.dst_nil] at hv; subst hv; simp [hun]
  | cons_front e w' h ih =>
    rw [Walk.dst_comp] at hv
    rw [Walk.src_comp, Walk.src_single, walkLengthENN_comp, walkLengthENN_single]
    by_cases hxn : e.src = n
    · simp [hxn, hun]
    · exact ((hdp e.src hxn).trans (iInf_le _ ⟨e, rfl⟩)).trans
        (add_le_add le_rfl (by simpa [h] using ih hv))

/-- Uniqueness of the dynamic programming solution on a finite vertex set under strictly positive
edge weights `0 < ξ(e)`. -/
theorem eq_edistWeight_of_dp [Finite V] {ξ : Edge G → ℝ≥0∞} (hξ : ∀ e : Edge G, 0 < ξ e)
    {n : V} {u : V → ℝ≥0∞} (hun : u n = 0)
    (hdp : ∀ x ≠ n, u x = ⨅ e : {e : Edge G // e.src = x}, ξ e.1 + u e.1.dst) (x : V) :
    u x = edistWeight ξ x n := by
  classical
  have instFin : Fintype V := Fintype.ofFinite V
  have hle : ∀ y, u y ≤ edistWeight ξ y n :=
    le_edistWeight_of_dp ξ hun fun y hy ↦ (hdp y hy).le
  by_contra hne
  let S : Finset V := Finset.univ.filter fun y : V ↦ u y < edistWeight ξ y n
  have hS_ne : S.Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne (hle x) hne⟩⟩
  obtain ⟨x₀, hx₀S, hx₀_min⟩ := S.exists_min_image u hS_ne
  have hx₀_lt : u x₀ < edistWeight ξ x₀ n := (Finset.mem_filter.1 hx₀S).2
  have hx₀_ne_top : u x₀ ≠ ⊤ := ne_top_of_lt hx₀_lt
  have hx₀_ne_n : x₀ ≠ n := fun h ↦ by
    rw [h, hun, edistWeight_self] at hx₀_lt; exact (lt_self_iff_false 0).1 hx₀_lt
  have hdp₀ := hdp x₀ hx₀_ne_n
  have hnonempty : (Finset.univ : Finset {e : Edge G // e.src = x₀}).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
    rw [iInf_of_empty] at hdp₀; exact hx₀_ne_top hdp₀
  obtain ⟨e₀, _, he₀_min⟩ :=
    (Finset.univ : Finset {e : Edge G // e.src = x₀}).exists_min_image
      (fun e ↦ ξ e.1 + u e.1.dst) hnonempty
  have heq : u x₀ = ξ e₀.1 + u e₀.1.dst :=
    hdp₀.trans (le_antisymm (iInf_le _ e₀) (le_iInf fun e' ↦ he₀_min e' (Finset.mem_univ _)))
  have hdst_ne_top : u e₀.1.dst ≠ ⊤ := fun htop ↦ hx₀_ne_top (by rw [heq, htop, add_top])
  have hdst_lt : u e₀.1.dst < u x₀ := by
    rw [heq, add_comm]; exact ENNReal.lt_add_right hdst_ne_top (hξ e₀.1).ne'
  have hnotS : e₀.1.dst ∉ S := fun hmem ↦ (not_le_of_gt hdst_lt) (hx₀_min e₀.1.dst hmem)
  have hdst_ge : edistWeight ξ e₀.1.dst n ≤ u e₀.1.dst := by
    simpa [S] using hnotS
  have hcontra : edistWeight ξ x₀ n ≤ u x₀ := by
    rw [edistWeight_dp_ne ξ hx₀_ne_n]
    exact (iInf_le _ e₀).trans (heq ▸ add_le_add le_rfl hdst_ge)
  exact (not_le_of_gt hx₀_lt) hcontra

/-- Pontryagin principle for finite edge weights: a walk `w` is a geodesic for `ξ` if and only if
every edge `e` traversed by `w` satisfies `d_ξ(e⁻, w⁺) = ξ(e) + d_ξ(e⁺, w⁺)`. -/
theorem isGeodesic_iff_pontryagin_dp {ξ : Edge G → ℝ≥0∞} (hfin : ∀ e : Edge G, ξ e ≠ ⊤)
    (w : Walk G) :
    IsGeodesic ξ w ↔
      ∀ e ∈ w.edgeList, edistWeight ξ e.src w.dst = ξ e + edistWeight ξ e.dst w.dst := by
  rw [isGeodesic_iff]
  constructor
  · intro hw e he
    induction w using walk_induction_front with
    | nil x => rw [Walk.edgeList_nil] at he; exact absurd he List.not_mem_nil
    | cons_front e₀ w' h ih =>
      rw [Walk.dst_comp] at hw ⊢
      rw [Walk.src_comp, Walk.src_single, walkLengthENN_comp, walkLengthENN_single] at hw
      rw [Walk.edgeList_comp, Walk.edgeList_single, List.singleton_append, List.mem_cons] at he
      have h1 : edistWeight ξ e₀.src w'.dst ≤ ξ e₀ + edistWeight ξ e₀.dst w'.dst :=
        (edistWeight_triangle ξ e₀.src e₀.dst w'.dst).trans
          (add_le_add (edistWeight_le_of_edge ξ e₀) le_rfl)
      have h2 : ξ e₀ + edistWeight ξ e₀.dst w'.dst ≤ ξ e₀ + walkLengthENN ξ w' :=
        add_le_add le_rfl (edistWeight_le_walkLengthENN ξ h.symm rfl)
      rcases he with rfl | he'
      · exact le_antisymm h1 (h2.trans hw.le)
      · have heq_sub : ξ e₀ + edistWeight ξ e₀.dst w'.dst = ξ e₀ + walkLengthENN ξ w' :=
          le_antisymm h2 (hw.le.trans h1)
        have hcancel := (ENNReal.add_right_inj (hfin e₀)).1 heq_sub
        exact ih (by rw [← h]; exact hcancel.symm) he'
  · intro hped
    induction w using walk_induction_front with
    | nil x => simp
    | cons_front e₀ w' h ih =>
      rw [Walk.dst_comp] at hped ⊢
      rw [Walk.src_comp, Walk.src_single, walkLengthENN_comp, walkLengthENN_single]
      rw [Walk.edgeList_comp, Walk.edgeList_single, List.singleton_append] at hped
      have he₀ := hped e₀ List.mem_cons_self
      have hw' := ih fun e he ↦ hped e (List.mem_cons_of_mem e₀ he)
      rw [hw', ← h, ← he₀]

/-- Pontryagin principle relative to any solution `u` of the dynamic programming equations on a
finite vertex set with strictly positive finite edge weights. -/
theorem isGeodesic_iff_pontryagin_of_dp [Finite V] {ξ : Edge G → ℝ≥0∞}
    (hpos : ∀ e : Edge G, 0 < ξ e) (hfin : ∀ e : Edge G, ξ e ≠ ⊤)
    {n : V} {u : V → ℝ≥0∞} (hun : u n = 0)
    (hdp : ∀ x ≠ n, u x = ⨅ e : {e : Edge G // e.src = x}, ξ e.1 + u e.1.dst)
    {w : Walk G} (hw : w.dst = n) :
    IsGeodesic ξ w ↔ ∀ e ∈ w.edgeList, u e.src = ξ e + u e.dst := by
  have hu : ∀ x, u x = edistWeight ξ x n := eq_edistWeight_of_dp hpos hun hdp
  rw [isGeodesic_iff_pontryagin_dp hfin w, hw]
  exact forall₂_congr fun e _ ↦ by rw [hu e.src, hu e.dst]

end DynamicProgramming

/-! ### 2. Connects Predicate, Geodesic Profiles, Connectivity, and Efficiency (Sections 2.1–2.2) -/

section GeodesicProfiles
variable {V : Type*} {G : Digraph V}

/-- A path profile `q` *connects* `μ` to `ν` if `q ∈ ProbDistSet (Walk G)` and the source and
target marginals of `transportPlan q` are `μ` and `ν`. -/
def ConnectsDist [Fintype V] (q : Walk G → ℝ) (μ ν : V → ℝ) : Prop :=
  q ∈ ProbDistSet (Walk G) ∧ margSrc (transportPlan q) = μ ∧ margDst (transportPlan q) = ν

theorem connectsDist_def [Fintype V] (q : Walk G → ℝ) (μ ν : V → ℝ) :
    ConnectsDist q μ ν ↔
      q ∈ ProbDistSet (Walk G) ∧ margSrc (transportPlan q) = μ ∧ margDst (transportPlan q) = ν :=
  Iff.rfl

@[simp, grind =] theorem connectsDist_iff [Fintype V] (q : Walk G → ℝ) (μ ν : V → ℝ) :
    ConnectsDist q μ ν ↔
      q ∈ ProbDistSet (Walk G) ∧ margSrc (transportPlan q) = μ ∧ margDst (transportPlan q) = ν :=
  Iff.rfl

private def walkPairFiberEquiv' (G : Digraph V) :
    (Σ p : V × V, {w : Walk G // w.src = p.1 ∧ w.dst = p.2}) ≃ Walk G where
  toFun s := s.2.1
  invFun w := ⟨(w.src, w.dst), ⟨w, rfl, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨⟨x, y⟩, ⟨w, hx, hy⟩⟩
    change w.src = x at hx; change w.dst = y at hy; subst hx hy; rfl
  right_inv _ := rfl

private def walkSrcFiberEquiv (G : Digraph V) (x : V) :
    (Σ y : V, {w : Walk G // w.src = x ∧ w.dst = y}) ≃ {w : Walk G // w.src = x} where
  toFun s := ⟨s.2.1, s.2.2.1⟩
  invFun w := ⟨w.1.dst, ⟨w.1, w.2, rfl⟩⟩
  left_inv s := by rcases s with ⟨y, ⟨w, hx, hy⟩⟩; change w.dst = y at hy; subst hy; rfl
  right_inv _ := rfl

private def walkDstFiberEquiv (G : Digraph V) (y : V) :
    (Σ x : V, {w : Walk G // w.src = x ∧ w.dst = y}) ≃ {w : Walk G // w.dst = y} where
  toFun s := ⟨s.2.1, s.2.2.2⟩
  invFun w := ⟨w.1.src, ⟨w.1, rfl, w.2⟩⟩
  left_inv s := by rcases s with ⟨x, ⟨w, hx, hy⟩⟩; change w.src = x at hx; subst hx; rfl
  right_inv _ := rfl

/-- `ConnectsDist q μ ν` is equivalent to `q ∈ ProbDistSet (Walk G)` together with endpoint-sum
marginal identities `∑' (w : {w // w.src = x}), q w.1 = μ x` and
`∑' (w : {w // w.dst = y}), q w.1 = ν y`. -/
theorem connectsDist_iff_tsum [Fintype V] (q : Walk G → ℝ) (μ ν : V → ℝ) :
    ConnectsDist q μ ν ↔
      q ∈ ProbDistSet (Walk G) ∧
        (∀ x : V, ∑' w : {w : Walk G // w.src = x}, q w.1 = μ x) ∧
        (∀ y : V, ∑' w : {w : Walk G // w.dst = y}, q w.1 = ν y) := by
  rw [connectsDist_iff]
  refine and_congr_right fun hq ↦ ?_
  have hsrc : ∀ x : V, ∑' w : {w : Walk G // w.src = x}, q w.1 = margSrc (transportPlan q) x := by
    intro x
    have hs : Summable fun s : Σ y : V, {w : Walk G // w.src = x ∧ w.dst = y} ↦ q s.2.1 :=
      ((ProbDistSet.summable hq).comp_injective Subtype.coe_injective).comp_injective
        (walkSrcFiberEquiv G x).injective
    have heq := (walkSrcFiberEquiv G x).tsum_eq (fun w : {w : Walk G // w.src = x} ↦ q w.1)
    simp only [walkSrcFiberEquiv, Equiv.coe_fn_mk] at heq
    rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective),
      tsum_fintype, margSrc_def]
    exact Finset.sum_congr rfl fun y _ ↦ (transportPlan_def q (x, y)).symm
  have hdst : ∀ y : V, ∑' w : {w : Walk G // w.dst = y}, q w.1 = margDst (transportPlan q) y := by
    intro y
    have hs : Summable fun s : Σ x : V, {w : Walk G // w.src = x ∧ w.dst = y} ↦ q s.2.1 :=
      ((ProbDistSet.summable hq).comp_injective Subtype.coe_injective).comp_injective
        (walkDstFiberEquiv G y).injective
    have heq := (walkDstFiberEquiv G y).tsum_eq (fun w : {w : Walk G // w.dst = y} ↦ q w.1)
    simp only [walkDstFiberEquiv, Equiv.coe_fn_mk] at heq
    rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective),
      tsum_fintype, margDst_def]
    exact Finset.sum_congr rfl fun x _ ↦ (transportPlan_def q (x, y)).symm
  simp only [funext_iff, hsrc, hdst]

/-- `q` connects `μ` to `ν` if and only if `q ∈ FeasibleProfiles G (PiCouplings μ ν)`. -/
theorem connectsDist_iff_mem_feasibleProfiles [Fintype V] (q : Walk G → ℝ) (μ ν : V → ℝ) :
    ConnectsDist q μ ν ↔ q ∈ FeasibleProfiles G (PiCouplings μ ν) := by
  rw [connectsDist_iff, mem_feasibleProfiles_iff, mem_piCouplings_iff]
  exact ⟨fun ⟨hq, h1, h2⟩ ↦ ⟨hq, transportPlan_mem_probDistSet hq, h1, h2⟩,
    fun ⟨hq, _, h1, h2⟩ ↦ ⟨hq, h1, h2⟩⟩

private theorem exists_walk_of_transportPlan_pos {q : Walk G → ℝ} {x y : V}
    (hp : 0 < transportPlan q (x, y)) : ∃ w : Walk G, w.src = x ∧ w.dst = y := by
  rw [transportPlan_def] at hp
  by_contra hnone; push Not at hnone
  have : IsEmpty {w : Walk G // w.src = x ∧ w.dst = y} := ⟨fun w ↦ hnone w.1 w.2.1 w.2.2⟩
  simp at hp

private theorem expected_edistWeight_eq_tsum_edistWeight [Fintype V] (ξ : Edge G → ℝ≥0∞)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) :
    ∑' w : Walk G, edistWeight ξ w.src w.dst * ENNReal.ofReal (q w) =
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) := by
  have heq := (walkPairFiberEquiv' G).tsum_eq
    (fun w : Walk G ↦ edistWeight ξ w.src w.dst * ENNReal.ofReal (q w))
  simp only [walkPairFiberEquiv', Equiv.coe_fn_mk] at heq
  rw [← heq, tsum_sigma', tsum_fintype]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcongr :
      (∑' w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2},
        edistWeight ξ w.1.src w.1.dst * ENNReal.ofReal (q w.1)) =
      ∑' w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2},
        edistWeight ξ p.1 p.2 * ENNReal.ofReal (q w.1) := tsum_congr fun w ↦ by rw [w.2.1, w.2.2]
  rw [hcongr, ENNReal.tsum_mul_left, transportPlan_def]
  have hs : Summable fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ q w.1 :=
    (ProbDistSet.summable hq).comp_injective Subtype.coe_injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦
    q w.1) (fun w ↦ ProbDistSet.nonneg hq w.1) hs]

private theorem expected_edistWeight_lt_top [Fintype V] {ξ : Edge G → ℝ≥0∞}
    (hfin : ∀ e : Edge G, ξ e ≠ ⊤) (q : Walk G → ℝ) :
    ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) < ⊤ := by
  rw [ENNReal.sum_lt_top]
  intro p _
  by_cases hp : transportPlan q p ≤ 0
  · rw [ENNReal.ofReal_eq_zero.2 hp, mul_zero]; exact ENNReal.zero_lt_top
  · obtain ⟨w, hws, hwd⟩ := exists_walk_of_transportPlan_pos (lt_of_not_ge hp)
    have hdw : edistWeight ξ p.1 p.2 ≠ ⊤ :=
      (edistWeight_ne_top_iff_nonempty_walk hfin p.1 p.2).2 ⟨w, hws, hwd⟩
    exact ENNReal.mul_lt_top hdw.lt_top ENNReal.ofReal_lt_top

private theorem expected_edistWeight_le_expected_walkLengthENN [Fintype V] (ξ : Edge G → ℝ≥0∞)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) :
    ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
      ∑' w : Walk G, walkLengthENN ξ w * ENNReal.ofReal (q w) := by
  rw [← expected_edistWeight_eq_tsum_edistWeight ξ hq]
  exact tsum_le_tsum fun w ↦ mul_le_mul' (edistWeight_le_walkLengthENN ξ rfl rfl) le_rfl

/-- Characterization of path profiles supported on geodesics (`lem:char` in `ℝ≥0∞`): for finite
edge weights `ξ : Edge G → ℝ≥0∞`, a profile `q ∈ ProbDistSet (Walk G)` is supported on
`IsGeodesic ξ` if and only if its expected walk length equals the expected geodesic distance under
`transportPlan q`. -/
theorem isGeodesic_support_iff_expected_walkLengthENN [Fintype V] {ξ : Edge G → ℝ≥0∞}
    (hfin : ∀ e : Edge G, ξ e ≠ ⊤) {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) :
    (∀ w : Walk G, 0 < q w → IsGeodesic ξ w) ↔
      ∑' w : Walk G, walkLengthENN ξ w * ENNReal.ofReal (q w) =
        ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) := by
  classical
  rw [← expected_edistWeight_eq_tsum_edistWeight ξ hq]
  constructor
  · intro hgeo
    refine tsum_congr fun w ↦ ?_
    by_cases hqw : 0 < q w
    · rw [(isGeodesic_iff ξ w).1 (hgeo w hqw)]
    · simp [le_antisymm (le_of_not_gt hqw) (ProbDistSet.nonneg hq w)]
  · intro heq
    by_contra hnot; push Not at hnot
    obtain ⟨w₀, hqw₀, hnotgeo⟩ := hnot
    let f : Walk G → ℝ≥0∞ := fun w ↦ edistWeight ξ w.src w.dst * ENNReal.ofReal (q w)
    let g : Walk G → ℝ≥0∞ := fun w ↦ walkLengthENN ξ w * ENNReal.ofReal (q w)
    have hdw_lt : edistWeight ξ w₀.src w₀.dst < walkLengthENN ξ w₀ :=
      lt_of_le_of_ne (edistWeight_le_walkLengthENN ξ rfl rfl) fun heq_w ↦
        hnotgeo ((isGeodesic_iff ξ w₀).2 heq_w.symm)
    have hf₀_lt : f w₀ < g w₀ :=
      ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 hqw₀).ne' ENNReal.ofReal_ne_top hdw_lt
    have hf_sum_lt : ∑' w : Walk G, f w < ⊤ := by
      change ∑' w : Walk G, edistWeight ξ w.src w.dst * ENNReal.ofReal (q w) < ⊤
      rw [expected_edistWeight_eq_tsum_edistWeight ξ hq]
      exact expected_edistWeight_lt_top hfin q
    have hf_split := tsum_eq_add_tsum_ite (f := f) w₀
    have hg_split := tsum_eq_add_tsum_ite (f := g) w₀
    have hrest_ne_top := lt_top_iff_ne_top.1 (ENNReal.add_lt_top.1 (hf_split ▸ hf_sum_lt)).2
    have hstrict : ∑' w : Walk G, f w < ∑' w : Walk G, g w := by
      rw [hf_split, hg_split]
      refine ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hf₀_lt (tsum_le_tsum fun w ↦ ?_)
      by_cases hw : w = w₀
      · simp [hw]
      · simp only [hw, ↓reduceIte]
        exact mul_le_mul' (edistWeight_le_walkLengthENN ξ rfl rfl) le_rfl
    exact hstrict.ne heq.symm

private theorem expected_walkLengthENN_eq_ofReal_tsum {ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, 0 ≤ ξ e) {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G))
    (hsumm : Summable fun w : Walk G ↦ walkLength ξ w * q w) :
    ∑' w : Walk G, walkLengthENN (toENNReal ξ) w * ENNReal.ofReal (q w) =
      ENNReal.ofReal (∑' w : Walk G, walkLength ξ w * q w) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun w ↦ mul_nonneg (walkLength_nonneg hξ w)
    (ProbDistSet.nonneg hq w)) hsumm]
  exact tsum_congr fun w ↦ by
    rw [walkLengthENN_toENNReal hξ, ENNReal.ofReal_mul (walkLength_nonneg hξ w)]

private theorem expected_edistWeight_eq_ofReal_sum [Fintype V] {ξ : Edge G → ℝ}
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) :
    ∑ p : V × V, edistWeight (toENNReal ξ) p.1 p.2 * ENNReal.ofReal (transportPlan q p) =
      ENNReal.ofReal
        (∑ p : V × V, (edistWeight (toENNReal ξ) p.1 p.2).toReal * transportPlan q p) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
    mul_nonneg ENNReal.toReal_nonneg (transportPlan_nonneg (ProbDistSet.nonneg hq) p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : transportPlan q p ≤ 0
  · simp [le_antisymm hp (transportPlan_nonneg (ProbDistSet.nonneg hq) p)]
  · obtain ⟨w, hws, hwd⟩ := exists_walk_of_transportPlan_pos (lt_of_not_ge hp)
    have hdw : edistWeight (toENNReal ξ) p.1 p.2 ≠ ⊤ :=
      (edistWeight_ne_top_iff_nonempty_walk (toENNReal_ne_top ξ) p.1 p.2).2 ⟨w, hws, hwd⟩
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hdw]

/-- If `q ∈ ProbDistSet (Walk G)` is supported on geodesics of `toENNReal ξ`, then
`w ↦ walkLength ξ w * q w` is summable in `ℝ`. -/
theorem summable_walkLength_mul_of_isGeodesic_support [Finite V] {ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, 0 ≤ ξ e) {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G))
    (hgeo : ∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal ξ) w) :
    Summable fun w : Walk G ↦ walkLength ξ w * q w := by
  have instFin : Fintype V := Fintype.ofFinite V
  have heq := (isGeodesic_support_iff_expected_walkLengthENN (toENNReal_ne_top ξ) hq).1 hgeo
  have hfin : ∑' w : Walk G, walkLengthENN (toENNReal ξ) w * ENNReal.ofReal (q w) < ⊤ := by
    rw [heq]; exact expected_edistWeight_lt_top (toENNReal_ne_top ξ) q
  have hcongr : (fun w : Walk G ↦ ENNReal.ofReal (walkLength ξ w * q w)) =
      fun w ↦ walkLengthENN (toENNReal ξ) w * ENNReal.ofReal (q w) := by
    ext w; rw [walkLengthENN_toENNReal hξ, ENNReal.ofReal_mul (walkLength_nonneg hξ w)]
  have hs := ENNReal.summable_toReal (by rw [hcongr]; exact hfin.ne)
  exact hs.congr fun w ↦
    ENNReal.toReal_ofReal (mul_nonneg (walkLength_nonneg hξ w) (ProbDistSet.nonneg hq w))

/-- Real-valued form of `lem:char`: when `w ↦ walkLength ξ w * q w` is summable, `q` is
supported on geodesics if and only if `∑' w, walkLength ξ w * q w` equals the expected
geodesic distance under `transportPlan q`. -/
theorem isGeodesic_support_iff_expected_walkLength [Fintype V] (ξ : Edge G → ℝ)
    (hξ : ∀ e : Edge G, 0 ≤ ξ e) {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G))
    (hsumm : Summable fun w : Walk G ↦ walkLength ξ w * q w) :
    (∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal ξ) w) ↔
      ∑' w : Walk G, walkLength ξ w * q w =
        ∑ p : V × V, (edistWeight (toENNReal ξ) p.1 p.2).toReal * transportPlan q p := by
  rw [isGeodesic_support_iff_expected_walkLengthENN (toENNReal_ne_top ξ) hq,
    expected_walkLengthENN_eq_ofReal_tsum hξ hq hsumm,
    expected_edistWeight_eq_ofReal_sum hq]
  have hL : 0 ≤ ∑' w : Walk G, walkLength ξ w * q w :=
    tsum_nonneg fun w ↦ mul_nonneg (walkLength_nonneg hξ w) (ProbDistSet.nonneg hq w)
  have hR : 0 ≤ ∑ p : V × V, (edistWeight (toENNReal ξ) p.1 p.2).toReal * transportPlan q p :=
    Finset.sum_nonneg fun p _ ↦
      mul_nonneg ENNReal.toReal_nonneg (transportPlan_nonneg (ProbDistSet.nonneg hq) p)
  exact ENNReal.ofReal_eq_ofReal_iff hL hR

/-- Coupling family characterization (`rmk:MR3986796`): couplings with fixed source marginal `μ`
and target support contained in `S` equal `⋃_{ν ∈ ProbDistSet V, {ν > 0} ⊆ S} PiCouplings μ ν`. -/
theorem piCouplings_iUnion_dst_subset [Fintype V] (μ : V → ℝ) (S : Set V) :
    {γ ∈ ProbDistSet (V × V) | margSrc γ = μ ∧ {y : V | 0 < margDst γ y} ⊆ S} =
      ⋃ ν ∈ {ν ∈ ProbDistSet V | {y : V | 0 < ν y} ⊆ S}, PiCouplings μ ν := by
  ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_piCouplings_iff, exists_prop]
  exact ⟨fun ⟨hγ, hsrc, hdst⟩ ↦ ⟨margDst γ, ⟨margDst_mem_probDistSet hγ, hdst⟩, hγ, hsrc, rfl⟩,
    fun ⟨_, ⟨_, hνS⟩, hγ, hsrc, hdst⟩ ↦ ⟨hγ, hsrc, hdst ▸ hνS⟩⟩

/-- Coupling family characterization (`rmk:capacity`): couplings whose source and target marginal
supports lie in `S₁` and `S₂` equal `⋃ μ ∈ ..., ⋃ ν ∈ ..., PiCouplings μ ν`. -/
theorem piCouplings_iUnion_src_dst_subset [Fintype V] (S₁ S₂ : Set V) :
    {γ ∈ ProbDistSet (V × V) |
        {x : V | 0 < margSrc γ x} ⊆ S₁ ∧ {y : V | 0 < margDst γ y} ⊆ S₂} =
      ⋃ μ ∈ {μ ∈ ProbDistSet V | {x : V | 0 < μ x} ⊆ S₁},
        ⋃ ν ∈ {ν ∈ ProbDistSet V | {y : V | 0 < ν y} ⊆ S₂}, PiCouplings μ ν := by
  ext γ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_piCouplings_iff, exists_prop]
  exact ⟨fun ⟨hγ, hsrc, hdst⟩ ↦ ⟨margSrc γ, ⟨margSrc_mem_probDistSet hγ, hsrc⟩,
      margDst γ, ⟨margDst_mem_probDistSet hγ, hdst⟩, hγ, rfl, rfl⟩,
    fun ⟨_, ⟨_, hμS⟩, _, ⟨_, hνS⟩, hγ, hsrc, hdst⟩ ↦ ⟨hγ, hsrc ▸ hμS, hdst ▸ hνS⟩⟩

private theorem expected_edistWeight_lt_top_iff [Fintype V] {γ : V × V → ℝ}
    (hγ : γ ∈ ProbDistSet (V × V)) (ξ : Edge G → ℝ≥0∞) :
    (∀ x y : V, 0 < γ (x, y) → edistWeight ξ x y < ⊤) ↔
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) < ⊤ := by
  rw [ENNReal.sum_lt_top]; constructor
  · intro h3 p _
    by_cases hp : 0 < γ p
    · exact ENNReal.mul_lt_top (h3 p.1 p.2 hp) ENNReal.ofReal_lt_top
    · simp [le_antisymm (le_of_not_gt hp) (ProbDistSet.nonneg hγ p)]
  · intro h4 x y hxy
    have hpos : ENNReal.ofReal (γ (x, y)) ≠ 0 := (ENNReal.ofReal_pos.2 hxy).ne'
    rcases ENNReal.mul_lt_top_iff.1 (h4 (x, y) (Finset.mem_univ _)) with ⟨hlt, _⟩ | h0 | h0
    · exact hlt
    · rw [h0]; exact ENNReal.zero_lt_top
    · exact absurd h0 hpos

private theorem summable_smul_of_probDistSet {α : Type*} {q : α → ℝ}
    (hq : q ∈ ProbDistSet α) (c : ℝ) : Summable (c • q) :=
  ⟨c * 1, (ProbDistSet.hasSum hq).mul_left c⟩

private theorem exists_walk_profile_of_supp_pos [Finite V] {γ : V × V → ℝ}
    (hγ : γ ∈ ProbDistSet (V × V))
    (hconn : ∀ x y : V, 0 < γ (x, y) → ∃ w : Walk G, w.src = x ∧ w.dst = y) :
    ∃ q ∈ ProbDistSet (Walk G), transportPlan q = γ := by
  classical
  have instFin : Fintype V := Fintype.ofFinite V
  let supp : (V × V → ℝ) → Finset (V × V) := fun γ' ↦ Finset.univ.filter fun p : V × V ↦ 0 < γ' p
  suffices hgen : ∀ k : ℕ, ∀ γ' ∈ ProbDistSet (V × V), (supp γ').card = k →
      (∀ x y : V, 0 < γ' (x, y) → ∃ w : Walk G, w.src = x ∧ w.dst = y) →
      ∃ q ∈ ProbDistSet (Walk G), transportPlan q = γ' from hgen (supp γ).card γ hγ rfl hconn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro γ' hγ' hcard hconn'
    have hsum1 : ∑ p : V × V, γ' p = 1 := (mem_probDistSet_iff_sum.1 hγ').2
    have hne_supp : (supp γ').Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ p : V × V, γ' p = 0 := Finset.sum_eq_zero fun p _ ↦ by
        have hp : p ∉ supp γ' := hempty ▸ Finset.notMem_empty p
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
        exact le_antisymm hp (ProbDistSet.nonneg hγ' p)
      linarith
    obtain ⟨p₀, hp₀⟩ := hne_supp
    have hp₀_pos : 0 < γ' p₀ := (Finset.mem_filter.1 hp₀).2
    obtain ⟨w₀, hw₀s, hw₀d⟩ := hconn' p₀.1 p₀.2 hp₀_pos
    by_cases hk1 : k ≤ 1
    · have hcard1 : (supp γ').card = 1 := le_antisymm (hcard ▸ hk1) (Finset.card_pos.2 ⟨p₀, hp₀⟩)
      obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.1 hcard1
      have hp₀_eq : p₀ = p₁ := Finset.mem_singleton.1 (hp₁_eq ▸ hp₀)
      subst hp₀_eq
      have hother : ∀ p : V × V, p ≠ p₀ → γ' p = 0 := fun p hne ↦ by
        have hp : p ∉ supp γ' := by rw [hp₁_eq, Finset.mem_singleton]; exact hne
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
        exact le_antisymm hp (ProbDistSet.nonneg hγ' p)
      have hp₀_one : γ' p₀ = 1 := by
        rw [← hsum1, Finset.sum_eq_single p₀ (fun p _ hp ↦ hother p hp)
          (fun h ↦ absurd (Finset.mem_univ p₀) h)]
      have hγ'_eq : γ' = basisVec p₀ := by
        ext p; by_cases hp : p = p₀
        · subst hp; rw [hp₀_one, basisVec_apply_self]
        · rw [hother p hp, basisVec_apply_of_ne hp]
      refine ⟨basisVec w₀, basisVec_mem_probDistSet w₀, ?_⟩
      rw [transportPlan_single_walk, hw₀s, hw₀d, hγ'_eq]
    · obtain ⟨p₁, hp₁, hp₁_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (supp γ').card) p₀
      have hp₁_pos : 0 < γ' p₁ := (Finset.mem_filter.1 hp₁).2
      have hle_sum : γ' p₀ + γ' p₁ ≤ ∑ p : V × V, γ' p := by
        calc γ' p₀ + γ' p₁ = ∑ p ∈ ({p₀, p₁} : Finset (V × V)), γ' p := by
              rw [Finset.sum_pair hp₁_ne.symm]
          _ ≤ ∑ p : V × V, γ' p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun p _ _ ↦ ProbDistSet.nonneg hγ' p
      have h1sub_pos : 0 < 1 - γ' p₀ := sub_pos.2 (by linarith)
      let γ₁ : V × V → ℝ := (1 - γ' p₀)⁻¹ • (γ' - γ' p₀ • basisVec p₀)
      have hγ₁_mem : γ₁ ∈ ProbDistSet (V × V) := by
        rw [mem_probDistSet_iff_sum]; refine ⟨fun p ↦ ?_, ?_⟩
        · dsimp only [γ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          by_cases hp : p = p₀
          · subst hp; simp [basisVec_apply_self]
          · rw [basisVec_apply_of_ne hp, mul_zero, sub_zero]
            exact mul_nonneg (inv_nonneg.2 h1sub_pos.le) (ProbDistSet.nonneg hγ' p)
        · simp only [γ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, hsum1]
          have hbv : ∑ p : V × V, basisVec p₀ p = 1 := by
            rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ basisVec_apply_of_ne hp)
              (fun h ↦ absurd (Finset.mem_univ p₀) h), basisVec_apply_self]
          rw [hbv, mul_one, inv_mul_cancel₀ h1sub_pos.ne']
      have hsupp_eq : supp γ₁ = (supp γ').erase p₀ := by
        ext p; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          γ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hp : p = p₀
        · subst hp; simp [basisVec_apply_self]
        · rw [basisVec_apply_of_ne hp, mul_zero, sub_zero,
            mul_pos_iff_of_pos_left (inv_pos.2 h1sub_pos)]
          exact ⟨fun h ↦ ⟨hp, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have hconn₁ : ∀ x y : V, 0 < γ₁ (x, y) → ∃ w : Walk G, w.src = x ∧ w.dst = y := by
        intro x y hxy
        have hmem : (x, y) ∈ supp γ₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩
        rw [hsupp_eq] at hmem
        exact hconn' x y (Finset.mem_filter.1 (Finset.mem_of_mem_erase hmem)).2
      obtain ⟨q₁, hq₁, htp₁⟩ :=
        ih (k - 1) (by omega) γ₁ hγ₁_mem (by rw [hsupp_eq, Finset.card_erase_of_mem hp₀, hcard])
          hconn₁
      refine ⟨(1 - γ' p₀) • q₁ + γ' p₀ • basisVec w₀,
        convex_probDistSet (Walk G) hq₁ (basisVec_mem_probDistSet w₀) h1sub_pos.le
          hp₀_pos.le (by ring), ?_⟩
      have hs₁ := summable_smul_of_probDistSet hq₁ (1 - γ' p₀)
      have hs₂ := summable_smul_of_probDistSet (basisVec_mem_probDistSet w₀) (γ' p₀)
      rw [transportPlan_add hs₁ hs₂, transportPlan_smul, transportPlan_smul, htp₁,
        transportPlan_single_walk, hw₀s, hw₀d]
      ext p; simp only [γ₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ h1sub_pos.ne', one_mul]; ring

/-- Four-way connectivity equivalence (`lem:connect`) for a joint distribution
`γ ∈ ProbDistSet (V × V)` and a finite nonnegative edge metric `ξ : Edge G → ℝ≥0∞`. -/
theorem transportPlan_mem_range_iff_four_equiv [Fintype V] {γ : V × V → ℝ}
    (hγ : γ ∈ ProbDistSet (V × V)) (ξ : Edge G → ℝ≥0∞) (hfin : ∀ e : Edge G, ξ e ≠ ⊤) :
    [ ∃ q ∈ ProbDistSet (Walk G), transportPlan q = γ,
      ∀ x y : V, 0 < γ (x, y) → ∃ w : Walk G, w.src = x ∧ w.dst = y,
      ∀ x y : V, 0 < γ (x, y) → edistWeight ξ x y < ⊤,
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) < ⊤ ].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨q, _, rfl⟩ x y hp
    exact exists_walk_of_transportPlan_pos hp
  tfae_have 2 ↔ 3 := forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ by
    rw [lt_top_iff_ne_top, edistWeight_ne_top_iff_nonempty_walk hfin]
  tfae_have 3 ↔ 4 := expected_edistWeight_lt_top_iff hγ ξ
  tfae_have 2 → 1 := exists_walk_profile_of_supp_pos hγ
  tfae_finish

/-- The range `transportPlan '' ProbDistSet (Walk G)` is closed in `V × V → ℝ`. -/
theorem isClosed_transportPlan_image_probDistSet [Finite V] :
    IsClosed (transportPlan '' ProbDistSet (Walk G)) := by
  have instFin : Fintype V := Fintype.ofFinite V
  have heq : transportPlan '' ProbDistSet (Walk G) =
      ProbDistSet (V × V) ∩
        ⋂ p : {p : V × V // ¬ ∃ w : Walk G, w.src = p.1 ∧ w.dst = p.2},
          {γ : V × V → ℝ | γ p.1 = 0} := by
    ext γ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨transportPlan_mem_probDistSet hq, fun p ↦ ?_⟩
      by_contra hne
      have hpos : 0 < transportPlan q p.1 :=
        lt_of_le_of_ne (transportPlan_nonneg (ProbDistSet.nonneg hq) p.1) (Ne.symm hne)
      exact p.2 (exists_walk_of_transportPlan_pos hpos)
    · rintro ⟨hγ, hzero⟩
      refine exists_walk_profile_of_supp_pos hγ fun x y hxy ↦ ?_
      by_contra hnone; have h0 := hzero ⟨(x, y), hnone⟩; linarith
  rw [heq]
  exact isCompact_probDistSet.isClosed.inter
    (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply p.1) continuous_const)

private theorem transportPlan_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Walk G → ℝ) (hf : ∀ i ∈ s, Summable (f i)) :
    transportPlan (∑ i ∈ s, f i) = ∑ i ∈ s, transportPlan (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p; simp [transportPlan_def]
  | @insert a s ha ih =>
    have hs : Summable (∑ i ∈ s, f i) :=
      (summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).congr fun w ↦
        (Finset.sum_apply w s f).symm
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      transportPlan_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem transportPlan_finset_sum_smul_basisVec {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (w : ι → Walk G) (p : V × V) :
    transportPlan (∑ i ∈ s, c i • basisVec (w i)) p =
      ∑ i ∈ s, c i * basisVec ((w i).src, (w i).dst) p := by
  have hs : ∀ i ∈ s, Summable (c i • basisVec (w i)) :=
    fun i _ ↦ summable_smul_of_probDistSet (basisVec_mem_probDistSet (w i)) (c i)
  rw [transportPlan_finset_sum s _ hs]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transportPlan_smul, transportPlan_single_walk]

/-- Existence of a simple geodesic path profile realizing any reachable transport plan. -/
theorem exists_simple_geodesic_profile_of_mem_range [Finite V] (ξ : Edge G → ℝ≥0∞)
    {γ : V × V → ℝ} (hγ : γ ∈ transportPlan '' ProbDistSet (Walk G)) :
    ∃ q ∈ FeasibleProfiles G {γ},
      (∀ w : Walk G, 0 < q w → IsGeodesic ξ w ∧ w.IsSimple) ∧ HasFiniteFlow q := by
  classical
  have instFin : Fintype V := Fintype.ofFinite V
  obtain ⟨q₀, hq₀, rfl⟩ := hγ
  have hγ_mem : transportPlan q₀ ∈ ProbDistSet (V × V) := transportPlan_mem_probDistSet hq₀
  have hconn : ∀ p : V × V, 0 < transportPlan q₀ p → ∃ w : Walk G, w.src = p.1 ∧ w.dst = p.2 :=
    fun _ hp ↦ exists_walk_of_transportPlan_pos hp
  let swOf : V × V → SimpleWalk G := fun p ↦
    if hp : 0 < transportPlan q₀ p then
      (exists_simple_geodesic_of_nonempty_walk ξ (hconn p hp)).choose
    else ⟨Walk.nil p.1, Walk.isSimple_nil p.1⟩
  have hsw_src : ∀ p : V × V, 0 < transportPlan q₀ p → (swOf p).1.src = p.1 := fun p hp ↦ by
    simp only [swOf, hp, ↓reduceDIte]
    exact (exists_simple_geodesic_of_nonempty_walk ξ (hconn p hp)).choose_spec.1
  have hsw_dst : ∀ p : V × V, 0 < transportPlan q₀ p → (swOf p).1.dst = p.2 := fun p hp ↦ by
    simp only [swOf, hp, ↓reduceDIte]
    exact (exists_simple_geodesic_of_nonempty_walk ξ (hconn p hp)).choose_spec.2.1
  have hsw_geo : ∀ p : V × V, 0 < transportPlan q₀ p → IsGeodesic ξ (swOf p).1 := fun p hp ↦ by
    simp only [swOf, hp, ↓reduceDIte]
    have hsp := (exists_simple_geodesic_of_nonempty_walk ξ (hconn p hp)).choose_spec
    rw [isGeodesic_iff, hsp.1, hsp.2.1]; exact hsp.2.2
  let q : Walk G → ℝ := ∑ p : V × V, transportPlan q₀ p • basisVec (swOf p).1
  have hq_nonneg : ∀ w : Walk G, 0 ≤ q w := fun w ↦ by
    simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (ProbDistSet.nonneg hγ_mem p) (basisVec_nonneg _ _)
  have hq_hasSum : HasSum q 1 := by
    have h1 : ∑ p : V × V, transportPlan q₀ p = 1 := (mem_probDistSet_iff_sum.1 hγ_mem).2
    have hsum := hasSum_sum fun p (_ : p ∈ (Finset.univ : Finset (V × V))) ↦
      (ProbDistSet.hasSum (basisVec_mem_probDistSet (swOf p).1)).mul_left (transportPlan q₀ p)
    have hq_eq : q = fun w ↦ ∑ p : V × V, transportPlan q₀ p * basisVec (swOf p).1 w := by
      ext w; simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum1 : ∑ p : V × V, transportPlan q₀ p * 1 = 1 := by simp [h1]
    rw [← hq_eq, hsum1] at hsum
    exact hsum
  have htp : transportPlan q = transportPlan q₀ := by
    ext p'
    change transportPlan (∑ p : V × V, transportPlan q₀ p • basisVec (swOf p).1) p' = _
    rw [transportPlan_finset_sum_smul_basisVec Finset.univ (transportPlan q₀)
      (fun p ↦ (swOf p).1) p']
    rw [Finset.sum_eq_single p']
    · by_cases hp' : 0 < transportPlan q₀ p'
      · rw [hsw_src p' hp', hsw_dst p' hp', Prod.mk.eta, basisVec_apply_self, mul_one]
      · simp [le_antisymm (le_of_not_gt hp') (ProbDistSet.nonneg hγ_mem p')]
    · intro p _ hp
      by_cases hpos : 0 < transportPlan q₀ p
      · rw [hsw_src p hpos, hsw_dst p hpos, Prod.mk.eta, basisVec_apply_of_ne hp.symm, mul_zero]
      · simp [le_antisymm (le_of_not_gt hpos) (ProbDistSet.nonneg hγ_mem p)]
    · intro h; exact absurd (Finset.mem_univ p') h
  have hsupp : ∀ w : Walk G, 0 < q w → IsGeodesic ξ w ∧ w.IsSimple := by
    intro w hw; simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw
    have h0 : ∑ p : V × V, (0 : ℝ) < ∑ p : V × V, transportPlan q₀ p * basisVec (swOf p).1 w := by
      simpa only [Finset.sum_const_zero] using hw
    obtain ⟨p, _, hp⟩ := Finset.exists_lt_of_sum_lt h0
    have hp_pos : 0 < transportPlan q₀ p := by
      by_contra hle; simp [le_antisymm (le_of_not_gt hle) (ProbDistSet.nonneg hγ_mem p)] at hp
    have hw_eq : w = (swOf p).1 := by
      by_contra hne; rw [basisVec_apply_of_ne hne, mul_zero] at hp; exact lt_irrefl 0 hp
    rw [hw_eq]; exact ⟨hsw_geo p hp_pos, (swOf p).2⟩
  exact ⟨q, ⟨⟨hq_nonneg, hq_hasSum⟩, htp⟩, hsupp, hasFiniteFlow_of_simple_support fun w hw ↦
    (hsupp w (lt_of_le_of_ne (hq_nonneg w) hw.symm)).2⟩

/-- Existence of geodesic profiles (`lem:exis_geo`): given any reachable transport plan
`γ ∈ transportPlan '' ProbDistSet (Walk G)`, there exists `q ∈ FeasibleProfiles G {γ}` supported on
geodesics with finite edge flow. -/
theorem exists_geodesic_profile_of_mem_range [Finite V] (ξ : Edge G → ℝ≥0∞)
    {γ : V × V → ℝ} (hγ : γ ∈ transportPlan '' ProbDistSet (Walk G)) :
    ∃ q ∈ FeasibleProfiles G {γ}, (∀ w : Walk G, 0 < q w → IsGeodesic ξ w) ∧ HasFiniteFlow q := by
  obtain ⟨q, hq, hsupp, hfin⟩ := exists_simple_geodesic_profile_of_mem_range ξ hγ
  exact ⟨q, hq, fun w hw ↦ (hsupp w hw).1, hfin⟩

/-- Existence of simple-path profiles (`cor:3`): any reachable transport plan is realized by a
profile supported on simple walks with finite edge flow. -/
theorem exists_simple_profile_of_mem_range [Finite V] {γ : V × V → ℝ}
    (hγ : γ ∈ transportPlan '' ProbDistSet (Walk G)) :
    ∃ q ∈ FeasibleProfiles G {γ}, (∀ w : Walk G, 0 < q w → w.IsSimple) ∧ HasFiniteFlow q := by
  obtain ⟨q, hq, hsupp, hfin⟩ := exists_simple_geodesic_profile_of_mem_range (fun _ ↦ 1) hγ
  exact ⟨q, hq, fun w hw ↦ (hsupp w hw).2, hfin⟩

/-- A feasible profile `q ∈ FeasibleProfiles G Γ` is *efficient* with respect to `Γ` and `ξ`
when its induced transport plan `transportPlan q` minimizes the expected `d_ξ`-cost over `Γ`. -/
def IsEfficientProfile [Fintype V] (ξ : Edge G → ℝ≥0∞) (Γ : Set (V × V → ℝ))
    (q : Walk G → ℝ) : Prop :=
  q ∈ FeasibleProfiles G Γ ∧
    ∀ γ ∈ Γ,
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
        ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p)

theorem isEfficientProfile_def [Fintype V] (ξ : Edge G → ℝ≥0∞) (Γ : Set (V × V → ℝ))
    (q : Walk G → ℝ) :
    IsEfficientProfile ξ Γ q ↔
      q ∈ FeasibleProfiles G Γ ∧
        ∀ γ ∈ Γ,
          ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
            ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) := Iff.rfl

@[simp, grind =] theorem isEfficientProfile_iff [Fintype V] (ξ : Edge G → ℝ≥0∞)
    (Γ : Set (V × V → ℝ)) (q : Walk G → ℝ) :
    IsEfficientProfile ξ Γ q ↔
      q ∈ FeasibleProfiles G Γ ∧
        ∀ γ ∈ Γ,
          ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
            ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) := Iff.rfl

theorem IsEfficientProfile.feasible [Fintype V] {ξ : Edge G → ℝ≥0∞} {Γ : Set (V × V → ℝ)}
    {q : Walk G → ℝ} (hq : IsEfficientProfile ξ Γ q) : q ∈ FeasibleProfiles G Γ := hq.1

theorem IsEfficientProfile.le [Fintype V] {ξ : Edge G → ℝ≥0∞} {Γ : Set (V × V → ℝ)}
    {q : Walk G → ℝ} (hq : IsEfficientProfile ξ Γ q) {γ : V × V → ℝ} (hγ : γ ∈ Γ) :
    ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) := hq.2 γ hγ

/-- Infimal characterization of geodesic efficient profiles: a feasible profile `q ∈ Q(Γ)` is
supported on geodesics and efficient with respect to `Γ` for finite weights `ξ : Edge G → ℝ≥0∞`
if and only if its expected walk length equals `sInf` of the expected geodesic distance over `Γ`. -/
theorem isGeodesic_and_isEfficientProfile_iff [Fintype V] {ξ : Edge G → ℝ≥0∞}
    (hfin : ∀ e : Edge G, ξ e ≠ ⊤) (Γ : Set (V × V → ℝ)) {q : Walk G → ℝ}
    (hq : q ∈ FeasibleProfiles G Γ) :
    ((∀ w : Walk G, 0 < q w → IsGeodesic ξ w) ∧ IsEfficientProfile ξ Γ q) ↔
      ∑' w : Walk G, walkLengthENN ξ w * ENNReal.ofReal (q w) =
        sInf ((fun γ ↦ ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p)) '' Γ) := by
  have hge1 :
      sInf ((fun γ ↦ ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p)) '' Γ) ≤
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) :=
    sInf_le ⟨transportPlan q, hq.2, rfl⟩
  have hge2 :
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
      ∑' w : Walk G, walkLengthENN ξ w * ENNReal.ofReal (q w) :=
    expected_edistWeight_le_expected_walkLengthENN ξ hq.1
  constructor
  · rintro ⟨hgeo, heff⟩
    rw [(isGeodesic_support_iff_expected_walkLengthENN hfin hq.1).1 hgeo]
    exact le_antisymm (le_sInf fun _ ⟨γ, hγ, h⟩ ↦ h ▸ heff.le hγ) hge1
  · intro heq
    have hle1 :
        ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (transportPlan q p) ≤
        sInf ((fun γ ↦ ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p)) '' Γ) :=
      hge2.trans heq.le
    refine ⟨(isGeodesic_support_iff_expected_walkLengthENN hfin hq.1).2
      (le_antisymm (heq.trans_le hge1) hge2), hq, fun γ hγ ↦ hle1.trans (sInf_le ⟨γ, hγ, rfl⟩)⟩

/-- Existence of efficient geodesic profiles (`cor:existence`): for closed `Γ ⊆ ProbDistSet (V × V)`
meeting `transportPlan '' ProbDistSet (Walk G)` and finite weights `ξ : Edge G → ℝ≥0∞`, there
exists an efficient geodesic profile `qStar ∈ FeasibleProfiles G Γ` with finite edge flow. -/
theorem exists_efficient_geodesic_profile [Fintype V] {ξ : Edge G → ℝ≥0∞}
    (hfin : ∀ e : Edge G, ξ e ≠ ⊤) {Γ : Set (V × V → ℝ)} (hΓclosed : IsClosed Γ)
    (hΓsub : Γ ⊆ ProbDistSet (V × V))
    (hne : (Γ ∩ transportPlan '' ProbDistSet (Walk G)).Nonempty) :
    ∃ qStar ∈ FeasibleProfiles G Γ,
      (∀ w : Walk G, 0 < qStar w → IsGeodesic ξ w) ∧
        IsEfficientProfile ξ Γ qStar ∧ HasFiniteFlow qStar := by
  let Γ₀ : Set (V × V → ℝ) := Γ ∩ transportPlan '' ProbDistSet (Walk G)
  have hΓ₀_compact : IsCompact Γ₀ := isCompact_probDistSet.of_isClosed_subset
    (hΓclosed.inter isClosed_transportPlan_image_probDistSet) (fun _ h ↦ hΓsub h.1)
  let realCost : (V × V → ℝ) → ℝ := fun γ ↦
    ∑ p : V × V, (edistWeight ξ p.1 p.2).toReal * γ p
  have hcont : Continuous realCost := by fun_prop
  obtain ⟨γStar, hγStar_mem, hγStar_min⟩ := hΓ₀_compact.exists_isMinOn hne hcont.continuousOn
  obtain ⟨qStar, hqStar_mem, hgeo, hfinQ⟩ :=
    exists_geodesic_profile_of_mem_range ξ hγStar_mem.2
  have hqStar_feas : qStar ∈ FeasibleProfiles G Γ :=
    ⟨hqStar_mem.1, by rw [show transportPlan qStar = γStar from hqStar_mem.2]; exact hγStar_mem.1⟩
  have hcost_eq : ∀ γ ∈ Γ₀,
      ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) =
        ENNReal.ofReal (realCost γ) := by
    intro γ hγ
    have hγP : γ ∈ ProbDistSet (V × V) := hΓsub hγ.1
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ ↦
      mul_nonneg ENNReal.toReal_nonneg (ProbDistSet.nonneg hγP p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : 0 < γ p
    · obtain ⟨q, _, htp⟩ := hγ.2
      obtain ⟨w, hws, hwd⟩ := exists_walk_of_transportPlan_pos (htp ▸ hp : 0 < transportPlan q p)
      have hdw : edistWeight ξ p.1 p.2 ≠ ⊤ :=
        (edistWeight_ne_top_iff_nonempty_walk hfin p.1 p.2).2 ⟨w, hws, hwd⟩
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hdw]
    · simp [le_antisymm (le_of_not_gt hp) (ProbDistSet.nonneg hγP p)]
  refine ⟨qStar, hqStar_feas, hgeo, ⟨hqStar_feas, fun γ hγ ↦ ?_⟩, hfinQ⟩
  rw [show transportPlan qStar = γStar from hqStar_mem.2]
  by_cases hγ_rng : γ ∈ transportPlan '' ProbDistSet (Walk G)
  · rw [hcost_eq γStar hγStar_mem, hcost_eq γ ⟨hγ, hγ_rng⟩]
    exact ENNReal.ofReal_le_ofReal (hγStar_min ⟨hγ, hγ_rng⟩)
  · have htop : ∑ p : V × V, edistWeight ξ p.1 p.2 * ENNReal.ofReal (γ p) = ⊤ := by
      by_contra hne_top
      exact hγ_rng (exists_walk_profile_of_supp_pos (hΓsub hγ) fun x y hxy ↦
        (edistWeight_ne_top_iff_nonempty_walk hfin x y).1
          (((expected_edistWeight_lt_top_iff (hΓsub hγ) ξ).2
            (lt_top_iff_ne_top.2 hne_top) x y hxy).ne))
    rw [htop]; exact le_top

end GeodesicProfiles

/-! ### 3. Congestion, Potential Models, and Wardrop Equilibria (Sections 2.2–2.3) -/

section CongestionAndWardrop
variable {V : Type*} {G : Digraph V}

/-- Cost `g` is *local* at edge `e` if `g i e` depends only on `i e` for `i ∈ orthant (Edge G)`. -/
def IsLocalCost (g : (Edge G → ℝ) → (Edge G → ℝ)) (e : Edge G) : Prop :=
  ∀ i ∈ orthant (Edge G), ∀ j ∈ orthant (Edge G), i e = j e → g i e = g j e

theorem isLocalCost_def (g : (Edge G → ℝ) → (Edge G → ℝ)) (e : Edge G) :
    IsLocalCost g e ↔
      ∀ i ∈ orthant (Edge G), ∀ j ∈ orthant (Edge G), i e = j e → g i e = g j e := Iff.rfl

@[simp, grind =] theorem isLocalCost_iff (g : (Edge G → ℝ) → (Edge G → ℝ)) (e : Edge G) :
    IsLocalCost g e ↔
      ∀ i ∈ orthant (Edge G), ∀ j ∈ orthant (Edge G), i e = j e → g i e = g j e := Iff.rfl

/-- `H` is a `C¹` *potential* for the congestion cost `g` on the nonnegative orthant if
`ContDiffOn ℝ 1 H (orthant (Edge G))` and `gradWithin H i = g i` for all `i ∈ orthant (Edge G)`. -/
def IsPotentialFor [Fintype V] (H : (Edge G → ℝ) → ℝ)
    (g : (Edge G → ℝ) → (Edge G → ℝ)) : Prop :=
  ContDiffOn ℝ 1 H (orthant (Edge G)) ∧ ∀ i ∈ orthant (Edge G), gradWithin H i = g i

theorem isPotentialFor_def [Fintype V] (H : (Edge G → ℝ) → ℝ) (g : (Edge G → ℝ) → (Edge G → ℝ)) :
    IsPotentialFor H g ↔
      ContDiffOn ℝ 1 H (orthant (Edge G)) ∧ ∀ i ∈ orthant (Edge G), gradWithin H i = g i := Iff.rfl

@[simp, grind =] theorem isPotentialFor_iff [Fintype V] (H : (Edge G → ℝ) → ℝ)
    (g : (Edge G → ℝ) → (Edge G → ℝ)) :
    IsPotentialFor H g ↔
      ContDiffOn ℝ 1 H (orthant (Edge G)) ∧ ∀ i ∈ orthant (Edge G), gradWithin H i = g i := Iff.rfl

private theorem gradWithin_eq_iff_fderivWithin [Fintype V] (H : (Edge G → ℝ) → ℝ)
    (g : (Edge G → ℝ) → (Edge G → ℝ)) (i : Edge G → ℝ) :
    gradWithin H i = g i ↔
      ∀ v : Edge G → ℝ, fderivWithin ℝ H (orthant (Edge G)) i v = ∑ e : Edge G, g i e * v e := by
  constructor
  · intro hgrad v; rw [fderivWithin_orthant_apply, hgrad]
  · intro hfderiv; ext e
    rw [gradWithin_apply, partialDerivWithin_def, hfderiv (basisVec e)]
    rw [Finset.sum_eq_single e (fun e' _ he' ↦ by rw [basisVec_apply_of_ne he', mul_zero])
      (fun h ↦ absurd (Finset.mem_univ e) h), basisVec_apply_self, mul_one]

/-- Poincaré characterization of `C²` potentials for a `C¹` vector field `g` on `orthant (Edge G)`
in bilinear Jacobian form. -/
theorem exists_contDiffTwo_isPotentialFor_iff_symm [Fintype V]
    {g : (Edge G → ℝ) → (Edge G → ℝ)} (hg : ContDiffOn ℝ 1 g (orthant (Edge G))) :
    (∃ H : (Edge G → ℝ) → ℝ, ContDiffOn ℝ 2 H (orthant (Edge G)) ∧ IsPotentialFor H g) ↔
      (∀ i ∈ orthant (Edge G), ∀ v w : Edge G → ℝ,
        ∑ e : Edge G, fderivWithin ℝ (fun x ↦ g x e) (orthant (Edge G)) i v * w e =
          ∑ e : Edge G, fderivWithin ℝ (fun x ↦ g x e) (orthant (Edge G)) i w * v e) := by
  have hg' : ContDiffOn ℝ 1 g {x : Edge G → ℝ | ∀ a, 0 ≤ x a} := by
    rwa [← orthant_def (Edge G)]
  have hpoinc := poincare_lemma_orthant hg'
  simp_rw [← orthant_def (Edge G)] at hpoinc
  rw [← hpoinc]; constructor
  · rintro ⟨H, hH2, _, hgrad⟩
    exact ⟨H, hH2, fun i hi v ↦ (gradWithin_eq_iff_fderivWithin H g i).1 (hgrad i hi) v⟩
  · rintro ⟨H, hH2, hfderiv⟩
    exact ⟨H, hH2, hH2.of_le (by norm_num),
      fun i hi ↦ (gradWithin_eq_iff_fderivWithin H g i).2 (hfderiv i hi)⟩

private theorem pi_single_eq_basisVec {α : Type*} [DecidableEq α] (e : α) :
    Pi.single e (1 : ℝ) = basisVec e := by
  classical ext a; rw [basisVec_def]; simp [Pi.single_apply]

/-- Poincaré characterization of `C²` potentials in coordinate partial-derivative form
`∂_{e₁} g_{e₂} = ∂_{e₂} g_{e₁}`. -/
theorem exists_contDiffTwo_isPotentialFor_iff_symm_partial [Fintype V]
    {g : (Edge G → ℝ) → (Edge G → ℝ)} (hg : ContDiffOn ℝ 1 g (orthant (Edge G))) :
    (∃ H : (Edge G → ℝ) → ℝ, ContDiffOn ℝ 2 H (orthant (Edge G)) ∧ IsPotentialFor H g) ↔
      (∀ i ∈ orthant (Edge G), ∀ e₁ e₂ : Edge G,
        partialDerivWithin (fun x ↦ g x e₂) i e₁ =
          partialDerivWithin (fun x ↦ g x e₁) i e₂) := by
  rw [exists_contDiffTwo_isPotentialFor_iff_symm hg]
  refine forall₂_congr fun i _ ↦ ?_
  have hs := symm_fderivWithin_iff_partial g i
  simp only [← orthant_def (Edge G), pi_single_eq_basisVec, ← partialDerivWithin_def] at hs
  exact hs

/-- Under `C¹` regularity and Jacobian symmetry on `orthant (Edge G)`, the radial line-integral
potential `H(i) = ∫ t in 0..1, ∑ e, g (t • i) e * i e` is `C²` and satisfies
`IsPotentialFor H g`. -/
theorem isPotentialFor_radial_integral [Fintype V] {g : (Edge G → ℝ) → (Edge G → ℝ)}
    (hg : ContDiffOn ℝ 1 g (orthant (Edge G)))
    (hsymm : ∀ i ∈ orthant (Edge G), ∀ e₁ e₂ : Edge G,
      partialDerivWithin (fun x ↦ g x e₂) i e₁ = partialDerivWithin (fun x ↦ g x e₁) i e₂) :
    ContDiffOn ℝ 2 (fun i : Edge G → ℝ ↦ ∫ t in (0 : ℝ)..1, ∑ e : Edge G, g (t • i) e * i e)
        (orthant (Edge G)) ∧
      IsPotentialFor (fun i : Edge G → ℝ ↦ ∫ t in (0 : ℝ)..1, ∑ e : Edge G, g (t • i) e * i e)
        g := by
  have hfun : (fun i : Edge G → ℝ ↦ ∫ t in (0 : ℝ)..1, ∑ e : Edge G, g (t • i) e * i e) =
      poincarePotential g := by ext i; exact (poincarePotential_def g i).symm
  have hg' : ContDiffOn ℝ 1 g {x : Edge G → ℝ | ∀ a, 0 ≤ x a} := by
    rwa [← orthant_def (Edge G)]
  have hsymm_bilin : ∀ i ∈ {x : Edge G → ℝ | ∀ a, 0 ≤ x a}, ∀ v w : Edge G → ℝ,
      ∑ e : Edge G, fderivWithin ℝ (fun x ↦ g x e) {x : Edge G → ℝ | ∀ a, 0 ≤ x a} i v * w e =
        ∑ e : Edge G, fderivWithin ℝ (fun x ↦ g x e) {x : Edge G → ℝ | ∀ a, 0 ≤ x a} i w * v e := by
    intro i hi; rw [symm_fderivWithin_iff_partial]; intro e₁ e₂
    have h := hsymm i (by rwa [orthant_def]) e₁ e₂
    simpa only [pi_single_eq_basisVec, partialDerivWithin_def, orthant_def] using h
  rw [hfun]
  have h2 : ContDiffOn ℝ 2 (poincarePotential g) (orthant (Edge G)) := by
    rw [orthant_def]; exact contDiffOn_two_poincarePotential hg' hsymm_bilin
  refine ⟨h2, h2.of_le (by norm_num), fun i hi ↦ ?_⟩
  rw [gradWithin_eq_iff_fderivWithin]; intro v; rw [orthant_def] at hi ⊢
  exact fderivWithin_poincarePotential_apply hg' hsymm_bilin hi v

/-- Every `C¹` local cost function satisfies the coordinate symmetry condition
`∂_{e₁} g_{e₂} = ∂_{e₂} g_{e₁}` on `orthant (Edge G)` and thus admits a `C²` potential. -/
theorem exists_isPotentialFor_of_isLocalCost [Fintype V] {g : (Edge G → ℝ) → (Edge G → ℝ)}
    (hg : ContDiffOn ℝ 1 g (orthant (Edge G))) (hloc : ∀ e : Edge G, IsLocalCost g e) :
    ∃ H : (Edge G → ℝ) → ℝ, ContDiffOn ℝ 2 H (orthant (Edge G)) ∧ IsPotentialFor H g := by
  rw [exists_contDiffTwo_isPotentialFor_iff_symm_partial hg]
  have hzero : ∀ i ∈ orthant (Edge G), ∀ e₁ e₂ : Edge G, e₁ ≠ e₂ →
      partialDerivWithin (fun x ↦ g x e₂) i e₁ = 0 := by
    intro i hi e₁ e₂ hne
    have hdiff : DifferentiableWithinAt ℝ (fun x ↦ g x e₂) (orthant (Edge G)) i :=
      ((contDiffOn_pi.1 hg) e₂).differentiableOn one_ne_zero i hi
    have hdiff' : HasFDerivWithinAt (fun x ↦ g x e₂)
        (fderivWithin ℝ (fun x ↦ g x e₂) (orthant (Edge G)) i)
        (orthant (Edge G)) (i + (0 : ℝ) • basisVec e₁) := by
      simpa using hdiff.hasFDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ ↦ i + t • basisVec e₁) (Ici (0 : ℝ)) (orthant (Edge G)) :=
      fun t ht a ↦ add_nonneg ((mem_orthant_iff.1 hi) a) (mul_nonneg ht (basisVec_nonneg e₁ a))
    have hline :
        HasDerivWithinAt (fun t : ℝ ↦ i + t • basisVec e₁) (basisVec e₁) (Ici (0 : ℝ)) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ici (0 : ℝ))).smul_const (basisVec e₁)).const_add i
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ g (i + t • basisVec e₁) e₂)
        (partialDerivWithin (fun x ↦ g x e₂) i e₁) (Ici (0 : ℝ)) 0 := by
      rw [partialDerivWithin_def]
      convert hdiff'.comp_hasDerivWithinAt 0 hline hmaps using 1
      simp [Function.comp_def]
    have hconst :
        EqOn (fun t : ℝ ↦ g (i + t • basisVec e₁) e₂) (fun _ ↦ g i e₂) (Ici (0 : ℝ)) :=
      fun t ht ↦ hloc e₂ (i + t • basisVec e₁) (hmaps ht) i hi
        (by simp [basisVec_apply_of_ne hne.symm])
    have hcomp0 : HasDerivWithinAt (fun t : ℝ ↦ g (i + t • basisVec e₁) e₂) 0 (Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (g i e₂)).congr hconst (hconst Set.self_mem_Ici)
    exact (hcomp.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hcomp0.derivWithin (uniqueDiffWithinAt_Ici 0))
  intro i hi e₁ e₂
  by_cases heq : e₁ = e₂
  · subst heq; rfl
  · rw [hzero i hi e₁ e₂ heq, hzero i hi e₂ e₁ (Ne.symm heq)]

/-- A path profile `q` is a *Wardrop equilibrium* (`def:1`) for congestion cost `g` if
`q ∈ ProbDistSet (Walk G)`, `HasFiniteFlow q`, and every path in `{q > 0}` is a geodesic for
`g (edgeFlow q)`. -/
def IsWardropEquilibrium (g : (Edge G → ℝ) → (Edge G → ℝ)) (q : Walk G → ℝ) : Prop :=
  q ∈ ProbDistSet (Walk G) ∧ HasFiniteFlow q ∧
    ∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal (g (edgeFlow q))) w

theorem isWardropEquilibrium_def (g : (Edge G → ℝ) → (Edge G → ℝ)) (q : Walk G → ℝ) :
    IsWardropEquilibrium g q ↔ q ∈ ProbDistSet (Walk G) ∧ HasFiniteFlow q ∧
      ∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal (g (edgeFlow q))) w := Iff.rfl

@[simp, grind =] theorem isWardropEquilibrium_iff (g : (Edge G → ℝ) → (Edge G → ℝ))
    (q : Walk G → ℝ) :
    IsWardropEquilibrium g q ↔ q ∈ ProbDistSet (Walk G) ∧ HasFiniteFlow q ∧
      ∀ w : Walk G, 0 < q w → IsGeodesic (toENNReal (g (edgeFlow q))) w := Iff.rfl

/-- Set `WE(G, Γ, g)` of efficient Wardrop equilibria in `Γ`. -/
def WardropEquilibria [Fintype V] (G : Digraph V) (Γ : Set (V × V → ℝ))
    (g : (Edge G → ℝ) → (Edge G → ℝ)) : Set (Walk G → ℝ) :=
  {q ∈ FeasibleProfiles G Γ |
    IsWardropEquilibrium g q ∧ IsEfficientProfile (toENNReal (g (edgeFlow q))) Γ q}

theorem wardropEquilibria_def [Fintype V] (G : Digraph V) (Γ : Set (V × V → ℝ))
    (g : (Edge G → ℝ) → (Edge G → ℝ)) :
    WardropEquilibria G Γ g =
      {q ∈ FeasibleProfiles G Γ |
        IsWardropEquilibrium g q ∧ IsEfficientProfile (toENNReal (g (edgeFlow q))) Γ q} := rfl

@[simp, grind =] theorem mem_wardropEquilibria_iff [Fintype V] (G : Digraph V)
    (Γ : Set (V × V → ℝ)) (g : (Edge G → ℝ) → (Edge G → ℝ)) (q : Walk G → ℝ) :
    q ∈ WardropEquilibria G Γ g ↔
      q ∈ FeasibleProfiles G Γ ∧
        IsWardropEquilibrium g q ∧ IsEfficientProfile (toENNReal (g (edgeFlow q))) Γ q := Iff.rfl

/-- Characterization of Wardrop equilibria (`cor:1`, part 1) via equality of expected walk length
and expected geodesic distance in `ℝ`. -/
theorem isWardropEquilibrium_iff_expected [Fintype V]
    {g : (Edge G → ℝ) → (Edge G → ℝ)} (hg : ∀ i ∈ orthant (Edge G), ∀ e, 0 ≤ g i e)
    {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G)) (hfin : HasFiniteFlow q) :
    IsWardropEquilibrium g q ↔
      ∑' w : Walk G, walkLength (g (edgeFlow q)) w * q w =
        ∑ p : V × V,
          (edistWeight (toENNReal (g (edgeFlow q))) p.1 p.2).toReal * transportPlan q p := by
  have hg_nonneg : ∀ e : Edge G, 0 ≤ g (edgeFlow q) e :=
    hg (edgeFlow q) (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq) e)
  have hsumm : Summable fun w : Walk G ↦ walkLength (g (edgeFlow q)) w * q w :=
    (sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow q)) hfin).1
  rw [isWardropEquilibrium_iff, and_iff_right hq, and_iff_right hfin]
  exact isGeodesic_support_iff_expected_walkLength (g (edgeFlow q)) hg_nonneg hq hsumm

/-- Characterization of efficient Wardrop equilibria (`cor:1`, part 2) via equality of expected
walk length and `sInf` of expected geodesic distance over `Γ`. -/
theorem mem_wardropEquilibria_iff_expected [Fintype V] {Γ : Set (V × V → ℝ)}
    {g : (Edge G → ℝ) → (Edge G → ℝ)} (hg : ∀ i ∈ orthant (Edge G), ∀ e, 0 ≤ g i e)
    {q : Walk G → ℝ} (hq : q ∈ FeasibleProfiles G Γ) (hfin : HasFiniteFlow q) :
    q ∈ WardropEquilibria G Γ g ↔
      ENNReal.ofReal (∑' w : Walk G, walkLength (g (edgeFlow q)) w * q w) =
        sInf ((fun γ ↦
          ∑ p : V × V, edistWeight (toENNReal (g (edgeFlow q))) p.1 p.2 * ENNReal.ofReal (γ p)) ''
            Γ) := by
  have hg_nonneg : ∀ e : Edge G, 0 ≤ g (edgeFlow q) e :=
    hg (edgeFlow q) (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1) e)
  have hsumm : Summable fun w : Walk G ↦ walkLength (g (edgeFlow q)) w * q w :=
    (sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow q)) hfin).1
  rw [mem_wardropEquilibria_iff, and_iff_right hq, isWardropEquilibrium_iff,
    and_iff_right hq.1, and_iff_right hfin,
    ← expected_walkLengthENN_eq_ofReal_tsum hg_nonneg hq.1 hsumm]
  exact isGeodesic_and_isEfficientProfile_iff (toENNReal_ne_top _) Γ hq

end CongestionAndWardrop

/-! ### 4. Main Theorems of Section 2.3 (`thm:equiv_wardrop`, `cor:exis_wardrop`) -/

section MainTheorems
variable {V : Type*} {G : Digraph V}

/-- First part of `thm:equiv_wardrop`: any minimizer of the Beckmann potential `H (edgeFlow q)`
over `{q ∈ FeasibleProfiles G Γ | HasFiniteFlow q}` is an efficient Wardrop equilibrium. -/
theorem argmin_beckmann_subset_wardrop [Fintype V] {Γ : Set (V × V → ℝ)}
    (hΓconv : Convex ℝ Γ) (hΓsub : Γ ⊆ ProbDistSet (V × V))
    {H : (Edge G → ℝ) → ℝ} {g : (Edge G → ℝ) → (Edge G → ℝ)}
    (hH : IsPotentialFor H g) (hg : ∀ i ∈ orthant (Edge G), ∀ e, 0 ≤ g i e)
    {qStar : Walk G → ℝ} (hqStar : qStar ∈ FeasibleProfiles G Γ) (hfinStar : HasFiniteFlow qStar)
    (hmin : IsMinOn (fun q ↦ H (edgeFlow q))
      {q ∈ FeasibleProfiles G Γ | HasFiniteFlow q} qStar) :
    qStar ∈ WardropEquilibria G Γ g := by
  have hiStar_orth : edgeFlow qStar ∈ orthant (Edge G) :=
    fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hqStar.1) e
  have hgStar_nonneg : ∀ e : Edge G, 0 ≤ g (edgeFlow qStar) e := hg (edgeFlow qStar) hiStar_orth
  rw [mem_wardropEquilibria_iff_expected hg hqStar hfinStar]
  refine le_antisymm ?_ ?_
  · refine le_sInf fun _ ⟨γ, hγ, hγeq⟩ ↦ ?_; rw [← hγeq]
    by_cases hγ_rng : γ ∈ transportPlan '' ProbDistSet (Walk G)
    · obtain ⟨q, hq_mem, hgeo, hfin⟩ :=
        exists_geodesic_profile_of_mem_range (toENNReal (g (edgeFlow qStar))) hγ_rng
      have hq_feas : q ∈ FeasibleProfiles G Γ := ⟨hq_mem.1, hq_mem.2 ▸ hγ⟩
      let C : Set (Edge G → ℝ) := edgeFlow '' {q' ∈ FeasibleProfiles G Γ | HasFiniteFlow q'}
      have hC_conv : Convex ℝ C := by
        rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ a b ha hb hab
        refine ⟨a • q₁ + b • q₂, ⟨convex_feasibleProfiles hΓconv hq₁.1 hq₂.1 ha hb hab,
          hasFiniteFlow_add (hasFiniteFlow_smul a hq₁.2) (hasFiniteFlow_smul b hq₂.2)⟩, ?_⟩
        rw [edgeFlow_add (hasFiniteFlow_smul a hq₁.2) (hasFiniteFlow_smul b hq₂.2),
          edgeFlow_smul, edgeFlow_smul]
      have hC_sub : C ⊆ {x : Edge G → ℝ | ∀ a, 0 ≤ x a} := by
        rintro _ ⟨q', hq', rfl⟩ e
        exact edgeFlow_nonneg (ProbDistSet.nonneg hq'.1.1) e
      have hd : DifferentiableWithinAt ℝ H {x : Edge G → ℝ | ∀ a, 0 ≤ x a} (edgeFlow qStar) := by
        rw [← orthant_def (Edge G)]
        exact hH.1.differentiableOn one_ne_zero (edgeFlow qStar) hiStar_orth
      have hminC : IsMinOn H C (edgeFlow qStar) := by
        rintro _ ⟨q', hq', rfl⟩
        exact hmin hq'
      have hx₀C : edgeFlow qStar ∈ C := ⟨qStar, ⟨hqStar, hfinStar⟩, rfl⟩
      have hyC : edgeFlow q ∈ C := ⟨q, ⟨hq_feas, hfin⟩, rfl⟩
      have hvar := fderivWithin_nonneg_of_isMinOn hx₀C hC_conv hC_sub hd hminC hyC
      rw [← orthant_def (Edge G), fderivWithin_orthant_apply, hH.2 (edgeFlow qStar) hiStar_orth]
        at hvar
      have hpairStar := sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow qStar)) hfinStar
      have hpairQ := sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow qStar)) hfin
      have hsub_sum : ∑ e : Edge G, g (edgeFlow qStar) e * (edgeFlow q - edgeFlow qStar) e =
          ∑ e : Edge G, g (edgeFlow qStar) e * edgeFlow q e -
            ∑ e : Edge G, g (edgeFlow qStar) e * edgeFlow qStar e := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by simp only [Pi.sub_apply]; ring
      rw [hsub_sum, sub_nonneg, hpairStar.2, hpairQ.2] at hvar
      have henn_le := ENNReal.ofReal_le_ofReal hvar
      rw [← expected_walkLengthENN_eq_ofReal_tsum hgStar_nonneg hq_mem.1 hpairQ.1,
        (isGeodesic_support_iff_expected_walkLengthENN (toENNReal_ne_top _) hq_mem.1).1 hgeo,
        hq_mem.2] at henn_le
      exact henn_le
    · have htop :
          ∑ p : V × V, edistWeight (toENNReal (g (edgeFlow qStar))) p.1 p.2 * ENNReal.ofReal (γ p) =
            ⊤ := by
        by_contra hne_top
        exact hγ_rng (exists_walk_profile_of_supp_pos (hΓsub hγ) fun x y hxy ↦
          (edistWeight_ne_top_iff_nonempty_walk (toENNReal_ne_top _) x y).1
            (((expected_edistWeight_lt_top_iff (hΓsub hγ) (toENNReal (g (edgeFlow qStar)))).2
              (lt_top_iff_ne_top.2 hne_top) x y hxy).ne))
      dsimp only; rw [htop]; exact le_top
  · have hle := sInf_le
      (s := (fun γ ↦ ∑ p : V × V,
        edistWeight (toENNReal (g (edgeFlow qStar))) p.1 p.2 * ENNReal.ofReal (γ p)) '' Γ)
      ⟨transportPlan qStar, hqStar.2, rfl⟩
    have hpairStar := sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow qStar)) hfinStar
    exact hle.trans ((expected_edistWeight_le_expected_walkLengthENN
      (toENNReal (g (edgeFlow qStar))) hqStar.1).trans_eq
      (expected_walkLengthENN_eq_ofReal_tsum hgStar_nonneg hqStar.1 hpairStar.1))

/-- Second part of `thm:equiv_wardrop`: when `H` is convex on `orthant (Edge G)`, the minimizers
of `H (edgeFlow q)` over `{q ∈ FeasibleProfiles G Γ | HasFiniteFlow q}` coincide with
`WardropEquilibria G Γ g`. -/
theorem argmin_beckmann_eq_wardrop_of_convex [Fintype V] {Γ : Set (V × V → ℝ)}
    (hΓconv : Convex ℝ Γ) (hΓsub : Γ ⊆ ProbDistSet (V × V))
    {H : (Edge G → ℝ) → ℝ} {g : (Edge G → ℝ) → (Edge G → ℝ)}
    (hH : IsPotentialFor H g) (hg : ∀ i ∈ orthant (Edge G), ∀ e, 0 ≤ g i e)
    (hHconv : ConvexOn ℝ (orthant (Edge G)) H) :
    {q ∈ FeasibleProfiles G Γ | HasFiniteFlow q ∧
      IsMinOn (fun q' ↦ H (edgeFlow q')) {q' ∈ FeasibleProfiles G Γ | HasFiniteFlow q'} q} =
      WardropEquilibria G Γ g := by
  ext qStar
  constructor
  · rintro ⟨hqStar, hfinStar, hmin⟩
    exact argmin_beckmann_subset_wardrop hΓconv hΓsub hH hg hqStar hfinStar hmin
  · intro hwe
    have hwe' := hwe
    rw [mem_wardropEquilibria_iff, isWardropEquilibrium_iff] at hwe
    rcases hwe with ⟨hqStar, ⟨_, hfinStar, _⟩, _⟩
    refine ⟨hqStar, hfinStar, fun q hq ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hiStar_orth : edgeFlow qStar ∈ orthant (Edge G) :=
      fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hqStar.1) e
    have hi_orth : edgeFlow q ∈ orthant (Edge G) :=
      fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1.1) e
    have hgStar_nonneg : ∀ e : Edge G, 0 ≤ g (edgeFlow qStar) e := hg (edgeFlow qStar) hiStar_orth
    have hpairStar := sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow qStar)) hfinStar
    have hpairQ := sum_mul_edgeFlow_eq_tsum_walkLength (g (edgeFlow qStar)) hq.2
    have hle_enn :
        ENNReal.ofReal (∑' w : Walk G, walkLength (g (edgeFlow qStar)) w * qStar w) ≤
          ENNReal.ofReal (∑' w : Walk G, walkLength (g (edgeFlow qStar)) w * q w) := by
      rw [(mem_wardropEquilibria_iff_expected hg hqStar hfinStar).1 hwe']
      have hle := sInf_le
        (s := (fun γ ↦ ∑ p : V × V,
          edistWeight (toENNReal (g (edgeFlow qStar))) p.1 p.2 * ENNReal.ofReal (γ p)) '' Γ)
        ⟨transportPlan q, hq.1.2, rfl⟩
      exact hle.trans ((expected_edistWeight_le_expected_walkLengthENN
        (toENNReal (g (edgeFlow qStar))) hq.1.1).trans_eq
        (expected_walkLengthENN_eq_ofReal_tsum hgStar_nonneg hq.1.1 hpairQ.1))
    rw [ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun w ↦
      mul_nonneg (walkLength_nonneg hgStar_nonneg w) (ProbDistSet.nonneg hq.1.1 w)),
      ← hpairStar.2, ← hpairQ.2] at hle_enn
    have htang := sub_ge_fderivWithin_of_convexOn_orthant
      (by rwa [← orthant_def (Edge G)])
      (by rwa [← orthant_def (Edge G)] : edgeFlow qStar ∈ {x : Edge G → ℝ | ∀ a, 0 ≤ x a})
      ((by rw [← orthant_def (Edge G)]; exact hH.1.differentiableOn one_ne_zero _ hiStar_orth))
      (j := edgeFlow q) (by rw [← orthant_def (Edge G)]; exact hi_orth)
    rw [← orthant_def (Edge G), fderivWithin_orthant_apply, hH.2 (edgeFlow qStar) hiStar_orth]
      at htang
    have hsub_nonneg :
        0 ≤ ∑ e : Edge G, g (edgeFlow qStar) e * (edgeFlow q - edgeFlow qStar) e := by
      have heq : ∑ e : Edge G, g (edgeFlow qStar) e * (edgeFlow q - edgeFlow qStar) e =
          ∑ e : Edge G, g (edgeFlow qStar) e * edgeFlow q e -
            ∑ e : Edge G, g (edgeFlow qStar) e * edgeFlow qStar e := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by simp only [Pi.sub_apply]; ring
      rw [heq]; linarith
    linarith

private noncomputable def eraseLoopsFiberEquiv (G : Digraph V) :
    (Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw}) ≃ Walk G where
  toFun s := s.2.1
  invFun w := ⟨w.eraseLoops, ⟨w, rfl⟩⟩
  left_inv s := by rcases s with ⟨sw, ⟨w, hw⟩⟩; subst hw; rfl
  right_inv _ := rfl

private noncomputable def eraseLoopsPairFiberEquiv (G : Digraph V) (p : V × V) :
    (Σ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2},
        {w : Walk G // w.eraseLoops = sw.1}) ≃
      {w : Walk G // w.src = p.1 ∧ w.dst = p.2} where
  toFun s := ⟨s.2.1,
    by rw [← Walk.eraseLoops_src s.2.1, s.2.2]; exact s.1.2.1,
    by rw [← Walk.eraseLoops_dst s.2.1, s.2.2]; exact s.1.2.2⟩
  invFun w := ⟨⟨w.1.eraseLoops, by simpa using w.2.1, by simpa using w.2.2⟩, ⟨w.1, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨⟨sw, hs, hd⟩, ⟨w, hw⟩⟩
    have hsw : sw = w.eraseLoops := hw.symm
    subst hsw; rfl
  right_inv _ := rfl

/-- Existence of efficient Wardrop equilibria (`cor:exis_wardrop`): if `Γ ⊆ ProbDistSet (V × V)`
is closed and convex, `(FeasibleProfiles G Γ).Nonempty`, and `H` is a `C¹` potential for a
nonnegative cost `g` on `orthant (Edge G)`, then `(WardropEquilibria G Γ g).Nonempty`. -/
theorem exists_efficient_wardrop_equilibrium [Fintype V] {Γ : Set (V × V → ℝ)}
    (hΓclosed : IsClosed Γ) (hΓconv : Convex ℝ Γ) (hΓsub : Γ ⊆ ProbDistSet (V × V))
    (hne : (FeasibleProfiles G Γ).Nonempty)
    {H : (Edge G → ℝ) → ℝ} {g : (Edge G → ℝ) → (Edge G → ℝ)}
    (hH : IsPotentialFor H g) (hg : ∀ i ∈ orthant (Edge G), ∀ e, 0 ≤ g i e) :
    (WardropEquilibria G Γ g).Nonempty := by
  classical
  let ext0 : (SimpleWalk G → ℝ) → (Walk G → ℝ) := fun r w ↦
    if hw : w.IsSimple then r ⟨w, hw⟩ else 0
  have hext0_nonneg : ∀ {r : SimpleWalk G → ℝ}, (∀ sw, 0 ≤ r sw) → ∀ w, 0 ≤ ext0 r w := by
    intro r hr w; dsimp only [ext0]; split_ifs; exacts [hr _, le_rfl]
  have hext0_hasSum : ∀ {r : SimpleWalk G → ℝ}, HasSum r 1 → HasSum (ext0 r) 1 := by
    intro r hr
    have hr' : HasSum (ext0 r ∘ Subtype.val) 1 := hr.congr_fun fun sw ↦ by
      dsimp only [Function.comp_apply, ext0]
      split_ifs with h
      · rfl
      · exact absurd sw.2 h
    refine (Subtype.coe_injective.hasSum_iff (f := ext0 r) fun w hw ↦ ?_).1 hr'
    have hn : ¬ w.IsSimple := fun h ↦ hw ⟨⟨w, h⟩, rfl⟩
    simp [ext0, hn]
  have hext0_tp : ∀ (r : SimpleWalk G → ℝ) (p : V × V),
      transportPlan (ext0 r) p =
        ∑ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2}, r sw.1 := by
    intro r p; rw [transportPlan_def]
    let ι : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2} →
        {w : Walk G // w.src = p.1 ∧ w.dst = p.2} := fun sw ↦ ⟨sw.1.1, sw.2⟩
    have hι : Function.Injective ι := fun a b hab ↦ Subtype.ext (Subtype.ext
      (congrArg (fun s : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ s.1) hab))
    have hsupp : Function.support (fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ ext0 r w.1) ⊆
        Set.range ι := by
      intro w hw; by_contra hnot
      have hn : ¬ w.1.IsSimple := fun h ↦ hnot ⟨⟨⟨w.1, h⟩, w.2⟩, Subtype.ext rfl⟩
      exact (Function.mem_support.1 hw) (by simp [ext0, hn])
    rw [← hι.tsum_eq hsupp, tsum_fintype]
    exact Finset.sum_congr rfl fun sw _ ↦ by simp [ι, ext0, sw.1.2]
  have hext0_edgeFlow : ∀ (r : SimpleWalk G → ℝ) (e : Edge G),
      edgeFlow (ext0 r) e = ∑ sw : SimpleWalk G, (sw.1.edgeCount e : ℝ) * r sw := by
    intro r e; rw [edgeFlow_def]
    have hsupp : Function.support (fun w : Walk G ↦ (w.edgeCount e : ℝ) * ext0 r w) ⊆
        Set.range (Subtype.val : SimpleWalk G → Walk G) := by
      intro w hw; by_contra hnot
      have hn : ¬ w.IsSimple := fun h ↦ hnot ⟨⟨w, h⟩, rfl⟩
      exact (Function.mem_support.1 hw) (by simp [ext0, hn])
    rw [← Subtype.coe_injective.tsum_eq hsupp, tsum_fintype]
    exact Finset.sum_congr rfl fun sw _ ↦ by simp [ext0, sw.2]
  let K : Set (SimpleWalk G → ℝ) := {r ∈ ProbDistSet (SimpleWalk G) | transportPlan (ext0 r) ∈ Γ}
  have hK_ne : K.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨q', hq', hsupp', _⟩ :=
      exists_simple_profile_of_mem_range (γ := transportPlan q₀) ⟨q₀, hq₀.1, rfl⟩
    let r₀ : SimpleWalk G → ℝ := fun sw ↦ q' sw.1
    have hext_eq : ext0 r₀ = q' := by
      ext w; dsimp only [ext0, r₀]; split_ifs with hw
      · rfl
      · exact (le_antisymm (not_lt.1 fun hlt ↦ hw (hsupp' w hlt))
          (ProbDistSet.nonneg hq'.1 w)).symm
    have hr₀_mem : r₀ ∈ ProbDistSet (SimpleWalk G) := by
      refine ⟨fun sw ↦ ProbDistSet.nonneg hq'.1 sw.1, ?_⟩
      refine (Subtype.coe_injective.hasSum_iff (f := q') fun w hw ↦ ?_).2
        (ProbDistSet.hasSum hq'.1)
      have hn : ¬ w.IsSimple := fun h ↦ hw ⟨⟨w, h⟩, rfl⟩
      exact le_antisymm (not_lt.1 fun hlt ↦ hn (hsupp' w hlt)) (ProbDistSet.nonneg hq'.1 w)
    exact ⟨r₀, hr₀_mem,
      by rw [hext_eq, show transportPlan q' = transportPlan q₀ from hq'.2]; exact hq₀.2⟩
  have htp_cont : Continuous (fun r : SimpleWalk G → ℝ ↦ transportPlan (ext0 r)) := by
    refine continuous_pi fun p ↦ ?_; simp_rw [hext0_tp _ p]; fun_prop
  have hflow_cont : Continuous (fun r : SimpleWalk G → ℝ ↦ edgeFlow (ext0 r)) := by
    refine continuous_pi fun e ↦ ?_; simp_rw [hext0_edgeFlow _ e]; fun_prop
  have hK_compact : IsCompact K := isCompact_probDistSet.of_isClosed_subset
    (isCompact_probDistSet.isClosed.inter (hΓclosed.preimage htp_cont)) (fun _ hr ↦ hr.1)
  have hH_cont : ContinuousOn (fun r : SimpleWalk G → ℝ ↦ H (edgeFlow (ext0 r))) K :=
    hH.1.continuousOn.comp hflow_cont.continuousOn
      fun r hr e ↦ edgeFlow_nonneg (hext0_nonneg (ProbDistSet.nonneg hr.1)) e
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ := hK_compact.exists_isMinOn hK_ne hH_cont
  let qStar : Walk G → ℝ := ext0 rStar
  have hqStar_feas : qStar ∈ FeasibleProfiles G Γ :=
    ⟨⟨hext0_nonneg (ProbDistSet.nonneg hrStar_mem.1),
      hext0_hasSum (ProbDistSet.hasSum hrStar_mem.1)⟩, hrStar_mem.2⟩
  have hqStar_fin : HasFiniteFlow qStar := hasFiniteFlow_of_simple_support fun w hw ↦ by
    by_contra hn; apply hw; simp [qStar, ext0, hn]
  have hH_mono : ∀ ⦃i j : Edge G → ℝ⦄, i ∈ orthant (Edge G) → j ∈ orthant (Edge G) →
      (∀ e, i e ≤ j e) → H i ≤ H j := by
    intro i j hi hj hij
    refine monotoneOn_of_fderivWithin_nonneg
      (by rw [← orthant_def (Edge G)]; exact hH.1.differentiableOn one_ne_zero)
      (fun x hx v hv ↦ ?_) (by rwa [← orthant_def (Edge G)])
      (by rwa [← orthant_def (Edge G)]) hij
    rw [← orthant_def (Edge G)] at hx hv ⊢
    rw [fderivWithin_orthant_apply, hH.2 x hx]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hg x hx e) (hv e)
  have hqStar_min : IsMinOn (fun q ↦ H (edgeFlow q))
      {q ∈ FeasibleProfiles G Γ | HasFiniteFlow q} qStar := by
    rintro q ⟨hq, hfin⟩
    let rPush : SimpleWalk G → ℝ := fun sw ↦ ∑' w : {w : Walk G // w.eraseLoops = sw}, q w.1
    have hrPush_nonneg : ∀ sw : SimpleWalk G, 0 ≤ rPush sw :=
      fun sw ↦ tsum_nonneg fun w ↦ ProbDistSet.nonneg hq.1 w.1
    have hrPush_hasSum : HasSum rPush 1 := by
      have hs : Summable fun s : Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw} ↦
          q s.2.1 := (ProbDistSet.summable hq.1).comp_injective (eraseLoopsFiberEquiv G).injective
      have hhas := (eraseLoopsFiberEquiv G).hasSum_iff.2 (ProbDistSet.hasSum hq.1)
      exact hhas.sigma fun sw ↦ (hs.comp_injective sigma_mk_injective).hasSum
    have hrPush_tp : transportPlan (ext0 rPush) = transportPlan q := by
      ext p; rw [hext0_tp, transportPlan_def]
      have heq := (eraseLoopsPairFiberEquiv G p).tsum_eq
        (fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ q w.1)
      simp only [eraseLoopsPairFiberEquiv, Equiv.coe_fn_mk] at heq
      have hs : Summable fun s :
          Σ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2},
            {w : Walk G // w.eraseLoops = sw.1} ↦ q s.2.1 :=
        ((ProbDistSet.summable hq.1).comp_injective Subtype.coe_injective).comp_injective
          (eraseLoopsPairFiberEquiv G p).injective
      rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective), tsum_fintype]
    have hrPush_le_flow : ∀ e : Edge G, edgeFlow (ext0 rPush) e ≤ edgeFlow q e := by
      intro e; rw [hext0_edgeFlow, edgeFlow_def]
      have heq := (eraseLoopsFiberEquiv G).tsum_eq
        (fun w : Walk G ↦ (w.edgeCount e : ℝ) * q w)
      simp only [eraseLoopsFiberEquiv, Equiv.coe_fn_mk] at heq
      have hs : Summable fun s : Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw} ↦
          (s.2.1.edgeCount e : ℝ) * q s.2.1 :=
        (hfin e).comp_injective (eraseLoopsFiberEquiv G).injective
      rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective), tsum_fintype]
      refine Finset.sum_le_sum fun sw _ ↦ ?_
      have hsw_summ : Summable fun w : {w : Walk G // w.eraseLoops = sw} ↦ q w.1 :=
        (ProbDistSet.summable hq.1).comp_injective Subtype.coe_injective
      rw [← tsum_mul_left]
      refine (hsw_summ.mul_left _).tsum_le_tsum (fun w ↦ ?_) (hs.comp_injective sigma_mk_injective)
      have hw : (w.1.eraseLoops : Walk G) = sw.1 := congrArg Subtype.val w.2
      have hle_cnt : (sw.1.edgeCount e : ℝ) ≤ (w.1.edgeCount e : ℝ) := by
        exact_mod_cast (by rw [← hw]; exact Walk.eraseLoops_edgeCount_le w.1 e)
      exact mul_le_mul_of_nonneg_right hle_cnt (ProbDistSet.nonneg hq.1 w.1)
    exact (hrStar_min ⟨⟨hrPush_nonneg, hrPush_hasSum⟩, hrPush_tp ▸ hq.2⟩).trans
      (hH_mono (fun e ↦ edgeFlow_nonneg (hext0_nonneg hrPush_nonneg) e)
        (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1) e) hrPush_le_flow)
  exact ⟨qStar, argmin_beckmann_subset_wardrop hΓconv hΓsub hH hg hqStar_feas hqStar_fin hqStar_min⟩

end MainTheorems

end Papers.arxiv_2503_21039
