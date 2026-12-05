module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran, "Generalized
   Zykov's Theorem", arXiv:2512.02958 (v3), https://arxiv.org/abs/2512.02958v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02958.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.ErdosCliqueCount
public import PaperLib.Combinatorics.TrianglePacking.Multipartite
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer Method and Localized Turán/Zykov Inequalities

This module develops the continuous simplex optimization argument and transfer method for
`arXiv:2512.02958v3`, together with the vertex-, clique-, and edge-localized Turán and Zykov
inequalities, all proved under standard Lean axioms.

## Main declarations

- **Continuity and minimal-support minimizers**:
  `continuous_weightedFuncA`, `continuous_weightedFuncB`, `continuous_weightedPhi`,
  `exists_minimalSupport_isMinOn_weightedPhi`, `exists_isMinOn_weightedPhi`,
  `continuous_phi`, `exists_isMinOn_phi`, `exists_minimalSupport_isMinOn_phi`.
- **Transfer identities, main transfer lemma, and support collapse**:
  `weightedFuncA_transfer_sub`, `weightedFuncB_transfer_sub`, `weightedPhi_transfer_sub`,
  `funcA_transfer_sub`, `funcB_transfer_sub`, `phi_transfer_sub`,
  `weightedDelta_eq_zero_of_isMinOn`, `delta_eq_zero_of_isMinOn`,
  `isMinOn_weightedPhi_transfer_left`, `isMinOn_weightedPhi_transfer_right`,
  `isMinOn_transfer_left`, `isMinOn_transfer_right`, `collapseIndepSet`,
  `isMinOn_weightedPhi_collapseIndepSet`, `isMinOn_collapseIndepSet`,
  `isClique_support_of_minimalSupport_isMinOn_weightedPhi`,
  `isClique_support_of_minimalSupport_isMinOn`.
- **Localized inequalities**:
  `phi_nonneg_of_isClique_support`, `phi_nonneg_of_minimalSupport`, `phi_nonneg`,
  `ourtheorem_le`, `zykovthm_le_from_ourtheorem`, `card_edgeFinset_le_floor_vertexCliqueNum`,
  `kirschWeight_cliqueContainingNum_pos`, `kirsch_cliqueContainingNum_le`,
  `bradac_edgeCliqueNum_le`.

## Source correspondence

- `main.tex:110-115` (`thm:GTuran`): `bradac_edgeCliqueNum_le`.
- `main.tex:122-127` (`th:main`): `card_edgeFinset_le_floor_vertexCliqueNum`.
- `main.tex:128,139` (Kirsch–Nir localization): `kirschWeight_cliqueContainingNum_pos`,
  `kirsch_cliqueContainingNum_le`.
- `main.tex:143-149` (`ourtheorem` inequality and Note 2.2): `ourtheorem_le`,
  `zykovthm_le_from_ourtheorem`.
- `main.tex:180-236` (`mainlemma`, `cor1`, `cor2`, `cor3`, `eq1`, `eq2`, `eq3`):
  `delta_eq_zero_of_isMinOn`, `isMinOn_transfer_left`, `isMinOn_transfer_right`,
  `collapseIndepSet`, `isMinOn_collapseIndepSet`, `isClique_support_of_minimalSupport_isMinOn`.
- `main.tex:238-273` (Proof of inequality): `phi_nonneg_of_minimalSupport`, `phi_nonneg`,
  `ourtheorem_le`.
-/

public section

namespace Papers.arxiv_2512_02958

open Finset

/-! ### 1. Continuity and Minimizers on the Standard Simplex -/

section ContinuityAndMinimizers

variable {V : Type*}

/-- Continuity of `weightedFuncA a` on `Convexity.StdSimplex ℝ V`. -/
theorem continuous_weightedFuncA [Fintype V] (a : V → ℝ) : Continuous (weightedFuncA a) := by
  rw [show weightedFuncA a = fun x ↦ ∑ v : V, x.weights v * a v from
    funext (weightedFuncA_def a)]
  exact continuous_finsetSum _ fun v _ ↦
    (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) v).mul continuous_const

/-- Continuity of `weightedFuncB G t b` on `Convexity.StdSimplex ℝ V`. -/
theorem continuous_weightedFuncB [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (b : Finset V → ℝ) : Continuous (weightedFuncB G t b) := by
  rw [show weightedFuncB G t b =
      fun x ↦ ∑ K ∈ G.cliqueFinset t, b K * ∏ v ∈ K, x.weights v from
    funext (weightedFuncB_def G t b)]
  exact continuous_finsetSum _ fun K _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun v _ ↦ Convexity.StdSimplex.continuous_weights_apply (R := ℝ) v)

/-- Continuity of `weightedPhi G t a b` on `Convexity.StdSimplex ℝ V`. -/
theorem continuous_weightedPhi [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) :
    Continuous (weightedPhi G t a b) := by
  rw [show weightedPhi G t a b = fun x ↦ weightedFuncA a x - weightedFuncB G t b x from
    funext (weightedPhi_def G t a b)]
  exact (continuous_weightedFuncA a).sub (continuous_weightedFuncB G t b)

/-- Minimum-cardinality (and inclusion-minimal) support global minimizer for `weightedPhi`. -/
theorem exists_minimalSupport_isMinOn_weightedPhi [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) :
    ∃ x : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ x ∧
      (∀ y, IsMinOn (weightedPhi G t a b) Set.univ y →
        x.weights.support.card ≤ y.weights.support.card) ∧
      (∀ y, IsMinOn (weightedPhi G t a b) Set.univ y →
        y.weights.support ⊆ x.weights.support → y.weights.support = x.weights.support) := by
  classical
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_weightedPhi G t a b).continuousOn
  have hP : ∃ k : ℕ, ∃ x : Convexity.StdSimplex ℝ V,
      IsMinOn (weightedPhi G t a b) Set.univ x ∧ x.weights.support.card = k := ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hxcard⟩ := Nat.find_spec hP
  have hcard : ∀ y, IsMinOn (weightedPhi G t a b) Set.univ y →
      x.weights.support.card ≤ y.weights.support.card := fun y hy ↦
    hxcard ▸ Nat.find_min' hP ⟨y, hy, rfl⟩
  exact ⟨x, hx, hcard, fun y hy hsub ↦ Finset.eq_of_subset_of_card_le hsub (hcard y hy)⟩

/-- When `V` is finite and nonempty, `weightedPhi G t a b` attains its global minimum. -/
theorem exists_isMinOn_weightedPhi [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) :
    ∃ x : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ x :=
  (exists_minimalSupport_isMinOn_weightedPhi G t a b).imp fun _ h ↦ h.1

private lemma phi_eq_fun [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) :
    phi G t = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v)) (fun _ ↦ 1) :=
  funext (phi_eq_weightedPhi G t)

/-- Continuity of `phi G t` on `Convexity.StdSimplex ℝ V`. -/
theorem continuous_phi [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) : Continuous (phi G t) := by
  rw [phi_eq_fun]; exact continuous_weightedPhi G t _ _

/-- When `V` is finite and nonempty, `phi G t` attains its global minimum. -/
theorem exists_isMinOn_phi [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    ∃ x : Convexity.StdSimplex ℝ V, IsMinOn (phi G t) Set.univ x := by
  rw [phi_eq_fun]; exact exists_isMinOn_weightedPhi G t _ _

/-- Minimum-cardinality (and inclusion-minimal) support global minimizer for `phi`. -/
theorem exists_minimalSupport_isMinOn_phi [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    ∃ x : Convexity.StdSimplex ℝ V, IsMinOn (phi G t) Set.univ x ∧
      (∀ y, IsMinOn (phi G t) Set.univ y → x.weights.support.card ≤ y.weights.support.card) ∧
      (∀ y, IsMinOn (phi G t) Set.univ y →
        y.weights.support ⊆ x.weights.support → y.weights.support = x.weights.support) := by
  rw [phi_eq_fun]; exact exists_minimalSupport_isMinOn_weightedPhi G t _ _

end ContinuityAndMinimizers

/-! ### 2. Transfer Identities, Main Lemma, and Corollaries -/

section TransferMethod

variable {V : Type*}

/-- Transfer difference identity for `weightedFuncA`. -/
theorem weightedFuncA_transfer_sub [Fintype V] (a : V → ℝ) (x : Convexity.StdSimplex ℝ V)
    (i j : V) {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    weightedFuncA a (transfer x i j ε h0 hle) - weightedFuncA a x = ε * (a i - a j) := by
  classical
  have hterm : ∀ v : V, (transfer x i j ε h0 hle).weights v * a v - x.weights v * a v =
      (if i = v then ε * a v else 0) - (if j = v then ε * a v else 0) := fun v ↦ by
    rw [transfer_weights_apply]; split_ifs <;> ring
  rw [weightedFuncA_def, weightedFuncA_def, ← Finset.sum_sub_distrib]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private lemma sum_cliqueFinset_mem_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (b : Finset V → ℝ)
    (x : Convexity.StdSimplex ℝ V) (u : V) :
    ∑ K ∈ (G.cliqueFinset t).filter (u ∈ ·), b K * ∏ v ∈ K.erase u, x.weights v =
      ∑ K ∈ (G.cliqueFinset (t - 1)).filter (· ⊆ G.neighborFinset u),
        b (insert u K) * ∏ v ∈ K, x.weights v := by
  refine (Finset.sum_bij (fun K _ ↦ insert u K) ?_ ?_ ?_ fun K hK ↦ ?_).symm
  · intro K hK; obtain ⟨hKcl, hKN⟩ := Finset.mem_filter.mp hK
    rw [SimpleGraph.mem_cliqueFinset_iff] at hKcl
    have huK : u ∉ K := fun hu ↦ G.notMem_neighborFinset_self u (hKN hu)
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
      Finset.mem_insert_self u K⟩
    · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨hKcl.isClique, fun v hv _ ↦ (SimpleGraph.mem_neighborFinset G u v).mp (hKN hv)⟩
    · rw [Finset.card_insert_of_notMem huK, hKcl.card_eq]; omega
  · intro K₁ hK₁ K₂ hK₂ hEq
    have h₁ : u ∉ K₁ := fun hu ↦
      G.notMem_neighborFinset_self u ((Finset.mem_filter.mp hK₁).2 hu)
    have h₂ : u ∉ K₂ := fun hu ↦
      G.notMem_neighborFinset_self u ((Finset.mem_filter.mp hK₂).2 hu)
    rw [← Finset.erase_insert h₁, hEq, Finset.erase_insert h₂]
  · intro K hK; obtain ⟨hKcl, huK⟩ := Finset.mem_filter.mp hK
    rw [SimpleGraph.mem_cliqueFinset_iff] at hKcl
    exact ⟨K.erase u, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨hKcl.isClique.subset (Finset.erase_subset u K),
        by rw [Finset.card_erase_of_mem huK, hKcl.card_eq]⟩, fun v hv ↦
      (SimpleGraph.mem_neighborFinset G u v).mpr (hKcl.isClique huK
        (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm)⟩, Finset.insert_erase huK⟩
  · have hu : u ∉ K := fun hu ↦
      G.notMem_neighborFinset_self u ((Finset.mem_filter.mp hK).2 hu)
    rw [Finset.erase_insert hu]

private lemma prod_sub_of_eqOn_erase [DecidableEq V] {K : Finset V} {u : V}
    (hu : u ∈ K) (f g : V → ℝ) (hfg : ∀ v ∈ K.erase u, g v = f v) :
    ∏ v ∈ K, g v - ∏ v ∈ K, f v = (g u - f u) * ∏ v ∈ K.erase u, f v := by
  rw [← Finset.mul_prod_erase K g hu, ← Finset.mul_prod_erase K f hu,
    Finset.prod_congr rfl hfg]
  ring

/-- Transfer difference identity for `weightedFuncB` whenever `1 ≤ t` and `¬ G.Adj i j`. -/
theorem weightedFuncB_transfer_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (b : Finset V → ℝ)
    (x : Convexity.StdSimplex ℝ V) {i j : V} (hadj : ¬ G.Adj i j)
    {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    weightedFuncB G t b (transfer x i j ε h0 hle) - weightedFuncB G t b x =
      ε * (∑ K ∈ (G.cliqueFinset (t - 1)).filter (· ⊆ G.neighborFinset i),
          b (insert i K) * ∏ v ∈ K, x.weights v -
        ∑ K ∈ (G.cliqueFinset (t - 1)).filter (· ⊆ G.neighborFinset j),
          b (insert j K) * ∏ v ∈ K, x.weights v) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [transfer_self]; ring
  rw [weightedFuncB_def, weightedFuncB_def, ← Finset.sum_sub_distrib]
  let y := transfer x i j ε h0 hle
  have hy_ne : ∀ v, v ≠ i → v ≠ j → y.weights v = x.weights v := fun v hvi hvj ↦ by
    simp [y, transfer_weights_apply, hvi.symm, hvj.symm]
  have hy_i : y.weights i = x.weights i + ε := by simp [y, transfer_weights_apply, hij.symm]
  have hy_j : y.weights j = x.weights j - ε := by simp [y, transfer_weights_apply, hij]
  have hterm : ∀ K ∈ G.cliqueFinset t,
      b K * ∏ v ∈ K, y.weights v - b K * ∏ v ∈ K, x.weights v =
        (if i ∈ K then ε * (b K * ∏ v ∈ K.erase i, x.weights v) else 0) -
        (if j ∈ K then ε * (b K * ∏ v ∈ K.erase j, x.weights v) else 0) := fun K hK ↦ by
    by_cases hiK : i ∈ K
    · have hjK : j ∉ K := fun hjK ↦
        hadj ((SimpleGraph.mem_cliqueFinset_iff.mp hK).isClique hiK hjK hij)
      have hpr := prod_sub_of_eqOn_erase hiK x.weights y.weights fun v hv ↦
        hy_ne v (Finset.mem_erase.mp hv).1 fun h ↦ hjK (h ▸ (Finset.mem_erase.mp hv).2)
      rw [← mul_sub, hpr, hy_i]; simp [hiK, hjK]; ring
    · by_cases hjK : j ∈ K
      · have hpr := prod_sub_of_eqOn_erase hjK x.weights y.weights fun v hv ↦
          hy_ne v (fun h ↦ hiK (h ▸ (Finset.mem_erase.mp hv).2)) (Finset.mem_erase.mp hv).1
        rw [← mul_sub, hpr, hy_j]; simp [hiK, hjK]; ring
      · have hpr : ∏ v ∈ K, y.weights v = ∏ v ∈ K, x.weights v := Finset.prod_congr rfl
          fun v hv ↦ hy_ne v (fun h ↦ hiK (h ▸ hv)) (fun h ↦ hjK (h ▸ hv))
        simp [hiK, hjK, hpr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter]
  simp_rw [← Finset.mul_sum, ← mul_sub]
  rw [sum_cliqueFinset_mem_eq G ht b x i, sum_cliqueFinset_mem_eq G ht b x j]

/-- Transfer difference identity for `weightedPhi` whenever `1 ≤ t` and `¬ G.Adj i j`. -/
theorem weightedPhi_transfer_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    (x : Convexity.StdSimplex ℝ V) {i j : V} (hadj : ¬ G.Adj i j)
    {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    weightedPhi G t a b (transfer x i j ε h0 hle) - weightedPhi G t a b x =
      ε * weightedDelta G t a b x i j := by
  rw [weightedPhi_def, weightedPhi_def, weightedDelta_def]
  have hA := weightedFuncA_transfer_sub a x i j h0 hle
  have hB := weightedFuncB_transfer_sub G ht b x hadj h0 hle; linarith

/-- Transfer difference identity for `funcA`. -/
theorem funcA_transfer_sub [Fintype V] (G : SimpleGraph V) (t : ℕ) (x : Convexity.StdSimplex ℝ V)
    (i j : V) {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    funcA G t (transfer x i j ε h0 hle) - funcA G t x =
      ε * (cliqueWeight t (G.vertexCliqueNum i) - cliqueWeight t (G.vertexCliqueNum j)) := by
  rw [funcA_eq_weightedFuncA, funcA_eq_weightedFuncA]
  exact weightedFuncA_transfer_sub _ x i j h0 hle

/-- Transfer difference identity for `funcB` whenever `1 ≤ t` and `¬ G.Adj i j`. -/
theorem funcB_transfer_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (x : Convexity.StdSimplex ℝ V)
    {i j : V} (hadj : ¬ G.Adj i j) {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    funcB G t (transfer x i j ε h0 hle) - funcB G t x =
      ε * (∑ K ∈ (G.cliqueFinset (t - 1)).filter (· ⊆ G.neighborFinset i),
          ∏ v ∈ K, x.weights v -
        ∑ K ∈ (G.cliqueFinset (t - 1)).filter (· ⊆ G.neighborFinset j),
          ∏ v ∈ K, x.weights v) := by
  rw [funcB_eq_weightedFuncB, funcB_eq_weightedFuncB]
  simpa using weightedFuncB_transfer_sub G ht (fun _ ↦ 1) x hadj h0 hle

/-- Transfer difference identity for `phi` whenever `1 ≤ t` and `¬ G.Adj i j`. -/
theorem phi_transfer_sub [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (x : Convexity.StdSimplex ℝ V)
    {i j : V} (hadj : ¬ G.Adj i j) {ε : ℝ} (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) :
    phi G t (transfer x i j ε h0 hle) - phi G t x = ε * delta G t x i j := by
  rw [phi_eq_weightedPhi, phi_eq_weightedPhi, delta_eq_weightedDelta]
  exact weightedPhi_transfer_sub G ht _ _ x hadj h0 hle

/-- Transfer optimality condition for `weightedPhi`: non-adjacent support vertices of a minimizer
satisfy `weightedDelta = 0`. -/
theorem weightedDelta_eq_zero_of_isMinOn [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (weightedPhi G t a b) Set.univ x)
    {i j : V} (hi : i ∈ x.weights.support) (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) :
    weightedDelta G t a b x i j = 0 := by
  let ε : ℝ := min (x.weights i) (x.weights j)
  have hε : 0 < ε := lt_min ((mem_support_iff_pos x i).mp hi) ((mem_support_iff_pos x j).mp hj)
  have h1 := weightedPhi_transfer_sub G ht a b x hadj hε.le (min_le_right _ _)
  have hm1 := isMinOn_iff.mp hx (transfer x i j ε hε.le (min_le_right _ _)) (Set.mem_univ _)
  have h2 := weightedPhi_transfer_sub G ht a b x (fun h ↦ hadj h.symm) hε.le (min_le_left _ _)
  have hm2 := isMinOn_iff.mp hx (transfer x j i ε hε.le (min_le_left _ _)) (Set.mem_univ _)
  rw [weightedDelta_symm] at h2
  exact (mul_eq_zero.mp (by linarith)).resolve_left hε.ne'

/-- Non-adjacent support vertices of a minimizer of `phi G t` satisfy `delta G t x i j = 0`. -/
theorem delta_eq_zero_of_isMinOn [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x) {i j : V} (hi : i ∈ x.weights.support)
    (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) : delta G t x i j = 0 := by
  rw [phi_eq_fun] at hx; rw [delta_eq_weightedDelta]
  exact weightedDelta_eq_zero_of_isMinOn G ht _ _ hx hi hj hadj

/-- Shifting all mass from `j` to a non-adjacent support vertex `i` preserves minimality of
`weightedPhi`. -/
theorem isMinOn_weightedPhi_transfer_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (weightedPhi G t a b) Set.univ x)
    {i j : V} (hi : i ∈ x.weights.support) (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) :
    IsMinOn (weightedPhi G t a b) Set.univ
      (transfer x i j (x.weights j) (x.weights_nonneg j) le_rfl) := by
  have hdelta := weightedDelta_eq_zero_of_isMinOn G ht a b hx hi hj hadj
  have hdiff := weightedPhi_transfer_sub G ht a b x hadj (x.weights_nonneg j) le_rfl
  rw [hdelta, mul_zero] at hdiff
  exact isMinOn_iff.mpr fun z hz ↦ by have := isMinOn_iff.mp hx z hz; linarith

/-- Shifting all mass from `i` to a non-adjacent support vertex `j` preserves minimality of
`weightedPhi`. -/
theorem isMinOn_weightedPhi_transfer_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (weightedPhi G t a b) Set.univ x)
    {i j : V} (hi : i ∈ x.weights.support) (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) :
    IsMinOn (weightedPhi G t a b) Set.univ
      (transfer x j i (x.weights i) (x.weights_nonneg i) le_rfl) :=
  isMinOn_weightedPhi_transfer_left G ht a b hx hj hi (fun h ↦ hadj h.symm)

/-- Shifting all mass from `j` to a non-adjacent support vertex `i` preserves minimality of
`phi G t`. -/
theorem isMinOn_transfer_left [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x) {i j : V} (hi : i ∈ x.weights.support)
    (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) :
    IsMinOn (phi G t) Set.univ (transfer x i j (x.weights j) (x.weights_nonneg j) le_rfl) := by
  rw [phi_eq_fun] at hx ⊢; exact isMinOn_weightedPhi_transfer_left G ht _ _ hx hi hj hadj

/-- Shifting all mass from `i` to a non-adjacent support vertex `j` preserves minimality of
`phi G t`. -/
theorem isMinOn_transfer_right [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x) {i j : V} (hi : i ∈ x.weights.support)
    (hj : j ∈ x.weights.support) (hadj : ¬ G.Adj i j) :
    IsMinOn (phi G t) Set.univ (transfer x j i (x.weights i) (x.weights_nonneg i) le_rfl) :=
  isMinOn_transfer_left G ht hx hj hi (fun h ↦ hadj h.symm)

private lemma collapseIndepSet_weights_eval (x : Convexity.StdSimplex ℝ V) [DecidableEq V]
    (S : Finset V) {i : V} (hi : i ∈ S) (v : V) :
    (x.weights + (Finsupp.single i (∑ j ∈ S.erase i, x.weights j) -
        ∑ j ∈ S.erase i, Finsupp.single j (x.weights j))) v =
      if v = i then ∑ j ∈ S, x.weights j else if v ∈ S then 0 else x.weights v := by
  change x.weights v + (Finsupp.single i (∑ j ∈ S.erase i, x.weights j) v -
      (∑ j ∈ S.erase i, Finsupp.single j (x.weights j)) v) = _
  rw [Finsupp.single_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hvi : v = i
  · subst hvi; simp only [↓reduceIte, Finset.notMem_erase, sub_zero]
    exact Finset.add_sum_erase S x.weights hi
  · by_cases hvS : v ∈ S
    · simp [hvi, Ne.symm hvi, Finset.mem_erase.mpr ⟨hvi, hvS⟩, hvS]
    · simp [hvi, Ne.symm hvi, show v ∉ S.erase i from fun h ↦ hvS (Finset.erase_subset i S h), hvS]

/-- Collapse the mass of a vertex subset `S` onto a distinguished vertex `i ∈ S`. -/
noncomputable def collapseIndepSet (x : Convexity.StdSimplex ℝ V) [DecidableEq V]
    (S : Finset V) (i : V) (hi : i ∈ S) : Convexity.StdSimplex ℝ V where
  weights := x.weights + (Finsupp.single i (∑ j ∈ S.erase i, x.weights j) -
    ∑ j ∈ S.erase i, Finsupp.single j (x.weights j))
  nonneg v := by
    rw [collapseIndepSet_weights_eval x S hi v]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ x.weights_nonneg _
    · exact le_rfl
    · exact x.weights_nonneg v
  total := by
    have hzero : (Finsupp.single i (∑ j ∈ S.erase i, x.weights j) -
        ∑ j ∈ S.erase i, Finsupp.single j (x.weights j)).sum (fun _ r ↦ r) = 0 := by
      rw [Finsupp.sum_sub_index (fun _ _ _ ↦ rfl),
        ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp [Finsupp.sum_single_index]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hzero, x.total, add_zero]

/-- Coordinate evaluation of `collapseIndepSet`. -/
@[simp]
theorem collapseIndepSet_weights_apply (x : Convexity.StdSimplex ℝ V) [DecidableEq V]
    (S : Finset V) (i : V) (hi : i ∈ S) (v : V) :
    (collapseIndepSet x S i hi).weights v =
      if v = i then ∑ j ∈ S, x.weights j else if v ∈ S then 0 else x.weights v :=
  collapseIndepSet_weights_eval x S hi v

/-- Collapsing a singleton `{i}` onto `i` leaves `x` unchanged. -/
@[simp]
theorem collapseIndepSet_singleton (x : Convexity.StdSimplex ℝ V) [DecidableEq V] (i : V) :
    collapseIndepSet x {i} i (Finset.mem_singleton_self i) = x := by
  ext v; simp only [collapseIndepSet_weights_apply, Finset.sum_singleton, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

/-- Collapsing an independent set `S ⊆ x.weights.support` onto `i ∈ S` preserves minimality of
`weightedPhi G t a b`. -/
theorem isMinOn_weightedPhi_collapseIndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (weightedPhi G t a b) Set.univ x)
    {S : Finset V} (hS_supp : S ⊆ x.weights.support) (hS_ind : G.IsIndepSet (S : Set V))
    {i : V} (hi : i ∈ S) :
    IsMinOn (weightedPhi G t a b) Set.univ (collapseIndepSet x S i hi) := by
  suffices h : ∀ T : Finset V, i ∉ T → T ⊆ x.weights.support → (∀ j ∈ T, ¬ G.Adj i j) →
      IsMinOn (weightedPhi G t a b) Set.univ
        (collapseIndepSet x (insert i T) i (Finset.mem_insert_self i T)) by
    have haux := h (S.erase i) (Finset.notMem_erase i S)
      ((Finset.erase_subset i S).trans hS_supp) fun j hj ↦
      hS_ind hi (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm
    have heq : collapseIndepSet x (insert i (S.erase i)) i
        (Finset.mem_insert_self i (S.erase i)) = collapseIndepSet x S i hi := by
      ext v; simp [Finset.insert_erase hi]
    rwa [heq] at haux
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _ _; simpa using hx
  | @insert k T hk ih =>
    intro hi_notMem hsub hadj
    have hki : k ≠ i := fun h ↦ hi_notMem (h ▸ Finset.mem_insert_self k T)
    have hiT : i ∉ T := fun h ↦ hi_notMem (Finset.mem_insert_of_mem h)
    have hy := ih hiT ((Finset.subset_insert k T).trans hsub)
      fun j hj ↦ hadj j (Finset.mem_insert_of_mem hj)
    let y := collapseIndepSet x (insert i T) i (Finset.mem_insert_self i T)
    have hyi : i ∈ y.weights.support := (mem_support_iff_pos y i).mpr (by
      have hi0 := (mem_support_iff_pos x i).mp (hS_supp hi)
      have hnn : 0 ≤ ∑ j ∈ T, x.weights j := Finset.sum_nonneg fun j _ ↦ x.weights_nonneg j
      simp [y, Finset.sum_insert hiT]; linarith)
    have hyk : k ∈ y.weights.support := (mem_support_iff_pos y k).mpr (by
      simpa [y, hki, hk] using (mem_support_iff_pos x k).mp (hsub (Finset.mem_insert_self k T)))
    have hz := isMinOn_weightedPhi_transfer_left G ht a b hy hyi hyk
      (hadj k (Finset.mem_insert_self k T))
    have hzeq : transfer y i k (y.weights k) (y.weights_nonneg k) le_rfl =
        collapseIndepSet x (insert i (insert k T)) i
          (Finset.mem_insert_self i (insert k T)) := by
      ext v; simp only [y, transfer_weights_apply, collapseIndepSet_weights_apply]
      by_cases hvi : v = i
      · subst hvi; simp [hki, hk, Finset.sum_insert hi_notMem, Finset.sum_insert hiT]; ring
      · by_cases hvk : v = k
        · subst hvk; simp [hki, hki.symm, hk]
        · simp [hvi, hvk, Ne.symm hvi, Ne.symm hvk]
    rwa [hzeq] at hz

/-- Collapsing an independent set `S ⊆ x.weights.support` onto `i ∈ S` preserves minimality of
`phi G t`. -/
theorem isMinOn_collapseIndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x) {S : Finset V} (hS_supp : S ⊆ x.weights.support)
    (hS_ind : G.IsIndepSet (S : Set V)) {i : V} (hi : i ∈ S) :
    IsMinOn (phi G t) Set.univ (collapseIndepSet x S i hi) := by
  rw [phi_eq_fun] at hx ⊢; exact isMinOn_weightedPhi_collapseIndepSet G ht _ _ hx hS_supp hS_ind hi

/-- Every inclusion-minimal-support minimizer of `weightedPhi` is supported on a clique. -/
theorem isClique_support_of_minimalSupport_isMinOn_weightedPhi [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (a : V → ℝ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (weightedPhi G t a b) Set.univ x)
    (hmin : ∀ y, IsMinOn (weightedPhi G t a b) Set.univ y →
      y.weights.support ⊆ x.weights.support → y.weights.support = x.weights.support) :
    G.IsClique (x.weights.support : Set V) := by
  intro i hi j hj hij; by_contra hadj
  have hy := isMinOn_weightedPhi_transfer_left G ht a b hx hi hj hadj
  have hsupp := transfer_support_eq_erase hij hi
  have heq := hmin _ hy (by rw [hsupp]; exact Finset.erase_subset j x.weights.support)
  rw [hsupp] at heq; rw [← heq] at hj; exact Finset.notMem_erase j x.weights.support hj

/-- Every inclusion-minimal-support minimizer of `phi G t` is supported on a clique. -/
theorem isClique_support_of_minimalSupport_isMinOn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    {x : Convexity.StdSimplex ℝ V} (hx : IsMinOn (phi G t) Set.univ x)
    (hmin : ∀ y, IsMinOn (phi G t) Set.univ y →
      y.weights.support ⊆ x.weights.support → y.weights.support = x.weights.support) :
    G.IsClique (x.weights.support : Set V) := by
  rw [phi_eq_fun] at hx
  exact isClique_support_of_minimalSupport_isMinOn_weightedPhi G ht _ _ hx fun y hy hsub ↦
    hmin y (by rw [phi_eq_fun]; exact hy) hsub

end TransferMethod

/-! ### 3. Main Localized Inequalities -/

section Inequalities

variable {V : Type*}

private lemma cliqueFinset_eq_empty_of_isEmpty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hV : IsEmpty V) {t : ℕ} (ht : 1 ≤ t) : G.cliqueFinset t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hK ↦ hV.false
    (Finset.card_pos.mp (by rw [(SimpleGraph.mem_cliqueFinset_iff.mp hK).card_eq]; omega)).choose

private lemma weightedFuncB_barycenter [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (b : Finset V → ℝ) :
    weightedFuncB G t b Convexity.StdSimplex.barycenter =
      (∑ T ∈ G.cliqueFinset t, b T) / (Fintype.card V : ℝ) ^ t := by
  rw [weightedFuncB_def, Finset.sum_congr rfl fun T hT ↦ ?_, ← Finset.sum_mul, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun v _ ↦ Convexity.StdSimplex.weights_barycenter_apply
    (K := ℝ) v), Finset.prod_const, (SimpleGraph.mem_cliqueFinset_iff.mp hT).card_eq, inv_pow]

/-- When `x.weights.support` is a clique, `weightedFuncB G t b x` sums over `t`-subsets of
`x.weights.support`. -/
theorem weightedFuncB_eq_sum_powersetCard_of_isClique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (b : Finset V → ℝ)
    {x : Convexity.StdSimplex ℝ V} (hcl : G.IsClique (x.weights.support : Set V)) :
    weightedFuncB G t b x =
      ∑ K ∈ x.weights.support.powersetCard t, b K * ∏ v ∈ K, x.weights v := by
  rw [weightedFuncB_def]
  have hsub : x.weights.support.powersetCard t ⊆ G.cliqueFinset t := fun K hK ↦
    SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨hcl.subset (Finset.mem_powersetCard.mp hK).1, (Finset.mem_powersetCard.mp hK).2⟩
  refine (Finset.sum_subset hsub fun K hK hKn ↦ ?_).symm
  obtain ⟨v, hvK, hv_not⟩ := Finset.not_subset.mp fun hKs ↦
    hKn (Finset.mem_powersetCard.mpr ⟨hKs, (SimpleGraph.mem_cliqueFinset_iff.mp hK).card_eq⟩)
  rw [Finset.prod_eq_zero hvK (Finsupp.notMem_support_iff.mp hv_not), mul_zero]

/-- Whenever `x.weights.support` is a clique, `0 ≤ phi G t x`. -/
theorem phi_nonneg_of_isClique_support [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) {x : Convexity.StdSimplex ℝ V}
    (hcl : G.IsClique (x.weights.support : Set V)) : 0 ≤ phi G t x := by
  let S := x.weights.support
  have hsum : ∑ v ∈ S, x.weights v = 1 := x.total
  have hA : cliqueWeight t S.card ≤ funcA G t x := by
    have hk_cl : G.IsNClique S.card S := ⟨hcl, rfl⟩
    rw [funcA_def, ← Finset.sum_subset (Finset.subset_univ S)
      fun v _ hv ↦ by rw [Finsupp.notMem_support_iff.mp hv, zero_mul]]
    calc cliqueWeight t S.card = ∑ v ∈ S, x.weights v * cliqueWeight t S.card := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ S, x.weights v * cliqueWeight t (G.vertexCliqueNum v) :=
          Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
            (cliqueWeight_mono t (hk_cl.le_vertexCliqueNum hv)) (x.weights_nonneg v)
  have hB : funcB G t x ≤ cliqueWeight t S.card := by
    rw [funcB_eq_weightedFuncB, weightedFuncB_eq_sum_powersetCard_of_isClique G t _ hcl]
    simp only [one_mul]
    have hmac := PaperLib.SimpleGraph.elemSymm_le_choose_mul_pow S
      x.support_weights_nonempty.card_pos x.weights (fun v _ ↦ x.weights_nonneg v) t
    rw [hsum, one_div, inv_pow, ← div_eq_mul_inv, ← cliqueWeight_def t S.card] at hmac; exact hmac
  rw [phi_def]; linarith

/-- Any minimal-support minimizer `x` of `phi G t` (with `1 ≤ t`) satisfies `0 ≤ phi G t x`. -/
theorem phi_nonneg_of_minimalSupport [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x)
    (hmin : ∀ y, IsMinOn (phi G t) Set.univ y →
      y.weights.support ⊆ x.weights.support → y.weights.support = x.weights.support) :
    0 ≤ phi G t x :=
  phi_nonneg_of_isClique_support G t (isClique_support_of_minimalSupport_isMinOn G ht hx hmin)

/-- Global nonnegativity `0 ≤ phi G t y` for all `y : Convexity.StdSimplex ℝ V` and `t : ℕ`. -/
theorem phi_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (y : Convexity.StdSimplex ℝ V) : 0 ≤ phi G t y := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hA : funcA G 0 y = 1 := by simp [funcA_def, cliqueWeight_def]
    have hB : funcB G 0 y = 1 := by
      have h0 : G.cliqueFinset 0 = {∅} := by ext K; simp [SimpleGraph.mem_cliqueFinset_iff]
      simp [funcB_def, h0]
    rw [phi_def, hA, hB, sub_self]
  · have : Nonempty V := y.nonempty
    obtain ⟨x, hx, _, hmin⟩ := exists_minimalSupport_isMinOn_phi G t
    exact (phi_nonneg_of_minimalSupport G ht hx hmin).trans (isMinOn_iff.mp hx y (Set.mem_univ y))

/-- **Generalized Zykov inequality**: for any finite graph `G` and `2 ≤ t`,
`#(G.cliqueFinset t) ≤ n^(t - 1) * ∑ v, cliqueWeight t (G.vertexCliqueNum v)`. -/
theorem ourtheorem_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
  by_cases hV : Nonempty V
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    let y : Convexity.StdSimplex ℝ V := Convexity.StdSimplex.barycenter
    have hy := phi_nonneg G t y
    have hA : funcA G t y =
        (Fintype.card V : ℝ)⁻¹ * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
      rw [funcA_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Convexity.StdSimplex.weights_barycenter_apply]
    have hB : funcB G t y = (#(G.cliqueFinset t) : ℝ) / (Fintype.card V : ℝ) ^ t := by
      rw [funcB_eq_weightedFuncB, weightedFuncB_barycenter]; simp
    rw [phi_def, hA, hB, sub_nonneg] at hy
    have hpow_eq : (Fintype.card V : ℝ) ^ (t - 1) * Fintype.card V = (Fintype.card V : ℝ) ^ t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc (#(G.cliqueFinset t) : ℝ)
        = (Fintype.card V : ℝ) ^ t * ((#(G.cliqueFinset t) : ℝ) / (Fintype.card V : ℝ) ^ t) := by
          field_simp [hn_pos.ne']
      _ ≤ (Fintype.card V : ℝ) ^ t *
            ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v)) :=
          mul_le_mul_of_nonneg_left hy (pow_pos hn_pos t).le
      _ = (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
          rw [← hpow_eq]; field_simp [hn_pos.ne']
  · rw [cliqueFinset_eq_empty_of_isEmpty G (not_nonempty_iff.mp hV)
      (Nat.le_trans (by decide : 1 ≤ 2) ht), Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ cliqueWeight_nonneg _ _)

/-- Deducing Zykov's clique-counting bound from `ourtheorem_le` for `1 ≤ r` and `2 ≤ t`. -/
theorem zykovthm_le_from_ourtheorem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r t : ℕ} (hr : 1 ≤ r) (hcf : G.CliqueFree (r + 1)) (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤ (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t := by
  have hrpt : (r : ℝ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega))
  have hsum : ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) ≤
      (Fintype.card V : ℝ) * cliqueWeight t r :=
    (Finset.sum_le_sum fun v _ ↦
      cliqueWeight_mono t (vertexCliqueNum_le_of_cliqueFree hcf v)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hbound := (ourtheorem_le G ht).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hpow_eq : (Fintype.card V : ℝ) ^ (t - 1) * Fintype.card V = (Fintype.card V : ℝ) ^ t := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [← mul_assoc, hpow_eq, cliqueWeight_def] at hbound
  have hrhs_eq : (Fintype.card V : ℝ) ^ t * ((r.choose t : ℝ) / (r : ℝ) ^ t) =
      (r.choose t : ℝ) * ((Fintype.card V : ℝ) / r) ^ t := by rw [div_pow]; field_simp [hrpt]
  rwa [hrhs_eq] at hbound

private lemma cliqueWeight_two_eq (c : ℕ) : cliqueWeight 2 c = ((c : ℝ) - 1) / (2 * (c : ℝ)) := by
  rw [cliqueWeight_def]
  rcases Nat.lt_or_ge c 2 with hc | hc
  · rcases Nat.eq_zero_or_pos c with rfl | _
    · simp
    · obtain rfl : c = 1 := by omega
      simp
  · have hnat : (2 * c.choose 2 : ℝ) = ((c * (c - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [Nat.choose_two_right,
        Nat.mul_div_cancel' c.even_mul_pred_self.two_dvd] : 2 * c.choose 2 = c * (c - 1))
    have h2 : (2 : ℝ) * (c.choose 2 : ℝ) = (c : ℝ) * ((c : ℝ) - 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ c)] using hnat
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (c.choose 2 : ℝ) / (c : ℝ) ^ 2
        = ((2 : ℝ) * (c.choose 2 : ℝ)) / (2 * (c : ℝ) ^ 2) := by field_simp
      _ = ((c : ℝ) * ((c : ℝ) - 1)) / (2 * (c : ℝ) ^ 2) := by rw [h2]
      _ = ((c : ℝ) - 1) / (2 * (c : ℝ)) := by field_simp

/-- **Vertex-localized Turán bound (Adak–Chandran)**:
`#G.edgeFinset ≤ ⌊(n / 2) * ∑ v, (c(v) - 1) / c(v)⌋`. -/
theorem card_edgeFinset_le_floor_vertexCliqueNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (#G.edgeFinset : ℤ) ≤
      Int.floor (((Fintype.card V : ℝ) / 2) *
        ∑ v : V, ((G.vertexCliqueNum v : ℝ) - 1) / G.vertexCliqueNum v) := by
  classical
  apply Int.le_floor.mpr
  have hmain := ourtheorem_le G (le_refl 2)
  rw [← SimpleGraph.card_edgeFinset_eq_card_cliqueFinset_two G] at hmain
  have hterm : ∀ v : V, cliqueWeight 2 (G.vertexCliqueNum v) =
      (((G.vertexCliqueNum v : ℝ) - 1) / (G.vertexCliqueNum v : ℝ)) / 2 := fun v ↦ by
    rw [cliqueWeight_two_eq]; ring
  simp_rw [hterm, ← Finset.sum_div] at hmain
  norm_num at hmain
  have hrhs : (Fintype.card V : ℝ) *
        ((∑ v : V, ((G.vertexCliqueNum v : ℝ) - 1) / G.vertexCliqueNum v) / 2) =
      (Fintype.card V : ℝ) / 2 *
        ∑ v : V, ((G.vertexCliqueNum v : ℝ) - 1) / G.vertexCliqueNum v := by ring
  simpa only [Int.cast_natCast, hrhs] using hmain

/-- For `1 ≤ t` and every `t`-clique `T` in `G`, `Nat.choose (cliqueContainingNum G T) t` and
`kirschWeight t (cliqueContainingNum G T)` are strictly positive. -/
theorem kirschWeight_cliqueContainingNum_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) {T : Finset V} (hT : T ∈ G.cliqueFinset t) :
    0 < Nat.choose (cliqueContainingNum G T) t ∧
      0 < kirschWeight t (cliqueContainingNum G T) := by
  have hT_le := (exists_isNClique_cliqueContainingNum (SimpleGraph.mem_cliqueFinset_iff.mp hT)).1
  exact ⟨Nat.choose_pos hT_le, kirschWeight_pos (ht.trans hT_le) hT_le⟩

/-- **Kirsch–Nir's localized Zykov inequality**: for `2 ≤ t`,
`∑ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) ≤ (Fintype.card V) ^ t`. -/
theorem kirsch_cliqueContainingNum_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) ≤
      (Fintype.card V : ℝ) ^ t := by
  by_cases hV : Nonempty V
  · have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    let a : V → ℝ := fun _ ↦ 1
    let b : Finset V → ℝ := fun T ↦ kirschWeight t (cliqueContainingNum G T)
    obtain ⟨x, hx, _, hmin⟩ := exists_minimalSupport_isMinOn_weightedPhi G t a b
    have hcl := isClique_support_of_minimalSupport_isMinOn_weightedPhi G (by omega) a b hx hmin
    let S := x.weights.support
    have hAx : weightedFuncA a x = 1 := by simp [weightedFuncA_def, a, x.total_of_fintype]
    have hBx : weightedFuncB G t b x ≤ 1 := by
      rw [weightedFuncB_eq_sum_powersetCard_of_isClique G t b hcl]
      by_cases htk : t ≤ S.card
      · have hk_pos : 0 < S.card := x.support_weights_nonempty.card_pos
        have hsum_le : ∑ T ∈ S.powersetCard t, b T * ∏ v ∈ T, x.weights v ≤
            kirschWeight t S.card * ∑ T ∈ S.powersetCard t, ∏ v ∈ T, x.weights v := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right
            (kirschWeight_anti (by omega) htk (isNClique_le_cliqueContainingNum
              ⟨hcl, rfl⟩ (Finset.mem_powersetCard.mp hT).1))
            (Finset.prod_nonneg fun v _ ↦ x.weights_nonneg v)
        have htot : ∑ v ∈ S, x.weights v = 1 := x.total
        have hmac := PaperLib.SimpleGraph.elemSymm_le_choose_mul_pow S hk_pos x.weights
          (fun v _ ↦ x.weights_nonneg v) t
        rw [htot, one_div, inv_pow, ← div_eq_mul_inv, ← cliqueWeight_def t S.card] at hmac
        exact hsum_le.trans ((mul_le_mul_of_nonneg_left hmac
          (kirschWeight_nonneg t S.card)).trans_eq
          (by rw [mul_comm]; exact cliqueWeight_mul_kirschWeight hk_pos htk))
      · change ∑ K ∈ S.powersetCard t, b K * ∏ v ∈ K, x.weights v ≤ 1
        rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]; norm_num
    have hx_nn : 0 ≤ weightedPhi G t a b x := by rw [weightedPhi_def, hAx]; linarith
    have hy_nn : 0 ≤ weightedPhi G t a b Convexity.StdSimplex.barycenter :=
      hx_nn.trans (isMinOn_iff.mp hx _ (Set.mem_univ _))
    have hAy : weightedFuncA a Convexity.StdSimplex.barycenter = 1 := by
      simp [weightedFuncA_def, a]
    rw [weightedPhi_def, hAy, weightedFuncB_barycenter, sub_nonneg] at hy_nn
    exact (div_le_one (pow_pos hn_pos t)).mp hy_nn
  · have hcf := cliqueFinset_eq_empty_of_isEmpty G (not_nonempty_iff.mp hV)
      (Nat.le_trans (by decide : 1 ≤ 2) ht)
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
    rw [hcf, hcard]; simp

/-- **Bradač's localized Turán inequality**:
`∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) ≤ (Fintype.card V) ^ 2 / 2`. -/
theorem bradac_edgeCliqueNum_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  have hsum : ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) =
      (∑ T ∈ G.cliqueFinset 2, kirschWeight 2 (cliqueContainingNum G T)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_
    · intro e he
      induction e with | _ u v
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, Sym2.toFinset_mk_eq]
      exact ⟨by simpa [SimpleGraph.isClique_pair] using fun _ ↦ SimpleGraph.mem_edgeFinset.mp he,
        Finset.card_pair (G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))⟩
    · intro e₁ _ e₂ _ hEq; ext v; rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]
    · intro T hT
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hT
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT.2
      exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hT.1 (by simp) (by simp) huv),
        Sym2.toFinset_mk_eq⟩
    · intro e he; induction e with | _ u v
      rw [Sym2.toFinset_mk_eq, ← edgeCliqueNum_eq_cliqueContainingNum,
        edgeCliqueWeight_eq_kirschWeight_two
          (SimpleGraph.two_le_edgeCliqueNum_of_mem_edgeFinset he)]
  rw [hsum]
  exact div_le_div_of_nonneg_right (kirsch_cliqueContainingNum_le G (le_refl 2)) (by norm_num)

end Inequalities

end Papers.arxiv_2512_02958
