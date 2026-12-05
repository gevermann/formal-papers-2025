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

public import Papers.arxiv_2512_02958.MaclaurinMultipartite
public import Papers.arxiv_2512_02958.TransferMethod
import Papers.arxiv_2512_02958.ExtremalEngine

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Graph Characterizations for Localized Zykov and Turán Bounds

Extremal graph characterizations for the vertex-localized Zykov inequality, Kirsch–Nir's
clique-localized Zykov inequality, and Bradač / Malec–Tompkins's edge-localized Turán inequality,
built on `ExtremalEngine` under standard Lean axioms.

## Main declarations

- **Vertex-localized Zykov equality (`phi`, `ourtheorem`)**:
  `exists_phi_eq_zero`, `isMinOn_phi_iff_eq_zero`, `barycenter_isMinOn_phi_iff_ourtheorem_eq`,
  `ec1_and_ec2_of_isMinOn_of_isClique`, `minimalSupport_of_isMinOn_of_isClique`,
  `isCompleteMultipartite_induce_support_of_isMinOn`, `vertexCliqueNum_ge_t_of_ourtheorem_eq`,
  `minimalSupport_of_isMinOn_of_isClique_of_ourtheorem_eq`,
  `isCompleteMultipartite_induce_support_of_isMinOn_of_ourtheorem_eq`,
  `ourtheorem_eq_iff`, `ourtheorem_eq_iff_of_not_cliqueFree`, `ourtheorem_eq_iff_two`,
  `ourtheorem`.
- **Clique- and edge-localized equality**:
  `kirsch_cliqueContainingNum_eq_iff_isRegularCompleteMultipartite`,
  `kirsch_cliqueContainingNum_eq_iff`, `bradac_edgeCliqueNum_eq_iff`,
  `bradac_edgeCliqueNum_eq_iff_completeEquipartiteGraph`.

## Source correspondence

- `main.tex:110-115` (`thm:GTuran`, Theorem 1.4): `bradac_edgeCliqueNum_eq_iff` (adding `G ≠ ⊥`),
  `bradac_edgeCliqueNum_eq_iff_completeEquipartiteGraph`.
- `main.tex:128,139` (Kirsch–Nir localization):
  `kirsch_cliqueContainingNum_eq_iff_isRegularCompleteMultipartite`,
  `kirsch_cliqueContainingNum_eq_iff`.
- `main.tex:143-149` (`ourtheorem`, Theorem 2.1, and Note 2.2): `ourtheorem_eq_iff`,
  `ourtheorem_eq_iff_of_not_cliqueFree`, `ourtheorem_eq_iff_two`, `ourtheorem`.
- `main.tex:275,285-357` (`ec3`, `ec1`, `ec2`, `auxlemma`, `mainlemma2`, `claim1`–`claim3`):
  `barycenter_isMinOn_phi_iff_ourtheorem_eq`, `ec1_and_ec2_of_isMinOn_of_isClique`,
  `minimalSupport_of_isMinOn_of_isClique`, `isCompleteMultipartite_induce_support_of_isMinOn`,
  `vertexCliqueNum_ge_t_of_ourtheorem_eq`, `minimalSupport_of_isMinOn_of_isClique_of_ourtheorem_eq`,
  `isCompleteMultipartite_induce_support_of_isMinOn_of_ourtheorem_eq` (with
  `vertexCliqueNum_ge_t_of_ourtheorem_eq` replacing the flawed isolated-vertex remark at
  `main.tex:275` under `¬ G.CliqueFree t`).
-/

public section

namespace Papers.arxiv_2512_02958

open Finset

/-! ### 1. Specialization to `phi G t` and Vertex-Localized Zykov Equality -/

section VertexLocalizedExtremal

variable {V : Type*}

private lemma subBarycenter_weights_apply [DecidableEq V] (K : Finset V) (hK : K.Nonempty)
    (v : V) : (Convexity.StdSimplex.subBarycenter (K := ℝ) K hK).weights v =
      if v ∈ K then (K.card : ℝ)⁻¹ else 0 := by
  rw [Convexity.StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [Finsupp.single_apply, Finset.sum_ite_eq']

private lemma subBarycenter_support_eq (K : Finset V) (hK : K.Nonempty) :
    (Convexity.StdSimplex.subBarycenter (K := ℝ) K hK).weights.support = K := by
  classical
  have hk_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr hK.card_pos
  ext v; rw [mem_support_iff_pos, subBarycenter_weights_apply]
  by_cases hv : v ∈ K <;> simp [hv, inv_pos.mpr hk_pos]

/-- On any nonempty finite graph `G` and `t : ℕ`, there exists a simplex vector `x` (the uniform
distribution on a maximum clique) with `phi G t x = 0`. -/
theorem exists_phi_eq_zero [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : ∃ x : Convexity.StdSimplex ℝ V, phi G t x = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have h1 : 1 ≤ K.card :=
    hK.card_eq ▸ (G.one_le_vertexCliqueNum v₀).trans (G.vertexCliqueNum_le_cliqueNum v₀)
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  let x : Convexity.StdSimplex ℝ V := Convexity.StdSimplex.subBarycenter K hKne
  have hx_supp : x.weights.support = K := subBarycenter_support_eq K hKne
  have hA : funcA G t x = cliqueWeight t K.card := by
    rw [funcA_def, ← Finset.sum_subset (Finset.subset_univ K)
      fun v _ hv ↦ by simp [x, subBarycenter_weights_apply, hv]]
    have hterm : ∀ v ∈ K, x.weights v * cliqueWeight t (G.vertexCliqueNum v) =
        (K.card : ℝ)⁻¹ * cliqueWeight t K.card := fun v hv ↦ by
      have hvc : G.vertexCliqueNum v = K.card :=
        (le_antisymm (G.vertexCliqueNum_le_cliqueNum v) (hK.le_vertexCliqueNum hv)).trans
          hK.card_eq.symm
      simp [x, subBarycenter_weights_apply, hv, hvc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hB : funcB G t x = cliqueWeight t K.card := by
    rw [sum_cliqueFinset_prod_weights_eq_of_isClique t (hx_supp ▸ hK.isClique), hx_supp]
    have hpr : ∀ S ∈ K.powersetCard t, ∏ v ∈ S, x.weights v = ((K.card : ℝ) ^ t)⁻¹ := fun S hS ↦ by
      obtain ⟨hSK, hSc⟩ := Finset.mem_powersetCard.mp hS
      have hconst : ∀ v ∈ S, x.weights v = (K.card : ℝ)⁻¹ := fun v hv ↦ by
        simp [x, subBarycenter_weights_apply, hSK hv]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hSc, inv_pow]
    rw [Finset.sum_congr rfl hpr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      cliqueWeight_def, div_eq_mul_inv]
  exact ⟨x, by rw [phi_def, hA, hB, sub_self]⟩

/-- On a nonempty finite graph, `z` globally minimizes `phi G t` iff `phi G t z = 0`. -/
theorem isMinOn_phi_iff_eq_zero [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (z : Convexity.StdSimplex ℝ V) :
    IsMinOn (phi G t) Set.univ z ↔ phi G t z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz0 y _ ↦ hz0.symm ▸ phi_nonneg G t y⟩
  obtain ⟨x, hx0⟩ := exists_phi_eq_zero G t
  exact le_antisymm ((isMinOn_iff.mp hz x (Set.mem_univ x)).trans_eq hx0) (phi_nonneg G t z)

/-- The barycenter minimizes `phi G t` (`2 ≤ t`) iff equality holds in the generalized Zykov
inequality. -/
theorem barycenter_isMinOn_phi_iff_ourtheorem_eq [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    IsMinOn (phi G t) Set.univ Convexity.StdSimplex.barycenter ↔
      (#(G.cliqueFinset t) : ℝ) =
        (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
  rw [isMinOn_phi_iff_eq_zero, phi_def, sub_eq_zero]
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hA : funcA G t Convexity.StdSimplex.barycenter =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
    rw [funcA_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [Convexity.StdSimplex.weights_barycenter_apply]
  have hB : funcB G t Convexity.StdSimplex.barycenter =
      (#(G.cliqueFinset t) : ℝ) / (Fintype.card V : ℝ) ^ t := by
    rw [funcB_def, Finset.sum_congr rfl fun K hK ↦ ?_, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    rw [Finset.prod_congr rfl fun v _ ↦ Convexity.StdSimplex.weights_barycenter_apply (K := ℝ) v,
      Finset.prod_const, (SimpleGraph.mem_cliqueFinset_iff.mp hK).card_eq, inv_pow]
  have hpow : (Fintype.card V : ℝ) ^ (t - 1) * Fintype.card V = (Fintype.card V : ℝ) ^ t := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ t)]
  rw [hA, hB]; refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq, ← hpow]; field_simp⟩
  calc (#(G.cliqueFinset t) : ℝ)
      = (Fintype.card V : ℝ) ^ t * ((#(G.cliqueFinset t) : ℝ) / (Fintype.card V : ℝ) ^ t) := by
        field_simp
    _ = (Fintype.card V : ℝ) ^ t *
          ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v)) := by rw [heq]
    _ = (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
        rw [← hpow]; field_simp

/-- Equality conditions for a clique-support minimizer `x` of `phi G t` (`2 ≤ t`) containing at
least one vertex with `t ≤ G.vertexCliqueNum v`: the support has size `≥ t`, `x` is uniform on its
support, and `G.vertexCliqueNum v = x.weights.support.card` on `x.weights.support`. -/
theorem ec1_and_ec2_of_isMinOn_of_isClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {x : Convexity.StdSimplex ℝ V}
    (hx : IsMinOn (phi G t) Set.univ x) (hcl : G.IsClique (x.weights.support : Set V))
    (hex : ∃ v ∈ x.weights.support, t ≤ G.vertexCliqueNum v) :
    t ≤ x.weights.support.card ∧
      (∀ v ∈ x.weights.support, x.weights v = (x.weights.support.card : ℝ)⁻¹) ∧
      (∀ v ∈ x.weights.support, G.vertexCliqueNum v = x.weights.support.card) := by
  have : Nonempty V := x.nonempty
  let S := x.weights.support
  have hphi0 : funcA G t x = funcB G t x :=
    sub_eq_zero.mp (phi_def G t x ▸ (isMinOn_phi_iff_eq_zero G t x).mp hx)
  have hkv : ∀ v ∈ S, S.card ≤ G.vertexCliqueNum v :=
    fun v hv ↦ (⟨hcl, rfl⟩ : G.IsNClique S.card S).le_vertexCliqueNum hv
  have hB_le := sum_cliqueFinset_prod_weights_le_of_isClique t hcl
  have hsplit : ∑ v ∈ S, x.weights v *
        (cliqueWeight t (G.vertexCliqueNum v) - cliqueWeight t S.card) =
      funcA G t x - cliqueWeight t S.card := by
    have hA_supp : funcA G t x = ∑ v ∈ S, x.weights v * cliqueWeight t (G.vertexCliqueNum v) := by
      rw [funcA_def, ← Finset.sum_subset (Finset.subset_univ S)
        fun v _ hv ↦ by rw [Finsupp.notMem_support_iff.mp hv, zero_mul]]
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← hA_supp, ← Finset.sum_mul,
      sum_support_weights, one_mul]
  have hdiff_nn : ∀ v ∈ S, 0 ≤ x.weights v *
      (cliqueWeight t (G.vertexCliqueNum v) - cliqueWeight t S.card) := fun v hv ↦
    mul_nonneg (x.weights_nonneg v) (sub_nonneg.mpr (cliqueWeight_mono t (hkv v hv)))
  have hsum_nn := Finset.sum_nonneg hdiff_nn
  have hsum_zero : ∑ v ∈ S, x.weights v *
      (cliqueWeight t (G.vertexCliqueNum v) - cliqueWeight t S.card) = 0 := by linarith
  have hB_eq : funcB G t x = cliqueWeight t S.card := by linarith
  have hcw_eq : ∀ v ∈ S, cliqueWeight t (G.vertexCliqueNum v) = cliqueWeight t S.card :=
    fun v hv ↦ sub_eq_zero.mp (((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp
      hsum_zero v hv)).resolve_left ((mem_support_iff_pos x v).mp hv).ne'))
  obtain ⟨v₀, hv₀, htv₀⟩ := hex
  have htk : t ≤ S.card := by
    by_contra! hlt
    have hpos := cliqueWeight_pos (by omega) htv₀
    rw [hcw_eq v₀ hv₀, cliqueWeight_eq_zero_of_lt hlt] at hpos; linarith
  refine ⟨htk, (sum_cliqueFinset_prod_weights_eq_iff_of_isClique hcl ht htk).mp hB_eq,
    fun v hv ↦ ((cliqueWeight_eq_iff_of_le ht (by omega) (hkv v hv)).mp (hcw_eq v hv).symm).symm⟩

private lemma phi_hunif_and_hmax [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    let a : V → ℝ := fun v ↦ cliqueWeight t (G.vertexCliqueNum v)
    let b : Finset V → ℝ := fun _ ↦ 1
    let U : Set V := {v : V | t ≤ G.vertexCliqueNum v}
    (∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      (y.weights.support : Set V) ⊆ U → G.IsClique (y.weights.support : Set V) →
      2 ≤ y.weights.support.card ∧
        ∀ v ∈ y.weights.support, y.weights v = (y.weights.support.card : ℝ)⁻¹) ∧
    (∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      (y.weights.support : Set V) ⊆ U → G.IsClique (y.weights.support : Set V) →
      ∀ w : V, w ∉ y.weights.support → ¬ ∀ v ∈ y.weights.support, G.Adj w v) := by
  have hphi : phi G t = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v))
      (fun _ ↦ 1) := funext (phi_eq_weightedPhi G t)
  refine ⟨fun y hy hyU hcl ↦ ?_, fun y hy hyU hcl w hw hall ↦ ?_⟩
  · obtain ⟨v₀, hv₀⟩ := y.support_weights_nonempty
    obtain ⟨htk, hunif, _⟩ := ec1_and_ec2_of_isMinOn_of_isClique G ht (hphi ▸ hy) hcl
      ⟨v₀, hv₀, hyU hv₀⟩
    exact ⟨ht.trans htk, hunif⟩
  · obtain ⟨v₀, hv₀⟩ := y.support_weights_nonempty
    obtain ⟨_, _, hec2⟩ := ec1_and_ec2_of_isMinOn_of_isClique G ht (hphi ▸ hy) hcl
      ⟨v₀, hv₀, hyU hv₀⟩
    have hins : G.IsNClique (y.weights.support.card + 1) (insert w y.weights.support) :=
      ⟨by rw [Finset.coe_insert, SimpleGraph.isClique_insert]; exact ⟨hcl, fun v hv _ ↦ hall v hv⟩,
        Finset.card_insert_of_notMem hw⟩
    have hle := hins.le_vertexCliqueNum (Finset.mem_insert_of_mem hv₀)
    have heq := hec2 v₀ hv₀; omega

/-- Any clique-support minimizer `z` of `phi G t` (`2 ≤ t`) whose support vertices satisfy
`t ≤ G.vertexCliqueNum v` has inclusion-minimal support among all minimizers of `phi G t`. -/
theorem minimalSupport_of_isMinOn_of_isClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {z : Convexity.StdSimplex ℝ V}
    (hcl : G.IsClique (z.weights.support : Set V))
    (hc : ∀ v ∈ z.weights.support, t ≤ G.vertexCliqueNum v)
    {z' : Convexity.StdSimplex ℝ V} (hz' : IsMinOn (phi G t) Set.univ z')
    (hsub : z'.weights.support ⊆ z.weights.support) :
    z'.weights.support = z.weights.support := by
  have hphi : phi G t = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v))
      (fun _ ↦ 1) := funext (phi_eq_weightedPhi G t)
  exact minimalSupport_of_isMinOn_weightedPhi_of_isClique G t _ _
    {v : V | t ≤ G.vertexCliqueNum v} (phi_hunif_and_hmax G ht).2
    (fun v hv ↦ hc v hv) hcl (hphi ▸ hz') hsub

/-- For any minimizer `z` of `phi G t` (`2 ≤ t`) whose support vertices satisfy
`t ≤ G.vertexCliqueNum v`, the induced subgraph on `z.weights.support` is complete multipartite
with equal weight `(ω_z)⁻¹` on every non-adjacency part. -/
theorem isCompleteMultipartite_induce_support_of_isMinOn [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) {z : Convexity.StdSimplex ℝ V}
    (hz : IsMinOn (phi G t) Set.univ z) (hc : ∀ v ∈ z.weights.support, t ≤ G.vertexCliqueNum v) :
    (G.induce (z.weights.support : Set V)).IsCompleteMultipartite ∧
      (z.weights.support.image (fun u ↦ z.weights.support.filter (fun v ↦ ¬ G.Adj u v))).card =
        (G.induce (z.weights.support : Set V)).cliqueNum ∧
      ∀ u ∈ z.weights.support,
        ∑ v ∈ z.weights.support.filter (fun v ↦ ¬ G.Adj u v), z.weights v =
          ((G.induce (z.weights.support : Set V)).cliqueNum : ℝ)⁻¹ := by
  have hphi : phi G t = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v))
      (fun _ ↦ 1) := funext (phi_eq_weightedPhi G t)
  obtain ⟨hunif, hmax⟩ := phi_hunif_and_hmax G ht
  exact isCompleteMultipartite_induce_support_of_isMinOn_weightedPhi G (by omega) _ _
    {v : V | t ≤ G.vertexCliqueNum v} hunif hmax (hphi ▸ hz) (fun v hv ↦ hc v hv)

/-- When `2 ≤ t`, `¬ G.CliqueFree t`, and equality holds in the generalized Zykov bound, every
vertex of `G` belongs to a clique of order at least `t` (`t ≤ G.vertexCliqueNum v`). -/
theorem vertexCliqueNum_ge_t_of_ourtheorem_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (hcf : ¬ G.CliqueFree t)
    (heq : (#(G.cliqueFinset t) : ℝ) =
      (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v)) :
    ∀ v : V, t ≤ G.vertexCliqueNum v := by
  classical
  let S : Set V := {v : V | t ≤ G.vertexCliqueNum v}
  have hcl_ne : (G.cliqueFinset t).Nonempty := by
    by_contra hemp
    exact hcf (SimpleGraph.cliqueFinset_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hemp))
  have hcl_pos : (0 : ℝ) < #(G.cliqueFinset t) := Nat.cast_pos.mpr hcl_ne.card_pos
  have hW_pos : 0 < ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) := by
    by_contra! hle
    have hnn := mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) (t - 1)) hle
    linarith
  have hind := ourtheorem_le (G.induce S) ht
  rw [card_cliqueFinset_induce_ge_t G t, sum_cliqueWeight_induce_ge_t G t, heq] at hind
  have hpow_le : (Fintype.card V : ℝ) ^ (t - 1) ≤ (Fintype.card S : ℝ) ^ (t - 1) :=
    le_of_mul_le_mul_right hind hW_pos
  have hcard_eq : Fintype.card S = Fintype.card V := by
    rcases (Fintype.card_subtype_le (· ∈ S)).eq_or_lt with h | hlt
    · exact h
    · linarith [pow_lt_pow_left₀ (a := (Fintype.card S : ℝ)) (b := (Fintype.card V : ℝ))
        (by exact_mod_cast hlt) (Nat.cast_nonneg _) (by omega : t - 1 ≠ 0)]
  have hfilt_eq : Finset.univ.filter (· ∈ S) = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (by simpa [Fintype.card_subtype] using hcard_eq.ge)
  intro v
  have hv : v ∈ Finset.univ.filter (· ∈ S) := hfilt_eq.symm ▸ Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2

/-- Under `2 ≤ t`, `¬ G.CliqueFree t`, and equality in the generalized Zykov bound, every
clique-support minimizer of `phi G t` has inclusion-minimal support. -/
theorem minimalSupport_of_isMinOn_of_isClique_of_ourtheorem_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (hcf : ¬ G.CliqueFree t)
    (heq : (#(G.cliqueFinset t) : ℝ) =
      (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v))
    {z : Convexity.StdSimplex ℝ V} (hcl : G.IsClique (z.weights.support : Set V))
    {z' : Convexity.StdSimplex ℝ V} (hz' : IsMinOn (phi G t) Set.univ z')
    (hsub : z'.weights.support ⊆ z.weights.support) :
    z'.weights.support = z.weights.support :=
  minimalSupport_of_isMinOn_of_isClique G ht hcl
    (fun v _ ↦ vertexCliqueNum_ge_t_of_ourtheorem_eq G ht hcf heq v) hz' hsub

/-- Under `2 ≤ t`, `¬ G.CliqueFree t`, and equality in the generalized Zykov bound, the support of
every minimizer of `phi G t` induces a complete multipartite subgraph with equal part weights. -/
theorem isCompleteMultipartite_induce_support_of_isMinOn_of_ourtheorem_eq [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hcf : ¬ G.CliqueFree t)
    (heq : (#(G.cliqueFinset t) : ℝ) =
      (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v))
    {z : Convexity.StdSimplex ℝ V} (hz : IsMinOn (phi G t) Set.univ z) :
    (G.induce (z.weights.support : Set V)).IsCompleteMultipartite ∧
      (z.weights.support.image (fun u ↦ z.weights.support.filter (fun v ↦ ¬ G.Adj u v))).card =
        (G.induce (z.weights.support : Set V)).cliqueNum ∧
      ∀ u ∈ z.weights.support,
        ∑ v ∈ z.weights.support.filter (fun v ↦ ¬ G.Adj u v), z.weights v =
          ((G.induce (z.weights.support : Set V)).cliqueNum : ℝ)⁻¹ :=
  isCompleteMultipartite_induce_support_of_isMinOn G ht hz
    (fun v _ ↦ vertexCliqueNum_ge_t_of_ourtheorem_eq G ht hcf heq v)

/-- **Equality Characterization for Generalized Zykov's Theorem**: for any finite graph `G` and
`2 ≤ t`, equality holds in the vertex-localized Zykov bound iff `G.CliqueFree t` or `G` is regular
complete multipartite. -/
theorem ourtheorem_eq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) =
        (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) ↔
      G.CliqueFree t ∨ IsRegularCompleteMultipartite G := by
  constructor
  · intro heq
    by_cases hcf : G.CliqueFree t
    · exact Or.inl hcf
    · right
      obtain ⟨K, hK⟩ : (G.cliqueFinset t).Nonempty := by_contra fun hemp ↦
        hcf (SimpleGraph.cliqueFinset_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hemp))
      obtain ⟨v₀, _⟩ := Finset.card_pos.mp
        (by rw [(SimpleGraph.mem_cliqueFinset_iff.mp hK).card_eq]; omega)
      have : Nonempty V := ⟨v₀⟩
      have hall := vertexCliqueNum_ge_t_of_ourtheorem_eq G ht hcf heq
      have hbary := (barycenter_isMinOn_phi_iff_ourtheorem_eq G ht).mpr heq
      have hphi : phi G t = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v))
          (fun _ ↦ 1) := funext (phi_eq_weightedPhi G t)
      obtain ⟨hunif, hmax⟩ := phi_hunif_and_hmax G ht
      exact isRegularCompleteMultipartite_of_barycenter_isMinOn_weightedPhi G (by omega) _ _
        (fun y hy hcl ↦ hunif y hy (fun v _ ↦ hall v) hcl)
        (fun y hy hcl ↦ hmax y hy (fun v _ ↦ hall v) hcl) (hphi ▸ hbary)
  · rintro (hcf | hreg)
    · have hempty : G.cliqueFinset t = ∅ := SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf
      have hcf' : G.CliqueFree ((t - 1) + 1) := by rwa [Nat.sub_add_cancel (by omega)]
      have hzero : ∀ v : V, cliqueWeight t (G.vertexCliqueNum v) = 0 := fun v ↦
        cliqueWeight_eq_zero_of_lt (Nat.lt_of_le_of_lt (vertexCliqueNum_le_of_cliqueFree hcf' v)
          (by omega))
      simp [hempty, hzero]
    · exact ourtheorem_eq_of_isRegularCompleteMultipartite G (by omega) hreg

/-- When `2 ≤ t` and `¬ G.CliqueFree t`, equality holds in the generalized Zykov bound iff `G` is
regular complete multipartite. -/
theorem ourtheorem_eq_iff_of_not_cliqueFree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (hcf : ¬ G.CliqueFree t) :
    (#(G.cliqueFinset t) : ℝ) =
        (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) ↔
      IsRegularCompleteMultipartite G :=
  (ourtheorem_eq_iff G ht).trans ⟨fun h ↦ h.resolve_left hcf, Or.inr⟩

private lemma cliqueFree_two_iff_eq_bot (G : SimpleGraph V) : G.CliqueFree 2 ↔ G = ⊥ := by
  classical
  refine ⟨fun hcf ↦ ?_, ?_⟩
  · ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
    refine hcf {u, v} ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair hadj.ne⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim
  · rintro rfl K ⟨hcl, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    exact hcl (by simp) (by simp) huv

/-- At `t = 2`, equality holds in the vertex-localized bound unconditionally iff `G` is regular
complete multipartite. -/
theorem ourtheorem_eq_iff_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (#(G.cliqueFinset 2) : ℝ) =
        (Fintype.card V : ℝ) * ∑ v : V, cliqueWeight 2 (G.vertexCliqueNum v) ↔
      IsRegularCompleteMultipartite G := by
  have h := ourtheorem_eq_iff G (le_refl 2)
  rw [show 2 - 1 = 1 from rfl, pow_one] at h
  refine h.trans ⟨?_, Or.inr⟩
  rintro (hcf | hreg)
  · obtain rfl := (cliqueFree_two_iff_eq_bot G).mp hcf
    exact (isRegularCompleteMultipartite_iff (⊥ : SimpleGraph V)).mpr
      ⟨SimpleGraph.IsCompleteMultipartite.bot, 0, fun v ↦ by simp⟩
  · exact hreg

/-- **Generalized Zykov's Theorem**: for any finite graph `G` and `2 ≤ t`, the number of
`t`-cliques is bounded by `n^(t - 1) * ∑ v, cliqueWeight t (G.vertexCliqueNum v)`, with equality
iff `G.CliqueFree t` or `G` is regular complete multipartite. -/
theorem ourtheorem [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤
        (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) ∧
      ((#(G.cliqueFinset t) : ℝ) =
          (Fintype.card V : ℝ) ^ (t - 1) * ∑ v : V, cliqueWeight t (G.vertexCliqueNum v) ↔
        G.CliqueFree t ∨ IsRegularCompleteMultipartite G) :=
  ⟨ourtheorem_le G ht, ourtheorem_eq_iff G ht⟩

end VertexLocalizedExtremal

/-! ### 2. Kirsch–Nir and Bradač / Malec–Tompkins Equality Characterizations -/

section KirschAndBradacExtremal

variable {V : Type*}

private lemma cliqueContainingNum_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Finset V) :
    cliqueContainingNum H (T.map e.toEquiv.toEmbedding) = cliqueContainingNum G T := by
  rw [cliqueContainingNum_def, cliqueContainingNum_def]; congr 1; ext k; constructor
  · rintro ⟨s, hs, hsub⟩
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ⟨?_, by simp [hs.card_eq]⟩,
      fun v hv ↦ Finset.mem_map.mpr ⟨e v, hsub (Finset.mem_map.mpr ⟨v, hv, rfl⟩),
        e.symm_apply_apply v⟩⟩
    rintro _ ha _ hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact e.symm.map_adj_iff.mpr (hs.isClique ha' hb' fun h ↦ hab (congrArg e.symm h))
  · rintro ⟨s, hs, hsub⟩
    refine ⟨s.map e.toEquiv.toEmbedding, ⟨?_, by simp [hs.card_eq]⟩, Finset.map_subset_map.mpr hsub⟩
    rintro _ ha _ hb hab
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact e.map_adj_iff.mpr (hs.isClique ha' hb' fun h ↦ hab (congrArg e h))

private lemma kirsch_weightedPhi_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (z : Convexity.StdSimplex ℝ V) :
    0 ≤ weightedPhi G t (fun _ ↦ 1) (fun T ↦ kirschWeight t (cliqueContainingNum G T)) z := by
  have : Nonempty V := z.nonempty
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
      have hmac := sum_cliqueFinset_prod_weights_le_of_isClique t hcl
      rw [sum_cliqueFinset_prod_weights_eq_of_isClique t hcl] at hmac
      exact hsum_le.trans ((mul_le_mul_of_nonneg_left hmac
        (kirschWeight_nonneg t S.card)).trans_eq
        (by rw [mul_comm]; exact cliqueWeight_mul_kirschWeight hk_pos htk))
    · change ∑ K ∈ S.powersetCard t, b K * ∏ v ∈ K, x.weights v ≤ 1
      rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]; norm_num
  have hx_nn : 0 ≤ weightedPhi G t a b x := by rw [weightedPhi_def, hAx]; linarith
  exact hx_nn.trans (isMinOn_iff.mp hx z (Set.mem_univ z))

private lemma isRegular_and_not_cliqueFree_iff [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    IsRegularCompleteMultipartite G ∧ ¬ G.CliqueFree t ↔
      ∃ r s : ℕ, t ≤ r ∧ 0 < s ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  classical
  constructor
  · rintro ⟨hreg, hcf⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨r, s, ⟨e⟩⟩ :=
      (isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph G).mp hreg
    refine ⟨r, s, ?_, (e v₀).2.pos, ⟨e⟩⟩
    by_contra! hlt
    have hcard : #(G.cliqueFinset t) = 0 := by
      rw [card_cliqueFinset_eq_of_iso e t, card_cliqueFinset_completeEquipartiteGraph,
        Nat.choose_eq_zero_of_lt hlt, zero_mul]
    exact hcf (SimpleGraph.cliqueFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard))
  · rintro ⟨r, s, htr, hs, ⟨e⟩⟩
    refine ⟨(isRegularCompleteMultipartite_iff_exists_iso_completeEquipartiteGraph G).mpr
      ⟨r, s, ⟨e⟩⟩, fun hcf ↦ ?_⟩
    have hpos : 0 < #(G.cliqueFinset t) := by
      rw [card_cliqueFinset_eq_of_iso e t, card_cliqueFinset_completeEquipartiteGraph]
      exact mul_pos (Nat.choose_pos htr) (pow_pos hs t)
    rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf, Finset.card_empty] at hpos; omega

/-- **Kirsch–Nir Equality Characterization (Regular Complete Multipartite Form)**: on a nonempty
finite graph with `2 ≤ t`, `∑_{T ∈ K_t(G)} kirschWeight t (α_G(T)) = n^t` iff `G` is regular
complete multipartite and not `t`-clique-free. -/
theorem kirsch_cliqueContainingNum_eq_iff_isRegularCompleteMultipartite [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) =
        (Fintype.card V : ℝ) ^ t ↔
      IsRegularCompleteMultipartite G ∧ ¬ G.CliqueFree t := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    have hcf : ¬ G.CliqueFree t := fun hcf ↦ by
      rw [SimpleGraph.cliqueFinset_eq_empty_iff.mpr hcf, Finset.sum_empty] at heq
      linarith [pow_pos hn_pos t]
    let a : V → ℝ := fun _ ↦ 1
    let b : Finset V → ℝ := fun T ↦ kirschWeight t (cliqueContainingNum G T)
    have hbary_zero : weightedPhi G t a b Convexity.StdSimplex.barycenter = 0 := by
      have hAy : weightedFuncA a Convexity.StdSimplex.barycenter = 1 := by
        simp [weightedFuncA_def, a]
      have hBy : weightedFuncB G t b Convexity.StdSimplex.barycenter = 1 := by
        rw [weightedFuncB_def, Finset.sum_congr rfl fun T hT ↦ ?_, ← Finset.sum_mul, heq,
          mul_inv_cancel₀ (pow_pos hn_pos t).ne']
        rw [Finset.prod_congr rfl fun v _ ↦ Convexity.StdSimplex.weights_barycenter_apply
          (K := ℝ) v, Finset.prod_const, (SimpleGraph.mem_cliqueFinset_iff.mp hT).card_eq, inv_pow]
      rw [weightedPhi_def, hAy, hBy, sub_self]
    have hbary_min : IsMinOn (weightedPhi G t a b) Set.univ Convexity.StdSimplex.barycenter :=
      fun z _ ↦ hbary_zero.symm ▸ kirsch_weightedPhi_nonneg G ht z
    have hlocal : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
        G.IsClique (y.weights.support : Set V) →
        t ≤ y.weights.support.card ∧
          (∀ v ∈ y.weights.support, y.weights v = (y.weights.support.card : ℝ)⁻¹) ∧
          (∀ T ∈ y.weights.support.powersetCard t,
            cliqueContainingNum G T = y.weights.support.card) := by
      intro y hy hcl
      let S := y.weights.support
      have hy0 : weightedPhi G t a b y = 0 := le_antisymm
        ((isMinOn_iff.mp hy _ (Set.mem_univ _)).trans_eq hbary_zero)
        (kirsch_weightedPhi_nonneg G ht y)
      have hBy1 : weightedFuncB G t b y = 1 := by
        have hAy : weightedFuncA a y = 1 := by simp [weightedFuncA_def, a, y.total_of_fintype]
        rw [weightedPhi_def, hAy] at hy0; linarith
      rw [weightedFuncB_eq_sum_powersetCard_of_isClique G t b hcl] at hBy1
      have htk : t ≤ S.card := by
        by_contra! hlt
        change ∑ K ∈ S.powersetCard t, b K * ∏ v ∈ K, y.weights v = 1 at hBy1
        rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty] at hBy1; norm_num at hBy1
      have hk_pos : 0 < S.card := by omega
      have hb_le : ∀ T ∈ S.powersetCard t, b T ≤ kirschWeight t S.card := fun T hT ↦
        kirschWeight_anti (by omega) htk
          (isNClique_le_cliqueContainingNum ⟨hcl, rfl⟩ (Finset.mem_powersetCard.mp hT).1)
      have hdiff_nn : ∀ T ∈ S.powersetCard t,
          0 ≤ (kirschWeight t S.card - b T) * ∏ v ∈ T, y.weights v := fun T hT ↦
        mul_nonneg (sub_nonneg.mpr (hb_le T hT)) (Finset.prod_nonneg fun v _ ↦ y.weights_nonneg v)
      have hsum_le1 : kirschWeight t S.card * ∑ T ∈ S.powersetCard t, ∏ v ∈ T, y.weights v ≤ 1 := by
        have hmac := sum_cliqueFinset_prod_weights_le_of_isClique t hcl
        rw [sum_cliqueFinset_prod_weights_eq_of_isClique t hcl] at hmac
        exact (mul_le_mul_of_nonneg_left hmac (kirschWeight_nonneg t S.card)).trans_eq
          (by rw [mul_comm]; exact cliqueWeight_mul_kirschWeight hk_pos htk)
      have hsum_ge1 : 1 ≤ kirschWeight t S.card *
          ∑ T ∈ S.powersetCard t, ∏ v ∈ T, y.weights v := by
        rw [← hBy1, Finset.mul_sum]
        exact Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right (hb_le T hT)
          (Finset.prod_nonneg fun v _ ↦ y.weights_nonneg v)
      have hmul1 : kirschWeight t S.card * ∑ T ∈ S.powersetCard t, ∏ v ∈ T, y.weights v = 1 :=
        le_antisymm hsum_le1 hsum_ge1
      have helem_eq : funcB G t y = cliqueWeight t S.card := by
        rw [sum_cliqueFinset_prod_weights_eq_of_isClique t hcl]
        refine mul_left_cancel₀ (kirschWeight_pos hk_pos htk).ne' (hmul1.trans ?_)
        rw [mul_comm]; exact (cliqueWeight_mul_kirschWeight hk_pos htk).symm
      have hunif_y := (sum_cliqueFinset_prod_weights_eq_iff_of_isClique hcl ht htk).mp helem_eq
      have hdiff_zero : ∑ T ∈ S.powersetCard t,
          (kirschWeight t S.card - b T) * ∏ v ∈ T, y.weights v = 0 := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
      refine ⟨htk, hunif_y, fun T hT ↦ ?_⟩
      have hprod_pos : 0 < ∏ v ∈ T, y.weights v := Finset.prod_pos fun v hv ↦
        (mem_support_iff_pos y v).mp ((Finset.mem_powersetCard.mp hT).1 hv)
      have hbT_eq : kirschWeight t S.card = b T := sub_eq_zero.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_zero T hT)).resolve_right
        hprod_pos.ne')
      exact ((kirschWeight_eq_iff_of_le ht htk (isNClique_le_cliqueContainingNum ⟨hcl, rfl⟩
        (Finset.mem_powersetCard.mp hT).1)).mp hbT_eq).symm
    refine ⟨isRegularCompleteMultipartite_of_barycenter_isMinOn_weightedPhi G (by omega) a b
      (fun y hy hcl ↦ ⟨ht.trans (hlocal y hy hcl).1, (hlocal y hy hcl).2.1⟩)
      (fun y hy hcl w hw hall ↦ ?_) hbary_min, hcf⟩
    obtain ⟨htk, _, hcc⟩ := hlocal y hy hcl
    obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp
      (by rw [Finset.card_powersetCard]; exact Nat.choose_pos htk)
    have hins : G.IsNClique (y.weights.support.card + 1) (insert w y.weights.support) :=
      ⟨by rw [Finset.coe_insert, SimpleGraph.isClique_insert]; exact ⟨hcl, fun v hv _ ↦ hall v hv⟩,
        Finset.card_insert_of_notMem hw⟩
    have hle := isNClique_le_cliqueContainingNum hins
      ((Finset.mem_powersetCard.mp hT₀).1.trans (Finset.subset_insert w _))
    have heq0 := hcc T₀ hT₀; omega
  · intro h
    obtain ⟨r, s, htr, hs, ⟨e⟩⟩ := (isRegular_and_not_cliqueFree_iff G t).mp h
    have hcardV : Fintype.card V = r * s := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e.toEquiv
    have hcl_card : #(G.cliqueFinset t) = Nat.choose r t * s ^ t := by
      rw [card_cliqueFinset_eq_of_iso e t, card_cliqueFinset_completeEquipartiteGraph]
    have hterm : ∀ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) =
        kirschWeight t r := fun T hT ↦ by
      have hmap : T.map e.toEquiv.toEmbedding ∈
          (SimpleGraph.completeEquipartiteGraph r s).cliqueFinset t := by
        rw [SimpleGraph.mem_cliqueFinset_iff] at hT ⊢
        refine ⟨?_, by rw [Finset.card_map, hT.card_eq]⟩
        rintro _ ha _ hb hab
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact e.map_adj_iff.mpr (hT.isClique ha' hb' fun h ↦ hab (congrArg e h))
      rw [← cliqueContainingNum_map_iso e T, cliqueContainingNum_completeEquipartiteGraph r hs hmap]
    have hch_ne : (Nat.choose r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htr).ne'
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcl_card, kirschWeight_def,
      hcardV]; push_cast; rw [mul_pow]; field_simp

/-- **Kirsch–Nir Equality Characterization**: on a nonempty finite graph with `2 ≤ t`,
`∑_{T ∈ K_t(G)} kirschWeight t (α_G(T)) = n^t` iff `G` is isomorphic to a balanced complete
multipartite graph `completeEquipartiteGraph r s` with `t ≤ r` and `0 < s`. -/
theorem kirsch_cliqueContainingNum_eq_iff [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ T ∈ G.cliqueFinset t, kirschWeight t (cliqueContainingNum G T) =
        (Fintype.card V : ℝ) ^ t ↔
      ∃ r s : ℕ, t ≤ r ∧ 0 < s ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) :=
  (kirsch_cliqueContainingNum_eq_iff_isRegularCompleteMultipartite G ht).trans
    (isRegular_and_not_cliqueFree_iff G t)

private lemma sum_edgeCliqueWeight_eq_kirsch_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) =
      (∑ T ∈ G.cliqueFinset 2, kirschWeight 2 (cliqueContainingNum G T)) / 2 := by
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_ ?_
  · intro e he; induction e with | _ u v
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
      edgeCliqueWeight_eq_kirschWeight_two (SimpleGraph.two_le_edgeCliqueNum_of_mem_edgeFinset he)]

/-- **Bradač / Malec–Tompkins Equality Characterization**: on a nonempty finite graph `G`,
`∑_{e ∈ E(G)} w(e)/(w(e) - 1) = n^2 / 2` iff `G` is regular complete multipartite and `G ≠ ⊥`. -/
theorem bradac_edgeCliqueNum_eq_iff [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) = (Fintype.card V : ℝ) ^ 2 / 2 ↔
      IsRegularCompleteMultipartite G ∧ G ≠ ⊥ := by
  classical
  rw [sum_edgeCliqueWeight_eq_kirsch_two G, div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0),
    kirsch_cliqueContainingNum_eq_iff_isRegularCompleteMultipartite G (le_refl 2),
    not_iff_not.mpr (cliqueFree_two_iff_eq_bot G)]

/-- **Bradač / Malec–Tompkins Equality Characterization (Equipartite Form)**: on a nonempty finite
graph `G`, `∑_{e ∈ E(G)} w(e)/(w(e) - 1) = n^2 / 2` iff `G` is isomorphic to
`completeEquipartiteGraph r s` for some `2 ≤ r` and `0 < s`. -/
theorem bradac_edgeCliqueNum_eq_iff_completeEquipartiteGraph [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeCliqueWeight (G.edgeCliqueNum e) = (Fintype.card V : ℝ) ^ 2 / 2 ↔
      ∃ r s : ℕ, 2 ≤ r ∧ 0 < s ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r s) := by
  classical
  rw [sum_edgeCliqueWeight_eq_kirsch_two G, div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0),
    kirsch_cliqueContainingNum_eq_iff G (le_refl 2)]

end KirschAndBradacExtremal

end Papers.arxiv_2512_02958
