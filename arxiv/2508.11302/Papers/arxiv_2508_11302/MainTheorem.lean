module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_11302.Defs
public import Papers.arxiv_2508_11302.FFactor

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning Path-Cycle Systems in Regular Graphs ($r \ge 4$)

This module formalizes the $f$-factor bridge and the discharging proof of the main results for
$r \ge 4$ from Yoshimi Egawa, Mikio Kano, and Kenta Ozeki, *Spanning path-cycle systems with given
end-vertices in regular graphs (full version)* (`arXiv:2508.11302v1`), in Lean with standard
Lean axioms, together with concrete non-vacuity and strict-extension witnesses:

1. **$f$-Factor equivalence** (`hasSpanningPathCycleSystem_iff_hasFFactor`): on a finite graph `G`,
   a spanning path-cycle system with respect to `W` exists if and only if `G` admits a
   `pathCycleDegree W`-factor.
2. **Neighborhood-intersection theorem for $r \ge 4$**
   (`hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one`): every finite $K_{1, r}$-free
   $r$-edge-connected $r$-regular graph ($r \ge 4$) has a spanning path-cycle system with respect
   to any even-cardinality set `W` satisfying `∀ v, (G.neighborSet v ∩ W).ncard ≤ 1`, proved via
   minimal-`|T|` Tutte violator reduction and rational edge-discharging.
3. **Distance-$3$ main theorem for $r \ge 4$**
   (`hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`): immediate consequence under pairwise
   extended distance at least `3` on `W`.
4. **Concrete witnesses** (`exists_witness_theorem_five`, `exists_witness_theorem_six_not_five`):
   $C_{12}^{(1, 2)}$ on `ZMod 12` with `W = {0, 6}` witnessing all hypotheses of the distance-$3$
   theorem, and $K_4 \square K_2$ on `Fin 4 × Fin 2` with `W = {(0, 0), (0, 1)}` witnessing that
   the neighborhood-intersection condition strictly generalizes pairwise distance at least `3`.

## Main declarations

- `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_iff_hasFFactor`
- `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one`
- `Papers.arxiv_2508_11302.hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`
- `Papers.arxiv_2508_11302.exists_witness_theorem_five`
- `Papers.arxiv_2508_11302.exists_witness_theorem_six_not_five`

## Source correspondence

- Section 1 (lines 96–111, main statements for $r \ge 4$ and non-equivalence remark) and Section 2
  (lines 141–146 and 176–393, $f$-factor reformulation and discharging proof).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

open Function SimpleGraph
open scoped BigOperators

/-! ### 1. Spanning Path-Cycle Systems via $f$-Factors -/

/-- On a finite vertex type, a simple graph `G` has a spanning path-cycle system with respect to
`W` if and only if `G` has a `pathCycleDegree W`-factor. -/
theorem hasSpanningPathCycleSystem_iff_hasFFactor {V : Type*} [Finite V]
    (G : SimpleGraph V) (W : Set V) :
    HasSpanningPathCycleSystem G W ↔
      G.HasGFFactor (pathCycleDegree W) (pathCycleDegree W) := by
  rw [hasSpanningPathCycleSystem_iff_exists_degree_subgraph, SimpleGraph.hasGFFactor_iff]
  simp only [SimpleGraph.isGFFactor_iff]
  exact ⟨fun ⟨F, hFG, hdeg⟩ ↦ ⟨F, hFG, fun v ↦ ⟨(hdeg v).ge, (hdeg v).le⟩⟩,
    fun ⟨F, hFG, hdeg⟩ ↦ ⟨F, hFG, fun v ↦ le_antisymm (hdeg v).2 (hdeg v).1⟩⟩

/-! ### 2. Private Helpers for Section 2 Discharging Proof -/

private theorem fSum_pathCycleDegree_univ {V : Type*} [Finite V] (W : Set V) :
    fSum (pathCycleDegree W) Set.univ = W.ncard + 2 * Wᶜ.ncard := by
  classical
  have h1 : fSum (pathCycleDegree W) W = W.ncard := by
    have hle1 : 1 * W.ncard ≤ fSum (pathCycleDegree W) W :=
      ncard_mul_le_fSum fun x hx ↦ by rw [pathCycleDegree_of_mem hx]
    have hle2 : fSum (pathCycleDegree W) W ≤ 1 * W.ncard :=
      fSum_le_ncard_mul fun x hx ↦ by rw [pathCycleDegree_of_mem hx]
    omega
  have h2 : fSum (pathCycleDegree W) Wᶜ = 2 * Wᶜ.ncard := by
    have hle1 : 2 * Wᶜ.ncard ≤ fSum (pathCycleDegree W) Wᶜ :=
      ncard_mul_le_fSum fun x hx ↦ by rw [pathCycleDegree_of_notMem hx]
    have hle2 : fSum (pathCycleDegree W) Wᶜ ≤ 2 * Wᶜ.ncard :=
      fSum_le_ncard_mul fun x hx ↦ by rw [pathCycleDegree_of_notMem hx]
    omega
  rw [← Set.union_compl_self W, fSum_union_disjoint _ disjoint_compl_right, h1, h2]

private theorem even_fSum_pathCycleDegree_univ {V : Type*} [Finite V] {W : Set V}
    (hW : Even W.ncard) : Even (fSum (pathCycleDegree W) Set.univ) := by
  rw [fSum_pathCycleDegree_univ]; obtain ⟨k, hk⟩ := hW; exact ⟨k + Wᶜ.ncard, by omega⟩

private theorem tutteDeficiency_empty_empty_eq_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 1 ≤ r) (hconn : G.IsEdgeConnected r) {W : Set V} (hW : Even W.ncard) :
    tutteDeficiency G (pathCycleDegree W) ∅ ∅ = 0 := by
  have hpre : G.Preconnected := by
    have h := isEdgeConnected_iff.mp hconn (s := ∅) (by simp; omega)
    rwa [deleteEdges_empty] at h
  have hemp : {D : ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).coe.ConnectedComponent |
      IsFOddComponent G (pathCycleDegree W) ∅ D} = ∅ := by
    ext D; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hodd; obtain ⟨u₀, hu₀⟩ := D.nonempty_supp
    have hsupp : Subtype.val '' D.supp = Set.univ := by
      ext v; simp only [Set.mem_image, Set.mem_univ, iff_true]
      let vv : ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).verts := ⟨v, ⟨Set.mem_univ v, by simp⟩⟩
      refine ⟨vv, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hu₀ ⊢
      obtain ⟨p⟩ := hpre v u₀.1
      have hreach : ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).coe.Reachable vv u₀ := by
        have hwalk : ∀ {a b : V}, G.Walk a b →
            ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).coe.Reachable
              ⟨a, ⟨Set.mem_univ a, by simp⟩⟩ ⟨b, ⟨Set.mem_univ b, by simp⟩⟩ := by
          intro a b q; induction q with
          | nil => exact Reachable.refl _
          | @cons a b _ hab _ ih =>
            have hadj : ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).coe.Adj
                ⟨a, ⟨Set.mem_univ a, by simp⟩⟩ ⟨b, ⟨Set.mem_univ b, by simp⟩⟩ := by
              change ((⊤ : G.Subgraph).deleteVerts (∅ ∪ ∅)).Adj a b
              rw [Subgraph.deleteVerts_adj]; exact ⟨by simp, by simp, by simp, by simp, hab⟩
            exact hadj.reachable.trans ih
        exact hwalk p
      exact (ConnectedComponent.sound hreach).trans hu₀
    rw [isFOddComponent_iff, hsupp, edgeCountBetween_empty_right, add_zero] at hodd
    obtain ⟨m₁, hm₁⟩ := even_fSum_pathCycleDegree_univ hW
    obtain ⟨m₂, hm₂⟩ := hodd; omega
  rw [tutteDeficiency_empty_empty, oddFComponentsCard_def, hemp, Set.ncard_empty]; rfl

private theorem oddFComponentsCard_le_ncard_union {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hr : 1 ≤ r) (hconn : G.IsEdgeConnected r)
    (hreg : G.IsRegularOfDegree r) (f : V → ℕ) {S T : Set V} (hne : (S ∪ T).Nonempty) :
    oddFComponentsCard G f S T ≤ (S ∪ T).ncard := by
  classical
  let U := S ∪ T
  let GST := ((⊤ : G.Subgraph).deleteVerts U).coe
  have : Finite GST.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GST.ConnectedComponent := Fintype.ofFinite _
  let OddSet := {D : GST.ConnectedComponent | IsFOddComponent G f T D}
  have h1 : OddSet.toFinset.card * r ≤
      ∑ D ∈ OddSet.toFinset, edgeCountBetween G (Subtype.val '' D.supp) U :=
    Finset.card_nsmul_le_sum OddSet.toFinset _ r fun D _ ↦
      le_edgeCountBetween_image_supp_of_isEdgeConnected hconn hne D
  have h2 : (∑ D ∈ OddSet.toFinset, edgeCountBetween G (Subtype.val '' D.supp) U) ≤
      ∑ D : GST.ConnectedComponent, edgeCountBetween G (Subtype.val '' D.supp) U :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h3 : (∑ D : GST.ConnectedComponent, edgeCountBetween G (Subtype.val '' D.supp) U) =
      edgeCountBetween G U Uᶜ := by
    rw [← finsum_eq_sum_of_fintype,
      ← edgeCountBetween_iUnion_left G (pairwise_disjoint_image_supp G U)
        (fun D ↦ disjoint_image_supp D),
      iUnion_image_supp_eq_compl, edgeCountBetween_comm]
  have h4 : edgeCountBetween G U Uᶜ ≤ U.ncard * r := by
    have hfinU : U.Finite := Set.toFinite U
    rw [edgeCountBetween_eq_sum_ncard G disjoint_compl_right]
    conv_lhs => rw [← hfinU.coe_toFinset]
    rw [finsum_mem_coe_finset, Set.ncard_eq_toFinset_card U hfinU]
    exact Finset.sum_le_card_nsmul hfinU.toFinset _ r fun u _ ↦
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans_eq
        (by rw [G.ncard_neighborSet, hreg.degree_eq])
  have hle : oddFComponentsCard G f S T * r ≤ U.ncard * r := by
    rw [oddFComponentsCard_def, Set.ncard_eq_toFinset_card']
    exact (h1.trans h2).trans (h3.symm ▸ h4)
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private theorem degSumDelete_empty_left_regular {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (T : Set V) :
    degSumDelete G ∅ T = r * T.ncard := by
  classical
  have hfinT : T.Finite := Set.toFinite T
  rw [degSumDelete_empty_left]
  conv_lhs => rw [← hfinT.coe_toFinset]
  rw [finsum_mem_coe_finset, Set.ncard_eq_toFinset_card T hfinT]
  have hconst : ∀ y ∈ hfinT.toFinset, (G.neighborSet y).ncard = r := fun y _ ↦ by
    rw [G.ncard_neighborSet, hreg.degree_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem rat_discharging_basic_ineq {r : ℕ} (hr : 4 ≤ r) :
    0 ≤ 1 / (r : ℚ) ∧ 1 / (r : ℚ) ≤ (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1)) ∧
      (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1)) ≤ ((r : ℚ) - 1) / (r : ℚ) := by
  have hr4 : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr_pos : 0 < (r : ℚ) := by linarith
  have hr1_pos : 0 < (r : ℚ) - 1 := by linarith
  have hprod_pos : 0 < (r : ℚ) * ((r : ℚ) - 1) := mul_pos hr_pos hr1_pos
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hr_pos hprod_pos]; nlinarith
  · rw [div_le_div_iff₀ hprod_pos hr_pos]; nlinarith

private theorem rat_claim_three_bound {r kT kU : ℕ} (hr : 4 ≤ r) (hkT : kT ≤ r - 1)
    (hsum : kT + kU ≤ r) :
    0 ≤ 2 - ((2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1))) * (kT : ℚ) -
      (1 / (r : ℚ)) * (kU : ℚ) := by
  let a : ℚ := 1 / (r : ℚ)
  let b : ℚ := (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1))
  obtain ⟨ha0, hab, -⟩ := rat_discharging_basic_ineq hr
  have hr4 : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hr_ne : (r : ℚ) ≠ 0 := by linarith
  have hr1_ne : (r : ℚ) - 1 ≠ 0 := by linarith
  have hkT_q : (kT : ℚ) ≤ (r : ℚ) - 1 := by
    have h1 : kT + 1 ≤ r := by omega
    have hq : ((kT : ℚ) + 1) ≤ (r : ℚ) := by exact_mod_cast h1
    linarith
  have hkU_q : (kU : ℚ) ≤ (r : ℚ) - (kT : ℚ) := by
    have hq : (kT : ℚ) + (kU : ℚ) ≤ (r : ℚ) := by exact_mod_cast hsum
    linarith
  have h1 : a * (kU : ℚ) ≤ a * ((r : ℚ) - (kT : ℚ)) := mul_le_mul_of_nonneg_left hkU_q ha0
  have h2 : (b - a) * (kT : ℚ) ≤ (b - a) * ((r : ℚ) - 1) :=
    mul_le_mul_of_nonneg_left hkT_q (sub_nonneg.mpr hab)
  have hid : (b - a) * ((r : ℚ) - 1) + a * (r : ℚ) = 2 := by dsimp [a, b]; field_simp; ring
  change 0 ≤ 2 - b * (kT : ℚ) - a * (kU : ℚ); linarith

private theorem rat_claim_four_bound {r d₀ n₁ n₂ nU : ℕ} (hr : 4 ≤ r)
    (hpart : d₀ + n₁ + n₂ + nU = r) (hn₁ : n₁ ≤ 1) :
    (2 : ℚ) ≤ (d₀ : ℚ) + (1 / (r : ℚ)) * (n₁ : ℚ) +
      ((2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1))) * (n₂ : ℚ) +
      (((r : ℚ) - 1) / (r : ℚ)) * (nU : ℚ) := by
  let a : ℚ := 1 / (r : ℚ)
  let b : ℚ := (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1))
  let c : ℚ := ((r : ℚ) - 1) / (r : ℚ)
  change (2 : ℚ) ≤ (d₀ : ℚ) + a * (n₁ : ℚ) + b * (n₂ : ℚ) + c * (nU : ℚ)
  obtain ⟨ha0, hab, hbc⟩ := rat_discharging_basic_ineq hr
  have hb0 : 0 ≤ b := ha0.trans hab
  have hc0 : 0 ≤ c := hb0.trans hbc
  by_cases hd2 : 2 ≤ d₀
  · have hd_q : (2 : ℚ) ≤ (d₀ : ℚ) := by exact_mod_cast hd2
    have hpos1 : 0 ≤ a * (n₁ : ℚ) := mul_nonneg ha0 (Nat.cast_nonneg _)
    have hpos2 : 0 ≤ b * (n₂ : ℚ) := mul_nonneg hb0 (Nat.cast_nonneg _)
    have hpos3 : 0 ≤ c * (nU : ℚ) := mul_nonneg hc0 (Nat.cast_nonneg _)
    linarith
  · have hr4 : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    have hr_pos : 0 < (r : ℚ) := by linarith
    have hr1_pos : 0 < (r : ℚ) - 1 := by linarith
    have hprod_pos : 0 < (r : ℚ) * ((r : ℚ) - 1) := mul_pos hr_pos hr1_pos
    have hbnU : b * (nU : ℚ) ≤ c * (nU : ℚ) := mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg _)
    have hn₁_q : (n₁ : ℚ) ≤ 1 := by exact_mod_cast hn₁
    have hsub : (b - a) * (n₁ : ℚ) ≤ (b - a) * 1 :=
      mul_le_mul_of_nonneg_left hn₁_q (sub_nonneg.mpr hab)
    interval_cases d₀
    · have hpart_q : (n₁ : ℚ) + (n₂ : ℚ) + (nU : ℚ) = (r : ℚ) := by
        rw [zero_add] at hpart; exact_mod_cast hpart
      have hb_eq : b * ((n₁ : ℚ) + (n₂ : ℚ) + (nU : ℚ)) = b * (r : ℚ) := by rw [hpart_q]
      have hbase : b * ((r : ℚ) - 1) + a = 2 := by
        dsimp [a, b]; field_simp [hr_pos.ne', hr1_pos.ne']; ring
      push_cast; linarith
    · have hpart_q : 1 + (n₁ : ℚ) + (n₂ : ℚ) + (nU : ℚ) = (r : ℚ) := by exact_mod_cast hpart
      have hb_eq : b * ((n₁ : ℚ) + (n₂ : ℚ) + (nU : ℚ)) = b * ((r : ℚ) - 1) := by
        congr 1; linarith
      have hbase : 2 ≤ 1 + b * ((r : ℚ) - 2) + a := by
        dsimp [a, b]
        rw [show (1 : ℚ) + (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1)) * ((r : ℚ) - 2) +
          1 / (r : ℚ) = (3 * (r : ℚ) ^ 2 - 5 * (r : ℚ) + 1) / ((r : ℚ) * ((r : ℚ) - 1)) by
            field_simp [hr_pos.ne', hr1_pos.ne']; ring]
        rw [le_div_iff₀ hprod_pos]; nlinarith
      push_cast; linarith

/-! ### 3. Neighborhood-Intersection Theorem and Distance-$3$ Theorem ($r \ge 4$) -/

/-- Every finite $K_{1, r}$-free $r$-edge-connected $r$-regular graph ($r \ge 4$) has a spanning
path-cycle system with respect to any vertex subset `W` of even cardinality satisfying
`∀ v, (G.neighborSet v ∩ W).ncard ≤ 1`. -/
theorem hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hr : 4 ≤ r)
    (hfree : IsStarFree G r) (hconn : G.IsEdgeConnected r) (hreg : G.IsRegularOfDegree r)
    {W : Set V} (hW : Even W.ncard)
    (hneib : ∀ v : V, (G.neighborSet v ∩ W).ncard ≤ 1) :
    HasSpanningPathCycleSystem G W := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [hasSpanningPathCycleSystem_iff_hasFFactor]
  let f := pathCycleDegree W
  by_contra hno
  have hex_viol : ∃ k : ℕ, ∃ S T : Set V,
      Disjoint S T ∧ tutteDeficiency G f S T < 0 ∧ T.ncard = k := by
    rw [hasFFactor_iff_forall_disjoint_tutteDeficiency_nonneg] at hno
    push Not at hno; obtain ⟨S, T, hST, hlt⟩ := hno
    exact ⟨T.ncard, S, T, hST, hlt, rfl⟩
  obtain ⟨S, T, hST, hdef_lt, hT_min_eq⟩ := Nat.find_spec hex_viol
  have hT_min : ∀ {S' T' : Set V}, Disjoint S' T' → tutteDeficiency G f S' T' < 0 →
      T.ncard ≤ T'.ncard := fun {S' T'} hST' hlt' ↦ by
    rw [hT_min_eq]; exact Nat.find_min' hex_viol ⟨S', T', hST', hlt', rfl⟩
  have hdeg_r : ∀ v : V, (G.neighborSet v).ncard = r := fun v ↦ by
    rw [G.ncard_neighborSet, hreg.degree_eq]
  have h00 : tutteDeficiency G f ∅ ∅ = 0 :=
    tutteDeficiency_empty_empty_eq_zero (by omega) hconn hW
  have hST_ne : (S ∪ T).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro hemp
    rw [Set.union_empty_iff] at hemp; rcases hemp with ⟨rfl, rfl⟩; omega
  -- Claim 1: T.Nonempty and S.Nonempty
  have hT_ne : T.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    have hq : oddFComponentsCard G f S ∅ ≤ S.ncard := by
      simpa using oddFComponentsCard_le_ncard_union (by omega) hconn hreg f hST_ne
    have hfS : S.ncard ≤ fSum f S := by
      simpa using ncard_mul_le_fSum (X := S) fun x _ ↦ one_le_pathCycleDegree W x
    rw [tutteDeficiency_def, degSumDelete_empty_right, fSum_empty] at hdef_lt; omega
  have hS_ne : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; rintro rfl
    have hq : oddFComponentsCard G f ∅ T ≤ T.ncard := by
      simpa using oddFComponentsCard_le_ncard_union (by omega) hconn hreg f hST_ne
    have hfT : fSum f T ≤ 2 * T.ncard := fSum_le_ncard_mul fun x _ ↦ pathCycleDegree_le_two W x
    have hdegT : degSumDelete G ∅ T = r * T.ncard := degSumDelete_empty_left_regular hreg T
    have hrT : 3 * T.ncard ≤ r * T.ncard := Nat.mul_le_mul_right _ (by omega)
    rw [tutteDeficiency_def, fSum_empty, hdegT] at hdef_lt; omega
  -- Claim 2: T is an independent set in G
  have hIndepT : G.IsIndepSet T := by
    intro y hyT y' hy'T _ hadj
    have hpos : 1 ≤ (G.neighborSet y' ∩ T).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hadj.symm, hyT⟩
    have hfy' : f y' ≤ 2 := pathCycleDegree_le_two W y'
    have hstep := tutteDeficiency_sdiff_singleton_right_le G f hST hy'T
    obtain ⟨m, hm⟩ := even_fSum_pathCycleDegree_univ hW
    have hmod1 : tutteDeficiency G f S T % 2 = (fSum f Set.univ : ℤ) % 2 :=
      tutteDeficiency_modEq_two G f hST
    have hmod2 : tutteDeficiency G f S (T \ {y'}) % 2 = (fSum f Set.univ : ℤ) % 2 :=
      tutteDeficiency_modEq_two G f (hST.mono_right Set.sdiff_subset)
    have hlt' : tutteDeficiency G f S (T \ {y'}) < 0 := by omega
    have hmin' := hT_min (hST.mono_right Set.sdiff_subset) hlt'
    have hcard_sdiff := Set.ncard_sdiff_singleton_add_one hy'T (Set.toFinite T); omega
  -- Discharging setup
  let S₁ : Set V := S ∩ W
  let S₂ : Set V := S \ W
  have hS12_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hS12_union : S₁ ∪ S₂ = S := Set.inter_union_sdiff S W
  let GST := ((⊤ : G.Subgraph).deleteVerts (S ∪ T)).coe
  have : Finite GST.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GST.ConnectedComponent := Fintype.ofFinite _
  let OddComp := {D : GST.ConnectedComponent | IsFOddComponent G f T D}
  have : Fintype OddComp := Fintype.ofFinite _
  let U : Set V := ⋃ d : OddComp, Subtype.val '' d.1.supp
  have hU_disj_ST : Disjoint U (S ∪ T) := by
    rw [Set.disjoint_iUnion_left]; exact fun d ↦ disjoint_image_supp d.1
  have hSU : Disjoint S U := (hU_disj_ST.mono_right Set.subset_union_left).symm
  have hTU : Disjoint T U := (hU_disj_ST.mono_right Set.subset_union_right).symm
  have hS₁T : Disjoint S₁ T := hST.mono_left Set.inter_subset_left
  have hS₂T : Disjoint S₂ T := hST.mono_left Set.sdiff_subset
  have hS₁U : Disjoint S₁ U := hSU.mono_left Set.inter_subset_left
  have hS₂U : Disjoint S₂ U := hSU.mono_left Set.sdiff_subset
  have hpw_odd : Pairwise (Disjoint on fun d : OddComp ↦ Subtype.val '' d.1.supp) :=
    fun d₁ d₂ hne ↦ pairwise_disjoint_image_supp G (S ∪ T) (fun h ↦ hne (Subtype.ext h))
  let a : ℚ := 1 / (r : ℚ)
  let b : ℚ := (2 * (r : ℚ) - 1) / ((r : ℚ) * ((r : ℚ) - 1))
  let c : ℚ := ((r : ℚ) - 1) / (r : ℚ)
  let φS₁ : V → ℚ := fun x ↦
    1 - a * (((G.neighborSet x ∩ T).ncard : ℚ) + ((G.neighborSet x ∩ U).ncard : ℚ))
  let φS₂ : V → ℚ := fun x ↦
    2 - b * ((G.neighborSet x ∩ T).ncard : ℚ) - a * ((G.neighborSet x ∩ U).ncard : ℚ)
  let φT : V → ℚ := fun y ↦
    ((G.neighborSet y \ (S ∪ U)).ncard : ℚ) + a * ((G.neighborSet y ∩ S₁).ncard : ℚ) +
      b * ((G.neighborSet y ∩ S₂).ncard : ℚ) + c * ((G.neighborSet y ∩ U).ncard : ℚ)
  let φD : OddComp → ℚ := fun d ↦
    a * (edgeCountBetween G (Subtype.val '' d.1.supp) S : ℚ) -
      c * (edgeCountBetween G (Subtype.val '' d.1.supp) T : ℚ)
  -- Claim 3a: φS₁ x ≥ 0 for x ∈ S₁
  have hclaim3a : ∀ x ∈ S₁.toFinset, 0 ≤ φS₁ x := fun x _ ↦ by
    have hsum_le : (G.neighborSet x ∩ T).ncard + (G.neighborSet x ∩ U).ncard ≤ r := by
      have hd : Disjoint (G.neighborSet x ∩ T) (G.neighborSet x ∩ U) :=
        hTU.mono Set.inter_subset_right Set.inter_subset_right
      rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), ← hdeg_r x]
      exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        (Set.toFinite _)
    have hr_pos : 0 < (r : ℚ) := Nat.cast_pos.mpr (by omega)
    have hq : ((G.neighborSet x ∩ T).ncard : ℚ) + ((G.neighborSet x ∩ U).ncard : ℚ) ≤ (r : ℚ) := by
      exact_mod_cast hsum_le
    have hmul : a * (((G.neighborSet x ∩ T).ncard : ℚ) + ((G.neighborSet x ∩ U).ncard : ℚ)) ≤
        a * (r : ℚ) := mul_le_mul_of_nonneg_left hq (rat_discharging_basic_ineq hr).1
    have har : a * (r : ℚ) = 1 := by dsimp [a]; field_simp [hr_pos.ne']
    dsimp only [φS₁]; linarith
  -- Claim 3b: φS₂ x ≥ 0 for x ∈ S₂
  have hclaim3b : ∀ x ∈ S₂.toFinset, 0 ≤ φS₂ x := fun x _ ↦ by
    have hsum_le : (G.neighborSet x ∩ T).ncard + (G.neighborSet x ∩ U).ncard ≤ r := by
      have hd : Disjoint (G.neighborSet x ∩ T) (G.neighborSet x ∩ U) :=
        hTU.mono Set.inter_subset_right Set.inter_subset_right
      rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), ← hdeg_r x]
      exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        (Set.toFinite _)
    have hkT_lt : (G.neighborSet x ∩ T).ncard ≤ r - 1 := by
      have hle_r : (G.neighborSet x ∩ T).ncard ≤ r := by
        rw [← hdeg_r x]; exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      by_contra! hgt
      have heq_r : (G.neighborSet x ∩ T).ncard = r := by omega
      have hsub_T : G.neighborSet x ⊆ T := by
        have heq_set := Set.eq_of_subset_of_ncard_le
          (Set.inter_subset_left : G.neighborSet x ∩ T ⊆ G.neighborSet x)
          (by rw [heq_r, hdeg_r x]) (Set.toFinite _)
        exact fun z hz ↦ (heq_set ▸ hz).2
      let s := (G.neighborSet x).toFinset
      have hs_card : r ≤ s.card := by rw [← Set.ncard_eq_toFinset_card', hdeg_r x]
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hfree.exists_adj_of_subset_neighborSet (by omega)
        (by dsimp [s]; rw [Set.coe_toFinset]) hs_card
      exact hIndepT (hsub_T (Set.mem_toFinset.mp hu)) (hsub_T (Set.mem_toFinset.mp hv)) huv hadj
    exact rat_claim_three_bound hr hkT_lt hsum_le
  -- Claim 4: φT y ≥ 2 for y ∈ T
  have hclaim4 : ∀ y ∈ T.toFinset, (2 : ℚ) ≤ φT y := fun y _ ↦ by
    have hn₁ : (G.neighborSet y ∩ S₁).ncard ≤ 1 :=
      (Set.ncard_le_ncard (Set.inter_subset_inter_right _ Set.inter_subset_right)
        (Set.toFinite _)).trans (hneib y)
    have hpart : (G.neighborSet y \ (S ∪ U)).ncard + (G.neighborSet y ∩ S₁).ncard +
        (G.neighborSet y ∩ S₂).ncard + (G.neighborSet y ∩ U).ncard = r := by
      let A₀ := G.neighborSet y \ (S ∪ U)
      let A₁ := G.neighborSet y ∩ S₁
      let A₂ := G.neighborSet y ∩ S₂
      let A₃ := G.neighborSet y ∩ U
      have hd12 : Disjoint A₁ A₂ := hS12_disj.mono Set.inter_subset_right Set.inter_subset_right
      have hd123 : Disjoint (A₁ ∪ A₂) A₃ := by
        rw [← Set.inter_union_distrib_left, hS12_union]
        exact hSU.mono Set.inter_subset_right Set.inter_subset_right
      have hd0 : Disjoint A₀ ((A₁ ∪ A₂) ∪ A₃) := by
        rw [← Set.inter_union_distrib_left, hS12_union, ← Set.inter_union_distrib_left]
        exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
      have hunion : A₀ ∪ ((A₁ ∪ A₂) ∪ A₃) = G.neighborSet y := by
        rw [← Set.inter_union_distrib_left, hS12_union, ← Set.inter_union_distrib_left,
          Set.sdiff_union_inter]
      have hc := hdeg_r y
      rw [← hunion, Set.ncard_union_eq hd0 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd123 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _)] at hc
      dsimp only [A₀, A₁, A₂, A₃] at hc; omega
    exact rat_claim_four_bound hr hpart hn₁
  -- Claim 5: φD d ≥ 1 - e(V(d), T) for d : OddComp
  have hclaim5 : ∀ d : OddComp,
      1 - (edgeCountBetween G (Subtype.val '' d.1.supp) T : ℚ) ≤ φD d := fun d ↦ by
    let eS := edgeCountBetween G (Subtype.val '' d.1.supp) S
    let eT := edgeCountBetween G (Subtype.val '' d.1.supp) T
    have hsum_r : r ≤ eS + eT := by
      rw [← edgeCountBetween_union_right G hST (disjoint_image_supp d.1)]
      exact le_edgeCountBetween_image_supp_of_isEdgeConnected hconn hST_ne d.1
    have hr_pos : 0 < (r : ℚ) := Nat.cast_pos.mpr (by omega)
    have hid : φD d = ((eS : ℚ) + (eT : ℚ)) / (r : ℚ) - (eT : ℚ) := by
      change a * (eS : ℚ) - c * (eT : ℚ) = ((eS : ℚ) + (eT : ℚ)) / (r : ℚ) - (eT : ℚ)
      dsimp [a, c]; field_simp [hr_pos.ne']; ring
    have hdiv : 1 ≤ ((eS : ℚ) + (eT : ℚ)) / (r : ℚ) := by
      rw [one_le_div hr_pos]; exact_mod_cast hsum_r
    linarith
  -- Sum identities and conservation of charge
  have hfinsum_toFinset : ∀ (X : Set V) [Fintype X] (g : V → ℕ),
      (∑ x ∈ X.toFinset, (g x : ℚ)) = ((∑ᶠ x ∈ X, g x : ℕ) : ℚ) := fun X _ g ↦ by
    have hX : X.Finite := Set.toFinite X
    have hnat : (∑ x ∈ X.toFinset, g x) = ∑ᶠ x ∈ X, g x := by
      have heq : X.toFinset = hX.toFinset := by ext; simp
      rw [heq, ← finsum_mem_coe_finset, hX.coe_toFinset]
    exact_mod_cast hnat
  have he_S₁T_l : (∑ x ∈ S₁.toFinset, ((G.neighborSet x ∩ T).ncard : ℚ)) =
      (edgeCountBetween G S₁ T : ℚ) := by
    rw [hfinsum_toFinset S₁ (fun x ↦ (G.neighborSet x ∩ T).ncard),
      edgeCountBetween_eq_sum_ncard G hS₁T]
  have he_S₁T_r : (∑ y ∈ T.toFinset, ((G.neighborSet y ∩ S₁).ncard : ℚ)) =
      (edgeCountBetween G S₁ T : ℚ) := by
    rw [hfinsum_toFinset T (fun y ↦ (G.neighborSet y ∩ S₁).ncard),
      ← edgeCountBetween_eq_sum_ncard G hS₁T.symm, edgeCountBetween_comm]
  have he_S₂T_l : (∑ x ∈ S₂.toFinset, ((G.neighborSet x ∩ T).ncard : ℚ)) =
      (edgeCountBetween G S₂ T : ℚ) := by
    rw [hfinsum_toFinset S₂ (fun x ↦ (G.neighborSet x ∩ T).ncard),
      edgeCountBetween_eq_sum_ncard G hS₂T]
  have he_S₂T_r : (∑ y ∈ T.toFinset, ((G.neighborSet y ∩ S₂).ncard : ℚ)) =
      (edgeCountBetween G S₂ T : ℚ) := by
    rw [hfinsum_toFinset T (fun y ↦ (G.neighborSet y ∩ S₂).ncard),
      ← edgeCountBetween_eq_sum_ncard G hS₂T.symm, edgeCountBetween_comm]
  have he_S₁U : (∑ x ∈ S₁.toFinset, ((G.neighborSet x ∩ U).ncard : ℚ)) =
      (edgeCountBetween G S₁ U : ℚ) := by
    rw [hfinsum_toFinset S₁ (fun x ↦ (G.neighborSet x ∩ U).ncard),
      edgeCountBetween_eq_sum_ncard G hS₁U]
  have he_S₂U : (∑ x ∈ S₂.toFinset, ((G.neighborSet x ∩ U).ncard : ℚ)) =
      (edgeCountBetween G S₂ U : ℚ) := by
    rw [hfinsum_toFinset S₂ (fun x ↦ (G.neighborSet x ∩ U).ncard),
      edgeCountBetween_eq_sum_ncard G hS₂U]
  have he_SU : edgeCountBetween G S₁ U + edgeCountBetween G S₂ U = edgeCountBetween G S U := by
    rw [← edgeCountBetween_union_left G hS12_disj (hS12_union.symm ▸ hSU), hS12_union]
  have he_TU_l : (∑ y ∈ T.toFinset, ((G.neighborSet y ∩ U).ncard : ℚ)) =
      (edgeCountBetween G T U : ℚ) := by
    rw [hfinsum_toFinset T (fun y ↦ (G.neighborSet y ∩ U).ncard),
      edgeCountBetween_eq_sum_ncard G hTU]
  have he_odd_X : ∀ {X : Set V}, Disjoint U X →
      (∑ d : OddComp, (edgeCountBetween G (Subtype.val '' d.1.supp) X : ℚ)) =
        (edgeCountBetween G X U : ℚ) := fun {X} hUX ↦ by
    have : Finite OddComp := inferInstance
    have hnat : (∑ d : OddComp, edgeCountBetween G (Subtype.val '' d.1.supp) X) =
        edgeCountBetween G X U := by
      rw [← finsum_eq_sum_of_fintype,
        ← edgeCountBetween_iUnion_left G hpw_odd
          (fun d ↦ hUX.mono_left
            (Set.subset_iUnion (fun d : OddComp ↦ Subtype.val '' d.1.supp) d)),
        edgeCountBetween_comm]
    exact_mod_cast hnat
  have hfS_split : fSum f S = S₁.ncard + 2 * S₂.ncard := by
    have hf1 : fSum f S₁ = S₁.ncard := by
      have h1 : 1 * S₁.ncard ≤ fSum f S₁ :=
        ncard_mul_le_fSum fun x hx ↦ by rw [show f x = 1 from pathCycleDegree_of_mem hx.2]
      have h2 : fSum f S₁ ≤ 1 * S₁.ncard :=
        fSum_le_ncard_mul fun x hx ↦ by rw [show f x = 1 from pathCycleDegree_of_mem hx.2]
      omega
    have hf2 : fSum f S₂ = 2 * S₂.ncard := by
      have h1 : 2 * S₂.ncard ≤ fSum f S₂ :=
        ncard_mul_le_fSum fun x hx ↦ by rw [show f x = 2 from pathCycleDegree_of_notMem hx.2]
      have h2 : fSum f S₂ ≤ 2 * S₂.ncard :=
        fSum_le_ncard_mul fun x hx ↦ by rw [show f x = 2 from pathCycleDegree_of_notMem hx.2]
      omega
    rw [← hS12_union, fSum_union_disjoint f hS12_disj, hf1, hf2]
  have hsum_S₁ : (∑ x ∈ S₁.toFinset, φS₁ x) =
      (S₁.ncard : ℚ) - a * ((edgeCountBetween G S₁ T : ℚ) + (edgeCountBetween G S₁ U : ℚ)) := by
    simp only [φS₁, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, Finset.sum_add_distrib, he_S₁T_l, he_S₁U]
    rw [Set.ncard_eq_toFinset_card']
  have hsum_S₂ : (∑ x ∈ S₂.toFinset, φS₂ x) =
      2 * (S₂.ncard : ℚ) - b * (edgeCountBetween G S₂ T : ℚ) -
        a * (edgeCountBetween G S₂ U : ℚ) := by
    simp only [φS₂, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, he_S₂T_l, he_S₂U]
    rw [Set.ncard_eq_toFinset_card']; ring
  have hsum_T : (∑ y ∈ T.toFinset, φT y) =
      ((∑ᶠ y ∈ T, (G.neighborSet y \ (S ∪ U)).ncard : ℕ) : ℚ) +
        a * (edgeCountBetween G S₁ T : ℚ) + b * (edgeCountBetween G S₂ T : ℚ) +
        c * (edgeCountBetween G T U : ℚ) := by
    simp only [φT, Finset.sum_add_distrib, ← Finset.mul_sum, he_S₁T_r, he_S₂T_r, he_TU_l]
    rw [hfinsum_toFinset T (fun y ↦ (G.neighborSet y \ (S ∪ U)).ncard)]
  have hsum_D : (∑ d : OddComp, φD d) =
      a * (edgeCountBetween G S U : ℚ) - c * (edgeCountBetween G T U : ℚ) := by
    simp only [φD, Finset.sum_sub_distrib, ← Finset.mul_sum, he_odd_X hSU.symm, he_odd_X hTU.symm]
  have hlb_S₁ : 0 ≤ ∑ x ∈ S₁.toFinset, φS₁ x := Finset.sum_nonneg hclaim3a
  have hlb_S₂ : 0 ≤ ∑ x ∈ S₂.toFinset, φS₂ x := Finset.sum_nonneg hclaim3b
  have hlb_T : (fSum f T : ℚ) ≤ ∑ y ∈ T.toFinset, φT y := by
    have hfT : (fSum f T : ℚ) ≤ 2 * (T.ncard : ℚ) := by
      exact_mod_cast (fSum_le_ncard_mul (X := T) fun x _ ↦ pathCycleDegree_le_two W x)
    have h2T : 2 * (T.ncard : ℚ) ≤ ∑ y ∈ T.toFinset, φT y := by
      have h := Finset.card_nsmul_le_sum T.toFinset _ (2 : ℚ) hclaim4
      rwa [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card' T, mul_comm] at h
    exact hfT.trans h2T
  have hlb_D : (oddFComponentsCard G f S T : ℚ) - (edgeCountBetween G T U : ℚ) ≤
      ∑ d : OddComp, φD d := by
    have h := Finset.sum_le_sum fun d (_ : d ∈ (Finset.univ : Finset OddComp)) ↦ hclaim5 d
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      he_odd_X hTU.symm] at h
    have hcard_odd : Fintype.card OddComp = oddFComponentsCard G f S T := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← oddFComponentsCard_def]
    rwa [hcard_odd] at h
  have hdeg_ST := degSumDelete_eq_add_edgeCountBetween G hSU hTU
  have hdeg_q : (degSumDelete G S T : ℚ) =
      ((∑ᶠ y ∈ T, (G.neighborSet y \ (S ∪ U)).ncard : ℕ) : ℚ) + (edgeCountBetween G T U : ℚ) := by
    exact_mod_cast hdeg_ST
  have hfS_q : (fSum f S : ℚ) = (S₁.ncard : ℚ) + 2 * (S₂.ncard : ℚ) := by exact_mod_cast hfS_split
  have he_SU_q : (edgeCountBetween G S₁ U : ℚ) + (edgeCountBetween G S₂ U : ℚ) =
      (edgeCountBetween G S U : ℚ) := by exact_mod_cast he_SU
  have ha_SU : a * (edgeCountBetween G S₁ U : ℚ) + a * (edgeCountBetween G S₂ U : ℚ) =
      a * (edgeCountBetween G S U : ℚ) := by rw [← mul_add, he_SU_q]
  have hdef_nonneg_q : (0 : ℚ) ≤ (tutteDeficiency G f S T : ℚ) := by
    rw [tutteDeficiency_def]; push_cast
    linarith [hlb_S₁, hlb_S₂, hlb_T, hlb_D, hsum_S₁, hsum_S₂, hsum_T, hsum_D, hdeg_q, hfS_q,
      ha_SU]
  have hdef_nonneg : 0 ≤ tutteDeficiency G f S T := by exact_mod_cast hdef_nonneg_q
  omega

/-- Every finite $K_{1, r}$-free $r$-edge-connected $r$-regular graph ($r \ge 4$) has a spanning
path-cycle system with respect to any vertex subset `W` of even cardinality whose distinct vertices
have pairwise extended distance at least `3` in `G`. -/
theorem hasSpanningPathCycleSystem_of_pairwise_edist_ge_three
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hr : 4 ≤ r)
    (hfree : IsStarFree G r) (hconn : G.IsEdgeConnected r) (hreg : G.IsRegularOfDegree r)
    {W : Set V} (hW : Even W.ncard)
    (hdist : W.Pairwise fun u v ↦ 3 ≤ G.edist u v) :
    HasSpanningPathCycleSystem G W :=
  hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one hr hfree hconn hreg hW
    (ncard_neighborSet_inter_le_one_of_pairwise_edist_ge_three hdist)

/-! ### 4. Concrete Intended-Domain Witnesses and Strict Extension -/

private theorem isEdgeConnected_of_forall_le_edgeCountBetween_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ}
    (hcuts : ∀ X : Set V, X.Nonempty → Xᶜ.Nonempty → k ≤ edgeCountBetween G X Xᶜ) :
    G.IsEdgeConnected k := by
  have : Finite (Sym2 V) := by
    classical have : Fintype V := Fintype.ofFinite V; exact Finite.of_fintype (Sym2 V)
  rw [isEdgeConnected_iff]; intro s hs u v; by_contra hnot
  let X : Set V := {w | (G.deleteEdges s).Reachable u w}
  have hsub : edgeBetween G X Xᶜ ⊆ s := by
    intro e he; induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hxy, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩ := sym2_mem_edgeBetween_iff.mp he
      · by_contra hns; exact hy (hx.trans (deleteEdges_adj.mpr ⟨hxy, hns⟩).reachable)
      · by_contra hns
        exact hx (hy.trans (deleteEdges_adj.mpr ⟨hxy.symm, Sym2.eq_swap ▸ hns⟩).reachable)
  have hle : k ≤ s.ncard :=
    (hcuts X ⟨u, Reachable.refl u⟩ ⟨v, hnot⟩).trans (Set.ncard_le_ncard hsub (Set.toFinite s))
  rw [← (Set.toFinite s).cast_ncard_eq] at hs
  exact absurd hs (not_lt.mpr (by exact_mod_cast hle))

private theorem isStarFree_of_regular_exists_adj_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r)
    (hadj : ∀ v : V, ∃ x ∈ G.neighborSet v, ∃ y ∈ G.neighborSet v, x ≠ y ∧ G.Adj x y) :
    IsStarFree G r := by
  classical
  rw [isStarFree_iff_forall_finset hr]; intro v s hs hcard hind
  have hsub : s ⊆ G.neighborFinset v := fun z hz ↦ (G.mem_neighborFinset v z).mpr (hs hz)
  have heq : s = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hreg v, hcard])
  obtain ⟨x, hx, y, hy, hxy, hxy_adj⟩ := hadj v
  exact hind (heq ▸ (G.mem_neighborFinset v x).mpr hx)
    (heq ▸ (G.mem_neighborFinset v y).mpr hy) hxy hxy_adj

private def circulant12 : SimpleGraph (ZMod 12) where
  Adj u v := u - v ∈ ({1, 2, 10, 11} : Finset (ZMod 12))
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel circulant12.Adj :=
  fun u v ↦ Finset.decidableMem (u - v) {1, 2, 10, 11}

private theorem even_ncard_shift_boundary (X : Set (ZMod 12)) (d : ZMod 12) :
    Even {x : ZMod 12 | ¬ (x ∈ X ↔ x + d ∈ X)}.ncard := by
  classical
  let ind : ZMod 12 → ℕ := fun x ↦ if x ∈ X then 1 else 0
  let B := {x : ZMod 12 | ¬ (x ∈ X ↔ x + d ∈ X)}
  have hshift : (∑ x : ZMod 12, ind (x + d)) = ∑ x : ZMod 12, ind x :=
    Fintype.sum_equiv (Equiv.addRight d) (fun x ↦ ind (x + d)) ind fun _ ↦ rfl
  have hsum_even : (∑ x : ZMod 12, (ind x + ind (x + d))) % 2 = 0 := by
    rw [Finset.sum_add_distrib, hshift]; omega
  have hmod_term : ∀ s : Finset (ZMod 12),
      (∑ x ∈ s, if x ∈ B then 1 else 0) % 2 = (∑ x ∈ s, (ind x + ind (x + d))) % 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
      have hterm : (if x ∈ B then 1 else 0) % 2 = (ind x + ind (x + d)) % 2 := by
        dsimp only [B, ind, Set.mem_ofPred_eq]
        by_cases h1 : x ∈ X <;> by_cases h2 : x + d ∈ X <;> simp [h1, h2]
      omega
  have hB : B.ncard = ∑ x : ZMod 12, if x ∈ B then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card']
    have hf : B.toFinset = Finset.univ.filter (· ∈ B) := by ext; simp
    rw [hf, Finset.card_filter]
  have h0 : B.ncard % 2 = 0 := by rw [hB, hmod_term Finset.univ, hsum_even]
  exact Nat.even_iff.mpr h0

private theorem circulant12_isEdgeConnected : circulant12.IsEdgeConnected 4 := by
  refine isEdgeConnected_of_forall_le_edgeCountBetween_compl fun X hX hXc ↦ ?_
  classical
  let B₁ := {x : ZMod 12 | ¬ (x ∈ X ↔ x + 1 ∈ X)}
  let B₂ := {x : ZMod 12 | ¬ (x ∈ X ↔ x + 2 ∈ X)}
  have hmem_edge : ∀ {x d : ZMod 12}, d ∈ ({1, 2} : Finset (ZMod 12)) →
      ¬ (x ∈ X ↔ x + d ∈ X) → s(x, x + d) ∈ edgeBetween circulant12 X Xᶜ := by
    intro x d hd hiff; rw [sym2_mem_edgeBetween_iff]
    have hadj : circulant12.Adj x (x + d) := by
      change x - (x + d) ∈ ({1, 2, 10, 11} : Finset (ZMod 12))
      rcases Finset.mem_insert.mp hd with rfl | hd2
      · rw [sub_add_cancel_left]; decide
      · rw [Finset.mem_singleton.mp hd2, sub_add_cancel_left]; decide
    refine ⟨hadj, ?_⟩
    by_cases hx : x ∈ X
    · exact Or.inl ⟨hx, fun hxd ↦ hiff ⟨fun _ ↦ hxd, fun _ ↦ hx⟩⟩
    · exact Or.inr ⟨hx, by_contra fun hxd ↦ hiff ⟨fun h ↦ (hx h).elim, fun h ↦ (hxd h).elim⟩⟩
  let g : B₁ ⊕ B₂ → edgeBetween circulant12 X Xᶜ
    | .inl ⟨x, hx⟩ => ⟨s(x, x + 1), hmem_edge (by decide) hx⟩
    | .inr ⟨x, hx⟩ => ⟨s(x, x + 2), hmem_edge (by decide) hx⟩
  have hg_inj : Injective g := by
    rintro (⟨x, _⟩ | ⟨x, _⟩) (⟨y, _⟩ | ⟨y, _⟩) hEq
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rfl
      · have : (2 : ZMod 12) = 0 := by linear_combination h2
        exact absurd this (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · have : (1 : ZMod 12) = 2 := by linear_combination h2
        exact absurd this (by decide)
      · have : (3 : ZMod 12) = 0 := by linear_combination h2
        exact absurd this (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · have : (2 : ZMod 12) = 1 := by linear_combination h2
        exact absurd this (by decide)
      · have : (3 : ZMod 12) = 0 := by linear_combination h2
        exact absurd this (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rfl
      · have : (4 : ZMod 12) = 0 := by linear_combination h2
        exact absurd this (by decide)
  have hsum_le : B₁.ncard + B₂.ncard ≤ edgeCountBetween circulant12 X Xᶜ := by
    have : Fintype B₁ := Fintype.ofFinite _; have : Fintype B₂ := Fintype.ofFinite _
    rw [edgeCountBetween_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := B₁),
      Nat.card_eq_fintype_card (α := B₂), ← Fintype.card_sum, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g hg_inj
  have hB₁_ne : B₁.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    have hstep : ∀ x : ZMod 12, x ∈ X ↔ x + 1 ∈ X := fun x ↦ by
      by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hemp x h
    have hall : ∀ n : ℕ, (0 : ZMod 12) ∈ X ↔ (n : ZMod 12) ∈ X := fun n ↦ by
      induction n with | zero => simp | succ n ih => simpa [Nat.cast_add] using ih.trans (hstep n)
    obtain ⟨u, hu⟩ := hX; obtain ⟨v, hv⟩ := hXc
    have h0u := (hall u.val).mpr (by simpa [ZMod.natCast_zmod_val] using hu)
    have h0v : (0 : ZMod 12) ∉ X := fun h0 ↦
      hv (by simpa [ZMod.natCast_zmod_val] using (hall v.val).mp h0)
    exact h0v h0u
  have hB₁_even : Even B₁.ncard := even_ncard_shift_boundary X 1
  obtain ⟨m₁, hm₁⟩ := hB₁_even
  have hB₁_pos : 0 < B₁.ncard := hB₁_ne.ncard_pos
  by_cases hB₂_ne : B₂.Nonempty
  · have hB₂_even : Even B₂.ncard := even_ncard_shift_boundary X 2
    obtain ⟨m₂, hm₂⟩ := hB₂_even
    have hB₂_pos : 0 < B₂.ncard := hB₂_ne.ncard_pos
    exact le_trans (by omega : 4 ≤ B₁.ncard + B₂.ncard) hsum_le
  · have hemp2 := Set.not_nonempty_iff_eq_empty.mp hB₂_ne
    have hstep2 : ∀ x : ZMod 12, x ∈ X ↔ x + 2 ∈ X := fun x ↦ by
      by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hemp2 x h
    have heven : ∀ k : ℕ, (0 : ZMod 12) ∈ X ↔ (2 * k : ZMod 12) ∈ X := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => simpa [mul_add, ← add_assoc] using ih.trans (hstep2 (2 * k))
    have hodd : ∀ k : ℕ, (1 : ZMod 12) ∈ X ↔ (2 * k + 1 : ZMod 12) ∈ X := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := ih.trans (hstep2 (2 * k + 1))
        rwa [show (2 * ((k + 1 : ℕ) : ZMod 12) + 1) = 2 * (k : ZMod 12) + 1 + 2 by
          push_cast; ring]
    have h01_ne : ¬ ((0 : ZMod 12) ∈ X ↔ (1 : ZMod 12) ∈ X) := by
      intro h01; obtain ⟨u, hu⟩ := hX; obtain ⟨v, hv⟩ := hXc
      have hall : ∀ z : ZMod 12, (0 : ZMod 12) ∈ X ↔ z ∈ X := fun z ↦ by
        rcases Nat.even_or_odd z.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hz : (z.val : ZMod 12) = 2 * (k : ZMod 12) := by rw [hk]; push_cast; ring
          simpa [ZMod.natCast_zmod_val, ← hz] using heven k
        · have hz : (z.val : ZMod 12) = 2 * (k : ZMod 12) + 1 := by rw [hk]; push_cast; ring
          simpa [ZMod.natCast_zmod_val, ← hz] using h01.trans (hodd k)
      exact hv ((hall v).mp ((hall u).mpr hu))
    have hB₁_univ : B₁ = Set.univ := by
      ext z; simp only [Set.mem_univ, iff_true, B₁, Set.mem_ofPred_eq]
      rcases Nat.even_or_odd z.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hz : z = 2 * (k : ZMod 12) := by
          rw [← ZMod.natCast_zmod_val z, hk]; push_cast; ring
        rw [hz]; exact fun h ↦ h01_ne ((heven k).trans (h.trans (hodd k).symm))
      · have hz : z = 2 * (k : ZMod 12) + 1 := by
          rw [← ZMod.natCast_zmod_val z, hk]; push_cast; ring
        have hz1 : z + 1 = 2 * ((k + 1 : ℕ) : ZMod 12) := by rw [hz]; push_cast; ring
        rw [hz1, hz]; exact fun h ↦ h01_ne ((heven (k + 1)).trans (h.symm.trans (hodd k).symm))
    have hc12 : B₁.ncard = 12 := by
      rw [hB₁_univ, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    exact le_trans (by omega : 4 ≤ B₁.ncard + B₂.ncard) hsum_le

/-- Concrete intended-domain witness for `hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`:
the circulant graph $C_{12}^{(1, 2)}$ on `ZMod 12` with `W = {0, 6}` is $K_{1, 4}$-free,
$4$-edge-connected, and $4$-regular, satisfies pairwise distance at least `3` on `W`, and admits a
spanning path-cycle system with respect to `W`. -/
theorem exists_witness_theorem_five :
    ∃ (G : SimpleGraph (ZMod 12)) (_ : G.LocallyFinite) (W : Set (ZMod 12)),
      W.Nonempty ∧ Even W.ncard ∧ IsStarFree G 4 ∧ G.IsEdgeConnected 4 ∧
      G.IsRegularOfDegree 4 ∧ (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
      HasSpanningPathCycleSystem G W := by
  let W : Set (ZMod 12) := {0, 6}
  have hreg : circulant12.IsRegularOfDegree 4 := by
    intro v; change (circulant12.neighborFinset v).card = 4; revert v; decide
  have hfree : IsStarFree circulant12 4 :=
    isStarFree_of_regular_exists_adj_neighbors (by decide) hreg fun v ↦
      ⟨v + 1, by rw [mem_neighborSet]; change v - (v + 1) ∈ _; rw [sub_add_cancel_left]; decide,
       v + 2, by rw [mem_neighborSet]; change v - (v + 2) ∈ _; rw [sub_add_cancel_left]; decide,
       fun h ↦ absurd (show (1 : ZMod 12) = 2 by linear_combination h) (by decide),
       by change v + 1 - (v + 2) ∈ _; rw [show v + 1 - (v + 2) = -1 by ring]; decide⟩
  have hW_even : Even W.ncard := by
    rw [Set.ncard_pair (by decide : (0 : ZMod 12) ≠ 6)]; exact even_two
  have hdist06 : 3 ≤ circulant12.edist 0 6 := by
    have hlt : 2 < circulant12.edist 0 6 := by
      rw [two_lt_edist_iff]; refine ⟨by decide, by decide, ?_⟩
      ext z; simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false]
      revert z; decide
    rcases h : circulant12.edist 0 6 with _ | n
    · exact le_top
    · rw [h] at hlt
      change (2 : ℕ∞) < (n : ℕ∞) at hlt
      change (3 : ℕ∞) ≤ (n : ℕ∞)
      have hn : 2 < n := by exact_mod_cast hlt
      exact_mod_cast (by omega : 3 ≤ n)
  have hdist : W.Pairwise fun u v ↦ 3 ≤ circulant12.edist u v := by
    rintro u (rfl | rfl) v (rfl | rfl) huv
    · exact (huv rfl).elim
    · exact hdist06
    · rwa [SimpleGraph.edist_comm]
    · exact (huv rfl).elim
  exact ⟨circulant12, inferInstance, W, ⟨0, Or.inl rfl⟩, hW_even, hfree,
    circulant12_isEdgeConnected, hreg, hdist,
    hasSpanningPathCycleSystem_of_pairwise_edist_ge_three (by decide) hfree
      circulant12_isEdgeConnected hreg hW_even hdist⟩

private def prism4 : SimpleGraph (Fin 4 × Fin 2) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ p.1 ≠ q.1)
  symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless.irrefl _ h := h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) fun ⟨_, h2⟩ ↦ h2 rfl

private instance : DecidableRel prism4.Adj :=
  fun p q ↦ by dsimp only [prism4]; infer_instance

private theorem prism4_isEdgeConnected : prism4.IsEdgeConnected 4 := by
  refine isEdgeConnected_of_forall_le_edgeCountBetween_compl fun X hX hXc ↦ ?_
  classical
  let A₀ : Finset (Fin 4) := Finset.univ.filter fun a ↦ (a, 0) ∈ X
  let A₁ : Finset (Fin 4) := Finset.univ.filter fun a ↦ (a, 1) ∈ X
  let Dom := (A₀ ×ˢ A₀ᶜ ⊕ A₁ ×ˢ A₁ᶜ) ⊕ (↑(A₀ \ A₁) ⊕ ↑(A₁ \ A₀))
  let g : Dom → edgeBetween prism4 X Xᶜ
    | .inl (.inl ⟨(a, b), hab⟩) => ⟨s((a, 0), (b, 0)), by
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have haX : (a, 0) ∈ X := (Finset.mem_filter.mp ha).2
        have hbX : (b, 0) ∉ X :=
          fun h ↦ Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨by simp, h⟩)
        exact sym2_mem_edgeBetween_iff.mpr
          ⟨Or.inr ⟨rfl, fun h : a = b ↦ hbX (h ▸ haX)⟩, Or.inl ⟨haX, hbX⟩⟩⟩
    | .inl (.inr ⟨(a, b), hab⟩) => ⟨s((a, 1), (b, 1)), by
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have haX : (a, 1) ∈ X := (Finset.mem_filter.mp ha).2
        have hbX : (b, 1) ∉ X :=
          fun h ↦ Finset.mem_compl.mp hb (Finset.mem_filter.mpr ⟨by simp, h⟩)
        exact sym2_mem_edgeBetween_iff.mpr
          ⟨Or.inr ⟨rfl, fun h : a = b ↦ hbX (h ▸ haX)⟩, Or.inl ⟨haX, hbX⟩⟩⟩
    | .inr (.inl ⟨a, ha⟩) => ⟨s((a, 0), (a, 1)), by
        obtain ⟨ha0, ha1⟩ := Finset.mem_sdiff.mp ha
        have ha0X : (a, 0) ∈ X := (Finset.mem_filter.mp ha0).2
        have ha1X : (a, 1) ∉ X := fun h ↦ ha1 (Finset.mem_filter.mpr ⟨by simp, h⟩)
        exact sym2_mem_edgeBetween_iff.mpr
          ⟨Or.inl ⟨rfl, show (0 : Fin 2) ≠ 1 by decide⟩, Or.inl ⟨ha0X, ha1X⟩⟩⟩
    | .inr (.inr ⟨a, ha⟩) => ⟨s((a, 0), (a, 1)), by
        obtain ⟨ha1, ha0⟩ := Finset.mem_sdiff.mp ha
        have ha1X : (a, 1) ∈ X := (Finset.mem_filter.mp ha1).2
        have ha0X : (a, 0) ∉ X := fun h ↦ ha0 (Finset.mem_filter.mpr ⟨by simp, h⟩)
        exact sym2_mem_edgeBetween_iff.mpr
          ⟨Or.inl ⟨rfl, show (0 : Fin 2) ≠ 1 by decide⟩, Or.inr ⟨ha0X, ha1X⟩⟩⟩
  have hg_inj : Injective g := by
    rintro ((⟨⟨a₁, b₁⟩, h₁⟩ | ⟨⟨a₁, b₁⟩, h₁⟩) | (⟨a₁, h₁⟩ | ⟨a₁, h₁⟩))
           ((⟨⟨a₂, b₂⟩, h₂⟩ | ⟨⟨a₂, b₂⟩, h₂⟩) | (⟨a₂, h₂⟩ | ⟨a₂, h₂⟩)) hEq
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, hB⟩ | ⟨hA, _⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩; rcases Prod.mk.inj hB with ⟨rfl, -⟩; rfl
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩
        exact (Finset.mem_compl.mp (Finset.mem_product.mp h₂).2 (Finset.mem_product.mp h₁).1).elim
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, hB⟩ | ⟨hA, _⟩
      · exact absurd (Prod.mk.inj hB).2 (by decide)
      · exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, hB⟩ | ⟨hA, _⟩
      · exact absurd (Prod.mk.inj hB).2 (by decide)
      · exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, hB⟩ | ⟨hA, _⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩; rcases Prod.mk.inj hB with ⟨rfl, -⟩; rfl
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩
        exact (Finset.mem_compl.mp (Finset.mem_product.mp h₂).2 (Finset.mem_product.mp h₁).1).elim
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · exact absurd (Prod.mk.inj hA).2 (by decide)
      · exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · exact absurd (Prod.mk.inj hA).2 (by decide)
      · exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
        exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩; rfl
      · exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩
        exact ((Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1).elim
      · exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
        exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        exact absurd (Prod.mk.inj hA).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩
        exact ((Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1).elim
      · exact absurd (Prod.mk.inj hB).2 (by decide)
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨hA, _⟩ | ⟨_, hB⟩
      · rcases Prod.mk.inj hA with ⟨rfl, -⟩; rfl
      · exact absurd (Prod.mk.inj hB).2 (by decide)
  have hle_edge : Fintype.card Dom ≤ edgeCountBetween prism4 X Xᶜ := by
    rw [edgeCountBetween_def, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g hg_inj
  have hDom_eq : Fintype.card Dom =
      A₀.card * (4 - A₀.card) + A₁.card * (4 - A₁.card) +
        ((A₀ \ A₁).card + (A₁ \ A₀).card) := by
    dsimp only [Dom]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, Finset.card_product, Finset.card_product,
      Finset.card_compl, Finset.card_compl, Fintype.card_fin]
  have hk₀_le : A₀.card ≤ 4 := (Finset.card_le_univ A₀).trans_eq (Fintype.card_fin 4)
  have hk₁_le : A₁.card ≤ 4 := (Finset.card_le_univ A₁).trans_eq (Fintype.card_fin 4)
  have hs0 : A₀.card ≤ (A₀ \ A₁).card + A₁.card := by
    have h := Finset.card_sdiff_add_card_inter A₀ A₁
    have hi : (A₀ ∩ A₁).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_right; omega
  have hs1 : A₁.card ≤ (A₁ \ A₀).card + A₀.card := by
    have h := Finset.card_sdiff_add_card_inter A₁ A₀
    have hi : (A₁ ∩ A₀).card ≤ A₀.card := Finset.card_le_card Finset.inter_subset_right; omega
  have hne00 : ¬ (A₀.card = 0 ∧ A₁.card = 0) := by
    rintro ⟨h0, h1⟩; obtain ⟨⟨a, i⟩, hai⟩ := hX; fin_cases i
    · have : a ∈ A₀ := Finset.mem_filter.mpr ⟨by simp, hai⟩
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty a this
    · have : a ∈ A₁ := Finset.mem_filter.mpr ⟨by simp, hai⟩
      rw [Finset.card_eq_zero.mp h1] at this; exact Finset.notMem_empty a this
  have hne44 : ¬ (A₀.card = 4 ∧ A₁.card = 4) := by
    rintro ⟨h0, h1⟩; obtain ⟨⟨a, i⟩, hai⟩ := hXc
    have hA₀_univ : A₀ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h0])
    have hA₁_univ : A₁ = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h1])
    fin_cases i
    · have ha : a ∈ A₀ := hA₀_univ ▸ Finset.mem_univ a
      exact hai (Finset.mem_filter.mp ha).2
    · have ha : a ∈ A₁ := hA₁_univ ▸ Finset.mem_univ a
      exact hai (Finset.mem_filter.mp ha).2
  rw [hDom_eq] at hle_edge
  have hbound : 4 ≤ A₀.card * (4 - A₀.card) + A₁.card * (4 - A₁.card) +
      ((A₀ \ A₁).card + (A₁ \ A₀).card) := by
    interval_cases A₀.card <;> interval_cases A₁.card <;> omega
  exact le_trans hbound hle_edge

/-- Strict-extension witness showing that
`hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one` is strictly more general than
`hasSpanningPathCycleSystem_of_pairwise_edist_ge_three`: the prism $K_4 \square K_2$ on
`Fin 4 × Fin 2` with adjacent endpoint pair `W = {(0, 0), (0, 1)}` is $K_{1, 4}$-free,
$4$-edge-connected, and $4$-regular, satisfies `∀ v, (G.neighborSet v ∩ W).ncard ≤ 1`, violates
pairwise distance at least `3` on `W`, and admits a spanning path-cycle system with respect to `W`.
-/
theorem exists_witness_theorem_six_not_five :
    ∃ (G : SimpleGraph (Fin 4 × Fin 2)) (_ : G.LocallyFinite) (W : Set (Fin 4 × Fin 2)),
      W.Nonempty ∧ Even W.ncard ∧ IsStarFree G 4 ∧ G.IsEdgeConnected 4 ∧
      G.IsRegularOfDegree 4 ∧ (∀ v, (G.neighborSet v ∩ W).ncard ≤ 1) ∧
      ¬ (W.Pairwise fun u v ↦ 3 ≤ G.edist u v) ∧
      HasSpanningPathCycleSystem G W := by
  let W : Set (Fin 4 × Fin 2) := {(0, 0), (0, 1)}
  have hreg : prism4.IsRegularOfDegree 4 := by
    intro v; change (prism4.neighborFinset v).card = 4; revert v; decide
  have hfree : IsStarFree prism4 4 :=
    isStarFree_of_regular_exists_adj_neighbors (by decide) hreg fun ⟨a, i⟩ ↦
      ⟨(a + 1, i), Or.inr ⟨rfl, by dsimp; fin_cases a <;> decide⟩,
       (a + 2, i), Or.inr ⟨rfl, by dsimp; fin_cases a <;> decide⟩,
       fun h ↦ absurd (Prod.mk.inj h).1 (by fin_cases a <;> decide),
       Or.inr ⟨rfl, by dsimp; fin_cases a <;> decide⟩⟩
  have hW_even : Even W.ncard := by
    rw [Set.ncard_pair (by decide : ((0, 0) : Fin 4 × Fin 2) ≠ (0, 1))]; exact even_two
  have hneib : ∀ v : Fin 4 × Fin 2, (prism4.neighborSet v ∩ W).ncard ≤ 1 := by
    rintro ⟨a, i⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hsub : prism4.neighborSet (0, i) ∩ W ⊆ {(0, 1 - i)} := by
        rintro _ ⟨hadj, rfl | rfl⟩ <;> fin_cases i
        · exact (prism4.loopless.irrefl _ hadj).elim
        · rfl
        · rfl
        · exact (prism4.loopless.irrefl _ hadj).elim
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · have hsub : prism4.neighborSet (a, i) ∩ W ⊆ {(0, i)} := by
        rintro _ ⟨hadj, rfl | rfl⟩
        · rcases hadj with ⟨h1, _⟩ | ⟨rfl, _⟩; · exact (ha0 h1).elim
          · rfl
        · rcases hadj with ⟨h1, _⟩ | ⟨rfl, _⟩; · exact (ha0 h1).elim
          · rfl
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  have hnot_dist : ¬ (W.Pairwise fun u v ↦ 3 ≤ prism4.edist u v) := by
    intro hdist
    have h3 : 3 ≤ prism4.edist (0, 0) (0, 1) := hdist (Or.inl rfl) (Or.inr rfl) (by decide)
    have hadj : prism4.Adj (0, 0) (0, 1) := Or.inl ⟨rfl, by decide⟩
    have h1 : prism4.edist (0, 0) (0, 1) ≤ 1 := prism4.edist_le (Walk.cons hadj Walk.nil)
    exact absurd (h3.trans h1) (by decide)
  exact ⟨prism4, inferInstance, W, ⟨(0, 0), Or.inl rfl⟩, hW_even, hfree, prism4_isEdgeConnected,
    hreg, hneib, hnot_dist, hasSpanningPathCycleSystem_of_ncard_neighborSet_inter_le_one (by decide)
      hfree prism4_isEdgeConnected hreg hW_even hneib⟩

end Papers.arxiv_2508_11302
