module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.TightlyConnectedRemarks
public import Papers.arxiv_2504_03138.ShadowApplications

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concluding Remarks on $f^3_{H^3_2, H^3_3}(n)$, $H^3_3$ Ramsey Lower Bound, and Joint Non-Vacuity

This module completes the formalization of the Concluding Remarks of He and Nie
(`arXiv:2504.03138` / `arXiv:2504.03138v1`, *Generalized Erdős–Rogers problems for hypergraphs*)
under standard Lean axioms, together with a joint intended-domain non-vacuity verification
across all main theorems:

1. **Comparison and upper bound for $f^3_{H^3_2, H^3_3}(n)$** (`erdosRogersNumber_H33_comparison`,
   `erdosRogersNumber_H32_H33_upper`, `dudek_mubayi_clique_four_upper`): monotonicity
   $f^3_{K^3_3, H^3_3}(n) \le f^3_{H^3_2, H^3_3}(n)$, the logarithmic upper bound
   $f^3_{H^3_2, H^3_3}(n) \le c \log n$, and the $(\log n)^{1/2}$ upper bound for $K^4_s$ vs.
   $K^4_{s+1}$.
2. **Self-contained Ramsey lower bound for $H^3_3$** (`fox_he_H33_ramsey_lower`,
   `erdosRogersNumber_H32_H33_bounds`, `isExactOrderSimplex32_sandwich`): elementary stepping-down
   proof that every $n$-vertex $H^3_3$-free $3$-uniform hypergraph contains an independent set of
   size $\Omega(\log n / \log \log n)$, establishing
   $c_1 \frac{\log n}{\log \log n} \le f^3_{K^3_3, H^3_3}(n) \le f^3_{H^3_2, H^3_3}(n) \le
   c_2 \log n$.
3. **Joint non-vacuity across all main results** (`isTightlyConnected_figShadowSource`,
   `isSubgraphOfIteratedBlowup_figBlowupK33`, `balanced_shadowGraph_complete_three_subgraphs`,
   `joint_main_theorems_nonvacuity`): verifies that the concrete non-degenerate $3$-graphs
   `complete 3 (Fin 3)`, `figBlowupK33`, `simplexHypergraph 3 2`, `simplexHypergraph 3 3`,
   `figShadowSource`, and `complete 3 (Fin 4)` simultaneously inhabit the hypotheses and
   conclusions of all main theorems and corollaries of the paper.

## Main declarations

- `Papers.arxiv_2504_03138.erdosRogersNumber_H33_comparison`
- `Papers.arxiv_2504_03138.erdosRogersNumber_H32_H33_upper`
- `Papers.arxiv_2504_03138.fox_he_H33_ramsey_lower`
- `Papers.arxiv_2504_03138.erdosRogersNumber_H32_H33_bounds`
- `Papers.arxiv_2504_03138.isExactOrderSimplex32_sandwich`
- `Papers.arxiv_2504_03138.dudek_mubayi_clique_four_upper`
- `Papers.arxiv_2504_03138.isTightlyConnected_figShadowSource`
- `Papers.arxiv_2504_03138.isSubgraphOfIteratedBlowup_figBlowupK33`
- `Papers.arxiv_2504_03138.balanced_shadowGraph_complete_three_subgraphs`
- `Papers.arxiv_2504_03138.joint_main_theorems_nonvacuity`

## Source correspondence

- `main.tex`:
  - Concluding Remarks $H^3_2$ vs. $H^3_3$ bounds (L390–L392):
    `erdosRogersNumber_H33_comparison`, `erdosRogersNumber_H32_H33_upper`,
    `fox_he_H33_ramsey_lower`, `erdosRogersNumber_H32_H33_bounds`.
  - Problem 4.8 (Concluding Remarks, L393–L395):
    `isExactOrderSimplex32_sandwich`.
  - Problem 4.9 (Concluding Remarks, L397–L401):
    `dudek_mubayi_clique_four_upper`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Comparison and Logarithmic Upper Bounds -/

section SimplexComparisonAndUpper

/-- Because the single-edge $3$-graph $K^3_3$ embeds into the $2$-edge simplex $3$-graph $H^3_2$,
avoiding $K^3_3$ in an induced subgraph is at least as restrictive as avoiding $H^3_2$, so
$f^3_{K^3_3, H^3_3}(n) \le f^3_{H^3_2, H^3_3}(n)$ for every $n$. -/
theorem erdosRogersNumber_H33_comparison (n : ℕ) :
    erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n ≤
      erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n :=
  erdosRogersNumber_mono_left (complete_embeds_simplexHypergraph (by decide : 1 ≤ 2))
    (simplexHypergraph 3 3) n

/-- There exists a constant $c > 0$ such that $f^3_{H^3_2, H^3_3}(n) \le c \log n$ for all
sufficiently large $n$. -/
theorem erdosRogersNumber_H32_H33_upper :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ≤
        c * Real.log n := by
  obtain ⟨c, hc, N₀, hN₀⟩ :=
    erdosRogersNumber_simplex_succ_upper (r := 3) (t := 2) (by decide) (by decide) (by decide)
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have h := hN₀ n hn
  have hexp : (1 : ℝ) / ((3 : ℕ) - 2 : ℝ) = 1 := by norm_num
  rwa [hexp, Real.rpow_one] at h

/-- For every $s \ge 4$, there exists $c > 0$ such that
$f_{K^4_s, K^4_{s+1}}(n) \le c (\log n)^{1/2}$ for all sufficiently large $n$, exhibiting the
polylogarithmic barrier for $4$-uniform cliques. -/
theorem dudek_mubayi_clique_four_upper {s : ℕ} (hs : 4 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (erdosRogersNumber (complete 4 (Fin s)) (complete 4 (Fin (s + 1))) n : ℝ) ≤
        c * (Real.log n) ^ ((1 : ℝ) / 2) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := dudek_mubayi_clique_upper (r := 4) (s := s) (by decide) hs
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have h := hN₀ n hn
  have hexp : (1 : ℝ) / ((4 : ℕ) - 2 : ℝ) = (1 : ℝ) / 2 := by norm_num
  rwa [hexp] at h

end SimplexComparisonAndUpper

/-! ### 2. Self-Contained Ramsey Lower Bound for $H^3_3$ -/

section FoxHeRamseyLower

/-- The induced restriction `H.restrict W` avoids the single-edge $r$-graph `complete r (Fin r)`
if and only if `W` is an independent set of `H` (no edge of `H` is contained in `W`). -/
private lemma not_complete_embeds_restrict_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {W : Finset V} :
    ¬ (complete r (Fin r)).Embeds (H.restrict W) ↔ ∀ e ∈ H.edges, ¬ e ⊆ W := by
  rw [embeds_restrict_iff]
  constructor
  · intro hnot e he heW
    apply hnot
    have hcard : #e = r := H.edge_card e he
    let φ : Fin r ≃ ↥e := (e.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (φ i).1, isEmbed_iff.mpr ⟨fun i j hij ↦ φ.injective (Subtype.ext hij), ?_⟩,
      fun i ↦ heW (φ i).2⟩
    refine isHom_iff.mpr fun s hs ↦ ?_
    rw [mem_edges_complete] at hs
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Fintype.card_fin])
    subst hs_univ
    have himg_sub : (Finset.univ.image fun i : Fin r ↦ (φ i).1) ⊆ e := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact (φ i).2
    have himg_card : #(Finset.univ.image fun i : Fin r ↦ (φ i).1) = #e := by
      rw [Finset.card_image_of_injective _ (fun i j hij ↦ φ.injective (Subtype.ext hij)),
        Finset.card_univ, Fintype.card_fin, hcard]
    rwa [Finset.eq_of_subset_of_card_le himg_sub himg_card.ge]
  · rintro hind ⟨f, hf, hfW⟩
    have huniv : (Finset.univ : Finset (Fin r)) ∈ (complete r (Fin r)).edges := by
      rw [mem_edges_complete, Finset.card_univ, Fintype.card_fin]
    have he : Finset.univ.image f ∈ H.edges := (isEmbed_iff.mp hf).2.image_mem huniv
    refine hind (Finset.univ.image f) he fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact hfW i

/-- Four pairwise distinct vertices spanning three $3$-edges `{x, z, u₁}`, `{x, z, u₂}`, and
`{x, u₁, u₂}` yield an embedding of $H^3_3$ (`simplexHypergraph 3 3`). -/
private lemma embeds_simplexHypergraph_33_of_triple {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {x z u₁ u₂ : V}
    (hxz : x ≠ z) (hxu₁ : x ≠ u₁) (hxu₂ : x ≠ u₂)
    (hzu₁ : z ≠ u₁) (hzu₂ : z ≠ u₂) (hu₁₂ : u₁ ≠ u₂)
    (he₁ : ({x, z, u₁} : Finset V) ∈ H.edges)
    (he₂ : ({x, z, u₂} : Finset V) ∈ H.edges)
    (he₃ : ({x, u₁, u₂} : Finset V) ∈ H.edges) :
    (simplexHypergraph 3 3).Embeds H := by
  let f : Fin 4 → V := ![u₂, u₁, z, x]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hu₁₂.symm hij).elim | exact (hzu₂.symm hij).elim |
      exact (hxu₂.symm hij).elim | exact (hu₁₂ hij).elim | exact (hzu₁.symm hij).elim |
      exact (hxu₁.symm hij).elim | exact (hzu₂ hij).elim | exact (hzu₁ hij).elim |
      exact (hxz.symm hij).elim | exact (hxu₂ hij).elim | exact (hxu₁ hij).elim |
      exact (hxz hij).elim
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := mem_edges_simplexHypergraph_iff.mp he
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  rcases hi_cases with rfl | rfl | rfl
  · have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have hEq : ({1, 2, 3} : Finset (Fin 4)).image f = {x, z, u₁} := by
      ext w
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, f, Matrix.cons_val_one, Matrix.cons_val]
      tauto
    rwa [herase, hEq]
  · have herase : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have hEq : ({0, 2, 3} : Finset (Fin 4)).image f = {x, z, u₂} := by
      ext w
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, f, Matrix.cons_val_zero, Matrix.cons_val]
      tauto
    rwa [herase, hEq]
  · have herase : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have hEq : ({0, 1, 3} : Finset (Fin 4)).image f = {x, u₁, u₂} := by
      ext w
      simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.isValue, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      tauto
    rwa [herase, hEq]

/-- Explicit stepping-up Ramsey bound $(m!)^2$ for finding an $m$-vertex independent set in any
$H^3_3$-free $3$-uniform hypergraph. -/
private def ramseyBound : ℕ → ℕ
  | 0 => 1
  | m + 1 => (m + 1) ^ 2 * ramseyBound m

private lemma one_le_ramseyBound (m : ℕ) : 1 ≤ ramseyBound m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    dsimp [ramseyBound]
    exact Nat.le_mul_of_pos_left _ (by positivity) |>.trans' ih

private lemma ramseyBound_le_pow (m : ℕ) : ramseyBound m ≤ m ^ (2 * m) := by
  induction m with
  | zero => simp [ramseyBound]
  | succ m ih =>
    calc ramseyBound (m + 1)
        = (m + 1) ^ 2 * ramseyBound m := rfl
      _ ≤ (m + 1) ^ 2 * m ^ (2 * m) := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) ^ 2 * (m + 1) ^ (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _)
      _ = (m + 1) ^ (2 + 2 * m) := (pow_add (m + 1) 2 (2 * m)).symm
      _ = (m + 1) ^ (2 * (m + 1)) := by ring_nf

/-- Greedy invariant step: given a disjoint pair `(A, U)` where `A` is independent, no pair in `A`
completes an `H`-edge with any vertex in `U`, and `d * ((m + 1) * ramseyBound m) ≤ #U` with
`#A + d = m + 1`, `A ∪ U` contains an `(m + 1)`-element independent set whenever every subset of
size `ramseyBound m` contains an `m`-element independent set. -/
private lemma exists_indep_of_not_embeds_H33_step {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : ¬ (simplexHypergraph 3 3).Embeds H) {m : ℕ}
    (ih : ∀ B : Finset V, ramseyBound m ≤ #B → ∃ I ⊆ B, #I = m ∧ ∀ e ∈ H.edges, ¬ e ⊆ I) :
    ∀ (d : ℕ) (A U : Finset V),
      #A + d = m + 1 →
      Disjoint A U →
      (∀ e ∈ H.edges, ¬ e ⊆ A) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ u ∈ U, ({x, y, u} : Finset V) ∉ H.edges) →
      d * ((m + 1) * ramseyBound m) ≤ #U →
      ∃ I ⊆ A ∪ U, #I = m + 1 ∧ ∀ e ∈ H.edges, ¬ e ⊆ I := by
  intro d
  induction d with
  | zero =>
    intro A U hAd _ hindA _ _
    exact ⟨A, Finset.subset_union_left, by omega, hindA⟩
  | succ d ihd =>
    intro A U hAd hdisj hindA hpair hcardU
    have hR1 : 1 ≤ ramseyBound m := one_le_ramseyBound m
    have hAm : #A ≤ m := by omega
    have hU_pos : 0 < #U := by
      have hpos : 0 < (d + 1) * ((m + 1) * ramseyBound m) := by positivity
      omega
    obtain ⟨z, hzU⟩ := Finset.card_pos.mp hU_pos
    let U' : Finset V := U.erase z
    let B : V → Finset V := fun x ↦ U'.filter fun u ↦ ({x, z, u} : Finset V) ∈ H.edges
    by_cases hbig : ∃ x ∈ A, ramseyBound m ≤ #(B x)
    · obtain ⟨x, hxA, hxB⟩ := hbig
      obtain ⟨I₀, hI₀_sub, hI₀_card, hI₀_ind⟩ := ih (B x) hxB
      have hI₀_U' : I₀ ⊆ U' := hI₀_sub.trans (Finset.filter_subset _ _)
      have hI₀_U : I₀ ⊆ U := hI₀_U'.trans (Finset.erase_subset z U)
      have hx_notU : x ∉ U := Finset.disjoint_left.mp hdisj hxA
      have hx_notI₀ : x ∉ I₀ := fun hxI ↦ hx_notU (hI₀_U hxI)
      refine ⟨insert x I₀, ?_, ?_, ?_⟩
      · refine Finset.insert_subset (Finset.mem_union_left _ hxA) ?_
        exact hI₀_U.trans Finset.subset_union_right
      · rw [Finset.card_insert_of_notMem hx_notI₀, hI₀_card]
      · intro e he he_sub
        by_cases hxe : x ∈ e
        · have herase_card : #(e.erase x) = 2 := by
            rw [Finset.card_erase_of_mem hxe, H.edge_card e he]
          obtain ⟨u₁, u₂, hu₁₂, herase_eq⟩ := Finset.card_eq_two.mp herase_card
          have he_eq : e = {x, u₁, u₂} := by
            rw [← Finset.insert_erase hxe, herase_eq]
          have hu_mem_I₀ : ∀ u ∈ e.erase x, u ∈ I₀ := by
            intro u hu
            rcases Finset.mem_insert.mp (he_sub (Finset.erase_subset x e hu)) with rfl | huI
            · exact ((Finset.mem_erase.mp hu).1 rfl).elim
            · exact huI
          have hu₁B : u₁ ∈ B x :=
            hI₀_sub (hu_mem_I₀ u₁ (herase_eq ▸ Finset.mem_insert_self u₁ {u₂}))
          have hu₂B : u₂ ∈ B x := hI₀_sub
            (hu_mem_I₀ u₂ (herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
          have hu₁U' : u₁ ∈ U' := (Finset.mem_filter.mp hu₁B).1
          have hu₂U' : u₂ ∈ U' := (Finset.mem_filter.mp hu₂B).1
          have he₁ : ({x, z, u₁} : Finset V) ∈ H.edges := (Finset.mem_filter.mp hu₁B).2
          have he₂ : ({x, z, u₂} : Finset V) ∈ H.edges := (Finset.mem_filter.mp hu₂B).2
          have hxz : x ≠ z := fun h ↦ hx_notU (h ▸ hzU)
          have hxu₁ : x ≠ u₁ := fun h ↦ hx_notU (h ▸ Finset.erase_subset z U hu₁U')
          have hxu₂ : x ≠ u₂ := fun h ↦ hx_notU (h ▸ Finset.erase_subset z U hu₂U')
          have hzu₁ : z ≠ u₁ := fun h ↦ (Finset.mem_erase.mp hu₁U').1 h.symm
          have hzu₂ : z ≠ u₂ := fun h ↦ (Finset.mem_erase.mp hu₂U').1 h.symm
          exact hH (embeds_simplexHypergraph_33_of_triple hxz hxu₁ hxu₂ hzu₁ hzu₂ hu₁₂
            he₁ he₂ (he_eq ▸ he))
        · exact hI₀_ind e he fun v hv ↦
            (Finset.mem_insert.mp (he_sub hv)).resolve_left fun hvx ↦ hxe (hvx ▸ hv)
    · push Not at hbig
      let Unext : Finset V := U' \ A.biUnion B
      have hz_notA : z ∉ A := Finset.disjoint_right.mp hdisj hzU
      have hcard_biUnion : #(A.biUnion B) ≤ m * ramseyBound m := by
        calc #(A.biUnion B)
            ≤ ∑ x ∈ A, #(B x) := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ A, ramseyBound m := Finset.sum_le_sum fun x hx ↦ (hbig x hx).le
          _ = #A * ramseyBound m := by simp
          _ ≤ m * ramseyBound m := Nat.mul_le_mul_right _ hAm
      have hcard_Unext : d * ((m + 1) * ramseyBound m) ≤ #Unext := by
        have hU'_split : #U' ≤ #Unext + #(A.biUnion B) := by
          calc #U' = #(Unext ∪ (U' ∩ A.biUnion B)) := by
                rw [Finset.sdiff_union_inter]
            _ ≤ #Unext + #(U' ∩ A.biUnion B) := Finset.card_union_le _ _
            _ ≤ #Unext + #(A.biUnion B) :=
                Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
        have hU_eq : #U' + 1 = #U := Finset.card_erase_add_one hzU
        have hstep : #(A.biUnion B) + 1 ≤ (m + 1) * ramseyBound m := by
          calc #(A.biUnion B) + 1
              ≤ m * ramseyBound m + ramseyBound m := Nat.add_le_add hcard_biUnion hR1
            _ = (m + 1) * ramseyBound m := by ring
        have hmul : (d + 1) * ((m + 1) * ramseyBound m) =
            d * ((m + 1) * ramseyBound m) + (m + 1) * ramseyBound m := Nat.succ_mul _ _
        omega
      have hdisj_next : Disjoint (insert z A) Unext := by
        refine Finset.disjoint_left.mpr fun w hwA hwU ↦ ?_
        have hwU' : w ∈ U' := (Finset.mem_sdiff.mp hwU).1
        rcases Finset.mem_insert.mp hwA with rfl | hw_inA
        · exact (Finset.mem_erase.mp hwU').1 rfl
        · exact Finset.disjoint_left.mp hdisj hw_inA (Finset.erase_subset z U hwU')
      have hind_next : ∀ e ∈ H.edges, ¬ e ⊆ insert z A := by
        intro e he he_sub
        by_cases hze : z ∈ e
        · have herase_card : #(e.erase z) = 2 := by
            rw [Finset.card_erase_of_mem hze, H.edge_card e he]
          obtain ⟨x, y, hxy, herase_eq⟩ := Finset.card_eq_two.mp herase_card
          have he_eq : e = {x, y, z} := by
            have h1 : e = insert z {x, y} := by rw [← Finset.insert_erase hze, herase_eq]
            rw [h1]
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          have hmemA : ∀ v ∈ e.erase z, v ∈ A := by
            intro v hv
            rcases Finset.mem_insert.mp (he_sub (Finset.erase_subset z e hv)) with rfl | hvA
            · exact ((Finset.mem_erase.mp hv).1 rfl).elim
            · exact hvA
          have hxA : x ∈ A := hmemA x (herase_eq ▸ Finset.mem_insert_self x {y})
          have hyA : y ∈ A :=
            hmemA y (herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          exact hpair x hxA y hyA hxy z hzU (he_eq ▸ he)
        · exact hindA e he fun v hv ↦
            (Finset.mem_insert.mp (he_sub hv)).resolve_left fun hvz ↦ hze (hvz ▸ hv)
      have hpair_next :
          ∀ x' ∈ insert z A, ∀ y' ∈ insert z A, x' ≠ y' → ∀ u ∈ Unext,
            ({x', y', u} : Finset V) ∉ H.edges := by
        intro x' hx' y' hy' hxy' u hu
        have huU' : u ∈ U' := (Finset.mem_sdiff.mp hu).1
        have hu_notB : ∀ x ∈ A, u ∉ B x := fun x hx hmem ↦
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨x, hx, hmem⟩)
        rcases Finset.mem_insert.mp hx' with rfl | hx'A <;>
          rcases Finset.mem_insert.mp hy' with rfl | hy'A
        · exact (hxy' rfl).elim
        · intro he
          apply hu_notB y' hy'A
          refine Finset.mem_filter.mpr ⟨huU', ?_⟩
          have hEq : ({y', x', u} : Finset V) = {x', y', u} := by
            ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rwa [hEq]
        · intro he
          exact hu_notB x' hx'A (Finset.mem_filter.mpr ⟨huU', he⟩)
        · exact hpair x' hx'A y' hy'A hxy' u (Finset.erase_subset z U huU')
      obtain ⟨I, hI_sub, hI_card, hI_ind⟩ := ihd (insert z A) Unext
        (by rw [Finset.card_insert_of_notMem hz_notA]; omega)
        hdisj_next hind_next hpair_next hcard_Unext
      refine ⟨I, hI_sub.trans ?_, hI_card, hI_ind⟩
      intro w hw
      rcases Finset.mem_union.mp hw with hwA | hwU
      · rcases Finset.mem_insert.mp hwA with rfl | hw_inA
        · exact Finset.mem_union_right _ hzU
        · exact Finset.mem_union_left _ hw_inA
      · exact Finset.mem_union_right _ (Finset.erase_subset z U (Finset.mem_sdiff.mp hwU).1)

/-- Every $H^3_3$-free $3$-uniform hypergraph on a vertex subset `S` with `ramseyBound m ≤ #S`
contains an $m$-element independent set inside `S`. -/
private lemma exists_indep_of_not_embeds_H33 {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hH : ¬ (simplexHypergraph 3 3).Embeds H) :
    ∀ (m : ℕ) (S : Finset V), ramseyBound m ≤ #S →
      ∃ I ⊆ S, #I = m ∧ ∀ e ∈ H.edges, ¬ e ⊆ I := by
  intro m
  induction m with
  | zero =>
    intro S _
    refine ⟨∅, Finset.empty_subset S, Finset.card_empty, fun e he he_sub ↦ ?_⟩
    have hcard := H.edge_card e he
    rw [Finset.subset_empty.mp he_sub, Finset.card_empty] at hcard
    omega
  | succ m ih =>
    intro S hS
    have hstep := exists_indep_of_not_embeds_H33_step hH ih (m + 1) ∅ S
      (by simp) (Finset.disjoint_empty_left S)
      (fun e he he_sub ↦ by
        have hcard := H.edge_card e he
        rw [Finset.subset_empty.mp he_sub, Finset.card_empty] at hcard; omega)
      (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
      (by simpa [ramseyBound, sq, mul_assoc] using hS)
    rcases hstep with ⟨I, hI_sub, hI_card, hI_ind⟩
    exact ⟨I, by simpa using hI_sub, hI_card, hI_ind⟩

/-- Ramsey lower bound for $H^3_3$: there exists an absolute constant $c > 0$ such that
$f^3_{K^3_3, H^3_3}(n) \ge c \frac{\log n}{\log \log n}$ for all sufficiently large $n$. -/
theorem fox_he_H33_ramsey_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (Real.log n / Real.log (Real.log n)) ≤
        (erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n : ℝ) := by
  let B₀ : ℝ := max 48 (Real.exp 2)
  refine ⟨1 / 8, by positivity, Nat.ceil (Real.exp B₀), fun n hn ↦ ?_⟩
  have hexp_le_n : Real.exp B₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos B₀).trans_le hexp_le_n
  let L : ℝ := Real.log n
  have hB₀_le_L : B₀ ≤ L := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le_n
  have hL_ge48 : 48 ≤ L := (le_max_left 48 (Real.exp 2)).trans hB₀_le_L
  have hexp2_le_L : Real.exp 2 ≤ L := (le_max_right 48 (Real.exp 2)).trans hB₀_le_L
  have hL_pos : 0 < L := by linarith
  let LL : ℝ := Real.log L
  have hLL_ge2 : 2 ≤ LL := (Real.le_log_iff_exp_le hL_pos).mpr hexp2_le_L
  have hLL_pos : 0 < LL := by linarith
  have hlog16_le4 : Real.log 16 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ (4 : ℕ) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h2 4
    exact h16.trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have h8LL_le_L : 8 * LL ≤ L := by
    have hdiv_log : Real.log (L / 16) ≤ L / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hdiv_log
    linarith
  let x : ℝ := (1 / 4 : ℝ) * (L / LL)
  let m : ℕ := Nat.floor x
  have hx_ge2 : 2 ≤ x := by
    have hdiv : 8 ≤ L / LL := (le_div_iff₀ hLL_pos).mpr (by linarith)
    dsimp [x]; linarith
  have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr (by linarith)
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_ge_half : (1 / 8 : ℝ) * (L / LL) ≤ (m : ℝ) := by
    have hlt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have h1 : (1 / 8 : ℝ) * (L / LL) = x / 2 := by dsimp [x]; ring
    linarith
  have hm_le_L : (m : ℝ) ≤ L := by
    have hx_le : x ≤ L / 8 := by
      have hdiv : L / LL ≤ L / 2 :=
        div_le_div_of_nonneg_left hL_pos.le (by positivity) hLL_ge2
      dsimp [x]; linarith
    linarith
  have hlogm_le_LL : Real.log (m : ℝ) ≤ LL := Real.log_le_log hm_pos_R hm_le_L
  have hpow_le_n : m ^ (2 * m) ≤ n := by
    have hprod : 2 * (m : ℝ) * Real.log (m : ℝ) ≤ L := by
      calc 2 * (m : ℝ) * Real.log (m : ℝ)
          ≤ 2 * (m : ℝ) * LL :=
            mul_le_mul_of_nonneg_left hlogm_le_LL (by positivity)
        _ ≤ 2 * x * LL :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_x (by positivity))
              hLL_pos.le
        _ = L / 2 := by
            dsimp [x]
            field_simp [hLL_pos.ne']
            ring
        _ ≤ L := by linarith
    have hexp_pow : ((m ^ (2 * m) : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc ((m ^ (2 * m) : ℕ) : ℝ)
          = (m : ℝ) ^ (2 * m) := Nat.cast_pow m (2 * m)
        _ = (Real.exp (Real.log (m : ℝ))) ^ (2 * m) := by rw [Real.exp_log hm_pos_R]
        _ = Real.exp (((2 * m : ℕ) : ℝ) * Real.log (m : ℝ)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (2 * (m : ℝ) * Real.log (m : ℝ)) := by push_cast; ring_nf
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hprod
        _ = (n : ℝ) := Real.exp_log hn_pos
    exact_mod_cast hexp_pow
  have hmn : m ≤ n := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ (2 * m) := Nat.pow_le_pow_right hm_ge1 (by omega)
      _ ≤ n := hpow_le_n
  have hram_le_n : ramseyBound m ≤ n := (ramseyBound_le_pow m).trans hpow_le_n
  have hm_le_er : m ≤ erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n := by
    refine le_erdosRogersNumber_of_forall (complete 3 (Fin 3)) (simplexHypergraph 3 3) hmn ?_
    intro H hH
    obtain ⟨W, _, hW_card, hW_ind⟩ :=
      exists_indep_of_not_embeds_H33 hH m Finset.univ
        (by simpa [Finset.card_univ, Fintype.card_fin] using hram_le_n)
    exact ⟨W, hW_card, not_complete_embeds_restrict_iff.mpr hW_ind⟩
  exact hm_ge_half.trans (by exact_mod_cast hm_le_er)

/-- Combined lower, comparison, and upper bounds for $f^3_{K^3_3, H^3_3}(n)$ and
$f^3_{H^3_2, H^3_3}(n)$: there exist constants $c_1, c_2 > 0$ such that for all sufficiently large
$n$,
$c_1 \frac{\log n}{\log \log n} \le f^3_{K^3_3, H^3_3}(n) \le f^3_{H^3_2, H^3_3}(n) \le
c_2 \log n$. -/
theorem erdosRogersNumber_H32_H33_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ * (Real.log n / Real.log (Real.log n)) ≤
        (erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n : ℝ) ∧
      (erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n : ℝ) ≤
        (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ∧
      (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ≤
        c₂ * Real.log n := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ := fox_he_H33_ramsey_lower
  obtain ⟨c₂, hc₂, N₂, hN₂⟩ := erdosRogersNumber_H32_H33_upper
  refine ⟨c₁, c₂, hc₁, hc₂, max N₁ N₂, fun n hn ↦ ⟨hN₁ n ((le_max_left _ _).trans hn),
    by exact_mod_cast erdosRogersNumber_H33_comparison n,
    hN₂ n ((le_max_right _ _).trans hn)⟩⟩

/-- Any growth function `g : ℕ → ℝ` capturing the exact asymptotic order of
$f^3_{H^3_2, H^3_3}(n)$ (`IsExactOrderSimplex32 g`) necessarily lies between constant multiples of
$\frac{\log n}{\log \log n}$ and $\log n$ for all sufficiently large $n$. -/
theorem isExactOrderSimplex32_sandwich {g : ℕ → ℝ} (hg : IsExactOrderSimplex32 g) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      a₁ * (Real.log n / Real.log (Real.log n)) ≤ g n ∧ g n ≤ a₂ * Real.log n := by
  rw [isExactOrderSimplex32_def] at hg
  obtain ⟨d₁, d₂, hd₁, hd₂, N₁, hN₁⟩ := hg
  obtain ⟨c₁, c₂, hc₁, hc₂, N₂, hN₂⟩ := erdosRogersNumber_H32_H33_bounds
  refine ⟨c₁ / d₂, c₂ / d₁, by positivity, by positivity, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hlo_g, hhi_g⟩ := hN₁ n ((le_max_left _ _).trans hn)
  obtain ⟨hlo_er, hmid_er, hhi_er⟩ := hN₂ n ((le_max_right _ _).trans hn)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd₂]
    linarith [mul_comm d₂ (g n)]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd₁]
    linarith [mul_comm (g n) d₁]

end FoxHeRamseyLower

/-! ### 3. Concrete Witness Properties and Joint Main-Theorems Non-Vacuity -/

section JointNonVacuity

/-- The $5$-vertex, $4$-edge cyclic $3$-graph `figShadowSource` is $2$-tightly connected. -/
theorem isTightlyConnected_figShadowSource :
    IsTightlyConnected figShadowSource 2 := by
  rw [isTightlyConnected_iff, congrArg UniformHypergraph.edges figShadowSource_def]
  exact ⟨4, ![({0, 1, 2} : Finset (Fin 5)), {1, 2, 3}, {2, 3, 4}, {3, 4, 0}],
    by decide, by decide, by decide⟩

/-- The $5$-vertex, $4$-edge one-step blowup `figBlowupK33` is a subgraph of an iterated blowup of
`complete 3 (Fin 3)`. -/
theorem isSubgraphOfIteratedBlowup_figBlowupK33 :
    IsSubgraphOfIteratedBlowup (complete 3 (Fin 3)) figBlowupK33 :=
  isSubgraphOfIteratedBlowup_of_embeds figBlowupK33_isIteratedBlowup
    (embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_id _⟩⟩)

/-- Every nonempty-edge subgraph $H$ of the $2$-shadow of $K^3_3$ (`complete 3 (Fin 3)`) satisfies
the balanced density inequality $e(H) / (v(H) - 1) \le e(\partial_2 K^3_3) / (v(K^3_3) - 1)$. -/
theorem balanced_shadowGraph_complete_three_subgraphs :
    ∀ H : (shadowGraph (complete 3 (Fin 3))).Subgraph, H.edgeSet.Nonempty →
      (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
        ((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
          ((Fintype.card (Fin 3) : ℝ) - 1) := by
  intro H hH
  have hle : (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
      betaExp (complete 3 (Fin 3)) := le_betaExp_of_subgraph (complete 3 (Fin 3)) hH
  have htop : shadowGraph (complete 3 (Fin 3)) = ⊤ := by
    ext u v
    rw [shadowGraph_adj_iff, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, Finset.univ, by rw [mem_edges_complete]; decide,
      Finset.mem_univ u, Finset.mem_univ v⟩⟩
  have hncard : (shadowGraph (complete 3 (Fin 3))).edgeSet.ncard = 3 := by
    rw [htop, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [betaExp_and_alphaExp_complete_three.1] at hle
  rw [hncard, Fintype.card_fin]
  linarith

/-- Joint intended-domain non-vacuity verification: the six concrete non-degenerate $3$-uniform
hypergraphs `complete 3 (Fin 3)`, `figBlowupK33`, `simplexHypergraph 3 2`,
`simplexHypergraph 3 3`, `figShadowSource`, and `complete 3 (Fin 4)` simultaneously inhabit the
hypotheses and conclusions of the polynomial iterated-blowup lower bound, the $2$-tightly
connected upper bound, the balanced $2$-shadow improvement with strict exponent separation, the
$k$-shadow-homomorphism upper bound, and the simplex Erdős–Rogers bounds. -/
theorem joint_main_theorems_nonvacuity :
    (#figBlowupK33.edges = 4 ∧
      IsSubgraphOfIteratedBlowup (complete 3 (Fin 3)) figBlowupK33 ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (n : ℝ) ^ c ≤ (erdosRogersNumber (complete 3 (Fin 3)) figBlowupK33 n : ℝ)) ∧
    (IsTightlyConnected figShadowSource 2 ∧
      IsShadowHomomorphic 2 figShadowSource (complete 3 (Fin 3)) ∧
      ¬ ∃ φ : Fin 5 → Fin 3, figShadowSource.IsHom (complete 3 (Fin 3)) φ) ∧
    ((∀ H : (shadowGraph (complete 3 (Fin 3))).Subgraph, H.edgeSet.Nonempty →
        (H.edgeSet.ncard : ℝ) / ((H.verts.ncard : ℝ) - 1) ≤
          ((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
            ((Fintype.card (Fin 3) : ℝ) - 1)) ∧
      ((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
        ((Fintype.card (Fin 3) : ℝ) - 1) < alphaExp (complete 3 (Fin 3)) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (erdosRogersNumber (complete 3 (Fin 3)) figShadowSource n : ℝ) ≤
          c₁ * (Real.log n) ^ (((shadowGraph (complete 3 (Fin 3))).edgeSet.ncard : ℝ) /
            ((Fintype.card (Fin 3) : ℝ) - 1)) ∧
        (erdosRogersNumber (complete 3 (Fin 3)) figShadowSource n : ℝ) ≤
          c₂ * (Real.log n) ^ (alphaExp (complete 3 (Fin 3)))) ∧
    (¬ IsShadowHomomorphic 2 (complete 3 (Fin 4)) (complete 3 (Fin 3)) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (erdosRogersNumber (complete 3 (Fin 3)) (complete 3 (Fin 4)) n : ℝ) ≤
          c * Real.log n) ∧
    (¬ IsShadowHomomorphic 2 (simplexHypergraph 3 3) (simplexHypergraph 3 2) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c₁ * (Real.log n / Real.log (Real.log n)) ≤
          (erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n : ℝ) ∧
        (erdosRogersNumber (complete 3 (Fin 3)) (simplexHypergraph 3 3) n : ℝ) ≤
          (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ∧
        (erdosRogersNumber (simplexHypergraph 3 2) (simplexHypergraph 3 3) n : ℝ) ≤
          c₂ * Real.log n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨figBlowupK33_card_verts_and_edges.2, isSubgraphOfIteratedBlowup_figBlowupK33,
      erdosRogersNumber_ge_pow_of_isSubgraphOfIteratedBlowup (by decide : 2 ≤ 3)
        isSubgraphOfIteratedBlowup_figBlowupK33⟩
  · exact ⟨isTightlyConnected_figShadowSource, isShadowHomomorphic_two_figShadowSource,
      not_exists_isHom_figShadowSource⟩
  · have hK33_nonempty : (complete 3 (Fin 3)).edges.Nonempty :=
      ⟨Finset.univ, by rw [mem_edges_complete]; decide⟩
    obtain ⟨c₁, hc₁, hbal_ub⟩ := erdosRogersNumber_le_log_pow_shadowRatio_of_tightlyConnected
      (complete 3 (Fin 3)) balanced_shadowGraph_complete_three_subgraphs
    obtain ⟨N₁, hN₁⟩ :=
      hbal_ub figShadowSource isTightlyConnected_figShadowSource not_exists_isHom_figShadowSource
    obtain ⟨c₂, hc₂, halpha_ub⟩ :=
      erdosRogersNumber_le_log_pow_alphaExp (by decide : 3 ≤ 3) (complete 3 (Fin 3))
    obtain ⟨N₂, hN₂⟩ :=
      halpha_ub figShadowSource isTightlyConnected_figShadowSource not_exists_isHom_figShadowSource
    exact ⟨balanced_shadowGraph_complete_three_subgraphs,
      shadowRatio_lt_alphaExp_of_balanced (complete 3 (Fin 3)) hK33_nonempty
        balanced_shadowGraph_complete_three_subgraphs,
      c₁, c₂, hc₁, hc₂, max N₁ N₂, fun n hn ↦
        ⟨hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  · have hnot_hom : ¬ IsShadowHomomorphic 2 (complete 3 (Fin 4)) (complete 3 (Fin 3)) :=
      not_isShadowHomomorphic_complete_succ (r := 3) (s := 3) (by decide) (by decide)
    obtain ⟨c, hc, hshad_ub⟩ := erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic
      (r := 3) (k := 2) (by decide) (by decide) (complete 3 (Fin 3))
    obtain ⟨N₀, hN₀⟩ := hshad_ub (complete 3 (Fin 4)) hnot_hom
    refine ⟨hnot_hom, c, hc, N₀, fun n hn ↦ ?_⟩
    have h := hN₀ n hn
    have hexp : (1 : ℝ) / ((2 : ℕ) - 1 : ℝ) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at h
  · exact ⟨not_isShadowHomomorphic_simplex_succ (r := 3) (t := 2) (by decide) (by decide)
      (by decide), erdosRogersNumber_H32_H33_bounds⟩

end JointNonVacuity

end Papers.arxiv_2504_03138
