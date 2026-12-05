module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.TreeBipartitions
import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Folded Hypercube Example and Star Tree Reduction

This module formalizes `ex:Bell-2-color-indep` and Section 5.1 (Stars) of `arXiv:2512.10177v1`:

1. `bellGraphBotTwoIsoFoldedCube`: for `1 ≤ m`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is
   isomorphic to `foldedCubeGraph m`.
2. `isRegularOfDegree_bellGraph_bot_two`, `isRegularOfDegree_bellGraph_bot_two_iff`,
   `isRegularOfDegree_bellGraph_bot_two_of_le_two`, and `card_edgeFinset_bellGraph_bot_two`:
   for `3 ≤ m`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is `m`-regular with `m * 2 ^ (m - 2)`
   edges (whereas it is `0`-regular at `m = 1` and `1`-regular at `m = 2`).
3. `bellGraphStarIsoBellBotTwo`, `bellGraphStarIsoFoldedCube`, and
   `isRegularOfDegree_bellGraph_star`: for a star `starGraph c` on `n ≥ 2` vertices,
   `bellGraph (starGraph c) 3 ≃g bellGraph (⊥ : SimpleGraph (Fin (n - 1))) 2 ≃g`
   `foldedCubeGraph (n - 1)`, which is `(n - 1)`-regular for `4 ≤ n`.
4. `exists_eq_starGraph_of_card_treeSmallerPart_eq_one`, `card_treeSmallerPart_starGraph`, and
   `starGraph_iso_of_card_eq`: characterizing `|X| = 1` trees (`n ≥ 2`) as stars.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### `ex:Bell-2-color-indep` and Section 5.1 (Stars) -/

/-- `ex:Bell-2-color-indep`: for `1 ≤ m`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is isomorphic to
the folded hypercube `foldedCubeGraph m`. -/
noncomputable def bellGraphBotTwoIsoFoldedCube (m : ℕ) (hm : 1 ≤ m) :
    bellGraph (⊥ : SimpleGraph (Fin m)) 2 ≃g foldedCubeGraph m :=
  let v₀ : Fin m := ⟨m - 1, by omega⟩
  let toCube : StablePartition (⊥ : SimpleGraph (Fin m)) 2 → (Fin (m - 1) → Bool) :=
    fun P i ↦ by classical exact decide (⟨i.1, by omega⟩ ∉ P.partOf v₀)
  let ofCube : (Fin (m - 1) → Bool) → StablePartition (⊥ : SimpleGraph (Fin m)) 2 :=
    fun x ↦
      let S₁ : Set (Fin m) := {j | if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}
      let S₂ : Set (Fin m) := {j | if h : j.val < m - 1 then x ⟨j.val, h⟩ = true else False}
      stablePartitionOfTwoSets S₁ S₂
        (Set.disjoint_left.mpr fun j h1 h2 ↦ by
          dsimp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2
          split_ifs at h1 h2
          exact Bool.false_ne_true (h1.symm.trans h2))
        (fun j ↦ by
          dsimp only [S₁, S₂, Set.mem_ofPred_eq]
          by_cases hj : j.val < m - 1
          · simp only [hj, ↓reduceDIte]; cases x ⟨j.val, hj⟩ <;> simp
          · left; simp [hj])
        (fun _ _ _ _ _ hadj ↦ hadj)
        (fun _ _ _ _ _ hadj ↦ hadj)
  have hofCube_parts : ∀ x : Fin (m - 1) → Bool,
      (ofCube x).parts =
        ({j : Fin m | if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}) ::ₘ
        ({j : Fin m | if h : j.val < m - 1 then x ⟨j.val, h⟩ = true else False}) ::ₘ 0 :=
    fun _ ↦ parts_stablePartitionOfTwoSets _ _ _ _ _ _
  have hofCube_partOf_v₀ : ∀ x : Fin (m - 1) → Bool,
      (ofCube x).partOf v₀ =
        {j : Fin m | if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True} :=
    fun x ↦ StablePartition.partOf_eq_of_mem _
      (hofCube_parts x ▸ Multiset.mem_cons_self _ _) (by simp [v₀])
  have hleft : Function.LeftInverse ofCube toCube := fun P ↦ by
    obtain ⟨R, hPparts, hR⟩ := P.exists_cons_partOf v₀
    have hRc : R.card = 1 := by
      have hc := congr_arg Multiset.card hPparts
      rw [P.card_parts, Multiset.card_cons] at hc; omega
    obtain ⟨S, rfl⟩ := Multiset.card_eq_one.mp hRc
    have hdisj := (hR S (Multiset.mem_cons_self _ _)).2
    have hS : S = (P.partOf v₀)ᶜ := by
      ext j; constructor
      · exact fun hj ↦ Set.disjoint_right.mp hdisj hj
      · intro hj
        obtain ⟨t, ht, hjt⟩ := P.exists_mem j
        rw [hPparts, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact False.elim (hj hjt)
        · exact hjt
    refine StablePartition.ext ?_
    have hP0 : P.partOf v₀ =
        {j : Fin m | if h : j.val < m - 1 then toCube P ⟨j.val, h⟩ = false else True} := by
      ext j; simp only [Set.mem_ofPred_eq, toCube]
      split_ifs with hj
      · simp
      · have hjv : j = v₀ := Fin.ext (by have := j.isLt; dsimp [v₀]; omega)
        subst hjv; exact iff_of_true (P.mem_partOf_self v₀) trivial
    have hSc : (P.partOf v₀)ᶜ =
        {j : Fin m | if h : j.val < m - 1 then toCube P ⟨j.val, h⟩ = true else False} := by
      rw [hP0]; ext j; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs with hj
      · cases toCube P ⟨j.val, hj⟩ <;> simp
      · simp
    rw [hofCube_parts, ← hP0, ← hSc, ← hS, hPparts]
    rfl
  have hright : Function.RightInverse ofCube toCube := fun x ↦ by
    funext i
    simp only [toCube, hofCube_partOf_v₀, Set.mem_ofPred_eq, i.isLt, ↓reduceDIte, Fin.eta]
    cases x i <;> rfl
  { toEquiv := ⟨toCube, ofCube, hleft, hright⟩
    map_rel_iff' := by
      have hadj_of : ∀ x y : Fin (m - 1) → Bool,
          (bellGraph (⊥ : SimpleGraph (Fin m)) 2).Adj (ofCube x) (ofCube y) ↔
            (foldedCubeGraph m).Adj x y := fun x y ↦ by
        rw [bellGraph_adj]
        constructor
        · rintro ⟨v, hv⟩
          rw [adjAt_iff] at hv
          obtain ⟨hv_ne, hv_er⟩ := hv
          have hxy : x ≠ y := fun h ↦ hv_ne (congrArg ofCube h)
          by_cases hv0 : v = v₀
          · subst hv0
            have hcard2 : 2 ≤ m := by
              by_contra hlt
              have hm1 : m = 1 := by omega
              subst hm1
              exact hxy (funext fun i ↦ Fin.elim0 i)
            rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
              hofCube_parts, hofCube_parts] at hv_er
            simp only [Multiset.map_cons, Multiset.map_zero] at hv_er
            let S₁x : Set (Fin m) :=
              {j | if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}
            let S₁y : Set (Fin m) :=
              {j | if h : j.val < m - 1 then y ⟨j.val, h⟩ = false else True}
            let S₂y : Set (Fin m) :=
              {j | if h : j.val < m - 1 then y ⟨j.val, h⟩ = true else False}
            have hmem : S₁x \ {v₀} ∈
                ((S₁y \ {v₀}) ::ₘ (S₂y \ {v₀}) ::ₘ 0 : Multiset (Set (Fin m))) :=
              hv_er ▸ Multiset.mem_cons_self _ _
            have hneq1 : S₁x \ {v₀} ≠ S₁y \ {v₀} := fun h ↦ hxy (funext fun i ↦ by
              have hne_i : (⟨i.1, by omega⟩ : Fin m) ≠ v₀ := fun he ↦ by
                have := congrArg Fin.val he; dsimp [v₀] at this; omega
              have hi : (⟨i.1, by omega⟩ : Fin m) ∈ S₁x \ {v₀} ↔
                  (⟨i.1, by omega⟩ : Fin m) ∈ S₁y \ {v₀} := by rw [h]
              simp only [S₁x, S₁y, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                hne_i, not_false_eq_true, and_true, i.isLt, ↓reduceDIte, Fin.eta] at hi
              cases hx : x i <;> cases hy : y i <;> simp_all)
            have hswap : S₁x \ {v₀} = S₂y \ {v₀} :=
              Multiset.mem_singleton.mp ((Multiset.mem_cons.mp hmem).resolve_left hneq1)
            have hy_ant : y = cubeAntipode x := funext fun i ↦ by
              have hne_i : (⟨i.1, by omega⟩ : Fin m) ≠ v₀ := fun he ↦ by
                have := congrArg Fin.val he; dsimp [v₀] at this; omega
              have hi : (⟨i.1, by omega⟩ : Fin m) ∈ S₁x \ {v₀} ↔
                  (⟨i.1, by omega⟩ : Fin m) ∈ S₂y \ {v₀} := by rw [hswap]
              simp only [S₁x, S₂y, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                hne_i, not_false_eq_true, and_true, i.isLt, ↓reduceDIte, Fin.eta] at hi
              rw [cubeAntipode_apply]; cases hx : x i <;> cases hy : y i <;> simp_all
            exact (foldedCubeGraph_adj m x y).mpr (Or.inr ((isLongCubeEdge_iff m x y).mp
              ((isLongCubeEdge_iff_eq_not hcard2 x y).mpr hy_ant)))
          · have hv_lt : v.val < m - 1 := by
              have := v.isLt
              have hvne : v.val ≠ m - 1 := fun h ↦ hv0 (Fin.ext h)
              omega
            let i₀ : Fin (m - 1) := ⟨v.val, hv_lt⟩
            rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
              hofCube_parts, hofCube_parts] at hv_er
            simp only [Multiset.map_cons, Multiset.map_zero] at hv_er
            let S₁x : Set (Fin m) :=
              {j | if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}
            let S₁y : Set (Fin m) :=
              {j | if h : j.val < m - 1 then y ⟨j.val, h⟩ = false else True}
            let S₂y : Set (Fin m) :=
              {j | if h : j.val < m - 1 then y ⟨j.val, h⟩ = true else False}
            have hv0_mem1 : v₀ ∈ S₁x \ {v} :=
              ⟨by simp [S₁x, v₀], fun h ↦ hv0 (Set.mem_singleton_iff.mp h).symm⟩
            have hv0_nmem2 : v₀ ∉ S₂y \ {v} := fun h ↦ by simp [S₂y, v₀] at h
            have hmem : S₁x \ {v} ∈
                ((S₁y \ {v}) ::ₘ (S₂y \ {v}) ::ₘ 0 : Multiset (Set (Fin m))) :=
              hv_er ▸ Multiset.mem_cons_self _ _
            have h11 : S₁x \ {v} = S₁y \ {v} := (Multiset.mem_cons.mp hmem).resolve_right fun h ↦
              hv0_nmem2 ((Multiset.mem_singleton.mp h) ▸ hv0_mem1)
            have hdiff : ∀ j : Fin (m - 1), j ≠ i₀ → x j = y j := fun j hj ↦ by
              have hjv : (⟨j.1, by omega⟩ : Fin m) ≠ v := fun h ↦ hj (Fin.ext (by
                have := congrArg Fin.val h; simpa [i₀] using this))
              have hmem_j : (⟨j.1, by omega⟩ : Fin m) ∈ S₁x \ {v} ↔
                  (⟨j.1, by omega⟩ : Fin m) ∈ S₁y \ {v} := by rw [h11]
              simp only [S₁x, S₁y, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                hjv, not_false_eq_true, and_true, j.isLt, ↓reduceDIte, Fin.eta] at hmem_j
              cases hx : x j <;> cases hy : y j <;> simp_all
            have hxi : x i₀ ≠ y i₀ := fun h ↦ hxy (funext fun j ↦
              if hj : j = i₀ then hj ▸ h else hdiff j hj)
            exact (foldedCubeGraph_adj m x y).mpr (Or.inl
              (hypercubeGraph_adj_iff_hammingDist_eq_one.mp ⟨i₀, hxi, hdiff⟩))
        · intro hadj
          rw [foldedCubeGraph_adj] at hadj
          rcases hadj with h1 | ⟨hne, hd⟩
          · rw [← hypercubeGraph_adj_iff_hammingDist_eq_one, hypercubeGraph_adj] at h1
            obtain ⟨i, hxi, hdiff⟩ := h1
            let v : Fin m := ⟨i.1, by omega⟩
            refine ⟨v, (adjAt_iff).mpr ⟨fun h ↦ hxi ?_, ?_⟩⟩
            · have hc := congr_arg (fun P ↦ toCube P i) h
              simpa [hright x, hright y] using hc
            · rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
                hofCube_parts, hofCube_parts]
              simp only [Multiset.map_cons, Multiset.map_zero]
              have h1eq : ({j : Fin m |
                    if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}) \ {v} =
                  ({j : Fin m |
                    if h : j.val < m - 1 then y ⟨j.val, h⟩ = false else True}) \ {v} := by
                ext j; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
                refine and_congr_left fun hjv ↦ ?_
                split_ifs with hj
                · have hjne : (⟨j.val, hj⟩ : Fin (m - 1)) ≠ i := fun h ↦ hjv (Fin.ext (by
                    have := congrArg Fin.val h; simpa [v] using this))
                  rw [hdiff _ hjne]
                · rfl
              have h2eq : ({j : Fin m |
                    if h : j.val < m - 1 then x ⟨j.val, h⟩ = true else False}) \ {v} =
                  ({j : Fin m |
                    if h : j.val < m - 1 then y ⟨j.val, h⟩ = true else False}) \ {v} := by
                ext j; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
                refine and_congr_left fun hjv ↦ ?_
                split_ifs with hj
                · have hjne : (⟨j.val, hj⟩ : Fin (m - 1)) ≠ i := fun h ↦ hjv (Fin.ext (by
                    have := congrArg Fin.val h; simpa [v] using this))
                  rw [hdiff _ hjne]
                · rfl
              rw [h1eq, h2eq]
          · have hcard2 : 2 ≤ m := by
              by_contra hlt; have hm1 : m = 1 := by omega
              subst hm1; exact hne (funext fun i ↦ Fin.elim0 i)
            have hy_ant : y = cubeAntipode x :=
              (isLongCubeEdge_iff_eq_not hcard2 x y).mp ((isLongCubeEdge_iff m x y).mpr ⟨hne, hd⟩)
            refine ⟨v₀, (adjAt_iff).mpr
              ⟨fun h ↦ hne (by simpa [hright x, hright y] using congrArg toCube h), ?_⟩⟩
            rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def,
              hofCube_parts, hofCube_parts, hy_ant]
            simp only [Multiset.map_cons, Multiset.map_zero]
            have hs1 : ({j : Fin m |
                  if h : j.val < m - 1 then x ⟨j.val, h⟩ = false else True}) \ {v₀} =
                ({j : Fin m |
                  if h : j.val < m - 1 then cubeAntipode x ⟨j.val, h⟩ = true else False}) \
                    {v₀} := by
              ext j
              simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                cubeAntipode_apply]
              refine and_congr_left fun hjv ↦ ?_
              split_ifs with hj
              · cases x ⟨j.val, hj⟩ <;> simp
              · exact absurd (Fin.ext (by have := j.isLt; dsimp [v₀]; omega)) hjv
            have hs2 : ({j : Fin m |
                  if h : j.val < m - 1 then x ⟨j.val, h⟩ = true else False}) \ {v₀} =
                ({j : Fin m |
                  if h : j.val < m - 1 then cubeAntipode x ⟨j.val, h⟩ = false else True}) \
                    {v₀} := by
              ext j
              simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
                cubeAntipode_apply]
              refine and_congr_left fun hjv ↦ ?_
              split_ifs with hj
              · cases x ⟨j.val, hj⟩ <;> simp
              · exact absurd (Fin.ext (by have := j.isLt; dsimp [v₀]; omega)) hjv
            rw [hs1, hs2, Multiset.cons_swap]
      intro P Q
      have hPQ := hadj_of (toCube P) (toCube Q)
      simpa [hleft P, hleft Q] using hPQ.symm }

/-- For `3 ≤ m`, `foldedCubeGraph m` is `m`-regular. -/
theorem isRegularOfDegree_foldedCubeGraph {m : ℕ} (hm : 3 ≤ m) :
    (foldedCubeGraph m).IsRegularOfDegree m := fun x ↦ by
  have hnf : (foldedCubeGraph m).neighborFinset x =
      insert (cubeAntipode x) ((hypercubeGraph (m - 1)).neighborFinset x) := by
    ext y
    simp only [mem_neighborFinset, foldedCubeGraph_adj, Finset.mem_insert,
      hypercubeGraph_adj_iff_hammingDist_eq_one]
    rw [← isLongCubeEdge_iff m x y, isLongCubeEdge_iff_eq_not (by omega : 2 ≤ m)]
    exact or_comm
  have hnotmem : cubeAntipode x ∉ (hypercubeGraph (m - 1)).neighborFinset x := by
    rw [mem_neighborFinset, hypercubeGraph_adj_iff_hammingDist_eq_one, ← dist_hypercubeGraph,
      dist_cubeAntipode]
    omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotmem,
    card_neighborFinset_eq_degree, degree_hypercubeGraph]
  omega

/-- At `m = 1`, `foldedCubeGraph 1` is `0`-regular. -/
theorem isRegularOfDegree_foldedCubeGraph_one : (foldedCubeGraph 1).IsRegularOfDegree 0 :=
  fun x ↦ by
    have hnf : (foldedCubeGraph 1).neighborFinset x = ∅ := by
      ext y; simp only [mem_neighborFinset, foldedCubeGraph_adj, Finset.notMem_empty, iff_false,
        not_or, not_and]
      refine ⟨?_, fun hne _ ↦ hne (funext fun i ↦ Fin.elim0 i)⟩
      rw [← hypercubeGraph_adj_iff_hammingDist_eq_one]
      intro ⟨i, _⟩; exact Fin.elim0 i
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_empty]

/-- At `m = 2`, `foldedCubeGraph 2` is `1`-regular. -/
theorem isRegularOfDegree_foldedCubeGraph_two : (foldedCubeGraph 2).IsRegularOfDegree 1 :=
  fun x ↦ by
    have hnf : (foldedCubeGraph 2).neighborFinset x = {cubeAntipode x} := by
      ext y; simp only [mem_neighborFinset, foldedCubeGraph_adj, Finset.mem_singleton]
      rw [← isLongCubeEdge_iff 2 x y, isLongCubeEdge_iff_eq_not (by omega : 2 ≤ 2),
        ← hypercubeGraph_adj_iff_hammingDist_eq_one]
      constructor
      · rintro (⟨i, hne, _⟩ | rfl)
        · funext j; fin_cases i; fin_cases j; simp only [cubeAntipode_apply]
          cases hx : x 0 <;> cases hy : y 0 <;> simp_all
        · rfl
      · rintro rfl; right; rfl
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

/-- For `3 ≤ m`, `foldedCubeGraph m` has `m * 2 ^ (m - 2)` edges. -/
theorem card_edgeFinset_foldedCubeGraph {m : ℕ} (hm : 3 ≤ m) :
    (foldedCubeGraph m).edgeFinset.card = m * 2 ^ (m - 2) := by
  have htwo : 2 * (foldedCubeGraph m).edgeFinset.card = 2 ^ (m - 1) * m := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp [(isRegularOfDegree_foldedCubeGraph hm).degree_eq, Fintype.card_pi]
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  rw [hpow, mul_assoc, mul_comm (2 ^ (m - 2)) m] at htwo
  exact Nat.eq_of_mul_eq_mul_left (by omega) htwo

/-- For `3 ≤ m`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is `m`-regular. -/
theorem isRegularOfDegree_bellGraph_bot_two {m : ℕ} (hm : 3 ≤ m)
    [∀ P, Fintype ((bellGraph (⊥ : SimpleGraph (Fin m)) 2).neighborSet P)] :
    (bellGraph (⊥ : SimpleGraph (Fin m)) 2).IsRegularOfDegree m := fun P ↦ by
  let e := bellGraphBotTwoIsoFoldedCube m (by omega)
  rw [← e.degree_eq P]
  exact isRegularOfDegree_foldedCubeGraph hm (e P)

/-- For `3 ≤ m`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` has `m * 2 ^ (m - 2)` edges. -/
theorem card_edgeFinset_bellGraph_bot_two {m : ℕ} (hm : 3 ≤ m)
    [Fintype (bellGraph (⊥ : SimpleGraph (Fin m)) 2).edgeSet] :
    (bellGraph (⊥ : SimpleGraph (Fin m)) 2).edgeFinset.card = m * 2 ^ (m - 2) := by
  rw [(bellGraphBotTwoIsoFoldedCube m (by omega)).card_edgeFinset_eq,
    card_edgeFinset_foldedCubeGraph hm]

/-- For `1 ≤ m ≤ 2`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is `(m - 1)`-regular (`0`-regular at
`m = 1` and `1`-regular at `m = 2`). -/
theorem isRegularOfDegree_bellGraph_bot_two_of_le_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    [∀ P, Fintype ((bellGraph (⊥ : SimpleGraph (Fin m)) 2).neighborSet P)] :
    (bellGraph (⊥ : SimpleGraph (Fin m)) 2).IsRegularOfDegree (m - 1) := fun P ↦ by
  let e := bellGraphBotTwoIsoFoldedCube m hm1
  rw [← e.degree_eq P]
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · exact isRegularOfDegree_foldedCubeGraph_one (e P)
  · exact isRegularOfDegree_foldedCubeGraph_two (e P)

/-- For `1 ≤ m ≤ 2`, `bellGraph (⊥ : SimpleGraph (Fin m)) 2` is not `m`-regular (counterexample to
the `m ≥ 1` claim in `ex:Bell-2-color-indep`). -/
theorem not_isRegularOfDegree_bellGraph_bot_two_of_le_two {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    [∀ P, Fintype ((bellGraph (⊥ : SimpleGraph (Fin m)) 2).neighborSet P)] :
    ¬ (bellGraph (⊥ : SimpleGraph (Fin m)) 2).IsRegularOfDegree m := fun h ↦ by
  let P := (bellGraphBotTwoIsoFoldedCube m hm1).symm (fun _ ↦ false)
  have hdeg0 : (bellGraph (⊥ : SimpleGraph (Fin m)) 2).degree P = m - 1 :=
    isRegularOfDegree_bellGraph_bot_two_of_le_two hm1 hm2 P
  have hdeg1 : (bellGraph (⊥ : SimpleGraph (Fin m)) 2).degree P = m := h P
  omega

/-- Sharp threshold for `ex:Bell-2-color-indep`: for `1 ≤ m`,
`bellGraph (⊥ : SimpleGraph (Fin m)) 2` is `m`-regular if and only if `3 ≤ m`. -/
theorem isRegularOfDegree_bellGraph_bot_two_iff {m : ℕ} (hm : 1 ≤ m)
    [∀ P, Fintype ((bellGraph (⊥ : SimpleGraph (Fin m)) 2).neighborSet P)] :
    (bellGraph (⊥ : SimpleGraph (Fin m)) 2).IsRegularOfDegree m ↔ 3 ≤ m :=
  ⟨fun h ↦ by
    by_contra hlt
    exact not_isRegularOfDegree_bellGraph_bot_two_of_le_two hm (by omega) h,
  fun h ↦ isRegularOfDegree_bellGraph_bot_two h⟩

/-- At `m = 1`, every vertex of `bellGraph (⊥ : SimpleGraph (Fin 1)) 2` has `0` neighbors. -/
theorem ncard_neighborSet_bellGraph_bot_one_two
    (P : StablePartition (⊥ : SimpleGraph (Fin 1)) 2) :
    ((bellGraph (⊥ : SimpleGraph (Fin 1)) 2).neighborSet P).ncard = 0 := by
  classical
  let _ : ∀ Q, Fintype ((bellGraph (⊥ : SimpleGraph (Fin 1)) 2).neighborSet Q) :=
    fun _ ↦ Fintype.ofFinite _
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  exact isRegularOfDegree_bellGraph_bot_two_of_le_two (m := 1) le_rfl (by omega) P

/-- At `m = 2`, every vertex of `bellGraph (⊥ : SimpleGraph (Fin 2)) 2` has `1` neighbor. -/
theorem ncard_neighborSet_bellGraph_bot_two_two
    (P : StablePartition (⊥ : SimpleGraph (Fin 2)) 2) :
    ((bellGraph (⊥ : SimpleGraph (Fin 2)) 2).neighborSet P).ncard = 1 := by
  classical
  let _ : ∀ Q, Fintype ((bellGraph (⊥ : SimpleGraph (Fin 2)) 2).neighborSet Q) :=
    fun _ ↦ Fintype.ofFinite _
  rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  exact isRegularOfDegree_bellGraph_bot_two_of_le_two (m := 2) (by omega) le_rfl P

private noncomputable def starComplIsoBot {V : Type*} [Fintype V] (c : V) :
    (starGraph c).induce ({c}ᶜ : Set V) ≃g (⊥ : SimpleGraph (Fin (Fintype.card V - 1))) := by
  classical
  have hcard : Fintype.card ({c}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_subtype]; simp [Finset.filter_ne']
  exact
    { toEquiv := Fintype.equivFinOfCardEq hcard
      map_rel_iff' := by
        intro x y
        simp only [bot_adj, induce_adj, starGraph_adj, false_iff, not_and, not_or]
        exact fun _ ↦ ⟨x.2, y.2⟩ }

/-- Section 5.1 (Stars): `bellGraph (starGraph c) 3` is isomorphic to
`bellGraph (⊥ : SimpleGraph (Fin (n - 1))) 2`. -/
noncomputable def bellGraphStarIsoBellBotTwo {V : Type*} [Fintype V] (c : V) :
    bellGraph (starGraph c) 3 ≃g bellGraph (⊥ : SimpleGraph (Fin (Fintype.card V - 1))) 2 :=
  (bellGraphUniversalIso isUniversal_starGraph_self 2).trans
    (bellGraphCongr (starComplIsoBot c) 2)

/-- Section 5.1 (Stars): for `2 ≤ n`, `bellGraph (starGraph c) 3 ≃g foldedCubeGraph (n - 1)`. -/
noncomputable def bellGraphStarIsoFoldedCube {V : Type*} [Fintype V] (c : V)
    (hn : 2 ≤ Fintype.card V) :
    bellGraph (starGraph c) 3 ≃g foldedCubeGraph (Fintype.card V - 1) :=
  (bellGraphStarIsoBellBotTwo c).trans
    (bellGraphBotTwoIsoFoldedCube (Fintype.card V - 1) (by omega))

/-- For `4 ≤ n`, `bellGraph (starGraph c) 3` is `(n - 1)`-regular. -/
theorem isRegularOfDegree_bellGraph_star {V : Type*} [Fintype V] (c : V)
    (hn : 4 ≤ Fintype.card V) [∀ P, Fintype ((bellGraph (starGraph c) 3).neighborSet P)] :
    (bellGraph (starGraph c) 3).IsRegularOfDegree (Fintype.card V - 1) := fun P ↦ by
  let e := bellGraphStarIsoFoldedCube c (by omega)
  rw [← e.degree_eq P]
  exact isRegularOfDegree_foldedCubeGraph (by omega) (e P)

/-- A finite tree `T` with `|X| = 1` and `2 ≤ n` is a star graph `starGraph c`. -/
theorem exists_eq_starGraph_of_card_treeSmallerPart_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (hX : (treeSmallerPart hT).card = 1) : ∃ c : V, T = starGraph c := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hX
  refine ⟨c, ?_⟩
  ext u v
  rw [starGraph_adj]
  constructor
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    rcases (isBipartiteWith_treeParts hT).mem_of_adj hadj with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact Or.inl (Finset.mem_singleton.mp (hc ▸ hu))
    · exact Or.inr (Finset.mem_singleton.mp (hc ▸ hv))
  · rintro ⟨hne, hcv⟩
    have hadj_c : ∀ y : V, y ≠ c → T.Adj c y := fun y hy ↦ by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨p, _⟩ := hT.connected.exists_isPath y c
      have hnil := SimpleGraph.Walk.not_nil_of_ne (p := p) hy
      have hyw := p.adj_snd hnil
      have hw : p.snd ∈ treeSmallerPart hT := by
        have hyX : y ∉ treeSmallerPart hT := fun h ↦ hy (Finset.mem_singleton.mp (hc ▸ h))
        have hyY : y ∈ treeLargerPart hT :=
          (Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
            Finset.mem_univ y)).resolve_left hyX
        rcases (isBipartiteWith_treeParts hT).mem_of_adj hyw with ⟨h, _⟩ | ⟨_, h⟩
        · exact False.elim (Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
            h hyY)
        · exact h
      have hwc : p.snd = c := Finset.mem_singleton.mp (hc ▸ hw)
      exact (hwc ▸ hyw).symm
    rcases hcv with rfl | rfl
    · exact hadj_c v hne.symm
    · exact (hadj_c u hne).symm

/-- For `2 ≤ n`, every star graph `starGraph c` satisfies `(treeSmallerPart ...).card = 1`. -/
theorem card_treeSmallerPart_starGraph {V : Type*} [Fintype V] (c : V)
    (hn : 2 ≤ Fintype.card V) :
    (treeSmallerPart (isTree_starGraph c)).card = 1 := by
  classical
  have hcov : ({c} : Finset V) ∪ ({c}ᶜ : Finset V) = Finset.univ := by
    ext v; simp
  have hbip : (starGraph c).IsBipartiteWith (({c} : Finset V) : Set V)
      ((({c}ᶜ : Finset V)) : Set V) := by
    simpa [Finset.coe_compl] using IsBipartiteWith.starGraph (r := c)
  rcases isBipartiteWith_card_eq (isTree_starGraph c) hbip hcov with ⟨h1, _⟩ | ⟨h1, _⟩
  · simpa using h1.symm
  · have hsum := card_treeSmallerPart_add_treeLargerPart (isTree_starGraph c)
    have hle := treeSmallerPart_card_le (isTree_starGraph c)
    simp only [Finset.card_singleton] at h1
    omega

/-- Any two star graphs on finite vertex types of the same cardinality are isomorphic. -/
theorem starGraph_iso_of_card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (hcard : Fintype.card V₁ = Fintype.card V₂) (c₁ : V₁) (c₂ : V₂) :
    Nonempty (starGraph c₁ ≃g starGraph c₂) := by
  classical
  have hsub : Fintype.card ({c₁}ᶜ : Set V₁) = Fintype.card ({c₂}ᶜ : Set V₂) := by
    simp [Fintype.card_subtype, Finset.filter_ne', hcard]
  obtain ⟨e'⟩ := Fintype.truncEquivOfCardEq hsub |>.nonempty
  let f : V₁ → V₂ := fun x ↦ if hx : x = c₁ then c₂ else (e' ⟨x, hx⟩).1
  let g : V₂ → V₁ := fun y ↦ if hy : y = c₂ then c₁ else (e'.symm ⟨y, hy⟩).1
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩⟩
  · intro x; by_cases hx : x = c₁
    · simp [f, g, hx]
    · have hne : (e' ⟨x, hx⟩).1 ≠ c₂ := (e' ⟨x, hx⟩).2
      simp only [f, g, hx, ↓reduceDIte, hne]
      exact congr_arg Subtype.val (e'.symm_apply_apply ⟨x, hx⟩)
  · intro y; by_cases hy : y = c₂
    · simp [f, g, hy]
    · have hne : (e'.symm ⟨y, hy⟩).1 ≠ c₁ := (e'.symm ⟨y, hy⟩).2
      simp only [f, g, hy, ↓reduceDIte, hne]
      exact congr_arg Subtype.val (e'.apply_symm_apply ⟨y, hy⟩)
  · intro x y
    simp only [starGraph_adj, f]
    by_cases hx : x = c₁ <;> by_cases hy : y = c₁
    · simp [hx, hy]
    · have hny : (e' ⟨y, hy⟩).1 ≠ c₂ := (e' ⟨y, hy⟩).2
      simp [hx, hy, Ne.symm hy, hny.symm]
    · have hnx : (e' ⟨x, hx⟩).1 ≠ c₂ := (e' ⟨x, hx⟩).2
      simp [hx, hy, hnx]
    · have hnx : (e' ⟨x, hx⟩).1 ≠ c₂ := (e' ⟨x, hx⟩).2
      have hny : (e' ⟨y, hy⟩).1 ≠ c₂ := (e' ⟨y, hy⟩).2
      simp [hx, hy, hnx, hny]

end Papers.arxiv_2512_10177
