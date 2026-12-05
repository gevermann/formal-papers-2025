module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.MostlySingletons
public import Papers.arxiv_2509_14091.SingletonsPoly
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.FineGrained.Padding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# FPT Membership (Theorem 4) and Logarithmic-Non-Singleton Corollary (Corollary 1)

This module certifies the executable padded product-arena dynamic program and derives:

* `genReach_decidableInExpTime` & `genReach_mem_FPT`: **Theorem 4** (`\label{thm:genReachFPT}`,
  `main.tex:480–530`) — `GenReach` is fixed-parameter tractable in the number of non-singleton
  target sets `G.nonSingletonTargets.card`, decided in time `2^{O(k)} · poly(|G|)`.
* `genReachLogNonSingleton_mem_P`: **Corollary 1** (`main.tex:532–534`) — `GenReach` is in `P`
  when at most `c · log₂ |G|` target sets are non-singleton.
-/

public section

namespace Papers.arxiv_2509_14091

open Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime

/-- Binary bitmask of non-singleton targets containing vertex `u`. -/
@[expose]
def hitMaskBits (G : GenReachGame) (ns : List ℕ) (u : ℕ) : ℕ :=
  ((List.range ns.length).map fun j =>
    if (targetRow G (ns.getD j 0)).getD u false then 2 ^ j else 0).sum

/-- `hitMaskBits` agrees with `hitMask` on the corresponding `Finset` list. -/
theorem hitMaskBits_eq_hitMask (G : GenReachGame) (ns : List ℕ)
    (hns : ∀ i ∈ ns, i < G.numTargets) (u : Fin G.numVerts) :
    hitMaskBits G ns u.val =
      hitMask (ns.attach.map fun i => G.targetSet ⟨i.1, hns i.1 i.2⟩) u := by
  induction ns with
  | nil => simp [hitMaskBits, hitMask_nil]
  | cons i₀ rest ih =>
    have h0 : i₀ < G.numTargets := hns i₀ (by simp)
    have hrest : ∀ i ∈ rest, i < G.numTargets := fun i hi => hns i (by simp [hi])
    simp only [hitMaskBits, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, List.sum_cons, List.getD_cons_zero,
      List.getD_cons_succ, pow_zero, pow_succ', List.attach_cons, hitMask_cons]
    have hbit0 : (targetRow G i₀).getD u.val false = decide (u ∈ G.targetSet ⟨i₀, h0⟩) := by
      rw [targetRow_eq_finsetToBits G ⟨i₀, h0⟩, getD_finsetToBits]
    rw [hbit0]
    have hsum_mul : ((List.range rest.length).map fun j =>
        if (targetRow G (rest.getD j 0)).getD u.val false = true then 2 * 2 ^ j else 0).sum =
        2 * hitMaskBits G rest u.val := by
      rw [hitMaskBits, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      split_ifs <;> ring
    rw [hsum_mul, ih hrest]
    simp only [decide_eq_true_eq]

/-- One step of the Eve-attractor on `prodGame G ns`, represented as a flat bitvector of length
`N * G.numVerts` indexed by `mask * G.numVerts + u`. -/
@[expose]
def prodAttrStepBits (G : GenReachGame) (ns : List ℕ) (N : ℕ) (S : List Bool) : List Bool :=
  let n := G.numVerts
  (List.range (N * n)).map fun idx =>
    let mask := idx / n
    let u := idx % n
    S.getD idx false ||
      if G.isEveBits.getD u false then
        (List.range n).any fun v =>
          G.adjBits.getD (u * n + v) false &&
            S.getD (min N (mask ||| hitMaskBits G ns v) * n + v) false
      else
        (List.range n).all fun v =>
          !G.adjBits.getD (u * n + v) false ||
            S.getD (min N (mask ||| hitMaskBits G ns v) * n + v) false

/-- Full Eve-attractor on `prodGame G ns` (`N * G.numVerts` iterations of `prodAttrStepBits`). -/
@[expose]
def prodAttrBits (G : GenReachGame) (ns : List ℕ) (N : ℕ) (S : List Bool) : List Bool :=
  (prodAttrStepBits G ns N)^[N * G.numVerts] S

/-- Initial bitvector `V × {N - 1}` of length `N * G.numVerts`. -/
@[expose]
def fullMaskLayerBits (n N : ℕ) : List Bool :=
  (List.range (N * n)).map fun idx => decide (idx / n = N - 1)

/-- Filter a flat product bitvector to vertices whose first coordinate equals `t`. -/
@[expose]
def filterVertLayerBits (n N t : ℕ) (S : List Bool) : List Bool :=
  (List.range (N * n)).map fun idx => S.getD idx false && decide (idx % n = t)

/-- Executable padded backward-DP decider on `(G, N)` (correct when
`N = 2 ^ G.nonSingletonTargets.card`). -/
@[expose]
def solveProdDPPad (p : GenReachGame × ℕ) : Bool :=
  let G := p.1
  let N := p.2
  let ns := nonSingletonIndices G
  let ts := uniqueSortedSingletonVerts G
  checkSingletonChainBool G &&
    let init := prodAttrBits G ns N (fullMaskLayerBits G.numVerts N)
    let final := ts.reverse.foldl
      (fun acc t => prodAttrBits G ns N (filterVertLayerBits G.numVerts N t acc)) init
    let m0 := min N (hitMaskBits G ns G.start.val)
    final.getD (m0 * G.numVerts + G.start.val) false

private theorem length_prodAttrStepBits (G : GenReachGame) (ns : List ℕ) (N : ℕ) (S : List Bool) :
    (prodAttrStepBits G ns N S).length = N * G.numVerts := by
  simp [prodAttrStepBits]

private theorem length_prodAttrBits (G : GenReachGame) (ns : List ℕ) (N : ℕ) (S : List Bool)
    (hS : S.length = N * G.numVerts) :
    (prodAttrBits G ns N S).length = N * G.numVerts := by
  have h : ∀ k, ((prodAttrStepBits G ns N)^[k] S).length = N * G.numVerts := by
    intro k
    induction k with
    | zero => exact hS
    | succ k _ => rw [Function.iterate_succ_apply', length_prodAttrStepBits]
  exact h (N * G.numVerts)

private theorem prodAttrStepBits_finsetToBits (G : GenReachGame) (ns : List ℕ)
    (hns : ∀ i ∈ ns, i < G.numTargets)
    (S : Finset (Fin (prodGame G
      (ns.attach.map fun i => G.targetSet ⟨i.1, hns i.1 i.2⟩)).numVerts)) :
    let nsF := ns.attach.map fun i => G.targetSet ⟨i.1, hns i.1 i.2⟩
    prodAttrStepBits G ns (2 ^ ns.length) (finsetToBits (prodGame G nsF) S) =
      finsetToBits (prodGame G nsF) ((prodGame G nsF).attrStep S) := by
  intro nsF
  have hnsF_len : nsF.length = ns.length := by simp [nsF]
  let P := prodGame G nsF
  have hP_verts : P.numVerts = 2 ^ ns.length * G.numVerts := by
    simp only [P, prodGame_numVerts, hnsF_len, Nat.mul_comm]
  refine List.ext_getElem (by
    simp only [prodAttrStepBits, length_finsetToBits, List.length_map, List.length_range]
    exact hP_verts.symm) fun idx hidx _ => ?_
  simp only [prodAttrStepBits, List.length_map, List.length_range] at hidx
  have hidxP : idx < P.numVerts := by rw [hP_verts]; exact hidx
  let x : Fin P.numVerts := ⟨idx, hidxP⟩
  have hmask_lt : idx / G.numVerts < 2 ^ nsF.length := by
    rw [hnsF_len]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hu_lt : idx % G.numVerts < G.numVerts := Nat.mod_lt _ (Fin.pos G.start)
  have hux : vertOf G nsF x = ⟨idx % G.numVerts, hu_lt⟩ := rfl
  have hmx : maskOf G nsF x = ⟨idx / G.numVerts, hmask_lt⟩ := rfl
  simp only [prodAttrStepBits, List.getElem_map, List.getElem_range]
  have hgetS : (finsetToBits P S).getD idx false = decide (x ∈ S) := getD_finsetToBits P S x
  have hgetEve : G.isEveBits.getD (idx % G.numVerts) false = P.isEve x := by
    simpa [P, prodGame_isEve, hux] using G.getD_isEveBits ⟨idx % G.numVerts, hu_lt⟩
  have hstep_rhs : (finsetToBits P (P.attrStep S))[idx]'(by
      rw [length_finsetToBits]; exact hidxP) = decide (x ∈ P.attrStep S) :=
    getElem_finsetToBits P (P.attrStep S) (by rw [length_finsetToBits]; exact hidxP)
  rw [hgetS, hgetEve, hstep_rhs]
  have hnext : ∀ v (hv : v < G.numVerts),
      let m' := (idx / G.numVerts) ||| hitMaskBits G ns v
      min (2 ^ ns.length) m' = m' ∧
      m' < 2 ^ nsF.length ∧
      (finsetToBits P S).getD (min (2 ^ ns.length) m' * G.numVerts + v) false =
        decide (prodVert G nsF ⟨v, hv⟩ ⟨m', by
          have := hitMaskBits_eq_hitMask G ns hns ⟨v, hv⟩
          exact or_lt_two_pow hmask_lt (this ▸ hitMask_lt nsF ⟨v, hv⟩)⟩ ∈ S) := by
    intro v hv
    have hm_eq := hitMaskBits_eq_hitMask G ns hns ⟨v, hv⟩
    have hm_lt : (idx / G.numVerts) ||| hitMaskBits G ns v < 2 ^ nsF.length :=
      or_lt_two_pow hmask_lt (hm_eq ▸ hitMask_lt nsF ⟨v, hv⟩)
    have hmin : min (2 ^ ns.length) ((idx / G.numVerts) ||| hitMaskBits G ns v) =
        (idx / G.numVerts) ||| hitMaskBits G ns v :=
      Nat.min_eq_right (Nat.le_of_lt (hnsF_len ▸ hm_lt))
    refine ⟨hmin, hm_lt, ?_⟩
    rw [hmin]
    exact getD_finsetToBits P S (prodVert G nsF ⟨v, hv⟩ ⟨_, hm_lt⟩)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, GenReachGame.mem_attrStep]
  refine or_congr_right ?_
  cases he : P.isEve x
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro hall y hy
      rw [prodGame_adj_iff] at hy
      have hv_lt := (vertOf G nsF y).isLt
      have hrow := hall (vertOf G nsF y).val hv_lt
      have hadjG : G.adjBits.getD ((idx % G.numVerts) * G.numVerts + (vertOf G nsF y).val) false =
          true := by
        rw [G.getD_adjBits ⟨idx % G.numVerts, hu_lt⟩ (vertOf G nsF y)]
        exact hy.1
      rw [hadjG] at hrow
      simp only [Bool.true_eq_false, false_or] at hrow
      obtain ⟨-, hm_lt, hget⟩ := hnext (vertOf G nsF y).val hv_lt
      rw [hget, decide_eq_true_eq] at hrow
      have hy_eq : prodVert G nsF ⟨(vertOf G nsF y).val, hv_lt⟩ ⟨_, hm_lt⟩ = y := by
        have hm_eq' : (⟨idx / G.numVerts ||| hitMaskBits G ns (vertOf G nsF y).val, hm_lt⟩ :
            Fin (2 ^ nsF.length)) = maskOf G nsF y := by
          apply Fin.ext
          change idx / G.numVerts ||| hitMaskBits G ns (vertOf G nsF y).val = (maskOf G nsF y).val
          rw [hy.2, hitMaskBits_eq_hitMask G ns hns (vertOf G nsF y), hmx]
        rw [hm_eq']
        exact prodVert_vertOf_maskOf G nsF y
      rwa [hy_eq] at hrow
    · intro hall v hv
      by_cases hadj : G.adj ⟨idx % G.numVerts, hu_lt⟩ ⟨v, hv⟩ = true
      · right
        obtain ⟨-, hm_lt, hget⟩ := hnext v hv
        rw [hget, decide_eq_true_eq]
        apply hall
        rw [prodGame_adj_iff, vertOf_prodVert, maskOf_prodVert, hux, hmx]
        exact ⟨hadj, congrArg (idx / G.numVerts ||| ·) (hitMaskBits_eq_hitMask G ns hns ⟨v, hv⟩)⟩
      · left
        rw [G.getD_adjBits ⟨idx % G.numVerts, hu_lt⟩ ⟨v, hv⟩]
        exact Bool.eq_false_iff.mpr hadj
  · simp only [↓reduceIte, Bool.true_eq_false, false_and, or_false, true_and, List.any_eq_true,
      List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨v, hv, hadj, hmem⟩
      rw [G.getD_adjBits ⟨idx % G.numVerts, hu_lt⟩ ⟨v, hv⟩] at hadj
      obtain ⟨-, hm_lt, hget⟩ := hnext v hv
      rw [hget, decide_eq_true_eq] at hmem
      refine ⟨prodVert G nsF ⟨v, hv⟩ ⟨_, hm_lt⟩, ?_, hmem⟩
      rw [prodGame_adj_iff, vertOf_prodVert, maskOf_prodVert, hux, hmx]
      exact ⟨hadj, congrArg (idx / G.numVerts ||| ·) (hitMaskBits_eq_hitMask G ns hns ⟨v, hv⟩)⟩
    · rintro ⟨y, hy, hmem⟩
      rw [prodGame_adj_iff] at hy
      have hv_lt := (vertOf G nsF y).isLt
      refine ⟨(vertOf G nsF y).val, hv_lt, ?_, ?_⟩
      · rw [G.getD_adjBits ⟨idx % G.numVerts, hu_lt⟩ (vertOf G nsF y)]
        exact hy.1
      · obtain ⟨-, hm_lt, hget⟩ := hnext (vertOf G nsF y).val hv_lt
        rw [hget, decide_eq_true_eq]
        have hy_eq : prodVert G nsF ⟨(vertOf G nsF y).val, hv_lt⟩ ⟨_, hm_lt⟩ = y := by
          have hm_eq' : (⟨idx / G.numVerts ||| hitMaskBits G ns (vertOf G nsF y).val, hm_lt⟩ :
              Fin (2 ^ nsF.length)) = maskOf G nsF y := by
            apply Fin.ext
            change idx / G.numVerts ||| hitMaskBits G ns (vertOf G nsF y).val =
              (maskOf G nsF y).val
            rw [hy.2, hitMaskBits_eq_hitMask G ns hns (vertOf G nsF y), hmx]
          rw [hm_eq']
          exact prodVert_vertOf_maskOf G nsF y
        rwa [hy_eq]

private theorem prodAttrBits_finsetToBits (G : GenReachGame) (ns : List ℕ)
    (hns : ∀ i ∈ ns, i < G.numTargets)
    (S : Finset (Fin (prodGame G
      (ns.attach.map fun i => G.targetSet ⟨i.1, hns i.1 i.2⟩)).numVerts)) :
    let nsF := ns.attach.map fun i => G.targetSet ⟨i.1, hns i.1 i.2⟩
    prodAttrBits G ns (2 ^ ns.length) (finsetToBits (prodGame G nsF) S) =
      finsetToBits (prodGame G nsF) ((prodGame G nsF).attr S) := by
  intro nsF
  have hnsF_len : nsF.length = ns.length := by simp [nsF]
  have hP_verts : (prodGame G nsF).numVerts = 2 ^ ns.length * G.numVerts := by
    simp only [prodGame_numVerts, hnsF_len, Nat.mul_comm]
  have hiter : ∀ k, (prodAttrStepBits G ns (2 ^ ns.length))^[k]
      (finsetToBits (prodGame G nsF) S) =
      finsetToBits (prodGame G nsF) ((prodGame G nsF).attrIter S k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, prodAttrStepBits_finsetToBits G ns hns]
      rfl
  rw [prodAttrBits, hiter, GenReachGame.attr_eq_attrIter, hP_verts]

private theorem fullMaskLayerBits_eq_finsetToBits (G : GenReachGame)
    (ns : List (Finset (Fin G.numVerts))) :
    fullMaskLayerBits G.numVerts (2 ^ ns.length) =
      finsetToBits (prodGame G ns)
        (Finset.univ.image fun u => prodVert G ns u (fullMask ns.length)) := by
  let P := prodGame G ns
  have hP_verts : P.numVerts = 2 ^ ns.length * G.numVerts := by
    simp [P, prodGame_numVerts, Nat.mul_comm]
  refine List.ext_getElem (by
    simp only [fullMaskLayerBits, length_finsetToBits, List.length_map, List.length_range]
    exact hP_verts.symm) fun idx hidx _ => ?_
  simp only [fullMaskLayerBits, List.length_map, List.length_range] at hidx
  have hidxP : idx < P.numVerts := hP_verts ▸ hidx
  simp only [fullMaskLayerBits, List.getElem_map, List.getElem_range]
  rw [getElem_finsetToBits]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hdiv
    refine ⟨vertOf G ns ⟨idx, hidxP⟩, ?_⟩
    ext
    simp only [prodVert_val, vertOf_val, fullMask_val]
    rw [← hdiv, Nat.mul_comm]
    exact Nat.div_add_mod idx G.numVerts
  · rintro ⟨u, hu⟩
    have hval := congrArg Fin.val hu
    simp only [prodVert_val, fullMask_val] at hval
    rw [← hval, Nat.mul_comm, Nat.mul_add_div (Fin.pos G.start), Nat.div_eq_of_lt u.isLt,
      Nat.add_zero]

private theorem filterVertLayerBits_eq_finsetToBits (G : GenReachGame)
    (ns : List (Finset (Fin G.numVerts))) (t : Fin G.numVerts)
    (S : Finset (Fin (prodGame G ns).numVerts)) :
    filterVertLayerBits G.numVerts (2 ^ ns.length) t.val (finsetToBits (prodGame G ns) S) =
      finsetToBits (prodGame G ns) (S.filter fun x => vertOf G ns x = t) := by
  let P := prodGame G ns
  have hP_verts : P.numVerts = 2 ^ ns.length * G.numVerts := by
    simp [P, prodGame_numVerts, Nat.mul_comm]
  refine List.ext_getElem (by
    simp only [filterVertLayerBits, length_finsetToBits, List.length_map, List.length_range]
    exact hP_verts.symm) fun idx hidx _ => ?_
  simp only [filterVertLayerBits, List.length_map, List.length_range] at hidx
  have hidxP : idx < P.numVerts := hP_verts ▸ hidx
  simp only [filterVertLayerBits, List.getElem_map, List.getElem_range]
  rw [getD_finsetToBits P S ⟨idx, hidxP⟩, getElem_finsetToBits]
  apply Bool.eq_iff_iff.mpr
  simp [Finset.mem_filter, vertOf_val, Fin.ext_iff]

/-- Deduplicating singleton target vertices with identical Eve-attractors preserves winning. -/
private theorem evWinsGenReachFamily_dedup_finset (G : GenReachGame) (u₀ : Fin G.numVerts)
    (N : Finset (Finset (Fin G.numVerts))) (S T : Finset (Fin G.numVerts))
    (hTS : T ⊆ S) (hcov : ∀ s ∈ S, ∃ t ∈ T, G.attr {s} = G.attr {t}) :
    G.EvWinsGenReachFamilyFrom u₀ (N ∪ S.image fun s => {s}) ↔
      G.EvWinsGenReachFamilyFrom u₀ (N ∪ T.image fun t => {t}) := by
  classical
  have haux : ∀ (R : Finset (Fin G.numVerts)),
      (∀ r ∈ R, ∃ t ∈ T, G.attr {r} = G.attr {t}) →
      (G.EvWinsGenReachFamilyFrom u₀ (N ∪ (T ∪ R).image fun s => {s}) ↔
        G.EvWinsGenReachFamilyFrom u₀ (N ∪ T.image fun t => {t})) := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; simp
    | @insert r R hr ih =>
      intro hR
      obtain ⟨t, htT, heq⟩ := hR r (Finset.mem_insert_self r R)
      have h1 : N ∪ (T ∪ insert r R).image (fun s => ({s} : Finset (Fin G.numVerts))) =
          insert {r} (insert {t} (N ∪ (T ∪ R).image fun s => {s})) := by
        ext F
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro (hN | ⟨x, hx | rfl | hx, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl hN))
          · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inl hx, rfl⟩))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨x, Or.inr hx, rfl⟩))
        · rintro (rfl | rfl | hN | ⟨x, hx, rfl⟩)
          · exact Or.inr ⟨r, Or.inr (Or.inl rfl), rfl⟩
          · exact Or.inr ⟨t, Or.inl htT, rfl⟩
          · exact Or.inl hN
          · rcases hx with hT | hR'
            · exact Or.inr ⟨x, Or.inl hT, rfl⟩
            · exact Or.inr ⟨x, Or.inr (Or.inr hR'), rfl⟩
      have h2 : insert {t} (N ∪ (T ∪ R).image fun s => ({s} : Finset (Fin G.numVerts))) =
          N ∪ (T ∪ R).image fun s => {s} := by
        ext F
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨t, Or.inl htT, rfl⟩
          · exact h
        · exact Or.inr
      rw [h1, G.evWinsGenReachFamily_dedup_iff u₀ _ t r heq.symm, h2]
      exact ih fun x hx => hR x (Finset.mem_insert_of_mem hx)
  have hS_eq : S = T ∪ (S \ T) := (Finset.union_sdiff_of_subset hTS).symm
  rw [hS_eq]
  exact haux (S \ T) fun r hr => hcov r (Finset.mem_sdiff.mp hr).1

/-- Semantic correctness of `solveProdDPPad` at `N = 2 ^ G.nonSingletonTargets.card`. -/
theorem solveProdDPPad_eq_true_iff (G : GenReachGame) :
    solveProdDPPad (G, 2 ^ G.nonSingletonTargets.card) = true ↔ G ∈ GenReach := by
  have hlen_ns : (nonSingletonIndices G).length = G.nonSingletonTargets.card :=
    nonSingletonIndices_length_eq_card G
  have hns_lt : ∀ i ∈ nonSingletonIndices G, i < G.numTargets := fun i hi =>
    (mem_distinctTargetIndices_iff.mp (List.mem_filter.mp hi).1).1
  let nsF : List (Finset (Fin G.numVerts)) :=
    (nonSingletonIndices G).attach.map fun i => G.targetSet ⟨i.1, hns_lt i.1 i.2⟩
  have hnsF_toFinset : nsF.toFinset = G.nonSingletonTargets := by
    ext F
    simp only [nsF, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists,
      GenReachGame.mem_nonSingletonTargets, GenReachGame.mem_targetFamily]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨⟨i, hns_lt i hi⟩, rfl⟩, ?_⟩
      rw [← popcount_targetRow G ⟨i, hns_lt i hi⟩]
      simpa using (List.mem_filter.mp hi).2
    · rintro ⟨⟨i, rfl⟩, hne⟩
      classical
      have hex : ∃ j, j < G.numTargets ∧ targetRow G j = targetRow G i.val := ⟨i.val, i.isLt, rfl⟩
      let j := Nat.find hex
      have hj_spec := Nat.find_spec hex
      have hj_min : ∀ k < j, targetRow G k ≠ targetRow G j := fun k hk hEq =>
        Nat.find_min hex hk ⟨lt_trans hk hj_spec.1, hEq.trans hj_spec.2⟩
      have hj_mem : j ∈ distinctTargetIndices G :=
        mem_distinctTargetIndices_iff.mpr ⟨hj_spec.1, hj_min⟩
      have hj_eq : G.targetSet ⟨j, hj_spec.1⟩ = G.targetSet i := by
        have hrow : finsetToBits G (G.targetSet ⟨j, hj_spec.1⟩) = finsetToBits G (G.targetSet i) :=
          (targetRow_eq_finsetToBits G ⟨j, hj_spec.1⟩).symm.trans
            (hj_spec.2.trans (targetRow_eq_finsetToBits G i))
        ext u
        have hget := congrArg (fun l : List Bool => l.getD u.val false) hrow
        rw [getD_finsetToBits, getD_finsetToBits] at hget
        exact decide_eq_decide.mp hget
      refine ⟨j, List.mem_filter.mpr ⟨hj_mem, ?_⟩, hj_eq⟩
      have hcard : (G.targetSet ⟨j, hj_spec.1⟩).card ≠ 1 := hj_eq ▸ hne
      rw [← popcount_targetRow G ⟨j, hj_spec.1⟩] at hcard
      simpa using hcard
  have hts_lt : ∀ x ∈ uniqueSortedSingletonVerts G, x < G.numVerts := by
    intro x hx
    simp only [uniqueSortedSingletonVerts_eq_flatMap, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨_, _, htake⟩ := hx
    exact ((mem_singletonVertsList_iff G x).mp
      (List.mem_filter.mp (List.mem_of_mem_take htake)).1).1
  let tsFin : List (Fin G.numVerts) :=
    (uniqueSortedSingletonVerts G).attach.map fun x => ⟨x.1, hts_lt x.1 x.2⟩
  have htsFin_len : tsFin.length = (uniqueSortedSingletonVerts G).length := by simp [tsFin]
  have htsFin_get : ∀ j (hj : j < tsFin.length),
      (tsFin[j]'hj).val = (uniqueSortedSingletonVerts G)[j]'(htsFin_len ▸ hj) := fun j hj => by
    simp [tsFin]
  have htsFin_sub : tsFin.toFinset ⊆ G.singletonTargetVerts := by
    intro v hv
    simp only [tsFin, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    simp only [uniqueSortedSingletonVerts_eq_flatMap, List.mem_flatMap, List.mem_range] at hx
    obtain ⟨_, _, htake⟩ := hx
    exact ((mem_singletonVertsList_iff G x).mp
      (List.mem_filter.mp (List.mem_of_mem_take htake)).1).2
  have hstrict : ∀ a b (ha : a < tsFin.length) (hb : b < tsFin.length), a < b →
      (G.attr {tsFin[a]'ha}).card < (G.attr {tsFin[b]'hb}).card := by
    have hpart : ∀ m,
        let L := (List.range m).flatMap fun c =>
          ((singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c).take 1
        (∀ x ∈ L, popcount (singletonAttrBits G x) < m) ∧
        (∀ i j (hi : i < L.length) (hj : j < L.length), i < j →
          popcount (singletonAttrBits G (L[i]'hi)) <
            popcount (singletonAttrBits G (L[j]'hj))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        dsimp only
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        set L₁ := (List.range m).flatMap fun c =>
          ((singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c).take 1
        set L₂ := ((singletonVertsList G).filter fun t =>
          popcount (singletonAttrBits G t) == m).take 1
        have hL₂_len : L₂.length ≤ 1 := List.length_take_le _ _
        have hL₂ : ∀ x ∈ L₂, popcount (singletonAttrBits G x) = m := fun x hx =>
          beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hx)).2
        refine ⟨fun x hx => ?_, fun i j hi hj hij => ?_⟩
        · rcases List.mem_append.mp hx with h1 | h2
          · exact Nat.lt_succ_of_lt (ih.1 x h1)
          · rw [hL₂ x h2]; exact Nat.lt_succ_self m
        · by_cases hi1 : i < L₁.length
          · rw [List.getElem_append_left hi1]
            by_cases hj1 : j < L₁.length
            · rw [List.getElem_append_left hj1]; exact ih.2 i j hi1 hj1 hij
            · rw [List.getElem_append_right (by omega)]
              have h1 := ih.1 (L₁[i]'hi1) (List.getElem_mem _)
              have h2 := hL₂ (L₂[j - L₁.length]'(by rw [List.length_append] at hj; omega))
                (List.getElem_mem _)
              omega
          · rw [List.length_append] at hj
            omega
    intro a b ha hb hab
    have hpop := (hpart (G.numVerts + 1)).2 a b (htsFin_len ▸ ha) (htsFin_len ▸ hb) hab
    rw [← popcount_singletonAttrBits G (tsFin[a]'ha),
      ← popcount_singletonAttrBits G (tsFin[b]'hb), htsFin_get a ha, htsFin_get b hb]
    exact hpop
  have hfold_eq : ∀ (ts : List ℕ) (hts : ∀ x ∈ ts, x < G.numVerts),
      let tsF : List (Fin G.numVerts) := ts.attach.map fun x => ⟨x.1, hts x.1 x.2⟩
      ts.reverse.foldl
        (fun acc t => prodAttrBits G (nonSingletonIndices G) (2 ^ (nonSingletonIndices G).length)
          (filterVertLayerBits G.numVerts (2 ^ (nonSingletonIndices G).length) t acc))
        (prodAttrBits G (nonSingletonIndices G) (2 ^ (nonSingletonIndices G).length)
          (fullMaskLayerBits G.numVerts (2 ^ (nonSingletonIndices G).length))) =
        finsetToBits (prodGame G nsF) (prodDP G nsF tsF) := by
    intro ts hts
    induction ts with
    | nil =>
      simp only [List.reverse_nil, List.foldl_nil, List.attach_nil, List.map_nil, prodDP_nil]
      have hnsF_len : nsF.length = (nonSingletonIndices G).length := by simp [nsF]
      have hfull : fullMaskLayerBits G.numVerts (2 ^ (nonSingletonIndices G).length) =
          finsetToBits (prodGame G nsF)
            (Finset.univ.image fun u => prodVert G nsF u (fullMask nsF.length)) := by
        rw [← hnsF_len]
        exact fullMaskLayerBits_eq_finsetToBits G nsF
      rw [hfull]
      exact prodAttrBits_finsetToBits G (nonSingletonIndices G) hns_lt _
    | cons t rest ih =>
      have ht_lt : t < G.numVerts := hts t (by simp)
      have hrest_lt : ∀ x ∈ rest, x < G.numVerts := fun x hx => hts x (by simp [hx])
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.attach_cons, List.map_cons, prodDP_cons]
      rw [ih hrest_lt]
      have hnsF_len : nsF.length = (nonSingletonIndices G).length := by simp [nsF]
      have hfilt : filterVertLayerBits G.numVerts (2 ^ (nonSingletonIndices G).length) t
          (finsetToBits (prodGame G nsF)
            (prodDP G nsF (rest.attach.map fun x => ⟨x.1, hrest_lt x.1 x.2⟩))) =
          finsetToBits (prodGame G nsF)
            ((prodDP G nsF (rest.attach.map fun x => ⟨x.1, hrest_lt x.1 x.2⟩)).filter
              fun x => vertOf G nsF x = ⟨t, ht_lt⟩) := by
        rw [← hnsF_len]
        exact filterVertLayerBits_eq_finsetToBits G nsF ⟨t, ht_lt⟩ _
      rw [hfilt]
      have hmap_eq :
          List.map (fun x : { x // x ∈ t :: rest } => (⟨x.1, hts x.1 x.2⟩ : Fin G.numVerts))
            (List.map (fun x : { x // x ∈ rest } =>
              (⟨x.1, List.mem_cons_of_mem t x.2⟩ : { x // x ∈ t :: rest })) rest.attach) =
          rest.attach.map fun x => ⟨x.1, hrest_lt x.1 x.2⟩ := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      exact prodAttrBits_finsetToBits G (nonSingletonIndices G) hns_lt _
  have hfam_split : G.targetFamily =
      G.nonSingletonTargets ∪ G.singletonTargetVerts.image fun t => {t} := by
    ext F
    simp only [Finset.mem_union, GenReachGame.mem_nonSingletonTargets,
      Finset.mem_image, GenReachGame.mem_singletonTargetVerts]
    constructor
    · intro hF
      by_cases h1 : F.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨v, hF, rfl⟩
      · exact Or.inl ⟨hF, h1⟩
    · rintro (⟨hF, -⟩ | ⟨v, hv, rfl⟩)
      · exact hF
      · exact hv
  have hcov : (∀ t₁ ∈ G.singletonTargetVerts, ∀ t₂ ∈ G.singletonTargetVerts,
      G.attr {t₁} ⊆ G.attr {t₂} ∨ G.attr {t₂} ⊆ G.attr {t₁}) →
      ∀ s ∈ G.singletonTargetVerts, ∃ t ∈ tsFin.toFinset, G.attr {s} = G.attr {t} := by
    intro htot s hs
    let c := (G.attr {s}).card
    have hc_lt : c < G.numVerts + 1 := by
      have : c ≤ G.numVerts := by
        calc c ≤ (Finset.univ : Finset (Fin G.numVerts)).card := Finset.card_le_univ _
          _ = G.numVerts := Fintype.card_fin _
      omega
    let bucket := (singletonVertsList G).filter fun t => popcount (singletonAttrBits G t) == c
    have hs_in_bucket : s.val ∈ bucket := by
      simp only [bucket, List.mem_filter, beq_iff_eq]
      exact ⟨(mem_singletonVertsList_iff G s.val).mpr ⟨s.isLt, hs⟩, popcount_singletonAttrBits G s⟩
    cases hb : bucket with
    | nil => simp [hb] at hs_in_bucket
    | cons t₀ rest =>
      have ht0_in_bucket : t₀ ∈ bucket := by rw [hb]; simp
      have ht0_sing := (mem_singletonVertsList_iff G t₀).mp (List.mem_filter.mp ht0_in_bucket).1
      have ht0_mem_u : t₀ ∈ uniqueSortedSingletonVerts G := by
        simp only [uniqueSortedSingletonVerts_eq_flatMap, List.mem_flatMap, List.mem_range]
        exact ⟨c, hc_lt, by simp [bucket, hb]⟩
      refine ⟨⟨t₀, ht0_sing.1⟩, ?_, ?_⟩
      · simp only [tsFin, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
          Subtype.exists]
        exact ⟨t₀, ht0_mem_u, rfl⟩
      · have hcard_eq : (G.attr {⟨t₀, ht0_sing.1⟩}).card = c := by
          rw [← popcount_singletonAttrBits G ⟨t₀, ht0_sing.1⟩]
          exact beq_iff_eq.mp (List.mem_filter.mp ht0_in_bucket).2
        rcases htot s hs ⟨t₀, ht0_sing.1⟩ ht0_sing.2 with h1 | h2
        · exact Finset.eq_of_subset_of_card_le h1 (by omega)
        · exact (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
  simp only [solveProdDPPad, Bool.and_eq_true, checkSingletonChainBool_eq_true_iff,
    mem_GenReach_iff, GenReachGame.evWinsGenReach_iff, GenReachGame.evWinsGenReachFrom_iff]
  rw [← hlen_ns, hfold_eq (uniqueSortedSingletonVerts G) hts_lt]
  have hm0_eq : hitMaskBits G (nonSingletonIndices G) G.start.val = hitMask nsF G.start :=
    hitMaskBits_eq_hitMask G (nonSingletonIndices G) hns_lt G.start
  have hm0_lt : hitMask nsF G.start < 2 ^ (nonSingletonIndices G).length := by
    have hnsF_len : nsF.length = (nonSingletonIndices G).length := by simp [nsF]
    rw [← hnsF_len]; exact hitMask_lt nsF G.start
  have hmin_eq : min (2 ^ (nonSingletonIndices G).length)
      (hitMaskBits G (nonSingletonIndices G) G.start.val) = hitMask nsF G.start := by
    rw [hm0_eq]; exact Nat.min_eq_right (Nat.le_of_lt hm0_lt)
  rw [hmin_eq]
  have hget_final :
      (finsetToBits (prodGame G nsF) (prodDP G nsF tsFin)).getD
        (hitMask nsF G.start * G.numVerts + G.start.val) false =
      decide (prodVert G nsF G.start ⟨hitMask nsF G.start, hitMask_lt nsF G.start⟩ ∈
        prodDP G nsF tsFin) :=
    getD_finsetToBits (prodGame G nsF) (prodDP G nsF tsFin)
      (prodVert G nsF G.start ⟨hitMask nsF G.start, hitMask_lt nsF G.start⟩)
  rw [hget_final, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hstart, htot⟩, hdp⟩
    rw [hfam_split, evWinsGenReachFamily_dedup_finset G G.start _ _ tsFin.toFinset htsFin_sub
      (hcov htot), ← hnsF_toFinset]
    exact (evWinsGenReach_prodDP_iff G G.start nsF tsFin hstrict fun i hi =>
      hstart _ (htsFin_sub (List.mem_toFinset.mpr (List.getElem_mem _)))).mpr hdp
  · intro hwin
    have hsing_win : G.EvWinsGenReachFamilyFrom G.start
        (G.singletonTargetVerts.image fun t => {t}) := by
      obtain ⟨σ, hσ⟩ := hwin
      refine ⟨σ, fun τ F hF => hσ τ F ?_⟩
      rw [hfam_split]; exact Finset.mem_union_right _ hF
    obtain ⟨hstart, htot⟩ := (G.evWinsGenReach_singletons_iff G.start _).mp hsing_win
    refine ⟨⟨hstart, htot⟩, ?_⟩
    rw [hfam_split, evWinsGenReachFamily_dedup_finset G G.start _ _ tsFin.toFinset htsFin_sub
      (hcov htot), ← hnsF_toFinset] at hwin
    exact (evWinsGenReach_prodDP_iff G G.start nsF tsFin hstrict fun i hi =>
      hstart _ (htsFin_sub (List.mem_toFinset.mpr (List.getElem_mem _)))).mp hwin

/-! ### Polynomial-Time Certificate on Padded Inputs, Theorem 4 (FPT), and Corollary 1 -/

/-- `hitMaskBits` is computable in polynomial time (producing a binary `ℕ`). -/
@[fun_prop]
theorem computableInPolyTime_hitMaskBits :
    ComputableInPolyTime (fun p : (GenReachGame × List ℕ) × ℕ => hitMaskBits p.1.1 p.1.2 p.2)
      (encPair (encPair encGame (encList encUnary)) encUnary) encNat := by
  let encP := encPair (encPair encGame (encList encUnary)) encUnary
  have hG : ComputableInPolyTime (fun p : (GenReachGame × List ℕ) × ℕ => p.1.1) encP encGame :=
    (fst encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
  have hns : ComputableInPolyTime (fun p : (GenReachGame × List ℕ) × ℕ => p.1.2)
      encP (encList encUnary) :=
    (snd encGame (encList encUnary)).comp (fst (encPair encGame (encList encUnary)) encUnary)
  have hu : ComputableInPolyTime (fun p : (GenReachGame × List ℕ) × ℕ => p.2) encP encUnary :=
    snd (encPair encGame (encList encUnary)) encUnary
  refine binary_sum.comp (mapWithInput (range.comp ((length_list encUnary).comp hns)) ?_)
  have hqG := hG.comp (fst encP encUnary)
  have hqns := hns.comp (fst encP encUnary)
  have hqu := hu.comp (fst encP encUnary)
  have hqj := snd encP encUnary
  have hcond := bitsGetDWithInput
    (computableInPolyTime_targetRow.comp (hqG.prod (listGetDWithInput hqns hqj 0))) hqu false
  exact ComputableInPolyTime.ite hcond (binary_two_pow.comp hqj) (const 0)

/-- `prodAttrStepBits` is computable in polynomial time on padded `(G, N)`. -/
@[fun_prop]
theorem computableInPolyTime_prodAttrStepBits :
    ComputableInPolyTime
      (fun p : ((GenReachGame × List ℕ) × ℕ) × List Bool =>
        prodAttrStepBits p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGame (encList encUnary)) encUnary) encBits) encBits := by
  let encGns := encPair encGame (encList encUnary)
  let encP0 := encPair encGns encUnary
  let encP := encPair encP0 encBits
  have hGns : ComputableInPolyTime (fun p : ((GenReachGame × List ℕ) × ℕ) × List Bool => p.1.1)
      encP encGns := (fst encGns encUnary).comp (fst encP0 encBits)
  have hG := (fst encGame (encList encUnary)).comp hGns
  have hN := (snd encGns encUnary).comp (fst encP0 encBits)
  have hS := snd encP0 encBits
  have hn := computableInPolyTime_numVerts.comp hG
  have hNn := unary_mul.comp (hN.prod hn)
  refine mapToBitsWithInput (range.comp hNn) ?_
  let encQ := encPair encP encUnary
  have hqGns := hGns.comp (fst encP encUnary)
  have hqG := hG.comp (fst encP encUnary)
  have hqN := hN.comp (fst encP encUnary)
  have hqS := hS.comp (fst encP encUnary)
  have hqn := hn.comp (fst encP encUnary)
  have hqidx := snd encP encUnary
  have hmask := unary_div.comp (hqidx.prod hqn)
  have hu := unary_mod.comp (hqidx.prod hqn)
  have hS_idx := bitsGetDWithInput hqS hqidx false
  have hisEve := bitsGetDWithInput (computableInPolyTime_isEveBits.comp hqG) hu false
  have hadj_v : ComputableInPolyTime
      (fun q : ((((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.1.1.1.adjBits.getD
          ((q.1.2 % q.1.1.1.1.1.numVerts) * q.1.1.1.1.1.numVerts + q.2) false)
      (encPair (encPair encP encUnary) encUnary) encBool :=
    bitsGetDWithInput (computableInPolyTime_adjBits.comp (hqG.comp (fst encQ encUnary)))
      (unary_add.comp ((unary_mul.comp
        ((hu.comp (fst encQ encUnary)).prod (hqn.comp (fst encQ encUnary)))).prod
        (snd encQ encUnary)))
      false
  have hnextS : ComputableInPolyTime
      (fun q : ((((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD (min q.1.1.1.2
          ((q.1.2 / q.1.1.1.1.1.numVerts) ||| hitMaskBits q.1.1.1.1.1 q.1.1.1.1.2 q.2) *
          q.1.1.1.1.1.numVerts + q.2) false)
      (encPair (encPair encP encUnary) encUnary) encBool := by
    have hhm := computableInPolyTime_hitMaskBits.comp
      ((hqGns.comp (fst encQ encUnary)).prod (snd encQ encUnary))
    have hor := binary_or' (unary_to_binary.comp (hmask.comp (fst encQ encUnary))) hhm
    have hm' := binary_min_unary' (hqN.comp (fst encQ encUnary)) hor
    have hidx' := unary_add.comp
      ((unary_mul.comp (hm'.prod (hqn.comp (fst encQ encUnary)))).prod (snd encQ encUnary))
    exact bitsGetDWithInput (hqS.comp (fst encQ encUnary)) hidx' false
  have hany := anyWithInput
    (test := fun (q : (((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ) (v : ℕ) =>
      q.1.1.1.1.adjBits.getD
        ((q.2 % q.1.1.1.1.numVerts) * q.1.1.1.1.numVerts + v) false &&
      q.1.2.getD (min q.1.1.2
        ((q.2 / q.1.1.1.1.numVerts) ||| hitMaskBits q.1.1.1.1 q.1.1.1.2 v) *
        q.1.1.1.1.numVerts + v) false)
    (range.comp hqn) (bool_and' hadj_v hnextS)
  have hall := allWithInput
    (test := fun (q : (((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ) (v : ℕ) =>
      !(q.1.1.1.1.adjBits.getD
        ((q.2 % q.1.1.1.1.numVerts) * q.1.1.1.1.numVerts + v) false) ||
      q.1.2.getD (min q.1.1.2
        ((q.2 / q.1.1.1.1.numVerts) ||| hitMaskBits q.1.1.1.1 q.1.1.1.2 v) *
        q.1.1.1.1.numVerts + v) false)
    (range.comp hqn) (bool_or' (bool_not.comp hadj_v) hnextS)
  exact bool_or.comp (hS_idx.prod (ComputableInPolyTime.ite hisEve hany hall))

/-- `prodAttrBits` is computable in polynomial time on padded `(G, N)`. -/
@[fun_prop]
theorem computableInPolyTime_prodAttrBits :
    ComputableInPolyTime
      (fun p : ((GenReachGame × List ℕ) × ℕ) × List Bool =>
        prodAttrBits p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGame (encList encUnary)) encUnary) encBits) encBits := by
  let encGns := encPair encGame (encList encUnary)
  let encP0 := encPair encGns encUnary
  let encP := encPair encP0 encBits
  have hP0 := fst encP0 encBits
  have hN := (snd encGns encUnary).comp hP0
  have hn := computableInPolyTime_numVerts.comp ((fst encGame (encList encUnary)).comp
    ((fst encGns encUnary).comp hP0))
  have hNn := unary_mul.comp (hN.prod hn)
  refine iterateWith (step := fun par S => prodAttrStepBits par.1.1 par.1.2 par.2 S)
    hP0 hNn (snd encP0 encBits) computableInPolyTime_prodAttrStepBits
    (bound := fun p => max p.2.length (p.1.2 * p.1.1.1.numVerts)) ?_ ?_
  · have hlenS : PolyBounded
        (fun p : ((GenReachGame × List ℕ) × ℕ) × List Bool => (encP p).length)
        (fun p => p.2.length) :=
      ((length encBool).comp (snd encP0 encBits)).polyBounded_length.mono fun _ => by
        simp [encUnary_apply]
    have hNnB : PolyBounded
        (fun p : ((GenReachGame × List ℕ) × ℕ) × List Bool => (encP p).length)
        (fun p => p.1.2 * p.1.1.1.numVerts) :=
      hNn.polyBounded_length.mono fun _ => by simp [encUnary_apply]
    exact (hlenS.add hNnB).mono fun p => by omega
  · intro p i _
    cases i with
    | zero => simp [encBits_apply]
    | succ i =>
      rw [Function.iterate_succ_apply']
      simp [encBits_apply, length_prodAttrStepBits]

private def prodDPStep (par : (GenReachGame × List ℕ) × ℕ) (acc : List Bool) (t : ℕ) : List Bool :=
  prodAttrBits par.1.1 par.1.2 par.2 (filterVertLayerBits par.1.1.numVerts par.2 t acc)

private theorem length_prodDPStep (par : (GenReachGame × List ℕ) × ℕ) (acc : List Bool) (t : ℕ) :
    (prodDPStep par acc t).length = par.2 * par.1.1.numVerts :=
  length_prodAttrBits _ _ _ _ (by simp [filterVertLayerBits])

/-- `solveProdDPPad` is computable in polynomial time on `(G, N)` (with `N` in unary). -/
@[fun_prop]
theorem computableInPolyTime_solveProdDPPad :
    ComputableInPolyTime solveProdDPPad (encPair encGame encUnary) encBool := by
  let encP := encPair encGame encUnary
  have hG := fst encGame encUnary
  have hN := snd encGame encUnary
  have hn := computableInPolyTime_numVerts.comp hG
  have hNn := unary_mul.comp (hN.prod hn)
  have hns := computableInPolyTime_nonSingletonIndices.comp hG
  have hts := (listReverse encUnary).comp (computableInPolyTime_uniqueSortedSingletonVerts.comp hG)
  have hP0 := (hG.prod hns).prod hN
  have hfull : ComputableInPolyTime
      (fun p : GenReachGame × ℕ => fullMaskLayerBits p.1.numVerts p.2) encP encBits := by
    refine mapToBitsWithInput (range.comp hNn) ?_
    exact unary_eq' (unary_div.comp ((snd encP encUnary).prod (hn.comp (fst encP encUnary))))
      (unary_sub' (hN.comp (fst encP encUnary)) (const 1))
  have hinit := computableInPolyTime_prodAttrBits.comp (hP0.prod hfull)
  let encGns := encPair encGame (encList encUnary)
  let encP0 := encPair encGns encUnary
  have hstep : ComputableInPolyTime
      (fun q : (((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ =>
        prodDPStep q.1.1 q.1.2 q.2)
      (encPair (encPair encP0 encBits) encUnary) encBits := by
    let encQ := encPair (encPair encP0 encBits) encUnary
    have hqP0 := (fst encP0 encBits).comp (fst (encPair encP0 encBits) encUnary)
    have hqS := (snd encP0 encBits).comp (fst (encPair encP0 encBits) encUnary)
    have hqt := snd (encPair encP0 encBits) encUnary
    have hqn := computableInPolyTime_numVerts.comp ((fst encGame (encList encUnary)).comp
      ((fst encGns encUnary).comp hqP0))
    have hqN := (snd encGns encUnary).comp hqP0
    have hqNn := unary_mul.comp (hqN.prod hqn)
    have hfilt : ComputableInPolyTime
        (fun q : (((GenReachGame × List ℕ) × ℕ) × List Bool) × ℕ =>
          filterVertLayerBits q.1.1.1.1.numVerts q.1.1.2 q.2 q.1.2) encQ encBits := by
      refine mapToBitsWithInput (range.comp hqNn) ?_
      have hSidx := bitsGetDWithInput (hqS.comp (fst encQ encUnary)) (snd encQ encUnary) false
      have hmod := unary_eq'
        (unary_mod.comp ((snd encQ encUnary).prod (hqn.comp (fst encQ encUnary))))
        (hqt.comp (fst encQ encUnary))
      exact bool_and.comp (hSidx.prod hmod)
    exact computableInPolyTime_prodAttrBits.comp (hqP0.prod hfilt)
  have hfinal : ComputableInPolyTime
      (fun p : GenReachGame × ℕ =>
        (uniqueSortedSingletonVerts p.1).reverse.foldl
          (prodDPStep ((p.1, nonSingletonIndices p.1), p.2))
          (prodAttrBits p.1 (nonSingletonIndices p.1) p.2
            (fullMaskLayerBits p.1.numVerts p.2))) encP encBits := by
    refine foldlWith (encA := encUnary) (encL := encList encUnary)
      (step := prodDPStep) hP0 hts hinit hstep (B := fun p => p.2 * p.1.numVerts) ?_ ?_
    · exact hNn.polyBounded_length.mono fun _ => by simp [encUnary_apply]
    · intro p i _
      have hlen_inv : ∀ (l : List ℕ) (S : List Bool), S.length = p.2 * p.1.numVerts →
          (l.foldl (prodDPStep ((p.1, nonSingletonIndices p.1), p.2)) S).length =
            p.2 * p.1.numVerts := by
        intro l
        induction l with
        | nil => intro S hS; exact hS
        | cons t l ih => intro S _; exact ih _ (length_prodDPStep _ _ _)
      have h0 : (prodAttrBits p.1 (nonSingletonIndices p.1) p.2
          (fullMaskLayerBits p.1.numVerts p.2)).length = p.2 * p.1.numVerts :=
        length_prodAttrBits _ _ _ _ (by simp [fullMaskLayerBits])
      rw [encBits_apply, hlen_inv _ _ h0]
  have hm0 := binary_min_unary' hN
    (computableInPolyTime_hitMaskBits.comp
      ((hG.prod hns).prod (computableInPolyTime_startVal.comp hG)))
  have hidx0 := unary_add.comp ((unary_mul.comp (hm0.prod hn)).prod
    (computableInPolyTime_startVal.comp hG))
  exact bool_and.comp
    ((computableInPolyTime_checkSingletonChainBool.comp hG).prod
      (bitsGetDWithInput hfinal hidx0 false))

/-- **Theorem 4 (Exponential-Time Bound, `main.tex:469–530`)**:
`GenReach` is decidable in time `2^{O(k)} · poly(|G|)` where `k = G.nonSingletonTargets.card`
is the number of non-singleton target sets. -/
theorem genReach_decidableInExpTime :
    ∃ δ : ℝ, DecidableInExpTime GenReach encGame
      (fun G => G.nonSingletonTargets.card) δ := by
  refine DecidableInExpTime.of_computableInPolyTime_pad
    computableInPolyTime_solveProdDPPad
    (ν := fun G => (nonSingletonIndices G).length)
    ((length_list encUnary).comp computableInPolyTime_nonSingletonIndices)
    (fun G => by rw [nonSingletonIndices_length_eq_card])
    (fun G => by
      rw [nonSingletonIndices_length_eq_card]
      exact (solveProdDPPad_eq_true_iff G).symm)

/-- **Theorem 4 (FPT Membership, `main.tex:469–530`)**:
`GenReach` is fixed-parameter tractable (`FPT`) parameterized by the number of non-singleton target
sets `G.nonSingletonTargets.card`. -/
theorem genReach_mem_FPT :
    GenReach ∈ FPT encGame (fun G => G.nonSingletonTargets.card) :=
  genReach_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

/-- Fixed-exponent unary power `x ↦ (encGame x).length ^ c` is computable in polynomial time. -/
private theorem computableInPolyTime_encLenPow (c : ℕ) :
    ComputableInPolyTime (fun G : GenReachGame => (encGame G).length ^ c) encGame encUnary := by
  induction c with
  | zero => exact (const 1).of_enc_eq fun _ => rfl
  | succ c ih =>
    exact (unary_mul.comp (ih.prod (encoding_length encGame))).of_enc_eq fun G =>
      congrArg encUnary (pow_succ (encGame G).length c).symm

/-- **Corollary 1 (`main.tex:532–534`)**:
`GenReach` is in `P` when the number of non-singleton target sets is at most `c · log₂ |G|` for
any fixed constant `c : ℕ`. -/
theorem genReachLogNonSingleton_mem_P (c : ℕ) :
    GenReachLogNonSingleton c ∈ P encGame := by
  let dec (G : GenReachGame) : Bool :=
    let k := (nonSingletonIndices G).length
    let bound := c * Nat.log 2 (encGame G).length
    decide (k ≤ bound) && solveProdDPPad (G, min ((encGame G).length ^ c) (2 ^ k))
  refine ⟨dec, ?_, fun G => ?_⟩
  · have hk := (length_list encUnary).comp computableInPolyTime_nonSingletonIndices
    have hlog := unary_log_two.comp (encoding_length encGame)
    have hbound := unary_mul.comp ((const c).prod hlog)
    have hle : ComputableInPolyTime
        (fun G : GenReachGame =>
          decide ((nonSingletonIndices G).length ≤ c * Nat.log 2 (encGame G).length))
        encGame encBool :=
      (unary_beq (unary_sub' hk hbound) (const 0)).of_enc_eq fun G => congrArg encBool (by
        by_cases h : (nonSingletonIndices G).length ≤ c * Nat.log 2 G.encode.length
        · have h0 : (nonSingletonIndices G).length - c * Nat.log 2 G.encode.length = 0 :=
            Nat.sub_eq_zero_of_le h
          simp [h, h0]
        · have hne : (nonSingletonIndices G).length - c * Nat.log 2 G.encode.length ≠ 0 := by
            omega
          simp [h, hne])
    have hcap := computableInPolyTime_encLenPow c
    have hpad := binary_min_unary' hcap (binary_two_pow.comp hk)
    exact bool_and.comp (hle.prod (computableInPolyTime_solveProdDPPad.comp (id'.prod hpad)))
  · simp only [dec, mem_GenReachLogNonSingleton_iff, Bool.and_eq_true,
      decide_eq_true_eq, nonSingletonIndices_length_eq_card]
    refine and_congr_right fun hkle => ?_
    have hpow_le : 2 ^ G.nonSingletonTargets.card ≤ (encGame G).length ^ c := by
      calc 2 ^ G.nonSingletonTargets.card
          ≤ 2 ^ (c * Nat.log 2 (encGame G).length) := Nat.pow_le_pow_right (by omega) hkle
        _ = (2 ^ Nat.log 2 (encGame G).length) ^ c := by rw [Nat.mul_comm, pow_mul]
        _ ≤ (encGame G).length ^ c :=
            Nat.pow_le_pow_left
              (Nat.pow_log_le_self 2 (by
                have hlen := G.length_encode
                have hpos := Fin.pos G.start
                simp only [encGame_apply, hlen]; omega))
              c
    rw [Nat.min_eq_right hpow_le]
    exact (solveProdDPPad_eq_true_iff G).symm

end Papers.arxiv_2509_14091
