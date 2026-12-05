module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2503_22043.GraphicCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# The Odd ABBA Problem and Beyond

This module formalizes Section 4 ("The odd ABBA problem and beyond") together with the
illustrative examples of Section 1.3 of `Shuffle_Squares_final.tex`
under standard Lean axioms, proving the non-shuffle-square criterion for alternating binary words
whose `0`-run lengths admit no equal-sum bipartition, its corollaries resolving the odd ABBA
problem $(\mathtt{1001})^n$ ($n$ odd) and $(\mathtt{1}\mathtt{0}^r\mathtt{1})^{2m-1}$, the
constructive path-rescuing observations, and the complementary classification showing that odd
powers $(\mathtt{1001})^n$ are the sole non-shuffle-squares among even binary words with all
`0`-runs of length $2$ and all `1`-runs of length at most $2$.

## Main declarations

- `abbaRunSpec`, `abbaWord`, `not_isShuffleSquare_abbaWord`: alternating $(2n+1)$-run binary words
  $\mathtt{1}^{a_1}\mathtt{0}^{b_1}\cdots\mathtt{0}^{b_n}\mathtt{1}^{a_{n+1}}$ and the main
  non-shuffle-square theorem proved via König's odd-cycle theorem, Euler's handshaking/cut-parity
  law, and the ordered path--cycle parity theorem.
- `not_isShuffleSquare_abbaConstZero`, `not_isShuffleSquare_wordPow_one_zero_one_odd`,
  `not_isShuffleSquare_wordPow_abba_odd`: uniform-zero specialization, general odd powers
  $(\mathtt{1}\mathtt{0}^r\mathtt{1})^{2m-1}$, and resolution of the odd ABBA problem
  $(\mathtt{1001})^n$ for odd $n$.
- `not_isShuffleSquare_of_two_mul_gt_sum`, `exampleTwoWord`, `not_isShuffleSquare_exampleTwoWord`,
  `exampleThreeWord`, `not_isShuffleSquare_exampleThreeWord`: dominant-run criterion and concrete
  benchmark words demonstrating both applicability and non-necessity of the equal-sum condition.
- `rescuerLeftWeight`, `rescuerRightWeight`, `twoWayRescuerWeight`,
  `observation_rescuer_left`, `observation_rescuer_right`, `observation_two_way_rescuer`,
  `isShuffleSquare_of_zero_eq_two_one_le_two`,
  `isShuffleSquare_iff_ne_wordPow_abba_of_zero_eq_two_one_le_two`: the path-rescuing ordered
  multigraph constructions and the complete characterization of shuffle squares among even binary
  words with `0`-runs of length $2$ and `1`-runs of length at most $2$.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 1.3 (lines 161–180, Theorem 1 `\label{abba}`, Examples 2–3):
    `abbaWord`, `not_isShuffleSquare_abbaWord`, `not_isShuffleSquare_of_two_mul_gt_sum`,
    `exampleTwoWord`, `not_isShuffleSquare_exampleTwoWord`, `exampleThreeWord`,
    `not_isShuffleSquare_exampleThreeWord`.
  - Section 4 (lines 1249–1562, Proposition 5 `\label{Ths1}`, Observation 1 `\label{rescuer}`,
    Observation 2 `\label{2-way-rescuer}`):
    `rescuerLeftWeight`, `rescuerRightWeight`, `twoWayRescuerWeight`,
    `observation_rescuer_left`, `observation_rescuer_right`, `observation_two_way_rescuer`,
    `isShuffleSquare_of_zero_eq_two_one_le_two`,
    `isShuffleSquare_iff_ne_wordPow_abba_of_zero_eq_two_one_le_two`.
  - Section 4 (lines 1658–1674, Proof of Theorem 1 `\label{abba}`, Corollary 3 `\label{abba-cor}`):
    `not_isShuffleSquare_abbaWord`, `not_isShuffleSquare_abbaConstZero`,
    `not_isShuffleSquare_wordPow_one_zero_one_odd`, `not_isShuffleSquare_wordPow_abba_odd`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Alternating Binary Words, Main Non-Shuffle-Square Theorem, and Odd ABBAs -/

/-- Run specification of length $2n + 1$ for the alternating binary word
$\mathtt{1}^{a_0}\mathtt{0}^{b_0}\mathtt{1}^{a_1}\cdots\mathtt{0}^{b_{n-1}}\mathtt{1}^{a_n}$. -/
def abbaRunSpec {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ) : List (Bool × ℕ) :=
  List.ofFn fun k : Fin (2 * n + 1) ↦
    if hk : k.1 % 2 = 0 then (true, a ⟨k.1 / 2, by omega⟩)
    else (false, b ⟨k.1 / 2, by omega⟩)

/-- Unfolding characterization of `abbaRunSpec`. -/
theorem abbaRunSpec_def {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ) :
    abbaRunSpec a b = List.ofFn fun k : Fin (2 * n + 1) ↦
      if hk : k.1 % 2 = 0 then (true, a ⟨k.1 / 2, by omega⟩)
      else (false, b ⟨k.1 / 2, by omega⟩) := by rfl

/-- Number of blocks in `abbaRunSpec a b`. -/
@[simp, grind =]
theorem length_abbaRunSpec {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ) :
    (abbaRunSpec a b).length = 2 * n + 1 := by
  simp [abbaRunSpec_def]

private theorem getElem_abbaRunSpec_fst {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ)
    (k : ℕ) (hk : k < (abbaRunSpec a b).length) :
    ((abbaRunSpec a b)[k]'hk).1 = decide (k % 2 = 0) := by
  simp only [abbaRunSpec_def, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

/-- Even-indexed entries of `abbaRunSpec a b` are `(true, a i)`. -/
theorem getElem_abbaRunSpec_even {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ)
    (i : Fin (n + 1)) (h : 2 * i.1 < (abbaRunSpec a b).length) :
    (abbaRunSpec a b)[2 * i.1]'h = (true, a i) := by
  simp only [abbaRunSpec_def, List.getElem_ofFn]
  split_ifs with hm
  · simp only [Prod.mk.injEq, true_and]; congr 1; ext; dsimp; omega
  · omega

/-- Odd-indexed entries of `abbaRunSpec a b` are `(false, b j)`. -/
theorem getElem_abbaRunSpec_odd {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ)
    (j : Fin n) (h : 2 * j.1 + 1 < (abbaRunSpec a b).length) :
    (abbaRunSpec a b)[2 * j.1 + 1]'h = (false, b j) := by
  simp only [abbaRunSpec_def, List.getElem_ofFn]
  split_ifs with hm
  · omega
  · simp only [Prod.mk.injEq, true_and]; congr 1; ext; dsimp; omega

/-- Recursive decomposition of `abbaRunSpec` on `n + 1`. -/
theorem abbaRunSpec_succ {n : ℕ} (a : Fin (n + 2) → ℕ) (b : Fin (n + 1) → ℕ) :
    abbaRunSpec a b =
      (true, a 0) :: (false, b 0) ::
        abbaRunSpec (fun i : Fin (n + 1) ↦ a i.succ) (fun j : Fin n ↦ b j.succ) := by
  refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
  rcases k with _ | _ | k
  · simpa using getElem_abbaRunSpec_even a b 0 hk₁
  · simpa using getElem_abbaRunSpec_odd a b 0 hk₁
  · simp only [List.getElem_cons_succ, abbaRunSpec_def, List.getElem_ofFn]
    have hmod : (k + 2) % 2 = k % 2 := by omega
    by_cases hm : k % 2 = 0
    · have hm2 : (k + 2) % 2 = 0 := by omega
      simp only [hm, hm2, ↓reduceDIte, Prod.mk.injEq, true_and]
      congr 1; ext; change (k + 2) / 2 = k / 2 + 1; omega
    · have hm2 : (k + 2) % 2 ≠ 0 := by omega
      simp only [hm, hm2, ↓reduceDIte, Prod.mk.injEq, true_and]
      congr 1; ext; change (k + 2) / 2 = k / 2 + 1; omega

/-- When all capacities in `a` and `b` are positive, `abbaRunSpec a b` is a valid run
specification. -/
theorem isRunSpec_abbaRunSpec {n : ℕ} {a : Fin (n + 1) → ℕ} {b : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j) :
    IsRunSpec (abbaRunSpec a b) := by
  rw [isRunSpec_iff]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [abbaRunSpec_def, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    split_ifs
    · exact ha _
    · exact hb _
  · rw [List.isChain_iff_getElem]
    intro k hk
    rw [getElem_abbaRunSpec_fst, getElem_abbaRunSpec_fst]
    simp only [ne_eq, decide_eq_decide]
    omega

/-- Alternating binary word
$W(a, b) = \mathtt{1}^{a_0}\mathtt{0}^{b_0}\cdots\mathtt{0}^{b_{n-1}}\mathtt{1}^{a_n}$
built from `1`-run lengths `a : Fin (n + 1) → ℕ` and `0`-run lengths `b : Fin n → ℕ`. -/
def abbaWord {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ) : List Bool :=
  wordOfRuns (abbaRunSpec a b)

/-- Unfolding characterization of `abbaWord`. -/
theorem abbaWord_def {n : ℕ} (a : Fin (n + 1) → ℕ) (b : Fin n → ℕ) :
    abbaWord a b = wordOfRuns (abbaRunSpec a b) := by rfl

/-- Base case `n = 0` of `abbaWord`. -/
@[simp, grind =]
theorem abbaWord_zero (a : Fin 1 → ℕ) (b : Fin 0 → ℕ) :
    abbaWord a b = List.replicate (a 0) true := by
  simp [abbaWord_def, abbaRunSpec_def, wordOfRuns_def]

/-- Recursive unfolding of `abbaWord` on `n + 1`. -/
theorem abbaWord_succ {n : ℕ} (a : Fin (n + 2) → ℕ) (b : Fin (n + 1) → ℕ) :
    abbaWord a b =
      List.replicate (a 0) true ++ List.replicate (b 0) false ++
        abbaWord (fun i : Fin (n + 1) ↦ a i.succ) (fun j : Fin n ↦ b j.succ) := by
  rw [abbaWord_def, abbaRunSpec_succ, wordOfRuns_cons, wordOfRuns_cons, ← abbaWord_def,
    List.append_assoc]

private theorem degree_induce_eq_of_closed {α β : Type*} {G : Graph α β} {S : Set α}
    (hFin : E(G).Finite) {x : α} (hx : x ∈ S)
    (hClosed : ∀ ⦃e y⦄, G.IsLink e x y → y ∈ S) :
    (G.induce S).degree x = G.degree x := by
  have hinc_fin : (G.incidenceSet x).Finite := hFin.subset (G.incidenceSet_subset_edgeSet x)
  have hinc_eq : (G.induce S).incidenceSet x = G.incidenceSet x := by
    ext e
    rw [Graph.mem_incidenceSet, Graph.mem_incidenceSet]
    exact ⟨fun ⟨y, h⟩ ↦ ⟨y, by rw [Graph.induce_isLink] at h; exact h.1⟩,
      fun ⟨y, h⟩ ↦ ⟨y, by rw [Graph.induce_isLink]; exact ⟨h, hx, hClosed h⟩⟩⟩
  have hloop_eq : (G.induce S).loopSet x = G.loopSet x := by
    ext e
    rw [Graph.mem_loopSet, Graph.mem_loopSet, ← Graph.isLink_self_iff,
      ← Graph.isLink_self_iff, Graph.induce_isLink]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx, hx⟩⟩
  rw [(G.induce S).degree_eq_ncard_add_ncard (hinc_eq ▸ hinc_fin),
    G.degree_eq_ncard_add_ncard hinc_fin, hinc_eq, hloop_eq]

/-- **Main Non-Shuffle-Square Theorem for Alternating Binary Words**: for $n \ge 1$ and positive
integer sequences $(a_0, \dots, a_n)$ and $(b_0, \dots, b_{n-1})$, if $a_0$ and $a_n$ are odd,
$a_1, \dots, a_{n-1}$ are even, and $(b_0, \dots, b_{n-1})$ admits no equal-sum bipartition
$\sum_{j \in I} b_j = \sum_{j \notin I} b_j$, then
$W = \mathtt{1}^{a_0}\mathtt{0}^{b_0}\cdots\mathtt{0}^{b_{n-1}}\mathtt{1}^{a_n}$ is not a shuffle
square. -/
theorem not_isShuffleSquare_abbaWord {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 1) → ℕ} {b : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (ha0 : Odd (a 0)) (han : Odd (a (Fin.last n)))
    (ha_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → Even (a i))
    (hb_nosplit : ∀ I : Finset (Fin n), ∑ j ∈ I, b j ≠ ∑ j ∈ Iᶜ, b j) :
    ¬ IsShuffleSquare (abbaWord a b) := by
  classical
  have hus : IsRunSpec (abbaRunSpec a b) := isRunSpec_abbaRunSpec ha hb
  rw [abbaWord_def, isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  rintro ⟨μ', hlet', hdeg', hnf'⟩
  have hlen : (abbaRunSpec a b).length = 2 * n + 1 := length_abbaRunSpec a b
  let iso : Fin (abbaRunSpec a b).length ≃o Fin (2 * n + 1) := Fin.castOrderIso hlen
  let μ : Fin (2 * n + 1) → Fin (2 * n + 1) → ℕ := fun u v ↦ μ' (iso.symm u) (iso.symm v)
  let G := multigraphOfWeight (2 * n + 1) μ
  have hG_fin : E(G).Finite := finite_edgeSet_multigraphOfWeight (2 * n + 1) μ
  have hG_nf : IsNestFree G := by
    rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
    simpa [iso.symm.lt_iff_lt] using
      (isNestFree_multigraphOfWeight_iff _ μ').mp hnf'
        (iso.symm i₁) (iso.symm j₁) (iso.symm i₂) (iso.symm j₂)
        (iso.symm.monotone h₁) (iso.symm.monotone h₂) hp₁ hp₂
  have hG_par : ∀ ⦃e x y⦄, G.IsLink e x y → x.1 % 2 = y.1 % 2 := by
    rintro ⟨u, v, k⟩ x y hlink
    obtain ⟨huv, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have hu_lt : u.1 < (abbaRunSpec a b).length := by rw [hlen]; exact u.2
    have hv_lt : v.1 < (abbaRunSpec a b).length := by rw [hlen]; exact v.2
    have hlet_uv : ((abbaRunSpec a b)[u.1]'hu_lt).1 = ((abbaRunSpec a b)[v.1]'hv_lt).1 :=
      hlet' (iso.symm u) (iso.symm v) (iso.symm.monotone huv) (Nat.zero_lt_of_lt hk)
    rw [getElem_abbaRunSpec_fst, getElem_abbaRunSpec_fst] at hlet_uv
    have hpar_uv : u.1 % 2 = v.1 % 2 := by
      rcases Nat.mod_two_eq_zero_or_one u.1 with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one v.1 with hv | hv <;> simp_all
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpar_uv
    · exact hpar_uv.symm
  have hG_deg : ∀ x : Fin (2 * n + 1),
      G.degree x = ((abbaRunSpec a b)[x.1]'(by rw [hlen]; exact x.2)).2 := by
    intro x
    have hd := hdeg' (iso.symm x)
    rw [degree_multigraphOfWeight] at hd ⊢
    have h₁ : (∑ y : Fin (2 * n + 1), if x ≤ y then μ x y else 0) =
        ∑ y', if iso.symm x ≤ y' then μ' (iso.symm x) y' else 0 :=
      Fintype.sum_equiv iso.symm _ _ fun y ↦ by simp [μ, iso.symm.le_iff_le]
    have h₂ : (∑ y : Fin (2 * n + 1), if y ≤ x then μ y x else 0) =
        ∑ y', if y' ≤ iso.symm x then μ' y' (iso.symm x) else 0 :=
      Fintype.sum_equiv iso.symm _ _ fun y ↦ by simp [μ, iso.symm.le_iff_le]
    rw [h₁, h₂, hd]
    rfl
  let V₁ : Set (Fin (2 * n + 1)) := {x | x.1 % 2 = 0}
  let V₀ : Set (Fin (2 * n + 1)) := {x | x.1 % 2 = 1}
  let G₁ := G.induce V₁
  let G₀ := G.induce V₀
  have hG_V : V(G) = Set.univ := vertexSet_multigraphOfWeight (2 * n + 1) μ
  have hG₁_le : G₁ ≤ G := G.induce_le (by rw [hG_V]; exact subset_univ V₁)
  have hG₀_le : G₀ ≤ G := G.induce_le (by rw [hG_V]; exact subset_univ V₀)
  let hCompat : G₁.Compatible G₀ := Graph.Compatible.of_le_le hG₁_le hG₀_le
  have hDisj : Disjoint V(G₁) V(G₀) := by
    rw [Graph.vertexSet_induce, Graph.vertexSet_induce, Set.disjoint_left]
    intro x hx₁ hx₀
    change x.1 % 2 = 0 at hx₁; change x.1 % 2 = 1 at hx₀; omega
  have hNF_union : IsNestFree hCompat.union :=
    hG_nf.mono (hCompat.union_le_iff.mpr ⟨hG₁_le, hG₀_le⟩)
  have hG₁_fin : Finite E(G₁) := (hG_fin.subset hG₁_le.edgeSet_mono).to_subtype
  have hG₀_fin : Finite E(G₀) := (hG_fin.subset hG₀_le.edgeSet_mono).to_subtype
  have hdeg_G₁ : ∀ i : Fin (n + 1), G₁.degree ⟨2 * i.1, by omega⟩ = a i := by
    intro i
    let x : Fin (2 * n + 1) := ⟨2 * i.1, by omega⟩
    have hx : x ∈ V₁ := by change (2 * i.1) % 2 = 0; omega
    have hcl : ∀ ⦃e y⦄, G.IsLink e x y → y ∈ V₁ := fun _ _ hl ↦ (hG_par hl).symm.trans hx
    rw [degree_induce_eq_of_closed hG_fin hx hcl, hG_deg x]
    exact congrArg Prod.snd (getElem_abbaRunSpec_even a b i (by rw [hlen]; omega))
  have hdeg_G₀ : ∀ j : Fin n, G₀.degree ⟨2 * j.1 + 1, by omega⟩ = b j := by
    intro j
    let x : Fin (2 * n + 1) := ⟨2 * j.1 + 1, by omega⟩
    have hx : x ∈ V₀ := by change (2 * j.1 + 1) % 2 = 1; omega
    have hcl : ∀ ⦃e y⦄, G.IsLink e x y → y ∈ V₀ := fun _ _ hl ↦ (hG_par hl).symm.trans hx
    rw [degree_induce_eq_of_closed hG_fin hx hcl, hG_deg x]
    exact congrArg Prod.snd (getElem_abbaRunSpec_odd a b j (by rw [hlen]; omega))
  -- Step 1: G₀ is not bipartite, hence contains an odd cycle.
  have hnot_bip : ¬ G₀.IsBipartite := by
    intro hbip
    obtain ⟨A, B, hAV, hBV, hAB⟩ := Graph.isBipartite_iff_exists_subset_vertexSet.mp hbip
    let emb₀ : Fin n ↪ Fin (2 * n + 1) :=
      ⟨fun j ↦ ⟨2 * j.1 + 1, by omega⟩,
        fun j₁ j₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    let I : Finset (Fin n) := Finset.univ.filter fun j ↦ emb₀ j ∈ A
    let S : Finset (Fin (2 * n + 1)) := I.map emb₀
    let T : Finset (Fin (2 * n + 1)) := Iᶜ.map emb₀
    have hS_set : (S : Set (Fin (2 * n + 1))) = A := by
      ext x
      simp only [S, I, Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨j, hjA, hjx⟩ ↦ hjx ▸ hjA, fun hxA ↦ ?_⟩
      have hx₀ : x.1 % 2 = 1 := by simpa [G₀, V₀] using hAV hxA
      exact ⟨⟨x.1 / 2, by omega⟩, by convert hxA; ext; change 2 * (x.1 / 2) + 1 = x.1; omega,
        Fin.ext (by change 2 * (x.1 / 2) + 1 = x.1; omega)⟩
    have hB_eq : B = V(G₀) \ A := hAB.right_eq_sdiff_vertexSet hBV
    have hT_set : (T : Set (Fin (2 * n + 1))) = B := by
      rw [hB_eq]
      ext x
      simp only [T, I, Finset.mem_coe, Finset.mem_map, Finset.mem_compl, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_sdiff]
      refine ⟨fun ⟨j, hjnotA, hjx⟩ ↦ ⟨hjx ▸ (by change (2 * j.1 + 1) % 2 = 1; omega),
        hjx ▸ hjnotA⟩, fun ⟨hxV, hxnotA⟩ ↦ ?_⟩
      have hx₀ : x.1 % 2 = 1 := by simpa [G₀, V₀] using hxV
      refine ⟨⟨x.1 / 2, by omega⟩, fun hmem ↦ hxnotA ?_,
        Fin.ext (by change 2 * (x.1 / 2) + 1 = x.1; omega)⟩
      convert hmem; ext; change x.1 = 2 * (x.1 / 2) + 1; omega
    have hind_A : E(G₀.induce A) = ∅ := by
      ext e; simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro x y hxy hxA hyA
      rcases hAB.mem_of_isLink hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
      · exact Set.disjoint_left.mp hAB.disjoint hyA hyB
      · exact Set.disjoint_left.mp hAB.disjoint hxA hxB
    have hind_B : E(G₀.induce B) = ∅ := by
      ext e; simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      intro x y hxy hxB hyB
      rcases hAB.mem_of_isLink hxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
      · exact Set.disjoint_left.mp hAB.disjoint hxA hxB
      · exact Set.disjoint_left.mp hAB.disjoint hyA hyB
    have hsumS : ∑ x ∈ S, G₀.degree x = (G₀.edgeCut A).ncard := by
      have h := G₀.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut (S := S)
        (hS_set.symm ▸ hAV)
      rw [hS_set, hind_A, Set.ncard_empty, mul_zero, zero_add] at h
      exact h
    have hsumT : ∑ x ∈ T, G₀.degree x = (G₀.edgeCut A).ncard := by
      have h := G₀.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut (S := T)
        (hT_set.symm ▸ hBV)
      rw [hT_set, hind_B, Set.ncard_empty, mul_zero, zero_add, hB_eq,
        G₀.edgeCut_vertexSet_diff] at h
      exact h
    have hsumI : ∑ j ∈ I, b j = ∑ x ∈ S, G₀.degree x := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ (hdeg_G₀ j).symm
    have hsumIc : ∑ j ∈ Iᶜ, b j = ∑ x ∈ T, G₀.degree x := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ (hdeg_G₀ j).symm
    exact hb_nosplit I (by rw [hsumI, hsumS, ← hsumT, ← hsumIc])
  have hex_odd_cycle : ∃ (x : Fin (2 * n + 1)) (c : G₀.Walk x x), c.IsCycle ∧ Odd c.length := by
    by_contra hno
    push Not at hno
    exact hnot_bip (Graph.isBipartite_iff_forall_isCycle_even.mpr fun x c hc ↦ hno x c hc)
  obtain ⟨x₀, c, hc, hc_odd⟩ := hex_odd_cycle
  -- Step 2: {0, Fin.last (2 * n)} are the unique odd-degree vertices of G₁, hence connected.
  have h0_mem : (0 : Fin (2 * n + 1)) ∈ V(G₁) := by
    rw [Graph.vertexSet_induce]; simp [V₁]
  have hlast_mem : (Fin.last (2 * n) : Fin (2 * n + 1)) ∈ V(G₁) := by
    rw [Graph.vertexSet_induce]; simp [V₁, Fin.last]
  have hne_ends : (0 : Fin (2 * n + 1)) ≠ Fin.last (2 * n) := by
    intro h; have hv := congrArg Fin.val h; simp [Fin.last] at hv; omega
  let oddVerts : Finset (Fin (2 * n + 1)) :=
    Finset.univ.filter fun y ↦ y ∈ V(G₁) ∧ Odd (G₁.degree y)
  have hoddVerts_eq : oddVerts = {0, Fin.last (2 * n)} := by
    ext y
    simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hyV, hoddy⟩
      have hy₁ : y.1 % 2 = 0 := by simpa [G₁, V₁] using hyV
      let i : Fin (n + 1) := ⟨y.1 / 2, by omega⟩
      have hy_eq : y = ⟨2 * i.1, by omega⟩ := Fin.ext (by change y.1 = 2 * (y.1 / 2); omega)
      rw [hy_eq, hdeg_G₁ i] at hoddy
      by_cases hi0 : i = 0
      · left; have hi0' : y.1 / 2 = 0 := congrArg Fin.val hi0
        ext; change y.1 = 0; omega
      · by_cases hin : i = Fin.last n
        · right; have hin' : y.1 / 2 = n := congrArg Fin.val hin
          ext; change y.1 = 2 * n; omega
        · exact absurd (ha_mid i hi0 hin) (Nat.not_even_iff_odd.mpr hoddy)
    · rintro (rfl | rfl)
      · exact ⟨h0_mem, by simpa using (hdeg_G₁ 0).symm ▸ ha0⟩
      · refine ⟨hlast_mem, ?_⟩
        have hlast_eq : (Fin.last (2 * n) : Fin (2 * n + 1)) =
            ⟨2 * (Fin.last n).1, by simp [Fin.last]⟩ := Fin.ext (by simp [Fin.last])
        rw [hlast_eq, hdeg_G₁ (Fin.last n)]
        exact han
  have hcard_odd : oddVerts.card = 2 := by
    rw [hoddVerts_eq]; exact Finset.card_pair hne_ends
  have hreach : G₁.Reachable 0 (Fin.last (2 * n)) := by
    let K : Set (Fin (2 * n + 1)) := {y | G₁.Reachable 0 y}
    let Kf : Finset (Fin (2 * n + 1)) := Finset.univ.filter (· ∈ K)
    have hKf_set : (Kf : Set (Fin (2 * n + 1))) = K := by ext y; simp [Kf]
    have hKV : (Kf : Set (Fin (2 * n + 1))) ⊆ V(G₁) := by
      rw [hKf_set]; intro y hy; exact hy.right_mem
    have hmod := G₁.card_filter_odd_degree_modEq_ncard_edgeCut hKV
    rw [hKf_set, Graph.edgeCut_setOf_reachable, Set.ncard_empty] at hmod
    let F := Kf.filter fun y ↦ Odd (G₁.degree y)
    have hF_sub : F ⊆ oddVerts := fun y hy ↦ by
      obtain ⟨hyK, hoddy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hKV hyK, hoddy⟩
    have h0_F : (0 : Fin (2 * n + 1)) ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
        Graph.Reachable.refl h0_mem⟩, ?_⟩
      exact (Finset.mem_filter.mp (hoddVerts_eq ▸ Finset.mem_insert_self 0 _)).2.2
    have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨0, h0_F⟩
    have hF_le : F.card ≤ 2 := (Finset.card_le_card hF_sub).trans hcard_odd.le
    have hF_mod : F.card % 2 = 0 := hmod
    have hF_eq : F = oddVerts :=
      Finset.eq_of_subset_of_card_le hF_sub (by omega)
    have hlast_F : Fin.last (2 * n) ∈ F := by
      rw [hF_eq, hoddVerts_eq]; simp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hlast_F).1).2
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  -- Step 3: Apply the ordered path--cycle parity theorem to obtain a contradiction.
  have hc_even : Even c.length :=
    even_cycle_of_isNestFree_path_union_cycle hCompat hDisj hp h0_mem hc hNF_union
  exact (Nat.not_even_iff_odd.mpr hc_odd) hc_even

/-- Uniform-zero corollary: for $r \ge 1$, $m \ge 1$, and positive integers $(a_0, \dots, a_{2m-1})$
with $a_0$ and $a_{2m-1}$ odd and $a_1, \dots, a_{2m-2}$ even, the alternating word
$\mathtt{1}^{a_0}\mathtt{0}^r\mathtt{1}^{a_1}\mathtt{0}^r\cdots\mathtt{0}^r\mathtt{1}^{a_{2m-1}}$
is not a shuffle square. -/
theorem not_isShuffleSquare_abbaConstZero {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {a : Fin (2 * m - 1 + 1) → ℕ} (ha : ∀ i, 1 ≤ a i)
    (ha0 : Odd (a 0)) (han : Odd (a (Fin.last (2 * m - 1))))
    (ha_mid : ∀ i, i ≠ 0 → i ≠ Fin.last (2 * m - 1) → Even (a i)) :
    ¬ IsShuffleSquare (abbaWord a (fun _ : Fin (2 * m - 1) ↦ r)) := by
  refine not_isShuffleSquare_abbaWord (by omega) ha (fun _ ↦ hr) ha0 han ha_mid fun I hsum ↦ ?_
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have hcards : I.card = Iᶜ.card := Nat.eq_of_mul_eq_mul_right (by omega) hsum
  have htot : I.card + Iᶜ.card = 2 * m - 1 := by
    simp [Finset.card_add_card_compl]
  omega

/-- Run-length vector $(1, 2, 2, \dots, 2, 1)$ of length $n + 1$ for
$(\mathtt{1}\mathtt{0}^r\mathtt{1})^n$. -/
def abbaPowerOnes (n : ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦ if i = 0 ∨ i = Fin.last n then 1 else 2

/-- Unfolding characterization of `abbaPowerOnes`. -/
theorem abbaPowerOnes_def (n : ℕ) (i : Fin (n + 1)) :
    abbaPowerOnes n i = if i = 0 ∨ i = Fin.last n then 1 else 2 := by rfl

/-- For every $n \ge 1$ and $r$, the concatenation power
$(\mathtt{1}\mathtt{0}^r\mathtt{1})^n$ coincides with
`abbaWord (abbaPowerOnes n) (fun _ ↦ r)`. -/
theorem wordPow_one_zero_one_eq_abbaWord (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    wordPow ([true] ++ List.replicate r false ++ [true]) n =
      abbaWord (abbaPowerOnes n) (fun _ : Fin n ↦ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero =>
    rw [wordPow_one, abbaWord_succ, abbaWord_zero]
    simp [abbaPowerOnes_def, Fin.last]
  | succ k ih =>
    rw [wordPow_succ, ih]
    conv_lhs => rw [abbaWord_succ]
    conv_rhs => rw [abbaWord_succ, abbaWord_succ]
    have ha0 : abbaPowerOnes (k + 1 + 1) 0 = 1 := by simp [abbaPowerOnes_def]
    have hk0 : abbaPowerOnes (k + 1) 0 = 1 := by simp [abbaPowerOnes_def]
    have hsucc0 : abbaPowerOnes (k + 1 + 1) (0 : Fin (k + 1 + 1)).succ = 2 := by
      rw [abbaPowerOnes_def]
      split_ifs with h
      · rcases h with h | h <;> simp [Fin.ext_iff, Fin.last] at h
      · rfl
    have htail : (fun i : Fin (k + 1) ↦ abbaPowerOnes (k + 1 + 1) i.succ.succ) =
        (fun i : Fin (k + 1) ↦ abbaPowerOnes (k + 1) i.succ) := by
      ext i
      rw [abbaPowerOnes_def, abbaPowerOnes_def]
      have hlast : (i.succ.succ = Fin.last (k + 1 + 1)) ↔ (i.succ = Fin.last (k + 1)) := by
        simp [Fin.ext_iff, Fin.last]
      simp [Fin.succ_ne_zero, hlast]
    rw [ha0, hk0, hsucc0, htail]
    simp [List.replicate_succ, List.append_assoc]

/-- For every $r \ge 1$ and $m \ge 1$, the word $(\mathtt{1}\mathtt{0}^r\mathtt{1})^{2m-1}$ is not
a shuffle square. -/
theorem not_isShuffleSquare_wordPow_one_zero_one_odd {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ¬ IsShuffleSquare (wordPow ([true] ++ List.replicate r false ++ [true]) (2 * m - 1)) := by
  rw [wordPow_one_zero_one_eq_abbaWord r (by omega)]
  refine not_isShuffleSquare_abbaConstZero hr hm
    (fun i ↦ by rw [abbaPowerOnes_def]; split_ifs <;> omega)
    (by rw [abbaPowerOnes_def]; simp)
    (by rw [abbaPowerOnes_def]; simp)
    fun i hi0 hin ↦ ?_
  rw [abbaPowerOnes_def]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact absurd rfl hi0
    · exact absurd rfl hin
  · exact ⟨1, rfl⟩

/-- **Resolution of the Odd ABBA Problem**: for every odd integer $n$, the word
$(\mathtt{1001})^n$ is not a shuffle square. -/
theorem not_isShuffleSquare_wordPow_abba_odd {n : ℕ} (hn : Odd n) :
    ¬ IsShuffleSquare (wordPow [true, false, false, true] n) := by
  obtain ⟨k, rfl⟩ := hn
  have hm : 1 ≤ k + 1 := by omega
  have h2m : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hword : ([true] ++ List.replicate 2 false ++ [true]) = [true, false, false, true] := rfl
  simpa [h2m, hword] using not_isShuffleSquare_wordPow_one_zero_one_odd (r := 2) (m := k + 1)
    (by omega) hm

/-! ### Dominant-Run Criterion and Benchmark Examples -/

/-- Dominant-run sufficient condition: if some `0`-run $b_{j_0}$ satisfies
$2 b_{j_0} > \sum_j b_j$, then $(b_0, \dots, b_{n-1})$ admits no equal-sum bipartition, so under
the odd/even `1`-run hypothesis $W(a, b)$ is not a shuffle square. -/
theorem not_isShuffleSquare_of_two_mul_gt_sum {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 1) → ℕ} {b : Fin n → ℕ}
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j)
    (ha0 : Odd (a 0)) (han : Odd (a (Fin.last n)))
    (ha_mid : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n → Even (a i))
    {j₀ : Fin n} (hdom : ∑ j : Fin n, b j < 2 * b j₀) :
    ¬ IsShuffleSquare (abbaWord a b) := by
  refine not_isShuffleSquare_abbaWord hn ha hb ha0 han ha_mid fun I hsum ↦ ?_
  have htot : ∑ j ∈ I, b j + ∑ j ∈ Iᶜ, b j = ∑ j : Fin n, b j :=
    Finset.sum_add_sum_compl I b
  by_cases hj₀ : j₀ ∈ I
  · have hle : b j₀ ≤ ∑ j ∈ I, b j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀
    omega
  · have hle : b j₀ ≤ ∑ j ∈ Iᶜ, b j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_compl.mpr hj₀)
    omega

/-- The dominant-zero benchmark word
$\mathtt{1}\mathtt{0}^2\mathtt{1}^2\mathtt{0}^2\mathtt{1}^2\mathtt{0}^{10}$ concatenated with
$\mathtt{1}^2\mathtt{0}^2\mathtt{1}^2\mathtt{0}^2\mathtt{1}$. -/
def exampleTwoWord : List Bool :=
  abbaWord ![1, 2, 2, 2, 2, 1] ![2, 2, 10, 2, 2]

/-- Unfolding characterization of `exampleTwoWord`. -/
theorem exampleTwoWord_def :
    exampleTwoWord = abbaWord ![1, 2, 2, 2, 2, 1] ![2, 2, 10, 2, 2] := by rfl

/-- `exampleTwoWord` satisfies $2 \max_j b_j = 20 > 18 = \sum_j b_j$ and is not a shuffle
square. -/
theorem not_isShuffleSquare_exampleTwoWord : ¬ IsShuffleSquare exampleTwoWord := by
  rw [exampleTwoWord_def]
  refine not_isShuffleSquare_of_two_mul_gt_sum (by omega)
    (fun i ↦ by fin_cases i <;> decide)
    (fun j ↦ by fin_cases j <;> decide)
    (by decide) (by decide)
    (fun i hi0 hin ↦ by fin_cases i <;> simp [Fin.last] at hi0 hin ⊢)
    (j₀ := 2) ?_
  decide

/-- The $12$-bit binary word $W = \mathtt{101100110001}$ demonstrating that the equal-sum
obstruction is not necessary for non-shuffle-squareness. -/
def exampleThreeWord : List Bool :=
  [true, false, true, true, false, false, true, true, false, false, false, true]

/-- Unfolding characterization of `exampleThreeWord`. -/
theorem exampleThreeWord_def :
    exampleThreeWord =
      [true, false, true, true, false, false, true, true, false, false, false, true] := by rfl

/-- `exampleThreeWord` equals `abbaWord ![1, 2, 2, 1] ![1, 2, 3]`, where `![1, 2, 3]` splits into
equal-sum subsets $1 + 2 = 3$. -/
theorem exampleThreeWord_eq_abbaWord_and_has_split :
    exampleThreeWord = abbaWord ![1, 2, 2, 1] ![1, 2, 3] ∧
      ∃ I : Finset (Fin 3), ∑ j ∈ I, (![1, 2, 3] : Fin 3 → ℕ) j =
        ∑ j ∈ Iᶜ, (![1, 2, 3] : Fin 3 → ℕ) j := by
  refine ⟨?_, ⟨{0, 1}, by decide⟩⟩
  rw [exampleThreeWord_def, abbaWord_succ, abbaWord_succ, abbaWord_succ, abbaWord_zero]
  rfl

private theorem sum_fin_seven (f : Fin 7 → ℕ) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
  omega

/-- Despite violating the non-bipartition hypothesis ($1 + 2 = 3$), $W = \mathtt{101100110001}$ is
not a shuffle square. -/
theorem not_isShuffleSquare_exampleThreeWord : ¬ IsShuffleSquare exampleThreeWord := by
  let us : List (Bool × ℕ) :=
    [(true, 1), (false, 1), (true, 2), (false, 2), (true, 2), (false, 3), (true, 1)]
  have hus : IsRunSpec us := by decide
  have hw : exampleThreeWord = wordOfRuns us := by
    rw [exampleThreeWord_def, wordOfRuns_def]; rfl
  rw [hw, isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  rintro ⟨μ, hlet, hdeg, hnf⟩
  have hnf' := (isNestFree_multigraphOfWeight_iff 7 μ).mp hnf
  have hdiff : ∀ i j : Fin 7, i ≤ j → (us[i.1]).1 ≠ (us[j.1]).1 → μ i j = 0 := by
    intro i j hij hne; by_contra h; exact hne (hlet i j hij (Nat.pos_of_ne_zero h))
  have hno : ∀ i₁ j₁ i₂ j₂ : Fin 7, i₁ ≤ j₁ → i₂ ≤ j₂ → (i₁ < i₂ ∧ j₂ < j₁) →
      0 < μ i₁ j₁ → μ i₂ j₂ = 0 := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hnest hp₁
    by_contra h; exact hnf' i₁ j₁ i₂ j₂ h₁ h₂ hp₁ (Nat.pos_of_ne_zero h) hnest
  have hno' : ∀ i₁ j₁ i₂ j₂ : Fin 7, i₁ ≤ j₁ → i₂ ≤ j₂ → (i₁ < i₂ ∧ j₂ < j₁) →
      0 < μ i₂ j₂ → μ i₁ j₁ = 0 := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hnest hp₂
    by_contra h; exact hnf' i₁ j₁ i₂ j₂ h₁ h₂ (Nat.pos_of_ne_zero h) hp₂ hnest
  have hd : ∀ i : Fin 7,
      (μ i 0 * if i ≤ 0 then 1 else 0) + (μ i 1 * if i ≤ 1 then 1 else 0) +
      (μ i 2 * if i ≤ 2 then 1 else 0) + (μ i 3 * if i ≤ 3 then 1 else 0) +
      (μ i 4 * if i ≤ 4 then 1 else 0) + (μ i 5 * if i ≤ 5 then 1 else 0) +
      (μ i 6 * if i ≤ 6 then 1 else 0) +
      ((μ 0 i * if (0 : Fin 7) ≤ i then 1 else 0) + (μ 1 i * if (1 : Fin 7) ≤ i then 1 else 0) +
       (μ 2 i * if (2 : Fin 7) ≤ i then 1 else 0) + (μ 3 i * if (3 : Fin 7) ≤ i then 1 else 0) +
       (μ 4 i * if (4 : Fin 7) ≤ i then 1 else 0) + (μ 5 i * if (5 : Fin 7) ≤ i then 1 else 0) +
       (μ 6 i * if (6 : Fin 7) ≤ i then 1 else 0)) = (us[i.1]).2 := fun i ↦ by
    have h := (degree_multigraphOfWeight 7 μ i).symm.trans (hdeg i)
    rw [sum_fin_seven, sum_fin_seven] at h
    simpa only [mul_ite, mul_one, mul_zero] using h
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  have hd4 := hd 4; have hd5 := hd 5; have hd6 := hd 6
  simp only [Fin.isValue, Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.reduceLeDiff, le_refl, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
    show (3 : Fin 7).1 = 3 from rfl, show (4 : Fin 7).1 = 4 from rfl,
    show (5 : Fin 7).1 = 5 from rfl, show (6 : Fin 7).1 = 6 from rfl,
    hdiff 0 1 (by decide) (by decide), hdiff 0 3 (by decide) (by decide),
    hdiff 0 5 (by decide) (by decide), hdiff 1 2 (by decide) (by decide),
    hdiff 1 4 (by decide) (by decide), hdiff 1 6 (by decide) (by decide),
    hdiff 2 3 (by decide) (by decide), hdiff 2 5 (by decide) (by decide),
    hdiff 3 4 (by decide) (by decide), hdiff 3 6 (by decide) (by decide),
    hdiff 4 5 (by decide) (by decide), hdiff 5 6 (by decide) (by decide)]
    at hd0 hd1 hd2 hd3 hd4 hd5 hd6
  change (μ 0 0 + μ 0 2 + μ 0 4 + μ 0 6) + μ 0 0 = 1 at hd0
  change (μ 1 1 + μ 1 3 + μ 1 5) + μ 1 1 = 1 at hd1
  change (μ 2 2 + μ 2 4 + μ 2 6) + (μ 0 2 + μ 2 2) = 2 at hd2
  change (μ 3 3 + μ 3 5) + (μ 1 3 + μ 3 3) = 2 at hd3
  change (μ 4 4 + μ 4 6) + (μ 0 4 + μ 2 4 + μ 4 4) = 2 at hd4
  change μ 5 5 + (μ 1 5 + μ 3 5 + μ 5 5) = 3 at hd5
  change μ 6 6 + (μ 0 6 + μ 2 6 + μ 4 6 + μ 6 6) = 1 at hd6
  by_cases h15 : 0 < μ 1 5
  · have h33 := hno 1 5 3 3 (by decide) (by decide) (by decide) h15
    have h22 := hno 1 5 2 2 (by decide) (by decide) (by decide) h15
    have h24 := hno 1 5 2 4 (by decide) (by decide) (by decide) h15
    have h26 := hno' 2 6 3 5 (by decide) (by decide) (by decide) (by omega)
    omega
  · have h55 : 0 < μ 5 5 := by omega
    have h06 := hno' 0 6 5 5 (by decide) (by decide) (by decide) h55
    have h26 := hno' 2 6 5 5 (by decide) (by decide) (by decide) h55
    have h46 := hno' 4 6 5 5 (by decide) (by decide) (by decide) h55
    omega

/-! ### Path-Rescuing Ordered Nest-Free Multigraphs -/

private theorem sum_univ_eq_single_of_zero {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (a : ι) (hz : ∀ x, x ≠ a → f x = 0) :
    ∑ x : ι, f x = f a :=
  Finset.sum_eq_single a (fun x _ hx ↦ hz x hx) (fun h ↦ absurd (Finset.mem_univ a) h)

private theorem sum_univ_eq_add_of_zero {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (a b : ι) (hab : a ≠ b) (hz : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : ι, f x = f a + f b := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero fun x hx ↦ hz x
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx),
    add_zero]

private theorem sum_stepTwo_right_eq {N : ℕ} (w : Fin N → Fin N → ℕ) (g : ℕ → ℕ) (u : Fin N)
    (hw : ∀ j : Fin N, w u j = if j.1 = u.1 + 2 then g u.1 else 0) :
    (∑ j : Fin N, if u ≤ j then w u j else 0) = if u.1 + 2 < N then g u.1 else 0 := by
  split_ifs with hu
  · let j₀ : Fin N := ⟨u.1 + 2, hu⟩
    have hle : u ≤ j₀ := by change u.1 ≤ u.1 + 2; omega
    rw [sum_univ_eq_single_of_zero _ j₀ fun j hj ↦ ?_]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hw j₀]; simp [j₀]
    · rw [hw j]; have : j.1 ≠ u.1 + 2 := fun h ↦ hj (Fin.ext h)
      simp [this]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hw j]; have : j.1 ≠ u.1 + 2 := by have := j.2; omega
    simp [this]

private theorem sum_stepTwo_left_eq {N : ℕ} (w : Fin N → Fin N → ℕ) (g : ℕ → ℕ) (u : Fin N)
    (hw : ∀ i : Fin N, w i u = if u.1 = i.1 + 2 then g i.1 else 0) :
    (∑ i : Fin N, if i ≤ u then w i u else 0) = if 2 ≤ u.1 then g (u.1 - 2) else 0 := by
  split_ifs with hu
  · let i₀ : Fin N := ⟨u.1 - 2, by have := u.2; omega⟩
    have hle : i₀ ≤ u := by change u.1 - 2 ≤ u.1; omega
    have hstep : u.1 = i₀.1 + 2 := by dsimp [i₀]; omega
    rw [sum_univ_eq_single_of_zero _ i₀ fun i hi ↦ ?_]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, hw i₀,
        ite_eq_left_iff.mpr fun h ↦ absurd hstep h]
    · rw [hw i]; have : u.1 ≠ i.1 + 2 := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
      simp [this]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hw i]; have : u.1 ≠ i.1 + 2 := by omega
    simp [this]

/-- Multiplicity table on `Fin (2 * s + 2)` rescuing an odd path on odd indices
`1, 3, ..., 2 * s + 1` via the preceding even index `0`, pairing the even indices
`0, 2, ..., 2 * s` into `(s + 1) / 2` double edges. -/
def rescuerLeftWeight (s : ℕ) (i j : Fin (2 * s + 2)) : ℕ :=
  if j.1 = i.1 + 2 then
    if i.1 % 2 = 1 then 1
    else if i.1 % 4 = 0 then 2
    else 0
  else 0

/-- Unfolding characterization of `rescuerLeftWeight`. -/
theorem rescuerLeftWeight_def (s : ℕ) (i j : Fin (2 * s + 2)) :
    rescuerLeftWeight s i j =
      if j.1 = i.1 + 2 then
        if i.1 % 2 = 1 then 1
        else if i.1 % 4 = 0 then 2
        else 0
      else 0 := by rfl

private theorem pos_rescuerLeftWeight_imp {s : ℕ} {i j : Fin (2 * s + 2)}
    (hp : 0 < rescuerLeftWeight s i j) : j.1 = i.1 + 2 := by
  rw [rescuerLeftWeight_def] at hp; split_ifs at hp; all_goals omega

/-- **Left-Rescuer Ordered Graph Construction**: for odd $s$, the ordered multigraph on
`Fin (2 * s + 2)` given by `rescuerLeftWeight s` is nest-free, links only same-parity vertices,
realizes the path of odd length $s$ on `{1, 3, ..., 2 * s + 1}` (degrees $1$ at endpoints and $2$
internally), and realizes a $2$-regular subgraph on `{0, 2, ..., 2 * s}`. -/
theorem observation_rescuer_left {s : ℕ} (hs : Odd s) :
    let G := multigraphOfWeight (2 * s + 2) (rescuerLeftWeight s)
    IsNestFree G ∧
      (∀ ⦃e u v⦄, G.IsLink e u v → u.1 % 2 = v.1 % 2) ∧
      (∀ u : Fin (2 * s + 2), G.degree u = if u.1 = 1 ∨ u.1 = 2 * s + 1 then 1 else 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ _ _ hp₁ hp₂ ⟨hlt₁, hlt₂⟩
    have h₁ := pos_rescuerLeftWeight_imp hp₁; have h₂ := pos_rescuerLeftWeight_imp hp₂
    change i₁.1 < i₂.1 at hlt₁; change j₂.1 < j₁.1 at hlt₂; omega
  · rintro ⟨a, b, k⟩ u v hlink
    obtain ⟨_, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have hab := pos_rescuerLeftWeight_imp (Nat.zero_lt_of_lt hk)
    rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro u
    rw [degree_multigraphOfWeight,
      sum_stepTwo_right_eq _ (fun n ↦ if n % 2 = 1 then 1 else if n % 4 = 0 then 2 else 0) u
        (fun j ↦ rescuerLeftWeight_def s u j),
      sum_stepTwo_left_eq _ (fun n ↦ if n % 2 = 1 then 1 else if n % 4 = 0 then 2 else 0) u
        (fun i ↦ rescuerLeftWeight_def s i u)]
    have hu_lt : u.1 < 2 * s + 2 := u.2
    obtain ⟨q, rfl⟩ := hs
    split_ifs <;> omega

/-- Multiplicity table on `Fin (2 * s + 2)` rescuing an odd path on even indices
`0, 2, ..., 2 * s` via the succeeding odd index `2 * s + 1`, pairing the odd indices
`1, 3, ..., 2 * s + 1` into `(s + 1) / 2` double edges. -/
def rescuerRightWeight (s : ℕ) (i j : Fin (2 * s + 2)) : ℕ :=
  if j.1 = i.1 + 2 then
    if i.1 % 2 = 0 then 1
    else if i.1 % 4 = 1 then 2
    else 0
  else 0

/-- Unfolding characterization of `rescuerRightWeight`. -/
theorem rescuerRightWeight_def (s : ℕ) (i j : Fin (2 * s + 2)) :
    rescuerRightWeight s i j =
      if j.1 = i.1 + 2 then
        if i.1 % 2 = 0 then 1
        else if i.1 % 4 = 1 then 2
        else 0
      else 0 := by rfl

private theorem pos_rescuerRightWeight_imp {s : ℕ} {i j : Fin (2 * s + 2)}
    (hp : 0 < rescuerRightWeight s i j) : j.1 = i.1 + 2 := by
  rw [rescuerRightWeight_def] at hp; split_ifs at hp; all_goals omega

/-- **Right-Rescuer Ordered Graph Construction**: for odd $s$, the ordered multigraph on
`Fin (2 * s + 2)` given by `rescuerRightWeight s` is nest-free, links only same-parity vertices,
realizes the path of odd length $s$ on `{0, 2, ..., 2 * s}`, and realizes a $2$-regular subgraph
on `{1, 3, ..., 2 * s + 1}`. -/
theorem observation_rescuer_right {s : ℕ} (hs : Odd s) :
    let G := multigraphOfWeight (2 * s + 2) (rescuerRightWeight s)
    IsNestFree G ∧
      (∀ ⦃e u v⦄, G.IsLink e u v → u.1 % 2 = v.1 % 2) ∧
      (∀ u : Fin (2 * s + 2), G.degree u = if u.1 = 0 ∨ u.1 = 2 * s then 1 else 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ _ _ hp₁ hp₂ ⟨hlt₁, hlt₂⟩
    have h₁ := pos_rescuerRightWeight_imp hp₁; have h₂ := pos_rescuerRightWeight_imp hp₂
    change i₁.1 < i₂.1 at hlt₁; change j₂.1 < j₁.1 at hlt₂; omega
  · rintro ⟨a, b, k⟩ u v hlink
    obtain ⟨_, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have hab := pos_rescuerRightWeight_imp (Nat.zero_lt_of_lt hk)
    rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro u
    rw [degree_multigraphOfWeight,
      sum_stepTwo_right_eq _ (fun n ↦ if n % 2 = 0 then 1 else if n % 4 = 1 then 2 else 0) u
        (fun j ↦ rescuerRightWeight_def s u j),
      sum_stepTwo_left_eq _ (fun n ↦ if n % 2 = 0 then 1 else if n % 4 = 1 then 2 else 0) u
        (fun i ↦ rescuerRightWeight_def s i u)]
    have hu_lt : u.1 < 2 * s + 2 := u.2
    obtain ⟨q, rfl⟩ := hs
    split_ifs <;> omega

/-- Multiplicity table on `Fin (2 * s + 2 * t + 3)` simultaneously rescuing two consecutive odd
paths $P = (0, 2, \dots, 2s)$ and $Q = (2s + 2, \dots, 2s + 2t + 2)$ via a central triangle on
`{2 * s - 1, 2 * s + 1, 2 * s + 3}` flanked by double edges on the remaining odd indices. -/
def twoWayRescuerWeight (s t : ℕ) (i j : Fin (2 * s + 2 * t + 3)) : ℕ :=
  if j.1 = i.1 + 2 then
    if i.1 % 2 = 0 then
      if i.1 = 2 * s then 0 else 1
    else if i.1 < 2 * s - 1 then
      if i.1 % 4 = 1 then 2 else 0
    else if i.1 = 2 * s - 1 ∨ i.1 = 2 * s + 1 then 1
    else if 2 * s + 5 ≤ i.1 ∧ i.1 % 4 = 3 then 2
    else 0
  else if i.1 = 2 * s - 1 ∧ j.1 = 2 * s + 3 then 1
  else 0

/-- Unfolding characterization of `twoWayRescuerWeight`. -/
theorem twoWayRescuerWeight_def (s t : ℕ) (i j : Fin (2 * s + 2 * t + 3)) :
    twoWayRescuerWeight s t i j =
      if j.1 = i.1 + 2 then
        if i.1 % 2 = 0 then
          if i.1 = 2 * s then 0 else 1
        else if i.1 < 2 * s - 1 then
          if i.1 % 4 = 1 then 2 else 0
        else if i.1 = 2 * s - 1 ∨ i.1 = 2 * s + 1 then 1
        else if 2 * s + 5 ≤ i.1 ∧ i.1 % 4 = 3 then 2
        else 0
      else if i.1 = 2 * s - 1 ∧ j.1 = 2 * s + 3 then 1
      else 0 := by rfl

private theorem pos_twoWayRescuerWeight_imp {s t : ℕ} {i j : Fin (2 * s + 2 * t + 3)}
    (hp : 0 < twoWayRescuerWeight s t i j) :
    (j.1 = i.1 + 2 ∧ i.1 ≠ 2 * s) ∨ (i.1 = 2 * s - 1 ∧ j.1 = 2 * s + 3) := by
  rw [twoWayRescuerWeight_def] at hp; split_ifs at hp; all_goals omega

private theorem twoWayDeg_arith {p q n : ℕ}
    (hn : n < 2 * (2 * p + 1) + 2 * (2 * q + 1) + 3)
    (hBL : n ≠ 2 * (2 * p + 1) - 1) (hBR : n ≠ 2 * (2 * p + 1) + 3) :
    (if n + 2 < 2 * (2 * p + 1) + 2 * (2 * q + 1) + 3 then
      if n % 2 = 0 then if n = 2 * (2 * p + 1) then 0 else 1
      else if n < 2 * (2 * p + 1) - 1 then if n % 4 = 1 then 2 else 0
      else if n = 2 * (2 * p + 1) - 1 ∨ n = 2 * (2 * p + 1) + 1 then 1
      else if 2 * (2 * p + 1) + 5 ≤ n ∧ n % 4 = 3 then 2 else 0
    else 0) +
    (if 2 ≤ n then
      if (n - 2) % 2 = 0 then if n - 2 = 2 * (2 * p + 1) then 0 else 1
      else if n - 2 < 2 * (2 * p + 1) - 1 then if (n - 2) % 4 = 1 then 2 else 0
      else if n - 2 = 2 * (2 * p + 1) - 1 ∨ n - 2 = 2 * (2 * p + 1) + 1 then 1
      else if 2 * (2 * p + 1) + 5 ≤ n - 2 ∧ (n - 2) % 4 = 3 then 2 else 0
    else 0) =
    if n = 0 ∨ n = 2 * (2 * p + 1) ∨ n = 2 * (2 * p + 1) + 2 ∨
      n = 2 * (2 * p + 1) + 2 * (2 * q + 1) + 2 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hev | hod
  · have hev2 : (n - 2) % 2 = 0 := by omega
    simp only [hev, hev2, ↓reduceIte]; split_ifs <;> omega
  · have hne : ¬ (n = 0 ∨ n = 2 * (2 * p + 1) ∨ n = 2 * (2 * p + 1) + 2 ∨
        n = 2 * (2 * p + 1) + 2 * (2 * q + 1) + 2) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    by_cases h2 : 2 ≤ n
    · have hod2 : (n - 2) % 2 = 1 := by omega
      simp only [hod, h2, hod2, Nat.one_ne_zero, ↓reduceIte]
      by_cases hlt : n < 2 * (2 * p + 1) - 1
      · have hlt2 : n - 2 < 2 * (2 * p + 1) - 1 := by omega
        simp only [hlt, hlt2, ↓reduceIte]; split_ifs <;> omega
      · by_cases hmid : n = 2 * (2 * p + 1) + 1
        · subst hmid; split_ifs <;> omega
        · have h1 : ¬ (n - 2 < 2 * (2 * p + 1) - 1) := by omega
          have h3 : ¬ (n = 2 * (2 * p + 1) - 1 ∨ n = 2 * (2 * p + 1) + 1) := by omega
          have h4 : ¬ (n - 2 = 2 * (2 * p + 1) - 1 ∨ n - 2 = 2 * (2 * p + 1) + 1) := by omega
          simp only [hlt, h1, h3, h4, ↓reduceIte]; split_ifs <;> omega
    · simp only [hod, h2, Nat.one_ne_zero, ↓reduceIte, add_zero]; split_ifs <;> omega

/-- **Two-Way Rescuer Ordered Graph Construction**: for odd $s$ and odd $t$, the ordered multigraph
on `Fin (2 * s + 2 * t + 3)` given by `twoWayRescuerWeight s t` is nest-free, links only
same-parity vertices, realizes the two consecutive odd paths $P = (0, 2, \dots, 2s)$ and
$Q = (2s + 2, \dots, 2s + 2t + 2)$ on even indices, and realizes a $2$-regular subgraph on odd
indices `{1, 3, ..., 2 * s + 2 * t + 1}`. -/
theorem observation_two_way_rescuer {s t : ℕ} (hs : Odd s) (ht : Odd t) :
    let G := multigraphOfWeight (2 * s + 2 * t + 3) (twoWayRescuerWeight s t)
    IsNestFree G ∧
      (∀ ⦃e u v⦄, G.IsLink e u v → u.1 % 2 = v.1 % 2) ∧
      (∀ u : Fin (2 * s + 2 * t + 3),
        G.degree u =
          if u.1 = 0 ∨ u.1 = 2 * s ∨ u.1 = 2 * s + 2 ∨ u.1 = 2 * s + 2 * t + 2 then 1 else 2) := by
  have hs1 : 1 ≤ s := Odd.pos hs
  have ht1 : 1 ≤ t := Odd.pos ht
  refine ⟨?_, ?_, ?_⟩
  · rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ _ _ hp₁ hp₂ ⟨hlt₁, hlt₂⟩
    have h₁ := pos_twoWayRescuerWeight_imp hp₁; have h₂ := pos_twoWayRescuerWeight_imp hp₂
    change i₁.1 < i₂.1 at hlt₁; change j₂.1 < j₁.1 at hlt₂; omega
  · rintro ⟨a, b, k⟩ u v hlink
    obtain ⟨_, hk, hsym⟩ := multigraphOfWeight_isLink.mp hlink
    have hpar : a.1 % 2 = b.1 % 2 := by
      have h := pos_twoWayRescuerWeight_imp (Nat.zero_lt_of_lt hk); omega
    rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpar
    · exact hpar.symm
  · intro u
    rw [degree_multigraphOfWeight]
    have hu_lt : u.1 < 2 * s + 2 * t + 3 := u.2
    by_cases hu_BL : u.1 = 2 * s - 1
    · have hR : (∑ j : Fin (2 * s + 2 * t + 3),
          if u ≤ j then twoWayRescuerWeight s t u j else 0) = 2 := by
        let j₁ : Fin (2 * s + 2 * t + 3) := ⟨2 * s + 1, by omega⟩
        let j₂ : Fin (2 * s + 2 * t + 3) := ⟨2 * s + 3, by omega⟩
        have hj_ne : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
        rw [sum_univ_eq_add_of_zero _ j₁ j₂ hj_ne]
        · have hl1 : u ≤ j₁ := by change u.1 ≤ 2 * s + 1; omega
          have hl2 : u ≤ j₂ := by change u.1 ≤ 2 * s + 3; omega
          simp only [hl1, hl2, ↓reduceIte, twoWayRescuerWeight_def]
          obtain ⟨p, rfl⟩ := hs; split_ifs <;> dsimp [j₁, j₂] at * <;> omega
        · intro j hj₁ hj₂
          have hv1 : j.1 ≠ 2 * s + 1 := fun h ↦ hj₁ (Fin.ext h)
          have hv2 : j.1 ≠ 2 * s + 3 := fun h ↦ hj₂ (Fin.ext h)
          split_ifs
          · rw [twoWayRescuerWeight_def]; split_ifs <;> omega
          · rfl
      have hL : (∑ i : Fin (2 * s + 2 * t + 3),
          if i ≤ u then twoWayRescuerWeight s t i u else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs
        · rw [twoWayRescuerWeight_def]; obtain ⟨p, rfl⟩ := hs; split_ifs <;> omega
        · rfl
      rw [hR, hL]; split_ifs <;> omega
    · by_cases hu_BR : u.1 = 2 * s + 3
      · have hR : (∑ j : Fin (2 * s + 2 * t + 3),
            if u ≤ j then twoWayRescuerWeight s t u j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs
          · rw [twoWayRescuerWeight_def]; obtain ⟨p, rfl⟩ := hs; split_ifs <;> omega
          · rfl
        have hL : (∑ i : Fin (2 * s + 2 * t + 3),
            if i ≤ u then twoWayRescuerWeight s t i u else 0) = 2 := by
          let i₁ : Fin (2 * s + 2 * t + 3) := ⟨2 * s - 1, by omega⟩
          let i₂ : Fin (2 * s + 2 * t + 3) := ⟨2 * s + 1, by omega⟩
          have hi_ne : i₁ ≠ i₂ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
          rw [sum_univ_eq_add_of_zero _ i₁ i₂ hi_ne]
          · have hl1 : i₁ ≤ u := by change 2 * s - 1 ≤ u.1; omega
            have hl2 : i₂ ≤ u := by change 2 * s + 1 ≤ u.1; omega
            simp only [hl1, hl2, ↓reduceIte, twoWayRescuerWeight_def]
            obtain ⟨p, rfl⟩ := hs; split_ifs <;> dsimp [i₁, i₂] at * <;> omega
          · intro i hi₁ hi₂
            have hv1 : i.1 ≠ 2 * s - 1 := fun h ↦ hi₁ (Fin.ext h)
            have hv2 : i.1 ≠ 2 * s + 1 := fun h ↦ hi₂ (Fin.ext h)
            split_ifs
            · rw [twoWayRescuerWeight_def]; split_ifs <;> omega
            · rfl
        rw [hR, hL]; split_ifs <;> omega
      · let g : ℕ → ℕ := fun n ↦
          if n % 2 = 0 then if n = 2 * s then 0 else 1
          else if n < 2 * s - 1 then if n % 4 = 1 then 2 else 0
          else if n = 2 * s - 1 ∨ n = 2 * s + 1 then 1
          else if 2 * s + 5 ≤ n ∧ n % 4 = 3 then 2 else 0
        rw [sum_stepTwo_right_eq _ g u (fun j ↦ by
            rw [twoWayRescuerWeight_def]; simp [hu_BL, g]),
          sum_stepTwo_left_eq _ g u (fun i ↦ by
            rw [twoWayRescuerWeight_def]; simp [hu_BR, g])]
        dsimp only [g]
        obtain ⟨p, rfl⟩ := hs; obtain ⟨q, rfl⟩ := ht
        exact twoWayDeg_arith hu_lt hu_BL hu_BR

private theorem isShuffleSquare_wordOfRuns_of_castWeight {us : List (Bool × ℕ)} {N : ℕ}
    (hus : IsRunSpec us) (hlen : us.length = N) (w : Fin N → Fin N → ℕ)
    (hnf : IsNestFree (multigraphOfWeight N w))
    (hpar : ∀ ⦃e u v⦄, (multigraphOfWeight N w).IsLink e u v → u.1 % 2 = v.1 % 2)
    (hlet : ∀ k₁ k₂ (h₁ : k₁ < us.length) (h₂ : k₂ < us.length),
      k₁ % 2 = k₂ % 2 → (us[k₁]'h₁).1 = (us[k₂]'h₂).1)
    (hdeg : ∀ k (hk : k < us.length) (hu : k < N),
      (multigraphOfWeight N w).degree ⟨k, hu⟩ = (us[k]'hk).2) :
    IsShuffleSquare (wordOfRuns us) := by
  let iso : Fin us.length ≃o Fin N := Fin.castOrderIso hlen
  let μ : Fin us.length → Fin us.length → ℕ := fun i j ↦ w (iso i) (iso j)
  rw [isShuffleSquare_wordOfRuns_iff_exists_multigraphOfWeight hus]
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro i j hij hp
    have hl : (multigraphOfWeight N w).IsLink (iso i, iso j, 0) (iso i) (iso j) :=
      multigraphOfWeight_isLink.mpr ⟨iso.monotone hij, hp, rfl⟩
    exact hlet i.1 j.1 i.2 j.2 (hpar hl)
  · intro i
    have hd := hdeg i.1 i.2 (iso i).2
    rw [degree_multigraphOfWeight] at hd ⊢
    have h₁ : (∑ j : Fin us.length, if i ≤ j then μ i j else 0) =
        ∑ v, if iso i ≤ v then w (iso i) v else 0 :=
      Fintype.sum_equiv iso _ _ fun j ↦ by simp [μ, iso.le_iff_le]
    have h₂ : (∑ j : Fin us.length, if j ≤ i then μ j i else 0) =
        ∑ v, if v ≤ iso i then w v (iso i) else 0 :=
      Fintype.sum_equiv iso _ _ fun j ↦ by simp [μ, iso.le_iff_le]
    rw [h₁, h₂]; exact hd
  · rw [isNestFree_multigraphOfWeight_iff]
    intro i₁ j₁ i₂ j₂ h₁ h₂ hp₁ hp₂
    simpa [iso.lt_iff_lt] using (isNestFree_multigraphOfWeight_iff N w).mp hnf
      (iso i₁) (iso j₁) (iso i₂) (iso j₂) (iso.monotone h₁) (iso.monotone h₂) hp₁ hp₂

private theorem getElem_abbaPowerRunSpec {s : ℕ} (k : ℕ)
    (hk : k < (abbaRunSpec (abbaPowerOnes s) (fun _ : Fin s ↦ 2)).length) :
    (abbaRunSpec (abbaPowerOnes s) (fun _ : Fin s ↦ 2))[k]'hk =
      (decide (k % 2 = 0), if k = 0 ∨ k = 2 * s then 1 else 2) := by
  simp only [abbaRunSpec_def, List.getElem_ofFn, abbaPowerOnes_def, Fin.ext_iff, Fin.last]
  split_ifs with hm h0n <;> simp_all <;> omega

/-- For odd $s$, prepending $\mathtt{00}$ rescues $(\mathtt{1001})^s$ into a shuffle square. -/
theorem isShuffleSquare_false_false_append_wordPow_abba {s : ℕ} (hs : Odd s) :
    IsShuffleSquare ([false, false] ++ wordPow [true, false, false, true] s) := by
  have hs1 : 1 ≤ s := Odd.pos hs
  let us : List (Bool × ℕ) := (false, 2) :: abbaRunSpec (abbaPowerOnes s) (fun _ : Fin s ↦ 2)
  have hlen : us.length = 2 * s + 2 := by simp [us]
  have hget : ∀ k (hk : k < us.length),
      (us[k]'hk) = (decide (k % 2 = 1), if k = 1 ∨ k = 2 * s + 1 then 1 else 2) := by
    intro k hk
    rcases k with _ | k
    · simp [us]
    · simp only [us, List.getElem_cons_succ]; rw [getElem_abbaPowerRunSpec]
      refine Prod.ext (by simp only [decide_eq_decide]; omega) (by split_ifs <;> omega)
  have hus : IsRunSpec us := by
    rw [isRunSpec_iff]
    refine ⟨fun p hp ↦ ?_, List.isChain_iff_getElem.mpr fun k hk ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      rw [hget k hk]; dsimp; split_ifs <;> omega
    · rw [hget k (by omega), hget (k + 1) hk]; simp only [ne_eq, decide_eq_decide]; omega
  have hw : [false, false] ++ wordPow [true, false, false, true] s = wordOfRuns us := by
    have hpow := wordPow_one_zero_one_eq_abbaWord 2 hs1
    change wordPow [true, false, false, true] s = _ at hpow
    rw [hpow, abbaWord_def]; simp [us, wordOfRuns_cons]
  obtain ⟨hnf, hpar, hdeg⟩ := observation_rescuer_left hs
  rw [hw]
  exact isShuffleSquare_wordOfRuns_of_castWeight hus hlen (rescuerLeftWeight s) hnf hpar
    (fun k₁ k₂ h₁ h₂ hp ↦ by rw [hget k₁ h₁, hget k₂ h₂]; simp [hp])
    (fun k hk hu ↦ by rw [hdeg ⟨k, hu⟩, hget k hk])

private theorem append_wordPow_comm {α : Type*} (u : List α) (n : ℕ) :
    wordPow u n ++ u = u ++ wordPow u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, List.append_assoc, ih]

private theorem wordPow_reverse_of_palindrome {α : Type*} {u : List α} (hu : u.reverse = u)
    (n : ℕ) : (wordPow u n).reverse = wordPow u n := by
  induction n with
  | zero => rw [wordPow_zero]; rfl
  | succ n ih => rw [wordPow_succ, List.reverse_append, ih, hu, append_wordPow_comm]

/-- For odd $s$, appending $\mathtt{00}$ rescues $(\mathtt{1001})^s$ into a shuffle square. -/
theorem isShuffleSquare_wordPow_abba_append_false_false {s : ℕ} (hs : Odd s) :
    IsShuffleSquare (wordPow [true, false, false, true] s ++ [false, false]) := by
  have hss := (isShuffleSquare_false_false_append_wordPow_abba hs).reverse
  rw [List.reverse_append, wordPow_reverse_of_palindrome rfl s] at hss
  exact hss

/-- For odd $s$ and odd $t$, separating $(\mathtt{1001})^s$ and $(\mathtt{1001})^t$ by a single
$\mathtt{00}$-run produces a shuffle square. -/
theorem isShuffleSquare_wordPow_abba_two_way {s t : ℕ} (hs : Odd s) (ht : Odd t) :
    IsShuffleSquare
      (wordPow [true, false, false, true] s ++ [false, false] ++
        wordPow [true, false, false, true] t) := by
  have hs1 : 1 ≤ s := Odd.pos hs
  have ht1 : 1 ≤ t := Odd.pos ht
  let usL := abbaRunSpec (abbaPowerOnes s) (fun _ : Fin s ↦ 2)
  let usR := abbaRunSpec (abbaPowerOnes t) (fun _ : Fin t ↦ 2)
  let us : List (Bool × ℕ) := usL ++ [(false, 2)] ++ usR
  have hlenL : usL.length = 2 * s + 1 := length_abbaRunSpec _ _
  have hlenR : usR.length = 2 * t + 1 := length_abbaRunSpec _ _
  have hlen : us.length = 2 * s + 2 * t + 3 := by simp [us, hlenL, hlenR]; omega
  have hget : ∀ k (hk : k < us.length),
      (us[k]'hk) =
        (decide (k % 2 = 0),
          if k = 0 ∨ k = 2 * s ∨ k = 2 * s + 2 ∨ k = 2 * s + 2 * t + 2 then 1 else 2) := by
    intro k hk
    have hk_bound : k < 2 * s + 2 * t + 3 := hlen ▸ hk
    by_cases hk1 : k < 2 * s + 1
    · have hkL : k < (usL ++ [(false, 2)]).length := by simp [hlenL]; omega
      have hu_eq : (us[k]'hk) = usL[k]'(by rw [hlenL]; omega) := by
        change ((usL ++ [(false, 2)]) ++ usR)[k] = _
        rw [List.getElem_append_left hkL, List.getElem_append_left (by rw [hlenL]; omega)]
      rw [hu_eq, getElem_abbaPowerRunSpec]; congr 1; split_ifs <;> omega
    · by_cases hk2 : k = 2 * s + 1
      · subst hk2
        have hkL : 2 * s + 1 < (usL ++ [(false, 2)]).length := by simp [hlenL]
        have hu_eq : (us[2 * s + 1]'hk) = (false, 2) := by
          change ((usL ++ [(false, 2)]) ++ usR)[2 * s + 1] = _
          rw [List.getElem_append_left hkL, List.getElem_append_right (by rw [hlenL])]
          simp [hlenL]
        rw [hu_eq]
        exact Prod.ext (by dsimp; symm; rw [decide_eq_false_iff_not]; omega)
          (by dsimp; symm; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
      · have hk3 : (usL ++ [(false, 2)]).length ≤ k := by simp [hlenL]; omega
        have hu_eq : (us[k]'hk) = usR[k - (2 * s + 2)]'(by rw [hlenR]; omega) := by
          change ((usL ++ [(false, 2)]) ++ usR)[k] = _
          rw [List.getElem_append_right hk3]; congr 1; simp [hlenL]
        rw [hu_eq, getElem_abbaPowerRunSpec]
        exact Prod.ext (by simp only [decide_eq_decide]; omega) (by split_ifs <;> omega)
  have hus : IsRunSpec us := by
    rw [isRunSpec_iff]
    refine ⟨fun p hp ↦ ?_, List.isChain_iff_getElem.mpr fun k hk ↦ ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      rw [hget k hk]; dsimp; split_ifs <;> omega
    · rw [hget k (by omega), hget (k + 1) hk]; simp only [ne_eq, decide_eq_decide]; omega
  have hw : wordPow [true, false, false, true] s ++ [false, false] ++
      wordPow [true, false, false, true] t = wordOfRuns us := by
    have hpL := wordPow_one_zero_one_eq_abbaWord 2 hs1
    have hpR := wordPow_one_zero_one_eq_abbaWord 2 ht1
    change wordPow [true, false, false, true] s = _ at hpL
    change wordPow [true, false, false, true] t = _ at hpR
    rw [hpL, hpR, abbaWord_def, abbaWord_def]; simp [us, usL, usR, wordOfRuns_append]
  obtain ⟨hnf, hpar, hdeg⟩ := observation_two_way_rescuer hs ht
  rw [hw]
  exact isShuffleSquare_wordOfRuns_of_castWeight hus hlen (twoWayRescuerWeight s t) hnf hpar
    (fun k₁ k₂ h₁ h₂ hp ↦ by rw [hget k₁ h₁, hget k₂ h₂]; simp [hp])
    (fun k hk hu ↦ by rw [hdeg ⟨k, hu⟩, hget k hk])

/-! ### Complete Characterization When `0`-Runs Have Length $2$ and `1`-Runs Have Length $\le 2$ -/

private theorem isShuffleSquare_pair (b : Bool) : IsShuffleSquare [b, b] :=
  (isSquareWord_iff [b, b]).mpr ⟨[b], by simp, rfl⟩ |>.isShuffleSquare

private theorem isShuffleSquare_wordPow_abba_even {s : ℕ} (hs : Even s) :
    IsShuffleSquare (wordPow [true, false, false, true] s) := by
  obtain ⟨k, rfl⟩ := hs
  rcases k with _ | k
  · rw [wordPow_zero]; exact isShuffleSquare_nil
  · exact ((isSquareWord_iff _).mpr ⟨wordPow [true, false, false, true] (k + 1),
      by intro h; have := congrArg List.length h; simp at this, wordPow_add _ _ _⟩).isShuffleSquare

private def abbaMid : ℕ → List (List Bool)
  | 0 => [[false, false], [true]]
  | k + 1 => [false, false] :: [true, true] :: abbaMid k

private def abbaBlock (k : ℕ) : List (List Bool) := [true] :: abbaMid k

private theorem flatten_abbaBlock (k : ℕ) :
    (abbaBlock k).flatten = wordPow [true, false, false, true] (k + 1) := by
  induction k with
  | zero => rw [wordPow_one]; rfl
  | succ k ih => rw [wordPow_succ, ← ih]; rfl

private theorem count_true_abbaMid (k : ℕ) : (abbaMid k).count [true] = 1 := by
  induction k with
  | zero => decide
  | succ k ih => simp [abbaMid, ih]

private theorem count_true_abbaBlock (k : ℕ) : (abbaBlock k).count [true] = 2 := by
  simp [abbaBlock, count_true_abbaMid]

private theorem length_abbaMid (k : ℕ) : (abbaMid k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [abbaMid, ih]; omega

private def IsAllowedRunList (rs : List (List Bool)) : Prop :=
  (∀ u ∈ rs, u = [false, false] ∨ u = [true] ∨ u = [true, true]) ∧
    rs.IsChain (fun u v ↦ u.head? ≠ v.head?) ∧
    Even (rs.count [true])

private theorem exists_abbaMid : ∀ (rest : List (List Bool)),
    (∀ u ∈ rest, u = [false, false] ∨ u = [true] ∨ u = [true, true]) →
    ([true] :: rest).IsChain (fun u v ↦ u.head? ≠ v.head?) →
    1 ≤ rest.count [true] →
    ∃ k tail, rest = abbaMid k ++ tail ∧
      rest.IsChain (fun u v ↦ u.head? ≠ v.head?) ∧
      (tail = [] ∨ ∃ tail', tail = [false, false] :: tail')
  | [], _, _, hcnt => by simp at hcnt
  | u₁ :: rest₁, hmem, hch, hcnt => by
    have hch₁ := List.isChain_cons_cons.mp hch
    have hu₁ : u₁ = [false, false] := by
      rcases hmem u₁ (List.mem_cons_self ..) with rfl | rfl | rfl
      · rfl
      · exact absurd rfl hch₁.1
      · exact absurd rfl hch₁.1
    subst hu₁
    rcases rest₁ with _ | ⟨u₂, rest₂⟩
    · simp at hcnt
    · have hch₂ := List.isChain_cons_cons.mp hch₁.2
      have hu₂ : u₂ = [true] ∨ u₂ = [true, true] := by
        rcases hmem u₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with rfl | rfl | rfl
        · exact absurd rfl hch₂.1
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hu₂ with rfl | rfl
      · refine ⟨0, rest₂, rfl, hch₁.2, ?_⟩
        rcases rest₂ with _ | ⟨v, rest₃⟩
        · exact Or.inl rfl
        · right; refine ⟨rest₃, ?_⟩
          have hv_ne := (List.isChain_cons_cons.mp hch₂.2).1
          rcases hmem v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              with rfl | rfl | rfl
          · rfl
          · exact absurd rfl hv_ne
          · exact absurd rfl hv_ne
      · have hch_rec : ([true] :: rest₂).IsChain (fun u v ↦ u.head? ≠ v.head?) := by
          rcases rest₂ with _ | ⟨v, rest₃⟩
          · exact List.IsChain.singleton _
          · exact List.isChain_cons_cons.mpr
              ⟨(List.isChain_cons_cons.mp hch₂.2).1, (List.isChain_cons_cons.mp hch₂.2).2⟩
        have hcnt₂ : 1 ≤ rest₂.count [true] := by simpa using hcnt
        obtain ⟨k', tail, hrest₂, _, htail⟩ := exists_abbaMid rest₂
          (fun u hu ↦ hmem u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) hch_rec hcnt₂
        exact ⟨k' + 1, tail, by simp [abbaMid, hrest₂], hch₁.2, htail⟩

private theorem isChain_drop_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (k : ℕ), l.IsChain R → (l.drop k).IsChain R
  | l, 0, h => h
  | [], _ + 1, _ => List.IsChain.nil
  | [_], _ + 1, _ => by simp
  | _ :: _ :: _, k + 1, h => isChain_drop_of_isChain k (List.isChain_cons_cons.mp h).2

private theorem isAllowedRunList_suffix {pre suf : List (List Bool)}
    (h : IsAllowedRunList (pre ++ suf)) (heven : Even (pre.count [true])) :
    IsAllowedRunList suf := by
  obtain ⟨hmem, hch, hcnt⟩ := h
  refine ⟨fun u hu ↦ hmem u (List.mem_append_right _ hu), ?_, ?_⟩
  · have hdrop : (pre ++ suf).drop pre.length = suf := List.drop_left
    exact hdrop ▸ isChain_drop_of_isChain pre.length hch
  · rw [List.count_append] at hcnt
    obtain ⟨a, ha⟩ := hcnt; obtain ⟨b, hb⟩ := heven
    exact ⟨a - b, by omega⟩

private theorem ne_wordPow_of_false_cons (rs : List (List Bool)) {n : ℕ} (hn : Odd n) :
    ([false, false] :: rs).flatten ≠ wordPow [true, false, false, true] n := by
  obtain ⟨k, rfl⟩ := hn; rw [wordPow_succ]; simp

private theorem ne_wordPow_of_true_true_cons (rs : List (List Bool)) {n : ℕ} (hn : Odd n) :
    ([true, true] :: rs).flatten ≠ wordPow [true, false, false, true] n := by
  obtain ⟨k, rfl⟩ := hn; rw [wordPow_succ]; simp

private theorem isShuffleSquare_flatten_of_no_single :
    ∀ (rs : List (List Bool)),
      (∀ u ∈ rs, u = [false, false] ∨ u = [true] ∨ u = [true, true]) →
      rs.count [true] = 0 → IsShuffleSquare rs.flatten
  | [], _, _ => isShuffleSquare_nil
  | u :: rs, hmem, hcnt => by
    have hu_ne : u ≠ [true] := fun h ↦ by subst h; simp at hcnt
    have hcnt' : rs.count [true] = 0 := by simpa [hu_ne] using hcnt
    have ih := isShuffleSquare_flatten_of_no_single rs
      (fun v hv ↦ hmem v (List.mem_cons_of_mem _ hv)) hcnt'
    rcases hmem u (List.mem_cons_self ..) with rfl | rfl | rfl
    · exact (isShuffleSquare_pair false).append ih
    · exact absurd rfl hu_ne
    · exact (isShuffleSquare_pair true).append ih

private theorem isShuffleSquare_flatten_allowed :
    ∀ (M : ℕ) (rs : List (List Bool)), rs.length ≤ M →
      IsAllowedRunList rs →
      (∀ n : ℕ, Odd n → rs.flatten ≠ wordPow [true, false, false, true] n) →
      IsShuffleSquare rs.flatten
  | 0, rs, hlen, _, _ => by
    have hr : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; exact isShuffleSquare_nil
  | M + 1, rs, hlen, hall, hne => by
    by_cases hzero : rs.count [true] = 0
    · exact isShuffleSquare_flatten_of_no_single rs hall.1 hzero
    · rcases rs with _ | ⟨u₀, rest₀⟩
      · simp at hzero
      · have hu₀_mem := hall.1 u₀ (List.mem_cons_self ..)
        rcases hu₀_mem with rfl | rfl | rfl
        · -- Starts with [false, false]
          rcases rest₀ with _ | ⟨u₁, rest₁⟩
          · simp at hzero
          · have hch₀ := List.isChain_cons_cons.mp hall.2.1
            have hu₁ : u₁ = [true] ∨ u₁ = [true, true] := by
              rcases hall.1 u₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with rfl | rfl | rfl
              · exact absurd rfl hch₀.1
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases hu₁ with rfl | rfl
            · -- [false, false] :: [true] :: rest₁
              have hcnt₁ : 1 ≤ rest₁.count [true] := by
                have hev := hall.2.2
                simp only [List.count_cons, beq_iff_eq, List.cons.injEq, Bool.false_eq_true,
                  false_and, ↓reduceIte] at hev
                obtain ⟨c, hc⟩ := hev; omega
              obtain ⟨k, tail, hrest₁, _, htail⟩ := exists_abbaMid rest₁
                (fun v hv ↦ hall.1 v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
                hch₀.2 hcnt₁
              have hrs_eq : [false, false] :: [true] :: rest₁ =
                  ([false, false] :: abbaBlock k) ++ tail := by simp [abbaBlock, hrest₁]
              have hpre_ss : IsShuffleSquare ([false, false] :: abbaBlock k).flatten := by
                change IsShuffleSquare ([false, false] ++ (abbaBlock k).flatten)
                rw [flatten_abbaBlock]
                rcases Nat.even_or_odd (k + 1) with hev | hod
                · exact (isShuffleSquare_pair false).append (isShuffleSquare_wordPow_abba_even hev)
                · exact isShuffleSquare_false_false_append_wordPow_abba hod
              have htail_ss : IsShuffleSquare tail.flatten := by
                rcases htail with rfl | ⟨tail', rfl⟩
                · exact isShuffleSquare_nil
                · refine isShuffleSquare_flatten_allowed M _ ?_ ?_
                    (fun n hn ↦ ne_wordPow_of_false_cons tail' hn)
                  · have := congrArg List.length hrs_eq
                    simp [abbaBlock, length_abbaMid] at this hlen ⊢; omega
                  · exact isAllowedRunList_suffix (hrs_eq ▸ hall)
                      (by simp [count_true_abbaBlock])
              rw [hrs_eq, List.flatten_append]
              exact hpre_ss.append htail_ss
            · -- [false, false] :: [true, true] :: rest₁
              have htail_ss : IsShuffleSquare ([true, true] :: rest₁).flatten :=
                isShuffleSquare_flatten_allowed M ([true, true] :: rest₁)
                  (by simp at hlen ⊢; omega)
                  (isAllowedRunList_suffix (pre := [[false, false]]) hall ⟨0, rfl⟩)
                  (fun n hn ↦ ne_wordPow_of_true_true_cons rest₁ hn)
              exact (isShuffleSquare_pair false).append htail_ss
        · -- Starts with [true]
          have hcnt₀ : 1 ≤ rest₀.count [true] := by
            have hev := hall.2.2
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hev
            obtain ⟨c, hc⟩ := hev; omega
          obtain ⟨k, tail, hrest₀, _, htail⟩ := exists_abbaMid rest₀
            (fun v hv ↦ hall.1 v (List.mem_cons_of_mem _ hv)) hall.2.1 hcnt₀
          have hrs_eq : [true] :: rest₀ = abbaBlock k ++ tail := by simp [abbaBlock, hrest₀]
          rcases Nat.even_or_odd (k + 1) with hev | hod
          · have hpre_ss : IsShuffleSquare (abbaBlock k).flatten := by
              rw [flatten_abbaBlock]; exact isShuffleSquare_wordPow_abba_even hev
            have htail_ss : IsShuffleSquare tail.flatten := by
              rcases htail with rfl | ⟨tail', rfl⟩
              · exact isShuffleSquare_nil
              · refine isShuffleSquare_flatten_allowed M _ ?_ ?_
                  (fun n hn ↦ ne_wordPow_of_false_cons tail' hn)
                · have := congrArg List.length hrs_eq
                  simp [abbaBlock, length_abbaMid] at this hlen ⊢; omega
                · exact isAllowedRunList_suffix (hrs_eq ▸ hall)
                    (by rw [count_true_abbaBlock]; exact ⟨1, rfl⟩)
            rw [hrs_eq, List.flatten_append]
            exact hpre_ss.append htail_ss
          · rcases htail with rfl | ⟨tail', rfl⟩
            · exfalso
              rw [List.append_nil] at hrs_eq
              exact hne (k + 1) hod (by rw [hrs_eq, flatten_abbaBlock])
            · rcases tail' with _ | ⟨v₀, rest₂⟩
              · rw [hrs_eq, List.flatten_append]
                change IsShuffleSquare ((abbaBlock k).flatten ++ [false, false])
                rw [flatten_abbaBlock]
                exact isShuffleSquare_wordPow_abba_append_false_false hod
              · have hall_tail := isAllowedRunList_suffix (hrs_eq ▸ hall)
                  (by rw [count_true_abbaBlock]; exact ⟨1, rfl⟩)
                have hch_t := List.isChain_cons_cons.mp hall_tail.2.1
                have hv₀ : v₀ = [true] ∨ v₀ = [true, true] := by
                  rcases hall_tail.1 v₀ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                      with rfl | rfl | rfl
                  · exact absurd rfl hch_t.1
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                rcases hv₀ with rfl | rfl
                · -- Consecutive second path starting at v₀ = [true]
                  have hcnt₂ : 1 ≤ rest₂.count [true] := by
                    have hev₂ := hall_tail.2.2
                    simp only [List.count_cons, beq_iff_eq, List.cons.injEq, Bool.false_eq_true,
                      false_and, ↓reduceIte] at hev₂
                    obtain ⟨c, hc⟩ := hev₂; omega
                  obtain ⟨m, tail₂, hrest₂, _, htail₂⟩ := exists_abbaMid rest₂
                    (fun w hw ↦ hall_tail.1 w
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
                    hch_t.2 hcnt₂
                  have hrs_eq₂ : [true] :: rest₀ =
                      (abbaBlock k ++ [[false, false]] ++ abbaBlock m) ++ tail₂ := by
                    rw [hrs_eq]; simp [abbaBlock, hrest₂, List.append_assoc]
                  have hpre₂_ss :
                      IsShuffleSquare (abbaBlock k ++ [[false, false]] ++ abbaBlock m).flatten := by
                    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                      List.append_nil, flatten_abbaBlock]
                    rcases Nat.even_or_odd (m + 1) with hev_m | hod_m
                    · exact (isShuffleSquare_wordPow_abba_append_false_false hod).append
                        (isShuffleSquare_wordPow_abba_even hev_m)
                    · exact isShuffleSquare_wordPow_abba_two_way hod hod_m
                  have htail₂_ss : IsShuffleSquare tail₂.flatten := by
                    rcases htail₂ with rfl | ⟨tail₃, rfl⟩
                    · exact isShuffleSquare_nil
                    · refine isShuffleSquare_flatten_allowed M _ ?_ ?_
                        (fun n hn ↦ ne_wordPow_of_false_cons tail₃ hn)
                      · have := congrArg List.length hrs_eq₂
                        simp [abbaBlock, length_abbaMid] at this hlen ⊢; omega
                      · exact isAllowedRunList_suffix (hrs_eq₂ ▸ hall)
                          ⟨2, by simp [count_true_abbaBlock]⟩
                  rw [hrs_eq₂, List.flatten_append]
                  exact hpre₂_ss.append htail₂_ss
                · -- Double 1-run [true, true] separates the paths
                  have hrs_eq₂ : [true] :: rest₀ =
                      (abbaBlock k ++ [[false, false]]) ++ ([true, true] :: rest₂) := by
                    rw [hrs_eq]; simp [List.append_assoc]
                  have hpre_ss : IsShuffleSquare (abbaBlock k ++ [[false, false]]).flatten := by
                    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                      List.append_nil, flatten_abbaBlock]
                    exact isShuffleSquare_wordPow_abba_append_false_false hod
                  have htail₂_ss : IsShuffleSquare ([true, true] :: rest₂).flatten :=
                    isShuffleSquare_flatten_allowed M ([true, true] :: rest₂)
                      (by
                        have := congrArg List.length hrs_eq₂
                        simp [abbaBlock, length_abbaMid] at this hlen ⊢; omega)
                      (isAllowedRunList_suffix (hrs_eq₂ ▸ hall)
                        (by simp [count_true_abbaBlock]))
                      (fun n hn ↦ ne_wordPow_of_true_true_cons rest₂ hn)
                  rw [hrs_eq₂, List.flatten_append]
                  exact hpre_ss.append htail₂_ss
        · -- Starts with [true, true]
          rcases rest₀ with _ | ⟨u₁, rest₁⟩
          · simp at hzero
          · have hch₀ := List.isChain_cons_cons.mp hall.2.1
            have hu₁ : u₁ = [false, false] := by
              rcases hall.1 u₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with rfl | rfl | rfl
              · rfl
              · exact absurd rfl hch₀.1
              · exact absurd rfl hch₀.1
            subst hu₁
            have htail_ss : IsShuffleSquare ([false, false] :: rest₁).flatten :=
              isShuffleSquare_flatten_allowed M ([false, false] :: rest₁)
                (by simp at hlen ⊢; omega)
                (isAllowedRunList_suffix (pre := [[true, true]]) hall ⟨0, rfl⟩)
                (fun n hn ↦ ne_wordPow_of_false_cons rest₁ hn)
            exact (isShuffleSquare_pair true).append htail_ss

private theorem length_flatten_mod_two_eq_count_true :
    ∀ (rs : List (List Bool)),
      (∀ u ∈ rs, u = [false, false] ∨ u = [true] ∨ u = [true, true]) →
      rs.flatten.length % 2 = rs.count [true] % 2
  | [], _ => rfl
  | u :: rs, hmem => by
    have ih := length_flatten_mod_two_eq_count_true rs
      (fun v hv ↦ hmem v (List.mem_cons_of_mem _ hv))
    rcases hmem u (List.mem_cons_self ..) with rfl | rfl | rfl <;> simp at ih ⊢ <;> omega

/-- **Shuffle Squares with `0`-Runs of Length $2$ and `1`-Runs of Length at Most $2$**: every even
binary word whose `0`-runs all have length $2$, whose `1`-runs all have length at most $2$, and
which is not of the form $(\mathtt{1001})^n$ for any odd integer $n$ is a shuffle square. -/
theorem isShuffleSquare_of_zero_eq_two_one_le_two {w : List Bool}
    (heven : IsEvenWord w)
    (hzero : ∀ u ∈ runs w, u.head? = some false → u.length = 2)
    (hone : ∀ u ∈ runs w, u.head? = some true → u.length ≤ 2)
    (hne : ∀ n : ℕ, Odd n → w ≠ wordPow [true, false, false, true] n) :
    IsShuffleSquare w := by
  have hmem : ∀ u ∈ runs w, u = [false, false] ∨ u = [true] ∨ u = [true, true] := by
    intro u hu
    obtain ⟨b, r, hr1, rfl⟩ := exists_replicate_of_mem_runs hu
    cases b
    · have hr2 : r = 2 := by
        simpa using hzero (List.replicate r false) hu
          (by obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩; rfl)
      subst hr2; exact Or.inl rfl
    · have hr2 : r ≤ 2 := by
        simpa using hone (List.replicate r true) hu
          (by obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩; rfl)
      have hr_cases : r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hev_cnt : Even ((runs w).count [true]) := by
    have hlen_ev : Even (runs w).flatten.length := by
      rw [flatten_runs]; exact heven.even_length
    have hmod := length_flatten_mod_two_eq_count_true (runs w) hmem
    obtain ⟨m, hm⟩ := hlen_ev
    exact Nat.even_iff.mpr (by omega)
  have hall : IsAllowedRunList (runs w) := ⟨hmem, isChain_runs w, hev_cnt⟩
  rw [← flatten_runs w]
  exact isShuffleSquare_flatten_allowed (runs w).length (runs w) le_rfl hall
    (by rw [flatten_runs]; exact hne)

/-- **Complete Characterization for `0`-Runs of Length $2$ and `1`-Runs of Length at Most $2$**: an
even binary word with all `0`-runs of length $2$ and all `1`-runs of length at most $2$ is a
shuffle square if and only if it is not equal to $(\mathtt{1001})^n$ for any odd integer $n$. -/
theorem isShuffleSquare_iff_ne_wordPow_abba_of_zero_eq_two_one_le_two {w : List Bool}
    (heven : IsEvenWord w)
    (hzero : ∀ u ∈ runs w, u.head? = some false → u.length = 2)
    (hone : ∀ u ∈ runs w, u.head? = some true → u.length ≤ 2) :
    IsShuffleSquare w ↔ ∀ n : ℕ, Odd n → w ≠ wordPow [true, false, false, true] n := by
  refine ⟨fun hss n hn hw ↦ not_isShuffleSquare_wordPow_abba_odd hn (hw ▸ hss),
    isShuffleSquare_of_zero_eq_two_one_le_two heven hzero hone⟩

end Papers.arxiv_2503_22043
