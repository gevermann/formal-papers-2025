module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2507_12199.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Subdivided Stars and Subquadratic Step Routing

This module formalizes quadratic subdivided stars `QSST_n` (`n = m ^ 2 + 1`), the `(2 * k - 3)`-step
path-reversal routing sequence on `SimpleGraph.pathGraph k`, and the explicit `O(n ^ (3 / 2))`-step
routing algorithm for `(QSST_n, K_n)` from Section 3.2 of `arXiv:2507.12199v1`.

## Main declarations

- `Papers.arxiv_2507_12199.QSSTVert` and `quadSubdividedStar`: vertex carrier of cardinality
  `m ^ 2 + 1` and graph structure of the quadratic subdivided star with `m` branches of length `m`.
- `Papers.arxiv_2507_12199.isTree_quadSubdividedStar`: proof that `quadSubdividedStar m` is a
  tree for every `m : ℕ`.
- `Papers.arxiv_2507_12199.pathSequence`: explicit `(2 * k - 3)`-step sequence of matchings on
  `SimpleGraph.pathGraph k` (`k ≥ 2`) ensuring every token visits vertex `0` and the token initially
  at `0` finishes at `k - 1`.
- `Papers.arxiv_2507_12199.qsstSolution` and `qsstTopSolution`: explicit pipelined Token Meeting
  Problem solutions on `quadSubdividedStar m` using `(m - 1) * m ^ 2 + 3 * m - 4 ≤ m ^ 3` steps for
  `m ≥ 2` (and `0` steps for `m ≤ 1`).
- `Papers.arxiv_2507_12199.minSteps_quadSubdividedStar_le` and
  `Papers.arxiv_2507_12199.minSteps_quadSubdividedStar_isBigO`: polynomial `m ^ 3` upper bound
  and asymptotic bound `MT(QSST_n, K_n) ∈ O(n ^ (3 / 2))`.

## Source correspondence

- Quadratic subdivided star definition (`content.tex` lines 567–568): `QSSTVert`,
  `quadSubdividedStar`, `card_qsstVert`, `isTree_quadSubdividedStar`.
- Path sequence observation (`content.tex` lines 580–583 and Figure 7): `pathSequence`,
  `isMatchingSet_of_mem_pathSequence`, `exists_step_eq_zero_pathSequence`,
  `stepBijection_pathSequence_zero_eq_last`.
- Main step upper bound on quadratic subdivided stars (`content.tex` lines 572–602):
  `qsstSolution`, `numSteps_qsstSolution_of_two_le`, `minSteps_quadSubdividedStar_le`,
  `minSteps_quadSubdividedStar_isBigO`.

## Formalization Notes

None. All declarations in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

open Asymptotics Filter SimpleGraph

/-! ### Quadratic Subdivided Star Carrier and Tree Structure -/

/-- Vertex type of the quadratic subdivided star with parameter `m : ℕ`: `Sum.inl ()` is the root
and `Sum.inr (b, d)` is the node at depth `d.1 + 1` along branch `b : Fin m`. -/
abbrev QSSTVert (m : ℕ) : Type := Unit ⊕ (Fin m × Fin m)

/-- Vertex count `|QSSTVert m| = m ^ 2 + 1`. -/
@[grind =]
theorem card_qsstVert (m : ℕ) : Fintype.card (QSSTVert m) = m ^ 2 + 1 := by
  simp [QSSTVert]
  ring

/-- The quadratic subdivided star `QSST_n` (`n = m ^ 2 + 1`), formed by attaching `m`
vertex-disjoint paths of `m` vertices each to a central root node `Sum.inl ()`. -/
def quadSubdividedStar (m : ℕ) : SimpleGraph (QSSTVert m) where
  Adj u v :=
    match u, v with
    | Sum.inl (), Sum.inr (_, d) => d.1 = 0
    | Sum.inr (_, d), Sum.inl () => d.1 = 0
    | Sum.inr (b₁, i), Sum.inr (b₂, j) => b₁ = b₂ ∧ (SimpleGraph.pathGraph m).Adj i j
    | Sum.inl (), Sum.inl () => False
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨⟨⟩⟩ | ⟨b₁, d₁⟩ <;> rcases v with ⟨⟨⟩⟩ | ⟨b₂, d₂⟩
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨⟨⟩⟩ | ⟨b, d⟩
    · exact h
    · exact h.2.ne rfl⟩

theorem quadSubdividedStar_adj_def (m : ℕ) (u v : QSSTVert m) :
    (quadSubdividedStar m).Adj u v ↔
      match u, v with
      | Sum.inl (), Sum.inr (_, d) => d.1 = 0
      | Sum.inr (_, d), Sum.inl () => d.1 = 0
      | Sum.inr (b₁, i), Sum.inr (b₂, j) => b₁ = b₂ ∧ (SimpleGraph.pathGraph m).Adj i j
      | Sum.inl (), Sum.inl () => False :=
  Iff.rfl

theorem quadSubdividedStar_adj_inl_inl (m : ℕ) :
    ¬ (quadSubdividedStar m).Adj (Sum.inl ()) (Sum.inl ()) :=
  id

@[simp, grind =]
theorem quadSubdividedStar_adj_inl_inr (m : ℕ) (b d : Fin m) :
    (quadSubdividedStar m).Adj (Sum.inl ()) (Sum.inr (b, d)) ↔ d.1 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem quadSubdividedStar_adj_inr_inl (m : ℕ) (b d : Fin m) :
    (quadSubdividedStar m).Adj (Sum.inr (b, d)) (Sum.inl ()) ↔ d.1 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem quadSubdividedStar_adj_inr_inr (m : ℕ) (b₁ d₁ b₂ d₂ : Fin m) :
    (quadSubdividedStar m).Adj (Sum.inr (b₁, d₁)) (Sum.inr (b₂, d₂)) ↔
      b₁ = b₂ ∧ (SimpleGraph.pathGraph m).Adj d₁ d₂ :=
  Iff.rfl

instance instDecidableRelQuadSubdividedStarAdj (m : ℕ) :
    DecidableRel (quadSubdividedStar m).Adj := fun u v ↦
  match u, v with
  | Sum.inl (), Sum.inl () => isFalse (quadSubdividedStar_adj_inl_inl m)
  | Sum.inl (), Sum.inr (_, d) => inferInstanceAs (Decidable (d.1 = 0))
  | Sum.inr (_, d), Sum.inl () => inferInstanceAs (Decidable (d.1 = 0))
  | Sum.inr (b₁, d₁), Sum.inr (b₂, d₂) =>
    inferInstanceAs (Decidable (b₁ = b₂ ∧ (SimpleGraph.pathGraph m).Adj d₁ d₂))

private theorem reachable_root_inr (m : ℕ) (b : Fin m) :
    ∀ (k : ℕ) (hk : k < m),
      (quadSubdividedStar m).Reachable (Sum.inl ()) (Sum.inr (b, ⟨k, hk⟩))
  | 0, _ => Adj.reachable (by simp)
  | k + 1, _ =>
    (reachable_root_inr m b k (by omega)).trans
      (Adj.reachable (by simp [SimpleGraph.pathGraph_adj]))

/-- The quadratic subdivided star `quadSubdividedStar m` is connected for all `m : ℕ`. -/
theorem connected_quadSubdividedStar (m : ℕ) : (quadSubdividedStar m).Connected := by
  have hroot : ∀ v : QSSTVert m, (quadSubdividedStar m).Reachable (Sum.inl ()) v := by
    rintro (⟨⟨⟩⟩ | ⟨b, ⟨k, hk⟩⟩)
    · exact Reachable.refl _
    · exact reachable_root_inr m b k hk
  exact { preconnected := fun u v ↦ (hroot u).symm.trans (hroot v), nonempty := ⟨Sum.inl ()⟩ }

private def qsstDepth {m : ℕ} : QSSTVert m → ℕ
  | Sum.inl () => 0
  | Sum.inr (_, d) => d.1 + 1

private def qsstParent {m : ℕ} (b d : Fin m) : QSSTVert m :=
  if hd : d.1 = 0 then Sum.inl () else Sum.inr (b, ⟨d.1 - 1, by omega⟩)

private theorem qsstDepth_parent {m : ℕ} (b d : Fin m) :
    qsstDepth (qsstParent b d) = d.1 := by
  unfold qsstParent
  split_ifs with hd <;> simp [qsstDepth] <;> omega

private theorem adj_qsstParent {m : ℕ} (b d : Fin m) :
    (quadSubdividedStar m).Adj (qsstParent b d) (Sum.inr (b, d)) := by
  unfold qsstParent
  split_ifs with hd
  · simp [hd]
  · simp [SimpleGraph.pathGraph_adj]
    omega

private noncomputable def qsstEdgeEquiv (m : ℕ) :
    (Fin m × Fin m) ≃ (quadSubdividedStar m).edgeSet :=
  Equiv.ofBijective
    (fun bd ↦ ⟨s(qsstParent bd.1 bd.2, Sum.inr bd),
      (quadSubdividedStar m).mem_edgeSet.mpr (adj_qsstParent bd.1 bd.2)⟩)
    ⟨by
      rintro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ heq
      have hsym : s(qsstParent b₁ d₁, (Sum.inr (b₁, d₁) : QSSTVert m)) =
          s(qsstParent b₂ d₂, Sum.inr (b₂, d₂)) := Subtype.ext_iff.mp heq
      rcases Sym2.eq_iff.mp hsym with ⟨_, hinr⟩ | ⟨hp₁, hp₂⟩
      · exact Sum.inr.inj hinr
      · exfalso
        have h1 := congrArg qsstDepth hp₁
        have h2 := congrArg qsstDepth hp₂
        rw [qsstDepth_parent] at h1 h2
        simp only [qsstDepth] at h1 h2
        omega,
    by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (quadSubdividedStar m).Adj u v := (quadSubdividedStar m).mem_edgeSet.mp he
        rcases u with ⟨⟨⟩⟩ | ⟨b₁, d₁⟩ <;> rcases v with ⟨⟨⟩⟩ | ⟨b₂, d₂⟩
        · exact False.elim hadj
        · refine ⟨(b₂, d₂), Subtype.ext ?_⟩
          have hd0 : d₂.1 = 0 := hadj
          simp [qsstParent, hd0]
        · refine ⟨(b₁, d₁), Subtype.ext ?_⟩
          have hd0 : d₁.1 = 0 := hadj
          dsimp only
          rw [Sym2.eq_swap]
          simp [qsstParent, hd0]
        · obtain ⟨rfl, hpath⟩ := hadj
          rcases SimpleGraph.pathGraph_adj.mp hpath with h12 | h21
          · refine ⟨(b₁, d₂), Subtype.ext ?_⟩
            have hd2 : d₂.1 ≠ 0 := by omega
            have hsub : (⟨d₂.1 - 1, by omega⟩ : Fin m) = d₁ := Fin.ext (by dsimp; omega)
            simp [qsstParent, hd2, hsub]
          · refine ⟨(b₁, d₁), Subtype.ext ?_⟩
            have hd1 : d₁.1 ≠ 0 := by omega
            have hsub : (⟨d₁.1 - 1, by omega⟩ : Fin m) = d₂ := Fin.ext (by dsimp; omega)
            dsimp only
            rw [Sym2.eq_swap]
            simp [qsstParent, hd1, hsub]⟩

/-- The quadratic subdivided star `quadSubdividedStar m` is a tree for every `m : ℕ`. -/
theorem isTree_quadSubdividedStar (m : ℕ) : (quadSubdividedStar m).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_quadSubdividedStar m, ?_⟩
  rw [← Nat.card_congr (qsstEdgeEquiv m), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_qsstVert]
  simp
  ring

@[simp, grind =]
theorem card_edgeFinset_quadSubdividedStar (m : ℕ) :
    (quadSubdividedStar m).edgeFinset.card = m ^ 2 := by
  have h := (isTree_quadSubdividedStar m).card_edgeFinset
  rw [card_qsstVert] at h
  omega

/-! ### `(2 * k - 3)`-Step Path Reversal Sequence on `SimpleGraph.pathGraph k` -/

/-- Active adjacent-pair predicate `{i, i + 1}` at 0-indexed step `s` of the `(2 * k - 3)`-step
pipelined reversal on `SimpleGraph.pathGraph k`. -/
def pathStepActive (k s i : ℕ) : Prop :=
  i + 1 < k ∧ i ≤ s ∧ (s - i) % 2 = 0 ∧ s + i ≤ 2 * k - 4

theorem pathStepActive_iff (k s i : ℕ) :
    pathStepActive k s i ↔ i + 1 < k ∧ i ≤ s ∧ (s - i) % 2 = 0 ∧ s + i ≤ 2 * k - 4 :=
  Iff.rfl

/-- Decidability of `pathStepActive k s i`. -/
instance instDecidablePathStepActive (k s i : ℕ) : Decidable (pathStepActive k s i) :=
  decidable_of_iff' _ (pathStepActive_iff k s i)

/-- Matching at 0-indexed step `s` of the `(2 * k - 3)`-step pipelined reversal on
`SimpleGraph.pathGraph k`. -/
def pathStepMatching (k s : ℕ) : Finset (Sym2 (Fin k)) :=
  ((Finset.univ : Finset (Fin (k - 1))).filter fun i ↦ pathStepActive k s i.1).image
    fun i ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)

theorem pathStepMatching_def (k s : ℕ) :
    pathStepMatching k s =
      ((Finset.univ : Finset (Fin (k - 1))).filter fun i ↦ pathStepActive k s i.1).image
        fun i ↦ s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by rfl

private theorem mem_pathStepMatching_iff {k s : ℕ} {u v : Fin k} :
    s(u, v) ∈ pathStepMatching k s ↔
      (u.1 + 1 = v.1 ∧ pathStepActive k s u.1) ∨ (v.1 + 1 = u.1 ∧ pathStepActive k s v.1) := by
  rw [pathStepMatching_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hact : pathStepActive k s i.1 := (Finset.mem_filter.mp hi).2
    rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hu' : i.1 = u.1 := congrArg Fin.val hu
      have hv' : i.1 + 1 = v.1 := congrArg Fin.val hv
      exact Or.inl ⟨by omega, hu' ▸ hact⟩
    · have hu' : i.1 = v.1 := congrArg Fin.val hu
      have hv' : i.1 + 1 = u.1 := congrArg Fin.val hv
      exact Or.inr ⟨by omega, hu' ▸ hact⟩
  · rintro (⟨huv, hact⟩ | ⟨hvu, hact⟩)
    · refine ⟨⟨u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩, ?_⟩
      have hv : (⟨u.1 + 1, by omega⟩ : Fin k) = v := Fin.ext huv
      simp [hv]
    · refine ⟨⟨v.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩, ?_⟩
      have hu : (⟨v.1 + 1, by omega⟩ : Fin k) = u := Fin.ext hvu
      rw [Sym2.eq_swap]
      simp [hu]

/-- Every `pathStepMatching k s` is a valid matching in `SimpleGraph.pathGraph k`. -/
theorem isMatchingSet_pathStepMatching (k s : ℕ) :
    IsMatchingSet (SimpleGraph.pathGraph k) (pathStepMatching k s) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  · rcases Finset.mem_image.mp he₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, hi₂, rfl⟩
    have hact₁ : pathStepActive k s i₁.1 := (Finset.mem_filter.mp hi₁).2
    have hact₂ : pathStepActive k s i₂.1 := (Finset.mem_filter.mp hi₂).2
    have hne_i : i₁.1 ≠ i₂.1 := fun h ↦
      hne (congrArg (fun i : Fin (k - 1) ↦
        (s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩) : Sym2 (Fin k))) (Fin.ext h))
    simp only [Sym2.mem_iff] at hv₁ hv₂
    have hv₁' : v.1 = i₁.1 ∨ v.1 = i₁.1 + 1 := by
      rcases hv₁ with rfl | rfl <;> simp
    have hv₂' : v.1 = i₂.1 ∨ v.1 = i₂.1 + 1 := by
      rcases hv₂ with rfl | rfl <;> simp
    rw [pathStepActive_iff] at hact₁ hact₂
    omega

/-- Explicit `(2 * k - 3)`-step path sequence on `SimpleGraph.pathGraph k`. -/
def pathSequence (k : ℕ) : List (Finset (Sym2 (Fin k))) :=
  List.ofFn fun s : Fin (2 * k - 3) ↦ pathStepMatching k s.1

theorem pathSequence_def (k : ℕ) :
    pathSequence k = List.ofFn fun s : Fin (2 * k - 3) ↦ pathStepMatching k s.1 := by rfl

@[simp, grind =]
theorem length_pathSequence (k : ℕ) : (pathSequence k).length = 2 * k - 3 := by
  simp [pathSequence_def]

@[simp, grind =]
theorem getElem_pathSequence (k : ℕ) (s : ℕ) (hs : s < (pathSequence k).length) :
    (pathSequence k)[s] = pathStepMatching k s := by
  simp [pathSequence_def]

/-- Every matching in `pathSequence k` is a matching in `SimpleGraph.pathGraph k`. -/
theorem isMatchingSet_of_mem_pathSequence {k : ℕ} {M : Finset (Sym2 (Fin k))}
    (hM : M ∈ pathSequence k) : IsMatchingSet (SimpleGraph.pathGraph k) M := by
  rw [pathSequence_def, List.mem_ofFn] at hM
  rcases hM with ⟨s, rfl⟩
  exact isMatchingSet_pathStepMatching k s.1

/-- Closed-form position at step `t` (`0 ≤ t ≤ 2 * k - 3`) of the token initially placed at vertex
`j` on `SimpleGraph.pathGraph k`. -/
def pathPosNat (k j t : ℕ) : ℕ :=
  if j = 0 then
    min t (k - 1)
  else if t ≤ j - 1 then
    j
  else if t ≤ 2 * j - 1 then
    2 * j - 1 - t
  else
    min (t - 2 * j) (k - 1 - j)

theorem pathPosNat_def (k j t : ℕ) :
    pathPosNat k j t =
      if j = 0 then min t (k - 1)
      else if t ≤ j - 1 then j
      else if t ≤ 2 * j - 1 then 2 * j - 1 - t
      else min (t - 2 * j) (k - 1 - j) := by rfl

theorem pathPosNat_lt {k j : ℕ} (hj : j < k) (t : ℕ) : pathPosNat k j t < k := by
  rw [pathPosNat_def]
  split_ifs <;> omega

@[simp]
private theorem pathPosNat_zero {k j : ℕ} : pathPosNat k j 0 = j := by
  rw [pathPosNat_def]
  split_ifs <;> omega

private theorem pathPosNat_visit_zero {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    pathPosNat k j (if j = 0 then 0 else 2 * j - 1) = 0 ∧
      (if j = 0 then 0 else 2 * j - 1) ≤ 2 * k - 3 := by
  rw [pathPosNat_def]
  split_ifs <;> omega

private theorem pathPosNat_end {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    pathPosNat k j (2 * k - 3) = k - 1 - j := by
  rw [pathPosNat_def]
  split_ifs <;> omega

private theorem matchingPerm_pathStepMatching_right {k s : ℕ} {p : Fin k} (hp1 : p.1 + 1 < k)
    (hact : pathStepActive k s p.1) :
    matchingPerm (pathStepMatching k s) p = ⟨p.1 + 1, hp1⟩ :=
  matchingPerm_apply_of_mem (isMatchingSet_pathStepMatching k s)
    (mem_pathStepMatching_iff.mpr (Or.inl ⟨rfl, hact⟩))

private theorem matchingPerm_pathStepMatching_left {k s : ℕ} {p : Fin k} (hp0 : 1 ≤ p.1)
    (hact : pathStepActive k s (p.1 - 1)) :
    matchingPerm (pathStepMatching k s) p = ⟨p.1 - 1, by omega⟩ :=
  matchingPerm_apply_of_mem_right (isMatchingSet_pathStepMatching k s)
    (mem_pathStepMatching_iff.mpr (Or.inl ⟨by dsimp; omega, hact⟩))

private theorem matchingPerm_pathStepMatching_fix {k s : ℕ} {p : Fin k}
    (hnr : ¬ pathStepActive k s p.1) (hnl : p.1 = 0 ∨ ¬ pathStepActive k s (p.1 - 1)) :
    matchingPerm (pathStepMatching k s) p = p := by
  refine matchingPerm_apply_of_not_mem (isMatchingSet_pathStepMatching k s) fun w hmem ↦ ?_
  rcases mem_pathStepMatching_iff.mp hmem with ⟨_, hact⟩ | ⟨hwp, hact⟩
  · exact hnr hact
  · rcases hnl with hp0 | hnl'
    · omega
    · have heq : w.1 = p.1 - 1 := by omega
      exact hnl' (heq ▸ hact)

private theorem matchingPerm_pathStepMatching_posNat {k j s : ℕ} (hk : 2 ≤ k) (hj : j < k)
    (_hs : s < 2 * k - 3) :
    matchingPerm (pathStepMatching k s) ⟨pathPosNat k j s, pathPosNat_lt hj s⟩ =
      ⟨pathPosNat k j (s + 1), pathPosNat_lt hj (s + 1)⟩ := by
  set p : Fin k := ⟨pathPosNat k j s, pathPosNat_lt hj s⟩
  have hp_def : p.1 = pathPosNat k j s := rfl
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hsk : s < k - 1
    · have hp : p.1 = s := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
      have hact : pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
      rw [matchingPerm_pathStepMatching_right (by omega) hact]
      ext; simp only [pathPosNat_def]; split_ifs <;> omega
    · have hp : p.1 = k - 1 := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
      have hnr : ¬ pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
      have hnl : p.1 = 0 ∨ ¬ pathStepActive k s (p.1 - 1) :=
        Or.inr (by rw [pathStepActive_iff]; omega)
      rw [matchingPerm_pathStepMatching_fix hnr hnl]
      ext; rw [hp]; simp only [pathPosNat_def]; split_ifs <;> omega
  · by_cases hs1 : s < j - 1
    · have hp : p.1 = j := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
      have hnr : ¬ pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
      have hnl : p.1 = 0 ∨ ¬ pathStepActive k s (p.1 - 1) :=
        Or.inr (by rw [pathStepActive_iff]; omega)
      rw [matchingPerm_pathStepMatching_fix hnr hnl]
      ext; rw [hp]; simp only [pathPosNat_def]; split_ifs <;> omega
    · by_cases hs2 : s ≤ 2 * j - 2
      · have hp : p.1 = 2 * j - 1 - s := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
        have hact : pathStepActive k s (p.1 - 1) := by rw [pathStepActive_iff]; omega
        rw [matchingPerm_pathStepMatching_left (by omega) hact]
        ext; simp only [hp, pathPosNat_def]; split_ifs <;> omega
      · by_cases hs3 : s = 2 * j - 1
        · have hp : p.1 = 0 := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
          have hnr : ¬ pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
          rw [matchingPerm_pathStepMatching_fix hnr (Or.inl hp)]
          ext; rw [hp]; simp only [pathPosNat_def]; split_ifs <;> omega
        · by_cases hs4 : s ≤ k + j - 2
          · have hp : p.1 = s - 2 * j := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
            have hact : pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
            rw [matchingPerm_pathStepMatching_right (by omega) hact]
            ext; simp only [hp, pathPosNat_def]; split_ifs <;> omega
          · have hp : p.1 = k - 1 - j := by rw [hp_def, pathPosNat_def]; split_ifs <;> omega
            have hnr : ¬ pathStepActive k s p.1 := by rw [pathStepActive_iff]; omega
            have hnl : p.1 = 0 ∨ ¬ pathStepActive k s (p.1 - 1) := by
              by_cases hp0 : p.1 = 0
              · exact Or.inl hp0
              · exact Or.inr (by rw [pathStepActive_iff]; omega)
            rw [matchingPerm_pathStepMatching_fix hnr hnl]
            ext; rw [hp]; simp only [pathPosNat_def]; split_ifs <;> omega

/-- Exact trajectory of every token along `pathSequence k` for `2 ≤ k`. -/
theorem stepBijection_pathSequence_symm {Q : Type*} {k : ℕ} (hk : 2 ≤ k) (f₁ : Q ≃ Fin k)
    (j : Fin k) {t : ℕ} (ht : t ≤ 2 * k - 3) :
    stepBijection f₁ (pathSequence k) t (f₁.symm j) =
      ⟨pathPosNat k j.1 t, pathPosNat_lt j.isLt t⟩ := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (pathSequence k).length := by simp; omega
    rw [stepBijection_succ_of_lt f₁ (pathSequence k) ht', Equiv.trans_apply,
      ih (by omega), getElem_pathSequence,
      matchingPerm_pathStepMatching_posNat hk j.isLt (by omega)]

/-- Upper-leaf visit property of `pathSequence k`: for `2 ≤ k` and any initial placement
`f₁ : Q ≃ Fin k`, every token `q : Q` visits the upper leaf `0 : Fin k` at some step
`t ≤ 2 * k - 3`. -/
theorem exists_step_eq_zero_pathSequence {Q : Type*} {k : ℕ} (hk : 2 ≤ k) (f₁ : Q ≃ Fin k)
    (q : Q) :
    ∃ t ≤ (pathSequence k).length,
      stepBijection f₁ (pathSequence k) t q = ⟨0, by omega⟩ := by
  let j := f₁ q
  obtain ⟨hpos, htle⟩ := pathPosNat_visit_zero hk j.isLt
  refine ⟨if j.1 = 0 then 0 else 2 * j.1 - 1, by simp [htle], ?_⟩
  have hq : q = f₁.symm j := (f₁.symm_apply_apply q).symm
  rw [hq, stepBijection_pathSequence_symm hk f₁ j htle]
  exact Fin.ext hpos

/-- Complete path reversal at the end of `pathSequence k`: the token initially at `j : Fin k`
finishes at `k - 1 - j.1`. -/
theorem stepBijection_pathSequence_end_symm {Q : Type*} {k : ℕ} (hk : 2 ≤ k) (f₁ : Q ≃ Fin k)
    (j : Fin k) :
    stepBijection f₁ (pathSequence k) (pathSequence k).length (f₁.symm j) =
      ⟨k - 1 - j.1, by omega⟩ := by
  rw [length_pathSequence, stepBijection_pathSequence_symm hk f₁ j le_rfl]
  exact Fin.ext (pathPosNat_end hk j.isLt)

/-- Bottom-leaf parking property of `pathSequence k`: the token initially at `0 : Fin k` finishes
at the bottom leaf `k - 1 : Fin k` after all `2 * k - 3` steps. -/
theorem stepBijection_pathSequence_zero_eq_last {Q : Type*} {k : ℕ} (hk : 2 ≤ k)
    (f₁ : Q ≃ Fin k) :
    stepBijection f₁ (pathSequence k) (pathSequence k).length (f₁.symm ⟨0, by omega⟩) =
      ⟨k - 1, by omega⟩ := by
  simpa using stepBijection_pathSequence_end_symm hk f₁ ⟨0, by omega⟩

/-- Combined Path Sequence Theorem (`content.tex` lines 580–583): for every `k ≥ 2`,
`pathSequence k` is a `(2 * k - 3)`-step sequence of matchings in `SimpleGraph.pathGraph k` under
which every token visits `0` and the token initially at `0` ends at `k - 1`. -/
theorem pathSequence_spec {Q : Type*} {k : ℕ} (hk : 2 ≤ k) (f₁ : Q ≃ Fin k) :
    (pathSequence k).length = 2 * k - 3 ∧
      (∀ M ∈ pathSequence k, IsMatchingSet (SimpleGraph.pathGraph k) M) ∧
      (∀ q : Q, ∃ t ≤ (pathSequence k).length,
        stepBijection f₁ (pathSequence k) t q = ⟨0, by omega⟩) ∧
      stepBijection f₁ (pathSequence k) (pathSequence k).length (f₁.symm ⟨0, by omega⟩) =
        ⟨k - 1, by omega⟩ :=
  ⟨length_pathSequence k, fun _ ↦ isMatchingSet_of_mem_pathSequence,
    exists_step_eq_zero_pathSequence hk f₁, stepBijection_pathSequence_zero_eq_last hk f₁⟩

/-! ### Parallel Branch Path Sequences and Pipelined Routing on `quadSubdividedStar m` -/

private def branchEmb (m : ℕ) (b : Fin m) {k : ℕ} (hk : k ≤ m) : Fin k ↪ QSSTVert m where
  toFun d := Sum.inr (b, ⟨d.1, by omega⟩)
  inj' d₁ d₂ h := Fin.ext (congrArg (fun x ↦ x.2.1) (Sum.inr.inj h))

@[simp]
private theorem branchEmb_apply (m : ℕ) (b : Fin m) {k : ℕ} (hk : k ≤ m) (d : Fin k) :
    branchEmb m b hk d = Sum.inr (b, ⟨d.1, by omega⟩) :=
  rfl

private theorem branchEmb_adj {m : ℕ} {b : Fin m} {k : ℕ} (hk : k ≤ m) {i j : Fin k}
    (hadj : (SimpleGraph.pathGraph k).Adj i j) :
    (quadSubdividedStar m).Adj (branchEmb m b hk i) (branchEmb m b hk j) := by
  have hval := SimpleGraph.pathGraph_adj.mp hadj
  rw [branchEmb_apply, branchEmb_apply, quadSubdividedStar_adj_inr_inr]
  exact ⟨rfl, SimpleGraph.pathGraph_adj.mpr hval⟩

private def branchStepMatching (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m) (s : ℕ)
    (b : Fin m) : Finset (Sym2 (QSSTVert m)) :=
  if 2 ≤ len b ∧ s < 2 * len b - 3 then
    (pathStepMatching (len b) s).map (branchEmb m b (hlen b)).sym2Map
  else
    ∅

private def parallelStepMatching (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m) (s : ℕ) :
    Finset (Sym2 (QSSTVert m)) :=
  Finset.univ.biUnion (branchStepMatching m len hlen s)

private theorem branch_eq_of_mem_branchStepMatching {m : ℕ} {len : Fin m → ℕ}
    {hlen : ∀ b, len b ≤ m} {s : ℕ} {b : Fin m} {e : Sym2 (QSSTVert m)}
    (he : e ∈ branchStepMatching m len hlen s b) {v : QSSTVert m} (hv : v ∈ e) :
    ∃ d : Fin m, d.1 < len b ∧ v = Sum.inr (b, d) := by
  unfold branchStepMatching at he
  split_ifs at he with hc
  · rcases Finset.mem_map.mp he with ⟨e₀, _, rfl⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      have hlen_b := hlen b
      have hsym : (branchEmb m b hlen_b).sym2Map s(i, j) =
          s(branchEmb m b hlen_b i, branchEmb m b hlen_b j) := by
        simp [Function.Embedding.sym2Map]
      rw [hsym] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨⟨i.1, by have := i.isLt; omega⟩, i.isLt, rfl⟩
      · exact ⟨⟨j.1, by have := j.isLt; omega⟩, j.isLt, rfl⟩
  · simp at he

private theorem isMatchingSet_parallelStepMatching (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (s : ℕ) :
    IsMatchingSet (quadSubdividedStar m) (parallelStepMatching m len hlen s) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp he with ⟨b, _, heb⟩
    unfold branchStepMatching at heb
    split_ifs at heb with hc
    · rcases Finset.mem_map.mp heb with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ i j =>
        have hadj := (isMatchingSet_pathStepMatching (len b) s).adj_of_mem he₀
        exact (quadSubdividedStar m).mem_edgeSet.mpr (branchEmb_adj (hlen b) hadj)
    · simp at heb
  · rcases Finset.mem_biUnion.mp he₁ with ⟨b₁, _, heb₁⟩
    rcases Finset.mem_biUnion.mp he₂ with ⟨b₂, _, heb₂⟩
    obtain ⟨d₁, _, hv_eq₁⟩ := branch_eq_of_mem_branchStepMatching heb₁ hv₁
    obtain ⟨d₂, _, hv_eq₂⟩ := branch_eq_of_mem_branchStepMatching heb₂ hv₂
    have hb : b₁ = b₂ := (Prod.ext_iff.mp (Sum.inr.inj (hv_eq₁.symm.trans hv_eq₂))).1
    subst hb
    unfold branchStepMatching at heb₁ heb₂
    split_ifs at heb₁ heb₂ with hc
    · rcases Finset.mem_map.mp heb₁ with ⟨e₁₀, he₁₀, rfl⟩
      rcases Finset.mem_map.mp heb₂ with ⟨e₂₀, he₂₀, rfl⟩
      have hne₀ : e₁₀ ≠ e₂₀ := fun h ↦ hne (congrArg _ h)
      have hd : d₁ = d₂ := (Prod.ext_iff.mp (Sum.inr.inj (hv_eq₁.symm.trans hv_eq₂))).2
      subst hd
      have hd_lt : d₁.1 < len b₁ := ‹_›
      let x : Fin (len b₁) := ⟨d₁.1, hd_lt⟩
      have hx : branchEmb m b₁ (hlen b₁) x = v := hv_eq₁.symm
      rw [← hx] at hv₁ hv₂
      have hx₁ : x ∈ e₁₀ := by
        rcases Sym2.mem_map.mp (by simpa [Function.Embedding.sym2Map] using hv₁) with ⟨a, ha, heq⟩
        rwa [Fin.ext heq] at ha
      have hx₂ : x ∈ e₂₀ := by
        rcases Sym2.mem_map.mp (by simpa [Function.Embedding.sym2Map] using hv₂) with ⟨a, ha, heq⟩
        rwa [Fin.ext heq] at ha
      exact (isMatchingSet_pathStepMatching (len b₁) s).disjoint_of_ne he₁₀ he₂₀ hne₀ hx₁ hx₂
    · simp at heb₁

private theorem matchingPerm_parallelStepMatching_inl (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (s : ℕ) :
    matchingPerm (parallelStepMatching m len hlen s) (Sum.inl ()) = Sum.inl () := by
  refine matchingPerm_apply_of_not_mem (isMatchingSet_parallelStepMatching m len hlen s)
    fun w hmem ↦ ?_
  rcases Finset.mem_biUnion.mp hmem with ⟨b, _, heb⟩
  obtain ⟨_, _, hcontra⟩ :=
    branch_eq_of_mem_branchStepMatching heb (Sym2.mem_mk_left (Sum.inl ()) w)
  nomatch hcontra

private theorem matchingPerm_parallelStepMatching_frozen (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (s : ℕ) {b : Fin m} {d : Fin m} (hd : len b ≤ d.1) :
    matchingPerm (parallelStepMatching m len hlen s) (Sum.inr (b, d)) = Sum.inr (b, d) := by
  refine matchingPerm_apply_of_not_mem (isMatchingSet_parallelStepMatching m len hlen s)
    fun w hmem ↦ ?_
  rcases Finset.mem_biUnion.mp hmem with ⟨b', _, heb⟩
  obtain ⟨d', hd', hveq⟩ :=
    branch_eq_of_mem_branchStepMatching heb (Sym2.mem_mk_left (Sum.inr (b, d)) w)
  have hb' : b = b' := (Prod.ext_iff.mp (Sum.inr.inj hveq)).1
  have hd_eq : d = d' := (Prod.ext_iff.mp (Sum.inr.inj hveq)).2
  subst hb' hd_eq
  omega

private theorem matchingPerm_parallelStepMatching_branch_inactive (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (s : ℕ) {b : Fin m} {d : Fin m}
    (hinact : ¬ (2 ≤ len b ∧ s < 2 * len b - 3)) :
    matchingPerm (parallelStepMatching m len hlen s) (Sum.inr (b, d)) = Sum.inr (b, d) := by
  refine matchingPerm_apply_of_not_mem (isMatchingSet_parallelStepMatching m len hlen s)
    fun w hmem ↦ ?_
  rcases Finset.mem_biUnion.mp hmem with ⟨b', _, heb⟩
  obtain ⟨d', _, hveq⟩ :=
    branch_eq_of_mem_branchStepMatching heb (Sym2.mem_mk_left (Sum.inr (b, d)) w)
  obtain ⟨rfl, _⟩ := Prod.ext_iff.mp (Sum.inr.inj hveq)
  simp [branchStepMatching, hinact] at heb

private theorem matchingPerm_parallelStepMatching_branch_active (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (s : ℕ) {b : Fin m} (hb2 : 2 ≤ len b) (hs : s < 2 * len b - 3)
    (x : Fin (len b)) :
    matchingPerm (parallelStepMatching m len hlen s) (branchEmb m b (hlen b) x) =
      branchEmb m b (hlen b) (matchingPerm (pathStepMatching (len b) s) x) := by
  have hM := isMatchingSet_parallelStepMatching m len hlen s
  have hMb := isMatchingSet_pathStepMatching (len b) s
  by_cases hex : ∃ y : Fin (len b), s(x, y) ∈ pathStepMatching (len b) s
  · rcases hex with ⟨y, hxy⟩
    rw [matchingPerm_apply_of_mem hMb hxy]
    refine matchingPerm_apply_of_mem hM (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ?_⟩)
    simp only [branchStepMatching, hb2, hs, and_self, ↓reduceIte]
    exact Finset.mem_map.mpr ⟨s(x, y), hxy, by simp [Function.Embedding.sym2Map]⟩
  · push Not at hex
    rw [matchingPerm_apply_of_not_mem hMb hex]
    refine matchingPerm_apply_of_not_mem hM fun w hmem ↦ ?_
    rcases Finset.mem_biUnion.mp hmem with ⟨b', _, heb⟩
    obtain ⟨d', _, hveq⟩ :=
      branch_eq_of_mem_branchStepMatching heb (Sym2.mem_mk_left (branchEmb m b (hlen b) x) w)
    have hb' : b = b' := (Prod.ext_iff.mp (Sum.inr.inj hveq)).1
    subst hb'
    simp only [branchStepMatching, hb2, hs, and_self, ↓reduceIte, Finset.mem_map] at heb
    rcases heb with ⟨e₀, he₀, heq⟩
    obtain ⟨d₂, _, hw_eq⟩ :=
      branch_eq_of_mem_branchStepMatching
        (by simp only [branchStepMatching, hb2, hs, and_self, ↓reduceIte, Finset.mem_map];
            exact ⟨e₀, he₀, heq⟩ :
          s(branchEmb m b (hlen b) x, w) ∈ branchStepMatching m len hlen s b)
        (Sym2.mem_mk_right _ w)
    have hw_emb : w = branchEmb m b (hlen b) ⟨d₂.1, ‹_›⟩ := hw_eq
    rw [hw_emb] at heq
    have he₀_eq : e₀ = s(x, ⟨d₂.1, ‹_›⟩) :=
      (branchEmb m b (hlen b)).sym2Map.injective (by simpa [Function.Embedding.sym2Map] using heq)
    exact hex ⟨d₂.1, ‹_›⟩ (he₀_eq ▸ he₀)

private def parallelPathSeq (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m) (L : ℕ) :
    List (Finset (Sym2 (QSSTVert m))) :=
  List.ofFn fun s : Fin L ↦ parallelStepMatching m len hlen s.1

@[simp]
private theorem length_parallelPathSeq (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m)
    (L : ℕ) : (parallelPathSeq m len hlen L).length = L := by
  simp [parallelPathSeq]

private theorem isMatchingSet_of_mem_parallelPathSeq {m : ℕ} {len : Fin m → ℕ}
    {hlen : ∀ b, len b ≤ m} {L : ℕ} {M : Finset (Sym2 (QSSTVert m))}
    (hM : M ∈ parallelPathSeq m len hlen L) :
    IsMatchingSet (quadSubdividedStar m) M := by
  rw [parallelPathSeq, List.mem_ofFn] at hM
  rcases hM with ⟨s, rfl⟩
  exact isMatchingSet_parallelStepMatching m len hlen s.1

private theorem stepBijection_parallelPathSeq_inl {Q : Type*} (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (L : ℕ) (f : Q ≃ QSSTVert m) {t : ℕ} (ht : t ≤ L) :
    stepBijection f (parallelPathSeq m len hlen L) t (f.symm (Sum.inl ())) = Sum.inl () := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (parallelPathSeq m len hlen L).length := by simp; omega
    rw [stepBijection_succ_of_lt f _ ht', Equiv.trans_apply, ih (by omega)]
    simp [parallelPathSeq, matchingPerm_parallelStepMatching_inl]

private theorem stepBijection_parallelPathSeq_frozen {Q : Type*} (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (L : ℕ) (f : Q ≃ QSSTVert m) {b d : Fin m} (hd : len b ≤ d.1)
    {t : ℕ} (ht : t ≤ L) :
    stepBijection f (parallelPathSeq m len hlen L) t (f.symm (Sum.inr (b, d))) =
      Sum.inr (b, d) := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (parallelPathSeq m len hlen L).length := by simp; omega
    rw [stepBijection_succ_of_lt f _ ht', Equiv.trans_apply, ih (by omega)]
    simp [parallelPathSeq, matchingPerm_parallelStepMatching_frozen m len hlen t' hd]

private theorem stepBijection_parallelPathSeq_branch_le_one {Q : Type*} (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (L : ℕ) (f : Q ≃ QSSTVert m) {b d : Fin m} (hb1 : len b ≤ 1)
    {t : ℕ} (ht : t ≤ L) :
    stepBijection f (parallelPathSeq m len hlen L) t (f.symm (Sum.inr (b, d))) =
      Sum.inr (b, d) := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (parallelPathSeq m len hlen L).length := by simp; omega
    rw [stepBijection_succ_of_lt f _ ht', Equiv.trans_apply, ih (by omega)]
    simp only [parallelPathSeq, List.getElem_ofFn]
    exact matchingPerm_parallelStepMatching_branch_inactive m len hlen t' (by omega)

private theorem stepBijection_parallelPathSeq_branch_two_le {Q : Type*} (m : ℕ) (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) (L : ℕ) (f : Q ≃ QSSTVert m) {b : Fin m} (hb2 : 2 ≤ len b)
    (j : Fin (len b)) {t : ℕ} (ht : t ≤ L) :
    stepBijection f (parallelPathSeq m len hlen L) t (f.symm (branchEmb m b (hlen b) j)) =
      branchEmb m b (hlen b)
        ⟨pathPosNat (len b) j.1 (min t (2 * len b - 3)), pathPosNat_lt j.isLt _⟩ := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (parallelPathSeq m len hlen L).length := by simp; omega
    rw [stepBijection_succ_of_lt f _ ht', Equiv.trans_apply, ih (by omega)]
    simp only [parallelPathSeq, List.getElem_ofFn]
    by_cases hs : t' < 2 * len b - 3
    · have hmin1 : min t' (2 * len b - 3) = t' := by omega
      have hmin2 : min (t' + 1) (2 * len b - 3) = t' + 1 := by omega
      simp only [hmin1, hmin2]
      rw [matchingPerm_parallelStepMatching_branch_active m len hlen t' hb2 hs,
        matchingPerm_pathStepMatching_posNat hb2 j.isLt hs]
    · have hmin1 : min t' (2 * len b - 3) = 2 * len b - 3 := by omega
      have hmin2 : min (t' + 1) (2 * len b - 3) = 2 * len b - 3 := by omega
      simp only [hmin1, hmin2]
      exact matchingPerm_parallelStepMatching_branch_inactive m len hlen t' (by omega)

private def MeetsIn {V Q : Type*} (H : SimpleGraph V) (f₁ : Q ≃ V)
    (S : List (Finset (Sym2 V))) (p q : Q) : Prop :=
  ∃ t ≤ S.length, H.Adj (stepBijection f₁ S t p) (stepBijection f₁ S t q)

private theorem MeetsIn.symm {V Q : Type*} {H : SimpleGraph V} {f₁ : Q ≃ V}
    {S : List (Finset (Sym2 V))} {p q : Q} (h : MeetsIn H f₁ S p q) : MeetsIn H f₁ S q p :=
  let ⟨t, ht, hadj⟩ := h; ⟨t, ht, hadj.symm⟩

private theorem MeetsIn.append_left {V Q : Type*} {H : SimpleGraph V} {f₁ : Q ≃ V}
    {S₁ : List (Finset (Sym2 V))} (S₂ : List (Finset (Sym2 V))) {p q : Q}
    (h : MeetsIn H f₁ S₁ p q) : MeetsIn H f₁ (S₁ ++ S₂) p q := by
  obtain ⟨t, ht, hadj⟩ := h
  refine ⟨t, by rw [List.length_append]; omega, ?_⟩
  rwa [stepBijection_append_of_le f₁ S₁ S₂ ht]

private theorem MeetsIn.append_right {V Q : Type*} {H : SimpleGraph V} {f₁ : Q ≃ V}
    (S₁ : List (Finset (Sym2 V))) {S₂ : List (Finset (Sym2 V))} {p q : Q}
    (h : MeetsIn H (stepBijection f₁ S₁ S₁.length) S₂ p q) :
    MeetsIn H f₁ (S₁ ++ S₂) p q := by
  obtain ⟨t, ht, hadj⟩ := h
  refine ⟨S₁.length + t, by rw [List.length_append]; omega, ?_⟩
  rwa [stepBijection_append_add]

private theorem meetsIn_parallelPathSeq_root_active {Q : Type*} {m : ℕ} (len : Fin m → ℕ)
    (hlen : ∀ b, len b ≤ m) {L : ℕ} (hL : ∀ b, 2 ≤ len b → 2 * len b - 3 ≤ L)
    (f : Q ≃ QSSTVert m) {b d : Fin m} (hd : d.1 < len b) :
    MeetsIn (quadSubdividedStar m) f (parallelPathSeq m len hlen L)
      (f.symm (Sum.inl ())) (f.symm (Sum.inr (b, d))) := by
  by_cases hb2 : 2 ≤ len b
  · let j : Fin (len b) := ⟨d.1, hd⟩
    obtain ⟨hpos, htle⟩ := pathPosNat_visit_zero hb2 j.isLt
    set t := if j.1 = 0 then 0 else 2 * j.1 - 1
    have htL : t ≤ L := htle.trans (hL b hb2)
    have hmin : min t (2 * len b - 3) = t := Nat.min_eq_left htle
    refine ⟨t, by simp [htL], ?_⟩
    have hemb : (Sum.inr (b, d) : QSSTVert m) = branchEmb m b (hlen b) j := rfl
    rw [stepBijection_parallelPathSeq_inl m len hlen L f htL, hemb,
      stepBijection_parallelPathSeq_branch_two_le m len hlen L f hb2 j htL]
    simp [branchEmb_apply, hmin, hpos]
  · have hd0 : d.1 = 0 := by omega
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp [hd0]

private def rootSwap (m : ℕ) (b : Fin m) : Finset (Sym2 (QSSTVert m)) :=
  {s(Sum.inl (), Sum.inr (b, ⟨0, b.pos⟩))}

private theorem isMatchingSet_rootSwap (m : ℕ) (b : Fin m) :
    IsMatchingSet (quadSubdividedStar m) (rootSwap m b) := by
  simp [rootSwap]

private theorem matchingPerm_rootSwap_inr_of_ne {m : ℕ} (bStar b d : Fin m)
    (hne : b ≠ bStar ∨ d.1 ≠ 0) :
    matchingPerm (rootSwap m bStar) (Sum.inr (b, d)) = Sum.inr (b, d) := by
  refine matchingPerm_apply_of_not_mem (isMatchingSet_rootSwap m bStar) fun w hw ↦ ?_
  simp only [rootSwap, Finset.mem_singleton, Sym2.eq_iff] at hw
  rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
  · nomatch h1
  · obtain ⟨rfl, hd⟩ := Prod.ext_iff.mp (Sum.inr.inj h1)
    have hd0 : d.1 = 0 := congrArg Fin.val hd
    rcases hne with hb | hd'
    · exact hb rfl
    · exact hd' hd0

private def IsDoneVert {m : ℕ} (len : Fin m → ℕ) : QSSTVert m → Prop
  | Sum.inl () => True
  | Sum.inr (b, d) => len b ≤ d.1

private def PipelinedInv {Q : Type*} {m : ℕ} (f₁ : Q ≃ QSSTVert m) (len : Fin m → ℕ)
    (S : List (Finset (Sym2 (QSSTVert m)))) : Prop :=
  (∀ M ∈ S, IsMatchingSet (quadSubdividedStar m) M) ∧
    ∀ p q : Q, p ≠ q → IsDoneVert len (stepBijection f₁ S S.length p) →
      MeetsIn (quadSubdividedStar m) f₁ S p q

private theorem pipelinedInv_init {Q : Type*} {m : ℕ} (hm : 2 ≤ m) (f₁ : Q ≃ QSSTVert m) :
    PipelinedInv f₁ (fun _ ↦ m)
      (parallelPathSeq m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3)) := by
  have _ := hm
  set S₀ := parallelPathSeq m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3)
  refine ⟨fun _ ↦ isMatchingSet_of_mem_parallelPathSeq, fun p q hpq hdone ↦ ?_⟩
  set f' := stepBijection f₁ S₀ S₀.length
  have hroot_fix : f' (f₁.symm (Sum.inl ())) = Sum.inl () :=
    stepBijection_parallelPathSeq_inl m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3) f₁
      (by simp [S₀])
  rcases hfp : f' p with ⟨⟩ | ⟨b, d⟩
  · have hp_eq : p = f₁.symm (Sum.inl ()) := f'.injective (hfp.trans hroot_fix.symm)
    have hfq_ne : f₁ q ≠ Sum.inl () := fun hq ↦ hpq (hp_eq.trans (f₁.injective (by simp [hq])))
    rcases hfq : f₁ q with ⟨⟩ | ⟨bq, dq⟩
    · exact False.elim (hfq_ne hfq)
    · have hq_eq : q = f₁.symm (Sum.inr (bq, dq)) := f₁.injective (by simp [hfq])
      rw [hp_eq, hq_eq]
      exact meetsIn_parallelPathSeq_root_active (fun _ ↦ m) (fun _ ↦ le_rfl)
        (fun _ _ ↦ le_rfl) f₁ dq.isLt
  · rw [hfp] at hdone
    simp only [IsDoneVert] at hdone
    exact absurd d.isLt (not_lt_of_ge hdone)

private def pipelinedStep (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m) (bStar : Fin m)
    (k : ℕ) : List (Finset (Sym2 (QSSTVert m))) :=
  [rootSwap m bStar] ++ parallelPathSeq m len hlen (2 * k - 3)

@[simp]
private theorem length_pipelinedStep (m : ℕ) (len : Fin m → ℕ) (hlen : ∀ b, len b ≤ m)
    (bStar : Fin m) {k : ℕ} (hk : 2 ≤ k) :
    (pipelinedStep m len hlen bStar k).length = 2 * k - 2 := by
  simp [pipelinedStep]
  omega

private theorem pipelinedInv_step {Q : Type*} {m : ℕ} (f₁ : Q ≃ QSSTVert m)
    {len : Fin m → ℕ} (hlen : ∀ b, len b ≤ m) {S : List (Finset (Sym2 (QSSTVert m)))}
    (hinv : PipelinedInv f₁ len S) (bStar : Fin m) {k : ℕ} (hk : 2 ≤ k)
    (hbStar : len bStar = k) (hmax : ∀ b, len b ≤ k) :
    PipelinedInv f₁ (Function.update len bStar (k - 1))
      (S ++ pipelinedStep m len hlen bStar k) := by
  set S_par := parallelPathSeq m len hlen (2 * k - 3)
  set S_step := pipelinedStep m len hlen bStar k
  set f := stepBijection f₁ S S.length
  set f_mid := stepBijection f [rootSwap m bStar] 1
  set f' := stepBijection f₁ (S ++ S_step) (S ++ S_step).length
  have hf_mid_eq : f_mid = f.trans (matchingPerm (rootSwap m bStar)) := by simp [f_mid]
  have hf'_eq : f' = stepBijection f_mid S_par S_par.length := by
    have h1 : f' = stepBijection f S_step S_step.length := by
      simp [f', List.length_append, stepBijection_append_add, f]
    rw [h1]
    simp [S_step, pipelinedStep, S_par, f_mid]
  have hmatch_all : ∀ M ∈ S ++ S_step, IsMatchingSet (quadSubdividedStar m) M := by
    intro M hM
    rcases List.mem_append.mp hM with hM | hM
    · exact hinv.1 M hM
    · simp only [S_step, pipelinedStep, List.singleton_append, List.mem_cons] at hM
      rcases hM with rfl | hM
      · exact isMatchingSet_rootSwap m bStar
      · exact isMatchingSet_of_mem_parallelPathSeq hM
  refine ⟨hmatch_all, fun p q hpq hdone ↦ ?_⟩
  have hswap_match := isMatchingSet_rootSwap m bStar
  have hmid_frozen : ∀ (b d : Fin m), len b ≤ d.1 →
      f_mid (f.symm (Sum.inr (b, d))) = Sum.inr (b, d) := by
    intro b d hbd
    rw [hf_mid_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    refine matchingPerm_rootSwap_inr_of_ne bStar b d ?_
    by_cases hb : b = bStar
    · subst hb; exact Or.inr (by omega)
    · exact Or.inl hb
  have hfrozen_fix :
      ∀ (b d : Fin m), len b ≤ d.1 → f' (f.symm (Sum.inr (b, d))) = Sum.inr (b, d) := by
    intro b d hbd
    have hsymm : f.symm (Sum.inr (b, d)) = f_mid.symm (Sum.inr (b, d)) :=
      f_mid.injective (by simp [hmid_frozen b d hbd])
    rw [hf'_eq, hsymm]
    exact stepBijection_parallelPathSeq_frozen m len hlen (2 * k - 3) f_mid hbd (by simp [S_par])
  have hk_lt_m : k - 1 < m := by have := hlen bStar; omega
  have hold_root : f' (f.symm (Sum.inl ())) = Sum.inr (bStar, ⟨k - 1, hk_lt_m⟩) := by
    have hmid_root : f_mid (f.symm (Sum.inl ())) = Sum.inr (bStar, ⟨0, bStar.pos⟩) := by
      rw [hf_mid_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact matchingPerm_apply_of_mem hswap_match (by simp [rootSwap])
    have hb2 : 2 ≤ len bStar := by omega
    let j0 : Fin (len bStar) := ⟨0, by omega⟩
    have hemb0 : branchEmb m bStar (hlen bStar) j0 = Sum.inr (bStar, ⟨0, bStar.pos⟩) := rfl
    have hsymm : f.symm (Sum.inl ()) = f_mid.symm (branchEmb m bStar (hlen bStar) j0) :=
      f_mid.injective (by simp [hmid_root, hemb0])
    rw [hf'_eq, hsymm, stepBijection_parallelPathSeq_branch_two_le m len hlen (2 * k - 3)
      f_mid hb2 j0 (by simp [S_par])]
    have hpos : pathPosNat (len bStar) j0.1 (min S_par.length (2 * len bStar - 3)) = k - 1 := by
      have hmin : min S_par.length (2 * len bStar - 3) = 2 * k - 3 := by simp [S_par, hbStar]
      change pathPosNat (len bStar) 0 (min S_par.length (2 * len bStar - 3)) = k - 1
      rw [hmin, hbStar]
      exact pathPosNat_end hk (by omega)
    rw [branchEmb_apply]
    exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hpos))
  have hnew_root : f' (f_mid.symm (Sum.inl ())) = Sum.inl () := by
    rw [hf'_eq]
    exact stepBijection_parallelPathSeq_inl m len hlen (2 * k - 3) f_mid (by simp [S_par])
  change IsDoneVert (Function.update len bStar (k - 1)) (f' p) at hdone
  rcases hfp' : f' p with ⟨⟩ | ⟨b, d⟩
  · have hp_eq : p = f_mid.symm (Sum.inl ()) := f'.injective (hfp'.trans hnew_root.symm)
    have hfq_mid_ne : f_mid q ≠ Sum.inl () := fun hq ↦
      hpq (hp_eq.trans (f_mid.injective (by simp [hq])))
    rcases hfq_mid : f_mid q with ⟨⟩ | ⟨bq, dq⟩
    · exact False.elim (hfq_mid_ne hfq_mid)
    · by_cases hdq : dq.1 < len bq
      · have hq_eq : q = f_mid.symm (Sum.inr (bq, dq)) := f_mid.injective (by simp [hfq_mid])
        have hmeet_par : MeetsIn (quadSubdividedStar m) f_mid S_par p q := by
          rw [hp_eq, hq_eq]
          exact meetsIn_parallelPathSeq_root_active len hlen
            (fun b' _ ↦ by have := hmax b'; omega) f_mid hdq
        have hmeet_step : MeetsIn (quadSubdividedStar m) f S_step p q :=
          MeetsIn.append_right [rootSwap m bStar] hmeet_par
        exact MeetsIn.append_right S hmeet_step
      · have hdq_ge : len bq ≤ dq.1 := Nat.not_lt.mp hdq
        have hq_eq : q = f.symm (Sum.inr (bq, dq)) :=
          f_mid.injective (hfq_mid.trans (hmid_frozen bq dq hdq_ge).symm)
        have hfq : f q = Sum.inr (bq, dq) := by rw [hq_eq, Equiv.apply_symm_apply]
        have hdone_q : IsDoneVert len (f q) := by rw [hfq]; exact hdq_ge
        exact (hinv.2 q p hpq.symm hdone_q).symm.append_left S_step
  · rw [hfp'] at hdone
    simp only [IsDoneVert] at hdone
    by_cases hbd : len b ≤ d.1
    · have hp_eq : p = f.symm (Sum.inr (b, d)) :=
        f'.injective (hfp'.trans (hfrozen_fix b d hbd).symm)
      have hfp : f p = Sum.inr (b, d) := by rw [hp_eq, Equiv.apply_symm_apply]
      exact (hinv.2 p q hpq (by rw [hfp]; exact hbd)).append_left S_step
    · have hb_eq : b = bStar := by
        by_contra hne
        rw [Function.update_of_ne hne] at hdone
        exact hbd hdone
      subst hb_eq
      rw [Function.update_self] at hdone
      have hd_val : d.1 = k - 1 := by omega
      have hd_eq : (⟨k - 1, hk_lt_m⟩ : Fin m) = d := Fin.ext hd_val.symm
      rw [hd_eq] at hold_root
      have hp_eq : p = f.symm (Sum.inl ()) := f'.injective (hfp'.trans hold_root.symm)
      have hfp : f p = Sum.inl () := by rw [hp_eq, Equiv.apply_symm_apply]
      exact (hinv.2 p q hpq (by rw [hfp]; trivial)).append_left S_step

private def stageProfile {m : ℕ} (r c : ℕ) (b : Fin m) : ℕ :=
  if b.1 < c then r else r + 1

private theorem stageProfile_le {m r c : ℕ} (hr : r + 1 ≤ m) (b : Fin m) :
    stageProfile r c b ≤ m := by
  unfold stageProfile; split_ifs <;> omega

private theorem stageProfile_update {m r c : ℕ} (hc : c < m) :
    Function.update (stageProfile (m := m) r c) ⟨c, hc⟩ r = stageProfile r (c + 1) := by
  ext b
  by_cases hb : b = ⟨c, hc⟩
  · subst hb; simp [stageProfile]
  · have hne : b.1 ≠ c := fun h ↦ hb (Fin.ext h)
    rw [Function.update_of_ne hb]
    unfold stageProfile
    split_ifs <;> omega

private def stageSeq (m r : ℕ) (hr : r + 1 ≤ m) : ℕ → List (Finset (Sym2 (QSSTVert m)))
  | 0 => []
  | c + 1 =>
    if hc : c < m then
      stageSeq m r hr c ++
        pipelinedStep m (stageProfile r c) (stageProfile_le hr) ⟨c, hc⟩ (r + 1)
    else
      stageSeq m r hr c

private theorem length_stageSeq {m r : ℕ} (hr1 : 1 ≤ r) (hr : r + 1 ≤ m) :
    ∀ {c : ℕ}, c ≤ m → (stageSeq m r hr c).length = c * (2 * r)
  | 0, _ => by simp [stageSeq]
  | c + 1, hc => by
    have hcm : c < m := by omega
    simp only [stageSeq, hcm, ↓reduceDIte, List.length_append,
      length_stageSeq hr1 hr (Nat.le_of_lt hcm),
      length_pipelinedStep _ _ _ _ (by omega : 2 ≤ r + 1)]
    ring_nf
    omega

private theorem pipelinedInv_stageSeq {Q : Type*} {m r : ℕ} (hr1 : 1 ≤ r) (hr : r + 1 ≤ m)
    (f₁ : Q ≃ QSSTVert m) {S : List (Finset (Sym2 (QSSTVert m)))}
    (hinv : PipelinedInv f₁ (fun _ ↦ r + 1) S) :
    ∀ {c : ℕ}, c ≤ m →
      PipelinedInv f₁ (stageProfile r c) (S ++ stageSeq m r hr c)
  | 0, _ => by
    have hprof : stageProfile (m := m) r 0 = fun _ ↦ r + 1 := by ext b; simp [stageProfile]
    simpa [stageSeq, hprof] using hinv
  | c + 1, hc => by
    have hcm : c < m := by omega
    simp only [stageSeq, hcm, ↓reduceDIte, ← List.append_assoc]
    rw [← stageProfile_update hcm]
    refine pipelinedInv_step f₁ (stageProfile_le hr)
      (pipelinedInv_stageSeq hr1 hr f₁ hinv (Nat.le_of_lt hcm)) ⟨c, hcm⟩
      (by omega : 2 ≤ r + 1) ?_ ?_
    · simp [stageProfile]
    · intro b; unfold stageProfile; split_ifs <;> omega

/-- Sequence of matchings running stages `r = R, R - 1, ..., 1` downward from active length
`R + 1` to active length `1`. -/
private def allStagesDown (m : ℕ) : (R : ℕ) → R + 1 ≤ m → List (Finset (Sym2 (QSSTVert m)))
  | 0, _ => []
  | R + 1, hR =>
    stageSeq m (R + 1) hR m ++ allStagesDown m R (by omega)

private theorem length_allStagesDown (m : ℕ) :
    ∀ (R : ℕ) (hR : R + 1 ≤ m), (allStagesDown m R hR).length = m * R * (R + 1)
  | 0, _ => by simp [allStagesDown]
  | R + 1, hR => by
    simp only [allStagesDown, List.length_append, length_stageSeq (by omega) hR le_rfl,
      length_allStagesDown m R (by omega)]
    ring

private theorem pipelinedInv_allStagesDown {Q : Type*} {m : ℕ} (f₁ : Q ≃ QSSTVert m) :
    ∀ (R : ℕ) (hR : R + 1 ≤ m) {S : List (Finset (Sym2 (QSSTVert m)))},
      PipelinedInv f₁ (fun _ ↦ R + 1) S →
        PipelinedInv f₁ (fun _ ↦ 1) (S ++ allStagesDown m R hR)
  | 0, _, S, hinv => by simpa [allStagesDown] using hinv
  | R + 1, hR, S, hinv => by
    simp only [allStagesDown, ← List.append_assoc]
    have hstage := pipelinedInv_stageSeq (by omega) hR f₁ hinv le_rfl
    have hprof : stageProfile (m := m) (R + 1) m = fun _ ↦ R + 1 := by
      ext b; simp [stageProfile, b.isLt]
    rw [hprof] at hstage
    exact pipelinedInv_allStagesDown f₁ R (by omega) hstage

/-- Final star cleanup of `m - 1` swaps on the remaining star `K_{1, m}` when active branch lengths
reach `1`. -/
private def starCleanup (m : ℕ) : List (Finset (Sym2 (QSSTVert m))) :=
  List.ofFn fun i : Fin (m - 1) ↦ rootSwap m ⟨i.1, by omega⟩

@[simp]
private theorem length_starCleanup (m : ℕ) : (starCleanup m).length = m - 1 := by
  simp [starCleanup]

private theorem isMatchingSet_of_mem_starCleanup {m : ℕ} {M : Finset (Sym2 (QSSTVert m))}
    (hM : M ∈ starCleanup m) : IsMatchingSet (quadSubdividedStar m) M := by
  rw [starCleanup, List.mem_ofFn] at hM
  rcases hM with ⟨i, rfl⟩
  exact isMatchingSet_rootSwap m ⟨i.1, by omega⟩

private theorem stepBijection_starCleanup_fix {Q : Type*} {m : ℕ} (f : Q ≃ QSSTVert m)
    {b : Fin m} {t : ℕ} (htb : t ≤ b.1) (ht : t ≤ m - 1) :
    stepBijection f (starCleanup m) t (f.symm (Sum.inr (b, ⟨0, b.pos⟩))) =
      Sum.inr (b, ⟨0, b.pos⟩) := by
  induction t with
  | zero => simp
  | succ t' ih =>
    have ht' : t' < (starCleanup m).length := by simp; omega
    rw [stepBijection_succ_of_lt f _ ht', Equiv.trans_apply, ih (by omega) (by omega)]
    simp only [starCleanup, List.getElem_ofFn]
    exact matchingPerm_rootSwap_inr_of_ne ⟨t', by omega⟩ b ⟨0, b.pos⟩
      (Or.inl fun h ↦ by have : b.1 = t' := congrArg Fin.val h; omega)

private theorem stepBijection_starCleanup_root {Q : Type*} {m : ℕ} (f : Q ≃ QSSTVert m)
    {b : Fin m} (hb : b.1 < m - 1) :
    stepBijection f (starCleanup m) (b.1 + 1) (f.symm (Sum.inr (b, ⟨0, b.pos⟩))) =
      Sum.inl () := by
  have ht : b.1 < (starCleanup m).length := by simp [hb]
  rw [stepBijection_succ_of_lt f _ ht, Equiv.trans_apply,
    stepBijection_starCleanup_fix f le_rfl (by omega)]
  simp only [starCleanup, List.getElem_ofFn]
  have hb_eq : (⟨b.1, by omega⟩ : Fin m) = b := Fin.ext rfl
  rw [hb_eq]
  exact matchingPerm_apply_of_mem_right (isMatchingSet_rootSwap m b) (by simp [rootSwap])

/-- Full routing matching list for `quadSubdividedStar m`: empty for `m ≤ 1`, and the pipelined
parallel path-sequence + leaf-deletion + star-cleanup schedule of length
`(m - 1) * m ^ 2 + 3 * m - 4` for `2 ≤ m`. -/
def qsstMatchings (m : ℕ) : List (Finset (Sym2 (QSSTVert m))) :=
  if hm : 2 ≤ m then
    parallelPathSeq m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3) ++
      allStagesDown m (m - 1) (by omega) ++
      starCleanup m
  else
    []

private theorem qsstMatchings_eq (m : ℕ) :
    qsstMatchings m =
      if hm : 2 ≤ m then
        parallelPathSeq m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3) ++
          allStagesDown m (m - 1) (by omega) ++
          starCleanup m
      else [] := by rfl

@[simp, grind =]
theorem length_qsstMatchings_of_le_one {m : ℕ} (hm : m ≤ 1) :
    (qsstMatchings m).length = 0 := by
  have hnot : ¬ 2 ≤ m := by omega
  simp [qsstMatchings_eq, hnot]

@[simp, grind =]
theorem length_qsstMatchings_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (qsstMatchings m).length = (m - 1) * m ^ 2 + 3 * m - 4 := by
  simp only [qsstMatchings_eq, hm, ↓reduceDIte, List.length_append, length_parallelPathSeq,
    length_allStagesDown, length_starCleanup]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have hd1 : d + 2 - 1 = d + 1 := by omega
  have hd2 : 2 * (d + 2) - 3 = 2 * d + 1 := by omega
  rw [hd1, hd2]
  have hexp : (d + 1) * (d + 2) ^ 2 + 3 * (d + 2) =
      ((2 * d + 1) + (d + 2) * (d + 1) * (d + 1 + 1) + (d + 1)) + 4 := by ring
  omega

theorem length_qsstMatchings_le_cube (m : ℕ) : (qsstMatchings m).length ≤ m ^ 3 := by
  by_cases hm : 2 ≤ m
  · rw [length_qsstMatchings_of_two_le hm]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    have hd1 : d + 2 - 1 = d + 1 := by omega
    rw [hd1]
    have hle : (d + 1) * (d + 2) ^ 2 + 3 * (d + 2) ≤ (d + 2) ^ 3 + 4 := by nlinarith
    omega
  · rw [length_qsstMatchings_of_le_one (by omega)]
    exact Nat.zero_le _

/-- Explicit Token Meeting Problem solution on `(quadSubdividedStar m, ⊤)` from any initial
bijection `f₁ : Q ≃ QSSTVert m`. -/
def qsstSolution {Q : Type*} (m : ℕ) (f₁ : Q ≃ QSSTVert m) :
    Solution (quadSubdividedStar m) (⊤ : SimpleGraph Q) where
  init := f₁
  matchings := qsstMatchings m
  isMatching M hM := by
    rw [qsstMatchings_eq] at hM
    split_ifs at hM with hm
    · have hmain := pipelinedInv_allStagesDown f₁ (m - 1) (by omega)
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using pipelinedInv_init hm f₁)
      rcases List.mem_append.mp hM with hM | hM
      · exact hmain.1 M hM
      · exact isMatchingSet_of_mem_starCleanup hM
    · simp at hM
  adj_cond p q hpq := by
    have hpq_ne : p ≠ q := hpq
    by_cases hm : 2 ≤ m
    · rw [qsstMatchings_eq]
      simp only [hm, ↓reduceDIte]
      set S_init := parallelPathSeq m (fun _ ↦ m) (fun _ ↦ le_rfl) (2 * m - 3)
      set S_main := S_init ++ allStagesDown m (m - 1) (by omega)
      have hinit : PipelinedInv f₁ (fun _ ↦ (m - 1) + 1) S_init := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using pipelinedInv_init hm f₁
      have hmain : PipelinedInv f₁ (fun _ ↦ 1) S_main :=
        pipelinedInv_allStagesDown f₁ (m - 1) (by omega) hinit
      set f := stepBijection f₁ S_main S_main.length
      by_cases hp_done : IsDoneVert (fun _ ↦ 1) (f p)
      · exact (hmain.2 p q hpq_ne hp_done).append_left (starCleanup m)
      · by_cases hq_done : IsDoneVert (fun _ ↦ 1) (f q)
        · exact ((hmain.2 q p hpq_ne.symm hq_done).symm).append_left (starCleanup m)
        · rcases hfp : f p with ⟨⟨⟩⟩ | ⟨b₁, d₁⟩
          · rw [hfp] at hp_done; exact False.elim (hp_done trivial)
          · rcases hfq : f q with ⟨⟨⟩⟩ | ⟨b₂, d₂⟩
            · rw [hfq] at hq_done; exact False.elim (hq_done trivial)
            · rw [hfp] at hp_done; rw [hfq] at hq_done
              simp only [IsDoneVert, not_le] at hp_done hq_done
              have hd₁_val : d₁.1 = 0 := by omega
              have hd₂_val : d₂.1 = 0 := by omega
              have hd₁ : d₁ = ⟨0, b₁.pos⟩ := Fin.ext hd₁_val
              have hd₂ : d₂ = ⟨0, b₂.pos⟩ := Fin.ext hd₂_val
              subst hd₁ hd₂
              have hb_ne : b₁ ≠ b₂ := fun hb ↦ hpq_ne (f.injective (by rw [hfp, hfq, hb]))
              have hp_eq : p = f.symm (Sum.inr (b₁, ⟨0, b₁.pos⟩)) := f.injective (by simp [hfp])
              have hq_eq : q = f.symm (Sum.inr (b₂, ⟨0, b₂.pos⟩)) := f.injective (by simp [hfq])
              rcases Nat.lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
              · have hb₁_lt : b₁.1 < m - 1 := by omega
                refine MeetsIn.append_right S_main
                  ⟨b₁.1 + 1, by rw [length_starCleanup]; omega, ?_⟩
                rw [hp_eq, hq_eq, stepBijection_starCleanup_root f hb₁_lt,
                  stepBijection_starCleanup_fix f (by omega) (by omega)]
                simp
              · exact absurd (Fin.ext heq) hb_ne
              · have hb₂_lt : b₂.1 < m - 1 := by omega
                refine MeetsIn.append_right S_main
                  ⟨b₂.1 + 1, by rw [length_starCleanup]; omega, ?_⟩
                rw [hp_eq, hq_eq, stepBijection_starCleanup_fix f (by omega) (by omega),
                  stepBijection_starCleanup_root f hb₂_lt]
                simp
    · have hm_le : m ≤ 1 := by omega
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [stepBijection_zero]
      have hne_v : f₁ p ≠ f₁ q := f₁.injective.ne hpq_ne
      rcases hfp : f₁ p with ⟨⟨⟩⟩ | ⟨b₁, d₁⟩ <;> rcases hfq : f₁ q with ⟨⟨⟩⟩ | ⟨b₂, d₂⟩
      · rw [hfp, hfq] at hne_v; exact absurd rfl hne_v
      · have hd0 : d₂.1 = 0 := by have := d₂.isLt; omega
        simp [hd0]
      · have hd0 : d₁.1 = 0 := by have := d₁.isLt; omega
        simp [hd0]
      · exfalso
        have hb : b₁ = b₂ := Fin.ext (by have := b₁.isLt; have := b₂.isLt; omega)
        have hd : d₁ = d₂ := Fin.ext (by have := d₁.isLt; have := d₂.isLt; omega)
        rw [hfp, hfq, hb, hd] at hne_v
        exact hne_v rfl

/-- Canonical explicit TMP solution on `(quadSubdividedStar m, ⊤)` with identity initial
placement. -/
def qsstTopSolution (m : ℕ) :
    Solution (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m)) :=
  qsstSolution m (Equiv.refl (QSSTVert m))

theorem qsstTopSolution_def (m : ℕ) :
    qsstTopSolution m = qsstSolution m (Equiv.refl (QSSTVert m)) := by rfl

@[simp, grind =]
theorem numSteps_qsstSolution {Q : Type*} (m : ℕ) (f₁ : Q ≃ QSSTVert m) :
    (qsstSolution m f₁).numSteps = (qsstMatchings m).length := by
  rw [Solution.numSteps_def]; rfl

@[grind =]
theorem numSteps_qsstSolution_of_le_one {Q : Type*} {m : ℕ} (hm : m ≤ 1)
    (f₁ : Q ≃ QSSTVert m) : (qsstSolution m f₁).numSteps = 0 := by
  rw [numSteps_qsstSolution, length_qsstMatchings_of_le_one hm]

@[grind =]
theorem numSteps_qsstSolution_of_two_le {Q : Type*} {m : ℕ} (hm : 2 ≤ m)
    (f₁ : Q ≃ QSSTVert m) :
    (qsstSolution m f₁).numSteps = (m - 1) * m ^ 2 + 3 * m - 4 := by
  rw [numSteps_qsstSolution, length_qsstMatchings_of_two_le hm]

theorem numSteps_qsstSolution_le_cube {Q : Type*} (m : ℕ) (f₁ : Q ≃ QSSTVert m) :
    (qsstSolution m f₁).numSteps ≤ m ^ 3 := by
  rw [numSteps_qsstSolution]; exact length_qsstMatchings_le_cube m

@[simp, grind =]
theorem numSteps_qsstTopSolution_of_le_one {m : ℕ} (hm : m ≤ 1) :
    (qsstTopSolution m).numSteps = 0 :=
  numSteps_qsstSolution_of_le_one hm (Equiv.refl _)

@[simp, grind =]
theorem numSteps_qsstTopSolution_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (qsstTopSolution m).numSteps = (m - 1) * m ^ 2 + 3 * m - 4 :=
  numSteps_qsstSolution_of_two_le hm (Equiv.refl _)

theorem numSteps_qsstTopSolution_le_cube (m : ℕ) :
    (qsstTopSolution m).numSteps ≤ m ^ 3 :=
  numSteps_qsstSolution_le_cube m (Equiv.refl _)

/-! ### Main `minSteps` Upper Bounds and `O(n ^ (3 / 2))` Asymptotics -/

/-- Every `(quadSubdividedStar m, ⊤)` instance admits a finite-step TMP solution. -/
theorem minSteps_quadSubdividedStar_ne_top (m : ℕ) :
    minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m)) ≠ ⊤ :=
  minSteps_ne_top_iff.mpr ⟨qsstTopSolution m⟩

/-- For `m ≤ 1`, `MT(QSST_n, K_n) = 0`. -/
theorem minSteps_quadSubdividedStar_eq_zero_of_le_one {m : ℕ} (hm : m ≤ 1) :
    minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m)) = 0 :=
  nonpos_iff_eq_zero.mp
    (by simpa [numSteps_qsstTopSolution_of_le_one hm] using (qsstTopSolution m).minSteps_le)

/-- Explicit polynomial upper bound `MT(QSST_n, K_n) ≤ (m - 1) * m ^ 2 + 3 * m - 4` for `m ≥ 2`. -/
theorem minSteps_quadSubdividedStar_le_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m)) ≤
      (((m - 1) * m ^ 2 + 3 * m - 4 : ℕ) : ℕ∞) := by
  simpa [numSteps_qsstTopSolution_of_two_le hm] using (qsstTopSolution m).minSteps_le

/-- Uniform cubic upper bound `MT(QSST_n, K_n) ≤ m ^ 3` for all `m : ℕ`. -/
theorem minSteps_quadSubdividedStar_le (m : ℕ) :
    minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m)) ≤ ((m ^ 3 : ℕ) : ℕ∞) :=
  (qsstTopSolution m).minSteps_le.trans (Nat.cast_le.mpr (numSteps_qsstTopSolution_le_cube m))

/-- General algorithm-graph upper bound: for any `A : SimpleGraph Q` with `Q ≃ QSSTVert m`,
`MT(quadSubdividedStar m, A) ≤ m ^ 3`. -/
theorem minSteps_quadSubdividedStar_le_of_equiv {Q : Type*} (m : ℕ) (A : SimpleGraph Q)
    (f₁ : Q ≃ QSSTVert m) :
    minSteps (quadSubdividedStar m) A ≤ ((m ^ 3 : ℕ) : ℕ∞) := by
  refine ((qsstSolution m f₁).mono le_rfl le_top).minSteps_le.trans ?_
  rw [Solution.numSteps_mono]
  exact Nat.cast_le.mpr (numSteps_qsstSolution_le_cube m f₁)

theorem minSteps_quadSubdividedStar_toNat_le (m : ℕ) :
    (minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat ≤ m ^ 3 := by
  have hne := minSteps_quadSubdividedStar_ne_top m
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hne
  have hle := minSteps_quadSubdividedStar_le m
  rw [← hs] at hle ⊢
  exact Nat.cast_le.mp hle

/-- Asymptotic bound `MT(QSST_n, K_n) ∈ O(m ^ 3)` as `m → ∞`. -/
theorem minSteps_quadSubdividedStar_isBigO_cube :
    (fun m : ℕ ↦
        ((minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat : ℝ))
      =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ 3) := by
  refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have hle : ((minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat : ℝ) ≤
      ((m ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr (minSteps_quadSubdividedStar_toNat_le m)
  have hm0 : 0 ≤ (m : ℝ) ^ 3 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hm0, one_mul]
  simpa using hle

/-- Asymptotic bound `MT(QSST_n, K_n) ∈ O((m ^ 2 + 1) ^ (3 / 2))` as `m → ∞`. -/
theorem minSteps_quadSubdividedStar_isBigO_rpow :
    (fun m : ℕ ↦
        ((minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat : ℝ))
      =O[Filter.atTop] (fun m : ℕ ↦ ((m ^ 2 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
  refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have hle : ((minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat : ℝ) ≤
      (m : ℝ) ^ 3 := by
    exact_mod_cast minSteps_quadSubdividedStar_toNat_le m
  have hcube : (m : ℝ) ^ 3 = ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
    have h2 : ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = (m : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := by
      rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
    rw [h2, show (2 : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow : ((m : ℝ) ^ 2) ^ ((3 : ℝ) / 2) ≤ (((m ^ 2 + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := by
    refine Real.rpow_le_rpow (sq_nonneg (m : ℝ)) ?_ (by positivity)
    push_cast
    linarith
  have hrhs0 : 0 ≤ (((m ^ 2 + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs0, one_mul]
  exact hle.trans (hcube.le.trans hrpow)

/-- Main subquadratic step bound for quadratic subdivided stars (`content.tex` lines 572–576):
`MT(QSST_n, K_n) ∈ O(n ^ (3 / 2))`, where `n = |V(QSST_n)| = m ^ 2 + 1`. -/
theorem minSteps_quadSubdividedStar_isBigO :
    (fun m : ℕ ↦
        ((minSteps (quadSubdividedStar m) (⊤ : SimpleGraph (QSSTVert m))).toNat : ℝ))
      =O[Filter.atTop]
      (fun m : ℕ ↦ (Fintype.card (QSSTVert m) : ℝ) ^ ((3 : ℝ) / 2)) := by
  simpa only [card_qsstVert] using minSteps_quadSubdividedStar_isBigO_rpow

end Papers.arxiv_2507_12199
