module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2503_02715.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cubic-Time Contraction Algorithm and $\mathrm{P}$ Membership for Two-Store Chains

Formalizes Theorem 4.2 (`\label{thm:algorithm}`, `main.tex:158-172`) and Question 4.3
(`main.tex:176-178`) of Mats Bierwirth, Julia Hütte, Patrick Schnider, and Bettina Speckmann,
"Bounds for $k$-centers of point sets under $L_{\infty}$-bottleneck distance" (`arXiv:2503.02715`):

- **Contraction algorithm** (`main.tex:162-172`): `TwoStoreGraph`, `isParallel`, `isCrossed`,
  `isIncompatible`, `isForced`, `contractPair`, `runContraction`, proved sound and complete
  (`twoStoreContraction_correct`) with explicit $O(n^3)$ operation bound
  (`twoStoreContraction_steps_le`).
- **Turing-machine polynomial-time membership** (`Cslib.Complexity.P`): `TwoStoreInstance`,
  `encTwoStore`, `twoStoreLanguage`, and `twoStoreLanguage_inP` via the forced-pair reachability
  characterization and breadth-first reachability in `Turing.MultiTapeTM.ComputableInPolyTime`.
- **Open Question 4.3** (`main.tex:176-178`): `ConstStorePolyTimeQuestion` (stated as a `Prop`
  without axioms).
-/

public section

namespace Papers.arxiv_2503_02715

section ContractionAlgorithm

/-- Swap the two indices of `Fin 2`. -/
def flip2 (p : Fin 2) : Fin 2 := ⟨1 - p.1, by omega⟩

private lemma flip2_flip2 (p : Fin 2) : flip2 (flip2 p) = p := by
  fin_cases p <;> rfl

/-- Map a Boolean orientation bit to `Fin 2`. -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private lemma flip2_boolToFin2 (b : Bool) : flip2 (boolToFin2 b) = boolToFin2 (!b) := by
  cases b <;> rfl

/-- Abstract 2-store restaurant graph state on `k` active vertex pairs (`main.tex:163-167`). -/
structure TwoStoreGraph where
  /-- Number of active vertex pairs. -/
  k : ℕ
  /-- Symmetric adjacency oracle between store `(a, p)` and store `(b, q)`. -/
  adj : Fin k → Fin 2 → Fin k → Fin 2 → Bool
  /-- Symmetry of adjacency. -/
  symm : ∀ a p b q, adj a p b q = adj b q a p

/-- A `TwoStoreGraph` admits a colorful `2`-clique partition if each active pair `i` can be oriented
by `b i : Bool` so that store `(i, boolToFin2 (b i))` belongs to clique `0` and
`(i, boolToFin2 (!b i))` belongs to clique `1`. -/
def TwoStoreGraph.HasTwoColoring (G : TwoStoreGraph) : Prop :=
  ∃ b : Fin G.k → Bool, ∀ i j : Fin G.k, i ≠ j →
    G.adj i (boolToFin2 (b i)) j (boolToFin2 (b j)) = true ∧
    G.adj i (boolToFin2 (!b i)) j (boolToFin2 (!b j)) = true

/-- Build the `TwoStoreGraph` of `n` restaurant chains with `2` stores each in `(ℝ × ℝ, L_∞)`. -/
noncomputable def TwoStoreGraph.ofRealChains {n : ℕ} (δ : ℝ)
    (R : Fin n → Fin 2 → ℝ × ℝ) : TwoStoreGraph where
  k := n
  adj a p b q :=
    let _ := Classical.propDecidable (dist (R a p) (R b q) ≤ 2 * δ)
    decide (a ≠ b ∧ dist (R a p) (R b q) ≤ 2 * δ)
  symm a p b q := by
    classical
    simp only [decide_eq_decide]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [dist_comm]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [dist_comm]⟩⟩

/-- For `0 ≤ δ`, a family of `n` two-store restaurant chains in `(ℝ × ℝ, L_∞)` is `δ`-satisfiable
by a single supermarket chain iff its `TwoStoreGraph` admits a colorful `2`-clique partition. -/
theorem satisfiableByOne_twoStore_iff_hasTwoColoring {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Fin n → Fin 2 → ℝ × ℝ) :
    SatisfiableByOne δ R ↔ (TwoStoreGraph.ofRealChains δ R).HasTwoColoring := by
  classical
  rw [satisfiableByOne_iff_hasColorfulCliquePartition hδ,
    hasColorfulCliquePartition_iff_exists_perm]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i ↦ decide (σ i 0 = 1), fun i j hne ↦ ?_⟩
    have hslot : ∀ u : Fin n,
        boolToFin2 (decide (σ u 0 = 1)) = σ u 0 ∧ boolToFin2 (!decide (σ u 0 = 1)) = σ u 1 := by
      intro u
      have hne01 : σ u 0 ≠ σ u 1 := fun h ↦ absurd ((σ u).injective h) (by decide)
      cases h0 : σ u 0 using Fin.cases with
      | zero =>
        have h1 : σ u 1 = 1 := by
          cases h1' : σ u 1 using Fin.cases with
          | zero => exact absurd (h0.trans h1'.symm) hne01
          | succ r => fin_cases r; rfl
        simp [boolToFin2, h1]
      | succ r =>
        fin_cases r
        have h1 : σ u 1 = 0 := by
          cases h1' : σ u 1 using Fin.cases with
          | zero => rfl
          | succ s =>
            fin_cases s
            exact absurd (h0.trans h1'.symm) hne01
        simp [boolToFin2, h1]
    rw [(hslot i).1, (hslot j).1, (hslot i).2, (hslot j).2]
    have h0 := hσ 0 i j hne
    have h1 := hσ 1 i j hne
    exact ⟨by simp only [TwoStoreGraph.ofRealChains, decide_eq_true_eq]; exact ⟨hne, h0.2⟩,
      by simp only [TwoStoreGraph.ofRealChains, decide_eq_true_eq]; exact ⟨hne, h1.2⟩⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun i ↦ if b i then Equiv.swap 0 1 else Equiv.refl _, fun q i j hne ↦ ?_⟩
    obtain ⟨h0, h1⟩ := hb i j hne
    simp only [TwoStoreGraph.ofRealChains, decide_eq_true_eq] at h0 h1
    fin_cases q
    · refine ⟨hne, ?_⟩
      cases hi : b i <;> cases hj : b j <;> simp_all [boolToFin2]
    · refine ⟨hne, ?_⟩
      cases hi : b i <;> cases hj : b j <;> simp_all [boolToFin2]

/-- Parallel perfect matching `(a₀, b₀)` and `(a₁, b₁)` between active pairs `i` and `j`. -/
def TwoStoreGraph.isParallel (G : TwoStoreGraph) (i j : Fin G.k) : Bool :=
  G.adj i 0 j 0 && G.adj i 1 j 1

/-- Crossed perfect matching `(a₀, b₁)` and `(a₁, b₀)` between active pairs `i` and `j`. -/
def TwoStoreGraph.isCrossed (G : TwoStoreGraph) (i j : Fin G.k) : Bool :=
  G.adj i 0 j 1 && G.adj i 1 j 0

/-- Pair `(i, j)` is *incompatible* (`main.tex:163`): no perfect matching exists between `i`, `j`.
-/
def TwoStoreGraph.isIncompatible (G : TwoStoreGraph) (i j : Fin G.k) : Bool :=
  !G.isParallel i j && !G.isCrossed i j

/-- Pair `(i, j)` is *forced* (`main.tex:163`): it admits exactly one perfect matching. -/
def TwoStoreGraph.isForced (G : TwoStoreGraph) (i j : Fin G.k) : Bool :=
  (G.isParallel i j && !G.isCrossed i j) || (!G.isParallel i j && G.isCrossed i j)

private def liftIdx (k : ℕ) (j : Fin k) (x : Fin (k - 1)) : Fin k :=
  if hx : x.1 < j.1 then ⟨x.1, by omega⟩ else ⟨x.1 + 1, by omega⟩

private lemma liftIdx_ne_j (k : ℕ) (j : Fin k) (x : Fin (k - 1)) : liftIdx k j x ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [liftIdx] at hv
  split_ifs at hv <;> (dsimp only at hv; omega)

private lemma liftIdx_inj (k : ℕ) (j : Fin k) : Function.Injective (liftIdx k j) := by
  intro x y h
  have hv := congrArg Fin.val h
  dsimp only [liftIdx] at hv
  apply Fin.ext
  split_ifs at hv <;> (dsimp only at hv; omega)

/-- Contraction step (`main.tex:165`): given a forced pair `(i, j)` with `i < j` and orientation
`crossed = G.isCrossed i j`, replace `i` and `j` by a single vertex pair `C` at index `i` whose
neighbors are the common neighbors of `(i, p)` and `(j, crossed ? flip2 p : p)`. -/
def TwoStoreGraph.contractPair (G : TwoStoreGraph) (i j : Fin G.k) (_hij : i.1 < j.1)
    (crossed : Bool) : TwoStoreGraph where
  k := G.k - 1
  adj x p y q :=
    if x.1 = i.1 then
      if y.1 = i.1 then false
      else G.adj i p (liftIdx G.k j y) q &&
        G.adj j (if crossed then flip2 p else p) (liftIdx G.k j y) q
    else if y.1 = i.1 then
      G.adj (liftIdx G.k j x) p i q &&
        G.adj (liftIdx G.k j x) p j (if crossed then flip2 q else q)
    else
      G.adj (liftIdx G.k j x) p (liftIdx G.k j y) q
  symm x p y q := by
    by_cases hx : x.1 = i.1 <;> by_cases hy : y.1 = i.1
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceIte]
      rw [G.symm i p, G.symm j]
    · simp only [hx, hy, ↓reduceIte]
      rw [G.symm (liftIdx G.k j x) p i q, G.symm (liftIdx G.k j x) p j]
    · simp only [hx, hy, ↓reduceIte]
      exact G.symm _ _ _ _

/-- Correctness invariant of a single contraction step (`main.tex:171`): contracting a forced pair
`(i, j)` preserves existence of a colorful `2`-clique partition. -/
theorem hasTwoColoring_contractPair_iff (G : TwoStoreGraph) (i j : Fin G.k) (hij : i.1 < j.1)
    (hforced : G.isForced i j = true) :
    (G.contractPair i j hij (G.isCrossed i j)).HasTwoColoring ↔ G.HasTwoColoring := by
  have hij_ne : i ≠ j := fun h ↦ by omega
  have hor : (G.isParallel i j = true ∧ G.isCrossed i j = false) ∨
      (G.isParallel i j = false ∧ G.isCrossed i j = true) := by
    cases hp : G.isParallel i j <;> cases hc : G.isCrossed i j <;>
      simp [TwoStoreGraph.isForced, hp, hc] at hforced ⊢
  constructor
  · rintro ⟨b', hb'⟩
    let b0 : Fin (G.k - 1) → Bool := b'
    have hb0 : ∀ x y : Fin (G.k - 1), x ≠ y →
        (G.contractPair i j hij (G.isCrossed i j)).adj x (boolToFin2 (b0 x)) y (boolToFin2 (b0 y)) =
          true ∧
        (G.contractPair i j hij (G.isCrossed i j)).adj x (boolToFin2 (!b0 x)) y
          (boolToFin2 (!b0 y)) = true := hb'
    let i' : Fin (G.k - 1) := ⟨i.1, by omega⟩
    let b : Fin G.k → Bool := fun u ↦
      if u = j then (if G.isCrossed i j then !b0 i' else b0 i')
      else if hu : u.1 < j.1 then b0 ⟨u.1, by omega⟩
      else b0 ⟨u.1 - 1, by omega⟩
    have hb_i : b i = b0 i' := by
      dsimp only [b]
      simp only [hij_ne, ↓reduceIte, hij, ↓reduceDIte, i']
    have hb_j : b j = if G.isCrossed i j then !b0 i' else b0 i' := by
      simp [b]
    have hb_lift : ∀ x : Fin (G.k - 1), b (liftIdx G.k j x) = b0 x := by
      intro x
      dsimp only [b]
      simp only [liftIdx_ne_j, ↓reduceIte]
      dsimp only [liftIdx]
      by_cases hx : x.1 < j.1
      · simp [hx]
      · have hnot : ¬ (x.1 + 1 < j.1) := by omega
        simp only [hx, ↓reduceDIte, hnot, Nat.add_sub_cancel, Fin.eta]
    have hslot_flip : ∀ (c : Bool) (cr : Bool),
        (if cr then flip2 (boolToFin2 c) else boolToFin2 c) =
          boolToFin2 (if cr then !c else c) := by
      intro c cr; cases c <;> cases cr <;> rfl
    refine ⟨b, fun u v huv ↦ ?_⟩
    have hpair_ij : G.adj i (boolToFin2 (b i)) j (boolToFin2 (b j)) = true ∧
        G.adj i (boolToFin2 (!b i)) j (boolToFin2 (!b j)) = true := by
      rw [hb_i, hb_j]
      rcases hor with ⟨hp, hc⟩ | ⟨hp, hc⟩
      · simp only [TwoStoreGraph.isParallel, Bool.and_eq_true] at hp
        rw [hc]; cases b0 i' <;> simp [boolToFin2, hp.1, hp.2]
      · simp only [TwoStoreGraph.isCrossed, Bool.and_eq_true] at hc
        rw [show G.isCrossed i j = true from by simp [TwoStoreGraph.isCrossed, hc.1, hc.2]]
        cases b0 i' <;> simp [boolToFin2, hc.1, hc.2]
    have hpre : ∀ w : Fin G.k, w ≠ j → ∃ x : Fin (G.k - 1), liftIdx G.k j x = w := by
      intro w hw
      by_cases hlt : w.1 < j.1
      · exact ⟨⟨w.1, by omega⟩, Fin.ext (by simp [liftIdx, hlt])⟩
      · exact ⟨⟨w.1 - 1, by omega⟩, Fin.ext (by
          have hgt : j.1 < w.1 := by have : w.1 ≠ j.1 := fun h ↦ hw (Fin.ext h); omega
          have hnl : ¬ (w.1 - 1 < j.1) := by omega
          simp [liftIdx, hnl]; omega)⟩
    have hli : ∀ z : Fin (G.k - 1), z.1 = i.1 → liftIdx G.k j z = i := by
      intro z hz
      apply Fin.ext
      dsimp only [liftIdx]
      split_ifs <;> (dsimp only; omega)
    have h_other : ∀ (u₀ v₀ : Fin G.k), (u₀ = i ∨ u₀ = j) → v₀ ≠ i → v₀ ≠ j →
        G.adj u₀ (boolToFin2 (b u₀)) v₀ (boolToFin2 (b v₀)) = true ∧
        G.adj u₀ (boolToFin2 (!b u₀)) v₀ (boolToFin2 (!b v₀)) = true := by
      intro u₀ v₀ hu₀ hvi hvj
      obtain ⟨y, hy⟩ := hpre v₀ hvj
      have hy_ne : y.1 ≠ i.1 := fun heq ↦ hvi (hy ▸ hli y heq)
      have hiy_ne : i' ≠ y := fun h ↦ hy_ne (congrArg Fin.val h).symm
      obtain ⟨h0, h1⟩ := hb0 i' y hiy_ne
      simp only [TwoStoreGraph.contractPair, i', ↓reduceIte, hy_ne, hy, Bool.and_eq_true] at h0 h1
      have hbv : b v₀ = b0 y := by rw [← hy, hb_lift y]
      rw [hbv]
      rcases hu₀ with hu₀ | hu₀
      · rw [hu₀, hb_i]; exact ⟨h0.1, h1.1⟩
      · rw [hu₀, hb_j]
        have heq0 := hslot_flip (b0 i') (G.isCrossed i j)
        have heq1 := hslot_flip (!b0 i') (G.isCrossed i j)
        have hnot_if : (if G.isCrossed i j then ! !b0 i' else !b0 i') =
            !(if G.isCrossed i j then !b0 i' else b0 i') := by cases G.isCrossed i j <;> rfl
        rw [← heq0, ← hnot_if, ← heq1]
        exact ⟨h0.2, h1.2⟩
    by_cases hui : u = i
    · by_cases hvj : v = j
      · subst hui; subst hvj; exact hpair_ij
      · exact h_other u v (Or.inl hui) (hui ▸ huv.symm) hvj
    · by_cases huj : u = j
      · by_cases hvi : v = i
        · subst huj; subst hvi
          exact ⟨by rw [G.symm]; exact hpair_ij.1, by rw [G.symm]; exact hpair_ij.2⟩
        · exact h_other u v (Or.inr huj) hvi (huj ▸ huv.symm)
      · by_cases hvi : v = i
        · have h := h_other v u (Or.inl hvi) hui huj
          exact ⟨by rw [G.symm]; exact h.1, by rw [G.symm]; exact h.2⟩
        · by_cases hvj : v = j
          · have h := h_other v u (Or.inr hvj) hui huj
            exact ⟨by rw [G.symm]; exact h.1, by rw [G.symm]; exact h.2⟩
          · obtain ⟨x, hx⟩ := hpre u huj
            obtain ⟨y, hy⟩ := hpre v hvj
            have hxi : x.1 ≠ i.1 := fun heq ↦ hui (hx ▸ hli x heq)
            have hyi : y.1 ≠ i.1 := fun heq ↦ hvi (hy ▸ hli y heq)
            have hxy : x ≠ y := fun h ↦ huv (by rw [← hx, ← hy, h])
            obtain ⟨h0, h1⟩ := hb0 x y hxy
            simp only [TwoStoreGraph.contractPair, hxi, hyi, ↓reduceIte, hx, hy] at h0 h1
            have hbu : b u = b0 x := by rw [← hx, hb_lift x]
            have hbv : b v = b0 y := by rw [← hy, hb_lift y]
            rw [hbu, hbv]
            exact ⟨h0, h1⟩
  · rintro ⟨b, hb⟩
    have hbij : b j = if G.isCrossed i j then !b i else b i := by
      obtain ⟨h0, h1⟩ := hb i j hij_ne
      rcases hor with ⟨hp, hc⟩ | ⟨hp, hc⟩
      · rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hne
        have hcr : G.isCrossed i j = true := by
          simp only [TwoStoreGraph.isCrossed, Bool.and_eq_true]
          cases hbi : b i <;> cases hbj : b j <;> simp_all [boolToFin2]
        rw [hc] at hcr; cases hcr
      · rw [hc]; simp only [↓reduceIte]
        by_contra hne
        have hpa : G.isParallel i j = true := by
          simp only [TwoStoreGraph.isParallel, Bool.and_eq_true]
          cases hbi : b i <;> cases hbj : b j <;> simp_all [boolToFin2]
        rw [hp] at hpa; cases hpa
    refine ⟨fun x ↦ b (liftIdx G.k j x), fun x y hxy ↦ ?_⟩
    have hlxy : liftIdx G.k j x ≠ liftIdx G.k j y := fun h ↦ hxy (liftIdx_inj G.k j h)
    have hslot_eq : ∀ c : Bool,
        (if G.isCrossed i j then flip2 (boolToFin2 c) else boolToFin2 c) =
          boolToFin2 (if G.isCrossed i j then !c else c) := by
      intro c; cases c <;> cases G.isCrossed i j <;> rfl
    have hli : ∀ z : Fin (G.k - 1), z.1 = i.1 → liftIdx G.k j z = i := by
      intro z hz; apply Fin.ext; dsimp only [liftIdx]; split_ifs <;> (dsimp only; omega)
    by_cases hx : x.1 = i.1
    · have hy : y.1 ≠ i.1 := fun hy ↦ hxy (Fin.ext (hx.trans hy.symm))
      have hly_ne_j : liftIdx G.k j y ≠ j := liftIdx_ne_j G.k j y
      have hlx : liftIdx G.k j x = i := hli x hx
      obtain ⟨hi0, hi1⟩ := hb i (liftIdx G.k j y) (hlx ▸ hlxy)
      obtain ⟨hj0, hj1⟩ := hb j (liftIdx G.k j y) hly_ne_j.symm
      simp only [TwoStoreGraph.contractPair, hx, hy, ↓reduceIte, Bool.and_eq_true, hlx]
      have hnot_if : (if G.isCrossed i j then ! !b i else !b i) = !b j := by
        rw [hbij]; cases G.isCrossed i j <;> rfl
      rw [hslot_eq (b i), ← hbij, hslot_eq (!b i), hnot_if]
      exact ⟨⟨hi0, hj0⟩, ⟨hi1, hj1⟩⟩
    · by_cases hy : y.1 = i.1
      · have hlx_ne_j : liftIdx G.k j x ≠ j := liftIdx_ne_j G.k j x
        have hly : liftIdx G.k j y = i := hli y hy
        obtain ⟨hi0, hi1⟩ := hb (liftIdx G.k j x) i (hly ▸ hlxy)
        obtain ⟨hj0, hj1⟩ := hb (liftIdx G.k j x) j hlx_ne_j
        simp only [TwoStoreGraph.contractPair, hx, hy, ↓reduceIte, Bool.and_eq_true, hly]
        have hnot_if : (if G.isCrossed i j then ! !b i else !b i) = !b j := by
          rw [hbij]; cases G.isCrossed i j <;> rfl
        rw [hslot_eq (b i), ← hbij, hslot_eq (!b i), hnot_if]
        exact ⟨⟨hi0, hj0⟩, ⟨hi1, hj1⟩⟩
      · simp only [TwoStoreGraph.contractPair, hx, hy, ↓reduceIte]
        exact hb (liftIdx G.k j x) (liftIdx G.k j y) hlxy

/-- Result of scanning all unordered pairs `i < j` in a `TwoStoreGraph`. -/
inductive PairScanResult (k : ℕ) where
  /-- Found an incompatible pair `(i, j)` with `i < j`. -/
  | incompat (i j : Fin k) (hij : i.1 < j.1)
  /-- Found a forced pair `(i, j)` with `i < j` (and no incompatible pair). -/
  | forced (i j : Fin k) (hij : i.1 < j.1)
  /-- Every distinct pair `(i, j)` induces the complete bipartite graph `K_{2,2}`. -/
  | allComplete

/-- Scan all pairs `i < j < G.k` for an incompatible or forced pair (`O(k²)` checks). -/
def TwoStoreGraph.scanPairs (G : TwoStoreGraph) : PairScanResult G.k :=
  let pairs : List (Fin G.k × Fin G.k) :=
    (List.finRange G.k).flatMap fun i ↦
      ((List.finRange G.k).filter fun j ↦ decide (i.1 < j.1)).map fun j ↦ (i, j)
  match pairs.find? fun p ↦ G.isIncompatible p.1 p.2 with
  | some p =>
    if h : p.1.1 < p.2.1 then .incompat p.1 p.2 h else .allComplete
  | none =>
    match pairs.find? fun p ↦ G.isForced p.1 p.2 with
    | some p =>
      if h : p.1.1 < p.2.1 then .forced p.1 p.2 h else .allComplete
    | none => .allComplete

private lemma mem_scanPairs_list (k : ℕ) (p : Fin k × Fin k) :
    p ∈ ((List.finRange k).flatMap fun i ↦
        ((List.finRange k).filter fun j ↦ decide (i.1 < j.1)).map fun j ↦ (i, j)) ↔
      p.1.1 < p.2.1 := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [← h1, ← h2]
    exact hij
  · intro h
    exact ⟨p.1, p.2, h, rfl⟩

/-- Fuel-bounded recursive contraction algorithm (`main.tex:167-172`), returning both the Boolean
decision and the exact elementary operation count. -/
def runContractionFuel : ℕ → TwoStoreGraph → Bool × ℕ
  | 0, _ => (true, 1)
  | fuel + 1, G =>
    let scanCost := G.k * G.k + 1
    match G.scanPairs with
    | .incompat _ _ _ => (false, scanCost)
    | .allComplete => (true, scanCost)
    | .forced i j hij =>
      let G' := G.contractPair i j hij (G.isCrossed i j)
      let res := runContractionFuel fuel G'
      (res.1, scanCost + G.k + res.2)

/-- Top-level contraction decision algorithm for `TwoStoreGraph` (`main.tex:167-172`). -/
def runContraction (G : TwoStoreGraph) : Bool × ℕ :=
  runContractionFuel (G.k + 1) G

private lemma runContractionFuel_correct :
    ∀ (fuel : ℕ) (G : TwoStoreGraph), G.k < fuel →
      ((runContractionFuel fuel G).1 = true ↔ G.HasTwoColoring) := by
  intro fuel
  induction fuel with
  | zero => intro G h; omega
  | succ fuel ih =>
    intro G hlt
    dsimp only [runContractionFuel]
    let pairs := (List.finRange G.k).flatMap fun i ↦
      ((List.finRange G.k).filter fun j ↦ decide (i.1 < j.1)).map fun j ↦ (i, j)
    have hscan_def : G.scanPairs =
        match pairs.find? fun p ↦ G.isIncompatible p.1 p.2 with
        | some p => if h : p.1.1 < p.2.1 then .incompat p.1 p.2 h else .allComplete
        | none =>
          match pairs.find? fun p ↦ G.isForced p.1 p.2 with
          | some p => if h : p.1.1 < p.2.1 then .forced p.1 p.2 h else .allComplete
          | none => .allComplete := rfl
    rw [hscan_def]
    cases hinc : pairs.find? fun p ↦ G.isIncompatible p.1 p.2 with
    | some p =>
      have hp_mem : p ∈ pairs := List.mem_of_find?_eq_some hinc
      have hp_lt : p.1.1 < p.2.1 := (mem_scanPairs_list G.k p).mp hp_mem
      have hp_inc : G.isIncompatible p.1 p.2 = true :=
        List.find?_some (p := fun q : Fin G.k × Fin G.k ↦ G.isIncompatible q.1 q.2) hinc
      simp only [hp_lt, ↓reduceDIte, Bool.false_eq_true, false_iff]
      rintro ⟨b, hb⟩
      obtain ⟨h0, h1⟩ := hb p.1 p.2 (fun h ↦ by omega)
      simp only [TwoStoreGraph.isIncompatible, TwoStoreGraph.isParallel, TwoStoreGraph.isCrossed,
        Bool.and_eq_true, Bool.not_eq_true'] at hp_inc
      cases hb1 : b p.1 <;> cases hb2 : b p.2 <;> simp_all [boolToFin2]
    | none =>
      cases hfor : pairs.find? fun p ↦ G.isForced p.1 p.2 with
      | some p =>
        have hp_mem : p ∈ pairs := List.mem_of_find?_eq_some hfor
        have hp_lt : p.1.1 < p.2.1 := (mem_scanPairs_list G.k p).mp hp_mem
        have hp_for : G.isForced p.1 p.2 = true :=
          List.find?_some (p := fun q : Fin G.k × Fin G.k ↦ G.isForced q.1 q.2) hfor
        simp only [hp_lt, ↓reduceDIte]
        have hk' : (G.contractPair p.1 p.2 hp_lt (G.isCrossed p.1 p.2)).k < fuel := by
          dsimp [TwoStoreGraph.contractPair]; omega
        rw [ih _ hk', hasTwoColoring_contractPair_iff G p.1 p.2 hp_lt hp_for]
      | none =>
        simp only [true_iff]
        refine ⟨fun _ ↦ false, fun i j hne ↦ ?_⟩
        have hpar : ∀ a b : Fin G.k, a.1 < b.1 → G.isParallel a b = true := by
          intro a b hab
          have hmem : (a, b) ∈ pairs := (mem_scanPairs_list G.k (a, b)).mpr hab
          have hno_inc : G.isIncompatible a b = false := by
            have := List.find?_eq_none.mp hinc (a, b) hmem
            simpa using this
          have hno_for : G.isForced a b = false := by
            have := List.find?_eq_none.mp hfor (a, b) hmem
            simpa using this
          cases hp : G.isParallel a b <;> cases hc : G.isCrossed a b <;>
            simp [TwoStoreGraph.isIncompatible, TwoStoreGraph.isForced, hp, hc] at hno_inc hno_for ⊢
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hab | hba
        · have hp := hpar i j hab
          simp only [TwoStoreGraph.isParallel, Bool.and_eq_true] at hp
          simpa [boolToFin2] using hp
        · have hp := hpar j i hba
          simp only [TwoStoreGraph.isParallel, Bool.and_eq_true] at hp
          rw [G.symm i _ j, G.symm i _ j]
          simpa [boolToFin2] using hp

private lemma runContractionFuel_steps_le :
    ∀ (fuel : ℕ) (G : TwoStoreGraph),
      (runContractionFuel fuel G).2 ≤ (G.k + 1) * (G.k * G.k + G.k + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro G
    dsimp [runContractionFuel]
    nlinarith
  | succ fuel ih =>
    intro G
    dsimp only [runContractionFuel]
    cases hscan : G.scanPairs with
    | incompat _ _ _ => nlinarith
    | allComplete => nlinarith
    | forced i j hij =>
      dsimp only
      have hrec := ih (G.contractPair i j hij (G.isCrossed i j))
      have hk_eq : (G.contractPair i j hij (G.isCrossed i j)).k = G.k - 1 := rfl
      rw [hk_eq] at hrec
      have hk_ge : 2 ≤ G.k := by omega
      have hsub : G.k - 1 + 1 = G.k := by omega
      have hle1 : (G.k - 1) * (G.k - 1) + (G.k - 1) + 1 ≤ G.k * G.k + G.k + 1 := by nlinarith
      have hle2 : G.k * ((G.k - 1) * (G.k - 1) + (G.k - 1) + 1) ≤
          G.k * (G.k * G.k + G.k + 1) := Nat.mul_le_mul_left G.k hle1
      rw [hsub] at hrec
      nlinarith

/-- **Theorem 4.2 (Correctness)** (`\label{thm:algorithm}`, `main.tex:158-172`): the contraction
algorithm `runContraction` decides whether `n` two-store restaurant chains in `(ℝ × ℝ, L_∞)` can be
`δ`-satisfied by a single supermarket chain (for `0 ≤ δ`). -/
theorem twoStoreContraction_correct {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Fin n → Fin 2 → ℝ × ℝ) :
    (runContraction (TwoStoreGraph.ofRealChains δ R)).1 = true ↔ SatisfiableByOne δ R := by
  rw [satisfiableByOne_twoStore_iff_hasTwoColoring hδ R, runContraction]
  exact runContractionFuel_correct (n + 1) (TwoStoreGraph.ofRealChains δ R) (Nat.lt_succ_self n)

/-- **Theorem 4.2 ($O(n^3)$ operation bound)** (`\label{thm:algorithm}`, `main.tex:158-172`):
`runContraction` performs at most `(n + 1) * (n^2 + n + 1)` elementary operations, i.e., `O(n^3)`
time. -/
theorem twoStoreContraction_steps_le (G : TwoStoreGraph) :
    (runContraction G).2 ≤ (G.k + 1) * (G.k * G.k + G.k + 1) :=
  runContractionFuel_steps_le (G.k + 1) G

end ContractionAlgorithm

section PolynomialTimeMembership

open Cslib.Complexity Turing.MultiTapeTM

/-- Finite integer-grid instance of the 2-store Restaurant Supply Problem (`main.tex:158-160`). -/
structure TwoStoreInstance where
  /-- Number of restaurant chains `n`. -/
  numChains : ℕ
  /-- Nonnegative integer ball radius `δ`. -/
  radius : ℕ
  /-- Integer coordinates of the `2` stores of each chain. -/
  coord : Fin numChains → Fin 2 → ℕ × ℕ

/-- Embed a `TwoStoreInstance` into `(ℝ × ℝ, L_∞)`. -/
def TwoStoreInstance.toRealChains (I : TwoStoreInstance) :
    Fin I.numChains → Fin 2 → ℝ × ℝ :=
  fun i j ↦ ((I.coord i j).1, (I.coord i j).2)

/-- Flat list representation of a `TwoStoreInstance`: radius paired with the list of pairs of
store coordinates `((x₀, y₀), (x₁, y₁))` for each chain. -/
def twoStoreRep (I : TwoStoreInstance) : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (I.radius, (List.finRange I.numChains).map fun i ↦ (I.coord i 0, I.coord i 1))

private lemma twoStoreRep_injective : Function.Injective twoStoreRep := by
  intro I₁ I₂ h
  rcases I₁ with ⟨n₁, r₁, c₁⟩
  rcases I₂ with ⟨n₂, r₂, c₂⟩
  simp only [twoStoreRep, Prod.mk.injEq] at h
  rcases h with ⟨hr, hl⟩
  have hn : n₁ = n₂ := by
    have hlen := congrArg List.length hl
    simpa using hlen
  subst hr
  subst hn
  congr 1
  funext i j
  have hi : ((List.finRange n₁).map fun k ↦ (c₁ k 0, c₁ k 1))[i.1]'(by simp) =
      ((List.finRange n₁).map fun k ↦ (c₂ k 0, c₂ k 1))[i.1]'(by simp) := by
    simp [hl]
  simp only [List.getElem_map, List.getElem_finRange, Prod.mk.injEq] at hi
  fin_cases j
  · exact hi.1
  · exact hi.2

/-- Canonical binary bit-string encoding of `TwoStoreInstance` (`encNat` for radius and
coordinates inside framed pair/list structure). -/
def encTwoStore : TwoStoreInstance ↪ List Bool :=
  ⟨fun I ↦ encPair encNat (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))
    (twoStoreRep I),
   fun _ _ h ↦ twoStoreRep_injective ((encPair _ _).injective h)⟩

/-- Decision language of satisfiable 2-store restaurant chain instances (`Theorem 4.2`). -/
def twoStoreLanguage : Set TwoStoreInstance :=
  {I : TwoStoreInstance | SatisfiableByOne (I.radius : ℝ) I.toRealChains}

/-- Integer-coordinate `2 * δ` $L_\infty$-adjacency test between two points in `ℕ × ℕ`. -/
private def natPointAdj (r x₁ y₁ x₂ y₂ : ℕ) : Bool :=
  decide (x₁ ≤ x₂ + 2 * r) && decide (x₂ ≤ x₁ + 2 * r) &&
    decide (y₁ ≤ y₂ + 2 * r) && decide (y₂ ≤ y₁ + 2 * r)

private lemma natPointAdj_iff (r : ℕ) (p q : ℕ × ℕ) :
    natPointAdj r p.1 p.2 q.1 q.2 = true ↔
      dist ((p.1 : ℝ), (p.2 : ℝ)) ((q.1 : ℝ), (q.2 : ℝ)) ≤ 2 * (r : ℝ) := by
  rw [dist_plane_le_iff, abs_le, abs_le]
  simp only [natPointAdj, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' : (p.1 : ℝ) ≤ (q.1 : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h1
    have h2' : (q.1 : ℝ) ≤ (p.1 : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h2
    have h3' : (p.2 : ℝ) ≤ (q.2 : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h3
    have h4' : (q.2 : ℝ) ≤ (p.2 : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have h1' : (p.1 : ℝ) ≤ ((q.1 + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h2' : (q.1 : ℝ) ≤ ((p.1 + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h3' : (p.2 : ℝ) ≤ ((q.2 + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h4' : (q.2 : ℝ) ≤ ((p.2 + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨⟨⟨Nat.cast_le.mp h1', Nat.cast_le.mp h2'⟩, Nat.cast_le.mp h3'⟩, Nat.cast_le.mp h4'⟩

/-- Forced-pair implication graph on `2 * G.k` vertices (`2 * i + p` for `i : Fin G.k`,
`p : Fin 2`): parallel forced pairs connect `(2*i, 2*j)` and `(2*i+1, 2*j+1)`, while crossed
forced pairs connect `(2*i, 2*j+1)` and `(2*i+1, 2*j)`. -/
private def forcedAuxGraph (G : TwoStoreGraph) : SimpleGraph (Fin (2 * G.k)) where
  Adj u v :=
    u.1 / 2 ≠ v.1 / 2 ∧
    let i : Fin G.k := ⟨u.1 / 2, by omega⟩
    let j : Fin G.k := ⟨v.1 / 2, by omega⟩
    (G.isParallel i j = true ∧ G.isCrossed i j = false ∧ u.1 % 2 = v.1 % 2) ∨
    (G.isParallel i j = false ∧ G.isCrossed i j = true ∧ u.1 % 2 ≠ v.1 % 2)
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have hpar_symm : ∀ a b : Fin G.k, G.isParallel a b = G.isParallel b a := fun a b ↦ by
      simp only [TwoStoreGraph.isParallel, G.symm a _ b]
    have hcr_symm : ∀ a b : Fin G.k, G.isCrossed a b = G.isCrossed b a := fun a b ↦ by
      simp only [TwoStoreGraph.isCrossed, G.symm a _ b, Bool.and_comm]
    rcases h.2 with ⟨hp, hc, hm⟩ | ⟨hp, hc, hm⟩
    · left; rw [hpar_symm, hcr_symm]; exact ⟨hp, hc, hm.symm⟩
    · right; rw [hpar_symm, hcr_symm]; exact ⟨hp, hc, hm.symm⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Exact characterization of `TwoStoreGraph.HasTwoColoring` via absence of incompatible pairs and
reachability in `forcedAuxGraph`. -/
private theorem hasTwoColoring_iff_noIncompat_and_auxUnreachable (G : TwoStoreGraph) :
    G.HasTwoColoring ↔
      (∀ i j : Fin G.k, i ≠ j → G.isIncompatible i j = false) ∧
      (∀ i : Fin G.k,
        ¬ (forcedAuxGraph G).Reachable ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun i j hne ↦ ?_, fun i hreach ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := hb i j hne
      cases hi : b i <;> cases hj : b j <;>
        simp_all [TwoStoreGraph.isIncompatible, TwoStoreGraph.isParallel,
          TwoStoreGraph.isCrossed, boolToFin2]
    · let val (u : Fin (2 * G.k)) : Bool :=
        decide (u.1 % 2 = 1) == b ⟨u.1 / 2, by omega⟩
      have hpres : ∀ {u v : Fin (2 * G.k)}, (forcedAuxGraph G).Adj u v → val u = val v := by
        intro u v hadj
        have hne : (⟨u.1 / 2, by omega⟩ : Fin G.k) ≠ ⟨v.1 / 2, by omega⟩ :=
          fun h ↦ hadj.1 (congrArg Fin.val h)
        obtain ⟨h0, h1⟩ := hb ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩ hne
        rcases hadj.2 with ⟨hp, hc, hm⟩ | ⟨hp, hc, hm⟩
        · have hbeq : b ⟨u.1 / 2, by omega⟩ = b ⟨v.1 / 2, by omega⟩ := by
            by_contra hdiff
            have hcr : G.isCrossed ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩ = true := by
              simp only [TwoStoreGraph.isCrossed, Bool.and_eq_true]
              cases hbu : b ⟨u.1 / 2, by omega⟩ <;> cases hbv : b ⟨v.1 / 2, by omega⟩ <;>
                simp_all [boolToFin2]
            rw [hc] at hcr; cases hcr
          simp [val, hm, hbeq]
        · have hbne : b ⟨u.1 / 2, by omega⟩ = !b ⟨v.1 / 2, by omega⟩ := by
            by_contra hdiff
            have hpa : G.isParallel ⟨u.1 / 2, by omega⟩ ⟨v.1 / 2, by omega⟩ = true := by
              simp only [TwoStoreGraph.isParallel, Bool.and_eq_true]
              cases hbu : b ⟨u.1 / 2, by omega⟩ <;> cases hbv : b ⟨v.1 / 2, by omega⟩ <;>
                simp_all [boolToFin2]
            rw [hp] at hpa; cases hpa
          have hmod_ne : decide (u.1 % 2 = 1) = !decide (v.1 % 2 = 1) := by
            rcases Nat.mod_two_eq_zero_or_one u.1 with hu | hu <;>
              rcases Nat.mod_two_eq_zero_or_one v.1 with hv | hv <;> simp_all
          simp [val, hmod_ne, hbne]
      have hwalk : ∀ {u v : Fin (2 * G.k)}, (forcedAuxGraph G).Walk u v → val u = val v := by
        intro u v w
        induction w with
        | nil => rfl
        | cons hadj _ ih => exact (hpres hadj).trans ih
      obtain ⟨w⟩ := hreach
      have heq := hwalk w
      have hdiv0 : (2 * i.1) / 2 = i.1 := by omega
      have hdiv1 : (2 * i.1 + 1) / 2 = i.1 := by omega
      have hmod0 : (2 * i.1) % 2 = 0 := by omega
      have hmod1 : (2 * i.1 + 1) % 2 = 1 := by omega
      dsimp only [val] at heq
      have hf0 : (⟨(2 * i.1) / 2, by omega⟩ : Fin G.k) = i := Fin.ext hdiv0
      have hf1 : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin G.k) = i := Fin.ext hdiv1
      rw [hf0, hf1, hmod0, hmod1] at heq
      cases b i <;> simp at heq
  · rintro ⟨hnoinc, hunreach⟩
    let comp (u : Fin (2 * G.k)) : Finset (Fin (2 * G.k)) :=
      Finset.univ.filter fun v ↦ (forcedAuxGraph G).Reachable u v
    have hcomp_ne : ∀ u, (comp u).Nonempty := fun u ↦
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
    let minC (u : Fin (2 * G.k)) : Fin (2 * G.k) := (comp u).min' (hcomp_ne u)
    have hminC_eq : ∀ {u v}, (forcedAuxGraph G).Reachable u v → minC u = minC v := by
      intro u v huv
      have hceq : comp u = comp v := by
        ext w; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ huv.symm.trans h, fun h ↦ huv.trans h⟩
      simp [minC, hceq]
    let v0 (i : Fin G.k) : Fin (2 * G.k) := ⟨2 * i.1, by omega⟩
    let v1 (i : Fin G.k) : Fin (2 * G.k) := ⟨2 * i.1 + 1, by omega⟩
    have hmin_ne : ∀ i : Fin G.k, minC (v0 i) ≠ minC (v1 i) := by
      intro i heq
      have hm0 : minC (v0 i) ∈ comp (v0 i) := Finset.min'_mem _ _
      have hm1 : minC (v1 i) ∈ comp (v1 i) := Finset.min'_mem _ _
      rw [← heq] at hm1
      have hr0 : (forcedAuxGraph G).Reachable (v0 i) (minC (v0 i)) :=
        (Finset.mem_filter.mp hm0).2
      have hr1 : (forcedAuxGraph G).Reachable (v1 i) (minC (v0 i)) :=
        (Finset.mem_filter.mp hm1).2
      exact hunreach i (hr0.trans hr1.symm)
    let b : Fin G.k → Bool := fun i ↦ decide (minC (v0 i) < minC (v1 i))
    refine ⟨b, fun i j hne ↦ ?_⟩
    have hni := hnoinc i j hne
    cases hp : G.isParallel i j <;> cases hc : G.isCrossed i j
    · simp [TwoStoreGraph.isIncompatible, hp, hc] at hni
    · have hadj01 : (forcedAuxGraph G).Adj (v0 i) (v1 j) := by
        refine ⟨by dsimp [v0, v1]; omega, Or.inr ?_⟩
        have hi' : (⟨(v0 i).1 / 2, by omega⟩ : Fin G.k) = i := Fin.ext (by dsimp [v0]; omega)
        have hj' : (⟨(v1 j).1 / 2, by omega⟩ : Fin G.k) = j := Fin.ext (by dsimp [v1]; omega)
        rw [hi', hj']; exact ⟨hp, hc, by dsimp [v0, v1]; omega⟩
      have hadj10 : (forcedAuxGraph G).Adj (v1 i) (v0 j) := by
        refine ⟨by dsimp [v0, v1]; omega, Or.inr ?_⟩
        have hi' : (⟨(v1 i).1 / 2, by omega⟩ : Fin G.k) = i := Fin.ext (by dsimp [v1]; omega)
        have hj' : (⟨(v0 j).1 / 2, by omega⟩ : Fin G.k) = j := Fin.ext (by dsimp [v0]; omega)
        rw [hi', hj']; exact ⟨hp, hc, by dsimp [v0, v1]; omega⟩
      have hm01 := hminC_eq hadj01.reachable
      have hm10 := hminC_eq hadj10.reachable
      have hb_opp : b i = !b j := by
        dsimp only [b]; rw [hm01, hm10]
        rcases lt_or_gt_of_ne (hmin_ne j) with hlt | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hgt, not_lt.mpr hgt.le]
      simp only [TwoStoreGraph.isCrossed, Bool.and_eq_true] at hc
      rw [hb_opp]; cases b j <;> simp [boolToFin2, hc.1, hc.2]
    · have hadj00 : (forcedAuxGraph G).Adj (v0 i) (v0 j) := by
        refine ⟨by dsimp [v0]; omega, Or.inl ?_⟩
        have hi' : (⟨(v0 i).1 / 2, by omega⟩ : Fin G.k) = i := Fin.ext (by dsimp [v0]; omega)
        have hj' : (⟨(v0 j).1 / 2, by omega⟩ : Fin G.k) = j := Fin.ext (by dsimp [v0]; omega)
        rw [hi', hj']; exact ⟨hp, hc, by dsimp [v0]; omega⟩
      have hadj11 : (forcedAuxGraph G).Adj (v1 i) (v1 j) := by
        refine ⟨by dsimp [v1]; omega, Or.inl ?_⟩
        have hi' : (⟨(v1 i).1 / 2, by omega⟩ : Fin G.k) = i := Fin.ext (by dsimp [v1]; omega)
        have hj' : (⟨(v1 j).1 / 2, by omega⟩ : Fin G.k) = j := Fin.ext (by dsimp [v1]; omega)
        rw [hi', hj']; exact ⟨hp, hc, by dsimp [v1]; omega⟩
      have hb_eq : b i = b j := by
        dsimp only [b]; rw [hminC_eq hadj00.reachable, hminC_eq hadj11.reachable]
      simp only [TwoStoreGraph.isParallel, Bool.and_eq_true] at hp
      rw [hb_eq]; cases b j <;> simp [boolToFin2, hp.1, hp.2]
    · simp only [TwoStoreGraph.isParallel, TwoStoreGraph.isCrossed, Bool.and_eq_true] at hp hc
      cases b i <;> cases b j
      · exact ⟨hp.1, hp.2⟩
      · exact ⟨hc.1, hc.2⟩
      · exact ⟨hc.2, hc.1⟩
      · exact ⟨hp.2, hp.1⟩

/-- One breadth-first frontier expansion step over `n` vertices for adjacency test
`adj : ℕ → ℕ → Bool`. -/
private def bfsStep (n : ℕ) (adj : ℕ → ℕ → Bool) (vis : List Bool) : List Bool :=
  (List.range n).map fun v ↦
    vis.getD v false || (List.range n).any fun u ↦ vis.getD u false && adj u v

/-- Breadth-first reachability test in `steps` iterations from `src` to `dst` on `n` vertices. -/
private def bfsReachBool (n : ℕ) (adj : ℕ → ℕ → Bool) (src dst steps : ℕ) : Bool :=
  let init : List Bool := (List.range n).map fun v ↦ decide (v = src)
  ((bfsStep n adj)^[steps] init).getD dst false

private lemma bfsStep_length (n : ℕ) (adj : ℕ → ℕ → Bool) (vis : List Bool) :
    (bfsStep n adj vis).length = n := by
  simp [bfsStep]

private lemma bfsReachBool_iff_reachable {n : ℕ} (G : SimpleGraph (Fin n))
    (adj : ℕ → ℕ → Bool) (hadj : ∀ u v : Fin n, adj u.1 v.1 = true ↔ G.Adj u v)
    (src dst : Fin n) :
    bfsReachBool n adj src.1 dst.1 n = true ↔ G.Reachable src dst := by
  let init : List Bool := (List.range n).map fun v ↦ decide (v = src.1)
  have hstep_walk : ∀ (k : ℕ) (v : Fin n),
      ((bfsStep n adj)^[k] init).getD v.1 false = true ↔
        ∃ w : G.Walk src v, w.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro v
      simp only [Function.iterate_zero, id_eq, init, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some,
        decide_eq_true_eq]
      constructor
      · intro hv
        have heq : src = v := Fin.ext hv.symm
        subst heq
        exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      · rintro ⟨w, hw⟩
        cases w with
        | nil => rfl
        | cons _ _ => simp at hw
    | succ k ih =>
      intro v
      rw [Function.iterate_succ_apply']
      simp only [bfsStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range v.2, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro (hv | ⟨u, hu, hvis, hlink⟩)
        · obtain ⟨w, hw⟩ := (ih v).mp (by simpa [List.getD_eq_getElem?_getD] using hv)
          exact ⟨w, Nat.le_succ_of_le hw⟩
        · let u' : Fin n := ⟨u, hu⟩
          obtain ⟨w, hw⟩ := (ih u').mp (by simpa [List.getD_eq_getElem?_getD] using hvis)
          have hguv : G.Adj u' v := (hadj u' v).mp hlink
          exact ⟨w.concat hguv, by simp only [SimpleGraph.Walk.length_concat]; omega⟩
      · rintro ⟨w, hw⟩
        cases hrev : w.reverse with
        | nil =>
          left
          have hv := (ih _).mpr ⟨SimpleGraph.Walk.nil, Nat.zero_le k⟩
          simpa [List.getD_eq_getElem?_getD] using hv
        | @cons _ u _ hvu w' =>
          right
          have hlen : w'.length + 1 = w.length := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            exact this.symm
          have hvis : ((bfsStep n adj)^[k] init).getD u.1 false = true :=
            (ih u).mpr ⟨w'.reverse, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
          refine ⟨u.1, u.2, by simpa [List.getD_eq_getElem?_getD] using hvis,
            (hadj u v).mpr hvu.symm⟩
  rw [bfsReachBool, hstep_walk n dst]
  constructor
  · rintro ⟨w, _⟩; exact ⟨w⟩
  · rintro ⟨w⟩
    refine ⟨w.bypass, ?_⟩
    have hlt := w.bypass_isPath.length_lt
    rw [Fintype.card_fin] at hlt
    exact hlt.le

/-- **Theorem 4.2 (Turing-machine $\mathrm{P}$ membership)** (`\label{thm:algorithm}`,
`main.tex:158-172`): deciding whether a finite integer-grid family of 2-store restaurant chains can
be satisfied by a single supermarket chain belongs to `Cslib.Complexity.P encTwoStore`. -/
theorem twoStoreLanguage_inP : twoStoreLanguage ∈ Cslib.Complexity.P encTwoStore := by
  let encPt : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
  let encPairPt : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool := encPair encPt encPt
  let encRep : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) ↪ List Bool := encPair encNat (encList encPairPt)
  let stores (I : TwoStoreInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) := (twoStoreRep I).2
  let ptOf (I : TwoStoreInstance) (i p : ℕ) : ℕ × ℕ :=
    let s := (stores I).getD i ((0, 0), (0, 0))
    if p = 0 then s.1 else s.2
  let pairAdj (I : TwoStoreInstance) (i p j q : ℕ) : Bool :=
    decide (i ≠ j) &&
      natPointAdj I.radius (ptOf I i p).1 (ptOf I i p).2 (ptOf I j q).1 (ptOf I j q).2
  let isPar (I : TwoStoreInstance) (i j : ℕ) : Bool :=
    pairAdj I i 0 j 0 && pairAdj I i 1 j 1
  let isCro (I : TwoStoreInstance) (i j : ℕ) : Bool :=
    pairAdj I i 0 j 1 && pairAdj I i 1 j 0
  let auxAdj (I : TwoStoreInstance) (u v : ℕ) : Bool :=
    let i := u / 2; let j := v / 2
    decide (i ≠ j) &&
      ((isPar I i j && !isCro I i j && decide (u % 2 = v % 2)) ||
       (!isPar I i j && isCro I i j && decide (u % 2 ≠ v % 2)))
  let dec (I : TwoStoreInstance) : Bool :=
    ((List.range I.numChains).all fun i ↦
      (List.range I.numChains).all fun j ↦
        decide (i = j) || isPar I i j || isCro I i j) &&
    ((List.range I.numChains).all fun i ↦
      !bfsReachBool (2 * I.numChains) (auxAdj I) (2 * i) (2 * i + 1) (2 * I.numChains))
  have hpt_eq : ∀ (I : TwoStoreInstance) (i : Fin I.numChains) (p : Fin 2),
      ptOf I i.1 p.1 = I.coord i p := by
    intro I i p
    have hget : (stores I).getD i.1 ((0, 0), (0, 0)) = (I.coord i 0, I.coord i 1) := by
      simp [stores, twoStoreRep, List.getD_eq_getElem?_getD, i.2]
    dsimp only [ptOf]
    rw [hget]
    fin_cases p <;> rfl
  have hdec_iff : ∀ I : TwoStoreInstance, I ∈ twoStoreLanguage ↔ dec I = true := by
    intro I
    let G := TwoStoreGraph.ofRealChains (I.radius : ℝ) I.toRealChains
    have hadj_eq : ∀ (i j : Fin I.numChains) (p q : Fin 2),
        pairAdj I i.1 p.1 j.1 q.1 = G.adj i p j q := by
      intro i j p q
      classical
      dsimp only [pairAdj, G, TwoStoreGraph.ofRealChains]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        hpt_eq I i p, hpt_eq I j q, natPointAdj_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Fin.val h), h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Fin.ext h), h2⟩⟩
    have hpar_eq : ∀ i j : Fin I.numChains, isPar I i.1 j.1 = G.isParallel i j := fun i j ↦ by
      have h00 := hadj_eq i j 0 0
      have h11 := hadj_eq i j 1 1
      simp only [Fin.val_zero, Fin.val_one] at h00 h11
      simp only [isPar, TwoStoreGraph.isParallel, h00, h11]
    have hcro_eq : ∀ i j : Fin I.numChains, isCro I i.1 j.1 = G.isCrossed i j := fun i j ↦ by
      have h01 := hadj_eq i j 0 1
      have h10 := hadj_eq i j 1 0
      simp only [Fin.val_zero, Fin.val_one] at h01 h10
      simp only [isCro, TwoStoreGraph.isCrossed, h01, h10]
    have hGk : G.k = I.numChains := rfl
    have haux_iff : ∀ u v : Fin (2 * G.k),
        auxAdj I u.1 v.1 = true ↔ (forcedAuxGraph G).Adj u v := by
      intro u v
      have hi : u.1 / 2 < I.numChains := by have := u.2; omega
      have hj : v.1 / 2 < I.numChains := by have := v.2; omega
      dsimp only [auxAdj, forcedAuxGraph]
      rw [hpar_eq ⟨u.1 / 2, hi⟩ ⟨v.1 / 2, hj⟩, hcro_eq ⟨u.1 / 2, hi⟩ ⟨v.1 / 2, hj⟩]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq,
        and_assoc]
      exact Iff.rfl
    have hbfs_iff : ∀ i : Fin I.numChains,
        bfsReachBool (2 * I.numChains) (auxAdj I) (2 * i.1) (2 * i.1 + 1)
          (2 * I.numChains) = true ↔
        (forcedAuxGraph G).Reachable ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ := fun i ↦
      bfsReachBool_iff_reachable (forcedAuxGraph G) (auxAdj I) haux_iff
        ⟨2 * i.1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩
    rw [twoStoreLanguage, Set.mem_ofPred_eq,
      satisfiableByOne_twoStore_iff_hasTwoColoring (Nat.cast_nonneg _) I.toRealChains,
      hasTwoColoring_iff_noIncompat_and_auxUnreachable G]
    simp only [dec, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases heq : i = j
        · exact Or.inl (Or.inl heq)
        · have hne : (⟨i, hi⟩ : Fin I.numChains) ≠ ⟨j, hj⟩ := fun h ↦ heq (congrArg Fin.val h)
          have hni := h1 ⟨i, hi⟩ ⟨j, hj⟩ hne
          rw [hpar_eq ⟨i, hi⟩ ⟨j, hj⟩, hcro_eq ⟨i, hi⟩ ⟨j, hj⟩]
          cases hp : G.isParallel ⟨i, hi⟩ ⟨j, hj⟩ <;> cases hc : G.isCrossed ⟨i, hi⟩ ⟨j, hj⟩
          · simp [TwoStoreGraph.isIncompatible, hp, hc] at hni
          · exact Or.inr hc
          · exact Or.inl (Or.inr hp)
          · exact Or.inl (Or.inr hp)
      · cases hb : bfsReachBool (2 * I.numChains) (auxAdj I) (2 * i) (2 * i + 1)
            (2 * I.numChains)
        · rfl
        · exact absurd ((hbfs_iff ⟨i, hi⟩).mp hb) (h2 ⟨i, hi⟩)
    · rintro ⟨h1, h2⟩
      refine ⟨fun i j hne ↦ ?_, fun i hreach ↦ ?_⟩
      · have h := h1 i.1 i.2 j.1 j.2
        rw [hpar_eq i j, hcro_eq i j] at h
        have hne' : i.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq)
        rcases h with (heq | hp) | hc
        · exact absurd heq hne'
        · simp [TwoStoreGraph.isIncompatible, hp]
        · simp [TwoStoreGraph.isIncompatible, hc]
      · have h := h2 i.1 i.2
        have ht := (hbfs_iff i).mpr hreach
        rw [h] at ht; cases ht
  have hdec_poly : ComputableInPolyTime dec encTwoStore encBool := by
    have hrep : ComputableInPolyTime twoStoreRep encTwoStore encRep :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hrad : ComputableInPolyTime (fun I : TwoStoreInstance ↦ I.radius) encTwoStore encNat :=
      (ComputableInPolyTime.fst encNat (encList encPairPt)).comp hrep
    have hstores : ComputableInPolyTime stores encTwoStore (encList encPairPt) :=
      (ComputableInPolyTime.snd encNat (encList encPairPt)).comp hrep
    have hnum : ComputableInPolyTime (fun I : TwoStoreInstance ↦ I.numChains)
        encTwoStore encUnary :=
      ((ComputableInPolyTime.length_list encPairPt).comp hstores).of_enc_eq fun I ↦ by
        simp [stores, twoStoreRep]
    have polyPt {α : Type} {encA : α ↪ List Bool} {fI : α → TwoStoreInstance} {fi : α → ℕ}
        (hI : ComputableInPolyTime fI encA encTwoStore)
        (hi : ComputableInPolyTime fi encA encUnary) (p : ℕ) :
        ComputableInPolyTime (fun a ↦ ptOf (fI a) (fi a) p) encA encPt := by
      have hs := ComputableInPolyTime.listGetDWithInput (hstores.comp hI) hi ((0, 0), (0, 0))
      by_cases hp : p = 0
      · subst hp; exact hs.fst'
      · exact hs.snd'.of_enc_eq fun a ↦ by simp [ptOf, hp]
    have polyPairAdj {α : Type} {encA : α ↪ List Bool}
        {fI : α → TwoStoreInstance} {fi fj : α → ℕ}
        (hI : ComputableInPolyTime fI encA encTwoStore)
        (hi : ComputableInPolyTime fi encA encUnary) (p : ℕ)
        (hj : ComputableInPolyTime fj encA encUnary) (q : ℕ) :
        ComputableInPolyTime (fun a ↦ pairAdj (fI a) (fi a) p (fj a) q) encA encBool := by
      have h2r : ComputableInPolyTime (fun a ↦ 2 * (fI a).radius) encA encNat :=
        ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) (hrad.comp hI)
      have hp1 := polyPt hI hi p
      have hp2 := polyPt hI hj q
      have hne : ComputableInPolyTime (fun a ↦ decide (fi a ≠ fj a)) encA encBool :=
        ComputableInPolyTime.decide_ne hi hj
      have c1 := ComputableInPolyTime.binary_le' hp1.fst'
        (ComputableInPolyTime.binary_add' hp2.fst' h2r)
      have c2 := ComputableInPolyTime.binary_le' hp2.fst'
        (ComputableInPolyTime.binary_add' hp1.fst' h2r)
      have c3 := ComputableInPolyTime.binary_le' hp1.snd'
        (ComputableInPolyTime.binary_add' hp2.snd' h2r)
      have c4 := ComputableInPolyTime.binary_le' hp2.snd'
        (ComputableInPolyTime.binary_add' hp1.snd' h2r)
      exact ComputableInPolyTime.bool_and' hne
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' c1 c2) c3) c4)
    have polyIsPar {α : Type} {encA : α ↪ List Bool}
        {fI : α → TwoStoreInstance} {fi fj : α → ℕ}
        (hI : ComputableInPolyTime fI encA encTwoStore)
        (hi : ComputableInPolyTime fi encA encUnary)
        (hj : ComputableInPolyTime fj encA encUnary) :
        ComputableInPolyTime (fun a ↦ isPar (fI a) (fi a) (fj a)) encA encBool :=
      ComputableInPolyTime.bool_and' (polyPairAdj hI hi 0 hj 0) (polyPairAdj hI hi 1 hj 1)
    have polyIsCro {α : Type} {encA : α ↪ List Bool}
        {fI : α → TwoStoreInstance} {fi fj : α → ℕ}
        (hI : ComputableInPolyTime fI encA encTwoStore)
        (hi : ComputableInPolyTime fi encA encUnary)
        (hj : ComputableInPolyTime fj encA encUnary) :
        ComputableInPolyTime (fun a ↦ isCro (fI a) (fi a) (fj a)) encA encBool :=
      ComputableInPolyTime.bool_and' (polyPairAdj hI hi 0 hj 1) (polyPairAdj hI hi 1 hj 0)
    let enc1 : (TwoStoreInstance × ℕ) ↪ List Bool := encPair encTwoStore encUnary
    let enc2 : ((TwoStoreInstance × ℕ) × ℕ) ↪ List Bool := encPair enc1 encUnary
    have hI2 : ComputableInPolyTime (fun q : (TwoStoreInstance × ℕ) × ℕ ↦ q.1.1)
        enc2 encTwoStore :=
      (ComputableInPolyTime.fst encTwoStore encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)
    have hu2 : ComputableInPolyTime (fun q : (TwoStoreInstance × ℕ) × ℕ ↦ q.1.2) enc2 encUnary :=
      (ComputableInPolyTime.snd encTwoStore encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)
    have hv2 : ComputableInPolyTime (fun q : (TwoStoreInstance × ℕ) × ℕ ↦ q.2) enc2 encUnary :=
      ComputableInPolyTime.snd enc1 encUnary
    have hinner1 : ComputableInPolyTime
        (fun q : (TwoStoreInstance × ℕ) × ℕ ↦
          decide (q.1.2 = q.2) || isPar q.1.1 q.1.2 q.2 || isCro q.1.1 q.1.2 q.2)
        enc2 encBool :=
      ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.unary_eq' hu2 hv2) (polyIsPar hI2 hu2 hv2))
        (polyIsCro hI2 hu2 hv2)
    have hmid1 : ComputableInPolyTime
        (fun p : TwoStoreInstance × ℕ ↦
          (List.range p.1.numChains).all fun j ↦
            decide (p.2 = j) || isPar p.1 p.2 j || isCro p.1 p.2 j)
        enc1 encBool :=
      ComputableInPolyTime.allWith hinner1 ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp
          (hnum.comp (ComputableInPolyTime.fst encTwoStore encUnary)))
    have hpart1 : ComputableInPolyTime
        (fun I : TwoStoreInstance ↦
          (List.range I.numChains).all fun i ↦
            (List.range I.numChains).all fun j ↦
              decide (i = j) || isPar I i j || isCro I i j)
        encTwoStore encBool :=
      ComputableInPolyTime.allWith hmid1 ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp hnum)
    have h2n1 : ComputableInPolyTime (fun p : TwoStoreInstance × ℕ ↦ 2 * p.1.numChains)
        enc1 encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (hnum.comp (ComputableInPolyTime.fst encTwoStore encUnary))
    have h2i1 : ComputableInPolyTime (fun p : TwoStoreInstance × ℕ ↦ 2 * p.2) enc1 encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encTwoStore encUnary)
    have h2i1p1 : ComputableInPolyTime (fun p : TwoStoreInstance × ℕ ↦ 2 * p.2 + 1)
        enc1 encUnary :=
      ComputableInPolyTime.unary_add' h2i1 (ComputableInPolyTime.const 1)
    have hinit : ComputableInPolyTime
        (fun p : TwoStoreInstance × ℕ ↦
          (List.range (2 * p.1.numChains)).map fun v ↦ decide (v = 2 * p.2))
        enc1 encBits :=
      ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp h2n1)
        (ComputableInPolyTime.unary_eq' (ComputableInPolyTime.snd enc1 encUnary)
          (h2i1.comp (ComputableInPolyTime.fst enc1 encUnary)))
    let encS : ((TwoStoreInstance × ℕ) × List Bool) ↪ List Bool := encPair enc1 encBits
    let encSV : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) ↪ List Bool := encPair encS encUnary
    let encSVU : ((((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ) ↪ List Bool :=
      encPair encSV encUnary
    have h2nS : ComputableInPolyTime
        (fun s : (TwoStoreInstance × ℕ) × List Bool ↦ 2 * s.1.1.numChains) encS encUnary :=
      h2n1.comp (ComputableInPolyTime.fst enc1 encBits)
    have h2nSV : ComputableInPolyTime
        (fun q : ((TwoStoreInstance × ℕ) × List Bool) × ℕ ↦ 2 * q.1.1.1.numChains)
        encSV encUnary :=
      h2nS.comp (ComputableInPolyTime.fst encS encUnary)
    have hISVU : ComputableInPolyTime
        (fun r : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1)
        encSVU encTwoStore :=
      (ComputableInPolyTime.fst encTwoStore encUnary).comp
        ((ComputableInPolyTime.fst enc1 encBits).comp
          ((ComputableInPolyTime.fst encS encUnary).comp
            (ComputableInPolyTime.fst encSV encUnary)))
    have hvisSVU : ComputableInPolyTime
        (fun r : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2)
        encSVU encBits :=
      (ComputableInPolyTime.snd enc1 encBits).comp
        ((ComputableInPolyTime.fst encS encUnary).comp
          (ComputableInPolyTime.fst encSV encUnary))
    have hvSVU : ComputableInPolyTime
        (fun r : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2)
        encSVU encUnary :=
      (ComputableInPolyTime.snd encS encUnary).comp
        (ComputableInPolyTime.fst encSV encUnary)
    have huSVU : ComputableInPolyTime
        (fun r : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2)
        encSVU encUnary :=
      ComputableInPolyTime.snd encSV encUnary
    have hiSVU := ComputableInPolyTime.unary_div' huSVU (ComputableInPolyTime.const 2)
    have hjSVU := ComputableInPolyTime.unary_div' hvSVU (ComputableInPolyTime.const 2)
    have hmuSVU := ComputableInPolyTime.unary_mod' huSVU (ComputableInPolyTime.const 2)
    have hmvSVU := ComputableInPolyTime.unary_mod' hvSVU (ComputableInPolyTime.const 2)
    have hparSVU := polyIsPar hISVU hiSVU hjSVU
    have hcroSVU := polyIsCro hISVU hiSVU hjSVU
    have hmodEqSVU := ComputableInPolyTime.unary_eq' hmuSVU hmvSVU
    have hmodNeSVU := ComputableInPolyTime.decide_ne hmuSVU hmvSVU
    have hneIJSVU := ComputableInPolyTime.decide_ne hiSVU hjSVU
    have hauxSVU : ComputableInPolyTime
        (fun r : (((TwoStoreInstance × ℕ) × List Bool) × ℕ) × ℕ ↦ auxAdj r.1.1.1.1 r.2 r.1.2)
        encSVU encBool :=
      ComputableInPolyTime.bool_and' hneIJSVU
        (ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hparSVU (ComputableInPolyTime.bool_not.comp hcroSVU))
            hmodEqSVU)
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hparSVU) hcroSVU)
            hmodNeSVU))
    have hnbr : ComputableInPolyTime
        (fun q : ((TwoStoreInstance × ℕ) × List Bool) × ℕ ↦
          (List.range (2 * q.1.1.1.numChains)).any fun u ↦
            q.1.2.getD u false && auxAdj q.1.1.1 u q.2)
        encSV encBool :=
      ComputableInPolyTime.anyWith
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bitsGetDWithInput hvisSVU huSVU false) hauxSVU)
        ComputableInPolyTime.id'
        (ComputableInPolyTime.range.comp h2nSV)
    have hvisSV : ComputableInPolyTime
        (fun q : ((TwoStoreInstance × ℕ) × List Bool) × ℕ ↦ q.1.2.getD q.2 false)
        encSV encBool :=
      ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.snd enc1 encBits).comp (ComputableInPolyTime.fst encS encUnary))
        (ComputableInPolyTime.snd encS encUnary) false
    have hstep : ComputableInPolyTime
        (fun s : (TwoStoreInstance × ℕ) × List Bool ↦
          bfsStep (2 * s.1.1.numChains) (auxAdj s.1.1) s.2)
        encS encBits :=
      ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp h2nS)
        (ComputableInPolyTime.bool_or' hvisSV hnbr)
    have hlen_encList : ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)),
        l.length ≤ (encList encPairPt l).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [encList_cons, List.length_append, List.length_cons, length_frame]
        omega
    have hgrowth_pb : PolyBounded (fun p : TwoStoreInstance × ℕ ↦ (enc1 p).length)
        (fun p ↦ 2 * p.1.numChains) :=
      (PolyBounded.const 2 |>.mul PolyBounded.self).mono fun p ↦ by
        have h1 : p.1.numChains ≤ (encList encPairPt (stores p.1)).length := by
          simpa [stores, twoStoreRep] using hlen_encList (stores p.1)
        have h2 : (encList encPairPt (stores p.1)).length ≤ (encTwoStore p.1).length :=
          length_le_encPair_right encNat (encList encPairPt) (twoStoreRep p.1)
        have h3 : (encTwoStore p.1).length ≤ (enc1 p).length :=
          length_le_encPair_left encTwoStore encUnary p
        omega
    have hiter : ComputableInPolyTime
        (fun p : TwoStoreInstance × ℕ ↦
          (bfsStep (2 * p.1.numChains) (auxAdj p.1))^[2 * p.1.numChains]
            ((List.range (2 * p.1.numChains)).map fun v ↦ decide (v = 2 * p.2)))
        enc1 encBits :=
      ComputableInPolyTime.iterateWithInput_of_bounded_growth h2n1 hinit hstep
        (growth := fun p ↦ 2 * p.1.numChains)
        ⟨hgrowth_pb, fun p s ↦ by
          simp only [encBits_apply, bfsStep_length]; omega⟩
    have hbfs : ComputableInPolyTime
        (fun p : TwoStoreInstance × ℕ ↦
          bfsReachBool (2 * p.1.numChains) (auxAdj p.1) (2 * p.2) (2 * p.2 + 1)
            (2 * p.1.numChains))
        enc1 encBool :=
      ComputableInPolyTime.bitsGetDWithInput hiter h2i1p1 false
    have hpart2 : ComputableInPolyTime
        (fun I : TwoStoreInstance ↦
          (List.range I.numChains).all fun i ↦
            !bfsReachBool (2 * I.numChains) (auxAdj I) (2 * i) (2 * i + 1) (2 * I.numChains))
        encTwoStore encBool :=
      ComputableInPolyTime.allWith (ComputableInPolyTime.bool_not.comp hbfs)
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hnum)
    exact ComputableInPolyTime.bool_and' hpart1 hpart2
  exact Cslib.Complexity.mem_P.mpr ⟨dec, hdec_poly, hdec_iff⟩

/-- Finite integer-grid instance of the `m`-store Restaurant Supply Problem for fixed `m : ℕ`
(used to state Open Question 4.3, `main.tex:176-178`). -/
structure ConstStoreInstance (m : ℕ) where
  /-- Number of restaurant chains `n`. -/
  numChains : ℕ
  /-- Nonnegative integer ball radius `δ`. -/
  radius : ℕ
  /-- Integer coordinates of the `m` stores of each chain. -/
  coord : Fin numChains → Fin m → ℕ × ℕ

/-- Embed a `ConstStoreInstance m` into `(ℝ × ℝ, L_∞)`. -/
def ConstStoreInstance.toRealChains {m : ℕ} (I : ConstStoreInstance m) :
    Fin I.numChains → Fin m → ℝ × ℝ :=
  fun i j ↦ ((I.coord i j).1, (I.coord i j).2)

/-- Flat list representation of a `ConstStoreInstance m`. -/
def constStoreRep {m : ℕ} (I : ConstStoreInstance m) : ℕ × List (List (ℕ × ℕ)) :=
  (I.radius, (List.finRange I.numChains).map fun i ↦ (List.finRange m).map fun j ↦ I.coord i j)

private lemma constStoreRep_injective {m : ℕ} :
    Function.Injective (constStoreRep (m := m)) := by
  intro I₁ I₂ h
  rcases I₁ with ⟨n₁, r₁, c₁⟩
  rcases I₂ with ⟨n₂, r₂, c₂⟩
  simp only [constStoreRep, Prod.mk.injEq] at h
  rcases h with ⟨hr, hl⟩
  have hn : n₁ = n₂ := by
    have hlen := congrArg List.length hl
    simpa using hlen
  subst hr
  subst hn
  congr 1
  funext i j
  have hi : ((List.finRange n₁).map fun k ↦ (List.finRange m).map fun l ↦ c₁ k l)[i.1]'(by simp) =
      ((List.finRange n₁).map fun k ↦ (List.finRange m).map fun l ↦ c₂ k l)[i.1]'(by simp) := by
    simp [hl]
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hi
  have hj : ((List.finRange m).map fun l ↦ c₁ i l)[j.1]'(by simp) =
      ((List.finRange m).map fun l ↦ c₂ i l)[j.1]'(by simp) := by
    simp only [hi]
  simpa only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] using hj

/-- Canonical binary bit-string encoding of `ConstStoreInstance m`. -/
def encConstStore (m : ℕ) : ConstStoreInstance m ↪ List Bool :=
  ⟨fun I ↦ encPair encNat (encList (encList (encPair encNat encNat))) (constStoreRep I),
   fun _ _ h ↦ constStoreRep_injective ((encPair _ _).injective h)⟩

/-- **Open Question 4.3** (`main.tex:176-178`): for a fixed constant `m : ℕ`, does deciding whether
a pairwise-satisfiable family of `n` restaurant chains with `m` stores each can be satisfied by a
single supermarket chain belong to `Cslib.Complexity.P (encConstStore m)`? Stated as a `Prop` with
zero axioms. -/
def ConstStorePolyTimeQuestion (m : ℕ) : Prop :=
  {I : ConstStoreInstance m |
    PairwiseSatisfiable (I.radius : ℝ) I.toRealChains ∧
    SatisfiableByOne (I.radius : ℝ) I.toRealChains} ∈ Cslib.Complexity.P (encConstStore m)

/-- Positive and negative non-vacuity witnesses for `twoStoreLanguage`: two chains of 2 stores on
the integer grid that are jointly satisfiable, and three antipodal city pairs (pairwise satisfiable
at radius `δ = 1`, `main.tex:121-128`) that are not jointly satisfiable. -/
theorem exists_twoStoreLanguage_witness :
    ∃ I₁ I₂ : TwoStoreInstance,
      I₁ ∈ twoStoreLanguage ∧
      PairwiseSatisfiable (I₂.radius : ℝ) I₂.toRealChains ∧
      I₂ ∉ twoStoreLanguage := by
  let I₁ : TwoStoreInstance :=
    { numChains := 2, radius := 1,
      coord := fun i j ↦
        if i = 0 then (if j = 0 then (0, 0) else (4, 0))
        else (if j = 0 then (5, 0) else (1, 0)) }
  let I₂ : TwoStoreInstance :=
    { numChains := 3, radius := 1,
      coord := fun i j ↦
        match i.1, j.1 with
        | 0, 0 => (2, 4)
        | 0, _ => (2, 0)
        | 1, 0 => (4, 3)
        | 1, _ => (0, 1)
        | _, 0 => (4, 1)
        | _, _ => (0, 3) }
  refine ⟨I₁, I₂, ?_, ?_, ?_⟩
  · refine ⟨fun q ↦ if q = 0 then (0, 0) else (4, 0), fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨Equiv.refl _, fun j ↦ ?_⟩
      fin_cases j <;> simp [TwoStoreInstance.toRealChains, I₁]
    · refine ⟨Equiv.swap 0 1, fun j ↦ ?_⟩
      fin_cases j <;>
        (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₁]); norm_num
  · intro i₁ i₂
    fin_cases i₁ <;> fin_cases i₂
    · refine ⟨I₂.toRealChains 0,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (3, 3) else (1, 1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]); norm_num⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (1, 3) else (3, 1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩,
        ⟨Equiv.swap 0 1, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]); norm_num⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (3, 3) else (1, 1),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]); norm_num⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩⟩
    · refine ⟨I₂.toRealChains 1,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (4, 2) else (0, 2),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (1, 3) else (3, 1),
        ⟨Equiv.swap 0 1, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]); norm_num⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩⟩
    · refine ⟨fun q ↦ if q = 0 then (4, 2) else (0, 2),
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩,
        ⟨Equiv.refl _, fun j ↦ by
          fin_cases j <;>
            (rw [dist_plane_le_iff]; simp [TwoStoreInstance.toRealChains, I₂]) <;> norm_num⟩⟩
    · refine ⟨I₂.toRealChains 2,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩,
        ⟨Equiv.refl _, fun j ↦ by simp [I₂]⟩⟩
  · intro hmem
    rw [twoStoreLanguage, Set.mem_ofPred_eq,
      satisfiableByOne_twoStore_iff_hasTwoColoring (by norm_num) I₂.toRealChains] at hmem
    obtain ⟨b, hb⟩ := hmem
    let b' : Fin 3 → Bool := b
    have hb' : ∀ i j : Fin 3, i ≠ j →
        (TwoStoreGraph.ofRealChains (I₂.radius : ℝ) I₂.toRealChains).adj
          i (boolToFin2 (b' i)) j (boolToFin2 (b' j)) = true ∧
        (TwoStoreGraph.ofRealChains (I₂.radius : ℝ) I₂.toRealChains).adj
          i (boolToFin2 (!b' i)) j (boolToFin2 (!b' j)) = true := hb
    obtain ⟨h01a, h01b⟩ := hb' 0 1 (by decide)
    obtain ⟨h02a, h02b⟩ := hb' 0 2 (by decide)
    obtain ⟨h12a, h12b⟩ := hb' 1 2 (by decide)
    simp only [TwoStoreGraph.ofRealChains, decide_eq_true_eq, TwoStoreInstance.toRealChains,
      dist_plane_le_iff] at h01a h01b h02a h02b h12a h12b
    cases hb0 : b' 0 <;> cases hb1 : b' 1 <;> cases hb2 : b' 2 <;>
      simp only [hb0, hb1, hb2, boolToFin2, Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, I₂, Fin.val_zero, Fin.val_one, Fin.val_two]
        at h01a h01b h02a h02b h12a h12b <;>
      first
      | (norm_num at h01a; done)
      | (norm_num at h01b; done)
      | (norm_num at h02a; done)
      | (norm_num at h02b; done)
      | norm_num at h12a

end PolynomialTimeMembership

end Papers.arxiv_2503_02715
