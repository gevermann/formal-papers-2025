module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A combinatorial proof of the
   trace Cayley-Hamilton theorem", arXiv:2511.06689, https://arxiv.org/abs/2511.06689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06689.CharpolyAndWalks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Complete Analysis of the Trace Cayley-Hamilton Identities for Two-by-Two Matrices

This module formalizes the complete combinatorial analysis of a general `2 × 2` matrix
`twoByTwoMatrix a b c d` over a commutative ring or semiring `K` under standard Lean axioms:

- `twoByTwoMatrix`, entrywise API, and `trace_twoByTwoMatrix`.
- Exact classification of `linearSubdigraphsOfLength (Fin 2)` for lengths `1` and `2`, signed
  weight sums $\ell_1 = -(a + d)$ and $\ell_2 = ad - bc$, characteristic polynomial coefficients,
  and determinant.
- Explicit bijection `closedWalkEquivFun`, closed-walk counts $2^k$ ($2, 4, 8$ for $k = 1, 2, 3$),
  explicit walk weights for lengths $1, 2, 3$, and $c_1, c_2, c_3$.
- Explicit trace Cayley-Hamilton identities for $r = 1, 2, 3$ and a non-diagonal integer witness.
-/

public section

open scoped Finset
open PaperLib

namespace Papers.arxiv_2511_06689

/-! ### General `2 × 2` Matrix -/

/-- The general `2 × 2` matrix with entries `a, b` in row `0` and `c, d` in row `1`. -/
def twoByTwoMatrix {K : Type*} (a b c d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Definitional expansion of `twoByTwoMatrix`. -/
theorem twoByTwoMatrix_def {K : Type*} (a b c d : K) :
    twoByTwoMatrix a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl

/-- The `(0, 0)` entry of `twoByTwoMatrix a b c d` is `a`. -/
@[simp, grind =] theorem twoByTwoMatrix_apply_00 {K : Type*} (a b c d : K) :
    twoByTwoMatrix a b c d 0 0 = a := by rfl

/-- The `(0, 1)` entry of `twoByTwoMatrix a b c d` is `b`. -/
@[simp, grind =] theorem twoByTwoMatrix_apply_01 {K : Type*} (a b c d : K) :
    twoByTwoMatrix a b c d 0 1 = b := by rfl

/-- The `(1, 0)` entry of `twoByTwoMatrix a b c d` is `c`. -/
@[simp, grind =] theorem twoByTwoMatrix_apply_10 {K : Type*} (a b c d : K) :
    twoByTwoMatrix a b c d 1 0 = c := by rfl

/-- The `(1, 1)` entry of `twoByTwoMatrix a b c d` is `d`. -/
@[simp, grind =] theorem twoByTwoMatrix_apply_11 {K : Type*} (a b c d : K) :
    twoByTwoMatrix a b c d 1 1 = d := by rfl

/-- The trace of `twoByTwoMatrix a b c d` is `a + d`. -/
theorem trace_twoByTwoMatrix {K : Type*} [AddCommMonoid K] (a b c d : K) :
    (twoByTwoMatrix a b c d).trace = a + d := by simp [Matrix.trace, Fin.sum_univ_two]

/-! ### Linear Subdigraphs of Lengths 1 and 2 on `Fin 2` -/

private def swapFin2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma isCycle_swapFin2 : swapFin2.IsCycle :=
  Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1)

private def twoCycleFin2 : Equiv.Perm.ConcreteCycle (Fin 2) :=
  .ofIsCycle swapFin2 isCycle_swapFin2

private lemma concreteCycle_fin2_cases (b : Equiv.Perm.ConcreteCycle (Fin 2)) :
    b = .singleton 0 ∨ b = .singleton 1 ∨ b = twoCycleFin2 := by
  cases b with
  | singleton x => fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
  | ofIsCycle σ hσ =>
    have hcard : #σ.support = 2 := le_antisymm
      (by simpa using Finset.card_le_univ σ.support) hσ.two_le_card_support
    have hsupp : σ.support = Finset.univ :=
      Finset.eq_univ_of_card σ.support (by simpa using hcard)
    have h0 : σ 0 ≠ 0 := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ 0)
    have h1 : σ 1 ≠ 1 := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ 1)
    have hσ0 : σ 0 = 1 :=
      Fin.ext (by have := (σ 0).2; have : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h); omega)
    have hσ1 : σ 1 = 0 :=
      Fin.ext (by have := (σ 1).2; have : (σ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext h); omega)
    have hσ_eq : σ = swapFin2 := by ext x; fin_cases x <;> simp [hσ0, hσ1, swapFin2]
    subst hσ_eq; exact Or.inr (Or.inr rfl)

private lemma cycleLength_twoCycleFin2 : cycleLength twoCycleFin2 = 2 := by
  rw [twoCycleFin2, cycleLength_ofIsCycle, swapFin2,
    Equiv.Perm.card_support_swap (by decide : (0 : Fin 2) ≠ 1)]

private lemma cycleWeight_twoCycleFin2 {K : Type*} [CommSemiring K]
    (A : Matrix (Fin 2) (Fin 2) K) : cycleWeight A twoCycleFin2 = A 0 1 * A 1 0 := by
  rw [twoCycleFin2, cycleWeight_ofIsCycle, swapFin2,
    Equiv.Perm.support_swap (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp

private lemma singleton_zero_ne_one :
    Equiv.Perm.ConcreteCycle.singleton (0 : Fin 2) ≠ .singleton 1 := by
  intro h
  have hmem : (0 : Fin 2) ∈ (Equiv.Perm.ConcreteCycle.singleton (0 : Fin 2)).support := by
    rw [Equiv.Perm.ConcreteCycle.support_def, Finset.mem_singleton]
  rw [h, Equiv.Perm.ConcreteCycle.support_def, Finset.mem_singleton] at hmem
  exact absurd hmem (by decide)

private lemma erase_eq_empty_of_length_eq {γ : LinearSubdigraph (Fin 2)}
    {b : Equiv.Perm.ConcreteCycle (Fin 2)} (hb : b ∈ γ.cycles)
    (hlen : γ.length = cycleLength b) : γ.cycles = {b} := by
  have h0 : (γ.erase b).length = 0 := by rw [LinearSubdigraph.length_erase hb, hlen, Nat.sub_self]
  have he : γ.erase b = LinearSubdigraph.empty := by
    simpa [linearSubdigraphsOfLength_zero] using mem_linearSubdigraphsOfLength_iff.mpr h0
  have hec := congrArg LinearSubdigraph.cycles he
  rw [LinearSubdigraph.cycles_erase, LinearSubdigraph.cycles_empty] at hec
  rw [← Finset.insert_erase hb, hec]; rfl

/-- The linear subdigraph of length `1` consisting of the single self-loop at vertex `v`. -/
def lsdSelfLoop (v : Fin 2) : LinearSubdigraph (Fin 2) :=
  ⟨{Equiv.Perm.ConcreteCycle.singleton v},
    by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _⟩

/-- The cycle set of `lsdSelfLoop v` is `{ConcreteCycle.singleton v}`. -/
@[simp] theorem cycles_lsdSelfLoop (v : Fin 2) :
    (lsdSelfLoop v).cycles = {Equiv.Perm.ConcreteCycle.singleton v} := by rfl

/-- The cycle count of `lsdSelfLoop v` is `1`. -/
@[simp] theorem cycleCount_lsdSelfLoop (v : Fin 2) : (lsdSelfLoop v).cycleCount = 1 := by
  rw [LinearSubdigraph.cycleCount_def, cycles_lsdSelfLoop, Finset.card_singleton]

/-- The length of `lsdSelfLoop v` is `1`. -/
@[simp] theorem length_lsdSelfLoop (v : Fin 2) : (lsdSelfLoop v).length = 1 := by
  rw [LinearSubdigraph.length_eq_sum_cycleLength, cycles_lsdSelfLoop, Finset.sum_singleton,
    cycleLength_singleton]

/-- The weight of `lsdSelfLoop v` in `A` is the diagonal entry `A v v`. -/
@[simp] theorem weight_lsdSelfLoop {K : Type*} [CommSemiring K] (A : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 2) : (lsdSelfLoop v).weight A = A v v := by
  rw [LinearSubdigraph.weight_def, cycles_lsdSelfLoop, Finset.prod_singleton,
    cycleWeight_singleton]

/-- The two single self-loop linear subdigraphs at `0` and `1` are distinct. -/
theorem lsdSelfLoop_zero_ne_one : lsdSelfLoop 0 ≠ lsdSelfLoop 1 := fun h ↦
  singleton_zero_ne_one <| by
    have hcyc := congrArg LinearSubdigraph.cycles h
    rwa [cycles_lsdSelfLoop, cycles_lsdSelfLoop, Finset.singleton_inj] at hcyc

/-- The linear subdigraph of length `2` consisting of two disjoint self-loops at `0` and `1`. -/
def lsdTwoSelfLoops : LinearSubdigraph (Fin 2) :=
  ⟨{Equiv.Perm.ConcreteCycle.singleton 0, Equiv.Perm.ConcreteCycle.singleton 1}, by
    intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb₁ hb₂
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [Function.onFun, Equiv.Perm.ConcreteCycle.support_def]; decide)⟩

/-- The cycle set of `lsdTwoSelfLoops`. -/
@[simp] theorem cycles_lsdTwoSelfLoops :
    lsdTwoSelfLoops.cycles =
      {Equiv.Perm.ConcreteCycle.singleton 0, Equiv.Perm.ConcreteCycle.singleton 1} := by rfl

/-- The cycle count of `lsdTwoSelfLoops` is `2`. -/
@[simp] theorem cycleCount_lsdTwoSelfLoops : lsdTwoSelfLoops.cycleCount = 2 := by
  rw [LinearSubdigraph.cycleCount_def, cycles_lsdTwoSelfLoops,
    Finset.card_pair singleton_zero_ne_one]

/-- The length of `lsdTwoSelfLoops` is `2`. -/
@[simp] theorem length_lsdTwoSelfLoops : lsdTwoSelfLoops.length = 2 := by
  rw [LinearSubdigraph.length_eq_sum_cycleLength, cycles_lsdTwoSelfLoops,
    Finset.sum_pair singleton_zero_ne_one, cycleLength_singleton, cycleLength_singleton]

/-- The weight of `lsdTwoSelfLoops` in `A` is `A 0 0 * A 1 1`. -/
@[simp] theorem weight_lsdTwoSelfLoops {K : Type*} [CommSemiring K]
    (A : Matrix (Fin 2) (Fin 2) K) : lsdTwoSelfLoops.weight A = A 0 0 * A 1 1 := by
  rw [LinearSubdigraph.weight_def, cycles_lsdTwoSelfLoops,
    Finset.prod_pair singleton_zero_ne_one, cycleWeight_singleton, cycleWeight_singleton]

/-- The linear subdigraph of length `2` consisting of the single directed `2`-cycle on `Fin 2`. -/
def lsdTwoCycle : LinearSubdigraph (Fin 2) :=
  ⟨{twoCycleFin2}, by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _⟩

/-- The cycle count of `lsdTwoCycle` is `1`. -/
@[simp] theorem cycleCount_lsdTwoCycle : lsdTwoCycle.cycleCount = 1 := by
  rw [LinearSubdigraph.cycleCount_def]; exact Finset.card_singleton twoCycleFin2

/-- The length of `lsdTwoCycle` is `2`. -/
@[simp] theorem length_lsdTwoCycle : lsdTwoCycle.length = 2 := by
  rw [LinearSubdigraph.length_eq_sum_cycleLength]
  change ∑ b ∈ ({twoCycleFin2} : Finset _), cycleLength b = 2
  rw [Finset.sum_singleton, cycleLength_twoCycleFin2]

/-- The weight of `lsdTwoCycle` in `A` is `A 0 1 * A 1 0`. -/
@[simp] theorem weight_lsdTwoCycle {K : Type*} [CommSemiring K] (A : Matrix (Fin 2) (Fin 2) K) :
    lsdTwoCycle.weight A = A 0 1 * A 1 0 := by
  rw [LinearSubdigraph.weight_def]
  change ∏ b ∈ ({twoCycleFin2} : Finset _), cycleWeight A b = A 0 1 * A 1 0
  rw [Finset.prod_singleton, cycleWeight_twoCycleFin2]

/-- The two linear subdigraphs of length `2` (`lsdTwoSelfLoops` and `lsdTwoCycle`) are
distinct. -/
theorem lsdTwoSelfLoops_ne_lsdTwoCycle : lsdTwoSelfLoops ≠ lsdTwoCycle := fun h ↦ by
  have hcnt := congrArg LinearSubdigraph.cycleCount h
  rw [cycleCount_lsdTwoSelfLoops, cycleCount_lsdTwoCycle] at hcnt
  omega

/-- The linear subdigraphs of length `1` on `Fin 2` are precisely `lsdSelfLoop 0` and
`lsdSelfLoop 1`. -/
theorem linearSubdigraphsOfLength_fin2_one :
    linearSubdigraphsOfLength (Fin 2) 1 = {lsdSelfLoop 0, lsdSelfLoop 1} := by
  ext γ
  simp only [mem_linearSubdigraphsOfLength_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hlen ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hne : γ.cycles.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    have := γ.length_eq_sum_cycleLength; rw [h, Finset.sum_empty, hlen] at this; omega
  obtain ⟨b, hb⟩ := hne
  have hble : cycleLength b ≤ 1 := by
    have hsub := Finset.single_le_sum (f := cycleLength) (fun _ _ ↦ Nat.zero_le _) hb
    rwa [← LinearSubdigraph.length_eq_sum_cycleLength, hlen] at hsub
  have hblen : cycleLength b = 1 := le_antisymm hble (one_le_cycleLength b)
  have hcyc := erase_eq_empty_of_length_eq hb (hlen.trans hblen.symm)
  rcases concreteCycle_fin2_cases b with rfl | rfl | rfl
  · exact Or.inl (LinearSubdigraph.ext hcyc)
  · exact Or.inr (LinearSubdigraph.ext hcyc)
  · rw [cycleLength_twoCycleFin2] at hblen; omega

/-- There are exactly `2` linear subdigraphs of length `1` on `Fin 2`. -/
theorem card_linearSubdigraphsOfLength_fin2_one :
    #(linearSubdigraphsOfLength (Fin 2) 1) = 2 := by
  rw [linearSubdigraphsOfLength_fin2_one, Finset.card_pair lsdSelfLoop_zero_ne_one]

/-- The signed weight sum of length `1` for `twoByTwoMatrix a b c d` is `-(a + d)`. -/
theorem lsdSignedWeightSum_twoByTwoMatrix_one {K : Type*} [CommRing K] (a b c d : K) :
    lsdSignedWeightSum (twoByTwoMatrix a b c d) 1 = -(a + d) := by
  rw [lsdSignedWeightSum_def, linearSubdigraphsOfLength_fin2_one,
    Finset.sum_pair lsdSelfLoop_zero_ne_one]; simp; ring

/-- The degree-`1` coefficient of the characteristic polynomial of `twoByTwoMatrix a b c d` is
`-(a + d)`. -/
theorem charpoly_coeff_one_twoByTwoMatrix {K : Type*} [CommRing K] (a b c d : K) :
    (twoByTwoMatrix a b c d).charpoly.coeff 1 = -(a + d) := by
  have h := coeff_charpoly_sub_eq_lsdSignedWeightSum (twoByTwoMatrix a b c d)
    (by decide : 1 ≤ Fintype.card (Fin 2))
  simpa [Fintype.card_fin, lsdSignedWeightSum_twoByTwoMatrix_one] using h

/-- The linear subdigraphs of length `2` on `Fin 2` are precisely `lsdTwoSelfLoops` and
`lsdTwoCycle`. -/
theorem linearSubdigraphsOfLength_fin2_two :
    linearSubdigraphsOfLength (Fin 2) 2 = {lsdTwoSelfLoops, lsdTwoCycle} := by
  ext γ
  simp only [mem_linearSubdigraphsOfLength_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hlen ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_cases htwo : twoCycleFin2 ∈ γ.cycles
  · exact Or.inr (LinearSubdigraph.ext
      (erase_eq_empty_of_length_eq htwo (hlen.trans cycleLength_twoCycleFin2.symm)))
  · refine Or.inl (LinearSubdigraph.ext (Finset.eq_of_subset_of_card_le ?_ ?_))
    · intro b hb
      rcases concreteCycle_fin2_cases b with rfl | rfl | rfl <;>
        [simp; simp; exact absurd hb htwo]
    · have hsum : γ.length = #γ.cycles := by
        rw [LinearSubdigraph.length_eq_sum_cycleLength, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rcases concreteCycle_fin2_cases b with rfl | rfl | rfl <;>
          [exact cycleLength_singleton 0; exact cycleLength_singleton 1; exact absurd hb htwo]
      rw [cycles_lsdTwoSelfLoops, Finset.card_pair singleton_zero_ne_one, ← hsum, hlen]

/-- There are exactly `2` linear subdigraphs of length `2` on `Fin 2`. -/
theorem card_linearSubdigraphsOfLength_fin2_two :
    #(linearSubdigraphsOfLength (Fin 2) 2) = 2 := by
  rw [linearSubdigraphsOfLength_fin2_two, Finset.card_pair lsdTwoSelfLoops_ne_lsdTwoCycle]

/-- The signed weight sum of length `2` for `twoByTwoMatrix a b c d` is `a * d - b * c`. -/
theorem lsdSignedWeightSum_twoByTwoMatrix_two {K : Type*} [CommRing K] (a b c d : K) :
    lsdSignedWeightSum (twoByTwoMatrix a b c d) 2 = a * d - b * c := by
  rw [lsdSignedWeightSum_def, linearSubdigraphsOfLength_fin2_two,
    Finset.sum_pair lsdTwoSelfLoops_ne_lsdTwoCycle]; simp; ring

/-- The constant term of the characteristic polynomial of `twoByTwoMatrix a b c d` is
`a * d - b * c`. -/
theorem charpoly_coeff_zero_twoByTwoMatrix {K : Type*} [CommRing K] (a b c d : K) :
    (twoByTwoMatrix a b c d).charpoly.coeff 0 = a * d - b * c := by
  have h := coeff_charpoly_sub_eq_lsdSignedWeightSum (twoByTwoMatrix a b c d)
    (by decide : 2 ≤ Fintype.card (Fin 2))
  simpa [Fintype.card_fin, lsdSignedWeightSum_twoByTwoMatrix_two] using h

/-- The determinant of `twoByTwoMatrix a b c d` is `a * d - b * c`. -/
theorem det_twoByTwoMatrix {K : Type*} [CommRing K] (a b c d : K) :
    (twoByTwoMatrix a b c d).det = a * d - b * c := by
  rw [det_eq_sum_linearSubdigraph]
  have hfilt :
      Finset.univ.filter (fun γ : LinearSubdigraph (Fin 2) ↦ γ.vertices = Finset.univ) =
        linearSubdigraphsOfLength (Fin 2) 2 := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_linearSubdigraphsOfLength_iff,
      LinearSubdigraph.length_def]
    exact ⟨fun h ↦ by rw [h, Finset.card_univ, Fintype.card_fin],
      fun h ↦ Finset.eq_univ_of_card γ.vertices (by simpa [Fintype.card_fin] using h)⟩
  rw [hfilt, linearSubdigraphsOfLength_fin2_two, Finset.sum_pair lsdTwoSelfLoops_ne_lsdTwoCycle]
  simp [Fintype.card_fin]; ring

/-- The signed weight sum of length `3` for `twoByTwoMatrix a b c d` vanishes. -/
theorem lsdSignedWeightSum_twoByTwoMatrix_three {K : Type*} [CommRing K] (a b c d : K) :
    lsdSignedWeightSum (twoByTwoMatrix a b c d) 3 = 0 :=
  lsdSignedWeightSum_eq_zero_of_card_lt (twoByTwoMatrix a b c d)
    (by decide : Fintype.card (Fin 2) < 3)

/-! ### Closed Walks of Lengths 1, 2, 3 on `Fin 2` -/

/-- For `1 ≤ k`, closed walks of length `k` on `V` are in bijection with `Fin k → V` via
recording the first `k` vertices. -/
def closedWalkEquivFun (V : Type*) {k : ℕ} (hk : 1 ≤ k) : ClosedWalk V k ≃ (Fin k → V) where
  toFun c t := c.vertices t.castSucc
  invFun f :=
    ⟨Walk.mk (fun t ↦ if h : t.1 < k then f ⟨t.1, h⟩ else f ⟨0, hk⟩), by
      rw [Walk.start_mk, Walk.finish_mk, Fin.val_zero, Fin.val_last]
      split_ifs with h1 h2 <;> [omega; rfl; exact False.elim (h1 hk); rfl]⟩
  left_inv c := by
    ext t
    change (if h : t.1 < k then c.vertices ⟨t.1, Nat.lt_succ_of_lt h⟩ else c.vertices 0) =
      c.vertices t
    split_ifs with ht
    · rfl
    · have htk := t.2
      rw [show t = Fin.last k by rw [Fin.ext_iff, Fin.val_last]; omega, ← c.vertices_zero_eq_last]
  right_inv f := by
    ext t
    change (if h : (t.castSucc).1 < k then f ⟨(t.castSucc).1, h⟩ else f ⟨0, hk⟩) = f t
    split_ifs with ht <;> [rfl; exact False.elim (ht t.2)]

/-- There are `(Fintype.card V) ^ k` closed walks of length `k` on `V` whenever `1 ≤ k`. -/
theorem card_closedWalk (V : Type*) [Fintype V] [DecidableEq V] {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (ClosedWalk V k) = (Fintype.card V) ^ k := by
  rw [Fintype.card_congr (closedWalkEquivFun V hk), Fintype.card_fun, Fintype.card_fin]

/-- There are `2 ^ k` closed walks of length `k` on `Fin 2` whenever `1 ≤ k`. -/
theorem card_closedWalk_fin2 (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (ClosedWalk (Fin 2) k) = 2 ^ k := by
  rw [card_closedWalk (Fin 2) hk, Fintype.card_fin]

/-- There are `2` closed walks of length `1` on `Fin 2`. -/
theorem card_closedWalk_fin2_one : Fintype.card (ClosedWalk (Fin 2) 1) = 2 := by
  simpa using card_closedWalk_fin2 1 (by decide)

/-- There are `4` closed walks of length `2` on `Fin 2`. -/
theorem card_closedWalk_fin2_two : Fintype.card (ClosedWalk (Fin 2) 2) = 4 := by
  simpa using card_closedWalk_fin2 2 (by decide)

/-- There are `8` closed walks of length `3` on `Fin 2`. -/
theorem card_closedWalk_fin2_three : Fintype.card (ClosedWalk (Fin 2) 3) = 8 := by
  simpa using card_closedWalk_fin2 3 (by decide)

/-- Construct the closed walk of length `1` on `Fin 2` starting and ending at `x₀`. -/
def closedWalk1 (x₀ : Fin 2) : ClosedWalk (Fin 2) 1 := ⟨Walk.mk (fun _ ↦ x₀), by rfl⟩

/-- The weight of `closedWalk1 x₀` in `A` is `A x₀ x₀`. -/
theorem weight_closedWalk1 {K : Type*} [CommSemiring K] (A : Matrix (Fin 2) (Fin 2) K)
    (x₀ : Fin 2) : (closedWalk1 x₀).weight A = A x₀ x₀ := by
  rw [ClosedWalk.weight_def, Walk.weight_def, Fin.prod_univ_one]; rfl

/-- Construct the closed walk of length `2` on `Fin 2` visiting `x₀, x₁, x₀`. -/
def closedWalk2 (x₀ x₁ : Fin 2) : ClosedWalk (Fin 2) 2 :=
  ⟨Walk.mk (fun t ↦ match t with | 0 => x₀ | 1 => x₁ | 2 => x₀), by rfl⟩

/-- The weight of `closedWalk2 x₀ x₁` in `A` is `A x₀ x₁ * A x₁ x₀`. -/
theorem weight_closedWalk2 {K : Type*} [CommSemiring K] (A : Matrix (Fin 2) (Fin 2) K)
    (x₀ x₁ : Fin 2) : (closedWalk2 x₀ x₁).weight A = A x₀ x₁ * A x₁ x₀ := by
  rw [ClosedWalk.weight_def, Walk.weight_def, Fin.prod_univ_two]; rfl

/-- Construct the closed walk of length `3` on `Fin 2` visiting `x₀, x₁, x₂, x₀`. -/
def closedWalk3 (x₀ x₁ x₂ : Fin 2) : ClosedWalk (Fin 2) 3 :=
  ⟨Walk.mk (fun t ↦ match t with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₀), by rfl⟩

/-- The weight of `closedWalk3 x₀ x₁ x₂` in `A` is `A x₀ x₁ * (A x₁ x₂ * A x₂ x₀)`. -/
theorem weight_closedWalk3 {K : Type*} [CommSemiring K] (A : Matrix (Fin 2) (Fin 2) K)
    (x₀ x₁ x₂ : Fin 2) :
    (closedWalk3 x₀ x₁ x₂).weight A = A x₀ x₁ * (A x₁ x₂ * A x₂ x₀) := by
  rw [ClosedWalk.weight_def, Walk.weight_def, Fin.prod_univ_three, mul_assoc]; rfl

/-- Every closed walk of length `3` on `Fin 2` is of the form `closedWalk3 x₀ x₁ x₂`. -/
theorem eq_closedWalk3 (c : ClosedWalk (Fin 2) 3) :
    c = closedWalk3 (c.vertices 0) (c.vertices 1) (c.vertices 2) := by
  apply ClosedWalk.ext; intro t
  fin_cases t <;> first | rfl | exact c.vertices_zero_eq_last.symm

/-- Weights of the two closed walks of length `1` on `twoByTwoMatrix a b c d`. -/
theorem closedWalk1_weights {K : Type*} [CommSemiring K] (a b c d : K) :
    (closedWalk1 0).weight (twoByTwoMatrix a b c d) = a ∧
      (closedWalk1 1).weight (twoByTwoMatrix a b c d) = d := by
  simp only [weight_closedWalk1, twoByTwoMatrix_apply_00, twoByTwoMatrix_apply_11, and_self]

/-- Weights of the four closed walks of length `2` on `twoByTwoMatrix a b c d` (two self-loop
walks and two `2`-cycle walks). -/
theorem closedWalk2_weights {K : Type*} [CommSemiring K] (a b c d : K) :
    (closedWalk2 0 0).weight (twoByTwoMatrix a b c d) = a ^ 2 ∧
      (closedWalk2 1 1).weight (twoByTwoMatrix a b c d) = d ^ 2 ∧
      (closedWalk2 0 1).weight (twoByTwoMatrix a b c d) = b * c ∧
      (closedWalk2 1 0).weight (twoByTwoMatrix a b c d) = c * b := by
  simp only [weight_closedWalk2, twoByTwoMatrix_apply_00, twoByTwoMatrix_apply_01,
    twoByTwoMatrix_apply_10, twoByTwoMatrix_apply_11, sq, and_self]

/-- Weights of the `8` closed walks of length `3` on `twoByTwoMatrix a b c d`, grouped into
two all-self-loop walks, three walks combining the `0`-loop with the `2`-cycle, and three walks
combining the `1`-loop with the `2`-cycle. -/
theorem closedWalk3_weights {K : Type*} [CommSemiring K] (a b c d : K) :
    ((closedWalk3 0 0 0).weight (twoByTwoMatrix a b c d) = a ^ 3 ∧
        (closedWalk3 1 1 1).weight (twoByTwoMatrix a b c d) = d ^ 3) ∧
      ((closedWalk3 0 0 1).weight (twoByTwoMatrix a b c d) = a * b * c ∧
        (closedWalk3 0 1 0).weight (twoByTwoMatrix a b c d) = a * b * c ∧
        (closedWalk3 1 0 0).weight (twoByTwoMatrix a b c d) = a * b * c) ∧
      ((closedWalk3 0 1 1).weight (twoByTwoMatrix a b c d) = d * b * c ∧
        (closedWalk3 1 0 1).weight (twoByTwoMatrix a b c d) = d * b * c ∧
        (closedWalk3 1 1 0).weight (twoByTwoMatrix a b c d) = d * b * c) := by
  simp only [weight_closedWalk3, twoByTwoMatrix_apply_00, twoByTwoMatrix_apply_01,
    twoByTwoMatrix_apply_10, twoByTwoMatrix_apply_11]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

/-- The total weight of closed walks of length `1` for `twoByTwoMatrix a b c d` is `a + d`. -/
theorem closedWalkWeightSum_twoByTwoMatrix_one {K : Type*} [CommSemiring K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 1 = a + d := by
  rw [← trace_pow_eq_closedWalkWeightSum, pow_one, trace_twoByTwoMatrix]

/-- The total weight of closed walks of length `2` for `twoByTwoMatrix a b c d` is
`a ^ 2 + d ^ 2 + 2 * (b * c)`. -/
theorem closedWalkWeightSum_twoByTwoMatrix_two {K : Type*} [CommSemiring K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 2 = a ^ 2 + d ^ 2 + 2 * (b * c) := by
  rw [← trace_pow_eq_closedWalkWeightSum, sq, Matrix.trace]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The total weight of closed walks of length `3` for `twoByTwoMatrix a b c d` is
`a ^ 3 + d ^ 3 + 3 * (b * c) * (a + d)`. -/
theorem closedWalkWeightSum_twoByTwoMatrix_three {K : Type*} [CommSemiring K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 3 =
      a ^ 3 + d ^ 3 + 3 * (b * c) * (a + d) := by
  rw [← trace_pow_eq_closedWalkWeightSum, pow_succ, sq, Matrix.trace]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-! ### Trace Cayley-Hamilton Identities for `r = 1, 2, 3` and Concrete Witness -/

/-- Explicit trace Cayley-Hamilton identity at `r = 1`: `c_1 + ℓ_1 = 0`. -/
theorem example_twoByTwo_r_eq_one {K : Type*} [CommRing K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 1 +
      lsdSignedWeightSum (twoByTwoMatrix a b c d) 1 = 0 := by
  rw [closedWalkWeightSum_twoByTwoMatrix_one, lsdSignedWeightSum_twoByTwoMatrix_one]; ring

/-- Explicit trace Cayley-Hamilton identity at `r = 2`: `c_2 + c_1 ℓ_1 + 2 ℓ_2 = 0`. -/
theorem example_twoByTwo_r_eq_two {K : Type*} [CommRing K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 2 +
      closedWalkWeightSum (twoByTwoMatrix a b c d) 1 *
        lsdSignedWeightSum (twoByTwoMatrix a b c d) 1 +
      2 * lsdSignedWeightSum (twoByTwoMatrix a b c d) 2 = 0 := by
  rw [closedWalkWeightSum_twoByTwoMatrix_two, closedWalkWeightSum_twoByTwoMatrix_one,
    lsdSignedWeightSum_twoByTwoMatrix_one, lsdSignedWeightSum_twoByTwoMatrix_two]; ring

/-- Explicit trace Cayley-Hamilton identity at `r = 3`: `c_3 + c_2 ℓ_1 + c_1 ℓ_2 = 0`. -/
theorem example_twoByTwo_r_eq_three {K : Type*} [CommRing K] (a b c d : K) :
    closedWalkWeightSum (twoByTwoMatrix a b c d) 3 +
      closedWalkWeightSum (twoByTwoMatrix a b c d) 2 *
        lsdSignedWeightSum (twoByTwoMatrix a b c d) 1 +
      closedWalkWeightSum (twoByTwoMatrix a b c d) 1 *
        lsdSignedWeightSum (twoByTwoMatrix a b c d) 2 = 0 := by
  rw [closedWalkWeightSum_twoByTwoMatrix_three, closedWalkWeightSum_twoByTwoMatrix_two,
    closedWalkWeightSum_twoByTwoMatrix_one, lsdSignedWeightSum_twoByTwoMatrix_one,
    lsdSignedWeightSum_twoByTwoMatrix_two]; ring

/-- A concrete non-diagonal integer `2 × 2` matrix witness with nonzero determinant. -/
def concreteTwoByTwoMatrix : Matrix (Fin 2) (Fin 2) ℤ := twoByTwoMatrix 1 2 3 4

/-- Definitional expansion of `concreteTwoByTwoMatrix`. -/
theorem concreteTwoByTwoMatrix_def :
    concreteTwoByTwoMatrix = twoByTwoMatrix (1 : ℤ) 2 3 4 := by rfl

/-- Non-vacuity witness verifying nonzero off-diagonal entries, nonzero determinant, and explicit
`ℓ_1, ℓ_2, c_1, c_2, c_3` values on `concreteTwoByTwoMatrix`. -/
theorem concreteTwoByTwoMatrix_witness :
    (concreteTwoByTwoMatrix 0 1 ≠ 0 ∧ concreteTwoByTwoMatrix 1 0 ≠ 0) ∧
      concreteTwoByTwoMatrix.det = -2 ∧
      lsdSignedWeightSum concreteTwoByTwoMatrix 1 = -5 ∧
      lsdSignedWeightSum concreteTwoByTwoMatrix 2 = -2 ∧
      closedWalkWeightSum concreteTwoByTwoMatrix 1 = 5 ∧
      closedWalkWeightSum concreteTwoByTwoMatrix 2 = 29 ∧
      closedWalkWeightSum concreteTwoByTwoMatrix 3 = 155 := by
  simp only [concreteTwoByTwoMatrix_def, twoByTwoMatrix_apply_01, twoByTwoMatrix_apply_10,
    det_twoByTwoMatrix, lsdSignedWeightSum_twoByTwoMatrix_one,
    lsdSignedWeightSum_twoByTwoMatrix_two, closedWalkWeightSum_twoByTwoMatrix_one,
    closedWalkWeightSum_twoByTwoMatrix_two, closedWalkWeightSum_twoByTwoMatrix_three]; decide

end Papers.arxiv_2511_06689
