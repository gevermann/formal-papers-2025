module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chromatic Profile of Directed Odd Cycles (`arxiv-2509.07760`, Section 3)

Formalization of Section 3 and `thm:directed-cycles` from Yisai Xue, *"A directed
Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles"* (`arXiv:2509.07760`),
verified under standard Lean axioms.

## Main declarations

- `aGraph`, `aGraph_def`, `aGraph_adj`, `aGraph_isLoopless`, `aGraph_card`: the extremal
  construction `A_n` obtained by adding a universal source `none` to the balanced complete
  bipartite double orientation.
- `aGraph_orientedCycle_isFree`, `aGraph_chromaticNumber`, `aGraph_minOutDegree`,
  `prop_three_one`: repaired Proposition 3.1 (`\overrightarrow{C}_{2ℓ+1}`-freeness for all `ℓ`,
  `χ(A_n) = 3` for `3 ≤ n`, and `δ⁺(A_n) = (n - 1) / 2` for `1 ≤ n`, matching `⌊n/2⌋` for odd
  `n`).
- `directedCycle_of_two_mul_minOutDegree_ge`, `directedCycle_of_minOutDegree_ge`: Lemma 3.2,
  showing that `δ⁺(D) ≥ (n + ℓ - 2) / 2` (`ℓ ≥ 3`) forces a directed cycle `\overrightarrow{C}_ℓ`.
- `chromaticProfile_directedOddCycle`, `chromaticProfileExact_directedTriangle`: Theorem 1.3
  (`δ⁺_χ(\overrightarrow{C}_{2ℓ+1}, 2) = 1 / 2` for all `ℓ ≥ 1`), plus the unguarded exact
  threshold for `\overrightarrow{C}_3`.

## Source correspondence

- `main.tex` (`arXiv:2509.07760`):
  - Section 1: `chromaticProfile_directedOddCycle`,
    `chromaticProfileExact_directedTriangle`.
  - Section 3 (`\label{sec3}`, Construction `A_n`): `aGraph`, `prop_three_one`,
    `directedCycle_of_minOutDegree_ge`.

## Formalization Notes

See `README.md#formalization-notes`. In `prop:3.1`, `A_n` has `δ⁺(A_n) = (n - 1) / 2` for all
`n ≥ 1` (not `⌊n / 2⌋` for even `n ≥ 2`) and `χ(A_n) = 3` requires `n ≥ 3`; moreover, unguarded
`chromaticProfileExact` exceeds `1 / 2` for `ℓ ≥ 2` on small complete bidirected digraphs, while
the asymptotic profile `chromaticProfile` is `1 / 2` for every `ℓ ≥ 1`.
-/

public section

open Finset Function

namespace Papers.arxiv_2509_07760

/-! ### Construction `A_n` and Proposition 3.1 -/

section ConstructionA

/-- The extremal digraph `A_n` (`cons`), obtained from the balanced complete bipartite double
orientation on `⌊(n - 1) / 2⌋ + ⌊n / 2⌋` vertices by adjoining a source `none` dominating every
other vertex. For `1 ≤ n`, its vertex type has cardinality `n`. -/
def aGraph (n : ℕ) : Digraph (Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))) where
  Adj u v := match u, v with
    | none, some _ => True
    | some (.inl _), some (.inr _) => True
    | some (.inr _), some (.inl _) => True
    | _, _ => False

lemma aGraph_def (n : ℕ) :
    aGraph n =
      ⟨fun u v ↦ match u, v with
        | none, some _ => True
        | some (.inl _), some (.inr _) => True
        | some (.inr _), some (.inl _) => True
        | _, _ => False⟩ := by
  rfl

@[simp, grind =]
theorem aGraph_adj (n : ℕ) (u v : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))) :
    (aGraph n).Adj u v ↔
      match u, v with
      | none, some _ => True
      | some (.inl _), some (.inr _) => True
      | some (.inr _), some (.inl _) => True
      | _, _ => False := by
  rfl

theorem aGraph_adj_none_some (n : ℕ) (x : Fin ((n - 1) / 2) ⊕ Fin (n / 2)) :
    (aGraph n).Adj none (some x) := by
  simp

theorem aGraph_adj_none_right (n : ℕ) (u : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))) :
    ¬ (aGraph n).Adj u none := by
  cases u with
  | none => simp
  | some a => cases a <;> simp

theorem aGraph_adj_some_inl_inr (n : ℕ) (x : Fin ((n - 1) / 2)) (y : Fin (n / 2)) :
    (aGraph n).Adj (some (.inl x)) (some (.inr y)) := by
  simp

theorem aGraph_adj_some_inr_inl (n : ℕ) (y : Fin (n / 2)) (x : Fin ((n - 1) / 2)) :
    (aGraph n).Adj (some (.inr y)) (some (.inl x)) := by
  simp

theorem aGraph_adj_some_inl_inl (n : ℕ) (x₁ x₂ : Fin ((n - 1) / 2)) :
    ¬ (aGraph n).Adj (some (.inl x₁)) (some (.inl x₂)) := by
  simp

theorem aGraph_adj_some_inr_inr (n : ℕ) (y₁ y₂ : Fin (n / 2)) :
    ¬ (aGraph n).Adj (some (.inr y₁)) (some (.inr y₂)) := by
  simp

instance instDecidableRelAGraphAdj (n : ℕ) : DecidableRel (aGraph n).Adj :=
  fun u v ↦ by
    rw [aGraph_adj]
    cases u with
    | none => cases v <;> infer_instance
    | some a =>
      cases a with
      | inl _ =>
        cases v with
        | none => infer_instance
        | some b => cases b <;> infer_instance
      | inr _ =>
        cases v with
        | none => infer_instance
        | some b => cases b <;> infer_instance

/-- For `1 ≤ n`, the vertex type of `aGraph n` has cardinality `n`. -/
theorem aGraph_card {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))) = n := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

/-- `aGraph n` is loopless for all `n`. -/
theorem aGraph_isLoopless (n : ℕ) : (aGraph n).IsLoopless := by
  intro u hu
  rw [aGraph_adj] at hu
  cases u with
  | none => exact hu
  | some a => cases a <;> exact hu

private def aPartSide {n : ℕ} (x : Fin ((n - 1) / 2) ⊕ Fin (n / 2)) : Bool :=
  Sum.elim (fun _ ↦ false) (fun _ ↦ true) x

private lemma aPartSide_ne_of_adj {n : ℕ} {a b : Fin ((n - 1) / 2) ⊕ Fin (n / 2)}
    (hadj : (aGraph n).Adj (some a) (some b)) : aPartSide b = !aPartSide a := by
  rw [aGraph_adj] at hadj
  cases a <;> cases b <;> simp [aPartSide] at hadj ⊢

private lemma bool_iter_not_two_mul_add_one (b : Bool) (ℓ : ℕ) :
    Nat.iterate not (2 * ℓ + 1) b = !b := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [show 2 * (ℓ + 1) + 1 = 2 + (2 * ℓ + 1) by omega,
      Function.iterate_add_apply, ih]
    simp

/-- `aGraph n` contains no directed odd cycle `\overrightarrow{C}_{2ℓ+1}` (for any `ℓ`, in
particular every `1 ≤ ℓ`). -/
theorem aGraph_orientedCycle_isFree (n ℓ : ℕ) :
    (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)).IsFree (aGraph n) := by
  rintro ⟨f⟩
  have hne_none : ∀ i : ZMod (2 * ℓ + 1), f i ≠ none := by
    intro i hi
    have hcyc : (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)).Adj (i - 1) i := by
      rw [Digraph.orientedCycle_adj]
      exact .inl ⟨by ring, rfl⟩
    have hadj := f.map_adj hcyc
    rw [hi] at hadj
    exact aGraph_adj_none_right n (f (i - 1)) hadj
  have hstep : ∀ k : ℕ, ∃ a : Fin ((n - 1) / 2) ⊕ Fin (n / 2),
      f (k : ZMod (2 * ℓ + 1)) = some a := fun k ↦
    Option.ne_none_iff_exists'.mp (hne_none _)
  let s : ℕ → Bool := fun k ↦ (f (k : ZMod (2 * ℓ + 1))).elim false aPartSide
  have hs_step : ∀ k : ℕ, s (k + 1) = !(s k) := by
    intro k
    have hcyc : (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)).Adj
        (k : ZMod (2 * ℓ + 1)) ((k + 1 : ℕ) : ZMod (2 * ℓ + 1)) := by
      rw [Digraph.orientedCycle_adj]
      exact .inl ⟨by push_cast; ring, rfl⟩
    have hadj := f.map_adj hcyc
    obtain ⟨a, ha⟩ := hstep k
    obtain ⟨b, hb⟩ := hstep (k + 1)
    dsimp only [s]
    rw [ha, hb] at hadj ⊢
    simpa [Option.elim_some] using aPartSide_ne_of_adj hadj
  have hs_iter : ∀ k : ℕ, s k = Nat.iterate not k (s 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs_step, ih, Function.iterate_succ_apply']
  have hwrap : s (2 * ℓ + 1) = s 0 := by
    dsimp only [s]
    have hzero : ((2 * ℓ + 1 : ℕ) : ZMod (2 * ℓ + 1)) = 0 := ZMod.natCast_self _
    rw [hzero, Nat.cast_zero]
  have hodd := hs_iter (2 * ℓ + 1)
  rw [bool_iter_not_two_mul_add_one, hwrap] at hodd
  cases hs0 : s 0 <;> simp [hs0] at hodd

/-- `aGraph n` has 3-colorable underlying simple graph for every `n`. -/
theorem aGraph_colorable_three (n : ℕ) : (aGraph n).toSimpleGraphInclusive.Colorable 3 := by
  let c : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) → Fin 3
    | none => 0
    | some (.inl _) => 1
    | some (.inr _) => 2
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
  rcases huv with ⟨_, hadj | hadj⟩ <;>
    · rw [aGraph_adj] at hadj
      cases u with
      | none =>
        cases v with
        | none => exact absurd hadj id
        | some b => cases b <;> simp [c]
      | some a =>
        cases a with
        | inl _ =>
          cases v with
          | none => first | exact absurd hadj id | simp [c]
          | some b => cases b <;> first | exact absurd hadj id | simp [c]
        | inr _ =>
          cases v with
          | none => first | exact absurd hadj id | simp [c]
          | some b => cases b <;> first | exact absurd hadj id | simp [c]

/-- For `3 ≤ n`, `aGraph n` is not 2-colorable since it contains a triangle. -/
theorem aGraph_not_colorable_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ (aGraph n).toSimpleGraphInclusive.Colorable 2 := by
  intro hcol
  let v : Fin 3 → Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2))
    | 0 => none
    | 1 => some (.inl ⟨0, by omega⟩)
    | 2 => some (.inr ⟨0, by omega⟩)
  have hpair : Pairwise fun i j ↦ (aGraph n).toSimpleGraphInclusive.Adj (v i) (v j) := by
    intro i j hij
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hle := hcol.card_le_of_pairwise_adj v hpair
  simp only [Nat.card_fin] at hle
  omega

/-- For `3 ≤ n`, `χ(aGraph n) = 3`. -/
theorem aGraph_chromaticNumber {n : ℕ} (hn : 3 ≤ n) :
    (aGraph n).toSimpleGraphInclusive.chromaticNumber = 3 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨aGraph_colorable_three n, aGraph_not_colorable_two hn⟩

/-- Out-degree of the source `none` in `aGraph n`. -/
theorem aGraph_outDegree_none (n : ℕ) : (aGraph n).outDegree none = (n - 1) / 2 + n / 2 := by
  rw [Digraph.outDegree_eq_ncard]
  let f : Fin ((n - 1) / 2) ⊕ Fin (n / 2) → Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) := some
  have hset : (aGraph n).outNeighborSet none = f '' Set.univ := by
    ext v
    rw [Digraph.mem_outNeighborSet_iff, Set.image_univ, Set.mem_range]
    cases v with
    | none => simp [f]
    | some a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ trivial⟩
  have hinj : Injective f := fun _ _ h ↦ Option.some.inj h
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Out-degree of a left-part vertex `some (.inl x)` in `aGraph n`. -/
theorem aGraph_outDegree_some_inl (n : ℕ) (x : Fin ((n - 1) / 2)) :
    (aGraph n).outDegree (some (.inl x)) = n / 2 := by
  rw [Digraph.outDegree_eq_ncard]
  let f : Fin (n / 2) → Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) := fun y ↦ some (.inr y)
  have hset : (aGraph n).outNeighborSet (some (.inl x)) = f '' Set.univ := by
    ext v
    rw [Digraph.mem_outNeighborSet_iff, Set.image_univ, Set.mem_range]
    cases v with
    | none => simp [f]
    | some a =>
      cases a with
      | inl x' => simp [f]
      | inr y => exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ trivial⟩
  have hinj : Injective f := fun _ _ h ↦ Sum.inr.inj (Option.some.inj h)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Out-degree of a right-part vertex `some (.inr y)` in `aGraph n`. -/
theorem aGraph_outDegree_some_inr (n : ℕ) (y : Fin (n / 2)) :
    (aGraph n).outDegree (some (.inr y)) = (n - 1) / 2 := by
  rw [Digraph.outDegree_eq_ncard]
  let f : Fin ((n - 1) / 2) → Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) := fun x ↦ some (.inl x)
  have hset : (aGraph n).outNeighborSet (some (.inr y)) = f '' Set.univ := by
    ext v
    rw [Digraph.mem_outNeighborSet_iff, Set.image_univ, Set.mem_range]
    cases v with
    | none => simp [f]
    | some a =>
      cases a with
      | inl x => exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ trivial⟩
      | inr y' => simp [f]
  have hinj : Injective f := fun _ _ h ↦ Sum.inl.inj (Option.some.inj h)
  rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Exact minimum out-degree of `aGraph n` for `1 ≤ n`: `δ⁺(A_n) = (n - 1) / 2`. -/
theorem aGraph_minOutDegree {n : ℕ} (hn : 1 ≤ n) :
    (aGraph n).minOutDegree = (n - 1) / 2 := by
  refine le_antisymm ?_ ?_
  · by_cases hn2 : 2 ≤ n
    · have hle := (aGraph n).minOutDegree_le (some (.inr ⟨0, by omega⟩))
      rwa [aGraph_outDegree_some_inr] at hle
    · have hn1 : n = 1 := by omega
      subst hn1
      have hle := (aGraph 1).minOutDegree_le none
      rw [aGraph_outDegree_none] at hle
      simpa using hle
  · rw [Digraph.le_minOutDegree_iff]
    intro v
    cases v with
    | none =>
      rw [aGraph_outDegree_none]
      omega
    | some a =>
      cases a with
      | inl x =>
        rw [aGraph_outDegree_some_inl]
        omega
      | inr y =>
        rw [aGraph_outDegree_some_inr]

/-- For odd `n`, `δ⁺(A_n) = n / 2`. -/
theorem aGraph_minOutDegree_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (aGraph n).minOutDegree = n / 2 := by
  rw [aGraph_minOutDegree hn]
  obtain ⟨m, rfl⟩ := hodd
  omega

/-- Repaired Proposition 3.1 (`prop:3.1`): for `3 ≤ n` and every `ℓ`, `aGraph n` is
`\overrightarrow{C}_{2ℓ+1}`-free, has `χ(A_n) = 3`, and has `δ⁺(A_n) = (n - 1) / 2`. -/
theorem prop_three_one {n : ℕ} (hn : 3 ≤ n) (ℓ : ℕ) :
    (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)).IsFree (aGraph n) ∧
      (aGraph n).toSimpleGraphInclusive.chromaticNumber = 3 ∧
      (aGraph n).minOutDegree = (n - 1) / 2 :=
  ⟨aGraph_orientedCycle_isFree n ℓ, aGraph_chromaticNumber hn,
    aGraph_minOutDegree (by omega)⟩

end ConstructionA

/-! ### Lemma 3.2: Minimum Out-Degree Upper Bound for Directed Cycles -/

section DirectedCycleUpperBound

private lemma exists_directedPath_in_subset {V : Type*} {D : Digraph V} [DecidableRel D.Adj]
    (hloop : D.IsLoopless) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) (k : ℕ)
    (hdeg : ∀ v ∈ S, k ≤ (S.filter (D.Adj v)).card) :
    ∀ m ≤ k, ∃ p : Fin (m + 1) → V,
      p 0 = v₀ ∧ (∀ i, p i ∈ S) ∧ Function.Injective p ∧
        ∀ i : Fin m, D.Adj (p i.castSucc) (p i.succ) := by
  classical
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun _ ↦ v₀, rfl, fun _ ↦ hv₀, fun i j _ ↦ by ext; omega, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨p, hp0, hpS, hpinj, hpadj⟩ := ih (Nat.le_of_succ_le hm)
    let w : V := p (Fin.last m)
    have hwS : w ∈ S := hpS (Fin.last m)
    have hcard_adj : k ≤ (S.filter (D.Adj w)).card := hdeg w hwS
    let visited : Finset V := Finset.univ.image p
    have hw_vis : w ∈ visited := Finset.mem_image_of_mem p (Finset.mem_univ (Fin.last m))
    have hw_not_adj : w ∉ S.filter (D.Adj w) := by
      simp only [Finset.mem_filter]
      exact fun ⟨_, hww⟩ ↦ hloop.not_adj_self w hww
    have hnot_sub : ¬ S.filter (D.Adj w) ⊆ visited := by
      intro hsub
      have hsub' : S.filter (D.Adj w) ⊆ visited.erase w := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzw ↦ hw_not_adj (hzw ▸ hz), hsub hz⟩
      have hle := Finset.card_le_card hsub'
      rw [Finset.card_erase_of_mem hw_vis, Finset.card_image_of_injective _ hpinj,
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨z, hz_adj, hz_nvis⟩ := Finset.not_subset.mp hnot_sub
    have hzS : z ∈ S := (Finset.mem_filter.mp hz_adj).1
    have hwz : D.Adj w z := (Finset.mem_filter.mp hz_adj).2
    have hz_ne : ∀ i : Fin (m + 1), p i ≠ z := fun i hi ↦
      hz_nvis (hi ▸ Finset.mem_image_of_mem p (Finset.mem_univ i))
    let p' : Fin (m + 2) → V := Fin.snoc (α := fun _ ↦ V) p z
    refine ⟨p', ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := by ext; simp
      dsimp only [p']
      rw [h0, Fin.snoc_castSucc, hp0]
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [p', Fin.snoc_last] using hzS
      · simpa only [p', Fin.snoc_castSucc] using hpS j
    · intro i j hij
      revert hij
      refine Fin.lastCases (fun j h ↦ ?_) (fun i' j h ↦ ?_) i j
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h ↦ ?_) j h
        dsimp only [p'] at h
        rw [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hz_ne j')
      · refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_) j h
        · dsimp only [p'] at h
          rw [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h (hz_ne i')
        · dsimp only [p'] at h
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hpinj h)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hcast : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
        have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        dsimp only [p']
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last]
        exact hwz
      · have hcast : (j.castSucc).castSucc = Fin.castSucc j.castSucc := rfl
        have hsucc : (j.castSucc).succ = Fin.castSucc j.succ := by ext; simp
        dsimp only [p']
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hpadj j

private lemma directedCycle_of_two_mul_minOutDegree_ge_succ3 {V : Type*} [Fintype V]
    {D : Digraph V} {r : ℕ} (hloop : D.IsLoopless)
    (hdeg : Fintype.card V + (r + 3) ≤ 2 * D.minOutDegree + 2) :
    (Digraph.orientedCycle (r + 3) (fun _ ↦ true)).ContainsCopy D := by
  classical
  have hpos_d : 0 < D.minOutDegree := by omega
  have hne : Nonempty V := by
    by_contra hem
    have hempty : IsEmpty V := not_nonempty_iff.mp hem
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr hempty, Nat.sInf_empty] at hpos_d
    omega
  obtain ⟨u, hu_in⟩ := @exists_minOutDegree_le_inDegree V _ hne D
  have hu_out : D.minOutDegree ≤ D.outDegree u := D.minOutDegree_le u
  let Nplus : Finset V := Finset.univ.filter (D.Adj u)
  let Nminus : Finset V := Finset.univ.filter (fun x ↦ D.Adj x u)
  have hcard_plus : Nplus.card = D.outDegree u := (D.outDegree_eq_card_filter u).symm
  have hcard_minus : Nminus.card = D.inDegree u := (D.inDegree_eq_card_filter u).symm
  have hcard_inter : 1 ≤ (Nplus ∩ Nminus).card := by
    have hcu := Finset.card_union_add_card_inter Nplus Nminus
    have hunion : (Nplus ∪ Nminus).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard_inter
  have hv₀_plus : D.Adj u v₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv₀).1).2
  have hv₀_minus : v₀ ∈ Nminus := (Finset.mem_inter.mp hv₀).2
  have hu_not_minus : u ∉ Nminus := fun hu ↦
    hloop.not_adj_self u (Finset.mem_filter.mp hu).2
  have hNminus_deg : ∀ v ∈ Nminus, r + 1 ≤ (Nminus.filter (D.Adj v)).card := by
    intro v _
    have hv_out : D.minOutDegree ≤ (Finset.univ.filter (D.Adj v)).card := by
      rw [← D.outDegree_eq_card_filter v]
      exact D.minOutDegree_le v
    have hsub : Finset.univ.filter (D.Adj v) ⊆
        (Nminus.filter (D.Adj v)) ∪ (Finset.univ \ Nminus) := by
      intro w hw
      by_cases hwN : w ∈ Nminus
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hwN, (Finset.mem_filter.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwN⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Nminus), Finset.card_univ] at hle
    have hNle : Nminus.card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨p, hp0, hpS, hpinj, hpadj⟩ :=
    exists_directedPath_in_subset hloop hv₀_minus (r + 1) hNminus_deg (r + 1) le_rfl
  let q : ZMod (r + 3) → V := fun x ↦
    if hx : x.val = 0 then u else p ⟨x.val - 1, by have := x.val_lt; omega⟩
  have hq_zero : ∀ x : ZMod (r + 3), x.val = 0 → q x = u := fun x hx ↦ by
    dsimp only [q]
    split_ifs
    rfl
  have hq_pos : ∀ (x : ZMod (r + 3)) (hx : x.val ≠ 0),
      q x = p ⟨x.val - 1, by have := x.val_lt; omega⟩ := fun x hx ↦ by
    dsimp only [q]
    split_ifs with h
    · exact absurd h hx
    · rfl
  refine ⟨⟨⟨q, fun {x y} hxy ↦ ?_⟩, ?_⟩⟩
  · rw [Digraph.orientedCycle_adj] at hxy
    rcases hxy with ⟨rfl, _⟩ | ⟨_, hfalse⟩
    · have hxlt : x.val < r + 3 := x.val_lt
      have h1val : (1 : ZMod (r + 3)).val = 1 :=
        ZMod.val_one_eq_one_mod (r + 3) ▸ Nat.mod_eq_of_lt (by omega)
      have hx1val : (x + 1).val = (x.val + 1) % (r + 3) := by
        rw [ZMod.val_add, h1val]
      by_cases hx0 : x.val = 0
      · have hsucc_val : (x + 1).val = 1 := by
          rw [hx1val, hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hq_zero x hx0, hq_pos (x + 1) (by omega)]
        have hzero_fin : (⟨(x + 1).val - 1, by
            have := (x + 1).val_lt; omega⟩ : Fin (r + 1 + 1)) = 0 := by
          ext
          change (x + 1).val - 1 = 0
          omega
        rw [hzero_fin, hp0]
        exact hv₀_plus
      · by_cases hxlast : x.val + 1 = r + 3
        · have hsucc_val : (x + 1).val = 0 := by
            rw [hx1val, hxlast, Nat.mod_self]
          rw [hq_pos x hx0, hq_zero (x + 1) hsucc_val]
          exact (Finset.mem_filter.mp (hpS _)).2
        · have hsucc_val : (x + 1).val = x.val + 1 := by
            rw [hx1val, Nat.mod_eq_of_lt (by omega)]
          rw [hq_pos x hx0, hq_pos (x + 1) (by omega)]
          let idx : Fin (r + 1) := ⟨x.val - 1, by omega⟩
          have hcast : idx.castSucc = ⟨x.val - 1, by omega⟩ := rfl
          have hsucc : idx.succ = ⟨(x + 1).val - 1, by
              have := (x + 1).val_lt; omega⟩ := by
            ext
            change (x.val - 1) + 1 = (x + 1).val - 1
            omega
          rw [← hcast, ← hsucc]
          exact hpadj idx
    · exact absurd hfalse (by decide)
  · intro x y hxy
    change q x = q y at hxy
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact ZMod.val_injective (r + 3) (hx0.trans hy0.symm)
    · have hmem : q y ∈ Nminus := by
        rw [hq_pos y hy0]
        exact hpS _
      rw [hq_zero x hx0] at hxy
      exact absurd (hxy ▸ hmem) hu_not_minus
    · have hmem : q x ∈ Nminus := by
        rw [hq_pos x hx0]
        exact hpS _
      rw [hq_zero y hy0] at hxy
      exact absurd (hxy.symm ▸ hmem) hu_not_minus
    · rw [hq_pos x hx0, hq_pos y hy0] at hxy
      have hfin := Fin.val_eq_of_eq (hpinj hxy)
      dsimp only at hfin
      exact ZMod.val_injective (r + 3) (by omega)

/-- Natural-number formulation of Lemma 3.2 (`thm:directed-odd-cycle-upper-bdd`): for `3 ≤ ℓ`,
if `D` is loopless on `V` and `|V| + ℓ ≤ 2 * δ⁺(D) + 2`, then `D` contains `\overrightarrow{C}_ℓ`.
-/
theorem directedCycle_of_two_mul_minOutDegree_ge {V : Type*} [Fintype V] {D : Digraph V}
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hloop : D.IsLoopless)
    (hdeg : Fintype.card V + ℓ ≤ 2 * D.minOutDegree + 2) :
    (Digraph.orientedCycle ℓ (fun _ ↦ true)).ContainsCopy D := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 3 := ⟨ℓ - 3, by omega⟩
  exact directedCycle_of_two_mul_minOutDegree_ge_succ3 hloop hdeg

/-- Lemma 3.2 (`thm:directed-odd-cycle-upper-bdd`): let `ℓ ≥ 3` and let `D` be a finite loopless
digraph. If `δ⁺(D) ≥ (|V| + ℓ - 2) / 2`, then `D` contains `\overrightarrow{C}_ℓ`. -/
theorem directedCycle_of_minOutDegree_ge {V : Type*} [Fintype V] {D : Digraph V} {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hloop : D.IsLoopless)
    (hdeg : ((Fintype.card V : ℝ) + (ℓ : ℝ) - 2) / 2 ≤ (D.minOutDegree : ℝ)) :
    (Digraph.orientedCycle ℓ (fun _ ↦ true)).ContainsCopy D := by
  have hreal : (Fintype.card V : ℝ) + (ℓ : ℝ) ≤ 2 * (D.minOutDegree : ℝ) + 2 := by linarith
  have hnat : Fintype.card V + ℓ ≤ 2 * D.minOutDegree + 2 := by exact_mod_cast hreal
  exact directedCycle_of_two_mul_minOutDegree_ge hℓ hloop hnat

end DirectedCycleUpperBound

/-! ### Theorem 1.3: Chromatic Profile of Directed Odd Cycles -/

section ChromaticProfileDirectedOddCycles

/-- Any density `d > 1 / 2` is asymptotically 2-chromatically admissible for
`\overrightarrow{C}_{2ℓ+1}` (`1 ≤ ℓ`). -/
theorem isDirChromaticAdmissible_directedOddCycle_of_gt_half {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {d : ℝ}
    (hd : 1 / 2 < d) :
    IsDirChromaticAdmissible (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 d := by
  rw [isDirChromaticAdmissible_iff]
  have hgap : 0 < 2 * d - 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (ℓ : ℝ) - 1) / (2 * d - 1))
  refine ⟨max N₀ 1, fun n D hn hloop hfree hdeg ↦ ?_⟩
  have hn_ge : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_real : (2 * (ℓ : ℝ) - 1) / (2 * d - 1) < (n : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr hn_ge)
  have hmul : 2 * (ℓ : ℝ) - 1 < (2 * d - 1) * (n : ℝ) := by
    have hmul' := (div_lt_iff₀ hgap).mp hn_real
    linarith
  have hmin : ((Fintype.card (Fin n) : ℝ) + ((2 * ℓ + 1 : ℕ) : ℝ) - 2) / 2 ≤
      (D.minOutDegree : ℝ) := by
    rw [Fintype.card_fin]
    push_cast
    linarith
  exact False.elim (hfree (directedCycle_of_minOutDegree_ge (by omega) hloop hmin))

/-- No density `d < 1 / 2` is asymptotically 2-chromatically admissible for
`\overrightarrow{C}_{2ℓ+1}`, witnessed by `A_{2m+1}`. -/
theorem not_isDirChromaticAdmissible_directedOddCycle_of_lt_half (ℓ : ℕ) {d : ℝ}
    (hd : d < 1 / 2) :
    ¬ IsDirChromaticAdmissible (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 d := by
  rw [isDirChromaticAdmissible_iff]
  rintro ⟨N₀, hN₀⟩
  have hgap : 0 < 1 - 2 * d := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (d / (1 - 2 * d))
  let m : ℕ := max M (max N₀ 1)
  let n : ℕ := 2 * m + 1
  have hm_ge_M : M ≤ m := le_max_left _ _
  have hm_ge_N₀ : N₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm_ge_1 : 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm_real : d / (1 - 2 * d) < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr hm_ge_M)
  have hdmul : d < (1 - 2 * d) * (m : ℝ) := by
    have hdmul' := (div_lt_iff₀ hgap).mp hm_real
    linarith
  have hn_N₀ : N₀ ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  let e : Option (Fin ((n - 1) / 2) ⊕ Fin (n / 2)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (aGraph_card (by omega))
  let D : Digraph (Fin n) := (aGraph n).mapEquiv e
  let φ : (aGraph n).Iso D := (aGraph n).isoMapEquiv e
  have hD_loop : D.IsLoopless := φ.isLoopless_iff.mp (aGraph_isLoopless n)
  have hD_free : (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)).IsFree D := fun hc ↦
    aGraph_orientedCycle_isFree n ℓ (φ.containsCopy_iff_right.mpr hc)
  have hD_min : (aGraph n).minOutDegree ≤ D.minOutDegree := by
    rw [Digraph.le_minOutDegree_iff]
    intro v
    have hdeg_eq := φ.outDegree_eq (e.symm v)
    have hφ : φ (e.symm v) = v := e.apply_symm_apply v
    rw [hφ] at hdeg_eq
    rw [hdeg_eq]
    exact (aGraph n).minOutDegree_le _
  have hD_deg : d * (n : ℝ) ≤ (D.minOutDegree : ℝ) := by
    have hmin_eq : (aGraph n).minOutDegree = m := by
      rw [aGraph_minOutDegree (by omega)]
      omega
    have hcast : (m : ℝ) ≤ (D.minOutDegree : ℝ) := by
      exact_mod_cast (hmin_eq ▸ hD_min)
    have hdn : d * (n : ℝ) ≤ (m : ℝ) := by
      have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by
        dsimp [n]; push_cast; ring
      rw [hn_cast]
      linarith
    exact hdn.trans hcast
  have hD_col := hN₀ n D hn_N₀ hD_loop hD_free hD_deg
  have hG_iso : (aGraph n).toSimpleGraphInclusive ≃g D.toSimpleGraphInclusive :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] }
  exact aGraph_not_colorable_two hn3 ((SimpleGraph.colorable_congr hG_iso).mpr hD_col)

/-- Theorem 1.3 (`thm:directed-cycles`): for every `ℓ ≥ 1`, the asymptotic 2-coloring chromatic
profile of the directed odd cycle `\overrightarrow{C}_{2ℓ+1}` is `1 / 2`. -/
theorem chromaticProfile_directedOddCycle {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    chromaticProfile (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 = 1 / 2 := by
  rw [chromaticProfile_def]
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    let d : ℝ := (1 / 2 + sInf {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissible (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 d}) / 2
    have hd_gt : 1 / 2 < d := by dsimp [d]; linarith
    have hd_lt : d < sInf {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissible (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 d} := by
      dsimp [d]; linarith
    have hd_mem : d ∈ {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissible (Digraph.orientedCycle (2 * ℓ + 1) (fun _ ↦ true)) 2 d} :=
      ⟨by linarith, isDirChromaticAdmissible_directedOddCycle_of_gt_half hℓ hd_gt⟩
    have hle := csInf_le (bddBelow_chromaticProfileSet _ _) hd_mem
    linarith
  · refine le_csInf (nonempty_chromaticProfileSet _ _) fun d ⟨_, hd⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    exact not_isDirChromaticAdmissible_directedOddCycle_of_lt_half ℓ hlt hd

/-- For the directed triangle `\overrightarrow{C}_3` (`ℓ = 1`), every density `d > 1 / 2` is
already unguardedly 2-chromatically admissible for all `n`. -/
theorem isDirChromaticAdmissibleExact_directedTriangle_of_gt_half {d : ℝ} (hd : 1 / 2 < d) :
    IsDirChromaticAdmissibleExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 d := by
  rw [isDirChromaticAdmissibleExact_def]
  intro n D hloop hfree hdeg
  rcases n with _ | m
  · exact SimpleGraph.Colorable.of_isEmpty 2
  · have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hhalf_lt : ((m + 1 : ℕ) : ℝ) / 2 < d * ((m + 1 : ℕ) : ℝ) := by
      nlinarith
    have hlt_min : ((m + 1 : ℕ) : ℝ) / 2 < (D.minOutDegree : ℝ) := hhalf_lt.trans_le hdeg
    have hnat_lt : m + 1 < 2 * D.minOutDegree := by
      by_contra hle
      have hcast : ((2 * D.minOutDegree : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (not_lt.mp hle)
      push_cast at hlt_min hcast
      linarith
    have hmin_bound : ((Fintype.card (Fin (m + 1)) : ℝ) + (3 : ℝ) - 2) / 2 ≤
        (D.minOutDegree : ℝ) := by
      rw [Fintype.card_fin]
      have hnat_le : m + 1 + 1 ≤ 2 * D.minOutDegree := hnat_lt
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * (D.minOutDegree : ℝ) := by
        exact_mod_cast hnat_le
      linarith
    exact False.elim (hfree (directedCycle_of_minOutDegree_ge (by omega) hloop hmin_bound))

/-- Exact unguarded chromatic profile for `\overrightarrow{C}_3` (`ℓ = 1`):
`δ⁺_χ(\overrightarrow{C}_3, 2) = 1 / 2` holds without any `N₀` guard. -/
theorem chromaticProfileExact_directedTriangle :
    chromaticProfileExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [chromaticProfileExact_def]
    by_contra hlt
    push Not at hlt
    let d : ℝ := (1 / 2 + sInf {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissibleExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 d}) / 2
    have hd_gt : 1 / 2 < d := by dsimp [d]; linarith
    have hd_lt : d < sInf {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissibleExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 d} := by
      dsimp [d]; linarith
    have hd_mem : d ∈ {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissibleExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 d} :=
      ⟨by linarith, isDirChromaticAdmissibleExact_directedTriangle_of_gt_half hd_gt⟩
    have hbdd : BddBelow {d : ℝ | 0 ≤ d ∧
        IsDirChromaticAdmissibleExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 d} :=
      ⟨0, fun _ h ↦ h.1⟩
    have hle := csInf_le hbdd hd_mem
    linarith
  · calc
      (1 / 2 : ℝ) = chromaticProfile (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 :=
        (chromaticProfile_directedOddCycle (ℓ := 1) le_rfl).symm
      _ ≤ chromaticProfileExact (Digraph.orientedCycle 3 (fun _ ↦ true)) 2 :=
        chromaticProfile_le_chromaticProfileExact _ _

end ChromaticProfileDirectedOddCycles

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity for `aGraph 5`: 5 vertices, loopless, `\overrightarrow{C}_3`-free,
`χ(A_5) = 3`, and `δ⁺(A_5) = 2`. -/
theorem directedOddCycles_nonvacuity_aGraph_five :
    Fintype.card (Option (Fin ((5 - 1) / 2) ⊕ Fin (5 / 2))) = 5 ∧
      (aGraph 5).IsLoopless ∧
      (Digraph.orientedCycle 3 (fun _ ↦ true)).IsFree (aGraph 5) ∧
      (aGraph 5).toSimpleGraphInclusive.chromaticNumber = 3 ∧
      (aGraph 5).minOutDegree = 2 :=
  ⟨aGraph_card (by omega), aGraph_isLoopless 5,
    aGraph_orientedCycle_isFree 5 1,
    aGraph_chromaticNumber (by omega),
    by simpa using aGraph_minOutDegree (n := 5) (by omega)⟩

/-- Boundary witnesses for `aGraph 2` and `aGraph 4`, confirming why `prop_three_one` requires
`3 ≤ n` for `χ = 3` and `(n - 1) / 2` (rather than `n / 2`) for `δ⁺` on even `n`. -/
theorem directedOddCycles_nonvacuity_even_aGraph :
    (aGraph 2).minOutDegree = 0 ∧
      (aGraph 2).toSimpleGraphInclusive.Colorable 2 ∧
      (aGraph 4).minOutDegree = 1 := by
  refine ⟨by simpa using aGraph_minOutDegree (n := 2) (by omega), ?_,
    by simpa using aGraph_minOutDegree (n := 4) (by omega)⟩
  let c : Option (Fin ((2 - 1) / 2) ⊕ Fin (2 / 2)) → Fin 2
    | none => 0
    | some _ => 1
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
  rcases huv with ⟨_, hadj | hadj⟩ <;>
    · rw [aGraph_adj] at hadj
      cases u with
      | none =>
        cases v with
        | none => exact absurd hadj id
        | some b => simp [c]
      | some a =>
        rcases a with x | y
        · exact x.elim0
        · cases v with
          | none => simp [c]
          | some b =>
            rcases b with x' | y'
            · exact x'.elim0
            · exact absurd hadj id

/-- Concrete witness for Lemma 3.2 (`directedCycle_of_minOutDegree_ge`) on
`(⊤ : Digraph (Fin 3)).loopless`. -/
theorem directedOddCycles_nonvacuity_complete_three :
    ((⊤ : Digraph (Fin 3)).loopless).IsLoopless ∧
      ((⊤ : Digraph (Fin 3)).loopless).minOutDegree = 2 ∧
      (Digraph.orientedCycle 3 (fun _ ↦ true)).ContainsCopy ((⊤ : Digraph (Fin 3)).loopless) := by
  let K : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  have hloop : K.IsLoopless := fun i hi ↦ by
    dsimp only [K] at hi
    rw [Digraph.loopless_adj] at hi
    exact hi.2 rfl
  have hdeg : ∀ v : Fin 3, K.outDegree v = 2 := fun v ↦ by
    rw [Digraph.outDegree_eq_ncard]
    have hset : K.outNeighborSet v = ({v} : Set (Fin 3))ᶜ := by
      ext w
      rw [Digraph.mem_outNeighborSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      simp [K, Digraph.loopless_adj, eq_comm]
    have hs : (({v} : Set (Fin 3))ᶜ) =
        ((Finset.univ.erase v : Finset (Fin 3)) : Set (Fin 3)) := by
      ext w; simp
    rw [hset, hs, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hmin : K.minOutDegree = 2 := by
    refine le_antisymm ?_ ?_
    · have h := K.minOutDegree_le 0
      rwa [hdeg 0] at h
    · rw [Digraph.le_minOutDegree_iff]
      intro v
      rw [hdeg v]
  have hcopy : (Digraph.orientedCycle 3 (fun _ ↦ true)).ContainsCopy K :=
    directedCycle_of_minOutDegree_ge (ℓ := 3) le_rfl hloop
      (by rw [Fintype.card_fin, hmin]; norm_num)
  exact ⟨hloop, hmin, hcopy⟩

end Witnesses

end Papers.arxiv_2509_07760
