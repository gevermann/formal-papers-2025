module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_04312.Preliminaries
public import Papers.arxiv_2509_04312.SoficPresentations
public import Papers.arxiv_2509_04312.SymbolicPreliminaries

/-!
# Sofic Subshift Witnesses for $2$-Shadowing, Non-Mixing, and Quasi-Finite Type

This module formalizes the three explicit labeled-graph sofic subshift examples from Section 3 of
Jonathan Meddaugh and Elyssa Stephens, *"Shadowing with small diameter sets of bounded cardinality"*
(`arXiv:2509.04312v1`):

1. **Disjoint-loop sofic subshift (`ex31GraphSubshift`)**: the labeled edge shift on $2$ vertices
   and $4$ self-loops over `Fin 3` (`{0, 1}^\omega \cup {0, 2}^\omega`), proving that it is sofic
   and has forward $2$-shadowing while failing neighborhood $N$-shadowing for every
   $N \in \mathbb{N}$ (and in particular failing standard shadowing).
2. **Non-mixing bridged even-shift witness (`ex35GraphSubshift`)**: the labeled edge shift on $4$
   vertices and $7$ edges over `Fin 5`, proving that it is sofic, contains constant-$3$,
   constant-$0$, and bridge-$2$ sequences, and fails both topological mixing and existence of a
   mixing number.
3. **Even shift (`evenShiftSubshift`) and quasi-finite type overlap of `ex35GraphSubshift`**: the
   $2$-vertex, $3$-edge even shift over `Fin 2`, existence of length-$n$ ($n \ge 3$) mixing bridge
   words containing a `1`, mixing number $5$ (hence topological mixing) for the even shift,
   failure of finite type for `ex35GraphSubshift`, the surjective $1$-block factor projection
   `ex35EvenProj` onto `evenShiftSubshift`, and the quasi-finite type word-overlap property of
   `ex35GraphSubshift` at threshold $5$.

## Main declarations

* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31Src`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31Tgt`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31Ell`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31GraphSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31GraphSubshift_isSofic`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.mem_ex31GraphSubshift_iff`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31GraphSubshift_hasNShadowing_two`,
  `not_hasNeighborhoodNShadowing_ex31GraphSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_hasShadowing_ex31GraphSubshift`: the
  disjoint-loop sofic subshift separating $2$-shadowing from neighborhood $N$-shadowing.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35Src`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35Tgt`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35Ell`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift_isSofic`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift_three_const_mem`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift_zero_const_mem`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift_two_mem`,
  `not_isTopologicallyMixing_ex35GraphSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_hasMixingNumberNat_ex35GraphSubshift`:
  the $4$-vertex, $7$-edge non-mixing sofic subshift.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSrc`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftTgt`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftEll`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift_isSofic`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift_exists_bridge_with_one`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift_isMixingNumberNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift_hasMixingNumberNat`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftSubshift_isTopologicallyMixing`:
  the even shift and its `1`-containing bridge words of length $n \ge 3$.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_isOfFiniteType_ex35GraphSubshift`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35EvenProjFun`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35EvenProj`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35EvenProj_mapsTo`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35EvenProj_surjective`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.mem_ex35GraphSubshift_iff`,
  `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35GraphSubshift_overlap_five`: non-SFT
  proof, even-shift projection, explicit configuration characterization, and quasi-finite type
  overlap at threshold $5$ for `ex35GraphSubshift`.

## Source correspondence

Corresponds to `ShadowingBySmallSetsOfBoundedCardinality.tex`
(`arXiv:2509.04312v1`, Section 3 `\label{sec:NeighborhoodSofic}`), inside namespace
`Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:
* Example 3.1 (`\label{ex:neighborhoodVsnon}`, lines 227–262): `ex31Src`, `ex31Tgt`, `ex31Ell`,
  `ex31GraphSubshift`, `ex31GraphSubshift_isSofic`, `mem_ex31GraphSubshift_iff`,
  `ex31GraphSubshift_hasNShadowing_two`, `not_hasNeighborhoodNShadowing_ex31GraphSubshift`,
  `not_hasShadowing_ex31GraphSubshift`.
* Example 3.4 (`\label{ex:NotMixing}`, lines 309–329): `ex35Src`, `ex35Tgt`, `ex35Ell`,
  `ex35GraphSubshift`, `ex35GraphSubshift_isSofic`, `ex35GraphSubshift_three_const_mem`,
  `ex35GraphSubshift_zero_const_mem`, `ex35GraphSubshift_two_mem`,
  `not_isTopologicallyMixing_ex35GraphSubshift`, `not_hasMixingNumberNat_ex35GraphSubshift`.
* Example 3.6 (lines 339–359): `evenShiftSrc`, `evenShiftTgt`, `evenShiftEll`, `evenShiftSubshift`,
  `evenShiftSubshift_isSofic`, `evenShiftSubshift_exists_bridge_with_one`,
  `evenShiftSubshift_isMixingNumberNat`, `evenShiftSubshift_hasMixingNumberNat`,
  `evenShiftSubshift_isTopologicallyMixing`, `not_isOfFiniteType_ex35GraphSubshift`,
  `ex35EvenProjFun`, `ex35EvenProj`, `ex35EvenProj_mapsTo`, `ex35EvenProj_surjective`,
  `mem_ex35GraphSubshift_iff`, `ex35GraphSubshift_overlap_five`.

## Formalization notes

* In Example 3.6 (lines 352–355), $w'_i$ is a typographical slip for $z'_i$.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_04312.SymbolicDynamics.FullShift

open Function Set _root_.SymbolicDynamics.FullShift

/-! ### 1. Disjoint-loop sofic subshift separating $2$-shadowing from neighborhood $N$-shadowing -/

section DisjointLoopExample

/-- Source-vertex map `Fin 4 → Fin 2` for the $2$-vertex, $4$-loop presentation graph $\mathcal{G}$
with edges `0, 1` looping at vertex `0` and edges `2, 3` looping at vertex `1`. -/
def ex31Src : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem ex31Src_def : ex31Src = ![0, 0, 1, 1] := rfl

@[simp, grind =] theorem ex31Src_zero : ex31Src 0 = 0 := rfl
@[simp, grind =] theorem ex31Src_one : ex31Src 1 = 0 := rfl
@[simp, grind =] theorem ex31Src_two : ex31Src 2 = 1 := rfl
@[simp, grind =] theorem ex31Src_three : ex31Src 3 = 1 := rfl

/-- Target-vertex map `Fin 4 → Fin 2` for the $2$-vertex, $4$-loop presentation graph $\mathcal{G}$
with edges `0, 1` looping at vertex `0` and edges `2, 3` looping at vertex `1`. -/
def ex31Tgt : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem ex31Tgt_def : ex31Tgt = ![0, 0, 1, 1] := rfl

@[simp, grind =] theorem ex31Tgt_zero : ex31Tgt 0 = 0 := rfl
@[simp, grind =] theorem ex31Tgt_one : ex31Tgt 1 = 0 := rfl
@[simp, grind =] theorem ex31Tgt_two : ex31Tgt 2 = 1 := rfl
@[simp, grind =] theorem ex31Tgt_three : ex31Tgt 3 = 1 := rfl

/-- Edge-labeling map `Fin 4 → Fin 3` assigning labels `1, 0` to the self-loops at vertex `0` and
labels `2, 0` to the self-loops at vertex `1`. -/
def ex31Ell : Fin 4 → Fin 3 := ![1, 0, 2, 0]

theorem ex31Ell_def : ex31Ell = ![1, 0, 2, 0] := rfl

@[simp, grind =] theorem ex31Ell_zero : ex31Ell 0 = 1 := rfl
@[simp, grind =] theorem ex31Ell_one : ex31Ell 1 = 0 := rfl
@[simp, grind =] theorem ex31Ell_two : ex31Ell 2 = 2 := rfl
@[simp, grind =] theorem ex31Ell_three : ex31Ell 3 = 0 := rfl

/-- One-sided sofic subshift on `ℕ → Fin 3` presented by `(ex31Src, ex31Tgt, ex31Ell)`. -/
def ex31GraphSubshift : Subshift (Fin 3) ℕ :=
  labeledEdgeShift ex31Src ex31Tgt ex31Ell

theorem ex31GraphSubshift_def :
    ex31GraphSubshift = labeledEdgeShift ex31Src ex31Tgt ex31Ell := rfl

/-- The disjoint-loop subshift `ex31GraphSubshift` is sofic. -/
theorem ex31GraphSubshift_isSofic : ex31GraphSubshift.IsSofic :=
  labeledEdgeShift_isSofic ex31Src ex31Tgt ex31Ell

private lemma ex31Tgt_eq_ex31Src (e : Fin 4) : ex31Tgt e = ex31Src e := by
  fin_cases e <;> rfl

private lemma ex31Src_const_of_edgeShift {ξ : ℕ → Fin 4}
    (hξ : ξ ∈ oneSidedEdgeShift ex31Src ex31Tgt) (i : ℕ) :
    ex31Src (ξ i) = ex31Src (ξ 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← mem_oneSidedEdgeShift_iff.mp hξ i, ex31Tgt_eq_ex31Src, ih]

/-- A configuration `x : ℕ → Fin 3` belongs to `ex31GraphSubshift` if and only if either every
coordinate of `x` lies in `{0, 1}` or every coordinate of `x` lies in `{0, 2}`. -/
@[simp, grind =]
theorem mem_ex31GraphSubshift_iff {x : ℕ → Fin 3} :
    x ∈ ex31GraphSubshift ↔
      (∀ i : ℕ, x i = 0 ∨ x i = 1) ∨ (∀ i : ℕ, x i = 0 ∨ x i = 2) := by
  rw [ex31GraphSubshift_def, mem_labeledEdgeShift_iff]
  refine ⟨fun ⟨ξ, hξ, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hx
    have hconst := ex31Src_const_of_edgeShift hξ
    rcases eq_or_ne (ex31Src (ξ 0)) 0 with h0 | h1
    · refine .inl fun i ↦ ?_
      rw [oneBlockCode_apply]
      have hi := (hconst i).trans h0
      generalize ξ i = e at hi ⊢
      fin_cases e <;> simp_all
    · refine .inr fun i ↦ ?_
      rw [oneBlockCode_apply]
      have hi : ex31Src (ξ i) = 1 := by
        have h0' := hconst i
        generalize ex31Src (ξ 0) = v at h1 h0'
        fin_cases v <;> simp_all
      generalize ξ i = e at hi ⊢
      fin_cases e <;> simp_all
  · rcases h with h01 | h02
    · refine ⟨fun i ↦ if x i = 0 then 1 else 0, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
        funext fun i ↦ ?_⟩
      · split_ifs <;> rfl
      · rw [oneBlockCode_apply]
        rcases h01 i with h | h <;> simp [h]
    · refine ⟨fun i ↦ if x i = 0 then 3 else 2, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
        funext fun i ↦ ?_⟩
      · split_ifs <;> rfl
      · rw [oneBlockCode_apply]
        rcases h02 i with h | h <;> simp [h]

/-- The disjoint-loop sofic subshift `ex31GraphSubshift` has forward $2$-shadowing under the
one-sided cylinder metric. -/
theorem ex31GraphSubshift_hasNShadowing_two :
    @Dynamics.HasNShadowing ex31GraphSubshift
      (Subshift.oneSidedMetricSpace ex31GraphSubshift).toPseudoMetricSpace 2
      (ex31GraphSubshift.restrictShift 1) := by
  let _ : MetricSpace ex31GraphSubshift := (Subshift.oneSidedMetricSpace ex31GraphSubshift)
  let f : ex31GraphSubshift → ex31GraphSubshift := ex31GraphSubshift.restrictShift 1
  rw [Dynamics.hasNShadowing_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(1 / 2 : ℝ) ^ K, by positivity, fun x hx ↦ ?_⟩
  have hstep : ∀ (i k : ℕ), k ≤ K → (x i).1 (1 + k) = (x (i + 1)).1 k := fun i k hk ↦ by
    have hdist : dist (f (x i)) (x (i + 1)) < (1 / 2 : ℝ) ^ K :=
      Dynamics.isDeltaPseudoOrbit_iff.mp hx i
    exact Subshift.oneSidedDist_lt_two_inv_pow_iff.mp hdist k hk
  have htrace : ∀ j ≤ K, ∀ n : ℕ, (x n).1 j = (x (n + j)).1 0 := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro hj n
      calc (x n).1 (j + 1)
          = (x n).1 (1 + j) := congrArg (x n).1 (Nat.add_comm j 1)
        _ = (x (n + 1)).1 j := hstep n j (by omega)
        _ = (x (n + 1 + j)).1 0 := ih (by omega) (n + 1)
        _ = (x (n + (j + 1))).1 0 := congrArg (fun m ↦ (x m).1 0) (by omega)
  let c : ℕ → Fin 3 := fun i ↦ (x i).1 0
  let a : ex31GraphSubshift := ⟨fun i ↦ if c i = 0 then 0 else 1,
    mem_ex31GraphSubshift_iff.mpr (.inl fun i ↦ by split_ifs <;> simp)⟩
  let b : ex31GraphSubshift := ⟨fun i ↦ if c i = 0 then 0 else 2,
    mem_ex31GraphSubshift_iff.mpr (.inr fun i ↦ by split_ifs <;> simp)⟩
  refine ⟨{a, b}, (finite_singleton b).insert a,
    (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]),
    Dynamics.setShadows_iff.mpr fun n ↦ ?_⟩
  rcases mem_ex31GraphSubshift_iff.mp (x n).2 with h01 | h02
  · refine ⟨a, mem_insert a {b},
      lt_of_le_of_lt (Subshift.oneSidedDist_le_two_inv_pow_iff.mpr ?_) hK⟩
    intro j hj
    rw [(Subshift.coe_restrictShift_one_iterate_nat ex31GraphSubshift), shift_apply]
    change (if (x (n + j)).1 0 = 0 then (0 : Fin 3) else 1) = (x n).1 j
    rw [← htrace j (by omega) n]
    rcases h01 j with h | h <;> simp [h]
  · refine ⟨b, mem_insert_of_mem a rfl,
      lt_of_le_of_lt (Subshift.oneSidedDist_le_two_inv_pow_iff.mpr ?_) hK⟩
    intro j hj
    rw [(Subshift.coe_restrictShift_one_iterate_nat ex31GraphSubshift), shift_apply]
    change (if (x (n + j)).1 0 = 0 then (0 : Fin 3) else 2) = (x n).1 j
    rw [← htrace j (by omega) n]
    rcases h02 j with h | h <;> simp [h]

/-- For every $N \in \mathbb{N}$, `ex31GraphSubshift` fails forward neighborhood $N$-shadowing under
the one-sided cylinder metric. -/
theorem not_hasNeighborhoodNShadowing_ex31GraphSubshift (N : ℕ) :
    ¬ @Dynamics.HasNeighborhoodNShadowing ex31GraphSubshift
      (Subshift.oneSidedMetricSpace ex31GraphSubshift).toPseudoMetricSpace N
      (ex31GraphSubshift.restrictShift 1) := by
  let _ : MetricSpace ex31GraphSubshift := (Subshift.oneSidedMetricSpace ex31GraphSubshift)
  let f : ex31GraphSubshift → ex31GraphSubshift := ex31GraphSubshift.restrictShift 1
  intro hshad
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    Dynamics.hasNeighborhoodNShadowing_iff_pairwise_dist.mp hshad (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let x0 : ex31GraphSubshift := ⟨fun k ↦ if k = 0 then 1 else 0,
    mem_ex31GraphSubshift_iff.mpr (.inl fun _ ↦ by split_ifs <;> simp)⟩
  let x1 : ex31GraphSubshift := ⟨fun k ↦ if k = n + 1 then 2 else 0,
    mem_ex31GraphSubshift_iff.mpr (.inr fun _ ↦ by split_ifs <;> simp)⟩
  let x : ℕ → ex31GraphSubshift := fun i ↦ if i = 0 then x0 else f^[i - 1] x1
  have hx : Dynamics.IsDeltaPseudoOrbit f δ x := by
    rw [Dynamics.isDeltaPseudoOrbit_iff]
    intro i
    cases i with
    | zero =>
      have hle : dist (f (x 0)) (x 1) ≤ (1 / 2 : ℝ) ^ n := by
        refine Subshift.oneSidedDist_le_two_inv_pow_iff.mpr fun k hk ↦ ?_
        dsimp only [x, f]
        rw [ite_eq_left rfl, ite_eq_right Nat.one_ne_zero, Function.iterate_zero_apply,
          Subshift.coe_restrictShift, shift_apply]
        dsimp only [x0, x1]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact lt_of_le_of_lt hle hn
    | succ m =>
      have heq : x (m + 2) = f (x (m + 1)) := by
        dsimp only [x]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show m + 2 - 1 = (m + 1 - 1) + 1 by omega, Function.iterate_succ_apply']
      rw [heq, dist_self]
      exact hδ_pos
  obtain ⟨A, _, _, hpair, hA⟩ := hδ_shad x hx
  rw [Dynamics.setShadows_iff] at hA
  obtain ⟨a, haA, ha0⟩ := hA 0
  obtain ⟨y, hyA, hyn⟩ := hA (n + 2)
  have ha_zero : a.1 0 = 1 := by
    have hlt : dist a (x 0) < (1 / 2 : ℝ) ^ 1 := by simpa using ha0
    have h0 := Subshift.oneSidedDist_lt_two_inv_pow_iff.mp hlt 0 (by omega)
    simpa [x, x0] using h0
  have hy_zero : y.1 0 = 1 := by
    have hlt : dist y a < (1 / 2 : ℝ) ^ 1 := by simpa using hpair y hyA a haA
    exact (Subshift.oneSidedDist_lt_two_inv_pow_iff.mp hlt 0 (by omega)).trans ha_zero
  have hy_n2 : y.1 (n + 2) = 2 := by
    have hlt : dist (f^[n + 2] y) (x (n + 2)) < (1 / 2 : ℝ) ^ 1 := by simpa using hyn
    have h0 := Subshift.oneSidedDist_lt_two_inv_pow_iff.mp hlt 0 (by omega)
    rw [(Subshift.coe_restrictShift_one_iterate_nat ex31GraphSubshift), shift_apply,
        Nat.add_zero] at h0
    dsimp only [x, f] at h0
    rw [ite_eq_right (by omega), show n + 2 - 1 = n + 1 by omega,
      (Subshift.coe_restrictShift_one_iterate_nat ex31GraphSubshift), shift_apply, Nat.add_zero]
          at h0
    simpa [x1] using h0
  rcases mem_ex31GraphSubshift_iff.mp y.2 with h01 | h02
  · rcases h01 (n + 2) with h | h <;> rw [hy_n2] at h <;> exact absurd h (by decide)
  · rcases h02 0 with h | h <;> rw [hy_zero] at h <;> exact absurd h (by decide)

/-- The disjoint-loop sofic subshift `ex31GraphSubshift` does not have the standard shadowing
property. -/
theorem not_hasShadowing_ex31GraphSubshift :
    ¬ @Dynamics.HasShadowing ex31GraphSubshift
      (Subshift.oneSidedMetricSpace ex31GraphSubshift).toPseudoMetricSpace
      (ex31GraphSubshift.restrictShift 1) := by
  let _ : MetricSpace ex31GraphSubshift := (Subshift.oneSidedMetricSpace ex31GraphSubshift)
  exact mt Dynamics.hasNeighborhoodNShadowing_one_iff_hasShadowing.mpr
    (not_hasNeighborhoodNShadowing_ex31GraphSubshift 1)

end DisjointLoopExample

/-! ### 2. Four-vertex bridged sofic subshift without mixing -/

section NonMixingSoficExample

/-- Source-vertex map `Fin 7 → Fin 4` for the $4$-vertex, $7$-edge presentation graph
$\mathcal{H}$. -/
def ex35Src : Fin 7 → Fin 4 := ![1, 1, 0, 1, 2, 3, 2]

theorem ex35Src_def : ex35Src = ![1, 1, 0, 1, 2, 3, 2] := rfl

@[simp, grind =] theorem ex35Src_zero : ex35Src 0 = 1 := rfl
@[simp, grind =] theorem ex35Src_one : ex35Src 1 = 1 := rfl
@[simp, grind =] theorem ex35Src_two : ex35Src 2 = 0 := rfl
@[simp, grind =] theorem ex35Src_three : ex35Src 3 = 1 := rfl
@[simp, grind =] theorem ex35Src_four : ex35Src 4 = 2 := rfl
@[simp, grind =] theorem ex35Src_five : ex35Src 5 = 3 := rfl
@[simp, grind =] theorem ex35Src_six : ex35Src 6 = 2 := rfl

/-- Target-vertex map `Fin 7 → Fin 4` for the $4$-vertex, $7$-edge presentation graph
$\mathcal{H}$. -/
def ex35Tgt : Fin 7 → Fin 4 := ![1, 0, 1, 2, 2, 2, 3]

theorem ex35Tgt_def : ex35Tgt = ![1, 0, 1, 2, 2, 2, 3] := rfl

@[simp, grind =] theorem ex35Tgt_zero : ex35Tgt 0 = 1 := rfl
@[simp, grind =] theorem ex35Tgt_one : ex35Tgt 1 = 0 := rfl
@[simp, grind =] theorem ex35Tgt_two : ex35Tgt 2 = 1 := rfl
@[simp, grind =] theorem ex35Tgt_three : ex35Tgt 3 = 2 := rfl
@[simp, grind =] theorem ex35Tgt_four : ex35Tgt 4 = 2 := rfl
@[simp, grind =] theorem ex35Tgt_five : ex35Tgt 5 = 2 := rfl
@[simp, grind =] theorem ex35Tgt_six : ex35Tgt 6 = 3 := rfl

/-- Edge-labeling map `Fin 7 → Fin 5` for the $4$-vertex, $7$-edge presentation graph
$\mathcal{H}$. -/
def ex35Ell : Fin 7 → Fin 5 := ![1, 0, 0, 2, 4, 3, 3]

theorem ex35Ell_def : ex35Ell = ![1, 0, 0, 2, 4, 3, 3] := rfl

@[simp, grind =] theorem ex35Ell_zero : ex35Ell 0 = 1 := rfl
@[simp, grind =] theorem ex35Ell_one : ex35Ell 1 = 0 := rfl
@[simp, grind =] theorem ex35Ell_two : ex35Ell 2 = 0 := rfl
@[simp, grind =] theorem ex35Ell_three : ex35Ell 3 = 2 := rfl
@[simp, grind =] theorem ex35Ell_four : ex35Ell 4 = 4 := rfl
@[simp, grind =] theorem ex35Ell_five : ex35Ell 5 = 3 := rfl
@[simp, grind =] theorem ex35Ell_six : ex35Ell 6 = 3 := rfl

/-- One-sided sofic subshift on `ℕ → Fin 5` presented by `(ex35Src, ex35Tgt, ex35Ell)`. -/
def ex35GraphSubshift : Subshift (Fin 5) ℕ :=
  labeledEdgeShift ex35Src ex35Tgt ex35Ell

theorem ex35GraphSubshift_def :
    ex35GraphSubshift = labeledEdgeShift ex35Src ex35Tgt ex35Ell := rfl

/-- The $4$-vertex, $7$-edge subshift `ex35GraphSubshift` is sofic. -/
theorem ex35GraphSubshift_isSofic : ex35GraphSubshift.IsSofic :=
  labeledEdgeShift_isSofic ex35Src ex35Tgt ex35Ell

/-- The constant-$3$ configuration belongs to `ex35GraphSubshift` via the alternating walk between
vertices `2` and `3`. -/
theorem ex35GraphSubshift_three_const_mem : (fun _ : ℕ ↦ (3 : Fin 5)) ∈ ex35GraphSubshift := by
  rw [ex35GraphSubshift_def, mem_labeledEdgeShift_iff]
  refine ⟨fun n ↦ if n % 2 = 0 then 6 else 5, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
    funext fun n ↦ ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn1 : (n + 1) % 2 = 1 := by omega
      simp [hn, hn1]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp [hn, hn1]
  · rw [oneBlockCode_apply]
    split_ifs <;> rfl

/-- The constant-$0$ configuration belongs to `ex35GraphSubshift` via the alternating walk between
vertices `1` and `0`. -/
theorem ex35GraphSubshift_zero_const_mem : (fun _ : ℕ ↦ (0 : Fin 5)) ∈ ex35GraphSubshift := by
  rw [ex35GraphSubshift_def, mem_labeledEdgeShift_iff]
  refine ⟨fun n ↦ if n % 2 = 0 then 1 else 2, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
    funext fun n ↦ ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn1 : (n + 1) % 2 = 1 := by omega
      simp [hn, hn1]
    · have hn1 : (n + 1) % 2 = 0 := by omega
      simp [hn, hn1]
  · rw [oneBlockCode_apply]
    split_ifs <;> rfl

/-- The bridge configuration `2 4^∞` (`n ↦ if n = 0 then 2 else 4`) belongs to
`ex35GraphSubshift`. -/
theorem ex35GraphSubshift_two_mem :
    (fun n : ℕ ↦ if n = 0 then (2 : Fin 5) else 4) ∈ ex35GraphSubshift := by
  rw [ex35GraphSubshift_def, mem_labeledEdgeShift_iff]
  refine ⟨fun n ↦ if n = 0 then 3 else 4, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
    funext fun n ↦ ?_⟩
  · rw [ite_eq_right (Nat.succ_ne_zero n)]
    split_ifs <;> rfl
  · rw [oneBlockCode_apply]
    split_ifs <;> rfl

private lemma ex35_right_trap_step {e : Fin 7} (h : ex35Src e = 2 ∨ ex35Src e = 3) :
    (ex35Tgt e = 2 ∨ ex35Tgt e = 3) ∧ (ex35Ell e = 3 ∨ ex35Ell e = 4) := by
  fin_cases e <;> simp_all

private lemma ex35_walk_right_of_src {ξ : ℕ → Fin 7}
    (hξ : ξ ∈ oneSidedEdgeShift ex35Src ex35Tgt) {k : ℕ}
    (hk : ex35Src (ξ k) = 2 ∨ ex35Src (ξ k) = 3) :
    ∀ n ≥ k, (ex35Src (ξ n) = 2 ∨ ex35Src (ξ n) = 3) ∧
      (ex35Ell (ξ n) = 3 ∨ ex35Ell (ξ n) = 4) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨hk, (ex35_right_trap_step hk).2⟩
  | succ d ih =>
    have hstep := mem_oneSidedEdgeShift_iff.mp hξ (k + d)
    have hnext : ex35Src (ξ (k + (d + 1))) = 2 ∨ ex35Src (ξ (k + (d + 1))) = 3 := by
      rw [← Nat.add_assoc, ← hstep]
      exact (ex35_right_trap_step ih.1).1
    exact ⟨hnext, (ex35_right_trap_step hnext).2⟩

/-- The sofic subshift `ex35GraphSubshift` is not topologically mixing under the forward shift:
no configuration starting with `3` ever visits `0`. -/
theorem not_isTopologicallyMixing_ex35GraphSubshift :
    ¬ Dynamics.IsTopologicallyMixing (ex35GraphSubshift.restrictShift 1) := by
  intro hmix
  let U : Set ex35GraphSubshift := {x | x.1 0 = 3}
  let V : Set ex35GraphSubshift := {x | x.1 0 = 0}
  have hcont0 : Continuous fun x : ex35GraphSubshift ↦ x.1 0 :=
    (continuous_apply (0 : ℕ)).comp continuous_subtype_val
  have hU : IsOpen U := (isOpen_discrete {(3 : Fin 5)}).preimage hcont0
  have hV : IsOpen V := (isOpen_discrete {(0 : Fin 5)}).preimage hcont0
  have hUne : U.Nonempty := ⟨⟨fun _ ↦ 3, ex35GraphSubshift_three_const_mem⟩, rfl⟩
  have hVne : V.Nonempty := ⟨⟨fun _ ↦ 0, ex35GraphSubshift_zero_const_mem⟩, rfl⟩
  obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff.mp hmix U V hU hUne hV hVne
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN N le_rfl
  change x.1 0 = 3 at hxU
  change ((ex35GraphSubshift.restrictShift 1)^[N] x).1 0 = 0 at hxV
  rw [(Subshift.coe_restrictShift_one_iterate_nat ex35GraphSubshift), shift_apply, Nat.add_zero]
      at hxV
  have hx_mem : x.1 ∈ labeledEdgeShift ex35Src ex35Tgt ex35Ell := by
    rw [← ex35GraphSubshift_def]; exact x.2
  obtain ⟨ξ, hξ, hcode⟩ := mem_labeledEdgeShift_iff.mp hx_mem
  have hξ0 : ex35Ell (ξ 0) = 3 := by
    have h0 := congrFun hcode 0
    rwa [oneBlockCode_apply, hxU] at h0
  have hsrc0 : ex35Src (ξ 0) = 2 ∨ ex35Src (ξ 0) = 3 := by
    generalize ξ 0 = e at hξ0 ⊢
    fin_cases e <;> simp_all
  have hN34 := (ex35_walk_right_of_src hξ hsrc0 N (Nat.zero_le N)).2
  have hξN : ex35Ell (ξ N) = 0 := by
    have hN0 := congrFun hcode N
    rwa [oneBlockCode_apply, hxV] at hN0
  rw [hξN] at hN34
  rcases hN34 with h | h <;> exact absurd h (by decide)

/-- The sofic subshift `ex35GraphSubshift` does not possess a mixing number. -/
theorem not_hasMixingNumberNat_ex35GraphSubshift : ¬ (Subshift.HasMixingNumberNat
    ex35GraphSubshift) :=
  fun h ↦ not_isTopologicallyMixing_ex35GraphSubshift h.isTopologicallyMixing

end NonMixingSoficExample

/-! ### 3. The even shift and `1`-containing bridge words -/

section EvenShift

/-- Source-vertex map `Fin 3 → Fin 2` for the $2$-vertex, $3$-edge presentation of the even shift
(`0 -> 0` labeled `1`, `0 -> 1` labeled `0`, `1 -> 0` labeled `0`). -/
def evenShiftSrc : Fin 3 → Fin 2 := ![0, 0, 1]

theorem evenShiftSrc_def : evenShiftSrc = ![0, 0, 1] := rfl

@[simp, grind =] theorem evenShiftSrc_zero : evenShiftSrc 0 = 0 := rfl
@[simp, grind =] theorem evenShiftSrc_one : evenShiftSrc 1 = 0 := rfl
@[simp, grind =] theorem evenShiftSrc_two : evenShiftSrc 2 = 1 := rfl

/-- Target-vertex map `Fin 3 → Fin 2` for the $2$-vertex, $3$-edge presentation of the even
shift. -/
def evenShiftTgt : Fin 3 → Fin 2 := ![0, 1, 0]

theorem evenShiftTgt_def : evenShiftTgt = ![0, 1, 0] := rfl

@[simp, grind =] theorem evenShiftTgt_zero : evenShiftTgt 0 = 0 := rfl
@[simp, grind =] theorem evenShiftTgt_one : evenShiftTgt 1 = 1 := rfl
@[simp, grind =] theorem evenShiftTgt_two : evenShiftTgt 2 = 0 := rfl

/-- Edge-labeling map `Fin 3 → Fin 2` for the $2$-vertex, $3$-edge presentation of the even
shift. -/
def evenShiftEll : Fin 3 → Fin 2 := ![1, 0, 0]

theorem evenShiftEll_def : evenShiftEll = ![1, 0, 0] := rfl

@[simp, grind =] theorem evenShiftEll_zero : evenShiftEll 0 = 1 := rfl
@[simp, grind =] theorem evenShiftEll_one : evenShiftEll 1 = 0 := rfl
@[simp, grind =] theorem evenShiftEll_two : evenShiftEll 2 = 0 := rfl

/-- The one-sided **even shift** on `ℕ → Fin 2`, presented by
`(evenShiftSrc, evenShiftTgt, evenShiftEll)`. -/
def evenShiftSubshift : Subshift (Fin 2) ℕ :=
  labeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll

theorem evenShiftSubshift_def :
    evenShiftSubshift = labeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll := rfl

/-- The even shift `evenShiftSubshift` is sofic. -/
theorem evenShiftSubshift_isSofic : evenShiftSubshift.IsSofic :=
  labeledEdgeShift_isSofic evenShiftSrc evenShiftTgt evenShiftEll

private def evenStep (q a : Fin 2) : Option (Fin 2) :=
  if a = 1 then
    if q = 0 then some 0 else none
  else
    if q = 0 then some 1 else some 0

private def evenWalk : Fin 2 → List (Fin 2) → Option (Fin 2)
  | q, [] => some q
  | q, a :: w => (evenStep q a).bind fun q' ↦ evenWalk q' w

private lemma evenWalk_append (q : Fin 2) (u v : List (Fin 2)) :
    evenWalk q (u ++ v) = (evenWalk q u).bind fun q' ↦ evenWalk q' v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    dsimp only [List.cons_append, evenWalk]
    cases evenStep q a <;> simp [ih]

private lemma evenStep_src_ell (e : Fin 3) :
    evenStep (evenShiftSrc e) (evenShiftEll e) = some (evenShiftTgt e) := by
  fin_cases e <;> rfl

private def evenEdgeOfStep (q a : Fin 2) : Fin 3 :=
  if a = 1 then 0 else if q = 0 then 1 else 2

private lemma evenEdgeOfStep_spec {q a q' : Fin 2} (h : evenStep q a = some q') :
    evenShiftSrc (evenEdgeOfStep q a) = q ∧
      evenShiftTgt (evenEdgeOfStep q a) = q' ∧
      evenShiftEll (evenEdgeOfStep q a) = a := by
  fin_cases q <;> fin_cases a <;> fin_cases q' <;>
    simp_all [evenStep, evenEdgeOfStep, evenShiftSrc, evenShiftTgt, evenShiftEll]

private def evenTailWalk (q : Fin 2) (n : ℕ) : Fin 3 :=
  if q = 0 then 0 else if n = 0 then 2 else 0

private lemma evenTailWalk_src_zero (q : Fin 2) : evenShiftSrc (evenTailWalk q 0) = q := by
  fin_cases q <;> rfl

private lemma evenTailWalk_valid (q : Fin 2) (n : ℕ) :
    evenShiftTgt (evenTailWalk q n) = evenShiftSrc (evenTailWalk q (n + 1)) := by
  fin_cases q <;> cases n <;> rfl

private def evenExtendWalk : Fin 2 → List (Fin 2) → ℕ → Fin 3
  | q, [], n => evenTailWalk q n
  | q, a :: _, 0 => evenEdgeOfStep q a
  | q, a :: w, n + 1 => evenExtendWalk (evenShiftTgt (evenEdgeOfStep q a)) w n

private lemma evenExtendWalk_spec {q q' : Fin 2} {w : List (Fin 2)}
    (hw : evenWalk q w = some q') :
    evenShiftSrc (evenExtendWalk q w 0) = q ∧
      evenExtendWalk q w ∈ oneSidedEdgeShift evenShiftSrc evenShiftTgt ∧
      prefixWord (oneBlockCode evenShiftEll (evenExtendWalk q w)) w.length = w := by
  induction w generalizing q with
  | nil =>
    exact ⟨evenTailWalk_src_zero q, mem_oneSidedEdgeShift_iff.mpr (evenTailWalk_valid q),
      prefixWord_zero _⟩
  | cons a w ih =>
    dsimp only [evenWalk] at hw
    cases hstep : evenStep q a with
    | none => simp [hstep] at hw
    | some q₁ =>
      simp only [hstep, Option.bind_some] at hw
      obtain ⟨hsrc, htgt, hell⟩ := evenEdgeOfStep_spec hstep
      have ih₁ := ih (htgt.symm ▸ hw)
      refine ⟨hsrc, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_, prefixWord_eq_iff.mpr ⟨rfl, ?_⟩⟩
      · cases n with
        | zero => exact ih₁.1.symm
        | succ m => exact mem_oneSidedEdgeShift_iff.mp ih₁.2.1 m
      · intro i hi
        cases i with
        | zero => exact hell
        | succ j =>
          have hj : j < w.length := Nat.lt_of_succ_lt_succ hi
          exact (prefixWord_eq_iff.mp ih₁.2.2).2 j hj

private lemma evenWalk_prefixWord_of_edgeShift {ζ : ℕ → Fin 3}
    (hζ : ζ ∈ oneSidedEdgeShift evenShiftSrc evenShiftTgt) (m : ℕ) :
    evenWalk (evenShiftSrc (ζ 0)) (prefixWord (oneBlockCode evenShiftEll ζ) m) =
      some (evenShiftSrc (ζ m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixWord_succ, evenWalk_append, ih, Option.bind_some]
    dsimp only [evenWalk, oneBlockCode_apply]
    rw [evenStep_src_ell, Option.bind_some, mem_oneSidedEdgeShift_iff.mp hζ m]

private lemma mem_wordsOfLengthNat_evenShiftSubshift_iff {n : ℕ} {w : List (Fin 2)} :
    w ∈ (Subshift.wordsOfLengthNat evenShiftSubshift) n ↔
      w.length = n ∧ ∃ q₀ q₁ : Fin 2, evenWalk q₀ w = some q₁ := by
  rw [Subshift.mem_wordsOfLengthNat_iff, evenShiftSubshift_def]
  refine ⟨fun ⟨y, hy, hpre⟩ ↦ ?_, fun ⟨hlen, q₀, q₁, hw⟩ ↦ ?_⟩
  · obtain ⟨ζ, hζ, rfl⟩ := mem_labeledEdgeShift_iff.mp hy
    refine ⟨hpre ▸ length_prefixWord _ n, evenShiftSrc (ζ 0), evenShiftSrc (ζ n), ?_⟩
    rw [← hpre]
    exact evenWalk_prefixWord_of_edgeShift hζ n
  · obtain ⟨_, hmem, hpre⟩ := evenExtendWalk_spec hw
    exact ⟨oneBlockCode evenShiftEll (evenExtendWalk q₀ w),
      mem_labeledEdgeShift_iff.mpr ⟨_, hmem, rfl⟩, hlen ▸ hpre⟩

private lemma mem_languageNat_evenShiftSubshift_iff {w : List (Fin 2)} :
    w ∈ (Subshift.languageNat evenShiftSubshift) ↔
      0 < w.length ∧ ∃ q₀ q₁ : Fin 2, evenWalk q₀ w = some q₁ := by
  rw [Subshift.mem_languageNat_iff_length_pos_and_mem,
    mem_wordsOfLengthNat_evenShiftSubshift_iff]
  simp only [true_and]

private lemma fin2_eq_zero_or_one (q : Fin 2) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private lemma evenWalk_replicate_one (k : ℕ) :
    evenWalk 0 (List.replicate k 1) = some 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, evenWalk, evenStep] using ih

private lemma evenWalk_replicate_two_mul_zero (k : ℕ) (q : Fin 2) :
    evenWalk q (List.replicate (2 * k) 0) = some q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (2 * k) 2, List.replicate_add]
    have h2 : evenWalk q (List.replicate 2 0) = some q := by fin_cases q <;> rfl
    rw [evenWalk_append, h2, Option.bind_some]
    exact ih q

/-- For any allowable words `u, v ∈ evenShiftSubshift.languageNat` and every length `n ≥ 3`, there
exists an allowable bridge word `z ∈ evenShiftSubshift.wordsOfLengthNat n` (chosen among
`1^n`, `1^{n-1} 0`, `0 1^{n-1}`, and `0 1^{n-2} 0`) containing at least one `1` such that
`u ++ z ++ v ∈ evenShiftSubshift.languageNat`. -/
theorem evenShiftSubshift_exists_bridge_with_one {u v : List (Fin 2)}
    (hu : u ∈ (Subshift.languageNat evenShiftSubshift)) (hv : v ∈ (Subshift.languageNat
        evenShiftSubshift))
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ z ∈ (Subshift.wordsOfLengthNat evenShiftSubshift) n,
      (∃ (j : ℕ) (hj : j < z.length), z[j] = 1) ∧
        u ++ z ++ v ∈ (Subshift.languageNat evenShiftSubshift) := by
  obtain ⟨hu_pos, qu0, qu1, hwu⟩ := mem_languageNat_evenShiftSubshift_iff.mp hu
  obtain ⟨hv_pos, qv0, qv1, hwv⟩ := mem_languageNat_evenShiftSubshift_iff.mp hv
  suffices hbridge : ∃ z : List (Fin 2), z.length = n ∧ evenWalk qu1 z = some qv0 ∧
      ∃ (j : ℕ) (hj : j < z.length), z[j] = 1 by
    obtain ⟨z, hlen, hwz, j, hj, hzj⟩ := hbridge
    refine ⟨z, mem_wordsOfLengthNat_evenShiftSubshift_iff.mpr ⟨hlen, qu1, qv0, hwz⟩,
      ⟨j, hj, hzj⟩, mem_languageNat_evenShiftSubshift_iff.mpr ⟨?_, qu0, qv1, ?_⟩⟩
    · simp only [List.length_append]; omega
    · rw [evenWalk_append, evenWalk_append, hwu, Option.bind_some, hwz, Option.bind_some, hwv]
  rcases fin2_eq_zero_or_one qu1 with rfl | rfl <;> rcases fin2_eq_zero_or_one qv0 with rfl | rfl
  · refine ⟨List.replicate n 1, List.length_replicate, evenWalk_replicate_one n,
      0, by simp only [List.length_replicate]; omega, by simp⟩
  · refine ⟨List.replicate (n - 1) 1 ++ [0], by simp; omega, ?_,
      0, by simp only [List.length_append, List.length_replicate, List.length_singleton]; omega,
      ?_⟩
    · rw [evenWalk_append, evenWalk_replicate_one]; rfl
    · rw [List.getElem_append_left (by simp; omega)]; simp
  · refine ⟨[0] ++ List.replicate (n - 1) 1, by simp; omega, ?_,
      1, by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega,
      ?_⟩
    · rw [evenWalk_append]; exact evenWalk_replicate_one (n - 1)
    · rw [List.getElem_append_right (by simp)]; simp
  · refine ⟨[0] ++ List.replicate (n - 2) 1 ++ [0], by simp; omega, ?_,
      1, by simp only [List.length_append, List.length_singleton, List.length_replicate]; omega,
      ?_⟩
    · rw [evenWalk_append, evenWalk_append]
      change ((some (0 : Fin 2)).bind fun q' ↦ evenWalk q' (List.replicate (n - 2) 1)).bind
          (fun q' ↦ evenWalk q' [0]) = some 1
      rw [Option.bind_some, evenWalk_replicate_one]; rfl
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp

/-- The integer $5$ is a mixing number for the even shift `evenShiftSubshift`. -/
theorem evenShiftSubshift_isMixingNumberNat : (Subshift.IsMixingNumberNat evenShiftSubshift) 5 := by
  rw [Subshift.isMixingNumberNat_iff]
  refine ⟨by norm_num, fun u hu v hv n hn ↦ ?_⟩
  obtain ⟨z, hz, _, huzv⟩ := evenShiftSubshift_exists_bridge_with_one hu hv n (by omega)
  exact ⟨z, hz, huzv⟩

/-- The even shift `evenShiftSubshift` possesses a mixing number. -/
theorem evenShiftSubshift_hasMixingNumberNat : (Subshift.HasMixingNumberNat evenShiftSubshift) :=
  ⟨5, evenShiftSubshift_isMixingNumberNat⟩

/-- The even shift `evenShiftSubshift` is topologically mixing under the forward shift. -/
theorem evenShiftSubshift_isTopologicallyMixing :
    Dynamics.IsTopologicallyMixing (evenShiftSubshift.restrictShift 1) :=
  evenShiftSubshift_hasMixingNumberNat.isTopologicallyMixing

end EvenShift

/-! ### 4. Non-SFT proof, projection, and quasi-finite type overlap of `ex35GraphSubshift` -/

section Ex35QuasiFiniteType

/-- Alphabet projection `Fin 5 → Fin 2` mapping `0, 3 ↦ 0` and `1, 2, 4 ↦ 1`. -/
def ex35EvenProjFun : Fin 5 → Fin 2 := ![0, 1, 1, 0, 1]

theorem ex35EvenProjFun_def : ex35EvenProjFun = ![0, 1, 1, 0, 1] := rfl

@[simp, grind =] theorem ex35EvenProjFun_zero : ex35EvenProjFun 0 = 0 := rfl
@[simp, grind =] theorem ex35EvenProjFun_one : ex35EvenProjFun 1 = 1 := rfl
@[simp, grind =] theorem ex35EvenProjFun_two : ex35EvenProjFun 2 = 1 := rfl
@[simp, grind =] theorem ex35EvenProjFun_three : ex35EvenProjFun 3 = 0 := rfl
@[simp, grind =] theorem ex35EvenProjFun_four : ex35EvenProjFun 4 = 1 := rfl

/-- Coordinatewise $1$-block projection `(ℕ → Fin 5) → (ℕ → Fin 2)` induced by
`ex35EvenProjFun`. -/
def ex35EvenProj : (ℕ → Fin 5) → (ℕ → Fin 2) :=
  oneBlockCode ex35EvenProjFun

theorem ex35EvenProj_def :
    ex35EvenProj = (oneBlockCode ex35EvenProjFun : (ℕ → Fin 5) → (ℕ → Fin 2)) := rfl

@[simp, grind =] theorem ex35EvenProj_apply (x : ℕ → Fin 5) (n : ℕ) :
    ex35EvenProj x n = ex35EvenProjFun (x n) := rfl

private def ex35EdgeProj : Fin 7 → Fin 3 := ![0, 1, 2, 0, 0, 2, 1]
private def ex35VertProj : Fin 4 → Fin 2 := ![1, 0, 0, 1]

private lemma evenShiftSrc_ex35EdgeProj (e : Fin 7) :
    evenShiftSrc (ex35EdgeProj e) = ex35VertProj (ex35Src e) := by fin_cases e <;> rfl

private lemma evenShiftTgt_ex35EdgeProj (e : Fin 7) :
    evenShiftTgt (ex35EdgeProj e) = ex35VertProj (ex35Tgt e) := by fin_cases e <;> rfl

private lemma evenShiftEll_ex35EdgeProj (e : Fin 7) :
    evenShiftEll (ex35EdgeProj e) = ex35EvenProjFun (ex35Ell e) := by fin_cases e <;> rfl

/-- The $1$-block projection `ex35EvenProj` maps `ex35GraphSubshift` into `evenShiftSubshift`. -/
theorem ex35EvenProj_mapsTo :
    MapsTo ex35EvenProj (ex35GraphSubshift : Set (ℕ → Fin 5))
      (evenShiftSubshift : Set (ℕ → Fin 2)) := by
  intro x hx
  rw [SetLike.mem_coe, ex35GraphSubshift_def, mem_labeledEdgeShift_iff] at hx
  obtain ⟨ξ, hξ, rfl⟩ := hx
  rw [SetLike.mem_coe, evenShiftSubshift_def, mem_labeledEdgeShift_iff]
  refine ⟨fun n ↦ ex35EdgeProj (ξ n), mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
    funext fun n ↦ evenShiftEll_ex35EdgeProj (ξ n)⟩
  rw [evenShiftTgt_ex35EdgeProj, evenShiftSrc_ex35EdgeProj, mem_oneSidedEdgeShift_iff.mp hξ n]

private def leftLiftEdge : Fin 3 → Fin 7 := ![0, 1, 2]
private def leftLiftVert : Fin 2 → Fin 4 := ![1, 0]
private def rightLiftEdge : Fin 3 → Fin 7 := ![4, 6, 5]
private def rightLiftVert : Fin 2 → Fin 4 := ![2, 3]

private lemma ex35_leftLift_src_tgt (d : Fin 3) :
    ex35Src (leftLiftEdge d) = leftLiftVert (evenShiftSrc d) ∧
      ex35Tgt (leftLiftEdge d) = leftLiftVert (evenShiftTgt d) := by
  fin_cases d <;> exact ⟨rfl, rfl⟩

private lemma ex35_rightLift_src_tgt (d : Fin 3) :
    ex35Src (rightLiftEdge d) = rightLiftVert (evenShiftSrc d) ∧
      ex35Tgt (rightLiftEdge d) = rightLiftVert (evenShiftTgt d) := by
  fin_cases d <;> exact ⟨rfl, rfl⟩

private lemma ex35EvenProjFun_ex35Ell_leftLift (d : Fin 3) :
    ex35EvenProjFun (ex35Ell (leftLiftEdge d)) = evenShiftEll d := by
  fin_cases d <;> rfl

/-- Surjectivity of `ex35EvenProj` from `ex35GraphSubshift` onto `evenShiftSubshift`. -/
theorem ex35EvenProj_surjective :
    Surjective (ex35EvenProj_mapsTo.restrict ex35EvenProj
      (ex35GraphSubshift : Set (ℕ → Fin 5)) (evenShiftSubshift : Set (ℕ → Fin 2))) := by
  rintro ⟨y, hy⟩
  obtain ⟨ζ, hζ, rfl⟩ := mem_labeledEdgeShift_iff.mp (evenShiftSubshift_def ▸ hy)
  have hx_mem : oneBlockCode ex35Ell (fun n ↦ leftLiftEdge (ζ n)) ∈ ex35GraphSubshift := by
    rw [ex35GraphSubshift_def, mem_labeledEdgeShift_iff]
    refine ⟨fun n ↦ leftLiftEdge (ζ n), mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_, rfl⟩
    rw [(ex35_leftLift_src_tgt (ζ n)).2, (ex35_leftLift_src_tgt (ζ (n + 1))).1,
      mem_oneSidedEdgeShift_iff.mp hζ n]
  refine ⟨⟨oneBlockCode ex35Ell (fun n ↦ leftLiftEdge (ζ n)), hx_mem⟩,
    Subtype.ext (funext fun n ↦ ex35EvenProjFun_ex35Ell_leftLift (ζ n))⟩

private lemma ex35Ell_leftLift_eq {d : Fin 3} {a : Fin 5} (ha : a = 0 ∨ a = 1)
    (hd : evenShiftEll d = ex35EvenProjFun a) : ex35Ell (leftLiftEdge d) = a := by
  rcases ha with rfl | rfl <;> fin_cases d <;> simp_all [leftLiftEdge, evenShiftEll]

private lemma ex35Ell_rightLift_eq {d : Fin 3} {a : Fin 5} (ha : a = 3 ∨ a = 4)
    (hd : evenShiftEll d = ex35EvenProjFun a) : ex35Ell (rightLiftEdge d) = a := by
  rcases ha with rfl | rfl <;> fin_cases d <;> simp_all [rightLiftEdge, evenShiftEll]

private lemma ex35_left_stay_step {e : Fin 7} (hs : ¬ (ex35Src e = 2 ∨ ex35Src e = 3))
    (ht : ¬ (ex35Tgt e = 2 ∨ ex35Tgt e = 3)) : ex35Ell e = 0 ∨ ex35Ell e = 1 := by
  fin_cases e <;> simp_all

private lemma ex35_cross_step {e : Fin 7} (hs : ¬ (ex35Src e = 2 ∨ ex35Src e = 3))
    (ht : ex35Tgt e = 2 ∨ ex35Tgt e = 3) : ex35Ell e = 2 := by
  fin_cases e <;> simp_all

/-- Explicit configuration characterization of `ex35GraphSubshift`: `x : ℕ → Fin 5` belongs to
`ex35GraphSubshift` if and only if `ex35EvenProj x ∈ evenShiftSubshift` and `x` either stays in
`{0, 1}`, stays in `{3, 4}`, or transitions once from `{0, 1}` to `{3, 4}` via a single `2`. -/
theorem mem_ex35GraphSubshift_iff {x : ℕ → Fin 5} :
    x ∈ ex35GraphSubshift ↔
      ex35EvenProj x ∈ evenShiftSubshift ∧
        ((∀ n : ℕ, x n = 0 ∨ x n = 1) ∨
          (∀ n : ℕ, x n = 3 ∨ x n = 4) ∨
          ∃ m : ℕ, x m = 2 ∧ (∀ n < m, x n = 0 ∨ x n = 1) ∧
            (∀ n > m, x n = 3 ∨ x n = 4)) := by
  refine ⟨fun hx ↦ ⟨ex35EvenProj_mapsTo hx, ?_⟩, fun ⟨hy, hphase⟩ ↦ ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := mem_labeledEdgeShift_iff.mp (ex35GraphSubshift_def ▸ hx)
    by_cases h0 : ex35Src (ξ 0) = 2 ∨ ex35Src (ξ 0) = 3
    · exact .inr (.inl fun n ↦ (ex35_walk_right_of_src hξ h0 n (Nat.zero_le n)).2)
    · by_cases hex : ∃ k : ℕ, ex35Src (ξ k) = 2 ∨ ex35Src (ξ k) = 3
      · classical
        let k : ℕ := Nat.find hex
        have hk_spec : ex35Src (ξ k) = 2 ∨ ex35Src (ξ k) = 3 := Nat.find_spec hex
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ h0 (hk0 ▸ hk_spec)
        let m : ℕ := k - 1
        have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
        have hnot_le : ∀ n ≤ m, ¬ (ex35Src (ξ n) = 2 ∨ ex35Src (ξ n) = 3) :=
          fun n hn ↦ Nat.find_min hex (by omega)
        refine .inr (.inr ⟨m, ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩)
        · exact ex35_cross_step (hnot_le m le_rfl)
            (by rw [mem_oneSidedEdgeShift_iff.mp hξ m, hmk]; exact hk_spec)
        · exact ex35_left_stay_step (hnot_le n (by omega))
            (by rw [mem_oneSidedEdgeShift_iff.mp hξ n]; exact hnot_le (n + 1) (by omega))
        · exact (ex35_walk_right_of_src hξ hk_spec n (by omega)).2
      · push Not at hex
        refine .inl fun n ↦ ex35_left_stay_step (by simp [hex n]) ?_
        rw [mem_oneSidedEdgeShift_iff.mp hξ n]; simp [hex (n + 1)]
  · obtain ⟨ζ, hζ, hζ_eq⟩ := mem_labeledEdgeShift_iff.mp (evenShiftSubshift_def ▸ hy)
    have hζ_lbl : ∀ n : ℕ, evenShiftEll (ζ n) = ex35EvenProjFun (x n) :=
      fun n ↦ congrFun hζ_eq n
    rw [ex35GraphSubshift_def, mem_labeledEdgeShift_iff]
    rcases hphase with h01 | h34 | ⟨m, hxm, hlt, hgt⟩
    · refine ⟨fun n ↦ leftLiftEdge (ζ n), mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
        funext fun n ↦ ex35Ell_leftLift_eq (h01 n) (hζ_lbl n)⟩
      rw [(ex35_leftLift_src_tgt (ζ n)).2, (ex35_leftLift_src_tgt (ζ (n + 1))).1,
        mem_oneSidedEdgeShift_iff.mp hζ n]
    · refine ⟨fun n ↦ rightLiftEdge (ζ n), mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_,
        funext fun n ↦ ex35Ell_rightLift_eq (h34 n) (hζ_lbl n)⟩
      rw [(ex35_rightLift_src_tgt (ζ n)).2, (ex35_rightLift_src_tgt (ζ (n + 1))).1,
        mem_oneSidedEdgeShift_iff.mp hζ n]
    · have hζm : ζ m = 0 := by
        have hm1 : evenShiftEll (ζ m) = 1 := by rw [hζ_lbl m, hxm]; rfl
        generalize ζ m = d at hm1 ⊢
        fin_cases d <;> simp_all
      let ξ : ℕ → Fin 7 := fun n ↦
        if n < m then leftLiftEdge (ζ n) else if n = m then 3 else rightLiftEdge (ζ n)
      refine ⟨ξ, mem_oneSidedEdgeShift_iff.mpr fun n ↦ ?_, funext fun n ↦ ?_⟩
      · dsimp only [ξ]
        rcases lt_trichotomy (n + 1) m with hn1 | hn1 | hn1
        · rw [ite_eq_left (by omega), ite_eq_left hn1, (ex35_leftLift_src_tgt (ζ n)).2,
            (ex35_leftLift_src_tgt (ζ (n + 1))).1, mem_oneSidedEdgeShift_iff.mp hζ n]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hn1,
            (ex35_leftLift_src_tgt (ζ n)).2, mem_oneSidedEdgeShift_iff.mp hζ n, hn1, hζm]
          rfl
        · rcases lt_trichotomy n m with hnm | rfl | hnm
          · omega
          · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
              ite_eq_right (by omega), (ex35_rightLift_src_tgt (ζ (n + 1))).1,
              ← mem_oneSidedEdgeShift_iff.mp hζ n, hζm]
            rfl
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), (ex35_rightLift_src_tgt (ζ n)).2,
              (ex35_rightLift_src_tgt (ζ (n + 1))).1, mem_oneSidedEdgeShift_iff.mp hζ n]
      · dsimp only [oneBlockCode_apply, ξ]
        rcases lt_trichotomy n m with hnm | rfl | hnm
        · rw [ite_eq_left hnm]; exact ex35Ell_leftLift_eq (hlt n hnm) (hζ_lbl n)
        · rw [ite_eq_right (by omega), ite_eq_left rfl, hxm]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact ex35Ell_rightLift_eq (hgt n hnm) (hζ_lbl n)

private def ex35WordPhase (s : List (Fin 5)) : Prop :=
  (∀ (i : ℕ) (hi : i < s.length), s[i] = 0 ∨ s[i] = 1) ∨
    (∀ (i : ℕ) (hi : i < s.length), s[i] = 3 ∨ s[i] = 4) ∨
    ∃ (m : ℕ) (hm : m < s.length), s[m] = 2 ∧
      (∀ (i : ℕ) (hi : i < m), s[i]'(hi.trans hm) = 0 ∨ s[i]'(hi.trans hm) = 1) ∧
      (∀ (i : ℕ) (hi : i < s.length), m < i → s[i] = 3 ∨ s[i] = 4)

private lemma mem_languageNat_ex35GraphSubshift_iff {s : List (Fin 5)} :
    s ∈ (Subshift.languageNat ex35GraphSubshift) ↔
      s.map ex35EvenProjFun ∈ (Subshift.languageNat evenShiftSubshift) ∧ ex35WordPhase s := by
  refine ⟨fun hs ↦ ?_, fun ⟨hproj, hphase⟩ ↦ ?_⟩
  · obtain ⟨hs_pos, x, hx, hpre⟩ := Subshift.mem_languageNat_iff_length_pos_and_mem.mp hs
    obtain ⟨hy, hx_phase⟩ := mem_ex35GraphSubshift_iff.mp hx
    have hmap : prefixWord (ex35EvenProj x) s.length = s.map ex35EvenProjFun := by
      rw [ex35EvenProj_def, prefixWord_oneBlockCode, hpre]
    have hproj : s.map ex35EvenProjFun ∈ (Subshift.languageNat evenShiftSubshift) := by
      rw [Subshift.mem_languageNat_iff_length_pos_and_mem, List.length_map]
      exact ⟨hs_pos, (Subshift.mem_wordsOfLengthNat_iff (X := evenShiftSubshift)).mpr ⟨_, hy, hmap⟩⟩
    have hget : ∀ (i : ℕ) (hi : i < s.length), s[i] = x i :=
      fun i hi ↦ ((prefixWord_eq_iff.mp hpre).2 i hi).symm
    refine ⟨hproj, ?_⟩
    rcases hx_phase with h01 | h34 | ⟨m, hxm, hlt, hgt⟩
    · exact .inl fun i hi ↦ hget i hi ▸ h01 i
    · exact .inr (.inl fun i hi ↦ hget i hi ▸ h34 i)
    · rcases lt_or_ge m s.length with hms | hms
      · exact .inr (.inr ⟨m, hms, (hget m hms).trans hxm,
          fun i hi ↦ hget i (hi.trans hms) ▸ hlt i hi,
          fun i hi hmi ↦ hget i hi ▸ hgt i hmi⟩)
      · exact .inl fun i hi ↦ hget i hi ▸ hlt i (lt_of_lt_of_le hi hms)
  · obtain ⟨hmap_pos, y, hy, hy_pre⟩ := Subshift.mem_languageNat_iff_length_pos_and_mem.mp hproj
    rw [List.length_map] at hmap_pos hy_pre
    have hy_get : ∀ (i : ℕ) (hi : i < s.length), y i = ex35EvenProjFun s[i] := by
      intro i hi
      have hi' : i < (s.map ex35EvenProjFun).length := by simpa using hi
      exact ((prefixWord_eq_iff.mp hy_pre).2 i hi').trans (List.getElem_map _)
    let extSeq : (Fin 2 → Fin 5) → ℕ → Fin 5 :=
      fun lift n ↦ if h : n < s.length then s[n] else lift (y n)
    have hext_proj : ∀ (lift : Fin 2 → Fin 5),
        (∀ b : Fin 2, ex35EvenProjFun (lift b) = b) → ex35EvenProj (extSeq lift) = y :=
      fun lift hlift ↦ funext fun n ↦ by
        dsimp only [ex35EvenProj_apply, extSeq]
        by_cases hn : n < s.length
        · rw [dite_eq_left hn]; exact (hy_get n hn).symm
        · rw [dite_eq_right hn]; exact hlift (y n)
    have hext_pre : ∀ lift : Fin 2 → Fin 5, prefixWord (extSeq lift) s.length = s :=
      fun _ ↦ prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ dite_eq_left hi⟩
    rcases hphase with h01 | h34 | ⟨m, hms, hsm, hlt, hgt⟩
    · let lift01 : Fin 2 → Fin 5 := ![0, 1]
      have hproj01 := hext_proj lift01 (fun b ↦ by fin_cases b <;> rfl)
      have hx : extSeq lift01 ∈ ex35GraphSubshift :=
        mem_ex35GraphSubshift_iff.mpr ⟨hproj01.symm ▸ hy, .inl fun n ↦ by
          dsimp only [extSeq]
          by_cases hn : n < s.length
          · rw [dite_eq_left hn]; exact h01 n hn
          · rw [dite_eq_right hn]; rcases fin2_eq_zero_or_one (y n) with h | h <;> simp [lift01, h]⟩
      exact Subshift.mem_languageNat_iff_length_pos_and_mem.mpr
        ⟨hmap_pos, extSeq lift01, hx, hext_pre lift01⟩
    · let lift34 : Fin 2 → Fin 5 := ![3, 4]
      have hproj34 := hext_proj lift34 (fun b ↦ by fin_cases b <;> rfl)
      have hx : extSeq lift34 ∈ ex35GraphSubshift :=
        mem_ex35GraphSubshift_iff.mpr ⟨hproj34.symm ▸ hy, .inr (.inl fun n ↦ by
          dsimp only [extSeq]
          by_cases hn : n < s.length
          · rw [dite_eq_left hn]; exact h34 n hn
          · rw [dite_eq_right hn]
            rcases fin2_eq_zero_or_one (y n) with h | h <;> simp [lift34, h])⟩
      exact Subshift.mem_languageNat_iff_length_pos_and_mem.mpr
        ⟨hmap_pos, extSeq lift34, hx, hext_pre lift34⟩
    · let lift34 : Fin 2 → Fin 5 := ![3, 4]
      have hproj34 := hext_proj lift34 (fun b ↦ by fin_cases b <;> rfl)
      have hx : extSeq lift34 ∈ ex35GraphSubshift :=
        mem_ex35GraphSubshift_iff.mpr ⟨hproj34.symm ▸ hy,
          .inr (.inr ⟨m, (dite_eq_left hms).trans hsm,
            fun n hnm ↦ by
              dsimp only [extSeq]; rw [dite_eq_left (hnm.trans hms)]; exact hlt n hnm,
            fun n hmn ↦ by
              dsimp only [extSeq]
              by_cases hn : n < s.length
              · rw [dite_eq_left hn]; exact hgt n hn hmn
              · rw [dite_eq_right hn]
                rcases fin2_eq_zero_or_one (y n) with h | h <;> simp [lift34, h]⟩)⟩
      exact Subshift.mem_languageNat_iff_length_pos_and_mem.mpr
        ⟨hmap_pos, extSeq lift34, hx, hext_pre lift34⟩

/-- The sofic subshift `ex35GraphSubshift` is not of finite type: for every $n$,
`[1] ++ replicate n 0` and `replicate n 0 ++ [1]` belong to `ex35GraphSubshift.languageNat`,
whereas for odd $n$ the overlapped concatenation `[1] ++ replicate n 0 ++ [1]` does not. -/
theorem not_isOfFiniteType_ex35GraphSubshift : ¬ ex35GraphSubshift.IsOfFiniteType := by
  intro hsft
  obtain ⟨M, _, hover⟩ := (Subshift.isOfFiniteType_iff_exists_overlapNat ex35GraphSubshift).mp hsft
  let n : ℕ := 2 * M + 1
  let w : List (Fin 5) := List.replicate n 0
  have hu : [(1 : Fin 5)] ∈ (Subshift.languageNat ex35GraphSubshift) :=
    mem_languageNat_ex35GraphSubshift_iff.mpr
      ⟨mem_languageNat_evenShiftSubshift_iff.mpr ⟨by simp, 0, 0, rfl⟩,
        .inl fun i hi ↦ by simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; simp⟩
  have hw_lang : w ∈ (Subshift.languageNat ex35GraphSubshift) := by
    refine mem_languageNat_ex35GraphSubshift_iff.mpr
      ⟨mem_languageNat_evenShiftSubshift_iff.mpr ⟨by simp [w, n], 0, 1, ?_⟩,
        .inl fun i hi ↦ .inl (by simp [w])⟩
    have hmap : w.map ex35EvenProjFun = (0 : Fin 2) :: List.replicate (2 * M) 0 := by
      simp [w, n, List.replicate_succ]
    rw [hmap]
    exact evenWalk_replicate_two_mul_zero M 1
  have hw : w ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := ex35GraphSubshift)) (by omega)).mpr
      ⟨List.length_replicate, hw_lang⟩
  have huw : [(1 : Fin 5)] ++ w ∈ (Subshift.languageNat ex35GraphSubshift) := by
    refine mem_languageNat_ex35GraphSubshift_iff.mpr
      ⟨mem_languageNat_evenShiftSubshift_iff.mpr ⟨by simp [w, n], 0, 1, ?_⟩,
        .inl fun i hi ↦ ?_⟩
    · have hmap : ([(1 : Fin 5)] ++ w).map ex35EvenProjFun =
          (1 : Fin 2) :: (0 : Fin 2) :: List.replicate (2 * M) 0 := by
        simp [w, n, List.replicate_succ]
      rw [hmap]
      exact evenWalk_replicate_two_mul_zero M 1
    · rcases eq_or_ne i 0 with rfl | hi0
      · exact .inr rfl
      · rw [List.getElem_append_right (by simp; omega)]
        exact .inl (by simp [w])
  have hwv : w ++ [(1 : Fin 5)] ∈ (Subshift.languageNat ex35GraphSubshift) := by
    refine mem_languageNat_ex35GraphSubshift_iff.mpr
      ⟨mem_languageNat_evenShiftSubshift_iff.mpr ⟨by simp [w, n], 1, 0, ?_⟩,
        .inl fun i hi ↦ ?_⟩
    · have hmap : (w ++ [(1 : Fin 5)]).map ex35EvenProjFun =
          ((0 : Fin 2) :: List.replicate (2 * M) 0) ++ [1] := by
        simp [w, n, List.replicate_succ]
      rw [hmap, evenWalk_append]
      have h0 : evenWalk 1 ((0 : Fin 2) :: List.replicate (2 * M) 0) = some 0 :=
        evenWalk_replicate_two_mul_zero M 0
      rw [h0]; rfl
    · rcases lt_or_ge i w.length with hlt | hge
      · rw [List.getElem_append_left hlt]; exact .inl (by simp [w])
      · have heq : i - w.length = 0 := by simp [w, n] at hi hge ⊢; omega
        rw [List.getElem_append_right hge]; simp [heq]
  have huwv := hover [1] hu [1] hu n (by omega) w hw huw hwv
  obtain ⟨hproj, _⟩ := mem_languageNat_ex35GraphSubshift_iff.mp huwv
  obtain ⟨_, q₀, q₁, hwalk⟩ := mem_languageNat_evenShiftSubshift_iff.mp hproj
  have hmap : ([(1 : Fin 5)] ++ w ++ [(1 : Fin 5)]).map ex35EvenProjFun =
      ((1 : Fin 2) :: (0 : Fin 2) :: List.replicate (2 * M) 0) ++ [1] := by
    simp [w, n, List.replicate_succ]
  rw [hmap, evenWalk_append] at hwalk
  rcases fin2_eq_zero_or_one q₀ with rfl | rfl
  · have hleft : evenWalk 0 ((1 : Fin 2) :: (0 : Fin 2) :: List.replicate (2 * M) 0) = some 1 :=
      evenWalk_replicate_two_mul_zero M 1
    rw [hleft] at hwalk
    cases hwalk
  · cases hwalk

private lemma ex35WordPhase_append_01_left {a b : List (Fin 5)}
    (ha : ∀ (i : ℕ) (hi : i < a.length), a[i] = 0 ∨ a[i] = 1)
    (hb : (∀ (i : ℕ) (hi : i < b.length), b[i] = 0 ∨ b[i] = 1) ∨
      ∃ (m : ℕ) (hm : m < b.length), b[m] = 2 ∧
        (∀ (i : ℕ) (hi : i < m), b[i]'(hi.trans hm) = 0 ∨ b[i]'(hi.trans hm) = 1) ∧
        (∀ (i : ℕ) (hi : i < b.length), m < i → b[i] = 3 ∨ b[i] = 4)) :
    ex35WordPhase (a ++ b) := by
  rcases hb with hb01 | ⟨m, hmb, hbm, hlt, hgt⟩
  · refine .inl fun i hi ↦ ?_
    rcases lt_or_ge i a.length with hia | hia
    · rw [List.getElem_append_left hia]; exact ha i hia
    · rw [List.getElem_append_right hia]; exact hb01 (i - a.length) (by simp at hi; omega)
  · refine .inr (.inr ⟨a.length + m, by simp; omega, ?_, fun i hi ↦ ?_, fun i hi hmi ↦ ?_⟩)
    · rw [List.getElem_append_right (by omega)]; simpa using hbm
    · rcases lt_or_ge i a.length with hia | hia
      · rw [List.getElem_append_left hia]; exact ha i hia
      · rw [List.getElem_append_right hia]; exact hlt (i - a.length) (by omega)
    · rw [List.getElem_append_right (by omega)]
      exact hgt (i - a.length) (by simp at hi; omega) (by omega)

private lemma ex35WordPhase_append_34_right {a b : List (Fin 5)}
    (ha : (∀ (i : ℕ) (hi : i < a.length), a[i] = 3 ∨ a[i] = 4) ∨
      ∃ (m : ℕ) (hm : m < a.length), a[m] = 2 ∧
        (∀ (i : ℕ) (hi : i < m), a[i]'(hi.trans hm) = 0 ∨ a[i]'(hi.trans hm) = 1) ∧
        (∀ (i : ℕ) (hi : i < a.length), m < i → a[i] = 3 ∨ a[i] = 4))
    (hb : ∀ (i : ℕ) (hi : i < b.length), b[i] = 3 ∨ b[i] = 4) :
    ex35WordPhase (a ++ b) := by
  rcases ha with ha34 | ⟨m, hma, ham, hlt, hgt⟩
  · refine .inr (.inl fun i hi ↦ ?_)
    rcases lt_or_ge i a.length with hia | hia
    · rw [List.getElem_append_left hia]; exact ha34 i hia
    · rw [List.getElem_append_right hia]; exact hb (i - a.length) (by simp at hi; omega)
  · refine .inr (.inr ⟨m, by simp; omega, ?_, fun i hi ↦ ?_, fun i hi hmi ↦ ?_⟩)
    · rw [List.getElem_append_left hma]; exact ham
    · rw [List.getElem_append_left (hi.trans hma)]; exact hlt i hi
    · rcases lt_or_ge i a.length with hia | hia
      · rw [List.getElem_append_left hia]; exact hgt i hia hmi
      · rw [List.getElem_append_right hia]; exact hb (i - a.length) (by simp at hi; omega)

private lemma fin5_not_34_of_01 {a : Fin 5} (h01 : a = 0 ∨ a = 1) (h34 : a = 3 ∨ a = 4) : False :=
  by rcases h01 with rfl | rfl <;> rcases h34 with h | h <;> exact absurd h (by decide)

private lemma ex35_overlap_case_01 {u v w : List (Fin 5)} {n : ℕ} {z' : List (Fin 2)}
    (hn_pos : 0 < n) (hw_pos : 0 < w.length)
    (hw01 : ∀ (i : ℕ) (hi : i < w.length), w[i] = 0 ∨ w[i] = 1)
    (huw_phase : ex35WordPhase (u ++ w)) (hwv_phase : ex35WordPhase (w ++ v))
    (hz'_len : z'.length = n) (hz'_lang : z' ∈ (Subshift.languageNat evenShiftSubshift))
    (huz'v' : u.map ex35EvenProjFun ++ z' ++ v.map ex35EvenProjFun ∈
      (Subshift.languageNat evenShiftSubshift)) :
    ∃ z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n, u ++ z ++ v ∈ (Subshift.languageNat
        ex35GraphSubshift) := by
  have hw0 : w[0] = 0 ∨ w[0] = 1 := hw01 0 hw_pos
  have hu01 : ∀ (i : ℕ) (hi : i < u.length), u[i] = 0 ∨ u[i] = 1 := by
    rcases huw_phase with h01 | h34 | ⟨m, _, hum, hlt, hgt⟩
    · intro i hi
      have hi' : i < (u ++ w).length := by simp; omega
      simpa [List.getElem_append_left hi] using h01 i hi'
    · exfalso
      have h := h34 u.length (by simp; omega)
      rw [List.getElem_append_right le_rfl] at h; simp only [Nat.sub_self] at h
      exact fin5_not_34_of_01 hw0 h
    · have hmu : u.length < m := by
        rcases lt_trichotomy m u.length with hlt_m | rfl | hgt_m
        · exfalso
          have h := hgt u.length (by simp; omega) hlt_m
          rw [List.getElem_append_right le_rfl] at h; simp only [Nat.sub_self] at h
          exact fin5_not_34_of_01 hw0 h
        · exfalso
          rw [List.getElem_append_right le_rfl] at hum; simp only [Nat.sub_self] at hum
          rcases hw0 with h | h <;> rw [h] at hum <;> exact absurd hum (by decide)
        · exact hgt_m
      exact fun i hi ↦ by simpa [List.getElem_append_left hi] using hlt i (hi.trans hmu)
  have hv_case : (∀ (i : ℕ) (hi : i < v.length), v[i] = 0 ∨ v[i] = 1) ∨
      ∃ (m : ℕ) (hm : m < v.length), v[m] = 2 ∧
        (∀ (i : ℕ) (hi : i < m), v[i]'(hi.trans hm) = 0 ∨ v[i]'(hi.trans hm) = 1) ∧
        (∀ (i : ℕ) (hi : i < v.length), m < i → v[i] = 3 ∨ v[i] = 4) := by
    rcases hwv_phase with h01 | h34 | ⟨m, hm, hvm, hlt, hgt⟩
    · refine .inl fun i hi ↦ ?_
      have hi' : w.length + i < (w ++ v).length := by simp; omega
      simpa [List.getElem_append_right (Nat.le_add_right w.length i)] using h01 (w.length + i) hi'
    · exfalso
      have h := h34 0 (by simp; omega)
      rw [List.getElem_append_left hw_pos] at h
      exact fin5_not_34_of_01 hw0 h
    · have hmw_le : w.length ≤ m := by
        by_contra hlt_m
        have hlt_m' : m < w.length := Nat.lt_of_not_ge hlt_m
        rw [List.getElem_append_left hlt_m'] at hvm
        rcases hw01 m hlt_m' with h | h <;> rw [h] at hvm <;> exact absurd hvm (by decide)
      refine .inr ⟨m - w.length, by simp at hm; omega,
        by simpa [List.getElem_append_right hmw_le] using hvm, fun i hi ↦ ?_, fun i hi hmi ↦ ?_⟩
      · have hi' : w.length + i < m := by omega
        simpa [List.getElem_append_right (Nat.le_add_right w.length i)] using hlt (w.length + i) hi'
      · have hi' : w.length + i < (w ++ v).length := by simp; omega
        have hmi' : m < w.length + i := by omega
        simpa [List.getElem_append_right (Nat.le_add_right w.length i)] using
          hgt (w.length + i) hi' hmi'
  let lift01 : Fin 2 → Fin 5 := ![0, 1]
  let z : List (Fin 5) := z'.map lift01
  have hz_map : z.map ex35EvenProjFun = z' := by
    rw [List.map_map, show ex35EvenProjFun ∘ lift01 = id from funext fun b ↦ by fin_cases b <;> rfl,
      List.map_id]
  have hz01 : ∀ (i : ℕ) (hi : i < z.length), z[i] = 0 ∨ z[i] = 1 := fun i hi ↦ by
    have hi' : i < z'.length := by simpa [z] using hi
    rw [List.getElem_map]
    rcases fin2_eq_zero_or_one z'[i] with h | h <;> simp [lift01, h]
  have hz_mem : z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := ex35GraphSubshift)) hn_pos).mpr
      ⟨by simp [z, hz'_len], mem_languageNat_ex35GraphSubshift_iff.mpr
        ⟨hz_map ▸ hz'_lang, .inl hz01⟩⟩
  refine ⟨z, hz_mem, mem_languageNat_ex35GraphSubshift_iff.mpr
    ⟨by simpa [List.map_append, hz_map] using huz'v', ?_⟩⟩
  have huz01 : ∀ (i : ℕ) (hi : i < (u ++ z).length), (u ++ z)[i] = 0 ∨ (u ++ z)[i] = 1 :=
    fun i hi ↦ by
      rcases lt_or_ge i u.length with hiu | hiu
      · rw [List.getElem_append_left hiu]; exact hu01 i hiu
      · rw [List.getElem_append_right hiu]; exact hz01 (i - u.length) (by simp at hi; omega)
  exact ex35WordPhase_append_01_left huz01 hv_case

private lemma ex35_overlap_case_34 {u v w : List (Fin 5)} {n : ℕ} {z' : List (Fin 2)}
    (hn_pos : 0 < n) (hw_pos : 0 < w.length)
    (hw34 : ∀ (i : ℕ) (hi : i < w.length), w[i] = 3 ∨ w[i] = 4)
    (huw_phase : ex35WordPhase (u ++ w)) (hwv_phase : ex35WordPhase (w ++ v))
    (hz'_len : z'.length = n) (hz'_lang : z' ∈ (Subshift.languageNat evenShiftSubshift))
    (huz'v' : u.map ex35EvenProjFun ++ z' ++ v.map ex35EvenProjFun ∈
      (Subshift.languageNat evenShiftSubshift)) :
    ∃ z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n, u ++ z ++ v ∈ (Subshift.languageNat
        ex35GraphSubshift) := by
  have hw0 : w[0] = 3 ∨ w[0] = 4 := hw34 0 hw_pos
  have hv34 : ∀ (i : ℕ) (hi : i < v.length), v[i] = 3 ∨ v[i] = 4 := by
    rcases hwv_phase with h01 | h34 | ⟨m, _, hvm, hlt, _⟩
    · exfalso
      have h := h01 0 (by simp; omega)
      rw [List.getElem_append_left hw_pos] at h
      exact fin5_not_34_of_01 h hw0
    · intro i hi
      have hi' : w.length + i < (w ++ v).length := by simp; omega
      simpa [List.getElem_append_right (Nat.le_add_right w.length i)] using h34 (w.length + i) hi'
    · exfalso
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rw [List.getElem_append_left hw_pos] at hvm
        rcases hw0 with h | h <;> rw [h] at hvm <;> exact absurd hvm (by decide)
      · have h := hlt 0 hm_pos
        rw [List.getElem_append_left hw_pos] at h
        exact fin5_not_34_of_01 h hw0
  have hu_case : (∀ (i : ℕ) (hi : i < u.length), u[i] = 3 ∨ u[i] = 4) ∨
      ∃ (m : ℕ) (hm : m < u.length), u[m] = 2 ∧
        (∀ (i : ℕ) (hi : i < m), u[i]'(hi.trans hm) = 0 ∨ u[i]'(hi.trans hm) = 1) ∧
        (∀ (i : ℕ) (hi : i < u.length), m < i → u[i] = 3 ∨ u[i] = 4) := by
    rcases huw_phase with h01 | h34 | ⟨m, hm, hum, hlt, hgt⟩
    · exfalso
      have h := h01 u.length (by simp; omega)
      rw [List.getElem_append_right le_rfl] at h; simp only [Nat.sub_self] at h
      exact fin5_not_34_of_01 h hw0
    · refine .inl fun i hi ↦ ?_
      have hi' : i < (u ++ w).length := by simp; omega
      simpa [List.getElem_append_left hi] using h34 i hi'
    · have hmu : m < u.length := by
        rcases lt_or_ge m u.length with hlt_m | hge_m
        · exact hlt_m
        · exfalso
          rw [List.getElem_append_right hge_m] at hum
          rcases hw34 (m - u.length) (by simp at hm; omega) with h | h <;> rw [h] at hum <;>
            exact absurd hum (by decide)
      refine .inr ⟨m, hmu, by simpa [List.getElem_append_left hmu] using hum,
        fun i hi ↦ by simpa [List.getElem_append_left (hi.trans hmu)] using hlt i hi,
        fun i hi hmi ↦ ?_⟩
      have hi' : i < (u ++ w).length := by simp; omega
      simpa [List.getElem_append_left hi] using hgt i hi' hmi
  let lift34 : Fin 2 → Fin 5 := ![3, 4]
  let z : List (Fin 5) := z'.map lift34
  have hz_map : z.map ex35EvenProjFun = z' := by
    rw [List.map_map, show ex35EvenProjFun ∘ lift34 = id from funext fun b ↦ by fin_cases b <;> rfl,
      List.map_id]
  have hz34 : ∀ (i : ℕ) (hi : i < z.length), z[i] = 3 ∨ z[i] = 4 := fun i hi ↦ by
    have hi' : i < z'.length := by simpa [z] using hi
    rw [List.getElem_map]
    rcases fin2_eq_zero_or_one z'[i] with h | h <;> simp [lift34, h]
  have hz_mem : z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := ex35GraphSubshift)) hn_pos).mpr
      ⟨by simp [z, hz'_len], mem_languageNat_ex35GraphSubshift_iff.mpr
        ⟨hz_map ▸ hz'_lang, .inr (.inl hz34)⟩⟩
  refine ⟨z, hz_mem, mem_languageNat_ex35GraphSubshift_iff.mpr
    ⟨by simpa [List.map_append, hz_map] using huz'v', ?_⟩⟩
  rcases ex35WordPhase_append_34_right hu_case hz34 with h01 | h34 | hbr
  · exfalso
    have h := h01 u.length (by simp [z, hz'_len]; omega)
    rw [List.getElem_append_right le_rfl] at h; simp only [Nat.sub_self] at h
    exact fin5_not_34_of_01 h (hz34 0 (by simp [z, hz'_len]; omega))
  · exact ex35WordPhase_append_34_right (.inl h34) hv34
  · exact ex35WordPhase_append_34_right (.inr hbr) hv34

private lemma ex35_overlap_case_two {u v w : List (Fin 5)} {n mw j : ℕ} {z' : List (Fin 2)}
    (hn_pos : 0 < n) (hmw : mw < w.length) (hwm : w[mw] = 2)
    (huw_phase : ex35WordPhase (u ++ w)) (hwv_phase : ex35WordPhase (w ++ v))
    (hz'_len : z'.length = n) (hz'_lang : z' ∈ (Subshift.languageNat evenShiftSubshift))
    (hj : j < z'.length) (hzj : z'[j] = 1)
    (huz'v' : u.map ex35EvenProjFun ++ z' ++ v.map ex35EvenProjFun ∈
      (Subshift.languageNat evenShiftSubshift)) :
    ∃ z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n, u ++ z ++ v ∈ (Subshift.languageNat
        ex35GraphSubshift) := by
  have hu01 : ∀ (i : ℕ) (hi : i < u.length), u[i] = 0 ∨ u[i] = 1 := by
    have huw_2 : (u ++ w)[u.length + mw]'(by simp; omega) = 2 := by
      rw [List.getElem_append_right (Nat.le_add_right u.length mw)]; simpa using hwm
    rcases huw_phase with h01 | h34 | ⟨m, _, _, hlt, hgt⟩
    · exfalso; have h := h01 (u.length + mw) (by simp; omega)
      rw [huw_2] at h; rcases h with h | h <;> exact absurd h (by decide)
    · exfalso; have h := h34 (u.length + mw) (by simp; omega)
      rw [huw_2] at h; rcases h with h | h <;> exact absurd h (by decide)
    · have hmeq : u.length + mw = m := by
        rcases lt_trichotomy (u.length + mw) m with hlt_m | heq | hgt_m
        · exfalso; have h := hlt (u.length + mw) hlt_m
          rw [huw_2] at h; rcases h with h | h <;> exact absurd h (by decide)
        · exact heq
        · exfalso; have h := hgt (u.length + mw) (by simp; omega) hgt_m
          rw [huw_2] at h; rcases h with h | h <;> exact absurd h (by decide)
      intro i hi
      have him : i < m := by omega
      simpa [List.getElem_append_left hi] using hlt i him
  have hv34 : ∀ (i : ℕ) (hi : i < v.length), v[i] = 3 ∨ v[i] = 4 := by
    have hwv_2 : (w ++ v)[mw]'(by simp; omega) = 2 := by
      rw [List.getElem_append_left hmw]; exact hwm
    rcases hwv_phase with h01 | h34 | ⟨m, _, _, hlt, hgt⟩
    · exfalso; have h := h01 mw (by simp; omega)
      rw [hwv_2] at h; rcases h with h | h <;> exact absurd h (by decide)
    · exfalso; have h := h34 mw (by simp; omega)
      rw [hwv_2] at h; rcases h with h | h <;> exact absurd h (by decide)
    · have hmeq : mw = m := by
        rcases lt_trichotomy mw m with hlt_m | heq | hgt_m
        · exfalso; have h := hlt mw hlt_m
          rw [hwv_2] at h; rcases h with h | h <;> exact absurd h (by decide)
        · exact heq
        · exfalso; have h := hgt mw (by simp; omega) hgt_m
          rw [hwv_2] at h; rcases h with h | h <;> exact absurd h (by decide)
      intro i hi
      have hi' : w.length + i < (w ++ v).length := by simp; omega
      have hmi' : m < w.length + i := by omega
      simpa [List.getElem_append_right (Nat.le_add_right w.length i)] using
        hgt (w.length + i) hi' hmi'
  let z : List (Fin 5) := List.ofFn fun i : Fin z'.length ↦
    if i.1 = j then 2
    else if i.1 < j then (if z'[i.1] = 0 then 0 else 1)
    else (if z'[i.1] = 0 then 3 else 4)
  have hz_map : z.map ex35EvenProjFun = z' := by
    refine List.ext_getElem (by simp [z]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_map, List.getElem_ofFn]; dsimp only
    split_ifs with hij hlt hz0 hz0'
    · subst hij; rw [hzj]; rfl
    · rw [hz0]; rfl
    · rcases fin2_eq_zero_or_one z'[i] with h | h <;> simp_all
    · rw [hz0']; rfl
    · rcases fin2_eq_zero_or_one z'[i] with h | h <;> simp_all
  have hz_br : ∃ (m : ℕ) (hm : m < z.length), z[m] = 2 ∧
      (∀ (i : ℕ) (hi : i < m), z[i]'(hi.trans hm) = 0 ∨ z[i]'(hi.trans hm) = 1) ∧
      (∀ (i : ℕ) (hi : i < z.length), m < i → z[i] = 3 ∨ z[i] = 4) := by
    refine ⟨j, by simpa [z] using hj, by simp [z], fun i hi ↦ ?_, fun i hi hji ↦ ?_⟩
    · simp only [z, List.getElem_ofFn, show i ≠ j by omega, ↓reduceIte, hi]
      split_ifs <;> simp
    · simp only [z, List.getElem_ofFn, show i ≠ j by omega, show ¬ i < j by omega, ↓reduceIte]
      split_ifs <;> simp
  have hz_mem : z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := ex35GraphSubshift)) hn_pos).mpr
      ⟨by simp [z, hz'_len], mem_languageNat_ex35GraphSubshift_iff.mpr
        ⟨hz_map ▸ hz'_lang, .inr (.inr hz_br)⟩⟩
  refine ⟨z, hz_mem, mem_languageNat_ex35GraphSubshift_iff.mpr
    ⟨by simpa [List.map_append, hz_map] using huz'v', ?_⟩⟩
  rcases ex35WordPhase_append_01_left hu01 (.inr hz_br) with h01 | h34 | huz_br
  · exfalso
    obtain ⟨mz, hmz, hzm, _, _⟩ := hz_br
    have h := h01 (u.length + mz) (by simp; omega)
    rw [List.getElem_append_right (Nat.le_add_right u.length mz)] at h
    have h2 : (u.length + mz - u.length) = mz := Nat.add_sub_cancel_left _ _
    simp only [h2, hzm] at h
    rcases h with h | h <;> exact absurd h (by decide)
  · exact ex35WordPhase_append_34_right (.inl h34) hv34
  · exact ex35WordPhase_append_34_right (.inr huz_br) hv34

/-- **Quasi-finite type word-overlap property of `ex35GraphSubshift` at threshold $5$**: for all
`u, v ∈ ex35GraphSubshift.languageNat`, all `n ≥ 5`, and any
`w ∈ ex35GraphSubshift.wordsOfLengthNat n` with `u ++ w ∈ ex35GraphSubshift.languageNat` and
`w ++ v ∈ ex35GraphSubshift.languageNat`, there exists `z ∈ ex35GraphSubshift.wordsOfLengthNat n`
such that `u ++ z ++ v ∈ ex35GraphSubshift.languageNat`. -/
theorem ex35GraphSubshift_overlap_five
    (u : List (Fin 5)) (hu : u ∈ (Subshift.languageNat ex35GraphSubshift))
    (v : List (Fin 5)) (hv : v ∈ (Subshift.languageNat ex35GraphSubshift))
    (n : ℕ) (hn : n ≥ 5)
    (w : List (Fin 5)) (hw : w ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n)
    (huw : u ++ w ∈ (Subshift.languageNat ex35GraphSubshift))
    (hwv : w ++ v ∈ (Subshift.languageNat ex35GraphSubshift)) :
    ∃ z ∈ (Subshift.wordsOfLengthNat ex35GraphSubshift) n, u ++ z ++ v ∈ (Subshift.languageNat
        ex35GraphSubshift) := by
  have hw_len : w.length = n := (Subshift.length_of_mem_wordsOfLengthNat (X :=
      ex35GraphSubshift)) hw
  have hw_pos : 0 < w.length := by omega
  have hw_lang : w ∈ (Subshift.languageNat ex35GraphSubshift) :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := ex35GraphSubshift)) (by omega)).mp
        hw |>.2
  obtain ⟨hu', _⟩ := mem_languageNat_ex35GraphSubshift_iff.mp hu
  obtain ⟨hv', _⟩ := mem_languageNat_ex35GraphSubshift_iff.mp hv
  obtain ⟨_, hw_phase⟩ := mem_languageNat_ex35GraphSubshift_iff.mp hw_lang
  obtain ⟨_, huw_phase⟩ := mem_languageNat_ex35GraphSubshift_iff.mp huw
  obtain ⟨_, hwv_phase⟩ := mem_languageNat_ex35GraphSubshift_iff.mp hwv
  obtain ⟨z', hz', ⟨j, hj, hzj⟩, huz'v'⟩ :=
    evenShiftSubshift_exists_bridge_with_one hu' hv' n (by omega)
  have hz'_len : z'.length = n := (Subshift.length_of_mem_wordsOfLengthNat (X :=
      evenShiftSubshift)) hz'
  have hz'_lang : z' ∈ (Subshift.languageNat evenShiftSubshift) :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := evenShiftSubshift)) (by omega)).mp
        hz' |>.2
  rcases hw_phase with hw01 | hw34 | ⟨mw, hmw, hwm, _, _⟩
  · exact ex35_overlap_case_01 (by omega) hw_pos hw01 huw_phase hwv_phase hz'_len hz'_lang huz'v'
  · exact ex35_overlap_case_34 (by omega) hw_pos hw34 huw_phase hwv_phase hz'_len hz'_lang huz'v'
  · exact ex35_overlap_case_two (by omega) hmw hwm huw_phase hwv_phase hz'_len hz'_lang hj hzj
      huz'v'

end Ex35QuasiFiniteType

end Papers.arxiv_2509_04312.SymbolicDynamics.FullShift
