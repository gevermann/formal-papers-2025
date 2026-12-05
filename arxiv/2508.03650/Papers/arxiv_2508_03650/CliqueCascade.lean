module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2508_03650.CliqueCertificate
public import Papers.arxiv_2508_03650.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forbidden-Difference Graphs, Zero-Neighborhood Reduction, and MaxCliqueCascade

Formalizes the graph-theoretic formulation of `D(X, N)` via maximum cliques, the
`ZeroNeighborhoodGraph` reduction using translation invariance, the correctness and strict descent
of the top-down `MaxCliqueCascade` algorithm, the highlighted square-free (`N = 269`) and
shifted-prime-free (`N = 302`) witness sets (verifying difference-freeness and lower bounds) along
with small-range exact values (`N = 12`), and the greedy coloring lower bound.

## Main declarations

- `forbidDiffGraph`, `forbidDiffGraph_adj`, `isDiffFree_iff_isClique_forbidDiffGraph`,
  `isDiffFree_subtype_iff_isClique_forbidDiffGraph`, `forbidDiffMax_eq_cliqueNum_forbidDiffGraph`,
  `exists_isMaximumClique_forbidDiffGraph`: equivalence between `X`-sets in `{1, ..., N}` and
  cliques in `forbidDiffGraph X N`.
- `zeroNeighborhoodVerts`, `zeroNeighborhoodVerts_def`, `mem_zeroNeighborhoodVerts_iff`,
  `zeroNeighborhoodGraph`, `zeroNeighborhoodGraph_adj`,
  `isDiffFree_insert_one_image_succ_of_isClique`,
  `forbidDiffMax_eq_one_add_cliqueNum_zeroNeighborhoodGraph`: translation-invariant reduction
  `D(X, N) = 1 + ω(ZeroNeighborhoodGraph(N, X))` for `1 ≤ N`.
- `forbidDiffMax_eq_of_isMaximumClique_zeroNeighborhoodGraph`, `max_zeroNeighborhood_lt`:
  range-invariance `D(X, n) = |C| + 1` for `max(C) + 1 ≤ n ≤ N` and strict descent `max(C) < N`
  for `MaxCliqueCascade`.
- `sqOptimal269`, `sqOptimal269_subset`, `sqOptimal269_card`, `isDiffFreeFinset_sqOptimal269`,
  `fiftyFour_le_forbidDiffMax_posSquareSet`: 54-element square-difference-free set in `[269]`.
- `pm1Optimal302`, `pm1Optimal302_subset`, `pm1Optimal302_card`, `isDiffFreeFinset_pm1Optimal302`,
  `twentyFour_le_forbidDiffMax_primeSubOne`: 24-element `(ℙ - 1)`-difference-free set in `[302]`.
- `forbidDiffMax_posSquareSet_twelve`, `forbidDiffMax_primeSubOne_twelve`: exact values
  `D(S, 12) = 5` and `D(ℙ - 1, 12) = 4`.
- `greedy_forbidDiffMax_symm_le`, `greedy_forbidDiffMax_le`, `greedy_forbidDiffMax_symm_div_le`,
  `greedy_forbidDiffMax_div_le`: greedy coloring lower bounds on `D(X, N)`.

## Source correspondence

Corresponds to `arXiv:2508.03650` (`ForbiddenDifferencesPaper4.tex`):
- Computational section (`compsec`): forbidden-difference graph `G(X, N)`, `ZeroNeighborhoodGraph`
  construction, `MaxCliqueCascade` procedure, small-range values (`D(S, 12) = 5`,
  `D(ℙ - 1, 12) = 4`), and highlighted witness sets in `[269]` and `[302]`.
- Survey of known bounds (`kbs`): greedy lower bound `D(X, N) ≥ (N - 1) / (|X ∩ [N]| + 1)` for
  `X ⊆ ℕ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03650

section ForbidDiffGraph

/-- The forbidden-difference graph $G(X, N)$ on `{1, ..., N}`, in which distinct vertices `u, v`
are adjacent iff neither `(u : ℤ) - (v : ℤ)` nor `(v : ℤ) - (u : ℤ)` belongs to `X`. -/
def forbidDiffGraph (X : Set ℤ) (N : ℕ) :
    SimpleGraph {i : ℕ // i ∈ Finset.Icc 1 N} where
  Adj u v := u ≠ v ∧ (u.1 : ℤ) - (v.1 : ℤ) ∉ X ∧ (v.1 : ℤ) - (u.1 : ℤ) ∉ X
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `forbidDiffGraph X N`. -/
@[simp, grind =]
theorem forbidDiffGraph_adj {X : Set ℤ} {N : ℕ}
    {u v : {i : ℕ // i ∈ Finset.Icc 1 N}} :
    (forbidDiffGraph X N).Adj u v ↔
      u ≠ v ∧ (u.1 : ℤ) - (v.1 : ℤ) ∉ X ∧ (v.1 : ℤ) - (u.1 : ℤ) ∉ X :=
  Iff.rfl

/-- A vertex subset `s` forms a clique in `forbidDiffGraph X N` iff its image in `ℕ` is an
`X`-set. -/
theorem isDiffFree_iff_isClique_forbidDiffGraph {X : Set ℤ} {N : ℕ}
    (s : Finset {i : ℕ // i ∈ Finset.Icc 1 N}) :
    IsDiffFreeFinset X (s.image Subtype.val) ↔ (forbidDiffGraph X N).IsClique (s : Set _) := by
  rw [isDiffFreeFinset_def, SimpleGraph.isClique_iff]
  constructor
  · intro h u hu v hv huv
    refine ⟨huv, ?_, ?_⟩
    · exact h u.1 (Finset.mem_image_of_mem _ hu) v.1 (Finset.mem_image_of_mem _ hv)
        (fun heq ↦ huv (Subtype.ext heq))
    · exact h v.1 (Finset.mem_image_of_mem _ hv) u.1 (Finset.mem_image_of_mem _ hu)
        (fun heq ↦ huv (Subtype.ext heq.symm))
  · intro h a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := fun heq ↦ hab (congrArg Subtype.val heq)
    exact (h hu hv huv).2.1

/-- For any `A ⊆ Finset.Icc 1 N`, `A` is an `X`-set iff its subtype image in
`{i : ℕ // i ∈ Finset.Icc 1 N}` is a clique in `forbidDiffGraph X N`. -/
theorem isDiffFree_subtype_iff_isClique_forbidDiffGraph {X : Set ℤ} {N : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    IsDiffFreeFinset X A ↔
      (forbidDiffGraph X N).IsClique ((A.subtype (· ∈ Finset.Icc 1 N) : Finset _) : Set _) := by
  have himg : (A.subtype (· ∈ Finset.Icc 1 N)).image Subtype.val = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hA hx, hx⟩⟩
  rw [← isDiffFree_iff_isClique_forbidDiffGraph, himg]

/-- The extremal count `D(X, N)` equals the clique number of `forbidDiffGraph X N`. -/
theorem forbidDiffMax_eq_cliqueNum_forbidDiffGraph (X : Set ℤ) (N : ℕ) :
    forbidDiffMax X N = (forbidDiffGraph X N).cliqueNum := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
    let s := A.subtype (· ∈ Finset.Icc 1 N)
    have hs : (forbidDiffGraph X N).IsClique (s : Set _) :=
      (isDiffFree_subtype_iff_isClique_forbidDiffGraph hsub).mp hfree
    have hscard : s.card = A.card := by
      have himg : s.image Subtype.val = A := by
        ext x
        simp only [s, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
      rw [← himg]
      exact (Finset.card_image_of_injective s Subtype.val_injective).symm
    rw [← hcard, ← hscard]
    exact hs.card_le_cliqueNum
  · obtain ⟨s, hs⟩ := (forbidDiffGraph X N).exists_isNClique_cliqueNum
    have hfree : IsDiffFreeFinset X (s.image Subtype.val) :=
      (isDiffFree_iff_isClique_forbidDiffGraph s).mpr hs.isClique
    have hsub : s.image Subtype.val ⊆ Finset.Icc 1 N := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.2
    have hscard : (s.image Subtype.val).card = (forbidDiffGraph X N).cliqueNum := by
      rw [Finset.card_image_of_injective s Subtype.val_injective, hs.card_eq]
    rw [← hscard]
    exact card_le_forbidDiffMax hsub hfree

/-- There exists a maximum clique in `forbidDiffGraph X N` whose cardinality equals
`forbidDiffMax X N`. -/
theorem exists_isMaximumClique_forbidDiffGraph (X : Set ℤ) (N : ℕ) :
    ∃ s : Finset {i : ℕ // i ∈ Finset.Icc 1 N},
      (forbidDiffGraph X N).IsMaximumClique s ∧ s.card = forbidDiffMax X N := by
  obtain ⟨s, hs⟩ := (forbidDiffGraph X N).maximumClique_exists
  refine ⟨s, hs, ?_⟩
  rw [forbidDiffMax_eq_cliqueNum_forbidDiffGraph]
  exact (forbidDiffGraph X N).maximumClique_card_eq_cliqueNum s hs

end ForbidDiffGraph

section ZeroNeighborhoodGraph

/-- Vertex set of `ZeroNeighborhoodGraph(N, X)`: integers `i ∈ {1, ..., N - 1}` such that
neither `(i : ℤ)` nor `-(i : ℤ)` lies in `X`. -/
noncomputable def zeroNeighborhoodVerts (X : Set ℤ) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun i ↦ (i : ℤ) ∉ X ∧ -(i : ℤ) ∉ X) (Classical.decPred _)
    (Finset.Icc 1 (N - 1))

/-- Definitional unfolding of `zeroNeighborhoodVerts`. -/
theorem zeroNeighborhoodVerts_def (X : Set ℤ) (N : ℕ) :
    zeroNeighborhoodVerts X N =
      @Finset.filter ℕ (fun i ↦ (i : ℤ) ∉ X ∧ -(i : ℤ) ∉ X) (Classical.decPred _)
        (Finset.Icc 1 (N - 1)) :=
  rfl

/-- Membership characterization for `zeroNeighborhoodVerts X N`. -/
@[simp, grind =]
theorem mem_zeroNeighborhoodVerts_iff (X : Set ℤ) (N i : ℕ) :
    i ∈ zeroNeighborhoodVerts X N ↔ 1 ≤ i ∧ i ≤ N - 1 ∧ (i : ℤ) ∉ X ∧ -(i : ℤ) ∉ X := by
  rw [zeroNeighborhoodVerts_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
  tauto

/-- The `ZeroNeighborhoodGraph` on `zeroNeighborhoodVerts X N`, connecting distinct vertices
`u, v` iff neither `(v : ℤ) - (u : ℤ)` nor `(u : ℤ) - (v : ℤ)` lies in `X`. -/
def zeroNeighborhoodGraph (X : Set ℤ) (N : ℕ) :
    SimpleGraph {i : ℕ // i ∈ zeroNeighborhoodVerts X N} where
  Adj u v := u ≠ v ∧ (v.1 : ℤ) - (u.1 : ℤ) ∉ X ∧ (u.1 : ℤ) - (v.1 : ℤ) ∉ X
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `zeroNeighborhoodGraph X N`. -/
@[simp, grind =]
theorem zeroNeighborhoodGraph_adj {X : Set ℤ} {N : ℕ}
    {u v : {i : ℕ // i ∈ zeroNeighborhoodVerts X N}} :
    (zeroNeighborhoodGraph X N).Adj u v ↔
      u ≠ v ∧ (v.1 : ℤ) - (u.1 : ℤ) ∉ X ∧ (u.1 : ℤ) - (v.1 : ℤ) ∉ X :=
  Iff.rfl

/-- Lifting a clique `C` in `zeroNeighborhoodGraph X N` (`1 ≤ N`) via `u ↦ u + 1` and inserting
`1` yields an `X`-set in `Finset.Icc 1 N` of cardinality `C.card + 1`. -/
theorem isDiffFree_insert_one_image_succ_of_isClique {X : Set ℤ} {N : ℕ} (hN : 1 ≤ N)
    {C : Finset {i : ℕ // i ∈ zeroNeighborhoodVerts X N}}
    (hC : (zeroNeighborhoodGraph X N).IsClique (C : Set _)) :
    insert 1 (C.image (fun u ↦ u.1 + 1)) ⊆ Finset.Icc 1 N ∧
      (insert 1 (C.image (fun u ↦ u.1 + 1))).card = C.card + 1 ∧
      IsDiffFreeFinset X (insert 1 (C.image (fun u ↦ u.1 + 1))) := by
  have huProps : ∀ u : {i : ℕ // i ∈ zeroNeighborhoodVerts X N},
      1 ≤ u.1 ∧ u.1 ≤ N - 1 ∧ (u.1 : ℤ) ∉ X ∧ -(u.1 : ℤ) ∉ X :=
    fun u ↦ (mem_zeroNeighborhoodVerts_iff X N u.1).mp u.2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hximg
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hximg
      obtain ⟨hu1, huN, _⟩ := huProps u
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have h1not : 1 ∉ C.image (fun u ↦ u.1 + 1) := by
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
      obtain ⟨hu1, _⟩ := huProps u
      omega
    have hinj : Function.Injective (fun u : {i : ℕ // i ∈ zeroNeighborhoodVerts X N} ↦ u.1 + 1) :=
      fun u v heq ↦ by dsimp only at heq; exact Subtype.ext (by omega)
    rw [Finset.card_insert_of_notMem h1not, Finset.card_image_of_injective C hinj]
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haimg <;>
      rcases Finset.mem_insert.mp hb with rfl | hbimg
    · exact False.elim (hab rfl)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hbimg
      obtain ⟨_, _, _, hvneg⟩ := huProps v
      have hsub : ((1 : ℕ) : ℤ) - ((v.1 + 1 : ℕ) : ℤ) = -(v.1 : ℤ) := by omega
      rwa [hsub]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haimg
      obtain ⟨_, _, hupos, _⟩ := huProps u
      have hsub : ((u.1 + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (u.1 : ℤ) := by omega
      rwa [hsub]
    · obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp haimg
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hbimg
      have huv : u ≠ v := fun heq ↦ hab (congrArg (fun w ↦ w.1 + 1) heq)
      have hadj := (hC huC hvC huv).2.2
      have hsub : ((u.1 + 1 : ℕ) : ℤ) - ((v.1 + 1 : ℕ) : ℤ) = (u.1 : ℤ) - (v.1 : ℤ) := by omega
      rwa [hsub]

/-- For every `1 ≤ N`, `D(X, N) = 1 + ω(ZeroNeighborhoodGraph(N, X))`. -/
theorem forbidDiffMax_eq_one_add_cliqueNum_zeroNeighborhoodGraph
    {X : Set ℤ} {N : ℕ} (hN : 1 ≤ N) :
    forbidDiffMax X N = 1 + (zeroNeighborhoodGraph X N).cliqueNum := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_forbidDiffMax X N
    have hone : 1 ≤ forbidDiffMax X N := by
      rw [← forbidDiffMax_one X]
      exact forbidDiffMax_mono X hN
    have hAne : A.Nonempty := Finset.card_pos.mp (hcard ▸ hone)
    let m : ℕ := A.min' hAne
    have hmMem : m ∈ A := Finset.min'_mem A hAne
    have hmIcc := Finset.mem_Icc.mp (hsub hmMem)
    have hmle : ∀ a ∈ A, m ≤ a := fun a ha ↦ Finset.min'_le A a ha
    let B : Finset ℕ := A.image (· - (m - 1))
    have hBfree : IsDiffFreeFinset X B :=
      hfree.shift_sub (m - 1) fun a ha ↦ by have := hmle a ha; omega
    have hBinj : Set.InjOn (· - (m - 1)) (A : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have ha' := hmle a ha
      have hb' := hmle b hb
      omega
    have hBcard : B.card = A.card := Finset.card_image_of_injOn hBinj
    have h1B : 1 ∈ B := by
      refine Finset.mem_image.mpr ⟨m, hmMem, ?_⟩
      omega
    have hBIcc : B ⊆ Finset.Icc 1 N := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have haIcc := Finset.mem_Icc.mp (hsub ha)
      have hma := hmle a ha
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let C : Finset {i : ℕ // i ∈ zeroNeighborhoodVerts X N} :=
      (zeroNeighborhoodVerts X N).attach.filter (fun u ↦ u.1 + 1 ∈ B)
    have hCclique : (zeroNeighborhoodGraph X N).IsClique (C : Set _) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      refine ⟨huv, ?_, ?_⟩
      · have hne : v.1 + 1 ≠ u.1 + 1 := fun h ↦ huv (Subtype.ext (by omega)).symm
        have hdiff := hBfree (v.1 + 1) hv.2 (u.1 + 1) hu.2 hne
        have hsub' : ((v.1 + 1 : ℕ) : ℤ) - ((u.1 + 1 : ℕ) : ℤ) = (v.1 : ℤ) - (u.1 : ℤ) := by
          omega
        rwa [← hsub']
      · have hne : u.1 + 1 ≠ v.1 + 1 := fun h ↦ huv (Subtype.ext (by omega))
        have hdiff := hBfree (u.1 + 1) hu.2 (v.1 + 1) hv.2 hne
        have hsub' : ((u.1 + 1 : ℕ) : ℤ) - ((v.1 + 1 : ℕ) : ℤ) = (u.1 : ℤ) - (v.1 : ℤ) := by
          omega
        rwa [← hsub']
    have himg : C.image (fun u ↦ u.1 + 1) = B.erase 1 := by
      ext x
      rw [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Finset.mem_filter] at hu
        have hu1 := ((mem_zeroNeighborhoodVerts_iff X N u.1).mp u.2).1
        exact ⟨by omega, hu.2⟩
      · rintro ⟨hxne, hxB⟩
        have hxIcc := Finset.mem_Icc.mp (hBIcc hxB)
        have hpos : (x - 1 : ℕ) ∈ zeroNeighborhoodVerts X N := by
          rw [mem_zeroNeighborhoodVerts_iff]
          refine ⟨by omega, by omega, ?_, ?_⟩
          · have hdiff := hBfree x hxB 1 h1B hxne
            have hsub' : (x : ℤ) - (1 : ℤ) = ((x - 1 : ℕ) : ℤ) := by omega
            rwa [← hsub']
          · have hdiff := hBfree 1 h1B x hxB hxne.symm
            have hsub' : (1 : ℤ) - (x : ℤ) = -((x - 1 : ℕ) : ℤ) := by omega
            rwa [← hsub']
        refine ⟨⟨x - 1, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
        · dsimp only
          have hxadd : (x - 1) + 1 = x := by omega
          rwa [hxadd]
        · dsimp only; omega
    have hinjC : Function.Injective (fun u : {i : ℕ // i ∈ zeroNeighborhoodVerts X N} ↦ u.1 + 1) :=
      fun u v heq ↦ by dsimp only at heq; exact Subtype.ext (by omega)
    have hCcard : C.card + 1 = B.card := by
      rw [← Finset.card_image_of_injective C hinjC, himg]
      exact Finset.card_erase_add_one h1B
    have hCle : C.card ≤ (zeroNeighborhoodGraph X N).cliqueNum := hCclique.card_le_cliqueNum
    omega
  · obtain ⟨C, hC⟩ := (zeroNeighborhoodGraph X N).exists_isNClique_cliqueNum
    obtain ⟨hsub, hcard, hfree⟩ := isDiffFree_insert_one_image_succ_of_isClique hN hC.isClique
    have hle := card_le_forbidDiffMax hsub hfree
    rw [hcard, hC.card_eq] at hle
    omega

end ZeroNeighborhoodGraph

section MaxCliqueCascade

/-- Top-down cascade invariance: if `1 ≤ N` and `C` is a maximum clique in
`zeroNeighborhoodGraph X N`, letting `N' = max(C)` (or `0` when `C` is empty), then for every
`n` with `N' + 1 ≤ n ≤ N`, `D(X, n) = C.card + 1` and `insert 1 (C.image (fun u ↦ u.1 + 1))` is
an `X`-set in `Finset.Icc 1 n` of cardinality `C.card + 1`. -/
theorem forbidDiffMax_eq_of_isMaximumClique_zeroNeighborhoodGraph {X : Set ℤ} {N : ℕ}
    (hN : 1 ≤ N) {C : Finset {i : ℕ // i ∈ zeroNeighborhoodVerts X N}}
    (hC : (zeroNeighborhoodGraph X N).IsMaximumClique C) {n : ℕ}
    (hlo : (if h : C.Nonempty then (C.max' h).1 else 0) + 1 ≤ n) (hn : n ≤ N) :
    forbidDiffMax X n = C.card + 1 ∧
      insert 1 (C.image (fun u ↦ u.1 + 1)) ⊆ Finset.Icc 1 n ∧
      (insert 1 (C.image (fun u ↦ u.1 + 1))).card = C.card + 1 ∧
      IsDiffFreeFinset X (insert 1 (C.image (fun u ↦ u.1 + 1))) := by
  obtain ⟨_, hcard, hfree⟩ := isDiffFree_insert_one_image_succ_of_isClique hN hC.isClique
  have hsubn : insert 1 (C.image (fun u ↦ u.1 + 1)) ⊆ Finset.Icc 1 n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hximg
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hximg
      have hne : C.Nonempty := ⟨u, huC⟩
      have hule : u ≤ C.max' hne := Finset.le_max' C u huC
      have hmaxeq : (if h : C.Nonempty then (C.max' h).1 else 0) = (C.max' hne).1 :=
        dite_eq_left hne
      rw [hmaxeq] at hlo
      have hu1 := ((mem_zeroNeighborhoodVerts_iff X N u.1).mp u.2).1
      have huval : u.1 ≤ (C.max' hne).1 := hule
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨?_, hsubn, hcard, hfree⟩
  apply le_antisymm
  · have hmono : forbidDiffMax X n ≤ forbidDiffMax X N := forbidDiffMax_mono X hn
    rw [forbidDiffMax_eq_one_add_cliqueNum_zeroNeighborhoodGraph hN] at hmono
    rw [← (zeroNeighborhoodGraph X N).maximumClique_card_eq_cliqueNum C hC] at hmono
    omega
  · have hle := card_le_forbidDiffMax hsubn hfree
    omega

/-- Strict descent of `MaxCliqueCascade`: for `1 ≤ N` and any nonempty vertex finset
`C : Finset {i : ℕ // i ∈ zeroNeighborhoodVerts X N}`, `(C.max' h).1 < N`. -/
theorem max_zeroNeighborhood_lt {X : Set ℤ} {N : ℕ} (hN : 1 ≤ N)
    {C : Finset {i : ℕ // i ∈ zeroNeighborhoodVerts X N}} (h : C.Nonempty) :
    (C.max' h).1 < N := by
  have hmem := (mem_zeroNeighborhoodVerts_iff X N (C.max' h).1).mp (C.max' h).2
  exact lt_of_le_of_lt hmem.2.1 (Nat.sub_lt hN zero_lt_one)

end MaxCliqueCascade

section OptimalSetsAndSmallRange

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

private def checkDiffList (L bad : List ℕ) : Bool :=
  isStrictInc L &&
    L.all (fun a ↦ L.all (fun b ↦ if b < a then !decide (a - b ∈ bad) else true))

private lemma isStrictInc_cons_forall {a : ℕ} {l : List ℕ}
    (h : isStrictInc (a :: l) = true) : ∀ b ∈ l, a < b := by
  induction l generalizing a with
  | nil => intro b hb; simp at hb
  | cons x xs ih =>
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact h.1
    · exact lt_trans h.1 (ih h.2 b hb')

private lemma nodup_of_isStrictInc {l : List ℕ} (h : isStrictInc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha ↦ lt_irrefl a (isStrictInc_cons_forall h a ha), ih ?_⟩
    cases rest with
    | nil => rfl
    | cons b xs =>
      simp only [isStrictInc, Bool.and_eq_true] at h
      exact h.2

private lemma isDiffFreeFinset_of_checkDiffList {X : Set ℤ} {L bad : List ℕ}
    (hpos : ∀ z ∈ X, 0 < z) (M : ℕ)
    (hbound : ∀ x ∈ L, x ≤ M)
    (hbad : ∀ z ∈ X, z ≤ (M : ℤ) → z.toNat ∈ bad)
    (hcheck : checkDiffList L bad = true) :
    IsDiffFreeFinset X L.toFinset := by
  simp only [checkDiffList, Bool.and_eq_true, List.all_eq_true] at hcheck
  intro a ha b hb _ hx
  rw [List.mem_toFinset] at ha hb
  have hzpos : 0 < (a : ℤ) - (b : ℤ) := hpos _ hx
  have hba : b < a := by omega
  have hleM : (a : ℤ) - (b : ℤ) ≤ (M : ℤ) := by
    have haM := hbound a ha
    omega
  have hmem : ((a : ℤ) - (b : ℤ)).toNat ∈ bad := hbad _ hx hleM
  have htoNat : ((a : ℤ) - (b : ℤ)).toNat = a - b := by
    have hcast : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
    rw [hcast, Int.toNat_natCast]
  rw [htoNat] at hmem
  have hforb := hcheck.2 a ha b hb
  rw [ite_eq_left hba, Bool.not_eq_true', decide_eq_false_iff_not] at hforb
  exact hforb hmem

private def sqList16 : List ℕ :=
  [1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256]

private lemma sqList16_check :
    (List.range 17).all (fun k ↦ if 0 < k then decide (k * k ∈ sqList16) else true) = true := by
  decide

private lemma posSquare_toNat_mem_sqList16 {z : ℤ} (hz : z ∈ posSquareSet)
    (hle : z ≤ ((269 : ℕ) : ℤ)) :
    z.toNat ∈ sqList16 := by
  obtain ⟨n, hn, rfl⟩ := (mem_posSquareSet_iff z).mp hz
  have hnlt : n < 17 := by
    by_contra hge
    have hn17 : (17 : ℤ) ≤ (n : ℤ) := by omega
    norm_num at hle
    nlinarith
  have hcheck := List.all_eq_true.mp sqList16_check n (List.mem_range.mpr hnlt)
  rw [ite_eq_left hn, decide_eq_true_eq] at hcheck
  have hcast : ((n : ℤ) ^ 2).toNat = n * n := by
    have hsq : (n : ℤ) ^ 2 = ((n * n : ℕ) : ℤ) := by push_cast; ring
    rw [hsq, Int.toNat_natCast]
  rwa [hcast]

/-- Highlighted 54-element square-difference-free subset of `{1, ..., 269}` (reported optimal up to
`N = 282` via external `MaxCliqueDyn` computation; Lean verifies membership, cardinality,
difference-freeness, and `54 ≤ D(S, n)` for `n ≥ 269`). -/
def sqOptimal269 : Finset ℕ :=
  {1, 4, 6, 9, 11, 14, 16, 21, 28, 33, 38, 48, 51, 59, 66, 72, 79, 86, 89, 94, 96, 107, 113,
   118, 124, 126, 131, 139, 144, 146, 152, 157, 163, 174, 176, 181, 184, 191, 204, 211, 214,
   219, 222, 232, 237, 242, 249, 254, 256, 259, 261, 264, 266, 269}

/-- Definitional unfolding of `sqOptimal269`. -/
theorem sqOptimal269_def :
    sqOptimal269 =
      {1, 4, 6, 9, 11, 14, 16, 21, 28, 33, 38, 48, 51, 59, 66, 72, 79, 86, 89, 94, 96, 107,
       113, 118, 124, 126, 131, 139, 144, 146, 152, 157, 163, 174, 176, 181, 184, 191, 204,
       211, 214, 219, 222, 232, 237, 242, 249, 254, 256, 259, 261, 264, 266, 269} :=
  rfl

private def sqOptimal269List : List ℕ :=
  [1, 4, 6, 9, 11, 14, 16, 21, 28, 33, 38, 48, 51, 59, 66, 72, 79, 86, 89, 94, 96, 107, 113,
   118, 124, 126, 131, 139, 144, 146, 152, 157, 163, 174, 176, 181, 184, 191, 204, 211, 214,
   219, 222, 232, 237, 242, 249, 254, 256, 259, 261, 264, 266, 269]

private lemma sqOptimal269_eq_toFinset : sqOptimal269 = sqOptimal269List.toFinset := by
  rw [sqOptimal269_def, sqOptimal269List]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

private lemma sqOptimal269List_bounds :
    sqOptimal269List.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 269)) = true := by
  decide

private lemma sqOptimal269List_checkDiff :
    checkDiffList sqOptimal269List sqList16 = true := by
  decide

/-- Every element of `sqOptimal269` lies in `Finset.Icc 1 269`. -/
theorem sqOptimal269_subset : sqOptimal269 ⊆ Finset.Icc 1 269 := by
  rw [sqOptimal269_eq_toFinset]
  intro x hx
  rw [List.mem_toFinset] at hx
  have h := List.all_eq_true.mp sqOptimal269List_bounds x hx
  rw [decide_eq_true_eq] at h
  exact Finset.mem_Icc.mpr h

/-- The set `sqOptimal269` has cardinality `54`. -/
theorem sqOptimal269_card : sqOptimal269.card = 54 := by
  rw [sqOptimal269_eq_toFinset]
  have hchk := sqOptimal269List_checkDiff
  rw [checkDiffList, Bool.and_eq_true] at hchk
  rw [List.toFinset_card_of_nodup (nodup_of_isStrictInc hchk.1)]
  rfl

/-- `sqOptimal269` has no positive-square differences. -/
theorem isDiffFreeFinset_sqOptimal269 : IsDiffFreeFinset posSquareSet sqOptimal269 := by
  rw [sqOptimal269_eq_toFinset]
  refine isDiffFreeFinset_of_checkDiffList (fun _ hz ↦ pos_of_mem_posSquareSet hz)
    269 (fun x hx ↦ ?_) (fun _ hz hle ↦ posSquare_toNat_mem_sqList16 hz hle)
    sqOptimal269List_checkDiff
  have h := List.all_eq_true.mp sqOptimal269List_bounds x hx
  exact (decide_eq_true_eq.mp h).2

/-- Lower bound `54 ≤ D(S, n)` for every `n ≥ 269`. -/
theorem fiftyFour_le_forbidDiffMax_posSquareSet {n : ℕ} (hn : 269 ≤ n) :
    54 ≤ forbidDiffMax posSquareSet n := by
  rw [← sqOptimal269_card]
  exact card_le_forbidDiffMax (sqOptimal269_subset.trans (Finset.Icc_subset_Icc_right hn))
    isDiffFreeFinset_sqOptimal269

private def primesUpTo302 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293]

private def smallDivides (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any (fun p ↦ decide (p < n) && (n % p == 0))

private def primeCheck302 (n : ℕ) : Bool :=
  decide (n < 2) || smallDivides n || decide (n ∈ primesUpTo302)

private lemma primeCheck302_0 : (List.range 80).all primeCheck302 = true := by decide

private lemma primeCheck302_1 :
    (List.range 80).all (fun k ↦ primeCheck302 (k + 80)) = true := by decide

private lemma primeCheck302_2 :
    (List.range 80).all (fun k ↦ primeCheck302 (k + 160)) = true := by decide

private lemma primeCheck302_3 :
    (List.range 65).all (fun k ↦ primeCheck302 (k + 240)) = true := by decide

private lemma smallDivides_false_of_prime {p : ℕ} (hp : p.Prime) : smallDivides p = false := by
  by_contra htrue
  simp only [smallDivides, Bool.not_eq_false, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at htrue
  obtain ⟨q, hqmem, hqlt, hqmod⟩ := htrue
  have hq2 : 2 ≤ q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hqmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega

private lemma mem_primesUpTo302_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 305) :
    p ∈ primesUpTo302 := by
  have hchk : primeCheck302 p = true := by
    by_cases h1 : p < 80
    · exact List.all_eq_true.mp primeCheck302_0 p (List.mem_range.mpr h1)
    · by_cases h2 : p < 160
      · have h := List.all_eq_true.mp primeCheck302_1 (p - 80) (List.mem_range.mpr (by omega))
        have hadd : p - 80 + 80 = p := by omega
        rwa [hadd] at h
      · by_cases h3 : p < 240
        · have h := List.all_eq_true.mp primeCheck302_2 (p - 160) (List.mem_range.mpr (by omega))
          have hadd : p - 160 + 160 = p := by omega
          rwa [hadd] at h
        · have h := List.all_eq_true.mp primeCheck302_3 (p - 240) (List.mem_range.mpr (by omega))
          have hadd : p - 240 + 240 = p := by omega
          rwa [hadd] at h
  simp only [primeCheck302, Bool.or_eq_true, decide_eq_true_eq, smallDivides_false_of_prime hp,
    Bool.false_eq_true, or_false] at hchk
  exact hchk.resolve_left (by have := hp.two_le; omega)

private lemma pos_of_mem_primeSubOne {z : ℤ} (hz : z ∈ shiftSet primeSet (-1)) : 0 < z := by
  obtain ⟨p, hp, hsub⟩ := (mem_primeSet_iff (z - -1)).mp
    ((mem_shiftSet_sub_iff primeSet (-1) z).mp hz)
  have hp2 : 2 ≤ p := hp.two_le
  omega

private lemma primeSubOne_toNat_mem {z : ℤ} (hz : z ∈ shiftSet primeSet (-1))
    (hle : z ≤ ((302 : ℕ) : ℤ)) :
    z.toNat ∈ primesUpTo302.map (· - 1) := by
  obtain ⟨p, hp, hsub⟩ := (mem_primeSet_iff (z - -1)).mp
    ((mem_shiftSet_sub_iff primeSet (-1) z).mp hz)
  have hzpos : 0 < z := pos_of_mem_primeSubOne hz
  have hmem_p : p ∈ primesUpTo302 := mem_primesUpTo302_of_prime hp (by omega)
  have htoNat : z.toNat = p - 1 := by omega
  rw [htoNat]
  exact List.mem_map.mpr ⟨p, hmem_p, rfl⟩

/-- Highlighted 24-element `(ℙ - 1)`-difference-free subset of `{1, ..., 302}` (reported optimal
up to `N = 488` via external `MaxCliqueDyn` computation; Lean verifies membership, cardinality,
difference-freeness, and `24 ≤ D(ℙ - 1, n)` for `n ≥ 302`). -/
def pm1Optimal302 : Finset ℕ :=
  {1, 4, 57, 60, 65, 68, 91, 94, 141, 144, 155, 158, 175, 178, 189, 192, 209, 212, 265, 268,
   273, 276, 299, 302}

/-- Definitional unfolding of `pm1Optimal302`. -/
theorem pm1Optimal302_def :
    pm1Optimal302 =
      {1, 4, 57, 60, 65, 68, 91, 94, 141, 144, 155, 158, 175, 178, 189, 192, 209, 212, 265,
       268, 273, 276, 299, 302} :=
  rfl

private def pm1Optimal302List : List ℕ :=
  [1, 4, 57, 60, 65, 68, 91, 94, 141, 144, 155, 158, 175, 178, 189, 192, 209, 212, 265, 268,
   273, 276, 299, 302]

private lemma pm1Optimal302_eq_toFinset : pm1Optimal302 = pm1Optimal302List.toFinset := by
  rw [pm1Optimal302_def, pm1Optimal302List]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]

private lemma pm1Optimal302List_bounds :
    pm1Optimal302List.all (fun x ↦ decide (1 ≤ x ∧ x ≤ 302)) = true := by
  decide

private lemma pm1Optimal302List_checkDiff :
    checkDiffList pm1Optimal302List (primesUpTo302.map (· - 1)) = true := by
  decide

/-- Every element of `pm1Optimal302` lies in `Finset.Icc 1 302`. -/
theorem pm1Optimal302_subset : pm1Optimal302 ⊆ Finset.Icc 1 302 := by
  rw [pm1Optimal302_eq_toFinset]
  intro x hx
  rw [List.mem_toFinset] at hx
  have h := List.all_eq_true.mp pm1Optimal302List_bounds x hx
  rw [decide_eq_true_eq] at h
  exact Finset.mem_Icc.mpr h

/-- The set `pm1Optimal302` has cardinality `24`. -/
theorem pm1Optimal302_card : pm1Optimal302.card = 24 := by
  rw [pm1Optimal302_eq_toFinset]
  have hchk := pm1Optimal302List_checkDiff
  rw [checkDiffList, Bool.and_eq_true] at hchk
  rw [List.toFinset_card_of_nodup (nodup_of_isStrictInc hchk.1)]
  rfl

/-- `pm1Optimal302` has no `(ℙ - 1)` differences. -/
theorem isDiffFreeFinset_pm1Optimal302 :
    IsDiffFreeFinset (shiftSet primeSet (-1)) pm1Optimal302 := by
  rw [pm1Optimal302_eq_toFinset]
  refine isDiffFreeFinset_of_checkDiffList (fun _ hz ↦ pos_of_mem_primeSubOne hz)
    302 (fun x hx ↦ ?_) (fun _ hz hle ↦ primeSubOne_toNat_mem hz hle)
    pm1Optimal302List_checkDiff
  have h := List.all_eq_true.mp pm1Optimal302List_bounds x hx
  exact (decide_eq_true_eq.mp h).2

/-- Lower bound `24 ≤ D(ℙ - 1, n)` for every `n ≥ 302`. -/
theorem twentyFour_le_forbidDiffMax_primeSubOne {n : ℕ} (hn : 302 ≤ n) :
    24 ≤ forbidDiffMax (shiftSet primeSet (-1)) n := by
  rw [← pm1Optimal302_card]
  exact card_le_forbidDiffMax (pm1Optimal302_subset.trans (Finset.Icc_subset_Icc_right hn))
    isDiffFreeFinset_pm1Optimal302

private def sqCert12 : UBCert :=
  .branch 1
    (.leaf [24, 192, 768, 2048])
    (.branch 4 (.leaf [68, 2176, 1536]) (.leaf [513, 12, 96, 384, 3072]))

private lemma sqCert12_check :
    checkUBCert (maskFromDiffs [1, 4, 9]) (initMask 12) 5 sqCert12 = true := by
  decide

private lemma sq12_checkDiff :
    checkDiffList [1, 4, 6, 9, 11] sqList16 = true := by
  decide

/-- Exact small-range value `D(S, 12) = 5`, witnessed by `{1, 4, 6, 9, 11}`. -/
theorem forbidDiffMax_posSquareSet_twelve : forbidDiffMax posSquareSet 12 = 5 := by
  apply le_antisymm
  · rw [forbidDiffMax_le_iff]
    intro A hsub hfree
    refine card_le_of_checkUBCert (by omega) hsub ?_ sqCert12_check
    intro a ha b hb hab d hd heq
    have hdmem : (d : ℤ) ∈ posSquareSet := by
      rw [mem_posSquareSet_iff]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨1, by decide, by norm_num⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨2, by decide, by norm_num⟩
        · rcases List.mem_singleton.mp hd with rfl
          exact ⟨3, by decide, by norm_num⟩
    exact hfree a ha b hb hab (heq ▸ hdmem)
  · have hEq : ({1, 4, 6, 9, 11} : Finset ℕ) = ([1, 4, 6, 9, 11] : List ℕ).toFinset := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    have hsub : ({1, 4, 6, 9, 11} : Finset ℕ) ⊆ Finset.Icc 1 12 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      omega
    have hfree : IsDiffFreeFinset posSquareSet {1, 4, 6, 9, 11} := by
      rw [hEq]
      refine isDiffFreeFinset_of_checkDiffList (fun _ hz ↦ pos_of_mem_posSquareSet hz)
        269 (fun x hx ↦ ?_) (fun _ hz hle ↦ posSquare_toNat_mem_sqList16 hz hle) sq12_checkDiff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    have hcard : ({1, 4, 6, 9, 11} : Finset ℕ).card = 5 := by decide
    rw [← hcard]
    exact card_le_forbidDiffMax hsub hfree

private lemma pm1Cert12_check :
    checkUBCert (maskFromDiffs [1, 2, 4, 6, 10]) (initMask 12) 4
      (.leaf [7, 56, 448, 3584]) = true := by
  decide

private lemma pm12_checkDiff :
    checkDiffList [1, 4, 9, 12] (primesUpTo302.map (· - 1)) = true := by
  decide

/-- Exact small-range value `D(ℙ - 1, 12) = 4`, witnessed by `{1, 4, 9, 12}`. -/
theorem forbidDiffMax_primeSubOne_twelve :
    forbidDiffMax (shiftSet primeSet (-1)) 12 = 4 := by
  apply le_antisymm
  · rw [forbidDiffMax_le_iff]
    intro A hsub hfree
    refine card_le_of_checkUBCert (by omega) hsub ?_ pm1Cert12_check
    intro a ha b hb hab d hd heq
    have hdmem : (d : ℤ) ∈ shiftSet primeSet (-1) := by
      rw [mem_shiftSet_sub_iff, mem_primeSet_iff]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨2, by decide, by norm_num⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨3, by decide, by norm_num⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨5, by decide, by norm_num⟩
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact ⟨7, by decide, by norm_num⟩
            · rcases List.mem_singleton.mp hd with rfl
              exact ⟨11, by decide, by norm_num⟩
    exact hfree a ha b hb hab (heq ▸ hdmem)
  · have hEq : ({1, 4, 9, 12} : Finset ℕ) = ([1, 4, 9, 12] : List ℕ).toFinset := by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    have hsub : ({1, 4, 9, 12} : Finset ℕ) ⊆ Finset.Icc 1 12 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      omega
    have hfree : IsDiffFreeFinset (shiftSet primeSet (-1)) {1, 4, 9, 12} := by
      rw [hEq]
      refine isDiffFreeFinset_of_checkDiffList (fun _ hz ↦ pos_of_mem_primeSubOne hz)
        302 (fun x hx ↦ ?_) (fun _ hz hle ↦ primeSubOne_toNat_mem hz hle) pm12_checkDiff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    have hcard : ({1, 4, 9, 12} : Finset ℕ).card = 4 := by decide
    rw [← hcard]
    exact card_le_forbidDiffMax hsub hfree

end OptimalSetsAndSmallRange

section GreedyBound

private lemma greedy_coloring_Icc (X : Set ℤ) (N : ℕ) :
    let S := @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
      (Finset.Icc 1 (N - 1))
    ∀ M ≤ N, ∃ c : ℕ → Fin (S.card + 1),
      ∀ a ∈ Finset.Icc 1 M, ∀ b ∈ Finset.Icc 1 M, a ≠ b → c a = c b →
        (a : ℤ) - (b : ℤ) ∉ X := by
  intro S M hMN
  induction M with
  | zero =>
    refine ⟨fun _ ↦ 0, fun a ha ↦ ?_⟩
    simp at ha
  | succ M ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hMN)
    let used : Finset (Fin (S.card + 1)) := S.image (fun d ↦ c (M + 1 - d))
    have hlt : used.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by
      calc used.card ≤ S.card := Finset.card_image_le
        _ < S.card + 1 := Nat.lt_succ_self S.card
        _ = (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
    have hrem : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hle : used.card ≤ (Finset.univ : Finset (Fin (S.card + 1))).card := hlt.le
      have hsdiff : (Finset.univ \ used).card =
          (Finset.univ : Finset (Fin (S.card + 1))).card - used.card := by
        rw [Finset.card_sdiff]
        simp
      omega
    obtain ⟨col, hcol⟩ := hrem
    rw [Finset.mem_sdiff] at hcol
    have hcol_not : col ∉ used := hcol.2
    refine ⟨fun x ↦ if x = M + 1 then col else c x, fun a ha b hb hab heq hx ↦ ?_⟩
    rw [Finset.mem_Icc] at ha hb
    by_cases haM : a = M + 1
    · subst haM
      have hbM : b ≤ M := by omega
      have hcol_eq : col = c b := by simpa [show b ≠ M + 1 by omega] using heq
      let d : ℕ := M + 1 - b
      have hdS : d ∈ S := by
        rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, Or.inl ?_⟩
        have hsub : (d : ℤ) = ((M + 1 : ℕ) : ℤ) - (b : ℤ) := by omega
        rwa [hsub]
      have hbad : c (M + 1 - d) ∈ used := Finset.mem_image_of_mem _ hdS
      have hsubd : M + 1 - d = b := by omega
      rw [hsubd, ← hcol_eq] at hbad
      exact hcol_not hbad
    · by_cases hbM : b = M + 1
      · subst hbM
        have haM' : a ≤ M := by omega
        have hcol_eq : c a = col := by simpa [haM] using heq
        let d : ℕ := M + 1 - a
        have hdS : d ∈ S := by
          rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
          have hsub : -(d : ℤ) = (a : ℤ) - ((M + 1 : ℕ) : ℤ) := by omega
          rwa [hsub]
        have hbad : c (M + 1 - d) ∈ used := Finset.mem_image_of_mem _ hdS
        have hsubd : M + 1 - d = a := by omega
        rw [hsubd, hcol_eq] at hbad
        exact hcol_not hbad
      · have heq' : c a = c b := by simpa [haM, hbM] using heq
        exact hc a (Finset.mem_Icc.mpr ⟨ha.1, by omega⟩) b (Finset.mem_Icc.mpr ⟨hb.1, by omega⟩)
          hab heq' hx

/-- Greedy coloring lower bound on `D(X, N)` for arbitrary `X : Set ℤ`:
`N ≤ (|{n ∈ {1, ..., N - 1} : n ∈ X ∨ -n ∈ X}| + 1) * D(X, N)`. -/
theorem greedy_forbidDiffMax_symm_le (X : Set ℤ) (N : ℕ) :
    N ≤ ((@Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
      (Finset.Icc 1 (N - 1))).card + 1) * forbidDiffMax X N := by
  let S := @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
    (Finset.Icc 1 (N - 1))
  obtain ⟨c, hc⟩ := greedy_coloring_Icc X N N le_rfl
  have hfib : (Finset.Icc 1 N).card =
      ∑ col : Fin (S.card + 1), ((Finset.Icc 1 N).filter (fun a ↦ c a = col)).card := by
    simpa [Finset.mem_univ, true_and] using
      Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)
  have hbound : ∀ col : Fin (S.card + 1),
      ((Finset.Icc 1 N).filter (fun a ↦ c a = col)).card ≤ forbidDiffMax X N := by
    intro col
    refine card_le_forbidDiffMax (Finset.filter_subset _ _) ?_
    intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    exact hc a ha.1 b hb.1 hab (ha.2.trans hb.2.symm)
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  calc N = (Finset.Icc 1 N).card := hIcc.symm
    _ = ∑ col : Fin (S.card + 1), ((Finset.Icc 1 N).filter (fun a ↦ c a = col)).card := hfib
    _ ≤ ∑ _col : Fin (S.card + 1), forbidDiffMax X N :=
        Finset.sum_le_sum fun col _ ↦ hbound col
    _ = (S.card + 1) * forbidDiffMax X N := by simp

/-- Greedy coloring lower bound on `D(X, N)` for nonnegative `X ⊆ ℤ` (`∀ z ∈ X, 0 ≤ z`):
`N ≤ (|{n ∈ {1, ..., N - 1} : n ∈ X}| + 1) * D(X, N)`. -/
theorem greedy_forbidDiffMax_le {X : Set ℤ} (hX : ∀ z ∈ X, (0 : ℤ) ≤ z) (N : ℕ) :
    N ≤ ((@Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X) (Classical.decPred _)
      (Finset.Icc 1 (N - 1))).card + 1) * forbidDiffMax X N := by
  have hfilter :
      @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
        (Finset.Icc 1 (N - 1)) =
      @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X) (Classical.decPred _) (Finset.Icc 1 (N - 1)) := by
    ext n
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmem | hneg⟩
      · exact ⟨⟨hn1, hnN⟩, hmem⟩
      · have hle := hX _ hneg
        omega
    · rintro ⟨hIcc, hmem⟩
      exact ⟨hIcc, Or.inl hmem⟩
  rw [← hfilter]
  exact greedy_forbidDiffMax_symm_le X N

/-- Fractional greedy lower bound on `D(X, N)` for arbitrary `X : Set ℤ` and `0 < N`. -/
theorem greedy_forbidDiffMax_symm_div_le (X : Set ℤ) (N : ℕ) (hN : 0 < N) :
    ((N : ℝ) - 1) /
      (((@Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
        (Finset.Icc 1 N)).card : ℝ) + 1) ≤ (forbidDiffMax X N : ℝ) := by
  let S1 := @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
    (Finset.Icc 1 (N - 1))
  let S2 := @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
    (Finset.Icc 1 N)
  have hsub : S1 ⊆ S2 := by
    intro n hn
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have hcard : S1.card ≤ S2.card := Finset.card_le_card hsub
  have hnat : N ≤ (S2.card + 1) * forbidDiffMax X N :=
    (greedy_forbidDiffMax_symm_le X N).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1))
  have hreal : (N : ℝ) ≤ ((S2.card : ℝ) + 1) * (forbidDiffMax X N : ℝ) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < (S2.card : ℝ) + 1 := by positivity
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hden]
  linarith

/-- Greedy lower bound for nonnegative `X ⊆ ℤ` (`∀ z ∈ X, 0 ≤ z`) and `0 < N`:
`(N - 1) / (|X ∩ [N]| + 1) ≤ D(X, N)`. -/
theorem greedy_forbidDiffMax_div_le {X : Set ℤ} (hX : ∀ z ∈ X, (0 : ℤ) ≤ z) (N : ℕ)
    (hN : 0 < N) :
    ((N : ℝ) - 1) /
      (((@Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X) (Classical.decPred _)
        (Finset.Icc 1 N)).card : ℝ) + 1) ≤ (forbidDiffMax X N : ℝ) := by
  have hfilter :
      @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X ∨ -(n : ℤ) ∈ X) (Classical.decPred _)
        (Finset.Icc 1 N) =
      @Finset.filter ℕ (fun n ↦ (n : ℤ) ∈ X) (Classical.decPred _) (Finset.Icc 1 N) := by
    ext n
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmem | hneg⟩
      · exact ⟨⟨hn1, hnN⟩, hmem⟩
      · have hle := hX _ hneg
        omega
    · rintro ⟨hIcc, hmem⟩
      exact ⟨hIcc, Or.inl hmem⟩
  rw [← hfilter]
  exact greedy_forbidDiffMax_symm_div_le X N hN

end GreedyBound

end Papers.arxiv_2508_03650
