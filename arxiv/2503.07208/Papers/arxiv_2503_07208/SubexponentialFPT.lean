module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_07208.ColoredDP
public import Papers.arxiv_2503_07208.IrrelevantVertex
public import Papers.arxiv_2503_07208.TerminalReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 6 & 7 Synthesis: Quadratic Vertex Kernel and Subexponential FPT Algorithms

This module synthesizes the end-to-end algorithmic results of Sections 6 and 7 of Jana, Kanesh,
Kundu, Lokshtanov, and Saurabh (`arXiv:2503.07208v1`) under standard Lean axioms:

1. **Equivalence transport across vertex bijections (`Digraph.mapEquiv`)**:
   `isSAcyclic_mapEquiv_iff`, `isSubsetFASTRevYes_mapEquiv_iff`, and `isSubsetFASTYes_mapEquiv_iff`,
   together with computable bijections `orderEquivFin` and `finEraseEquiv`.
2. **Constructive polynomial-step quadratic vertex kernel (`\label{theo:fastkernel}`,
   `main.tex:337-339, 1513-1542`)**:
   `KernelInstance`, `kernelizeSubsetFAST`, and `theo_fastkernel`, interleaving the Section-4
   terminal reducer `reduceTerminalsWithSteps` (Reduction Rules 1–5 + conflict-packing and König
   matching checks) with the Section-5/6 reducer `reduceIrrelevantAndClasses` (Reduction Rules 6–9 +
   potential-guided arc swaps + irrelevant-vertex deletion) in at most
   `(|V| + 1) * (|V|^3 + 3 * (k.toNat + 1) * (|V| + 1) + 1)` polynomial steps to produce an
   equivalent tournament `(T', S', k')` on `Fin n'` (`1 ≤ n' ≤ 30 * k.toNat ^ 2 + 40 * k.toNat + 7`,
   `k' ≤ k`).
3. **Randomized subexponential FPT algorithm `ALGO_SFAST` (`\label{theo:sfast}`,
   `main.tex:1560-1581, 1806-1814`)**:
   `algoSFASTColorCount`, `algoSFASTTrialOnKernel`, `algoSFASTTrial`, `algoSFASTTrial_sound`,
   `algoSFAST_success_prob_ge`, and `theo_sfast`, combining `kernelizeSubsetFAST`,
   `obs_goodcoloring`, and `decideColoredSubsetFAST` (`dpTransitionCount_le`) to achieve zero false
   positives, per-trial success probability at least `(2e)^(-√(k/8))` on Yes-instances, and expected
   work `≤ 128 * 2^(110 * √k * log(k + 2)) + poly(|V|, k)`.
4. **Deterministic subexponential FPT algorithm (`\label{theo:fast}`,
   `main.tex:379-381, 1556, 1825-1827`)**:
   executable decision procedure `decideSubsetFAST`, exact decision soundness and completeness
   `decideSubsetFAST_eq_true_iff`, and explicit deterministic work bound `theo_fast`
   (`≤ 128 * 2^(114 * √k * log(k + 2)) + poly(|V|, k)`), plus a concrete non-degenerate `Fin 5`
   intended-domain sanity witness `exists_intended_domain_subsetFAST_witness`.

## Main declarations

- `Papers.arxiv_2503_07208.KernelInstance`, `Papers.arxiv_2503_07208.kernelizeSubsetFAST`,
  `Papers.arxiv_2503_07208.theo_fastkernel` (`theo:fastkernel`)
- `Papers.arxiv_2503_07208.algoSFASTColorCount`, `Papers.arxiv_2503_07208.algoSFASTTrial`,
  `Papers.arxiv_2503_07208.algoSFASTTrial_sound`,
  `Papers.arxiv_2503_07208.algoSFAST_success_prob_ge`,
  `Papers.arxiv_2503_07208.theo_sfast` (`theo:sfast`)
- `Papers.arxiv_2503_07208.decideSubsetFAST`,
  `Papers.arxiv_2503_07208.decideSubsetFAST_eq_true_iff`,
  `Papers.arxiv_2503_07208.deterministicDPWork`,
  `Papers.arxiv_2503_07208.theo_fast` (`theo:fast`),
  `Papers.arxiv_2503_07208.exists_intended_domain_subsetFAST_witness`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 337–382, 1513–1585,
  1806–1828):
  - `\label{theo:fastkernel}` — `kernelizeSubsetFAST`, `theo_fastkernel`
  - `\label{fig:algo}`, `\label{theo:sfast}` — `algoSFASTTrial`, `algoSFASTTrial_sound`,
    `algoSFAST_success_prob_ge`, `theo_sfast`
  - `\label{theo:fast}` — `decideSubsetFAST`, `decideSubsetFAST_eq_true_iff`, `theo_fast`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Transport of `Subset-FAST` and `Subset-FAST-Rev` Along Vertex Bijections -/

section EquivTransport
variable {V W : Type*}

private lemma transGen_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {u v : W} :
    TransGen (D.mapEquiv e).Adj u v ↔ TransGen D.Adj (e.symm u) (e.symm v) := by
  constructor
  · intro h; induction h with
    | @single b hab => exact .single ((D.mapEquiv_adj e u b).mp hab)
    | @tail b d _ hbd ih => exact ih.tail ((D.mapEquiv_adj e b d).mp hbd)
  · intro h
    suffices ∀ x y : V, TransGen D.Adj x y → TransGen (D.mapEquiv e).Adj (e x) (e y) by
      simpa using this (e.symm u) (e.symm v) h
    intro x y hxy; induction hxy with
    | @single b hab => exact .single ((D.mapEquiv_adj e _ _).mpr (by simpa using hab))
    | @tail b d _ hbd ih => exact ih.tail ((D.mapEquiv_adj e _ _).mpr (by simpa using hbd))

/-- `$S$-acyclicity` is invariant under relabeling vertices along a bijection `e : V ≃ W`. -/
theorem isSAcyclic_mapEquiv_iff {D : Digraph V} (e : V ≃ W) {S : Set V} :
    IsSAcyclic (D.mapEquiv e) (e '' S) ↔ IsSAcyclic D S := by
  rw [isSAcyclic_iff_forall_not_transGen, isSAcyclic_iff_forall_not_transGen]
  constructor
  · intro h s hs htr
    exact h (e s) ⟨s, hs, rfl⟩ (transGen_mapEquiv_iff.mpr (by simpa using htr))
  · rintro h _ ⟨s, hs, rfl⟩ htr
    exact h s hs (by simpa using transGen_mapEquiv_iff.mp htr)

private lemma deleteArcs_mapEquiv (D : Digraph V) (e : V ≃ W) (F : Set (V × V)) :
    deleteArcs (D.mapEquiv e) (Prod.map e e '' F) = (deleteArcs D F).mapEquiv e := by
  ext u v
  simp only [deleteArcs_adj, Digraph.mapEquiv_adj, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_,
    fun hmem ↦ ⟨e.symm u, e.symm v, hmem, e.apply_symm_apply u, e.apply_symm_apply v⟩⟩
  rwa [← e.eq_symm_apply.mpr ha, ← e.eq_symm_apply.mpr hb]

private lemma reverseArcs_mapEquiv (D : Digraph V) (e : V ≃ W) (F : Set (V × V)) :
    reverseArcs (D.mapEquiv e) (Prod.map e e '' F) = (reverseArcs D F).mapEquiv e := by
  ext u v
  simp only [reverseArcs_adj, Digraph.mapEquiv_adj, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  have hpair : ∀ x y : W, (∃ a b, (a, b) ∈ F ∧ e a = x ∧ e b = y) ↔ (e.symm x, e.symm y) ∈ F :=
    fun x y ↦ ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by
        rwa [← e.eq_symm_apply.mpr ha, ← e.eq_symm_apply.mpr hb],
      fun h ↦ ⟨e.symm x, e.symm y, h, e.apply_symm_apply x, e.apply_symm_apply y⟩⟩
  rw [hpair v u, hpair u v]

/-- `IsSubsetFASTRevYes` is invariant under relabeling vertices along a bijection `e : V ≃ W`. -/
theorem isSubsetFASTRevYes_mapEquiv_iff {D : Digraph V} (e : V ≃ W) {S : Set V} {k : ℤ} :
    IsSubsetFASTRevYes (D.mapEquiv e) (e '' S) k ↔ IsSubsetFASTRevYes D S k := by
  have hinj : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
  have hinj_symm : Function.Injective (Prod.map e.symm e.symm) :=
    e.symm.injective.prodMap e.symm.injective
  constructor
  · rintro ⟨F', hF'fin, hF'k, hF'sub, hacyc'⟩
    let F := Prod.map e.symm e.symm '' F'
    have hFF' : Prod.map e e '' F = F' := by
      ext ⟨u, v⟩; simp only [F, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      exact ⟨fun ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, hu, hv⟩ ↦ by
        rw [e.apply_symm_apply] at hu hv; rwa [← hu, ← hv],
        fun huv ↦ ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩,
          e.apply_symm_apply u, e.apply_symm_apply v⟩⟩
    have hcard : F.ncard = F'.ncard := Set.ncard_image_of_injective F' hinj_symm
    refine ⟨F, hF'fin.image _, by omega, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨⟨u, v⟩, huv, heq⟩
      injection heq with ha hb; rw [← ha, ← hb]
      exact (D.mapEquiv_adj e u v).mp (hF'sub huv)
    · rw [← isSAcyclic_mapEquiv_iff e, ← reverseArcs_mapEquiv, hFF']; exact hacyc'
  · rintro ⟨F, hFfin, hFk, hFsub, hacyc⟩
    let F' := Prod.map e e '' F
    have hcard : F'.ncard = F.ncard := Set.ncard_image_of_injective F hinj
    refine ⟨F', hFfin.image _, by omega, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨⟨a, b⟩, hab, heq⟩
      injection heq with hu hv; rw [← hu, ← hv]
      exact (D.mapEquiv_adj e (e a) (e b)).mpr (by simpa using hFsub hab)
    · rw [reverseArcs_mapEquiv, isSAcyclic_mapEquiv_iff]; exact hacyc

/-- `IsSubsetFASTYes` is invariant under relabeling vertices along a bijection `e : V ≃ W`. -/
theorem isSubsetFASTYes_mapEquiv_iff {D : Digraph V} (e : V ≃ W) {S : Set V} {k : ℤ} :
    IsSubsetFASTYes (D.mapEquiv e) (e '' S) k ↔ IsSubsetFASTYes D S k := by
  have hinj : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
  have hinj_symm : Function.Injective (Prod.map e.symm e.symm) :=
    e.symm.injective.prodMap e.symm.injective
  constructor
  · rintro ⟨F', hF'fin, hF'k, hF'sub, hacyc'⟩
    let F := Prod.map e.symm e.symm '' F'
    have hFF' : Prod.map e e '' F = F' := by
      ext ⟨u, v⟩; simp only [F, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
      exact ⟨fun ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, hu, hv⟩ ↦ by
        rw [e.apply_symm_apply] at hu hv; rwa [← hu, ← hv],
        fun huv ↦ ⟨e.symm u, e.symm v, ⟨u, v, huv, rfl, rfl⟩,
          e.apply_symm_apply u, e.apply_symm_apply v⟩⟩
    have hcard : F.ncard = F'.ncard := Set.ncard_image_of_injective F' hinj_symm
    refine ⟨F, hF'fin.image _, by omega, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨⟨u, v⟩, huv, heq⟩
      injection heq with ha hb; rw [← ha, ← hb]
      exact (D.mapEquiv_adj e u v).mp (hF'sub huv)
    · rw [← isSAcyclic_mapEquiv_iff e, ← deleteArcs_mapEquiv, hFF']; exact hacyc'
  · rintro ⟨F, hFfin, hFk, hFsub, hacyc⟩
    let F' := Prod.map e e '' F
    have hcard : F'.ncard = F.ncard := Set.ncard_image_of_injective F hinj
    refine ⟨F', hFfin.image _, by omega, ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨⟨a, b⟩, hab, heq⟩
      injection heq with hu hv; rw [← hu, ← hv]
      exact (D.mapEquiv_adj e (e a) (e b)).mpr (by simpa using hFsub hab)
    · rw [deleteArcs_mapEquiv, isSAcyclic_mapEquiv_iff]; exact hacyc

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → ∀ (i : ℕ) (hi : i < L.length), L.idxOf (L[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp [List.idxOf_cons_self]
  | a :: rest, hnd, i + 1, hi => by
    have hnd' := List.nodup_cons.mp hnd
    have hne : a ≠ rest[i]'(Nat.lt_of_succ_lt_succ hi) := fun h ↦
      hnd'.1 (h.symm ▸ List.getElem_mem _)
    rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, idxOf_getElem_of_nodup hnd'.2 i]

/-- Computable bijection from any finite linearly ordered vertex type `V` to `Fin (Fintype.card V)`
induced by `Finset.univ.sort (· ≤ ·)`. -/
def orderEquivFin (V : Type*) [Fintype V] [LinearOrder V] : V ≃ Fin (Fintype.card V) :=
  let L := (Finset.univ : Finset V).sort (· ≤ ·)
  have hlen : L.length = Fintype.card V := Finset.length_sort (· ≤ ·)
  have hmem : ∀ v : V, v ∈ L := fun v ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v)
  have hnd : L.Nodup := Finset.sort_nodup _ _
  { toFun := fun v ↦ ⟨L.idxOf v, hlen ▸ List.idxOf_lt_length_of_mem (hmem v)⟩
    invFun := fun i ↦ L[i.val]'(hlen.symm ▸ i.isLt)
    left_inv := fun v ↦ List.getElem_idxOf (hlen ▸ List.idxOf_lt_length_of_mem (hmem v))
    right_inv := fun i ↦ Fin.ext (idxOf_getElem_of_nodup hnd i.val (hlen.symm ▸ i.isLt)) }

/-- Computable bijection `{u : Fin (m + 1) // u ≠ v} ≃ Fin m` contracting a deleted vertex `v`. -/
def finEraseEquiv {m : ℕ} (v : Fin (m + 1)) : {u : Fin (m + 1) // u ≠ v} ≃ Fin m where
  toFun u :=
    if h : u.1.val < v.val then ⟨u.1.val, by omega⟩
    else ⟨u.1.val - 1, by have hne : u.1.val ≠ v.val := fun heq ↦ u.2 (Fin.ext heq); omega⟩
  invFun i :=
    if h : i.val < v.val then
      ⟨⟨i.val, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega⟩
    else
      ⟨⟨i.val + 1, by omega⟩,
        fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega⟩
  left_inv u := by
    have hne : u.1.val ≠ v.val := fun heq ↦ u.2 (Fin.ext heq)
    by_cases h : u.1.val < v.val
    · simp only [h, ↓reduceDIte]
    · have hnot : ¬ (u.1.val - 1 < v.val) := by omega
      simp only [h, hnot, ↓reduceDIte]; ext; dsimp only; omega
  right_inv i := by
    by_cases h : i.val < v.val
    · dsimp only; simp only [h, ↓reduceDIte]
    · have hnot : ¬ (i.val + 1 < v.val) := by omega
      dsimp only; simp only [h, hnot, ↓reduceDIte]; ext; dsimp only; omega

end EquivTransport

/-! ### 2. Constructive Polynomial-Step Quadratic Vertex Kernel (`theo:fastkernel`) -/

section QuadraticKernel

/-- Canonical reduced tournament instance on `Fin n'` produced by `kernelizeSubsetFAST`
(`\label{theo:fastkernel}`, `main.tex:337-339, 1513-1542`). -/
structure KernelInstance where
  /-- Number of vertices `n'` of the reduced tournament (`1 ≤ n'`). -/
  n' : ℕ
  /-- Finite arc set `A'` defining `Digraph.ofArcSet (A' : Set (Fin n' × Fin n'))`. -/
  arcs : Finset (Fin n' × Fin n')
  /-- Reduced terminal set `S' ⊆ Fin n'`. -/
  terminals : Finset (Fin n')
  /-- Reduced integer solution budget `k' : ℤ`. -/
  budget : ℤ

/-- Digraph carrier `Digraph.ofArcSet (K.arcs : Set (Fin K.n' × Fin K.n'))` of `K`. -/
@[expose] def KernelInstance.tournament (K : KernelInstance) : Digraph (Fin K.n') :=
  Digraph.ofArcSet (K.arcs : Set (Fin K.n' × Fin K.n'))

/-- Canonical terminal set `(K.terminals : Set (Fin K.n'))` of a `KernelInstance`. -/
@[expose] def KernelInstance.terminalSet (K : KernelInstance) : Set (Fin K.n') :=
  (K.terminals : Set (Fin K.n'))

/-- Decidability of adjacency in `K.tournament`. -/
instance instDecidableRelKernelInstanceTournament (K : KernelInstance) :
    DecidableRel K.tournament.Adj :=
  fun u v ↦ show Decidable ((u, v) ∈ (K.arcs : Set (Fin K.n' × Fin K.n'))) from
    Finset.decidableMem (u, v) K.arcs

/-- Decidability of membership in `K.terminalSet`. -/
instance instDecidablePredKernelInstanceTerminalSet (K : KernelInstance) :
    DecidablePred (· ∈ K.terminalSet) :=
  fun u ↦ show Decidable (u ∈ K.terminals) from Finset.decidableMem u K.terminals

/-- Canonical 1-vertex Yes-instance on `Fin 1` (`S' = ∅`, `k' = 0`). -/
@[expose] def trivialYesKernel : KernelInstance :=
  { n' := 1, arcs := ∅, terminals := ∅, budget := 0 }

/-- Canonical constant-size No-instance (`Fin 1` with budget `k` if `k < 0`, or the directed
3-cycle `cycTournamentFinThree` on `Fin 3` with `S' = Finset.univ` and `k' = 0` if `0 ≤ k`). -/
def trivialNoKernel (k : ℤ) : KernelInstance :=
  if k < 0 then
    { n' := 1, arcs := ∅, terminals := ∅, budget := k }
  else
    { n' := 3, arcs := arcFinset Digraph.cycTournamentFinThree, terminals := Finset.univ,
      budget := 0 }

private lemma ofArcSet_arcFinset_local {U : Type*} [Fintype U] (D : Digraph U)
    [DecidableRel D.Adj] :
    Digraph.ofArcSet ((arcFinset D : Finset (U × U)) : Set (U × U)) = D := by
  ext u v
  change (u, v) ∈ Finset.univ.filter (fun e : U × U ↦ D.Adj e.1 e.2) ↔ D.Adj u v
  simp

private lemma isTournament_empty_fin1 :
    (Digraph.ofArcSet ((∅ : Finset (Fin 1 × Fin 1)) : Set (Fin 1 × Fin 1))).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  exact ⟨fun u h ↦ by simp at h, fun u v hne ↦ absurd (Subsingleton.elim u v) hne⟩

private lemma trivialYesKernel_spec {k : ℤ} (hk : 0 ≤ k) :
    trivialYesKernel.tournament.IsTournament ∧
    1 ≤ trivialYesKernel.n' ∧
    trivialYesKernel.budget ≤ k ∧
    trivialYesKernel.n' ≤ 7 ∧
    IsSubsetFASTRevYes trivialYesKernel.tournament trivialYesKernel.terminalSet
      trivialYesKernel.budget := by
  have h0e : (∅ : Set (Fin trivialYesKernel.n' × Fin trivialYesKernel.n')).ncard = 0 :=
    (Set.ncard_eq_zero (s := ∅) Set.finite_empty).mpr rfl
  refine ⟨isTournament_empty_fin1, le_rfl, hk, by decide,
    ⟨∅, Set.finite_empty, le_of_eq (by rw [h0e]; rfl),
      Set.empty_subset _, ?_⟩⟩
  rw [isSAcyclic_iff_forall_not_transGen]
  intro s hs
  change s ∈ (∅ : Finset (Fin 1)) at hs
  exact absurd hs (Finset.notMem_empty s)

private lemma trivialNoKernel_spec (k : ℤ) :
    (trivialNoKernel k).tournament.IsTournament ∧
    1 ≤ (trivialNoKernel k).n' ∧
    (trivialNoKernel k).budget ≤ k ∧
    (trivialNoKernel k).n' ≤ 7 ∧
    ¬ IsSubsetFASTRevYes (trivialNoKernel k).tournament (trivialNoKernel k).terminalSet
      (trivialNoKernel k).budget := by
  by_cases hk : k < 0
  · have hK : trivialNoKernel k = { n' := 1, arcs := ∅, terminals := ∅, budget := k } := by
      unfold trivialNoKernel; simp [hk]
    rw [hK]
    exact ⟨isTournament_empty_fin1, le_rfl, le_rfl, by dsimp only; omega,
      not_isSubsetFASTRevYes_of_neg hk⟩
  · have hK : trivialNoKernel k =
        { n' := 3, arcs := arcFinset Digraph.cycTournamentFinThree, terminals := Finset.univ,
          budget := 0 } := by
      unfold trivialNoKernel; simp [hk]
    rw [hK]
    have hT_eq := ofArcSet_arcFinset_local Digraph.cycTournamentFinThree
    have hT : (Digraph.ofArcSet ((arcFinset Digraph.cycTournamentFinThree :
        Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3))).IsTournament := by
      rw [hT_eq]; exact Digraph.isTournament_cycTournamentFinThree
    refine ⟨hT, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only [KernelInstance.tournament, KernelInstance.terminalSet]
    rw [hT_eq, Finset.coe_univ]
    rintro ⟨F, hFfin, hFk, _, hacyc⟩
    have hF0 : F = ∅ := (Set.ncard_eq_zero (s := F) hFfin).mp (by omega)
    rw [hF0, reverseArcs_empty] at hacyc
    have h01 : Digraph.cycTournamentFinThree.Adj 0 1 :=
      (Digraph.cycTournamentFinThree_adj 0 1).mpr (.inl ⟨rfl, rfl⟩)
    have h12 : Digraph.cycTournamentFinThree.Adj 1 2 :=
      (Digraph.cycTournamentFinThree_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))
    have h20 : Digraph.cycTournamentFinThree.Adj 2 0 :=
      (Digraph.cycTournamentFinThree_adj 2 0).mpr (.inr (.inr ⟨rfl, rfl⟩))
    exact (isSAcyclic_iff_forall_not_transGen.mp hacyc) 0 (Set.mem_univ 0)
      (((TransGen.single h01).tail h12).tail h20)

/-- Outer vertex-deletion kernelization loop on `Fin m`, interleaving `reduceTerminalsWithSteps`
(Section 4) and `reduceIrrelevantAndClasses` (Sections 5–6). -/
def kernelizeFinLoop :
    (m : ℕ) → Finset (Fin m × Fin m) → Finset (Fin m) → ℤ → ℕ → KernelInstance × ℕ
  | 0, _, _, k, steps =>
    if k < 0 then (trivialNoKernel k, steps + 1) else (trivialYesKernel, steps + 1)
  | m + 1, A, S, k, steps =>
    let T : Digraph (Fin (m + 1)) := Digraph.ofArcSet (A : Set (Fin (m + 1) × Fin (m + 1)))
    let _ : DecidableRel T.Adj := fun u v ↦
      show Decidable ((u, v) ∈ (A : Set _)) from Finset.decidableMem (u, v) A
    let (res4, st4) := reduceTerminalsWithSteps T S k
    match res4 with
    | .decideYes => (trivialYesKernel, steps + st4 + 1)
    | .decideNo => (trivialNoKernel k, steps + st4 + 1)
    | .reduced A₁ S₁ k₁ =>
      let T₁ : Digraph (Fin (m + 1)) := Digraph.ofArcSet (A₁ : Set (Fin (m + 1) × Fin (m + 1)))
      let _ : DecidableRel T₁.Adj := fun u v ↦
        show Decidable ((u, v) ∈ (A₁ : Set _)) from Finset.decidableMem (u, v) A₁
      let _ : DecidablePred (· ∈ (S₁ : Set (Fin (m + 1)))) := fun u ↦ Finset.decidableMem u S₁
      match reduceIrrelevantAndClasses T₁ (S₁ : Set (Fin (m + 1))) k₁ with
      | .decideNo => (trivialNoKernel k, steps + st4 + 1)
      | .kernelized =>
        ({ n' := m + 1, arcs := A₁, terminals := S₁, budget := k₁ }, steps + st4 + 1)
      | .deleteVertex swaps v =>
        let T_sw := applyArcSwaps T₁ swaps
        let T_ind := T_sw.induce {u : Fin (m + 1) | u ≠ v}
        let e := finEraseEquiv v
        let T₂ : Digraph (Fin m) := T_ind.mapEquiv e
        let _ : DecidableRel T₂.Adj := fun i j ↦
          decidable_of_iff (T_sw.Adj (e.symm i).1 (e.symm j).1)
            ((T_ind.mapEquiv_adj e i j).trans Digraph.induce_adj).symm
        let A₂ := arcFinset T₂
        let S₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ (e.symm i).1 ∈ S₁
        kernelizeFinLoop m A₂ S₂ k₁ (steps + st4 + swaps.length + 1)

private lemma kernelizeFinLoop_spec :
    ∀ (m : ℕ) (A : Finset (Fin m × Fin m)) (S : Finset (Fin m)) (k : ℤ) (steps : ℕ),
      (Digraph.ofArcSet (A : Set (Fin m × Fin m))).IsTournament →
      let T := Digraph.ofArcSet (A : Set (Fin m × Fin m))
      let (K, steps_out) := kernelizeFinLoop m A S k steps
      K.tournament.IsTournament ∧
      1 ≤ K.n' ∧
      K.budget ≤ k ∧
      K.n' ≤ 30 * k.toNat ^ 2 + 40 * k.toNat + 7 ∧
      (0 ≤ K.budget → (K.n' : ℤ) ≤ 30 * K.budget ^ 2 + 40 * K.budget + 7) ∧
      steps_out ≤ steps + (m + 1) * (m ^ 3 + 3 * (k.toNat + 1) * (m + 1) + 1) ∧
      (IsSubsetFASTRevYes T (S : Set (Fin m)) k ↔
        IsSubsetFASTRevYes K.tournament K.terminalSet K.budget) := by
  intro m; induction m with
  | zero =>
    intro A S k steps _
    by_cases hk : k < 0
    · have hloop : kernelizeFinLoop 0 A S k steps = (trivialNoKernel k, steps + 1) := by
        rw [kernelizeFinLoop]; simp [hk]
      rw [hloop]; dsimp only
      obtain ⟨hT, hn1, hbk, hn7, hno⟩ := trivialNoKernel_spec k
      refine ⟨hT, hn1, hbk, by omega, fun h0 ↦ ?_, by omega,
        ⟨fun hy ↦ (not_isSubsetFASTRevYes_of_neg hk hy).elim, fun hy ↦ (hno hy).elim⟩⟩
      unfold trivialNoKernel at h0; simp only [hk, ↓reduceIte] at h0; omega
    · have hloop : kernelizeFinLoop 0 A S k steps = (trivialYesKernel, steps + 1) := by
        rw [kernelizeFinLoop]; simp [hk]
      rw [hloop]; dsimp only
      have hk0 : 0 ≤ k := not_lt.mp hk
      obtain ⟨hT, hn1, hbk, hn7, hyes⟩ := trivialYesKernel_spec hk0
      have hyes0 : IsSubsetFASTRevYes (Digraph.ofArcSet (A : Set (Fin 0 × Fin 0)))
          (S : Set (Fin 0)) k :=
        ⟨∅, Set.finite_empty, by simpa using hk0, Set.empty_subset _,
          isSAcyclic_iff_forall_not_transGen.mpr fun s _ ↦ Fin.elim0 s⟩
      exact ⟨hT, hn1, hbk, by omega, fun _ ↦ by simp [trivialYesKernel], by omega,
        ⟨fun _ ↦ hyes, fun _ ↦ hyes0⟩⟩
  | succ m ih =>
    intro A S k steps hT
    let T : Digraph (Fin (m + 1)) := Digraph.ofArcSet (A : Set (Fin (m + 1) × Fin (m + 1)))
    let _ : DecidableRel T.Adj := fun u v ↦
      show Decidable ((u, v) ∈ (A : Set _)) from Finset.decidableMem (u, v) A
    have hstep_room :
        (k.toNat + 1) * (m + 2) + ((m + 1) ^ 3 + 2 * (k.toNat + 1) * (m + 1)) + 1 +
          (m + 1) * (m ^ 3 + 3 * (k.toNat + 1) * (m + 1) + 1) ≤
          (m + 1 + 1) * ((m + 1) ^ 3 + 3 * (k.toNat + 1) * (m + 1 + 1) + 1) := by
      have hcubes : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
      have hlin : (m + 1) * (m ^ 3 + 3 * (k.toNat + 1) * (m + 1) + 1) ≤
          (m + 1) * ((m + 1) ^ 3 + 3 * (k.toNat + 1) * (m + 1 + 1) + 1) :=
        Nat.mul_le_mul_left (m + 1) (by nlinarith)
      nlinarith
    have hspec4 := reduceTerminalsWithSteps_spec hT S k
    dsimp only [kernelizeFinLoop]
    rcases h4 : reduceTerminalsWithSteps T S k with ⟨res4, st4⟩
    rw [h4] at hspec4; dsimp only at hspec4 ⊢
    obtain ⟨hst4, hres4⟩ := hspec4
    have hst4' : st4 ≤ (k.toNat + 1) * (m + 2) := by
      simpa [Fintype.card_fin, Nat.add_assoc] using hst4
    have hst4_only : steps + st4 + 1 ≤
        steps + (m + 1 + 1) * ((m + 1) ^ 3 + 3 * (k.toNat + 1) * (m + 1 + 1) + 1) := by
      nlinarith [hst4', hstep_room]
    cases res4 with
    | decideYes =>
      dsimp only at hres4 ⊢
      have hk0 : 0 ≤ k := by
        obtain ⟨F, _, hFk, _, _⟩ := hres4; have := Nat.cast_nonneg (α := ℤ) F.ncard; omega
      obtain ⟨hTk, hn1, hbk, hn7, hyes⟩ := trivialYesKernel_spec hk0
      exact ⟨hTk, hn1, hbk, by omega, fun _ ↦ by simp [trivialYesKernel], hst4_only,
        ⟨fun _ ↦ hyes, fun _ ↦ hres4⟩⟩
    | decideNo =>
      dsimp only at hres4 ⊢
      obtain ⟨hTk, hn1, hbk, hn7, hno⟩ := trivialNoKernel_spec k
      refine ⟨hTk, hn1, hbk, by omega, fun h0 ↦ ?_, hst4_only,
        ⟨fun hy ↦ (hres4 hy).elim, fun hy ↦ (hno hy).elim⟩⟩
      have hbud0 : (trivialNoKernel k).budget = 0 := by
        unfold trivialNoKernel at h0 ⊢
        split_ifs at h0 ⊢ with hkneg
        · dsimp only at h0; omega
        · rfl
      rw [hbud0]; exact_mod_cast hn7
    | reduced A₁ S₁ k₁ =>
      dsimp only at hres4 ⊢
      obtain ⟨hT₁, hk₁_nn, hk₁_le, _, _, hno₁, hS₁_le, heqv₁⟩ := hres4
      let T₁ : Digraph (Fin (m + 1)) := Digraph.ofArcSet (A₁ : Set (Fin (m + 1) × Fin (m + 1)))
      let _ : DecidableRel T₁.Adj := fun u v ↦
        show Decidable ((u, v) ∈ (A₁ : Set _)) from Finset.decidableMem (u, v) A₁
      let _ : DecidablePred (· ∈ (S₁ : Set (Fin (m + 1)))) := fun u ↦ Finset.decidableMem u S₁
      have hS₁_ncard : IsSubsetFASTRevYes T₁ (S₁ : Set (Fin (m + 1))) k₁ →
          (((S₁ : Set (Fin (m + 1))).ncard : ℤ) ≤ 4 * k₁) :=
        fun _ ↦ by rwa [Set.ncard_coe_finset]
      have hspec5 := reduceIrrelevantAndClasses_spec hT₁ hk₁_nn hno₁ hS₁_ncard
      cases h5 : reduceIrrelevantAndClasses T₁ (S₁ : Set (Fin (m + 1))) k₁ with
      | decideNo =>
        rw [h5] at hspec5; dsimp only at hspec5 ⊢
        obtain ⟨hTk, hn1, hbk, hn7, hno⟩ := trivialNoKernel_spec k
        refine ⟨hTk, hn1, hbk, by omega, fun h0 ↦ ?_, hst4_only,
          ⟨fun hy ↦ (hspec5 (heqv₁.mp hy)).elim, fun hy ↦ (hno hy).elim⟩⟩
        have hbud0 : (trivialNoKernel k).budget = 0 := by
          unfold trivialNoKernel at h0 ⊢
          split_ifs at h0 ⊢ with hkneg
          · dsimp only at h0; omega
          · rfl
        rw [hbud0]; exact_mod_cast hn7
      | kernelized =>
        rw [h5] at hspec5; dsimp only at hspec5 ⊢
        obtain ⟨_, _, _, hcard_le⟩ := hspec5
        rw [Fintype.card_fin] at hcard_le
        have hk1_nat : k₁.toNat ≤ k.toNat := by omega
        have hn'_nat : m + 1 ≤ 30 * k.toNat ^ 2 + 40 * k.toNat + 7 := by
          have hk1_eq : (k₁.toNat : ℤ) = k₁ := Int.toNat_of_nonneg hk₁_nn
          have hm1 : m + 1 ≤ 30 * k₁.toNat ^ 2 + 40 * k₁.toNat + 7 := by
            have : ((m + 1 : ℕ) : ℤ) ≤ ((30 * k₁.toNat ^ 2 + 40 * k₁.toNat + 7 : ℕ) : ℤ) := by
              push_cast; rw [hk1_eq]; exact hcard_le
            exact_mod_cast this
          have hsq : k₁.toNat ^ 2 ≤ k.toNat ^ 2 := Nat.pow_le_pow_left hk1_nat 2
          omega
        exact ⟨hT₁, Nat.succ_pos m, hk₁_le, hn'_nat, fun _ ↦ by exact_mod_cast hcard_le,
          hst4_only, heqv₁⟩
      | deleteVertex swaps v =>
        rw [h5] at hspec5; dsimp only at hspec5 ⊢
        obtain ⟨hsw_len, hT_sw, _, heqv_del⟩ := hspec5
        rw [Fintype.card_fin] at hsw_len
        let T_sw := applyArcSwaps T₁ swaps
        let T_ind := T_sw.induce {u : Fin (m + 1) | u ≠ v}
        let e := finEraseEquiv v
        let T₂ : Digraph (Fin m) := T_ind.mapEquiv e
        let _ : DecidableRel T₂.Adj := fun i j ↦
          decidable_of_iff (T_sw.Adj (e.symm i).1 (e.symm j).1)
            ((T_ind.mapEquiv_adj e i j).trans Digraph.induce_adj).symm
        let A₂ := arcFinset T₂
        let S₂ : Finset (Fin m) := Finset.univ.filter fun i ↦ (e.symm i).1 ∈ S₁
        have hT_ind : T_ind.IsTournament := hT_sw.induce _
        have hT₂ : T₂.IsTournament := (T_ind.isoMapEquiv e).isTournament_iff.mp hT_ind
        have hA₂_eq : Digraph.ofArcSet (A₂ : Set (Fin m × Fin m)) = T₂ :=
          ofArcSet_arcFinset_local T₂
        have hS₂_coe : (S₂ : Set (Fin m)) = e '' {u : {u : Fin (m + 1) // u ≠ v} |
            (u : Fin (m + 1)) ∈ (S₁ : Set (Fin (m + 1)))} := by
          ext i; simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨fun hi ↦ ⟨e.symm i, hi, e.apply_symm_apply i⟩,
            fun ⟨u, hu, hui⟩ ↦ hui ▸ (by simpa using hu)⟩
        have heqv₂ : IsSubsetFASTRevYes T₁ (S₁ : Set (Fin (m + 1))) k₁ ↔
            IsSubsetFASTRevYes (Digraph.ofArcSet (A₂ : Set (Fin m × Fin m)))
              (S₂ : Set (Fin m)) k₁ := by
          rw [hA₂_eq, hS₂_coe, isSubsetFASTRevYes_mapEquiv_iff]
          exact heqv_del
        have hk1_nat : k₁.toNat ≤ k.toNat := by omega
        have hrec := ih A₂ S₂ k₁ (steps + st4 + swaps.length + 1) (hA₂_eq ▸ hT₂)
        rcases hloop : kernelizeFinLoop m A₂ S₂ k₁ (steps + st4 + swaps.length + 1) with ⟨K, st_o⟩
        rw [hloop] at hrec; dsimp only at hrec ⊢
        obtain ⟨hTK, hn1K, hbud_k1, hn'_k1, hbud_quad, hst_rec, heqv_rec⟩ := hrec
        have hsq_k : k₁.toNat ^ 2 ≤ k.toNat ^ 2 := Nat.pow_le_pow_left hk1_nat 2
        have hsw_le : swaps.length ≤ (m + 1) ^ 3 + 2 * (k.toNat + 1) * (m + 1) :=
          hsw_len.trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 2 (by omega))) _)
        have hrec_room : (m + 1) * (m ^ 3 + 3 * (k₁.toNat + 1) * (m + 1) + 1) ≤
            (m + 1) * (m ^ 3 + 3 * (k.toNat + 1) * (m + 1) + 1) :=
          Nat.mul_le_mul_left (m + 1) (by nlinarith)
        exact ⟨hTK, hn1K, hbud_k1.trans hk₁_le, by omega, hbud_quad, by omega,
          heqv₁.trans (heqv₂.trans heqv_rec)⟩

/-- **Executable Quadratic Vertex Kernelization Algorithm** (`\label{theo:fastkernel}`,
`main.tex:337-339, 1513-1542`): given any finite linearly ordered tournament `(T, S, k)`, computes
both the reduced `KernelInstance` on `Fin n'` and a polynomial step counter. -/
def kernelizeSubsetFAST {V : Type*} [Fintype V] [LinearOrder V] (T : Digraph V)
    [DecidableRel T.Adj] (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) : KernelInstance × ℕ :=
  let n := Fintype.card V
  let e := orderEquivFin V
  let T₀ : Digraph (Fin n) := T.mapEquiv e
  let _ : DecidableRel T₀.Adj := fun i j ↦
    show Decidable (T.Adj (e.symm i) (e.symm j)) from inferInstance
  let A₀ := arcFinset T₀
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ e.symm i ∈ S
  kernelizeFinLoop n A₀ S₀ k 0

/-- **Quadratic Vertex Kernel for `Subset-FAST`** (`\label{theo:fastkernel}`,
`main.tex:337-339, 1513-1542`):
`kernelizeSubsetFAST T S k` runs in at most
`(|V| + 1) * (|V|^3 + 3 * (k.toNat + 1) * (|V| + 1) + 1)` polynomial steps and outputs a tournament
`K.tournament` on `Fin K.n'` (`1 ≤ K.n' ≤ 30 * k.toNat ^ 2 + 40 * k.toNat + 7`, and
`(K.n' : ℤ) ≤ 30 * k ^ 2 + 40 * k + 7` whenever `0 ≤ k`) with `K.budget ≤ k` that is decision-
equivalent to `(T, S, k)` for both `Subset-FAST` and `Subset-FAST-Rev`. -/
theorem theo_fastkernel {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) :
    let (K, steps) := kernelizeSubsetFAST T S k
    K.tournament.IsTournament ∧
    1 ≤ K.n' ∧
    K.budget ≤ k ∧
    K.n' ≤ 30 * k.toNat ^ 2 + 40 * k.toNat + 7 ∧
    (0 ≤ k → (K.n' : ℤ) ≤ 30 * k ^ 2 + 40 * k + 7) ∧
    (0 ≤ K.budget → (K.n' : ℤ) ≤ 30 * K.budget ^ 2 + 40 * K.budget + 7) ∧
    steps ≤ (Fintype.card V + 1) *
      (Fintype.card V ^ 3 + 3 * (k.toNat + 1) * (Fintype.card V + 1) + 1) ∧
    (IsSubsetFASTYes T S k ↔ IsSubsetFASTYes K.tournament K.terminalSet K.budget) ∧
    (IsSubsetFASTRevYes T S k ↔ IsSubsetFASTRevYes K.tournament K.terminalSet K.budget) := by
  let n := Fintype.card V
  let e := orderEquivFin V
  let T₀ : Digraph (Fin n) := T.mapEquiv e
  let _ : DecidableRel T₀.Adj := fun i j ↦
    show Decidable (T.Adj (e.symm i) (e.symm j)) from inferInstance
  let A₀ := arcFinset T₀
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ e.symm i ∈ S
  have hT₀ : T₀.IsTournament := (T.isoMapEquiv e).isTournament_iff.mp hT
  have hA₀_eq : Digraph.ofArcSet (A₀ : Set (Fin n × Fin n)) = T₀ :=
    ofArcSet_arcFinset_local T₀
  have hS₀_coe : (S₀ : Set (Fin n)) = e '' S := by
    ext i; simp only [S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    exact ⟨fun hi ↦ ⟨e.symm i, hi, e.apply_symm_apply i⟩,
      fun ⟨v, hv, hvi⟩ ↦ hvi ▸ (by simpa using hv)⟩
  have hspec := kernelizeFinLoop_spec n A₀ S₀ k 0 (hA₀_eq ▸ hT₀)
  dsimp only [kernelizeSubsetFAST]
  rcases hloop : kernelizeFinLoop n A₀ S₀ k 0 with ⟨K, st⟩
  rw [hloop] at hspec; dsimp only at hspec ⊢
  obtain ⟨hTK, hn1, hbk, hn'_nat, hbud_quad, hst, heqv_rev⟩ := hspec
  have heqv_init : IsSubsetFASTRevYes T S k ↔
      IsSubsetFASTRevYes (Digraph.ofArcSet (A₀ : Set (Fin n × Fin n))) (S₀ : Set (Fin n)) k := by
    rw [hA₀_eq, hS₀_coe, isSubsetFASTRevYes_mapEquiv_iff]
  have hrev_full := heqv_init.trans heqv_rev
  have hdel_full : IsSubsetFASTYes T S k ↔
      IsSubsetFASTYes K.tournament K.terminalSet K.budget :=
    (isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).trans
      (hrev_full.trans (isSubsetFASTYes_iff_isSubsetFASTRevYes hTK.isLoopless).symm)
  have hk_quad : 0 ≤ k → (K.n' : ℤ) ≤ 30 * k ^ 2 + 40 * k + 7 := fun hk0 ↦ by
    have h1 : ((K.n' : ℕ) : ℤ) ≤ ((30 * k.toNat ^ 2 + 40 * k.toNat + 7 : ℕ) : ℤ) :=
      Nat.cast_le.mpr hn'_nat
    push_cast at h1; rwa [Int.toNat_of_nonneg hk0] at h1
  exact ⟨hTK, hn1, hbk, hn'_nat, hk_quad, hbud_quad, by simpa using hst, hdel_full, hrev_full⟩

end QuadraticKernel

/-! ### 3. Randomized Subexponential FPT Algorithm `ALGO_SFAST` (`theo:sfast`) -/

section RandomizedSubexponentialFPT

private lemma half_le_log_two_local : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
  rw [← Real.log_exp (1 / 2 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) h2

private lemma kernel_succ_le_pow_six {n' k' : ℕ} (hker : n' ≤ 30 * k' ^ 2 + 40 * k' + 7) :
    n' + 1 ≤ (k' + 2) ^ 6 := by
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · omega
  · have h2 : 81 ≤ (k' + 2) ^ 4 :=
      (by norm_num : 81 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega) 4)
    calc n' + 1 ≤ 81 * k' ^ 2 := by nlinarith
      _ ≤ (k' + 2) ^ 4 * (k' + 2) ^ 2 := Nat.mul_le_mul h2 (Nat.pow_le_pow_left (by omega) 2)
      _ = (k' + 2) ^ 6 := by ring

/-- Palette size `q` used in Step 2 of `ALGO_SFAST` (`\label{fig:algo}`, `main.tex:1567`):
`⌈√(8 k')⌉` when `1 ≤ k'`, and `1` otherwise. -/
def algoSFASTColorCount (k' : ℤ) : ℕ :=
  if 1 ≤ k' then ceilSqrtEightMul k'.toNat else 1

/-- `algoSFASTColorCount k'` is always positive (`≥ 1`). -/
theorem algoSFASTColorCount_pos (k' : ℤ) : 1 ≤ algoSFASTColorCount k' := by
  unfold algoSFASTColorCount
  split_ifs with hk
  · rw [ceilSqrtEightMul_eq]
    exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by
      have : 1 ≤ k'.toNat := by omega
      positivity))
  · exact le_rfl

/-- Step 3 of `ALGO_SFAST` (`\label{fig:algo}`, `main.tex:1571`) on a reduced `KernelInstance` `K`
given a sampled coloring `c : Fin K.n' → Fin (algoSFASTColorCount K.budget)`. -/
def algoSFASTTrialOnKernel (K : KernelInstance)
    (c : Fin K.n' → Fin (algoSFASTColorCount K.budget)) : Bool :=
  if K.budget < 0 then false
  else decideColoredSubsetFAST K.tournament K.terminalSet c K.budget

/-- DP transition count incurred by Step 3 of `ALGO_SFAST` on a reduced `KernelInstance` `K`
(`0` when rejected by the polynomial color-feasibility check `checkColorFeasible`). -/
def algoSFASTTrialDPWorkOnKernel (K : KernelInstance)
    (c : Fin K.n' → Fin (algoSFASTColorCount K.budget)) : ℕ :=
  if K.budget < 0 then 0
  else if checkColorFeasible K.tournament K.terminalSet c then
    dpTransitionCount K.tournament K.terminalSet c
  else 0

/-- Single end-to-end randomized trial of `ALGO_SFAST` (`\label{fig:algo}`, `main.tex:1560-1581`):
runs `kernelizeSubsetFAST T S k` to obtain `K`, then runs `algoSFASTTrialOnKernel K c`. -/
def algoSFASTTrial {V : Type*} [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ)
    (c : Fin (kernelizeSubsetFAST T S k).1.n' →
      Fin (algoSFASTColorCount (kernelizeSubsetFAST T S k).1.budget)) : Bool :=
  algoSFASTTrialOnKernel (kernelizeSubsetFAST T S k).1 c

private lemma algoSFASTTrialOnKernel_sound {K : KernelInstance} (hTK : K.tournament.IsTournament)
    {c : Fin K.n' → Fin (algoSFASTColorCount K.budget)}
    (htrial : algoSFASTTrialOnKernel K c = true) :
    IsSubsetFASTRevYes K.tournament K.terminalSet K.budget := by
  unfold algoSFASTTrialOnKernel at htrial
  by_cases hneg : K.budget < 0
  · simp [hneg] at htrial
  · simp only [hneg, ↓reduceIte] at htrial
    obtain ⟨F, hFfin, hFk, hFrev, _⟩ := (decideColoredSubsetFAST_eq_true_iff hTK).mp htrial
    exact ⟨F, hFfin, hFk, hFrev⟩

private lemma algoSFASTTrialDPWorkOnKernel_le {K : KernelInstance} (hTK : K.tournament.IsTournament)
    (hn1 : 1 ≤ K.n') (c : Fin K.n' → Fin (algoSFASTColorCount K.budget)) :
    algoSFASTTrialDPWorkOnKernel K c ≤ 2 * (K.n' + 1) ^ (2 * algoSFASTColorCount K.budget) := by
  unfold algoSFASTTrialDPWorkOnKernel
  split_ifs with hneg hchk
  · exact Nat.zero_le _
  · have hfeas := (checkColorFeasible_eq_true_iff hTK).mp hchk
    simpa [Fintype.card_fin] using
      dpTransitionCount_le hTK hfeas (by simpa [Fintype.card_fin] using hn1)
  · exact Nat.zero_le _

private lemma algoSFASTTrialOnKernel_prob_ge {K : KernelInstance} (hTK : K.tournament.IsTournament)
    {k : ℤ} (hbk : K.budget ≤ k)
    (hyes_K : IsSubsetFASTRevYes K.tournament K.terminalSet K.budget) :
    let q := algoSFASTColorCount K.budget
    (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) ≤
      ((Finset.univ.filter fun c : Fin K.n' → Fin q ↦
        algoSFASTTrialOnKernel K c = true).card : ℝ) / ((q : ℝ) ^ K.n') := by
  classical
  dsimp only
  obtain ⟨O, hOfin, hOk, hOrev⟩ := hyes_K
  have hbud_nn : 0 ≤ K.budget := by have := Nat.cast_nonneg (α := ℤ) O.ncard; omega
  have hk_nn : 0 ≤ k := hbud_nn.trans hbk
  set q := algoSFASTColorCount K.budget
  have hq_pos : 1 ≤ q := algoSFASTColorCount_pos K.budget
  have hbase_ge1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  by_cases hbud1 : 1 ≤ K.budget
  · have hk'1 : 1 ≤ K.budget.toNat := by omega
    have hOncard : O.ncard ≤ K.budget.toNat := by omega
    have hq_eq : q = Nat.ceil (Real.sqrt (8 * (K.budget.toNat : ℝ))) := by
      simp only [q, algoSFASTColorCount, hbud1, ↓reduceIte, ceilSqrtEightMul_eq]
    have hgood := obs_goodcoloring (V := Fin K.n') hTK.isLoopless hOrev.1 hk'1 hOncard
    rw [Fintype.card_fin, ← hq_eq] at hgood
    have hsub : (Finset.univ.filter fun c : Fin K.n' → Fin q ↦ ∀ e ∈ O, c e.1 ≠ c e.2) ⊆
        Finset.univ.filter fun c : Fin K.n' → Fin q ↦ algoSFASTTrialOnKernel K c = true := by
      intro c hc
      have hcol : IsColorfulArcSet c O := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      have hnotneg : ¬ K.budget < 0 := by omega
      unfold algoSFASTTrialOnKernel
      simp only [hnotneg, ↓reduceIte]
      exact (decideColoredSubsetFAST_eq_true_iff hTK).mpr ⟨O, hOfin, hOk, hOrev, hcol⟩
    have hmon_prob : (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) ≤
        (2 * Real.exp 1) ^ (-Real.sqrt ((K.budget.toNat : ℝ) / 8)) := by
      refine Real.rpow_le_rpow_of_exponent_le hbase_ge1 (neg_le_neg (Real.sqrt_le_sqrt ?_))
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)
    exact hmon_prob.trans (hgood.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)))
  · have hbud0 : K.budget = 0 := by omega
    have hO0 : O = ∅ := (Set.ncard_eq_zero (s := O) hOfin).mp (by omega)
    rw [hO0] at hOrev
    have hall : (Finset.univ.filter fun c : Fin K.n' → Fin q ↦
        algoSFASTTrialOnKernel K c = true) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hnotneg : ¬ K.budget < 0 := by omega
      unfold algoSFASTTrialOnKernel
      simp only [hnotneg, ↓reduceIte]
      exact (decideColoredSubsetFAST_eq_true_iff hTK).mpr
        ⟨∅, Set.finite_empty, by simp [Set.ncard_empty, hbud0], hOrev, isColorfulArcSet_empty c⟩
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      div_self (pow_ne_zero _ (Nat.cast_pos.mpr hq_pos).ne')]
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1 (neg_nonpos.mpr (Real.sqrt_nonneg _))

/-- **One-sided soundness of `algoSFASTTrial`** (`main.tex:1813`):
every accepting trial certifies `IsSubsetFASTYes T S k` (zero false positives). -/
theorem algoSFASTTrial_sound {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {k : ℤ}
    {c : Fin (kernelizeSubsetFAST T S k).1.n' →
      Fin (algoSFASTColorCount (kernelizeSubsetFAST T S k).1.budget)}
    (htrial : algoSFASTTrial T S k c = true) :
    IsSubsetFASTYes T S k := by
  have hker := theo_fastkernel hT S k
  unfold algoSFASTTrial at htrial
  exact (isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).mpr
    (hker.2.2.2.2.2.2.2.2.mpr (algoSFASTTrialOnKernel_sound hker.1 htrial))

/-- **Per-trial success probability of `ALGO_SFAST` on Yes-instances**
(`\label{obs:goodcoloring}`, `main.tex:1605-1611, 1813`):
for any Yes-instance `(T, S, k)`, a uniform random coloring `c` of the kernel causes
`algoSFASTTrial T S k c` to return `true` with probability at least `(2e)^(-√(k.toNat / 8))`. -/
theorem algoSFAST_success_prob_ge {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {k : ℤ}
    (hyes : IsSubsetFASTYes T S k) :
    let K := (kernelizeSubsetFAST T S k).1
    let q := algoSFASTColorCount K.budget
    (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) ≤
      ((Finset.univ.filter fun c : Fin K.n' → Fin q ↦ algoSFASTTrial T S k c = true).card : ℝ) /
        ((q : ℝ) ^ K.n') := by
  have hker := theo_fastkernel hT S k
  have hyes_K : IsSubsetFASTRevYes (kernelizeSubsetFAST T S k).1.tournament
      (kernelizeSubsetFAST T S k).1.terminalSet (kernelizeSubsetFAST T S k).1.budget :=
    hker.2.2.2.2.2.2.2.2.mp ((isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).mp hyes)
  unfold algoSFASTTrial
  exact algoSFASTTrialOnKernel_prob_ge hker.1 hker.2.2.1 hyes_K

/-- **Randomized Subexponential FPT Theorem for `Subset-FAST`** (`\label{theo:sfast}`,
`main.tex:1806-1814`):
1. `kernelizeSubsetFAST T S k` runs in at most
   `(|V| + 1) * (|V|^3 + 3 * (k.toNat + 1) * (|V| + 1) + 1)` polynomial steps;
2. `algoSFASTTrialOnKernel` has zero false positives and evaluates at most `2 * (n' + 1)^(2q)` DP
   transitions per trial;
3. on any Yes-instance `(T, S, k)`, `algoSFASTTrialOnKernel` succeeds with probability
   `p ≥ (2e)^(-√(k/8))` and the expected post-kernelization DP work `(2 * (n' + 1)^(2q)) / p` plus
   kernelization steps is at most `128 * 2^(110 * √k * log(k + 2)) + poly(|V|, k)`. -/
theorem theo_sfast {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) :
    let (K, kerSteps) := kernelizeSubsetFAST T S k
    let q := algoSFASTColorCount K.budget
    kerSteps ≤ (Fintype.card V + 1) *
      (Fintype.card V ^ 3 + 3 * (k.toNat + 1) * (Fintype.card V + 1) + 1) ∧
    (∀ c : Fin K.n' → Fin q, algoSFASTTrialOnKernel K c = true → IsSubsetFASTYes T S k) ∧
    (∀ c : Fin K.n' → Fin q, algoSFASTTrialDPWorkOnKernel K c ≤ 2 * (K.n' + 1) ^ (2 * q)) ∧
    (IsSubsetFASTYes T S k →
      let p := ((Finset.univ.filter fun c : Fin K.n' → Fin q ↦
        algoSFASTTrialOnKernel K c = true).card : ℝ) / ((q : ℝ) ^ K.n')
      (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) ≤ p ∧
      ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ) / p + (kerSteps : ℝ) ≤
        128 * (2 : ℝ) ^ (110 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) +
          (((Fintype.card V + 1) *
            (Fintype.card V ^ 3 + 3 * (k.toNat + 1) * (Fintype.card V + 1) + 1) : ℕ) : ℝ)) := by
  have hker := theo_fastkernel hT S k
  rcases hpair : kernelizeSubsetFAST T S k with ⟨K, kerSteps⟩
  rw [hpair] at hker; dsimp only at hker ⊢
  obtain ⟨hTK, hn1, hbk, hn'_nat, _, hbud_quad, hsteps, _, hrev⟩ := hker
  set q := algoSFASTColorCount K.budget
  refine ⟨hsteps,
    fun c hc ↦ (isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).mpr
      (hrev.mpr (algoSFASTTrialOnKernel_sound hTK hc)),
    algoSFASTTrialDPWorkOnKernel_le hTK hn1, fun hyes ↦ ?_⟩
  have hyes_K : IsSubsetFASTRevYes K.tournament K.terminalSet K.budget :=
    hrev.mp ((isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).mp hyes)
  have hp_ge := algoSFASTTrialOnKernel_prob_ge hTK hbk hyes_K
  dsimp only at hp_ge
  set p := ((Finset.univ.filter fun c : Fin K.n' → Fin q ↦
      algoSFASTTrialOnKernel K c = true).card : ℝ) / ((q : ℝ) ^ K.n')
  refine ⟨hp_ge, ?_⟩
  obtain ⟨O, hOfin, hOk, hOrev⟩ := hyes_K
  have hbud_nn : 0 ≤ K.budget := by have := Nat.cast_nonneg (α := ℤ) O.ncard; omega
  have hk_nn : 0 ≤ k := hbud_nn.trans hbk
  have hlow_pos : (0 : ℝ) < (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) :=
    Real.rpow_pos_of_pos (by positivity) _
  by_cases hbud1 : 1 ≤ K.budget
  · have hk1 : 1 ≤ k.toNat := by omega
    have hk_ge1 : (1 : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast hk1
    have hk2_pos : (0 : ℝ) < (k.toNat : ℝ) + 2 := by linarith
    have hk2_ge1 : (1 : ℝ) ≤ (k.toNat : ℝ) + 2 := by linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k.toNat : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hk_ge1
    have hlog3 : (1 / 2 : ℝ) ≤ Real.log ((k.toNat : ℝ) + 2) :=
      half_le_log_two_local.trans (Real.log_le_log (by norm_num) (by linarith))
    have hsqrt_log_nn : (0 : ℝ) ≤ Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have hq_le : (q : ℝ) ≤ 4 * Real.sqrt (k.toNat : ℝ) := by
      have hq_bud : q = Nat.ceil (Real.sqrt (8 * (K.budget.toNat : ℝ))) := by
        simp only [q, algoSFASTColorCount, hbud1, ↓reduceIte, ceilSqrtEightMul_eq]
      have hbud_le_k : (K.budget.toNat : ℝ) ≤ (k.toNat : ℝ) := Nat.cast_le.mpr (by omega)
      have h8 : Real.sqrt (8 * (K.budget.toNat : ℝ)) ≤ 3 * Real.sqrt (k.toNat : ℝ) := by
        calc Real.sqrt (8 * (K.budget.toNat : ℝ))
            ≤ Real.sqrt (9 * (k.toNat : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ = 3 * Real.sqrt (k.toNat : ℝ) := by
              rw [Real.sqrt_mul (by norm_num),
                show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hceil : (q : ℝ) < Real.sqrt (8 * (K.budget.toNat : ℝ)) + 1 := by
        rw [hq_bud]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hn'1 : K.n' + 1 ≤ (k.toNat + 2) ^ 6 := kernel_succ_le_pow_six hn'_nat
    have hpow_n : (((K.n' + 1) ^ (2 * q) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (96 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
      calc (((K.n' + 1) ^ (2 * q) : ℕ) : ℝ)
          ≤ (((k.toNat + 2) ^ 6 : ℕ) : ℝ) ^ (2 * q) := by
            push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'1) _
        _ = ((k.toNat : ℝ) + 2) ^ ((12 * q : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast]
            push_cast
            rw [← Real.rpow_natCast ((k.toNat : ℝ) + 2) 6, ← Real.rpow_mul hk2_pos.le]
            congr 1; push_cast; ring
        _ ≤ ((k.toNat : ℝ) + 2) ^ (48 * Real.sqrt (k.toNat : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hk2_ge1 ?_
            push_cast; linarith
        _ = Real.exp (48 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
            rw [Real.rpow_def_of_pos hk2_pos, mul_comm]
        _ ≤ Real.exp (96 * Real.sqrt (k.toNat : ℝ) *
              Real.log ((k.toNat : ℝ) + 2) * Real.log 2) :=
            Real.exp_le_exp.mpr (by
              have h2log := half_le_log_two_local
              have := mul_le_mul_of_nonneg_left h2log
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hsqrt_log_nn)
              linarith)
        _ = (2 : ℝ) ^ (96 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hinv_p : 1 / p ≤
        (2 : ℝ) ^ (14 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
      have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
      have hexp1_le4 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2e_le8 : 2 * Real.exp 1 ≤ 8 := by linarith
      have hsq8 : Real.sqrt ((k.toNat : ℝ) / 8) ≤ Real.sqrt (k.toNat : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      calc 1 / p ≤ 1 / (2 * Real.exp 1) ^ (-Real.sqrt ((k.toNat : ℝ) / 8)) :=
            one_div_le_one_div_of_le hlow_pos hp_ge
        _ = (2 * Real.exp 1) ^ (Real.sqrt ((k.toNat : ℝ) / 8)) := by
            rw [one_div, Real.rpow_neg (by positivity), inv_inv]
        _ ≤ (8 : ℝ) ^ (Real.sqrt ((k.toNat : ℝ) / 8)) :=
            Real.rpow_le_rpow (by positivity) h2e_le8 (Real.sqrt_nonneg _)
        _ ≤ (8 : ℝ) ^ (Real.sqrt (k.toNat : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq8
        _ = (2 : ℝ) ^ (3 * Real.sqrt (k.toNat : ℝ)) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (14 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hmain : ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ) / p ≤
        128 * (2 : ℝ) ^ (110 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
      rw [div_eq_mul_one_div, Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (((K.n' + 1) ^ (2 * q) : ℕ) : ℝ) * (1 / p)
          ≤ 128 * ((2 : ℝ) ^ (96 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) *
            (2 : ℝ) ^ (14 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2))) := by
            have hprod := mul_le_mul hpow_n hinv_p (by positivity) (by positivity)
            have hnn : (0 : ℝ) ≤
                (2 : ℝ) ^ (96 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) *
                  (2 : ℝ) ^ (14 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
              positivity
            linarith
        _ = 128 * (2 : ℝ) ^ (110 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    exact add_le_add hmain (Nat.cast_le.mpr hsteps)
  · have hbud0 : K.budget = 0 := by omega
    have hq1 : q = 1 := by simp [q, algoSFASTColorCount, hbud0]
    have hO0e : O = ∅ := (Set.ncard_eq_zero (s := O) hOfin).mp (by omega)
    rw [hO0e] at hOrev
    have hp1 : p = 1 := by
      have hall : (Finset.univ.filter fun c : Fin K.n' → Fin q ↦
          algoSFASTTrialOnKernel K c = true) = Finset.univ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hnotneg : ¬ K.budget < 0 := by omega
        unfold algoSFASTTrialOnKernel
        simp only [hnotneg, ↓reduceIte]
        exact (decideColoredSubsetFAST_eq_true_iff hTK).mpr
          ⟨∅, Set.finite_empty, by simp [Set.ncard_empty, hbud0], hOrev, isColorfulArcSet_empty c⟩
      simp only [p, hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [Nat.cast_pow, div_self (pow_ne_zero _ (Nat.cast_pos.mpr
        (algoSFASTColorCount_pos K.budget)).ne')]
    have hn'_le7 : K.n' ≤ 7 := by
      have h := hbud_quad (by omega); rw [hbud0] at h; exact_mod_cast (by omega : (K.n' : ℤ) ≤ 7)
    have h2_128 : 2 * (K.n' + 1) ^ (2 * q) ≤ 128 := by
      rw [hq1]
      have hsq : (K.n' + 1) ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega : K.n' + 1 ≤ 8) 2
      change 2 * (K.n' + 1) ^ 2 ≤ 128
      omega
    have hpow_ge1 : (1 : ℝ) ≤
        (2 : ℝ) ^ (110 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
      refine Real.one_le_rpow (by norm_num) ?_
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.log_nonneg (by have : (0 : ℝ) ≤ k.toNat := Nat.cast_nonneg _; linarith))
    have hmain : ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ) / p ≤
        128 * (2 : ℝ) ^ (110 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
      rw [hp1, div_one]
      have hcast : ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ) ≤ 128 := by exact_mod_cast h2_128
      linarith
    exact add_le_add hmain (Nat.cast_le.mpr hsteps)

end RandomizedSubexponentialFPT

/-! ### 4. Deterministic Subexponential FPT Algorithm (`theo:fast`) -/

section DeterministicSubexponentialFPT

/-- Deterministic subexponential decision step on a reduced `KernelInstance` `K`. -/
def decideSubsetFASTOnKernel (K : KernelInstance) : Bool :=
  if K.budget < 0 then false
  else if K.budget = 0 then
    decideColoredSubsetFAST K.tournament K.terminalSet (fun _ : Fin K.n' ↦ (0 : Fin 1)) 0
  else
    decide (∃ c ∈ computeKernelUniversalColoringFamily K.n' K.budget.toNat,
      decideColoredSubsetFAST K.tournament K.terminalSet c K.budget = true)

/-- **Executable Deterministic Subexponential FPT Decision Algorithm for `Subset-FAST`**
(`\label{theo:fast}`, `main.tex:379-381, 1556, 1825-1827`):
kernelizes `(T, S, k)` to `K` on `Fin K.n'` via `kernelizeSubsetFAST`, then runs
`decideSubsetFASTOnKernel K`. -/
def decideSubsetFAST {V : Type*} [Fintype V] [LinearOrder V] (T : Digraph V)
    [DecidableRel T.Adj] (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) : Bool :=
  decideSubsetFASTOnKernel (kernelizeSubsetFAST T S k).1

/-- Total DP transitions evaluated by `decideSubsetFASTOnKernel` across the universal coloring
family on a reduced `KernelInstance`. -/
def deterministicDPWork (K : KernelInstance) : ℕ :=
  if K.budget < 0 then 0
  else if K.budget = 0 then
    if checkColorFeasible K.tournament K.terminalSet (fun _ : Fin K.n' ↦ (0 : Fin 1)) then
      dpTransitionCount K.tournament K.terminalSet (fun _ : Fin K.n' ↦ (0 : Fin 1))
    else 0
  else
    ∑ c ∈ computeKernelUniversalColoringFamily K.n' K.budget.toNat,
      if checkColorFeasible K.tournament K.terminalSet c then
        dpTransitionCount K.tournament K.terminalSet c
      else 0

private lemma decideSubsetFASTOnKernel_eq_true_iff {K : KernelInstance}
    (hTK : K.tournament.IsTournament) (hn1 : 1 ≤ K.n') :
    decideSubsetFASTOnKernel K = true ↔
      IsSubsetFASTRevYes K.tournament K.terminalSet K.budget := by
  classical
  by_cases hneg : K.budget < 0
  · have hd : decideSubsetFASTOnKernel K = false := by unfold decideSubsetFASTOnKernel; simp [hneg]
    rw [hd]; simp only [Bool.false_eq_true, false_iff]
    exact not_isSubsetFASTRevYes_of_neg hneg
  · by_cases hzero : K.budget = 0
    · have hd : decideSubsetFASTOnKernel K =
          decideColoredSubsetFAST K.tournament K.terminalSet
            (fun _ : Fin K.n' ↦ (0 : Fin 1)) 0 := by
        unfold decideSubsetFASTOnKernel; simp [hzero]
      rw [hd, hzero, decideColoredSubsetFAST_eq_true_iff hTK]
      refine ⟨fun ⟨F, hFfin, hFk, hFrev, _⟩ ↦ ⟨F, hFfin, hFk, hFrev⟩,
        fun ⟨F, hFfin, hFk, hFrev⟩ ↦ ?_⟩
      have hF0 : F = ∅ := (Set.ncard_eq_zero (s := F) hFfin).mp (by omega)
      rw [hF0] at hFrev
      exact ⟨∅, Set.finite_empty, by simp [Set.ncard_empty], hFrev, isColorfulArcSet_empty _⟩
    · have hd : decideSubsetFASTOnKernel K =
          decide (∃ c ∈ computeKernelUniversalColoringFamily K.n' K.budget.toNat,
            decideColoredSubsetFAST K.tournament K.terminalSet c K.budget = true) := by
        unfold decideSubsetFASTOnKernel; simp [hneg, hzero]
      rw [hd, decide_eq_true_eq]
      have hk'1 : 1 ≤ K.budget.toNat := by omega
      constructor
      · rintro ⟨c, _, hc⟩
        obtain ⟨F, hFfin, hFk, hFrev, _⟩ := (decideColoredSubsetFAST_eq_true_iff hTK).mp hc
        exact ⟨F, hFfin, hFk, hFrev⟩
      · rintro ⟨F, hFfin, hFk, hFrev⟩
        let G : SimpleGraph (Fin K.n') := (Digraph.ofArcSet F).toSimpleGraphInclusive
        have hG_adj : ∀ u v : Fin K.n', G.Adj u v ↔ (u, v) ∈ F ∨ (v, u) ∈ F := fun u v ↦ by
          simp only [G, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
            Digraph.ofArcSet_adj]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun huv ↦ hTK.isLoopless.ne_of_adj (hFrev.1 huv))
            (fun hvu ↦ (hTK.isLoopless.ne_of_adj (hFrev.1 hvu)).symm), h⟩⟩
        have hG_card : G.edgeSet.ncard ≤ K.budget.toNat := by
          rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
          have hsub : G.edgeFinset ⊆ hFfin.toFinset.image (fun e : Fin K.n' × Fin K.n' ↦
              s(e.1, e.2)) := by
            intro e he; induction e using Sym2.ind with
            | _ u v =>
              rcases (hG_adj u v).mp (SimpleGraph.mem_edgeFinset.mp he) with huv | hvu
              · exact Finset.mem_image.mpr ⟨(u, v), hFfin.mem_toFinset.mpr huv, rfl⟩
              · exact Finset.mem_image.mpr ⟨(v, u), hFfin.mem_toFinset.mpr hvu, Sym2.eq_swap⟩
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hcard_F : hFfin.toFinset.card = F.ncard := (Set.ncard_eq_toFinset_card F hFfin).symm
          omega
        obtain ⟨c, hc_mem, hc_prop⟩ := computeKernelUniversalColoringFamily_spec hn1 hk'1 G hG_card
        have hcol : IsColorfulArcSet c F := fun ⟨u, v⟩ huv ↦
          hc_prop u v ((hG_adj u v).mpr (.inl huv))
        exact ⟨c, hc_mem, (decideColoredSubsetFAST_eq_true_iff hTK).mpr
          ⟨F, hFfin, hFk, hFrev, hcol⟩⟩

/-- **Exact Soundness and Completeness of `decideSubsetFAST`**:
for any finite linearly ordered tournament `T`, terminal set `S`, and integer budget `k`,
`decideSubsetFAST T S k = true` if and only if `(T, S, k)` is a `Subset-FAST` Yes-instance. -/
theorem decideSubsetFAST_eq_true_iff {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) :
    decideSubsetFAST T S k = true ↔ IsSubsetFASTYes T S k := by
  have hker := theo_fastkernel hT S k
  rcases hpair : kernelizeSubsetFAST T S k with ⟨K, kerSteps⟩
  rw [hpair] at hker
  obtain ⟨hTK, hn1, _, _, _, _, _, _, hrev⟩ := hker
  unfold decideSubsetFAST
  rw [hpair, decideSubsetFASTOnKernel_eq_true_iff hTK hn1,
    isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless, hrev]

private lemma deterministicDPWork_le {K : KernelInstance} (hTK : K.tournament.IsTournament)
    (hn1 : 1 ≤ K.n') {k : ℤ} (hbk : K.budget ≤ k)
    (hbud_quad : 0 ≤ K.budget → (K.n' : ℤ) ≤ 30 * K.budget ^ 2 + 40 * K.budget + 7) :
    (deterministicDPWork K : ℝ) ≤
      128 * (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
  have hpow_ge1 : (1 : ℝ) ≤
      (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
    refine Real.one_le_rpow (by norm_num) ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.log_nonneg (by have : (0 : ℝ) ≤ k.toNat := Nat.cast_nonneg _; linarith))
  by_cases hneg : K.budget < 0
  · have hd : deterministicDPWork K = 0 := by unfold deterministicDPWork; simp [hneg]
    rw [hd, Nat.cast_zero]; positivity
  · by_cases hzero : K.budget = 0
    · let c₀ : Fin K.n' → Fin 1 := fun _ ↦ 0
      have hd : deterministicDPWork K =
          if checkColorFeasible K.tournament K.terminalSet c₀ then
            dpTransitionCount K.tournament K.terminalSet c₀ else 0 := by
        unfold deterministicDPWork; simp [hzero, c₀]
      rw [hd]
      have hn'_le7 : K.n' ≤ 7 := by
        have h := hbud_quad (by omega); rw [hzero] at h
        exact_mod_cast (by omega : (K.n' : ℤ) ≤ 7)
      split_ifs with hchk
      · have hfeas := (checkColorFeasible_eq_true_iff hTK).mp hchk
        have hle := dpTransitionCount_le hTK hfeas (by simpa [Fintype.card_fin] using hn1)
        rw [Fintype.card_fin] at hle
        have hsq : (K.n' + 1) ^ 2 ≤ 8 ^ 2 := Nat.pow_le_pow_left (by omega : K.n' + 1 ≤ 8) 2
        have hle' : dpTransitionCount K.tournament K.terminalSet c₀ ≤ 2 * (K.n' + 1) ^ 2 := hle
        have h128 : dpTransitionCount K.tournament K.terminalSet c₀ ≤ 128 := by omega
        have hcast : ((dpTransitionCount K.tournament K.terminalSet c₀ : ℕ) : ℝ) ≤ 128 := by
          exact_mod_cast h128
        linarith
      · rw [Nat.cast_zero]; positivity
    · have hd : deterministicDPWork K =
          ∑ c ∈ computeKernelUniversalColoringFamily K.n' K.budget.toNat,
            if checkColorFeasible K.tournament K.terminalSet c then
              dpTransitionCount K.tournament K.terminalSet c else 0 := by
        unfold deterministicDPWork; simp [hneg, hzero]
      rw [hd]
      set k' := K.budget.toNat
      have hk'1 : 1 ≤ k' := by omega
      have hk'_le_k : k' ≤ k.toNat := by omega
      have hn'_k' : K.n' ≤ 30 * k' ^ 2 + 40 * k' + 7 := by
        have h := hbud_quad (by omega)
        have hk'_eq : (k' : ℤ) = K.budget := Int.toNat_of_nonneg (by omega)
        have : ((K.n' : ℕ) : ℤ) ≤ ((30 * k' ^ 2 + 40 * k' + 7 : ℕ) : ℤ) := by
          push_cast; rw [hk'_eq]; exact h
        exact_mod_cast this
      have hfam := computeKernelUniversalColoringFamily_kernel_card_bound hn1 hk'1 hn'_k'
      set q := ceilTwoSqrt k'
      have hterm : ∀ c ∈ computeKernelUniversalColoringFamily K.n' k',
          (if checkColorFeasible K.tournament K.terminalSet c then
            dpTransitionCount K.tournament K.terminalSet c else 0) ≤
            2 * (K.n' + 1) ^ (2 * q) := fun c _ ↦ by
        split_ifs with hchk
        · have hfeas := (checkColorFeasible_eq_true_iff hTK).mp hchk
          simpa [Fintype.card_fin, q] using
            dpTransitionCount_le hTK hfeas (by simpa [Fintype.card_fin] using hn1)
        · exact Nat.zero_le _
      have hsum_le : (∑ c ∈ computeKernelUniversalColoringFamily K.n' k',
          if checkColorFeasible K.tournament K.terminalSet c then
            dpTransitionCount K.tournament K.terminalSet c else 0) ≤
          (computeKernelUniversalColoringFamily K.n' k').card * (2 * (K.n' + 1) ^ (2 * q)) :=
        (Finset.sum_le_sum hterm).trans_eq (by simp)
      have hk'_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
      have hk'2_pos : (0 : ℝ) < (k' : ℝ) + 2 := by linarith
      have hk'2_ge1 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
      have hsqrt_k'1 : (1 : ℝ) ≤ Real.sqrt (k' : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hk'_ge1
      have hlog_k' : (1 / 2 : ℝ) ≤ Real.log ((k' : ℝ) + 2) :=
        half_le_log_two_local.trans (Real.log_le_log (by norm_num) (by linarith))
      have hsqrt_log_k'_nn : (0 : ℝ) ≤ Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      have hq_le : (q : ℝ) ≤ 3 * Real.sqrt (k' : ℝ) := by
        have hceil : (q : ℝ) < 2 * Real.sqrt (k' : ℝ) + 1 := by
          rw [show q = Nat.ceil (2 * Real.sqrt (k' : ℝ)) from ceilTwoSqrt_eq k']
          exact Nat.ceil_lt_add_one (by positivity)
        linarith
      have hn'1 : K.n' + 1 ≤ (k' + 2) ^ 6 := kernel_succ_le_pow_six hn'_k'
      have hdp_rpow : ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (74 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) := by
        have hpow : (((K.n' + 1) ^ (2 * q) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (72 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) :=
          calc (((K.n' + 1) ^ (2 * q) : ℕ) : ℝ)
              ≤ (((k' + 2) ^ 6 : ℕ) : ℝ) ^ (2 * q) := by
                push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'1) _
            _ = ((k' : ℝ) + 2) ^ ((12 * q : ℕ) : ℝ) := by
                rw [← Real.rpow_natCast]
                push_cast
                rw [← Real.rpow_natCast ((k' : ℝ) + 2) 6, ← Real.rpow_mul hk'2_pos.le]
                congr 1; push_cast; ring
            _ ≤ ((k' : ℝ) + 2) ^ (36 * Real.sqrt (k' : ℝ)) := by
                refine Real.rpow_le_rpow_of_exponent_le hk'2_ge1 ?_
                push_cast; linarith
            _ = Real.exp (36 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) := by
                rw [Real.rpow_def_of_pos hk'2_pos, mul_comm]
            _ ≤ Real.exp (72 * Real.sqrt (k' : ℝ) *
                  Real.log ((k' : ℝ) + 2) * Real.log 2) :=
                Real.exp_le_exp.mpr (by
                  have h2log := half_le_log_two_local
                  have := mul_le_mul_of_nonneg_left h2log
                    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 72) hsqrt_log_k'_nn)
                  linarith)
            _ = (2 : ℝ) ^ (72 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) := by
                rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        have h2_le : (2 : ℝ) ≤
            (2 : ℝ) ^ (2 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) := by
          conv_lhs => rw [← Real.rpow_one 2]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact (mul_le_mul h2_le hpow (by positivity) (by positivity)).trans_eq
          (by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring)
      have hmon_exp : Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2) ≤
          Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk'_le_k))
          (Real.log_le_log hk'2_pos (by exact_mod_cast Nat.add_le_add_right hk'_le_k 2))
          (by positivity) (Real.sqrt_nonneg _)
      refine (Nat.cast_le.mpr hsum_le).trans ?_
      rw [Nat.cast_mul]
      calc ((computeKernelUniversalColoringFamily K.n' k').card : ℝ) *
              ((2 * (K.n' + 1) ^ (2 * q) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (40 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) *
              (2 : ℝ) ^ (74 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) :=
            mul_le_mul hfam hdp_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (114 * Real.sqrt (k' : ℝ) * Real.log ((k' : ℝ) + 2)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 128 * (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) := by
            have : (0 : ℝ) < (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) *
              Real.log ((k.toNat : ℝ) + 2)) := Real.rpow_pos_of_pos (by norm_num) _
            linarith

/-- **Deterministic Subexponential FPT Theorem for `Subset-FAST`** (`\label{theo:fast}`,
`main.tex:379-381, 1556, 1825-1827`):
`decideSubsetFAST T S k` decides `IsSubsetFASTYes T S k` exactly, and the total deterministic DP
transitions plus polynomial kernelization rounds are bounded by
`128 * 2^(114 * √k * log(k + 2)) + (|V| + 1) * (|V|^3 + 3 * (k.toNat + 1) * (|V| + 1) + 1)`. -/
theorem theo_fast {V : Type*} [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) :
    let (K, kerSteps) := kernelizeSubsetFAST T S k
    (decideSubsetFAST T S k = true ↔ IsSubsetFASTYes T S k) ∧
    ((deterministicDPWork K + kerSteps : ℕ) : ℝ) ≤
      128 * (2 : ℝ) ^ (114 * Real.sqrt (k.toNat : ℝ) * Real.log ((k.toNat : ℝ) + 2)) +
        (((Fintype.card V + 1) *
          (Fintype.card V ^ 3 + 3 * (k.toNat + 1) * (Fintype.card V + 1) + 1) : ℕ) : ℝ) := by
  have hdec := decideSubsetFAST_eq_true_iff hT S k
  have hker := theo_fastkernel hT S k
  rcases hpair : kernelizeSubsetFAST T S k with ⟨K, kerSteps⟩
  rw [hpair] at hker; dsimp only at hker ⊢
  obtain ⟨hTK, hn1, hbk, _, _, hbud_quad, hsteps, _, _⟩ := hker
  refine ⟨hdec, ?_⟩
  rw [Nat.cast_add]
  exact add_le_add (deterministicDPWork_le hTK hn1 hbk hbud_quad) (Nat.cast_le.mpr hsteps)

end DeterministicSubexponentialFPT

/-! ### 5. Non-Degenerate Intended-Domain Joint Sanity Check -/

section IntendedDomainWitness

private def witnessArcsFin5 : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 2), (2, 0),
   (0, 3), (0, 4), (1, 3), (1, 4),
   (2, 3), (3, 4), (4, 2)}

private def witnessTournamentFin5 : Digraph (Fin 5) :=
  Digraph.ofArcSet (witnessArcsFin5 : Set (Fin 5 × Fin 5))

private def witnessTerminalsFin5 : Finset (Fin 5) := {0, 1}

private lemma witnessFin5_no_sTriangle : ∀ a b c : Fin 5,
    (((a, b) ∈ witnessArcsFin5 ∨ (b, a) = (2, 0)) ∧ (a, b) ≠ (2, 0)) →
    (((b, c) ∈ witnessArcsFin5 ∨ (c, b) = (2, 0)) ∧ (b, c) ≠ (2, 0)) →
    (((c, a) ∈ witnessArcsFin5 ∨ (a, c) = (2, 0)) ∧ (c, a) ≠ (2, 0)) →
    ¬ (a ∈ witnessTerminalsFin5 ∨ b ∈ witnessTerminalsFin5 ∨ c ∈ witnessTerminalsFin5) := by
  decide

private instance instDecidableRelWitnessTournamentFin5 :
    DecidableRel witnessTournamentFin5.Adj :=
  fun u v ↦ show Decidable ((u, v) ∈ witnessArcsFin5) from Finset.decidableMem (u, v) _

private instance instDecidablePredWitnessTerminalsFin5 :
    DecidablePred (· ∈ (witnessTerminalsFin5 : Set (Fin 5))) :=
  fun u ↦ show Decidable (u ∈ witnessTerminalsFin5) from Finset.decidableMem u _

/-- Concrete 5-vertex tournament on `Fin 5` containing both a terminal `$S$-triangle`
(`0 → 1 → 2 → 0`) and a non-terminal 3-cycle (`2 → 3 → 4 → 2`), witnessing joint non-vacuity of
`theo_fastkernel`, `theo_sfast`, and `theo_fast` on an intended-domain `Subset-FAST` instance with
`sfas = 1`. -/
theorem exists_intended_domain_subsetFAST_witness :
    ∃ (T : Digraph (Fin 5)) (_ : DecidableRel T.Adj) (S : Set (Fin 5))
      (_ : DecidablePred (· ∈ S)),
      T.IsTournament ∧
      S.Nonempty ∧
      (Set.univ \ S).Nonempty ∧
      ¬ IsSAcyclic T S ∧
      sfas T S = 1 ∧
      decideSubsetFAST T S 1 = true ∧
      decideSubsetFAST T S 0 = false ∧
      (kernelizeSubsetFAST T S 1).1.tournament.IsTournament := by
  let S : Set (Fin 5) := (witnessTerminalsFin5 : Set (Fin 5))
  have hT : witnessTournamentFin5.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨?_, ?_⟩
    · intro u hu; revert u hu
      change ∀ u : Fin 5, (u, u) ∈ witnessArcsFin5 → False; decide
    · intro u v hne; revert u v hne
      change ∀ u v : Fin 5, u ≠ v →
        ((u, v) ∈ witnessArcsFin5 ↔ (v, u) ∉ witnessArcsFin5); decide
  have hnot_acyc : ¬ IsSAcyclic witnessTournamentFin5 S := by
    intro hacyc
    have h01 : witnessTournamentFin5.Adj 0 1 := by
      change ((0 : Fin 5), (1 : Fin 5)) ∈ witnessArcsFin5; decide
    have h12 : witnessTournamentFin5.Adj 1 2 := by
      change ((1 : Fin 5), (2 : Fin 5)) ∈ witnessArcsFin5; decide
    have h20 : witnessTournamentFin5.Adj 2 0 := by
      change ((2 : Fin 5), (0 : Fin 5)) ∈ witnessArcsFin5; decide
    exact (isSAcyclic_iff_forall_not_transGen.mp hacyc) 0
      (show (0 : Fin 5) ∈ witnessTerminalsFin5 by decide)
      (((TransGen.single h01).tail h12).tail h20)
  have hno0 : ¬ IsSubsetFASTYes witnessTournamentFin5 S 0 := by
    rintro ⟨F, hFfin, hFk, _, hacyc⟩
    have hF0 : F = ∅ := (Set.ncard_eq_zero (s := F) hFfin).mp (by omega)
    rw [hF0, deleteArcs_empty] at hacyc
    exact hnot_acyc hacyc
  have hsub20 : ({((2 : Fin 5), (0 : Fin 5))} : Set (Fin 5 × Fin 5)) ⊆
      witnessTournamentFin5.arcSet := by
    intro e he; rw [Set.mem_singleton_iff.mp he]
    change ((2 : Fin 5), (0 : Fin 5)) ∈ witnessArcsFin5; decide
  have hyes1_rev : IsSubsetFASTRevYes witnessTournamentFin5 S 1 := by
    refine ⟨{(2, 0)}, Set.finite_singleton _, by simp, hsub20, ?_⟩
    rw [isSAcyclic_iff_not_exists_isSTriangle (isTournament_reverseArcs hT hsub20)]
    rintro ⟨Δ, ⟨a, b, c, _, _, _, rfl, h1, h2, h3⟩, s, hsΔ, hsS⟩
    have h1' : ((a, b) ∈ witnessArcsFin5 ∨ (b, a) = (2, 0)) ∧ (a, b) ≠ (2, 0) := by
      simpa [witnessTournamentFin5, reverseArcs_adj] using h1
    have h2' : ((b, c) ∈ witnessArcsFin5 ∨ (c, b) = (2, 0)) ∧ (b, c) ≠ (2, 0) := by
      simpa [witnessTournamentFin5, reverseArcs_adj] using h2
    have h3' : ((c, a) ∈ witnessArcsFin5 ∨ (a, c) = (2, 0)) ∧ (c, a) ≠ (2, 0) := by
      simpa [witnessTournamentFin5, reverseArcs_adj] using h3
    have hs_or :
        a ∈ witnessTerminalsFin5 ∨ b ∈ witnessTerminalsFin5 ∨ c ∈ witnessTerminalsFin5 := by
      rcases hsΔ with rfl | rfl | rfl
      exacts [.inl hsS, .inr (.inl hsS), .inr (.inr hsS)]
    exact witnessFin5_no_sTriangle a b c h1' h2' h3' hs_or
  have hyes1 : IsSubsetFASTYes witnessTournamentFin5 S 1 :=
    (isSubsetFASTYes_iff_isSubsetFASTRevYes hT.isLoopless).mpr hyes1_rev
  have hsfas1 : sfas witnessTournamentFin5 S = 1 := by
    have hle1 : (sfas witnessTournamentFin5 S : ℤ) ≤ 1 := isSubsetFASTYes_iff_sfas_le.mp hyes1
    have hne0 : sfas witnessTournamentFin5 S ≠ 0 := fun h0 ↦ hnot_acyc (sfas_eq_zero_iff.mp h0)
    omega
  refine ⟨witnessTournamentFin5, inferInstance, S, inferInstance, hT,
    ⟨0, show (0 : Fin 5) ∈ witnessTerminalsFin5 by decide⟩,
    ⟨2, ⟨trivial, show (2 : Fin 5) ∉ witnessTerminalsFin5 by decide⟩⟩,
    hnot_acyc, hsfas1, (decideSubsetFAST_eq_true_iff hT S 1).mpr hyes1, ?_,
    (theo_fastkernel hT S 1).1⟩
  cases h0 : decideSubsetFAST witnessTournamentFin5 S 0
  · rfl
  · exact absurd ((decideSubsetFAST_eq_true_iff hT S 0).mp h0) hno0

end IntendedDomainWitness

end Papers.arxiv_2503_07208
