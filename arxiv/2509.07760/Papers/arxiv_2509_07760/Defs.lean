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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedRegularity
public import PaperLib.Combinatorics.Digraph.KernelPerfectNumber
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Ramsey.RandomBlowupRamsey.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Elementary Lemmas for `arXiv:2509.07760`

Canonical carrier definitions and foundational API lemmas for the formalization of Yisai Xue,
*"A directed Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles"*
(`arXiv:2509.07760`).

## Main declarations

- `transitiveTournament`, `propertyInduceIso`, `property_induce_subset`,
  `property_append_source`, `property_append_sink`: transitive tournaments `T_r` and Property
  (i)–(ii).
- `IsDirChromaticAdmissible`, `chromaticProfile`, `IsDirChromaticAdmissibleExact`,
  `chromaticProfileExact`, `IsDirChromaticThresholdAdmissible`, `directedChromaticThreshold`:
  directed chromatic profiles (asymptotic and unguarded) and directed chromatic thresholds.
- `c5Directed`, `c5OneBack`, `c5TwoBack`, `c5TwoSinkTwoSource`: the four non-isomorphic
  orientations of `C_5` (`\overrightarrow{C}_5`, `C'_5`, `C''_5`, `C'''_5`), with copy
  constructors.
- `IsFiveWheelLike`: the 5-wheel-like digraph configuration `\overrightarrow{W}_{r,t}`.
- `inclusion_exclusion_biInter`, `real_inclusion_exclusion_biInter`,
  `exists_minOutDegree_le_inDegree`, `outDegree_sub_le_outDegree_induce`, `reducedDigraph`:
  counting, degree, and regularity primitives.
- `SectionSixQuestion1`, `SectionSixQuestion2`, `SectionSixQuestion3`: formal statements of the
  three open questions from Section 6.

## Source correspondence

- `main.tex` (`arXiv:2509.07760`):
  - Section 1 (Equation (1), Figure 1.1 *Orientations of `C_5`*): `chromaticProfile`,
    `chromaticProfileExact`, `c5Directed`, `c5OneBack`, `c5TwoBack`, `c5TwoSinkTwoSource`.
  - Section 2 (Property 2.1, Lemma 2.4, Figure 2.1): `transitiveTournament`, `propertyInduceIso`,
    `property_induce_subset`, `property_append_source`, `property_append_sink`,
    `inclusion_exclusion_biInter`, `IsFiveWheelLike`.
  - Section 5 (Lemma 5.1): `reducedDigraph`.
  - Section 6: `directedChromaticThreshold`, `SectionSixQuestion1`, `SectionSixQuestion2`,
    `SectionSixQuestion3`.

## Formalization notes

See `README.md#formalization-notes`. In particular, literal unguarded `chromaticProfileExact`
exceeds `1/3` for pentagon orientations and `1/2` for `\overrightarrow{C}_{2\ell+1}` (`\ell \ge 2`)
on small complete bidirected digraphs; asymptotic `chromaticProfile` adds `N₀ ≤ n`.
-/

public section

open Finset Function

namespace Papers.arxiv_2509_07760

/-! ### Transitive Tournaments and Property (i)–(ii) -/

section TransitiveTournaments

/-- The canonical transitive tournament `T_r` on `Fin r`, with `i → j` iff `i < j`. -/
def transitiveTournament (r : ℕ) : Digraph (Fin r) :=
  Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin r))

lemma transitiveTournament_def (r : ℕ) :
    transitiveTournament r = Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin r)) := by
  rfl

@[simp, grind =]
theorem transitiveTournament_adj (r : ℕ) (i j : Fin r) :
    (transitiveTournament r).Adj i j ↔ i < j := by
  rfl

instance instDecidableRelTransitiveTournamentAdj (r : ℕ) :
    DecidableRel (transitiveTournament r).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i < j))

/-- `T_r` is a tournament. -/
theorem transitiveTournament_isTournament (r : ℕ) : (transitiveTournament r).IsTournament :=
  Digraph.isTournament_ofLinearOrder inferInstance

/-- `T_r` has transitive adjacency. -/
theorem transitiveTournament_isTrans (r : ℕ) : IsTrans (Fin r) (transitiveTournament r).Adj :=
  Digraph.isTrans_ofLinearOrder inferInstance

/-- `T_r` is loopless. -/
theorem transitiveTournament_isLoopless (r : ℕ) : (transitiveTournament r).IsLoopless :=
  (transitiveTournament_isTournament r).isLoopless

/-- `T_r` is oriented (asymmetric). -/
theorem transitiveTournament_isOriented (r : ℕ) : (transitiveTournament r).IsOriented :=
  (transitiveTournament_isTournament r).isOriented

/-- Property (i): every vertex-induced subdigraph of `T_r` is isomorphic to `T_k` where `k` is
the cardinality of the induced subset. -/
noncomputable def propertyInduceIso (r : ℕ) (S : Finset (Fin r)) :
    (transitiveTournament S.card).Iso ((transitiveTournament r).induce (S : Set (Fin r))) where
  toEquiv := (S.orderIsoOfFin rfl).toEquiv
  map_rel_iff' {i j} := by
    simp only [RelIso.coe_fn_toEquiv, Digraph.induce_adj, transitiveTournament_adj]
    exact (S.orderIsoOfFin rfl).lt_iff_lt

theorem property_induce_iso_apply (r : ℕ) (S : Finset (Fin r)) (i : Fin S.card) :
    ((propertyInduceIso r S i : (S : Set (Fin r))) : Fin r) = S.orderIsoOfFin rfl i := by
  rfl

/-- Property (i) for host subdigraphs: if `D[S]` contains a copy of `T_k` with `S.card = k` and
`S' ⊆ S` has `S'.card = m`, then `D[S']` contains a copy of `T_m`. -/
theorem property_induce_subset {V : Type*} {D : Digraph V} {S S' : Finset V} {k m : ℕ}
    (hS : S.card = k) (hS' : S'.card = m) (hsub : S' ⊆ S)
    (hT : (transitiveTournament k).ContainsCopy (D.induce (S : Set V))) :
    (transitiveTournament m).ContainsCopy (D.induce (S' : Set V)) := by
  classical
  obtain ⟨f⟩ := hT
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simp [hS]⟩
  let P : Finset (Fin k) := Finset.univ.filter fun i ↦ (f i : V) ∈ S'
  have hPcard : P.card = m := by
    rw [← hS']
    refine Finset.card_bij (fun i _ ↦ (f i : V)) ?_ ?_ ?_
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij; exact f.injective (Subtype.ext hij)
    · intro v hv
      obtain ⟨i, hi⟩ := hbij.2 ⟨v, hsub hv⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hi] using hv⟩,
        congrArg Subtype.val hi⟩
  let σ := P.orderIsoOfFin hPcard
  refine ⟨⟨⟨fun j ↦ ⟨(f (σ j).1 : V), (Finset.mem_filter.mp (σ j).2).2⟩, fun {i j} hij ↦ ?_⟩,
    fun i j hij ↦ ?_⟩⟩
  · have hlt : (σ i).1 < (σ j).1 := (P.orderIsoOfFin hPcard).lt_iff_lt.mpr
      ((transitiveTournament_adj m i j).mp hij)
    have hadj := f.map_adj ((transitiveTournament_adj k _ _).mpr hlt)
    rw [Digraph.induce_adj] at hadj ⊢
    exact hadj
  · have hfeq : f (σ i).1 = f (σ j).1 :=
      Subtype.ext (congrArg (fun x : (S' : Set V) ↦ (x : V)) hij)
    exact σ.injective (Subtype.ext (f.injective hfeq))

/-- Property (ii), source-extension form: if `D[S]` contains a copy of `T_k`, `v ∉ S`, and `v`
dominates every vertex of `S`, then `D[insert v S]` contains a copy of `T_{k+1}`. -/
theorem property_append_source {V : Type*} {D : Digraph V} {S : Finset V}
    {k : ℕ} {v : V} (hv : v ∉ S) (hdom : ∀ s ∈ S, D.Adj v s)
    (hT : (transitiveTournament k).ContainsCopy (D.induce (S : Set V))) :
    (transitiveTournament (k + 1)).ContainsCopy (D.induce (insert v (S : Set V))) := by
  obtain ⟨f⟩ := hT
  let g : Fin (k + 1) → ↑(insert v (S : Set V)) :=
    Fin.cons ⟨v, Set.mem_insert _ _⟩ fun i ↦ ⟨(f i : V), Set.mem_insert_of_mem _ (f i).2⟩
  refine ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · refine Fin.cases (fun j hj ↦ ?_) (fun i' j hj ↦ ?_) i j hij
    · refine Fin.cases (fun h ↦ ?_) (fun j' _ ↦ ?_) j hj
      · exfalso; rw [transitiveTournament_adj] at h; exact lt_irrefl 0 h
      · rw [Digraph.induce_adj]; exact hdom _ (f j').2
    · refine Fin.cases (fun h ↦ ?_) (fun j' hij' ↦ ?_) j hj
      · exfalso; rw [transitiveTournament_adj] at h; exact Fin.not_lt_zero _ h
      · rw [transitiveTournament_adj] at hij'
        have hlt : i' < j' := Fin.succ_lt_succ_iff.mp hij'
        have hadj := f.map_adj ((transitiveTournament_adj k _ _).mpr hlt)
        rw [Digraph.induce_adj] at hadj ⊢
        exact hadj
  · revert hij; change g i = g j → i = j
    refine Fin.cases (fun j ↦ ?_) (fun i' j ↦ ?_) i j
    · refine Fin.cases (fun _ ↦ rfl) (fun j' h ↦ ?_) j
      exfalso
      have hval : v = (f j' : V) := by simpa [g] using congrArg Subtype.val h
      exact hv (hval ▸ (f j').2)
    · refine Fin.cases (fun h ↦ ?_) (fun j' h ↦ ?_) j
      · exfalso
        have hval : v = (f i' : V) := by simpa [g] using (congrArg Subtype.val h).symm
        exact hv (hval ▸ (f i').2)
      · have hf : f i' = f j' := Subtype.ext (by simpa [g] using congrArg Subtype.val h)
        exact congrArg Fin.succ (f.injective hf)

/-- Property (ii), sink-extension form: if `D[S]` contains a copy of `T_k`, `v ∉ S`, and every
vertex of `S` dominates `v`, then `D[insert v S]` contains a copy of `T_{k+1}`. -/
theorem property_append_sink {V : Type*} {D : Digraph V} {S : Finset V}
    {k : ℕ} {v : V} (hv : v ∉ S) (hdom : ∀ s ∈ S, D.Adj s v)
    (hT : (transitiveTournament k).ContainsCopy (D.induce (S : Set V))) :
    (transitiveTournament (k + 1)).ContainsCopy (D.induce (insert v (S : Set V))) := by
  obtain ⟨f⟩ := hT
  let g : Fin (k + 1) → ↑(insert v (S : Set V)) :=
    Fin.snoc (fun i ↦ ⟨(f i : V), Set.mem_insert_of_mem _ (f i).2⟩) ⟨v, Set.mem_insert _ _⟩
  refine ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · refine Fin.lastCases (fun j hj ↦ ?_) (fun i' j hj ↦ ?_) i j hij
    · exfalso; rw [transitiveTournament_adj, Fin.lt_def, Fin.val_last] at hj
      have := j.isLt; omega
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hj
      · rw [Digraph.induce_adj]; simpa [g] using hdom _ (f i').2
      · rw [transitiveTournament_adj] at hij'
        have hlt : i' < j' := by simpa using hij'
        have hadj := f.map_adj ((transitiveTournament_adj k _ _).mpr hlt)
        rw [Digraph.induce_adj] at hadj ⊢
        simpa [g] using hadj
  · revert hij; change g i = g j → i = j
    refine Fin.lastCases (fun j ↦ ?_) (fun i' j ↦ ?_) i j
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h ↦ ?_) j
      exfalso
      have hval : v = (f j' : V) := by simpa [g] using congrArg Subtype.val h
      exact hv (hval ▸ (f j').2)
    · refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_) j
      · exfalso
        have hval : v = (f i' : V) := by simpa [g] using (congrArg Subtype.val h).symm
        exact hv (hval ▸ (f i').2)
      · have hf : f i' = f j' := Subtype.ext (by simpa [g] using congrArg Subtype.val h)
        exact congrArg Fin.castSucc (f.injective hf)

/-- Deleting a vertex from a `T_k`-set leaves a `T_{k-1}`-set. -/
theorem property_erase {V : Type*} [DecidableEq V] {D : Digraph V} {S : Finset V} {k : ℕ}
    {v : V} (hv : v ∈ S) (hS : S.card = k)
    (hT : (transitiveTournament k).ContainsCopy (D.induce (S : Set V))) :
    (transitiveTournament (k - 1)).ContainsCopy (D.induce (S.erase v : Set V)) :=
  property_induce_subset hS (by rw [Finset.card_erase_of_mem hv, hS]) (Finset.erase_subset v S) hT

/-- Every copy of `T_k` in `D.induce S` with `S.card = k` makes any two distinct elements of `S`
adjacent in the underlying simple graph `G(D)`. -/
theorem adj_of_containsCopy_transitiveTournament {V : Type*} {D : Digraph V}
    {S : Finset V} {k : ℕ} (hS : S.card = k)
    (hT : (transitiveTournament k).ContainsCopy (D.induce (S : Set V)))
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    D.toSimpleGraphInclusive.Adj x y := by
  classical
  obtain ⟨f⟩ := hT
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simp [hS]⟩
  obtain ⟨i, hi⟩ := hbij.2 ⟨x, hx⟩
  obtain ⟨j, hj⟩ := hbij.2 ⟨y, hy⟩
  have hij : i ≠ j := fun heq ↦ hne (by
    have hval : (f i : V) = (f j : V) := congrArg (fun a : (S : Set V) ↦ (a : V)) (congrArg f heq)
    simpa [hi, hj] using hval)
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact .inl (by
      have hadj := f.map_adj ((transitiveTournament_adj k _ _).mpr hlt)
      rw [Digraph.induce_adj] at hadj
      simpa [hi, hj] using hadj)
  · exact .inr (by
      have hadj := f.map_adj ((transitiveTournament_adj k _ _).mpr hgt)
      rw [Digraph.induce_adj] at hadj
      simpa [hi, hj] using hadj)

end TransitiveTournaments

/-! ### Chromatic Profiles and Directed Chromatic Thresholds -/

section ChromaticProfile

/-- `d` is asymptotically `k`-chromatically admissible for digraph `H` if there exists `N₀` such
that every `H`-free loopless digraph `D` on `n ≥ N₀` vertices with `δ⁺(D) ≥ d * n` has
`k`-colorable underlying simple graph. -/
def IsDirChromaticAdmissible {W : Type*} (H : Digraph W) (k : ℕ) (d : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)),
    N₀ ≤ n → D.IsLoopless → H.IsFree D →
    d * (n : ℝ) ≤ (D.minOutDegree : ℝ) →
    D.toSimpleGraphInclusive.Colorable k

lemma isDirChromaticAdmissible_def {W : Type*} (H : Digraph W) (k : ℕ) (d : ℝ) :
    IsDirChromaticAdmissible H k d =
      (∃ N₀ : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)),
        N₀ ≤ n → D.IsLoopless → H.IsFree D →
        d * (n : ℝ) ≤ (D.minOutDegree : ℝ) →
        D.toSimpleGraphInclusive.Colorable k) := by
  rfl

@[simp, grind =]
theorem isDirChromaticAdmissible_iff {W : Type*} {H : Digraph W} {k : ℕ} {d : ℝ} :
    IsDirChromaticAdmissible H k d ↔
      ∃ N₀ : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)),
        N₀ ≤ n → D.IsLoopless → H.IsFree D →
        d * (n : ℝ) ≤ (D.minOutDegree : ℝ) →
        D.toSimpleGraphInclusive.Colorable k := by
  rfl

theorem IsDirChromaticAdmissible.mono {W : Type*} {H : Digraph W} {k : ℕ} {d₁ d₂ : ℝ}
    (hle : d₁ ≤ d₂) (hd : IsDirChromaticAdmissible H k d₁) :
    IsDirChromaticAdmissible H k d₂ := by
  obtain ⟨N₀, hN₀⟩ := hd
  exact ⟨N₀, fun n D hn hloop hfree hdeg ↦
    hN₀ n D hn hloop hfree ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hdeg)⟩

private lemma not_loopless_minOutDegree_ge_succ {m : ℕ} {D : Digraph (Fin (m + 1))}
    (hloop : D.IsLoopless) (hdeg : ((m + 1 : ℕ) : ℝ) ≤ (D.minOutDegree : ℝ)) : False := by
  have hsub : D.outNeighborSet 0 ⊆ (({0} : Set (Fin (m + 1)))ᶜ) := fun x hx h0 ↦ by
    rw [Digraph.mem_outNeighborSet_iff] at hx
    rw [Set.mem_singleton_iff.mp h0] at hx
    exact hloop.not_adj_self 0 hx
  have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Digraph.outDegree_def] at hc
  have hcmp : (({0} : Set (Fin (m + 1)))ᶜ).ncard = m := by
    have hs : (({0} : Set (Fin (m + 1)))ᶜ) = ((Finset.univ.erase (0 : Fin (m + 1)) :
        Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
      ext x; simp
    rw [hs, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  have hle : (D.outDegree 0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hc.trans_eq hcmp)
  have hlt : (D.minOutDegree : ℝ) ≤ (D.outDegree 0 : ℝ) := Nat.cast_le.mpr (D.minOutDegree_le 0)
  push_cast at hdeg
  linarith

theorem isDirChromaticAdmissible_one {W : Type*} (H : Digraph W) (k : ℕ) :
    IsDirChromaticAdmissible H k 1 := by
  refine ⟨1, fun n D hn hloop _ hdeg ↦ ?_⟩
  rcases n with _ | m
  · omega
  · exact (not_loopless_minOutDegree_ge_succ hloop (by simpa using hdeg)).elim

section
universe u

/-- Bridge from `IsDirChromaticAdmissible` on `Fin n` to arbitrary `[Fintype V]` types. -/
theorem IsDirChromaticAdmissible.colorable_of_fintype {W : Type*}
    {H : Digraph W} {k : ℕ} {d : ℝ} (hd : IsDirChromaticAdmissible H k d) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless → H.IsFree D →
      d * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      D.toSimpleGraphInclusive.Colorable k := by
  obtain ⟨N₀, hN₀⟩ := hd
  refine ⟨N₀, fun {V} _ D hcard hloop hfree hdeg ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : D.Iso (D.mapEquiv e) := D.isoMapEquiv e
  have hfree' : H.IsFree (D.mapEquiv e) := fun h ↦ hfree ((φ.containsCopy_iff_right).mpr h)
  have hloop' : (D.mapEquiv e).IsLoopless := φ.isLoopless_iff.mp hloop
  have hmin : D.minOutDegree ≤ (D.mapEquiv e).minOutDegree := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      have hr : Set.range D.outDegree = ∅ := Set.range_eq_empty_iff.mpr hempty
      rw [Digraph.minOutDegree_def, hr, Nat.sInf_empty]
      exact Nat.zero_le _
    · have hne : Nonempty (Fin (Fintype.card V)) := Fin.pos_iff_nonempty.mp hpos
      rw [Digraph.le_minOutDegree_iff]
      intro i
      have hdeg_eq := φ.outDegree_eq (e.symm i)
      have hφ : φ (e.symm i) = i := e.apply_symm_apply i
      rw [hφ] at hdeg_eq
      rw [hdeg_eq]
      exact D.minOutDegree_le _
  have hcol := hN₀ (Fintype.card V) (D.mapEquiv e) hcard hloop' hfree'
    (hdeg.trans (Nat.cast_le.mpr hmin))
  have hGiso : D.toSimpleGraphInclusive ≃g (D.mapEquiv e).toSimpleGraphInclusive :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] }
  exact (SimpleGraph.colorable_congr hGiso).mpr hcol

end

/-- The directed chromatic profile `δ⁺_χ(H, k)` of a digraph `H` (asymptotic formulation,
requiring `n ≥ N₀` for some `N₀`). -/
noncomputable def chromaticProfile {W : Type*} (H : Digraph W) (k : ℕ) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H k d}

lemma chromaticProfile_def {W : Type*} (H : Digraph W) (k : ℕ) :
    chromaticProfile H k = sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H k d} := by
  rfl

theorem bddBelow_chromaticProfileSet {W : Type*} (H : Digraph W) (k : ℕ) :
    BddBelow {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H k d} := ⟨0, fun _ h ↦ h.1⟩

theorem nonempty_chromaticProfileSet {W : Type*} (H : Digraph W) (k : ℕ) :
    {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissible H k d}.Nonempty :=
  ⟨1, zero_le_one, isDirChromaticAdmissible_one H k⟩

theorem chromaticProfile_nonneg {W : Type*} (H : Digraph W) (k : ℕ) :
    0 ≤ chromaticProfile H k :=
  le_csInf (nonempty_chromaticProfileSet H k) fun _ h ↦ h.1

theorem chromaticProfile_le_one {W : Type*} (H : Digraph W) (k : ℕ) :
    chromaticProfile H k ≤ 1 :=
  csInf_le (bddBelow_chromaticProfileSet H k) ⟨zero_le_one, isDirChromaticAdmissible_one H k⟩

/-- Exact (unguarded, all `n`) version of `IsDirChromaticAdmissible`, matching literal
`eq:profile` (`\forall n`). -/
def IsDirChromaticAdmissibleExact {W : Type*} (H : Digraph W) (k : ℕ) (d : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)),
    D.IsLoopless → H.IsFree D →
    d * (n : ℝ) ≤ (D.minOutDegree : ℝ) →
    D.toSimpleGraphInclusive.Colorable k

lemma isDirChromaticAdmissibleExact_def {W : Type*} (H : Digraph W) (k : ℕ) (d : ℝ) :
    IsDirChromaticAdmissibleExact H k d =
      (∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → H.IsFree D →
        d * (n : ℝ) ≤ (D.minOutDegree : ℝ) →
        D.toSimpleGraphInclusive.Colorable k) := by
  rfl

theorem IsDirChromaticAdmissibleExact.isDirChromaticAdmissible {W : Type*} {H : Digraph W}
    {k : ℕ} {d : ℝ} (h : IsDirChromaticAdmissibleExact H k d) :
    IsDirChromaticAdmissible H k d := ⟨0, fun n D _ ↦ h n D⟩

theorem isDirChromaticAdmissibleExact_one {W : Type*} (H : Digraph W) (k : ℕ) :
    IsDirChromaticAdmissibleExact H k 1 := by
  intro n D hloop _ hdeg
  rcases n with _ | m
  · exact SimpleGraph.Colorable.of_isEmpty k
  · exact (not_loopless_minOutDegree_ge_succ hloop (by simpa using hdeg)).elim

/-- Literal unguarded chromatic profile `inf {d ≥ 0 | ∀ n D, ...}`. -/
noncomputable def chromaticProfileExact {W : Type*} (H : Digraph W) (k : ℕ) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissibleExact H k d}

lemma chromaticProfileExact_def {W : Type*} (H : Digraph W) (k : ℕ) :
    chromaticProfileExact H k = sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticAdmissibleExact H k d} := by
  rfl

theorem chromaticProfile_le_chromaticProfileExact {W : Type*} (H : Digraph W) (k : ℕ) :
    chromaticProfile H k ≤ chromaticProfileExact H k :=
  csInf_le_csInf (bddBelow_chromaticProfileSet H k)
    ⟨1, zero_le_one, isDirChromaticAdmissibleExact_one H k⟩
    (fun _ ⟨h0, hex⟩ ↦ ⟨h0, hex.isDirChromaticAdmissible⟩)

/-- Admissibility predicate for the directed chromatic threshold `δ⁺_χ(H)`. -/
def IsDirChromaticThresholdAdmissible {W : Type*} (H : Digraph W) (d : ℝ) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → H.IsFree D →
    d * (n : ℝ) ≤ (D.minOutDegree : ℝ) → D.toSimpleGraphInclusive.Colorable C

lemma isDirChromaticThresholdAdmissible_def {W : Type*} (H : Digraph W) (d : ℝ) :
    IsDirChromaticThresholdAdmissible H d =
      (∃ C : ℕ, ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → H.IsFree D →
        d * (n : ℝ) ≤ (D.minOutDegree : ℝ) → D.toSimpleGraphInclusive.Colorable C) := by
  rfl

/-- The directed chromatic threshold `δ⁺_χ(H)` from Section 6. -/
noncomputable def directedChromaticThreshold {W : Type*} (H : Digraph W) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticThresholdAdmissible H d}

lemma directedChromaticThreshold_def {W : Type*} (H : Digraph W) :
    directedChromaticThreshold H =
      sInf {d : ℝ | 0 ≤ d ∧ IsDirChromaticThresholdAdmissible H d} := by
  rfl

end ChromaticProfile

/-! ### Pentagon Orientations (`fig:Orientations of C5`) -/

section PentagonOrientations

/-- The directed 5-cycle `\overrightarrow{C}_5` (`0 → 1 → 2 → 3 → 4 → 0`). -/
def c5Directed : Digraph (ZMod 5) := Digraph.orientedCycle 5 (fun _ ↦ true)

/-- The pentagon orientation `C'_5` with one backward edge (`0 → 1 → 2 → 3 → 4` and `0 → 4`). -/
def c5OneBack : Digraph (ZMod 5) := Digraph.orientedCycle 5 (fun i ↦ i != 4)

/-- The pentagon orientation `C''_5` (`0 → 1 → 2 → 3` and `0 → 4 → 3`). -/
def c5TwoBack : Digraph (ZMod 5) := Digraph.orientedCycle 5 (fun i ↦ decide (i.val < 3))

/-- The pentagon orientation `C'''_5` with two sources and two sinks
(`0 → 1 → 2 ← 3 → 4 ← 0`). -/
def c5TwoSinkTwoSource : Digraph (ZMod 5) :=
  Digraph.orientedCycle 5 (fun i ↦ decide (i = 0 ∨ i = 1 ∨ i = 3))

lemma c5Directed_def : c5Directed = Digraph.orientedCycle 5 (fun _ ↦ true) := by rfl
lemma c5OneBack_def : c5OneBack = Digraph.orientedCycle 5 (fun i ↦ i != 4) := by rfl
lemma c5TwoBack_def :
    c5TwoBack = Digraph.orientedCycle 5 (fun i ↦ decide (i.val < 3)) := by rfl
lemma c5TwoSinkTwoSource_def :
    c5TwoSinkTwoSource = Digraph.orientedCycle 5 (fun i ↦ decide (i = 0 ∨ i = 1 ∨ i = 3)) := by rfl

@[simp] theorem c5Directed_isOrientedCycle : c5Directed.IsOrientedCycle :=
  Digraph.isOrientedCycle_orientedCycle (by omega) _
@[simp] theorem c5OneBack_isOrientedCycle : c5OneBack.IsOrientedCycle :=
  Digraph.isOrientedCycle_orientedCycle (by omega) _
@[simp] theorem c5TwoBack_isOrientedCycle : c5TwoBack.IsOrientedCycle :=
  Digraph.isOrientedCycle_orientedCycle (by omega) _
@[simp] theorem c5TwoSinkTwoSource_isOrientedCycle : c5TwoSinkTwoSource.IsOrientedCycle :=
  Digraph.isOrientedCycle_orientedCycle (by omega) _

private def pentagonMap {V : Type*} (a b c d e : V) (i : ZMod 5) : V :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e

private lemma zmod5_cases (x : ZMod 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have hx : x.val < 5 := x.isLt
  rcases x with ⟨v, hv⟩
  change v < 5 at hx
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma pentagonMap_0 {V : Type*} (a b c d e : V) :
    pentagonMap a b c d e 0 = a := by simp [pentagonMap]

private lemma pentagonMap_1 {V : Type*} (a b c d e : V) :
    pentagonMap a b c d e 1 = b := by
  rw [pentagonMap]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

private lemma pentagonMap_2 {V : Type*} (a b c d e : V) :
    pentagonMap a b c d e 2 = c := by
  rw [pentagonMap]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    ((ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))

private lemma pentagonMap_3 {V : Type*} (a b c d e : V) :
    pentagonMap a b c d e 3 = d := by
  rw [pentagonMap]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    ((ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
      ((ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)))

private lemma pentagonMap_4 {V : Type*} (a b c d e : V) :
    pentagonMap a b c d e 4 = e := by
  rw [pentagonMap]
  exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
    ((ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
      ((ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd h (by decide))))

private lemma pentagonMap_injective {V : Type*} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup) : Injective (pentagonMap a b c d e) := by
  intro x y hxy
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pentagonMap_0, pentagonMap_1, pentagonMap_2, pentagonMap_3,
      pentagonMap_4] at hxy <;>
    first | rfl | (exfalso; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true] at hnodup; tauto)

/-- Constructing a copy of `c5OneBack` (`C'_5`) from five distinct vertices with
`a → b → c → d → e` and `a → e`. -/
theorem copy_c5OneBack_of_arcs {V : Type*} {D : Digraph V} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hde : D.Adj d e) (hae : D.Adj a e) :
    c5OneBack.ContainsCopy D := by
  refine ⟨⟨⟨pentagonMap a b c d e, fun {x y} hxy ↦ ?_⟩, pentagonMap_injective hnodup⟩⟩
  rw [c5OneBack_def, Digraph.orientedCycle_adj] at hxy
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pentagonMap_0, pentagonMap_1, pentagonMap_2, pentagonMap_3, pentagonMap_4] <;>
    first | (exfalso; exact absurd hxy (by decide)) | assumption

/-- Constructing a copy of `c5TwoBack` (`C''_5`) from five distinct vertices with
`a → b → c → d` and `a → e → d`. -/
theorem copy_c5TwoBack_of_arcs {V : Type*} {D : Digraph V} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hae : D.Adj a e) (hed : D.Adj e d) :
    c5TwoBack.ContainsCopy D := by
  refine ⟨⟨⟨pentagonMap a b c d e, fun {x y} hxy ↦ ?_⟩, pentagonMap_injective hnodup⟩⟩
  rw [c5TwoBack_def, Digraph.orientedCycle_adj] at hxy
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pentagonMap_0, pentagonMap_1, pentagonMap_2, pentagonMap_3, pentagonMap_4] <;>
    first | (exfalso; exact absurd hxy (by decide)) | assumption

/-- Constructing a copy of `c5TwoSinkTwoSource` (`C'''_5`) from five distinct vertices with
`a → b → c`, `d → c`, `d → e`, and `a → e`. -/
theorem copy_c5TwoSinkTwoSource_of_arcs {V : Type*} {D : Digraph V} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup)
    (hab : D.Adj a b) (hbc : D.Adj b c) (hdc : D.Adj d c) (hde : D.Adj d e) (hae : D.Adj a e) :
    c5TwoSinkTwoSource.ContainsCopy D := by
  refine ⟨⟨⟨pentagonMap a b c d e, fun {x y} hxy ↦ ?_⟩, pentagonMap_injective hnodup⟩⟩
  rw [c5TwoSinkTwoSource_def, Digraph.orientedCycle_adj] at hxy
  rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl <;>
    simp only [pentagonMap_0, pentagonMap_1, pentagonMap_2, pentagonMap_3, pentagonMap_4] <;>
    first | (exfalso; exact absurd hxy (by decide)) | assumption

end PentagonOrientations

/-! ### Five-Wheel-Like Configuration `\overrightarrow{W}_{r,t}` -/

section FiveWheelLike

/-- A 5-wheel-like configuration `\overrightarrow{W}_{r,t}` inside a digraph `D`: vertices
`v, w₁, w₂` forming `IsPathGraph3Compl` in `G(D)` and `(r - 2)`-vertex sets `Q₁, Q₂` with
`|Q₁ ∩ Q₂| = t` such that `Q_i ∪ {v}` and `Q_i ∪ {w_i}` each contain a spanning `T_{r-1}`. -/
structure IsFiveWheelLike {V : Type*} [DecidableEq V] (D : Digraph V) (r t : ℕ) (v w₁ w₂ : V)
    (Q₁ Q₂ : Finset V) : Prop where
  isPathGraph3Compl : D.toSimpleGraphInclusive.IsPathGraph3Compl v w₁ w₂
  v_notMem_left : v ∉ Q₁
  v_notMem_right : v ∉ Q₂
  w₁_notMem_left : w₁ ∉ Q₁
  w₂_notMem_right : w₂ ∉ Q₂
  card_left : Q₁.card = r - 2
  card_right : Q₂.card = r - 2
  card_inter : (Q₁ ∩ Q₂).card = t
  tt_left_v : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert v (Q₁ : Set V)))
  tt_left_w : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert w₁ (Q₁ : Set V)))
  tt_right_v : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert v (Q₂ : Set V)))
  tt_right_w : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert w₂ (Q₂ : Set V)))

theorem IsFiveWheelLike.w₁_notMem_right {V : Type*} [DecidableEq V] {D : Digraph V}
    {r t : ℕ} (hr : 3 ≤ r) {v w₁ w₂ : V} {Q₁ Q₂ : Finset V}
    (hW : IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂) : w₁ ∉ Q₂ := by
  intro hw₁
  have hcard : (insert v Q₂).card = r - 1 := by
    rw [Finset.card_insert_of_notMem hW.v_notMem_right, hW.card_right]; omega
  have htt : (transitiveTournament (r - 1)).ContainsCopy
      (D.induce ((insert v Q₂ : Finset V) : Set V)) := by
    rw [Finset.coe_insert]
    exact hW.tt_right_v
  have hadj := adj_of_containsCopy_transitiveTournament hcard htt
    (Finset.mem_insert_self v Q₂) (Finset.mem_insert_of_mem hw₁) hW.isPathGraph3Compl.ne_fst
  exact hW.isPathGraph3Compl.not_adj_fst hadj

theorem IsFiveWheelLike.w₂_notMem_left {V : Type*} [DecidableEq V] {D : Digraph V}
    {r t : ℕ} (hr : 3 ≤ r) {v w₁ w₂ : V} {Q₁ Q₂ : Finset V}
    (hW : IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂) : w₂ ∉ Q₁ := by
  intro hw₂
  have hcard : (insert v Q₁).card = r - 1 := by
    rw [Finset.card_insert_of_notMem hW.v_notMem_left, hW.card_left]; omega
  have htt : (transitiveTournament (r - 1)).ContainsCopy
      (D.induce ((insert v Q₁ : Finset V) : Set V)) := by
    rw [Finset.coe_insert]
    exact hW.tt_left_v
  have hadj := adj_of_containsCopy_transitiveTournament hcard htt
    (Finset.mem_insert_self v Q₁) (Finset.mem_insert_of_mem hw₂) hW.isPathGraph3Compl.ne_snd
  exact hW.isPathGraph3Compl.not_adj_snd hadj

/-- The vertex set of `\overrightarrow{W}_{r,t}` has cardinality `2 * r - t - 1` when `3 ≤ r`. -/
theorem IsFiveWheelLike.card_vertices {V : Type*} [DecidableEq V] {D : Digraph V}
    {r t : ℕ} (hr : 3 ≤ r) {v w₁ w₂ : V} {Q₁ Q₂ : Finset V}
    (hW : IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂) :
    (insert v (insert w₁ (insert w₂ (Q₁ ∪ Q₂)))).card = 2 * r - t - 1 := by
  have hw₁R := hW.w₁_notMem_right hr
  have hw₂L := hW.w₂_notMem_left hr
  have hvQ : v ∉ Q₁ ∪ Q₂ := fun h ↦ (Finset.mem_union.mp h).elim hW.v_notMem_left hW.v_notMem_right
  have hw₁Q : w₁ ∉ Q₁ ∪ Q₂ := fun h ↦ (Finset.mem_union.mp h).elim hW.w₁_notMem_left hw₁R
  have hw₂Q : w₂ ∉ Q₁ ∪ Q₂ := fun h ↦ (Finset.mem_union.mp h).elim hw₂L hW.w₂_notMem_right
  have hcardU := Finset.card_union_add_card_inter Q₁ Q₂
  rw [hW.card_left, hW.card_right, hW.card_inter] at hcardU
  have ht_le : t ≤ r - 2 := hW.card_inter ▸ hW.card_left ▸ Finset.card_le_card inter_subset_left
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hW.isPathGraph3Compl.ne_fst, hW.isPathGraph3Compl.ne_snd, hvQ⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hW.isPathGraph3Compl.fst_ne_snd, hw₁Q⟩),
    Finset.card_insert_of_notMem hw₂Q]
  omega

end FiveWheelLike

/-! ### Counting, Degree, and Regularity Primitives -/

section CountingAndDegrees

/-- Principle of inclusion-exclusion lower bound on finite intersections:
`∑ i ∈ I, |A i| ≤ |⋂ i ∈ I, A i| + (|I| - 1) * |U|` whenever `I.Nonempty` and `∀ i ∈ I, A i ⊆ U`.
Equivalently, `|⋂ i ∈ I, A i| ≥ ∑ i ∈ I, |A i| - (|I| - 1) * |U|`. -/
theorem inclusion_exclusion_biInter {ι α : Type*} [DecidableEq α] {I : Finset ι} (hI : I.Nonempty)
    (A : ι → Finset α) {U : Finset α} (hAU : ∀ i ∈ I, A i ⊆ U) :
    ∑ i ∈ I, (A i).card ≤ (I.inf' hI A).card + (I.card - 1) * U.card := by
  classical
  induction I using Finset.induction with
  | empty => exact absurd rfl hI.ne_empty
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_insert has, Finset.card_insert_of_notMem has]
      conv_rhs => rw [Finset.inf'_insert hs A]
      have hsub1 : A a ∪ s.inf' hs A ⊆ U := by
        refine Finset.union_subset (hAU a (Finset.mem_insert_self a s)) ?_
        obtain ⟨b, hb⟩ := hs
        exact (Finset.inf'_le (f := A) hb).trans (hAU b (Finset.mem_insert_of_mem hb))
      have hcard_u : (A a).card + (s.inf' hs A).card =
          (A a ∪ s.inf' hs A).card + (A a ∩ s.inf' hs A).card :=
        (Finset.card_union_add_card_inter _ _).symm
      have hle_U : (A a ∪ s.inf' hs A).card ≤ U.card := Finset.card_le_card hsub1
      have hih := ih hs fun b hb ↦ hAU b (Finset.mem_insert_of_mem hb)
      have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hs
      calc (A a).card + ∑ i ∈ s, (A i).card
          ≤ (A a).card + ((s.inf' hs A).card + (s.card - 1) * U.card) := Nat.add_le_add_left hih _
        _ = (A a ∪ s.inf' hs A).card + (A a ∩ s.inf' hs A).card + (s.card - 1) * U.card := by
            omega
        _ ≤ U.card + (A a ∩ s.inf' hs A).card + (s.card - 1) * U.card := by omega
        _ = (A a ∩ s.inf' hs A).card + s.card * U.card := by
            calc U.card + (A a ∩ s.inf' hs A).card + (s.card - 1) * U.card
                = (A a ∩ s.inf' hs A).card + (1 + (s.card - 1)) * U.card := by ring
              _ = (A a ∩ s.inf' hs A).card + s.card * U.card := by rw [Nat.add_sub_of_le hs1]
        _ = (A a ∩ s.inf' hs A).card + (s.card + 1 - 1) * U.card := by simp
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      simp

/-- Real-valued inclusion-exclusion lower bound for `Set.ncard` intersections over `I` inside a
finite type `V` (handles `I = ∅` uniformly without decidability requirements). -/
theorem real_inclusion_exclusion_biInter {ι V : Type*} [Fintype V] (I : Finset ι)
    (A : ι → Finset V) :
    ∑ i ∈ I, ((A i).card : ℝ) - ((I.card : ℝ) - 1) * (Fintype.card V : ℝ) ≤
      (({v : V | ∀ i ∈ I, v ∈ A i} : Set V).ncard : ℝ) := by
  classical
  by_cases hI : I.Nonempty
  · have hnat := inclusion_exclusion_biInter hI A (U := Finset.univ) fun _ _ ↦ Finset.subset_univ _
    have hinf : ((I.inf' hI A : Finset V) : Set V) = {v : V | ∀ i ∈ I, v ∈ A i} := by
      ext v; simp [Finset.mem_inf']
    rw [← Set.ncard_coe_finset, hinf, Finset.card_univ] at hnat
    have hr : (∑ i ∈ I, ((A i).card : ℝ)) ≤
        (({v : V | ∀ i ∈ I, v ∈ A i} : Set V).ncard : ℝ) +
          ((I.card - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
    have h1 : 1 ≤ I.card := Finset.card_pos.mpr hI
    rw [Nat.cast_sub h1, Nat.cast_one] at hr
    linarith
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hI
    have hset : ({v : V | ∀ i ∈ (∅ : Finset ι), v ∈ A i} : Set V) = (Finset.univ : Finset V) := by
      ext v; simp
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_sub, neg_mul]
    rw [hset, Set.ncard_coe_finset, Finset.card_univ]
    linarith

/-- In any finite nonempty digraph, there exists a vertex whose in-degree is at least `δ⁺(D)`. -/
theorem exists_minOutDegree_le_inDegree {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ u : V, D.minOutDegree ≤ D.inDegree u := by
  by_contra hno
  push Not at hno
  have h1 : ∑ u : V, D.inDegree u < ∑ _u : V, D.minOutDegree :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hno u
  have h2 : ∑ _u : V, D.minOutDegree ≤ ∑ u : V, D.outDegree u :=
    Finset.sum_le_sum fun u _ ↦ D.minOutDegree_le u
  rw [D.sum_outDegree_eq_sum_inDegree] at h2
  omega

/-- For `v ∈ S`, restricting `D` to `S` reduces `d⁺(v)` by at most `|V| - |S|`. -/
theorem outDegree_sub_le_outDegree_induce {V : Type*} [Fintype V] (D : Digraph V)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    D.outDegree v - (Fintype.card V - S.card) ≤ (D.induce (S : Set V)).outDegree ⟨v, hv⟩ := by
  classical
  have hout : D.outDegree v = #(Finset.univ.filter fun w ↦ D.Adj v w) :=
    D.outDegree_eq_card_filter v
  have hind : (D.induce (S : Set V)).outDegree ⟨v, hv⟩ = #(S.filter fun w ↦ D.Adj v w) := by
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨w.2, Digraph.induce_adj.mp (Finset.mem_filter.mp hw).2⟩
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro w hw
      have hwm := Finset.mem_filter.mp hw
      exact ⟨⟨w, hwm.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Digraph.induce_adj.mpr hwm.2⟩,
        rfl⟩
  rw [hout, hind]
  have hsub : Finset.univ.filter (fun w ↦ D.Adj v w) ⊆
      (S.filter fun w ↦ D.Adj v w) ∪ (Finset.univ \ S) := by
    intro w hw
    by_cases hws : w ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hws, (Finset.mem_filter.mp hw).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hws⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hc
  omega

/-- Underlying simple graph of an induced subdigraph equals the induced subgraph of the underlying
simple graph. -/
theorem toSimpleGraphInclusive_induce {V : Type*} (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce S := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.induce_adj,
    Digraph.induce_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (Subtype.ext heq), h⟩,
    fun ⟨hne, h⟩ ↦ ⟨fun heq ↦ hne (congrArg Subtype.val heq), h⟩⟩

/-- `(ε, d)`-reduced digraph `R` on `Fin k` associated to vertex clusters `parts : Fin k → Finset V`
in a digraph `D`: `R.Adj i j` iff `i ≠ j`, `(parts i, parts j)` is directed `ε`-regular, and
`d ≤ D.dirPairDensity (parts i) (parts j)`. -/
def reducedDigraph {V : Type*} (D : Digraph V) (ε d : ℝ) {k : ℕ}
    (parts : Fin k → Finset V) : Digraph (Fin k) where
  Adj i j := i ≠ j ∧ D.IsDirUniform ε (parts i) (parts j) ∧
    d ≤ D.dirPairDensity (parts i) (parts j)

lemma reducedDigraph_def {V : Type*} (D : Digraph V) (ε d : ℝ) {k : ℕ}
    (parts : Fin k → Finset V) :
    reducedDigraph D ε d parts = ⟨fun i j ↦ i ≠ j ∧ D.IsDirUniform ε (parts i) (parts j) ∧
      d ≤ D.dirPairDensity (parts i) (parts j)⟩ := by
  rfl

@[simp, grind =]
theorem reducedDigraph_adj {V : Type*} (D : Digraph V) (ε d : ℝ) {k : ℕ}
    (parts : Fin k → Finset V) (i j : Fin k) :
    (reducedDigraph D ε d parts).Adj i j ↔
      i ≠ j ∧ D.IsDirUniform ε (parts i) (parts j) ∧
        d ≤ D.dirPairDensity (parts i) (parts j) := by
  rfl

theorem reducedDigraph_isLoopless {V : Type*} (D : Digraph V) (ε d : ℝ) {k : ℕ}
    (parts : Fin k → Finset V) : (reducedDigraph D ε d parts).IsLoopless :=
  fun _ h ↦ h.1 rfl

end CountingAndDegrees

/-! ### Open Questions from Section 6 -/

section OpenQuestions

/-- Open Question 1 (Section 6): if two orientations `H₁, H₂` of the same finite simple graph `H`
satisfy `δ⁺_χ(H₁) > δ⁺_χ(H₂)`, does `δ⁺_χ(H₁, k) ≥ δ⁺_χ(H₂, k)` hold for all `k ≥ 2`? -/
def SectionSixQuestion1.{u} : Prop :=
  ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (H₁ H₂ : Digraph W),
    H₁.IsOrientationOf H → H₂.IsOrientationOf H →
    directedChromaticThreshold H₂ < directedChromaticThreshold H₁ →
    ∀ k : ℕ, 2 ≤ k → chromaticProfile H₂ k ≤ chromaticProfile H₁ k

/-- Open Question 2 (Section 6): explicit program to determine `δ⁺_χ(C, k)` for every `k ≥ 2`
and every orientation `C` of an odd cycle `C_{2ℓ+1}` (`ℓ ≥ 1`). -/
def SectionSixQuestion2 (ℓ k : ℕ) (dirs : ZMod (2 * ℓ + 1) → Bool) (r : ℝ) : Prop :=
  1 ≤ ℓ ∧ 2 ≤ k ∧ chromaticProfile (Digraph.orientedCycle (2 * ℓ + 1) dirs) k = r

/-- Open Question 3 (Section 6): quantitative improvement of `thm:app-of-AES` deleting at most
`C * n^{2 - α(r, t)}` arcs instead of `o(n^2)` with `α` independent of `ε`. -/
def SectionSixQuestion3.{u} : Prop :=
  ∀ (r t : ℕ), 3 ≤ r → 1 ≤ t →
    ∃ α : ℝ, 0 < α ∧ ∀ {ε : ℝ}, 0 < ε → ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        N₀ ≤ Fintype.card V → D.IsLoopless →
        ((transitiveTournament r).lexProd (⊥ : Digraph (Fin t))).IsFree D →
        ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) + ε) * (Fintype.card V : ℝ) ≤
          (D.minOutDegree : ℝ) →
        ∃ D' : Digraph V, D' ≤ D ∧ D'.toSimpleGraphInclusive.Colorable (r - 1) ∧
          ((D.arcCount - D'.arcCount : ℕ) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (2 - α)

end OpenQuestions

end Papers.arxiv_2509_07760
