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

public import Papers.arxiv_2503_07208.ArcSwapping
public import Papers.arxiv_2503_07208.LinearTerminalBound

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.4 & Section 6 Core: Irrelevant Vertices, Equivalence-Class Bound, and Kernel Size

This module formalizes Section 5.4 (*Finding Irrelevant Vertex from Large Equivalence Class*,
`main.tex:1354-1465`) and the core vertex-bound reduction rule of Section 6
(`main.tex:1513-1540`) of Jana, Kanesh, Kundu, Lokshtanov, and Saurabh (`arXiv:2503.07208v1`)
under standard Lean axioms:

1. **Irrelevant vertices `Z_Irrelevant = Z' \ Z_Relevant`** (`main.tex:1264, 1355`):
   `irrelevantVertices`, exact partition of `coreZ`, and the lower bound
   `3 ≤ ((irrelevantVertices T S Z k).ncard : ℤ)` whenever `6 * k + 7 ≤ (Z.ncard : ℤ)` and
   `((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2`.
2. **Observation 37** (`\label{obs:surearc-irv}`, `main.tex:1357-1368`):
   unconditional orientation `obs_surearc_irv_orientation`, literal `IsSureArc` on terminal-incident
   arcs `obs_surearc_irv_terminals`, inclusion-wise minimal avoidance `obs_surearc_irv_minimal`, and
   the `ZMod 11 ⊕ Fin 145` counterexample `exists_counterexample_obs_surearc_irv` (`k = 23`,
   `|S| = 11`, `|Z| = 145`) satisfying all Section 5 standing assumptions (`IsReducedRR1To5`,
   `|S| ≤ 4 * k`, `IsReducedManyTypes`, `IsReducedWrongArcs`).
3. **Reduction Rule 8 & Lemma 40**:
   `isSubsetFASTRevYes_induce`, `isSFeedbackArcSetRev_lift_of_irrelevantVertex` (`main.tex:1423`),
   `bigtype_sound` (`main.tex:1384-1458`), and `ncard_eqvCls_le_of_isReducedBigType`.
4. **Reduction Rule 9 & Constructive Section-5 Step Reducer**:
   standalone `vertex_bound_sound` and `not_isSubsetFASTRevYes_of_isReducedRR1To8`
   (`main.tex:1517-1537`) together with `reduceIrrelevantAndClasses`.

## Main declarations

- `Papers.arxiv_2503_07208.irrelevantVertices`,
  `Papers.arxiv_2503_07208.ncard_irrelevantVertices_ge_three`,
  `Papers.arxiv_2503_07208.nonempty_irrelevantVertices`
- `Papers.arxiv_2503_07208.obs_surearc_irv_orientation`,
  `Papers.arxiv_2503_07208.obs_surearc_irv_terminals`,
  `Papers.arxiv_2503_07208.obs_surearc_irv_minimal`,
  `Papers.arxiv_2503_07208.exists_counterexample_obs_surearc_irv` (`obs:surearc-irv`)
- `Papers.arxiv_2503_07208.isSFeedbackArcSetRev_lift_of_irrelevantVertex`,
  `Papers.arxiv_2503_07208.bigtype_sound` (`redrule:bigtype`),
  `Papers.arxiv_2503_07208.IsReducedBigType`,
  `Papers.arxiv_2503_07208.ncard_eqvCls_le_of_isReducedBigType` (`lem:ZZbound`)
- `Papers.arxiv_2503_07208.natCard_le_quadratic_of_isReduced`,
  `Papers.arxiv_2503_07208.vertex_bound_sound`,
  `Papers.arxiv_2503_07208.not_isSubsetFASTRevYes_of_isReducedRR1To8` (`redrule:vertex_bound`),
  `Papers.arxiv_2503_07208.Section5StepResult`,
  `Papers.arxiv_2503_07208.reduceIrrelevantAndClasses`,
  `Papers.arxiv_2503_07208.reduceIrrelevantAndClasses_spec`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 1354–1545):
  - `\label{obs:surearc-irv}` — `obs_surearc_irv_orientation`, `obs_surearc_irv_terminals`,
    `obs_surearc_irv_minimal`, `exists_counterexample_obs_surearc_irv`
  - `\label{redrule:bigtype}` — `isSFeedbackArcSetRev_lift_of_irrelevantVertex`, `bigtype_sound`
  - `\label{lem:ZZbound}` — `ncard_eqvCls_le_of_isReducedBigType`
  - `\label{redrule:vertex_bound}` — `vertex_bound_sound`,
    `not_isSubsetFASTRevYes_of_isReducedRR1To8`, `vertex_bound_sound_core`

## Formalization Notes

- **Observation 37 (`\label{obs:surearc-irv}`, `main.tex:1357-1368`, `arXiv:2503.07208v1`)**:
  Under Definition 29, `IsSureArc` quantifies over *all* solutions `F` of size
  at most `k`. When `sfas T S < k`, a non-minimal solution `F` of size at most `k` can redundantly
  reverse an arc between `tildeZMinus` and `irrelevantVertices` without creating any `$S$-cycle`,
  even when Reduction Rules 1–7 (`IsReducedRR1To5`, `|S| ≤ 4 * k`, `IsReducedManyTypes`,
  `IsReducedWrongArcs`) are all inapplicable (`exists_counterexample_obs_surearc_irv`). Orientation
  holds unconditionally (`obs_surearc_irv_orientation`), literal `IsSureArc` holds for all terminal
  arcs (`obs_surearc_irv_terminals`), and every inclusion-wise minimal solution of size at most `k`
  avoids all arcs in Observation 37 (`obs_surearc_irv_minimal`).
-/

namespace Papers.arxiv_2503_07208

@[expose] public section

open Finset Function Relation

/-! ### 1. Irrelevant Vertices `Z_Irrelevant` and Cardinality Lower Bounds -/

section IrrelevantVertices
variable {V : Type*}

/-- Irrelevant vertices `Z_{\irrelevant} = Z' \ Z_{\relevant}` inside `coreZ T Z k`
(`main.tex:1264, 1355`). -/
def irrelevantVertices (T : Digraph V) (S Z : Set V) (k : ℤ) : Set V :=
  coreZ T Z k \ relevantVertices T S Z k

lemma irrelevantVertices_def (T : Digraph V) (S Z : Set V) (k : ℤ) :
    irrelevantVertices T S Z k = coreZ T Z k \ relevantVertices T S Z k := rfl

@[simp, grind =] theorem mem_irrelevantVertices_iff {T : Digraph V} {S Z : Set V} {k : ℤ} {v : V} :
    v ∈ irrelevantVertices T S Z k ↔ v ∈ coreZ T Z k ∧ v ∉ relevantVertices T S Z k := .rfl

theorem irrelevantVertices_subset_coreZ (T : Digraph V) (S Z : Set V) (k : ℤ) :
    irrelevantVertices T S Z k ⊆ coreZ T Z k := Set.sdiff_subset

theorem irrelevantVertices_subset_Z (T : Digraph V) (S Z : Set V) (k : ℤ) :
    irrelevantVertices T S Z k ⊆ Z := fun _ h ↦ h.1.1

/-- `irrelevantVertices` and `relevantVertices` partition `coreZ T Z k`. -/
theorem ncard_irrelevantVertices_add_relevantVertices [Finite V] (T : Digraph V) (S Z : Set V)
    (k : ℤ) :
    (irrelevantVertices T S Z k).ncard + (relevantVertices T S Z k).ncard =
      (coreZ T Z k).ncard := by
  rw [irrelevantVertices_def, ← Set.ncard_union_eq disjoint_sdiff_self_left,
    Set.sdiff_union_of_subset (relevantVertices_subset_coreZ T S Z k)]

/-- General lower bound on `(irrelevantVertices T S Z k).ncard` in any finite tournament. -/
theorem ncard_irrelevantVertices_ge [Finite V] {T : Digraph V} (hT : T.IsTournament)
    (S Z : Set V) {k : ℤ} (hk : 0 ≤ k) :
    (Z.ncard : ℤ) - (4 * k + 2) - ((relevantVertices T S Z k).ncard : ℤ) ≤
      ((irrelevantVertices T S Z k).ncard : ℤ) := by
  have h1 := ncard_coreZ_ge_of_ncard_ge hT Z hk
  have h2 := ncard_irrelevantVertices_add_relevantVertices T S Z k; omega

/-- When `6 * k + 7 ≤ (Z.ncard : ℤ)` and `((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2`,
`irrelevantVertices T S Z k` contains at least `3` vertices (`main.tex:1379`). -/
theorem ncard_irrelevantVertices_ge_three [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S Z : Set V} {k : ℤ} (hk : 0 ≤ k) (hZ : 6 * k + 7 ≤ (Z.ncard : ℤ))
    (hrel : ((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2) :
    3 ≤ ((irrelevantVertices T S Z k).ncard : ℤ) := by
  have := ncard_irrelevantVertices_ge hT S Z hk; omega

/-- Nonemptiness of `irrelevantVertices T S Z k` under the hypotheses of `\label{redrule:bigtype}`.
-/
theorem nonempty_irrelevantVertices [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S Z : Set V} {k : ℤ} (hk : 0 ≤ k) (hZ : 6 * k + 7 ≤ (Z.ncard : ℤ))
    (hrel : ((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2) :
    (irrelevantVertices T S Z k).Nonempty := by
  have := ncard_irrelevantVertices_ge_three hT hk hZ hrel
  exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

end IrrelevantVertices

/-! ### 2. Observation 37 (`obs:surearc-irv`): Orientation, Minimal Avoidance, Counterexample -/

section ObsSureArcIrv
variable {V : Type*}

/-- Every vertex in `tildeZMinus ∪ S₁ ∪ catRLt` beats every vertex in `irrelevantVertices`
(`main.tex:1362`). -/
theorem adj_irrelevantVertices_of_mem_left {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} {a v : V}
    (ha : a ∈ tildeZMinus T (eqvCls T S S₁) k ∪ S₁ ∪ catRLt T S (eqvCls T S S₁) k)
    (hv : v ∈ irrelevantVertices T S (eqvCls T S S₁) k) :
    T.Adj a v := by
  obtain ⟨hvC, hv_not_rel⟩ := mem_irrelevantVertices_iff.mp hv
  rcases ha with (haMin | haS₁) | haRLt
  · have hne : a ≠ v := fun h ↦ by have h1 := haMin.2; have h2 := hvC.2.1; subst h; omega
    refine (hT.adj_or_adj hne).resolve_right fun hva ↦ hv_not_rel ?_
    rw [relevantVertices_def]; exact .inl (.inr ⟨hvC, a, haMin, hva⟩)
  · exact adj_of_mem_eqvCls_of_mem hvC.1 haS₁
  · have hne : a ≠ v := fun h ↦ (mem_remVertices_iff.mp haRLt.1).2 (h ▸ hvC.1)
    refine (hT.adj_or_adj hne).resolve_right fun hva ↦ hv_not_rel ?_
    rw [relevantVertices_def]; exact .inl (.inl (.inl ⟨hvC, a, haRLt, hva⟩))

/-- Every vertex in `irrelevantVertices` beats every vertex in `tildeZPlus ∪ (S \ S₁) ∪ catRGt`
(`main.tex:1364`). -/
theorem adj_irrelevantVertices_of_mem_right {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} {v b : V}
    (hv : v ∈ irrelevantVertices T S (eqvCls T S S₁) k)
    (hb : b ∈ tildeZPlus T (eqvCls T S S₁) k ∪ (S \ S₁) ∪ catRGt T S (eqvCls T S S₁) k) :
    T.Adj v b := by
  obtain ⟨hvC, hv_not_rel⟩ := mem_irrelevantVertices_iff.mp hv
  rcases hb with (hbPlus | hbS₂) | hbRGt
  · have hne : v ≠ b := fun h ↦ by have h1 := hbPlus.2; have h2 := hvC.2.2; subst h; omega
    refine (hT.adj_or_adj hne).resolve_right fun hbv ↦ hv_not_rel ?_
    rw [relevantVertices_def]; exact .inr ⟨hvC, b, hbPlus, hbv⟩
  · exact adj_of_mem_eqvCls_of_mem_sdiff hT hvC.1 hbS₂
  · have hne : v ≠ b := fun h ↦ (mem_remVertices_iff.mp hbRGt.1).2 (h ▸ hvC.1)
    refine (hT.adj_or_adj hne).resolve_right fun hbv ↦ hv_not_rel ?_
    rw [relevantVertices_def]; exact .inl (.inl (.inr ⟨hvC, b, hbRGt, hbv⟩))

/-- **Irrelevant-Vertex Arc Orientation** (`\label{obs:surearc-irv}`, `main.tex:1357-1368`):
all arcs between `tildeZMinus ∪ S₁ ∪ catRLt` and `irrelevantVertices` go to `irrelevantVertices`,
and all arcs between `irrelevantVertices` and `tildeZPlus ∪ (S \ S₁) ∪ catRGt` go from
`irrelevantVertices`. -/
theorem obs_surearc_irv_orientation {T : Digraph V} (hT : T.IsTournament)
    (S S₁ : Set V) (k : ℤ) :
    let Z := eqvCls T S S₁
    (∀ e ∈ arcsBetween T (tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k) (irrelevantVertices T S Z k),
      e.1 ∈ tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k ∧ e.2 ∈ irrelevantVertices T S Z k) ∧
    (∀ e ∈ arcsBetween T (irrelevantVertices T S Z k)
        (tildeZPlus T Z k ∪ (S \ S₁) ∪ catRGt T S Z k),
      e.1 ∈ irrelevantVertices T S Z k ∧ e.2 ∈ tildeZPlus T Z k ∪ (S \ S₁) ∪ catRGt T S Z k) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases he with ⟨hadj, h12 | h21⟩
    · exact h12
    · exact (hT.isOriented.not_adj_symm hadj
        (adj_irrelevantVertices_of_mem_left hT h21.2 h21.1)).elim
  · rcases he with ⟨hadj, h12 | h21⟩
    · exact h12
    · exact (hT.isOriented.not_adj_symm hadj
        (adj_irrelevantVertices_of_mem_right hT h21.2 h21.1)).elim

/-- **Sure Arcs Incident to Terminals Around `irrelevantVertices`**:
every arc between `S₁` and `irrelevantVertices` and between `irrelevantVertices` and `S \ S₁` is a
literal `IsSureArc`. -/
theorem obs_surearc_irv_terminals [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hS₁ : S₁ ⊆ S) :
    let Z := eqvCls T S S₁
    (∀ e ∈ arcsBetween T S₁ (irrelevantVertices T S Z k), IsSureArc T S k e) ∧
    (∀ e ∈ arcsBetween T (irrelevantVertices T S Z k) (S \ S₁), IsSureArc T S k e) := by
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rcases he with ⟨hadj, h12 | h21⟩
    · exact (obs_sure_arc_left_coreZ (e := e) hT hS₁ ⟨hadj, .inl ⟨h12.1, h12.2.1⟩⟩).2
    · exact (obs_sure_arc_left_coreZ (e := e) hT hS₁ ⟨hadj, .inr ⟨h21.1.1, h21.2⟩⟩).2
  · rcases he with ⟨hadj, h12 | h21⟩
    · exact (obs_sure_arc_coreZ_right (S₁ := S₁) (e := e) hT ⟨hadj, .inl ⟨h12.1.1, h12.2⟩⟩).2
    · exact (obs_sure_arc_coreZ_right (S₁ := S₁) (e := e) hT ⟨hadj, .inr ⟨h21.1, h21.2.1⟩⟩).2

private lemma idx_le_of_reflTransGen {D : Digraph V} (hD : D.IsOriented) {S : Set V}
    (ord : STopologicalOrdering D S) {u v : V} (h : ReflTransGen D.Adj u v) :
    ord.idx u ≤ ord.idx v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (ord.idx_le_of_adj hD hxy)

private lemma adj_of_reflTransGen_of_mem_S {D : Digraph V} (hD : D.IsOriented) {S : Set V}
    (ord : STopologicalOrdering D S) {u v : V} (hne : u ≠ v) (hS : u ∈ S ∨ v ∈ S)
    (h : ReflTransGen D.Adj u v) : D.Adj u v := by
  have hle := idx_le_of_reflTransGen hD ord h
  have hlt : ord.idx u < ord.idx v := by
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    rcases hS with huS | hvS
    · have hv : v ∈ ord.part (ord.idx u) := heq ▸ ord.mem_part_idx v
      rw [ord.part_idx_of_mem_S huS, Set.mem_singleton_iff] at hv
      exact hv.symm
    · have hu : u ∈ ord.part (ord.idx v) := heq ▸ ord.mem_part_idx u
      rw [ord.part_idx_of_mem_S hvS, Set.mem_singleton_iff] at hu
      exact hu
  exact ord.adj_of_lt hlt (ord.mem_part_idx u) (ord.mem_part_idx v)

private lemma exists_s_on_bypass_of_minimal_rev [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {F : Set (V × V)} (hmin : Minimal (IsSFeedbackArcSetRev T S) F)
    {u v : V} (huvF : (u, v) ∈ F) :
    ∃ s ∈ S, ReflTransGen (reverseArcs T F).Adj v s ∧ ReflTransGen (reverseArcs T F).Adj s u := by
  classical
  have hmin_del : Minimal (IsSFeedbackArcSet T S) F :=
    (IsTournament.minimal_isSFeedbackArcSet_iff hT).mpr hmin
  have hnot : ¬ IsSFeedbackArcSet T S (F \ {(u, v)}) := fun hF' ↦
    (hmin_del.2 hF' Set.sdiff_subset huvF).2 rfl
  rw [isSFeedbackArcSet_iff, not_and] at hnot
  have hnot_acyc := hnot (Set.sdiff_subset.trans hmin.prop.1)
  rw [isSAcyclic_iff, not_not] at hnot_acyc
  obtain ⟨C, hC, s, hsS, hsC⟩ := hnot_acyc
  have huvC : (u, v) ∈ cycleArcSet C := by
    by_contra hnC
    have hC_delF : (deleteArcs T F).IsDirectedCycle C := by
      rw [isDirectedCycle_iff_cycleArcSet_subset] at hC ⊢
      refine ⟨hC.1, hC.2.1, fun p hp ↦ ?_⟩
      have hp' := hC.2.2 hp
      exact ⟨hp'.1, fun hpF ↦ hp'.2 ⟨hpF, fun hpeq ↦ hnC (hpeq ▸ hp)⟩⟩
    exact hmin_del.prop.2 ⟨C, hC_delF, s, hsS, hsC⟩
  have hvC : v ∈ C := (mem_of_mem_cycleArcSet huvC).2
  let R := C.rotate (C.idxOf v)
  have hR : (deleteArcs T (F \ {(u, v)})).IsDirectedCycle R := hC.rotate (C.idxOf v)
  have hRhead : R.head hR.ne_nil = v := head_rotate_idxOf hvC hR.ne_nil
  have heR : (u, v) ∈ cycleArcSet R := (cycleArcSet_rotate C (C.idxOf v)).symm ▸ huvC
  have hnot_path : (u, v) ∉ pathArcSet R := by
    cases hR_eq : R with
    | nil => exact absurd hR_eq hR.ne_nil
    | cons a tail =>
      have ha : a = v := by simpa [hR_eq] using hRhead
      subst ha
      intro hp
      have hm := mem_of_mem_pathArcSet hp
      have hnd := List.nodup_cons.mp (hR_eq ▸ hR.nodup)
      have htail_mem : ∀ {z : V} {ts : List V} {p : V × V}, p ∈ pathArcSet (z :: ts) → p.2 ∈ ts :=
        by
          intro z ts; induction ts generalizing z with
          | nil => simp
          | cons w ws ih =>
            intro p hp'
            rcases Set.mem_insert_iff.mp hp' with rfl | hr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem w (ih hr)
      exact hnd.1 (htail_mem hp)
  have hu_last : u = R.getLast hR.ne_nil :=
    (Prod.mk.inj (((cycleArcSet_of_ne_nil hR.ne_nil) ▸ heR).resolve_right hnot_path)).1
  have hch_rev : R.IsChain (reverseArcs T F).Adj := by
    rw [isChain_iff_pathArcSet_subset]
    intro p hp
    have hp_del := (isChain_iff_pathArcSet_subset.mp hR.isChain) hp
    exact ⟨.inl hp_del.1, fun hpF ↦ hp_del.2 ⟨hpF, fun hpeq ↦ hnot_path (hpeq ▸ hp)⟩⟩
  have hsR : s ∈ R := List.mem_rotate.mpr hsC
  obtain ⟨h1, h2⟩ := reflTransGen_of_isChain_mem hR.ne_nil hch_rev hsR
  exact ⟨s, hsS, hRhead ▸ h1, hu_last ▸ h2⟩

/-- **Minimal-Solution Avoidance Around `irrelevantVertices`** (`\label{obs:surearc-irv}`,
`main.tex:1357-1368`): when `0 ≤ k` and `6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ)`, *every*
inclusion-wise minimal solution `F` of `(T, S, k)` of size at most `k` avoids all arcs in
`arcsBetween T (tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k) (irrelevantVertices T S Z k)` and
`arcsBetween T (irrelevantVertices T S Z k) (tildeZPlus T Z k ∪ (S \ S₁) ∪ catRGt T S Z k)`. -/
theorem obs_surearc_irv_minimal [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 6 ≤ ((eqvCls T S S₁).ncard : ℤ))
    {F : Set (V × V)} (hmin : Minimal (IsSFeedbackArcSetRev T S) F) (hFk : (F.ncard : ℤ) ≤ k) :
    let Z := eqvCls T S S₁
    (∀ e ∈ arcsBetween T (tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k) (irrelevantVertices T S Z k),
      e ∉ F) ∧
    (∀ e ∈ arcsBetween T (irrelevantVertices T S Z k)
        (tildeZPlus T Z k ∪ (S \ S₁) ∪ catRGt T S Z k), e ∉ F) := by
  set Z := eqvCls T S S₁
  set Z' := coreZ T Z k with hZ'_def
  let TF := reverseArcs T F
  have hFfin : F.Finite := Set.toFinite F
  have hTF : TF.IsTournament := isTournament_reverseArcs hT hmin.prop.1
  have hno_tri := (isSAcyclic_iff_not_exists_isSTriangle hTF).mp hmin.prop.2
  obtain ⟨ord⟩ := (nonempty_sTopologicalOrdering_iff hTF).mpr hno_tri
  have hZ'_card : 2 * k + 4 ≤ (Z'.ncard : ℤ) := by
    have h1 := ncard_coreZ_ge_of_ncard_ge hT Z hk; rw [← hZ'_def] at h1; omega
  obtain ⟨hor₁, hor₂⟩ := obs_surearc_irv_orientation hT S S₁ k
  obtain ⟨hterm₁, hterm₂⟩ := obs_surearc_irv_terminals hT hS₁
  refine ⟨fun ⟨a, v⟩ he havF ↦ ?_, fun ⟨v, b⟩ he hvbF ↦ ?_⟩
  · obtain ⟨ha, hv⟩ := hor₁ (a, v) he
    change a ∈ tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k at ha
    change v ∈ irrelevantVertices T S Z k at hv
    rcases ha with (haMin | haS₁) | haRLt
    · obtain ⟨s, hsS, hvs, hsa⟩ := exists_s_on_bypass_of_minimal_rev hT hmin havF
      have hv_ne_s : v ≠ s := fun h ↦ hv.1.1.1 (h ▸ hsS)
      have ha_ne_s : s ≠ a := fun h ↦ haMin.1.1 (h ▸ hsS)
      have hTF_vs : TF.Adj v s := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hv_ne_s
        (.inr hsS) hvs
      have hsS₂ : s ∈ S \ S₁ := ⟨hsS, fun hs₁ ↦ hTF.isOriented.not_adj_symm hTF_vs
        ⟨.inl (adj_of_mem_eqvCls_of_mem hv.1.1 hs₁),
          (hterm₁ (s, v) ⟨adj_of_mem_eqvCls_of_mem hv.1.1 hs₁, .inl ⟨hs₁, hv⟩⟩).2
            F hFfin hFk hmin.prop⟩⟩
      have hTF_sa : TF.Adj s a := adj_of_reflTransGen_of_mem_S hTF.isOriented ord ha_ne_s
        (.inl hsS) hsa
      have ha_notZ' : a ∉ Z' := fun hc ↦ by have := haMin.2; have := hc.2.1; omega
      have hsum := inDegIn_add_outDegIn_of_notMem hT ha_notZ'
      have hin_le : inDegIn T Z' a ≤ inDegIn T Z a := inDegIn_mono (coreZ_subset T Z k) a
      have hout_ge : k + 4 ≤ ((Z' ∩ T.outNeighborSet a).ncard : ℤ) := by
        rw [← outDegIn_def]; have := haMin.2; omega
      have hex_x : ∃ x ∈ Z' ∩ T.outNeighborSet a, (a, x) ∉ F := by
        by_contra hall; push Not at hall
        have := Set.ncard_le_ncard_of_injOn (Prod.mk a) hall (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
          hFfin; omega
      obtain ⟨x, ⟨hxZ', hax⟩, haxF⟩ := hex_x
      have hTF_ax : TF.Adj a x := ⟨.inl hax, haxF⟩
      have hsure_xs := (obs_sure_arc_coreZ_right (S₁ := S₁) (e := (x, s)) hT
        ⟨adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hsS₂, .inl ⟨hxZ', hsS₂⟩⟩).2
      have hTF_xs : TF.Adj x s :=
        ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hsS₂), hsure_xs.2 F hFfin hFk hmin.prop⟩
      exact hno_tri ⟨{s, a, x}, ⟨s, a, x, ha_ne_s, hTF.isLoopless.ne_of_adj hTF_ax,
        (hTF.isLoopless.ne_of_adj hTF_xs).symm, rfl, hTF_sa, hTF_ax, hTF_xs⟩, s, by simp, hsS⟩
    · exact (hterm₁ (a, v) ⟨he.1, .inl ⟨haS₁, hv⟩⟩).2 F hFfin hFk hmin.prop havF
    · obtain ⟨s, hsS, hvs, hsa⟩ := exists_s_on_bypass_of_minimal_rev hT hmin havF
      have hv_ne_s : v ≠ s := fun h ↦ hv.1.1.1 (h ▸ hsS)
      have ha_ne_s : s ≠ a := fun h ↦ (mem_remVertices_iff.mp haRLt.1).1 (h ▸ hsS)
      have hTF_vs : TF.Adj v s := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hv_ne_s
        (.inr hsS) hvs
      have hsS₂ : s ∈ S \ S₁ := ⟨hsS, fun hs₁ ↦ hTF.isOriented.not_adj_symm hTF_vs
        ⟨.inl (adj_of_mem_eqvCls_of_mem hv.1.1 hs₁),
          (hterm₁ (s, v) ⟨adj_of_mem_eqvCls_of_mem hv.1.1 hs₁, .inl ⟨hs₁, hv⟩⟩).2
            F hFfin hFk hmin.prop⟩⟩
      have hTF_sa : TF.Adj s a := adj_of_reflTransGen_of_mem_S hTF.isOriented ord ha_ne_s
        (.inl hsS) hsa
      have hout_ge : k + 1 ≤ ((Z' ∩ T.outNeighborSet a).ncard : ℤ) := by
        rw [← outDegIn_def]; exact haRLt.2.2
      have hex_x : ∃ x ∈ Z' ∩ T.outNeighborSet a, (a, x) ∉ F := by
        by_contra hall; push Not at hall
        have := Set.ncard_le_ncard_of_injOn (Prod.mk a) hall (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
          hFfin; omega
      obtain ⟨x, ⟨hxZ', hax⟩, haxF⟩ := hex_x
      have hTF_ax : TF.Adj a x := ⟨.inl hax, haxF⟩
      have hsure_xs := (obs_sure_arc_coreZ_right (S₁ := S₁) (e := (x, s)) hT
        ⟨adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hsS₂, .inl ⟨hxZ', hsS₂⟩⟩).2
      have hTF_xs : TF.Adj x s :=
        ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hsS₂), hsure_xs.2 F hFfin hFk hmin.prop⟩
      exact hno_tri ⟨{s, a, x}, ⟨s, a, x, ha_ne_s, hTF.isLoopless.ne_of_adj hTF_ax,
        (hTF.isLoopless.ne_of_adj hTF_xs).symm, rfl, hTF_sa, hTF_ax, hTF_xs⟩, s, by simp, hsS⟩
  · obtain ⟨hv, hb⟩ := hor₂ (v, b) he
    change v ∈ irrelevantVertices T S Z k at hv
    change b ∈ tildeZPlus T Z k ∪ (S \ S₁) ∪ catRGt T S Z k at hb
    rcases hb with (hbPlus | hbS₂) | hbRGt
    · obtain ⟨s, hsS, hbs, hsv⟩ := exists_s_on_bypass_of_minimal_rev hT hmin hvbF
      have hv_ne_s : s ≠ v := fun h ↦ hv.1.1.1 (h ▸ hsS)
      have hb_ne_s : b ≠ s := fun h ↦ hbPlus.1.1 (h ▸ hsS)
      have hTF_sv : TF.Adj s v := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hv_ne_s
        (.inl hsS) hsv
      have hsS₁ : s ∈ S₁ := by
        by_contra hsnot
        exact hTF.isOriented.not_adj_symm hTF_sv
          ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hv.1.1 ⟨hsS, hsnot⟩),
            (hterm₂ (v, s) ⟨adj_of_mem_eqvCls_of_mem_sdiff hT hv.1.1 ⟨hsS, hsnot⟩,
              .inl ⟨hv, ⟨hsS, hsnot⟩⟩⟩).2 F hFfin hFk hmin.prop⟩
      have hTF_bs : TF.Adj b s := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hb_ne_s
        (.inr hsS) hbs
      have hb_notZ' : b ∉ Z' := fun hc ↦ by have := hbPlus.2; have := hc.2.2; omega
      have hsum := inDegIn_add_outDegIn_of_notMem hT hb_notZ'
      have hout_le : outDegIn T Z' b ≤ outDegIn T Z b := outDegIn_mono (coreZ_subset T Z k) b
      have hin_ge : k + 4 ≤ ((Z' ∩ T.inNeighborSet b).ncard : ℤ) := by
        rw [← inDegIn_def]; have := hbPlus.2; omega
      have hex_x : ∃ x ∈ Z' ∩ T.inNeighborSet b, (x, b) ∉ F := by
        by_contra hall; push Not at hall
        have := Set.ncard_le_ncard_of_injOn (fun x ↦ (x, b)) hall
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) hFfin; omega
      obtain ⟨x, ⟨hxZ', hxb⟩, hxbF⟩ := hex_x
      have hTF_xb : TF.Adj x b := ⟨.inl hxb, hxbF⟩
      have hsure_sx := (obs_sure_arc_left_coreZ (e := (s, x)) hT hS₁
        ⟨adj_of_mem_eqvCls_of_mem hxZ'.1 hsS₁, .inl ⟨hsS₁, hxZ'⟩⟩).2
      have hTF_sx : TF.Adj s x :=
        ⟨.inl (adj_of_mem_eqvCls_of_mem hxZ'.1 hsS₁), hsure_sx.2 F hFfin hFk hmin.prop⟩
      exact hno_tri ⟨{s, x, b}, ⟨s, x, b, hTF.isLoopless.ne_of_adj hTF_sx,
        hTF.isLoopless.ne_of_adj hTF_xb, hb_ne_s.symm, rfl, hTF_sx, hTF_xb, hTF_bs⟩,
        s, by simp, hsS⟩
    · exact (hterm₂ (v, b) ⟨he.1, .inl ⟨hv, hbS₂⟩⟩).2 F hFfin hFk hmin.prop hvbF
    · obtain ⟨s, hsS, hbs, hsv⟩ := exists_s_on_bypass_of_minimal_rev hT hmin hvbF
      have hv_ne_s : s ≠ v := fun h ↦ hv.1.1.1 (h ▸ hsS)
      have hb_ne_s : b ≠ s := fun h ↦ (mem_remVertices_iff.mp hbRGt.1).1 (h ▸ hsS)
      have hTF_sv : TF.Adj s v := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hv_ne_s
        (.inl hsS) hsv
      have hsS₁ : s ∈ S₁ := by
        by_contra hsnot
        exact hTF.isOriented.not_adj_symm hTF_sv
          ⟨.inl (adj_of_mem_eqvCls_of_mem_sdiff hT hv.1.1 ⟨hsS, hsnot⟩),
            (hterm₂ (v, s) ⟨adj_of_mem_eqvCls_of_mem_sdiff hT hv.1.1 ⟨hsS, hsnot⟩,
              .inl ⟨hv, ⟨hsS, hsnot⟩⟩⟩).2 F hFfin hFk hmin.prop⟩
      have hTF_bs : TF.Adj b s := adj_of_reflTransGen_of_mem_S hTF.isOriented ord hb_ne_s
        (.inr hsS) hbs
      have hin_ge : k + 1 ≤ ((Z' ∩ T.inNeighborSet b).ncard : ℤ) := by
        rw [← inDegIn_def]; exact hbRGt.2.1
      have hex_x : ∃ x ∈ Z' ∩ T.inNeighborSet b, (x, b) ∉ F := by
        by_contra hall; push Not at hall
        have := Set.ncard_le_ncard_of_injOn (fun x ↦ (x, b)) hall
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) hFfin; omega
      obtain ⟨x, ⟨hxZ', hxb⟩, hxbF⟩ := hex_x
      have hTF_xb : TF.Adj x b := ⟨.inl hxb, hxbF⟩
      have hsure_sx := (obs_sure_arc_left_coreZ (e := (s, x)) hT hS₁
        ⟨adj_of_mem_eqvCls_of_mem hxZ'.1 hsS₁, .inl ⟨hsS₁, hxZ'⟩⟩).2
      have hTF_sx : TF.Adj s x :=
        ⟨.inl (adj_of_mem_eqvCls_of_mem hxZ'.1 hsS₁), hsure_sx.2 F hFfin hFk hmin.prop⟩
      exact hno_tri ⟨{s, x, b}, ⟨s, x, b, hTF.isLoopless.ne_of_adj hTF_sx,
        hTF.isLoopless.ne_of_adj hTF_xb, hb_ne_s.symm, rfl, hTF_sx, hTF_xb, hTF_bs⟩,
        s, by simp, hsS⟩

/-- **Counterexample to literal `IsSureArc` in `\label{obs:surearc-irv}`** (`main.tex:1357-1368`):
on `T = paleyQR11.dijoin (Digraph.ofLinearOrder inferInstance)` (`ZMod 11 ⊕ Fin 145`),
`S = S₁ = Set.range Sum.inl` (`|S| = 11 > 0`, `¬ IsSAcyclic T S`), and `k = 23 > 1`, all Section 5
standing assumptions (`IsReducedRR1To5 T S k`, `(S.ncard : ℤ) ≤ 4 * k`, `IsReducedManyTypes T S k`,
`IsReducedWrongArcs T S Z k`, `6 * k + 7 ≤ (Z.ncard : ℤ)`,
`((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2`, `IsSubsetFASTRevYes T S k`) hold
simultaneously, yet `(.inr 0, .inr 24)` between `tildeZMinus T Z k` and `irrelevantVertices T S Z k`
is reversed by a valid size-`23` solution, so `¬ IsSureArc T S k (.inr 0, .inr 24)`. -/
theorem exists_counterexample_obs_surearc_irv :
    ∃ (T : Digraph (ZMod 11 ⊕ Fin 145)) (S S₁ : Set (ZMod 11 ⊕ Fin 145)) (k : ℤ)
      (a v : ZMod 11 ⊕ Fin 145),
      let Z := eqvCls T S S₁
      1 < k ∧ T.IsTournament ∧ S₁ ⊆ S ∧ S.Nonempty ∧ ¬ IsSAcyclic T S ∧
      IsReducedRR1To5 T S k ∧ (S.ncard : ℤ) ≤ 4 * k ∧
      IsReducedManyTypes T S k ∧ IsReducedWrongArcs T S Z k ∧
      6 * k + 7 ≤ (Z.ncard : ℤ) ∧ ((relevantVertices T S Z k).ncard : ℤ) ≤ 2 * k + 2 ∧
      IsSubsetFASTRevYes T S k ∧
      (a, v) ∈ arcsBetween T (tildeZMinus T Z k ∪ S₁ ∪ catRLt T S Z k)
        (irrelevantVertices T S Z k) ∧
      ¬ IsSureArc T S k (a, v) := by
  let D₂ : Digraph (Fin 145) := Digraph.ofLinearOrder inferInstance
  let T : Digraph (ZMod 11 ⊕ Fin 145) := paleyQR11.dijoin D₂
  let S : Set (ZMod 11 ⊕ Fin 145) := Set.range Sum.inl
  set Z := eqvCls T S S
  have hT : T.IsTournament :=
    isTournament_paleyQR11.dijoin (Digraph.isTournament_ofLinearOrder inferInstance)
  have hS_ncard : S.ncard = 11 := by
    rw [show S = Sum.inl '' Set.univ from Set.image_univ.symm,
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, Nat.card_zmod]
  have htri_qr : ∀ x : ZMod 11, T.IsCyclicTriangle {.inl x, .inl (x + 1), .inl (x + 2)} := by
    have hdec : ∀ x : ZMod 11, x ≠ x + 1 ∧ x + 1 ≠ x + 2 ∧ x ≠ x + 2 ∧
        paleyQR11.Adj x (x + 1) ∧ paleyQR11.Adj (x + 1) (x + 2) ∧ paleyQR11.Adj (x + 2) x := by
      decide
    intro x; obtain ⟨h01, h12, h02, ha1, ha2, ha3⟩ := hdec x
    exact ⟨.inl x, .inl (x + 1), .inl (x + 2), Sum.inl_injective.ne h01,
      Sum.inl_injective.ne h12, Sum.inl_injective.ne h02, rfl, ha1, ha2, ha3⟩
  have htri_all : EveryTerminalInTriangle T S := by
    rintro _ ⟨x, rfl⟩; exact ⟨_, htri_qr x, by simp⟩
  have hnot_acyc : ¬ IsSAcyclic T S := fun hacyc ↦
    (isSAcyclic_iff_not_exists_isSTriangle hT).mp hacyc
      ⟨_, htri_qr 0, .inl 0, by simp, ⟨0, rfl⟩⟩
  have hno_many : NoManySTrianglesOnArcs T S 23 := by
    rintro (u | u) (v | v) huv
    · have hsub : {w : ZMod 11 ⊕ Fin 145 | w ≠ .inl u ∧ w ≠ .inl v ∧ T.Adj (.inl v) w ∧
          T.Adj w (.inl u) ∧ (Sum.inl u ∈ S ∨ Sum.inl v ∈ S ∨ w ∈ S)} ⊆ S := by
        rintro (z | z) ⟨_, _, _, hzu, _⟩; exacts [⟨z, rfl⟩, False.elim hzu]
      have hle := Set.ncard_le_ncard hsub; rw [hS_ncard] at hle; omega
    · have hemp : {w : ZMod 11 ⊕ Fin 145 | w ≠ .inl u ∧ w ≠ .inr v ∧ T.Adj (.inr v) w ∧
          T.Adj w (.inl u) ∧ (Sum.inl u ∈ S ∨ Sum.inr v ∈ S ∨ w ∈ S)} = ∅ := by
        ext (z | z) <;> simp [T]
      rw [hemp, Set.ncard_empty]; omega
    · exact False.elim huv
    · have hemp : {w : ZMod 11 ⊕ Fin 145 | w ≠ .inr u ∧ w ≠ .inr v ∧ T.Adj (.inr v) w ∧
          T.Adj w (.inr u) ∧ (Sum.inr u ∈ S ∨ Sum.inr v ∈ S ∨ w ∈ S)} = ∅ := by
        ext (z | z)
        · simp [T]
        · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, T,
            Digraph.dijoin_adj_inr_inr, D₂, Digraph.ofLinearOrder_adj]
          intro _ _ hvz hzu _; exact lt_asymm (lt_trans huv hvz) hzu
      rw [hemp, Set.ncard_empty]; omega
  have hsafe_red : IsReducedSafePartition T S := by
    intro σ P hsafe; by_contra hne_empty
    obtain ⟨⟨x₀, y₀⟩, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
    obtain ⟨_, cert, hcert, _⟩ := id hsafe
    obtain ⟨_, ⟨hpath₀, hhead₀, _⟩, _, ⟨us, rfl⟩, hs_mem⟩ := hcert (x₀, y₀) he₀
    dsimp only at hhead₀
    have hch₀ : (cert (x₀, y₀)).IsChain T.Adj := isChain_iff_pathArcSet_subset.mpr
      ((isChain_iff_pathArcSet_subset.mp hpath₀.isChain).trans
        (Set.inter_subset_left.trans fun _ h ↦ h.1))
    have hhead₀_eq := Option.some.inj ((List.head?_eq_some_head hpath₀.ne_nil).symm.trans hhead₀)
    rcases y₀ with v₀ | v₀
    · rcases x₀ with u₀ | u₀
      · have htrapL : ∀ u v : ZMod 11, ∀ c : List (ZMod 11 ⊕ Fin 145), c.IsChain T.Adj →
            c.head? = some (.inl v) → c.getLast? = some (.inl u) →
            ∀ z ∈ c, z ∈ Set.range Sum.inl := fun u _ c hch _ hlast ↦ by
          have hne : c ≠ [] := fun h ↦ by simp [h] at hlast
          exact (chain_dijoin_inr_closed hne hch).2 u
            (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast))
        obtain ⟨σW, PW, hsafeW, heW⟩ := pullback_safe_partition Sum.inl_injective
          (DW := paleyQR11) (fun _ _ ↦ Iff.rfl) htrapL σ P S hsafe he₀
        exact Set.notMem_empty _ (paleyQR11_no_certified_partition σW PW _ hsafeW ▸ heW)
      · exact False.elim he₀.1.1
    · obtain ⟨z, hz⟩ :=
        (chain_dijoin_inr_closed hpath₀.ne_nil hch₀).1 v₀ hhead₀_eq (.inl us) hs_mem
      exact nomatch hz
  have hRR15 : IsReducedRR1To5 T S 23 :=
    ⟨⟨by omega, htri_all, hno_many, Set.toFinite _, by rw [hS_ncard]; omega⟩, hsafe_red⟩
  have hZ_eq : Z = Set.range Sum.inr := by
    ext (u | y)
    · simp [Z, S]
    · simp only [Z, mem_eqvCls_iff, S, Set.mem_range, reduceCtorEq, exists_false, not_false_eq_true,
        true_and, exists_apply_eq_apply, iff_true]
      ext (s | s) <;> simp [T]
  have hZ_ncard : Z.ncard = 145 := by
    rw [hZ_eq, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_univ, Nat.card_fin]
  have hrem_emp : remVertices S Z = ∅ := by ext (u | y) <;> simp [mem_remVertices_iff, S, hZ_eq]
  have hmany : IsReducedManyTypes T S 23 := by
    rw [isReducedManyTypes_def, not_lt]
    have hsub : nonTrivialEqvClasses T S ⊆ {S} := by
      rintro X ⟨_, u, huS, rfl⟩
      have huZ : u ∈ Z := by
        by_contra hnot
        exact Set.eq_empty_iff_forall_notMem.mp hrem_emp u (mem_remVertices_iff.mpr ⟨huS, hnot⟩)
      exact Set.mem_singleton_iff.mpr (mem_eqvCls_iff.mp huZ).2
    have hle := Set.ncard_le_ncard hsub; rw [Set.ncard_singleton] at hle; omega
  have hRLt_emp : catRLt T S Z 23 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by have h1 := h.1; rw [hrem_emp] at h1; exact h1
  have hRGt_emp : catRGt T S Z 23 = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ by have h1 := h.1; rw [hrem_emp] at h1; exact h1
  have hwrong : IsReducedWrongArcs T S Z 23 := by
    simp [isReducedWrongArcs_def, tildeRLt_def, tildeRGt_def, hRLt_emp, hRGt_emp]
  have hin_deg : ∀ y : Fin 145, inDegIn T Z (.inr y) = y.val := fun y ↦ by
    have hset : Z ∩ T.inNeighborSet (.inr y) = Sum.inr '' (Finset.Iio y : Set (Fin 145)) := by
      ext (u | x) <;> simp [hZ_eq, T, D₂]
    rw [inDegIn_def, hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      Fin.card_Iio]
  have hout_deg : ∀ y : Fin 145, outDegIn T Z (.inr y) = 144 - y.val := fun y ↦ by
    have hset : Z ∩ T.outNeighborSet (.inr y) = Sum.inr '' (Finset.Ioi y : Set (Fin 145)) := by
      ext (u | x) <;> simp [hZ_eq, T, D₂]
    rw [outDegIn_def, hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      Fin.card_Ioi]
  have hrel_emp : relevantVertices T S Z 23 = ∅ := by
    rw [relevantVertices_def, hRLt_emp, hRGt_emp]
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro b (((⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩) | ⟨hbC, a, haMin, hba⟩) | ⟨hbC, a, haPlus, hab⟩)
    · exact ha
    · exact ha
    · obtain ⟨yb, rfl⟩ : b ∈ Set.range Sum.inr := hZ_eq ▸ hbC.1
      obtain ⟨ya, rfl⟩ : a ∈ Set.range Sum.inr := hZ_eq ▸ haMin.1
      have h1 := hbC.2.1; have h2 := haMin.2
      rw [hin_deg yb] at h1; rw [hin_deg ya] at h2
      change yb < ya at hba; change yb.val < ya.val at hba; omega
    · obtain ⟨yb, rfl⟩ : b ∈ Set.range Sum.inr := hZ_eq ▸ hbC.1
      obtain ⟨ya, rfl⟩ : a ∈ Set.range Sum.inr := hZ_eq ▸ haPlus.1
      have h1 := hbC.2.2; have h2 := haPlus.2
      rw [hout_deg yb] at h1; rw [hout_deg ya] at h2
      change ya < yb at hab; change ya.val < yb.val at hab; omega
  have h0_min : (.inr 0 : ZMod 11 ⊕ Fin 145) ∈ tildeZMinus T Z 23 :=
    ⟨hZ_eq ▸ ⟨0, rfl⟩, by rw [hin_deg 0]; decide⟩
  have h24_irv : (.inr 24 : ZMod 11 ⊕ Fin 145) ∈ irrelevantVertices T S Z 23 :=
    ⟨⟨hZ_eq ▸ ⟨24, rfl⟩, by rw [hin_deg 24]; decide, by rw [hout_deg 24]; decide⟩,
      by simp [hrel_emp]⟩
  let B₀ : Finset (ZMod 11 × ZMod 11) :=
    (Finset.univ ×ˢ Finset.univ).filter fun e ↦ paleyQR11.Adj e.1 e.2 ∧ e.2.val < e.1.val
  have hB₀_card : #B₀ = 22 := by decide
  let Ffin : Finset ((ZMod 11 ⊕ Fin 145) × (ZMod 11 ⊕ Fin 145)) :=
    insert (.inr 0, .inr 24) (B₀.image (Prod.map Sum.inl Sum.inl))
  let F : Set ((ZMod 11 ⊕ Fin 145) × (ZMod 11 ⊕ Fin 145)) := (Ffin : Set _)
  have hnot_mem_img :
      ((.inr 0, .inr 24) : (ZMod 11 ⊕ Fin 145) × (ZMod 11 ⊕ Fin 145)) ∉
        B₀.image (Prod.map Sum.inl Sum.inl) := by simp
  have hF_card : F.ncard = 23 := by
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hnot_mem_img,
      Finset.card_image_of_injective _ (Sum.inl_injective.prodMap Sum.inl_injective), hB₀_card]
  have h0_24_adj : T.Adj (.inr 0) (.inr 24) := by change (0 : Fin 145) < 24; decide
  have hFsub : F ⊆ T.arcSet := by
    intro e he
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | himg
    · exact h0_24_adj
    · obtain ⟨⟨u, v⟩, huvB, rfl⟩ := Finset.mem_image.mp himg
      exact (Finset.mem_filter.mp huvB).2.1
  have hF_rev : IsSFeedbackArcSetRev T S F := by
    have hTF : (reverseArcs T F).IsTournament := isTournament_reverseArcs hT hFsub
    have hno_inr_inl : ∀ (z : Fin 145) (u : ZMod 11), ¬ (reverseArcs T F).Adj (.inr z) (.inl u) :=
      fun z u hadj ↦ ((reverseArcs_adj T F _ _).mp hadj).1.elim id fun hmem ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with h1 | himg
        · exact nomatch h1
        · obtain ⟨⟨_, _⟩, _, h2⟩ := Finset.mem_image.mp himg; exact nomatch h2
    have hinl_lt : ∀ u v : ZMod 11, (reverseArcs T F).Adj (.inl u) (.inl v) → u.val < v.val := by
      intro u v hadj
      obtain ⟨hor, hnotF⟩ := (reverseArcs_adj T F _ _).mp hadj
      rcases hor with huv | hvuF
      · by_contra hge
        have hlt : v.val < u.val := lt_of_le_of_ne (not_lt.mp hge)
          fun hval ↦ isTournament_paleyQR11.isLoopless u (ZMod.val_injective _ hval ▸ huv)
        exact hnotF (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨by simp, huv, hlt⟩, rfl⟩))
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hvuF) with h1 | himg
        · exact nomatch h1
        · obtain ⟨⟨x, y⟩, hxyB, heq⟩ := Finset.mem_image.mp himg
          have hx : x = v := Sum.inl_injective (Prod.mk.inj heq).1
          have hy : y = u := Sum.inl_injective (Prod.mk.inj heq).2
          exact hx ▸ hy ▸ (Finset.mem_filter.mp hxyB).2.2
    refine ⟨hFsub, (isSAcyclic_iff_not_exists_isSTriangle hTF).mpr ?_⟩
    rintro ⟨Δ, hΔ⟩
    obtain ⟨_, a, b, ⟨us, rfl⟩, _, _, _, hsa, hab, hbs⟩ := unpack_isSTriangle hΔ
    rcases b with ub | zb
    · rcases a with ua | za
      · have h1 := hinl_lt us ua hsa; have h2 := hinl_lt ua ub hab; have h3 := hinl_lt ub us hbs
        omega
      · exact hno_inr_inl za ub hab
    · exact hno_inr_inl zb us hbs
  have hyes : IsSubsetFASTRevYes T S 23 := ⟨F, Ffin.finite_toSet, by rw [hF_card]; omega, hF_rev⟩
  have hnot_sure : ¬ IsSureArc T S 23 (.inr 0, .inr 24) := fun hsure ↦
    hsure.2 F Ffin.finite_toSet (by rw [hF_card]; omega) hF_rev (Finset.mem_insert_self _ _)
  exact ⟨T, S, S, 23, .inr 0, .inr 24, by omega, hT, Set.Subset.rfl, ⟨.inl 0, 0, rfl⟩,
    hnot_acyc, hRR15, by rw [hS_ncard]; omega, hmany, hwrong, by rw [hZ_ncard]; omega,
    by change ((relevantVertices T S Z 23).ncard : ℤ) ≤ 2 * 23 + 2; simp [hrel_emp],
    hyes, ⟨h0_24_adj, .inl ⟨.inl (.inl h0_min), h24_irv⟩⟩, hnot_sure⟩

end ObsSureArcIrv

/-! ### 3. Reduction Rule 8 (`redrule:bigtype`) and Lemma 40 (`lem:ZZbound`) -/

section BigTypeRule
variable {V : Type*}

/-- Induced subgraphs inherit `$S$-acyclicity`. -/
theorem IsSAcyclic.induce {D : Digraph V} {S U : Set V} (h : IsSAcyclic D S) :
    IsSAcyclic (D.induce U) {u : U | (u : V) ∈ S} := by
  rintro ⟨C', ⟨hne, hnd, hch, hlast⟩, s', hs'S, hs'C⟩
  have hmap_ne : C'.map Subtype.val ≠ [] :=
    fun hm ↦ by cases C' with | nil => exact hne rfl | cons _ _ => cases hm
  have hmap_nd : (C'.map Subtype.val).Nodup := hnd.map Subtype.val_injective
  have hmap_ch : (C'.map Subtype.val).IsChain D.Adj :=
    List.isChain_map_of_isChain Subtype.val (fun _ _ hadj ↦ Digraph.induce_adj.mp hadj) hch
  have hmap_last : D.Adj ((C'.map Subtype.val).getLast hmap_ne)
      ((C'.map Subtype.val).head hmap_ne) := by
    rw [List.getLast_map, List.head_map]; exact Digraph.induce_adj.mp hlast
  exact h ⟨C'.map Subtype.val, ⟨hmap_ne, hmap_nd, hmap_ch, hmap_last⟩,
    s'.1, hs'S, List.mem_map_of_mem hs'C⟩

/-- Forward direction of vertex deletion (`main.tex:1391`): restricting a reversal `$S$-feedback
arc set` to any induced subgraph `D.induce U` yields a solution of at most the same size. -/
theorem isSubsetFASTRevYes_induce {D : Digraph V} {S : Set V} {k : ℤ} (U : Set V)
    (hyes : IsSubsetFASTRevYes D S k) :
    IsSubsetFASTRevYes (D.induce U) {u : U | (u : V) ∈ S} k := by
  obtain ⟨F, hFfin, hFk, hFsub, hFacyc⟩ := hyes
  let lift : U × U → V × V := Prod.map Subtype.val Subtype.val
  have hinj : Function.Injective lift := Subtype.val_injective.prodMap Subtype.val_injective
  let F' : Set (U × U) := lift ⁻¹' F
  have hF'fin : F'.Finite := hFfin.preimage hinj.injOn
  have hcard : F'.ncard ≤ F.ncard :=
    Set.ncard_le_ncard_of_injOn lift (fun _ h ↦ h) hinj.injOn hFfin
  have hF'sub : F' ⊆ (D.induce U).arcSet :=
    fun ⟨x, y⟩ hxy ↦ Digraph.induce_adj.mpr (hFsub hxy)
  have hrev_eq : reverseArcs (D.induce U) F' = (reverseArcs D F).induce U := by
    ext x y; simp [reverseArcs_adj, Digraph.induce_adj, F', lift]
  exact ⟨F', hF'fin, by omega, hF'sub, hrev_eq ▸ hFacyc.induce⟩

/-- **Inner Claim of Reduction Rule 8 (Claim 39)** (`\label{redrule:bigtype}`,
`main.tex:1423-1425`): if `v ∈ irrelevantVertices T S (eqvCls T S S₁) k` in a tournament `T` with
`0 ≤ k`, `6 * k + 7 ≤ ((eqvCls T S S₁).ncard : ℤ)`, and `IsTerminalConsistent T S S₁ k`, then for
every solution `F'` of `(T - v, S, k)` of size at most `k`, its lifted arc set `F` in `T` is a
reversal `$S$-feedback arc set` of `(T, S, k)`. -/
theorem isSFeedbackArcSetRev_lift_of_irrelevantVertex [Finite V] {T : Digraph V}
    (hT : T.IsTournament) {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S)
    (hcons : IsTerminalConsistent T S S₁ k)
    (hZ : 6 * k + 7 ≤ ((eqvCls T S S₁).ncard : ℤ))
    {v : V} (hv : v ∈ irrelevantVertices T S (eqvCls T S S₁) k)
    {F' : Set ({u : V // u ≠ v} × {u : V // u ≠ v})}
    (hF'k : (F'.ncard : ℤ) ≤ k)
    (hF' : IsSFeedbackArcSetRev (T.induce {u : V | u ≠ v})
      {u : {u : V // u ≠ v} | (u : V) ∈ S} F') :
    IsSFeedbackArcSetRev T S (Prod.map Subtype.val Subtype.val '' F') := by
  let U := {u : V | u ≠ v}
  let T' := T.induce U
  let S' : Set U := {u : U | (u : V) ∈ S}
  let lift : U × U → V × V := Prod.map Subtype.val Subtype.val
  have hinj : Function.Injective lift := Subtype.val_injective.prodMap Subtype.val_injective
  let F : Set (V × V) := lift '' F'
  have hF'fin : F'.Finite := Set.toFinite F'
  have hFfin : F.Finite := hF'fin.image lift
  have hFk : (F.ncard : ℤ) ≤ k := by rw [Set.ncard_image_of_injective F' hinj]; exact hF'k
  have hF_avoid_v : ∀ x y, (x, y) ∈ F → x ≠ v ∧ y ≠ v := by
    rintro x y ⟨⟨a, b⟩, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨a.2, b.2⟩
  have hFsub : F ⊆ T.arcSet := by
    rintro ⟨x, y⟩ ⟨⟨a, b⟩, hab, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact Digraph.induce_adj.mp (hF'.1 hab)
  have hT' : T'.IsTournament := hT.induce U
  let TF := reverseArcs T F
  have hTF : TF.IsTournament := isTournament_reverseArcs hT hFsub
  have hind_eq : TF.induce U = reverseArcs T' F' := by
    ext a b
    simp only [Digraph.induce_adj, TF, reverseArcs_adj, F, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hab | ⟨x, y, hxy, heq⟩, hnot⟩
      · exact ⟨.inl (Digraph.induce_adj.mpr hab), fun h ↦ hnot ⟨a, b, h, rfl⟩⟩
      · have hba : (b, a) = (x, y) := (hinj (show lift (x, y) = lift (b, a) from heq)).symm
        exact ⟨.inr (hba ▸ hxy), fun h ↦ hnot ⟨a, b, h, rfl⟩⟩
    · rintro ⟨hab | hba, hnot⟩
      · exact ⟨.inl (Digraph.induce_adj.mp hab),
          fun ⟨x, y, hxy, heq⟩ ↦ hnot (hinj (show lift (x, y) = lift (a, b) from heq) ▸ hxy)⟩
      · exact ⟨.inr ⟨b, a, hba, rfl⟩,
          fun ⟨x, y, hxy, heq⟩ ↦ hnot (hinj (show lift (x, y) = lift (a, b) from heq) ▸ hxy)⟩
  have hno_tri_U : ∀ {s a b : V} (hsv : s ≠ v) (hav : a ≠ v) (hbv : b ≠ v),
      s ∈ S → s ≠ a → a ≠ b → s ≠ b → TF.Adj s a → TF.Adj a b → TF.Adj b s → False := by
    intro s a b hsv hav hbv hsS hsa_ne hab_ne hsb_ne hsa hab hbs
    let su : U := ⟨s, hsv⟩; let au : U := ⟨a, hav⟩; let bu : U := ⟨b, hbv⟩
    have hsa' : (reverseArcs T' F').Adj su au := hind_eq ▸ Digraph.induce_adj.mpr hsa
    have hab' : (reverseArcs T' F').Adj au bu := hind_eq ▸ Digraph.induce_adj.mpr hab
    have hbs' : (reverseArcs T' F').Adj bu su := hind_eq ▸ Digraph.induce_adj.mpr hbs
    have hT'F' : (reverseArcs T' F').IsTournament := isTournament_reverseArcs hT' hF'.1
    exact (isSAcyclic_iff_not_exists_isSTriangle hT'F').mp hF'.2
      ⟨{su, au, bu}, ⟨su, au, bu, fun h ↦ hsa_ne (congrArg Subtype.val h),
        fun h ↦ hab_ne (congrArg Subtype.val h), fun h ↦ hsb_ne (congrArg Subtype.val h), rfl,
        hsa', hab', hbs'⟩, su, by simp, hsS⟩
  set Z := eqvCls T S S₁ with hZ_def
  set Z' := coreZ T Z k with hZ'_def
  set Zv := Z \ {v} with hZv_def
  set Z'v := Z' \ {v} with hZ'v_def
  have hvZ : v ∈ Z := hv.1.1
  have hvZ' : v ∈ Z' := hv.1
  have hZv_card : 6 * k + 6 ≤ (Zv.ncard : ℤ) := by
    have h1 := Set.ncard_sdiff_singleton_add_one hvZ; rw [← hZv_def] at h1; omega
  have hZ'_card : 2 * k + 5 ≤ (Z'.ncard : ℤ) := by
    have h1 := ncard_coreZ_ge_of_ncard_ge hT Z hk; rw [← hZ'_def] at h1; omega
  have hZ'v_card : 2 * k + 4 ≤ (Z'v.ncard : ℤ) := by
    have h1 := Set.ncard_sdiff_singleton_add_one hvZ'; rw [← hZ'v_def] at h1; omega
  -- Sure arcs in `(T - v, S, k)` (`main.tex:1395-1397`):
  have hsure_S₁_Z'v : ∀ {s₁ x : V}, s₁ ∈ S₁ → x ∈ Z'v → TF.Adj s₁ x := by
    intro s₁ x hs₁ ⟨hxZ', hxv⟩
    have hs₁v : s₁ ≠ v := fun h ↦ hvZ.1 (h ▸ hS₁ hs₁)
    let su : U := ⟨s₁, hs₁v⟩; let xu : U := ⟨x, hxv⟩
    let W : Set U := {w : U | w.1 ∈ Zv ∩ T.inNeighborSet x}
    have hWimg : Subtype.val '' W = Zv ∩ T.inNeighborSet x := by
      ext w; simp only [W, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨u, _, hm, huw⟩ ↦ huw ▸ hm, fun hm ↦ ⟨w, hm.1.2, hm, rfl⟩⟩
    have hWcard : k ≤ (W.ncard : ℤ) := by
      rw [← Set.ncard_image_of_injective W Subtype.val_injective, hWimg]
      have hsub : (Z ∩ T.inNeighborSet x) \ {v} ⊆ Zv ∩ T.inNeighborSet x :=
        fun w ⟨⟨hwZ, hwx⟩, hwv⟩ ↦ ⟨⟨hwZ, hwv⟩, hwx⟩
      have hle := Set.ncard_le_ncard hsub
      have h1 : (Z ∩ T.inNeighborSet x).ncard - 1 ≤ ((Z ∩ T.inNeighborSet x) \ {v}).ncard := by
        by_cases hvm : v ∈ Z ∩ T.inNeighborSet x
        · have := Set.ncard_sdiff_singleton_add_one hvm; omega
        · rw [Set.sdiff_singleton_eq_self hvm]; omega
      have h2 := hxZ'.2.1; rw [inDegIn_def] at h2; omega
    have hsure : IsSureArc T' S' k (su, xu) :=
      isSureArc_of_two_step_witnesses hT'.isOriented
        (Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem hxZ'.1 hs₁))
        (Set.toFinite W) hWcard fun w hw ↦
          ⟨Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem hw.1.1 hs₁),
            Digraph.induce_adj.mpr hw.2, .inl (hS₁ hs₁)⟩
    have hnotF' : (su, xu) ∉ F' := hsure.2 F' hF'fin hF'k hF'
    have hadj' : (reverseArcs T' F').Adj su xu :=
      ⟨.inl (Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem hxZ'.1 hs₁)), hnotF'⟩
    exact Digraph.induce_adj.mp (hind_eq.symm ▸ hadj')
  have hsure_Z'v_S₂ : ∀ {x s₂ : V}, x ∈ Z'v → s₂ ∈ S \ S₁ → TF.Adj x s₂ := by
    intro x s₂ ⟨hxZ', hxv⟩ hs₂
    have hs₂v : s₂ ≠ v := fun h ↦ hvZ.1 (h ▸ hs₂.1)
    let xu : U := ⟨x, hxv⟩; let su : U := ⟨s₂, hs₂v⟩
    let W : Set U := {w : U | w.1 ∈ Zv ∩ T.outNeighborSet x}
    have hWimg : Subtype.val '' W = Zv ∩ T.outNeighborSet x := by
      ext w; simp only [W, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨u, _, hm, huw⟩ ↦ huw ▸ hm, fun hm ↦ ⟨w, hm.1.2, hm, rfl⟩⟩
    have hWcard : k ≤ (W.ncard : ℤ) := by
      rw [← Set.ncard_image_of_injective W Subtype.val_injective, hWimg]
      have hsub : (Z ∩ T.outNeighborSet x) \ {v} ⊆ Zv ∩ T.outNeighborSet x :=
        fun w ⟨⟨hwZ, hxw⟩, hwv⟩ ↦ ⟨⟨hwZ, hwv⟩, hxw⟩
      have hle := Set.ncard_le_ncard hsub
      have h1 : (Z ∩ T.outNeighborSet x).ncard - 1 ≤ ((Z ∩ T.outNeighborSet x) \ {v}).ncard := by
        by_cases hvm : v ∈ Z ∩ T.outNeighborSet x
        · have := Set.ncard_sdiff_singleton_add_one hvm; omega
        · rw [Set.sdiff_singleton_eq_self hvm]; omega
      have h2 := hxZ'.2.2; rw [outDegIn_def] at h2; omega
    have hsure : IsSureArc T' S' k (xu, su) :=
      isSureArc_of_two_step_witnesses hT'.isOriented
        (Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hs₂))
        (Set.toFinite W) hWcard fun w hw ↦
          ⟨Digraph.induce_adj.mpr hw.2,
            Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem_sdiff hT hw.1.1 hs₂),
            .inr (.inl hs₂.1)⟩
    have hnotF' : (xu, su) ∉ F' := hsure.2 F' hF'fin hF'k hF'
    have hadj' : (reverseArcs T' F').Adj xu su :=
      ⟨.inl (Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem_sdiff hT hxZ'.1 hs₂)), hnotF'⟩
    exact Digraph.induce_adj.mp (hind_eq.symm ▸ hadj')
  have hsure_S₁_S₂ : ∀ {s₁ s₂ : V}, s₁ ∈ S₁ → s₂ ∈ S \ S₁ → TF.Adj s₁ s₂ := by
    intro s₁ s₂ hs₁ hs₂
    have hs₁v : s₁ ≠ v := fun h ↦ hvZ.1 (h ▸ hS₁ hs₁)
    have hs₂v : s₂ ≠ v := fun h ↦ hvZ.1 (h ▸ hs₂.1)
    have hs₁₂_ne : s₁ ≠ s₂ := fun h ↦ hs₂.2 (h ▸ hs₁)
    have hs₁₂_adj : T.Adj s₁ s₂ := (hT.adj_or_adj hs₁₂_ne).resolve_right (hcons.1 s₁ hs₁ s₂ hs₂)
    let u₁ : U := ⟨s₁, hs₁v⟩; let u₂ : U := ⟨s₂, hs₂v⟩
    let W : Set U := {w : U | w.1 ∈ Zv}
    have hWimg : Subtype.val '' W = Zv := by
      ext w; simp only [W, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨u, _, hm, huw⟩ ↦ huw ▸ hm, fun hm ↦ ⟨w, hm.2, hm, rfl⟩⟩
    have hWcard : k ≤ (W.ncard : ℤ) := by
      rw [← Set.ncard_image_of_injective W Subtype.val_injective, hWimg]; omega
    have hsure : IsSureArc T' S' k (u₁, u₂) :=
      isSureArc_of_two_step_witnesses hT'.isOriented (Digraph.induce_adj.mpr hs₁₂_adj)
        (Set.toFinite W) hWcard fun w hw ↦
          ⟨Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem hw.1 hs₁),
            Digraph.induce_adj.mpr (adj_of_mem_eqvCls_of_mem_sdiff hT hw.1 hs₂),
            .inl (hS₁ hs₁)⟩
    have hnotF' : (u₁, u₂) ∉ F' := hsure.2 F' hF'fin hF'k hF'
    have hadj' : (reverseArcs T' F').Adj u₁ u₂ :=
      ⟨.inl (Digraph.induce_adj.mpr hs₁₂_adj), hnotF'⟩
    exact Digraph.induce_adj.mp (hind_eq.symm ▸ hadj')
  have hrem_part : remVertices S Z = catRLt T S Z k ∪ catRGt T S Z k :=
    (catRPlus_eq_empty_of_inOut_Z_bound hT
      (fun _ hr ↦ hcons.inDegIn_le_or_outDegIn_le hT hS₁ hr)
      (by rw [← hZ'_def]; omega)).2.2
  have hv_adj_iff : ∀ x, (TF.Adj v x ↔ T.Adj v x) ∧ (TF.Adj x v ↔ T.Adj x v) := fun x ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [TF, reverseArcs_adj]
    · exact ⟨fun ⟨hor, _⟩ ↦ hor.elim id fun h' ↦ ((hF_avoid_v x v h').2 rfl).elim,
        fun h ↦ ⟨.inl h, fun h' ↦ (hF_avoid_v v x h').1 rfl⟩⟩
    · exact ⟨fun ⟨hor, _⟩ ↦ hor.elim id fun h' ↦ ((hF_avoid_v v x h').1 rfl).elim,
        fun h ↦ ⟨.inl h, fun h' ↦ (hF_avoid_v x v h').2 rfl⟩⟩
  refine ⟨hFsub, (isSAcyclic_iff_not_exists_isSTriangle hTF).mpr ?_⟩
  rintro ⟨Δ, hΔ⟩
  obtain ⟨s, a, b, hsS, hsa_ne, hab_ne, hsb_ne, hsa, hab, hbs⟩ := unpack_isSTriangle hΔ
  have hsv : s ≠ v := fun h ↦ hvZ.1 (h ▸ hsS)
  by_cases hav : a = v
  · subst a
    have hbv : b ≠ v := hab_ne.symm
    have hsvT : T.Adj s v := (hv_adj_iff s).2.mp hsa
    have hvbT : T.Adj v b := (hv_adj_iff b).1.mp hab
    by_cases hs₁ : s ∈ S₁
    · -- Case A (`main.tex:1430-1431`): `(s, v) ∈ Δ` and `s ∈ S₁`.
      by_cases hbS : b ∈ S
      · by_cases hb₁ : b ∈ S₁
        · exact hT.isOriented.not_adj_symm hvbT (adj_of_mem_eqvCls_of_mem hvZ hb₁)
        · exact hTF.isOriented.not_adj_symm hbs (hsure_S₁_S₂ hs₁ ⟨hbS, hb₁⟩)
      · by_cases hbZ : b ∈ Z
        · by_cases hbZ' : b ∈ Z'
          · exact hTF.isOriented.not_adj_symm hbs (hsure_S₁_Z'v hs₁ ⟨hbZ', hbv⟩)
          · have hb_tilde : b ∈ tildeZ T Z k := ⟨hbZ, hbZ'⟩
            rw [tildeZ_eq_union] at hb_tilde
            rcases hb_tilde with hbMin | hbPlus
            · exact hT.isOriented.not_adj_symm hvbT
                (adj_irrelevantVertices_of_mem_left hT (.inl (.inl hbMin)) hv)
            · have hb_notZ'v : b ∉ Z'v := fun h ↦ hbZ' h.1
              have hsum := inDegIn_add_outDegIn_of_notMem hT hb_notZ'v
              have hout_le : outDegIn T Z'v b ≤ outDegIn T Z b :=
                outDegIn_mono (Set.sdiff_subset.trans (coreZ_subset T Z k)) b
              have hin_ge : k + 4 ≤ ((Z'v ∩ T.inNeighborSet b).ncard : ℤ) := by
                rw [← inDegIn_def]; have := hbPlus.2; omega
              have hex_x : ∃ x ∈ Z'v ∩ T.inNeighborSet b, (x, b) ∉ F := by
                by_contra hall; push Not at hall
                have hle := Set.ncard_le_ncard_of_injOn (fun x ↦ (x, b)) hall
                  (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) hFfin
                omega
              obtain ⟨x, ⟨hxZ'v, hxb⟩, hxbF⟩ := hex_x
              have hTF_sx : TF.Adj s x := hsure_S₁_Z'v hs₁ hxZ'v
              have hTF_xb : TF.Adj x b := ⟨.inl hxb, hxbF⟩
              exact hno_tri_U hsv hxZ'v.2 hbv hsS (hTF.isLoopless.ne_of_adj hTF_sx)
                (hTF.isLoopless.ne_of_adj hTF_xb) hsb_ne hTF_sx hTF_xb hbs
        · have hb_rem : b ∈ remVertices S Z := mem_remVertices_iff.mpr ⟨hbS, hbZ⟩
          rcases (hrem_part ▸ hb_rem) with hbRLt | hbRGt
          · exact hT.isOriented.not_adj_symm hvbT
              (adj_irrelevantVertices_of_mem_left hT (.inr hbRLt) hv)
          · have hb_notZ'v : b ∉ Z'v := fun h ↦ hbZ h.1.1
            have hsum := inDegIn_add_outDegIn_of_notMem hT hb_notZ'v
            have hout_le : outDegIn T Z'v b ≤ outDegIn T Z' b :=
              outDegIn_mono Set.sdiff_subset b
            have hin_ge : k + 4 ≤ ((Z'v ∩ T.inNeighborSet b).ncard : ℤ) := by
              rw [← inDegIn_def]; have h2 := hbRGt.2.2; rw [← hZ'_def] at h2; omega
            have hex_x : ∃ x ∈ Z'v ∩ T.inNeighborSet b, (x, b) ∉ F := by
              by_contra hall; push Not at hall
              have hle := Set.ncard_le_ncard_of_injOn (fun x ↦ (x, b)) hall
                (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) hFfin
              omega
            obtain ⟨x, ⟨hxZ'v, hxb⟩, hxbF⟩ := hex_x
            have hTF_sx : TF.Adj s x := hsure_S₁_Z'v hs₁ hxZ'v
            have hTF_xb : TF.Adj x b := ⟨.inl hxb, hxbF⟩
            exact hno_tri_U hsv hxZ'v.2 hbv hsS (hTF.isLoopless.ne_of_adj hTF_sx)
              (hTF.isLoopless.ne_of_adj hTF_xb) hsb_ne hTF_sx hTF_xb hbs
    · -- Case C (`main.tex:1453`): `(s, v) ∈ Δ` and `s ∈ S \ S₁`.
      exact hT.isOriented.not_adj_symm hsvT (adj_of_mem_eqvCls_of_mem_sdiff hT hvZ ⟨hsS, hs₁⟩)
  · by_cases hbv : b = v
    · subst b
      have havT : T.Adj a v := (hv_adj_iff a).2.mp hab
      have hvsT : T.Adj v s := (hv_adj_iff s).1.mp hbs
      by_cases hs₁ : s ∈ S₁
      · -- Case D (`main.tex:1454`): `(v, s) ∈ Δ` and `s ∈ S₁`.
        exact hT.isOriented.not_adj_symm hvsT (adj_of_mem_eqvCls_of_mem hvZ hs₁)
      · -- Case B (`main.tex:1451`): `(v, s) ∈ Δ` and `s ∈ S \ S₁`.
        have hs₂ : s ∈ S \ S₁ := ⟨hsS, hs₁⟩
        by_cases haS : a ∈ S
        · by_cases ha₁ : a ∈ S₁
          · exact hTF.isOriented.not_adj_symm hsa (hsure_S₁_S₂ ha₁ hs₂)
          · exact hT.isOriented.not_adj_symm havT
              (adj_of_mem_eqvCls_of_mem_sdiff hT hvZ ⟨haS, ha₁⟩)
        · by_cases haZ : a ∈ Z
          · by_cases haZ' : a ∈ Z'
            · exact hTF.isOriented.not_adj_symm hsa (hsure_Z'v_S₂ ⟨haZ', hav⟩ hs₂)
            · have ha_tilde : a ∈ tildeZ T Z k := ⟨haZ, haZ'⟩
              rw [tildeZ_eq_union] at ha_tilde
              rcases ha_tilde with haMin | haPlus
              · have ha_notZ'v : a ∉ Z'v := fun h ↦ haZ' h.1
                have hsum := inDegIn_add_outDegIn_of_notMem hT ha_notZ'v
                have hin_le : inDegIn T Z'v a ≤ inDegIn T Z a :=
                  inDegIn_mono (Set.sdiff_subset.trans (coreZ_subset T Z k)) a
                have hout_ge : k + 4 ≤ ((Z'v ∩ T.outNeighborSet a).ncard : ℤ) := by
                  rw [← outDegIn_def]; have := haMin.2; omega
                have hex_x : ∃ x ∈ Z'v ∩ T.outNeighborSet a, (a, x) ∉ F := by
                  by_contra hall; push Not at hall
                  have hle := Set.ncard_le_ncard_of_injOn (Prod.mk a) hall
                    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) hFfin
                  omega
                obtain ⟨x, ⟨hxZ'v, hax⟩, haxF⟩ := hex_x
                have hTF_ax : TF.Adj a x := ⟨.inl hax, haxF⟩
                have hTF_xs : TF.Adj x s := hsure_Z'v_S₂ hxZ'v hs₂
                exact hno_tri_U hsv hav hxZ'v.2 hsS hsa_ne (hTF.isLoopless.ne_of_adj hTF_ax)
                  (hTF.isLoopless.ne_of_adj hTF_xs).symm hsa hTF_ax hTF_xs
              · exact hT.isOriented.not_adj_symm havT
                  (adj_irrelevantVertices_of_mem_right hT hv (.inl (.inl haPlus)))
          · have ha_rem : a ∈ remVertices S Z := mem_remVertices_iff.mpr ⟨haS, haZ⟩
            rcases (hrem_part ▸ ha_rem) with haRLt | haRGt
            · have ha_notZ'v : a ∉ Z'v := fun h ↦ haZ h.1.1
              have hsum := inDegIn_add_outDegIn_of_notMem hT ha_notZ'v
              have hin_le : inDegIn T Z'v a ≤ inDegIn T Z' a :=
                inDegIn_mono Set.sdiff_subset a
              have hout_ge : k + 4 ≤ ((Z'v ∩ T.outNeighborSet a).ncard : ℤ) := by
                rw [← outDegIn_def]; have h1 := haRLt.2.1; rw [← hZ'_def] at h1; omega
              have hex_x : ∃ x ∈ Z'v ∩ T.outNeighborSet a, (a, x) ∉ F := by
                by_contra hall; push Not at hall
                have hle := Set.ncard_le_ncard_of_injOn (Prod.mk a) hall
                  (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) hFfin
                omega
              obtain ⟨x, ⟨hxZ'v, hax⟩, haxF⟩ := hex_x
              have hTF_ax : TF.Adj a x := ⟨.inl hax, haxF⟩
              have hTF_xs : TF.Adj x s := hsure_Z'v_S₂ hxZ'v hs₂
              exact hno_tri_U hsv hav hxZ'v.2 hsS hsa_ne (hTF.isLoopless.ne_of_adj hTF_ax)
                (hTF.isLoopless.ne_of_adj hTF_xs).symm hsa hTF_ax hTF_xs
            · exact hT.isOriented.not_adj_symm havT
                (adj_irrelevantVertices_of_mem_right hT hv (.inr haRGt))
    · exact hno_tri_U hsv hav hbv hsS hsa_ne hab_ne hsb_ne hsa hab hbs

/-- **Soundness of Reduction Rule 8 (Lemma 38)** (`\label{redrule:bigtype}`, `main.tex:1378-1458`):
deleting any irrelevant vertex `v ∈ irrelevantVertices T S (eqvCls T S S₁) k` from an equivalence
class of size at least `6 * k + 7` under `IsTerminalConsistent T S S₁ k` preserves
`IsSubsetFASTRevYes`. -/
theorem bigtype_sound [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hS₁ : S₁ ⊆ S)
    (hcons : IsTerminalConsistent T S S₁ k)
    (hZ : 6 * k + 7 ≤ ((eqvCls T S S₁).ncard : ℤ))
    {v : V} (hv : v ∈ irrelevantVertices T S (eqvCls T S S₁) k) :
    IsSubsetFASTRevYes T S k ↔
      IsSubsetFASTRevYes (T.induce {u : V | u ≠ v})
        {u : {u : V // u ≠ v} | (u : V) ∈ S} k := by
  refine ⟨isSubsetFASTRevYes_induce {u : V | u ≠ v}, fun ⟨F', hF'fin, hF'k, hF'⟩ ↦ ?_⟩
  let lift : {u : V // u ≠ v} × {u : V // u ≠ v} → V × V := Prod.map Subtype.val Subtype.val
  have hinj : Function.Injective lift := Subtype.val_injective.prodMap Subtype.val_injective
  refine ⟨lift '' F', hF'fin.image lift, ?_,
    isSFeedbackArcSetRev_lift_of_irrelevantVertex hT hk hS₁ hcons hZ hv hF'k hF'⟩
  rw [Set.ncard_image_of_injective F' hinj]; exact hF'k

/-- Direct specialization of `bigtype_sound` assuming `NoManySTrianglesOnArcs T S k`. -/
theorem bigtype_sound_of_noManySTrianglesOnArcs [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S S₁ : Set V} {k : ℤ} (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k) (hS₁ : S₁ ⊆ S)
    (hZ : 6 * k + 7 ≤ ((eqvCls T S S₁).ncard : ℤ))
    {v : V} (hv : v ∈ irrelevantVertices T S (eqvCls T S S₁) k) :
    IsSubsetFASTRevYes T S k ↔
      IsSubsetFASTRevYes (T.induce {u : V | u ≠ v})
        {u : {u : V // u ≠ v} | (u : V) ∈ S} k :=
  bigtype_sound hT hk hS₁ (isTerminalConsistent_of_noManySTrianglesOnArcs hT hno hS₁ (by omega))
    hZ hv

/-- Inapplicability predicate for Reduction Rule 8: no equivalence
class of size at least `6 * k + 7` has an irrelevant vertex. -/
def IsReducedBigType (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  ∀ X ⊆ S, 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) →
    irrelevantVertices T S (eqvCls T S X) k = ∅

lemma isReducedBigType_def (T : Digraph V) (S : Set V) (k : ℤ) :
    IsReducedBigType T S k =
      (∀ X ⊆ S, 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) →
        irrelevantVertices T S (eqvCls T S X) k = ∅) := rfl

theorem eqvCls_eq_empty_of_not_subset {T : Digraph V} {S X : Set V} (hnot : ¬ (X ⊆ S)) :
    eqvCls T S X = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun v ⟨_, htype⟩ ↦
    hnot (htype ▸ typeTS_subset T S v)

/-- **Lemma 40** (`\label{lem:ZZbound}`, `main.tex:1462-1464`): when every large equivalence class
has `|relevantVertices| ≤ 2 * k + 2` (via Lemma 36) and Reduction Rule 8 (`redrule:bigtype`) is
inapplicable, every equivalence class `eqvCls T S X` has size at most `6 * k + 6`. -/
theorem ncard_eqvCls_le_of_isReducedBigType [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hk : 0 ≤ k)
    (hrel : ∀ X ⊆ S, 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) →
      ((relevantVertices T S (eqvCls T S X) k).ncard : ℤ) ≤ 2 * k + 2)
    (hred : IsReducedBigType T S k) (X : Set V) :
    ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6 := by
  by_cases hXS : X ⊆ S
  · by_contra hgt
    have hge : 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) := by omega
    obtain ⟨v, hv⟩ := nonempty_irrelevantVertices hT hk hge (hrel X hXS hge)
    exact Set.eq_empty_iff_forall_notMem.mp (hred X hXS hge) v hv
  · rw [eqvCls_eq_empty_of_not_subset hXS, Set.ncard_empty]; omega

end BigTypeRule

/-! ### 4. RR9 Vertex-Bound Core (`redrule:vertex_bound`) and Constructive Section-5 Reducer -/

section VertexBoundAndReducer
variable {V : Type*}

/-- Unconditional vertex-count bound from `(S.ncard : ℤ) ≤ 4 * k`, `IsReducedManyTypes T S k`, and
`∀ X ⊆ S, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6` (`main.tex:1530-1537`). -/
theorem natCard_le_quadratic_of_isReduced [Finite V] {T : Digraph V} {S : Set V} {k : ℤ}
    (hk : 0 ≤ k) (hS : (S.ncard : ℤ) ≤ 4 * k) (hmany : IsReducedManyTypes T S k)
    (hcls : ∀ X ⊆ S, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6) :
    (Nat.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 6 := by
  let B := (6 * k + 6).toNat
  have hB : (B : ℤ) = 6 * k + 6 := Int.toNat_of_nonneg (by omega)
  have hB_bound : ∀ X ∈ nonTrivialEqvClasses T S, (eqvCls T S X).ncard ≤ B := fun X ⟨hXS, _⟩ ↦ by
    have := hcls X hXS; omega
  have hSc := (ncard_nonTrivialEqvClasses_le_of_isReducedManyTypes hmany).2 B hB_bound
  rw [hB] at hSc
  have huniv : S.ncard + Sᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ]
  have huniv_int : (Nat.card V : ℤ) = (S.ncard : ℤ) + (Sᶜ.ncard : ℤ) := by exact_mod_cast huniv.symm
  nlinarith

/-- **Soundness of Reduction Rule 9 (core bound)** (`\label{redrule:vertex_bound}`,
`main.tex:1517-1537`): if `(T, S, k)` is a Yes-instance of `Subset-FAST-Rev` on a finite tournament
with `0 ≤ k`, terminal bound `IsSubsetFASTRevYes T S k → (S.ncard : ℤ) ≤ 4 * k`, and class bound
`∀ X ⊆ S, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6`, then `(Nat.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 6`
(and in particular `≤ 30 * k ^ 2 + 40 * k + 7`). -/
theorem vertex_bound_sound_core [Finite V] {T : Digraph V} (hT : T.IsTournament) {S : Set V}
    {k : ℤ} (hk : 0 ≤ k) (hS : IsSubsetFASTRevYes T S k → (S.ncard : ℤ) ≤ 4 * k)
    (hcls : ∀ X ⊆ S, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6)
    (hyes : IsSubsetFASTRevYes T S k) :
    (Nat.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 6 := by
  have hS_le := hS hyes
  have hmany : IsReducedManyTypes T S k := not_lt.mpr (many_types_sound hT hS_le hyes)
  exact natCard_le_quadratic_of_isReduced hk hS_le hmany hcls

/-- Core contrapositive decision form of Reduction Rule 9 (`\label{redrule:vertex_bound}`,
`main.tex:1517-1525`): if `30 * k ^ 2 + 40 * k + 7 < (Nat.card V : ℤ)`, `(T, S, k)` is a
No-instance. -/
theorem not_isSubsetFASTRevYes_of_vertex_bound [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hk : 0 ≤ k) (hS : IsSubsetFASTRevYes T S k → (S.ncard : ℤ) ≤ 4 * k)
    (hcls : ∀ X ⊆ S, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6)
    (hbig : 30 * k ^ 2 + 40 * k + 7 < (Nat.card V : ℤ)) :
    ¬ IsSubsetFASTRevYes T S k :=
  fun hyes ↦ by have := vertex_bound_sound_core hT hk hS hcls hyes; omega

/-- **Standalone Soundness of Reduction Rule 9 (Lemma 41)** (`\label{redrule:vertex_bound}`,
`main.tex:1517-1537`): on a finite tournament where Reduction Rules 1–5 (`IsReducedRR1To5`),
Lemma 36's relevant-vertex bound on large classes, and Reduction Rule 8 (`IsReducedBigType`) hold,
every Yes-instance satisfies `(Nat.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 6`. -/
theorem vertex_bound_sound [Finite V] {T : Digraph V} (hT : T.IsTournament) {S : Set V} {k : ℤ}
    (hred15 : IsReducedRR1To5 T S k)
    (hrel : ∀ X ⊆ S, 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) →
      ((relevantVertices T S (eqvCls T S X) k).ncard : ℤ) ≤ 2 * k + 2)
    (hred8 : IsReducedBigType T S k) (hyes : IsSubsetFASTRevYes T S k) :
    (Nat.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 6 :=
  have hk : 0 ≤ k := by linarith [hred15.1.1]
  vertex_bound_sound_core hT hk (lem_ter2_of_yes hT hred15)
    (fun X _ ↦ ncard_eqvCls_le_of_isReducedBigType hT hk hrel hred8 X) hyes

/-- Standalone contrapositive decision form of Reduction Rule 9 (`\label{redrule:vertex_bound}`,
`main.tex:1517-1525`): under `IsReducedRR1To5`, Lemma 36's relevant-vertex bound, and
`IsReducedBigType`, if `30 * k ^ 2 + 40 * k + 7 < (Nat.card V : ℤ)`, `(T, S, k)` is a
No-instance. -/
theorem not_isSubsetFASTRevYes_of_isReducedRR1To8 [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {S : Set V} {k : ℤ} (hred15 : IsReducedRR1To5 T S k)
    (hrel : ∀ X ⊆ S, 6 * k + 7 ≤ ((eqvCls T S X).ncard : ℤ) →
      ((relevantVertices T S (eqvCls T S X) k).ncard : ℤ) ≤ 2 * k + 2)
    (hred8 : IsReducedBigType T S k) (hbig : 30 * k ^ 2 + 40 * k + 7 < (Nat.card V : ℤ)) :
    ¬ IsSubsetFASTRevYes T S k :=
  fun hyes ↦ by have := vertex_bound_sound hT hred15 hrel hred8 hyes; omega

/-- Outcome of one polynomial-time Section-5–6 kernelization step on `(T, S, k)`. -/
inductive Section5StepResult (V : Type*) where
  /-- One of RR6 (`many_types`), RR7 (`wrong_arcs`), or RR9 (`vertex_bound`) fired: `(T, S, k)` is a
  certified no-instance. -/
  | decideNo : Section5StepResult V
  /-- Lemma 36 + RR8 (`bigtype`) produced an arc-swapped tournament `applyArcSwaps T swaps` and
  an irrelevant vertex `v` whose deletion `induce {u | u ≠ v}` strictly shrinks `|V|` while
  preserving `IsSubsetFASTRevYes`. -/
  | deleteVertex (swaps : List (V × V × V)) (v : V) : Section5StepResult V
  /-- None of RR6–RR9 applies: `(T, S, k)` already satisfies all equivalence-class bounds and the
  final quadratic vertex bound `30 * k ^ 2 + 40 * k + 7`. -/
  | kernelized : Section5StepResult V

end VertexBoundAndReducer

end

public section

section ComputableSection5Reducer
variable {V : Type*}

private lemma isReducedWrongArcs_of_eqvCls_empty {T : Digraph V} {S X : Set V}
    {k : ℤ} (hk : 0 ≤ k) (hemp : eqvCls T S X = ∅) :
    IsReducedWrongArcs T S (eqvCls T S X) k := by
  have hcore : coreZ T (eqvCls T S X) k = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by rw [hemp] at hv; exact hv.1
  have hRLt : catRLt T S (eqvCls T S X) k = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    have h2 := hv.2.2; rw [hcore, outDegIn_def, Set.empty_inter, Set.ncard_empty] at h2; omega
  have hRGt : catRGt T S (eqvCls T S X) k = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    have h1 := hv.2.1; rw [hcore, inDegIn_def, Set.empty_inter, Set.ncard_empty] at h1; omega
  simp [isReducedWrongArcs_def, tildeRLt_def, tildeRGt_def, hRLt, hRGt, hk]

private lemma card_filter_adj_eq (D : Digraph V) [DecidableRel D.Adj]
    (BF : Finset V) (v : V) :
    (BF.filter fun b ↦ D.Adj b v).card = inDegIn D (BF : Set V) v ∧
      (BF.filter fun b ↦ D.Adj v b).card = outDegIn D (BF : Set V) v := by
  refine ⟨?_, ?_⟩
  · rw [← Set.ncard_coe_finset, inDegIn_def]; congr 1; ext b; simp
  · rw [← Set.ncard_coe_finset, outDegIn_def]; congr 1; ext b; simp

private def typeFinOf [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (S : Set V)
    [DecidablePred (· ∈ S)] (u : V) : Finset V :=
  Finset.univ.filter fun s ↦ s ∈ S ∧ D.Adj s u

private lemma coe_typeFinOf [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (S : Set V)
    [DecidablePred (· ∈ S)] (u : V) : (typeFinOf D S u : Set V) = typeTS D S u := by
  ext s; simp [typeFinOf]

private def eqvFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (S : Set V)
    [DecidablePred (· ∈ S)] (XF : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ S ∧ typeFinOf D S v = XF

private lemma coe_eqvFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (XF : Finset V) :
    (eqvFinOf D S XF : Set V) = eqvCls D S (XF : Set V) := by
  ext v; simp [eqvFinOf, mem_eqvCls_iff, ← coe_typeFinOf D S v]

private def coreFinOf (D : Digraph V) [DecidableRel D.Adj] (ZF : Finset V) (k : ℤ) : Finset V :=
  ZF.filter fun v ↦
    k + 1 ≤ ((ZF.filter fun b ↦ D.Adj b v).card : ℤ) ∧
    k + 1 ≤ ((ZF.filter fun b ↦ D.Adj v b).card : ℤ)

private lemma coe_coreFinOf (D : Digraph V) [DecidableRel D.Adj] (ZF : Finset V)
    (k : ℤ) : (coreFinOf D ZF k : Set V) = coreZ D (ZF : Set V) k := by
  ext v; obtain ⟨h1, h2⟩ := card_filter_adj_eq D ZF v; simp [coreFinOf, mem_coreZ_iff, h1, h2]

private def tildeRLtFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) : Finset V :=
  let Z'F := coreFinOf D ZF k
  Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ≤ k ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ) ∧
    1 ≤ (Z'F.filter fun b ↦ D.Adj b v).card

private lemma coe_tildeRLtFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) :
    (tildeRLtFinOf D S ZF k : Set V) = tildeRLt D S (ZF : Set V) k := by
  ext v; obtain ⟨h1, h2⟩ := card_filter_adj_eq D (coreFinOf D ZF k) v
  rw [coe_coreFinOf] at h1 h2; dsimp only [tildeRLtFinOf]
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2,
    mem_tildeRLt_iff, mem_catRLt_iff, mem_remVertices_iff, and_assoc]

private def tildeRGtFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) : Finset V :=
  let Z'F := coreFinOf D ZF k
  Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ∧
    ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ) ≤ k ∧
    1 ≤ (Z'F.filter fun b ↦ D.Adj v b).card

private lemma coe_tildeRGtFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (ZF : Finset V) (k : ℤ) :
    (tildeRGtFinOf D S ZF k : Set V) = tildeRGt D S (ZF : Set V) k := by
  ext v; obtain ⟨h1, h2⟩ := card_filter_adj_eq D (coreFinOf D ZF k) v
  rw [coe_coreFinOf] at h1 h2; dsimp only [tildeRGtFinOf]
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2,
    mem_tildeRGt_iff, mem_catRGt_iff, mem_remVertices_iff, and_assoc]

private def irvFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (S₁F : Finset V) (k : ℤ) : Finset V :=
  let ZF := eqvFinOf D S S₁F
  let Z'F := coreFinOf D ZF k
  let ZMinF := ZF.filter fun v ↦ ((ZF.filter fun b ↦ D.Adj b v).card : ℤ) ≤ k
  let ZPlusF := ZF.filter fun v ↦ ((ZF.filter fun b ↦ D.Adj v b).card : ℤ) ≤ k
  let RLtF := Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ≤ k ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ)
  let RGtF := Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ∧
    ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ) ≤ k
  let relF := (Z'F.filter fun b ↦ ∃ a ∈ RLtF, D.Adj b a) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ RGtF, D.Adj a b) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ ZMinF, D.Adj b a) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ ZPlusF, D.Adj a b)
  Z'F \ relF

private lemma coe_irvFinOf [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (S₁F : Finset V) (k : ℤ) :
    (irvFinOf D S S₁F k : Set V) = irrelevantVertices D S (eqvCls D S (S₁F : Set V)) k := by
  let ZF := eqvFinOf D S S₁F; let Z'F := coreFinOf D ZF k
  have hZF_coe : (ZF : Set V) = eqvCls D S (S₁F : Set V) := coe_eqvFinOf D S S₁F
  have hZ'F_coe : (Z'F : Set V) = coreZ D (eqvCls D S (S₁F : Set V)) k := by
    rw [← hZF_coe]; exact coe_coreFinOf D ZF k
  let ZMinF := ZF.filter fun v ↦ ((ZF.filter fun b ↦ D.Adj b v).card : ℤ) ≤ k
  let ZPlusF := ZF.filter fun v ↦ ((ZF.filter fun b ↦ D.Adj v b).card : ℤ) ≤ k
  let RLtF := Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ≤ k ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ)
  let RGtF := Finset.univ.filter fun v ↦ v ∉ S ∧ v ∉ ZF ∧
    k + 1 ≤ ((Z'F.filter fun b ↦ D.Adj b v).card : ℤ) ∧
    ((Z'F.filter fun b ↦ D.Adj v b).card : ℤ) ≤ k
  let relF := (Z'F.filter fun b ↦ ∃ a ∈ RLtF, D.Adj b a) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ RGtF, D.Adj a b) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ ZMinF, D.Adj b a) ∪
    (Z'F.filter fun b ↦ ∃ a ∈ ZPlusF, D.Adj a b)
  have hMin : (ZMinF : Set V) = tildeZMinus D (eqvCls D S (S₁F : Set V)) k := by
    ext v; obtain ⟨h1, _⟩ := card_filter_adj_eq D ZF v
    simp [ZMinF, mem_tildeZMinus_iff, ← hZF_coe, h1]
  have hPlus : (ZPlusF : Set V) = tildeZPlus D (eqvCls D S (S₁F : Set V)) k := by
    ext v; obtain ⟨_, h2⟩ := card_filter_adj_eq D ZF v
    simp [ZPlusF, mem_tildeZPlus_iff, ← hZF_coe, h2]
  have hRLt : (RLtF : Set V) = catRLt D S (eqvCls D S (S₁F : Set V)) k := by
    ext v; obtain ⟨h1, h2⟩ := card_filter_adj_eq D Z'F v; rw [hZ'F_coe] at h1 h2
    simp only [RLtF, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2,
      mem_catRLt_iff, mem_remVertices_iff, ← hZF_coe, and_assoc]
  have hRGt : (RGtF : Set V) = catRGt D S (eqvCls D S (S₁F : Set V)) k := by
    ext v; obtain ⟨h1, h2⟩ := card_filter_adj_eq D Z'F v; rw [hZ'F_coe] at h1 h2
    simp only [RGtF, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2,
      mem_catRGt_iff, mem_remVertices_iff, ← hZF_coe, and_assoc]
  have hrel : (relF : Set V) = relevantVertices D S (eqvCls D S (S₁F : Set V)) k := by
    ext b; simp only [relF, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
      relevantVertices_def, Set.mem_union, mem_inNeighborsIn_iff, mem_outNeighborsIn_iff,
      ← hZ'F_coe, ← hRLt, ← hRGt, ← hMin, ← hPlus]
  change ((Z'F \ relF : Finset V) : Set V) = _
  rw [irrelevantVertices_def, ← hZ'F_coe, ← hrel, Finset.coe_sdiff]

/-- Computable polynomial-time Section-5–6 reducer parameterized by an explicit vertex list
`verts : List V` under `[Fintype V] [DecidableEq V]`: inspects only the nonempty equivalence
classes `{typeTS T S u | u ∉ S}` to check RR6 (`many_types`), RR7 (`wrong_arcs`), Lemma 36 + RR8
(`swapReduceRelevantOnList` + `bigtype`), and RR9 (`vertex_bound`). -/
def reduceIrrelevantAndClassesOnList [Fintype V] [DecidableEq V] (verts : List V)
    (T : Digraph V) [DecidableRel T.Adj] (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) :
    Section5StepResult V :=
  let clsTypes : Finset (Finset V) := (Finset.univ.filter (· ∉ S)).image (typeFinOf T S)
  if 5 * k + 1 < (clsTypes.card : ℤ) then
    .decideNo
  else if ∃ XF ∈ clsTypes,
      k < ((tildeRLtFinOf T S (eqvFinOf T S XF) k).card : ℤ) ∨
      k < ((tildeRGtFinOf T S (eqvFinOf T S XF) k).card : ℤ) then
    .decideNo
  else
    match verts.find? fun u ↦
        decide (u ∉ S ∧ 6 * k + 7 ≤ ((eqvFinOf T S (typeFinOf T S u)).card : ℤ)) with
    | some u =>
      let S₁F := typeFinOf T S u
      let swaps := swapReduceRelevantSwapsOnList verts T S (S₁F : Set V) k
      let T' := applyArcSwaps T swaps
      match verts.find? (· ∈ irvFinOf T' S S₁F k) with
      | some v => .deleteVertex swaps v
      | none => .decideNo
    | none =>
      if 30 * k ^ 2 + 40 * k + 7 < (Fintype.card V : ℤ) then
        .decideNo
      else
        .kernelized

/-- Computable Section-5–6 reducer under `[LinearOrder V]`, using `Finset.univ.sort (· ≤ ·)`. -/
def reduceIrrelevantAndClasses [Fintype V] [LinearOrder V] (T : Digraph V) [DecidableRel T.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (k : ℤ) : Section5StepResult V :=
  reduceIrrelevantAndClassesOnList (Finset.univ.sort (· ≤ ·)) T S k

/-- **Correctness of `reduceIrrelevantAndClassesOnList`** across RR6–RR9 (`main.tex:950-1540`). -/
theorem reduceIrrelevantAndClassesOnList_spec [Fintype V] [DecidableEq V] {verts : List V}
    (hverts : ∀ v : V, v ∈ verts) {T : Digraph V} [DecidableRel T.Adj] (hT : T.IsTournament)
    {S : Set V} [DecidablePred (· ∈ S)] {k : ℤ} (hk : 0 ≤ k)
    (hno : NoManySTrianglesOnArcs T S k)
    (hS : IsSubsetFASTRevYes T S k → (S.ncard : ℤ) ≤ 4 * k) :
    match reduceIrrelevantAndClassesOnList verts T S k with
    | .decideNo => ¬ IsSubsetFASTRevYes T S k
    | .deleteVertex swaps v =>
        let T' := applyArcSwaps T swaps
        swaps.length ≤ Fintype.card V ^ 3 + 2 * (k.toNat + 1) * Fintype.card V ∧
        T'.IsTournament ∧
        v ∉ S ∧
        (IsSubsetFASTRevYes T S k ↔
          IsSubsetFASTRevYes (T'.induce {u : V | u ≠ v})
            {u : {u : V // u ≠ v} | (u : V) ∈ S} k)
    | .kernelized =>
        IsReducedManyTypes T S k ∧
        (∀ X ⊆ S, IsReducedWrongArcs T S (eqvCls T S X) k) ∧
        (∀ X : Set V, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6) ∧
        (Fintype.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 7 := by
  let clsTypes : Finset (Finset V) := (Finset.univ.filter (· ∉ S)).image (typeFinOf T S)
  have hcls_card : clsTypes.card = (nonTrivialEqvClasses T S).ncard := by
    have himg : ((↑) : Finset V → Set V) '' (clsTypes : Set (Finset V)) =
        nonTrivialEqvClasses T S := by
      rw [nonTrivialEqvClasses_eq_image]
      ext X
      simp only [clsTypes, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_compl_iff]
      exact ⟨fun ⟨_, ⟨u, hu, hut⟩, hX⟩ ↦ ⟨u, hu, (coe_typeFinOf T S u).symm.trans (hut ▸ hX)⟩,
        fun ⟨u, hu, hX⟩ ↦ ⟨typeFinOf T S u, ⟨u, hu, rfl⟩, (coe_typeFinOf T S u).trans hX⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  unfold reduceIrrelevantAndClassesOnList
  change match (
    if 5 * k + 1 < (clsTypes.card : ℤ) then Section5StepResult.decideNo
    else if ∃ XF ∈ clsTypes,
        k < ((tildeRLtFinOf T S (eqvFinOf T S XF) k).card : ℤ) ∨
        k < ((tildeRGtFinOf T S (eqvFinOf T S XF) k).card : ℤ) then
      .decideNo
    else
      match verts.find? fun u ↦
          decide (u ∉ S ∧ 6 * k + 7 ≤ ((eqvFinOf T S (typeFinOf T S u)).card : ℤ)) with
      | some u =>
        let S₁F := typeFinOf T S u
        let swaps := swapReduceRelevantSwapsOnList verts T S (S₁F : Set V) k
        let T' := applyArcSwaps T swaps
        match verts.find? (· ∈ irvFinOf T' S S₁F k) with
        | some v => .deleteVertex swaps v
        | none => .decideNo
      | none =>
        if 30 * k ^ 2 + 40 * k + 7 < (Fintype.card V : ℤ) then .decideNo else .kernelized) with
    | .decideNo => _ | .deleteVertex swaps v => _ | .kernelized => _
  by_cases hRR6 : 5 * k + 1 < (clsTypes.card : ℤ)
  · simp only [hRR6, ↓reduceIte]
    exact fun hyes ↦ not_isSubsetFASTRevYes_of_many_types hT (hS hyes) (hcls_card ▸ hRR6) hyes
  · simp only [hRR6, ↓reduceIte]
    by_cases hRR7 : ∃ XF ∈ clsTypes,
        k < ((tildeRLtFinOf T S (eqvFinOf T S XF) k).card : ℤ) ∨
        k < ((tildeRGtFinOf T S (eqvFinOf T S XF) k).card : ℤ)
    · simp only [hRR7, ↓reduceIte]
      obtain ⟨XF, hXF_mem, hbad⟩ := hRR7
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hXF_mem
      have hS₁ : (typeFinOf T S u : Set V) ⊆ S := by
        rw [coe_typeFinOf]; exact typeTS_subset T S u
      intro hyes
      obtain ⟨h1, h2⟩ := wrong_arcs_sound hT hno hS₁ hyes
      rw [← coe_eqvFinOf] at h1 h2
      rw [← coe_tildeRLtFinOf, Set.ncard_coe_finset] at h1
      rw [← coe_tildeRGtFinOf, Set.ncard_coe_finset] at h2
      rcases hbad with hb | hb <;> omega
    · simp only [hRR7, ↓reduceIte]
      cases hfu : verts.find? fun u ↦
          decide (u ∉ S ∧ 6 * k + 7 ≤ ((eqvFinOf T S (typeFinOf T S u)).card : ℤ)) with
      | some u =>
        dsimp only
        obtain ⟨huS, hu_big⟩ := of_decide_eq_true (by simpa using List.find?_some hfu)
        let S₁F := typeFinOf T S u
        have hS₁ : (S₁F : Set V) ⊆ S := by rw [coe_typeFinOf]; exact typeTS_subset T S u
        have hZ_card : 6 * k + 7 ≤ ((eqvCls T S (S₁F : Set V)).ncard : ℤ) := by
          rwa [← coe_eqvFinOf, Set.ncard_coe_finset]
        have hcons : IsTerminalConsistent T S (S₁F : Set V) k :=
          isTerminalConsistent_of_noManySTrianglesOnArcs hT hno hS₁ (by omega)
        let swaps := swapReduceRelevantSwapsOnList verts T S (S₁F : Set V) k
        let T' := applyArcSwaps T swaps
        have hspec := swapReduceRelevantOnList_spec hverts hT (S := S) (S₁ := (S₁F : Set V)) hk hS₁
        dsimp only at hspec; rw [swapReduceRelevantOnList_def] at hspec
        obtain ⟨hlen, hT', _, heqv', hcons', hyes_swap, hrel_le⟩ := hspec
        have hZ'_card : 6 * k + 7 ≤ ((eqvCls T' S (S₁F : Set V)).ncard : ℤ) := by
          rwa [heqv' (S₁F : Set V)]
        have hcons_T' : IsTerminalConsistent T' S (S₁F : Set V) k := hcons'.mpr hcons
        have hirv_coe := coe_irvFinOf T' S S₁F k
        obtain ⟨v₀, hv₀⟩ := nonempty_irrelevantVertices hT' hk hZ'_card hrel_le
        cases hfv : verts.find? (· ∈ irvFinOf T' S S₁F k) with
        | none =>
          dsimp only
          have hv₀_mem : v₀ ∈ irvFinOf T' S S₁F k := Finset.mem_coe.mp (hirv_coe.symm ▸ hv₀)
          exact absurd (decide_eq_true hv₀_mem) (List.find?_eq_none.mp hfv v₀ (hverts v₀))
        | some v =>
          dsimp only
          have hv_mem : v ∈ irrelevantVertices T' S (eqvCls T' S (S₁F : Set V)) k :=
            hirv_coe ▸ Finset.mem_coe.mpr (of_decide_eq_true (by simpa using List.find?_some hfv))
          have hlen_bound :
              swaps.length ≤ Fintype.card V ^ 3 + 2 * (k.toNat + 1) * Fintype.card V := by
            have hc : (eqvCls T S (S₁F : Set V)).ncard ≤ Fintype.card V := by
              rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (by simp)
            exact hlen.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hc 3) _)
          exact ⟨hlen_bound, hT', hv_mem.1.1.1,
            hyes_swap.trans (bigtype_sound hT' hk hS₁ hcons_T' hZ'_card hv_mem)⟩
      | none =>
        dsimp only
        have hcls_bound : ∀ X : Set V, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6 := fun X ↦ by
          by_cases hne : (eqvCls T S X).Nonempty
          · obtain ⟨u, huS, rfl⟩ := hne
            have hnot := List.find?_eq_none.mp hfu u (hverts u)
            simp only [decide_eq_true_eq, not_and, not_le] at hnot
            have hlt := hnot huS
            rw [← coe_typeFinOf T S u, ← coe_eqvFinOf, Set.ncard_coe_finset]
            omega
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
        by_cases hRR9 : 30 * k ^ 2 + 40 * k + 7 < (Fintype.card V : ℤ)
        · simp only [hRR9, ↓reduceIte]
          refine not_isSubsetFASTRevYes_of_vertex_bound hT hk hS (fun X _ ↦ hcls_bound X) ?_
          rwa [Nat.card_eq_fintype_card]
        · simp only [hRR9, ↓reduceIte]
          refine ⟨isReducedManyTypes_def T S k ▸ (hcls_card ▸ hRR6), fun X _ ↦ ?_,
            hcls_bound, not_lt.mp hRR9⟩
          by_cases hne : (eqvCls T S X).Nonempty
          · obtain ⟨u, huS, rfl⟩ := hne
            push Not at hRR7
            have hu_mem : typeFinOf T S u ∈ clsTypes :=
              Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩, rfl⟩
            obtain ⟨h1, h2⟩ := hRR7 (typeFinOf T S u) hu_mem
            rw [← coe_typeFinOf T S u, ← coe_eqvFinOf]
            rw [isReducedWrongArcs_def, ← coe_tildeRLtFinOf, ← coe_tildeRGtFinOf,
              Set.ncard_coe_finset, Set.ncard_coe_finset]
            exact ⟨Finset.finite_toSet _, Finset.finite_toSet _, by omega⟩
          · exact isReducedWrongArcs_of_eqvCls_empty hk (Set.not_nonempty_iff_eq_empty.mp hne)

/-- **Correctness of `reduceIrrelevantAndClasses`** under `[LinearOrder V]`. -/
theorem reduceIrrelevantAndClasses_spec [Fintype V] [LinearOrder V] {T : Digraph V}
    [DecidableRel T.Adj] (hT : T.IsTournament) {S : Set V} [DecidablePred (· ∈ S)] {k : ℤ}
    (hk : 0 ≤ k) (hno : NoManySTrianglesOnArcs T S k)
    (hS : IsSubsetFASTRevYes T S k → (S.ncard : ℤ) ≤ 4 * k) :
    match reduceIrrelevantAndClasses T S k with
    | .decideNo => ¬ IsSubsetFASTRevYes T S k
    | .deleteVertex swaps v =>
        let T' := applyArcSwaps T swaps
        swaps.length ≤ Fintype.card V ^ 3 + 2 * (k.toNat + 1) * Fintype.card V ∧
        T'.IsTournament ∧
        v ∉ S ∧
        (IsSubsetFASTRevYes T S k ↔
          IsSubsetFASTRevYes (T'.induce {u : V | u ≠ v})
            {u : {u : V // u ≠ v} | (u : V) ∈ S} k)
    | .kernelized =>
        IsReducedManyTypes T S k ∧
        (∀ X ⊆ S, IsReducedWrongArcs T S (eqvCls T S X) k) ∧
        (∀ X : Set V, ((eqvCls T S X).ncard : ℤ) ≤ 6 * k + 6) ∧
        (Fintype.card V : ℤ) ≤ 30 * k ^ 2 + 40 * k + 7 :=
  reduceIrrelevantAndClassesOnList_spec
    (fun v ↦ (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v)) hT hk hno hS

end ComputableSection5Reducer

end

end Papers.arxiv_2503_07208
