module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. Farrán, J. C. Rosales, R.
   Tapia-Ramos, A. Vigneron-Tenorio, "On some affine semigroups characterized by a finite-state
   automata", arXiv:2510.13612 (v1), https://arxiv.org/abs/2510.13612. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13612.AutomataCounterexamples
public import Papers.arxiv_2510_13612.MultiplicityFiniteness

import Mathlib.Tactic.FinCases

/-!
# Worked Examples 2, 6, and 18 (`P`-Semigroup, Automaton Table, and 1D Multiplicity)

This module formalizes Examples 2, 6, and 18 (`Csemig_and_automata_arXiv.tex`, lines 127–148,
230–372, and 668–686, including Figures 1, 2, and 5 and Table 1) of J. I. Farrán, J. C. Rosales,
R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state
automata* (`arXiv:2510.13612v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.ex2Cone`, `Papers.arxiv_2510_13612.ex2P`,
  `Papers.arxiv_2510_13612.ex2Semigroup`: the integer cone $\mathcal{C}$, $P = \{(1,2),(2,0)\}$,
  and minimal-generator submonoid $S = \langle \mathrm{msg}(S) \rangle$ of Example 2.
- `Papers.arxiv_2510_13612.ex2Semigroup_isCPSemigroup`,
  `Papers.arxiv_2510_13612.msg_ex2Semigroup`, `Papers.arxiv_2510_13612.gaps_ex2Semigroup`,
  `Papers.arxiv_2510_13612.genus_ex2Semigroup`,
  `Papers.arxiv_2510_13612.ex2PaperGapSet_not_submonoid`: exact verification of Example 2
  together with its source erratum witnessing that $(5, 4) = (1, 1) + (4, 3) \in S$.
- `Papers.arxiv_2510_13612.frobeniusElem_ex2Semigroup`,
  `Papers.arxiv_2510_13612.smallElements_ex2Semigroup`,
  `Papers.arxiv_2510_13612.smallMsg_ex2Semigroup`,
  `Papers.arxiv_2510_13612.qPSet_ex2Semigroup`,
  `Papers.arxiv_2510_13612.automatonAlphabet_ex2Semigroup`,
- `Papers.arxiv_2510_13612.ex6_table1_and_fig2_path`,
  `Papers.arxiv_2510_13612.ex6_table1_complete`: Example 6 invariants, Figure 2 path
  `[s₁, p₁, p₂, p₁]`, and complete 88-cell Table 1 verification together with state
  $s_9 = (5, 4)$ and the repaired transition $f((3,4),(2,0)) = (5,4)$.
- `Papers.arxiv_2510_13612.ex18P`, `Papers.arxiv_2510_13612.ex18Mult`,
  `Papers.arxiv_2510_13612.finite_ex18`,
  `Papers.arxiv_2510_13612.ex18_classification`: Example 18 ($d = 1, P = \{1, 2\}, m = 3$)
  establishing finiteness and the exact 4-element classification
  $\mathcal{S}(P)_3 = \{\langle 3,4,5\rangle, \langle 3,5,7\rangle, \langle 3,5\rangle,
  \langle 3,4\rangle\}$.

## Source correspondence

- Section 1, Example 2 (`\label{ej:P-smgp}`, lines 127–148, Figure 1): `ex2Cone`, `ex2P`,
  `ex2Semigroup`, `ex2Semigroup_isCPSemigroup`, `msg_ex2Semigroup`, `gaps_ex2Semigroup`,
  `genus_ex2Semigroup`.
- Section 2, Example 6 (lines 230–372, Table 1 `\label{tab:TablaEstados}`, Figure 2
  `\label{fig:Path}`): `frobeniusElem_ex2Semigroup`, `smallElements_ex2Semigroup`,
  `smallMsg_ex2Semigroup`, `qPSet_ex2Semigroup`, `automatonAlphabet_ex2Semigroup`,
  `ex6_table1_and_fig2_path`, `ex6_table1_complete`.
- Section 5, Example 18 (lines 668–686, Figure 5 `\label{fig:finito}`): `ex18P`, `ex18Mult`,
  `finite_ex18`, `ex18_classification`.

## Formalization Notes

- Example 2 (lines 134–137, Figure 1) and Example 6 (lines 233 and 254, Table 1): the 17 minimal
  generators on lines 131–133 contain $(1,1)$ and $(4,3)$, whose sum $(5,4) = (1,1)+(4,3)$ lies
  in $S = \langle \mathrm{msg}(S) \rangle$ (`ex2PaperGapSet_not_submonoid`). Consequently,
  $\mathcal{H}(S)$ has 13 elements rather than 14 (`genus_ex2Semigroup`), $\mathrm{N}(S)$ has 10
  elements including $(5,4) \prec (3,7)$ (`smallElements_ex2Semigroup`), and in Table 1
  $f((3,4),(2,0)) = (5,4) \in \mathrm{N}(S)$ rather than $\chi$ (`ex6_table1_and_fig2_path`,
  `ex6_table1_complete`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

section Example2AndExample6

/-- The integer cone $\mathcal{C} \le \mathbb{N}^2$ of Examples 2 and 6, spanned by
`{(1,1), (1,2), (1,3), (2,1)}`. -/
def ex2Cone : AddSubmonoid (Fin 2 →₀ ℕ) :=
  integerCone ({![1, 1], ![1, 2], ![1, 3], ![2, 1]} : Finset (Fin 2 → ℚ))

theorem mem_ex2Cone_iff {x : Fin 2 →₀ ℕ} :
    x ∈ ex2Cone ↔ x 0 ≤ 2 * x 1 ∧ x 1 ≤ 3 * x 0 :=
  mem_integerCone_ex2_iff

/-- Full-dimensionality of `ex2Cone` in $\mathbb{Q}^2$. -/
theorem ex2Cone_hasFullDimCone : HasFullDimCone ex2Cone :=
  hasFullDimCone_of_vecs
    (mem_ex2Cone_iff.mpr (by simp))
    (mem_ex2Cone_iff.mpr (by simp))

/-- The set $P = \{(1, 2), (2, 0)\}$ of Examples 2 and 6. -/
def ex2P : Set (Fin 2 →₀ ℕ) :=
  {vec2 1 2, vec2 2 0}

lemma ex2P_def : ex2P = {vec2 1 2, vec2 2 0} := by rfl

/-- Standing hypotheses for `ex2P` on `ex2Cone`: finite, nonempty, `0 ∉ ex2P`, and
`ex2P ∩ ex2Cone ≠ ∅`. -/
theorem ex2P_props :
    ex2P.Finite ∧ ex2P.Nonempty ∧ (0 : Fin 2 →₀ ℕ) ∉ ex2P ∧
      (ex2P ∩ (ex2Cone : Set (Fin 2 →₀ ℕ))).Nonempty := by
  refine ⟨(Set.finite_singleton _).insert _, ⟨vec2 1 2, .inl rfl⟩, fun h0 ↦ ?_,
    ⟨vec2 1 2, .inl rfl, mem_ex2Cone_iff.mpr (by simp)⟩⟩
  rw [ex2P, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
  rcases h0 with h | h
  · rw [eq_comm, vec2_eq_zero_iff] at h; omega
  · rw [eq_comm, vec2_eq_zero_iff] at h; omega

/-- The 17 coordinate pairs of $\mathrm{msg}(S)$ in Example 2. -/
def ex2GensPairs : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (3, 8), (3, 9), (4, 3), (4, 7), (4, 8), (4, 11), (4, 12),
   (5, 14), (5, 15), (6, 4), (7, 4), (8, 4), (10, 5), (12, 6), (14, 7)]

/-- The 13 coordinate pairs of $\mathcal{H}(S)$ in Example 2 (excluding $(5,4) = (1,1)+(4,3)$). -/
def ex2TrueGapsPairs : List (ℕ × ℕ) :=
  [(1, 2), (2, 1), (1, 3), (3, 2), (2, 4), (4, 2), (2, 5), (2, 6), (3, 5), (5, 3),
   (3, 6), (6, 3), (3, 7)]

private def isEx2SB (x y : ℕ) : Bool :=
  decide (x ≤ 2 * y ∧ y ≤ 3 * x) && !(ex2TrueGapsPairs.contains (x, y))

private lemma isEx2SB_iff {x y : ℕ} :
    isEx2SB x y = true ↔ (x ≤ 2 * y ∧ y ≤ 3 * x) ∧ (x, y) ∉ ex2TrueGapsPairs := by
  simp [isEx2SB]

private lemma gap_bounds {x y : ℕ} (h : (x, y) ∈ ex2TrueGapsPairs) : x ≤ 6 ∧ y ≤ 7 := by
  have hAll : ex2TrueGapsPairs.all (fun p ↦ decide (p.1 ≤ 6 ∧ p.2 ≤ 7)) = true := by decide
  have hp := List.all_eq_true.mp hAll (x, y) h
  simpa using hp

private def ex2BoxS (mx my : ℕ) : List (ℕ × ℕ) :=
  ((List.range mx).flatMap fun a ↦ (List.range my).map fun b ↦ (a, b)).filter
    fun p ↦ isEx2SB p.1 p.2

private lemma mem_ex2BoxS_iff {mx my a b : ℕ} :
    (a, b) ∈ ex2BoxS mx my ↔ a < mx ∧ b < my ∧ isEx2SB a b = true := by
  simp [ex2BoxS, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  grind

private lemma isEx2SB_add {x₁ y₁ x₂ y₂ : ℕ}
    (h₁ : isEx2SB x₁ y₁ = true) (h₂ : isEx2SB x₂ y₂ = true) :
    isEx2SB (x₁ + x₂) (y₁ + y₂) = true := by
  rw [isEx2SB_iff] at h₁ h₂ ⊢
  refine ⟨⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
  have hb := gap_bounds hmem
  have hm₁ : (x₁, y₁) ∈ ex2BoxS 7 8 := mem_ex2BoxS_iff.mpr ⟨by omega, by omega, isEx2SB_iff.mpr h₁⟩
  have hm₂ : (x₂, y₂) ∈ ex2BoxS 7 8 := mem_ex2BoxS_iff.mpr ⟨by omega, by omega, isEx2SB_iff.mpr h₂⟩
  have hAll : (ex2BoxS 7 8).all (fun p₁ ↦ (ex2BoxS 7 8).all fun p₂ ↦
      !(ex2TrueGapsPairs.contains (p₁.1 + p₂.1, p₁.2 + p₂.2))) = true := by
    decide
  have hbad := List.all_eq_true.mp (List.all_eq_true.mp hAll (x₁, y₁) hm₁) (x₂, y₂) hm₂
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hbad
  exact hbad hmem

/-- The minimal generating set $\mathrm{msg}(S)$ of Example 2 (`Csemig_and_automata_arXiv.tex`,
lines 131–133). -/
def ex2GensSet : Set (Fin 2 →₀ ℕ) :=
  {v | (v 0, v 1) ∈ ex2GensPairs}

/-- The true gap set $\mathcal{H}(S) = \mathcal{C} \setminus S$ of Example 2 (13 elements,
excluding $(5, 4) = (1, 1) + (4, 3)$). -/
def ex2TrueGapsSet : Set (Fin 2 →₀ ℕ) :=
  {v | (v 0, v 1) ∈ ex2TrueGapsPairs}

/-- The semigroup $S$ of Examples 2 and 6 (`ex2Cone \ ex2TrueGapsSet`). -/
def ex2Semigroup : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {v | isEx2SB (v 0) (v 1) = true}
  zero_mem' := by decide
  add_mem' {a b} ha hb := isEx2SB_add ha hb

theorem mem_ex2Semigroup_iff {v : Fin 2 →₀ ℕ} :
    v ∈ ex2Semigroup ↔ (v 0 ≤ 2 * v 1 ∧ v 1 ≤ 3 * v 0) ∧ (v 0, v 1) ∉ ex2TrueGapsPairs :=
  isEx2SB_iff

/-- **Erratum witness for Example 2** (`Csemig_and_automata_arXiv.tex`, lines 134–137):
removing all 14 listed gaps including $(5, 4)$ from $\mathcal{C}$ violates additive closure because
$(1, 1)$ and $(4, 3)$ are generators in $\mathrm{msg}(S)$ while $(1, 1) + (4, 3) = (5, 4)$. -/
theorem ex2PaperGapSet_not_submonoid :
    let paperGaps : Set (Fin 2 →₀ ℕ) :=
      insert (vec2 5 4) ex2TrueGapsSet
    vec2 1 1 ∈ ex2GensSet ∧ vec2 4 3 ∈ ex2GensSet ∧
      vec2 1 1 + vec2 4 3 = vec2 5 4 ∧
      vec2 1 1 ∈ (ex2Cone : Set (Fin 2 →₀ ℕ)) \ paperGaps ∧
      vec2 4 3 ∈ (ex2Cone : Set (Fin 2 →₀ ℕ)) \ paperGaps ∧
      vec2 1 1 + vec2 4 3 ∉ (ex2Cone : Set (Fin 2 →₀ ℕ)) \ paperGaps := by
  intro paperGaps
  have h11_gen : vec2 1 1 ∈ ex2GensSet := by
    simp only [ex2GensSet, Set.mem_ofPred_eq, vec2_zero, vec2_one]
    decide
  have h43_gen : vec2 4 3 ∈ ex2GensSet := by
    simp only [ex2GensSet, Set.mem_ofPred_eq, vec2_zero, vec2_one]
    decide
  refine ⟨h11_gen, h43_gen, vec2_add 1 1 4 3,
    ⟨mem_ex2Cone_iff.mpr (by simp), fun h ↦ ?_⟩,
    ⟨mem_ex2Cone_iff.mpr (by simp), fun h ↦ ?_⟩,
    fun ⟨_, hnot⟩ ↦ hnot (Set.mem_insert_iff.mpr (.inl (vec2_add 1 1 4 3)))⟩
  · rcases Set.mem_insert_iff.mp h with h | h
    · have h0 := DFunLike.congr_fun h 0; simp at h0
    · simp only [ex2TrueGapsSet, Set.mem_ofPred_eq, vec2_zero, vec2_one] at h
      exact absurd h (by decide)
  · rcases Set.mem_insert_iff.mp h with h | h
    · have h0 := DFunLike.congr_fun h 0; simp at h0
    · simp only [ex2TrueGapsSet, Set.mem_ofPred_eq, vec2_zero, vec2_one] at h
      exact absurd h (by decide)

private lemma ex2Semigroup_eq_closure_aux :
    ex2Semigroup = AddSubmonoid.closure ex2GensSet := by
  refine le_antisymm (fun x hx ↦ ?_) (AddSubmonoid.closure_le.mpr fun g hg ↦ ?_)
  · suffices ∀ n : ℕ, ∀ v : Fin 2 →₀ ℕ, v 0 + v 1 = n →
        isEx2SB (v 0) (v 1) = true → v ∈ AddSubmonoid.closure ex2GensSet from
      this (x 0 + x 1) x rfl hx
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hn hv
      by_cases hv0 : v = 0
      · subst hv0; exact zero_mem _
      · have hsub_in : ∀ (gx gy : ℕ), (gx, gy) ∈ ex2GensPairs → gx ≤ v 0 → gy ≤ v 1 →
            1 ≤ gx + gy → isEx2SB (v 0 - gx) (v 1 - gy) = true →
            v ∈ AddSubmonoid.closure ex2GensSet := by
          intro gx gy hg_mem hgx hgy hgpos hrem
          let gvec : Fin 2 →₀ ℕ := vec2 gx gy
          let rvec : Fin 2 →₀ ℕ := vec2 (v 0 - gx) (v 1 - gy)
          have hg_in : gvec ∈ AddSubmonoid.closure ex2GensSet :=
            AddSubmonoid.subset_closure (by simpa [ex2GensSet, gvec] using hg_mem)
          have hr_in : rvec ∈ AddSubmonoid.closure ex2GensSet := by
            refine ih (rvec 0 + rvec 1) ?_ rvec rfl (by simpa [rvec] using hrem)
            simp only [rvec, vec2_zero, vec2_one]
            omega
          have hsum_eq : rvec + gvec = v := by
            ext i; fin_cases i <;> simp [rvec, gvec] <;> omega
          rw [← hsum_eq]
          exact add_mem hr_in hg_in
        by_cases hbox : v 0 ≤ 14 ∧ v 1 ≤ 15
        · have hv_mem : (v 0, v 1) ∈ ex2BoxS 15 16 :=
            mem_ex2BoxS_iff.mpr ⟨by omega, by omega, hv⟩
          have hv_nz : ¬ (v 0 = 0 ∧ v 1 = 0) := fun ⟨h0, h1⟩ ↦
            hv0 (by rw [vec2_eta v, h0, h1]; simp)
          have hAll : (ex2BoxS 15 16).all (fun p ↦
              decide (p.1 = 0 ∧ p.2 = 0) ||
                ex2GensPairs.any fun g ↦
                  decide (g.1 ≤ p.1 ∧ g.2 ≤ p.2) && isEx2SB (p.1 - g.1) (p.2 - g.2)) = true := by
            decide
          have hrow := List.all_eq_true.mp hAll (v 0, v 1) hv_mem
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
            Prod.exists] at hrow
          rcases hrow with h00 | ⟨gx, gy, hg_mem, ⟨hgx, hgy⟩, hrem⟩
          · exact absurd h00 hv_nz
          · have hg_pos : ∀ p ∈ ex2GensPairs, 1 ≤ p.1 + p.2 := by
              have hAllPos : ex2GensPairs.all (fun p ↦ decide (1 ≤ p.1 + p.2)) = true := by decide
              intro p hp
              simpa using List.all_eq_true.mp hAllPos p hp
            exact hsub_in gx gy hg_mem hgx hgy (hg_pos (gx, gy) hg_mem) hrem
        · rw [isEx2SB_iff] at hv
          obtain ⟨⟨hv01, hv10⟩, _⟩ := hv
          by_cases hb1 : v 0 = 2 * v 1
          · have hv1_ge : 8 ≤ v 1 := by omega
            refine hsub_in 8 4 (by decide) (by omega) (by omega) (by omega) (isEx2SB_iff.mpr ?_)
            exact ⟨⟨by omega, by omega⟩, fun hm ↦ by have := gap_bounds hm; omega⟩
          · by_cases hb2 : v 1 = 3 * v 0
            · have hv0_ge : 6 ≤ v 0 := by omega
              refine hsub_in 3 9 (by decide) (by omega) (by omega) (by omega) (isEx2SB_iff.mpr ?_)
              exact ⟨⟨by omega, by omega⟩, fun hm ↦ by have := gap_bounds hm; omega⟩
            · by_cases hb3 : v 1 + 1 = 3 * v 0
              · have hv0_ge : 6 ≤ v 0 := by omega
                refine hsub_in 3 8 (by decide) (by omega) (by omega) (by omega) (isEx2SB_iff.mpr ?_)
                exact ⟨⟨by omega, by omega⟩, fun hm ↦ by have := gap_bounds hm; omega⟩
              · have hv_ge : 1 ≤ v 0 ∧ 1 ≤ v 1 := by omega
                refine hsub_in 1 1 (by decide) hv_ge.1 hv_ge.2 (by omega) (isEx2SB_iff.mpr ?_)
                exact ⟨⟨by omega, by omega⟩, fun hm ↦ by have := gap_bounds hm; omega⟩
  · have hAll : ex2GensPairs.all (fun p ↦ isEx2SB p.1 p.2) = true := by decide
    exact List.all_eq_true.mp hAll (g 0, g 1) hg

/-- Equality of `ex2Semigroup` with the additive submonoid generated by `ex2GensSet`. -/
theorem ex2Semigroup_eq_closure :
    ex2Semigroup = AddSubmonoid.closure ex2GensSet :=
  ex2Semigroup_eq_closure_aux

/-- Membership of `ex2Semigroup` in the family of `ex2Cone`-semigroups. -/
theorem ex2Semigroup_isCSemigroup : IsCSemigroup ex2Cone ex2Semigroup := by
  rw [isCSemigroup_iff]
  refine ⟨fun x hx ↦ mem_ex2Cone_iff.mpr (mem_ex2Semigroup_iff.mp hx).1, ?_⟩
  have hfin : ({x : Fin 2 →₀ ℕ | x 0 ≤ 6 ∧ x 1 ≤ 7}).Finite := by
    refine (Set.finite_range fun p : Fin 7 × Fin 8 ↦ vec2 p.1.1 p.2.1).subset ?_
    rintro x ⟨h0, h1⟩
    exact ⟨⟨⟨x 0, by omega⟩, ⟨x 1, by omega⟩⟩, by ext i; fin_cases i <;> simp⟩
  refine hfin.subset fun x ⟨hxC, hxS⟩ ↦ ?_
  have hxC' := mem_ex2Cone_iff.mp hxC
  have hgap : (x 0, x 1) ∈ ex2TrueGapsPairs := by
    by_contra hnot
    exact hxS (mem_ex2Semigroup_iff.mpr ⟨hxC', hnot⟩)
  exact gap_bounds hgap

/-- **Example 2** (`\label{ej:P-smgp}`, lines 127–139): `ex2Semigroup` is a `C`-semigroup and a
`P`-semigroup for `ex2P = {(1, 2), (2, 0)}`. -/
theorem ex2Semigroup_isCPSemigroup : IsCPSemigroup ex2Cone ex2P ex2Semigroup := by
  rw [isCPSemigroup_iff]
  refine ⟨ex2Semigroup_isCSemigroup, fun s hs hs0 ↦ ?_⟩
  obtain ⟨⟨hs01, hs10⟩, _⟩ := mem_ex2Semigroup_iff.mp hs
  by_cases hbox : s 0 ≤ 6 ∧ s 1 ≤ 7
  · have hs_mem : (s 0, s 1) ∈ ex2BoxS 7 8 :=
      mem_ex2BoxS_iff.mpr ⟨by omega, by omega, hs⟩
    have hs_nz : ¬ (s 0 = 0 ∧ s 1 = 0) := fun ⟨h0, h1⟩ ↦
      hs0 (by rw [vec2_eta s, h0, h1]; simp)
    have hAll : (ex2BoxS 7 8).all (fun p ↦
        decide (p.1 = 0 ∧ p.2 = 0) ||
          isEx2SB (p.1 + 1) (p.2 + 2) || isEx2SB (p.1 + 2) p.2) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (s 0, s 1) hs_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with (h00 | h12) | h20
    · exact absurd h00 hs_nz
    · exact ⟨vec2 1 2, .inl rfl,
        mem_ex2Semigroup_iff.mpr (by simpa [vec2_zero, vec2_one] using isEx2SB_iff.mp h12)⟩
    · exact ⟨vec2 2 0, .inr rfl,
        mem_ex2Semigroup_iff.mpr (by simpa [vec2_zero, vec2_one] using isEx2SB_iff.mp h20)⟩
  · refine ⟨vec2 1 2, .inl rfl, mem_ex2Semigroup_iff.mpr ?_⟩
    simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one]
    exact ⟨⟨by omega, by omega⟩, fun hm ↦ by have := gap_bounds hm; omega⟩

/-- Exact verification of $\mathrm{msg}(S)$ in Example 2 (all 17 generators on lines 131–133). -/
theorem msg_ex2Semigroup : msg ex2Semigroup = ex2GensSet := by
  refine Set.Subset.antisymm (msg_subset_of_closure_eq ex2Semigroup_eq_closure.symm) ?_
  intro g hg
  rw [mem_msg_iff]
  have hgS : g ∈ ex2Semigroup := ex2Semigroup_eq_closure ▸ AddSubmonoid.subset_closure hg
  have hgb : g 0 ≤ 14 ∧ g 1 ≤ 15 := by
    have hAll : ex2GensPairs.all (fun p ↦ decide (p.1 ≤ 14 ∧ p.2 ≤ 15)) = true := by decide
    simpa using List.all_eq_true.mp hAll (g 0, g 1) hg
  have hne0 : g ≠ 0 := by
    have hAll : ex2GensPairs.all (fun p ↦ !decide (p.1 = 0 ∧ p.2 = 0)) = true := by decide
    intro h0
    have hp := List.all_eq_true.mp hAll (g 0, g 1) hg
    simp [h0] at hp
  refine ⟨hgS, hne0, fun a ha b hb ha0 hb0 hab ↦ ?_⟩
  have h0 := DFunLike.congr_fun hab 0
  have h1 := DFunLike.congr_fun hab 1
  simp only [Finsupp.coe_add, Pi.add_apply] at h0 h1
  have ha_mem : (a 0, a 1) ∈ ex2BoxS 15 16 :=
    mem_ex2BoxS_iff.mpr ⟨by omega, by omega, ha⟩
  have ha_nz : ¬ (a 0 = 0 ∧ a 1 = 0) := fun ⟨h0', h1'⟩ ↦
    ha0 (by rw [vec2_eta a, h0', h1']; simp)
  have hb_nz : ¬ (b 0 = 0 ∧ b 1 = 0) := fun ⟨h0', h1'⟩ ↦
    hb0 (by rw [vec2_eta b, h0', h1']; simp)
  have hAll : ex2GensPairs.all (fun gp ↦ (ex2BoxS 15 16).all fun ap ↦
      decide (ap.1 = 0 ∧ ap.2 = 0) || !decide (ap.1 ≤ gp.1 ∧ ap.2 ≤ gp.2) ||
        decide (gp.1 - ap.1 = 0 ∧ gp.2 - ap.2 = 0) ||
        !(isEx2SB (gp.1 - ap.1) (gp.2 - ap.2))) = true := by
    decide
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp hAll (g 0, g 1) hg) (a 0, a 1) ha_mem
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hrow
  rcases hrow with ((h0a | hle) | h0b) | hbad
  · exact absurd h0a ha_nz
  · exact absurd ⟨by omega, by omega⟩ hle
  · exact absurd ⟨by omega, by omega⟩ hb_nz
  · have hrem : isEx2SB (g 0 - a 0) (g 1 - a 1) = true := by
      have heq0 : g 0 - a 0 = b 0 := by omega
      have heq1 : g 1 - a 1 = b 1 := by omega
      rw [heq0, heq1]
      exact hb
    rw [hrem] at hbad
    exact absurd hbad (by decide)

/-- Exact gap set $\mathcal{H}(S)$ of Example 2 (13 gaps, correcting the 14-element list). -/
theorem gaps_ex2Semigroup : gaps ex2Cone ex2Semigroup = ex2TrueGapsSet := by
  ext x
  rw [mem_gaps_iff, mem_ex2Cone_iff, mem_ex2Semigroup_iff]
  change (x 0 ≤ 2 * x 1 ∧ x 1 ≤ 3 * x 0) ∧
      ¬ ((x 0 ≤ 2 * x 1 ∧ x 1 ≤ 3 * x 0) ∧ (x 0, x 1) ∉ ex2TrueGapsPairs) ↔
    (x 0, x 1) ∈ ex2TrueGapsPairs
  constructor
  · rintro ⟨hxC, hnot⟩
    by_contra hgap
    exact hnot ⟨hxC, hgap⟩
  · intro hgap
    have hAll : ex2TrueGapsPairs.all (fun p ↦ decide (p.1 ≤ 2 * p.2 ∧ p.2 ≤ 3 * p.1)) = true := by
      decide
    have hxC : x 0 ≤ 2 * x 1 ∧ x 1 ≤ 3 * x 0 := by
      simpa using List.all_eq_true.mp hAll (x 0, x 1) hgap
    exact ⟨hxC, fun ⟨_, hn⟩ ↦ hn hgap⟩

/-- Exact genus $\mathrm{g}(S) = 13$ in Example 2 (`Csemig_and_automata_arXiv.tex`, lines
135–137), correcting 14 due to $(5, 4) \in S$. -/
theorem genus_ex2Semigroup : genus ex2Cone ex2Semigroup = 13 := by
  rw [genus_def, gaps_ex2Semigroup]
  let pts : List (Fin 2 →₀ ℕ) := ex2TrueGapsPairs.map fun p ↦ vec2 p.1 p.2
  have hset : ex2TrueGapsSet = (pts.toFinset : Set (Fin 2 →₀ ℕ)) := by
    ext x
    simp only [ex2TrueGapsSet, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, pts,
      List.mem_map]
    constructor
    · intro hx
      exact ⟨(x 0, x 1), hx, (vec2_eta x).symm⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      simpa using hab
  rw [hset, Set.ncard_coe_finset]
  have hnodup : ex2TrueGapsPairs.Nodup := by decide
  have hnodup2 : pts.Nodup := by
    refine List.Nodup.map ?_ hnodup
    intro p₁ p₂ h
    exact Prod.ext (vec2_inj.mp h).1 (vec2_inj.mp h).2
  rw [List.toFinset_card_of_nodup hnodup2]
  decide

/-- **Example 6 (Frobenius element, line 231)**: $\mathrm{Fb}(S) = (3, 7)$ under `degLex`. -/
theorem frobeniusElem_ex2Semigroup :
    frobeniusElem ex2Cone MonomialOrder.degLex ex2Semigroup = vec2 3 7 := by
  have h37 : vec2 3 7 ∈ gaps ex2Cone ex2Semigroup := by
    rw [gaps_ex2Semigroup]
    change ((vec2 3 7) 0, (vec2 3 7) 1) ∈ ex2TrueGapsPairs
    simp only [vec2_zero, vec2_one]
    decide
  have hne : ex2Semigroup ≠ ex2Cone := fun hEq ↦ by
    rw [hEq, gaps_self] at h37
    exact h37
  have hmax : ∀ g ∈ gaps ex2Cone ex2Semigroup, g ≼[MonomialOrder.degLex] vec2 3 7 := by
    intro g hg
    rw [gaps_ex2Semigroup] at hg
    by_cases heq : g = vec2 3 7
    · rw [heq]
    · refine le_of_lt (degLex_lt_iff_fin2.mpr ?_)
      have hAll : ex2TrueGapsPairs.all (fun p ↦
          decide (p = (3, 7)) ||
            decide (p.1 + p.2 < 3 + 7 ∨ (p.1 + p.2 = 3 + 7 ∧ p.1 < 3))) = true := by
        decide
      have hrow := List.all_eq_true.mp hAll (g 0, g 1) hg
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
      rcases hrow with hp | hlt
      · have hp0 : g 0 = 3 := congrArg Prod.fst hp
        have hp1 : g 1 = 7 := congrArg Prod.snd hp
        exact absurd (by rw [vec2_eta g, hp0, hp1]) heq
      · simpa using hlt
  exact MonomialOrder.degLex.toSyn.injective
    (le_antisymm (hmax _ (frobeniusElem_mem_gaps ex2Semigroup_isCSemigroup hne))
      (le_frobeniusElem_of_mem_gaps ex2Semigroup_isCSemigroup h37))

/-- The 10 coordinate pairs of $\mathrm{N}(S)$ in Example 6 (including $(5, 4)$). -/
def ex6SmallPairs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (2, 3), (3, 3), (3, 4), (4, 3), (4, 4), (4, 5), (5, 4)]

/-- **Example 6 (small elements)**: $\mathrm{N}(S)$ has 10 elements (the 9 listed on line 233
together with $(5, 4)$). -/
theorem smallElements_ex2Semigroup :
    smallElements ex2Cone MonomialOrder.degLex ex2Semigroup =
      {v | (v 0, v 1) ∈ ex6SmallPairs} := by
  have h37 : vec2 3 7 ∈ gaps ex2Cone ex2Semigroup := by
    rw [gaps_ex2Semigroup]
    change ((vec2 3 7) 0, (vec2 3 7) 1) ∈ ex2TrueGapsPairs
    simp only [vec2_zero, vec2_one]
    decide
  have hne : ex2Semigroup ≠ ex2Cone := fun hEq ↦ by
    rw [hEq, gaps_self] at h37; exact h37
  ext x
  rw [mem_smallElements_iff_lt ex2Semigroup_isCSemigroup hne, frobeniusElem_ex2Semigroup,
    degLex_lt_iff_fin2, mem_ex2Semigroup_iff]
  simp only [vec2_zero, vec2_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hx01, hx10⟩, hx_not_gap⟩, hlt⟩
    have hx_le : x 0 ≤ 10 ∧ x 1 ≤ 10 := by omega
    have hx_mem : (x 0, x 1) ∈ ex2BoxS 11 11 :=
      mem_ex2BoxS_iff.mpr ⟨by omega, by omega, isEx2SB_iff.mpr ⟨⟨hx01, hx10⟩, hx_not_gap⟩⟩
    have hAll : (ex2BoxS 11 11).all (fun p ↦
        !decide (p.1 + p.2 < 3 + 7 ∨ (p.1 + p.2 = 3 + 7 ∧ p.1 < 3)) ||
          decide (p ∈ ex6SmallPairs)) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hx_mem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hrow
    exact hrow.resolve_left (not_not.mpr hlt)
  · intro hx
    have hAll : ex6SmallPairs.all (fun p ↦
        isEx2SB p.1 p.2 && decide (p.1 + p.2 < 3 + 7 ∨ (p.1 + p.2 = 3 + 7 ∧ p.1 < 3))) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hx
    simp only [Bool.and_eq_true, isEx2SB_iff, decide_eq_true_eq] at hrow
    exact hrow

/-- Exact small minimal generators $G = \mathrm{msg}(S) \cap \mathrm{N}(S) = \{(1,1),(2,3),(4,3)\}$.
-/
theorem smallMsg_ex2Semigroup :
    smallMsg ex2Cone MonomialOrder.degLex ex2Semigroup =
      {v | (v 0, v 1) ∈ [(1, 1), (2, 3), (4, 3)]} := by
  ext x
  rw [mem_smallMsg_iff, msg_ex2Semigroup, smallElements_ex2Semigroup]
  simp only [ex2GensSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hg, hsm⟩
    have hAll : ex6SmallPairs.all (fun p ↦
        !decide (p ∈ ex2GensPairs) || decide (p ∈ [(1, 1), (2, 3), (4, 3)])) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hsm
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hrow
    exact hrow.resolve_left (not_not.mpr hg)
  · intro hx
    have hAll : ([(1, 1), (2, 3), (4, 3)] : List (ℕ × ℕ)).all (fun p ↦
        decide (p ∈ ex2GensPairs ∧ p ∈ ex6SmallPairs)) = true := by
      decide
    simpa using List.all_eq_true.mp hAll (x 0, x 1) hx

/-- Exact $Q_P = \{(1,1),(2,2),(3,3),(4,4)\}$ of Example 6. -/
theorem qPSet_ex2Semigroup :
    qPSet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P =
      {v | (v 0, v 1) ∈ [(1, 1), (2, 2), (3, 3), (4, 4)]} := by
  ext x
  rw [mem_qPSet_iff, smallElements_ex2Semigroup]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx_sm, hx0, hno⟩
    have hx_nz : ¬ (x 0 = 0 ∧ x 1 = 0) := fun ⟨h0, h1⟩ ↦
      hx0 (by rw [vec2_eta x, h0, h1]; simp)
    have hnot12 : ¬ (1 ≤ x 0 ∧ 2 ≤ x 1 ∧ isEx2SB (x 0 - 1) (x 1 - 2) = true) := by
      rintro ⟨h0, h1, ht⟩
      refine hno (vec2 1 2) (.inl rfl) ⟨vec2 (x 0 - 1) (x 1 - 2),
        mem_ex2Semigroup_iff.mpr (by simpa [vec2_zero, vec2_one] using isEx2SB_iff.mp ht), ?_⟩
      ext i; fin_cases i <;> simp <;> omega
    have hnot20 : ¬ (2 ≤ x 0 ∧ isEx2SB (x 0 - 2) (x 1) = true) := by
      rintro ⟨h0, ht⟩
      refine hno (vec2 2 0) (.inr rfl) ⟨vec2 (x 0 - 2) (x 1),
        mem_ex2Semigroup_iff.mpr (by simpa [vec2_zero, vec2_one] using isEx2SB_iff.mp ht), ?_⟩
      ext i; fin_cases i <;> simp; omega
    have hAll : ex6SmallPairs.all (fun p ↦
        decide (p.1 = 0 ∧ p.2 = 0) ||
          (decide (1 ≤ p.1 ∧ 2 ≤ p.2) && isEx2SB (p.1 - 1) (p.2 - 2)) ||
          (decide (2 ≤ p.1) && isEx2SB (p.1 - 2) p.2) ||
          decide (p ∈ [(1, 1), (2, 2), (3, 3), (4, 4)])) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hx_sm
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ((h00 | h12) | h20) | hres
    · exact absurd h00 hx_nz
    · exact absurd ⟨h12.1.1, h12.1.2, h12.2⟩ hnot12
    · exact absurd h20 hnot20
    · exact hres
  · intro hx
    have hAll : ([(1, 1), (2, 2), (3, 3), (4, 4)] : List (ℕ × ℕ)).all (fun p ↦
        decide (p ∈ ex6SmallPairs) && !decide (p.1 = 0 ∧ p.2 = 0) &&
          !(decide (1 ≤ p.1 ∧ 2 ≤ p.2) && isEx2SB (p.1 - 1) (p.2 - 2)) &&
          !(decide (2 ≤ p.1) && isEx2SB (p.1 - 2) p.2)) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hrow
    obtain ⟨⟨⟨hsm, hnz⟩, h12⟩, h20⟩ := hrow
    refine ⟨hsm, fun hx0 ↦ hnz ⟨by simp [hx0], by simp [hx0]⟩, fun p hp ⟨t, htS, htp⟩ ↦ ?_⟩
    rw [ex2P, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · have h0' : 1 ≤ x 0 := by have := DFunLike.congr_fun htp 0; simp at this; omega
      have h1' : 2 ≤ x 1 := by have := DFunLike.congr_fun htp 1; simp at this; omega
      have ht0 : x 0 - 1 = t 0 := by have := DFunLike.congr_fun htp 0; simp at this; omega
      have ht1 : x 1 - 2 = t 1 := by have := DFunLike.congr_fun htp 1; simp at this; omega
      rcases h12 with hnot_le | hbad
      · exact hnot_le ⟨h0', h1'⟩
      · change isEx2SB (t 0) (t 1) = true at htS
        rw [← ht0, ← ht1] at htS
        rw [htS] at hbad
        exact absurd hbad (by decide)
    · have h0' : 2 ≤ x 0 := by have := DFunLike.congr_fun htp 0; simp at this; omega
      have ht0 : x 0 - 2 = t 0 := by have := DFunLike.congr_fun htp 0; simp at this; omega
      have ht1 : x 1 = t 1 := by have := DFunLike.congr_fun htp 1; simp at this; omega
      rcases h20 with hnot_le | hbad
      · exact hnot_le h0'
      · change isEx2SB (t 0) (t 1) = true at htS
        rw [← ht0, ← ht1] at htS
        rw [htS] at hbad
        exact absurd hbad (by decide)

/-- The 8 alphabet vectors of Example 6 (`Csemig_and_automata_arXiv.tex`, line 234). -/
def ex6AlphabetPairs : List (ℕ × ℕ) :=
  [(1, 1), (1, 2), (2, 0), (2, 2), (2, 3), (3, 3), (4, 3), (4, 4)]

/-- **Example 6 (automaton alphabet, line 234)**: $\mathcal{A} = P \cup G \cup Q_P$ equals the
exact 8-letter set $\{(1,1),(1,2),(2,0),(2,2),(2,3),(3,3),(4,3),(4,4)\}$. -/
theorem automatonAlphabet_ex2Semigroup :
    automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P =
      {v | (v 0, v 1) ∈ ex6AlphabetPairs} := by
  ext x
  rw [mem_automatonAlphabet_iff, smallMsg_ex2Semigroup, qPSet_ex2Semigroup]
  simp only [ex2P, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ((rfl | rfl) | hx | hx)
    · simp only [vec2_zero, vec2_one]; decide
    · simp only [vec2_zero, vec2_one]; decide
    · have hAll : ([(1, 1), (2, 3), (4, 3)] : List (ℕ × ℕ)).all (fun p ↦
          decide (p ∈ ex6AlphabetPairs)) = true := by decide
      simpa using List.all_eq_true.mp hAll (x 0, x 1) hx
    · have hAll : ([(1, 1), (2, 2), (3, 3), (4, 4)] : List (ℕ × ℕ)).all (fun p ↦
          decide (p ∈ ex6AlphabetPairs)) = true := by decide
      simpa using List.all_eq_true.mp hAll (x 0, x 1) hx
  · intro hx
    have hAll : ex6AlphabetPairs.all (fun p ↦
        decide (p = (1, 2)) || decide (p = (2, 0)) ||
          decide (p ∈ [(1, 1), (2, 3), (4, 3)]) ||
          decide (p ∈ [(1, 1), (2, 2), (3, 3), (4, 4)])) = true := by
      decide
    have hrow := List.all_eq_true.mp hAll (x 0, x 1) hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ((hp | hp) | hp) | hp
    · have hp0 : x 0 = 1 := congrArg Prod.fst hp
      have hp1 : x 1 = 2 := congrArg Prod.snd hp
      exact .inl (.inl (by rw [vec2_eta x, hp0, hp1]))
    · have hp0 : x 0 = 2 := congrArg Prod.fst hp
      have hp1 : x 1 = 0 := congrArg Prod.snd hp
      exact .inl (.inr (by rw [vec2_eta x, hp0, hp1]))
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)

lemma vec2_mem_ex6Small {a b : ℕ} (h : (a, b) ∈ ex6SmallPairs) :
    vec2 a b ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
  rw [smallElements_ex2Semigroup]
  change ((vec2 a b) 0, (vec2 a b) 1) ∈ ex6SmallPairs
  simpa using h

lemma vec2_mem_ex6Alphabet {a b : ℕ} (h : (a, b) ∈ ex6AlphabetPairs) :
    vec2 a b ∈ automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P := by
  rw [automatonAlphabet_ex2Semigroup]
  change ((vec2 a b) 0, (vec2 a b) 1) ∈ ex6AlphabetPairs
  simpa using h

/-- **Example 6 (Table 1 and Figure 2 path)**: key transitions of $M(S)$ from Table 1 together
with the repaired transition $f((3,4),(2,0)) = (5,4)$, and
acceptance of the Figure 2 path $s_1 p_1 p_2 p_1$. -/
theorem ex6_table1_and_fig2_path :
    let M := semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P
    let s₀ := SemigroupDFAState.startState ex2Cone MonomialOrder.degLex ex2Semigroup
    let κ := SemigroupDFAState.kappaState ex2Cone MonomialOrder.degLex ex2Semigroup
    let χ := SemigroupDFAState.chiState ex2Cone MonomialOrder.degLex ex2Semigroup
    let s₁ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (1, 1) ∈ ex6SmallPairs))
    let s₂ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (2, 2) ∈ ex6SmallPairs))
    let s₃ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (2, 3) ∈ ex6SmallPairs))
    let s₄ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (3, 3) ∈ ex6SmallPairs))
    let s₅ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (3, 4) ∈ ex6SmallPairs))
    let s₆ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (4, 3) ∈ ex6SmallPairs))
    let s₈ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (4, 5) ∈ ex6SmallPairs))
    let s₉ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (5, 4) ∈ ex6SmallPairs))
    let as₁ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 1 1, vec2_mem_ex6Alphabet (by decide)⟩
    let ap₁ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 1 2, vec2_mem_ex6Alphabet (by decide)⟩
    let ap₂ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 2 0, vec2_mem_ex6Alphabet (by decide)⟩
    M.step s₀ as₁ = s₁ ∧ M.step s₁ ap₁ = s₃ ∧ M.step s₃ ap₂ = s₆ ∧ M.step s₆ ap₁ = κ ∧
      M.step s₂ ap₁ = s₅ ∧ M.step s₄ ap₁ = s₈ ∧ M.step s₅ ap₁ = κ ∧
      M.step s₅ ap₂ = s₉ ∧ M.step κ ap₁ = κ ∧ M.step κ as₁ = χ ∧ M.step χ ap₁ = χ ∧
      [as₁, ap₁, ap₂, ap₁] ∈ M.accepts := by
  intro M s₀ κ χ s₁ s₂ s₃ s₄ s₅ s₆ s₈ s₉ as₁ ap₁ ap₂
  have h11_nz : vec2 1 1 ≠ 0 := by simp
  have h22_nz : vec2 2 2 ≠ 0 := by simp
  have h23_nz : vec2 2 3 ≠ 0 := by simp
  have h33_nz : vec2 3 3 ≠ 0 := by simp
  have h34_nz : vec2 3 4 ≠ 0 := by simp
  have h43_nz : vec2 4 3 ≠ 0 := by simp
  have hap1 : ap₁.1 ∈ ex2P := Set.mem_insert _ _
  have hap2 : ap₂.1 ∈ ex2P := Set.mem_insert_of_mem _ rfl
  have has1_notP : as₁.1 ∉ ex2P := by
    intro hmem
    have hmem' : as₁.1 ∈ ({vec2 1 2, vec2 2 0} : Set (Fin 2 →₀ ℕ)) := ex2P_def ▸ hmem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
    rcases hmem' with h | h
    · have h1 := DFunLike.congr_fun h 1; simp [as₁] at h1
    · have h0 := DFunLike.congr_fun h 0; simp [as₁] at h0
  have h0_s1 : M.step s₀ as₁ = s₁ :=
    semigroupDFA_step_start_of_smallElements _ _ _ _
      (vec2_mem_ex6Small (by decide)) h11_nz
  have h1_s3 : M.step s₁ ap₁ = s₃ := by
    dsimp only [s₁, s₃]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    refine SemigroupDFAState.ext ?_
    have hsm : vec2 1 1 + ap₁.1 ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 1 1 + vec2 1 2 ∈ _; rw [vec2_add]; exact vec2_mem_ex6Small (by decide)
    rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h11_nz hap1 hsm]
    simp [ap₁, vec2_add]
  have h3_s6 : M.step s₃ ap₂ = s₆ := by
    dsimp only [s₃, s₆]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    refine SemigroupDFAState.ext ?_
    have hsm : vec2 2 3 + ap₂.1 ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 2 3 + vec2 2 0 ∈ _; rw [vec2_add]; exact vec2_mem_ex6Small (by decide)
    rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h23_nz hap2 hsm]
    simp [ap₂, vec2_add]
  have h6_k : M.step s₆ ap₁ = κ := by
    dsimp only [s₆]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    have hnot : vec2 4 3 + ap₁.1 ∉ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 4 3 + vec2 1 2 ∉ _
      rw [vec2_add, smallElements_ex2Semigroup]
      simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one]
      decide
    have hS : vec2 4 3 + ap₁.1 ∈ ex2Semigroup := by
      change vec2 4 3 + vec2 1 2 ∈ ex2Semigroup
      rw [vec2_add, mem_ex2Semigroup_iff]
      simp only [vec2_zero, vec2_one]
      exact ⟨by omega, by decide⟩
    exact semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h43_nz hap1 hnot hS
  have h2_s5 : M.step s₂ ap₁ = s₅ := by
    dsimp only [s₂, s₅]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    refine SemigroupDFAState.ext ?_
    have hsm : vec2 2 2 + ap₁.1 ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 2 2 + vec2 1 2 ∈ _; rw [vec2_add]; exact vec2_mem_ex6Small (by decide)
    rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h22_nz hap1 hsm]
    simp [ap₁, vec2_add]
  have h4_s8 : M.step s₄ ap₁ = s₈ := by
    dsimp only [s₄, s₈]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    refine SemigroupDFAState.ext ?_
    have hsm : vec2 3 3 + ap₁.1 ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 3 3 + vec2 1 2 ∈ _; rw [vec2_add]; exact vec2_mem_ex6Small (by decide)
    rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h33_nz hap1 hsm]
    simp [ap₁, vec2_add]
  have h5_k : M.step s₅ ap₁ = κ := by
    dsimp only [s₅]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    have hnot : vec2 3 4 + ap₁.1 ∉ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 3 4 + vec2 1 2 ∉ _
      rw [vec2_add, smallElements_ex2Semigroup]
      simp only [Set.mem_ofPred_eq, vec2_zero, vec2_one]
      decide
    have hS : vec2 3 4 + ap₁.1 ∈ ex2Semigroup := by
      change vec2 3 4 + vec2 1 2 ∈ ex2Semigroup
      rw [vec2_add, mem_ex2Semigroup_iff]
      simp only [vec2_zero, vec2_one]
      exact ⟨by omega, by decide⟩
    exact semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h34_nz hap1 hnot hS
  have h5_s9 : M.step s₅ ap₂ = s₉ := by
    dsimp only [s₅, s₉]
    rw [SemigroupDFAState.elemOfSmall_eq_elemState]
    refine SemigroupDFAState.ext ?_
    have hsm : vec2 3 4 + ap₂.1 ∈ smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
      change vec2 3 4 + vec2 2 0 ∈ _; rw [vec2_add]; exact vec2_mem_ex6Small (by decide)
    rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
      (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide))) h34_nz hap2 hsm]
    simp [ap₂, vec2_add]
  have hk_k : M.step κ ap₁ = κ := semigroupDFA_step_kappa_of_mem _ _ _ _ hap1
  have hk_chi : M.step κ as₁ = χ := semigroupDFA_step_kappa_of_not_mem _ _ _ _ has1_notP
  have hchi : M.step χ ap₁ = χ := semigroupDFA_step_chi _ _ _ _ _
  have hacc : [as₁, ap₁, ap₂, ap₁] ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, semigroupDFA_start,
      show M.step (SemigroupDFAState.startState ex2Cone MonomialOrder.degLex ex2Semigroup) as₁ = s₁
        from h0_s1,
      DFA.evalFrom_cons, h1_s3, DFA.evalFrom_cons, h3_s6, DFA.evalFrom_singleton, h6_k]
    exact kappaState_mem_semigroupDFA_accept _ _ _ _
  exact ⟨h0_s1, h1_s3, h3_s6, h6_k, h2_s5, h4_s8, h5_k, h5_s9, hk_k, hk_chi, hchi, hacc⟩

private lemma ex6_step_start_small {a b : ℕ} (ha : (a, b) ∈ ex6AlphabetPairs)
    (hsm : (a, b) ∈ ex6SmallPairs) (hne : (a, b) ≠ (0, 0)) :
    (semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P).step
        (SemigroupDFAState.startState ex2Cone MonomialOrder.degLex ex2Semigroup)
        ⟨vec2 a b, vec2_mem_ex6Alphabet ha⟩ =
      SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small hsm) := by
  refine semigroupDFA_step_start_of_smallElements _ _ _ _ (vec2_mem_ex6Small hsm) ?_
  intro h0
  exact hne (Prod.ext (by simpa using DFunLike.congr_fun h0 0)
    (by simpa using DFunLike.congr_fun h0 1))

private lemma ex6_step_start_chi {a b : ℕ} (ha : (a, b) ∈ ex6AlphabetPairs)
    (hnotS : isEx2SB a b = false) :
    (semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P).step
        (SemigroupDFAState.startState ex2Cone MonomialOrder.degLex ex2Semigroup)
        ⟨vec2 a b, vec2_mem_ex6Alphabet ha⟩ =
      SemigroupDFAState.chiState ex2Cone MonomialOrder.degLex ex2Semigroup := by
  refine semigroupDFA_step_start_of_not_mem _ _ _ _ ?_
  intro hmem
  change isEx2SB (vec2 a b 0) (vec2 a b 1) = true at hmem
  simp only [vec2_zero, vec2_one, hnotS] at hmem
  exact absurd hmem (by decide)

private lemma ex6_step_elem_small {qx qy px py : ℕ}
    (hq : (qx, qy) ∈ ex6SmallPairs) (hq0 : (qx, qy) ≠ (0, 0))
    (hp : (px, py) ∈ ex6AlphabetPairs) (hpP : vec2 px py ∈ ex2P)
    (hsum : (qx + px, qy + py) ∈ ex6SmallPairs) :
    (semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P).step
        (SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small hq))
        ⟨vec2 px py, vec2_mem_ex6Alphabet hp⟩ =
      SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small hsum) := by
  rw [SemigroupDFAState.elemOfSmall_eq_elemState]
  refine SemigroupDFAState.ext ?_
  have hq_ne : vec2 qx qy ≠ 0 := fun h ↦
    hq0 (Prod.ext (by simpa using DFunLike.congr_fun h 0)
      (by simpa using DFunLike.congr_fun h 1))
  have hsm : vec2 qx qy + vec2 px py ∈
      smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
    rw [vec2_add]
    exact vec2_mem_ex6Small hsum
  rw [semigroupDFA_step_elem_of_smallElements _ _ _ _
    (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small hq)) hq_ne hpP hsm]
  simp [vec2_add]

private lemma ex6_step_elem_kappa {qx qy px py : ℕ}
    (hq : (qx, qy) ∈ ex6SmallPairs) (hq0 : (qx, qy) ≠ (0, 0))
    (hp : (px, py) ∈ ex6AlphabetPairs) (hpP : vec2 px py ∈ ex2P)
    (hnot_sm : (qx + px, qy + py) ∉ ex6SmallPairs)
    (hS : isEx2SB (qx + px) (qy + py) = true) :
    (semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P).step
        (SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small hq))
        ⟨vec2 px py, vec2_mem_ex6Alphabet hp⟩ =
      SemigroupDFAState.kappaState ex2Cone MonomialOrder.degLex ex2Semigroup := by
  rw [SemigroupDFAState.elemOfSmall_eq_elemState]
  have hq_ne : vec2 qx qy ≠ 0 := fun h ↦
    hq0 (Prod.ext (by simpa using DFunLike.congr_fun h 0)
      (by simpa using DFunLike.congr_fun h 1))
  have hnot : vec2 qx qy + vec2 px py ∉
      smallElements ex2Cone MonomialOrder.degLex ex2Semigroup := by
    rw [vec2_add, smallElements_ex2Semigroup]
    simpa [Set.mem_ofPred_eq] using hnot_sm
  have hinS : vec2 qx qy + vec2 px py ∈ ex2Semigroup := by
    rw [vec2_add, mem_ex2Semigroup_iff]
    simpa [vec2_zero, vec2_one] using isEx2SB_iff.mp hS
  exact semigroupDFA_step_elem_of_not_smallElements_of_mem _ _ _ _
    (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small hq)) hq_ne hpP hnot hinS

private lemma ex6_step_elem_chi {qx qy px py : ℕ}
    (hq : (qx, qy) ∈ ex6SmallPairs) (hq0 : (qx, qy) ≠ (0, 0))
    (hp : (px, py) ∈ ex6AlphabetPairs)
    (hnotS : isEx2SB (qx + px) (qy + py) = false) :
    (semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P).step
        (SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small hq))
        ⟨vec2 px py, vec2_mem_ex6Alphabet hp⟩ =
      SemigroupDFAState.chiState ex2Cone MonomialOrder.degLex ex2Semigroup := by
  rw [SemigroupDFAState.elemOfSmall_eq_elemState]
  have hq_ne : vec2 qx qy ≠ 0 := fun h ↦
    hq0 (Prod.ext (by simpa using DFunLike.congr_fun h 0)
      (by simpa using DFunLike.congr_fun h 1))
  refine semigroupDFA_step_elem_of_not_mem_S _ _ _ _
    (Set.mem_insert_of_mem 0 (vec2_mem_ex6Small hq)) hq_ne ?_
  intro hmem
  change isEx2SB ((vec2 qx qy + vec2 px py) 0) ((vec2 qx qy + vec2 px py) 1) = true at hmem
  simp only [Finsupp.coe_add, Pi.add_apply, vec2_zero, vec2_one, hnotS] at hmem
  exact absurd hmem (by decide)

/-- **Example 6 (complete Table 1 and state $s_9 = (5, 4)$)**: verifies exhaustion of the
12 states of $\Sigma$ (`s₀..s₉, κ, χ`) and 8 alphabet letters of $\mathcal{A}$, all 88 entries of
Table 1 (`\label{tab:TablaEstados}`, including $s_7 = (4, 4)$ and the repaired cell
$f(s_5, p_2) = s_9$), and all 8 transitions out of the repaired state $s_9 = (5, 4)$. -/
theorem ex6_table1_complete :
    let M := semigroupDFA ex2Cone MonomialOrder.degLex ex2Semigroup ex2P
    let s₀ := SemigroupDFAState.startState ex2Cone MonomialOrder.degLex ex2Semigroup
    let κ := SemigroupDFAState.kappaState ex2Cone MonomialOrder.degLex ex2Semigroup
    let χ := SemigroupDFAState.chiState ex2Cone MonomialOrder.degLex ex2Semigroup
    let s₁ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (1, 1) ∈ ex6SmallPairs))
    let s₂ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (2, 2) ∈ ex6SmallPairs))
    let s₃ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (2, 3) ∈ ex6SmallPairs))
    let s₄ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (3, 3) ∈ ex6SmallPairs))
    let s₅ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (3, 4) ∈ ex6SmallPairs))
    let s₆ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (4, 3) ∈ ex6SmallPairs))
    let s₇ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (4, 4) ∈ ex6SmallPairs))
    let s₈ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (4, 5) ∈ ex6SmallPairs))
    let s₉ := SemigroupDFAState.elemOfSmall (vec2_mem_ex6Small (by decide : (5, 4) ∈ ex6SmallPairs))
    let as₁ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 1 1, vec2_mem_ex6Alphabet (by decide)⟩
    let ap₁ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 1 2, vec2_mem_ex6Alphabet (by decide)⟩
    let ap₂ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 2 0, vec2_mem_ex6Alphabet (by decide)⟩
    let as₂ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 2 2, vec2_mem_ex6Alphabet (by decide)⟩
    let as₃ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 2 3, vec2_mem_ex6Alphabet (by decide)⟩
    let as₄ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 3 3, vec2_mem_ex6Alphabet (by decide)⟩
    let as₆ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 4 3, vec2_mem_ex6Alphabet (by decide)⟩
    let as₇ : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P) :=
      ⟨vec2 4 4, vec2_mem_ex6Alphabet (by decide)⟩
    (∀ σ : SemigroupDFAState ex2Cone MonomialOrder.degLex ex2Semigroup,
      σ ∈ [s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, κ, χ]) ∧
    (∀ a : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P),
      a ∈ [as₁, ap₁, ap₂, as₂, as₃, as₄, as₆, as₇]) ∧
    (M.step s₀ as₁ = s₁ ∧ M.step s₀ ap₁ = χ ∧ M.step s₀ ap₂ = χ ∧ M.step s₀ as₂ = s₂ ∧
      M.step s₀ as₃ = s₃ ∧ M.step s₀ as₄ = s₄ ∧ M.step s₀ as₆ = s₆ ∧ M.step s₀ as₇ = s₇) ∧
    (M.step s₁ ap₁ = s₃ ∧ M.step s₁ ap₂ = χ) ∧
    (M.step s₂ ap₁ = s₅ ∧ M.step s₂ ap₂ = χ) ∧
    (M.step s₃ ap₁ = χ ∧ M.step s₃ ap₂ = s₆) ∧
    (M.step s₄ ap₁ = s₈ ∧ M.step s₄ ap₂ = χ) ∧
    (M.step s₅ ap₁ = κ ∧ M.step s₅ ap₂ = s₉) ∧
    (M.step s₆ ap₁ = κ ∧ M.step s₆ ap₂ = χ) ∧
    (M.step s₇ ap₁ = κ ∧ M.step s₇ ap₂ = κ) ∧
    (M.step s₈ ap₁ = κ ∧ M.step s₈ ap₂ = κ) ∧
    (M.step s₉ ap₁ = κ ∧ M.step s₉ ap₂ = κ) ∧
    (∀ s ∈ [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉],
      ∀ a ∈ [as₁, as₂, as₃, as₄, as₆, as₇], M.step s a = χ) ∧
    (M.step κ ap₁ = κ ∧ M.step κ ap₂ = κ ∧
      ∀ a ∈ [as₁, as₂, as₃, as₄, as₆, as₇], M.step κ a = χ) ∧
    (∀ a : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P),
      M.step χ a = χ) := by
  intro M s₀ κ χ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ as₁ ap₁ ap₂ as₂ as₃ as₄ as₆ as₇
  have hap1 : ap₁.1 ∈ ex2P := Set.mem_insert _ _
  have hap2 : ap₂.1 ∈ ex2P := Set.mem_insert_of_mem _ rfl
  have hstates : ∀ σ : SemigroupDFAState ex2Cone MonomialOrder.degLex ex2Semigroup,
      σ ∈ [s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉, κ, χ] := by
    intro σ
    rcases SemigroupDFAState.cases_eq σ with rfl | rfl | ⟨x, hx, rfl⟩
    · simp [κ]
    · simp [χ]
    · rcases Set.mem_insert_iff.mp hx with rfl | hx_sm
      · simp [s₀]
      · rw [smallElements_ex2Semigroup] at hx_sm
        change (x 0, x 1) ∈ ex6SmallPairs at hx_sm
        simp only [ex6SmallPairs, List.mem_cons, List.not_mem_nil, or_false] at hx_sm
        rcases hx_sm with h | h | h | h | h | h | h | h | h | h <;>
          obtain ⟨hx0, hx1⟩ := Prod.mk.inj h
        · have hx_z : x = 0 := by rw [vec2_eta x, hx0, hx1]; simp
          subst hx_z
          simp [s₀]
        · have hx_eq : x = vec2 1 1 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₁ := SemigroupDFAState.ext (by
            dsimp only [s₁]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 2 2 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₂ := SemigroupDFAState.ext (by
            dsimp only [s₂]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 2 3 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₃ := SemigroupDFAState.ext (by
            dsimp only [s₃]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 3 3 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₄ := SemigroupDFAState.ext (by
            dsimp only [s₄]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 3 4 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₅ := SemigroupDFAState.ext (by
            dsimp only [s₅]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 4 3 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₆ := SemigroupDFAState.ext (by
            dsimp only [s₆]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 4 4 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₇ := SemigroupDFAState.ext (by
            dsimp only [s₇]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 4 5 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₈ := SemigroupDFAState.ext (by
            dsimp only [s₈]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
        · have hx_eq : x = vec2 5 4 := by rw [vec2_eta x, hx0, hx1]
          have heq : SemigroupDFAState.elemState hx = s₉ := SemigroupDFAState.ext (by
            dsimp only [s₉]
            simp only [SemigroupDFAState.toState_elemState,
              SemigroupDFAState.toState_elemOfSmall, hx_eq])
          simp [heq]
  have halph : ∀ a : ↥(automatonAlphabet ex2Cone MonomialOrder.degLex ex2Semigroup ex2P),
      a ∈ [as₁, ap₁, ap₂, as₂, as₃, as₄, as₆, as₇] := by
    intro a
    have ha : a.1 ∈ {v : Fin 2 →₀ ℕ | (v 0, v 1) ∈ ex6AlphabetPairs} := by
      rw [← automatonAlphabet_ex2Semigroup]
      exact a.2
    change (a.1 0, a.1 1) ∈ ex6AlphabetPairs at ha
    simp only [ex6AlphabetPairs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h <;>
      obtain ⟨ha0, ha1⟩ := Prod.mk.inj h
    · have heq : a = as₁ := Subtype.ext (by dsimp only [as₁]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = ap₁ := Subtype.ext (by dsimp only [ap₁]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = ap₂ := Subtype.ext (by dsimp only [ap₂]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = as₂ := Subtype.ext (by dsimp only [as₂]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = as₃ := Subtype.ext (by dsimp only [as₃]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = as₄ := Subtype.ext (by dsimp only [as₄]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = as₆ := Subtype.ext (by dsimp only [as₆]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
    · have heq : a = as₇ := Subtype.ext (by dsimp only [as₇]; rw [vec2_eta a.1, ha0, ha1])
      simp [heq]
  have hs_elem : ∀ s ∈ [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉],
      ∃ x, ∃ hx : x ∈ insert 0 (smallElements ex2Cone MonomialOrder.degLex ex2Semigroup),
        x ≠ 0 ∧ s = SemigroupDFAState.elemState hx := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨vec2 1 1, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 2 2, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 2 3, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 3 3, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 3 4, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 4 3, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 4 4, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 4 5, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
    · exact ⟨vec2 5 4, Set.mem_insert_of_mem 0 (vec2_mem_ex6Small (by decide)), by simp,
        SemigroupDFAState.elemOfSmall_eq_elemState _⟩
  have ha_notP : ∀ a ∈ [as₁, as₂, as₃, as₄, as₆, as₇], a.1 ∉ ex2P := by
    intro a ha hmem
    have hmem' : a.1 ∈ ({vec2 1 2, vec2 2 0} : Set (Fin 2 →₀ ℕ)) := ex2P_def ▸ hmem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem' with h | h <;>
      have h0 := DFunLike.congr_fun h 0 <;> have h1 := DFunLike.congr_fun h 1 <;>
      simp [as₁, as₂, as₃, as₄, as₆, as₇] at h0 h1
  refine ⟨hstates, halph,
    ⟨ex6_step_start_small (by decide) (by decide) (by decide),
      ex6_step_start_chi (by decide) (by decide),
      ex6_step_start_chi (by decide) (by decide),
      ex6_step_start_small (by decide) (by decide) (by decide),
      ex6_step_start_small (by decide) (by decide) (by decide),
      ex6_step_start_small (by decide) (by decide) (by decide),
      ex6_step_start_small (by decide) (by decide) (by decide),
      ex6_step_start_small (by decide) (by decide) (by decide)⟩,
    ⟨ex6_step_elem_small (by decide) (by decide) (by decide) hap1 (by decide),
      ex6_step_elem_chi (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨ex6_step_elem_small (by decide) (by decide) (by decide) hap1 (by decide),
      ex6_step_elem_chi (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨ex6_step_elem_chi (by decide) (by decide) (by decide) (by decide),
      ex6_step_elem_small (by decide) (by decide) (by decide) hap2 (by decide)⟩,
    ⟨ex6_step_elem_small (by decide) (by decide) (by decide) hap1 (by decide),
      ex6_step_elem_chi (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨ex6_step_elem_kappa (by decide) (by decide) (by decide) hap1 (by decide) (by decide),
      ex6_step_elem_small (by decide) (by decide) (by decide) hap2 (by decide)⟩,
    ⟨ex6_step_elem_kappa (by decide) (by decide) (by decide) hap1 (by decide) (by decide),
      ex6_step_elem_chi (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨ex6_step_elem_kappa (by decide) (by decide) (by decide) hap1 (by decide) (by decide),
      ex6_step_elem_kappa (by decide) (by decide) (by decide) hap2 (by decide) (by decide)⟩,
    ⟨ex6_step_elem_kappa (by decide) (by decide) (by decide) hap1 (by decide) (by decide),
      ex6_step_elem_kappa (by decide) (by decide) (by decide) hap2 (by decide) (by decide)⟩,
    ⟨ex6_step_elem_kappa (by decide) (by decide) (by decide) hap1 (by decide) (by decide),
      ex6_step_elem_kappa (by decide) (by decide) (by decide) hap2 (by decide) (by decide)⟩,
    fun s hs a ha ↦ ?_,
    ⟨semigroupDFA_step_kappa_of_mem _ _ _ _ hap1,
      semigroupDFA_step_kappa_of_mem _ _ _ _ hap2,
      fun a ha ↦ semigroupDFA_step_kappa_of_not_mem _ _ _ _ (ha_notP a ha)⟩,
    fun a ↦ semigroupDFA_step_chi _ _ _ _ a⟩
  obtain ⟨x, hx, hx0, rfl⟩ := hs_elem s hs
  exact semigroupDFA_step_elem_of_not_mem_P _ _ _ _ hx hx0 (ha_notP a ha)

end Example2AndExample6

section Example18OneDim

/-- The set $P = \{1, 2\} \subset \mathbb{N}$ of Example 18 in `Fin 1 →₀ ℕ`. -/
def ex18P : Set (Fin 1 →₀ ℕ) :=
  {Finsupp.single 0 1, Finsupp.single 0 2}

lemma ex18P_def : ex18P = {Finsupp.single 0 1, Finsupp.single 0 2} := by rfl

/-- Multiplicity $m = 3 \in \mathbb{N}$ of Example 18 in `Fin 1 →₀ ℕ`. -/
def ex18Mult : Fin 1 →₀ ℕ :=
  Finsupp.single 0 3

private def ex18FromNat (k : ℕ) : AddSubmonoid (Fin 1 →₀ ℕ) :=
  match k with
  | 0 => { carrier := {x | x 0 = 0 ∨ 3 ≤ x 0}
           zero_mem' := .inl rfl
           add_mem' {a b} ha hb := by
             rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp <;> omega }
  | 1 => { carrier := {x | x 0 = 0 ∨ x 0 = 3 ∨ 5 ≤ x 0}
           zero_mem' := .inl rfl
           add_mem' {a b} ha hb := by
             rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp <;> omega }
  | 2 => { carrier := {x | x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 6 ∨ 8 ≤ x 0}
           zero_mem' := .inl rfl
           add_mem' {a b} ha hb := by
             rcases ha with ha | ha | ha | ha | ha <;>
               rcases hb with hb | hb | hb | hb | hb <;> simp <;> omega }
  | _ => { carrier := {x | x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 4 ∨ 6 ≤ x 0}
           zero_mem' := .inl rfl
           add_mem' {a b} ha hb := by
             rcases ha with ha | ha | ha | ha <;>
               rcases hb with hb | hb | hb | hb <;> simp <;> omega }

/-- The semigroup $S_3 = \langle 3, 4, 5 \rangle$ of Example 18 (`Csemig_and_automata_arXiv.tex`,
lines 668–686, Figure 5). -/
def ex18S3 : AddSubmonoid (Fin 1 →₀ ℕ) := ex18FromNat 0

/-- The semigroup $R = \langle 3, 5, 7 \rangle$ of Example 18 (`Csemig_and_automata_arXiv.tex`,
lines 668–686, Figure 5). -/
def ex18R : AddSubmonoid (Fin 1 →₀ ℕ) := ex18FromNat 1

/-- The semigroup $R' = \langle 3, 5 \rangle$ of Example 18 (`Csemig_and_automata_arXiv.tex`,
lines 668–686, Figure 5). -/
def ex18R' : AddSubmonoid (Fin 1 →₀ ℕ) := ex18FromNat 2

/-- The semigroup $W = \langle 3, 4 \rangle$ of Example 18 (`Csemig_and_automata_arXiv.tex`,
lines 668–686, Figure 5). -/
def ex18W : AddSubmonoid (Fin 1 →₀ ℕ) := ex18FromNat 3

@[simp]
theorem mem_ex18S3_iff {x : Fin 1 →₀ ℕ} : x ∈ ex18S3 ↔ x 0 = 0 ∨ 3 ≤ x 0 := by rfl

@[simp]
theorem mem_ex18R_iff {x : Fin 1 →₀ ℕ} :
    x ∈ ex18R ↔ x 0 = 0 ∨ x 0 = 3 ∨ 5 ≤ x 0 := by rfl

@[simp]
theorem mem_ex18R'_iff {x : Fin 1 →₀ ℕ} :
    x ∈ ex18R' ↔ x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 6 ∨ 8 ≤ x 0 := by rfl

@[simp]
theorem mem_ex18W_iff {x : Fin 1 →₀ ℕ} :
    x ∈ ex18W ↔ x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 4 ∨ 6 ≤ x 0 := by rfl

/-- **Example 18 (finiteness, lines 668–671)**: $\mathcal{S}(\{1, 2\})_3$ is finite because $3$
is coprime to both $1$ and $2$. -/
theorem finite_ex18 :
    Finite (CPSemigroupWithMultiplicity ⊤ ex18P MonomialOrder.degLex ex18Mult) := by
  have hm0 : ex18Mult ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp [ex18Mult] at this
  rw [ex18P_def]
  rw [finite_cpSemigroupWithMultiplicity_fin_one_iff_coprime
    ((Set.finite_singleton _).insert _) MonomialOrder.degLex hm0]
  intro p hp
  rcases hp with rfl | rfl
  · simp [ex18Mult]
  · simp only [ex18Mult, Fin.isValue, Finsupp.single_eq_same]; decide

private lemma finOne_eq_single (x : Fin 1 →₀ ℕ) : x = Finsupp.single 0 (x 0) := by
  refine Finsupp.ext fun i ↦ ?_
  fin_cases i
  simp

private lemma isCPSemigroupWithMult_ex18_of_pred {S : AddSubmonoid (Fin 1 →₀ ℕ)}
    (hge8 : ∀ k : ℕ, 8 ≤ k → Finsupp.single (0 : Fin 1) k ∈ S)
    (h3 : Finsupp.single (0 : Fin 1) 3 ∈ S)
    (h12 : ∀ x ∈ S, x = 0 ∨ 3 ≤ x 0)
    (hP : ∀ s ∈ S, s ≠ 0 →
      s + Finsupp.single 0 1 ∈ S ∨ s + Finsupp.single 0 2 ∈ S) :
    IsCPSemigroupWithMultiplicity (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) ex18P
      MonomialOrder.degLex ex18Mult S := by
  have hCS : IsCSemigroup ⊤ S := by
    rw [isCSemigroup_iff]
    refine ⟨le_top, (Set.finite_range fun k : Fin 8 ↦
        Finsupp.single (0 : Fin 1) k.1).subset fun x ⟨_, hxS⟩ ↦ ?_⟩
    by_contra hnot
    have hx8 : 8 ≤ x 0 := by
      by_contra hlt
      exact hnot ⟨⟨x 0, by omega⟩, (finOne_eq_single x).symm⟩
    exact hxS (finOne_eq_single x ▸ hge8 (x 0) hx8)
  have hCP : IsCPSemigroup ⊤ ex18P S := by
    rw [isCPSemigroup_iff]
    refine ⟨hCS, fun s hs hs0 ↦ ?_⟩
    rcases hP s hs hs0 with h1 | h2
    · exact ⟨Finsupp.single 0 1, .inl rfl, h1⟩
    · exact ⟨Finsupp.single 0 2, .inr rfl, h2⟩
  have hm_eq : multiplicity MonomialOrder.degLex S = ex18Mult := by
    have hne : S ≠ ⊥ := fun hbot ↦ by
      rw [hbot, AddSubmonoid.mem_bot] at h3
      have h0 := DFunLike.congr_fun h3 0
      simp at h0
    have hm0 : ex18Mult ≠ 0 := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp [ex18Mult] at h0
    have hle1 := multiplicity_le_of_mem MonomialOrder.degLex h3 hm0
    have hle2 : ex18Mult ≼[MonomialOrder.degLex] multiplicity MonomialOrder.degLex S := by
      rcases h12 _ (multiplicity_mem MonomialOrder.degLex hne) with h0 | h3'
      · exact absurd h0 (multiplicity_ne_zero MonomialOrder.degLex hne)
      · by_contra hlt
        have hlt' := (monomialOrder_fin_one_lt_iff MonomialOrder.degLex _ _).mp (not_le.mp hlt)
        simp only [ex18Mult, Finsupp.single_eq_same] at hlt'
        omega
    exact MonomialOrder.degLex.toSyn.injective (le_antisymm hle1 hle2)
  exact isCPSemigroupWithMultiplicity_iff.mpr ⟨hCP, hm_eq⟩

private lemma single_34_mem_of_mem {S : AddSubmonoid (Fin 1 →₀ ℕ)}
    (h3 : Finsupp.single (0 : Fin 1) 3 ∈ S) (h4 : Finsupp.single (0 : Fin 1) 4 ∈ S) :
    ∀ k : ℕ, (k = 0 ∨ k = 3 ∨ k = 4 ∨ 6 ≤ k) → Finsupp.single (0 : Fin 1) k ∈ S := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro (rfl | rfl | rfl | hk6)
    · simp
    · exact h3
    · exact h4
    · rcases Nat.lt_trichotomy k 9 with hk9 | rfl | hk9
      · have hk_cases : k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · rw [show (6 : ℕ) = 3 + 3 from rfl, Finsupp.single_add]; exact add_mem h3 h3
        · rw [show (7 : ℕ) = 3 + 4 from rfl, Finsupp.single_add]; exact add_mem h3 h4
        · rw [show (8 : ℕ) = 4 + 4 from rfl, Finsupp.single_add]; exact add_mem h4 h4
      · rw [show (9 : ℕ) = 6 + 3 from rfl, Finsupp.single_add]
        exact add_mem (ih 6 (by omega) (.inr (.inr (.inr (by omega))))) h3
      · have hprev := ih (k - 3) (by omega) (.inr (.inr (.inr (by omega))))
        have hsum : Finsupp.single (0 : Fin 1) (k - 3) + Finsupp.single 0 3 =
            Finsupp.single 0 k := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (by omega)]
        exact hsum ▸ add_mem hprev h3

private lemma single_35_mem_of_mem {S : AddSubmonoid (Fin 1 →₀ ℕ)}
    (h3 : Finsupp.single (0 : Fin 1) 3 ∈ S) (h5 : Finsupp.single (0 : Fin 1) 5 ∈ S) :
    ∀ k : ℕ, (k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ 8 ≤ k) → Finsupp.single (0 : Fin 1) k ∈ S := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro (rfl | rfl | rfl | rfl | hk8)
    · simp
    · exact h3
    · exact h5
    · rw [show (6 : ℕ) = 3 + 3 from rfl, Finsupp.single_add]; exact add_mem h3 h3
    · rcases Nat.lt_trichotomy k 11 with hk11 | rfl | hk11
      · have hk_cases : k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · rw [show (8 : ℕ) = 3 + 5 from rfl, Finsupp.single_add]; exact add_mem h3 h5
        · rw [show (9 : ℕ) = 6 + 3 from rfl, Finsupp.single_add]
          exact add_mem (ih 6 (by omega) (.inr (.inr (.inr (.inl rfl))))) h3
        · rw [show (10 : ℕ) = 5 + 5 from rfl, Finsupp.single_add]; exact add_mem h5 h5
      · have hprev := ih 8 (by omega) (.inr (.inr (.inr (.inr (by omega)))))
        rw [show (11 : ℕ) = 8 + 3 from rfl, Finsupp.single_add]
        exact add_mem hprev h3
      · have hprev := ih (k - 3) (by omega) (.inr (.inr (.inr (.inr (by omega)))))
        have hsum : Finsupp.single (0 : Fin 1) (k - 3) + Finsupp.single 0 3 =
            Finsupp.single 0 k := by
          rw [← Finsupp.single_add, Nat.sub_add_cancel (by omega)]
        exact hsum ▸ add_mem hprev h3

/-- **Example 18** (`Csemig_and_automata_arXiv.tex`, lines 668–686, Figure 5 `\label{fig:finito}`):
exact 4-element characterization $\mathcal{S}(\{1, 2\})_3 =
\{\langle 3,4,5\rangle, \langle 3,5,7\rangle, \langle 3,5\rangle, \langle 3,4\rangle\}$. -/
theorem ex18_classification (S : AddSubmonoid (Fin 1 →₀ ℕ)) :
    IsCPSemigroupWithMultiplicity ⊤ ex18P MonomialOrder.degLex ex18Mult S ↔
      S = ex18S3 ∨ S = ex18R ∨ S = ex18R' ∨ S = ex18W := by
  constructor
  · intro hS
    have hm_ne : S ≠ ⊥ := ne_bot_of_multiplicity_eq (fun h ↦ by
      have := DFunLike.congr_fun h 0; simp [ex18Mult] at this) hS.multiplicity_eq
    have h3 : Finsupp.single (0 : Fin 1) 3 ∈ S := by
      have hm := multiplicity_mem MonomialOrder.degLex hm_ne
      rwa [hS.multiplicity_eq] at hm
    have h12 : ∀ x ∈ S, x = 0 ∨ 3 ≤ x 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · exact .inl hx0
      · right
        have hle := multiplicity_le_of_mem MonomialOrder.degLex hx hx0
        rw [hS.multiplicity_eq] at hle
        by_contra hlt
        have hlt' := (monomialOrder_fin_one_lt_iff MonomialOrder.degLex x ex18Mult).mpr (by
          simp only [ex18Mult, Finsupp.single_eq_same]; omega)
        exact not_lt_of_ge hle hlt'
    have h3_ne0 : Finsupp.single (0 : Fin 1) 3 ≠ 0 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    obtain ⟨p, hpP, hpS⟩ := hS.isCPSemigroup.exists_add_mem h3 h3_ne0
    have h45 : Finsupp.single (0 : Fin 1) 4 ∈ S ∨ Finsupp.single (0 : Fin 1) 5 ∈ S := by
      rw [ex18P, Set.mem_insert_iff, Set.mem_singleton_iff] at hpP
      rcases hpP with rfl | rfl
      · left; rw [show (4 : ℕ) = 3 + 1 from rfl, Finsupp.single_add]; exact hpS
      · right; rw [show (5 : ℕ) = 3 + 2 from rfl, Finsupp.single_add]; exact hpS
    by_cases h4 : Finsupp.single (0 : Fin 1) 4 ∈ S
    · have h34_in := single_34_mem_of_mem h3 h4
      by_cases h5 : Finsupp.single (0 : Fin 1) 5 ∈ S
      · left
        apply SetLike.coe_injective
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe]
        constructor
        · intro hx
          rcases h12 x hx with rfl | h3'
          · exact .inl rfl
          · exact .inr h3'
        · intro hx
          change x 0 = 0 ∨ 3 ≤ x 0 at hx
          rcases hx with hx0 | h3'
          · rw [finOne_eq_single x, hx0]; simp
          · by_cases hx5 : x 0 = 5
            · exact (finOne_eq_single x).symm ▸ (hx5 ▸ h5)
            · exact (finOne_eq_single x).symm ▸ h34_in (x 0) (by omega)
      · right; right; right
        apply SetLike.coe_injective
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe]
        constructor
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 4 ∨ 6 ≤ x 0
          rcases h12 x hx with rfl | h3'
          · exact .inl rfl
          · by_contra hnot
            have hx5 : x 0 = 5 := by omega
            exact h5 (hx5 ▸ finOne_eq_single x ▸ hx)
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 4 ∨ 6 ≤ x 0 at hx
          exact (finOne_eq_single x).symm ▸ h34_in (x 0) hx
    · have h5 : Finsupp.single (0 : Fin 1) 5 ∈ S := h45.resolve_left h4
      have h35_in := single_35_mem_of_mem h3 h5
      by_cases h7 : Finsupp.single (0 : Fin 1) 7 ∈ S
      · right; left
        apply SetLike.coe_injective
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe]
        constructor
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ 5 ≤ x 0
          rcases h12 x hx with rfl | h3'
          · exact .inl rfl
          · by_contra hnot
            have hx4 : x 0 = 4 := by omega
            exact h4 (hx4 ▸ finOne_eq_single x ▸ hx)
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ 5 ≤ x 0 at hx
          by_cases hx7 : x 0 = 7
          · exact (finOne_eq_single x).symm ▸ (hx7 ▸ h7)
          · exact (finOne_eq_single x).symm ▸ h35_in (x 0) (by omega)
      · right; right; left
        apply SetLike.coe_injective
        ext x
        rw [SetLike.mem_coe, SetLike.mem_coe]
        constructor
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 6 ∨ 8 ≤ x 0
          rcases h12 x hx with rfl | h3'
          · exact .inl rfl
          · by_contra hnot
            have hx47 : x 0 = 4 ∨ x 0 = 7 := by omega
            rcases hx47 with hx4 | hx7
            · exact h4 (hx4 ▸ finOne_eq_single x ▸ hx)
            · exact h7 (hx7 ▸ finOne_eq_single x ▸ hx)
        · intro hx
          change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 6 ∨ 8 ≤ x 0 at hx
          exact (finOne_eq_single x).symm ▸ h35_in (x 0) hx
  · rintro (rfl | rfl | rfl | rfl)
    · refine isCPSemigroupWithMult_ex18_of_pred (fun k hk ↦ .inr (by simp; omega))
        (.inr (by simp)) (fun x hx ↦ ?_) (fun s hs hs0 ↦ .inl ?_)
      · change x 0 = 0 ∨ 3 ≤ x 0 at hx
        rcases hx with h0 | h3
        · exact .inl ((finOne_eq_single x).trans (by simp [h0]))
        · exact .inr h3
      · change s 0 = 0 ∨ 3 ≤ s 0 at hs
        rcases hs with h0 | h3
        · exact (hs0 ((finOne_eq_single s).trans (by simp [h0]))).elim
        · exact .inr (by simp; omega)
    · refine isCPSemigroupWithMult_ex18_of_pred (fun k hk ↦ .inr (.inr (by simp; omega)))
        (.inr (.inl (by simp))) (fun x hx ↦ ?_) (fun s hs hs0 ↦ ?_)
      · change x 0 = 0 ∨ x 0 = 3 ∨ 5 ≤ x 0 at hx
        rcases hx with h0 | h3 | h5
        · exact .inl ((finOne_eq_single x).trans (by simp [h0]))
        · exact .inr (by omega)
        · exact .inr (by omega)
      · change s 0 = 0 ∨ s 0 = 3 ∨ 5 ≤ s 0 at hs
        rcases hs with h0 | h3 | h5
        · exact (hs0 ((finOne_eq_single s).trans (by simp [h0]))).elim
        · exact .inr (.inr (.inr (by simp [h3])))
        · exact .inl (.inr (.inr (by simp; omega)))
    · refine isCPSemigroupWithMult_ex18_of_pred
        (fun k hk ↦ .inr (.inr (.inr (.inr (by simp; omega)))))
        (.inr (.inl (by simp))) (fun x hx ↦ ?_) (fun s hs hs0 ↦ ?_)
      · change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 5 ∨ x 0 = 6 ∨ 8 ≤ x 0 at hx
        rcases hx with h0 | h3 | h5 | h6 | h8
        · exact .inl ((finOne_eq_single x).trans (by simp [h0]))
        · exact .inr (by omega)
        · exact .inr (by omega)
        · exact .inr (by omega)
        · exact .inr (by omega)
      · change s 0 = 0 ∨ s 0 = 3 ∨ s 0 = 5 ∨ s 0 = 6 ∨ 8 ≤ s 0 at hs
        rcases hs with h0 | h3 | h5 | h6 | h8
        · exact (hs0 ((finOne_eq_single s).trans (by simp [h0]))).elim
        · exact .inr (.inr (.inr (.inl (by simp [h3]))))
        · exact .inl (.inr (.inr (.inr (.inl (by simp [h5])))))
        · exact .inr (.inr (.inr (.inr (.inr (by simp [h6])))))
        · exact .inl (.inr (.inr (.inr (.inr (by simp; omega)))))
    · refine isCPSemigroupWithMult_ex18_of_pred
        (fun k hk ↦ .inr (.inr (.inr (by simp; omega))))
        (.inr (.inl (by simp))) (fun x hx ↦ ?_) (fun s hs hs0 ↦ ?_)
      · change x 0 = 0 ∨ x 0 = 3 ∨ x 0 = 4 ∨ 6 ≤ x 0 at hx
        rcases hx with h0 | h3 | h4 | h6
        · exact .inl ((finOne_eq_single x).trans (by simp [h0]))
        · exact .inr (by omega)
        · exact .inr (by omega)
        · exact .inr (by omega)
      · change s 0 = 0 ∨ s 0 = 3 ∨ s 0 = 4 ∨ 6 ≤ s 0 at hs
        rcases hs with h0 | h3 | h4 | h6
        · exact (hs0 ((finOne_eq_single s).trans (by simp [h0]))).elim
        · exact .inl (.inr (.inr (.inl (by simp [h3]))))
        · exact .inr (.inr (.inr (.inr (by simp [h4]))))
        · exact .inl (.inr (.inr (.inr (by simp; omega))))

end Example18OneDim

end Papers.arxiv_2510_13612
