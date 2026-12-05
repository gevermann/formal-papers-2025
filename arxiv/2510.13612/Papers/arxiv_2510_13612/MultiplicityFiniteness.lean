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

public import Papers.arxiv_2510_13612.TwoDimCones

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finiteness Dichotomy for Affine $P$-Semigroups with Fixed Multiplicity

This module formalizes the first part of Section 5 (`\label{Sec5}`,
`Csemig_and_automata_arXiv.tex` lines 627–650) of J. I. Farrán, J. C. Rosales, R. Tapia-Ramos,
and A. Vigneron-Tenorio, *On some affine semigroups characterized by a finite-state automata*
(`arXiv:2510.13612v1`), under standard Lean axioms.

Given an integer cone $\mathcal{C} \le \mathbb{N}^d$, a set $P \subseteq \mathbb{N}^d$, a
monomial order $\preceq$, and a nonzero cone element $m \in \mathcal{C} \setminus \{0\}$, we
define the family $\mathcal{S}(P)_m$ (`CPSemigroupWithMultiplicity C P ord m`) and prove:
1. Repaired $\widetilde{S}_a'$ construction (`multiplicityTailSubmonoid`) showing that
   $\mathcal{S}(P)_m$ is infinite whenever $\langle m, p \rangle$ is not a $\mathcal{C}$-semigroup
   for some $p \in P \cap \mathcal{C}$, together with a counterexample to the literal deletion
   formula of line 629 when $m$ is a multiple of $p$.
2. Dimension $d \ge 3$ (`infinite_cpSemigroupWithMultiplicity_of_three_le_dim`): $\langle m, p
   \rangle$ is never a $\mathcal{C}$-semigroup for full-dimensional cones, so $\mathcal{S}(P)_m$
   is always infinite.
3. Dimension $d = 2$ (`isCSemigroup_closure_pair_iff_eq_fin_two`,
   `infinite_cpSemigroupWithMultiplicity_of_fin_two`): $\langle m, p \rangle$ is a
   $\mathcal{C}$-semigroup iff $\langle m, p \rangle = \mathcal{C}$, yet $\mathcal{S}(P)_m$ is
   still unconditionally infinite, disproving the prose equivalence of line 635.
4. Dimension $d = 1$ (Proposition 16, `finite_cpSemigroupWithMultiplicity_fin_one_iff`):
   $\mathcal{S}(P)_m$ is finite iff $\langle m, p \rangle$ is a numerical semigroup for every
   $p \in P$ (equivalently $\gcd(m, p) = 1$).

## Main declarations

- `Papers.arxiv_2510_13612.IsCPSemigroupWithMultiplicity`,
  `Papers.arxiv_2510_13612.CPSemigroupWithMultiplicity`,
  `Papers.arxiv_2510_13612.multiplicityCPSemigroupRoot`.
- `Papers.arxiv_2510_13612.multiplicityTailSubmonoid`,
  `Papers.arxiv_2510_13612.infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup`,
  `Papers.arxiv_2510_13612.literalMultiplicityTail_not_mem_of_nsmul_eq`.
- `Papers.arxiv_2510_13612.infinite_cpSemigroupWithMultiplicity_of_three_le_dim`,
  `Papers.arxiv_2510_13612.isCSemigroup_closure_pair_iff_eq_fin_two`,
  `Papers.arxiv_2510_13612.infinite_cpSemigroupWithMultiplicity_of_fin_two`,
  `Papers.arxiv_2510_13612.line635_fin_two_finiteness_counterexample`.
- `Papers.arxiv_2510_13612.finite_cpSemigroupWithMultiplicity_fin_one_iff`,
  `Papers.arxiv_2510_13612.finite_cpSemigroupWithMultiplicity_fin_one_iff_coprime`.

## Source correspondence

- Section 5 (`\label{Sec5}`, `Csemig_and_automata_arXiv.tex` lines 627–637):
  `IsCPSemigroupWithMultiplicity`, `CPSemigroupWithMultiplicity`, `multiplicityCPSemigroupRoot`,
  `multiplicityTailSubmonoid`, `infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup`,
  `infinite_cpSemigroupWithMultiplicity_of_three_le_dim`,
  `isCSemigroup_closure_pair_iff_eq_fin_two`, `infinite_cpSemigroupWithMultiplicity_of_fin_two`.
- Section 5, Proposition 16 (lines 638–649):
  `finite_cpSemigroupWithMultiplicity_fin_one_iff`,
  `finite_cpSemigroupWithMultiplicity_fin_one_iff_coprime`.

## Formalization Notes

- Section 5, line 629: defining $\widetilde{S}_a' = \widetilde{S}_a \setminus \{p, 2p, \dots,
  (k-1)p\}$ with $kp \succ m$ removes $m$ itself whenever $m = jp$ for $j \ge 2$, violating
  $\mathrm{m}(\widetilde{S}_a') = m$ (`literalMultiplicityTail_not_mem_of_nsmul_eq`). Removing only
  $\{jp \mid 1 \le j,\, jp \prec m\}$ preserves $\widetilde{S}_a' \in \mathcal{S}(P)_m$
  (`mem_multiplicityTailSubmonoid_iff_sdiff_nsmul_lt`).
- Section 5, line 635: finiteness of $\mathcal{S}(P)_m$ is not equivalent to whether $\langle m,
  p \rangle$ is a $\mathcal{C}$-semigroup when $d = 2$; $\mathcal{S}(P)_m$ is always infinite for
  full-dimensional 2D cones (`infinite_cpSemigroupWithMultiplicity_of_fin_two`,
  `line635_fin_two_finiteness_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped MonomialOrder

private lemma mon_eq_of_le_of_le {d : ℕ} {ord : MonomialOrder (Fin d)} {x y : Fin d →₀ ℕ}
    (h1 : x ≼[ord] y) (h2 : y ≼[ord] x) : x = y :=
  ord.toSyn.injective (le_antisymm h1 h2)

private lemma mon_le_add_right {d : ℕ} {ord : MonomialOrder (Fin d)} (x s : Fin d →₀ ℕ) :
    x ≼[ord] x + s := by
  rw [map_add]
  exact le_add_of_nonneg_right (ord.zero_le (ord.toSyn s))

private lemma mon_le_add_left {d : ℕ} {ord : MonomialOrder (Fin d)} (s x : Fin d →₀ ℕ) :
    x ≼[ord] s + x := by
  rw [add_comm]
  exact mon_le_add_right x s

private lemma nsmul_ne_zero_of_ne_zero {d : ℕ} {k : ℕ} (hk : 1 ≤ k) {p : Fin d →₀ ℕ}
    (hp0 : p ≠ 0) : k • p ≠ 0 := by
  intro h0
  have hdeg := congrArg totalDeg h0
  rw [totalDeg_nsmul, totalDeg_zero] at hdeg
  rcases mul_eq_zero.mp hdeg with hk0 | hpdeg
  · omega
  · exact hp0 (totalDeg_eq_zero_iff.mp hpdeg)

section FamilyAndRoot

/-- Predicate expressing membership $S \in \mathcal{S}(P)_m$: $S$ is a $\mathcal{C}$-semigroup
that is a $P$-semigroup with multiplicity `multiplicity ord S = m`
(`Csemig_and_automata_arXiv.tex`, Section 5, line 627). -/
def IsCPSemigroupWithMultiplicity {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  IsCPSemigroup C P S ∧ multiplicity ord S = m

lemma isCPSemigroupWithMultiplicity_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    IsCPSemigroupWithMultiplicity C P ord m S =
      (IsCPSemigroup C P S ∧ multiplicity ord S = m) := by
  rfl

@[simp, grind =]
theorem isCPSemigroupWithMultiplicity_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsCPSemigroupWithMultiplicity C P ord m S ↔
      IsCPSemigroup C P S ∧ multiplicity ord S = m := by
  rfl

theorem IsCPSemigroupWithMultiplicity.isCPSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithMultiplicity C P ord m S) :
    IsCPSemigroup C P S :=
  h.1

theorem IsCPSemigroupWithMultiplicity.isCSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithMultiplicity C P ord m S) :
    IsCSemigroup C S :=
  h.1.isCSemigroup

theorem IsCPSemigroupWithMultiplicity.multiplicity_eq {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (h : IsCPSemigroupWithMultiplicity C P ord m S) :
    multiplicity ord S = m :=
  h.2

theorem ne_bot_of_multiplicity_eq {d : ℕ} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hm0 : m ≠ 0) (hm : multiplicity ord S = m) :
    S ≠ ⊥ := by
  intro hbot
  rw [hbot, multiplicity_bot] at hm
  exact hm0 hm.symm

/-- The family $\mathcal{S}(P)_m$ of all $\mathcal{C}$-semigroups that are $P$-semigroups with
multiplicity `m` (`Csemig_and_automata_arXiv.tex`, Section 5, line 627). -/
abbrev CPSemigroupWithMultiplicity {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) : Type :=
  {S : AddSubmonoid (Fin d →₀ ℕ) // IsCPSemigroupWithMultiplicity C P ord m S}

theorem isCPSemigroupWithMultiplicity_multiplicityRoot {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ C).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    IsCPSemigroupWithMultiplicity C P ord m (multiplicityRoot C ord m) :=
  ⟨isCPSemigroup_multiplicityRoot hfis hPC m, multiplicity_multiplicityRoot hmC hm0⟩

/-- The root vertex $S_m = \{x \in \mathcal{C} \mid m \preceq x\} \cup \{0\}$ in
`CPSemigroupWithMultiplicity C P ord m`. -/
def multiplicityCPSemigroupRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ) (hfis : HasFiniteInitialSegments C ord)
    (hPC : (P ∩ C).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0) :
    CPSemigroupWithMultiplicity C P ord m :=
  ⟨multiplicityRoot C ord m, isCPSemigroupWithMultiplicity_multiplicityRoot hfis hPC hmC hm0⟩

lemma multiplicityCPSemigroupRoot_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ C).Nonempty) (hmC : m ∈ C)
    (hm0 : m ≠ 0) :
    multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0 =
      ⟨multiplicityRoot C ord m,
        isCPSemigroupWithMultiplicity_multiplicityRoot hfis hPC hmC hm0⟩ := by
  rfl

@[simp]
theorem coe_multiplicityCPSemigroupRoot {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (P : Set (Fin d →₀ ℕ)) (ord : MonomialOrder (Fin d)) (m : Fin d →₀ ℕ)
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ C).Nonempty) (hmC : m ∈ C)
    (hm0 : m ≠ 0) :
    (multiplicityCPSemigroupRoot C P ord m hfis hPC hmC hm0 : AddSubmonoid (Fin d →₀ ℕ)) =
      multiplicityRoot C ord m := by
  rfl

theorem le_multiplicityRoot_of_mem {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    (S : CPSemigroupWithMultiplicity C P ord m) : S.1 ≤ multiplicityRoot C ord m :=
  le_multiplicityRoot_of_multiplicity_eq S.2.isCSemigroup S.2.multiplicity_eq

theorem ne_cone_of_ne_multiplicityRoot {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m : Fin d →₀ ℕ}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCPSemigroupWithMultiplicity C P ord m S)
    (hne : S ≠ multiplicityRoot C ord m) : S ≠ C := by
  intro hC
  apply hne
  refine le_antisymm (le_multiplicityRoot_of_multiplicity_eq hS.isCSemigroup hS.multiplicity_eq) ?_
  rw [hC]
  intro x hx
  rcases (mem_multiplicityRoot_iff (m := ord)).mp hx with rfl | ⟨hxC, _⟩
  · exact zero_mem _
  · exact hxC

/-- For any $S \in \mathcal{S}(P)_m$ with $S \ne S_m$, we have $m \prec \mathrm{Fb}(S)$
(`Csemig_and_automata_arXiv.tex`, Section 5, line 651). -/
theorem multiplicity_lt_frobeniusElem_of_ne_multiplicityRoot {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} (hm0 : m ≠ 0)
    (hS : IsCPSemigroupWithMultiplicity C P ord m S) (hne : S ≠ multiplicityRoot C ord m) :
    m ≺[ord] frobeniusElem C ord S := by
  have hle_root : S ≤ multiplicityRoot C ord m :=
    le_multiplicityRoot_of_multiplicity_eq hS.isCSemigroup hS.multiplicity_eq
  have hex : ∃ g ∈ multiplicityRoot C ord m, g ∉ S := by
    by_contra hno
    push Not at hno
    exact hne (le_antisymm hle_root hno)
  obtain ⟨g, hg_root, hg_notS⟩ := hex
  have hg0 : g ≠ 0 := fun h0 ↦ hg_notS (h0 ▸ zero_mem S)
  obtain ⟨hgC, hmg⟩ := ((mem_multiplicityRoot_iff (m := ord)).mp hg_root).resolve_left hg0
  have hS_ne_bot : S ≠ ⊥ := ne_bot_of_multiplicity_eq hm0 hS.multiplicity_eq
  have hm_mem : m ∈ S := hS.multiplicity_eq ▸ multiplicity_mem ord hS_ne_bot
  have hmg_lt : m ≺[ord] g := lt_of_le_of_ne hmg fun heq ↦
    hg_notS ((ord.toSyn.injective heq) ▸ hm_mem)
  exact lt_of_lt_of_le hmg_lt
    (le_frobeniusElem_of_mem_gaps hS.isCSemigroup (mem_gaps_iff.mpr ⟨hgC, hg_notS⟩))

end FamilyAndRoot

section TailConstructionAndErratum

/-- Repaired $\widetilde{S}_a' = \{0\} \cup \{x \in \mathcal{C} \cap \langle m, p \rangle \mid
m \preceq x\} \cup \{x \in \mathcal{C} \mid a \prec x\}$, removing from $\langle m, p \rangle$
only those positive multiples $j p$ strictly below $m$ (`Csemig_and_automata_arXiv.tex`,
line 629). -/
def multiplicityTailSubmonoid {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m p a : Fin d →₀ ℕ) : AddSubmonoid (Fin d →₀ ℕ) where
  carrier :=
    {x | x = 0 ∨
      (x ∈ C ∧ x ∈ AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ∧ m ≼[ord] x) ∨
      (x ∈ C ∧ a ≺[ord] x)}
  zero_mem' := .inl rfl
  add_mem' {x y} hx hy := by
    rcases hx with rfl | ⟨hxC, hx_cl, hmx⟩ | ⟨hxC, hax⟩
    · simpa using hy
    · rcases hy with rfl | ⟨hyC, hy_cl, _⟩ | ⟨hyC, hay⟩
      · simpa using Or.inr (.inl ⟨hxC, hx_cl, hmx⟩)
      · exact .inr (.inl ⟨add_mem hxC hyC, add_mem hx_cl hy_cl,
          le_trans hmx (mon_le_add_right x y)⟩)
      · exact .inr (.inr ⟨add_mem hxC hyC, lt_of_lt_of_le hay (mon_le_add_left x y)⟩)
    · rcases hy with rfl | ⟨hyC, _, _⟩ | ⟨hyC, _⟩
      · simpa using Or.inr (.inr ⟨hxC, hax⟩)
      · exact .inr (.inr ⟨add_mem hxC hyC, lt_of_lt_of_le hax (mon_le_add_right x y)⟩)
      · exact .inr (.inr ⟨add_mem hxC hyC, lt_of_lt_of_le hax (mon_le_add_right x y)⟩)

lemma multiplicityTailSubmonoid_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ))
    (ord : MonomialOrder (Fin d)) (m p a : Fin d →₀ ℕ) :
    (multiplicityTailSubmonoid C ord m p a : Set (Fin d →₀ ℕ)) =
      {x | x = 0 ∨
        (x ∈ C ∧ x ∈ AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ∧ m ≼[ord] x) ∨
        (x ∈ C ∧ a ≺[ord] x)} := by
  rfl

@[simp, grind =]
theorem mem_multiplicityTailSubmonoid_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {ord : MonomialOrder (Fin d)} {m p a x : Fin d →₀ ℕ} :
    x ∈ multiplicityTailSubmonoid C ord m p a ↔
      x = 0 ∨
        (x ∈ C ∧ x ∈ AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ∧ m ≼[ord] x) ∨
        (x ∈ C ∧ a ≺[ord] x) := by
  rfl

private lemma mem_closure_pair_iff {d : ℕ} {m p x : Fin d →₀ ℕ} :
    x ∈ AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ↔
      ∃ c k : ℕ, x = c • m + k • p := by
  constructor
  · intro hx
    refine AddSubmonoid.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ hx
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact ⟨1, 0, by simp⟩
      · rw [Set.mem_singleton_iff.mp hy']
        exact ⟨0, 1, by simp⟩
    · rintro _ _ _ _ ⟨c₁, k₁, rfl⟩ ⟨c₂, k₂, rfl⟩
      exact ⟨c₁ + c₂, k₁ + k₂, by
        simp only [add_nsmul]
        abel⟩
  · rintro ⟨c, k, rfl⟩
    exact add_mem
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert _ _)) c)
      (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)) k)

/-- Exact equivalence between `multiplicityTailSubmonoid` and the repaired set
$\{0\} \cup (\langle m, p \rangle \setminus \{j p \mid 1 \le j,\, j p \prec m\}) \cup
\{x \in \mathcal{C} \mid a \prec x\}$ (`Csemig_and_automata_arXiv.tex`, line 629). -/
theorem mem_multiplicityTailSubmonoid_iff_sdiff_nsmul_lt {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m p a x : Fin d →₀ ℕ} (hmC : m ∈ C) (hpC : p ∈ C) :
    x ∈ multiplicityTailSubmonoid C ord m p a ↔
      x = 0 ∨
        (x ∈ AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ∧
          ¬ ∃ j : ℕ, 1 ≤ j ∧ x = j • p ∧ x ≺[ord] m) ∨
        (x ∈ C ∧ a ≺[ord] x) := by
  have hclC : AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ≤ C := by
    rw [AddSubmonoid.closure_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact hmC
    · rw [Set.mem_singleton_iff.mp hy']; exact hpC
  rw [mem_multiplicityTailSubmonoid_iff]
  constructor
  · rintro (rfl | ⟨_, hx_cl, hmx⟩ | htail)
    · exact .inl rfl
    · exact .inr (.inl ⟨hx_cl, fun ⟨_, _, _, hlt⟩ ↦ not_lt_of_ge hmx hlt⟩)
    · exact .inr (.inr htail)
  · rintro (rfl | ⟨hx_cl, hnot⟩ | htail)
    · exact .inl rfl
    · by_cases hx0 : x = 0
      · exact .inl hx0
      · obtain ⟨c, k, rfl⟩ := mem_closure_pair_iff.mp hx_cl
        refine .inr (.inl ⟨hclC hx_cl, hx_cl, ?_⟩)
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · simp only [zero_nsmul, zero_add] at hx0 ⊢
          have hk : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · exact absurd (zero_nsmul p) hx0
            · exact hk_pos
          by_contra hlt
          exact hnot ⟨k, hk, by simp, not_le.mp (by simpa using hlt)⟩
        · have hm_le_cm : m ≼[ord] c • m := by
            obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
            rw [succ_nsmul]
            exact mon_le_add_left (c' • m) m
          exact le_trans hm_le_cm (mon_le_add_right (c • m) (k • p))
    · exact .inr (.inr htail)

theorem isCSemigroup_multiplicityTailSubmonoid {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {ord : MonomialOrder (Fin d)} {m p a : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C ord) :
    IsCSemigroup C (multiplicityTailSubmonoid C ord m p a) := by
  rw [isCSemigroup_iff]
  refine ⟨fun x hx ↦ ?_,
    ((hasFiniteInitialSegments_iff.mp hfis a).insert a).subset fun x ⟨hxC, hxS⟩ ↦ ?_⟩
  · rcases (mem_multiplicityTailSubmonoid_iff (ord := ord)).mp hx with
      rfl | ⟨hxC, _, _⟩ | ⟨hxC, _⟩
    · exact zero_mem C
    · exact hxC
    · exact hxC
  · by_cases hxa : a ≺[ord] x
    · exact absurd ((mem_multiplicityTailSubmonoid_iff (ord := ord)).mpr (.inr (.inr ⟨hxC, hxa⟩)))
        hxS
    · rcases lt_or_eq_of_le (not_lt.mp hxa) with hlt | heq
      · exact Set.mem_insert_of_mem a ⟨hxC, hlt⟩
      · exact Set.mem_insert_iff.mpr (.inl (ord.toSyn.injective heq))

theorem isCPSemigroup_multiplicityTailSubmonoid {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)} {m p a : Fin d →₀ ℕ}
    (hfis : HasFiniteInitialSegments C ord) (hpP : p ∈ P) (hpC : p ∈ C) :
    IsCPSemigroup C P (multiplicityTailSubmonoid C ord m p a) := by
  rw [isCPSemigroup_iff]
  refine ⟨isCSemigroup_multiplicityTailSubmonoid hfis, fun s hs hs0 ↦ ?_⟩
  refine ⟨p, hpP, (mem_multiplicityTailSubmonoid_iff (ord := ord)).mpr ?_⟩
  rcases (mem_multiplicityTailSubmonoid_iff (ord := ord)).mp hs with
    rfl | ⟨hsC, hs_cl, hms⟩ | ⟨hsC, has⟩
  · exact (hs0 rfl).elim
  · exact .inr (.inl ⟨add_mem hsC hpC,
      add_mem hs_cl (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ rfl)),
      le_trans hms (mon_le_add_right s p)⟩)
  · exact .inr (.inr ⟨add_mem hsC hpC, lt_of_lt_of_le has (mon_le_add_right s p)⟩)

theorem multiplicity_multiplicityTailSubmonoid {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {ord : MonomialOrder (Fin d)} {m p a : Fin d →₀ ℕ} (hmC : m ∈ C) (hm0 : m ≠ 0)
    (hma : m ≼[ord] a) :
    multiplicity ord (multiplicityTailSubmonoid C ord m p a) = m := by
  have hm_mem : m ∈ multiplicityTailSubmonoid C ord m p a :=
    (mem_multiplicityTailSubmonoid_iff (ord := ord)).mpr
      (.inr (.inl ⟨hmC, AddSubmonoid.subset_closure (Set.mem_insert _ _), le_rfl⟩))
  have hne : multiplicityTailSubmonoid C ord m p a ≠ ⊥ := by
    intro hbot
    rw [hbot, AddSubmonoid.mem_bot] at hm_mem
    exact hm0 hm_mem
  have hm1 := multiplicity_le_of_mem ord hm_mem hm0
  have hm2 : m ≼[ord] multiplicity ord (multiplicityTailSubmonoid C ord m p a) := by
    rcases (mem_multiplicityTailSubmonoid_iff (ord := ord)).mp (multiplicity_mem ord hne) with
      h0 | ⟨_, _, hle⟩ | ⟨_, hlt⟩
    · exact absurd h0 (multiplicity_ne_zero ord hne)
    · exact hle
    · exact le_of_lt (lt_of_le_of_lt hma hlt)
  exact mon_eq_of_le_of_le hm1 hm2

/-- **General infinitude criterion** (`Csemig_and_automata_arXiv.tex`, Section 5, line 635):
if there exists $p \in P \cap \mathcal{C}$ such that $\langle m, p \rangle$ is not a
$\mathcal{C}$-semigroup, then $\mathcal{S}(P)_m$ is infinite. -/
theorem infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m p : Fin d →₀ ℕ} (hfis : HasFiniteInitialSegments C ord) (hpP : p ∈ P) (hpC : p ∈ C)
    (hmC : m ∈ C) (hm0 : m ≠ 0)
    (hnot : ¬ IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)))) :
    Infinite (CPSemigroupWithMultiplicity C P ord m) := by
  have hclC : AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) ≤ C := by
    rw [AddSubmonoid.closure_le]
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact hmC
    · rw [Set.mem_singleton_iff.mp hy']; exact hpC
  have hinf_gaps : ((C : Set (Fin d →₀ ℕ)) \
      (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ))).Infinite := by
    intro hfin
    exact hnot (isCSemigroup_iff.mpr ⟨hclC, hfin⟩)
  let tailGaps : Set (Fin d →₀ ℕ) :=
    ((C : Set (Fin d →₀ ℕ)) \
        (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ))) \
      insert m {x ∈ C | x ≺[ord] m}
  have hinf_tail : tailGaps.Infinite :=
    hinf_gaps.sdiff ((hasFiniteInitialSegments_iff.mp hfis m).insert m)
  have hinf_sub : Infinite tailGaps := hinf_tail.to_subtype
  let φ : tailGaps → CPSemigroupWithMultiplicity C P ord m := fun a ↦
    ⟨multiplicityTailSubmonoid C ord m p a.1,
      ⟨isCPSemigroup_multiplicityTailSubmonoid hfis hpP hpC,
        multiplicity_multiplicityTailSubmonoid hmC hm0 (by
          have ha_not : a.1 ∉ insert m {x ∈ C | x ≺[ord] m} := a.2.2
          by_contra hlt
          exact ha_not (Set.mem_insert_of_mem m ⟨a.2.1.1, not_le.mp hlt⟩))⟩⟩
  refine Infinite.of_injective φ fun a₁ a₂ hEq ↦ ?_
  have hsub : multiplicityTailSubmonoid C ord m p a₁.1 =
      multiplicityTailSubmonoid C ord m p a₂.1 :=
    congrArg Subtype.val hEq
  rcases lt_trichotomy (ord.toSyn a₁.1) (ord.toSyn a₂.1) with hlt | heq | hgt
  · have ha2_in : a₂.1 ∈ multiplicityTailSubmonoid C ord m p a₁.1 :=
      (mem_multiplicityTailSubmonoid_iff (ord := ord)).mpr (.inr (.inr ⟨a₂.2.1.1, hlt⟩))
    rw [hsub] at ha2_in
    exfalso
    rcases (mem_multiplicityTailSubmonoid_iff (ord := ord)).mp ha2_in with
      h0 | ⟨_, hcl, _⟩ | ⟨_, hlt2⟩
    · exact a₂.2.1.2 (h0 ▸ zero_mem _)
    · exact a₂.2.1.2 hcl
    · exact lt_irrefl _ hlt2
  · exact Subtype.ext (ord.toSyn.injective heq)
  · have ha1_in : a₁.1 ∈ multiplicityTailSubmonoid C ord m p a₂.1 :=
      (mem_multiplicityTailSubmonoid_iff (ord := ord)).mpr (.inr (.inr ⟨a₁.2.1.1, hgt⟩))
    rw [← hsub] at ha1_in
    exfalso
    rcases (mem_multiplicityTailSubmonoid_iff (ord := ord)).mp ha1_in with
      h0 | ⟨_, hcl, _⟩ | ⟨_, hlt1⟩
    · exact a₁.2.1.2 (h0 ▸ zero_mem _)
    · exact a₁.2.1.2 hcl
    · exact lt_irrefl _ hlt1

/-- **Erratum witness for Section 5, line 629**: defining $\widetilde{S}_a' =
\widetilde{S}_a \setminus \{p, 2p, \dots, (k-1)p\}$ with $kp \succ m$ removes $m$ itself whenever
$m = jp$ for $j \ge 2$ (`p = (0, 2)`, `m = (0, 4)`, `k = 3`, `a = (0, 8)` in $\mathbb{N}^2$
under `degLex`), so the resulting set does not have multiplicity $m$. -/
theorem literalMultiplicityTail_not_mem_of_nsmul_eq :
    let m : Fin 2 →₀ ℕ := vec2 0 4
    let p : Fin 2 →₀ ℕ := vec2 0 2
    let a : Fin 2 →₀ ℕ := vec2 0 8
    let k : ℕ := 3
    p ≺[MonomialOrder.degLex] m ∧ m ≺[MonomialOrder.degLex] a ∧
      m ≺[MonomialOrder.degLex] k • p ∧
      let S_a : Set (Fin 2 →₀ ℕ) :=
        {0} ∪ (AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) ∪
          {x | a ≺[MonomialOrder.degLex] x}
      let literalS_a' : Set (Fin 2 →₀ ℕ) :=
        S_a \ {x | ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ x = j • p}
      m ∉ literalS_a' := by
  intro m p a k
  have hpm : p ≺[MonomialOrder.degLex] m := by
    rw [degLex_lt_iff_fin2]
    exact .inl (by simp [p, m])
  have hma : m ≺[MonomialOrder.degLex] a := by
    rw [degLex_lt_iff_fin2]
    exact .inl (by simp [m, a])
  have hmkp : m ≺[MonomialOrder.degLex] k • p := by
    rw [degLex_lt_iff_fin2]
    exact .inl (by simp [m, p, k])
  refine ⟨hpm, hma, hmkp, fun ⟨_, hmiss⟩ ↦ hmiss ⟨2, by omega, by omega, ?_⟩⟩
  ext i
  fin_cases i <;> simp [m, p]

end TailConstructionAndErratum

section HigherAndTwoDimCases

private lemma exists_succ_nsmul_mem_of_isCSemigroup {d : ℕ}
    {C S : AddSubmonoid (Fin d →₀ ℕ)} (hS : IsCSemigroup C S) {c : Fin d →₀ ℕ}
    (hcC : c ∈ C) (hc0 : c ≠ 0) : ∃ n : ℕ, (n + 1) • c ∈ S := by
  have hinj : Function.Injective (fun n : ℕ ↦ (n + 1) • c) := by
    intro n₁ n₂ hn
    have hdeg := congrArg totalDeg hn
    rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg
    have h := Nat.eq_of_mul_eq_mul_right (totalDeg_pos_of_ne_zero hc0) hdeg
    omega
  by_contra hno
  push Not at hno
  have hsub : Set.range (fun n : ℕ ↦ (n + 1) • c) ⊆ gaps C S := by
    rintro _ ⟨n, rfl⟩
    exact mem_gaps_iff.mpr ⟨nsmul_mem hcC _, hno n⟩
  exact (Set.infinite_range_of_injective hinj) (hS.finite_gaps.subset hsub)

/-- If $\langle m, p \rangle$ is a $\mathcal{C}$-semigroup for $m, p \in \mathcal{C}$, then
every rational vector in $\mathrm{span}_{\mathbb{Q}}(\mathcal{C})$ lies in
$\mathrm{span}_{\mathbb{Q}}\{m, p\}$, so $\dim_{\mathbb{Q}} \mathrm{span}(\mathcal{C}) \le 2$.
-/
theorem finrank_le_two_of_isCSemigroup_closure_pair {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {m p : Fin d →₀ ℕ}
    (hS : IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ)))) :
    Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))) ≤ 2 := by
  let S := AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ))
  let W : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ ({natConeCast d m, natConeCast d p} : Set _)
  have hle : Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hcC, rfl⟩
    by_cases hc0 : c = 0
    · subst hc0; simp
    · obtain ⟨n, hnS⟩ := exists_succ_nsmul_mem_of_isCSemigroup hS hcC hc0
      obtain ⟨a, b, hab⟩ := mem_closure_pair_iff.mp hnS
      have hcast := congrArg (natConeCast d) hab
      rw [map_nsmul, map_add, map_nsmul, map_nsmul] at hcast
      have hn_pos : (n + 1 : ℚ) ≠ 0 := by positivity
      have hcW : natConeCast d c =
          ((a : ℚ) / (n + 1 : ℚ)) • natConeCast d m +
            ((b : ℚ) / (n + 1 : ℚ)) • natConeCast d p := by
        have hmul : (n + 1 : ℚ) • natConeCast d c =
            (a : ℚ) • natConeCast d m + (b : ℚ) • natConeCast d p := by
          ext i
          simpa [nsmul_eq_mul] using congr_fun hcast i
        calc natConeCast d c
            = ((n + 1 : ℚ)⁻¹ * (n + 1 : ℚ)) • natConeCast d c := by
                rw [inv_mul_cancel₀ hn_pos, one_smul]
          _ = (n + 1 : ℚ)⁻¹ • ((n + 1 : ℚ) • natConeCast d c) := by rw [smul_smul]
          _ = (n + 1 : ℚ)⁻¹ • ((a : ℚ) • natConeCast d m + (b : ℚ) • natConeCast d p) := by
                rw [hmul]
          _ = ((a : ℚ) / (n + 1 : ℚ)) • natConeCast d m +
                ((b : ℚ) / (n + 1 : ℚ)) • natConeCast d p := by
                rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      rw [hcW]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hmono : Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))) ≤
      Module.finrank ℚ W :=
    Submodule.finrank_mono hle
  have hW : Module.finrank ℚ W ≤ 2 :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  exact le_trans hmono hW

/-- **Dimension $d \ge 3$** (`Csemig_and_automata_arXiv.tex`, Section 5, line 636): when
$\dim_{\mathbb{Q}} \mathrm{span}(\mathcal{C}) \ge 3$, $\langle m, p \rangle$ is never a
$\mathcal{C}$-semigroup. -/
theorem not_isCSemigroup_closure_pair_of_three_le_finrank {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)}
    (hdim : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))))
    (m p : Fin d →₀ ℕ) :
    ¬ IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ))) := by
  intro hS
  have hle := finrank_le_two_of_isCSemigroup_closure_pair hS
  omega

/-- When `3 ≤ d` and `HasFullDimCone C`, $\langle m, p \rangle$ is never a
$\mathcal{C}$-semigroup for any $m, p \in \mathbb{N}^d$. -/
theorem not_isCSemigroup_closure_pair_of_three_le_dim {d : ℕ} (hd : 3 ≤ d)
    {C : AddSubmonoid (Fin d →₀ ℕ)} (hC : HasFullDimCone C) (m p : Fin d →₀ ℕ) :
    ¬ IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin d →₀ ℕ))) :=
  not_isCSemigroup_closure_pair_of_three_le_finrank
    (by rwa [hasFullDimCone_iff.mp hC]) m p

/-- **Dimension $\ge 3$ subspace infinitude** (`Csemig_and_automata_arXiv.tex`, Section 5, line
636): whenever $\dim_{\mathbb{Q}} \mathrm{span}(\mathcal{C}) \ge 3$, `HasFiniteInitialSegments C
ord`, $(P \cap \mathcal{C}) \ne \emptyset$, and $m \in \mathcal{C} \setminus \{0\}$, the set
$\mathcal{S}(P)_m$ is always infinite. -/
theorem infinite_cpSemigroupWithMultiplicity_of_three_le_finrank {d : ℕ}
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ}
    (hdim : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (natConeCast d '' (C : Set (Fin d →₀ ℕ)))))
    (hfis : HasFiniteInitialSegments C ord) (hPC : (P ∩ C).Nonempty)
    (hmC : m ∈ C) (hm0 : m ≠ 0) :
    Infinite (CPSemigroupWithMultiplicity C P ord m) := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  exact infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup hfis hpP hpC hmC hm0
    (not_isCSemigroup_closure_pair_of_three_le_finrank hdim m p)

/-- **Dimension $d \ge 3$ infinitude** (`Csemig_and_automata_arXiv.tex`, Section 5, line 636):
for any full-dimensional cone $\mathcal{C} \le \mathbb{N}^d$ with $d \ge 3$,
`HasFiniteInitialSegments C ord`, $(P \cap \mathcal{C}) \ne \emptyset$, and
$m \in \mathcal{C} \setminus \{0\}$, the set $\mathcal{S}(P)_m$ is always infinite. -/
theorem infinite_cpSemigroupWithMultiplicity_of_three_le_dim {d : ℕ} (hd : 3 ≤ d)
    {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)} {ord : MonomialOrder (Fin d)}
    {m : Fin d →₀ ℕ} (hC : HasFullDimCone C) (hfis : HasFiniteInitialSegments C ord)
    (hPC : (P ∩ C).Nonempty) (hmC : m ∈ C) (hm0 : m ≠ 0) :
    Infinite (CPSemigroupWithMultiplicity C P ord m) :=
  infinite_cpSemigroupWithMultiplicity_of_three_le_finrank
    (by rwa [hasFullDimCone_iff.mp hC]) hfis hPC hmC hm0

private lemma det_ne_zero_of_span_fullDim_fin2 {C : AddSubmonoid (Fin 2 →₀ ℕ)}
    (hC : HasFullDimCone C) {m p : Fin 2 →₀ ℕ}
    (hS : IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)))) :
    (m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ) ≠ 0 := by
  intro hdet
  let S := AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ))
  let W : Submodule ℚ (Fin 2 → ℚ) :=
    Submodule.span ℚ ({natConeCast 2 m, natConeCast 2 p} : Set _)
  have hle_W : Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ))) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨c, hcC, rfl⟩
    by_cases hc0 : c = 0
    · subst hc0; simp
    · obtain ⟨n, hnS⟩ := exists_succ_nsmul_mem_of_isCSemigroup hS hcC hc0
      obtain ⟨a, b, hab⟩ := mem_closure_pair_iff.mp hnS
      have hcast := congrArg (natConeCast 2) hab
      rw [map_nsmul, map_add, map_nsmul, map_nsmul] at hcast
      have hn_pos : (n + 1 : ℚ) ≠ 0 := by positivity
      have hmul : (n + 1 : ℚ) • natConeCast 2 c =
          (a : ℚ) • natConeCast 2 m + (b : ℚ) • natConeCast 2 p := by
        ext i
        simpa [nsmul_eq_mul] using congr_fun hcast i
      have hcW : natConeCast 2 c =
          ((a : ℚ) / (n + 1 : ℚ)) • natConeCast 2 m +
            ((b : ℚ) / (n + 1 : ℚ)) • natConeCast 2 p := by
        calc natConeCast 2 c
            = ((n + 1 : ℚ)⁻¹ * (n + 1 : ℚ)) • natConeCast 2 c := by
                rw [inv_mul_cancel₀ hn_pos, one_smul]
          _ = (n + 1 : ℚ)⁻¹ • ((n + 1 : ℚ) • natConeCast 2 c) := by rw [smul_smul]
          _ = (n + 1 : ℚ)⁻¹ • ((a : ℚ) • natConeCast 2 m + (b : ℚ) • natConeCast 2 p) := by
                rw [hmul]
          _ = ((a : ℚ) / (n + 1 : ℚ)) • natConeCast 2 m +
                ((b : ℚ) / (n + 1 : ℚ)) • natConeCast 2 p := by
                rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
      rw [hcW]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hline : ∃ v : Fin 2 → ℚ, W ≤ Submodule.span ℚ ({v} : Set (Fin 2 → ℚ)) := by
    by_cases hm0 : m 0 = 0
    · by_cases hm1 : m 1 = 0
      · refine ⟨natConeCast 2 p, Submodule.span_le.mpr ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · have hmz : natConeCast 2 m = 0 := by
            ext i; fin_cases i <;> simp [hm0, hm1]
          rw [hmz]; exact zero_mem _
        · rw [Set.mem_singleton_iff.mp hy']
          exact Submodule.subset_span rfl
      · have hm1_pos : (m 1 : ℚ) ≠ 0 := by positivity
        refine ⟨natConeCast 2 m, Submodule.span_le.mpr ?_⟩
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact Submodule.subset_span rfl
        · rw [Set.mem_singleton_iff.mp hy']
          have hp0 : (p 0 : ℚ) = 0 := by
            have h0 : (m 0 : ℚ) = 0 := by simp [hm0]
            rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
            exact hdet.resolve_left hm1_pos
          have hp_eq : natConeCast 2 p = ((p 1 : ℚ) / (m 1 : ℚ)) • natConeCast 2 m := by
            ext i
            fin_cases i
            · simp [hp0, hm0]
            · simp only [natConeCast_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
              rw [div_mul_cancel₀ _ hm1_pos]
          rw [hp_eq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have hm0_pos : (m 0 : ℚ) ≠ 0 := by positivity
      refine ⟨natConeCast 2 m, Submodule.span_le.mpr ?_⟩
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact Submodule.subset_span rfl
      · rw [Set.mem_singleton_iff.mp hy']
        have hp_eq : natConeCast 2 p = ((p 0 : ℚ) / (m 0 : ℚ)) • natConeCast 2 m := by
          ext i
          fin_cases i
          · simp [div_mul_cancel₀ _ hm0_pos]
          · simp only [natConeCast_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
            field_simp [hm0_pos]
            linarith
        rw [hp_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨v, hWv⟩ := hline
  have h1 : Module.finrank ℚ (Submodule.span ℚ (natConeCast 2 '' (C : Set (Fin 2 →₀ ℕ)))) ≤ 1 :=
    (Submodule.finrank_mono (le_trans hle_W hWv)).trans
      ((finrank_span_le_ncard _ (Set.toFinite _)).trans (by simp))
  have h2 := hasFullDimCone_iff.mp hC
  omega

/-- **Dimension $d = 2$ characterization of $\langle m, p \rangle$**
(`Csemig_and_automata_arXiv.tex`, Section 5, line 636; citing Díaz-Ramírez–García-García–
Marín-Aragón–Vigneron-Tenorio 2022): for a full-dimensional 2D cone $\mathcal{C}$ and
$m, p \in \mathcal{C}$, $\langle m, p \rangle$ is a $\mathcal{C}$-semigroup if and only if
$\langle m, p \rangle = \mathcal{C}$. -/
theorem isCSemigroup_closure_pair_iff_eq_fin_two {C : AddSubmonoid (Fin 2 →₀ ℕ)}
    (hC : HasFullDimCone C) {m p : Fin 2 →₀ ℕ} :
    IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ))) ↔
      AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)) = C := by
  let S := AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ))
  constructor
  · intro hS
    have hmC : m ∈ C := hS.le (AddSubmonoid.subset_closure (Set.mem_insert _ _))
    refine le_antisymm hS.le fun c hcC ↦ ?_
    by_cases hc0 : c = 0
    · subst hc0; exact zero_mem _
    · have hdet : (m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ) ≠ 0 :=
        det_ne_zero_of_span_fullDim_fin2 hC hS
      have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hdet
      obtain ⟨n, hnS⟩ := exists_succ_nsmul_mem_of_isCSemigroup hS hcC hc0
      obtain ⟨a, b, hab⟩ := mem_closure_pair_iff.mp hnS
      have hinj_m : Function.Injective (fun k : ℕ ↦ c + k • m) := by
        intro k₁ k₂ hk
        have heq := add_left_cancel hk
        have hdeg := congrArg totalDeg heq
        rw [totalDeg_nsmul, totalDeg_nsmul] at hdeg
        exact Nat.eq_of_mul_eq_mul_right (totalDeg_pos_of_ne_zero hm0) hdeg
      have hex2 : ∃ k : ℕ, c + k • m ∈ S := by
        by_contra hno
        push Not at hno
        have hsub : Set.range (fun k : ℕ ↦ c + k • m) ⊆ gaps C S := by
          rintro _ ⟨k, rfl⟩
          exact mem_gaps_iff.mpr ⟨add_mem hcC (nsmul_mem hmC _), hno k⟩
        exact (Set.infinite_range_of_injective hinj_m) (hS.finite_gaps.subset hsub)
      obtain ⟨k, hkS⟩ := hex2
      obtain ⟨a', b', hab'⟩ := mem_closure_pair_iff.mp hkS
      have h0_1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 0 : ℚ)) hab
      have h1_1 := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 1 : ℚ)) hab
      have h0_2 := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 0 : ℚ)) hab'
      have h1_2 := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 1 : ℚ)) hab'
      simp only [Finsupp.coe_nsmul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h0_1 h1_1 h0_2 h1_2
      have hdet_mul :
          ((n + 1 : ℚ) * (a' : ℚ) - (n + 1 : ℚ) * (k : ℚ) - (a : ℚ)) *
            ((m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ)) = 0 := by
        linear_combination
          -(p 1 : ℚ) * (n + 1 : ℚ) * h0_2 + (p 1 : ℚ) * h0_1 +
            (p 0 : ℚ) * (n + 1 : ℚ) * h1_2 - (p 0 : ℚ) * h1_1
      have ha_diff : (n + 1 : ℚ) * ((a' : ℚ) - (k : ℚ)) = (a : ℚ) := by
        have hlin := (mul_eq_zero.mp hdet_mul).resolve_right hdet
        linarith
      have hka' : k ≤ a' := by
        have hpos : (0 : ℚ) < (n + 1 : ℚ) := by positivity
        have hnonneg : (0 : ℚ) ≤ (a' : ℚ) - (k : ℚ) := by
          nlinarith [show (0 : ℚ) ≤ (a : ℚ) by positivity]
        exact_mod_cast sub_nonneg.mp hnonneg
      have hcm_eq : c = (a' - k) • m + b' • p := by
        apply add_right_cancel (b := k • m)
        calc c + k • m = a' • m + b' • p := hab'
          _ = ((a' - k) + k) • m + b' • p := by rw [Nat.sub_add_cancel hka']
          _ = ((a' - k) • m + b' • p) + k • m := by rw [add_nsmul]; abel
      exact hcm_eq ▸ mem_closure_pair_iff.mpr ⟨a' - k, b', rfl⟩
  · rintro rfl
    exact isCSemigroup_self _

/-- **Dimension $d = 2$ unconditional infinitude**: for any full-dimensional 2D cone
$\mathcal{C} \le \mathbb{N}^2$ with finite initial segments, $(P \cap \mathcal{C}) \ne \emptyset$,
$0 \notin P$, and $m \in \mathcal{C} \setminus \{0\}$, the set $\mathcal{S}(P)_m$ is always
infinite (whether or not $\langle m, p \rangle = \mathcal{C}$). -/
theorem infinite_cpSemigroupWithMultiplicity_of_fin_two {C : AddSubmonoid (Fin 2 →₀ ℕ)}
    {P : Set (Fin 2 →₀ ℕ)} {ord : MonomialOrder (Fin 2)} {m : Fin 2 →₀ ℕ}
    (hC : HasFullDimCone C) (hfis : HasFiniteInitialSegments C ord)
    (hPC : (P ∩ C).Nonempty) (h0 : (0 : Fin 2 →₀ ℕ) ∉ P) (hmC : m ∈ C) (hm0 : m ≠ 0) :
    Infinite (CPSemigroupWithMultiplicity C P ord m) := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  have hp0 : p ≠ 0 := fun hp ↦ h0 (hp ▸ hpP)
  by_cases hcs : IsCSemigroup C (AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)))
  · have hcl_eq : AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)) = C :=
      (isCSemigroup_closure_pair_iff_eq_fin_two hC).mp hcs
    have hdet : (m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ) ≠ 0 :=
      det_ne_zero_of_span_fullDim_fin2 hC hcs
    have hlin : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ • m + b₁ • p = a₂ • m + b₂ • p → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ b₁ a₂ b₂ heq
      have h0' := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 0 : ℚ)) heq
      have h1' := congrArg (fun v : Fin 2 →₀ ℕ ↦ (v 1 : ℚ)) heq
      simp only [Finsupp.coe_add, Finsupp.coe_nsmul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_mul] at h0' h1'
      have ha_mul : ((a₁ : ℚ) - (a₂ : ℚ)) *
          ((m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ)) = 0 := by
        linear_combination (p 1 : ℚ) * h0' - (p 0 : ℚ) * h1'
      have hb_mul : ((b₁ : ℚ) - (b₂ : ℚ)) *
          ((m 0 : ℚ) * (p 1 : ℚ) - (m 1 : ℚ) * (p 0 : ℚ)) = 0 := by
        linear_combination (m 0 : ℚ) * h1' - (m 1 : ℚ) * h0'
      have haq : (a₁ : ℚ) = (a₂ : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp ha_mul).resolve_right hdet)
      have hbq : (b₁ : ℚ) = (b₂ : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp hb_mul).resolve_right hdet)
      exact ⟨by exact_mod_cast haq, by exact_mod_cast hbq⟩
    obtain ⟨k₀, hk₀_pos, hk₀_gt⟩ := hfis.exists_nsmul_gt m hpC hp0
    let T : ℕ → AddSubmonoid (Fin 2 →₀ ℕ) := fun k ↦
      { carrier := {x | x = 0 ∨ (∃ a b : ℕ, 1 ≤ a ∧ x = a • m + b • p) ∨
          (∃ b : ℕ, k ≤ b ∧ x = b • p)}
        zero_mem' := .inl rfl
        add_mem' {x y} hx hy := by
          rcases hx with rfl | ⟨a₁, b₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩
          · rw [zero_add]; exact hy
          · rcases hy with rfl | ⟨a₂, b₂, ha₂, rfl⟩ | ⟨b₂, _, rfl⟩
            · rw [add_zero]; exact .inr (.inl ⟨a₁, b₁, ha₁, rfl⟩)
            · exact .inr (.inl ⟨a₁ + a₂, b₁ + b₂, by omega, by
                simp only [add_nsmul]; abel⟩)
            · exact .inr (.inl ⟨a₁, b₁ + b₂, ha₁, by
                simp only [add_nsmul]; abel⟩)
          · rcases hy with rfl | ⟨a₂, b₂, ha₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩
            · rw [add_zero]; exact .inr (.inr ⟨b₁, hb₁, rfl⟩)
            · exact .inr (.inl ⟨a₂, b₁ + b₂, ha₂, by
                simp only [add_nsmul]; abel⟩)
            · exact .inr (.inr ⟨b₁ + b₂, by omega, by rw [add_nsmul]⟩) }
    have hT_mem : ∀ k ≥ k₀, IsCPSemigroupWithMultiplicity C P ord m (T (k + 1)) := by
      intro k hk
      have hTC : T (k + 1) ≤ C := by
        intro x hx
        rcases hx with rfl | ⟨a, b, _, rfl⟩ | ⟨b, _, rfl⟩
        · exact zero_mem C
        · exact add_mem (nsmul_mem hmC a) (nsmul_mem hpC b)
        · exact nsmul_mem hpC b
      have hT_cs : IsCSemigroup C (T (k + 1)) := by
        rw [isCSemigroup_iff]
        refine ⟨hTC, ((Set.finite_Ico 1 (k + 1)).image (· • p)).subset fun x ⟨hxC, hxT⟩ ↦ ?_⟩
        have hx_cl : x ∈ AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)) := hcl_eq.symm ▸ hxC
        obtain ⟨a, b, rfl⟩ := mem_closure_pair_iff.mp hx_cl
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · simp only [zero_nsmul, zero_add] at hxT ⊢
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · by_contra hb0
            have hb_z : b = 0 := by omega
            subst hb_z
            exact hxT (.inl (zero_nsmul p))
          · by_contra hbk
            exact hxT (.inr (.inr ⟨b, not_lt.mp hbk, rfl⟩))
        · exact absurd (.inr (.inl ⟨a, b, ha, rfl⟩)) hxT
      have hT_cp : IsCPSemigroup C P (T (k + 1)) := by
        rw [isCPSemigroup_iff]
        refine ⟨hT_cs, fun s hs hs0 ↦ ⟨p, hpP, ?_⟩⟩
        rcases hs with rfl | ⟨a, b, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · exact (hs0 rfl).elim
        · exact .inr (.inl ⟨a, b + 1, ha, by simp only [add_nsmul, one_nsmul]; abel⟩)
        · exact .inr (.inr ⟨b + 1, by omega, by simp [add_nsmul]⟩)
      have hm_T : m ∈ T (k + 1) := .inr (.inl ⟨1, 0, le_rfl, by simp⟩)
      have hT_ne : T (k + 1) ≠ ⊥ := by
        intro hbot
        rw [hbot, AddSubmonoid.mem_bot] at hm_T
        exact hm0 hm_T
      have hm_le : m ≼[ord] multiplicity ord (T (k + 1)) := by
        rcases multiplicity_mem ord hT_ne with h0' | ⟨a, b, ha, heq⟩ | ⟨b, hb, heq⟩
        · exact absurd h0' (multiplicity_ne_zero ord hT_ne)
        · rw [heq]
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          exact le_trans (mon_le_add_left (a' • m) m) (by simp [succ_nsmul])
        · rw [heq]
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans hk (by omega : k ≤ b))
          exact le_of_lt (lt_of_lt_of_le hk₀_gt (by simp [add_nsmul]))
      refine ⟨hT_cp, mon_eq_of_le_of_le (multiplicity_le_of_mem ord hm_T hm0) hm_le⟩
    let φ : ℕ → CPSemigroupWithMultiplicity C P ord m :=
      fun t ↦ ⟨T (k₀ + t + 1), hT_mem (k₀ + t) (by omega)⟩
    refine Infinite.of_injective φ fun t₁ t₂ hEq ↦ ?_
    wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
    · exact (this t₂ t₁ hEq.symm (le_of_not_ge hle)).symm
    have hsub : T (k₀ + t₁ + 1) = T (k₀ + t₂ + 1) := congrArg Subtype.val hEq
    by_contra hne
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle hne
    have hmem1 : (k₀ + t₁ + 1) • p ∈ T (k₀ + t₁ + 1) := .inr (.inr ⟨k₀ + t₁ + 1, le_rfl, rfl⟩)
    rw [hsub] at hmem1
    rcases hmem1 with h0' | ⟨a, b, ha, heq⟩ | ⟨b, hb, heq⟩
    · exact nsmul_ne_zero_of_ne_zero (by omega) hp0 h0'
    · have hzero : 0 • m + (k₀ + t₁ + 1) • p = a • m + b • p := by simpa using heq
      have ⟨ha0, _⟩ := hlin 0 (k₀ + t₁ + 1) a b hzero
      omega
    · have heq' : 0 • m + (k₀ + t₁ + 1) • p = 0 • m + b • p := by simpa using heq
      have ⟨_, hbeq⟩ := hlin 0 (k₀ + t₁ + 1) 0 b heq'
      omega
  · exact infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup hfis hpP hpC hmC hm0 hcs

/-- **Erratum witness for Section 5, line 635**: for $\mathcal{C} = \mathbb{N}^2$,
$P = \{(1, 0)\}$, $m = (0, 1)$, and `degLex`, we have $\langle m, p \rangle = \mathcal{C}$ (so
$\langle m, p \rangle$ is a $\mathcal{C}$-semigroup for every $p \in P \cap \mathcal{C}$), yet
$\mathcal{S}(P)_m$ is still infinite. -/
theorem line635_fin_two_finiteness_counterexample :
    let C : AddSubmonoid (Fin 2 →₀ ℕ) := ⊤
    let p : Fin 2 →₀ ℕ := vec2 1 0
    let P : Set (Fin 2 →₀ ℕ) := {p}
    let m : Fin 2 →₀ ℕ := vec2 0 1
    (∀ q ∈ P ∩ (C : Set (Fin 2 →₀ ℕ)),
      IsCSemigroup C (AddSubmonoid.closure ({m, q} : Set (Fin 2 →₀ ℕ)))) ∧
      Infinite (CPSemigroupWithMultiplicity C P MonomialOrder.degLex m) := by
  intro C p P m
  have hpC : p ∈ C := trivial
  have hmC : m ∈ C := trivial
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 1
    simp [m] at h1
  have hcl : AddSubmonoid.closure ({m, p} : Set (Fin 2 →₀ ℕ)) = C := by
    refine le_antisymm le_top fun x _ ↦ ?_
    have hx_eq : x = x 1 • m + x 0 • p := by
      ext i
      fin_cases i <;> simp [m, p]
    rw [hx_eq]
    exact mem_closure_pair_iff.mpr ⟨x 1, x 0, rfl⟩
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · obtain rfl : q = p := Set.mem_singleton_iff.mp hq.1
    rw [hcl]
    exact isCSemigroup_self C
  · exact infinite_cpSemigroupWithMultiplicity_of_fin_two hasFullDimCone_top_fin2
      (hasFiniteInitialSegments_degLex C) ⟨p, rfl, hpC⟩ (fun h0 ↦ by
        have hp_eq := Set.mem_singleton_iff.mp h0
        have hp0 := DFunLike.congr_fun hp_eq 0
        simp [p] at hp0)
      hmC hm0

end HigherAndTwoDimCases

section Proposition16OneDim

private lemma finOne_eq_nsmul_single (x : Fin 1 →₀ ℕ) :
    x = (x 0) • Finsupp.single (0 : Fin 1) 1 := by
  refine Finsupp.ext fun i ↦ ?_
  fin_cases i
  simp

private lemma nsmul_lt_nsmul_iff_of_pos {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {u : M} (hu : 0 < u) {a b : ℕ} :
    a • u < b • u ↔ a < b := by
  have hmono : ∀ {x y : ℕ}, x < y → x • u < y • u := by
    intro x y hxy
    induction y with
    | zero => exact (Nat.not_lt_zero _ hxy).elim
    | succ y ih =>
      rw [succ_nsmul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hxy with hlt | rfl
      · exact lt_trans (ih hlt) (lt_add_of_pos_right _ hu)
      · exact lt_add_of_pos_right _ hu
  refine ⟨fun hlt ↦ ?_, hmono⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (hmono h)).elim

/-- Every `MonomialOrder (Fin 1)` induces the standard order `<` on the single coordinate `ℕ`. -/
theorem monomialOrder_fin_one_lt_iff (ord : MonomialOrder (Fin 1)) (x y : Fin 1 →₀ ℕ) :
    x ≺[ord] y ↔ x 0 < y 0 := by
  let e : Fin 1 →₀ ℕ := Finsupp.single 0 1
  have he0 : e ≠ 0 := by
    intro h0
    simpa [e] using DFunLike.congr_fun h0 0
  have he_pos : (0 : ord.syn) < ord.toSyn e := by
    rw [ord.toSyn_lt_iff_ne_zero]
    exact fun h0 ↦ he0 ((ord.toSyn_eq_zero_iff e).mp h0)
  conv_lhs => rw [finOne_eq_nsmul_single x, finOne_eq_nsmul_single y]
  change ord.toSyn ((x 0) • e) < ord.toSyn ((y 0) • e) ↔ _
  rw [map_nsmul, map_nsmul]
  exact nsmul_lt_nsmul_iff_of_pos he_pos

/-- Every `MonomialOrder (Fin 1)` has finite initial segments on `⊤ : AddSubmonoid (Fin 1 →₀ ℕ)`.
-/
theorem hasFiniteInitialSegments_top_fin_one (ord : MonomialOrder (Fin 1)) :
    HasFiniteInitialSegments (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) ord := by
  rw [hasFiniteInitialSegments_iff]
  intro f
  refine (Set.finite_range fun k : Fin (f 0) ↦ Finsupp.single (0 : Fin 1) k.1).subset ?_
  intro x ⟨_, hxf⟩
  rw [monomialOrder_fin_one_lt_iff] at hxf
  exact ⟨⟨x 0, hxf⟩, by refine Finsupp.ext fun i ↦ ?_; fin_cases i; simp⟩

private lemma map_finOne_closure_pair (a b : Fin 1 →₀ ℕ) :
    (AddSubmonoid.closure ({a, b} : Set (Fin 1 →₀ ℕ))).map finOneFinsuppAddEquiv.toAddMonoidHom =
      AddSubmonoid.closure ({a 0, b 0} : Set ℕ) := by
  rw [AddMonoidHom.map_mclosure]
  congr 1
  ext n
  simp

/-- **Proposition 16** (`Csemig_and_automata_arXiv.tex`, Section 5, lines 638–649): in dimension
$d = 1$ ($\mathcal{C} = \mathbb{N}$), for a finite set $P \subset \mathbb{N}$ and
$m \in \mathbb{N} \setminus \{0\}$, the family $\mathcal{S}(P)_m$ is finite if and only if
$\langle m, p \rangle$ is a numerical semigroup for every $p \in P$. -/
theorem finite_cpSemigroupWithMultiplicity_fin_one_iff
    {P : Set (Fin 1 →₀ ℕ)} (hP_fin : P.Finite) (ord : MonomialOrder (Fin 1))
    {m : Fin 1 →₀ ℕ} (hm0 : m ≠ 0) :
    Finite (CPSemigroupWithMultiplicity ⊤ P ord m) ↔
      ∀ p ∈ P,
        ((AddSubmonoid.closure ({m, p} : Set (Fin 1 →₀ ℕ))).map
          finOneFinsuppAddEquiv.toAddMonoidHom).IsNumericalSemigroup := by
  constructor
  · intro _ p hpP
    by_contra hnot_num
    have hnot_cs :
        ¬ IsCSemigroup (⊤ : AddSubmonoid (Fin 1 →₀ ℕ))
          (AddSubmonoid.closure ({m, p} : Set (Fin 1 →₀ ℕ))) := by
      rwa [isCSemigroup_top_fin_one_iff]
    have hinf := infinite_cpSemigroupWithMultiplicity_of_not_isCSemigroup
      (hasFiniteInitialSegments_top_fin_one ord) hpP trivial trivial hm0 hnot_cs
    exact not_finite (CPSemigroupWithMultiplicity ⊤ P ord m)
  · intro hnum
    let H : (Fin 1 →₀ ℕ) → AddSubmonoid (Fin 1 →₀ ℕ) :=
      fun p ↦ AddSubmonoid.closure ({m, m + p} : Set (Fin 1 →₀ ℕ))
    have hH_cs : ∀ p ∈ P, IsCSemigroup (⊤ : AddSubmonoid (Fin 1 →₀ ℕ)) (H p) := by
      intro p hpP
      have hp_num := hnum p hpP
      rw [map_finOne_closure_pair, AddSubmonoid.isNumericalSemigroup_closure_pair_iff] at hp_num
      have hcop : Nat.Coprime (m 0) (m 0 + p 0) := Nat.coprime_self_add_right.mpr hp_num
      rw [isCSemigroup_top_fin_one_iff]
      dsimp only [H]
      rw [map_finOne_closure_pair, AddSubmonoid.isNumericalSemigroup_closure_pair_iff]
      simpa using hcop
    have hH_over_fin :
        ∀ p ∈ P, {S : AddSubmonoid (Fin 1 →₀ ℕ) | H p ≤ S}.Finite := by
      intro p hpP
      have hgaps_fin : (gaps ⊤ (H p)).Finite := (hH_cs p hpP).finite_gaps
      have hpow_fin : ((gaps ⊤ (H p)).powerset).Finite := hgaps_fin.powerset
      let Over (p : Fin 1 →₀ ℕ) := {S : AddSubmonoid (Fin 1 →₀ ℕ) | H p ≤ S}
      have hfin_pow : Finite ((gaps ⊤ (H p)).powerset) := hpow_fin.to_subtype
      have hsub_fin : Finite (Over p) := by
        refine Finite.of_injective
          (fun S : Over p ↦ (⟨(S.1 : Set (Fin 1 →₀ ℕ)) \ (H p : Set (Fin 1 →₀ ℕ)), by
            rw [Set.mem_powerset_iff]
            intro x hx
            exact mem_gaps_iff.mpr ⟨trivial, hx.2⟩⟩ : (gaps ⊤ (H p)).powerset))
          fun S₁ S₂ hEq ↦ ?_
        have hdiff : (S₁.1 : Set (Fin 1 →₀ ℕ)) \ (H p : Set (Fin 1 →₀ ℕ)) =
            (S₂.1 : Set (Fin 1 →₀ ℕ)) \ (H p : Set (Fin 1 →₀ ℕ)) :=
          congrArg Subtype.val hEq
        apply Subtype.ext
        apply SetLike.coe_injective
        ext x
        by_cases hx : x ∈ H p
        · exact ⟨fun _ ↦ S₂.2 hx, fun _ ↦ S₁.2 hx⟩
        · have hmem := Set.ext_iff.mp hdiff x
          simp only [Set.mem_sdiff, SetLike.mem_coe] at hmem
          exact ⟨fun h1 ↦ (hmem.mp ⟨h1, hx⟩).1, fun h2 ↦ (hmem.mpr ⟨h2, hx⟩).1⟩
      exact Set.finite_coe_iff.mp hsub_fin
    have hcover : {S : AddSubmonoid (Fin 1 →₀ ℕ) |
        IsCPSemigroupWithMultiplicity ⊤ P ord m S} ⊆
        ⋃ p ∈ P, {S : AddSubmonoid (Fin 1 →₀ ℕ) | H p ≤ S} := by
      intro S hS
      have hne : S ≠ ⊥ := ne_bot_of_multiplicity_eq hm0 hS.multiplicity_eq
      have hmS : m ∈ S := hS.multiplicity_eq ▸ multiplicity_mem ord hne
      obtain ⟨p, hpP, hmpS⟩ := hS.isCPSemigroup.exists_add_mem hmS hm0
      refine Set.mem_iUnion₂.mpr ⟨p, hpP, ?_⟩
      change H p ≤ S
      rw [AddSubmonoid.closure_le]
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact hmS
      · rw [Set.mem_singleton_iff.mp hy']; exact hmpS
    have hset_fin :
        {S : AddSubmonoid (Fin 1 →₀ ℕ) | IsCPSemigroupWithMultiplicity ⊤ P ord m S}.Finite :=
      (hP_fin.biUnion hH_over_fin).subset hcover
    exact hset_fin.to_subtype

/-- **Proposition 16 (coprimality form)**: in dimension $d = 1$ with finite
$P \subset \mathbb{N}$ and $m \neq 0$, $\mathcal{S}(P)_m$ is finite if and only if
$\gcd(m, p) = 1$ for every $p \in P$. -/
theorem finite_cpSemigroupWithMultiplicity_fin_one_iff_coprime
    {P : Set (Fin 1 →₀ ℕ)} (hP_fin : P.Finite) (ord : MonomialOrder (Fin 1))
    {m : Fin 1 →₀ ℕ} (hm0 : m ≠ 0) :
    Finite (CPSemigroupWithMultiplicity ⊤ P ord m) ↔
      ∀ p ∈ P, Nat.Coprime (m 0) (p 0) := by
  rw [finite_cpSemigroupWithMultiplicity_fin_one_iff hP_fin ord hm0]
  refine forall₂_congr fun p _ ↦ ?_
  rw [map_finOne_closure_pair, AddSubmonoid.isNumericalSemigroup_closure_pair_iff]

end Proposition16OneDim

end Papers.arxiv_2510_13612
