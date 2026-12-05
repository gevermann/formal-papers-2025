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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2510_13612.Defs

/-!
# Special Gaps, Apéry Sets, and Affine $P$-Semigroups

This module formalizes special gaps $\mathrm{SG}(S)$, generator deletion $S \setminus \{a\}$, the
cone-relative Apéry set $\mathrm{Ap}(S, b)$ and its disjoint-union update bound, affine
$P$-semigroups, $\mathcal{C}$-semigroups that are $P$-semigroups ($\mathcal{S}(P)$), and
Proposition 1 from J. I. Farrán, J. C. Rosales, R. Tapia-Ramos, and A. Vigneron-Tenorio, *On some
affine semigroups characterized by a finite-state automata* (`arXiv:2510.13612v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13612.specialGaps`, `Papers.arxiv_2510_13612.insertSpecialGap`,
  `Papers.arxiv_2510_13612.mem_specialGaps_iff_exists_addSubmonoid`: special gaps
  $\mathrm{SG}(S)$ and the submonoid characterization of $S \cup \{x\}$.
- `Papers.arxiv_2510_13612.eraseGenerator`,
  `Papers.arxiv_2510_13612.isCSemigroup_eraseGenerator`,
  `Papers.arxiv_2510_13612.genus_eraseGenerator`: deletion $S \setminus \{a\}$ of a minimal
  generator $a \in \mathrm{msg}(S)$.
- `Papers.arxiv_2510_13612.cAperySet`,
  `Papers.arxiv_2510_13612.disjoint_singleton_cAperySet_sdiff`,
  `Papers.arxiv_2510_13612.cAperySet_insertSpecialGap_subset`: cone-relative Apéry set
  $\mathrm{Ap}(S, b)$ and its disjoint-union update inclusion for $x \in \mathrm{SG}(S)$.
- `Papers.arxiv_2510_13612.IsPSemigroup`, `Papers.arxiv_2510_13612.IsCPSemigroup`,
  `Papers.arxiv_2510_13612.CPSemigroup`,
  `Papers.arxiv_2510_13612.isPSemigroup_iff_forall_msg`: affine $P$-semigroups, the family
  $\mathcal{S}(P)$, and Proposition 1.

## Source correspondence

- Section 1 (`\label{Sec1}`, `Csemig_and_automata_arXiv.tex` lines 109–125): `specialGaps`,
  `IsPSemigroup`, `IsCPSemigroup`, `CPSemigroup`, `isPSemigroup_iff_forall_msg` (Proposition 1).
- Section 4 (`\label{Sec4}`, `Csemig_and_automata_arXiv.tex` lines 563–567): `cAperySet`,
  `IsCSemigroup.finite_cAperySet`, `disjoint_singleton_cAperySet_sdiff`,
  `cAperySet_insertSpecialGap_subset`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13612

open scoped Pointwise

section SpecialGapsAndApery

/-- The set of special gaps $\mathrm{SG}(S)$ of $S$ in $\mathcal{C}$
(`Csemig_and_automata_arXiv.tex`, Section 1, line 109): gaps $x \in \mathcal{H}(S)$ satisfying
$2x \in S$ and $x + s \in S$ for all $s \in S \setminus \{0\}$. -/
def specialGaps {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) : Set (Fin d →₀ ℕ) :=
  {x ∈ gaps C S | 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

lemma specialGaps_def {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    specialGaps C S = {x ∈ gaps C S | 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S} := by rfl

@[simp, grind =]
theorem mem_specialGaps_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {x : Fin d →₀ ℕ} :
    x ∈ specialGaps C S ↔ x ∈ gaps C S ∧ 2 • x ∈ S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S := by rfl

theorem specialGaps_subset_gaps {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) :
    specialGaps C S ⊆ gaps C S :=
  fun _ hx ↦ hx.1

theorem IsCSemigroup.finite_specialGaps {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) : (specialGaps C S).Finite :=
  hS.finite_gaps.subset (specialGaps_subset_gaps C S)

/-- Adjoining a special gap $x \in \mathrm{SG}(S)$ yields the additive submonoid $S \cup \{x\}$. -/
def insertSpecialGap {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} (S : AddSubmonoid (Fin d →₀ ℕ))
    (x : Fin d →₀ ℕ) (hx : x ∈ specialGaps C S) : AddSubmonoid (Fin d →₀ ℕ) where
  carrier := insert x (S : Set (Fin d →₀ ℕ))
  zero_mem' := Set.mem_insert_of_mem x (zero_mem S)
  add_mem' {a b} ha hb := by
    have hx_mem := mem_specialGaps_iff.mp hx
    rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbS
    · exact Set.mem_insert_of_mem _ (by simpa [two_nsmul] using hx_mem.2.1)
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · exact Set.mem_insert_of_mem _ (hx_mem.2.2 b hbS hb0)
    · by_cases ha0 : a = 0
      · subst ha0; simp
      · exact Set.mem_insert_of_mem _ (by simpa [add_comm] using hx_mem.2.2 a haS ha0)
    · exact Set.mem_insert_of_mem _ (add_mem haS hbS)

@[simp]
theorem coe_insertSpecialGap {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    (S : AddSubmonoid (Fin d →₀ ℕ)) (x : Fin d →₀ ℕ) (hx : x ∈ specialGaps C S) :
    (insertSpecialGap S x hx : Set (Fin d →₀ ℕ)) = insert x (S : Set (Fin d →₀ ℕ)) := by rfl

@[simp, grind =]
theorem mem_insertSpecialGap_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {S : AddSubmonoid (Fin d →₀ ℕ)} {x y : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) :
    y ∈ insertSpecialGap S x hx ↔ y = x ∨ y ∈ S := by
  rw [← SetLike.mem_coe, coe_insertSpecialGap, Set.mem_insert_iff, SetLike.mem_coe]

theorem isCSemigroup_insertSpecialGap {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) :
    IsCSemigroup C (insertSpecialGap S x hx) := by
  rw [isCSemigroup_iff]
  refine ⟨?_, hS.finite_gaps.subset fun y hy ↦
    mem_gaps_iff.mpr ⟨hy.1, fun hyS ↦ hy.2 ((mem_insertSpecialGap_iff hx).mpr (.inr hyS))⟩⟩
  intro y hy
  rcases (mem_insertSpecialGap_iff hx).mp hy with rfl | hyS
  · exact (mem_gaps_iff.mp (mem_specialGaps_iff.mp hx).1).1
  · exact hS.le hyS

@[simp]
theorem gaps_insertSpecialGap {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) :
    gaps C (insertSpecialGap S x hx) = gaps C S \ {x} := by
  ext y
  simp only [mem_gaps_iff, mem_insertSpecialGap_iff, not_or, Set.mem_sdiff,
    Set.mem_singleton_iff]
  tauto

theorem genus_insertSpecialGap {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) :
    genus C (insertSpecialGap S x hx) + 1 = genus C S := by
  rw [genus_def, genus_def, gaps_insertSpecialGap]
  exact Set.ncard_sdiff_singleton_add_one (mem_specialGaps_iff.mp hx).1 hS.finite_gaps

/-- Conversely, for any gap $x \in \mathcal{H}(S)$, $S \cup \{x\}$ is closed under addition if and
only if $x \in \mathrm{SG}(S)$. -/
theorem mem_specialGaps_iff_exists_addSubmonoid {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {x : Fin d →₀ ℕ} (hx : x ∈ gaps C S) :
    x ∈ specialGaps C S ↔
      ∃ T : AddSubmonoid (Fin d →₀ ℕ),
        (T : Set (Fin d →₀ ℕ)) = insert x (S : Set (Fin d →₀ ℕ)) := by
  refine ⟨fun h ↦ ⟨insertSpecialGap S x h, coe_insertSpecialGap S x h⟩, ?_⟩
  rintro ⟨T, hT⟩
  have hxT : x ∈ T := by rw [← SetLike.mem_coe, hT]; exact Set.mem_insert x _
  rw [mem_specialGaps_iff]
  refine ⟨hx, ?_, fun s hs hs0 ↦ ?_⟩
  · have h2x : x + x ∈ insert x (S : Set (Fin d →₀ ℕ)) := hT ▸ add_mem hxT hxT
    rcases Set.mem_insert_iff.mp h2x with hxx | h2S
    · exfalso
      have hdeg := congrArg totalDeg hxx
      rw [totalDeg_add] at hdeg
      have hx0 : x = 0 := totalDeg_eq_zero_iff.mp (by omega)
      exact zero_notMem_gaps C S (hx0 ▸ hx)
    · simpa [two_nsmul] using h2S
  · have hsT : s ∈ T := by rw [← SetLike.mem_coe, hT]; exact Set.mem_insert_of_mem _ hs
    have hxs : x + s ∈ insert x (S : Set (Fin d →₀ ℕ)) := hT ▸ add_mem hxT hsT
    rcases Set.mem_insert_iff.mp hxs with hxs_eq | hxsS
    · exfalso
      have hdeg := congrArg totalDeg hxs_eq
      rw [totalDeg_add] at hdeg
      exact hs0 (totalDeg_eq_zero_iff.mp (by omega))
    · exact hxsS

/-- Removing a minimal generator $a \in \mathrm{msg}(S)$ from $S$ yields an additive submonoid
$S \setminus \{a\}$. -/
def eraseGenerator {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) (a : Fin d →₀ ℕ)
    (ha : a ∈ msg S) : AddSubmonoid (Fin d →₀ ℕ) where
  carrier := (S : Set (Fin d →₀ ℕ)) \ {a}
  zero_mem' := by
    have ha_mem := mem_msg_iff.mp ha
    exact ⟨zero_mem S, fun h0 ↦ ha_mem.2.1 (Set.mem_singleton_iff.mp h0).symm⟩
  add_mem' {x y} hx hy := by
    have ha_mem := mem_msg_iff.mp ha
    refine ⟨add_mem hx.1 hy.1, fun hxy ↦ ?_⟩
    have hxy_eq : x + y = a := Set.mem_singleton_iff.mp hxy
    by_cases hx0 : x = 0
    · subst hx0; exact hy.2 (Set.mem_singleton_iff.mpr (by simpa using hxy_eq))
    · by_cases hy0 : y = 0
      · subst hy0; exact hx.2 (Set.mem_singleton_iff.mpr (by simpa using hxy_eq))
      · exact ha_mem.2.2 x hx.1 y hy.1 hx0 hy0 hxy_eq

@[simp]
theorem coe_eraseGenerator {d : ℕ} (S : AddSubmonoid (Fin d →₀ ℕ)) (a : Fin d →₀ ℕ)
    (ha : a ∈ msg S) :
    (eraseGenerator S a ha : Set (Fin d →₀ ℕ)) = (S : Set (Fin d →₀ ℕ)) \ {a} := by rfl

@[simp, grind =]
theorem mem_eraseGenerator_iff {d : ℕ} {S : AddSubmonoid (Fin d →₀ ℕ)} {a x : Fin d →₀ ℕ}
    (ha : a ∈ msg S) : x ∈ eraseGenerator S a ha ↔ x ∈ S ∧ x ≠ a := by
  rw [← SetLike.mem_coe, coe_eraseGenerator, Set.mem_sdiff, Set.mem_singleton_iff]
  rfl

theorem isCSemigroup_eraseGenerator {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) {a : Fin d →₀ ℕ} (ha : a ∈ msg S) :
    IsCSemigroup C (eraseGenerator S a ha) := by
  rw [isCSemigroup_iff]
  refine ⟨fun x hx ↦ hS.le ((mem_eraseGenerator_iff ha).mp hx).1,
    (hS.finite_gaps.insert a).subset ?_⟩
  intro x ⟨hxC, hxnot⟩
  by_cases hxa : x = a
  · subst hxa; exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem a
      (mem_gaps_iff.mpr ⟨hxC, fun hxS ↦ hxnot ((mem_eraseGenerator_iff ha).mpr ⟨hxS, hxa⟩)⟩)

@[simp]
theorem gaps_eraseGenerator {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} (hle : S ≤ C)
    {a : Fin d →₀ ℕ} (ha : a ∈ msg S) :
    gaps C (eraseGenerator S a ha) = insert a (gaps C S) := by
  ext x
  simp only [mem_gaps_iff, mem_eraseGenerator_iff, Set.mem_insert_iff]
  refine ⟨fun ⟨hxC, hxnot⟩ ↦ ?_, ?_⟩
  · by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨hxC, fun hxS ↦ hxnot ⟨hxS, hxa⟩⟩
  · rintro (rfl | ⟨hxC, hxS⟩)
    · exact ⟨hle (mem_msg_iff.mp ha).1, fun ⟨_, hne⟩ ↦ hne rfl⟩
    · exact ⟨hxC, fun ⟨hxS', _⟩ ↦ hxS hxS'⟩

theorem genus_eraseGenerator {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) {a : Fin d →₀ ℕ} (ha : a ∈ msg S) :
    genus C (eraseGenerator S a ha) = genus C S + 1 := by
  rw [genus_def, genus_def, gaps_eraseGenerator hS.le ha]
  have hnc := Set.ncard_insert_of_notMem
    (fun hgap ↦ (mem_gaps_iff.mp hgap).2 (mem_msg_iff.mp ha).1) hS.finite_gaps
  exact hnc

/-- The cone-relative Apéry set $\mathrm{Ap}(S, b) = \{a \in S \mid a - b \in \mathcal{H}(S)\}$
(`Csemig_and_automata_arXiv.tex`, Section 4, line 563). -/
def cAperySet {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) (b : Fin d →₀ ℕ) : Set (Fin d →₀ ℕ) :=
  {a ∈ S | natToIntFinsupp d a - natToIntFinsupp d b ∈ natToIntFinsupp d '' gaps C S}

lemma cAperySet_def {d : ℕ} (C S : AddSubmonoid (Fin d →₀ ℕ)) (b : Fin d →₀ ℕ) :
    cAperySet C S b =
      {a ∈ S | natToIntFinsupp d a - natToIntFinsupp d b ∈ natToIntFinsupp d '' gaps C S} := by rfl

@[simp, grind =]
theorem mem_cAperySet_iff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)} {b a : Fin d →₀ ℕ} :
    a ∈ cAperySet C S b ↔ a ∈ S ∧ ∃ h ∈ gaps C S, h + b = a := by
  rw [cAperySet_def, Set.mem_ofPred_eq, sub_mem_range_natToIntFinsupp_iff]

/-- For every $\mathcal{C}$-semigroup $S$ and $b \in \mathbb{N}^d$, $\mathrm{Ap}(S, b)$ is finite
(`Csemig_and_automata_arXiv.tex`, Section 4, line 564). -/
theorem IsCSemigroup.finite_cAperySet {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    (hS : IsCSemigroup C S) (b : Fin d →₀ ℕ) : (cAperySet C S b).Finite := by
  refine (hS.finite_gaps.image (· + b)).subset ?_
  intro a ha
  obtain ⟨_, h, hh, rfl⟩ := mem_cAperySet_iff.mp ha
  exact ⟨h, hh, rfl⟩

/-- Disjointness in the disjoint-union bound of Section 4, line 565: for $x \in \mathrm{SG}(S)$,
$\{x\}$ and $\mathrm{Ap}(S, b) \setminus \{x + b\}$ are disjoint. -/
theorem disjoint_singleton_cAperySet_sdiff {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {x : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) (b : Fin d →₀ ℕ) :
    Disjoint ({x} : Set (Fin d →₀ ℕ)) (cAperySet C S b \ {x + b}) := by
  rw [Set.disjoint_singleton_left]
  rintro ⟨hxAp, _⟩
  exact (mem_gaps_iff.mp (mem_specialGaps_iff.mp hx).1).2 (mem_cAperySet_iff.mp hxAp).1

/-- Apéry set update inclusion upon adjoining a special gap $x \in \mathrm{SG}(S)$
(`Csemig_and_automata_arXiv.tex`, Section 4, lines 565–567):
$\mathrm{Ap}(S \cup \{x\}, b) \subseteq \{x\} \sqcup (\mathrm{Ap}(S, b) \setminus \{x + b\})$. -/
theorem cAperySet_insertSpecialGap_subset {d : ℕ} {C S : AddSubmonoid (Fin d →₀ ℕ)}
    {x b : Fin d →₀ ℕ} (hx : x ∈ specialGaps C S) :
    cAperySet C (insertSpecialGap S x hx) b ⊆
      {x} ∪ (cAperySet C S b \ {x + b}) := by
  intro a ha
  rw [mem_cAperySet_iff] at ha
  obtain ⟨ha_mem, h, hh, rfl⟩ := ha
  rw [gaps_insertSpecialGap] at hh
  rcases (mem_insertSpecialGap_iff hx).mp ha_mem with heq | haS
  · exact Or.inl heq
  · refine Or.inr ⟨mem_cAperySet_iff.mpr ⟨haS, h, hh.1, rfl⟩, fun hxb ↦ hh.2 ?_⟩
    exact Set.mem_singleton_iff.mpr (add_right_cancel (Set.mem_singleton_iff.mp hxb))

end SpecialGapsAndApery

section PSemigroups

/-- An affine semigroup $S \le \mathbb{N}^d$ is a $P$-semigroup if $S$ is finitely generated and
$(\{s\} + P) \cap S \neq \emptyset$ for all $s \in S \setminus \{0\}$
(`Csemig_and_automata_arXiv.tex`, Introduction line 90 and Section 1 line 115). -/
def IsPSemigroup {d : ℕ} (P : Set (Fin d →₀ ℕ)) (S : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  S.FG ∧ ∀ s ∈ S, s ≠ 0 → (({s} + P) ∩ (S : Set (Fin d →₀ ℕ))).Nonempty

lemma isPSemigroup_def {d : ℕ} (P : Set (Fin d →₀ ℕ)) (S : AddSubmonoid (Fin d →₀ ℕ)) :
    IsPSemigroup P S =
      (S.FG ∧ ∀ s ∈ S, s ≠ 0 → (({s} + P) ∩ (S : Set (Fin d →₀ ℕ))).Nonempty) := by rfl

@[simp, grind =]
theorem isPSemigroup_iff {d : ℕ} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsPSemigroup P S ↔ S.FG ∧ ∀ s ∈ S, s ≠ 0 → ∃ p ∈ P, s + p ∈ S := by
  rw [isPSemigroup_def]
  refine and_congr_right fun _ ↦ forall₃_congr fun s _ _ ↦ ?_
  simp [Set.Nonempty]

/-- Characterization of $P$-semigroups in terms of the minimal generating set $\mathrm{msg}(S)$
(`Csemig_and_automata_arXiv.tex`, Section 1, Proposition 1, lines 119–125). -/
theorem isPSemigroup_iff_forall_msg {d : ℕ} {P : Set (Fin d →₀ ℕ)}
    {S : AddSubmonoid (Fin d →₀ ℕ)} (hS : S.FG) :
    IsPSemigroup P S ↔ ∀ a ∈ msg S, (({a} + P) ∩ (S : Set (Fin d →₀ ℕ))).Nonempty := by
  rw [isPSemigroup_def]
  simp only [hS, true_and]
  refine ⟨fun h a ha ↦ h a (mem_msg_iff.mp ha).1 (mem_msg_iff.mp ha).2.1, fun h s hs hs0 ↦ ?_⟩
  have hs_cl : s ∈ AddSubmonoid.closure (msg S) := (closure_msg S).symm ▸ hs
  have hdecomp : s = 0 ∨ ∃ a ∈ msg S, ∃ s' ∈ S, s = a + s' := by
    refine AddSubmonoid.closure_induction
      (fun a ha ↦ Or.inr ⟨a, ha, 0, zero_mem S, (add_zero a).symm⟩)
      (Or.inl rfl) ?_ hs_cl
    intro u v _ hv hu_ih hv_ih
    rcases hu_ih with rfl | ⟨a, ha, u', hu', rfl⟩
    · simpa using hv_ih
    · exact Or.inr ⟨a, ha, u' + v, add_mem hu' (closure_msg S ▸ hv), add_assoc a u' v⟩
  obtain ⟨a, ha, s', hs', rfl⟩ := hdecomp.resolve_left hs0
  obtain ⟨_, ⟨x, hx, p, hp, rfl⟩, hapS⟩ := h a ha
  rw [Set.mem_singleton_iff] at hx
  rw [hx] at hapS
  exact ⟨a + s' + p, ⟨a + s', rfl, p, hp, rfl⟩, by simpa [add_right_comm] using add_mem hapS hs'⟩

theorem IsPSemigroup.fg {d : ℕ} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (h : IsPSemigroup P S) : S.FG := h.1

theorem IsPSemigroup.exists_add_mem {d : ℕ} {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (h : IsPSemigroup P S) {s : Fin d →₀ ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∃ p ∈ P, s + p ∈ S :=
  (isPSemigroup_iff.mp h).2 s hs hs0

/-- A submonoid $S \le \mathbb{N}^d$ belongs to $\mathcal{S}(P)$ (within the framework of
$\mathcal{C}$-semigroups, Sections 2–5) if $S$ is a $\mathcal{C}$-semigroup satisfying the
$P$-semigroup condition $(\{s\} + P) \cap S \neq \emptyset$ for all $s \in S \setminus \{0\}$. -/
def IsCPSemigroup {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (S : AddSubmonoid (Fin d →₀ ℕ)) : Prop :=
  IsCSemigroup C S ∧ ∀ s ∈ S, s ≠ 0 → (({s} + P) ∩ (S : Set (Fin d →₀ ℕ))).Nonempty

lemma isCPSemigroup_def {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ))
    (S : AddSubmonoid (Fin d →₀ ℕ)) :
    IsCPSemigroup C P S =
      (IsCSemigroup C S ∧ ∀ s ∈ S, s ≠ 0 → (({s} + P) ∩ (S : Set (Fin d →₀ ℕ))).Nonempty) := by
  rfl

@[simp, grind =]
theorem isCPSemigroup_iff {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)}
    {S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsCPSemigroup C P S ↔ IsCSemigroup C S ∧ ∀ s ∈ S, s ≠ 0 → ∃ p ∈ P, s + p ∈ S := by
  rw [isCPSemigroup_def]
  refine and_congr_right fun _ ↦ forall₃_congr fun s _ _ ↦ ?_
  simp [Set.Nonempty]

theorem IsCPSemigroup.isCSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (h : IsCPSemigroup C P S) : IsCSemigroup C S := h.1

theorem IsCPSemigroup.exists_add_mem {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)}
    (h : IsCPSemigroup C P S) {s : Fin d →₀ ℕ} (hs : s ∈ S) (hs0 : s ≠ 0) :
    ∃ p ∈ P, s + p ∈ S :=
  (isCPSemigroup_iff.mp h).2 s hs hs0

theorem isCPSemigroup_iff_isCSemigroup_and_isPSemigroup {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)}
    (hC : C.FG) {P : Set (Fin d →₀ ℕ)} {S : AddSubmonoid (Fin d →₀ ℕ)} :
    IsCPSemigroup C P S ↔ IsCSemigroup C S ∧ IsPSemigroup P S := by
  rw [isCPSemigroup_def, isPSemigroup_def]
  exact ⟨fun ⟨hCS, hP⟩ ↦ ⟨hCS, hCS.fg hC, hP⟩, fun ⟨hCS, _, hP⟩ ↦ ⟨hCS, hP⟩⟩

theorem isCPSemigroup_self {d : ℕ} {C : AddSubmonoid (Fin d →₀ ℕ)} {P : Set (Fin d →₀ ℕ)}
    (hPC : (P ∩ C).Nonempty) : IsCPSemigroup C P C := by
  obtain ⟨p, hpP, hpC⟩ := hPC
  exact isCPSemigroup_iff.mpr ⟨isCSemigroup_self C, fun s hs _ ↦ ⟨p, hpP, add_mem hs hpC⟩⟩

/-- The type $\mathcal{S}(P)$ of all $\mathcal{C}$-semigroups that are $P$-semigroups. -/
abbrev CPSemigroup {d : ℕ} (C : AddSubmonoid (Fin d →₀ ℕ)) (P : Set (Fin d →₀ ℕ)) : Type :=
  {S : AddSubmonoid (Fin d →₀ ℕ) // IsCPSemigroup C P S}

end PSemigroups

end Papers.arxiv_2510_13612
