module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Tyagi, "Multiplicative Modular Nim
   (MuM)", arXiv:2507.08830 (v1), https://arxiv.org/abs/2507.08830. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08830.PrimeMuM
public import Mathlib.Data.Finset.Interval

import Mathlib.Algebra.Field.ZMod

/-!
# Sprague–Grundy Theory and Mumbers for MuM

This module formalizes the general Sprague–Grundy theory of Section 4 ("A Sprague-Grundy Theory
for MuM") of Satyam Tyagi's *Multiplicative Modular Nim (MuM)* (`arXiv:2507.08830v1`) under
standard Lean axioms, including the literal `mex_p` disproofs, the repaired nonzero-residue
`mexPNZ` mumber theory, Lemma 4.2, Theorem 4.1(2) for repaired mumbers, and the repaired
Proposition 4.3 multi-heap induction step. Concrete `p = 5` evaluators, counterexamples, Figures
1–2, Example 4.4, and Appendix A.1 (Table 3) live in `SpragueGrundyExamples.lean`.

1. **Literal `mexP` vs nonzero-residue `mexPNZ` and mumbers**:
   - `mexP` implements the paper's literal $\mathrm{mex}_p(S) = \min(\{0,\dots,p-1\} \setminus S)$.
     Because `0` is never a valid heap product modulo `p`, `mexP p ∅ = 0 ≠ 1` on `{1}`
     (`mumberLiteral_terminal_one_eq_zero`), collapsing both Theorem 4.1(1) and Theorem 4.1(2)
     (`not_mumberLiteral_eq_prod_mod`, `not_isPPosition_iff_mumberLiteral_eq_one`,
     `not_isPPosition_iff_mumberLiteralCompound_eq_one`).
   - `mexPNZ` restricts the candidate range to `Finset.Ico 1 p = {1, ..., p - 1}`, yielding the
     repaired mumber functions `mumber` (on `mumFullDigraph p`) and `mumberCompound` (on
     `mumCompoundDigraph p`).
   - **Theorem 4.1(2) (Unconditional for repaired `mexPNZ`)**:
     `isPPosition_mumFullDigraph_iff_mumber_eq_one` and
     `isPPosition_mumCompoundDigraph_iff_mumberCompound_eq_one` prove that `H` is a P-position if
     and only if its repaired mumber equals `1` (hence `mumberCompound p H = 1 ↔ H.prodZMod = 1`).
2. **Single-heap MuM digraph and base case (Lemma 4.2)**:
   - `SingleHeap p` and `singleHeapMuMDigraph p` model single-heap play, with
     `grundy_singleHeap_eq` (`G(h) = h % p - 1`), `grundy_singleHeap_eq_sub_one_mod`
     (`G(h) = (h - 1) % p`, reconciling with `translatedSubDigraph (p - 1)` via
     `sub_one_mod_eq_mod_sub_one`), `grundy_compound_singleton_eq`, `mumber_singleHeap_eq`
     (`MM(h) = h % p`), `mumberCompound_singleHeap_eq`, and `isPPosition_singleHeap_iff`
     (`IsPPosition h ↔ h % p = 1`).
3. **Repaired multi-heap induction step (Proposition 4.3) and disjunctive sum**:
   - `mumber_eq_prod_mod_of_gt` and `mumberCompound_eq_prod_mod_of_gt` prove the induction step
     `MM(H) = H.1.prod % p` under the required hypothesis `∃ h ∈ H.1, p < h`.
   - `grundy_singleHeap_cartSum`, `isPPosition_singleHeap_cartSum_iff`,
     `grundy_mumCompoundDigraph_cartSum`, and `isPPosition_mumCompoundDigraph_cartSum_iff` prove via
     `Digraph.grundy_cartSum` that the disjunctive sum of MuM games combines Grundy values via
     bitwise XOR (`^^^`).

## Main declarations

- `mexP`, `mumberLiteral`, `mumberLiteralCompound`, `mumberLiteral_terminal_one_eq_zero`,
  `mumberLiteral_eq_zero_of_options_eq_prod_mod`, `not_mumberLiteral_eq_prod_mod`,
  `not_isPPosition_iff_mumberLiteral_eq_one`, `not_isPPosition_iff_mumberLiteralCompound_eq_one`
- `mexPNZ`, `mexPNZ_eq_iff`, `mexPNZ_eq_iff_of_mem_Ico`, `mexPNZ_eq_one_iff`, `mumber`,
  `mumberCompound`, `isPPosition_mumFullDigraph_iff_mumber_eq_one`,
  `isPPosition_mumCompoundDigraph_iff_mumberCompound_eq_one`,
  `mumberCompound_eq_one_iff_prodZMod_eq_one`
- `SingleHeap`, `singleHeapMuMDigraph`, `sub_one_mod_eq_mod_sub_one`, `grundy_singleHeap_eq`,
  `grundy_singleHeap_eq_sub_one_mod`, `grundy_compound_singleton_eq`, `mumber_singleHeap_eq`,
  `mumberCompound_singleHeap_eq`, `isPPosition_singleHeap_iff`
- `mumber_eq_prod_mod_of_gt`, `mumberCompound_eq_prod_mod_of_gt`, `grundy_singleHeap_cartSum`,
  `isPPosition_singleHeap_cartSum_iff`, `grundy_mumCompoundDigraph_cartSum`,
  `isPPosition_mumCompoundDigraph_cartSum_iff`, `prod_mod_add`

## Source correspondence

- `myarticle.tex`:
  - Section 4, Theorem 4.1: `mexP`, `mexPNZ`,
    `mumber`, `mumberCompound`, `isPPosition_mumFullDigraph_iff_mumber_eq_one`,
    `isPPosition_mumCompoundDigraph_iff_mumberCompound_eq_one`,
    `mumberCompound_eq_one_iff_prodZMod_eq_one`, `not_mumberLiteral_eq_prod_mod`,
    `not_isPPosition_iff_mumberLiteral_eq_one`,
    `not_isPPosition_iff_mumberLiteralCompound_eq_one`, `grundy_singleHeap_cartSum`,
    `isPPosition_singleHeap_cartSum_iff`.
  - Lemma 4.2: `SingleHeap`, `singleHeapMuMDigraph`,
    `grundy_singleHeap_eq`, `grundy_singleHeap_eq_sub_one_mod`, `grundy_compound_singleton_eq`,
    `mumber_singleHeap_eq`, `mumberCompound_singleHeap_eq`, `isPPosition_singleHeap_iff`.
  - Proposition 4.3: `mumber_eq_prod_mod_of_gt`,
    `mumberCompound_eq_prod_mod_of_gt`.

## Formalization Notes

- **Erratum 2 (Literal `mex_p` includes `0`, Section 4)**: `mex_p(S) = min({0, ..., p - 1} \ S)`
  includes `0`, so `mex_p(∅) = 0 ≠ 1` on terminal `{1}` (`mumberLiteral_terminal_one_eq_zero`),
  refuting both Theorem 4.1(1) and Theorem 4.1(2) for `mumberLiteral` and
  `mumberLiteralCompound` (`not_mumberLiteral_eq_prod_mod`,
  `not_isPPosition_iff_mumberLiteral_eq_one`,
  `not_isPPosition_iff_mumberLiteralCompound_eq_one`). Restricting to `{1, ..., p - 1}`
  (`mexPNZ`) repairs Theorem 4.1(2) unconditionally and repairs the base case and `∃ h ∈ H.1,
  p < h` induction step.
-/

namespace Papers.arxiv_2507_08830

public section

open Function

/-! ### 1. Literal `mexP` vs nonzero-residue `mexPNZ` and mumbers -/

/-- Literal minimum excluded value over `{0, ..., p - 1}` as stated in Theorem 4.1 of the paper,
returning `0` if `Finset.range p ⊆ S`. -/
@[expose] def mexP (p : ℕ) (S : Finset ℕ) : ℕ :=
  if h : (Finset.range p \ S).Nonempty then (Finset.range p \ S).min' h else 0

/-- Definitional unfolding of `mexP`. -/
lemma mexP_def (p : ℕ) (S : Finset ℕ) :
    mexP p S = if h : (Finset.range p \ S).Nonempty then (Finset.range p \ S).min' h else 0 :=
  rfl

/-- If `0 < p` and `0 ∉ S`, then `mexP p S = 0`. -/
theorem mexP_eq_zero_of_notMem {p : ℕ} {S : Finset ℕ} (hp : 0 < p) (h0 : 0 ∉ S) :
    mexP p S = 0 := by
  have hmem : 0 ∈ Finset.range p \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, h0⟩
  rw [mexP_def]
  split_ifs with hne
  · exact Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 hmem)
  · exact absurd ⟨0, hmem⟩ hne

/-- Recursive mumber defined using the paper's literal `mexP` on `mumFullDigraph p`. -/
noncomputable def mumberLiteral (p : ℕ) [Fact p.Prime] : MuMPos p → ℕ :=
  (mumFullDigraph_wellFounded_flip p).fix fun H f ↦
    mexP p ((mumFullDigraph_isOutLocallyFinite p H).toFinset.attach.image
      fun H' ↦ f H'.1 ((mumFullDigraph_isOutLocallyFinite p H).mem_toFinset.mp H'.2))

/-- Recursive unfolding of `mumberLiteral`. -/
lemma mumberLiteral_def (p : ℕ) [Fact p.Prime] (H : MuMPos p) :
    mumberLiteral p H =
      mexP p ((mumFullDigraph_isOutLocallyFinite p H).toFinset.image (mumberLiteral p)) := by
  conv_lhs => rw [mumberLiteral, WellFounded.fix_eq]
  congr 1; ext n; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩

/-- Recursive mumber defined using the paper's literal `mexP` on `mumCompoundDigraph p`. -/
noncomputable def mumberLiteralCompound (p : ℕ) [Fact p.Prime] : MuMPos p → ℕ :=
  (mumCompoundDigraph_wellFounded_flip p).fix fun H f ↦
    mexP p ((mumCompoundDigraph_isOutLocallyFinite p H).toFinset.attach.image
      fun H' ↦ f H'.1 ((mumCompoundDigraph_isOutLocallyFinite p H).mem_toFinset.mp H'.2))

/-- Recursive unfolding of `mumberLiteralCompound`. -/
lemma mumberLiteralCompound_def (p : ℕ) [Fact p.Prime] (H : MuMPos p) :
    mumberLiteralCompound p H =
      mexP p ((mumCompoundDigraph_isOutLocallyFinite p H).toFinset.image
        (mumberLiteralCompound p)) := by
  conv_lhs => rw [mumberLiteralCompound, WellFounded.fix_eq]
  congr 1; ext n; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩

private lemma mumSubRel_singleton_one (p : ℕ) (H' : Multiset ℕ) : ¬ MuMSubRel p {1} H' := by
  rintro ⟨h, hh, r, hr1, _, hrh, _, _⟩
  rw [Multiset.mem_singleton] at hh
  omega

/-- **Erratum 2 (Base Case).** For any prime `p` and terminal singleton `{1}`, the literal `mexP`
recursion yields `0` rather than `1` in both `mumFullDigraph p` and `mumCompoundDigraph p`. -/
theorem mumberLiteral_terminal_one_eq_zero (p : ℕ) [hp : Fact p.Prime] (H : MuMPos p)
    (hH : H.1 = {1}) :
    mumberLiteral p H = 0 ∧ mumberLiteralCompound p H = 0 := by
  have hP1 : H.prodZMod = 1 := by rw [prodZMod_def, hH, Multiset.prod_singleton, Nat.cast_one]
  rw [mumberLiteral_def, mumberLiteralCompound_def]
  refine ⟨mexP_eq_zero_of_notMem hp.out.pos ?_, mexP_eq_zero_of_notMem hp.out.pos ?_⟩
  · rw [Finset.mem_image]; rintro ⟨H', hH', _⟩
    rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff, mumFullDigraph_adj] at hH'
    rcases hH' with hsub | ⟨hstr, _⟩
    · rw [mumSubDigraph_adj, hH] at hsub; exact mumSubRel_singleton_one p H'.1 hsub
    · exact hstr.1 hP1
  · rw [Finset.mem_image]; rintro ⟨H', hH', _⟩
    rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff, mumCompoundDigraph_adj] at hH'
    rcases hH' with hsub | ⟨hstr, _⟩
    · rw [mumSubDigraph_adj, hH] at hsub; exact mumSubRel_singleton_one p H'.1 hsub
    · exact hstr.1 hP1

/-- **Erratum 2 (Induction Collapse).** For any prime `p` and position `H`, if every option `H'`
of `H` had literal mumber equal to `H'.1.prod % p`, then `0` is absent from the option image (as
`¬ p ∣ H'.1.prod`), forcing `mumberLiteral p H = 0`. -/
theorem mumberLiteral_eq_zero_of_options_eq_prod_mod (p : ℕ) [hp : Fact p.Prime] (H : MuMPos p)
    (hopt : ∀ H', (mumFullDigraph p).Adj H H' → mumberLiteral p H' = H'.1.prod % p) :
    mumberLiteral p H = 0 := by
  rw [mumberLiteral_def]
  refine mexP_eq_zero_of_notMem hp.out.pos ?_
  rw [Finset.mem_image]
  rintro ⟨H', hH', h0⟩
  rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff] at hH'
  rw [hopt H' hH', Nat.dvd_iff_mod_eq_zero.symm] at h0
  exact H'.2.not_dvd_prod h0

/-- **Erratum 2 (Universal Disproof of Theorem 4.1(1) under Literal `mexP`).** The claim
`mumberLiteral p H = H.1.prod % p` fails already on `p = 2`, `H = {1}`. -/
theorem not_mumberLiteral_eq_prod_mod :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p), mumberLiteral p H = H.1.prod % p := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : MuMPos 2 := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, by decide⟩⟩
  have h0 : mumberLiteral 2 H = 0 := (mumberLiteral_terminal_one_eq_zero 2 H rfl).1
  have h1 : mumberLiteral 2 H = H.1.prod % 2 := h 2 H
  have hprod : H.1.prod % 2 = 1 := by decide
  omega

/-- **Erratum 2 (Universal Disproof of Theorem 4.1(2) in `mumFullDigraph` under Literal
`mexP`).** Under literal `mexP`, P-positions are not characterized by `mumberLiteral p H = 1`:
for `p = 2`, `{1}` is a P-position yet `mumberLiteral 2 {1} = 0`. -/
theorem not_isPPosition_iff_mumberLiteral_eq_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p),
      (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) H ↔
        mumberLiteral p H = 1 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : MuMPos 2 := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, by decide⟩⟩
  have hP : (mumFullDigraph 2).IsPPosition (mumFullDigraph_wellFounded_flip 2) H :=
    (isPPosition_mumFullDigraph_two_iff H).mpr (by rw [prodZMod_def]; rfl)
  have h1 : mumberLiteral 2 H = 1 := (h 2 H).mp hP
  have h0 : mumberLiteral 2 H = 0 := (mumberLiteral_terminal_one_eq_zero 2 H rfl).1
  omega

/-- **Erratum 2 (Universal Disproof of Theorem 4.1(2) in `mumCompoundDigraph` under Literal
`mexP`).** Under literal `mexP`, P-positions in `mumCompoundDigraph p` are not characterized by
`mumberLiteralCompound p H = 1`: for `p = 2`, `{1}` is a P-position yet
`mumberLiteralCompound 2 {1} = 0`. -/
theorem not_isPPosition_iff_mumberLiteralCompound_eq_one :
    ¬ ∀ (p : ℕ) [Fact p.Prime] (H : MuMPos p),
      (mumCompoundDigraph p).IsPPosition (mumCompoundDigraph_wellFounded_flip p) H ↔
        mumberLiteralCompound p H = 1 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : MuMPos 2 := ⟨{1}, isValidMuMPos_singleton.mpr ⟨le_rfl, by decide⟩⟩
  have hP : (mumCompoundDigraph 2).IsPPosition (mumCompoundDigraph_wellFounded_flip 2) H :=
    (isPPosition_mumCompoundDigraph_iff H).mpr (by rw [prodZMod_def]; rfl)
  have h1 : mumberLiteralCompound 2 H = 1 := (h 2 H).mp hP
  have h0 : mumberLiteralCompound 2 H = 0 := (mumberLiteral_terminal_one_eq_zero 2 H rfl).2
  omega

/-- Nonzero-residue minimum excluded value over `{1, ..., p - 1}`, returning `0` if
`Finset.Ico 1 p ⊆ S`. -/
@[expose] def mexPNZ (p : ℕ) (S : Finset ℕ) : ℕ :=
  if h : (Finset.Ico 1 p \ S).Nonempty then (Finset.Ico 1 p \ S).min' h else 0

/-- Definitional unfolding of `mexPNZ`. -/
lemma mexPNZ_def (p : ℕ) (S : Finset ℕ) :
    mexPNZ p S =
      if h : (Finset.Ico 1 p \ S).Nonempty then (Finset.Ico 1 p \ S).min' h else 0 :=
  rfl

private lemma mexPNZ_mem_sdiff {p : ℕ} {S : Finset ℕ} (h : (Finset.Ico 1 p \ S).Nonempty) :
    mexPNZ p S ∈ Finset.Ico 1 p \ S := by
  rw [mexPNZ_def]
  split_ifs
  exact Finset.min'_mem _ h

/-- When `Finset.Ico 1 p \ S` is nonempty, `mexPNZ p S` belongs to `Finset.Ico 1 p`. -/
theorem mexPNZ_mem_Ico {p : ℕ} {S : Finset ℕ} (h : (Finset.Ico 1 p \ S).Nonempty) :
    mexPNZ p S ∈ Finset.Ico 1 p :=
  (Finset.mem_sdiff.mp (mexPNZ_mem_sdiff h)).1

/-- When `Finset.Ico 1 p \ S` is nonempty, `mexPNZ p S` does not belong to `S`. -/
theorem mexPNZ_notMem {p : ℕ} {S : Finset ℕ} (h : (Finset.Ico 1 p \ S).Nonempty) :
    mexPNZ p S ∉ S :=
  (Finset.mem_sdiff.mp (mexPNZ_mem_sdiff h)).2

/-- Every `b ∈ Finset.Ico 1 p` outside `S` bounds `mexPNZ p S` from above. -/
theorem mexPNZ_le_of_notMem {p : ℕ} {S : Finset ℕ} {b : ℕ} (hbIco : b ∈ Finset.Ico 1 p)
    (hbS : b ∉ S) : mexPNZ p S ≤ b := by
  have hmem : b ∈ Finset.Ico 1 p \ S := Finset.mem_sdiff.mpr ⟨hbIco, hbS⟩
  rw [mexPNZ_def]
  split_ifs with hne
  · exact Finset.min'_le _ b hmem
  · exact absurd ⟨b, hmem⟩ hne

/-- Every `b ≥ 1` strictly smaller than `mexPNZ p S` belongs to `S`. -/
theorem of_lt_mexPNZ {p : ℕ} {S : Finset ℕ} {b : ℕ} (hb1 : 1 ≤ b) (hbm : b < mexPNZ p S) :
    b ∈ S := by
  rw [mexPNZ_def] at hbm
  split_ifs at hbm with hne
  · have hltp : (Finset.Ico 1 p \ S).min' hne < p :=
      (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).1).2
    have hbIco : b ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hb1, lt_trans hbm hltp⟩
    by_contra hbS
    exact (Finset.min'_le _ b (Finset.mem_sdiff.mpr ⟨hbIco, hbS⟩)).not_gt hbm
  · omega

/-- Characterization of `mexPNZ p S = m` for `m ∈ Finset.Ico 1 p`. -/
theorem mexPNZ_eq_iff_of_mem_Ico {p : ℕ} {S : Finset ℕ} {m : ℕ} (hm : m ∈ Finset.Ico 1 p) :
    mexPNZ p S = m ↔ m ∉ S ∧ ∀ b ∈ Finset.Ico 1 p, b < m → b ∈ S := by
  constructor
  · rintro rfl
    have hm1 : 1 ≤ mexPNZ p S := (Finset.mem_Ico.mp hm).1
    have hne : (Finset.Ico 1 p \ S).Nonempty := by
      by_contra hem; rw [mexPNZ_def] at hm1; split_ifs at hm1; omega
    exact ⟨mexPNZ_notMem hne, fun b hb hlt ↦ of_lt_mexPNZ (Finset.mem_Ico.mp hb).1 hlt⟩
  · rintro ⟨hmS, hlt⟩
    have hne : (Finset.Ico 1 p \ S).Nonempty := ⟨m, Finset.mem_sdiff.mpr ⟨hm, hmS⟩⟩
    exact le_antisymm (mexPNZ_le_of_notMem hm hmS)
      (not_lt.mp fun h ↦ mexPNZ_notMem hne (hlt (mexPNZ p S) (mexPNZ_mem_Ico hne) h))

/-- Complete characterization of `mexPNZ p S = m`. -/
theorem mexPNZ_eq_iff {p : ℕ} {S : Finset ℕ} {m : ℕ} :
    mexPNZ p S = m ↔
      (m ∈ Finset.Ico 1 p ∧ m ∉ S ∧ ∀ b ∈ Finset.Ico 1 p, b < m → b ∈ S) ∨
        (m = 0 ∧ Finset.Ico 1 p ⊆ S) := by
  by_cases hne : (Finset.Ico 1 p \ S).Nonempty
  · have hmIco : mexPNZ p S ∈ Finset.Ico 1 p := mexPNZ_mem_Ico hne
    have hnotSub : ¬ Finset.Ico 1 p ⊆ S := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
      exact not_not.mpr hne
    exact ⟨by rintro rfl; exact .inl ⟨hmIco, (mexPNZ_eq_iff_of_mem_Ico hmIco).mp rfl⟩,
      by rintro (⟨hm, hrest⟩ | ⟨_, hsub⟩)
         · exact (mexPNZ_eq_iff_of_mem_Ico hm).mpr hrest
         · exact absurd hsub hnotSub⟩
  · have hsub : Finset.Ico 1 p ⊆ S :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hm0 : mexPNZ p S = 0 := by rw [mexPNZ_def]; split_ifs; rfl
    rw [hm0]
    exact ⟨fun h0 ↦ .inr ⟨h0.symm, hsub⟩, fun h ↦ by
      rcases h with ⟨hm, hmS, _⟩ | ⟨rfl, _⟩
      · exact absurd (hsub hm) hmS
      · rfl⟩

/-- Evaluating `mexPNZ p` on `Finset.Ico 1 p \ {a}` for `a ∈ Finset.Ico 1 p` returns `a`. -/
@[simp, grind =]
theorem mexPNZ_sdiff_singleton {p a : ℕ} (ha : a ∈ Finset.Ico 1 p) :
    mexPNZ p (Finset.Ico 1 p \ {a}) = a := by
  refine (mexPNZ_eq_iff_of_mem_Ico ha).mpr ⟨?_, fun b hb hlt ↦ ?_⟩
  · simp
  · exact Finset.mem_sdiff.mpr ⟨hb, Finset.notMem_singleton.mpr (ne_of_lt hlt)⟩

/-- For `1 < p`, `mexPNZ p S = 1` if and only if `1 ∉ S`. -/
theorem mexPNZ_eq_one_iff {p : ℕ} (hp : 1 < p) {S : Finset ℕ} :
    mexPNZ p S = 1 ↔ 1 ∉ S := by
  rw [mexPNZ_eq_iff_of_mem_Ico (Finset.mem_Ico.mpr ⟨le_rfl, hp⟩)]
  exact ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, fun b hb hlt ↦ by rw [Finset.mem_Ico] at hb; omega⟩⟩

/-- Repaired mumber function on `mumFullDigraph p` using `mexPNZ p`. -/
noncomputable def mumber (p : ℕ) [Fact p.Prime] : MuMPos p → ℕ :=
  (mumFullDigraph_wellFounded_flip p).fix fun H f ↦
    mexPNZ p ((mumFullDigraph_isOutLocallyFinite p H).toFinset.attach.image
      fun H' ↦ f H'.1 ((mumFullDigraph_isOutLocallyFinite p H).mem_toFinset.mp H'.2))

/-- Recursive unfolding of `mumber`. -/
lemma mumber_def (p : ℕ) [Fact p.Prime] (H : MuMPos p) :
    mumber p H =
      mexPNZ p ((mumFullDigraph_isOutLocallyFinite p H).toFinset.image (mumber p)) := by
  conv_lhs => rw [mumber, WellFounded.fix_eq]
  congr 1; ext n; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩

/-- Computing `mumber p H` from any explicit `Finset ℕ` matching the option mumbers of `H`. -/
theorem mumber_eq_mexPNZ_of_eq {p : ℕ} [Fact p.Prime] {H : MuMPos p} {S : Finset ℕ}
    (hS : ∀ n : ℕ, n ∈ S ↔ ∃ H', (mumFullDigraph p).Adj H H' ∧ mumber p H' = n) :
    mumber p H = mexPNZ p S := by
  rw [mumber_def]; congr 1; ext n
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff]
  exact (hS n).symm

/-- Repaired mumber function on `mumCompoundDigraph p` using `mexPNZ p`. -/
noncomputable def mumberCompound (p : ℕ) [Fact p.Prime] : MuMPos p → ℕ :=
  (mumCompoundDigraph_wellFounded_flip p).fix fun H f ↦
    mexPNZ p ((mumCompoundDigraph_isOutLocallyFinite p H).toFinset.attach.image
      fun H' ↦ f H'.1 ((mumCompoundDigraph_isOutLocallyFinite p H).mem_toFinset.mp H'.2))

/-- Recursive unfolding of `mumberCompound`. -/
lemma mumberCompound_def (p : ℕ) [Fact p.Prime] (H : MuMPos p) :
    mumberCompound p H =
      mexPNZ p ((mumCompoundDigraph_isOutLocallyFinite p H).toFinset.image
        (mumberCompound p)) := by
  conv_lhs => rw [mumberCompound, WellFounded.fix_eq]
  congr 1; ext n; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩

/-- Computing `mumberCompound p H` from any explicit `Finset ℕ` matching the option mumbers. -/
theorem mumberCompound_eq_mexPNZ_of_eq {p : ℕ} [Fact p.Prime] {H : MuMPos p} {S : Finset ℕ}
    (hS : ∀ n : ℕ, n ∈ S ↔ ∃ H', (mumCompoundDigraph p).Adj H H' ∧ mumberCompound p H' = n) :
    mumberCompound p H = mexPNZ p S := by
  rw [mumberCompound_def]
  congr 1
  ext n
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff]
  exact (hS n).symm

/-- **Theorem 4.1(2) (Unconditional P-Position Characterization in `mumFullDigraph`).** For any
prime `p` and position `H`, `H` is a P-position in `mumFullDigraph p` if and only if its repaired
mumber equals `1`. -/
theorem isPPosition_mumFullDigraph_iff_mumber_eq_one (p : ℕ) [hp : Fact p.Prime] (H : MuMPos p) :
    (mumFullDigraph p).IsPPosition (mumFullDigraph_wellFounded_flip p) H ↔ mumber p H = 1 := by
  induction H using (mumFullDigraph_wellFounded_flip p).induction with
  | h H ih =>
    rw [Digraph.isPPosition_iff, mumber_def, mexPNZ_eq_one_iff hp.out.one_lt]
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff,
      not_exists, not_and]
    exact forall_congr' fun H' ↦ imp_congr_right fun hadj ↦ not_congr (ih H' hadj)

/-- **Theorem 4.1(2) (Unconditional P-Position Characterization in `mumCompoundDigraph`).** For
any prime `p` and position `H`, `H` is a P-position in `mumCompoundDigraph p` if and only if its
repaired compound mumber equals `1`. -/
theorem isPPosition_mumCompoundDigraph_iff_mumberCompound_eq_one (p : ℕ) [hp : Fact p.Prime]
    (H : MuMPos p) :
    (mumCompoundDigraph p).IsPPosition (mumCompoundDigraph_wellFounded_flip p) H ↔
      mumberCompound p H = 1 := by
  induction H using (mumCompoundDigraph_wellFounded_flip p).induction with
  | h H ih =>
    rw [Digraph.isPPosition_iff, mumberCompound_def, mexPNZ_eq_one_iff hp.out.one_lt]
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff,
      not_exists, not_and]
    exact forall_congr' fun H' ↦ imp_congr_right fun hadj ↦ not_congr (ih H' hadj)

/-- **Theorem 4.1(2) Corollary (`mumberCompound = 1 ↔ prodZMod = 1`).** For any prime `p` and
position `H`, `mumberCompound p H = 1` if and only if `H.prodZMod = 1`. -/
theorem mumberCompound_eq_one_iff_prodZMod_eq_one (p : ℕ) [Fact p.Prime] (H : MuMPos p) :
    mumberCompound p H = 1 ↔ H.prodZMod = 1 :=
  (isPPosition_mumCompoundDigraph_iff_mumberCompound_eq_one p H).symm.trans
    (isPPosition_mumCompoundDigraph_iff H)

/-! ### 2. Single-heap MuM digraph and base case (Lemma 4.2) -/

/-- A valid single-heap size for modulus `p`: a positive integer not divisible by `p`. -/
@[ext]
structure SingleHeap (p : ℕ) : Type where
  /-- The heap size. -/
  val : ℕ
  /-- Validity invariant: `1 ≤ val` and `¬ p ∣ val`. -/
  property : 1 ≤ val ∧ ¬ p ∣ val

instance instInhabitedSingleHeap (p : ℕ) [Fact p.Prime] : Inhabited (SingleHeap p) :=
  ⟨⟨1, le_rfl, (Fact.out : p.Prime).not_dvd_one⟩⟩

namespace SingleHeap

/-- Injectivity of `SingleHeap.val`. -/
theorem val_injective (p : ℕ) : Function.Injective (fun h : SingleHeap p ↦ h.1) :=
  fun _ _ heq ↦ SingleHeap.ext heq

/-- Embedding a single heap `h` as a singleton `MuMPos p`. -/
@[expose] def toMuMPos {p : ℕ} (h : SingleHeap p) : MuMPos p :=
  ⟨{h.1}, isValidMuMPos_singleton.mpr h.2⟩

/-- Definitional unfolding of `SingleHeap.toMuMPos`. -/
lemma toMuMPos_def {p : ℕ} (h : SingleHeap p) :
    h.toMuMPos = ⟨{h.1}, isValidMuMPos_singleton.mpr h.2⟩ := rfl

/-- Underlying multiset of `h.toMuMPos`. -/
@[simp, grind =]
theorem toMuMPos_val {p : ℕ} (h : SingleHeap p) : h.toMuMPos.1 = {h.1} := rfl

end SingleHeap

/-- The single-heap MuM game digraph for modulus `p`, where `h → h'` iff `h' = h - r` for some
`1 ≤ r < p` with `r < h`. -/
@[expose] def singleHeapMuMDigraph (p : ℕ) : Digraph (SingleHeap p) where
  Adj h h' := ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ r < h.1 ∧ h'.1 = h.1 - r

/-- Adjacency characterization for `singleHeapMuMDigraph`. -/
@[simp]
theorem singleHeapMuMDigraph_adj {p : ℕ} {h h' : SingleHeap p} :
    (singleHeapMuMDigraph p).Adj h h' ↔ ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ r < h.1 ∧ h'.1 = h.1 - r :=
  .rfl

/-- Every move in `singleHeapMuMDigraph p` strictly decreases the heap size. -/
theorem singleHeapMuMDigraph_val_lt {p : ℕ} {h h' : SingleHeap p}
    (hadj : (singleHeapMuMDigraph p).Adj h h') : h'.1 < h.1 := by
  rcases hadj with ⟨r, hr1, _, hrh, heq⟩
  rw [heq]
  omega

/-- The reverse move relation of `singleHeapMuMDigraph p` is well-founded. -/
theorem singleHeapMuMDigraph_wellFounded_flip (p : ℕ) :
    WellFounded (flip (singleHeapMuMDigraph p).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := fun h : SingleHeap p ↦ h.1)
    singleHeapMuMDigraph_val_lt

/-- Every vertex in `singleHeapMuMDigraph p` has finitely many outgoing moves. -/
theorem singleHeapMuMDigraph_isOutLocallyFinite (p : ℕ) :
    (singleHeapMuMDigraph p).IsOutLocallyFinite := by
  intro h
  have hsub :
      (fun x : SingleHeap p ↦ x.1) '' (singleHeapMuMDigraph p).outNeighborSet h ⊆
        (Finset.range h.1 : Set ℕ) := by
    rintro _ ⟨h', hadj, rfl⟩
    exact Finset.mem_range.mpr (singleHeapMuMDigraph_val_lt hadj)
  exact ((Finset.range h.1).finite_toSet.subset hsub).of_finite_image
    (SingleHeap.val_injective p).injOn

private lemma not_isStranded_toMuMPos {p : ℕ} [Fact p.Prime] (h : SingleHeap p) :
    ¬ IsStranded p h.toMuMPos := by
  intro hstr
  have hcard := two_le_card_of_isStranded hstr
  rw [SingleHeap.toMuMPos_val, Multiset.card_singleton] at hcard
  omega

private lemma mumFullDigraph_toMuMPos_iff {p : ℕ} [Fact p.Prime] (h : SingleHeap p)
    (H' : MuMPos p) :
    (mumFullDigraph p).Adj h.toMuMPos H' ↔
      ∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ H' = h'.toMuMPos := by
  constructor
  · intro hadj
    rcases hadj with hsub | ⟨hstr, _⟩
    · rcases hsub with ⟨x, hx, r, hr1, hrp, hrx, hndvd, hH'⟩
      rw [SingleHeap.toMuMPos_val, Multiset.mem_singleton] at hx
      subst hx
      have her : ({h.1} : Multiset ℕ).erase h.1 = 0 := Multiset.erase_cons_head h.1 0
      rw [SingleHeap.toMuMPos_val, her] at hH'
      let h' : SingleHeap p := ⟨h.1 - r, by omega, hndvd⟩
      refine ⟨h', ⟨r, hr1, hrp, hrx, rfl⟩, MuMPos.ext ?_⟩
      exact hH'
    · exact absurd hstr (not_isStranded_toMuMPos h)
  · rintro ⟨h', ⟨r, hr1, hrp, hrx, hval⟩, rfl⟩
    refine .inl ⟨h.1, Multiset.mem_singleton_self h.1, r, hr1, hrp, hrx, ?_, ?_⟩
    · rw [← hval]
      exact h'.2.2
    · have her : ({h.1} : Multiset ℕ).erase h.1 = 0 := Multiset.erase_cons_head h.1 0
      change ({h'.1} : Multiset ℕ) = (h.1 - r) ::ₘ (({h.1} : Multiset ℕ).erase h.1)
      rw [her, ← hval]
      rfl

private lemma mumCompoundDigraph_toMuMPos_iff {p : ℕ} [Fact p.Prime] (h : SingleHeap p)
    (H' : MuMPos p) :
    (mumCompoundDigraph p).Adj h.toMuMPos H' ↔
      ∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ H' = h'.toMuMPos := by
  rw [← mumFullDigraph_toMuMPos_iff h H', mumFullDigraph_adj, mumCompoundDigraph_adj]
  exact or_congr_right
    ⟨fun ⟨hstr, _⟩ ↦ absurd hstr (not_isStranded_toMuMPos h),
      fun ⟨hstr, _⟩ ↦ absurd hstr (not_isStranded_toMuMPos h)⟩

private lemma singleHeap_options_mod_lt {p : ℕ} (h : SingleHeap p)
    (hlt : h.1 < p) :
    ∀ b : ℕ, (∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ h'.1 % p = b) ↔
      b ∈ Finset.Ico 1 h.1 := by
  intro b
  constructor
  · rintro ⟨h', ⟨r, hr1, _, hrh, heq⟩, rfl⟩
    rw [heq]
    have hmod : (h.1 - r) % p = h.1 - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro hb
    rw [Finset.mem_Ico] at hb
    have hbp : b < p := lt_trans hb.2 hlt
    have hndvd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb.1 hbp
    let h' : SingleHeap p := ⟨b, hb.1, hndvd⟩
    have hsub : h.1 - (h.1 - b) = b := by omega
    exact ⟨h', ⟨h.1 - b, by omega, by omega, by omega, hsub.symm⟩, Nat.mod_eq_of_lt hbp⟩

private lemma singleHeap_options_mod_gt {p : ℕ} [hp : Fact p.Prime] (h : SingleHeap p)
    (hgt : p < h.1) :
    ∀ b : ℕ, (∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ h'.1 % p = b) ↔
      b ∈ Finset.Ico 1 p \ {h.1 % p} := by
  intro b
  constructor
  · rintro ⟨h', ⟨r, hr1, hrp, hrh, heq⟩, rfl⟩
    have hndvd : ¬ p ∣ (h.1 - r) := heq ▸ h'.2.2
    rw [heq]
    have hpos : 0 < (h.1 - r) % p :=
      Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hltp : (h.1 - r) % p < p := Nat.mod_lt _ hp.out.pos
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hltp⟩, Finset.notMem_singleton.mpr ?_⟩
    intro heqm
    have hcast : (((h.1 - r : ℕ) : ZMod p)) = (h.1 : ZMod p) := by
      rw [← ZMod.natCast_mod, heqm, ZMod.natCast_mod]
    rw [Nat.cast_sub (le_of_lt hrh)] at hcast
    have hr0 : (r : ZMod p) = 0 := sub_eq_self.mp hcast
    rw [ZMod.natCast_eq_zero_iff] at hr0
    have hle : p ≤ r := Nat.le_of_dvd hr1 hr0
    omega
  · intro hb
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hb
    rcases hb with ⟨⟨hb1, hbp⟩, hbne⟩
    let r : ℕ := ((h.1 : ZMod p) - (b : ZMod p)).val
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hval0 : ((h.1 : ZMod p) - (b : ZMod p)).val = 0 := by omega
      rw [ZMod.val_eq_zero, sub_eq_zero] at hval0
      have hmod : h.1 % p = b % p := by simpa only [← ZMod.natCast_eq_natCast_iff'] using hval0
      rw [Nat.mod_eq_of_lt hbp] at hmod
      exact hbne hmod.symm
    have hrp : r < p := ZMod.val_lt _
    have hrh : r < h.1 := lt_trans hrp hgt
    have hcast : (((h.1 - r : ℕ) : ZMod p)) = (b : ZMod p) := by
      rw [Nat.cast_sub (le_of_lt hrh), ZMod.natCast_zmod_val]; ring
    have hb_ne : (b : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hb1 hbp
    have hndvd : ¬ p ∣ (h.1 - r) := by rw [← ZMod.natCast_eq_zero_iff, hcast]; exact hb_ne
    have hmod : (h.1 - r) % p = b := by
      have h1 : (h.1 - r) % p = b % p := by simpa only [← ZMod.natCast_eq_natCast_iff'] using hcast
      rwa [Nat.mod_eq_of_lt hbp] at h1
    exact ⟨⟨h.1 - r, by omega, hndvd⟩, ⟨r, hr1, hrp, hrh, rfl⟩, hmod⟩

private lemma singleHeap_val_mod_mem_Ico {p : ℕ} [hp : Fact p.Prime] (h : SingleHeap p) :
    h.1 % p ∈ Finset.Ico 1 p :=
  Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ h.2.2 (Nat.dvd_of_mod_eq_zero h0),
    Nat.mod_lt _ hp.out.pos⟩

private lemma singleHeap_val_mod_notMem {p : ℕ} [Fact p.Prime] (h : SingleHeap p) :
    ¬ ∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ h'.1 % p = h.1 % p := by
  have hne : h.1 ≠ p := fun heq ↦ h.2.2 (by rw [heq])
  rcases lt_trichotomy h.1 p with hlt | heq | hgt
  · rw [singleHeap_options_mod_lt h hlt, Nat.mod_eq_of_lt hlt, Finset.mem_Ico]
    omega
  · exact absurd heq hne
  · rw [singleHeap_options_mod_gt h hgt]
    simp

private lemma singleHeap_lt_val_mod_mem {p : ℕ} [Fact p.Prime] (h : SingleHeap p) {b : ℕ}
    (hb : b ∈ Finset.Ico 1 p) (hlt : b < h.1 % p) :
    ∃ h' : SingleHeap p, (singleHeapMuMDigraph p).Adj h h' ∧ h'.1 % p = b := by
  have hne : h.1 ≠ p := by
    intro heq
    apply h.2.2
    rw [heq]
  rcases lt_trichotomy h.1 p with hltp | heq | hgtp
  · rw [singleHeap_options_mod_lt h hltp, Finset.mem_Ico]
    rw [Nat.mod_eq_of_lt hltp] at hlt
    exact ⟨(Finset.mem_Ico.mp hb).1, hlt⟩
  · exact absurd heq hne
  · rw [singleHeap_options_mod_gt h hgtp]
    exact Finset.mem_sdiff.mpr ⟨hb, Finset.notMem_singleton.mpr (ne_of_lt hlt)⟩

/-- For `1 ≤ h` and `¬ p ∣ h`, `(h - 1) % p = h % p - 1`. -/
theorem sub_one_mod_eq_mod_sub_one {p h : ℕ} (hh : 1 ≤ h) (hndvd : ¬ p ∣ h) :
    (h - 1) % p = h % p - 1 := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hpos : 0 < h % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hdiv : h = p * (h / p) + h % p := (Nat.div_add_mod h p).symm
  have hsub : h - 1 = p * (h / p) + (h % p - 1) := by omega
  rw [hsub, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt h hp; omega)

/-- **Lemma 4.2 (Single-Heap Classical Grundy Value).** For a prime modulus `p` and any valid
single heap `h`, the classical Grundy value in `singleHeapMuMDigraph p` equals `h.1 % p - 1`. -/
theorem grundy_singleHeap_eq (p : ℕ) [hp : Fact p.Prime] (h : SingleHeap p) :
    (singleHeapMuMDigraph p).grundy (singleHeapMuMDigraph_wellFounded_flip p)
      (singleHeapMuMDigraph_isOutLocallyFinite p) h = h.1 % p - 1 := by
  induction h using (singleHeapMuMDigraph_wellFounded_flip p).induction with
  | h h ih =>
    have hm1 : 1 ≤ h.1 % p := (Finset.mem_Ico.mp (singleHeap_val_mod_mem_Ico h)).1
    refine Digraph.grundy_eq_iff.mpr ⟨fun h' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih h' hadj]
      intro heq
      have h'1 : 1 ≤ h'.1 % p := (Finset.mem_Ico.mp (singleHeap_val_mod_mem_Ico h')).1
      have hmod : h'.1 % p = h.1 % p := by omega
      exact singleHeap_val_mod_notMem h ⟨h', hadj, hmod⟩
    · have hb1 : b + 1 ∈ Finset.Ico 1 p := by
        have hltp : h.1 % p < p := Nat.mod_lt _ hp.out.pos
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      obtain ⟨h', hadj, hmod⟩ := singleHeap_lt_val_mod_mem h hb1 (by omega)
      refine ⟨h', hadj, ?_⟩
      rw [ih h' hadj, hmod]
      omega

/-- **Lemma 4.2 (Single-Heap Grundy Value in `(h - 1) % p` Form).** For a prime modulus `p` and
any valid single heap `h`, the classical Grundy value in `singleHeapMuMDigraph p` equals
`(h.1 - 1) % p`, reconciling with `translatedSubDigraph (p - 1)`. -/
theorem grundy_singleHeap_eq_sub_one_mod (p : ℕ) [Fact p.Prime] (h : SingleHeap p) :
    (singleHeapMuMDigraph p).grundy (singleHeapMuMDigraph_wellFounded_flip p)
      (singleHeapMuMDigraph_isOutLocallyFinite p) h = (h.1 - 1) % p :=
  (grundy_singleHeap_eq p h).trans (sub_one_mod_eq_mod_sub_one h.2.1 h.2.2).symm

/-- **Lemma 4.2 (Singleton Classical Grundy Value in `mumCompoundDigraph`).** For a prime modulus
`p` and any valid single heap `h`, the classical Grundy value of `h.toMuMPos` in
`mumCompoundDigraph p` equals `h.1 % p - 1`. -/
theorem grundy_compound_singleton_eq (p : ℕ) [Fact p.Prime] (h : SingleHeap p) :
    (mumCompoundDigraph p).grundy (mumCompoundDigraph_wellFounded_flip p)
      (mumCompoundDigraph_isOutLocallyFinite p) h.toMuMPos = h.1 % p - 1 := by
  rw [← grundy_singleHeap_eq p h]
  induction h using (singleHeapMuMDigraph_wellFounded_flip p).induction with
  | h h ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun H' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨h', hadj', rfl⟩ := (mumCompoundDigraph_toMuMPos_iff h H').mp hadj
      rw [ih h' hadj']; exact Digraph.grundy_ne_of_adj hadj'
    · obtain ⟨h', hadj', hb'⟩ := Digraph.exists_adj_grundy_eq hb
      exact ⟨h'.toMuMPos, (mumCompoundDigraph_toMuMPos_iff h _).mpr ⟨h', hadj', rfl⟩,
        (ih h' hadj').trans hb'⟩

private lemma mumber_singleHeap_aux {p : ℕ} [Fact p.Prime] (f : MuMPos p → ℕ)
    (hf : ∀ h : SingleHeap p, f h.toMuMPos =
      mexPNZ p ((singleHeapMuMDigraph_isOutLocallyFinite p h).toFinset.image
        (fun h' ↦ f h'.toMuMPos))) (h : SingleHeap p) :
    f h.toMuMPos = h.1 % p := by
  induction h using (singleHeapMuMDigraph_wellFounded_flip p).induction with
  | h h ih =>
    rw [hf h]
    refine (mexPNZ_eq_iff_of_mem_Ico (singleHeap_val_mod_mem_Ico h)).mpr
      ⟨?_, fun b hb hlt ↦ ?_⟩
    · rw [Finset.mem_image]; rintro ⟨h', hh', hEq⟩
      rw [Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff] at hh'
      rw [ih h' hh'] at hEq
      exact singleHeap_val_mod_notMem h ⟨h', hh', hEq⟩
    · obtain ⟨h', hadj, hmod⟩ := singleHeap_lt_val_mod_mem h hb hlt
      rw [Finset.mem_image]
      exact ⟨h', (Set.Finite.mem_toFinset _).mpr hadj, (ih h' hadj).trans hmod⟩

/-- **Lemma 4.2 (Single-Heap Mumber in `mumFullDigraph`).** For a prime modulus `p` and any valid
single heap `h`, `mumber p h.toMuMPos = h.1 % p`. -/
theorem mumber_singleHeap_eq (p : ℕ) [Fact p.Prime] (h : SingleHeap p) :
    mumber p h.toMuMPos = h.1 % p := by
  refine mumber_singleHeap_aux (mumber p) (fun x ↦ ?_) h
  rw [mumber_def]; congr 1; ext n
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff,
    mumFullDigraph_toMuMPos_iff]
  exact ⟨fun ⟨H', ⟨h', hadj, hEq⟩, heq⟩ ↦ ⟨h', hadj, hEq ▸ heq⟩,
    fun ⟨h', hadj, heq⟩ ↦ ⟨h'.toMuMPos, ⟨h', hadj, rfl⟩, heq⟩⟩

/-- **Lemma 4.2 (Single-Heap Mumber in `mumCompoundDigraph`).** For a prime modulus `p` and any
valid single heap `h`, `mumberCompound p h.toMuMPos = h.1 % p`. -/
theorem mumberCompound_singleHeap_eq (p : ℕ) [Fact p.Prime] (h : SingleHeap p) :
    mumberCompound p h.toMuMPos = h.1 % p := by
  refine mumber_singleHeap_aux (mumberCompound p) (fun x ↦ ?_) h
  rw [mumberCompound_def]; congr 1; ext n
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff,
    mumCompoundDigraph_toMuMPos_iff]
  exact ⟨fun ⟨H', ⟨h', hadj, hEq⟩, heq⟩ ↦ ⟨h', hadj, hEq ▸ heq⟩,
    fun ⟨h', hadj, heq⟩ ↦ ⟨h'.toMuMPos, ⟨h', hadj, rfl⟩, heq⟩⟩

/-- **Lemma 4.2 (Single-Heap P-Position Characterization).** For a prime modulus `p`, a single
heap `h` is a P-position in `singleHeapMuMDigraph p` if and only if `h.1 % p = 1`. -/
theorem isPPosition_singleHeap_iff (p : ℕ) [Fact p.Prime] (h : SingleHeap p) :
    (singleHeapMuMDigraph p).IsPPosition (singleHeapMuMDigraph_wellFounded_flip p) h ↔
      h.1 % p = 1 := by
  rw [← Digraph.grundy_eq_zero_iff_isPPosition
      (hfin := singleHeapMuMDigraph_isOutLocallyFinite p),
    grundy_singleHeap_eq]
  have hm1 : 1 ≤ h.1 % p := (Finset.mem_Ico.mp (singleHeap_val_mod_mem_Ico h)).1
  omega

/-! ### 3. Repaired multi-heap induction step (Proposition 4.3) and disjunctive sum -/

private lemma not_isStranded_of_exists_gt {p : ℕ} {H : MuMPos p} (hgt : ∃ h ∈ H.1, p < h) :
    ¬ IsStranded p H := by
  obtain ⟨h, hh, hph⟩ := hgt
  intro hstr
  have hlt := hstr.2.1 h hh
  omega

/-- When `H` contains at least one heap strictly greater than `p` (`p` prime), the modular
products `H'.1.prod % p` of its legal subtraction options `H'` sweep through
`Finset.Ico 1 p \ {H.1.prod % p}`. -/
theorem mumSubDigraph_options_prod_mod (p : ℕ) [hp : Fact p.Prime] {H : MuMPos p}
    (hgt : ∃ h ∈ H.1, p < h) :
    ∀ b : ℕ, (∃ H' : MuMPos p, (mumSubDigraph p).Adj H H' ∧ H'.1.prod % p = b) ↔
      b ∈ Finset.Ico 1 p \ {H.1.prod % p} := by
  intro b
  constructor
  · rintro ⟨H', hadj, rfl⟩
    have hpos : 0 < H'.1.prod % p :=
      Nat.pos_of_ne_zero (fun h0 ↦ H'.2.not_dvd_prod (Nat.dvd_of_mod_eq_zero h0))
    have hltp : H'.1.prod % p < p := Nat.mod_lt _ hp.out.pos
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hltp⟩, Finset.notMem_singleton.mpr ?_⟩
    intro heq
    rcases hadj with ⟨h, hh, r, hr1, _, hrh, _, hHeq⟩
    let m : ZMod p := ((H.1.erase h).prod : ZMod p)
    have hm_ne : m ≠ 0 := prodZMod_ne_zero ⟨H.1.erase h, H.2.erase h⟩
    have hprodH : (H.1.prod : ZMod p) = (h : ZMod p) * m := by
      conv_lhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
    have hprodH' : (H'.1.prod : ZMod p) = ((h : ZMod p) - (r : ZMod p)) * m := by
      rw [hHeq, Multiset.prod_cons, Nat.cast_mul, Nat.cast_sub (le_of_lt hrh)]
    have hcast : (H'.1.prod : ZMod p) = (H.1.prod : ZMod p) := by
      rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
    rw [hprodH', hprodH, sub_mul] at hcast
    have hrm0 : (r : ZMod p) * m = 0 := sub_eq_self.mp hcast
    have hr0 : (r : ZMod p) = 0 := (mul_eq_zero.mp hrm0).resolve_right hm_ne
    rw [ZMod.natCast_eq_zero_iff] at hr0
    have hle : p ≤ r := Nat.le_of_dvd hr1 hr0
    omega
  · intro hb
    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton] at hb
    rcases hb with ⟨⟨hb1, hbp⟩, hbne⟩
    obtain ⟨h, hh, hph⟩ := hgt
    let m : ZMod p := ((H.1.erase h).prod : ZMod p)
    have hm_ne : m ≠ 0 := prodZMod_ne_zero ⟨H.1.erase h, H.2.erase h⟩
    have hprodH : (H.1.prod : ZMod p) = (h : ZMod p) * m := by
      conv_lhs => rw [← Multiset.cons_erase hh, Multiset.prod_cons, Nat.cast_mul]
    let r : ℕ := ((h : ZMod p) - (b : ZMod p) * m⁻¹).val
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hval0 : ((h : ZMod p) - (b : ZMod p) * m⁻¹).val = 0 := by omega
      rw [ZMod.val_eq_zero] at hval0
      have hh_eq : (h : ZMod p) = (b : ZMod p) * m⁻¹ := sub_eq_zero.mp hval0
      have hcast : (H.1.prod : ZMod p) = (b : ZMod p) := by
        rw [hprodH, hh_eq, mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
      have hmod : H.1.prod % p = b % p := by
        simpa only [← ZMod.natCast_eq_natCast_iff'] using hcast
      rw [Nat.mod_eq_of_lt hbp] at hmod
      exact hbne hmod.symm
    have hrp : r < p := ZMod.val_lt _
    have hrh : r < h := lt_trans hrp hph
    have hcast : (((h - r : ℕ) : ZMod p)) = (b : ZMod p) * m⁻¹ := by
      rw [Nat.cast_sub (le_of_lt hrh)]
      have hrc : (r : ZMod p) = (h : ZMod p) - (b : ZMod p) * m⁻¹ := ZMod.natCast_zmod_val _
      rw [hrc]
      ring
    have hb_ne : (b : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hb1 hbp
    have hndvd : ¬ p ∣ (h - r) := by
      rw [← ZMod.natCast_eq_zero_iff, hcast]
      exact mul_ne_zero hb_ne (inv_ne_zero hm_ne)
    have hmove : MuMSubRel p H.1 ((h - r) ::ₘ H.1.erase h) :=
      ⟨h, hh, r, hr1, hrp, hrh, hndvd, rfl⟩
    let H' : MuMPos p := ⟨(h - r) ::ₘ H.1.erase h, H.2.of_mumSubRel hmove⟩
    have hmod : H'.1.prod % p = b := by
      have hcast' : (H'.1.prod : ZMod p) = (b : ZMod p) := by
        change (((h - r) ::ₘ H.1.erase h).prod : ZMod p) = (b : ZMod p)
        rw [Multiset.prod_cons, Nat.cast_mul, hcast, mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
      have h1 : H'.1.prod % p = b % p := by
        simpa only [← ZMod.natCast_eq_natCast_iff'] using hcast'
      rwa [Nat.mod_eq_of_lt hbp] at h1
    exact ⟨H', hmove, hmod⟩

private lemma mexPNZ_eq_prod_mod_of_gt {p : ℕ} [hp : Fact p.Prime] {H : MuMPos p}
    (hgt : ∃ h ∈ H.1, p < h) {S : Finset ℕ}
    (hS : ∀ n : ℕ, n ∈ S ↔ ∃ H' : MuMPos p, (mumSubDigraph p).Adj H H' ∧ H'.1.prod % p = n) :
    mexPNZ p S = H.1.prod % p := by
  have hEq : S = Finset.Ico 1 p \ {H.1.prod % p} := by
    ext n; rw [hS n, mumSubDigraph_options_prod_mod p hgt n]
  rw [hEq]
  exact mexPNZ_sdiff_singleton (Finset.mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero fun h0 ↦ H.2.not_dvd_prod (Nat.dvd_of_mod_eq_zero h0),
      Nat.mod_lt _ hp.out.pos⟩)

/-- **Proposition 4.3 (Repaired Multi-Heap Induction Step for `mumber`).** For prime `p`, if `H`
contains a heap strictly greater than `p` and every option `H'` of `H` in `mumFullDigraph p`
satisfies `mumber p H' = H'.1.prod % p`, then `mumber p H = H.1.prod % p`. -/
theorem mumber_eq_prod_mod_of_gt (p : ℕ) [Fact p.Prime] {H : MuMPos p}
    (hgt : ∃ h ∈ H.1, p < h)
    (hih : ∀ H', (mumFullDigraph p).Adj H H' → mumber p H' = H'.1.prod % p) :
    mumber p H = H.1.prod % p := by
  have hnstr := not_isStranded_of_exists_gt hgt
  rw [mumber_def]
  refine mexPNZ_eq_prod_mod_of_gt hgt fun n ↦ ?_
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff]
  exact ⟨fun ⟨H', hadj, heq⟩ ↦ match hadj with
      | .inl hsub => ⟨H', hsub, (hih H' (.inl hsub)).symm.trans heq⟩
      | .inr ⟨hstr, _⟩ => absurd hstr hnstr,
    fun ⟨H', hsub, heq⟩ ↦ ⟨H', .inl hsub, (hih H' (.inl hsub)).trans heq⟩⟩

/-- **Proposition 4.3 (Repaired Multi-Heap Induction Step for `mumberCompound`).** For prime `p`,
if `H` contains a heap strictly greater than `p` and every option `H'` of `H` in
`mumCompoundDigraph p` satisfies `mumberCompound p H' = H'.1.prod % p`, then
`mumberCompound p H = H.1.prod % p`. -/
theorem mumberCompound_eq_prod_mod_of_gt (p : ℕ) [Fact p.Prime] {H : MuMPos p}
    (hgt : ∃ h ∈ H.1, p < h)
    (hih : ∀ H', (mumCompoundDigraph p).Adj H H' → mumberCompound p H' = H'.1.prod % p) :
    mumberCompound p H = H.1.prod % p := by
  have hnstr := not_isStranded_of_exists_gt hgt
  rw [mumberCompound_def]
  refine mexPNZ_eq_prod_mod_of_gt hgt fun n ↦ ?_
  simp only [Finset.mem_image, Set.Finite.mem_toFinset, Digraph.mem_outNeighborSet_iff]
  exact ⟨fun ⟨H', hadj, heq⟩ ↦ match hadj with
      | .inl hsub => ⟨H', hsub, (hih H' (.inl hsub)).symm.trans heq⟩
      | .inr ⟨hstr, _⟩ => absurd hstr hnstr,
    fun ⟨H', hsub, heq⟩ ↦ ⟨H', .inl hsub, (hih H' (.inl hsub)).trans heq⟩⟩

/-- **Theorem 4.1(3) (Disjunctive Sum of Single-Heap MuM Games).** On the disjunctive sum
`(singleHeapMuMDigraph p).cartSum (singleHeapMuMDigraph p)`, the classical Grundy value of
`(h₁, h₂)` equals `(h₁.1 % p - 1) ^^^ (h₂.1 % p - 1)`. -/
theorem grundy_singleHeap_cartSum (p : ℕ) [Fact p.Prime] (h₁ h₂ : SingleHeap p) :
    ((singleHeapMuMDigraph p).cartSum (singleHeapMuMDigraph p)).grundy
      (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip p)
        (singleHeapMuMDigraph_wellFounded_flip p))
      ((singleHeapMuMDigraph_isOutLocallyFinite p).cartSum
        (singleHeapMuMDigraph_isOutLocallyFinite p))
      (h₁, h₂) = (h₁.1 % p - 1) ^^^ (h₂.1 % p - 1) := by
  rw [Digraph.grundy_cartSum
    (hwfG := singleHeapMuMDigraph_wellFounded_flip p)
    (hfinG := singleHeapMuMDigraph_isOutLocallyFinite p)
    (hwfH := singleHeapMuMDigraph_wellFounded_flip p)
    (hfinH := singleHeapMuMDigraph_isOutLocallyFinite p),
    grundy_singleHeap_eq, grundy_singleHeap_eq]

/-- A pair `(h₁, h₂)` in the disjunctive sum of two single-heap MuM games is a P-position if and
only if `h₁.1 % p = h₂.1 % p`. -/
theorem isPPosition_singleHeap_cartSum_iff (p : ℕ) [Fact p.Prime] (h₁ h₂ : SingleHeap p) :
    ((singleHeapMuMDigraph p).cartSum (singleHeapMuMDigraph p)).IsPPosition
      (Digraph.cartSum_wellFounded_flip (singleHeapMuMDigraph_wellFounded_flip p)
        (singleHeapMuMDigraph_wellFounded_flip p))
      (h₁, h₂) ↔ h₁.1 % p = h₂.1 % p := by
  rw [Digraph.isPPosition_cartSum_iff
    (hwfG := singleHeapMuMDigraph_wellFounded_flip p)
    (hfinG := singleHeapMuMDigraph_isOutLocallyFinite p)
    (hwfH := singleHeapMuMDigraph_wellFounded_flip p)
    (hfinH := singleHeapMuMDigraph_isOutLocallyFinite p),
    grundy_singleHeap_eq, grundy_singleHeap_eq]
  have hm1 : 1 ≤ h₁.1 % p := (Finset.mem_Ico.mp (singleHeap_val_mod_mem_Ico h₁)).1
  have hm2 : 1 ≤ h₂.1 % p := (Finset.mem_Ico.mp (singleHeap_val_mod_mem_Ico h₂)).1
  omega

/-- Multiplicativity of heap products modulo `p` under multiset union `H₁ + H₂`. -/
theorem prod_mod_add (p : ℕ) (H₁ H₂ : Multiset ℕ) :
    (((H₁ + H₂).prod : ℕ) : ZMod p) = (H₁.prod : ZMod p) * (H₂.prod : ZMod p) := by
  rw [Multiset.prod_add, Nat.cast_mul]

/-- **Theorem 4.1(3) (Disjunctive Sum of Multi-Heap MuM Games).** On the disjunctive sum
`(mumCompoundDigraph p).cartSum (mumCompoundDigraph p)`, the classical Grundy value of
`(H₁, H₂)` equals the bitwise XOR of the individual Grundy values rather than their modular
product. -/
theorem grundy_mumCompoundDigraph_cartSum (p : ℕ) [Fact p.Prime] (H₁ H₂ : MuMPos p) :
    ((mumCompoundDigraph p).cartSum (mumCompoundDigraph p)).grundy
      (Digraph.cartSum_wellFounded_flip (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_wellFounded_flip p))
      ((mumCompoundDigraph_isOutLocallyFinite p).cartSum
        (mumCompoundDigraph_isOutLocallyFinite p))
      (H₁, H₂) =
      (mumCompoundDigraph p).grundy (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_isOutLocallyFinite p) H₁ ^^^
      (mumCompoundDigraph p).grundy (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_isOutLocallyFinite p) H₂ :=
  Digraph.grundy_cartSum
    (hwfG := mumCompoundDigraph_wellFounded_flip p)
    (hfinG := mumCompoundDigraph_isOutLocallyFinite p)
    (hwfH := mumCompoundDigraph_wellFounded_flip p)
    (hfinH := mumCompoundDigraph_isOutLocallyFinite p)
    H₁ H₂

/-- A pair `(H₁, H₂)` in the disjunctive sum of two multi-heap MuM games is a P-position if
and only if `H₁` and `H₂` have equal classical Grundy values in `mumCompoundDigraph p`. -/
theorem isPPosition_mumCompoundDigraph_cartSum_iff (p : ℕ) [Fact p.Prime] (H₁ H₂ : MuMPos p) :
    ((mumCompoundDigraph p).cartSum (mumCompoundDigraph p)).IsPPosition
      (Digraph.cartSum_wellFounded_flip (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_wellFounded_flip p))
      (H₁, H₂) ↔
      (mumCompoundDigraph p).grundy (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_isOutLocallyFinite p) H₁ =
      (mumCompoundDigraph p).grundy (mumCompoundDigraph_wellFounded_flip p)
        (mumCompoundDigraph_isOutLocallyFinite p) H₂ :=
  Digraph.isPPosition_cartSum_iff
    (hwfG := mumCompoundDigraph_wellFounded_flip p)
    (hfinG := mumCompoundDigraph_isOutLocallyFinite p)
    (hwfH := mumCompoundDigraph_wellFounded_flip p)
    (hfinH := mumCompoundDigraph_isOutLocallyFinite p)
    H₁ H₂

attribute [nolint defsWithUnderscore]
  mexP mumberLiteral mumberLiteralCompound mexPNZ mumber mumberCompound
  SingleHeap.val instInhabitedSingleHeap SingleHeap.toMuMPos singleHeapMuMDigraph

end

end Papers.arxiv_2507_08830
