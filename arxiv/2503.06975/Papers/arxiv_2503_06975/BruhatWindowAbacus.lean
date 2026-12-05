module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salim Rostam, "A window to the Bruhat order
   on the affine symmetric group", arXiv:2503.06975 (v1), https://arxiv.org/abs/2503.06975.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06975.GrassmannianBruhat
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.Int.Interval

import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Product Characterization of Bruhat Order and Inductive Abacus Procedure

This module formalizes Sections 3.1 and 3.2 (`section:bruhat_whole_affine`,
`subsection:inductive_abaci`, `main.tex:958-1195`) together with Proposition B
(`main.tex:302-304`) of Salim Rostam, *A window to the Bruhat order on the affine symmetric group*
(`arXiv:2503.06975v1`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2503.06975».abacusWindowSeq`: the inductive sequence of abaci starting from
  $A_0 = w(\mathbb{Z}_{\le 0})$ and successively inserting beads at $w(1), w(2), \dots$
  (`definition:procedure`, Proposition B).
- `Papers.«arxiv-2503.06975».abacusProcedure`: the `Fin e`-indexed $e$-tuple of abaci
  $A^w = (A_0, \dots, A_{e-1})$ associated with $w$ (`definition:procedure`).
- `Papers.«arxiv-2503.06975».leftmostGap`,
  `Papers.«arxiv-2503.06975».leftmostGapExcluding`,
  `Papers.«arxiv-2503.06975».gaAbacusRec`: the leftmost-gap recursion constructing
  $(A'_0, \dots, A'_{e-1})$ from an initial $0$-charged $e$-core abacus
  (`proposition:procedure_grassmannian`).

## Main results

- `Papers.«arxiv-2503.06975».deodhar_minimalCosetRep_bruhatLE_iff`,
  `Papers.«arxiv-2503.06975».affCoxeter_minimalCosetRep_bruhatLE_iff`: Deodhar's product
  characterization of the strong Bruhat order via minimal coset representatives for a family of
  parabolic subsets with empty intersection (`proposition:deodhar_Ji`).
- `Papers.«arxiv-2503.06975».bruhatLE_iff_forall_affAct_le`: Lascoux's criterion extended to the
  whole affine symmetric group via the family of $c$-charged $e$-cores $w \cdot \emptyset^{(c)}$
  (`corollary:lascoux_whole`).
- `Papers.«arxiv-2503.06975».abacusWindowSeq_zero`,
  `Papers.«arxiv-2503.06975».abacusWindowSeq_succ`,
  `Papers.«arxiv-2503.06975».abacusWindowSeq_eq_image`,
  `Papers.«arxiv-2503.06975».apply_notMem_abacusWindowSeq`,
  `Papers.«arxiv-2503.06975».isLeast_gap_zmod_abacusWindowSeq`: basic properties and least-gap
  characterization of the inductive abacus sequence (`remark:add_bead_w(i)`).
- `Papers.«arxiv-2503.06975».shiftedBetaSet_affAct_bot_eq_abacusWindowSeq`,
  `Papers.«arxiv-2503.06975».shiftedBetaSet_affAct_bot_eq_abacusProcedure`,
  `Papers.«arxiv-2503.06975».affAct_bot_eq_diagOfAbacus_abacusWindowSeq`: identification of the
  inductive abaci with the $c$-charged abaci of $w \cdot \emptyset^{(c)}$
  (`proposition:procedure`, Proposition B).
- `Papers.«arxiv-2503.06975».isLeast_gap_excluding_abacusWindowSeq`,
  `Papers.«arxiv-2503.06975».gaAbacusRec_fst_eq_abacusWindowSeq`,
  `Papers.«arxiv-2503.06975».gaAbacusRec_snd_eq_image`,
  `Papers.«arxiv-2503.06975».gaAbacusRec_of_isCore`,
  `Papers.«arxiv-2503.06975».gaAbacusRec_of_abacus_isCore`: agreement of the leftmost-gap recursion
  with the inductive abacus procedure for affine Grassmannian elements
  (`proposition:procedure_grassmannian`).
-/

public section

namespace Papers.arxiv_2503_06975

open YoungDiagram AlgebraicGeometry.Parahoric

/-! ### Product characterization of the strong Bruhat order -/

private theorem bruhatLE_simple_mul_of_isLeftDescent {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u : W} {k : B}
    (hk : cs.IsLeftDescent u k) :
    cs.BruhatLE (cs.simple k * u) u := by
  have hlen : cs.length (cs.simple k * u) < cs.length (cs.simple k * (cs.simple k * u)) := by
    rw [← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul]
    have h := cs.isLeftDescent_iff.mp hk
    omega
  have hstep := cs.bruhatStep_simple_mul k hlen
  rw [← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul] at hstep
  exact hstep.bruhatLE

private theorem minimalCosetRep_simple_mul_cases {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (k : B) (u : W) :
    (cs.minimalCosetRep J (cs.simple k * u) = cs.simple k * cs.minimalCosetRep J u ∧
      (cs.IsLeftDescent u k ↔ cs.IsLeftDescent (cs.minimalCosetRep J u) k)) ∨
    (cs.minimalCosetRep J (cs.simple k * u) = cs.minimalCosetRep J u ∧
      ¬ cs.IsLeftDescent (cs.minimalCosetRep J u) k) := by
  set u₀ := cs.minimalCosetRep J u
  have hu₀ : cs.IsMinimalCosetRep J u₀ := cs.isMinimalCosetRep_minimalCosetRep J u
  have hinv : u⁻¹ * u₀ ∈ cs.parabolic J := cs.inv_mul_minimalCosetRep_mem J u
  set v := u₀⁻¹ * u
  have hv : v ∈ cs.parabolic J := by
    have h := Subgroup.inv_mem _ hinv
    simpa only [v, mul_inv_rev, inv_inv] using h
  have huv : u = u₀ * v := by
    dsimp only [v]
    group
  rcases CoxeterSystem.IsMinimalCosetRep.simple_mul_or_exists_eq_mul_simple cs hu₀ k with
    hmin | ⟨j, hjJ, hcomm⟩
  · left
    have hrep : cs.minimalCosetRep J (cs.simple k * u) = cs.simple k * u₀ := by
      symm
      refine cs.eq_minimalCosetRep_iff.mpr ⟨hmin, ?_⟩
      have hEq : (cs.simple k * u)⁻¹ * (cs.simple k * u₀) = u⁻¹ * u₀ := by group
      rw [hEq]
      exact hinv
    refine ⟨hrep, ?_⟩
    have hlen_u : cs.length u = cs.length u₀ + cs.length v := by
      rw [huv]
      exact cs.length_mul_of_isMinimalCosetRep hu₀ hv
    have hlen_su : cs.length (cs.simple k * u) = cs.length (cs.simple k * u₀) + cs.length v := by
      rw [huv, ← mul_assoc]
      exact cs.length_mul_of_isMinimalCosetRep hmin hv
    rw [cs.isLeftDescent_iff, cs.isLeftDescent_iff, hlen_su, hlen_u]
    omega
  · right
    have hrep : cs.minimalCosetRep J (cs.simple k * u) = u₀ := by
      symm
      refine cs.eq_minimalCosetRep_iff.mpr ⟨hu₀, ?_⟩
      have hEq : (cs.simple k * u)⁻¹ * u₀ = (cs.simple j * v)⁻¹ := by
        have hsu : cs.simple k * u = u₀ * (cs.simple j * v) := by
          rw [huv, ← mul_assoc, hcomm, mul_assoc]
        rw [hsu]
        group
      rw [hEq]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (cs.simple_mem_parabolic hjJ) hv)
    refine ⟨hrep, ?_⟩
    have hnotR : ¬ cs.IsRightDescent u₀ j := (cs.isMinimalCosetRep_iff.mp hu₀) j hjJ
    have hlenR : cs.length (u₀ * cs.simple j) = cs.length u₀ + 1 :=
      cs.not_isRightDescent_iff.mp hnotR
    rw [cs.isLeftDescent_iff, hcomm, hlenR]
    omega

/-- Deodhar's product characterization of the strong Bruhat order: in any Coxeter system, if a
family of subsets `J : ι → Set B` has empty intersection, then `w ≤ w'` if and only if
`minimalCosetRep (J i) w ≤ minimalCosetRep (J i) w'` for every `i : ι`. -/
theorem deodhar_minimalCosetRep_bruhatLE_iff {B W ι : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : ι → Set B) (hJ : (⋂ i, J i) = ∅) (w w' : W) :
    cs.BruhatLE w w' ↔
      ∀ i : ι, cs.BruhatLE (cs.minimalCosetRep (J i) w) (cs.minimalCosetRep (J i) w') := by
  constructor
  · intro h i
    exact h.minimalCosetRep (J i)
  · suffices h : ∀ n : ℕ, ∀ u v : W, cs.length v = n →
        (∀ i : ι, cs.BruhatLE (cs.minimalCosetRep (J i) u) (cs.minimalCosetRep (J i) v)) →
        cs.BruhatLE u v from h (cs.length w') w w' rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hlen hall
      by_cases hv1 : v = 1
      · subst hv1
        have hmem_all : ∀ i : ι, u ∈ cs.parabolic (J i) := by
          intro i
          have hi := hall i
          rw [(cs.isMinimalCosetRep_one (J i)).minimalCosetRep_eq, cs.bruhatLE_one_iff] at hi
          have hinv := cs.inv_mul_minimalCosetRep_mem (J i) u
          rw [hi, mul_one] at hinv
          exact inv_mem_iff.mp hinv
        have hmem_iInf : u ∈ ⨅ i : ι, cs.parabolic (J i) := Subgroup.mem_iInf.mpr hmem_all
        rw [← cs.parabolic_iInf, hJ, cs.parabolic_empty, Subgroup.mem_bot] at hmem_iInf
        subst hmem_iInf
        exact cs.bruhatLE_refl 1
      · rcases cs.exists_leftDescent_of_ne_one hv1 with ⟨k, hdkv⟩
        have hlen_sv : cs.length (cs.simple k * v) < n := by
          have h := cs.isLeftDescent_iff.mp hdkv
          omega
        by_cases hdku : cs.IsLeftDescent u k
        · have hsub : ∀ i : ι,
              cs.BruhatLE (cs.minimalCosetRep (J i) (cs.simple k * u))
                (cs.minimalCosetRep (J i) (cs.simple k * v)) := by
            intro i
            have hi := hall i
            rcases minimalCosetRep_simple_mul_cases cs (J i) k u with
              ⟨hu_eq, hu_iff⟩ | ⟨hu_eq, hu_nd⟩
            · have hdu_i : cs.IsLeftDescent (cs.minimalCosetRep (J i) u) k := hu_iff.mp hdku
              rw [hu_eq]
              rcases minimalCosetRep_simple_mul_cases cs (J i) k v with
                ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩
              · rw [hv_eq]
                exact hi.simple_mul_simple_mul_of_isLeftDescent hdu_i
              · rw [hv_eq]
                exact (bruhatLE_simple_mul_of_isLeftDescent cs hdu_i).trans hi
            · rw [hu_eq]
              rcases minimalCosetRep_simple_mul_cases cs (J i) k v with
                ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩
              · rw [hv_eq]
                exact hi.bruhatLE_simple_mul hu_nd
              · rw [hv_eq]
                exact hi
          have hle_sub := ih (cs.length (cs.simple k * v)) hlen_sv
            (cs.simple k * u) (cs.simple k * v) rfl hsub
          have hnd_sv : ¬ cs.IsLeftDescent (cs.simple k * v) k :=
            cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hdkv
          have hlift := hle_sub.simple_mul_of_not_isLeftDescent k hnd_sv
          simpa only [← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul] using hlift
        · have hsub : ∀ i : ι,
              cs.BruhatLE (cs.minimalCosetRep (J i) u)
                (cs.minimalCosetRep (J i) (cs.simple k * v)) := by
            intro i
            have hi := hall i
            have hndu_i : ¬ cs.IsLeftDescent (cs.minimalCosetRep (J i) u) k := by
              rcases minimalCosetRep_simple_mul_cases cs (J i) k u with
                ⟨_, hu_iff⟩ | ⟨_, hu_nd⟩
              · exact fun h ↦ hdku (hu_iff.mpr h)
              · exact hu_nd
            rcases minimalCosetRep_simple_mul_cases cs (J i) k v with
              ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩
            · rw [hv_eq]
              exact hi.bruhatLE_simple_mul hndu_i
            · rw [hv_eq]
              exact hi
          have hle_sub := ih (cs.length (cs.simple k * v)) hlen_sv u (cs.simple k * v) rfl hsub
          exact hle_sub.trans (bruhatLE_simple_mul_of_isLeftDescent cs hdkv)

/-- Specialization of Deodhar's product characterization to the affine symmetric group
`affCoxeterSystem e he`. -/
theorem affCoxeter_minimalCosetRep_bruhatLE_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {ι : Type*} (J : ι → Set (Fin e)) (hJ : (⋂ i, J i) = ∅)
    (w w' : ↥(affineSymmSubgroup e)) :
    (affCoxeterSystem e he).BruhatLE w w' ↔
      ∀ i : ι, (affCoxeterSystem e he).BruhatLE
        ((affCoxeterSystem e he).minimalCosetRep (J i) w)
        ((affCoxeterSystem e he).minimalCosetRep (J i) w') :=
  deodhar_minimalCosetRep_bruhatLE_iff (affCoxeterSystem e he) J hJ w w'

/-- The intersection of all complementary subsets `parabolicComplement e c` over `c : Fin e` is
empty. -/
theorem iInter_parabolicComplement_eq_empty (e : ℕ) :
    (⋂ c : Fin e, parabolicComplement e c) = ∅ := by
  ext i
  simp only [Set.mem_iInter, mem_parabolicComplement, Set.mem_empty_iff_false, iff_false,
    not_forall, not_not]
  exact ⟨i, rfl⟩

/-- Strong Bruhat order on `↥(affineSymmSubgroup e)` is determined by the projections onto all
affine Grassmannians `GA e he c`. -/
theorem bruhatLE_iff_forall_projGA {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w w' : ↥(affineSymmSubgroup e)) :
    (affCoxeterSystem e he).BruhatLE w w' ↔
      ∀ c : Fin e, (affCoxeterSystem e he).BruhatLE (projGA e he c w) (projGA e he c w') := by
  simpa only [projGA_def] using
    affCoxeter_minimalCosetRep_bruhatLE_iff he (parabolicComplement e)
      (iInter_parabolicComplement_eq_empty e) w w'

/-- Product characterization of the strong Bruhat order on the whole affine symmetric group:
`w ≤ w'` if and only if the `c`-charged `e`-core `w • ⊥` is contained in `w' • ⊥` for every
`c : Fin e`. -/
theorem bruhatLE_iff_forall_affAct_le {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w w' : ↥(affineSymmSubgroup e)) :
    (affCoxeterSystem e he).BruhatLE w w' ↔
      ∀ c : Fin e, affAct e (c : ℤ) w ⊥ ≤ affAct e (c : ℤ) w' ⊥ := by
  rw [bruhatLE_iff_forall_projGA he w w']
  refine forall_congr' fun c ↦ ?_
  rw [lascoux_bruhatLE_iff he c (projGA_mem_GA he c w) (projGA_mem_GA he c w'),
    ← affAct_eq_affAct_projGA he c w, ← affAct_eq_affAct_projGA he c w']

/-! ### Inductive construction on abaci -/

/-- Inductive sequence of abaci starting from `A₀ = w(ℤ≤0)` and successively inserting a bead at
`w(1), w(2), ...`. -/
def abacusWindowSeq (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) : ℕ → Set ℤ
  | 0 => (w : AffinePerm e) '' {q : ℤ | q ≤ 0}
  | k + 1 => insert ((w : AffinePerm e) ((k : ℤ) + 1)) (abacusWindowSeq e w k)

/-- Definitional formula for `abacusWindowSeq e w 0`. -/
theorem abacusWindowSeq_zero_eq_image {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    abacusWindowSeq e w 0 = (w : AffinePerm e) '' {q : ℤ | q ≤ 0} := by
  rfl

/-- Base step of `abacusWindowSeq`: `A₀` is the `0`-charged abacus of `w • ⊥`. -/
theorem abacusWindowSeq_zero {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    abacusWindowSeq e w 0 = (affAct e 0 w ⊥).shiftedBetaSet 0 := by
  rw [abacusWindowSeq_zero_eq_image, shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot]

/-- Inductive step of `abacusWindowSeq`: `A_{k+1}` is obtained from `A_k` by adding a bead at
`w(k + 1)`. -/
@[simp]
theorem abacusWindowSeq_succ {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    abacusWindowSeq e w (k + 1) =
      insert ((w : AffinePerm e) ((k : ℤ) + 1)) (abacusWindowSeq e w k) := by
  rfl

/-- The `e`-tuple of abaci `A^w = (A₀, ..., A_{e-1})` associated with `w`. -/
def abacusProcedure (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) (c : Fin e) : Set ℤ :=
  abacusWindowSeq e w c.1

/-- Definitional unfolding of `abacusProcedure`. -/
theorem abacusProcedure_def (e : ℕ) [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    abacusProcedure e w = fun c : Fin e ↦ abacusWindowSeq e w c.1 := by
  rfl

/-- Evaluation formula for `abacusProcedure`. -/
@[simp]
theorem abacusProcedure_apply {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) (c : Fin e) :
    abacusProcedure e w c = abacusWindowSeq e w c.1 := by
  rfl

/-- Closed-form image formula for `abacusWindowSeq`: `A_k = w(ℤ≤k)` for every `k : ℕ`. -/
theorem abacusWindowSeq_eq_image {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    abacusWindowSeq e w k = (w : AffinePerm e) '' {q : ℤ | q ≤ (k : ℤ)} := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero] using abacusWindowSeq_zero_eq_image w
  | succ k ih =>
    rw [abacusWindowSeq_succ, ih]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Nat.cast_succ]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨(k : ℤ) + 1, le_rfl, rfl⟩
      · exact ⟨q, by omega, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      by_cases hqk : q ≤ (k : ℤ)
      · exact Or.inr ⟨q, hqk, rfl⟩
      · have hqeq : q = (k : ℤ) + 1 := by omega
        exact Or.inl (by rw [hqeq])

/-- For `k < i`, the abacus `abacusWindowSeq e w k` has a gap at `w(i)`. -/
theorem apply_notMem_abacusWindowSeq {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e))
    {k i : ℕ} (hki : k < i) :
    (w : AffinePerm e) (i : ℤ) ∉ abacusWindowSeq e w k := by
  rw [abacusWindowSeq_eq_image]
  rintro ⟨q, hq, heq⟩
  have hqk : q ≤ (k : ℤ) := hq
  have hqi : q = (i : ℤ) := ((w : AffinePerm e) : Equiv.Perm ℤ).injective heq
  omega

/-- For `1 ≤ c ≤ i ≤ e`, the integer `w(i)` is the least gap in `abacusWindowSeq e w (c - 1)`
with residue `w(i) (mod e)`. -/
theorem isLeast_gap_zmod_abacusWindowSeq {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e))
    {c i : ℕ} (hc1 : 1 ≤ c) (hci : c ≤ i) (hie : i ≤ e) :
    IsLeast
      {z : ℤ | z ∉ abacusWindowSeq e w (c - 1) ∧
        (z : ZMod e) = ((w : AffinePerm e) (i : ℤ) : ZMod e)}
      ((w : AffinePerm e) (i : ℤ)) := by
  have hepos : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr (NeZero.pos e)
  refine ⟨⟨apply_notMem_abacusWindowSeq w (by omega), rfl⟩, ?_⟩
  rintro z ⟨hznot, hzmod⟩
  have hdvd : (e : ℤ) ∣ z - (w : AffinePerm e) (i : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((w : AffinePerm e) (i : ℤ)) z e).mp hzmod.symm
  rcases hdvd with ⟨m, hm⟩
  have hz_eq : z = (w : AffinePerm e) ((i : ℤ) + m * (e : ℤ)) := by
    rw [AffinePerm.apply_add_zsmul]
    linarith
  by_contra hlt
  push Not at hlt
  have hm_neg : m < 0 := by nlinarith
  have hle : (i : ℤ) + m * (e : ℤ) ≤ ((c - 1 : ℕ) : ℤ) := by
    have hme : m * (e : ℤ) ≤ -(e : ℤ) := by nlinarith
    have hie' : (i : ℤ) ≤ (e : ℤ) := by exact_mod_cast hie
    have hc' : (0 : ℤ) ≤ ((c - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  have hmem : z ∈ abacusWindowSeq e w (c - 1) :=
    (abacusWindowSeq_eq_image w (c - 1)).symm ▸ ⟨(i : ℤ) + m * (e : ℤ), hle, hz_eq.symm⟩
  exact hznot hmem

/-- For `1 ≤ c < e`, the integer `w(c)` is a gap of `abacusWindowSeq e w (c - 1)` and is the
least gap with its residue modulo `e`. -/
theorem isLeast_gap_zmod_abacusWindowSeq_self {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e))
    {c : ℕ} (hc1 : 1 ≤ c) (hce : c < e) :
    (w : AffinePerm e) (c : ℤ) ∉ abacusWindowSeq e w (c - 1) ∧
      IsLeast
        {z : ℤ | z ∉ abacusWindowSeq e w (c - 1) ∧
          (z : ZMod e) = ((w : AffinePerm e) (c : ℤ) : ZMod e)}
        ((w : AffinePerm e) (c : ℤ)) :=
  ⟨apply_notMem_abacusWindowSeq w (by omega),
    isLeast_gap_zmod_abacusWindowSeq w hc1 le_rfl (le_of_lt hce)⟩

/-- Main abacus procedure theorem: for every `k : ℕ`, the `k`-charged abacus of `w • ⊥` coincides
with `abacusWindowSeq e w k`. -/
theorem shiftedBetaSet_affAct_bot_eq_abacusWindowSeq {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    (affAct e (k : ℤ) w ⊥).shiftedBetaSet (k : ℤ) = abacusWindowSeq e w k := by
  rw [shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot, abacusWindowSeq_eq_image]

/-- `Fin e`-indexed abacus procedure theorem: for every `c : Fin e`, the `c`-charged abacus of
`w • ⊥` coincides with `abacusProcedure e w c`. -/
theorem shiftedBetaSet_affAct_bot_eq_abacusProcedure {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) (c : Fin e) :
    (affAct e (c : ℤ) w ⊥).shiftedBetaSet (c : ℤ) = abacusProcedure e w c :=
  shiftedBetaSet_affAct_bot_eq_abacusWindowSeq w c.1

/-- Inductive step directly on charged abaci: for `1 ≤ c`, the `c`-charged abacus of `w • ⊥` is
obtained from the `(c - 1)`-charged abacus of `w • ⊥` by inserting a bead at `w(c)`. -/
theorem shiftedBetaSet_affAct_bot_eq_insert_pred {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) {c : ℕ} (hc1 : 1 ≤ c) :
    (affAct e (c : ℤ) w ⊥).shiftedBetaSet (c : ℤ) =
      insert ((w : AffinePerm e) (c : ℤ))
        ((affAct e ((c - 1 : ℕ) : ℤ) w ⊥).shiftedBetaSet ((c - 1 : ℕ) : ℤ)) := by
  rw [shiftedBetaSet_affAct_bot_eq_abacusWindowSeq,
    shiftedBetaSet_affAct_bot_eq_abacusWindowSeq]
  have hc : c = (c - 1) + 1 := by omega
  conv_lhs => rw [hc]
  rw [abacusWindowSeq_succ]
  have hcast : (((c - 1 : ℕ) : ℤ) + 1) = (c : ℤ) := by omega
  rw [hcast]

/-- Every abacus `abacusWindowSeq e w k` is a Maya set. -/
theorem isMayaSet_abacusWindowSeq {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    Abacus.IsMayaSet (abacusWindowSeq e w k) := by
  rw [← shiftedBetaSet_affAct_bot_eq_abacusWindowSeq]
  exact Abacus.isMayaSet_shiftedBetaSet (k : ℤ) (affAct e (k : ℤ) w ⊥)

/-- Recovering the `k`-charged `e`-core `w • ⊥` directly from `abacusWindowSeq e w k`. -/
theorem affAct_bot_eq_diagOfAbacus_abacusWindowSeq {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    affAct e (k : ℤ) w ⊥ = diagOfAbacus (isMayaSet_abacusWindowSeq w k) :=
  (eq_diagOfAbacus_of_shiftedBetaSet_eq (isMayaSet_abacusWindowSeq w k)
    (shiftedBetaSet_affAct_bot_eq_abacusWindowSeq w k)).1

/-- The charge of `abacusWindowSeq e w k` is `k`. -/
theorem chargeOfAbacus_abacusWindowSeq {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) (k : ℕ) :
    chargeOfAbacus (isMayaSet_abacusWindowSeq w k) = (k : ℤ) :=
  ((eq_diagOfAbacus_of_shiftedBetaSet_eq (isMayaSet_abacusWindowSeq w k)
    (shiftedBetaSet_affAct_bot_eq_abacusWindowSeq w k)).2).symm

/-! ### Leftmost-gap recursion for affine Grassmannian elements -/

/-- The leftmost gap (infimum of the complement in `ℤ`) of an abacus `A ⊆ ℤ`. -/
noncomputable def leftmostGap (A : Set ℤ) : ℤ :=
  sInf {z : ℤ | z ∉ A}

/-- Definitional formula for `leftmostGap`. -/
theorem leftmostGap_def (A : Set ℤ) :
    leftmostGap A = sInf {z : ℤ | z ∉ A} := by
  rfl

/-- The leftmost gap of an abacus `A ⊆ ℤ` whose residue modulo `e` does not lie in `R`. -/
noncomputable def leftmostGapExcluding (e : ℕ) (A : Set ℤ) (R : Finset (ZMod e)) : ℤ :=
  sInf {z : ℤ | z ∉ A ∧ (z : ZMod e) ∉ R}

/-- Definitional formula for `leftmostGapExcluding`. -/
theorem leftmostGapExcluding_def (e : ℕ) (A : Set ℤ) (R : Finset (ZMod e)) :
    leftmostGapExcluding e A R = sInf {z : ℤ | z ∉ A ∧ (z : ZMod e) ∉ R} := by
  rfl

/-- Excluding the empty set of residues reduces `leftmostGapExcluding` to `leftmostGap`. -/
@[simp]
theorem leftmostGapExcluding_empty (e : ℕ) (A : Set ℤ) :
    leftmostGapExcluding e A ∅ = leftmostGap A := by
  simp only [leftmostGapExcluding_def, leftmostGap_def, Finset.notMem_empty, not_false_eq_true,
    and_true]

/-- Inductive construction of `(A'_k, R_k)` from an initial abacus `A₀`, at each step adding a
bead in the leftmost gap whose `e`-residue is not yet in `R_k` and recording that residue. -/
noncomputable def gaAbacusRec (e : ℕ) (A₀ : Set ℤ) : ℕ → Set ℤ × Finset (ZMod e)
  | 0 => (A₀, ∅)
  | k + 1 =>
    let p := gaAbacusRec e A₀ k
    let g := leftmostGapExcluding e p.1 p.2
    (insert g p.1, insert (g : ZMod e) p.2)

/-- Base value of `gaAbacusRec`. -/
@[simp]
theorem gaAbacusRec_zero (e : ℕ) (A₀ : Set ℤ) :
    gaAbacusRec e A₀ 0 = (A₀, ∅) := by
  rfl

/-- Inductive step of `gaAbacusRec`. -/
theorem gaAbacusRec_succ (e : ℕ) (A₀ : Set ℤ) (k : ℕ) :
    gaAbacusRec e A₀ (k + 1) =
      (insert (leftmostGapExcluding e (gaAbacusRec e A₀ k).1 (gaAbacusRec e A₀ k).2)
        (gaAbacusRec e A₀ k).1,
       insert
        ((leftmostGapExcluding e (gaAbacusRec e A₀ k).1 (gaAbacusRec e A₀ k).2 : ℤ) : ZMod e)
        (gaAbacusRec e A₀ k).2) := by
  rfl

/-- First step of `gaAbacusRec`: inserting the leftmost gap of `A₀` and recording its residue. -/
theorem gaAbacusRec_one (e : ℕ) (A₀ : Set ℤ) :
    gaAbacusRec e A₀ 1 = (insert (leftmostGap A₀) A₀, {(leftmostGap A₀ : ZMod e)}) := by
  simp [gaAbacusRec_succ]

/-- For an affine Grassmannian element `w ∈ GA e he ⟨0, _⟩` and any `k < e`, the integer
`w(k + 1)` is the least gap of `abacusWindowSeq e w k` whose residue modulo `e` avoids
`w(1), ..., w(k) (mod e)`. -/
theorem isLeast_gap_excluding_abacusWindowSeq {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {w : ↥(affineSymmSubgroup e)} (hw : w ∈ GA e he ⟨0, by omega⟩) {k : ℕ} (hk : k < e) :
    IsLeast
      {z : ℤ | z ∉ abacusWindowSeq e w k ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ k → (z : ZMod e) ≠ ((w : AffinePerm e) (j : ℤ) : ZMod e)}
      ((w : AffinePerm e) ((k : ℤ) + 1)) := by
  have hepos : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hmono := (mem_GA_iff_strictMono he ⟨0, by omega⟩ w).mp hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hnot := apply_notMem_abacusWindowSeq w (show k < k + 1 by omega)
    simpa only [Nat.cast_succ] using hnot
  · intro j hj1 hjk hEq
    let a : Fin e := ⟨k, hk⟩
    let b : Fin e := ⟨j - 1, by omega⟩
    have ha : windowNotation e w a = (w : AffinePerm e) ((k : ℤ) + 1) := by
      simp [a]
    have hb : windowNotation e w b = (w : AffinePerm e) (j : ℤ) := by
      simp only [windowNotation_apply, b]
      have hj : ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) := by omega
      rw [hj]
    have hab : a = b := window_zmod_injective w (by dsimp only; rw [ha, hb]; exact hEq)
    have hval := congrArg Fin.val hab
    dsimp only [a, b] at hval
    omega
  · rintro z ⟨hznot, hzavoid⟩
    set x : ℤ := ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) z
    have hwx : (w : AffinePerm e) x = z := by
      dsimp only [x]
      rw [Subgroup.coe_inv, AffinePerm.apply_inv_apply]
    have hxgt : (k : ℤ) < x := by
      by_contra hle
      push Not at hle
      exact hznot ((abacusWindowSeq_eq_image w k).symm ▸ ⟨x, hle, hwx⟩)
    set r : ℤ := (x - 1) % (e : ℤ)
    set m : ℤ := (x - 1) / (e : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hepos)
    have hre : r < (e : ℤ) := Int.emod_lt_of_pos _ hepos
    have hdiv : r + (e : ℤ) * m = x - 1 := Int.emod_add_mul_ediv (x - 1) (e : ℤ)
    let i : Fin e := ⟨r.toNat, by omega⟩
    have hi : (i : ℤ) = r := Int.toNat_of_nonneg hr0
    have hx_eq : x = ((i : ℤ) + 1) + m * (e : ℤ) := by linarith
    have hm0 : 0 ≤ m := by nlinarith
    have hz_eq : z = (w : AffinePerm e) ((i : ℤ) + 1) + m * (e : ℤ) := by
      rw [← hwx, hx_eq, AffinePerm.apply_add_zsmul]
    by_cases hik : i.1 < k
    · exfalso
      have hmod : (z : ZMod e) = ((w : AffinePerm e) (((i.1 + 1 : ℕ) : ℤ)) : ZMod e) := by
        rw [hz_eq]
        push_cast
        simp
      exact hzavoid (i.1 + 1) (by omega) (by omega) hmod
    · have hki : (⟨k, hk⟩ : Fin e) ≤ i := by
        change k ≤ i.1
        omega
      have hle_w := hmono.monotone hki
      simp only [Nat.cast_zero, zero_add] at hle_w
      nlinarith

private theorem gaAbacusRec_eq_of_mem_GA_aux {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {w : ↥(affineSymmSubgroup e)} (hw : w ∈ GA e he ⟨0, by omega⟩) :
    ∀ k : ℕ, k < e →
      (gaAbacusRec e ((affAct e 0 w ⊥).shiftedBetaSet 0) k).1 = abacusWindowSeq e w k ∧
        (gaAbacusRec e ((affAct e 0 w ⊥).shiftedBetaSet 0) k).2 =
          (Finset.Icc (1 : ℤ) (k : ℤ)).image (fun j ↦ ((w : AffinePerm e) j : ZMod e)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · simp only [gaAbacusRec_zero, abacusWindowSeq_zero]
    · simp
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨ih1, ih2⟩
    set A₀ := (affAct e 0 w ⊥).shiftedBetaSet 0
    have hset :
        {z : ℤ | z ∉ (gaAbacusRec e A₀ k).1 ∧ (z : ZMod e) ∉ (gaAbacusRec e A₀ k).2} =
          {z : ℤ | z ∉ abacusWindowSeq e w k ∧
            ∀ j : ℕ, 1 ≤ j → j ≤ k → (z : ZMod e) ≠ ((w : AffinePerm e) (j : ℤ) : ZMod e)} := by
      rw [ih1, ih2]
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro h j hj1 hjk hEq
        exact h (j : ℤ) ⟨by exact_mod_cast hj1, by exact_mod_cast hjk⟩ hEq.symm
      · intro h j ⟨hj1, hjk⟩ hEq
        have hjnat : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
        exact h j.toNat (by omega) (by omega) (by rw [hjnat]; exact hEq.symm)
    have hgap :
        leftmostGapExcluding e (gaAbacusRec e A₀ k).1 (gaAbacusRec e A₀ k).2 =
          (w : AffinePerm e) ((k : ℤ) + 1) := by
      rw [leftmostGapExcluding_def, hset]
      exact (isLeast_gap_excluding_abacusWindowSeq he hw (by omega)).csInf_eq
    refine ⟨?_, ?_⟩
    · rw [gaAbacusRec_succ, hgap, ih1, abacusWindowSeq_succ]
    · rw [gaAbacusRec_succ, hgap, ih2]
      ext r
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, Nat.cast_succ]
      constructor
      · rintro (rfl | ⟨j, ⟨hj1, hjk⟩, rfl⟩)
        · exact ⟨(k : ℤ) + 1, ⟨by omega, le_rfl⟩, rfl⟩
        · exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        by_cases hle : j ≤ (k : ℤ)
        · exact Or.inr ⟨j, ⟨hj1, hle⟩, rfl⟩
        · have hj : j = (k : ℤ) + 1 := by omega
          exact Or.inl (by rw [hj])

/-- Inductive Grassmannian abacus procedure (abacus component): for `w ∈ GA e he ⟨0, _⟩`, the
leftmost-gap recursion starting from the `0`-charged abacus of `w • ⊥` produces
`abacusWindowSeq e w k` for every `k < e`. -/
theorem gaAbacusRec_fst_eq_abacusWindowSeq {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {w : ↥(affineSymmSubgroup e)} (hw : w ∈ GA e he ⟨0, by omega⟩) {k : ℕ} (hk : k < e) :
    (gaAbacusRec e ((affAct e 0 w ⊥).shiftedBetaSet 0) k).1 = abacusWindowSeq e w k :=
  (gaAbacusRec_eq_of_mem_GA_aux he hw k hk).1

/-- Inductive Grassmannian abacus procedure (excluded-residue component): the excluded residues at
step `k < e` are precisely `{w(1), ..., w(k)} (mod e)`. -/
theorem gaAbacusRec_snd_eq_image {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {w : ↥(affineSymmSubgroup e)} (hw : w ∈ GA e he ⟨0, by omega⟩) {k : ℕ} (hk : k < e) :
    (gaAbacusRec e ((affAct e 0 w ⊥).shiftedBetaSet 0) k).2 =
      (Finset.Icc (1 : ℤ) (k : ℤ)).image (fun j ↦ ((w : AffinePerm e) j : ZMod e)) :=
  (gaAbacusRec_eq_of_mem_GA_aux he hw k hk).2

/-- `Fin e`-indexed form of the Grassmannian abacus procedure: the leftmost-gap recursion from
`(affAct e 0 w ⊥).shiftedBetaSet 0` coincides with `abacusProcedure e w`. -/
theorem gaAbacusRec_fst_eq_abacusProcedure {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {w : ↥(affineSymmSubgroup e)} (hw : w ∈ GA e he ⟨0, by omega⟩) (c : Fin e) :
    (gaAbacusRec e ((affAct e 0 w ⊥).shiftedBetaSet 0) c.1).1 = abacusProcedure e w c :=
  gaAbacusRec_fst_eq_abacusWindowSeq he hw c.2

/-- Core-based form of the Grassmannian abacus procedure: given any `e`-core `lam`, let `w` be
the unique element of `GA e he ⟨0, _⟩` with `w • ⊥ = lam` (under `gaEquivCore`). Then the
leftmost-gap recursion from `lam.shiftedBetaSet 0` yields the `e`-tuple `abacusProcedure e w`. -/
theorem gaAbacusRec_of_isCore {e : ℕ} [NeZero e] (he : 2 ≤ e) {lam : YoungDiagram}
    (hcore : lam.IsCore e) :
    let w := ((gaEquivCore e he ⟨0, by omega⟩).symm ⟨lam, hcore⟩).1
    w ∈ GA e he ⟨0, by omega⟩ ∧
      affAct e 0 w ⊥ = lam ∧
      ∀ c : Fin e, (gaAbacusRec e (lam.shiftedBetaSet 0) c.1).1 = abacusProcedure e w c := by
  let wSub := (gaEquivCore e he ⟨0, by omega⟩).symm ⟨lam, hcore⟩
  have hact : affAct e 0 wSub.1 ⊥ = lam := by
    have h := (gaEquivCore e he ⟨0, by omega⟩).apply_symm_apply ⟨lam, hcore⟩
    have hval := congrArg Subtype.val h
    simpa only [gaEquivCore_apply, Fin.val_mk, Nat.cast_zero] using hval
  refine ⟨wSub.2, hact, fun c ↦ ?_⟩
  conv_lhs => rw [← hact]
  exact gaAbacusRec_fst_eq_abacusProcedure he wSub.2 c

/-- Abacus-based form of `proposition:procedure_grassmannian` (`main.tex:1078-1088`): given a
`0`-charged `e`-core abacus `A₀` (a Maya set of charge `0` closed under subtracting `e`), there is
a unique `w ∈ GA e he ⟨0, _⟩` whose `0`-charged abacus `(affAct e 0 w ⊥).shiftedBetaSet 0` equals
`A₀`, and for this `w` the leftmost-gap recursion `gaAbacusRec e A₀` coincides with
`abacusProcedure e w`. -/
theorem gaAbacusRec_of_abacus_isCore {e : ℕ} [NeZero e] (he : 2 ≤ e) {A₀ : Set ℤ}
    (hA : Abacus.IsMayaSet A₀) (hcharge : chargeOfAbacus hA = 0)
    (hcore : ∀ z ∈ A₀, z - (e : ℤ) ∈ A₀) :
    ∃! w : ↥(affineSymmSubgroup e),
      w ∈ GA e he ⟨0, by omega⟩ ∧
        (affAct e 0 w ⊥).shiftedBetaSet 0 = A₀ ∧
        ∀ c : Fin e, (gaAbacusRec e A₀ c.1).1 = abacusProcedure e w c := by
  let lam : YoungDiagram := diagOfAbacus hA
  have hbeta : lam.shiftedBetaSet 0 = A₀ := by
    simpa only [lam, hcharge] using shiftedBetaSet_diagOfAbacus hA
  have hlamCore : lam.IsCore e := by
    rw [isCore_iff_shiftedBetaSet_sub_mem (by omega) 0 lam, hbeta]
    exact hcore
  have hrec := gaAbacusRec_of_isCore he hlamCore
  dsimp only at hrec
  rcases hrec with ⟨hwGA, hact, hstep⟩
  set w : ↥(affineSymmSubgroup e) := ((gaEquivCore e he ⟨0, by omega⟩).symm ⟨lam, hlamCore⟩).1
  refine ⟨w, ⟨hwGA, by rw [hact, hbeta], fun c ↦ by simpa only [hbeta] using hstep c⟩, ?_⟩
  rintro w' ⟨hw'GA, hw'beta, -⟩
  have hact' : affAct e 0 w' ⊥ = lam :=
    (YoungDiagram.shiftedBetaSet_inj (c₁ := 0) (c₂ := 0).mp (hw'beta.trans hbeta.symm)).2
  exact eq_of_mem_GA_of_affAct_bot_eq he ⟨0, by omega⟩ hw'GA hwGA (hact'.trans hact.symm)

end Papers.arxiv_2503_06975
