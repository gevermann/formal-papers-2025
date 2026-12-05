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

public import Papers.arxiv_2503_06975.AbacusCore
public import Papers.arxiv_2503_06975.AffineSymmCoxeter

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Action of the Affine Symmetric Group on Charged `e`-Cores

This module formalizes Section 2.2 (`subsection:action_ecores`) and the repaired introductory
abacus formula (`propositionintro`, `proposition:abacus_w`) of Salim Rostam, *A window to the
Bruhat order on the affine symmetric group* (`arXiv:2503.06975v1`), under standard Lean axioms.

## Main declarations

- **Abacus and partition action**: `isMayaSet_image_affinePerm`, `affAct`, `affAct_def`,
  `chargeOfAbacus_image_eq`, `shiftedBetaSet_affAct`, `affAct_one`, `affAct_mul`,
  `affAct_simple_simple`, `affAct_inv_affAct`, `affAct_affAct_inv`, `affAct_inj`, `isCore_affAct`,
  and `isCore_affAct_iff`.
- **Cell-level action of simple reflections**: `hasRemovableRes_affAct_simple_iff`,
  `hasAddableRes_affAct_simple_iff`, `rowLen_affAct_simple_of_not_hasRemovableRes`,
  `le_affAct_simple_of_not_hasRemovableRes`, `mem_affAct_simple_iff_of_not_hasRemovableRes`,
  `not_hasAddableRes_affAct_simple_of_not_hasRemovableRes`,
  `hasRemovableRes_affAct_simple_of_hasAddableRes`, `lt_affAct_simple_of_hasAddableRes`,
  `card_lt_card_affAct_simple_of_hasAddableRes`, `affAct_simple_le_of_not_hasAddableRes`,
  `mem_affAct_simple_iff_of_not_hasAddableRes`,
  `not_hasRemovableRes_affAct_simple_of_not_hasAddableRes`,
  `hasAddableRes_affAct_simple_of_hasRemovableRes`, `affAct_simple_lt_of_hasRemovableRes`,
  `card_affAct_simple_lt_of_hasRemovableRes`, and
  `affAct_simple_eq_self_of_not_hasAddableRes_of_not_hasRemovableRes`.
- **Order-preservation lemmas (`lemma:action_si_inclusion`, `lemma:mixed`)**:
  `affAct_simple_le_iff_of_not_hasAddableRes`, `affAct_simple_le_iff_of_not_hasRemovableRes`,
  and `affAct_simple_le_left_iff`.
- **Explicit abacus of `w • ⊥` (`proposition:abacus_w`, `propositionintro`)**:
  `shiftedBetaSet_affAct_bot`, `pairwiseDisjoint_affAct_bot_runners`,
  `shiftedBetaSet_affAct_bot_Icc`, `pairwiseDisjoint_affAct_bot_runners_Icc`,
  `propositionIntro_counterexample`, `propositionIntro_ne`, `propositionIntro_repaired`, and
  `pairwiseDisjoint_propositionIntro_repaired`.
-/

public section

namespace Papers.arxiv_2503_06975

open YoungDiagram Abacus AlgebraicGeometry.Parahoric

/-! ### Action of the affine symmetric group on abaci and charged partitions -/

private theorem exists_bound_sub_affinePerm {e : ℕ} [NeZero e] (w : AffinePerm e) :
    ∃ M : ℤ, ∀ z : ℤ, |w z - z| ≤ M := by
  refine ⟨∑ j : Fin e, |w (j : ℤ) - (j : ℤ)|, fun z ↦ ?_⟩
  have he : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr (NeZero.pos e)
  have hmod_nonneg : 0 ≤ z % (e : ℤ) := Int.emod_nonneg z (ne_of_gt he)
  have hmod_lt : z % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos z he
  let j : Fin e := ⟨(z % (e : ℤ)).toNat, by omega⟩
  have hj : (j : ℤ) = z % (e : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hz : z = (j : ℤ) + (z / (e : ℤ)) * (e : ℤ) := by
    rw [hj, mul_comm, Int.emod_add_mul_ediv]
  have hwz : w z - z = w (j : ℤ) - (j : ℤ) := by
    conv_lhs => rw [hz]
    rw [AffinePerm.apply_add_zsmul]
    ring
  rw [hwz]
  exact Finset.single_le_sum (f := fun k : Fin e ↦ |w (k : ℤ) - (k : ℤ)|)
    (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- The image of a Maya set (abacus) under an extended affine permutation is again a Maya set. -/
theorem isMayaSet_image_affinePerm {e : ℕ} [NeZero e] (w : AffinePerm e) {A : Set ℤ}
    (hA : Abacus.IsMayaSet A) : Abacus.IsMayaSet ((w : ℤ → ℤ) '' A) := by
  rcases Abacus.isMayaSet_iff.mp hA with ⟨⟨A₀, hlo⟩, ⟨B₀, hhi⟩⟩
  rcases exists_bound_sub_affinePerm w with ⟨M, hM⟩
  rw [Abacus.isMayaSet_iff]
  refine ⟨⟨A₀ - M, fun q hq ↦ ?_⟩, ⟨B₀ + M, fun q hq ↦ ?_⟩⟩
  · refine ⟨w⁻¹ q, hlo (w⁻¹ q) ?_, AffinePerm.apply_inv_apply w q⟩
    have hbound : |w (w⁻¹ q) - w⁻¹ q| ≤ M := hM (w⁻¹ q)
    rw [AffinePerm.apply_inv_apply] at hbound
    rw [abs_le] at hbound
    linarith
  · rcases hq with ⟨z, hz, rfl⟩
    have hzb : z ≤ B₀ := hhi z hz
    have hbound : |w z - z| ≤ M := hM z
    rw [abs_le] at hbound
    linarith

/-- The action of `w : ↥(affineSymmSubgroup e)` on a `c`-charged Young diagram `lam`, defined via
the induced action of `w` on its `c`-charged abacus `lam.shiftedBetaSet c`. -/
noncomputable def affAct (e : ℕ) [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) : YoungDiagram :=
  diagOfAbacus
    (isMayaSet_image_affinePerm (w : AffinePerm e) (Abacus.isMayaSet_shiftedBetaSet c lam))

/-- Definitional formula for `affAct`. -/
theorem affAct_def (e : ℕ) [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e)) (lam : YoungDiagram) :
    affAct e c w lam =
      diagOfAbacus
        (isMayaSet_image_affinePerm (w : AffinePerm e) (Abacus.isMayaSet_shiftedBetaSet c lam)) :=
  by rfl

private theorem int_mod_eq_of_zmod_eq {e : ℕ} (a b : ℤ) (h : (a : ZMod e) = (b : ZMod e)) :
    a % (e : ℤ) = b % (e : ℤ) :=
  (ZMod.intCast_eq_intCast_iff' a b e).mp h

private theorem zmod_eq_of_int_mod_eq {e : ℕ} (a b : ℤ) (h : a % (e : ℤ) = b % (e : ℤ)) :
    (a : ZMod e) = (b : ZMod e) :=
  (ZMod.intCast_eq_intCast_iff' a b e).mpr h

private theorem affSimple_apply_of_zmod_eq {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) {q : ℤ}
    (hq : (q : ZMod e) = (i : ZMod e)) :
    (affSimple e he i : AffinePerm e) q = q + 1 := by
  rw [coe_affSimple, AffinePerm.simpleRefl_def]
  have hmod : q % (e : ℤ) = (i : ℤ) % (e : ℤ) :=
    int_mod_eq_of_zmod_eq q (i : ℤ) (by simpa using hq)
  simp [hmod]

private theorem affSimple_apply_of_zmod_eq_add_one {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e)
    {q : ℤ} (hq : (q : ZMod e) = (i : ZMod e) + 1) :
    (affSimple e he i : AffinePerm e) q = q - 1 := by
  rw [coe_affSimple, AffinePerm.simpleRefl_def]
  have hmod1 : q % (e : ℤ) = ((i : ℤ) + 1) % (e : ℤ) :=
    int_mod_eq_of_zmod_eq q ((i : ℤ) + 1) (by simpa using hq)
  have hne : q % (e : ℤ) ≠ (i : ℤ) % (e : ℤ) := by
    intro heq
    have hz : (q : ZMod e) = (i : ZMod e) := by
      simpa using zmod_eq_of_int_mod_eq q (i : ℤ) heq
    have h10 : (1 : ZMod e) = 0 :=
      add_left_cancel (show (i : ZMod e) + 1 = (i : ZMod e) + 0 by rw [add_zero, ← hq, hz])
    have hfact : Fact (1 < e) := ⟨by omega⟩
    exact one_ne_zero h10
  split_ifs with h1
  · exact absurd h1 hne
  · rfl

private theorem affSimple_apply_of_zmod_ne {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) {q : ℤ}
    (h1 : (q : ZMod e) ≠ (i : ZMod e)) (h2 : (q : ZMod e) ≠ (i : ZMod e) + 1) :
    (affSimple e he i : AffinePerm e) q = q := by
  rw [coe_affSimple, AffinePerm.simpleRefl_def]
  have hm1 : q % (e : ℤ) ≠ (i : ℤ) % (e : ℤ) := fun heq ↦
    h1 (by simpa using zmod_eq_of_int_mod_eq q (i : ℤ) heq)
  have hm2 : q % (e : ℤ) ≠ ((i : ℤ) + 1) % (e : ℤ) := fun heq ↦
    h2 (by simpa using zmod_eq_of_int_mod_eq q ((i : ℤ) + 1) heq)
  simp [hm1, hm2]

private theorem affSimple_involutive {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) (q : ℤ) :
    (affSimple e he i : AffinePerm e) ((affSimple e he i : AffinePerm e) q) = q := by
  rw [← AffinePerm.mul_apply]
  have hmul : (affSimple e he i : AffinePerm e) * (affSimple e he i : AffinePerm e) = 1 := by
    exact_mod_cast affSimple_mul_self e he i
  rw [hmul, AffinePerm.one_apply]

private theorem affSimple_le_cutoff {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) (m₀ q : ℤ)
    (hq : q ≤ (i : ℤ) + 1 + m₀ * (e : ℤ)) :
    (affSimple e he i : AffinePerm e) q ≤ (i : ℤ) + 1 + m₀ * (e : ℤ) := by
  by_cases h1 : (q : ZMod e) = (i : ZMod e)
  · rw [affSimple_apply_of_zmod_eq he i h1]
    have hdvd : ((e : ℤ) ∣ q - (i : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (i : ℤ) q e).mp (by simpa using h1.symm)
    rcases hdvd with ⟨m, hm⟩
    have hqeq : q = (i : ℤ) + m * (e : ℤ) := by linarith
    have hmul : (m - m₀) * (e : ℤ) ≤ 1 := by linarith
    have hmle : m ≤ m₀ := by nlinarith
    nlinarith
  · by_cases h2 : (q : ZMod e) = (i : ZMod e) + 1
    · rw [affSimple_apply_of_zmod_eq_add_one he i h2]
      linarith
    · rw [affSimple_apply_of_zmod_ne he i h1 h2]
      exact hq

private theorem affSimple_le_cutoff_iff {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e) (m₀ q : ℤ) :
    (affSimple e he i : AffinePerm e) q ≤ (i : ℤ) + 1 + m₀ * (e : ℤ) ↔
      q ≤ (i : ℤ) + 1 + m₀ * (e : ℤ) := by
  constructor
  · intro h
    have h' := affSimple_le_cutoff he i m₀ _ h
    rwa [affSimple_involutive he i q] at h'
  · exact affSimple_le_cutoff he i m₀ q

private theorem chargeOfAbacus_image_affSimple {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e)
    {A : Set ℤ} (hA : Abacus.IsMayaSet A) :
    chargeOfAbacus (isMayaSet_image_affinePerm (affSimple e he i : AffinePerm e) hA) =
      chargeOfAbacus hA := by
  rcases (Abacus.isMayaSet_iff.mp hA).1 with ⟨A₀, hlo⟩
  set m₀ : ℤ := (A₀ - ((i : ℤ) + 1)) / (e : ℤ)
  set K : ℤ := (i : ℤ) + 1 + m₀ * (e : ℤ)
  have hepos : (0 : ℤ) < (e : ℤ) := by omega
  have hKA₀ : K ≤ A₀ := by
    have hmod : 0 ≤ (A₀ - ((i : ℤ) + 1)) % (e : ℤ) := Int.emod_nonneg _ (ne_of_gt hepos)
    have hdiv := Int.emod_add_mul_ediv (A₀ - ((i : ℤ) + 1)) (e : ℤ)
    dsimp only [K, m₀]
    linarith
  have hKA : ∀ q ≤ K, q ∈ A := fun q hq ↦ hlo q (le_trans hq hKA₀)
  have hKsA : ∀ q ≤ K, q ∈ ((affSimple e he i : AffinePerm e) : ℤ → ℤ) '' A := by
    intro q hq
    refine ⟨(affSimple e he i : AffinePerm e) q, hKA _ ?_, affSimple_involutive he i q⟩
    exact (affSimple_le_cutoff_iff he i m₀ q).mpr hq
  have himg : Set.Ioi K ∩ ((affSimple e he i : AffinePerm e) : ℤ → ℤ) '' A =
      ((affSimple e he i : AffinePerm e) : ℤ → ℤ) '' (Set.Ioi K ∩ A) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_image]
    constructor
    · rintro ⟨hyK, x, hxA, rfl⟩
      refine ⟨x, ⟨?_, hxA⟩, rfl⟩
      by_contra hle
      push Not at hle
      have := (affSimple_le_cutoff_iff he i m₀ x).mpr hle
      linarith
    · rintro ⟨x, ⟨hxK, hxA⟩, rfl⟩
      refine ⟨?_, x, hxA, rfl⟩
      by_contra hle
      push Not at hle
      have := (affSimple_le_cutoff_iff he i m₀ x).mp hle
      linarith
  have hinj : Function.Injective ((affSimple e he i : AffinePerm e) : ℤ → ℤ) :=
    ((affSimple e he i : AffinePerm e) : Equiv.Perm ℤ).injective
  rw [chargeOfAbacus_eq_add_ncard_inter_Ioi _ hKsA,
      chargeOfAbacus_eq_add_ncard_inter_Ioi hA hKA, himg,
      Set.ncard_image_of_injective _ hinj]

private theorem eq_one_of_e_eq_one {e : ℕ} [NeZero e] (h1 : e = 1)
    (w : ↥(affineSymmSubgroup e)) : w = 1 := by
  subst h1
  apply Subtype.ext
  apply AffinePerm.ext_finitePart_shiftVec
  · exact Subsingleton.elim _ _
  · ext j
    have hsum := (mem_affineSymmSubgroup_iff (w := (w : AffinePerm 1))).mp w.2
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simpa [AffinePerm.shiftVec_one] using hsum

private theorem chargeOfAbacus_image_affineSymm {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e))
    {A : Set ℤ} (hA : Abacus.IsMayaSet A) :
    chargeOfAbacus (isMayaSet_image_affinePerm (w : AffinePerm e) hA) = chargeOfAbacus hA := by
  by_cases he2 : 2 ≤ e
  · rcases exists_word_of_affLength he2 w with ⟨ω, rfl, -⟩
    induction ω with
    | nil =>
      have himg : (((([] : List (Fin e)).map (affSimple e he2)).prod :
          ↥(affineSymmSubgroup e)) : AffinePerm e) '' A = A := by
        simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one]
        ext q
        simp
      have h := eq_diagOfAbacus_of_shiftedBetaSet_eq
        (isMayaSet_image_affinePerm _ hA) ((shiftedBetaSet_diagOfAbacus hA).trans himg.symm)
      exact h.2.symm
    | cons i ω ih =>
      set w' : ↥(affineSymmSubgroup e) := (ω.map (affSimple e he2)).prod
      have hA' : Abacus.IsMayaSet ((w' : AffinePerm e) '' A) :=
        isMayaSet_image_affinePerm (w' : AffinePerm e) hA
      have himg : ((((i :: ω).map (affSimple e he2)).prod : ↥(affineSymmSubgroup e)) :
          AffinePerm e) '' A =
            (affSimple e he2 i : AffinePerm e) '' ((w' : AffinePerm e) '' A) := by
        rw [List.map_cons, List.prod_cons, Subgroup.coe_mul]
        ext q
        simp only [w', Set.mem_image, AffinePerm.mul_apply, exists_exists_and_eq_and]
      have hstep := chargeOfAbacus_image_affSimple he2 i hA'
      have h := eq_diagOfAbacus_of_shiftedBetaSet_eq
        (isMayaSet_image_affinePerm _ hA)
        ((shiftedBetaSet_diagOfAbacus (isMayaSet_image_affinePerm _ hA')).trans himg.symm)
      rw [← h.2, hstep, ih]
  · have he1 : e = 1 := by
      have := NeZero.pos e
      omega
    have hw1 : w = 1 := eq_one_of_e_eq_one he1 w
    subst hw1
    have himg : ((1 : ↥(affineSymmSubgroup e)) : AffinePerm e) '' A = A := by
      simp only [OneMemClass.coe_one]
      ext q
      simp
    have h := eq_diagOfAbacus_of_shiftedBetaSet_eq
      (isMayaSet_image_affinePerm _ hA) ((shiftedBetaSet_diagOfAbacus hA).trans himg.symm)
    exact h.2.symm

/-- Every element of the affine symmetric group preserves the charge `c` of a charged abacus. -/
theorem chargeOfAbacus_image_eq {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) :
    chargeOfAbacus
      (isMayaSet_image_affinePerm (w : AffinePerm e) (Abacus.isMayaSet_shiftedBetaSet c lam)) =
      c := by
  rw [chargeOfAbacus_image_affineSymm w (Abacus.isMayaSet_shiftedBetaSet c lam),
      chargeOfAbacus_shiftedBetaSet]

/-- The `c`-charged abacus of `affAct e c w lam` is the image of `lam.shiftedBetaSet c` under
`w`. -/
@[simp]
theorem shiftedBetaSet_affAct {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) :
    (affAct e c w lam).shiftedBetaSet c = (w : AffinePerm e) '' (lam.shiftedBetaSet c) := by
  rw [affAct_def]
  have hc := chargeOfAbacus_image_eq c w lam
  have hdiag := shiftedBetaSet_diagOfAbacus
    (isMayaSet_image_affinePerm (w : AffinePerm e) (Abacus.isMayaSet_shiftedBetaSet c lam))
  rwa [hc] at hdiag

/-- The identity permutation acts trivially on charged Young diagrams. -/
@[simp]
theorem affAct_one {e : ℕ} [NeZero e] (c : ℤ) (lam : YoungDiagram) :
    affAct e c 1 lam = lam := by
  refine (YoungDiagram.shiftedBetaSet_inj (c₁ := c) (c₂ := c).mp ?_).2
  rw [shiftedBetaSet_affAct, OneMemClass.coe_one]
  ext q
  simp

/-- Multiplicativity of the action of `↥(affineSymmSubgroup e)` on `c`-charged Young diagrams. -/
theorem affAct_mul {e : ℕ} [NeZero e] (c : ℤ) (u v : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) :
    affAct e c (u * v) lam = affAct e c u (affAct e c v lam) := by
  refine (YoungDiagram.shiftedBetaSet_inj (c₁ := c) (c₂ := c).mp ?_).2
  rw [shiftedBetaSet_affAct, shiftedBetaSet_affAct, shiftedBetaSet_affAct, Subgroup.coe_mul]
  ext q
  simp only [Set.mem_image, AffinePerm.mul_apply, exists_exists_and_eq_and]

/-- Each simple generator `affSimple e he i` acts as an involution on charged Young diagrams. -/
@[simp]
theorem affAct_simple_simple {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    (lam : YoungDiagram) :
    affAct e c (affSimple e he i) (affAct e c (affSimple e he i) lam) = lam := by
  rw [← affAct_mul, affSimple_mul_self, affAct_one]

/-- Left cancellation of `affAct` by the inverse permutation. -/
@[simp]
theorem affAct_inv_affAct {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) :
    affAct e c w⁻¹ (affAct e c w lam) = lam := by
  rw [← affAct_mul, inv_mul_cancel, affAct_one]

/-- Right cancellation of `affAct` by the inverse permutation. -/
@[simp]
theorem affAct_affAct_inv {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) :
    affAct e c w (affAct e c w⁻¹ lam) = lam := by
  rw [← affAct_mul, mul_inv_cancel, affAct_one]

/-- Injectivity of the action of a fixed affine permutation on charged Young diagrams. -/
theorem affAct_inj {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    {lam mu : YoungDiagram} (h : affAct e c w lam = affAct e c w mu) : lam = mu := by
  have h' := congrArg (affAct e c w⁻¹) h
  simpa using h'

/-- The action of `↥(affineSymmSubgroup e)` preserves `e`-cores. -/
theorem isCore_affAct {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    {lam : YoungDiagram} (hcore : lam.IsCore e) : (affAct e c w lam).IsCore e := by
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (NeZero.ne e)
  rw [isCore_iff_shiftedBetaSet_sub_mem he1 c] at hcore ⊢
  intro y hy
  rw [shiftedBetaSet_affAct] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x - (e : ℤ), hcore x hx, AffinePerm.apply_sub_nat (w : AffinePerm e) x⟩

/-- A Young diagram `lam` is an `e`-core if and only if `affAct e c w lam` is an `e`-core. -/
theorem isCore_affAct_iff {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e))
    (lam : YoungDiagram) : (affAct e c w lam).IsCore e ↔ lam.IsCore e :=
  ⟨fun h ↦ by simpa using isCore_affAct c w⁻¹ h, isCore_affAct c w⟩

/-! ### Exact cell action of simple reflections on `e`-cores -/

private theorem mem_image_affSimple_iff {e : ℕ} [NeZero e] (he : 2 ≤ e) (i : Fin e)
    (S : Set ℤ) (q : ℤ) :
    q ∈ (affSimple e he i : AffinePerm e) '' S ↔ (affSimple e he i : AffinePerm e) q ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [affSimple_involutive he i x]
  · intro h
    exact ⟨(affSimple e he i : AffinePerm e) q, h, affSimple_involutive he i q⟩

/-- Applying `affSimple e he i` turns addable `i`-nodes into removable `i`-nodes. -/
theorem hasRemovableRes_affAct_simple_iff {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    (lam : YoungDiagram) :
    HasRemovableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) ↔
      HasAddableRes e c lam (i : ZMod e) := by
  rw [hasRemovableRes_iff_abacus, hasAddableRes_iff_abacus, shiftedBetaSet_affAct]
  constructor
  · rintro ⟨y, hymem, hymod, hynot⟩
    rw [mem_image_affSimple_iff, affSimple_apply_of_zmod_eq_add_one he i hymod] at hymem
    have hy1mod : ((y - 1 : ℤ) : ZMod e) = (i : ZMod e) := by
      push_cast
      rw [hymod]
      ring
    rw [mem_image_affSimple_iff, affSimple_apply_of_zmod_eq he i hy1mod] at hynot
    refine ⟨y - 1, hymem, hy1mod, ?_⟩
    simpa using hynot
  · rintro ⟨x, hxmem, hxmod, hxnot⟩
    have hx1mod : ((x + 1 : ℤ) : ZMod e) = (i : ZMod e) + 1 := by
      push_cast
      rw [hxmod]
    refine ⟨x + 1, ?_, hx1mod, ?_⟩
    · rw [mem_image_affSimple_iff, affSimple_apply_of_zmod_eq_add_one he i hx1mod]
      simpa using hxmem
    · rw [mem_image_affSimple_iff, add_sub_cancel_right, affSimple_apply_of_zmod_eq he i hxmod]
      exact hxnot

/-- Applying `affSimple e he i` turns removable `i`-nodes into addable `i`-nodes. -/
theorem hasAddableRes_affAct_simple_iff {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    (lam : YoungDiagram) :
    HasAddableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) ↔
      HasRemovableRes e c lam (i : ZMod e) := by
  have h := hasRemovableRes_affAct_simple_iff he c i (affAct e c (affSimple e he i) lam)
  rw [affAct_simple_simple] at h
  exact h.symm

private noncomputable def stepRight (e : ℕ) (S : Set ℤ) (i : ZMod e) (z : ℤ) : ℤ := by
  classical
  exact if (z : ZMod e) = i ∧ z + 1 ∉ S then z + 1 else z

private theorem eq_of_strictAnti_of_range_eq {f g : ℕ → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (hrange : Set.range f = Set.range g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfn : f n ∈ Set.range g := hrange ▸ Set.mem_range_self n
    rcases hfn with ⟨m, hm⟩
    have hnm : n ≤ m := by
      by_contra hlt
      push Not at hlt
      have heq : f m = f n := (ih m hlt).trans hm
      exact absurd (hf.injective heq) (Nat.ne_of_lt hlt)
    have hle1 : f n ≤ g n := hm ▸ hg.antitone hnm
    have hgn : g n ∈ Set.range f := hrange.symm ▸ Set.mem_range_self n
    rcases hgn with ⟨k, hk⟩
    have hnk : n ≤ k := by
      by_contra hlt
      push Not at hlt
      have heq : g k = g n := (ih k hlt).symm.trans hk
      exact absurd (hg.injective heq) (Nat.ne_of_lt hlt)
    have hle2 : g n ≤ f n := hk ▸ hf.antitone hnk
    exact le_antisymm hle1 hle2

private theorem stepRight_strictMono_on {e : ℕ} (S : Set ℤ) (i : ZMod e) {z₁ z₂ : ℤ}
    (hz₂ : z₂ ∈ S) (hlt : z₁ < z₂) :
    stepRight e S i z₁ < stepRight e S i z₂ := by
  dsimp only [stepRight]
  split_ifs with h1 h2 h2
  · omega
  · have : z₁ + 1 ≠ z₂ := fun heq ↦ h1.2 (heq ▸ hz₂)
    omega
  · omega
  · omega

private theorem image_stepRight_eq_affSimple {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e)) :
    stepRight e (lam.shiftedBetaSet c) (i : ZMod e) '' (lam.shiftedBetaSet c) =
      (affSimple e he i : AffinePerm e) '' (lam.shiftedBetaSet c) := by
  set S := lam.shiftedBetaSet c
  have hclosed : ∀ y ∈ S, (y : ZMod e) = (i : ZMod e) + 1 → y - 1 ∈ S := by
    intro y hy hymod
    by_contra hnot
    exact hnoRem ((hasRemovableRes_iff_abacus e c lam (i : ZMod e)).mpr ⟨y, hy, hymod, hnot⟩)
  have h10 : (1 : ZMod e) ≠ 0 := by
    have hfact : Fact (1 < e) := ⟨by omega⟩
    exact one_ne_zero
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    dsimp only [stepRight]
    split_ifs with hcond
    · refine ⟨z, hz, ?_⟩
      exact affSimple_apply_of_zmod_eq he i hcond.1
    · by_cases hmod : (z : ZMod e) = (i : ZMod e)
      · have hz1 : z + 1 ∈ S := by
          by_contra hnot
          exact hcond ⟨hmod, hnot⟩
        have hz1mod : ((z + 1 : ℤ) : ZMod e) = (i : ZMod e) + 1 := by
          push_cast
          rw [hmod]
        refine ⟨z + 1, hz1, ?_⟩
        rw [affSimple_apply_of_zmod_eq_add_one he i hz1mod]
        ring
      · by_cases hmod1 : (z : ZMod e) = (i : ZMod e) + 1
        · have hz1 : z - 1 ∈ S := hclosed z hz hmod1
          have hz1mod : ((z - 1 : ℤ) : ZMod e) = (i : ZMod e) := by
            push_cast
            rw [hmod1]
            ring
          refine ⟨z - 1, hz1, ?_⟩
          rw [affSimple_apply_of_zmod_eq he i hz1mod]
          ring
        · exact ⟨z, hz, affSimple_apply_of_zmod_ne he i hmod hmod1⟩
  · rintro ⟨x, hx, rfl⟩
    by_cases hmod : (x : ZMod e) = (i : ZMod e)
    · rw [affSimple_apply_of_zmod_eq he i hmod]
      by_cases hx1 : x + 1 ∈ S
      · refine ⟨x + 1, hx1, ?_⟩
        dsimp only [stepRight]
        have hne : ((x + 1 : ℤ) : ZMod e) ≠ (i : ZMod e) := by
          intro heq
          push_cast at heq
          rw [hmod] at heq
          exact h10 (add_left_cancel (heq.trans (add_zero _).symm))
        split_ifs with h
        · exact absurd h.1 hne
        · rfl
      · refine ⟨x, hx, ?_⟩
        dsimp only [stepRight]
        simp [hmod, hx1]
    · by_cases hmod1 : (x : ZMod e) = (i : ZMod e) + 1
      · rw [affSimple_apply_of_zmod_eq_add_one he i hmod1]
        have hx1 : x - 1 ∈ S := hclosed x hx hmod1
        refine ⟨x - 1, hx1, ?_⟩
        dsimp only [stepRight]
        have hmem : (x - 1) + 1 ∈ S := by simpa using hx
        split_ifs with h
        · exact absurd hmem h.2
        · rfl
      · rw [affSimple_apply_of_zmod_ne he i hmod hmod1]
        refine ⟨x, hx, ?_⟩
        dsimp only [stepRight]
        simp [hmod]

/-- Exact row-length formula for `affAct e c (affSimple e he i) lam` when `lam` has no removable
`i`-nodes: every row ending in an addable `i`-node grows by `1`, and all other rows stay fixed. -/
theorem rowLen_affAct_simple_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e)) (r : ℕ) :
    (affAct e c (affSimple e he i) lam).rowLen r =
      if ((lam.intBetaNumber r + c : ℤ) : ZMod e) = (i : ZMod e) ∧
          (r = 0 ∨ lam.rowLen r < lam.rowLen (r - 1))
      then lam.rowLen r + 1 else lam.rowLen r := by
  set mu := affAct e c (affSimple e he i) lam
  let f : ℕ → ℤ := fun k ↦ mu.intBetaNumber k + c
  let g : ℕ → ℤ := fun k ↦
    stepRight e (lam.shiftedBetaSet c) (i : ZMod e) (lam.intBetaNumber k + c)
  have hf : StrictAnti f := fun a b hab ↦ by
    dsimp only [f]
    have hmu := mu.strictAnti_intBetaNumber hab
    linarith
  have hg : StrictAnti g := fun a b hab ↦
    stepRight_strictMono_on (lam.shiftedBetaSet c) (i : ZMod e)
      (YoungDiagram.mem_shiftedBetaSet_iff.mpr ⟨a, rfl⟩)
      (by linarith [lam.strictAnti_intBetaNumber hab])
  have hrange : Set.range f = Set.range g := by
    have hrf : Set.range f = mu.shiftedBetaSet c := (YoungDiagram.shiftedBetaSet_def mu c).symm
    have hrg : Set.range g =
        stepRight e (lam.shiftedBetaSet c) (i : ZMod e) '' (lam.shiftedBetaSet c) := by
      ext y
      simp [g, YoungDiagram.mem_shiftedBetaSet_iff]
    rw [hrf, hrg, shiftedBetaSet_affAct, image_stepRight_eq_affSimple he c i hnoRem]
  have hfg : f r = g r := congrFun (eq_of_strictAnti_of_range_eq hf hg hrange) r
  have hnot_iff : lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c ↔
      r = 0 ∨ lam.rowLen r < lam.rowLen (r - 1) := by
    have h1 := isAddable_iff_abacus c lam r (lam.rowLen r)
    have h2 := YoungDiagram.isAddable_iff_rowLen (μ := lam) (i := r) (j := lam.rowLen r)
    have h3 : lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c ↔
        ∀ i', r = i' + 1 → lam.rowLen r < lam.rowLen i' := by
      simpa using h1.symm.trans h2
    rw [h3]
    cases r with
    | zero => simp
    | succ r' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel]
      refine ⟨fun h ↦ h r' rfl, fun h i' hi' ↦ ?_⟩
      obtain rfl : i' = r' := by omega
      exact h
  dsimp only [f, g, stepRight] at hfg
  split_ifs at hfg ⊢ with h1 h2 h2
  · rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply] at hfg
    omega
  · exact absurd ⟨h1.1, hnot_iff.mpr h1.2⟩ h2
  · exact absurd ⟨h2.1, hnot_iff.mp h2.2⟩ h1
  · rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply] at hfg
    omega

/-- When `lam` has no removable `i`-nodes, applying `affSimple e he i` yields a larger Young
diagram. -/
theorem le_affAct_simple_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e)) :
    lam ≤ affAct e c (affSimple e he i) lam := by
  intro x hx
  rw [YoungDiagram.mem_iff_lt_rowLen] at hx ⊢
  rw [rowLen_affAct_simple_of_not_hasRemovableRes he c i hnoRem]
  split_ifs <;> omega

/-- Exact cell membership of `affAct e c (affSimple e he i) lam` when `lam` has no removable
`i`-nodes: it adds all addable `i`-nodes of `lam`. -/
theorem mem_affAct_simple_iff_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e))
    (x : ℕ × ℕ) :
    x ∈ affAct e c (affSimple e he i) lam ↔
      x ∈ lam ∨ (lam.IsAddable x ∧ chargedResidue e c x = (i : ZMod e)) := by
  rcases x with ⟨r, s⟩
  have hnot_iff : lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c ↔
      r = 0 ∨ lam.rowLen r < lam.rowLen (r - 1) := by
    have h1 := isAddable_iff_abacus c lam r (lam.rowLen r)
    have h2 := YoungDiagram.isAddable_iff_rowLen (μ := lam) (i := r) (j := lam.rowLen r)
    have h3 : lam.intBetaNumber r + c + 1 ∉ lam.shiftedBetaSet c ↔
        ∀ i', r = i' + 1 → lam.rowLen r < lam.rowLen i' := by
      simpa using h1.symm.trans h2
    rw [h3]
    cases r with
    | zero => simp
    | succ r' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel]
      refine ⟨fun h ↦ h r' rfl, fun h i' hi' ↦ ?_⟩
      obtain rfl : i' = r' := by omega
      exact h
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_affAct_simple_of_not_hasRemovableRes he c i hnoRem r,
      isAddable_and_chargedResidue_iff e c lam r s (i : ZMod e), hnot_iff]
  split_ifs with h
  · constructor
    · intro hlt
      by_cases hs : s < lam.rowLen r
      · exact Or.inl hs
      · exact Or.inr ⟨by omega, h.1, h.2⟩
    · rintro (hlt | ⟨rfl, -, -⟩) <;> omega
  · constructor
    · intro hlt
      exact Or.inl hlt
    · rintro (hlt | ⟨rfl, h1, h2⟩)
      · exact hlt
      · exact absurd ⟨h1, h2⟩ h

/-- If `lam` has no removable `i`-nodes, then `affAct e c (affSimple e he i) lam` has no addable
`i`-nodes. -/
theorem not_hasAddableRes_affAct_simple_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (c : ℤ) (i : Fin e) {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e)) :
    ¬ HasAddableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) := by
  rwa [hasAddableRes_affAct_simple_iff]

/-- If `lam` has an addable `i`-node, then `affAct e c (affSimple e he i) lam` has a removable
`i`-node. -/
theorem hasRemovableRes_affAct_simple_of_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hadd : HasAddableRes e c lam (i : ZMod e)) :
    HasRemovableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) :=
  (hasRemovableRes_affAct_simple_iff he c i lam).mpr hadd

/-- If `lam` has an addable `i`-node and no removable `i`-nodes, then applying `affSimple e he i`
strictly enlarges `lam`. -/
theorem lt_affAct_simple_of_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e))
    (hadd : HasAddableRes e c lam (i : ZMod e)) :
    lam < affAct e c (affSimple e he i) lam := by
  refine lt_of_le_of_ne (le_affAct_simple_of_not_hasRemovableRes he c i hnoRem) ?_
  intro heq
  rcases (hasAddableRes_def e c lam (i : ZMod e)).mp hadd with ⟨x, hxadd, hxres⟩
  have hxmem : x ∈ affAct e c (affSimple e he i) lam :=
    (mem_affAct_simple_iff_of_not_hasRemovableRes he c i hnoRem x).mpr (Or.inr ⟨hxadd, hxres⟩)
  rw [← heq] at hxmem
  exact hxadd.notMem hxmem

/-- If `lam` has an addable `i`-node and no removable `i`-nodes, then applying `affSimple e he i`
strictly increases the number of cells. -/
theorem card_lt_card_affAct_simple_of_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e))
    (hadd : HasAddableRes e c lam (i : ZMod e)) :
    lam.card < (affAct e c (affSimple e he i) lam).card := by
  have hlt := lt_affAct_simple_of_hasAddableRes he c i hnoRem hadd
  exact Finset.card_lt_card hlt

/-- If `lam` has no addable `i`-nodes, then `affAct e c (affSimple e he i) lam` has no removable
`i`-nodes. -/
theorem not_hasRemovableRes_affAct_simple_of_not_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (c : ℤ) (i : Fin e) {lam : YoungDiagram} (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e)) :
    ¬ HasRemovableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) := by
  rwa [hasRemovableRes_affAct_simple_iff]

/-- When `lam` has no addable `i`-nodes, applying `affSimple e he i` yields a smaller Young
diagram. -/
theorem affAct_simple_le_of_not_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    {lam : YoungDiagram} (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e)) :
    affAct e c (affSimple e he i) lam ≤ lam := by
  have hnoRem := not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hnoAdd
  simpa using le_affAct_simple_of_not_hasRemovableRes he c i hnoRem

/-- Exact cell membership of `affAct e c (affSimple e he i) lam` when `lam` has no addable
`i`-nodes: it removes all removable `i`-nodes of `lam`. -/
theorem mem_affAct_simple_iff_of_not_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e))
    (x : ℕ × ℕ) :
    x ∈ affAct e c (affSimple e he i) lam ↔
      x ∈ lam ∧ ¬ (lam.IsCorner x ∧ chargedResidue e c x = (i : ZMod e)) := by
  set nu := affAct e c (affSimple e he i) lam
  have hnoRem : ¬ HasRemovableRes e c nu (i : ZMod e) :=
    not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hnoAdd
  have hle : nu ≤ lam := affAct_simple_le_of_not_hasAddableRes he c i hnoAdd
  have hmem_lam :
      ∀ y : ℕ × ℕ, y ∈ lam ↔ y ∈ nu ∨ (nu.IsAddable y ∧ chargedResidue e c y = i) := by
    intro y
    have h := mem_affAct_simple_iff_of_not_hasRemovableRes he c i hnoRem y
    rwa [affAct_simple_simple] at h
  constructor
  · intro hxnu
    refine ⟨hle hxnu, ?_⟩
    rintro ⟨hcor, hres⟩
    have hcornu : nu.IsCorner x := isCorner_of_le_of_isCorner hle hxnu hcor
    exact hnoRem ((hasRemovableRes_def e c nu (i : ZMod e)).mpr ⟨x, hcornu, hres⟩)
  · rintro ⟨hxlam, hnotcor⟩
    by_contra hxnu
    rcases (hmem_lam x).mp hxlam with hx' | ⟨haddnu, hres⟩
    · exact hxnu hx'
    · apply hnotcor
      refine ⟨?_, hres⟩
      rw [YoungDiagram.isCorner_def]
      refine ⟨hxlam, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
      · rcases (hmem_lam (x.1, x.2 + 1)).mp hright with hrnu | ⟨hradd, -⟩
        · exact hxnu (nu.isLowerSet (show x ≤ (x.1, x.2 + 1) from ⟨le_rfl, Nat.le_succ _⟩) hrnu)
        · exact hxnu (hradd.mem_left rfl)
      · rcases (hmem_lam (x.1 + 1, x.2)).mp hbelow with hbnu | ⟨hbadd, -⟩
        · exact hxnu (nu.isLowerSet (show x ≤ (x.1 + 1, x.2) from ⟨Nat.le_succ _, le_rfl⟩) hbnu)
        · exact hxnu (hbadd.mem_above rfl)

/-- If `lam` has a removable `i`-node, then `affAct e c (affSimple e he i) lam` has an addable
`i`-node. -/
theorem hasAddableRes_affAct_simple_of_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hrem : HasRemovableRes e c lam (i : ZMod e)) :
    HasAddableRes e c (affAct e c (affSimple e he i) lam) (i : ZMod e) :=
  (hasAddableRes_affAct_simple_iff he c i lam).mpr hrem

/-- If `lam` has a removable `i`-node and no addable `i`-nodes, then applying `affSimple e he i`
strictly shrinks `lam`. -/
theorem affAct_simple_lt_of_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    {lam : YoungDiagram} (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e))
    (hrem : HasRemovableRes e c lam (i : ZMod e)) :
    affAct e c (affSimple e he i) lam < lam := by
  have hnoRem := not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hnoAdd
  have hadd := hasAddableRes_affAct_simple_of_hasRemovableRes he c i hrem
  simpa using lt_affAct_simple_of_hasAddableRes he c i hnoRem hadd

/-- If `lam` has a removable `i`-node and no addable `i`-nodes, then applying `affSimple e he i`
strictly decreases the number of cells. -/
theorem card_affAct_simple_lt_of_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam : YoungDiagram} (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e))
    (hrem : HasRemovableRes e c lam (i : ZMod e)) :
    (affAct e c (affSimple e he i) lam).card < lam.card :=
  Finset.card_lt_card (affAct_simple_lt_of_hasRemovableRes he c i hnoAdd hrem)

/-- If `lam` has neither addable nor removable `i`-nodes, then `affSimple e he i` fixes `lam`. -/
theorem affAct_simple_eq_self_of_not_hasAddableRes_of_not_hasRemovableRes {e : ℕ} [NeZero e]
    (he : 2 ≤ e) (c : ℤ) (i : Fin e) {lam : YoungDiagram}
    (hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e))
    (hnoRem : ¬ HasRemovableRes e c lam (i : ZMod e)) :
    affAct e c (affSimple e he i) lam = lam :=
  le_antisymm (affAct_simple_le_of_not_hasAddableRes he c i hnoAdd)
    (le_affAct_simple_of_not_hasRemovableRes he c i hnoRem)

/-! ### Order-preservation lemmas -/

private theorem affAct_simple_le_of_le_of_not_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (c : ℤ) (i : Fin e) {lam mu : YoungDiagram}
    (hlam : ¬ HasAddableRes e c lam (i : ZMod e)) (hmu : ¬ HasAddableRes e c mu (i : ZMod e))
    (hle : lam ≤ mu) :
    affAct e c (affSimple e he i) lam ≤ affAct e c (affSimple e he i) mu := by
  intro x hx
  rw [mem_affAct_simple_iff_of_not_hasAddableRes he c i hlam] at hx
  rw [mem_affAct_simple_iff_of_not_hasAddableRes he c i hmu]
  refine ⟨hle hx.1, ?_⟩
  rintro ⟨hcor, hres⟩
  exact hx.2 ⟨isCorner_of_le_of_isCorner hle hx.1 hcor, hres⟩

private theorem affAct_simple_le_of_le_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (c : ℤ) (i : Fin e) {lam mu : YoungDiagram}
    (hlam : ¬ HasRemovableRes e c lam (i : ZMod e))
    (hmu : ¬ HasRemovableRes e c mu (i : ZMod e)) (hle : lam ≤ mu) :
    affAct e c (affSimple e he i) lam ≤ affAct e c (affSimple e he i) mu := by
  intro x hx
  rw [mem_affAct_simple_iff_of_not_hasRemovableRes he c i hlam] at hx
  rw [mem_affAct_simple_iff_of_not_hasRemovableRes he c i hmu]
  rcases hx with hxlam | ⟨hadd, hres⟩
  · exact Or.inl (hle hxlam)
  · rcases mem_or_isAddable_of_le_of_isAddable hle hadd with hxmu | haddmu
    · exact Or.inl hxmu
    · exact Or.inr ⟨haddmu, hres⟩

/-- Order preservation for `affSimple e he i` on Young diagrams with no addable `i`-nodes. -/
theorem affAct_simple_le_iff_of_not_hasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam mu : YoungDiagram}
    (hlam : ¬ HasAddableRes e c lam (i : ZMod e)) (hmu : ¬ HasAddableRes e c mu (i : ZMod e)) :
    lam ≤ mu ↔ affAct e c (affSimple e he i) lam ≤ affAct e c (affSimple e he i) mu := by
  refine ⟨affAct_simple_le_of_le_of_not_hasAddableRes he c i hlam hmu, fun hle ↦ ?_⟩
  have hlam' := not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hlam
  have hmu' := not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hmu
  simpa using affAct_simple_le_of_le_of_not_hasRemovableRes he c i hlam' hmu' hle

/-- Order preservation for `affSimple e he i` on Young diagrams with no removable `i`-nodes. -/
theorem affAct_simple_le_iff_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ)
    (i : Fin e) {lam mu : YoungDiagram}
    (hlam : ¬ HasRemovableRes e c lam (i : ZMod e))
    (hmu : ¬ HasRemovableRes e c mu (i : ZMod e)) :
    lam ≤ mu ↔ affAct e c (affSimple e he i) lam ≤ affAct e c (affSimple e he i) mu := by
  refine ⟨affAct_simple_le_of_le_of_not_hasRemovableRes he c i hlam hmu, fun hle ↦ ?_⟩
  have hlam' := not_hasAddableRes_affAct_simple_of_not_hasRemovableRes he c i hlam
  have hmu' := not_hasAddableRes_affAct_simple_of_not_hasRemovableRes he c i hmu
  simpa using affAct_simple_le_of_le_of_not_hasAddableRes he c i hlam' hmu' hle

private theorem affAct_simple_le_left_iff_of_not_hasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (c : ℤ) (i : Fin e) {lam mu : YoungDiagram}
    (hlam : ¬ HasRemovableRes e c lam (i : ZMod e))
    (hmu : ¬ HasAddableRes e c mu (i : ZMod e)) :
    lam ≤ mu ↔ affAct e c (affSimple e he i) lam ≤ mu := by
  constructor
  · intro hle x hx
    rw [mem_affAct_simple_iff_of_not_hasRemovableRes he c i hlam] at hx
    rcases hx with hxlam | ⟨hadd, hres⟩
    · exact hle hxlam
    · rcases mem_or_isAddable_of_le_of_isAddable hle hadd with hxmu | haddmu
      · exact hxmu
      · exact absurd ((hasAddableRes_def e c mu (i : ZMod e)).mpr ⟨x, haddmu, hres⟩) hmu
  · intro hle
    exact le_trans (le_affAct_simple_of_not_hasRemovableRes he c i hlam) hle

/-- Mixed inclusion lemma: if `lam` is an `e`-core and `mu` has no addable `i`-nodes, then
`lam ≤ mu ↔ affAct e c (affSimple e he i) lam ≤ mu`. -/
theorem affAct_simple_le_left_iff {e : ℕ} [NeZero e] (he : 2 ≤ e) (c : ℤ) (i : Fin e)
    {lam mu : YoungDiagram} (hlam : lam.IsCore e) (hmu : ¬ HasAddableRes e c mu (i : ZMod e)) :
    lam ≤ mu ↔ affAct e c (affSimple e he i) lam ≤ mu := by
  by_cases hrem : HasRemovableRes e c lam (i : ZMod e)
  · have hnoAdd : ¬ HasAddableRes e c lam (i : ZMod e) := fun hadd ↦
      not_hasAddableRes_and_hasRemovableRes (by omega) c hlam (i : ZMod e) ⟨hadd, hrem⟩
    have hnoRem' := not_hasRemovableRes_affAct_simple_of_not_hasAddableRes he c i hnoAdd
    have h := affAct_simple_le_left_iff_of_not_hasRemovableRes he c i hnoRem' hmu
    rw [affAct_simple_simple] at h
    exact h.symm
  · exact affAct_simple_le_left_iff_of_not_hasRemovableRes he c i hrem hmu

/-! ### Explicit abacus of `w • ⊥` and the introductory abacus erratum -/

private theorem shiftedBetaSet_bot_eq_iUnion {e : ℕ} [NeZero e] (c : ℤ) :
    (⊥ : YoungDiagram).shiftedBetaSet c =
      ⋃ i : Fin e, {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = c + ((i : ℤ) + 1) + (e : ℤ) * m} := by
  rw [YoungDiagram.shiftedBetaSet_bot]
  have hepos : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr (NeZero.pos e)
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hq
    set r : ℤ := (q - c - 1) % (e : ℤ)
    set m : ℤ := (q - c - 1) / (e : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hepos)
    have hre : r < (e : ℤ) := Int.emod_lt_of_pos _ hepos
    let i : Fin e := ⟨r.toNat, by omega⟩
    have hi : (i : ℤ) = r := Int.toNat_of_nonneg hr0
    have hdiv : r + (e : ℤ) * m = q - c - 1 := Int.emod_add_mul_ediv (q - c - 1) (e : ℤ)
    refine ⟨i, m, ?_, by linarith⟩
    have hmul : (e : ℤ) * m < 0 := by linarith
    nlinarith
  · rintro ⟨i, m, hm, rfl⟩
    have hi : (i : ℤ) < (e : ℤ) := Nat.cast_lt.mpr i.2
    have hmul : (e : ℤ) * m ≤ -(e : ℤ) := by nlinarith
    linarith

/-- Explicit runner decomposition of the `c`-charged abacus of `affAct e c w ⊥`, indexed by
`i : Fin e` via `c + (i + 1)`. -/
theorem shiftedBetaSet_affAct_bot {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e)) :
    (affAct e c w ⊥).shiftedBetaSet c =
      ⋃ i : Fin e, {q : ℤ | ∃ m : ℤ, m < 0 ∧
        q = (w : AffinePerm e) (c + ((i : ℤ) + 1)) + (e : ℤ) * m} := by
  rw [shiftedBetaSet_affAct, shiftedBetaSet_bot_eq_iUnion (e := e) c, Set.image_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  ext q
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨m, hm, ?_⟩
    rw [mul_comm (e : ℤ) m, AffinePerm.apply_add_zsmul, mul_comm m (e : ℤ)]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨c + ((i : ℤ) + 1) + (e : ℤ) * m, ⟨m, hm, rfl⟩, ?_⟩
    rw [mul_comm (e : ℤ) m, AffinePerm.apply_add_zsmul, mul_comm m (e : ℤ)]

/-- Pairwise disjointness of the `e` arithmetic progressions forming
`(affAct e c w ⊥).shiftedBetaSet c`. -/
theorem pairwiseDisjoint_affAct_bot_runners {e : ℕ} [NeZero e] (c : ℤ)
    (w : ↥(affineSymmSubgroup e)) :
    Pairwise (Function.onFun Disjoint fun i : Fin e ↦
      {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (w : AffinePerm e) (c + ((i : ℤ) + 1)) + (e : ℤ) * m}) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro q ⟨m₁, -, hq₁⟩ ⟨m₂, -, hq₂⟩
  apply hij
  apply window_zmod_injective_shift w c
  have heq : (w : AffinePerm e) (c + ((i : ℤ) + 1)) + (e : ℤ) * m₁ =
      (w : AffinePerm e) (c + ((j : ℤ) + 1)) + (e : ℤ) * m₂ := hq₁.symm.trans hq₂
  have hz := congrArg (Int.cast (R := ZMod e)) heq
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at hz
  simpa only [add_assoc] using hz

/-- Explicit runner decomposition of `(affAct e c w ⊥).shiftedBetaSet c` indexed by integers
`i ∈ Finset.Icc 1 e`. -/
theorem shiftedBetaSet_affAct_bot_Icc {e : ℕ} [NeZero e] (c : ℤ) (w : ↥(affineSymmSubgroup e)) :
    (affAct e c w ⊥).shiftedBetaSet c =
      ⋃ i ∈ Finset.Icc (1 : ℤ) (e : ℤ),
        {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (w : AffinePerm e) (c + i) + (e : ℤ) * m} := by
  rw [shiftedBetaSet_affAct_bot]
  ext q
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, hm, rfl⟩
    exact ⟨(i : ℤ) + 1, ⟨by omega, by omega⟩, m, hm, rfl⟩
  · rintro ⟨i, ⟨hi1, hie⟩, m, hm, rfl⟩
    refine ⟨⟨(i - 1).toNat, by omega⟩, m, hm, ?_⟩
    have hcast : ((⟨(i - 1).toNat, by omega⟩ : Fin e) : ℤ) + 1 = i := by
      change ((i - 1).toNat : ℤ) + 1 = i
      omega
    rw [hcast]

/-- Pairwise disjointness of the `Finset.Icc 1 e`-indexed runners of
`(affAct e c w ⊥).shiftedBetaSet c`. -/
theorem pairwiseDisjoint_affAct_bot_runners_Icc {e : ℕ} [NeZero e] (c : ℤ)
    (w : ↥(affineSymmSubgroup e)) :
    Set.PairwiseDisjoint (Finset.Icc (1 : ℤ) (e : ℤ) : Set ℤ)
      (fun i ↦ {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (w : AffinePerm e) (c + i) + (e : ℤ) * m}) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
  let i' : Fin e := ⟨(i - 1).toNat, by omega⟩
  let j' : Fin e := ⟨(j - 1).toNat, by omega⟩
  have hi' : (i' : ℤ) + 1 = i := by
    change ((i - 1).toNat : ℤ) + 1 = i
    omega
  have hj' : (j' : ℤ) + 1 = j := by
    change ((j - 1).toNat : ℤ) + 1 = j
    omega
  have hne : i' ≠ j' := fun h ↦ hij (by rw [← hi', ← hj', h])
  have hdisj := pairwiseDisjoint_affAct_bot_runners c w hne
  simpa only [Function.onFun, hi', hj'] using hdisj

/-- Counterexample showing that the `0 ≤ i < e` indexing in the uncharged abacus formula fails at
`w = 1` for every `e ≥ 2`: `0` lies in the `0`-charged abacus of `1 • ⊥`, but not in the
`0 ≤ i < e` union of negative progressions. -/
theorem propositionIntro_counterexample {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    (0 : ℤ) ∈ (affAct e 0 1 ⊥).shiftedBetaSet 0 ∧
      (0 : ℤ) ∉ ⋃ i ∈ Finset.range e,
        {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (1 : AffinePerm e) (i : ℤ) + (e : ℤ) * m} := by
  have hepos : (0 : ℤ) < (e : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) he
  refine ⟨?_, ?_⟩
  · simp
  · simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, AffinePerm.one_apply,
      not_exists, not_and]
    intro i hi m hm hzero
    have himul : (e : ℤ) * m ≤ -(e : ℤ) := by nlinarith
    have hilt : (i : ℤ) < (e : ℤ) := Nat.cast_lt.mpr hi
    linarith

/-- Consequence of `propositionIntro_counterexample`: the `0 ≤ i < e` union differs from
`(affAct e 0 1 ⊥).shiftedBetaSet 0` for every `e ≥ 2`. -/
theorem propositionIntro_ne {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    (affAct e 0 1 ⊥).shiftedBetaSet 0 ≠
      ⋃ i ∈ Finset.range e,
        {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (1 : AffinePerm e) (i : ℤ) + (e : ℤ) * m} := by
  intro heq
  have ⟨hmem, hnot⟩ := propositionIntro_counterexample (e := e) he
  exact hnot (heq ▸ hmem)

/-- Repaired uncharged abacus formula (`c = 0`): indexing over `i ∈ Finset.Icc 1 e` yields the
exact abacus `(affAct e 0 w ⊥).shiftedBetaSet 0`. -/
theorem propositionIntro_repaired {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    (affAct e 0 w ⊥).shiftedBetaSet 0 =
      ⋃ i ∈ Finset.Icc (1 : ℤ) (e : ℤ),
        {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (w : AffinePerm e) i + (e : ℤ) * m} := by
  simpa only [zero_add] using shiftedBetaSet_affAct_bot_Icc 0 w

/-- Pairwise disjointness of the `Finset.Icc 1 e`-indexed runners in
`propositionIntro_repaired`. -/
theorem pairwiseDisjoint_propositionIntro_repaired {e : ℕ} [NeZero e]
    (w : ↥(affineSymmSubgroup e)) :
    Set.PairwiseDisjoint (Finset.Icc (1 : ℤ) (e : ℤ) : Set ℤ)
      (fun i ↦ {q : ℤ | ∃ m : ℤ, m < 0 ∧ q = (w : AffinePerm e) i + (e : ℤ) * m}) := by
  simpa only [zero_add] using pairwiseDisjoint_affAct_bot_runners_Icc 0 w

end Papers.arxiv_2503_06975
