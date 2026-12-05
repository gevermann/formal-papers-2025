module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipa Das, Sushant Kala, Arunabha
   Mukhopadhyay, Anwesh Ray, "On the distribution of shapes of pure quartic number fields",
   arXiv:2506.23766 (v2), https://arxiv.org/abs/2506.23766, DOI:
   https://doi.org/10.1017/S0013091526101515. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23766.Defs
public import PaperLib.NumberTheory.NumberField.LatticeShape

import Papers.arxiv_2506_23766.TorusOrbits
import Papers.arxiv_2506_23766.PureQuarticIso
import Papers.arxiv_2506_23766.ShapeOrbitInjectivity
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shape as a Complete Invariant (Theorem 1.3)

This file formalizes Theorem 1.3 (`\label{shape complete invariant}`, `Apr_14.tex:416-422`)
and its proof (`Apr_14.tex:1033-1060`): for pure quartic fields in Funakura normal form,
`NumberField.shape (PureQuarticField m₁) = NumberField.shape (PureQuarticField m₂)` holds if and
only if either `m₁ = -m₂` with `m₁ ≡ m₂ ≡ 2 (mod 4)` or `m₁ = m₂`.

## Main results

* `Papers.arxiv_2506_23766.orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq` (in
  `ShapeOrbitInjectivity.lean`): orbit disjointness and parameter injectivity
  (`t₁ = t₂`, `|a₁| = |a₂|`, `b₁ = b₂`, `c₁ = c₂`) for `canonicalTorusShape` on Funakura normal
  forms.
* `Papers.arxiv_2506_23766.shape_pureQuarticField_eq_iff`: full if-and-only-if version of
  Theorem 1.3 for Funakura normal forms.
* `Papers.arxiv_2506_23766.shape_complete_invariant`: mutually exclusive `Xor` formulation of
  Theorem 1.3 matching `Apr_14.tex:416-422`.
* `Papers.arxiv_2506_23766.shape_complete_invariant_isoClass`: classification of equal shapes
  across arbitrary `IsTripleNorm` triples via `PureQuarticField` isomorphisms.
* `Papers.arxiv_2506_23766.shape_complete_invariant_witness_two`,
  `Papers.arxiv_2506_23766.shape_complete_invariant_witness_fiftyFour`,
  `Papers.arxiv_2506_23766.shape_complete_invariant_witness_five`: explicit non-vacuity
  witnesses for `m = ±2`, `m = ±54`, and `m = ±5`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Theorem 1.3 (`Apr_14.tex:416-422`) and Proof of Theorem 1.3 (`Apr_14.tex:1033-1060`) of
  `Apr_14.tex` (`arXiv:2506.23766v2`).
-/

public section

open NumberField
open scoped Polynomial

namespace Papers.arxiv_2506_23766

/-! ### 5. Theorem 1.3: Shape as a Complete Invariant -/

private lemma not_four_dvd_of_sf {x : ℤ} (hx : Squarefree x) : ¬ (4 : ℤ) ∣ x :=
  fun ⟨k, hk⟩ ↦ by have := Int.isUnit_iff.mp (hx 2 ⟨k, by linarith⟩); omega

private lemma squarefree_neg_int {x : ℤ} (hx : Squarefree x) : Squarefree (-x) :=
  Int.squarefree_natAbs.mp (by simpa using Int.squarefree_natAbs.mpr hx)

private lemma neg_triple_type_II_of_eq {a b c : ℤ} (hF : IsFunakuraNormal a b c)
    (ht : quarticTypeOf (tripleValue a b c) = quarticTypeOf (tripleValue (-a) b c)) :
    quarticTypeOf (tripleValue a b c) = .II ∧
      tripleValue a b c % 4 = 2 ∧ tripleValue (-a) b c % 4 = 2 := by
  have h8 := not_eight_dvd_of_isFunakuraNormal hF
  have hneg : tripleValue (-a) b c = -tripleValue a b c := by
    rw [tripleValue_def, tripleValue_def]; ring
  have h8_neg : ¬ (8 : ℤ) ∣ tripleValue (-a) b c := by
    rw [hneg]; exact fun ⟨k, hk⟩ ↦ h8 ⟨-k, by linarith⟩
  have hp₁ := quarticTypeOf_eq_iff_of_not_eight_dvd h8
  have hp₂ := quarticTypeOf_eq_iff_of_not_eight_dvd h8_neg
  cases h : quarticTypeOf (tripleValue a b c)
  · exfalso; have := hp₁.1.mp h; have := hp₂.1.mp (ht.symm.trans h); rw [hneg] at *; omega
  · have := hp₁.2.1.mp h; have := hp₂.2.1.mp (ht.symm.trans h); rw [hneg] at *
    exact ⟨rfl, by omega, by rw [hneg]; omega⟩
  · exfalso; have := hp₁.2.2.1.mp h; have := hp₂.2.2.1.mp (ht.symm.trans h); rw [hneg] at *; omega
  · exfalso; have := hp₁.2.2.2.1.mp h; have := hp₂.2.2.2.1.mp (ht.symm.trans h)
    rw [hneg] at *; omega
  · exfalso; have := hp₁.2.2.2.2.mp h; have := hp₂.2.2.2.2.mp (ht.symm.trans h)
    rw [hneg] at *; omega

private lemma isTripleNorm_neg_of_mod4_eq_two {a b c : ℤ} (hT : IsTripleNorm a b c)
    (hm : tripleValue a b c % 4 = 2) : IsTripleNorm (-a) b c := by
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, hsb, hsc, hab, hbc, hca, hb, hc, ha0, _, _⟩
  rw [isTripleNorm_iff]
  refine ⟨squarefree_neg_int hsa, hsb, hsc, hab.neg_left, hbc, hca.neg_right, hb, hc,
    neg_ne_zero.mpr ha0, ?_, ?_⟩
  · rintro ⟨h1, _⟩
    have ha_neg : a = -1 := by omega
    rw [ha_neg, tripleValue_def] at hm
    rcases Int.emod_two_eq_zero_or_one b with hb0 | hb1 <;>
      rcases Int.emod_two_eq_zero_or_one c with hc0 | hc1
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb0; ring_nf at hm; omega
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hb0; ring_nf at hm; omega
    · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hc0; ring_nf at hm; omega
    · obtain ⟨kb, hkb⟩ : ∃ kb, b = 2 * kb + 1 := ⟨b / 2, by omega⟩
      obtain ⟨kc, hkc⟩ : ∃ kc, c = 2 * kc + 1 := ⟨c / 2, by omega⟩
      rw [hkb, hkc] at hm; ring_nf at hm; omega
  · rw [tripleValue_def]; intro hneg4
    have : tripleValue a b c = 4 := by rw [tripleValue_def]; linarith
    omega

/-- **Theorem 1.3** (`\label{shape complete invariant}`, `Apr_14.tex:416-422`, full `↔` form):
for pure quartic fields `PureQuarticField m₁` and `PureQuarticField m₂` given by triples in
Funakura normal form, their lattice shapes coincide in `ShapeSpace 3` if and only if either
`m₁ = -m₂` with `m₁ ≡ m₂ ≡ 2 (mod 4)` or `m₁ = m₂`. -/
theorem shape_pureQuarticField_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    [Fact (Irreducible (quarticPoly (tripleValue a₁ b₁ c₁)))]
    [NumberField (PureQuarticField (tripleValue a₁ b₁ c₁))]
    [Fact (Irreducible (quarticPoly (tripleValue a₂ b₂ c₂)))]
    [NumberField (PureQuarticField (tripleValue a₂ b₂ c₂))] :
    (let hfin₁ : Module.finrank ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) - 1 = 3 := by
        have hne := normal_ne_zero hF₁; rw [finrank_pureQuarticField hne.2.1 hne.2.2]
      let hfin₂ : Module.finrank ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)) - 1 = 3 := by
        have hne := normal_ne_zero hF₂; rw [finrank_pureQuarticField hne.2.1 hne.2.2]
      (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField (tripleValue a₁ b₁ c₁)) =
        (congrArg ShapeSpace hfin₂) ▸
          NumberField.shape (PureQuarticField (tripleValue a₂ b₂ c₂))) ↔
      (tripleValue a₁ b₁ c₁ = -tripleValue a₂ b₂ c₂ ∧
          tripleValue a₁ b₁ c₁ % 4 = 2 ∧ tripleValue a₂ b₂ c₂ % 4 = 2) ∨
        tripleValue a₁ b₁ c₁ = tripleValue a₂ b₂ c₂ := by
  dsimp only
  rw [shape_pureQuarticField_eq_canonicalTorusShape hF₁,
    shape_pureQuarticField_eq_canonicalTorusShape hF₂]
  constructor
  · intro hsh
    obtain ⟨ht, ha_abs, hb, hc⟩ :=
      orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq hF₁ hF₂ hsh
    rcases Int.natAbs_eq_natAbs_iff.mp ha_abs with ha_eq | ha_neg
    · right; rw [tripleValue_def, tripleValue_def, ha_eq, hb, hc]
    · left
      have hm_neg : tripleValue a₁ b₁ c₁ = -tripleValue a₂ b₂ c₂ := by
        rw [tripleValue_def, tripleValue_def, ha_neg, hb, hc]; ring
      have ht_neg : quarticTypeOf (tripleValue a₂ b₂ c₂) =
          quarticTypeOf (tripleValue (-a₂) b₂ c₂) := by
        rw [ha_neg, hb, hc] at ht; exact ht.symm
      have ⟨_, hm₂, hm₂_neg⟩ := neg_triple_type_II_of_eq hF₂ ht_neg
      have hm₁ : tripleValue a₁ b₁ c₁ % 4 = 2 := by
        rw [show tripleValue a₁ b₁ c₁ = tripleValue (-a₂) b₂ c₂ by
          rw [tripleValue_def, tripleValue_def, ha_neg, hb, hc]]; exact hm₂_neg
      exact ⟨hm_neg, hm₁, hm₂⟩
  · rintro (⟨hm_neg, hm₁, hm₂⟩ | hm_eq)
    · rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
      rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
      have hm_eq' : tripleValue a₁ b₁ c₁ = tripleValue (-a₂) b₂ c₂ := by
        rw [hm_neg, tripleValue_def, tripleValue_def]; ring
      have htri :=
        tripleValue_inj_of_isTripleNorm hT₁ (isTripleNorm_neg_of_mod4_eq_two hT₂ hm₂) hm_eq'
      rcases Prod.mk.inj htri with ⟨ha₁_eq, hbc⟩
      rcases Prod.mk.inj hbc with ⟨hb₁_eq, hc₁_eq⟩
      have ht₁ : quarticTypeOf (tripleValue a₁ b₁ c₁) = .II :=
        (quarticTypeOf_eq_iff_of_not_eight_dvd (not_eight_dvd_of_isFunakuraNormal hF₁)).2.1.mpr
          (Or.inl hm₁)
      have ht₂ : quarticTypeOf (tripleValue a₂ b₂ c₂) = .II :=
        (quarticTypeOf_eq_iff_of_not_eight_dvd (not_eight_dvd_of_isFunakuraNormal hF₂)).2.1.mpr
          (Or.inl hm₂)
      rw [ht₁, ht₂, ha₁_eq, hb₁_eq, hc₁_eq]; simp [abs_neg]
    · rcases (isFunakuraNormal_iff a₁ b₁ c₁).mp hF₁ with ⟨hT₁, _, _, _⟩
      rcases (isFunakuraNormal_iff a₂ b₂ c₂).mp hF₂ with ⟨hT₂, _, _, _⟩
      have htri := tripleValue_inj_of_isTripleNorm hT₁ hT₂ hm_eq
      rcases Prod.mk.inj htri with ⟨ha₁_eq, hbc⟩
      rcases Prod.mk.inj hbc with ⟨hb₁_eq, hc₁_eq⟩
      rw [ha₁_eq, hb₁_eq, hc₁_eq]

/-- **Theorem 1.3** (`\label{shape complete invariant}`, `Apr_14.tex:416-422`, exclusive `Xor`
form): if `PureQuarticField m₁` and `PureQuarticField m₂` (from Funakura normal triples) have the
same shape in `ShapeSpace 3`, then *exactly one* of `(m₁ = -m₂ ∧ m₁ % 4 = 2 ∧ m₂ % 4 = 2)` and
`(m₁ = m₂)` holds. -/
theorem shape_complete_invariant {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    [Fact (Irreducible (quarticPoly (tripleValue a₁ b₁ c₁)))]
    [NumberField (PureQuarticField (tripleValue a₁ b₁ c₁))]
    [Fact (Irreducible (quarticPoly (tripleValue a₂ b₂ c₂)))]
    [NumberField (PureQuarticField (tripleValue a₂ b₂ c₂))]
    (hsh :
      let hfin₁ : Module.finrank ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) - 1 = 3 := by
        have hne := normal_ne_zero hF₁; rw [finrank_pureQuarticField hne.2.1 hne.2.2]
      let hfin₂ : Module.finrank ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)) - 1 = 3 := by
        have hne := normal_ne_zero hF₂; rw [finrank_pureQuarticField hne.2.1 hne.2.2]
      (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField (tripleValue a₁ b₁ c₁)) =
        (congrArg ShapeSpace hfin₂) ▸
          NumberField.shape (PureQuarticField (tripleValue a₂ b₂ c₂))) :
    Xor
      (tripleValue a₁ b₁ c₁ = -tripleValue a₂ b₂ c₂ ∧
        tripleValue a₁ b₁ c₁ % 4 = 2 ∧ tripleValue a₂ b₂ c₂ % 4 = 2)
      (tripleValue a₁ b₁ c₁ = tripleValue a₂ b₂ c₂) := by
  have hne := normal_ne_zero hF₁
  have hm₁_ne : tripleValue a₁ b₁ c₁ ≠ 0 := by
    rw [tripleValue_def]; exact mul_ne_zero (mul_ne_zero hne.1 (pow_ne_zero 2 hne.2.1))
      (pow_ne_zero 3 hne.2.2)
  rcases (shape_pureQuarticField_eq_iff hF₁ hF₂).mp hsh with ⟨hm_neg, hm₁, hm₂⟩ | hm_eq
  · exact Or.inl ⟨⟨hm_neg, hm₁, hm₂⟩, fun heq ↦ hm₁_ne (by linarith)⟩
  · exact Or.inr ⟨hm_eq, fun ⟨_hm_neg, _, _⟩ ↦ hm₁_ne (by linarith)⟩

/-! ### 6. Isomorphism-Class Formulation for Arbitrary `IsTripleNorm` Triples -/

private lemma cast_shape_eq_of_ringEquiv {m₁ m₂ : ℤ}
    [Fact (Irreducible (quarticPoly m₁))] [NumberField (PureQuarticField m₁)]
    [Fact (Irreducible (quarticPoly m₂))] [NumberField (PureQuarticField m₂)]
    (hfin₁ : Module.finrank ℚ (PureQuarticField m₁) - 1 = 3)
    (hfin₂ : Module.finrank ℚ (PureQuarticField m₂) - 1 = 3)
    (e : PureQuarticField m₁ ≃+* PureQuarticField m₂) :
    (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField m₁) =
      (congrArg ShapeSpace hfin₂) ▸ NumberField.shape (PureQuarticField m₂) := by
  have h := NumberField.shape_eq_of_ringEquiv e
  have h1 : ∀ {n₁ n₂ : ℕ} (p : n₁ = n₂) (q₁ : n₁ - 1 = 3) (q₂ : n₂ - 1 = 3)
      (s₁ : ShapeSpace (n₁ - 1)) (s₂ : ShapeSpace (n₂ - 1)),
      (congrArg (fun k ↦ ShapeSpace (k - 1)) p) ▸ s₁ = s₂ →
      (congrArg ShapeSpace q₁) ▸ s₁ = (congrArg ShapeSpace q₂) ▸ s₂ := by
    intro n₁ n₂ p q₁ q₂ s₁ s₂ hs; subst p; dsimp only at hs; rw [Subsingleton.elim q₁ q₂, hs]
  exact h1 (by omega) hfin₁ hfin₂ _ _ h

private lemma not_ringEquiv_neg_sq_of_field {m b : ℤ}
    [Fact (Irreducible (quarticPoly m))] (e : PureQuarticField m ≃+* PureQuarticField (b ^ 2)) :
    False := by
  let f : ℚ[X] := quarticPoly (b ^ 2)
  let p : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (b : ℚ)
  let q : ℚ[X] := Polynomial.X ^ 2 + Polynomial.C (b : ℚ)
  have hf_eq : f = p * q := by
    dsimp [f, p, q]; rw [quarticPoly_def]; push_cast; rw [map_pow]; ring
  have hp_deg : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (b : ℚ)
  have hq_deg : q.natDegree = 2 := by
    rw [show q = Polynomial.X ^ 2 - Polynomial.C (-(b : ℚ)) by simp [q, sub_eq_add_neg]]
    exact Polynomial.natDegree_X_pow_sub_C (-(b : ℚ))
  have hf_deg : f.natDegree = 4 := quarticPoly_natDegree (b ^ 2)
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp_deg
  have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq_deg
  have hu : AdjoinRoot.mk f p ≠ 0 := fun h ↦ by
    have := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hp_ne; omega
  have hv : AdjoinRoot.mk f q ≠ 0 := fun h ↦ by
    have := Polynomial.natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hq_ne; omega
  have huv : e.symm (AdjoinRoot.mk f p) * e.symm (AdjoinRoot.mk f q) = 0 := by
    rw [← map_mul, ← map_mul, ← hf_eq, AdjoinRoot.mk_self, map_zero]
  rcases mul_eq_zero.mp huv with h | h <;> [exact hu (by simpa using congrArg e h);
    exact hv (by simpa using congrArg e h)]

private lemma isTripleNorm_neg_of_ringEquiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (_hT₁ : IsTripleNorm a₁ b₁ c₁) (hT₂ : IsTripleNorm a₂ b₂ c₂)
    [Fact (Irreducible (quarticPoly (tripleValue a₁ b₁ c₁)))]
    (e : PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
      PureQuarticField (-tripleValue a₂ b₂ c₂)) :
    IsTripleNorm (-a₂) b₂ c₂ := by
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with
    ⟨hsa, hsb, hsc, hab, hbc, hca, hb, hc, ha0, ha1c1, _⟩
  rw [isTripleNorm_iff]
  refine ⟨squarefree_neg_int hsa, hsb, hsc, hab.neg_left, hbc, hca.neg_right, hb, hc,
    neg_ne_zero.mpr ha0, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have ha₂ : a₂ = -1 := by omega
    have hm_sq : -tripleValue a₂ b₂ c₂ = b₂ ^ 2 := by rw [tripleValue_def, ha₂, h2]; ring
    rw [hm_sq] at e; exact not_ringEquiv_neg_sq_of_field e
  · rw [tripleValue_def]; intro hneg4
    have hm4_pos : a₂ * b₂ ^ 2 * c₂ ^ 3 = 4 := by linarith
    have hc₂1 : c₂ = 1 := by
      by_contra h
      have hc2 : 2 ≤ c₂ := by omega
      have hc8 : 8 ≤ c₂ ^ 3 := by
        have _hcube : c₂ ^ 3 = c₂ * (c₂ * c₂) := by ring
        nlinarith [show 4 ≤ c₂ * c₂ by nlinarith]
      have hbc8 : 8 ≤ b₂ ^ 2 * c₂ ^ 3 := by nlinarith [show 1 ≤ b₂ ^ 2 by nlinarith]
      rcases le_or_gt a₂ 0 with ha | ha <;> nlinarith
    rw [hc₂1, one_pow, mul_one] at hm4_pos
    have hb2_le : b₂ ≤ 2 := by
      by_contra h
      have _hb3 : 3 ≤ b₂ := by omega
      have hb9 : 9 ≤ b₂ ^ 2 := by nlinarith
      rcases le_or_gt a₂ 0 with ha | ha <;> nlinarith
    rcases (by omega : b₂ = 1 ∨ b₂ = 2) with rfl | rfl
    · exact not_four_dvd_of_sf hsa (by rw [show a₂ = 4 by linarith])
    · exact ha1c1 ⟨by linarith, hc₂1⟩

private lemma mod4_eq_two_of_isFunakuraNormal_of_even_a {a b c : ℤ}
    (hF : IsFunakuraNormal a b c) (ha : Even a) : tripleValue a b c % 4 = 2 := by
  rcases (isFunakuraNormal_iff a b c).mp hF with ⟨hT, _, hc_odd, _⟩
  rcases (isTripleNorm_iff a b c).mp hT with ⟨hsa, _, _, hab, _, _, _, _, _, _, _⟩
  have h4a := not_four_dvd_of_sf hsa
  have hb_odd : ¬ (2 : ℤ) ∣ b := fun hb2 ↦ by
    rcases Int.isUnit_iff.mp
      (hab.isUnit_of_dvd' (even_iff_two_dvd.mp ha) hb2) with h | h <;> omega
  have hb1 : b = 2 * (b / 2) + 1 := by omega
  have hc1 : c = 2 * (c / 2) + 1 := by obtain ⟨k, hk⟩ := hc_odd; omega
  have ha2 : a = 4 * (a / 4) + 2 := by obtain ⟨k, hk⟩ := ha; omega
  rw [tripleValue_def, ha2, hb1, hc1]; ring_nf; omega

private lemma swapTriple_neg_fst {a b c : ℤ} :
    swapTriple (-a) b c =
      (-(swapTriple a b c).1, (swapTriple a b c).2.1, (swapTriple a b c).2.2) := by
  rw [swapTriple_def, swapTriple_def, Int.sign_neg, Int.natAbs_neg]; ext <;> simp [neg_mul]

/-- Extension of Theorem 1.3 to arbitrary `IsTripleNorm` triples (not necessarily in Funakura
normal form): two pure quartic fields `K_{m₁}` and `K_{m₂}` have the same shape in
`ShapeSpace 3` if and only if either they are ring-isomorphic, or `2 ∣ a₁ c₁` (so their
Funakura normal representatives satisfy `m' ≡ 2 (mod 4)`) and `K_{m₁} ≃+* K_{-m₂}`. -/
theorem shape_complete_invariant_isoClass {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (hT₁ : IsTripleNorm a₁ b₁ c₁) (hT₂ : IsTripleNorm a₂ b₂ c₂)
    [Fact (Irreducible (quarticPoly (tripleValue a₁ b₁ c₁)))]
    [NumberField (PureQuarticField (tripleValue a₁ b₁ c₁))]
    [Fact (Irreducible (quarticPoly (tripleValue a₂ b₂ c₂)))]
    [NumberField (PureQuarticField (tripleValue a₂ b₂ c₂))] :
    (let hfin₁ : Module.finrank ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) - 1 = 3 := by
        rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
        rw [finrank_pureQuarticField hb.ne' hc.ne']
      let hfin₂ : Module.finrank ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)) - 1 = 3 := by
        rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb, hc, _, _, _⟩
        rw [finrank_pureQuarticField hb.ne' hc.ne']
      (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField (tripleValue a₁ b₁ c₁)) =
        (congrArg ShapeSpace hfin₂) ▸
          NumberField.shape (PureQuarticField (tripleValue a₂ b₂ c₂))) ↔
      ((Even a₁ ∨ Even c₁) ∧
          Nonempty (PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
            PureQuarticField (-tripleValue a₂ b₂ c₂))) ∨
        Nonempty (PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
          PureQuarticField (tripleValue a₂ b₂ c₂)) := by
  dsimp only
  rcases (isTripleNorm_iff a₁ b₁ c₁).mp hT₁ with ⟨_, _, _, _, _, _, hb₁_pos, hc₁_pos, _, _, _⟩
  rcases (isTripleNorm_iff a₂ b₂ c₂).mp hT₂ with ⟨_, _, _, _, _, _, hb₂_pos, hc₂_pos, _, _, _⟩
  have hfin₁ : Module.finrank ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) - 1 = 3 := by
    rw [finrank_pureQuarticField hb₁_pos.ne' hc₁_pos.ne']
  have hfin₂ : Module.finrank ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)) - 1 = 3 := by
    rw [finrank_pureQuarticField hb₂_pos.ne' hc₂_pos.ne']
  obtain ⟨u₁, v₁, w₁, hF₁, ⟨e₁⟩⟩ := exists_isFunakuraNormal_ringEquiv hT₁
  obtain ⟨u₂, v₂, w₂, hF₂, ⟨e₂⟩⟩ := exists_isFunakuraNormal_ringEquiv hT₂
  rcases (isFunakuraNormal_iff u₁ v₁ w₁).mp hF₁ with ⟨hTu₁, _, hw₁_odd, _⟩
  rcases (isFunakuraNormal_iff u₂ v₂ w₂).mp hF₂ with ⟨hTu₂, _, hw₂_odd, _⟩
  have hIrr₁' := fact_irreducible_quarticPoly_of_isTripleNorm hTu₁
  have hIrr₂' := fact_irreducible_quarticPoly_of_isTripleNorm hTu₂
  have hNF₁' := numberField_pureQuarticField (tripleValue u₁ v₁ w₁)
  have hNF₂' := numberField_pureQuarticField (tripleValue u₂ v₂ w₂)
  have hne₁ := normal_ne_zero hF₁; have hne₂ := normal_ne_zero hF₂
  have hfin₁' : Module.finrank ℚ (PureQuarticField (tripleValue u₁ v₁ w₁)) - 1 = 3 := by
    rw [finrank_pureQuarticField hne₁.2.1 hne₁.2.2]
  have hfin₂' : Module.finrank ℚ (PureQuarticField (tripleValue u₂ v₂ w₂)) - 1 = 3 := by
    rw [finrank_pureQuarticField hne₂.2.1 hne₂.2.2]
  have hsh₁ := cast_shape_eq_of_ringEquiv hfin₁ hfin₁' e₁
  have hsh₂ := cast_shape_eq_of_ringEquiv hfin₂ hfin₂' e₂
  have odd_sign : ∀ {x : ℤ}, x ≠ 0 → Odd (Int.sign x) := fun {x} hx ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; exact ⟨-1, by norm_num⟩
    · exact absurd rfl hx
    · rw [Int.sign_eq_one_of_pos hgt]; exact odd_one
  have heven₁_iff : (Even a₁ ∨ Even c₁) ↔ Even u₁ := by
    rcases (pureQuarticField_ringEquiv_iff hT₁ hTu₁).mp ⟨e₁⟩ with h | h
    · rcases Prod.mk.inj h with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      simp [Int.not_even_iff_odd.mpr hw₁_odd]
    · have ha_eq : a₁ = (swapTriple u₁ v₁ w₁).1 := congrArg Prod.fst h
      have hc_eq : c₁ = (swapTriple u₁ v₁ w₁).2.2 := congrArg (fun t ↦ t.2.2) h
      rw [swapTriple_def] at ha_eq hc_eq; dsimp only at ha_eq hc_eq
      have ha_odd : Odd a₁ := ha_eq ▸ (odd_sign hne₁.1).mul hw₁_odd
      rw [hc_eq]; simp [Int.not_even_iff_odd.mpr ha_odd, even_abs]
  constructor
  · intro hsh
    have hsh' := hsh₁.symm.trans (hsh.trans hsh₂)
    rcases (shape_pureQuarticField_eq_iff hF₁ hF₂).mp hsh' with
        ⟨hm_neg, hm₁_mod, hm₂_mod⟩ | hm_eq
    · left
      have hTu₂' := isTripleNorm_neg_of_mod4_eq_two hTu₂ hm₂_mod
      have hm_eq' : tripleValue u₁ v₁ w₁ = tripleValue (-u₂) v₂ w₂ := by
        rw [hm_neg, tripleValue_def, tripleValue_def]; ring
      have htri := tripleValue_inj_of_isTripleNorm hTu₁ hTu₂' hm_eq'
      rcases Prod.mk.inj htri with ⟨hu₁_neg, hbc⟩; rcases Prod.mk.inj hbc with ⟨hv₁_eq, hw₁_eq⟩
      have hu₁_even : Even u₁ := by
        by_contra hu₁_odd; rw [Int.not_even_iff_odd] at hu₁_odd
        rw [tripleValue_def] at hm₁_mod
        rcases Int.emod_two_eq_zero_or_one v₁ with hv0 | hv1
        · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hv0; ring_nf at hm₁_mod; omega
        · obtain ⟨ku, hku⟩ := hu₁_odd
          obtain ⟨kv, hkv⟩ : ∃ kv, v₁ = 2 * kv + 1 := ⟨v₁ / 2, by omega⟩
          obtain ⟨kw, hkw⟩ := hw₁_odd; rw [hku, hkv, hkw] at hm₁_mod; ring_nf at hm₁_mod; omega
      refine ⟨heven₁_iff.mpr hu₁_even, ?_⟩
      have he_neg : Nonempty (PureQuarticField (tripleValue (-u₂) v₂ w₂) ≃+*
          PureQuarticField (tripleValue (-a₂) b₂ c₂)) := by
        rcases (pureQuarticField_ringEquiv_iff hT₂ hTu₂).mp ⟨e₂⟩ with h | h
        · rcases Prod.mk.inj h with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
          exact ⟨RingEquiv.refl _⟩
        · have hsw : (-a₂, b₂, c₂) = swapTriple (-u₂) v₂ w₂ := by
            rw [swapTriple_neg_fst]
            exact Prod.ext (congrArg Neg.neg (congrArg Prod.fst h))
              (Prod.ext (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h))
          have h1' : -a₂ = (swapTriple (-u₂) v₂ w₂).1 := congrArg Prod.fst hsw
          have h2' : b₂ = (swapTriple (-u₂) v₂ w₂).2.1 := congrArg (fun t ↦ t.2.1) hsw
          have h3' : c₂ = (swapTriple (-u₂) v₂ w₂).2.2 := congrArg (fun t ↦ t.2.2) hsw
          rw [h1', h2', h3']
          exact ⟨pureQuarticField_ringEquiv_swap hTu₂'⟩
      obtain ⟨e_neg⟩ := he_neg
      have e_fin : PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
          PureQuarticField (-tripleValue a₂ b₂ c₂) :=
        ((e₁.trans ((by rw [hu₁_neg, hv₁_eq, hw₁_eq] :
            tripleValue u₁ v₁ w₁ = tripleValue (-u₂) v₂ w₂) ▸
            RingEquiv.refl _)).trans e_neg).trans
          ((show tripleValue (-a₂) b₂ c₂ = -tripleValue a₂ b₂ c₂ by
            rw [tripleValue_def, tripleValue_def]; ring) ▸ RingEquiv.refl _)
      exact ⟨e_fin⟩
    · right
      have htri := tripleValue_inj_of_isTripleNorm hTu₁ hTu₂ hm_eq
      rcases Prod.mk.inj htri with ⟨hu1, hbc⟩; rcases Prod.mk.inj hbc with ⟨hv1, hw1⟩
      exact ⟨(e₁.trans ((by rw [hu1, hv1, hw1] :
        tripleValue u₁ v₁ w₁ = tripleValue u₂ v₂ w₂) ▸ RingEquiv.refl _)).trans e₂.symm⟩
  · rintro (⟨heven₁, ⟨e_neg⟩⟩ | h_iso)
    · have hu₁_even : Even u₁ := heven₁_iff.mp heven₁
      have hm₁_mod := mod4_eq_two_of_isFunakuraNormal_of_even_a hF₁ hu₁_even
      have hT₂_neg := isTripleNorm_neg_of_ringEquiv hT₁ hT₂ e_neg
      have e_neg' : PureQuarticField (tripleValue a₁ b₁ c₁) ≃+*
          PureQuarticField (tripleValue (-a₂) b₂ c₂) :=
        e_neg.trans ((show -tripleValue a₂ b₂ c₂ = tripleValue (-a₂) b₂ c₂ by
          rw [tripleValue_def, tripleValue_def]; ring) ▸ RingEquiv.refl _)
      obtain ⟨hTu₂_neg, ⟨e_u⟩⟩ : IsTripleNorm (-u₂) v₂ w₂ ∧
          Nonempty (PureQuarticField (tripleValue u₁ v₁ w₁) ≃+*
            PureQuarticField (tripleValue (-u₂) v₂ w₂)) := by
        rcases (pureQuarticField_ringEquiv_iff hT₂ hTu₂).mp ⟨e₂⟩ with h | h
        · rcases Prod.mk.inj h with ⟨rfl, hbc⟩; rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
          exact ⟨hT₂_neg, ⟨e₁.symm.trans e_neg'⟩⟩
        · have hsw_u : (-u₂, v₂, w₂) = swapTriple (-a₂) b₂ c₂ := by
            have hinv := swapTriple_involutive hTu₂
            rw [← congrArg Prod.fst h, ← congrArg (fun t ↦ t.2.1) h,
              ← congrArg (fun t ↦ t.2.2) h] at hinv
            rw [swapTriple_neg_fst, hinv]
          have h1' : -u₂ = (swapTriple (-a₂) b₂ c₂).1 := congrArg Prod.fst hsw_u
          have h2' : v₂ = (swapTriple (-a₂) b₂ c₂).2.1 := congrArg (fun t ↦ t.2.1) hsw_u
          have h3' : w₂ = (swapTriple (-a₂) b₂ c₂).2.2 := congrArg (fun t ↦ t.2.2) hsw_u
          exact ⟨by rw [h1', h2', h3']; exact isTripleNorm_swap hT₂_neg,
            ⟨(e₁.symm.trans e_neg').trans
              (by rw [h1', h2', h3']; exact pureQuarticField_ringEquiv_swap hT₂_neg)⟩⟩
      have hIrr_u2 := fact_irreducible_quarticPoly_of_isTripleNorm hTu₂_neg
      have htri_eq : (u₁, v₁, w₁) = (-u₂, v₂, w₂) := by
        rcases (pureQuarticField_ringEquiv_iff hTu₁ hTu₂_neg).mp ⟨e_u⟩ with h | h
        · exact h
        · exfalso
          have h1 : u₁ = (swapTriple (-u₂) v₂ w₂).1 := congrArg Prod.fst h
          rw [swapTriple_def] at h1; dsimp only at h1
          have hu₁_odd : Odd u₁ := h1 ▸ (odd_sign (neg_ne_zero.mpr hne₂.1)).mul hw₂_odd
          exact (Int.not_odd_iff_even.mpr hu₁_even) hu₁_odd
      have hm_neg' : tripleValue u₁ v₁ w₁ = -tripleValue u₂ v₂ w₂ := by
        rcases Prod.mk.inj htri_eq with ⟨hu1, hbc⟩; rcases Prod.mk.inj hbc with ⟨hv1, hw1⟩
        rw [tripleValue_def, tripleValue_def, hu1, hv1, hw1]; ring
      have hsh' := (shape_pureQuarticField_eq_iff hF₁ hF₂).mpr
        (Or.inl ⟨hm_neg', hm₁_mod, by omega⟩)
      exact hsh₁.trans (hsh'.trans hsh₂.symm)
    · obtain ⟨e⟩ := h_iso; exact cast_shape_eq_of_ringEquiv hfin₁ hfin₂ e

/-! ### 7. Explicit Non-Vacuity Witnesses (`m = ±2`, `m = ±54`, and `m = ±5`) -/

private lemma isFunakuraNormal_witness_of_prime {a : ℤ} (hpa : Nat.Prime a.natAbs) (ha1 : a ≠ 1) :
    IsFunakuraNormal a 1 1 := by
  have hsa : Squarefree a := Int.squarefree_natAbs.mp hpa.prime.squarefree
  have hm4 : tripleValue a 1 1 ≠ -4 := fun h ↦ by
    rw [tripleValue_def] at h
    have : a.natAbs = 4 := by simpa using congrArg Int.natAbs h
    rw [this] at hpa; exact absurd hpa (by decide)
  rw [isFunakuraNormal_iff, isTripleNorm_iff]
  refine ⟨⟨hsa, squarefree_one, squarefree_one, isCoprime_one_right, isCoprime_one_left,
    isCoprime_one_left, zero_lt_one, zero_lt_one, fun h ↦ hpa.ne_zero (Int.natAbs_eq_zero.mpr h),
    fun ⟨h, _⟩ ↦ ha1 h, hm4⟩, ha1, odd_one, fun _ ↦ by simpa using hpa.one_lt.le⟩

private lemma witness_shape_eq {a₁ b₁ c₁ a₂ b₂ c₂ m₁ m₂ : ℤ}
    (hF₁ : IsFunakuraNormal a₁ b₁ c₁) (hF₂ : IsFunakuraNormal a₂ b₂ c₂)
    (hm₁ : tripleValue a₁ b₁ c₁ = m₁) (hm₂ : tripleValue a₂ b₂ c₂ = m₂)
    [Fact (Irreducible (quarticPoly m₁))] [NumberField (PureQuarticField m₁)]
    [Fact (Irreducible (quarticPoly m₂))] [NumberField (PureQuarticField m₂)]
    (hfin₁ : Module.finrank ℚ (PureQuarticField m₁) - 1 = 3)
    (hfin₂ : Module.finrank ℚ (PureQuarticField m₂) - 1 = 3)
    (hcond : (m₁ = -m₂ ∧ m₁ % 4 = 2 ∧ m₂ % 4 = 2) ∨ m₁ = m₂) :
    (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField m₁) =
      (congrArg ShapeSpace hfin₂) ▸ NumberField.shape (PureQuarticField m₂) := by
  have hIrr₁' :=
    fact_irreducible_quarticPoly_of_isTripleNorm ((isFunakuraNormal_iff _ _ _).mp hF₁).1
  have hIrr₂' :=
    fact_irreducible_quarticPoly_of_isTripleNorm ((isFunakuraNormal_iff _ _ _).mp hF₂).1
  have hNF₁' := numberField_pureQuarticField (tripleValue a₁ b₁ c₁)
  have hNF₂' := numberField_pureQuarticField (tripleValue a₂ b₂ c₂)
  have hne₁ := normal_ne_zero hF₁; have hne₂ := normal_ne_zero hF₂
  have hfin₁' : Module.finrank ℚ (PureQuarticField (tripleValue a₁ b₁ c₁)) - 1 = 3 := by
    rw [finrank_pureQuarticField hne₁.2.1 hne₁.2.2]
  have hfin₂' : Module.finrank ℚ (PureQuarticField (tripleValue a₂ b₂ c₂)) - 1 = 3 := by
    rw [finrank_pureQuarticField hne₂.2.1 hne₂.2.2]
  have h1 := cast_shape_eq_of_ringEquiv hfin₁ hfin₁' (hm₁.symm ▸ RingEquiv.refl _)
  have h2 := cast_shape_eq_of_ringEquiv hfin₂ hfin₂' (hm₂.symm ▸ RingEquiv.refl _)
  exact h1.trans (((shape_pureQuarticField_eq_iff hF₁ hF₂).mpr
    (by rw [hm₁, hm₂]; exact hcond)).trans h2.symm)

/-- Non-vacuity witness (`m₁ = 2`, `m₂ = -2`): `K_2` and `K_{-2}` are genuine Funakura-normal
pure quartic fields with `2 ≡ -2 ≡ 2 (mod 4)` that have equal lattice shape in `ShapeSpace 3`
yet are non-isomorphic (`¬ Nonempty (PureQuarticField 2 ≃+* PureQuarticField (-2))`). -/
theorem shape_complete_invariant_witness_two :
    IsFunakuraNormal 2 1 1 ∧ IsFunakuraNormal (-2) 1 1 ∧
      tripleValue 2 1 1 = 2 ∧ tripleValue (-2) 1 1 = -2 ∧
      Irreducible (quarticPoly 2) ∧ Irreducible (quarticPoly (-2)) ∧
      (∀ [Fact (Irreducible (quarticPoly 2))] [NumberField (PureQuarticField 2)]
        [Fact (Irreducible (quarticPoly (-2)))] [NumberField (PureQuarticField (-2))],
        let hfin₁ : Module.finrank ℚ (PureQuarticField 2) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic 2).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        let hfin₂ : Module.finrank ℚ (PureQuarticField (-2)) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic (-2)).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField 2) =
          (congrArg ShapeSpace hfin₂) ▸ NumberField.shape (PureQuarticField (-2))) ∧
      ¬ Nonempty (PureQuarticField 2 ≃+* PureQuarticField (-2)) := by
  have hF₁ := isFunakuraNormal_witness_of_prime (a := 2) (by decide) (by decide)
  have hF₂ := isFunakuraNormal_witness_of_prime (a := -2) (by decide) (by decide)
  have hm₁ : tripleValue 2 1 1 = 2 := by rw [tripleValue_def]; norm_num
  have hm₂ : tripleValue (-2) 1 1 = -2 := by rw [tripleValue_def]; norm_num
  refine ⟨hF₁, hF₂, hm₁, hm₂,
    hm₁ ▸
      (fact_irreducible_quarticPoly_of_isTripleNorm ((isFunakuraNormal_iff 2 1 1).mp hF₁).1).out,
    hm₂ ▸ (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff (-2) 1 1).mp hF₂).1).out,
    (by
      intro _ _ _ _ hfin₁ hfin₂
      exact witness_shape_eq hF₁ hF₂ hm₁ hm₂ hfin₁ hfin₂
        (Or.inl ⟨by decide, by decide, by decide⟩)),
    fun hne ↦ by
      have hne' : Nonempty (PureQuarticField (tripleValue 2 1 1) ≃+*
          PureQuarticField (tripleValue (-2) 1 1)) :=
        (show ∀ {x y : ℤ}, x = 2 → y = -2 →
          Nonempty (PureQuarticField x ≃+* PureQuarticField y) from
          by rintro _ _ rfl rfl; exact hne) hm₁ hm₂
      have : (2 : ℤ) = -2 :=
        congrArg Prod.fst ((isFunakuraNormal_ringEquiv_iff_eq hF₁ hF₂).mp hne')
      omega⟩

/-- Non-vacuity witness (`m₁ = 54`, `m₂ = -54`): `(2, 1, 3)` and `(-2, 1, 3)` are genuine
Type II Funakura-normal triples with `|a| < c` (`2 < 3`) and `54 ≡ -54 ≡ 2 (mod 4)` whose
pure quartic fields `K_{54}` and `K_{-54}` have equal shape yet are non-isomorphic. -/
theorem shape_complete_invariant_witness_fiftyFour :
    IsFunakuraNormal 2 1 3 ∧ IsFunakuraNormal (-2) 1 3 ∧
      tripleValue 2 1 3 = 54 ∧ tripleValue (-2) 1 3 = -54 ∧
      Irreducible (quarticPoly 54) ∧ Irreducible (quarticPoly (-54)) ∧
      (∀ [Fact (Irreducible (quarticPoly 54))] [NumberField (PureQuarticField 54)]
        [Fact (Irreducible (quarticPoly (-54)))] [NumberField (PureQuarticField (-54))],
        let hfin₁ : Module.finrank ℚ (PureQuarticField 54) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic 54).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        let hfin₂ : Module.finrank ℚ (PureQuarticField (-54)) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic (-54)).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField 54) =
          (congrArg ShapeSpace hfin₂) ▸ NumberField.shape (PureQuarticField (-54))) ∧
      ¬ Nonempty (PureQuarticField 54 ≃+* PureQuarticField (-54)) := by
  have hs2 : Squarefree (2 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_two.prime.squarefree
  have hs3 : Squarefree (3 : ℤ) := Int.squarefree_natAbs.mp Nat.prime_three.prime.squarefree
  have hcop32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hF₁ : IsFunakuraNormal 2 1 3 := by
    rw [isFunakuraNormal_iff, isTripleNorm_iff]
    refine ⟨⟨hs2, squarefree_one, hs3, isCoprime_one_right, isCoprime_one_left, hcop32,
      zero_lt_one, by decide, by decide, by decide, by rw [tripleValue_def]; norm_num⟩,
      by decide, ⟨1, by norm_num⟩, fun h ↦ absurd h (by decide)⟩
  have hF₂ : IsFunakuraNormal (-2) 1 3 := by
    rw [isFunakuraNormal_iff, isTripleNorm_iff]
    refine ⟨⟨squarefree_neg_int hs2, squarefree_one, hs3, isCoprime_one_right,
      isCoprime_one_left, hcop32.neg_right, zero_lt_one, by decide, by decide, by decide,
      by rw [tripleValue_def]; norm_num⟩, by decide, ⟨1, by norm_num⟩, fun h ↦ absurd h (by decide)⟩
  have hm₁ : tripleValue 2 1 3 = 54 := by rw [tripleValue_def]; norm_num
  have hm₂ : tripleValue (-2) 1 3 = -54 := by rw [tripleValue_def]; norm_num
  refine ⟨hF₁, hF₂, hm₁, hm₂,
    hm₁ ▸
      (fact_irreducible_quarticPoly_of_isTripleNorm ((isFunakuraNormal_iff 2 1 3).mp hF₁).1).out,
    hm₂ ▸ (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff (-2) 1 3).mp hF₂).1).out,
    (by
      intro _ _ _ _ hfin₁ hfin₂
      exact witness_shape_eq hF₁ hF₂ hm₁ hm₂ hfin₁ hfin₂
        (Or.inl ⟨by decide, by decide, by decide⟩)),
    fun hne ↦ by
      rw [← hm₂, ← hm₁] at hne
      have : (2 : ℤ) = -2 :=
        congrArg Prod.fst ((isFunakuraNormal_ringEquiv_iff_eq hF₁ hF₂).mp hne)
      omega⟩

/-- Non-vacuity witness (`m₁ = 5`, `m₂ = 5` and `5` vs `-5`): `(5, 1, 1)` is a Type III
Funakura-normal triple (`5 ≢ 2 (mod 4)`), so `shape_complete_invariant` yields the `m₁ = m₂`
branch when `m₁ = m₂ = 5`, whereas `NumberField.shape (PureQuarticField 5) ≠
NumberField.shape (PureQuarticField (-5))`. -/
theorem shape_complete_invariant_witness_five :
    IsFunakuraNormal 5 1 1 ∧ IsFunakuraNormal (-5) 1 1 ∧
      tripleValue 5 1 1 = 5 ∧ tripleValue (-5) 1 1 = -5 ∧
      quarticTypeOf 5 = .III ∧ quarticTypeOf (-5) = .II ∧
      Irreducible (quarticPoly 5) ∧ Irreducible (quarticPoly (-5)) ∧
      (∀ [Fact (Irreducible (quarticPoly 5))] [NumberField (PureQuarticField 5)],
        let hfin : Module.finrank ℚ (PureQuarticField 5) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic 5).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        Xor
          (tripleValue 5 1 1 = -tripleValue 5 1 1 ∧
            tripleValue 5 1 1 % 4 = 2 ∧ tripleValue 5 1 1 % 4 = 2)
          (tripleValue 5 1 1 = tripleValue 5 1 1) ∧
        (congrArg ShapeSpace hfin) ▸ NumberField.shape (PureQuarticField 5) =
          (congrArg ShapeSpace hfin) ▸ NumberField.shape (PureQuarticField 5)) ∧
      (∀ [Fact (Irreducible (quarticPoly 5))] [NumberField (PureQuarticField 5)]
        [Fact (Irreducible (quarticPoly (-5)))] [NumberField (PureQuarticField (-5))],
        let hfin₁ : Module.finrank ℚ (PureQuarticField 5) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic 5).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        let hfin₂ : Module.finrank ℚ (PureQuarticField (-5)) - 1 = 3 := by
          rw [(AdjoinRoot.powerBasis (quarticPoly_monic (-5)).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, quarticPoly_natDegree]
        (congrArg ShapeSpace hfin₁) ▸ NumberField.shape (PureQuarticField 5) ≠
          (congrArg ShapeSpace hfin₂) ▸ NumberField.shape (PureQuarticField (-5))) := by
  have hF₁ := isFunakuraNormal_witness_of_prime (a := 5) (by decide) (by decide)
  have hF₂ := isFunakuraNormal_witness_of_prime (a := -5) (by decide) (by decide)
  have hm₁ : tripleValue 5 1 1 = 5 := by rw [tripleValue_def]; norm_num
  have hm₂ : tripleValue (-5) 1 1 = -5 := by rw [tripleValue_def]; norm_num
  refine ⟨hF₁, hF₂, hm₁, hm₂, by rw [quarticTypeOf_def]; norm_num,
    by rw [quarticTypeOf_def]; norm_num,
    hm₁ ▸
      (fact_irreducible_quarticPoly_of_isTripleNorm ((isFunakuraNormal_iff 5 1 1).mp hF₁).1).out,
    hm₂ ▸ (fact_irreducible_quarticPoly_of_isTripleNorm
      ((isFunakuraNormal_iff (-5) 1 1).mp hF₂).1).out,
    (by intro _ _; exact ⟨Or.inr ⟨rfl, fun ⟨hm_neg, _, _⟩ ↦ by rw [hm₁] at hm_neg; omega⟩, rfl⟩),
    (by
      intro _ _ _ _ hfin₁ hfin₂ hsh
      have hIrr₁' := fact_irreducible_quarticPoly_of_isTripleNorm
        ((isFunakuraNormal_iff 5 1 1).mp hF₁).1
      have hIrr₂' := fact_irreducible_quarticPoly_of_isTripleNorm
        ((isFunakuraNormal_iff (-5) 1 1).mp hF₂).1
      have hNF₁' := numberField_pureQuarticField (tripleValue 5 1 1)
      have hNF₂' := numberField_pureQuarticField (tripleValue (-5) 1 1)
      have hne₁ := normal_ne_zero hF₁; have hne₂ := normal_ne_zero hF₂
      have hfin₁' : Module.finrank ℚ (PureQuarticField (tripleValue 5 1 1)) - 1 = 3 := by
        rw [finrank_pureQuarticField hne₁.2.1 hne₁.2.2]
      have hfin₂' : Module.finrank ℚ (PureQuarticField (tripleValue (-5) 1 1)) - 1 = 3 := by
        rw [finrank_pureQuarticField hne₂.2.1 hne₂.2.2]
      have h1 := cast_shape_eq_of_ringEquiv hfin₁ hfin₁'
        ((fun {x y : ℤ} (h : x = y) ↦
          (h ▸ RingEquiv.refl _ : PureQuarticField x ≃+* PureQuarticField y)) hm₁.symm)
      have h2 := cast_shape_eq_of_ringEquiv hfin₂ hfin₂'
        ((fun {x y : ℤ} (h : x = y) ↦
          (h ▸ RingEquiv.refl _ : PureQuarticField x ≃+* PureQuarticField y)) hm₂.symm)
      rcases (shape_pureQuarticField_eq_iff hF₁ hF₂).mp (h1.symm.trans (hsh.trans h2)) with
        ⟨_, hm1, _⟩ | hm_eq
      · rw [hm₁] at hm1; omega
      · rw [hm₁, hm₂] at hm_eq; omega)⟩

end Papers.arxiv_2506_23766
