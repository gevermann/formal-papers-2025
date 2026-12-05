module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_09357.IdealDefs
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unrepaired Section 2.1 Approximate Ideal Statements

This module constructs explicit counterexamples on concrete commutative rings (`ℤ`, `ZMod n`, and
finite products thereof) illustrating statement discrepancies in Section 2.1 of Maram Almahariq,
*"On approximately ideals: primary and 1-absorbing ideals in descriptive relator spaces"*
(`arXiv:2507.09357v1`), when additional closure or compatibility hypotheses on the probe map `Φ`
and carrier subset `R` are omitted. Every example satisfies `IsApproxUnitalCommRing` together with
the relevant groupoid hypotheses on `(ofFeature Φ).closure R`.

## Main declarations

* `Papers.arxiv_2507_09357.exists_isApproxPrimaryIdeal_not_isApproxPrimeIdeal`: an approximate
  primary ideal of an approximate unital commutative ring need not be an approximate prime ideal.
* `Papers.arxiv_2507_09357.exists_isApproxProperPrimaryIdeal_upperApprox_not_addClosed`: a proper
  approximate primary ideal whose upper approximation is not additively closed, so the relation
  `x - y ∈ (ofFeature Φ).closure W` fails transitivity.
* `Papers.arxiv_2507_09357.exists_isApproxProperPrimeIdeal_sub_self_not_mem`: a proper approximate
  prime ideal not containing `0`, so the relation `x - y ∈ W` fails reflexivity on `R`.
* `Papers.arxiv_2507_09357.not_isApproxIdeal_approxRadical_counterexample`: an approximate ideal
  `W` whose radical `approxRadical R W` fails approximate additive closure when
  `(ofFeature Φ).closure W ∩ R ⊆ W` fails, even with `Φ : ℤ →+* ZMod 8` and `R = Set.univ`.
* `Papers.arxiv_2507_09357.not_isApproxIdeal_approxRadical_of_not_mulClosed_counterexample`: an
  approximate ideal `W` satisfying `(ofFeature Φ).closure W ∩ R ⊆ W` under `RingHom.fst` whose
  radical `approxRadical R W` fails approximate multiplicative closure when `R` is not
  multiplicatively closed.
* `Papers.arxiv_2507_09357.not_isApproxPrimeIdeal_approxRadical_counterexample`: an approximate
  primary and `1`-absorbing primary ideal `W` whose radical `approxRadical R W` is an approximate
  ideal but not an approximate prime ideal.
* `Papers.arxiv_2507_09357.approxRadical_ne_self_of_isApproxPrimeIdeal_counterexample`: an
  approximate prime ideal `W` strictly contained in its radical `approxRadical R W`.
* `Papers.arxiv_2507_09357.approxRadical_inter_ne_inter_approxRadical_counterexample`: two
  approximate ideals `W₁` and `W₂` whose intersection `W₁ ∩ W₂` is an approximate ideal with
  `approxRadical R (W₁ ∩ W₂) ≠ approxRadical R W₁ ∩ approxRadical R W₂`.

## Source correspondence

* Section 2.1, remark preceding Theorem 1 (non-implication from primary to prime):
  `exists_isApproxPrimaryIdeal_not_isApproxPrimeIdeal`.
* Section 2.1, Theorem 2 and Section 2.2, Proposition 3(1) (quotient construction hypotheses):
  `exists_isApproxProperPrimaryIdeal_upperApprox_not_addClosed`,
  `exists_isApproxProperPrimeIdeal_sub_self_not_mem`.
* Section 2.1, Theorem 3 (approximate ideal structure of `r(W)`):
  `not_isApproxIdeal_approxRadical_counterexample`,
  `not_isApproxIdeal_approxRadical_of_not_mulClosed_counterexample`.
* Section 2.1, Proposition 1 (`\label{smallest}`, primality half) and Section 2.3, Theorem 7:
  `not_isApproxPrimeIdeal_approxRadical_counterexample`.
* Section 2.1, Proposition 1 (`\label{smallest}`, minimality half) and Corollary 1:
  `approxRadical_ne_self_of_isApproxPrimeIdeal_counterexample`.
* Section 2.1, Lemma 1 (radical of a finite intersection):
  `approxRadical_inter_ne_inter_approxRadical_counterexample`.

## Formalization Notes

In `arXiv:2507.09357v1`, several proofs in Section 2.1 apply exact classical ring identities
across `(ofFeature Φ).closure` or across subsets `R` and `W` that are only approximately closed:

* **Theorem 2 and Proposition 3(1)**: Forming a quotient ring modulo `W` or
  `(ofFeature Φ).closure W` requires an equivalence relation congruent with ring operations; for an
  arbitrary probe `Φ`, `x - y ∈ (ofFeature Φ).closure W` need not be transitive and `x - y ∈ W`
  need not be reflexive when `0 ∉ W`.
* **Theorem 3**: Expanding `(s + k) ^ (n + m)` does not place `s + k` inside
  `(ofFeature Φ).closure (approxRadical R W)` when `(ofFeature Φ).closure W ∩ R ⊆ W` fails (even for
  `Φ : ℤ →+* ZMod 8` and `R = Set.univ`), and `r * s ∈ (ofFeature Φ).closure (approxRadical R W)`
  can fail even when `Φ` is a `RingHom` and `(ofFeature Φ).closure W ∩ R ⊆ W` holds if `R` is not
  multiplicatively closed.
* **Proposition 1 and Theorem 7**: For a general probe map `Φ`, membership
  `s * k ∈ Φ^*(r(W))` means `Φ(s * k) = Φ(u)` for some `u ∈ r(W)` and does not imply
  `(s * k) ^ n ∈ Φ^* W`, so `approxRadical R W` need not be an approximate prime ideal even when `W`
  is both approximate primary and approximate `1`-absorbing primary.
* **Proposition 1 (minimality) and Corollary 1**: Approximate primality tests `a * b ∈ Φ^* W` only
  for `a, b ∈ R`; when `R` is not multiplicatively closed (`posPow s (k - 1) ∉ R`), `posPow s k ∈ W`
  does not descend to `s ∈ W`.
* **Lemma 1**: Taking `m = max(m₁, …, mₙ)` requires `s ^ mᵢ ∈ Wᵢ` to persist to higher powers
  `s ^ m ∈ Wᵢ`, which fails when `Wᵢ` is only approximately closed under multiplication by `R`.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity
open scoped Papers.arxiv_2507_09357

/-! ### Private Structural Helpers -/

private lemma upperApprox_eq_univ_of_surj {X Y : Type*} {Φ : X → Y} {R : Set X}
    (hsurj : ∀ y : Y, ∃ r ∈ R, Φ r = y) : (ofFeature Φ).closure R = Set.univ := by
  ext x
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_univ, iff_true]
  exact hsurj (Φ x)

private lemma upperApprox_eq_of_const_image {X Y : Type*} {Φ : X → Y} {W : Set X} {y₀ : Y}
    (h0 : ∃ w₀ ∈ W, Φ w₀ = y₀) (hconst : ∀ ⦃w⦄, w ∈ W → Φ w = y₀) :
    (ofFeature Φ).closure W = {x : X | Φ x = y₀} := by
  ext x
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, hw, hwx⟩
    rw [← hwx, hconst hw]
  · rcases h0 with ⟨w₀, hw₀, hw₀y⟩
    exact ⟨w₀, hw₀, hw₀y.trans hx.symm⟩

private lemma upperApprox_eq_setOf_of_iff {X Y : Type*} {Φ : X → Y} {W : Set X} (y₀ : Y)
    {P : X → Prop} (h0 : ∃ w₀ ∈ W, Φ w₀ = y₀) (hconst : ∀ ⦃w⦄, w ∈ W → Φ w = y₀)
    (hiff : ∀ x, Φ x = y₀ ↔ P x) : (ofFeature Φ).closure W = {x : X | P x} := by
  rw [upperApprox_eq_of_const_image h0 hconst]
  ext x; exact hiff x

private lemma unitalCommRing_and_groupoids_of_upperApprox_univ {X Y : Type*} [CommRing X]
    {Φ : X → Y} {R : Set X} (hR_univ : (ofFeature Φ).closure R = Set.univ)
    (hneg : ∀ ⦃a⦄, a ∈ R → -a ∈ R) :
    IsApproxUnitalCommRing Φ R ∧
      IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) := by
  refine ⟨IsApproxUnitalCommRing.of_commRing (by simp [hR_univ]) (by simp [hR_univ])
    (fun _ _ _ _ ↦ by simp [hR_univ]) hneg (fun _ _ _ _ ↦ by simp [hR_univ]), ?_, ?_⟩
  · rw [isApproxAddGroupoid_closure_ofFeature_iff, hR_univ]; exact fun _ _ _ _ ↦ trivial
  · rw [isApproxMulGroupoid_closure_ofFeature_iff, hR_univ]; exact fun _ _ _ _ ↦ trivial

private lemma sq_eq_zero_of_mul_eq_zero_zmod4 :
    ∀ x y : ZMod 4, x ≠ 0 → x * y = 0 → y ^ 2 = 0 := by decide

private lemma isApproxIdeal_zero_pair_zmod8 {m : ℤ} (hm : (8 : ℤ) ∣ m) :
    IsApproxIdeal (Int.castRingHom (ZMod 8)) Set.univ ({0, m, -m} : Set ℤ) := by
  have hm_cast : ((m : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 8).mpr hm
  have hconst : ∀ ⦃w : ℤ⦄, w ∈ ({0, m, -m} : Set ℤ) → (Int.castRingHom (ZMod 8)) w = 0 := by
    rintro w (rfl | rfl | rfl)
    · simp
    · simpa using hm_cast
    · simp [hm_cast]
  have hupper :
      (ofFeature (Int.castRingHom (ZMod 8))).closure ({0, m, -m} : Set ℤ) =
        {x : ℤ | (Int.castRingHom (ZMod 8)) x = 0} :=
    upperApprox_eq_of_const_image ⟨0, by simp, by simp⟩ hconst
  rw [isApproxIdeal_iff]
  refine ⟨Set.subset_univ _, ⟨0, by simp⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [hupper, Set.mem_ofPred_eq, map_add, hconst ha, hconst hb, add_zero]
  · rintro a (rfl | rfl | rfl) <;> simp
  · intro r a _ ha
    rw [hupper, Set.mem_ofPred_eq, map_mul, hconst ha, mul_zero]

/-! ### 1. Non-Implication from Approximate Primary to Approximate Prime -/

/-- There exist a probe map `Φ : ZMod 4 × ZMod 2 → ZMod 4`, an approximate unital commutative ring
`R`, and an approximate primary ideal `W` of `R` such that `W` is not an approximate prime ideal of
`R`. -/
theorem exists_isApproxPrimaryIdeal_not_isApproxPrimeIdeal :
    ∃ (Φ : ZMod 4 × ZMod 2 → ZMod 4) (R W : Set (ZMod 4 × ZMod 2)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxPrimaryIdeal Φ R W ∧
        ¬ IsApproxPrimeIdeal Φ R W := by
  let Φ : ZMod 4 × ZMod 2 → ZMod 4 := Prod.fst
  let R : Set (ZMod 4 × ZMod 2) := Set.univ ×ˢ {(1 : ZMod 2)}
  let W : Set (ZMod 4 × ZMod 2) := {((0 : ZMod 4), (1 : ZMod 2))}
  have hR_univ : (ofFeature Φ).closure R = Set.univ :=
    upperApprox_eq_univ_of_surj fun y ↦ ⟨(y, 1), ⟨trivial, rfl⟩, rfl⟩
  have hnegR : ∀ ⦃a : ZMod 4 × ZMod 2⦄, a ∈ R → -a ∈ R := by
    rintro ⟨a₁, a₂⟩ ⟨-, ha₂⟩
    have ha₂' : a₂ = 1 := ha₂; subst ha₂'
    exact ⟨trivial, by change -(1 : ZMod 2) = 1; decide⟩
  have hRing : IsApproxUnitalCommRing Φ R :=
    (unitalCommRing_and_groupoids_of_upperApprox_univ hR_univ hnegR).1
  have hW_upper : (ofFeature Φ).closure W = {x : ZMod 4 × ZMod 2 | x.1 = 0} :=
    upperApprox_eq_of_const_image ⟨(0, 1), rfl, rfl⟩ (by rintro _ rfl; rfl)
  have hIdeal : IsApproxIdeal Φ R W := by
    rw [isApproxIdeal_iff]
    refine ⟨by rintro _ rfl; exact ⟨trivial, rfl⟩, ⟨(0, 1), rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper]; decide
    · rintro _ rfl; change (-(0 : ZMod 4), -(1 : ZMod 2)) = (0, 1); decide
    · rintro ⟨_, _⟩ _ _ rfl; rw [hW_upper]; simp
  have hPrim : IsApproxPrimaryIdeal Φ R W := by
    refine isApproxPrimaryIdeal_iff.mpr ⟨hIdeal, fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨_, ha₂⟩ ⟨_, hb₂⟩ hab ↦ ?_⟩
    have ha₂' : a₂ = 1 := ha₂; have hb₂' : b₂ = 1 := hb₂; subst ha₂' hb₂'
    rw [hW_upper] at hab; change a₁ * b₁ = 0 at hab
    by_cases ha₁ : a₁ = 0
    · subst ha₁; exact Or.inl rfl
    · refine Or.inr ⟨2, ?_⟩
      rw [posPow_prod, posPow_eq_pow, posPow_eq_pow]
      have hb₁_sq : b₁ ^ 2 = 0 := sq_eq_zero_of_mul_eq_zero_zmod4 a₁ b₁ ha₁ hab
      change (b₁ ^ 2, (1 : ZMod 2) ^ 2) = (0, 1); rw [hb₁_sq]; decide
  have hNotPrime : ¬ IsApproxPrimeIdeal Φ R W := by
    rw [isApproxPrimeIdeal_iff]
    rintro ⟨-, hprime⟩
    have hprod : ((2 : ZMod 4), (1 : ZMod 2)) * (2, 1) ∈ (ofFeature Φ).closure W := by
      rw [hW_upper]; decide
    rcases hprime (a := (2, 1)) (b := (2, 1)) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ hprod with h | h <;>
      (change ((2 : ZMod 4), (1 : ZMod 2)) = (0, 1) at h; revert h; decide)
  exact ⟨Φ, R, W, hRing, hPrim, hNotPrime⟩

/-! ### 2. Coset Relation Failures Without Probe Homomorphism or Zero Membership -/

private def nonTransitiveCosetProbe (x : ℤ) : Fin 3 :=
  if 4 ∣ x ∨ x = 3 then 0 else if x = 2 ∨ x = 1 then 1 else 2

/-- There exist a probe map `Φ : ℤ → Fin 3`, an approximate unital commutative ring `R`, and a
proper approximate primary ideal `W` of `R` such that `(ofFeature Φ).closure R` forms approximate
additive and multiplicative groupoids, yet `(ofFeature Φ).closure W` is not an approximate additive
groupoid and the coset relation `x - y ∈ (ofFeature Φ).closure W` fails transitivity at `6`, `3`,
and `0`. -/
theorem exists_isApproxProperPrimaryIdeal_upperApprox_not_addClosed :
    ∃ (Φ : ℤ → Fin 3) (R W : Set ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxProperIdeal Φ R W ∧
        IsApproxPrimaryIdeal Φ R W ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        ¬ IsApproxAddGroupoid Φ ((ofFeature Φ).closure W) ∧
        (6 : ℤ) - 3 ∈ (ofFeature Φ).closure W ∧
        (3 : ℤ) - 0 ∈ (ofFeature Φ).closure W ∧
        (6 : ℤ) - 0 ∉ (ofFeature Φ).closure W := by
  let R : Set ℤ := {x : ℤ | 2 ∣ x}
  let W : Set ℤ := {x : ℤ | 4 ∣ x}
  have hR_univ : (ofFeature nonTransitiveCosetProbe).closure R = Set.univ := by
    have hy3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    refine upperApprox_eq_univ_of_surj fun y ↦ ?_
    rcases hy3 y with rfl | rfl | rfl
    · exact ⟨0, dvd_zero 2, by decide⟩
    · exact ⟨2, dvd_refl 2, by decide⟩
    · exact ⟨-2, ⟨-1, rfl⟩, by decide⟩
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_upperApprox_univ hR_univ (fun a ha ↦ dvd_neg.mpr ha)
  have hW_upper : (ofFeature nonTransitiveCosetProbe).closure W = {x : ℤ | 4 ∣ x ∨ x = 3} := by
    refine upperApprox_eq_setOf_of_iff 0 ⟨0, dvd_zero 4, by decide⟩
      (fun w hw ↦ by change 4 ∣ w at hw; simp [nonTransitiveCosetProbe, hw]) fun x ↦ ?_
    simp only [nonTransitiveCosetProbe]
    split_ifs with h₁ <;> [exact iff_of_true rfl h₁; exact iff_of_false (by decide) h₁;
      exact iff_of_false (by decide) h₁]
  have hIdeal : IsApproxIdeal nonTransitiveCosetProbe R W :=
    isApproxIdeal_iff.mpr ⟨fun _ ⟨k, hk⟩ ↦ ⟨2 * k, by omega⟩, ⟨0, dvd_zero 4⟩,
      fun _ _ ha hb ↦ subset_closure_ofFeature _ W (dvd_add ha hb),
      fun _ ha ↦ dvd_neg.mpr ha,
      fun r _ _ ha ↦ subset_closure_ofFeature _ W (dvd_mul_of_dvd_right ha r)⟩
  have hProper : IsApproxProperIdeal nonTransitiveCosetProbe R W := by
    refine isApproxProperIdeal_iff.mpr ⟨hIdeal, fun hEq ↦ ?_⟩
    rcases (hEq ▸ dvd_refl (2 : ℤ) : (2 : ℤ) ∈ W) with ⟨k, hk⟩; omega
  have hPrim : IsApproxPrimaryIdeal nonTransitiveCosetProbe R W := by
    refine isApproxPrimaryIdeal_iff.mpr ⟨hIdeal, fun _ _ _ ⟨k, hk⟩ _ ↦ Or.inr ⟨2, ?_⟩⟩
    rw [posPow_eq_pow, hk]; exact ⟨k ^ 2, by change (2 * k) ^ 2 = 4 * k ^ 2; ring⟩
  have h63 : (6 : ℤ) - 3 ∈ (ofFeature nonTransitiveCosetProbe).closure W := by
    rw [hW_upper]; exact Or.inr (by norm_num)
  have h30 : (3 : ℤ) - 0 ∈ (ofFeature nonTransitiveCosetProbe).closure W := by
    rw [hW_upper]; exact Or.inr (by norm_num)
  have h60 : (6 : ℤ) - 0 ∉ (ofFeature nonTransitiveCosetProbe).closure W := by
    rw [hW_upper]; rintro (⟨k, hk⟩ | hEq) <;> omega
  have hNotAddW : ¬ IsApproxAddGroupoid nonTransitiveCosetProbe
      ((ofFeature nonTransitiveCosetProbe).closure W) := by
    rw [isApproxAddGroupoid_closure_ofFeature_iff]; intro hadd
    have hsum := hadd h63 h30; norm_num at hsum; exact h60 (by simpa using hsum)
  exact ⟨nonTransitiveCosetProbe, R, W, hRing, hProper, hPrim, hAddGrp, hMulGrp,
    hNotAddW, h63, h30, h60⟩

private lemma zmod2Prod_offDiag_setup :
    let Φ : ZMod 2 × ZMod 2 → ZMod 2 := Prod.fst
    let R : Set (ZMod 2 × ZMod 2) := {(0, 1), (1, 0)}
    let W : Set (ZMod 2 × ZMod 2) := {(0, 1)}
    IsApproxUnitalCommRing Φ R ∧
      IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
      IsApproxProperIdeal Φ R W ∧
      IsApproxPrimeIdeal Φ R W := by
  intro Φ R W
  have hR_univ : (ofFeature Φ).closure R = Set.univ := by
    refine upperApprox_eq_univ_of_surj fun y ↦ ?_
    fin_cases y
    · exact ⟨(0, 1), Or.inl rfl, rfl⟩
    · exact ⟨(1, 0), Or.inr rfl, rfl⟩
  have hnegR : ∀ ⦃a : ZMod 2 × ZMod 2⦄, a ∈ R → -a ∈ R := by
    rintro a (rfl | rfl)
    · left; decide
    · right; decide
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_upperApprox_univ hR_univ hnegR
  have hW_upper : (ofFeature Φ).closure W = {x : ZMod 2 × ZMod 2 | x.1 = 0} :=
    upperApprox_eq_of_const_image ⟨(0, 1), rfl, rfl⟩ (by rintro _ rfl; rfl)
  have hIdeal : IsApproxIdeal Φ R W := by
    rw [isApproxIdeal_iff]
    refine ⟨by rintro _ rfl; exact Or.inl rfl, ⟨(0, 1), rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper]; decide
    · rintro _ rfl; change (-(0 : ZMod 2), -(1 : ZMod 2)) = (0, 1); decide
    · rintro r _ (rfl | rfl) rfl <;> (rw [hW_upper]; decide)
  have hProper : IsApproxProperIdeal Φ R W := by
    rw [isApproxProperIdeal_iff]
    refine ⟨hIdeal, fun hEq ↦ ?_⟩
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ W := hEq ▸ Or.inr rfl
    change ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) at h10
    revert h10; decide
  have hPrime : IsApproxPrimeIdeal Φ R W := by
    rw [isApproxPrimeIdeal_iff]
    refine ⟨hIdeal, ?_⟩
    rintro a b (rfl | rfl) (rfl | rfl) hab
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hW_upper] at hab
      revert hab; decide
  exact ⟨hRing, hAddGrp, hMulGrp, hProper, hPrime⟩

/-- There exist a probe map `Φ : ZMod 2 × ZMod 2 → ZMod 2`, an approximate unital commutative ring
`R`, and a proper approximate prime ideal `W` of `R` such that `(ofFeature Φ).closure R` forms
approximate additive and multiplicative groupoids, `(0, 1) ∈ R`, and `(0, 1) - (0, 1) ∉ W`. -/
theorem exists_isApproxProperPrimeIdeal_sub_self_not_mem :
    ∃ (Φ : ZMod 2 × ZMod 2 → ZMod 2) (R W : Set (ZMod 2 × ZMod 2)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxProperIdeal Φ R W ∧
        IsApproxPrimeIdeal Φ R W ∧
        ((0 : ZMod 2), (1 : ZMod 2)) ∈ R ∧
        ((0 : ZMod 2), (1 : ZMod 2)) - ((0 : ZMod 2), (1 : ZMod 2)) ∉ W := by
  obtain ⟨hRing, hAddGrp, hMulGrp, hProper, hPrime⟩ := zmod2Prod_offDiag_setup
  refine ⟨Prod.fst, {(0, 1), (1, 0)}, {(0, 1)}, hRing, hAddGrp, hMulGrp, hProper, hPrime,
    Or.inl rfl, ?_⟩
  intro hmem
  change ((0 : ZMod 2), (1 : ZMod 2)) - (0, 1) = (0, 1) at hmem
  revert hmem; decide

/-! ### 3. Radicals Failing Approximate Ideal Closure -/

/-- There exist a ring homomorphism `Φ : ℤ →+* ZMod 8`, an approximate unital commutative ring `R`,
and an approximate ideal `W` of `R` such that `(ofFeature Φ).closure R` forms approximate additive
and multiplicative groupoids, yet `approxRadical R W` is not an approximate ideal of `R`. -/
theorem not_isApproxIdeal_approxRadical_counterexample :
    ∃ (Φ : ℤ →+* ZMod 8) (R W : Set ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxIdeal Φ R W ∧
        ¬ IsApproxIdeal Φ R (approxRadical R W) := by
  let Φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  let R : Set ℤ := Set.univ
  let W : Set ℤ := {0, 8, -8}
  have hRing : IsApproxUnitalCommRing Φ R := isApproxUnitalCommRing_univ Φ
  have hIdealW : IsApproxIdeal Φ R W := isApproxIdeal_zero_pair_zmod8 ⟨1, rfl⟩
  have hNotRad : ¬ IsApproxIdeal Φ R (approxRadical R W) := by
    intro hRad
    have h2 : (2 : ℤ) ∈ approxRadical R W := by
      rw [mem_approxRadical_iff]
      exact ⟨trivial, 3, by rw [posPow_eq_pow]; simp [W]⟩
    have hsum : (2 : ℤ) + 2 ∈ (ofFeature Φ).closure (approxRadical R W) :=
      hRad.add_mem_upperApprox h2 h2
    rcases mem_closure_ofFeature_iff_exists.mp hsum with ⟨y, hyRad, hyΦ⟩
    have hdvd8 : ((8 : ℕ) : ℤ) ∣ y - 4 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hsub : Φ (y - 4) = 0 := by
        rw [map_sub, hyΦ]
        decide
      simpa [Φ] using hsub
    rcases hdvd8 with ⟨q, hq⟩
    have hc : y = 4 * (2 * q + 1) := by omega
    rcases (mem_approxRadical_iff.mp hyRad).2 with ⟨n, hnW⟩
    rw [posPow_eq_pow] at hnW
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hnW
    by_cases hn1 : (n : ℕ) = 1
    · rw [hn1, pow_one] at hnW; rcases hnW with h0 | h8 | hm8 <;> omega
    · have hn2 : 2 ≤ (n : ℕ) := by
        have hpos : 0 < (n : ℕ) := n.pos
        generalize (n : ℕ) = m at hpos hn1 ⊢; omega
      have hdvd16 : (16 : ℤ) ∣ y ^ (n : ℕ) := by
        have hy_sq : y ^ 2 = 16 * (2 * q + 1) ^ 2 := by rw [hc]; ring
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
        rw [hk, pow_add, hy_sq]; exact ⟨(2 * q + 1) ^ 2 * y ^ k, by ring⟩
      rcases hnW with h0 | h8 | hm8
      · exact pow_ne_zero (n : ℕ) (by omega : y ≠ 0) h0
      · rw [h8] at hdvd16; rcases hdvd16 with ⟨u, hu⟩; omega
      · rw [hm8] at hdvd16; rcases hdvd16 with ⟨u, hu⟩; omega
  exact ⟨Φ, R, W, hRing, hRing.isApproxRing.upperApprox_isApproxAddGroupoid,
    hRing.isApproxRing.upperApprox_isApproxMulGroupoid, hIdealW, hNotRad⟩

/-- Even when `Φ : ZMod 8 × ZMod 2 →+* ZMod 8` is a ring homomorphism and `W` is relatively
saturated in `R` (`(ofFeature Φ).closure W ∩ R ⊆ W`), if `R` is not multiplicatively closed then
`approxRadical R W` need not be an approximate ideal of `R`. -/
theorem not_isApproxIdeal_approxRadical_of_not_mulClosed_counterexample :
    ∃ (Φ : ZMod 8 × ZMod 2 →+* ZMod 8) (R W : Set (ZMod 8 × ZMod 2)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxIdeal Φ R W ∧
        (ofFeature Φ).closure W ∩ R ⊆ W ∧
        ¬ IsApproxIdeal Φ R (approxRadical R W) := by
  let Φ : ZMod 8 × ZMod 2 →+* ZMod 8 := RingHom.fst (ZMod 8) (ZMod 2)
  let R : Set (ZMod 8 × ZMod 2) := {p | (p.1 ≠ 4 ∧ p.2 = 0) ∨ p = (4, 1)}
  let W : Set (ZMod 8 × ZMod 2) := {((0 : ZMod 8), (0 : ZMod 2))}
  have hR_univ : (ofFeature Φ).closure R = Set.univ := by
    refine upperApprox_eq_univ_of_surj fun y ↦ ?_
    by_cases hy : y = 4
    · subst hy; exact ⟨(4, 1), Or.inr rfl, rfl⟩
    · exact ⟨(y, 0), Or.inl ⟨hy, rfl⟩, rfl⟩
  have hnegR : ∀ ⦃a : ZMod 8 × ZMod 2⦄, a ∈ R → -a ∈ R := by
    have hneg_ne4 : ∀ x : ZMod 8, x ≠ 4 → -x ≠ 4 := by decide
    have hneg_zero2 : -(0 : ZMod 2) = 0 := by decide
    have hneg_41 : -((4 : ZMod 8), (1 : ZMod 2)) = (4, 1) := by decide
    rintro ⟨a₁, a₂⟩ (⟨ha₁, rfl⟩ | h41)
    · exact Or.inl ⟨hneg_ne4 a₁ ha₁, hneg_zero2⟩
    · exact Or.inr (by rw [h41, hneg_41])
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_upperApprox_univ hR_univ hnegR
  have hW_upper : (ofFeature Φ).closure W = {p : ZMod 8 × ZMod 2 | p.1 = 0} :=
    upperApprox_eq_of_const_image ⟨(0, 0), rfl, rfl⟩ (by rintro _ rfl; rfl)
  have hIdealW : IsApproxIdeal Φ R W := by
    rw [isApproxIdeal_iff]
    refine ⟨by rintro _ rfl; exact Or.inl ⟨by decide, rfl⟩, ⟨(0, 0), rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper]; decide
    · rintro _ rfl; change (-(0 : ZMod 8), -(0 : ZMod 2)) = (0, 0); decide
    · rintro ⟨_, _⟩ _ _ rfl; rw [hW_upper]; simp
  have hW_sat : (ofFeature Φ).closure W ∩ R ⊆ W := by
    rintro ⟨x₁, x₂⟩ ⟨hxW, hxR⟩
    rw [hW_upper] at hxW; change x₁ = 0 at hxW; subst hxW
    rcases hxR with ⟨-, rfl⟩ | h41
    · rfl
    · have h04 : (0 : ZMod 8) = 4 := congrArg Prod.fst h41
      exact False.elim ((by decide : (0 : ZMod 8) ≠ 4) h04)
  have hNotRad : ¬ IsApproxIdeal Φ R (approxRadical R W) := by
    intro hRad
    have h2R : ((2 : ZMod 8), (0 : ZMod 2)) ∈ R := Or.inl ⟨by decide, rfl⟩
    have h2Rad : ((2 : ZMod 8), (0 : ZMod 2)) ∈ approxRadical R W := by
      refine mem_approxRadical_iff.mpr ⟨h2R, 3, ?_⟩
      rw [posPow_prod, posPow_eq_pow, posPow_eq_pow]
      change ((2 : ZMod 8) ^ 3, (0 : ZMod 2) ^ 3) = (0, 0); decide
    have hprod : ((2 : ZMod 8), (0 : ZMod 2)) * (2, 0) ∈
        (ofFeature Φ).closure (approxRadical R W) :=
      hRad.mul_mem_upperApprox h2R h2Rad
    rcases mem_closure_ofFeature_iff_exists.mp hprod with ⟨⟨y₁, y₂⟩, hyRad, hyΦ⟩
    have hy₁ : y₁ = 4 := by
      change y₁ = (2 : ZMod 8) * 2 at hyΦ
      have h22 : (2 : ZMod 8) * 2 = 4 := by decide
      exact hyΦ.trans h22
    subst hy₁
    rcases mem_approxRadical_iff.mp hyRad with ⟨hyR, n, hnW⟩
    have hy₂ : y₂ = 1 := by
      rcases hyR with ⟨h4ne, -⟩ | h41
      · exact False.elim (h4ne rfl)
      · exact (Prod.mk.inj h41).2
    subst hy₂
    rw [posPow_prod, posPow_eq_pow, posPow_eq_pow, one_pow] at hnW
    change ((4 : ZMod 8) ^ (n : ℕ), (1 : ZMod 2)) = (0, 0) at hnW
    have h10 : (1 : ZMod 2) = 0 := (Prod.mk.inj hnW).2
    revert h10; decide
  exact ⟨Φ, R, W, hRing, hAddGrp, hMulGrp, hIdealW, hW_sat, hNotRad⟩

/-! ### 4. Radical of a Primary and 1-Absorbing Primary Ideal Failing Primality -/

private def radicalNotPrimeProbe (x : ℤ) : Fin 4 :=
  if 4 ∣ x then 0 else if x = 2 ∨ x = 9 then 1 else if 2 ∣ x then 2 else 3

/-- There exist a probe map `Φ : ℤ → Fin 4`, an approximate unital commutative ring `R`, and a
subset `W` of `R` such that `(ofFeature Φ).closure R` forms approximate additive and multiplicative
groupoids, `W` is both an approximate primary ideal and an approximate `1`-absorbing primary ideal
of `R`, and `approxRadical R W` is an approximate ideal of `R` that is not an approximate prime
ideal of `R`. -/
theorem not_isApproxPrimeIdeal_approxRadical_counterexample :
    ∃ (Φ : ℤ → Fin 4) (R W : Set ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxPrimaryIdeal Φ R W ∧
        IsApproxOneAbsorbingPrimaryIdeal Φ R W ∧
        IsApproxIdeal Φ R (approxRadical R W) ∧
        ¬ IsApproxPrimeIdeal Φ R (approxRadical R W) := by
  let R : Set ℤ := Set.univ
  let W : Set ℤ := {x : ℤ | 4 ∣ x}
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_upperApprox_univ
      (closure_ofFeature_univ radicalNotPrimeProbe) (fun _ _ ↦ trivial)
  have hW_upper : (ofFeature radicalNotPrimeProbe).closure W = W := by
    refine upperApprox_eq_setOf_of_iff 0 ⟨0, dvd_zero 4, by decide⟩
      (fun w hw ↦ by change 4 ∣ w at hw; simp [radicalNotPrimeProbe, hw]) fun x ↦ ?_
    simp only [radicalNotPrimeProbe]
    split_ifs with h₁ <;> [exact iff_of_true rfl h₁; exact iff_of_false (by decide) h₁;
      exact iff_of_false (by decide) h₁; exact iff_of_false (by decide) h₁]
  have hIdealW : IsApproxIdeal radicalNotPrimeProbe R W := by
    refine isApproxIdeal_iff.mpr ⟨Set.subset_univ _, ⟨0, dvd_zero 4⟩, ?_,
      fun _ ha ↦ dvd_neg.mpr ha, ?_⟩
    · intro _ _ ha hb; rw [hW_upper]; exact dvd_add ha hb
    · intro r _ _ ha; rw [hW_upper]; exact dvd_mul_of_dvd_right ha r
  have hPrimW : IsApproxPrimaryIdeal radicalNotPrimeProbe R W := by
    refine isApproxPrimaryIdeal_iff.mpr ⟨hIdealW, fun a b _ _ hab ↦ ?_⟩
    rw [hW_upper] at hab
    by_cases hb2 : (2 : ℤ) ∣ b
    · rcases hb2 with ⟨k, rfl⟩
      refine Or.inr ⟨2, ?_⟩
      rw [posPow_eq_pow]; exact ⟨k ^ 2, by change (2 * k) ^ 2 = 4 * k ^ 2; ring⟩
    · obtain ⟨q, rfl⟩ : ∃ q : ℤ, b = 2 * q + 1 := ⟨b / 2, by omega⟩
      rcases hab with ⟨m, hm⟩
      refine Or.inl ⟨a * q ^ 2 + m * (1 - 2 * q), ?_⟩
      calc
        a = 4 * (a * q ^ 2) + a * (2 * q + 1) * (1 - 2 * q) := by ring
        _ = 4 * (a * q ^ 2) + 4 * m * (1 - 2 * q) := by rw [hm]
        _ = 4 * (a * q ^ 2 + m * (1 - 2 * q)) := by ring
  have hOneAbsW : IsApproxOneAbsorbingPrimaryIdeal radicalNotPrimeProbe R W := by
    refine isApproxOneAbsorbingPrimaryIdeal_iff.mpr ⟨hIdealW, fun a b c _ _ _ _ _ _ habc ↦ ?_⟩
    rcases hPrimW.mem_or_exists_posPow_mem (a := a * b) (b := c) trivial trivial habc with
      habW | ⟨n, hcn⟩
    · exact Or.inl habW
    · exact Or.inr (mem_approxRadical_iff.mpr ⟨trivial, n, hcn⟩)
  have hRad_eq : approxRadical R W = {x : ℤ | 2 ∣ x} := by
    ext x; rw [mem_approxRadical_iff]
    simp only [R, Set.mem_univ, true_and, W, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨k, hk⟩ ↦
      ⟨2, by rw [posPow_eq_pow, hk]; exact ⟨k ^ 2, by change (2 * k) ^ 2 = 4 * k ^ 2; ring⟩⟩⟩
    rintro ⟨n, hn⟩; rw [posPow_eq_pow] at hn
    by_contra hx2
    have hx_ne0 : ((x : ℤ) : ZMod 2) ≠ 0 :=
      fun h0 ↦ hx2 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h0)
    have hx_eq1 : ((x : ℤ) : ZMod 2) = 1 :=
      (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hx_ne0
    have hpow_zero : ((x : ℤ) : ZMod 2) ^ (n : ℕ) = 0 := by
      rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans ⟨2, rfl⟩ hn
    rw [hx_eq1, one_pow] at hpow_zero
    exact one_ne_zero hpow_zero
  have hIdealRad : IsApproxIdeal radicalNotPrimeProbe R (approxRadical R W) := by
    rw [isApproxIdeal_iff, hRad_eq]
    exact ⟨Set.subset_univ _, ⟨0, dvd_zero 2⟩,
      fun _ _ ha hb ↦ subset_closure_ofFeature _ _ (dvd_add ha hb),
      fun _ ha ↦ dvd_neg.mpr ha,
      fun r _ _ ha ↦ subset_closure_ofFeature _ _ (dvd_mul_of_dvd_right ha r)⟩
  have hNotPrimeRad : ¬ IsApproxPrimeIdeal radicalNotPrimeProbe R (approxRadical R W) := by
    rw [isApproxPrimeIdeal_iff]; rintro ⟨-, hprime⟩
    have h9_upper : (3 : ℤ) * 3 ∈ (ofFeature radicalNotPrimeProbe).closure (approxRadical R W) :=
      mem_closure_ofFeature_iff_exists.mpr ⟨2, by rw [hRad_eq]; exact dvd_refl 2, by decide⟩
    have h3_not_mem : (3 : ℤ) ∉ approxRadical R W := by rw [hRad_eq]; rintro ⟨k, hk⟩; omega
    rcases hprime trivial trivial h9_upper with h3 | h3 <;> exact h3_not_mem h3
  exact ⟨radicalNotPrimeProbe, R, W, hRing, hAddGrp, hMulGrp, hPrimW, hOneAbsW,
    hIdealRad, hNotPrimeRad⟩

/-! ### 5. Approximate Prime Ideal Strictly Contained in Its Radical -/

private def zmod8PrimeProbe (x : ZMod 8) : Fin 2 :=
  if x = 0 ∨ x = 1 then 0 else 1

/-- There exist a probe map `Φ : ZMod 8 → Fin 2`, an approximate unital commutative ring `R`, and
an approximate prime ideal `W` of `R` such that `(ofFeature Φ).closure R` forms approximate additive
and multiplicative groupoids, yet `¬ (approxRadical R W ⊆ W)` and `approxRadical R W ≠ W`. -/
theorem approxRadical_ne_self_of_isApproxPrimeIdeal_counterexample :
    ∃ (Φ : ZMod 8 → Fin 2) (R W : Set (ZMod 8)),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxPrimeIdeal Φ R W ∧
        ¬ (approxRadical R W ⊆ W) ∧
        approxRadical R W ≠ W := by
  let R : Set (ZMod 8) := {0, 2, 6}
  let W : Set (ZMod 8) := {0}
  have hR_univ : (ofFeature zmod8PrimeProbe).closure R = Set.univ := by
    refine upperApprox_eq_univ_of_surj fun y ↦ ?_
    fin_cases y
    · exact ⟨0, by simp [R], by decide⟩
    · exact ⟨2, by simp [R], by decide⟩
  have hnegR : ∀ ⦃a : ZMod 8⦄, a ∈ R → -a ∈ R := by
    rintro a (rfl | rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inr (by decide))
    · exact Or.inr (Or.inl (by decide))
  obtain ⟨hRing, hAddGrp, hMulGrp⟩ :=
    unitalCommRing_and_groupoids_of_upperApprox_univ hR_univ hnegR
  have hW_upper :
      (ofFeature zmod8PrimeProbe).closure W = {x : ZMod 8 | zmod8PrimeProbe x = 0} :=
    upperApprox_eq_of_const_image ⟨0, rfl, by decide⟩ (by rintro _ rfl; decide)
  have hIdeal : IsApproxIdeal zmod8PrimeProbe R W := by
    rw [isApproxIdeal_iff]
    refine ⟨by rintro _ rfl; simp [R], ⟨0, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ _ rfl rfl; rw [hW_upper]; decide
    · rintro _ rfl; decide
    · rintro r _ _ rfl; rw [mul_zero]; exact subset_closure_ofFeature _ W rfl
  have hPrime : IsApproxPrimeIdeal zmod8PrimeProbe R W := by
    refine isApproxPrimeIdeal_iff.mpr ⟨hIdeal, fun a b ha hb hab ↦ ?_⟩
    rcases ha with rfl | ha
    · exact Or.inl rfl
    · rcases hb with rfl | hb
      · exact Or.inr rfl
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          (rw [hW_upper] at hab; revert hab; decide)
  have hNotSub : ¬ (approxRadical R W ⊆ W) := fun hsub ↦ by
    have h2_rad : (2 : ZMod 8) ∈ approxRadical R W :=
      mem_approxRadical_iff.mpr ⟨by simp [R], 3, by
        rw [posPow_eq_pow]; change (2 : ZMod 8) ^ 3 = 0; decide⟩
    have h2_zero : (2 : ZMod 8) = 0 := hsub h2_rad
    revert h2_zero; decide
  exact ⟨zmod8PrimeProbe, R, W, hRing, hAddGrp, hMulGrp, hPrime, hNotSub,
    fun hEq ↦ hNotSub (le_of_eq hEq)⟩

/-! ### 6. Radical of an Intersection Unequal to Intersection of Radicals -/

/-- There exist a ring homomorphism `Φ : ℤ →+* ZMod 8`, an approximate unital commutative ring `R`,
and approximate ideals `W₁` and `W₂` of `R` whose intersection `W₁ ∩ W₂` is also an approximate
ideal of `R`, while `approxRadical R (W₁ ∩ W₂) ≠ approxRadical R W₁ ∩ approxRadical R W₂`. -/
theorem approxRadical_inter_ne_inter_approxRadical_counterexample :
    ∃ (Φ : ℤ →+* ZMod 8) (R W₁ W₂ : Set ℤ),
      IsApproxUnitalCommRing Φ R ∧
        IsApproxAddGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxMulGroupoid Φ ((ofFeature Φ).closure R) ∧
        IsApproxIdeal Φ R W₁ ∧
        IsApproxIdeal Φ R W₂ ∧
        IsApproxIdeal Φ R (W₁ ∩ W₂) ∧
        approxRadical R (W₁ ∩ W₂) ≠ approxRadical R W₁ ∩ approxRadical R W₂ := by
  let Φ : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  let R : Set ℤ := Set.univ
  let W₁ : Set ℤ := {0, 8, -8}
  let W₂ : Set ℤ := {0, 64, -64}
  have hRing : IsApproxUnitalCommRing Φ R := isApproxUnitalCommRing_univ Φ
  have hInter_eq : W₁ ∩ W₂ = ({0, 0, -(0 : ℤ)} : Set ℤ) := by
    ext x
    simp only [W₁, W₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hIdeal₁ : IsApproxIdeal Φ R W₁ := isApproxIdeal_zero_pair_zmod8 ⟨1, rfl⟩
  have hIdeal₂ : IsApproxIdeal Φ R W₂ := isApproxIdeal_zero_pair_zmod8 ⟨8, rfl⟩
  have hIdealInter : IsApproxIdeal Φ R (W₁ ∩ W₂) :=
    hInter_eq ▸ isApproxIdeal_zero_pair_zmod8 (dvd_zero 8)
  have hNe : approxRadical R (W₁ ∩ W₂) ≠ approxRadical R W₁ ∩ approxRadical R W₂ := by
    intro hEq
    have h2_mem : (2 : ℤ) ∈ approxRadical R W₁ ∩ approxRadical R W₂ := by
      refine ⟨mem_approxRadical_iff.mpr ⟨trivial, 3, ?_⟩,
        mem_approxRadical_iff.mpr ⟨trivial, 6, ?_⟩⟩
      · rw [posPow_eq_pow]; simp [W₁]
      · rw [posPow_eq_pow]; simp [W₂]
    rw [← hEq, mem_approxRadical_iff] at h2_mem
    rcases h2_mem.2 with ⟨n, hn⟩
    rw [posPow_eq_pow, hInter_eq] at hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, neg_zero, or_self] at hn
    exact pow_ne_zero (n : ℕ) (by decide : (2 : ℤ) ≠ 0) hn
  exact ⟨Φ, R, W₁, W₂, hRing, hRing.isApproxRing.upperApprox_isApproxAddGroupoid,
    hRing.isApproxRing.upperApprox_isApproxMulGroupoid, hIdeal₁, hIdeal₂, hIdealInter, hNe⟩

end Papers.arxiv_2507_09357
