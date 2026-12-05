module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.Behrend
import Papers.arxiv_2503_22633.SkewHashHelpers

/-!
# Tight-Support Hashing Bound for `U_3 ≲ e₁ ∧ e₂ ∧ e₃`

This module proves `asympLe3_unit3_skewTensor3 : AsympLe3 (unitTensor3 3) skewTensor3` via an
explicit deterministic hashing + rank-0/1/2/3 bad-triple bound backed by Behrend's 3-AP-free set
construction (`exists_behrend_apFree`).
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Topology
open Filter

/-! ### Hashing Setup and Bad-Triple Cardinality Bounds -/

private abbrev SkewTriple (Nn : ℕ) :=
  (Fin Nn → Fin 3) × (Fin Nn → Fin 3) × (Fin Nn → Fin 3)

private abbrev SkewParams (Nn M : ℕ) :=
  (Fin Nn → ZMod M) × ZMod M × ZMod M

private abbrev SkewCellTriple :=
  (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)

private def skewP1 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter fun q => q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2

private lemma skewP1_card : skewP1.card = 6 := by decide

private lemma skewP1_mem_ne0 (q : Fin 3 × Fin 3 × Fin 3) (hq : q ∈ skewP1) :
    skewTensor3 q.1 q.2.1 q.2.2 ≠ 0 :=
  (skewTensor3_ne_zero_iff q.1 q.2.1 q.2.2).mpr (Finset.mem_filter.mp hq).2

private def skewPAll (Nn : ℕ) : Finset (SkewTriple Nn) :=
  Finset.univ.filter fun t => ∀ ℓ : Fin Nn, (t.1 ℓ, t.2.1 ℓ, t.2.2 ℓ) ∈ skewP1

private lemma skewPAll_card (Nn : ℕ) : (skewPAll Nn).card = 6 ^ Nn := by
  let iso : SkewTriple Nn ≃ (Fin Nn → Fin 3 × Fin 3 × Fin 3) :=
    { toFun := fun t ℓ => (t.1 ℓ, t.2.1 ℓ, t.2.2 ℓ)
      invFun := fun f => (fun ℓ => (f ℓ).1, fun ℓ => (f ℓ).2.1, fun ℓ => (f ℓ).2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Q : Finset (Fin Nn → Fin 3 × Fin 3 × Fin 3) := Fintype.piFinset fun _ => skewP1
  have himg : skewPAll Nn = Q.map iso.symm.toEmbedding := by
    ext t
    simp only [skewPAll, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Fintype.mem_piFinset]
    exact ⟨fun ht => ⟨iso t, ht, iso.left_inv t⟩, fun ⟨f, hf, heq⟩ => heq ▸ hf⟩
  rw [himg, Finset.card_map, Fintype.card_piFinset]
  simp [skewP1_card]

private def skewColOf (Nn M : ℕ)
    (q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) (ℓ : Fin Nn) (i : Fin 3) : ZMod M :=
  if i = 0 then ((q.2.1.1 ℓ).1 : ZMod M) - ((q.1.1 ℓ).1 : ZMod M)
  else if i = 1 then ((q.2.1.2.1 ℓ).1 : ZMod M) - ((q.1.2.1 ℓ).1 : ZMod M)
  else ((q.2.2.1 ℓ).1 : ZMod M) - ((q.1.1 ℓ).1 : ZMod M)

private def skewVInt : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (-2 : ℤ) 2) ×ˢ
    ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2))).erase (0, 0, 0)

private lemma skewVInt_card : skewVInt.card = 124 := by
  have h5 : (Finset.Icc (-2 : ℤ) 2).card = 5 := by decide
  have h0 : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈
      (Finset.Icc (-2 : ℤ) 2) ×ˢ
        ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2)) := by decide
  dsimp only [skewVInt]
  rw [Finset.card_erase_of_mem h0, Finset.card_product, Finset.card_product, h5]

private def skewToVecK (M : ℕ) (v : ℤ × ℤ × ℤ) (i : Fin 3) : ZMod M :=
  if i = 0 then (v.1 : ZMod M) else if i = 1 then (v.2.1 : ZMod M) else (v.2.2 : ZMod M)

private def skewCrossVec (M : ℕ) (vw : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) (i : Fin 3) : ZMod M :=
  if i = 0 then
    skewToVecK M vw.1 1 * skewToVecK M vw.2 2 - skewToVecK M vw.1 2 * skewToVecK M vw.2 1
  else if i = 1 then
    skewToVecK M vw.1 2 * skewToVecK M vw.2 0 - skewToVecK M vw.1 0 * skewToVecK M vw.2 2
  else skewToVecK M vw.1 0 * skewToVecK M vw.2 1 - skewToVecK M vw.1 1 * skewToVecK M vw.2 0

private noncomputable def skewBadCand (Nn : ℕ) :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.filter _ (fun q =>
    q.1 ∈ skewPAll Nn ∧ q.2.1 ∈ skewPAll Nn ∧ q.2.2 ∈ skewPAll Nn ∧
    (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ skewPAll Nn ∧ ¬ (q.1 = q.2.1 ∧ q.2.1 = q.2.2))
    (Classical.decPred _) Finset.univ

private lemma mem_skewBadCand_iff {Nn : ℕ}
    {q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn} :
    q ∈ skewBadCand Nn ↔ q.1 ∈ skewPAll Nn ∧ q.2.1 ∈ skewPAll Nn ∧ q.2.2 ∈ skewPAll Nn ∧
      (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ skewPAll Nn ∧ ¬ (q.1 = q.2.1 ∧ q.2.1 = q.2.2) := by
  classical
  simp [skewBadCand]

private def skewIso {Nn : ℕ} (q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn)
    (ℓ : Fin Nn) : SkewCellTriple :=
  ((q.1.1 ℓ, q.1.2.1 ℓ, q.1.2.2 ℓ),
   (q.2.1.1 ℓ, q.2.1.2.1 ℓ, q.2.1.2.2 ℓ),
   (q.2.2.1 ℓ, q.2.2.2.1 ℓ, q.2.2.2.2 ℓ))

private lemma skewIso_inj {Nn : ℕ} : Function.Injective (@skewIso Nn) := by
  intro q q' hqq'
  have h1 : q.1.1 = q'.1.1 := funext fun ℓ => congrArg (fun x => x.1.1) (congr_fun hqq' ℓ)
  have h2 : q.1.2.1 = q'.1.2.1 := funext fun ℓ => congrArg (fun x => x.1.2.1) (congr_fun hqq' ℓ)
  have h3 : q.1.2.2 = q'.1.2.2 := funext fun ℓ => congrArg (fun x => x.1.2.2) (congr_fun hqq' ℓ)
  have h4 : q.2.1.1 = q'.2.1.1 := funext fun ℓ => congrArg (fun x => x.2.1.1) (congr_fun hqq' ℓ)
  have h5 : q.2.1.2.1 = q'.2.1.2.1 :=
    funext fun ℓ => congrArg (fun x => x.2.1.2.1) (congr_fun hqq' ℓ)
  have h6 : q.2.1.2.2 = q'.2.1.2.2 :=
    funext fun ℓ => congrArg (fun x => x.2.1.2.2) (congr_fun hqq' ℓ)
  have h7 : q.2.2.1 = q'.2.2.1 := funext fun ℓ => congrArg (fun x => x.2.2.1) (congr_fun hqq' ℓ)
  have h8 : q.2.2.2.1 = q'.2.2.2.1 :=
    funext fun ℓ => congrArg (fun x => x.2.2.2.1) (congr_fun hqq' ℓ)
  have h9 : q.2.2.2.2 = q'.2.2.2.2 :=
    funext fun ℓ => congrArg (fun x => x.2.2.2.2) (congr_fun hqq' ℓ)
  exact Prod.ext (Prod.ext h1 (Prod.ext h2 h3))
    (Prod.ext (Prod.ext h4 (Prod.ext h5 h6)) (Prod.ext h7 (Prod.ext h8 h9)))

private lemma skewCol_eq_toVecK (Nn M : ℕ)
    (q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) (ℓ : Fin Nn)
    (hne : skewColOf Nn M q ℓ ≠ 0) :
    ∃ v ∈ skewVInt, skewColOf Nn M q ℓ = skewToVecK M v := by
  let v1 : ℤ := ((q.2.1.1 ℓ).1 : ℤ) - ((q.1.1 ℓ).1 : ℤ)
  let v2 : ℤ := ((q.2.1.2.1 ℓ).1 : ℤ) - ((q.1.2.1 ℓ).1 : ℤ)
  let v3 : ℤ := ((q.2.2.1 ℓ).1 : ℤ) - ((q.1.1 ℓ).1 : ℤ)
  have hv_eq : skewToVecK M (v1, v2, v3) = skewColOf Nn M q ℓ := by
    ext i; fin_cases i <;> simp [skewToVecK, skewColOf, v1, v2, v3]
  have hv_ne : (v1, v2, v3) ≠ (0, 0, 0) := fun h => hne (by
    rw [← hv_eq, h]; ext i; fin_cases i <;> simp [skewToVecK])
  refine ⟨(v1, v2, v3), Finset.mem_erase.mpr ⟨hv_ne, ?_⟩, hv_eq.symm⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

attribute [irreducible] skewVInt

private lemma skew_zmod_fin3_inj {M : ℕ} (hM4 : 4 < M) (a b : Fin 3)
    (h : (a.1 : ZMod M) = (b.1 : ZMod M)) : a = b := by
  have ha : a.1 < M := by omega
  have hb : b.1 < M := by omega
  have hva := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hva
  exact Fin.ext hva

private lemma skewNoRk0 (Nn M : ℕ) (hM4 : 4 < M)
    (q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) (hq : q ∈ skewBadCand Nn) :
    ¬ (∀ ℓ : Fin Nn, skewColOf Nn M q ℓ = 0) := by
  intro hzero
  rw [mem_skewBadCand_iff] at hq
  rcases hq with ⟨ht1, ht2, ht3, hcross, hneq⟩
  rw [skewPAll, Finset.mem_filter] at ht1 ht2 ht3 hcross
  have h12_x : q.2.1.1 = q.1.1 := funext fun ℓ => by
    have h0 := congr_fun (hzero ℓ) 0
    simp only [skewColOf, ↓reduceIte, Pi.zero_apply, sub_eq_zero] at h0
    exact skew_zmod_fin3_inj hM4 _ _ h0
  have h12_y : q.2.1.2.1 = q.1.2.1 := funext fun ℓ => by
    have h1' := congr_fun (hzero ℓ) 1
    simp only [skewColOf, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, sub_eq_zero] at h1'
    exact skew_zmod_fin3_inj hM4 _ _ h1'
  have h12_z : q.2.1.2.2 = q.1.2.2 := funext fun ℓ =>
    skewTensor3_unique3 _ _ _ _
      (by rw [← h12_x, ← h12_y]; exact skewP1_mem_ne0 _ (ht2.2 ℓ))
      (skewP1_mem_ne0 _ (ht1.2 ℓ))
  have ht12 : q.1 = q.2.1 := Prod.ext h12_x.symm (Prod.ext h12_y.symm h12_z.symm)
  have h13_x : q.2.2.1 = q.1.1 := funext fun ℓ => by
    have h2' := congr_fun (hzero ℓ) 2
    simp only [skewColOf, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, sub_eq_zero] at h2'
    exact skew_zmod_fin3_inj hM4 _ _ h2'
  have h13_z : q.2.2.2.2 = q.1.2.2 := funext fun ℓ =>
    skewTensor3_unique3 _ _ _ _
      (by rw [← h12_y]; exact skewP1_mem_ne0 _ (hcross.2 ℓ))
      (skewP1_mem_ne0 _ (ht1.2 ℓ))
  have h13_y : q.2.2.2.1 = q.1.2.1 := funext fun ℓ =>
    skewTensor3_unique2 _ _ _ _
      (by rw [← h13_x, ← h13_z]; exact skewP1_mem_ne0 _ (ht3.2 ℓ))
      (skewP1_mem_ne0 _ (ht1.2 ℓ))
  have ht23' : q.2.1 = q.2.2 :=
    ht12.symm.trans (Prod.ext h13_x.symm (Prod.ext h13_y.symm h13_z.symm))
  exact hneq ⟨ht12, ht23'⟩

section ClassicalBad

private noncomputable def skewBad1 (Nn M : ℕ) [Fact M.Prime] :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.filter _ (fun q =>
    ∃ ℓ₁ : Fin Nn, skewColOf Nn M q ℓ₁ ≠ 0 ∧
      ∀ ℓ : Fin Nn, ∃ c : ZMod M, skewColOf Nn M q ℓ = c • skewColOf Nn M q ℓ₁)
    (Classical.decPred _) (skewBadCand Nn)

private noncomputable def skewBad2 (Nn M : ℕ) [Fact M.Prime] :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.filter _ (fun q => q ∉ skewBad1 Nn M ∧
    ∃ ℓ₁ ℓ₂ : Fin Nn, skewColOf Nn M q ℓ₁ ≠ 0 ∧
      (∀ a b : ZMod M, a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ = 0 → a = 0 ∧ b = 0) ∧
      (∀ ℓ : Fin Nn, ∃ a b : ZMod M,
        skewColOf Nn M q ℓ = a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂))
    (Classical.decPred _) (skewBadCand Nn)

private noncomputable def skewBad3 (Nn M : ℕ) [Fact M.Prime] :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.filter _ (fun q => q ∉ skewBad1 Nn M ∧ q ∉ skewBad2 Nn M)
    (Classical.decPred _) (skewBadCand Nn)

private lemma mem_skewBad1_iff {Nn M : ℕ} [Fact M.Prime]
    {q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn} :
    q ∈ skewBad1 Nn M ↔ q ∈ skewBadCand Nn ∧
      ∃ ℓ₁ : Fin Nn, skewColOf Nn M q ℓ₁ ≠ 0 ∧
        ∀ ℓ : Fin Nn, ∃ c : ZMod M, skewColOf Nn M q ℓ = c • skewColOf Nn M q ℓ₁ :=
  @Finset.mem_filter _ _ (Classical.decPred _) (skewBadCand Nn) q

private lemma mem_skewBad2_iff {Nn M : ℕ} [Fact M.Prime]
    {q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn} :
    q ∈ skewBad2 Nn M ↔ (q ∈ skewBadCand Nn ∧ q ∉ skewBad1 Nn M) ∧
      ∃ ℓ₁ ℓ₂ : Fin Nn, skewColOf Nn M q ℓ₁ ≠ 0 ∧
        (∀ a b : ZMod M,
          a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ = 0 → a = 0 ∧ b = 0) ∧
        (∀ ℓ : Fin Nn, ∃ a b : ZMod M,
          skewColOf Nn M q ℓ = a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂) := by
  rw [skewBad2, @Finset.mem_filter _ _ (Classical.decPred _)]
  tauto

private lemma mem_skewBad3_iff {Nn M : ℕ} [Fact M.Prime]
    {q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn} :
    q ∈ skewBad3 Nn M ↔ (q ∈ skewBadCand Nn ∧ q ∉ skewBad1 Nn M) ∧ q ∉ skewBad2 Nn M := by
  rw [skewBad3, @Finset.mem_filter _ _ (Classical.decPred _)]
  tauto

attribute [irreducible] skewBad1 skewBad2 skewBad3

private lemma skewBad1_card (Nn M : ℕ) [Fact M.Prime] (hM4 : 4 < M) :
    (skewBad1 Nn M).card ≤ 124 * 12 ^ Nn := by
  classical
  let Fiber1 : ℤ × ℤ × ℤ → Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) := fun v =>
    (skewBadCand Nn).filter fun q =>
      ∀ ℓ : Fin Nn, ∃ c : ZMod M, skewColOf Nn M q ℓ = c • skewToVecK M v
  have hsub : skewBad1 Nn M ⊆ skewVInt.biUnion Fiber1 := by
    intro q hq
    rcases mem_skewBad1_iff.mp hq with ⟨hqC, ℓ₁, hℓ₁, hspan⟩
    rcases skewCol_eq_toVecK Nn M q ℓ₁ hℓ₁ with ⟨v, hv, hv_eq⟩
    rw [Finset.mem_biUnion]
    refine ⟨v, hv, Finset.mem_filter.mpr ⟨hqC, fun ℓ => ?_⟩⟩
    rcases hspan ℓ with ⟨c, hc⟩
    exact ⟨c, hc.trans (by rw [hv_eq])⟩
  have hfib_le : ∀ v ∈ skewVInt, (Fiber1 v).card ≤ 12 ^ Nn := fun v _ => by
    let pred : (Fin 3 → ZMod M) → Bool := fun u => decide (∃ c : ZMod M, u = c • skewToVecK M v)
    let L1 : Finset SkewCellTriple := Finset.univ.filter fun q : SkewCellTriple =>
      q.1 ∈ skewP1 ∧ q.2.1 ∈ skewP1 ∧ q.2.2 ∈ skewP1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ skewP1 ∧
      pred (fun i : Fin 3 =>
        if i = 0 then (q.2.1.1.1 : ZMod M) - q.1.1.1
        else if i = 1 then (q.2.1.2.1.1 : ZMod M) - q.1.2.1.1
        else (q.2.2.1.1 : ZMod M) - q.1.1.1) = true
    have hL1_card : L1.card ≤ 12 := by
      have hb := coord_triple_card_bound skewP1 skewP1_mem_ne0 pred 2 fun x₁ y₂ z₃ hxyz => by
        have hps := skewTensor3_support_props x₁ y₂ z₃ (skewP1_mem_ne0 _ hxyz)
        have hΔ1 : (z₃.1 : ZMod M) - x₁.1 ≠ 0 := fun h =>
          hps.2.2.2 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h)).symm
        have hΔ2 : (y₂.1 : ZMod M) - z₃.1 ≠ 0 := fun h =>
          hps.2.2.1 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h))
        have hΔ3 : (y₂.1 : ZMod M) - x₁.1 ≠ 0 := fun h =>
          hps.2.1 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h)).symm
        simpa [pred] using local_fiber_card_line _ _ _ hΔ1 hΔ2 hΔ3 (skewToVecK M v)
      rw [skewP1_card] at hb; omega
    have himg : ∀ q ∈ Fiber1 v, skewIso q ∈
        Finset.univ.filter (fun f : Fin Nn → SkewCellTriple => ∀ ℓ : Fin Nn, f ℓ ∈ L1) :=
      fun q hq => by
      rw [Finset.mem_filter] at hq
      rcases hq with ⟨hqC, hspan⟩
      rw [mem_skewBadCand_iff] at hqC
      rcases hqC with ⟨ht1, ht2, ht3, hcross, _⟩
      rw [skewPAll, Finset.mem_filter] at ht1 ht2 ht3 hcross
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ℓ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ht1.2 ℓ, ht2.2 ℓ, ht3.2 ℓ, hcross.2 ℓ, ?_⟩⟩
      exact decide_eq_true (hspan ℓ)
    calc
      (Fiber1 v).card
          ≤ (Finset.univ.filter fun f : Fin Nn → SkewCellTriple => ∀ ℓ, f ℓ ∈ L1).card :=
            Finset.card_le_card_of_injOn skewIso himg (fun a _ b _ h => skewIso_inj h)
      _ ≤ L1.card ^ Nn := pi_filter_card_le L1
      _ ≤ 12 ^ Nn := Nat.pow_le_pow_left hL1_card Nn
  calc
    (skewBad1 Nn M).card ≤ (skewVInt.biUnion Fiber1).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ skewVInt, (Fiber1 v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ skewVInt, 12 ^ Nn := Finset.sum_le_sum hfib_le
    _ = 124 * 12 ^ Nn := by rw [Finset.sum_const, skewVInt_card, smul_eq_mul]

private noncomputable def skewFiber2 (Nn M : ℕ) (vw : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.filter _ (fun q =>
    ∀ ℓ : Fin Nn, skewCrossVec M vw 0 * skewColOf Nn M q ℓ 0 +
      skewCrossVec M vw 1 * skewColOf Nn M q ℓ 1 +
      skewCrossVec M vw 2 * skewColOf Nn M q ℓ 2 = 0)
    (Classical.decPred _) (skewBadCand Nn)

private lemma mem_skewFiber2_iff {Nn M : ℕ} {vw : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)}
    {q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn} :
    q ∈ skewFiber2 Nn M vw ↔ q ∈ skewBadCand Nn ∧
      ∀ ℓ : Fin Nn, skewCrossVec M vw 0 * skewColOf Nn M q ℓ 0 +
        skewCrossVec M vw 1 * skewColOf Nn M q ℓ 1 +
        skewCrossVec M vw 2 * skewColOf Nn M q ℓ 2 = 0 :=
  @Finset.mem_filter _ _ (Classical.decPred _) (skewBadCand Nn) q

private lemma skewFiber2_card_le (Nn M : ℕ) [Fact M.Prime] (hM4 : 4 < M)
    (vw : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))
    (hlin : ∀ a b : ZMod M, a • skewToVecK M vw.1 + b • skewToVecK M vw.2 = 0 → a = 0 ∧ b = 0) :
    (skewFiber2 Nn M vw).card ≤ 24 ^ Nn := by
  classical
  obtain ⟨hn_ne0, _, _⟩ :=
    cross_perp_of_indep (skewToVecK M vw.1) (skewToVecK M vw.2) hlin
  let nVec := skewCrossVec M vw
  let pred : (Fin 3 → ZMod M) → Bool := fun u =>
    decide (nVec 0 * u 0 + nVec 1 * u 1 + nVec 2 * u 2 = 0)
  let L2 : Finset SkewCellTriple := Finset.univ.filter fun q : SkewCellTriple =>
    q.1 ∈ skewP1 ∧ q.2.1 ∈ skewP1 ∧ q.2.2 ∈ skewP1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ skewP1 ∧
    pred (fun i : Fin 3 =>
      if i = 0 then (q.2.1.1.1 : ZMod M) - q.1.1.1
      else if i = 1 then (q.2.1.2.1.1 : ZMod M) - q.1.2.1.1
      else (q.2.2.1.1 : ZMod M) - q.1.1.1) = true
  have hL2_card : L2.card ≤ 24 := by
    have hb := coord_triple_card_bound skewP1 skewP1_mem_ne0 pred 4 fun x₁ y₂ z₃ hxyz => by
      have hps := skewTensor3_support_props x₁ y₂ z₃ (skewP1_mem_ne0 _ hxyz)
      have hΔ1 : (z₃.1 : ZMod M) - x₁.1 ≠ 0 := fun h =>
        hps.2.2.2 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h)).symm
      have hΔ2 : (y₂.1 : ZMod M) - z₃.1 ≠ 0 := fun h =>
        hps.2.2.1 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h))
      have hΔ3 : (y₂.1 : ZMod M) - x₁.1 ≠ 0 := fun h =>
        hps.2.1 (skew_zmod_fin3_inj hM4 _ _ (sub_eq_zero.mp h)).symm
      simpa [pred] using local_fiber_card_plane _ _ _ hΔ1 hΔ2 hΔ3 nVec hn_ne0
    rw [skewP1_card] at hb; omega
  have himg : ∀ q ∈ skewFiber2 Nn M vw, skewIso q ∈
      Finset.univ.filter (fun f : Fin Nn → SkewCellTriple => ∀ ℓ : Fin Nn, f ℓ ∈ L2) :=
    fun q hq => by
    rcases mem_skewFiber2_iff.mp hq with ⟨hqC, hperp⟩
    rw [mem_skewBadCand_iff] at hqC
    rcases hqC with ⟨ht1, ht2, ht3, hcross, _⟩
    rw [skewPAll, Finset.mem_filter] at ht1 ht2 ht3 hcross
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun ℓ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht1.2 ℓ, ht2.2 ℓ, ht3.2 ℓ, hcross.2 ℓ, ?_⟩⟩
    exact decide_eq_true (hperp ℓ)
  calc
    (skewFiber2 Nn M vw).card
        ≤ (Finset.univ.filter fun f : Fin Nn → SkewCellTriple => ∀ ℓ, f ℓ ∈ L2).card :=
          Finset.card_le_card_of_injOn skewIso himg (fun a _ b _ h => skewIso_inj h)
    _ ≤ L2.card ^ Nn := pi_filter_card_le L2
    _ ≤ 24 ^ Nn := Nat.pow_le_pow_left hL2_card Nn

private noncomputable def skewVIndepPairs (M : ℕ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  @Finset.filter _ (fun vw =>
    ∀ a b : ZMod M, a • skewToVecK M vw.1 + b • skewToVecK M vw.2 = 0 → a = 0 ∧ b = 0)
    (Classical.decPred _) (skewVInt ×ˢ skewVInt)

private lemma skewVIndepPairs_card_le (M : ℕ) : (skewVIndepPairs M).card ≤ 124 * 124 := by
  classical
  calc
    (skewVIndepPairs M).card ≤ (skewVInt ×ˢ skewVInt).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 124 * 124 := by rw [Finset.card_product, skewVInt_card]

private lemma mem_skewVIndepPairs_iff {M : ℕ} {vw : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} :
    vw ∈ skewVIndepPairs M ↔ vw ∈ skewVInt ×ˢ skewVInt ∧
      ∀ a b : ZMod M, a • skewToVecK M vw.1 + b • skewToVecK M vw.2 = 0 → a = 0 ∧ b = 0 :=
  @Finset.mem_filter _ _ (Classical.decPred _) (skewVInt ×ˢ skewVInt) vw

attribute [irreducible] skewVIndepPairs

private noncomputable def skewBad2Union (Nn M : ℕ) :
    Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
  @Finset.biUnion _ _ (Classical.decEq _) (skewVIndepPairs M) (skewFiber2 Nn M)

private lemma skewBad2_sub (Nn M : ℕ) [Fact M.Prime] :
    skewBad2 Nn M ⊆ skewBad2Union Nn M := by
  intro q hq
  rcases mem_skewBad2_iff.mp hq with ⟨⟨hqC, _⟩, ℓ₁, ℓ₂, hℓ₁, hlin12, hspan12⟩
  rcases skewCol_eq_toVecK Nn M q ℓ₁ hℓ₁ with ⟨v, hv, hv_eq⟩
  have hℓ₂ : skewColOf Nn M q ℓ₂ ≠ 0 := fun h0 => by
    have := hlin12 0 1 (by simp [h0])
    exact one_ne_zero this.2
  rcases skewCol_eq_toVecK Nn M q ℓ₂ hℓ₂ with ⟨w, hw, hw_eq⟩
  have hlin_vw : ∀ a b : ZMod M, a • skewToVecK M v + b • skewToVecK M w = 0 → a = 0 ∧ b = 0 :=
    fun a b hab => hlin12 a b (by rwa [hv_eq, hw_eq])
  rw [skewBad2Union, @Finset.mem_biUnion _ _ _ _ (Classical.decEq _)]
  refine ⟨(v, w), mem_skewVIndepPairs_iff.mpr ⟨Finset.mem_product.mpr ⟨hv, hw⟩, hlin_vw⟩, ?_⟩
  rw [mem_skewFiber2_iff]
  refine ⟨hqC, fun ℓ => ?_⟩
  obtain ⟨_, hp1, hp2⟩ := cross_perp_of_indep (skewToVecK M v) (skewToVecK M w) hlin_vw
  rcases hspan12 ℓ with ⟨a, b, hab⟩
  rw [hv_eq, hw_eq] at hab
  have h0 := congr_fun hab 0
  have h1' := congr_fun hab 1
  have h2' := congr_fun hab 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1' h2'
  rw [h0, h1', h2']
  have hp1' : skewCrossVec M (v, w) 0 * skewToVecK M v 0 +
      skewCrossVec M (v, w) 1 * skewToVecK M v 1 +
      skewCrossVec M (v, w) 2 * skewToVecK M v 2 = 0 := hp1
  have hp2' : skewCrossVec M (v, w) 0 * skewToVecK M w 0 +
      skewCrossVec M (v, w) 1 * skewToVecK M w 1 +
      skewCrossVec M (v, w) 2 * skewToVecK M w 2 = 0 := hp2
  linear_combination a * hp1' + b * hp2'

private lemma skewBad2_card (Nn M : ℕ) [Fact M.Prime] (hM4 : 4 < M) :
    (skewBad2 Nn M).card ≤ 124 * 124 * 24 ^ Nn := by
  have hfib_le : ∀ vw ∈ skewVIndepPairs M, (skewFiber2 Nn M vw).card ≤ 24 ^ Nn := fun vw hvw =>
    skewFiber2_card_le Nn M hM4 vw (mem_skewVIndepPairs_iff.mp hvw).2
  have hVp_card : (skewVIndepPairs M).card ≤ 124 * 124 := skewVIndepPairs_card_le M
  calc
    (skewBad2 Nn M).card ≤ (skewBad2Union Nn M).card :=
        Finset.card_le_card (skewBad2_sub Nn M)
    _ ≤ ∑ vw ∈ skewVIndepPairs M, (skewFiber2 Nn M vw).card := by
        dsimp only [skewBad2Union]
        exact @Finset.card_biUnion_le _ _ (Classical.decEq _) _ _
    _ ≤ ∑ _vw ∈ skewVIndepPairs M, 24 ^ Nn := Finset.sum_le_sum hfib_le
    _ = (skewVIndepPairs M).card * 24 ^ Nn := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (124 * 124) * 24 ^ Nn := Nat.mul_le_mul_right _ hVp_card

private lemma skewBad3_card (Nn M : ℕ) [Fact M.Prime] :
    (skewBad3 Nn M).card ≤ 48 ^ Nn := by
  let predT : (Fin 3 → ZMod M) → Bool := fun _ => true
  let L3 : Finset SkewCellTriple := Finset.univ.filter fun q : SkewCellTriple =>
    q.1 ∈ skewP1 ∧ q.2.1 ∈ skewP1 ∧ q.2.2 ∈ skewP1 ∧ (q.1.1, q.2.1.2.1, q.2.2.2.2) ∈ skewP1 ∧
    predT (fun i : Fin 3 =>
      if i = 0 then (q.2.1.1.1 : ZMod M) - q.1.1.1
      else if i = 1 then (q.2.1.2.1.1 : ZMod M) - q.1.2.1.1
      else (q.2.2.1.1 : ZMod M) - q.1.1.1) = true
  have hL3_card : L3.card ≤ 48 := by
    have hb := coord_triple_card_bound skewP1 skewP1_mem_ne0 predT 8 fun _ _ _ _ => by
      simp [predT]
    rw [skewP1_card] at hb; omega
  have himg : ∀ q ∈ skewBad3 Nn M, skewIso q ∈
      Finset.univ.filter (fun f : Fin Nn → SkewCellTriple => ∀ ℓ : Fin Nn, f ℓ ∈ L3) :=
    fun q hq => by
    have hqC := (mem_skewBad3_iff.mp hq).1.1
    rw [mem_skewBadCand_iff] at hqC
    rcases hqC with ⟨ht1, ht2, ht3, hcross, _⟩
    rw [skewPAll, Finset.mem_filter] at ht1 ht2 ht3 hcross
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht1.2 ℓ, ht2.2 ℓ, ht3.2 ℓ, hcross.2 ℓ, rfl⟩⟩
  calc
    (skewBad3 Nn M).card
        ≤ (Finset.univ.filter fun f : Fin Nn → SkewCellTriple => ∀ ℓ, f ℓ ∈ L3).card :=
          Finset.card_le_card_of_injOn skewIso himg (fun a _ b _ h => skewIso_inj h)
    _ ≤ L3.card ^ Nn := pi_filter_card_le L3
    _ ≤ 48 ^ Nn := Nat.pow_le_pow_left hL3_card Nn

private lemma skewBad3_rk3 (Nn M : ℕ) [Fact M.Prime] (hM4 : 4 < M)
    (q : SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) (hq : q ∈ skewBad3 Nn M) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Fin Nn, ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃ ∧
    ∀ a b c : ZMod M,
      a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ + c • skewColOf Nn M q ℓ₃ = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  classical
  rcases mem_skewBad3_iff.mp hq with ⟨⟨hqCand, hnot1⟩, hnot2⟩
  have hne0 : ∃ ℓ₁ : Fin Nn, skewColOf Nn M q ℓ₁ ≠ 0 := by
    by_contra hc; push Not at hc; exact skewNoRk0 Nn M hM4 q hqCand hc
  rcases hne0 with ⟨ℓ₁, hℓ₁⟩
  have hex2 : ∃ ℓ₂ : Fin Nn, ∀ c : ZMod M, skewColOf Nn M q ℓ₂ ≠ c • skewColOf Nn M q ℓ₁ := by
    by_contra hc; push Not at hc
    exact hnot1 (mem_skewBad1_iff.mpr ⟨hqCand, ℓ₁, hℓ₁, hc⟩)
  rcases hex2 with ⟨ℓ₂, hℓ₂⟩
  have hlin12 : ∀ a b : ZMod M,
      a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb0 : b = 0
    · subst hb0
      have : a • skewColOf Nn M q ℓ₁ = 0 := by simpa using hab
      rcases smul_eq_zero.mp this with rfl | h0
      · exact ⟨rfl, rfl⟩
      · exact absurd h0 hℓ₁
    · exfalso
      apply hℓ₂ (-b⁻¹ * a)
      ext i
      have hi := congr_fun hab i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hneg : b * skewColOf Nn M q ℓ₂ i = -(a * skewColOf Nn M q ℓ₁ i) :=
        eq_neg_of_add_eq_zero_right hi
      calc
        skewColOf Nn M q ℓ₂ i
            = b⁻¹ * (b * skewColOf Nn M q ℓ₂ i) := by
                rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
        _ = b⁻¹ * -(a * skewColOf Nn M q ℓ₁ i) := by rw [hneg]
        _ = (-b⁻¹ * a) * skewColOf Nn M q ℓ₁ i := by ring
  have h12_ne : ℓ₁ ≠ ℓ₂ := fun heq => by subst heq; exact hℓ₂ 1 (one_smul _ _).symm
  have hex3 : ∃ ℓ₃ : Fin Nn, ∀ a b : ZMod M,
      skewColOf Nn M q ℓ₃ ≠ a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ := by
    by_contra hc; push Not at hc
    exact hnot2 (mem_skewBad2_iff.mpr ⟨⟨hqCand, hnot1⟩, ℓ₁, ℓ₂, hℓ₁, hlin12, hc⟩)
  rcases hex3 with ⟨ℓ₃, hℓ₃⟩
  have h13_ne : ℓ₁ ≠ ℓ₃ := fun heq => by subst heq; exact hℓ₃ 1 0 (by simp)
  have h23_ne : ℓ₂ ≠ ℓ₃ := fun heq => by subst heq; exact hℓ₃ 0 1 (by simp)
  refine ⟨ℓ₁, ℓ₂, ℓ₃, h12_ne, h13_ne, h23_ne, fun a b c habc => ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    have hab : a • skewColOf Nn M q ℓ₁ + b • skewColOf Nn M q ℓ₂ = 0 := by simpa using habc
    obtain ⟨rfl, rfl⟩ := hlin12 a b hab
    exact ⟨rfl, rfl, rfl⟩
  · exfalso
    apply hℓ₃ (-c⁻¹ * a) (-c⁻¹ * b)
    ext i
    have hi := congr_fun habc i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hneg : c * skewColOf Nn M q ℓ₃ i =
        -(a * skewColOf Nn M q ℓ₁ i + b * skewColOf Nn M q ℓ₂ i) :=
      eq_neg_of_add_eq_zero_right hi
    calc
      skewColOf Nn M q ℓ₃ i
          = c⁻¹ * (c * skewColOf Nn M q ℓ₃ i) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      _ = c⁻¹ * -(a * skewColOf Nn M q ℓ₁ i + b * skewColOf Nn M q ℓ₂ i) := by rw [hneg]
      _ = (-c⁻¹ * a) * skewColOf Nn M q ℓ₁ i + (-c⁻¹ * b) * skewColOf Nn M q ℓ₂ i := by ring

end ClassicalBad

/-! ### Main Hashing Lemma (`exists_skew_indep_subset`) -/

private lemma exists_skew_indep_subset_aux (Nn M : ℕ) [Fact M.Prime] (hNn3 : 3 ≤ Nn)
    (hM_gt : 1000 * 2 ^ Nn < M) (B : Finset ℕ) (hB_lt : ∀ x ∈ B, 2 * x < M)
    (hB_ap : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + b = 2 * c → a = b ∧ b = c)
    (n : ℕ) (hnum : M ^ (Nn + 2) * (4 * 3 ^ n) ≤ 3 * (6 ^ Nn * B.card * M ^ Nn)) :
    ∃ I : Finset (SkewTriple Nn),
      3 ^ n ≤ I.card ∧
      (∀ t ∈ I, ∀ ℓ : Fin Nn, skewTensor3 (t.1 ℓ) (t.2.1 ℓ) (t.2.2 ℓ) ≠ 0) ∧
      (∀ t₁ ∈ I, ∀ t₂ ∈ I, ∀ t₃ ∈ I,
        (∀ ℓ : Fin Nn, skewTensor3 (t₁.1 ℓ) (t₂.2.1 ℓ) (t₃.2.2 ℓ) ≠ 0) →
        t₁ = t₂ ∧ t₂ = t₃) := by
  classical
  have hM4 : 4 < M := by
    have : 1 ≤ 2 ^ Nn := Nat.one_le_pow _ _ (by omega)
    omega
  have hK_card : Fintype.card (ZMod M) = M := ZMod.card M
  let B_mod : Finset (ZMod M) := B.image (Nat.cast : ℕ → ZMod M)
  have hB_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) B := fun a ha b hb hab => by
    have haM : a < M := by have := hB_lt a ha; omega
    have hbM : b < M := by have := hB_lt b hb; omega
    have hva := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM] at hva
    exact hva
  have hB_mod_card : B_mod.card = B.card := Finset.card_image_of_injOn hB_inj
  have hB_mod_ap : ∀ a ∈ B_mod, ∀ b ∈ B_mod, ∀ c ∈ B_mod,
      a + b = 2 * c → a = b ∧ b = c := by
    rintro a ha b hb c hc habc
    rcases Finset.mem_image.mp ha with ⟨a0, ha0B, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b0, hb0B, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c0, hc0B, rfl⟩
    have hsum_lt : a0 + b0 < M := by
      have := hB_lt a0 ha0B; have := hB_lt b0 hb0B; omega
    have h2c_lt : 2 * c0 < M := hB_lt c0 hc0B
    have hval := congrArg ZMod.val habc
    have hLHS : ((a0 : ZMod M) + (b0 : ZMod M)).val = a0 + b0 := by
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
    have hRHS : (2 * (c0 : ZMod M)).val = 2 * c0 := by
      rw [show (2 : ZMod M) * (c0 : ZMod M) = ((2 * c0 : ℕ) : ZMod M) by push_cast; ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt h2c_lt]
    rw [hLHS, hRHS] at hval
    rcases hB_ap a0 ha0B b0 hb0B c0 hc0B hval with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  let h1 : SkewParams Nn M → (Fin Nn → Fin 3) → ZMod M :=
    fun p x => p.2.1 + ∑ ℓ : Fin Nn, p.1 ℓ * (x ℓ).1
  let h2 : SkewParams Nn M → (Fin Nn → Fin 3) → ZMod M :=
    fun p y => p.2.2 + ∑ ℓ : Fin Nn, p.1 ℓ * (y ℓ).1
  let h3 : SkewParams Nn M → (Fin Nn → Fin 3) → ZMod M :=
    fun p z => (2 : ZMod M)⁻¹ * (p.2.1 + p.2.2 + ∑ ℓ : Fin Nn, p.1 ℓ * (3 - (z ℓ).1))
  have h2_ne0 : (2 : ZMod M) ≠ 0 := by
    intro h20
    have hv := congrArg ZMod.val h20
    rw [show (2 : ZMod M) = ((2 : ℕ) : ZMod M) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 2 < M), ZMod.val_zero] at hv
    omega
  have hsum_hash :
      ∀ p : SkewParams Nn M, ∀ t ∈ skewPAll Nn, h1 p t.1 + h2 p t.2.1 = 2 * h3 p t.2.2 := by
    intro p t ht
    rw [skewPAll, Finset.mem_filter] at ht
    have h3_eq : ∀ ℓ : Fin Nn,
        ((t.1 ℓ).1 : ZMod M) + ((t.2.1 ℓ).1 : ZMod M) = 3 - ((t.2.2 ℓ).1 : ZMod M) := fun ℓ => by
      have hp := (skewTensor3_support_props (t.1 ℓ) (t.2.1 ℓ) (t.2.2 ℓ)
        (skewP1_mem_ne0 _ (ht.2 ℓ))).1
      have hcast0 : (((t.1 ℓ).1 + (t.2.1 ℓ).1 + (t.2.2 ℓ).1 : ℕ) : ZMod M) = (3 : ZMod M) := by
        rw [hp]; norm_num
      push_cast at hcast0
      linear_combination hcast0
    dsimp only [h1, h2, h3]
    rw [mul_inv_cancel_left₀ h2_ne0]
    have hsum_d :
        (∑ ℓ : Fin Nn, p.1 ℓ * (t.1 ℓ).1) + ∑ ℓ : Fin Nn, p.1 ℓ * (t.2.1 ℓ).1 =
        ∑ ℓ : Fin Nn, p.1 ℓ * (3 - (t.2.2 ℓ).1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← mul_add, h3_eq ℓ]
    linear_combination hsum_d
  let Good : SkewParams Nn M → Finset (SkewTriple Nn) := fun p =>
    (skewPAll Nn).filter fun t => h1 p t.1 = h2 p t.2.1 ∧ h1 p t.1 ∈ B_mod
  have hGood_sum : ∑ p : SkewParams Nn M, (Good p).card = 6 ^ Nn * B.card * M ^ Nn := by
    have hswap :
        (∑ p : SkewParams Nn M, (Good p).card) =
        ∑ t ∈ skewPAll Nn, (Finset.univ.filter fun p : SkewParams Nn M =>
          h1 p t.1 = h2 p t.2.1 ∧ h1 p t.1 ∈ B_mod).card := by
      simp only [Good, Finset.card_filter]
      rw [Finset.sum_comm]
    have hfib : ∀ t ∈ skewPAll Nn,
        (Finset.univ.filter fun p : SkewParams Nn M =>
          h1 p t.1 = h2 p t.2.1 ∧ h1 p t.1 ∈ B_mod).card = B.card * M ^ Nn := fun t _ => by
      let φ : ((Fin Nn → ZMod M) × ZMod M) → SkewParams Nn M := fun db =>
        (db.1, db.2 - ∑ ℓ : Fin Nn, db.1 ℓ * (t.1 ℓ).1,
               db.2 - ∑ ℓ : Fin Nn, db.1 ℓ * (t.2.1 ℓ).1)
      have hinj : Function.Injective φ := fun x y hxy => by
        have hd : x.1 = y.1 := congrArg (fun p : SkewParams Nn M => p.1) hxy
        have hb0 := congrArg (fun p : SkewParams Nn M => p.2.1) hxy
        dsimp only [φ] at hb0
        rw [hd] at hb0
        exact Prod.ext hd (sub_left_injective hb0)
      have himg : (Finset.univ.filter fun p : SkewParams Nn M =>
          h1 p t.1 = h2 p t.2.1 ∧ h1 p t.1 ∈ B_mod) =
          ((Finset.univ : Finset (Fin Nn → ZMod M)) ×ˢ B_mod).map ⟨φ, hinj⟩ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨heq12, hmem⟩
          refine ⟨(p.1, h1 p t.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
          ext
          · rfl
          · dsimp only [φ, h1]; ring
          · dsimp only [φ]; rw [heq12]; dsimp only [h2]; ring
        · rintro ⟨db, hdb, rfl⟩
          have hb := (Finset.mem_product.mp hdb).2
          have eh1 : h1 (φ db) t.1 = db.2 := by dsimp only [h1, φ]; ring
          have eh2 : h2 (φ db) t.2.1 = db.2 := by dsimp only [h2, φ]; ring
          exact ⟨eh1.trans eh2.symm, eh1 ▸ hb⟩
      rw [himg, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hK_card, hB_mod_card, mul_comm]
    rw [hswap, Finset.sum_congr rfl hfib, Finset.sum_const, skewPAll_card, smul_eq_mul]
    ring
  let BadTriples : SkewParams Nn M → Finset (SkewTriple Nn × SkewTriple Nn × SkewTriple Nn) :=
    fun p => (skewBadCand Nn).filter fun q => q.1 ∈ Good p ∧ q.2.1 ∈ Good p ∧ q.2.2 ∈ Good p
  have hBad_params : ∀ q ∈ skewBadCand Nn, ∀ p : SkewParams Nn M, q ∈ BadTriples p →
      (∃ b ∈ B_mod, p.2.1 = b - ∑ ℓ : Fin Nn, p.1 ℓ * (q.1.1 ℓ).1 ∧
        p.2.2 = b - ∑ ℓ : Fin Nn, p.1 ℓ * (q.1.2.1 ℓ).1 ∧
        ∀ i : Fin 3, (∑ ℓ : Fin Nn, p.1 ℓ * skewColOf Nn M q ℓ i) = 0) := by
    intro q hqC p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hq1, hq2, hq3⟩
    have hcross := (mem_skewBadCand_iff.mp hqC).2.2.2.1
    rw [Finset.mem_filter] at hq1 hq2 hq3
    have h3_eq : h3 p q.2.2.2.2 = h1 p q.2.2.1 := by
      have hsum3 := hsum_hash p q.2.2 hq3.1
      rw [← hq3.2.1] at hsum3
      have : 2 * h1 p q.2.2.1 = 2 * h3 p q.2.2.2.2 := by linear_combination hsum3
      exact (mul_left_cancel₀ h2_ne0 this).symm
    have hcross_eq := hsum_hash p (q.1.1, q.2.1.2.1, q.2.2.2.2) hcross
    dsimp only at hcross_eq
    rw [← hq2.2.1, h3_eq] at hcross_eq
    obtain ⟨he12, he23⟩ := hB_mod_ap _ hq1.2.2 _ (hq2.2.1 ▸ hq2.2.2) _ hq3.2.2 hcross_eq
    refine ⟨h1 p q.1.1, hq1.2.2, ?_, ?_, ?_⟩
    · dsimp only [h1]; ring
    · rw [hq1.2.1]; dsimp only [h2]; ring
    · intro i
      have hdot1 : (∑ ℓ : Fin Nn, p.1 ℓ * ((q.2.1.1 ℓ).1 - (q.1.1 ℓ).1 : ZMod M)) = 0 := by
        have : h1 p q.2.1.1 - h1 p q.1.1 = 0 := sub_eq_zero.mpr he12.symm
        dsimp only [h1] at this
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linear_combination this
      have hdot2 :
          (∑ ℓ : Fin Nn, p.1 ℓ * ((q.2.1.2.1 ℓ).1 - (q.1.2.1 ℓ).1 : ZMod M)) = 0 := by
        have : h2 p q.2.1.2.1 - h2 p q.1.2.1 = 0 := by
          rw [← hq2.2.1, ← hq1.2.1, ← he12, sub_self]
        dsimp only [h2] at this
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linear_combination this
      have hdot3 : (∑ ℓ : Fin Nn, p.1 ℓ * ((q.2.2.1 ℓ).1 - (q.1.1 ℓ).1 : ZMod M)) = 0 := by
        have : h1 p q.2.2.1 - h1 p q.1.1 = 0 := sub_eq_zero.mpr (he12.trans he23).symm
        dsimp only [h1] at this
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linear_combination this
      fin_cases i
      · simpa [skewColOf] using hdot1
      · simpa [skewColOf] using hdot2
      · simpa [skewColOf] using hdot3
  have hBad_cover : ∀ q ∈ skewBadCand Nn,
      q ∈ skewBad1 Nn M ∨ q ∈ skewBad2 Nn M ∨ q ∈ skewBad3 Nn M := fun q hq => by
    by_cases h1b : q ∈ skewBad1 Nn M
    · exact Or.inl h1b
    · by_cases h2b : q ∈ skewBad2 Nn M
      · exact Or.inr (Or.inl h2b)
      · exact Or.inr (Or.inr (mem_skewBad3_iff.mpr ⟨⟨hq, h1b⟩, h2b⟩))
  have hBad_sum_le :
      (∑ p : SkewParams Nn M, (BadTriples p).card) ≤
        B.card * (124 * 12 ^ Nn * M ^ (Nn - 1) +
          124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3)) := by
    have hswap :
        (∑ p : SkewParams Nn M, (BadTriples p).card) =
        ∑ q ∈ skewBadCand Nn,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card := by
      simp only [BadTriples, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_
      simp [hq]
    have hfib_params : ∀ q ∈ skewBadCand Nn, ∀ m : ℕ,
        (Finset.univ.filter fun d : Fin Nn → ZMod M =>
          ∀ i : Fin 3, (∑ ℓ : Fin Nn, d ℓ * skewColOf Nn M q ℓ i) = 0).card ≤ M ^ m →
        (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card ≤
          B.card * M ^ m := fun q hq m hm => by
      let S_d := Finset.univ.filter fun d : Fin Nn → ZMod M =>
        ∀ i : Fin 3, (∑ ℓ : Fin Nn, d ℓ * skewColOf Nn M q ℓ i) = 0
      let φ : ((Fin Nn → ZMod M) × ZMod M) → SkewParams Nn M := fun db =>
        (db.1, db.2 - ∑ ℓ : Fin Nn, db.1 ℓ * (q.1.1 ℓ).1,
               db.2 - ∑ ℓ : Fin Nn, db.1 ℓ * (q.1.2.1 ℓ).1)
      have hinj : Function.Injective φ := fun x y hxy => by
        have hd : x.1 = y.1 := congrArg (fun p : SkewParams Nn M => p.1) hxy
        have hb0 := congrArg (fun p : SkewParams Nn M => p.2.1) hxy
        dsimp only [φ] at hb0; rw [hd] at hb0
        exact Prod.ext hd (sub_left_injective hb0)
      have himg : (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p) ⊆
          (S_d ×ˢ B_mod).map ⟨φ, hinj⟩ := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases hBad_params q hq p hp.2 with ⟨b, hbB, hc0, hc1, hdot⟩
        rw [Finset.mem_map]
        refine ⟨(p.1, b), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hdot⟩, hbB⟩, ?_⟩
        ext
        · rfl
        · exact hc0.symm
        · exact hc1.symm
      calc
        (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card
            ≤ ((S_d ×ˢ B_mod).map ⟨φ, hinj⟩).card := Finset.card_le_card himg
        _ = S_d.card * B_mod.card := by rw [Finset.card_map, Finset.card_product]
        _ = B.card * S_d.card := by rw [hB_mod_card, mul_comm]
        _ ≤ B.card * M ^ m := Nat.mul_le_mul_left _ hm
    have hpart :
        (∑ q ∈ skewBadCand Nn,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) ≤
        (∑ q ∈ skewBad1 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) +
        (∑ q ∈ skewBad2 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) +
        (∑ q ∈ skewBad3 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) := by
      have hdisj12 : Disjoint (skewBad1 Nn M) (skewBad2 Nn M) :=
        Finset.disjoint_left.mpr fun q hq1 hq2 => (mem_skewBad2_iff.mp hq2).1.2 hq1
      have hdisj123 : Disjoint (skewBad1 Nn M ∪ skewBad2 Nn M) (skewBad3 Nn M) :=
        Finset.disjoint_left.mpr fun q hq12 hq3 => by
          rcases Finset.mem_union.mp hq12 with hq1 | hq2
          · exact (mem_skewBad3_iff.mp hq3).1.2 hq1
          · exact (mem_skewBad3_iff.mp hq3).2 hq2
      have hsub_union : skewBadCand Nn ⊆ (skewBad1 Nn M ∪ skewBad2 Nn M) ∪ skewBad3 Nn M := by
        intro q hq
        rcases hBad_cover q hq with h1b | h2b | h3b
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1b)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2b)
        · exact Finset.mem_union_right _ h3b
      calc
        ∑ q ∈ skewBadCand Nn,
            (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card
            ≤ ∑ q ∈ (skewBad1 Nn M ∪ skewBad2 Nn M) ∪ skewBad3 Nn M,
                (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card :=
              Finset.sum_le_sum_of_subset hsub_union
        _ = (∑ q ∈ skewBad1 Nn M,
              (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) +
            (∑ q ∈ skewBad2 Nn M,
              (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) +
            (∑ q ∈ skewBad3 Nn M,
              (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) := by
            rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have hs1 :
        (∑ q ∈ skewBad1 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) ≤
        B.card * (124 * 12 ^ Nn * M ^ (Nn - 1)) := by
      have hterm : ∀ q ∈ skewBad1 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card ≤
            B.card * M ^ (Nn - 1) := fun q hq => by
        rcases mem_skewBad1_iff.mp hq with ⟨hqC, ℓ₁, hℓ₁, _⟩
        exact hfib_params q hqC (Nn - 1)
          (by simpa [hK_card] using dot_kernel_card_le_1 (skewColOf Nn M q) ℓ₁ hℓ₁)
      calc
        _ ≤ ∑ _q ∈ skewBad1 Nn M, B.card * M ^ (Nn - 1) := Finset.sum_le_sum hterm
        _ = (skewBad1 Nn M).card * (B.card * M ^ (Nn - 1)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (124 * 12 ^ Nn) * (B.card * M ^ (Nn - 1)) :=
            Nat.mul_le_mul_right _ (skewBad1_card Nn M hM4)
        _ = B.card * (124 * 12 ^ Nn * M ^ (Nn - 1)) := by ring
    have hs2 :
        (∑ q ∈ skewBad2 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) ≤
        B.card * (124 * 124 * 24 ^ Nn * M ^ (Nn - 2)) := by
      have hterm : ∀ q ∈ skewBad2 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card ≤
            B.card * M ^ (Nn - 2) := fun q hq => by
        rcases mem_skewBad2_iff.mp hq with ⟨⟨hqC, _⟩, ℓ₁, ℓ₂, _, hlin12, _⟩
        have hne : ℓ₁ ≠ ℓ₂ := fun heq => by
          subst heq; exact one_ne_zero (hlin12 1 (-1) (by simp)).1
        exact hfib_params q hqC (Nn - 2)
          (by simpa [hK_card] using dot_kernel_card_le_2 (skewColOf Nn M q) ℓ₁ ℓ₂ hne hlin12)
      calc
        _ ≤ ∑ _q ∈ skewBad2 Nn M, B.card * M ^ (Nn - 2) := Finset.sum_le_sum hterm
        _ = (skewBad2 Nn M).card * (B.card * M ^ (Nn - 2)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (124 * 124 * 24 ^ Nn) * (B.card * M ^ (Nn - 2)) :=
            Nat.mul_le_mul_right _ (skewBad2_card Nn M hM4)
        _ = B.card * (124 * 124 * 24 ^ Nn * M ^ (Nn - 2)) := by ring
    have hs3 :
        (∑ q ∈ skewBad3 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card) ≤
        B.card * (48 ^ Nn * M ^ (Nn - 3)) := by
      have hterm : ∀ q ∈ skewBad3 Nn M,
          (Finset.univ.filter fun p : SkewParams Nn M => q ∈ BadTriples p).card ≤
            B.card * M ^ (Nn - 3) := fun q hq => by
        have hqC := (mem_skewBad3_iff.mp hq).1.1
        rcases skewBad3_rk3 Nn M hM4 q hq with ⟨ℓ₁, ℓ₂, ℓ₃, h12, h13, h23, hlin⟩
        exact hfib_params q hqC (Nn - 3)
          (by simpa [hK_card] using
            dot_kernel_card_le_3 (skewColOf Nn M q) ℓ₁ ℓ₂ ℓ₃ h12 h13 h23 hlin)
      calc
        _ ≤ ∑ _q ∈ skewBad3 Nn M, B.card * M ^ (Nn - 3) := Finset.sum_le_sum hterm
        _ = (skewBad3 Nn M).card * (B.card * M ^ (Nn - 3)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 48 ^ Nn * (B.card * M ^ (Nn - 3)) := Nat.mul_le_mul_right _ (skewBad3_card Nn M)
        _ = B.card * (48 ^ Nn * M ^ (Nn - 3)) := by ring
    rw [hswap]
    calc
      _ ≤ _ + _ + _ := hpart
      _ ≤ B.card * (124 * 12 ^ Nn * M ^ (Nn - 1)) +
          B.card * (124 * 124 * 24 ^ Nn * M ^ (Nn - 2)) +
          B.card * (48 ^ Nn * M ^ (Nn - 3)) := by gcongr
      _ = _ := by ring
  have h4Bad_le : 4 * (∑ p : SkewParams Nn M, (BadTriples p).card) ≤
      ∑ p : SkewParams Nn M, (Good p).card := by
    have hM_bound1 : 1000 * 12 ^ Nn * M ^ (Nn - 1) ≤ 6 ^ Nn * M ^ Nn := by
      calc
        1000 * 12 ^ Nn * M ^ (Nn - 1)
            = 6 ^ Nn * (1000 * 2 ^ Nn) * M ^ (Nn - 1) := by
              rw [show (12 : ℕ) = 6 * 2 by norm_num, mul_pow]; ring
        _ ≤ 6 ^ Nn * M * M ^ (Nn - 1) := by gcongr
        _ = 6 ^ Nn * M ^ Nn := by
          rw [mul_assoc, show M * M ^ (Nn - 1) = M ^ ((Nn - 1) + 1) from (pow_succ' M _).symm,
            Nat.sub_add_cancel (by omega : 1 ≤ Nn)]
    have hM_bound2 : 1000000 * 24 ^ Nn * M ^ (Nn - 2) ≤ 6 ^ Nn * M ^ Nn := by
      have hM2_le : (1000 * 2 ^ Nn) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM_gt.le 2
      calc
        1000000 * 24 ^ Nn * M ^ (Nn - 2)
            = 6 ^ Nn * (1000 * 2 ^ Nn) ^ 2 * M ^ (Nn - 2) := by
              rw [show (24 : ℕ) = 6 * 4 by norm_num, mul_pow, show (4 : ℕ) = 2 ^ 2 by norm_num,
                ← pow_mul, mul_comm 2 Nn, pow_mul]; ring
        _ ≤ 6 ^ Nn * M ^ 2 * M ^ (Nn - 2) := by gcongr
        _ = 6 ^ Nn * M ^ Nn := by
          rw [mul_assoc, ← pow_add, show 2 + (Nn - 2) = Nn by omega]
    have hM_bound3 : 1000000000 * 48 ^ Nn * M ^ (Nn - 3) ≤ 6 ^ Nn * M ^ Nn := by
      have hM3_le : (1000 * 2 ^ Nn) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM_gt.le 3
      calc
        1000000000 * 48 ^ Nn * M ^ (Nn - 3)
            = 6 ^ Nn * (1000 * 2 ^ Nn) ^ 3 * M ^ (Nn - 3) := by
              rw [show (48 : ℕ) = 6 * 8 by norm_num, mul_pow, show (8 : ℕ) = 2 ^ 3 by norm_num,
                ← pow_mul, mul_comm 3 Nn, pow_mul]; ring
        _ ≤ 6 ^ Nn * M ^ 3 * M ^ (Nn - 3) := by gcongr
        _ = 6 ^ Nn * M ^ Nn := by
          rw [mul_assoc, ← pow_add, show 3 + (Nn - 3) = Nn by omega]
    have hscaled : 4000000000 * (124 * 12 ^ Nn * M ^ (Nn - 1) +
        124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3)) ≤
        1000000000 * (6 ^ Nn * M ^ Nn) := by
      calc
        4000000000 * (124 * 12 ^ Nn * M ^ (Nn - 1) +
            124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3))
            = 496000000 * (1000 * 12 ^ Nn * M ^ (Nn - 1)) +
              61504000 * (1000000 * 24 ^ Nn * M ^ (Nn - 2)) +
              4 * (1000000000 * 48 ^ Nn * M ^ (Nn - 3)) := by ring
        _ ≤ 496000000 * (6 ^ Nn * M ^ Nn) + 61504000 * (6 ^ Nn * M ^ Nn) +
            4 * (6 ^ Nn * M ^ Nn) := by gcongr
        _ ≤ 1000000000 * (6 ^ Nn * M ^ Nn) := by
          rw [← add_mul, ← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
    have hdiv : 4 * (B.card * (124 * 12 ^ Nn * M ^ (Nn - 1) +
        124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3))) ≤
        B.card * (6 ^ Nn * M ^ Nn) := by
      refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 1000000000)
      calc
        1000000000 * (4 * (B.card * (124 * 12 ^ Nn * M ^ (Nn - 1) +
            124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3))))
            = B.card * (4000000000 * (124 * 12 ^ Nn * M ^ (Nn - 1) +
              124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3))) := by ring
        _ ≤ B.card * (1000000000 * (6 ^ Nn * M ^ Nn)) := Nat.mul_le_mul_left B.card hscaled
        _ = 1000000000 * (B.card * (6 ^ Nn * M ^ Nn)) := by ring
    rw [hGood_sum]
    calc
      4 * ∑ p : SkewParams Nn M, (BadTriples p).card
          ≤ 4 * (B.card * (124 * 12 ^ Nn * M ^ (Nn - 1) +
            124 * 124 * 24 ^ Nn * M ^ (Nn - 2) + 48 ^ Nn * M ^ (Nn - 3))) :=
            Nat.mul_le_mul_left 4 hBad_sum_le
      _ ≤ B.card * (6 ^ Nn * M ^ Nn) := hdiv
      _ = 6 ^ Nn * B.card * M ^ Nn := by ring
  have hparams_card : Fintype.card (SkewParams Nn M) = M ^ (Nn + 2) := by
    simp [SkewParams, Fintype.card_prod, Fintype.card_fin, hK_card]
    ring
  have hnum_ge : 4 * (Fintype.card (SkewParams Nn M) * 3 ^ n) ≤
      3 * (∑ p : SkewParams Nn M, (Good p).card) := by
    calc
      4 * (Fintype.card (SkewParams Nn M) * 3 ^ n)
          = M ^ (Nn + 2) * (4 * 3 ^ n) := by rw [hparams_card]; ring
      _ ≤ 3 * (6 ^ Nn * B.card * M ^ Nn) := hnum
      _ = 3 * (∑ p : SkewParams Nn M, (Good p).card) := by rw [hGood_sum]
  have hex_p : ∃ p : SkewParams Nn M, 3 ^ n ≤ (Good p).card - (BadTriples p).card := by
    by_contra hall
    push Not at hall
    have hlt : ∀ p : SkewParams Nn M, (Good p).card < (BadTriples p).card + 3 ^ n := fun p => by
      have := hall p; omega
    have hsum_lt : (∑ p : SkewParams Nn M, (Good p).card) <
        ∑ p : SkewParams Nn M, ((BadTriples p).card + 3 ^ n) :=
      Finset.sum_lt_sum (fun p _ => (hlt p).le) ⟨(0, 0, 0), Finset.mem_univ _, hlt _⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    omega
  rcases hex_p with ⟨p, hp_card⟩
  let I : Finset (SkewTriple Nn) := Good p \ (BadTriples p).image Prod.fst
  have hI_card : 3 ^ n ≤ I.card := by
    have h1 : ((BadTriples p).image Prod.fst).card ≤ (BadTriples p).card := Finset.card_image_le
    have hsub_union : Good p ⊆ I ∪ (BadTriples p).image Prod.fst := fun t ht =>
      if h : t ∈ (BadTriples p).image Prod.fst then Finset.mem_union_right _ h
      else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, h⟩)
    have h2 : (Good p).card ≤ I.card + ((BadTriples p).image Prod.fst).card :=
      (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
    omega
  refine ⟨I, hI_card, ?_, ?_⟩
  · intro t ht ℓ
    have ht_P : t ∈ skewPAll Nn := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1
    exact skewP1_mem_ne0 _ ((Finset.mem_filter.mp ht_P).2 ℓ)
  · intro t₁ ht1 t₂ ht2 t₃ ht3 hcross
    by_contra hneq
    have hcross_P : (t₁.1, t₂.2.1, t₃.2.2) ∈ skewPAll Nn :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ℓ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (skewTensor3_ne_zero_iff _ _ _).mp (hcross ℓ)⟩⟩
    have ht1_g := (Finset.mem_sdiff.mp ht1).1
    have ht2_g := (Finset.mem_sdiff.mp ht2).1
    have ht3_g := (Finset.mem_sdiff.mp ht3).1
    have hcand : (t₁, t₂, t₃) ∈ skewBadCand Nn := by
      rw [mem_skewBadCand_iff]
      exact ⟨(Finset.mem_filter.mp ht1_g).1, (Finset.mem_filter.mp ht2_g).1,
        (Finset.mem_filter.mp ht3_g).1, hcross_P, hneq⟩
    have ht1_mem : t₁ ∈ (BadTriples p).image Prod.fst :=
      Finset.mem_image.mpr ⟨(t₁, t₂, t₃),
        Finset.mem_filter.mpr ⟨hcand, ht1_g, ht2_g, ht3_g⟩, rfl⟩
    exact (Finset.mem_sdiff.mp ht1).2 ht1_mem

/-! ### Main Asymptotic Restriction Theorem: `U_3 ≲ e₁ ∧ e₂ ∧ e₃` -/

/-- `U_3 ≲ e₁ ∧ e₂ ∧ e₃` via Behrend 3-AP-free hashing on the tight support of `e₁ ∧ e₂ ∧ e₃`. -/
theorem asympLe3_unit3_skewTensor3 : AsympLe3 (unitTensor3 3) skewTensor3 := by
  let s : ℕ → ℕ := fun n => Nat.sqrt n + 10
  let tB : ℕ → ℕ := s
  let dB : ℕ → ℕ := fun n => n / s n + 5
  let N : ℕ → ℕ := fun n => (tB n + 1) * dB n + 1
  have hNn : ∀ n : ℕ, n + 4 * s n + 6 ≤ N n := fun n => by
    set sn := s n
    set q := n / sn
    set r := n % sn
    have hdiv : sn * q + r = n := Nat.div_add_mod n sn
    have hmod : r < sn := Nat.mod_lt n (by dsimp only [sn, s]; omega)
    have hN_eq : N n = sn * q + 5 * sn + q + 6 := by
      change (sn + 1) * (q + 5) + 1 = sn * q + 5 * sn + q + 6
      ring
    calc
      n + 4 * s n + 6 = sn * q + r + 4 * sn + 6 := by rw [hdiv]
      _ ≤ sn * q + sn + 4 * sn + 6 := by omega
      _ = sn * q + 5 * sn + 6 := by ring
      _ ≤ sn * q + 5 * sn + 6 + q := Nat.le_add_right _ _
      _ = N n := by rw [hN_eq]; ring
  let f : ℕ → ℕ := fun n => N n - n
  refine ⟨f, ?_, fun n => ?_⟩
  · have hf_le : ∀ n : ℕ, f n ≤ 6 * Nat.sqrt n + 66 := fun n => by
      set sn := s n
      set q := n / sn
      set r := n % sn
      have hs_ge1 : Nat.sqrt n + 1 ≤ sn := by dsimp only [sn, s]; omega
      have hdiv_lt : q < sn := by
        calc
          q ≤ n / (Nat.sqrt n + 1) := Nat.div_le_div_left hs_ge1 (by omega)
          _ < Nat.sqrt n + 1 := Nat.div_lt_of_lt_mul (Nat.lt_succ_sqrt n)
          _ ≤ sn := hs_ge1
      have hdiv : sn * q + r = n := Nat.div_add_mod n sn
      have hN_eq : N n = sn * q + 5 * sn + q + 6 := by
        change (sn + 1) * (q + 5) + 1 = sn * q + 5 * sn + q + 6
        ring
      have hs_eq : sn = Nat.sqrt n + 10 := rfl
      have hN_le : N n ≤ n + 6 * Nat.sqrt n + 66 := by
        calc
          N n = sn * q + 5 * sn + q + 6 := hN_eq
          _ ≤ (sn * q + r) + 5 * sn + sn + 6 := by omega
          _ = n + 6 * sn + 6 := by rw [hdiv]; ring
          _ = n + 6 * Nat.sqrt n + 66 := by rw [hs_eq]; ring
      dsimp only [f]
      omega
    have h_top : Tendsto (fun n : ℕ => (6 * (Nat.sqrt n : ℝ) + 66) / (n : ℝ)) atTop (𝓝 0) := by
      have hinv_sqrt : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K0, hK0⟩ := exists_nat_gt ε⁻¹
        refine ⟨K0 * K0, fun n hn => ?_⟩
        have hKn : K0 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
        have hKpos : (0 : ℝ) < K0 := lt_of_lt_of_le (inv_pos.mpr hε) hK0.le
        have hsqrt_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) :=
          lt_of_lt_of_le hKpos (by exact_mod_cast hKn)
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hsqrt_pos)]
        calc
          ((Nat.sqrt n : ℝ)⁻¹) ≤ (K0 : ℝ)⁻¹ := inv_anti₀ hKpos (by exact_mod_cast hKn)
          _ < ε := (inv_lt_comm₀ hε hKpos).mp hK0
      have hle_dom : ∀ n : ℕ, 1 ≤ n →
          (6 * (Nat.sqrt n : ℝ) + 66) / (n : ℝ) ≤ 72 * (Nat.sqrt n : ℝ)⁻¹ := fun n hn1 => by
        have hs_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
        have hs_pos : (0 : ℝ) < (Nat.sqrt n : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.sqrt n)
        have hsq : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le n
        calc
          (6 * (Nat.sqrt n : ℝ) + 66) / (n : ℝ)
              ≤ (72 * (Nat.sqrt n : ℝ)) / (n : ℝ) := by
                gcongr
                have : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hs_ge1
                linarith
          _ ≤ (72 * (Nat.sqrt n : ℝ)) / ((Nat.sqrt n : ℝ) ^ 2) := by gcongr
          _ = 72 * (Nat.sqrt n : ℝ)⁻¹ := by field_simp [hs_pos.ne']
      have h_rhs : Tendsto (fun n : ℕ => 72 * (Nat.sqrt n : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv_sqrt.const_mul 72
      exact squeeze_zero' (Eventually.of_forall fun n => by positivity)
        (eventually_atTop.mpr ⟨1, hle_dom⟩) h_rhs
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h_top
    gcongr
    exact_mod_cast hf_le n
  · have hNn_le : n ≤ N n := by have := hNn n; omega
    rw [show n + f n = N n from Nat.add_sub_of_le hNn_le]
    let Nn := N n
    have hNn_ge3 : 3 ≤ Nn := by have := hNn n; omega
    let KB := 2 ^ tB n
    have hKB1 : 1 ≤ KB := Nat.one_le_pow _ _ (by omega)
    have hdB1 : 1 ≤ dB n := Nat.succ_le_succ (Nat.zero_le _)
    rcases exists_behrend_apFree (dB n) KB hdB1 hKB1 with ⟨B, hB_lt, hB_ap, hB_card⟩
    obtain ⟨M, hM_prime, hM_gt, hM_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (1000 * 2 ^ Nn) (by positivity)
    have h2x_lt : ∀ x ∈ B, 2 * x < M := fun x hx => by
      have hx1 := hB_lt x hx
      have hpow : (2 * KB) ^ dB n = 2 ^ ((tB n + 1) * dB n) := by
        dsimp only [KB]
        rw [show 2 * 2 ^ tB n = 2 ^ (tB n + 1) from (pow_succ' 2 (tB n)).symm, ← pow_mul]
      have h2N : 2 * 2 ^ ((tB n + 1) * dB n) = 2 ^ Nn := by
        dsimp only [Nn, N]
        exact (pow_succ' 2 _).symm
      omega
    have hnum_ge : M ^ (Nn + 2) * (4 * 3 ^ n) ≤ 3 * (6 ^ Nn * B.card * M ^ Nn) := by
      set sn := s n
      set q := n / sn
      set r := n % sn
      have hdiv : sn * q + r = n := Nat.div_add_mod n sn
      have hmod : r < sn := Nat.mod_lt n (by dsimp only [sn, s]; omega)
      have hdiv_lt : q < sn := by
        have hs_ge1 : Nat.sqrt n + 1 ≤ sn := by dsimp only [sn, s]; omega
        calc
          q ≤ n / (Nat.sqrt n + 1) := Nat.div_le_div_left hs_ge1 (by omega)
          _ < Nat.sqrt n + 1 := Nat.div_lt_of_lt_mul (Nat.lt_succ_sqrt n)
          _ ≤ sn := hs_ge1
      have ht_ge10 : 10 ≤ tB n := by dsimp only [tB, s]; omega
      have hdB_le : dB n + 1 ≤ tB n + 5 := by
        have hd_eq : dB n = q + 5 := rfl
        have ht_eq : tB n = sn := rfl
        omega
      have hexp_gap : 4 * tB n + 1 ≤ tB n * dB n - n := by
        have hmul : tB n * dB n = sn * q + 5 * sn := by
          change sn * (q + 5) = sn * q + 5 * sn
          ring
        have ht_eq : tB n = sn := rfl
        omega
      have hexp_N : Nn = n + (tB n * dB n - n) + (dB n + 1) := by
        have hmul : tB n * dB n = sn * q + 5 * sn := by
          change sn * (q + 5) = sn * q + 5 * sn
          ring
        have hle : n ≤ tB n * dB n := by omega
        have hNe : Nn = (tB n + 1) * dB n + 1 := rfl
        have hmul2 : (tB n + 1) * dB n + 1 = tB n * dB n + (dB n + 1) := by ring
        omega
      have h81_bound : 16000000 * (dB n + 1) * 4 ^ tB n ≤ 3 * 3 ^ (tB n * dB n - n) := by
        have h1 := asymp_numeric_ineq (tB n) ht_ge10
        have h3 : 9 * 81 ^ tB n = 3 * 3 ^ (4 * tB n + 1) := by
          rw [show 81 = 3 ^ 4 by norm_num, ← pow_mul, pow_succ]; ring
        have h4 : 3 ^ (4 * tB n + 1) ≤ 3 ^ (tB n * dB n - n) :=
          Nat.pow_le_pow_right (by omega) hexp_gap
        calc
          16000000 * (dB n + 1) * 4 ^ tB n
              ≤ 16000000 * (tB n + 5) * 4 ^ tB n := by gcongr
          _ ≤ 9 * 81 ^ tB n := h1
          _ = 3 * 3 ^ (4 * tB n + 1) := h3
          _ ≤ 3 * 3 ^ (tB n * dB n - n) := Nat.mul_le_mul_left 3 h4
      have h2pow_bound : 2 ^ (dB n + 1) ≤ 3 ^ (dB n + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hRHS_mul : 16000000 * 3 ^ n * 2 ^ (dB n + 1) * (dB n * KB ^ 2 + 1) ≤
          3 * 3 ^ Nn := by
        have hKB_sq : dB n * KB ^ 2 + 1 ≤ (dB n + 1) * 4 ^ tB n := by
          dsimp only [KB]
          rw [← pow_mul, mul_comm (tB n) 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
          have : 1 ≤ 4 ^ tB n := Nat.one_le_pow _ _ (by omega)
          nlinarith
        calc
          16000000 * 3 ^ n * 2 ^ (dB n + 1) * (dB n * KB ^ 2 + 1)
              ≤ 16000000 * 3 ^ n * 2 ^ (dB n + 1) * ((dB n + 1) * 4 ^ tB n) :=
                Nat.mul_le_mul_left _ hKB_sq
          _ = 3 ^ n * 2 ^ (dB n + 1) * (16000000 * (dB n + 1) * 4 ^ tB n) := by ring
          _ ≤ 3 ^ n * 3 ^ (dB n + 1) * (3 * 3 ^ (tB n * dB n - n)) := by gcongr
          _ = 3 * (3 ^ n * 3 ^ (tB n * dB n - n) * 3 ^ (dB n + 1)) := by ring
          _ = 3 * 3 ^ Nn := by rw [← pow_add, ← pow_add, ← hexp_N]
      have hexp_bound : 16000000 * 3 ^ n * 2 ^ Nn ≤ 3 * 3 ^ Nn * B.card := by
        have h2Nn_eq : 2 ^ Nn = 2 ^ (dB n + 1) * KB ^ (dB n) := by
          dsimp only [Nn, N, KB]
          rw [← pow_mul, ← pow_add]; congr 1; ring
        have hmul_KB : 16000000 * 3 ^ n * 2 ^ Nn * (dB n * KB ^ 2 + 1) ≤
            3 * 3 ^ Nn * B.card * (dB n * KB ^ 2 + 1) := by
          calc
            16000000 * 3 ^ n * 2 ^ Nn * (dB n * KB ^ 2 + 1)
                = (16000000 * 3 ^ n * 2 ^ (dB n + 1) * (dB n * KB ^ 2 + 1)) * KB ^ dB n := by
                  rw [h2Nn_eq]; ring
            _ ≤ (3 * 3 ^ Nn) * (B.card * (dB n * KB ^ 2 + 1)) := Nat.mul_le_mul hRHS_mul hB_card
            _ = 3 * 3 ^ Nn * B.card * (dB n * KB ^ 2 + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul_KB (by positivity)
      have hM2_le : 4 * M ^ 2 ≤ 16000000 * 4 ^ Nn := by
        have h1 := Nat.pow_le_pow_left hM_le 2
        calc
          4 * M ^ 2 ≤ 4 * (2 * (1000 * 2 ^ Nn)) ^ 2 := Nat.mul_le_mul_left 4 h1
          _ = 16000000 * 4 ^ Nn := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 Nn, pow_mul]; ring
      calc
        M ^ (Nn + 2) * (4 * 3 ^ n)
            = M ^ Nn * (3 ^ n * (4 * M ^ 2)) := by rw [pow_add]; ring
        _ ≤ M ^ Nn * (3 ^ n * (16000000 * 4 ^ Nn)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM2_le)
        _ = M ^ Nn * 2 ^ Nn * (16000000 * 3 ^ n * 2 ^ Nn) := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
        _ ≤ M ^ Nn * 2 ^ Nn * (3 * 3 ^ Nn * B.card) := Nat.mul_le_mul_left _ hexp_bound
        _ = 3 * (6 ^ Nn * B.card * M ^ Nn) := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
    obtain ⟨I, hI_card, hI_good, hI_indep⟩ :=
      @exists_skew_indep_subset_aux Nn M ⟨hM_prime⟩ hNn_ge3 hM_gt B h2x_lt hB_ap n hnum_ge
    let eI := I.equivFin
    let φ : Fin (3 ^ n) → SkewTriple Nn := fun r => (eI.symm (Fin.castLE hI_card r)).1
    have hφ_mem : ∀ r : Fin (3 ^ n), φ r ∈ I := fun r => (eI.symm (Fin.castLE hI_card r)).2
    have hφ_inj : Function.Injective φ := fun r₁ r₂ heq => by
      have hsub : eI.symm (Fin.castLE hI_card r₁) = eI.symm (Fin.castLE hI_card r₂) :=
        Subtype.ext heq
      have hcast := eI.symm.injective hsub
      exact Fin.ext (congrArg (Fin.val : Fin I.card → ℕ) hcast)
    let evalSkew : SkewTriple Nn → ℂ := fun t =>
      kronPow3 skewTensor3 Nn (finPowEquiv Nn 3 t.1) (finPowEquiv Nn 3 t.2.1)
        (finPowEquiv Nn 3 t.2.2)
    have heval_ne0 : ∀ t ∈ I, evalSkew t ≠ 0 := fun t ht => by
      dsimp only [evalSkew]; rw [kronPow3_eval]
      exact Finset.prod_ne_zero_iff.mpr fun ℓ _ => hI_good t ht ℓ
    let matA : Matrix (Fin (3 ^ n)) (Fin (3 ^ Nn)) ℂ := Matrix.of fun r i =>
      if i = finPowEquiv Nn 3 (φ r).1 then (evalSkew (φ r))⁻¹ else 0
    let matB : Matrix (Fin (3 ^ n)) (Fin (3 ^ Nn)) ℂ := Matrix.of fun r j =>
      if j = finPowEquiv Nn 3 (φ r).2.1 then 1 else 0
    let matC : Matrix (Fin (3 ^ n)) (Fin (3 ^ Nn)) ℂ := Matrix.of fun r k =>
      if k = finPowEquiv Nn 3 (φ r).2.2 then 1 else 0
    have hU : RestrictsTo3 (kronPow3 skewTensor3 Nn) (unitTensor3 (3 ^ n)) := by
      refine ⟨matA, matB, matC, ?_⟩
      ext r₁ r₂ r₃
      simp only [map3_apply, matA, matB, matC, Matrix.of_apply, unitTensor3_apply]
      rw [Finset.sum_eq_single (finPowEquiv Nn 3 (φ r₁).1)]
      · rw [Finset.sum_eq_single (finPowEquiv Nn 3 (φ r₂).2.1)]
        · rw [Finset.sum_eq_single (finPowEquiv Nn 3 (φ r₃).2.2)]
          · simp only [↓reduceIte, mul_one]
            by_cases hr : r₁ = r₂ ∧ r₂ = r₃
            · rcases hr with ⟨rfl, rfl⟩
              rw [ite_eq_left_iff.mpr fun h => absurd ⟨rfl, rfl⟩ h]
              exact inv_mul_cancel₀ (heval_ne0 _ (hφ_mem r₁))
            · have hnot : ¬ (φ r₁ = φ r₂ ∧ φ r₂ = φ r₃) := fun ⟨h1, h2⟩ =>
                hr ⟨hφ_inj h1, hφ_inj h2⟩
              have hzero : ∃ ℓ₀ : Fin Nn,
                  skewTensor3 ((φ r₁).1 ℓ₀) ((φ r₂).2.1 ℓ₀) ((φ r₃).2.2 ℓ₀) = 0 := by
                by_contra hall
                push Not at hall
                exact hnot (hI_indep _ (hφ_mem r₁) _ (hφ_mem r₂) _ (hφ_mem r₃) hall)
              rcases hzero with ⟨ℓ₀, hℓ₀⟩
              have hprod0 : kronPow3 skewTensor3 Nn (finPowEquiv Nn 3 (φ r₁).1)
                  (finPowEquiv Nn 3 (φ r₂).2.1) (finPowEquiv Nn 3 (φ r₃).2.2) = 0 := by
                rw [kronPow3_eval]
                exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) hℓ₀
              rw [hprod0, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hr]
          · intro k _ hk; simp [hk]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j _ hj; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hi
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
        simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hU.trans (equiv3_kronPow3_unitTensor3 3 n).2

end Papers.arxiv_2503_22633
