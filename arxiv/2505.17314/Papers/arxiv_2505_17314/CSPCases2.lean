module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPCases1

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Combinatorial Case Analysis (Part 2: Case 2 `β < 0` and Case 3 `β = 0`)

Formalizes Case 2 (`β < 0`: `Lemma 4.12`, `Lemma 4.13`, `Lemma 4.15`) and Case 3 (`β = 0`:
`Lemma 4.16`, `Lemma 4.17`) of `arXiv:2505.17314`, together with `0`-axiom counterexamples and
sharp repairs for the minor algebraic/threshold slips in `Lemma 4.12`, `Lemma 4.13`, and
`Lemma 4.16(2)`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Finset PaperLib PaperLib.BooleanFunction

/-! ### 4. Construction 2 (`β < 0`) and Case 2 Theorems (`Lemma 4.12` – `Lemma 4.15`) -/

/-- Intra-part triples `(i, {u_1, u_2}, u_3)` (`u_1 < u_2` in `V_i`, `u_3 ∈ V(G') \ {u_1, u_2}`)
for Construction 4.2 (`article.tex:692–696`), emitted in deterministic lexicographic order. -/
@[expose] def intraPartSymConstraints (φ : (Fin 3 → Bool) → Bool) (k n : ℕ) :
    List (CSPConstraint [ConstraintPred.mk 3 φ] (k * n)) :=
  (List.finRange k).flatMap fun i ↦
    (List.finRange n).flatMap fun v₁ ↦
      ((List.finRange n).filter fun v₂ ↦ decide (v₁.val < v₂.val)).flatMap fun v₂ ↦
        let u₁ := partiteVertexEquiv k n (i, v₁)
        let u₂ := partiteVertexEquiv k n (i, v₂)
        ((List.finRange (k * n)).filter fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
          symTripleConstraints φ u₁ u₂ u₃

/-- Nested `flatMap` expansion of `intraPartSymConstraints φ k n`. -/
theorem intraPartSymConstraints_eq (φ : (Fin 3 → Bool) → Bool) (k n : ℕ) :
    intraPartSymConstraints φ k n =
      (List.finRange k).flatMap fun i ↦
        (List.finRange n).flatMap fun v₁ ↦
          ((List.finRange n).filter fun v₂ ↦ decide (v₁.val < v₂.val)).flatMap fun v₂ ↦
            let u₁ := partiteVertexEquiv k n (i, v₁)
            let u₂ := partiteVertexEquiv k n (i, v₂)
            ((List.finRange (k * n)).filter fun u₃ ↦
              decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
              symTripleConstraints φ u₁ u₂ u₃ := rfl

/-- Construction 4.2 (`article.tex:692–696`): Case 2 (`β < 0`) CSP instance combining
`hypergraphSymConstraints φ (targetGraph φ G)` with `intraPartSymConstraints φ k n`. -/
@[expose, simps] def construction2Instance (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) : CSPInstance [ConstraintPred.mk 3 φ] where
  n := k * n
  constraints := hypergraphSymConstraints φ (targetGraph φ G) ++ intraPartSymConstraints φ k n

private lemma sum_intraPartSymConstraints_weightK (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (hk : 3 ≤ k) (hn : 2 ≤ n) {a : Fin (k * n) → Bool} (ha : IsWeightK k a) :
    let S := supportPartiteSet a
    let B := ∑ i : Fin k, (partCount S i).choose 2
    let c_intra : ℤ :=
      (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
      ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ
    ((intraPartSymConstraints φ k n).map fun c ↦
      boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
        (a ∘ c.vars))).sum =
      ((k - 2 : ℕ) : ℤ) * (B : ℤ) * symAlpha φ +
      (((k * (k - 1) * (n - 1) : ℕ) : ℤ) + ((k * n - 4 : ℕ) : ℤ) * (B : ℤ)) * symBeta φ +
      c_intra := by
  intro S B c_intra
  have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha
  have hkn4 : 4 ≤ k * n := by nlinarith
  have hsum_a : (∑ u : Fin (k * n), boolToInt (a u)) = (k : ℤ) := by
    have hterm : ∀ u : Fin (k * n), boolToInt (a u) = if a u = true then (1 : ℤ) else 0 :=
      fun u ↦ by cases a u <;> rfl
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, ha]
  -- Evaluate inner `u₃` sum for fixed `u₁ ≠ u₂`:
  have hinner_u3 : ∀ (u₁ u₂ : Fin (k * n)), u₁ ≠ u₂ →
      ((((List.finRange (k * n)).filter fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
          symTripleConstraints φ u₁ u₂ u₃).map fun c ↦
        boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
          (a ∘ c.vars))).sum =
      ((k - 2 : ℕ) : ℤ) * (boolToInt (a u₁) * boolToInt (a u₂)) * symAlpha φ +
      (((k * n + 2 * k - 6 : ℕ) : ℤ) * (boolToInt (a u₁) * boolToInt (a u₂)) +
        ((k - 1 : ℕ) : ℤ) * (boolToInt (a u₁) + boolToInt (a u₂) -
          2 * boolToInt (a u₁) * boolToInt (a u₂))) * symBeta φ +
      (((k * n - 3 : ℕ) : ℤ) * (boolToInt (a u₁) + boolToInt (a u₂)) + (k : ℤ)) * symGamma φ +
      ((k * n - 2 : ℕ) : ℤ) * symDelta φ := by
    intro u₁ u₂ hne12
    rw [List.map_flatMap, list_sum_flatMap]
    have hnodup := (List.nodup_finRange (k * n)).filter (fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂))
    have htoFinset : (((List.finRange (k * n)).filter fun u₃ ↦
        decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).toFinset) = (Finset.univ.erase u₁).erase u₂ := by
      ext u₃; simp [Finset.mem_erase, and_comm]
    rw [← list_sum_toFinset _ hnodup, htoFinset]
    have hev_each : ∀ u₃ ∈ (Finset.univ.erase u₁).erase u₂,
        ((symTripleConstraints φ u₁ u₂ u₃).map fun c ↦
          boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
            (a ∘ c.vars))).sum =
        symAlpha φ * (boolToInt (a u₁) * boolToInt (a u₂) * boolToInt (a u₃)) +
        symBeta φ * (boolToInt (a u₁) * boolToInt (a u₂) +
          (boolToInt (a u₁) + boolToInt (a u₂)) * boolToInt (a u₃)) +
        symGamma φ * (boolToInt (a u₁) + boolToInt (a u₂) + boolToInt (a u₃)) +
        symDelta φ := fun u₃ _ ↦ by
      rw [eval_symTripleConstraints]
      ring
    rw [Finset.sum_congr rfl hev_each]
    let R := (Finset.univ.erase u₁).erase u₂
    have hR_card : R.card = k * n - 2 := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ u₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin]
      omega
    have hR_sum : (∑ u₃ ∈ R, boolToInt (a u₃)) =
        (k : ℤ) - boolToInt (a u₁) - boolToInt (a u₂) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun u ↦ boolToInt (a u)) (Finset.mem_univ u₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase u₁) (fun u ↦ boolToInt (a u))
        (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ u₂⟩)
      rw [hsum_a] at h1
      dsimp only [R]
      linarith
    dsimp only [R] at hR_card hR_sum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hR_card, hR_sum,
      nsmul_eq_mul]
    have hk2_cast : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hk1_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hkn2_cast : ((k * n - 2 : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) - 2 := by
      have : 2 ≤ k * n := by omega
      rw [Nat.cast_sub this, Nat.cast_mul]; rfl
    have hkn3_cast : ((k * n - 3 : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) - 3 := by
      have : 3 ≤ k * n := by omega
      rw [Nat.cast_sub this, Nat.cast_mul]; rfl
    have hkn6_cast : ((k * n + 2 * k - 6 : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) + 2 * (k : ℤ) - 6 := by
      have : 6 ≤ k * n + 2 * k := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; rfl
    rw [hk2_cast, hk1_cast, hkn2_cast, hkn3_cast, hkn6_cast]
    cases a u₁ <;> cases a u₂ <;> simp only [boolToInt_false, boolToInt_true] <;> ring
  -- Sum over `v₁ < v₂` in `Fin n` for fixed `i : Fin k`
  have hpart_i : ∀ i : Fin k,
      let ki := partCount S i
      (((List.finRange n).flatMap fun v₁ ↦
        ((List.finRange n).filter fun v₂ ↦ decide (v₁.val < v₂.val)).flatMap fun v₂ ↦
          let u₁ := partiteVertexEquiv k n (i, v₁)
          let u₂ := partiteVertexEquiv k n (i, v₂)
          ((List.finRange (k * n)).filter fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
            symTripleConstraints φ u₁ u₂ u₃).map fun c ↦
        boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
          (a ∘ c.vars))).sum =
      ((k - 2 : ℕ) : ℤ) * (ki.choose 2 : ℤ) * symAlpha φ +
      (((k * n + 2 * k - 6 : ℕ) : ℤ) * (ki.choose 2 : ℤ) +
        ((k - 1 : ℕ) : ℤ) * ((ki : ℤ) * ((n : ℤ) - (ki : ℤ)))) * symBeta φ +
      (((k * n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (ki : ℤ) +
        (n.choose 2 : ℤ) * (k : ℤ)) * symGamma φ +
      (n.choose 2 : ℤ) * ((k * n - 2 : ℕ) : ℤ) * symDelta φ := by
    intro i ki
    rw [List.map_flatMap, list_sum_flatMap, ← list_sum_toFinset _ (List.nodup_finRange n)]
    have htoF_n : (List.finRange n).toFinset = Finset.univ := by ext v; simp
    rw [htoF_n]
    let ordPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      fun p : Fin n × Fin n ↦ p.1.val < p.2.val
    have hcollapse : (∑ v₁ : Fin n,
        ((((List.finRange n).filter fun v₂ ↦ decide (v₁.val < v₂.val)).flatMap fun v₂ ↦
          let u₁ := partiteVertexEquiv k n (i, v₁)
          let u₂ := partiteVertexEquiv k n (i, v₂)
          ((List.finRange (k * n)).filter fun u₃ ↦ decide (u₃ ≠ u₁ ∧ u₃ ≠ u₂)).flatMap fun u₃ ↦
            symTripleConstraints φ u₁ u₂ u₃).map fun c ↦
          boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
            (a ∘ c.vars))).sum) =
        ∑ p ∈ ordPairs,
          ((((List.finRange (k * n)).filter fun u₃ ↦
            decide (u₃ ≠ partiteVertexEquiv k n (i, p.1) ∧
              u₃ ≠ partiteVertexEquiv k n (i, p.2))).flatMap fun u₃ ↦
              symTripleConstraints φ (partiteVertexEquiv k n (i, p.1))
                (partiteVertexEquiv k n (i, p.2)) u₃).map fun c ↦
            boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
              (a ∘ c.vars))).sum := by
      simp_rw [List.map_flatMap, list_sum_flatMap]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      rw [← list_sum_toFinset _ ((List.nodup_finRange n).filter _), ← Finset.sum_filter]
      refine Finset.sum_congr (by ext v₂; simp) fun _ _ ↦ rfl
    rw [hcollapse]
    have hrew_p : ∀ p ∈ ordPairs,
        ((((List.finRange (k * n)).filter fun u₃ ↦
          decide (u₃ ≠ partiteVertexEquiv k n (i, p.1) ∧
            u₃ ≠ partiteVertexEquiv k n (i, p.2))).flatMap fun u₃ ↦
            symTripleConstraints φ (partiteVertexEquiv k n (i, p.1))
              (partiteVertexEquiv k n (i, p.2)) u₃).map fun c ↦
          boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
            (a ∘ c.vars))).sum =
        ((k - 2 : ℕ) : ℤ) *
          (boolToInt (a (partiteVertexEquiv k n (i, p.1))) *
            boolToInt (a (partiteVertexEquiv k n (i, p.2)))) * symAlpha φ +
        (((k * n + 2 * k - 6 : ℕ) : ℤ) *
            (boolToInt (a (partiteVertexEquiv k n (i, p.1))) *
              boolToInt (a (partiteVertexEquiv k n (i, p.2)))) +
          ((k - 1 : ℕ) : ℤ) *
            (boolToInt (a (partiteVertexEquiv k n (i, p.1))) +
              boolToInt (a (partiteVertexEquiv k n (i, p.2))) -
              2 * boolToInt (a (partiteVertexEquiv k n (i, p.1))) *
                boolToInt (a (partiteVertexEquiv k n (i, p.2))))) * symBeta φ +
        (((k * n - 3 : ℕ) : ℤ) *
            (boolToInt (a (partiteVertexEquiv k n (i, p.1))) +
              boolToInt (a (partiteVertexEquiv k n (i, p.2)))) + (k : ℤ)) * symGamma φ +
        ((k * n - 2 : ℕ) : ℤ) * symDelta φ := fun p hp ↦
      hinner_u3 _ _ fun hEq ↦ Nat.ne_of_lt (Finset.mem_filter.mp hp).2
        (congrArg Fin.val (congrArg Prod.snd ((partiteVertexEquiv k n).injective hEq)))
    rw [Finset.sum_congr rfl hrew_p]
    -- Compute the three elementary sums over `ordPairs`:
    -- (A) `ordPairs.card = n.choose 2`
    -- (B) `∑ p ∈ ordPairs, b(p.1) * b(p.2) = ki.choose 2`
    -- (C) `∑ p ∈ ordPairs, (b(p.1) + b(p.2)) = (n - 1) * ki`
    let b (v : Fin n) : ℤ := boolToInt (a (partiteVertexEquiv k n (i, v)))
    let T_ones := (Finset.univ : Finset (Fin n)).filter fun v ↦
      a (partiteVertexEquiv k n (i, v)) = true
    have hT_card : T_ones.card = ki := by
      dsimp only [T_ones, ki]; rw [partCount_eq]
      refine Finset.card_bij (fun v _ ↦ (i, v))
        (fun v hv ↦ Finset.mem_filter.mpr
          ⟨mem_supportPartiteSet.mpr (Finset.mem_filter.mp hv).2, rfl⟩)
        (fun _ _ _ _ h ↦ congrArg Prod.snd h)
        (fun p hp ↦ ⟨p.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have hp1 := (Finset.mem_filter.mp hp).2
            have hpS := mem_supportPartiteSet.mp (Finset.mem_filter.mp hp).1
            rwa [← p.eta, hp1] at hpS⟩, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩)
    have hki_le_n : ki ≤ n := hT_card ▸ (Finset.card_le_univ T_ones).trans_eq (Fintype.card_fin n)
    -- Bijection `ordPairs_of A : {p : Fin n × Fin n | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2} ≃
    -- A.powersetCard 2`
    have hord_pow2 : ∀ (A : Finset (Fin n)),
        #(ordPairs.filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A) = A.card.choose 2 := fun A ↦ by
      rw [← Finset.card_powersetCard]
      refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
      · rintro ⟨x, y⟩ hp
        obtain ⟨hp_ord, hxA, hyA⟩ := Finset.mem_filter.mp hp
        have hlt := (Finset.mem_filter.mp hp_ord).2
        have hne : x ≠ y := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
        refine Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, Finset.card_pair hne⟩
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hxA
        · rw [Finset.mem_singleton.mp hz']; exact hyA
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hEq
        have hlt₁ : x₁.val < y₁.val := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hlt₂ : x₂.val < y₂.val := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        have hm₁ : x₁ ∈ ({x₂, y₂} : Finset _) := hEq ▸ Finset.mem_insert_self x₁ _
        have hm₂ : y₁ ∈ ({x₂, y₂} : Finset _) :=
          hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
        rcases Finset.mem_insert.mp hm₁ with rfl | hx₁_y₂
        · rcases Finset.mem_insert.mp hm₂ with hy₁_x₁ | hy₁_y₂
          · omega
          · exact Prod.ext rfl (Finset.mem_singleton.mp hy₁_y₂)
        · have hx₁_eq := Finset.mem_singleton.mp hx₁_y₂
          subst hx₁_eq
          rcases Finset.mem_insert.mp hm₂ with rfl | hy₁_eq
          · omega
          · have := Finset.mem_singleton.mp hy₁_eq; subst this; omega
      · intro Q hQ
        obtain ⟨hQA, hQ2⟩ := Finset.mem_powersetCard.mp hQ
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hQ2
        have hxA := hQA (Finset.mem_insert_self x {y})
        have hyA := hQA (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rcases lt_or_gt_of_ne (fun h : x.val = y.val ↦ hxy (Fin.ext h)) with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨by simp, hlt⟩, hxA, hyA⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨by simp, hgt⟩, hyA, hxA⟩, Finset.pair_comm y x⟩
    have hcard_ord : ordPairs.card = n.choose 2 := by
      have h := hord_pow2 Finset.univ
      simpa [Fintype.card_fin] using h
    have hprod_sum : (∑ p ∈ ordPairs, b p.1 * b p.2) = (ki.choose 2 : ℤ) := by
      have hterm : ∀ p ∈ ordPairs, b p.1 * b p.2 =
          if p.1 ∈ T_ones ∧ p.2 ∈ T_ones then (1 : ℤ) else 0 := fun p _ ↦ by
        dsimp only [b, T_ones]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases a (partiteVertexEquiv k n (i, p.1)) <;>
          cases a (partiteVertexEquiv k n (i, p.2)) <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        hord_pow2 T_ones, hT_card]
    have hlin_sum : (∑ p ∈ ordPairs, (b p.1 + b p.2)) = ((n - 1 : ℕ) : ℤ) * (ki : ℤ) := by
      -- Notice `∑_{x < y} (b x + b y) + ∑_{x > y} 0`: by swapping `(x, y) ↔ (y, x)`,
      -- `∑_{x < y} (b x + b y) = ∑_{x ≠ y} b x = ∑_x (n - 1) * b x = (n - 1) * ki`!
      have hsym : (∑ p ∈ ordPairs, b p.2) =
          ∑ p ∈ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
            (fun p : Fin n × Fin n ↦ p.2.val < p.1.val), b p.1 :=
        Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hp).2⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hq).2⟩,
            rfl⟩)
          (fun _ _ ↦ rfl)
      rw [Finset.sum_add_distrib, hsym]
      let gtPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
        fun p : Fin n × Fin n ↦ p.2.val < p.1.val
      change (∑ p ∈ ordPairs, b p.1) + (∑ p ∈ gtPairs, b p.1) = _
      have hdisj_og : Disjoint ordPairs gtPairs :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [← Finset.sum_union hdisj_og]
      have hun_ne : ordPairs ∪ gtPairs =
          ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 := by
        ext ⟨x, y⟩
        simp only [ordPairs, gtPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, and_self, true_and]
        exact ⟨fun h ↦ by rcases h with h | h <;> exact fun hEq ↦ by subst hEq; omega,
          fun h ↦ lt_or_gt_of_ne fun hv ↦ h (Fin.ext hv)⟩
      rw [hun_ne, Finset.sum_filter, Finset.sum_product]
      have hrow : ∀ x : Fin n, (∑ y : Fin n, if x ≠ y then b x else 0) =
          ((n - 1 : ℕ) : ℤ) * b x := fun x ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hf : Finset.univ.filter (x ≠ ·) = Finset.univ.erase x := by
          ext y; simp [Finset.mem_erase, ne_comm]
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun x _ ↦ hrow x, ← Finset.mul_sum]
      congr 1
      have hsum_b : (∑ x : Fin n, b x) = (T_ones.card : ℤ) := by
        have hbt : ∀ x : Fin n, b x = if x ∈ T_ones then (1 : ℤ) else 0 := fun x ↦ by
          dsimp only [b, T_ones]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases a (partiteVertexEquiv k n (i, x)) <;> simp
        rw [Finset.sum_congr rfl fun x _ ↦ hbt x, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_b, hT_card]
    -- Assemble all four coefficients for part `i`!
    have hsplit : ∀ p ∈ ordPairs,
        ((k - 2 : ℕ) : ℤ) * (b p.1 * b p.2) * symAlpha φ +
        (((k * n + 2 * k - 6 : ℕ) : ℤ) * (b p.1 * b p.2) +
          ((k - 1 : ℕ) : ℤ) * (b p.1 + b p.2 - 2 * b p.1 * b p.2)) * symBeta φ +
        (((k * n - 3 : ℕ) : ℤ) * (b p.1 + b p.2) + (k : ℤ)) * symGamma φ +
        ((k * n - 2 : ℕ) : ℤ) * symDelta φ =
        (((k - 2 : ℕ) : ℤ) * symAlpha φ +
          (((k * n + 2 * k - 6 : ℕ) : ℤ) - 2 * ((k - 1 : ℕ) : ℤ)) * symBeta φ) * (b p.1 * b p.2) +
        (((k - 1 : ℕ) : ℤ) * symBeta φ + ((k * n - 3 : ℕ) : ℤ) * symGamma φ) * (b p.1 + b p.2) +
        ((k : ℤ) * symGamma φ + ((k * n - 2 : ℕ) : ℤ) * symDelta φ) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, hcard_ord, hprod_sum, hlin_sum,
      nsmul_eq_mul]
    have hki_sq : 2 * (ki.choose 2 : ℤ) = (ki : ℤ) * ((ki : ℤ) - 1) := by
      have h2 := Nat.choose_two_right ki
      have hmul : 2 * ki.choose 2 = ki * (ki - 1) := by
        rw [h2]; exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self ki).two_dvd)
      rcases hki_eq : ki with _ | ki'
      · simp
      · rw [hki_eq] at hmul
        have hm' : 2 * (ki' + 1).choose 2 = (ki' + 1) * ki' := by simpa using hmul
        have hcast : ((2 * (ki' + 1).choose 2 : ℕ) : ℤ) = (((ki' + 1) * ki' : ℕ) : ℤ) :=
          congrArg Nat.cast hm'
        push_cast at hcast ⊢
        linarith
    have hn1_c : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hn1_c]
    linear_combination -(((k - 1 : ℕ) : ℤ) * symBeta φ) * hki_sq
  -- Finally sum `hpart_i` over `i : Fin k`!
  dsimp only [intraPartSymConstraints]
  rw [List.map_flatMap, list_sum_flatMap, ← list_sum_toFinset _ (List.nodup_finRange k)]
  have htoF_k : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  rw [htoF_k, Finset.sum_congr rfl fun i _ ↦ hpart_i i]
  have hsum_ki : (∑ i : Fin k, (partCount S i : ℤ)) = (k : ℤ) := by
    rw [← Nat.cast_sum, sum_partCount, hScard]
  have hsum_ki_n_sub : (∑ i : Fin k, (partCount S i : ℤ) * ((n : ℤ) - (partCount S i : ℤ))) =
      (k : ℤ) * ((n : ℤ) - 1) - 2 * (B : ℤ) := by
    have hsq_each : ∀ i : Fin k,
        (partCount S i : ℤ) * ((n : ℤ) - (partCount S i : ℤ)) =
          ((n : ℤ) - 1) * (partCount S i : ℤ) - 2 * ((partCount S i).choose 2 : ℤ) := fun i ↦ by
      set ki := partCount S i
      have hmul : 2 * ki.choose 2 = ki * (ki - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ki).two_dvd
      rcases ki with _ | ki'
      · simp
      · have hm' : 2 * (ki' + 1).choose 2 = (ki' + 1) * ki' := by simpa using hmul
        have hcast : ((2 * (ki' + 1).choose 2 : ℕ) : ℤ) = (((ki' + 1) * ki' : ℕ) : ℤ) :=
          congrArg Nat.cast hm'
        push_cast at hcast ⊢
        linarith
    rw [Finset.sum_congr rfl fun i _ ↦ hsq_each i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_ki]
    dsimp only [B]; push_cast; ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB_cast : (∑ x : Fin k, ((partCount S x).choose 2 : ℤ)) = (B : ℤ) := by
    dsimp only [B]; push_cast; rfl
  rw [hB_cast, hsum_ki, hsum_ki_n_sub]
  dsimp only [c_intra]
  have hn1_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hk1_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hkn4_cast : ((k * n - 4 : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) - 4 := by
    rw [Nat.cast_sub hkn4, Nat.cast_mul]; rfl
  have hkn6_cast : ((k * n + 2 * k - 6 : ℕ) : ℤ) = (k : ℤ) * (n : ℤ) + 2 * (k : ℤ) - 6 := by
    have : 6 ≤ k * n + 2 * k := by omega
    rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; rfl
  push_cast
  rw [hn1_cast, hk1_cast, hkn4_cast, hkn6_cast]
  ring

/-- Sharp repair of Lemma 4.12 (`article.tex:698–708`): exact evaluation of
`construction2Instance φ G` on any weight-`k` assignment `a` (`3 < k`, `2 ≤ n`), with exact
`(k - 2) * ∑ \binom{k_i}{2}` in the `α`-term and `(k * n - 4 - λ) * ∑ \binom{k_i}{2}` in the
`β`-term. -/
theorem case2_eval_any_weightK (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hn : 2 ≤ n) (hα : symAlpha φ ≠ 0)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    let G' := targetGraph φ G
    let lam := targetLambda φ k n μ
    let deg1 := lam * (k - 1) * n / 2
    let c₂ : ℤ :=
      (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ +
      (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
      ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ
    ∀ {a : Fin (k * n) → Bool}, IsWeightK k a →
      let S := supportPartiteSet a
      let B := ∑ i : Fin k, (partCount S i).choose 2
      (((construction2Instance φ G).eval a : ℤ)) =
        ((inducedEdges G' S : ℤ) + ((k - 2 : ℕ) : ℤ) * (B : ℤ)) * symAlpha φ +
        (((k.choose 2 : ℤ) * (lam : ℤ) + ((k * (k - 1) * (n - 1) : ℕ) : ℤ)) +
          (((k * n - 4 : ℕ) : ℤ) - (lam : ℤ)) * (B : ℤ)) * symBeta φ + c₂ := by
  intro G' lam deg1 c₂ a ha S B
  have hReg' := (obs_regularity_targetGraph φ hk hα hG).1
  have h1 := eval_hypergraphSymConstraints_weightK φ (by omega) hReg' ha
  have h2 := sum_intraPartSymConstraints_weightK φ (by omega) hn ha
  have happ : (((construction2Instance φ G).eval a : ℤ)) =
      (((CSPInstance.mk (k * n) (hypergraphSymConstraints φ G')).eval a : ℤ)) +
      ((intraPartSymConstraints φ k n).map fun c ↦
        boolToInt ((([ConstraintPred.mk 3 φ] : ConstraintFamily)[c.predIdx]).pred
          (a ∘ c.vars))).sum := by
    rw [CSPInstance.eval_cast_eq_sum (construction2Instance φ G) a,
      CSPInstance.eval_cast_eq_sum
        (CSPInstance.mk (k * n) (hypergraphSymConstraints φ G')) a]
    dsimp only [construction2Instance, G']
    rw [List.map_append, List.sum_append]
  have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha
  have hsum : (∑ i : Fin k, partCount S i) = k := (sum_partCount S).trans hScard
  have hid := sum_pair_mul_add_sum_choose_two (partCount S)
  rw [hsum] at hid
  have hid_int : (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
      ∏ i ∈ p, (partCount S i : ℤ)) = (k.choose 2 : ℤ) - (B : ℤ) := by
    have hcast := congrArg (Nat.cast (R := ℤ)) hid
    push_cast at hcast
    dsimp only [B]; push_cast; linarith
  dsimp only [S, B, G', lam, deg1, c₂] at h1 h2 happ ⊢
  rw [happ, h1, h2, hid_int]
  ring

/-- Counterexample to the literal `1 * ∑ \binom{k_i}{3}` and `\binom{k_i}{2}(kn - 2)` coefficients
in Lemma 4.12 (`article.tex:702–705`) and Lemma 4.16(2) (`article.tex:863–865`): at `k = 4 > 3`,
`n = 3`, `G = empty` (`μ = 0`), with `φ = and3` (`charDeg = 3, symAlpha = 6, symBeta = 0,
symGamma = 0, symDelta = 0`), comparing the `4`-partite assignment `(1, 1, 1, 1)` (`Φ = 0`) against
`(3, 1, 0, 0)` (`\binom{3}{2} * (4 - 2) = 6` triples, `Φ = 6 * 6 = 36`), the literal formula
`m(S) + ∑ \binom{k_i}{3} + ∑ (\binom{k_i}{2} k_j + \binom{k_j}{2} k_i) = 0 + 1 + 3 = 4` predicts
`Φ(a') - Φ(a) = 4 * 6 = 24 ≠ 36` (missing `2 * \binom{3}{3} * 6 = 12`). -/
theorem lemma_4_12_and_4_16_literal_counterexample :
    ∃ (k n : ℕ) (φ : (Fin 3 → Bool) → Bool) (G : PartiteHypergraph 3 k (Fin n))
      (a a' : Fin (k * n) → Bool),
      3 < k ∧ 2 ≤ n ∧ charDeg φ = 3 ∧ symBeta φ = 0 ∧ 0 < symAlpha φ ∧
      G.IsRegular 0 ∧ IsKPartiteAssignment a ∧ IsWeightK k a' ∧
      let S' := supportPartiteSet a'
      (((construction2Instance φ G).eval a' : ℤ)) - (((construction2Instance φ G).eval a : ℤ)) ≠
        symAlpha φ * ((inducedEdges (targetGraph φ G) S' : ℤ) +
          (∑ i : Fin k, ((partCount S' i).choose 3 : ℤ)) +
          (∑ p ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
            ∑ i ∈ p, ∑ j ∈ p.erase i, ((partCount S' i).choose 2 : ℤ) * (partCount S' j : ℤ))) := by
  let φ : (Fin 3 → Bool) → Bool := fun x ↦ x 0 && x 1 && x 2
  let G : PartiteHypergraph 3 4 (Fin 3) :=
    { edges := ∅
      edge_card := fun _ h ↦ absurd h (Finset.notMem_empty _)
      partite := fun _ h ↦ absurd h (Finset.notMem_empty _) }
  let a : Fin (4 * 3) → Bool := aBasePartite 4 3 (by decide)
  let S' : Finset (Fin 4 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0)}
  let a' : Fin (4 * 3) → Bool := fun u ↦ decide ((partiteVertexEquiv 4 3).symm u ∈ S')
  have hS'_supp : supportPartiteSet a' = S' := by ext p; simp [a']
  have hS'_card : S'.card = 4 := by decide
  have ha : IsKPartiteAssignment a := isKPartiteAssignment_aBasePartite 4 3 (by decide)
  have ha'_wt : IsWeightK 4 a' :=
    (isWeightK_iff_card_supportPartiteSet a').mpr (hS'_supp ▸ hS'_card)
  have hReg : G.IsRegular 0 := fun _ _ _ ↦ by simp [TauCeti.UniformHypergraph.codegree_def, G]
  have hα : symAlpha φ = 6 := by decide
  have hβ : symBeta φ = 0 := by decide
  refine ⟨4, 3, φ, G, a, a', by decide, by decide, by rw [charDeg_eq_sup]; decide,
    hβ, by rw [hα]; decide, hReg, ha, ha'_wt, ?_⟩
  have hev_a := case2_eval_any_weightK φ (by decide : 3 < 4) (by decide : 2 ≤ 3)
    (by rw [hα]; decide) hReg ha.1
  have hev_a' := case2_eval_any_weightK φ (by decide : 3 < 4) (by decide : 2 ≤ 3)
    (by rw [hα]; decide) hReg ha'_wt
  have htg : targetGraph φ G = G := ite_eq_left (by rw [hα]; decide)
  have hm0_a : inducedEdges G (supportPartiteSet a) = 0 := inducedEdges_empty G rfl _
  have hm0_a' : inducedEdges G S' = 0 := inducedEdges_empty G rfl _
  have hBa : (∑ i : Fin 4, (partCount (supportPartiteSet a) i).choose 2) = 0 := by
    have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha.1).mp ha
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; decide
  have hBa' : (∑ i : Fin 4, (partCount S' i).choose 2) = 3 := by decide
  have hrhs_lit :
      ((∑ i : Fin 4, ((partCount S' i).choose 3 : ℤ)) +
        (∑ p ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          ∑ i ∈ p, ∑ j ∈ p.erase i, ((partCount S' i).choose 2 : ℤ) * (partCount S' j : ℤ))) =
      4 := by decide
  have hrhs0 : (0 : ℤ) + (∑ i : Fin 4, ((partCount S' i).choose 3 : ℤ)) +
      (∑ p ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∑ i ∈ p, ∑ j ∈ p.erase i, ((partCount S' i).choose 2 : ℤ) * (partCount S' j : ℤ)) = 4 := by
    rw [zero_add]; exact hrhs_lit
  dsimp only at hev_a hev_a' ⊢
  rw [htg, hα, hβ, hm0_a, hBa] at hev_a
  rw [htg, hα, hβ, hS'_supp, hm0_a', hBa'] at hev_a'
  rw [hev_a', hev_a, htg, hS'_supp, hm0_a', hα]
  push_cast
  rw [hrhs0]
  norm_num

/-- In any `k`-partite `3`-uniform `(2, λ)`-regular hypergraph `H` (`3 ≤ k`, `1 ≤ n`),
`lam ≤ (k - 2) * n`. -/
theorem regular3_lam_le {k n lam : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    {H : PartiteHypergraph 3 k (Fin n)} (hH : H.IsRegular lam) :
    lam ≤ (k - 2) * n := by
  let v0 : Fin n := ⟨0, hn⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h01 : (i0, v0) ≠ (i1, v0) := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg (fun p ↦ p.1.val) h
    omega
  let S0 : Finset (Fin k × Fin n) := {(i0, v0), (i1, v0)}
  have hS0_part : IsPartiteSubset S0 := fun x hx y hy h1 ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · rfl
    · rw [Finset.mem_singleton.mp hy'] at h1; exfalso; exact h01 (Prod.ext h1 rfl)
    · rw [Finset.mem_singleton.mp hx'] at h1; exfalso; exact h01 (Prod.ext h1.symm rfl)
    · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']
  have hsum := H.codegree_add_compl_codegree_fintype (by decide : 1 ≤ 3)
    (Finset.card_pair h01) hS0_part
  have hcodeg : H.toUniformHypergraph.codegree S0 = lam := hH S0 (Finset.card_pair h01) hS0_part
  have hsub : k - (3 - 1) = k - 2 := rfl
  rw [hcodeg, Fintype.card_fin, hsub] at hsum
  omega

private lemma case2_arith_helper {A C D B_int M X : ℤ}
    (hC0 : 0 ≤ C) (hB1 : 1 ≤ B_int) (hgain : A + C < D)
    (hm : -C ≤ M) (hX : X ≤ B_int * A) :
    0 < M - X + B_int * D := by
  nlinarith

/-- Sharp thresholded repair of Lemma 4.13 (`article.tex:754–823`): in Case 2 (`symBeta φ < 0`,
`symAlpha φ ≠ 0`, `3 < k`), whenever `2 * n > 4 + (k - 2 + k.choose 3) * (symAlpha φ).natAbs`,
every `k`-partite assignment `a` strictly beats every non-`k`-partite weight-`k` assignment `a'`
(without even requiring `0 < μ < (k - 2) * n`!). -/
theorem case2_kPartite_gt_nonPartite (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) (hβ : symBeta φ < 0)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ)
    (hthresh : (4 : ℤ) + ((k - 2 + k.choose 3 : ℕ) : ℤ) * |symAlpha φ| < 2 * (n : ℤ))
    {a a' : Fin (k * n) → Bool} (ha : IsKPartiteAssignment a) (ha'_wt : IsWeightK k a')
    (ha'_non : ¬ IsKPartiteAssignment a') :
    (construction2Instance φ G).eval a' < (construction2Instance φ G).eval a := by
  have hn : 2 ≤ n := by
    have : 0 ≤ ((k - 2 + k.choose 3 : ℕ) : ℤ) * |symAlpha φ| := by positivity
    omega
  have hev_a := case2_eval_any_weightK φ hk hn hα hG ha.1
  have hev_a' := case2_eval_any_weightK φ hk hn hα hG ha'_wt
  let G' := targetGraph φ G
  let lam := targetLambda φ k n μ
  have hReg' := (obs_regularity_targetGraph φ hk hα hG).1
  have hlam_le : lam ≤ (k - 2) * n := regular3_lam_le (by omega) (by omega) hReg'
  have hkn4_ge : (2 * (n : ℤ) - 4) ≤ ((k * n - 4 : ℕ) : ℤ) - (lam : ℤ) := by
    have hkn4 : 4 ≤ k * n := by nlinarith
    have h4c : ((4 : ℕ) : ℤ) = 4 := rfl
    rw [Nat.cast_sub hkn4, Nat.cast_mul, h4c]
    have hlam_int : (lam : ℤ) ≤ ((k : ℤ) - 2) * (n : ℤ) := by
      have hc : (lam : ℤ) ≤ (((k - 2) * n : ℕ) : ℤ) := by exact_mod_cast hlam_le
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)] at hc
      exact hc
    have hk4 : (4 : ℤ) ≤ (k : ℤ) := by omega
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    nlinarith
  -- For `k`-partite `a`, `B_a = 0`; for non-`k`-partite `a'`, `B_a' ≥ 1`
  have hBa : (∑ i : Fin k, (partCount (supportPartiteSet a) i).choose 2) = 0 := by
    have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha.1).mp ha
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; decide
  let B' := ∑ i : Fin k, (partCount (supportPartiteSet a') i).choose 2
  have hB'_pos : 1 ≤ B' := by
    by_contra h0
    have hB0 : B' = 0 := by omega
    have hScard' : (supportPartiteSet a').card = k :=
      (isWeightK_iff_card_supportPartiteSet a').mp ha'_wt
    have hsum' := (sum_partCount (supportPartiteSet a')).trans hScard'
    have hid := sum_pair_mul_add_sum_choose_two (partCount (supportPartiteSet a'))
    dsimp only [B'] at hB0
    rw [hsum', hB0, add_zero] at hid
    exact ha'_non ((isKPartiteAssignment_iff_forall_partCount_eq_one ha'_wt).mpr
      ((sum_pair_mul_le_choose_two_iff hsum').2.mp hid))
  have hmS_le : inducedEdges G' (supportPartiteSet a) ≤ k.choose 3 :=
    inducedEdges_le_choose G' ((isWeightK_iff_card_supportPartiteSet a).mp ha.1)
  have hmS'_le : inducedEdges G' (supportPartiteSet a') ≤ k.choose 3 :=
    inducedEdges_le_choose G' ((isWeightK_iff_card_supportPartiteSet a').mp ha'_wt)
  have hβ_le_neg1 : symBeta φ ≤ -1 := by omega
  have h2n4_pos : 0 < 2 * (n : ℤ) - 4 := by
    have hpos_α : 1 ≤ |symAlpha φ| := abs_pos.mpr hα |> Int.add_one_le_of_lt
    have hk_pos : 1 ≤ ((k - 2 + k.choose 3 : ℕ) : ℤ) := by omega
    nlinarith
  have hgain_per_B : ((k - 2 : ℕ) : ℤ) * |symAlpha φ| + (k.choose 3 : ℤ) * |symAlpha φ| <
      (((k * n - 4 : ℕ) : ℤ) - (lam : ℤ)) * (-symBeta φ) := by
    have h1 : 2 * (n : ℤ) - 4 ≤ (((k * n - 4 : ℕ) : ℤ) - (lam : ℤ)) * (-symBeta φ) := by
      have : 1 ≤ -symBeta φ := by omega
      nlinarith
    have h2 : ((k - 2 : ℕ) : ℤ) * |symAlpha φ| + (k.choose 3 : ℤ) * |symAlpha φ| =
        ((k - 2 + k.choose 3 : ℕ) : ℤ) * |symAlpha φ| := by push_cast; ring
    linarith
  have hB'_int : (1 : ℤ) ≤ (B' : ℤ) := by exact_mod_cast hB'_pos
  have habs_m : -((k.choose 3 : ℤ) * |symAlpha φ|) ≤
      ((inducedEdges G' (supportPartiteSet a) : ℤ) -
        (inducedEdges G' (supportPartiteSet a') : ℤ)) * symAlpha φ := by
    have hm_abs : |(inducedEdges G' (supportPartiteSet a) : ℤ) -
        (inducedEdges G' (supportPartiteSet a') : ℤ)| ≤ (k.choose 3 : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have hmul : |((inducedEdges G' (supportPartiteSet a) : ℤ) -
        (inducedEdges G' (supportPartiteSet a') : ℤ)) * symAlpha φ| ≤
        (k.choose 3 : ℤ) * |symAlpha φ| := by
      rw [abs_mul]; exact mul_le_mul hm_abs le_rfl (abs_nonneg _) (by positivity)
    exact (abs_le.mp hmul).1
  have habs_Bα : ((k - 2 : ℕ) : ℤ) * (B' : ℤ) * symAlpha φ ≤
      ((k - 2 : ℕ) : ℤ) * (B' : ℤ) * |symAlpha φ| := by
    have : 0 ≤ ((k - 2 : ℕ) : ℤ) * (B' : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (le_abs_self _) this
  suffices hlt_int : 0 <
      (((construction2Instance φ G).eval a : ℤ)) -
      (((construction2Instance φ G).eval a' : ℤ)) by
    exact_mod_cast (sub_pos.mp hlt_int)
  have hdiff : (((construction2Instance φ G).eval a : ℤ)) -
      (((construction2Instance φ G).eval a' : ℤ)) =
      ((inducedEdges G' (supportPartiteSet a) : ℤ) -
        (inducedEdges G' (supportPartiteSet a') : ℤ)) * symAlpha φ -
      (((k - 2 : ℕ) : ℤ) * (B' : ℤ) * symAlpha φ) +
      (B' : ℤ) * ((((k * n - 4 : ℕ) : ℤ) - (lam : ℤ)) * (-symBeta φ)) := by
    dsimp only at hev_a hev_a'
    dsimp only [G', lam, B']
    rw [hev_a, hev_a', hBa, Nat.cast_zero]
    ring
  clear_value G' lam B'
  have h1_rw : ((k - 2 : ℕ) : ℤ) * (B' : ℤ) * |symAlpha φ| =
      (B' : ℤ) * (((k - 2 : ℕ) : ℤ) * |symAlpha φ|) := by ring
  rw [hdiff]
  exact case2_arith_helper (by positivity) hB'_int hgain_per_B habs_m
    (habs_Bα.trans_eq h1_rw)

/-- Small-`n` counterexample to unthresholded Lemma 4.13 (`article.tex:754–758`): at `k = 4 > 3`,
`n = 2`, `μ = 2` (`q = 1/2 ∈ (0, 1)`), with `φ(x) = !(x_0 && x_1 || x_1 && x_2)` (`charDeg φ = 3`,
`symAlpha φ = 6 > 0`, `symBeta φ = -4 < 0`), there exist a `4`-partite assignment `a` and a
non-`4`-partite weight-`4` assignment `a'` with `Φ(a) < Φ(a')`. -/
theorem lemma_4_13_unthresholded_counterexample :
    ∃ (k n μ : ℕ) (φ : (Fin 3 → Bool) → Bool) (G : PartiteHypergraph 3 k (Fin n))
      (a a' : Fin (k * n) → Bool),
      3 < k ∧ 0 < n ∧ 0 < μ ∧ μ < (k - 2) * n ∧
      charDeg φ = 3 ∧ symBeta φ < 0 ∧
      G.IsRegular μ ∧ IsKPartiteAssignment a ∧ IsWeightK k a' ∧ ¬ IsKPartiteAssignment a' ∧
      (construction2Instance φ G).eval a < (construction2Instance φ G).eval a' := by
  let φ : (Fin 3 → Bool) → Bool := fun x ↦ !((x 0 && x 1) || (x 1 && x 2))
  let G : PartiteHypergraph 3 4 (Fin 2) := modPartiteHypergraph 2 1
  let a : Fin (4 * 2) → Bool := aBasePartite 4 2 (by decide)
  let S' : Finset (Fin 4 × Fin 2) := {(0, 0), (0, 1), (1, 0), (2, 0)}
  let a' : Fin (4 * 2) → Bool := fun u ↦ decide ((partiteVertexEquiv 4 2).symm u ∈ S')
  have hS'_supp : supportPartiteSet a' = S' := by ext p; simp [a']
  have hS'_card : S'.card = 4 := by decide
  have hα : symAlpha φ = 6 := by decide
  have hβ_val : symBeta φ = -4 := by decide
  have hReg : G.IsRegular 2 :=
    (isRegular_modPartiteHypergraph (m := 2) (r := 1) (by decide) (by decide)).1
  have ha : IsKPartiteAssignment a := isKPartiteAssignment_aBasePartite 4 2 (by decide)
  have ha'_wt : IsWeightK 4 a' :=
    (isWeightK_iff_card_supportPartiteSet a').mpr (hS'_supp ▸ hS'_card)
  have ha'_non : ¬ IsKPartiteAssignment a' := fun hkp ↦ by
    have hp := hS'_supp ▸ hkp.2
    have hEq := hp (0, 0) (by decide) (0, 1) (by decide) rfl
    exact absurd (congrArg Prod.snd hEq) (by decide)
  refine ⟨4, 2, 2, φ, G, a, a', by decide, by decide, by decide, by decide,
    by rw [charDeg_eq_sup]; decide, by rw [hβ_val]; decide, hReg, ha, ha'_wt, ha'_non, ?_⟩
  have hev_a := case2_eval_any_weightK φ (by decide : 3 < 4) (by decide : 2 ≤ 2)
    (by rw [hα]; decide) hReg ha.1
  have hev_a' := case2_eval_any_weightK φ (by decide : 3 < 4) (by decide : 2 ≤ 2)
    (by rw [hα]; decide) hReg ha'_wt
  have hpos : 0 < symAlpha φ := by rw [hα]; decide
  have htg : targetGraph φ G = G := ite_eq_left hpos
  have hlam : targetLambda φ 4 2 2 = 2 := by rw [targetLambda_eq]; simp [hpos]
  have hm_a : inducedEdges G (supportPartiteSet a) = 0 := by
    have hSa := supportPartiteSet_aBasePartite 4 2 (by decide)
    change (G.edges.filter (· ⊆ supportPartiteSet a)).card = 0
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
    obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
    have hmod := (Finset.mem_filter.mp heG).2.2
    have h0 : ∀ p ∈ e, p.2.val = 0 := fun p hp ↦ by
      have hpS := hSa ▸ heS hp
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpS; rfl
    rw [Finset.sum_eq_zero h0] at hmod
    exact absurd hmod (by decide)
  have hm_a' : 1 ≤ inducedEdges G S' := by
    let e0 : Finset (Fin 4 × Fin 2) := {(0, 1), (1, 0), (2, 0)}
    have he0_mem : e0 ∈ G.edges.filter (· ⊆ S') :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩, by decide, by decide⟩,
        by decide⟩
    exact Finset.card_pos.mpr ⟨e0, he0_mem⟩
  have hBa : (∑ i : Fin 4, (partCount (supportPartiteSet a) i).choose 2) = 0 := by
    have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha.1).mp ha
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; decide
  have hBa' : (∑ i : Fin 4, (partCount S' i).choose 2) = 1 := by decide
  suffices hlt_int : (((construction2Instance φ G).eval a : ℤ)) <
      (((construction2Instance φ G).eval a' : ℤ)) by exact_mod_cast hlt_int
  dsimp only at hev_a hev_a'
  rw [htg, hlam, hα, hβ_val, hm_a, hBa] at hev_a
  rw [htg, hlam, hα, hβ_val, hS'_supp, hBa'] at hev_a'
  have hm_a'_int : (1 : ℤ) ≤ (inducedEdges G S' : ℤ) := by exact_mod_cast hm_a'
  rw [hev_a, hev_a']
  norm_num
  linarith

/-- Case 2 threshold `τ` (`article.tex:827–840`). -/
@[expose] def case2Threshold (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) : ℤ :=
  let G' := targetGraph φ G
  let lam := targetLambda φ k n μ
  let deg1 := lam * (k - 1) * n / 2
  let c₂ : ℤ :=
    (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ +
    (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
    ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ
  let d : ℤ := ((k.choose 2 : ℤ) * (lam : ℤ) + ((k * (k - 1) * (n - 1) : ℕ) : ℤ)) * symBeta φ + c₂
  if 0 < symAlpha φ then (k.choose 3 : ℤ) * symAlpha φ + d else d

/-- Closed-form formula for `case2Threshold φ μ G`. -/
theorem case2Threshold_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) :
    case2Threshold φ μ G =
      (if 0 < symAlpha φ then (k.choose 3 : ℤ) * symAlpha φ else 0) +
      ((k.choose 2 : ℤ) * (targetLambda φ k n μ : ℤ) +
        ((k * (k - 1) * (n - 1) : ℕ) : ℤ)) * symBeta φ +
      ((k : ℤ) * ((targetLambda φ k n μ * (k - 1) * n / 2 : ℕ) : ℤ) * symGamma φ +
        ((targetGraph φ G).edges.card : ℤ) * symDelta φ +
        (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
        ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ) := by
  dsimp only [case2Threshold]; split_ifs <;> ring

/-- Lemma 4.15 (`article.tex:826–840`): in Case 2 (`symBeta φ < 0`, `symAlpha φ ≠ 0`, `3 < k`,
under `4 + (k - 2 + k.choose 3) * |α| < 2n`), there exists a weight-`k` assignment `a` with
`case2Threshold φ μ G ≤ (construction2Instance φ G).eval a` if and only if `G` contains a
`k`-clique. -/
theorem case2_main_lemma (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hα : symAlpha φ ≠ 0) (hβ : symBeta φ < 0)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ)
    (hthresh : (4 : ℤ) + ((k - 2 + k.choose 3 : ℕ) : ℤ) * |symAlpha φ| < 2 * (n : ℤ)) :
    (∃ a : Fin (k * n) → Bool, IsWeightK k a ∧
      case2Threshold φ μ G ≤ ((construction2Instance φ G).eval a : ℤ)) ↔
    UniformHypergraph.HasClique G.toUniformHypergraph k := by
  have hn : 2 ≤ n := by
    have : 0 ≤ ((k - 2 + k.choose 3 : ℕ) : ℤ) * |symAlpha φ| := by positivity
    omega
  rw [G.hasClique_iff_hasPartiteClique (by decide) (by omega)]
  let v0 : Fin n := ⟨0, by omega⟩
  let aBase : Fin (k * n) → Bool := fun u ↦ decide (((partiteVertexEquiv k n).symm u).2 = v0)
  have haBase_part : IsKPartiteAssignment aBase := by
    have hS : supportPartiteSet aBase = Finset.univ.image (fun i : Fin k ↦ (i, v0)) := by
      ext p
      simp only [mem_supportPartiteSet, aBase, Equiv.symm_apply_apply, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
    refine ⟨(isWeightK_iff_card_supportPartiteSet aBase).mpr ?_, ?_⟩
    · rw [hS, Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
        Finset.card_univ, Fintype.card_fin]
    · rw [hS]; intro p₁ hp₁ p₂ hp₂ h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₂
      exact congrArg (fun i : Fin k ↦ (i, v0)) h1
  have hev_kp : ∀ {a : Fin (k * n) → Bool}, IsKPartiteAssignment a →
      let G' := targetGraph φ G
      let lam := targetLambda φ k n μ
      let deg1 := lam * (k - 1) * n / 2
      let c₂ : ℤ :=
        (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ +
        (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
        ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ
      let d : ℤ := ((k.choose 2 : ℤ) * (lam : ℤ) +
        ((k * (k - 1) * (n - 1) : ℕ) : ℤ)) * symBeta φ + c₂
      (((construction2Instance φ G).eval a : ℤ)) =
        (inducedEdges G' (supportPartiteSet a) : ℤ) * symAlpha φ + d := by
    intro a ha_kp G' lam deg1 c₂ d
    have h := case2_eval_any_weightK φ hk hn hα hG ha_kp.1
    have hB0 : (∑ i : Fin k, (partCount (supportPartiteSet a) i).choose 2) = 0 := by
      have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha_kp.1).mp ha_kp
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; decide
    dsimp only [G', lam, deg1, c₂, d] at h ⊢
    rw [hB0, Nat.cast_zero, mul_zero, add_zero, mul_zero, add_zero] at h
    linarith
  constructor
  · rintro ⟨a, ha_wt, hge⟩
    have ha_kp : IsKPartiteAssignment a := by
      by_contra hnon
      have hlt : (((construction2Instance φ G).eval a : ℤ)) <
          (((construction2Instance φ G).eval aBase : ℤ)) := by
        exact_mod_cast case2_kPartite_gt_nonPartite φ hk hα hβ hG hthresh haBase_part ha_wt hnon
      have hev_base := hev_kp haBase_part
      have hm_le : inducedEdges (targetGraph φ G) (supportPartiteSet aBase) ≤ k.choose 3 :=
        inducedEdges_le_choose _ ((isWeightK_iff_card_supportPartiteSet aBase).mp haBase_part.1)
      have hbase_le : (((construction2Instance φ G).eval aBase : ℤ)) ≤ case2Threshold φ μ G := by
        dsimp only [case2Threshold] at hev_base ⊢
        split_ifs with hpos
        · have := mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le :
            (inducedEdges (targetGraph φ G) (supportPartiteSet aBase) : ℤ) ≤ k.choose 3) hpos.le
          linarith
        · have hneg : symAlpha φ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
          have := mul_nonpos_of_nonneg_of_nonpos
            (Nat.cast_nonneg (inducedEdges (targetGraph φ G) (supportPartiteSet aBase))) hneg.le
          linarith
      linarith
    have hev_a := hev_kp ha_kp
    let S := supportPartiteSet a
    have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha_kp.1
    dsimp only [case2Threshold] at hge hev_a
    by_cases hpos : 0 < symAlpha φ
    · rw [ite_eq_left hpos] at hge
      have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg] at hev_a hge
      have hm_ge_nat : k.choose 3 ≤ inducedEdges G S := by
        have := le_of_mul_le_mul_right (by linarith :
          (k.choose 3 : ℤ) * symAlpha φ ≤ (inducedEdges G S : ℤ) * symAlpha φ) hpos
        exact_mod_cast this
      have hm_eq := le_antisymm (inducedEdges_le_choose G hScard) hm_ge_nat
      refine ⟨S, ha_kp.2, hScard, fun e heS he3 ↦ ?_⟩
      have hsub : G.edges.filter (· ⊆ S) ⊆ S.powersetCard 3 := fun e' he' ↦
        Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he').2,
          G.edge_card e' (Finset.mem_filter.mp he').1⟩
      have hEq_set := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_powersetCard, hScard]; exact hm_eq.ge)
      exact (Finset.mem_filter.mp (hEq_set.symm ▸ Finset.mem_powersetCard.mpr ⟨heS, he3⟩)).1
    · rw [ite_eq_right hpos] at hge
      have hneg : symAlpha φ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
      have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg] at hev_a hge
      have hm0 : inducedEdges G.compl S = 0 := by
        by_contra hne0
        have hgt0 : (0 : ℤ) < (inducedEdges G.compl S : ℤ) :=
          by exact_mod_cast Nat.pos_of_ne_zero hne0
        have := mul_neg_of_pos_of_neg hgt0 hneg
        linarith
      refine ⟨S, G.isPartiteClique_iff_compl_isPartiteIndependentSet.mpr
        ⟨hScard, ha_kp.2, fun e heS _ heCompl ↦ ?_⟩⟩
      have : 0 < inducedEdges G.compl S :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heCompl, heS⟩⟩
      omega
  · rintro ⟨S, hSpart, hScard, hSclq⟩
    let a : Fin (k * n) → Bool := fun u ↦ decide ((partiteVertexEquiv k n).symm u ∈ S)
    have hSa : supportPartiteSet a = S := by ext p; simp [a]
    have ha_kp : IsKPartiteAssignment a :=
      ⟨(isWeightK_iff_card_supportPartiteSet a).mpr (hSa ▸ hScard), hSa ▸ hSpart⟩
    refine ⟨a, ha_kp.1, ?_⟩
    have hev_a := hev_kp ha_kp
    dsimp only [case2Threshold] at hev_a ⊢
    rw [hSa] at hev_a
    split_ifs with hpos
    · have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg] at hev_a ⊢
      have hm_eq : inducedEdges G S = k.choose 3 := by
        have heq_f : G.edges.filter (· ⊆ S) = S.powersetCard 3 := by
          ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨he, hsub⟩ ↦ ⟨hsub, G.edge_card e he⟩,
            fun ⟨hsub, he3⟩ ↦ ⟨hSclq e hsub he3, hsub⟩⟩
        change (G.edges.filter (· ⊆ S)).card = k.choose 3
        rw [heq_f, Finset.card_powersetCard, hScard]
      rw [hm_eq] at hev_a; linarith
    · have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg] at hev_a ⊢
      have hind := G.isPartiteClique_iff_compl_isPartiteIndependentSet.mp ⟨hSpart, hScard, hSclq⟩
      have hm_eq : inducedEdges G.compl S = 0 := by
        change (G.compl.edges.filter (· ⊆ S)).card = 0
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
        obtain ⟨heC, heS⟩ := Finset.mem_filter.mp he
        exact hind.2.2 e heS (G.compl.edge_card e heC) heC
      rw [hm_eq, Nat.cast_zero, zero_mul, zero_add] at hev_a
      linarith

/-! ### 5. Construction 3 (`β = 0`) and Case 3 Theorems (`Lemma 4.16` – `Lemma 4.17`) -/

/-- Construction 4.3 (`article.tex:844–851`): Case 3 (`β = 0`) CSP instance, using Construction 1
when `α > 0` and Construction 2 when `α < 0`. -/
@[expose, simps] def construction3Instance (φ : (Fin 3 → Bool) → Bool) {k n : ℕ}
    (G : PartiteHypergraph 3 k (Fin n)) : CSPInstance [ConstraintPred.mk 3 φ] where
  n := k * n
  constraints :=
    if 0 < symAlpha φ then (construction1Instance φ G).constraints
    else (construction2Instance φ G).constraints

/-- Sharp repair of Lemma 4.16 (`article.tex:854–868`): in Case 3 (`symBeta φ = 0`, `3 < k`,
`2 ≤ n`):
1. if `0 < symAlpha φ`, `Φ(a) = m(S) * α + c_1`;
2. if `symAlpha φ < 0`, `Φ(a) = (m(S) + (k - 2) * ∑ \binom{k_i}{2}) * α + c_2`. -/
theorem case3_eval_any_weightK (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hn : 2 ≤ n) (hα : symAlpha φ ≠ 0) (hβ : symBeta φ = 0)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    let G' := targetGraph φ G
    let lam := targetLambda φ k n μ
    let deg1 := lam * (k - 1) * n / 2
    let c₁ : ℤ := (k : ℤ) * (deg1 : ℤ) * symGamma φ + (G'.edges.card : ℤ) * symDelta φ
    let c₂ : ℤ := c₁ +
      (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
      ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ
    (0 < symAlpha φ → ∀ {a : Fin (k * n) → Bool}, IsWeightK k a →
      (((construction3Instance φ G).eval a : ℤ)) =
        (inducedEdges G' (supportPartiteSet a) : ℤ) * symAlpha φ + c₁) ∧
    (symAlpha φ < 0 → ∀ {a : Fin (k * n) → Bool}, IsWeightK k a →
      (((construction3Instance φ G).eval a : ℤ)) =
        ((inducedEdges G' (supportPartiteSet a) : ℤ) +
          ((k - 2 : ℕ) : ℤ) * (∑ i : Fin k, ((partCount (supportPartiteSet a) i).choose 2 : ℤ))) *
          symAlpha φ + c₂) := by
  intro G' lam deg1 c₁ c₂
  refine ⟨fun hpos a ha ↦ ?_, fun hneg a ha ↦ ?_⟩
  · have h := case1_eval_any_weightK φ hk hα hG ha
    have heq : (construction3Instance φ G).eval a = (construction1Instance φ G).eval a :=
      congrArg (fun cs ↦ ({ n := k * n, constraints := cs } :
          CSPInstance [ConstraintPred.mk 3 φ]).eval a)
        (ite_eq_left hpos)
    dsimp only [G', lam, deg1, c₁] at h ⊢
    rw [heq, h, hβ]
    ring
  · have h := case2_eval_any_weightK φ hk hn hα hG ha
    have heq : (construction3Instance φ G).eval a = (construction2Instance φ G).eval a :=
      congrArg (fun cs ↦ ({ n := k * n, constraints := cs } :
          CSPInstance [ConstraintPred.mk 3 φ]).eval a)
        (ite_eq_right (not_lt_of_gt hneg))
    dsimp only [G', lam, deg1, c₁, c₂] at h ⊢
    rw [heq, h, hβ, Nat.cast_sum]
    ring

/-- Case 3 threshold `τ` (`article.tex:874–876`). -/
@[expose] def case3Threshold (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) : ℤ :=
  if 0 < symAlpha φ then case1Threshold φ μ G else case2Threshold φ μ G

/-- Branch formula for `case3Threshold φ μ G`. -/
theorem case3Threshold_eq (φ : (Fin 3 → Bool) → Bool) {k n : ℕ} (μ : ℕ)
    (G : PartiteHypergraph 3 k (Fin n)) :
    case3Threshold φ μ G =
      if 0 < symAlpha φ then case1Threshold φ μ G else case2Threshold φ μ G := rfl

/-- Lemma 4.17 (`article.tex:870–883`): in Case 3 (`symBeta φ = 0`, `symAlpha φ ≠ 0`, `3 < k`,
`2 ≤ n`), there exists a weight-`k` assignment `a` with
`case3Threshold φ μ G ≤ (construction3Instance φ G).eval a` if and only if `G` contains a
`k`-clique. -/
theorem case3_main_lemma (φ : (Fin 3 → Bool) → Bool) {k n μ : ℕ}
    (hk : 3 < k) (hn : 2 ≤ n) (hα : symAlpha φ ≠ 0) (hβ : symBeta φ = 0)
    {G : PartiteHypergraph 3 k (Fin n)} (hG : G.IsRegular μ) :
    (∃ a : Fin (k * n) → Bool, IsWeightK k a ∧
      case3Threshold φ μ G ≤ ((construction3Instance φ G).eval a : ℤ)) ↔
    UniformHypergraph.HasClique G.toUniformHypergraph k := by
  rw [G.hasClique_iff_hasPartiteClique (by decide) (by omega)]
  obtain ⟨hev_pos, hev_neg⟩ := case3_eval_any_weightK φ hk hn hα hβ hG
  by_cases hpos : 0 < symAlpha φ
  · constructor
    · rintro ⟨a, ha_wt, hge⟩
      have hev := hev_pos hpos ha_wt
      dsimp only [case3Threshold] at hge
      rw [ite_eq_left hpos, case1Threshold_eq, ite_eq_left hpos, hβ] at hge
      have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg] at hev hge
      let S := supportPartiteSet a
      have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha_wt
      have hm_ge_nat : k.choose 3 ≤ inducedEdges G S := by
        have := le_of_mul_le_mul_right (by linarith :
          (k.choose 3 : ℤ) * symAlpha φ ≤ (inducedEdges G S : ℤ) * symAlpha φ) hpos
        exact_mod_cast this
      have hm_eq := le_antisymm (inducedEdges_le_choose G hScard) hm_ge_nat
      have hclq : UniformHypergraph.IsNClique G.toUniformHypergraph k S := by
        refine ⟨hScard, fun e heS he3 ↦ ?_⟩
        have hsub : G.edges.filter (· ⊆ S) ⊆ S.powersetCard 3 := fun e' he' ↦
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he').2,
            G.edge_card e' (Finset.mem_filter.mp he').1⟩
        have hEq_set := Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_powersetCard, hScard]; exact hm_eq.ge)
        exact (Finset.mem_filter.mp (hEq_set.symm ▸ Finset.mem_powersetCard.mpr ⟨heS, he3⟩)).1
      exact ⟨S, (G.isNClique_iff_isPartiteClique (by decide) (by omega)).mp hclq⟩
    · rintro ⟨S, hSpart, hScard, hSclq⟩
      let a : Fin (k * n) → Bool := fun u ↦ decide ((partiteVertexEquiv k n).symm u ∈ S)
      have hSa : supportPartiteSet a = S := by ext p; simp [a]
      have ha_wt : IsWeightK k a := (isWeightK_iff_card_supportPartiteSet a).mpr (hSa ▸ hScard)
      refine ⟨a, ha_wt, ?_⟩
      have hev := hev_pos hpos ha_wt
      have htg : targetGraph φ G = G := ite_eq_left hpos
      rw [htg, hSa] at hev
      have hm_eq : inducedEdges G S = k.choose 3 := by
        have heq_f : G.edges.filter (· ⊆ S) = S.powersetCard 3 := by
          ext e; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun ⟨he, hsub⟩ ↦ ⟨hsub, G.edge_card e he⟩,
            fun ⟨hsub, he3⟩ ↦ ⟨hSclq e hsub he3, hsub⟩⟩
        change (G.edges.filter (· ⊆ S)).card = k.choose 3
        rw [heq_f, Finset.card_powersetCard, hScard]
      rw [hm_eq] at hev
      have hτ : case3Threshold φ μ G =
          (k.choose 3 : ℤ) * symAlpha φ +
            ((k : ℤ) * ((targetLambda φ k n μ * (k - 1) * n / 2 : ℕ) : ℤ) * symGamma φ +
              (#G.edges : ℤ) * symDelta φ) := by
        dsimp only [case3Threshold]
        rw [ite_eq_left hpos, case1Threshold_eq, ite_eq_left hpos, hβ, htg]
        ring
      linarith
  · have hneg : symAlpha φ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα
    constructor
    · rintro ⟨a, ha_wt, hge⟩
      have hev := hev_neg hneg ha_wt
      dsimp only [case3Threshold, case2Threshold] at hge
      rw [ite_eq_right hpos, ite_eq_right hpos, hβ] at hge
      have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg] at hev hge
      let S := supportPartiteSet a
      have hScard : S.card = k := (isWeightK_iff_card_supportPartiteSet a).mp ha_wt
      -- Since `symAlpha φ < 0` and `(m(S) + (k - 2) * B) ≥ 0`, `τ ≤ eval a` forces BOTH `m(S) = 0`
      -- AND `B = 0` (`a` is `k`-partite)!
      have hsum_zero : inducedEdges G.compl S +
          (k - 2) * (∑ i : Fin k, (partCount S i).choose 2) = 0 := by
        by_contra hne0
        have hgt0 : (0 : ℤ) < (inducedEdges G.compl S : ℤ) +
            ((k - 2 : ℕ) : ℤ) * (∑ i : Fin k, ((partCount S i).choose 2 : ℤ)) := by
          have : 0 < inducedEdges G.compl S +
              (k - 2) * (∑ i : Fin k, (partCount S i).choose 2) := Nat.pos_of_ne_zero hne0
          exact_mod_cast this
        have := mul_neg_of_pos_of_neg hgt0 hneg
        linarith
      have hm0 : inducedEdges G.compl S = 0 := by omega
      have hB0 : (∑ i : Fin k, (partCount S i).choose 2) = 0 := by
        have hk2 : 1 ≤ k - 2 := by omega
        nlinarith
      have hsum_ki := (sum_partCount S).trans hScard
      have hid := sum_pair_mul_add_sum_choose_two (partCount S)
      rw [hsum_ki, hB0, add_zero] at hid
      have ha_kp : IsKPartiteAssignment a :=
        (isKPartiteAssignment_iff_forall_partCount_eq_one ha_wt).mpr
          ((sum_pair_mul_le_choose_two_iff hsum_ki).2.mp hid)
      refine ⟨S, G.isPartiteClique_iff_compl_isPartiteIndependentSet.mpr
        ⟨hScard, ha_kp.2, fun e heS _ heCompl ↦ ?_⟩⟩
      have : 0 < inducedEdges G.compl S :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heCompl, heS⟩⟩
      omega
    · rintro ⟨S, hSpart, hScard, hSclq⟩
      let a : Fin (k * n) → Bool := fun u ↦ decide ((partiteVertexEquiv k n).symm u ∈ S)
      have hSa : supportPartiteSet a = S := by ext p; simp [a]
      have ha_kp : IsKPartiteAssignment a :=
        ⟨(isWeightK_iff_card_supportPartiteSet a).mpr (hSa ▸ hScard), hSa ▸ hSpart⟩
      refine ⟨a, ha_kp.1, ?_⟩
      have hev := hev_neg hneg ha_kp.1
      have htg : targetGraph φ G = G.compl := ite_eq_right hpos
      rw [htg, hSa] at hev
      have hall1 := (isKPartiteAssignment_iff_forall_partCount_eq_one ha_kp.1).mp ha_kp
      have hB0 : (∑ i : Fin k, ((partCount S i).choose 2 : ℤ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [← hSa, hall1 i]; decide
      have hind := G.isPartiteClique_iff_compl_isPartiteIndependentSet.mp ⟨hSpart, hScard, hSclq⟩
      have hm_eq : inducedEdges G.compl S = 0 := by
        change (G.compl.edges.filter (· ⊆ S)).card = 0
        rw [Finset.card_eq_zero]
        refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
        obtain ⟨heC, heS⟩ := Finset.mem_filter.mp he
        exact hind.2.2 e heS (G.compl.edge_card e heC) heC
      rw [hB0, hm_eq, Nat.cast_zero, mul_zero, add_zero, zero_mul, zero_add] at hev
      have hτ : case3Threshold φ μ G =
          (k : ℤ) * ((targetLambda φ k n μ * (k - 1) * n / 2 : ℕ) : ℤ) * symGamma φ +
            (#G.compl.edges : ℤ) * symDelta φ +
            (k : ℤ) * ((n.choose 2 * k + (n - 1) * (k * n - 3) : ℕ) : ℤ) * symGamma φ +
            ((k * n.choose 2 * (k * n - 2) : ℕ) : ℤ) * symDelta φ := by
        dsimp only [case3Threshold, case2Threshold]
        rw [ite_eq_right hpos, ite_eq_right hpos, hβ, htg]
        ring
      linarith

end Papers.arxiv_2505_17314

end
