module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Papers.lipics_stacs_2025_58.Circuits
public import Papers.lipics_stacs_2025_58.Hypergraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Degree Decreasing Lemmas and Symmetry Purification (Lemmas 11–14)

This file formalizes Lemma 11 (Degree Decreasing Lemma), Lemma 12 (Symmetric Degree Decreasing
Lemma), Definition 13 (`sp(V, C)` and `psp(V, C)`), and Lemma 14 (symmetry purification of
`s(G; u)` over `sp(V, C)`) of `lipics-stacs-2025-58` (DOI: `10.4230/LIPIcs.STACS.2025.58`).
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section DegreeDecreasing

private theorem natCast_zmod_ne_zero_of_ne_prime {p q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hpq : p ≠ q) : (p : ZMod q) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  rcases (Nat.dvd_prime hp.out).1 h0 with hq1 | hqp
  · exact hq.out.ne_one hq1
  · exact hpq hqp.symm

private theorem mul_bVal_zero_mul_bVal_zero {p q : ℕ} [hp : Fact p.Prime]
    (A B : ZMod p) :
    (p : ZMod q) * bVal A 0 * bVal B 0 =
      bVal A 0 + (∑ c : ZMod p, bVal (c * A + B) 0) - 1 := by
  by_cases hA : A = 0
  · subst hA
    simp only [bVal_eq, ↓reduceIte, mul_zero, zero_add, mul_one, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  · have hsum : (∑ c : ZMod p, bVal (c * A + B) 0 : ZMod q) = 1 := by
      let e : ZMod p ≃ ZMod p := (Equiv.mulRight₀ A hA).trans (Equiv.addRight B)
      calc
        (∑ c : ZMod p, bVal (c * A + B) 0 : ZMod q)
            = ∑ c : ZMod p, bVal (e c) 0 := rfl
        _ = ∑ w : ZMod p, bVal w 0 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        _ = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp [bVal_eq]
          · intro w _ hw; simp [bVal_eq, hw]
          · intro h; exact absurd (Finset.mem_univ (0 : ZMod p)) h
    rw [hsum]
    simp [bVal_eq, hA]

/-- **Lemma 11 (Degree Decreasing Lemma)**: For distinct primes `p ≠ q` and `γ, t : 𝔽_p`,
`b(γ z₁ z₂ + y; t)` is an `𝔽_q`-linear combination of indicators `b(j₁ z₁ + j₂ z₂ + j₃ y; r)`. -/
theorem lemma_11 {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    (γ t : ZMod p) :
    ∃ β : ZMod p → ZMod p → ZMod p → ZMod p → ZMod q,
      ∀ z₁ z₂ y : ZMod p,
        (bVal (γ * z₁ * z₂ + y) t : ZMod q) =
          ∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
            β j₁ j₂ j₃ r * bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r := by
  have hp0 : (p : ZMod q) ≠ 0 := natCast_zmod_ne_zero_of_ne_prime hpq
  let pInv : ZMod q := (p : ZMod q)⁻¹
  let β : ZMod p → ZMod p → ZMod p → ZMod p → ZMod q := fun j₁ j₂ j₃ r ↦
    (if j₁ = 1 ∧ j₂ = 0 ∧ j₃ = 0 then pInv else 0) +
    (∑ a : ZMod p, ∑ c : ZMod p,
      if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) +
    (if j₁ = 0 ∧ j₂ = 0 ∧ j₃ = 0 ∧ r = 0 then -1 else 0)
  refine ⟨β, fun z₁ z₂ y ↦ ?_⟩
  have h1 : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
      (if j₁ = 1 ∧ j₂ = 0 ∧ j₃ = 0 then pInv else 0) *
        bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
      ∑ a : ZMod p, pInv * bVal (z₁ - a) 0 := by
    rw [Finset.sum_eq_single (1 : ZMod p)]
    · rw [Finset.sum_eq_single (0 : ZMod p)]
      · rw [Finset.sum_eq_single (0 : ZMod p)]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [bVal_eq, sub_eq_zero]
        · intro j₃ _ hj₃
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hj₃]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₂ _ hj₂
        refine Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hj₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₃ _ ↦
        Finset.sum_eq_zero fun r _ ↦ ?_
      simp [hj₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
      (∑ a : ZMod p, ∑ c : ZMod p,
        if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) *
          bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
      ∑ a : ZMod p, pInv * ∑ c : ZMod p, bVal (c * (z₁ - a) + (γ * a * z₂ + y - t)) 0 := by
    let g : ZMod p × ZMod p × ZMod p × ZMod p → ZMod p × ZMod p → ZMod q :=
      fun ⟨j₁, j₂, j₃, r⟩ ⟨a, c⟩ ↦
        (if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) *
          bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r
    have hinner : ∀ j₁ j₂ j₃ r : ZMod p,
        ((∑ a : ZMod p, ∑ c : ZMod p,
          if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) *
          bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
          ∑ ac : ZMod p × ZMod p, g (j₁, j₂, j₃, r) ac := by
      intro j₁ j₂ j₃ r
      rw [Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
    have hL : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
        (∑ a : ZMod p, ∑ c : ZMod p,
          if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) *
            bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
        ∑ j : ZMod p × ZMod p × ZMod p × ZMod p, ∑ ac : ZMod p × ZMod p, g j ac := by
      simp_rw [hinner]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [hL, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (c, γ * a, 1, c * a + t)]
    · have heq : c * z₁ + γ * a * z₂ + 1 * y = c * (z₁ - a) + (γ * a * z₂ + y - t) +
          (c * a + t) := by ring
      have hiff : c * (z₁ - a) + (γ * a * z₂ + y - t) + (c * a + t) = c * a + t ↔
          c * (z₁ - a) + (γ * a * z₂ + y - t) = 0 :=
        ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
      dsimp only [g]
      rw [ite_eq_left ⟨rfl, rfl, rfl, rfl⟩, heq, bVal_eq, bVal_eq]
      simp only [hiff]
    · intro ⟨j₁, j₂, j₃, r⟩ _ hne
      have hnot : ¬ (j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact hne rfl
      simp [g, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
      (if j₁ = 0 ∧ j₂ = 0 ∧ j₃ = 0 ∧ r = 0 then (-1 : ZMod q) else 0) *
        bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
      ∑ _a : ZMod p, pInv * (-1) := by
    have hleft : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
        (if j₁ = 0 ∧ j₂ = 0 ∧ j₃ = 0 ∧ r = 0 then (-1 : ZMod q) else 0) *
          bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) = -1 := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · rw [Finset.sum_eq_single (0 : ZMod p)]
        · rw [Finset.sum_eq_single (0 : ZMod p)]
          · rw [Finset.sum_eq_single (0 : ZMod p)]
            · simp [bVal_eq]
            · intro r _ hr; simp [hr]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j₃ _ hj₃
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            simp [hj₃]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j₂ _ hj₂
          refine Finset.sum_eq_zero fun j₃ _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
          simp [hj₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₁ _ hj₁
        refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun j₃ _ ↦
          Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hj₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hleft, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hmul : (p : ZMod q) * (pInv * (-1)) = -1 := by
      calc
        (p : ZMod q) * (pInv * (-1)) = ((p : ZMod q) * pInv) * (-1) := by ring
        _ = 1 * (-1) := by rw [mul_inv_cancel₀ hp0]
        _ = -1 := by ring
    exact hmul.symm
  have hRHS : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
      β j₁ j₂ j₃ r * bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
      ∑ a : ZMod p, bVal (z₁ - a) 0 * bVal (γ * a * z₂ + y - t) 0 := by
    have hsplit : (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
        β j₁ j₂ j₃ r * bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r : ZMod q) =
        (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
          (if j₁ = 1 ∧ j₂ = 0 ∧ j₃ = 0 then pInv else 0) *
            bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r) +
        (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
          (∑ a : ZMod p, ∑ c : ZMod p,
            if j₁ = c ∧ j₂ = γ * a ∧ j₃ = 1 ∧ r = c * a + t then pInv else 0) *
              bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r) +
        (∑ j₁ : ZMod p, ∑ j₂ : ZMod p, ∑ j₃ : ZMod p, ∑ r : ZMod p,
          (if j₁ = 0 ∧ j₂ = 0 ∧ j₃ = 0 ∧ r = 0 then -1 else 0) *
            bVal (j₁ * z₁ + j₂ * z₂ + j₃ * y) r) := by
      simp_rw [β, add_mul, Finset.sum_add_distrib]
    rw [hsplit, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hid := mul_bVal_zero_mul_bVal_zero (q := q) (z₁ - a) (γ * a * z₂ + y - t)
    calc
      pInv * bVal (z₁ - a) 0 +
          pInv * ∑ c : ZMod p, bVal (c * (z₁ - a) + (γ * a * z₂ + y - t)) 0 + pInv * (-1)
          = pInv * (bVal (z₁ - a) 0 +
              (∑ c : ZMod p, bVal (c * (z₁ - a) + (γ * a * z₂ + y - t)) 0) - 1) := by ring
      _ = pInv * ((p : ZMod q) * bVal (z₁ - a) 0 * bVal (γ * a * z₂ + y - t) 0) := by
            rw [hid]
      _ = (pInv * (p : ZMod q)) * (bVal (z₁ - a) 0 * bVal (γ * a * z₂ + y - t) 0) := by ring
      _ = bVal (z₁ - a) 0 * bVal (γ * a * z₂ + y - t) 0 := by
            rw [inv_mul_cancel₀ hp0, one_mul]
  rw [hRHS, Finset.sum_eq_single z₁]
  · simp [bVal_eq, sub_eq_zero]
  · intro a _ ha
    have hza : z₁ - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    simp [bVal_eq, hza]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite difference operator on `ZMod p → ZMod q` with step `γ`. -/
@[expose] def diffOp {p q : ℕ} (γ : ZMod p) (f : ZMod p → ZMod q) (y : ZMod p) : ZMod q :=
  f y - f (y + γ)

/-- Discrete antiderivative (right inverse up to constants) of `diffOp γ`. -/
@[expose] def invDiffOp {p q : ℕ} (γ : ZMod p) (f : ZMod p → ZMod q) (y : ZMod p) : ZMod q :=
  (p : ZMod q)⁻¹ *
    ∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + (j.1 : ZMod p) * γ)

private theorem diffOp_sub_const {p q : ℕ} (γ : ZMod p) (f : ZMod p → ZMod q) (c : ZMod q) :
    diffOp γ (fun y ↦ f y - c) = diffOp γ f := by
  ext y
  simp [diffOp]

private theorem diffOp_invDiffOp {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {γ : ZMod p} (hγ : γ ≠ 0) (f : ZMod p → ZMod q) :
    diffOp γ (invDiffOp γ f) =
      fun y ↦ f y - (p : ZMod q)⁻¹ * ∑ z : ZMod p, f z := by
  have hp0 : (p : ZMod q) ≠ 0 := natCast_zmod_ne_zero_of_ne_prime hpq
  have hp_pos : 0 < p := hp.out.pos
  ext y
  dsimp only [diffOp, invDiffOp]
  let e1 : Fin p ≃ Fin p :=
    { toFun := fun j ↦ ⟨(j.1 + 1) % p, Nat.mod_lt _ hp_pos⟩
      invFun := fun j ↦ ⟨(j.1 + (p - 1)) % p, Nat.mod_lt _ hp_pos⟩
      left_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod]
        have h1 : j + 1 + (p - 1) = j + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod]
        have h1 : j + (p - 1) + 1 = j + p := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]) }
  have hshift : (∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) *
        f (y + γ + (j.1 : ZMod p) * γ) : ZMod q) =
      ∑ m : Fin p, ((p - 1 - ((m.1 + (p - 1)) % p) : ℕ) : ZMod q) *
        f (y + (m.1 : ZMod p) * γ) := by
    refine Fintype.sum_equiv e1 _ _ fun j ↦ ?_
    congr 2
    · change p - 1 - j.1 = p - 1 - (((j.1 + 1) % p + (p - 1)) % p)
      rw [Nat.mod_add_mod]
      have h1 : j.1 + 1 + (p - 1) = j.1 + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hmod : (((j.1 + 1) % p : ℕ) : ZMod p) = (j.1 : ZMod p) + 1 := by
        calc
          (((j.1 + 1) % p : ℕ) : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) := ZMod.natCast_mod _ p
          _ = (j.1 : ZMod p) + 1 := by push_cast; rfl
      have he1j : ((e1 j : Fin p) : ZMod p) = (j.1 : ZMod p) + 1 := hmod
      calc
        y + γ + (j.1 : ZMod p) * γ = y + ((j.1 : ZMod p) + 1) * γ := by ring
        _ = y + ((e1 j : Fin p) : ZMod p) * γ := by rw [he1j]
  have hdiff_mul :
      (∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + (j.1 : ZMod p) * γ)) -
      (∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + γ + (j.1 : ZMod p) * γ)) =
      (p : ZMod q) * f y - ∑ m : Fin p, f (y + (m.1 : ZMod p) * γ) := by
    rw [hshift, ← Finset.sum_sub_distrib]
    have hsplit : (p : ZMod q) * f y - ∑ m : Fin p, f (y + (m.1 : ZMod p) * γ) =
        ∑ m : Fin p,
          ((if m.1 = 0 then (p : ZMod q) else 0) - 1) * f (y + (m.1 : ZMod p) * γ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
      congr 1
      rw [Finset.sum_eq_single ⟨0, hp_pos⟩]
      · simp
      · intro m _ hm
        have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
        simp [hm0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul]
    congr 1
    by_cases hm0 : m.1 = 0
    · rw [ite_eq_left hm0, hm0, Nat.sub_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p),
        Nat.sub_self, Nat.cast_zero, sub_zero]
      have hcast : ((p - 1 : ℕ) : ZMod q) = (p : ZMod q) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      exact hcast
    · rw [ite_eq_right hm0]
      have hm1 : 1 ≤ m.1 := Nat.pos_of_ne_zero hm0
      have hmod : (m.1 + (p - 1)) % p = m.1 - 1 := by
        have heq : m.1 + (p - 1) = p + (m.1 - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m.1 - 1 < p)]
      rw [hmod]
      have h1 : ((p - 1 - m.1 : ℕ) : ZMod q) = (p : ZMod q) - 1 - (m.1 : ZMod q) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : ((p - 1 - (m.1 - 1) : ℕ) : ZMod q) =
          (p : ZMod q) - 1 - ((m.1 : ZMod q) - 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hm1, Nat.cast_one]
      rw [h1, h2]
      ring
  have hbij : (∑ m : Fin p, f (y + (m.1 : ZMod p) * γ) : ZMod q) = ∑ z : ZMod p, f z := by
    let g : Fin p → ZMod p := fun m ↦ y + (m.1 : ZMod p) * γ
    have hg_bij : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by simp [ZMod.card]⟩
      intro m₁ m₂ heq
      dsimp only [g] at heq
      have hm : (m₁.1 : ZMod p) = (m₂.1 : ZMod p) := mul_right_cancel₀ hγ (add_left_cancel heq)
      have hval := congrArg ZMod.val hm
      rw [ZMod.val_natCast_of_lt m₁.2, ZMod.val_natCast_of_lt m₂.2] at hval
      exact Fin.ext hval
    exact Fintype.sum_bijective g hg_bij (fun m ↦ f (y + (m.1 : ZMod p) * γ)) f fun _ ↦ rfl
  calc
    (p : ZMod q)⁻¹ * ∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + (j.1 : ZMod p) * γ) -
      (p : ZMod q)⁻¹ *
        ∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + γ + (j.1 : ZMod p) * γ)
        = (p : ZMod q)⁻¹ *
            ((∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) * f (y + (j.1 : ZMod p) * γ)) -
              (∑ j : Fin p, ((p - 1 - j.1 : ℕ) : ZMod q) *
                f (y + γ + (j.1 : ZMod p) * γ))) := by ring
    _ = (p : ZMod q)⁻¹ * ((p : ZMod q) * f y - ∑ z : ZMod p, f z) := by
          rw [hdiff_mul, hbij]
    _ = ((p : ZMod q)⁻¹ * (p : ZMod q)) * f y - (p : ZMod q)⁻¹ * ∑ z : ZMod p, f z := by ring
    _ = f y - (p : ZMod q)⁻¹ * ∑ z : ZMod p, f z := by rw [inv_mul_cancel₀ hp0, one_mul]

private theorem diffOp_iterate_invDiffOp {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {γ : ZMod p} (hγ : γ ≠ 0) :
    ∀ k : ℕ, ∀ f : ZMod p → ZMod q,
      (diffOp γ)^[k + 1] ((invDiffOp γ)^[k] f) = diffOp γ f := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    rw [Function.iterate_succ_apply (diffOp γ) (k + 1),
      Function.iterate_succ_apply' (invDiffOp γ) k]
    rw [diffOp_invDiffOp hpq hγ]
    rw [Function.iterate_succ_apply (diffOp γ) k, diffOp_sub_const,
      ← Function.iterate_succ_apply (diffOp γ) k]
    exact ih f

private theorem sum_powerset_neg_one_pow {p q : ℕ} (d : ℕ) (γ : ZMod p)
    (f : ZMod p → ZMod q) (x : Fin d → Bool) (y : ZMod p) :
    (∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
      f (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y)) =
      if ∀ i : Fin d, x i = true then (diffOp γ)^[d] f y else 0 := by
  induction d generalizing y with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton]
    have hall : ∀ i : Fin 0, x i = true := fun i ↦ Fin.elim0 i
    simp [hall]
  | succ d ih =>
    let splitEquiv : (Finset (Fin d) ⊕ Finset (Fin d)) ≃ Finset (Fin (d + 1)) :=
      { toFun := fun s ↦ match s with
          | Sum.inl S => S.map Fin.castSuccEmb
          | Sum.inr S => insert (Fin.last d) (S.map Fin.castSuccEmb)
        invFun := fun T ↦
          if Fin.last d ∈ T then
            Sum.inr (T.preimage Fin.castSucc
              (Function.Injective.injOn (Fin.castSucc_injective (n := d))))
          else
            Sum.inl (T.preimage Fin.castSucc
              (Function.Injective.injOn (Fin.castSucc_injective (n := d))))
        left_inv := fun s ↦ by
          dsimp only
          cases s with
          | inl S =>
            have hnot : Fin.last d ∉ S.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro i _ h
              exact Fin.castSucc_lt_last i |>.ne h
            rw [ite_eq_right hnot]
            congr 1
            ext i
            simp
          | inr S =>
            have hmem : Fin.last d ∈ insert (Fin.last d) (S.map Fin.castSuccEmb) :=
              Finset.mem_insert_self _ _
            rw [ite_eq_left hmem]
            congr 1
            ext i
            simp [(Fin.castSucc_lt_last i).ne]
        right_inv := fun T ↦ by
          dsimp only
          by_cases hlast : Fin.last d ∈ T
          · rw [ite_eq_left hlast]
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
              Finset.mem_preimage]
            by_cases hi : i = Fin.last d
            · subst hi; simp [hlast]
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
              simp [(Fin.castSucc_lt_last j).ne]
          · rw [ite_eq_right hlast]
            ext i
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_preimage]
            by_cases hi : i = Fin.last d
            · subst hi
              constructor
              · rintro ⟨j, _, heq⟩
                exact ((Fin.castSucc_lt_last j).ne heq).elim
              · intro h
                exact absurd h hlast
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
              simp }
    have hsplit : (∑ T : Finset (Fin (d + 1)), (-1 : ZMod q) ^ T.card *
        f (γ * (∑ i ∈ T, if x i then (1 : ZMod p) else 0) + y)) =
        (∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
          f (γ * (∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + y)) +
        ∑ S : Finset (Fin d), (-1 : ZMod q) ^ (S.card + 1) *
          f (γ * ((if x (Fin.last d) then (1 : ZMod p) else 0) +
            ∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + y) := by
      have heqv := (Fintype.sum_equiv splitEquiv
        (fun s ↦ (-1 : ZMod q) ^ (splitEquiv s).card *
          f (γ * (∑ i ∈ splitEquiv s, if x i then (1 : ZMod p) else 0) + y))
        (fun T ↦ (-1 : ZMod q) ^ T.card *
          f (γ * (∑ i ∈ T, if x i then (1 : ZMod p) else 0) + y))
        fun _ ↦ rfl).symm
      rw [heqv, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [splitEquiv, Equiv.coe_fn_mk, Finset.card_map, Finset.sum_map,
          Fin.castSuccEmb_apply]
        rfl
      · refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hnot : Fin.last d ∉ S.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro i _ h
          exact (Fin.castSucc_lt_last i).ne h
        simp only [splitEquiv, Equiv.coe_fn_mk]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map,
          Finset.sum_insert hnot, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply]
        rfl
    rw [hsplit]
    by_cases hlast : x (Fin.last d) = true
    · have ih1 := ih (fun i ↦ x (Fin.castSucc i)) y
      have ih2 := ih (fun i ↦ x (Fin.castSucc i)) (y + γ)
      have hterm2 : (∑ S : Finset (Fin d), (-1 : ZMod q) ^ (S.card + 1) *
          f (γ * ((if x (Fin.last d) then (1 : ZMod p) else 0) +
            ∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + y)) =
          -(∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
            f (γ * (∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + (y + γ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp only [hlast, ↓reduceIte, pow_succ]
        have heq : γ * (1 + ∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + y =
            γ * (∑ i ∈ S, if x (Fin.castSucc i) then (1 : ZMod p) else 0) + (y + γ) := by ring
        rw [heq]
        ring
      rw [hterm2, ih1, ih2]
      have hall_iff : (∀ i : Fin (d + 1), x i = true) ↔ (∀ i : Fin d, x (Fin.castSucc i) = true) :=
        ⟨fun h i ↦ h (Fin.castSucc i), fun h i ↦ Fin.lastCases hlast h i⟩
      by_cases hd : ∀ i : Fin d, x (Fin.castSucc i) = true
      · rw [ite_eq_left (hall_iff.2 hd), ite_eq_left hd, ite_eq_left hd,
          Function.iterate_succ_apply' (diffOp γ) d, ← sub_eq_add_neg]
        rfl
      · rw [ite_eq_right (fun h ↦ hd (hall_iff.1 h)), ite_eq_right hd, ite_eq_right hd]
        ring
    · have hfalse : x (Fin.last d) = false := Bool.eq_false_iff.2 hlast
      have hall_false : ¬ ∀ i : Fin (d + 1), x i = true := fun h ↦ hlast (h (Fin.last d))
      rw [ite_eq_right hall_false]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, zero_add, pow_succ]
      ring

/-- **Lemma 12 (Symmetric Degree Decreasing Lemma)**: For distinct primes `p ≠ q`, `γ ≠ 0` in
`𝔽_p`, and `d : ℕ`, `b(γ x₁⋯x_d + y; t)` equals a permutation-symmetric `𝔽_q`-linear combination
`b(y; t) + ∑_{r ∈ 𝔽_p} β_{t, r} ∑_{S ⊆ [d]} (-1)^|S| b(γ ∑_{s ∈ S} x_s + y; r)`
on `{0,1}^d × 𝔽_p`. -/
theorem lemma_12 {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {γ : ZMod p} (hγ : γ ≠ 0) (d : ℕ) :
    ∃ β : ZMod p → ZMod p → ZMod q,
      ∀ (t : ZMod p) (x : Fin d → Bool) (y : ZMod p),
        (bVal (γ * (if ∀ i : Fin d, x i = true then (1 : ZMod p) else 0) + y) t : ZMod q) =
          bVal y t + ∑ r : ZMod p, β t r * ∑ S : Finset (Fin d),
            (-1 : ZMod q) ^ S.card *
              bVal (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) r := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨fun t r ↦ bVal (r + γ) t - bVal r t, fun t x y ↦ ?_⟩
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hall : ∀ i : Fin 0, x i = true := fun i ↦ Fin.elim0 i
    simp only [hall, ↓reduceIte, huniv, Finset.sum_singleton, Finset.card_empty,
      pow_zero, one_mul, Finset.sum_empty]
    rw [Finset.sum_eq_single y]
    · simp only [bVal_eq, mul_zero, zero_add]
      have h0true : (∀ i : Fin 0, True) := fun _ ↦ trivial
      have hadd : γ * 1 + y = y + γ := by ring
      rw [ite_eq_left h0true, hadd]
      by_cases hy : y = t <;> by_cases hyg : y + γ = t <;> simp [hy, hyg]
    · intro r _ hr
      simp [bVal_eq, mul_zero, zero_add, hr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let β : ZMod p → ZMod p → ZMod q := fun t r ↦
      -(invDiffOp γ)^[d - 1] (fun u : ZMod p ↦ (bVal u t : ZMod q)) r
    refine ⟨β, fun t x y ↦ ?_⟩
    have hswap : (∑ r : ZMod p, β t r * ∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
        bVal (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) r) =
        ∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
          β t (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) := by
      calc
        (∑ r : ZMod p, β t r * ∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
            bVal (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) r)
            = ∑ r : ZMod p, ∑ S : Finset (Fin d), β t r * ((-1 : ZMod q) ^ S.card *
                bVal (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) r) := by
                refine Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
        _ = ∑ S : Finset (Fin d), ∑ r : ZMod p, β t r * ((-1 : ZMod q) ^ S.card *
              bVal (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) r) := Finset.sum_comm
        _ = ∑ S : Finset (Fin d), (-1 : ZMod q) ^ S.card *
              β t (γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y) := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            let z := γ * (∑ i ∈ S, if x i then (1 : ZMod p) else 0) + y
            rw [Finset.sum_eq_single z]
            · simp [bVal_eq, z]; ring
            · intro r _ hr
              rw [bVal_eq, ite_eq_right hr.symm, mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hswap, sum_powerset_neg_one_pow d γ (β t) x y]
    have hneg_iter : ∀ k : ℕ, ∀ f : ZMod p → ZMod q,
        (diffOp γ)^[k] (fun u ↦ -f u) = fun u ↦ -((diffOp γ)^[k] f u) := by
      intro k
      induction k with
      | zero => intro f; rfl
      | succ k ihk =>
        intro f
        rw [Function.iterate_succ_apply (diffOp γ) k,
          Function.iterate_succ_apply (diffOp γ) k]
        have hdiff_neg : diffOp γ (fun u ↦ -f u) = fun u ↦ -(diffOp γ f u) := by
          ext u; simp [diffOp]; ring
        rw [hdiff_neg, ihk]
    by_cases hall : ∀ i : Fin d, x i = true
    · rw [ite_eq_left hall, ite_eq_left hall]
      change bVal (γ * 1 + y) t =
        bVal y t + (diffOp γ)^[d] (fun u ↦ -((invDiffOp γ)^[d - 1]
          (fun u₀ : ZMod p ↦ (bVal u₀ t : ZMod q)) u)) y
      rw [hneg_iter]
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd1
      have hiter := congrFun
        (diffOp_iterate_invDiffOp (q := q) hpq hγ (d - 1) fun u ↦ (bVal u t : ZMod q)) y
      rw [hd_eq] at hiter
      dsimp only
      rw [hiter]
      simp [diffOp, add_comm]
    · rw [ite_eq_right hall, ite_eq_right hall]
      simp [mul_zero, zero_add]

theorem lemma_12_finset {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {γ : ZMod p} (hγ : γ ≠ 0) (l : ℕ) :
    ∃ β : ZMod p → ZMod p → ZMod q,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V) (_hf : f.card = l)
        (t : ZMod p) (x : V → Bool) (y : ZMod p),
        (bVal (γ * LabeledHypergraph.edgeVal f x + y) t : ZMod q) =
          bVal y t + ∑ r : ZMod p, β t r * ∑ A ∈ f.powerset,
            (-1 : ZMod q) ^ A.card *
              bVal (γ * (∑ v ∈ A, if x v then (1 : ZMod p) else 0) + y) r := by
  obtain ⟨β, hβ⟩ := lemma_12 (q := q) hpq hγ l
  refine ⟨β, fun {V} _ _ f hf t x y ↦ ?_⟩
  let e : Fin l ≃ f := (Finset.equivFinOfCardEq hf).symm
  have hmem_equiv : (∀ i : Fin l, x (e i).1 = true) ↔ (∀ v ∈ f, x v = true) := by
    constructor
    · intro h v hv
      have := h (e.symm ⟨v, hv⟩)
      simpa using this
    · intro h i
      exact h (e i).1 (e i).2
  have h1 := hβ t (fun i : Fin l ↦ x (e i).1) y
  have hedge : LabeledHypergraph.edgeVal f x =
      if ∀ i : Fin l, x (e i).1 = true then (1 : ZMod p) else 0 := by
    simp only [LabeledHypergraph.edgeVal_eq]
    by_cases hftrue : ∀ v ∈ f, x v = true
    · rw [ite_eq_left hftrue, ite_eq_left (hmem_equiv.2 hftrue)]
    · rw [ite_eq_right hftrue, ite_eq_right (fun h ↦ hftrue (hmem_equiv.1 h))]
  rw [hedge, h1]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  let mapSet : Finset (Fin l) → Finset V := fun S ↦ S.image fun i ↦ (e i).1
  have hinj : Function.Injective mapSet := by
    intro S₁ S₂ h
    ext i
    have hmem : (e i).1 ∈ mapSet S₁ ↔ (e i).1 ∈ mapSet S₂ := by rw [h]
    simp only [mapSet, Finset.mem_image] at hmem
    constructor
    · intro hi
      obtain ⟨j, hj, heq⟩ := hmem.1 ⟨i, hi, rfl⟩
      have hij : e j = e i := Subtype.ext heq
      exact (e.injective hij) ▸ hj
    · intro hi
      obtain ⟨j, hj, heq⟩ := hmem.2 ⟨i, hi, rfl⟩
      have hij : e j = e i := Subtype.ext heq
      exact (e.injective hij) ▸ hj
  have him : (Finset.univ : Finset (Finset (Fin l))).image mapSet = f.powerset := by
    ext A
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · rintro ⟨S, rfl⟩ v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact (e i).2
    · intro hA
      refine ⟨(Finset.univ : Finset (Fin l)).filter fun i ↦ (e i).1 ∈ A, ?_⟩
      ext v
      simp only [mapSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hvA
        refine ⟨e.symm ⟨v, hA hvA⟩, ?_, ?_⟩
        · simpa using hvA
        · exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hA hvA⟩)
  rw [← him, Finset.sum_image (fun S₁ _ S₂ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hinj_e : ∀ i ∈ S, ∀ j ∈ S, (e i).1 = (e j).1 → i = j := fun i _ j _ h ↦
    e.injective (Subtype.ext h)
  rw [Finset.card_image_of_injOn (fun i hi j hj h ↦ hinj_e i hi j hj h),
    Finset.sum_image (fun i hi j hj h ↦ hinj_e i hi j hj h)]

end DegreeDecreasing

section Definition13

/-- **Definition 13 (part 2)**: An `𝔽_p`-labeled hypergraph `G` is *partially symmetry-purified*
(`psp(V, C)`) with respect to `C ⊆ V` if `C` is fully symmetric in `G` and every nonzero edge is
contained either in `C` or in `Cᶜ`. -/
@[expose] def IsPartiallySymmetryPurified {p : ℕ} {V : Type*} [DecidableEq V]
    (G : LabeledHypergraph p V) (C : Finset V) : Prop :=
  G.IsFullySymmetric C ∧ ∀ e : Finset V, G.lam e ≠ 0 → e ⊆ C ∨ ∀ v ∈ e, v ∉ C

/-- **Definition 13 (part 1)**: An `𝔽_p`-labeled hypergraph `G` is *symmetry-purified*
(`sp(V, C)`) with respect to `C ⊆ V` if it is partially symmetry-purified and every nonzero edge
contained in `Cᶜ` has cardinality `1`. -/
@[expose] def IsSymmetryPurified {p : ℕ} {V : Type*} [DecidableEq V]
    (G : LabeledHypergraph p V) (C : Finset V) : Prop :=
  IsPartiallySymmetryPurified G C ∧
    ∀ e : Finset V, G.lam e ≠ 0 → (∀ v ∈ e, v ∉ C) → e.card = 1

end Definition13

section PurificationHelpers

theorem symClosure_perm_smul_eq {p q : ℕ} {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (G : LabeledHypergraph p V) (r : ZMod p) :
    (Expr.symClosure (π • G) r : Expr p q V) = Expr.symClosure G r := by
  classical
  ext ⟨H, u⟩
  simp only [Expr.symClosure_apply]
  congr 1
  refine congrArg (· ∧ u = r) (propext ?_)
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ * π, by rw [mul_smul, hσ]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ * π⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul, hσ]

theorem subgroup_transversal {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) (_hKH : K ≤ H) :
    ∃ R : Finset G,
      (∀ r ∈ R, r ∈ H) ∧
      (∀ h ∈ H, ∃ r ∈ R, r⁻¹ * h ∈ K) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁⁻¹ * r₂ ∈ K → r₁ = r₂) := by
  classical
  let Kh := K.subgroupOf H
  let : Fintype (↥H ⧸ Kh) := Fintype.ofFinite _
  let R : Finset G :=
    (Finset.univ : Finset (↥H ⧸ Kh)).image fun q : ↥H ⧸ Kh ↦ ((Quotient.out q : ↥H) : G)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hr
    exact (Quotient.out q).2
  · intro h hh
    let q : ↥H ⧸ Kh := QuotientGroup.mk (s := Kh) ⟨h, hh⟩
    refine ⟨((Quotient.out q : ↥H) : G), Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
    have hmk : QuotientGroup.mk (s := Kh) (Quotient.out q) = q := Quotient.out_eq q
    have hrel : (Quotient.out q)⁻¹ * ⟨h, hh⟩ ∈ Kh := QuotientGroup.eq.1 hmk
    exact hrel
  · intro r₁ hr₁ r₂ hr₂ hmem
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.1 hr₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.1 hr₂
    have hrel : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ Kh := hmem
    have hmk : q₁ = q₂ :=
      (Quotient.out_eq q₁).symm.trans ((QuotientGroup.eq.2 hrel).trans (Quotient.out_eq q₂))
    exact congrArg Subtype.val (congrArg Quotient.out hmk)

theorem sum_transversal_perm_smul_invariant {p q : ℕ} {V : Type*}
    (H K : Subgroup (Equiv.Perm V)) (R : Finset (Equiv.Perm V))
    (hRH : ∀ r ∈ R, r ∈ H)
    (hcov : ∀ h ∈ H, ∃ r ∈ R, r⁻¹ * h ∈ K)
    (hinj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁⁻¹ * r₂ ∈ K → r₁ = r₂)
    {E : Expr p q V} (hEK : ∀ k ∈ K, k • E = E) :
    ∀ h ∈ H, h • (∑ r ∈ R, r • E) = ∑ r ∈ R, r • E := by
  classical
  intro h hh
  rw [Expr.perm_smul_finset_sum]
  have hf : ∀ r : ↥R, ∃ r' : ↥R, (r' : Equiv.Perm V)⁻¹ * (h * (r : Equiv.Perm V)) ∈ K := by
    intro r
    obtain ⟨r', hr'mem, hk⟩ := hcov (h * r.1) (H.mul_mem hh (hRH r.1 r.2))
    exact ⟨⟨r', hr'mem⟩, hk⟩
  let f : ↥R → ↥R := fun r ↦ Classical.choose (hf r)
  have hf_spec : ∀ r : ↥R, (f r : Equiv.Perm V)⁻¹ * (h * (r : Equiv.Perm V)) ∈ K :=
    fun r ↦ Classical.choose_spec (hf r)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    have hk1 := hf_spec r₁
    have hk2 := hf_spec r₂
    rw [heq] at hk1
    have hmul : ((r₁ : Equiv.Perm V)⁻¹ * h⁻¹ * (f r₂ : Equiv.Perm V)) *
        ((f r₂ : Equiv.Perm V)⁻¹ * (h * (r₂ : Equiv.Perm V))) ∈ K :=
      K.mul_mem (by simpa [mul_assoc] using K.inv_mem hk1) hk2
    have hsimp : ((r₁ : Equiv.Perm V)⁻¹ * h⁻¹ * (f r₂ : Equiv.Perm V)) *
        ((f r₂ : Equiv.Perm V)⁻¹ * (h * (r₂ : Equiv.Perm V))) =
        (r₁ : Equiv.Perm V)⁻¹ * (r₂ : Equiv.Perm V) := by group
    rw [hsimp] at hmul
    exact Subtype.ext (hinj r₁.1 r₁.2 r₂.1 r₂.2 hmul)
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.1 hf_inj
  calc
    (∑ r ∈ R, h • (r • E))
        = ∑ r : ↥R, (h * r.1) • E := by
            rw [← Finset.sum_coe_sort R (fun r ↦ h • (r • E))]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_smul]
    _ = ∑ r : ↥R, (f r).1 • E := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have heq : h * r.1 = (f r).1 * ((f r : Equiv.Perm V)⁻¹ * (h * r.1)) := by group
          rw [heq, mul_smul, hEK _ (hf_spec r)]
    _ = ∑ r : ↥R, r.1 • E := Fintype.sum_bijective f hf_bij _ _ fun _ ↦ rfl
    _ = ∑ r ∈ R, r • E := Finset.sum_coe_sort R (fun r ↦ r • E)

theorem exists_expr_eq_sum_symClosure_of_subgroup_invariant
    {p q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : LabeledHypergraph p V) (u : ZMod p) (E₀ : Expr p q V)
    (hinv : ∀ γ ∈ G.autGroup, γ • E₀ = E₀)
    (heval : ∀ x : V → Bool, E₀.eval x = bVal (G.eval x) u) :
    ∃ β : (LabeledHypergraph p V × ZMod p) → ZMod q,
      ∀ x : V → Bool,
        (Expr.symClosure G u : Expr p q V).eval x =
          ∑ hr ∈ E₀.support, β hr * (Expr.symClosure hr.1 hr.2 : Expr p q V).eval x := by
  classical
  obtain ⟨R, _, hcov, hinj⟩ := subgroup_transversal (⊤ : Subgroup (Equiv.Perm V)) G.autGroup le_top
  let F : Expr p q V := ∑ r ∈ R, r • E₀
  have hF_sym : F.IsSymmetric := fun π ↦
    sum_transversal_perm_smul_invariant ⊤ G.autGroup R (fun _ _ ↦ trivial)
      (fun π _ ↦ hcov π trivial) hinj hinv π trivial
  have hsym_eq : (Expr.symClosure G u : Expr p q V) =
      ∑ r ∈ R, Finsupp.single (r • G, u) 1 :=
    Expr.symClosure_eq_sum_transversal G u R (fun π ↦ hcov π trivial) hinj
  have hFeval : ∀ x : V → Bool, F.eval x = (Expr.symClosure G u : Expr p q V).eval x := by
    intro x
    dsimp only [F]
    rw [hsym_eq, Expr.eval_finset_sum, Expr.eval_finset_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Expr.perm_smul_eval, heval, Expr.eval_single, one_mul, LabeledHypergraph.perm_smul_eval]
  obtain ⟨S, β₀, hSsub, hFdecomp⟩ := Expr.fact_7 F hF_sym
  have hS_orb : ∀ gr ∈ S, ∃ hr ∈ E₀.support,
      (Expr.symClosure gr.1 gr.2 : Expr p q V) = Expr.symClosure hr.1 hr.2 := by
    intro ⟨K, r⟩ hKr
    have hFmem : (K, r) ∈ F.support := hSsub hKr
    rw [Finsupp.mem_support_iff] at hFmem
    have hFapply : F (K, r) = ∑ π ∈ R, (π • E₀) (K, r) := by
      simp only [F, Finset.sum_apply']
    have hex : ∃ π ∈ R, (π • E₀) (K, r) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hFmem
      rw [hFapply]
      exact Finset.sum_eq_zero hnone
    obtain ⟨π, _, hπ⟩ := hex
    rw [Expr.perm_smul_apply] at hπ
    refine ⟨(π⁻¹ • K, r), Finsupp.mem_support_iff.2 hπ, ?_⟩
    rw [symClosure_perm_smul_eq]
  choose g hg_mem hg_eq using fun (gr : ↥S) ↦ hS_orb gr.1 gr.2
  let β : (LabeledHypergraph p V × ZMod p) → ZMod q := fun hr ↦
    ∑ gr ∈ Finset.univ.filter (fun x : ↥S ↦ g x = hr), β₀ gr.1
  refine ⟨β, fun x ↦ ?_⟩
  rw [← hFeval x, hFdecomp, Expr.eval_finset_sum, ← Finset.sum_coe_sort S]
  have hdecomp_x :
      (∑ gr : ↥S, (β₀ gr.1 • (Expr.symClosure gr.1.1 gr.1.2 : Expr p q V)).eval x) =
      ∑ gr : ↥S, β₀ gr.1 * (Expr.symClosure (g gr).1 (g gr).2 : Expr p q V).eval x := by
    refine Finset.sum_congr rfl fun gr _ ↦ ?_
    rw [Expr.eval_smul, hg_eq gr]
  rw [hdecomp_x]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ↥S))
    (t := E₀.support) (g := g) (fun gr _ ↦ hg_mem gr)
    (fun gr ↦ β₀ gr.1 * (Expr.symClosure (g gr).1 (g gr).2 : Expr p q V).eval x)
  rw [← hfib]
  refine Finset.sum_congr rfl fun hr _ ↦ ?_
  dsimp only [β]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun gr hgr ↦ ?_
  have heq := (Finset.mem_filter.1 hgr).2
  rw [heq]

theorem IsFullySymmetric.mono {p : ℕ} {V : Type*} [DecidableEq V]
    {G : LabeledHypergraph p V} {C D : Finset V} (hCD : C ⊆ D)
    (hD : G.IsFullySymmetric D) : G.IsFullySymmetric C := by
  rw [LabeledHypergraph.isFullySymmetric_iff_symSubgroup_le] at hD ⊢
  intro π hπ
  exact hD fun v hvD ↦ hπ v fun hvC ↦ hvD (hCD hvC)

end PurificationHelpers

end Papers.lipics_stacs_2025_58
