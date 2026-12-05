module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Jouteur, "Symmetries of the
   q-deformed real projective line", arXiv:2503.02122 (v2), https://arxiv.org/abs/2503.02122.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02122.PositiveCFShapes

import Mathlib.Tactic.LinearCombination

/-!
# Coefficient Nonnegativity, `q = 0` Evaluations, and Coprimality

Proves coefficient nonnegativity of `posCFNumSharp`, `posCFDenSharp`, `posCFNumFlat`, and
`posCFDenFlat`, constant-term evaluations at `q = 0` (including the `(0, 1)`-interval vanishing
lemmas `posCF_sharp_eval_zero_of_head_zero` and `posCF_sharp_eval_zero_of_zero_head_lt_one`),
and coprimality in `ℤ[X]` (`posCF_sharp_coprime` and `posCF_flat_coprime`).

## Main declarations

* `posCF_sharp_coeff_nonneg`, `posCF_flat_coeff_nonneg`.
* `posCF_sharp_eval_zero`, `posCF_sharp_eval_zero_of_head_zero`,
  `posCF_sharp_eval_zero_of_zero_head_lt_one`, `posCF_flat_eval_zero`.
* `posCF_sharp_coprime`, `posCF_flat_coprime`.

## Source correspondence

* Section 2.2 (lines 734–781) of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open Polynomial

/-! ### 1. Coefficient Nonnegativity -/

private lemma poly_nonneg_add {p q : ℤ[X]} (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) :
    ∀ d, 0 ≤ (p + q).coeff d := fun d ↦ by
  rw [Polynomial.coeff_add]; exact add_nonneg (hp d) (hq d)

private lemma poly_nonneg_mul {p q : ℤ[X]} (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) :
    ∀ d, 0 ≤ (p * q).coeff d := fun d ↦ by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ⟨a, b⟩ _ ↦ mul_nonneg (hp a) (hq b)

private lemma poly_nonneg_X_pow (k d : ℕ) : 0 ≤ (X ^ k : ℤ[X]).coeff d := by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

private lemma poly_nonneg_X (d : ℕ) : 0 ≤ (X : ℤ[X]).coeff d := by
  simpa using poly_nonneg_X_pow 1 d

private lemma polyCFSharpPairAux_coeff_nonneg :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]), (∀ x ∈ rest, 1 ≤ x) →
      (∀ d, 0 ≤ u₂.coeff d) → (∀ d, 0 ≤ v₂.coeff d) →
      (∀ d, 0 ≤ u₁.coeff d) → (∀ d, 0 ≤ v₁.coeff d) →
      let p := posCFSharpPairAux u₂ v₂ u₁ v₁ rest
      (∀ d, 0 ≤ p.1.coeff d) ∧ (∀ d, 0 ≤ p.2.1.coeff d) ∧
        (∀ d, 0 ≤ p.2.2.1.coeff d) ∧ (∀ d, 0 ≤ p.2.2.2.coeff d)
  | [], _, _, _, _, _, hu2, hv2, hu1, hv1 => by
    rw [posCFSharpPairAux_nil]; exact ⟨hu2, hv2, hu1, hv1⟩
  | [a], _, _, _, _, _, hu2, hv2, hu1, hv1 => by
    rw [posCFSharpPairAux_singleton]
    refine ⟨?_, ?_, hu2, hv2⟩
    · exact poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hu2)
        hu1
    · exact poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hv2)
        hv1
  | a :: b :: rest, u₂, v₂, u₁, v₁, hpos, hu2, hv2, hu1, hv1 => by
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have hu3 : ∀ d, 0 ≤ (X * polyQRight a.toNat * u₂ + u₁).coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hu2)
        hu1
    have hv3 : ∀ d, 0 ≤ (X * polyQRight a.toNat * v₂ + v₁).coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hv2)
        hv1
    have hu4 : ∀ d, 0 ≤ (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) +
        X ^ (a.toNat + b.toNat) * u₂).coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hu3)
        (poly_nonneg_mul (poly_nonneg_X_pow _) hu2)
    have hv4 : ∀ d, 0 ≤ (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) +
        X ^ (a.toNat + b.toNat) * v₂).coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hv3)
        (poly_nonneg_mul (poly_nonneg_X_pow _) hv2)
    rw [posCFSharpPairAux_cons_cons]
    exact polyCFSharpPairAux_coeff_nonneg rest _ _ _ _ hrest hu4 hv4 hu3 hv3

private lemma posCFSharp_head_nonneg {a₁ : ℤ} (ha₁ : 0 ≤ a₁) :
    (∀ d, 0 ≤ (posCFSharpHead a₁).1.coeff d) ∧
      (∀ d, 0 ≤ (posCFSharpHead a₁).2.coeff d) := by
  rw [posCFSharpHead_nonneg ha₁]
  refine ⟨polyQRight_coeff_nonneg a₁.toNat, fun d ↦ ?_⟩
  rw [Polynomial.coeff_one]
  split_ifs <;> omega

/-- When `a₁ ≥ 0` (in particular whenever all entries of `l` are `≥ 1`), `posCFNumSharp l` and
`posCFDenSharp l` have nonnegative integer coefficients. -/
theorem posCF_sharp_coeff_nonneg {l : List ℤ} (hl : IsPosCF l)
    (h0 : 0 ≤ l.head (isPosCF_ne_nil hl)) (d : ℕ) :
    0 ≤ (posCFNumSharp l).coeff d ∧ 0 ≤ (posCFDenSharp l).coeff d := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · rw [posCFNumSharp_singleton, posCFDenSharp_singleton]
      exact ⟨(posCFSharp_head_nonneg h0).1 d, (posCFSharp_head_nonneg h0).2 d⟩
    · have ha₁ : 0 ≤ a₁ := h0
      have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
      have hp₁ := posCFSharp_head_nonneg ha₁
      have hu2 : ∀ k, 0 ≤ (polyQRight a₂.toNat * (posCFSharpHead a₁).1 +
          X ^ (a₁.toNat + a₂.toNat - 1)).coeff k :=
        poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.1)
          (poly_nonneg_X_pow _)
      have hv2 : ∀ k, 0 ≤ (polyQRight a₂.toNat * (posCFSharpHead a₁).2).coeff k :=
        poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.2
      have haux := polyCFSharpPairAux_coeff_nonneg tl _ _ _ _ htl hu2 hv2 hp₁.1 hp₁.2
      rw [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons]
      exact ⟨haux.1 d, haux.2.1 d⟩

private lemma posCFFlatPairAux_coeff_nonneg_of_odd :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]), Odd rest.length → (∀ x ∈ rest, 1 ≤ x) →
      (∀ d, 0 ≤ u₂.coeff d) → (∀ d, 0 ≤ v₂.coeff d) →
      (∀ d, 0 ≤ u₁.coeff d) → (∀ d, 0 ≤ v₁.coeff d) →
      let p := posCFFlatPairAux u₂ v₂ u₁ v₁ rest
      (∀ d, 0 ≤ p.1.coeff d) ∧ (∀ d, 0 ≤ p.2.coeff d)
  | [], _, _, _, _, ho, _, _, _, _, _ => by rcases ho with ⟨k, hk⟩; simp at hk
  | [a], _, _, _, _, _, _, hu2, hv2, hu1, hv1 => by
    rw [posCFFlatPairAux_singleton]
    exact ⟨poly_nonneg_add (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X
        (polyQLeft_coeff_nonneg a.toNat)) hu2) hu1,
      poly_nonneg_add (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X
        (polyQLeft_coeff_nonneg a.toNat)) hv2) hv1⟩
  | a :: b :: rest, u₂, v₂, u₁, v₁, ho, hpos, hu2, hv2, hu1, hv1 => by
    have hrest_odd : Odd rest.length := by
      rcases ho with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have hu3 : ∀ d, 0 ≤ (X * polyQRight a.toNat * u₂ + u₁).coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hu2)
        hu1
    have hv3 : ∀ d, 0 ≤ (X * polyQRight a.toNat * v₂ + v₁).coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hv2)
        hv1
    have hu4 : ∀ d, 0 ≤ (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) +
        X ^ (a.toNat + b.toNat) * u₂).coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hu3)
        (poly_nonneg_mul (poly_nonneg_X_pow _) hu2)
    have hv4 : ∀ d, 0 ≤ (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) +
        X ^ (a.toNat + b.toNat) * v₂).coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hv3)
        (poly_nonneg_mul (poly_nonneg_X_pow _) hv2)
    rw [posCFFlatPairAux_cons_cons]
    exact posCFFlatPairAux_coeff_nonneg_of_odd rest _ _ _ _ hrest_odd hrest hu4 hv4 hu3 hv3

private lemma posCF_flat_coeff_nonneg_of_odd {l : List ℤ} (hl : IsPosCF l) (hodd : Odd l.length)
    (h1 : 1 ≤ l.head (isPosCF_ne_nil hl)) (d : ℕ) :
    0 ≤ (posCFNumFlat l).coeff d ∧ 0 ≤ (posCFDenFlat l).coeff d := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · have ha₁ : 1 ≤ a₁ := h1
      rw [posCFNumFlat_singleton_pos ha₁, posCFDenFlat_singleton_pos ha₁]
      refine ⟨polyQLeft_coeff_nonneg a₁.toNat d, ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> omega
    · have htl_odd : Odd tl.length := by
        rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
      have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
      have ha₁ : 0 ≤ a₁ := by change 1 ≤ a₁ at h1; omega
      have hp₁ := posCFSharp_head_nonneg ha₁
      have hu2 : ∀ k, 0 ≤ (polyQRight a₂.toNat * (posCFSharpHead a₁).1 +
          X ^ (a₁.toNat + a₂.toNat - 1)).coeff k :=
        poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.1)
          (poly_nonneg_X_pow _)
      have hv2 : ∀ k, 0 ≤ (polyQRight a₂.toNat * (posCFSharpHead a₁).2).coeff k :=
        poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.2
      have haux := posCFFlatPairAux_coeff_nonneg_of_odd tl _ _ _ _ htl_odd htl
        hu2 hv2 hp₁.1 hp₁.2
      rw [posCFNumFlat_cons_cons, posCFDenFlat_cons_cons]
      exact ⟨haux.1 d, haux.2 d⟩

private lemma posCF_flat_even_step_eq (u v : ℤ[X]) {b c : ℤ} (hc : 1 ≤ c) :
    let u₃ := X * polyQRight b.toNat * u + v
    let u₄ := polyQRight c.toNat * u₃ + X ^ (b.toNat + c.toNat) * u
    X * u₄ + (1 - X) * u₃ =
      X ^ 2 * (polyQRight (c.toNat - 1) * u₃) + X ^ (b.toNat + c.toNat + 1) * u + u₃ := by
  have hc1 : 1 ≤ c.toNat := by omega
  have hqc : polyQRight c.toNat = 1 + X * polyQRight (c.toNat - 1) := by
    simpa [Nat.sub_add_cancel hc1] using polyQRight_succ' (c.toNat - 1)
  dsimp only
  rw [hqc, pow_succ (X : ℤ[X]) (b.toNat + c.toNat)]
  ring

private lemma posCFFlatPairAux_even_coeff_nonneg :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]), Even rest.length → (∀ x ∈ rest, 1 ≤ x) →
      (∀ d, 0 ≤ u₂.coeff d) → (∀ d, 0 ≤ v₂.coeff d) →
      (∀ d, 0 ≤ u₁.coeff d) → (∀ d, 0 ≤ v₁.coeff d) →
      (∀ d, 0 ≤ (X * u₂ + (1 - X) * u₁).coeff d) →
      (∀ d, 0 ≤ (X * v₂ + (1 - X) * v₁).coeff d) →
      let q := posCFFlatPairAux u₂ v₂ u₁ v₁ rest
      (∀ d, 0 ≤ q.1.coeff d) ∧ (∀ d, 0 ≤ q.2.coeff d)
  | [], _, _, _, _, _, _, _, _, _, _, hfu, hfv => by
    rw [posCFFlatPairAux_nil]; exact ⟨hfu, hfv⟩
  | [_], _, _, _, _, hev, _, _, _, _, _, _, _ => by
    rcases hev with ⟨k, hk⟩; simp at hk; omega
  | a :: b :: rest, u₂, v₂, u₁, v₁, hev, hpos, hu2, hv2, hu1, hv1, _, _ => by
    have hb : 1 ≤ b := hpos b (by simp)
    have hrest_ev : Even rest.length := by
      rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    set u₃ := X * polyQRight a.toNat * u₂ + u₁
    set v₃ := X * polyQRight a.toNat * v₂ + v₁
    set u₄ := polyQRight b.toNat * u₃ + X ^ (a.toNat + b.toNat) * u₂
    set v₄ := polyQRight b.toNat * v₃ + X ^ (a.toNat + b.toNat) * v₂
    have hu3_nn : ∀ d, 0 ≤ u₃.coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hu2)
        hu1
    have hv3_nn : ∀ d, 0 ≤ v₃.coeff d :=
      poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_mul poly_nonneg_X (polyQRight_coeff_nonneg a.toNat)) hv2)
        hv1
    have hu4_nn : ∀ d, 0 ≤ u₄.coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hu3_nn)
        (poly_nonneg_mul (poly_nonneg_X_pow (a.toNat + b.toNat)) hu2)
    have hv4_nn : ∀ d, 0 ≤ v₄.coeff d :=
      poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg b.toNat) hv3_nn)
        (poly_nonneg_mul (poly_nonneg_X_pow (a.toNat + b.toNat)) hv2)
    have hfu4 : ∀ d, 0 ≤ (X * u₄ + (1 - X) * u₃).coeff d := fun d ↦ by
      rw [posCF_flat_even_step_eq u₂ u₁ hb]
      exact poly_nonneg_add (poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_X_pow 2)
          (poly_nonneg_mul (polyQRight_coeff_nonneg (b.toNat - 1)) hu3_nn))
        (poly_nonneg_mul (poly_nonneg_X_pow (a.toNat + b.toNat + 1)) hu2)) hu3_nn d
    have hfv4 : ∀ d, 0 ≤ (X * v₄ + (1 - X) * v₃).coeff d := fun d ↦ by
      rw [posCF_flat_even_step_eq v₂ v₁ hb]
      exact poly_nonneg_add (poly_nonneg_add
        (poly_nonneg_mul (poly_nonneg_X_pow 2)
          (poly_nonneg_mul (polyQRight_coeff_nonneg (b.toNat - 1)) hv3_nn))
        (poly_nonneg_mul (poly_nonneg_X_pow (a.toNat + b.toNat + 1)) hv2)) hv3_nn d
    rw [posCFFlatPairAux_cons_cons]
    exact posCFFlatPairAux_even_coeff_nonneg rest u₄ v₄ u₃ v₃ hrest_ev hrest
      hu4_nn hv4_nn hu3_nn hv3_nn hfu4 hfv4

/-- When `1 ≤ a₁` (all entries of `l` are `≥ 1`), `posCFNumFlat l` and `posCFDenFlat l` have
nonnegative integer coefficients. -/
theorem posCF_flat_coeff_nonneg {l : List ℤ} (hl : IsPosCF l)
    (h1 : 1 ≤ l.head (isPosCF_ne_nil hl)) (d : ℕ) :
    0 ≤ (posCFNumFlat l).coeff d ∧ 0 ≤ (posCFDenFlat l).coeff d := by
  rcases Nat.even_or_odd l.length with hev | ho
  · rcases l with _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩
    · exact absurd rfl (isPosCF_ne_nil hl)
    · simp at hev
    · have ha₁ : 1 ≤ a₁ := h1
      have ha₁_nn : 0 ≤ a₁ := by omega
      have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
      have hna1 : 1 ≤ a₁.toNat := by omega
      have hna2 : 1 ≤ a₂.toNat := by omega
      have hrest_ev : Even rest.length := by
        rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by simp at hk ⊢; omega⟩
      have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
      have hp₁ := posCFSharp_head_nonneg ha₁_nn
      set u₂ := polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1)
      set v₂ := polyQRight a₂.toNat * (posCFSharpHead a₁).2
      have hu2_nn : ∀ k, 0 ≤ u₂.coeff k :=
        poly_nonneg_add (poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.1)
          (poly_nonneg_X_pow _)
      have hv2_nn : ∀ k, 0 ≤ v₂.coeff k :=
        poly_nonneg_mul (polyQRight_coeff_nonneg a₂.toNat) hp₁.2
      have hfu2 : ∀ k, 0 ≤ (X * u₂ + (1 - X) * (posCFSharpHead a₁).1).coeff k := by
        have hqb : (1 - X : ℤ[X]) * polyQRight a₁.toNat = 1 - X ^ a₁.toNat := by
          have h := QAnalogue.qInt_mul_sub_one (X : ℤ[X]) a₁.toNat
          rw [← QAnalogue.polyQInt_def, ← polyQRight_def] at h
          linear_combination -h
        have hqa : polyQRight a₂.toNat = 1 + X * polyQRight (a₂.toNat - 1) := by
          simpa [Nat.sub_add_cancel hna2] using polyQRight_succ' (a₂.toNat - 1)
        have hpow : (X : ℤ[X]) * X ^ (a₁.toNat + a₂.toNat - 1) =
            X ^ (a₁.toNat + a₂.toNat) := by
          rw [← pow_succ']; congr 1; omega
        have hid : X * u₂ + (1 - X) * (posCFSharpHead a₁).1 =
            polyQRight a₁.toNat + X ^ 2 * (polyQRight (a₂.toNat - 1) * polyQRight a₁.toNat) +
              X ^ (a₁.toNat + a₂.toNat) := by
          simp only [u₂, posCFSharpHead_nonneg ha₁_nn]
          calc X * (polyQRight a₂.toNat * polyQRight a₁.toNat + X ^ (a₁.toNat + a₂.toNat - 1)) +
                (1 - X) * polyQRight a₁.toNat
              = X * polyQRight a₂.toNat * polyQRight a₁.toNat +
                  X * X ^ (a₁.toNat + a₂.toNat - 1) + (1 - X) * polyQRight a₁.toNat := by ring
            _ = X * (1 + X * polyQRight (a₂.toNat - 1)) * polyQRight a₁.toNat +
                  X ^ (a₁.toNat + a₂.toNat) + (1 - X ^ a₁.toNat) := by
                rw [hqa, hpow, hqb]
            _ = polyQRight a₁.toNat +
                  X ^ 2 * (polyQRight (a₂.toNat - 1) * polyQRight a₁.toNat) +
                  X ^ (a₁.toNat + a₂.toNat) := by
                linear_combination -hqb
        intro k; rw [hid]
        exact poly_nonneg_add (poly_nonneg_add (polyQRight_coeff_nonneg a₁.toNat)
          (poly_nonneg_mul (poly_nonneg_X_pow 2)
            (poly_nonneg_mul (polyQRight_coeff_nonneg (a₂.toNat - 1))
              (polyQRight_coeff_nonneg a₁.toNat))))
          (poly_nonneg_X_pow (a₁.toNat + a₂.toNat)) k
      have hfv2 : ∀ k, 0 ≤ (X * v₂ + (1 - X) * (posCFSharpHead a₁).2).coeff k := by
        have hqa : polyQRight a₂.toNat = 1 + X * polyQRight (a₂.toNat - 1) := by
          simpa [Nat.sub_add_cancel hna2] using polyQRight_succ' (a₂.toNat - 1)
        have hid : X * v₂ + (1 - X) * (posCFSharpHead a₁).2 =
            1 + X ^ 2 * polyQRight (a₂.toNat - 1) := by
          simp only [v₂, posCFSharpHead_nonneg ha₁_nn, mul_one]
          rw [hqa]; ring
        intro k; rw [hid]
        have h1_nn : ∀ m, 0 ≤ (1 : ℤ[X]).coeff m := fun m ↦ by
          rw [Polynomial.coeff_one]; split_ifs <;> omega
        exact poly_nonneg_add h1_nn
          (poly_nonneg_mul (poly_nonneg_X_pow 2) (polyQRight_coeff_nonneg _)) k
      have haux := posCFFlatPairAux_even_coeff_nonneg rest u₂ v₂
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 hrest_ev hrest
        hu2_nn hv2_nn hp₁.1 hp₁.2 hfu2 hfv2
      rw [posCFNumFlat_cons_cons, posCFDenFlat_cons_cons]
      exact ⟨haux.1 d, haux.2 d⟩
  · exact posCF_flat_coeff_nonneg_of_odd hl ho h1 d

/-! ### 2. Constant-Term Evaluations at `q = 0` and Coprimality -/

private lemma posCF_sharp_eval_zero_aux :
    ∀ (rest : List ℤ) (u₂ v₂ u₁ v₁ : ℤ[X]), (∀ x ∈ rest, 1 ≤ x) →
      (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).1.eval 0 =
        (if rest = [] then u₂.eval 0 else u₁.eval 0) ∧
      (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).2.1.eval 0 =
        (if rest = [] then v₂.eval 0 else v₁.eval 0) ∧
      (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).2.2.1.eval 0 =
        (if rest = [] then u₁.eval 0 else if rest.length = 1 then u₂.eval 0 else u₁.eval 0) ∧
      (posCFSharpPairAux u₂ v₂ u₁ v₁ rest).2.2.2.eval 0 =
        (if rest = [] then v₁.eval 0 else if rest.length = 1 then v₂.eval 0 else v₁.eval 0)
  | [], _, _, _, _, _ => by rw [posCFSharpPairAux_nil]; simp
  | [a], u₂, v₂, u₁, v₁, _ => by rw [posCFSharpPairAux_singleton]; simp
  | a :: b :: rest, u₂, v₂, u₁, v₁, hpos => by
    have hb : 1 ≤ b := hpos b (by simp)
    have hnb : 1 ≤ b.toNat := by omega
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
    have ih := posCF_sharp_eval_zero_aux rest
      (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) + X ^ (a.toNat + b.toNat) * u₂)
      (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) + X ^ (a.toNat + b.toNat) * v₂)
      (X * polyQRight a.toNat * u₂ + u₁) (X * polyQRight a.toNat * v₂ + v₁) hrest
    have hxpow : (X ^ (a.toNat + b.toNat) : ℤ[X]).eval 0 = 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
    have h1 : (polyQRight b.toNat * (X * polyQRight a.toNat * u₂ + u₁) +
        X ^ (a.toNat + b.toNat) * u₂).eval 0 = u₁.eval 0 := by
      simp [polyQRight_eval_zero hnb, hxpow]
    have h2 : (polyQRight b.toNat * (X * polyQRight a.toNat * v₂ + v₁) +
        X ^ (a.toNat + b.toNat) * v₂).eval 0 = v₁.eval 0 := by
      simp [polyQRight_eval_zero hnb, hxpow]
    have h3 : (X * polyQRight a.toNat * u₂ + u₁).eval 0 = u₁.eval 0 := by simp
    have h4 : (X * polyQRight a.toNat * v₂ + v₁).eval 0 = v₁.eval 0 := by simp
    rw [posCFSharpPairAux_cons_cons]
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    rw [ih1, ih2, ih3, ih4, h1, h2, h3, h4]
    cases rest <;> simp

/-- Constant-term evaluations `(posCFNumSharp l).eval 0` and `(posCFDenSharp l).eval 0`:
if `0 ≤ l.head`, `(posCFDenSharp l).eval 0 = 1`; if `1 ≤ l.head`, both equal `1`; if
`l.head < 0` and `l` is not of length `2` ending in `1`, then `(posCFNumSharp l).eval 0 = -1`. -/
theorem posCF_sharp_eval_zero {l : List ℤ} (hl : IsPosCF l) :
    (0 ≤ l.head (isPosCF_ne_nil hl) → (posCFDenSharp l).eval 0 = 1) ∧
      (1 ≤ l.head (isPosCF_ne_nil hl) →
        (posCFNumSharp l).eval 0 = 1 ∧ (posCFDenSharp l).eval 0 = 1) ∧
      (l.head (isPosCF_ne_nil hl) < 0 →
        ¬ (l.length = 2 ∧ l.getLast (isPosCF_ne_nil hl) = 1) →
        (posCFNumSharp l).eval 0 = -1) := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha _ ↦ ?_⟩
      · have ha0 : 0 ≤ a₁ := ha
        change (posCFDenSharp [a₁]).eval 0 = 1
        rw [posCFDenSharp_singleton_nonneg ha0, Polynomial.eval_one]
      · have ha0 : 0 ≤ a₁ := by change 1 ≤ a₁ at ha; omega
        have hna : 1 ≤ a₁.toNat := by change 1 ≤ a₁ at ha; omega
        change (posCFNumSharp [a₁]).eval 0 = 1 ∧ (posCFDenSharp [a₁]).eval 0 = 1
        rw [posCFNumSharp_singleton_nonneg ha0, posCFDenSharp_singleton_nonneg ha0,
          polyQRight_eval_zero hna, Polynomial.eval_one]
        exact ⟨rfl, rfl⟩
      · have hlt : a₁ < 0 := ha
        have hk : 1 ≤ (-a₁).toNat := by omega
        change (posCFNumSharp [a₁]).eval 0 = -1
        rw [posCFNumSharp_singleton_neg hlt, Polynomial.eval_neg, polyQRight_eval_zero hk]
    · have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
      have hna2 : 1 ≤ a₂.toNat := by omega
      have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
      have haux := posCF_sharp_eval_zero_aux tl
        (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
        (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
        (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 htl
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha hne ↦ ?_⟩
      · have ha₁ : 0 ≤ a₁ := ha
        rcases haux with ⟨_, hv, _⟩
        change (posCFDenSharp (a₁ :: a₂ :: tl)).eval 0 = 1
        rw [posCFDenSharp_cons_cons, hv, posCFSharpHead_nonneg ha₁]
        cases tl <;> simp [polyQRight_eval_zero hna2]
      · have ha₁ : 0 ≤ a₁ := by change 1 ≤ a₁ at ha; omega
        have hna1 : 1 ≤ a₁.toNat := by change 1 ≤ a₁ at ha; omega
        rcases haux with ⟨hu, hv, _⟩
        change (posCFNumSharp (a₁ :: a₂ :: tl)).eval 0 = 1 ∧
          (posCFDenSharp (a₁ :: a₂ :: tl)).eval 0 = 1
        rw [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons, hu, hv, posCFSharpHead_nonneg ha₁]
        cases tl with
        | nil =>
          have hpow : (X ^ (a₁.toNat + a₂.toNat - 1) : ℤ[X]).eval 0 = 0 := by
            rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
          simp [polyQRight_eval_zero hna1, polyQRight_eval_zero hna2, hpow]
        | cons c cs =>
          simp [polyQRight_eval_zero hna1]
      · have ha₁ : a₁ < 0 := ha
        have hna1 : a₁.toNat = 0 := by omega
        have hk : 1 ≤ (-a₁).toNat := by omega
        rcases haux with ⟨hu, _⟩
        change (posCFNumSharp (a₁ :: a₂ :: tl)).eval 0 = -1
        rw [posCFNumSharp_cons_cons, hu, posCFSharpHead_neg ha₁]
        cases tl with
        | nil =>
          have ha2_ne1 : a₂ ≠ 1 := fun h1 ↦ hne ⟨rfl, by simp [h1]⟩
          have ha2_ge2 : 2 ≤ a₂.toNat := by omega
          have hpow0 : (X ^ (a₁.toNat + a₂.toNat - 1) : ℤ[X]).eval 0 = 0 := by
            rw [hna1, zero_add, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
          simp [polyQRight_eval_zero hna2, polyQRight_eval_zero hk, hpow0]
        | cons c cs =>
          simp [polyQRight_eval_zero hk]

/-- For `0 :: a₂ :: tl` with `a₂ ≥ 2` or `tl ≠ []` (corresponding to rationals in `(0, 1)`),
`posCFNumSharp (0 :: a₂ :: tl)` vanishes at `q = 0` and `posCFDenSharp (0 :: a₂ :: tl)`
evaluates to `1` at `q = 0`. -/
theorem posCF_sharp_eval_zero_of_head_zero {a₂ : ℤ} {tl : List ℤ}
    (hl : IsPosCF (0 :: a₂ :: tl)) (hlt : 2 ≤ a₂ ∨ tl ≠ []) :
    (posCFNumSharp (0 :: a₂ :: tl)).eval 0 = 0 ∧
      (posCFDenSharp (0 :: a₂ :: tl)).eval 0 = 1 := by
  have hv : (posCFDenSharp (0 :: a₂ :: tl)).eval 0 = 1 :=
    (posCF_sharp_eval_zero hl).1 (le_refl 0)
  refine ⟨?_, hv⟩
  have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦
    (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
  have haux := (posCF_sharp_eval_zero_aux tl
    (polyQRight a₂.toNat * (posCFSharpHead 0).1 + X ^ ((0 : ℤ).toNat + a₂.toNat - 1))
    (polyQRight a₂.toNat * (posCFSharpHead 0).2)
    (posCFSharpHead 0).1 (posCFSharpHead 0).2 htl).1
  rw [posCFNumSharp_cons_cons, haux, posCFSharpHead_nonneg (le_refl 0)]
  cases tl with
  | nil =>
    have ha2 : 2 ≤ a₂ := hlt.resolve_right (fun h ↦ h rfl)
    have hexp : a₂.toNat - 1 ≠ 0 := by omega
    simp [polyQRight_zero, hexp]
  | cons c cs =>
    simp [polyQRight_zero]

/-- For any positive continued fraction `0 :: rest` evaluating strictly below `1` (in
particular any `r ∈ [0, 1)`), `posCFNumSharp (0 :: rest)` vanishes at `q = 0` and
`posCFDenSharp (0 :: rest)` evaluates to `1` at `q = 0`. -/
theorem posCF_sharp_eval_zero_of_zero_head_lt_one {rest : List ℤ}
    (hl : IsPosCF (0 :: rest))
    (hlt : GenContFract.evalCF ((0 :: rest).map (Int.cast : ℤ → ℚ)) < 1) :
    (posCFNumSharp (0 :: rest)).eval 0 = 0 ∧
      (posCFDenSharp (0 :: rest)).eval 0 = 1 := by
  rcases rest with _ | ⟨a₂, tl⟩
  · simp [posCFNumSharp_singleton_nonneg (le_refl 0),
      posCFDenSharp_singleton_nonneg (le_refl 0)]
  · refine posCF_sharp_eval_zero_of_head_zero hl ?_
    cases tl with
    | nil =>
      left
      have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
      by_contra hlt2
      have ha2_eq : a₂ = 1 := by omega
      subst ha2_eq
      simp at hlt
    | cons c cs => exact Or.inr (List.cons_ne_nil c cs)

/-- Constant-term evaluations of `posCFNumFlat l` and `posCFDenFlat l`:
for every `IsPosCF l`, either `(posCFNumFlat l).eval 0 ∈ {1, -1}` or
`(posCFDenFlat l).eval 0 = 1`, and when `1 ≤ l.head` with `2 ≤ l.length ∨ 2 ≤ l.head` both
constant terms equal `1`. -/
theorem posCF_flat_eval_zero {l : List ℤ} (hl : IsPosCF l) :
    ((posCFNumFlat l).eval 0 = 1 ∨ (posCFNumFlat l).eval 0 = -1 ∨
      (posCFDenFlat l).eval 0 = 1) ∧
      (1 ≤ l.head (isPosCF_ne_nil hl) → 2 ≤ l.length ∨ 2 ≤ l.head (isPosCF_ne_nil hl) →
        (posCFNumFlat l).eval 0 = 1 ∧ (posCFDenFlat l).eval 0 = 1) := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · constructor
      · by_cases h1 : 1 ≤ a₁
        · exact Or.inr (Or.inr (by simp [posCFDenFlat_singleton_pos h1]))
        · by_cases h0 : a₁ = 0
          · subst h0; right; left
            rw [posCFNumFlat_singleton_zero]; simp
          · have hlt : a₁ < 0 := by omega
            right; left
            rw [posCFNumFlat_singleton_neg hlt]; simp
      · rintro ha₁ (hlen | ha2)
        · simp at hlen
        · have ha1 : 1 ≤ a₁ := ha₁
          have ha2' : 2 ≤ a₁.toNat := by change 2 ≤ a₁ at ha2; omega
          change (posCFNumFlat [a₁]).eval 0 = 1 ∧ (posCFDenFlat [a₁]).eval 0 = 1
          rw [posCFNumFlat_singleton_pos ha1, posCFDenFlat_singleton_pos ha1]
          simp [polyQLeft_eval_zero ha2']
    · have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
      have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦
        (isPosCF_cons_iff.mp hl) x (List.mem_cons_of_mem a₂ hx)
      have hpair : (posCFNumFlat (a₁ :: a₂ :: tl)).eval 0 = (posCFSharpHead a₁).1.eval 0 ∧
          (posCFDenFlat (a₁ :: a₂ :: tl)).eval 0 = (posCFSharpHead a₁).2.eval 0 := by
        rcases Nat.even_or_odd tl.length with hev | ho
        · have hev_full : Even (a₁ :: a₂ :: tl).length := by
            rcases hev with ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]; omega⟩
          rw [posCF_bbl_num hev_full (by simp), posCF_bbl_den hev_full (by simp)]
          have haux := posCF_sharp_eval_zero_aux tl
            (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
            (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
            (posCFSharpHead a₁).1 (posCFSharpHead a₁).2 htl
          have hprev := posCFSharpPair_prev_eq_dropLast a₁ a₂ tl
          dsimp only at haux hprev
          rw [posCFNumSharp_cons_cons, posCFDenSharp_cons_cons, posCFNumSharp_def,
            posCFDenSharp_def, ← hprev]
          cases tl with
          | nil => simp [haux.2.2.1, haux.2.2.2]
          | cons d ds =>
            have hds : ds ≠ [] := fun h ↦ by
              subst h; rcases hev with ⟨k, hk⟩; simp at hk; omega
            simp [haux.2.2.1, haux.2.2.2, hds]
        · obtain ⟨p, c, hp_ev, hpa⟩ := list_odd_split ho
          have hev_p : Even (a₁ :: a₂ :: p).length := by
            rcases hp_ev with ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]; omega⟩
          have hpa_full : a₁ :: a₂ :: tl = (a₁ :: a₂ :: p) ++ [c] := by rw [hpa]; rfl
          rw [hpa_full, posCF_odd_flat_num hev_p (by simp), posCF_odd_flat_den hev_p (by simp)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
            zero_add]
          cases p with
          | nil =>
            have hdl : ([a₁, a₂] : List ℤ).dropLast = [a₁] := rfl
            rw [hdl, posCFNumSharp_singleton, posCFDenSharp_singleton]
            exact ⟨rfl, rfl⟩
          | cons d ds =>
            have haux := posCF_sharp_eval_zero_aux (d :: ds)
              (polyQRight a₂.toNat * (posCFSharpHead a₁).1 + X ^ (a₁.toNat + a₂.toNat - 1))
              (polyQRight a₂.toNat * (posCFSharpHead a₁).2)
              (posCFSharpHead a₁).1 (posCFSharpHead a₁).2
              (fun x hx ↦ htl x (hpa ▸ List.mem_append_left [c] hx))
            have hprev := posCFSharpPair_prev_eq_dropLast a₁ a₂ (d :: ds)
            dsimp only at haux hprev
            rw [posCFNumSharp_def, posCFDenSharp_def, ← hprev]
            have hds : ds ≠ [] := fun h ↦ by
              subst h; rcases hp_ev with ⟨k, hk⟩; simp at hk; omega
            simp [haux.2.2.1, haux.2.2.2, hds]
      obtain ⟨hu0, hv0⟩ := hpair
      constructor
      · by_cases ha0 : 0 ≤ a₁
        · right; right; rw [hv0, posCFSharpHead_nonneg ha0]; simp
        · have ha_lt : a₁ < 0 := by omega
          have hk : 1 ≤ (-a₁).toNat := by omega
          right; left; rw [hu0, posCFSharpHead_neg ha_lt]; simp [polyQRight_eval_zero hk]
      · intro ha₁ _
        have hna1 : 1 ≤ a₁.toNat := by change 1 ≤ a₁ at ha₁; omega
        have ha0 : 0 ≤ a₁ := by omega
        rw [hu0, hv0, posCFSharpHead_nonneg ha0]
        simp [polyQRight_eval_zero hna1]

private lemma isCoprime_X_pow_of_eval_zero {p : ℤ[X]} (hp : p.eval 0 = 1 ∨ p.eval 0 = -1)
    (k : ℕ) : IsCoprime p (X ^ k) := by
  have h0 : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    simpa [Polynomial.coeff_zero_eq_eval_zero] using hp
  have hX : IsCoprime p X := by
    rcases h0 with h1 | hm1
    · refine ⟨1, -p.divX, ?_⟩
      have hx := Polynomial.X_mul_divX_add p
      rw [h1, map_one] at hx
      linear_combination -hx
    · refine ⟨-1, p.divX, ?_⟩
      have hx := Polynomial.X_mul_divX_add p
      rw [hm1, map_neg, map_one] at hx
      linear_combination hx
  exact hX.pow_right

/-- Coprimality of the sharp continued-fraction polynomials `U^♯, V^♯ ∈ ℤ[X]` for every `IsPosCF l`
except the degenerate negative-head length-2 case `[a₁, 1]` with `a₁ < 0` (where `X` divides both
`U^♯` and `V^♯`). -/
theorem posCF_sharp_coprime {l : List ℤ} (hl : IsPosCF l)
    (hdeg : ¬ (l.length = 2 ∧ l.head (isPosCF_ne_nil hl) < 0 ∧
      l.getLast (isPosCF_ne_nil hl) = 1)) :
    IsCoprime (posCFNumSharp l) (posCFDenSharp l) := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · by_cases ha₁ : 0 ≤ a₁
      · rw [posCFDenSharp_singleton_nonneg ha₁]; exact isCoprime_one_right
      · have hlt : a₁ < 0 := by omega
        rw [posCFNumSharp_singleton_neg hlt, posCFDenSharp_singleton_neg hlt]
        have hk : 1 ≤ (-a₁).toNat := by omega
        refine isCoprime_X_pow_of_eval_zero (Or.inr ?_) _
        simp [polyQRight_eval_zero hk]
    · have ha₂ : 1 ≤ a₂ := (isPosCF_cons_iff.mp hl) a₂ List.mem_cons_self
      rcases Nat.even_or_odd (a₁ :: a₂ :: tl).length with hev | ho
      · have hcas := posCF_sharp_cassini hl hev
        by_cases ha₁ : 0 ≤ a₁
        · have hv0 : (posCFDenSharp (a₁ :: a₂ :: tl)).eval 0 = 1 :=
            (posCF_sharp_eval_zero hl).1 ha₁
          have hcop : IsCoprime (posCFDenSharp (a₁ :: a₂ :: tl))
              (X ^ (((a₁ :: a₂ :: tl).map Int.natAbs).sum - 1)) :=
            isCoprime_X_pow_of_eval_zero (Or.inl hv0) _
          have hdvd : IsCoprime (posCFDenSharp (a₁ :: a₂ :: tl))
              (posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenSharp (a₁ :: a₂ :: tl).dropLast -
                posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumSharp (a₁ :: a₂ :: tl).dropLast) := by
            rwa [hcas]
          have hmul : IsCoprime (posCFDenSharp (a₁ :: a₂ :: tl))
              (posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenSharp (a₁ :: a₂ :: tl).dropLast) := by
            rcases hdvd with ⟨u, v, huv⟩
            refine ⟨u - v * posCFNumSharp (a₁ :: a₂ :: tl).dropLast, v, ?_⟩
            linear_combination huv
          exact hmul.of_mul_right_left.symm
        · have hlt : a₁ < 0 := by omega
          have hne : ¬ ((a₁ :: a₂ :: tl).length = 2 ∧
              (a₁ :: a₂ :: tl).getLast (isPosCF_ne_nil hl) = 1) := fun ⟨h2, hgl⟩ ↦
            hdeg ⟨h2, hlt, hgl⟩
          have hu0 : (posCFNumSharp (a₁ :: a₂ :: tl)).eval 0 = -1 :=
            (posCF_sharp_eval_zero hl).2.2 hlt hne
          have hcop : IsCoprime (posCFNumSharp (a₁ :: a₂ :: tl))
              (X ^ (((a₁ :: a₂ :: tl).map Int.natAbs).sum - 1)) :=
            isCoprime_X_pow_of_eval_zero (Or.inr hu0) _
          have hdvd : IsCoprime (posCFNumSharp (a₁ :: a₂ :: tl))
              (posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenSharp (a₁ :: a₂ :: tl).dropLast -
                posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumSharp (a₁ :: a₂ :: tl).dropLast) := by
            rwa [hcas]
          have hmul : IsCoprime (posCFNumSharp (a₁ :: a₂ :: tl))
              (posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumSharp (a₁ :: a₂ :: tl).dropLast) := by
            rcases hdvd with ⟨u, v, huv⟩
            refine ⟨u + v * posCFDenSharp (a₁ :: a₂ :: tl).dropLast, -v, ?_⟩
            linear_combination huv
          exact hmul.of_mul_right_left
      · obtain ⟨p, c, hp_ev, hpa⟩ := list_odd_split ho
        have hp_len : 2 ≤ p.length := length_ge_two_of_even_of_cons_cons hp_ev hpa
        have hp_pos : IsPosCF p := by
          have hdl := isPosCF_dropLast hl (by simp)
          rwa [hpa, dropLast_append_singleton_eq] at hdl
        have hcas_p := posCF_sharp_cassini hp_pos hp_ev
        have hodd_cas : posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenSharp p -
            posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumSharp p =
            -(X ^ ((p.map Int.natAbs).sum - 1)) := by
          rw [hpa, posCF_odd_sharp_num hp_ev hp_len, posCF_odd_sharp_den hp_ev hp_len]
          linear_combination -hcas_p
        by_cases ha₁ : 0 ≤ a₁
        · have hv0 : (posCFDenSharp (a₁ :: a₂ :: tl)).eval 0 = 1 :=
            (posCF_sharp_eval_zero hl).1 ha₁
          have hcop : IsCoprime (posCFDenSharp (a₁ :: a₂ :: tl))
              (-(X ^ ((p.map Int.natAbs).sum - 1))) :=
            (isCoprime_X_pow_of_eval_zero (Or.inl hv0) _).neg_right
          rw [← hodd_cas] at hcop
          rcases hcop with ⟨u, v, huv⟩
          refine IsCoprime.symm ⟨u - v * posCFNumSharp p, v * posCFDenSharp p, ?_⟩
          calc
            (u - v * posCFNumSharp p) * posCFDenSharp (a₁ :: a₂ :: tl) +
                (v * posCFDenSharp p) * posCFNumSharp (a₁ :: a₂ :: tl)
                = u * posCFDenSharp (a₁ :: a₂ :: tl) +
                    v * (posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenSharp p -
                      posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumSharp p) := by ring
            _ = 1 := huv
        · have hlt : a₁ < 0 := by omega
          have hlen_ne2 : (a₁ :: a₂ :: tl).length ≠ 2 := by
            rcases ho with ⟨k, hk⟩; omega
          have hu0 : (posCFNumSharp (a₁ :: a₂ :: tl)).eval 0 = -1 :=
            (posCF_sharp_eval_zero hl).2.2 hlt (fun ⟨h2, _⟩ ↦ hlen_ne2 h2)
          have hcop : IsCoprime (posCFNumSharp (a₁ :: a₂ :: tl))
              (-(X ^ ((p.map Int.natAbs).sum - 1))) :=
            (isCoprime_X_pow_of_eval_zero (Or.inr hu0) _).neg_right
          rw [← hodd_cas] at hcop
          rcases hcop with ⟨u, v, huv⟩
          exact ⟨u + v * posCFDenSharp p, -v * posCFNumSharp p, by linear_combination huv⟩

/-- Unconditional coprimality of the flat continued-fraction polynomials `U^♭, V^♭ ∈ ℤ[X]` for
every positive continued fraction `l`. -/
theorem posCF_flat_coprime {l : List ℤ} (hl : IsPosCF l) :
    IsCoprime (posCFNumFlat l) (posCFDenFlat l) := by
  rcases l with _ | ⟨a₁, rest⟩
  · exact absurd rfl (isPosCF_ne_nil hl)
  · rcases rest with _ | ⟨a₂, tl⟩
    · by_cases ha₁ : 1 ≤ a₁
      · rw [posCFDenFlat_singleton_pos ha₁]; exact isCoprime_one_right
      · by_cases ha0 : a₁ = 0
        · subst ha0
          rw [posCFNumFlat_singleton_zero, posCFDenFlat_singleton_zero]
          exact ⟨-1, 1, by ring⟩
        · have hlt : a₁ < 0 := by omega
          rw [posCFNumFlat_singleton_neg hlt, posCFDenFlat_singleton_neg hlt]
          exact isCoprime_X_pow_of_eval_zero (Or.inr (by simp)) _
    · have hflat0 := (posCF_flat_eval_zero hl).1
      rcases Nat.even_or_odd (a₁ :: a₂ :: tl).length with hev | ho
      · have hcas := posCF_bbl_cross_cassini hl hev
        obtain ⟨uf1, vf1, _⟩ := posCF_flat_eval_one hl
        have hcop_int : IsCoprime ((posCFNumFlat (a₁ :: a₂ :: tl)).eval 1)
            ((posCFDenFlat (a₁ :: a₂ :: tl)).eval 1) := by
          rw [uf1, vf1]; exact GenContFract.isCoprime_continuant_cons a₁ (a₂ :: tl)
        rcases hcop_int with ⟨a, b, hab⟩
        have hroot : ((Polynomial.C a * posCFNumFlat (a₁ :: a₂ :: tl) +
            Polynomial.C b * posCFDenFlat (a₁ :: a₂ :: tl)) - 1 : ℤ[X]).IsRoot 1 := by
          simp [Polynomial.IsRoot, hab]
        obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        have hQ1mX : Polynomial.C a * posCFNumFlat (a₁ :: a₂ :: tl) +
            Polynomial.C b * posCFDenFlat (a₁ :: a₂ :: tl) = 1 + (X - 1) * Q := by
          calc
            Polynomial.C a * posCFNumFlat (a₁ :: a₂ :: tl) +
                Polynomial.C b * posCFDenFlat (a₁ :: a₂ :: tl)
                = (Polynomial.C a * posCFNumFlat (a₁ :: a₂ :: tl) +
                    Polynomial.C b * posCFDenFlat (a₁ :: a₂ :: tl) - 1) + 1 := by ring
            _ = (X - 1) * Q + 1 := by rw [hQ]; simp
            _ = 1 + (X - 1) * Q := by ring
        set k := ((a₁ :: a₂ :: tl).map Int.natAbs).sum - 1
        have hXk_comb : (X ^ k : ℤ[X]) =
            (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)) *
              posCFNumFlat (a₁ :: a₂ :: tl) +
            (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)) *
              posCFDenFlat (a₁ :: a₂ :: tl) := by
          calc
            (X ^ k : ℤ[X]) = X ^ k * (1 + (X - 1) * Q) - Q * ((X - 1) * X ^ k) := by ring
            _ = X ^ k * (1 + (X - 1) * Q) + Q * ((1 - X) * X ^ k) := by ring
            _ = X ^ k * (Polynomial.C a * posCFNumFlat (a₁ :: a₂ :: tl) +
                  Polynomial.C b * posCFDenFlat (a₁ :: a₂ :: tl)) +
                Q * (posCFNumSharp (a₁ :: a₂ :: tl) * posCFDenFlat (a₁ :: a₂ :: tl) -
                  posCFDenSharp (a₁ :: a₂ :: tl) * posCFNumFlat (a₁ :: a₂ :: tl)) := by
              rw [hQ1mX, hcas]
            _ = (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)) *
                  posCFNumFlat (a₁ :: a₂ :: tl) +
                (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)) *
                  posCFDenFlat (a₁ :: a₂ :: tl) := by ring
        rcases hflat0 with hu0 | hu0 | hv0
        · obtain ⟨p, q, hpq⟩ := isCoprime_X_pow_of_eval_zero (Or.inl hu0) k
          refine ⟨p + q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)),
            q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)), ?_⟩
          calc
            (p + q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl))) *
                  posCFNumFlat (a₁ :: a₂ :: tl) +
                (q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl))) *
                  posCFDenFlat (a₁ :: a₂ :: tl)
                = p * posCFNumFlat (a₁ :: a₂ :: tl) + q *
                    ((X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)) *
                      posCFNumFlat (a₁ :: a₂ :: tl) +
                     (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)) *
                      posCFDenFlat (a₁ :: a₂ :: tl)) := by ring
            _ = p * posCFNumFlat (a₁ :: a₂ :: tl) + q * X ^ k := by rw [← hXk_comb]
            _ = 1 := hpq
        · obtain ⟨p, q, hpq⟩ := isCoprime_X_pow_of_eval_zero (Or.inr hu0) k
          refine ⟨p + q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)),
            q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)), ?_⟩
          calc
            (p + q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl))) *
                  posCFNumFlat (a₁ :: a₂ :: tl) +
                (q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl))) *
                  posCFDenFlat (a₁ :: a₂ :: tl)
                = p * posCFNumFlat (a₁ :: a₂ :: tl) + q *
                    ((X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)) *
                      posCFNumFlat (a₁ :: a₂ :: tl) +
                     (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)) *
                      posCFDenFlat (a₁ :: a₂ :: tl)) := by ring
            _ = p * posCFNumFlat (a₁ :: a₂ :: tl) + q * X ^ k := by rw [← hXk_comb]
            _ = 1 := hpq
        · obtain ⟨p, q, hpq⟩ := isCoprime_X_pow_of_eval_zero (Or.inl hv0) k
          refine ⟨q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)),
            p + q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)), ?_⟩
          calc
            (q * (X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl))) *
                  posCFNumFlat (a₁ :: a₂ :: tl) +
                (p + q * (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl))) *
                  posCFDenFlat (a₁ :: a₂ :: tl)
                = p * posCFDenFlat (a₁ :: a₂ :: tl) + q *
                    ((X ^ k * Polynomial.C a - Q * posCFDenSharp (a₁ :: a₂ :: tl)) *
                      posCFNumFlat (a₁ :: a₂ :: tl) +
                     (X ^ k * Polynomial.C b + Q * posCFNumSharp (a₁ :: a₂ :: tl)) *
                      posCFDenFlat (a₁ :: a₂ :: tl)) := by ring
            _ = p * posCFDenFlat (a₁ :: a₂ :: tl) + q * X ^ k := by rw [← hXk_comb]
            _ = 1 := hpq
      · obtain ⟨p, c, hp_ev, hpa⟩ := list_odd_split ho
        have hp_len : 2 ≤ p.length := length_ge_two_of_even_of_cons_cons hp_ev hpa
        have hp_pos : IsPosCF p := by
          have hdl := isPosCF_dropLast hl (by simp)
          rwa [hpa, dropLast_append_singleton_eq] at hdl
        have hcas := posCF_flat_odd_sharp_cassini hp_pos hp_ev c
        rw [← hpa] at hcas
        set k := (p.map Int.natAbs).sum - 1
        rcases hflat0 with hu0 | hu0 | hv0
        · obtain ⟨u, v, huv⟩ := isCoprime_X_pow_of_eval_zero (Or.inl hu0) k
          refine ⟨u - v * posCFDenSharp p, v * posCFNumSharp p, ?_⟩
          linear_combination huv - v * hcas
        · obtain ⟨u, v, huv⟩ := isCoprime_X_pow_of_eval_zero (Or.inr hu0) k
          refine ⟨u - v * posCFDenSharp p, v * posCFNumSharp p, ?_⟩
          linear_combination huv - v * hcas
        · obtain ⟨u, v, huv⟩ := isCoprime_X_pow_of_eval_zero (Or.inl hv0) k
          refine ⟨-v * posCFDenSharp p, u + v * posCFNumSharp p, ?_⟩
          linear_combination huv - v * hcas

end Papers.arxiv_2503_02122
