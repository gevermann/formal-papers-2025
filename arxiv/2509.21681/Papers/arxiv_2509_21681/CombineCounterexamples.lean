module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_21681.Piecewise

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2509_21681.PolyPartition

/-!
# Counterexamples to the Literal Statement of Theorem 5.9 (`combine`)

This module formalizes three concrete counterexamples documenting why the literal statement of
Theorem 5.9 (`combine`, `main.tex:677-698`) of Laurence Boxer, *"Algorithms for Dynamic
Computational Geometry with Applications"* (`arXiv:2509.21681`), requires the switchpoint-based
or pairwise-intersection repair proved in `Combine.lean`:

1. `theorem_combine_counterexample_basis_card`: `k = 2` polynomials, `m = 1` polynomial,
   pairwise intersection bound `s = 4`, yet `F + G`, `F - G`, and `F * G` each have **4**
   switchpoints (`> k + m = 3`).
2. `theorem_combine_counterexample_linear_beats_ks`: `k = 5` linear polynomials, `m = 1` constant
   polynomial, pairwise intersection bound `s = 1`, yet `F + G`, `F - G`, and `F * G` each have
   **7** switchpoints, exceeding both `k + m = 6` and the proof's `(k + m) * s = 6`.
3. `theorem_combine_counterexample_nonpoly`: continuous non-polynomial functions with pairwise
   at most `1` intersection where `F` and `G` each have `0` switchpoints yet `F - G` has **2**
   pieces because two difference functions agree on `[0, 1]` while differing on `(1, 2]`.

All counterexamples are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_21681

open Set

/-- Helper: bound the number of intersections on `[0, M]` of two distinct polynomials of degree
at most `d`. -/
private theorem poly_inter_ncard_le {M : ℝ} {p q : Polynomial ℝ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hne : polyOn M p ≠ polyOn M q) :
    {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.Finite ∧
    {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.ncard ≤ d := by
  classical
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr (fun heq => hne (congrArg (polyOn M) heq))
  have hsub_deg : (p - q).natDegree ≤ d := by
    simpa using Polynomial.natDegree_sub_le_of_le hp hq
  have hsub : Subtype.val '' {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t} ⊆
      ((p - q).roots.toFinset : Set ℝ) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpq,
      Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact ht
  have hfin_img : (Subtype.val ''
      {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}).Finite :=
    (Finset.finite_toSet _).subset hsub
  have hfin : {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.Finite :=
    hfin_img.of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin, ?_⟩
  calc {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}.ncard
      = (Subtype.val '' {t : Set.Icc (0 : ℝ) M | polyOn M p t = polyOn M q t}).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ((p - q).roots.toFinset : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (p - q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    _ ≤ d := hsub_deg

/-- **Counterexample 1 to the literal statement of Theorem 5.9** (`combine`, `main.tex:677-698`):
With `M = 5`, `k = 2` polynomials `ℱ = {0, (X-1)(X-2)(X-3)(X-4)}`, `m = 1` polynomial `𝒢 = {1}`,
and pairwise intersection bound `s = 4`, the continuous function `F(t) = max 0 (f₂ t)` and
`G(t) = 1` yield **4 switchpoints** and **5 pieces** for ALL THREE of `F + G`, `F - G`, `F * G`,
strictly exceeding the claimed `k + m = 3` switchpoints and `k + m + 1 = 4` pieces. -/
theorem theorem_combine_counterexample_basis_card :
    let p₂ : Polynomial ℝ :=
      (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) * (Polynomial.X - 4)
    let ℱ : Set (Polynomial ℝ) := {0, p₂}
    let 𝒢 : Set (Polynomial ℝ) := {1}
    let F : Set.Icc (0 : ℝ) 5 → ℝ := fun t => max 0 (polyOn 5 p₂ t)
    let G : Set.Icc (0 : ℝ) 5 → ℝ := polyOn 5 1
    (polyOn 5 '' ℱ).ncard = 2 ∧ (polyOn 5 '' 𝒢).ncard = 1 ∧
    (∀ f ∈ polyOn 5 '' (ℱ ∪ 𝒢), ∀ g ∈ polyOn 5 '' (ℱ ∪ 𝒢), f ≠ g →
      {t : Set.Icc (0 : ℝ) 5 | f t = g t}.Finite ∧
      {t : Set.Icc (0 : ℝ) 5 | f t = g t}.ncard ≤ 4) ∧
    IsPiecewiseBasedOn 5 F (polyOn 5 '' ℱ) ∧
    IsPiecewiseBasedOn 5 G (polyOn 5 '' 𝒢) ∧
    (switchpoints 5 (F + G) (polyOn 5 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p + q})).ncard = 4 ∧
    (switchpoints 5 (F - G) (polyOn 5 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p - q})).ncard = 4 ∧
    (switchpoints 5 (F * G) (polyOn 5 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p * q})).ncard = 4 := by
  classical
  dsimp only
  set p₂ : Polynomial ℝ :=
    (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3) * (Polynomial.X - 4)
  set ℱ : Set (Polynomial ℝ) := {0, p₂}
  set 𝒢 : Set (Polynomial ℝ) := {1}
  set F : Set.Icc (0 : ℝ) 5 → ℝ := fun t => max 0 (polyOn 5 p₂ t)
  set G : Set.Icc (0 : ℝ) 5 → ℝ := polyOn 5 1
  have hp₂_eval : ∀ x : ℝ, p₂.eval x = (x - 1) * (x - 2) * (x - 3) * (x - 4) := by
    intro x; simp [p₂]
  have hp₂_ne0 : p₂ ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num [hp₂_eval] at this
  have hp₂_deg : p₂.natDegree ≤ 4 := by
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    have h1 : (Polynomial.X - (1 : Polynomial ℝ)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le_of_le hX (by simp : (1 : Polynomial ℝ).natDegree ≤ 1)
    have h2 : (Polynomial.X - (2 : Polynomial ℝ)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le_of_le hX (by simp : (2 : Polynomial ℝ).natDegree ≤ 1)
    have h3 : (Polynomial.X - (3 : Polynomial ℝ)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le_of_le hX (by simp : (3 : Polynomial ℝ).natDegree ≤ 1)
    have h4 : (Polynomial.X - (4 : Polynomial ℝ)).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_sub_le_of_le hX (by simp : (4 : Polynomial ℝ).natDegree ≤ 1)
    have hm1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - (1 : Polynomial ℝ)))
      (q := Polynomial.X - 2)
    have hm2 := Polynomial.natDegree_mul_le
      (p := (Polynomial.X - (1 : Polynomial ℝ)) * (Polynomial.X - 2)) (q := Polynomial.X - 3)
    have hm3 := Polynomial.natDegree_mul_le
      (p := (Polynomial.X - (1 : Polynomial ℝ)) * (Polynomial.X - 2) * (Polynomial.X - 3))
      (q := Polynomial.X - 4)
    change ((Polynomial.X - (1 : Polynomial ℝ)) * (Polynomial.X - 2) * (Polynomial.X - 3) *
      (Polynomial.X - 4)).natDegree ≤ 4
    omega
  have hcardF : (polyOn 5 '' ℱ).ncard = 2 := by
    rw [Set.ncard_image_of_injective ℱ (polyOn_injective (by norm_num))]
    exact Set.ncard_pair hp₂_ne0.symm
  have hcardG : (polyOn 5 '' 𝒢).ncard = 1 := by
    rw [Set.ncard_image_of_injective 𝒢 (polyOn_injective (by norm_num))]
    exact Set.ncard_singleton 1
  have hinter : ∀ f ∈ polyOn 5 '' (ℱ ∪ 𝒢), ∀ g ∈ polyOn 5 '' (ℱ ∪ 𝒢), f ≠ g →
      {t : Set.Icc (0 : ℝ) 5 | f t = g t}.Finite ∧
      {t : Set.Icc (0 : ℝ) 5 | f t = g t}.ncard ≤ 4 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hdeg_le : ∀ r ∈ ℱ ∪ 𝒢, r.natDegree ≤ 4 := by
      rintro r ((rfl | rfl) | rfl)
      · simp
      · exact hp₂_deg
      · simp
    exact poly_inter_ncard_le (hdeg_le p hp) (hdeg_le q hq) hne
  let LF : List PolyPiece :=
    [⟨p₂, 0, 1⟩, ⟨0, 1, 2⟩, ⟨p₂, 2, 3⟩, ⟨0, 3, 4⟩, ⟨p₂, 4, 5⟩]
  have hPF : IsPolyPartition 5 F LF := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, by simp [LF], ?_⟩
    intro pp hpp
    simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hpp
    rcases hpp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      have hnn : 0 ≤ p₂.eval t.1 := by
        rw [hp₂_eval]
        have h12 : 0 ≤ (t.1 - 1) * (t.1 - 2) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
        have h34 : 0 ≤ (t.1 - 3) * (t.1 - 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
        nlinarith
      exact max_eq_right hnn
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      have hnp : p₂.eval t.1 ≤ 0 := by
        rw [hp₂_eval]
        have h12 : (t.1 - 1) * (t.1 - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2])
        have h34 : 0 ≤ (t.1 - 3) * (t.1 - 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
        nlinarith
      simpa [F] using max_eq_left hnp
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      have hnn : 0 ≤ p₂.eval t.1 := by
        rw [hp₂_eval]
        have h12 : 0 ≤ (t.1 - 1) * (t.1 - 2) :=
          mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
        have h34 : 0 ≤ (t.1 - 3) * (t.1 - 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2])
        nlinarith
      exact max_eq_right hnn
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      have hnp : p₂.eval t.1 ≤ 0 := by
        rw [hp₂_eval]
        have h12 : 0 ≤ (t.1 - 1) * (t.1 - 2) :=
          mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
        have h34 : (t.1 - 3) * (t.1 - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2])
        nlinarith
      simpa [F] using max_eq_left hnp
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      have hnn : 0 ≤ p₂.eval t.1 := by
        rw [hp₂_eval]
        have h12 : 0 ≤ (t.1 - 1) * (t.1 - 2) :=
          mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
        have h34 : 0 ≤ (t.1 - 3) * (t.1 - 4) :=
          mul_nonneg (by linarith [ht.1]) (by linarith [ht.1])
        nlinarith
      exact max_eq_right hnn
  have hCF : IsCompressed LF := by
    rw [isCompressed_iff]
    simp [LF, hp₂_ne0, hp₂_ne0.symm]
  have hSF : ∀ pp ∈ LF, pp.poly ∈ ℱ := by
    intro pp hpp; simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hpp
    rcases hpp with rfl | rfl | rfl | rfl | rfl <;> simp [ℱ]
  have hFres := pieces_and_switchpoints_of_compressed hPF hCF hSF
  have hPG : IsPolyPartition 5 G [⟨1, 0, 5⟩] := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
    intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp
    exact ⟨by norm_num, by rw [eqOnSubinterval_iff]; intro _ _; rfl⟩
  have hGres := pieces_and_switchpoints_of_compressed hPG (isCompressed_singleton _)
    (S := 𝒢) (by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp [𝒢])
  have hshift : ∀ (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ),
      (∀ p q t, polyOn 5 (op p q) t = opR (polyOn 5 p t) (polyOn 5 q t)) →
      op p₂ 1 ≠ op 0 1 →
      (switchpoints 5 (fun t => opR (F t) (G t))
        (polyOn 5 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q})).ncard = 4 := by
    intro op opR hop hne
    let L' : List PolyPiece := LF.map fun pp => ⟨op pp.poly 1, pp.left, pp.right⟩
    have hP' : IsPolyPartition 5 (fun t => opR (F t) (G t)) L' := by
      rw [isPolyPartition_iff]
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, by simp [L', LF], ?_⟩
      intro pp hpp
      obtain ⟨q, hqLF, rfl⟩ := List.mem_map.mp hpp
      have hq := (isPolyPartition_iff.mp hPF).2.2.2.2 q hqLF
      refine ⟨hq.1, ?_⟩
      rw [eqOnSubinterval_iff]
      intro t ht
      rw [hop, hq.2.apply ht]
    have hC' : IsCompressed L' := by
      rw [isCompressed_iff]
      simp [L', LF, hne, hne.symm]
    have hS' : ∀ pp ∈ L', pp.poly ∈ {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q} := by
      intro pp hpp
      obtain ⟨q, hqLF, rfl⟩ := List.mem_map.mp hpp
      exact ⟨q.poly, hSF q hqLF, 1, Set.mem_singleton 1, rfl⟩
    exact (pieces_and_switchpoints_of_compressed hP' hC' hS').2.2.2.2.2
  refine ⟨hcardF, hcardG, hinter, hFres.1, hGres.1, ?_, ?_, ?_⟩
  · exact hshift (· + ·) (· + ·) (fun p q t => by simp) (by simpa using hp₂_ne0)
  · exact hshift (· - ·) (· - ·) (fun p q t => by simp) (by simpa using hp₂_ne0)
  · exact hshift (· * ·) (· * ·) (fun p q t => by simp) (by simpa using hp₂_ne0)

/-- **Counterexample 2 to Theorem 5.9 (`combine`) and its proof's `(k + m) * s` bound**
(`main.tex:677-715`): Even with linear polynomials (`s = 1`, where any two distinct functions
intersect in at most `1` point), `k = 5` lines in `ℱ` and `m = 1` constant line in `𝒢` yield a
continuous piecewise linear function `F` and constant `G` such that `F + G`, `F - G`, and `F * G`
each have **7 switchpoints**, strictly exceeding BOTH `k + m = 6` AND `(k + m) * s = 6`. -/
theorem theorem_combine_counterexample_linear_beats_ks :
    let l₁ : Polynomial ℝ := 0
    let l₂ : Polynomial ℝ := Polynomial.X - 1
    let l₃ : Polynomial ℝ := 3 - Polynomial.X
    let l₄ : Polynomial ℝ := 4 * Polynomial.X - 16
    let l₅ : Polynomial ℝ := 35 - 5 * Polynomial.X
    let g₁ : Polynomial ℝ := 10
    let ℱ : Set (Polynomial ℝ) := {l₁, l₂, l₃, l₄, l₅}
    let 𝒢 : Set (Polynomial ℝ) := {g₁}
    ∃ F : Set.Icc (0 : ℝ) 8 → ℝ,
      let G : Set.Icc (0 : ℝ) 8 → ℝ := polyOn 8 g₁
      Continuous F ∧ Continuous G ∧
      (polyOn 8 '' ℱ).ncard = 5 ∧ (polyOn 8 '' 𝒢).ncard = 1 ∧
      (∀ f ∈ polyOn 8 '' (ℱ ∪ 𝒢), ∀ g ∈ polyOn 8 '' (ℱ ∪ 𝒢), f ≠ g →
        {t : Set.Icc (0 : ℝ) 8 | f t = g t}.Finite ∧
        {t : Set.Icc (0 : ℝ) 8 | f t = g t}.ncard ≤ 1) ∧
      IsPiecewiseBasedOn 8 F (polyOn 8 '' ℱ) ∧
      IsPiecewiseBasedOn 8 G (polyOn 8 '' 𝒢) ∧
      (switchpoints 8 (F + G) (polyOn 8 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p + q})).ncard = 7 ∧
      (switchpoints 8 (F - G) (polyOn 8 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p - q})).ncard = 7 ∧
      (switchpoints 8 (F * G) (polyOn 8 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = p * q})).ncard = 7 := by
  classical
  dsimp only
  set l₁ : Polynomial ℝ := 0
  set l₂ : Polynomial ℝ := Polynomial.X - 1
  set l₃ : Polynomial ℝ := 3 - Polynomial.X
  set l₄ : Polynomial ℝ := 4 * Polynomial.X - 16
  set l₅ : Polynomial ℝ := 35 - 5 * Polynomial.X
  set g₁ : Polynomial ℝ := 10
  set ℱ : Set (Polynomial ℝ) := {l₁, l₂, l₃, l₄, l₅}
  set 𝒢 : Set (Polynomial ℝ) := {g₁}
  let F : Set.Icc (0 : ℝ) 8 → ℝ := fun t =>
    if t.1 ≤ 1 then l₁.eval t.1
    else if t.1 ≤ 2 then l₂.eval t.1
    else if t.1 ≤ 3 then l₃.eval t.1
    else if t.1 ≤ 4 then l₁.eval t.1
    else if t.1 ≤ 5 then l₄.eval t.1
    else if t.1 ≤ 6 then l₂.eval t.1
    else if t.1 ≤ 7 then l₅.eval t.1
    else l₁.eval t.1
  let LF : List PolyPiece :=
    [⟨l₁, 0, 1⟩, ⟨l₂, 1, 2⟩, ⟨l₃, 2, 3⟩, ⟨l₁, 3, 4⟩,
     ⟨l₄, 4, 5⟩, ⟨l₂, 5, 6⟩, ⟨l₅, 6, 7⟩, ⟨l₁, 7, 8⟩]
  have heval1 : ∀ x, l₁.eval x = 0 := fun x => by simp [l₁]
  have heval2 : ∀ x, l₂.eval x = x - 1 := fun x => by simp [l₂]
  have heval3 : ∀ x, l₃.eval x = 3 - x := fun x => by simp [l₃]
  have heval4 : ∀ x, l₄.eval x = 4 * x - 16 := fun x => by simp [l₄]
  have heval5 : ∀ x, l₅.eval x = 35 - 5 * x := fun x => by simp [l₅]
  have hevalg : ∀ x, g₁.eval x = 10 := fun x => by simp [g₁]
  have hPF : IsPolyPartition 8 F LF := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, by simp [LF], ?_⟩
    intro pp hpp
    simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hpp
    rcases hpp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, ht.2, ↓reduceIte, polyOn_apply]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      by_cases h1 : t.1 ≤ 1
      · have : t.1 = 1 := le_antisymm h1 ht.1; rw [this]; norm_num [heval1, heval2]
      · simp [h1, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      by_cases h2 : t.1 ≤ 2
      · have : t.1 = 2 := le_antisymm h2 ht.1; rw [this]; norm_num [heval2, heval3]
      · simp [h1, h2, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      have h2 : ¬t.1 ≤ 2 := by linarith [ht.1]
      by_cases h3 : t.1 ≤ 3
      · have : t.1 = 3 := le_antisymm h3 ht.1; rw [this]; norm_num [heval3, heval1]
      · simp [h1, h2, h3, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      have h2 : ¬t.1 ≤ 2 := by linarith [ht.1]
      have h3 : ¬t.1 ≤ 3 := by linarith [ht.1]
      by_cases h4 : t.1 ≤ 4
      · have : t.1 = 4 := le_antisymm h4 ht.1; rw [this]; norm_num [heval1, heval4]
      · simp [h1, h2, h3, h4, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      have h2 : ¬t.1 ≤ 2 := by linarith [ht.1]
      have h3 : ¬t.1 ≤ 3 := by linarith [ht.1]
      have h4 : ¬t.1 ≤ 4 := by linarith [ht.1]
      by_cases h5 : t.1 ≤ 5
      · have : t.1 = 5 := le_antisymm h5 ht.1; rw [this]; norm_num [heval4, heval2]
      · simp [h1, h2, h3, h4, h5, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      have h2 : ¬t.1 ≤ 2 := by linarith [ht.1]
      have h3 : ¬t.1 ≤ 3 := by linarith [ht.1]
      have h4 : ¬t.1 ≤ 4 := by linarith [ht.1]
      have h5 : ¬t.1 ≤ 5 := by linarith [ht.1]
      by_cases h6 : t.1 ≤ 6
      · have : t.1 = 6 := le_antisymm h6 ht.1; rw [this]; norm_num [heval2, heval5]
      · simp [h1, h2, h3, h4, h5, h6, ht.2]
    · refine ⟨by norm_num, ?_⟩; rw [eqOnSubinterval_iff]; intro t ht
      simp only [F, polyOn_apply]
      have h1 : ¬t.1 ≤ 1 := by linarith [ht.1]
      have h2 : ¬t.1 ≤ 2 := by linarith [ht.1]
      have h3 : ¬t.1 ≤ 3 := by linarith [ht.1]
      have h4 : ¬t.1 ≤ 4 := by linarith [ht.1]
      have h5 : ¬t.1 ≤ 5 := by linarith [ht.1]
      have h6 : ¬t.1 ≤ 6 := by linarith [ht.1]
      by_cases h7 : t.1 ≤ 7
      · have : t.1 = 7 := le_antisymm h7 ht.1; rw [this]; norm_num [heval5, heval1]
      · simp [h1, h2, h3, h4, h5, h6, h7]
  have hne12 : l₁ ≠ l₂ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval1, heval2] at this; norm_num at this
  have hne13 : l₁ ≠ l₃ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval1, heval3] at this; norm_num at this
  have hne14 : l₁ ≠ l₄ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval1, heval4] at this; norm_num at this
  have hne15 : l₁ ≠ l₅ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval1, heval5] at this; norm_num at this
  have hne23 : l₂ ≠ l₃ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval2, heval3] at this; norm_num at this
  have hne24 : l₂ ≠ l₄ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval2, heval4] at this; norm_num at this
  have hne25 : l₂ ≠ l₅ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval2, heval5] at this; norm_num at this
  have hne34 : l₃ ≠ l₄ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval3, heval4] at this; norm_num at this
  have hne35 : l₃ ≠ l₅ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval3, heval5] at this; norm_num at this
  have hne45 : l₄ ≠ l₅ := fun h => by
    have := congrArg (Polynomial.eval 0) h; rw [heval4, heval5] at this; norm_num at this
  have hCF : IsCompressed LF := by
    rw [isCompressed_iff]
    simp [LF, hne12, hne23, hne13.symm, hne14, hne24.symm, hne25, hne15.symm]
  have hSF : ∀ pp ∈ LF, pp.poly ∈ ℱ := by
    intro pp hpp; simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hpp
    rcases hpp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ℱ]
  have hFres := pieces_and_switchpoints_of_compressed hPF hCF hSF
  have hPG : IsPolyPartition 8 (polyOn 8 g₁) [⟨g₁, 0, 8⟩] := by
    rw [isPolyPartition_iff]
    refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
    intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp
    exact ⟨by norm_num, by rw [eqOnSubinterval_iff]; intro _ _; rfl⟩
  have hGres := pieces_and_switchpoints_of_compressed hPG (isCompressed_singleton _)
    (S := 𝒢) (by intro pp hpp; simp only [List.mem_singleton] at hpp; subst hpp; simp [𝒢])
  have hdeg_le : ∀ r ∈ ℱ ∪ 𝒢, r.natDegree ≤ 1 := by
    have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
    rintro r ((rfl | rfl | rfl | rfl | rfl) | rfl)
    · simp [l₁]
    · simpa [l₂] using Polynomial.natDegree_sub_le_of_le hX
        (by simp : (1 : Polynomial ℝ).natDegree ≤ 1)
    · simpa [l₃] using Polynomial.natDegree_sub_le_of_le
        (by simp : (3 : Polynomial ℝ).natDegree ≤ 1) hX
    · have h4X : (4 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le (p := (4 : Polynomial ℝ)) (q := Polynomial.X)).trans (by simp)
      simpa [l₄] using Polynomial.natDegree_sub_le_of_le h4X
        (by simp : (16 : Polynomial ℝ).natDegree ≤ 1)
    · have h5X : (5 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le (p := (5 : Polynomial ℝ)) (q := Polynomial.X)).trans (by simp)
      simpa [l₅] using Polynomial.natDegree_sub_le_of_le
        (by simp : (35 : Polynomial ℝ).natDegree ≤ 1) h5X
    · simp [g₁]
  have hinter : ∀ f ∈ polyOn 8 '' (ℱ ∪ 𝒢), ∀ g ∈ polyOn 8 '' (ℱ ∪ 𝒢), f ≠ g →
      {t : Set.Icc (0 : ℝ) 8 | f t = g t}.Finite ∧
      {t : Set.Icc (0 : ℝ) 8 | f t = g t}.ncard ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    exact poly_inter_ncard_le (hdeg_le p hp) (hdeg_le q hq) hne
  have hcardF : (polyOn 8 '' ℱ).ncard = 5 := by
    rw [Set.ncard_image_of_injective ℱ (polyOn_injective (by norm_num))]
    have h1 : l₁ ∉ ({l₂, l₃, l₄, l₅} : Set (Polynomial ℝ)) := by simp [hne12, hne13, hne14, hne15]
    have h2 : l₂ ∉ ({l₃, l₄, l₅} : Set (Polynomial ℝ)) := by simp [hne23, hne24, hne25]
    have h3 : l₃ ∉ ({l₄, l₅} : Set (Polynomial ℝ)) := by simp [hne34, hne35]
    have h4 : l₄ ∉ ({l₅} : Set (Polynomial ℝ)) := by simp [hne45]
    rw [show ℱ = insert l₁ (insert l₂ (insert l₃ (insert l₄ {l₅}))) from rfl,
      Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_insert_of_notMem h4, Set.ncard_singleton]
  have hcardG : (polyOn 8 '' 𝒢).ncard = 1 := by
    rw [Set.ncard_image_of_injective 𝒢 (polyOn_injective (by norm_num))]
    exact Set.ncard_singleton g₁
  have hshift : ∀ (op : Polynomial ℝ → Polynomial ℝ → Polynomial ℝ) (opR : ℝ → ℝ → ℝ),
      (∀ p q t, polyOn 8 (op p q) t = opR (polyOn 8 p t) (polyOn 8 q t)) →
      (∀ p q, p ≠ q → op p g₁ ≠ op q g₁) →
      (switchpoints 8 (fun t => opR (F t) (polyOn 8 g₁ t))
        (polyOn 8 '' {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q})).ncard = 7 := by
    intro op opR hop hinj
    let L' : List PolyPiece := LF.map fun pp => ⟨op pp.poly g₁, pp.left, pp.right⟩
    have hP' : IsPolyPartition 8 (fun t => opR (F t) (polyOn 8 g₁ t)) L' := by
      rw [isPolyPartition_iff]
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, by simp [L', LF], ?_⟩
      intro pp hpp
      obtain ⟨q, hqLF, rfl⟩ := List.mem_map.mp hpp
      have hq := (isPolyPartition_iff.mp hPF).2.2.2.2 q hqLF
      refine ⟨hq.1, ?_⟩
      rw [eqOnSubinterval_iff]
      intro t ht
      rw [hop, hq.2.apply ht]
    have hC' : IsCompressed L' := by
      rw [isCompressed_iff]
      simp [L', LF, hinj _ _ hne12, hinj _ _ hne23, hinj _ _ hne13.symm, hinj _ _ hne14,
        hinj _ _ hne24.symm, hinj _ _ hne25, hinj _ _ hne15.symm]
    have hS' : ∀ pp ∈ L', pp.poly ∈ {r | ∃ p ∈ ℱ, ∃ q ∈ 𝒢, r = op p q} := by
      intro pp hpp
      obtain ⟨q, hqLF, rfl⟩ := List.mem_map.mp hpp
      exact ⟨q.poly, hSF q hqLF, g₁, Set.mem_singleton g₁, rfl⟩
    exact (pieces_and_switchpoints_of_compressed hP' hC' hS').2.2.2.2.2
  have hg₁_ne0 : g₁ ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 0) h0; rw [hevalg] at this; norm_num at this
  refine ⟨F, continuous_of_isPolyPartition hPF, continuous_polyOn 8 g₁,
    hcardF, hcardG, hinter, hFres.1, hGres.1, ?_, ?_, ?_⟩
  · exact hshift (· + ·) (· + ·) (fun p q t => by simp) (fun p q h h' => h (add_right_cancel h'))
  · exact hshift (· - ·) (· - ·) (fun p q t => by simp) (fun p q h h' => h (sub_left_inj.mp h'))
  · exact hshift (· * ·) (· * ·) (fun p q t => by simp)
      (fun p q h h' => h (mul_right_cancel₀ hg₁_ne0 h'))

/-- **Counterexample 3 to Theorem 5.9 (`combine`) without polynomial/non-overlap hypothesis on
combined functions**: Four continuous functions `{f₁, f₂, g₁, g₂}` on `[0, 2]` whose distinct
pairs intersect in at most `1` point on `[0, 2]`, with `F = f₂` and `G = g₁` each having `0`
switchpoints, yet `F - G` has **2 pieces** based on `{fᵢ - gⱼ}` because `f₂ - g₁` and `f₁ - g₂`
agree identically on `[0, 1]` while differing on `(1, 2]`. -/
theorem theorem_combine_counterexample_nonpoly :
    let f₁ : Set.Icc (0 : ℝ) 2 → ℝ := fun _ => 0
    let f₂ : Set.Icc (0 : ℝ) 2 → ℝ := fun t => max 0 (t.1 - 1) + t.1 ^ 2
    let g₁ : Set.Icc (0 : ℝ) 2 → ℝ := fun t => t.1 ^ 2 + 10
    let g₂ : Set.Icc (0 : ℝ) 2 → ℝ := fun _ => 10
    let ℱ : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {f₁, f₂}
    let 𝒢 : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {g₁, g₂}
    let Hsub : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f - g}
    (∀ f ∈ ℱ ∪ 𝒢, ∀ g ∈ ℱ ∪ 𝒢, f ≠ g →
      {t : Set.Icc (0 : ℝ) 2 | f t = g t}.Finite ∧
      {t : Set.Icc (0 : ℝ) 2 | f t = g t}.ncard ≤ 1) ∧
    IsPiece 2 (f₂ - g₁) Hsub ⟨f₂ - g₁, 0, 2⟩ ∧
    IsPiece 2 (f₂ - g₁) Hsub ⟨f₁ - g₂, 0, 1⟩ ∧
    (⟨f₂ - g₁, 0, 2⟩ : Piece 2) ≠ ⟨f₁ - g₂, 0, 1⟩ := by
  dsimp only
  set f₁ : Set.Icc (0 : ℝ) 2 → ℝ := fun _ => 0
  set f₂ : Set.Icc (0 : ℝ) 2 → ℝ := fun t => max 0 (t.1 - 1) + t.1 ^ 2
  set g₁ : Set.Icc (0 : ℝ) 2 → ℝ := fun t => t.1 ^ 2 + 10
  set g₂ : Set.Icc (0 : ℝ) 2 → ℝ := fun _ => 10
  set ℱ : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {f₁, f₂}
  set 𝒢 : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {g₁, g₂}
  set Hsub : Set (Set.Icc (0 : ℝ) 2 → ℝ) := {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f - g}
  have hinter : ∀ f ∈ ℱ ∪ 𝒢, ∀ g ∈ ℱ ∪ 𝒢, f ≠ g →
      {t : Set.Icc (0 : ℝ) 2 | f t = g t}.Finite ∧
      {t : Set.Icc (0 : ℝ) 2 | f t = g t}.ncard ≤ 1 := by
    have hzero : ∀ s : Set (Set.Icc (0 : ℝ) 2),
        (∀ t ∈ s, t.1 = 0) → s.Finite ∧ s.ncard ≤ 1 := by
      intro s hs
      have hsub : s ⊆ {⟨0, by norm_num, by norm_num⟩} := fun t ht =>
        Set.mem_singleton_iff.mpr (Subtype.ext (hs t ht))
      exact ⟨(Set.finite_singleton _).subset hsub,
        (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)⟩
    have hemp : ∀ s : Set (Set.Icc (0 : ℝ) 2),
        (∀ t ∈ s, False) → s.Finite ∧ s.ncard ≤ 1 := by
      intro s hs
      have : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
      subst this; simp
    rintro f ((rfl | rfl) | (rfl | rfl)) g ((rfl | rfl) | (rfl | rfl)) hne
    · exact (hne rfl).elim
    · refine hzero _ fun t ht => ?_
      change (0 : ℝ) = max 0 (t.1 - 1) + t.1 ^ 2 at ht
      have h0 : 0 ≤ max (0 : ℝ) (t.1 - 1) := le_max_left _ _
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t.1])
    · refine hemp _ fun t ht => ?_
      change (0 : ℝ) = t.1 ^ 2 + 10 at ht
      nlinarith [sq_nonneg t.1]
    · refine hemp _ fun t ht => ?_
      change (0 : ℝ) = 10 at ht
      norm_num at ht
    · refine hzero _ fun t ht => ?_
      change max 0 (t.1 - 1) + t.1 ^ 2 = (0 : ℝ) at ht
      have h0 : 0 ≤ max (0 : ℝ) (t.1 - 1) := le_max_left _ _
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t.1])
    · exact (hne rfl).elim
    · refine hemp _ fun t ht => ?_
      change max 0 (t.1 - 1) + t.1 ^ 2 = t.1 ^ 2 + 10 at ht
      have hle : max (0 : ℝ) (t.1 - 1) ≤ 1 := max_le (by norm_num) (by linarith [t.2.2])
      linarith
    · refine hemp _ fun t ht => ?_
      change max 0 (t.1 - 1) + t.1 ^ 2 = 10 at ht
      have hle : max (0 : ℝ) (t.1 - 1) ≤ 1 := max_le (by norm_num) (by linarith [t.2.2])
      have hsq : t.1 ^ 2 ≤ 4 := by nlinarith [t.2.1, t.2.2]
      linarith
    · refine hemp _ fun t ht => ?_
      change t.1 ^ 2 + 10 = (0 : ℝ) at ht
      nlinarith [sq_nonneg t.1]
    · refine hemp _ fun t ht => ?_
      change t.1 ^ 2 + 10 = max 0 (t.1 - 1) + t.1 ^ 2 at ht
      have hle : max (0 : ℝ) (t.1 - 1) ≤ 1 := max_le (by norm_num) (by linarith [t.2.2])
      linarith
    · exact (hne rfl).elim
    · refine hzero _ fun t ht => ?_
      change t.1 ^ 2 + 10 = 10 at ht
      exact sq_eq_zero_iff.mp (by linarith)
    · refine hemp _ fun t ht => ?_
      change (10 : ℝ) = 0 at ht
      norm_num at ht
    · refine hemp _ fun t ht => ?_
      change (10 : ℝ) = max 0 (t.1 - 1) + t.1 ^ 2 at ht
      have hle : max (0 : ℝ) (t.1 - 1) ≤ 1 := max_le (by norm_num) (by linarith [t.2.2])
      have hsq : t.1 ^ 2 ≤ 4 := by nlinarith [t.2.1, t.2.2]
      linarith
    · refine hzero _ fun t ht => ?_
      change (10 : ℝ) = t.1 ^ 2 + 10 at ht
      exact sq_eq_zero_iff.mp (by linarith)
    · exact (hne rfl).elim
  have hp1 : IsPiece 2 (f₂ - g₁) Hsub ⟨f₂ - g₁, 0, 2⟩ := by
    rw [isPiece_iff]
    refine ⟨⟨f₂, Or.inr rfl, g₁, Or.inl rfl, rfl⟩, le_rfl, by norm_num, le_rfl,
      by rw [eqOnSubinterval_iff]; intro _ _; rfl,
      fun u v hu hule hvge hv _ => ⟨le_antisymm hule hu, le_antisymm hv hvge⟩⟩
  have hp2 : IsPiece 2 (f₂ - g₁) Hsub ⟨f₁ - g₂, 0, 1⟩ := by
    rw [isPiece_iff]
    refine ⟨⟨f₁, Or.inl rfl, g₂, Or.inr rfl, rfl⟩, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
    · rw [eqOnSubinterval_iff]
      intro t ht
      have hm : max (0 : ℝ) (t.1 - 1) = 0 := max_eq_left (by linarith [ht.2])
      simp [f₁, f₂, g₁, g₂, hm]
    · intro u v hu hule hvge hv heq
      refine ⟨le_antisymm hule hu, ?_⟩
      by_contra hne
      have hvgt : 1 < v := lt_of_le_of_ne hvge (Ne.symm hne)
      have hvmem : v ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith, hv⟩
      have hval := heq.apply (t := ⟨v, hvmem⟩) ⟨by linarith, le_rfl⟩
      simp only [Pi.sub_apply, f₁, f₂, g₁, g₂] at hval
      have hm : max (0 : ℝ) (v - 1) = v - 1 := max_eq_right (by linarith)
      linarith
  have hne_p : (⟨f₂ - g₁, 0, 2⟩ : Piece 2) ≠ ⟨f₁ - g₂, 0, 1⟩ := by
    intro h; have := congrArg Piece.right h; norm_num at this
  exact ⟨hinter, hp1, hp2, hne_p⟩

end Papers.arxiv_2509_21681

end
