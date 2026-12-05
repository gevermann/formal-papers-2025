module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongxing Qiu, Weijun Fang, "New
   constructions of MDS symbol-pair codes via simple-root cyclic codes", arXiv:2503.20137 (v1),
   https://arxiv.org/abs/2503.20137v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20137/README.md.
-/

public import Mathlib.Data.Nat.PrimeFin
public import Papers.arxiv_2503_20137.Defs
public import Papers.arxiv_2503_20137.ConstructionTwoPrelim

/-!
# Construction Two: Kai–Zhou–Zhu Auxiliary Theorem and $(4q - 4, d_P = 8)_q$ MDS Codes

Formalization of Lemma 9 (unconditional proof of Kai et al. 2024 Theorem 3.14),
Lemmas 10–12, and Theorem 2 of Section 3.2 in Rongxing Qiu and Weijun Fang,
*"New constructions of MDS symbol-pair codes via simple-root cyclic codes"*
(`arXiv:2503.20137v1`), with concrete witnesses over `ZMod 3` and `ZMod 7`.

## Main declarations

* `Papers.arxiv_2503_20137.constr2_aux_mds`,
  `Papers.arxiv_2503_20137.constr2_no_four_one_run`,
  `Papers.arxiv_2503_20137.constr2_no_three_two_run`,
  `Papers.arxiv_2503_20137.constr2_no_two_one_one_run`,
  `Papers.arxiv_2503_20137.thm_constrTwo_mds`,
  `Papers.arxiv_2503_20137.exists_constrTwo_mds`,
  `Papers.arxiv_2503_20137.exists_constrTwo_mds_zmod_three`,
  `Papers.arxiv_2503_20137.exists_constrTwo_mds_zmod_seven`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.2,
  lines `530–705`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20137

open Finset Polynomial

universe u

/-! ### 3. Lemma 9: `constrTwoAuxCode` is a $(4q - 4, d_P = 7)_q$ MDS symbol-pair code -/

private lemma aux_hammingMinDist_card_three {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F = 3) :
    (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = 5 := by
  have hn8 : 4 * Fintype.card F - 4 = 8 := by omega
  have hne_n : NeZero (4 * Fintype.card F - 4) := ⟨by omega⟩
  have hge5 :
      5 ≤ (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist := by
    rw [constrTwoAuxCode_def]
    refine TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hξ (b := 0)
      (by omega : 2 ≤ 5) (by rw [← constrTwoAuxCode_def]; exact constrTwoAuxCode_ne_bot hq hξ)
      fun j hj ↦ ?_
    rw [zero_add, aeval_constrTwoAuxGenPoly_eq_zero_iff]
    have hj4 : j < 4 := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl (pow_zero ξ)
    · exact Or.inr (Or.inl (pow_one ξ))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hq3]; exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨a, ha_pm, hg_eq, -⟩ := card_three_genPoly_forms hq hξ hq3
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_odd_card (odd_card_of_mod_four_eq_three hq).1
  have hex5 : ∃ w ∈ constrTwoAuxCode F hq hξ, w ≠ 0 ∧ hammingNorm w = 5 := by
    rcases ha_pm with rfl | rfl
    · let T : Finset (Fin (4 * Fintype.card F - 4)) :=
        {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
      let f : Fin (4 * Fintype.card F - 4) → F := fun i ↦
        if i.1 = 0 then 1 else if i.1 = 2 then -1 else if i.1 = 3 then 1 else
          if i.1 = 4 then -2 else 1
      have hT_card : T.card = 5 := by
        simp only [T]
        rw [card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
      obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ := polyToCodeword_sparse (by omega) T
        ⟨⟨0, by omega⟩, by simp [T]⟩ f (fun i hi ↦ by
          simp only [T, mem_insert, mem_singleton, Fin.ext_iff] at hi
          dsimp only [f]
          rcases hi with h | h | h | h | h <;> simp only [h] <;> split_ifs <;>
            first | omega | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero |
              exact neg_ne_zero.mpr h2F)
        (dvd_refl (constrTwoAuxGenPoly F hq hξ)) (by
          simp only [T]
          rw [sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
            sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
            sum_singleton, hg_eq]
          dsimp only [f]
          simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (4 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 2 by decide,
            show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, sub_self, map_zero, map_neg,
            map_add, C_1, map_ofNat, pow_zero, mul_one]
          ring)
      rw [← constrTwoAuxCode_def hq hξ] at hw_mem
      exact ⟨w, hw_mem, hw_ne, hw_wt.trans hT_card⟩
    · let T : Finset (Fin (4 * Fintype.card F - 4)) :=
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩}
      let f : Fin (4 * Fintype.card F - 4) → F := fun i ↦
        if i.1 = 0 then 1 else if i.1 = 1 then -2 else if i.1 = 2 then 1 else
          if i.1 = 3 then -1 else 1
      have hT_card : T.card = 5 := by
        simp only [T]
        rw [card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]),
          card_insert_of_notMem (by simp [Fin.ext_iff]), card_singleton]
      obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ := polyToCodeword_sparse (by omega) T
        ⟨⟨0, by omega⟩, by simp [T]⟩ f (fun i hi ↦ by
          simp only [T, mem_insert, mem_singleton, Fin.ext_iff] at hi
          dsimp only [f]
          rcases hi with h | h | h | h | h <;> simp only [h] <;> split_ifs <;>
            first | omega | exact one_ne_zero | exact neg_ne_zero.mpr one_ne_zero |
              exact neg_ne_zero.mpr h2F)
        (dvd_refl (constrTwoAuxGenPoly F hq hξ)) (by
          simp only [T]
          rw [sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
            sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
            sum_singleton, hg_eq]
          dsimp only [f]
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
            show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, neg_add_cancel, map_zero,
            map_neg, map_sub, C_1, map_ofNat, pow_zero, pow_one, mul_one]
          ring)
      rw [← constrTwoAuxCode_def hq hξ] at hw_mem
      exact ⟨w, hw_mem, hw_ne, hw_wt.trans hT_card⟩
  obtain ⟨w, hw_mem, hw_ne, hw_wt⟩ := hex5
  exact le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (constrTwoAuxCode F hq hξ).zero_mem hw_mem hw_ne).trans
      hw_wt.le) hge5

private lemma aux_no_three_one_run {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F ≠ 3) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * Fintype.card F - 4 - 5)
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoAuxCode F hq hξ) :
    ¬ IsTwoRunForm 3 r 1 c := by
  intro hrun
  have hq7 : 7 ≤ Fintype.card F := (odd_card_of_mod_four_eq_three hq).2.resolve_left hq3
  obtain ⟨u, hu_mem, hu_run, hu0⟩ := scale_twoRunForm (by omega) hc hrun
  have hc₁_ne : u ⟨1, by omega⟩ ≠ 0 :=
    (hu_run.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  let γ₁ : E := algebraMap F E (u ⟨1, by omega⟩)
  let γ₂ : E := algebraMap F E (u ⟨2, by omega⟩)
  let γℓ : E := algebraMap F E (u ⟨3 + r, by omega⟩)
  have hγ₁_ne : γ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc₁_ne
  have haeval : ∀ x : E, aeval x (TauCeti.codewordToPoly u) =
      1 + γ₁ * x + γ₂ * x ^ 2 + γℓ * x ^ (3 + r) := fun x ↦ by
    rw [hu_run.aeval_codewordToPoly x, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.val_zero, Fin.val_succ, add_zero, pow_zero, hu0, map_one, one_mul]; ring
  have h1 := (haeval 1).symm.trans (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inl rfl))
  have hξ_ev :=
    (haeval ξ).symm.trans (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inl rfl)))
  have hξ2_pos := (haeval (ξ ^ 2)).symm.trans
    (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hξ2_neg := (haeval (-(ξ ^ 2))).symm.trans
    (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [← pow_mul, ← pow_mul] at hξ2_pos
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext hq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  rcases Nat.even_or_odd (3 + r) with heven | ⟨m, hm_eq⟩
  · have hodd0 := (even_odd_eq_zero h2E (a := 1 + γ₂ * ξ ^ 4 + γℓ * ξ ^ (2 * (3 + r)))
      (b := γ₁ * ξ ^ 2) (by linear_combination hξ2_pos)
      (by rw [neg_sq_pow_even heven] at hξ2_neg; linear_combination hξ2_neg)).2
    exact mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0) hodd0
  · have hm_ge : 2 ≤ m := by omega
    obtain ⟨heq_ev, heq_od⟩ := even_odd_eq_zero h2E (a := 1 + γ₂ * ξ ^ 4)
      (b := γ₁ * ξ ^ 2 + γℓ * ξ ^ (2 * (3 + r))) (by linear_combination hξ2_pos)
      (by rw [neg_sq_pow_odd ⟨m, hm_eq⟩] at hξ2_neg; linear_combination hξ2_neg)
    have hγ₁_eq : γ₁ = -γℓ * ξ ^ (4 * m) := by
      rw [show 2 * (3 + r) = 2 + 4 * m by omega, pow_add] at heq_od
      have h0 : ξ ^ 2 * (γ₁ + γℓ * ξ ^ (4 * m)) = 0 := by linear_combination heq_od
      have hsum := mul_left_cancel₀ (pow_ne_zero 2 hξ0) (h0.trans (mul_zero _).symm)
      linear_combination hsum
    have hA : γℓ * ξ ^ 4 * (1 - ξ ^ (2 * m)) * (1 + ξ ^ (2 * m)) =
        (1 - ξ ^ 2) * (1 + ξ ^ 2) := by
      rw [hγ₁_eq] at h1
      have hlin : γℓ * ξ ^ 4 * (1 - ξ ^ (4 * m)) - (1 - ξ ^ 4) = 0 := by
        linear_combination ξ ^ 4 * h1 - heq_ev
      rw [show ξ ^ (4 * m) = (ξ ^ (2 * m)) ^ 2 by rw [← pow_mul]; congr 1; omega] at hlin
      linear_combination hlin
    have hB : γℓ * ξ ^ (2 * m + 3) * (1 - ξ ^ (2 * m)) = 1 - ξ ^ 2 := by
      rw [hγ₁_eq, hm_eq] at hξ_ev
      have hp1 : ξ ^ (4 * m) * ξ * ξ ^ 2 = ξ ^ (2 * m + 3) * ξ ^ (2 * m) := by
        rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
      have hp2 : ξ ^ (2 * m + 1) * ξ ^ 2 = ξ ^ (2 * m + 3) := by rw [← pow_add]
      linear_combination ξ ^ 2 * hξ_ev - heq_ev + γℓ * hp1 - γℓ * hp2
    have hξ2_ne : 1 - ξ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hprod : (1 - ξ ^ 2) * (ξ ^ (2 * m) * (1 + ξ ^ 2)) =
        (1 - ξ ^ 2) * (ξ * (1 + ξ ^ (2 * m))) := by
      have hp' : ξ ^ (2 * m) * ξ ^ 4 = ξ * ξ ^ (2 * m + 3) := by rw [← pow_add, ← pow_succ']
      calc (1 - ξ ^ 2) * (ξ ^ (2 * m) * (1 + ξ ^ 2))
          = γℓ * (ξ ^ (2 * m) * ξ ^ 4) * (1 - ξ ^ (2 * m)) * (1 + ξ ^ (2 * m)) := by
            linear_combination -ξ ^ (2 * m) * hA
        _ = ξ * (γℓ * ξ ^ (2 * m + 3) * (1 - ξ ^ (2 * m))) * (1 + ξ ^ (2 * m)) := by
            rw [hp']; ring
        _ = (1 - ξ ^ 2) * (ξ * (1 + ξ ^ (2 * m))) := by rw [hB]; ring
    have hrel_sq : (ξ ^ (2 * m)) ^ 2 * (1 + 2 * ξ ^ 2 + ξ ^ 4) -
        ξ ^ 2 * (1 + 2 * ξ ^ (2 * m) + (ξ ^ (2 * m)) ^ 2) = 0 := by
      have hsq := congrArg (· ^ 2) (mul_left_cancel₀ hξ2_ne hprod)
      linear_combination hsq
    obtain ⟨b₄, hb₄⟩ := constr2_pow_four_mem_range_algebraMap hq hξ
    have hξ2_pow_ne := constr2_sq_pow_card_ne hq hξ
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h2m : ξ ^ (2 * (t + t)) = algebraMap F E (b₄ ^ t) := by
        rw [map_pow, hb₄, ← pow_mul]; congr 1; omega
      have hdecomp : algebraMap F E ((b₄ ^ t) ^ 2 * (1 + b₄)) +
          algebraMap F E ((b₄ ^ t) ^ 2 - 2 * b₄ ^ t - 1) * ξ ^ 2 = 0 := by
        simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, hb₄, ← h2m]
        linear_combination hrel_sq
      have hc0_eq := (eq_zero_of_add_mul_eq_zero_of_pow_card_ne hξ2_pow_ne hdecomp).1
      have hE0 : (ξ ^ (2 * (t + t))) ^ 2 * (1 + ξ ^ 4) = 0 := by
        simpa only [map_mul, map_pow, map_add, map_one, map_zero, hb₄, ← h2m] using
          congrArg (algebraMap F E) hc0_eq
      have h4 : ξ ^ 4 = -1 := by
        have h14 := (mul_eq_zero.mp hE0).resolve_left (pow_ne_zero 2 (pow_ne_zero _ hξ0))
        linear_combination h14
      have hξ8 : ξ ^ 8 = 1 := by calc ξ ^ 8 = (ξ ^ 4) ^ 2 := by ring
        _ = 1 := by rw [h4]; ring
      exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) hξ8
    · have h2m : ξ ^ (2 * (2 * t + 1)) = algebraMap F E (b₄ ^ t) * ξ ^ 2 := by
        rw [map_pow, hb₄, ← pow_mul, ← pow_add]; congr 1; omega
      have h2m_sq : (ξ ^ (2 * (2 * t + 1))) ^ 2 = algebraMap F E (b₄ ^ (2 * t + 1)) := by
        rw [map_pow, hb₄, ← pow_mul, ← pow_mul]; congr 1; omega
      have hdecomp : algebraMap F E (b₄ ^ (2 * t + 1) * (1 + b₄) - 2 * b₄ ^ (t + 1)) +
          algebraMap F E (b₄ ^ (2 * t + 1) - 1) * ξ ^ 2 = 0 := by
        have hb_succ : algebraMap F E (b₄ ^ (t + 1)) = algebraMap F E (b₄ ^ t) * ξ ^ 4 := by
          rw [pow_succ, map_mul, hb₄]
        rw [h2m_sq, h2m] at hrel_sq
        simp only [map_sub, map_mul, map_add, map_one, map_ofNat, hb_succ, hb₄]
        linear_combination hrel_sq
      obtain ⟨hc_const, hc_lin⟩ := eq_zero_of_add_mul_eq_zero_of_pow_card_ne hξ2_pow_ne hdecomp
      have hb_odd : b₄ ^ (2 * t + 1) = 1 := sub_eq_zero.mp hc_lin
      have hsq_b : (b₄ ^ (t + 1) - 1) ^ 2 = 0 := by
        have hb2 : (b₄ ^ (t + 1)) ^ 2 = b₄ ^ (2 * t + 1) * b₄ := by
          rw [← pow_mul, ← pow_succ]; congr 1; omega
        rw [hb_odd] at hc_const hb2; linear_combination hb2 + hc_const
      have hbt1 : b₄ ^ (t + 1) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_b)
      have hξ_pow1 : ξ ^ (4 * (t + 1)) = 1 := by rw [pow_mul, ← hb₄, ← map_pow, hbt1, map_one]
      exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) hξ_pow1

private lemma aux_no_two_two_run {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) (hq3 : Fintype.card F ≠ 3) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 4 * Fintype.card F - 4 - 5)
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoAuxCode F hq hξ) :
    ¬ IsTwoRunForm 2 r 2 c := by
  intro hrun
  have hq7 : 7 ≤ Fintype.card F := (odd_card_of_mod_four_eq_three hq).2.resolve_left hq3
  obtain ⟨u, hu_mem, hu_run, hu0⟩ := scale_twoRunForm (by omega) hc hrun
  let c₁ := u ⟨1, by omega⟩
  let γ₁ : E := algebraMap F E c₁
  let γℓ : E := algebraMap F E (u ⟨2 + r, by omega⟩)
  let γℓ₁ : E := algebraMap F E (u ⟨2 + r + 1, by omega⟩)
  have haeval : ∀ x : E, aeval x (TauCeti.codewordToPoly u) =
      1 + γ₁ * x + γℓ * x ^ (2 + r) + γℓ₁ * x ^ (2 + r + 1) := fun x ↦ by
    rw [hu_run.aeval_codewordToPoly x, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.val_zero, Fin.val_succ, add_zero, pow_zero, hu0, map_one, one_mul]; ring
  have h1 := (haeval 1).symm.trans (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inl rfl))
  have hξ_ev :=
    (haeval ξ).symm.trans (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inl rfl)))
  have hξ2_pos := (haeval (ξ ^ 2)).symm.trans
    (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hξ2_neg := (haeval (-(ξ ^ 2))).symm.trans
    (aeval_codeword_aux_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rw [← pow_mul, ← pow_mul] at hξ2_pos
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext hq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  rcases Nat.even_or_odd (2 + r) with heven | hodd
  · obtain ⟨heq_ev, heq_od⟩ := even_odd_eq_zero h2E (a := 1 + γℓ * ξ ^ (2 * (2 + r)))
      (b := γ₁ * ξ ^ 2 + γℓ₁ * ξ ^ (2 * (2 + r + 1))) (by linear_combination hξ2_pos)
      (by
        rw [neg_sq_pow_even heven, neg_sq_pow_odd heven.add_one] at hξ2_neg
        linear_combination hξ2_neg)
    have hγℓ₁_eq : γℓ₁ = γ₁ * γℓ := by
      rw [show ξ ^ (2 * (2 + r + 1)) = ξ ^ 2 * ξ ^ (2 * (2 + r)) by
        rw [← pow_add]; congr 1; omega] at heq_od
      have h0 : ξ ^ 2 * ξ ^ (2 * (2 + r)) * (γℓ₁ - γ₁ * γℓ) = 0 := by
        linear_combination heq_od - γ₁ * ξ ^ 2 * heq_ev
      exact sub_eq_zero.mp
        (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hξ0) (pow_ne_zero _ hξ0))
          (h0.trans (mul_zero _).symm))
    have hfac : (1 + γ₁ * ξ) * (1 + γℓ * ξ ^ (2 + r)) = 0 := by
      rw [hγℓ₁_eq, pow_succ] at hξ_ev; linear_combination hξ_ev
    rcases mul_eq_zero.mp hfac with hlin1 | hlin2
    · have hsq : algebraMap F E (-1) + algebraMap F E (c₁ ^ 2) * ξ ^ 2 = 0 := by
        have hγ1 : γ₁ * ξ = -1 := by linear_combination hlin1
        have hsq' := congrArg (· ^ 2) hγ1
        simp only [map_neg, map_one, map_pow]; linear_combination hsq'
      exact neg_ne_zero.mpr one_ne_zero
        (eq_zero_of_add_mul_eq_zero_of_pow_card_ne (constr2_sq_pow_card_ne hq hξ) hsq).1
    · have hγℓ_pow : γℓ * ξ ^ (2 + r) = -1 := by linear_combination hlin2
      have hdiff : (γℓ * ξ ^ (2 + r)) * (ξ ^ (2 + r) - 1) = 0 := by
        rw [show ξ ^ (2 * (2 + r)) = ξ ^ (2 + r) * ξ ^ (2 + r) by
          rw [← pow_add]; congr 1; omega] at heq_ev
        linear_combination heq_ev - hlin2
      rw [hγℓ_pow] at hdiff
      exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (neg_ne_zero.mpr one_ne_zero)))
  · obtain ⟨heq_ev, heq_od⟩ := even_odd_eq_zero h2E (a := 1 + γℓ₁ * ξ ^ (2 * (2 + r + 1)))
      (b := γ₁ * ξ ^ 2 + γℓ * ξ ^ (2 * (2 + r))) (by linear_combination hξ2_pos)
      (by
        rw [neg_sq_pow_odd hodd, neg_sq_pow_even hodd.add_one] at hξ2_neg
        linear_combination hξ2_neg)
    have hγ₁_eq : γ₁ = -γℓ * ξ ^ (2 * (r + 1)) := by
      rw [show 2 * (2 + r) = 2 + 2 * (r + 1) by omega, pow_add] at heq_od
      have h0 : ξ ^ 2 * (γ₁ + γℓ * ξ ^ (2 * (r + 1))) = 0 := by linear_combination heq_od
      have hsum := mul_left_cancel₀ (pow_ne_zero 2 hξ0) (h0.trans (mul_zero _).symm)
      linear_combination hsum
    have hA : γℓ * ξ ^ (2 * (2 + r + 1)) * (1 - ξ ^ (r + 1)) * (1 + ξ ^ (r + 1)) =
        (1 - ξ ^ (2 + r + 1)) * (1 + ξ ^ (2 + r + 1)) := by
      rw [hγ₁_eq] at h1
      have hlin : γℓ * ξ ^ (2 * (2 + r + 1)) * (1 - ξ ^ (2 * (r + 1))) -
          (1 - ξ ^ (2 * (2 + r + 1))) = 0 := by
        linear_combination ξ ^ (2 * (2 + r + 1)) * h1 - heq_ev
      rw [show ξ ^ (2 * (r + 1)) = (ξ ^ (r + 1)) ^ 2 by rw [← pow_mul, mul_comm 2],
        show ξ ^ (2 * (2 + r + 1)) = (ξ ^ (2 + r + 1)) ^ 2 by rw [← pow_mul, mul_comm 2]] at hlin
      linear_combination hlin
    have hB : γℓ * ξ ^ (2 * (2 + r) + 1) * (1 - ξ ^ (r + 1)) = 1 - ξ ^ (2 + r + 1) := by
      rw [hγ₁_eq] at hξ_ev
      have hq1 : ξ ^ (2 * (r + 1)) * ξ * ξ ^ (2 + r + 1) =
          ξ ^ (2 * (2 + r) + 1) * ξ ^ (r + 1) := by
        rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
      have hq2 : ξ ^ (2 + r) * ξ ^ (2 + r + 1) = ξ ^ (2 * (2 + r) + 1) := by
        rw [← pow_add]; congr 1; omega
      have hq3 : ξ ^ (2 + r + 1) * ξ ^ (2 + r + 1) = ξ ^ (2 * (2 + r + 1)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination ξ ^ (2 + r + 1) * hξ_ev - heq_ev + γℓ * hq1 - γℓ * hq2 + γℓ₁ * hq3
    have hℓ1_ne : 1 - ξ ^ (2 + r + 1) ≠ 0 :=
      sub_ne_zero.mpr (hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hprod : (1 - ξ ^ (2 + r + 1)) * (ξ * (1 + ξ ^ (r + 1))) =
        (1 - ξ ^ (2 + r + 1)) * (1 + ξ ^ (2 + r + 1)) := by
      have hp : ξ ^ (2 * (2 + r + 1)) = ξ * ξ ^ (2 * (2 + r) + 1) := by
        rw [← pow_succ', show 2 * (2 + r) + 1 + 1 = 2 * (2 + r + 1) by omega]
      calc (1 - ξ ^ (2 + r + 1)) * (ξ * (1 + ξ ^ (r + 1)))
          = (γℓ * ξ ^ (2 * (2 + r) + 1) * (1 - ξ ^ (r + 1))) * (ξ * (1 + ξ ^ (r + 1))) := by
            rw [hB]
        _ = γℓ * ξ ^ (2 * (2 + r + 1)) * (1 - ξ ^ (r + 1)) * (1 + ξ ^ (r + 1)) := by rw [hp]; ring
        _ = (1 - ξ ^ (2 + r + 1)) * (1 + ξ ^ (2 + r + 1)) := hA
    have hrel := mul_left_cancel₀ hℓ1_ne hprod
    have hfac : (ξ - 1) * (1 - ξ ^ (2 + r)) = 0 := by
      have hq1 : ξ * ξ ^ (r + 1) = ξ ^ (2 + r) := by rw [← pow_succ']; congr 1; omega
      have hq2 : ξ ^ (2 + r + 1) = ξ * ξ ^ (2 + r) := pow_succ' ξ (2 + r)
      rw [mul_add, mul_one, hq1, hq2] at hrel; linear_combination hrel
    rcases mul_eq_zero.mp hfac with hξ1 | hξℓ
    · exact hξ.pow_ne_one_of_pos_of_lt (by omega : 1 ≠ 0) (by omega)
        ((pow_one ξ).trans (sub_eq_zero.mp hξ1))
    · exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp hξℓ).symm

/-- `constrTwoAuxCode F hq hξ` has exact minimum symbol-pair distance `7`. -/
theorem constr2_aux_bSymbolMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.bSymbolMinDist 2 (constrTwoAuxCode F hq hξ :
      Set (Fin (4 * Fintype.card F - 4) → F)) = 7 := by
  let S : Set (Fin (4 * Fintype.card F - 4) → F) := constrTwoAuxCode F hq hξ
  have hn8 : 8 ≤ 4 * Fintype.card F - 4 := eight_le_len_of_mod_four hq
  have hne_bot := constrTwoAuxCode_ne_bot hq hξ
  have hcyc := isCyclicCode_constrTwoAuxCode hq hξ
  have hconsta := TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mpr hcyc
  have hsing := singleton_type_bound_finrank (by omega : 2 ≤ 4 * Fintype.card F - 4) hne_bot
  rw [finrank_constrTwoAuxCode hq hξ] at hsing
  have hle7 : TauCeti.bSymbolMinDist 2 S ≤ 7 := by dsimp [S]; omega
  by_cases hq3 : Fintype.card F = 3
  · have hdH := aux_hammingMinDist_card_three hq hξ hq3
    have hnmds : ¬ TauCeti.IsMDS (constrTwoAuxCode F hq hξ) := by
      rw [TauCeti.isMDS_iff_of_ne_bot hne_bot, finrank_constrTwoAuxCode, hdH, Fintype.card_fin]
      omega
    have hge := (lem_chen2017 hconsta hne_bot (by omega)).mpr hnmds
    dsimp [S] at hle7; omega
  · have hq7 : 7 ≤ Fintype.card F := (odd_card_of_mod_four_eq_three hq).2.resolve_left hq3
    obtain ⟨w, hw_mem_main, hw_ne, hw_wt⟩ := exists_weight_four_codeword_of_ne_three hq hξ hq3
    have hw_mem : w ∈ constrTwoAuxCode F hq hξ :=
      constrTwoCode_le_constrTwoAuxCode hq hξ hw_mem_main
    have hdH : S.hammingMinDist = 4 := le_antisymm
      ((Set.hammingMinDist_le_hammingNorm (constrTwoAuxCode F hq hξ).zero_mem hw_mem hw_ne).trans
        hw_wt.le) (bch_four_le_auxCode hq hξ)
    have hnmds : ¬ TauCeti.IsMDS (constrTwoAuxCode F hq hξ) := by
      rw [TauCeti.isMDS_iff_of_ne_bot hne_bot, finrank_constrTwoAuxCode, show
        (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = 4
        from hdH, Fintype.card_fin]
      omega
    have hge6 := (lem_chen2017 hconsta hne_bot (by dsimp [S] at hdH; omega)).mpr hnmds
    rw [show (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = 4
      from hdH] at hge6
    by_contra hne7
    have heq6 : TauCeti.bSymbolMinDist 2 S = 6 := by dsimp [S] at hle7 hne7 ⊢; omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := TauCeti.exists_bSymbolDist_eq_bSymbolMinDist
      ⟨0, (constrTwoAuxCode F hq hξ).zero_mem, z, hz, hz0.symm⟩
    have hc_mem : x - y ∈ constrTwoAuxCode F hq hξ := (constrTwoAuxCode F hq hξ).sub_mem hx hy
    have hc_hw : 4 ≤ hammingNorm (x - y) := by
      have hle := Set.hammingMinDist_le_hammingNorm
        (C := (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)))
        (constrTwoAuxCode F hq hξ).zero_mem hc_mem (sub_ne_zero.mpr hxy)
      change S.hammingMinDist ≤ hammingNorm (x - y) at hle
      omega
    have hc_pw : TauCeti.bSymbolWeight 2 (x - y) = 6 := by
      rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist, heq6]
    obtain ⟨k, hcases⟩ := pairWeight_eq_six_shift_cases (by omega) hc_hw hc_pw
    have hc'_mem := cyclicShiftEquiv_pow_mem_of_isCyclicCode hcyc k hc_mem
    rcases hcases with h1 | ⟨r, hr1, hr2, h31⟩ | ⟨r, hr1, hr2, h22⟩
    · exact not_isOneRunForm_of_mem_cyclicCodeOfGenPoly (by omega)
        (by rw [natDegree_constrTwoAuxGenPoly hq hξ])
        (by rw [← constrTwoAuxCode_def hq hξ]; exact hc'_mem) h1
    · exact aux_no_three_one_run hq hξ hq3 hr1 hr2 hc'_mem h31
    · exact aux_no_two_two_run hq hξ hq3 hr1 hr2 hc'_mem h22

/-- `constrTwoAuxCode F hq hξ` is a linear MDS symbol-pair (`b = 2`) code. -/
theorem constr2_aux_isLinearBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    InformationTheory.IsBSymbolMDS 2 (constrTwoAuxCode F hq hξ) := by
  have hn8 := eight_le_len_of_mod_four hq
  rw [InformationTheory.isBSymbolMDS_iff_of_ne_bot (constrTwoAuxCode_ne_bot hq hξ),
    finrank_constrTwoAuxCode, constr2_aux_bSymbolMinDist]
  omega

/-- `constrTwoAuxCode F hq hξ` is an MDS symbol-pair (`b = 2`) code. -/
theorem constr2_aux_isBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    IsNonlinearBSymbolMDS 2 (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) →
      F)) := by
  have hn8 := eight_le_len_of_mod_four hq
  exact (isBSymbolMDS_two_iff_isNonlinearBSymbolMDS (by omega) _).mp
    (constr2_aux_isLinearBSymbolMDS hq hξ)

/-- **Kai–Zhou–Zhu auxiliary MDS symbol-pair theorem**: `constrTwoAuxCode F hq hξ` is a linear and
nonlinear $(4q - 4, d_P = 7)_q$ MDS symbol-pair code. -/
theorem constr2_aux_mds {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    IsNonlinearBSymbolMDS 2 (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)) ∧
      InformationTheory.IsBSymbolMDS 2 (constrTwoAuxCode F hq hξ) ∧
      TauCeti.bSymbolMinDist 2
        (constrTwoAuxCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)) = 7 :=
  ⟨constr2_aux_isBSymbolMDS hq hξ, constr2_aux_isLinearBSymbolMDS hq hξ,
    constr2_aux_bSymbolMinDist hq hξ⟩

/-! ### 4. Lemmas 10, 11, and 12: exclusion of 2-run and 3-run pair-weight `7` forms -/

private lemma main_roots_eval_eq_zero {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E} (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4))
    {u : Fin (4 * Fintype.card F - 4) → F} (hu_mem : u ∈ constrTwoCode F hq hξ)
    {P : E → E} (hP : ∀ x : E, aeval x (TauCeti.codewordToPoly u) = P x) :
    P 1 = 0 ∧ P (-1) = 0 ∧ P (ξ ^ 2) = 0 ∧ P (-(ξ ^ 2)) = 0 :=
  ⟨(hP 1).symm.trans (aeval_codeword_main_eq_zero hq hξ hu_mem (Or.inl rfl)),
    (hP (-1)).symm.trans (aeval_codeword_main_eq_zero hq hξ hu_mem (Or.inr (Or.inl rfl))),
    (hP (ξ ^ 2)).symm.trans
      (aeval_codeword_main_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    (hP (-(ξ ^ 2))).symm.trans
      (aeval_codeword_main_eq_zero hq hξ hu_mem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩

/-- `constrTwoCode F hq hξ` contains no codeword in `IsTwoRunForm 4 r 1`. -/
theorem constr2_no_four_one_run {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) {r : ℕ}
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoCode F hq hξ) :
    ¬ IsTwoRunForm 4 r 1 c := by
  intro hrun
  have hn8 : 8 ≤ 4 * Fintype.card F - 4 := eight_le_len_of_mod_four hq
  have hle : 4 + r + 1 ≤ 4 * Fintype.card F - 4 := hrun.le
  obtain ⟨u, hu_mem, hu_run, hu0⟩ := scale_twoRunForm (by omega) hc hrun
  have hc₁_ne : u ⟨1, by omega⟩ ≠ 0 :=
    (hu_run.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  let γ₁ : E := algebraMap F E (u ⟨1, by omega⟩)
  let γ₂ : E := algebraMap F E (u ⟨2, by omega⟩)
  let γ₃ : E := algebraMap F E (u ⟨3, by omega⟩)
  let γℓ : E := algebraMap F E (u ⟨4 + r, by omega⟩)
  have hγ₁_ne : γ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc₁_ne
  obtain ⟨h1, hm1, hξ2_pos, hξ2_neg⟩ := main_roots_eval_eq_zero hq hξ hu_mem
    (P := fun x : E ↦ 1 + γ₁ * x + γ₂ * x ^ 2 + γ₃ * x ^ 3 + γℓ * x ^ (4 + r)) fun x ↦ by
      rw [hu_run.aeval_codewordToPoly x, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [Fin.val_zero, Fin.val_succ, add_zero, pow_zero, hu0, map_one, one_mul]; ring
  rw [← pow_mul, ← pow_mul, ← pow_mul] at hξ2_pos
  have hp3 : (-(ξ ^ 2)) ^ 3 = -(ξ ^ 6) := by ring
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext hq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  rcases Nat.even_or_odd (4 + r) with heven | hodd
  · have h1_od : γ₁ + γ₃ = 0 := (even_odd_eq_zero h2E (a := 1 + γ₂ + γℓ) (b := γ₁ + γ₃)
      (by linear_combination h1)
      (by rw [heven.neg_one_pow] at hm1; linear_combination hm1)).2
    have hξ2_od : γ₁ * ξ ^ 2 + γ₃ * ξ ^ 6 = 0 :=
      (even_odd_eq_zero h2E (a := 1 + γ₂ * ξ ^ 4 + γℓ * ξ ^ (2 * (4 + r)))
        (b := γ₁ * ξ ^ 2 + γ₃ * ξ ^ 6) (by linear_combination hξ2_pos)
        (by rw [neg_sq_pow_even heven, hp3] at hξ2_neg; linear_combination hξ2_neg)).2
    have hfac : γ₁ * ξ ^ 2 * (1 - ξ ^ 4) = 0 := by linear_combination hξ2_od - ξ ^ 6 * h1_od
    exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0)))).symm
  · have h1_ev : 1 + γ₂ = 0 := (even_odd_eq_zero h2E (a := 1 + γ₂) (b := γ₁ + γ₃ + γℓ)
      (by linear_combination h1)
      (by rw [hodd.neg_one_pow] at hm1; linear_combination hm1)).1
    have hξ2_ev : 1 + γ₂ * ξ ^ 4 = 0 :=
      (even_odd_eq_zero h2E (a := 1 + γ₂ * ξ ^ 4)
        (b := γ₁ * ξ ^ 2 + γ₃ * ξ ^ 6 + γℓ * ξ ^ (2 * (4 + r))) (by linear_combination hξ2_pos)
        (by rw [neg_sq_pow_odd hodd, hp3] at hξ2_neg; linear_combination hξ2_neg)).1
    have hsub : ξ ^ 4 - 1 = 0 := by linear_combination ξ ^ 4 * h1_ev - hξ2_ev
    exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp hsub)

/-- `constrTwoCode F hq hξ` contains no codeword in `IsTwoRunForm 3 r 2`. -/
theorem constr2_no_three_two_run {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) {r : ℕ}
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoCode F hq hξ) :
    ¬ IsTwoRunForm 3 r 2 c := by
  intro hrun
  have hn8 : 8 ≤ 4 * Fintype.card F - 4 := eight_le_len_of_mod_four hq
  have hle : 3 + r + 2 ≤ 4 * Fintype.card F - 4 := hrun.le
  obtain ⟨u, hu_mem, hu_run, hu0⟩ := scale_twoRunForm (by omega) hc hrun
  have hc₁_ne : u ⟨1, by omega⟩ ≠ 0 :=
    (hu_run.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  have hc₂_ne : u ⟨2, by omega⟩ ≠ 0 :=
    (hu_run.ne_zero_iff ⟨2, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  let γ₁ : E := algebraMap F E (u ⟨1, by omega⟩)
  let γ₂ : E := algebraMap F E (u ⟨2, by omega⟩)
  let γℓ : E := algebraMap F E (u ⟨3 + r, by omega⟩)
  let γℓ₁ : E := algebraMap F E (u ⟨3 + r + 1, by omega⟩)
  have hγ₁_ne : γ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc₁_ne
  have hγ₂_ne : γ₂ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc₂_ne
  obtain ⟨h1, hm1, hξ2_pos, hξ2_neg⟩ := main_roots_eval_eq_zero hq hξ hu_mem
    (P := fun x : E ↦ 1 + γ₁ * x + γ₂ * x ^ 2 + γℓ * x ^ (3 + r) + γℓ₁ * x ^ (3 + r + 1))
    fun x ↦ by
      rw [hu_run.aeval_codewordToPoly x, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [Fin.val_zero, Fin.val_succ, add_zero, pow_zero, hu0, map_one, one_mul]; ring
  rw [← pow_mul, ← pow_mul, ← pow_mul] at hξ2_pos
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext hq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  rcases Nat.even_or_odd (3 + r) with heven | hodd
  · obtain ⟨h1_ev, h1_od⟩ := even_odd_eq_zero h2E (a := 1 + γ₂ + γℓ) (b := γ₁ + γℓ₁)
      (by linear_combination h1)
      (by rw [heven.neg_one_pow, heven.add_one.neg_one_pow] at hm1; linear_combination hm1)
    obtain ⟨hξ2_ev, hξ2_od⟩ := even_odd_eq_zero h2E
      (a := 1 + γ₂ * ξ ^ 4 + γℓ * ξ ^ (2 * (3 + r)))
      (b := γ₁ * ξ ^ 2 + γℓ₁ * ξ ^ (2 * (3 + r + 1))) (by linear_combination hξ2_pos)
      (by
        rw [neg_sq_pow_even heven, neg_sq_pow_odd heven.add_one] at hξ2_neg
        linear_combination hξ2_neg)
    have hfac1 : γ₁ * ξ ^ 2 * (1 - ξ ^ (2 * (3 + r))) = 0 := by
      rw [show ξ ^ (2 * (3 + r + 1)) = ξ ^ 2 * ξ ^ (2 * (3 + r)) by
        rw [← pow_add]; congr 1; omega] at hξ2_od
      linear_combination hξ2_od - ξ ^ 2 * ξ ^ (2 * (3 + r)) * h1_od
    have hξ2ℓ : ξ ^ (2 * (3 + r)) = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_left
        (mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0)))).symm
    rw [hξ2ℓ, mul_one] at hξ2_ev
    have hfac2 : γ₂ * (ξ ^ 4 - 1) = 0 := by linear_combination hξ2_ev - h1_ev
    exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left hγ₂_ne))
  · obtain ⟨h1_ev, h1_od⟩ := even_odd_eq_zero h2E (a := 1 + γ₂ + γℓ₁) (b := γ₁ + γℓ)
      (by linear_combination h1)
      (by rw [hodd.neg_one_pow, hodd.add_one.neg_one_pow] at hm1; linear_combination hm1)
    obtain ⟨hξ2_ev, hξ2_od⟩ := even_odd_eq_zero h2E
      (a := 1 + γ₂ * ξ ^ 4 + γℓ₁ * ξ ^ (2 * (3 + r + 1)))
      (b := γ₁ * ξ ^ 2 + γℓ * ξ ^ (2 * (3 + r))) (by linear_combination hξ2_pos)
      (by
        rw [neg_sq_pow_odd hodd, neg_sq_pow_even hodd.add_one] at hξ2_neg
        linear_combination hξ2_neg)
    have hfac1 : γ₁ * ξ ^ 2 * (1 - ξ ^ (2 * (3 + r) - 2)) = 0 := by
      rw [show ξ ^ (2 * (3 + r)) = ξ ^ 2 * ξ ^ (2 * (3 + r) - 2) by
        rw [← pow_add]; congr 1; omega] at hξ2_od
      linear_combination hξ2_od - ξ ^ 2 * ξ ^ (2 * (3 + r) - 2) * h1_od
    have hξ2ℓ : ξ ^ (2 * (3 + r) - 2) = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_left
        (mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0)))).symm
    rw [show 2 * (3 + r + 1) = (2 * (3 + r) - 2) + 4 by omega, pow_add, hξ2ℓ, one_mul] at hξ2_ev
    have hsub : ξ ^ 4 - 1 = 0 := by linear_combination ξ ^ 4 * h1_ev - hξ2_ev
    exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.mp hsub)

/-- `constrTwoCode F hq hξ` contains no codeword in `IsThreeRunForm 2 r 1 s 1` when `1 ≤ s`. -/
theorem constr2_no_two_one_one_run {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) {r s : ℕ} (hs : 1 ≤ s)
    {c : Fin (4 * Fintype.card F - 4) → F} (hc : c ∈ constrTwoCode F hq hξ) :
    ¬ IsThreeRunForm 2 r 1 s 1 c := by
  intro hrun
  have hn8 : 8 ≤ 4 * Fintype.card F - 4 := eight_le_len_of_mod_four hq
  have hle : 2 + r + 1 + s + 1 ≤ 4 * Fintype.card F - 4 := hrun.le
  obtain ⟨u, hu_mem, hu_run, hu0⟩ := scale_threeRunForm (by omega) hc hrun
  have hc₁_ne : u ⟨1, by omega⟩ ≠ 0 :=
    (hu_run.ne_zero_iff ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  let γ₁ : E := algebraMap F E (u ⟨1, by omega⟩)
  let γℓ₁ : E := algebraMap F E (u ⟨2 + r, by omega⟩)
  let γℓ₂ : E := algebraMap F E (u ⟨2 + r + 1 + s, by omega⟩)
  have hγ₁_ne : γ₁ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hc₁_ne
  obtain ⟨h1, hm1, hξ2_pos, hξ2_neg⟩ := main_roots_eval_eq_zero hq hξ hu_mem
    (P := fun x : E ↦ 1 + γ₁ * x + γℓ₁ * x ^ (2 + r) + γℓ₂ * x ^ (2 + r + 1 + s)) fun x ↦ by
      rw [hu_run.aeval_codewordToPoly x, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [Fin.val_zero, Fin.val_succ, add_zero, pow_zero, hu0, map_one, one_mul]; ring
  rw [← pow_mul, ← pow_mul] at hξ2_pos
  have h2E : (2 : E) ≠ 0 := two_ne_zero_ext hq
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
  rcases Nat.even_or_odd (2 + r) with hev₁ | hod₁
  · rcases Nat.even_or_odd (2 + r + 1 + s) with hev₂ | hod₂
    · exact hγ₁_ne ((even_odd_eq_zero h2E (a := 1 + γℓ₁ + γℓ₂) (b := γ₁)
        (by linear_combination h1)
        (by rw [hev₁.neg_one_pow, hev₂.neg_one_pow] at hm1; linear_combination hm1)).2)
    · obtain ⟨h1_ev, h1_od⟩ := even_odd_eq_zero h2E (a := 1 + γℓ₁) (b := γ₁ + γℓ₂)
        (by linear_combination h1)
        (by rw [hev₁.neg_one_pow, hod₂.neg_one_pow] at hm1; linear_combination hm1)
      obtain ⟨hξ2_ev, hξ2_od⟩ := even_odd_eq_zero h2E
        (a := 1 + γℓ₁ * ξ ^ (2 * (2 + r))) (b := γ₁ * ξ ^ 2 + γℓ₂ * ξ ^ (2 * (2 + r + 1 + s)))
        (by linear_combination hξ2_pos)
        (by rw [neg_sq_pow_even hev₁, neg_sq_pow_odd hod₂] at hξ2_neg; linear_combination hξ2_neg)
      have hpow1 : ξ ^ (2 * (2 + r)) = 1 := sub_eq_zero.mp
        (by linear_combination ξ ^ (2 * (2 + r)) * h1_ev - hξ2_ev)
      have hpow2 : ξ ^ (2 * (2 + r + 1 + s) - 2) = 1 := by
        rw [show ξ ^ (2 * (2 + r + 1 + s)) = ξ ^ 2 * ξ ^ (2 * (2 + r + 1 + s) - 2) by
          rw [← pow_add]; congr 1; omega] at hξ2_od
        have hfac : γ₁ * ξ ^ 2 * (1 - ξ ^ (2 * (2 + r + 1 + s) - 2)) = 0 := by
          linear_combination hξ2_od - ξ ^ 2 * ξ ^ (2 * (2 + r + 1 + s) - 2) * h1_od
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0)))).symm
      have heq1 := eq_of_dvd_of_pos_of_lt_two_mul (by omega) (by omega)
        (hξ.dvd_of_pow_eq_one _ hpow1)
      have heq2 := eq_of_dvd_of_pos_of_lt_two_mul (by omega) (by omega)
        (hξ.dvd_of_pow_eq_one _ hpow2)
      omega
  · rcases Nat.even_or_odd (2 + r + 1 + s) with hev₂ | hod₂
    · have hr1 : 1 ≤ r := by obtain ⟨k, hk⟩ := hod₁; omega
      obtain ⟨h1_ev, h1_od⟩ := even_odd_eq_zero h2E (a := 1 + γℓ₂) (b := γ₁ + γℓ₁)
        (by linear_combination h1)
        (by rw [hod₁.neg_one_pow, hev₂.neg_one_pow] at hm1; linear_combination hm1)
      obtain ⟨hξ2_ev, hξ2_od⟩ := even_odd_eq_zero h2E
        (a := 1 + γℓ₂ * ξ ^ (2 * (2 + r + 1 + s))) (b := γ₁ * ξ ^ 2 + γℓ₁ * ξ ^ (2 * (2 + r)))
        (by linear_combination hξ2_pos)
        (by rw [neg_sq_pow_odd hod₁, neg_sq_pow_even hev₂] at hξ2_neg; linear_combination hξ2_neg)
      have hpow2 : ξ ^ (2 * (2 + r + 1 + s)) = 1 := sub_eq_zero.mp
        (by linear_combination ξ ^ (2 * (2 + r + 1 + s)) * h1_ev - hξ2_ev)
      have hpow1 : ξ ^ (2 * (2 + r) - 2) = 1 := by
        rw [show ξ ^ (2 * (2 + r)) = ξ ^ 2 * ξ ^ (2 * (2 + r) - 2) by
          rw [← pow_add]; congr 1; omega] at hξ2_od
        have hfac : γ₁ * ξ ^ 2 * (1 - ξ ^ (2 * (2 + r) - 2)) = 0 := by
          linear_combination hξ2_od - ξ ^ 2 * ξ ^ (2 * (2 + r) - 2) * h1_od
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero hγ₁_ne (pow_ne_zero 2 hξ0)))).symm
      have heq2 := eq_of_dvd_of_pos_of_lt_two_mul (by omega) (by omega)
        (hξ.dvd_of_pow_eq_one _ hpow2)
      have heq1 := eq_of_dvd_of_pos_of_lt_two_mul (by omega) (by omega)
        (hξ.dvd_of_pow_eq_one _ hpow1)
      omega
    · exact one_ne_zero ((even_odd_eq_zero h2E (a := (1 : E)) (b := γ₁ + γℓ₁ + γℓ₂)
        (by linear_combination h1)
        (by rw [hod₁.neg_one_pow, hod₂.neg_one_pow] at hm1; linear_combination hm1)).1)

/-! ### 5. Theorem 2, unconditional existence, and concrete `ZMod 3` / `ZMod 7` witnesses -/

/-- `constrTwoCode F hq hξ` has exact minimum symbol-pair distance `8`. -/
theorem constr2_bSymbolMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    TauCeti.bSymbolMinDist 2 (constrTwoCode F hq hξ :
      Set (Fin (4 * Fintype.card F - 4) → F)) = 8 := by
  let S : Set (Fin (4 * Fintype.card F - 4) → F) := constrTwoCode F hq hξ
  have hn8 : 8 ≤ 4 * Fintype.card F - 4 := eight_le_len_of_mod_four hq
  have hne_bot := constrTwoCode_ne_bot hq hξ
  have hcyc := isCyclicCode_constrTwoCode hq hξ
  have hconsta := TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mpr hcyc
  have hsing := singleton_type_bound_finrank (by omega : 2 ≤ 4 * Fintype.card F - 4) hne_bot
  rw [finrank_constrTwoCode hq hξ] at hsing
  have hle8 : TauCeti.bSymbolMinDist 2 S ≤ 8 := by dsimp [S]; omega
  by_cases hq3 : Fintype.card F = 3
  · have hdH := constr2_hammingDistance_eq_six hq hξ hq3
    have hnmds : ¬ TauCeti.IsMDS (constrTwoCode F hq hξ) := by
      rw [TauCeti.isMDS_iff_of_ne_bot hne_bot, finrank_constrTwoCode, hdH, Fintype.card_fin]
      omega
    have hge := (lem_chen2017 hconsta hne_bot (by omega)).mpr hnmds
    dsimp [S] at hle8; omega
  · have hq7 : 7 ≤ Fintype.card F := (odd_card_of_mod_four_eq_three hq).2.resolve_left hq3
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hnt : S.Nontrivial :=
      ⟨0, (constrTwoCode F hq hξ).zero_mem, z, hz, hz0.symm⟩
    have hsub := constrTwoCode_le_constrTwoAuxCode hq hξ
    have hge7 : 7 ≤ TauCeti.bSymbolMinDist 2 S := by
      rw [TauCeti.le_bSymbolMinDist_iff hnt]; intro x hx y hy hxy
      rw [← constr2_aux_bSymbolMinDist hq hξ]
      exact TauCeti.bSymbolMinDist_le (hsub hx) (hsub hy) hxy
    by_contra hne8
    have heq7 : TauCeti.bSymbolMinDist 2 S = 7 := by
      have hne8' : TauCeti.bSymbolMinDist 2 S ≠ 8 := hne8
      omega
    obtain ⟨x, hx, y, hy, -, hdist⟩ := TauCeti.exists_bSymbolDist_eq_bSymbolMinDist hnt
    have hc_mem : x - y ∈ constrTwoCode F hq hξ := (constrTwoCode F hq hξ).sub_mem hx hy
    have hc_pw : TauCeti.bSymbolWeight 2 (x - y) = 7 := by
      rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist, heq7]
    obtain ⟨k, hcases⟩ := pairWeight_eq_seven_shift_cases (by omega) hc_pw
    have hc'_mem := cyclicShiftEquiv_pow_mem_of_isCyclicCode hcyc k hc_mem
    rcases hcases with h1 | ⟨r, -, -, h41⟩ | ⟨r, -, -, h32⟩ |
        ⟨r, s, -, -, hs1, -, -, -, h211⟩
    · exact not_isOneRunForm_of_mem_cyclicCodeOfGenPoly (by omega)
        (by rw [natDegree_constrTwoGenPoly hq hξ])
        (by rw [← constrTwoCode_def hq hξ]; exact hc'_mem) h1
    · exact constr2_no_four_one_run hq hξ hc'_mem h41
    · exact constr2_no_three_two_run hq hξ hc'_mem h32
    · exact constr2_no_two_one_one_run hq hξ hs1 hc'_mem h211

/-- `constrTwoCode F hq hξ` is a linear MDS symbol-pair (`b = 2`) code. -/
theorem constr2_isLinearBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    InformationTheory.IsBSymbolMDS 2 (constrTwoCode F hq hξ) := by
  have hn8 := eight_le_len_of_mod_four hq
  rw [InformationTheory.isBSymbolMDS_iff_of_ne_bot (constrTwoCode_ne_bot hq hξ),
    finrank_constrTwoCode, constr2_bSymbolMinDist]
  omega

/-- `constrTwoCode F hq hξ` is an MDS symbol-pair (`b = 2`) code. -/
theorem constr2_isBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    IsNonlinearBSymbolMDS 2 (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)) := by
  have hn8 := eight_le_len_of_mod_four hq
  exact (isBSymbolMDS_two_iff_isNonlinearBSymbolMDS (by omega) _).mp
    (constr2_isLinearBSymbolMDS hq hξ)

/-- **Construction Two main theorem**: `constrTwoCode F hq hξ` is a linear and nonlinear
$(4q - 4, d_P = 8)_q$ MDS symbol-pair code. -/
theorem thm_constrTwo_mds {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq : Fintype.card F % 4 = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)) :
    IsNonlinearBSymbolMDS 2 (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)) ∧
      InformationTheory.IsBSymbolMDS 2 (constrTwoCode F hq hξ) ∧
      TauCeti.bSymbolMinDist 2
        (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)) = 8 :=
  ⟨constr2_isBSymbolMDS hq hξ, constr2_isLinearBSymbolMDS hq hξ, constr2_bSymbolMinDist hq hξ⟩

/-- **Unconditional existence for Construction Two**: over every finite field `F` with
`Fintype.card F % 4 = 3`, there exists a cyclic linear code of length `4 * Fintype.card F - 4` and
dimension `4 * Fintype.card F - 10` achieving minimum symbol-pair distance `8` and MDS symbol-pair
optimality. -/
theorem exists_constrTwo_mds (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) :
    ∃ C : TauCeti.LinearCode F (Fin (4 * Fintype.card F - 4)),
      TauCeti.IsCyclicCode C ∧ Module.finrank F C = 4 * Fintype.card F - 10 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin (4 * Fintype.card F - 4) → F)) = 8 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin (4 * Fintype.card F - 4) → F)) := by
  have hn8 := eight_le_len_of_mod_four hq
  obtain ⟨E, fField, fAlg, _, ξ, -, -, hξ⟩ :=
    exists_quadratic_primitiveRoot (F := F) (by omega) (constr2_len_dvd_card_sq_sub_one hq)
  exact ⟨constrTwoCode F hq hξ, isCyclicCode_constrTwoCode hq hξ, finrank_constrTwoCode hq hξ,
    constr2_bSymbolMinDist hq hξ, constr2_isLinearBSymbolMDS hq hξ, constr2_isBSymbolMDS hq hξ⟩

private lemma exists_constrTwo_mds_of_params {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 3) {n k dH : ℕ} (hn : 4 * Fintype.card F - 4 = n)
    (hk : 4 * Fintype.card F - 10 = k)
    (hdH : ∀ (E : Type u) [Field E] [Algebra F E] (ξ : E)
      (hξ : IsPrimitiveRoot ξ (4 * Fintype.card F - 4)),
      (constrTwoCode F hq hξ : Set (Fin (4 * Fintype.card F - 4) → F)).hammingMinDist = dH) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      TauCeti.IsCyclicCode C ∧ Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = dH ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) = 8 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin n → F)) := by
  subst hn; subst hk
  have hn8 := eight_le_len_of_mod_four hq
  obtain ⟨E, fField, fAlg, _, ξ, -, -, hξ⟩ :=
    exists_quadratic_primitiveRoot (F := F) (by omega) (constr2_len_dvd_card_sq_sub_one hq)
  exact ⟨constrTwoCode F hq hξ, isCyclicCode_constrTwoCode hq hξ, finrank_constrTwoCode hq hξ,
    hdH E ξ hξ, constr2_bSymbolMinDist hq hξ, constr2_isLinearBSymbolMDS hq hξ,
    constr2_isBSymbolMDS hq hξ⟩

/-- **Concrete `ZMod 3` witness (`n = 8, k = 2, d_H = 6, d_P = 8`)**. -/
theorem exists_constrTwo_mds_zmod_three :
    ∃ C : TauCeti.LinearCode (ZMod 3) (Fin 8),
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 3) C = 2 ∧
        (C : Set (Fin 8 → ZMod 3)).hammingMinDist = 6 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin 8 → ZMod 3)) = 8 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin 8 → ZMod 3)) := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  exact exists_constrTwo_mds_of_params (by rw [hcard]) (by rw [hcard]) (by rw [hcard])
    (fun _ _ _ _ hξ ↦ constr2_hammingDistance_eq_six (by rw [hcard]) hξ hcard)

local instance instFactPrimeSevenConstrTwo : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Concrete `ZMod 7` witness (`n = 24, k = 18, d_H = 4, d_P = 8`)**. -/
theorem exists_constrTwo_mds_zmod_seven :
    ∃ C : TauCeti.LinearCode (ZMod 7) (Fin 24),
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 7) C = 18 ∧
        (C : Set (Fin 24 → ZMod 7)).hammingMinDist = 4 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin 24 → ZMod 7)) = 8 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin 24 → ZMod 7)) := by
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  exact exists_constrTwo_mds_of_params (by rw [hcard]) (by rw [hcard]) (by rw [hcard])
    (fun _ _ _ _ hξ ↦ constr2_hammingDistance_eq_four (by rw [hcard]) hξ (by rw [hcard]; decide))

end Papers.arxiv_2503_20137

end
