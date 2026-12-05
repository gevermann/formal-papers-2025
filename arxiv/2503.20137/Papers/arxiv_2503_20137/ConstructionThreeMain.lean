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
public import Papers.arxiv_2503_20137.ConstructionThreeLemma16

/-!
# Section 3.3 `(3, r, 3)` Exclusion, Theorem 3 (`q > 3`), and `q = 3` Erratum Witness

Nonexistence of codewords of `(3, r, 3)` two-run block form (`constr3_no_three_three_run`,
Lemma 17), MDS symbol-pair optimality with `d_P = 9` for `3 < Fintype.card F`
(`constr3_bSymbolMinDist`, `constr3_isLinearBSymbolMDS`, `constr3_isBSymbolMDS`,
`thm_constrThree_mds`, `exists_constrThree_mds`), concrete `ZMod 5` witness
(`exists_constrThree_mds_zmod_five`), and compiling `ZMod 3` counterexample
(`constr3_card_three_bSymbolMinDist_eq_eight`, `constr3_card_three_not_isBSymbolMDS`) documenting
that `constrThreeCode` at `q = 3` (`n = 8, k = 1, d_H = 8`) has `bSymbolMinDist 2 = 8 ≠ 9` and
is not MDS in the symbol-pair metric.

## Main declarations

* `Papers.arxiv_2503_20137.constr3_no_three_three_run` (Lemma 17).
* `Papers.arxiv_2503_20137.constr3_bSymbolMinDist`,
  `Papers.arxiv_2503_20137.constr3_isLinearBSymbolMDS`,
  `Papers.arxiv_2503_20137.constr3_isBSymbolMDS`,
  `Papers.arxiv_2503_20137.thm_constrThree_mds`,
  `Papers.arxiv_2503_20137.exists_constrThree_mds`.
* `Papers.arxiv_2503_20137.exists_constrThree_mds_zmod_five`,
  `Papers.arxiv_2503_20137.constr3_card_three_bSymbolMinDist_eq_eight`,
  `Papers.arxiv_2503_20137.constr3_card_three_not_isBSymbolMDS`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.3,
  lines `1139–1307`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem 3: for `q = 3`
(`n = 8`), `constrThreeCode` is a `[8, 1, 8]` linear code whose overlapping symbol-pair weight is
bounded by the length `8`, so `TauCeti.bSymbolMinDist 2 C = 8 ≠ 9` and `C` is not MDS in the
symbol-pair metric (`constr3_card_three_bSymbolMinDist_eq_eight`,
`constr3_card_three_not_isBSymbolMDS`); Theorem 3 holds for every odd prime power `q > 3`
(`thm_constrThree_mds`, `exists_constrThree_mds`).
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

universe u

private lemma aeval_codewordToPoly_of_three_three_supp {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k : ℕ} (hk3 : 3 ≤ k) (hk2m : k + 2 < Fintype.card F + 1)
    {w : Fin (Fintype.card F + 1) → F}
    (hw : ∀ i : Fin (Fintype.card F + 1),
      w i ≠ 0 ↔ i.1 < 3 ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2)
    (x : E) :
    aeval x (TauCeti.codewordToPoly w) =
      algebraMap F E (w ⟨0, by omega⟩) + algebraMap F E (w ⟨1, by omega⟩) * x +
        algebraMap F E (w ⟨2, by omega⟩) * x ^ 2 + algebraMap F E (w ⟨k, by omega⟩) * x ^ k +
        algebraMap F E (w ⟨k + 1, by omega⟩) * x ^ (k + 1) +
        algebraMap F E (w ⟨k + 2, hk2m⟩) * x ^ (k + 2) := by
  have hrun : IsTwoRunForm 3 (k - 3) 3 w :=
    isTwoRunForm_iff.mpr ⟨by omega, fun i ↦ by rw [hw i]; omega⟩
  rw [hrun.aeval_codewordToPoly x, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : (⟨(0 : Fin 3).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨0, by omega⟩ := rfl
  have h1 : (⟨(1 : Fin 3).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨1, by omega⟩ := rfl
  have h2 : (⟨(2 : Fin 3).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨2, by omega⟩ := rfl
  have hk0' : (⟨3 + (k - 3) + (0 : Fin 3).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
  have hk1' : (⟨3 + (k - 3) + (1 : Fin 3).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hk2' : (⟨3 + (k - 3) + (2 : Fin 3).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k + 2, hk2m⟩ := Fin.ext (by dsimp; omega)
  have hp0 : 3 + (k - 3) + (0 : Fin 3).1 = k := by dsimp; omega
  have hp1 : 3 + (k - 3) + (1 : Fin 3).1 = k + 1 := by dsimp; omega
  have hp2 : 3 + (k - 3) + (2 : Fin 3).1 = k + 2 := by dsimp; omega
  rw [h0, h1, h2, hk0', hk1', hk2', hp0, hp1, hp2]
  change _ * x ^ 0 + _ * x ^ 1 + _ * x ^ 2 +
      (_ * x ^ k + _ * x ^ (k + 1) + _ * x ^ (k + 2)) = _
  ring

private lemma constr3_three_three_outer_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk3 : 3 ≤ k)
    (hk2m : k + 2 < Fintype.card F + 1)
    {u v : Fin (Fintype.card F + 1) → F} (hu : u ∈ constrThreeSubcodeOne F hq_odd hξ)
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) (hu0 : u ⟨0, by omega⟩ = 1)
    (hv0 : v ⟨0, by omega⟩ = 1)
    (hu_supp : ∀ i : Fin (Fintype.card F + 1),
      u i ≠ 0 ↔ i.1 < 3 ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2)
    (hv_supp : ∀ i : Fin (Fintype.card F + 1),
      v i ≠ 0 ↔ i.1 < 3 ∨ i.1 = k ∨ i.1 = k + 1 ∨ i.1 = k + 2)
    {ε : E} (hε : ε = 1 ∨ ε = -1)
    (hvu1 : algebraMap F E (v ⟨1, by omega⟩) = algebraMap F E (u ⟨1, by omega⟩))
    (hvu2 : algebraMap F E (v ⟨2, by omega⟩) = algebraMap F E (u ⟨2, by omega⟩))
    (hvw0 : algebraMap F E (v ⟨k, by omega⟩) = ε * algebraMap F E (u ⟨k, by omega⟩))
    (hvw1 : algebraMap F E (v ⟨k + 1, by omega⟩) = ε * algebraMap F E (u ⟨k + 1, by omega⟩))
    (hvw2 : algebraMap F E (v ⟨k + 2, hk2m⟩) = ε * algebraMap F E (u ⟨k + 2, hk2m⟩)) :
    False := by
  have h2_ne : (2 : E) ≠ 0 := constrThree_two_ne_zero_ext hq_odd
  have hξ0 := constrThree_root_ne_zero hξ
  obtain ⟨hu_1, hu_2, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeOne hq_odd hξ hu
  obtain ⟨hv_1, hv_m1, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeTwo hq_odd hξ hv
  rw [aeval_codewordToPoly_of_three_three_supp hk3 hk2m hu_supp, hu0, map_one] at hu_1 hu_2
  rw [aeval_codewordToPoly_of_three_three_supp hk3 hk2m hv_supp, hv0, map_one,
    hvu1, hvu2, hvw0, hvw1, hvw2] at hv_1 hv_m1
  simp only [one_pow, mul_one] at hu_1
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · have hk1_od : Odd (k + 1) := hk_ev.add_odd odd_one
    have hk2_ev : Even (k + 2) := hk_ev.add even_two
    have hod2 : (2 : E) * ξ * (algebraMap F E (u ⟨1, by omega⟩) +
        ε * algebraMap F E (u ⟨k + 1, by omega⟩) * ξ ^ k) = 0 := by
      rw [hk_ev.neg_pow, hk1_od.neg_pow, hk2_ev.neg_pow] at hv_m1
      linear_combination hv_1 - hv_m1
    have hod := (mul_eq_zero.mp hod2).resolve_left (mul_ne_zero h2_ne hξ0)
    obtain ⟨εF, hεF_eq⟩ : ∃ εF : F, algebraMap F E εF = ε := by
      rcases hε with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨-1, by rw [map_neg, map_one]⟩
    have hlin : algebraMap F E (u ⟨1, by omega⟩) +
        algebraMap F E (εF * u ⟨k + 1, by omega⟩) * ξ ^ k = 0 := by
      simpa only [map_mul, hεF_eq, mul_assoc] using hod
    have hk_nfix : (ξ ^ k) ^ Fintype.card F ≠ ξ ^ k :=
      constrThree_root_pow_even_pow_card_ne_self hξ hk_ev (by omega) (by omega)
    have hu1_0 := (eq_zero_of_add_mul_eq_zero_of_pow_card_ne hk_nfix hlin).1
    exact ((hu_supp ⟨1, by omega⟩).mpr (Or.inl (by dsimp only; omega))) hu1_0
  · have hk_sub_ev : Even (k - 1) := by obtain ⟨t, ht⟩ := hk_od; exact ⟨t, by omega⟩
    have hk1_ev : Even (k + 1) := hk_od.add_odd odd_one
    have hk2_od : Odd (k + 2) := hk_od.add_even even_two
    let Z : E := ξ ^ (k - 1)
    have hxk : ξ ^ k = Z * ξ := by dsimp only [Z]; rw [← pow_succ]; congr 1; omega
    have hxk1 : ξ ^ (k + 1) = Z * ξ ^ 2 := by dsimp only [Z]; rw [← pow_add]; congr 1; omega
    have hxk2 : ξ ^ (k + 2) = Z * ξ ^ 3 := by dsimp only [Z]; rw [← pow_add]; congr 1; omega
    have hx2k : (ξ ^ 2) ^ k = Z ^ 2 * ξ ^ 2 := by
      dsimp only [Z]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hx2k1 : (ξ ^ 2) ^ (k + 1) = Z ^ 2 * ξ ^ 4 := by
      dsimp only [Z]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hx2k2 : (ξ ^ 2) ^ (k + 2) = Z ^ 2 * ξ ^ 6 := by
      dsimp only [Z]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hev2 : (2 : E) * (1 + algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k + 1, by omega⟩) * (Z * ξ ^ 2)) = 0 := by
      rw [hk_od.neg_pow, hk1_ev.neg_pow, hk2_od.neg_pow] at hv_m1
      rw [hxk1] at hv_1 hv_m1
      linear_combination hv_1 + hv_m1
    have hod2 : (2 : E) * ξ * (algebraMap F E (u ⟨1, by omega⟩) +
        ε * algebraMap F E (u ⟨k, by omega⟩) * Z +
        ε * algebraMap F E (u ⟨k + 2, hk2m⟩) * (Z * ξ ^ 2)) = 0 := by
      rw [hk_od.neg_pow, hk1_ev.neg_pow, hk2_od.neg_pow] at hv_m1
      rw [hxk, hxk2] at hv_1 hv_m1
      linear_combination hv_1 - hv_m1
    have L2 : 1 + algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k + 1, by omega⟩) * Z * ξ ^ 2 = 0 := by
      linear_combination (mul_eq_zero.mp hev2).resolve_left h2_ne
    have L3 : algebraMap F E (u ⟨1, by omega⟩) +
        ε * algebraMap F E (u ⟨k, by omega⟩) * Z +
        ε * algebraMap F E (u ⟨k + 2, hk2m⟩) * Z * ξ ^ 2 = 0 := by
      linear_combination (mul_eq_zero.mp hod2).resolve_left (mul_ne_zero h2_ne hξ0)
    have L4 : 1 + algebraMap F E (u ⟨1, by omega⟩) * ξ ^ 2 +
        algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 4 +
        algebraMap F E (u ⟨k, by omega⟩) * Z ^ 2 * ξ ^ 2 +
        algebraMap F E (u ⟨k + 1, by omega⟩) * Z ^ 2 * ξ ^ 4 +
        algebraMap F E (u ⟨k + 2, hk2m⟩) * Z ^ 2 * ξ ^ 6 = 0 := by
      rw [show (ξ ^ 2) ^ 2 = ξ ^ 4 by ring, hx2k, hx2k1, hx2k2] at hu_2
      linear_combination hu_2
    let U₁ : E := algebraMap F E (u ⟨1, by omega⟩)
    let U₂ : E := algebraMap F E (u ⟨2, by omega⟩)
    let W₀ : E := algebraMap F E (u ⟨k, by omega⟩)
    let W₁ : E := algebraMap F E (u ⟨k + 1, by omega⟩)
    let W₂ : E := algebraMap F E (u ⟨k + 2, hk2m⟩)
    have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    have hW₀_fac : (ξ ^ 2 - 1) * (ε * (Z * ξ ^ 2 - ε) - W₀ * Z * ξ ^ 2 * (Z - ε)) = 0 := by
      let A1 : E := ε * Z * ξ ^ 4
      let A2 : E := -ξ ^ 2 * (ε * Z + 1)
      let A3 : E := -ξ ^ 2 * (ε * Z * ξ ^ 2 + 1)
      have hcomb : A1 * (1 + U₁ + U₂ + W₀ + W₁ + W₂) +
          A2 * (1 + U₂ * ξ ^ 2 + ε * W₁ * Z * ξ ^ 2) +
          A3 * (U₁ + ε * W₀ * Z + ε * W₂ * Z * ξ ^ 2) +
          (1 + U₁ * ξ ^ 2 + U₂ * ξ ^ 4 + W₀ * Z ^ 2 * ξ ^ 2 + W₁ * Z ^ 2 * ξ ^ 4 +
            W₂ * Z ^ 2 * ξ ^ 6) = 0 := by
        rw [hu_1, L2, L3, L4]; ring
      rw [← hcomb]; dsimp only [A1, A2, A3]
      linear_combination (1 - ξ ^ 2 + W₀ * Z ^ 2 * ξ ^ 4 + W₁ * Z ^ 2 * ξ ^ 4 +
        W₂ * Z ^ 2 * ξ ^ 6) * hε_sq
    have hξ2_ne : ξ ^ 2 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
    have hW₀ : W₀ * Z * ξ ^ 2 * (Z - ε) = ε * (Z * ξ ^ 2 - ε) := by
      linear_combination -(mul_eq_zero.mp hW₀_fac).resolve_left hξ2_ne
    have hW₀q : W₀ ^ Fintype.card F = W₀ := algebraMap_pow_card (u ⟨k, by omega⟩)
    have hZq : Z ^ Fintype.card F = Z⁻¹ := constrThree_root_pow_even_pow_card hξ hk_sub_ev
    have hξ2q : (ξ ^ 2) ^ Fintype.card F = (ξ ^ 2)⁻¹ :=
      constrThree_root_pow_even_pow_card hξ even_two
    have hεq : ε ^ Fintype.card F = ε := by
      rcases hε with rfl | rfl; exacts [one_pow _, hq_odd.neg_one_pow]
    have hq_eq : W₀ * Z⁻¹ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε) = ε * (Z⁻¹ * (ξ ^ 2)⁻¹ - ε) := by
      have hpow := congrArg (· ^ Fintype.card F) hW₀
      simpa only [mul_pow, sub_pow_card, hW₀q, hZq, hξ2q, hεq] using hpow
    have hiZ : Z⁻¹ * Z = 1 := inv_mul_cancel₀ (pow_ne_zero _ hξ0)
    have hi2 : (ξ ^ 2)⁻¹ * ξ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hξ0)
    have hcleared : W₀ * (Z - ε) = ε * Z * (Z * ξ ^ 2 - ε) := by
      have hmul := congrArg (· * (-ε * Z ^ 2 * ξ ^ 2)) hq_eq
      have hL : W₀ * Z⁻¹ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε) * (-ε * Z ^ 2 * ξ ^ 2) = W₀ * (Z - ε) := by
        calc W₀ * Z⁻¹ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε) * (-ε * Z ^ 2 * ξ ^ 2)
            = W₀ * ((ξ ^ 2)⁻¹ * ξ ^ 2) * (-ε * (Z⁻¹ * Z) ^ 2 + ε ^ 2 * (Z⁻¹ * Z) * Z) := by ring
          _ = W₀ * 1 * (-ε * 1 ^ 2 + 1 * 1 * Z) := by rw [hi2, hiZ, hε_sq]
          _ = W₀ * (Z - ε) := by ring
      have hR : ε * (Z⁻¹ * (ξ ^ 2)⁻¹ - ε) * (-ε * Z ^ 2 * ξ ^ 2) =
          ε * Z * (Z * ξ ^ 2 - ε) := by
        calc ε * (Z⁻¹ * (ξ ^ 2)⁻¹ - ε) * (-ε * Z ^ 2 * ξ ^ 2)
            = Z * (-ε ^ 2 * (Z⁻¹ * Z) * ((ξ ^ 2)⁻¹ * ξ ^ 2) + ε ^ 3 * Z * ξ ^ 2) := by ring
          _ = Z * (-1 * 1 * 1 + ε * Z * ξ ^ 2) := by
              rw [hiZ, hi2, hε_sq, show ε ^ 3 = ε ^ 2 * ε by ring, hε_sq, one_mul]
          _ = ε * Z * (Z * ξ ^ 2 - ε) := by
              linear_combination Z * hε_sq
      rw [hL, hR] at hmul; exact hmul
    have hfin : (Z * ξ ^ 2 - ε) * (Z ^ 2 * ξ ^ 2 - 1) = 0 := by
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
      have hlin : ε * ((Z * ξ ^ 2 - ε) * (Z ^ 2 * ξ ^ 2 - 1)) = 0 := by
        linear_combination hW₀ - Z * ξ ^ 2 * hcleared
      exact (mul_eq_zero.mp hlin).resolve_left hε_ne
    have hZx2_ne : Z * ξ ^ 2 - ε ≠ 0 := by
      rw [← hxk1]
      rcases hε with rfl | rfl
      · exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
      · simpa only [sub_neg_eq_add] using
          constrThree_root_pow_add_one_ne_zero hξ (by omega) (by omega)
    have hZ2x2_ne : Z ^ 2 * ξ ^ 2 - 1 ≠ 0 := by
      rw [show Z ^ 2 * ξ ^ 2 = ξ ^ (2 * k) by
        dsimp only [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega]
      exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
    exact hZ2x2_ne ((mul_eq_zero.mp hfin).resolve_left hZx2_ne)

/-- **Lemma 17**: `constrThreeCode` contains no codeword of `(3, r, 3)` two-run
form for any `1 ≤ r ≤ 2 * Fintype.card F + 2 - 7`. -/
theorem constr3_no_three_three_run {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ 2 * Fintype.card F + 2 - 7) {c : Fin (2 * Fintype.card F + 2) → F}
    (hc : c ∈ constrThreeCode F hq_odd hξ) : ¬ IsTwoRunForm 3 r 3 c := fun hrun ↦ by
  classical
  rcases eq_or_lt_of_le (three_le_card_of_odd_card hq_odd) with hq3 | hq3
  · have hd := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc (hrun.ne_zero (by omega))
    rw [constr3_hammingDistance_eq_eight hq_odd hq3.symm hξ, hrun.hammingNorm_eq] at hd; omega
  · have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq_odd
    have hc0 : c ⟨0, by omega⟩ ≠ 0 :=
      (hrun.ne_zero_iff ⟨0, by omega⟩).mpr (Or.inl (by dsimp only; omega))
    let c' : Fin (2 * Fintype.card F + 2) → F := ((2 : F) * (c ⟨0, by omega⟩)⁻¹) • c
    have hc' : c' ∈ constrThreeCode F hq_odd hξ := Submodule.smul_mem _ _ hc
    have hrun' : IsTwoRunForm 3 r 3 c' :=
      hrun.smul_of_ne_zero (mul_ne_zero h2 (inv_ne_zero hc0))
    have hc'0 : c' ⟨0, by omega⟩ = 2 := by
      dsimp only [c', Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    let m : ℕ := Fintype.card F + 1
    let ℓ : ℕ := 3 + r
    have hc'_mk : ∀ (s : ℕ) (hs : s < 2 * Fintype.card F + 2),
        c' ⟨s, hs⟩ ≠ 0 ↔ s < 3 ∨ s = ℓ ∨ s = ℓ + 1 ∨ s = ℓ + 2 := fun s hs ↦ by
      rw [hrun'.ne_zero_iff]; dsimp [ℓ]; omega
    obtain ⟨u, hu, v, hv, hleft, hright⟩ :=
      (mem_constrThreeCode_iff_exists_subcodes hq_odd hξ).mp hc'
    rcases (by dsimp [m, ℓ]; omega :
        (4 ≤ ℓ ∧ ℓ ≤ m - 3) ∨ ℓ = m - 2 ∨ ℓ = m - 1 ∨ ℓ = m ∨ ℓ = m + 1 ∨ ℓ = m + 2 ∨
          (m + 3 ≤ ℓ ∧ ℓ ≤ 2 * m - 4)) with
      ⟨hℓ4, hℓm3⟩ | hℓm2 | hℓm1 | hℓm | hℓm1' | hℓm2' | ⟨hm3ℓ, hℓ2m⟩
    · have hc'_r0 : ∀ j : Fin m, c' ⟨m + j.1, by omega⟩ = 0 := fun j ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have huv_eq : ∀ j : Fin m, (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        rw [hc'_r0 j, add_zero] at hu2; rw [hc'_r0 j, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have hvu : v = u := funext fun j ↦ (huv_eq j).2
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2 (by rw [(huv_eq ⟨0, by omega⟩).1, hc'0, mul_one])
      have hu_supp : ∀ j : Fin m,
          u j ≠ 0 ↔ j.1 < 3 ∨ j.1 = ℓ ∨ j.1 = ℓ + 1 ∨ j.1 = ℓ + 2 := fun j ↦ by
        rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_eq j).1, hc'_mk]
      exact constr3_three_three_outer_false hq_odd hq5 hξ (k := ℓ) (by omega) (by omega)
        hu (hvu ▸ hv) hu0 hu0 hu_supp hu_supp (ε := 1) (Or.inl rfl)
        rfl rfl (by simp) (by simp) (by simp)
    · let w := (TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ) ^ 2) v
      have hw : w ∈ constrThreeSubcodeTwo F hq_odd hξ :=
        negacyclicShift_pow_mem_constrThreeSubcodeTwo hq_odd hξ hv 2
      have hw_supp : ∀ i : Fin m, 5 ≤ i.1 → w i = 0 := fun i hi5 ↦ by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi2
        · omega
        · have hcl : c' ⟨i.1 - 2, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          have hcr : c' ⟨m + (i.1 - 2), by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          have hv2 := (plotkin_two_mul_uv hleft hright ⟨i.1 - 2, by omega⟩).2
          dsimp only at hv2; rw [hcl, hcr, sub_zero] at hv2
          exact (mul_eq_zero.mp hv2).resolve_left h2
      have hw3 := (coord_one_and_three_eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_five
        hq_odd hξ hw hw_supp).2
      have hw3_eq : (2 : F) * w ⟨3, by omega⟩ = c' ⟨1, by omega⟩ := by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi2
        · simp at hi2
        · have hv2 := (plotkin_two_mul_uv hleft hright ⟨1, by omega⟩).2
          have hcr : c' ⟨m + 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          dsimp only at hv2 ⊢; rw [hcr, sub_zero] at hv2; exact hv2
      have hc1 : c' ⟨1, by omega⟩ ≠ 0 := (hc'_mk 1 (by omega)).mpr (Or.inl (by omega))
      rw [hw3, mul_zero] at hw3_eq
      exact hc1 hw3_eq.symm
    · let w := (TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ) ^ 1) v
      have hw : w ∈ constrThreeSubcodeTwo F hq_odd hξ :=
        negacyclicShift_pow_mem_constrThreeSubcodeTwo hq_odd hξ hv 1
      have hw_supp : ∀ i : Fin m, 4 ≤ i.1 → w i = 0 := fun i hi4 ↦ by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi1
        · omega
        · have hcl : c' ⟨i.1 - 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          have hcr : c' ⟨m + (i.1 - 1), by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          have hv2 := (plotkin_two_mul_uv hleft hright ⟨i.1 - 1, by omega⟩).2
          dsimp only at hv2; rw [hcl, hcr, sub_zero] at hv2
          exact (mul_eq_zero.mp hv2).resolve_left h2
      have hw0 := eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_four hq_odd hξ hw hw_supp
      have hw3_eq : (2 : F) * w ⟨3, by omega⟩ = c' ⟨2, by omega⟩ := by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi1
        · simp at hi1
        · have hv2 := (plotkin_two_mul_uv hleft hright ⟨2, by omega⟩).2
          have hcr : c' ⟨m + 2, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          dsimp only at hv2 ⊢; rw [hcr, sub_zero] at hv2; exact hv2
      have hc2 : c' ⟨2, by omega⟩ ≠ 0 := (hc'_mk 2 (by omega)).mpr (Or.inl (by omega))
      rw [hw0, Pi.zero_apply, mul_zero] at hw3_eq
      exact hc2 hw3_eq.symm
    · have hu_supp : ∀ j : Fin m, 3 ≤ j.1 → u j = 0 := fun j hj3 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hu2 := (plotkin_two_mul_uv hleft hright j).1
        rw [hcj1, hcj2, add_zero] at hu2
        exact (mul_eq_zero.mp hu2).resolve_left h2
      have hv_supp : ∀ j : Fin m, 4 ≤ j.1 → v j = 0 := fun j hj4 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright j).2
        rw [hcj1, hcj2, sub_zero] at hv2
        exact (mul_eq_zero.mp hv2).resolve_left h2
      have hu0 := eq_zero_of_mem_constrThreeSubcodeOne_of_support_lt_three hq_odd hξ hu hu_supp
      have hv0 := eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_four hq_odd hξ hv hv_supp
      have hc0' : c' ⟨0, by omega⟩ = 0 := by
        rw [hleft ⟨0, by omega⟩, hu0, hv0]; simp
      exact two_ne_zero_of_odd_card hq_odd (hc'0.symm.trans hc0')
    · have hv_supp : ∀ j : Fin m, 4 ≤ j.1 → v j = 0 := fun j hj4 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright j).2
        rw [hcj1, hcj2, sub_zero] at hv2
        exact (mul_eq_zero.mp hv2).resolve_left h2
      have hv0 := eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_four hq_odd hξ hv hv_supp
      have hcm0 : c' ⟨m + 0, by omega⟩ = 0 := not_not.mp fun hne ↦ by
        have := (hc'_mk _ _).mp hne; omega
      have hv2 := (plotkin_two_mul_uv hleft hright ⟨0, by omega⟩).2
      dsimp only at hv2; rw [hv0, Pi.zero_apply, mul_zero, hcm0, sub_zero, hc'0] at hv2
      exact two_ne_zero_of_odd_card hq_odd hv2.symm
    · have hv_supp : ∀ j : Fin m, 5 ≤ j.1 → v j = 0 := fun j hj5 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright j).2
        rw [hcj1, hcj2, sub_zero] at hv2
        exact (mul_eq_zero.mp hv2).resolve_left h2
      have hv1 := (coord_one_and_three_eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_five
        hq_odd hξ hv hv_supp).1
      have hc1 : c' ⟨1, by omega⟩ ≠ 0 := (hc'_mk 1 (by omega)).mpr (Or.inl (by omega))
      have hcm1 : c' ⟨m + 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
        have := (hc'_mk _ _).mp hne; omega
      have hv2 := (plotkin_two_mul_uv hleft hright ⟨1, by omega⟩).2
      dsimp only at hv2; rw [hv1, mul_zero, hcm1, sub_zero] at hv2; exact hc1 hv2.symm
    · let k : ℕ := ℓ - m
      have hk3 : 3 ≤ k := by dsimp [k]; omega
      have hk2m : k + 2 < m := by dsimp [k, m]; omega
      have hc'_l3 : ∀ j : Fin m, 3 ≤ j.1 → c' ⟨j.1, by omega⟩ = 0 := fun j hj3 ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have hc'_r_ne :
          ∀ j : Fin m, j.1 ≠ k → j.1 ≠ k + 1 → j.1 ≠ k + 2 → c' ⟨m + j.1, by omega⟩ = 0 :=
        fun j hjk hjk1 hjk2 ↦ not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; dsimp [k] at hjk hjk1 hjk2; omega
      have huv_lt3 : ∀ j : Fin m, j.1 < 3 →
          (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j hj3 ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        have hr0 := hc'_r_ne j (by omega) (by omega) (by omega)
        rw [hr0, add_zero] at hu2; rw [hr0, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have huv_k0 : (2 : F) * u ⟨k, by omega⟩ = c' ⟨m + k, by omega⟩ ∧
          v ⟨k, by omega⟩ = -u ⟨k, by omega⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k, by omega⟩
        dsimp only at hu2 hv2
        rw [hc'_l3 ⟨k, by omega⟩ hk3, zero_add] at hu2
        rw [hc'_l3 ⟨k, by omega⟩ hk3, zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have huv_k1 : (2 : F) * u ⟨k + 1, by omega⟩ = c' ⟨m + (k + 1), by omega⟩ ∧
          v ⟨k + 1, by omega⟩ = -u ⟨k + 1, by omega⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k + 1, by omega⟩
        dsimp only at hu2 hv2
        rw [hc'_l3 ⟨k + 1, by omega⟩ (show 3 ≤ (⟨k + 1, by omega⟩ : Fin m).1 from by dsimp; omega),
          zero_add] at hu2
        rw [hc'_l3 ⟨k + 1, by omega⟩ (show 3 ≤ (⟨k + 1, by omega⟩ : Fin m).1 from by dsimp; omega),
          zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have huv_k2 : (2 : F) * u ⟨k + 2, hk2m⟩ = c' ⟨m + (k + 2), by omega⟩ ∧
          v ⟨k + 2, hk2m⟩ = -u ⟨k + 2, hk2m⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k + 2, hk2m⟩
        dsimp only at hu2 hv2
        rw [hc'_l3 ⟨k + 2, hk2m⟩ (show 3 ≤ (⟨k + 2, hk2m⟩ : Fin m).1 from by dsimp; omega),
          zero_add] at hu2
        rw [hc'_l3 ⟨k + 2, hk2m⟩ (show 3 ≤ (⟨k + 2, hk2m⟩ : Fin m).1 from by dsimp; omega),
          zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have hu_supp : ∀ j : Fin m,
          u j ≠ 0 ↔ j.1 < 3 ∨ j.1 = k ∨ j.1 = k + 1 ∨ j.1 = k + 2 := fun j ↦ by
        rcases lt_or_ge j.1 3 with hj3 | hj3
        · rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_lt3 j hj3).1, hc'_mk]
          exact ⟨fun _ ↦ Or.inl hj3, fun _ ↦ Or.inl hj3⟩
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k0.1, hc'_mk]
            dsimp [k]; omega
          · rcases eq_or_ne j.1 (k + 1) with hjk1 | hjk1
            · have hfin : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
              rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k1.1, hc'_mk]
              dsimp [k]; omega
            · rcases eq_or_ne j.1 (k + 2) with hjk2 | hjk2
              · have hfin : j = ⟨k + 2, hk2m⟩ := Fin.ext hjk2
                rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k2.1, hc'_mk]
                dsimp [k]; omega
              · obtain ⟨hu2, -⟩ := plotkin_two_mul_uv hleft hright j
                rw [hc'_l3 j hj3, hc'_r_ne j hjk hjk1 hjk2, add_zero] at hu2
                simp [(mul_eq_zero.mp hu2).resolve_left h2, show ¬ j.1 < 3 by omega,
                  hjk, hjk1, hjk2]
      have hv_supp : ∀ j : Fin m,
          v j ≠ 0 ↔ j.1 < 3 ∨ j.1 = k ∨ j.1 = k + 1 ∨ j.1 = k + 2 := fun j ↦ by
        rcases lt_or_ge j.1 3 with hj3 | hj3
        · rw [(huv_lt3 j hj3).2, hu_supp]
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hfin, huv_k0.2, neg_ne_zero, hu_supp]
          · rcases eq_or_ne j.1 (k + 1) with hjk1 | hjk1
            · have hfin : j = ⟨k + 1, by omega⟩ := Fin.ext hjk1
              rw [hfin, huv_k1.2, neg_ne_zero, hu_supp]
            · rcases eq_or_ne j.1 (k + 2) with hjk2 | hjk2
              · have hfin : j = ⟨k + 2, hk2m⟩ := Fin.ext hjk2
                rw [hfin, huv_k2.2, neg_ne_zero, hu_supp]
              · obtain ⟨-, hv2⟩ := plotkin_two_mul_uv hleft hright j
                rw [hc'_l3 j hj3, hc'_r_ne j hjk hjk1 hjk2, sub_zero] at hv2
                simp [(mul_eq_zero.mp hv2).resolve_left h2, show ¬ j.1 < 3 by omega,
                  hjk, hjk1, hjk2]
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2
          (by rw [(huv_lt3 ⟨0, by omega⟩ (by dsimp only; omega)).1, hc'0, mul_one])
      have hv0 : v ⟨0, by omega⟩ = 1 := by
        rw [(huv_lt3 ⟨0, by omega⟩ (by dsimp only; omega)).2, hu0]
      exact constr3_three_three_outer_false hq_odd hq5 hξ hk3 hk2m hu hv hu0 hv0 hu_supp hv_supp
        (ε := -1) (Or.inr rfl)
        (by rw [(huv_lt3 ⟨1, by omega⟩ (by dsimp only; omega)).2])
        (by rw [(huv_lt3 ⟨2, by omega⟩ (by dsimp only; omega)).2])
        (by rw [huv_k0.2, map_neg]; ring)
        (by rw [huv_k1.2, map_neg]; ring)
        (by rw [huv_k2.2, map_neg]; ring)

/-! ### Theorem 3 (`3 < q`), concrete `ZMod 5` witness, and `q = 3` erratum counterexample -/

private lemma cyclicShiftEquiv_pow_mem_of_isCyclicCode_local {F : Type*} [Semiring F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hcyc : TauCeti.IsCyclicCode C) (k : ℕ) {v : Fin n → F}
    (hv : v ∈ C) : ((TauCeti.cyclicShiftEquiv F n) ^ k) v ∈ C := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [pow_succ']; exact hcyc _ ih

/-- When `3 < Fintype.card F` (`Odd (Fintype.card F)`), `constrThreeCode` has exact minimum
symbol-pair distance `9`. -/
theorem constr3_bSymbolMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    TauCeti.bSymbolMinDist 2 (constrThreeCode F hq_odd hξ :
      Set (Fin (2 * Fintype.card F + 2) → F)) = 9 := by
  let S : Set (Fin (2 * Fintype.card F + 2) → F) := constrThreeCode F hq_odd hξ
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  have hne_bot := constrThreeCode_ne_bot hq_odd hξ
  have hcyc := isCyclicCode_constrThreeCode hq_odd hξ
  have hconsta := TauCeti.isConstacyclicCode_one_iff_isCyclicCode.mpr hcyc
  have hsing := singleton_type_bound_finrank (by omega : 2 ≤ 2 * Fintype.card F + 2) hne_bot
  rw [finrank_constrThreeCode hq_odd hξ] at hsing
  have hle9 : TauCeti.bSymbolMinDist 2 S ≤ 9 := by dsimp [S]; omega
  have hdH := constr3_hammingDistance_eq_six hq_odd hq3 hξ
  have hnmds : ¬ TauCeti.IsMDS (constrThreeCode F hq_odd hξ) := by
    rw [TauCeti.isMDS_iff_of_ne_bot hne_bot, finrank_constrThreeCode, hdH, Fintype.card_fin]
    omega
  have hge8 := (lem_chen2017 hconsta hne_bot (by omega)).mpr hnmds
  rw [hdH] at hge8
  by_contra hne9
  have heq8 : TauCeti.bSymbolMinDist 2 S = 8 := by dsimp [S] at hle9 hne9 ⊢; omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := TauCeti.exists_bSymbolDist_eq_bSymbolMinDist
    ⟨0, (constrThreeCode F hq_odd hξ).zero_mem, z, hz, hz0.symm⟩
  have hc_mem : x - y ∈ constrThreeCode F hq_odd hξ := (constrThreeCode F hq_odd hξ).sub_mem hx hy
  have hc_hw : 6 ≤ hammingNorm (x - y) := by
    have hle := Set.hammingMinDist_le_hammingNorm
      (C := (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)))
      (constrThreeCode F hq_odd hξ).zero_mem hc_mem (sub_ne_zero.mpr hxy)
    rw [hdH] at hle
    exact hle
  have hc_pw : TauCeti.bSymbolWeight 2 (x - y) = 8 := by
    rw [← TauCeti.bSymbolDist_eq_bSymbolWeight_sub, hdist, heq8]
  obtain ⟨k, hcases⟩ := pairWeight_eq_eight_shift_cases (by omega) hc_hw hc_pw
  have hc'_mem := cyclicShiftEquiv_pow_mem_of_isCyclicCode_local hcyc k hc_mem
  rcases hcases with h1 | ⟨r, hr1, hr2, h51⟩ | ⟨r, hr1, hr2, h42⟩ | ⟨r, hr1, hr2, h33⟩
  · exact not_isOneRunForm_of_mem_cyclicCodeOfGenPoly (by omega)
      (by rw [natDegree_constrThreeGenPoly hq_odd hξ])
      (by rw [← constrThreeCode_def hq_odd hξ]; exact hc'_mem) h1
  · exact constr3_no_five_one_run hq_odd hξ hr1 hr2 hc'_mem h51
  · exact constr3_no_four_two_run hq_odd hξ hr1 hr2 hc'_mem h42
  · exact constr3_no_three_three_run hq_odd hξ hr1 hr2 hc'_mem h33

/-- When `3 < Fintype.card F` (`Odd (Fintype.card F)`), `constrThreeCode` is a linear MDS
symbol-pair (`b = 2`) code. -/
theorem constr3_isLinearBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    InformationTheory.IsBSymbolMDS 2 (constrThreeCode F hq_odd hξ) := by
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  rw [InformationTheory.isBSymbolMDS_iff_of_ne_bot (constrThreeCode_ne_bot hq_odd hξ),
    finrank_constrThreeCode, constr3_bSymbolMinDist hq_odd hq3 hξ]
  omega

/-- When `3 < Fintype.card F` (`Odd (Fintype.card F)`), `constrThreeCode` is an MDS symbol-pair
(`b = 2`) code. -/
theorem constr3_isBSymbolMDS {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    IsNonlinearBSymbolMDS 2
      (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) := by
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  exact (isBSymbolMDS_two_iff_isNonlinearBSymbolMDS (by omega) _).mp
    (constr3_isLinearBSymbolMDS hq_odd hq3 hξ)

/-- **Theorem 3** (`\label{Thm:theorem3}`, repaired for `3 < Fintype.card F`): for every finite
field `F` of odd cardinality `q > 3` and primitive `(2q + 2)`-th root of unity `ξ` in an extension
field `E`, `constrThreeCode F hq_odd hξ` is a linear and nonlinear `(2q + 2, d_P = 9)_q` MDS
symbol-pair code. -/
theorem thm_constrThree_mds {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    IsNonlinearBSymbolMDS 2
        (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) ∧
      InformationTheory.IsBSymbolMDS 2 (constrThreeCode F hq_odd hξ) ∧
      TauCeti.bSymbolMinDist 2
        (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) = 9 :=
  ⟨constr3_isBSymbolMDS hq_odd hq3 hξ, constr3_isLinearBSymbolMDS hq_odd hq3 hξ,
    constr3_bSymbolMinDist hq_odd hq3 hξ⟩

/-- **Unconditional existence for Construction Three (`3 < Fintype.card F`)**: over every finite
field `F` of odd cardinality `q > 3`, there exists a cyclic linear code of length `2q + 2`,
dimension `2q - 5`, minimum Hamming distance `6`, and minimum symbol-pair distance `9` that is
both a linear and nonlinear MDS symbol-pair code. -/
theorem exists_constrThree_mds (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) :
    ∃ C : TauCeti.LinearCode F (Fin (2 * Fintype.card F + 2)),
      TauCeti.IsCyclicCode C ∧ Module.finrank F C = 2 * Fintype.card F - 5 ∧
        (C : Set (Fin (2 * Fintype.card F + 2) → F)).hammingMinDist = 6 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin (2 * Fintype.card F + 2) → F)) = 9 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin (2 * Fintype.card F + 2) → F)) := by
  have hq5 := five_le_card_of_odd_of_three_lt hq_odd hq3
  obtain ⟨E, fField, fAlg, _, ξ, -, -, hξ⟩ :=
    exists_quadratic_primitiveRoot (F := F) (by omega)
      (two_mul_card_add_two_dvd_card_sq_sub_one hq_odd)
  exact ⟨constrThreeCode F hq_odd hξ, isCyclicCode_constrThreeCode hq_odd hξ,
    finrank_constrThreeCode hq_odd hξ, constr3_hammingDistance_eq_six hq_odd hq3 hξ,
    constr3_bSymbolMinDist hq_odd hq3 hξ, constr3_isLinearBSymbolMDS hq_odd hq3 hξ,
    constr3_isBSymbolMDS hq_odd hq3 hξ⟩

private lemma exists_constrThree_mds_of_params {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hq_odd : Odd (Fintype.card F)) (hq3 : 3 < Fintype.card F) {n k : ℕ}
    (hn : 2 * Fintype.card F + 2 = n) (hk : 2 * Fintype.card F - 5 = k) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      TauCeti.IsCyclicCode C ∧ Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = 6 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin n → F)) = 9 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin n → F)) := by
  subst hn; subst hk
  exact exists_constrThree_mds F hq_odd hq3

local instance instFactPrimeFiveConstrThree : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete `ZMod 5` witness (`n = 12, k = 5, d_H = 6, d_P = 9`)**. -/
theorem exists_constrThree_mds_zmod_five :
    ∃ C : TauCeti.LinearCode (ZMod 5) (Fin 12),
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 5) C = 5 ∧
        (C : Set (Fin 12 → ZMod 5)).hammingMinDist = 6 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin 12 → ZMod 5)) = 9 ∧
        InformationTheory.IsBSymbolMDS 2 C ∧
        IsNonlinearBSymbolMDS 2 (C : Set (Fin 12 → ZMod 5)) := by
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  exact exists_constrThree_mds_of_params (by rw [hcard]; decide) (by rw [hcard]; omega)
    (by rw [hcard]) (by rw [hcard])

/-- **Theorem 3 `q = 3` counterexample (minimum pair distance)**: for any
finite field `F` with `Fintype.card F = 3` and primitive `8`-th root of unity `ξ : E`,
`constrThreeCode F hq_odd hξ` is a cyclic `[8, 1, 8]` linear code whose minimum symbol-pair
distance equals `8` (and not `9`, since `bSymbolMinDist 2 C ≤ 8` for every length-`8` code). -/
theorem constr3_card_three_bSymbolMinDist_eq_eight {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F))
    (hq3 : Fintype.card F = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    Module.finrank F (constrThreeCode F hq_odd hξ) = 1 ∧
      (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)).hammingMinDist = 8 ∧
      TauCeti.bSymbolMinDist 2
        (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) = 8 := by
  have hdim : Module.finrank F (constrThreeCode F hq_odd hξ) = 1 := by
    rw [finrank_constrThreeCode, hq3]
  have hdH := constr3_hammingDistance_eq_eight hq_odd hq3 hξ
  have hle8 : TauCeti.bSymbolMinDist 2
      (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) ≤ 8 := by
    simpa only [hq3] using
      TauCeti.bSymbolMinDist_le_card 2
        (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F))
  have hge8 : 8 ≤ TauCeti.bSymbolMinDist 2
      (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) := by
    have hnt : (constrThreeCode F hq_odd hξ :
        Set (Fin (2 * Fintype.card F + 2) → F)).Nontrivial := by
      obtain ⟨z, hz, hz0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (constrThreeCode_ne_bot hq_odd hξ)
      exact ⟨0, (constrThreeCode F hq_odd hξ).zero_mem, z, hz, hz0.symm⟩
    rw [TauCeti.le_bSymbolMinDist_iff hnt]
    intro x hx y hy hxy
    rw [TauCeti.bSymbolDist_eq_bSymbolWeight_sub]
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hhw : 8 ≤ hammingNorm (x - y) := by
      have hle := Set.hammingMinDist_le_hammingNorm (constrThreeCode F hq_odd hξ).zero_mem
        ((constrThreeCode F hq_odd hξ).sub_mem hx hy) hsub_ne
      omega
    have hle_n : hammingNorm (x - y) ≤ 2 * Fintype.card F + 2 := by
      simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := x - y)
    have hfull : hammingNorm (x - y) = 2 * Fintype.card F + 2 := by omega
    rw [bSymbolWeight_two_eq_of_sub_lt_hammingNorm (by omega) (by omega)]
    omega
  exact ⟨hdim, hdH, le_antisymm hle8 hge8⟩

/-- **Theorem 3 `q = 3` counterexample (not MDS in symbol-pair metric)**:
when `Fintype.card F = 3`, `constrThreeCode` has `dim + d_P = 1 + 8 = 9 ≠ 10 = n + 2`, so it is
neither linear nor nonlinear MDS in the symbol-pair metric. -/
theorem constr3_card_three_not_isBSymbolMDS {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F))
    (hq3 : Fintype.card F = 3) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) :
    ¬ InformationTheory.IsBSymbolMDS 2 (constrThreeCode F hq_odd hξ) ∧
      ¬ IsNonlinearBSymbolMDS 2
        (constrThreeCode F hq_odd hξ : Set (Fin (2 * Fintype.card F + 2) → F)) := by
  obtain ⟨hdim, -, hdP⟩ := constr3_card_three_bSymbolMinDist_eq_eight hq_odd hq3 hξ
  have hnlin : ¬ InformationTheory.IsBSymbolMDS 2 (constrThreeCode F hq_odd hξ) := by
    intro hmds
    rw [InformationTheory.isBSymbolMDS_def] at hmds
    omega
  refine ⟨hnlin, fun hmds ↦ hnlin ((isBSymbolMDS_two_iff_isNonlinearBSymbolMDS
    (by omega) _).mpr hmds)⟩

local instance instFactPrimeThreeConstrThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma exists_constrThree_counterexample_of_len {n : ℕ}
    (hn : 2 * Fintype.card (ZMod 3) + 2 = n) :
    ∃ C : TauCeti.LinearCode (ZMod 3) (Fin n),
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 3) C = 1 ∧
        (C : Set (Fin n → ZMod 3)).hammingMinDist = 8 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin n → ZMod 3)) = 8 ∧
        ¬ InformationTheory.IsBSymbolMDS 2 C ∧
        ¬ IsNonlinearBSymbolMDS 2 (C : Set (Fin n → ZMod 3)) := by
  subst hn
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [hcard]; decide
  obtain ⟨E, fField, fAlg, _, ξ, -, -, hξ⟩ :=
    exists_quadratic_primitiveRoot (F := ZMod 3) (n := 2 * Fintype.card (ZMod 3) + 2) (by omega)
      (two_mul_card_add_two_dvd_card_sq_sub_one hodd)
  obtain ⟨hdim, hdH, hdP⟩ := constr3_card_three_bSymbolMinDist_eq_eight hodd hcard hξ
  obtain ⟨hn1, hn2⟩ := constr3_card_three_not_isBSymbolMDS hodd hcard hξ
  exact ⟨constrThreeCode (ZMod 3) hodd hξ, isCyclicCode_constrThreeCode hodd hξ,
    hdim, hdH, hdP, hn1, hn2⟩

/-- **Explicit `ZMod 3` erratum counterexample (`q = 3, n = 8`)**: there exists a primitive
`8`-th root of unity `ξ` over `ZMod 3` whose Construction Three cyclic code `[8, 1, 8]` has
`bSymbolMinDist 2 C = 8 ≠ 9` and fails both `InformationTheory.IsBSymbolMDS 2` and
`IsNonlinearBSymbolMDS 2`. -/
theorem exists_constrThree_zmod_three_counterexample :
    ∃ C : TauCeti.LinearCode (ZMod 3) (Fin 8),
      TauCeti.IsCyclicCode C ∧ Module.finrank (ZMod 3) C = 1 ∧
        (C : Set (Fin 8 → ZMod 3)).hammingMinDist = 8 ∧
        TauCeti.bSymbolMinDist 2 (C : Set (Fin 8 → ZMod 3)) = 8 ∧
        ¬ InformationTheory.IsBSymbolMDS 2 C ∧
        ¬ IsNonlinearBSymbolMDS 2 (C : Set (Fin 8 → ZMod 3)) :=
  exists_constrThree_counterexample_of_len (by rw [ZMod.card])

end Papers.arxiv_2503_20137
