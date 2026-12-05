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

public import Papers.arxiv_2503_20137.ConstructionThreeDual

/-!
# Section 3.3 `(4, r, 2)` Two-Run Exclusion (Lemma 16)

Nonexistence of codewords of `(4, r, 2)` two-run block form in the length-`(2q + 2)` cyclic code
`constrThreeCode` over any finite field `F` of odd cardinality `q` for `1 ≤ r ≤ 2q + 2 - 7`
in Rongxing Qiu and Weijun Fang, *"New constructions of MDS symbol-pair codes via simple-root
cyclic codes"* (`arXiv:2503.20137v1`, Section 3.3, Lemma 16).

## Main declarations

* `Papers.arxiv_2503_20137.constr3_no_four_two_run`: exclusion of `IsTwoRunForm 4 r 2`
  codewords in `constrThreeCode` for `1 ≤ r ≤ 2 * Fintype.card F + 2 - 7`.

## Source correspondence

* `MDS_symbol-pair_codes.tex` (`arXiv:2503.20137v1`, Section 3.3,
  lines `879–1137`).

## Formalization Notes

None for the statement of Lemma 16.
-/

public section

namespace Papers.arxiv_2503_20137

open Polynomial Finset

private lemma aeval_codewordToPoly_of_four_two_supp {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {k : ℕ} (hk4 : 4 ≤ k) (hk1m : k + 1 < Fintype.card F + 1)
    {w : Fin (Fintype.card F + 1) → F}
    (hw : ∀ i : Fin (Fintype.card F + 1), w i ≠ 0 ↔ i.1 < 4 ∨ i.1 = k ∨ i.1 = k + 1) (x : E) :
    aeval x (TauCeti.codewordToPoly w) =
      algebraMap F E (w ⟨0, by omega⟩) + algebraMap F E (w ⟨1, by omega⟩) * x +
        algebraMap F E (w ⟨2, by omega⟩) * x ^ 2 + algebraMap F E (w ⟨3, by omega⟩) * x ^ 3 +
        algebraMap F E (w ⟨k, by omega⟩) * x ^ k +
        algebraMap F E (w ⟨k + 1, hk1m⟩) * x ^ (k + 1) := by
  have hrun : IsTwoRunForm 4 (k - 4) 2 w :=
    isTwoRunForm_iff.mpr ⟨by omega, fun i ↦ by rw [hw i]; omega⟩
  rw [hrun.aeval_codewordToPoly x, Fin.sum_univ_four, Fin.sum_univ_two]
  have h0 : (⟨(0 : Fin 4).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨0, by omega⟩ := rfl
  have h1 : (⟨(1 : Fin 4).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨1, by omega⟩ := rfl
  have h2 : (⟨(2 : Fin 4).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨2, by omega⟩ := rfl
  have h3 : (⟨(3 : Fin 4).1, by have := hrun.le; omega⟩ : Fin (Fintype.card F + 1)) =
      ⟨3, by omega⟩ := rfl
  have hk0' : (⟨4 + (k - 4) + (0 : Fin 2).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
  have hk1' : (⟨4 + (k - 4) + (1 : Fin 2).1, by have := hrun.le; omega⟩ :
      Fin (Fintype.card F + 1)) = ⟨k + 1, hk1m⟩ := Fin.ext (by dsimp; omega)
  have hp0 : 4 + (k - 4) + (0 : Fin 2).1 = k := by dsimp; omega
  have hp1 : 4 + (k - 4) + (1 : Fin 2).1 = k + 1 := by dsimp; omega
  rw [h0, h1, h2, h3, hk0', hk1', hp0, hp1]
  change _ * x ^ 0 + _ * x ^ 1 + _ * x ^ 2 + _ * x ^ 3 + (_ * x ^ k + _ * x ^ (k + 1)) = _
  ring

private lemma constr3_four_two_dual_eq_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk5 : 5 ≤ k)
    (hk1m : k + 1 < Fintype.card F + 1) (hk_od : Odd k) {v : Fin (Fintype.card F + 1) → F}
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) (hv0 : v ⟨0, by omega⟩ = 1)
    (hv_supp : ∀ i : Fin (Fintype.card F + 1), v i ≠ 0 ↔ i.1 < 4 ∨ i.1 = k ∨ i.1 = k + 1)
    {w₁ : F} {ε : E} (hvw1 : algebraMap F E (v ⟨k + 1, hk1m⟩) = ε * algebraMap F E w₁) :
    ε * algebraMap F E w₁ * ξ ^ 2 * ((ξ ^ (k - 1)) ^ 2 - 1) -
      ξ ^ (k - 1) * (ξ ^ 4 - 1) = 0 := by
  have hq3 := three_le_card_of_odd_card hq_odd
  let m : ℕ := Fintype.card F + 1
  let e := dualTestWordOne F hq_odd hξ
  have hdot : v ⬝ᵥ e = 0 := dotProduct_dualTestWordOne_eq_zero hq_odd hξ hv
  let i0 : Fin m := ⟨0, by omega⟩
  let ik1 : Fin m := ⟨k + 1, hk1m⟩
  have h02 : i0 ≠ ik1 := by simp [Fin.ext_iff, i0, ik1]
  have hk_3_ev : Even (k - 3) := by obtain ⟨t, ht⟩ := hk_od; exact ⟨t - 1, by omega⟩
  have hk_4_od : Odd (k - 4) := by obtain ⟨t, ht⟩ := hk_od; exact ⟨t - 2, by omega⟩
  have he_i0 : e i0 = -1 := by dsimp only [e, i0]; rw [dualTestWordOne_apply]; simp
  have he_ik1 : e ik1 = constrThreeDualCoeff F hq_odd hξ (k - 3) := by
    dsimp only [e, ik1]
    rw [dualTestWordOne_apply]
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, show ¬ k + 1 < 4 by omega,
      show k + 1 - 4 = k - 3 by omega]
  have hdot_eq : v i0 * e i0 + v ik1 * e ik1 = 0 := by
    rw [← hdot, dotProduct]
    have hother : ∀ i : Fin m, i ≠ i0 → i ≠ ik1 → v i * e i = 0 := fun i hi0 hik1 ↦ by
      by_cases hvi : v i = 0
      · rw [hvi, zero_mul]
      · have hmem := (hv_supp i).mp hvi
        rcases hmem with hi4 | hik | hik'
        · rcases (by omega : i.1 = 0 ∨ (1 ≤ i.1 ∧ i.1 < 4)) with hiz | ⟨hi1, _⟩
          · exact absurd (Fin.ext hiz) hi0
          · have hei : e i = 0 := by
              dsimp only [e]; rw [dualTestWordOne_apply]; split_ifs <;>
                simp only [i0, ik1] at *; omega
            rw [hei, mul_zero]
        · have hei : e i = 0 := by
            dsimp only [e]; rw [dualTestWordOne_apply]
            split_ifs with h0 h4
            · omega
            · omega
            · rw [hik]; exact constrThreeDualCoeff_of_odd hq_odd hξ hk_4_od
          rw [hei, mul_zero]
        · exact absurd (Fin.ext hik') hik1
    rw [Finset.sum_eq_add i0 ik1 h02 (fun i _ hne ↦ hother i hne.1 hne.2)
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hF_alg := congrArg (algebraMap F E) hdot_eq
  rw [map_add, map_mul, map_mul, hv0, map_one, one_mul, he_i0, map_neg, map_one, he_ik1,
    algebraMap_constrThreeDualCoeff_of_even' hq_odd hξ hk_3_ev, hvw1, map_zero] at hF_alg
  have hξ0 : ξ ≠ 0 := constrThree_root_ne_zero hξ
  have hZk : ξ ^ (k - 3) ≠ 0 := pow_ne_zero _ hξ0
  have hden : ξ ^ 4 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
  have hprod_ne : ξ ^ (k - 3) * (ξ ^ 4 - 1) ≠ 0 := mul_ne_zero hZk hden
  have hZ_pow : ξ ^ (2 * (k - 3) + 4) = (ξ ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have hZ_mul : ξ ^ (k - 3) * ξ ^ 2 = ξ ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hZ_pow] at hF_alg
  have hmul := congrArg (· * (ξ ^ (k - 3) * (ξ ^ 4 - 1))) hF_alg
  rw [zero_mul, add_mul, neg_one_mul, mul_assoc, div_mul_cancel₀ _ hprod_ne] at hmul
  calc ε * algebraMap F E w₁ * ξ ^ 2 * ((ξ ^ (k - 1)) ^ 2 - 1) - ξ ^ (k - 1) * (ξ ^ 4 - 1)
      = ξ ^ 2 * (-(ξ ^ (k - 3) * (ξ ^ 4 - 1)) +
          ε * algebraMap F E w₁ * ((ξ ^ (k - 1)) ^ 2 - 1)) := by
        rw [← hZ_mul]; ring
    _ = ξ ^ 2 * 0 := by rw [hmul]
    _ = 0 := mul_zero _

private lemma constr3_four_two_outer_odd_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk5 : 5 ≤ k)
    (hk1m : k + 1 < Fintype.card F + 1) (hk_od : Odd k) {u₁ u₂ u₃ w₀ w₁ : F}
    {ε : E} (hε : ε = 1 ∨ ε = -1)
    (h1 : 1 + algebraMap F E u₁ + algebraMap F E u₂ + algebraMap F E u₃ +
      algebraMap F E w₀ + algebraMap F E w₁ = 0)
    (h2 : 1 + algebraMap F E u₂ * ξ ^ 2 + ε * algebraMap F E w₁ * ξ ^ (k + 1) = 0)
    (h3 : algebraMap F E u₁ + algebraMap F E u₃ * ξ ^ 2 +
      ε * algebraMap F E w₀ * ξ ^ (k - 1) = 0)
    (h4 : 1 + algebraMap F E u₁ * ξ ^ 2 + algebraMap F E u₂ * ξ ^ 4 +
      algebraMap F E u₃ * ξ ^ 6 + algebraMap F E w₀ * ξ ^ (2 * k) +
      algebraMap F E w₁ * ξ ^ (2 * (k + 1)) = 0)
    (hdual : ε * algebraMap F E w₁ * ξ ^ 2 * ((ξ ^ (k - 1)) ^ 2 - 1) -
      ξ ^ (k - 1) * (ξ ^ 4 - 1) = 0) : False := by
  have hξ0 := constrThree_root_ne_zero hξ
  let Z : E := ξ ^ (k - 1)
  have hk_sub_ev : Even (k - 1) := by obtain ⟨t, ht⟩ := hk_od; exact ⟨t, by omega⟩
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hZ_k1 : ξ ^ (k + 1) = Z * ξ ^ 2 := by dsimp only [Z]; rw [← pow_add]; congr 1; omega
  have hZ_2k : ξ ^ (2 * k) = Z ^ 2 * ξ ^ 2 := by
    dsimp only [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hZ_2k1 : ξ ^ (2 * (k + 1)) = Z ^ 2 * ξ ^ 4 := by
    dsimp only [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hZ_k1] at h2
  rw [hZ_2k, hZ_2k1] at h4
  change algebraMap F E u₁ + algebraMap F E u₃ * ξ ^ 2 + ε * algebraMap F E w₀ * Z = 0 at h3
  change ε * algebraMap F E w₁ * ξ ^ 2 * (Z ^ 2 - 1) - Z * (ξ ^ 4 - 1) = 0 at hdual
  let U₁ : E := algebraMap F E u₁
  let U₂ : E := algebraMap F E u₂
  let U₃ : E := algebraMap F E u₃
  let W₀ : E := algebraMap F E w₀
  let W₁ : E := algebraMap F E w₁
  have hrel_fac : (ξ ^ 2 - 1) * (U₃ * ξ ^ 2 * (Z + ε) * (Z - ε * ξ ^ 2) - (Z ^ 2 * ξ ^ 4 - 1)) =
      0 := by
    let A1 : E := -Z * ξ ^ 2 * (Z + ε)
    let A2 : E := (Z + ε) * (Z + ε * ξ ^ 2)
    let A3 : E := ξ ^ 2 * (Z + ε) ^ 2
    let A4 : E := -(ε * Z + 1)
    let Adual : E := Z * (ξ ^ 2 - 1)
    have h1' : 1 + U₁ + U₂ + U₃ + W₀ + W₁ = 0 := h1
    have h2' : 1 + U₂ * ξ ^ 2 + ε * W₁ * Z * ξ ^ 2 = 0 := by
      dsimp only [U₂, W₁]; linear_combination h2
    have h3' : U₁ + U₃ * ξ ^ 2 + ε * W₀ * Z = 0 := h3
    have h4' : 1 + U₁ * ξ ^ 2 + U₂ * ξ ^ 4 + U₃ * ξ ^ 6 + W₀ * Z ^ 2 * ξ ^ 2 +
        W₁ * Z ^ 2 * ξ ^ 4 = 0 := by
      dsimp only [U₁, U₂, U₃, W₀, W₁]; linear_combination h4
    have hdual' : ε * W₁ * ξ ^ 2 * (Z ^ 2 - 1) - Z * (ξ ^ 4 - 1) = 0 := hdual
    have hcomb : A1 * (1 + U₁ + U₂ + U₃ + W₀ + W₁) + A2 * (1 + U₂ * ξ ^ 2 + ε * W₁ * Z * ξ ^ 2) +
        A3 * (U₁ + U₃ * ξ ^ 2 + ε * W₀ * Z) +
        A4 * (1 + U₁ * ξ ^ 2 + U₂ * ξ ^ 4 + U₃ * ξ ^ 6 + W₀ * Z ^ 2 * ξ ^ 2 + W₁ * Z ^ 2 * ξ ^ 4) +
        Adual * (ε * W₁ * ξ ^ 2 * (Z ^ 2 - 1) - Z * (ξ ^ 4 - 1)) = 0 := by
      rw [h1', h2', h3', h4', hdual']; ring
    rw [← hcomb]; dsimp only [A1, A2, A3, A4, Adual]
    linear_combination -ξ ^ 2 * (1 + U₁ + U₂ * ξ ^ 2 + U₃ * ξ ^ 4 + 2 * W₀ * Z ^ 2 +
      W₀ * Z * ε + W₁ * Z ^ 2 * ξ ^ 2 + W₁ * Z ^ 2 + W₁ * Z * ε * ξ ^ 2) * hε_sq
  have hξ2_ne : ξ ^ 2 - 1 ≠ 0 := constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
  have hU₃ : U₃ * ξ ^ 2 * (Z + ε) * (Z - ε * ξ ^ 2) = Z ^ 2 * ξ ^ 4 - 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hrel_fac).resolve_left hξ2_ne)
  have hU₃q : U₃ ^ Fintype.card F = U₃ := algebraMap_pow_card u₃
  have hZq : Z ^ Fintype.card F = Z⁻¹ := constrThree_root_pow_even_pow_card hξ hk_sub_ev
  have hξ2q : (ξ ^ 2) ^ Fintype.card F = (ξ ^ 2)⁻¹ :=
    constrThree_root_pow_even_pow_card hξ even_two
  have hξq4 : (ξ ^ 4) ^ Fintype.card F = ((ξ ^ 2)⁻¹) ^ 2 := by
    rw [← pow_mul, show 4 * Fintype.card F = 2 * Fintype.card F * 2 by ring, pow_mul, pow_mul,
      hξ2q]
  have hZq2 : (Z ^ 2) ^ Fintype.card F = (Z⁻¹) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hZq]
  have hεq : ε ^ Fintype.card F = ε := by
    rcases hε with rfl | rfl; exacts [one_pow _, hq_odd.neg_one_pow]
  have hq_eq : U₃ * (ξ ^ 2)⁻¹ * (Z⁻¹ + ε) * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) =
      (Z⁻¹) ^ 2 * ((ξ ^ 2)⁻¹) ^ 2 - 1 := by
    have hpow := congrArg (· ^ Fintype.card F) hU₃
    rw [mul_pow, mul_pow, mul_pow, add_pow_card, sub_pow_card, mul_pow, sub_pow_card, mul_pow,
      one_pow, hU₃q, hξ2q, hξq4, hZq, hZq2, hεq] at hpow
    exact hpow
  have hiZ : Z⁻¹ * Z = 1 := inv_mul_cancel₀ (pow_ne_zero _ hξ0)
  have hi2 : (ξ ^ 2)⁻¹ * ξ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hξ0)
  have hcleared : U₃ * (Z + ε) * (Z - ε * ξ ^ 2) = Z ^ 2 * ξ ^ 4 - 1 := by
    have hmul := congrArg (· * (Z ^ 2 * ξ ^ 4)) hq_eq
    have hL : (U₃ * (ξ ^ 2)⁻¹ * (Z⁻¹ + ε) * (Z⁻¹ - ε * (ξ ^ 2)⁻¹)) * (Z ^ 2 * ξ ^ 4) =
        -(U₃ * (Z + ε) * (Z - ε * ξ ^ 2)) := by
      calc (U₃ * (ξ ^ 2)⁻¹ * (Z⁻¹ + ε) * (Z⁻¹ - ε * (ξ ^ 2)⁻¹)) * (Z ^ 2 * ξ ^ 4)
          = U₃ * ((ξ ^ 2)⁻¹ * ξ ^ 2) * (Z * Z⁻¹ + ε * Z) *
              (Z * Z⁻¹ * ξ ^ 2 - ε * Z * ((ξ ^ 2)⁻¹ * ξ ^ 2)) := by ring
        _ = U₃ * 1 * (1 + ε * Z) * (1 * ξ ^ 2 - ε * Z * 1) := by
            rw [hi2, mul_comm Z Z⁻¹, hiZ]
        _ = -(U₃ * (Z + ε) * (Z - ε * ξ ^ 2)) := by
            linear_combination -U₃ * (Z ^ 2 + ξ ^ 2) * hε_sq
    have hR : ((Z⁻¹) ^ 2 * ((ξ ^ 2)⁻¹) ^ 2 - 1) * (Z ^ 2 * ξ ^ 4) = -(Z ^ 2 * ξ ^ 4 - 1) := by
      calc ((Z⁻¹) ^ 2 * ((ξ ^ 2)⁻¹) ^ 2 - 1) * (Z ^ 2 * ξ ^ 4)
          = (Z⁻¹ * Z) ^ 2 * ((ξ ^ 2)⁻¹ * ξ ^ 2) ^ 2 - Z ^ 2 * ξ ^ 4 := by ring
        _ = -(Z ^ 2 * ξ ^ 4 - 1) := by rw [hiZ, hi2]; ring
    rw [hL, hR] at hmul; exact neg_inj.mp hmul
  have hfin : (Z ^ 2 * ξ ^ 4 - 1) * (ξ ^ 2 - 1) = 0 := by linear_combination hU₃ - ξ ^ 2 * hcleared
  have hZ2_ne : Z ^ 2 * ξ ^ 4 - 1 ≠ 0 := by
    rw [show Z ^ 2 * ξ ^ 4 = ξ ^ (2 * (k + 1)) by
      dsimp only [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega]
    exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
  exact hξ2_ne ((mul_eq_zero.mp hfin).resolve_left hZ2_ne)

private lemma constr3_four_two_outer_even_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk4 : 4 ≤ k)
    (hk1m : k + 1 < Fintype.card F + 1) (hk_ev : Even k) {u₁ u₂ u₃ w₀ w₁ : F}
    {ε : E} (hε : ε = 1 ∨ ε = -1)
    (h1 : 1 + algebraMap F E u₁ + algebraMap F E u₂ + algebraMap F E u₃ +
      algebraMap F E w₀ + algebraMap F E w₁ = 0)
    (h2 : 1 + algebraMap F E u₂ * ξ ^ 2 + ε * algebraMap F E w₀ * ξ ^ k = 0)
    (h3 : algebraMap F E u₁ + algebraMap F E u₃ * ξ ^ 2 +
      ε * algebraMap F E w₁ * ξ ^ k = 0)
    (h4 : 1 + algebraMap F E u₁ * ξ ^ 2 + algebraMap F E u₂ * ξ ^ 4 +
      algebraMap F E u₃ * ξ ^ 6 + algebraMap F E w₀ * ξ ^ (2 * k) +
      algebraMap F E w₁ * ξ ^ (2 * (k + 1)) = 0) : False := by
  have hξ0 := constrThree_root_ne_zero hξ
  have hk2_ev : Even (k - 2) := by obtain ⟨t, ht⟩ := hk_ev; exact ⟨t - 1, by omega⟩
  have hk2_nfix : (ξ ^ (k - 2)) ^ Fintype.card F ≠ ξ ^ (k - 2) :=
    constrThree_root_pow_even_pow_card_ne_self hξ hk2_ev (by omega) (by omega)
  obtain ⟨εF, hεF_eq, hεF_sq⟩ : ∃ εF : F, algebraMap F E εF = ε ∧ εF ^ 2 = 1 := by
    rcases hε with rfl | rfl
    · exact ⟨1, map_one _, one_pow 2⟩
    · exact ⟨-1, by rw [map_neg, map_one], neg_one_sq⟩
  have hcomb : algebraMap F E (u₁ * u₂ - u₃) +
      algebraMap F E (εF * (u₁ * w₀ - w₁)) * ξ ^ (k - 2) = 0 := by
    have hξ2_0 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
    have hk_split : ξ ^ k = ξ ^ 2 * ξ ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    have hmul : ξ ^ 2 * (algebraMap F E (u₁ * u₂ - u₃) +
        algebraMap F E (εF * (u₁ * w₀ - w₁)) * ξ ^ (k - 2)) = 0 := by
      simp only [map_sub, map_mul, hεF_eq]
      rw [mul_add, mul_left_comm (ξ ^ 2), ← hk_split]
      linear_combination algebraMap F E u₁ * h2 - h3
    exact (mul_eq_zero.mp hmul).resolve_left hξ2_0
  obtain ⟨h3_eq, h1_eq⟩ := eq_zero_of_add_mul_eq_zero_of_pow_card_ne hk2_nfix hcomb
  have hu3_eq : u₃ = u₁ * u₂ := (sub_eq_zero.mp h3_eq).symm
  have hεF_ne : εF ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by decide)] at hεF_sq; exact zero_ne_one hεF_sq
  have hw1_eq : w₁ = u₁ * w₀ :=
    (sub_eq_zero.mp ((mul_eq_zero.mp h1_eq).resolve_left hεF_ne)).symm
  have hfac1 : (1 + u₁) * (1 + u₂ + w₀) = 0 := (algebraMap F E).injective <| by
    simp only [map_mul, map_add, map_one, map_zero]
    rw [hu3_eq, hw1_eq, map_mul, map_mul] at h1
    linear_combination h1
  let Z : E := ξ ^ k
  have hZq : Z ^ Fintype.card F = Z⁻¹ := constrThree_root_pow_even_pow_card hξ hk_ev
  have hξ2q : (ξ ^ 2) ^ Fintype.card F = (ξ ^ 2)⁻¹ :=
    constrThree_root_pow_even_pow_card hξ even_two
  have hεq : ε ^ Fintype.card F = ε := by
    rcases hε with rfl | rfl; exacts [one_pow _, hq_odd.neg_one_pow]
  have hiZ : Z⁻¹ * Z = 1 := inv_mul_cancel₀ (pow_ne_zero k hξ0)
  have hi2 : (ξ ^ 2)⁻¹ * ξ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hξ0)
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hZ_ne : Z - ε ≠ 0 := by
    rcases hε with rfl | rfl
    · exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
    · simpa only [sub_neg_eq_add] using
        constrThree_root_pow_add_one_ne_zero hξ (by omega) (by omega)
  let U₂ : E := algebraMap F E u₂
  have hU₂q : U₂ ^ Fintype.card F = U₂ := algebraMap_pow_card u₂
  rcases mul_eq_zero.mp hfac1 with hu1_m1 | hu2_sum
  · have hu1_val : u₁ = -1 := eq_neg_of_add_eq_zero_right hu1_m1
    have hu3_val : u₃ = -u₂ := by rw [hu3_eq, hu1_val, neg_one_mul]
    have hw1_val : w₁ = -w₀ := by rw [hw1_eq, hu1_val, neg_one_mul]
    have h4_fac : (1 - ξ ^ 2) * (1 + U₂ * ξ ^ 4 + algebraMap F E w₀ * Z ^ 2) = 0 := by
      rw [hu1_val, hu3_val, hw1_val] at h4
      simp only [map_neg, map_one] at h4
      have hZ2k : ξ ^ (2 * k) = Z ^ 2 := by dsimp only [Z]; rw [← pow_mul, mul_comm 2]
      have hZ2k1 : ξ ^ (2 * (k + 1)) = Z ^ 2 * ξ ^ 2 := by
        dsimp only [Z]; rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hZ2k, hZ2k1] at h4
      linear_combination h4
    have h1_ξ2_ne : 1 - ξ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (constrThree_root_pow_ne_one hξ (by omega) (by omega)).symm
    have h4_red : 1 + U₂ * ξ ^ 4 + algebraMap F E w₀ * Z ^ 2 = 0 :=
      (mul_eq_zero.mp h4_fac).resolve_left h1_ξ2_ne
    have hrel_u2 : U₂ * ξ ^ 2 * (Z - ε * ξ ^ 2) = -(Z - ε) := by
      have hlin : ε * ((Z - ε) + U₂ * ξ ^ 2 * (Z - ε * ξ ^ 2)) = 0 := by
        have h2' : 1 + U₂ * ξ ^ 2 + ε * algebraMap F E w₀ * Z = 0 := h2
        linear_combination ε * Z * h2' - h4_red -
          (1 + U₂ * ξ ^ 4 + algebraMap F E w₀ * Z ^ 2) * hε_sq
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
      linear_combination (mul_eq_zero.mp hlin).resolve_left hε_ne
    have hq_u2 : U₂ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) = -(Z⁻¹ - ε) := by
      have hpow := congrArg (· ^ Fintype.card F) hrel_u2
      simpa only [mul_pow, sub_pow_card, neg_pow_card, hU₂q, hξ2q, hZq, hεq] using hpow
    have hcleared : U₂ * (Z - ε * ξ ^ 2) = -ξ ^ 4 * (Z - ε) := by
      have hmul := congrArg (· * (-ε * Z * ξ ^ 4)) hq_u2
      have hL : U₂ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) * (-ε * Z * ξ ^ 4) =
          U₂ * (Z - ε * ξ ^ 2) := by
        calc U₂ * (ξ ^ 2)⁻¹ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) * (-ε * Z * ξ ^ 4)
            = U₂ * ((ξ ^ 2)⁻¹ * ξ ^ 2) * (-ε * (Z⁻¹ * Z) * ξ ^ 2 +
                ε ^ 2 * Z * ((ξ ^ 2)⁻¹ * ξ ^ 2)) := by ring
          _ = U₂ * 1 * (-ε * 1 * ξ ^ 2 + 1 * Z * 1) := by rw [hi2, hiZ, hε_sq]
          _ = U₂ * (Z - ε * ξ ^ 2) := by ring
      have hR : -(Z⁻¹ - ε) * (-ε * Z * ξ ^ 4) = -ξ ^ 4 * (Z - ε) := by
        calc -(Z⁻¹ - ε) * (-ε * Z * ξ ^ 4) = ε * (Z⁻¹ * Z) * ξ ^ 4 - ε ^ 2 * Z * ξ ^ 4 := by ring
          _ = ε * 1 * ξ ^ 4 - 1 * Z * ξ ^ 4 := by rw [hiZ, hε_sq]
          _ = -ξ ^ 4 * (Z - ε) := by ring
      rw [hL, hR] at hmul; exact hmul
    have hfin : (Z - ε) * (ξ ^ 6 - 1) = 0 := by
      linear_combination ξ ^ 2 * hcleared - hrel_u2
    exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
      ((mul_eq_zero.mp hfin).resolve_left hZ_ne)
  · have hsum_E : 1 + U₂ + algebraMap F E w₀ = 0 := by
      have h := congrArg (algebraMap F E) hu2_sum
      simpa only [map_add, map_one, map_zero] using h
    have hrel_u2 : U₂ * (Z - ε * ξ ^ 2) = -(Z - ε) := by
      have hlin : ε * ((Z - ε) + U₂ * (Z - ε * ξ ^ 2)) = 0 := by
        have h2' : 1 + U₂ * ξ ^ 2 + ε * algebraMap F E w₀ * Z = 0 := h2
        linear_combination ε * Z * hsum_E - h2' - (1 + U₂ * ξ ^ 2) * hε_sq
      have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
      linear_combination (mul_eq_zero.mp hlin).resolve_left hε_ne
    have hq_u2 : U₂ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) = -(Z⁻¹ - ε) := by
      have hpow := congrArg (· ^ Fintype.card F) hrel_u2
      simpa only [mul_pow, sub_pow_card, neg_pow_card, hU₂q, hZq, hξ2q, hεq] using hpow
    have hcleared : U₂ * (Z - ε * ξ ^ 2) = -ξ ^ 2 * (Z - ε) := by
      have hmul := congrArg (· * (-ε * Z * ξ ^ 2)) hq_u2
      have hL : U₂ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) * (-ε * Z * ξ ^ 2) = U₂ * (Z - ε * ξ ^ 2) := by
        calc U₂ * (Z⁻¹ - ε * (ξ ^ 2)⁻¹) * (-ε * Z * ξ ^ 2)
            = U₂ * (-ε * (Z⁻¹ * Z) * ξ ^ 2 + ε ^ 2 * Z * ((ξ ^ 2)⁻¹ * ξ ^ 2)) := by ring
          _ = U₂ * (-ε * 1 * ξ ^ 2 + 1 * Z * 1) := by rw [hiZ, hi2, hε_sq]
          _ = U₂ * (Z - ε * ξ ^ 2) := by ring
      have hR : -(Z⁻¹ - ε) * (-ε * Z * ξ ^ 2) = -ξ ^ 2 * (Z - ε) := by
        calc -(Z⁻¹ - ε) * (-ε * Z * ξ ^ 2) = ε * (Z⁻¹ * Z) * ξ ^ 2 - ε ^ 2 * Z * ξ ^ 2 := by ring
          _ = ε * 1 * ξ ^ 2 - 1 * Z * ξ ^ 2 := by rw [hiZ, hε_sq]
          _ = -ξ ^ 2 * (Z - ε) := by ring
      rw [hL, hR] at hmul; exact hmul
    have hfin : (Z - ε) * (ξ ^ 2 - 1) = 0 := by
      linear_combination hcleared - hrel_u2
    exact constrThree_root_pow_sub_one_ne_zero hξ (by omega) (by omega)
      ((mul_eq_zero.mp hfin).resolve_left hZ_ne)

private lemma constr3_four_two_outer_false {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (hq_odd : Odd (Fintype.card F)) (hq5 : 5 ≤ Fintype.card F) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {k : ℕ} (hk4 : 4 ≤ k)
    (hk1m : k + 1 < Fintype.card F + 1)
    {u v : Fin (Fintype.card F + 1) → F} (hu : u ∈ constrThreeSubcodeOne F hq_odd hξ)
    (hv : v ∈ constrThreeSubcodeTwo F hq_odd hξ) (hu0 : u ⟨0, by omega⟩ = 1)
    (hv0 : v ⟨0, by omega⟩ = 1)
    (hu_supp : ∀ i : Fin (Fintype.card F + 1), u i ≠ 0 ↔ i.1 < 4 ∨ i.1 = k ∨ i.1 = k + 1)
    (hv_supp : ∀ i : Fin (Fintype.card F + 1), v i ≠ 0 ↔ i.1 < 4 ∨ i.1 = k ∨ i.1 = k + 1)
    {ε : E} (hε : ε = 1 ∨ ε = -1)
    (hvu1 : algebraMap F E (v ⟨1, by omega⟩) = algebraMap F E (u ⟨1, by omega⟩))
    (hvu2 : algebraMap F E (v ⟨2, by omega⟩) = algebraMap F E (u ⟨2, by omega⟩))
    (hvu3 : algebraMap F E (v ⟨3, by omega⟩) = algebraMap F E (u ⟨3, by omega⟩))
    (hvw0 : algebraMap F E (v ⟨k, by omega⟩) = ε * algebraMap F E (u ⟨k, by omega⟩))
    (hvw1 : algebraMap F E (v ⟨k + 1, hk1m⟩) = ε * algebraMap F E (u ⟨k + 1, hk1m⟩)) :
    False := by
  have h2_ne : (2 : E) ≠ 0 := constrThree_two_ne_zero_ext hq_odd
  have hξ0 := constrThree_root_ne_zero hξ
  obtain ⟨hu_1, hu_2, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeOne hq_odd hξ hu
  obtain ⟨hv_1, hv_m1, -⟩ := aeval_eq_zero_of_mem_constrThreeSubcodeTwo hq_odd hξ hv
  rw [aeval_codewordToPoly_of_four_two_supp hk4 hk1m hu_supp, hu0, map_one] at hu_1 hu_2
  rw [aeval_codewordToPoly_of_four_two_supp hk4 hk1m hv_supp, hv0, map_one,
    hvu1, hvu2, hvu3, hvw0, hvw1] at hv_1 hv_m1
  simp only [one_pow, mul_one] at hu_1
  have h4' : 1 + algebraMap F E (u ⟨1, by omega⟩) * ξ ^ 2 +
      algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 4 + algebraMap F E (u ⟨3, by omega⟩) * ξ ^ 6 +
      algebraMap F E (u ⟨k, by omega⟩) * ξ ^ (2 * k) +
      algebraMap F E (u ⟨k + 1, hk1m⟩) * ξ ^ (2 * (k + 1)) = 0 := by
    rw [← pow_mul ξ 2 2, ← pow_mul ξ 2 3, ← pow_mul ξ 2 k,
      ← pow_mul ξ 2 (k + 1)] at hu_2
    simpa only [show (2 : ℕ) * 2 = 4 by rfl, show (2 : ℕ) * 3 = 6 by rfl] using hu_2
  rcases Nat.even_or_odd k with hk_ev | hk_od
  · have hk1_od : Odd (k + 1) := hk_ev.add_odd odd_one
    have hev2 : (2 : E) * (1 + algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k, by omega⟩) * ξ ^ k) = 0 := by
      rw [hk_ev.neg_pow, hk1_od.neg_pow] at hv_m1; linear_combination hv_1 + hv_m1
    have hod2 : (2 : E) * ξ * (algebraMap F E (u ⟨1, by omega⟩) +
        algebraMap F E (u ⟨3, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k + 1, hk1m⟩) * ξ ^ k) = 0 := by
      rw [hk_ev.neg_pow, hk1_od.neg_pow] at hv_m1
      linear_combination hv_1 - hv_m1
    exact constr3_four_two_outer_even_false hq_odd hq5 hξ hk4 hk1m hk_ev hε hu_1
      ((mul_eq_zero.mp hev2).resolve_left h2_ne)
      ((mul_eq_zero.mp hod2).resolve_left (mul_ne_zero h2_ne hξ0)) h4'
  · have hk5 : 5 ≤ k := by obtain ⟨t, ht⟩ := hk_od; omega
    have hk1_ev : Even (k + 1) := hk_od.add_odd odd_one
    have hxk : ξ ^ k = ξ * ξ ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have hev2 : (2 : E) * (1 + algebraMap F E (u ⟨2, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k + 1, hk1m⟩) * ξ ^ (k + 1)) = 0 := by
      rw [hk_od.neg_pow, hk1_ev.neg_pow] at hv_m1; linear_combination hv_1 + hv_m1
    have hod2 : (2 : E) * ξ * (algebraMap F E (u ⟨1, by omega⟩) +
        algebraMap F E (u ⟨3, by omega⟩) * ξ ^ 2 +
        ε * algebraMap F E (u ⟨k, by omega⟩) * ξ ^ (k - 1)) = 0 := by
      rw [hk_od.neg_pow, hk1_ev.neg_pow] at hv_m1; rw [hxk] at hv_1 hv_m1
      linear_combination hv_1 - hv_m1
    have hdual := constr3_four_two_dual_eq_odd hq_odd hξ hk5 hk1m hk_od hv hv0 hv_supp hvw1
    exact constr3_four_two_outer_odd_false hq_odd hq5 hξ hk5 hk1m hk_od hε hu_1
      ((mul_eq_zero.mp hev2).resolve_left h2_ne)
      ((mul_eq_zero.mp hod2).resolve_left (mul_ne_zero h2_ne hξ0)) h4' hdual

/-- **Lemma 16**: `constrThreeCode` contains no codeword of `(4, r, 2)` two-run
form for any `1 ≤ r ≤ 2 * Fintype.card F + 2 - 7`. -/
theorem constr3_no_four_two_run {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hq_odd : Odd (Fintype.card F)) {ξ : E}
    (hξ : IsPrimitiveRoot ξ (2 * Fintype.card F + 2)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ 2 * Fintype.card F + 2 - 7) {c : Fin (2 * Fintype.card F + 2) → F}
    (hc : c ∈ constrThreeCode F hq_odd hξ) : ¬ IsTwoRunForm 4 r 2 c := fun hrun ↦ by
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
    have hrun' : IsTwoRunForm 4 r 2 c' :=
      hrun.smul_of_ne_zero (mul_ne_zero h2 (inv_ne_zero hc0))
    have hc'0 : c' ⟨0, by omega⟩ = 2 := by
      dsimp only [c', Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    let m : ℕ := Fintype.card F + 1
    let ℓ : ℕ := 4 + r
    have hc'_mk : ∀ (s : ℕ) (hs : s < 2 * Fintype.card F + 2),
        c' ⟨s, hs⟩ ≠ 0 ↔ s < 4 ∨ s = ℓ ∨ s = ℓ + 1 := fun s hs ↦ by
      rw [hrun'.ne_zero_iff]; dsimp [ℓ]; omega
    obtain ⟨u, hu, v, hv, hleft, hright⟩ :=
      (mem_constrThreeCode_iff_exists_subcodes hq_odd hξ).mp hc'
    rcases (by dsimp [m, ℓ]; omega :
        (5 ≤ ℓ ∧ ℓ ≤ m - 2) ∨ ℓ = m - 1 ∨ (m ≤ ℓ ∧ ℓ ≤ m + 2) ∨ ℓ = m + 3 ∨
          (m + 4 ≤ ℓ ∧ ℓ ≤ 2 * m - 3)) with
      ⟨hℓ5, hℓm⟩ | hℓm1 | ⟨hmℓ, hℓm2⟩ | hℓm3 | ⟨hm4ℓ, hℓ2m⟩
    · have hc'_r0 : ∀ j : Fin m, c' ⟨m + j.1, by omega⟩ = 0 := fun j ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have huv_eq : ∀ j : Fin m, (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        rw [hc'_r0 j, add_zero] at hu2; rw [hc'_r0 j, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have hvu : v = u := funext fun j ↦ (huv_eq j).2
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2 (by rw [(huv_eq ⟨0, by omega⟩).1, hc'0, mul_one])
      have hu_supp : ∀ j : Fin m, u j ≠ 0 ↔ j.1 < 4 ∨ j.1 = ℓ ∨ j.1 = ℓ + 1 := fun j ↦ by
        rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_eq j).1, hc'_mk]
      exact constr3_four_two_outer_false hq_odd hq5 hξ (k := ℓ) (by omega) (by omega)
        hu (hvu ▸ hv) hu0 hu0 hu_supp hu_supp (ε := 1) (Or.inl rfl)
        rfl rfl rfl (by simp) (by simp)
    · let w := (TauCeti.constacyclicShiftEquiv F m (-1 : Fˣ) ^ 1) v
      have hw : w ∈ constrThreeSubcodeTwo F hq_odd hξ :=
        negacyclicShift_pow_mem_constrThreeSubcodeTwo hq_odd hξ hv 1
      have hw_supp : ∀ i : Fin m, 5 ≤ i.1 → w i = 0 := fun i hi5 ↦ by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi1
        · omega
        · have hcl : c' ⟨i.1 - 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          have hcr : c' ⟨m + (i.1 - 1), by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; have hi_lt : i.1 < m := i.2; omega
          have hv2 := (plotkin_two_mul_uv hleft hright ⟨i.1 - 1, by omega⟩).2
          dsimp only at hv2; rw [hcl, hcr, sub_zero] at hv2
          exact (mul_eq_zero.mp hv2).resolve_left h2
      have hw3 := (coord_one_and_three_eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_five
        hq_odd hξ hw hw_supp).2
      have hw3_eq : (2 : F) * w ⟨3, by omega⟩ = c' ⟨2, by omega⟩ := by
        dsimp only [w]
        rw [negacyclicShiftEquiv_pow_apply (by omega)]
        split_ifs with hi1
        · dsimp only at hi1; omega
        · have hv2 := (plotkin_two_mul_uv hleft hright ⟨2, by omega⟩).2
          have hcr : c' ⟨m + 2, by omega⟩ = 0 := not_not.mp fun hne ↦ by
            have := (hc'_mk _ _).mp hne; omega
          dsimp only at hv2 ⊢; rw [hcr, sub_zero] at hv2; exact hv2
      have hc2 : c' ⟨2, by omega⟩ ≠ 0 := (hc'_mk 2 (by omega)).mpr (Or.inl (by omega))
      rw [hw3, mul_zero] at hw3_eq
      exact hc2 hw3_eq.symm
    · have hv_supp : ∀ j : Fin m, 4 ≤ j.1 → v j = 0 := fun j hj4 ↦ by
        have hcj1 : c' ⟨j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hcj2 : c' ⟨m + j.1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright j).2
        rw [hcj1, hcj2, sub_zero] at hv2
        exact (mul_eq_zero.mp hv2).resolve_left h2
      have hv0 := eq_zero_of_mem_constrThreeSubcodeTwo_of_support_lt_four hq_odd hξ hv hv_supp
      rcases (by omega : ℓ = m ∨ ℓ = m + 1 ∨ ℓ = m + 2) with hlm | hlm1 | hlm2
      · have hc2 : c' ⟨2, by omega⟩ ≠ 0 := (hc'_mk 2 (by omega)).mpr (Or.inl (by omega))
        have hcm2 : c' ⟨m + 2, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright ⟨2, by omega⟩).2
        dsimp only at hv2; rw [hv0, Pi.zero_apply, mul_zero, hcm2, sub_zero] at hv2
        exact hc2 hv2.symm
      · have hcm0 : c' ⟨m + 0, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright ⟨0, by omega⟩).2
        dsimp only at hv2; rw [hv0, Pi.zero_apply, mul_zero, hcm0, sub_zero, hc'0] at hv2
        exact two_ne_zero_of_odd_card hq_odd hv2.symm
      · have hc1 : c' ⟨1, by omega⟩ ≠ 0 := (hc'_mk 1 (by omega)).mpr (Or.inl (by omega))
        have hcm1 : c' ⟨m + 1, by omega⟩ = 0 := not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; omega
        have hv2 := (plotkin_two_mul_uv hleft hright ⟨1, by omega⟩).2
        dsimp only at hv2; rw [hv0, Pi.zero_apply, mul_zero, hcm1, sub_zero] at hv2
        exact hc1 hv2.symm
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
      have hk4 : 4 ≤ k := by dsimp [k]; omega
      have hk1m : k + 1 < m := by dsimp [k, m]; omega
      have hc'_l4 : ∀ j : Fin m, 4 ≤ j.1 → c' ⟨j.1, by omega⟩ = 0 := fun j hj4 ↦
        not_not.mp fun hne ↦ by have := (hc'_mk _ _).mp hne; omega
      have hc'_r_ne : ∀ j : Fin m, j.1 ≠ k → j.1 ≠ k + 1 → c' ⟨m + j.1, by omega⟩ = 0 :=
        fun j hjk hjk1 ↦ not_not.mp fun hne ↦ by
          have := (hc'_mk _ _).mp hne; dsimp [k] at hjk hjk1; omega
      have huv_lt4 : ∀ j : Fin m, j.1 < 4 →
          (2 : F) * u j = c' ⟨j.1, by omega⟩ ∧ v j = u j := fun j hj4 ↦ by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright j
        have hr0 := hc'_r_ne j (by omega) (by omega)
        rw [hr0, add_zero] at hu2; rw [hr0, sub_zero] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (hv2.trans hu2.symm)⟩
      have huv_k0 : (2 : F) * u ⟨k, by omega⟩ = c' ⟨m + k, by omega⟩ ∧
          v ⟨k, by omega⟩ = -u ⟨k, by omega⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k, by omega⟩
        dsimp only at hu2 hv2
        rw [hc'_l4 ⟨k, by omega⟩ hk4, zero_add] at hu2
        rw [hc'_l4 ⟨k, by omega⟩ hk4, zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have huv_k1 : (2 : F) * u ⟨k + 1, hk1m⟩ = c' ⟨m + (k + 1), by omega⟩ ∧
          v ⟨k + 1, hk1m⟩ = -u ⟨k + 1, hk1m⟩ := by
        obtain ⟨hu2, hv2⟩ := plotkin_two_mul_uv hleft hright ⟨k + 1, hk1m⟩
        dsimp only at hu2 hv2
        have hl0 : c' ⟨k + 1, by have := hk1m; omega⟩ = 0 :=
          hc'_l4 ⟨k + 1, hk1m⟩ (by dsimp only; omega)
        rw [hl0, zero_add] at hu2
        rw [hl0, zero_sub] at hv2
        exact ⟨hu2, mul_left_cancel₀ h2 (by linear_combination hv2 + hu2)⟩
      have hu_supp : ∀ j : Fin m, u j ≠ 0 ↔ j.1 < 4 ∨ j.1 = k ∨ j.1 = k + 1 := fun j ↦ by
        rcases lt_or_ge j.1 4 with hj4 | hj4
        · rw [← mul_ne_zero_iff_right h2, mul_comm, (huv_lt4 j hj4).1, hc'_mk]
          exact ⟨fun _ ↦ Or.inl hj4, fun _ ↦ Or.inl hj4⟩
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k0.1, hc'_mk]
            dsimp [k]; omega
          · rcases eq_or_ne j.1 (k + 1) with hjk1 | hjk1
            · have hfin : j = ⟨k + 1, hk1m⟩ := Fin.ext hjk1
              rw [hfin, ← mul_ne_zero_iff_right h2, mul_comm, huv_k1.1, hc'_mk]
              dsimp [k]; omega
            · obtain ⟨hu2, -⟩ := plotkin_two_mul_uv hleft hright j
              rw [hc'_l4 j hj4, hc'_r_ne j hjk hjk1, add_zero] at hu2
              simp [(mul_eq_zero.mp hu2).resolve_left h2, show ¬ j.1 < 4 by omega, hjk, hjk1]
      have hv_supp : ∀ j : Fin m, v j ≠ 0 ↔ j.1 < 4 ∨ j.1 = k ∨ j.1 = k + 1 := fun j ↦ by
        rcases lt_or_ge j.1 4 with hj4 | hj4
        · rw [(huv_lt4 j hj4).2, hu_supp]
        · rcases eq_or_ne j.1 k with hjk | hjk
          · have hfin : j = ⟨k, by omega⟩ := Fin.ext hjk
            rw [hfin, huv_k0.2, neg_ne_zero, hu_supp]
          · rcases eq_or_ne j.1 (k + 1) with hjk1 | hjk1
            · have hfin : j = ⟨k + 1, hk1m⟩ := Fin.ext hjk1
              rw [hfin, huv_k1.2, neg_ne_zero, hu_supp]
            · obtain ⟨-, hv2⟩ := plotkin_two_mul_uv hleft hright j
              rw [hc'_l4 j hj4, hc'_r_ne j hjk hjk1, sub_zero] at hv2
              simp [(mul_eq_zero.mp hv2).resolve_left h2, show ¬ j.1 < 4 by omega, hjk, hjk1]
      have hu0 : u ⟨0, by omega⟩ = 1 :=
        mul_left_cancel₀ h2
          (by rw [(huv_lt4 ⟨0, by omega⟩ (by dsimp only; omega)).1, hc'0, mul_one])
      have hv0 : v ⟨0, by omega⟩ = 1 := by
        rw [(huv_lt4 ⟨0, by omega⟩ (by dsimp only; omega)).2, hu0]
      exact constr3_four_two_outer_false hq_odd hq5 hξ hk4 hk1m hu hv hu0 hv0 hu_supp hv_supp
        (ε := -1) (Or.inr rfl)
        (by rw [(huv_lt4 ⟨1, by omega⟩ (by dsimp only; omega)).2])
        (by rw [(huv_lt4 ⟨2, by omega⟩ (by dsimp only; omega)).2])
        (by rw [(huv_lt4 ⟨3, by omega⟩ (by dsimp only; omega)).2])
        (by rw [huv_k0.2, map_neg]; ring)
        (by rw [huv_k1.2, map_neg]; ring)

end Papers.arxiv_2503_20137
