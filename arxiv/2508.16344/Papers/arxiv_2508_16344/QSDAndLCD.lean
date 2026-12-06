module

/- Source paper attribution (adapted work):
Title: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
Authors: Altaf Alshuhail
Source: arXiv:2508.16344 (v1), https://arxiv.org/abs/2508.16344
Copyright: Copyright (c) 2025 Altaf Alshuhail
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2508_16344.Duality

/-!
# Symplectic QSD, Self-Dual, and LCD Codes over `H₂₃` and `H₃₂`

This module formalizes the second half of Section 4 of Altaf Alshuhail (`arXiv:2508.16344v1`),
characterizing symplectic quasi self-dual (QSD), symplectic self-dual, and symplectic LCD codes
over `H₂₃` and `H₃₂`, proving disjointness of QSD and self-dual classes for positive `m`,
recording formal witnesses for the Theorem 4.11 ambient-field and divisibility discrepancies, and
reducing permutation equivalence of self-dual and LCD codes to their active component.

## Main declarations

- **Symplectic QSD and self-dual characterizations and existence**:
  `Papers.arxiv_2508_16344.h23_isSymplecticQSD_iff`,
  `Papers.arxiv_2508_16344.h32_isSymplecticQSD_iff`,
  `Papers.arxiv_2508_16344.h23_isSymplecticSelfDual_iff`,
  `Papers.arxiv_2508_16344.h32_isSymplecticSelfDual_iff`,
  `Papers.arxiv_2508_16344.erratum_sd2_witness`,
  `Papers.arxiv_2508_16344.h32_symplecticSelfDual_length_two_witness`,
  `Papers.arxiv_2508_16344.h23_exists_isSymplecticSelfDual_even`,
  `Papers.arxiv_2508_16344.h23_exists_isSymplecticQSD_even`,
  `Papers.arxiv_2508_16344.h32_exists_isSymplecticSelfDual_even`, and
  `Papers.arxiv_2508_16344.h32_exists_isSymplecticQSD_even`.
- **Disjointness of QSD and self-dual classes**:
  `Papers.arxiv_2508_16344.hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual`,
  `Papers.arxiv_2508_16344.hzCode_disjoint_qsd_selfDual`,
  `Papers.arxiv_2508_16344.hzCode_qsd_inter_selfDual_eq_empty`, and
  `Papers.arxiv_2508_16344.bot_isSymplecticQSD_and_isSymplecticSelfDual_zero`.
- **Symplectic LCD characterizations and permutation equivalence**:
  `Papers.arxiv_2508_16344.h23_isSymplecticLCD_iff`,
  `Papers.arxiv_2508_16344.h32_isSymplecticLCD_iff`,
  `Papers.arxiv_2508_16344.hzCode_isSymplecticNice_of_isSymplecticLCD`,
  `Papers.arxiv_2508_16344.h23_isPermutationEquivalent_of_isSymplecticSelfDual`,
  `Papers.arxiv_2508_16344.h23_isPermutationEquivalent_of_isSymplecticLCD`,
  `Papers.arxiv_2508_16344.h32_isPermutationEquivalent_of_isSymplecticSelfDual`, and
  `Papers.arxiv_2508_16344.h32_isPermutationEquivalent_of_isSymplecticLCD`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`),
  Section 4:
  - Lemma 4.8, Lemma 4.9 (lines 680–715): `h23_isSymplecticQSD_iff`,
    `h32_isSymplecticQSD_iff`.
  - Theorem 4.10, Theorem 4.11 (lines 734–802): `h23_isSymplecticSelfDual_iff`,
    `h32_isSymplecticSelfDual_iff`, `erratum_sd2_witness`,
    `h32_symplecticSelfDual_length_two_witness`, `h32_exists_isSymplecticSelfDual_even`,
    `h32_exists_isSymplecticQSD_even`.
  - Proposition 4.12 (lines 805–822): `hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual`,
    `hzCode_disjoint_qsd_selfDual`, `hzCode_qsd_inter_selfDual_eq_empty`,
    `bot_isSymplecticQSD_and_isSymplecticSelfDual_zero`.
  - Theorem 4.13 and Theorem 4.14 (lines 824–859): `h23_isSymplecticLCD_iff`,
    `h32_isSymplecticLCD_iff`.
  - Proposition 4.15, Proposition 4.16 (lines 861–923):
    `h23_isPermutationEquivalent_of_isSymplecticSelfDual`,
    `h23_isPermutationEquivalent_of_isSymplecticLCD`,
    `h32_isPermutationEquivalent_of_isSymplecticSelfDual`,
    `h32_isPermutationEquivalent_of_isSymplecticLCD`.

## Formalization Notes

- In Theorem 4.11 (lines 774–776 of `arXiv:2508.16344v1`), the binary component condition for
  symplectic self-dual `H₃₂`-codes is printed as `C_a = F_3^n` instead of `C_a = F_2^n` (compare
  Theorem 4.2 on line 409, where `C^{\perp_S} = a F_2^n ⊕ b C_b^{\perp_S}`). We formalize
  the repaired characterization `compA C = ⊤ ∧ IsSymplecticSelfDual (compB C)` in
  `h32_isSymplecticSelfDual_iff` and record the length-2 witness `erratum_sd2_witness`.
- On line 802 of `arXiv:2508.16344v1`, a prose remark states that symplectic-QSD and symplectic
  self-dual `H₃₂`-codes must have length divisible by `4` because `C_b` must be ternary symplectic
  self-dual. Unlike Euclidean ternary self-dual codes, ternary symplectic self-dual codes exist at
  every even length `2 * m` (since the symplectic form is alternating), so symplectic-QSD and
  symplectic self-dual `H₃₂`-codes exist for every `m : ℕ`, including `m = 1` (`n = 2`, `¬ 4 ∣ 2`);
  see `h32_symplecticSelfDual_length_two_witness`, `h32_exists_isSymplecticSelfDual_even`, and
  `h32_exists_isSymplecticQSD_even`.
- In Proposition 4.12 (lines 805–821 of `arXiv:2508.16344v1`), the proof (line 820) uses `m > 0`
  from the Section 3 standing convention `m ≥ 1` (line 267). The formalization states `(hm : 0 < m)`
  explicitly in `hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual`,
  `hzCode_disjoint_qsd_selfDual`, and `hzCode_qsd_inter_selfDual_eq_empty`, and verifies sharpness
  at `m = 0` in `bot_isSymplecticQSD_and_isSymplecticSelfDual_zero`.
-/

public section

namespace Papers.arxiv_2508_16344

open Module Submodule

/-! ### Part 1: Symplectic QSD and Self-Dual Characterizations and Existence -/

section QSDAndSelfDual

variable {m : ℕ}

private lemma two_pow_mul_three_pow_eq_six_pow_iff {k₁ k₂ m : ℕ} :
    2 ^ k₁ * 3 ^ k₂ = 6 ^ m ↔ k₁ = m ∧ k₂ = m := by
  constructor
  · intro h
    have hmul : 2 ^ k₁ * 3 ^ k₂ = 2 ^ m * 3 ^ m := by
      simpa only [show (6 : ℕ) = 2 * 3 from rfl, Nat.mul_pow] using h
    have hdvd₁ : 2 ^ k₁ ∣ 2 ^ m :=
      (Nat.Coprime.pow k₁ m (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_right
        ⟨3 ^ k₂, hmul.symm⟩
    have hdvd₂ : 2 ^ m ∣ 2 ^ k₁ :=
      (Nat.Coprime.pow m k₂ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_right
        ⟨3 ^ m, hmul⟩
    have hk₁ : k₁ = m :=
      (Nat.pow_right_injective (by decide : 1 < 2)) (Nat.dvd_antisymm hdvd₁ hdvd₂)
    rw [hk₁] at hmul
    have h2pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    have h3 : 3 ^ k₂ = 3 ^ m := Nat.mul_left_cancel h2pos hmul
    exact ⟨hk₁, (Nat.pow_right_injective (by decide : 1 < 3)) h3⟩
  · rintro ⟨rfl, rfl⟩
    rw [← Nat.mul_pow]

/-- An `H₂₃`-code `C` of length `2 * m` is symplectic-QSD if and only if `compA C` is binary
symplectic self-dual and `compB C` has ternary dimension `m`. -/
theorem h23_isSymplecticQSD_iff (C : HzCode .h23 (2 * m)) :
    C.IsSymplecticQSD ↔
      IsSymplecticSelfDual (compA C) ∧ Module.finrank (ZMod 3) (compB C) = m := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [HzCode.isSymplecticQSD_iff, h23_isSymplecticSelfOrthogonal_iff, natCard_hzCode_eq,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := compA C),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := compB C),
    Nat.card_zmod, Nat.card_zmod, two_pow_mul_three_pow_eq_six_pow_iff, ← and_assoc,
    isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq]

/-- An `H₃₂`-code `C` of length `2 * m` is symplectic-QSD if and only if `compA C` has binary
dimension `m` and `compB C` is ternary symplectic self-dual. -/
theorem h32_isSymplecticQSD_iff (C : HzCode .h32 (2 * m)) :
    C.IsSymplecticQSD ↔
      Module.finrank (ZMod 2) (compA C) = m ∧ IsSymplecticSelfDual (compB C) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [HzCode.isSymplecticQSD_iff, h32_isSymplecticSelfOrthogonal_iff, natCard_hzCode_eq,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := compA C),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := compB C),
    Nat.card_zmod, Nat.card_zmod, two_pow_mul_three_pow_eq_six_pow_iff,
    isSymplecticSelfDual_iff_isSymplecticSelfOrthogonal_and_finrank_eq]
  tauto

/-- An `H₂₃`-code `C` of length `2 * m` is symplectic self-dual if and only if `compA C` is binary
symplectic self-dual and `compB C = ⊤`. -/
theorem h23_isSymplecticSelfDual_iff (C : HzCode .h23 (2 * m)) :
    C.IsSymplecticSelfDual ↔ IsSymplecticSelfDual (compA C) ∧ compB C = ⊤ := by
  rw [HzCode.isSymplecticSelfDual_iff, isSymplecticSelfDual_iff, h23_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [assemble_inj]

/-- An `H₃₂`-code `C` of length `2 * m` is symplectic self-dual if and only if `compA C = ⊤`
(the full binary ambient space) and `compB C` is ternary symplectic self-dual. -/
theorem h32_isSymplecticSelfDual_iff (C : HzCode .h32 (2 * m)) :
    C.IsSymplecticSelfDual ↔ compA C = ⊤ ∧ IsSymplecticSelfDual (compB C) := by
  rw [HzCode.isSymplecticSelfDual_iff, isSymplecticSelfDual_iff, h32_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [assemble_inj]

private def leftHalfCode (m : ℕ) (R : Type*) [CommRing R] :
    TauCeti.LinearCode R (Fin (2 * m)) :=
  LinearMap.ker
    ({ toFun := sympRight
       map_add' := sympRight_add
       map_smul' := fun c x ↦ by simp } : (Fin (2 * m) → R) →ₗ[R] (Fin m → R))

private lemma mem_leftHalfCode {m : ℕ} {R : Type*} [CommRing R] {v : Fin (2 * m) → R} :
    v ∈ leftHalfCode m R ↔ sympRight v = 0 := by
  rw [leftHalfCode, LinearMap.mem_ker]
  rfl

private lemma leftHalfCode_isSymplecticSelfDual (m : ℕ) (R : Type*) [CommRing R] :
    IsSymplecticSelfDual (leftHalfCode m R) := by
  rw [isSymplecticSelfDual_iff]
  ext y
  rw [mem_symplecticDual, mem_leftHalfCode]
  constructor
  · intro hy x hx
    rw [mem_leftHalfCode] at hx
    rw [symplecticDot_eq_dotProduct_sub, hx, hy, dotProduct_zero, zero_dotProduct, sub_zero]
  · intro hy
    ext j
    rw [Pi.zero_apply]
    have hxR : sympRight (Pi.single (⟨j.1, by omega⟩ : Fin (2 * m)) (1 : R)) = 0 := by
      ext i
      rw [sympRight_apply, Pi.zero_apply, Pi.single_eq_of_ne]
      intro h
      have hval : m + i.1 = j.1 := congrArg Fin.val h
      omega
    have hxL : sympLeft (Pi.single (⟨j.1, by omega⟩ : Fin (2 * m)) (1 : R)) =
        Pi.single j 1 := by
      ext i
      rw [sympLeft_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [Pi.single_eq_of_ne hij]
        refine Pi.single_eq_of_ne ?_ _
        intro h
        exact hij (Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h))
    have h0 := hy (Pi.single ⟨j.1, by omega⟩ 1) (mem_leftHalfCode.mpr hxR)
    rw [symplecticDot_eq_dotProduct_sub, hxL, hxR, zero_dotProduct, sub_zero,
      dotProduct_comm, dotProduct_single_one] at h0
    exact h0

private lemma span_one_zero_eq_leftHalfCode (R : Type*) [CommRing R] :
    Submodule.span R ({![(1 : R), 0]} : Set (Fin 2 → R)) = leftHalfCode 1 R := by
  ext u
  rw [Submodule.mem_span_singleton, mem_leftHalfCode]
  constructor
  · rintro ⟨k, rfl⟩
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [sympRight_apply, Pi.zero_apply]
    simp
  · intro hu
    have hu1 : u 1 = 0 := by
      have h0 := congrFun hu 0
      rw [sympRight_apply, Pi.zero_apply] at h0
      exact h0
    refine ⟨u 0, funext (Fin.forall_fin_two.mpr ⟨by simp, by simp [hu1]⟩)⟩

/-- Explicit length-`2` (`m = 1`) symplectic self-dual `H₃₂`-code witnessing that the binary
component `compA C` is the full `4`-element binary space `⊤ : LinearCode (ZMod 2) (Fin 2)` rather
than a `9`-element ternary space `Fin 2 → ZMod 3`. -/
theorem erratum_sd2_witness :
    let C : HzCode .h32 2 := assemble ⊤ (Submodule.span (ZMod 3) {![1, 0]})
    HzCode.IsSymplecticSelfDual (m := 1) C ∧
      compA C = (⊤ : TauCeti.LinearCode (ZMod 2) (Fin 2)) ∧
      Nat.card (compA C) = 4 ∧
      Nat.card (compA C) ≠ Nat.card (Fin 2 → ZMod 3) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  dsimp only
  have hSD : HzCode.IsSymplecticSelfDual (m := 1)
      (assemble (z := .h32) ⊤ (Submodule.span (ZMod 3) {![1, 0]})) := by
    rw [h32_isSymplecticSelfDual_iff, compA_assemble, compB_assemble, span_one_zero_eq_leftHalfCode]
    exact ⟨rfl, leftHalfCode_isSymplecticSelfDual 1 (ZMod 3)⟩
  have hcardA : Nat.card (compA (assemble (z := .h32) ⊤
      (Submodule.span (ZMod 3) {![1, 0]}))) = 4 := by
    rw [compA_assemble, natCard_top_linearCode 2 2]
    decide
  have hcard3 : Nat.card (Fin 2 → ZMod 3) = 9 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  refine ⟨hSD, compA_assemble _ _, hcardA, ?_⟩
  rw [hcardA, hcard3]
  decide

/-- Length-`2` (`¬ 4 ∣ 2`) counterexample to the prose claim that symplectic self-dual and
symplectic-QSD `H₃₂`-codes must have length divisible by `4`. -/
theorem h32_symplecticSelfDual_length_two_witness :
    ¬ (4 ∣ 2) ∧
      HzCode.IsSymplecticSelfDual (m := 1)
        (assemble (z := .h32) ⊤ (Submodule.span (ZMod 3) {![1, 0]})) ∧
      HzCode.IsSymplecticQSD (m := 1)
        (assemble (z := .h32) (Submodule.span (ZMod 2) {![1, 0]})
          (Submodule.span (ZMod 3) {![1, 0]})) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨by decide, erratum_sd2_witness.1, ?_⟩
  rw [h32_isSymplecticQSD_iff, compA_assemble, compB_assemble,
    span_one_zero_eq_leftHalfCode (ZMod 2), span_one_zero_eq_leftHalfCode (ZMod 3)]
  exact ⟨(leftHalfCode_isSymplecticSelfDual 1 (ZMod 2)).finrank_eq,
    leftHalfCode_isSymplecticSelfDual 1 (ZMod 3)⟩

/-- For every `m : ℕ` (every even length `2 * m`), there exists a symplectic self-dual
`H₂₃`-code of length `2 * m`. -/
theorem h23_exists_isSymplecticSelfDual_even (m : ℕ) :
    ∃ C : HzCode .h23 (2 * m), C.IsSymplecticSelfDual :=
  ⟨assemble (leftHalfCode m (ZMod 2)) ⊤, by
    rw [h23_isSymplecticSelfDual_iff, compA_assemble, compB_assemble]
    exact ⟨leftHalfCode_isSymplecticSelfDual m (ZMod 2), rfl⟩⟩

/-- For every `m : ℕ` (every even length `2 * m`), there exists a symplectic-QSD `H₂₃`-code of
length `2 * m`. -/
theorem h23_exists_isSymplecticQSD_even (m : ℕ) :
    ∃ C : HzCode .h23 (2 * m), C.IsSymplecticQSD := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨assemble (leftHalfCode m (ZMod 2)) (leftHalfCode m (ZMod 3)), ?_⟩
  rw [h23_isSymplecticQSD_iff, compA_assemble, compB_assemble]
  exact ⟨leftHalfCode_isSymplecticSelfDual m (ZMod 2),
    (leftHalfCode_isSymplecticSelfDual m (ZMod 3)).finrank_eq⟩

/-- For every `m : ℕ` (every even length `2 * m`), there exists a symplectic self-dual
`H₃₂`-code of length `2 * m`. -/
theorem h32_exists_isSymplecticSelfDual_even (m : ℕ) :
    ∃ C : HzCode .h32 (2 * m), C.IsSymplecticSelfDual :=
  ⟨assemble ⊤ (leftHalfCode m (ZMod 3)), by
    rw [h32_isSymplecticSelfDual_iff, compA_assemble, compB_assemble]
    exact ⟨rfl, leftHalfCode_isSymplecticSelfDual m (ZMod 3)⟩⟩

/-- For every `m : ℕ` (every even length `2 * m`), there exists a symplectic-QSD `H₃₂`-code of
length `2 * m`. -/
theorem h32_exists_isSymplecticQSD_even (m : ℕ) :
    ∃ C : HzCode .h32 (2 * m), C.IsSymplecticQSD := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨assemble (leftHalfCode m (ZMod 2)) (leftHalfCode m (ZMod 3)), ?_⟩
  rw [h32_isSymplecticQSD_iff, compA_assemble, compB_assemble]
  exact ⟨(leftHalfCode_isSymplecticSelfDual m (ZMod 2)).finrank_eq,
    leftHalfCode_isSymplecticSelfDual m (ZMod 3)⟩

end QSDAndSelfDual

/-! ### Part 2: Disjointness of Symplectic-QSD and Symplectic Self-Dual Codes -/

section DisjointQSDAndSelfDual

/-- For positive `m`, no `H_z`-code of length `2 * m` is simultaneously symplectic-QSD and
symplectic self-dual. -/
theorem hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual {z : OrderSixKind} {m : ℕ}
    (hm : 0 < m) (C : HzCode z (2 * m)) :
    ¬ (C.IsSymplecticQSD ∧ C.IsSymplecticSelfDual) := by
  rintro ⟨hQSD, hSD⟩
  cases z
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hdim := ((h23_isSymplecticQSD_iff C).mp hQSD).2
    have htop := ((h23_isSymplecticSelfDual_iff C).mp hSD).2
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
    omega
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have hdim := ((h32_isSymplecticQSD_iff C).mp hQSD).1
    have htop := ((h32_isSymplecticSelfDual_iff C).mp hSD).1
    rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
    omega

/-- For positive `m`, the set of symplectic-QSD `H_z`-codes of length `2 * m` is disjoint from the
set of symplectic self-dual `H_z`-codes of length `2 * m`. -/
theorem hzCode_disjoint_qsd_selfDual (z : OrderSixKind) {m : ℕ} (hm : 0 < m) :
    Disjoint {C : HzCode z (2 * m) | C.IsSymplecticQSD}
      {C : HzCode z (2 * m) | C.IsSymplecticSelfDual} :=
  Set.disjoint_left.mpr fun C hQ hS ↦
    hzCode_not_isSymplecticQSD_and_isSymplecticSelfDual hm C ⟨hQ, hS⟩

/-- Set-intersection formulation `Q ∩ S = ∅` of the disjointness between symplectic-QSD and
symplectic self-dual `H_z`-codes for `0 < m`. -/
theorem hzCode_qsd_inter_selfDual_eq_empty (z : OrderSixKind) {m : ℕ} (hm : 0 < m) :
    {C : HzCode z (2 * m) | C.IsSymplecticQSD} ∩
        {C : HzCode z (2 * m) | C.IsSymplecticSelfDual} = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (hzCode_disjoint_qsd_selfDual z hm)

/-- At `m = 0` (length `0`), the trivial code `⊥ : HzCode z (2 * 0)` is both symplectic-QSD and
symplectic self-dual, confirming sharpness of the hypothesis `0 < m`. -/
theorem bot_isSymplecticQSD_and_isSymplecticSelfDual_zero (z : OrderSixKind) :
    (⊥ : HzCode z (2 * 0)).IsSymplecticQSD ∧ (⊥ : HzCode z (2 * 0)).IsSymplecticSelfDual := by
  have hbot_eq_top : (⊥ : HzCode z (2 * 0)) = ⊤ := by
    ext x
    simp only [HzCode.mem_bot, HzCode.mem_top, iff_true]
    exact funext fun i ↦ Fin.elim0 i
  refine ⟨?_, ?_⟩
  · rw [HzCode.isSymplecticQSD_iff]
    refine ⟨HzCode.isSymplecticSelfOrthogonal_bot, ?_⟩
    have huniq : Unique (⊥ : HzCode z (2 * 0)) :=
      { default := ⟨0, HzCode.mem_bot.mpr rfl⟩
        uniq := fun x ↦ Subtype.ext (HzCode.mem_bot.mp x.2) }
    exact Nat.card_unique
  · rw [HzCode.isSymplecticSelfDual_iff, HzCode.symplecticDual_bot]
    exact hbot_eq_top

end DisjointQSDAndSelfDual

/-! ### Part 3: Symplectic LCD Codes and Permutation Equivalence -/

section LCDAndPermEquiv

variable {m : ℕ}

/-- An `H₂₃`-code `C` of length `2 * m` is symplectic LCD if and only if `compA C` is binary
symplectic LCD and `compB C = ⊥`. -/
theorem h23_isSymplecticLCD_iff (C : HzCode .h23 (2 * m)) :
    C.IsSymplecticLCD ↔ IsSymplecticLCD (compA C) ∧ compB C = ⊥ := by
  rw [HzCode.isSymplecticLCD_def, isSymplecticLCD_iff_inf_eq_bot, h23_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [← assemble_inf, inf_top_eq, ← assemble_bot_bot, assemble_inj]

/-- An `H₃₂`-code `C` of length `2 * m` is symplectic LCD if and only if `compA C = ⊥` and
`compB C` is ternary symplectic LCD. -/
theorem h32_isSymplecticLCD_iff (C : HzCode .h32 (2 * m)) :
    C.IsSymplecticLCD ↔ compA C = ⊥ ∧ IsSymplecticLCD (compB C) := by
  rw [HzCode.isSymplecticLCD_def, isSymplecticLCD_iff_inf_eq_bot, h32_symplecticDual_eq]
  nth_rw 1 [← assemble_compA_compB C]
  rw [← assemble_inf, inf_top_eq, ← assemble_bot_bot, assemble_inj]

/-- Every symplectic LCD `H_z`-code of length `2 * m` is symplectic nice. -/
theorem hzCode_isSymplecticNice_of_isSymplecticLCD {z : OrderSixKind}
    {C : HzCode z (2 * m)} (hLCD : C.IsSymplecticLCD) : C.IsSymplecticNice := by
  cases z
  · exact (h23_isSymplecticNice_iff C).mpr ((h23_isSymplecticLCD_iff C).mp hLCD).2
  · exact (h32_isSymplecticNice_iff C).mpr ((h32_isSymplecticLCD_iff C).mp hLCD).1

/-- Two symplectic self-dual `H₂₃`-codes of length `2 * m` are permutation equivalent if and only
if their binary components are permutation equivalent. -/
theorem h23_isPermutationEquivalent_of_isSymplecticSelfDual
    {C D : HzCode .h23 (2 * m)}
    (hC : C.IsSymplecticSelfDual) (hD : D.IsSymplecticSelfDual) :
    C.IsPermutationEquivalent D ↔ TauCeti.IsPermutationEquivalent (compA C) (compA D) := by
  have hCB : compB C = ⊤ := ((h23_isSymplecticSelfDual_iff C).mp hC).2
  have hDB : compB D = ⊤ := ((h23_isSymplecticSelfDual_iff D).mp hD).2
  nth_rw 1 [← assemble_compA_compB C, ← assemble_compA_compB D]
  rw [hCB, hDB, HzCode.isPermutationEquivalent_assemble_iff,
    isPermutationEquivalent_iff_exists_permLinearCode]
  simp only [permLinearCode_top, and_true]

/-- Two symplectic LCD `H₂₃`-codes of length `2 * m` are permutation equivalent if and only if
their binary components are permutation equivalent. -/
theorem h23_isPermutationEquivalent_of_isSymplecticLCD
    {C D : HzCode .h23 (2 * m)}
    (hC : C.IsSymplecticLCD) (hD : D.IsSymplecticLCD) :
    C.IsPermutationEquivalent D ↔ TauCeti.IsPermutationEquivalent (compA C) (compA D) := by
  have hCB : compB C = ⊥ := ((h23_isSymplecticLCD_iff C).mp hC).2
  have hDB : compB D = ⊥ := ((h23_isSymplecticLCD_iff D).mp hD).2
  nth_rw 1 [← assemble_compA_compB C, ← assemble_compA_compB D]
  rw [hCB, hDB, HzCode.isPermutationEquivalent_assemble_iff,
    isPermutationEquivalent_iff_exists_permLinearCode]
  simp only [permLinearCode_bot, and_true]

/-- Two symplectic self-dual `H₃₂`-codes of length `2 * m` are permutation equivalent if and only
if their ternary components are permutation equivalent. -/
theorem h32_isPermutationEquivalent_of_isSymplecticSelfDual
    {C D : HzCode .h32 (2 * m)}
    (hC : C.IsSymplecticSelfDual) (hD : D.IsSymplecticSelfDual) :
    C.IsPermutationEquivalent D ↔ TauCeti.IsPermutationEquivalent (compB C) (compB D) := by
  have hCA : compA C = ⊤ := ((h32_isSymplecticSelfDual_iff C).mp hC).1
  have hDA : compA D = ⊤ := ((h32_isSymplecticSelfDual_iff D).mp hD).1
  nth_rw 1 [← assemble_compA_compB C, ← assemble_compA_compB D]
  rw [hCA, hDA, HzCode.isPermutationEquivalent_assemble_iff,
    isPermutationEquivalent_iff_exists_permLinearCode]
  simp only [permLinearCode_top, true_and]

/-- Two symplectic LCD `H₃₂`-codes of length `2 * m` are permutation equivalent if and only if
their ternary components are permutation equivalent. -/
theorem h32_isPermutationEquivalent_of_isSymplecticLCD
    {C D : HzCode .h32 (2 * m)}
    (hC : C.IsSymplecticLCD) (hD : D.IsSymplecticLCD) :
    C.IsPermutationEquivalent D ↔ TauCeti.IsPermutationEquivalent (compB C) (compB D) := by
  have hCA : compA C = ⊥ := ((h32_isSymplecticLCD_iff C).mp hC).1
  have hDA : compA D = ⊥ := ((h32_isSymplecticLCD_iff D).mp hD).1
  nth_rw 1 [← assemble_compA_compB C, ← assemble_compA_compB D]
  rw [hCA, hDA, HzCode.isPermutationEquivalent_assemble_iff,
    isPermutationEquivalent_iff_exists_permLinearCode]
  simp only [permLinearCode_bot, true_and]

end LCDAndPermEquiv

end Papers.arxiv_2508_16344
