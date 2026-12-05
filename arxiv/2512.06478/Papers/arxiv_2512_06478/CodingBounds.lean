module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2512_06478.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

/-!
# Error-Correction Parameters, Upper Bounds on the Rate, and Reed–Solomon Codes

This module formalizes the unique-decoding bounds, rate and distance upper bounds, and
Reed–Solomon code properties from Sections 1–3 of Madhu Sudan, *Algebra in Algorithmic Coding
Theory* (`arXiv:2512.06478v1`), building on the shared definitions in
`Papers.«arxiv-2512.06478».Defs` and the canonical `Set.hammingMinDist` and
`TauCeti.reedSolomonCode` APIs.

## Main declarations

* `Papers.«arxiv-2512.06478».exists_isListDecoder_one_of_lt_half_codeNormMinDist`,
  `Papers.«arxiv-2512.06478».exists_isListDecoder_one_of_le_half_codeNormMinDist_sub`,
  `Papers.«arxiv-2512.06478».not_isListDecoder_one_of_sub_half_hammingMinDist_le`,
  `Papers.«arxiv-2512.06478».not_isListDecoder_one_of_half_codeNormMinDist_le`: unique-decoding
  existence below half the minimum distance and optimality at half the minimum distance.
* `Papers.«arxiv-2512.06478».wordProj`,
  `Papers.«arxiv-2512.06478».hammingMinDist_le_sub_of_pow_lt_card`,
  `Papers.«arxiv-2512.06478».singleton_bound_finite`,
  `Papers.«arxiv-2512.06478».singleton_bound_asymptotic`,
  `Papers.«arxiv-2512.06478».not_isListDecoder_of_mul_pow_lt_pow`,
  `Papers.«arxiv-2512.06478».listDecoding_error_fraction_le_one_sub_rate`: prefix projection,
  finite-length and asymptotic Singleton bounds, and the list-decoding rate bound `p \le 1 - R`.
* `Papers.«arxiv-2512.06478».rsMsgPoly`, `Papers.«arxiv-2512.06478».rsEncode`,
  `Papers.«arxiv-2512.06478».rsCode`, `Papers.«arxiv-2512.06478».codeRate_rsCode`,
  `Papers.«arxiv-2512.06478».hammingMinDist_rsCode`,
  `Papers.«arxiv-2512.06478».codeNormMinDist_rsCode`,
  `Papers.«arxiv-2512.06478».rs_unique_poly_of_disagree_le_half`,
  `Papers.«arxiv-2512.06478».rs_unique_msg_of_hammingDist_le`,
  `Papers.«arxiv-2512.06478».rs_exists_unique_decoder`,
  `Papers.«arxiv-2512.06478».hasCodingScheme_rs_zmod_five`: Reed–Solomon encoding and code, exact
  minimum distance `\delta(C^{\mathrm{RS}}) = 1 - k/n + 1/n`, unique decoding, and `ZMod 5`
  witnesses.

## Source correspondence

* `arxiv-v2.tex`:
  Section 1 (lines 389–424, Definition 1.1),
  Section 2 (lines 425–447, Theorem 2.1 `\label{thm:php}`),
  Section 3 (lines 448–476, Definition 3.1, Theorem 3.2).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 1: Unique decoding and optimality at half the minimum distance -/

section Section1

variable {ι A M : Type*} [Fintype ι] [DecidableEq A]

/-- **Unique decoding below half the minimum distance**: if `E : M → (ι → A)` is injective and
`p < codeNormMinDist (Finset.univ.image E) / 2`, then there exists `D : (ι → A) → (Fin 1 → M)` with
`IsListDecoder p E D`. -/
theorem exists_isListDecoder_one_of_lt_half_codeNormMinDist
    [Fintype M] [Nonempty M] {E : M → (ι → A)} (hE : Function.Injective E)
    {p : ℝ} (hp : p < codeNormMinDist (Finset.univ.image E) / 2) :
    ∃ D : (ι → A) → (Fin 1 → M), IsListDecoder p E D := by
  classical
  have huniq : ∀ (y : ι → A) {m₁ m₂ : M},
      normHammingDist (E m₁) y ≤ p → normHammingDist (E m₂) y ≤ p → m₁ = m₂ := by
    intro y m₁ m₂ hm₁ hm₂
    by_contra hne
    have hle1 := codeNormMinDist_le_normHammingDist
      (Finset.mem_image_of_mem E (Finset.mem_univ m₁))
      (Finset.mem_image_of_mem E (Finset.mem_univ m₂)) (hE.ne hne)
    have hle2 :
        normHammingDist (E m₁) (E m₂) ≤ normHammingDist (E m₁) y + normHammingDist (E m₂) y := by
      rw [normHammingDist_comm (E m₂) y]; exact normHammingDist_triangle (E m₁) y (E m₂)
    linarith
  let D : (ι → A) → (Fin 1 → M) := fun y _ ↦
    if h : ∃ m : M, normHammingDist (E m) y ≤ p then Classical.choose h
    else Classical.arbitrary M
  refine ⟨D, (isListDecoder_iff_forall_normHammingDist_le E D).mpr fun m y hmy ↦ ⟨0, ?_⟩⟩
  dsimp only [D]
  split_ifs with hex
  · exact huniq y (Classical.choose_spec hex) hmy
  · exact False.elim (hex ⟨m, hmy⟩)

/-- Every injective encoder `E : M → (ι → A)` with image distance `\delta` admits a
`(\delta / 2 - 1 / (2 |ι|), 1)`-decoder when `ι` is nonempty. -/
theorem exists_isListDecoder_one_of_le_half_codeNormMinDist_sub
    [Nonempty ι] [Fintype M] [Nonempty M] {E : M → (ι → A)} (hE : Function.Injective E) {p : ℝ}
    (hp : p ≤ codeNormMinDist (Finset.univ.image E) / 2 - 1 / (2 * (Fintype.card ι : ℝ))) :
    ∃ D : (ι → A) → (Fin 1 → M), IsListDecoder p E D := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < 1 / (2 * (Fintype.card ι : ℝ)) := by positivity
  exact exists_isListDecoder_one_of_lt_half_codeNormMinDist hE (by linarith)

/-- **Optimality of half the minimum distance for unique decoding (`L = 1`)**: if
`1 < (Finset.univ.image E).card` and
`(((C : Set (ι → A)).hammingMinDist - (C : Set (ι → A)).hammingMinDist / 2 : ℕ) : ℝ) / |ι| ≤ p`,
no unique decoder `D : (ι → A) → (Fin 1 → M)` can be a `(p, 1)`-list decoder for `E`. -/
theorem not_isListDecoder_one_of_sub_half_hammingMinDist_le
    [Fintype M] {E : M → (ι → A)} (hC : 1 < (Finset.univ.image E).card) {p : ℝ}
    (hp : ((((Finset.univ.image E : Set (ι → A)).hammingMinDist -
      (Finset.univ.image E : Set (ι → A)).hammingMinDist / 2 : ℕ) : ℝ) /
      (Fintype.card ι : ℝ)) ≤ p)
    (D : (ι → A) → (Fin 1 → M)) : ¬ IsListDecoder p E D := by
  classical
  intro hED
  let C : Finset (ι → A) := Finset.univ.image E
  have hnt : (C : Set (ι → A)).Nontrivial := Finset.one_lt_card_iff_nontrivial.mp hC
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  obtain ⟨m₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨m₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hxy (congrArg E h)
  let S : Finset ι := Finset.univ.filter fun i ↦ E m₁ i ≠ E m₂ i
  have hS : S.card = (C : Set (ι → A)).hammingMinDist := hdist
  have hhalf_le : (C : Set (ι → A)).hammingMinDist / 2 ≤ S.card := by
    rw [hS]; exact Nat.div_le_self _ _
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hhalf_le
  let z : ι → A := fun i ↦ if i ∈ T then E m₂ i else E m₁ i
  have hdist1 : hammingDist (E m₁) z ≤
      (C : Set (ι → A)).hammingMinDist - (C : Set (ι → A)).hammingMinDist / 2 := by
    have hsub : (Finset.univ.filter fun i ↦ E m₁ i ≠ z i) ⊆ T := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
      by_contra hiT; simp [hiT] at hi
    exact (Finset.card_le_card hsub).trans (by omega)
  have hdist2 : hammingDist (E m₂) z ≤
      (C : Set (ι → A)).hammingMinDist - (C : Set (ι → A)).hammingMinDist / 2 := by
    have hsub : (Finset.univ.filter fun i ↦ E m₂ i ≠ z i) ⊆ S \ T := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z] at hi
      rw [Finset.mem_sdiff]
      by_cases hiT : i ∈ T <;> simp only [hiT, ↓reduceIte] at hi
      · exact False.elim (hi rfl)
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hi⟩, hiT⟩
    calc hammingDist (E m₂) z ≤ (S \ T).card := Finset.card_le_card hsub
      _ = (C : Set (ι → A)).hammingMinDist - (C : Set (ι → A)).hammingMinDist / 2 := by
          rw [Finset.card_sdiff_of_subset hTS, hS, hTcard]
  have hnorm1 : normHammingDist (E m₁) z ≤ p := by
    rw [normHammingDist_def]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hdist1) (Nat.cast_nonneg _)).trans hp
  have hnorm2 : normHammingDist (E m₂) z ≤ p := by
    rw [normHammingDist_def]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hdist2) (Nat.cast_nonneg _)).trans hp
  have hball := (isListDecoder_iff_forall_normHammingDist_le E D).mp hED
  obtain ⟨i₁, hi₁⟩ := hball m₁ z hnorm1
  obtain ⟨i₂, hi₂⟩ := hball m₂ z hnorm2
  rw [Subsingleton.elim i₂ i₁] at hi₂
  exact hm_ne (hi₁.symm.trans hi₂)

/-- When `(Finset.univ.image E : Set (ι → A)).hammingMinDist` is even and
`1 < (Finset.univ.image E).card`, no unique decoder (`L = 1`) exists at error fraction
`p ≥ codeNormMinDist (Finset.univ.image E) / 2`. -/
theorem not_isListDecoder_one_of_half_codeNormMinDist_le
    [Fintype M] {E : M → (ι → A)} (hC : 1 < (Finset.univ.image E).card)
    (heven : Even ((Finset.univ.image E : Set (ι → A)).hammingMinDist)) {p : ℝ}
    (hp : codeNormMinDist (Finset.univ.image E) / 2 ≤ p)
    (D : (ι → A) → (Fin 1 → M)) : ¬ IsListDecoder p E D := by
  refine not_isListDecoder_one_of_sub_half_hammingMinDist_le hC ?_ D
  obtain ⟨r, hr⟩ := heven
  have hsub :
      (Finset.univ.image E : Set (ι → A)).hammingMinDist -
        (Finset.univ.image E : Set (ι → A)).hammingMinDist / 2 = r := by omega
  have hcast : ((Finset.univ.image E : Set (ι → A)).hammingMinDist : ℝ) / 2 = (r : ℝ) := by
    rw [hr]; push_cast; ring
  rw [hsub, ← hcast, ← div_right_comm, ← codeNormMinDist_def]; exact hp

end Section1

/-! ### Section 2: Upper bounds on the rate (Singleton bound and list-decoding rate bound) -/

section Section2

variable {A : Type*}

/-- Prefix coordinate projection `\pi : A^n \to A^\ell` to the first `ℓ` coordinates (`ℓ ≤ n`). -/
def wordProj {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x : Fin n → A) : Fin ℓ → A := fun i ↦ x (Fin.castLE hℓ i)

/-- Defining formula for `wordProj`. -/
theorem wordProj_def {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x : Fin n → A) :
    wordProj hℓ x = fun i ↦ x (Fin.castLE hℓ i) := (rfl)

/-- Pointwise evaluation of `wordProj`. -/
@[simp, grind =]
theorem wordProj_apply {n ℓ : ℕ} (hℓ : ℓ ≤ n) (x : Fin n → A) (i : Fin ℓ) :
    wordProj hℓ x i = x (Fin.castLE hℓ i) := (rfl)

/-- Two words `x, y : Fin n → A` agreeing on their first `ℓ` coordinates differ in at most `n - ℓ`
coordinates. -/
theorem hammingDist_le_sub_of_wordProj_eq [DecidableEq A] {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {x y : Fin n → A} (hxy : wordProj hℓ x = wordProj hℓ y) : hammingDist x y ≤ n - ℓ := by
  let I : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hℓ)
  have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆ Finset.univ \ I := by
    intro i hi; rw [Finset.mem_filter] at hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hiI; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hiI
    exact hi.2 (congrFun hxy j)
  calc hammingDist x y ≤ (Finset.univ \ I).card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset (Fin n)).card - I.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ I)
    _ = n - ℓ := by simp [I]

/-- **Discrete pigeonhole Singleton lemma**: if `(Fintype.card A) ^ ℓ < C.card` for `ℓ ≤ n`, then
`(C : Set (Fin n → A)).hammingMinDist ≤ n - ℓ`. -/
theorem hammingMinDist_le_sub_of_pow_lt_card [Fintype A] [DecidableEq A] {n ℓ : ℕ} (hℓ : ℓ ≤ n)
    {C : Finset (Fin n → A)} (hcard : (Fintype.card A) ^ ℓ < C.card) :
    (C : Set (Fin n → A)).hammingMinDist ≤ n - ℓ := by
  have hlt : (C.image (wordProj hℓ)).card < C.card := by
    calc (C.image (wordProj hℓ)).card
        ≤ (Finset.univ : Finset (Fin ℓ → A)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card A) ^ ℓ := by
          simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
      _ < C.card := hcard
  obtain ⟨x, hx, y, hy, hxy, hproj⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun z hz ↦ Finset.mem_image_of_mem (wordProj hℓ) hz)
  exact (Set.hammingMinDist_le (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy).trans
    (hammingDist_le_sub_of_wordProj_eq hℓ hproj)

/-- **Finite-length Singleton bound**: for any code `C : Finset (Fin n → A)` with `0 < n`,
`1 < Fintype.card A`, and `1 < C.card`, `\delta(C) \le 1 - R(C) + \frac{1}{n}`. -/
theorem singleton_bound_finite [Fintype A] [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (hA : 1 < Fintype.card A) {C : Finset (Fin n → A)} (hC : 1 < C.card) :
    codeNormMinDist C ≤ 1 - codeRate C + 1 / (n : ℝ) := by
  let q := Fintype.card A
  let ℓ := Nat.log q (C.card - 1)
  have hpow_lt : q ^ ℓ < C.card := by
    have hle : q ^ ℓ ≤ C.card - 1 := Nat.pow_log_le_self q (by omega)
    omega
  have hcard_le : C.card ≤ q ^ (ℓ + 1) := by
    have hlt : C.card - 1 < q ^ (ℓ + 1) := Nat.lt_pow_succ_log_self hA (C.card - 1)
    omega
  have hC_le_qn : C.card ≤ q ^ n := by
    calc C.card ≤ (Finset.univ : Finset (Fin n → A)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = q ^ n := by
          simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin, q]
  have hℓ : ℓ ≤ n := ((Nat.pow_lt_pow_iff_right hA).mp (hpow_lt.trans_le hC_le_qn)).le
  have hdist : (C : Set (Fin n → A)).hammingMinDist ≤ n - ℓ :=
    hammingMinDist_le_sub_of_pow_lt_card hℓ hpow_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hA
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (zero_lt_one.trans hC)
  have hlog_self : Real.logb (q : ℝ) (q : ℝ) = 1 := by
    rw [Real.logb, div_self (Real.log_pos hq1).ne']
  have hlog : Real.logb (q : ℝ) (C.card : ℝ) ≤ (ℓ : ℝ) + 1 := by
    have hle : Real.logb (q : ℝ) (C.card : ℝ) ≤ Real.logb (q : ℝ) ((q ^ (ℓ + 1) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le hq1 hC_pos (by exact_mod_cast hcard_le)
    simpa [Nat.cast_pow, Real.logb_pow, hlog_self] using hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdist_real : ((C : Set (Fin n → A)).hammingMinDist : ℝ) ≤ (n : ℝ) - (ℓ : ℝ) := by
    have h1 : ((C : Set (Fin n → A)).hammingMinDist : ℝ) ≤ ((n - ℓ : ℕ) : ℝ) := by
      exact_mod_cast hdist
    rwa [Nat.cast_sub hℓ] at h1
  rw [codeNormMinDist_def, codeRate_def, Fintype.card_fin]
  calc ((C : Set (Fin n → A)).hammingMinDist : ℝ) / (n : ℝ)
      ≤ ((n : ℝ) - Real.logb (q : ℝ) (C.card : ℝ) + 1) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
    _ = 1 - Real.logb (q : ℝ) (C.card : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
        rw [add_div, sub_div, div_self hn_pos.ne']

private lemma singleton_bound_finite_of_rate_le [Fintype A] [DecidableEq A] {n : ℕ} (hn : 0 < n)
    (hA : 1 < Fintype.card A) {C : Finset (Fin n → A)} (hC : 1 < C.card) {R : ℝ}
    (hR : R ≤ codeRate C) : codeNormMinDist C ≤ 1 - R + 1 / (n : ℝ) := by
  have h := singleton_bound_finite hn hA hC; linarith

/-- **Asymptotic Singleton bound**: for any infinite family of codes `C` achieving arbitrarily large
blocklengths `n` with rate at least `R` and distance at least `\delta`, `\delta \le 1 - R`. -/
theorem singleton_bound_asymptotic {R δ : ℝ}
    (hfam : ∃ᶠ n : ℕ in Filter.atTop, ∃ (q : ℕ), 1 < q ∧ ∃ C : Finset (Fin n → Fin q),
      1 < C.card ∧ R ≤ codeRate C ∧ δ ≤ codeNormMinDist C) : δ ≤ 1 - R := by
  by_contra hlt; push Not at hlt
  let ε : ℝ := δ - (1 - R)
  have hε : 0 < ε := sub_pos.mpr hlt
  let N : ℕ := Nat.ceil (1 / ε) + 1
  obtain ⟨n, ⟨q, hq, C, hC, hR, hδ⟩, hnN⟩ :=
    (hfam.and_eventually (Filter.eventually_ge_atTop N)).exists
  have hn_pos : 0 < n := by omega
  have hfin := singleton_bound_finite_of_rate_le hn_pos (by simpa using hq) hC hR
  have hN_gt : 1 / ε < (n : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans_lt (by exact_mod_cast (by omega : Nat.ceil (1 / ε) < n))
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_real]; have := (div_lt_iff₀ hε).mp hN_gt; linarith
  linarith

/-- **Finite-length list-decoding pigeonhole obstruction**: if `0 < q`, `0 ≤ p`, `ℓ ≤ n`,
`(n - ℓ : ℝ) ≤ p * (n : ℝ)`, and `L * q ^ ℓ < q ^ k`, no pair `(E, D)` is a `(p, L)`-list
decoder. -/
theorem not_isListDecoder_of_mul_pow_lt_pow
    {q n k ℓ L : ℕ} {p : ℝ} (hq_pos : 0 < q) (hp0 : 0 ≤ p) (hℓ : ℓ ≤ n)
    (hp : ((n - ℓ : ℕ) : ℝ) ≤ p * (n : ℝ)) (hpow : L * q ^ ℓ < q ^ k)
    (E : (Fin k → Fin q) → (Fin n → Fin q))
    (D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q))) : ¬ IsListDecoder p E D := by
  intro hED
  let f : (Fin k → Fin q) → (Fin ℓ → Fin q) := fun m ↦ wordProj hℓ (E m)
  have hsum_eq : (∑ z : Fin ℓ → Fin q, (Finset.univ.filter fun m ↦ f m = z).card) = q ^ k := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun m _ ↦ Finset.mem_univ (f m))]
    simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
  have hsum_lt : (∑ _z : Fin ℓ → Fin q, L) <
      ∑ z : Fin ℓ → Fin q, (Finset.univ.filter fun m ↦ f m = z).card := by
    rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_comm]
    simp only [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]; exact hpow
  obtain ⟨z, -, hz⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  let r : Fin n → Fin q := fun i ↦ if h : (i : ℕ) < ℓ then z ⟨i, h⟩ else ⟨0, hq_pos⟩
  have hr_proj : wordProj hℓ r = z := by ext j; simp [wordProj, r]
  let S : Finset (Fin k → Fin q) := Finset.univ.filter fun m ↦ f m = z
  let T : Finset (Fin k → Fin q) := Finset.univ.image (D r)
  have hT_lt_S : T.card < S.card := Finset.card_image_le.trans_lt (by simpa using hz)
  obtain ⟨m, hmS, hmT⟩ :=
    Finset.not_subset.mp (fun hsub ↦ (not_le_of_gt hT_lt_S) (Finset.card_le_card hsub))
  have hm_proj : wordProj hℓ (E m) = wordProj hℓ r :=
    ((Finset.mem_filter.mp hmS).2).trans hr_proj.symm
  have hdist : hammingDist (E m) r ≤ n - ℓ := hammingDist_le_sub_of_wordProj_eq hℓ hm_proj
  have hnorm : normHammingDist (E m) r ≤ p := by
    rw [normHammingDist_def, Fintype.card_fin]
    by_cases hn0 : n = 0
    · subst hn0; simpa using hp0
    · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn0)]
      exact (by exact_mod_cast hdist : (hammingDist (E m) r : ℝ) ≤ ((n - ℓ : ℕ) : ℝ)).trans hp
  obtain ⟨l, hl⟩ := (isListDecoder_iff_forall_normHammingDist_le E D).mp hED m r hnorm
  exact hmT (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩)

private lemma sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ 2 * m ^ 2 := by linarith
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma poly_lt_two_pow_linear {C d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C * (n + 1) ^ d < 2 ^ ⌊ε * (n : ℝ)⌋₊ := by
  let B : ℕ := Nat.ceil (1 / ε) + 1
  have hB_pos : 0 < B := by positivity
  have hεB : 1 ≤ ε * (B : ℝ) := by
    have h1 : 1 / ε ≤ (B : ℝ) := (Nat.le_ceil (1 / ε)).trans (by dsimp [B]; push_cast; linarith)
    have := (div_le_iff₀ hε).mp h1; linarith
  let K : ℕ := (d + 1) * B
  have hK_pos : 0 < K := Nat.mul_pos (Nat.succ_pos d) hB_pos
  let A : ℕ := 2 * K
  let m₀ : ℕ := max (max A 4) (C + 1)
  refine ⟨K * m₀, fun n hn ↦ ?_⟩
  let m : ℕ := n / K
  have hm0 : m₀ ≤ m := (Nat.le_div_iff_mul_le hK_pos).mpr (by simpa [mul_comm] using hn)
  have hm4 : 4 ≤ m := (le_trans (le_max_right A 4) (le_max_left _ _)).trans hm0
  have hmA : A ≤ m := (le_trans (le_max_left A 4) (le_max_left _ _)).trans hm0
  have hmC : C + 1 ≤ m := (le_max_right _ _).trans hm0
  have hn_lt : n + 1 ≤ A * m := by
    have hdiv : n < K * (m + 1) := Nat.lt_mul_div_succ n hK_pos
    have h2 : K * (m + 1) ≤ 2 * K * m := by nlinarith
    dsimp only [A]; omega
  have hAm_le : A * m ≤ 2 ^ m :=
    (Nat.mul_le_mul_right m hmA).trans ((sq m).symm ▸ sq_le_two_pow hm4)
  have hC_lt : C < 2 ^ m := by have := m.lt_two_pow_self; omega
  have hdm_le : (d + 1) * m ≤ ⌊ε * (n : ℝ)⌋₊ := by
    apply Nat.le_floor
    have hKm : ((d + 1) * B * m : ℕ) ≤ n := by
      have := Nat.div_mul_le_self n K
      simpa [m, K, mul_comm, mul_left_comm, mul_assoc] using this
    have hKm_real : (((d + 1) * m : ℕ) : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
      have : (((d + 1) * B * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKm
      push_cast at this ⊢; linarith
    calc (((d + 1) * m : ℕ) : ℝ) = (((d + 1) * m : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ (((d + 1) * m : ℕ) : ℝ) * (ε * (B : ℝ)) :=
          mul_le_mul_of_nonneg_left hεB (Nat.cast_nonneg _)
      _ = ε * ((((d + 1) * m : ℕ) : ℝ) * (B : ℝ)) := by ring
      _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hKm_real hε.le
  calc C * (n + 1) ^ d
      < 2 ^ m * (n + 1) ^ d := Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.succ_pos n))
    _ ≤ 2 ^ m * (2 ^ m) ^ d :=
        Nat.mul_le_mul_left (2 ^ m) (Nat.pow_le_pow_left (hn_lt.trans hAm_le) d)
    _ = 2 ^ ((d + 1) * m) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ ⌊ε * (n : ℝ)⌋₊ := Nat.pow_le_pow_right (by omega) hdm_le

/-- **Upper bound on the error-correction fraction for list decoding**: if `0 ≤ p ≤ 1`,
`IsPolyBounded L`, `∀ n, 2 ≤ q n`, and `HasCodingScheme R p (q n) n (L n)` holds for infinitely
many blocklengths `n`, then `p ≤ 1 - R`. -/
theorem listDecoding_error_fraction_le_one_sub_rate
    {R p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q L : ℕ → ℕ} (hq : ∀ n : ℕ, 2 ≤ q n) (hL : IsPolyBounded L)
    (hfam : ∃ᶠ n : ℕ in Filter.atTop, HasCodingScheme R p (q n) n (L n)) : p ≤ 1 - R := by
  by_contra hgt; push Not at hgt
  let ε : ℝ := R - (1 - p)
  have hε : 0 < ε := by dsimp only [ε]; linarith
  rw [isPolyBounded_def] at hL
  obtain ⟨C, d, hLCd⟩ := hL
  obtain ⟨N₁, hN₁⟩ := poly_lt_two_pow_linear (C := C) (d := d) (ε := ε / 2) (half_pos hε)
  let N₂ : ℕ := Nat.ceil (4 / ε) + 1
  obtain ⟨n, hs, hn_max⟩ :=
    (hfam.and_eventually (Filter.eventually_ge_atTop (max N₁ N₂))).exists
  rw [hasCodingScheme_def] at hs
  obtain ⟨s⟩ := hs
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn_max
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn_max
  let ℓ : ℕ := Nat.ceil ((1 - p) * (n : ℝ))
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hℓ_le_n : ℓ ≤ n := by rw [Nat.ceil_le]; nlinarith
  have h_sub_le : ((n - ℓ : ℕ) : ℝ) ≤ p * (n : ℝ) := by
    rw [Nat.cast_sub hℓ_le_n]; have := Nat.le_ceil ((1 - p) * (n : ℝ)); linarith
  have hε_half_n : 2 ≤ (ε / 2) * (n : ℝ) := by
    have h1 : 4 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil (4 / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (4 / ε) ≤ n))
    have := (div_le_iff₀ hε).mp h1; linarith
  let m : ℕ := ⌊(ε / 2) * (n : ℝ)⌋₊
  have hℓ_add_m_le_k : ℓ + m ≤ s.k := by
    have hℓ_lt : (ℓ : ℝ) < (1 - p) * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hp1) hn_nonneg)
    have hm_le : (m : ℝ) ≤ (ε / 2) * (n : ℝ) := Nat.floor_le (by positivity)
    have hR_eq : R * (n : ℝ) = (1 - p) * (n : ℝ) + (ε / 2) * (n : ℝ) + (ε / 2) * (n : ℝ) := by
      dsimp only [ε]; ring
    have h_lt_k : ((ℓ + m : ℕ) : ℝ) < (s.k : ℝ) := by push_cast; linarith [s.hR]
    exact (Nat.cast_lt.mp h_lt_k).le
  have hL_lt : L n < 2 ^ m := (hLCd n).trans_lt (hN₁ n hn₁)
  have hq_pos : 0 < q n := by linarith [hq n]
  have hpow : L n * (q n) ^ ℓ < (q n) ^ s.k := by
    calc L n * (q n) ^ ℓ
        < 2 ^ m * (q n) ^ ℓ := Nat.mul_lt_mul_of_pos_right hL_lt (Nat.pow_pos hq_pos)
      _ ≤ (q n) ^ m * (q n) ^ ℓ :=
          Nat.mul_le_mul_right ((q n) ^ ℓ) (Nat.pow_le_pow_left (hq n) m)
      _ = (q n) ^ (ℓ + m) := by rw [← pow_add, add_comm]
      _ ≤ (q n) ^ s.k := Nat.pow_le_pow_right hq_pos hℓ_add_m_le_k
  exact not_isListDecoder_of_mul_pow_lt_pow hq_pos hp0 hℓ_le_n h_sub_le hpow s.E s.D
    s.isListDecoder

end Section2

/-! ### Section 3: The Reed–Solomon codes -/

section Section3

/-- The **Reed–Solomon message polynomial** `P_m(X) = \sum_{i = 0}^{k - 1} m_i X^i \in F[X]`. -/
def rsMsgPoly {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (m i) * Polynomial.X ^ (i : ℕ)

/-- Defining sum formula for `rsMsgPoly`. -/
theorem rsMsgPoly_def {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) :
    rsMsgPoly m = ∑ i : Fin k, Polynomial.C (m i) * Polynomial.X ^ (i : ℕ) := (rfl)

/-- Coefficient formula for `rsMsgPoly m`. -/
@[simp, grind =]
theorem coeff_rsMsgPoly {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) (j : ℕ) :
    (rsMsgPoly m).coeff j = if h : j < k then m ⟨j, h⟩ else 0 := by
  have hsum : (rsMsgPoly m).coeff j =
      ∑ i : Fin k, (Polynomial.C (m i) * Polynomial.X ^ (i : ℕ)).coeff j := by simp [rsMsgPoly]
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hij; have hne : j ≠ (i : ℕ) := fun heq ↦ hij (Fin.ext heq.symm); simp [hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : j ≠ (i : ℕ) := fun heq ↦ h (heq ▸ i.isLt); simp [hne]

/-- For `i : Fin k`, the `i`-th coefficient of `rsMsgPoly m` is `m i`. -/
theorem coeff_rsMsgPoly_fin {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) (i : Fin k) :
    (rsMsgPoly m).coeff (i : ℕ) = m i := by simp [i.isLt]

/-- Pointwise evaluation formula `(rsMsgPoly m).eval a = ∑ i : Fin k, m i * a ^ (i : ℕ)`. -/
@[simp, grind =]
theorem eval_rsMsgPoly {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) (a : F) :
    (rsMsgPoly m).eval a = ∑ i : Fin k, m i * a ^ (i : ℕ) := by
  change (Polynomial.eval₂AddMonoidHom (RingHom.id F) a) (rsMsgPoly m) = _
  rw [rsMsgPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Polynomial.C (m i) * Polynomial.X ^ (i : ℕ)).eval a = m i * a ^ (i : ℕ)
  rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- Every message polynomial `rsMsgPoly m` belongs to `Polynomial.degreeLT F k`. -/
theorem rsMsgPoly_mem_degreeLT {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) :
    rsMsgPoly m ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj; simp [not_lt.mpr hj]

/-- The message-to-polynomial map `rsMsgPoly` is injective. -/
theorem rsMsgPoly_injective {F : Type*} [Semiring F] (k : ℕ) :
    Function.Injective (rsMsgPoly (F := F) (k := k)) := by
  intro m₁ m₂ h; ext i; simpa using congrArg (fun p : Polynomial F ↦ p.coeff (i : ℕ)) h

/-- Every `p ∈ Polynomial.degreeLT F k` is `rsMsgPoly (fun i : Fin k ↦ p.coeff i)`. -/
theorem rsMsgPoly_surjective_degreeLT {F : Type*} [Semiring F] {k : ℕ}
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLT F k) :
    rsMsgPoly (fun i : Fin k ↦ p.coeff (i : ℕ)) = p := by
  ext j; rw [coeff_rsMsgPoly]
  split_ifs with hj
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp hp).trans_le (Nat.cast_le.mpr (not_lt.mp hj)))).symm

/-- The **Reed–Solomon encoding function**
`E^{\mathrm{RS}}_{k, n, F, S} : (Fin k → F) → (S → F)`. -/
def rsEncode {F : Type*} [Semiring F] (S : Finset F) (k : ℕ) (m : Fin k → F) : S → F :=
  fun a ↦ (rsMsgPoly m).eval a.1

/-- Defining equation for `rsEncode`. -/
theorem rsEncode_def {F : Type*} [Semiring F] (S : Finset F) (k : ℕ) (m : Fin k → F) :
    rsEncode S k m = fun a : S ↦ (rsMsgPoly m).eval a.1 := (rfl)

/-- Pointwise evaluation of `rsEncode S k m` at `a : S`. -/
@[simp, grind =]
theorem rsEncode_apply {F : Type*} [Semiring F] (S : Finset F) (k : ℕ)
    (m : Fin k → F) (a : S) : rsEncode S k m a = (rsMsgPoly m).eval a.1 := (rfl)

/-- Over a field `F`, `rsEncode S k m` agrees with `TauCeti.grsEvalLinearMap (fun a : S ↦ a.1) 1 k`
applied to `⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m⟩`. -/
theorem rsEncode_eq_grsEvalLinearMap {F : Type*} [Field F] (S : Finset F) (k : ℕ)
    (m : Fin k → F) :
    rsEncode S k m =
      TauCeti.grsEvalLinearMap (fun a : S ↦ a.1) 1 k ⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m⟩ := by
  ext a; simp

/-- The **Reed–Solomon code** `C^{\mathrm{RS}}_{k, n, F, S} \subseteq (S → F)`. -/
def rsCode {F : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    (S : Finset F) (k : ℕ) : Finset (S → F) := Finset.univ.image (rsEncode S k)

/-- Defining equation for `rsCode`. -/
theorem rsCode_def {F : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    (S : Finset F) (k : ℕ) : rsCode S k = Finset.univ.image (rsEncode S k) := (rfl)

/-- Membership in `rsCode S k` is equivalent to being `rsEncode S k m` for some `m : Fin k → F`. -/
@[simp, grind =]
theorem mem_rsCode {F : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} {c : S → F} :
    c ∈ rsCode S k ↔ ∃ m : Fin k → F, rsEncode S k m = c := by simp [rsCode]

/-- Bridge theorem identifying membership in `(rsCode S k : Set (S → F))` with membership in
`TauCeti.reedSolomonCode (fun a : S ↦ a.1) k`. -/
theorem mem_coe_rsCode_iff_mem_reedSolomonCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} {c : S → F} :
    c ∈ (rsCode S k : Set (S → F)) ↔ c ∈ TauCeti.reedSolomonCode (fun a : S ↦ a.1) k := by
  rw [Finset.mem_coe, mem_rsCode, TauCeti.mem_reedSolomonCode]
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨f, hf, hfc⟩
  refine ⟨fun i : Fin k ↦ f.coeff (i : ℕ), funext fun a ↦ ?_⟩
  rw [rsEncode_apply, rsMsgPoly_surjective_degreeLT hf, hfc a]

/-- When `k ≤ S.card`, the Reed–Solomon encoder `rsEncode S k` over a field `F` is injective. -/
theorem rsEncode_injective {F : Type*} [Field F] {S : Finset F} {k : ℕ} (hk : k ≤ S.card) :
    Function.Injective (rsEncode S k) := by
  intro m₁ m₂ h
  have hinj := TauCeti.injective_grsEvalLinearMap (α := fun a : S ↦ a.1)
    Subtype.val_injective 1 (by simpa using hk)
  rw [rsEncode_eq_grsEvalLinearMap, rsEncode_eq_grsEvalLinearMap] at h
  exact rsMsgPoly_injective k (congrArg Subtype.val (hinj h))

/-- When `k ≤ S.card`, `rsCode S k` has exact cardinality `(Fintype.card F) ^ k`. -/
@[simp]
theorem card_rsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk : k ≤ S.card) : (rsCode S k).card = (Fintype.card F) ^ k := by
  rw [rsCode, Finset.card_image_of_injective _ (rsEncode_injective hk), Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- When `k ≤ S.card`, `rsCode S k` has rate `k / S.card`. -/
@[simp]
theorem codeRate_rsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk : k ≤ S.card) :
    codeRate (rsCode S k) = (k : ℝ) / (S.card : ℝ) := by
  simpa [rsCode] using codeRate_image_of_injective (rsEncode_injective hk) Fintype.one_lt_card

/-- Distinct messages `m ≠ m'` (`k ≤ S.card`) have encodings differing on at least
`S.card - k + 1` points of `S`. -/
theorem sub_add_one_le_hammingDist_rsEncode {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk : k ≤ S.card) {m m' : Fin k → F} (hmm' : m ≠ m') :
    S.card - k + 1 ≤ hammingDist (rsEncode S k m) (rsEncode S k m') := by
  have hk1 : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    subst hk_eq; exact hmm' (Subsingleton.elim m m')
  let f : Polynomial.degreeLT F k := ⟨rsMsgPoly m, rsMsgPoly_mem_degreeLT m⟩
  let f' : Polynomial.degreeLT F k := ⟨rsMsgPoly m', rsMsgPoly_mem_degreeLT m'⟩
  have hff' : f - f' ≠ 0 := fun h0 ↦
    hmm' (rsMsgPoly_injective k (congrArg Subtype.val (sub_eq_zero.mp h0)))
  have hwt := TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap
    (α := fun a : S ↦ a.1) Subtype.val_injective 1 hk1 (by simpa using hk) hff'
  have hdist_norm : hammingNorm (rsEncode S k m - rsEncode S k m') =
      hammingDist (rsEncode S k m) (rsEncode S k m') := by
    simp [hammingNorm, hammingDist, sub_eq_zero]
  rwa [map_sub, ← rsEncode_eq_grsEvalLinearMap, ← rsEncode_eq_grsEvalLinearMap,
    hdist_norm, Fintype.card_coe] at hwt

/-- Distinct messages `m ≠ m'` (`1 ≤ k ≤ S.card`) have normalized Hamming distance at least
`1 - k / S.card + 1 / S.card`. -/
theorem normHammingDist_rsEncode_ge {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.card) {m m' : Fin k → F} (hmm' : m ≠ m') :
    1 - (k : ℝ) / (S.card : ℝ) + 1 / (S.card : ℝ) ≤
      normHammingDist (rsEncode S k m) (rsEncode S k m') := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hdist : ((S.card - k + 1 : ℕ) : ℝ) ≤ (hammingDist (rsEncode S k m) (rsEncode S k m') : ℝ) :=
    by exact_mod_cast sub_add_one_le_hammingDist_rsEncode hk hmm'
  rw [normHammingDist_def, Fintype.card_coe]
  calc 1 - (k : ℝ) / (S.card : ℝ) + 1 / (S.card : ℝ)
      = ((S.card - k + 1 : ℕ) : ℝ) / (S.card : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one, add_div, sub_div, div_self hS_pos.ne']
    _ ≤ (hammingDist (rsEncode S k m) (rsEncode S k m') : ℝ) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right hdist hS_pos.le

/-- When `1 ≤ k ≤ S.card`, `((rsCode S k : Set (S → F)).hammingMinDist) = S.card - k + 1`. -/
@[simp]
theorem hammingMinDist_rsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.card) :
    (rsCode S k : Set (S → F)).hammingMinDist = S.card - k + 1 := by
  have hset : (rsCode S k : Set (S → F)) =
      (TauCeti.reedSolomonCode (fun a : S ↦ a.1) k : Set (S → F)) := by
    ext c
    exact mem_coe_rsCode_iff_mem_reedSolomonCode
  rw [hset]
  simpa [Fintype.card_coe] using
    TauCeti.hammingMinDist_reedSolomonCode (α := fun a : S ↦ a.1)
      Subtype.val_injective hk1 (by simpa [Fintype.card_coe] using hk)

/-- **Minimum distance of Reed–Solomon codes**: for `1 ≤ k ≤ S.card`,
`\delta(C^{\mathrm{RS}}) = 1 - k / S.card + 1 / S.card`. -/
@[simp]
theorem codeNormMinDist_rsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.card) :
    codeNormMinDist (rsCode S k) = 1 - (k : ℝ) / (S.card : ℝ) + 1 / (S.card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  rw [codeNormMinDist_def, hammingMinDist_rsCode hk1 hk, Fintype.card_coe, Nat.cast_add,
    Nat.cast_sub hk, Nat.cast_one, add_div, sub_div, div_self hS_pos.ne']

/-- Reed–Solomon codes achieve the finite-length Singleton bound `singleton_bound_finite` with
equality: `\delta(C^{\mathrm{RS}}) = 1 - R(C^{\mathrm{RS}}) + 1 / |S|`. -/
theorem codeNormMinDist_rsCode_eq_one_sub_codeRate_add
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.card) :
    codeNormMinDist (rsCode S k) = 1 - codeRate (rsCode S k) + 1 / (S.card : ℝ) := by
  rw [codeNormMinDist_rsCode hk1 hk, codeRate_rsCode hk]

/-- **Unique polynomial recovery up to `(S.card - k) / 2` errors**: for `r : S → F` and
`p₁, p₂ ∈ Polynomial.degreeLT F k` (`k ≤ S.card`), if both disagree with `r` on at most
`(S.card - k) / 2` points of `S`, then `p₁ = p₂`. -/
theorem rs_unique_poly_of_disagree_le_half {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk : k ≤ S.card) (r : S → F)
    {p₁ p₂ : Polynomial F} (hp₁ : p₁ ∈ Polynomial.degreeLT F k)
    (hp₂ : p₂ ∈ Polynomial.degreeLT F k)
    (h₁ : ((S.attach.filter fun a ↦ p₁.eval a.1 ≠ r a).card : ℝ) ≤
      ((S.card : ℝ) - (k : ℝ)) / 2)
    (h₂ : ((S.attach.filter fun a ↦ p₂.eval a.1 ≠ r a).card : ℝ) ≤
      ((S.card : ℝ) - (k : ℝ)) / 2) : p₁ = p₂ := by
  by_contra hne
  let m₁ : Fin k → F := fun i ↦ p₁.coeff (i : ℕ)
  let m₂ : Fin k → F := fun i ↦ p₂.coeff (i : ℕ)
  have hm₁ : rsMsgPoly m₁ = p₁ := rsMsgPoly_surjective_degreeLT hp₁
  have hm₂ : rsMsgPoly m₂ = p₂ := rsMsgPoly_surjective_degreeLT hp₂
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (hm₁.symm.trans ((congrArg rsMsgPoly h).trans hm₂))
  have hcard1 :
      (S.attach.filter fun a ↦ p₁.eval a.1 ≠ r a).card = hammingDist (rsEncode S k m₁) r := by
    simp only [hammingDist, rsEncode_apply, hm₁, Finset.univ_eq_attach]
  have hcard2 :
      (S.attach.filter fun a ↦ p₂.eval a.1 ≠ r a).card = hammingDist (rsEncode S k m₂) r := by
    simp only [hammingDist, rsEncode_apply, hm₂, Finset.univ_eq_attach]
  rw [hcard1] at h₁; rw [hcard2] at h₂
  have htri : (hammingDist (rsEncode S k m₁) (rsEncode S k m₂) : ℝ) ≤
      (hammingDist (rsEncode S k m₁) r : ℝ) + (hammingDist (rsEncode S k m₂) r : ℝ) := by
    rw [hammingDist_comm (rsEncode S k m₂) r]
    exact_mod_cast hammingDist_triangle (rsEncode S k m₁) r (rsEncode S k m₂)
  have hlb : (S.card : ℝ) - (k : ℝ) + 1 ≤
      (hammingDist (rsEncode S k m₁) (rsEncode S k m₂) : ℝ) := by
    have hcast : ((S.card - k + 1 : ℕ) : ℝ) = (S.card : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
    rw [← hcast]; exact_mod_cast sub_add_one_le_hammingDist_rsEncode hk hm_ne
  linarith

/-- For any `r : S → F` and `k ≤ S.card`, at most one `m : Fin k → F` satisfies
`(hammingDist (rsEncode S k m) r : ℝ) ≤ (S.card - k) / 2`. -/
theorem rs_unique_msg_of_hammingDist_le {F : Type*} [Field F] [DecidableEq F]
    {S : Finset F} {k : ℕ} (hk : k ≤ S.card) (r : S → F) {m₁ m₂ : Fin k → F}
    (h₁ : (hammingDist (rsEncode S k m₁) r : ℝ) ≤ ((S.card : ℝ) - (k : ℝ)) / 2)
    (h₂ : (hammingDist (rsEncode S k m₂) r : ℝ) ≤ ((S.card : ℝ) - (k : ℝ)) / 2) : m₁ = m₂ :=
  rsMsgPoly_injective k (rs_unique_poly_of_disagree_le_half hk r
    (rsMsgPoly_mem_degreeLT m₁) (rsMsgPoly_mem_degreeLT m₂)
    (by simpa [hammingDist, Finset.univ_eq_attach] using h₁)
    (by simpa [hammingDist, Finset.univ_eq_attach] using h₂))

/-- Every Reed–Solomon encoder `rsEncode S k` (`1 ≤ k ≤ S.card`) admits a unique-decoding (`L = 1`)
scheme correcting up to a `(1 - k / S.card) / 2` fraction of errors. -/
theorem rs_exists_unique_decoder {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.card) :
    ∃ D : (S → F) → (Fin 1 → (Fin k → F)),
      IsListDecoder ((1 - (k : ℝ) / (S.card : ℝ)) / 2) (rsEncode S k) D := by
  classical
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  let p : ℝ := (1 - (k : ℝ) / (S.card : ℝ)) / 2
  have hle_iff : ∀ (m : Fin k → F) (r : S → F),
      normHammingDist (rsEncode S k m) r ≤ p →
        (hammingDist (rsEncode S k m) r : ℝ) ≤ ((S.card : ℝ) - (k : ℝ)) / 2 := by
    intro m r hmr
    rw [normHammingDist_def, Fintype.card_coe, div_le_iff₀ hS_pos] at hmr
    have hp_mul : p * (S.card : ℝ) = ((S.card : ℝ) - (k : ℝ)) / 2 := by
      dsimp only [p]
      calc ((1 - (k : ℝ) / (S.card : ℝ)) / 2) * (S.card : ℝ)
          = ((1 - (k : ℝ) / (S.card : ℝ)) * (S.card : ℝ)) / 2 := by ring
        _ = ((S.card : ℝ) - (k : ℝ)) / 2 := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hS_pos.ne']
    linarith
  let D : (S → F) → (Fin 1 → (Fin k → F)) := fun r _ ↦
    if h : ∃ m : Fin k → F, normHammingDist (rsEncode S k m) r ≤ p then Classical.choose h else 0
  refine ⟨D, (isListDecoder_iff_forall_normHammingDist_le (rsEncode S k) D).mpr fun m r hmr ↦
    ⟨0, ?_⟩⟩
  dsimp only [D]
  split_ifs with hex
  · exact rs_unique_msg_of_hammingDist_le hk r
      (hle_iff _ r (Classical.choose_spec hex)) (hle_iff m r hmr)
  · exact False.elim (hex ⟨m, hmr⟩)

end Section3

/-! ### Concrete intended-domain Reed–Solomon and coding-scheme witnesses over `ZMod 5` -/

section ConcreteWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The `[5, 3, 3]_5` Reed–Solomon code over `ZMod 5` has `5^3 = 125` codewords. -/
theorem card_rsCode_zmod_five : (rsCode (Finset.univ : Finset (ZMod 5)) 3).card = 125 := by
  rw [card_rsCode (by decide)]; decide

/-- The `[5, 3, 3]_5` Reed–Solomon code over `ZMod 5` has rate `3 / 5`. -/
theorem codeRate_rsCode_zmod_five :
    codeRate (rsCode (Finset.univ : Finset (ZMod 5)) 3) = 3 / 5 := by
  have h := codeRate_rsCode (F := ZMod 5) (S := Finset.univ) (k := 3) (by decide)
  norm_num [Finset.card_univ, ZMod.card] at h ⊢

/-- The `[5, 3, 3]_5` Reed–Solomon code over `ZMod 5` has minimum Hamming distance `3`. -/
theorem hammingMinDist_rsCode_zmod_five :
    (rsCode (Finset.univ : Finset (ZMod 5)) 3 :
      Set (↥(Finset.univ : Finset (ZMod 5)) → ZMod 5)).hammingMinDist = 3 := by
  rw [hammingMinDist_rsCode (by decide) (by decide)]; decide

/-- The `[5, 3, 3]_5` Reed–Solomon code over `ZMod 5` has normalized minimum distance `3 / 5`. -/
theorem codeNormMinDist_rsCode_zmod_five :
    codeNormMinDist (rsCode (Finset.univ : Finset (ZMod 5)) 3) = 3 / 5 := by
  have h := codeNormMinDist_rsCode (F := ZMod 5) (S := Finset.univ) (k := 3)
    (by decide) (by decide)
  norm_num [Finset.card_univ, ZMod.card] at h ⊢

/-- Intended-domain witness: the `[5, 3, 3]_5` Reed–Solomon code yields a `(3/5, 1/5, 5, 1)`-coding
scheme of blocklength `5`. -/
theorem hasCodingScheme_rs_zmod_five : HasCodingScheme (3 / 5) (1 / 5) 5 5 1 := by
  rw [nonempty_codingScheme_iff (A := ZMod 5) (by decide)]
  obtain ⟨D, hD⟩ := rs_exists_unique_decoder (S := (Finset.univ : Finset (ZMod 5))) (k := 3)
    (by decide) (by decide)
  have hp : ((1 - ((3 : ℕ) : ℝ) / ((Finset.univ : Finset (ZMod 5)).card : ℝ)) / 2) = 1 / 5 := by
    norm_num [Finset.card_univ, ZMod.card]
  rw [hp] at hD
  let e : Fin 5 ≃ (Finset.univ : Finset (ZMod 5)) :=
    (Fintype.equivFinOfCardEq (by decide)).symm
  let E' : (Fin 3 → ZMod 5) → (Fin 5 → ZMod 5) :=
    fun m i ↦ rsEncode (Finset.univ : Finset (ZMod 5)) 3 m (e i)
  let D' : (Fin 5 → ZMod 5) → (Fin 1 → (Fin 3 → ZMod 5)) :=
    fun y ↦ D (fun a ↦ y (e.symm a))
  refine ⟨3, by omega, by norm_num, E', D', (isListDecoder_iff_forall_normHammingDist_le E' D').mpr
    fun m y hmy ↦ ?_⟩
  have heq := normHammingDist_comp_equiv e.symm (Equiv.refl (ZMod 5)) (E' m) y
  dsimp only [E', Equiv.refl_apply] at heq; simp only [Equiv.apply_symm_apply] at heq
  exact (isListDecoder_iff_forall_normHammingDist_le _ _).mp hD m (fun a ↦ y (e.symm a))
    (heq.symm ▸ hmy)

end ConcreteWitnesses

end Papers.arxiv_2512_06478
