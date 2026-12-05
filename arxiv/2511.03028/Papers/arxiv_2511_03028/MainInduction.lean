module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Divisibility Lemma, Induction Step, and Rank-One Case (`arXiv:2511.03028`)

Establishes the pigeonhole mod-3 row-divisibility lemma for `5 × 2` integer matrices, the
induction step reducing `(m + 1) × 2` matrices (`m ≥ 5`) to `m × 2` matrices by merging the last
two rows with `+` and `-`, the full induction wrapper from the `5 × 2` base case, and the
rank-one case of the main conjecture, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».exists_row_div_three_or_sum_sub_div_three`
- `Papers.«arxiv-2511.03028».sacgChromaticNumber_eq_three_step`
- `Papers.«arxiv-2511.03028».sacgChromaticNumber_eq_three_of_ge_five_of_base`
- `Papers.«arxiv-2511.03028».mainConjecture_rank_one`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Remark for `r = 1`, Lemma 3.1 (`rowdiv3`), and Section 3.2
  inductive step for `m > 5`.
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Mod-3 Row Divisibility Pigeonhole Lemma -/

private def zmod3Bucket (p : ZMod 3 × ZMod 3) : Fin 4 :=
  if p.2 = 0 then 0 else if p.1 = 0 then 1 else if p.1 = p.2 then 2 else 3

private lemma zmod3_pair_eq_or_neg :
    ∀ p q : ZMod 3 × ZMod 3,
      p ≠ (0, 0) → q ≠ (0, 0) → zmod3Bucket p = zmod3Bucket q →
        p = q ∨ p = (-q.1, -q.2) := by
  decide

/-- In any `5 × 2` integer matrix, either some row is divisible by `3`, or there exist two
distinct rows `r_i, r_j` and a sign `ε ∈ {1, -1}` such that `r_i + ε • r_j` is divisible by `3`. -/
theorem exists_row_div_three_or_sum_sub_div_three (M : Matrix (Fin 5) (Fin 2) ℤ) :
    RowDivBy M 3 ∨
      ∃ (i j : Fin 5) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
        ∀ k : Fin 2, (3 : ℤ) ∣ M i k + ε * M j k := by
  by_cases hdiv : RowDivBy M 3
  · exact Or.inl hdiv
  · right
    let r : Fin 5 → ZMod 3 × ZMod 3 := fun i => ((M i 0 : ZMod 3), (M i 1 : ZMod 3))
    have hne0 : ∀ i : Fin 5, r i ≠ (0, 0) := by
      intro i hi
      apply hdiv
      rw [rowDivBy_iff]
      refine ⟨i, fun k => ?_⟩
      have h0 : (M i 0 : ZMod 3) = 0 := congr_arg Prod.fst hi
      have h1 : (M i 1 : ZMod 3) = 0 := congr_arg Prod.snd hi
      fin_cases k
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (M i 0) 3).mp h0
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (M i 1) 3).mp h1
    have hcard : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by decide
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 5 => zmod3Bucket (r i)) hcard with
      ⟨i, j, hij, hbuck⟩
    rcases zmod3_pair_eq_or_neg (r i) (r j) (hne0 i) (hne0 j) hbuck with heq | hneg
    · refine ⟨i, j, -1, hij, Or.inr rfl, fun k => ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      fin_cases k
      · have h0 : (M i 0 : ZMod 3) = (M j 0 : ZMod 3) := congr_arg Prod.fst heq
        push_cast
        rw [h0]
        ring
      · have h1 : (M i 1 : ZMod 3) = (M j 1 : ZMod 3) := congr_arg Prod.snd heq
        push_cast
        rw [h1]
        ring
    · refine ⟨i, j, 1, hij, Or.inl rfl, fun k => ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      fin_cases k
      · have h0 : (M i 0 : ZMod 3) = -(M j 0 : ZMod 3) := congr_arg Prod.fst hneg
        push_cast
        rw [h0]
        ring
      · have h1 : (M i 1 : ZMod 3) = -(M j 1 : ZMod 3) := congr_arg Prod.snd hneg
        push_cast
        rw [h1]
        ring

/-! ### Induction Step for `(m + 1) × 2` Matrices (`m ≥ 5`) -/

private def mergeLastTwo {m : ℕ} (hm : 1 ≤ m) (M : Matrix (Fin (m + 1)) (Fin 2) ℤ) (ε : ℤ) :
    Matrix (Fin m) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i.val = m - 1 then M ⟨m - 1, by omega⟩ j + ε * M ⟨m, by omega⟩ j
    else M i.castSucc j

private lemma sacgHom_mergeLastTwo {m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin (m + 1)) (Fin 2) ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    SACGHom M (mergeLastTwo hm M ε) := by
  let k₁ : Fin m := ⟨m - 1, by omega⟩
  have hk₁ : (Fin.last m).succAbove k₁ = ⟨m - 1, by omega⟩ := by
    ext
    simp [Fin.succAbove_last, k₁]
  refine sacgHom_collapseRows M (mergeLastTwo hm M ε) k₁ hk₁ ε hε ?_ ?_
  · intro j
    have hlast : Fin.last m = ⟨m, by omega⟩ := rfl
    simp [mergeLastTwo, k₁, hlast]
  · intro k hk j
    have hne : k.val ≠ m - 1 := fun h => hk (Fin.ext h)
    simp [mergeLastTwo, hne, Fin.succAbove_last]

private lemma sacgChromaticNumber_eq_three_of_hom_ih {m : ℕ} (hm : 5 ≤ m)
    (ih : ∀ M' : Matrix (Fin m) (Fin 2) ℤ,
      ¬ HasZeroRow M' → ¬ SACGBipartite M' → ¬ SACGLoop M' → SACGChromaticNumber M' = 3)
    {M : Matrix (Fin (m + 1)) (Fin 2) ℤ} {M' : Matrix (Fin m) (Fin 2) ℤ}
    (hnb : ¬ SACGBipartite M) (hhom : SACGHom M M')
    (hnz' : ¬ HasZeroRow M') (hnl' : ¬ SACGLoop M') :
    SACGChromaticNumber M = 3 := by
  apply sacgChromaticNumber_eq_three_of_le_three (by omega) hnb
  apply le_trans (sacgChromaticNumber_le_of_hom hhom)
  by_cases hb' : SACGBipartite M'
  · rw [sacgChromaticNumber_eq_two_of_bipartite (by omega) hb']
    decide
  · rw [ih M' hnz' hb' hnl']

private lemma step_of_mergeLastTwo_hasZeroRow {m : ℕ} (hm : 5 ≤ m)
    (ih : ∀ M' : Matrix (Fin m) (Fin 2) ℤ,
      ¬ HasZeroRow M' → ¬ SACGBipartite M' → ¬ SACGLoop M' → SACGChromaticNumber M' = 3)
    (M : Matrix (Fin (m + 1)) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hz : HasZeroRow (mergeLastTwo (by omega) M ε)) :
    SACGChromaticNumber M = 3 := by
  have hm1 : 1 ≤ m := by omega
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε' : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  let penult : Fin (m + 1) := ⟨m - 1, by omega⟩
  let lastM1 : Fin (m + 1) := ⟨m, by omega⟩
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hrel : ∀ j : Fin 2, M lastM1 j = -ε * M penult j := by
    rw [hasZeroRow_iff] at hz
    rcases hz with ⟨i, hi⟩
    by_cases him : i.val = m - 1
    · intro j
      have h0 : M penult j + ε * M lastM1 j = 0 := by
        simpa [mergeLastTwo, him, penult, lastM1] using hi j
      calc M lastM1 j = (ε * ε) * M lastM1 j := by rw [hεsq, one_mul]
        _ = ε * (ε * M lastM1 j) := by ring
        _ = ε * (-M penult j) := by rw [show ε * M lastM1 j = -M penult j by omega]
        _ = -ε * M penult j := by ring
    · exfalso
      apply hnz
      rw [hasZeroRow_iff]
      refine ⟨i.castSucc, fun j => ?_⟩
      simpa [mergeLastTwo, him] using hi j
  let M' := mergeLastTwo hm1 M (-ε)
  have hM'_last : ∀ j : Fin 2, M' lastM j = 2 * M penult j := fun j => by
    have hr := hrel j
    simp only [M', mergeLastTwo, Matrix.of_apply, lastM, ↓reduceIte]
    change M penult j + -ε * M lastM1 j = 2 * M penult j
    calc M penult j + -ε * M lastM1 j
        = M penult j + -ε * (-ε * M penult j) := by rw [hr]
      _ = M penult j + (ε * ε) * M penult j := by ring
      _ = 2 * M penult j := by rw [hεsq]; ring
  have hnz' : ¬ HasZeroRow M' := by
    rw [hasZeroRow_iff]
    rintro ⟨i, hi⟩
    by_cases him : i.val = m - 1
    · have hi_eq : i = lastM := Fin.ext him
      apply hnz
      rw [hasZeroRow_iff]
      refine ⟨penult, fun j => ?_⟩
      have h2 := hi j
      rw [hi_eq, hM'_last] at h2
      omega
    · apply hnz
      rw [hasZeroRow_iff]
      refine ⟨i.castSucc, fun j => ?_⟩
      simpa [M', mergeLastTwo, him] using hi j
  have hnl' : ¬ SACGLoop M' := by
    rw [sacgLoop_iff_exists_coeff]
    rintro ⟨i₀, c, hc⟩
    have hlast := hc lastM
    rw [Fin.sum_univ_two, hM'_last 0, hM'_last 1] at hlast
    have hfactor : c 0 * (2 * M penult 0) + c 1 * (2 * M penult 1) =
        2 * (c 0 * M penult 0 + c 1 * M penult 1) := by ring
    rw [hfactor] at hlast
    have hne_last : i₀ ≠ lastM := by
      intro heq
      rw [heq] at hlast
      simp only [↓reduceIte] at hlast
      omega
    have hpenult0 : c 0 * M penult 0 + c 1 * M penult 1 = 0 := by
      simp only [hne_last.symm, ↓reduceIte] at hlast
      omega
    have hlastM10 : c 0 * M lastM1 0 + c 1 * M lastM1 1 = 0 := by
      rw [hrel 0, hrel 1]
      calc c 0 * (-ε * M penult 0) + c 1 * (-ε * M penult 1)
          = -ε * (c 0 * M penult 0 + c 1 * M penult 1) := by ring
        _ = 0 := by rw [hpenult0, mul_zero]
    apply hnl
    rw [sacgLoop_iff_exists_coeff]
    refine ⟨i₀.castSucc, c, fun k => ?_⟩
    rw [Fin.sum_univ_two]
    by_cases hk1 : k.val = m
    · have hkne : k ≠ i₀.castSucc := fun h => by
        have hv : k.val = i₀.val := by simpa using congr_arg Fin.val h
        have := i₀.isLt
        omega
      have hkeq : k = lastM1 := Fin.ext hk1
      simp only [hkne, ↓reduceIte]
      rw [hkeq]
      exact hlastM10
    · by_cases hk2 : k.val = m - 1
      · have hkne : k ≠ i₀.castSucc := fun h => hne_last (Fin.ext (by
          have hv : k.val = i₀.val := by simpa using congr_arg Fin.val h
          simp [lastM]
          omega))
        have hkeq : k = penult := Fin.ext hk2
        simp only [hkne, ↓reduceIte]
        rw [hkeq]
        exact hpenult0
      · let k' : Fin m := ⟨k.val, by omega⟩
        have hk'_val : k'.val ≠ m - 1 := hk2
        have hk_cast : k'.castSucc = k := Fin.ext rfl
        have hM_eq : ∀ j, M k j = M' k' j := fun j => by
          simp [M', mergeLastTwo, hk'_val, hk_cast]
        have hk' := hc k'
        rw [Fin.sum_univ_two] at hk'
        rw [hM_eq 0, hM_eq 1, hk']
        have hiff : k' = i₀ ↔ k = i₀.castSucc := by
          constructor
          · intro h; rw [← hk_cast, h]
          · intro h; exact Fin.castSucc_inj.mp (hk_cast.trans h)
        by_cases h : k' = i₀
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
  exact sacgChromaticNumber_eq_three_of_hom_ih hm ih hnb
    (sacgHom_mergeLastTwo hm1 M (-ε) hε') hnz' hnl'

private lemma int_coprime_orthogonal_eq_or_neg
    {α₁ β₁ α₂ β₂ r₀ r₁ : ℤ}
    (hr : r₀ ≠ 0 ∨ r₁ ≠ 0)
    (h1 : α₁ * r₀ + β₁ * r₁ = 0)
    (h2 : α₂ * r₀ + β₂ * r₁ = 0)
    (hc1 : ∃ x y : ℤ, x * α₁ + y * β₁ = 1)
    (hc2 : ∃ u v : ℤ, u * α₂ + v * β₂ = 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ α₂ = ε * α₁ ∧ β₂ = ε * β₁ := by
  have hdet : α₁ * β₂ = β₁ * α₂ := by
    have hmul0 : (α₁ * β₂ - β₁ * α₂) * r₀ = 0 := by
      calc (α₁ * β₂ - β₁ * α₂) * r₀
          = β₂ * (α₁ * r₀ + β₁ * r₁) - β₁ * (α₂ * r₀ + β₂ * r₁) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hmul1 : (α₁ * β₂ - β₁ * α₂) * r₁ = 0 := by
      calc (α₁ * β₂ - β₁ * α₂) * r₁
          = α₁ * (α₂ * r₀ + β₂ * r₁) - α₂ * (α₁ * r₀ + β₁ * r₁) := by ring
        _ = 0 := by rw [h1, h2]; ring
    rcases hr with hr0 | hr1
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hr0)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_right hr1)
  rcases hc1 with ⟨x, y, hxy⟩
  rcases hc2 with ⟨u, v, huv⟩
  let ε : ℤ := x * α₂ + y * β₂
  have hα : α₂ = ε * α₁ := by
    calc α₂ = (x * α₁ + y * β₁) * α₂ := by rw [hxy, one_mul]
      _ = x * α₂ * α₁ + y * (β₁ * α₂) := by ring
      _ = x * α₂ * α₁ + y * (α₁ * β₂) := by rw [hdet]
      _ = ε * α₁ := by dsimp [ε]; ring
  have hβ : β₂ = ε * β₁ := by
    calc β₂ = (x * α₁ + y * β₁) * β₂ := by rw [hxy, one_mul]
      _ = x * (α₁ * β₂) + y * β₂ * β₁ := by ring
      _ = x * (β₁ * α₂) + y * β₂ * β₁ := by rw [hdet]
      _ = ε * β₁ := by dsimp [ε]; ring
  have hunit : ε * (u * α₁ + v * β₁) = 1 := by
    calc ε * (u * α₁ + v * β₁)
        = u * (ε * α₁) + v * (ε * β₁) := by ring
      _ = u * α₂ + v * β₂ := by rw [← hα, ← hβ]
      _ = 1 := huv
  have hε : ε = 1 ∨ ε = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit).imp And.left And.left
  exact ⟨ε, hε, hα, hβ⟩

/-- Induction step: assuming the chromatic number equals `3` for all zero-row-free,
non-bipartite, loopless `m × 2` integer matrices (`m ≥ 5`), the same holds for `(m + 1) × 2`
integer matrices. -/
theorem sacgChromaticNumber_eq_three_step {m : ℕ} (hm : 5 ≤ m)
    (ih : ∀ M' : Matrix (Fin m) (Fin 2) ℤ,
      ¬ HasZeroRow M' → ¬ SACGBipartite M' → ¬ SACGLoop M' → SACGChromaticNumber M' = 3)
    (M : Matrix (Fin (m + 1)) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) :
    SACGChromaticNumber M = 3 := by
  have hm1 : 1 ≤ m := by omega
  let M₁ := mergeLastTwo hm1 M 1
  let M₂ := mergeLastTwo hm1 M (-1)
  by_cases hz₁ : HasZeroRow M₁
  · exact step_of_mergeLastTwo_hasZeroRow hm ih M hnz hnb hnl 1 (Or.inl rfl) hz₁
  by_cases hz₂ : HasZeroRow M₂
  · exact step_of_mergeLastTwo_hasZeroRow hm ih M hnz hnb hnl (-1) (Or.inr rfl) hz₂
  by_cases hl₁ : SACGLoop M₁
  swap
  · exact sacgChromaticNumber_eq_three_of_hom_ih hm ih hnb
      (sacgHom_mergeLastTwo hm1 M 1 (Or.inl rfl)) hz₁ hl₁
  by_cases hl₂ : SACGLoop M₂
  swap
  · exact sacgChromaticNumber_eq_three_of_hom_ih hm ih hnb
      (sacgHom_mergeLastTwo hm1 M (-1) (Or.inr rfl)) hz₂ hl₂
  exfalso
  rw [sacgLoop_iff_exists_coeff] at hl₁ hl₂
  rcases hl₁ with ⟨i, c₁, hc₁⟩
  rcases hl₂ with ⟨j, c₂, hc₂⟩
  let penult : Fin (m + 1) := ⟨m - 1, by omega⟩
  let lastM1 : Fin (m + 1) := ⟨m, by omega⟩
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hex_a : ∃ a : Fin m, a.val ≠ m - 1 ∧ a ≠ i ∧ a ≠ j := by
    let av : ℕ :=
      if 0 ≠ i.val ∧ 0 ≠ j.val then 0
      else if 1 ≠ i.val ∧ 1 ≠ j.val then 1
      else 2
    have hav_lt : av < m := by dsimp [av]; split_ifs <;> omega
    refine ⟨⟨av, hav_lt⟩, ?_, ?_, ?_⟩
    · dsimp [av]; split_ifs <;> omega
    · intro h
      have hv : av = i.val := congr_arg Fin.val h
      dsimp [av] at hv
      split_ifs at hv <;> omega
    · intro h
      have hv : av = j.val := congr_arg Fin.val h
      dsimp [av] at hv
      split_ifs at hv <;> omega
  rcases hex_a with ⟨a, ha_ne, hai, haj⟩
  have ha1 : c₁ 0 * M a.castSucc 0 + c₁ 1 * M a.castSucc 1 = 0 := by
    have h := hc₁ a
    rw [Fin.sum_univ_two] at h
    simp only [hai, ↓reduceIte] at h
    simpa [M₁, mergeLastTwo, ha_ne] using h
  have ha2 : c₂ 0 * M a.castSucc 0 + c₂ 1 * M a.castSucc 1 = 0 := by
    have h := hc₂ a
    rw [Fin.sum_univ_two] at h
    simp only [haj, ↓reduceIte] at h
    simpa [M₂, mergeLastTwo, ha_ne] using h
  have hr : M a.castSucc 0 ≠ 0 ∨ M a.castSucc 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hnz
    rw [hasZeroRow_iff]
    refine ⟨a.castSucc, fun l => ?_⟩
    fin_cases l
    · exact hboth.1
    · exact hboth.2
  have hcop₁ : ∃ x y : ℤ, x * c₁ 0 + y * c₁ 1 = 1 := by
    refine ⟨M₁ i 0, M₁ i 1, ?_⟩
    have h := hc₁ i
    rw [Fin.sum_univ_two] at h
    simp only [↓reduceIte] at h
    calc M₁ i 0 * c₁ 0 + M₁ i 1 * c₁ 1
        = c₁ 0 * M₁ i 0 + c₁ 1 * M₁ i 1 := by ring
      _ = 1 := h
  have hcop₂ : ∃ u v : ℤ, u * c₂ 0 + v * c₂ 1 = 1 := by
    refine ⟨M₂ j 0, M₂ j 1, ?_⟩
    have h := hc₂ j
    rw [Fin.sum_univ_two] at h
    simp only [↓reduceIte] at h
    calc M₂ j 0 * c₂ 0 + M₂ j 1 * c₂ 1
        = c₂ 0 * M₂ j 0 + c₂ 1 * M₂ j 1 := by ring
      _ = 1 := h
  rcases int_coprime_orthogonal_eq_or_neg hr ha1 ha2 hcop₁ hcop₂ with ⟨ε, hε, hα, hβ⟩
  set s : ℤ := c₁ 0 * M penult 0 + c₁ 1 * M penult 1
  set t : ℤ := c₁ 0 * M lastM1 0 + c₁ 1 * M lastM1 1
  set η₁ : ℤ := if lastM = i then 1 else 0
  set η₂ : ℤ := if lastM = j then 1 else 0
  have hst₁ : s + t = η₁ := by
    have h := hc₁ lastM
    rw [Fin.sum_univ_two] at h
    simp only [M₁, mergeLastTwo, Matrix.of_apply, lastM, ↓reduceIte, one_mul] at h
    change c₁ 0 * (M penult 0 + M lastM1 0) + c₁ 1 * (M penult 1 + M lastM1 1) = η₁ at h
    calc s + t = c₁ 0 * (M penult 0 + M lastM1 0) + c₁ 1 * (M penult 1 + M lastM1 1) := by ring
      _ = η₁ := h
  have hst₂ : ε * (s - t) = η₂ := by
    have h := hc₂ lastM
    rw [Fin.sum_univ_two, hα, hβ] at h
    simp only [M₂, mergeLastTwo, Matrix.of_apply, lastM, ↓reduceIte] at h
    change ε * c₁ 0 * (M penult 0 + -1 * M lastM1 0) +
      ε * c₁ 1 * (M penult 1 + -1 * M lastM1 1) = η₂ at h
    calc ε * (s - t)
        = ε * c₁ 0 * (M penult 0 + -1 * M lastM1 0) +
          ε * c₁ 1 * (M penult 1 + -1 * M lastM1 1) := by ring
      _ = η₂ := h
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hst₂' : s - t = ε * η₂ := by
    calc s - t = (ε * ε) * (s - t) := by rw [hεsq, one_mul]
      _ = ε * (ε * (s - t)) := by ring
      _ = ε * η₂ := by rw [hst₂]
  have hprefix : ∀ (k : Fin (m + 1)), k.val < m - 1 →
      c₁ 0 * M k 0 + c₁ 1 * M k 1 = if k = i.castSucc then 1 else 0 := by
    intro k hk
    let k' : Fin m := ⟨k.val, by omega⟩
    have hk'_ne : k'.val ≠ m - 1 := Nat.ne_of_lt hk
    have hk_cast : k'.castSucc = k := Fin.ext rfl
    have h := hc₁ k'
    rw [Fin.sum_univ_two] at h
    simp only [M₁, mergeLastTwo, Matrix.of_apply, hk'_ne, ↓reduceIte, hk_cast] at h
    rw [h]
    have hiff : k' = i ↔ k = i.castSucc := by
      constructor
      · intro heq; rw [← hk_cast, heq]
      · intro heq; exact Fin.castSucc_inj.mp (hk_cast.trans heq)
    by_cases heq : k' = i
    · simp [heq, hiff.mp heq]
    · simp [heq, mt hiff.mpr heq]
  by_cases hi : lastM = i <;> by_cases hj : lastM = j
  · have hη₁ : η₁ = 1 := by simp [η₁, hi]
    have hη₂ : η₂ = 1 := by simp [η₂, hj]
    rcases hε with rfl | rfl
    · have hs1 : s = 1 := by omega
      have ht0 : t = 0 := by omega
      apply hnl
      rw [sacgLoop_iff_exists_coeff]
      refine ⟨penult, c₁, fun k => ?_⟩
      rw [Fin.sum_univ_two]
      by_cases hk1 : k.val = m
      · have hkne : k ≠ penult := fun h => by
          have hv : k.val = m - 1 := by simpa [penult] using congr_arg Fin.val h
          omega
        have hkeq : k = lastM1 := Fin.ext hk1
        simp only [hkne, ↓reduceIte]
        rw [hkeq]
        exact ht0
      · by_cases hk2 : k.val = m - 1
        · have hkeq : k = penult := Fin.ext hk2
          rw [hkeq]
          simp only [↓reduceIte]
          exact hs1
        · have hklt : k.val < m - 1 := by omega
          have hkne_i : k ≠ i.castSucc := fun h => by
            have hv : k.val = i.val := by simpa using congr_arg Fin.val h
            have hi_val : i.val = m - 1 := (congr_arg Fin.val hi).symm
            omega
          have hkne_p : k ≠ penult := fun h => by
            have hv : k.val = m - 1 := by simpa [penult] using congr_arg Fin.val h
            omega
          rw [hprefix k hklt]
          simp [hkne_i, hkne_p]
    · have hs0 : s = 0 := by omega
      have ht1 : t = 1 := by omega
      apply hnl
      rw [sacgLoop_iff_exists_coeff]
      refine ⟨lastM1, c₁, fun k => ?_⟩
      rw [Fin.sum_univ_two]
      by_cases hk1 : k.val = m
      · have hkeq : k = lastM1 := Fin.ext hk1
        rw [hkeq]
        simp only [↓reduceIte]
        exact ht1
      · by_cases hk2 : k.val = m - 1
        · have hkne : k ≠ lastM1 := fun h => by
            have hv : k.val = m := by simpa [lastM1] using congr_arg Fin.val h
            omega
          have hkeq : k = penult := Fin.ext hk2
          simp only [hkne, ↓reduceIte]
          rw [hkeq]
          exact hs0
        · have hklt : k.val < m - 1 := by omega
          have hkne_i : k ≠ i.castSucc := fun h => by
            have hv : k.val = i.val := by simpa using congr_arg Fin.val h
            have hi_val : i.val = m - 1 := (congr_arg Fin.val hi).symm
            omega
          have hkne_l : k ≠ lastM1 := fun h => by
            have hv : k.val = m := by simpa [lastM1] using congr_arg Fin.val h
            omega
          rw [hprefix k hklt]
          simp [hkne_i, hkne_l]
  · have hη₁ : η₁ = 1 := by simp [η₁, hi]
    have hη₂ : η₂ = 0 := by simp [η₂, hj]
    rcases hε with rfl | rfl <;> omega
  · have hη₁ : η₁ = 0 := by simp [η₁, hi]
    have hη₂ : η₂ = 1 := by simp [η₂, hj]
    rcases hε with rfl | rfl <;> omega
  · have hη₁ : η₁ = 0 := by simp [η₁, hi]
    have hη₂ : η₂ = 0 := by simp [η₂, hj]
    have hs0 : s = 0 := by rcases hε with rfl | rfl <;> omega
    have ht0 : t = 0 := by rcases hε with rfl | rfl <;> omega
    apply hnl
    rw [sacgLoop_iff_exists_coeff]
    refine ⟨i.castSucc, c₁, fun k => ?_⟩
    rw [Fin.sum_univ_two]
    by_cases hk1 : k.val = m
    · have hkne : k ≠ i.castSucc := fun h => by
        have hv : k.val = i.val := by simpa using congr_arg Fin.val h
        have := i.isLt
        omega
      have hkeq : k = lastM1 := Fin.ext hk1
      simp only [hkne, ↓reduceIte]
      rw [hkeq]
      exact ht0
    · by_cases hk2 : k.val = m - 1
      · have hkne : k ≠ i.castSucc := fun h => hi (Fin.ext (by
          have hv : k.val = i.val := by simpa using congr_arg Fin.val h
          simp [lastM]
          omega))
        have hkeq : k = penult := Fin.ext hk2
        simp only [hkne, ↓reduceIte]
        rw [hkeq]
        exact hs0
      · exact hprefix k (by omega)

/-! ### Full Induction Wrapper and Rank-One Case -/

/-- Given the `5 × 2` base case, every zero-row-free, non-bipartite, loopless `m × 2` integer
matrix with `m ≥ 5` has SACG chromatic number `3`. -/
theorem sacgChromaticNumber_eq_three_of_ge_five_of_base
    (hbase : ∀ M : Matrix (Fin 5) (Fin 2) ℤ,
      ¬ HasZeroRow M → ¬ SACGBipartite M → ¬ SACGLoop M → SACGChromaticNumber M = 3)
    {m : ℕ} (hm : 5 ≤ m) (M : Matrix (Fin m) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hnb : ¬ SACGBipartite M) (hnl : ¬ SACGLoop M) :
    SACGChromaticNumber M = 3 := by
  revert M hnz hnb hnl
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih => exact sacgChromaticNumber_eq_three_step hk ih

/-- The rank-one case of `MainConjecture` holds with threshold `m₀ = 1`. -/
theorem mainConjecture_rank_one :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : Matrix (Fin m) (Fin 1) ℤ,
      ¬ HasZeroRow M → ¬ SACGBipartite M → ¬ SACGLoop M → SACGChromaticNumber M = 3 := by
  refine ⟨1, fun m hm M _ hnb hnl => ?_⟩
  have hodd : Odd (∑ i : Fin m, M i 0) := by
    rw [← Int.not_even_iff_odd]
    intro heven
    apply hnb
    rw [sacgBipartite_iff_even_colSum]
    intro j
    fin_cases j
    exact heven
  exact (tomato_cage_theorem (by omega) M).2.2.2 hnl hodd

end

end Papers.arxiv_2511_03028
