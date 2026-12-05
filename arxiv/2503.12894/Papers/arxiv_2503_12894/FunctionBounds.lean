module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.Defs
public import PaperLib.InformationTheory.Coding.BSymbolBounds

/-!
# Irregular-Distance Bounds on Function-Correcting $b$-Symbol Codes (`arXiv:2503.12894v1`)

This module formalizes Sections 3.2 and 3.3 of Anamika Singh, Abhay Kumar Singh, and Eitan
Yaakobi, *"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`:

## Main results

* `bSymbolDist_append_le`, `le_bSymbolDist_append`, `lemma_3_1`: two-sided cyclic-splitting
  inequalities relating `bSymbolDist b x y` on `Fin (k + r) → F` to the prefix and suffix
  $b$-symbol distances on `Fin k → F` and `Fin r → F` within `±(b - 1)` (Sec. 3.2, Lemma 3.1),
  plus `bSymbolDist_le_append_same_right` when the suffix words coincide (`b - 1 ≤ r`) and
  systematic-encoder specializations `isSystematicEncoder_bSymbolDist_le` and
  `le_isSystematicEncoder_bSymbolDist`.
* `theorem_3_2`: irregular-distance sandwich
  `minIrregularBSymbolLength F b (fullBSymbolDistMatrix₁ f b t) ≤`
  `optimalBSymbolFCCRedundancy f b t ≤`
  `minIrregularBSymbolLength F b (fullBSymbolDistMatrix₂ f b t)`
  (Sec. 3.2, Theorem 3.2), along with the constant-function zero-redundancy equality case.
* `corollary_3_3_part1` and `corollary_3_3_part2`: subset matrix lower bound
  `minIrregularBSymbolLength F b (bSymbolDistMatrix₁ f b t x) ≤`
  `optimalBSymbolFCCRedundancy f b t`
  and generic non-constant lower bound `2 * (t - b + 1) ≤ optimalBSymbolFCCRedundancy f b t` for
  `b - 1 < t` via `N_b(2, D) = D` (`minIrregularBSymbolLength_constOffDiagMatrix_two`, Sec. 3.3,
  Corollary 3.3).
* `theorem_3_5`: fiber-value distance matrix upper bound
  `optimalBSymbolFCCRedundancy f b t ≤`
  `minIrregularBSymbolLength F b (funcBSymbolDistMatrix₂ f b t vals)` (Sec. 3.3, Theorem 3.5).
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Cyclic-Splitting Inequalities for Concatenated Words (Section 3.2, Lemma 3.1) -/

section CyclicSplitting

private def diffBit {n : ℕ} {F : Type*} [DecidableEq F] (x y : Fin n → F) : Fin n → Fin 2 :=
  fun i ↦ if x i = y i then 0 else 1

private lemma bSymbolDist_eq_bSymbolWeight_diffBit {b n : ℕ} {F : Type*} [DecidableEq F]
    (x y : Fin n → F) :
    TauCeti.bSymbolDist b x y = TauCeti.bSymbolWeight b (diffBit x y) := by
  rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolWeight_def, hammingDist, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun heq ↦ funext fun j ↦ ?_, fun heq ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun heq j
    rw [TauCeti.bSymbolRead_apply] at hj ⊢
    simp [diffBit, hj]
  · have hj := congrFun heq j
    simp only [TauCeti.bSymbolRead_apply, Pi.zero_apply, diffBit] at hj
    by_contra hne
    rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hne
    simp [hne] at hj

private lemma diffBit_append {k r : ℕ} {F : Type*} [DecidableEq F]
    (x₁ y₁ : Fin k → F) (x₂ y₂ : Fin r → F) :
    diffBit (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
      Fin.append (diffBit x₁ y₁) (diffBit x₂ y₂) := by
  ext p
  induction p using Fin.addCases with
  | left i => simp [diffBit]
  | right j => simp [diffBit]

private lemma hammingDist_append {k r : ℕ} {F : Type*} [DecidableEq F]
    (x₁ y₁ : Fin k → F) (x₂ y₂ : Fin r → F) :
    hammingDist (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
      hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma fin_append_val {F : Type*} {k r : ℕ} (u : Fin k → F) (v : Fin r → F)
    {m : ℕ} (hm : m < k + r) :
    Fin.append u v ⟨m, hm⟩ =
      if h : m < k then u ⟨m, h⟩ else v ⟨m - k, by omega⟩ := by
  split_ifs with h
  · rw [show (⟨m, hm⟩ : Fin (k + r)) = Fin.castAdd r ⟨m, h⟩ from Fin.ext rfl, Fin.append_left]
  · rw [show (⟨m, hm⟩ : Fin (k + r)) = Fin.natAdd k ⟨m - k, by omega⟩ from
      Fin.ext (by simp; omega), Fin.append_right]

private lemma bSymbolDist_comp_finCongr {b m n : ℕ} {F : Type*} [DecidableEq F] (h : m = n)
    (u v : Fin m → F) :
    TauCeti.bSymbolDist b (u ∘ ⇑(finCongr h).symm) (v ∘ ⇑(finCongr h).symm) =
      TauCeti.bSymbolDist b u v := by
  subst h
  rfl

private lemma bSymbolRead_append_castAdd_of_lt {F : Type*} {b k r : ℕ}
    (u : Fin k → F) (v : Fin r → F) {i : Fin k} (hi : i.1 < k - (b - 1)) :
    TauCeti.bSymbolRead b (k + r) (Fin.append u v) (Fin.castAdd r i) =
      TauCeti.bSymbolRead b k u i := by
  have : NeZero k := ⟨by have := i.2; omega⟩
  have : NeZero (k + r) := ⟨by have := i.2; omega⟩
  ext s
  rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_castAdd]
  have hlt : i.1 + s.1 < k := by have := s.2; omega
  have hlt' : i.1 + s.1 < k + r := by omega
  rw [show (⟨(i.1 + s.1) % (k + r), Nat.mod_lt _ (NeZero.pos (k + r))⟩ : Fin (k + r)) =
      ⟨i.1 + s.1, hlt'⟩ from Fin.ext (Nat.mod_eq_of_lt hlt'),
    fin_append_val u v hlt']
  simp only [hlt, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hlt).symm

private lemma bSymbolRead_append_natAdd_of_lt {F : Type*} {b k r : ℕ}
    (u : Fin k → F) (v : Fin r → F) {j : Fin r} (hj : j.1 < r - (b - 1)) :
    TauCeti.bSymbolRead b (k + r) (Fin.append u v) (Fin.natAdd k j) =
      TauCeti.bSymbolRead b r v j := by
  have : NeZero r := ⟨by have := j.2; omega⟩
  have : NeZero (k + r) := ⟨by have := j.2; omega⟩
  ext s
  rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_natAdd]
  have hlt : j.1 + s.1 < r := by have := s.2; omega
  have hlt' : k + j.1 + s.1 < k + r := by omega
  have hnot : ¬ k + j.1 + s.1 < k := by omega
  rw [show (⟨(k + j.1 + s.1) % (k + r), Nat.mod_lt _ (NeZero.pos (k + r))⟩ : Fin (k + r)) =
      ⟨k + j.1 + s.1, hlt'⟩ from Fin.ext (Nat.mod_eq_of_lt hlt'),
    fin_append_val u v hlt']
  simp only [hnot, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)

private lemma sum_fin_split_tail {l m : ℕ} (hm : m ≤ l) (g : Fin l → ℕ) :
    (∑ i : Fin l, g i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ i.1 < l - m), g i) +
        ∑ t : Fin m, g ⟨l - m + t.1, by have := t.2; omega⟩ := by
  let A := Finset.univ.filter fun i : Fin l ↦ i.1 < l - m
  let B := Finset.univ.filter fun i : Fin l ↦ l - m ≤ i.1
  have hunion : (Finset.univ : Finset (Fin l)) = A ∪ B := by
    ext i
    simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hA hB ↦ by
    have := (Finset.mem_filter.mp hA).2
    have := (Finset.mem_filter.mp hB).2
    omega
  have hB : (∑ i ∈ B, g i) = ∑ t : Fin m, g ⟨l - m + t.1, by have := t.2; omega⟩ := by
    symm
    refine Finset.sum_bij (fun t _ ↦ ⟨l - m + t.1, by have := t.2; omega⟩)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi ↦ ⟨⟨i.1 - (l - m), by have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩,
        Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj, hB]

private lemma boundary_read_eq_of_append_eq {F : Type*} {b k r : ℕ}
    (hb : 2 ≤ b) (hbk : b ≤ k) (hbr : b ≤ r)
    (x₁ y₁ : Fin k → F) (x₂ y₂ : Fin r → F) (t : Fin (b - 1))
    (hc₁ : TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
        (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩) =
      TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
        (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩))
    (hc₂ : TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
        (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩) =
      TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
        (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩)) :
    TauCeti.bSymbolRead b k x₁ ⟨k - (b - 1) + t.1, by have := t.2; omega⟩ =
        TauCeti.bSymbolRead b k y₁ ⟨k - (b - 1) + t.1, by have := t.2; omega⟩ ∧
      TauCeti.bSymbolRead b r x₂ ⟨r - (b - 1) + t.1, by have := t.2; omega⟩ =
        TauCeti.bSymbolRead b r y₂ ⟨r - (b - 1) + t.1, by have := t.2; omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : NeZero (k + r) := ⟨by omega⟩
  refine ⟨funext fun s ↦ ?_, funext fun s ↦ ?_⟩
  · rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val]
    dsimp only
    by_cases hts : t.1 + s.1 < b - 1
    · have hs₁ := congrFun hc₁ s
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_castAdd] at hs₁
      dsimp only at hs₁
      have hlt_k : k - (b - 1) + t.1 + s.1 < k := by omega
      have hlt_kr : k - (b - 1) + t.1 + s.1 < k + r := by omega
      rw [show (⟨(k - (b - 1) + t.1 + s.1) % (k + r), _⟩ : Fin (k + r)) =
          ⟨k - (b - 1) + t.1 + s.1, hlt_kr⟩ from Fin.ext (Nat.mod_eq_of_lt hlt_kr),
        fin_append_val x₁ x₂ hlt_kr, fin_append_val y₁ y₂ hlt_kr] at hs₁
      simp only [hlt_k, ↓reduceDIte] at hs₁
      simpa [Fin.ext_iff, Nat.mod_eq_of_lt hlt_k] using hs₁
    · have hs₂ := congrFun hc₂ s
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_natAdd] at hs₂
      dsimp only at hs₂
      let d := t.1 + s.1 - (b - 1)
      have hd_k : d < k := by have := t.2; have := s.2; omega
      have hd_kr : d < k + r := by omega
      have hmod_k : (k - (b - 1) + t.1 + s.1) % k = d := by
        rw [show k - (b - 1) + t.1 + s.1 = k + d by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hd_k]
      have hmod_kr : (k + (r - (b - 1) + t.1) + s.1) % (k + r) = d := by
        rw [show k + (r - (b - 1) + t.1) + s.1 = (k + r) + d by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hd_kr]
      rw [show (⟨(k + (r - (b - 1) + t.1) + s.1) % (k + r), _⟩ : Fin (k + r)) =
          ⟨d, hd_kr⟩ from Fin.ext hmod_kr,
        fin_append_val x₁ x₂ hd_kr, fin_append_val y₁ y₂ hd_kr] at hs₂
      simp only [hd_k, ↓reduceDIte] at hs₂
      simpa [Fin.ext_iff, hmod_k] using hs₂
  · rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val]
    dsimp only
    by_cases hts : t.1 + s.1 < b - 1
    · have hs₂ := congrFun hc₂ s
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_natAdd] at hs₂
      dsimp only at hs₂
      have hlt_r : r - (b - 1) + t.1 + s.1 < r := by omega
      have hlt_kr : k + (r - (b - 1) + t.1) + s.1 < k + r := by omega
      have hnot_k : ¬ k + (r - (b - 1) + t.1) + s.1 < k := by omega
      rw [show (⟨(k + (r - (b - 1) + t.1) + s.1) % (k + r), _⟩ : Fin (k + r)) =
          ⟨k + (r - (b - 1) + t.1) + s.1, hlt_kr⟩ from Fin.ext (Nat.mod_eq_of_lt hlt_kr),
        fin_append_val x₁ x₂ hlt_kr, fin_append_val y₁ y₂ hlt_kr] at hs₂
      simp only [hnot_k, ↓reduceDIte] at hs₂
      have heq_sub : k + (r - (b - 1) + t.1) + s.1 - k = r - (b - 1) + t.1 + s.1 := by omega
      simpa [Fin.ext_iff, Nat.mod_eq_of_lt hlt_r, heq_sub] using hs₂
    · have hs₁ := congrFun hc₁ s
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val, Fin.val_castAdd] at hs₁
      dsimp only at hs₁
      let d := t.1 + s.1 - (b - 1)
      have hd_r : d < r := by have := t.2; have := s.2; omega
      have hkd_kr : k + d < k + r := by omega
      have hnot_k : ¬ k + d < k := by omega
      have hmod_r : (r - (b - 1) + t.1 + s.1) % r = d := by
        rw [show r - (b - 1) + t.1 + s.1 = r + d by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hd_r]
      have hmod_kr : (k - (b - 1) + t.1 + s.1) % (k + r) = k + d := by
        rw [show k - (b - 1) + t.1 + s.1 = k + d by omega, Nat.mod_eq_of_lt hkd_kr]
      rw [show (⟨(k - (b - 1) + t.1 + s.1) % (k + r), _⟩ : Fin (k + r)) =
          ⟨k + d, hkd_kr⟩ from Fin.ext hmod_kr,
        fin_append_val x₁ x₂ hkd_kr, fin_append_val y₁ y₂ hkd_kr] at hs₁
      simp only [hnot_k, ↓reduceDIte] at hs₁
      simpa [Fin.ext_iff, hmod_r] using hs₁

/-- **Lemma 3.1 (Upper Bound)**: For `1 ≤ b ≤ k` and any suffix length `r : ℕ`, concatenating
`x₁, y₁ : Fin k → F` with `x₂, y₂ : Fin r → F` increases total $b$-symbol distance by at most
`b - 1`. -/
theorem bSymbolDist_append_le {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [DecidableEq F] (x₁ y₁ : Fin k → F) (x₂ y₂ : Fin r → F) :
    TauCeti.bSymbolDist b (Fin.append x₁ x₂) (Fin.append y₁ y₂) ≤
      TauCeti.bSymbolDist b x₁ y₁ + TauCeti.bSymbolDist b x₂ y₂ + (b - 1) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp [TauCeti.bSymbolDist_one, hammingDist_append]
  · rw [bSymbolDist_eq_bSymbolWeight_diffBit, bSymbolDist_eq_bSymbolWeight_diffBit x₁ y₁,
      bSymbolDist_eq_bSymbolWeight_diffBit x₂ y₂, diffBit_append]
    exact TauCeti.bSymbolWeight_append_le hb2 hbk _ _

/-- **Lemma 3.1 (Lower Bound)**: For `1 ≤ b ≤ k` and any suffix length `r : ℕ`, the sum of the
prefix and suffix $b$-symbol distances exceeds the concatenated $b$-symbol distance by at most
`b - 1`. -/
theorem le_bSymbolDist_append {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [DecidableEq F] (x₁ y₁ : Fin k → F) (x₂ y₂ : Fin r → F) :
    TauCeti.bSymbolDist b x₁ y₁ + TauCeti.bSymbolDist b x₂ y₂ ≤
      TauCeti.bSymbolDist b (Fin.append x₁ x₂) (Fin.append y₁ y₂) + (b - 1) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp [TauCeti.bSymbolDist_one, hammingDist_append]
  · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hd₂ : TauCeti.bSymbolDist b x₂ y₂ = 0 :=
        Nat.eq_zero_of_le_zero (TauCeti.bSymbolDist_le b x₂ y₂)
      have happ (u : Fin k → F) (v : Fin 0 → F) :
          Fin.append u v = u ∘ ⇑(finCongr (Nat.add_zero k)).symm := by
        ext p
        rw [show p = Fin.castAdd 0 ⟨p.1, p.2.trans_le (Nat.add_zero k).symm.le⟩ from Fin.ext rfl,
          Fin.append_left]
        rfl
      rw [hd₂, happ x₁ x₂, happ y₁ y₂, bSymbolDist_comp_finCongr]
      omega
    · by_cases hbr : b ≤ r
      · have hsum_dist {n : ℕ} (u v : Fin n → F) :
            TauCeti.bSymbolDist b u v =
              ∑ p : Fin n, if TauCeti.bSymbolRead b n u p ≠ TauCeti.bSymbolRead b n v p
                then 1 else 0 := by
          rw [TauCeti.bSymbolDist_def, hammingDist, Finset.card_filter]
        rw [hsum_dist x₁ y₁, hsum_dist x₂ y₂, hsum_dist (Fin.append x₁ x₂) (Fin.append y₁ y₂),
          Fin.sum_univ_add,
          sum_fin_split_tail (m := b - 1) (by omega)
            (fun i ↦ if TauCeti.bSymbolRead b k x₁ i ≠ TauCeti.bSymbolRead b k y₁ i
              then 1 else 0),
          sum_fin_split_tail (m := b - 1) (by omega)
            (fun j ↦ if TauCeti.bSymbolRead b r x₂ j ≠ TauCeti.bSymbolRead b r y₂ j
              then 1 else 0),
          sum_fin_split_tail (m := b - 1) (by omega)
            (fun i ↦ if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (Fin.castAdd r i) ≠
                TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (Fin.castAdd r i)
              then 1 else 0),
          sum_fin_split_tail (m := b - 1) (by omega)
            (fun j ↦ if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (Fin.natAdd k j) ≠
                TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (Fin.natAdd k j)
              then 1 else 0)]
        have hint₁ :
            (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k - (b - 1)),
              if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (Fin.castAdd r i) ≠
                  TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (Fin.castAdd r i)
                then 1 else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < k - (b - 1)),
              if TauCeti.bSymbolRead b k x₁ i ≠ TauCeti.bSymbolRead b k y₁ i
                then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlt := (Finset.mem_filter.mp hi).2
          rw [bSymbolRead_append_castAdd_of_lt x₁ x₂ hlt,
            bSymbolRead_append_castAdd_of_lt y₁ y₂ hlt]
        have hint₂ :
            (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < r - (b - 1)),
              if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (Fin.natAdd k j) ≠
                  TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (Fin.natAdd k j)
                then 1 else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ j.1 < r - (b - 1)),
              if TauCeti.bSymbolRead b r x₂ j ≠ TauCeti.bSymbolRead b r y₂ j
                then 1 else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt := (Finset.mem_filter.mp hj).2
          rw [bSymbolRead_append_natAdd_of_lt x₁ x₂ hlt,
            bSymbolRead_append_natAdd_of_lt y₁ y₂ hlt]
        rw [hint₁, hint₂]
        have hpt : ∀ t : Fin (b - 1),
            (if TauCeti.bSymbolRead b k x₁ ⟨k - (b - 1) + t.1, by have := t.2; omega⟩ ≠
                  TauCeti.bSymbolRead b k y₁ ⟨k - (b - 1) + t.1, by have := t.2; omega⟩
                then 1 else 0) +
              (if TauCeti.bSymbolRead b r x₂ ⟨r - (b - 1) + t.1, by have := t.2; omega⟩ ≠
                  TauCeti.bSymbolRead b r y₂ ⟨r - (b - 1) + t.1, by have := t.2; omega⟩
                then 1 else 0) ≤
              (if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
                    (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩) ≠
                  TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
                    (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩)
                then 1 else 0) +
              (if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
                    (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩) ≠
                  TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
                    (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩)
                then 1 else 0) + 1 := by
          intro t
          by_cases hc₁ : TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
                (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩) =
              TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
                (Fin.castAdd r ⟨k - (b - 1) + t.1, by have := t.2; omega⟩)
          · by_cases hc₂ : TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂)
                  (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩) =
                TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂)
                  (Fin.natAdd k ⟨r - (b - 1) + t.1, by have := t.2; omega⟩)
            · obtain ⟨heq₁, heq₂⟩ := boundary_read_eq_of_append_eq hb2 hbk hbr x₁ y₁ x₂ y₂ t
                hc₁ hc₂
              simp [heq₁, heq₂]
            · simp only [ne_eq, hc₂, not_false_eq_true, ↓reduceIte]
              split_ifs <;> omega
          · simp only [ne_eq, hc₁, not_false_eq_true, ↓reduceIte]
            split_ifs <;> omega
        have hsum_pt := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt t
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at hsum_pt
        omega
      · -- Short suffix regime `1 ≤ r < b`:
        have hrb : r < b := by omega
        let I₁ := Finset.univ.filter fun i : Fin k ↦
          i.1 < k - (b - 1) ∧ TauCeti.bSymbolRead b k x₁ i ≠ TauCeti.bSymbolRead b k y₁ i
        have h_u_le : TauCeti.bSymbolDist b x₁ y₁ ≤ I₁.card + (b - 1) := by
          rw [TauCeti.bSymbolDist_def, hammingDist]
          let Tail := Finset.univ.filter fun i : Fin k ↦ k - (b - 1) ≤ i.1
          have hsub : (Finset.univ.filter fun i : Fin k ↦
              TauCeti.bSymbolRead b k x₁ i ≠ TauCeti.bSymbolRead b k y₁ i) ⊆ I₁ ∪ Tail := by
            intro i hi
            have hne := (Finset.mem_filter.mp hi).2
            by_cases hlt : i.1 < k - (b - 1)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hne⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hTail : Tail.card ≤ b - 1 := by
            have hbij : Tail.card = (Finset.univ : Finset (Fin (b - 1))).card :=
              Finset.card_bij
                (fun i hi ↦ ⟨i.1 - (k - (b - 1)), by
                  have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
                  have := (Finset.mem_filter.mp hi₁).2
                  have := (Finset.mem_filter.mp hi₂).2
                  have hv := congrArg Fin.val h; dsimp at hv; omega))
                (fun t _ ↦ ⟨⟨k - (b - 1) + t.1, by have := t.2; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩,
                  Fin.ext (by dsimp; omega)⟩)
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_union_le I₁ Tail).trans (Nat.add_le_add_left hTail _))
        let M₁ : Finset (Fin (k + r)) := I₁.map ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩
        let Diff := Finset.univ.filter fun p : Fin (k + r) ↦
          TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) p ≠
            TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) p
        have hM₁_sub : M₁ ⊆ Diff := by
          intro p hp
          rcases Finset.mem_map.mp hp with ⟨i, hi, rfl⟩
          obtain ⟨hlt, hne⟩ := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (Fin.castAdd r i) ≠
            TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (Fin.castAdd r i)
          rwa [bSymbolRead_append_castAdd_of_lt x₁ x₂ hlt,
            bSymbolRead_append_castAdd_of_lt y₁ y₂ hlt]
        by_cases hxy₂ : x₂ = y₂
        · subst hxy₂
          rw [TauCeti.bSymbolDist_self, add_zero]
          have hcard : I₁.card ≤ TauCeti.bSymbolDist b (Fin.append x₁ x₂) (Fin.append y₁ x₂) := by
            rw [TauCeti.bSymbolDist_def, hammingDist]
            simpa [M₁] using Finset.card_le_card hM₁_sub
          omega
        · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy₂
          have : NeZero (k + r) := ⟨by omega⟩
          let g : Fin b → Fin (k + r) :=
            fun s ↦ ⟨k + j₀.1 - s.1, by have := j₀.2; have := s.2; omega⟩
          have hg_inj : Function.Injective g := fun s₁ s₂ h ↦
            Fin.ext (by
              have hv := congrArg Fin.val h; dsimp [g] at hv
              have := s₁.2; have := s₂.2; omega)
          let M₂ : Finset (Fin (k + r)) := (Finset.univ : Finset (Fin b)).map ⟨g, hg_inj⟩
          have hM₂_sub : M₂ ⊆ Diff := by
            intro p hp
            rcases Finset.mem_map.mp hp with ⟨s, -, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
            change TauCeti.bSymbolRead b (k + r) (Fin.append x₁ x₂) (g s) =
              TauCeti.bSymbolRead b (k + r) (Fin.append y₁ y₂) (g s) at heq
            have hs := congrFun heq s
            rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hs
            have hmod : ((g s).1 + s.1) % (k + r) = k + j₀.1 := by
              dsimp [g]
              rw [Nat.sub_add_cancel (by have := s.2; omega)]
              exact Nat.mod_eq_of_lt (by have := j₀.2; omega)
            rw [show (⟨((g s).1 + s.1) % (k + r), _⟩ : Fin (k + r)) = Fin.natAdd k j₀ from
              Fin.ext hmod, Fin.append_right, Fin.append_right] at hs
            exact hj₀ hs
          have hdisj : Disjoint M₁ M₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
            rcases Finset.mem_map.mp hp₁ with ⟨i, hi, rfl⟩
            rcases Finset.mem_map.mp hp₂ with ⟨s, -, heq⟩
            have hlt := (Finset.mem_filter.mp hi).2.1
            have hv := congrArg Fin.val heq
            dsimp [g] at hv
            have := s.2
            omega
          have hcard : I₁.card + b ≤
              TauCeti.bSymbolDist b (Fin.append x₁ x₂) (Fin.append y₁ y₂) := by
            rw [TauCeti.bSymbolDist_def, hammingDist]
            calc I₁.card + b = M₁.card + M₂.card := by simp [M₁, M₂]
              _ = (M₁ ∪ M₂).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ Diff.card := Finset.card_le_card (Finset.union_subset hM₁_sub hM₂_sub)
          have hd₂ : TauCeti.bSymbolDist b x₂ y₂ ≤ r := TauCeti.bSymbolDist_le b x₂ y₂
          omega

/-- **Section 3.2, Lemma 3.1**: For any words `x, y : Fin (k + r) → F` with `1 ≤ b ≤ k`,
splitting `x = (x₁, x₂)` and `y = (y₁, y₂)` into their `k`-coordinate prefixes and
`r`-coordinate suffixes satisfies
`d_b(x₁, y₁) + d_b(x₂, y₂) - (b - 1) ≤ d_b(x, y) ≤ d_b(x₁, y₁) + d_b(x₂, y₂) + (b - 1)`. -/
theorem lemma_3_1 {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [DecidableEq F] (x y : Fin (k + r) → F) :
    let x₁ : Fin k → F := fun i ↦ x (Fin.castAdd r i)
    let x₂ : Fin r → F := fun j ↦ x (Fin.natAdd k j)
    let y₁ : Fin k → F := fun i ↦ y (Fin.castAdd r i)
    let y₂ : Fin r → F := fun j ↦ y (Fin.natAdd k j)
    TauCeti.bSymbolDist b x₁ y₁ + TauCeti.bSymbolDist b x₂ y₂ ≤
        TauCeti.bSymbolDist b x y + (b - 1) ∧
      TauCeti.bSymbolDist b x y ≤
        TauCeti.bSymbolDist b x₁ y₁ + TauCeti.bSymbolDist b x₂ y₂ + (b - 1) := by
  have hx : Fin.append (fun i ↦ x (Fin.castAdd r i)) (fun j ↦ x (Fin.natAdd k j)) = x := by
    ext p
    induction p using Fin.addCases <;> simp
  have hy : Fin.append (fun i ↦ y (Fin.castAdd r i)) (fun j ↦ y (Fin.natAdd k j)) = y := by
    ext p
    induction p using Fin.addCases <;> simp
  change TauCeti.bSymbolDist b _ _ + TauCeti.bSymbolDist b _ _ ≤
      TauCeti.bSymbolDist b x y + (b - 1) ∧
    TauCeti.bSymbolDist b x y ≤
      TauCeti.bSymbolDist b _ _ + TauCeti.bSymbolDist b _ _ + (b - 1)
  conv =>
    lhs; rhs; lhs
    rw [← hx, ← hy]
  conv =>
    rhs; lhs
    rw [← hx, ← hy]
  exact ⟨le_bSymbolDist_append hb hbk _ _ _ _, bSymbolDist_append_le hb hbk _ _ _ _⟩

/-- Appending an identical suffix `p : Fin r → F` of length `r ≥ b - 1` never decreases the
$b$-symbol distance between `x₁, y₁ : Fin k → F` (`1 ≤ b ≤ k`). -/
theorem bSymbolDist_le_append_same_right {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (hbr : b - 1 ≤ r)
    {F : Type*} [DecidableEq F] (x₁ y₁ : Fin k → F) (p : Fin r → F) :
    TauCeti.bSymbolDist b x₁ y₁ ≤
      TauCeti.bSymbolDist b (Fin.append x₁ p) (Fin.append y₁ p) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp [TauCeti.bSymbolDist_one, hammingDist_append]
  · have : NeZero k := ⟨by omega⟩
    have : NeZero (k + r) := ⟨by omega⟩
    rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
    let S := Finset.univ.filter fun i : Fin k ↦
      TauCeti.bSymbolRead b k x₁ i ≠ TauCeti.bSymbolRead b k y₁ i
    let T := Finset.univ.filter fun q : Fin (k + r) ↦
      TauCeti.bSymbolRead b (k + r) (Fin.append x₁ p) q ≠
        TauCeti.bSymbolRead b (k + r) (Fin.append y₁ p) q
    let φ : Fin k → Fin (k + r) := fun i ↦
      if TauCeti.bSymbolRead b (k + r) (Fin.append x₁ p) (Fin.castAdd r i) ≠
          TauCeti.bSymbolRead b (k + r) (Fin.append y₁ p) (Fin.castAdd r i)
        then Fin.castAdd r i
        else ⟨i.1 + r, by omega⟩
    have hge_of_eq {i : Fin k} (hi : i ∈ S)
        (heq : TauCeti.bSymbolRead b (k + r) (Fin.append x₁ p) (Fin.castAdd r i) =
          TauCeti.bSymbolRead b (k + r) (Fin.append y₁ p) (Fin.castAdd r i)) :
        k - (b - 1) ≤ i.1 := by
      by_contra hlt
      have hne := (Finset.mem_filter.mp hi).2
      rw [bSymbolRead_append_castAdd_of_lt x₁ p (by omega),
        bSymbolRead_append_castAdd_of_lt y₁ p (by omega)] at heq
      exact hne heq
    have hmaps : Set.MapsTo φ S T := by
      intro i hi
      dsimp only [φ]
      split_ifs with hne_cast
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_cast⟩
      · have heq_cast := of_not_not hne_cast
        have hne_i := (Finset.mem_filter.mp hi).2
        obtain ⟨s, hs⟩ := Function.ne_iff.mp hne_i
        rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hs
        have hwrap : k ≤ i.1 + s.1 := by
          by_contra hlt
          have hlt' : i.1 + s.1 < k := by omega
          have hlt_kr : i.1 + s.1 < k + r := by omega
          have hs_cast := congrFun heq_cast s
          rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val,
            Fin.val_castAdd] at hs_cast
          rw [show (⟨(i.1 + s.1) % (k + r), _⟩ : Fin (k + r)) = ⟨i.1 + s.1, hlt_kr⟩ from
              Fin.ext (Nat.mod_eq_of_lt hlt_kr),
            fin_append_val x₁ p hlt_kr, fin_append_val y₁ p hlt_kr] at hs_cast
          simp only [hlt', ↓reduceDIte] at hs_cast
          rw [show (⟨(i.1 + s.1) % k, _⟩ : Fin k) = ⟨i.1 + s.1, hlt'⟩ from
            Fin.ext (Nat.mod_eq_of_lt hlt')] at hs
          exact hs hs_cast
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq_shift ↦ ?_⟩
        have hs_shift := congrFun heq_shift s
        rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hs_shift
        dsimp only at hs_shift
        let d := i.1 + s.1 - k
        have hd_k : d < k := by have := i.2; have := s.2; omega
        have hd_kr : d < k + r := by omega
        have hmod_k : (i.1 + s.1) % k = d := by
          rw [show i.1 + s.1 = k + d by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hd_k]
        have hmod_kr : (i.1 + r + s.1) % (k + r) = d := by
          rw [show i.1 + r + s.1 = (k + r) + d by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hd_kr]
        rw [show (⟨(i.1 + r + s.1) % (k + r), _⟩ : Fin (k + r)) = ⟨d, hd_kr⟩ from
            Fin.ext hmod_kr,
          fin_append_val x₁ p hd_kr, fin_append_val y₁ p hd_kr] at hs_shift
        simp only [hd_k, ↓reduceDIte] at hs_shift
        rw [show (⟨(i.1 + s.1) % k, _⟩ : Fin k) = ⟨d, hd_k⟩ from Fin.ext hmod_k] at hs
        exact hs hs_shift
    have hinj : Set.InjOn φ S := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [φ] at hv
      split_ifs at hv with h₁ h₂ h₂
      · exact Fin.ext hv
      · simp only [Fin.val_castAdd] at hv
        have hge₂ := hge_of_eq hi₂ (of_not_not h₂)
        have := i₁.2
        omega
      · simp only [Fin.val_castAdd] at hv
        have hge₁ := hge_of_eq hi₁ (of_not_not h₁)
        have := i₂.2
        omega
      · exact Fin.ext (by dsimp at hv; omega)
    exact Finset.card_le_card_of_injOn φ hmaps hinj

/-- Systematic-encoder upper $b$-symbol distance splitting (Lemma 3.1 applied to `enc`). -/
theorem isSystematicEncoder_bSymbolDist_le {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [DecidableEq F] {enc : (Fin k → F) → (Fin (k + r) → F)}
    (hsys : TauCeti.IsSystematicEncoder enc) (x₁ x₂ : Fin k → F) :
    TauCeti.bSymbolDist b (enc x₁) (enc x₂) ≤
      TauCeti.bSymbolDist b x₁ x₂ +
        TauCeti.bSymbolDist b (TauCeti.redundancyPart enc x₁) (TauCeti.redundancyPart enc x₂) +
        (b - 1) := by
  rw [eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₁,
    eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₂,
    TauCeti.mkSystematicEncoder_def, TauCeti.mkSystematicEncoder_def]
  exact bSymbolDist_append_le hb hbk x₁ x₂ _ _

/-- Systematic-encoder lower $b$-symbol distance splitting (Lemma 3.1 applied to `enc`). -/
theorem le_isSystematicEncoder_bSymbolDist {b k r : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [DecidableEq F] {enc : (Fin k → F) → (Fin (k + r) → F)}
    (hsys : TauCeti.IsSystematicEncoder enc) (x₁ x₂ : Fin k → F) :
    TauCeti.bSymbolDist b x₁ x₂ +
        TauCeti.bSymbolDist b (TauCeti.redundancyPart enc x₁) (TauCeti.redundancyPart enc x₂) ≤
      TauCeti.bSymbolDist b (enc x₁) (enc x₂) + (b - 1) := by
  rw [eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₁,
    eq_mkSystematicEncoder_of_isSystematicEncoder hsys x₂,
    TauCeti.mkSystematicEncoder_def, TauCeti.mkSystematicEncoder_def]
  exact le_bSymbolDist_append hb hbk x₁ x₂ _ _

end CyclicSplitting

/-! ### 2. Irregular $b$-Symbol Distance Sandwich (Section 3.2, Theorem 3.2) -/

section Theorem32

private lemma bSymbolDistMatrix₁_eq_of_ne {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) {i j : Fin M}
    (hne : f (x i) ≠ f (x j)) :
    bSymbolDistMatrix₁ f b t x i j =
      (2 * t + 2 - b) - TauCeti.bSymbolDist b (x i) (x j) := by
  simp [bSymbolDistMatrix₁_apply, hne]

private lemma bSymbolDistMatrix₁_eq_zero_of_eq {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) {i j : Fin M}
    (heq : f (x i) = f (x j)) :
    bSymbolDistMatrix₁ f b t x i j = 0 := by
  simp [bSymbolDistMatrix₁_apply, heq]

private lemma bSymbolDistMatrix₂_eq_of_ne {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) {i j : Fin M}
    (hne : f (x i) ≠ f (x j)) :
    bSymbolDistMatrix₂ f b t x i j =
      (2 * t + b) - TauCeti.bSymbolDist b (x i) (x j) := by
  simp [bSymbolDistMatrix₂_apply, hne]

private lemma bSymbolDistMatrix₂_eq_zero_of_eq {F Y : Type*} [DecidableEq F] {k M : ℕ}
    (f : (Fin k → F) → Y) (b t : ℕ) (x : Fin M → Fin k → F) {i j : Fin M}
    (heq : f (x i) = f (x j)) :
    bSymbolDistMatrix₂ f b t x i j = 0 := by
  simp [bSymbolDistMatrix₂_apply, heq]

/-- Constant-function specialization (Case 1 in the proof of Theorem 3.2): when `Set.range f` is
a subsingleton, `N_b(B_f^{(1)}(t)) = r_b^f(k, t) = N_b(B_f^{(2)}(t)) = 0`. -/
theorem fullBSymbolDistMatrix_eq_zero_of_subsingleton_range {F Y : Type*}
    [Fintype F] [DecidableEq F] {k : ℕ} {f : (Fin k → F) → Y}
    (hf : (Set.range f).Subsingleton) (b t : ℕ) :
    minIrregularBSymbolLength F b (fullBSymbolDistMatrix₁ f b t) = 0 ∧
      optimalBSymbolFCCRedundancy f b t = 0 ∧
      minIrregularBSymbolLength F b (fullBSymbolDistMatrix₂ f b t) = 0 := by
  refine ⟨Nat.eq_zero_of_le_zero (minIrregularBSymbolLength_le
      (p := fun _ i ↦ Fin.elim0 i) ((isIrregularBSymbolCode_iff _ _ _).mpr fun i j _ ↦ ?_)),
    optimalBSymbolFCCRedundancy_eq_zero_of_subsingleton_range hf b t,
    Nat.eq_zero_of_le_zero (minIrregularBSymbolLength_le
      (p := fun _ i ↦ Fin.elim0 i) ((isIrregularBSymbolCode_iff _ _ _).mpr fun i j _ ↦ ?_))⟩
  · rw [fullBSymbolDistMatrix₁_apply, bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _
      (hf (Set.mem_range_self _) (Set.mem_range_self _))]
    exact Nat.zero_le _
  · rw [fullBSymbolDistMatrix₂_apply, bSymbolDistMatrix₂_eq_zero_of_eq _ _ _ _
      (hf (Set.mem_range_self _) (Set.mem_range_self _))]
    exact Nat.zero_le _

/-- **Section 3.2, Theorem 3.2**: For any function `f : (Fin k → F) → Y` over a nontrivial finite
alphabet `F` with `1 ≤ b ≤ k`, the optimal FCBC redundancy `r_b^f(k, t)` is sandwiched between the
minimum irregular $b$-symbol code lengths `N_b(B_f^{(1)}(t))` and `N_b(B_f^{(2)}(t))`. -/
theorem theorem_3_2 {F Y : Type*} [Fintype F] [DecidableEq F] (hF : Nontrivial F)
    {k : ℕ} {b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (f : (Fin k → F) → Y) (t : ℕ) :
    minIrregularBSymbolLength F b (fullBSymbolDistMatrix₁ f b t) ≤
        optimalBSymbolFCCRedundancy f b t ∧
      optimalBSymbolFCCRedundancy f b t ≤
        minIrregularBSymbolLength F b (fullBSymbolDistMatrix₂ f b t) := by
  constructor
  · obtain ⟨enc, henc⟩ := exists_isBSymbolFCC_optimalBSymbolFCCRedundancy f hb t
    obtain ⟨hsys, hsep⟩ := (isBSymbolFCC_iff f b t enc).mp henc
    let p : Fin (Fintype.card (Fin k → F)) →
        Fin (optimalBSymbolFCCRedundancy f b t) → F :=
      fun i ↦ TauCeti.redundancyPart enc ((Fintype.equivFin (Fin k → F)).symm i)
    refine minIrregularBSymbolLength_le (p := p)
      ((isIrregularBSymbolCode_iff _ _ _).mpr fun i j _ ↦ ?_)
    rw [fullBSymbolDistMatrix₁_apply]
    by_cases hfeq :
        f ((Fintype.equivFin (Fin k → F)).symm i) =
          f ((Fintype.equivFin (Fin k → F)).symm j)
    · rw [bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _ hfeq]
      exact Nat.zero_le _
    · rw [bSymbolDistMatrix₁_eq_of_ne _ _ _ _ hfeq]
      have h1 := hsep _ _ hfeq
      have h2 := isSystematicEncoder_bSymbolDist_le hb hbk hsys
        ((Fintype.equivFin (Fin k → F)).symm i) ((Fintype.equivFin (Fin k → F)).symm j)
      dsimp only [p]
      omega
  · obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb
      (fullBSymbolDistMatrix₂ f b t)
    let e := Fintype.equivFin (Fin k → F)
    let enc := TauCeti.mkSystematicEncoder fun x ↦ p (e x)
    refine optimalBSymbolFCCRedundancy_le (enc := enc) ?_
    rw [isBSymbolFCC_iff]
    refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x₁ x₂ hne ↦ ?_⟩
    have hx_ne : e x₁ ≠ e x₂ := e.injective.ne fun h ↦ hne (congrArg f h)
    have hp_ij := (isIrregularBSymbolCode_iff _ _ p).mp hp (e x₁) (e x₂) hx_ne
    have hne' : f (e.symm (e x₁)) ≠ f (e.symm (e x₂)) := by simpa [e] using hne
    rw [fullBSymbolDistMatrix₂_apply, bSymbolDistMatrix₂_eq_of_ne _ _ _ _ hne',
      e.symm_apply_apply, e.symm_apply_apply] at hp_ij
    have hsplit := le_bSymbolDist_append hb hbk x₁ x₂ (p (e x₁)) (p (e x₂))
    dsimp only [enc]
    rw [TauCeti.mkSystematicEncoder_def, TauCeti.mkSystematicEncoder_def]
    omega

end Theorem32

/-! ### 3. Generic Function Redundancy Bounds (Section 3.3, Corollary 3.3 & Theorem 3.5) -/

section GenericBounds

/-- **Section 3.3, Corollary 3.3 (Part 1)**: For any `M` distinct message vectors
`x : Fin M → Fin k → F` (`Function.Injective x`), the optimal FCBC redundancy is bounded below by
`N_b(B_f^{(1)}(t, x_0, ..., x_{M-1}))`. -/
theorem corollary_3_3_part1 {F Y : Type*} [Finite F] [DecidableEq F] (hF : Nontrivial F)
    {k b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (f : (Fin k → F) → Y) (t : ℕ)
    {M : ℕ} (x : Fin M → Fin k → F) (hx : Function.Injective x) :
    minIrregularBSymbolLength F b (bSymbolDistMatrix₁ f b t x) ≤
      optimalBSymbolFCCRedundancy f b t := by
  let _ := Fintype.ofFinite F
  let σ : Fin M → Fin (Fintype.card (Fin k → F)) := fun i ↦ Fintype.equivFin (Fin k → F) (x i)
  have hσ : Function.Injective σ := (Fintype.equivFin (Fin k → F)).injective.comp hx
  have hmat : bSymbolDistMatrix₁ f b t x =
      Matrix.of fun i j ↦ fullBSymbolDistMatrix₁ f b t (σ i) (σ j) := by
    ext i j
    simp only [Matrix.of_apply, fullBSymbolDistMatrix₁_apply]
    have hxi : (Fintype.equivFin (Fin k → F)).symm (σ i) = x i := Equiv.symm_apply_apply _ _
    have hxj : (Fintype.equivFin (Fin k → F)).symm (σ j) = x j := Equiv.symm_apply_apply _ _
    by_cases hfeq : f (x i) = f (x j)
    · rw [bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _ hfeq,
        bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _ (by rw [hxi, hxj]; exact hfeq)]
    · rw [bSymbolDistMatrix₁_eq_of_ne _ _ _ _ hfeq,
        bSymbolDistMatrix₁_eq_of_ne _ _ _ _ (by rw [hxi, hxj]; exact hfeq), hxi, hxj]
  rw [hmat]
  exact (minIrregularBSymbolLength_reindex hF hb σ hσ (fullBSymbolDistMatrix₁ f b t)).trans
    (theorem_3_2 hF hb hbk f t).1

/-- Any function `f : (Fin k → F) → Y` with `|Im(f)| ≥ 2` admits two message vectors at Hamming
distance `1` with distinct `f`-values. -/
theorem exists_hammingDist_eq_one_of_range_nontrivial {F Y : Type*} [DecidableEq F] {k : ℕ}
    {f : (Fin k → F) → Y} (hf : (Set.range f).Nontrivial) :
    ∃ u v : Fin k → F, f u ≠ f v ∧ hammingDist u v = 1 := by
  obtain ⟨_, ⟨x₀, rfl⟩, _, ⟨x₁, rfl⟩, hne₀⟩ := hf
  suffices ∀ d : ℕ, ∀ a c : Fin k → F, hammingDist a c = d → f a ≠ f c →
      ∃ u v : Fin k → F, f u ≠ f v ∧ hammingDist u v = 1 from
    this (hammingDist x₀ x₁) x₀ x₁ rfl hne₀
  intro d
  induction d with
  | zero =>
    intro a c hd hne
    exact absurd (congrArg f (hammingDist_eq_zero.mp hd)) hne
  | succ m ih =>
    intro a c hd hne
    have hac : a ≠ c := fun h ↦ hne (congrArg f h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hac
    let z : Fin k → F := Function.update a i₀ (c i₀)
    have h_az : hammingDist a z = 1 := by
      rw [hammingDist]
      have hset : (Finset.univ.filter fun j : Fin k ↦ a j ≠ z j) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, z]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · simp [hj]
      rw [hset, Finset.card_singleton]
    have h_zc : hammingDist z c = m := by
      have hsplit : hammingDist a c = hammingDist z c + 1 := by
        rw [hammingDist, hammingDist]
        have hins : (Finset.univ.filter fun j : Fin k ↦ a j ≠ c j) =
            insert i₀ (Finset.univ.filter fun j : Fin k ↦ z j ≠ c j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, z]
          by_cases hj : j = i₀
          · subst hj; simp [hi₀]
          · simp [hj]
        have hnot : i₀ ∉ Finset.univ.filter fun j : Fin k ↦ z j ≠ c j := by
          simp [z]
        rw [hins, Finset.card_insert_of_notMem hnot]
      omega
    by_cases hfaz : f a = f z
    · exact ih z c h_zc (hfaz ▸ hne)
    · exact ⟨a, z, hfaz, h_az⟩

/-- Exact evaluation `N_b(2, D) = D` via the length-`D` two-codeword repetition code over any
nontrivial alphabet `F` (`1 ≤ b`). -/
theorem minIrregularBSymbolLength_constOffDiagMatrix_two {F : Type*} [DecidableEq F]
    (hF : Nontrivial F) {b : ℕ} (hb : 1 ≤ b) (D : ℕ) :
    minIrregularBSymbolLength F b (constOffDiagMatrix 2 D) = D := by
  apply le_antisymm
  · obtain ⟨a, c, hac⟩ := hF
    let p : Fin 2 → Fin D → F := ![fun _ ↦ a, fun _ ↦ c]
    refine minIrregularBSymbolLength_le (p := p)
      ((isIrregularBSymbolCode_iff _ _ _).mpr fun i j hij ↦ ?_)
    rw [constOffDiagMatrix_apply]
    simp only [hij, ↓reduceIte]
    have hfull : TauCeti.bSymbolDist b (p i) (p j) = D := by
      rw [TauCeti.bSymbolDist_def, hammingDist]
      have huniv : (Finset.univ.filter fun m : Fin D ↦
          TauCeti.bSymbolRead b D (p i) m ≠ TauCeti.bSymbolRead b D (p j) m) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun m ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq
        have h0 := congrFun heq ⟨0, hb⟩
        simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] at h0
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · exact hac h0
        · exact hac h0.symm
        · exact hij rfl
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  · obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb
      (constOffDiagMatrix 2 D)
    have h01 := (isIrregularBSymbolCode_iff _ _ p).mp hp 0 1 (by decide)
    rw [constOffDiagMatrix_apply] at h01
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at h01
    exact h01.trans (TauCeti.bSymbolDist_le b (p 0) (p 1))

/-- **Section 3.3, Corollary 3.3 (Part 2)**: For any function `f : (Fin k → F) → Y` with
`|Im(f)| ≥ 2`, `1 ≤ b ≤ k`, and `b - 1 < t`, the optimal FCBC redundancy satisfies
`2 * (t - b + 1) ≤ r_b^f(k, t)`. -/
theorem corollary_3_3_part2 {F Y : Type*} [Finite F] [DecidableEq F] (hF : Nontrivial F)
    {k b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (f : (Fin k → F) → Y)
    (hf : (Set.range f).Nontrivial) {t : ℕ} (ht : b - 1 < t) :
    2 * (t - b + 1) ≤ optimalBSymbolFCCRedundancy f b t := by
  obtain ⟨u, v, hne, hham⟩ := exists_hammingDist_eq_one_of_range_nontrivial hf
  have hdist_bounds := (lemma_2_1 hb hbk u v).1 (by omega) (by omega)
  rw [hham, mul_one] at hdist_bounds
  have hdist_uv : TauCeti.bSymbolDist b u v = b := by omega
  let x : Fin 2 → Fin k → F := ![u, v]
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg f hij) hne
    · exact absurd (congrArg f hij.symm) hne
    · rfl
  have hmat : bSymbolDistMatrix₁ f b t x = constOffDiagMatrix 2 (2 * (t - b + 1)) := by
    ext i j
    fin_cases i <;> fin_cases j
    · rw [bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _ rfl, constOffDiagMatrix_apply]
      simp
    · rw [bSymbolDistMatrix₁_eq_of_ne _ _ _ _ hne, constOffDiagMatrix_apply]
      have hne01 : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
      simp only [hne01, ↓reduceIte]
      change (2 * t + 2 - b) - TauCeti.bSymbolDist b u v = 2 * (t - b + 1)
      rw [hdist_uv]
      omega
    · rw [bSymbolDistMatrix₁_eq_of_ne _ _ _ _ hne.symm, constOffDiagMatrix_apply]
      have hne10 : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne10, ↓reduceIte]
      change (2 * t + 2 - b) - TauCeti.bSymbolDist b v u = 2 * (t - b + 1)
      rw [TauCeti.bSymbolDist_comm b v u, hdist_uv]
      omega
    · rw [bSymbolDistMatrix₁_eq_zero_of_eq _ _ _ _ rfl, constOffDiagMatrix_apply]
      simp
  calc 2 * (t - b + 1)
      = minIrregularBSymbolLength F b (constOffDiagMatrix 2 (2 * (t - b + 1))) :=
        (minIrregularBSymbolLength_constOffDiagMatrix_two hF hb _).symm
    _ = minIrregularBSymbolLength F b (bSymbolDistMatrix₁ f b t x) := by rw [hmat]
    _ ≤ optimalBSymbolFCCRedundancy f b t := corollary_3_3_part1 hF hb hbk f t x hx_inj

/-- **Section 3.3, Theorem 3.5**: For any function `f : (Fin k → F) → Y` and any injective
enumeration `vals : Fin E → Y` covering `Set.range f`, the optimal FCBC redundancy satisfies
`r_b^f(k, t) ≤ N_b(B_f^{(2)}(t, f_1, ..., f_E))`. -/
theorem theorem_3_5 {F Y : Type*} [Finite F] [DecidableEq F] (hF : Nontrivial F)
    {k b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (f : (Fin k → F) → Y) (t : ℕ)
    {E : ℕ} (vals : Fin E → Y) (hvals : Function.Injective vals)
    (hrange : Set.range f ⊆ Set.range vals) :
    optimalBSymbolFCCRedundancy f b t ≤
      minIrregularBSymbolLength F b (funcBSymbolDistMatrix₂ f b t vals) := by
  let _ := Fintype.ofFinite F
  refine (theorem_3_2 hF hb hbk f t).2.trans ?_
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb
    (funcBSymbolDistMatrix₂ f b t vals)
  have hexu : ∀ x : Fin k → F, ∃! i : Fin E, vals i = f x := fun x ↦ by
    obtain ⟨i, hi⟩ := hrange (Set.mem_range_self x)
    exact ⟨i, hi, fun j hj ↦ hvals (hj.trans hi.symm)⟩
  let idx : (Fin k → F) → Fin E := fun x ↦ (hexu x).exists.choose
  have hidx : ∀ x : Fin k → F, vals (idx x) = f x := fun x ↦ (hexu x).exists.choose_spec
  refine minIrregularBSymbolLength_le
    (p := fun m ↦ p (idx ((Fintype.equivFin (Fin k → F)).symm m)))
    ((isIrregularBSymbolCode_iff _ _ _).mpr fun m₁ m₂ _ ↦ ?_)
  rw [fullBSymbolDistMatrix₂_apply]
  by_cases hfeq :
      f ((Fintype.equivFin (Fin k → F)).symm m₁) =
        f ((Fintype.equivFin (Fin k → F)).symm m₂)
  · rw [bSymbolDistMatrix₂_eq_zero_of_eq _ _ _ _ hfeq]
    exact Nat.zero_le _
  · rw [bSymbolDistMatrix₂_eq_of_ne _ _ _ _ hfeq]
    let x₁ := (Fintype.equivFin (Fin k → F)).symm m₁
    let x₂ := (Fintype.equivFin (Fin k → F)).symm m₂
    have hne_idx : idx x₁ ≠ idx x₂ := fun h ↦
      hfeq ((hidx x₁).symm.trans ((congrArg vals h).trans (hidx x₂)))
    have hp_ij := (isIrregularBSymbolCode_iff _ _ p).mp hp (idx x₁) (idx x₂) hne_idx
    rw [funcBSymbolDistMatrix₂_apply] at hp_ij
    simp only [hne_idx, ↓reduceIte, hidx] at hp_ij
    have hfval := funcValBSymbolDist_le f b (x₁ := x₁) (x₂ := x₂)
    change (2 * t + b) - TauCeti.bSymbolDist b x₁ x₂ ≤
      TauCeti.bSymbolDist b (p (idx x₁)) (p (idx x₂))
    omega

end GenericBounds

end Papers.arxiv_2503_12894
