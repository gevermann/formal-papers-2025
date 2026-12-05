module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Cloitre's Self-Generating
   Sequence", arXiv:2501.00784v1, https://arxiv.org/abs/2501.00784v1. Original paper copyright (c)
   2025 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00784.UniversalAutomata

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 7 Universal Multi-Track Automata (Part 2: `r_n` through `w_n` and Table 1)

This module completes the Section 7 (`cloitre.tex:599-605`) universal multi-track finite automaton
constructions from Jeffrey Shallit, *Cloitre's Self-Generating Sequence* (`arXiv:2501.00784v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Universal multi-track DFAOs**:
   `universal_dfao_genRSeq` (`r_n ∈ {0, 1, 2, 4}`), `universal_dfao_genSigmaSeq`
   (`\sigma_n ∈ {0, 1, 2, 4, 8}`), and `universal_dfao_genHSeq` (`h_n ∈ {-4, ..., 4}`).
2. **Universal multi-track synchronized DFAs**:
   `universal_dfa_genGSeq` (`g_n`) and `universal_dfa_genWSeq` (`w_n`).
3. **Combined Section 7 Table 1 theorems**:
   `universal_table1_infinite_prefix` (all `13` Table 1 sequence analogues and `genWSeq` for every
   `{-1, 1}` unfolding sequence prefix) and `universal_table1_finite_word` (simultaneous finite
   automata over all finite unfolding instruction words `f : List ℤ`).

## Main declarations

- `Papers.arxiv_2501_00784.universal_dfao_genRSeq`, `universal_dfao_genSigmaSeq`,
  `universal_dfao_genHSeq`.
- `Papers.arxiv_2501_00784.universal_dfa_genGSeq`, `universal_dfa_genWSeq`.
- `Papers.arxiv_2501_00784.universal_table1_infinite_prefix`,
  `Papers.arxiv_2501_00784.universal_table1_finite_word`.

## Source correspondence

- Section 7 (`cloitre.tex`, lines 599–605): single finite automata
  computing every Table 1 analogue and `w_n` simultaneously over all finite unfolding words.

## Formalization Notes

None in this module; Section 7 boundary discrepancies for Theorem 1 and OEIS A091960 are
documented in `GeneralPaperfolding.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00784

/-! ### 1. Universal DFAO for `genRSeq` -/

private lemma genESeq_one_eq {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    genESeq f 1 =
      if f 0 = f 2 then (if f 0 = f 1 then 2 else 1)
      else (if f 0 = f 1 then 4 else 2) := by
  rw [genESeq_eq_block hf (by omega : 1 ≤ 1)]
  by_cases h02 : f 0 = f 2
  · simp [h02]
  · have he0 := genEps_two_mul hf 0
    simp only [mul_zero, Nat.zero_mod] at he0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h02)]
    dsimp only
    simp only [h02, ↓reduceIte, Nat.sub_self, Nat.zero_div, Nat.zero_mod, mul_zero, zero_add, he0]
    rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
      simp [h0, h1, h2] at h02 ⊢

private lemma genESeq_two_of_c0 {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1)
    (h02 : f 0 = f 2) :
    genESeq f 2 = 3 := by
  rw [genESeq_eq_block hf (by omega : 1 ≤ 2)]
  have hne : ¬ (f 0 = f 2 ∧ (2 : ℕ) = 1) := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  dsimp only
  have he0 := genEps_two_mul hf 0
  simp only [mul_zero, Nat.zero_mod] at he0
  simp only [h02, ↓reduceIte, show 2 - 1 - 1 = 0 by rfl, Nat.zero_div, Nat.zero_mod,
    mul_zero, zero_add, he0]
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;> rcases hf 2 with h2 | h2 <;>
    simp [h0, h1, h2] at h02 ⊢

private def rStepVal (u v : Fin 2) (rem : Fin 3) : ℕ :=
  if rem.1 = 0 then offVal u v 1 - offVal u v 0
  else if rem.1 = 1 then offVal u v 2 - offVal u v 1
  else 6 + (if u.1 = 0 then 3 else 2) - offVal u v 2

private def genRCond1 (s : ℕ) (_ : List Bool) (x : Fin 1 → ℕ) : Prop :=
  s = 0 ∧ x 0 = 0

private def genRCond2 (s : ℕ) (fBits : List Bool) (x : Fin 1 → ℕ) : Prop :=
  x 0 = 1 ∧
    ((s = 1 ∧ ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧
        ofFoldBits fBits 0 ≠ ofFoldBits fBits 1) ∨
      (s = 2 ∧
        ((ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ ofFoldBits fBits 0 = ofFoldBits fBits 1) ∨
         (ofFoldBits fBits 0 ≠ ofFoldBits fBits 2 ∧ ofFoldBits fBits 0 ≠ ofFoldBits fBits 1))) ∨
      (s = 4 ∧ ofFoldBits fBits 0 ≠ ofFoldBits fBits 2 ∧
        ofFoldBits fBits 0 = ofFoldBits fBits 1))

private def genRCond3 (s : ℕ) (fBits : List Bool) (x : Fin 1 → ℕ) : Prop :=
  ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ x 0 = 2 ∧
    ((s = 1 ∧ ofFoldBits fBits 0 = ofFoldBits fBits 1) ∨
     (s = 2 ∧ ofFoldBits fBits 0 ≠ ofFoldBits fBits 1))

private def genRCondBlock (c0 : Fin 2) (s : ℕ) (fBits : List Bool) (x : Fin 1 → ℕ) : Prop :=
  (ofFoldBits fBits 0 = ofFoldBits fBits 2 ↔ c0 = 1) ∧
    ∃ u v : Fin 2, ∃ rem : Fin 3, ∃ r < 2 ^ fBits.length,
      3 * r + (c0.1 + rem.1 + 2) = x 0 ∧
      2 * r < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r) = u.1 ∧
      2 * r + 1 < 2 ^ fBits.length ∧ genEps (ofFoldBits fBits) (2 * r + 1) = v.1 ∧
      rStepVal u v rem = s

private lemma genRSeq_eq_val_iff {fBits : List Bool} {s : ℕ} {x : Fin 1 → ℕ}
    (hx0 : x 0 < 2 ^ fBits.length) :
    (genRCond1 s fBits x ∨ genRCond2 s fBits x ∨ genRCond3 s fBits x ∨
      genRCondBlock 1 s fBits x ∨ genRCondBlock 0 s fBits x) ↔
      genRSeq (ofFoldBits fBits) (x 0) = s := by
  let f := ofFoldBits fBits
  have hf := ofFoldBits_mem fBits
  rcases eq_or_ne (x 0) 0 with h0 | hn0
  · rw [h0, genRSeq_zero]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨hx1, _⟩ | ⟨_, hx2, _⟩ |
          ⟨_, u, v, rem, r, _, hr, _⟩ | ⟨_, u, v, rem, r, _, hr, _⟩)
      · rfl
      · omega
      · omega
      · omega
      · omega
    · rintro rfl; exact Or.inl ⟨rfl, h0⟩
  · have hpos : 1 ≤ x 0 := Nat.pos_of_ne_zero hn0
    rcases eq_or_ne (x 0) 1 with h1 | hn1
    · rw [h1]
      have hgen : genRSeq (ofFoldBits fBits) 1 =
          if f 0 = f 2 then (if f 0 = f 1 then 2 else 1)
          else (if f 0 = f 1 then 4 else 2) := by
        rw [show (1 : ℕ) = 0 + 1 by rfl, genRSeq_succ, genESeq_zero, Nat.sub_zero,
          genESeq_one_eq hf]
      rw [hgen]
      by_cases h02 : f 0 = f 2 <;> by_cases h01 : f 0 = f 1
      · simp only [eq_true h02, eq_true h01, ↓reduceIte]
        constructor
        · rintro (⟨_, hx0'⟩ | ⟨_, hbr⟩ | ⟨_, hx2, _⟩ |
              ⟨_, u, v, rem, r, _, hr, _⟩ | ⟨_, u, v, rem, r, _, hr, _⟩) <;> try omega
          rcases hbr with ⟨rfl, _, h01'⟩ | ⟨rfl, _⟩ | ⟨rfl, h02', _⟩
          · exact absurd h01 h01'
          · rfl
          · exact absurd h02 h02'
        · intro hs; exact Or.inr (Or.inl ⟨h1, Or.inr (Or.inl ⟨hs.symm, Or.inl ⟨h02, h01⟩⟩)⟩)
      · simp only [eq_true h02, eq_false h01, ↓reduceIte]
        constructor
        · rintro (⟨_, hx0'⟩ | ⟨_, hbr⟩ | ⟨_, hx2, _⟩ |
              ⟨_, u, v, rem, r, _, hr, _⟩ | ⟨_, u, v, rem, r, _, hr, _⟩) <;> try omega
          rcases hbr with ⟨rfl, _⟩ | ⟨rfl, ⟨_, h01'⟩ | ⟨h02', _⟩⟩ | ⟨rfl, h02', _⟩
          · rfl
          · exact absurd h01' h01
          · exact absurd h02 h02'
          · exact absurd h02 h02'
        · intro hs; exact Or.inr (Or.inl ⟨h1, Or.inl ⟨hs.symm, h02, h01⟩⟩)
      · simp only [eq_false h02, eq_true h01, ↓reduceIte]
        constructor
        · rintro (⟨_, hx0'⟩ | ⟨_, hbr⟩ | ⟨_, hx2, _⟩ |
              ⟨_, u, v, rem, r, _, hr, _⟩ | ⟨_, u, v, rem, r, _, hr, _⟩) <;> try omega
          rcases hbr with ⟨rfl, h02', _⟩ | ⟨rfl, ⟨h02', _⟩ | ⟨_, h01'⟩⟩ | ⟨rfl, _⟩
          · exact absurd h02' h02
          · exact absurd h02' h02
          · exact absurd h01 h01'
          · rfl
        · intro hs; exact Or.inr (Or.inl ⟨h1, Or.inr (Or.inr ⟨hs.symm, h02, h01⟩)⟩)
      · simp only [eq_false h02, eq_false h01, ↓reduceIte]
        constructor
        · rintro (⟨_, hx0'⟩ | ⟨_, hbr⟩ | ⟨_, hx2, _⟩ |
              ⟨_, u, v, rem, r, _, hr, _⟩ | ⟨_, u, v, rem, r, _, hr, _⟩) <;> try omega
          rcases hbr with ⟨rfl, h02', _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, h01'⟩
          · exact absurd h02' h02
          · rfl
          · exact absurd h01' h01
        · intro hs; exact Or.inr (Or.inl ⟨h1, Or.inr (Or.inl ⟨hs.symm, Or.inr ⟨h02, h01⟩⟩)⟩)
    · have hge2 : 2 ≤ x 0 := by omega
      rcases eq_or_ne (x 0) 2 with h2 | hn2
      · by_cases h02 : f 0 = f 2
        · have hgen : genRSeq (ofFoldBits fBits) 2 =
              3 - (if f 0 = f 1 then 2 else 1) := by
            rw [show (2 : ℕ) = 1 + 1 by rfl, genRSeq_succ, genESeq_two_of_c0 hf h02,
              genESeq_one_eq hf]
            have h02' : ofFoldBits fBits 0 = ofFoldBits fBits 2 := h02
            simp only [eq_true h02', ↓reduceIte]
            rfl
          rw [h2, hgen]
          constructor
          · rintro (⟨_, hx0'⟩ | ⟨hx1, _⟩ | ⟨_, _, hbr⟩ |
                ⟨hc0, u, v, rem, r, _, hr, _⟩ | ⟨hc0, _⟩)
            · omega
            · omega
            · rcases hbr with ⟨rfl, h01⟩ | ⟨rfl, h01⟩ <;> simp [f, h01]
            · have hc1 : ((1 : Fin 2) : ℕ) = 1 := rfl
              rw [hc1] at hr; omega
            · have h0_eq : (0 : Fin 2) = 1 := hc0.mp h02
              simp at h0_eq
          · intro hs
            refine Or.inr (Or.inr (Or.inl ⟨h02, h2, ?_⟩))
            by_cases h01 : f 0 = f 1
            · simp only [h01, ↓reduceIte] at hs; exact Or.inl ⟨hs.symm, h01⟩
            · simp only [h01, ↓reduceIte] at hs; exact Or.inr ⟨hs.symm, h01⟩
        · set c0 : Fin 2 := 0
          have hc0_iff : f 0 = f 2 ↔ c0 = 1 := by simp [c0, h02]
          have hge_blk : c0.1 + 2 ≤ x 0 := by dsimp [c0]; omega
          let m := x 0 - 2 - c0.1
          let r := m / 3
          have hrem_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
          let rem0 : Fin 3 := ⟨m % 3, hrem_lt⟩
          have heu : genEps f (2 * r) ≤ 1 := genEps_le_one _ _
          have hev : genEps f (2 * r + 1) ≤ 1 := genEps_le_one _ _
          let u0 : Fin 2 := ⟨genEps f (2 * r), by omega⟩
          let v0 : Fin 2 := ⟨genEps f (2 * r + 1), by omega⟩
          have hblk : genRSeq f (x 0) = rStepVal u0 v0 rem0 := by
            obtain ⟨k, hk⟩ : ∃ k, k + 1 = x 0 := ⟨x 0 - 1, by omega⟩
            rw [← hk, genRSeq_succ, genESeq_eq_block hf (by omega : 1 ≤ k + 1),
              genESeq_eq_block hf (by omega : 1 ≤ k)]
            have h02' : ofFoldBits fBits 0 ≠ ofFoldBits fBits 2 := h02
            have hns1 : ¬ (ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ k + 1 = 1) :=
              fun h ↦ h02' h.1
            have hns0 : ¬ (ofFoldBits fBits 0 = ofFoldBits fBits 2 ∧ k = 1) :=
              fun h ↦ h02' h.1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hns1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hns0)]
            dsimp only
            simp only [eq_false h02', ↓reduceIte, Nat.sub_zero]
            have hm_eq : m = 0 := by omega
            have hr0 : r = 0 := by omega
            have hrem0 : rem0 = 0 := Fin.ext (by dsimp [rem0]; omega)
            have hk_eq : k = 1 := by omega
            simp only [hk_eq, Nat.add_sub_cancel,
              show (1 : ℕ) / 3 = 0 by rfl, show (1 : ℕ) % 3 = 1 by rfl, mul_zero,
              hrem0]
            have he0 : genEps (ofFoldBits fBits) 0 ≤ 1 := genEps_le_one _ _
            have he1 : genEps (ofFoldBits fBits) 1 ≤ 1 := genEps_le_one _ _
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he0 with hu' | hu' <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he1 with hv' | hv' <;>
              by_cases h01 : ofFoldBits fBits 0 = ofFoldBits fBits 1 <;>
              simp [f, u0, v0, hr0, hu', hv', h01, rStepVal, offVal_def]
          rw [hblk]
          constructor
          · rintro (⟨_, hx0'⟩ | ⟨hx1, _⟩ | ⟨h02', _⟩ |
                ⟨hc0', _⟩ | ⟨_, u, v, rem, r', _, hr', _, hu', _, hv', hs⟩)
            · omega
            · omega
            · exact absurd h02' h02
            · exact absurd (hc0'.mpr rfl) h02
            · have hr'0 : r' = 0 ∧ rem.1 = 0 := by
                have hc0v : ((0 : Fin 2) : ℕ) = 0 := rfl
                rw [hc0v] at hr'; omega
              rcases hr'0 with ⟨rfl, hrem_eq⟩
              have hr_val : r = 0 := by omega
              have hu_eq : u = u0 := Fin.ext (by simpa [u0, hr_val] using hu'.symm)
              have hv_eq : v = v0 := Fin.ext (by simpa [v0, hr_val] using hv'.symm)
              have hrem_eq' : rem = rem0 := by
                ext; dsimp only [rem0]; omega
              rw [← hs, hu_eq, hv_eq, hrem_eq']
          · intro hs
            refine Or.inr (Or.inr (Or.inr (Or.inr
              ⟨hc0_iff, u0, v0, rem0, r, by omega, ?_, by omega, rfl, by omega, rfl, hs⟩)))
            have hc0v : c0.1 = 0 := rfl
            dsimp only [rem0]; omega
      · have hge3 : 3 ≤ x 0 := by omega
        let c0 : Fin 2 := if f 0 = f 2 then 1 else 0
        have hc0_iff : f 0 = f 2 ↔ c0 = 1 := by
          by_cases h02 : f 0 = f 2 <;> simp [c0, h02]
        have hc0_le : c0.1 ≤ 1 := Nat.le_of_lt_succ c0.isLt
        let m := x 0 - 2 - c0.1
        let r := m / 3
        have hdiv : 3 * r + m % 3 = m := Nat.div_add_mod m 3
        have hrem_lt : m % 3 < 3 := Nat.mod_lt m (by omega)
        let rem0 : Fin 3 := ⟨m % 3, hrem_lt⟩
        have heu : genEps f (2 * r) ≤ 1 := genEps_le_one _ _
        have hev : genEps f (2 * r + 1) ≤ 1 := genEps_le_one _ _
        let u0 : Fin 2 := ⟨genEps f (2 * r), by omega⟩
        let v0 : Fin 2 := ⟨genEps f (2 * r + 1), by omega⟩
        have hblk : genRSeq f (x 0) = rStepVal u0 v0 rem0 := by
          obtain ⟨k, hk⟩ : ∃ k, k + 1 = x 0 := ⟨x 0 - 1, by omega⟩
          rw [← hk, genRSeq_succ, genESeq_eq_block hf (by omega : 1 ≤ k + 1),
            genESeq_eq_block hf (by omega : 1 ≤ k)]
          have hns1 : ¬ (f 0 = f 2 ∧ k + 1 = 1) := by omega
          have hns0 : ¬ (f 0 = f 2 ∧ k = 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hns1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hns0)]
          dsimp only
          have hc0_val : (if f 0 = f 2 then 1 else 0) = c0.1 := by
            by_cases h02 : f 0 = f 2 <;> simp [c0, h02]
          rw [hc0_val]
          have hm1 : k + 1 - 1 - c0.1 = m + 1 := by omega
          have hm0 : k - 1 - c0.1 = m := by omega
          rw [hm1, hm0]
          have hrem_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hrem_cases with hm_eq | hm_eq | hm_eq
          · have hq1 : (m + 1) / 3 = r := by omega
            have hq2 : (m + 1) % 3 = 1 := by omega
            have hr0' : m / 3 = r := rfl
            rw [hq1, hq2, hr0', hm_eq]
            have hrem0_val : rem0.1 = 0 := hm_eq
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              (dsimp only [f] at hu hv
               simp [rStepVal, offVal_def, hrem0_val, u0, v0, f, hu, hv])
          · have hq1 : (m + 1) / 3 = r := by omega
            have hq2 : (m + 1) % 3 = 2 := by omega
            have hr0' : m / 3 = r := rfl
            rw [hq1, hq2, hr0', hm_eq]
            have hrem0_val : rem0.1 = 1 := hm_eq
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              (dsimp only [f] at hu hv
               simp [rStepVal, offVal_def, hrem0_val, u0, v0, f, hu, hv])
          · have hq1 : (m + 1) / 3 = r + 1 := by omega
            have hq2 : (m + 1) % 3 = 0 := by omega
            have hr0' : m / 3 = r := rfl
            have henext : genEps f (2 * (r + 1)) = 1 - genEps f (2 * r) := by
              rw [show 2 * (r + 1) = 2 * r + 2 by ring, genEps_two_mul_add_two hf r]
            rw [hq1, hq2, hr0', hm_eq, henext]
            have hrem0_val : rem0.1 = 2 := hm_eq
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp heu with hu | hu <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hev with hv | hv <;>
              (dsimp only [f] at hu hv
               simp [rStepVal, offVal_def, hrem0_val, u0, v0, f, hu, hv]
               omega)
        rw [hblk]
        have hcheck_block : ∀ (c0' : Fin 2),
            genRCondBlock c0' s fBits x →
              (c0' = c0 → rStepVal u0 v0 rem0 = s) ∧ (c0' ≠ c0 → False) := by
          intro c0' ⟨hc0', u, v, rem, r', _, hr', _, hu', _, hv', hs⟩
          constructor
          · rintro rfl
            have hrem_lt : rem.1 < 3 := rem.isLt
            have hr_eq : r' = r ∧ rem.1 = rem0.1 := by
              dsimp only [rem0]; omega
            rcases hr_eq with ⟨rfl, hrem_eq⟩
            have hu_eq : u = u0 := Fin.ext (by simpa [u0] using hu'.symm)
            have hv_eq : v = v0 := Fin.ext (by simpa [v0] using hv'.symm)
            have hrem_ext : rem = rem0 := Fin.ext hrem_eq
            rw [← hs, hu_eq, hv_eq, hrem_ext]
          · intro hne
            have hc_eq : c0' = 1 ↔ c0 = 1 := hc0'.symm.trans hc0_iff
            fin_cases c0' <;> by_cases h02' : f 0 = f 2 <;> simp [c0, h02'] at hne hc_eq
        constructor
        · rintro (⟨_, hx0'⟩ | ⟨hx1, _⟩ | ⟨_, hx2, _⟩ | hb1 | hb0)
          · omega
          · omega
          · omega
          · by_cases h1c : (1 : Fin 2) = c0
            · exact (hcheck_block 1 hb1).1 h1c
            · exact False.elim ((hcheck_block 1 hb1).2 h1c)
          · by_cases h0c : (0 : Fin 2) = c0
            · exact (hcheck_block 0 hb0).1 h0c
            · exact False.elim ((hcheck_block 0 hb0).2 h0c)
        · intro hs
          by_cases h02 : f 0 = f 2
          · have hc1 : c0 = 1 := hc0_iff.mp h02
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1 ▸ hc0_iff, u0, v0, rem0, r, by omega,
              ?_, by omega, rfl, by omega, rfl, hs⟩)))
            have hrem_v : rem0.1 = m % 3 := rfl
            have hc_v : c0.1 = 1 := by simp [hc1]
            omega
          · have hc0' : c0 = 0 := by simp [c0, h02]
            refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hc0' ▸ hc0_iff, u0, v0, rem0, r, by omega,
              ?_, by omega, rfl, by omega, rfl, hs⟩)))
            have hrem_v : rem0.1 = m % 3 := rfl
            have hc_v : c0.1 = 0 := by simp [hc0']
            omega

private lemma hasMultiTrackDFA_genRSeq_eq (s : ℕ) :
    HasMultiTrackDFA 1 (fun fBits x ↦ genRSeq (ofFoldBits fBits) (x 0) = s) := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 1 0 1
  have h02 := hasMultiTrackDFA_foldBit_eq_foldBit 1 0 2
  have hC1 : HasMultiTrackDFA 1 (genRCond1 s) :=
    (hasMultiTrackDFA_prop 1 (s = 0)).and (hasMultiTrackDFA_eq_const 1 0 0)
  have hC2 : HasMultiTrackDFA 1 (genRCond2 s) :=
    (hasMultiTrackDFA_eq_const 1 0 1).and
      (((hasMultiTrackDFA_prop 1 (s = 1)).and (h02.and h01.not)).or
        (((hasMultiTrackDFA_prop 1 (s = 2)).and ((h02.and h01).or (h02.not.and h01.not))).or
         ((hasMultiTrackDFA_prop 1 (s = 4)).and (h02.not.and h01))))
  have hC3 : HasMultiTrackDFA 1 (genRCond3 s) :=
    h02.and ((hasMultiTrackDFA_eq_const 1 0 2).and
      (((hasMultiTrackDFA_prop 1 (s = 1)).and h01).or
       ((hasMultiTrackDFA_prop 1 (s = 2)).and h01.not)))
  have hBlk (c0 : Fin 2) : HasMultiTrackDFA 1 (genRCondBlock c0 s) := by
    have hc : HasMultiTrackDFA 1 (fun fBits _ ↦ ofFoldBits fBits 0 = ofFoldBits fBits 2 ↔ c0 = 1) :=
      h02.iff (hasMultiTrackDFA_prop 1 (c0 = 1))
    refine hc.and (hasMultiTrackDFA_exists_fin fun u ↦ hasMultiTrackDFA_exists_fin fun v ↦
      hasMultiTrackDFA_exists_fin fun rem ↦ ?_)
    exact (((((hasMultiTrackDFA_linEq_two 2 0 1 3 (c0.1 + rem.1 + 2) 1 0).and
          (hasMultiTrackDFA_genEps_two_mul 2 0 u)).and
        ((hasMultiTrackDFA_genEps_two_mul_add_one 2 0 v).and
          (hasMultiTrackDFA_prop 2 (rStepVal u v rem = s)))).exists_lt).congr
      fun _ _ _ ↦ by
        have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
        simp only [Fin.cons_zero, h1, Fin.cons_succ, one_mul, add_zero, and_assoc])
  refine (hC1.or (hC2.or (hC3.or ((hBlk 1).or (hBlk 0))))).congr fun fBits x hx ↦ ?_
  exact genRSeq_eq_val_iff (hx 0)

/-- **Universal multi-track DFAO for `genRSeq`**: a single finite `TauCeti.DFAO` computes
`genRSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genRSeq :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℕ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genRSeq (ofFoldBits fBits) n := by
  let val : Fin 4 → ℕ := ![0, 1, 2, 4]
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genRSeq (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ hasMultiTrackDFA_genRSeq_eq (val j))
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, by simp [val]⟩
  · rcases genRSeq_mem_one_two_four (ofFoldBits fBits) (ofFoldBits_mem fBits)
      (Nat.pos_of_ne_zero hn0) with h | h | h
    · exact ⟨1, by simp [val, h]⟩
    · exact ⟨2, by simp [val, h]⟩
    · exact ⟨3, by simp [val, h]⟩

/-! ### 2. Universal DFAO for `genSigmaSeq` -/

private lemma genSigmaSeq_cases {f : ℕ → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) {n : ℕ} (hn : 1 ≤ n) :
    genSigmaSeq f n =
      if (f 0 = f 1 ↔ n % 2 = 1) then genRSeq f n else 2 * genRSeq f n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : ¬ (2 * k) % 2 = 1 := by omega
    by_cases h01 : f 0 = f 1
    · simp only [h01, hmod, iff_false, not_true_eq_false, ↓reduceIte]
      exact genSigmaSeq_even_of_eq f hf h01 k
    · simp only [h01, hmod, ↓reduceIte]
      exact genSigmaSeq_even_of_ne f hf h01 k
  · have hmod : (2 * k + 1) % 2 = 1 := by omega
    by_cases h01 : f 0 = f 1
    · simp only [h01, hmod, ↓reduceIte]
      exact genSigmaSeq_odd_of_eq f hf h01 k
    · simp only [h01, hmod, iff_true, ↓reduceIte]
      exact genSigmaSeq_odd_of_ne f hf h01 k

/-- **Universal multi-track DFAO for `genSigmaSeq`**: a single finite `TauCeti.DFAO` computes
`genSigmaSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genSigmaSeq :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℕ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genSigmaSeq (ofFoldBits fBits) n := by
  let val : Fin 5 → ℕ := ![0, 1, 2, 4, 8]
  let rval : Fin 4 → ℕ := ![0, 1, 2, 4]
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 1 0 1
  have hodd := hasMultiTrackDFA_mod2_eq 1 0 1 (by omega)
  have hsame := h01.iff hodd
  have hpos := hasMultiTrackDFA_ge_const 1 0 1
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genSigmaSeq (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, by simp [val]⟩
    · have hr := genRSeq_mem_one_two_four (ofFoldBits fBits) (ofFoldBits_mem fBits)
        (Nat.pos_of_ne_zero hn0)
      rw [genSigmaSeq_cases (ofFoldBits_mem fBits) (Nat.pos_of_ne_zero hn0)]
      split_ifs <;> rcases hr with h | h | h
      · exact ⟨1, by simp [val, h]⟩
      · exact ⟨2, by simp [val, h]⟩
      · exact ⟨3, by simp [val, h]⟩
      · exact ⟨2, by simp [val, h]⟩
      · exact ⟨3, by simp [val, h]⟩
      · exact ⟨4, by simp [val, h]⟩
  · have h_match : HasMultiTrackDFA 1 (fun fBits x ↦
        (val j = 0 ∧ x 0 = 0) ∨
        (1 ≤ x 0 ∧ (ofFoldBits fBits 0 = ofFoldBits fBits 1 ↔ x 0 % 2 = 1) ∧
          genRSeq (ofFoldBits fBits) (x 0) = val j) ∨
        (1 ≤ x 0 ∧ ¬ (ofFoldBits fBits 0 = ofFoldBits fBits 1 ↔ x 0 % 2 = 1) ∧
          ∃ r : Fin 4, 2 * rval r = val j ∧ genRSeq (ofFoldBits fBits) (x 0) = rval r)) :=
      ((hasMultiTrackDFA_prop 1 (val j = 0)).and (hasMultiTrackDFA_eq_const 1 0 0)).or
        ((hpos.and (hsame.and (hasMultiTrackDFA_genRSeq_eq (val j)))).or
          (hpos.and (hsame.not.and (hasMultiTrackDFA_exists_fin fun r ↦
            (hasMultiTrackDFA_prop 1 (2 * rval r = val j)).and
              (hasMultiTrackDFA_genRSeq_eq (rval r))))))
    refine h_match.congr fun fBits x _ ↦ ?_
    rcases eq_or_ne (x 0) 0 with h0 | hn0
    · rw [h0, genSigmaSeq_zero]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hx1, _⟩ | ⟨hx1, _⟩)
        · exact hj.symm
        · omega
        · omega
      · intro hs; exact Or.inl ⟨hs.symm, rfl⟩
    · have hx0pos : 1 ≤ x 0 := Nat.pos_of_ne_zero hn0
      have hr_mem := genRSeq_mem_one_two_four (ofFoldBits fBits) (ofFoldBits_mem fBits) hx0pos
      rw [genSigmaSeq_cases (ofFoldBits_mem fBits) hx0pos]
      by_cases hs : ofFoldBits fBits 0 = ofFoldBits fBits 1 ↔ x 0 % 2 = 1
      · simp only [hs, hx0pos, ↓reduceIte, not_true_eq_false, false_and, true_and, or_false]
        constructor
        · rintro (⟨_, h0'⟩ | h)
          · omega
          · exact h
        · intro h; exact Or.inr h
      · simp only [hs, hx0pos, ↓reduceIte, not_false_eq_true, false_and, true_and, false_or]
        constructor
        · rintro (⟨_, h0'⟩ | ⟨r, hmul, hr'⟩)
          · omega
          · rw [hr', hmul]
        · intro h
          rcases hr_mem with hr | hr | hr
          · exact Or.inr ⟨1, by simp [rval]; omega, by simp [rval, hr]⟩
          · exact Or.inr ⟨2, by simp [rval]; omega, by simp [rval, hr]⟩
          · exact Or.inr ⟨3, by simp [rval]; omega, by simp [rval, hr]⟩

/-! ### 3. Universal DFA for `genGSeq` and Universal DFAO for `genHSeq` -/

private lemma hasMultiTrackDFA_g_mod3_const (a c d : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ q < 2 ^ fBits.length, 3 * q + a = x 0 ∧ c * q + d = x 1) :=
  (((hasMultiTrackDFA_linEq_two 3 0 1 3 a 1 0).and
    (hasMultiTrackDFA_linEq_two 3 0 2 c d 1 0)).exists_lt).congr fun _ _ _ ↦ by
      have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
      simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero]

private lemma hasMultiTrackDFA_g_mod3_eps (a c d : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ e : Fin 2, ∃ q < 2 ^ fBits.length,
        3 * q + a = x 0 ∧ genEps (ofFoldBits fBits) q = e.1 ∧ c * q + (d + e.1) = x 1) :=
  hasMultiTrackDFA_exists_fin fun e ↦
    ((((hasMultiTrackDFA_linEq_two 3 0 1 3 a 1 0).and
        (hasMultiTrackDFA_genEps_val 3 0 e)).and
      (hasMultiTrackDFA_linEq_two 3 0 2 c (d + e.1) 1 0)).exists_lt).congr fun _ _ _ ↦ by
        have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
        have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
        simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero, and_assoc]

/-- Graph relation `x 1 = genGSeq (ofFoldBits fBits) (x 0)` is multi-track DFA recognizable. -/
theorem hasMultiTrackDFA_genGSeq :
    HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genGSeq (ofFoldBits fBits) (x 0)) := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 2 0 1
  have h_zero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have h_one := (hasMultiTrackDFA_eq_const 2 0 1).and (hasMultiTrackDFA_eq_const 2 1 1)
  have h_eq := h_zero.or (h_one.or
    ((hasMultiTrackDFA_g_mod3_const 2 2 2).or
      ((hasMultiTrackDFA_g_mod3_eps 3 2 2).or (hasMultiTrackDFA_g_mod3_eps 4 2 3))))
  have h_ne := h_zero.or
    ((hasMultiTrackDFA_g_mod3_const 1 2 0).or
      ((hasMultiTrackDFA_g_mod3_eps 2 2 0).or (hasMultiTrackDFA_g_mod3_eps 3 2 1)))
  refine ((h01.and h_eq).or (h01.not.and h_ne)).congr fun fBits x hx ↦ ?_
  have hx0 := hx 0
  have hf := ofFoldBits_mem fBits
  by_cases hfeq : ofFoldBits fBits 0 = ofFoldBits fBits 1
  · simp only [eq_true hfeq, true_and, not_true_eq_false, false_and, or_false]
    rcases nat_cases_mod3_ge2 (x 0) with h0 | h1 | ⟨q, hq | hq | hq⟩
    · rw [h0, genGSeq_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨hx1, _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · rw [h1, genGSeq_one_of_eq hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨_, hy⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · rw [hq, genGSeq_three_mul_add_two_of_eq hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', hy'⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inr (Or.inl ⟨q, by omega, rfl, hy.symm⟩))
    · rw [hq, genGSeq_three_mul_add_three_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hy'⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
    · rw [hq, genGSeq_three_mul_add_four_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hy'⟩)
        · omega
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
  · simp only [eq_false hfeq, false_and, not_false_eq_true, true_and, false_or]
    rcases nat_cases_mod3_ge1 (x 0) with h0 | ⟨q, hq | hq | hq⟩
    · rw [h0, genGSeq_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · rw [hq, genGSeq_three_mul_add_one_of_ne hf hfeq]
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', hy'⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hy; exact Or.inr (Or.inl ⟨q, by omega, rfl, hy.symm⟩)
    · rw [hq, genGSeq_three_mul_add_two_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hy'⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hy
        refine Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega
    · rw [hq, genGSeq_three_mul_add_three_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx0', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hy'⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hy
        refine Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega

/-- **Universal multi-track synchronized DFA for `genGSeq`**: a single finite `DFA` recognizes
`y = genGSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genGSeq :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genGSeq (ofFoldBits fBits) n) :=
  hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genGSeq (ofFoldBits fBits) n)
    hasMultiTrackDFA_genGSeq

private lemma genGSeq_le_self (f : ℕ → ℤ) (n : ℕ) : genGSeq f n ≤ n := by
  rw [genGSeq_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Universal multi-track DFAO for `genHSeq`**: a single finite `TauCeti.DFAO` computes
`genHSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n < 2 ^ fBits.length`. -/
theorem universal_dfao_genHSeq :
    ∃ (N : ℕ) (M : TauCeti.DFAO (Bool × Fin 2) (Fin N) ℤ),
      ∀ (fBits : List Bool) (n : ℕ), n < 2 ^ fBits.length →
        M.output (M.eval (fBits.zip (Computability.paddedDigits 2 n fBits.length))) =
          genHSeq (ofFoldBits fBits) n := by
  let val : Fin 9 → ℤ := fun j ↦ (j.1 : ℤ) - 4
  have hval_eq : ∀ j : Fin 9, val j = (j.1 : ℤ) - 4 := fun _ ↦ rfl
  refine hasMultiTrackDFA_to_dfao (fun fBits n ↦ genHSeq (ofFoldBits fBits) n) val
    (fun fBits n _ ↦ ?_) (fun j ↦ ?_)
  · have hb := genHSeq_bounds (ofFoldBits fBits) (ofFoldBits_mem fBits) n
    refine ⟨⟨(genHSeq (ofFoldBits fBits) n + 4).toNat, by omega⟩, ?_⟩
    rw [hval_eq]
    dsimp only
    omega
  · have hj_cond : HasMultiTrackDFA 1 (fun fBits x ↦
        ∃ y < 2 ^ fBits.length, y = genGSeq (ofFoldBits fBits) (x 0) ∧ 2 * x 0 + j.1 = 3 * y + 4) :=
      (((hasMultiTrackDFA_genGSeq.comap ![1, 0]).and
        (hasMultiTrackDFA_linEq_two 2 1 0 2 j.1 3 4)).exists_lt).congr fun _ _ _ ↦ by
          simp only [Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Function.comp_apply]
          rfl
    refine hj_cond.congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    have hgle := genGSeq_le_self (ofFoldBits fBits) (x 0)
    rw [hval_eq, genHSeq_apply]
    constructor
    · rintro ⟨y, _, hy, hlin⟩
      rw [← hy]
      omega
    · intro hh
      exact ⟨genGSeq (ofFoldBits fBits) (x 0), by omega, rfl, by omega⟩

/-! ### 4. Universal Synchronized DFA for `genWSeq` -/

private lemma hasMultiTrackDFA_le_mod3_const (a b : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ q < 2 ^ fBits.length, 3 * q + a = x 1 ∧ x 0 ≤ 4 * q + b) :=
  (((hasMultiTrackDFA_linEq_two 3 0 2 3 a 1 0).and
    (hasMultiTrackDFA_linLe_two 3 1 0 1 0 4 b)).exists_lt).congr fun _ _ _ ↦ by
      have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
      have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
      simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero]

private lemma hasMultiTrackDFA_le_mod3_eps (a b : ℕ) :
    HasMultiTrackDFA 2 (fun fBits x ↦
      ∃ e : Fin 2, ∃ q < 2 ^ fBits.length,
        3 * q + a = x 1 ∧ genEps (ofFoldBits fBits) q = e.1 ∧ x 0 ≤ 4 * q + (b - e.1)) :=
  hasMultiTrackDFA_exists_fin fun e ↦
    ((((hasMultiTrackDFA_linEq_two 3 0 2 3 a 1 0).and
        (hasMultiTrackDFA_genEps_val 3 0 e)).and
      (hasMultiTrackDFA_linLe_two 3 1 0 1 0 4 (b - e.1))).exists_lt).congr fun _ _ _ ↦ by
        have h1 : (1 : Fin 3) = Fin.succ 0 := rfl
        have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
        simp only [Fin.cons_zero, h1, h2, Fin.cons_succ, one_mul, add_zero, and_assoc]

/-- Comparison relation `x 0 ≤ genEPrime (ofFoldBits fBits) (x 1)` is multi-track DFA
recognizable. -/
theorem hasMultiTrackDFA_le_genEPrime :
    HasMultiTrackDFA 2 (fun fBits x ↦ x 0 ≤ genEPrime (ofFoldBits fBits) (x 1)) := by
  have h01 := hasMultiTrackDFA_foldBit_eq_foldBit 2 0 1
  have h_zero := (hasMultiTrackDFA_eq_const 2 1 0).and (hasMultiTrackDFA_eq_const 2 0 0)
  have h_one := (hasMultiTrackDFA_eq_const 2 1 1).and (hasMultiTrackDFA_linLe_two 2 0 1 1 0 0 1)
  have h_eq := h_zero.or (h_one.or
    ((hasMultiTrackDFA_le_mod3_const 2 2).or
      ((hasMultiTrackDFA_le_mod3_eps 3 4).or (hasMultiTrackDFA_le_mod3_eps 4 5))))
  have h_ne := h_zero.or
    ((hasMultiTrackDFA_le_mod3_const 1 2).or
      ((hasMultiTrackDFA_le_mod3_eps 2 4).or (hasMultiTrackDFA_le_mod3_eps 3 5)))
  refine ((h01.and h_eq).or (h01.not.and h_ne)).congr fun fBits x hx ↦ ?_
  have hx1 := hx 1
  have hf := ofFoldBits_mem fBits
  by_cases hfeq : ofFoldBits fBits 0 = ofFoldBits fBits 1
  · simp only [eq_true hfeq, true_and, not_true_eq_false, false_and, or_false]
    rcases nat_cases_mod3_ge2 (x 1) with h0 | h1 | ⟨q, hq | hq | hq⟩
    · rw [h0, genEPrime_zero]
      constructor
      · rintro (⟨_, hx0⟩ | ⟨hx1', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hx0; exact Or.inl ⟨rfl, by omega⟩
    · rw [h1, genEPrime_one_of_eq hf hfeq]
      constructor
      · rintro (⟨hx1', _⟩ | ⟨_, hx0⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hx0; exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · rw [hq, genEPrime_three_mul_add_two_of_eq hf hfeq]
      constructor
      · rintro (⟨hx1', _⟩ | ⟨hx1', _⟩ | ⟨q', _, hq', hx0⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hx0; exact Or.inr (Or.inr (Or.inl ⟨q, by omega, rfl, hx0⟩))
    · rw [hq, genEPrime_three_mul_add_three_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx1', _⟩ | ⟨hx1', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hx0⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hx0
        refine Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
    · rw [hq, genEPrime_three_mul_add_four_of_eq hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx1', _⟩ | ⟨hx1', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hx0⟩)
        · omega
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hx0
        refine Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩)))
        dsimp only; omega
  · simp only [eq_false hfeq, false_and, not_false_eq_true, true_and, false_or]
    rcases nat_cases_mod3_ge1 (x 1) with h0 | ⟨q, hq | hq | hq⟩
    · rw [h0, genEPrime_zero]
      constructor
      · rintro (⟨_, hx0⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hx0; exact Or.inl ⟨rfl, by omega⟩
    · rw [hq, genEPrime_three_mul_add_one_of_ne hf hfeq]
      constructor
      · rintro (⟨hx1', _⟩ | ⟨q', _, hq', hx0⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', _⟩) <;> omega
      · intro hx0; exact Or.inr (Or.inl ⟨q, by omega, rfl, hx0⟩)
    · rw [hq, genEPrime_three_mul_add_two_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx1', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', he', hx0⟩ | ⟨e, q', _, hq', _⟩)
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
        · omega
      · intro hx0
        refine Or.inr (Or.inr (Or.inl
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega
    · rw [hq, genEPrime_three_mul_add_three_of_ne hf hfeq]
      have he := genEps_le_one (ofFoldBits fBits) q
      constructor
      · rintro (⟨hx1', _⟩ | ⟨q', _, hq', _⟩ |
            ⟨e, q', _, hq', _⟩ | ⟨e, q', _, hq', he', hx0⟩)
        · omega
        · omega
        · omega
        · have hqq : q' = q := by omega
          rw [hqq] at he'; omega
      · intro hx0
        refine Or.inr (Or.inr (Or.inr
          ⟨⟨genEps (ofFoldBits fBits) q, by omega⟩, q, by omega, rfl, rfl, ?_⟩))
        dsimp only; omega

/-- **Universal multi-track synchronized DFA for `genWSeq`**: a single finite `DFA` recognizes
`y = genWSeq (ofFoldBits fBits) n` simultaneously over all `fBits` and `n, y < 2 ^ fBits.length`.
-/
theorem universal_dfa_genWSeq :
    ∃ (N : ℕ) (M : DFA (Bool × Fin 2 × Fin 2) (Fin N)),
      ∀ (fBits : List Bool) (n y : ℕ), n < 2 ^ fBits.length → y < 2 ^ fBits.length →
        (fBits.zip (Computability.pairedDigits 2 n y fBits.length) ∈ M.accepts ↔
          y = genWSeq (ofFoldBits fBits) n) := by
  have hzero := (hasMultiTrackDFA_eq_const 2 0 0).and (hasMultiTrackDFA_eq_const 2 1 0)
  have hmin : HasMultiTrackDFA 2 (fun fBits x ↦
      ∀ t < 2 ^ fBits.length,
        (1 ≤ t ∧ ¬ x 1 ≤ t) → ¬ x 0 ≤ genEPrime (ofFoldBits fBits) t) := by
    have h3 : HasMultiTrackDFA 3 (fun fBits y ↦
        (1 ≤ y 0 ∧ ¬ y 2 ≤ y 0) → ¬ y 1 ≤ genEPrime (ofFoldBits fBits) (y 0)) :=
      ((hasMultiTrackDFA_ge_const 3 0 1).and (hasMultiTrackDFA_le_two 3 2 0).not).imp
        (hasMultiTrackDFA_le_genEPrime.comap ![1, 0]).not
    exact h3.forall_lt.congr fun _ _ _ ↦ by
      have h2 : (2 : Fin 3) = Fin.succ 1 := rfl
      simp only [Fin.cons_zero, h2, Fin.cons_succ]
      rfl
  have hpos := ((hasMultiTrackDFA_ge_const 2 0 1).and (hasMultiTrackDFA_ge_const 2 1 1)).and
    (hasMultiTrackDFA_le_genEPrime.and hmin)
  have hW : HasMultiTrackDFA 2 (fun fBits x ↦ x 1 = genWSeq (ofFoldBits fBits) (x 0)) := by
    refine (hzero.or hpos).congr fun fBits x hx ↦ ?_
    have hx0 := hx 0
    have hx1 := hx 1
    have hf := ofFoldBits_mem fBits
    rcases eq_or_ne (x 0) 0 with h0 | hn0
    · rw [h0, genWSeq_zero]
      constructor
      · rintro (⟨_, hy⟩ | ⟨⟨hge, _⟩, _⟩) <;> omega
      · intro hy; exact Or.inl ⟨rfl, hy⟩
    · have h1 : 1 ≤ x 0 := Nat.pos_of_ne_zero hn0
      have hmin_eq : (∀ t < 2 ^ fBits.length,
          (1 ≤ t ∧ ¬ x 1 ≤ t) → ¬ x 0 ≤ genEPrime (ofFoldBits fBits) t) ↔
          (∀ t, 1 ≤ t → t < x 1 → ¬ x 0 ≤ genEPrime (ofFoldBits fBits) t) := by
        constructor
        · intro h t ht1 htx
          exact h t (by omega) ⟨ht1, by omega⟩
        · intro h t _ ⟨ht1, hnt⟩
          exact h t ht1 (by omega)
      constructor
      · rintro (⟨hx0', _⟩ | ⟨⟨_, hx1_ge⟩, hle, hmin'⟩)
        · omega
        · rw [hmin_eq] at hmin'
          rw [genWSeq_eq_sInf (ofFoldBits fBits) h1]
          have hmem : x 1 ∈ {t : ℕ | 1 ≤ t ∧ x 0 ≤ genEPrime (ofFoldBits fBits) t} :=
            ⟨hx1_ge, hle⟩
          have hs_le : sInf {t : ℕ | 1 ≤ t ∧ x 0 ≤ genEPrime (ofFoldBits fBits) t} ≤ x 1 :=
            Nat.sInf_le hmem
          by_contra hne
          have hlt : sInf {t : ℕ | 1 ≤ t ∧ x 0 ≤ genEPrime (ofFoldBits fBits) t} < x 1 := by
            omega
          have hw_pos : 1 ≤ genWSeq (ofFoldBits fBits) (x 0) := genWSeq_pos _ h1
          have hw_le := le_genEPrime_genWSeq hf h1
          rw [genWSeq_eq_sInf (ofFoldBits fBits) h1] at hw_pos hw_le
          exact hmin' _ hw_pos hlt hw_le
      · intro hy
        rw [hy]
        refine Or.inr ⟨⟨h1, genWSeq_pos _ h1⟩, le_genEPrime_genWSeq hf h1, ?_⟩
        intro t _ ⟨ht1, hnt⟩ hle
        rw [genWSeq_eq_sInf (ofFoldBits fBits) h1] at hnt
        exact hnt (Nat.sInf_le ⟨ht1, hle⟩)
  exact hasMultiTrackDFA_to_paired_dfa (fun fBits n ↦ genWSeq (ofFoldBits fBits) n) hW

/-! ### 5. Unified Section 7 Universal Automaton Theorems for All Table 1 Sequences -/

/-- **Section 7 universal multi-track automata for all Table 1 sequences and `genWSeq`
(infinite unfolding prefixes)**: `14` single finite automata compute every Table 1 sequence
analogue (`infPaperfolding`, `genQ`, `genD`, `genDPrime`, `genEPrime`, `genSPrime`, `genBSeq`,
`genESeq`, `genSSeq`, `genRSeq`, `genSigmaSeq`, `genGSeq`, `genHSeq`) together with `genWSeq`
simultaneously across all `{-1, 1}` unfolding sequences `f : ℕ → ℤ` and all prefix lengths `k`
with `4 * n + 16 < 2 ^ k` (and `y < 2 ^ k`). -/
theorem universal_table1_infinite_prefix :
    ∃ (NP : ℕ) (MP : TauCeti.DFAO (Bool × Fin 2) (Fin NP) ℤ)
      (NQ : ℕ) (MQ : TauCeti.DFAO (Bool × Fin 2) (Fin NQ) ℕ)
      (ND : ℕ) (MD : TauCeti.DFAO (Bool × Fin 2) (Fin ND) ℤ)
      (NDP : ℕ) (MDP : TauCeti.DFAO (Bool × Fin 2) (Fin NDP) ℕ)
      (NEP : ℕ) (MEP : DFA (Bool × Fin 2 × Fin 2) (Fin NEP))
      (NSP : ℕ) (MSP : DFA (Bool × Fin 2 × Fin 2) (Fin NSP))
      (NB : ℕ) (MB : TauCeti.DFAO (Bool × Fin 2) (Fin NB) ℕ)
      (NE : ℕ) (ME : DFA (Bool × Fin 2 × Fin 2) (Fin NE))
      (NS : ℕ) (MS : DFA (Bool × Fin 2 × Fin 2) (Fin NS))
      (NR : ℕ) (MR : TauCeti.DFAO (Bool × Fin 2) (Fin NR) ℕ)
      (NSig : ℕ) (MSig : TauCeti.DFAO (Bool × Fin 2) (Fin NSig) ℕ)
      (NG : ℕ) (MG : DFA (Bool × Fin 2 × Fin 2) (Fin NG))
      (NH : ℕ) (MH : TauCeti.DFAO (Bool × Fin 2) (Fin NH) ℤ)
      (NW : ℕ) (MW : DFA (Bool × Fin 2 × Fin 2) (Fin NW)),
      ∀ (f : ℕ → ℤ), (∀ j, f j = 1 ∨ f j = -1) → ∀ (k n : ℕ), 4 * n + 16 < 2 ^ k →
        let fBits : List Bool := List.ofFn fun j : Fin k ↦ decide (f j = 1)
        let pad := fBits.zip (Computability.paddedDigits 2 n k)
        MP.output (MP.eval pad) = infPaperfolding f n ∧
        MQ.output (MQ.eval pad) = genQ f n ∧
        MD.output (MD.eval pad) = genD f n ∧
        MDP.output (MDP.eval pad) = genDPrime f n ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MEP.accepts ↔
          y = genEPrime f n)) ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MSP.accepts ↔
          y = genSPrime f n)) ∧
        MB.output (MB.eval pad) = genBSeq f n ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ ME.accepts ↔
          y = genESeq f n)) ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MS.accepts ↔
          y = genSSeq f n)) ∧
        MR.output (MR.eval pad) = genRSeq f n ∧
        MSig.output (MSig.eval pad) = genSigmaSeq f n ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MG.accepts ↔
          y = genGSeq f n)) ∧
        MH.output (MH.eval pad) = genHSeq f n ∧
        (∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MW.accepts ↔
          y = genWSeq f n)) := by
  obtain ⟨NP, MP, hMP⟩ := universal_dfao_infPaperfolding
  obtain ⟨NQ, MQ, hMQ⟩ := universal_dfao_genQ
  obtain ⟨ND, MD, hMD⟩ := universal_dfao_genD
  obtain ⟨NDP, MDP, hMDP⟩ := universal_dfao_genDPrime
  obtain ⟨NEP, MEP, hMEP⟩ := universal_dfa_genEPrime
  obtain ⟨NSP, MSP, hMSP⟩ := universal_dfa_genSPrime
  obtain ⟨NB, MB, hMB⟩ := universal_dfao_genBSeq
  obtain ⟨NE, ME, hME⟩ := universal_dfa_genESeq
  obtain ⟨NS, MS, hMS⟩ := universal_dfa_genSSeq
  obtain ⟨NR, MR, hMR⟩ := universal_dfao_genRSeq
  obtain ⟨NSig, MSig, hMSig⟩ := universal_dfao_genSigmaSeq
  obtain ⟨NG, MG, hMG⟩ := universal_dfa_genGSeq
  obtain ⟨NH, MH, hMH⟩ := universal_dfao_genHSeq
  obtain ⟨NW, MW, hMW⟩ := universal_dfa_genWSeq
  refine ⟨NP, MP, NQ, MQ, ND, MD, NDP, MDP, NEP, MEP, NSP, MSP, NB, MB,
    NE, ME, NS, MS, NR, MR, NSig, MSig, NG, MG, NH, MH, NW, MW, ?_⟩
  intro f hf k n hn
  let fBits : List Bool := List.ofFn fun j : Fin k ↦ decide (f j = 1)
  have hlen : fBits.length = k := List.length_ofFn
  have hnk : n < 2 ^ fBits.length := by rw [hlen]; omega
  have hof := ofFoldBits_mem fBits
  have hagree : ∀ j < k, ofFoldBits fBits j = f j := fun j hj ↦ ofFoldBits_ofFn_eq hf k hj
  have hP : MP.output (MP.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      infPaperfolding f n := by
    have h1 := hMP fBits n hnk
    rw [hlen] at h1
    rw [h1]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [infPaperfolding_zero]
    · exact infPaperfolding_congr_lt (Nat.pos_of_ne_zero hn0) (by omega) hagree
  have hQ : MQ.output (MQ.eval (fBits.zip (Computability.paddedDigits 2 n k))) = genQ f n := by
    have h1 := hMQ fBits n hnk
    rw [hlen] at h1
    rw [h1]
    exact genQ_congr_lt (by omega) hagree
  have hD : MD.output (MD.eval (fBits.zip (Computability.paddedDigits 2 n k))) = genD f n := by
    have h1 := hMD fBits n hnk
    rw [hlen] at h1
    rw [h1]
    exact genD_congr_lt (by omega) hagree
  have hDP : MDP.output (MDP.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      genDPrime f n := by
    have h1 := hMDP fBits n hnk
    rw [hlen] at h1
    rw [h1]
    exact genDPrime_congr_lt (by omega) hagree
  have hEP : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MEP.accepts ↔
      y = genEPrime f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hMEP fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genEPrime_congr_lt hof hf hn hagree] at h1
  have hSP : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MSP.accepts ↔
      y = genSPrime f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hMSP fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genSPrime_congr_lt hof hf hn hagree] at h1
  have hB : MB.output (MB.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      genBSeq f n := by
    have h1 := hMB fBits n hnk
    rw [hlen] at h1
    rwa [genBSeq_congr_lt hof hf hn hagree] at h1
  have hE : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ ME.accepts ↔
      y = genESeq f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hME fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genESeq_congr_lt hof hf hn hagree] at h1
  have hS : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MS.accepts ↔
      y = genSSeq f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hMS fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genSSeq_congr_lt hof hf hn hagree] at h1
  have hR : MR.output (MR.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      genRSeq f n := by
    have h1 := hMR fBits n hnk
    rw [hlen] at h1
    rwa [genRSeq_congr_lt hof hf hn hagree] at h1
  have hSig : MSig.output (MSig.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      genSigmaSeq f n := by
    have h1 := hMSig fBits n hnk
    rw [hlen] at h1
    rwa [genSigmaSeq_congr_lt hof hf hn hagree] at h1
  have hG : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MG.accepts ↔
      y = genGSeq f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hMG fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genGSeq_congr_lt hof hf hn hagree] at h1
  have hH : MH.output (MH.eval (fBits.zip (Computability.paddedDigits 2 n k))) =
      genHSeq f n := by
    have h1 := hMH fBits n hnk
    rw [hlen] at h1
    rw [genHSeq_congr_lt hof hf hn hagree] at h1
    exact h1
  have hW : ∀ y < 2 ^ k, (fBits.zip (Computability.pairedDigits 2 n y k) ∈ MW.accepts ↔
      y = genWSeq f n) := by
    intro y hy
    have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
    have h1 := hMW fBits n y hnk hy'
    rw [hlen] at h1
    rwa [genWSeq_congr_lt hof hf hn hagree] at h1
  exact ⟨hP, hQ, hD, hDP, hEP, hSP, hB, hE, hS, hR, hSig, hG, hH, hW⟩

/-- **Section 7 universal multi-track automata for all Table 1 sequences and `genWSeq`
(finite unfolding words `f : List ℤ`)**: `14` single finite automata compute `(paperfoldingWord
f)[n - 1]` (for `1 ≤ n ≤ (paperfoldingWord f).length`) and every Table 1 sequence analogue plus
`genWSeq` of any `{-1, 1}` extension `g` of `f` simultaneously over all `f : List ℤ`. -/
theorem universal_table1_finite_word :
    ∃ (NP : ℕ) (MP : TauCeti.DFAO (Bool × Fin 2) (Fin NP) ℤ)
      (NQ : ℕ) (MQ : TauCeti.DFAO (Bool × Fin 2) (Fin NQ) ℕ)
      (ND : ℕ) (MD : TauCeti.DFAO (Bool × Fin 2) (Fin ND) ℤ)
      (NDP : ℕ) (MDP : TauCeti.DFAO (Bool × Fin 2) (Fin NDP) ℕ)
      (NEP : ℕ) (MEP : DFA (Bool × Fin 2 × Fin 2) (Fin NEP))
      (NSP : ℕ) (MSP : DFA (Bool × Fin 2 × Fin 2) (Fin NSP))
      (NB : ℕ) (MB : TauCeti.DFAO (Bool × Fin 2) (Fin NB) ℕ)
      (NE : ℕ) (ME : DFA (Bool × Fin 2 × Fin 2) (Fin NE))
      (NS : ℕ) (MS : DFA (Bool × Fin 2 × Fin 2) (Fin NS))
      (NR : ℕ) (MR : TauCeti.DFAO (Bool × Fin 2) (Fin NR) ℕ)
      (NSig : ℕ) (MSig : TauCeti.DFAO (Bool × Fin 2) (Fin NSig) ℕ)
      (NG : ℕ) (MG : DFA (Bool × Fin 2 × Fin 2) (Fin NG))
      (NH : ℕ) (MH : TauCeti.DFAO (Bool × Fin 2) (Fin NH) ℤ)
      (NW : ℕ) (MW : DFA (Bool × Fin 2 × Fin 2) (Fin NW)),
      ∀ (f : List ℤ), (∀ a ∈ f, a = 1 ∨ a = -1) →
        let fBits : List Bool := f.map fun a ↦ decide (a = 1)
        (∀ (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ (paperfoldingWord f).length),
          MP.output (MP.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
            (paperfoldingWord f)[n - 1]'(by omega)) ∧
        (∀ (g : ℕ → ℤ), (∀ j, g j = 1 ∨ g j = -1) →
          (∀ (j : ℕ) (hj : j < f.length), g j = f[j]) →
          ∀ n : ℕ, 4 * n + 16 < 2 ^ f.length →
            let pad := fBits.zip (Computability.paddedDigits 2 n f.length)
            MP.output (MP.eval pad) = infPaperfolding g n ∧
            MQ.output (MQ.eval pad) = genQ g n ∧
            MD.output (MD.eval pad) = genD g n ∧
            MDP.output (MDP.eval pad) = genDPrime g n ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MEP.accepts ↔
                y = genEPrime g n)) ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MSP.accepts ↔
                y = genSPrime g n)) ∧
            MB.output (MB.eval pad) = genBSeq g n ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ ME.accepts ↔
                y = genESeq g n)) ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MS.accepts ↔
                y = genSSeq g n)) ∧
            MR.output (MR.eval pad) = genRSeq g n ∧
            MSig.output (MSig.eval pad) = genSigmaSeq g n ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MG.accepts ↔
                y = genGSeq g n)) ∧
            MH.output (MH.eval pad) = genHSeq g n ∧
            (∀ y < 2 ^ f.length,
              (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MW.accepts ↔
                y = genWSeq g n))) := by
  obtain ⟨NP, MP, hMP⟩ := universal_dfao_infPaperfolding
  obtain ⟨NQ, MQ, hMQ⟩ := universal_dfao_genQ
  obtain ⟨ND, MD, hMD⟩ := universal_dfao_genD
  obtain ⟨NDP, MDP, hMDP⟩ := universal_dfao_genDPrime
  obtain ⟨NEP, MEP, hMEP⟩ := universal_dfa_genEPrime
  obtain ⟨NSP, MSP, hMSP⟩ := universal_dfa_genSPrime
  obtain ⟨NB, MB, hMB⟩ := universal_dfao_genBSeq
  obtain ⟨NE, ME, hME⟩ := universal_dfa_genESeq
  obtain ⟨NS, MS, hMS⟩ := universal_dfa_genSSeq
  obtain ⟨NR, MR, hMR⟩ := universal_dfao_genRSeq
  obtain ⟨NSig, MSig, hMSig⟩ := universal_dfao_genSigmaSeq
  obtain ⟨NG, MG, hMG⟩ := universal_dfa_genGSeq
  obtain ⟨NH, MH, hMH⟩ := universal_dfao_genHSeq
  obtain ⟨NW, MW, hMW⟩ := universal_dfa_genWSeq
  refine ⟨NP, MP, NQ, MQ, ND, MD, NDP, MDP, NEP, MEP, NSP, MSP, NB, MB,
    NE, ME, NS, MS, NR, MR, NSig, MSig, NG, MG, NH, MH, NW, MW, ?_⟩
  intro f hf
  let fBits : List Bool := f.map fun a ↦ decide (a = 1)
  have hlen : fBits.length = f.length := List.length_map _
  have hof := ofFoldBits_mem fBits
  refine ⟨?_, ?_⟩
  · intro n hn1 hn2
    have hlt : n < 2 ^ fBits.length := by
      have hp := length_paperfoldingWord f
      rw [hlen]
      omega
    have h1 := hMP fBits n hlt
    rw [hlen] at h1
    rw [h1]
    exact (paperfoldingWord_getElem_eq_infPaperfolding (ofFoldBits fBits)
      (fun j hj ↦ ofFoldBits_map_eq hf hj) hn1 hn2).symm
  · intro g hg hgf n hn
    have hnk : n < 2 ^ fBits.length := by rw [hlen]; omega
    have hagree : ∀ j < f.length, ofFoldBits fBits j = g j := fun j hj ↦
      (ofFoldBits_map_eq hf hj).trans (hgf j hj).symm
    have hP : MP.output (MP.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        infPaperfolding g n := by
      have h1 := hMP fBits n hnk
      rw [hlen] at h1
      rw [h1]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [infPaperfolding_zero]
      · exact infPaperfolding_congr_lt (Nat.pos_of_ne_zero hn0) (by omega) hagree
    have hQ : MQ.output (MQ.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genQ g n := by
      have h1 := hMQ fBits n hnk
      rw [hlen] at h1
      rw [h1]
      exact genQ_congr_lt (by omega) hagree
    have hD : MD.output (MD.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genD g n := by
      have h1 := hMD fBits n hnk
      rw [hlen] at h1
      rw [h1]
      exact genD_congr_lt (by omega) hagree
    have hDP : MDP.output (MDP.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genDPrime g n := by
      have h1 := hMDP fBits n hnk
      rw [hlen] at h1
      rw [h1]
      exact genDPrime_congr_lt (by omega) hagree
    have hEP : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MEP.accepts ↔
          y = genEPrime g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hMEP fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genEPrime_congr_lt hof hg hn hagree] at h1
    have hSP : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MSP.accepts ↔
          y = genSPrime g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hMSP fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genSPrime_congr_lt hof hg hn hagree] at h1
    have hB : MB.output (MB.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genBSeq g n := by
      have h1 := hMB fBits n hnk
      rw [hlen] at h1
      rwa [genBSeq_congr_lt hof hg hn hagree] at h1
    have hE : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ ME.accepts ↔
          y = genESeq g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hME fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genESeq_congr_lt hof hg hn hagree] at h1
    have hS : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MS.accepts ↔
          y = genSSeq g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hMS fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genSSeq_congr_lt hof hg hn hagree] at h1
    have hR : MR.output (MR.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genRSeq g n := by
      have h1 := hMR fBits n hnk
      rw [hlen] at h1
      rwa [genRSeq_congr_lt hof hg hn hagree] at h1
    have hSig : MSig.output (MSig.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genSigmaSeq g n := by
      have h1 := hMSig fBits n hnk
      rw [hlen] at h1
      rwa [genSigmaSeq_congr_lt hof hg hn hagree] at h1
    have hG : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MG.accepts ↔
          y = genGSeq g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hMG fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genGSeq_congr_lt hof hg hn hagree] at h1
    have hH : MH.output (MH.eval (fBits.zip (Computability.paddedDigits 2 n f.length))) =
        genHSeq g n := by
      have h1 := hMH fBits n hnk
      rw [hlen] at h1
      rw [genHSeq_congr_lt hof hg hn hagree] at h1
      exact h1
    have hW : ∀ y < 2 ^ f.length,
        (fBits.zip (Computability.pairedDigits 2 n y f.length) ∈ MW.accepts ↔
          y = genWSeq g n) := by
      intro y hy
      have hy' : y < 2 ^ fBits.length := by rw [hlen]; exact hy
      have h1 := hMW fBits n y hnk hy'
      rw [hlen] at h1
      rwa [genWSeq_congr_lt hof hg hn hagree] at h1
    exact ⟨hP, hQ, hD, hDP, hEP, hSP, hB, hE, hS, hR, hSig, hG, hH, hW⟩

end Papers.arxiv_2501_00784
