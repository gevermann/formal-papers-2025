module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00357.Patterns
public import Papers.arxiv_2501_00357.Insertion
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Symmetry
public import PaperLib.Combinatorics.Enumerative.StirlingHarmonic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Minus-Antipodal `(123, 321)` Pairs `A1`–`A24`, Unsigned Stirling Counts, and Harmonic Numbers

Formalization under standard Lean axioms of dihedral equidistributions for minus-antipodal
`(123, 321)` mesh pattern pairs `A1`–`A16`, unsigned Stirling first-kind distributions for the
length-`2` patterns `tildePat1` and `tildePat2`, and joint equidistribution, binomial convolution,
Chu–Vandermonde closed forms, bivariate generating polynomials, and `n`-harmonic avoidance counts
for `A17`–`A24` from Shuzhen Lv and Philip B. Zhang (`arXiv:2501.00357v3`).

## Main declarations

- `Papers.arxiv_2501_00357.complement_antiPair_col0`..`reverse_antiPair_col3`,
  `isJointEquidistributed_antiPair_of_lt_16`, `isJointEquidistributed_table2AntiPair_of_lt_16`,
  `sameJointDist_antiPair_row`.
- `Papers.arxiv_2501_00357.complement_tildePat2`, `meshCount_insertMax_tildePat1`,
  `meshCount_insertMax_tildePat1c`, `meshCountDist_zero_eq_ite`,
  `meshCountDist_tildePat1_recurrence`, `meshCountDist_tildePat1_eq_stirlingFirst`,
  `meshCountDist_tildePat2_eq_stirlingFirst`, `isEquidistributed_tildePat1_tildePat2`,
  `meshCountDist_zero_tildePat1_zero_ne_stirlingFirst`,
  `meshCountDist_zero_tildePat2_zero_ne_stirlingFirst`,
  `meshCountDist_tildePat1_eq_ite_stirlingFirst`,
  `meshCountDist_tildePat2_eq_ite_stirlingFirst`.
- `Papers.arxiv_2501_00357.firstElemDecompEquiv`, `jointMeshCount_pairA17_eq_sum`,
  `isJointEquidistributed_antiPair_16_to_23`, `sameJointDist_antiPair_16_to_23`,
  `jointMeshCount_antiPair_16_to_23_pos_pos`..`zero_zero`, `nHarmonicNumber`,
  `jointMeshCount_antiPair_16_to_23_zero_zero_eq_two_mul_nHarmonicNumber`,
  `jointPairPoly_antiPair_16_to_23`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1105–1337): Section 3,
Subsection 3.1, Subsection 3.2, Theorem 4, Lemma 5, Equations (4)–(11), and Remark (`A000774`).

## Formalization Notes

In Lemma 5 (`mesh_pattern_123_321-v3.tex`, lines 1255–1258), the statement writes
`\widetilde{T}_{n,k} = c(n, k + 1)` without stating `1 ≤ n`, although its inductive proof
anchors at `\widetilde{T}_{1,0} = c(1, 1) = 1` (line 1274) and Theorem 4's proof handles
`\widetilde{T}_{0,0} = 1` separately from `c(i, k + 1)` (lines 1317–1318). At `n = 0, k = 0`,
`meshCountDist 0 tildePat1 0 = 1 ≠ 0 = Nat.stirlingFirst 0 1`
(`meshCountDist_zero_tildePat1_zero_ne_stirlingFirst`, and similarly
`meshCountDist_zero_tildePat2_zero_ne_stirlingFirst`). Accordingly,
`meshCountDist_tildePat1_eq_stirlingFirst` and `meshCountDist_tildePat2_eq_stirlingFirst` carry
`hn : 1 ≤ n`, while `meshCountDist_zero_eq_ite`, `meshCountDist_tildePat1_eq_ite_stirlingFirst`,
and `meshCountDist_tildePat2_eq_ite_stirlingFirst` cover all `n, k : ℕ`.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### Minus-antipodal pairs `A1`–`A16` via complement, reverse, and inverse -/

/-- Column `0` (`A1, A5, A9, A13`) of each row `r : Fin 4` is self-paired by `complement`. -/
theorem complement_antiPair_col0 (r : Fin 4) :
    (antiPair ⟨4 * r.val, by omega⟩).1.complement = (antiPair ⟨4 * r.val, by omega⟩).2 := by
  fin_cases r <;> exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)
/-- Column `1` (`A2, A6, A10, A14`) of each row `r : Fin 4` is self-paired by `complement`. -/
theorem complement_antiPair_col1 (r : Fin 4) :
    (antiPair ⟨4 * r.val + 1, by omega⟩).1.complement =
      (antiPair ⟨4 * r.val + 1, by omega⟩).2 := by
  fin_cases r <;> exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)
/-- Column `2` (`A3, A7, A11, A15`) of each row `r : Fin 4` is self-paired by `reverse`. -/
theorem reverse_antiPair_col2 (r : Fin 4) :
    (antiPair ⟨4 * r.val + 2, by omega⟩).1.reverse = (antiPair ⟨4 * r.val + 2, by omega⟩).2 := by
  fin_cases r <;> exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)
/-- Column `3` (`A4, A8, A12, A16`) of each row `r : Fin 4` is self-paired by `reverse`. -/
theorem reverse_antiPair_col3 (r : Fin 4) :
    (antiPair ⟨4 * r.val + 3, by omega⟩).1.reverse = (antiPair ⟨4 * r.val + 3, by omega⟩).2 := by
  fin_cases r <;> exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Joint equidistribution for row `r` and column `c` of `A1`–`A16`. -/
theorem isJointEquidistributed_antiPair_row_col (r c : Fin 4) :
    MeshPattern.IsJointEquidistributed
      (antiPair ⟨4 * r.val + c.val, by omega⟩).1 (antiPair ⟨4 * r.val + c.val, by omega⟩).2 := by
  fin_cases c
  · simpa only [Nat.add_zero, ← complement_antiPair_col0 r] using
      MeshPattern.isJointEquidistributed_complement (antiPair ⟨4 * r.val, by omega⟩).1
  · simpa only [← complement_antiPair_col1 r] using
      MeshPattern.isJointEquidistributed_complement (antiPair ⟨4 * r.val + 1, by omega⟩).1
  · simpa only [← reverse_antiPair_col2 r] using
      MeshPattern.isJointEquidistributed_reverse (antiPair ⟨4 * r.val + 2, by omega⟩).1
  · simpa only [← reverse_antiPair_col3 r] using
      MeshPattern.isJointEquidistributed_reverse (antiPair ⟨4 * r.val + 3, by omega⟩).1

/-- All 16 minus-antipodal pairs `A1`–`A16` (`i.val < 16`) are jointly equidistributed. -/
theorem isJointEquidistributed_antiPair_of_lt_16 (i : Fin 36) (hi : i.val < 16) :
    MeshPattern.IsJointEquidistributed (antiPair i).1 (antiPair i).2 := by
  have hrc : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin 36) = i := Fin.ext (by dsimp; omega)
  simpa only [hrc] using
    isJointEquidistributed_antiPair_row_col ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩

/-- All 16 minus-antipodal pairs `i.val < 16` in `table2AntiPair` are jointly equidistributed. -/
theorem isJointEquidistributed_table2AntiPair_of_lt_16 (i : Fin 36) (hi : i.val < 16) :
    MeshPattern.IsJointEquidistributed (table2AntiPair i).1 (table2AntiPair i).2 :=
  isJointEquidistributed_antiPair_of_lt_16 (table2Perm i)
    (by revert hi; fin_cases i <;> decide)

/-- Dihedral `r → i → c` chain linking columns `0 → 1 → 3 → 2` in every row `r : Fin 4`. -/
theorem antiPair_row_dihedral_chain (r : Fin 4) :
    ((antiPair ⟨4 * r.val, by omega⟩).1.reverse = (antiPair ⟨4 * r.val + 1, by omega⟩).2 ∧
      (antiPair ⟨4 * r.val, by omega⟩).2.reverse = (antiPair ⟨4 * r.val + 1, by omega⟩).1) ∧
    ((antiPair ⟨4 * r.val + 1, by omega⟩).1.inv = (antiPair ⟨4 * r.val + 3, by omega⟩).1 ∧
      (antiPair ⟨4 * r.val + 1, by omega⟩).2.inv = (antiPair ⟨4 * r.val + 3, by omega⟩).2) ∧
    ((antiPair ⟨4 * r.val + 3, by omega⟩).1.complement = (antiPair ⟨4 * r.val + 2, by omega⟩).2 ∧
      (antiPair ⟨4 * r.val + 3, by omega⟩).2.complement =
        (antiPair ⟨4 * r.val + 2, by omega⟩).1) := by
  fin_cases r <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Displayed dihedral `r → i → c` chain `A1 → A2 → A4 → A3` on the first row. -/
theorem pairA1_to_pairA3_dihedral_chain :
    (pairA1.1.reverse = pairA2.2 ∧ pairA1.2.reverse = pairA2.1) ∧
    (pairA2.1.inv = pairA4.1 ∧ pairA2.2.inv = pairA4.2) ∧
    (pairA4.1.complement = pairA3.2 ∧ pairA4.2.complement = pairA3.1) :=
  antiPair_row_dihedral_chain 0

private lemma sameJointDist_of_complement {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.complement = q₁) (h2 : p₂.complement = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_complement p₁ p₂
private lemma sameJointDist_of_reverse {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.reverse = q₁) (h2 : p₂.reverse = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_reverse p₁ p₂
private lemma sameJointDist_of_inv {p₁ p₂ q₁ q₂ : MeshPattern}
    (h1 : p₁.inv = q₁) (h2 : p₂.inv = q₂) : MeshPattern.SameJointDist p₁ p₂ q₁ q₂ :=
  h1 ▸ h2 ▸ MeshPattern.sameJointDist_inv p₁ p₂

private lemma sameJointDist_antiPair_col0 (r c : Fin 4) :
    MeshPattern.SameJointDist
      (antiPair ⟨4 * r.val, by omega⟩).1 (antiPair ⟨4 * r.val, by omega⟩).2
      (antiPair ⟨4 * r.val + c.val, by omega⟩).1 (antiPair ⟨4 * r.val + c.val, by omega⟩).2 := by
  rcases antiPair_row_dihedral_chain r with ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩, ⟨hc1, hc2⟩⟩
  have hjd0 := isJointEquidistributed_antiPair_row_col r 0
  have h01 := (sameJointDist_of_reverse hr1 hr2).swap_of_isJointEquidistributed hjd0
  have h03 := h01.trans (sameJointDist_of_inv hi1 hi2)
  have h02 := (h03.trans (sameJointDist_of_complement hc1 hc2)).swap_of_isJointEquidistributed
    hjd0
  fin_cases c
  · simpa only [Nat.add_zero] using MeshPattern.SameJointDist.refl _ _
  · exact h01
  · exact h02
  · exact h03

/-- Pairs in the same 4-element row (`{A1..A4}`, `{A5..A8}`, `{A9..A12}`, `{A13..A16}`) share the
same joint occurrence distribution across all `S_n`. -/
theorem sameJointDist_antiPair_row (r c₁ c₂ : Fin 4) :
    MeshPattern.SameJointDist
      (antiPair ⟨4 * r.val + c₁.val, by omega⟩).1 (antiPair ⟨4 * r.val + c₁.val, by omega⟩).2
      (antiPair ⟨4 * r.val + c₂.val, by omega⟩).1 (antiPair ⟨4 * r.val + c₂.val, by omega⟩).2 :=
  (sameJointDist_antiPair_col0 r c₁).symm.trans (sameJointDist_antiPair_col0 r c₂)

/-! ### Length-`2` mesh patterns `tildePat1`, `tildePat2` and unsigned Stirling numbers -/

/-- `tildePat2` maps to `tildePat1c` under `MeshPattern.complement`. -/
theorem complement_tildePat2 : tildePat2.complement = tildePat1c :=
  MeshPattern.eq_of_pattern_eq (by decide) (by decide)
/-- `tildePat2` and `tildePat1c` are equidistributed on `S_n` for all `n : ℕ`. -/
theorem isEquidistributed_tildePat2_tildePat1c :
    MeshPattern.IsEquidistributed tildePat2 tildePat1c := by
  rw [← complement_tildePat2]; exact MeshPattern.isEquidistributed_complement tildePat2

private abbrev i12_0 : Fin PatternPerm.perm12.size := ⟨0, by decide⟩
private abbrev i12_1 : Fin PatternPerm.perm12.size := ⟨1, by decide⟩

private lemma fin_perm12_eq (t : Fin PatternPerm.perm12.size) : t = i12_0 ∨ t = i12_1 := by
  rcases t with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change k + 2 < 2 at hk; omega

private lemma meshBoxY_perm12_succAbove {n : ℕ} {s : Fin (n + 1)} {π' : Equiv.Perm (Fin n)}
    {i₀ q' : Fin n} (e : Fin PatternPerm.perm12.size ↪o Fin (n + 1))
    (he0 : e i12_0 = s.succAbove i₀) (he1 : e i12_1 = s) :
    Equiv.Perm.meshBoxY e (insertMax s π') (s.succAbove q') =
      if (π' i₀).castSucc < (π' q').castSucc then 1 else 0 := by
  have hq_lt1 : insertMax s π' (s.succAbove q') < insertMax s π' (e i12_1) := by
    rw [he1, insertMax_lt_self_iff]; exact Fin.succAbove_ne s q'
  have huniv : (Finset.univ : Finset (Fin PatternPerm.perm12.size)) = {i12_0, i12_1} := by decide
  apply Fin.ext; rw [Equiv.Perm.val_meshBoxY, huniv, Finset.filter_insert,
    Finset.filter_singleton, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hq_lt1)]
  simp only [he0, insertMax_succAbove_lt_succAbove_iff, Fin.castSucc_lt_castSucc_iff]
  split_ifs <;> rfl

private lemma meshCount_insertMax_of_perm12_extreme {n : ℕ} {p : MeshPattern}
    (hp : p.pattern = PatternPerm.perm12) (v₀ : Fin n) (y_bad y_ok : Fin (p.pattern.size + 1))
    (htop : ∀ x : Fin (p.pattern.size + 1), (x, Fin.last p.pattern.size) ∉ p.shaded)
    (hbad : ∀ x : Fin (p.pattern.size + 1), (x, y_bad) ∈ p.shaded)
    (hok2 : (2, y_ok) ∈ p.shaded) (hok0 : (0, y_ok) ∉ p.shaded) (hok1 : (1, y_ok) ∉ p.shaded)
    (hval_bad : ∀ u : Fin n, u ≠ v₀ →
      (if u.castSucc < v₀.castSucc then (1 : Fin (p.pattern.size + 1)) else 0) = y_bad)
    (hval_ok : ∀ w : Fin n, w ≠ v₀ →
      (if v₀.castSucc < w.castSucc then (1 : Fin (p.pattern.size + 1)) else 0) = y_ok)
    (s : Fin (n + 1)) (π' : Equiv.Perm (Fin n)) :
    (insertMax s π').meshCount p = π'.meshCount p + if s = Fin.last n then 1 else 0 := by
  rcases p with ⟨τ, R⟩; dsimp only at hp; subst hp; let j₀ : Fin n := π'.symm v₀
  have hclaim : ∀ m : Equiv.Perm.MeshEmbedding ⟨PatternPerm.perm12, R⟩ (insertMax s π'),
      s ∈ m.img → s = Fin.last n ∧ m i12_0 = j₀.castSucc ∧ m i12_1 = Fin.last n := fun m hm ↦ by
    have hm1 : m i12_1 = s := meshEmbedding_apply_one_of_mem_img_perm12 rfl m hm
    have hm0_lt : m i12_0 < s := (m.strictMono (by decide : i12_0 < i12_1)).trans_eq hm1
    have hm0_eq : m i12_0 = s.succAbove j₀ := by
      by_contra hne
      have hq_not : s.succAbove j₀ ∉ m.img := fun hmem ↦ by
        rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmem with ⟨t, ht⟩
        rcases fin_perm12_eq t with rfl | rfl
        · exact hne ht
        · exact Fin.succAbove_ne s j₀ (ht.symm.trans hm1)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, s.succAbove i₀ = m i12_0 :=
        ⟨⟨(m i12_0).val, lt_of_lt_of_le hm0_lt (Nat.le_of_lt_succ s.isLt)⟩,
         Fin.succAbove_of_castSucc_lt s _ hm0_lt⟩
      have hu_ne : π' i₀ ≠ v₀ := fun hv ↦ hne (hi₀ ▸ congrArg s.succAbove
        (π'.symm_apply_eq.mpr hv.symm).symm)
      have hy : Equiv.Perm.meshBoxY m.toOrderEmbedding (insertMax s π')
          (s.succAbove j₀) = y_bad := by
        rw [meshBoxY_perm12_succAbove m.toOrderEmbedding hi₀.symm hm1]
        simpa [j₀] using hval_bad (π' i₀) hu_ne
      have hav := m.meshBox_notMem_shaded hq_not
      rw [Equiv.Perm.meshBox_def, hy] at hav; exact hav (hbad _)
    have hs_last : s = Fin.last n := by
      by_contra hs_ne
      have hs_lt : s < Fin.last n := lt_of_le_of_ne (Fin.le_last s) hs_ne
      have hq_not : Fin.last n ∉ m.img := fun hmem ↦ by
        rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmem with ⟨t, ht⟩
        rcases fin_perm12_eq t with rfl | rfl
        · exact ne_of_lt (hm0_lt.trans hs_lt) ht
        · exact ne_of_lt hs_lt (hm1.symm.trans ht)
      have hx2 : Equiv.Perm.meshBoxX m.toOrderEmbedding (Fin.last n) = 2 := by
        have hv := (Equiv.Perm.lt_iff_val_lt_meshBoxX m.toOrderEmbedding (Fin.last n) i12_1).mp
          (hm1.trans_lt hs_lt)
        have hbd := (Equiv.Perm.meshBoxX m.toOrderEmbedding (Fin.last n)).isLt
        apply Fin.ext; change (Equiv.Perm.meshBoxX m.toOrderEmbedding (Fin.last n)).val = 2
        change 1 < _ at hv; change _ < 3 at hbd; omega
      obtain ⟨iw, hiw⟩ : ∃ iw : Fin n, s.succAbove iw = Fin.last n :=
        ⟨⟨n - 1, Nat.sub_lt (Nat.one_le_of_lt hs_lt) Nat.one_pos⟩,
         Fin.ext (by rw [Fin.succAbove_of_le_castSucc]; · dsimp; have : s.val < n := hs_lt; omega
                     · change s.val ≤ n - 1; have : s.val < n := hs_lt; omega)⟩
      have hw_ne : π' iw ≠ v₀ := fun hv ↦ ne_of_gt (hm0_lt.trans hs_lt)
        (hiw ▸ (hm0_eq.trans (congrArg s.succAbove (π'.symm_apply_eq.mpr hv.symm))).symm)
      have hy : Equiv.Perm.meshBoxY m.toOrderEmbedding (insertMax s π') (Fin.last n) = y_ok := by
        rw [← hiw, meshBoxY_perm12_succAbove m.toOrderEmbedding hm0_eq hm1]
        simpa [j₀] using hval_ok (π' iw) hw_ne
      have hav := m.meshBox_notMem_shaded hq_not
      rw [Equiv.Perm.meshBox_def, hx2, hy] at hav; exact hav hok2
    subst hs_last; exact ⟨rfl, by simpa using hm0_eq, hm1⟩
  by_cases hs : s = Fin.last n
  · subst hs; simp only [↓reduceIte]
    refine meshCount_insertMax_eq_succ_of_top_row_unshaded_of_existsUnique htop (Fin.last n) π' ?_
    let e₀ : Fin PatternPerm.perm12.size ↪o Fin (n + 1) :=
      OrderEmbedding.ofStrictMono (fun t ↦ if t = i12_0 then j₀.castSucc else Fin.last n)
        fun a b hab ↦ by
          rcases fin_perm12_eq a with rfl | rfl <;> rcases fin_perm12_eq b with rfl | rfl
          · exact absurd hab (lt_irrefl _)
          · change j₀.castSucc < Fin.last n; exact Fin.castSucc_lt_last j₀
          · exact absurd hab (by decide)
          · exact absurd hab (lt_irrefl _)
    have hmono_val : StrictMono fun t ↦ insertMax (Fin.last n) π' (e₀ t) := fun a b hab ↦ by
      rcases fin_perm12_eq a with rfl | rfl <;> rcases fin_perm12_eq b with rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · change insertMax (Fin.last n) π' j₀.castSucc < insertMax (Fin.last n) π' (Fin.last n)
        rw [insertMax_lt_self_iff]; exact Fin.castSucc_ne_last j₀
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    let m₀ : Equiv.Perm.MeshEmbedding ⟨PatternPerm.perm12, R⟩ (insertMax (Fin.last n) π') :=
      { toOrderEmbedding := e₀
        orderIso_values := fun _ _ ↦ hmono_val.lt_iff_lt
        avoids_shaded := fun q hq ↦ by
          have hq1 : q ≠ Fin.last n := fun h ↦
            hq (Finset.mem_map.mpr ⟨i12_1, Finset.mem_univ _, h.symm⟩)
          have hq0 : q ≠ j₀.castSucc := fun h ↦
            hq (Finset.mem_map.mpr ⟨i12_0, Finset.mem_univ _, h.symm⟩)
          have hx_le : (Equiv.Perm.meshBoxX e₀ q).val ≤ 1 :=
            (Equiv.Perm.le_iff_val_meshBoxX_le e₀ q i12_1).mp (Fin.le_last q)
          let iw : Fin n := ⟨q.val, by
            have := q.isLt; have : q.val ≠ n := fun h ↦ hq1 (Fin.ext h); omega⟩
          have hiw : (Fin.last n).succAbove iw = q := by
            rw [Fin.succAbove_last]; exact Fin.ext rfl
          have hw_ne : π' iw ≠ v₀ := fun hv ↦ hq0 (by
            rw [← hiw, Fin.succAbove_last]; congr 1; exact (π'.symm_apply_eq.mpr hv.symm).symm)
          have he₀_0 : e₀ i12_0 = (Fin.last n).succAbove j₀ :=
            (congrFun Fin.succAbove_last j₀).symm
          have he₀_1 : e₀ i12_1 = Fin.last n := rfl
          have hy : Equiv.Perm.meshBoxY e₀ (insertMax (Fin.last n) π') q = y_ok := by
            rw [← hiw, meshBoxY_perm12_succAbove e₀ he₀_0 he₀_1]
            simpa [j₀] using hval_ok (π' iw) hw_ne
          rw [Equiv.Perm.meshBox_def, hy]
          rcases (by omega : (Equiv.Perm.meshBoxX e₀ q).val = 0 ∨
            (Equiv.Perm.meshBoxX e₀ q).val = 1) with hx0 | hx1
          · rwa [show Equiv.Perm.meshBoxX e₀ q = 0 from Fin.ext hx0]
          · rwa [show Equiv.Perm.meshBoxX e₀ q = 1 from Fin.ext hx1] }
    refine ⟨m₀, Equiv.Perm.MeshEmbedding.mem_img.mpr ⟨i12_1, rfl⟩, fun m hm ↦ ?_⟩
    rcases hclaim m hm with ⟨_, hm0, hm1⟩
    apply Equiv.Perm.MeshEmbedding.ext; intro t
    rcases fin_perm12_eq t with rfl | rfl <;> assumption
  · simp only [hs, ↓reduceIte, add_zero]
    exact meshCount_insertMax_eq_of_top_row_unshaded_of_forall_notMem htop s π'
      fun m hm ↦ hs (hclaim m hm).1

/-- Inserting the largest element into `π' : Perm (Fin n)` (`1 ≤ n`) at slot `s` increments
`meshCount tildePat1` by `1` at `s = Fin.last n` (forming `1 n`) and preserves it elsewhere. -/
theorem meshCount_insertMax_tildePat1 {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) :
    (insertMax s π').meshCount tildePat1 =
      π'.meshCount tildePat1 + if s = Fin.last n then 1 else 0 :=
  meshCount_insertMax_of_perm12_extreme pattern_tildePat1 ⟨0, hn⟩ 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u _ ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Fin.not_lt_zero _))
    (fun w hw ↦ ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hw (Fin.ext (by change w.val = 0; have : ¬ 0 < w.val := hnot; omega)))) s π'

/-- Inserting the largest element into `π' : Perm (Fin n)` (`1 ≤ n`) at slot `s` increments
`meshCount tildePat1c` by `1` at `s = Fin.last n` (forming `(n - 1) n`) and preserves it
elsewhere. -/
theorem meshCount_insertMax_tildePat1c {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 1))
    (π' : Equiv.Perm (Fin n)) :
    (insertMax s π').meshCount tildePat1c =
      π'.meshCount tildePat1c + if s = Fin.last n then 1 else 0 :=
  meshCount_insertMax_of_perm12_extreme pattern_tildePat1c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun u hu ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hu (Fin.ext (by
      have := u.isLt; have : ¬ u.val < n - 1 := hnot; dsimp; omega))))
    (fun w _ ↦ ite_eq_right_iff.mpr fun hlt ↦ by
      have := w.isLt; have : n - 1 < w.val := hlt; omega) s π'

private lemma meshCountDist_succ_of_insertMax_last {p : MeshPattern}
    (hstep : ∀ {m : ℕ}, 1 ≤ m → ∀ (s : Fin (m + 1)) (π' : Equiv.Perm (Fin m)),
      (insertMax s π').meshCount p = π'.meshCount p + if s = Fin.last m then 1 else 0)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    MeshPattern.meshCountDist (m + 1) p k =
      m * MeshPattern.meshCountDist m p k +
        if k = 0 then 0 else MeshPattern.meshCountDist m p (k - 1) := by
  rw [MeshPattern.meshCountDist_def, card_filter_univ_perm_succ, Fin.sum_univ_castSucc]
  have hcast (i : Fin m) : (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
      (insertMax i.castSucc π').meshCount p = k).card = MeshPattern.meshCountDist m p k := by
    simp only [hstep hm i.castSucc, Fin.castSucc_ne_last, ↓reduceIte, add_zero,
      MeshPattern.meshCountDist_def]
  have hlast : (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
      (insertMax (Fin.last m) π').meshCount p = k).card =
      if k = 0 then 0 else MeshPattern.meshCountDist m p (k - 1) := by
    simp only [hstep hm (Fin.last m), ↓reduceIte]
    cases k <;> simp [MeshPattern.meshCountDist_def]
  simp [hcast, hlast]

private lemma meshCountDist_one_of_size_two {p : MeshPattern} (hsz : p.pattern.size = 2) (k : ℕ) :
    MeshPattern.meshCountDist 1 p k = if k = 0 then 1 else 0 := by
  rw [MeshPattern.meshCountDist_def]
  simp_rw [fun ω : Equiv.Perm (Fin 1) ↦ ω.meshCount_eq_zero_of_lt p (by omega)]; cases k <;> simp

/-- At `n = 0`, `meshCountDist 0 p k` equals `1` at `k = 0` and `0` at `k ≥ 1`. -/
theorem meshCountDist_zero_eq_ite (p : MeshPattern) (k : ℕ) :
    MeshPattern.meshCountDist 0 p k = if k = 0 then 1 else 0 := by
  rw [MeshPattern.meshCountDist_def]; simp_rw [Equiv.Perm.meshCount_zero p]; cases k <;> simp

private lemma meshCountDist_eq_stirlingFirst_of_insertMax_last {p : MeshPattern}
    (hsz : p.pattern.size = 2)
    (hstep : ∀ {m : ℕ}, 1 ≤ m → ∀ (s : Fin (m + 1)) (π' : Equiv.Perm (Fin m)),
      (insertMax s π').meshCount p = π'.meshCount p + if s = Fin.last m then 1 else 0)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n p k = Nat.stirlingFirst n (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction d generalizing k with
  | zero =>
    rw [Nat.add_zero, meshCountDist_one_of_size_two hsz]
    cases k with
    | zero => simp [Nat.stirlingFirst_self]
    | succ k' => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < k' + 2)]
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega,
        meshCountDist_succ_of_insertMax_last hstep (by omega) k]
    cases k with
    | zero =>
      rw [ih 0, Nat.stirlingFirst_succ_succ (1 + d) 0,
          show Nat.stirlingFirst (1 + d) 0 = 0 from
            (show 1 + d = d + 1 by omega) ▸ Nat.stirlingFirst_succ_zero d]; simp
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih (k' + 1), ih k']; exact (Nat.stirlingFirst_succ_succ (1 + d) (k' + 1)).symm

/-- Triangular Stirling recurrence for `meshCountDist n tildePat1 k` when `2 ≤ n`. -/
theorem meshCountDist_tildePat1_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n tildePat1 k =
      (n - 1) * MeshPattern.meshCountDist (n - 1) tildePat1 k +
        if k = 0 then 0 else MeshPattern.meshCountDist (n - 1) tildePat1 (k - 1) := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
    meshCountDist_succ_of_insertMax_last (@meshCount_insertMax_tildePat1) (by omega : 1 ≤ n - 1) k
/-- Base occurrence count `meshCountDist 1 tildePat1 0 = 1`. -/
theorem meshCountDist_one_tildePat1_zero : MeshPattern.meshCountDist 1 tildePat1 0 = 1 :=
  meshCountDist_one_of_size_two size_pattern_tildePat1 0
/-- For `1 ≤ n` and `k : ℕ`, `meshCountDist n tildePat1 k = Nat.stirlingFirst n (k + 1)`. -/
theorem meshCountDist_tildePat1_eq_stirlingFirst {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n tildePat1 k = Nat.stirlingFirst n (k + 1) :=
  meshCountDist_eq_stirlingFirst_of_insertMax_last size_pattern_tildePat1
    (@meshCount_insertMax_tildePat1) hn k
/-- For `1 ≤ n` and `k : ℕ`, `meshCountDist n tildePat1c k = Nat.stirlingFirst n (k + 1)`. -/
theorem meshCountDist_tildePat1c_eq_stirlingFirst {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n tildePat1c k = Nat.stirlingFirst n (k + 1) :=
  meshCountDist_eq_stirlingFirst_of_insertMax_last size_pattern_tildePat1c
    (@meshCount_insertMax_tildePat1c) hn k

/-- `tildePat1` and `tildePat1c` are equidistributed across all `S_n` (`n : ℕ`). -/
theorem isEquidistributed_tildePat1_tildePat1c :
    MeshPattern.IsEquidistributed tildePat1 tildePat1c :=
  (MeshPattern.isEquidistributed_def _ _).mpr fun n k ↦ by
    cases n with
    | zero => rw [meshCountDist_zero_eq_ite, meshCountDist_zero_eq_ite]
    | succ m =>
      rw [meshCountDist_tildePat1_eq_stirlingFirst (by omega),
          meshCountDist_tildePat1c_eq_stirlingFirst (by omega)]
/-- `tildePat1` and `tildePat2` are equidistributed across all `S_n` (`n : ℕ`). -/
theorem isEquidistributed_tildePat1_tildePat2 :
    MeshPattern.IsEquidistributed tildePat1 tildePat2 :=
  isEquidistributed_tildePat1_tildePat1c.trans isEquidistributed_tildePat2_tildePat1c.symm
/-- For `1 ≤ n` and `k : ℕ`, `meshCountDist n tildePat2 k = Nat.stirlingFirst n (k + 1)`. -/
theorem meshCountDist_tildePat2_eq_stirlingFirst {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n tildePat2 k = Nat.stirlingFirst n (k + 1) := by
  rw [← (MeshPattern.isEquidistributed_def _ _).mp isEquidistributed_tildePat1_tildePat2 n k,
      meshCountDist_tildePat1_eq_stirlingFirst hn]
/-- Triangular Stirling recurrence for `meshCountDist n tildePat2 k` when `2 ≤ n`. -/
theorem meshCountDist_tildePat2_recurrence {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    MeshPattern.meshCountDist n tildePat2 k =
      (n - 1) * MeshPattern.meshCountDist (n - 1) tildePat2 k +
        if k = 0 then 0 else MeshPattern.meshCountDist (n - 1) tildePat2 (k - 1) := by
  simp_rw [← (MeshPattern.isEquidistributed_def _ _).mp isEquidistributed_tildePat1_tildePat2 _ _]
  exact meshCountDist_tildePat1_recurrence hn k

/-- Counterexample at `(n, k) = (0, 0)` to the literal `n = 0` specialization of Lemma 5:
`meshCountDist 0 tildePat1 0 = 1 ≠ 0 = Nat.stirlingFirst 0 1`. -/
theorem meshCountDist_zero_tildePat1_zero_ne_stirlingFirst :
    MeshPattern.meshCountDist 0 tildePat1 0 ≠ Nat.stirlingFirst 0 (0 + 1) := by
  rw [meshCountDist_zero_eq_ite tildePat1 0]; decide

/-- Counterexample at `(n, k) = (0, 0)` for `tildePat2`:
`meshCountDist 0 tildePat2 0 = 1 ≠ 0 = Nat.stirlingFirst 0 1`. -/
theorem meshCountDist_zero_tildePat2_zero_ne_stirlingFirst :
    MeshPattern.meshCountDist 0 tildePat2 0 ≠ Nat.stirlingFirst 0 (0 + 1) := by
  rw [meshCountDist_zero_eq_ite tildePat2 0]; decide

/-- Complete distribution of `tildePat1` across all `n, k : ℕ`, handling `n = 0` separately
from `1 ≤ n`. -/
theorem meshCountDist_tildePat1_eq_ite_stirlingFirst (n k : ℕ) :
    MeshPattern.meshCountDist n tildePat1 k =
      if n = 0 then (if k = 0 then 1 else 0) else Nat.stirlingFirst n (k + 1) := by
  cases n with
  | zero => simpa using meshCountDist_zero_eq_ite tildePat1 k
  | succ m => simpa using meshCountDist_tildePat1_eq_stirlingFirst (Nat.succ_pos m) k

/-- Complete distribution of `tildePat2` across all `n, k : ℕ`, handling `n = 0` separately
from `1 ≤ n`. -/
theorem meshCountDist_tildePat2_eq_ite_stirlingFirst (n k : ℕ) :
    MeshPattern.meshCountDist n tildePat2 k =
      if n = 0 then (if k = 0 then 1 else 0) else Nat.stirlingFirst n (k + 1) := by
  rw [← (MeshPattern.isEquidistributed_def _ _).mp isEquidistributed_tildePat1_tildePat2 n k]
  exact meshCountDist_tildePat1_eq_ite_stirlingFirst n k

/-! ### First-element decomposition and binomial convolution for `pairA17` -/

private def valBelow {m : ℕ} (r : Fin (m + 1)) (v : Fin r.val) : Fin (m + 1) :=
  ⟨v.val, lt_trans v.isLt r.isLt⟩
private def valAbove {m : ℕ} (r : Fin (m + 1)) (u : Fin (m - r.val)) : Fin (m + 1) :=
  ⟨r.val + 1 + u.val, by have := r.isLt; have := u.isLt; omega⟩
private lemma valBelow_lt {m : ℕ} (r : Fin (m + 1)) (v : Fin r.val) : valBelow r v < r := v.isLt
private lemma r_lt_valAbove {m : ℕ} (r : Fin (m + 1)) (u : Fin (m - r.val)) :
    r < valAbove r u := by change r.val < r.val + 1 + u.val; omega
private lemma valBelow_lt_iff {m : ℕ} (r : Fin (m + 1)) (a b : Fin r.val) :
    valBelow r a < valBelow r b ↔ a < b := Iff.rfl
private lemma valAbove_lt_iff {m : ℕ} (r : Fin (m + 1)) (a b : Fin (m - r.val)) :
    valAbove r a < valAbove r b ↔ a < b := by
  change r.val + 1 + a.val < r.val + 1 + b.val ↔ a.val < b.val; omega
private lemma valBelow_injective {m : ℕ} (r : Fin (m + 1)) : Function.Injective (valBelow r) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m + 1)) h)
private lemma valAbove_injective {m : ℕ} (r : Fin (m + 1)) : Function.Injective (valAbove r) :=
  fun _ _ h ↦ Fin.ext (by
    have hv := congrArg (Fin.val (n := m + 1)) h; dsimp [valAbove] at hv; omega)
private lemma card_compl_of_card_eq {m : ℕ} {r : Fin (m + 1)} {S : Finset (Fin m)}
    (hS : S.card = r.val) : Sᶜ.card = m - r.val := by
  rw [Finset.card_compl, Fintype.card_fin, hS]
private lemma card_subtype_finset_card_eq (m k : ℕ) :
    Fintype.card {S : Finset (Fin m) // S.card = k} = m.choose k := by
  have heq : {S : Finset (Fin m) // S.card = k} ≃
      ↥(Finset.powersetCard k (Finset.univ : Finset (Fin m))) :=
    ⟨fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
     fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]

private def assembleFirstElemFun {m : ℕ} (r : Fin (m + 1)) (S : Finset (Fin m))
    (hS : S.card = r.val) (ωA : Equiv.Perm (Fin (m - r.val))) (ωB : Equiv.Perm (Fin r.val)) :
    Fin (m + 1) → Fin (m + 1) :=
  Fin.cases r fun j ↦
    if hj : j ∈ S then valBelow r (ωB ((S.orderIsoOfFin hS).symm ⟨j, hj⟩))
    else valAbove r
      (ωA ((Sᶜ.orderIsoOfFin (card_compl_of_card_eq hS)).symm ⟨j, Finset.mem_compl.mpr hj⟩))

private lemma assembleFirstElemFun_injective {m : ℕ} (r : Fin (m + 1)) (S : Finset (Fin m))
    (hS : S.card = r.val) (ωA : Equiv.Perm (Fin (m - r.val))) (ωB : Equiv.Perm (Fin r.val)) :
    Function.Injective (assembleFirstElemFun r S hS ωA ωB) := by
  have hne0 (j : Fin m) : assembleFirstElemFun r S hS ωA ωB j.succ ≠ r := by
    simp only [assembleFirstElemFun, Fin.cases_succ]; split_ifs
    · exact ne_of_lt (valBelow_lt r _)
    · exact ne_of_gt (r_lt_valAbove r _)
  intro x y; refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y <;> intro h
  · rfl
  · exact False.elim (hne0 j h.symm)
  · exact False.elim (hne0 i h)
  · congr 1; simp only [assembleFirstElemFun, Fin.cases_succ] at h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, ↓reduceDIte] at h
    · exact congrArg Subtype.val
        ((S.orderIsoOfFin hS).symm.injective (ωB.injective (valBelow_injective r h)))
    · exact False.elim (ne_of_lt ((valBelow_lt r _).trans (r_lt_valAbove r _)) h)
    · exact False.elim (ne_of_gt ((valBelow_lt r _).trans (r_lt_valAbove r _)) h)
    · exact congrArg Subtype.val ((Sᶜ.orderIsoOfFin (card_compl_of_card_eq hS)).symm.injective
        (ωA.injective (valAbove_injective r h)))

private abbrev FirstElemTuple (m : ℕ) :=
  Σ r : Fin (m + 1), {S : Finset (Fin m) // S.card = r.val} ×
    Equiv.Perm (Fin (m - r.val)) × Equiv.Perm (Fin r.val)

private noncomputable def assembleFirstElemTuple {m : ℕ} (x : FirstElemTuple m) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (assembleFirstElemFun x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
    (Finite.injective_iff_bijective.mp
      (assembleFirstElemFun_injective x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2))

private lemma assembleFirstElemTuple_posA {m : ℕ} (x : FirstElemTuple m) (u : Fin (m - x.1.val)) :
    assembleFirstElemTuple x
        ((x.2.1.1ᶜ.orderEmbOfFin (card_compl_of_card_eq x.2.1.2) u).succ) =
      valAbove x.1 (x.2.2.1 u) := by
  rcases x with ⟨r, ⟨S, hS⟩, ωA, ωB⟩; set hSc := card_compl_of_card_eq hS
  have hjnot : Sᶜ.orderEmbOfFin hSc u ∉ S :=
    Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ hSc u)
  change assembleFirstElemFun r S hS ωA ωB (Sᶜ.orderEmbOfFin hSc u).succ = valAbove r (ωA u)
  simp only [assembleFirstElemFun, Fin.cases_succ, hjnot, ↓reduceDIte]
  have hsub : (⟨Sᶜ.orderEmbOfFin hSc u, Finset.mem_compl.mpr hjnot⟩ : ↥Sᶜ) =
      Sᶜ.orderIsoOfFin hSc u := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

private lemma assembleFirstElemTuple_posB {m : ℕ} (x : FirstElemTuple m) (t : Fin x.1.val) :
    assembleFirstElemTuple x ((x.2.1.1.orderEmbOfFin x.2.1.2 t).succ) =
      valBelow x.1 (x.2.2.2 t) := by
  rcases x with ⟨r, ⟨S, hS⟩, ωA, ωB⟩
  have hj : S.orderEmbOfFin hS t ∈ S := Finset.orderEmbOfFin_mem S hS t
  change assembleFirstElemFun r S hS ωA ωB (S.orderEmbOfFin hS t).succ = valBelow r (ωB t)
  simp only [assembleFirstElemFun, Fin.cases_succ, hj, ↓reduceDIte]
  have hsub : (⟨S.orderEmbOfFin hS t, hj⟩ : ↥S) = S.orderIsoOfFin hS t := Subtype.ext rfl
  rw [hsub, OrderIso.symm_apply_apply]

private lemma assembleFirstElemTuple_succ_lt_iff {m : ℕ} (x : FirstElemTuple m) (j : Fin m) :
    assembleFirstElemTuple x j.succ < x.1 ↔ j ∈ x.2.1.1 := by
  rcases x with ⟨r, ⟨S, hS⟩, ωA, ωB⟩
  change assembleFirstElemFun r S hS ωA ωB j.succ < r ↔ j ∈ S
  simp only [assembleFirstElemFun, Fin.cases_succ]
  by_cases hj : j ∈ S <;> simp [hj, valBelow_lt, not_lt_of_gt (r_lt_valAbove r _)]

private lemma assembleFirstElemTuple_bijective (m : ℕ) :
    Function.Bijective (assembleFirstElemTuple (m := m)) := by
  have hsurj : Function.Surjective (assembleFirstElemTuple (m := m)) := fun ω ↦ by
    let r := ω 0; let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ω j.succ < r
    have hS : S.card = r.val := by
      rw [← Fin.card_Iio r]
      refine Finset.card_bij (fun j _ ↦ ω j.succ)
        (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.succ_inj.mp (ω.injective h)) fun y hy ↦ ?_
      have hlt : y < r := Finset.mem_Iio.mp hy
      have hne0 : ω.symm y ≠ 0 := fun h0 ↦ ne_of_lt hlt (by rw [← ω.apply_symm_apply y, h0])
      exact ⟨(ω.symm y).pred hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt]⟩,
        by simp⟩
    let hSc := card_compl_of_card_eq hS
    let fB (t : Fin r.val) : Fin r.val := ⟨(ω (S.orderEmbOfFin hS t).succ).val,
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS t)).2⟩
    have hfB_inj : Function.Injective fB := fun a b hab ↦
      (S.orderEmbOfFin hS).injective (Fin.succ_inj.mp (ω.injective
        (Fin.ext (congrArg (Fin.val (n := r.val)) hab))))
    let ωB := Equiv.ofBijective fB (Finite.injective_iff_bijective.mp hfB_inj)
    have hgt (j : Fin m) (hjc : j ∈ Sᶜ) : r.val < (ω j.succ).val :=
      lt_of_le_of_ne (not_lt.mp fun hlt ↦
        Finset.mem_compl.mp hjc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        fun hv ↦ Fin.succ_ne_zero j (ω.injective (Fin.ext hv.symm))
    let fA (u : Fin (m - r.val)) : Fin (m - r.val) :=
      ⟨(ω (Sᶜ.orderEmbOfFin hSc u).succ).val - (r.val + 1), by
        have := (ω (Sᶜ.orderEmbOfFin hSc u).succ).isLt
        have := hgt _ (Finset.orderEmbOfFin_mem Sᶜ hSc u); omega⟩
    have hfA_inj : Function.Injective fA := fun a b hab ↦ by
      have := hgt _ (Finset.orderEmbOfFin_mem Sᶜ hSc a)
      have := hgt _ (Finset.orderEmbOfFin_mem Sᶜ hSc b)
      have hsub : (fA a).val = (fA b).val := congrArg Fin.val hab; dsimp only [fA] at hsub
      exact (Sᶜ.orderEmbOfFin hSc).injective (Fin.succ_inj.mp (ω.injective (Fin.ext (by omega))))
    let ωA := Equiv.ofBijective fA (Finite.injective_iff_bijective.mp hfA_inj)
    refine ⟨⟨r, ⟨S, hS⟩, ωA, ωB⟩, Equiv.ext fun x ↦ Fin.cases rfl (fun j ↦ Fin.ext ?_) x⟩
    change (assembleFirstElemFun r S hS ωA ωB j.succ).val = (ω j.succ).val
    simp only [assembleFirstElemFun, Fin.cases_succ]; by_cases hj : j ∈ S
    · simp only [hj, ↓reduceDIte]
      have hemb : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨j, hj⟩) = j :=
        congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨j, hj⟩)
      change (fB ((S.orderIsoOfFin hS).symm ⟨j, hj⟩)).val = (ω j.succ).val; dsimp [fB]; rw [hemb]
    · simp only [hj, ↓reduceDIte]
      have hjc : j ∈ Sᶜ := Finset.mem_compl.mpr hj; have := hgt j hjc
      have hemb : Sᶜ.orderEmbOfFin hSc ((Sᶜ.orderIsoOfFin hSc).symm ⟨j, hjc⟩) = j :=
        congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨j, hjc⟩)
      change r.val + 1 + (fA ((Sᶜ.orderIsoOfFin hSc).symm ⟨j, hjc⟩)).val = (ω j.succ).val
      dsimp [fA]; simp only [hemb]; omega
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
  simp only [FirstElemTuple, Fintype.card_sigma, Fintype.card_prod, card_subtype_finset_card_eq,
    Fintype.card_perm, Fintype.card_fin]
  have hterm (r : Fin (m + 1)) :
      m.choose r.val * ((m - r.val).factorial * r.val.factorial) = m.factorial := by
    rw [← mul_assoc, mul_right_comm,
        Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ r.2)]
  simp [hterm, Nat.factorial_succ]

/-- First-element decomposition equivalence splitting `ω : Perm (Fin (m + 1))` into `r = ω 0`, the
`r`-element subset `S` of remaining positions mapped below `r`, `ω_A : Perm (Fin (m - r))` on
values above `r`, and `ω_B : Perm (Fin r)` on values below `r`. -/
noncomputable def firstElemDecompEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ r : Fin (m + 1),
        {S : Finset (Fin m) // S.card = r.val} ×
          Equiv.Perm (Fin (m - r.val)) × Equiv.Perm (Fin r.val) :=
  (Equiv.ofBijective (assembleFirstElemTuple (m := m)) (assembleFirstElemTuple_bijective m)).symm

@[simp, grind =] theorem firstElemDecompEquiv_fst (m : ℕ) (ω : Equiv.Perm (Fin (m + 1))) :
    (firstElemDecompEquiv m ω).1 = ω 0 :=
  congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ 0) ((firstElemDecompEquiv m).symm_apply_apply ω)

private def prependZeroFun {k₂ m d : ℕ} (pos : Fin d ↪o Fin m) (e : Fin k₂ ↪o Fin d) :
    Fin (k₂ + 1) → Fin (m + 1) := Fin.cases 0 fun t ↦ (pos (e t)).succ
private lemma prependZeroFun_strictMono {k₂ m d : ℕ} (pos : Fin d ↪o Fin m)
    (e : Fin k₂ ↪o Fin d) : StrictMono (prependZeroFun pos e) := fun a b ↦ by
  refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
    simp only [prependZeroFun, Fin.cases_zero, Fin.cases_succ]
  · exact fun h ↦ absurd h (lt_irrefl _)
  · exact fun _ ↦ Fin.succ_pos _
  · exact fun h ↦ absurd h (Fin.not_lt_zero _)
  · exact fun h ↦
      Fin.succ_lt_succ_iff.mpr (pos.strictMono (e.strictMono (Fin.succ_lt_succ_iff.mp h)))
private def prependZeroEmb {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1) (pos : Fin d ↪o Fin m)
    (e : Fin k₂ ↪o Fin d) : Fin k₃ ↪o Fin (m + 1) :=
  (Fin.castOrderIso hk).toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono (prependZeroFun pos e) (prependZeroFun_strictMono pos e))
private lemma prependZeroEmb_zero {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1) (pos : Fin d ↪o Fin m)
    (e : Fin k₂ ↪o Fin d) : prependZeroEmb hk pos e (Fin.cast hk.symm 0) = 0 := by subst hk; rfl
private lemma prependZeroEmb_succ {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1) (pos : Fin d ↪o Fin m)
    (e : Fin k₂ ↪o Fin d) (t : Fin k₂) :
    prependZeroEmb hk pos e (Fin.cast hk.symm t.succ) = (pos (e t)).succ := by subst hk; rfl
private lemma prependZeroEmb_eq_iff {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1) (pos : Fin d ↪o Fin m)
    (e : Fin k₂ ↪o Fin d) {f : Fin k₃ ↪o Fin (m + 1)} (hf0 : f (Fin.cast hk.symm 0) = 0)
    (hfs : ∀ t : Fin k₂, f (Fin.cast hk.symm t.succ) = (pos (e t)).succ) :
    prependZeroEmb hk pos e = f := by
  subst hk; exact DFunLike.ext _ _ fun i ↦ Fin.cases hf0.symm (fun t ↦ (hfs t).symm) i
private lemma prependZeroEmb_eq_zero_or_succ {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1)
    (pos : Fin d ↪o Fin m) (e : Fin k₂ ↪o Fin d) (i : Fin k₃) :
    prependZeroEmb hk pos e i = 0 ∨
      ∃ t : Fin k₂, prependZeroEmb hk pos e i = (pos (e t)).succ := by
  subst hk; exact Fin.cases (Or.inl rfl) (fun t ↦ Or.inr ⟨t, rfl⟩) i

private lemma meshBoxX_prependZeroEmb_succ {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1)
    (pos : Fin d ↪o Fin m) (e : Fin k₂ ↪o Fin d) (u : Fin d) :
    Equiv.Perm.meshBoxX (prependZeroEmb hk pos e) (pos u).succ =
      (Equiv.Perm.meshBoxX e u).succ.cast (congrArg (· + 1) hk.symm) := by
  subst hk; apply Fin.ext
  rw [Equiv.Perm.val_meshBoxX, Fin.val_cast, Fin.val_succ, Equiv.Perm.val_meshBoxX]
  have hbij : (Finset.univ.filter fun i : Fin (k₂ + 1) ↦
      prependZeroEmb rfl pos e i < (pos u).succ) =
      insert 0 ((Finset.univ.filter fun t : Fin k₂ ↦ e t < u).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext i; refine Fin.cases (by simp [prependZeroEmb, prependZeroFun, Fin.succ_pos])
      (fun t ↦ by simp [prependZeroEmb, prependZeroFun]) i
  rw [hbij, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private lemma meshBoxX_prependZeroEmb_eq_succ {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1)
    (pos : Fin d ↪o Fin m) (e : Fin k₂ ↪o Fin d) (j : Fin m) :
    ∃ bx : Fin (k₂ + 1), Equiv.Perm.meshBoxX (prependZeroEmb hk pos e) j.succ =
      bx.succ.cast (congrArg (· + 1) hk.symm) := by
  subst hk
  exact Fin.eq_succ_of_ne_zero fun h0 ↦ Nat.not_lt_zero _
    (h0 ▸ (Equiv.Perm.lt_iff_val_lt_meshBoxX (prependZeroEmb rfl pos e) j.succ 0).mp
      (Fin.succ_pos j))

private lemma val_meshBoxY_prependZeroEmb {k₃ k₂ m d : ℕ} (hk : k₃ = k₂ + 1)
    (pos : Fin d ↪o Fin m) (e : Fin k₂ ↪o Fin d) (ω : Equiv.Perm (Fin (m + 1)))
    (q : Fin (m + 1)) :
    (Equiv.Perm.meshBoxY (prependZeroEmb hk pos e) ω q).val =
      (if ω 0 < ω q then 1 else 0) +
        (Finset.univ.filter fun t : Fin k₂ ↦ ω (pos (e t)).succ < ω q).card := by
  subst hk; rw [Equiv.Perm.val_meshBoxY]
  by_cases h0 : ω 0 < ω q
  · have hbij : (Finset.univ.filter fun i : Fin (k₂ + 1) ↦ ω (prependZeroEmb rfl pos e i) < ω q) =
        insert 0 ((Finset.univ.filter fun t : Fin k₂ ↦ ω (pos (e t)).succ < ω q).map
          ⟨Fin.succ, Fin.succ_injective _⟩) := by
      ext i; refine Fin.cases (by simp [prependZeroEmb, prependZeroFun, h0])
        (fun t ↦ by simp [prependZeroEmb, prependZeroFun]) i
    rw [hbij, Finset.card_insert_of_notMem (by simp), Finset.card_map]; simp [h0, add_comm]
  · have hbij : (Finset.univ.filter fun i : Fin (k₂ + 1) ↦ ω (prependZeroEmb rfl pos e i) < ω q) =
        (Finset.univ.filter fun t : Fin k₂ ↦ ω (pos (e t)).succ < ω q).map
          ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i; refine Fin.cases (by simp [prependZeroEmb, prependZeroFun, h0])
        (fun t ↦ by simp [prependZeroEmb, prependZeroFun]) i
    rw [hbij, Finset.card_map]; simp [h0]

private lemma apply_zero_eq_zero_of_col_zero_shaded {m : ℕ} {p : MeshPattern}
    (hcol : ∀ y : Fin (p.pattern.size + 1), (0, y) ∈ p.shaded)
    {ω : Equiv.Perm (Fin (m + 1))} (f : Equiv.Perm.MeshEmbedding p ω) :
    f ⟨0, p.pattern.size_pos⟩ = 0 := by
  by_contra hne
  have hpos : (0 : Fin (m + 1)) < f ⟨0, p.pattern.size_pos⟩ :=
    Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)
  have h0_not : (0 : Fin (m + 1)) ∉ f.img := fun hmem ↦ by
    rcases Equiv.Perm.MeshEmbedding.mem_img.mp hmem with ⟨i, hi⟩
    exact ne_of_gt (lt_of_lt_of_le hpos (f.toOrderEmbedding.monotone (Nat.zero_le i.val))) hi
  have hx0 : Equiv.Perm.meshBoxX f.toOrderEmbedding 0 = 0 := Fin.ext (by
    rw [Equiv.Perm.val_meshBoxX, Fin.val_zero, Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ Fin.not_lt_zero _ hi)
  have hav := f.meshBox_notMem_shaded h0_not
  rw [Equiv.Perm.meshBox_def, hx0] at hav; exact hav (hcol _)

private lemma meshCount_prependZero_bijection {m d : ℕ} {ω : Equiv.Perm (Fin (m + 1))}
    {T : Finset (Fin m)} (hT : T.card = d) {ω_sub : Equiv.Perm (Fin d)}
    {p₃ p₂ : MeshPattern} (hk : p₃.pattern.size = p₂.pattern.size + 1)
    (yMap : Fin (p₂.pattern.size + 1) → Fin (p₃.pattern.size + 1))
    (yOther : Fin (p₃.pattern.size + 1))
    (hcol0 : ∀ y : Fin (p₃.pattern.size + 1), (0, y) ∈ p₃.shaded)
    (hother : ∀ bx : Fin (p₂.pattern.size + 1),
      (bx.succ.cast (congrArg (· + 1) hk.symm), yOther) ∉ p₃.shaded)
    (hshift : ∀ x y : Fin (p₂.pattern.size + 1),
      (x.succ.cast (congrArg (· + 1) hk.symm), yMap y) ∈ p₃.shaded ↔ (x, y) ∈ p₂.shaded)
    (hmemT : ∀ (f : Equiv.Perm.MeshEmbedding p₃ ω) (t : Fin p₂.pattern.size)
      (h0 : f (Fin.cast hk.symm t.succ) ≠ 0), (f (Fin.cast hk.symm t.succ)).pred h0 ∈ T)
    (hiso : ∀ e : Fin p₂.pattern.size ↪o Fin d,
      IsOrderIsomorphic (fun i ↦ ω (prependZeroEmb hk (T.orderEmbOfFin hT) e i))
        p₃.pattern.perm ↔ IsOrderIsomorphic (fun t ↦ ω_sub (e t)) p₂.pattern.perm)
    (hy_in : ∀ (e : Fin p₂.pattern.size ↪o Fin d) (u : Fin d),
      Equiv.Perm.meshBoxY (prependZeroEmb hk (T.orderEmbOfFin hT) e) ω
        ((T.orderEmbOfFin hT u).succ) = yMap (Equiv.Perm.meshBoxY e ω_sub u))
    (hy_out : ∀ (e : Fin p₂.pattern.size ↪o Fin d) (j : Fin m), j ∉ T →
      Equiv.Perm.meshBoxY (prependZeroEmb hk (T.orderEmbOfFin hT) e) ω j.succ = yOther) :
    ω.meshCount p₃ = ω_sub.meshCount p₂ := by
  let pos := T.orderEmbOfFin hT; let iso := T.orderIsoOfFin hT
  have hf0_of (f : Equiv.Perm.MeshEmbedding p₃ ω) : f (Fin.cast hk.symm 0) = 0 :=
    apply_zero_eq_zero_of_col_zero_shaded hcol0 f
  have hne0 (f : Equiv.Perm.MeshEmbedding p₃ ω) (t : Fin p₂.pattern.size) :
      f (Fin.cast hk.symm t.succ) ≠ 0 :=
    ne_of_gt (hf0_of f ▸ f.strictMono
      (by change (0 : Fin (p₂.pattern.size + 1)) < t.succ; exact Fin.succ_pos t))
  let extractEmb (f : Equiv.Perm.MeshEmbedding p₃ ω) : Fin p₂.pattern.size ↪o Fin d :=
    OrderEmbedding.ofStrictMono
      (fun t ↦ iso.symm ⟨(f (Fin.cast hk.symm t.succ)).pred (hne0 f t), hmemT f t (hne0 f t)⟩)
      fun a b hab ↦ by
        rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk, ← Fin.succ_lt_succ_iff,
            Fin.succ_pred, Fin.succ_pred]
        exact f.strictMono (Fin.succ_lt_succ_iff.mpr hab)
  have heq_extract (f : Equiv.Perm.MeshEmbedding p₃ ω) :
      prependZeroEmb hk pos (extractEmb f) = f.toOrderEmbedding :=
    prependZeroEmb_eq_iff hk pos (extractEmb f) (hf0_of f) fun t ↦ by
      have hj : pos (extractEmb f t) = (f (Fin.cast hk.symm t.succ)).pred (hne0 f t) :=
        congrArg Subtype.val (iso.apply_symm_apply _)
      exact ((congrArg Fin.succ hj).trans (Fin.succ_pred _ (hne0 f t))).symm
  let invF (g : Equiv.Perm.MeshEmbedding p₂ ω_sub) : Equiv.Perm.MeshEmbedding p₃ ω :=
    let e := prependZeroEmb hk pos g.toOrderEmbedding
    { toOrderEmbedding := e
      orderIso_values := (hiso g.toOrderEmbedding).mpr g.orderIso_values
      avoids_shaded := fun q hq ↦ by
        have hq0 : q ≠ 0 := fun h ↦ hq (Finset.mem_map.mpr ⟨Fin.cast hk.symm 0,
          Finset.mem_univ _, (prependZeroEmb_zero hk pos g.toOrderEmbedding).trans h.symm⟩)
        let j := q.pred hq0; have hqj : q = j.succ := (Fin.succ_pred q hq0).symm
        rw [hqj]; by_cases hjT : j ∈ T
        · let u := iso.symm ⟨j, hjT⟩
          have hposu : pos u = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hjT⟩)
          have hu_not : u ∉ Finset.univ.map g.toOrderEmbedding.toEmbedding := fun hmem ↦ by
            rcases Finset.mem_map.mp hmem with ⟨t, _, ht⟩
            exact hq (Finset.mem_map.mpr ⟨Fin.cast hk.symm t.succ, Finset.mem_univ _, by
              change prependZeroEmb hk pos g.toOrderEmbedding (Fin.cast hk.symm t.succ) = q
              rw [prependZeroEmb_succ, show g.toOrderEmbedding t = u from ht, hposu, ← hqj]⟩)
          rw [← hposu, Equiv.Perm.meshBox_def, meshBoxX_prependZeroEmb_succ, hy_in, hshift,
              ← Equiv.Perm.meshBox_def]
          exact g.avoids_shaded u hu_not
        · obtain ⟨bx, hbx⟩ := meshBoxX_prependZeroEmb_eq_succ hk pos g.toOrderEmbedding j
          rw [Equiv.Perm.meshBox_def, hbx, hy_out g.toOrderEmbedding j hjT]
          exact hother bx }
  rw [Equiv.Perm.meshCount_eq_card, Equiv.Perm.meshCount_eq_card]
  exact Fintype.card_congr
    { toFun := fun f ↦
        { toOrderEmbedding := extractEmb f
          orderIso_values := by
            have hv := f.orderIso_values; rw [← heq_extract f] at hv
            exact (hiso (extractEmb f)).mp hv
          avoids_shaded := fun u hu ↦ by
            have hq_not : (pos u).succ ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := by
              rw [← heq_extract f, Finset.mem_map]; rintro ⟨i, _, hi⟩
              rcases prependZeroEmb_eq_zero_or_succ hk pos (extractEmb f) i with h0 | ⟨t, ht⟩
              · exact Fin.succ_ne_zero _ (hi.symm.trans h0)
              · exact hu (Finset.mem_map.mpr ⟨t, Finset.mem_univ _,
                  pos.injective (Fin.succ_inj.mp (ht.symm.trans hi))⟩)
            have hav := f.avoids_shaded (pos u).succ hq_not
            rwa [← heq_extract f, Equiv.Perm.meshBox_def, meshBoxX_prependZeroEmb_succ, hy_in,
                 hshift, ← Equiv.Perm.meshBox_def] at hav }
      invFun := invF
      left_inv := fun f ↦ Equiv.Perm.MeshEmbedding.ext fun i ↦
        congrArg (fun emb : Fin p₃.pattern.size ↪o Fin (m + 1) ↦ emb i) (heq_extract f)
      right_inv := fun g ↦ Equiv.Perm.MeshEmbedding.ext fun t ↦ by
        have h := congrArg (fun emb : Fin p₃.pattern.size ↪o Fin (m + 1) ↦
          emb (Fin.cast hk.symm t.succ)) (heq_extract (invF g))
        rw [prependZeroEmb_succ,
            show (invF g).toOrderEmbedding = prependZeroEmb hk pos g.toOrderEmbedding from rfl,
            prependZeroEmb_succ] at h
        exact pos.injective (Fin.succ_inj.mp h) }

private lemma forall_lt_iff_succ {k₃ k₂ : ℕ} (hk : k₃ = k₂ + 1) {α : Type*} [LinearOrder α]
    (g : Fin k₃ → α) :
    (∀ a b : Fin k₃, g a < g b ↔ a < b) ↔
      (∀ t : Fin k₂, g (Fin.cast hk.symm 0) < g (Fin.cast hk.symm t.succ)) ∧
        ∀ t₁ t₂ : Fin k₂,
          g (Fin.cast hk.symm t₁.succ) < g (Fin.cast hk.symm t₂.succ) ↔ t₁ < t₂ := by
  subst hk; refine ⟨fun h ↦ ⟨fun t ↦ (h 0 t.succ).mpr (Fin.succ_pos t),
    fun t₁ t₂ ↦ (h t₁.succ t₂.succ).trans Fin.succ_lt_succ_iff⟩, fun ⟨h0, hs⟩ a b ↦ ?_⟩
  refine Fin.cases ?_ (fun t₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun t₂ ↦ ?_) b
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_true (h0 t₂) (Fin.succ_pos t₂)
  · exact iff_of_false (not_lt_of_gt (h0 t₁)) (Fin.not_lt_zero _)
  · exact (hs t₁ t₂).trans Fin.succ_lt_succ_iff.symm

private lemma forall_rev_lt_iff_succ {k₃ k₂ : ℕ} (hk : k₃ = k₂ + 1) {α : Type*} [LinearOrder α]
    (g : Fin k₃ → α) :
    (∀ a b : Fin k₃, g a < g b ↔ b < a) ↔
      (∀ t : Fin k₂, g (Fin.cast hk.symm t.succ) < g (Fin.cast hk.symm 0)) ∧
        ∀ t₁ t₂ : Fin k₂,
          g (Fin.cast hk.symm t₁.succ) < g (Fin.cast hk.symm t₂.succ) ↔ t₂ < t₁ := by
  subst hk; refine ⟨fun h ↦ ⟨fun t ↦ (h t.succ 0).mpr (Fin.succ_pos t),
    fun t₁ t₂ ↦ (h t₁.succ t₂.succ).trans Fin.succ_lt_succ_iff⟩, fun ⟨h0, hs⟩ a b ↦ ?_⟩
  refine Fin.cases ?_ (fun t₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun t₂ ↦ ?_) b
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_false (not_lt_of_gt (h0 t₂)) (Fin.not_lt_zero _)
  · exact iff_of_true (h0 t₁) (Fin.succ_pos t₁)
  · exact (hs t₁ t₂).trans Fin.succ_lt_succ_iff.symm

private lemma size_pairA17_fst_eq : pairA17.1.pattern.size = tildePat1.pattern.size + 1 := rfl
private lemma size_pairA17_snd_eq : pairA17.2.pattern.size = tildePat2.pattern.size + 1 := rfl

private lemma meshCount_assembleFirstElemTuple_pairA17_fst {m : ℕ} (x : FirstElemTuple m) :
    (assembleFirstElemTuple x).meshCount pairA17.1 = x.2.2.1.meshCount tildePat1 := by
  let ω := assembleFirstElemTuple x; let r := x.1; let S := x.2.1.1
  let hS := x.2.1.2; let ωA := x.2.2.1; let hSc := card_compl_of_card_eq hS
  let posA := Sᶜ.orderEmbOfFin hSc
  have hω0 : ω 0 = r := rfl
  have hωA : ∀ u, ω (posA u).succ = valAbove r (ωA u) := assembleFirstElemTuple_posA x
  have hω_lt : ∀ j, ω j.succ < r ↔ j ∈ S := assembleFirstElemTuple_succ_lt_iff x
  refine meshCount_prependZero_bijection hSc size_pairA17_fst_eq
    (fun y ↦ y.succ.cast rfl) 0 (by decide) (by decide) (by decide)
    (fun f t h0 ↦ ?_) (fun e ↦ ?_) (fun e u ↦ ?_) (fun e j hj ↦ ?_)
  · have hf0 : f (Fin.cast size_pairA17_fst_eq.symm 0) = 0 :=
      apply_zero_eq_zero_of_col_zero_shaded (by decide) f
    have hr_lt : r < ω ((f (Fin.cast size_pairA17_fst_eq.symm t.succ)).pred h0).succ := by
      rw [Fin.succ_pred, ← hω0, ← hf0]
      exact (f.orderIso_values (Fin.cast size_pairA17_fst_eq.symm 0)
        (Fin.cast size_pairA17_fst_eq.symm t.succ)).mpr (Fin.succ_pos t)
    exact Finset.mem_compl.mpr fun hjS ↦ not_lt_of_gt hr_lt ((hω_lt _).mpr hjS)
  · change (∀ a b, ω (prependZeroEmb size_pairA17_fst_eq posA e a) <
        ω (prependZeroEmb size_pairA17_fst_eq posA e b) ↔ a < b) ↔
      ∀ t₁ t₂, ωA (e t₁) < ωA (e t₂) ↔ t₁ < t₂
    rw [forall_lt_iff_succ size_pairA17_fst_eq, and_iff_right fun t ↦ by
      rw [prependZeroEmb_zero, prependZeroEmb_succ, hω0, hωA]; exact r_lt_valAbove r _]
    simp only [prependZeroEmb_succ, hωA, valAbove_lt_iff]
  · apply Fin.ext; rw [val_meshBoxY_prependZeroEmb]
    change (if ω 0 < ω (posA u).succ then 1 else 0) +
      (Finset.univ.filter fun t ↦ ω (posA (e t)).succ < ω (posA u).succ).card =
      (Equiv.Perm.meshBoxY e ωA u).val + 1
    rw [Equiv.Perm.val_meshBoxY]
    simp only [hω0, hωA, r_lt_valAbove, ↓reduceIte, valAbove_lt_iff, add_comm]
  · have hlt_r : ω j.succ < r := (hω_lt j).mpr (Finset.notMem_compl.mp hj)
    apply Fin.ext; rw [val_meshBoxY_prependZeroEmb, Fin.val_zero]
    have hemp : (Finset.univ.filter fun t ↦ ω (posA (e t)).succ < ω j.succ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun t _ ↦ by
        rw [hωA]; exact not_lt_of_gt (hlt_r.trans (r_lt_valAbove r _))
    rw [hemp, Finset.card_empty, add_zero, ite_eq_right_iff]
    exact fun h ↦ absurd (hω0 ▸ h) (not_lt_of_gt hlt_r)

private lemma meshCount_assembleFirstElemTuple_pairA17_snd {m : ℕ} (x : FirstElemTuple m) :
    (assembleFirstElemTuple x).meshCount pairA17.2 = x.2.2.2.meshCount tildePat2 := by
  let ω := assembleFirstElemTuple x; let r := x.1; let S := x.2.1.1
  let hS := x.2.1.2; let ωB := x.2.2.2; let posB := S.orderEmbOfFin hS
  have hω0 : ω 0 = r := rfl
  have hωB : ∀ u, ω (posB u).succ = valBelow r (ωB u) := assembleFirstElemTuple_posB x
  have hω_lt : ∀ j, ω j.succ < r ↔ j ∈ S := assembleFirstElemTuple_succ_lt_iff x
  refine meshCount_prependZero_bijection hS size_pairA17_snd_eq
    (fun y ↦ y.castSucc.cast rfl) (Fin.last pairA17.2.pattern.size)
    (by decide) (by decide) (by decide)
    (fun f t h0 ↦ ?_) (fun e ↦ ?_) (fun e u ↦ ?_) (fun e j hj ↦ ?_)
  · have hf0 : f (Fin.cast size_pairA17_snd_eq.symm 0) = 0 :=
      apply_zero_eq_zero_of_col_zero_shaded (by decide) f
    have hlt_r : ω ((f (Fin.cast size_pairA17_snd_eq.symm t.succ)).pred h0).succ < r := by
      rw [Fin.succ_pred, ← hω0, ← hf0]
      exact (f.orderIso_values (Fin.cast size_pairA17_snd_eq.symm t.succ)
        (Fin.cast size_pairA17_snd_eq.symm 0)).mpr (Fin.rev_lt_rev.mpr (Fin.succ_pos t))
    exact (hω_lt _).mp hlt_r
  · have h321 : ∀ a b : Fin pairA17.2.pattern.size,
        pairA17.2.pattern.perm a < pairA17.2.pattern.perm b ↔ b < a := fun _ _ ↦ Fin.rev_lt_rev
    have h21 : ∀ t₁ t₂ : Fin tildePat2.pattern.size,
        tildePat2.pattern.perm t₁ < tildePat2.pattern.perm t₂ ↔ t₂ < t₁ :=
      fun _ _ ↦ Fin.rev_lt_rev
    change (∀ a b, ω (prependZeroEmb size_pairA17_snd_eq posB e a) <
        ω (prependZeroEmb size_pairA17_snd_eq posB e b) ↔
        pairA17.2.pattern.perm a < pairA17.2.pattern.perm b) ↔
      ∀ t₁ t₂, ωB (e t₁) < ωB (e t₂) ↔ tildePat2.pattern.perm t₁ < tildePat2.pattern.perm t₂
    simp only [h321, h21]
    rw [forall_rev_lt_iff_succ size_pairA17_snd_eq, and_iff_right fun t ↦ by
      rw [prependZeroEmb_zero, prependZeroEmb_succ, hω0, hωB]; exact valBelow_lt r _]
    simp only [prependZeroEmb_succ, hωB, valBelow_lt_iff]
  · apply Fin.ext; rw [val_meshBoxY_prependZeroEmb]
    change (if ω 0 < ω (posB u).succ then 1 else 0) +
      (Finset.univ.filter fun t ↦ ω (posB (e t)).succ < ω (posB u).succ).card =
      (Equiv.Perm.meshBoxY e ωB u).val
    rw [Equiv.Perm.val_meshBoxY]
    simp only [hω0, hωB, not_lt_of_gt (valBelow_lt r _), ↓reduceIte, zero_add, valBelow_lt_iff]
  · have hr_lt : r < ω j.succ := lt_of_le_of_ne (not_lt.mp (mt (hω_lt j).mp hj))
      fun h ↦ Fin.succ_ne_zero j (ω.injective h.symm)
    apply Fin.ext; rw [val_meshBoxY_prependZeroEmb, Fin.val_last]
    have huniv : (Finset.univ.filter fun t ↦ ω (posB (e t)).succ < ω j.succ) = Finset.univ :=
      Finset.filter_eq_self.mpr fun t _ ↦ by rw [hωB]; exact (valBelow_lt r _).trans hr_lt
    rw [huniv, Finset.card_fin]
    have hite : (if ω 0 < ω j.succ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (hω0 ▸ hr_lt) h
    rw [hite]; rfl

/-- Under `firstElemDecompEquiv m`, the `pairA17` occurrence counts of `ω : Perm (Fin (m + 1))`
equal the `tildePat1` count on `ω_A` and the `tildePat2` count on `ω_B`. -/
theorem meshCount_firstElemDecompEquiv (m : ℕ) (ω : Equiv.Perm (Fin (m + 1))) :
    ω.meshCount pairA17.1 = (firstElemDecompEquiv m ω).2.2.1.meshCount tildePat1 ∧
      ω.meshCount pairA17.2 = (firstElemDecompEquiv m ω).2.2.2.meshCount tildePat2 := by
  let x := firstElemDecompEquiv m ω
  have hω : ω = assembleFirstElemTuple x := ((firstElemDecompEquiv m).symm_apply_apply ω).symm
  exact ⟨(congrArg (Equiv.Perm.meshCount pairA17.1) hω).trans
           (meshCount_assembleFirstElemTuple_pairA17_fst x),
         (congrArg (Equiv.Perm.meshCount pairA17.2) hω).trans
           (meshCount_assembleFirstElemTuple_pairA17_snd x)⟩

/-- Exact binomial convolution expressing `jointMeshCount n pairA17.1 pairA17.2 k ℓ` (`1 ≤ n`) in
terms of `meshCountDist` of `tildePat1` and `tildePat2`. -/
theorem jointMeshCount_pairA17_eq_sum {n : ℕ} (hn : 1 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n pairA17.1 pairA17.2 k ℓ =
      ∑ i ∈ Finset.range n, (n - 1).choose i *
        MeshPattern.meshCountDist i tildePat1 k *
        MeshPattern.meshCountDist (n - 1 - i) tildePat2 ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]; rw [MeshPattern.jointMeshCount_def, ← Fintype.card_subtype]
  have hcard : Fintype.card {ω : Equiv.Perm (Fin (m + 1)) //
      ω.meshCount pairA17.1 = k ∧ ω.meshCount pairA17.2 = ℓ} =
      Fintype.card {x : FirstElemTuple m //
        x.2.2.1.meshCount tildePat1 = k ∧ x.2.2.2.meshCount tildePat2 = ℓ} :=
    Fintype.card_congr ((firstElemDecompEquiv m).subtypeEquiv fun ω ↦ by
      rcases meshCount_firstElemDecompEquiv m ω with ⟨h1, h2⟩; rw [h1, h2])
  let Fiber (r : Fin (m + 1)) :=
    {S : Finset (Fin m) // S.card = r.val} ×
      {ωA : Equiv.Perm (Fin (m - r.val)) // ωA.meshCount tildePat1 = k} ×
      {ωB : Equiv.Perm (Fin r.val) // ωB.meshCount tildePat2 = ℓ}
  have hsig : {x : FirstElemTuple m //
      x.2.2.1.meshCount tildePat1 = k ∧ x.2.2.2.meshCount tildePat2 = ℓ} ≃
      Σ r : Fin (m + 1), Fiber r :=
    ⟨fun ⟨⟨r, S, ωA, ωB⟩, hA, hB⟩ ↦ ⟨r, S, ⟨ωA, hA⟩, ⟨ωB, hB⟩⟩,
     fun ⟨r, S, ⟨ωA, hA⟩, ⟨ωB, hB⟩⟩ ↦ ⟨⟨r, S, ωA, ωB⟩, hA, hB⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, Fintype.card_congr hsig, Fintype.card_sigma]
  let g (i : ℕ) := m.choose i * MeshPattern.meshCountDist (m - i) tildePat1 k *
    MeshPattern.meshCountDist i tildePat2 ℓ
  have hfib (r : Fin (m + 1)) : Fintype.card (Fiber r) = g r.val := by
    dsimp only [Fiber, g]
    rw [Fintype.card_prod, Fintype.card_prod, card_subtype_finset_card_eq, Fintype.card_subtype,
        Fintype.card_subtype, ← MeshPattern.meshCountDist_def, ← MeshPattern.meshCountDist_def,
        mul_assoc]
  simp_rw [hfib]; rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp only [g]; rw [Nat.add_one_sub_one, Nat.sub_sub_self hle, Nat.choose_symm hle]

/-- `pairA17` is jointly equidistributed across all `S_n`. -/
theorem isJointEquidistributed_pairA17 :
    MeshPattern.IsJointEquidistributed pairA17.1 pairA17.2 :=
  (MeshPattern.isJointEquidistributed_def _ _).mpr fun n k ℓ ↦ by
    cases n with
    | zero =>
      rw [MeshPattern.jointMeshCount_def, MeshPattern.jointMeshCount_def]
      simp_rw [Equiv.Perm.meshCount_zero, and_comm]
    | succ m =>
      rw [jointMeshCount_pairA17_eq_sum (by omega) k ℓ,
          jointMeshCount_pairA17_eq_sum (by omega) ℓ k]
      simp only [Nat.add_sub_cancel]
      rw [← Finset.sum_range_reflect (fun i ↦ m.choose i * _ * _)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Nat.add_one_sub_one, Nat.sub_sub_self hle, Nat.choose_symm hle,
        ← (MeshPattern.isEquidistributed_def _ _).mp isEquidistributed_tildePat1_tildePat2 _ _]
      ring

/-! ### Dihedral orbit and closed-form joint distributions for `A17`–`A24` -/

/-- Dihedral chains linking `pairA17` to `pairA18`..`pairA24` via `complement`, `reverse`, `inv`.
-/
theorem pairA17_dihedral_chains :
    (pairA17.1.complement = pairA18.2 ∧ pairA17.2.complement = pairA18.1) ∧
    (pairA18.2.reverse = pairA22.1 ∧ pairA18.1.reverse = pairA22.2) ∧
    (pairA22.1.complement = pairA21.2 ∧ pairA22.2.complement = pairA21.1) ∧
    (pairA17.1.inv = pairA19.1 ∧ pairA17.2.inv = pairA19.2) ∧
    (pairA19.1.reverse = pairA20.2 ∧ pairA19.2.reverse = pairA20.1) ∧
    (pairA20.2.complement = pairA23.1 ∧ pairA20.1.complement = pairA23.2) ∧
    (pairA23.1.reverse = pairA24.2 ∧ pairA23.2.reverse = pairA24.1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    exact MeshPattern.eq_of_pattern_eq (by decide) (by decide)

/-- Every pair `antiPair i` among `A17`–`A24` (`16 ≤ i.val ∧ i.val < 24`) has the same joint
distribution as `pairA17`. -/
theorem sameJointDist_pairA17_antiPair_16_to_23 (i : Fin 36) (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) :
    MeshPattern.SameJointDist pairA17.1 pairA17.2 (antiPair i).1 (antiPair i).2 := by
  rcases pairA17_dihedral_chains with
    ⟨⟨h18a, h18b⟩, ⟨h22a, h22b⟩, ⟨h21a, h21b⟩, ⟨h19a, h19b⟩, ⟨h20a, h20b⟩, ⟨h23a, h23b⟩,
     ⟨h24a, h24b⟩⟩
  have hjd := isJointEquidistributed_pairA17
  have h18s := sameJointDist_of_complement h18a h18b
  have h18 := h18s.swap_of_isJointEquidistributed hjd
  have h22 := h18s.trans (sameJointDist_of_reverse h22a h22b)
  have h21 :=
    (h22.trans (sameJointDist_of_complement h21a h21b)).swap_of_isJointEquidistributed hjd
  have h19 := sameJointDist_of_inv h19a h19b
  have h20s := h19.trans (sameJointDist_of_reverse h20a h20b)
  have h20 := h20s.swap_of_isJointEquidistributed hjd
  have h23 := h20s.trans (sameJointDist_of_complement h23a h23b)
  have h24 := (h23.trans (sameJointDist_of_reverse h24a h24b)).swap_of_isJointEquidistributed hjd
  (fin_cases i <;> dsimp only at * <;> try omega)
  exacts [MeshPattern.SameJointDist.refl _ _, h18, h19, h20, h21, h22, h23, h24]

/-- All 8 minus-antipodal pairs `A17`–`A24` share the exact same joint distribution on `S_n`. -/
theorem sameJointDist_antiPair_16_to_23 (i j : Fin 36) (hi1 : 16 ≤ i.val) (hi2 : i.val < 24)
    (hj1 : 16 ≤ j.val) (hj2 : j.val < 24) :
    MeshPattern.SameJointDist (antiPair i).1 (antiPair i).2 (antiPair j).1 (antiPair j).2 :=
  (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2).symm.trans
    (sameJointDist_pairA17_antiPair_16_to_23 j hj1 hj2)

/-- All 8 minus-antipodal pairs `A17`–`A24` (`16 ≤ i.val ∧ i.val < 24`) are jointly
equidistributed. -/
theorem isJointEquidistributed_antiPair_16_to_23 (i : Fin 36) (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) :
    MeshPattern.IsJointEquidistributed (antiPair i).1 (antiPair i).2 :=
  (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2).isJointEquidistributed_iff.mp
    isJointEquidistributed_pairA17

/-- All 8 pairs `16 ≤ i.val ∧ i.val < 24` in `table2AntiPair` are jointly equidistributed. -/
theorem isJointEquidistributed_table2AntiPair_16_to_23 (i : Fin 36) (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) :
    MeshPattern.IsJointEquidistributed (table2AntiPair i).1 (table2AntiPair i).2 := by
  have heq : table2Perm i = i := by (fin_cases i <;> dsimp only at * <;> try omega) <;> rfl
  rw [table2AntiPair_def, heq]; exact isJointEquidistributed_antiPair_16_to_23 i hi1 hi2

private lemma sum_range_succ_split_ends {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (m + 1), f i = f 0 + f m + ∑ i ∈ Finset.Icc 1 (m - 1), f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Finset.sum_range_succ, show 1 + d - 1 = d by omega]
  have hrange : Finset.range (1 + d) = insert 0 (Finset.Icc 1 d) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]; omega

/-- Master Stirling Chu–Vandermonde closed form for `jointMeshCount n p q k ℓ` (`2 ≤ n`) for any
pair `(p, q)` sharing the joint distribution of `pairA17`. -/
theorem jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17 {p q : MeshPattern}
    (hsame : MeshPattern.SameJointDist pairA17.1 pairA17.2 p q) {n : ℕ} (hn : 2 ≤ n) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n p q k ℓ =
      (if k = 0 then Nat.stirlingFirst (n - 1) (ℓ + 1) else 0) +
        (if ℓ = 0 then Nat.stirlingFirst (n - 1) (k + 1) else 0) +
        (k + ℓ + 2).choose (k + 1) * Nat.stirlingFirst (n - 1) (k + ℓ + 2) := by
  rw [← (MeshPattern.sameJointDist_def _ _ _ _).mp hsame n k ℓ,
      jointMeshCount_pairA17_eq_sum (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]; rw [sum_range_succ_split_ends hm]
  have h0 : m.choose 0 * MeshPattern.meshCountDist 0 tildePat1 k *
      MeshPattern.meshCountDist (m - 0) tildePat2 ℓ =
      if k = 0 then Nat.stirlingFirst m (ℓ + 1) else 0 := by
    rw [Nat.choose_zero_right, Nat.sub_zero, meshCountDist_zero_eq_ite,
        meshCountDist_tildePat2_eq_stirlingFirst hm]; split_ifs <;> simp
  have hm_end : m.choose m * MeshPattern.meshCountDist m tildePat1 k *
      MeshPattern.meshCountDist (m - m) tildePat2 ℓ =
      if ℓ = 0 then Nat.stirlingFirst m (k + 1) else 0 := by
    rw [Nat.choose_self, Nat.sub_self, meshCountDist_zero_eq_ite,
        meshCountDist_tildePat1_eq_stirlingFirst hm]; split_ifs <;> simp
  have hcongr : (∑ i ∈ Finset.Icc 1 (m - 1),
      m.choose i * MeshPattern.meshCountDist i tildePat1 k *
        MeshPattern.meshCountDist (m - i) tildePat2 ℓ) =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        m.choose i * Nat.stirlingFirst i (k + 1) * Nat.stirlingFirst (m - i) (ℓ + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      rw [meshCountDist_tildePat1_eq_stirlingFirst hi1,
          meshCountDist_tildePat2_eq_stirlingFirst (by omega)]
  have hfull := Nat.sum_choose_mul_stirlingFirst m (k + 1) (ℓ + 1)
  rw [sum_range_succ_split_ends hm, Nat.stirlingFirst_eq_zero_of_lt (Nat.succ_pos k),
      Nat.sub_self, Nat.stirlingFirst_eq_zero_of_lt (Nat.succ_pos ℓ)] at hfull
  simp only [mul_zero, zero_mul, add_zero, zero_add] at hfull
  rw [h0, hm_end, hcongr, hfull, show k + 1 + (ℓ + 1) = k + ℓ + 2 by omega]

/-- Every `ω ∈ S_n` (`2 ≤ n`) has at most `n - 2` occurrences of each pattern in `A17`–`A24`. -/
theorem meshCount_antiPair_16_to_23_le_sub_two {i : Fin 36} (hi1 : 16 ≤ i.val) (hi2 : i.val < 24)
    {n : ℕ} (hn : 2 ≤ n) (ω : Equiv.Perm (Fin n)) :
    ω.meshCount (antiPair i).1 ≤ n - 2 ∧ ω.meshCount (antiPair i).2 ≤ n - 2 := by
  set k := ω.meshCount (antiPair i).1; set ℓ := ω.meshCount (antiPair i).2
  have hpos : 0 < MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 k ℓ :=
    Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  rw [jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn k ℓ] at hpos
  refine ⟨?_, ?_⟩ <;> by_contra hgt
  · simp [show k ≠ 0 by omega, Nat.stirlingFirst_eq_zero_of_lt (by omega : n - 1 < k + 1),
          Nat.stirlingFirst_eq_zero_of_lt (by omega : n - 1 < k + ℓ + 2)] at hpos
  · simp [show ℓ ≠ 0 by omega, Nat.stirlingFirst_eq_zero_of_lt (by omega : n - 1 < ℓ + 1),
          Nat.stirlingFirst_eq_zero_of_lt (by omega : n - 1 < k + ℓ + 2)] at hpos

/-- Interior case `1 ≤ k` and `1 ≤ ℓ` of `T_{n, k, ℓ}` for `A17`–`A24` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_pos_pos {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 k ℓ =
      (k + ℓ + 2).choose (k + 1) * Nat.stirlingFirst (n - 1) (k + ℓ + 2) := by
  rw [jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn]
  simp [show k ≠ 0 by omega, show ℓ ≠ 0 by omega]
/-- Boundary case `1 ≤ k` and `ℓ = 0` of `T_{n, k, 0}` for `A17`–`A24` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_pos_zero {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 k 0 =
      (k + 2) * Nat.stirlingFirst (n - 1) (k + 2) + Nat.stirlingFirst (n - 1) (k + 1) := by
  rw [jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn,
      show k + 0 + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right (k + 1)]
  simp [show k ≠ 0 by omega, add_comm]
/-- Boundary case `k = 0` and `1 ≤ ℓ` of `T_{n, 0, ℓ}` for `A17`–`A24` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_zero_pos {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 ℓ =
      (ℓ + 2) * Nat.stirlingFirst (n - 1) (ℓ + 2) + Nat.stirlingFirst (n - 1) (ℓ + 1) := by
  rw [jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn]
  simp [show ℓ ≠ 0 by omega, add_comm]
/-- Avoidance Stirling decomposition `T_{n, 0, 0} = 2 c(n - 1, 2) + 2 c(n - 1, 1)` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_zero_zero_nat {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n : ℕ} (hn : 2 ≤ n) :
    MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 =
      2 * Nat.stirlingFirst (n - 1) 2 + 2 * Nat.stirlingFirst (n - 1) 1 := by
  rw [jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn]; simp; ring

/-- Joint avoidance formula `T_{n, 0, 0} = 2 (n - 2)! (1 + ∑_{j=1}^{n-2} 1/j) =
2 (n - 2)! (1 + H_{n - 2})` in `ℚ` for `A17`–`A24` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_zero_zero {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n : ℕ} (hn : 2 ≤ n) :
    (MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 : ℚ) =
      2 * ((n - 2).factorial : ℚ) * (1 + ∑ j ∈ Finset.Icc 1 (n - 2), (1 : ℚ) / j) ∧
    (MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 : ℚ) =
      2 * ((n - 2).factorial : ℚ) * (1 + harmonic (n - 2)) := by
  have hharm : (MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 : ℚ) =
      2 * ((n - 2).factorial : ℚ) * (1 + harmonic (n - 2)) := by
    rw [jointMeshCount_antiPair_16_to_23_zero_zero_nat hi1 hi2 hn,
        show n - 1 = (n - 2) + 1 by omega]
    push_cast; exact Nat.two_mul_stirlingFirst_two_add_one (n - 2)
  refine ⟨?_, hharm⟩; rw [hharm, harmonic_eq_sum_Icc]; simp only [one_div]

/-- The `m`-harmonic number `m! * (1 + H_m)` (`OEIS A000774`). -/
def nHarmonicNumber (m : ℕ) : ℚ := (m.factorial : ℚ) * (1 + harmonic m)
theorem nHarmonicNumber_def (m : ℕ) :
    nHarmonicNumber m = (m.factorial : ℚ) * (1 + harmonic m) := by rfl
@[simp, grind =] theorem nHarmonicNumber_eq_sum_Icc (m : ℕ) :
    nHarmonicNumber m = (m.factorial : ℚ) * (1 + ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / j) := by
  rw [nHarmonicNumber_def, harmonic_eq_sum_Icc]; simp only [one_div]
/-- Joint avoidance count `T_{n, 0, 0} = 2 * nHarmonicNumber (n - 2)` on `A17`–`A24` (`2 ≤ n`). -/
theorem jointMeshCount_antiPair_16_to_23_zero_zero_eq_two_mul_nHarmonicNumber {i : Fin 36}
    (hi1 : 16 ≤ i.val) (hi2 : i.val < 24) {n : ℕ} (hn : 2 ≤ n) :
    (MeshPattern.jointMeshCount n (antiPair i).1 (antiPair i).2 0 0 : ℚ) =
      2 * nHarmonicNumber (n - 2) := by
  rw [(jointMeshCount_antiPair_16_to_23_zero_zero hi1 hi2 hn).2, nHarmonicNumber_def, mul_assoc]
/-- Truncated and full bivariate generating polynomials coincide on `A17`–`A24` for `2 ≤ n`. -/
theorem jointPairPoly_antiPair_16_to_23_eq_jointGenPoly {i : Fin 36} (hi1 : 16 ≤ i.val)
    (hi2 : i.val < 24) {n : ℕ} (hn : 2 ≤ n) :
    jointPairPoly (antiPair i).1 (antiPair i).2 n =
      MeshPattern.jointGenPoly (antiPair i).1 (antiPair i).2 n :=
  jointPairPoly_eq_jointGenPoly hn (meshCount_antiPair_16_to_23_le_sub_two hi1 hi2 hn)

/-- Explicit bivariate generating polynomial identity for `jointPairPoly` on `A17`–`A24`
(`2 ≤ n`). -/
theorem jointPairPoly_antiPair_16_to_23 {i : Fin 36} (hi1 : 16 ≤ i.val) (hi2 : i.val < 24)
    {n : ℕ} (hn : 2 ≤ n) :
    jointPairPoly (antiPair i).1 (antiPair i).2 n =
      (∑ j ∈ Finset.range (n - 1),
        MvPolynomial.C (Nat.stirlingFirst (n - 1) (j + 1) : ℤ) *
          (MvPolynomial.X 0 ^ j + MvPolynomial.X 1 ^ j)) +
      ∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
        MvPolynomial.C
          (((k + ℓ + 2).choose (k + 1) * Nat.stirlingFirst (n - 1) (k + ℓ + 2) : ℕ) : ℤ) *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ := by
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  change jointPairPoly (antiPair i).1 (antiPair i).2 n =
    (∑ j ∈ Finset.range (n - 1),
      MvPolynomial.C (Nat.stirlingFirst (n - 1) (j + 1) : ℤ) * (x ^ j + y ^ j)) +
    ∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
      MvPolynomial.C
        (((k + ℓ + 2).choose (k + 1) * Nat.stirlingFirst (n - 1) (k + ℓ + 2) : ℕ) : ℤ) *
        x ^ k * y ^ ℓ
  rw [jointPairPoly_def]
  simp_rw [show MvPolynomial.X (0 : Fin 2) = x from rfl,
    show MvPolynomial.X (1 : Fin 2) = y from rfl,
    jointMeshCount_eq_stirlingFirst_of_sameJointDist_pairA17
      (sameJointDist_pairA17_antiPair_16_to_23 i hi1 hi2) hn,
    Nat.cast_add, map_add, add_mul, Finset.sum_add_distrib]
  have hpos : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
  have hsum1 : (∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
      MvPolynomial.C ((if k = 0 then Nat.stirlingFirst (n - 1) (ℓ + 1) else 0 : ℕ) : ℤ) *
        x ^ k * y ^ ℓ) =
      ∑ j ∈ Finset.range (n - 1),
        MvPolynomial.C (Nat.stirlingFirst (n - 1) (j + 1) : ℤ) * y ^ j := by
    have hk (k : ℕ) : (∑ ℓ ∈ Finset.range (n - 1),
        MvPolynomial.C ((if k = 0 then Nat.stirlingFirst (n - 1) (ℓ + 1) else 0 : ℕ) : ℤ) *
          x ^ k * y ^ ℓ) =
        if k = 0 then ∑ j ∈ Finset.range (n - 1),
          MvPolynomial.C (Nat.stirlingFirst (n - 1) (j + 1) : ℤ) * y ^ j
        else 0 := by by_cases h0 : k = 0 <;> simp [h0]
    simp_rw [hk]; simp [hpos]
  have hsum2 : (∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
      MvPolynomial.C ((if ℓ = 0 then Nat.stirlingFirst (n - 1) (k + 1) else 0 : ℕ) : ℤ) *
        x ^ k * y ^ ℓ) =
      ∑ j ∈ Finset.range (n - 1),
        MvPolynomial.C (Nat.stirlingFirst (n - 1) (j + 1) : ℤ) * x ^ j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hℓ (ℓ : ℕ) :
        MvPolynomial.C ((if ℓ = 0 then Nat.stirlingFirst (n - 1) (k + 1) else 0 : ℕ) : ℤ) *
          x ^ k * y ^ ℓ =
        if ℓ = 0 then MvPolynomial.C (Nat.stirlingFirst (n - 1) (k + 1) : ℤ) * x ^ k else 0 := by
      by_cases h0 : ℓ = 0 <;> simp [h0]
    simp_rw [hℓ]; simp [hpos]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

end Papers.arxiv_2501_00357
