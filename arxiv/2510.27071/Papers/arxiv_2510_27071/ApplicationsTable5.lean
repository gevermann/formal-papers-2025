module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.ApplicationsCor36
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 3.3 Table 5 Numerical Improvements and Non-Vacuity Witnesses

This module formalizes the numerical evaluations and strict improvements over prior best known
bounds listed in Table 5 (`limm1111.tex`, lines 1159–1203) of Xu and Li (`arXiv:2510.27071v1`)
for `n ∈ {16, 17, 18, 19}`, `d = 8`, `k = 6`, and `q ∈ {2, 3, 4}` (`ZMod 2`, `ZMod 3`,
`GaloisField 2 2`), together with non-vacuity witnesses for Theorem 3.2 across all parameter
branches.
-/

public section

namespace Papers.arxiv_2510_27071

private lemma fintypeCard_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    let _ : Fintype (ZMod p) := Fintype.ofFinite (ZMod p)
    Fintype.card (ZMod p) = p := by
  dsimp only
  exact @ZMod.card p (Fintype.ofFinite (ZMod p))

private lemma fintypeCard_gf22 :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    Fintype.card (GaloisField 2 2) = 4 := by
  dsimp only
  rw [← @Nat.card_eq_fintype_card (GaloisField 2 2) (Fintype.ofFinite (GaloisField 2 2)),
    GaloisField.card 2 2 (by decide)]
  norm_num

/-! ### 1. Table 5 Bounds for `(16, 8, 6)` -/

/-- Table 5 entry for $\overline{A}_2(16, 8, 6)$ (`limm1111.tex`, line 1172). -/
theorem table5_16_8_6_q2 :
    1074024641 < 1074029925 ∧ 1074029925 ≤ maxLMRDCodeCard (ZMod 2) 16 8 6 := by
  have h := maxLMRDCodeCard_16_8_6_ge (ZMod 2)
  dsimp only at h
  rw [fintypeCard_zmod 2] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_3(16, 8, 6)$ (`limm1111.tex`, line 1174). -/
theorem table5_16_8_6_q3 :
    205891524417339 < 205891525289719 ∧
      205891525289719 ≤ maxLMRDCodeCard (ZMod 3) 16 8 6 := by
  have h := maxLMRDCodeCard_16_8_6_ge (ZMod 3)
  dsimp only at h
  rw [fintypeCard_zmod 3] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_4(16, 8, 6)$ (`limm1111.tex`, line 1176). -/
theorem table5_16_8_6_q4 :
    1152921573596861952 < 1152921573619470865 ∧
      1152921573619470865 ≤ maxLMRDCodeCard (GaloisField 2 2) 16 8 6 := by
  have h := maxLMRDCodeCard_16_8_6_ge (GaloisField 2 2)
  dsimp only at h
  rw [fintypeCard_gf22] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-! ### 2. Table 5 Bounds for `(17, 8, 6)` -/

/-- Table 5 entry for $\overline{A}_2(17, 8, 6)$ (`limm1111.tex`, line 1179). -/
theorem table5_17_8_6_q2 :
    8592201220 < 8592270993 ∧ 8592270993 ≤ maxLMRDCodeCard (ZMod 2) 17 8 6 := by
  have h := maxLMRDCodeCard_17_8_6_ge (ZMod 2)
  dsimp only at h
  rw [fintypeCard_zmod 2] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_3(17, 8, 6)$ (`limm1111.tex`, line 1181). -/
theorem table5_17_8_6_q3 :
    5559071026909483 < 5559071196518677 ∧
      5559071196518677 ≤ maxLMRDCodeCard (ZMod 3) 17 8 6 := by
  have h := maxLMRDCodeCard_17_8_6_ge (ZMod 3)
  dsimp only at h
  rw [fintypeCard_zmod 3] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_4(17, 8, 6)$ (`limm1111.tex`, line 1183). -/
theorem table5_17_8_6_q4 :
    73786980692884721729 < 73786980712498602241 ∧
      73786980712498602241 ≤ maxLMRDCodeCard (GaloisField 2 2) 17 8 6 := by
  have h := maxLMRDCodeCard_17_8_6_ge (GaloisField 2 2)
  dsimp only at h
  rw [fintypeCard_gf22] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-! ### 3. Table 5 Bounds for `(18, 8, 6)` -/

/-- Table 5 entry for $\overline{A}_2(18, 8, 6)$ (`limm1111.tex`, line 1187). -/
theorem table5_18_8_6_q2 :
    68737628866 < 68738312933 ∧ 68738312933 ≤ maxLMRDCodeCard (ZMod 2) 18 8 6 := by
  have h := maxLMRDCodeCard_18_8_6_ge (ZMod 2)
  dsimp only at h
  rw [fintypeCard_zmod 2] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_3(18, 8, 6)$ (`limm1111.tex`, line 1189). -/
theorem table5_18_8_6_q3 :
    150094917726595498 < 150094922568097420 ∧
      150094922568097420 ≤ maxLMRDCodeCard (ZMod 3) 18 8 6 := by
  have h := maxLMRDCodeCard_18_8_6_ge (ZMod 3)
  dsimp only at h
  rw [fintypeCard_zmod 3] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_4(18, 8, 6)$ (`limm1111.tex`, line 1191). -/
theorem table5_18_8_6_q4 :
    4722366764344622977361 < 4722366765651669963281 ∧
      4722366765651669963281 ≤ maxLMRDCodeCard (GaloisField 2 2) 18 8 6 := by
  have h := maxLMRDCodeCard_18_8_6_ge (GaloisField 2 2)
  dsimp only at h
  rw [fintypeCard_gf22] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-! ### 4. Table 5 Bounds for `(19, 8, 6)` -/

/-- Table 5 entry for $\overline{A}_2(19, 8, 6)$ (`limm1111.tex`, line 1194). -/
theorem table5_19_8_6_q2 :
    549901076262 < 549906503441 ∧ 549906503441 ≤ maxLMRDCodeCard (ZMod 2) 19 8 6 := by
  have h := maxLMRDCodeCard_19_8_6_ge (ZMod 2)
  dsimp only at h
  rw [fintypeCard_zmod 2] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_3(19, 8, 6)$ (`limm1111.tex`, line 1196). -/
theorem table5_19_8_6_q3 :
    4052562778621323226 < 4052562909338630152 ∧
      4052562909338630152 ≤ maxLMRDCodeCard (ZMod 3) 19 8 6 := by
  have h := maxLMRDCodeCard_19_8_6_ge (ZMod 3)
  dsimp only at h
  rw [fintypeCard_zmod 3] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-- Table 5 entry for $\overline{A}_4(19, 8, 6)$ (`limm1111.tex`, line 1198). -/
theorem table5_19_8_6_q4 :
    302231472918056072905793 < 302231473001706877649153 ∧
      302231473001706877649153 ≤ maxLMRDCodeCard (GaloisField 2 2) 19 8 6 := by
  have h := maxLMRDCodeCard_19_8_6_ge (GaloisField 2 2)
  dsimp only at h
  rw [fintypeCard_gf22] at h
  norm_num at h
  exact ⟨by norm_num, h⟩

/-! ### 5. Non-Vacuity Witnesses for Theorem 3.2 -/

/-- Non-vacuity witness for `maxLMRDCodeCard_ge_of_ge_six` at even $n = 6$, $t = 2$, $q = 2$. -/
theorem nonvacuity_ge_six_even_n_t2_q2 :
    mainBoundGeSix 6 2 2 ≤ maxLMRDCodeCard (ZMod 2) 18 8 6 := by
  have hcard : let _ : Fintype (ZMod 2) := Fintype.ofFinite (ZMod 2)
      Fintype.card (ZMod 2) = 2 := fintypeCard_zmod 2
  have h := maxLMRDCodeCard_ge_of_ge_six (ZMod 2) (n := 6) (t := 2) le_rfl (by decide) le_rfl
    (by dsimp only; rw [hcard]; decide)
  dsimp only at h; rw [hcard] at h; exact h

/-- Non-vacuity witness for `maxLMRDCodeCard_ge_of_ge_six` at odd $n = 7$, $t = 2$, $q = 4$. -/
theorem nonvacuity_ge_six_odd_n_t2_q4 :
    mainBoundGeSix 7 2 4 ≤ maxLMRDCodeCard (GaloisField 2 2) 20 8 6 := by
  have hcard : let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
      Fintype.card (GaloisField 2 2) = 4 := fintypeCard_gf22
  have h := maxLMRDCodeCard_ge_of_ge_six (GaloisField 2 2) (n := 7) (t := 2) (by decide)
    (by decide) le_rfl (by dsimp only; rw [hcard]; decide)
  dsimp only at h; rw [hcard] at h; exact h

/-- Non-vacuity witness for `maxLMRDCodeCard_ge_of_ge_six` at $n = 6$, even $t = 4 \ne 2$,
and $q = 2$. -/
theorem nonvacuity_ge_six_t4_q2 :
    mainBoundGeSix 6 4 2 ≤ maxLMRDCodeCard (ZMod 2) 36 16 12 := by
  have hcard : let _ : Fintype (ZMod 2) := Fintype.ofFinite (ZMod 2)
      Fintype.card (ZMod 2) = 2 := fintypeCard_zmod 2
  have h := maxLMRDCodeCard_ge_of_ge_six (ZMod 2) (n := 6) (t := 4) le_rfl (by decide)
    (by decide) (by dsimp only; rw [hcard]; decide)
  dsimp only at h; rw [hcard] at h; exact h

/-- Non-vacuity witness for `maxLMRDCodeCard_ge_of_eq_five` at $t = 4 \ne 2$, $q = 2 < 4$. -/
theorem nonvacuity_eq_five_t4_q2 :
    mainBoundEqFive 4 2 ≤ maxLMRDCodeCard (ZMod 2) 32 16 12 := by
  have hcard : let _ : Fintype (ZMod 2) := Fintype.ofFinite (ZMod 2)
      Fintype.card (ZMod 2) = 2 := fintypeCard_zmod 2
  have h := maxLMRDCodeCard_ge_of_eq_five (ZMod 2) (t := 4) (by decide) (by decide)
    (by dsimp only; rw [hcard]; decide)
  dsimp only at h; rw [hcard] at h; exact h

/-- Non-vacuity witness for `maxLMRDCodeCard_ge_of_eq_five` at $t = 4 \ne 2$, $q = 4 \ge 4$. -/
theorem nonvacuity_eq_five_t4_q4 :
    mainBoundEqFive 4 4 ≤ maxLMRDCodeCard (GaloisField 2 2) 32 16 12 := by
  have hcard : let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
      Fintype.card (GaloisField 2 2) = 4 := fintypeCard_gf22
  have h := maxLMRDCodeCard_ge_of_eq_five (GaloisField 2 2) (t := 4) (by decide) (by decide)
    (by dsimp only; rw [hcard]; decide)
  dsimp only at h; rw [hcard] at h; exact h

end Papers.arxiv_2510_27071
