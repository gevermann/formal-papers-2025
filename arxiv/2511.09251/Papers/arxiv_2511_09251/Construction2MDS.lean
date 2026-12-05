module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.Construction2

/-!
# MDS Property of Generic Construction 2

This module formalizes the MDS property of the $(k + r, k, m s^{(k+r)/(s+1)})$ array code
$\mathcal{C}_2$ constructed in Generic Construction 2 of Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
Sub-packetization"* (`arXiv:2511.09251v1`), proving every intermediate set construction,
cardinality identity, and induction step under standard Lean axioms:

1. **Primary base-code columns and active block-column sets**:
   `code2PrimaryCol`, `code2TargetCol`, `code2ActiveCols` ($\hat{\mathcal{J}}^{(a)}$),
   `code2ColSet` ($\hat{\mathcal{U}}^{(a)}$), and `code2ColFiber` ($\hat{\mathcal{J}}^{(a)}(j)$),
   together with fiberwise partition and full-grid union identities, plus exact equivalence with
   the nonzero block-column membership definitions on $\mathbf{H}''^{(a)}$ and
   $\{\mathbf{L}_j, \mathbf{L}_j\mathbf{\Psi}_1, \mathbf{L}_j\mathbf{\Psi}_2,
   \mathbf{L}_j\mathbf{\Psi}_3, \mathbf{L}_j\mathbf{\Psi}_4\}$.
2. **Minimum cardinality $\min_a \lvert \hat{\mathcal{U}}^{(a)} \rvert = r$**:
   groupwise cardinality decomposition of `code2ColSet`, universal lower bound
   `r_le_code2ColSet_card`, attainment `exists_code2ColSet_card_eq_r` and
   `inf_code2ColSet_card_eq_r`, and digit-replacement cardinality comparison lemmas for both
   strictly shrinking off-primary replacements and cardinality-preserving partner replacements.
3. **Strong induction on $\lvert \hat{\mathcal{U}}^{(a)} \rvert$ and Theorem 7**:
   `code2_eq_zero_on_activeCols`, `code2_eq_zero_of_rowBlockCol_ne_zero`,
   `code2_isMDSArrayCode_of_bound`, `code2_isMDSArrayCode`, and `code2_isMDSArrayCode_even`.

## Main declarations

- `code2PrimaryCol`, `code2PrimaryCol_def`, `code2PrimaryCol_injective`: primary base-code column
  index $j'_h \in \{0, \dots, 2sg - 1\}$ of node `cols h` in block row `a`.
- `code2TargetCol`, `code2ActiveCols`, `code2ColSet`, `code2ColFiber`,
  `code2ActiveCols_eq_biUnion_code2ColFiber`, `pairwiseDisjoint_code2ColFiber`,
  `biUnion_code2ActiveCols_eq_univ`.
- `code2BaseCol`, `code2RowBlockCol`, `inCode2BaseColSet`,
  `mem_code2ActiveCols_iff_rowBlockCol_ne_zero`, `mem_code2ColFiber_iff_rowBlockCol`,
  `mem_code2ColSet_iff_exists_rowBlockCol`.
- `r_le_code2ColSet_card`, `exists_code2ColSet_card_eq_r`, `inf_code2ColSet_card_eq_r`.
- `code2_eq_zero_on_activeCols`, `code2_eq_zero_of_rowBlockCol_ne_zero`,
  `code2_isMDSArrayCode_of_bound`, `code2_isMDSArrayCode`, `code2_isMDSArrayCode_even`.

## Source correspondence

- Compiled TeX source:
  - Section IV-A (Theorem 7, lines 714–720): `code2_isMDSArrayCode`,
    `code2_isMDSArrayCode_even`.
  - Appendix D (`\label{appendix:proof-MDS-2}`, `\eqref{eqn:H'x = 0_appendix}`,
    `\eqref{eqn:H''x = 0_appendix}`, `\eqref{eqn:H''ax=0}`,
    `\eqref{eqn:append-proof-MDS2-W2-1}`, `\eqref{eqn:append-proof-MDS2-W2-2}`, lines 1108–1231):
    `code2PrimaryCol`, `code2ActiveCols`, `code2ColSet`, `code2ColFiber`,
    `exists_code2ColSet_card_eq_r`, `inf_code2ColSet_card_eq_r`, `code2_eq_zero_on_activeCols`,
    `code2_eq_zero_of_rowBlockCol_ne_zero`.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Primary Base-Code Columns and Active Block-Column Sets -/

section ColSets

/-- Lower-half base-code column bound `2 * v * s + w < 2 * s * g` for `v < g` and `w < s`. -/
theorem code2_lower_lt {k r s v w : ℕ} (hv : v < code2GroupCount k r s) (hw : w < s) :
    2 * v * s + w < 2 * s * code2GroupCount k r s := by
  have h1 := Nat.mul_le_mul_right (2 * s) hv; nlinarith

/-- Upper-half base-code column bound `2 * v * s + s + w < 2 * s * g` for `v < g` and `w < s`. -/
theorem code2_upper_lt {k r s v w : ℕ} (hv : v < code2GroupCount k r s) (hw : w < s) :
    2 * v * s + s + w < 2 * s * code2GroupCount k r s := by
  have h1 := Nat.mul_le_mul_right (2 * s) hv; nlinarith

private lemma div_mod_two_mul_s_lower {s v w : ℕ} (hw : w < s) :
    (2 * v * s + w) / (2 * s) = v ∧ (2 * v * s + w) % (2 * s) = w := by
  have hrew : 2 * v * s + w = w + 2 * s * v := by ring
  rw [hrew]
  exact ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩

private lemma div_mod_two_mul_s_upper {s v w : ℕ} (hw : w < s) :
    (2 * v * s + s + w) / (2 * s) = v ∧ (2 * v * s + s + w) % (2 * s) = s + w := by
  have hrew : 2 * v * s + s + w = (s + w) + 2 * s * v := by ring
  rw [hrew]
  exact ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add],
    by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩

/-- Primary base-code column index `j'_h ∈ Fin (2 * s * g)` associated to column `cols h` in
block row `a`: equals `2 * v_h * s + u_h` when `u_h < s`, and `2 * v_h * s + s + a_{v_h}` when
`u_h = s`. -/
def code2PrimaryCol {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) (h : Fin r) :
    Fin (2 * s * code2GroupCount k r s) :=
  if hu : (cols h).1 % (s + 1) < s then
    ⟨2 * ((cols h).1 / (s + 1)) * s + (cols h).1 % (s + 1),
      code2_lower_lt (div_lt_code2GroupCount hdvd (cols h).2) hu⟩
  else
    ⟨2 * ((cols h).1 / (s + 1)) * s + s + sDigit s a.1 ((cols h).1 / (s + 1)),
      code2_upper_lt (div_lt_code2GroupCount hdvd (cols h).2) (sDigit_lt hs)⟩

/-- Defining formula for `code2PrimaryCol`. -/
theorem code2PrimaryCol_def {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) (h : Fin r) :
    code2PrimaryCol hs hdvd cols a h =
      if hu : (cols h).1 % (s + 1) < s then
        ⟨2 * ((cols h).1 / (s + 1)) * s + (cols h).1 % (s + 1),
          code2_lower_lt (div_lt_code2GroupCount hdvd (cols h).2) hu⟩
      else
        ⟨2 * ((cols h).1 / (s + 1)) * s + s + sDigit s a.1 ((cols h).1 / (s + 1)),
          code2_upper_lt (div_lt_code2GroupCount hdvd (cols h).2) (sDigit_lt hs)⟩ := by rfl

/-- Underlying natural number of `code2PrimaryCol` when `(cols h).1 % (s + 1) < s`. -/
theorem code2PrimaryCol_val_of_lt {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) {h : Fin r}
    (hu : (cols h).1 % (s + 1) < s) :
    (code2PrimaryCol hs hdvd cols a h).1 =
      2 * ((cols h).1 / (s + 1)) * s + (cols h).1 % (s + 1) := by
  rw [code2PrimaryCol_def, dite_eq_left hu]

/-- Underlying natural number of `code2PrimaryCol` when `¬ (cols h).1 % (s + 1) < s`. -/
theorem code2PrimaryCol_val_of_not_lt {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) {h : Fin r}
    (hu : ¬ (cols h).1 % (s + 1) < s) :
    (code2PrimaryCol hs hdvd cols a h).1 =
      2 * ((cols h).1 / (s + 1)) * s + s + sDigit s a.1 ((cols h).1 / (s + 1)) := by
  rw [code2PrimaryCol_def, dite_eq_right hu]

/-- When `cols` is strictly monotone, `code2PrimaryCol hs hdvd cols a` is injective for every
`a`. -/
theorem code2PrimaryCol_injective {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols) (a : Fin (code2GridLen k r s)) :
    Function.Injective (code2PrimaryCol hs hdvd cols a) := by
  intro h₁ h₂ heq
  have hval : (code2PrimaryCol hs hdvd cols a h₁).1 = (code2PrimaryCol hs hdvd cols a h₂).1 :=
    congrArg Fin.val heq
  have hd := congrArg (· / (2 * s)) hval
  have hm := congrArg (· % (2 * s)) hval
  have hv_hu : (cols h₁).1 / (s + 1) = (cols h₂).1 / (s + 1) ∧
      (cols h₁).1 % (s + 1) = (cols h₂).1 % (s + 1) := by
    by_cases hu₁ : (cols h₁).1 % (s + 1) < s <;> by_cases hu₂ : (cols h₂).1 % (s + 1) < s
    · rw [code2PrimaryCol_val_of_lt hs hdvd cols a hu₁,
        code2PrimaryCol_val_of_lt hs hdvd cols a hu₂] at hd hm
      rw [(div_mod_two_mul_s_lower hu₁).1, (div_mod_two_mul_s_lower hu₂).1] at hd
      rw [(div_mod_two_mul_s_lower hu₁).2, (div_mod_two_mul_s_lower hu₂).2] at hm
      exact ⟨hd, hm⟩
    · rw [code2PrimaryCol_val_of_lt hs hdvd cols a hu₁,
        code2PrimaryCol_val_of_not_lt hs hdvd cols a hu₂,
        (div_mod_two_mul_s_lower hu₁).2, (div_mod_two_mul_s_upper (sDigit_lt hs)).2] at hm
      omega
    · rw [code2PrimaryCol_val_of_not_lt hs hdvd cols a hu₁,
        code2PrimaryCol_val_of_lt hs hdvd cols a hu₂,
        (div_mod_two_mul_s_upper (sDigit_lt hs)).2, (div_mod_two_mul_s_lower hu₂).2] at hm
      omega
    · rw [code2PrimaryCol_val_of_not_lt hs hdvd cols a hu₁,
        code2PrimaryCol_val_of_not_lt hs hdvd cols a hu₂,
        (div_mod_two_mul_s_upper (sDigit_lt hs)).1,
        (div_mod_two_mul_s_upper (sDigit_lt hs)).1] at hd
      have hm₁ : (cols h₁).1 % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
      have hm₂ : (cols h₂).1 % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
      exact ⟨hd, by omega⟩
  apply hcols.injective; ext
  have hdiv₁ := Nat.div_add_mod (cols h₁).1 (s + 1)
  have hdiv₂ := Nat.div_add_mod (cols h₂).1 (s + 1)
  rw [hv_hu.1, hv_hu.2] at hdiv₁; omega

/-- Base-code column index targeted by block column `p = (h, b)` in block row `a`. -/
def code2TargetCol {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) : Fin (2 * s * code2GroupCount k r s) :=
  if p.2 = a then code2PrimaryCol hs hdvd cols a p.1
  else ⟨2 * ((cols p.1).1 / (s + 1)) * s + sDigit s p.2.1 ((cols p.1).1 / (s + 1)),
    code2_lower_lt (div_lt_code2GroupCount hdvd (cols p.1).2) (sDigit_lt hs)⟩

/-- Defining formula for `code2TargetCol`. -/
theorem code2TargetCol_def {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) :
    code2TargetCol hs hdvd cols a p =
      if p.2 = a then code2PrimaryCol hs hdvd cols a p.1
      else ⟨2 * ((cols p.1).1 / (s + 1)) * s + sDigit s p.2.1 ((cols p.1).1 / (s + 1)),
        code2_lower_lt (div_lt_code2GroupCount hdvd (cols p.1).2) (sDigit_lt hs)⟩ := by rfl

/-- On diagonal chunks `(h, a)`, `code2TargetCol` equals `code2PrimaryCol`. -/
@[simp, grind =]
theorem code2TargetCol_diag {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) (h : Fin r) :
    code2TargetCol hs hdvd cols a (h, a) = code2PrimaryCol hs hdvd cols a h := by
  rw [code2TargetCol_def, ite_eq_left rfl]

/-- On digit-replaced chunks `(h, a(v_h, w))` when `u_h < s` and `a_{v_h} = u_h`,
`code2TargetCol` has value `2 * v_h * s + w`. -/
theorem code2TargetCol_replace {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) {h : Fin r}
    (hu : (cols h).1 % (s + 1) < s)
    (ha : sDigit s a.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1)) (w : Fin s) :
    (code2TargetCol hs hdvd cols a
      (h, finReplaceDigit a ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w)).1 =
      2 * ((cols h).1 / (s + 1)) * s + w.1 := by
  set vFin : Fin (code2GroupCount k r s) :=
    ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
  rw [code2TargetCol_def]; dsimp only
  split_ifs with hba
  · rw [code2PrimaryCol_val_of_lt hs hdvd cols a hu]
    have hd : w.1 = (cols h).1 % (s + 1) :=
      (sDigit_finReplaceDigit_self a vFin w).symm.trans
        ((congrArg (fun n ↦ sDigit s n vFin.1) (congrArg Fin.val hba)).trans ha)
    omega
  · exact congrArg (2 * ((cols h).1 / (s + 1)) * s + ·) (sDigit_finReplaceDigit_self a vFin w)

/-- Set `\hat{\mathcal{J}}^{(a)}` of active block-column indices `(h, b)` in block row `a` of
`H''^{(a)}`. -/
def code2ActiveCols {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    Finset (Fin r × Fin (code2GridLen k r s)) :=
  Finset.univ.image (fun h : Fin r ↦ (h, a)) ∪
    (Finset.univ.filter fun h : Fin r ↦ (cols h).1 % (s + 1) < s ∧
      sDigit s a.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1)).biUnion fun h ↦
        Finset.univ.image fun w : Fin s ↦
          (h, finReplaceDigit a ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w)

/-- Defining formula for `code2ActiveCols`. -/
theorem code2ActiveCols_def {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    code2ActiveCols hdvd cols a =
      Finset.univ.image (fun h : Fin r ↦ (h, a)) ∪
        (Finset.univ.filter fun h : Fin r ↦ (cols h).1 % (s + 1) < s ∧
          sDigit s a.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1)).biUnion fun h ↦
            Finset.univ.image fun w : Fin s ↦
              (h, finReplaceDigit a
                ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w) := by rfl

/-- Membership characterization for `code2ActiveCols`. -/
@[simp, grind =]
theorem mem_code2ActiveCols_iff {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) :
    p ∈ code2ActiveCols hdvd cols a ↔
      p.2 = a ∨ ((cols p.1).1 % (s + 1) < s ∧
        sDigit s a.1 ((cols p.1).1 / (s + 1)) = (cols p.1).1 % (s + 1) ∧
        ∃ w : Fin s, p.2 = finReplaceDigit a
          ⟨(cols p.1).1 / (s + 1), div_lt_code2GroupCount hdvd (cols p.1).2⟩ w) := by
  rcases p with ⟨h, b⟩
  rw [code2ActiveCols_def, Finset.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hdiag | hoff)
    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hdiag
      exact Or.inl (congrArg Prod.snd heq).symm
    · obtain ⟨h', hh', hw⟩ := Finset.mem_biUnion.mp hoff
      obtain ⟨_, hu, ha⟩ := Finset.mem_filter.mp hh'
      obtain ⟨w, _, heq⟩ := Finset.mem_image.mp hw
      cases congrArg Prod.fst heq
      exact Or.inr ⟨hu, ha, w, (congrArg Prod.snd heq).symm⟩
  · rintro (rfl | ⟨hu, ha, w, hb⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hu, ha⟩,
        Finset.mem_image.mpr ⟨w, Finset.mem_univ w, Prod.ext rfl hb.symm⟩⟩)

/-- Set `\hat{\mathcal{U}}^{(a)}` of active base-code column indices in `Fin (2 * s * g)` for
block row `a`. -/
def code2ColSet {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    Finset (Fin (2 * s * code2GroupCount k r s)) :=
  (code2ActiveCols hdvd cols a).image (code2TargetCol hs hdvd cols a)

/-- Defining formula for `code2ColSet`. -/
theorem code2ColSet_def {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    code2ColSet hs hdvd cols a =
      (code2ActiveCols hdvd cols a).image (code2TargetCol hs hdvd cols a) := by rfl

/-- Fiber `\hat{\mathcal{J}}^{(a)}(j)` of active block columns in `H''^{(a)}` targeting
base-code column `j`. -/
def code2ColFiber {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) : Finset (Fin r × Fin (code2GridLen k r s)) :=
  (code2ActiveCols hdvd cols a).filter (fun p ↦ code2TargetCol hs hdvd cols a p = j)

/-- Defining formula for `code2ColFiber`. -/
theorem code2ColFiber_def {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) :
    code2ColFiber hs hdvd cols a j =
      (code2ActiveCols hdvd cols a).filter (fun p ↦ code2TargetCol hs hdvd cols a p = j) := by rfl

/-- Membership characterization for `code2ColFiber`. -/
@[simp, grind =]
theorem mem_code2ColFiber_iff {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) (p : Fin r × Fin (code2GridLen k r s)) :
    p ∈ code2ColFiber hs hdvd cols a j ↔
      p ∈ code2ActiveCols hdvd cols a ∧ code2TargetCol hs hdvd cols a p = j := by
  rw [code2ColFiber_def, Finset.mem_filter]

/-- Every primary base-code column `code2PrimaryCol hs hdvd cols a h` belongs to
`code2ColSet hs hdvd cols a`. -/
theorem code2PrimaryCol_mem_code2ColSet {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) (h : Fin r) :
    code2PrimaryCol hs hdvd cols a h ∈ code2ColSet hs hdvd cols a := by
  rw [code2ColSet_def]
  exact Finset.mem_image.mpr ⟨(h, a), by simp, code2TargetCol_diag hs hdvd cols a h⟩

/-- Explicit arithmetic characterization of `j ∈ code2ColSet hs hdvd cols a`. -/
theorem mem_code2ColSet_iff {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) :
    j ∈ code2ColSet hs hdvd cols a ↔
      (∃ h : Fin r, code2PrimaryCol hs hdvd cols a h = j) ∨
        ∃ (h : Fin r) (w : Fin s), (cols h).1 % (s + 1) < s ∧
          sDigit s a.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1) ∧
          j.1 = 2 * ((cols h).1 / (s + 1)) * s + w.1 := by
  rw [code2ColSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨h, b⟩, hp, htarget⟩
    rw [mem_code2ActiveCols_iff] at hp; dsimp only at hp
    rcases hp with rfl | ⟨hu, ha, w, hb⟩
    · rw [code2TargetCol_diag] at htarget; exact Or.inl ⟨h, htarget⟩
    · rw [hb] at htarget
      exact Or.inr ⟨h, w, hu, ha,
        (congrArg Fin.val htarget).symm.trans (code2TargetCol_replace hs hdvd cols a hu ha w)⟩
  · rintro (⟨h, rfl⟩ | ⟨h, w, hu, ha, hj⟩)
    · exact ⟨(h, a), by simp, code2TargetCol_diag hs hdvd cols a h⟩
    · refine ⟨(h, finReplaceDigit a
          ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w),
        (mem_code2ActiveCols_iff hdvd cols a _).mpr (Or.inr ⟨hu, ha, w, rfl⟩),
        Fin.ext ((code2TargetCol_replace hs hdvd cols a hu ha w).trans hj.symm)⟩

/-- The fibers `code2ColFiber hs hdvd cols a j` for `j ∈ code2ColSet hs hdvd cols a` are pairwise
disjoint. -/
theorem pairwiseDisjoint_code2ColFiber {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    (code2ColSet hs hdvd cols a : Set (Fin (2 * s * code2GroupCount k r s))).PairwiseDisjoint
      (code2ColFiber hs hdvd cols a) := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _; rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne (((mem_code2ColFiber_iff hs hdvd cols a j₁ p).mp hp₁).2.symm.trans
    ((mem_code2ColFiber_iff hs hdvd cols a j₂ p).mp hp₂).2)

/-- Partition identity `\hat{\mathcal{J}}^{(a)} = \bigsqcup_{j ∈ \hat{\mathcal{U}}^{(a)}}
\hat{\mathcal{J}}^{(a)}(j)`. -/
theorem code2ActiveCols_eq_biUnion_code2ColFiber {k r s : ℕ} (hs : 1 ≤ s)
    (hdvd : (s + 1) ∣ k + r) (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    (code2ColSet hs hdvd cols a).biUnion (code2ColFiber hs hdvd cols a) =
      code2ActiveCols hdvd cols a := by
  ext p; simp only [Finset.mem_biUnion, mem_code2ColFiber_iff, code2ColSet_def, Finset.mem_image]
  exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
    fun hp ↦ ⟨code2TargetCol hs hdvd cols a p, ⟨p, hp, rfl⟩, hp, rfl⟩⟩

/-- Union identity `\bigcup_a \hat{\mathcal{J}}^{(a)} = Finset.univ`. -/
theorem biUnion_code2ActiveCols_eq_univ {k r s : ℕ} (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) :
    Finset.univ.biUnion (fun a : Fin (code2GridLen k r s) ↦ code2ActiveCols hdvd cols a) =
      Finset.univ := by
  ext ⟨h, b⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨b, (mem_code2ActiveCols_iff hdvd cols b (h, b)).mpr (Or.inl rfl)⟩

/-- Base-code block column `L_j = [A_{0, j}, ..., A_{r - 1, j}]^T` for `j : Fin (2 * s * g)`. -/
def code2BaseCol {F : Type*} {K k r s m : ℕ} (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (j : Fin (2 * s * code2GroupCount k r s)) (i : Fin r) : Matrix (Fin m) (Fin m) F :=
  A i (Fin.castLE hbound j)

/-- Defining formula for `code2BaseCol`. -/
theorem code2BaseCol_def {F : Type*} {K k r s m : ℕ}
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (j : Fin (2 * s * code2GroupCount k r s)) :
    code2BaseCol hbound A j = fun i ↦ A i (Fin.castLE hbound j) := by rfl

/-- Entrywise evaluation of `code2BaseCol`. -/
@[simp, grind =]
theorem code2BaseCol_apply {F : Type*} {K k r s m : ℕ}
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (j : Fin (2 * s * code2GroupCount k r s)) (i : Fin r) :
    code2BaseCol hbound A j i = A i (Fin.castLE hbound j) := by rfl

/-- Block column `p = (h, b)` of the `a`-th permuted block-row submatrix `H''^{(a)}`. -/
def code2RowBlockCol {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) (i : Fin r) : Matrix (Fin m) (Fin m) F :=
  code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2

/-- Defining formula for `code2RowBlockCol`. -/
theorem code2RowBlockCol_def {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) :
    code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p =
      fun i ↦ code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2 := by rfl

/-- Entrywise evaluation of `code2RowBlockCol`. -/
@[simp, grind =]
theorem code2RowBlockCol_apply {F : Type*} [Field F] (K k r s m : ℕ)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) (i : Fin r) :
    code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p i =
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) a p.2 := by rfl

/-- Membership of a block column `C` in `{L_j, L_j Ψ₁, L_j Ψ₂, L_j Ψ₃, L_j Ψ₄}`. -/
def inCode2BaseColSet {F : Type*} [Semiring F] {K k r s m : ℕ}
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (j : Fin (2 * s * code2GroupCount k r s)) (C : Fin r → Matrix (Fin m) (Fin m) F) : Prop :=
  C = code2BaseCol hbound A j ∨ C = (fun i ↦ code2BaseCol hbound A j i * Ψ₁) ∨
    C = (fun i ↦ code2BaseCol hbound A j i * Ψ₂) ∨ C = (fun i ↦ code2BaseCol hbound A j i * Ψ₃) ∨
    C = (fun i ↦ code2BaseCol hbound A j i * Ψ₄)

/-- Defining disjunction for `inCode2BaseColSet`. -/
theorem inCode2BaseColSet_def {F : Type*} [Semiring F] {K k r s m : ℕ}
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (j : Fin (2 * s * code2GroupCount k r s)) (C : Fin r → Matrix (Fin m) (Fin m) F) :
    inCode2BaseColSet hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ j C ↔
      C = code2BaseCol hbound A j ∨ C = (fun i ↦ code2BaseCol hbound A j i * Ψ₁) ∨
        C = (fun i ↦ code2BaseCol hbound A j i * Ψ₂) ∨
        C = (fun i ↦ code2BaseCol hbound A j i * Ψ₃) ∨
        C = (fun i ↦ code2BaseCol hbound A j i * Ψ₄) := by rfl

private lemma baseCol_mul_ne_zero {F : Type*} [Field F] {K r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (j : Fin (K + r)) {M : Matrix (Fin m) (Fin m) F} (hM : M.rank = m) :
    (fun i : Fin r ↦ A i j * M) ≠ 0 := by
  classical
  intro hzero
  let v : Fin m → F := Pi.single ⟨0, hm⟩ (1 : F)
  have hv0 : v ≠ 0 := fun hv ↦ one_ne_zero (α := F) (by simpa [v] using congrFun hv ⟨0, hm⟩)
  have hMv : M *ᵥ v ≠ 0 := fun h0 ↦ hv0 (mulVec_eq_zero_of_rank_eq (by simpa using hM) h0)
  let c : Fin (K + r) → Fin m → F := Function.update 0 j (M *ᵥ v)
  have hc : c ∈ TauCeti.arrayCheckedBy (blockMatrix A) := by
    rw [mem_arrayCheckedBy_blockMatrix_iff]; intro i
    rw [Finset.sum_eq_single j (fun q _ hqj ↦ by simp [c, hqj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    have hij : A i j * M = 0 := congrFun hzero i
    simp [c, Matrix.mulVec_mulVec, hij]
  have hcard : ({j} : Set (Fin (K + r))).ncard ≤ Fintype.card (Fin (K + r)) - K := by simp [hr]
  have hc0 : c = 0 := hA.eq_zero_of_forall_notMem_eq_zero hcard hc fun q hq ↦ by
    simp [c, show q ≠ j from fun h ↦ hq (Set.mem_singleton_iff.mpr h)]
  exact hMv (by simpa [c] using congrFun hc0 j)

private lemma baseCol_mul_inj {F : Type*} [Field F] {K r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {j₁ j₂ : Fin (K + r)} {M₁ M₂ : Matrix (Fin m) (Fin m) F}
    (hM₁ : M₁.rank = m) (heq : ∀ i : Fin r, A i j₁ * M₁ = A i j₂ * M₂) : j₁ = j₂ := by
  classical
  by_contra hne
  let v : Fin m → F := Pi.single ⟨0, hm⟩ (1 : F)
  have hv0 : v ≠ 0 := fun hv ↦ one_ne_zero (α := F) (by simpa [v] using congrFun hv ⟨0, hm⟩)
  have hMv : M₁ *ᵥ v ≠ 0 := fun h0 ↦ hv0 (mulVec_eq_zero_of_rank_eq (by simpa using hM₁) h0)
  let c : Fin (K + r) → Fin m → F :=
    Function.update (Function.update 0 j₂ (-(M₂ *ᵥ v))) j₁ (M₁ *ᵥ v)
  have hcj₁ : c j₁ = M₁ *ᵥ v := Function.update_self j₁ _ _
  have hcj₂ : c j₂ = -(M₂ *ᵥ v) := by simp [c, Function.update_of_ne (Ne.symm hne)]
  have hc_other : ∀ q : Fin (K + r), q ≠ j₁ → q ≠ j₂ → c q = 0 := fun q h1 h2 ↦ by
    simp [c, Function.update_of_ne h1, Function.update_of_ne h2]
  have hc : c ∈ TauCeti.arrayCheckedBy (blockMatrix A) := by
    rw [mem_arrayCheckedBy_blockMatrix_iff]; intro i
    have hsub : ∀ q ∈ (Finset.univ : Finset (Fin (K + r))), q ∉ ({j₁, j₂} : Finset _) →
        A i q *ᵥ c q = 0 := fun q _ hq ↦ by
      rw [hc_other q (fun h ↦ hq (by simp [h])) (fun h ↦ hq (by simp [h])), Matrix.mulVec_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub, Finset.sum_pair hne, hcj₁, hcj₂,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq i, add_neg_cancel]
  have hcard : ({j₁, j₂} : Set (Fin (K + r))).ncard ≤ Fintype.card (Fin (K + r)) - K := by
    have hle2 : ({j₁, j₂} : Set (Fin (K + r))).ncard ≤ 2 :=
      (Set.ncard_insert_le j₁ {j₂}).trans (by simp)
    have hsub_r : Fintype.card (Fin (K + r)) - K = r := by simp
    omega
  have hc0 : c = 0 := hA.eq_zero_of_forall_notMem_eq_zero hcard hc fun q hq ↦
    hc_other q (fun h ↦ hq (by simp [h])) (fun h ↦ hq (by simp [h]))
  exact hMv (hcj₁ ▸ congrFun hc0 j₁)

private lemma code2RowBlockCol_eq_zero_of_notMem {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (a : Fin (code2GridLen k r s)) {p : Fin r × Fin (code2GridLen k r s)}
    (hp : p ∉ code2ActiveCols hdvd cols a) :
    code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p = 0 := by
  rw [mem_code2ActiveCols_iff, not_or] at hp
  rcases hp with ⟨hba, hrest⟩
  ext i r₁ r₂; rw [code2RowBlockCol_apply]
  by_cases hu : (cols p.1).1 % (s + 1) < s
  · by_cases ha : sDigit s a.1 ((cols p.1).1 / (s + 1)) = (cols p.1).1 % (s + 1)
    · rw [code2BlockEntry_eq_zero_of_not_replace hs hdvd A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1)
        (fun w hw ↦ hrest ⟨hu, ha, w, hw⟩)]; rfl
    · rw [code2BlockEntry_eq_zero_of_ne_diag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) ha hba]; rfl
  · rw [code2BlockEntry_last_offDiag A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p.1) hu hba]; rfl

private lemma code2RowBlockCol_in_family_of_mem {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    {p : Fin r × Fin (code2GridLen k r s)} (hp : p ∈ code2ActiveCols hdvd cols a) :
    inCode2BaseColSet hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ (code2TargetCol hs hdvd cols a p)
      (code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p) := by
  rw [inCode2BaseColSet_def]
  rcases p with ⟨h, b⟩
  by_cases hba : b = a
  · rw [hba, code2TargetCol_diag]
    by_cases hu : (cols h).1 % (s + 1) < s
    · have hidx : (⟨2 * ((cols h).1 / (s + 1)) * s + (cols h).1 % (s + 1),
          code2_colIdx_lt_of_lt hdvd hbound (cols h).2 hu⟩ : Fin (K + r)) =
          Fin.castLE hbound (code2PrimaryCol hs hdvd cols a h) :=
        Fin.ext (code2PrimaryCol_val_of_lt hs hdvd cols a hu).symm
      rcases lt_trichotomy (sDigit s a.1 ((cols h).1 / (s + 1))) ((cols h).1 % (s + 1))
        with hlt | heq | hgt
      · refine Or.inr (Or.inl (funext fun i ↦ ?_))
        rw [code2RowBlockCol_apply,
          code2BlockEntry_diag_lt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hu a hlt, hidx]; rfl
      · refine Or.inl (funext fun i ↦ ?_)
        rw [code2RowBlockCol_apply,
          code2BlockEntry_diag_eq hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hu a heq, hidx]; rfl
      · refine Or.inr (Or.inr (Or.inl (funext fun i ↦ ?_)))
        rw [code2RowBlockCol_apply,
          code2BlockEntry_diag_gt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hu a hgt, hidx]; rfl
    · have hmod : (cols h).1 % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
      have hlast : (cols h).1 % (s + 1) = s := by omega
      refine Or.inl (funext fun i ↦ ?_)
      rw [code2RowBlockCol_apply,
        code2BlockEntry_last_diag hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hlast a,
        code2BaseCol_apply]
      congr 1; exact Fin.ext (code2PrimaryCol_val_of_not_lt hs hdvd cols a hu).symm
  · rw [mem_code2ActiveCols_iff] at hp; dsimp only at hp
    rcases hp with rfl | ⟨hu, ha, w, hb⟩
    · exact absurd rfl hba
    · rw [hb] at hba ⊢
      have hwu : w.1 ≠ (cols h).1 % (s + 1) := fun heq ↦ hba (Fin.ext (by
        change replaceDigit s a.1 ((cols h).1 / (s + 1)) w.1 = a.1
        rw [heq, ← ha, replaceDigit_self]))
      have hidx : (⟨2 * ((cols h).1 / (s + 1)) * s + w.1,
          code2_colIdx_lt_of_lt hdvd hbound (cols h).2 w.2⟩ : Fin (K + r)) =
          Fin.castLE hbound (code2TargetCol hs hdvd cols a
            (h, finReplaceDigit a ⟨(cols h).1 / (s + 1),
              div_lt_code2GroupCount hdvd (cols h).2⟩ w)) :=
        Fin.ext (code2TargetCol_replace hs hdvd cols a hu ha w).symm
      rcases lt_or_gt_of_ne hwu with hlt | hgt
      · refine Or.inr (Or.inr (Or.inr (Or.inl (funext fun i ↦ ?_))))
        rw [code2RowBlockCol_apply,
          code2BlockEntry_replace_lt hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hu a ha w hlt, hidx]
        rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr (funext fun i ↦ ?_))))
        rw [code2RowBlockCol_apply,
          code2BlockEntry_replace_gt hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) hu a ha w hgt, hidx]
        rfl

private lemma inCode2BaseColSet_exists_mul {F : Type*} [Field F] {K k r s m : ℕ}
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F) {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    {j : Fin (2 * s * code2GroupCount k r s)} {C : Fin r → Matrix (Fin m) (Fin m) F}
    (hC : inCode2BaseColSet hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ j C) :
    ∃ M : Matrix (Fin m) (Fin m) F, M.rank = m ∧
      ∀ i : Fin r, C i = A i (Fin.castLE hbound j) * M := by
  rcases (inCode2BaseColSet_def hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ j C).mp hC with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp, fun i ↦ by simp⟩
  · exact ⟨Ψ₁, hΨ₁, fun _ ↦ rfl⟩
  · exact ⟨Ψ₂, hΨ₂, fun _ ↦ rfl⟩
  · exact ⟨Ψ₃, hΨ₃, fun _ ↦ rfl⟩
  · exact ⟨Ψ₄, hΨ₄, fun _ ↦ rfl⟩

/-- Nonzero-matrix characterization of `\hat{\mathcal{J}}^{(a)}`: when `1 ≤ m`, the base code `A`
is MDS, and `Ψ₁, ..., Ψ₄` have rank `m`, `p ∈ code2ActiveCols` iff the `p`-th block column of
`H''^{(a)}` is nonzero. -/
theorem mem_code2ActiveCols_iff_rowBlockCol_ne_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (p : Fin r × Fin (code2GridLen k r s)) :
    p ∈ code2ActiveCols hdvd cols a ↔
      code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p ≠ 0 := by
  refine ⟨fun hp hzero ↦ ?_, fun hne ↦ by_contra fun hp ↦
    hne (code2RowBlockCol_eq_zero_of_notMem hs hdvd A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp)⟩
  obtain ⟨M, hM, hCM⟩ := inCode2BaseColSet_exists_mul hbound A hΨ₁ hΨ₂ hΨ₃ hΨ₄
    (code2RowBlockCol_in_family_of_mem hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp)
  exact baseCol_mul_ne_zero (by omega) hm hA
    (Fin.castLE hbound (code2TargetCol hs hdvd cols a p)) hM
    (funext fun i ↦ (hCM i).symm.trans (congrFun hzero i))

/-- Nonzero-matrix characterization of `\hat{\mathcal{J}}^{(a)}(j)`: when `1 ≤ m`, `p` lies in
`code2ColFiber hs hdvd cols a j` iff the `p`-th block column of `H''^{(a)}` is nonzero and belongs
to `{L_j, L_j Ψ₁, L_j Ψ₂, L_j Ψ₃, L_j Ψ₄}`. -/
theorem mem_code2ColFiber_iff_rowBlockCol {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) (p : Fin r × Fin (code2GridLen k r s)) :
    p ∈ code2ColFiber hs hdvd cols a j ↔
      code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p ≠ 0 ∧
        inCode2BaseColSet hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ j
          (code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p) := by
  have hiff := mem_code2ActiveCols_iff_rowBlockCol_ne_zero hs hr hdvd hbound hm hA
    hΨ₁ hΨ₂ hΨ₃ hΨ₄ cols a p
  rw [mem_code2ColFiber_iff]
  refine ⟨fun ⟨hp, htarget⟩ ↦ ⟨hiff.mp hp, htarget ▸
    code2RowBlockCol_in_family_of_mem hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp⟩, ?_⟩
  rintro ⟨hne, hfam_j⟩
  have hp := hiff.mpr hne
  obtain ⟨M₁, hM₁, hCM₁⟩ := inCode2BaseColSet_exists_mul hbound A hΨ₁ hΨ₂ hΨ₃ hΨ₄
    (code2RowBlockCol_in_family_of_mem hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a hp)
  obtain ⟨M₂, _, hCM₂⟩ := inCode2BaseColSet_exists_mul hbound A hΨ₁ hΨ₂ hΨ₃ hΨ₄ hfam_j
  exact ⟨hp, Fin.castLE_injective hbound
    (baseCol_mul_inj (by omega) hm hA hM₁ fun i ↦ (hCM₁ i).symm.trans (hCM₂ i))⟩

/-- Nonzero-matrix characterization of `\hat{\mathcal{U}}^{(a)}`: when `1 ≤ m`, `j` belongs to
`code2ColSet hs hdvd cols a` iff `H''^{(a)}` contains a nonzero block column in
`{L_j, L_j Ψ₁, L_j Ψ₂, L_j Ψ₃, L_j Ψ₄}`. -/
theorem mem_code2ColSet_iff_exists_rowBlockCol {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (j : Fin (2 * s * code2GroupCount k r s)) :
    j ∈ code2ColSet hs hdvd cols a ↔
      ∃ p : Fin r × Fin (code2GridLen k r s),
        code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p ≠ 0 ∧
          inCode2BaseColSet hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ j
            (code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p) := by
  simp_rw [← mem_code2ColFiber_iff_rowBlockCol hs hr hdvd hbound hm hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ cols a j,
    mem_code2ColFiber_iff, code2ColSet_def, Finset.mem_image]

end ColSets

/-! ### 2. Groupwise Cardinality Decomposition and `\min_a |\hat{\mathcal{U}}^{(a)}| = r` -/

section MinCardinality

private lemma cols_val_eq_iff {k r s : ℕ} (cols : Fin r → Fin (k + r)) (h : Fin r) (v u : ℕ)
    (hu : u < s + 1) :
    (cols h).1 = v * (s + 1) + u ↔ (cols h).1 / (s + 1) = v ∧ (cols h).1 % (s + 1) = u := by
  refine ⟨fun heq ↦ ?_, fun ⟨hv, hmod⟩ ↦ ?_⟩
  · have hrew : v * (s + 1) + u = u + (s + 1) * v := by ring
    rw [heq, hrew]
    exact ⟨by rw [Nat.add_mul_div_left _ _ (Nat.succ_pos s), Nat.div_eq_of_lt hu, zero_add],
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]⟩
  · have hdiv := Nat.div_add_mod (cols h).1 (s + 1); rw [hv, hmod] at hdiv; linarith

private lemma mem_code2ColSet_lower_iff {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    {j : Fin (2 * s * code2GroupCount k r s)} (hlow : j.1 % (2 * s) < s) :
    j ∈ code2ColSet hs hdvd cols a ↔
      (∃ h : Fin r, (cols h).1 = (j.1 / (2 * s)) * (s + 1) + j.1 % (2 * s)) ∨
        (∃ h : Fin r, (cols h).1 = (j.1 / (2 * s)) * (s + 1) + sDigit s a.1 (j.1 / (2 * s))) := by
  rw [mem_code2ColSet_iff]
  set v : ℕ := j.1 / (2 * s); set u : ℕ := j.1 % (2 * s)
  constructor
  · rintro (⟨h, hprim⟩ | ⟨h, w, hu_h, ha_h, hj⟩)
    · have hval : (code2PrimaryCol hs hdvd cols a h).1 = j.1 := congrArg Fin.val hprim
      by_cases hu_h : (cols h).1 % (s + 1) < s
      · rw [code2PrimaryCol_val_of_lt hs hdvd cols a hu_h] at hval
        have hd := congrArg (· / (2 * s)) hval; have hm := congrArg (· % (2 * s)) hval
        rw [(div_mod_two_mul_s_lower hu_h).1] at hd; rw [(div_mod_two_mul_s_lower hu_h).2] at hm
        exact Or.inl ⟨h, (cols_val_eq_iff cols h v u (by omega)).mpr ⟨hd, hm⟩⟩
      · rw [code2PrimaryCol_val_of_not_lt hs hdvd cols a hu_h] at hval
        have hm := congrArg (· % (2 * s)) hval
        rw [(div_mod_two_mul_s_upper (sDigit_lt hs)).2] at hm
        change s + sDigit s a.1 ((cols h).1 / (s + 1)) = u at hm; omega
    · have hv : (cols h).1 / (s + 1) = v := by
        simpa [v, (div_mod_two_mul_s_lower w.2).1] using (congrArg (· / (2 * s)) hj).symm
      exact Or.inr ⟨h, (cols_val_eq_iff cols h v (sDigit s a.1 v)
        (lt_trans (sDigit_lt hs) (Nat.lt_succ_self s))).mpr ⟨hv, ha_h.symm.trans (by rw [hv])⟩⟩
  · rintro (⟨h, hh⟩ | ⟨h, hh⟩)
    · obtain ⟨hv, hmod⟩ := (cols_val_eq_iff cols h v u (by omega)).mp hh
      refine Or.inl ⟨h, Fin.ext ?_⟩
      rw [code2PrimaryCol_val_of_lt hs hdvd cols a (by omega), hv, hmod]
      have hdiv := Nat.div_add_mod j.1 (2 * s); dsimp only [v, u]; nlinarith
    · have hdig_lt : sDigit s a.1 v < s := sDigit_lt hs
      obtain ⟨hv, hmod⟩ := (cols_val_eq_iff cols h v (sDigit s a.1 v) (by omega)).mp hh
      refine Or.inr ⟨h, ⟨u, hlow⟩, by omega, by rw [hv, hmod], ?_⟩
      rw [hv]; have hdiv := Nat.div_add_mod j.1 (2 * s); dsimp only [v, u]; nlinarith

private lemma mem_code2ColSet_upper_iff {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    {j : Fin (2 * s * code2GroupCount k r s)} (hup : ¬ j.1 % (2 * s) < s) :
    j ∈ code2ColSet hs hdvd cols a ↔
      (∃ h : Fin r, (cols h).1 = (j.1 / (2 * s)) * (s + 1) + s) ∧
        j.1 % (2 * s) = s + sDigit s a.1 (j.1 / (2 * s)) := by
  rw [mem_code2ColSet_iff]
  set v : ℕ := j.1 / (2 * s); set rem : ℕ := j.1 % (2 * s)
  constructor
  · rintro (⟨h, hprim⟩ | ⟨h, w, _, _, hj⟩)
    · have hval : (code2PrimaryCol hs hdvd cols a h).1 = j.1 := congrArg Fin.val hprim
      by_cases hu_h : (cols h).1 % (s + 1) < s
      · rw [code2PrimaryCol_val_of_lt hs hdvd cols a hu_h] at hval
        have hm := congrArg (· % (2 * s)) hval
        rw [(div_mod_two_mul_s_lower hu_h).2] at hm; omega
      · rw [code2PrimaryCol_val_of_not_lt hs hdvd cols a hu_h] at hval
        have hd := congrArg (· / (2 * s)) hval; have hm := congrArg (· % (2 * s)) hval
        rw [(div_mod_two_mul_s_upper (sDigit_lt hs)).1] at hd
        rw [(div_mod_two_mul_s_upper (sDigit_lt hs)).2] at hm
        have hmod_lt : (cols h).1 % (s + 1) < s + 1 := Nat.mod_lt _ (by omega)
        refine ⟨⟨h, (cols_val_eq_iff cols h v s (Nat.lt_succ_self s)).mpr ⟨hd, by omega⟩⟩, ?_⟩
        dsimp only [rem, v]; rw [← hm, hd]
    · have hm := congrArg (· % (2 * s)) hj
      rw [(div_mod_two_mul_s_lower w.2).2] at hm; have hw := w.2; omega
  · rintro ⟨⟨h, hh⟩, hrem⟩
    obtain ⟨hv, hmod⟩ := (cols_val_eq_iff cols h v s (Nat.lt_succ_self s)).mp hh
    refine Or.inl ⟨h, Fin.ext ?_⟩
    rw [code2PrimaryCol_val_of_not_lt hs hdvd cols a (by omega), hv]
    have hdiv := Nat.div_add_mod j.1 (2 * s); dsimp only [v, rem] at hrem ⊢; nlinarith

private lemma code2ColSet_group_card {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s))
    (v : Fin (code2GroupCount k r s)) :
    ((code2ColSet hs hdvd cols a).filter (fun j ↦ j.1 / (2 * s) = v.1)).card =
      (if ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + sDigit s a.1 v.1 then s
       else (Finset.univ.filter fun u : Fin s ↦
          ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + u.1).card) +
      (if ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + s then 1 else 0) := by
  classical
  set S := (code2ColSet hs hdvd cols a).filter (fun j ↦ j.1 / (2 * s) = v.1)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun j ↦ j.1 % (2 * s) < s)]
  congr 1
  · let embLower : Fin s ↪ Fin (2 * s * code2GroupCount k r s) :=
      ⟨fun u ↦ ⟨2 * v.1 * s + u.1, code2_lower_lt v.2 u.2⟩, fun u₁ u₂ heq ↦ by
        ext; have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩
    set Uv : Finset (Fin s) :=
      Finset.univ.filter fun u : Fin s ↦ ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + u.1
    by_cases hdig : ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + sDigit s a.1 v.1
    · rw [ite_eq_left hdig]
      have heq_set : S.filter (fun j ↦ j.1 % (2 * s) < s) = Finset.univ.map embLower := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hjv⟩, hlow⟩
          refine ⟨⟨j.1 % (2 * s), hlow⟩, Fin.ext ?_⟩
          change 2 * v.1 * s + j.1 % (2 * s) = j.1
          have hdiv := Nat.div_add_mod j.1 (2 * s); rw [hjv] at hdiv; nlinarith
        · rintro ⟨u, rfl⟩
          let j₀ : Fin (2 * s * code2GroupCount k r s) :=
            ⟨2 * v.1 * s + u.1, code2_lower_lt v.2 u.2⟩
          obtain ⟨hjv, hlow⟩ := div_mod_two_mul_s_lower (v := v.1) u.2
          have hlow_lt : j₀.1 % (2 * s) < s := by dsimp only [j₀]; rw [hlow]; exact u.2
          refine ⟨⟨(mem_code2ColSet_lower_iff hs hdvd cols a hlow_lt).mpr ?_, hjv⟩, hlow_lt⟩
          dsimp only [j₀]; rw [hjv]; exact Or.inr hdig
      rw [heq_set, Finset.card_map, Finset.card_fin]
    · rw [ite_eq_right hdig]
      have heq_set : S.filter (fun j ↦ j.1 % (2 * s) < s) = Uv.map embLower := by
        ext j; simp only [S, Uv, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hj_mem, hjv⟩, hlow⟩
          rw [mem_code2ColSet_lower_iff hs hdvd cols a hlow, hjv] at hj_mem
          rcases hj_mem with hh | hh
          · refine ⟨⟨j.1 % (2 * s), hlow⟩, hh, Fin.ext ?_⟩
            change 2 * v.1 * s + j.1 % (2 * s) = j.1
            have hdiv := Nat.div_add_mod j.1 (2 * s); rw [hjv] at hdiv; nlinarith
          · exact absurd hh hdig
        · rintro ⟨u, hu_ex, rfl⟩
          let j₀ : Fin (2 * s * code2GroupCount k r s) :=
            ⟨2 * v.1 * s + u.1, code2_lower_lt v.2 u.2⟩
          obtain ⟨hjv, hlow⟩ := div_mod_two_mul_s_lower (v := v.1) u.2
          have hlow_lt : j₀.1 % (2 * s) < s := by dsimp only [j₀]; rw [hlow]; exact u.2
          refine ⟨⟨(mem_code2ColSet_lower_iff hs hdvd cols a hlow_lt).mpr ?_, hjv⟩, hlow_lt⟩
          dsimp only [j₀]; rw [hjv, hlow]; exact Or.inl hu_ex
      rw [heq_set, Finset.card_map]
  · by_cases hlast : ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + s
    · rw [ite_eq_left hlast]
      let j₀ : Fin (2 * s * code2GroupCount k r s) :=
        ⟨2 * v.1 * s + s + sDigit s a.1 v.1, code2_upper_lt v.2 (sDigit_lt hs)⟩
      have heq_set : S.filter (fun j ↦ ¬ j.1 % (2 * s) < s) = {j₀} := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hj_mem, hjv⟩, hup⟩
          obtain ⟨_, hrem⟩ := (mem_code2ColSet_upper_iff hs hdvd cols a hup).mp hj_mem
          ext; change j.1 = 2 * v.1 * s + s + sDigit s a.1 v.1
          have hdiv := Nat.div_add_mod j.1 (2 * s); rw [hjv] at hrem hdiv; nlinarith
        · rintro rfl
          obtain ⟨hjv, hrem⟩ := div_mod_two_mul_s_upper (v := v.1) (sDigit_lt hs (a := a.1))
          have hup : ¬ j₀.1 % (2 * s) < s := by dsimp only [j₀]; rw [hrem]; omega
          refine ⟨⟨(mem_code2ColSet_upper_iff hs hdvd cols a hup).mpr ?_, hjv⟩, hup⟩
          dsimp only [j₀]; rw [hjv]; exact ⟨hlast, hrem⟩
      rw [heq_set, Finset.card_singleton]
    · rw [ite_eq_right hlast, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hup
      obtain ⟨hj_mem, hjv⟩ := Finset.mem_filter.mp hj
      obtain ⟨hlast', _⟩ := (mem_code2ColSet_upper_iff hs hdvd cols a hup).mp hj_mem
      rw [hjv] at hlast'; exact hlast hlast'

private lemma code2ColSet_card_eq_sum {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) :
    (code2ColSet hs hdvd cols a).card =
      ∑ v : Fin (code2GroupCount k r s),
        ((code2ColSet hs hdvd cols a).filter (fun j ↦ j.1 / (2 * s) = v.1)).card := by
  have hs2 : 0 < 2 * s := by omega
  let f : Fin (2 * s * code2GroupCount k r s) → Fin (code2GroupCount k r s) :=
    fun j ↦ ⟨j.1 / (2 * s), (Nat.div_lt_iff_lt_mul hs2).mpr
      (j.2.trans_eq (mul_comm (2 * s) (code2GroupCount k r s)))⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun j _ ↦ Finset.mem_univ (f j))]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
  ext j; simp [f, Fin.ext_iff]

/-- Every block row `a` satisfies `r ≤ |\hat{\mathcal{U}}^{(a)}|` when `StrictMono cols`. -/
theorem r_le_code2ColSet_card {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols) (a : Fin (code2GridLen k r s)) :
    r ≤ (code2ColSet hs hdvd cols a).card := by
  have hsub : Finset.univ.image (code2PrimaryCol hs hdvd cols a) ⊆
      code2ColSet hs hdvd cols a := by
    intro j hj; obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hj
    exact code2PrimaryCol_mem_code2ColSet hs hdvd cols a h
  exact (Finset.card_fin r).symm.trans_le
    ((Finset.card_image_of_injective _ (code2PrimaryCol_injective hs hdvd hcols a)).symm.trans_le
      (Finset.card_le_card hsub))

private lemma exists_fin_of_sDigits {s t : ℕ} (hs : 1 ≤ s) (d : Fin t → Fin s) :
    ∃ a : Fin (s ^ t), ∀ v : Fin t, sDigit s a.1 v.1 = (d v).1 := by
  induction t with
  | zero => exact ⟨⟨0, by simp⟩, fun v ↦ Fin.elim0 v⟩
  | succ t ih =>
    obtain ⟨a', ha'⟩ := ih (fun i ↦ d i.succ)
    have hlt : (d 0).1 + s * a'.1 < s ^ (t + 1) := by
      have := Nat.mul_le_mul_right s a'.2; have := pow_succ s t; have := (d 0).2; nlinarith
    refine ⟨⟨(d 0).1 + s * a'.1, hlt⟩, fun v ↦ Fin.cases ?_ (fun i ↦ ?_) v⟩
    · simp [sDigit_def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0).2]
    · change ((d 0).1 + s * a'.1) / s ^ (i.1 + 1) % s = (d i.succ).1
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt (d 0).2, zero_add]
      exact ha' i

/-- Attainment of the minimum cardinality: when `StrictMono cols`, there exists a block row `a`
with `|\hat{\mathcal{U}}^{(a)}| = r`. -/
theorem exists_code2ColSet_card_eq_r {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols) :
    ∃ a : Fin (code2GridLen k r s), (code2ColSet hs hdvd cols a).card = r := by
  classical
  let U : Fin (code2GroupCount k r s) → Finset (Fin s) := fun v ↦
    Finset.univ.filter fun u : Fin s ↦ ∃ h : Fin r, (cols h).1 = v.1 * (s + 1) + u.1
  let d : Fin (code2GroupCount k r s) → Fin s := fun v ↦
    if hU : U v = Finset.univ then ⟨0, hs⟩
    else (Finset.sdiff_nonempty.mpr fun hsub ↦
      hU (Finset.Subset.antisymm (Finset.subset_univ _) hsub)).choose
  obtain ⟨a, ha⟩ := exists_fin_of_sDigits hs d
  refine ⟨a, ?_⟩
  have heq : code2ColSet hs hdvd cols a = Finset.univ.image (code2PrimaryCol hs hdvd cols a) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun ⟨h, hh⟩ ↦ hh ▸ code2PrimaryCol_mem_code2ColSet hs hdvd cols a h⟩
    rcases (mem_code2ColSet_iff hs hdvd cols a j).mp hj with ⟨h, rfl⟩ | ⟨h, w, hu_h, ha_h, hj_val⟩
    · exact ⟨h, rfl⟩
    · set v : Fin (code2GroupCount k r s) :=
        ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
      by_cases hU : U v = Finset.univ
      · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hU ▸ Finset.mem_univ w)).2
        obtain ⟨hv_p, hmod_p⟩ := (cols_val_eq_iff cols p v.1 w.1
          (lt_trans w.2 (Nat.lt_succ_self s))).mp hp
        refine ⟨p, Fin.ext ?_⟩
        rw [code2PrimaryCol_val_of_lt hs hdvd cols a (hmod_p ▸ w.2), hv_p, hmod_p, hj_val]
      · have hne : (Finset.univ \ U v).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
          hU (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
        have hdv : d v = hne.choose := dite_eq_right hU
        have hnotMem : d v ∉ U v := hdv ▸ (Finset.mem_sdiff.mp hne.choose_spec).2
        refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩) hnotMem
        rw [← ha v, ha_h]
        exact (cols_val_eq_iff cols h v.1 ((cols h).1 % (s + 1))
          (lt_trans hu_h (Nat.lt_succ_self s))).mpr ⟨rfl, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (code2PrimaryCol_injective hs hdvd hcols a),
    Finset.card_fin]

/-- Exact minimum cardinality identity `\min_a |\hat{\mathcal{U}}^{(a)}| = r`. -/
theorem inf_code2ColSet_card_eq_r {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols) :
    Finset.univ.inf' ⟨⟨0, code2GridLen_pos k r hs⟩, Finset.mem_univ _⟩
      (fun a ↦ (code2ColSet hs hdvd cols a).card) = r := by
  obtain ⟨a₀, ha₀⟩ := exists_code2ColSet_card_eq_r hs hdvd hcols
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ a₀)).trans_eq ha₀)
    (Finset.le_inf' _ _ fun a _ ↦ r_le_code2ColSet_card hs hdvd hcols a)

private lemma code2ColSet_card_replace_lt {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) {h : Fin r}
    (ha : sDigit s a.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1))
    {α : Fin s} (hα : ∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / (s + 1)) * (s + 1) + α.1) :
    (code2ColSet hs hdvd cols
      (finReplaceDigit a ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ α)).card <
      (code2ColSet hs hdvd cols a).card := by
  classical
  set v₀ : Fin (code2GroupCount k r s) :=
    ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
  set a' := finReplaceDigit a v₀ α
  have hex_a : ∃ p : Fin r, (cols p).1 = v₀.1 * (s + 1) + sDigit s a.1 v₀.1 :=
    ⟨h, (cols_val_eq_iff cols h v₀.1 (sDigit s a.1 v₀.1)
      (lt_trans (sDigit_lt hs) (Nat.lt_succ_self s))).mpr ⟨rfl, ha.symm⟩⟩
  rw [code2ColSet_card_eq_sum hs hdvd cols a', code2ColSet_card_eq_sum hs hdvd cols a]
  refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  · by_cases hv : v = v₀
    · subst hv
      rw [code2ColSet_group_card hs hdvd cols a' v₀, code2ColSet_group_card hs hdvd cols a v₀,
        ite_eq_left hex_a]
      have hle : (Finset.univ.filter fun u : Fin s ↦
          ∃ p : Fin r, (cols p).1 = v₀.1 * (s + 1) + u.1).card ≤ s :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)
      split_ifs <;> omega
    · rw [code2ColSet_group_card hs hdvd cols a' v, code2ColSet_group_card hs hdvd cols a v,
        sDigit_finReplaceDigit_ne a v₀ (Fin.val_ne_of_ne hv) α]
  · rw [code2ColSet_group_card hs hdvd cols a' v₀, code2ColSet_group_card hs hdvd cols a v₀,
      sDigit_finReplaceDigit_self a v₀ α]
    have hnot_a' : ¬ ∃ p : Fin r, (cols p).1 = v₀.1 * (s + 1) + α.1 := fun ⟨p, hp⟩ ↦ hα p hp
    rw [ite_eq_left hex_a, ite_eq_right hnot_a']
    have hssub : (Finset.univ.filter fun u : Fin s ↦
        ∃ p : Fin r, (cols p).1 = v₀.1 * (s + 1) + u.1) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq ↦ hnot_a' ?_⟩
      have hmem : α ∈ Finset.univ := Finset.mem_univ α
      rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
    exact Nat.add_lt_add_right ((Finset.card_lt_card hssub).trans_eq (Finset.card_fin s)) _

private lemma code2ColSet_card_replace_eq {k r s : ℕ} (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r)
    (cols : Fin r → Fin (k + r)) (a : Fin (code2GridLen k r s)) {h p : Fin r}
    (hu_h : (cols h).1 % (s + 1) < s)
    (ha_p : (cols p).1 = ((cols h).1 / (s + 1)) * (s + 1) + sDigit s a.1 ((cols h).1 / (s + 1))) :
    (code2ColSet hs hdvd cols
      (finReplaceDigit a ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
        ⟨(cols h).1 % (s + 1), hu_h⟩)).card =
      (code2ColSet hs hdvd cols a).card := by
  set v₀ : Fin (code2GroupCount k r s) :=
    ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
  set u₀ : Fin s := ⟨(cols h).1 % (s + 1), hu_h⟩
  set a' := finReplaceDigit a v₀ u₀
  rw [code2ColSet_card_eq_sum hs hdvd cols a', code2ColSet_card_eq_sum hs hdvd cols a]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v = v₀
  · subst hv
    rw [code2ColSet_group_card hs hdvd cols a' v₀, code2ColSet_group_card hs hdvd cols a v₀,
      sDigit_finReplaceDigit_self a v₀ u₀]
    have hex_a : ∃ q : Fin r, (cols q).1 = v₀.1 * (s + 1) + sDigit s a.1 v₀.1 := ⟨p, ha_p⟩
    have hex_a' : ∃ q : Fin r, (cols q).1 = v₀.1 * (s + 1) + u₀.1 :=
      ⟨h, (cols_val_eq_iff cols h v₀.1 u₀.1 (lt_trans hu_h (Nat.lt_succ_self s))).mpr ⟨rfl, rfl⟩⟩
    rw [ite_eq_left hex_a', ite_eq_left hex_a]
  · rw [code2ColSet_group_card hs hdvd cols a' v, code2ColSet_group_card hs hdvd cols a v,
      sDigit_finReplaceDigit_ne a v₀ (Fin.val_ne_of_ne hv) u₀]

end MinCardinality

/-! ### 3. Strong Induction on `|\hat{\mathcal{U}}^{(a)}|` and Theorem 7 -/

section InductionAndMDS

private noncomputable def code2CollapsedVec {F : Type*} [Field F] {k r s m : ℕ}
    (hdvd : (s + 1) ∣ k + r) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (cols : Fin r → Fin (k + r))
    (x : Fin r → Fin (code2GridLen k r s) → Fin m → F)
    (b : Fin (code2GridLen k r s)) (q : Fin r) : Fin m → F :=
  if hu : (cols q).1 % (s + 1) < s then
    let v : ℕ := (cols q).1 / (s + 1); let u : ℕ := (cols q).1 % (s + 1)
    let bv : ℕ := sDigit s b.1 v
    if bv = u then x q b
    else if hp : ∃ p : Fin r, (cols p).1 = v * (s + 1) + bv then
      let p : Fin r := Classical.choose hp
      let b' : Fin (code2GridLen k r s) :=
        finReplaceDigit b ⟨v, div_lt_code2GroupCount hdvd (cols q).2⟩ ⟨u, hu⟩
      if bv < u then Ψ₁ *ᵥ x q b + Ψ₄ *ᵥ x p b' else Ψ₂ *ᵥ x q b + Ψ₃ *ᵥ x p b'
    else (if bv < u then Ψ₁ else Ψ₂) *ᵥ x q b
  else x q b

private lemma code2_primary_reduction {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) {cols : Fin r → Fin (k + r)}
    (hcols : StrictMono cols)
    {x : Fin r → Fin (code2GridLen k r s) → Fin m → F} {b : Fin (code2GridLen k r s)}
    (hb_row : ∀ i : Fin r, ∑ h : Fin r, ∑ c : Fin (code2GridLen k r s),
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b c *ᵥ x h c = 0)
    (hoff : ∀ (h : Fin r) (α : Fin s), (cols h).1 % (s + 1) < s →
      sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1) →
      (∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / (s + 1)) * (s + 1) + α.1) →
      x h (finReplaceDigit b
        ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ α) = 0) :
    ∀ q : Fin r, code2CollapsedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x b q = 0 := by
  classical
  have hinj : Function.Injective
      (fun q : Fin r ↦ Fin.castLE hbound (code2PrimaryCol hs hdvd cols b q)) :=
    (Fin.castLE_injective hbound).comp (code2PrimaryCol_injective hs hdvd hcols b)
  refine baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA hinj fun i ↦ ?_
  let diagTerm : Fin r → Fin m → F := fun h ↦
    code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b b *ᵥ x h b
  let offW : Fin r → Fin s → Fin m → F := fun h w ↦
    if (cols h).1 % (s + 1) < s ∧
        sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1) ∧
        w.1 ≠ (cols h).1 % (s + 1) then
      let vFin : Fin (code2GroupCount k r s) :=
        ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b (finReplaceDigit b vFin w) *ᵥ
        x h (finReplaceDigit b vFin w)
    else 0
  let pairTerm : Fin r → Fin r → Fin m → F := fun h q ↦
    if hcond : (cols h).1 % (s + 1) < s ∧
        sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1) ∧
        (cols q).1 / (s + 1) = (cols h).1 / (s + 1) ∧
        (cols q).1 % (s + 1) < s ∧ (cols q).1 % (s + 1) ≠ (cols h).1 % (s + 1) then
      let vFin : Fin (code2GroupCount k r s) :=
        ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
      let w : Fin s := ⟨(cols q).1 % (s + 1), hcond.2.2.2.1⟩
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b (finReplaceDigit b vFin w) *ᵥ
        x h (finReplaceDigit b vFin w)
    else 0
  have hrow_split : ∀ h : Fin r,
      (∑ c : Fin (code2GridLen k r s),
        code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b c *ᵥ x h c) =
      diagTerm h + ∑ w : Fin s, offW h w := by
    intro h
    rw [code2BlockEntry_row_sum hs hdvd A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b (x h)]
    by_cases hu : (cols h).1 % (s + 1) < s
    · rw [ite_eq_left hu]
      by_cases hb_dig : sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1)
      · rw [ite_eq_left hb_dig]
        let vFin : Fin (code2GroupCount k r s) :=
          ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩
        let uFin : Fin s := ⟨(cols h).1 % (s + 1), hu⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uFin)]
        have hself : finReplaceDigit b vFin uFin = b := Fin.ext (by
          change replaceDigit s b.1 ((cols h).1 / (s + 1)) ((cols h).1 % (s + 1)) = b.1
          rw [← hb_dig, replaceDigit_self])
        congr 1
        · change code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b
            (finReplaceDigit b vFin uFin) *ᵥ x h (finReplaceDigit b vFin uFin) = diagTerm h
          rw [hself]
        · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ uFin)]
          have hu0 : offW h uFin = 0 := by simp [offW, uFin]
          rw [hu0, add_zero]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hne : w.1 ≠ (cols h).1 % (s + 1) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hw)
          dsimp only [offW]; rw [ite_eq_left ⟨hu, hb_dig, hne⟩]
      · rw [ite_eq_right hb_dig, Finset.sum_eq_zero (fun w _ ↦ by simp [offW, hb_dig]), add_zero]
    · rw [ite_eq_right hu, Finset.sum_eq_zero (fun w _ ↦ by simp [offW, hu]), add_zero]
  have hoff_reindex : ∀ h : Fin r, (∑ w : Fin s, offW h w) = ∑ q : Fin r, pairTerm h q := by
    intro h
    by_cases hguard : (cols h).1 % (s + 1) < s ∧
        sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1)
    · rcases hguard with ⟨hu_h, hb_h⟩
      let Q : Finset (Fin r) := Finset.univ.filter fun q : Fin r ↦
        (cols q).1 / (s + 1) = (cols h).1 / (s + 1) ∧
          (cols q).1 % (s + 1) < s ∧ (cols q).1 % (s + 1) ≠ (cols h).1 % (s + 1)
      let φ : Fin r → Fin s := fun q ↦
        if hlt : (cols q).1 % (s + 1) < s then ⟨(cols q).1 % (s + 1), hlt⟩ else ⟨0, hs⟩
      have hpair_eq : (∑ q : Fin r, pairTerm h q) = ∑ q ∈ Q, offW h (φ q) := by
        have hzero : ∀ q ∈ (Finset.univ : Finset (Fin r)), q ∉ Q → pairTerm h q = 0 :=
          fun q _ hq ↦ dite_eq_right fun hc ↦
            hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hc.2.2⟩)
        rw [← Finset.sum_subset (Finset.subset_univ Q) hzero]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        obtain ⟨hv_q, hu_q, hne_q⟩ := (Finset.mem_filter.mp hq).2
        have hφ : φ q = ⟨(cols q).1 % (s + 1), hu_q⟩ := dite_eq_left hu_q
        dsimp only [pairTerm, offW]
        rw [dite_eq_left ⟨hu_h, hb_h, hv_q, hu_q, hne_q⟩, hφ, ite_eq_left ⟨hu_h, hb_h, hne_q⟩]
      have hinjQ : Set.InjOn φ Q := by
        intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨hv₁, hu₁, _⟩ := (Finset.mem_filter.mp hq₁).2
        obtain ⟨hv₂, hu₂, _⟩ := (Finset.mem_filter.mp hq₂).2
        have hm : (cols q₁).1 % (s + 1) = (cols q₂).1 % (s + 1) := by
          simpa [φ, dite_eq_left hu₁, dite_eq_left hu₂] using congrArg Fin.val heq
        apply hcols.injective; ext
        have hd₁ := Nat.div_add_mod (cols q₁).1 (s + 1)
        have hd₂ := Nat.div_add_mod (cols q₂).1 (s + 1)
        rw [hv₁, hm, ← hv₂] at hd₁; omega
      have hrest : ∀ w ∈ (Finset.univ : Finset (Fin s)), w ∉ Q.image φ → offW h w = 0 := by
        intro w _ hw; dsimp only [offW]
        by_cases hne : w.1 ≠ (cols h).1 % (s + 1)
        · rw [ite_eq_left ⟨hu_h, hb_h, hne⟩]
          have hno : ∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / (s + 1)) * (s + 1) + w.1 := by
            intro p hp
            obtain ⟨hv_p, hmod_p⟩ := (cols_val_eq_iff cols p ((cols h).1 / (s + 1)) w.1
              (lt_trans w.2 (Nat.lt_succ_self s))).mp hp
            have hu_p : (cols p).1 % (s + 1) < s := hmod_p ▸ w.2
            exact hw (Finset.mem_image.mpr ⟨p,
              Finset.mem_filter.mpr ⟨Finset.mem_univ p, hv_p, hu_p, hmod_p ▸ hne⟩,
              Fin.ext (by simp [φ, dite_eq_left hu_p, hmod_p])⟩)
          rw [hoff h w hu_h hb_h hno, Matrix.mulVec_zero]
        · rw [ite_eq_right (fun hc ↦ hne hc.2.2)]
      rw [hpair_eq, ← Finset.sum_image hinjQ, Finset.sum_subset (Finset.subset_univ _) hrest]
    · rw [Finset.sum_eq_zero (fun w _ ↦ ite_eq_right (fun hc ↦ hguard ⟨hc.1, hc.2.1⟩)),
        Finset.sum_eq_zero (fun q _ ↦ dite_eq_right (fun hc ↦ hguard ⟨hc.1, hc.2.1⟩))]
  have hcol_term : ∀ q : Fin r,
      diagTerm q + (∑ h : Fin r, pairTerm h q) =
        A i (Fin.castLE hbound (code2PrimaryCol hs hdvd cols b q)) *ᵥ
          code2CollapsedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x b q := by
    intro q; set col_q := Fin.castLE hbound (code2PrimaryCol hs hdvd cols b q)
    by_cases hu_q : (cols q).1 % (s + 1) < s
    · have hidx_q : (⟨2 * ((cols q).1 / (s + 1)) * s + (cols q).1 % (s + 1),
          code2_colIdx_lt_of_lt hdvd hbound (cols q).2 hu_q⟩ : Fin (K + r)) = col_q :=
        Fin.ext (code2PrimaryCol_val_of_lt hs hdvd cols b hu_q).symm
      set v_q := (cols q).1 / (s + 1); set u_q := (cols q).1 % (s + 1)
      set bv := sDigit s b.1 v_q
      by_cases hbv : bv = u_q
      · have hpair0 : (∑ h : Fin r, pairTerm h q) = 0 := Finset.sum_eq_zero fun h _ ↦ by
          refine dite_eq_right fun hc ↦ hc.2.2.2.2 ?_
          change u_q = (cols h).1 % (s + 1)
          rw [← hbv]; dsimp only [bv, v_q]; rw [hc.2.2.1, hc.2.1]
        rw [hpair0, add_zero]; dsimp only [diagTerm, code2CollapsedVec]
        rw [dite_eq_left hu_q, ite_eq_left hbv,
          code2BlockEntry_diag_eq hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) hu_q b hbv, hidx_q]
      · have hdiag_q : diagTerm q = A i col_q *ᵥ ((if bv < u_q then Ψ₁ else Ψ₂) *ᵥ x q b) := by
          dsimp only [diagTerm]
          by_cases hlt : bv < u_q
          · rw [ite_eq_left hlt,
              code2BlockEntry_diag_lt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) hu_q b hlt,
              hidx_q, ← Matrix.mulVec_mulVec]
          · rw [ite_eq_right hlt,
              code2BlockEntry_diag_gt hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) hu_q b
                (show u_q < bv by omega),
              hidx_q, ← Matrix.mulVec_mulVec]
        by_cases hp : ∃ p : Fin r, (cols p).1 = v_q * (s + 1) + bv
        · set p : Fin r := Classical.choose hp
          have hp_spec : (cols p).1 = v_q * (s + 1) + bv := Classical.choose_spec hp
          have hbv_lt : bv < s := sDigit_lt hs
          obtain ⟨hv_p, hmod_p⟩ := (cols_val_eq_iff cols p v_q bv
            (lt_trans hbv_lt (Nat.lt_succ_self s))).mp hp_spec
          have hu_p : (cols p).1 % (s + 1) < s := hmod_p ▸ hbv_lt
          have hsingle : (∑ h : Fin r, pairTerm h q) = pairTerm p q := by
            refine Finset.sum_eq_single p (fun h _ hne ↦ ?_)
              (fun hp_mem ↦ absurd (Finset.mem_univ p) hp_mem)
            refine dite_eq_right fun hc ↦ hne (hcols.injective (Fin.ext ?_))
            refine ((cols_val_eq_iff cols h v_q bv
              (lt_trans hbv_lt (Nat.lt_succ_self s))).mpr ⟨hc.2.2.1.symm, ?_⟩).trans hp_spec.symm
            rw [← hc.2.1, ← hc.2.2.1]
          rw [hsingle, hdiag_q]
          have hb_p : sDigit s b.1 ((cols p).1 / (s + 1)) = (cols p).1 % (s + 1) := by
            rw [hv_p, hmod_p]
          have hcond_p : (cols p).1 % (s + 1) < s ∧
              sDigit s b.1 ((cols p).1 / (s + 1)) = (cols p).1 % (s + 1) ∧
              (cols q).1 / (s + 1) = (cols p).1 / (s + 1) ∧
              (cols q).1 % (s + 1) < s ∧ (cols q).1 % (s + 1) ≠ (cols p).1 % (s + 1) :=
            ⟨hu_p, hb_p, hv_p.symm, hu_q, fun heq ↦ hbv (hmod_p.symm.trans heq.symm)⟩
          have hrep_eq : finReplaceDigit b
              ⟨(cols p).1 / (s + 1), div_lt_code2GroupCount hdvd (cols p).2⟩ ⟨u_q, hu_q⟩ =
              finReplaceDigit b ⟨v_q, div_lt_code2GroupCount hdvd (cols q).2⟩ ⟨u_q, hu_q⟩ := by
            ext; simp only [hv_p]
          have hidx_pq : (⟨2 * ((cols p).1 / (s + 1)) * s + u_q,
              code2_colIdx_lt_of_lt hdvd hbound (cols p).2 hu_q⟩ : Fin (K + r)) = col_q := by
            ext; change 2 * ((cols p).1 / (s + 1)) * s + u_q = col_q.1
            rw [hv_p]; exact congrArg Fin.val hidx_q
          dsimp only [pairTerm, code2CollapsedVec]
          rw [dite_eq_left hcond_p, dite_eq_left hu_q, ite_eq_right hbv, dite_eq_left hp]
          by_cases hlt : bv < u_q
          · rw [ite_eq_left hlt, ite_eq_left hlt,
              code2BlockEntry_replace_gt hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p) hu_p b hb_p
                ⟨u_q, hu_q⟩ (hmod_p ▸ hlt), hidx_pq, hrep_eq]
            exact (congrArg (A i col_q *ᵥ (Ψ₁ *ᵥ x q b) + ·)
              (Matrix.mulVec_mulVec _ _ _).symm).trans (Matrix.mulVec_add _ _ _).symm
          · rw [ite_eq_right hlt, ite_eq_right hlt,
              code2BlockEntry_replace_lt hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols p) hu_p b hb_p
                ⟨u_q, hu_q⟩ (show u_q < (cols p).1 % (s + 1) by omega), hidx_pq, hrep_eq]
            exact (congrArg (A i col_q *ᵥ (Ψ₂ *ᵥ x q b) + ·)
              (Matrix.mulVec_mulVec _ _ _).symm).trans (Matrix.mulVec_add _ _ _).symm
        · have hpair0 : (∑ h : Fin r, pairTerm h q) = 0 := Finset.sum_eq_zero fun h _ ↦ by
            refine dite_eq_right fun hc ↦ hp ⟨h, (cols_val_eq_iff cols h v_q bv
              (lt_trans (sDigit_lt hs) (Nat.lt_succ_self s))).mpr ⟨hc.2.2.1.symm, ?_⟩⟩
            rw [← hc.2.1, ← hc.2.2.1]
          rw [hpair0, add_zero, hdiag_q]; dsimp only [code2CollapsedVec]
          rw [dite_eq_left hu_q, ite_eq_right hbv, dite_eq_right hp]
    · have hpair0 : (∑ h : Fin r, pairTerm h q) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ dite_eq_right fun hc ↦ hu_q hc.2.2.2.1
      rw [hpair0, add_zero]
      have hmod : (cols q).1 % (s + 1) < s + 1 := Nat.mod_lt (cols q).1 (by omega)
      dsimp only [diagTerm, code2CollapsedVec]
      rw [dite_eq_right hu_q,
        code2BlockEntry_last_diag hs hdvd hbound A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) (by omega) b]
      congr 2; exact Fin.ext (code2PrimaryCol_val_of_not_lt hs hdvd cols b hu_q).symm
  calc
    (∑ q : Fin r, A i (Fin.castLE hbound (code2PrimaryCol hs hdvd cols b q)) *ᵥ
        code2CollapsedVec hdvd Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols x b q)
      = ∑ q : Fin r, (diagTerm q + ∑ h : Fin r, pairTerm h q) :=
          Finset.sum_congr rfl fun q _ ↦ (hcol_term q).symm
    _ = (∑ q : Fin r, diagTerm q) + ∑ h : Fin r, ∑ q : Fin r, pairTerm h q := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = ∑ h : Fin r, (diagTerm h + ∑ w : Fin s, offW h w) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h _ ↦ by rw [hoff_reindex h]
    _ = ∑ h : Fin r, ∑ c : Fin (code2GridLen k r s),
          code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) b c *ᵥ x h c :=
          Finset.sum_congr rfl fun h _ ↦ (hrow_split h).symm
    _ = 0 := hb_row i

/-- Strong induction on `|\hat{\mathcal{U}}^{(a)}|`: if `x` lies in the right kernel of every
block row `H''^{(a)}` (`a : Fin l'`), then `x p.1 p.2 = 0` for all `a` and all
`p ∈ code2ActiveCols hdvd cols a`. -/
theorem code2_eq_zero_on_activeCols {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols)
    {x : Fin r → Fin (code2GridLen k r s) → Fin m → F}
    (hx : ∀ (a : Fin (code2GridLen k r s)) (i : Fin r),
      ∑ h : Fin r, ∑ b : Fin (code2GridLen k r s),
        code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b = 0) :
    ∀ (a : Fin (code2GridLen k r s)), ∀ p ∈ code2ActiveCols hdvd cols a, x p.1 p.2 = 0 := by
  classical
  suffices hstrong : ∀ N : ℕ, ∀ a : Fin (code2GridLen k r s),
      (code2ColSet hs hdvd cols a).card = N →
      ∀ p ∈ code2ActiveCols hdvd cols a, x p.1 p.2 = 0 from fun a p hp ↦ hstrong _ a rfl p hp
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hoff_at : ∀ b : Fin (code2GridLen k r s), (code2ColSet hs hdvd cols b).card = N →
        ∀ (h : Fin r) (α : Fin s), (cols h).1 % (s + 1) < s →
          sDigit s b.1 ((cols h).1 / (s + 1)) = (cols h).1 % (s + 1) →
          (∀ p : Fin r, (cols p).1 ≠ ((cols h).1 / (s + 1)) * (s + 1) + α.1) →
          x h (finReplaceDigit b
            ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ α) = 0 := by
      intro b hbN h α _ hb_dig hα
      set b' := finReplaceDigit b ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ α
      exact ih _ (hbN ▸ code2ColSet_card_replace_lt hs hdvd cols b hb_dig hα) b' rfl (h, b')
        ((mem_code2ActiveCols_iff hdvd cols b' (h, b')).mpr (Or.inl rfl))
    have hdiag_at : ∀ b : Fin (code2GridLen k r s), (code2ColSet hs hdvd cols b).card = N →
        ∀ q : Fin r, x q b = 0 := by
      intro b hbN q
      have hy0 := code2_primary_reduction hs hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols (hx b)
        (hoff_at b hbN) q
      dsimp only [code2CollapsedVec] at hy0
      by_cases hu_q : (cols q).1 % (s + 1) < s
      · rw [dite_eq_left hu_q] at hy0
        set v_q := (cols q).1 / (s + 1); set u_q := (cols q).1 % (s + 1)
        set bv := sDigit s b.1 v_q
        by_cases hbv : bv = u_q
        · rwa [ite_eq_left hbv] at hy0
        · rw [ite_eq_right hbv] at hy0
          by_cases hp : ∃ p : Fin r, (cols p).1 = v_q * (s + 1) + bv
          · rw [dite_eq_left hp] at hy0
            set p : Fin r := Classical.choose hp
            have hp_spec : (cols p).1 = v_q * (s + 1) + bv := Classical.choose_spec hp
            have hbv_lt : bv < s := sDigit_lt hs
            obtain ⟨hv_p, hmod_p⟩ := (cols_val_eq_iff cols p v_q bv
              (lt_trans hbv_lt (Nat.lt_succ_self s))).mp hp_spec
            have hu_p : (cols p).1 % (s + 1) < s := hmod_p ▸ hbv_lt
            set b' := finReplaceDigit b ⟨v_q, div_lt_code2GroupCount hdvd (cols q).2⟩ ⟨u_q, hu_q⟩
            have hb'N : (code2ColSet hs hdvd cols b').card = N :=
              (code2ColSet_card_replace_eq hs hdvd cols b hu_q hp_spec).trans hbN
            have hyp0 := code2_primary_reduction hs hdvd hbound hA Ψ₁ Ψ₂ Ψ₃ Ψ₄ hcols (hx b')
              (hoff_at b' hb'N) p
            have hb'_dig : sDigit s b'.1 ((cols p).1 / (s + 1)) = u_q := by
              rw [hv_p]; exact sDigit_finReplaceDigit_self b
                ⟨v_q, div_lt_code2GroupCount hdvd (cols q).2⟩ ⟨u_q, hu_q⟩
            have hne_p : sDigit s b'.1 ((cols p).1 / (s + 1)) ≠ (cols p).1 % (s + 1) := by
              rw [hb'_dig, hmod_p]; exact Ne.symm hbv
            have hq_val : (cols q).1 = v_q * (s + 1) + u_q :=
              (cols_val_eq_iff cols q v_q u_q (lt_trans hu_q (Nat.lt_succ_self s))).mpr ⟨rfl, rfl⟩
            have hrhs_eq : ((cols p).1 / (s + 1)) * (s + 1) +
                sDigit s b'.1 ((cols p).1 / (s + 1)) = (cols q).1 := by rw [hb'_dig, hv_p, hq_val]
            have hex_q : ∃ q' : Fin r, (cols q').1 =
                ((cols p).1 / (s + 1)) * (s + 1) + sDigit s b'.1 ((cols p).1 / (s + 1)) :=
              ⟨q, hrhs_eq.symm⟩
            have hchoose_q : Classical.choose hex_q = q :=
              hcols.injective (Fin.ext ((Classical.choose_spec hex_q).trans hrhs_eq))
            have hb''_eq : finReplaceDigit b'
                ⟨(cols p).1 / (s + 1), div_lt_code2GroupCount hdvd (cols p).2⟩
                ⟨(cols p).1 % (s + 1), hu_p⟩ = b := Fin.ext (by
              change replaceDigit s (replaceDigit s b.1 v_q u_q) ((cols p).1 / (s + 1))
                ((cols p).1 % (s + 1)) = b.1
              rw [hv_p, hmod_p, replaceDigit_idem hu_q, replaceDigit_self])
            dsimp only [code2CollapsedVec] at hyp0
            rw [dite_eq_left hu_p, ite_eq_right hne_p, dite_eq_left hex_q,
              hchoose_q, hb''_eq, hb'_dig, hmod_p] at hyp0
            by_cases hlt : bv < u_q
            · rw [ite_eq_left hlt] at hy0; rw [ite_eq_right (by omega)] at hyp0
              exact (eq_zero_of_psiPair_mulVec hΨpair hy0 (by simpa [add_comm] using hyp0)).1
            · rw [ite_eq_right hlt] at hy0; rw [ite_eq_left (by omega)] at hyp0
              exact (eq_zero_of_psiPair_mulVec_swap hΨpair hy0 (by simpa [add_comm] using hyp0)).1
          · rw [dite_eq_right hp] at hy0
            by_cases hlt : bv < u_q
            · rw [ite_eq_left hlt] at hy0
              exact mulVec_eq_zero_of_rank_eq (by simpa using hΨ₁) hy0
            · rw [ite_eq_right hlt] at hy0
              exact mulVec_eq_zero_of_rank_eq (by simpa using hΨ₂) hy0
      · rwa [dite_eq_right hu_q] at hy0
    intro a haN ⟨h, c⟩ hp; dsimp only; rw [mem_code2ActiveCols_iff] at hp; dsimp only at hp
    rcases hp with hc | ⟨hu_h, ha_dig, w, hc⟩
    · rw [hc]; exact hdiag_at a haN h
    · rw [hc]
      by_cases hex : ∃ q : Fin r, (cols q).1 = ((cols h).1 / (s + 1)) * (s + 1) + w.1
      · obtain ⟨q, hq⟩ := hex
        obtain ⟨hv_q, hmod_q⟩ := (cols_val_eq_iff cols q ((cols h).1 / (s + 1)) w.1
          (lt_trans w.2 (Nat.lt_succ_self s))).mp hq
        have hu_q : (cols q).1 % (s + 1) < s := hmod_q ▸ w.2
        have ha_h : (cols h).1 =
            ((cols q).1 / (s + 1)) * (s + 1) + sDigit s a.1 ((cols q).1 / (s + 1)) := by
          rw [hv_q, ha_dig]
          exact (cols_val_eq_iff cols h ((cols h).1 / (s + 1)) ((cols h).1 % (s + 1))
            (lt_trans hu_h (Nat.lt_succ_self s))).mpr ⟨rfl, rfl⟩
        have hrep_eq : finReplaceDigit a
            ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w =
            finReplaceDigit a ⟨(cols q).1 / (s + 1), div_lt_code2GroupCount hdvd (cols q).2⟩
              ⟨(cols q).1 % (s + 1), hu_q⟩ := by ext; simp only [hv_q, hmod_q]
        have hcN : (code2ColSet hs hdvd cols (finReplaceDigit a
            ⟨(cols h).1 / (s + 1), div_lt_code2GroupCount hdvd (cols h).2⟩ w)).card = N := by
          rw [hrep_eq]; exact (code2ColSet_card_replace_eq hs hdvd cols a hu_q ha_h).trans haN
        exact hdiag_at _ hcN h
      · exact hoff_at a haN h w hu_h ha_dig (fun p hp ↦ hex ⟨p, hp⟩)

/-- Nonzero-column vanishing for block row `a` when `1 ≤ m`: every nonzero block column `p` of
`H''^{(a)}` forces `x p.1 p.2 = 0`. -/
theorem code2_eq_zero_of_rowBlockCol_ne_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hdvd : (s + 1) ∣ k + r)
    (hbound : 2 * s * code2GroupCount k r s ≤ K + r) (hm : 1 ≤ m)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {cols : Fin r → Fin (k + r)} (hcols : StrictMono cols)
    {x : Fin r → Fin (code2GridLen k r s) → Fin m → F}
    (hx : ∀ (a : Fin (code2GridLen k r s)) (i : Fin r),
      ∑ h : Fin r, ∑ b : Fin (code2GridLen k r s),
        code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols h) a b *ᵥ x h b = 0)
    (a : Fin (code2GridLen k r s)) {p : Fin r × Fin (code2GridLen k r s)}
    (hne : code2RowBlockCol K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols a p ≠ 0) :
    x p.1 p.2 = 0 :=
  code2_eq_zero_on_activeCols hs hdvd hbound hA hΨ₁ hΨ₂ hΨpair hcols hx a p
    ((mem_code2ActiveCols_iff_rowBlockCol_ne_zero hs hr hdvd hbound hm hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ cols a p).mpr hne)

private lemma code2_submatrix_blockRow_sum_eq_zero {F : Type*} [Field F] {K k r s m : ℕ}
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (cols : Fin r → Fin (k + r)) {y : Fin r → Fin (code2Subpacket k r s m) → F}
    (hy : ∀ i : Fin r,
      ∑ q : Fin r, code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) *ᵥ y q = 0)
    (a : Fin (code2GridLen k r s)) (i : Fin r) :
    ∑ q : Fin r, ∑ b : Fin (code2GridLen k r s),
      code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) a b *ᵥ
        chunk m (code2GridLen k r s) (y q) b = 0 := by
  calc
    (∑ q : Fin r, ∑ b : Fin (code2GridLen k r s),
        code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) a b *ᵥ
          chunk m (code2GridLen k r s) (y q) b)
      = ∑ q : Fin r, chunk m (code2GridLen k r s)
          (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q) *ᵥ y q) a :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [code2ParityBlock_def]
          exact (chunk_flattenBlockMatrix_mulVec
            (code2BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i (cols q)) (y q) a).symm
    _ = 0 := by
        ext p
        rw [Finset.sum_apply, Pi.zero_apply]
        have hip := congrFun (hy i) (eBlock m (code2GridLen k r s) (a, p))
        exact (Finset.sum_congr rfl fun q _ ↦ chunk_apply _ _ _ _ _).trans
          ((Finset.sum_apply _ _ _).symm.trans hip)

/-- Generalized MDS theorem for `code2` directly from the base-code column bound
`2 * s * code2GroupCount k r s ≤ K + r`. -/
theorem code2_isMDSArrayCode_of_bound {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hdvd : (s + 1) ∣ k + r) (hbound : 2 * s * code2GroupCount k r s ≤ K + r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    TauCeti.IsMDSArrayCode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k := by
  rw [code2_def, code2ParityCheck_def]
  refine isMDSArrayCode_of_blockRow_kernel_trivial
    (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) fun cols hcols y hy h ↦ ?_
  have hx0 := code2_eq_zero_on_activeCols hs hdvd hbound hA hΨ₁ hΨ₂ hΨpair hcols
    (code2_submatrix_blockRow_sum_eq_zero A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols hy)
  refine chunk_inj m (code2GridLen k r s) (funext fun a ↦ ?_)
  exact (hx0 a (h, a) ((mem_code2ActiveCols_iff hdvd cols a (h, a)).mpr (Or.inl rfl))).trans
    (funext fun p ↦ (chunk_apply m (code2GridLen k r s) 0 a p).symm)

/-- MDS property of `code2` for `1 ≤ s`, `r = 2 * s`, `1 ≤ k`, `(s + 1) ∣ k + r`, and
`k ≤ (s + 1) * (K + r) / r - r`. -/
theorem code2_isMDSArrayCode {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hkK : k ≤ (s + 1) * (K + r) / r - r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    TauCeti.IsMDSArrayCode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k := by
  have hbound : 2 * s * code2GroupCount k r s ≤ K + r :=
    two_mul_s_mul_group_le hs hr hk hdvd hkK
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact code2_isMDSArrayCode_of_bound hs hdvd hbound hA hΨ₁ hΨ₂ hΨpair
  · rw [code2_def, code2ParityCheck_def]
    refine isMDSArrayCode_of_blockRow_kernel_trivial
      (code2ParityBlock K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) fun cols hcols y hy h ↦ ?_
    refine chunk_inj m (code2GridLen k r s) (funext fun a ↦ ?_)
    have hne := (mem_code2ActiveCols_iff_rowBlockCol_ne_zero hs hr hdvd hbound hm hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ cols a (h, a)).mp
      ((mem_code2ActiveCols_iff hdvd cols a (h, a)).mpr (Or.inl rfl))
    have hha := code2_eq_zero_of_rowBlockCol_ne_zero hs hr hdvd hbound hm hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair hcols
      (code2_submatrix_blockRow_sum_eq_zero A Ψ₁ Ψ₂ Ψ₃ Ψ₄ cols hy) a hne
    exact hha.trans (funext fun p ↦ (chunk_apply m (code2GridLen k r s) 0 a p).symm)

/-- For `2 ≤ s`, `r = 2 * s`, `1 ≤ k`, `(s + 1) ∣ k + r`, and `k ≤ (s + 1) * (K + r) / r - r`,
if the `(K + r, K, m)` base array code `A` is MDS and `Ψ₁, Ψ₂, Ψ₃, Ψ₄` and
`[[Ψ₁, Ψ₄], [Ψ₃, Ψ₂]]` have full rank, then the `(k + r, k, m * s ^ ((k + r) / (s + 1)))`
array code `code2` is MDS. -/
theorem code2_isMDSArrayCode_even {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 2 ≤ s) (hr : r = 2 * s) (hk : 1 ≤ k) (hdvd : (s + 1) ∣ k + r)
    (hkK : k ≤ (s + 1) * (K + r) / r - r)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    TauCeti.IsMDSArrayCode (code2 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k :=
  code2_isMDSArrayCode (Nat.one_le_of_lt hs) hr hk hdvd hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair

end InductionAndMDS

end Papers.arxiv_2511_09251
