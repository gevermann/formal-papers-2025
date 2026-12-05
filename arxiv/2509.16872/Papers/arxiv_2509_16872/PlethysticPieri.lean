module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import Papers.arxiv_2509_16872.AbacusPetrie
public import Papers.arxiv_2509_16872.PetrieSymm

/-!
# Transpose Duality, Pieri Cancellation, Plethysm–Petrie Bridge, and `ω`-Conjugation

Develops the self-contained symmetric-function, Pieri-cancellation, and transpose-conjugation
results of Section 7 (`sec:Plethysm`) of `arXiv:2509.16872v2` on top of
`Papers.arxiv_2509_16872.PetrieSymm` and `Papers.arxiv_2509_16872.AbacusPetrie`:

1. **Transpose duality for rim hooks and border-justification steps**: proves
   `isRimHook_transpose`, the exact height–length identity
   `rimHookHeight_transpose_add`, bottom-left and top-right rim-hook cell duality,
   and `isTopJustifiedStep_transpose_iff` relating left-justified and
   top-justified ribbon steps under diagram conjugation.
2. **Pieri alternating cancellation**: proves
   `seriesH_mul_seriesNegE_mul_C_stableSchur` and extracts the Schur-basis
   coefficient to establish the combinatorial alternating Pieri cancellation
   `sum_subdiagrams_interlacedBy_isVerticalStrip`.
3. **Power-series plethysm–Petrie bridge**: connects `(e_n ∘ p_k) s_μ` to the `t^{|μ| + k n}`
   coefficient of `E(-t) G(k; t) s_μ t^{|μ|}` and evaluates its Schur-basis coefficients via
   vertical strips and `petrieNumber`
   (`schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber`).
4. **$\omega$-conjugation for $(h_n \circ p_k) s_\mu$**: proves the $\omega$-transfer identity
   relating `(e_n ∘ p_k) s_μ` and `(h_n ∘ p_k) s_{μ'}`
   (`plethysmPsum_hsymm_mul_schur_conjugate_of_eq_sum` and
   `schurCoeff_plethysmPsum_hsymm_mul_schur_eq_sum_verticalStrip_petrieNumber`).

## Main declarations

- `rimHookRows_transpose`, `isRimHook_transpose`,
  `isRimHook_transpose_iff`, `rimHookHeight_transpose_add`,
  `rimHookBottomLeftCell`, `rimHookTopRightCell`,
  `rimHookTopRightCell_transpose`: rim-hook transpose duality and height identity.
- `IsLeftJustifiedStep`, `IsTopJustifiedStep`,
  `isLeftJustifiedStep_iff_leftBorder`,
  `isTopJustifiedStep_iff_topBorder`,
  `isTopJustifiedStep_transpose_iff`,
  `isLeftJustifiedStep_transpose_iff`: left- vs top-justified ribbon steps.
- `seriesH_mul_seriesNegE_mul_C_stableSchur`,
  `coeff_seriesNegE_mul_C_stableSchur`,
  `sum_subdiagrams_interlacedBy_isVerticalStrip`: alternating Pieri cancellation.
- `coeff_seriesPlethysticNegE_mul_schur`,
  `plethysmPsum_esymm_mul_schur_eq_coeff`,
  `schurCoeff_coeff_seriesNegE_mul_seriesPetrie_mul_schur`,
  `schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber`,
  `plethysmPsum_esymm_mul_schur_eq_sum_petrieNumber`:
  power-series plethysm–Petrie bridge and Schur expansion.
- `omega_plethysmPsum_esymm_mul_schur`,
  `plethysmPsum_hsymm_mul_schur_conjugate`,
  `plethysmPsum_hsymm_mul_schur_conjugate_of_eq_sum`,
  `schurCoeff_plethysmPsum_hsymm_mul_schur_conjugate`,
  `schurCoeff_plethysmPsum_hsymm_mul_schur_eq_sum_verticalStrip_petrieNumber`:
  $\omega$-conjugation identities for $(h_n \circ p_k) s_\mu$.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`).
- `sec:Symbols` (`§2.3`): `seriesH_mul_seriesNegE_mul_C_stableSchur`,
  `sum_subdiagrams_interlacedBy_isVerticalStrip`.
- `sec:Plethysm` (`§7`), `thm:plethysticPieri`:
  `plethysmPsum_esymm_mul_schur_eq_coeff`,
  `schurCoeff_coeff_seriesNegE_mul_seriesPetrie_mul_schur`,
  `schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber`,
  `plethysmPsum_esymm_mul_schur_eq_sum_petrieNumber`.
- `sec:Plethysm` (`§7`, conjugate corollary):
  `isRimHook_transpose`, `rimHookHeight_transpose_add`,
  `IsLeftJustifiedStep`, `IsTopJustifiedStep`,
  `isTopJustifiedStep_transpose_iff`,
  `omega_plethysmPsum_esymm_mul_schur`,
  `plethysmPsum_hsymm_mul_schur_conjugate_of_eq_sum`,
  `schurCoeff_plethysmPsum_hsymm_mul_schur_eq_sum_verticalStrip_petrieNumber`.
-/

public section

/-! ### 1. Transpose Duality for Rim Hooks and Border-Justification Steps -/

namespace Papers.arxiv_2509_16872

open YoungDiagram

private theorem colLen_lt_iff_exists_mem_notMem {lam nu : YoungDiagram} (j : ℕ) :
    nu.colLen j < lam.colLen j ↔ ∃ i : ℕ, (i, j) ∈ lam ∧ (i, j) ∉ nu := by
  refine ⟨fun h ↦ ⟨nu.colLen j, mem_iff_lt_colLen.mpr h,
    mt mem_iff_lt_colLen.mp (lt_irrefl _)⟩, fun ⟨i, hlam, hnu⟩ ↦ ?_⟩
  have h1 := mem_iff_lt_colLen.mp hlam
  have h2 := not_lt.mp (mt mem_iff_lt_colLen.mpr hnu)
  omega

/-- Column `j` meets `lam.transpose / nu.transpose` as a row iff `j` lies in the column interval
`[nu.rowLen b, lam.rowLen a)` of the rim hook `lam / nu`. -/
theorem mem_rimHookRows_transpose_iff {lam nu : YoungDiagram} (h : lam.IsRimHook nu)
    {a b j : ℕ} (hab : lam.rimHookRows nu = Finset.Icc a b) :
    j ∈ lam.transpose.rimHookRows nu.transpose ↔ nu.rowLen b ≤ j ∧ j < lam.rowLen a := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  rw [mem_rimHookRows, rowLen_transpose, rowLen_transpose, colLen_lt_iff_exists_mem_notMem]
  refine ⟨fun ⟨i, hlam, hnu⟩ ↦ ?_, fun ⟨hj1, hj2⟩ ↦ ?_⟩
  · have hlam' := mem_iff_lt_rowLen.mp hlam
    have hnu' := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnu)
    have hi : i ∈ lam.rimHookRows nu := mem_rimHookRows.mpr (by omega)
    rw [hab, Finset.mem_Icc] at hi
    have := nu.rowLen_anti i b hi.2
    have := lam.rowLen_anti a i hi.1
    omega
  · let S := (Finset.Icc a b).filter fun i ↦ nu.rowLen i ≤ j
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, le_rfl⟩, hj1⟩
    have hS : S.Nonempty := ⟨b, hbS⟩
    let i₀ := S.min' hS
    have hi₀ := Finset.mem_filter.mp (S.min'_mem hS)
    have hi₀_icc := Finset.mem_Icc.mp hi₀.1
    have hj_lt : j < lam.rowLen i₀ := by
      by_cases hai₀ : i₀ = a
      · rw [hai₀]; exact hj2
      · have hprev_not : i₀ - 1 ∉ S :=
          fun hmem ↦ (not_le_of_gt (by omega : i₀ - 1 < i₀)) (Finset.min'_le S _ hmem)
        have hprev_icc : i₀ - 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hprev_gt : j < nu.rowLen (i₀ - 1) := by
          by_contra! hle'
          exact hprev_not (Finset.mem_filter.mpr ⟨hprev_icc, hle'⟩)
        have hstep := h.rowLen_succ (i₀ - 1)
          (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
          (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
        have hsucc : i₀ - 1 + 1 = i₀ := by omega
        rw [hsucc] at hstep
        omega
    exact ⟨i₀, mem_iff_lt_rowLen.mpr hj_lt,
      fun hm ↦ (not_lt_of_ge hi₀.2) (mem_iff_lt_rowLen.mp hm)⟩

/-- The rows met by the transposed rim hook `lam.transpose / nu.transpose` form the contiguous
column interval `[nu.rowLen b, lam.rowLen a - 1]`. -/
theorem rimHookRows_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) {a b : ℕ}
    (hab : lam.rimHookRows nu = Finset.Icc a b) :
    lam.transpose.rimHookRows nu.transpose = Finset.Icc (nu.rowLen b) (lam.rowLen a - 1) := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hanti := lam.rowLen_anti a b hle
  ext j
  rw [mem_rimHookRows_transpose_iff h hab, Finset.mem_Icc]
  omega

/-- **Transpose invariance of rim hooks**: if `lam / nu` is a rim hook, so is
`lam.transpose / nu.transpose`. -/
theorem isRimHook_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    lam.transpose.IsRimHook nu.transpose := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  refine isRimHook_of_forall (YoungDiagram.transpose_mono h.le)
    (mt transpose_eq_iff.mp h.ne) ?_ ?_ ?_
  · have hset : {j | nu.transpose.rowLen j < lam.transpose.rowLen j} =
        Set.Icc (nu.rowLen b) (lam.rowLen a - 1) := by
      ext j
      simp only [Set.mem_ofPred_eq, ← mem_rimHookRows, rimHookRows_transpose h hab,
        Finset.mem_Icc, Set.mem_Icc]
    rw [hset]
    exact Set.ordConnected_Icc
  · intro i j hij hnot hij1
    rw [mem_transpose] at hij hnot hij1 ⊢
    exact h.mem_succ_succ_of_notMem hij hnot hij1
  · intro j hj1 hj2
    rw [rowLen_transpose, rowLen_transpose] at hj1 hj2
    rw [mem_transpose, Prod.swap_prod_mk, rowLen_transpose]
    let r := nu.colLen j
    let r' := nu.colLen (j + 1)
    have hr_mem : (r, j) ∈ lam ∧ (r, j) ∉ nu :=
      ⟨mem_iff_lt_colLen.mpr hj1, mt mem_iff_lt_colLen.mp (lt_irrefl r)⟩
    have hr'_mem : (r', j + 1) ∈ lam ∧ (r', j + 1) ∉ nu :=
      ⟨mem_iff_lt_colLen.mpr hj2, mt mem_iff_lt_colLen.mp (lt_irrefl r')⟩
    have hr_row : r ∈ lam.rimHookRows nu := by
      rw [mem_rimHookRows]
      have := mem_iff_lt_rowLen.mp hr_mem.1
      have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hr_mem.2)
      omega
    have hr'_row : r' ∈ lam.rimHookRows nu := by
      rw [mem_rimHookRows]
      have := mem_iff_lt_rowLen.mp hr'_mem.1
      have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hr'_mem.2)
      omega
    by_contra hnot
    have hr'_lt : r' < r := by
      by_contra! hrr'
      exact hnot (lam.up_left_mem hrr' le_rfl hr'_mem.1)
    have hr_prev : r - 1 ∈ lam.rimHookRows nu :=
      mem_rimHookRows.mpr
        (h.ordConnected.out' (mem_rimHookRows.mp hr'_row) (mem_rimHookRows.mp hr_row)
          ⟨by omega, by omega⟩)
    have hr_succ : r - 1 + 1 = r := by omega
    have hstep := h.rowLen_succ (r - 1) (mem_rimHookRows.mp hr_prev)
      (mem_rimHookRows.mp (hr_succ ▸ hr_row))
    rw [hr_succ] at hstep
    have hnu_prev : (r - 1, j) ∈ nu := mem_iff_lt_colLen.mpr (by omega)
    have hnu_len := mem_iff_lt_rowLen.mp hnu_prev
    have hlam_lt : j + 1 < lam.rowLen r := by dsimp only [r] at *; omega
    exact hnot (mem_iff_lt_rowLen.mpr hlam_lt)

/-- `lam.transpose / nu.transpose` is a rim hook if and only if `lam / nu` is. -/
theorem isRimHook_transpose_iff {lam nu : YoungDiagram} :
    lam.transpose.IsRimHook nu.transpose ↔ lam.IsRimHook nu :=
  ⟨fun h ↦ by simpa using isRimHook_transpose h, fun h ↦ isRimHook_transpose h⟩

/-- **Rim-hook height–transpose identity**: for any rim hook `lam / nu`,
`lam.rimHookHeight nu + lam.transpose.rimHookHeight nu.transpose + 1 = lam.card - nu.card`. -/
theorem rimHookHeight_transpose_add {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    lam.rimHookHeight nu + lam.transpose.rimHookHeight nu.transpose + 1 = lam.card - nu.card := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hanti := lam.rowLen_anti a b hle
  have hht1 := rimHookHeight_eq_sub hab
  have hht2 := rimHookHeight_eq_sub (rimHookRows_transpose h hab)
  have hcard := h.card_add_rowLen hab
  have hlt := h.card_lt
  omega

/-- The **bottom-leftmost cell** `(b, nu.rowLen b)` of a rim hook `lam / nu`, where `b` is the
maximum row index in `lam.rimHookRows nu` (defaulting to `(0, 0)` when `lam.rimHookRows nu` is
empty). -/
def rimHookBottomLeftCell (lam nu : YoungDiagram) : ℕ × ℕ :=
  if h : (lam.rimHookRows nu).Nonempty then
    let b := (lam.rimHookRows nu).max' h
    (b, nu.rowLen b)
  else (0, 0)

/-- Definitional expansion of `rimHookBottomLeftCell`. -/
theorem rimHookBottomLeftCell_def (lam nu : YoungDiagram) :
    rimHookBottomLeftCell lam nu =
      if h : (lam.rimHookRows nu).Nonempty then
        let b := (lam.rimHookRows nu).max' h
        (b, nu.rowLen b)
      else (0, 0) := (rfl)

/-- The **top-rightmost cell** `(a, lam.rowLen a - 1)` of a rim hook `lam / nu`, where `a` is the
minimum row index in `lam.rimHookRows nu` (defaulting to `(0, 0)` when `lam.rimHookRows nu` is
empty). -/
def rimHookTopRightCell (lam nu : YoungDiagram) : ℕ × ℕ :=
  if h : (lam.rimHookRows nu).Nonempty then
    let a := (lam.rimHookRows nu).min' h
    (a, lam.rowLen a - 1)
  else (0, 0)

/-- Definitional expansion of `rimHookTopRightCell`. -/
theorem rimHookTopRightCell_def (lam nu : YoungDiagram) :
    rimHookTopRightCell lam nu =
      if h : (lam.rimHookRows nu).Nonempty then
        let a := (lam.rimHookRows nu).min' h
        (a, lam.rowLen a - 1)
      else (0, 0) := (rfl)

/-- On `lam.rimHookRows nu = Finset.Icc a b`, `rimHookBottomLeftCell` is `(b, nu.rowLen b)`. -/
theorem rimHookBottomLeftCell_eq_of_rimHookRows_eq_Icc {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    rimHookBottomLeftCell lam nu = (b, nu.rowLen b) := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  rw [rimHookBottomLeftCell_def, dite_eq_left h.rimHookRows_nonempty]
  have hmax : (lam.rimHookRows nu).max' h.rimHookRows_nonempty = b :=
    (Finset.max'_eq_iff _ _ b).mpr
      ⟨hab ▸ Finset.mem_Icc.mpr ⟨hle, le_rfl⟩, fun y hy ↦ (Finset.mem_Icc.mp (hab ▸ hy)).2⟩
  rw [hmax]

/-- On `lam.rimHookRows nu = Finset.Icc a b`, `rimHookTopRightCell` is `(a, lam.rowLen a - 1)`. -/
theorem rimHookTopRightCell_eq_of_rimHookRows_eq_Icc {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    rimHookTopRightCell lam nu = (a, lam.rowLen a - 1) := by
  have hle := h.le_of_rimHookRows_eq_Icc hab
  rw [rimHookTopRightCell_def, dite_eq_left h.rimHookRows_nonempty]
  have hmin : (lam.rimHookRows nu).min' h.rimHookRows_nonempty = a :=
    (Finset.min'_eq_iff _ _ a).mpr
      ⟨hab ▸ Finset.mem_Icc.mpr ⟨le_rfl, hle⟩, fun y hy ↦ (Finset.mem_Icc.mp (hab ▸ hy)).1⟩
  rw [hmin]

/-- For a rim hook `lam / nu`, `rimHookBottomLeftCell lam nu` lies in `lam.cells \ nu.cells` and
is its bottom-leftmost cell. -/
theorem rimHookBottomLeftCell_mem_sdiff {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    rimHookBottomLeftCell lam nu ∈ lam.cells \ nu.cells ∧
      ∀ c ∈ lam.cells \ nu.cells,
        c.1 ≤ (rimHookBottomLeftCell lam nu).1 ∧
          (c.1 = (rimHookBottomLeftCell lam nu).1 → (rimHookBottomLeftCell lam nu).2 ≤ c.2) := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookBottomLeftCell_eq_of_rimHookRows_eq_Icc h hab]
  exact bottomLeftCell_mem_sdiff h hab

/-- For a rim hook `lam / nu`, `rimHookTopRightCell lam nu` lies in `lam.cells \ nu.cells` and
is its top-rightmost cell. -/
theorem rimHookTopRightCell_mem_sdiff {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    rimHookTopRightCell lam nu ∈ lam.cells \ nu.cells ∧
      ∀ c ∈ lam.cells \ nu.cells,
        (rimHookTopRightCell lam nu).1 ≤ c.1 ∧
          (c.1 = (rimHookTopRightCell lam nu).1 → c.2 ≤ (rimHookTopRightCell lam nu).2) := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookTopRightCell_eq_of_rimHookRows_eq_Icc h hab]
  have ha := rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl hle
  refine ⟨Finset.mem_sdiff.mpr ⟨mem_iff_lt_rowLen.mpr (by omega),
    mt mem_iff_lt_rowLen.mp (by omega)⟩, fun c hc ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hc with ⟨hlam, hnu⟩
  have hlam' := mem_iff_lt_rowLen.mp hlam
  have hnu' := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnu)
  have hc_mem : c.1 ∈ lam.rimHookRows nu := mem_rimHookRows.mpr (by omega)
  rw [hab, Finset.mem_Icc] at hc_mem
  refine ⟨hc_mem.1, fun heq ↦ ?_⟩
  change c.1 = a at heq
  change c.2 ≤ lam.rowLen a - 1
  rw [heq] at hlam'
  omega

/-- For a rim hook `lam / nu`, the first coordinate of `rimHookTopRightCell lam nu` equals
`nu.colLen (rimHookTopRightCell lam nu).2`. -/
theorem colLen_rimHookTopRightCell {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    nu.colLen (rimHookTopRightCell lam nu).2 = (rimHookTopRightCell lam nu).1 := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookTopRightCell_eq_of_rimHookRows_eq_Icc h hab]
  have ha := rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl hle
  have hnot_nu : (a, lam.rowLen a - 1) ∉ nu := mt mem_iff_lt_rowLen.mp (by omega)
  have hle_a : nu.colLen (lam.rowLen a - 1) ≤ a :=
    not_lt.mp (mt mem_iff_lt_colLen.mpr hnot_nu)
  change nu.colLen (lam.rowLen a - 1) = a
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · exact Nat.eq_zero_of_le_zero hle_a
  · have ha1_not : a - 1 ∉ lam.rimHookRows nu := by rw [hab, Finset.mem_Icc]; omega
    have ha1_eq := rowLen_eq_of_notMem_rimHookRows h.le ha1_not
    have hanti := lam.rowLen_anti (a - 1) a (by omega)
    have hmem_nu : (a - 1, lam.rowLen a - 1) ∈ nu := mem_iff_lt_rowLen.mpr (by omega)
    have hlt_col := mem_iff_lt_colLen.mp hmem_nu
    omega

/-- **Transpose duality of rim-hook corners**: under diagram transposition, the top-rightmost cell
of `lam.transpose / nu.transpose` is the coordinate swap of the bottom-leftmost cell of
`lam / nu`. -/
theorem rimHookTopRightCell_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    rimHookTopRightCell lam.transpose nu.transpose = (rimHookBottomLeftCell lam nu).swap := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hb := rowLen_lt_of_rimHookRows_eq_Icc hab hle le_rfl
  have hcol_lb : b + 1 ≤ lam.colLen (nu.rowLen b) :=
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hb)
  have hb1_not : b + 1 ∉ lam.rimHookRows nu := by rw [hab, Finset.mem_Icc]; omega
  have hb1_eq := rowLen_eq_of_notMem_rimHookRows h.le hb1_not
  have hanti := nu.rowLen_anti b (b + 1) (Nat.le_succ b)
  have hcol_ub : lam.colLen (nu.rowLen b) ≤ b + 1 :=
    not_lt.mp (mt mem_iff_lt_colLen.mpr (mt mem_iff_lt_rowLen.mp (by omega)))
  have hcol_eq : lam.colLen (nu.rowLen b) = b + 1 := le_antisymm hcol_ub hcol_lb
  rw [rimHookTopRightCell_eq_of_rimHookRows_eq_Icc (isRimHook_transpose h)
    (rimHookRows_transpose h hab),
    rimHookBottomLeftCell_eq_of_rimHookRows_eq_Icc h hab, rowLen_transpose, hcol_eq]
  simp

/-- Dual corner identity: the bottom-leftmost cell of `lam.transpose / nu.transpose` is the
coordinate swap of the top-rightmost cell of `lam / nu`. -/
theorem rimHookBottomLeftCell_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    rimHookBottomLeftCell lam.transpose nu.transpose = (rimHookTopRightCell lam nu).swap := by
  have h1 := rimHookTopRightCell_transpose (isRimHook_transpose h)
  rw [transpose_transpose, transpose_transpose] at h1
  simpa using (congrArg Prod.swap h1).symm

/-- The content of `rimHookBottomLeftCell lam nu` equals
`rimHookStartContent lam nu`. -/
theorem cellContent_rimHookBottomLeftCell {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    cellContent (rimHookBottomLeftCell lam nu) = rimHookStartContent lam nu := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  rw [rimHookBottomLeftCell_eq_of_rimHookRows_eq_Icc h hab,
    rimHookStartContent_eq_cellContent h hab]

/-- Transposing negates the content of the opposite extreme cell of a rim hook. -/
theorem cellContent_rimHookTopRightCell_transpose {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    cellContent (rimHookTopRightCell lam.transpose nu.transpose) =
      -rimHookStartContent lam nu := by
  rw [rimHookTopRightCell_transpose h, cellContent_swap, cellContent_rimHookBottomLeftCell h]


open YoungDiagram (ofPartition)

/-- A single ribbon step `lam / nu` over base `mu` is **left-justified** if `mu ≤ nu`,
`lam.IsRimHook nu`, and the bottom-leftmost cell `(b, nu.rowLen b)` of `lam / nu` lies on the
left border of `lam / mu`, i.e. `nu.rowLen b = mu.rowLen b`. -/
def IsLeftJustifiedStep (mu nu lam : YoungDiagram) : Prop :=
  mu ≤ nu ∧ lam.IsRimHook nu ∧
    nu.rowLen (rimHookBottomLeftCell lam nu).1 = mu.rowLen (rimHookBottomLeftCell lam nu).1

/-- Definitional expansion of `IsLeftJustifiedStep`. -/
theorem isLeftJustifiedStep_def (mu nu lam : YoungDiagram) :
    IsLeftJustifiedStep mu nu lam ↔
      mu ≤ nu ∧ lam.IsRimHook nu ∧
        nu.rowLen (rimHookBottomLeftCell lam nu).1 = mu.rowLen (rimHookBottomLeftCell lam nu).1 :=
  Iff.rfl

/-- A single ribbon step `lam / nu` over base `mu` is **top-justified** if `mu ≤ nu`,
`lam.IsRimHook nu`, and the top-rightmost cell `(a, lam.rowLen a - 1)` of `lam / nu` lies on the
top border of `lam / mu`, i.e. `nu.colLen c = mu.colLen c` for `c = lam.rowLen a - 1`. -/
def IsTopJustifiedStep (mu nu lam : YoungDiagram) : Prop :=
  mu ≤ nu ∧ lam.IsRimHook nu ∧
    nu.colLen (rimHookTopRightCell lam nu).2 = mu.colLen (rimHookTopRightCell lam nu).2

/-- Definitional expansion of `IsTopJustifiedStep`. -/
theorem isTopJustifiedStep_def (mu nu lam : YoungDiagram) :
    IsTopJustifiedStep mu nu lam ↔
      mu ≤ nu ∧ lam.IsRimHook nu ∧
        nu.colLen (rimHookTopRightCell lam nu).2 = mu.colLen (rimHookTopRightCell lam nu).2 :=
  Iff.rfl

/-- Border characterization of `IsLeftJustifiedStep`: the cell immediately to the
left of the bottom-leftmost cell of `lam / nu` is either absent (`x.2 = 0`) or already in `mu`. -/
theorem isLeftJustifiedStep_iff_leftBorder (mu nu lam : YoungDiagram) :
    IsLeftJustifiedStep mu nu lam ↔
      mu ≤ nu ∧ lam.IsRimHook nu ∧
        let x := rimHookBottomLeftCell lam nu
        x.2 = 0 ∨ (x.1, x.2 - 1) ∈ mu := by
  rw [isLeftJustifiedStep_def]
  refine and_congr_right fun hmu ↦ and_congr_right fun hrim ↦ ?_
  obtain ⟨a, b, _, hab⟩ := hrim.exists_rimHookRows_eq_Icc
  rw [rimHookBottomLeftCell_eq_of_rimHookRows_eq_Icc hrim hab]
  have hle := YoungDiagram.rowLen_le_of_le hmu b
  dsimp only
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos (nu.rowLen b) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  · rintro (h0 | hmem)
    · omega
    · have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega

/-- Border characterization of `IsTopJustifiedStep`: the cell immediately above
the top-rightmost cell of `lam / nu` is either absent (`y.1 = 0`) or already in `mu`. -/
theorem isTopJustifiedStep_iff_topBorder (mu nu lam : YoungDiagram) :
    IsTopJustifiedStep mu nu lam ↔
      mu ≤ nu ∧ lam.IsRimHook nu ∧
        let y := rimHookTopRightCell lam nu
        y.1 = 0 ∨ (y.1 - 1, y.2) ∈ mu := by
  rw [isTopJustifiedStep_def]
  refine and_congr_right fun hmu ↦ and_congr_right fun hrim ↦ ?_
  have hcol := colLen_rimHookTopRightCell hrim
  have hle := YoungDiagram.colLen_le_of_le hmu (rimHookTopRightCell lam nu).2
  dsimp only
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos (nu.colLen (rimHookTopRightCell lam nu).2) with h0 | hpos
    · exact Or.inl (hcol ▸ h0)
    · exact Or.inr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  · rintro (h0 | hmem)
    · omega
    · have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

/-- **Transpose duality of border justification**: `lam.transpose / nu.transpose` is a
top-justified step over `mu.transpose` if and only if `lam / nu` is a left-justified step over
`mu`. -/
@[simp, grind =]
theorem isTopJustifiedStep_transpose_iff (mu nu lam : YoungDiagram) :
    IsTopJustifiedStep mu.transpose nu.transpose lam.transpose ↔ IsLeftJustifiedStep mu nu lam := by
  rw [isTopJustifiedStep_def, isLeftJustifiedStep_def, YoungDiagram.transpose_le_iff,
    isRimHook_transpose_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hrim ↦ ?_
  rw [rimHookTopRightCell_transpose hrim, Prod.snd_swap,
    YoungDiagram.colLen_transpose, YoungDiagram.colLen_transpose]

/-- Dual transpose correspondence: `lam.transpose / nu.transpose` is a left-justified step over
`mu.transpose` if and only if `lam / nu` is a top-justified step over `mu`. -/
@[simp, grind =]
theorem isLeftJustifiedStep_transpose_iff (mu nu lam : YoungDiagram) :
    IsLeftJustifiedStep mu.transpose nu.transpose lam.transpose ↔ IsTopJustifiedStep mu nu lam := by
  have h := isTopJustifiedStep_transpose_iff mu.transpose nu.transpose lam.transpose
  rw [YoungDiagram.transpose_transpose, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose] at h
  exact h.symm

/-! ### 2. Pieri Alternating Cancellation Identity (`§7`) -/

section PieriCancellation

open TauCeti
open TauCeti.SymmetricFunction (seriesH seriesNegE)

private theorem neg_one_pow_mul_symm {R : Type*} [CommRing R] (k : ℕ)
    (x : SymmetricFunction R) :
    (-1 : SymmetricFunction R) ^ k * x = (-1 : R) ^ k • x := by
  rw [← neg_one_smul R (1 : SymmetricFunction R), smul_pow, one_pow, smul_mul_assoc, one_mul]

private theorem stableSchurBasis_repr_sum_filter_cast {R : Type*} [CommRing R] {a b : ℕ}
    (hab : a = b) (Q : YoungDiagram → Prop) [DecidablePred Q] (ν : b.Partition) :
    (stableSchurBasis R b).repr
        (((∑ x ∈ Finset.univ.filter (fun x : a.Partition ↦ Q (ofPartition x)),
          (DirectSum.of _ a (stableSchur R x) : SymmetricFunction R)) : SymmetricFunction R) b)
        ν =
      if Q (ofPartition ν) then 1 else 0 := by
  subst hab
  rw [DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hν : Q (ofPartition ν)
  · rw [Finset.sum_eq_single ν (fun x _ hne ↦ ite_eq_right hne)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hν⟩) hnot),
      ite_eq_left rfl, ite_eq_left hν]
  · rw [ite_eq_right hν]
    exact Finset.sum_eq_zero fun x hx ↦
      ite_eq_right fun heq : x = ν ↦ hν (heq ▸ (Finset.mem_filter.mp hx).2)

/-- **Generating-series Pieri cancellation** in `PowerSeries (SymmetricFunction R)`:
`H(t) * (E(-t) * s_μ) = s_μ`. -/
theorem seriesH_mul_seriesNegE_mul_C_stableSchur {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    seriesH (AlgHom.id R (SymmetricFunction R)) *
        (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
          PowerSeries.C (DirectSum.of _ n (stableSchur R μ))) =
      PowerSeries.C (DirectSum.of _ n (stableSchur R μ)) := by
  rw [← mul_assoc, TauCeti.SymmetricFunction.seriesH_mul_seriesNegE, one_mul]

/-- Explicit `t ^ r` coefficient of `E(-t) * s_μ` expanded by the dual Pieri rule. -/
theorem coeff_seriesNegE_mul_C_stableSchur {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) (r : ℕ) :
    PowerSeries.coeff r
        (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
          PowerSeries.C (DirectSum.of _ n (stableSchur R μ))) =
      (-1 : R) ^ r •
        ∑ κ ∈ Finset.univ.filter
            (fun κ : (n + r).Partition ↦ (ofPartition κ).IsVerticalStrip (ofPartition μ)),
          DirectSum.of _ (n + r) (stableSchur R κ) := by
  rw [PowerSeries.coeff_mul_C, TauCeti.SymmetricFunction.coeff_seriesNegE, AlgHom.id_apply,
    mul_assoc, neg_one_pow_mul_symm,
    TauCeti.SymmetricFunction.of_stableEsymm_mul_of_stableSchur]

private theorem repr_coeff_seriesH_mul_seriesNegE_mul_C_stableSchur {R : Type*} [CommRing R]
    {n d : ℕ} (μ : n.Partition) (ν : (n + d).Partition) :
    (stableSchurBasis R (n + d)).repr
        (((PowerSeries.coeff d
          (seriesH (AlgHom.id R (SymmetricFunction R)) *
            (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
              PowerSeries.C (DirectSum.of _ n (stableSchur R μ))))) :
            SymmetricFunction R) (n + d)) ν =
      ∑ κ ∈ (ofPartition ν).subdiagrams.filter
          (fun κ ↦ (ofPartition ν).InterlacedBy κ ∧ κ.IsVerticalStrip (ofPartition μ)),
        (-1 : R) ^ (κ.card - (ofPartition μ).card) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal d,
      (stableSchurBasis R (n + d)).repr
          (((PowerSeries.coeff p.1 (seriesH (AlgHom.id R (SymmetricFunction R))) *
            PowerSeries.coeff p.2
              (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
                PowerSeries.C (DirectSum.of _ n (stableSchur R μ)))) :
              SymmetricFunction R) (n + d)) ν =
        ∑ _κ ∈ Finset.univ.filter (fun κ : (n + p.2).Partition ↦
            (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧
              (ofPartition ν).InterlacedBy (ofPartition κ)),
          (-1 : R) ^ p.2 := fun p hp ↦ by
    have hsum_d : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    rw [TauCeti.SymmetricFunction.coeff_seriesH, AlgHom.id_apply,
      coeff_seriesNegE_mul_C_stableSchur, mul_smul_comm, Finset.mul_sum, DirectSum.smul_apply,
      DirectSum.sum_apply, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      smul_eq_mul]
    have hinner : ∀ κ : (n + p.2).Partition,
        (stableSchurBasis R (n + d)).repr
            (((DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) p.1 (stableHsymm R p.1) *
              DirectSum.of _ (n + p.2) (stableSchur R κ)) : SymmetricFunction R) (n + d)) ν =
          if (ofPartition ν).InterlacedBy (ofPartition κ) then (1 : R) else 0 := fun κ ↦ by
      rw [TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableSchur]
      exact stableSchurBasis_repr_sum_filter_cast (by omega)
        (fun D ↦ D.InterlacedBy (ofPartition κ)) ν
    rw [Finset.sum_congr rfl fun κ _ ↦ hinner κ, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.filter_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_one _
  have hsigma := Finset.sum_sigma' (Finset.antidiagonal d)
    (fun p : ℕ × ℕ ↦ Finset.univ.filter (fun κ : (n + p.2).Partition ↦
      (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧
        (ofPartition ν).InterlacedBy (ofPartition κ)))
    (fun p _ ↦ (-1 : R) ^ p.2)
  rw [DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl hterm, hsigma]
  refine Finset.sum_bij (fun x _ ↦ ofPartition x.2) (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
    (fun κ hκ ↦ ?_) (fun x _ ↦ ?_)
  · obtain ⟨_, hκ⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hvert, hint⟩ := (Finset.mem_filter.mp hκ).2
    exact Finset.mem_filter.mpr
      ⟨YoungDiagram.mem_subdiagrams.mpr hint.le, hint, hvert⟩
  · obtain ⟨hx1, _⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hy1, _⟩ := Finset.mem_sigma.mp hy
    have hpx := Finset.mem_antidiagonal.mp hx1
    have hpy := Finset.mem_antidiagonal.mp hy1
    have hcard := congrArg YoungDiagram.card heq
    simp only [YoungDiagram.card_ofPartition] at hcard
    have h2 : x.1.2 = y.1.2 := by omega
    have h1 : x.1.1 = y.1.1 := by omega
    have hp : x.1 = y.1 := Prod.ext h1 h2
    rcases x with ⟨px, κx⟩; rcases y with ⟨py, κy⟩
    dsimp only at hp heq; subst hp
    exact Sigma.ext rfl (heq_of_eq (YoungDiagram.ofPartition_injective heq))
  · obtain ⟨hsub, hint, hvert⟩ := Finset.mem_filter.mp hκ
    have hle1 : ofPartition μ ≤ κ := hvert.le
    have hle2 : κ ≤ ofPartition ν := YoungDiagram.mem_subdiagrams.mp hsub
    have hc1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle1)
    have hc2 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle2)
    change (ofPartition μ).card ≤ κ.card at hc1
    change κ.card ≤ (ofPartition ν).card at hc2
    rw [YoungDiagram.card_ofPartition] at hc1
    rw [YoungDiagram.card_ofPartition] at hc2
    let p : ℕ × ℕ := (d - (κ.card - n), κ.card - n)
    have hp : p ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (by dsimp [p]; omega)
    let κ' : (n + p.2).Partition := κ.toPartition (by dsimp [p]; omega)
    refine ⟨⟨p, κ'⟩, Finset.mem_sigma.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
      YoungDiagram.ofPartition_toPartition (by dsimp [p]; omega)⟩
    rw [YoungDiagram.ofPartition_toPartition]
    exact ⟨hvert, hint⟩
  · simp [YoungDiagram.card_ofPartition]

private theorem ofPartition_equivCast {a b : ℕ} (hab : a = b) (lam : a.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition hab) lam) = ofPartition lam := by
  subst hab; rfl

private theorem of_stableSchur_equivCast {R : Type*} [CommSemiring R] {a b : ℕ} (hab : a = b)
    (lam : a.Partition) :
    (DirectSum.of _ a (stableSchur R lam) : SymmetricFunction R) =
      DirectSum.of _ b (stableSchur R (Equiv.cast (congrArg Nat.Partition hab) lam)) := by
  subst hab; rfl

private theorem sum_subdiagrams_interlacedBy_isVerticalStrip_of_partition {R : Type*} [CommRing R]
    {n d : ℕ} (μ : n.Partition) (ν : (n + d).Partition) :
    ∑ κ ∈ (ofPartition ν).subdiagrams.filter
        (fun κ ↦ (ofPartition ν).InterlacedBy κ ∧ κ.IsVerticalStrip (ofPartition μ)),
        (-1 : R) ^ (κ.card - (ofPartition μ).card) =
      if (ofPartition ν).cells = (ofPartition μ).cells then 1 else 0 := by
  rw [← repr_coeff_seriesH_mul_seriesNegE_mul_C_stableSchur μ ν,
    seriesH_mul_seriesNegE_mul_C_stableSchur, PowerSeries.coeff_C]
  rcases eq_or_ne d 0 with rfl | hd
  · have h0 : n = n + 0 := (Nat.add_zero n).symm
    rw [ite_eq_left rfl, of_stableSchur_equivCast h0 μ, DirectSum.of_eq_same,
      ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl
    · rw [← h, ofPartition_equivCast h0]
    · exact (YoungDiagram.ofPartition_injective
        ((YoungDiagram.ext h).trans (ofPartition_equivCast h0 μ).symm)).symm
  · rw [ite_eq_right hd, DirectSum.zero_apply, map_zero, Finsupp.zero_apply]
    symm
    refine ite_eq_right fun heq ↦ hd ?_
    have hdiag : ofPartition ν = ofPartition μ := YoungDiagram.ext heq
    have hcard := congrArg YoungDiagram.card hdiag
    simp only [YoungDiagram.card_ofPartition] at hcard
    omega

/-- **Alternating Pieri cancellation identity** (`§7`): for any two Young diagrams `μ` and `ν` and
any commutative ring `R`,
$$\sum_{\substack{\mu \le \kappa \le \nu \\ \nu/\kappa \text{ horiz.},\; \kappa/\mu \text{ vert.}}}
(-1)^{|\kappa| - |\mu|} = \delta_{\nu, \mu}.$$ -/
theorem sum_subdiagrams_interlacedBy_isVerticalStrip {R : Type*} [CommRing R]
    (μ ν : YoungDiagram) :
    ∑ κ ∈ ν.subdiagrams.filter (fun κ ↦ ν.InterlacedBy κ ∧ κ.IsVerticalStrip μ),
        (-1 : R) ^ (κ.card - μ.card) =
      if ν.cells = μ.cells then 1 else 0 := by
  by_cases hμν : μ ≤ ν
  · have hc : μ.card ≤ ν.card := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hμν)
    let μ' : μ.card.Partition := shapePartition μ
    let ν' : (μ.card + (ν.card - μ.card)).Partition := ν.toPartition (by omega)
    have h := sum_subdiagrams_interlacedBy_isVerticalStrip_of_partition (R := R) μ' ν'
    have hμ' : ofPartition μ' = μ := TauCeti.ofPartition_shapePartition μ
    have hν' : ofPartition ν' = ν := YoungDiagram.ofPartition_toPartition (by omega)
    rw [hν', hμ'] at h
    exact h
  · have hne : ν.cells ≠ μ.cells := fun h ↦ hμν (YoungDiagram.ext h).ge
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun κ hκ ↦ ?_
    obtain ⟨hsub, _, hvert⟩ := Finset.mem_filter.mp hκ
    exact False.elim (hμν (hvert.le.trans (YoungDiagram.mem_subdiagrams.mp hsub)))

/-- Self-diagonal case of `sum_subdiagrams_interlacedBy_isVerticalStrip` without
`DecidableEq YoungDiagram`. -/
theorem sum_subdiagrams_interlacedBy_isVerticalStrip_self {R : Type*} [CommRing R]
    (μ : YoungDiagram) :
    ∑ κ ∈ μ.subdiagrams.filter (fun κ ↦ μ.InterlacedBy κ ∧ κ.IsVerticalStrip μ),
        (-1 : R) ^ (κ.card - μ.card) = 1 := by
  rw [sum_subdiagrams_interlacedBy_isVerticalStrip, ite_eq_left rfl]

/-- Off-diagonal cancellation case of `sum_subdiagrams_interlacedBy_isVerticalStrip` without
`DecidableEq YoungDiagram`. -/
theorem sum_subdiagrams_interlacedBy_isVerticalStrip_of_ne {R : Type*} [CommRing R]
    {μ ν : YoungDiagram} (hne : ν ≠ μ) :
    ∑ κ ∈ ν.subdiagrams.filter (fun κ ↦ ν.InterlacedBy κ ∧ κ.IsVerticalStrip μ),
        (-1 : R) ^ (κ.card - μ.card) = 0 := by
  rw [sum_subdiagrams_interlacedBy_isVerticalStrip, ite_eq_right]
  intro h
  exact hne (YoungDiagram.ext h)

end PieriCancellation

/-! ### 3. Power-Series Plethysm–Petrie Bridge (`§7`) -/

section PlethysmPetrieBridge

open TauCeti
open TauCeti.SymmetricFunction (seriesNegE)

private theorem det_petrieBlockMatrix_cast {R : Type*} [CommRing R] (k : ℕ)
    (lam mu : YoungDiagram) (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
      if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
          lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ)
        then (1 : R) else 0).det =
      ((petrieBlockMatrix k lam mu n).det : R) := by
  have hm : (petrieBlockMatrix k lam mu n).map (Int.castRingHom R) =
      Matrix.of fun i j : Fin n ↦
        if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
            lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ)
          then (1 : R) else 0 := by
    ext i j
    simp only [Matrix.map_apply, petrieBlockMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [← hm]
  exact (RingHom.map_det (Int.castRingHom R) (petrieBlockMatrix k lam mu n)).symm

/-- `petrieNumber` version of Grinberg's Schur expansion `petrieSymmetric_mul_stableSchur`. -/
theorem petrieSymmetric_mul_stableSchur_eq_sum_petrieNumber {R : Type*} [CommRing R]
    {k m n₀ : ℕ} (hk : 1 ≤ k) (mu : n₀.Partition) :
    petrieSymmetric R k m * DirectSum.of _ n₀ (stableSchur R mu) =
      ∑ lam : (m + n₀).Partition,
        (petrieNumber k (ofPartition lam) (ofPartition mu) : R) •
          DirectSum.of _ (m + n₀) (stableSchur R lam) := by
  rw [petrieSymmetric_mul_stableSchur hk mu]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [det_petrieBlockMatrix_cast, ← petrieNumber_def, Int.cast_smul_eq_zsmul]

/-- **Generating-series bridge** (`§7`): multiplying `E(-t) G(k; t) = E_k(-t^k)` by
`s_μ t^{|μ|}`. -/
theorem seriesNegE_mul_seriesPetrie_mul_schur {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m₀ : ℕ) (μ : m₀.Partition) :
    seriesNegE (AlgHom.id R (SymmetricFunction R)) * seriesPetrie R k *
        (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀) =
      seriesPlethysticNegE R k hk *
        (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀) := by
  rw [seriesNegE_mul_seriesPetrie R hk]

/-- Extracting the `t^{m₀ + k n}` coefficient of `E_k(-t^k) * s_μ t^{|μ|}` gives
`(-1)^n (e_n ∘ p_k) s_μ`. -/
theorem coeff_seriesPlethysticNegE_mul_schur {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition) :
    PowerSeries.coeff (m₀ + k * n)
        (seriesPlethysticNegE R k hk *
          (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀)) =
      (-1 : R) ^ n •
        (plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) := by
  rw [show seriesPlethysticNegE R k hk *
        (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀) =
      PowerSeries.X ^ m₀ *
        (seriesPlethysticNegE R k hk * PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ))) by
      ring,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, PowerSeries.coeff_mul_C, coeff_seriesPlethysticNegE_mul,
    smul_mul_assoc]

/-- **(e_n ∘ p_k) s_μ as a signed coefficient** of `E(-t) G(k; t) s_μ t^{|μ|}` at `t^{m₀ + k n}`. -/
theorem plethysmPsum_esymm_mul_schur_eq_coeff {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      (-1 : R) ^ n •
        PowerSeries.coeff (m₀ + k * n)
          (seriesNegE (AlgHom.id R (SymmetricFunction R)) * seriesPetrie R k *
            (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀)) := by
  rw [seriesNegE_mul_seriesPetrie_mul_schur hk m₀ μ, coeff_seriesPlethysticNegE_mul_schur hk m₀ n μ,
    smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private theorem schurBasis_repr_sum_cast {R : Type*} [CommRing R] {a b : ℕ}
    (hab : a = b) (f : a.Partition → R) (y : b.Partition) :
    (stableSchurBasis R b).repr
        (((∑ x : a.Partition,
          f x • (DirectSum.of _ a (stableSchur R x) : SymmetricFunction R)) :
            SymmetricFunction R) b) y =
      f (Equiv.cast (congrArg Nat.Partition hab.symm) y) := by
  subst hab
  rw [DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [DirectSum.smul_apply, DirectSum.of_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul,
    ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.cast_refl, Equiv.refl_apply]

/-- For every `N : ℕ` and `lam : N.Partition`, the `s_λ` coefficient of `t ^ N` in
`E(-t) G(k; t) s_μ t^{|μ|}` is `∑_{κ ⊆ λ,\, κ/μ vert.} (-1)^{|κ| - |μ|} pet_k(λ, κ)`. -/
theorem schurCoeff_coeff_seriesNegE_mul_seriesPetrie_mul_schur {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {m₀ : ℕ} (μ : m₀.Partition) {N : ℕ} (lam : N.Partition) :
    (stableSchurBasis R N).repr
        (((PowerSeries.coeff N
          (seriesNegE (AlgHom.id R (SymmetricFunction R)) * seriesPetrie R k *
            (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀))) :
            SymmetricFunction R) N)
          lam =
      ∑ κ ∈ (ofPartition lam).subdiagrams.filter
          (fun κ ↦ κ.IsVerticalStrip (ofPartition μ)),
        (-1 : R) ^ (κ.card - (ofPartition μ).card) * (petrieNumber k (ofPartition lam) κ : R) := by
  classical
  have hprod : seriesNegE (AlgHom.id R (SymmetricFunction R)) * seriesPetrie R k *
        (PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)) * PowerSeries.X ^ m₀) =
      seriesPetrie R k *
        (PowerSeries.X ^ m₀ *
          (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
            PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ)))) := by
    ring
  rw [hprod, PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal N,
      (stableSchurBasis R N).repr
          (((PowerSeries.coeff p.1 (seriesPetrie R k) *
            PowerSeries.coeff p.2
              (PowerSeries.X ^ m₀ *
                (seriesNegE (AlgHom.id R (SymmetricFunction R)) *
                  PowerSeries.C (DirectSum.of _ m₀ (stableSchur R μ))))) :
              SymmetricFunction R) N) lam =
        if m₀ ≤ p.2 then
          ∑ κ ∈ Finset.univ.filter (fun κ : (m₀ + (p.2 - m₀)).Partition ↦
              (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧
                ofPartition κ ≤ ofPartition lam),
            (-1 : R) ^ (p.2 - m₀) * (petrieNumber k (ofPartition lam) (ofPartition κ) : R)
        else 0 := fun p hp ↦ by
    have hp_sum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
    rw [coeff_seriesPetrie, PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · rw [coeff_seriesNegE_mul_C_stableSchur, mul_smul_comm, Finset.mul_sum, DirectSum.smul_apply,
        DirectSum.sum_apply, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
        smul_eq_mul]
      have hinner : ∀ κ : (m₀ + (p.2 - m₀)).Partition,
          (stableSchurBasis R N).repr
              (((petrieSymmetric R k p.1 *
                DirectSum.of _ (m₀ + (p.2 - m₀)) (stableSchur R κ)) :
                  SymmetricFunction R) N) lam =
            (petrieNumber k (ofPartition lam) (ofPartition κ) : R) := fun κ ↦ by
        have hdeg : p.1 + (m₀ + (p.2 - m₀)) = N := by omega
        rw [petrieSymmetric_mul_stableSchur_eq_sum_petrieNumber hk κ]
        have hcast := schurBasis_repr_sum_cast hdeg
          (fun x ↦ (petrieNumber k (ofPartition x) (ofPartition κ) : R)) lam
        have hlam_of :
            ofPartition (Equiv.cast (congrArg Nat.Partition hdeg.symm) lam) = ofPartition lam := by
          subst hdeg; rfl
        rw [hlam_of] at hcast
        exact hcast
      simp_rw [hinner, Finset.mul_sum]
      refine (Finset.sum_filter_of_ne (p := fun κ ↦ ofPartition κ ≤ ofPartition lam)
        fun κ _ hne ↦ ?_).symm.trans ?_
      · by_contra hnot
        exact hne (by rw [petrieNumber_eq_zero_of_not_le k hnot, Int.cast_zero, mul_zero])
      · refine Finset.sum_congr (by ext κ; simp) fun _ _ ↦ rfl
    · rw [mul_zero, DirectSum.zero_apply, map_zero, Finsupp.zero_apply]
  have hsigma := Finset.sum_sigma'
    ((Finset.antidiagonal N).filter (fun p ↦ m₀ ≤ p.2))
    (fun p : ℕ × ℕ ↦ Finset.univ.filter (fun κ : (m₀ + (p.2 - m₀)).Partition ↦
      (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧ ofPartition κ ≤ ofPartition lam))
    (fun p κ ↦ (-1 : R) ^ (p.2 - m₀) * (petrieNumber k (ofPartition lam) (ofPartition κ) : R))
  rw [DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply, Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_of_ne (p := fun p ↦ m₀ ≤ p.2) fun p _ hne ↦ by
      by_contra hnot; exact hne (ite_eq_right hnot)]
  have hclean : ∀ p ∈ (Finset.antidiagonal N).filter (fun p ↦ m₀ ≤ p.2),
      (if m₀ ≤ p.2 then
        ∑ κ ∈ Finset.univ.filter (fun κ : (m₀ + (p.2 - m₀)).Partition ↦
            (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧
              ofPartition κ ≤ ofPartition lam),
          (-1 : R) ^ (p.2 - m₀) * (petrieNumber k (ofPartition lam) (ofPartition κ) : R)
      else 0) =
      ∑ κ ∈ Finset.univ.filter (fun κ : (m₀ + (p.2 - m₀)).Partition ↦
          (ofPartition κ).IsVerticalStrip (ofPartition μ) ∧
            ofPartition κ ≤ ofPartition lam),
        (-1 : R) ^ (p.2 - m₀) * (petrieNumber k (ofPartition lam) (ofPartition κ) : R) :=
    fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl hclean, hsigma]
  refine Finset.sum_bij (fun x _ ↦ ofPartition x.2) (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
    (fun κ hκ ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨_, hκ⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hvert, hle⟩ := (Finset.mem_filter.mp hκ).2
    exact Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr hle, hvert⟩
  · obtain ⟨hx1, _⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hy1, _⟩ := Finset.mem_sigma.mp hy
    obtain ⟨hx_sum, hx_m⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hy_sum, hy_m⟩ := Finset.mem_filter.mp hy1
    have hpx := Finset.mem_antidiagonal.mp hx_sum
    have hpy := Finset.mem_antidiagonal.mp hy_sum
    have hcard := congrArg YoungDiagram.card heq
    simp only [YoungDiagram.card_ofPartition] at hcard
    have h2 : x.1.2 = y.1.2 := by omega
    have h1 : x.1.1 = y.1.1 := by omega
    have hp : x.1 = y.1 := Prod.ext h1 h2
    rcases x with ⟨px, κx⟩; rcases y with ⟨py, κy⟩
    dsimp only at hp heq; subst hp
    exact Sigma.ext rfl (heq_of_eq (YoungDiagram.ofPartition_injective heq))
  · obtain ⟨hsub, hvert⟩ := Finset.mem_filter.mp hκ
    have hle1 : ofPartition μ ≤ κ := hvert.le
    have hle2 : κ ≤ ofPartition lam := YoungDiagram.mem_subdiagrams.mp hsub
    have hc1 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle1)
    have hc2 := Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle2)
    change (ofPartition μ).card ≤ κ.card at hc1
    change κ.card ≤ (ofPartition lam).card at hc2
    rw [YoungDiagram.card_ofPartition] at hc1
    rw [YoungDiagram.card_ofPartition] at hc2
    let p : ℕ × ℕ := (N - κ.card, κ.card)
    have hp : p ∈ (Finset.antidiagonal N).filter (fun p ↦ m₀ ≤ p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp [p]; omega), hc1⟩
    let κ' : (m₀ + (p.2 - m₀)).Partition := κ.toPartition (by dsimp [p]; omega)
    refine ⟨⟨p, κ'⟩, Finset.mem_sigma.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
      YoungDiagram.ofPartition_toPartition (by dsimp [p]; omega)⟩
    rw [YoungDiagram.ofPartition_toPartition]
    exact ⟨hvert, hle2⟩
  · obtain ⟨hx1, _⟩ := Finset.mem_sigma.mp hx
    have hm := (Finset.mem_filter.mp hx1).2
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]
    congr 2; omega

/-- **Schur-coefficient formula for $(e_n \circ p_k) s_\mu$** (`§7`): for $1 \le k$,
$\mu \vdash m_0$, and $\lambda \vdash m_0 + k n$,
$$[s_\lambda]\bigl((e_n \circ p_k) s_\mu\bigr) =
(-1)^n \sum_{\substack{\kappa \le \lambda \\ \kappa / \mu \text{ vert. strip}}}
(-1)^{|\kappa| - |\mu|} \mathrm{pet}_k(\lambda, \kappa).$$ -/
theorem schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber
    {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition)
    (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n)) lam =
      (-1 : R) ^ n *
        ∑ κ ∈ (ofPartition lam).subdiagrams.filter
            (fun κ ↦ κ.IsVerticalStrip (ofPartition μ)),
          (-1 : R) ^ (κ.card - (ofPartition μ).card) *
            (petrieNumber k (ofPartition lam) κ : R) := by
  rw [plethysmPsum_esymm_mul_schur_eq_coeff hk m₀ n μ, DirectSum.smul_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul,
    schurCoeff_coeff_seriesNegE_mul_seriesPetrie_mul_schur hk μ lam]

/-- Absorbed-sign variant of
`schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber`. -/
theorem schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber'
    {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition)
    (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n)) lam =
      ∑ κ ∈ (ofPartition lam).subdiagrams.filter
          (fun κ ↦ κ.IsVerticalStrip (ofPartition μ)),
        (-1 : R) ^ (κ.card - (ofPartition μ).card + n) *
          (petrieNumber k (ofPartition lam) κ : R) := by
  rw [schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber hk m₀ n μ lam,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← mul_assoc, ← pow_add, add_comm n]

private theorem of_cast {R : Type*} [CommSemiring R] {a b : ℕ} (hab : a = b)
    (f : stableSymmetricSubmodule R a) :
    (DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) a f : SymmetricFunction R) =
      DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) b (hab ▸ f) := by
  subst hab; rfl

/-- **Full graded Schur expansion of $(e_n \circ p_k) s_\mu$** in terms of vertical strips and
$k$-Petrie numbers. -/
theorem plethysmPsum_esymm_mul_schur_eq_sum_petrieNumber {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      ∑ lam : (m₀ + k * n).Partition,
        ((-1 : R) ^ n *
          ∑ κ ∈ (ofPartition lam).subdiagrams.filter
              (fun κ ↦ κ.IsVerticalStrip (ofPartition μ)),
            (-1 : R) ^ (κ.card - (ofPartition μ).card) *
              (petrieNumber k (ofPartition lam) κ : R)) •
          DirectSum.of _ (m₀ + k * n) (stableSchur R lam) := by
  have hhom : ∃ f : stableSymmetricSubmodule R (m₀ + k * n),
      plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) = DirectSum.of _ (m₀ + k * n) f := by
    rw [plethysmPsum_of, DirectSum.of_mul_of]
    exact ⟨_, of_cast (add_comm (k * n) m₀) _⟩
  obtain ⟨f, hf⟩ := hhom
  rw [hf]
  conv_lhs => rw [← (stableSchurBasis R (m₀ + k * n)).sum_repr f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [stableSchurBasis_apply, DirectSum.of_smul]
  congr 1
  have hrepr := schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber
    (R := R) hk m₀ n μ lam
  rw [hf, DirectSum.of_eq_same] at hrepr
  exact hrepr

end PlethysmPetrieBridge

/-! ### 4. $\omega$-Conjugation Lemma for Corollary (`§7`) -/

section OmegaConjugation

open TauCeti

/-- **Graded $\omega$-action on $(e_n \circ p_k) s_\mu$**:
$\omega\bigl((e_n \circ p_k) s_\mu\bigr) = (-1)^{n(k-1)} (h_n \circ p_k) s_{\mu'}$. -/
theorem omega_plethysmPsum_esymm_mul_schur {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) :
    SymmetricFunction.omega R
        (plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) =
      (-1 : R) ^ (n * (k - 1)) •
        (plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ.conjugate)) := by
  rw [map_mul, omega_plethysmPsum_of_stableEsymm hk n, SymmetricFunction.omega_of_stableSchur,
    smul_mul_assoc]

/-- **Unconditional $\omega$-formula for $(h_n \circ p_k) s_{\mu'}$**:
$(h_n \circ p_k) s_{\mu'} = (-1)^{n(k-1)} \omega\bigl((e_n \circ p_k) s_\mu\bigr)$. -/
theorem plethysmPsum_hsymm_mul_schur_conjugate {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (m₀ n : ℕ) (μ : m₀.Partition) :
    plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ.conjugate) =
      (-1 : R) ^ (n * (k - 1)) •
        SymmetricFunction.omega R
          (plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
            DirectSum.of _ m₀ (stableSchur R μ)) := by
  rw [omega_plethysmPsum_esymm_mul_schur hk m₀ n μ, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

/-- **Conditional $\omega$-conjugation rule** (`§7`, conjugate corollary): if
$(e_n \circ p_k) s_\mu = \sum_{\lambda} c(\lambda) s_\lambda$, then
$(h_n \circ p_k) s_{\mu'} = \sum_{\lambda} (-1)^{n(k-1)} c(\lambda) s_{\lambda'}$. -/
theorem plethysmPsum_hsymm_mul_schur_conjugate_of_eq_sum {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {m₀ n : ℕ} {μ : m₀.Partition}
    {c : (m₀ + k * n).Partition → R}
    (hc : plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      ∑ lam : (m₀ + k * n).Partition, c lam • DirectSum.of _ (m₀ + k * n) (stableSchur R lam)) :
    plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ.conjugate) =
      ∑ lam : (m₀ + k * n).Partition,
        ((-1 : R) ^ (n * (k - 1)) * c lam) •
          DirectSum.of _ (m₀ + k * n) (stableSchur R lam.conjugate) := by
  rw [plethysmPsum_hsymm_mul_schur_conjugate hk m₀ n μ, hc, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, SymmetricFunction.omega_of_stableSchur, smul_smul]

/-- **Conjugated $\omega$-rule for $(h_n \circ p_k) s_\mu$**: if
$(e_n \circ p_k) s_{\mu'} = \sum_{\lambda} c(\lambda) s_\lambda$, then
$(h_n \circ p_k) s_\mu = \sum_{\lambda} (-1)^{n(k-1)} c(\lambda) s_{\lambda'}$. -/
theorem plethysmPsum_hsymm_mul_schur_of_conjugate_eq_sum {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) {m₀ n : ℕ} {μ : m₀.Partition}
    {c : (m₀ + k * n).Partition → R}
    (hc : plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ.conjugate) =
      ∑ lam : (m₀ + k * n).Partition, c lam • DirectSum.of _ (m₀ + k * n) (stableSchur R lam)) :
    plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
        DirectSum.of _ m₀ (stableSchur R μ) =
      ∑ lam : (m₀ + k * n).Partition,
        ((-1 : R) ^ (n * (k - 1)) * c lam) •
          DirectSum.of _ (m₀ + k * n) (stableSchur R lam.conjugate) := by
  have h := plethysmPsum_hsymm_mul_schur_conjugate_of_eq_sum hk hc
  rwa [Nat.Partition.conjugate_conjugate] at h

/-- **Schur-coordinate $\omega$-conjugation**:
$[s_\lambda]\bigl((h_n \circ p_k) s_{\mu'}\bigr) =
(-1)^{n(k-1)} [s_{\lambda'}]\bigl((e_n \circ p_k) s_\mu\bigr)$. -/
theorem schurCoeff_plethysmPsum_hsymm_mul_schur_conjugate {R : Type*} [CommRing R]
    {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition) (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ.conjugate)) : SymmetricFunction R) (m₀ + k * n))
          lam =
      (-1 : R) ^ (n * (k - 1)) *
        (stableSchurBasis R (m₀ + k * n)).repr
          (((plethysmPsum R k hk (DirectSum.of _ n (stableEsymm R n)) *
            DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n))
            lam.conjugate := by
  rw [plethysmPsum_hsymm_mul_schur_conjugate hk m₀ n μ, DirectSum.smul_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, SymmetricFunction.omega_apply_degree,
    stableSchurBasis_repr_stableOmega]

/-- **Schur-coefficient formula for $(h_n \circ p_k) s_\mu$** in terms of vertical strips and
$k$-Petrie numbers of the conjugate shapes. -/
theorem schurCoeff_plethysmPsum_hsymm_mul_schur_eq_sum_verticalStrip_petrieNumber
    {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (m₀ n : ℕ) (μ : m₀.Partition)
    (lam : (m₀ + k * n).Partition) :
    (stableSchurBasis R (m₀ + k * n)).repr
        (((plethysmPsum R k hk (DirectSum.of _ n (stableHsymm R n)) *
          DirectSum.of _ m₀ (stableSchur R μ)) : SymmetricFunction R) (m₀ + k * n)) lam =
      (-1 : R) ^ (n * k) *
        ∑ κ ∈ (ofPartition lam.conjugate).subdiagrams.filter
            (fun κ ↦ κ.IsVerticalStrip (ofPartition μ.conjugate)),
          (-1 : R) ^ (κ.card - (ofPartition μ.conjugate).card) *
            (petrieNumber k (ofPartition lam.conjugate) κ : R) := by
  have h := schurCoeff_plethysmPsum_hsymm_mul_schur_conjugate (R := R) hk m₀ n μ.conjugate lam
  rw [Nat.Partition.conjugate_conjugate,
    schurCoeff_plethysmPsum_esymm_mul_schur_eq_sum_verticalStrip_petrieNumber hk m₀ n
      μ.conjugate lam.conjugate, ← mul_assoc, ← pow_add] at h
  have hexp : n * (k - 1) + n = n * k := by
    zify [hk]
    ring
  rwa [hexp] at h

end OmegaConjugation

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

open TauCeti

/-- Positive rim-hook transpose-duality and border-justification witness on `(2, 1) / ⊥`. -/
theorem rimHook_transpose_witness :
    let lam := YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
    lam.IsRimHook ⊥ ∧ lam.transpose.IsRimHook ⊥ ∧
      lam.rimHookHeight ⊥ + lam.transpose.rimHookHeight ⊥ + 1 = lam.card - (⊥ : YoungDiagram).card ∧
      IsLeftJustifiedStep ⊥ ⊥ lam ∧ IsTopJustifiedStep ⊥ ⊥ lam.transpose := by
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp
  have hrim : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).IsRimHook ⊥ :=
    YoungDiagram.isRimHook_singletonSecondRow_one_bot
  have htr : (YoungDiagram.ofPartition
      (TauCeti.Nat.Partition.singletonSecondRow 1)).transpose.IsRimHook ⊥ :=
    hbot_tr ▸ (isRimHook_transpose hrim)
  have hht := rimHookHeight_transpose_add hrim
  rw [hbot_tr] at hht
  have hlj : IsLeftJustifiedStep ⊥ ⊥
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) := by
    rw [isLeftJustifiedStep_def]
    exact ⟨le_rfl, hrim, rfl⟩
  have htj : IsTopJustifiedStep ⊥ ⊥
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).transpose := by
    have htr_step := (isTopJustifiedStep_transpose_iff ⊥ ⊥
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))).mpr hlj
    rwa [hbot_tr] at htr_step
  exact ⟨hrim, htr, hht, hlj, htj⟩

/-- Non-vacuity check on `plethysmPsum`: $(e_1 \circ p_2) s_\emptyset$ has Schur coefficient `1`
on `(2)` and `-1` on `(1, 1)` over `ℤ`. -/
theorem plethysmPsum_esymm_one_two_schur_coeffs :
    let prod := plethysmPsum ℤ 2 (by decide : 1 ≤ 2) (DirectSum.of _ 1 (stableEsymm ℤ 1)) *
      DirectSum.of _ 0 (stableSchur ℤ (default : (0 : ℕ).Partition))
    (stableSchurBasis ℤ (0 + 2 * 1)).repr (prod (0 + 2 * 1)) (Nat.Partition.indiscrete 2) = 1 ∧
      (stableSchurBasis ℤ (0 + 2 * 1)).repr (prod (0 + 2 * 1)) (TauCeti.Nat.Partition.ones 2) =
        -1 := by
  intro prod
  have hprod : prod = DirectSum.of _ 2 (stablePsum ℤ (by decide : 2 ≠ 0)) := by
    dsimp [prod]
    rw [stableSchur_partition_zero, TauCeti.SymmetricFunction.of_stableSymmetricOne, mul_one,
      show DirectSum.of (fun m ↦ stableSymmetricSubmodule ℤ m) 1 (stableEsymm ℤ 1) =
        DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) from
        congrArg (DirectSum.of _ 1) (stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
          simp [MvPolynomial.esymm_one, MvPolynomial.psum_one]),
      plethysmPsum_of_stablePsum]
  have hp2 : stablePsum ℤ (by decide : 2 ≠ 0) + stableSchur ℤ (TauCeti.Nat.Partition.ones 2) =
      stableSchur ℤ (Nat.Partition.indiscrete 2) := by
    refine stableSymmetricProj_injective (d := 2) le_rfl (Subtype.ext ?_)
    rw [map_add, Submodule.coe_add, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
      TauCeti.schurPoly_indiscrete, TauCeti.schurPoly_ones]
    have h1 := congrArg (fun x : PowerSeries (SymmetricFunction ℤ) ↦
        SymmetricFunction.specialization ℤ 2 (PowerSeries.coeff 1 x))
      (TauCeti.SymmetricFunction.seriesH_mul_seriesNegE (AlgHom.id ℤ (SymmetricFunction ℤ)))
    have h2 := congrArg (fun x : PowerSeries (SymmetricFunction ℤ) ↦
        SymmetricFunction.specialization ℤ 2 (PowerSeries.coeff 2 x))
      (TauCeti.SymmetricFunction.seriesH_mul_seriesNegE (AlgHom.id ℤ (SymmetricFunction ℤ)))
    rw [PowerSeries.coeff_one, ite_eq_right (by decide), map_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one] at h1
    rw [PowerSeries.coeff_one, ite_eq_right (by decide), map_zero, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [TauCeti.SymmetricFunction.coeff_seriesH,
      TauCeti.SymmetricFunction.coeff_seriesNegE, AlgHom.id_apply, Nat.sub_self, Nat.sub_zero,
      show (2 - 1 : ℕ) = 1 by rfl, pow_zero, pow_one, one_mul, map_add, map_mul,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableHsymm,
      coe_stableSymmetricProj_stableEsymm, MvPolynomial.hsymm_zero, MvPolynomial.esymm_zero,
      map_neg, map_one, map_pow] at h1 h2
    have he1 : MvPolynomial.esymm (Fin 2) ℤ 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
    have he2 : MvPolynomial.esymm (Fin 2) ℤ 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
      have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
      rw [MvPolynomial.esymm, hpow, Finset.sum_singleton, Fin.prod_univ_two]
    have hp2' : MvPolynomial.psum (Fin 2) ℤ 2 =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
      simp [MvPolynomial.psum, Fin.sum_univ_two]
    have hh1 : MvPolynomial.hsymm (Fin 2) ℤ 1 = MvPolynomial.esymm (Fin 2) ℤ 1 := by
      rw [← add_zero (MvPolynomial.esymm (Fin 2) ℤ 1), ← h1]
      ring
    have hh2 : MvPolynomial.hsymm (Fin 2) ℤ 2 =
        MvPolynomial.esymm (Fin 2) ℤ 1 * MvPolynomial.esymm (Fin 2) ℤ 1 -
          MvPolynomial.esymm (Fin 2) ℤ 2 := by
      rw [hh1] at h2
      rw [← add_zero (MvPolynomial.esymm (Fin 2) ℤ 1 * MvPolynomial.esymm (Fin 2) ℤ 1 -
        MvPolynomial.esymm (Fin 2) ℤ 2), ← h2]
      ring
    rw [hp2', hh2, he1, he2]
    ring
  have hne : Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hp
    have hcard := congrArg Multiset.card hp
    simp at hcard
  have h_eq : prod 2 + stableSchur ℤ (TauCeti.Nat.Partition.ones 2) =
      stableSchur ℤ (Nat.Partition.indiscrete 2) := by
    rw [hprod, DirectSum.of_eq_same, hp2]
  have hrepr : (stableSchurBasis ℤ 2).repr (prod 2) +
      (stableSchurBasis ℤ 2).repr (stableSchur ℤ (TauCeti.Nat.Partition.ones 2)) =
      (stableSchurBasis ℤ 2).repr (stableSchur ℤ (Nat.Partition.indiscrete 2)) := by
    rw [← map_add, h_eq]
  have h1 := congrArg (fun f : (2 : ℕ).Partition →₀ ℤ ↦ f (Nat.Partition.indiscrete 2)) hrepr
  have h2 := congrArg (fun f : (2 : ℕ).Partition →₀ ℤ ↦ f (TauCeti.Nat.Partition.ones 2)) hrepr
  dsimp only at h1 h2
  rw [Finsupp.add_apply, ← stableSchurBasis_apply, ← stableSchurBasis_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
    Finsupp.single_eq_same] at h1
  rw [Finsupp.add_apply, ← stableSchurBasis_apply, ← stableSchurBasis_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne.symm] at h2
  change (stableSchurBasis ℤ 2).repr (prod 2) (Nat.Partition.indiscrete 2) = 1 ∧
    (stableSchurBasis ℤ 2).repr (prod 2) (TauCeti.Nat.Partition.ones 2) = -1
  exact ⟨by omega, by omega⟩

end Witnesses

end Papers.arxiv_2509_16872

end
