module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18696.BlockEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse-Access Block Encoding (Appendix A Lemma 9, `lemma: As`)

This module formalizes Lemma 9 (`lemma: As`, `main.tex:299-302`, Gilyén–Su–Low–Wiebe 2019
Lemma 48) unconditionally under standard Lean axioms: given sparse row/column/entry oracle access
to an `s`-sparse matrix `A` with entry magnitudes `‖A i j‖ ≤ 1`, an explicit unitary `U_Lᴴ U_R`
block-encodes `A / s` exactly (and hence up to every additive error `ε ≥ 0`).

## Main definitions

* `Papers.«arxiv-2503.18696».SparseOracle`: sparse-access row/column/entry oracle for an
  `s`-sparse matrix `A`.

## Main results

* `Papers.«arxiv-2503.18696».exists_blockEncoding_sparse`: exact and `ε`-approximate block
  encoding of `A / s` (`lemma: As`, `main.tex:299-302`).
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Finset Complex

/-- Sparse oracle access to an `s`-sparse matrix `A : Matrix ι ι ℂ` with `‖A i j‖ ≤ 1`:
for each row `i`, `colIdx i : Fin s ↪ ι` lists `s` distinct columns containing all nonzero entries
of row `i`; for each column `j`, `rowIdx j : Fin s ↪ ι` lists `s` distinct rows containing all
nonzero entries of column `j`. -/
structure SparseOracle {ι : Type*} (s : ℕ) (A : Matrix ι ι ℂ) where
  /-- Positive sparsity parameter `s > 0`. -/
  s_pos : 0 < s
  /-- Entrywise magnitude bound `‖A i j‖ ≤ 1`. -/
  entry_norm_le : ∀ i j, ‖A i j‖ ≤ 1
  /-- Row-access oracle: `colIdx i k` is the `k`-th column listed for row `i`. -/
  colIdx : ι → Fin s ↪ ι
  /-- Column-access oracle: `rowIdx j ℓ` is the `ℓ`-th row listed for column `j`. -/
  rowIdx : ι → Fin s ↪ ι
  /-- Every nonzero entry `(i, j)` appears in `colIdx i`. -/
  col_complete : ∀ i j, A i j ≠ 0 → ∃ k : Fin s, colIdx i k = j
  /-- Every nonzero entry `(i, j)` appears in `rowIdx j`. -/
  row_complete : ∀ i j, A i j ≠ 0 → ∃ ℓ : Fin s, rowIdx j ℓ = i

/-- Extending an injection `f : Fin s ↪ ι` on a finite type `ι` to a permutation of `ι` (using
a fixed embedding `base : Fin s ↪ ι`). -/
private noncomputable def extendInjToPerm {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (base : Fin s ↪ ι) (f : Fin s ↪ ι) : Equiv.Perm ι := by
  classical
  have hcard : Fintype.card {x : ι // x ∉ Set.range base} =
      Fintype.card {x : ι // x ∉ Set.range f} := by
    have h1 : Fintype.card {x : ι // x ∈ Set.range base} = s := by
      rw [Set.card_range_of_injective base.injective, Fintype.card_fin]
    have h2 : Fintype.card {x : ι // x ∈ Set.range f} = s := by
      rw [Set.card_range_of_injective f.injective, Fintype.card_fin]
    have hc1 := Fintype.card_subtype_compl (fun x : ι ↦ x ∈ Set.range base)
    have hc2 := Fintype.card_subtype_compl (fun x : ι ↦ x ∈ Set.range f)
    omega
  let eCompl : {x : ι // x ∉ Set.range base} ≃ {x : ι // x ∉ Set.range f} :=
    Fintype.equivOfCardEq hcard
  let eRange : {x : ι // x ∈ Set.range base} ≃ {x : ι // x ∈ Set.range f} :=
    (Equiv.ofInjective base base.injective).symm.trans (Equiv.ofInjective f f.injective)
  exact (Equiv.sumCompl (· ∈ Set.range base)).symm.trans
    ((Equiv.sumCongr eRange eCompl).trans (Equiv.sumCompl (· ∈ Set.range f)))

private theorem extendInjToPerm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (base : Fin s ↪ ι) (f : Fin s ↪ ι) (k : Fin s) :
    extendInjToPerm base f (base k) = f k := by
  classical
  dsimp [extendInjToPerm]
  have hmem : base k ∈ Set.range base := ⟨k, rfl⟩
  simp [Equiv.sumCompl_symm_apply_of_pos hmem]

/-- Controlled entry-rotation unitary on `Bool × (ι × ι)` rotating
`|0⟩ ↦ star (A i j) |0⟩ + √(1 - |A i j|²)|1⟩`. -/
private noncomputable def entryRotUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
  let rot (a : ℂ) (ha : ‖a‖ ≤ 1) : Matrix.unitaryGroup Bool ℂ :=
    let r : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    ⟨Matrix.of fun b c ↦ match b, c with
      | false, false => star a
      | false, true  => -(r : ℂ)
      | true,  false => (r : ℂ)
      | true,  true  => a, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext b c
      have hr : (r : ℂ) * (r : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a])]
      have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast
      have haa' : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, haa]
      cases b <;> cases c <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Fintype.sum_bool,
          Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
      · rw [← Complex.star_def, haa, hr]; push_cast; simp
      · simp; ring
      · simp; ring
      · have hrn : (-(r : ℂ)) * (-(r : ℂ)) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [neg_mul_neg, hr]
        rw [← Complex.star_def, haa', hrn]; push_cast; simp⟩
  let e : Bool × (ι × ι) ≃ (ι × ι) × Bool := Equiv.prodComm Bool (ι × ι)
  unitaryReindex e (selectUnitary fun p : ι × ι ↦ rot (A p.1 p.2) (hA p.1 p.2))

private theorem controlledPerm_col {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hs : 0 < s) (i₀ : ι) (base : Fin s ↪ ι) (idx : ι → Fin s ↪ ι)
    (prepS : Matrix.unitaryGroup ι ℂ)
    (hprep : ∀ x, prepS.1 x i₀ =
      if x ∈ Set.range base then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0) :
    let O : Matrix.unitaryGroup (ι × ι) ℂ :=
      unitaryReindex (Equiv.prodComm ι ι)
        (selectUnitary fun y : ι ↦ permUnitary (extendInjToPerm base (idx y)))
    let M : Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
      unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ) O *
        unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ)
          (unitaryKronecker prepS (1 : Matrix.unitaryGroup ι ℂ))
    ∀ b r c j,
      M.1 (b, (r, c)) (false, (i₀, j)) =
        if b = false ∧ c = j ∧ ∃ ℓ : Fin s, idx j ℓ = r
        then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0 := by
  intro O M b r c j
  have _ := hs
  simp only [M, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type,
    unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, one_mul]
    by_cases hbf : b = false
    · subst hbf
      by_cases hcj : c = j
      · subst hcj
        simp only [↓reduceIte, one_mul, true_and]
        let x₀ := (extendInjToPerm base (idx c)).symm r
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single c]
          · simp only [O, unitaryReindex_apply, Equiv.prodComm_apply, selectUnitary_apply,
              permUnitary_apply, x₀, ↓reduceIte, mul_one, hprep]
            have hiff : (extendInjToPerm base (idx c)).symm r ∈ Set.range base ↔
                ∃ ℓ : Fin s, idx c ℓ = r := by
              constructor
              · rintro ⟨ℓ, hℓ⟩
                refine ⟨ℓ, ?_⟩
                have h1 := congr_arg (extendInjToPerm base (idx c)) hℓ
                rw [extendInjToPerm_apply, Equiv.apply_symm_apply] at h1
                exact h1
              · rintro ⟨ℓ, hℓ⟩
                refine ⟨ℓ, ?_⟩
                rw [Equiv.eq_symm_apply, extendInjToPerm_apply, hℓ]
            by_cases hex : ∃ ℓ : Fin s, idx c ℓ = r
            · simp [hex, hiff.mpr hex]
            · simp [hex, hiff.not.mpr hex]
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro x _ hx
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y = c
          · subst hy
            have hne : extendInjToPerm base (idx y) x ≠ r := by
              intro heq; apply hx; exact (Equiv.eq_symm_apply _).mpr heq
            simp [O, unitaryReindex_apply, Equiv.prodComm_apply, selectUnitary_apply,
              permUnitary_apply, hne]
          · simp [hy]
        · intro h; exact absurd (Finset.mem_univ x₀) h
      · simp only [hcj, ↓reduceIte, false_and, true_and]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y = j
        · subst hy
          simp [O, unitaryReindex_apply, Equiv.prodComm_apply, selectUnitary_apply, hcj]
        · simp [hy]
    · simp [hbf]
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Lemma 9 (`lemma: As`, `main.tex:299-302`, GSLW19 Lemma 48): given sparse oracle access to an
`s`-sparse `n × n` matrix `A` with `‖A i j‖ ≤ 1`, there is an explicit unitary `U_Lᴴ U_R` built
from the row, column, and entry oracles that is an exact (hence `ε`-approximate for every `ε ≥ 0`)
block encoding of `A / s`. -/
theorem exists_blockEncoding_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} {A : Matrix ι ι ℂ} (oracle : SparseOracle s A) (i₀ : ι)
    (base : Fin s ↪ ι) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ U : Matrix.unitaryGroup ((Bool × ι) × ι) ℂ,
      IsExactBlockEncoding (false, i₀) U (((s : ℝ) : ℂ)⁻¹ • A) ∧
      IsBlockEncoding 1 ε (false, i₀) U (((s : ℝ) : ℂ)⁻¹ • A) := by
  let uS : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun x ↦ if x ∈ Set.range base then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0
  have huS : ‖uS‖ = 1 := by
    have hsq : ‖uS‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr oracle.s_pos
      have hcard : (Finset.univ.filter fun x : ι ↦ x ∈ Set.range base).card = s := by
        have h1 : (Finset.univ.filter fun x : ι ↦ x ∈ Set.range base) =
            Finset.univ.image base := by
          ext x; simp
        rw [h1, Finset.card_image_of_injective _ base.injective, Finset.card_fin]
      trans (∑ x ∈ Finset.univ.filter (fun x : ι ↦ x ∈ Set.range base), ((s : ℝ)⁻¹))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ Set.range base
        · simp [uS, hx, Real.sq_sqrt hspos.le]
        · simp [uS, hx]
      · rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hspos.ne']
    nlinarith [norm_nonneg uS]
  let prepS : Matrix.unitaryGroup ι ℂ := statePrepUnitary i₀ uS huS
  have hprep : ∀ x, prepS.1 x i₀ =
      if x ∈ Set.range base then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0 :=
    fun x ↦ statePrepUnitary_col i₀ uS huS x
  let O_c : Matrix.unitaryGroup (ι × ι) ℂ :=
    unitaryReindex (Equiv.prodComm ι ι)
      (selectUnitary fun j : ι ↦ permUnitary (extendInjToPerm base (oracle.rowIdx j)))
  let O_r : Matrix.unitaryGroup (ι × ι) ℂ :=
    unitaryReindex (Equiv.prodComm ι ι)
      (selectUnitary fun i : ι ↦ permUnitary (extendInjToPerm base (oracle.colIdx i)))
  let U_R : Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
    unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ) O_c *
      unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ)
        (unitaryKronecker prepS (1 : Matrix.unitaryGroup ι ℂ))
  let sw : Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
    unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ) (swapUnitary ι)
  let U_Or : Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
    unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ) O_r *
      unitaryKronecker (1 : Matrix.unitaryGroup Bool ℂ)
        (unitaryKronecker prepS (1 : Matrix.unitaryGroup ι ℂ))
  let U_L : Matrix.unitaryGroup (Bool × (ι × ι)) ℂ :=
    entryRotUnitary A oracle.entry_norm_le * (sw * U_Or)
  let U_comb : Matrix.unitaryGroup ((Bool × ι) × ι) ℂ :=
    unitaryReindex (Equiv.prodAssoc Bool ι ι) (star U_L * U_R)
  have hUR_col := controlledPerm_col oracle.s_pos i₀ base oracle.rowIdx prepS hprep
  have hOr_col := controlledPerm_col oracle.s_pos i₀ base oracle.colIdx prepS hprep
  have hUL_col : ∀ r c i,
      U_L.1 (false, (r, c)) (false, (i₀, i)) =
        if r = i ∧ ∃ k : Fin s, oracle.colIdx i k = c
        then star (A i c) * ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0 := by
    intro r c i
    have hpre : ∀ b' r' c',
        (sw * U_Or).1 (b', (r', c')) (false, (i₀, i)) =
        if b' = false ∧ r' = i ∧ ∃ k : Fin s, oracle.colIdx i k = c'
        then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0 := by
      intro b' r' c'
      simp only [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single c']
        · rw [Finset.sum_eq_single r']
          · simp only [sw, unitaryKronecker_apply, Submonoid.coe_one, Matrix.one_apply,
              swapUnitary_apply, ↓reduceIte, and_self, one_mul]
            exact hOr_col b' c' r' i
          · intro d _ hd
            simp [sw, unitaryKronecker_apply, swapUnitary_apply, hd]
          · intro h; exact absurd (Finset.mem_univ r') h
        · intro a _ ha
          exact Finset.sum_eq_zero fun d _ ↦ by
            simp [sw, unitaryKronecker_apply, swapUnitary_apply, ha]
        · intro h; exact absurd (Finset.mem_univ c') h
      · intro b'' _ hb''
        exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦ by
          simp [sw, unitaryKronecker_apply, Ne.symm hb'']
      · intro h; exact absurd (Finset.mem_univ b') h
    rw [show U_L.1 = (entryRotUnitary A oracle.entry_norm_le).1 * (sw * U_Or).1 from rfl]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · rw [hpre false r c]
          simp only [entryRotUnitary, unitaryReindex_apply, Equiv.prodComm_apply,
            selectUnitary_apply, Matrix.of_apply, ↓reduceIte, true_and]
          by_cases hri : r = i ∧ ∃ k : Fin s, oracle.colIdx i k = c
          · simp [hri]
          · simp [hri]
        · intro c' _ hc'
          simp [entryRotUnitary, unitaryReindex_apply, Equiv.prodComm_apply,
            selectUnitary_apply, Ne.symm hc']
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro r' _ hr'
        exact Finset.sum_eq_zero fun c' _ ↦ by
          simp [entryRotUnitary, unitaryReindex_apply, Equiv.prodComm_apply,
            selectUnitary_apply, Ne.symm hr']
      · intro h; exact absurd (Finset.mem_univ r) h
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun c' _ ↦ by
        rw [hpre b' r' c']
        simp [hb']
    · intro h; exact absurd (Finset.mem_univ false) h
  have hexact : IsExactBlockEncoding (false, i₀) U_comb (((s : ℝ) : ℂ)⁻¹ • A) := by
    refine isExactBlockEncoding_of_entry_eq fun i j ↦ ?_
    simp only [U_comb, unitaryReindex_apply, Equiv.prodAssoc_apply,
      Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.star_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [hUL_col i j i, hUR_col false i j j]
          have hinv : star ((Real.sqrt s : ℝ) : ℂ)⁻¹ * ((Real.sqrt s : ℝ) : ℂ)⁻¹ =
              ((s : ℝ) : ℂ)⁻¹ := by
            rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (Nat.cast_nonneg s)]
          by_cases hA0 : A i j = 0
          · simp only [hA0, star_zero, zero_mul, mul_zero, ite_self]
          · have hc := oracle.col_complete i j hA0
            have hr := oracle.row_complete i j hA0
            simp only [hc, hr, and_self, ↓reduceIte, star_mul', star_star]
            calc
              A i j * star ((Real.sqrt s : ℝ) : ℂ)⁻¹ * ((Real.sqrt s : ℝ) : ℂ)⁻¹
                  = (star ((Real.sqrt s : ℝ) : ℂ)⁻¹ * ((Real.sqrt s : ℝ) : ℂ)⁻¹) * A i j := by
                    ring
              _ = ((s : ℝ) : ℂ)⁻¹ * A i j := by rw [hinv]
        · intro c _ hc
          rw [hUR_col false i c j]
          simp [hc]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro r _ hr
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [hUL_col r c i]
          simp [hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [hUR_col b r c j]
        simp [hb]
    · intro h; exact absurd (Finset.mem_univ false) h
  exact ⟨U_comb, hexact, hexact.to_isBlockEncoding_eps hε⟩

end Papers.arxiv_2503_18696
