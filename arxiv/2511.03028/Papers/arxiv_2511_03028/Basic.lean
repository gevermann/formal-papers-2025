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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2511_03028.Defs

import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Basic Properties of Standardized Abelian Cayley Graphs (`arXiv:2511.03028`)

Establishes the fundamental structural properties of standardized Abelian Cayley graphs (SACGs)
defined by integer Heuberger matrices under standard Lean axioms:

- Column span and loop characterization (`mem_colSpan_iff`, `sacgLoop_iff`,
  `sacgLoop_iff_exists_coeff`) and chromatic number lower bounds (`two_le_sacgChromaticNumber`,
  `three_le_sacgChromaticNumber`, `sacgChromaticNumber_eq_three_of_le_three`).
- Graph isomorphism operations (`sacgIso_permCols`, `sacgIso_negCol`, `sacgIso_addColMul`,
  `sacgIso_deleteRedundantCol`, `sacgIso_permRows`, `sacgIso_negRow`), unimodular column
  operations (`sacgIso_mul_unimodular`), and signed permutation row operations
  (`sacgIso_signedPerm_mul`, `sacgIso_signedPerm_mul_unimodular`).
- Graph homomorphism operations (`sacgHom_of_colSpan_le`, `sacgHom_divCol`,
  `sacgHom_of_signedRowMerge`, `sacgHom_collapseTopTwo`, `sacgHom_collapseRows`,
  `sacgHom_appendCol`, `sacgHom_appendZeroRow`).
- Zero-row deletion invariance (`sacgChromaticNumber_deleteZeroRow`).
- Bipartiteness characterization via even column sums (`sacgBipartite_iff_even_colSum`).
- Tomato Cage Theorem for `m × 1` matrices (`tomato_cage_theorem`).
- Chromatic number of `1 × r` Heuberger matrices (`one_by_r_sacg_chromaticNumber`).

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Lemma 1.3 (`lem:loops`), Lemma 1.4 (`lem:isomorphisms`),
  Lemma 1.6 (`lem:homomorphisms`), Lemma 1.7 (`lem:delete-zero-row`), Lemma 1.8 (bipartiteness),
  Theorem 1.9 (`thm:tomato`), Lemma 2.1 (`1 × r`).
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Private Helpers for Column Spans and Quotient Group Maps -/

private lemma col_mem_colSpan {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    (fun i => M i j) ∈ colSpan M := by
  rw [colSpan_def]
  exact AddSubgroup.subset_closure ⟨j, rfl⟩

private lemma colSpan_le_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (H : AddSubgroup (Fin m → ℤ)) :
    colSpan M ≤ H ↔ ∀ j : Fin r, (fun i => M i j) ∈ H := by
  rw [colSpan_def, AddSubgroup.closure_le]
  constructor
  · intro h j; exact h ⟨j, rfl⟩
  · rintro h _ ⟨j, rfl⟩; exact h j

private lemma sacgMk_eq_zero_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (v : Fin m → ℤ) :
    sacgMk M v = 0 ↔ v ∈ colSpan M := by
  rw [sacgMk_def]
  exact QuotientAddGroup.eq_zero_iff v

private lemma sacgHom_of_addMonoidHom {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (φ : (Fin m₁ → ℤ) →+ (Fin m₂ → ℤ))
    (hcol : ∀ v ∈ colSpan M₁, φ v ∈ colSpan M₂)
    (hgen : ∀ i : Fin m₁, ∃ j : Fin m₂,
      φ (Pi.single i 1) = Pi.single j 1 ∨ φ (Pi.single i 1) = -Pi.single j 1) :
    SACGHom M₁ M₂ := by
  have hle : colSpan M₁ ≤ (colSpan M₂).comap φ := fun v hv => hcol v hv
  let f : SACGGroup M₁ →+ SACGGroup M₂ := QuotientAddGroup.map (colSpan M₁) (colSpan M₂) φ hle
  have hf_mk : ∀ v, f (sacgMk M₁ v) = sacgMk M₂ (φ v) := fun v => by
    rw [sacgMk_def, sacgMk_def]
    rfl
  rw [sacgHom_iff]
  refine ⟨f, ?_⟩
  rw [cayleyHom_iff]
  intro u v huv
  rw [sacgGenSet_mem_iff] at huv ⊢
  rw [← map_sub]
  rcases huv with ⟨i, h | h⟩
  · rcases hgen i with ⟨j, hj | hj⟩
    · exact ⟨j, Or.inl (by rw [h, hf_mk, hj])⟩
    · exact ⟨j, Or.inr (by rw [h, hf_mk, hj, map_neg])⟩
  · rcases hgen i with ⟨j, hj | hj⟩
    · exact ⟨j, Or.inr (by rw [h, map_neg, hf_mk, hj])⟩
    · exact ⟨j, Or.inl (by rw [h, map_neg, hf_mk, hj, map_neg, neg_neg])⟩

private lemma sacgIso_of_addEquiv {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (φ : (Fin m₁ → ℤ) ≃+ (Fin m₂ → ℤ))
    (hcol : ∀ v, v ∈ colSpan M₁ ↔ φ v ∈ colSpan M₂)
    (hgen : ∀ i : Fin m₁, ∃ j : Fin m₂,
      φ (Pi.single i 1) = Pi.single j 1 ∨ φ (Pi.single i 1) = -Pi.single j 1)
    (hgen' : ∀ j : Fin m₂, ∃ i : Fin m₁,
      φ.symm (Pi.single j 1) = Pi.single i 1 ∨ φ.symm (Pi.single j 1) = -Pi.single i 1) :
    SACGIso M₁ M₂ := by
  have hmap : AddSubgroup.map φ.toAddMonoidHom (colSpan M₁) = colSpan M₂ := by
    ext w
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hcol v).mp hv
    · intro hw
      refine ⟨φ.symm w, (hcol (φ.symm w)).mpr ?_, φ.apply_symm_apply w⟩
      simpa using hw
  let e : SACGGroup M₁ ≃+ SACGGroup M₂ :=
    QuotientAddGroup.congr (colSpan M₁) (colSpan M₂) φ hmap
  have he_mk : ∀ v, e (sacgMk M₁ v) = sacgMk M₂ (φ v) := fun v => by
    rw [sacgMk_def, sacgMk_def]
    rfl
  have he_symm_mk : ∀ w, e.symm (sacgMk M₂ w) = sacgMk M₁ (φ.symm w) := fun w => by
    apply e.injective
    rw [e.apply_symm_apply, he_mk, φ.apply_symm_apply]
  rw [sacgIso_iff]
  refine ⟨e.toEquiv, ?_⟩
  rw [cayleyIso_iff]
  intro u v
  change v - u ∈ sacgGenSet M₁ ↔ e v - e u ∈ sacgGenSet M₂
  rw [← map_sub, sacgGenSet_mem_iff, sacgGenSet_mem_iff]
  constructor
  · rintro ⟨i, h | h⟩
    · rcases hgen i with ⟨j, hj | hj⟩
      · exact ⟨j, Or.inl (by rw [h, he_mk, hj])⟩
      · exact ⟨j, Or.inr (by rw [h, he_mk, hj, map_neg])⟩
    · rcases hgen i with ⟨j, hj | hj⟩
      · exact ⟨j, Or.inr (by rw [h, map_neg, he_mk, hj])⟩
      · exact ⟨j, Or.inl (by rw [h, map_neg, he_mk, hj, map_neg, neg_neg])⟩
  · rintro ⟨j, h | h⟩
    · have h' : v - u = e.symm (sacgMk M₂ (Pi.single j 1)) := by
        rw [← h, e.symm_apply_apply]
      rcases hgen' j with ⟨i, hi | hi⟩
      · exact ⟨i, Or.inl (by rw [h', he_symm_mk, hi])⟩
      · exact ⟨i, Or.inr (by rw [h', he_symm_mk, hi, map_neg])⟩
    · have h' : v - u = -e.symm (sacgMk M₂ (Pi.single j 1)) := by
        rw [← map_neg, ← h, e.symm_apply_apply]
      rcases hgen' j with ⟨i, hi | hi⟩
      · exact ⟨i, Or.inr (by rw [h', he_symm_mk, hi])⟩
      · exact ⟨i, Or.inl (by rw [h', he_symm_mk, hi, map_neg, neg_neg])⟩

/-! ### Section 1: Column Span, Loop Characterization, and Chromatic Lower Bounds -/

/-- A vector `v : Fin m → ℤ` lies in `colSpan M` iff it is an integer linear combination of the
columns of `M`. -/
theorem mem_colSpan_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (v : Fin m → ℤ) :
    v ∈ colSpan M ↔ ∃ c : Fin r → ℤ, ∀ i, v i = ∑ j, c j * M i j := by
  constructor
  · intro hv
    let S : AddSubgroup (Fin m → ℤ) :=
      { carrier := { w | ∃ c : Fin r → ℤ, ∀ i, w i = ∑ j, c j * M i j }
        zero_mem' := ⟨0, fun i => by simp⟩
        add_mem' := by
          rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
          refine ⟨ca + cb, fun i => ?_⟩
          simp [ha i, hb i, add_mul, Finset.sum_add_distrib]
        neg_mem' := by
          rintro a ⟨ca, ha⟩
          refine ⟨-ca, fun i => ?_⟩
          simp [ha i, Finset.sum_neg_distrib] }
    have hle : colSpan M ≤ S := (colSpan_le_iff M S).mpr fun j₀ =>
      ⟨Pi.single j₀ 1, fun i => by simp [Pi.single_apply]⟩
    exact hle hv
  · rintro ⟨c, hc⟩
    have hv : v = ∑ j : Fin r, c j • (fun i => M i j) := by
      ext i
      rw [hc i, Finset.sum_apply]
      simp
    rw [hv]
    exact AddSubgroup.sum_mem _ fun j _ =>
      AddSubgroup.zsmul_mem _ (col_mem_colSpan M j) (c j)

/-- A standardized Abelian Cayley graph `M^{SACG}` has a loop iff some standard basis vector
`e_i` lies in `colSpan M`. -/
theorem sacgLoop_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGLoop M ↔ ∃ i : Fin m, Pi.single i (1 : ℤ) ∈ colSpan M := by
  rw [sacgLoop_iff_mem, sacgGenSet_mem_iff]
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨i, (sacgMk_eq_zero_iff M _).mp h.symm⟩
    · exact ⟨i, (sacgMk_eq_zero_iff M _).mp (neg_eq_zero.mp h.symm)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Or.inl ((sacgMk_eq_zero_iff M _).mpr hi).symm⟩

/-- Loop characterization in terms of explicit integer column coefficients. -/
theorem sacgLoop_iff_exists_coeff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGLoop M ↔
      ∃ (i : Fin m) (c : Fin r → ℤ), ∀ k, (∑ j, c j * M k j) = if k = i then 1 else 0 := by
  rw [sacgLoop_iff]
  constructor
  · rintro ⟨i, hi⟩
    rcases (mem_colSpan_iff M _).mp hi with ⟨c, hc⟩
    refine ⟨i, c, fun k => ?_⟩
    simpa [Pi.single_apply] using (hc k).symm
  · rintro ⟨i, c, hc⟩
    refine ⟨i, (mem_colSpan_iff M _).mpr ⟨c, fun k => ?_⟩⟩
    simpa [Pi.single_apply] using (hc k).symm

/-- Every SACG with at least one row has chromatic number at least `2`. -/
theorem two_le_sacgChromaticNumber {m r : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin r) ℤ) :
    2 ≤ SACGChromaticNumber M := by
  rw [sacgChromaticNumber_def, cayleyChromaticNumber_def]
  refine le_iInf₂ fun n hn => ?_
  rw [cayleyColorable_iff] at hn
  rcases hn with ⟨c, hc⟩
  let g : SACGGroup M := sacgMk M (Pi.single ⟨0, hm⟩ 1)
  have hadj : g - 0 ∈ sacgGenSet M := by
    rw [sub_zero, sacgGenSet_mem_iff]
    exact ⟨⟨0, hm⟩, Or.inl rfl⟩
  have hne : c 0 ≠ c g := hc 0 g hadj
  have h2 : 2 ≤ n := by
    by_contra hlt
    have h0 := (c 0).isLt
    have h1 := (c g).isLt
    exact hne (Fin.ext (by omega))
  exact_mod_cast h2

/-- Every non-bipartite SACG with at least one row has chromatic number at least `3`. -/
theorem three_le_sacgChromaticNumber {m r : ℕ} (hm : 0 < m) {M : Matrix (Fin m) (Fin r) ℤ}
    (hnb : ¬ SACGBipartite M) : 3 ≤ SACGChromaticNumber M := by
  rw [sacgChromaticNumber_def, cayleyChromaticNumber_def]
  refine le_iInf₂ fun n hn => ?_
  have h2 : (2 : ℕ∞) ≤ n :=
    le_trans (two_le_sacgChromaticNumber hm M) (sacgChromaticNumber_le_iff.mpr hn)
  have h2n : 2 ≤ n := by exact_mod_cast h2
  have hne2 : n ≠ 2 := by
    rintro rfl
    exact hnb ((sacgBipartite_iff_colorable M).mpr hn)
  have h3n : 3 ≤ n := by omega
  exact_mod_cast h3n

/-- A non-bipartite SACG with at least one row and chromatic number at most `3` has chromatic
number equal to `3`. -/
theorem sacgChromaticNumber_eq_three_of_le_three {m r : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin r) ℤ} (hnb : ¬ SACGBipartite M)
    (hle : SACGChromaticNumber M ≤ 3) : SACGChromaticNumber M = 3 :=
  le_antisymm hle (three_le_sacgChromaticNumber hm hnb)

/-! ### Section 2: Isomorphisms, Unimodular and Signed-Permutation Actions -/

/-- Equal column spans induce an isomorphism of the associated SACGs. -/
theorem sacgIso_of_colSpan_eq {m r₁ r₂ : ℕ}
    {M₁ : Matrix (Fin m) (Fin r₁) ℤ} {M₂ : Matrix (Fin m) (Fin r₂) ℤ}
    (h : colSpan M₁ = colSpan M₂) : SACGIso M₁ M₂ :=
  sacgIso_of_addEquiv (AddEquiv.refl _) (fun v => by simp [h])
    (fun i => ⟨i, Or.inl rfl⟩) (fun i => ⟨i, Or.inl rfl⟩)

/-- Permuting columns preserves the column span. -/
theorem colSpan_permCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (σ : Equiv.Perm (Fin r)) :
    colSpan M = colSpan (M.submatrix id σ) := by
  apply le_antisymm
  · rw [colSpan_le_iff]
    intro j
    have h : (fun i => M i j) = fun i => (M.submatrix id σ) i (σ.symm j) := by
      ext i; simp
    rw [h]
    exact col_mem_colSpan _ (σ.symm j)
  · rw [colSpan_le_iff]
    intro j
    exact col_mem_colSpan M (σ j)

/-- Permuting columns induces a SACG isomorphism. -/
theorem sacgIso_permCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (σ : Equiv.Perm (Fin r)) :
    SACGIso M (M.submatrix id σ) :=
  sacgIso_of_colSpan_eq (colSpan_permCols M σ)

/-- Negating a single column preserves the column span. -/
theorem colSpan_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₀ : Fin r) :
    colSpan M = colSpan (Matrix.of fun i j => if j = j₀ then -M i j else M i j) := by
  let M' : Matrix (Fin m) (Fin r) ℤ := Matrix.of fun i j => if j = j₀ then -M i j else M i j
  apply le_antisymm
  · rw [colSpan_le_iff]
    intro j
    by_cases hj : j = j₀
    · subst hj
      have h : (fun i => M i j) = -(fun i => M' i j) := by ext i; simp [M']
      rw [h]
      exact neg_mem (col_mem_colSpan M' j)
    · have h : (fun i => M i j) = fun i => M' i j := by ext i; simp [M', hj]
      rw [h]
      exact col_mem_colSpan M' j
  · rw [colSpan_le_iff]
    intro j
    by_cases hj : j = j₀
    · subst hj
      have h : (fun i => M' i j) = -(fun i => M i j) := by ext i; simp [M']
      rw [h]
      exact neg_mem (col_mem_colSpan M j)
    · have h : (fun i => M' i j) = fun i => M i j := by ext i; simp [M', hj]
      rw [h]
      exact col_mem_colSpan M j

/-- Negating a single column induces a SACG isomorphism. -/
theorem sacgIso_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₀ : Fin r) :
    SACGIso M (Matrix.of fun i j => if j = j₀ then -M i j else M i j) :=
  sacgIso_of_colSpan_eq (colSpan_negCol M j₀)

/-- Adding an integer multiple of column `i` to column `j` (`i ≠ j`) preserves the column span. -/
theorem colSpan_addColMul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {i j : Fin r} (hij : i ≠ j) (a : ℤ) :
    colSpan M = colSpan (Matrix.of fun k l => if l = j then M k j + a * M k i else M k l) := by
  let M' : Matrix (Fin m) (Fin r) ℤ :=
    Matrix.of fun k l => if l = j then M k j + a * M k i else M k l
  apply le_antisymm
  · rw [colSpan_le_iff]
    intro l
    by_cases hl : l = j
    · subst hl
      have hj : (fun k => M k l) = (fun k => M' k l) + (-a) • (fun k => M' k i) := by
        ext k
        simp only [M', Matrix.of_apply, ↓reduceIte, hij, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [hj]
      exact add_mem (col_mem_colSpan M' l) (AddSubgroup.zsmul_mem _ (col_mem_colSpan M' i) (-a))
    · have h : (fun k => M k l) = fun k => M' k l := by ext k; simp [M', hl]
      rw [h]
      exact col_mem_colSpan M' l
  · rw [colSpan_le_iff]
    intro l
    by_cases hl : l = j
    · subst hl
      have hj : (fun k => M' k l) = (fun k => M k l) + a • (fun k => M k i) := by
        ext k
        simp [M']
      rw [hj]
      exact add_mem (col_mem_colSpan M l) (AddSubgroup.zsmul_mem _ (col_mem_colSpan M i) a)
    · have h : (fun k => M' k l) = fun k => M k l := by ext k; simp [M', hl]
      rw [h]
      exact col_mem_colSpan M l

/-- Adding an integer multiple of column `i` to column `j` (`i ≠ j`) induces a SACG isomorphism. -/
theorem sacgIso_addColMul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {i j : Fin r} (hij : i ≠ j) (a : ℤ) :
    SACGIso M (Matrix.of fun k l => if l = j then M k j + a * M k i else M k l) :=
  sacgIso_of_colSpan_eq (colSpan_addColMul M hij a)

/-- Deleting a column that lies in the `ℤ`-span of the remaining columns preserves `colSpan`. -/
theorem colSpan_deleteRedundantCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hred : (fun i => M i j₀) ∈ colSpan (M.submatrix id j₀.succAbove)) :
    colSpan M = colSpan (M.submatrix id j₀.succAbove) := by
  apply le_antisymm
  · rw [colSpan_le_iff]
    intro j
    by_cases hj : j = j₀
    · subst hj; exact hred
    · rcases Fin.exists_succAbove_eq hj with ⟨k, rfl⟩
      exact col_mem_colSpan (M.submatrix id j₀.succAbove) k
  · rw [colSpan_le_iff]
    intro k
    exact col_mem_colSpan M (j₀.succAbove k)

/-- Deleting a column in the `ℤ`-span of the remaining columns induces a SACG isomorphism. -/
theorem sacgIso_deleteRedundantCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hred : (fun i => M i j₀) ∈ colSpan (M.submatrix id j₀.succAbove)) :
    SACGIso M (M.submatrix id j₀.succAbove) :=
  sacgIso_of_colSpan_eq (colSpan_deleteRedundantCol M j₀ hred)

/-- Right multiplication by any integer matrix cannot increase the column span. -/
theorem colSpan_mul_le {m r s : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (A : Matrix (Fin r) (Fin s) ℤ) : colSpan (M * A) ≤ colSpan M := by
  rw [colSpan_le_iff]
  intro j
  rw [mem_colSpan_iff]
  exact ⟨fun k => A k j, fun i => by simp [Matrix.mul_apply, mul_comm]⟩

/-- Right multiplication by a unimodular matrix preserves the column span. -/
theorem colSpan_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) : colSpan M = colSpan (M * U) := by
  apply le_antisymm _ (colSpan_mul_le M U)
  rw [isUnimodular_iff] at hU
  rcases hU with hdet | hdet
  · have hinv : U * U.adjugate = (1 : Matrix (Fin r) (Fin r) ℤ) := by
      rw [Matrix.mul_adjugate, hdet, one_smul]
    calc colSpan M = colSpan (M * (1 : Matrix (Fin r) (Fin r) ℤ)) := by rw [Matrix.mul_one]
      _ = colSpan ((M * U) * U.adjugate) := by rw [Matrix.mul_assoc, hinv]
      _ ≤ colSpan (M * U) := colSpan_mul_le (M * U) U.adjugate
  · have hinv : U * (-U.adjugate) = (1 : Matrix (Fin r) (Fin r) ℤ) := by
      rw [Matrix.mul_neg, Matrix.mul_adjugate, hdet, neg_smul, one_smul, neg_neg]
    calc colSpan M = colSpan (M * (1 : Matrix (Fin r) (Fin r) ℤ)) := by rw [Matrix.mul_one]
      _ = colSpan ((M * U) * (-U.adjugate)) := by rw [Matrix.mul_assoc, hinv]
      _ ≤ colSpan (M * U) := colSpan_mul_le (M * U) (-U.adjugate)

/-- Right multiplication by a unimodular matrix induces a SACG isomorphism. -/
theorem sacgIso_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) : SACGIso M (M * U) :=
  sacgIso_of_colSpan_eq (colSpan_mul_unimodular M hU)

/-- Left multiplication by a signed permutation matrix induces a SACG isomorphism. -/
theorem sacgIso_signedPerm_mul {m r : ℕ} {P : Matrix (Fin m) (Fin m) ℤ}
    (hP : IsSignedPermMatrix P) (M : Matrix (Fin m) (Fin r) ℤ) : SACGIso M (P * M) := by
  rw [isSignedPermMatrix_iff] at hP
  rcases hP with ⟨σ, ε, hε, hP⟩
  have hεsq : ∀ i, ε i * ε i = 1 := fun i => by
    rcases hε i with h | h <;> simp [h]
  have hPM : ∀ i j, (P * M) i j = ε i * M (σ i) j := fun i j => by
    simp [Matrix.mul_apply, hP]
  let φ : (Fin m → ℤ) ≃+ (Fin m → ℤ) :=
    { toFun := fun v i => ε i * v (σ i)
      invFun := fun w j => ε (σ.symm j) * w (σ.symm j)
      left_inv := fun v => by ext j; simp [← mul_assoc, hεsq]
      right_inv := fun w => by ext i; simp [← mul_assoc, hεsq]
      map_add' := fun u v => by ext i; simp [mul_add] }
  refine sacgIso_of_addEquiv φ ?_ ?_ ?_
  · intro v
    rw [mem_colSpan_iff, mem_colSpan_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i => ?_⟩
      simp only [φ, AddEquiv.coe_mk, Equiv.coe_fn_mk, hc (σ i), hPM, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i => ?_⟩
      have h := hc (σ.symm i)
      simp only [φ, AddEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.apply_symm_apply, hPM] at h
      have hmul := congr_arg (ε (σ.symm i) * ·) h
      simp only [← mul_assoc, hεsq, one_mul, Finset.mul_sum] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq := hεsq (σ.symm i)
      calc ε (σ.symm i) * c j * ε (σ.symm i) * M i j
          = (ε (σ.symm i) * ε (σ.symm i)) * (c j * M i j) := by ring
        _ = c j * M i j := by rw [hsq, one_mul]
  · intro i
    rcases hε (σ.symm i) with hs | hs
    · refine ⟨σ.symm i, Or.inl ?_⟩
      ext k
      by_cases hk : k = σ.symm i
      · subst hk; simp [φ, hs]
      · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        simp [φ, hk, hne]
    · refine ⟨σ.symm i, Or.inr ?_⟩
      ext k
      by_cases hk : k = σ.symm i
      · subst hk; simp [φ, hs]
      · have hne : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        simp [φ, hk, hne]
  · intro j
    rcases hε j with hs | hs
    · refine ⟨σ j, Or.inl ?_⟩
      ext k
      by_cases hk : k = σ j
      · subst hk; simp [φ, hs]
      · have hne : σ.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
        simp [φ, hk, hne]
    · refine ⟨σ j, Or.inr ?_⟩
      ext k
      by_cases hk : k = σ j
      · subst hk; simp [φ, hs]
      · have hne : σ.symm k ≠ j := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
        simp [φ, hk, hne]

/-- Permuting rows induces a SACG isomorphism. -/
theorem sacgIso_permRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (σ : Equiv.Perm (Fin m)) :
    SACGIso M (M.submatrix σ id) := by
  let P : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if j = σ i then 1 else 0
  have hP : IsSignedPermMatrix P :=
    (isSignedPermMatrix_iff P).mpr ⟨σ, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => rfl⟩
  have hPM : P * M = M.submatrix σ id := by
    ext i j
    simp [P, Matrix.mul_apply]
  rw [← hPM]
  exact sacgIso_signedPerm_mul hP M

/-- Negating a single row induces a SACG isomorphism. -/
theorem sacgIso_negRow {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) :
    SACGIso M (Matrix.of fun i j => if i = i₀ then -M i j else M i j) := by
  let ε : Fin m → ℤ := fun i => if i = i₀ then -1 else 1
  let P : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if j = i then ε i else 0
  have hP : IsSignedPermMatrix P := by
    rw [isSignedPermMatrix_iff]
    refine ⟨Equiv.refl _, ε, fun i => ?_, fun _ _ => rfl⟩
    by_cases h : i = i₀ <;> simp [ε, h]
  have hPM : P * M = Matrix.of fun i j => if i = i₀ then -M i j else M i j := by
    ext i j
    by_cases hi : i = i₀ <;> simp [P, ε, hi, Matrix.mul_apply]
  rw [← hPM]
  exact sacgIso_signedPerm_mul hP M

/-- Combined signed-permutation row and unimodular column action induces a SACG isomorphism. -/
theorem sacgIso_signedPerm_mul_unimodular {m r : ℕ}
    {P : Matrix (Fin m) (Fin m) ℤ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hP : IsSignedPermMatrix P) (hU : IsUnimodular U) (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGIso M (P * M * U) :=
  sacgIso_trans (sacgIso_signedPerm_mul hP M) (sacgIso_mul_unimodular (P * M) hU)

/-! ### Section 3: Graph Homomorphism Operations -/

/-- Containment of column spans induces a SACG homomorphism. -/
theorem sacgHom_of_colSpan_le {m r₁ r₂ : ℕ}
    {M₁ : Matrix (Fin m) (Fin r₁) ℤ} {M₂ : Matrix (Fin m) (Fin r₂) ℤ}
    (h : colSpan M₁ ≤ colSpan M₂) : SACGHom M₁ M₂ :=
  sacgHom_of_addMonoidHom (AddMonoidHom.id _) (fun _ hv => h hv) (fun i => ⟨i, Or.inl rfl⟩)

/-- Dividing a column by a common integer factor `d` induces a SACG homomorphism. -/
theorem sacgHom_divCol {m r : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin r) ℤ}
    (j₀ : Fin r) (d : ℤ)
    (hcol : ∀ i, M₁ i j₀ = d * M₂ i j₀)
    (hother : ∀ i j, j ≠ j₀ → M₁ i j = M₂ i j) : SACGHom M₁ M₂ := by
  apply sacgHom_of_colSpan_le
  rw [colSpan_le_iff]
  intro j
  by_cases hj : j = j₀
  · subst hj
    have hv : (fun i => M₁ i j) = d • (fun i => M₂ i j) := by
      ext i; simp [hcol i]
    rw [hv]
    exact AddSubgroup.zsmul_mem _ (col_mem_colSpan M₂ j) d
  · have hv : (fun i => M₁ i j) = fun i => M₂ i j := by
      ext i; exact hother i j hj
    rw [hv]
    exact col_mem_colSpan M₂ j

/-- General signed row-merge homomorphism: mapping each row `i` to target row `π i` with sign
`s i ∈ {1, -1}` and summing rows with the same image induces a SACG homomorphism. -/
theorem sacgHom_of_signedRowMerge {m₁ m₂ r : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r) ℤ) (M₂ : Matrix (Fin m₂) (Fin r) ℤ)
    (π : Fin m₁ → Fin m₂) (s : Fin m₁ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hmerge : ∀ k j, M₂ k j = ∑ i : Fin m₁, if π i = k then s i * M₁ i j else 0) :
    SACGHom M₁ M₂ := by
  let φ : (Fin m₁ → ℤ) →+ (Fin m₂ → ℤ) :=
    { toFun := fun v k => ∑ i : Fin m₁, if π i = k then s i * v i else 0
      map_zero' := by ext k; simp
      map_add' := fun u v => by
        ext k
        simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp }
  refine sacgHom_of_addMonoidHom φ ?_ ?_
  · intro v hv
    have hle : colSpan M₁ ≤ (colSpan M₂).comap φ := (colSpan_le_iff M₁ _).mpr fun j => by
      change φ (fun i => M₁ i j) ∈ colSpan M₂
      have heq : φ (fun i => M₁ i j) = fun k => M₂ k j := by
        ext k; exact (hmerge k j).symm
      rw [heq]
      exact col_mem_colSpan M₂ j
    exact hle hv
  · intro i
    rcases hs i with hsi | hsi
    · refine ⟨π i, Or.inl ?_⟩
      ext k
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · by_cases hk : k = π i
        · subst hk; simp [hsi]
        · have hne : π i ≠ k := fun h => hk h.symm
          simp [hk, hne]
      · intro i' _ hi'; simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine ⟨π i, Or.inr ?_⟩
      ext k
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.neg_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hk : k = π i
        · subst hk; simp [hsi]
        · have hne : π i ≠ k := fun h => hk h.symm
          simp [hk, hne]
      · intro i' _ hi'; simp [hi']
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Collapsing the top two rows of an `(m + 2) × r` matrix by adding them induces a SACG
homomorphism. -/
theorem sacgHom_collapseTopTwo {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (M' : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (h0 : ∀ j, M' 0 j = M 0 j + M 1 j)
    (hsucc : ∀ (i : Fin m) j, M' i.succ j = M i.succ.succ j) :
    SACGHom M M' := by
  let π : Fin (m + 2) → Fin (m + 1) := fun i =>
    if h : i.val ≤ 1 then 0 else ⟨i.val - 1, by omega⟩
  have hπ0 : π 0 = 0 := by simp [π]
  have hπ1 : π 1 = 0 := by simp [π]
  have hπss : ∀ i : Fin m, π i.succ.succ = i.succ := fun i => by ext; simp [π]
  refine sacgHom_of_signedRowMerge M M' π (fun _ => 1) (fun _ => Or.inl rfl) ?_
  intro k j
  refine Fin.cases ?_ (fun k' => ?_) k
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin m, (if π i.succ.succ = 0 then (1 : ℤ) * M i.succ.succ j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hπss, Fin.succ_ne_zero]
    rw [hrest, add_zero, hπ0]
    have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
    rw [h1, hπ1, h0 j]
    simp
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1 : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
    have h0ne : (0 : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
    rw [hπ0, h1, hπ1]
    simp only [h0ne, ↓reduceIte, zero_add, hπss, one_mul]
    rw [Finset.sum_eq_single k']
    · simp [hsucc k' j]
    · intro i _ hi
      have hne : i.succ ≠ k'.succ := fun h => hi (Fin.succ_injective _ h)
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k') hk

/-- Collapsing any two distinct rows `i₁ ≠ i₂` into `row i₁ + ε • row i₂` (`ε ∈ {1, -1}`) while
keeping the remaining rows induces a SACG homomorphism. -/
theorem sacgHom_collapseRows {m r : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin r) ℤ) (M' : Matrix (Fin m) (Fin r) ℤ)
    {i₁ i₂ : Fin (m + 1)} (k₁ : Fin m) (hk₁ : i₂.succAbove k₁ = i₁)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hmerge : ∀ j, M' k₁ j = M i₁ j + ε * M i₂ j)
    (hrest : ∀ k : Fin m, k ≠ k₁ → ∀ j, M' k j = M (i₂.succAbove k) j) :
    SACGHom M M' := by
  let π : Fin (m + 1) → Fin m := fun i =>
    if h : i = i₂ then k₁ else (Fin.exists_succAbove_eq h).choose
  have hπ_i₂ : π i₂ = k₁ := by simp [π]
  have hπ_succ : ∀ k : Fin m, π (i₂.succAbove k) = k := fun k => by
    have hne : i₂.succAbove k ≠ i₂ := Fin.succAbove_ne i₂ k
    dsimp only [π]
    split_ifs with h
    · exact absurd h hne
    · exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq h).choose_spec
  let s : Fin (m + 1) → ℤ := fun i => if i = i₂ then ε else 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
    by_cases h : i = i₂
    · simpa [s, h] using hε
    · exact Or.inl (by simp [s, h])
  refine sacgHom_of_signedRowMerge M M' π s hs ?_
  intro k j
  rw [Fin.sum_univ_succAbove _ i₂]
  have hsum : (∑ k' : Fin m, if π (i₂.succAbove k') = k then
      s (i₂.succAbove k') * M (i₂.succAbove k') j else 0) = M (i₂.succAbove k) j := by
    rw [Finset.sum_eq_single k]
    · simp [hπ_succ, s, Fin.succAbove_ne]
    · intro k' _ hk'; simp [hπ_succ, hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum, hπ_i₂]
  by_cases hk : k = k₁
  · subst hk
    simp only [↓reduceIte, s, hk₁, hmerge j]
    ring
  · have hne : k₁ ≠ k := fun h => hk h.symm
    simp [hne, hrest k hk j]

/-- Appending an arbitrary column induces a SACG homomorphism. -/
theorem sacgHom_appendCol {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (M' : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (hcols : ∀ i (j : Fin r), M' i j.castSucc = M i j) :
    SACGHom M M' := by
  apply sacgHom_of_colSpan_le
  rw [colSpan_le_iff]
  intro j
  have hv : (fun i => M i j) = fun i => M' i j.castSucc := by
    ext i; exact (hcols i j).symm
  rw [hv]
  exact col_mem_colSpan M' j.castSucc

/-- Inserting a zero row at position `i₀` induces a SACG homomorphism. -/
theorem sacgHom_appendZeroRow {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (M' : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₀ : Fin (m + 1))
    (hzero : ∀ j, M' i₀ j = 0)
    (hrest : ∀ (i : Fin m) j, M' (i₀.succAbove i) j = M i j) :
    SACGHom M M' := by
  refine sacgHom_of_signedRowMerge M M' i₀.succAbove (fun _ => 1) (fun _ => Or.inl rfl) ?_
  intro k j
  by_cases hk : k = i₀
  · subst hk
    rw [hzero j]
    exact (Finset.sum_eq_zero fun i _ => by simp [Fin.succAbove_ne]).symm
  · rcases Fin.exists_succAbove_eq hk with ⟨i, rfl⟩
    rw [hrest i j, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      have hne : i₀.succAbove i' ≠ i₀.succAbove i := fun h => hi' (Fin.succAbove_right_injective h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Section 4: Deleting a Zero Row Preserves the Chromatic Number -/

/-- Deleting a zero row from a matrix with at least two rows preserves the SACG chromatic
number. -/
theorem sacgChromaticNumber_deleteZeroRow {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (M' : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₀ : Fin (m + 2))
    (hzero : ∀ j, M i₀ j = 0)
    (hrest : ∀ (i : Fin (m + 1)) j, M (i₀.succAbove i) j = M' i j) :
    SACGChromaticNumber M = SACGChromaticNumber M' := by
  apply le_antisymm _ (sacgChromaticNumber_le_of_hom (sacgHom_appendZeroRow M' M i₀ hzero hrest))
  rw [sacgChromaticNumber_def M', cayleyChromaticNumber_def]
  refine le_iInf₂ fun n hn => ?_
  have h2 : 2 ≤ n := by
    have h2' : (2 : ℕ∞) ≤ n :=
      le_trans (two_le_sacgChromaticNumber (Nat.succ_pos m) M') (sacgChromaticNumber_le_iff.mpr hn)
    exact_mod_cast h2'
  have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
  rw [cayleyColorable_iff] at hn
  rcases hn with ⟨c', hc'⟩
  let proj : (Fin (m + 2) → ℤ) →+ (Fin (m + 1) → ℤ) :=
    { toFun := fun v k => v (i₀.succAbove k)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hproj_col : colSpan M ≤ (colSpan M').comap proj := by
    intro v hv
    rcases (mem_colSpan_iff M v).mp hv with ⟨coeff, hcoeff⟩
    exact (mem_colSpan_iff M' (proj v)).mpr ⟨coeff, fun k => by
      simpa [proj, hrest k] using hcoeff (i₀.succAbove k)⟩
  let projBar : SACGGroup M →+ SACGGroup M' :=
    QuotientAddGroup.map (colSpan M) (colSpan M') proj hproj_col
  have hprojBar_mk : ∀ v, projBar (sacgMk M v) = sacgMk M' (proj v) := fun v => by
    rw [sacgMk_def, sacgMk_def]; rfl
  let coordHom : (Fin (m + 2) → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ => ℤ) i₀
  have hcoord_col : ∀ v ∈ colSpan M, coordHom v = 0 := by
    intro v hv
    rcases (mem_colSpan_iff M v).mp hv with ⟨coeff, hcoeff⟩
    simp [coordHom, hcoeff i₀, hzero]
  let coord : SACGGroup M →+ ℤ := QuotientAddGroup.lift (colSpan M) coordHom hcoord_col
  have hcoord_mk : ∀ v, coord (sacgMk M v) = v i₀ := fun _ => by rw [sacgMk_def]; rfl
  let valZ : SACGGroup M → ℤ := fun x => ((c' (projBar x)).val : ℤ) + coord x
  let c : SACGGroup M → Fin n := fun x =>
    ⟨(valZ x % (n : ℤ)).toNat, by
      have h0 : 0 ≤ valZ x % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
      have hlt : valZ x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn_pos
      omega⟩
  have hstep : ∀ (u v : SACGGroup M) (i : Fin (m + 2)),
      v - u = sacgMk M (Pi.single i 1) → c u ≠ c v := by
    intro u v i h heq
    have hmod : valZ u % (n : ℤ) = valZ v % (n : ℤ) := by
      have hval : (c u).val = (c v).val := congr_arg Fin.val heq
      have h0u : 0 ≤ valZ u % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
      have h0v : 0 ≤ valZ v % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
      dsimp [c] at hval
      omega
    have hdvd : (n : ℤ) ∣ valZ v - valZ u := Int.dvd_of_emod_eq_zero <| by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    by_cases hi : i = i₀
    · subst hi
      have hproj0 : projBar (v - u) = 0 := by
        rw [h, hprojBar_mk]
        have h0 : proj (Pi.single i 1) = 0 := by
          ext k; simp [proj, Fin.succAbove_ne]
        rw [h0, map_zero]
      have hproj_eq : projBar v = projBar u := sub_eq_zero.mp (by rw [← map_sub, hproj0])
      have hcoord1 : coord v - coord u = 1 := by
        rw [← map_sub, h, hcoord_mk, Pi.single_eq_same]
      have hdiff : valZ v - valZ u = 1 := by dsimp [valZ]; rw [hproj_eq]; omega
      rw [hdiff] at hdvd
      have hle1 : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
      omega
    · rcases Fin.exists_succAbove_eq hi with ⟨k, rfl⟩
      have hcoord0 : coord v - coord u = 0 := by
        rw [← map_sub, h, hcoord_mk, Pi.single_eq_of_ne (Fin.succAbove_ne i₀ k).symm]
      have hprojk : projBar v - projBar u ∈ sacgGenSet M' := by
        rw [← map_sub, h, hprojBar_mk, sacgGenSet_mem_iff]
        refine ⟨k, Or.inl ?_⟩
        congr 1; ext k'
        simp [proj, Pi.single_apply]
      have hne : c' (projBar u) ≠ c' (projBar v) := hc' (projBar u) (projBar v) hprojk
      have hdiff : valZ v - valZ u =
          ((c' (projBar v)).val : ℤ) - ((c' (projBar u)).val : ℤ) := by
        dsimp [valZ]; omega
      rw [hdiff] at hdvd
      have hu_lt := (c' (projBar u)).isLt
      have hv_lt := (c' (projBar v)).isLt
      have hne_val : (c' (projBar u)).val ≠ (c' (projBar v)).val := fun h => hne (Fin.ext h)
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hq0
        rcases lt_or_gt_of_ne hq0 with hlt | hgt <;> nlinarith
      subst hq0
      omega
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨c, fun u v huv => ?_⟩
  rw [sacgGenSet_mem_iff] at huv
  rcases huv with ⟨i, h | h⟩
  · exact hstep u v i h
  · have h' : u - v = sacgMk M (Pi.single i 1) := by
      rw [← neg_sub, h, neg_neg]
    exact (hstep v u i h').symm

/-! ### Section 5: Bipartiteness Characterization -/

private lemma fin2_ne_zmod {a b : Fin 2} (h : a ≠ b) :
    ((b.val : ℤ) : ZMod 2) = ((a.val : ℤ) : ZMod 2) + 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

/-- A standardized Abelian Cayley graph `M^{SACG}` is bipartite iff every column sum of `M` is
even. -/
theorem sacgBipartite_iff_even_colSum {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGBipartite M ↔ ∀ j : Fin r, Even (∑ i : Fin m, M i j) := by
  rw [sacgBipartite_iff_colorable, cayleyColorable_iff]
  constructor
  · rintro ⟨c, hc⟩ j
    have hstep_pos : ∀ (u : SACGGroup M) (i : Fin m),
        (((c (u + sacgMk M (Pi.single i 1))).val : ℤ) : ZMod 2) =
          ((c u).val : ℤ) + 1 := fun u i => by
      have hadj : u + sacgMk M (Pi.single i 1) - u ∈ sacgGenSet M := by
        rw [add_sub_cancel_left, sacgGenSet_mem_iff]
        exact ⟨i, Or.inl rfl⟩
      exact fin2_ne_zmod (hc u _ hadj)
    have hstep_nat : ∀ (n : ℕ) (u : SACGGroup M) (i : Fin m),
        (((c (u + (n : ℤ) • sacgMk M (Pi.single i 1))).val : ℤ) : ZMod 2) =
          ((c u).val : ℤ) + (n : ZMod 2) := by
      intro n
      induction n with
      | zero => intro u i; simp
      | succ n ih =>
        intro u i
        have heq : u + ((n + 1 : ℕ) : ℤ) • sacgMk M (Pi.single i 1) =
            (u + (n : ℤ) • sacgMk M (Pi.single i 1)) + sacgMk M (Pi.single i 1) := by
          rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
        rw [heq, hstep_pos, ih u i, Nat.cast_succ, add_assoc]
    have hstep_zsmul : ∀ (k : ℤ) (u : SACGGroup M) (i : Fin m),
        (((c (u + k • sacgMk M (Pi.single i 1))).val : ℤ) : ZMod 2) =
          ((c u).val : ℤ) + (k : ZMod 2) := by
      intro k u i
      cases k with
      | ofNat n => simpa using hstep_nat n u i
      | negSucc n =>
        have hpos := hstep_nat (n + 1) (u + Int.negSucc n • sacgMk M (Pi.single i 1)) i
        have hcancel :
            u + Int.negSucc n • sacgMk M (Pi.single i 1) +
              ((n + 1 : ℕ) : ℤ) • sacgMk M (Pi.single i 1) = u := by
          rw [add_assoc, ← add_zsmul]
          have h0 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
          rw [h0, zero_zsmul, add_zero]
        rw [hcancel] at hpos
        rw [hpos]
        have hneg : ((Int.negSucc n : ℤ) : ZMod 2) = -((n + 1 : ℕ) : ZMod 2) := by
          rw [Int.negSucc_eq]
          push_cast
          ring
        rw [hneg]
        ring
    have hstep_sum : ∀ (s : Finset (Fin m)) (v : Fin m → ℤ) (u : SACGGroup M),
        (((c (u + ∑ i ∈ s, v i • sacgMk M (Pi.single i 1))).val : ℤ) : ZMod 2) =
          ((c u).val : ℤ) + ((∑ i ∈ s, v i : ℤ) : ZMod 2) := by
      intro s v
      induction s using Finset.induction with
      | empty => intro u; simp
      | @insert i s hi ih =>
        intro u
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc,
          add_right_comm u, hstep_zsmul, ih u, Int.cast_add]
        ring
    have hcol_vec : (∑ i : Fin m, M i j • Pi.single i (1 : ℤ)) = fun i => M i j := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hcol_zero : (∑ i : Fin m, M i j • sacgMk M (Pi.single i 1)) = 0 := by
      have hmap : (∑ i : Fin m, M i j • sacgMk M (Pi.single i 1)) =
          sacgMk M (∑ i : Fin m, M i j • Pi.single i (1 : ℤ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => (map_zsmul (sacgMk M) _ _).symm
      rw [hmap, hcol_vec, sacgMk_eq_zero_iff]
      exact col_mem_colSpan M j
    have hzero_mod := hstep_sum Finset.univ (fun i => M i j) 0
    rw [hcol_zero, add_zero] at hzero_mod
    have hz : ((∑ i : Fin m, M i j : ℤ) : ZMod 2) = 0 := by
      simpa using hzero_mod.symm
    have hdvd : (2 : ℤ) ∣ ∑ i : Fin m, M i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    rcases hdvd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  · intro heven
    let parHom : (Fin m → ℤ) →+ ZMod 2 :=
      { toFun := fun v => ((∑ i : Fin m, v i : ℤ) : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v => by simp [Finset.sum_add_distrib] }
    have hpar_col : ∀ v ∈ colSpan M, parHom v = 0 := by
      intro v hv
      rcases (mem_colSpan_iff M v).mp hv with ⟨coeff, hcoeff⟩
      have hsum : (∑ i : Fin m, v i) = ∑ j : Fin r, coeff j * ∑ i : Fin m, M i j := by
        calc (∑ i : Fin m, v i) = ∑ i : Fin m, ∑ j : Fin r, coeff j * M i j :=
              Finset.sum_congr rfl fun i _ => hcoeff i
          _ = ∑ j : Fin r, ∑ i : Fin m, coeff j * M i j := Finset.sum_comm
          _ = ∑ j : Fin r, coeff j * ∑ i : Fin m, M i j :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      have hdvd : (2 : ℤ) ∣ ∑ i : Fin m, v i := by
        rw [hsum]
        refine Finset.dvd_sum fun j _ => ?_
        rcases heven j with ⟨t, ht⟩
        exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
      change ((∑ i : Fin m, v i : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    let par : SACGGroup M →+ ZMod 2 := QuotientAddGroup.lift (colSpan M) parHom hpar_col
    have hpar_single : ∀ i : Fin m, par (sacgMk M (Pi.single i 1)) = 1 := fun i => by
      rw [sacgMk_def]
      change ((∑ k : Fin m, (Pi.single i (1 : ℤ) : Fin m → ℤ) k : ℤ) : ZMod 2) = 1
      simp
    refine ⟨fun x => ⟨(par x).val, ZMod.val_lt _⟩, fun u v huv heq => ?_⟩
    have hp_eq : par u = par v := ZMod.val_injective 2 (congr_arg Fin.val heq)
    have hp0 : par (v - u) = 0 := by rw [map_sub, hp_eq, sub_self]
    rw [sacgGenSet_mem_iff] at huv
    rcases huv with ⟨i, h | h⟩
    · rw [h, hpar_single] at hp0
      exact one_ne_zero hp0
    · rw [h, map_neg, hpar_single] at hp0
      exact absurd hp0 (by decide)

/-- A bipartite SACG with at least one row has chromatic number `2`. -/
theorem sacgChromaticNumber_eq_two_of_bipartite {m r : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin r) ℤ} (hb : SACGBipartite M) : SACGChromaticNumber M = 2 :=
  le_antisymm (sacgChromaticNumber_le_iff.mpr ((sacgBipartite_iff_colorable M).mp hb))
    (two_le_sacgChromaticNumber hm M)

/-- A bipartite SACG has no loops. -/
theorem not_sacgLoop_of_bipartite {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (hb : SACGBipartite M) : ¬ SACGLoop M := fun hloop =>
  not_cayleyColorable_of_zero_mem ((sacgLoop_iff_mem M).mp hloop) 2
    ((sacgBipartite_iff_colorable M).mp hb)

/-! ### Section 6: Tomato Cage Theorem (`m × 1` Matrices) -/

/-- A `1 × 1` SACG `(N)` with `N ≥ 3` is `3`-colorable. -/
theorem sacgChromaticNumber_oneByOne_le_three {N : ℤ} (hN : 3 ≤ N) :
    SACGChromaticNumber (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => N) ≤ 3 := by
  let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => N
  have hNpos : 0 < N := by omega
  have hmem : ∀ v : Fin 1 → ℤ, v ∈ colSpan M ↔ N ∣ v 0 := fun v => by
    rw [mem_colSpan_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c 0, by simpa [M, mul_comm] using hc 0⟩
    · rintro ⟨q, hq⟩
      refine ⟨fun _ => q, fun i => ?_⟩
      fin_cases i
      simpa [M, mul_comm] using hq
  let colFn : (Fin 1 → ℤ) → Fin 3 := fun v =>
    let r := v 0 % N
    if r = N - 1 then 2 else if r % 2 = 0 then 0 else 1
  have hwell : ∀ a b : Fin 1 → ℤ, a - b ∈ colSpan M → colFn a = colFn b := by
    intro a b hab
    rcases (hmem (a - b)).mp hab with ⟨q, hq⟩
    have ha : a 0 = b 0 + N * q := by
      have : a 0 - b 0 = N * q := hq
      omega
    have hmod : a 0 % N = b 0 % N := by rw [ha, Int.add_mul_emod_self_left]
    simp only [colFn, hmod]
  let c : SACGGroup M → Fin 3 :=
    Quotient.lift colFn fun a b hab => by
      apply hwell
      have hrel : -a + b ∈ colSpan M := (QuotientAddGroup.leftRel_apply).mp hab
      have hneg : -(-a + b) ∈ colSpan M := neg_mem hrel
      simpa [sub_eq_add_neg, add_comm] using hneg
  have hstep : ∀ u v : Fin 1 → ℤ, v 0 % N = (u 0 % N + 1) % N → colFn u ≠ colFn v := by
    intro u v hstep
    set r₁ := u 0 % N
    set r₂ := v 0 % N
    have hr₁0 : 0 ≤ r₁ := Int.emod_nonneg _ (ne_of_gt hNpos)
    have hr₁lt : r₁ < N := Int.emod_lt_of_pos _ hNpos
    dsimp only [colFn]
    change (if r₁ = N - 1 then (2 : Fin 3) else if r₁ % 2 = 0 then 0 else 1) ≠
      (if r₂ = N - 1 then 2 else if r₂ % 2 = 0 then 0 else 1)
    by_cases h1 : r₁ = N - 1
    · have hr₂ : r₂ = 0 := by
        rw [hstep, h1]
        have : N - 1 + 1 = N := by omega
        rw [this, Int.emod_self]
      have h0ne : (0 : ℤ) ≠ N - 1 := by omega
      simp [h1, hr₂, h0ne]
    · have hr₂ : r₂ = r₁ + 1 := by
        rw [hstep]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      by_cases h2 : r₁ = N - 2
      · have hr₂' : r₂ = N - 1 := by omega
        simp only [h1, hr₂', ↓reduceIte]
        split_ifs <;> decide
      · have hr₂ne : r₂ ≠ N - 1 := by omega
        simp only [h1, hr₂ne, ↓reduceIte]
        rw [hr₂]
        by_cases hp : r₁ % 2 = 0
        · have hp' : (r₁ + 1) % 2 ≠ 0 := by omega
          simp [hp, hp']
        · have hp' : (r₁ + 1) % 2 = 0 := by omega
          simp [hp, hp']
  change SACGChromaticNumber M ≤ ((3 : ℕ) : ℕ∞)
  rw [sacgChromaticNumber_le_iff, cayleyColorable_iff]
  refine ⟨c, fun x y hxy => ?_⟩
  induction x using QuotientAddGroup.induction_on with | H u =>
  induction y using QuotientAddGroup.induction_on with | H v =>
  have hsub : (QuotientAddGroup.mk v : SACGGroup M) - QuotientAddGroup.mk u =
      sacgMk M (v - u) := by
    rw [sacgMk_def]; rfl
  rw [hsub, sacgGenSet_mem_iff] at hxy
  rcases hxy with ⟨i, h | h⟩
  · have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hdvd : N ∣ v 0 - u 0 - 1 := by
      have h0 : sacgMk M (v - u - Pi.single 0 1) = 0 := by rw [map_sub, h, sub_self]
      simpa using (hmem _).mp ((sacgMk_eq_zero_iff M _).mp h0)
    have hstep' : v 0 % N = (u 0 % N + 1) % N := by
      rcases hdvd with ⟨q, hq⟩
      have hv : v 0 = u 0 + 1 + N * q := by omega
      rw [hv, Int.add_mul_emod_self_left]
      simp [Int.add_emod]
    exact hstep u v hstep'
  · have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hdvd : N ∣ u 0 - v 0 - 1 := by
      have h0 : sacgMk M (u - v - Pi.single 0 1) = 0 := by
        have hvu : sacgMk M (u - v) = sacgMk M (Pi.single 0 1) := by
          rw [← neg_sub, map_neg, h, neg_neg]
        rw [map_sub, hvu, sub_self]
      simpa using (hmem _).mp ((sacgMk_eq_zero_iff M _).mp h0)
    have hstep' : u 0 % N = (v 0 % N + 1) % N := by
      rcases hdvd with ⟨q, hq⟩
      have hu : u 0 = v 0 + 1 + N * q := by omega
      rw [hu, Int.add_mul_emod_self_left]
      simp [Int.add_emod]
    exact (hstep v u hstep').symm

/-- Tomato Cage Theorem: determines loops and the exact chromatic number of every `m × 1`
Heuberger matrix (`m ≥ 1`). -/
theorem tomato_cage_theorem {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin 1) ℤ) :
    (SACGLoop M ↔
      ∃ i : Fin m, (∀ k, M k 0 = if k = i then 1 else 0) ∨
        (∀ k, M k 0 = if k = i then -1 else 0)) ∧
    (SACGLoop M → SACGChromaticNumber M = ⊤) ∧
    (¬ SACGLoop M → Even (∑ i : Fin m, M i 0) → SACGChromaticNumber M = 2) ∧
    (¬ SACGLoop M → Odd (∑ i : Fin m, M i 0) → SACGChromaticNumber M = 3) := by
  have hloop : SACGLoop M ↔
      ∃ i : Fin m, (∀ k, M k 0 = if k = i then 1 else 0) ∨
        (∀ k, M k 0 = if k = i then -1 else 0) := by
    rw [sacgLoop_iff_exists_coeff]
    constructor
    · rintro ⟨i, c, hc⟩
      have hci : c 0 * M i 0 = 1 := by simpa using hc i
      have hunit : c 0 = 1 ∨ c 0 = -1 :=
        (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hci).imp And.left And.left
      rcases hunit with hc1 | hc1
      · exact ⟨i, Or.inl fun k => by simpa [hc1] using hc k⟩
      · refine ⟨i, Or.inr fun k => ?_⟩
        have hk := hc k
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc1,
          neg_mul, one_mul] at hk
        split_ifs at hk ⊢ <;> omega
    · rintro ⟨i, h | h⟩
      · exact ⟨i, fun _ => 1, fun k => by simpa using h k⟩
      · refine ⟨i, fun _ => -1, fun k => ?_⟩
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, neg_mul,
          one_mul, h k]
        split_ifs <;> omega
  refine ⟨hloop, sacgChromaticNumber_eq_top_of_loop, ?_, ?_⟩
  · intro _ heven
    have hb : SACGBipartite M := (sacgBipartite_iff_even_colSum M).mpr fun j => by
      fin_cases j; exact heven
    exact sacgChromaticNumber_eq_two_of_bipartite hm hb
  · intro hnl hodd
    have hnb : ¬ SACGBipartite M := fun hb =>
      Int.not_even_iff_odd.mpr hodd ((sacgBipartite_iff_even_colSum M).mp hb 0)
    apply sacgChromaticNumber_eq_three_of_le_three hm hnb
    let N : ℤ := ∑ i : Fin m, |M i 0|
    let M1 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => N
    have hhom : SACGHom M M1 := by
      let s : Fin m → ℤ := fun i => if 0 ≤ M i 0 then 1 else -1
      have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
        by_cases h : 0 ≤ M i 0 <;> simp [s, h]
      refine sacgHom_of_signedRowMerge M M1 (fun _ => 0) s hs ?_
      intro k j
      fin_cases k; fin_cases j
      simp only [M1, Matrix.of_apply, N]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ M i 0
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (not_le.mp h)]
    have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun i _ => abs_nonneg (M i 0)
    have hN_odd : Odd N := by
      have hdiff_even : Even (N - ∑ i : Fin m, M i 0) := by
        have hsub : N - ∑ i : Fin m, M i 0 = ∑ i : Fin m, (|M i 0| - M i 0) := by
          simp [N, Finset.sum_sub_distrib]
        rw [hsub]
        have h2 : (2 : ℤ) ∣ ∑ i : Fin m, (|M i 0| - M i 0) :=
          Finset.dvd_sum fun i _ => by
            by_cases h : 0 ≤ M i 0
            · rw [abs_of_nonneg h, sub_self]; exact dvd_zero 2
            · rw [abs_of_neg (not_le.mp h)]; exact ⟨-M i 0, by ring⟩
        rcases h2 with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      rcases hodd with ⟨a, ha⟩
      rcases hdiff_even with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    have hN_ne_one : N ≠ 1 := by
      intro hN1
      have hpos : ∃ i : Fin m, 0 < |M i 0| := by
        by_contra hall
        push Not at hall
        have h0 : N = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (abs_nonneg _)
        omega
      rcases hpos with ⟨i, hi_pos⟩
      have hi : |M i 0| = 1 := by
        have hle : |M i 0| ≤ N :=
          Finset.single_le_sum (fun k _ => abs_nonneg (M k 0)) (Finset.mem_univ i)
        omega
      have hzero : ∀ k ≠ i, M k 0 = 0 := fun k hki => by
        have hsub : ({i, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hpair : |M i 0| + |M k 0| ≤ N := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun x _ _ => abs_nonneg (M x 0))
          simpa [Finset.sum_pair hki.symm] using hle
        have h0 : 0 ≤ |M k 0| := abs_nonneg (M k 0)
        exact abs_eq_zero.mp (by omega)
      apply hnl
      rw [hloop]
      rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hi with h1 | h1
      · refine ⟨i, Or.inl fun k => ?_⟩
        by_cases hk : k = i
        · subst hk; simp [h1]
        · simp [hk, hzero k hk]
      · refine ⟨i, Or.inr fun k => ?_⟩
        by_cases hk : k = i
        · subst hk; simp [h1]
        · simp [hk, hzero k hk]
    have hN3 : 3 ≤ N := by
      rcases hN_odd with ⟨t, ht⟩
      omega
    exact le_trans (sacgChromaticNumber_le_of_hom hhom) (sacgChromaticNumber_oneByOne_le_three hN3)

/-! ### Section 7: `1 × r` Heuberger Matrices -/

private lemma finset_gcd_linear_comb {r : ℕ} (a : Fin r → ℤ) (s : Finset (Fin r)) :
    ∃ c : Fin r → ℤ, ((s.gcd fun j => (a j).natAbs : ℕ) : ℤ) = ∑ j ∈ s, c j * a j := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    rcases ih with ⟨c, hc⟩
    set g : ℕ := s.gcd fun k => (a k).natAbs
    have hbez : ((Nat.gcd (a j).natAbs g : ℕ) : ℤ) =
        ((a j).natAbs : ℤ) * Nat.gcdA (a j).natAbs g + (g : ℤ) * Nat.gcdB (a j).natAbs g :=
      Nat.gcd_eq_gcd_ab (a j).natAbs g
    let sgn : ℤ := if 0 ≤ a j then 1 else -1
    have hsgn : ((a j).natAbs : ℤ) = sgn * a j := by
      by_cases h : 0 ≤ a j
      · simp [sgn, h, Int.natAbs_of_nonneg h]
      · simp [sgn, h]; omega
    let c' : Fin r → ℤ := fun k =>
      if k = j then sgn * Nat.gcdA (a j).natAbs g else Nat.gcdB (a j).natAbs g * c k
    refine ⟨c', ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert hj]
    have hsum : ∑ k ∈ s, c' k * a k = Nat.gcdB (a j).natAbs g * ∑ k ∈ s, c k * a k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp only [c', hkj, ↓reduceIte]
      ring
    rw [hsum, ← hc]
    change ((Nat.gcd (a j).natAbs g : ℕ) : ℤ) = _
    rw [hbez, hsgn]
    simp only [c', ↓reduceIte]
    ring

/-- Chromatic number and loop characterization for `1 × r` integer Heuberger matrices in terms of
the greatest common divisor `e` of the entries (including the all-zero case `e = 0`, where
`χ = 2`). -/
theorem one_by_r_sacg_chromaticNumber {r : ℕ} (M : Matrix (Fin 1) (Fin r) ℤ) :
    let e : ℕ := Finset.univ.gcd fun j : Fin r => (M 0 j).natAbs
    (SACGLoop M ↔ e = 1) ∧
    (¬ SACGLoop M → Even e → SACGChromaticNumber M = 2) ∧
    (¬ SACGLoop M → Odd e → SACGChromaticNumber M = 3) := by
  intro e
  let M1 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => (e : ℤ)
  have hcol : colSpan M = colSpan M1 := by
    apply le_antisymm
    · rw [colSpan_le_iff]
      intro j
      rw [mem_colSpan_iff]
      have hdvd : (e : ℤ) ∣ M 0 j := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j))
      rcases hdvd with ⟨q, hq⟩
      refine ⟨fun _ => q, fun i => ?_⟩
      fin_cases i
      simpa [M1, mul_comm] using hq
    · rw [colSpan_le_iff]
      intro j
      fin_cases j
      rw [mem_colSpan_iff]
      rcases finset_gcd_linear_comb (fun k => M 0 k) Finset.univ with ⟨c, hc⟩
      refine ⟨c, fun i => ?_⟩
      fin_cases i
      exact hc
  have hiso : SACGIso M M1 := sacgIso_of_colSpan_eq hcol
  have htom := tomato_cage_theorem (Nat.zero_lt_one) M1
  refine ⟨?_, ?_, ?_⟩
  · rw [sacgLoop_iff_of_iso hiso, htom.1]
    constructor
    · rintro ⟨i, h | h⟩
      · have h1 : (e : ℤ) = 1 := by simpa [M1] using h i
        omega
      · have h1 : (e : ℤ) = -1 := by simpa [M1] using h i
        omega
    · intro he1
      refine ⟨0, Or.inl fun k => ?_⟩
      fin_cases k
      simp [M1, he1]
  · intro hnl heven
    rw [sacgChromaticNumber_eq_of_iso hiso]
    apply htom.2.2.1 ((sacgLoop_iff_of_iso hiso).not.mp hnl)
    rcases heven with ⟨t, ht⟩
    refine ⟨(t : ℤ), ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, M1,
      Matrix.of_apply]
    omega
  · intro hnl hodd
    rw [sacgChromaticNumber_eq_of_iso hiso]
    apply htom.2.2.2 ((sacgLoop_iff_of_iso hiso).not.mp hnl)
    rcases hodd with ⟨t, ht⟩
    refine ⟨(t : ℤ), ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, M1,
      Matrix.of_apply]
    omega

end

end Papers.arxiv_2511_03028
