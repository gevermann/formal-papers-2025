module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Kolderup, "A symmetry approach to
   number tricks", arXiv:2509.04487 (v4), https://arxiv.org/abs/2509.04487v4, DOI:
   https://doi.org/10.4171/EM/573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04487.Basic

/-!
# Carry Map, Cell-Determination Remark, and Singleton Refinement

This module formalizes the Section 3 remark following `\label{thm:main}` in Håkon Kolderup's
*"A symmetry approach to number tricks"* (`arXiv:2509.04487v4`) under standard Lean axioms:

- **Carry map**: `carryMap`, together with its definitional and evaluation APIs (`carryMap_def`,
  `carryMap_apply`).
- **Cells determined solely by `g` (Section 3 Remark, item 1)**: `remark_cells_determined_by_g`,
  showing that the carry-cell partition `carryCells n g` and cells `carryCell n g c` depend only
  on `g`, while any `f` with `f * g = 0` determines the constant output
  `digitEval n (permAct n f c)` on `carryCell n g c`.
- **Pathological singleton refinement for `g = 10 ^ k • 1` (Section 3 Remark, item 2)**:
  `carryMap_ten_pow_injective`, `carryCells_ten_pow_singleton`, `carrySeq_ten_pow_smul`, and
  `carryMap_ten_pow_witness`, showing that dropping the zero-divisor hypothesis allows
  `g = (10 ^ k : ℤ) • 1` (`k ≥ 1`) to yield an injective carry map partitioning `digitVectors n`
  into `10 ^ n` singleton cells.

## Main declarations

- `Papers.arxiv_2509_04487.carryMap`, `Papers.arxiv_2509_04487.carryMap_def`,
  `Papers.arxiv_2509_04487.carryMap_apply`
- `Papers.arxiv_2509_04487.remark_cells_determined_by_g`
- `Papers.arxiv_2509_04487.carryMap_ten_pow_injective`,
  `Papers.arxiv_2509_04487.carryCells_ten_pow_singleton`,
  `Papers.arxiv_2509_04487.carrySeq_ten_pow_smul`,
  `Papers.arxiv_2509_04487.carryMap_ten_pow_witness`

## Source correspondence

- `number_tricks.tex` (Section 3 Remark following
  `\label{thm:main}`, lines 892–899):
  - Remark item 1: `remark_cells_determined_by_g`.
  - Remark item 2: `carryMap`, `carryMap_ten_pow_injective`, `carryCells_ten_pow_singleton`,
    `carrySeq_ten_pow_smul`, `carryMap_ten_pow_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_04487

open PaperLib

/-! ### 1. Carry Map -/

/-- The carry map `digitVectors n → (Fin n → ℤ)` induced by `g`, sending `v` to
`carryVec n (permAct n g v.1)`. -/
@[expose] noncomputable def carryMap (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : digitVectors n) : Fin n → ℤ :=
  carryVec n (permAct n g v.1)

/-- Definitional equality for `carryMap`. -/
theorem carryMap_def (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : digitVectors n) :
    carryMap n g v = carryVec n (permAct n g v.1) :=
  rfl

/-- Evaluation of `carryMap`. -/
@[simp, grind =]
theorem carryMap_apply (n : ℕ) (g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (v : digitVectors n) :
    carryMap n g v = carryVec n (permAct n g v.1) :=
  rfl

/-! ### 2. Cell Partition Determined by `g` vs. Outputs Determined by `f` -/

/-- Section 3 Remark (item 1): the partition `carryCells n g` and carry cells `carryCell n g c`
of `digitVectors n` depend solely on `g`, while any `f` (or `f'`) satisfying `f * g = 0`
determines the constant output `digitEval n (permAct n f c)` assigned to each cell
`carryCell n g c`. -/
theorem remark_cells_determined_by_g {n : ℕ}
    {f f' g : MonoidAlgebra ℤ (Equiv.Perm (Fin n))}
    (hf : f * g = 0) (hf' : f' * g = 0) :
    digitVectors n = (⋃ c ∈ carryCells n g, carryCell n g c) ∧
      Set.PairwiseDisjoint (carryCells n g : Set (Fin n → ℤ)) (carryCell n g) ∧
      (∀ c : Fin n → ℤ,
        IsFormalNumberTrick f g (carryCell n g c) ∧
        IsFormalNumberTrick f' g (carryCell n g c) ∧
        ∀ v ∈ carryCell n g c,
          trickEval n f g v = digitEval n (permAct n f c) ∧
          trickEval n f' g v = digitEval n (permAct n f' c)) := by
  refine ⟨(main_partition n g).1, (main_partition n g).2.1, fun c ↦ ?_⟩
  exact ⟨main_isFormalNumberTrick hf c, main_isFormalNumberTrick hf' c, fun v hv ↦
    ⟨main_trickEval_eq_on_cell hf hv, main_trickEval_eq_on_cell hf' hv⟩⟩

/-! ### 3. Singleton Refinement under Base-Power Scaling (`g = 10 ^ k • 1`) -/

private lemma permAct_ten_pow_smul_one (n k : ℕ) (v : Fin n → ℤ) :
    permAct n ((10 ^ k : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))) v =
      ((10 : ℤ) ^ k) • v := by
  rw [permAct_smul, permAct_one]

/-- Section 3 Remark (item 2): for every `k ≥ 1`, scaling by `10 ^ k` produces an injective
carry map on `digitVectors n`. -/
theorem carryMap_ten_pow_injective (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective
      (carryMap n ((10 ^ k : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n))))) := by
  intro v₁ v₂ hv
  simp only [carryMap_apply, permAct_ten_pow_smul_one, carryVec_def] at hv
  exact Subtype.ext (Int.injOn_carryDiff_pow_smul (by decide) n hk v₁.2 v₂.2 hv)

/-- Section 3 Remark (item 2): for every `k ≥ 1`, scaling by `10 ^ k` partitions `digitVectors n`
into `10 ^ n` singleton carry cells. -/
theorem carryCells_ten_pow_singleton (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    let g : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) :=
      (10 ^ k : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))
    (carryCells n g).card = 10 ^ n ∧
      ∀ c ∈ carryCells n g, (carryCellFinset n g c).card = 1 ∧
        ∃ v : digitVectors n, carryCell n g c = {v.1} := by
  intro g
  have hinj : Function.Injective (carryMap n g) := carryMap_ten_pow_injective n hk
  have hinjOn :
      Set.InjOn (fun v ↦ carryVec n (permAct n g v)) (digitVectorsFinset n : Set (Fin n → ℤ)) := by
    rw [coe_digitVectorsFinset]
    intro v₁ hv₁ v₂ hv₂ h
    exact congrArg Subtype.val (@hinj ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h)
  have himg :
      carryCells n g = (digitVectorsFinset n).image (fun v ↦ carryVec n (permAct n g v)) := by
    ext c
    simp only [mem_carryCells_iff, Finset.mem_image, mem_digitVectorsFinset_iff,
      mem_digitVectors_iff]
  refine ⟨?_, ?_⟩
  · rw [himg, Finset.card_image_of_injOn hinjOn, card_digitVectorsFinset]
  · intro c hc
    obtain ⟨v₀, hv₀, hcv⟩ := mem_carryCells_iff.mp hc
    let v : digitVectors n := ⟨v₀, hv₀⟩
    have hcell : carryCell n g c = {v.1} := by
      ext u
      rw [mem_carryCell_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hu, hcu⟩
        have hmap : carryMap n g ⟨u, hu⟩ = carryMap n g v := by
          simp only [carryMap_apply]
          exact hcu.trans hcv.symm
        exact congrArg Subtype.val (hinj hmap)
      · rintro rfl
        exact ⟨v.2, hcv⟩
    have hfin : carryCellFinset n g c = {v.1} := by
      apply Finset.coe_inj.mp
      rw [coe_carryCellFinset, hcell, Finset.coe_singleton]
    exact ⟨by rw [hfin, Finset.card_singleton], v, hcell⟩

/-- Exact truncated outgoing carry formula when scaling a digit vector `v ∈ digitVectors n` by
`10 ^ k` for `k ≥ 1`. -/
theorem carrySeq_ten_pow_smul (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {v : Fin n → ℤ}
    (hv : v ∈ digitVectors n) (i : Fin n) :
    carrySeq n (permAct n ((10 ^ k : ℤ) • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n)))) v) i =
      ∑ j ∈ Finset.range (min (n - 1 - i.val) (k - 1) + 1),
        if h : i.val + j < n then 10 ^ (k - 1 - j) * v ⟨i.val + j, h⟩ else 0 := by
  rw [carrySeq_def, permAct_ten_pow_smul_one]
  exact Int.carryOut_pow_smul (by decide) hk hv i

/-- Non-vacuity witness for `carryMap_ten_pow_injective` and `carryCells_ten_pow_singleton` at
`n = 2`, `k = 1`. -/
theorem carryMap_ten_pow_witness :
    let g : MonoidAlgebra ℤ (Equiv.Perm (Fin 2)) := (10 ^ 1 : ℤ) • 1
    (carryCells 2 g).card = 10 ^ 2 ∧ Function.Injective (carryMap 2 g) :=
  ⟨(carryCells_ten_pow_singleton 2 (by decide)).1, carryMap_ten_pow_injective 2 (by decide)⟩

end Papers.arxiv_2509_04487
