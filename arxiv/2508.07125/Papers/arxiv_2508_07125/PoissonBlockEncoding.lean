module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2508_07125.BlockEncodingPrecond
public import Papers.arxiv_2508_07125.PoissonGrid
public import Papers.arxiv_2508_07125.PoissonOracles

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Symmetric Block Encoding Circuit for the 3D Heterogeneous Poisson Matrix `G'`

Formalizes Section 4 (`main.tex:276-291`) and Appendix E.4 (`fig:GW_flow`, `main.tex:721-747`)
of `arXiv:2508.07125`: the full symmetric Hermitian unitary block encoding
`U = (I ⊗ H_s)(I ⊗ O_c)(O_t · O_data · O_rg)(I ⊗ O_c†)(I ⊗ H_s)` of the rescaled 3D
heterogeneous Poisson matrix `G'` (subnormalization `2D`), the unnormalized matrix `G`, the
pure-geometric uniform 3D discrete Laplacian specialization (`qVal = 0`, `2D = 8`), and the
gate-complexity and end-to-end QLS runtime scaling bounds (`O(N^{2/3} polylog N · log(1/ε))`).

## Main definitions

* `Papers.arxiv_2508_07125.BEAnc`, `beAncZero`: ancilla register `(data, del, s)` and flag
  state `|0⟩_{data}|0⟩_{del}|0⟩_s`.
* `Papers.arxiv_2508_07125.hadamardAncMatrix`, `columnAncMatrix`, `midOracleMatrix`: the
  block-encoding unitary factors `I ⊗ H_s`, `I ⊗ O_c`, and `O_t · O_data · O_rg`.
* `Papers.arxiv_2508_07125.symmetricBEUnitary`: the full symmetric block-encoding unitary
  `U_{G'}` (`fig:GW_flow`).
* `Papers.arxiv_2508_07125.poissonBlockEncoding`, `poissonBlockEncodingUnnormalized`:
  explicit `BlockEncoding` witnesses for `G'` (factor `2D`) and `G` (factor `2D · a_max · n²`).
* `Papers.arxiv_2508_07125.laplacian3DBlockEncoding`: pure-geometric `BlockEncoding` witness
  for `(1/12) • Δ_{3D}` (factor `8`, footnote `main.tex:276`).

## Main results

* `Papers.arxiv_2508_07125.symmetricBEUnitary_isHermitian`: `U_{G'}` is Hermitian (`Uᴴ = U`).
* `Papers.arxiv_2508_07125.symmetricBEUnitary_block_apply`: exact entrywise upper-left block
  formula for `U_{G'}`.
* `Papers.arxiv_2508_07125.poissonBlockEncoding_isHermitian`: Hermiticity of the constructed
  Poisson block encoding.
* `Papers.arxiv_2508_07125.control_D_gate_bound`,
  `blockEncoding_gate_complexity_relabeled`: gate complexity `O(log₂ N + D' log₂ D')`
  (`main.tex:720, 744`).
* `Papers.arxiv_2508_07125.qls_runtime_polylog_bound`: end-to-end QLS runtime scaling
  `O(N^{2/3} · (log N)^{12p+1} · log(1/ε))` (`main.tex:60, 74, 308, 477, 545`).
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. Full Symmetric Block-Encoding Unitary `U_{G'}` (`Section E.4`, `fig:GW_flow`) -/

/-- Ancilla register type `(data, del, s)` for the symmetric block encoding circuit
(`fig:GW_flow`). -/
abbrev BEAnc (qVal : ℕ) : Type := Bool × Bool × SparsityReg qVal

/-- Flag ancilla state `|0⟩_{data} |0⟩_{del} |0⟩_s`. -/
def beAncZero (qVal : ℕ) : BEAnc qVal :=
  (false, false, sparsityZero qVal)

/-- Full-register state `((data, del, s), j) : BEAnc qVal × Fin (n ^ 3)`. -/
abbrev BEReg (n qVal : ℕ) : Type := BEAnc qVal × Fin (n ^ 3)

/-- Helper splitting a sum over `BEReg n qVal` into `(data, del, s, j)` without splitting
`SparsityReg qVal`. -/
private lemma sum_beReg {n qVal : ℕ} {M : Type*} [AddCommMonoid M] (f : BEReg n qVal → M) :
    (∑ p : BEReg n qVal, f p) =
      ∑ d : Bool, ∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3), f ((d, l, s), j) := by
  change (∑ p : (Bool × (Bool × SparsityReg qVal)) × Fin (n ^ 3), f p) = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Unitary `I_{data,del} ⊗ H_s ⊗ I_N` on `BEReg n qVal`. -/
noncomputable def hadamardAncMatrix (n qVal : ℕ) : Matrix (BEReg n qVal) (BEReg n qVal) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 then
      sparsityHadamard qVal p.1.2.2 q.1.2.2
    else 0

/-- `hadamardAncMatrix n qVal` is Hermitian. -/
theorem hadamardAncMatrix_isHermitian (n qVal : ℕ) :
    (hadamardAncMatrix n qVal).IsHermitian := by
  ext ⟨⟨d₁, l₁, s₁⟩, j₁⟩ ⟨⟨d₂, l₂, s₂⟩, j₂⟩
  simp only [Matrix.conjTranspose_apply, hadamardAncMatrix, Matrix.of_apply]
  by_cases h : d₁ = d₂ ∧ l₁ = l₂ ∧ j₁ = j₂
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (sparsityHadamard_isHermitian qVal).eq s₁) s₂
  · have h' : ¬(d₂ = d₁ ∧ l₂ = l₁ ∧ j₂ = j₁) := fun ⟨a, b, c⟩ ↦ h ⟨a.symm, b.symm, c.symm⟩
    simp [h, h']

/-- `hadamardAncMatrix n qVal` is an involution (`(I ⊗ H_s)^2 = I`). -/
theorem hadamardAncMatrix_mul_self (n qVal : ℕ) :
    hadamardAncMatrix n qVal * hadamardAncMatrix n qVal = 1 := by
  ext ⟨⟨d₁, l₁, s₁⟩, j₁⟩ ⟨⟨d₂, l₂, s₂⟩, j₂⟩
  rw [Matrix.mul_apply, sum_beReg]
  simp only [hadamardAncMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : d₁ = d₂ ∧ l₁ = l₂ ∧ j₁ = j₂
  · rcases h with ⟨rfl, rfl, rfl⟩
    have hstep :
        (∑ d : Bool, ∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
          (if d₁ = d ∧ l₁ = l ∧ j₁ = j then sparsityHadamard qVal s₁ s else 0) *
          (if d = d₁ ∧ l = l₁ ∧ j = j₁ then sparsityHadamard qVal s s₂ else 0)) =
        ∑ s : SparsityReg qVal, sparsityHadamard qVal s₁ s * sparsityHadamard qVal s s₂ := by
      have h1 : ∀ d : Bool,
          (∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
            (if d₁ = d ∧ l₁ = l ∧ j₁ = j then sparsityHadamard qVal s₁ s else 0) *
            (if d = d₁ ∧ l = l₁ ∧ j = j₁ then sparsityHadamard qVal s s₂ else 0)) =
          if d = d₁ then
            ∑ s : SparsityReg qVal, sparsityHadamard qVal s₁ s * sparsityHadamard qVal s s₂
          else 0 := by
        intro d
        by_cases hd : d = d₁
        · subst hd
          simp only [↓reduceIte, true_and]
          have h2 : ∀ l : Bool,
              (∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
                (if l₁ = l ∧ j₁ = j then sparsityHadamard qVal s₁ s else 0) *
                (if l = l₁ ∧ j = j₁ then sparsityHadamard qVal s s₂ else 0)) =
              if l = l₁ then
                ∑ s : SparsityReg qVal, sparsityHadamard qVal s₁ s * sparsityHadamard qVal s s₂
              else 0 := by
            intro l
            by_cases hl : l = l₁
            · subst hl
              simp only [↓reduceIte, true_and]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              trans ∑ j : Fin (n ^ 3), if j = j₁ then
                  sparsityHadamard qVal s₁ s * sparsityHadamard qVal s s₂ else 0
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hj : j = j₁ <;> simp [hj]
              · simp
            · simp only [hl, ↓reduceIte]
              refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : l₁ ≠ l := Ne.symm hl
              simp [hne]
          simp_rw [h2]; simp
        · simp only [hd, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦
            Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : d₁ ≠ d := Ne.symm hd
          simp [hne]
      simp_rw [h1]; simp
    rw [hstep]
    have hH := congrFun (congrFun (sparsityHadamard_mul_self qVal) s₁) s₂
    simp only [Matrix.mul_apply, Matrix.one_apply] at hH
    rw [hH]
    simp [Prod.ext_iff]
  · have hzero :
        (∑ d : Bool, ∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
          (if d₁ = d ∧ l₁ = l ∧ j₁ = j then sparsityHadamard qVal s₁ s else 0) *
          (if d = d₂ ∧ l = l₂ ∧ j = j₂ then sparsityHadamard qVal s s₂ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun l _ ↦
        Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : d₁ = d ∧ l₁ = l ∧ j₁ = j
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        simp [h]
      · simp [h1]
    rw [hzero]
    have hne : ((d₁, l₁, s₁), j₁) ≠ ((d₂, l₂, s₂), j₂) := by
      intro heq
      apply h
      exact ⟨congrArg (fun t ↦ t.1.1) heq, congrArg (fun t ↦ t.1.2.1) heq,
        congrArg Prod.snd heq⟩
    simp [hne]

/-- Column oracle matrix `I_{data,del} ⊗ O_c` on `BEReg n qVal` (`Section E.2`). -/
def columnAncMatrix (n qVal : ℕ) : Matrix (BEReg n qVal) (BEReg n qVal) ℂ :=
  Matrix.of fun p q ↦
    if p.1.1 = q.1.1 ∧ p.1.2.1 = q.1.2.1 ∧ (p.1.2.2, p.2) = columnPerm (q.1.2.2, q.2) then 1
    else 0

/-- `columnAncMatrix n qVal` is unitary. -/
theorem columnAncMatrix_mem_unitaryGroup (n qVal : ℕ) :
    columnAncMatrix n qVal ∈ Matrix.unitaryGroup (BEReg n qVal) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨⟨d₁, l₁, s₁⟩, j₁⟩ ⟨⟨d₂, l₂, s₂⟩, j₂⟩
  rw [Matrix.mul_apply, sum_beReg]
  simp only [Matrix.conjTranspose_apply, columnAncMatrix, Matrix.of_apply, Matrix.one_apply]
  set c := columnPermInv (s₁, j₁)
  trans ∑ d : Bool, if d = d₁ then
      ∑ l : Bool, if l = l₁ then
        ∑ s : SparsityReg qVal, if s = c.1 then
          ∑ j : Fin (n ^ 3), if j = c.2 then
            (if d₂ = d₁ ∧ l₂ = l₁ ∧ (s₂, j₂) = (s₁, j₁) then (1 : ℂ) else 0)
          else 0
        else 0
      else 0
    else 0
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : d = d₁
    · subst hd; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = l₁
      · subst hl; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s = c.1
        · subst hs; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = c.2
          · subst hj
            have hcp : columnPerm (c.1, c.2) = (s₁, j₁) := columnPerm_columnPermInv (s₁, j₁)
            simp only [↓reduceIte, hcp, and_self, one_mul, apply_ite star, star_one, star_zero]
          · have hne : (s₁, j₁) ≠ columnPerm (c.1, j) := fun heq ↦ by
              have hinv := congrArg columnPermInv heq
              rw [columnPermInv_columnPerm] at hinv
              exact hj (congrArg Prod.snd hinv).symm
            simp [hj, hne]
        · simp only [hs, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : (s₁, j₁) ≠ columnPerm (s, j) := fun heq ↦ by
            have hinv := congrArg columnPermInv heq
            rw [columnPermInv_columnPerm] at hinv
            exact hs (congrArg Prod.fst hinv).symm
          simp [hne]
      · simp only [hl, ↓reduceIte]
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : l₁ ≠ l := Ne.symm hl
        simp [hne]
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : d₁ ≠ d := Ne.symm hd
      simp [hne]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hiff : (d₂ = d₁ ∧ l₂ = l₁ ∧ (s₂, j₂) = (s₁, j₁)) ↔
        ((d₁, l₁, s₁), j₁) = ((d₂, l₂, s₂), j₂) := by
      simp only [Prod.mk.injEq, eq_comm]
      tauto
    by_cases h : ((d₁, l₁, s₁), j₁) = ((d₂, l₂, s₂), j₂)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Middle Hermitian unitary `M_{mid} = O_t · O_{data} · O_{rg}` acting on `BEReg n qVal`,
given a value table `valTable` and a transposition-invariant out-of-range predicate `oor`
(`fig:GW_flow`, `main.tex:595-599, 728-738`). -/
noncomputable def midOracleMatrix {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool) :
    Matrix (BEReg n qVal) (BEReg n qVal) ℂ :=
  Matrix.of fun p q ↦
    if (p.1.2.2, p.2) = transpositionPerm (q.1.2.2, q.2) ∧
       p.1.2.1 = xor q.1.2.1 (oor (q.1.2.2, q.2)) then
      dataRotZ (valTable q.1.2.2.1 q.1.2.2.2.1) p.1.1 q.1.1
    else 0

/-- `midOracleMatrix` is Hermitian whenever `oor` is invariant under `O_t`. -/
theorem midOracleMatrix_isHermitian {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool)
    (hoor_symm : ∀ x, oor (transpositionPerm x) = oor x) :
    (midOracleMatrix valTable oor).IsHermitian := by
  ext ⟨⟨d₁, l₁, s₁⟩, j₁⟩ ⟨⟨d₂, l₂, s₂⟩, j₂⟩
  simp only [Matrix.conjTranspose_apply, midOracleMatrix, Matrix.of_apply]
  have hiff :
      ((s₂, j₂) = transpositionPerm (s₁, j₁) ∧ l₂ = xor l₁ (oor (s₁, j₁))) ↔
      ((s₁, j₁) = transpositionPerm (s₂, j₂) ∧ l₁ = xor l₂ (oor (s₂, j₂))) := by
    constructor
    · rintro ⟨ht, hl⟩
      have ht' : (s₁, j₁) = transpositionPerm (s₂, j₂) := by
        rw [ht, transpositionPerm_involutive]
      have hoor : oor (s₂, j₂) = oor (s₁, j₁) := by rw [ht, hoor_symm]
      refine ⟨ht', ?_⟩
      rw [hl, hoor]
      cases l₁ <;> cases oor (s₁, j₁) <;> rfl
    · rintro ⟨ht, hl⟩
      have ht' : (s₂, j₂) = transpositionPerm (s₁, j₁) := by
        rw [ht, transpositionPerm_involutive]
      have hoor : oor (s₁, j₁) = oor (s₂, j₂) := by rw [ht, hoor_symm]
      refine ⟨ht', ?_⟩
      rw [hl, hoor]
      cases l₂ <;> cases oor (s₂, j₂) <;> rfl
  by_cases h : (s₁, j₁) = transpositionPerm (s₂, j₂) ∧ l₁ = xor l₂ (oor (s₂, j₂))
  · have h' : (s₂, j₂) = transpositionPerm (s₁, j₁) ∧ l₂ = xor l₁ (oor (s₁, j₁)) := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hdv := transpositionPerm_section_val (s₂, j₂)
    have hs₁ : s₁ = (transpositionPerm (s₂, j₂)).1 := congrArg Prod.fst h.1
    rw [hs₁, hdv.1, hdv.2]
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (dataRotZ_isHermitian (valTable s₂.1 s₂.2.1)).eq d₁) d₂
  · have h' : ¬((s₂, j₂) = transpositionPerm (s₁, j₁) ∧ l₂ = xor l₁ (oor (s₁, j₁))) :=
      fun hp ↦ h (hiff.mp hp)
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), star_zero]

/-- `midOracleMatrix` is an involution whenever `oor` is invariant under `O_t`. -/
theorem midOracleMatrix_mul_self {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool)
    (hoor_symm : ∀ x, oor (transpositionPerm x) = oor x) :
    midOracleMatrix valTable oor * midOracleMatrix valTable oor = 1 := by
  ext ⟨⟨d₁, l₁, s₁⟩, j₁⟩ ⟨⟨d₂, l₂, s₂⟩, j₂⟩
  rw [Matrix.mul_apply, sum_beReg]
  simp only [midOracleMatrix, Matrix.of_apply, Matrix.one_apply]
  set x₂ := transpositionPerm (s₂, j₂)
  set lMid := xor l₂ (oor (s₂, j₂))
  have hdv := transpositionPerm_section_val (s₂, j₂)
  have hoor_x₂ : oor x₂ = oor (s₂, j₂) := hoor_symm (s₂, j₂)
  have hcollapse :
      (∑ d : Bool, ∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
        (if (s₁, j₁) = transpositionPerm (s, j) ∧ l₁ = xor l (oor (s, j)) then
            dataRotZ (valTable s.1 s.2.1) d₁ d else 0) *
        (if (s, j) = x₂ ∧ l = lMid then
            dataRotZ (valTable s₂.1 s₂.2.1) d d₂ else 0)) =
      if (s₁, j₁) = (s₂, j₂) ∧ l₁ = l₂ then
        ∑ d : Bool, dataRotZ (valTable s₂.1 s₂.2.1) d₁ d *
          dataRotZ (valTable s₂.1 s₂.2.1) d d₂
      else 0 := by
    have hinner : ∀ d : Bool,
        (∑ l : Bool, ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
          (if (s₁, j₁) = transpositionPerm (s, j) ∧ l₁ = xor l (oor (s, j)) then
              dataRotZ (valTable s.1 s.2.1) d₁ d else 0) *
          (if (s, j) = x₂ ∧ l = lMid then
              dataRotZ (valTable s₂.1 s₂.2.1) d d₂ else 0)) =
        if (s₁, j₁) = (s₂, j₂) ∧ l₁ = l₂ then
          dataRotZ (valTable s₂.1 s₂.2.1) d₁ d * dataRotZ (valTable s₂.1 s₂.2.1) d d₂
        else 0 := by
      intro d
      trans ∑ l : Bool, if l = lMid then
          ∑ s : SparsityReg qVal, if s = x₂.1 then
            ∑ j : Fin (n ^ 3), if j = x₂.2 then
              (if (s₁, j₁) = transpositionPerm x₂ ∧ l₁ = xor lMid (oor x₂) then
                dataRotZ (valTable x₂.1.1 x₂.1.2.1) d₁ d *
                  dataRotZ (valTable s₂.1 s₂.2.1) d d₂ else 0)
            else 0
          else 0
        else 0
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl : l = lMid
        · subst hl
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hs : s = x₂.1
          · subst hs
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j = x₂.2
            · subst hj
              simp only [↓reduceIte, Prod.mk.eta, and_self]
              split_ifs <;> simp
            · have hne : (x₂.1, j) ≠ x₂ := fun h ↦ hj (congrArg Prod.snd h)
              simp [hj, hne]
          · simp only [hs, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hne : (s, j) ≠ x₂ := fun h ↦ hs (congrArg Prod.fst h)
            simp [hne]
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp
      · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have htx : transpositionPerm x₂ = (s₂, j₂) := transpositionPerm_involutive (s₂, j₂)
        have hxl : xor lMid (oor x₂) = l₂ := by
          rw [hoor_x₂]; simp only [lMid]; cases l₂ <;> cases oor (s₂, j₂) <;> rfl
        rw [hdv.1, hdv.2, htx, hxl]
    simp_rw [hinner]
    split_ifs
    · rfl
    · simp
  rw [hcollapse]
  have hrot := congrFun (congrFun (dataRotZ_mul_self (valTable s₂.1 s₂.2.1)) d₁) d₂
  simp only [Matrix.mul_apply, Matrix.one_apply] at hrot
  rw [hrot]
  by_cases h : (s₁, j₁) = (s₂, j₂) ∧ l₁ = l₂
  · rcases h with ⟨h1, rfl⟩
    have hs : s₁ = s₂ := congrArg Prod.fst h1
    have hj : j₁ = j₂ := congrArg Prod.snd h1
    subst hs; subst hj
    simp [Prod.ext_iff]
  · have hne : ((d₁, l₁, s₁), j₁) ≠ ((d₂, l₂, s₂), j₂) := by
      intro heq
      cases heq
      exact h ⟨rfl, rfl⟩
    simp only [h, hne, ↓reduceIte]

/-- **Full Symmetric Block-Encoding Unitary `U` (`Section E.4`, `fig:GW_flow`)**:
`U = (I ⊗ H_s)(I ⊗ O_c)(O_t · O_data · O_rg)(I ⊗ O_c†)(I ⊗ H_s)`. -/
noncomputable def symmetricBEUnitary {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool)
    (hoor_symm : ∀ x, oor (transpositionPerm x) = oor x) :
    Matrix.unitaryGroup (BEReg n qVal) ℂ :=
  let H : Matrix.unitaryGroup (BEReg n qVal) ℂ :=
    ⟨hadamardAncMatrix n qVal, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        (hadamardAncMatrix_isHermitian n qVal).eq, hadamardAncMatrix_mul_self]⟩
  let Oc : Matrix.unitaryGroup (BEReg n qVal) ℂ :=
    ⟨columnAncMatrix n qVal, columnAncMatrix_mem_unitaryGroup n qVal⟩
  let M : Matrix.unitaryGroup (BEReg n qVal) ℂ :=
    ⟨midOracleMatrix valTable oor, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        (midOracleMatrix_isHermitian valTable oor hoor_symm).eq,
        midOracleMatrix_mul_self valTable oor hoor_symm]⟩
  (H * Oc) * M * star (H * Oc)

/-- **Hermiticity of `U_{G'}` (`main.tex:599`)**: the symmetric block-encoding circuit is
simultaneously unitary and Hermitian (`Uᴴ = U`). -/
theorem symmetricBEUnitary_isHermitian {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool)
    (hoor_symm : ∀ x, oor (transpositionPerm x) = oor x) :
    (symmetricBEUnitary valTable oor hoor_symm).val.IsHermitian := by
  unfold symmetricBEUnitary
  dsimp only
  simp only [Submonoid.coe_mul, Unitary.coe_star, Matrix.IsHermitian,
    Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    (midOracleMatrix_isHermitian valTable oor hoor_symm).eq, Matrix.mul_assoc]

/-- Exact entrywise formula for the upper-left `(beAncZero, beAncZero)` block of
`symmetricBEUnitary` (`main.tex:595-599, 721-745`). -/
theorem symmetricBEUnitary_block_apply {n qVal : ℕ}
    (valTable : SectionInd → Fin (2 ^ qVal) → ℝ)
    (oor : SparsityReg qVal × Fin (n ^ 3) → Bool)
    (hoor_symm : ∀ x, oor (transpositionPerm x) = oor x)
    (a b : Fin (n ^ 3)) :
    (symmetricBEUnitary valTable oor hoor_symm).val
      (beAncZero qVal, a) (beAncZero qVal, b) =
      (((2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
        ∑ x : SparsityReg qVal × Fin (n ^ 3),
          if oor x = false ∧ oracleRow x = a ∧ oracleCol x = b then
            (Real.cos (Real.arccos (valTable x.1.1 x.1.2.1)) : ℂ)
          else 0 := by
  let V : Matrix (BEReg n qVal) (BEReg n qVal) ℂ :=
    hadamardAncMatrix n qVal * columnAncMatrix n qVal
  have hV_row : ∀ (r : Fin (n ^ 3)) (p : BEReg n qVal),
      V (beAncZero qVal, r) p =
        if p.1.1 = false ∧ p.1.2.1 = false ∧ oracleCol (p.1.2.2, p.2) = r then
          ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹)
        else 0 := by
    intro r ⟨⟨d, l, s⟩, j⟩
    change (hadamardAncMatrix n qVal * columnAncMatrix n qVal)
      (beAncZero qVal, r) ((d, l, s), j) = _
    rw [Matrix.mul_apply, sum_beReg]
    simp only [hadamardAncMatrix, columnAncMatrix, Matrix.of_apply, beAncZero]
    let c := columnPerm (s, j)
    trans ∑ d' : Bool, if d' = d then
        ∑ l' : Bool, if l' = l then
          ∑ s' : SparsityReg qVal, if s' = c.1 then
            ∑ j' : Fin (n ^ 3), if j' = c.2 then
              (if false = d ∧ false = l ∧ r = c.2 then
                sparsityHadamard qVal (sparsityZero qVal) c.1 else 0)
            else 0
          else 0
        else 0
      else 0
    · refine Finset.sum_congr rfl fun d' _ ↦ ?_
      by_cases hd : d' = d
      · subst hd; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        by_cases hl : l' = l
        · subst hl; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          by_cases hs : s' = c.1
          · subst hs; simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            by_cases hj : j' = c.2
            · subst hj
              simp only [↓reduceIte, c, Prod.mk.eta, and_self, mul_one]
            · have hne : (c.1, j') ≠ columnPerm (s, j) := fun h ↦ hj (congrArg Prod.snd h)
              simp [hj, hne]
          · simp only [hs, ↓reduceIte]
            refine Finset.sum_eq_zero fun j' _ ↦ ?_
            have hne : (s', j') ≠ columnPerm (s, j) := fun h ↦ hs (congrArg Prod.fst h)
            simp [hne]
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
          simp
      · simp only [hd, ↓reduceIte]
        refine Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun s' _ ↦
          Finset.sum_eq_zero fun j' _ ↦ ?_
        simp
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sparsityHadamard_zero_left]
      have hiff : (false = d ∧ false = l ∧ r = c.2) ↔
          (d = false ∧ l = false ∧ oracleCol (s, j) = r) := by
        rw [oracleCol_eq]
        simp [c, eq_comm]
      by_cases h : d = false ∧ l = false ∧ oracleCol (s, j) = r
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hiff.mpr h)).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hiff.mp hp)).elim),
          ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
  have hU_eq : (symmetricBEUnitary valTable oor hoor_symm).val =
      V * midOracleMatrix valTable oor * Vᴴ := by
    unfold symmetricBEUnitary
    simp only [V, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul]
  rw [hU_eq, Matrix.mul_apply]
  have hsum1 :
      (∑ p : BEReg n qVal,
        (V * midOracleMatrix valTable oor) (beAncZero qVal, a) p *
          Vᴴ p (beAncZero qVal, b)) =
      ∑ q : BEReg n qVal, ∑ p : BEReg n qVal,
        V (beAncZero qVal, a) q * midOracleMatrix valTable oor q p *
          star (V (beAncZero qVal, b) p) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum1]
  have hsqrt_sq : ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
      star ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) =
      (((2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [Finset.sum_comm, sum_beReg]
  simp_rw [sum_beReg]
  have houter : ∀ (d : Bool) (l : Bool) (s : SparsityReg qVal) (j : Fin (n ^ 3)),
      (∑ d' : Bool, ∑ l' : Bool, ∑ s' : SparsityReg qVal, ∑ j' : Fin (n ^ 3),
        V (beAncZero qVal, a) ((d', l', s'), j') *
          midOracleMatrix valTable oor ((d', l', s'), j') ((d, l, s), j) *
          star (V (beAncZero qVal, b) ((d, l, s), j))) =
      if d = false ∧ l = false then
        (((2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
          (if oor (s, j) = false ∧ oracleRow (s, j) = a ∧ oracleCol (s, j) = b then
            (Real.cos (Real.arccos (valTable s.1 s.2.1)) : ℂ) else 0)
      else 0 := by
    intro d l s j
    rw [hV_row b ((d, l, s), j)]
    by_cases hdl : d = false ∧ l = false
    · rcases hdl with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      by_cases hcol : oracleCol (s, j) = b
      · simp only [hcol, ↓reduceIte]
        set tx := transpositionPerm (s, j)
        set lTgt := oor (s, j)
        trans ∑ d' : Bool, if d' = false then
            ∑ l' : Bool, if l' = lTgt then
              ∑ s' : SparsityReg qVal, if s' = tx.1 then
                ∑ j' : Fin (n ^ 3), if j' = tx.2 then
                  V (beAncZero qVal, a) ((false, lTgt, tx.1), tx.2) *
                    dataRotZ (valTable s.1 s.2.1) false false *
                    star ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹)
                else 0
              else 0
            else 0
          else 0
        · refine Finset.sum_congr rfl fun d' _ ↦ ?_
          by_cases hd' : d' = false
          · subst hd'; simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun l' _ ↦ ?_
            by_cases hl' : l' = lTgt
            · subst hl'; simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              by_cases hs' : s' = tx.1
              · subst hs'; simp only [↓reduceIte]
                refine Finset.sum_congr rfl fun j' _ ↦ ?_
                by_cases hj' : j' = tx.2
                · subst hj'
                  simp only [↓reduceIte, midOracleMatrix, Matrix.of_apply, tx, Prod.mk.eta, lTgt,
                    Bool.false_xor, and_self]
                · have hne : (tx.1, j') ≠ tx := fun h ↦ hj' (congrArg Prod.snd h)
                  simp [hj', midOracleMatrix, tx, hne]
              · simp only [hs', ↓reduceIte]
                refine Finset.sum_eq_zero fun j' _ ↦ ?_
                have hne : (s', j') ≠ tx := fun h ↦ hs' (congrArg Prod.fst h)
                simp [midOracleMatrix, tx, hne]
            · simp only [hl', ↓reduceIte]
              refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
              simp [midOracleMatrix, lTgt, hl']
          · simp only [hd']
            refine Finset.sum_eq_zero fun l' _ ↦ Finset.sum_eq_zero fun s' _ ↦
              Finset.sum_eq_zero fun j' _ ↦ ?_
            rw [hV_row a]
            simp
        · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hV_row a ((false, lTgt, tx.1), tx.2)]
          simp only [true_and, lTgt]
          have horow : oracleCol (tx.1, tx.2) = oracleRow (s, j) := by
            simpa [tx] using oracleCol_transposition (s, j)
          rw [horow, dataRotZ_apply]
          simp only [↓reduceIte, Bool.false_eq_true, mul_one]
          by_cases hoor : oor (s, j) = false ∧ oracleRow (s, j) = a
          · simp only [hoor, and_self, ↓reduceIte]
            calc
              ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
                  (Real.cos (Real.arccos (valTable s.1 s.2.1)) : ℂ) *
                  star ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹)
                = (((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
                    star ((Real.sqrt (2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹)) *
                    (Real.cos (Real.arccos (valTable s.1 s.2.1)) : ℂ) := by ring
              _ = _ := by rw [hsqrt_sq]
          · simp [hoor]
      · simp [hcol]
    · have hne : ¬(d = false ∧ l = false ∧ oracleCol (s, j) = b) :=
        fun ⟨h1, h2, _⟩ ↦ hdl ⟨h1, h2⟩
      simp [hdl, hne]
  simp_rw [houter]
  trans ∑ d : Bool, if d = false then
      ∑ l : Bool, if l = false then
        ∑ s : SparsityReg qVal, ∑ j : Fin (n ^ 3),
          (((2 ^ (qVal + 3) : ℕ) : ℂ)⁻¹) *
            (if oor (s, j) = false ∧ oracleRow (s, j) = a ∧ oracleCol (s, j) = b then
              (Real.cos (Real.arccos (valTable s.1 s.2.1)) : ℂ) else 0)
      else 0
    else 0
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : d = false
    · subst hd; simp only [↓reduceIte, true_and]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l = false
      · subst hl; simp
      · simp [hl]
    · simp [hd]
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    congr 1
    symm
    exact Fintype.sum_prod_type _

/-! ### 2. Concrete Block Encodings of `G'`, `G`, and `Δ` (`Section 4`, `Appendix E`) -/

/-- Value table for `normalizedPoissonMatrix P`: indexes the distinct nonzero entries in each
section `s` using `Fin (2 ^ qVal)`, padding unused slots with `0`. -/
noncomputable def poissonValTable {n : ℕ} (P : Poisson3DParams n) (qVal : ℕ)
    (s : SectionInd) (v : Fin (2 ^ qVal)) : ℝ :=
  if h : v.val < (sectionValues P s).card then
    (((sectionValues P s).equivFin.symm ⟨v.val, h⟩ : {x // x ∈ sectionValues P s}) : ℝ)
  else 0

/-- Full value-class out-of-range oracle `O_{rg}` for `G'` (`main.tex:595-598, 681-688, 747`):
returns `true` (out-of-range) iff geometric conditions 1–4 fail, `d^{val}` is a padding slot
(`v ≥ |sectionValues P s|`), or `G'_{i(d,m), j(d,m)} ≠ G'_d`. -/
noncomputable def poissonOor {n : ℕ} (P : Poisson3DParams n) (qVal : ℕ)
    (x : SparsityReg qVal × Fin (n ^ 3)) : Bool := by
  classical
  exact geomOutOfRange x.1.1 x.1.2.2 x.2 ||
    decide ((sectionValues P x.1.1).card ≤ x.1.2.1.val) ||
    decide (normalizedPoissonMatrix P (oracleRow x) (oracleCol x) ≠
      poissonValTable P qVal x.1.1 x.1.2.1)

/-- `poissonOor` is invariant under the transposition oracle `O_t`. -/
theorem poissonOor_transposition {n : ℕ} (P : Poisson3DParams n) (qVal : ℕ)
    (x : SparsityReg qVal × Fin (n ^ 3)) :
    poissonOor P qVal (transpositionPerm x) = poissonOor P qVal x := by
  classical
  have hdv := transpositionPerm_section_val x
  unfold poissonOor
  rw [geomOutOfRange_transposition, hdv.1, hdv.2, oracleRow_transposition, oracleCol_transposition,
    normalizedPoissonMatrix_symm P (oracleCol x) (oracleRow x)]

/-- **Main Appendix E Block-Encoding Theorem (`main.tex:291, 587-747`)**:
for any `n ≥ 1`, `P : Poisson3DParams n`, and value-register bit width `qVal` accommodating every
section's distinct nonzero entries (`∀ s, (sectionValues P s).card ≤ 2 ^ qVal`), the symmetric
circuit `symmetricBEUnitary` is a **Hermitian unitary `BlockEncoding`** of the rescaled 3D
heterogeneous Poisson matrix `G'` with subnormalization factor `2 * D = 2 ^ (qVal + 3)`. -/
noncomputable def poissonBlockEncoding {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) (qVal : ℕ)
    (hq : ∀ s : SectionInd, (sectionValues P s).card ≤ 2 ^ qVal) :
    BlockEncoding ((normalizedPoissonMatrix P).map Complex.ofReal)
      ((2 ^ (qVal + 3) : ℕ) : ℝ) (beAncZero qVal) where
  unitary := symmetricBEUnitary (poissonValTable P qVal) (poissonOor P qVal)
    (poissonOor_transposition P qVal)
  α_pos := by positivity
  is_block a b := by
    classical
    rw [symmetricBEUnitary_block_apply]
    simp only [Matrix.map_apply, Complex.ofReal_natCast]
    congr 1
    by_cases h0 : normalizedPoissonMatrix P a b = 0
    · rw [h0, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · exfalso
        rcases hx with ⟨hoor, hr, hc⟩
        simp only [poissonOor, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le,
          not_ne_iff] at hoor
        have hv_lt : x.1.2.1.val < (sectionValues P x.1.1).card := hoor.1.2
        have hval_eq : normalizedPoissonMatrix P a b = poissonValTable P qVal x.1.1 x.1.2.1 := by
          rw [← hr, ← hc]; exact hoor.2
        have hmem : poissonValTable P qVal x.1.1 x.1.2.1 ∈ sectionValues P x.1.1 := by
          unfold poissonValTable
          simp only [hv_lt, ↓reduceDIte]
          exact ((sectionValues P x.1.1).equivFin.symm ⟨x.1.2.1.val, hv_lt⟩).2
        have hne : poissonValTable P qVal x.1.1 x.1.2.1 ≠ 0 :=
          (mem_sectionValues.mp hmem).2
        exact hne (hval_eq.symm.trans h0)
      · rfl
    · have hstencil : a = b ∨ GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := by
        by_contra hnot
        push Not at hnot
        apply h0
        rw [normalizedPoissonMatrix_apply, poissonMatrix_eq_zero_of_not_adj P hnot.1 hnot.2,
          mul_zero]
      obtain ⟨⟨s₀, h₀, m₀⟩, ⟨hin₀, hr₀, hc₀⟩, huniq₀⟩ :=
        (inRange_row_col_bijection a b).mp hstencil
      have hinSec₀ : inSection s₀ a b := by
        have h := inSection_of_inRange (qVal := 0) (x := ((s₀, 0, h₀), m₀)) hin₀
        rwa [hr₀, hc₀] at h
      have hmem₀ : normalizedPoissonMatrix P a b ∈ sectionValues P s₀ :=
        mem_sectionValues.mpr ⟨⟨a, b, hinSec₀, rfl⟩, h0⟩
      let idx := (sectionValues P s₀).equivFin ⟨normalizedPoissonMatrix P a b, hmem₀⟩
      have hidx_lt : idx.val < 2 ^ qVal := lt_of_lt_of_le idx.isLt (hq s₀)
      let v₀ : Fin (2 ^ qVal) := ⟨idx.val, hidx_lt⟩
      let x₀ : SparsityReg qVal × Fin (n ^ 3) := ((s₀, v₀, h₀), m₀)
      have hval₀ : poissonValTable P qVal s₀ v₀ = normalizedPoissonMatrix P a b := by
        unfold poissonValTable
        simp only [v₀, idx.isLt, ↓reduceDIte, Fin.eta]
        simp only [idx, Equiv.symm_apply_apply]
      have hr_x₀ : oracleRow x₀ = a :=
        (oracleRow_congr_val s₀ v₀ 0 h₀ m₀).trans hr₀
      have hc_x₀ : oracleCol x₀ = b :=
        (oracleCol_congr_val s₀ v₀ 0 h₀ m₀).trans hc₀
      have hoor_x₀ : poissonOor P qVal x₀ = false := by
        simp only [poissonOor, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le,
          not_ne_iff]
        exact ⟨⟨hin₀, idx.isLt⟩, by rw [hr_x₀, hc_x₀, hval₀]⟩
      have honly : ∀ x : SparsityReg qVal × Fin (n ^ 3),
          (poissonOor P qVal x = false ∧ oracleRow x = a ∧ oracleCol x = b) ↔ x = x₀ := by
        intro x
        constructor
        · rintro ⟨hoor, hr, hc⟩
          simp only [poissonOor, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le,
            not_ne_iff] at hoor
          have hr0 : oracleRow (qVal := 0) ((x.1.1, 0, x.1.2.2), x.2) = a :=
            (oracleRow_congr_val x.1.1 0 x.1.2.1 x.1.2.2 x.2).trans hr
          have hc0 : oracleCol (qVal := 0) ((x.1.1, 0, x.1.2.2), x.2) = b :=
            (oracleCol_congr_val x.1.1 0 x.1.2.1 x.1.2.2 x.2).trans hc
          have ht : (x.1.1, x.1.2.2, x.2) = (s₀, h₀, m₀) :=
            huniq₀ (x.1.1, x.1.2.2, x.2) ⟨hoor.1.1, hr0, hc0⟩
          have hs_eq : x.1.1 = s₀ := congrArg Prod.fst ht
          have hh_eq : x.1.2.2 = h₀ := congrArg (fun t ↦ t.2.1) ht
          have hm_eq : x.2 = m₀ := congrArg (fun t ↦ t.2.2) ht
          rcases x with ⟨⟨s, v, h⟩, m⟩
          dsimp only at hs_eq hh_eq hm_eq hoor hr hc
          subst hs_eq; subst hh_eq; subst hm_eq
          have hv_lt : v.val < (sectionValues P s).card := hoor.1.2
          have hv_eq_val : poissonValTable P qVal s v = normalizedPoissonMatrix P a b := by
            rw [← hr, ← hc]; exact hoor.2.symm
          have hv_fin : (⟨v.val, hv_lt⟩ : Fin (sectionValues P s).card) = idx := by
            apply (sectionValues P s).equivFin.symm.injective
            apply Subtype.ext
            simp only [idx, Equiv.symm_apply_apply]
            simpa [poissonValTable, hv_lt] using hv_eq_val
          have hv_eq : v = v₀ := Fin.ext (by simpa [v₀] using congrArg Fin.val hv_fin)
          subst hv_eq; rfl
        · rintro rfl
          exact ⟨hoor_x₀, hr_x₀, hc_x₀⟩
      have hsum_eq :
          (∑ x : SparsityReg qVal × Fin (n ^ 3),
            if poissonOor P qVal x = false ∧ oracleRow x = a ∧ oracleCol x = b then
              (Real.cos (Real.arccos (poissonValTable P qVal x.1.1 x.1.2.1)) : ℂ)
            else 0) =
          (Real.cos (Real.arccos (poissonValTable P qVal s₀ v₀)) : ℂ) := by
        trans ∑ x : SparsityReg qVal × Fin (n ^ 3),
            if x = x₀ then (Real.cos (Real.arccos (poissonValTable P qVal s₀ v₀)) : ℂ) else 0
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x = x₀
          · subst hx; simp only [honly, ↓reduceIte]; rfl
          · have hnot : ¬(poissonOor P qVal x = false ∧ oracleRow x = a ∧ oracleCol x = b) :=
              fun hp ↦ hx ((honly x).mp hp)
            simp [hx, hnot]
        · simp
      rw [hsum_eq, hval₀]
      have habs := normalizedPoissonMatrix_entry_abs_le_one P hn a b
      exact_mod_cast Real.cos_arccos (neg_le_of_abs_le habs) (le_of_abs_le habs)

/-- The block-encoding unitary for `G'` is Hermitian (`main.tex:599`). -/
theorem poissonBlockEncoding_isHermitian {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n) (qVal : ℕ)
    (hq : ∀ s : SectionInd, (sectionValues P s).card ≤ 2 ^ qVal) :
    (poissonBlockEncoding P hn qVal hq).unitary.val.IsHermitian :=
  symmetricBEUnitary_isHermitian _ _ (poissonOor_transposition P qVal)

/-- The same unitary directly block-encodes the unnormalized matrix `G` with subnormalization
factor `2^{qVal+3} · a_max · n² = 2D · a_max · N^{2/3}` (`main.tex:260, 307`). -/
noncomputable def poissonBlockEncodingUnnormalized {n : ℕ} (P : Poisson3DParams n) (hn : 0 < n)
    (qVal : ℕ) (hq : ∀ s : SectionInd, (sectionValues P s).card ≤ 2 ^ qVal) :
    BlockEncoding ((poissonMatrix P).map Complex.ofReal)
      (((2 ^ (qVal + 3) : ℕ) : ℝ) * (P.aMax * (n : ℝ) ^ 2)) (beAncZero qVal) where
  unitary := (poissonBlockEncoding P hn qVal hq).unitary
  α_pos := by
    have h1 : (0 : ℝ) < (2 ^ (qVal + 3) : ℕ) := by positivity
    have h2 := P.aMax_pos hn
    have h3 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  is_block a b := by
    have h := (poissonBlockEncoding P hn qVal hq).is_block a b
    rw [h]
    simp only [Matrix.map_apply, normalizedPoissonMatrix_apply, Complex.ofReal_mul,
      Complex.ofReal_inv, mul_inv]
    ring

/-- **Uniform 3D Discrete Laplacian Special Case (footnote `main.tex:276`)**:
value table `6/12` on `diag` and `-1/12` on off-diagonal sections for `qVal = 0`. -/
noncomputable def laplacian3DValTable (s : SectionInd) (_ : Fin (2 ^ 0)) : ℝ :=
  match s with
  | .diag => (6 : ℝ) / 12
  | _ => -(1 : ℝ) / 12

/-- Explicit Hermitian unitary block encoding of `(1/12) • laplacian3D n` with factor `8`,
using purely the geometric out-of-range conditions 1–4 (`qVal = 0`, `D = 4`, `2D = 8`). -/
noncomputable def laplacian3DBlockEncoding (n : ℕ) :
    BlockEncoding ((((12 : ℝ)⁻¹ • laplacian3D n).map Complex.ofReal)) 8 (beAncZero 0) where
  unitary := symmetricBEUnitary laplacian3DValTable
    (fun x ↦ geomOutOfRange x.1.1 x.1.2.2 x.2)
    (fun x ↦ geomOutOfRange_transposition x)
  α_pos := by norm_num
  is_block a b := by
    have h8 : ((8 : ℝ) : ℂ) = ((2 ^ (0 + 3) : ℕ) : ℂ) := by norm_num
    rw [symmetricBEUnitary_block_apply, ← h8]
    congr 1
    by_cases hst : a = b ∨ GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b)
    · obtain ⟨⟨s₀, h₀, m₀⟩, ⟨hin₀, hr₀, hc₀⟩, huniq₀⟩ :=
        (inRange_row_col_bijection a b).mp hst
      let x₀ : SparsityReg 0 × Fin (n ^ 3) := ((s₀, 0, h₀), m₀)
      have honly : ∀ x : SparsityReg 0 × Fin (n ^ 3),
          (geomOutOfRange x.1.1 x.1.2.2 x.2 = false ∧ oracleRow x = a ∧ oracleCol x = b) ↔
            x = x₀ := by
        intro x
        constructor
        · rintro ⟨hin, hr, hc⟩
          have hr0 : oracleRow (qVal := 0) ((x.1.1, 0, x.1.2.2), x.2) = a :=
            (oracleRow_congr_val x.1.1 0 x.1.2.1 x.1.2.2 x.2).trans hr
          have hc0 : oracleCol (qVal := 0) ((x.1.1, 0, x.1.2.2), x.2) = b :=
            (oracleCol_congr_val x.1.1 0 x.1.2.1 x.1.2.2 x.2).trans hc
          have ht := huniq₀ (x.1.1, x.1.2.2, x.2) ⟨hin, hr0, hc0⟩
          rcases x with ⟨⟨s, v, h⟩, m⟩
          have hv' : v = 0 := Fin.ext (by omega)
          have hs : s = s₀ := congrArg Prod.fst ht
          have hh : h = h₀ := congrArg (fun t ↦ t.2.1) ht
          have hm : m = m₀ := congrArg (fun t ↦ t.2.2) ht
          subst hv'; subst hs; subst hh; subst hm; rfl
        · rintro rfl; exact ⟨hin₀, hr₀, hc₀⟩
      have hsum : (∑ x : SparsityReg 0 × Fin (n ^ 3),
            if geomOutOfRange x.1.1 x.1.2.2 x.2 = false ∧ oracleRow x = a ∧ oracleCol x = b then
              (Real.cos (Real.arccos (laplacian3DValTable x.1.1 x.1.2.1)) : ℂ)
            else 0) =
          (Real.cos (Real.arccos (laplacian3DValTable s₀ 0)) : ℂ) := by
        trans ∑ x : SparsityReg 0 × Fin (n ^ 3),
            if x = x₀ then (Real.cos (Real.arccos (laplacian3DValTable s₀ 0)) : ℂ) else 0
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x = x₀
          · subst hx; simp only [honly, ↓reduceIte]; rfl
          · have hnot : ¬(geomOutOfRange x.1.1 x.1.2.2 x.2 = false ∧ oracleRow x = a ∧
                oracleCol x = b) := fun hp ↦ hx ((honly x).mp hp)
            simp [hx, hnot]
        · simp
      rw [hsum]
      have habs : |laplacian3DValTable s₀ 0| ≤ 1 := by
        cases s₀ <;> norm_num [laplacian3DValTable]
      rw [Real.cos_arccos (neg_le_of_abs_le habs) (le_of_abs_le habs)]
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, laplacian3D_apply]
      cases s₀ with
      | diag =>
        have hrc := inRange_row_col_coords (qVal := 0) (v := 0) hin₀
        have hab : a = b := by rw [← hr₀, ← hc₀, hrc.2.1, hrc.2.2]
        subst hab
        simp only [↓reduceIte, laplacian3DValTable]
        norm_num
      | dirZ =>
        have hne : a ≠ b := by
          have h := inRange_row_ne_col_of_ne_diag (x := x₀) hin₀ SectionInd.noConfusion
          rwa [hr₀, hc₀] at h
        have hadj : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := hst.resolve_left hne
        simp only [hne, hadj, ↓reduceIte, laplacian3DValTable]
        norm_num
      | dirY =>
        have hne : a ≠ b := by
          have h := inRange_row_ne_col_of_ne_diag (x := x₀) hin₀ SectionInd.noConfusion
          rwa [hr₀, hc₀] at h
        have hadj : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := hst.resolve_left hne
        simp only [hne, hadj, ↓reduceIte, laplacian3DValTable]
        norm_num
      | dirX =>
        have hne : a ≠ b := by
          have h := inRange_row_ne_col_of_ne_diag (x := x₀) hin₀ SectionInd.noConfusion
          rwa [hr₀, hc₀] at h
        have hadj : GridAdj ((gridEquiv n).symm a) ((gridEquiv n).symm b) := hst.resolve_left hne
        simp only [hne, hadj, ↓reduceIte, laplacian3DValTable]
        norm_num
    · push Not at hst
      simp only [Matrix.map_apply, Matrix.smul_apply, laplacian3D_apply,
        hst.1, hst.2, ↓reduceIte, smul_zero, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with hx
      · exfalso
        have hst' := inRange_implies_stencil hx.1
        rw [hx.2.1, hx.2.2] at hst'
        rcases hst' with h1 | h2
        · exact hst.1 h1
        · exact hst.2 h2
      · rfl

/-! ### 3. Gate Complexity and End-to-End QLS Runtime Scaling (`main.tex:291, 308, 477, 744`) -/

/-- Explicit upper bound on the gate complexity of the block-encoding circuit:
`O(log₂ N + D' log₂ D')` (additions `O(log₂ N)` + control-`D'` out-of-range oracle
`O((D - D') log₂ D') = O(D' log₂ D')`, `main.tex:720, 744`). -/
theorem control_D_gate_bound {D' : ℕ} (hD' : 4 ≤ D') :
    let D := 2 ^ Nat.clog 2 D'
    (D - D') * Nat.clog 2 D' ≤ D' * Nat.clog 2 D' := by
  intro D
  have h := (padding_relations (N := 1) hD').2.2.1
  exact Nat.mul_le_mul_right _ (le_of_lt h)

/-- When `4 ≤ D' ≤ 4 · D^{init}` (`main.tex:602, 744`),
`log₂ N + D' · log₂ D' = O(log₂ N + D^{init} · log₂ D^{init})` with explicit constants. -/
theorem blockEncoding_gate_complexity_relabeled {N Dinit D' : ℕ} (hDinit : 2 ≤ Dinit)
    (hD'_le : D' ≤ 4 * Dinit) :
    (Real.log (N : ℝ) + (D' : ℝ) * Real.log (D' : ℝ)) ≤
      Real.log (N : ℝ) + 12 * ((Dinit : ℝ) * Real.log (Dinit : ℝ)) := by
  have hDinit_ge2 : (2 : ℝ) ≤ Dinit := by exact_mod_cast hDinit
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogD_ge : Real.log 2 ≤ Real.log (Dinit : ℝ) :=
    Real.log_le_log (by norm_num) hDinit_ge2
  by_cases hD'0 : D' = 0
  · subst hD'0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero]
    have : 0 ≤ (Dinit : ℝ) * Real.log (Dinit : ℝ) := by nlinarith
    linarith
  · have hD'_pos : (0 : ℝ) < D' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD'0)
    have hD'_leR : (D' : ℝ) ≤ 4 * (Dinit : ℝ) := by exact_mod_cast hD'_le
    have hlog_le : Real.log (D' : ℝ) ≤ Real.log (4 * (Dinit : ℝ)) :=
      Real.log_le_log hD'_pos hD'_leR
    have hlog4 : Real.log (4 * (Dinit : ℝ)) = 2 * Real.log 2 + Real.log (Dinit : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      ring
    have hlog_bound : Real.log (D' : ℝ) ≤ 3 * Real.log (Dinit : ℝ) := by linarith
    have hmul : (D' : ℝ) * Real.log (D' : ℝ) ≤
        (4 * (Dinit : ℝ)) * (3 * Real.log (Dinit : ℝ)) := by
      by_cases hlog_nn : 0 ≤ Real.log (D' : ℝ)
      · exact mul_le_mul hD'_leR hlog_bound hlog_nn (by linarith)
      · have hneg : (D' : ℝ) * Real.log (D' : ℝ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hD'_pos) (le_of_not_ge hlog_nn)
        have hpos : 0 ≤ (4 * (Dinit : ℝ)) * (3 * Real.log (Dinit : ℝ)) := by nlinarith
        linarith
    linarith

/-- **End-to-End QLS Runtime Scaling Bound (`main.tex:60, 74, 308, 477, 545`)**:
combining `κ ≤ c_κ · N^{2/3}` (Section 5 / Appendix A), `F ≤ c_F · (log N)^p` (Appendix B),
`D ≤ 2 F^{12}` (Section 4), block-encoding cost `≤ c_U · (log N + D log D)` (Appendix E),
and QLS runtime `T = κ · cost(U_{G'}) · log(1/ε)`, there exists a polynomial degree `q = 12 p + 1`
and constant `C > 0` independent of `N` and `ε` such that
`T ≤ C · N^{2/3} · (log N)^q · log(1/ε)` for all `n ≥ 2` (`N = n³ ≥ 8`). -/
theorem qls_runtime_polylog_bound {cκ cF cU : ℝ} {p : ℕ}
    (hcκ : 0 ≤ cκ) (hcF : 1 ≤ cF) (hcU : 0 ≤ cU)
    {n : ℕ} (hn : 2 ≤ n) {κ F D costU logInvEps : ℝ}
    (hκ : κ ≤ cκ * ((n ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    (hF : F ≤ cF * (Real.log ((n ^ 3 : ℕ) : ℝ)) ^ p)
    (hF1 : 1 ≤ F)
    (hD : D ≤ 2 * F ^ 12)
    (hD1 : 1 ≤ D)
    (hcostU : costU ≤ cU * (Real.log ((n ^ 3 : ℕ) : ℝ) + D * Real.log D))
    (hcost0 : 0 ≤ costU)
    (heps : 0 ≤ logInvEps) :
    κ * costU * logInvEps ≤
      (cκ * cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
        ((n ^ 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log ((n ^ 3 : ℕ) : ℝ)) ^ (12 * p + 1) * logInvEps := by
  set N : ℝ := ((n ^ 3 : ℕ) : ℝ)
  have hN_ge8 : (8 : ℝ) ≤ N := by
    have h8 : 8 ≤ n ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    change (8 : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ)
    exact_mod_cast h8
  have hlogN_ge1 : 1 ≤ Real.log N := by
    have he : Real.exp 1 ≤ 8 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at hhalf
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hhalf (le_of_lt hpos)
        rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
        linarith
      have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he.trans hN_ge8)
  have hlogN_pos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlogN_ge1
  have hD_bound : D ≤ (2 * cF ^ 12) * (Real.log N) ^ (12 * p) := by
    calc
      D ≤ 2 * F ^ 12 := hD
      _ ≤ 2 * (cF * (Real.log N) ^ p) ^ 12 := by
        gcongr
      _ = (2 * cF ^ 12) * (Real.log N) ^ (12 * p) := by
        rw [mul_pow, ← pow_mul]; ring
  have hlogD_bound : Real.log D ≤ (Real.log (2 * cF ^ 12) + 12 * p) * Real.log N := by
    have h2cF_pos : 0 < 2 * cF ^ 12 := by positivity
    have hlog_le : Real.log D ≤ Real.log ((2 * cF ^ 12) * (Real.log N) ^ (12 * p)) :=
      Real.log_le_log (by linarith) hD_bound
    rw [Real.log_mul (ne_of_gt h2cF_pos) (pow_ne_zero _ (ne_of_gt hlogN_pos)),
      Real.log_pow] at hlog_le
    have hloglog : Real.log (Real.log N) ≤ Real.log N := by
      have := Real.log_le_sub_one_of_pos hlogN_pos
      linarith
    have hlog2cF_nn : 0 ≤ Real.log (2 * cF ^ 12) := by
      apply Real.log_nonneg
      have : 1 ≤ cF ^ 12 := one_le_pow₀ hcF
      linarith
    have h1 : Real.log (2 * cF ^ 12) ≤ Real.log (2 * cF ^ 12) * Real.log N :=
      le_mul_of_one_le_right hlog2cF_nn hlogN_ge1
    have h2 : ((12 * p : ℕ) : ℝ) * Real.log (Real.log N) ≤
        ((12 * p : ℕ) : ℝ) * Real.log N :=
      mul_le_mul_of_nonneg_left hloglog (Nat.cast_nonneg _)
    push_cast at hlog_le h2
    linarith
  have hDlogD_bound : D * Real.log D ≤
      (2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p)) * (Real.log N) ^ (12 * p + 1) := by
    have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD1
    have hD_nn : 0 ≤ (2 * cF ^ 12) * (Real.log N) ^ (12 * p) := by positivity
    calc
      D * Real.log D
        ≤ ((2 * cF ^ 12) * (Real.log N) ^ (12 * p)) *
            ((Real.log (2 * cF ^ 12) + 12 * p) * Real.log N) :=
          mul_le_mul hD_bound hlogD_bound hlogD_nn hD_nn
      _ = (2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p)) * (Real.log N) ^ (12 * p + 1) := by
          rw [pow_succ]; ring
  have hlogN_le_pow : Real.log N ≤ (Real.log N) ^ (12 * p + 1) := by
    calc
      Real.log N = (Real.log N) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log N) ^ (12 * p + 1) := pow_le_pow_right₀ hlogN_ge1 (by omega)
  have hcost_bound : costU ≤
      (cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
        (Real.log N) ^ (12 * p + 1) := by
    calc
      costU ≤ cU * (Real.log N + D * Real.log D) := hcostU
      _ ≤ cU * ((Real.log N) ^ (12 * p + 1) +
            (2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p)) *
              (Real.log N) ^ (12 * p + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hlogN_le_pow hDlogD_bound) hcU
      _ = (cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
            (Real.log N) ^ (12 * p + 1) := by ring
  have hκ_cost : κ * costU ≤
      (cκ * cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
        N ^ ((2 : ℝ) / 3) * (Real.log N) ^ (12 * p + 1) := by
    have hκ_rhs_nn : 0 ≤ cκ * N ^ ((2 : ℝ) / 3) := by positivity
    calc
      κ * costU ≤ (cκ * N ^ ((2 : ℝ) / 3)) *
            ((cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
              (Real.log N) ^ (12 * p + 1)) :=
          mul_le_mul hκ hcost_bound hcost0 hκ_rhs_nn
      _ = (cκ * cU * (1 + 2 * cF ^ 12 * (Real.log (2 * cF ^ 12) + 12 * p))) *
            N ^ ((2 : ℝ) / 3) * (Real.log N) ^ (12 * p + 1) := by ring
  exact mul_le_mul_of_nonneg_right hκ_cost heps

end Papers.arxiv_2508_07125
