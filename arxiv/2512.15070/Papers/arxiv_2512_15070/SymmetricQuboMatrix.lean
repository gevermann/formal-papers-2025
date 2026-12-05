module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15070.DecomposedQubo
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric QUBO Matrices for Full, Reduced, and Decomposed MIP Symmetry Detection

Explicit symmetric quadratic unconstrained binary optimization (QUBO) matrices $Q = Q^T$,
constant offsets, and unordered quadratic term counts (`quboTermCount`) connecting the Full,
Reduced, and variable-class Decomposed symmetry-detecting penalty Hamiltonians to the pure
quadratic form $\min_{x \in \{0, 1\}^q} \sum_{a, b} Q_{ab} x_a x_b$ and upstream
`Optimization.Qubo.quboObj` and `Optimization.Qubo.IsQUBOMinSol`.

## Main declarations

- **Constant-shift invariance, pure quadratic QUBO sums, and `# QUBO Terms` bounds**:
  `Papers.arxiv_2512_15070.quboObj_zero_linear_eq_sum`,
  `Papers.arxiv_2512_15070.quboObj_zero_linear_zero_const_eq_sum`,
  `Papers.arxiv_2512_15070.quboPairCoeff`,
  `Papers.arxiv_2512_15070.quboPairMonomial`,
  `Papers.arxiv_2512_15070.quboTerms`,
  `Papers.arxiv_2512_15070.quboTermCount`,
  `Papers.arxiv_2512_15070.quboTermCount_le`,
  `Papers.arxiv_2512_15070.quboTermCount_submatrix_le`,
  `Papers.arxiv_2512_15070.quboObj_zero_linear_zero_const_eq_sum_sym2`,
  `Papers.arxiv_2512_15070.quboObj_zero_linear_zero_const_eq_sum_quboTerms`,
  `Papers.arxiv_2512_15070.isQUBOMinSol_const_shift_iff`.
- **Full QUBO symmetric matrix and unconditional minimizer characterization**:
  `Papers.arxiv_2512_15070.FullQuboIdx`, `Papers.arxiv_2512_15070.card_fullQuboIdx`,
  `Papers.arxiv_2512_15070.fullQuboVecEquiv`,
  `Papers.arxiv_2512_15070.isBinaryVec_fullQuboVecEquiv_iff`,
  `Papers.arxiv_2512_15070.fullQuboConst`,
  `Papers.arxiv_2512_15070.MipProblem.fullQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.isSymm_fullQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.fullQuboMatrix_inl_inl`,
  `Papers.arxiv_2512_15070.MipProblem.fullQuboMatrix_inr_inr`,
  `Papers.arxiv_2512_15070.MipProblem.fullQuboMatrix_quboTermCount_le`,
  `Papers.arxiv_2512_15070.MipProblem.quboObj_fullQuboMatrix_eq_hFull`,
  `Papers.arxiv_2512_15070.MipProblem.sum_fullQuboMatrix_add_const_eq_hFull`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_fullQuboMatrix_iff`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_fullQuboMatrix_iff_exists_symm`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_fullQuboMatrix_one`,
  `Papers.arxiv_2512_15070.MipProblem.isLeast_quboObj_fullQuboMatrix`.
- **Reduced QUBO symmetric matrix and unconditional minimizer characterization**:
  `Papers.arxiv_2512_15070.MipProblem.ReducedQuboIdx`,
  `Papers.arxiv_2512_15070.MipProblem.card_reducedQuboIdx`,
  `Papers.arxiv_2512_15070.MipProblem.reducedQuboVecEquiv`,
  `Papers.arxiv_2512_15070.MipProblem.isBinaryVec_reducedQuboVecEquiv_iff`,
  `Papers.arxiv_2512_15070.MipProblem.reducedQuboEmb`,
  `Papers.arxiv_2512_15070.MipProblem.reducedQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.isSymm_reducedQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.reducedQuboMatrix_quboTermCount_le`,
  `Papers.arxiv_2512_15070.MipProblem.reducedQuboMatrix_quboTermCount_le_full`,
  `Papers.arxiv_2512_15070.MipProblem.quboObj_reducedQuboMatrix_eq_hReduced`,
  `Papers.arxiv_2512_15070.MipProblem.sum_reducedQuboMatrix_add_const_eq_hReduced`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_reducedQuboMatrix_iff`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_reducedQuboMatrix_iff_exists_symm`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_reducedQuboMatrix_one`,
  `Papers.arxiv_2512_15070.MipProblem.isLeast_quboObj_reducedQuboMatrix`.
- **Decomposed QUBO symmetric matrix and unconditional minimizer characterization**:
  `Papers.arxiv_2512_15070.MipProblem.DecompQuboIdx`,
  `Papers.arxiv_2512_15070.MipProblem.card_decompQuboIdx`,
  `Papers.arxiv_2512_15070.MipProblem.decompQuboVecEquiv`,
  `Papers.arxiv_2512_15070.MipProblem.isBinaryVec_decompQuboVecEquiv_iff`,
  `Papers.arxiv_2512_15070.MipProblem.decompQuboEmb`,
  `Papers.arxiv_2512_15070.MipProblem.decompQuboConst`,
  `Papers.arxiv_2512_15070.MipProblem.decompQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.isSymm_decompQuboMatrix`,
  `Papers.arxiv_2512_15070.MipProblem.decompQuboMatrix_quboTermCount_le`,
  `Papers.arxiv_2512_15070.MipProblem.quboObj_decompQuboMatrix_eq_hDecomp`,
  `Papers.arxiv_2512_15070.MipProblem.sum_decompQuboMatrix_add_const_eq_hDecomp`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_decompQuboMatrix_iff`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_decompQuboMatrix_iff_exists_symm`,
  `Papers.arxiv_2512_15070.MipProblem.isQUBOMinSol_decompQuboMatrix_one`,
  `Papers.arxiv_2512_15070.MipProblem.isLeast_quboObj_decompQuboMatrix`.

## Source correspondence

Formalizes the canonical pure-quadratic QUBO representation of Figure 1
(`\label{fig:generic-qubo}`, lines 76–83) specialized to the Full, Reduced, and Decomposed MIP
symmetry-detecting QUBOs of Sections 2.2 and 2.3 (`\label{prop:full}`,
lines 149–212 and 296–316) as well as the `# QUBO Terms` quadratic interaction count and
`# QUBO Terms ≤ q_Reduced (q_Reduced + 1) / 2` bound of Section 3.3 and Appendix Table 1
(`\label{tab:dwave-embeddings}`, lines 397 and 416–435) of `00ipco.tex` (`arXiv:2512.15070v1`).
All results are proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_15070

open scoped Matrix
open PaperLib

/-! ### 1. Pure quadratic QUBO objectives, constant shifts, and symmetric penalty algebra -/

/-- Expansion of `Optimization.Qubo.quboObj Q 0 c x` with zero linear term into a double
coordinate sum plus constant offset `c`. -/
theorem quboObj_zero_linear_eq_sum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (c : ℝ)
    (x : ι → ℝ) :
    Optimization.Qubo.quboObj Q 0 c x = (∑ a, ∑ b, Q a b * x a * x b) + c := by
  rw [Optimization.Qubo.quboObj_eq_sum]; simp

/-- Expansion of `Optimization.Qubo.quboObj Q 0 0 x` as the pure homogeneous quadratic form
$\sum_{a, b} Q_{a b} x_a x_b$. -/
theorem quboObj_zero_linear_zero_const_eq_sum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    Optimization.Qubo.quboObj Q 0 0 x = ∑ a, ∑ b, Q a b * x a * x b := by
  rw [quboObj_zero_linear_eq_sum, add_zero]

/-- Combined quadratic coefficient on an unordered index pair `s = {a, b} : Sym2 ι`:
diagonal entry `Q a a` when `a = b`, and symmetrized off-diagonal sum `Q a b + Q b a` when
`a ≠ b`. -/
def quboPairCoeff {ι : Type*} [DecidableEq ι] (Q : Matrix ι ι ℝ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun a b ↦ if a = b then Q a a else Q a b + Q b a, fun a b ↦ by
    by_cases h : a = b
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, add_comm]⟩

lemma quboPairCoeff_def {ι : Type*} [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    quboPairCoeff Q =
      Sym2.lift ⟨fun a b ↦ if a = b then Q a a else Q a b + Q b a, fun a b ↦ by
        by_cases h : a = b
        · subst h; rfl
        · simp only [h, Ne.symm h, ↓reduceIte, add_comm]⟩ := by rfl

@[simp, grind =]
lemma quboPairCoeff_mk {ι : Type*} [DecidableEq ι] (Q : Matrix ι ι ℝ) (a b : ι) :
    quboPairCoeff Q s(a, b) = if a = b then Q a a else Q a b + Q b a := by rfl

lemma quboPairCoeff_mk_of_isSymm {ι : Type*} [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) (a b : ι) :
    quboPairCoeff Q s(a, b) = if a = b then Q a a else 2 * Q a b := by
  rw [quboPairCoeff_mk]
  split_ifs
  · rfl
  · rw [hQ.apply b a, two_mul]

/-- Quadratic monomial `x a * x b` associated with an unordered index pair `{a, b} : Sym2 ι`. -/
def quboPairMonomial {ι : Type*} (x : ι → ℝ) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun a b ↦ x a * x b, fun a b ↦ mul_comm (x a) (x b)⟩

lemma quboPairMonomial_def {ι : Type*} (x : ι → ℝ) :
    quboPairMonomial x =
      Sym2.lift ⟨fun a b ↦ x a * x b, fun a b ↦ mul_comm (x a) (x b)⟩ := by rfl

@[simp, grind =]
lemma quboPairMonomial_mk {ι : Type*} (x : ι → ℝ) (a b : ι) :
    quboPairMonomial x s(a, b) = x a * x b := by rfl

/-- Finset of unordered index pairs `{a, b} : Sym2 ι` carrying a nonzero quadratic QUBO
coefficient `quboPairCoeff Q {a, b} ≠ 0`. -/
noncomputable def quboTerms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Finset (Sym2 ι) :=
  @Finset.filter (Sym2 ι) (fun s ↦ quboPairCoeff Q s ≠ 0) (Classical.decPred _) Finset.univ

lemma quboTerms_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    quboTerms Q =
      @Finset.filter (Sym2 ι) (fun s ↦ quboPairCoeff Q s ≠ 0)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_quboTerms_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {s : Sym2 ι} :
    s ∈ quboTerms Q ↔ quboPairCoeff Q s ≠ 0 := by
  simp [quboTerms]

theorem mem_quboTerms_mk_iff_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (a b : ι) :
    s(a, b) ∈ quboTerms Q ↔ Q a b ≠ 0 ∨ Q b a ≠ 0 := by
  rw [mem_quboTerms_iff, quboPairCoeff_mk_of_isSymm hQ a b]
  split_ifs with h
  · subst h; simp
  · rw [hQ.apply b a, or_self]
    exact mul_ne_zero_iff_left two_ne_zero

/-- Number of nonzero unordered quadratic terms (`# QUBO Terms`) of a QUBO matrix `Q`. -/
noncomputable def quboTermCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : ℕ :=
  (quboTerms Q).card

lemma quboTermCount_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    quboTermCount Q = (quboTerms Q).card := by rfl

/-- Upper bound on the number of nonzero QUBO terms: any `q`-variable QUBO has at most
`q * (q + 1) / 2` nonzero quadratic terms. -/
theorem quboTermCount_le {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    quboTermCount Q ≤ Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  calc quboTermCount Q
      = (quboTerms Q).card := rfl
    _ ≤ (Finset.univ : Finset (Sym2 ι)).card := by
        rw [quboTerms_def]
        exact @Finset.card_filter_le (Sym2 ι) Finset.univ (fun s ↦ quboPairCoeff Q s ≠ 0)
          (Classical.decPred _)
    _ = Fintype.card (Sym2 ι) := Finset.card_univ
    _ = Nat.choose (Fintype.card ι + 1) 2 := Sym2.card
    _ = (Fintype.card ι + 1) * Fintype.card ι / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
    _ = Fintype.card ι * (Fintype.card ι + 1) / 2 := by rw [Nat.mul_comm]

/-- Restricting a QUBO matrix along an index embedding `e : κ ↪ ι` does not increase
`quboTermCount`. -/
theorem quboTermCount_submatrix_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (e : κ ↪ ι) (Q : Matrix ι ι ℝ) :
    quboTermCount (Q.submatrix e e) ≤ quboTermCount Q := by
  refine Finset.card_le_card_of_injOn (Sym2.map e) ?_ ?_
  · intro s hs
    rw [Finset.mem_coe] at hs ⊢
    induction s using Sym2.inductionOn with
    | hf a b =>
      change s(e a, e b) ∈ quboTerms Q
      rw [mem_quboTerms_iff] at hs ⊢
      rw [quboPairCoeff_mk] at hs ⊢
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply] at hs
      by_cases hab : a = b
      · subst hab; simp_all
      · have heab : e a ≠ e b := fun h ↦ hab (e.injective h)
        simp_all
  · intro s₁ _ s₂ _ h
    induction s₁ using Sym2.inductionOn with
    | hf a₁ b₁ =>
      induction s₂ using Sym2.inductionOn with
      | hf a₂ b₂ =>
        change s(e a₁, e b₁) = s(e a₂, e b₂) at h
        rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e.injective h1, e.injective h2⟩
        · exact Or.inr ⟨e.injective h1, e.injective h2⟩

/-- Expansion of `Optimization.Qubo.quboObj Q 0 0 x` over all unordered index pairs
`s : Sym2 ι`. -/
theorem quboObj_zero_linear_zero_const_eq_sum_sym2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj Q 0 0 x =
      ∑ s : Sym2 ι, quboPairCoeff Q s * quboPairMonomial x s := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ι × ι))) (t := (Finset.univ : Finset (Sym2 ι)))
    (g := fun p : ι × ι ↦ s(p.1, p.2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun p : ι × ι ↦ Q p.1 p.2 * x p.1 * x p.2)
  rw [quboObj_zero_linear_zero_const_eq_sum, ← Fintype.sum_prod_type', ← hfib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  induction s using Sym2.inductionOn with
  | hf a b =>
    by_cases hab : a = b
    · subst hab
      have hfilt : (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, a)) = {(a, a)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_singleton, Prod.ext_iff, or_self]
      rw [hfilt, Finset.sum_singleton]
      simp [mul_assoc]
    · have hfilt :
          (Finset.univ.filter fun p : ι × ι ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.ext_iff.mp h).1
      rw [hfilt, Finset.sum_pair hne]
      simp only [quboPairCoeff_mk, hab, ↓reduceIte, quboPairMonomial_mk]
      ring

/-- Expansion of `Optimization.Qubo.quboObj Q 0 0 x` restricted to the `quboTermCount Q`
nonzero unordered quadratic terms in `quboTerms Q`. -/
theorem quboObj_zero_linear_zero_const_eq_sum_quboTerms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    Optimization.Qubo.quboObj Q 0 0 x =
      ∑ s ∈ quboTerms Q, quboPairCoeff Q s * quboPairMonomial x s := by
  rw [quboObj_zero_linear_zero_const_eq_sum_sym2]
  refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
  have hzero : quboPairCoeff Q s = 0 := not_ne_iff.mp ((mem_quboTerms_iff).not.mp hs)
  simp [hzero]

/-- Shifting the constant offset of a QUBO objective preserves its set of global binary
minimizers. -/
theorem isQUBOMinSol_const_shift_iff {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (b : ι → ℝ)
    (c₁ c₂ : ℝ) (x : ι → ℝ) :
    Optimization.Qubo.IsQUBOMinSol Q b c₁ x ↔ Optimization.Qubo.IsQUBOMinSol Q b c₂ x := by
  simp only [Optimization.Qubo.isQUBOMinSol_iff, Optimization.Qubo.quboObj_apply]
  refine and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

private lemma isQUBOMinSol_zero_iff_of_binary_eq {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    {c : ℝ} {f : (ι → ℝ) → ℝ}
    (hEq : ∀ x, UnitCommitment.IsBinaryVec x → Optimization.Qubo.quboObj Q 0 c x = f x)
    (hNonneg : ∀ x, UnitCommitment.IsBinaryVec x → 0 ≤ f x)
    {x₀ : ι → ℝ} (hx₀ : UnitCommitment.IsBinaryVec x₀) (hf₀ : f x₀ = 0) (x : ι → ℝ) :
    Optimization.Qubo.IsQUBOMinSol Q 0 0 x ↔ UnitCommitment.IsBinaryVec x ∧ f x = 0 := by
  rw [isQUBOMinSol_const_shift_iff Q 0 0 c x, Optimization.Qubo.isQUBOMinSol_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun ⟨hx, hfx⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · have hle : f x ≤ f x₀ := by rw [← hEq x hx, ← hEq x₀ hx₀]; exact hmin x₀ hx₀
    exact ⟨hx, le_antisymm (hle.trans_eq hf₀) (hNonneg x hx)⟩
  · rw [hEq x hx, hEq x' hx', hfx]; exact hNonneg x' hx'

private lemma isLeast_quboObj_zero_of_binary_eq {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    {c : ℝ} {f : (ι → ℝ) → ℝ}
    (hEq : ∀ x, UnitCommitment.IsBinaryVec x → Optimization.Qubo.quboObj Q 0 c x = f x)
    (hNonneg : ∀ x, UnitCommitment.IsBinaryVec x → 0 ≤ f x)
    {x₀ : ι → ℝ} (hx₀ : UnitCommitment.IsBinaryVec x₀) (hf₀ : f x₀ = 0) :
    IsLeast {v : ℝ | ∃ x : ι → ℝ,
      UnitCommitment.IsBinaryVec x ∧ Optimization.Qubo.quboObj Q 0 0 x = v} (-c) := by
  have hShift : ∀ x : ι → ℝ,
      Optimization.Qubo.quboObj Q 0 0 x + c = Optimization.Qubo.quboObj Q 0 c x := fun x ↦ by
    simp only [Optimization.Qubo.quboObj_apply]; ring
  refine ⟨⟨x₀, hx₀, ?_⟩, ?_⟩
  · linarith [hShift x₀, hEq x₀ hx₀, hf₀]
  · rintro v ⟨x, hx, rfl⟩
    linarith [hShift x, hEq x hx, hNonneg x hx]

private lemma quadForm_eq_sum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ Q *ᵥ x = ∑ a, ∑ b, Q a b * x a * x b := by
  have h := quboObj_zero_linear_zero_const_eq_sum Q x
  rw [Optimization.Qubo.quboObj_apply] at h; simpa using h

private lemma quadForm_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (A + B) *ᵥ x = x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.add_mulVec, dotProduct_add]

private lemma quadForm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (-A) *ᵥ x = -(x ⬝ᵥ A *ᵥ x) := by
  rw [Matrix.neg_mulVec, dotProduct_neg]

private lemma quadForm_sum {α ι : Type*} [Fintype ι] (s : Finset α) (A : α → Matrix ι ι ℝ)
    (x : ι → ℝ) : x ⬝ᵥ (∑ k ∈ s, A k) *ᵥ x = ∑ k ∈ s, x ⬝ᵥ A k *ᵥ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadForm_add, ih]

private lemma isSymm_sum {α ι : Type*} (s : Finset α) {A : α → Matrix ι ι ℝ}
    (hA : ∀ k ∈ s, (A k).IsSymm) : (∑ k ∈ s, A k).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Matrix.isSymm_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk))

private lemma isSymm_fromBlocks_diag {α β : Type*} {A : Matrix α α ℝ} {D : Matrix β β ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) : (Matrix.fromBlocks A 0 0 D).IsSymm := by
  rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, hD.eq,
    Matrix.transpose_zero, Matrix.transpose_zero]

private lemma quadForm_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (D : Matrix β β ℝ) (x : α ⊕ β → ℝ) :
    x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
  rw [quadForm_eq_sum, quadForm_eq_sum, quadForm_eq_sum, Fintype.sum_sum_type]
  congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_sum_type]; simp)

private lemma isSymm_submatrix {κ ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (f : κ → ι) :
    (Q.submatrix f f).IsSymm := by
  ext p q; exact hQ.apply (f p) (f q)

private lemma sum_extend_eq {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ↪ ι)
    {x : ι → ℝ} {y : κ → ℝ} (hxy : ∀ p, x (e p) = y p)
    (hzero : ∀ u, (∀ p, e p ≠ u) → x u = 0) (g : ι → ℝ) :
    ∑ u : ι, g u * x u = ∑ p : κ, g (e p) * y p := by
  classical
  have hsub : ∑ u ∈ Finset.univ.map e, g u * x u = ∑ u : ι, g u * x u := by
    refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
    rw [hzero u (fun p hp ↦ hu (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, hp⟩)), mul_zero]
  rw [← hsub, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hxy p]

private lemma quadForm_submatrix_of_extend {κ ι : Type*} [Fintype κ] [Fintype ι] (e : κ ↪ ι)
    (Q : Matrix ι ι ℝ) {x : ι → ℝ} {y : κ → ℝ} (hxy : ∀ p, x (e p) = y p)
    (hzero : ∀ u, (∀ p, e p ≠ u) → x u = 0) :
    y ⬝ᵥ Q.submatrix e e *ᵥ y = x ⬝ᵥ Q *ᵥ x := by
  rw [quadForm_eq_sum, quadForm_eq_sum]
  have hInner : ∀ a : ι, ∑ b : ι, Q a b * x a * x b = (∑ q : κ, Q a (e q) * y q) * x a := by
    intro a
    rw [sum_extend_eq e hxy hzero (fun b ↦ Q a b * x a), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hInner]
  rw [sum_extend_eq e hxy hzero (fun a ↦ ∑ q : κ, Q a (e q) * y q)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.submatrix_apply]; ring

private def unitSumPenaltyMatrix {ι : Type*} [DecidableEq ι] (S : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun u v ↦
    (if u ∈ S ∧ v ∈ S then (1 : ℝ) else 0) - (if u = v ∧ u ∈ S then (2 : ℝ) else 0)

private lemma isSymm_unitSumPenaltyMatrix {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (unitSumPenaltyMatrix S).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, unitSumPenaltyMatrix, Matrix.of_apply]
  congr 1
  · exact ite_congr (propext and_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact ite_congr (propext ⟨fun ⟨hvu, hv⟩ ↦ ⟨hvu.symm, hvu ▸ hv⟩,
      fun ⟨huv, hu⟩ ↦ ⟨huv.symm, huv ▸ hu⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma quadForm_unitSumPenaltyMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    x ⬝ᵥ unitSumPenaltyMatrix S *ᵥ x + 1 = (∑ u ∈ S, x u - 1) ^ 2 := by
  rw [quadForm_eq_sum]
  have hpt : ∀ u v : ι, unitSumPenaltyMatrix S u v * x u * x v =
      (if u ∈ S then x u else 0) * (if v ∈ S then x v else 0) -
        if u = v then (if u ∈ S then 2 * (x u * x v) else 0) else 0 := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases huv : u = v <;>
      simp [unitSumPenaltyMatrix, hu, hv, huv] <;> ring
  simp_rw [hpt, Finset.sum_sub_distrib]
  have h1 : (∑ u : ι, ∑ v : ι, (if u ∈ S then x u else 0) * (if v ∈ S then x v else 0)) =
      (∑ u ∈ S, x u) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, sq]
  have h2 : (∑ u : ι, ∑ v : ι,
      if u = v then (if u ∈ S then 2 * (x u * x v) else 0) else 0) = 2 * ∑ u ∈ S, x u := by
    have hdiag : ∀ u : ι,
        (∑ v : ι, if u = v then (if u ∈ S then 2 * (x u * x v) else 0) else 0) =
          if u ∈ S then 2 * x u else 0 := fun u ↦ by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq, hx.sq_eq u]
    simp_rw [hdiag, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
  rw [h1, h2]; ring

private def diagIndMatrix {ι : Type*} [DecidableEq ι] (T : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun u ↦ if u ∈ T then (1 : ℝ) else 0

private lemma isSymm_diagIndMatrix {ι : Type*} [DecidableEq ι] (T : Finset ι) :
    (diagIndMatrix T).IsSymm := Matrix.isSymm_diagonal _

private lemma quadForm_diagIndMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (x : ι → ℝ) : x ⬝ᵥ diagIndMatrix T *ᵥ x = ∑ u ∈ T, (x u) ^ 2 := by
  rw [quadForm_eq_sum]
  have h1 : ∀ u : ι, ∑ v : ι, diagIndMatrix T u v * x u * x v =
      if u ∈ T then (x u) ^ 2 else 0 := fun u ↦ by
    rw [Finset.sum_eq_single u]
    · simp only [diagIndMatrix, Matrix.diagonal_apply_eq]; split_ifs <;> ring
    · exact fun v _ hvu ↦ by simp [diagIndMatrix, Matrix.diagonal_apply_ne _ hvu.symm]
    · exact fun hu ↦ absurd (Finset.mem_univ u) hu
  simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma quadForm_neg_diagIndMatrix_of_isBinary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) {x : ι → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    x ⬝ᵥ (-diagIndMatrix T) *ᵥ x + (T.card : ℝ) = ∑ u ∈ T, (1 - x u) ^ 2 := by
  have hcard : (T.card : ℝ) = ∑ _ ∈ T, (1 : ℝ) := by simp
  rw [quadForm_neg, quadForm_diagIndMatrix, ← Finset.sum_neg_distrib, hcard,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsq : (x u) ^ 2 = x u := hx.sq_eq u
  calc -(x u) ^ 2 + 1 = -x u + 1 := by rw [hsq]
    _ = 1 - 2 * x u + (x u) ^ 2 := by rw [hsq]; ring
    _ = (1 - x u) ^ 2 := by ring

private def hBPenaltyMatrix (k : ℕ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  (∑ a : Fin k, unitSumPenaltyMatrix (({a} : Finset (Fin k)) ×ˢ Finset.univ)) +
    ∑ b : Fin k, unitSumPenaltyMatrix (Finset.univ ×ˢ ({b} : Finset (Fin k)))

private lemma isSymm_hBPenaltyMatrix (k : ℕ) : (hBPenaltyMatrix k).IsSymm :=
  (isSymm_sum _ fun _ _ ↦ isSymm_unitSumPenaltyMatrix _).add
    (isSymm_sum _ fun _ _ ↦ isSymm_unitSumPenaltyMatrix _)

private lemma quadForm_hBPenaltyMatrix_of_isBinary {k : ℕ} {v : Fin k × Fin k → ℝ}
    (hv : UnitCommitment.IsBinaryVec v) :
    v ⬝ᵥ hBPenaltyMatrix k *ᵥ v + 2 * (k : ℝ) = hBMatrix (Matrix.of fun a b ↦ v (a, b)) := by
  have hRow : (∑ a : Fin k, (v ⬝ᵥ unitSumPenaltyMatrix (({a} : Finset (Fin k)) ×ˢ Finset.univ)
      *ᵥ v + 1)) = ∑ a : Fin k, (∑ b : Fin k, v (a, b) - 1) ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [quadForm_unitSumPenaltyMatrix _ hv, Finset.sum_product, Finset.sum_singleton]
  have hCol : (∑ b : Fin k, (v ⬝ᵥ unitSumPenaltyMatrix (Finset.univ ×ˢ ({b} : Finset (Fin k)))
      *ᵥ v + 1)) = ∑ b : Fin k, (∑ a : Fin k, v (a, b) - 1) ^ 2 :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [quadForm_unitSumPenaltyMatrix _ hv, Finset.sum_product]
      simp only [Finset.sum_singleton]
  rw [hBPenaltyMatrix, quadForm_add, quadForm_sum, quadForm_sum, hBMatrix_def]
  simp only [Matrix.of_apply]
  rw [← hRow, ← hCol, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

private lemma hBPenaltyMatrix_apply {k : ℕ} (p₁ p₂ : Fin k × Fin k) :
    hBPenaltyMatrix k p₁ p₂ =
      (if p₁.1 = p₂.1 then (1 : ℝ) else 0) + (if p₁.2 = p₂.2 then (1 : ℝ) else 0) -
        if p₁ = p₂ then 4 else 0 := by
  simp only [hBPenaltyMatrix, Matrix.add_apply, Matrix.sum_apply, unitSumPenaltyMatrix,
    Matrix.of_apply, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
    true_and]
  have h1 : (∑ a : Fin k, ((if p₁.1 = a ∧ p₂.1 = a then (1 : ℝ) else 0) -
      if p₁ = p₂ ∧ p₁.1 = a then (2 : ℝ) else 0)) =
      (if p₁.1 = p₂.1 then 1 else 0) - if p₁ = p₂ then 2 else 0 := by
    rw [Finset.sum_eq_single p₁.1]
    · by_cases hp : p₁ = p₂ <;> by_cases hp1 : p₁.1 = p₂.1 <;> simp [hp, hp1, eq_comm]
    · exact fun a _ ha ↦ by simp [ha.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h2 : (∑ b : Fin k, ((if p₁.2 = b ∧ p₂.2 = b then (1 : ℝ) else 0) -
      if p₁ = p₂ ∧ p₁.2 = b then (2 : ℝ) else 0)) =
      (if p₁.2 = p₂.2 then 1 else 0) - if p₁ = p₂ then 2 else 0 := by
    rw [Finset.sum_eq_single p₁.2]
    · by_cases hp : p₁ = p₂ <;> by_cases hp2 : p₁.2 = p₂.2 <;> simp [hp, hp2, eq_comm]
    · exact fun b _ hb ↦ by simp [hb.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [h1, h2]; split_ifs <;> ring

/-! ### 2. Full QUBO symmetric matrix and unconditional minimizer characterization -/

/-- Index type `(Fin n × Fin n) ⊕ (Fin m × Fin m)` of the `n^2 + m^2` binary decision variables in
the Full QUBO formulation. -/
abbrev FullQuboIdx (m n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin m × Fin m)

/-- The cardinality of `FullQuboIdx m n` equals `qFull m n = n^2 + m^2`. -/
theorem card_fullQuboIdx (m n : ℕ) : Fintype.card (FullQuboIdx m n) = qFull m n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    qFull_def, sq, sq]

/-- Bijection identifying a flattened Full QUBO decision vector `x : FullQuboIdx m n → ℝ` with its
pair `(π, σ)` of `n × n` variable and `m × m` constraint matrices. -/
def fullQuboVecEquiv {m n : ℕ} :
    (FullQuboIdx m n → ℝ) ≃ Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ where
  toFun x := (Matrix.of fun j j' ↦ x (Sum.inl (j, j')),
    Matrix.of fun i i' ↦ x (Sum.inr (i, i')))
  invFun p := Sum.elim (fun q ↦ p.1 q.1 q.2) (fun q ↦ p.2 q.1 q.2)
  left_inv x := by ext (⟨j, j'⟩ | ⟨i, i'⟩) <;> rfl
  right_inv p := by ext <;> rfl

@[simp] lemma fullQuboVecEquiv_fst_apply {m n : ℕ} (x : FullQuboIdx m n → ℝ) (j j' : Fin n) :
    (fullQuboVecEquiv x).1 j j' = x (Sum.inl (j, j')) := by rfl

@[simp] lemma fullQuboVecEquiv_snd_apply {m n : ℕ} (x : FullQuboIdx m n → ℝ) (i i' : Fin m) :
    (fullQuboVecEquiv x).2 i i' = x (Sum.inr (i, i')) := by rfl

@[simp] lemma fullQuboVecEquiv_symm_inl {m n : ℕ} (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (j j' : Fin n) :
    fullQuboVecEquiv.symm (π, σ) (Sum.inl (j, j')) = π j j' := by rfl

@[simp] lemma fullQuboVecEquiv_symm_inr {m n : ℕ} (π : Matrix (Fin n) (Fin n) ℝ)
    (σ : Matrix (Fin m) (Fin m) ℝ) (i i' : Fin m) :
    fullQuboVecEquiv.symm (π, σ) (Sum.inr (i, i')) = σ i i' := by rfl

/-- A flattened Full QUBO vector `x` is binary if and only if both corresponding matrices
`(fullQuboVecEquiv x).1` and `(fullQuboVecEquiv x).2` are binary matrices. -/
theorem isBinaryVec_fullQuboVecEquiv_iff {m n : ℕ} (x : FullQuboIdx m n → ℝ) :
    UnitCommitment.IsBinaryVec x ↔
      UnitCommitment.IsBinaryMatrix (fullQuboVecEquiv x).1 ∧
        UnitCommitment.IsBinaryMatrix (fullQuboVecEquiv x).2 := by
  rw [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryMatrix_iff,
    UnitCommitment.isBinaryMatrix_iff]
  exact ⟨fun h ↦ ⟨fun j j' ↦ h (Sum.inl (j, j')), fun i i' ↦ h (Sum.inr (i, i'))⟩,
    fun ⟨hπ, hσ⟩ r ↦ Sum.recOn r (fun p ↦ hπ p.1 p.2) (fun q ↦ hσ q.1 q.2)⟩

/-- Constant offset `2n + 2m` from expanding the row-sum and column-sum squared penalties in the
Full and Reduced QUBO objectives. -/
def fullQuboConst (m n : ℕ) : ℝ := 2 * (n : ℝ) + 2 * (m : ℝ)

lemma fullQuboConst_def (m n : ℕ) : fullQuboConst m n = 2 * (n : ℝ) + 2 * (m : ℝ) := by rfl

@[simp, grind =]
lemma fullQuboConst_apply (m n : ℕ) : fullQuboConst m n = 2 * (n : ℝ) + 2 * (m : ℝ) := by rfl

namespace MipProblem

variable {m n : ℕ} (P : MipProblem m n)

private noncomputable def coeffPenaltyMatrix :
    Matrix (FullQuboIdx m n) (FullQuboIdx m n) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl (j, j'), Sum.inr (i, i') =>
        @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (1 / 2 : ℝ) 0
    | Sum.inr (i, i'), Sum.inl (j, j') =>
        @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (1 / 2 : ℝ) 0
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 0

private lemma isSymm_coeffPenaltyMatrix : P.coeffPenaltyMatrix.IsSymm := by
  ext (⟨j₁, j₁'⟩ | ⟨i₁, i₁'⟩) (⟨j₂, j₂'⟩ | ⟨i₂, i₂'⟩) <;> rfl

private lemma quadForm_coeffPenaltyMatrix (x : FullQuboIdx m n → ℝ) :
    x ⬝ᵥ P.coeffPenaltyMatrix *ᵥ x = P.hCoeff (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 := by
  rw [quadForm_eq_sum, Fintype.sum_sum_type]
  have hInl : (∑ p : Fin n × Fin n, ∑ b : FullQuboIdx m n,
      P.coeffPenaltyMatrix (Sum.inl p) b * x (Sum.inl p) * x b) =
      ∑ q : Fin m × Fin m, ∑ p : Fin n × Fin n,
        @ite ℝ (P.coeff q.1 p.1 ≠ P.coeff q.2 p.2) (Classical.dec _) (1 / 2 : ℝ) 0 *
          x (Sum.inl p) * x (Sum.inr q) := by
    have h1 : ∀ p : Fin n × Fin n,
        (∑ b : FullQuboIdx m n, P.coeffPenaltyMatrix (Sum.inl p) b * x (Sum.inl p) * x b) =
          ∑ q : Fin m × Fin m,
            @ite ℝ (P.coeff q.1 p.1 ≠ P.coeff q.2 p.2) (Classical.dec _) (1 / 2 : ℝ) 0 *
              x (Sum.inl p) * x (Sum.inr q) := fun p ↦ by
      rw [Fintype.sum_sum_type]; simp [coeffPenaltyMatrix]
    simp_rw [h1]; exact Finset.sum_comm
  have hInr : (∑ q : Fin m × Fin m, ∑ b : FullQuboIdx m n,
      P.coeffPenaltyMatrix (Sum.inr q) b * x (Sum.inr q) * x b) =
      ∑ q : Fin m × Fin m, ∑ p : Fin n × Fin n,
        @ite ℝ (P.coeff q.1 p.1 ≠ P.coeff q.2 p.2) (Classical.dec _) (1 / 2 : ℝ) 0 *
          x (Sum.inr q) * x (Sum.inl p) :=
    Finset.sum_congr rfl fun q _ ↦ by rw [Fintype.sum_sum_type]; simp [coeffPenaltyMatrix]
  rw [hInl, hInr, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, P.hCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  simp only [fullQuboVecEquiv_fst_apply, fullQuboVecEquiv_snd_apply]; split_ifs <;> ring

/-- Explicit symmetric `(n^2 + m^2) × (n^2 + m^2)` QUBO matrix representing the Full symmetry
detection Hamiltonian `P.hFull` on binary decision vectors. -/
noncomputable def fullQuboMatrix : Matrix (FullQuboIdx m n) (FullQuboIdx m n) ℝ :=
  Matrix.fromBlocks (hBPenaltyMatrix n + @diagIndMatrix (Fin n × Fin n) _ P.piVarSetᶜ) 0 0
    (hBPenaltyMatrix m + @diagIndMatrix (Fin m × Fin m) _ P.sigmaConSetᶜ) +
    P.coeffPenaltyMatrix

/-- The Full QUBO matrix `P.fullQuboMatrix` is symmetric. -/
theorem isSymm_fullQuboMatrix : P.fullQuboMatrix.IsSymm :=
  (isSymm_fromBlocks_diag ((isSymm_hBPenaltyMatrix n).add (isSymm_diagIndMatrix _))
    ((isSymm_hBPenaltyMatrix m).add (isSymm_diagIndMatrix _))).add P.isSymm_coeffPenaltyMatrix

/-- The number of nonzero QUBO terms of `P.fullQuboMatrix` is at most
`qFull m n * (qFull m n + 1) / 2`. -/
theorem fullQuboMatrix_quboTermCount_le :
    quboTermCount P.fullQuboMatrix ≤ qFull m n * (qFull m n + 1) / 2 := by
  rw [← card_fullQuboIdx]
  exact quboTermCount_le P.fullQuboMatrix

/-- Explicit variable-block entry formula for `P.fullQuboMatrix`. -/
theorem fullQuboMatrix_inl_inl (p₁ p₂ : Fin n × Fin n) :
    P.fullQuboMatrix (Sum.inl p₁) (Sum.inl p₂) =
      (if p₁.1 = p₂.1 then (1 : ℝ) else 0) + (if p₁.2 = p₂.2 then (1 : ℝ) else 0) -
        (if p₁ = p₂ then 4 else 0) +
        @ite ℝ (p₁ = p₂ ∧ p₁ ∉ P.piVarSet) (Classical.dec _) 1 0 := by
  simp only [fullQuboMatrix, Matrix.add_apply, Matrix.fromBlocks_apply₁₁, hBPenaltyMatrix_apply,
    diagIndMatrix, coeffPenaltyMatrix, Matrix.of_apply, add_zero]
  by_cases hp : p₁ = p₂
  · subst hp; simp [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hp]; simp [hp]

/-- Explicit constraint-block entry formula for `P.fullQuboMatrix`. -/
theorem fullQuboMatrix_inr_inr (q₁ q₂ : Fin m × Fin m) :
    P.fullQuboMatrix (Sum.inr q₁) (Sum.inr q₂) =
      (if q₁.1 = q₂.1 then (1 : ℝ) else 0) + (if q₁.2 = q₂.2 then (1 : ℝ) else 0) -
        (if q₁ = q₂ then 4 else 0) +
        @ite ℝ (q₁ = q₂ ∧ q₁ ∉ P.sigmaConSet) (Classical.dec _) 1 0 := by
  simp only [fullQuboMatrix, Matrix.add_apply, Matrix.fromBlocks_apply₂₂, hBPenaltyMatrix_apply,
    diagIndMatrix, coeffPenaltyMatrix, Matrix.of_apply, add_zero]
  by_cases hq : q₁ = q₂
  · subst hq; simp [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hq]; simp [hq]

@[simp] lemma fullQuboMatrix_inl_inr (j j' : Fin n) (i i' : Fin m) :
    P.fullQuboMatrix (Sum.inl (j, j')) (Sum.inr (i, i')) =
      @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (1 / 2 : ℝ) 0 := by
  simp [fullQuboMatrix, coeffPenaltyMatrix]

@[simp] lemma fullQuboMatrix_inr_inl (i i' : Fin m) (j j' : Fin n) :
    P.fullQuboMatrix (Sum.inr (i, i')) (Sum.inl (j, j')) =
      @ite ℝ (P.coeff i j ≠ P.coeff i' j') (Classical.dec _) (1 / 2 : ℝ) 0 := by
  simp [fullQuboMatrix, coeffPenaltyMatrix]

private lemma quadForm_fullQuboMatrix_of_isBinary {x : FullQuboIdx m n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    x ⬝ᵥ P.fullQuboMatrix *ᵥ x + fullQuboConst m n =
      P.hFull (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 := by
  have hxInl : UnitCommitment.IsBinaryVec (x ∘ Sum.inl) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ (UnitCommitment.isBinaryVec_iff _).mp hx _
  have hxInr : UnitCommitment.IsBinaryVec (x ∘ Sum.inr) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ (UnitCommitment.isBinaryVec_iff _).mp hx _
  rw [fullQuboMatrix, quadForm_add, quadForm_fromBlocks_diag, quadForm_add, quadForm_add,
    P.quadForm_coeffPenaltyMatrix, fullQuboConst_def]
  have hBπ := quadForm_hBPenaltyMatrix_of_isBinary hxInl
  have hBσ := quadForm_hBPenaltyMatrix_of_isBinary hxInr
  have hPiEq : (x ∘ Sum.inl) ⬝ᵥ diagIndMatrix P.piVarSetᶜ *ᵥ (x ∘ Sum.inl) =
      P.hPi (fullQuboVecEquiv x).1 := by rw [quadForm_diagIndMatrix, P.hPi_def]; rfl
  have hSigEq : (x ∘ Sum.inr) ⬝ᵥ diagIndMatrix P.sigmaConSetᶜ *ᵥ (x ∘ Sum.inr) =
      P.hSigma (fullQuboVecEquiv x).2 := by rw [quadForm_diagIndMatrix, P.hSigma_def]; rfl
  rw [hPiEq, hSigEq, P.hFull_def]
  have hπEta : (Matrix.of fun a b ↦ (x ∘ Sum.inl) (a, b)) = (fullQuboVecEquiv x).1 := rfl
  have hσEta : (Matrix.of fun a b ↦ (x ∘ Sum.inr) (a, b)) = (fullQuboVecEquiv x).2 := rfl
  rw [hπEta] at hBπ; rw [hσEta] at hBσ; linarith

/-- On every binary vector `x`, `Optimization.Qubo.quboObj` of `P.fullQuboMatrix` with constant
`fullQuboConst m n` coincides with the Full QUBO Hamiltonian `P.hFull`. -/
theorem quboObj_fullQuboMatrix_eq_hFull {P : MipProblem m n} {x : FullQuboIdx m n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    Optimization.Qubo.quboObj P.fullQuboMatrix 0 (fullQuboConst m n) x =
      P.hFull (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 := by
  rw [Optimization.Qubo.quboObj_apply, zero_dotProduct, add_zero]
  exact P.quadForm_fullQuboMatrix_of_isBinary hx

/-- Pure quadratic double-sum representation of `P.hFull` on binary decision vectors. -/
theorem sum_fullQuboMatrix_add_const_eq_hFull {P : MipProblem m n} {x : FullQuboIdx m n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    (∑ a, ∑ b, P.fullQuboMatrix a b * x a * x b) + fullQuboConst m n =
      P.hFull (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 := by
  rw [← quboObj_zero_linear_eq_sum, P.quboObj_fullQuboMatrix_eq_hFull hx]

/-- Unconditional characterization of global binary minimizers of `P.fullQuboMatrix`: a vector `x`
minimizes $\sum_{a, b} Q_{a b} x_a x_b$ over $\{0, 1\}^{n^2 + m^2}$ if and only if `x` is binary
and achieves `P.hFull = 0`. -/
theorem isQUBOMinSol_fullQuboMatrix_iff (x : FullQuboIdx m n → ℝ) :
    Optimization.Qubo.IsQUBOMinSol P.fullQuboMatrix 0 0 x ↔
      UnitCommitment.IsBinaryVec x ∧
        P.hFull (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 = 0 := by
  let x₀ : FullQuboIdx m n → ℝ := fullQuboVecEquiv.symm (1, 1)
  have hx₀ : UnitCommitment.IsBinaryVec x₀ := by
    rw [isBinaryVec_fullQuboVecEquiv_iff]; simp only [x₀, Equiv.apply_symm_apply]
    exact ⟨isBinaryMatrix_one, isBinaryMatrix_one⟩
  have hf₀ : P.hFull (fullQuboVecEquiv x₀).1 (fullQuboVecEquiv x₀).2 = 0 := by
    simp [x₀, P.hFull_one_eq_zero]
  exact isQUBOMinSol_zero_iff_of_binary_eq
    (fun y hy ↦ P.quboObj_fullQuboMatrix_eq_hFull hy)
    (fun y hy ↦ P.hFull_nonneg_of_isBinary ((isBinaryVec_fullQuboVecEquiv_iff y).mp hy).1
      ((isBinaryVec_fullQuboVecEquiv_iff y).mp hy).2) hx₀ hf₀ x

/-- Unconditional equivalence between global QUBO minimizers of `P.fullQuboMatrix` and formulation
symmetry pairs `(π₀, σ₀)` of `P`. -/
theorem isQUBOMinSol_fullQuboMatrix_iff_exists_symm (x : FullQuboIdx m n → ℝ) :
    Optimization.Qubo.IsQUBOMinSol P.fullQuboMatrix 0 0 x ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        (fullQuboVecEquiv x).1 = π₀.permMatrix ℝ ∧
        (fullQuboVecEquiv x).2 = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.isQUBOMinSol_fullQuboMatrix_iff]
  refine ⟨fun ⟨hx, hZero⟩ ↦ ?_, fun ⟨π₀, σ₀, hπ, hσ, hPair⟩ ↦ ?_⟩
  · rcases (isBinaryVec_fullQuboVecEquiv_iff x).mp hx with ⟨hπ, hσ⟩
    exact P.prop_full_symmetry_of_hFull_eq_zero hπ hσ hZero
  · refine ⟨by rw [isBinaryVec_fullQuboVecEquiv_iff, hπ, hσ]
               exact ⟨isBinaryMatrix_permMatrix π₀, isBinaryMatrix_permMatrix σ₀⟩, ?_⟩
    rw [hπ, hσ]; exact (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair

/-- The flattened identity matrix pair `(1, 1)` is always a global QUBO minimizer of
`P.fullQuboMatrix`. -/
theorem isQUBOMinSol_fullQuboMatrix_one :
    Optimization.Qubo.IsQUBOMinSol P.fullQuboMatrix 0 0 (fullQuboVecEquiv.symm (1, 1)) := by
  rw [P.isQUBOMinSol_fullQuboMatrix_iff]
  refine ⟨?_, by simp [P.hFull_one_eq_zero]⟩
  rw [isBinaryVec_fullQuboVecEquiv_iff]; simp only [Equiv.apply_symm_apply]
  exact ⟨isBinaryMatrix_one, isBinaryMatrix_one⟩

/-- The minimum pure-quadratic Full QUBO objective value over binary decision vectors equals
`-(fullQuboConst m n)`. -/
theorem isLeast_quboObj_fullQuboMatrix :
    IsLeast
      {v : ℝ | ∃ x : FullQuboIdx m n → ℝ, UnitCommitment.IsBinaryVec x ∧
        Optimization.Qubo.quboObj P.fullQuboMatrix 0 0 x = v}
      (-(fullQuboConst m n)) := by
  let x₀ : FullQuboIdx m n → ℝ := fullQuboVecEquiv.symm (1, 1)
  have hx₀ : UnitCommitment.IsBinaryVec x₀ := by
    rw [isBinaryVec_fullQuboVecEquiv_iff]; simp only [x₀, Equiv.apply_symm_apply]
    exact ⟨isBinaryMatrix_one, isBinaryMatrix_one⟩
  have hf₀ : P.hFull (fullQuboVecEquiv x₀).1 (fullQuboVecEquiv x₀).2 = 0 := by
    simp [x₀, P.hFull_one_eq_zero]
  exact isLeast_quboObj_zero_of_binary_eq
    (fun y hy ↦ P.quboObj_fullQuboMatrix_eq_hFull hy)
    (fun y hy ↦ P.hFull_nonneg_of_isBinary ((isBinaryVec_fullQuboVecEquiv_iff y).mp hy).1
      ((isBinaryVec_fullQuboVecEquiv_iff y).mp hy).2) hx₀ hf₀

/-! ### 3. Reduced QUBO symmetric matrix and unconditional minimizer characterization -/

/-- Index type `P.piVarSet ⊕ P.sigmaConSet` of the `ν + μ` binary decision variables in the
Reduced QUBO formulation. -/
abbrev ReducedQuboIdx : Type := P.piVarSet ⊕ P.sigmaConSet

/-- The cardinality of `P.ReducedQuboIdx` equals `P.qReduced = ν + μ`. -/
theorem card_reducedQuboIdx : Fintype.card P.ReducedQuboIdx = P.qReduced := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, P.qReduced_eq_card]

/-- Bijection identifying a flattened Reduced QUBO decision vector `y : P.ReducedQuboIdx → ℝ` with
its pair `(πR, σR)` of reduced variable and constraint decision vectors. -/
def reducedQuboVecEquiv : (P.ReducedQuboIdx → ℝ) ≃ (P.piVarSet → ℝ) × (P.sigmaConSet → ℝ) :=
  Equiv.sumArrowEquivProdArrow P.piVarSet P.sigmaConSet ℝ

@[simp] lemma reducedQuboVecEquiv_fst_apply (y : P.ReducedQuboIdx → ℝ) (p : P.piVarSet) :
    (P.reducedQuboVecEquiv y).1 p = y (Sum.inl p) := by rfl

@[simp] lemma reducedQuboVecEquiv_snd_apply (y : P.ReducedQuboIdx → ℝ) (q : P.sigmaConSet) :
    (P.reducedQuboVecEquiv y).2 q = y (Sum.inr q) := by rfl

@[simp] lemma reducedQuboVecEquiv_symm_inl (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ)
    (p : P.piVarSet) : P.reducedQuboVecEquiv.symm (πR, σR) (Sum.inl p) = πR p := by rfl

@[simp] lemma reducedQuboVecEquiv_symm_inr (πR : P.piVarSet → ℝ) (σR : P.sigmaConSet → ℝ)
    (q : P.sigmaConSet) : P.reducedQuboVecEquiv.symm (πR, σR) (Sum.inr q) = σR q := by rfl

/-- A flattened Reduced QUBO vector `y` is binary if and only if both reduced component vectors
are binary. -/
theorem isBinaryVec_reducedQuboVecEquiv_iff (y : P.ReducedQuboIdx → ℝ) :
    UnitCommitment.IsBinaryVec y ↔
      UnitCommitment.IsBinaryVec (P.reducedQuboVecEquiv y).1 ∧
        UnitCommitment.IsBinaryVec (P.reducedQuboVecEquiv y).2 := by
  rw [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryVec_iff,
    UnitCommitment.isBinaryVec_iff]
  exact ⟨fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun q ↦ h (Sum.inr q)⟩,
    fun ⟨h₁, h₂⟩ r ↦ Sum.recOn r h₁ h₂⟩

/-- Canonical coordinate embedding of `P.ReducedQuboIdx` into `FullQuboIdx m n`. -/
def reducedQuboEmb : P.ReducedQuboIdx ↪ FullQuboIdx m n :=
  Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.subtype _)

@[simp] lemma reducedQuboEmb_inl (p : P.piVarSet) :
    P.reducedQuboEmb (Sum.inl p) = Sum.inl p.1 := by rfl

@[simp] lemma reducedQuboEmb_inr (q : P.sigmaConSet) :
    P.reducedQuboEmb (Sum.inr q) = Sum.inr q.1 := by rfl

/-- Induced symmetric `(ν + μ) × (ν + μ)` QUBO matrix for the Reduced symmetry-detecting QUBO,
obtained as the principal submatrix of `P.fullQuboMatrix` on `P.ReducedQuboIdx`. -/
noncomputable def reducedQuboMatrix : Matrix P.ReducedQuboIdx P.ReducedQuboIdx ℝ :=
  P.fullQuboMatrix.submatrix P.reducedQuboEmb P.reducedQuboEmb

lemma reducedQuboMatrix_def :
    P.reducedQuboMatrix = P.fullQuboMatrix.submatrix P.reducedQuboEmb P.reducedQuboEmb := by rfl

@[simp] lemma reducedQuboMatrix_apply (a b : P.ReducedQuboIdx) :
    P.reducedQuboMatrix a b = P.fullQuboMatrix (P.reducedQuboEmb a) (P.reducedQuboEmb b) := by
  rfl

/-- The Reduced QUBO matrix `P.reducedQuboMatrix` is symmetric. -/
theorem isSymm_reducedQuboMatrix : P.reducedQuboMatrix.IsSymm :=
  isSymm_submatrix P.isSymm_fullQuboMatrix P.reducedQuboEmb

/-- The number of nonzero QUBO terms of `P.reducedQuboMatrix` is at most
`P.qReduced * (P.qReduced + 1) / 2` (`# QUBO Terms ≤ q_Reduced (q_Reduced + 1) / 2`). -/
theorem reducedQuboMatrix_quboTermCount_le :
    quboTermCount P.reducedQuboMatrix ≤ P.qReduced * (P.qReduced + 1) / 2 := by
  rw [← P.card_reducedQuboIdx]
  exact quboTermCount_le P.reducedQuboMatrix

/-- The number of nonzero QUBO terms of `P.reducedQuboMatrix` is at most that of
`P.fullQuboMatrix`. -/
theorem reducedQuboMatrix_quboTermCount_le_full :
    quboTermCount P.reducedQuboMatrix ≤ quboTermCount P.fullQuboMatrix := by
  rw [P.reducedQuboMatrix_def]
  exact quboTermCount_submatrix_le P.reducedQuboEmb P.fullQuboMatrix

private lemma quadForm_reducedQuboMatrix_eq_full (y : P.ReducedQuboIdx → ℝ) :
    y ⬝ᵥ P.reducedQuboMatrix *ᵥ y =
      fullQuboVecEquiv.symm (P.extendPiVar (P.reducedQuboVecEquiv y).1,
        P.extendSigmaCon (P.reducedQuboVecEquiv y).2) ⬝ᵥ P.fullQuboMatrix *ᵥ
      fullQuboVecEquiv.symm (P.extendPiVar (P.reducedQuboVecEquiv y).1,
        P.extendSigmaCon (P.reducedQuboVecEquiv y).2) := by
  rw [P.reducedQuboMatrix_def]
  refine quadForm_submatrix_of_extend P.reducedQuboEmb P.fullQuboMatrix ?_ ?_
  · rintro (⟨⟨j, j'⟩, hp⟩ | ⟨⟨i, i'⟩, hq⟩)
    · simp [hp]
    · simp [hq]
  · rintro (⟨j, j'⟩ | ⟨i, i'⟩) hno
    · simp only [fullQuboVecEquiv_symm_inl, P.extendPiVar_apply]
      exact dite_eq_right_iff.mpr fun hp ↦ False.elim (hno (Sum.inl ⟨(j, j'), hp⟩) rfl)
    · simp only [fullQuboVecEquiv_symm_inr, P.extendSigmaCon_apply]
      exact dite_eq_right_iff.mpr fun hq ↦ False.elim (hno (Sum.inr ⟨(i, i'), hq⟩) rfl)

/-- On every binary vector `y : P.ReducedQuboIdx → ℝ`, `Optimization.Qubo.quboObj` of
`P.reducedQuboMatrix` with constant `fullQuboConst m n` equals `P.hReduced`. -/
theorem quboObj_reducedQuboMatrix_eq_hReduced {P : MipProblem m n} {y : P.ReducedQuboIdx → ℝ}
    (hy : UnitCommitment.IsBinaryVec y) :
    Optimization.Qubo.quboObj P.reducedQuboMatrix 0 (fullQuboConst m n) y =
      P.hReduced (P.reducedQuboVecEquiv y).1 (P.reducedQuboVecEquiv y).2 := by
  rcases (P.isBinaryVec_reducedQuboVecEquiv_iff y).mp hy with ⟨hπ, hσ⟩
  let x := fullQuboVecEquiv.symm
    (P.extendPiVar (P.reducedQuboVecEquiv y).1, P.extendSigmaCon (P.reducedQuboVecEquiv y).2)
  have hx : UnitCommitment.IsBinaryVec x := by
    rw [isBinaryVec_fullQuboVecEquiv_iff]; simp only [x, Equiv.apply_symm_apply]
    exact ⟨P.isBinaryMatrix_extendPiVar_iff.mpr hπ, P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ⟩
  rw [Optimization.Qubo.quboObj_apply, zero_dotProduct, add_zero,
    P.quadForm_reducedQuboMatrix_eq_full, P.hReduced_eq_hFull_extend]
  simpa [x] using P.quadForm_fullQuboMatrix_of_isBinary hx

/-- Pure quadratic double-sum representation of `P.hReduced` on binary decision vectors. -/
theorem sum_reducedQuboMatrix_add_const_eq_hReduced {P : MipProblem m n}
    {y : P.ReducedQuboIdx → ℝ} (hy : UnitCommitment.IsBinaryVec y) :
    (∑ a, ∑ b, P.reducedQuboMatrix a b * y a * y b) + fullQuboConst m n =
      P.hReduced (P.reducedQuboVecEquiv y).1 (P.reducedQuboVecEquiv y).2 := by
  rw [← quboObj_zero_linear_eq_sum, P.quboObj_reducedQuboMatrix_eq_hReduced hy]

/-- Unconditional characterization of global binary minimizers of `P.reducedQuboMatrix` as binary
vectors achieving `P.hReduced = 0`. -/
theorem isQUBOMinSol_reducedQuboMatrix_iff (y : P.ReducedQuboIdx → ℝ) :
    Optimization.Qubo.IsQUBOMinSol P.reducedQuboMatrix 0 0 y ↔
      UnitCommitment.IsBinaryVec y ∧
        P.hReduced (P.reducedQuboVecEquiv y).1 (P.reducedQuboVecEquiv y).2 = 0 := by
  let y₀ := P.reducedQuboVecEquiv.symm (P.restrictPiVar 1, P.restrictSigmaCon 1)
  have hy₀ : UnitCommitment.IsBinaryVec y₀ :=
    (P.isBinaryVec_reducedQuboVecEquiv_iff y₀).mpr
      ⟨P.isBinaryVec_restrictPiVar isBinaryMatrix_one,
        P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩
  exact isQUBOMinSol_zero_iff_of_binary_eq
    (fun z hz ↦ P.quboObj_reducedQuboMatrix_eq_hReduced hz)
    (fun z hz ↦ P.hReduced_nonneg_of_isBinary ((P.isBinaryVec_reducedQuboVecEquiv_iff z).mp hz).1
      ((P.isBinaryVec_reducedQuboVecEquiv_iff z).mp hz).2)
    hy₀ P.hReduced_restrict_one_eq_zero y

/-- Unconditional equivalence between global QUBO minimizers of `P.reducedQuboMatrix` and
formulation symmetry pairs `(π₀, σ₀)` recovered via zero-extension. -/
theorem isQUBOMinSol_reducedQuboMatrix_iff_exists_symm (y : P.ReducedQuboIdx → ℝ) :
    Optimization.Qubo.IsQUBOMinSol P.reducedQuboMatrix 0 0 y ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiVar (P.reducedQuboVecEquiv y).1 = π₀.permMatrix ℝ ∧
        P.extendSigmaCon (P.reducedQuboVecEquiv y).2 = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ := by
  rw [P.isQUBOMinSol_reducedQuboMatrix_iff]
  refine ⟨fun ⟨hy, hZero⟩ ↦ ?_, fun ⟨π₀, σ₀, hExtPi, hExtSig, hPair⟩ ↦ ?_⟩
  · rcases (P.isBinaryVec_reducedQuboVecEquiv_iff y).mp hy with ⟨hπ, hσ⟩
    exact P.cor_reduced_symmetry_of_hReduced_eq_zero hπ hσ hZero
  · have hπ := P.isBinaryMatrix_extendPiVar_iff.mp (hExtPi ▸ isBinaryMatrix_permMatrix π₀)
    have hσ := P.isBinaryMatrix_extendSigmaCon_iff.mp (hExtSig ▸ isBinaryMatrix_permMatrix σ₀)
    refine ⟨(P.isBinaryVec_reducedQuboVecEquiv_iff y).mpr ⟨hπ, hσ⟩, ?_⟩
    rw [P.hReduced_eq_hFull_extend, hExtPi, hExtSig]
    exact (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair

/-- Restricting the identity matrix pair `(1, 1)` to `P.ReducedQuboIdx` always yields a global
QUBO minimizer of `P.reducedQuboMatrix`. -/
theorem isQUBOMinSol_reducedQuboMatrix_one :
    Optimization.Qubo.IsQUBOMinSol P.reducedQuboMatrix 0 0
      (P.reducedQuboVecEquiv.symm (P.restrictPiVar 1, P.restrictSigmaCon 1)) := by
  rw [P.isQUBOMinSol_reducedQuboMatrix_iff]
  exact ⟨(P.isBinaryVec_reducedQuboVecEquiv_iff _).mpr
    ⟨P.isBinaryVec_restrictPiVar isBinaryMatrix_one,
      P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩,
    P.hReduced_restrict_one_eq_zero⟩

/-- The minimum pure-quadratic Reduced QUBO objective value over binary decision vectors equals
`-(fullQuboConst m n)`. -/
theorem isLeast_quboObj_reducedQuboMatrix :
    IsLeast
      {v : ℝ | ∃ y : P.ReducedQuboIdx → ℝ, UnitCommitment.IsBinaryVec y ∧
        Optimization.Qubo.quboObj P.reducedQuboMatrix 0 0 y = v}
      (-(fullQuboConst m n)) := by
  let y₀ := P.reducedQuboVecEquiv.symm (P.restrictPiVar 1, P.restrictSigmaCon 1)
  have hy₀ : UnitCommitment.IsBinaryVec y₀ :=
    (P.isBinaryVec_reducedQuboVecEquiv_iff y₀).mpr
      ⟨P.isBinaryVec_restrictPiVar isBinaryMatrix_one,
        P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩
  exact isLeast_quboObj_zero_of_binary_eq
    (fun z hz ↦ P.quboObj_reducedQuboMatrix_eq_hReduced hz)
    (fun z hz ↦ P.hReduced_nonneg_of_isBinary ((P.isBinaryVec_reducedQuboVecEquiv_iff z).mp hz).1
      ((P.isBinaryVec_reducedQuboVecEquiv_iff z).mp hz).2)
    hy₀ P.hReduced_restrict_one_eq_zero

/-! ### 4. Decomposed QUBO symmetric matrix and unconditional minimizer characterization -/

/-- Index type `P.piDecompSet j ⊕ P.sigmaConSet` of the `|r(j)|^2 + (n - |r(j)|) + μ` binary
decision variables in the QUBO Decomposition over `Π_j`. -/
abbrev DecompQuboIdx (j : Fin n) : Type := P.piDecompSet j ⊕ P.sigmaConSet

/-- The cardinality of `P.DecompQuboIdx j` equals `P.qDecomp j`. -/
theorem card_decompQuboIdx (j : Fin n) : Fintype.card (P.DecompQuboIdx j) = P.qDecomp j := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, P.qDecomp_eq_card]

/-- Bijection identifying a flattened Decomposed QUBO vector `y : P.DecompQuboIdx j → ℝ` with its
pair `(πD, σR)` of decomposed variable and reduced constraint decision vectors. -/
def decompQuboVecEquiv (j : Fin n) :
    (P.DecompQuboIdx j → ℝ) ≃ (P.piDecompSet j → ℝ) × (P.sigmaConSet → ℝ) :=
  Equiv.sumArrowEquivProdArrow (P.piDecompSet j) P.sigmaConSet ℝ

@[simp] lemma decompQuboVecEquiv_fst_apply (j : Fin n) (y : P.DecompQuboIdx j → ℝ)
    (p : P.piDecompSet j) : (P.decompQuboVecEquiv j y).1 p = y (Sum.inl p) := by rfl

@[simp] lemma decompQuboVecEquiv_snd_apply (j : Fin n) (y : P.DecompQuboIdx j → ℝ)
    (q : P.sigmaConSet) : (P.decompQuboVecEquiv j y).2 q = y (Sum.inr q) := by rfl

@[simp] lemma decompQuboVecEquiv_symm_inl (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) (p : P.piDecompSet j) :
    (P.decompQuboVecEquiv j).symm (πD, σR) (Sum.inl p) = πD p := by rfl

@[simp] lemma decompQuboVecEquiv_symm_inr (j : Fin n) (πD : P.piDecompSet j → ℝ)
    (σR : P.sigmaConSet → ℝ) (q : P.sigmaConSet) :
    (P.decompQuboVecEquiv j).symm (πD, σR) (Sum.inr q) = σR q := by rfl

/-- A flattened Decomposed QUBO vector `y` is binary if and only if both component vectors are
binary. -/
theorem isBinaryVec_decompQuboVecEquiv_iff (j : Fin n) (y : P.DecompQuboIdx j → ℝ) :
    UnitCommitment.IsBinaryVec y ↔
      UnitCommitment.IsBinaryVec (P.decompQuboVecEquiv j y).1 ∧
        UnitCommitment.IsBinaryVec (P.decompQuboVecEquiv j y).2 := by
  rw [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryVec_iff,
    UnitCommitment.isBinaryVec_iff]
  exact ⟨fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun q ↦ h (Sum.inr q)⟩,
    fun ⟨h₁, h₂⟩ r ↦ Sum.recOn r h₁ h₂⟩

/-- Canonical coordinate embedding of `P.DecompQuboIdx j` into `FullQuboIdx m n`. -/
def decompQuboEmb (j : Fin n) : P.DecompQuboIdx j ↪ FullQuboIdx m n :=
  Function.Embedding.sumMap (Function.Embedding.subtype _) (Function.Embedding.subtype _)

@[simp] lemma decompQuboEmb_inl (j : Fin n) (p : P.piDecompSet j) :
    P.decompQuboEmb j (Sum.inl p) = Sum.inl p.1 := by rfl

@[simp] lemma decompQuboEmb_inr (j : Fin n) (q : P.sigmaConSet) :
    P.decompQuboEmb j (Sum.inr q) = Sum.inr q.1 := by rfl

/-- Constant offset `2n + 2m + (n - |r(j)|)` from expanding the doubly-stochastic and off-block
variable-fixing squared penalties in `P.hDecomp j`. -/
noncomputable def decompQuboConst (j : Fin n) : ℝ :=
  2 * (n : ℝ) + 2 * (m : ℝ) + ((n - (P.rVar j).card : ℕ) : ℝ)

lemma decompQuboConst_def (j : Fin n) :
    P.decompQuboConst j = 2 * (n : ℝ) + 2 * (m : ℝ) + ((n - (P.rVar j).card : ℕ) : ℝ) := by rfl

@[simp, grind =]
lemma decompQuboConst_apply (j : Fin n) :
    P.decompQuboConst j = 2 * (n : ℝ) + 2 * (m : ℝ) + ((n - (P.rVar j).card : ℕ) : ℝ) := by rfl

private noncomputable def fixDiagSet (j : Fin n) : Finset (Fin n × Fin n) :=
  ((P.rVar j)ᶜ).map ⟨fun j' ↦ (j', j'), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

private lemma card_fixDiagSet (j : Fin n) : (P.fixDiagSet j).card = n - (P.rVar j).card := by
  rw [fixDiagSet, Finset.card_map, Finset.card_compl, Fintype.card_fin]

private noncomputable def decompFullAmbientMatrix (j : Fin n) :
    Matrix (FullQuboIdx m n) (FullQuboIdx m n) ℝ :=
  P.fullQuboMatrix +
    Matrix.fromBlocks (-@diagIndMatrix (Fin n × Fin n) _ (P.fixDiagSet j)) 0 0 0

private lemma isSymm_decompFullAmbientMatrix (j : Fin n) :
    (P.decompFullAmbientMatrix j).IsSymm :=
  P.isSymm_fullQuboMatrix.add
    (isSymm_fromBlocks_diag (isSymm_diagIndMatrix _).neg Matrix.isSymm_zero)

private lemma quadForm_decompFullAmbientMatrix_of_isBinary (j : Fin n)
    {x : FullQuboIdx m n → ℝ} (hx : UnitCommitment.IsBinaryVec x) :
    x ⬝ᵥ P.decompFullAmbientMatrix j *ᵥ x + P.decompQuboConst j =
      P.hFull (fullQuboVecEquiv x).1 (fullQuboVecEquiv x).2 +
        P.hFixPenalty j (fullQuboVecEquiv x).1 := by
  have hxInl : UnitCommitment.IsBinaryVec (x ∘ Sum.inl) :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun _ ↦ (UnitCommitment.isBinaryVec_iff _).mp hx _
  have hFull := P.quadForm_fullQuboMatrix_of_isBinary hx
  have hFix : (x ∘ Sum.inl) ⬝ᵥ (-diagIndMatrix (P.fixDiagSet j)) *ᵥ (x ∘ Sum.inl) +
      ((n - (P.rVar j).card : ℕ) : ℝ) = P.hFixPenalty j (fullQuboVecEquiv x).1 := by
    rw [← P.card_fixDiagSet j, quadForm_neg_diagIndMatrix_of_isBinary _ hxInl,
      fixDiagSet, Finset.sum_map, P.hFixPenalty_def]; rfl
  rw [decompFullAmbientMatrix, quadForm_add, quadForm_fromBlocks_diag, P.decompQuboConst_def]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
  rw [fullQuboConst_def] at hFull; linarith

/-- Explicit symmetric `qDecomp j × qDecomp j` QUBO matrix representing the Decomposed symmetry
detection Hamiltonian `P.hDecomp j` over `Π_j` and `Σ`. -/
noncomputable def decompQuboMatrix (j : Fin n) :
    Matrix (P.DecompQuboIdx j) (P.DecompQuboIdx j) ℝ :=
  (P.decompFullAmbientMatrix j).submatrix (P.decompQuboEmb j) (P.decompQuboEmb j)

/-- The Decomposed QUBO matrix `P.decompQuboMatrix j` is symmetric. -/
theorem isSymm_decompQuboMatrix (j : Fin n) : (P.decompQuboMatrix j).IsSymm :=
  isSymm_submatrix (P.isSymm_decompFullAmbientMatrix j) (P.decompQuboEmb j)

/-- The number of nonzero QUBO terms of `P.decompQuboMatrix j` is at most
`P.qDecomp j * (P.qDecomp j + 1) / 2`. -/
theorem decompQuboMatrix_quboTermCount_le (j : Fin n) :
    quboTermCount (P.decompQuboMatrix j) ≤ P.qDecomp j * (P.qDecomp j + 1) / 2 := by
  rw [← P.card_decompQuboIdx j]
  exact quboTermCount_le (P.decompQuboMatrix j)

@[simp] lemma decompQuboMatrix_inl_inl (j : Fin n) (p p' : P.piDecompSet j) :
    P.decompQuboMatrix j (Sum.inl p) (Sum.inl p') =
      P.fullQuboMatrix (Sum.inl p.1) (Sum.inl p'.1) -
        @ite ℝ (p = p' ∧ p.1.1 ∉ P.rVar j) (Classical.dec _) 1 0 := by
  simp only [decompQuboMatrix, decompFullAmbientMatrix, Matrix.submatrix_apply, decompQuboEmb_inl,
    Matrix.add_apply, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, diagIndMatrix]
  by_cases hEq : p = p'
  · subst hEq
    have hmem : p.1 ∈ P.fixDiagSet j ↔ p.1.1 ∉ P.rVar j := by
      simp only [fixDiagSet, Finset.mem_map, Finset.mem_compl]
      refine ⟨fun ⟨c, hc, hcp⟩ ↦ (Prod.ext_iff.mp hcp).1 ▸ hc, fun hnot ↦ ⟨p.1.1, hnot, ?_⟩⟩
      rcases P.mem_piDecompSet_iff.mp p.2 with ⟨hj', _⟩ | ⟨_, hdiag⟩
      · exact absurd hj' hnot
      · exact Prod.ext rfl hdiag
    simp only [Matrix.diagonal_apply_eq, true_and]
    rw [ite_congr (propext hmem) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    split_ifs <;> ring
  · have hne : p.1 ≠ p'.1 := fun h ↦ hEq (Subtype.ext h)
    rw [Matrix.diagonal_apply_ne _ hne]
    simp [hEq]

@[simp] lemma decompQuboMatrix_inl_inr (j : Fin n) (p : P.piDecompSet j) (q : P.sigmaConSet) :
    P.decompQuboMatrix j (Sum.inl p) (Sum.inr q) =
      P.fullQuboMatrix (Sum.inl p.1) (Sum.inr q.1) := by
  simp [decompQuboMatrix, decompFullAmbientMatrix]

@[simp] lemma decompQuboMatrix_inr_inl (j : Fin n) (q : P.sigmaConSet) (p : P.piDecompSet j) :
    P.decompQuboMatrix j (Sum.inr q) (Sum.inl p) =
      P.fullQuboMatrix (Sum.inr q.1) (Sum.inl p.1) := by
  simp [decompQuboMatrix, decompFullAmbientMatrix]

@[simp] lemma decompQuboMatrix_inr_inr (j : Fin n) (q q' : P.sigmaConSet) :
    P.decompQuboMatrix j (Sum.inr q) (Sum.inr q') =
      P.fullQuboMatrix (Sum.inr q.1) (Sum.inr q'.1) := by
  simp [decompQuboMatrix, decompFullAmbientMatrix]

private lemma quadForm_decompQuboMatrix_eq_ambient (j : Fin n) (y : P.DecompQuboIdx j → ℝ) :
    y ⬝ᵥ P.decompQuboMatrix j *ᵥ y =
      fullQuboVecEquiv.symm (P.extendPiDecomp j (P.decompQuboVecEquiv j y).1,
        P.extendSigmaCon (P.decompQuboVecEquiv j y).2) ⬝ᵥ P.decompFullAmbientMatrix j *ᵥ
      fullQuboVecEquiv.symm (P.extendPiDecomp j (P.decompQuboVecEquiv j y).1,
        P.extendSigmaCon (P.decompQuboVecEquiv j y).2) := by
  rw [decompQuboMatrix]
  refine quadForm_submatrix_of_extend (P.decompQuboEmb j) (P.decompFullAmbientMatrix j) ?_ ?_
  · rintro (⟨⟨j', j''⟩, hp⟩ | ⟨⟨i, i'⟩, hq⟩)
    · simp [hp]
    · simp [hq]
  · rintro (⟨j', j''⟩ | ⟨i, i'⟩) hno
    · simp only [fullQuboVecEquiv_symm_inl, P.extendPiDecomp_apply]
      exact dite_eq_right_iff.mpr fun hp ↦ False.elim (hno (Sum.inl ⟨(j', j''), hp⟩) rfl)
    · simp only [fullQuboVecEquiv_symm_inr, P.extendSigmaCon_apply]
      exact dite_eq_right_iff.mpr fun hq ↦ False.elim (hno (Sum.inr ⟨(i, i'), hq⟩) rfl)

/-- On every binary vector `y : P.DecompQuboIdx j → ℝ`, `Optimization.Qubo.quboObj` of
`P.decompQuboMatrix j` with constant `P.decompQuboConst j` equals `P.hDecomp j`. -/
theorem quboObj_decompQuboMatrix_eq_hDecomp {P : MipProblem m n} {j : Fin n}
    {y : P.DecompQuboIdx j → ℝ} (hy : UnitCommitment.IsBinaryVec y) :
    Optimization.Qubo.quboObj (P.decompQuboMatrix j) 0 (P.decompQuboConst j) y =
      P.hDecomp j (P.decompQuboVecEquiv j y).1 (P.decompQuboVecEquiv j y).2 := by
  rcases (P.isBinaryVec_decompQuboVecEquiv_iff j y).mp hy with ⟨hπ, hσ⟩
  let x := fullQuboVecEquiv.symm
    (P.extendPiDecomp j (P.decompQuboVecEquiv j y).1,
      P.extendSigmaCon (P.decompQuboVecEquiv j y).2)
  have hx : UnitCommitment.IsBinaryVec x := by
    rw [isBinaryVec_fullQuboVecEquiv_iff]; simp only [x, Equiv.apply_symm_apply]
    exact ⟨P.isBinaryMatrix_extendPiDecomp_iff.mpr hπ,
      P.isBinaryMatrix_extendSigmaCon_iff.mpr hσ⟩
  rw [Optimization.Qubo.quboObj_apply, zero_dotProduct, add_zero,
    P.quadForm_decompQuboMatrix_eq_ambient j y, P.hDecomp_eq_hFull_add_hFixPenalty]
  simpa [x] using P.quadForm_decompFullAmbientMatrix_of_isBinary j hx

/-- Pure quadratic double-sum representation of `P.hDecomp j` on binary decision vectors. -/
theorem sum_decompQuboMatrix_add_const_eq_hDecomp {P : MipProblem m n} {j : Fin n}
    {y : P.DecompQuboIdx j → ℝ} (hy : UnitCommitment.IsBinaryVec y) :
    (∑ a, ∑ b, P.decompQuboMatrix j a b * y a * y b) + P.decompQuboConst j =
      P.hDecomp j (P.decompQuboVecEquiv j y).1 (P.decompQuboVecEquiv j y).2 := by
  rw [← quboObj_zero_linear_eq_sum, P.quboObj_decompQuboMatrix_eq_hDecomp hy]

/-- Unconditional characterization of global binary minimizers of `P.decompQuboMatrix j` as binary
vectors achieving `P.hDecomp j = 0`. -/
theorem isQUBOMinSol_decompQuboMatrix_iff (j : Fin n) (y : P.DecompQuboIdx j → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (P.decompQuboMatrix j) 0 0 y ↔
      UnitCommitment.IsBinaryVec y ∧
        P.hDecomp j (P.decompQuboVecEquiv j y).1 (P.decompQuboVecEquiv j y).2 = 0 := by
  let y₀ := (P.decompQuboVecEquiv j).symm (P.restrictPiDecomp j 1, P.restrictSigmaCon 1)
  have hy₀ : UnitCommitment.IsBinaryVec y₀ :=
    (P.isBinaryVec_decompQuboVecEquiv_iff j y₀).mpr
      ⟨P.isBinaryVec_restrictPiDecomp j isBinaryMatrix_one,
        P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩
  exact isQUBOMinSol_zero_iff_of_binary_eq
    (fun z hz ↦ P.quboObj_decompQuboMatrix_eq_hDecomp hz)
    (fun z hz ↦ P.hDecomp_nonneg_of_isBinary
      ((P.isBinaryVec_decompQuboVecEquiv_iff j z).mp hz).1
      ((P.isBinaryVec_decompQuboVecEquiv_iff j z).mp hz).2)
    hy₀ (P.hDecomp_identity_eq_zero j) y

/-- Unconditional equivalence between global QUBO minimizers of `P.decompQuboMatrix j` and
formulation symmetry pairs `(π₀, σ₀)` fixing every variable outside `P.rVar j`. -/
theorem isQUBOMinSol_decompQuboMatrix_iff_exists_symm (j : Fin n) (y : P.DecompQuboIdx j → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (P.decompQuboMatrix j) 0 0 y ↔
      ∃ (π₀ : Equiv.Perm (Fin n)) (σ₀ : Equiv.Perm (Fin m)),
        P.extendPiDecomp j (P.decompQuboVecEquiv j y).1 = π₀.permMatrix ℝ ∧
        P.extendSigmaCon (P.decompQuboVecEquiv j y).2 = σ₀.permMatrix ℝ ∧
        P.IsFormulationSymmetryPair π₀ σ₀ ∧
        ∀ j' ∉ P.rVar j, π₀ j' = j' := by
  rw [P.isQUBOMinSol_decompQuboMatrix_iff j]
  refine ⟨fun ⟨hy, hZero⟩ ↦ ?_, fun ⟨π₀, σ₀, hExtPi, hExtSig, hPair, hFix⟩ ↦ ?_⟩
  · rcases (P.isBinaryVec_decompQuboVecEquiv_iff j y).mp hy with ⟨hπ, hσ⟩
    exact P.prop_decomp_symmetry_of_hDecomp_eq_zero hπ hσ hZero
  · have hπ := P.isBinaryMatrix_extendPiDecomp_iff.mp (hExtPi ▸ isBinaryMatrix_permMatrix π₀)
    have hσ := P.isBinaryMatrix_extendSigmaCon_iff.mp (hExtSig ▸ isBinaryMatrix_permMatrix σ₀)
    refine ⟨(P.isBinaryVec_decompQuboVecEquiv_iff j y).mpr ⟨hπ, hσ⟩, ?_⟩
    rw [P.hDecomp_eq_hFull_add_hFixPenalty, hExtPi, hExtSig,
      (P.hFull_permMatrix_eq_zero_iff π₀ σ₀).mpr hPair,
      (P.hFixPenalty_permMatrix_eq_zero_iff j π₀).mpr hFix, add_zero]

/-- Restricting the identity matrix pair `(1, 1)` to `P.DecompQuboIdx j` always yields a global
QUBO minimizer of `P.decompQuboMatrix j`. -/
theorem isQUBOMinSol_decompQuboMatrix_one (j : Fin n) :
    Optimization.Qubo.IsQUBOMinSol (P.decompQuboMatrix j) 0 0
      ((P.decompQuboVecEquiv j).symm (P.restrictPiDecomp j 1, P.restrictSigmaCon 1)) := by
  rw [P.isQUBOMinSol_decompQuboMatrix_iff j]
  exact ⟨(P.isBinaryVec_decompQuboVecEquiv_iff j _).mpr
    ⟨P.isBinaryVec_restrictPiDecomp j isBinaryMatrix_one,
      P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩,
    P.hDecomp_identity_eq_zero j⟩

/-- The minimum pure-quadratic Decomposed QUBO objective value over binary decision vectors equals
`-(P.decompQuboConst j)`. -/
theorem isLeast_quboObj_decompQuboMatrix (j : Fin n) :
    IsLeast
      {v : ℝ | ∃ y : P.DecompQuboIdx j → ℝ, UnitCommitment.IsBinaryVec y ∧
        Optimization.Qubo.quboObj (P.decompQuboMatrix j) 0 0 y = v}
      (-(P.decompQuboConst j)) := by
  let y₀ := (P.decompQuboVecEquiv j).symm (P.restrictPiDecomp j 1, P.restrictSigmaCon 1)
  have hy₀ : UnitCommitment.IsBinaryVec y₀ :=
    (P.isBinaryVec_decompQuboVecEquiv_iff j y₀).mpr
      ⟨P.isBinaryVec_restrictPiDecomp j isBinaryMatrix_one,
        P.isBinaryVec_restrictSigmaCon isBinaryMatrix_one⟩
  exact isLeast_quboObj_zero_of_binary_eq
    (fun z hz ↦ P.quboObj_decompQuboMatrix_eq_hDecomp hz)
    (fun z hz ↦ P.hDecomp_nonneg_of_isBinary
      ((P.isBinaryVec_decompQuboVecEquiv_iff j z).mp hz).1
      ((P.isBinaryVec_decompQuboVecEquiv_iff j z).mp hz).2)
    hy₀ (P.hDecomp_identity_eq_zero j)

end MipProblem

end Papers.arxiv_2512_15070
end
