module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19950.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Stäckel Lift Matrices, Schur-Complement Inverse, and Explicit 3D Lifts

This module constructs the Stäckel lift matrix `ℒ^{(n+1)}(q, p)` on extended phase space, proves
its block upper-triangular determinant, adjugate, and Schur-complement inverse formulas, derives
the lifted Hamiltonians and their mutual involution, and specializes the construction to 3D under
standard Lean axioms.

## Main declarations

* `dropLastPhase`, `lastQ`, `lastP`, `extendPhase`: canonical coordinate projections and section
  between `PhaseSpace (n + 1)` and `PhaseSpace n`.
* `stackelLiftMatrix`, `isRowSeparated_stackelLiftMatrix`,
  `isConfigRowSeparated_stackelLiftMatrix`: `(n + 1) × (n + 1)` Stäckel lift and row separation.
* `det_stackelLiftMatrix`, `adjugate_stackelLiftMatrix_*`, `inv_stackelLiftMatrix`: block
  determinant, cofactor/adjugate identities, and Schur-complement inverse.
* `stackelLiftHamiltonians_castSucc`, `stackelLiftHamiltonians_last`,
  `poissonBracket_stackelLiftHamiltonians_eq_zero`: lifted Hamiltonians and mutual involution.
* `det_stackelLiftMatrix_three`, `stackelLiftHamiltonians_three_*`,
  `hamiltonJacobi_three_iff_separation`: explicit 3D lifted Hamiltonians and separation equations.

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950`): Section `\ref{sec:3.3}`, `\ref{eq:LSM}`, `\ref{eq:LSH}`,
  `\ref{eq:GSS3}`, `\ref{eq:3.12}`, and `\ref{eq:lifted-inverse}`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2509_19950

/-! ### 1. Extended phase space projections and Stäckel lift matrix -/

/-- Projection from extended phase space `PhaseSpace (n + 1)` to base phase space `PhaseSpace n`,
forgetting the lifted canonical pair `(q^{n+1}, p_{n+1})`. -/
def dropLastPhase {n : ℕ} (x : PhaseSpace (n + 1)) : PhaseSpace n :=
  (WithLp.toLp 2 fun i : Fin n ↦ x.1 i.castSucc, WithLp.toLp 2 fun i : Fin n ↦ x.2 i.castSucc)

/-- Unfolding lemma for `dropLastPhase`. -/
theorem dropLastPhase_def {n : ℕ} (x : PhaseSpace (n + 1)) :
    dropLastPhase x =
      (WithLp.toLp 2 fun i : Fin n ↦ x.1 i.castSucc,
        WithLp.toLp 2 fun i : Fin n ↦ x.2 i.castSucc) := by rfl

/-- Configuration coordinates of `dropLastPhase x`. -/
@[simp]
theorem dropLastPhase_fst_apply {n : ℕ} (x : PhaseSpace (n + 1)) (i : Fin n) :
    (dropLastPhase x).1 i = x.1 i.castSucc := by rfl

/-- Momentum coordinates of `dropLastPhase x`. -/
@[simp]
theorem dropLastPhase_snd_apply {n : ℕ} (x : PhaseSpace (n + 1)) (i : Fin n) :
    (dropLastPhase x).2 i = x.2 i.castSucc := by rfl

/-- The lifted configuration coordinate `q^{n+1}` on `PhaseSpace (n + 1)`. -/
def lastQ {n : ℕ} (x : PhaseSpace (n + 1)) : ℝ :=
  x.1 (Fin.last n)

/-- The lifted momentum coordinate `p_{n+1}` on `PhaseSpace (n + 1)`. -/
def lastP {n : ℕ} (x : PhaseSpace (n + 1)) : ℝ :=
  x.2 (Fin.last n)

/-- Unfolding lemma for `lastQ`. -/
theorem lastQ_def {n : ℕ} : lastQ (n := n) = fun x ↦ x.1 (Fin.last n) := by rfl

/-- Unfolding lemma for `lastP`. -/
theorem lastP_def {n : ℕ} : lastP (n := n) = fun x ↦ x.2 (Fin.last n) := by rfl

/-- Pointwise evaluation of `lastQ`. -/
@[simp]
theorem lastQ_apply {n : ℕ} (x : PhaseSpace (n + 1)) : lastQ x = x.1 (Fin.last n) := by rfl

/-- Pointwise evaluation of `lastP`. -/
@[simp]
theorem lastP_apply {n : ℕ} (x : PhaseSpace (n + 1)) : lastP x = x.2 (Fin.last n) := by rfl

/-- Embedding of `(x, q_{n+1}, p_{n+1})` into `PhaseSpace (n + 1)`. -/
def extendPhase {n : ℕ} (x : PhaseSpace n) (qn pn : ℝ) : PhaseSpace (n + 1) :=
  (WithLp.toLp 2 (Fin.snoc (fun i ↦ x.1 i) qn), WithLp.toLp 2 (Fin.snoc (fun i ↦ x.2 i) pn))

/-- Unfolding lemma for `extendPhase`. -/
theorem extendPhase_def {n : ℕ} (x : PhaseSpace n) (qn pn : ℝ) :
    extendPhase x qn pn =
      (WithLp.toLp 2 (Fin.snoc (fun i ↦ x.1 i) qn),
        WithLp.toLp 2 (Fin.snoc (fun i ↦ x.2 i) pn)) := by rfl

/-- Projecting `extendPhase x qn pn` recovers `x`. -/
@[simp]
theorem dropLastPhase_extendPhase {n : ℕ} (x : PhaseSpace n) (qn pn : ℝ) :
    dropLastPhase (extendPhase x qn pn) = x := by
  ext i <;> simp [dropLastPhase_def, extendPhase_def]

/-- The last configuration coordinate of `extendPhase x qn pn` is `qn`. -/
theorem lastQ_extendPhase {n : ℕ} (x : PhaseSpace n) (qn pn : ℝ) :
    lastQ (extendPhase x qn pn) = qn := by
  simp [extendPhase_def]

/-- The last momentum coordinate of `extendPhase x qn pn` is `pn`. -/
theorem lastP_extendPhase {n : ℕ} (x : PhaseSpace n) (qn pn : ℝ) :
    lastP (extendPhase x qn pn) = pn := by
  simp [extendPhase_def]

/-- Reconstructing `x : PhaseSpace (n + 1)` from `dropLastPhase x`, `lastQ x`, and `lastP x`. -/
theorem extendPhase_dropLastPhase {n : ℕ} (x : PhaseSpace (n + 1)) :
    extendPhase (dropLastPhase x) (lastQ x) (lastP x) = x := by
  ext i <;> refine Fin.lastCases ?_ ?_ i <;> simp [extendPhase_def, dropLastPhase_def]

/-- `dropLastPhase` is differentiable everywhere on `PhaseSpace (n + 1)`. -/
theorem differentiable_dropLastPhase {n : ℕ} :
    Differentiable ℝ (dropLastPhase (n := n)) := by
  let L : PhaseSpace (n + 1) →ₗ[ℝ] PhaseSpace n :=
    { toFun := dropLastPhase
      map_add' := fun x y ↦ by ext i <;> simp [dropLastPhase_def]
      map_smul' := fun c x ↦ by ext i <;> simp [dropLastPhase_def] }
  exact L.toContinuousLinearMap.differentiable

/-- The Stäckel lift matrix `ℒ^{(n+1)}(q, p)`: top-left `n × n` block `S(dropLastPhase x)`,
last column `col i (q^i, p_i)`, zero bottom-left row, and bottom-right entry
`bottom (q^{n+1}, p_{n+1})`. -/
def stackelLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ)
    (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (bottom (lastQ x) (lastP x)) (fun _ ↦ 0) j)
      (fun i' ↦
        Fin.lastCases (col i' (x.1 i'.castSucc) (x.2 i'.castSucc))
          (fun j' ↦ S (dropLastPhase x) i' j') j)
      i

/-- Unfolding lemma for `stackelLiftMatrix`. -/
theorem stackelLiftMatrix_def {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ)
    (bottom : ℝ → ℝ → ℝ)
    (x : PhaseSpace (n + 1)) :
    stackelLiftMatrix S col bottom x =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (bottom (lastQ x) (lastP x)) (fun _ ↦ 0) j)
          (fun i' ↦
            Fin.lastCases (col i' (x.1 i'.castSucc) (x.2 i'.castSucc))
              (fun j' ↦ S (dropLastPhase x) i' j') j)
          i := by rfl

/-- Top-left block entry of `stackelLiftMatrix`. -/
@[simp]
theorem stackelLiftMatrix_castSucc_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (i j : Fin n) :
    stackelLiftMatrix S col bottom x i.castSucc j.castSucc = S (dropLastPhase x) i j := by
  simp [stackelLiftMatrix_def]

/-- Top-right column entry of `stackelLiftMatrix`. -/
@[simp]
theorem stackelLiftMatrix_castSucc_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (i : Fin n) :
    stackelLiftMatrix S col bottom x i.castSucc (Fin.last n) =
      col i (x.1 i.castSucc) (x.2 i.castSucc) := by
  simp [stackelLiftMatrix_def]

/-- Bottom-left row entries of `stackelLiftMatrix` vanish. -/
@[simp]
theorem stackelLiftMatrix_last_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (j : Fin n) :
    stackelLiftMatrix S col bottom x (Fin.last n) j.castSucc = 0 := by
  simp [stackelLiftMatrix_def]

/-- Bottom-right corner entry of `stackelLiftMatrix`. -/
@[simp]
theorem stackelLiftMatrix_last_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) :
    stackelLiftMatrix S col bottom x (Fin.last n) (Fin.last n) =
      bottom (lastQ x) (lastP x) := by
  simp [stackelLiftMatrix_def]

/-- The Stäckel lift of any row-separated matrix is again row-separated. -/
theorem isRowSeparated_stackelLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsRowSeparated S) (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) :
    IsRowSeparated (stackelLiftMatrix S col bottom) := by
  rw [isRowSeparated_iff]
  intro i j x y
  refine Fin.lastCases ?_ ?_ i
  · intro hq hp
    refine Fin.lastCases ?_ ?_ j
    · simp only [stackelLiftMatrix_last_last, lastQ_apply, lastP_apply, hq, hp]
    · intro j'
      simp only [stackelLiftMatrix_last_castSucc]
  · intro i' hq hp
    refine Fin.lastCases ?_ ?_ j
    · simp only [stackelLiftMatrix_castSucc_last, hq, hp]
    · intro j'
      simp only [stackelLiftMatrix_castSucc_castSucc]
      exact isRowSeparated_iff.mp hS i' j' (dropLastPhase x) (dropLastPhase y) hq hp

/-- When the base matrix `S` and lifting entries `col`, `bottom` are independent of momenta,
the Stäckel lift is a classical configuration-only Stäckel matrix. -/
theorem isConfigRowSeparated_stackelLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    (hS : IsConfigRowSeparated S)
    {col : Fin n → ℝ → ℝ → ℝ} (hcol : ∀ i q p₁ p₂, col i q p₁ = col i q p₂)
    {bottom : ℝ → ℝ → ℝ} (hbot : ∀ q p₁ p₂, bottom q p₁ = bottom q p₂) :
    IsConfigRowSeparated (stackelLiftMatrix S col bottom) := by
  rw [isConfigRowSeparated_iff]
  intro i j x y
  refine Fin.lastCases ?_ ?_ i
  · intro hq
    refine Fin.lastCases ?_ ?_ j
    · simp only [stackelLiftMatrix_last_last, lastQ_apply, lastP_apply]
      rw [hq]
      exact hbot _ _ _
    · intro j'
      simp only [stackelLiftMatrix_last_castSucc]
  · intro i' hq
    refine Fin.lastCases ?_ ?_ j
    · simp only [stackelLiftMatrix_castSucc_last]
      rw [hq]
      exact hcol _ _ _ _
    · intro j'
      simp only [stackelLiftMatrix_castSucc_castSucc]
      exact isConfigRowSeparated_iff.mp hS i' j' (dropLastPhase x) (dropLastPhase y) hq

/-- Entrywise differentiability of `stackelLiftMatrix`. -/
theorem differentiableAt_stackelLiftMatrix {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ} {x : PhaseSpace (n + 1)}
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol : ∀ i, DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦
      col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦ bottom (lastQ y) (lastP y)) x)
    (i j : Fin (n + 1)) :
    DifferentiableAt ℝ (fun y ↦ stackelLiftMatrix S col bottom y i j) x := by
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · simpa only [stackelLiftMatrix_last_last] using hbot
    · intro j'
      simpa only [stackelLiftMatrix_last_castSucc] using differentiableAt_const (0 : ℝ)
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · simpa only [stackelLiftMatrix_castSucc_last] using hcol i'
    · intro j'
      have hcomp := (hS i' j').comp x (differentiable_dropLastPhase x)
      simpa only [Function.comp_def, stackelLiftMatrix_castSucc_castSucc] using hcomp

/-! ### 3. Block upper-triangular determinant, Schur-complement inverse, and adjugate -/

private def liftToBlocks {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks S (Matrix.of fun i _ ↦ c i) 0 (Matrix.of fun _ _ ↦ b)

private theorem castAdd_one_eq_castSucc {n : ℕ} (i : Fin n) :
    Fin.castAdd 1 i = i.castSucc :=
  rfl

private theorem natAdd_zero_eq_last {n : ℕ} :
    Fin.natAdd n (0 : Fin 1) = Fin.last n := by
  ext; simp

private theorem stackelLiftMatrix_submatrix_finSumFinEquiv {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) :
    (stackelLiftMatrix S col bottom x).submatrix finSumFinEquiv finSumFinEquiv =
      liftToBlocks (S (dropLastPhase x))
        (fun i ↦ col i (x.1 i.castSucc) (x.2 i.castSucc)) (bottom (lastQ x) (lastP x)) := by
  ext i j
  cases i with
  | inl i' =>
    cases j with
    | inl j' => simp [liftToBlocks, castAdd_one_eq_castSucc]
    | inr j' =>
      fin_cases j'
      simp [liftToBlocks, castAdd_one_eq_castSucc, natAdd_zero_eq_last]
  | inr i' =>
    fin_cases i'
    cases j with
    | inl j' => simp [liftToBlocks, castAdd_one_eq_castSucc, natAdd_zero_eq_last]
    | inr j' =>
      fin_cases j'
      simp [liftToBlocks, natAdd_zero_eq_last]

private theorem adjugate_liftToBlocks_inl_inl {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (b : ℝ) (j r : Fin n) :
    (liftToBlocks S c b).adjugate (Sum.inl j) (Sum.inl r) = b * S.adjugate j r := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have hmat :
      (liftToBlocks S c b).updateRow (Sum.inl r) (Pi.single (Sum.inl j) 1) =
        Matrix.fromBlocks (S.updateRow r (Pi.single j 1))
          (Matrix.of fun i (_ : Fin 1) ↦ if i = r then 0 else c i) 0
          (Matrix.of fun _ _ ↦ b) := by
    ext a d
    cases a with
    | inl a' =>
      by_cases har : a' = r
      · subst har
        cases d <;> simp [liftToBlocks, Matrix.updateRow_self, Pi.single_apply]
      · cases d with
        | inl d' =>
          simp [liftToBlocks,
            Matrix.updateRow_ne (Sum.inl_injective.ne har : (Sum.inl a' : Fin n ⊕ Fin 1) ≠ _),
            Matrix.updateRow_ne har]
        | inr d' => simp [liftToBlocks, har]
    | inr a' => cases d <;> simp [liftToBlocks]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
  simp [mul_comm]

private theorem adjugate_liftToBlocks_inr_inl {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (b : ℝ) (r : Fin n) :
    (liftToBlocks S c b).adjugate (Sum.inr 0) (Sum.inl r) = 0 := by
  rw [Matrix.adjugate_apply]
  have hmat :
      (liftToBlocks S c b).updateRow (Sum.inl r) (Pi.single (Sum.inr 0) 1) =
        Matrix.fromBlocks (S.updateRow r 0)
          (Matrix.of fun i (_ : Fin 1) ↦ if i = r then 1 else c i) 0
          (Matrix.of fun _ _ ↦ b) := by
    ext a d
    cases a with
    | inl a' =>
      by_cases har : a' = r
      · subst har
        cases d with
        | inl d' => simp [liftToBlocks, Matrix.updateRow_self]
        | inr d' => fin_cases d'; simp [liftToBlocks, Matrix.updateRow_self]
      · cases d with
        | inl d' =>
          simp [liftToBlocks,
            Matrix.updateRow_ne (Sum.inl_injective.ne har : (Sum.inl a' : Fin n ⊕ Fin 1) ≠ _),
            Matrix.updateRow_ne har]
        | inr d' => simp [liftToBlocks, har]
    | inr a' => cases d <;> simp [liftToBlocks]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]
  rw [Matrix.det_eq_zero_of_row_eq_zero r fun k ↦ by simp, zero_mul]

private theorem adjugate_liftToBlocks_inr_inr {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (b : ℝ) :
    (liftToBlocks S c b).adjugate (Sum.inr 0) (Sum.inr 0) = S.det := by
  rw [Matrix.adjugate_apply]
  have hmat :
      (liftToBlocks S c b).updateRow (Sum.inr 0) (Pi.single (Sum.inr 0) 1) =
        Matrix.fromBlocks S (Matrix.of fun i _ ↦ c i) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a d
    cases a with
    | inl a' => cases d <;> simp [liftToBlocks]
    | inr a' =>
      fin_cases a'
      cases d with
      | inl d' => simp [liftToBlocks, Matrix.updateRow_self]
      | inr d' => fin_cases d'; simp [liftToBlocks, Matrix.updateRow_self]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem adjugate_liftToBlocks_inl_inr {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (b : ℝ) (j : Fin n) :
    (liftToBlocks S c b).adjugate (Sum.inl j) (Sum.inr 0) =
      -∑ i : Fin n, S.adjugate j i * c i := by
  rw [Matrix.adjugate_apply]
  set M := (liftToBlocks S c b).updateRow (Sum.inr 0) (Pi.single (Sum.inl j) 1)
  have hcol : (fun k ↦ M k (Sum.inr 0)) = ∑ i : Fin n, c i • Pi.single (Sum.inl i) (1 : ℝ) := by
    ext k
    cases k with
    | inl k' => simp [M, liftToBlocks, Finset.sum_apply, Pi.single_apply]
    | inr k' => fin_cases k'; simp [M, Finset.sum_apply]
  have hM : M.det = M.cramer (fun k ↦ M k (Sum.inr 0)) (Sum.inr 0) := by
    rw [Matrix.cramer_apply, Matrix.updateCol_eq_self]
  rw [hM, hcol, map_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin n,
      (M.cramer (c i • Pi.single (Sum.inl i) (1 : ℝ))) (Sum.inr 0) = -(S.adjugate j i * c i) := by
    intro i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
    set Mi := M.updateCol (Sum.inr 0) (Pi.single (Sum.inl i) (1 : ℝ))
    have hperm := Matrix.det_permute (Equiv.swap (Sum.inl i) (Sum.inr (0 : Fin 1))) Mi
    have hsign : (Equiv.Perm.sign (Equiv.swap (Sum.inl i) (Sum.inr (0 : Fin 1))) : ℝ) = -1 := by
      rw [Equiv.Perm.sign_swap (by simp)]
      norm_num
    have hsub : Mi.submatrix (Equiv.swap (Sum.inl i) (Sum.inr 0)) id =
        Matrix.fromBlocks (S.updateRow i (Pi.single j 1)) 0 (Matrix.of fun _ k ↦ S i k)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext a d
      cases a with
      | inl a' =>
        by_cases hai : a' = i
        · subst hai
          cases d with
          | inl d' =>
            simp [Mi, M, liftToBlocks, Equiv.swap_apply_left, Matrix.updateRow_self,
              Pi.single_apply]
          | inr d' => fin_cases d'; simp [Mi, Equiv.swap_apply_left]
        · have hne1 : (Sum.inl a' : Fin n ⊕ Fin 1) ≠ Sum.inl i := Sum.inl_injective.ne hai
          have hne2 : (Sum.inl a' : Fin n ⊕ Fin 1) ≠ Sum.inr (0 : Fin 1) := by simp
          cases d with
          | inl d' =>
            simp [Mi, M, liftToBlocks, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
              Matrix.updateRow_ne hai]
          | inr d' =>
            fin_cases d'
            simp [Mi, Equiv.swap_apply_of_ne_of_ne hne1 hne2, hne1]
      | inr a' =>
        fin_cases a'
        cases d with
        | inl d' => simp [Mi, M, liftToBlocks, Equiv.swap_apply_right]
        | inr d' => fin_cases d'; simp [Mi, Equiv.swap_apply_right]
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, ← Matrix.adjugate_apply,
      hsign] at hperm
    have hdetMi : Mi.det = -S.adjugate j i := by linarith
    rw [hdetMi]
    ring
  simp only [hterm, Finset.sum_neg_distrib]

/-- Determinant of a Stäckel lift matrix: `det ℒ^{(n+1)} = S_{n+1,n+1} * det S^{(n)}`. -/
theorem det_stackelLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) :
    (stackelLiftMatrix S col bottom x).det =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,
    stackelLiftMatrix_submatrix_finSumFinEquiv, liftToBlocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_one]
  simp [mul_comm]

/-- Top-left adjugate entries of a Stäckel lift matrix:
`adj(ℒ)_{j, r} = S_{n+1,n+1} * adj(S)_{j, r}` for `j, r < n`. -/
theorem adjugate_stackelLiftMatrix_castSucc_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (j r : Fin n) :
    (stackelLiftMatrix S col bottom x).adjugate j.castSucc r.castSucc =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).adjugate j r := by
  have h := congrFun (congrFun
    (Matrix.adjugate_submatrix_equiv_self finSumFinEquiv (stackelLiftMatrix S col bottom x))
    (Sum.inl j)) (Sum.inl r)
  rw [stackelLiftMatrix_submatrix_finSumFinEquiv, adjugate_liftToBlocks_inl_inl] at h
  simpa [Matrix.submatrix_apply, castAdd_one_eq_castSucc] using h.symm

/-- Top-right column adjugate entries of a Stäckel lift matrix:
`adj(ℒ)_{j, n+1} = - ∑ i, adj(S)_{j, i} * S_{i, n+1}`. -/
theorem adjugate_stackelLiftMatrix_castSucc_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (j : Fin n) :
    (stackelLiftMatrix S col bottom x).adjugate j.castSucc (Fin.last n) =
      -∑ i : Fin n,
        (S (dropLastPhase x)).adjugate j i * col i (x.1 i.castSucc) (x.2 i.castSucc) := by
  have h := congrFun (congrFun
    (Matrix.adjugate_submatrix_equiv_self finSumFinEquiv (stackelLiftMatrix S col bottom x))
    (Sum.inl j)) (Sum.inr 0)
  rw [stackelLiftMatrix_submatrix_finSumFinEquiv, adjugate_liftToBlocks_inl_inr] at h
  simpa [Matrix.submatrix_apply, castAdd_one_eq_castSucc, natAdd_zero_eq_last] using h.symm

/-- Bottom-left adjugate entries of a Stäckel lift matrix vanish. -/
theorem adjugate_stackelLiftMatrix_last_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) (r : Fin n) :
    (stackelLiftMatrix S col bottom x).adjugate (Fin.last n) r.castSucc = 0 := by
  have h := congrFun (congrFun
    (Matrix.adjugate_submatrix_equiv_self finSumFinEquiv (stackelLiftMatrix S col bottom x))
    (Sum.inr 0)) (Sum.inl r)
  rw [stackelLiftMatrix_submatrix_finSumFinEquiv, adjugate_liftToBlocks_inr_inl] at h
  simpa [Matrix.submatrix_apply, castAdd_one_eq_castSucc, natAdd_zero_eq_last] using h.symm

/-- Bottom-right adjugate entry of a Stäckel lift matrix equals `det S^{(n)}`. -/
theorem adjugate_stackelLiftMatrix_last_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1)) :
    (stackelLiftMatrix S col bottom x).adjugate (Fin.last n) (Fin.last n) =
      (S (dropLastPhase x)).det := by
  have h := congrFun (congrFun
    (Matrix.adjugate_submatrix_equiv_self finSumFinEquiv (stackelLiftMatrix S col bottom x))
    (Sum.inr 0)) (Sum.inr 0)
  rw [stackelLiftMatrix_submatrix_finSumFinEquiv, adjugate_liftToBlocks_inr_inr] at h
  simpa [Matrix.submatrix_apply, natAdd_zero_eq_last] using h.symm

/-- Explicit Schur-complement inverse of a Stäckel lift matrix. -/
theorem inv_stackelLiftMatrix {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) :
    (stackelLiftMatrix S col bottom x)⁻¹ =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (bottom (lastQ x) (lastP x))⁻¹ (fun _ ↦ 0) j)
          (fun i' ↦
            Fin.lastCases
              (-(bottom (lastQ x) (lastP x))⁻¹ *
                ∑ k : Fin n,
                  (S (dropLastPhase x))⁻¹ i' k * col k (x.1 k.castSucc) (x.2 k.castSucc))
              (fun j' ↦ (S (dropLastPhase x))⁻¹ i' j') j)
          i := by
  ext i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', det_stackelLiftMatrix]
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · rw [adjugate_stackelLiftMatrix_last_last]
      simp only [Matrix.of_apply, Fin.lastCases_last]
      field_simp [hb, hS]
    · intro j'
      rw [adjugate_stackelLiftMatrix_last_castSucc]
      simp
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · rw [adjugate_stackelLiftMatrix_castSucc_last]
      simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        mul_inv, Finset.mul_sum, mul_neg, neg_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · intro j'
      rw [adjugate_stackelLiftMatrix_castSucc_castSucc]
      simp only [Matrix.of_apply, Fin.lastCases_castSucc, Matrix.inv_def, Matrix.smul_apply,
        smul_eq_mul, Ring.inverse_eq_inv']
      field_simp [hb, hS]

/-- Top-left block entry of the inverse of a Stäckel lift matrix. -/
theorem inv_stackelLiftMatrix_castSucc_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) (i j : Fin n) :
    (stackelLiftMatrix S col bottom x)⁻¹ i.castSucc j.castSucc = (S (dropLastPhase x))⁻¹ i j := by
  rw [inv_stackelLiftMatrix S col bottom x hS hb]
  simp

/-- Top-right column entry of the inverse of a Stäckel lift matrix. -/
theorem inv_stackelLiftMatrix_castSucc_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) (i : Fin n) :
    (stackelLiftMatrix S col bottom x)⁻¹ i.castSucc (Fin.last n) =
      -(bottom (lastQ x) (lastP x))⁻¹ *
        ∑ k : Fin n, (S (dropLastPhase x))⁻¹ i k * col k (x.1 k.castSucc) (x.2 k.castSucc) := by
  rw [inv_stackelLiftMatrix S col bottom x hS hb]
  simp

/-- Bottom-left row entries of the inverse of a Stäckel lift matrix vanish. -/
theorem inv_stackelLiftMatrix_last_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) (j : Fin n) :
    (stackelLiftMatrix S col bottom x)⁻¹ (Fin.last n) j.castSucc = 0 := by
  rw [inv_stackelLiftMatrix S col bottom x hS hb]
  simp

/-- Bottom-right entry of the inverse of a Stäckel lift matrix. -/
theorem inv_stackelLiftMatrix_last_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) :
    (stackelLiftMatrix S col bottom x)⁻¹ (Fin.last n) (Fin.last n) =
      (bottom (lastQ x) (lastP x))⁻¹ := by
  rw [inv_stackelLiftMatrix S col bottom x hS hb]
  simp

/-- Explicit formula for the first `n` Hamiltonians of a Stäckel lift. -/
theorem stackelLiftHamiltonians_castSucc {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) (j : Fin n) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f x j.castSucc =
      (∑ k : Fin n, (S (dropLastPhase x))⁻¹ j k * f x k.castSucc) -
        (bottom (lastQ x) (lastP x))⁻¹ *
          (∑ k : Fin n, (S (dropLastPhase x))⁻¹ j k * col k (x.1 k.castSucc) (x.2 k.castSucc)) *
            f x (Fin.last n) := by
  rw [stackelHamiltonians_apply, Fin.sum_univ_castSucc,
    inv_stackelLiftMatrix_castSucc_last S col bottom x hS hb]
  simp only [inv_stackelLiftMatrix_castSucc_castSucc S col bottom x hS hb]
  ring

/-- Explicit formula for the `(n + 1)`-st Hamiltonian of a Stäckel lift. -/
theorem stackelLiftHamiltonians_last {n : ℕ}
    (S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (col : Fin n → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ) (x : PhaseSpace (n + 1))
    (hS : (S (dropLastPhase x)).det ≠ 0) (hb : bottom (lastQ x) (lastP x) ≠ 0) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f x (Fin.last n) =
      (bottom (lastQ x) (lastP x))⁻¹ * f x (Fin.last n) := by
  rw [stackelHamiltonians_apply, Fin.sum_univ_castSucc,
    inv_stackelLiftMatrix_last_last S col bottom x hS hb]
  simp [inv_stackelLiftMatrix_last_castSucc S col bottom x hS hb]


/-! ### 3. Lifted Stäckel involution and explicit 3D Stäckel lift -/

/-- **Lifted Stäckel Involution Corollary**: the Hamiltonians produced by a Stäckel lift of an
invertible row-separated matrix `S` with nonvanishing corner `bottom` are in mutual involution. -/
theorem poissonBracket_stackelLiftHamiltonians_eq_zero {n : ℕ}
    {S : PhaseSpace n → Matrix (Fin n) (Fin n) ℝ}
    {col : Fin n → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace (n + 1) → Fin (n + 1) → ℝ} {x : PhaseSpace (n + 1)}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦
      col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace (n + 1) ↦
      bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hS_det : (S (dropLastPhase x)).det ≠ 0)
    (hbot_ne : bottom (lastQ x) (lastP x) ≠ 0) (a b : Fin (n + 1)) :
    (stdOmega (n + 1)).poissonBracket
      (fun y ↦ stackelHamiltonians (stackelLiftMatrix S col bottom) f y a)
      (fun y ↦ stackelHamiltonians (stackelLiftMatrix S col bottom) f y b) x = 0 := by
  refine poissonBracket_stackelHamiltonians_eq_zero
    (isRowSeparated_stackelLiftMatrix hS_sep col bottom) hf_sep
    (differentiableAt_stackelLiftMatrix hS_diff hcol_diff hbot_diff) hf_diff ?_ a b
  rw [det_stackelLiftMatrix]
  exact mul_ne_zero hbot_ne hS_det

/-- Explicit determinant of the 3D Stäckel lift matrix `ℒ^{(3)}`. -/
theorem det_stackelLiftMatrix_three
    (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    (stackelLiftMatrix S col bottom x).det =
      bottom (lastQ x) (lastP x) *
        (S (dropLastPhase x) 0 0 * S (dropLastPhase x) 1 1 -
          S (dropLastPhase x) 0 1 * S (dropLastPhase x) 1 0) := by
  rw [det_stackelLiftMatrix, Matrix.det_fin_two]

/-- Explicit formula for the first Hamiltonian in the 3D Stäckel lift. -/
theorem stackelLiftHamiltonians_three_zero
    (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace 3 → Fin 3 → ℝ) (x : PhaseSpace 3)
    (hdet : (stackelLiftMatrix S col bottom x).det ≠ 0) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f x 0 =
      (stackelLiftMatrix S col bottom x).det⁻¹ *
        (S (dropLastPhase x) 1 1 * bottom (lastQ x) (lastP x) * f x 0 -
          S (dropLastPhase x) 0 1 * bottom (lastQ x) (lastP x) * f x 1 +
          (S (dropLastPhase x) 0 1 * col 1 (x.1 1) (x.2 1) -
            col 0 (x.1 0) (x.2 0) * S (dropLastPhase x) 1 1) * f x 2) := by
  rw [stackelHamiltonians_eq_adjugate _ _ _ hdet 0, Fin.sum_univ_three]
  have h00 : (stackelLiftMatrix S col bottom x).adjugate 0 0 =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).adjugate 0 0 :=
    adjugate_stackelLiftMatrix_castSucc_castSucc S col bottom x 0 0
  have h01 : (stackelLiftMatrix S col bottom x).adjugate 0 1 =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).adjugate 0 1 :=
    adjugate_stackelLiftMatrix_castSucc_castSucc S col bottom x 0 1
  have h02 : (stackelLiftMatrix S col bottom x).adjugate 0 2 =
      -∑ i : Fin 2,
        (S (dropLastPhase x)).adjugate 0 i * col i (x.1 i.castSucc) (x.2 i.castSucc) :=
    adjugate_stackelLiftMatrix_castSucc_last S col bottom x 0
  rw [h00, h01, h02, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hc0, hc1]
  ring

/-- Explicit formula for the second Hamiltonian in the 3D Stäckel lift. -/
theorem stackelLiftHamiltonians_three_one
    (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace 3 → Fin 3 → ℝ) (x : PhaseSpace 3)
    (hdet : (stackelLiftMatrix S col bottom x).det ≠ 0) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f x 1 =
      (stackelLiftMatrix S col bottom x).det⁻¹ *
        (-S (dropLastPhase x) 1 0 * bottom (lastQ x) (lastP x) * f x 0 +
          S (dropLastPhase x) 0 0 * bottom (lastQ x) (lastP x) * f x 1 +
          (col 0 (x.1 0) (x.2 0) * S (dropLastPhase x) 1 0 -
            S (dropLastPhase x) 0 0 * col 1 (x.1 1) (x.2 1)) * f x 2) := by
  rw [stackelHamiltonians_eq_adjugate _ _ _ hdet 1, Fin.sum_univ_three]
  have h10 : (stackelLiftMatrix S col bottom x).adjugate 1 0 =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).adjugate 1 0 :=
    adjugate_stackelLiftMatrix_castSucc_castSucc S col bottom x 1 0
  have h11 : (stackelLiftMatrix S col bottom x).adjugate 1 1 =
      bottom (lastQ x) (lastP x) * (S (dropLastPhase x)).adjugate 1 1 :=
    adjugate_stackelLiftMatrix_castSucc_castSucc S col bottom x 1 1
  have h12 : (stackelLiftMatrix S col bottom x).adjugate 1 2 =
      -∑ i : Fin 2,
        (S (dropLastPhase x)).adjugate 1 i * col i (x.1 i.castSucc) (x.2 i.castSucc) :=
    adjugate_stackelLiftMatrix_castSucc_last S col bottom x 1
  rw [h10, h11, h12, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hc0, hc1]
  ring

/-- Explicit formula for the third Hamiltonian in the 3D Stäckel lift. -/
theorem stackelLiftHamiltonians_three_two
    (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace 3 → Fin 3 → ℝ) (x : PhaseSpace 3)
    (hdet : (stackelLiftMatrix S col bottom x).det ≠ 0) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f x 2 =
      (stackelLiftMatrix S col bottom x).det⁻¹ *
         ((S (dropLastPhase x) 0 0 * S (dropLastPhase x) 1 1 -
          S (dropLastPhase x) 0 1 * S (dropLastPhase x) 1 0) * f x 2) := by
  rw [stackelHamiltonians_eq_adjugate _ _ _ hdet 2, Fin.sum_univ_three]
  have h20 : (stackelLiftMatrix S col bottom x).adjugate 2 0 = 0 :=
    adjugate_stackelLiftMatrix_last_castSucc S col bottom x 0
  have h21 : (stackelLiftMatrix S col bottom x).adjugate 2 1 = 0 :=
    adjugate_stackelLiftMatrix_last_castSucc S col bottom x 1
  have h22 : (stackelLiftMatrix S col bottom x).adjugate 2 2 = (S (dropLastPhase x)).det :=
    adjugate_stackelLiftMatrix_last_last S col bottom x
  rw [h20, h21, h22, Matrix.det_fin_two]
  ring

/-- Mutual involution of the 3D Stäckel-lifted Hamiltonians `(H_1, H_2, H_3)`. -/
theorem poissonBracket_stackelLiftHamiltonians_three_eq_zero
    {S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ}
    {col : Fin 2 → ℝ → ℝ → ℝ} {bottom : ℝ → ℝ → ℝ}
    {f : PhaseSpace 3 → Fin 3 → ℝ} {x : PhaseSpace 3}
    (hS_sep : IsRowSeparated S) (hf_sep : IsSeparatedVec f)
    (hS_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) (dropLastPhase x))
    (hcol_diff : ∀ i, DifferentiableAt ℝ (fun y : PhaseSpace 3 ↦
      col i (y.1 i.castSucc) (y.2 i.castSucc)) x)
    (hbot_diff : DifferentiableAt ℝ (fun y : PhaseSpace 3 ↦ bottom (lastQ y) (lastP y)) x)
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x)
    (hS_det : (S (dropLastPhase x)).det ≠ 0)
    (hbot_ne : bottom (lastQ x) (lastP x) ≠ 0) (a b : Fin 3) :
    (stdOmega 3).poissonBracket
      (fun y ↦ stackelHamiltonians (stackelLiftMatrix S col bottom) f y a)
      (fun y ↦ stackelHamiltonians (stackelLiftMatrix S col bottom) f y b) x = 0 :=
  poissonBracket_stackelLiftHamiltonians_eq_zero hS_sep hf_sep hS_diff hcol_diff hbot_diff
    hf_diff hS_det hbot_ne a b

/-- The three explicit separation equations of the 3D Stäckel lift. -/
theorem hamiltonJacobi_three_iff_separation
    (S : PhaseSpace 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (col : Fin 2 → ℝ → ℝ → ℝ) (bottom : ℝ → ℝ → ℝ)
    (f : PhaseSpace 3 → Fin 3 → ℝ)
    (W : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3))
    (h : Fin 3 → ℝ)
    (hdet : (stackelLiftMatrix S col bottom (q, gradient W q)).det ≠ 0) :
    stackelHamiltonians (stackelLiftMatrix S col bottom) f (q, gradient W q) = h ↔
      (f (q, gradient W q) 0 -
          S (dropLastPhase (q, gradient W q)) 0 0 * h 0 -
          S (dropLastPhase (q, gradient W q)) 0 1 * h 1 -
          col 0 (q 0) (gradient W q 0) * h 2 = 0) ∧
      (f (q, gradient W q) 1 -
          S (dropLastPhase (q, gradient W q)) 1 0 * h 0 -
          S (dropLastPhase (q, gradient W q)) 1 1 * h 1 -
          col 1 (q 1) (gradient W q 1) * h 2 = 0) ∧
      (f (q, gradient W q) 2 - bottom (q 2) (gradient W q 2) * h 2 = 0) := by
  rw [hamiltonJacobi_iff_separation _ _ _ _ _ hdet]
  set M := stackelLiftMatrix S col bottom (q, gradient W q)
  have hall :
      (∀ i : Fin 3, f (q, gradient W q) i - ∑ j : Fin 3, M i j * h j = 0) ↔
        (f (q, gradient W q) 0 - ∑ j : Fin 3, M 0 j * h j = 0) ∧
        (f (q, gradient W q) 1 - ∑ j : Fin 3, M 1 j * h j = 0) ∧
        (f (q, gradient W q) 2 - ∑ j : Fin 3, M 2 j * h j = 0) :=
    ⟨fun H ↦ ⟨H 0, H 1, H 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hall]
  simp only [Fin.sum_univ_three]
  have h00 : M 0 0 = S (dropLastPhase (q, gradient W q)) 0 0 :=
    stackelLiftMatrix_castSucc_castSucc S col bottom (q, gradient W q) 0 0
  have h01 : M 0 1 = S (dropLastPhase (q, gradient W q)) 0 1 :=
    stackelLiftMatrix_castSucc_castSucc S col bottom (q, gradient W q) 0 1
  have h02 : M 0 2 = col 0 (q 0) (gradient W q 0) :=
    stackelLiftMatrix_castSucc_last S col bottom (q, gradient W q) 0
  have h10 : M 1 0 = S (dropLastPhase (q, gradient W q)) 1 0 :=
    stackelLiftMatrix_castSucc_castSucc S col bottom (q, gradient W q) 1 0
  have h11 : M 1 1 = S (dropLastPhase (q, gradient W q)) 1 1 :=
    stackelLiftMatrix_castSucc_castSucc S col bottom (q, gradient W q) 1 1
  have h12 : M 1 2 = col 1 (q 1) (gradient W q 1) :=
    stackelLiftMatrix_castSucc_last S col bottom (q, gradient W q) 1
  have h20 : M 2 0 = 0 := stackelLiftMatrix_last_castSucc S col bottom (q, gradient W q) 0
  have h21 : M 2 1 = 0 := stackelLiftMatrix_last_castSucc S col bottom (q, gradient W q) 1
  have h22 : M 2 2 = bottom (q 2) (gradient W q 2) :=
    stackelLiftMatrix_last_last S col bottom (q, gradient W q)
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  exact ⟨fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨e0, e1, e2⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

end Papers.arxiv_2509_19950
