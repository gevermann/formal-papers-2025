module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou,
"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions",
arXiv:2505.07183 (v1), https://arxiv.org/abs/2505.07183.
Original paper copyright (c) 2025 Xiaorong Zou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2505_07183.NonlinearTIBA

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear TIBA System, Rank Solvability Dichotomy, and Algorithm 4.2

Formalization of Section 4 ("TIBA for Second Order Linear ODE") of Xiaorong Zou,
*"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions"*
(`arXiv:2505.07183v1`), under standard Lean axioms.

## Main declarations

* **Linear TIBA matrix `Φ`, right-hand side `Ψ`, and augmented matrix `(Φ, Ψ)`**:
  `Papers.arxiv_2505_07183.linearTIBARHS`,
  `Papers.arxiv_2505_07183.linearTIBAMatrix`,
  `Papers.arxiv_2505_07183.linearTIBAAugmentedMatrix`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_linear_eq_sub`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_linear_eq_zero_iff`.
* **Theorem 4.1 & Remark 4.1 Rouché–Capelli trichotomy**:
  `Papers.arxiv_2505_07183.IsLinearTIBACollocSol`,
  `Papers.arxiv_2505_07183.rank_linearTIBAAugmentedMatrix_eq_iff`,
  `Papers.arxiv_2505_07183.isUnit_linearTIBAMatrix_of_rank_eq`,
  `Papers.arxiv_2505_07183.existsUnique_linearTIBA_sol_of_rank_eq`,
  `Papers.arxiv_2505_07183.not_exists_linearTIBA_sol_of_rank_lt`,
  `Papers.arxiv_2505_07183.infinite_linearTIBA_sol_of_rank_lt`,
  `Papers.arxiv_2505_07183.linearTIBA_boundary_of_sol`,
  `Papers.arxiv_2505_07183.linearTIBA_sol_of_trigAntideriv_bvp`.
* **Algorithm 4.2**:
  `Papers.arxiv_2505_07183.runLinearTIBA`,
  `Papers.arxiv_2505_07183.runLinearTIBA_spec`.

## Source correspondence

* `arXiv:2505.07183v1`, §4:
  * Lines 254–274: linear specialization
    `f(x, v, u) = p(x) u + q(x) v + r(x)` and windowed coefficient sampling `P, Q, R`.
  * `\label{eq:PhiVG}`, `\label{eq:phi_0}`–`\label{eq:phi_i_middle}`
    (lines 276–300): `(M + 1) × (M + 1)` linear system `Φ V = Ψ`.
  * Theorem 4.1 (`\label{theorem_uniquness}`, lines 303–305) & Remark 4.1 (lines 306–308):
    uniqueness when `rank(Φ) = M + 1`, inconsistency when `M + 1 > rank(Φ, Ψ) > rank(Φ)`,
    infinitely many solutions when `rank(Φ, Ψ) = rank(Φ) < M + 1`, and universal satisfaction of
    the two-point boundary conditions by `ṽ_M`.
  * Algorithm 4.2 (`\label{alg:linearODE}`, lines 310–316): direct linear solve and reconstruction.

## Formalization Notes

* **§4 Theorem 4.1 notation & continuous-vs-discrete scope (lines 301–305)**: In Theorem 4.1,
  `rank(Φ, g)` denotes the rank of the augmented matrix `[Φ | Ψ]` formed with the right-hand side
  `Ψ` of Eq.. For the discrete TIBA system `Φ V = Ψ` and its reconstructed
  trigonometric antiderivative functions `ṽ_M` (Algorithm 4.2), Rouché–Capelli yields exact
  equivalence: unique solution iff `rank(Φ) = M + 1`, no solution iff `rank(Φ, Ψ) > rank(Φ)`, and
  infinitely many solutions iff `rank(Φ, Ψ) = rank(Φ) < M + 1`. For general continuous BVP
  solutions `y` whose second derivative `y''` is not a sine polynomial of degree `< M`, `Φ V = Ψ`
  holds up to the trigonometric interpolation truncation residual of `y''`; when `y''` is a sine
  polynomial of degree `< M` on `[0, b]`, `Φ V = Ψ` holds identically.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2505_07183

/-! ### 1. Linear TIBA Matrix `Φ`, Right-Hand Side `Ψ`, and Reduction from Nonlinear TIBA -/

section LinearAssembly

/-- Right-hand side vector `Ψ ∈ ℝ^{M + 1}` (`\label{eq:psi}`, line 281 of `arXiv:2505.07183v1`)
defined by `Ψ_0 = α`, `Ψ_M = β`, and `Ψ(1 : M - 1) = -Θ_{M - 1} *ᵥ R` where
`R_j = r(x_{j + 1}) h(x_{j + 1})`. -/
noncomputable def linearTIBARHS (b : ℝ) (M : ℕ) (h r : ℝ → ℝ) (α β : ℝ) (k : Fin (M + 1)) : ℝ :=
  if hk0 : k.1 = 0 then
    α
  else if hk : k.1 < M then
    let R : Fin (M - 1) → ℝ := fun j ↦
      r (SineCollocation.halfGridNode b M (j.1 + 1)) *
        h (SineCollocation.halfGridNode b M (j.1 + 1));
    -(SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ R)
      ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
  else
    β

theorem linearTIBARHS_def (b : ℝ) (M : ℕ) (h r : ℝ → ℝ) (α β : ℝ) (k : Fin (M + 1)) :
    linearTIBARHS b M h r α β k =
      if hk0 : k.1 = 0 then
        α
      else if hk : k.1 < M then
        let R : Fin (M - 1) → ℝ := fun j ↦
          r (SineCollocation.halfGridNode b M (j.1 + 1)) *
            h (SineCollocation.halfGridNode b M (j.1 + 1));
        -(SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ R)
          ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
      else
        β := rfl

@[simp]
theorem linearTIBARHS_zero (b : ℝ) (M : ℕ) (h r : ℝ → ℝ) (α β : ℝ) :
    linearTIBARHS b M h r α β 0 = α := by
  rw [linearTIBARHS_def]
  simp only [Fin.val_zero, ↓reduceDIte]

@[simp]
theorem linearTIBARHS_interior (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (h r : ℝ → ℝ) (α β : ℝ)
    (i : Fin (M - 1)) :
    linearTIBARHS b M h r α β ⟨i.1 + 1, by omega⟩ =
      -(SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ
        fun j : Fin (M - 1) ↦
          r (SineCollocation.halfGridNode b M (j.1 + 1)) *
            h (SineCollocation.halfGridNode b M (j.1 + 1))) i := by
  have hi0 : i.1 + 1 ≠ 0 := by omega
  have hilt : i.1 + 1 < M := by omega
  rw [linearTIBARHS_def]
  simp only [hi0, ↓reduceDIte, hilt]
  congr 2

@[simp]
theorem linearTIBARHS_last (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (h r : ℝ → ℝ) (α β : ℝ) :
    linearTIBARHS b M h r α β (Fin.last M) = β := by
  have hM0 : M ≠ 0 := by omega
  have hMlt : ¬ M < M := Nat.lt_irrefl M
  rw [linearTIBARHS_def]
  simp only [Fin.val_last, hM0, ↓reduceDIte, hMlt]

/-- `(M + 1) × (M + 1)` linear TIBA coefficient matrix `Φ` defined by Equations,,,, and of
`arXiv:2505.07183v1`. -/
noncomputable def linearTIBAMatrix (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h p q : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  let A := SineCollocation.spectralFirstDerivMatrix b M
  let Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
  let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
  let j_idx : Fin (M - 1) → Fin (M + 1) := fun j ↦ Fin.succ (Fin.castLE (Nat.sub_le M 1) j)
  let P : Fin (M - 1) → ℝ := fun j ↦
    p (SineCollocation.halfGridNode b M (j.1 + 1)) *
      h (SineCollocation.halfGridNode b M (j.1 + 1))
  let Q : Fin (M - 1) → ℝ := fun j ↦
    q (SineCollocation.halfGridNode b M (j.1 + 1)) *
      h (SineCollocation.halfGridNode b M (j.1 + 1))
  Matrix.of fun i k ↦
    if hi0 : i.1 = 0 then
      D 0 1 * A idx_s k + D 0 3 * A idx_e k +
        (if k = idx_s then D 0 0 else 0) + (if k = idx_e then D 0 2 else 0)
    else if hi : i.1 < M then
      let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
      if hk0 : k.1 = 0 then
        -(((M : ℝ) - (i.1 : ℝ)) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
          ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) 0
      else if hk : k.1 < M then
        let k' : Fin (M - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
        (if i = k then Real.pi ^ 2 / b ^ 2 else 0) +
          Θ i' k' * Q k' +
          ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) k
      else
        -((i.1 : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
          ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) (Fin.last M)
    else
      D 1 1 * A idx_s k + D 1 3 * A idx_e k +
        (if k = idx_s then D 1 0 else 0) + (if k = idx_e then D 1 2 else 0)

theorem linearTIBAMatrix_def (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h p q : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) :
    linearTIBAMatrix b M m n hm hmn h p q D =
      let A := SineCollocation.spectralFirstDerivMatrix b M
      let Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
      let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
      let j_idx : Fin (M - 1) → Fin (M + 1) := fun j ↦ Fin.succ (Fin.castLE (Nat.sub_le M 1) j)
      let P : Fin (M - 1) → ℝ := fun j ↦
        p (SineCollocation.halfGridNode b M (j.1 + 1)) *
          h (SineCollocation.halfGridNode b M (j.1 + 1))
      let Q : Fin (M - 1) → ℝ := fun j ↦
        q (SineCollocation.halfGridNode b M (j.1 + 1)) *
          h (SineCollocation.halfGridNode b M (j.1 + 1))
      Matrix.of fun i k ↦
        if hi0 : i.1 = 0 then
          D 0 1 * A idx_s k + D 0 3 * A idx_e k +
            (if k = idx_s then D 0 0 else 0) + (if k = idx_e then D 0 2 else 0)
        else if hi : i.1 < M then
          let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
          if hk0 : k.1 = 0 then
            -(((M : ℝ) - (i.1 : ℝ)) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
              ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) 0
          else if hk : k.1 < M then
            let k' : Fin (M - 1) := ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
            (if i = k then Real.pi ^ 2 / b ^ 2 else 0) +
              Θ i' k' * Q k' +
              ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) k
          else
            -((i.1 : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
              ∑ j : Fin (M - 1), Θ i' j * P j * A (j_idx j) (Fin.last M)
        else
          D 1 1 * A idx_s k + D 1 3 * A idx_e k +
            (if k = idx_s then D 1 0 else 0) + (if k = idx_e then D 1 2 else 0) := rfl

private lemma sum_fin_succ_split {M : ℕ} (hM : 1 ≤ M) (g : Fin (M + 1) → ℝ) :
    (∑ k : Fin (M + 1), g k) =
      g 0 + (∑ r : Fin (M - 1), g ⟨r.1 + 1, by omega⟩) + g (Fin.last M) := by
  have h0last : (0 : Fin (M + 1)) ≠ Fin.last M := fun h ↦ by
    have : (0 : ℕ) = M := congrArg Fin.val h; omega
  have hpart : ∀ k : Fin (M + 1),
      g k = (if k = 0 then g 0 else 0) +
        (if 0 < k.1 ∧ k.1 < M then g k else 0) +
        (if k = Fin.last M then g (Fin.last M) else 0) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0; simp [h0last]
    · by_cases hkM : k = Fin.last M
      · subst hkM; simp [h0last.symm]
      · have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have h2 : k.1 ≠ M := fun h ↦ hkM (Fin.ext h)
        have hmid : 0 < k.1 ∧ k.1 < M := by omega
        simp [hk0, hkM, hmid]
  calc ∑ k : Fin (M + 1), g k
      = ∑ k : Fin (M + 1),
          ((if k = 0 then g 0 else 0) +
            (if 0 < k.1 ∧ k.1 < M then g k else 0) +
            (if k = Fin.last M then g (Fin.last M) else 0)) :=
          Finset.sum_congr rfl fun k _ ↦ hpart k
    _ = g 0 + (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ 0 < k.1 ∧ k.1 < M), g k) +
          g (Fin.last M) := by
          simp [Finset.sum_add_distrib, Finset.sum_filter]
    _ = g 0 + (∑ r : Fin (M - 1), g ⟨r.1 + 1, by omega⟩) + g (Fin.last M) := by
          congr 2
          refine (Finset.sum_bij (fun (r : Fin (M - 1)) _ ↦ (⟨r.1 + 1, by omega⟩ : Fin (M + 1)))
            (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun k hk ↦ by
              have hk' := (Finset.mem_filter.mp hk).2
              exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun _ _ ↦ rfl)).symm

/-- **Exact algebraic reduction**:
for `1 ≤ M` and linear forcing `f(x, v, u) = p(x) u + q(x) v + r(x)`, the nonlinear TIBA
residual `H(V)` and `Φ *ᵥ V - Ψ` agree on the two boundary rows `i = 0, M` and are negatives of
each other on the interior rows `0 < i < M` (matching the sign conventions of and–). -/
theorem nonlinearTIBAResidual_linear_eq_sub (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (m n : ℕ) (hm : m ≤ M)
    (hmn : m + n ≤ M) (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    nonlinearTIBAResidual b M m n hm hmn h (fun x v u ↦ p x * u + q x * v + r x) D α β V i =
      (if i.1 = 0 ∨ i.1 = M then (1 : ℝ) else -1) *
        (linearTIBAMatrix b M m n hm hmn h p q D *ᵥ V - linearTIBARHS b M h r α β) i := by
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    simp only [Fin.val_zero, true_or, ↓reduceIte, one_mul, Pi.sub_apply, nonlinearTIBAResidual_zero,
      linearTIBARHS_zero, linearTIBAMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ↓reduceDIte, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ]
    ring
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hiM | hilt
    · have hi : i = Fin.last M := Fin.ext hiM
      subst hi
      have hM0 : M ≠ 0 := by omega
      have hMlt : ¬ M < M := Nat.lt_irrefl M
      simp only [Fin.val_last, or_true, ↓reduceIte, one_mul, Pi.sub_apply,
        nonlinearTIBAResidual_last b hM, linearTIBARHS_last b hM, linearTIBAMatrix_def,
        Matrix.mulVec, dotProduct, Matrix.of_apply, hM0, ↓reduceDIte, hMlt, add_mul, ite_mul,
        zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      ring
    · have hnot : ¬ (i.1 = 0 ∨ i.1 = M) := by omega
      simp only [hnot, ↓reduceIte]
      let i' : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨i'.1 + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
      have hi0' : i'.1 + 1 ≠ 0 := by omega
      have hilt' : i'.1 + 1 < M := by omega
      have hi'_cancel : (⟨i'.1 + 1 - 1, by omega⟩ : Fin (M - 1)) = i' :=
        Fin.ext (Nat.add_sub_cancel i'.1 1)
      have hcast_succ : ∀ x : Fin (M - 1),
          (Fin.castLE (Nat.sub_le M 1) x).succ = (⟨x.1 + 1, by omega⟩ : Fin (M + 1)) :=
        fun _ ↦ Fin.ext rfl
      rw [hi_eq, Pi.sub_apply, nonlinearTIBAResidual_interior b hM, linearTIBARHS_interior b hM]
      set A := SineCollocation.spectralFirstDerivMatrix b M
      set Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
      have hrow : (linearTIBAMatrix b M m n hm hmn h p q D *ᵥ V) ⟨i'.1 + 1, by omega⟩ =
          ∑ k : Fin (M + 1), linearTIBAMatrix b M m n hm hmn h p q D ⟨i'.1 + 1, by omega⟩ k * V k :=
        rfl
      rw [hrow, sum_fin_succ_split hM]
      have h0_entry : linearTIBAMatrix b M m n hm hmn h p q D ⟨i'.1 + 1, by omega⟩ 0 =
          -(((M : ℝ) - ((i'.1 + 1 : ℕ) : ℝ)) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) +
            ∑ j : Fin (M - 1),
              Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                h (SineCollocation.halfGridNode b M (j.1 + 1))) *
              A ⟨j.1 + 1, by omega⟩ 0 := by
        rw [linearTIBAMatrix_def, Matrix.of_apply]
        simp only [hi0', ↓reduceDIte, hilt', Fin.val_zero, hi'_cancel, hcast_succ, A, Θ]
      have hM_entry : linearTIBAMatrix b M m n hm hmn h p q D ⟨i'.1 + 1, by omega⟩ (Fin.last M) =
          -(((i'.1 + 1 : ℕ) : ℝ) * Real.pi ^ 2 / (b ^ 2 * (M : ℝ))) +
            ∑ j : Fin (M - 1),
              Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                h (SineCollocation.halfGridNode b M (j.1 + 1))) *
              A ⟨j.1 + 1, by omega⟩ (Fin.last M) := by
        have hM0 : M ≠ 0 := by omega
        have hMlt : ¬ M < M := Nat.lt_irrefl M
        rw [linearTIBAMatrix_def, Matrix.of_apply]
        simp only [hi0', ↓reduceDIte, hilt', Fin.val_last, hM0, hMlt, hi'_cancel, hcast_succ, A, Θ]
      have hmid_entry : ∀ s : Fin (M - 1),
          linearTIBAMatrix b M m n hm hmn h p q D ⟨i'.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ =
            (if i' = s then Real.pi ^ 2 / b ^ 2 else 0) +
              Θ i' s * (q (SineCollocation.halfGridNode b M (s.1 + 1)) *
                h (SineCollocation.halfGridNode b M (s.1 + 1))) +
              ∑ j : Fin (M - 1),
                Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))) *
                A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ := fun s ↦ by
        have hs0 : s.1 + 1 ≠ 0 := by omega
        have hslt : s.1 + 1 < M := by omega
        have hidx_eq : ((⟨i'.1 + 1, by omega⟩ : Fin (M + 1)) = ⟨s.1 + 1, by omega⟩) ↔ i' = s :=
          ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
            fun h ↦ h ▸ rfl⟩
        have hs'_cancel : (⟨s.1 + 1 - 1, by omega⟩ : Fin (M - 1)) = s :=
          Fin.ext (Nat.add_sub_cancel s.1 1)
        have hs_val : s.1 + 1 - 1 + 1 = s.1 + 1 := by omega
        rw [linearTIBAMatrix_def, Matrix.of_apply]
        simp only [hi0', ↓reduceDIte, hilt', hs0, hslt, hidx_eq, hi'_cancel, hs'_cancel, hs_val,
          hcast_succ, A, Θ]
      rw [h0_entry, hM_entry]
      simp_rw [hmid_entry]
      have hU_split : ∀ j : Fin (M - 1),
          (A *ᵥ V) ⟨j.1 + 1, by omega⟩ =
            A ⟨j.1 + 1, by omega⟩ 0 * V 0 +
              (∑ s : Fin (M - 1), A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ *
                V ⟨s.1 + 1, by omega⟩) +
              A ⟨j.1 + 1, by omega⟩ (Fin.last M) * V (Fin.last M) := fun j ↦
        sum_fin_succ_split hM _
      simp_rw [hU_split]
      simp only [Matrix.mulVec, dotProduct, cutoffRHS_apply]
      have hswap_P :
          (∑ s : Fin (M - 1), ∑ j : Fin (M - 1),
            Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) *
            A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ * V ⟨s.1 + 1, by omega⟩) =
          ∑ j : Fin (M - 1),
            Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) *
            (∑ s : Fin (M - 1), A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ *
              V ⟨s.1 + 1, by omega⟩) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul, sub_neg_eq_add]
      rw [hswap_P]
      have h_lhs_sum :
          (∑ x : Fin (M - 1),
            Θ i' x * (p (SineCollocation.halfGridNode b M (x.1 + 1)) *
              (A ⟨x.1 + 1, by omega⟩ 0 * V 0 +
                (∑ s : Fin (M - 1), A ⟨x.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ *
                  V ⟨s.1 + 1, by omega⟩) +
                A ⟨x.1 + 1, by omega⟩ (Fin.last M) * V (Fin.last M)) *
              h (SineCollocation.halfGridNode b M (x.1 + 1)) +
              q (SineCollocation.halfGridNode b M (x.1 + 1)) * V ⟨x.1 + 1, by omega⟩ *
              h (SineCollocation.halfGridNode b M (x.1 + 1)) +
              r (SineCollocation.halfGridNode b M (x.1 + 1)) *
              h (SineCollocation.halfGridNode b M (x.1 + 1)))) =
          (∑ j : Fin (M - 1),
            Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) *
            A ⟨j.1 + 1, by omega⟩ 0 * V 0) +
          (∑ j : Fin (M - 1),
            Θ i' j * (q (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) * V ⟨j.1 + 1, by omega⟩) +
          (∑ j : Fin (M - 1),
            Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) *
            (∑ s : Fin (M - 1), A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ *
              V ⟨s.1 + 1, by omega⟩)) +
          (∑ j : Fin (M - 1),
            Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1))) *
            A ⟨j.1 + 1, by omega⟩ (Fin.last M) * V (Fin.last M)) +
          (∑ j : Fin (M - 1),
            Θ i' j * (r (SineCollocation.halfGridNode b M (j.1 + 1)) *
              h (SineCollocation.halfGridNode b M (j.1 + 1)))) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc
        _ = V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) * ((M : ℝ) - ((i'.1 + 1 : ℕ) : ℝ)) +
              V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) * ((i'.1 + 1 : ℕ) : ℝ) -
              Real.pi ^ 2 / b ^ 2 * V ⟨i'.1 + 1, by omega⟩ -
              ((∑ j : Fin (M - 1),
                Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))) *
                A ⟨j.1 + 1, by omega⟩ 0 * V 0) +
              (∑ j : Fin (M - 1),
                Θ i' j * (q (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))) * V ⟨j.1 + 1, by omega⟩) +
              (∑ j : Fin (M - 1),
                Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))) *
                (∑ s : Fin (M - 1), A ⟨j.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ *
                  V ⟨s.1 + 1, by omega⟩)) +
              (∑ j : Fin (M - 1),
                Θ i' j * (p (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))) *
                A ⟨j.1 + 1, by omega⟩ (Fin.last M) * V (Fin.last M)) +
              (∑ j : Fin (M - 1),
                Θ i' j * (r (SineCollocation.halfGridNode b M (j.1 + 1)) *
                  h (SineCollocation.halfGridNode b M (j.1 + 1))))) :=
              congrArg (fun S ↦
                V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) * ((M : ℝ) - ((i'.1 + 1 : ℕ) : ℝ)) +
                  V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) * ((i'.1 + 1 : ℕ) : ℝ) -
                  Real.pi ^ 2 / b ^ 2 * V ⟨i'.1 + 1, by omega⟩ - S) h_lhs_sum
        _ = _ := by ring

/-- Equivalence between `nonlinearTIBAResidual ... V = 0` and the matrix equation
`linearTIBAMatrix ... *ᵥ V = linearTIBARHS ...`. -/
theorem nonlinearTIBAResidual_linear_eq_zero_iff (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (m n : ℕ)
    (hm : m ≤ M) (hmn : m + n ≤ M) (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (V : Fin (M + 1) → ℝ) :
    nonlinearTIBAResidual b M m n hm hmn h (fun x v u ↦ p x * u + q x * v + r x) D α β V = 0 ↔
      linearTIBAMatrix b M m n hm hmn h p q D *ᵥ V = linearTIBARHS b M h r α β := by
  simp only [funext_iff, Pi.zero_apply, nonlinearTIBAResidual_linear_eq_sub b hM, mul_eq_zero,
    Pi.sub_apply, sub_eq_zero]
  refine forall_congr' fun i ↦ ?_
  have hsgn : (if i = 0 ∨ i.1 = M then (1 : ℝ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  simp [hsgn]

end LinearAssembly

/-! ### 2. Theorem 4.1 Rank Solvability Dichotomy, Remark 4.1, and Algorithm 4.2 -/

section RankTrichotomy

/-- Discrete collocation solution predicate for a function `v : ℝ → ℝ` solving the two-point linear
boundary conditions at `s = halfGridNode b M m`, `e = halfGridNode b M (m + n)` and the interior
linear ODE collocation equations `v''(x_i) = (p(x_i) v'(x_i) + q(x_i) v(x_i) + r(x_i)) h(x_i)`
for all `i : Fin (M - 1)`. -/
def IsLinearTIBACollocSol (b : ℝ) (M m n : ℕ) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (v : ℝ → ℝ) : Prop :=
  D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
    (SineCollocation.halfGridNode b M (m + n)) v = ![α, β] ∧
  ∀ i : Fin (M - 1),
    deriv (deriv v) (SineCollocation.halfGridNode b M (i.1 + 1)) =
      cutoffRHS h (fun x y u ↦ p x * u + q x * y + r x)
        (SineCollocation.halfGridNode b M (i.1 + 1))
        (v (SineCollocation.halfGridNode b M (i.1 + 1)))
        (deriv v (SineCollocation.halfGridNode b M (i.1 + 1)))

theorem isLinearTIBACollocSol_def (b : ℝ) (M m n : ℕ) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (v : ℝ → ℝ) :
    IsLinearTIBACollocSol b M m n h p q r D α β v =
      (D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
        (SineCollocation.halfGridNode b M (m + n)) v = ![α, β] ∧
      ∀ i : Fin (M - 1),
        deriv (deriv v) (SineCollocation.halfGridNode b M (i.1 + 1)) =
          cutoffRHS h (fun x y u ↦ p x * u + q x * y + r x)
            (SineCollocation.halfGridNode b M (i.1 + 1))
            (v (SineCollocation.halfGridNode b M (i.1 + 1)))
            (deriv v (SineCollocation.halfGridNode b M (i.1 + 1)))) := rfl

@[simp, grind =]
theorem isLinearTIBACollocSol_iff {b : ℝ} {M m n : ℕ} {h p q r : ℝ → ℝ}
    {D : Matrix (Fin 2) (Fin 4) ℝ} {α β : ℝ} {v : ℝ → ℝ} :
    IsLinearTIBACollocSol b M m n h p q r D α β v ↔
      D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
        (SineCollocation.halfGridNode b M (m + n)) v = ![α, β] ∧
      ∀ i : Fin (M - 1),
        deriv (deriv v) (SineCollocation.halfGridNode b M (i.1 + 1)) =
          cutoffRHS h (fun x y u ↦ p x * u + q x * y + r x)
            (SineCollocation.halfGridNode b M (i.1 + 1))
            (v (SineCollocation.halfGridNode b M (i.1 + 1)))
            (deriv v (SineCollocation.halfGridNode b M (i.1 + 1))) := Iff.rfl

/-- Augmented `(M + 1) × (M + 2)` matrix `[Φ | Ψ]` appending `Ψ` as the final column
(`(Φ, g)` in Theorem 4.1, line 304 of `arXiv:2505.07183v1`). -/
def linearTIBAAugmentedMatrix {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (Ψ : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Ψ i) (fun k ↦ Φ i k) j

theorem linearTIBAAugmentedMatrix_def {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (Ψ : Fin m → ℝ) :
    linearTIBAAugmentedMatrix Φ Ψ =
      Matrix.of fun i j ↦ Fin.lastCases (Ψ i) (fun k ↦ Φ i k) j := rfl

@[simp]
theorem linearTIBAAugmentedMatrix_castSucc {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Fin m → ℝ) (i : Fin m) (k : Fin n) :
    linearTIBAAugmentedMatrix Φ Ψ i k.castSucc = Φ i k := by
  simp [linearTIBAAugmentedMatrix_def]

@[simp]
theorem linearTIBAAugmentedMatrix_last {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Fin m → ℝ) (i : Fin m) :
    linearTIBAAugmentedMatrix Φ Ψ i (Fin.last n) = Ψ i := by
  simp [linearTIBAAugmentedMatrix_def]

private lemma range_linearTIBAAugmentedMatrix_eq {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Fin m → ℝ) :
    LinearMap.range (linearTIBAAugmentedMatrix Φ Ψ).mulVecLin =
      LinearMap.range Φ.mulVecLin ⊔ Submodule.span ℝ {Ψ} := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.span_range_eq_iSup,
    Submodule.span_range_eq_iSup]
  have hcol_last : (linearTIBAAugmentedMatrix Φ Ψ).col (Fin.last n) = Ψ :=
    funext (linearTIBAAugmentedMatrix_last Φ Ψ)
  have hcol_cast : ∀ k : Fin n,
      (linearTIBAAugmentedMatrix Φ Ψ).col k.castSucc = Φ.col k :=
    fun k ↦ funext fun i ↦ linearTIBAAugmentedMatrix_castSucc Φ Ψ i k
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ Fin.lastCases ?_ ?_ j
    · rw [hcol_last]
      exact le_sup_right
    · intro k
      rw [hcol_cast k]
      exact le_trans (le_iSup (fun r : Fin n ↦ Submodule.span ℝ {Φ.col r}) k) le_sup_left
  · refine sup_le (iSup_le fun k ↦ ?_) ?_
    · calc Submodule.span ℝ {Φ.col k}
          = Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col k.castSucc} := by
              rw [hcol_cast k]
        _ ≤ ⨆ j : Fin (n + 1),
              Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col j} :=
            le_iSup (fun j : Fin (n + 1) ↦
              Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col j}) k.castSucc
    · calc Submodule.span ℝ {Ψ}
          = Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col (Fin.last n)} := by
              rw [hcol_last]
        _ ≤ ⨆ j : Fin (n + 1),
              Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col j} :=
            le_iSup (fun j : Fin (n + 1) ↦
              Submodule.span ℝ {(linearTIBAAugmentedMatrix Φ Ψ).col j}) (Fin.last n)

/-- **Rouché–Capelli consistency criterion**: `(Φ | Ψ).rank = Φ.rank` if and only if `Ψ` lies in
the column space `LinearMap.range Φ.mulVecLin` (equivalently `∃ V, Φ *ᵥ V = Ψ`). -/
theorem rank_linearTIBAAugmentedMatrix_eq_iff {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Fin m → ℝ) :
    (linearTIBAAugmentedMatrix Φ Ψ).rank = Φ.rank ↔ Ψ ∈ LinearMap.range Φ.mulVecLin := by
  rw [Matrix.rank, Matrix.rank, range_linearTIBAAugmentedMatrix_eq]
  refine ⟨fun h ↦ ?_, fun hΨ ↦ by
    rw [sup_of_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hΨ))]⟩
  have hle : LinearMap.range Φ.mulVecLin ≤
      LinearMap.range Φ.mulVecLin ⊔ Submodule.span ℝ {Ψ} := le_sup_left
  have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
  have hmem : Ψ ∈ LinearMap.range Φ.mulVecLin ⊔ Submodule.span ℝ {Ψ} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self Ψ)
  rwa [← heq] at hmem

/-- `Φ.rank ≤ (linearTIBAAugmentedMatrix Φ Ψ).rank` always holds. -/
theorem rank_le_rank_linearTIBAAugmentedMatrix {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Fin m → ℝ) :
    Φ.rank ≤ (linearTIBAAugmentedMatrix Φ Ψ).rank := by
  rw [Matrix.rank, Matrix.rank, range_linearTIBAAugmentedMatrix_eq]
  exact Submodule.finrank_mono le_sup_left

/-- A square matrix `Φ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ` of full rank `M + 1` is invertible
(`IsUnit Φ`). -/
theorem isUnit_linearTIBAMatrix_of_rank_eq {M : ℕ}
    {Φ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ} (hrank : Φ.rank = M + 1) :
    IsUnit Φ := by
  have hsurj : Function.Surjective Φ.mulVecLin :=
    Φ.mulVec_surjective_iff_rank_eq_card.mpr (hrank.trans (Fintype.card_fin (M + 1)).symm)
  have hinj : Function.Injective Φ.mulVecLin :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

/-- **Theorem 4.1, Part 1 (Uniqueness when `rank(Φ) = M + 1`)**:
when `Φ.rank = M + 1`, the linear TIBA system `Φ *ᵥ V = Ψ` has a unique solution `V = Φ⁻¹ *ᵥ Ψ`,
and consequently there exists a unique trigonometric antiderivative collocation solution
`ṽ_M = tibaReconstruct b M (Φ⁻¹ *ᵥ Ψ)` satisfying both the boundary conditions at `s, e` and
the interior linear ODE collocation equations. -/
theorem existsUnique_linearTIBA_sol_of_rank_eq {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (hrank : (linearTIBAMatrix b M m n hm hmn h p q D).rank = M + 1) :
    let Φ := linearTIBAMatrix b M m n hm hmn h p q D
    let Ψ := linearTIBARHS b M h r α β
    (∃! V : Fin (M + 1) → ℝ, Φ *ᵥ V = Ψ) ∧
    (∃! param : ℝ × ℝ × (Fin (M - 1) → ℝ),
      IsLinearTIBACollocSol b M m n h p q r D α β
        (SineCollocation.trigAntiderivVal b M param.1 param.2.1 param.2.2)) := by
  intro Φ Ψ
  have hunit : IsUnit Φ := isUnit_linearTIBAMatrix_of_rank_eq hrank
  have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hunit
  let V₀ : Fin (M + 1) → ℝ := Φ⁻¹ *ᵥ Ψ
  have hV₀ : Φ *ᵥ V₀ = Ψ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hV_uniq : ∀ V : Fin (M + 1) → ℝ, Φ *ᵥ V = Ψ → V = V₀ := fun V hV ↦ by
    calc V = (Φ⁻¹ * Φ) *ᵥ V := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = Φ⁻¹ *ᵥ (Φ *ᵥ V) := by rw [Matrix.mulVec_mulVec]
      _ = V₀ := by rw [hV]
  refine ⟨⟨V₀, hV₀, hV_uniq⟩, ?_⟩
  let param₀ : ℝ × ℝ × (Fin (M - 1) → ℝ) :=
    ⟨SineCollocation.recoverSlope b M V₀, V₀ 0, SineCollocation.recoverSineCoeff b M V₀⟩
  have hres₀ : nonlinearTIBAResidual b M m n hm hmn h
      (fun x v u ↦ p x * u + q x * v + r x) D α β V₀ = 0 :=
    (nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β V₀).mpr hV₀
  refine ⟨param₀,
    isLinearTIBACollocSol_iff.mpr
      ((nonlinearTIBAResidual_eq_zero_iff hb hM hm hmn hn h
        (fun x v u ↦ p x * u + q x * v + r x) D α β V₀).mp hres₀), ?_⟩
  rintro ⟨a₀, a₁, B⟩ hcol
  obtain ⟨hbc, hode⟩ := isLinearTIBACollocSol_iff.mp hcol
  have hsol_v := nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol hb hM hm hmn hn h
    (fun x v u ↦ p x * u + q x * v + r x) D α β a₀ a₁ B hbc hode
  let V' : Fin (M + 1) → ℝ := fun k ↦
    SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1)
  have hV'_eq : V' = V₀ := hV_uniq V'
    ((nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β V').mp hsol_v.1)
  obtain ⟨_, _, hp_uniq⟩ := SineCollocation.existsUnique_trigAntiderivVal_halfGridNode hb.ne' hM V₀
  have hp1 : ∀ k : Fin (M + 1),
      SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1) = V₀ k :=
    fun k ↦ congr_fun hV'_eq k
  have hp2 : ∀ k : Fin (M + 1),
      SineCollocation.trigAntiderivVal b M param₀.1 param₀.2.1 param₀.2.2
        (SineCollocation.halfGridNode b M k.1) = V₀ k :=
    SineCollocation.trigAntiderivVal_recover_eq hb.ne' hM V₀
  exact (hp_uniq ⟨a₀, a₁, B⟩ hp1).trans (hp_uniq param₀ hp2).symm

/-- **Theorem 4.1, Part 2 (Inconsistency when
`rank(Φ, Ψ) > rank(Φ)`, in particular `M + 1 > rank(Φ, Ψ) > rank(Φ)`)**:
there is no solution `V` to `Φ *ᵥ V = Ψ`, and consequently no trigonometric antiderivative
collocation solution `ṽ_M` satisfying the boundary conditions at `s, e` and the interior linear
ODE collocation equations. -/
theorem not_exists_linearTIBA_sol_of_rank_lt {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (hrank : (linearTIBAMatrix b M m n hm hmn h p q D).rank <
      (linearTIBAAugmentedMatrix (linearTIBAMatrix b M m n hm hmn h p q D)
        (linearTIBARHS b M h r α β)).rank) :
    let Φ := linearTIBAMatrix b M m n hm hmn h p q D
    let Ψ := linearTIBARHS b M h r α β
    (¬ ∃ V : Fin (M + 1) → ℝ, Φ *ᵥ V = Ψ) ∧
    (¬ ∃ (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ),
      IsLinearTIBACollocSol b M m n h p q r D α β
        (SineCollocation.trigAntiderivVal b M a₀ a₁ B)) := by
  intro Φ Ψ
  have hnoV : ¬ ∃ V : Fin (M + 1) → ℝ, Φ *ᵥ V = Ψ := fun ⟨V, hV⟩ ↦ by
    have heq : (linearTIBAAugmentedMatrix Φ Ψ).rank = Φ.rank :=
      (rank_linearTIBAAugmentedMatrix_eq_iff Φ Ψ).mpr ⟨V, hV⟩
    change Φ.rank < (linearTIBAAugmentedMatrix Φ Ψ).rank at hrank
    omega
  refine ⟨hnoV, ?_⟩
  rintro ⟨a₀, a₁, B, hcol⟩
  obtain ⟨hbc, hode⟩ := isLinearTIBACollocSol_iff.mp hcol
  have hsol := nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol hb hM hm hmn hn h
    (fun x v u ↦ p x * u + q x * v + r x) D α β a₀ a₁ B hbc hode
  exact hnoV
    ⟨_, (nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β _).mp hsol.1⟩

/-- **Remark 4.1 (Infinitely many solutions when `rank(Φ, Ψ) = rank(Φ) < M + 1`)**:
when the augmented matrix has the same rank as `Φ` and `Φ.rank < M + 1`, the solution set of
`Φ *ᵥ V = Ψ` is infinite, and infinitely many distinct trigonometric antiderivative functions
`ṽ_M` satisfy both the boundary conditions and the interior ODE collocation equations. -/
theorem infinite_linearTIBA_sol_of_rank_lt {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (hcons : (linearTIBAAugmentedMatrix (linearTIBAMatrix b M m n hm hmn h p q D)
      (linearTIBARHS b M h r α β)).rank = (linearTIBAMatrix b M m n hm hmn h p q D).rank)
    (hrank : (linearTIBAMatrix b M m n hm hmn h p q D).rank < M + 1) :
    let Φ := linearTIBAMatrix b M m n hm hmn h p q D
    let Ψ := linearTIBARHS b M h r α β
    {V : Fin (M + 1) → ℝ | Φ *ᵥ V = Ψ}.Infinite ∧
    {v : ℝ → ℝ | ∃ (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ),
      v = SineCollocation.trigAntiderivVal b M a₀ a₁ B ∧
      IsLinearTIBACollocSol b M m n h p q r D α β v}.Infinite := by
  intro Φ Ψ
  obtain ⟨V₀, hV₀_mem⟩ := (rank_linearTIBAAugmentedMatrix_eq_iff Φ Ψ).mp hcons
  have hV₀ : Φ *ᵥ V₀ = Ψ := hV₀_mem
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change Φ.rank < M + 1 at hrank
    rw [Matrix.rank] at hrank
    omega
  have hker_ne : LinearMap.ker Φ.mulVecLin ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos
    omega
  obtain ⟨W, hW_mem, hW_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hΦW : Φ *ᵥ W = 0 := LinearMap.mem_ker.mp hW_mem
  have hinj_V : Function.Injective (fun t : ℝ ↦ V₀ + t • W) := fun t₁ t₂ h ↦ by
    have hdiff : (t₁ - t₂) • W = 0 := by
      have : (V₀ + t₁ • W) - (V₀ + t₂ • W) = 0 := sub_eq_zero.mpr h
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hW_ne)
  have hinf_V : {V : Fin (M + 1) → ℝ | Φ *ᵥ V = Ψ}.Infinite := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj_V)
    rintro _ ⟨t, rfl⟩
    change Φ *ᵥ (V₀ + t • W) = Ψ
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hV₀, hΦW, smul_zero, add_zero]
  have hinj_v : Function.Injective (fun t : ℝ ↦ tibaReconstruct b M (V₀ + t • W)) :=
    fun t₁ t₂ h ↦ hinj_V <| funext fun k ↦ by
      have hk := congr_fun h (SineCollocation.halfGridNode b M k.1)
      dsimp only at hk
      rwa [tibaReconstruct_halfGridNode hb.ne' hM,
        tibaReconstruct_halfGridNode hb.ne' hM] at hk
  refine ⟨hinf_V, Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj_v)⟩
  rintro _ ⟨t, rfl⟩
  have hVt : Φ *ᵥ (V₀ + t • W) = Ψ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hV₀, hΦW, smul_zero, add_zero]
  have hres := (nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β _).mpr hVt
  have hcol := isLinearTIBACollocSol_iff.mpr
    ((nonlinearTIBAResidual_eq_zero_iff hb hM hm hmn hn h
      (fun x v u ↦ p x * u + q x * v + r x) D α β _).mp hres)
  exact ⟨SineCollocation.recoverSlope b M (V₀ + t • W), (V₀ + t • W) 0,
    SineCollocation.recoverSineCoeff b M (V₀ + t • W), rfl, hcol⟩

/-- **Remark 4.1 (Universal boundary condition satisfaction)**: for every solution `V` of
`Φ *ᵥ V = Ψ`, regardless of the rank of `Φ`, `tibaReconstruct b M V` satisfies the exact two-point
linear boundary conditions at `s = halfGridNode b M m` and `e = halfGridNode b M (m + n)`. -/
theorem linearTIBA_boundary_of_sol {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M) (hm : m ≤ M)
    (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) {V : Fin (M + 1) → ℝ}
    (hV : linearTIBAMatrix b M m n hm hmn h p q D *ᵥ V = linearTIBARHS b M h r α β) :
    D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
      (SineCollocation.halfGridNode b M (m + n)) (tibaReconstruct b M V) = ![α, β] :=
  ((nonlinearTIBAResidual_eq_zero_iff hb hM hm hmn hn h
    (fun x v u ↦ p x * u + q x * v + r x) D α β V).mp
      ((nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β V).mpr hV)).1

/-- **Continuous-to-discrete linear BVP bridge (line 301)**: if `v = trigAntiderivVal b M a₀ a₁ B`
solves the cut-off linear ODE BVP on `[0, b]` (with boundary conditions at `s = halfGridNode b M m`,
`e = halfGridNode b M (m + n)`), then its nodal sample vector `V k = v (halfGridNode b M k.1)`
satisfies `Φ *ᵥ V = Ψ` and `tibaReconstruct b M V = v`. -/
theorem linearTIBA_sol_of_trigAntideriv_bvp {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ)
    (hcol : IsLinearTIBACollocSol b M m n h p q r D α β
      (SineCollocation.trigAntiderivVal b M a₀ a₁ B)) :
    let V : Fin (M + 1) → ℝ := fun k ↦
      SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1)
    linearTIBAMatrix b M m n hm hmn h p q D *ᵥ V = linearTIBARHS b M h r α β ∧
      tibaReconstruct b M V = SineCollocation.trigAntiderivVal b M a₀ a₁ B := by
  intro V
  obtain ⟨hbc, hode⟩ := isLinearTIBACollocSol_iff.mp hcol
  have hsol := nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol hb hM hm hmn hn h
    (fun x v u ↦ p x * u + q x * v + r x) D α β a₀ a₁ B hbc hode
  exact
    ⟨(nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β V).mp hsol.1, hsol.2⟩

/-- **Algorithm 4.2**: Direct TIBA linear ODE solver computing
`V = Φ⁻¹ *ᵥ Ψ` and reconstructing `ṽ_M = tibaReconstruct b M V`. -/
noncomputable def runLinearTIBA (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) : ℝ → ℝ :=
  tibaReconstruct b M
    ((linearTIBAMatrix b M m n hm hmn h p q D)⁻¹ *ᵥ linearTIBARHS b M h r α β)

theorem runLinearTIBA_def (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) :
    runLinearTIBA b M m n hm hmn h p q r D α β =
      tibaReconstruct b M
        ((linearTIBAMatrix b M m n hm hmn h p q D)⁻¹ *ᵥ linearTIBARHS b M h r α β) := rfl

@[simp, grind =]
theorem runLinearTIBA_apply (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β x : ℝ) :
    runLinearTIBA b M m n hm hmn h p q r D α β x =
      tibaReconstruct b M
        ((linearTIBAMatrix b M m n hm hmn h p q D)⁻¹ *ᵥ linearTIBARHS b M h r α β) x := rfl

/-- **Algorithm 4.2 Correctness**: whenever `0 < b`, `1 ≤ M`, `m + n ≤ M`, `0 < n`, and
`rank(Φ) = M + 1`, `runLinearTIBA` produces the unique trigonometric antiderivative function
`ṽ_M` satisfying the two-point boundary conditions at `s = x_m, e = x_{m + n}` and the interior
linear ODE collocation equations at all `0 < i < M`. -/
theorem runLinearTIBA_spec {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M) (hm : m ≤ M)
    (hmn : m + n ≤ M) (hn : 0 < n) (h p q r : ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (hrank : (linearTIBAMatrix b M m n hm hmn h p q D).rank = M + 1) :
    IsLinearTIBACollocSol b M m n h p q r D α β
      (runLinearTIBA b M m n hm hmn h p q r D α β) := by
  have hunit := isUnit_linearTIBAMatrix_of_rank_eq hrank
  have hdet := (Matrix.isUnit_iff_isUnit_det (linearTIBAMatrix b M m n hm hmn h p q D)).mp hunit
  have hV : linearTIBAMatrix b M m n hm hmn h p q D *ᵥ
      ((linearTIBAMatrix b M m n hm hmn h p q D)⁻¹ *ᵥ linearTIBARHS b M h r α β) =
      linearTIBARHS b M h r α β := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  exact isLinearTIBACollocSol_iff.mpr
    ((nonlinearTIBAResidual_eq_zero_iff hb hM hm hmn hn h
      (fun x v u ↦ p x * u + q x * v + r x) D α β _).mp
        ((nonlinearTIBAResidual_linear_eq_zero_iff b hM m n hm hmn h p q r D α β _).mpr hV))

end RankTrichotomy

end Papers.arxiv_2505_07183
