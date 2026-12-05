module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Philippe Chartier, Akash
   Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie,
   Martijn de Vos, Milos Vujasinovic, "Practical and Private Hybrid ML Inference with Fully
   Homomorphic Encryption", arXiv:2509.01253, https://arxiv.org/abs/2509.01253. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Ring

/-!
# Linear-Layer Model Extraction and Shuffling Invariance (`arXiv:2509.01253`)

This module formalizes the linear-layer model-confidentiality analysis from Section 5
(`main.tex:477–486`) of Biswas et al., *"Practical and Private Hybrid ML Inference with Fully
Homomorphic Encryption"* (`arXiv:2509.01253`):

- **Interface (i) — No shuffling (`main.tex:479–481`)**: querying `f(0)` recovers the bias `b`
  and querying standard basis vectors `f(e_j)` recovers every column `a_j = f(e_j) - f(0)` of
  the weight matrix `A` (`affine_recovery_no_shuffling`).
- **Interface (ii) — Output shuffling only (`main.tex:482–483`)**: permuting the rows of
  `(A, b)` leaves the output-shuffled oracle distribution identical on every input query
  (`outputShuffledAffine`, `output_shuffle_row_perm_invariant`).
- **Interface (iii) — Input and output shuffling (`main.tex:484–485`)**: simultaneously
  permuting the rows and columns of `(A, b)` leaves the doubly-shuffled oracle distribution
  identical on every input query (`ioShuffledAffine`, `io_shuffle_row_col_perm_invariant`).

All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_01253

/-- **Section 5, Interface (i) — No shuffling (`main.tex:479–481`)**:
for an unshuffled affine layer `f(x) = A x + b`, querying `x = 0` reveals `b` exactly and
querying the standard basis vector `e_j` reveals column `a_j = f(e_j) - f(0)` exactly,
recovering the entire model `(A, b)`. -/
theorem affine_recovery_no_shuffling {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    let f : (Fin d → ℝ) → (Fin m → ℝ) := fun x => A.mulVec x + b
    f 0 = b ∧ ∀ i j, f (Pi.single j 1) i - f 0 i = A i j := by
  intro f
  refine ⟨?_, ?_⟩
  · simp [f]
  · intro i j
    simp [f]

/-- Output-shuffled affine oracle `x ↦ σ_out (A x + b)` with freshly sampled uniform output
permutation `σ_out ∈ S_m` (Section 5, Interface (ii), `main.tex:482–483`). -/
noncomputable def outputShuffledAffine {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : Fin d → ℝ) : PMF (Fin m → ℝ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
    (fun (σ : Equiv.Perm (Fin m)) (i : Fin m) => (A.mulVec x + b) (σ i))

/-- **Section 5, Interface (ii) — Output shuffling hides output-row ordering (`main.tex:482–483`)**:
for any unknown row permutation `τ ∈ S_m`, the row-permuted model `(A ∘ τ, b ∘ τ)` induces the
exact same output-shuffled oracle distribution on every query `x`. -/
theorem output_shuffle_row_perm_invariant {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) (x : Fin d → ℝ) :
    outputShuffledAffine (fun i j => A (τ i) j) (b ∘ τ) x = outputShuffledAffine A b x := by
  unfold outputShuffledAffine
  have hcomp :
      (fun (σ : Equiv.Perm (Fin m)) (i : Fin m) =>
        (Matrix.mulVec (fun r c => A (τ r) c) x + b ∘ τ) (σ i)) =
      (fun (π : Equiv.Perm (Fin m)) (i : Fin m) => (A.mulVec x + b) (π i)) ∘
        ⇑(Equiv.mulLeft τ) := by
    funext σ i
    simp [Matrix.mulVec, dotProduct]
  rw [hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft τ)]

/-- **Section 5, Interface (ii) — Midpoint probe identity (`main.tex:482`)**:
for an output-shuffled affine oracle probed at `0`, `e_i`, and `2 e_i` under unknown output
permutations `σ₀, σ₁, σ₂ ∈ S_m`, for every shuffled bias entry `b̃_k = b (σ₀ k)` there exist
indices `j, r` such that `(b̃_k + y₂ j) / 2 = y₁ r` and `(y₂ j - b̃_k) / 2 = A (σ₀ k) i`. -/
theorem output_shuffle_midpoint_probe {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (σ₀ σ₁ σ₂ : Equiv.Perm (Fin m)) (i : Fin d) (k : Fin m) :
    let bTilde : Fin m → ℝ := fun idx => b (σ₀ idx)
    let y₁ : Fin m → ℝ := fun idx => (A.mulVec (Pi.single i 1) + b) (σ₁ idx)
    let y₂ : Fin m → ℝ := fun idx => (A.mulVec (Pi.single i 2) + b) (σ₂ idx)
    ∃ j r : Fin m,
      (bTilde k + y₂ j) / 2 = y₁ r ∧ (y₂ j - bTilde k) / 2 = A (σ₀ k) i := by
  intro bTilde y₁ y₂
  refine ⟨σ₂.symm (σ₀ k), σ₁.symm (σ₀ k), ?_, ?_⟩
  · simp only [bTilde, y₁, y₂, Pi.add_apply, Equiv.apply_symm_apply, Matrix.mulVec_single,
      op_smul_eq_smul, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    ring
  · simp only [bTilde, y₂, Pi.add_apply, Equiv.apply_symm_apply, Matrix.mulVec_single,
      op_smul_eq_smul, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    ring

/-- Input-and-output-shuffled affine oracle `x ↦ σ_out (A (σ_in x) + b)` with freshly sampled
independent uniform permutations `σ_out ∈ S_m`, `σ_in ∈ S_d`
(Section 5, Interface (iii), `main.tex:484–485`). -/
noncomputable def ioShuffledAffine {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : Fin d → ℝ) : PMF (Fin m → ℝ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin m))).bind fun σ_out =>
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map
      (fun (σ_in : Equiv.Perm (Fin d)) (i : Fin m) =>
        (A.mulVec (fun j => x (σ_in j)) + b) (σ_out i))

/-- **Section 5, Interface (iii) — Input and output shuffling hide both row and column orderings
(`main.tex:484–485`)**: for any row permutation `τ_out ∈ S_m` and column permutation
`τ_in ∈ S_d`, the doubly-permuted model `(A_{τ_out(i), τ_in(j)}, b_{τ_out(i)})` induces the
exact same query distribution on every input `x`. -/
theorem io_shuffle_row_col_perm_invariant {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (τ_out : Equiv.Perm (Fin m)) (τ_in : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    ioShuffledAffine (fun i j => A (τ_out i) (τ_in j)) (b ∘ τ_out) x =
      ioShuffledAffine A b x := by
  unfold ioShuffledAffine
  have hcol : ∀ (σ_out : Equiv.Perm (Fin m)),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map
        (fun (σ_in : Equiv.Perm (Fin d)) (i : Fin m) =>
          (Matrix.mulVec (fun r c => A (τ_out r) (τ_in c)) (fun j => x (σ_in j)) +
            b ∘ τ_out) (σ_out i)) =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin d))).map
        (fun (π_in : Equiv.Perm (Fin d)) (i : Fin m) =>
          (A.mulVec (fun j => x (π_in j)) + b) (τ_out (σ_out i))) := by
    intro σ_out
    have hcomp_in :
        (fun (σ_in : Equiv.Perm (Fin d)) (i : Fin m) =>
          (Matrix.mulVec (fun r c => A (τ_out r) (τ_in c)) (fun j => x (σ_in j)) +
            b ∘ τ_out) (σ_out i)) =
        (fun (π_in : Equiv.Perm (Fin d)) (i : Fin m) =>
          (A.mulVec (fun j => x (π_in j)) + b) (τ_out (σ_out i))) ∘
          ⇑(Equiv.mulRight τ_in⁻¹) := by
      funext σ_in i
      simp only [Function.comp_apply, Equiv.coe_mulRight, Pi.add_apply, Matrix.mulVec, dotProduct]
      congr 1
      refine Fintype.sum_equiv τ_in _ _ fun j => ?_
      simp [Equiv.Perm.mul_apply]
    rw [hcomp_in, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulRight τ_in⁻¹)]
  simp_rw [hcol]
  have houter := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft τ_out)
  conv_rhs => rw [← houter, PMF.bind_map]
  rfl

end Papers.arxiv_2509_01253
