module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Extensions of Operator-Valued
   Kernels on $\mathbb{F}^{+}_{d}$", arXiv:2510.10935v3, https://arxiv.org/abs/2510.10935v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_10935.ExtensionTheorems

import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Examples on $\mathbb{F}^{+}_{2}$: Shift Consistency and Interior vs. Boundary Subspaces

This module formalizes Section 4 of James Tian's preprint
*Extensions of Operator-Valued Kernels on $\mathbb{F}^{+}_{d}$* (`arXiv:2510.10935v3`),
illustrating the level-$2$ theory in the scalar case $H = \mathbb{C}$, $d = 2$:

* **Example 4.1**: A kernel `ex1Kernel` induced by vectors in $\mathbb{C}^3$
  (`EuclideanSpace ℂ (Fin 3)`) with $V_0 = e_0$, $V_1 = \frac{1}{2} e_1$,
  $V_2 = \frac{1}{2} e_2$, and $V_{\alpha} = 0$ for $|\alpha| \ge 2$. We verify global and
  level-$2$ positive definiteness, compute the $\Lambda_1 \times \Lambda_1$ matrices
  $K|_{\Lambda_1 \times \Lambda_1} = \mathrm{diag}(1, 1/4, 1/4)$,
  $K_{\Sigma}|_{\Lambda_1 \times \Lambda_1} = \mathrm{diag}(1/2, 0, 0)$, and their difference
  $\mathrm{diag}(1/2, 1/4, 1/4)$, verify $K_{\Sigma} \le K$ on $\Lambda_1$, construct the
  column-contractive shift tuple `ex1Shift` satisfying
  $T_1^* T_1 + T_2^* T_2 = \mathrm{diag}(1/2, 0, 0)$, establish the unitary equivalence
  $H^{(1)}_{K} \simeq \mathbb{C}^3$ (`ex1InteriorEquiv`), deduce shift consistency, and apply the
  extension theorems to obtain interior and boundary Cuntz–Toeplitz extensions.
* **Remark 4.2**: In Example 4.1, length-$2$ vectors add no new directions, yielding the
  equality $H^{(1)}_{K} = H^{(2)}_{K} = H_K$ (`ex1_interiorSpace_eq_top`).
* **Example 4.3**: Modifying $V_{12} = \frac{1}{4} e_3$ in $\mathbb{C}^4$
  (`EuclideanSpace ℂ (Fin 4)`) yields a kernel `ex2Kernel` satisfying
  $K_{\Sigma}|_{\Lambda_1 \times \Lambda_1} = \mathrm{diag}(1/2, 1/16, 0) \le K|_{\Lambda_1 \times
  \Lambda_1}$ and hence admitting a Cuntz–Toeplitz interior extension, while $V_{12} \notin
  H^{(1)}_{K}$ gives $H^{(1)}_{K} \subsetneq H^{(2)}_{K}$ (`ex2_interiorSpace_lt_top`) and the
  boundary data fail shift consistency (`ex2_not_isShiftConsistent`). Nevertheless, `ex2Kernel`
  itself belongs to $E_{\mathrm{bd}}(K)$ (`ex2Kernel_mem_boundaryExtensions`), confirming that
  shift consistency is sufficient but not necessary for the existence of a boundary extension.

## Main declarations

* `Papers.arxiv_2510_10935.ex1Basis`, `ex1Vec`, `ex1Kernel`, `ex1Kernel_isPosDefKernel`,
  `ex1Kernel_isPosDefKernelOn`, `ex1Shift`, `isColumnContraction_ex1Shift`,
  `sum_adjoint_comp_ex1Shift_eq`, `ex1Kernel_isShiftDominatedOn`, `ex1InteriorEquiv`,
  `ex1_isShiftConsistent`, `ex1_exists_interiorExtension`, `ex1_exists_boundaryExtension`
* `Papers.arxiv_2510_10935.ex1_interiorSpace_eq_top`
* `Papers.arxiv_2510_10935.ex2Basis`, `ex2Vec`, `ex2Kernel`, `ex2Kernel_isPosDefKernel`,
  `ex2Kernel_isPosDefKernelOn`, `ex2Kernel_isShiftDominatedOn`,
  `ex2_exists_interiorExtension`, `ex2_not_isShiftConsistent`,
  `ex2_canonVec_not_mem_interiorSpace`, `ex2_interiorSpace_lt_top`,
  `ex2Kernel_mem_boundaryExtensions`

## Source correspondence

* Section 4 of `arXiv:2510.10935v3`:
  - Example 4.1: `ex1Vec`, `ex1Kernel`, `ex1Shift`,
    `isColumnContraction_ex1Shift`, `ex1Kernel_isShiftDominatedOn`, `ex1InteriorEquiv`,
    `ex1_isShiftConsistent`, `ex1_exists_interiorExtension`, `ex1_exists_boundaryExtension`.
  - Remark 4.2: `ex1_interiorSpace_eq_top`.
  - Example 4.3: `ex2Vec`, `ex2Kernel`,
    `shiftedKernel_ex2Kernel_*`, `ex2Kernel_isShiftDominatedOn`,
    `ex2_exists_interiorExtension`, `ex2_not_isShiftConsistent`,
    `ex2_interiorSpace_lt_top`, `ex2Kernel_mem_boundaryExtensions`.
-/

@[expose] public section

namespace Papers.arxiv_2510_10935

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder ComplexConjugate InnerProduct InnerProductSpace

/-! ### Shared Gram kernel helper and level-2 word helpers -/

section Helpers

private lemma gramKernel_isPosDefKernel {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : FreeWord d → E) :
    IsPosDefKernel fun α β : FreeWord d ↦ (⟪v α, v β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  intro m α _ u
  let z : E := ∑ j : Fin m, u j • v (α j)
  have hsum :
      ∑ j : Fin m, ∑ k : Fin m,
          ⟪u j, ((⟪v (α j), v (α k)⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ)) (u k)⟫_ℂ =
        ⟪z, z⟫_ℂ := by
    dsimp only [z]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      RCLike.inner_apply', smul_eq_mul]
    ring
  rw [hsum, inner_self_eq_norm_sq_to_K]
  simp

/-- Membership of the empty word in the level-$1$ interior ball $\Lambda_1$ on $2$ generators. -/
theorem one_mem_interiorWords_two : (1 : FreeWord 2) ∈ interiorWords 2 2 :=
  one_mem_interiorWords (by decide)

/-- Membership of a single-letter word in the level-$1$ interior ball $\Lambda_1$ on $2$
generators. -/
theorem of_mem_interiorWords_two (i : Fin 2) : FreeMonoid.of i ∈ interiorWords 2 2 := by
  rw [mem_interiorWords_iff, wordLength_of]

/-- Membership of a two-letter word in the level-$2$ ball $\Lambda_2$ on $2$ generators. -/
theorem of_mul_of_mem_ballWords_two (i j : Fin 2) :
    FreeMonoid.of i * FreeMonoid.of j ∈ ballWords 2 2 := by
  rw [mem_ballWords_iff, wordLength_mul, wordLength_of, wordLength_of]

private lemma mem_interiorWords_two_iff {α : FreeWord 2} :
    α ∈ interiorWords 2 2 ↔ α = 1 ∨ α = FreeMonoid.of 0 ∨ α = FreeMonoid.of 1 := by
  rw [mem_interiorWords_iff]
  constructor
  · intro hα
    rcases hs : α.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
    · left
      ext1
      exact hs
    · right
      fin_cases a
      · left
        ext1
        exact hs
      · right
        ext1
        exact hs
    · have hlen : wordLength α = t.length + 2 := by
        rw [wordLength_def, hs]
        simp
      omega
  · rintro (rfl | rfl | rfl) <;> simp

private lemma mem_doubleInteriorWords_two_iff {α : FreeWord 2} :
    α ∈ doubleInteriorWords 2 2 ↔ α = 1 := by
  rw [mem_doubleInteriorWords_iff]
  constructor
  · intro h
    exact wordLength_eq_zero_iff.mp (by omega)
  · rintro rfl
    simp

private lemma eq_zero_of_inner_interiorCanonVec_eq_zero' {d N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : FreeWord d → FreeWord d → (H →L[ℂ] H)} (hK : IsPosDefKernelOn (ballWords d N) K)
    {w : interiorSpace hK}
    (hw : ∀ (α : FreeWord d) (hα : α ∈ interiorWords d N) (u : H),
      ⟪(interiorCanonVec hK α hα u : KolmogorovSpace hK), (w : KolmogorovSpace hK)⟫_ℂ = 0) :
    w = 0 := by
  let Z : Submodule ℂ (interiorSpace hK) :=
    { carrier := { y | ⟪y, w⟫_ℂ = 0 }
      zero_mem' := inner_zero_left _
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, inner_add_left] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, inner_smul_left] at ha ⊢
        rw [ha, mul_zero] }
  have hle_span : interiorDenseSpan hK ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    exact hw α hα u
  have hZ : IsClosed (Z : Set (interiorSpace hK)) :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have htop : ⊤ ≤ Z := by
    rw [← interiorDenseSpan_topologicalClosure_eq_top hK]
    exact (interiorDenseSpan hK).topologicalClosure_minimal hle_span hZ
  exact inner_self_eq_zero.mp (htop trivial)

end Helpers

/-! ### Shift-consistent three-dimensional model (Example 4.1) and Remark 4.2 -/

section Example1

/-- Standard orthonormal basis vector $e_j$ in $\mathbb{C}^3$. -/
noncomputable def ex1Basis (j : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single j (1 : ℂ)

lemma ex1Basis_def (j : Fin 3) :
    ex1Basis j = EuclideanSpace.single j (1 : ℂ) :=
  rfl

@[simp]
theorem ex1Basis_apply (j k : Fin 3) :
    ex1Basis j k = if k = j then 1 else 0 := by
  simp [ex1Basis_def, PiLp.single_apply]

@[simp]
theorem norm_ex1Basis (j : Fin 3) : ‖ex1Basis j‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).norm_eq_one j

@[simp]
theorem inner_ex1Basis_left (j : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪ex1Basis j, x⟫_ℂ = x j := by
  rw [ex1Basis_def, EuclideanSpace.inner_single_left]
  simp

@[simp]
theorem inner_ex1Basis_right (j : Fin 3) (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, ex1Basis j⟫_ℂ = conj (x j) := by
  rw [ex1Basis_def, EuclideanSpace.inner_single_right]
  simp

theorem inner_ex1Basis_self (j k : Fin 3) :
    ⟪ex1Basis j, ex1Basis k⟫_ℂ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)) j k

theorem inner_ex1Basis_ne {j k : Fin 3} (hjk : j ≠ k) :
    ⟪ex1Basis j, ex1Basis k⟫_ℂ = 0 :=
  Orthonormal.inner_eq_zero (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)) hjk

/-- Generating vector map $V : \mathbb{F}^{+}_{2} \to \mathbb{C}^3$ sending
$\emptyset \mapsto e_0$, $0 \mapsto \frac{1}{2} e_1$, $1 \mapsto \frac{1}{2} e_2$, and words of
length $\ge 2$ to $0$. -/
noncomputable def ex1Vec (α : FreeWord 2) : EuclideanSpace ℂ (Fin 3) :=
  match α.toList with
  | [] => ex1Basis 0
  | [i] => ((1 / 2 : ℂ)) • ex1Basis i.succ
  | _ => 0

@[simp]
theorem ex1Vec_one : ex1Vec 1 = ex1Basis 0 := rfl

@[simp]
theorem ex1Vec_of (i : Fin 2) : ex1Vec (FreeMonoid.of i) = ((1 / 2 : ℂ)) • ex1Basis i.succ :=
  rfl

theorem ex1Vec_of_zero : ex1Vec (FreeMonoid.of 0) = ((1 / 2 : ℂ)) • ex1Basis 1 := rfl

theorem ex1Vec_of_one : ex1Vec (FreeMonoid.of 1) = ((1 / 2 : ℂ)) • ex1Basis 2 := rfl

theorem ex1Vec_eq_zero_of_two_le {α : FreeWord 2} (hα : 2 ≤ wordLength α) : ex1Vec α = 0 := by
  rcases hs : α.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have : wordLength α = 0 := by rw [wordLength_def, hs, List.length_nil]
    omega
  · have : wordLength α = 1 := by rw [wordLength_def, hs, List.length_singleton]
    omega
  · simp [ex1Vec, hs]

@[simp]
theorem ex1Vec_mul_of_of_ne_one {α : FreeWord 2} (hα : α ≠ 1) (i : Fin 2) :
    ex1Vec (α * FreeMonoid.of i) = 0 := by
  apply ex1Vec_eq_zero_of_two_le
  have hpos : 0 < wordLength α := Nat.pos_of_ne_zero (fun h ↦ hα (wordLength_eq_zero_iff.mp h))
  rw [wordLength_mul, wordLength_of]
  omega

theorem ex1Vec_of_mul_of (i j : Fin 2) :
    ex1Vec (FreeMonoid.of i * FreeMonoid.of j) = 0 :=
  ex1Vec_mul_of_of_ne_one (by simp) j

/-- Scalar kernel $K(\alpha, \beta) = \langle V_{\alpha}, V_{\beta} \rangle_{\mathbb{C}^3} I$
on $\mathbb{F}^{+}_{2}$. -/
noncomputable def ex1Kernel (α β : FreeWord 2) : ℂ →L[ℂ] ℂ :=
  (⟪ex1Vec α, ex1Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ)

lemma ex1Kernel_def (α β : FreeWord 2) :
    ex1Kernel α β = (⟪ex1Vec α, ex1Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ) :=
  rfl

@[simp, grind =]
theorem ex1Kernel_apply (α β : FreeWord 2) (u : ℂ) :
    ex1Kernel α β u = ⟪ex1Vec α, ex1Vec β⟫_ℂ * u := by
  simp [ex1Kernel_def]

/-- `ex1Kernel` is globally positive definite on $\mathbb{F}^{+}_{2}$. -/
theorem ex1Kernel_isPosDefKernel : IsPosDefKernel ex1Kernel := by
  rw [isPosDefKernel_def]
  change IsPosDefKernelOn Set.univ fun α β : FreeWord 2 ↦
    (⟪ex1Vec α, ex1Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ)
  exact gramKernel_isPosDefKernel ex1Vec

/-- `ex1Kernel` is positive definite on the level-$2$ word ball $\Lambda_2$. -/
theorem ex1Kernel_isPosDefKernelOn : IsPosDefKernelOn (ballWords 2 2) ex1Kernel :=
  ex1Kernel_isPosDefKernel.isPosDefKernelOn (ballWords 2 2)

/-- Ordered enumeration `(1, of 0, of 1)` of $\Lambda_1 \subset \mathbb{F}^{+}_{2}$. -/
def ex1Words : Fin 3 → FreeWord 2 := ![1, FreeMonoid.of 0, FreeMonoid.of 1]

@[simp]
theorem ex1Words_zero : ex1Words 0 = 1 := rfl

@[simp]
theorem ex1Words_one : ex1Words 1 = FreeMonoid.of 0 := rfl

@[simp]
theorem ex1Words_two : ex1Words 2 = FreeMonoid.of 1 := rfl

theorem ex1Kernel_one_one : ex1Kernel 1 1 = (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp

theorem ex1Kernel_of_self (i : Fin 2) :
    ex1Kernel (FreeMonoid.of i) (FreeMonoid.of i) = (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [ex1Kernel_apply, ex1Vec_of, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, mul_one,
    inner_self_eq_norm_sq_to_K, norm_smul, norm_ex1Basis, mul_one, norm_div, norm_one,
    Complex.norm_two]
  norm_num

theorem ex1Kernel_one_of (i : Fin 2) : ex1Kernel 1 (FreeMonoid.of i) = 0 := by
  ext
  rw [ex1Kernel_apply, ex1Vec_one, ex1Vec_of, inner_smul_right,
    inner_ex1Basis_ne (Fin.succ_ne_zero i).symm, mul_zero, zero_mul, zero_apply]

theorem ex1Kernel_of_one (i : Fin 2) : ex1Kernel (FreeMonoid.of i) 1 = 0 := by
  ext
  rw [ex1Kernel_apply, ex1Vec_one, ex1Vec_of, inner_smul_left,
    inner_ex1Basis_ne (Fin.succ_ne_zero i), mul_zero, zero_mul, zero_apply]

theorem ex1Kernel_of_ne {i j : Fin 2} (hij : i ≠ j) :
    ex1Kernel (FreeMonoid.of i) (FreeMonoid.of j) = 0 := by
  ext
  rw [ex1Kernel_apply, ex1Vec_of, ex1Vec_of, inner_smul_left, inner_smul_right,
    inner_ex1Basis_ne (Fin.succ_inj.ne.mpr hij), mul_zero, mul_zero, zero_mul, zero_apply]

/-- On $\Lambda_1 \times \Lambda_1$ ordered as `(1, of 0, of 1)`, `ex1Kernel` equals
$\mathrm{diag}(1, 1/4, 1/4)$. -/
theorem ex1Kernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦ ex1Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 : ℂ →L[ℂ] ℂ), (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ),
        (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [ex1Kernel_one_one, ex1Kernel_of_self, ex1Kernel_one_of, ex1Kernel_of_one,
      ex1Kernel_of_ne]

theorem shiftedKernel_ex1Kernel_one_one :
    shiftedKernel ex1Kernel 1 1 = (1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp only [shiftedKernel_apply, Fin.sum_univ_two, one_mul, ex1Kernel_of_self,
    smul_apply, one_apply_eq_self, smul_eq_mul]
  norm_num

theorem shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one {α : FreeWord 2} (hα : α ≠ 1)
    (β : FreeWord 2) :
    shiftedKernel ex1Kernel α β = 0 := by
  ext
  simp [shiftedKernel_apply, ex1Vec_mul_of_of_ne_one hα]

theorem shiftedKernel_ex1Kernel_eq_zero_of_right_ne_one (α : FreeWord 2) {β : FreeWord 2}
    (hβ : β ≠ 1) :
    shiftedKernel ex1Kernel α β = 0 := by
  ext
  simp [shiftedKernel_apply, ex1Vec_mul_of_of_ne_one hβ]

/-- On $\Lambda_1 \times \Lambda_1$ ordered as `(1, of 0, of 1)`, `shiftedKernel ex1Kernel`
equals $\mathrm{diag}(1/2, 0, 0)$. -/
theorem shiftedKernel_ex1Kernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦ shiftedKernel ex1Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ), 0, 0] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [shiftedKernel_ex1Kernel_one_one, shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one,
      shiftedKernel_ex1Kernel_eq_zero_of_right_ne_one]

/-- On $\Lambda_1 \times \Lambda_1$, `ex1Kernel - shiftedKernel ex1Kernel` equals
$\mathrm{diag}(1/2, 1/4, 1/4)$. -/
theorem ex1Kernel_sub_shiftedKernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦
        ex1Kernel (ex1Words j) (ex1Words k) - shiftedKernel ex1Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ),
        (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [ex1Kernel_one_one, ex1Kernel_of_self, ex1Kernel_one_of, ex1Kernel_of_one,
      ex1Kernel_of_ne, shiftedKernel_ex1Kernel_one_one,
      shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one,
      shiftedKernel_ex1Kernel_eq_zero_of_right_ne_one]
  norm_num

private noncomputable def ex1DiffVec (α : FreeWord 2) : EuclideanSpace ℂ (Fin 3) :=
  match α.toList with
  | [] => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ex1Basis 0
  | [i] => ((1 / 2 : ℂ)) • ex1Basis i.succ
  | _ => 0

private lemma of_ne_one (i : Fin 2) : FreeMonoid.of i ≠ 1 := fun h ↦ by
  have := congrArg wordLength h
  simp at this

private lemma inner_ex1DiffVec_one_one :
    ⟪ex1DiffVec 1, ex1DiffVec 1⟫_ℂ = (1 / 2 : ℂ) := by
  change ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ) • ex1Basis 0,
    ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ex1Basis 0⟫_ℂ = (1 / 2 : ℂ)
  rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex1Basis, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_cast
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma ex1Kernel_sub_shiftedKernel_eq_gram {α β : FreeWord 2}
    (hα : α ∈ interiorWords 2 2) (hβ : β ∈ interiorWords 2 2) :
    ex1Kernel α β - shiftedKernel ex1Kernel α β =
      (⟪ex1DiffVec α, ex1DiffVec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  rcases mem_interiorWords_two_iff.mp hα with rfl | rfl | rfl <;>
    rcases mem_interiorWords_two_iff.mp hβ with rfl | rfl | rfl <;>
    ext
  · rw [sub_apply, ex1Kernel_one_one, shiftedKernel_ex1Kernel_one_one, smul_apply,
      one_apply_eq_self, smul_apply, one_apply_eq_self, inner_ex1DiffVec_one_one]
    simp
    norm_num
  · simp [ex1Kernel_one_of, shiftedKernel_ex1Kernel_eq_zero_of_right_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · simp [ex1Kernel_one_of, shiftedKernel_ex1Kernel_eq_zero_of_right_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · simp [ex1Kernel_of_one, shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · rw [sub_apply, ex1Kernel_of_self,
      shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one (of_ne_one 0)]
    change ((1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 - 0 =
      (⟪((1 / 2 : ℂ)) • ex1Basis 1, ((1 / 2 : ℂ)) • ex1Basis 1⟫_ℂ • (1 : ℂ →L[ℂ] ℂ)) 1
    rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex1Basis, mul_one, norm_div, norm_one,
      Complex.norm_two]
    simp
    norm_num
  · simp [ex1Kernel_of_ne, shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · simp [ex1Kernel_of_one, shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · simp [ex1Kernel_of_ne, shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one, ex1DiffVec,
      inner_smul_left, inner_smul_right]
  · rw [sub_apply, ex1Kernel_of_self,
      shiftedKernel_ex1Kernel_eq_zero_of_left_ne_one (of_ne_one 1)]
    change ((1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 - 0 =
      (⟪((1 / 2 : ℂ)) • ex1Basis 2, ((1 / 2 : ℂ)) • ex1Basis 2⟫_ℂ • (1 : ℂ →L[ℂ] ℂ)) 1
    rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex1Basis, mul_one, norm_div, norm_one,
      Complex.norm_two]
    simp
    norm_num

/-- One-step shift dominance $K_{\Sigma} \le K$ on $\Lambda_1$ for `ex1Kernel`. -/
theorem ex1Kernel_isShiftDominatedOn : IsShiftDominatedOn (interiorWords 2 2) ex1Kernel := by
  intro m α hα u
  have hpos := (gramKernel_isPosDefKernel ex1DiffVec).isPosDefKernelOn (interiorWords 2 2)
    m α hα u
  refine le_of_le_of_eq hpos ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [ex1Kernel_sub_shiftedKernel_eq_gram (hα j) (hα k)]

/-- The model shift operators $T_1, T_2 : \mathbb{C}^3 \to \mathbb{C}^3$ sending
$e_0 \mapsto \frac{1}{2} e_{i+1}$ and $e_1, e_2 \mapsto 0$. -/
noncomputable def ex1Shift (i : Fin 2) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun x := ((1 / 2 : ℂ) * x 0) • ex1Basis i.succ
  map_add' x y := by
    simp only [PiLp.add_apply, mul_add, add_smul]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
    ring_nf
  cont := by fun_prop

theorem ex1Shift_apply (i : Fin 2) (x : EuclideanSpace ℂ (Fin 3)) :
    ex1Shift i x = ((1 / 2 : ℂ) * x 0) • ex1Basis i.succ :=
  rfl

@[simp]
theorem ex1Shift_apply_ex1Basis_zero (i : Fin 2) :
    ex1Shift i (ex1Basis 0) = ((1 / 2 : ℂ)) • ex1Basis i.succ := by
  rw [ex1Shift_apply, ex1Basis_apply]
  simp

@[simp]
theorem ex1Shift_apply_ex1Basis_succ (i k : Fin 2) :
    ex1Shift i (ex1Basis k.succ) = 0 := by
  rw [ex1Shift_apply, ex1Basis_apply]
  simp [(Fin.succ_ne_zero k).symm]

@[simp]
theorem ex1Shift_apply_ex1Basis_one (i : Fin 2) : ex1Shift i (ex1Basis 1) = 0 :=
  ex1Shift_apply_ex1Basis_succ i 0

@[simp]
theorem ex1Shift_apply_ex1Basis_two (i : Fin 2) : ex1Shift i (ex1Basis 2) = 0 :=
  ex1Shift_apply_ex1Basis_succ i 1

theorem ex1Shift_apply_ex1Vec (i : Fin 2) {α : FreeWord 2} (hα : α ∈ interiorWords 2 2) :
    ex1Shift i (ex1Vec α) = ex1Vec (α * FreeMonoid.of i) := by
  rcases mem_interiorWords_two_iff.mp hα with rfl | rfl | rfl
  · simp [one_mul]
  · simp [map_smul]
  · simp [map_smul]

theorem adjoint_ex1Shift_apply (i : Fin 2) (x : EuclideanSpace ℂ (Fin 3)) :
    ((ex1Shift i)†) x = ((1 / 2 : ℂ) * x i.succ) • ex1Basis 0 := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [adjoint_inner_left, ex1Shift_apply, inner_smul_right, inner_smul_left,
    inner_ex1Basis_right, inner_ex1Basis_left]
  simp only [map_mul, map_div₀, map_one, map_ofNat]
  ring

theorem sum_adjoint_comp_ex1Shift_apply (x : EuclideanSpace ℂ (Fin 3)) :
    (∑ i : Fin 2, ((ex1Shift i)†) ∘L ex1Shift i) x = ((1 / 2 : ℂ) * x 0) • ex1Basis 0 := by
  simp only [Fin.sum_univ_two, add_apply, comp_apply, adjoint_ex1Shift_apply, ex1Shift_apply,
    PiLp.smul_apply, smul_eq_mul, ex1Basis_apply, ↓reduceIte, mul_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [← add_smul]
  congr 1
  ring

/-- Explicit formula $T_1^* T_1 + T_2^* T_2 = \mathrm{diag}(1/2, 0, 0)$ on $\mathbb{C}^3$. -/
theorem sum_adjoint_comp_ex1Shift_eq :
    (∑ i : Fin 2, ((ex1Shift i)†) ∘L ex1Shift i) =
      (1 / 2 : ℂ) • (EuclideanSpace.proj (𝕜 := ℂ) 0).smulRight (ex1Basis 0) := by
  ext1 x
  rw [sum_adjoint_comp_ex1Shift_apply, smul_apply, smulRight_apply, EuclideanSpace.coe_proj,
    smul_smul]

/-- The tuple `ex1Shift` is a column contraction on $\mathbb{C}^3$. -/
theorem isColumnContraction_ex1Shift : OperatorDilation.IsColumnContraction ex1Shift := by
  rw [OperatorDilation.isColumnContraction_iff_sum_norm_sq_le]
  intro x
  have hnorm_i : ∀ i : Fin 2, ‖ex1Shift i x‖ ^ 2 = (1 / 4 : ℝ) * ‖x 0‖ ^ 2 := by
    intro i
    rw [ex1Shift_apply, norm_smul, norm_mul, norm_div, norm_one, Complex.norm_two,
      norm_ex1Basis, mul_one, mul_pow]
    norm_num
  simp_rw [hnorm_i, Fin.sum_univ_two]
  have hcoord : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ 0)
  linarith [sq_nonneg ‖x 0‖]

private noncomputable def ex1CanonOrtho (j : Fin 3) :
    interiorSpace ex1Kernel_isPosDefKernelOn :=
  match j with
  | 0 => interiorCanonVec ex1Kernel_isPosDefKernelOn 1 one_mem_interiorWords_two 1
  | 1 => (2 : ℂ) • interiorCanonVec ex1Kernel_isPosDefKernelOn
      (FreeMonoid.of 0) (of_mem_interiorWords_two 0) 1
  | 2 => (2 : ℂ) • interiorCanonVec ex1Kernel_isPosDefKernelOn
      (FreeMonoid.of 1) (of_mem_interiorWords_two 1) 1

private lemma inner_ex1CanonOrtho_eq_ite (j k : Fin 3) :
    ⟪ex1CanonOrtho j, ex1CanonOrtho k⟫_ℂ = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    rw [Submodule.coe_inner] <;>
    dsimp only [ex1CanonOrtho] <;>
    simp only [Submodule.coe_smul, coe_interiorCanonVec_apply]
  · rw [inner_canonVec, ex1Kernel_one_one, one_apply_eq_self, RCLike.inner_apply',
      map_one, mul_one]
    rfl
  · rw [inner_smul_right, inner_canonVec, ex1Kernel_one_of, zero_apply,
      inner_zero_right, mul_zero]
    rfl
  · rw [inner_smul_right, inner_canonVec, ex1Kernel_one_of, zero_apply,
      inner_zero_right, mul_zero]
    rfl
  · rw [inner_smul_left, inner_canonVec, ex1Kernel_of_one, zero_apply,
      inner_zero_right, mul_zero]
    rfl
  · rw [inner_smul_left, inner_smul_right, inner_canonVec, ex1Kernel_of_self,
      smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, RCLike.inner_apply', map_one, one_mul,
      map_ofNat]
    norm_num
  · rw [inner_smul_left, inner_smul_right, inner_canonVec, ex1Kernel_of_ne (by decide),
      zero_apply, inner_zero_right, mul_zero, mul_zero]
    rfl
  · rw [inner_smul_left, inner_canonVec, ex1Kernel_of_one, zero_apply,
      inner_zero_right, mul_zero]
    rfl
  · rw [inner_smul_left, inner_smul_right, inner_canonVec, ex1Kernel_of_ne (by decide),
      zero_apply, inner_zero_right, mul_zero, mul_zero]
    rfl
  · rw [inner_smul_left, inner_smul_right, inner_canonVec, ex1Kernel_of_self,
      smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, RCLike.inner_apply', map_one, one_mul,
      map_ofNat]
    norm_num

private lemma ex1Interior_norm_eq (x : EuclideanSpace ℂ (Fin 3)) :
    ‖x 0 • interiorCanonVec ex1Kernel_isPosDefKernelOn 1 one_mem_interiorWords_two 1 +
        (2 * x 1) • interiorCanonVec ex1Kernel_isPosDefKernelOn
          (FreeMonoid.of 0) (of_mem_interiorWords_two 0) 1 +
        (2 * x 2) • interiorCanonVec ex1Kernel_isPosDefKernelOn
          (FreeMonoid.of 1) (of_mem_interiorWords_two 1) 1‖ = ‖x‖ := by
  have hsum :
      x 0 • interiorCanonVec ex1Kernel_isPosDefKernelOn 1 one_mem_interiorWords_two 1 +
          (2 * x 1) • interiorCanonVec ex1Kernel_isPosDefKernelOn
            (FreeMonoid.of 0) (of_mem_interiorWords_two 0) 1 +
          (2 * x 2) • interiorCanonVec ex1Kernel_isPosDefKernelOn
            (FreeMonoid.of 1) (of_mem_interiorWords_two 1) 1 =
        ∑ j : Fin 3, x j • ex1CanonOrtho j := by
    rw [Fin.sum_univ_three]
    simp only [ex1CanonOrtho, smul_smul, mul_comm (x 1) 2, mul_comm (x 2) 2]
  rw [hsum]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.norm_sq_eq]
  have hterm (j : Fin 3) :
      ⟪x j • ex1CanonOrtho j, ∑ k : Fin 3, x k • ex1CanonOrtho k⟫_ℂ =
        ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [Submodule.coe_inner]
      simp only [Submodule.coe_smul]
      rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner,
        inner_ex1CanonOrtho_eq_ite j j, ite_eq_left rfl, mul_one,
        ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    · intro k _ hkj
      rw [Submodule.coe_inner]
      simp only [Submodule.coe_smul]
      rw [inner_smul_left, inner_smul_right, ← Submodule.coe_inner,
        inner_ex1CanonOrtho_eq_ite j k, ite_eq_right hkj.symm, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hinner :
      ⟪∑ j : Fin 3, x j • ex1CanonOrtho j, ∑ k : Fin 3, x k • ex1CanonOrtho k⟫_ℂ =
        ((∑ j : Fin 3, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    simp_rw [hterm, Complex.ofReal_sum]
  rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]

/-- Isometric linear embedding of $\mathbb{C}^3$ onto the level-$1$ Kolmogorov subspace
$H^{(1)}_{K}$ of `ex1Kernel`. -/
noncomputable def ex1InteriorIso :
    EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] interiorSpace ex1Kernel_isPosDefKernelOn where
  toFun x :=
    x 0 • interiorCanonVec ex1Kernel_isPosDefKernelOn 1 one_mem_interiorWords_two 1 +
      (2 * x 1) • interiorCanonVec ex1Kernel_isPosDefKernelOn
        (FreeMonoid.of 0) (of_mem_interiorWords_two 0) 1 +
      (2 * x 2) • interiorCanonVec ex1Kernel_isPosDefKernelOn
        (FreeMonoid.of 1) (of_mem_interiorWords_two 1) 1
  map_add' x y := by
    simp only [PiLp.add_apply, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    ring_nf
  norm_map' x := by exact ex1Interior_norm_eq x

theorem ex1InteriorIso_apply (x : EuclideanSpace ℂ (Fin 3)) :
    ex1InteriorIso x =
      x 0 • interiorCanonVec ex1Kernel_isPosDefKernelOn 1 one_mem_interiorWords_two 1 +
        (2 * x 1) • interiorCanonVec ex1Kernel_isPosDefKernelOn
          (FreeMonoid.of 0) (of_mem_interiorWords_two 0) 1 +
        (2 * x 2) • interiorCanonVec ex1Kernel_isPosDefKernelOn
          (FreeMonoid.of 1) (of_mem_interiorWords_two 1) 1 :=
  rfl

theorem ex1InteriorIso_apply_ex1Vec {α : FreeWord 2} (hα : α ∈ interiorWords 2 2) (u : ℂ) :
    ex1InteriorIso (u • ex1Vec α) = interiorCanonVec ex1Kernel_isPosDefKernelOn α hα u := by
  have hu : interiorCanonVec ex1Kernel_isPosDefKernelOn α hα u =
      u • interiorCanonVec ex1Kernel_isPosDefKernelOn α hα 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hu]
  rcases mem_interiorWords_two_iff.mp hα with rfl | rfl | rfl
  · simp [ex1InteriorIso_apply, ex1Basis_apply]
  · simp only [ex1InteriorIso_apply, ex1Vec_of_zero, PiLp.smul_apply, smul_eq_mul,
      ex1Basis_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_smul,
      show (2 : Fin 3) ≠ 1 by decide, add_zero, zero_add]
    rw [show (2 : ℂ) * (u * (1 / 2 * 1)) = u by ring]
  · simp only [ex1InteriorIso_apply, ex1Vec_of_one, PiLp.smul_apply, smul_eq_mul,
      ex1Basis_apply, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte, mul_zero,
      zero_smul, show (1 : Fin 3) ≠ 2 by decide, add_zero, zero_add]
    rw [show (2 : ℂ) * (u * (1 / 2 * 1)) = u by ring]

theorem ex1InteriorIso_surjective : Function.Surjective ex1InteriorIso := by
  let R : Submodule ℂ (interiorSpace ex1Kernel_isPosDefKernelOn) :=
    LinearMap.range ex1InteriorIso.toLinearMap
  have : FiniteDimensional ℂ R := LinearMap.finiteDimensional_range ex1InteriorIso.toLinearMap
  have hR_closed : IsClosed (R : Set (interiorSpace ex1Kernel_isPosDefKernelOn)) :=
    R.isClosed_of_finiteDimensional
  have hspan : interiorDenseSpan ex1Kernel_isPosDefKernelOn ≤ R := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    exact ⟨u • ex1Vec α, ex1InteriorIso_apply_ex1Vec hα u⟩
  have htop : ⊤ ≤ R := by
    rw [← interiorDenseSpan_topologicalClosure_eq_top ex1Kernel_isPosDefKernelOn]
    exact (interiorDenseSpan ex1Kernel_isPosDefKernelOn).topologicalClosure_minimal hspan hR_closed
  intro y
  exact htop trivial

/-- Isometric isomorphism $\mathbb{C}^3 \simeq_{\mathrm{li}} H^{(1)}_{K}$ for `ex1Kernel`. -/
noncomputable def ex1InteriorEquiv :
    EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] interiorSpace ex1Kernel_isPosDefKernelOn :=
  LinearIsometryEquiv.ofSurjective ex1InteriorIso ex1InteriorIso_surjective

@[simp]
theorem ex1InteriorEquiv_apply (x : EuclideanSpace ℂ (Fin 3)) :
    ex1InteriorEquiv x = ex1InteriorIso x :=
  rfl

theorem ex1InteriorEquiv_apply_ex1Vec {α : FreeWord 2} (hα : α ∈ interiorWords 2 2) (u : ℂ) :
    ex1InteriorEquiv (u • ex1Vec α) = interiorCanonVec ex1Kernel_isPosDefKernelOn α hα u :=
  ex1InteriorIso_apply_ex1Vec hα u

theorem ex1InteriorEquiv_symm_interiorCanonVec {α : FreeWord 2} (hα : α ∈ interiorWords 2 2)
    (u : ℂ) :
    ex1InteriorEquiv.symm (interiorCanonVec ex1Kernel_isPosDefKernelOn α hα u) =
      u • ex1Vec α := by
  rw [← ex1InteriorEquiv_apply_ex1Vec hα u, LinearIsometryEquiv.symm_apply_apply]

/-- Transport of `ex1Shift` from $\mathbb{C}^3$ to $H^{(1)}_{K}$ along `ex1InteriorEquiv`. -/
noncomputable def ex1InteriorShift (i : Fin 2) :
    interiorSpace ex1Kernel_isPosDefKernelOn →L[ℂ] interiorSpace ex1Kernel_isPosDefKernelOn :=
  ex1InteriorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L ex1Shift i ∘L
    ex1InteriorEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma ex1InteriorShift_def (i : Fin 2) :
    ex1InteriorShift i =
      ex1InteriorEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L ex1Shift i ∘L
        ex1InteriorEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
  rfl

theorem ex1InteriorShift_apply (i : Fin 2) (y : interiorSpace ex1Kernel_isPosDefKernelOn) :
    ex1InteriorShift i y = ex1InteriorEquiv (ex1Shift i (ex1InteriorEquiv.symm y)) :=
  rfl

theorem ex1InteriorShift_apply_canonVec {α : FreeWord 2} (hα : α ∈ interiorWords 2 2)
    (i : Fin 2) (u : ℂ) :
    ex1InteriorShift i (interiorCanonVec ex1Kernel_isPosDefKernelOn α hα u) =
      ex1InteriorEquiv (u • ex1Vec (α * FreeMonoid.of i)) := by
  rw [ex1InteriorShift_apply, ex1InteriorEquiv_symm_interiorCanonVec, map_smul,
    ex1Shift_apply_ex1Vec i hα]

/-- Explicit shift-consistency witness for `ex1Kernel` at level $2$. -/
theorem ex1_isShiftConsistentFor :
    IsShiftConsistentFor ex1Kernel_isPosDefKernelOn ex1InteriorShift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OperatorDilation.isColumnContraction_iff_sum_norm_sq_le]
    intro y
    have hsum :
        ∑ i : Fin 2, ‖ex1InteriorShift i y‖ ^ 2 =
          ∑ i : Fin 2, ‖ex1Shift i (ex1InteriorEquiv.symm y)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ex1InteriorShift_apply, ex1InteriorEquiv.norm_map]
    rw [hsum, ← ex1InteriorEquiv.symm.norm_map]
    exact (OperatorDilation.isColumnContraction_iff_sum_norm_sq_le ex1Shift).mp
      isColumnContraction_ex1Shift (ex1InteriorEquiv.symm y)
  · intro i α hα u
    rcases mem_doubleInteriorWords_two_iff.mp hα with rfl
    rw [ex1InteriorShift_apply_canonVec one_mem_interiorWords_two i u]
    simp_rw [one_mul]
    exact ex1InteriorEquiv_apply_ex1Vec (of_mem_interiorWords_two i) u
  · intro i α hα β hβ u v
    rw [ex1InteriorShift_apply_canonVec hβ i v, ← ex1InteriorEquiv_apply_ex1Vec hα u]
    change ⟪ex1InteriorEquiv (u • ex1Vec α),
        ex1InteriorEquiv (v • ex1Vec (β * FreeMonoid.of i))⟫_ℂ = _
    rw [ex1InteriorEquiv.inner_map_map, inner_smul_left, inner_smul_right, ex1Kernel_apply,
      RCLike.inner_apply']
    ring
  · intro i j α hα β hβ u v
    rw [ex1InteriorShift_apply_canonVec hα i u, ex1InteriorShift_apply_canonVec hβ j v]
    change ⟪ex1InteriorEquiv (u • ex1Vec (α * FreeMonoid.of i)),
        ex1InteriorEquiv (v • ex1Vec (β * FreeMonoid.of j))⟫_ℂ = _
    rw [ex1InteriorEquiv.inner_map_map, inner_smul_left, inner_smul_right, ex1Kernel_apply,
      RCLike.inner_apply']
    ring

/-- The level-$2$ boundary data of `ex1Kernel` are shift consistent. -/
theorem ex1_isShiftConsistent : IsShiftConsistent ex1Kernel_isPosDefKernelOn :=
  ⟨ex1InteriorShift, ex1_isShiftConsistentFor⟩

/-- `ex1Kernel` admits a global positive-definite interior extension with a Cuntz–Toeplitz
realization. -/
theorem ex1_exists_interiorExtension :
    ∃ Ktilde ∈ interiorExtensions ex1Kernel 2, HasCuntzToeplitzRealization Ktilde :=
  exists_interiorExtension_with_cuntzToeplitz (by decide) ex1Kernel_isPosDefKernelOn
    ex1Kernel_isShiftDominatedOn

/-- `ex1Kernel` admits a global positive-definite boundary extension with a Cuntz–Toeplitz
realization. -/
theorem ex1_exists_boundaryExtension :
    ∃ Ktilde ∈ boundaryExtensions ex1Kernel 2, HasCuntzToeplitzRealization Ktilde :=
  exists_boundaryExtension_with_cuntzToeplitz (by decide) ex1Kernel_isPosDefKernelOn
    ex1_isShiftConsistent

/-- Equality of graded subspaces $H^{(1)}_{K} = H^{(2)}_{K} = H_K$ for `ex1Kernel`. -/
theorem ex1_interiorSpace_eq_top : interiorSpace ex1Kernel_isPosDefKernelOn = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← canonVecSpan_topologicalClosure_eq_top ex1Kernel_isPosDefKernelOn]
  refine (canonVecSpan ex1Kernel_isPosDefKernelOn).topologicalClosure_minimal ?_
    (isClosed_interiorSpace ex1Kernel_isPosDefKernelOn)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨α, hα, u, rfl⟩
  have hlen : wordLength α ≤ 2 := mem_ballWords_iff.mp hα
  by_cases h1 : wordLength α ≤ 1
  · have hα_int : α ∈ interiorWords 2 2 := mem_interiorWords_iff.mpr (by omega)
    exact canonVec_mem_interiorSpace ex1Kernel_isPosDefKernelOn hα_int u
  · have h2 : 2 ≤ wordLength α := by omega
    have hzero : canonVec ex1Kernel_isPosDefKernelOn α hα u = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_canonVec, ex1Kernel_apply,
        ex1Vec_eq_zero_of_two_le h2, inner_zero_left, zero_mul, inner_zero_right]
    rw [hzero]
    exact (interiorSpace ex1Kernel_isPosDefKernelOn).zero_mem

end Example1

/-! ### Non-shift-consistent four-dimensional model (Example 4.3) -/

section Example2

/-- Standard orthonormal basis vector $e_j$ in $\mathbb{C}^4$. -/
noncomputable def ex2Basis (j : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  EuclideanSpace.single j (1 : ℂ)

lemma ex2Basis_def (j : Fin 4) :
    ex2Basis j = EuclideanSpace.single j (1 : ℂ) :=
  rfl

@[simp]
theorem ex2Basis_apply (j k : Fin 4) :
    ex2Basis j k = if k = j then 1 else 0 := by
  simp [ex2Basis_def, PiLp.single_apply]

@[simp]
theorem norm_ex2Basis (j : Fin 4) : ‖ex2Basis j‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 4)).norm_eq_one j

@[simp]
theorem inner_ex2Basis_left (j : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪ex2Basis j, x⟫_ℂ = x j := by
  rw [ex2Basis_def, EuclideanSpace.inner_single_left]
  simp

@[simp]
theorem inner_ex2Basis_right (j : Fin 4) (x : EuclideanSpace ℂ (Fin 4)) :
    ⟪x, ex2Basis j⟫_ℂ = conj (x j) := by
  rw [ex2Basis_def, EuclideanSpace.inner_single_right]
  simp

theorem inner_ex2Basis_self (j k : Fin 4) :
    ⟪ex2Basis j, ex2Basis k⟫_ℂ = if j = k then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 4)) j k

theorem inner_ex2Basis_ne {j k : Fin 4} (hjk : j ≠ k) :
    ⟪ex2Basis j, ex2Basis k⟫_ℂ = 0 :=
  Orthonormal.inner_eq_zero (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 4)) hjk

/-- Generating vector map $V : \mathbb{F}^{+}_{2} \to \mathbb{C}^4$ sending
$\emptyset \mapsto e_0$, $0 \mapsto \frac{1}{2} e_1$, $1 \mapsto \frac{1}{2} e_2$,
$0 \cdot 1 \mapsto \frac{1}{4} e_3$, and all other words to $0$. -/
noncomputable def ex2Vec (α : FreeWord 2) : EuclideanSpace ℂ (Fin 4) :=
  match α.toList with
  | [] => ex2Basis 0
  | [a] => if a = 0 then ((1 / 2 : ℂ)) • ex2Basis 1 else ((1 / 2 : ℂ)) • ex2Basis 2
  | [a, b] => if a = 0 ∧ b = 1 then ((1 / 4 : ℂ)) • ex2Basis 3 else 0
  | _ => 0

@[simp]
theorem ex2Vec_one : ex2Vec 1 = ex2Basis 0 := rfl

@[simp]
theorem ex2Vec_of_zero : ex2Vec (FreeMonoid.of 0) = ((1 / 2 : ℂ)) • ex2Basis 1 := rfl

@[simp]
theorem ex2Vec_of_one : ex2Vec (FreeMonoid.of 1) = ((1 / 2 : ℂ)) • ex2Basis 2 := rfl

@[simp]
theorem ex2Vec_of_zero_mul_of_one :
    ex2Vec (FreeMonoid.of 0 * FreeMonoid.of 1) = ((1 / 4 : ℂ)) • ex2Basis 3 := rfl

@[simp]
theorem ex2Vec_of_zero_mul_of_zero :
    ex2Vec (FreeMonoid.of 0 * FreeMonoid.of 0) = 0 := rfl

@[simp]
theorem ex2Vec_of_one_mul_of_zero :
    ex2Vec (FreeMonoid.of 1 * FreeMonoid.of 0) = 0 := rfl

@[simp]
theorem ex2Vec_of_one_mul_of_one :
    ex2Vec (FreeMonoid.of 1 * FreeMonoid.of 1) = 0 := rfl

theorem ex2Vec_eq_zero_of_three_le {α : FreeWord 2} (hα : 3 ≤ wordLength α) : ex2Vec α = 0 := by
  rcases hs : α.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · have : wordLength α = 0 := by rw [wordLength_def, hs, List.length_nil]
    omega
  · have : wordLength α = 1 := by rw [wordLength_def, hs, List.length_singleton]
    omega
  · have : wordLength α = 2 := by rw [wordLength_def, hs]; simp
    omega
  · simp [ex2Vec, hs]

private lemma ex2Vec_mul_of_zero (α : FreeWord 2) :
    ex2Vec (α * FreeMonoid.of 0) =
      @ite _ (α = 1) (Classical.propDecidable _) (((1 / 2 : ℂ)) • ex2Basis 1) 0 := by
  classical
  rcases hs : α.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have h1 : α = 1 := by ext1; exact hs
    subst h1
    simp
  · have hne : α ≠ 1 := by
      intro h
      rw [h] at hs
      simp at hs
    rw [ite_eq_right hne]
    simp [ex2Vec, hs]
  · have hne : α ≠ 1 := by
      intro h
      rw [h] at hs
      simp at hs
    rw [ite_eq_right hne]
    apply ex2Vec_eq_zero_of_three_le
    rw [wordLength_mul, wordLength_of, wordLength_def, hs]
    simp

private lemma ex2Vec_mul_of_one (α : FreeWord 2) :
    ex2Vec (α * FreeMonoid.of 1) =
      @ite _ (α = 1) (Classical.propDecidable _) (((1 / 2 : ℂ)) • ex2Basis 2)
        (@ite _ (α = FreeMonoid.of 0) (Classical.propDecidable _)
          (((1 / 4 : ℂ)) • ex2Basis 3) 0) := by
  classical
  rcases hs : α.toList with _ | ⟨a, _ | ⟨b, t⟩⟩
  · have h1 : α = 1 := by ext1; exact hs
    subst h1
    simp
  · have hne : α ≠ 1 := by
      intro h
      rw [h] at hs
      simp at hs
    rw [ite_eq_right hne]
    fin_cases a
    · have h0 : α = FreeMonoid.of 0 := by ext1; exact hs
      subst h0
      simp
    · have h0' : α ≠ FreeMonoid.of 0 := by
        intro h
        rw [h] at hs
        simp at hs
      rw [ite_eq_right h0']
      have h1 : α = FreeMonoid.of 1 := by ext1; exact hs
      subst h1
      simp
  · have hne1 : α ≠ 1 := by
      intro h
      rw [h] at hs
      simp at hs
    have hne0 : α ≠ FreeMonoid.of 0 := by
      intro h
      rw [h] at hs
      simp at hs
    rw [ite_eq_right hne1, ite_eq_right hne0]
    apply ex2Vec_eq_zero_of_three_le
    rw [wordLength_mul, wordLength_of, wordLength_def, hs]
    simp

/-- Scalar kernel $K(\alpha, \beta) = \langle V_{\alpha}, V_{\beta} \rangle_{\mathbb{C}^4} I$
on $\mathbb{F}^{+}_{2}$. -/
noncomputable def ex2Kernel (α β : FreeWord 2) : ℂ →L[ℂ] ℂ :=
  (⟪ex2Vec α, ex2Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ)

lemma ex2Kernel_def (α β : FreeWord 2) :
    ex2Kernel α β = (⟪ex2Vec α, ex2Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ) :=
  rfl

@[simp, grind =]
theorem ex2Kernel_apply (α β : FreeWord 2) (u : ℂ) :
    ex2Kernel α β u = ⟪ex2Vec α, ex2Vec β⟫_ℂ * u := by
  simp [ex2Kernel_def]

/-- `ex2Kernel` is globally positive definite on $\mathbb{F}^{+}_{2}$. -/
theorem ex2Kernel_isPosDefKernel : IsPosDefKernel ex2Kernel := by
  rw [isPosDefKernel_def]
  change IsPosDefKernelOn Set.univ fun α β : FreeWord 2 ↦
    (⟪ex2Vec α, ex2Vec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ)
  exact gramKernel_isPosDefKernel ex2Vec

/-- `ex2Kernel` is positive definite on the level-$2$ word ball $\Lambda_2$. -/
theorem ex2Kernel_isPosDefKernelOn : IsPosDefKernelOn (ballWords 2 2) ex2Kernel :=
  ex2Kernel_isPosDefKernel.isPosDefKernelOn (ballWords 2 2)

theorem ex2Kernel_one_one : ex2Kernel 1 1 = (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp

theorem ex2Kernel_of_zero_of_zero :
    ex2Kernel (FreeMonoid.of 0) (FreeMonoid.of 0) = (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [ex2Kernel_apply, ex2Vec_of_zero, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    mul_one, inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one,
    Complex.norm_two]
  norm_num

theorem ex2Kernel_of_one_of_one :
    ex2Kernel (FreeMonoid.of 1) (FreeMonoid.of 1) = (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [ex2Kernel_apply, ex2Vec_of_one, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one,
    mul_one, inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one,
    Complex.norm_two]
  norm_num

theorem ex2Kernel_of_zero_mul_of_one_self :
    ex2Kernel (FreeMonoid.of 0 * FreeMonoid.of 1) (FreeMonoid.of 0 * FreeMonoid.of 1) =
      (1 / 16 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [ex2Kernel_apply, ex2Vec_of_zero_mul_of_one, smul_apply, one_apply_eq_self, smul_eq_mul,
    mul_one, mul_one, inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div,
    norm_one]
  norm_num

theorem ex2Kernel_interior_of_zero_mul_of_one {α : FreeWord 2} (hα : α ∈ interiorWords 2 2) :
    ex2Kernel α (FreeMonoid.of 0 * FreeMonoid.of 1) = 0 := by
  rcases mem_interiorWords_two_iff.mp hα with rfl | rfl | rfl <;> ext
  · rw [ex2Kernel_apply, ex2Vec_one, ex2Vec_of_zero_mul_of_one, inner_smul_right,
      inner_ex2Basis_ne (by decide), mul_zero, zero_mul, zero_apply]
  · rw [ex2Kernel_apply, ex2Vec_of_zero, ex2Vec_of_zero_mul_of_one, inner_smul_left,
      inner_smul_right, inner_ex2Basis_ne (by decide), mul_zero, mul_zero, zero_mul, zero_apply]
  · rw [ex2Kernel_apply, ex2Vec_of_one, ex2Vec_of_zero_mul_of_one, inner_smul_left,
      inner_smul_right, inner_ex2Basis_ne (by decide), mul_zero, mul_zero, zero_mul, zero_apply]

theorem shiftedKernel_ex2Kernel_one_one :
    shiftedKernel ex2Kernel 1 1 = (1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [shiftedKernel_apply, Fin.sum_univ_two, one_mul, one_mul, ex2Kernel_of_zero_of_zero,
    ex2Kernel_of_one_of_one]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  norm_num

theorem shiftedKernel_ex2Kernel_of_zero_of_zero :
    shiftedKernel ex2Kernel (FreeMonoid.of 0) (FreeMonoid.of 0) =
      (1 / 16 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  ext
  rw [shiftedKernel_apply, Fin.sum_univ_two, ex2Kernel_apply, ex2Vec_of_zero_mul_of_zero,
    inner_zero_left, zero_mul, zero_add, ex2Kernel_of_zero_mul_of_one_self]

theorem shiftedKernel_ex2Kernel_of_one_of_one :
    shiftedKernel ex2Kernel (FreeMonoid.of 1) (FreeMonoid.of 1) = 0 := by
  ext
  simp [shiftedKernel_apply, Fin.sum_univ_two]

theorem shiftedKernel_ex2Kernel_of_zero_of_one :
    shiftedKernel ex2Kernel (FreeMonoid.of 0) (FreeMonoid.of 1) = 0 := by
  ext
  simp [shiftedKernel_apply, Fin.sum_univ_two]

theorem shiftedKernel_ex2Kernel_one_of_zero :
    shiftedKernel ex2Kernel 1 (FreeMonoid.of 0) = 0 := by
  ext
  rw [shiftedKernel_apply, Fin.sum_univ_two, one_mul, one_mul, ex2Kernel_apply, ex2Kernel_apply,
    ex2Vec_of_zero_mul_of_zero, inner_zero_right, zero_mul, zero_add, ex2Vec_of_one,
    ex2Vec_of_zero_mul_of_one, inner_smul_left, inner_smul_right, inner_ex2Basis_ne (by decide),
    mul_zero, mul_zero, zero_mul, zero_apply]

theorem shiftedKernel_ex2Kernel_one_of_one :
    shiftedKernel ex2Kernel 1 (FreeMonoid.of 1) = 0 := by
  ext
  simp [shiftedKernel_apply, Fin.sum_univ_two, one_mul]

/-- On $\Lambda_1 \times \Lambda_1$ ordered as `(1, of 0, of 1)`, `ex2Kernel` equals
$\mathrm{diag}(1, 1/4, 1/4)$. -/
theorem ex2Kernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦ ex2Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 : ℂ →L[ℂ] ℂ), (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ),
        (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [ex2Kernel_one_one, ex2Kernel_of_zero_of_zero, ex2Kernel_of_one_of_one,
      inner_smul_left, inner_smul_right]

/-- On $\Lambda_1 \times \Lambda_1$ ordered as `(1, of 0, of 1)`, `shiftedKernel ex2Kernel`
equals $\mathrm{diag}(1/2, 1/16, 0)$. -/
theorem shiftedKernel_ex2Kernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦ shiftedKernel ex2Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (1 / 16 : ℂ) • (1 : ℂ →L[ℂ] ℂ), 0] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [shiftedKernel_ex2Kernel_one_one, shiftedKernel_ex2Kernel_of_zero_of_zero,
      shiftedKernel_ex2Kernel_of_one_of_one, shiftedKernel_ex2Kernel_of_zero_of_one,
      shiftedKernel_ex2Kernel_one_of_zero, shiftedKernel_ex2Kernel_one_of_one,
      shiftedKernel_apply, Fin.sum_univ_two, inner_smul_left, inner_smul_right]

/-- On $\Lambda_1 \times \Lambda_1$, `ex2Kernel - shiftedKernel ex2Kernel` equals
$\mathrm{diag}(1/2, 3/16, 1/4)$. -/
theorem ex2Kernel_sub_shiftedKernel_matrix_eq_diagonal :
    Matrix.of (fun j k : Fin 3 ↦
        ex2Kernel (ex1Words j) (ex1Words k) - shiftedKernel ex2Kernel (ex1Words j) (ex1Words k)) =
      Matrix.diagonal ![(1 / 2 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (3 / 16 : ℂ) • (1 : ℂ →L[ℂ] ℂ),
        (1 / 4 : ℂ) • (1 : ℂ →L[ℂ] ℂ)] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [ex2Kernel_one_one, ex2Kernel_of_zero_of_zero, ex2Kernel_of_one_of_one,
      shiftedKernel_ex2Kernel_one_one, shiftedKernel_ex2Kernel_of_zero_of_zero,
      shiftedKernel_ex2Kernel_of_one_of_one, shiftedKernel_ex2Kernel_of_zero_of_one,
      shiftedKernel_ex2Kernel_one_of_zero, shiftedKernel_ex2Kernel_one_of_one,
      shiftedKernel_apply, Fin.sum_univ_two, inner_smul_left, inner_smul_right] <;>
    norm_num

private noncomputable def ex2DiffVec (α : FreeWord 2) : EuclideanSpace ℂ (Fin 4) :=
  match α.toList with
  | [] => ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ex2Basis 0
  | [a] =>
    if a = 0 then ((Real.sqrt (3 / 16) : ℝ) : ℂ) • ex2Basis 1
    else ((1 / 2 : ℂ)) • ex2Basis 2
  | [a, b] => if a = 0 ∧ b = 1 then ((1 / 4 : ℂ)) • ex2Basis 3 else 0
  | _ => 0

private lemma ex2Vec_eq_zero_of_not_mem {α : FreeWord 2}
    (h1 : α ≠ 1) (h0 : α ≠ FreeMonoid.of 0) (h2 : α ≠ FreeMonoid.of 1)
    (h01 : α ≠ FreeMonoid.of 0 * FreeMonoid.of 1) :
    ex2Vec α = 0 ∧ ex2DiffVec α = 0 := by
  rcases hs : α.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact absurd (by ext1; exact hs) h1
  · fin_cases a
    · exact absurd (by ext1; exact hs) h0
    · exact absurd (by ext1; exact hs) h2
  · fin_cases a <;> fin_cases b
    · simp [ex2Vec, ex2DiffVec, hs]
    · exact absurd (by ext1; exact hs) h01
    · simp [ex2Vec, ex2DiffVec, hs]
    · simp [ex2Vec, ex2DiffVec, hs]
  · simp [ex2Vec, ex2DiffVec, hs]

private lemma ex2DiffVec_of_zero :
    ex2DiffVec (FreeMonoid.of 0) = ((Real.sqrt (3 / 16) : ℝ) : ℂ) • ex2Basis 1 := by
  simp [ex2DiffVec]

private lemma ex2DiffVec_of_one :
    ex2DiffVec (FreeMonoid.of 1) = ((1 / 2 : ℂ)) • ex2Basis 2 := by
  simp [ex2DiffVec]

private lemma ex2DiffVec_of_zero_mul_of_one :
    ex2DiffVec (FreeMonoid.of 0 * FreeMonoid.of 1) = ((1 / 4 : ℂ)) • ex2Basis 3 := by
  simp [ex2DiffVec]

private lemma ex2DiffVec_one :
    ex2DiffVec 1 = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • ex2Basis 0 := by
  simp [ex2DiffVec]

private lemma inner_ex2DiffVec_one_one :
    ⟪ex2DiffVec 1, ex2DiffVec 1⟫_ℂ = (1 / 2 : ℂ) := by
  rw [ex2DiffVec_one, inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_cast
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma inner_ex2DiffVec_of_zero_of_zero :
    ⟪ex2DiffVec (FreeMonoid.of 0), ex2DiffVec (FreeMonoid.of 0)⟫_ℂ = (3 / 16 : ℂ) := by
  rw [ex2DiffVec_of_zero, inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  norm_cast
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma ex2Vec_of_zero_mul_of_one_mul (i : Fin 2) :
    ex2Vec (FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of i) = 0 :=
  ex2Vec_eq_zero_of_three_le (by simp)

private lemma ex2Kernel_sub_shiftedKernel_eq_gram (α β : FreeWord 2) :
    ex2Kernel α β - shiftedKernel ex2Kernel α β =
      (⟪ex2DiffVec α, ex2DiffVec β⟫_ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
  classical
  ext
  rw [sub_apply, ex2Kernel_apply, shiftedKernel_apply, Fin.sum_univ_two,
    ex2Kernel_apply, ex2Kernel_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
    mul_one, mul_one, mul_one, mul_one]
  by_cases hα1 : α = 1
  · subst hα1
    simp_rw [one_mul]
    by_cases hβ1 : β = 1
    · subst hβ1
      simp_rw [one_mul]
      rw [ex2Vec_one, ex2Vec_of_zero, ex2Vec_of_one, inner_ex2DiffVec_one_one]
      have h00 : ⟪ex2Basis 0, ex2Basis 0⟫_ℂ = 1 := by simp
      have h11 : ⟪((1 / 2 : ℂ)) • ex2Basis 1, ((1 / 2 : ℂ)) • ex2Basis 1⟫_ℂ = (1 / 4 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one,
          Complex.norm_two]
        norm_num
      have h22 : ⟪((1 / 2 : ℂ)) • ex2Basis 2, ((1 / 2 : ℂ)) • ex2Basis 2⟫_ℂ = (1 / 4 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one,
          Complex.norm_two]
        norm_num
      rw [h00, h11, h22]
      norm_num
    · by_cases hβ0 : β = FreeMonoid.of 0
      · subst hβ0
        simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_one, ex2DiffVec_of_zero,
          inner_smul_left, inner_smul_right]
      · by_cases hβ2 : β = FreeMonoid.of 1
        · subst hβ2
          simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_one, ex2DiffVec_of_one,
            ite_eq_right hβ0, inner_smul_left, inner_smul_right]
        · by_cases hβ01 : β = FreeMonoid.of 0 * FreeMonoid.of 1
          · subst hβ01
            simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_one,
              ex2DiffVec_of_zero_mul_of_one, inner_smul_left, inner_smul_right]
          · obtain ⟨hv, hd⟩ := ex2Vec_eq_zero_of_not_mem hβ1 hβ0 hβ2 hβ01
            simp [hv, hd, ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ite_eq_right hβ1,
              ite_eq_right hβ0]
  · by_cases hα0 : α = FreeMonoid.of 0
    · subst hα0
      by_cases hβ1 : β = 1
      · subst hβ1
        simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_one, ex2DiffVec_of_zero,
          inner_smul_left, inner_smul_right]
      · by_cases hβ0 : β = FreeMonoid.of 0
        · subst hβ0
          rw [ex2Vec_of_zero, ex2Vec_of_zero_mul_of_zero, ex2Vec_of_zero_mul_of_one,
            inner_zero_left, zero_add, inner_ex2DiffVec_of_zero_of_zero]
          have h11 : ⟪((1 / 2 : ℂ)) • ex2Basis 1, ((1 / 2 : ℂ)) • ex2Basis 1⟫_ℂ = (1 / 4 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one,
              Complex.norm_two]
            norm_num
          have h33 : ⟪((1 / 4 : ℂ)) • ex2Basis 3, ((1 / 4 : ℂ)) • ex2Basis 3⟫_ℂ =
              (1 / 16 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, norm_smul, norm_ex2Basis, mul_one, norm_div, norm_one]
            norm_num
          rw [h11, h33]
          norm_num
        · by_cases hβ2 : β = FreeMonoid.of 1
          · subst hβ2
            simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_of_zero, ex2DiffVec_of_one,
              ite_eq_right hβ0, inner_smul_left, inner_smul_right]
          · by_cases hβ01 : β = FreeMonoid.of 0 * FreeMonoid.of 1
            · subst hβ01
              simp [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ex2DiffVec_of_zero,
                ex2DiffVec_of_zero_mul_of_one, inner_smul_left, inner_smul_right]
            · obtain ⟨hv, hd⟩ := ex2Vec_eq_zero_of_not_mem hβ1 hβ0 hβ2 hβ01
              simp [hv, hd, ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ite_eq_right hβ1,
                ite_eq_right hβ0]
    · by_cases hα2 : α = FreeMonoid.of 1
      · subst hα2
        rw [ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ite_eq_right hα1, ite_eq_right hα1,
          ite_eq_right hα0]
        by_cases hβ1 : β = 1
        · subst hβ1
          simp [ex2DiffVec_one, ex2DiffVec_of_one, inner_smul_left, inner_smul_right]
        · by_cases hβ0 : β = FreeMonoid.of 0
          · subst hβ0
            simp [ex2DiffVec_of_one, ex2DiffVec_of_zero, inner_smul_left, inner_smul_right]
          · by_cases hβ2 : β = FreeMonoid.of 1
            · subst hβ2
              rw [ex2Vec_of_one, ex2DiffVec_of_one, inner_zero_left, inner_zero_left, add_zero,
                sub_zero]
            · by_cases hβ01 : β = FreeMonoid.of 0 * FreeMonoid.of 1
              · subst hβ01
                simp [ex2DiffVec_of_one, ex2DiffVec_of_zero_mul_of_one, inner_smul_left,
                  inner_smul_right]
              · obtain ⟨hv, hd⟩ := ex2Vec_eq_zero_of_not_mem hβ1 hβ0 hβ2 hβ01
                simp [hv, hd]
      · by_cases hα01 : α = FreeMonoid.of 0 * FreeMonoid.of 1
        · subst hα01
          rw [ex2Vec_of_zero_mul_of_one, ex2Vec_of_zero_mul_of_one_mul 0,
            ex2Vec_of_zero_mul_of_one_mul 1]
          by_cases hβ1 : β = 1
          · subst hβ1
            simp [ex2DiffVec_one, ex2DiffVec_of_zero_mul_of_one, inner_smul_left, inner_smul_right]
          · by_cases hβ0 : β = FreeMonoid.of 0
            · subst hβ0
              simp [ex2DiffVec_of_zero_mul_of_one, ex2DiffVec_of_zero, inner_smul_left,
                inner_smul_right]
            · by_cases hβ2 : β = FreeMonoid.of 1
              · subst hβ2
                simp [ex2DiffVec_of_zero_mul_of_one, ex2DiffVec_of_one, inner_smul_left,
                  inner_smul_right]
              · by_cases hβ01 : β = FreeMonoid.of 0 * FreeMonoid.of 1
                · subst hβ01
                  rw [ex2Vec_of_zero_mul_of_one, ex2DiffVec_of_zero_mul_of_one, inner_zero_left,
                    inner_zero_left, add_zero, sub_zero]
                · obtain ⟨hv, hd⟩ := ex2Vec_eq_zero_of_not_mem hβ1 hβ0 hβ2 hβ01
                  simp [hv, hd]
        · obtain ⟨hv, hd⟩ := ex2Vec_eq_zero_of_not_mem hα1 hα0 hα2 hα01
          rw [hv, hd, ex2Vec_mul_of_zero, ex2Vec_mul_of_one, ite_eq_right hα1, ite_eq_right hα1,
            ite_eq_right hα0]
          simp

/-- `ex2Kernel` satisfies global shift dominance $K_{\Sigma} \le K$ on $\mathbb{F}^{+}_{2}$. -/
theorem ex2Kernel_isShiftDominatedOn_univ : IsShiftDominatedOn Set.univ ex2Kernel := by
  intro m α hα u
  have hpos := gramKernel_isPosDefKernel ex2DiffVec m α hα u
  refine le_of_le_of_eq hpos ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [ex2Kernel_sub_shiftedKernel_eq_gram (α j) (α k)]

/-- `ex2Kernel` satisfies one-step shift dominance $K_{\Sigma} \le K$ on $\Lambda_1$. -/
theorem ex2Kernel_isShiftDominatedOn : IsShiftDominatedOn (interiorWords 2 2) ex2Kernel :=
  ex2Kernel_isShiftDominatedOn_univ.mono (Set.subset_univ _)

/-- `ex2Kernel` admits a global positive-definite interior extension with a Cuntz–Toeplitz
realization. -/
theorem ex2_exists_interiorExtension :
    ∃ Ktilde ∈ interiorExtensions ex2Kernel 2, HasCuntzToeplitzRealization Ktilde :=
  exists_interiorExtension_with_cuntzToeplitz (by decide) ex2Kernel_isPosDefKernelOn
    ex2Kernel_isShiftDominatedOn

/-- The level-$2$ boundary data of `ex2Kernel` fail shift consistency: the interior–boundary
pairing forces $T_1 (V_0(1)) = 0$, whereas the boundary–boundary pairing requires
$\|T_1 (V_0(1))\|^2 = 1/16$. -/
theorem ex2_not_isShiftConsistent : ¬ IsShiftConsistent ex2Kernel_isPosDefKernelOn := by
  rintro ⟨T, _, _, hT_ib, hT_bb⟩
  have h0_int : FreeMonoid.of (0 : Fin 2) ∈ interiorWords 2 2 := of_mem_interiorWords_two 0
  have hT10_zero :
      T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1) = 0 := by
    refine eq_zero_of_inner_interiorCanonVec_eq_zero' ex2Kernel_isPosDefKernelOn fun α hα u ↦ ?_
    rw [hT_ib 1 α hα (FreeMonoid.of 0) h0_int u 1, ex2Kernel_interior_of_zero_mul_of_one hα,
      zero_apply, inner_zero_right]
  have hnorm_zero :
      ‖T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1)‖ ^ 2 = 0 := by
    rw [hT10_zero, norm_zero, sq, mul_zero]
  have hnorm_pos :
      ((‖T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1)‖ ^ 2 :
        ℝ) : ℂ) = 1 / 16 := by
    have hbb := hT_bb 1 1 (FreeMonoid.of 0) h0_int (FreeMonoid.of 0) h0_int 1 1
    rw [ex2Kernel_of_zero_mul_of_one_self] at hbb
    have hinner :
        ⟪(T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1) :
            KolmogorovSpace ex2Kernel_isPosDefKernelOn),
          (T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1) :
            KolmogorovSpace ex2Kernel_isPosDefKernelOn)⟫_ℂ =
          ((‖T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1)‖ ^ 2 :
            ℝ) : ℂ) := by
      change ⟪T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1),
          T 1 (interiorCanonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0) h0_int 1)⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hinner] at hbb
    simpa using hbb
  rw [hnorm_zero, Complex.ofReal_zero] at hnorm_pos
  norm_num at hnorm_pos

/-- The boundary canonical vector $V_{0 \cdot 1}(1)$ in `ex2Kernel` does not belong to the
interior subspace $H^{(1)}_{K}$. -/
theorem ex2_canonVec_not_mem_interiorSpace :
    canonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0 * FreeMonoid.of 1)
      (of_mul_of_mem_ballWords_two 0 1) (1 : ℂ) ∉ interiorSpace ex2Kernel_isPosDefKernelOn := by
  let v12 : KolmogorovSpace ex2Kernel_isPosDefKernelOn :=
    canonVec ex2Kernel_isPosDefKernelOn (FreeMonoid.of 0 * FreeMonoid.of 1)
      (of_mul_of_mem_ballWords_two 0 1) (1 : ℂ)
  intro hmem
  let Z : Submodule ℂ (KolmogorovSpace ex2Kernel_isPosDefKernelOn) :=
    { carrier := { y | ⟪y, v12⟫_ℂ = 0 }
      zero_mem' := inner_zero_left _
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, inner_add_left] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, inner_smul_left] at ha ⊢
        rw [ha, mul_zero] }
  have hle_span : interiorSpan ex2Kernel_isPosDefKernelOn ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, u, rfl⟩
    change ⟪canonVec ex2Kernel_isPosDefKernelOn α (interiorWords_subset_ballWords 2 2 hα) u,
      v12⟫_ℂ = 0
    dsimp only [v12]
    rw [inner_canonVec, ex2Kernel_interior_of_zero_mul_of_one hα, zero_apply, inner_zero_right]
  have hZ : IsClosed (Z : Set (KolmogorovSpace ex2Kernel_isPosDefKernelOn)) :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hle : interiorSpace ex2Kernel_isPosDefKernelOn ≤ Z :=
    (interiorSpan ex2Kernel_isPosDefKernelOn).topologicalClosure_minimal hle_span hZ
  have hzero : ⟪v12, v12⟫_ℂ = 0 := hle hmem
  have hpos : ⟪v12, v12⟫_ℂ = (1 / 16 : ℂ) := by
    dsimp only [v12]
    rw [inner_canonVec, ex2Kernel_of_zero_mul_of_one_self]
    simp
  rw [hpos] at hzero
  norm_num at hzero

/-- Strict inclusion $H^{(1)}_{K} \subsetneq H^{(2)}_{K}$ for `ex2Kernel`. -/
theorem ex2_interiorSpace_lt_top : interiorSpace ex2Kernel_isPosDefKernelOn < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ex2_canonVec_not_mem_interiorSpace ?_
  rw [htop]
  trivial

/-- `ex2Kernel` itself lies in $E_{\mathrm{bd}}(K)$, demonstrating that shift consistency is
sufficient but not necessary for the existence of a boundary extension. -/
theorem ex2Kernel_mem_boundaryExtensions : ex2Kernel ∈ boundaryExtensions ex2Kernel 2 := by
  rw [mem_boundaryExtensions_iff, isBoundaryExtension_iff]
  exact ⟨ex2Kernel_isPosDefKernel, fun _ _ _ _ ↦ rfl, ex2Kernel_isShiftDominatedOn_univ⟩

end Example2

end Papers.arxiv_2510_10935
