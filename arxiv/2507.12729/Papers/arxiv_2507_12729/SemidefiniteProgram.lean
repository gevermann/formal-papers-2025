module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2507_12729.SemidefiniteBasics
public import Papers.arxiv_2507_12729.TensorSVD

import Mathlib.Algebra.Order.Star.Real

/-!
# $\star_M$-PSD Square Roots and $M$-Semidefinite Programming

Formalization of the $\star_M$-positive semidefinite square root factorization and
$M$-semidefinite programming ($M$-SDP) from `main.tex`
(`arXiv:2507.12729v1`, Section `\label{sec:SemidefiniteTensors}`), verified under standard Lean
axioms.

## Main declarations and source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section
  `\label{sec:SemidefiniteTensors}`):
  * $\star_M$-PSD square root (`\label{prop:square_root}`):
    `kronMatRep_starMProd_starMConjTranspose`, `isStarMPSD_starMProd_starMConjTranspose`,
    `isStarMPSD_starMConjTranspose_starMProd`, `isStarMPSD_iff_exists_starMProd_starMRank`,
    `IsStarMHermitian.forall_nonneg_iff_exists_starMProd_starMRank`,
    `IsStarMHermitian.isStarMPSD_iff_exists_starMProd_starMRank`.
  * $M$-SDP and matrix/LP/block-diagonal reductions (`\label{eq:PMSDP}`):
    `msdpFeasibleSet`, `IsMSDPOptimal`, `matrixSDPFeasibleSet`, `IsMatrixSDPOptimal`,
    `mem_msdpFeasibleSet_one_fin_one_iff`, `isMSDPOptimal_one_fin_one_iff`,
    `isStarMPSD_one_fin_one_dim_iff`, `mem_msdpFeasibleSet_one_fin_one_dim_iff`,
    `isMSDPOptimal_one_fin_one_dim_iff`, `mem_msdpFeasibleSet_iff_bdiag`,
    `isMSDPOptimal_iff_isMatrixSDPOptimal_bdiag`.
  * Independent slice decomposition (`\label{prop:MSDP_block_variable}`):
    `mem_msdpFeasibleSet_iff_forall_slice`, `tensorInner_eq_sum_trace_mode3Prod_frontalSlice`,
    `msdp_optimal_of_slice_matrixSDP_optimal`, `isMSDPOptimal_iff_forall_slice_matrixSDP_optimal`.
  * Feasible region dependence on $M$ (`\label{ex:FeasibleRegions}`,
    `\label{fig:FeasibleRegions}`): `feasibleRegionTensor`,
    `isStarMPSD_one_feasibleRegionTensor_iff`, `isStarMPSD_one_feasibleRegionTensor_iff_disk`,
    `frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_zero`,
    `frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_one`,
    `isStarMPSD_hadamard2_feasibleRegionTensor_iff`, `feasibleRegionTensor_nonvacuity`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

/-! ### 1. $\star_M$-PSD Square Root Factorization (`prop:square_root`) -/

section SquareRoot

private lemma isUnit_of_mem_orthogonalGroup {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

/-- Matrix representative factorization of $\mathcal{B} \star_M \mathcal{B}^\top$ as
$(I_n \otimes M^\top)\,\mathrm{mat}_M(\mathcal{B})\,\mathrm{mat}_M(\mathcal{B})^\top\,
(I_n \otimes M)$ for $M \in \mathrm{O}_{n_3}(\mathbb{R})$. -/
theorem kronMatRep_starMProd_starMConjTranspose {n m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B : Fin n → Fin m → Fin n₃ → ℝ) :
    kronMatRep M (starMProd M B (starMConjTranspose M B)) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Mᵀ) * (matM M B * (matM M B)ᵀ) *
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M) := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  rw [kronMatRep_eq_transpose_real hM, matM_starMProd hunit, matM_starMConjTranspose hunit,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and any tensor
$\mathcal{B} \in \mathbb{R}^{n \times m \times n_3}$, the product
$\mathcal{B} \star_M \mathcal{B}^\top$ is $\star_M$-positive semidefinite. -/
theorem isStarMPSD_starMProd_starMConjTranspose {n m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B : Fin n → Fin m → Fin n₃ → ℝ) :
    IsStarMPSD M (starMProd M B (starMConjTranspose M B)) := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  rw [isStarMPSD_iff_posSemidef_kronMatRep hM, kronMatRep_starMProd hunit,
    kronMatRep_starMConjTranspose_real hM, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (kronMatRep M B)

/-- Dual Gram $\star_M$-PSD property: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and any tensor
$\mathcal{B} \in \mathbb{R}^{m \times n \times n_3}$, the product
$\mathcal{B}^\top \star_M \mathcal{B}$ is $\star_M$-positive semidefinite. -/
theorem isStarMPSD_starMConjTranspose_starMProd {m n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B : Fin m → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M (starMProd M (starMConjTranspose M B) B) := by
  simpa only [starMConjTranspose_starMConjTranspose (isUnit_of_mem_orthogonalGroup hM) B] using
    isStarMPSD_starMProd_starMConjTranspose hM (starMConjTranspose M B)

/-- Left $\star_M$-multiplication by a $\star_M$-orthogonal tensor preserves the real tensor
inner product. -/
theorem tensorInner_starMUnitary_left {n m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {U : Fin n → Fin n → Fin n₃ → ℝ} (hU : IsStarMUnitary M U)
    (X Y : Fin n → Fin m → Fin n₃ → ℝ) :
    tensorInner (starMProd M U X) (starMProd M U Y) = tensorInner X Y := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  rw [← tensorInner_mode3Prod_orthogonal hM (starMProd M U X) (starMProd M U Y),
    ← tensorInner_mode3Prod_orthogonal hM X Y, mode3Prod_starMProd hunit U X,
    mode3Prod_starMProd hunit U Y, tensorInner_eq_sum_frontalSlice,
    tensorInner_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUk : (frontalSlice (mode3Prod U M) k)ᴴ * frontalSlice (mode3Prod U M) k = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp ((isStarMUnitary_iff_frontalSlice hunit U).mp hU k)
  rw [frontalSlice_faceProd, frontalSlice_faceProd, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (frontalSlice (mode3Prod U M) k)ᴴ, hUk, Matrix.one_mul]

private lemma isStarMPSD_fdiagonal_of_svd {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A U S : Fin n → Fin n → Fin n₃ → ℝ} (hA : IsStarMPSD M A)
    (hU : IsStarMUnitary M U) (hS : IsFDiagonal S)
    (hEq : A = starMProd M (starMProd M U S) (starMConjTranspose M U)) :
    IsStarMPSD M S := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  rw [isStarMPSD_iff]
  refine ⟨hS.isStarMHermitian_real hunit, fun X ↦ ?_⟩
  have hrhs : starMProd M A (starMProd M U X) = starMProd M U (starMProd M S X) := by
    rw [hEq, starMProd_assoc hunit, starMProd_assoc hunit U S,
      ← starMProd_assoc hunit (starMConjTranspose M U) U X, hU.1, starMProd_starMId_left hunit]
  have hquad := hA.nonneg (starMProd M U X)
  rwa [hrhs, tensorInner_starMUnitary_left hM hU] at hquad

/-- $\star_M$-PSD square root characterization: for $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and
$\mathcal{A} \in \mathbb{R}_M^{n \times n}$, $\mathcal{A}$ is $\star_M$-PSD if and only if
$\mathcal{A} = \mathcal{B} \star_M \mathcal{B}^\top$ for some tensor
$\mathcal{B} \in \mathbb{R}_M^{n \times r}$ with $r = \mathrm{rank}_{\star_M}(\mathcal{A})$. -/
theorem isStarMPSD_iff_exists_starMProd_starMRank {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMPSD M A ↔
      ∃ B : Fin n → Fin (starMRank M A) → Fin n₃ → ℝ,
        A = starMProd M B (starMConjTranspose M B) := by
  have hunit := isUnit_of_mem_orthogonalGroup hM
  constructor
  · intro hA
    obtain ⟨U, S, hU, hS, hOrd, hEq, _⟩ := exists_starMSVD_of_slicewise_posSemidef hM
      ((isStarMPSD_iff_forall_posSemidef_frontalSlice hM A).mp hA)
    choose d hd using (isStarMPSD_iff_forall_isSquare_of_isFDiagonal hM hS).mp
      (isStarMPSD_fdiagonal_of_svd hM hA hU hS hEq)
    let D : Fin n → Fin (starMRank M A) → Fin n₃ → ℝ :=
      fun i j k ↦ if (i : ℕ) = (j : ℕ) then (d i).toTube 0 0 k else 0
    have hD_tube (i : Fin n) (j : Fin (starMRank M A)) :
        tubeOf D i j = if (i : ℕ) = (j : ℕ) then (d i).toTube else 0 := by
      by_cases hij : (i : ℕ) = (j : ℕ) <;> ext a b k
      · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp [D, hij]
      · simp [D, hij]
    have hS_fact : S = starMProd M D (starMConjTranspose M D) := by
      ext i₁ i₂ k
      have htube : tubeOf S i₁ i₂ = tubeOf (starMProd M D (starMConjTranspose M D)) i₁ i₂ := by
        rw [tubeOf_starMProd, starMConjTranspose_real_eq hunit D]
        simp_rw [show ∀ j : Fin (starMRank M A),
          tubeOf (fun a b s ↦ D b a s) j i₂ = tubeOf D i₂ j from fun _ ↦ rfl]
        by_cases hi : i₁ = i₂
        · subst hi
          by_cases hlt : (i₁ : ℕ) < starMRank M A
          · let j₀ : Fin (starMRank M A) := ⟨i₁.1, hlt⟩
            rw [Finset.sum_eq_single j₀]
            · rw [hD_tube i₁ j₀, ite_eq_left rfl]
              simpa only [toTube_mul, coe_orthogonalToGL] using congrArg TubeAlg.toTube (hd i₁)
            · intro j _ hj
              rw [hD_tube i₁ j, ite_eq_right (fun h ↦ hj (Fin.ext h.symm)), tubeStarM_zero_left]
            · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
          · have hrank := hOrd.tubeOf_ne_zero_iff_lt_starMRank hunit ⟨i₁.1, lt_min i₁.2 i₁.2⟩
            have hcast : Fin.castLE (min_le_left n n) ⟨i₁.1, lt_min i₁.2 i₁.2⟩ = i₁ := Fin.ext rfl
            rw [hcast] at hrank
            rw [not_not.mp (mt hrank.mp hlt)]
            exact (Finset.sum_eq_zero fun j _ ↦ by
              have hij : (i₁ : ℕ) ≠ (j : ℕ) := fun h ↦ hlt (h ▸ j.2)
              rw [hD_tube i₁ j, ite_eq_right hij, tubeStarM_zero_left]).symm
        · rw [show tubeOf S i₁ i₂ = 0 by ext a b s; exact hS i₁ i₂ s (Fin.val_ne_of_ne hi)]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases h1 : (i₁ : ℕ) = (j : ℕ)
          · rw [hD_tube i₂ j, ite_eq_right (fun e ↦ hi (Fin.ext (h1.trans e.symm))),
              tubeStarM_zero_right]
          · rw [hD_tube i₁ j, ite_eq_right h1, tubeStarM_zero_left]
      exact congrFun (congrFun (congrFun htube 0) 0) k
    refine ⟨starMProd M U D, ?_⟩
    rw [starMConjTranspose_starMProd hunit U D, ← starMProd_assoc hunit,
      starMProd_assoc hunit U D, ← hS_fact, hEq]
  · rintro ⟨B, hB⟩; rw [hB]; exact isStarMPSD_starMProd_starMConjTranspose hM B

/-- Quadratic-form $\star_M$-PSD square root characterization for a $\star_M$-symmetric tensor:
nonnegativity of $\langle \mathcal{X}, \mathcal{A} \star_M \mathcal{X} \rangle$ holds if and only
if $\mathcal{A} = \mathcal{B} \star_M \mathcal{B}^\top$ for some
$\mathcal{B} \in \mathbb{R}_M^{n \times r}$ with $r = \mathrm{rank}_{\star_M}(\mathcal{A})$. -/
theorem IsStarMHermitian.forall_nonneg_iff_exists_starMProd_starMRank {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hSymm : IsStarMHermitian M A) :
    (∀ X : Fin n → Fin 1 → Fin n₃ → ℝ, 0 ≤ tensorInner X (starMProd M A X)) ↔
      ∃ B : Fin n → Fin (starMRank M A) → Fin n₃ → ℝ,
        A = starMProd M B (starMConjTranspose M B) := by
  rw [← isStarMPSD_iff_exists_starMProd_starMRank hM A, isStarMPSD_iff]
  exact ⟨fun h ↦ ⟨hSymm, h⟩, And.right⟩

/-- For $M \in \mathrm{O}_{n_3}(\mathbb{R})$ and a $\star_M$-symmetric tensor
$\mathcal{A} \in \mathbb{R}_M^{n \times n}$, $\mathcal{A}$ is $\star_M$-PSD if and only if
$\mathcal{A} = \mathcal{B} \star_M \mathcal{B}^\top$ for some
$\mathcal{B} \in \mathbb{R}_M^{n \times r}$ with $r = \mathrm{rank}_{\star_M}(\mathcal{A})$. -/
theorem IsStarMHermitian.isStarMPSD_iff_exists_starMProd_starMRank {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n → Fin n → Fin n₃ → ℝ} (hSymm : IsStarMHermitian M A) :
    IsStarMPSD M A ↔
      ∃ B : Fin n → Fin (starMRank M A) → Fin n₃ → ℝ,
        A = starMProd M B (starMConjTranspose M B) := by
  rw [isStarMPSD_iff, ← hSymm.forall_nonneg_iff_exists_starMProd_starMRank hM]
  exact ⟨And.right, fun h ↦ ⟨hSymm, h⟩⟩

end SquareRoot

/-! ### 2. $M$-Semidefinite Programming (`eq:PMSDP`) and Classical Reductions -/

section MSDP

/-- Feasible region of an $M$-semidefinite program:
$\{\mathcal{X} \in \mathrm{PSD}_M^n \mid \forall \ell,\ \langle \mathcal{A}^{(\ell)},
\mathcal{X} \rangle = b^{(\ell)}\}$. -/
def msdpFeasibleSet {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) : Set (Fin n → Fin n → Fin n₃ → ℝ) :=
  {X | IsStarMPSD M X ∧ ∀ ℓ : ι, tensorInner (A ℓ) X = b ℓ}

theorem msdpFeasibleSet_def {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) :
    msdpFeasibleSet M A b = {X | IsStarMPSD M X ∧ ∀ ℓ : ι, tensorInner (A ℓ) X = b ℓ} := by rfl

@[simp, grind =]
theorem mem_msdpFeasibleSet_iff {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    X ∈ msdpFeasibleSet M A b ↔ IsStarMPSD M X ∧ ∀ ℓ : ι, tensorInner (A ℓ) X = b ℓ := by rfl

/-- The feasible set of any $M$-semidefinite program is convex. -/
theorem convex_msdpFeasibleSet {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) : Convex ℝ (msdpFeasibleSet M A b) := by
  intro X hX Y hY u v hu hv huv
  rw [mem_msdpFeasibleSet_iff] at hX hY ⊢
  refine ⟨convex_setOf_isStarMPSD M hX.1 hY.1 hu hv huv, fun ℓ ↦ ?_⟩
  rw [tensorInner_add_right, tensorInner_smul_right, tensorInner_smul_right, hX.2 ℓ, hY.2 ℓ,
    ← add_mul, huv, one_mul]

/-- Optimality predicate for an $M$-semidefinite program maximizing
$\langle \mathcal{C}, \mathcal{X} \rangle$ over `msdpFeasibleSet M A b`. -/
def IsMSDPOptimal {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ) (A : ι → Fin n → Fin n → Fin n₃ → ℝ)
    (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) : Prop :=
  X ∈ msdpFeasibleSet M A b ∧ ∀ Y ∈ msdpFeasibleSet M A b, tensorInner C Y ≤ tensorInner C X

theorem isMSDPOptimal_def {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ) (A : ι → Fin n → Fin n → Fin n₃ → ℝ)
    (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    IsMSDPOptimal M C A b X =
      (X ∈ msdpFeasibleSet M A b ∧
        ∀ Y ∈ msdpFeasibleSet M A b, tensorInner C Y ≤ tensorInner C X) := by rfl

@[simp, grind =]
theorem isMSDPOptimal_iff {ι : Type*} {n n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ) (A : ι → Fin n → Fin n → Fin n₃ → ℝ)
    (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    IsMSDPOptimal M C A b X ↔
      X ∈ msdpFeasibleSet M A b ∧
        ∀ Y ∈ msdpFeasibleSet M A b, tensorInner C Y ≤ tensorInner C X := by rfl

/-- Characterization of $M$-SDP optimality via `IsGreatest` on the image of the feasible set
under `tensorInner C`. -/
theorem isMSDPOptimal_iff_mem_and_isGreatest {ι : Type*} {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) ℝ) (C : Fin n → Fin n → Fin n₃ → ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    IsMSDPOptimal M C A b X ↔
      X ∈ msdpFeasibleSet M A b ∧
        IsGreatest (tensorInner C '' msdpFeasibleSet M A b) (tensorInner C X) := by
  rw [isMSDPOptimal_iff]
  exact and_congr_right fun hX ↦
    ⟨fun hle ↦ ⟨⟨X, hX, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hle Y hY⟩,
      fun ⟨_, hub⟩ Y hY ↦ hub ⟨Y, hY, rfl⟩⟩

theorem IsMSDPOptimal.isGreatest {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} {C : Fin n → Fin n → Fin n₃ → ℝ}
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} {b : ι → ℝ}
    {X : Fin n → Fin n → Fin n₃ → ℝ} (hOpt : IsMSDPOptimal M C A b X) :
    IsGreatest (tensorInner C '' msdpFeasibleSet M A b) (tensorInner C X) :=
  ((isMSDPOptimal_iff_mem_and_isGreatest M C A b X).mp hOpt).2

/-- Feasible region of a standard real matrix semidefinite program:
$\{X \succeq 0 \mid \forall \ell,\ \mathrm{tr}(A_\ell^\top X) = b_\ell\}$. -/
def matrixSDPFeasibleSet {ι σ : Type*} [Fintype σ]
    (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) : Set (Matrix σ σ ℝ) :=
  {X | X.PosSemidef ∧ ∀ ℓ : ι, ((A ℓ)ᵀ * X).trace = b ℓ}

theorem matrixSDPFeasibleSet_def {ι σ : Type*} [Fintype σ]
    (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) :
    matrixSDPFeasibleSet A b = {X | X.PosSemidef ∧ ∀ ℓ : ι, ((A ℓ)ᵀ * X).trace = b ℓ} := by rfl

@[simp, grind =]
theorem mem_matrixSDPFeasibleSet_iff {ι σ : Type*} [Fintype σ]
    (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) (X : Matrix σ σ ℝ) :
    X ∈ matrixSDPFeasibleSet A b ↔ X.PosSemidef ∧ ∀ ℓ : ι, ((A ℓ)ᵀ * X).trace = b ℓ := by rfl

/-- Optimality predicate for a standard real matrix semidefinite program maximizing
$\mathrm{tr}(C^\top X)$ over `matrixSDPFeasibleSet A b`. -/
def IsMatrixSDPOptimal {ι σ : Type*} [Fintype σ]
    (C : Matrix σ σ ℝ) (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) (X : Matrix σ σ ℝ) : Prop :=
  X ∈ matrixSDPFeasibleSet A b ∧ ∀ Y ∈ matrixSDPFeasibleSet A b, (Cᵀ * Y).trace ≤ (Cᵀ * X).trace

theorem isMatrixSDPOptimal_def {ι σ : Type*} [Fintype σ]
    (C : Matrix σ σ ℝ) (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) (X : Matrix σ σ ℝ) :
    IsMatrixSDPOptimal C A b X =
      (X ∈ matrixSDPFeasibleSet A b ∧
        ∀ Y ∈ matrixSDPFeasibleSet A b, (Cᵀ * Y).trace ≤ (Cᵀ * X).trace) := by rfl

@[simp, grind =]
theorem isMatrixSDPOptimal_iff {ι σ : Type*} [Fintype σ]
    (C : Matrix σ σ ℝ) (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) (X : Matrix σ σ ℝ) :
    IsMatrixSDPOptimal C A b X ↔
      X ∈ matrixSDPFeasibleSet A b ∧
        ∀ Y ∈ matrixSDPFeasibleSet A b, (Cᵀ * Y).trace ≤ (Cᵀ * X).trace := by rfl

/-- Characterization of standard matrix SDP optimality via `IsGreatest`. -/
theorem isMatrixSDPOptimal_iff_mem_and_isGreatest {ι σ : Type*} [Fintype σ]
    (C : Matrix σ σ ℝ) (A : ι → Matrix σ σ ℝ) (b : ι → ℝ) (X : Matrix σ σ ℝ) :
    IsMatrixSDPOptimal C A b X ↔
      X ∈ matrixSDPFeasibleSet A b ∧
        IsGreatest ((fun Y ↦ (Cᵀ * Y).trace) '' matrixSDPFeasibleSet A b) (Cᵀ * X).trace := by
  rw [isMatrixSDPOptimal_iff]
  exact and_congr_right fun hX ↦
    ⟨fun hle ↦ ⟨⟨X, hX, rfl⟩, by rintro _ ⟨Y, hY, rfl⟩; exact hle Y hY⟩,
      fun ⟨_, hub⟩ Y hY ↦ hub ⟨Y, hY, rfl⟩⟩

theorem IsMatrixSDPOptimal.isGreatest {ι σ : Type*} [Fintype σ]
    {C : Matrix σ σ ℝ} {A : ι → Matrix σ σ ℝ} {b : ι → ℝ} {X : Matrix σ σ ℝ}
    (hOpt : IsMatrixSDPOptimal C A b X) :
    IsGreatest ((fun Y ↦ (Cᵀ * Y).trace) '' matrixSDPFeasibleSet A b) (Cᵀ * X).trace :=
  ((isMatrixSDPOptimal_iff_mem_and_isGreatest C A b X).mp hOpt).2

private lemma one_mem_orthogonalGroup (n₃ : ℕ) :
    (1 : Matrix (Fin n₃) (Fin n₃) ℝ) ∈ Matrix.orthogonalGroup (Fin n₃) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; simp

/-- When $n_3 = 1$ and $M = I_1$, $\star_M$-positive semidefiniteness reduces to matrix
positive semidefiniteness of the single frontal slice. -/
theorem isStarMPSD_one_fin_one_iff {n : ℕ} (X : Fin n → Fin n → Fin 1 → ℝ) :
    IsStarMPSD (1 : Matrix (Fin 1) (Fin 1) ℝ) X ↔ (frontalSlice X 0).PosSemidef := by
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice (one_mem_orthogonalGroup 1)]
  simp only [mode3Prod_one, Fin.forall_fin_one]

/-- When $n_3 = 1$, the real tensor inner product equals the Frobenius inner product of the
single frontal slices. -/
theorem tensorInner_fin_one_eq_trace {n₁ n₂ : ℕ} (A B : Fin n₁ → Fin n₂ → Fin 1 → ℝ) :
    tensorInner A B = ((frontalSlice A 0)ᵀ * frontalSlice B 0).trace := by
  rw [tensorInner_eq_sum_frontalSlice, Fin.sum_univ_one,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Classical matrix SDP reduction ($n_3 = 1$, $M = I_1$): `msdpFeasibleSet` reduces to
`matrixSDPFeasibleSet` on the unique frontal slice. -/
theorem mem_msdpFeasibleSet_one_fin_one_iff {ι : Type*} {n : ℕ}
    (A : ι → Fin n → Fin n → Fin 1 → ℝ) (b : ι → ℝ) (X : Fin n → Fin n → Fin 1 → ℝ) :
    X ∈ msdpFeasibleSet (1 : Matrix (Fin 1) (Fin 1) ℝ) A b ↔
      frontalSlice X 0 ∈ matrixSDPFeasibleSet (fun ℓ ↦ frontalSlice (A ℓ) 0) b := by
  simp only [mem_msdpFeasibleSet_iff, mem_matrixSDPFeasibleSet_iff,
    isStarMPSD_one_fin_one_iff, tensorInner_fin_one_eq_trace]

/-- Classical matrix SDP optimality reduction ($n_3 = 1$, $M = I_1$): `IsMSDPOptimal` is
equivalent to `IsMatrixSDPOptimal` on the unique frontal slice. -/
theorem isMSDPOptimal_one_fin_one_iff {ι : Type*} {n : ℕ}
    (C : Fin n → Fin n → Fin 1 → ℝ) (A : ι → Fin n → Fin n → Fin 1 → ℝ) (b : ι → ℝ)
    (X : Fin n → Fin n → Fin 1 → ℝ) :
    IsMSDPOptimal (1 : Matrix (Fin 1) (Fin 1) ℝ) C A b X ↔
      IsMatrixSDPOptimal (frontalSlice C 0) (fun ℓ ↦ frontalSlice (A ℓ) 0) b
        (frontalSlice X 0) := by
  rw [isMSDPOptimal_iff, isMatrixSDPOptimal_iff, mem_msdpFeasibleSet_one_fin_one_iff,
    tensorInner_fin_one_eq_trace]
  refine and_congr_right fun _ ↦ ⟨fun h Y hY ↦ ?_, fun h Y hY ↦ ?_⟩
  · let Yt : Fin n → Fin n → Fin 1 → ℝ := fun i j _ ↦ Y i j
    have hYt_sl : frontalSlice Yt 0 = Y := by ext i j; rfl
    have hYt : Yt ∈ msdpFeasibleSet (1 : Matrix (Fin 1) (Fin 1) ℝ) A b := by
      rwa [mem_msdpFeasibleSet_one_fin_one_iff, hYt_sl]
    simpa only [tensorInner_fin_one_eq_trace, hYt_sl] using h Yt hYt
  · rw [mem_msdpFeasibleSet_one_fin_one_iff] at hY
    rw [tensorInner_fin_one_eq_trace]; exact h (frontalSlice Y 0) hY

/-- Linear programming reduction ($n = 1$, $M = I_{n_3}$): a $1 \times 1 \times n_3$ tensor is
$\star_I$-PSD if and only if its tube entries are nonnegative in $\mathbb{R}^{n_3}$. -/
theorem isStarMPSD_one_fin_one_dim_iff {n₃ : ℕ} (X : Fin 1 → Fin 1 → Fin n₃ → ℝ) :
    IsStarMPSD (1 : Matrix (Fin n₃) (Fin n₃) ℝ) X ↔ ∀ k : Fin n₃, 0 ≤ X 0 0 k := by
  have hFDiag : IsFDiagonal X := fun i j _ hij ↦
    False.elim (hij (by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]))
  rw [isStarMPSD_iff_forall_isSquare_of_isFDiagonal (one_mem_orthogonalGroup n₃) hFDiag,
    Fin.forall_fin_one, isSquare_tubeAlg_iff]
  simp [coe_orthogonalToGL, vec_def]

/-- Linear programming feasible-set reduction ($n = 1$, $M = I_{n_3}$): `msdpFeasibleSet`
reduces to the nonnegative orthant intersected with linear equality constraints in
$\mathbb{R}^{n_3}$. -/
theorem mem_msdpFeasibleSet_one_fin_one_dim_iff {ι : Type*} {n₃ : ℕ}
    (A : ι → Fin 1 → Fin 1 → Fin n₃ → ℝ) (b : ι → ℝ) (X : Fin 1 → Fin 1 → Fin n₃ → ℝ) :
    X ∈ msdpFeasibleSet (1 : Matrix (Fin n₃) (Fin n₃) ℝ) A b ↔
      (∀ k : Fin n₃, 0 ≤ X 0 0 k) ∧ ∀ ℓ : ι, ∑ k : Fin n₃, A ℓ 0 0 k * X 0 0 k = b ℓ := by
  rw [mem_msdpFeasibleSet_iff, isStarMPSD_one_fin_one_dim_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ by simp [tensorInner_def]

/-- Linear programming optimality reduction ($n = 1$, $M = I_{n_3}$): `IsMSDPOptimal` reduces
to standard-form linear programming in $\mathbb{R}^{n_3}$. -/
theorem isMSDPOptimal_one_fin_one_dim_iff {ι : Type*} {n₃ : ℕ}
    (C : Fin 1 → Fin 1 → Fin n₃ → ℝ) (A : ι → Fin 1 → Fin 1 → Fin n₃ → ℝ) (b : ι → ℝ)
    (X : Fin 1 → Fin 1 → Fin n₃ → ℝ) :
    IsMSDPOptimal (1 : Matrix (Fin n₃) (Fin n₃) ℝ) C A b X ↔
      ((∀ k : Fin n₃, 0 ≤ X 0 0 k) ∧ ∀ ℓ : ι, ∑ k : Fin n₃, A ℓ 0 0 k * X 0 0 k = b ℓ) ∧
        ∀ y : Fin n₃ → ℝ,
          ((∀ k : Fin n₃, 0 ≤ y k) ∧ ∀ ℓ : ι, ∑ k : Fin n₃, A ℓ 0 0 k * y k = b ℓ) →
            ∑ k : Fin n₃, C 0 0 k * y k ≤ ∑ k : Fin n₃, C 0 0 k * X 0 0 k := by
  rw [isMSDPOptimal_iff, mem_msdpFeasibleSet_one_fin_one_dim_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h Y hY ↦ ?_⟩
  · have hYt : tube y ∈ msdpFeasibleSet (1 : Matrix (Fin n₃) (Fin n₃) ℝ) A b := by
      simpa only [mem_msdpFeasibleSet_one_fin_one_dim_iff, tube_apply] using hy
    simpa [tensorInner_def] using h (tube y) hYt
  · rw [mem_msdpFeasibleSet_one_fin_one_dim_iff] at hY
    simpa [tensorInner_def] using h (fun k ↦ Y 0 0 k) hY

/-- For any block-diagonalized tensor `bdiag P` and arbitrary matrix `Y`, the Frobenius inner
product `((bdiag P)ᵀ * Y).trace` sums the diagonal-block entries against `P`. -/
theorem trace_transpose_bdiag_mul {n₁ n₂ n₃ : ℕ}
    (P : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) (Y : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₂) ℝ) :
    ((bdiag P)ᵀ * Y).trace =
      ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, P i j k * Y (k, i) (k, j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  calc ∑ k : Fin n₃, ∑ j : Fin n₂, ∑ k' : Fin n₃, ∑ i : Fin n₁,
        bdiag P (k', i) (k, j) * Y (k', i) (k, j)
      = ∑ k : Fin n₃, ∑ j : Fin n₂, ∑ i : Fin n₁, P i j k * Y (k, i) (k, j) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · exact Finset.sum_congr rfl fun i _ ↦ by rw [bdiag_apply_same]
        · intro k' _ hk'; exact Finset.sum_eq_zero fun i _ ↦ by rw [bdiag_apply_ne P hk', zero_mul]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
    _ = ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, P i j k * Y (k, i) (k, j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n₁, ∑ k : Fin n₃, ∑ j : Fin n₂, P i j k * Y (k, i) (k, j) := Finset.sum_comm
    _ = ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, P i j k * Y (k, i) (k, j) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Block-diagonal Frobenius inner product equals the real tensor inner product. -/
theorem trace_transpose_bdiag_mul_bdiag {n₁ n₂ n₃ : ℕ} (P Q : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    ((bdiag P)ᵀ * bdiag Q).trace = tensorInner P Q := by
  rw [trace_transpose_bdiag_mul, tensorInner_def]; simp only [bdiag_apply_same, star_trivial]

/-- Transform-domain block-diagonal matrix SDP equivalence for general
$M \in \mathrm{O}_{n_3}(\mathbb{R})$: $\mathcal{X}$ is feasible for `(M, A, b)` if and only if
$\mathrm{bdiag}(\mathcal{X} \times_3 M)$ is feasible for the block-diagonalized matrix SDP. -/
theorem mem_msdpFeasibleSet_iff_bdiag {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ) (X : Fin n → Fin n → Fin n₃ → ℝ) :
    X ∈ msdpFeasibleSet M A b ↔
      bdiag (mode3Prod X M) ∈ matrixSDPFeasibleSet (fun ℓ ↦ bdiag (mode3Prod (A ℓ) M)) b := by
  rw [mem_msdpFeasibleSet_iff, mem_matrixSDPFeasibleSet_iff, isStarMPSD_iff_posSemidef_bdiag hM]
  exact and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ by
    rw [trace_transpose_bdiag_mul_bdiag, tensorInner_mode3Prod_orthogonal hM]

/-- Transform-domain block-diagonal optimality equivalence for general
$M \in \mathrm{O}_{n_3}(\mathbb{R})$: $\mathcal{X}$ is optimal for the $M$-SDP `(M, C, A, b)`
if and only if $\mathrm{bdiag}(\mathcal{X} \times_3 M)$ is optimal for the corresponding matrix
SDP. -/
theorem isMSDPOptimal_iff_isMatrixSDPOptimal_bdiag {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ) (A : ι → Fin n → Fin n → Fin n₃ → ℝ) (b : ι → ℝ)
    (X : Fin n → Fin n → Fin n₃ → ℝ) :
    IsMSDPOptimal M C A b X ↔
      IsMatrixSDPOptimal (bdiag (mode3Prod C M))
        (fun ℓ ↦ bdiag (mode3Prod (A ℓ) M)) b (bdiag (mode3Prod X M)) := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  rw [isMSDPOptimal_iff, isMatrixSDPOptimal_iff, mem_msdpFeasibleSet_iff_bdiag hM,
    trace_transpose_bdiag_mul_bdiag, tensorInner_mode3Prod_orthogonal hM C X]
  refine and_congr_right fun _ ↦ ⟨fun hOpt Y hY ↦ ?_, fun hOpt Y hY ↦ ?_⟩
  · rw [mem_matrixSDPFeasibleSet_iff] at hY
    let Yhat : Fin n → Fin n → Fin n₃ → ℝ := fun i j k ↦ Y (k, i) (k, j)
    let XY : Fin n → Fin n → Fin n₃ → ℝ := mode3Prod Yhat Mᵀ
    have hXY_mode : mode3Prod XY M = Yhat := mode3Prod_inv_cancel Yhat hMMT
    have hXY_psd : IsStarMPSD M XY := by
      rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hM, hXY_mode]
      exact fun k ↦ (show Y.submatrix (fun i ↦ (k, i)) (fun j ↦ (k, j)) = frontalSlice Yhat k
        from Matrix.ext fun _ _ ↦ rfl) ▸ hY.1.submatrix (fun i ↦ (k, i))
    have hXY_feas : XY ∈ msdpFeasibleSet M A b := ⟨hXY_psd, fun ℓ ↦ by
      rw [← tensorInner_mode3Prod_orthogonal hM (A ℓ) XY, hXY_mode, tensorInner_def]
      simpa only [star_trivial, trace_transpose_bdiag_mul, Yhat] using hY.2 ℓ⟩
    have hval : ((bdiag (mode3Prod C M))ᵀ * Y).trace = tensorInner C XY := by
      rw [← tensorInner_mode3Prod_orthogonal hM C XY, hXY_mode, tensorInner_def,
        trace_transpose_bdiag_mul]; simp only [star_trivial, Yhat]
    rw [hval]; exact hOpt XY hXY_feas
  · simpa only [trace_transpose_bdiag_mul_bdiag, tensorInner_mode3Prod_orthogonal hM C Y] using
      hOpt (bdiag (mode3Prod Y M)) ((mem_msdpFeasibleSet_iff_bdiag hM A b Y).mp hY)

end MSDP

/-! ### 3. Decoupling into Independent Slice Matrix SDPs (`prop:MSDP_block_variable`) -/

section BlockVariable

/-- In the transform domain of $M \in \mathrm{O}_{n_3}(\mathbb{R})$, the $M$-SDP objective
decouples as the sum of slicewise Frobenius inner products. -/
theorem tensorInner_eq_sum_trace_mode3Prod_frontalSlice {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (C X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorInner C X =
      ∑ k : Fin n₃, ((frontalSlice (mode3Prod C M) k)ᵀ * frontalSlice (mode3Prod X M) k).trace := by
  rw [← tensorInner_mode3Prod_orthogonal hM C X, tensorInner_eq_sum_frontalSlice]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- When a transformed constraint tensor $\widehat{\mathcal{A}}$ vanishes outside frontal slice
`k₀`, its inner product with $\mathcal{X}$ depends only on slice `k₀`. -/
theorem tensorInner_eq_trace_single_slice {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ} {k₀ : Fin n₃}
    (hSupp : ∀ k : Fin n₃, k ≠ k₀ → frontalSlice (mode3Prod A M) k = 0)
    (X : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorInner A X =
      ((frontalSlice (mode3Prod A M) k₀)ᵀ * frontalSlice (mode3Prod X M) k₀).trace := by
  rw [tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM A X, Finset.sum_eq_single k₀]
  · intro k _ hk; rw [hSupp k hk, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
  · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))

/-- Feasibility decoupling under single-slice transformed constraints: when each
$\widehat{\mathcal{A}^{(\ell)}}$ is supported on slice `kIdx ℓ`, $\mathcal{X}$ is feasible for
the $M$-SDP if and only if every transformed slice $\widehat{\mathcal{X}}_{:,:,k}$ is feasible
for the $k$-th matrix SDP. -/
theorem mem_msdpFeasibleSet_iff_forall_slice {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} {b : ι → ℝ} {kIdx : ι → Fin n₃}
    (hSupp : ∀ (ℓ : ι) (k : Fin n₃), k ≠ kIdx ℓ → frontalSlice (mode3Prod (A ℓ) M) k = 0)
    (X : Fin n → Fin n → Fin n₃ → ℝ) :
    X ∈ msdpFeasibleSet M A b ↔
      ∀ k : Fin n₃, frontalSlice (mode3Prod X M) k ∈ matrixSDPFeasibleSet
        (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ frontalSlice (mode3Prod (A ℓ.1) M) k)
        (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ b ℓ.1) := by
  rw [mem_msdpFeasibleSet_iff, isStarMPSD_iff_forall_posSemidef_frontalSlice hM]
  simp only [mem_matrixSDPFeasibleSet_iff, forall_and]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ℓ ↦ ?_⟩
  · rintro h k ⟨ℓ, rfl⟩; rw [← tensorInner_eq_trace_single_slice hM (hSupp ℓ) X]; exact h ℓ
  · rw [tensorInner_eq_trace_single_slice hM (hSupp ℓ) X]; exact h (kIdx ℓ) ⟨ℓ, rfl⟩

/-- Complete optimality decoupling under single-slice transformed constraints: $\mathcal{X}$ is
optimal for the $M$-SDP if and only if each transformed slice $\widehat{\mathcal{X}}_{:,:,k}$
is optimal for the $k$-th independent matrix SDP. -/
theorem isMSDPOptimal_iff_forall_slice_matrixSDP_optimal {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ)
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} {b : ι → ℝ} {kIdx : ι → Fin n₃}
    (hSupp : ∀ (ℓ : ι) (k : Fin n₃), k ≠ kIdx ℓ → frontalSlice (mode3Prod (A ℓ) M) k = 0)
    (X : Fin n → Fin n → Fin n₃ → ℝ) :
    IsMSDPOptimal M C A b X ↔
      ∀ k : Fin n₃, IsMatrixSDPOptimal (frontalSlice (mode3Prod C M) k)
        (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ frontalSlice (mode3Prod (A ℓ.1) M) k)
        (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ b ℓ.1) (frontalSlice (mode3Prod X M) k) := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  rw [isMSDPOptimal_iff, mem_msdpFeasibleSet_iff_forall_slice hM hSupp]
  simp only [isMatrixSDPOptimal_iff, forall_and]
  refine and_congr_right fun hFeas ↦ ⟨fun hOpt k₀ Y₀ hY₀ ↦ ?_, fun hSliceOpt Y hY ↦ ?_⟩
  · let Yhat : Fin n → Fin n → Fin n₃ → ℝ :=
      fun i j k ↦ if k = k₀ then Y₀ i j else frontalSlice (mode3Prod X M) k i j
    let Y : Fin n → Fin n → Fin n₃ → ℝ := mode3Prod Yhat Mᵀ
    have hY_slice (k : Fin n₃) : frontalSlice (mode3Prod Y M) k =
        if k = k₀ then Y₀ else frontalSlice (mode3Prod X M) k := by
      rw [mode3Prod_inv_cancel Yhat hMMT]; ext i j; by_cases hk : k = k₀ <;> simp [Yhat, hk]
    have hY_feas : Y ∈ msdpFeasibleSet M A b := by
      rw [mem_msdpFeasibleSet_iff_forall_slice hM hSupp]; intro k; rw [hY_slice k]
      by_cases hk : k = k₀
      · subst hk; simpa using hY₀
      · simpa [hk] using hFeas k
    have hle := hOpt Y hY_feas
    rw [tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM C Y,
      tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM C X] at hle
    have hdiff :
        (∑ k : Fin n₃,
            ((frontalSlice (mode3Prod C M) k)ᵀ * frontalSlice (mode3Prod X M) k).trace) -
          (∑ k : Fin n₃,
            ((frontalSlice (mode3Prod C M) k)ᵀ * frontalSlice (mode3Prod Y M) k).trace) =
          ((frontalSlice (mode3Prod C M) k₀)ᵀ * frontalSlice (mode3Prod X M) k₀).trace -
            ((frontalSlice (mode3Prod C M) k₀)ᵀ * Y₀).trace := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀]
      · rw [hY_slice k₀, ite_eq_left rfl]
      · intro k _ hk; rw [hY_slice k, ite_eq_right hk, sub_self]
      · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
    linarith
  · rw [mem_msdpFeasibleSet_iff_forall_slice hM hSupp] at hY
    rw [tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM C Y,
      tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM C X]
    exact Finset.sum_le_sum fun k _ ↦ hSliceOpt k (frontalSlice (mode3Prod Y M) k) (hY k)

/-- If every transformed constraint tensor $\widehat{\mathcal{A}^{(\ell)}}$ has at most one
nonzero frontal slice at `kIdx ℓ` and `XSlice k` solves the $k$-th independent matrix SDP with
optimal value $\gamma_k$, then reconstructing $\mathcal{X} = \widehat{\mathcal{X}} \times_3 M^\top$
yields an optimal solution to the $M$-SDP with optimal objective value
$\sum_{k=1}^{n_3} \gamma_k$. -/
theorem msdp_optimal_of_slice_matrixSDP_optimal {ι : Type*} {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (C : Fin n → Fin n → Fin n₃ → ℝ)
    {A : ι → Fin n → Fin n → Fin n₃ → ℝ} {b : ι → ℝ} {kIdx : ι → Fin n₃}
    (hSupp : ∀ (ℓ : ι) (k : Fin n₃), k ≠ kIdx ℓ → frontalSlice (mode3Prod (A ℓ) M) k = 0)
    {XSlice : Fin n₃ → Matrix (Fin n) (Fin n) ℝ}
    (hOpt : ∀ k : Fin n₃, IsMatrixSDPOptimal (frontalSlice (mode3Prod C M) k)
      (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ frontalSlice (mode3Prod (A ℓ.1) M) k)
      (fun ℓ : {ℓ : ι // kIdx ℓ = k} ↦ b ℓ.1) (XSlice k)) :
    let X : Fin n → Fin n → Fin n₃ → ℝ := mode3Prod (fun i j k ↦ XSlice k i j) Mᵀ
    (∀ k : Fin n₃, frontalSlice (mode3Prod X M) k = XSlice k) ∧
      IsMSDPOptimal M C A b X ∧
      tensorInner C X = ∑ k : Fin n₃, ((frontalSlice (mode3Prod C M) k)ᵀ * XSlice k).trace ∧
      IsGreatest (tensorInner C '' msdpFeasibleSet M A b)
        (∑ k : Fin n₃, ((frontalSlice (mode3Prod C M) k)ᵀ * XSlice k).trace) := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  let X : Fin n → Fin n → Fin n₃ → ℝ := mode3Prod (fun i j k ↦ XSlice k i j) Mᵀ
  have hSlice (k : Fin n₃) : frontalSlice (mode3Prod X M) k = XSlice k := by
    rw [mode3Prod_inv_cancel (fun i j k ↦ XSlice k i j) hMMT]; ext i j; rfl
  have hXOpt : IsMSDPOptimal M C A b X :=
    (isMSDPOptimal_iff_forall_slice_matrixSDP_optimal hM C hSupp X).mpr fun k ↦ by
      rw [hSlice k]; exact hOpt k
  have hVal : tensorInner C X =
      ∑ k : Fin n₃, ((frontalSlice (mode3Prod C M) k)ᵀ * XSlice k).trace := by
    rw [tensorInner_eq_sum_trace_mode3Prod_frontalSlice hM C X]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hSlice k]
  exact ⟨hSlice, hXOpt, hVal, hVal ▸ hXOpt.isGreatest⟩

end BlockVariable

/-! ### 4. Feasible Region Dependence on $M$ (`ex:FeasibleRegions`) -/

section FeasibleRegionsExample

private lemma posSemidef_fin2_symm_iff {S : Matrix (Fin 2) (Fin 2) ℝ} (hSym : S 0 1 = S 1 0) :
    S.PosSemidef ↔ 0 ≤ S 0 0 ∧ 0 ≤ S 1 1 ∧ 0 ≤ S 0 0 * S 1 1 - S 0 1 ^ 2 := by
  constructor
  · intro hPSD
    have ha : 0 ≤ S 0 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hPSD.dotProduct_mulVec_nonneg ![1, 0]
    have hc : 0 ≤ S 1 1 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
        hPSD.dotProduct_mulVec_nonneg ![0, 1]
    refine ⟨ha, hc, ?_⟩
    by_cases ha0 : S 0 0 = 0
    · by_cases hc0 : S 1 1 = 0
      · have hq := hPSD.dotProduct_mulVec_nonneg ![1, -S 0 1]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
        nlinarith
      · have hc_pos : 0 < S 1 1 := lt_of_le_of_ne hc (Ne.symm hc0)
        have hq := hPSD.dotProduct_mulVec_nonneg ![S 1 1, -S 0 1]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
        nlinarith
    · have ha_pos : 0 < S 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hq := hPSD.dotProduct_mulVec_nonneg ![-S 0 1, S 0 0]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← hSym] at hq
      nlinarith
  · rintro ⟨ha, hc, hdet⟩
    have hHerm : S.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [hSym]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, ← hSym]
    by_cases ha0 : S 0 0 = 0
    · have hb0 : S 0 1 = 0 := by nlinarith
      rw [ha0, hb0]; nlinarith [sq_nonneg (v 1)]
    · have ha_pos : 0 < S 0 0 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsq : 0 ≤ (S 0 0 * v 0 + S 0 1 * v 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 ^ 2) * v 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      nlinarith

/-- The parameterized $2 \times 2 \times 2$ tensor $\mathcal{X}(x, y)$ with frontal slices
$\begin{bmatrix} x & y \\ y & 1 - x \end{bmatrix}$ and
$\begin{bmatrix} 1 - x & y \\ y & x \end{bmatrix}$ illustrating the dependence of $M$-SDP
feasible regions on $M$. -/
def feasibleRegionTensor (x y : ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun i j k ↦
    if k = 0 then if i = 0 then (if j = 0 then x else y) else (if j = 0 then y else 1 - x)
    else if i = 0 then (if j = 0 then 1 - x else y) else (if j = 0 then y else x)

theorem feasibleRegionTensor_def (x y : ℝ) :
    feasibleRegionTensor x y = fun i j k ↦
      if k = 0 then if i = 0 then (if j = 0 then x else y) else (if j = 0 then y else 1 - x)
      else if i = 0 then (if j = 0 then 1 - x else y) else (if j = 0 then y else x) := by rfl

@[simp, grind =]
theorem feasibleRegionTensor_apply (x y : ℝ) (i j k : Fin 2) :
    feasibleRegionTensor x y i j k =
      if k = 0 then if i = 0 then (if j = 0 then x else y) else (if j = 0 then y else 1 - x)
      else if i = 0 then (if j = 0 then 1 - x else y) else (if j = 0 then y else x) := by rfl

@[simp]
theorem frontalSlice_feasibleRegionTensor_zero (x y : ℝ) :
    frontalSlice (feasibleRegionTensor x y) 0 = !![x, y; y, 1 - x] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem frontalSlice_feasibleRegionTensor_one (x y : ℝ) :
    frontalSlice (feasibleRegionTensor x y) 1 = !![1 - x, y; y, x] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Under the identity transform $M = I_2$, $\mathcal{X}(x, y) \succeq_I 0$ if and only if
$x(1 - x) - y^2 \ge 0$. -/
theorem isStarMPSD_one_feasibleRegionTensor_iff (x y : ℝ) :
    IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) (feasibleRegionTensor x y) ↔
      0 ≤ x * (1 - x) - y ^ 2 := by
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice (one_mem_orthogonalGroup 2),
    mode3Prod_one, Fin.forall_fin_two,
    posSemidef_fin2_symm_iff (S := frontalSlice (feasibleRegionTensor x y) 0) rfl,
    posSemidef_fin2_symm_iff (S := frontalSlice (feasibleRegionTensor x y) 1) rfl]
  simp only [frontalSlice_apply, feasibleRegionTensor_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  refine ⟨fun ⟨⟨_, _, h⟩, _⟩ ↦ h, fun h ↦ ?_⟩
  have hx : 0 ≤ x := by nlinarith [sq_nonneg y]
  have hx1 : 0 ≤ 1 - x := by nlinarith [sq_nonneg y]
  exact ⟨⟨hx, hx1, h⟩, ⟨hx1, hx, by linarith⟩⟩

/-- Disk characterization of the $I_2$-PSD region: $\mathcal{X}(x, y) \succeq_I 0$ if and only
if $(x, y)$ lies in the closed disk of radius $\frac{1}{2}$ centered at $(\frac{1}{2}, 0)$. -/
theorem isStarMPSD_one_feasibleRegionTensor_iff_disk (x y : ℝ) :
    IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) (feasibleRegionTensor x y) ↔
      (x - 1 / 2) ^ 2 + y ^ 2 ≤ (1 / 2) ^ 2 := by
  rw [isStarMPSD_one_feasibleRegionTensor_iff]; constructor <;> intro h <;> nlinarith

/-- First transformed frontal slice of $\mathcal{X}(x, y) \times_3 H$ for $H = \mathrm{hadamard2}$
with $\alpha = 1 / \sqrt{2}$:
$\widehat{\mathcal{X}}_{:,:,0} = \begin{bmatrix} \alpha & 2\alpha y \\ 2\alpha y & \alpha
\end{bmatrix}$. -/
theorem frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_zero (x y : ℝ) :
    frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 0 =
      !![(1 / Real.sqrt 2), 2 * (1 / Real.sqrt 2) * y;
        2 * (1 / Real.sqrt 2) * y, (1 / Real.sqrt 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, frontalSlice_apply, mode3Prod_apply_eq_sum,
      Fin.sum_univ_two, hadamard2_apply, feasibleRegionTensor_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

/-- Second transformed frontal slice of $\mathcal{X}(x, y) \times_3 H$ for
$H = \mathrm{hadamard2}$ with $\alpha = 1 / \sqrt{2}$:
$\widehat{\mathcal{X}}_{:,:,1} = \begin{bmatrix} \alpha(2x - 1) & 0 \\ 0 & \alpha(1 - 2x)
\end{bmatrix}$. -/
theorem frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_one (x y : ℝ) :
    frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 1 =
      !![(1 / Real.sqrt 2) * (2 * x - 1), 0;
        0, (1 / Real.sqrt 2) * (1 - 2 * x)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, frontalSlice_apply, mode3Prod_apply_eq_sum,
      Fin.sum_univ_two, hadamard2_apply, feasibleRegionTensor_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

/-- Line-segment characterization of the $H$-PSD region (`hadamard2`):
$\mathcal{X}(x, y) \succeq_H 0$ if and only if $x = \frac{1}{2}$ and $y^2 \le \frac{1}{4}$. -/
theorem isStarMPSD_hadamard2_feasibleRegionTensor_iff (x y : ℝ) :
    IsStarMPSD hadamard2 (feasibleRegionTensor x y) ↔ x = 1 / 2 ∧ y ^ 2 ≤ 1 / 4 := by
  have hα_pos : 0 < (1 / Real.sqrt 2 : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  have hα_sq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hSym0 : frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 0 0 1 =
      frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 0 1 0 := by
    rw [frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_zero]; rfl
  have hSym1 : frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 1 0 1 =
      frontalSlice (mode3Prod (feasibleRegionTensor x y) hadamard2) 1 1 0 := by
    rw [frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_one]; rfl
  rw [isStarMPSD_iff_forall_posSemidef_frontalSlice hadamard2_mem_orthogonalGroup,
    Fin.forall_fin_two, posSemidef_fin2_symm_iff hSym0, posSemidef_fin2_symm_iff hSym1,
    frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_zero,
    frontalSlice_mode3Prod_feasibleRegionTensor_hadamard2_one]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨_, _, hdet0⟩, ⟨h1a, h1b, _⟩⟩
    have hdet0' : 0 ≤ (1 / Real.sqrt 2 : ℝ) ^ 2 * (1 - 4 * y ^ 2) := by linarith
    rw [hα_sq] at hdet0'
    exact ⟨by linarith [nonneg_of_mul_nonneg_right h1a hα_pos,
      nonneg_of_mul_nonneg_right h1b hα_pos], by linarith⟩
  · rintro ⟨rfl, hy⟩
    refine ⟨⟨hα_pos.le, hα_pos.le, ?_⟩, ⟨by norm_num, by norm_num, by norm_num⟩⟩
    have hdet0' : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) -
        (2 * (1 / Real.sqrt 2) * y) ^ 2 = (1 / Real.sqrt 2 : ℝ) ^ 2 * (1 - 4 * y ^ 2) := by ring
    rw [hdet0', hα_sq]; linarith

/-- Non-vacuity witness for the $I_2$-PSD disk and $H$-PSD line segment:
$(\frac{1}{2}, 0)$ lies in both feasible regions, whereas $(\frac{1}{2} + \frac{1}{4}, 0)$
lies in the $I_2$-PSD disk but not in the $H$-PSD segment. -/
theorem feasibleRegionTensor_nonvacuity :
    IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) (feasibleRegionTensor (1 / 2) 0) ∧
      IsStarMPSD hadamard2 (feasibleRegionTensor (1 / 2) 0) ∧
      IsStarMPSD (1 : Matrix (Fin 2) (Fin 2) ℝ) (feasibleRegionTensor (1 / 2 + 1 / 4) 0) ∧
      ¬ IsStarMPSD hadamard2 (feasibleRegionTensor (1 / 2 + 1 / 4) 0) := by
  rw [isStarMPSD_one_feasibleRegionTensor_iff_disk, isStarMPSD_hadamard2_feasibleRegionTensor_iff,
    isStarMPSD_one_feasibleRegionTensor_iff_disk, isStarMPSD_hadamard2_feasibleRegionTensor_iff]
  refine ⟨by norm_num, ⟨rfl, by norm_num⟩, by norm_num, ?_⟩
  rintro ⟨h, _⟩; linarith

end FeasibleRegionsExample

end Papers.arxiv_2507_12729
