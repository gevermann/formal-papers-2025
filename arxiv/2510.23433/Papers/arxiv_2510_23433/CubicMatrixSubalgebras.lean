module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anti Maria Aader, Viktor Abramov, Olga
   Liivapuu, "Associative ternary algebras and ternary Lie algebras at cube roots of unity",
   arXiv:2510.23433, https://arxiv.org/abs/2510.23433v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23433.CubicMatrixPairBases

/-!
# Classification of 2-Dimensional Coordinate Subalgebras of `𝔐ᶜ₂` (Theorem 3)

Formalization of Theorem 3 in Section 5B of `arXiv:2510.23433v1` (lines 880–893) under standard
Lean axioms on canonical `Mathlib` and `PaperLib` carriers:
- Complete enumeration of all `28` two-element coordinate spans `⟨G_i, G_j⟩` (`i < j` in `Fin 8`)
  of `CubicOmegaLie ω 2`, partitioned into:
  - the `7` Abelian subalgebras `cubicAbelianPairs` isomorphic to `TwoDimTypeI ω`
    (`cubicAbelianPairSubalg`, `cubicAbelianPairSubalgEquivTypeI`);
  - the `9` Type-II subalgebras `cubicTypeIIPairs` isomorphic to `TwoDimTypeII ω`
    (`cubicTypeIIPairSubalg`, `cubicTypeIIPairSubalgEquivTypeII`);
  - non-closure proofs for the remaining `12` pairs (`isTernarySubalgebra_cubicGPairSpan_iff`).

## Source correspondence
`preprint.tex` (`arXiv:2510.23433v1`), Section 5B, lines 880–893:
- Theorem 3: `cubicAbelianPairs`, `cubicTypeIIPairs`, `cubicAbelianPairSubalg`,
  `cubicAbelianPairSubalgEquivTypeI`, `cubicTypeIIPairSubalg`, `cubicTypeIIPairSubalgEquivTypeII`,
  `isTernarySubalgebra_cubicGPairSpan_iff`.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Coordinate Pair Lists for Theorem 3 -/

/-- The `7` pairs `(i, j)` (`0`-indexed) spanning 2D Abelian subalgebras `⟨G_i, G_j⟩`. -/
def cubicAbelianPairs : List (Fin 8 × Fin 8) :=
  [(2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)]

/-- Definitional unfolding of `cubicAbelianPairs`. -/
theorem cubicAbelianPairs_def :
    cubicAbelianPairs = [(2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (5, 6), (6, 7)] := by rfl

/-- The `9` pairs `(i, j)` (`0`-indexed) spanning Type-II 2D subalgebras `⟨G_i, G_j⟩`. -/
def cubicTypeIIPairs : List (Fin 8 × Fin 8) :=
  [(0, 1), (2, 3), (2, 4), (3, 5), (4, 5), (2, 6), (3, 6), (4, 7), (5, 7)]

/-- Definitional unfolding of `cubicTypeIIPairs`. -/
theorem cubicTypeIIPairs_def :
    cubicTypeIIPairs =
      [(0, 1), (2, 3), (2, 4), (3, 5), (4, 5), (2, 6), (3, 6), (4, 7), (5, 7)] := by rfl

/-! ### Part 2: The 7 Abelian Pair Subalgebras (`TwoDimTypeI ω`) -/

private theorem abelian_br_25_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 5) (cubicG ω 2) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_five, CubicOmegaLie.zero_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem abelian_br_25_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 5) (cubicG ω 2) (cubicG ω 5) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_five, CubicOmegaLie.zero_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem abelian_br_27_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 7) (cubicG ω 2) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_br_27_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 7) (cubicG ω 2) (cubicG ω 7) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_br_37_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 7) (cubicG ω 3) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_br_37_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 7) (cubicG ω 3) (cubicG ω 7) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_br_67_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 6) (cubicG ω 7) (cubicG ω 6) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_br_67_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 7) (cubicG ω 6) (cubicG ω 7) = 0 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem abelian_pair_brackets {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {i j : Fin 8}
    (hij : (i, j) ∈ cubicAbelianPairs) :
    Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) = 0 ∧
      Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = 0 := by
  simp only [cubicAbelianPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨abelian_br_25_left hω, abelian_br_25_right hω⟩
  · exact ⟨abelian_br_27_left hω, abelian_br_27_right hω⟩
  · exact ⟨by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_25_right hω),
      by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_25_left hω)⟩
  · exact ⟨abelian_br_37_left hω, abelian_br_37_right hω⟩
  · exact ⟨by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_27_left hω),
      by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_27_right hω)⟩
  · exact ⟨by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_37_left hω),
      by simpa [cubicSwapAut_zero] using congrArg (cubicSwapAut ω) (abelian_br_37_right hω)⟩
  · exact ⟨abelian_br_67_left hω, abelian_br_67_right hω⟩

private theorem abelian_pair_ne {i j : Fin 8} (hij : (i, j) ∈ cubicAbelianPairs) : i ≠ j := by
  revert i j hij; decide

/-- Each of the `7` Abelian index pairs in `cubicAbelianPairs` spans a ternary subalgebra. -/
theorem isTernarySubalgebra_cubicGPairSpan_of_mem_abelian {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {i j : Fin 8} (hij : (i, j) ∈ cubicAbelianPairs) :
    IsTernarySubalgebra (cubicGPairSpan ω i j) :=
  let ⟨h1, h2⟩ := abelian_pair_brackets hω hij
  isTernarySubalgebra_pair_of_br hω
    (h1.symm ▸ Submodule.zero_mem _) (h2.symm ▸ Submodule.zero_mem _)

/-- The 2-dimensional Abelian subalgebra `⟨G_i, G_j⟩` for `(i, j) ∈ cubicAbelianPairs`. -/
noncomputable def cubicAbelianPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i j : Fin 8)
    (hij : (i, j) ∈ cubicAbelianPairs) :
    TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (cubicGPairSpan ω i j)
    (isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hij)

@[simp] theorem toSubmodule_cubicAbelianPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicAbelianPairs) :
    (cubicAbelianPairSubalg hω i j hij).toSubmodule = cubicGPairSpan ω i j :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

/-- Each Abelian pair subalgebra `cubicAbelianPairSubalg hω i j hij` has dimension `2`. -/
theorem finrank_cubicAbelianPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i j : Fin 8)
    (hij : (i, j) ∈ cubicAbelianPairs) :
    Module.finrank ℂ (cubicAbelianPairSubalg hω i j hij) = 2 := by
  change Module.finrank ℂ (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω)
    (cubicGPairSpan ω i j) (isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hij)) = 2
  rw [(ofSubmoduleLinearEquiv (cubicGPairSpan ω i j)
    (isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hij)).finrank_eq]
  exact finrank_cubicGPairSpan ω (abelian_pair_ne hij)

/-- Every ternary bracket vanishes identically on `cubicAbelianPairSubalg hω i j hij`. -/
theorem cubicAbelianPairSubalg_br_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i j : Fin 8)
    (hij : (i, j) ∈ cubicAbelianPairs) (x y z : cubicAbelianPairSubalg hω i j hij) :
    Ternar.br x y z = 0 := by
  let ⟨h1, h2⟩ := abelian_pair_brackets hω hij
  have hx : (x : CubicOmegaLie ω 2) ∈ cubicGPairSpan ω i j := by
    rw [← toSubmodule_cubicAbelianPairSubalg hω i j hij]
    exact TernaryOmegaLieSubalgebra.mem_toSubmodule.mpr x.2
  have hy : (y : CubicOmegaLie ω 2) ∈ cubicGPairSpan ω i j := by
    rw [← toSubmodule_cubicAbelianPairSubalg hω i j hij]
    exact TernaryOmegaLieSubalgebra.mem_toSubmodule.mpr y.2
  have hz : (z : CubicOmegaLie ω 2) ∈ cubicGPairSpan ω i j := by
    rw [← toSubmodule_cubicAbelianPairSubalg hω i j hij]
    exact TernaryOmegaLieSubalgebra.mem_toSubmodule.mpr z.2
  exact Subtype.ext (pair_br_eq_zero_of_basis hω h1 h2 ⟨x.1, hx⟩ ⟨y.1, hy⟩ ⟨z.1, hz⟩)

/-- Explicit equivalence from each `cubicAbelianPairSubalg hω i j hij` to `TwoDimTypeI ω`. -/
noncomputable def cubicAbelianPairSubalgEquivTypeI {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicAbelianPairs) :
    ComplexTernaryOmegaLieEquiv (cubicAbelianPairSubalg hω i j hij) (TwoDimTypeI ω) :=
  let b := (cubicGPairBasis ω (abelian_pair_ne hij)).map
    (ofSubmoduleLinearEquiv (cubicGPairSpan ω i j)
      (isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hij)).symm
  let ⟨h1, h2⟩ := abelian_pair_brackets hω hij
  pairSubalgEquivTwoDimModel hω (isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hij) b
    (u := cubicG ω i) (v := cubicG ω j) (by simp [b]) (by simp [b])
    (by rw [h1, zero_smul, zero_smul, add_zero])
    (by rw [h2, zero_smul, zero_smul, add_zero])

/-- Every Abelian pair subalgebra is isomorphic to `TwoDimTypeI ω`. -/
theorem nonempty_cubicAbelianPairSubalg_equiv_typeI {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicAbelianPairs) :
    Nonempty (ComplexTernaryOmegaLieEquiv (cubicAbelianPairSubalg hω i j hij) (TwoDimTypeI ω)) :=
  ⟨cubicAbelianPairSubalgEquivTypeI hω i j hij⟩

/-! ### Part 3: The 9 Type-II Pair Subalgebras (`TwoDimTypeII ω`) -/

private theorem csqrt2_sq_eq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [sq]; norm_cast; exact Real.mul_self_sqrt (by norm_num)

private theorem c0_sq : (-(Complex.I * (Real.sqrt 2 : ℂ) / 4)) ^ 2 = -1 / 8 := by
  ring_nf; rw [Complex.I_sq, csqrt2_sq_eq]; ring

private theorem typeII_br_F1_F2_F1 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicF1 ω) (cubicF2 ω) (cubicF1 ω) = (-8 : ℂ) • cubicF2 ω :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicF1_apply, cubicF2_apply, CubicOmegaLie.smul_apply,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem typeII_br_01_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 0) (cubicG ω 1) (cubicG ω 0) = cubicG ω 1 := by
  rw [cubicG_zero, cubicG_one, CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_mid,
    CubicOmegaLie.br_smul_right, typeII_br_F1_F2_F1 hω, smul_smul, smul_smul, smul_smul]
  congr 1
  have hsq : (-(Complex.I * (Real.sqrt 2 : ℂ) / 4)) ^ 2 = -1 / 8 := c0_sq
  linear_combination (-(Complex.I * (Real.sqrt 2 : ℂ) / 4)) * (-8) * hsq

private theorem typeII_br_01_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 1) (cubicG ω 0) (cubicG ω 1) = cubicG ω 0 := by
  simpa using congrArg (cubicSwapAut ω) (typeII_br_01_left hω)

/-- Bracket identity `[G₃, G₄, G₃] = G₄` (`cubicG ω 2, cubicG ω 3`). -/
theorem typeII_br_23_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 3) (cubicG ω 2) = cubicG ω 3 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_three,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; first | done | ring1)

/-- Bracket identity `[G₄, G₃, G₄] = G₃` (`cubicG ω 3, cubicG ω 2`). -/
theorem typeII_br_23_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 2) (cubicG ω 3) = cubicG ω 2 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_three,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem typeII_br_24_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 4) (cubicG ω 2) = cubicG ω 4 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_four,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_pow_three]; first | done | ring1)

private theorem typeII_br_35_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 5) (cubicG ω 3) = cubicG ω 5 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_three, cubicG_apply_five,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem typeII_br_26_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 2) (cubicG ω 6) (cubicG ω 2) = cubicG ω 6 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_two, cubicG_apply_six,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

private theorem typeII_br_26_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 6) (cubicG ω 2) (cubicG ω 6) = -cubicG ω 2 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem typeII_br_36_left {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 3) (cubicG ω 6) (cubicG ω 3) = cubicG ω 6 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cubicMul_apply, toCubicMatrix_apply,
        Fin.sum_univ_two, cubicG_apply_three, cubicG_apply_six,
        mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110, mkCube2_001, mkCube2_011,
        mkCube2_101, mkCube2_111] <;>
      ring1

private theorem typeII_br_36_right {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Ternar.br (cubicG ω 6) (cubicG ω 3) (cubicG ω 6) = -cubicG ω 3 :=
  br_aba_check hω _ _ _ fun i j k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicMul_apply, Fin.sum_univ_two]

private theorem typeII_pair_brackets {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {i j : Fin 8}
    (hij : (i, j) ∈ cubicTypeIIPairs) :
    Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) = cubicG ω j ∧
      (Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = cubicG ω i ∨
        Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = -cubicG ω i) := by
  simp only [cubicTypeIIPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨typeII_br_01_left hω, Or.inl (typeII_br_01_right hω)⟩
  · exact ⟨typeII_br_23_left hω, Or.inl (typeII_br_23_right hω)⟩
  · exact ⟨typeII_br_24_left hω,
      Or.inl (by simpa using congrArg (cubicSwapAut ω) (typeII_br_24_left hω))⟩
  · exact ⟨typeII_br_35_left hω,
      Or.inl (by simpa using congrArg (cubicSwapAut ω) (typeII_br_35_left hω))⟩
  · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_23_left hω),
      Or.inl (by simpa using congrArg (cubicSwapAut ω) (typeII_br_23_right hω))⟩
  · exact ⟨typeII_br_26_left hω, Or.inr (typeII_br_26_right hω)⟩
  · exact ⟨typeII_br_36_left hω, Or.inr (typeII_br_36_right hω)⟩
  · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_26_left hω),
      Or.inr (by simpa [cubicSwapAut_neg] using congrArg (cubicSwapAut ω) (typeII_br_26_right hω))⟩
  · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_36_left hω),
      Or.inr (by simpa [cubicSwapAut_neg] using congrArg (cubicSwapAut ω) (typeII_br_36_right hω))⟩

private theorem typeII_pair_ne {i j : Fin 8} (hij : (i, j) ∈ cubicTypeIIPairs) : i ≠ j := by
  revert i j hij; decide

/-- Each of the `9` Type-II index pairs in `cubicTypeIIPairs` spans a ternary subalgebra. -/
theorem isTernarySubalgebra_cubicGPairSpan_of_mem_typeII {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {i j : Fin 8} (hij : (i, j) ∈ cubicTypeIIPairs) :
    IsTernarySubalgebra (cubicGPairSpan ω i j) := by
  obtain ⟨h1, h2 | h2⟩ := typeII_pair_brackets hω hij
  · exact isTernarySubalgebra_pair_of_br hω
      (h1.symm ▸ cubicG_mem_cubicGPairSpan_right ω i j)
      (h2.symm ▸ cubicG_mem_cubicGPairSpan_left ω i j)
  · exact isTernarySubalgebra_pair_of_br hω
      (h1.symm ▸ cubicG_mem_cubicGPairSpan_right ω i j)
      (h2.symm ▸ Submodule.neg_mem _ (cubicG_mem_cubicGPairSpan_left ω i j))

/-- The 2-dimensional Type-II subalgebra `⟨G_i, G_j⟩` for `(i, j) ∈ cubicTypeIIPairs`. -/
noncomputable def cubicTypeIIPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i j : Fin 8)
    (hij : (i, j) ∈ cubicTypeIIPairs) :
    TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2) :=
  TernaryOmegaLieSubalgebra.ofSubmodule (cubicGPairSpan ω i j)
    (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)

@[simp] theorem toSubmodule_cubicTypeIIPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicTypeIIPairs) :
    (cubicTypeIIPairSubalg hω i j hij).toSubmodule = cubicGPairSpan ω i j :=
  TernaryOmegaLieSubalgebra.toSubmodule_ofSubmodule _ _

/-- Each Type-II pair subalgebra `cubicTypeIIPairSubalg hω i j hij` has dimension `2`. -/
theorem finrank_cubicTypeIIPairSubalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (i j : Fin 8)
    (hij : (i, j) ∈ cubicTypeIIPairs) :
    Module.finrank ℂ (cubicTypeIIPairSubalg hω i j hij) = 2 := by
  change Module.finrank ℂ (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω)
    (cubicGPairSpan ω i j) (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)) = 2
  rw [(ofSubmoduleLinearEquiv (cubicGPairSpan ω i j)
    (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)).finrank_eq]
  exact finrank_cubicGPairSpan ω (typeII_pair_ne hij)

/-- Explicit equivalence from each `cubicTypeIIPairSubalg hω i j hij` to `TwoDimTypeII ω` (using
positive basis on `(0,1), (2,3), (2,4), (3,5), (4,5)` and `I • G_j` on `(2,6),(3,6),(4,7),(5,7)`).
-/
noncomputable def cubicTypeIIPairSubalgEquivTypeII {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicTypeIIPairs) :
    ComplexTernaryOmegaLieEquiv (cubicTypeIIPairSubalg hω i j hij) (TwoDimTypeII ω) := by
  let b := (cubicGPairBasis ω (typeII_pair_ne hij)).map
    (ofSubmoduleLinearEquiv (cubicGPairSpan ω i j)
      (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)).symm
  by_cases hpos : (i, j) ∈ ([(0, 1), (2, 3), (2, 4), (3, 5), (4, 5)] : List (Fin 8 × Fin 8))
  · have hbr : Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) = cubicG ω j ∧
        Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = cubicG ω i := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpos
      rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨typeII_br_01_left hω, typeII_br_01_right hω⟩
      · exact ⟨typeII_br_23_left hω, typeII_br_23_right hω⟩
      · exact ⟨typeII_br_24_left hω,
          by simpa using congrArg (cubicSwapAut ω) (typeII_br_24_left hω)⟩
      · exact ⟨typeII_br_35_left hω,
          by simpa using congrArg (cubicSwapAut ω) (typeII_br_35_left hω)⟩
      · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_23_left hω),
          by simpa using congrArg (cubicSwapAut ω) (typeII_br_23_right hω)⟩
    exact pairSubalgEquivTwoDimModel hω (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)
      b (u := cubicG ω i) (v := cubicG ω j) (by simp [b]) (by simp [b])
      (by rw [hbr.1, zero_smul, one_smul, zero_add])
      (by rw [hbr.2, one_smul, zero_smul, add_zero])
  · have hbr : Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) = cubicG ω j ∧
        Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = -cubicG ω i := by
      simp only [cubicTypeIIPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        at hij hpos
      rcases hij with h | h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (Or.inl h) hpos
      · exact absurd (Or.inr (Or.inl h)) hpos
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hpos
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) hpos
      · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr h)))) hpos
      · exact ⟨typeII_br_26_left hω, typeII_br_26_right hω⟩
      · exact ⟨typeII_br_36_left hω, typeII_br_36_right hω⟩
      · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_26_left hω),
          by simpa [cubicSwapAut_neg] using
            congrArg (cubicSwapAut ω) (typeII_br_26_right hω)⟩
      · exact ⟨by simpa using congrArg (cubicSwapAut ω) (typeII_br_36_left hω),
          by simpa [cubicSwapAut_neg] using
            congrArg (cubicSwapAut ω) (typeII_br_36_right hω)⟩
    let w : Fin 2 → ℂˣ := ![1, Units.mk0 Complex.I Complex.I_ne_zero]
    let b' := b.unitsSMul w
    have hb'0 : ((b' 0 : cubicTypeIIPairSubalg hω i j hij) : CubicOmegaLie ω 2) = cubicG ω i := by
      simp [b', b, w, Module.Basis.unitsSMul_apply]
    have hb'1 : ((b' 1 : cubicTypeIIPairSubalg hω i j hij) : CubicOmegaLie ω 2) =
        Complex.I • cubicG ω j := by
      rw [show (b' 1 : cubicTypeIIPairSubalg hω i j hij) =
          Complex.I • b 1 from by simp [b', w, Module.Basis.unitsSMul_apply, Units.smul_def]]
      rw [cubicSubalg_coe_smul]; simp [b]
    refine pairSubalgEquivTwoDimModel hω (isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω hij)
      b' hb'0 hb'1 ?_ ?_
    · rw [CubicOmegaLie.br_smul_mid, hbr.1, zero_smul, one_smul, zero_add]
    · rw [CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_right, hbr.2, smul_smul,
        Complex.I_mul_I, neg_one_smul, neg_neg, one_smul, zero_smul, add_zero]

/-- Every Type-II pair subalgebra is isomorphic to `TwoDimTypeII ω`. -/
theorem nonempty_cubicTypeIIPairSubalg_equiv_typeII {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (i j : Fin 8) (hij : (i, j) ∈ cubicTypeIIPairs) :
    Nonempty (ComplexTernaryOmegaLieEquiv (cubicTypeIIPairSubalg hω i j hij) (TwoDimTypeII ω)) :=
  ⟨cubicTypeIIPairSubalgEquivTypeII hω i j hij⟩

/-! ### Part 4: Complete 28-Pair Classification (Non-Closure of the Remaining 12 Pairs) -/

private theorem not_subalg_F1_G2_F1_coord3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF1 ω) (cubicG ω 2) (cubicF1 ω)) 3 =
      -(3 * Complex.I / 4) := by
  rw [cubicGBasis_repr_three, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF1_apply, cubicG_apply_two, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem not_subalg_F1_G3_F1_coord2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF1 ω) (cubicG ω 3) (cubicF1 ω)) 2 =
      -(3 * Complex.I / 4) := by
  rw [cubicGBasis_repr_two, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF1_apply, cubicG_apply_three, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem not_subalg_F1_G6_F1_coord5 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF1 ω) (cubicG ω 6) (cubicF1 ω)) 5 = 1 / 2 := by
  rw [cubicGBasis_repr_five, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF1_apply, cubicG_apply_six, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem not_subalg_F1_G7_F1_coord3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF1 ω) (cubicG ω 7) (cubicF1 ω)) 3 = 1 / 2 := by
  rw [cubicGBasis_repr_three, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF1_apply, cubicG_apply_seven, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem not_subalg_F2_G2_F2_coord3 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF2 ω) (cubicG ω 2) (cubicF2 ω)) 3 =
      -(3 * Complex.I / 4) := by
  rw [cubicGBasis_repr_three, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF2_apply, cubicG_apply_two, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem not_subalg_F2_G3_F2_coord2 {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    (cubicGBasis ω).repr (Ternar.br (cubicF2 ω) (cubicG ω 3) (cubicF2 ω)) 2 =
      -(3 * Complex.I / 4) := by
  rw [cubicGBasis_repr_two, br_aba_eq_of_hω hω]
  simp only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply,
    cubicMul_apply, toCubicMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    cubicF2_apply, cubicG_apply_three, mkCube2_000, mkCube2_010, mkCube2_100, mkCube2_110,
    mkCube2_001, mkCube2_011, mkCube2_101, mkCube2_111]
  ring1

private theorem repr_br_G0_G_F1 {ω : ℂ} (j m : Fin 8) :
    (cubicGBasis ω).repr (Ternar.br (cubicG ω 0) (cubicG ω j) (cubicG ω 0)) m =
      (-1 / 8 : ℂ) * (cubicGBasis ω).repr (Ternar.br (cubicF1 ω) (cubicG ω j) (cubicF1 ω)) m := by
  rw [cubicG_zero, CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_right, smul_smul, ← sq,
    c0_sq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem repr_br_G1_G_F2 {ω : ℂ} (j m : Fin 8) :
    (cubicGBasis ω).repr (Ternar.br (cubicG ω 1) (cubicG ω j) (cubicG ω 1)) m =
      (-1 / 8 : ℂ) * (cubicGBasis ω).repr (Ternar.br (cubicF2 ω) (cubicG ω j) (cubicF2 ω)) m := by
  rw [cubicG_one, CubicOmegaLie.br_smul_left, CubicOmegaLie.br_smul_right, smul_smul, ← sq,
    c0_sq, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private theorem not_isTernarySubalgebra_pair_of_repr_ne {ω : ℂ} {i j m : Fin 8}
    (hmi : m ≠ i) (hmj : m ≠ j)
    (hne : (cubicGBasis ω).repr (Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i)) m ≠ 0) :
    ¬ IsTernarySubalgebra (cubicGPairSpan ω i j) := by
  intro hsub
  have hmem : Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) ∈ cubicGPairSpan ω i j :=
    (isTernarySubalgebra_iff _).mp hsub
      (cubicG_mem_cubicGPairSpan_left ω i j)
      (cubicG_mem_cubicGPairSpan_right ω i j)
      (cubicG_mem_cubicGPairSpan_left ω i j)
  exact hne (mem_cubicGPairSpan_iff.mp hmem m hmi hmj)

private theorem not_isTernarySubalgebra_pair_of_swap {ω : ℂ} {i j i' j' m : Fin 8}
    (hi : cubicSwapAut ω (cubicG ω i) = cubicG ω i')
    (hj : cubicSwapAut ω (cubicG ω j) = cubicG ω j')
    (hmi : m ≠ i') (hmj : m ≠ j')
    (hne : (cubicGBasis ω).repr
      (cubicSwapAut ω (Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i))) m ≠ 0) :
    ¬ IsTernarySubalgebra (cubicGPairSpan ω i' j') := by
  refine not_isTernarySubalgebra_pair_of_repr_ne hmi hmj ?_
  rwa [← hi, ← hj, ← (cubicSwapAut ω).map_br]

private theorem not_isTernarySubalgebra_non_subalg {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {i j : Fin 8} (hij : i < j) (hnab : (i, j) ∉ cubicAbelianPairs)
    (hnt2 : (i, j) ∉ cubicTypeIIPairs) :
    ¬ IsTernarySubalgebra (cubicGPairSpan ω i j) := by
  have hcases : (i = 0 ∨ i = 1) ∧ (2 ≤ j.val) := by
    revert i j hij hnab hnt2; decide
  rcases hcases with ⟨rfl | rfl, hj2⟩
  · have hjv : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 3) (by decide) (by decide) ?_
      rw [repr_br_G0_G_F1, not_subalg_F1_G2_F1_coord3 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 2) (by decide) (by decide) ?_
      rw [repr_br_G0_G_F1, not_subalg_F1_G3_F1_coord2 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 0) (j' := 4) (m := 5)
        (cubicSwapAut_G1 ω) (cubicSwapAut_G2 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G1_G_F2, not_subalg_F2_G2_F2_coord3 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 0) (j' := 5) (m := 4)
        (cubicSwapAut_G1 ω) (cubicSwapAut_G3 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G1_G_F2, not_subalg_F2_G3_F2_coord2 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 5) (by decide) (by decide) ?_
      rw [repr_br_G0_G_F1, not_subalg_F1_G6_F1_coord5 hω]; norm_num
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 3) (by decide) (by decide) ?_
      rw [repr_br_G0_G_F1, not_subalg_F1_G7_F1_coord3 hω]; norm_num
  · have hjv : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 3) (by decide) (by decide) ?_
      rw [repr_br_G1_G_F2, not_subalg_F2_G2_F2_coord3 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_repr_ne (m := 2) (by decide) (by decide) ?_
      rw [repr_br_G1_G_F2, not_subalg_F2_G3_F2_coord2 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 1) (j' := 4) (m := 5)
        (cubicSwapAut_G0 ω) (cubicSwapAut_G2 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G0_G_F1, not_subalg_F1_G2_F1_coord3 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 1) (j' := 5) (m := 4)
        (cubicSwapAut_G0 ω) (cubicSwapAut_G3 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G0_G_F1, not_subalg_F1_G3_F1_coord2 hω]; norm_num [Complex.I_ne_zero]
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 1) (j' := 6) (m := 5)
        (cubicSwapAut_G0 ω) (cubicSwapAut_G7 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G0_G_F1, not_subalg_F1_G7_F1_coord3 hω]; norm_num
    · refine not_isTernarySubalgebra_pair_of_swap (i' := 1) (j' := 7) (m := 3)
        (cubicSwapAut_G0 ω) (cubicSwapAut_G6 ω) (by decide) (by decide) ?_
      rw [repr_cubicSwapAut]; dsimp only
      rw [repr_br_G0_G_F1, not_subalg_F1_G6_F1_coord5 hω]; norm_num

/-- Complete classification of all `28` pairs `i < j` in `Fin 8` (Theorem 3): `⟨G_i, G_j⟩` is a
ternary subalgebra iff `(i, j) ∈ cubicAbelianPairs ∨ (i, j) ∈ cubicTypeIIPairs`. -/
theorem isTernarySubalgebra_cubicGPairSpan_iff {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {i j : Fin 8} (hij : i < j) :
    IsTernarySubalgebra (cubicGPairSpan ω i j) ↔
      (i, j) ∈ cubicAbelianPairs ∨ (i, j) ∈ cubicTypeIIPairs := by
  constructor
  · intro hsub
    by_contra hnot
    rw [not_or] at hnot
    exact not_isTernarySubalgebra_non_subalg hω hij hnot.1 hnot.2 hsub
  · rintro (hab | ht2)
    · exact isTernarySubalgebra_cubicGPairSpan_of_mem_abelian hω hab
    · exact isTernarySubalgebra_cubicGPairSpan_of_mem_typeII hω ht2

end Papers.arxiv_2510_23433
