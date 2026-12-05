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

public import Papers.arxiv_2510_23433.CubicMatrixTrace
public import Papers.arxiv_2510_23433.StructureConstants
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Basis-Span Subspaces, Coordinate Swap Automorphism, and Subalgebra Helpers for `𝔐ᶜ₂`

Shared foundational infrastructure for Section 5B of `arXiv:2510.23433v1` (lines 878–913) under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:
- Basis-span subspaces `cubicGSpan ω I` (`⟨G_{i₁}, …, G_{i_k}⟩`) and `cubicGPairSpan ω i j`,
  exact dimension formulas (`finrank_cubicGSpan`, `finrank_cubicGPairSpan`), and explicit
  coordinate bases `cubicGSpanBasis` and `cubicGPairBasis`.
- Involutive ternary `ω`-Lie automorphism `cubicSwapAut ω` swapping `G₁ ↔ G₂`, `G₃ ↔ G₅`,
  `G₄ ↔ G₆`, and `G₇ ↔ G₈`, together with its coordinate action `repr_cubicSwapAut`.
- Shared bracket identities (`cubic_br_cyclic_shift_one`, `cubic_br_cyclic_shift_two`,
  `cubic_br_self_self_eq_zero`, `br_aba_eq_of_hω`, `br_aba_check`, `br_pair_comb`), closure
  criteria (`isTernarySubalgebra_span`, `isTernarySubalgebra_pair_of_br`), and 2-dimensional
  model equivalences (`pairSubalgEquivTwoDimModel`).

## Source correspondence
`preprint.tex` (`arXiv:2510.23433v1`), Section 5B, lines 878–879:
- `cubicGSpan`, `cubicGPairSpan`, `finrank_cubicGSpan`, `finrank_cubicGPairSpan`,
  `cubicGSpanBasis`, `cubicGPairBasis`, `cubicSwapAut`.
-/

public section

namespace Papers.arxiv_2510_23433

open Complex BigOperators

/-! ### Part 1: Basis-Span Notation `⟨G_{i₁}, …, G_{i_k}⟩` and Dimension Formulas -/

/-- The subspace `⟨G_{i₁}, …, G_{i_k}⟩` of `CubicOmegaLie ω 2` spanned by `(cubicG ω) '' I`. -/
noncomputable def cubicGSpan (ω : ℂ) (I : Finset (Fin 8)) : Submodule ℂ (CubicOmegaLie ω 2) :=
  Submodule.span ℂ (cubicG ω '' (I : Set (Fin 8)))

/-- Definitional characterization of `cubicGSpan`. -/
theorem cubicGSpan_def (ω : ℂ) (I : Finset (Fin 8)) :
    cubicGSpan ω I = Submodule.span ℂ (cubicG ω '' (I : Set (Fin 8))) := by rfl

@[simp] theorem mem_cubicGSpan_iff {ω : ℂ} {I : Finset (Fin 8)} {X : CubicOmegaLie ω 2} :
    X ∈ cubicGSpan ω I ↔ ∀ m : Fin 8, m ∉ I → (cubicGBasis ω).repr X m = 0 := by
  let b := cubicGBasis ω
  have himg : cubicG ω '' (I : Set (Fin 8)) = b '' (I : Set (Fin 8)) := by
    ext x; simp [b]
  rw [cubicGSpan, himg]
  constructor
  · intro hX m hm
    have hle : Submodule.span ℂ (b '' (I : Set (Fin 8))) ≤
        LinearMap.ker (Finsupp.lapply m ∘ₗ (b.repr : CubicOmegaLie ω 2 →ₗ[ℂ] (Fin 8 →₀ ℂ))) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne (fun heq ↦ hm (heq ▸ hi))
    exact hle hX
  · intro hX
    rw [← b.sum_repr X]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    by_cases hm : m ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)
    · rw [hX m hm, zero_smul]; exact Submodule.zero_mem _

/-- Every generator `cubicG ω m` for `m ∈ I` belongs to `cubicGSpan ω I`. -/
theorem cubicG_mem_cubicGSpan (ω : ℂ) {I : Finset (Fin 8)} {m : Fin 8} (hm : m ∈ I) :
    cubicG ω m ∈ cubicGSpan ω I :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- Dimension `finrank ℂ (cubicGSpan ω I) = I.card`. -/
theorem finrank_cubicGSpan (ω : ℂ) (I : Finset (Fin 8)) :
    Module.finrank ℂ (cubicGSpan ω I) = I.card := by
  have himg : cubicG ω '' (I : Set (Fin 8)) = (cubicGBasis ω) '' (I : Set (Fin 8)) := by
    ext x; simp
  have hli : LinearIndepOn ℂ id ((cubicGBasis ω) '' (I : Set (Fin 8))) :=
    ((cubicGBasis ω).linearIndepOn (I : Set (Fin 8))).id_image
  rw [cubicGSpan, himg, finrank_span_set_eq_ncard hli,
    Set.ncard_image_of_injective _ (cubicGBasis ω).injective, Set.ncard_coe_finset]

/-- The 2-generator subspace `⟨G_i, G_j⟩` of `CubicOmegaLie ω 2`. -/
noncomputable def cubicGPairSpan (ω : ℂ) (i j : Fin 8) : Submodule ℂ (CubicOmegaLie ω 2) :=
  Submodule.span ℂ {cubicG ω i, cubicG ω j}

/-- Definitional characterization of `cubicGPairSpan`. -/
theorem cubicGPairSpan_def (ω : ℂ) (i j : Fin 8) :
    cubicGPairSpan ω i j = Submodule.span ℂ {cubicG ω i, cubicG ω j} := by rfl

/-- Identifies `cubicGPairSpan ω i j` with `cubicGSpan ω {i, j}`. -/
theorem cubicGPairSpan_eq_cubicGSpan (ω : ℂ) (i j : Fin 8) :
    cubicGPairSpan ω i j = cubicGSpan ω {i, j} := by
  rw [cubicGPairSpan, cubicGSpan, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton]

/-- The first generator `cubicG ω i` belongs to `cubicGPairSpan ω i j`. -/
theorem cubicG_mem_cubicGPairSpan_left (ω : ℂ) (i j : Fin 8) :
    cubicG ω i ∈ cubicGPairSpan ω i j := by
  rw [cubicGPairSpan_def]; exact Submodule.subset_span (Set.mem_insert _ _)

/-- The second generator `cubicG ω j` belongs to `cubicGPairSpan ω i j`. -/
theorem cubicG_mem_cubicGPairSpan_right (ω : ℂ) (i j : Fin 8) :
    cubicG ω j ∈ cubicGPairSpan ω i j := by
  rw [cubicGPairSpan_def]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

@[simp] theorem mem_cubicGPairSpan_iff {ω : ℂ} {i j : Fin 8} {X : CubicOmegaLie ω 2} :
    X ∈ cubicGPairSpan ω i j ↔ ∀ m : Fin 8, m ≠ i → m ≠ j → (cubicGBasis ω).repr X m = 0 := by
  rw [cubicGPairSpan_eq_cubicGSpan, mem_cubicGSpan_iff]
  simp [Finset.mem_insert, Finset.mem_singleton, not_or]

/-- Dimension `finrank ℂ (cubicGPairSpan ω i j) = 2` whenever `i ≠ j`. -/
theorem finrank_cubicGPairSpan (ω : ℂ) {i j : Fin 8} (hij : i ≠ j) :
    Module.finrank ℂ (cubicGPairSpan ω i j) = 2 := by
  rw [cubicGPairSpan_eq_cubicGSpan, finrank_cubicGSpan, Finset.card_pair hij]

private noncomputable def cubicGSpanVec {ω : ℂ} {k : ℕ} (idx : Fin k → Fin 8)
    (I : Finset (Fin 8)) (hI : ∀ m : Fin 8, m ∈ I ↔ ∃ a : Fin k, idx a = m)
    (a : Fin k) : cubicGSpan ω I :=
  ⟨cubicG ω (idx a), cubicG_mem_cubicGSpan ω ((hI (idx a)).mpr ⟨a, rfl⟩)⟩

/-- Explicit `Fin k`-indexed basis on `cubicGSpan ω I` when `idx : Fin k → Fin 8`
enumerates `I`. -/
noncomputable def cubicGSpanBasis {ω : ℂ} {k : ℕ} (idx : Fin k → Fin 8)
    (hinj : Function.Injective idx) (I : Finset (Fin 8))
    (hI : ∀ m : Fin 8, m ∈ I ↔ ∃ a : Fin k, idx a = m) :
    Module.Basis (Fin k) ℂ (cubicGSpan ω I) := by
  refine Module.Basis.mk (v := cubicGSpanVec idx I hI) ?_ ?_
  · have hcomp : ((cubicGSpan ω I).subtype ∘ cubicGSpanVec idx I hI) =
        fun a ↦ cubicGBasis ω (idx a) := by
      funext a; simp [cubicGSpanVec]
    refine LinearIndependent.of_comp (cubicGSpan ω I).subtype ?_
    rw [hcomp]
    exact (cubicGBasis ω).linearIndependent.comp idx hinj
  · intro ⟨X, hX⟩ _
    have hX' : X = ∑ a : Fin k, (cubicGBasis ω).repr X (idx a) • cubicG ω (idx a) := by
      have hcoord := mem_cubicGSpan_iff.mp hX
      conv_lhs => rw [← (cubicGBasis ω).sum_repr X]
      symm
      calc
        ∑ a : Fin k, (cubicGBasis ω).repr X (idx a) • cubicG ω (idx a) =
            ∑ m ∈ Finset.image idx Finset.univ,
              (cubicGBasis ω).repr X m • cubicGBasis ω m := by
          rw [Finset.sum_image fun a _ b _ h ↦ hinj h]; simp
        _ = ∑ m : Fin 8, (cubicGBasis ω).repr X m • cubicGBasis ω m := by
          refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
          have hmI : m ∉ I := by
            intro hmemI
            obtain ⟨a, ha⟩ := (hI m).mp hmemI
            exact hm (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
          rw [hcoord m hmI, zero_smul]
    have hsub : (⟨X, hX⟩ : cubicGSpan ω I) =
        ∑ a : Fin k, (cubicGBasis ω).repr X (idx a) • cubicGSpanVec idx I hI a := by
      ext1
      simpa [cubicGSpanVec] using hX'
    rw [hsub]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

@[simp] theorem coe_cubicGSpanBasis {ω : ℂ} {k : ℕ} (idx : Fin k → Fin 8)
    (hinj : Function.Injective idx) (I : Finset (Fin 8))
    (hI : ∀ m : Fin 8, m ∈ I ↔ ∃ a : Fin k, idx a = m) (a : Fin k) :
    ((cubicGSpanBasis idx hinj I hI a : cubicGSpan ω I) : CubicOmegaLie ω 2) =
      cubicG ω (idx a) := by
  simp [cubicGSpanBasis, cubicGSpanVec]

private theorem pair_idx_injective {i j : Fin 8} (hij : i ≠ j) :
    Function.Injective (![i, j] : Fin 2 → Fin 8) :=
  fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hij.symm]

private theorem mem_pair_iff_exists_fin2 (i j m : Fin 8) :
    m ∈ ({i, j} : Finset (Fin 8)) ↔ ∃ a : Fin 2, ![i, j] a = m := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]

/-- Basis `⟨G_i, G_j⟩` indexed by `Fin 2` for `i ≠ j`. -/
noncomputable def cubicGPairBasis (ω : ℂ) {i j : Fin 8} (hij : i ≠ j) :
    Module.Basis (Fin 2) ℂ (cubicGPairSpan ω i j) :=
  (cubicGSpanBasis ![i, j] (pair_idx_injective hij) {i, j} (mem_pair_iff_exists_fin2 i j)).map
    (LinearEquiv.ofEq _ _ (cubicGPairSpan_eq_cubicGSpan ω i j).symm)

@[simp] theorem coe_cubicGPairBasis_zero (ω : ℂ) {i j : Fin 8} (hij : i ≠ j) :
    ((cubicGPairBasis ω hij 0 : cubicGPairSpan ω i j) : CubicOmegaLie ω 2) = cubicG ω i := by
  rw [cubicGPairBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, coe_cubicGSpanBasis]
  rfl

@[simp] theorem coe_cubicGPairBasis_one (ω : ℂ) {i j : Fin 8} (hij : i ≠ j) :
    ((cubicGPairBasis ω hij 1 : cubicGPairSpan ω i j) : CubicOmegaLie ω 2) = cubicG ω j := by
  rw [cubicGPairBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, coe_cubicGSpanBasis]
  rfl

/-! ### Part 2: Coordinate Swap Automorphism `cubicSwapAut` -/

private def cubicMatrixSwap (M : CubicMatrix 2) : CubicMatrix 2 :=
  fun i j k ↦ M (Equiv.swap 0 1 j) (Equiv.swap 0 1 i) (Equiv.swap 0 1 k)

private theorem cubicMul_swap (X Y Z : CubicMatrix 2) :
    cubicMul (cubicMatrixSwap X) (cubicMatrixSwap Y) (cubicMatrixSwap Z) =
      cubicMatrixSwap (cubicMul X Y Z) := by
  funext i j k
  simp only [cubicMatrixSwap, cubicMul_apply]
  rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm, ← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.swap_apply_self]

/-- Canonical involutive ternary `ω`-Lie automorphism of `CubicOmegaLie ω 2` flipping indices in
`Fin 2` (`X_{ijk} ↦ X_{(swap j)(swap i)(swap k)}`), swapping `G₁↔G₂`, `G₃↔G₅`, `G₄↔G₆`, `G₇↔G₈`. -/
def cubicSwapAut (ω : ℂ) :
    ComplexTernaryOmegaLieEquiv (CubicOmegaLie ω 2) (CubicOmegaLie ω 2) where
  toFun X := (toCubicMatrix ω 2).symm (cubicMatrixSwap (toCubicMatrix ω 2 X))
  invFun X := (toCubicMatrix ω 2).symm (cubicMatrixSwap (toCubicMatrix ω 2 X))
  map_add' A B := CubicOmegaLie.ext fun i j k ↦ by
    simp only [toCubicMatrix_symm_apply, cubicMatrixSwap, toCubicMatrix_apply,
      CubicOmegaLie.add_apply]
  map_smul' c X := CubicOmegaLie.ext fun i j k ↦ by
    simp only [toCubicMatrix_symm_apply, cubicMatrixSwap, toCubicMatrix_apply,
      CubicOmegaLie.smul_apply, RingHom.id_apply]
  left_inv X := CubicOmegaLie.ext fun i j k ↦ by simp [cubicMatrixSwap]
  right_inv X := CubicOmegaLie.ext fun i j k ↦ by simp [cubicMatrixSwap]
  map_br' X Y Z := (toCubicMatrix ω 2).injective <| by
    simp only [toCubicMatrix_br, LinearEquiv.apply_symm_apply]
    funext i j k
    simp only [omegaCommutator_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cubicMulTernar_br, cubicMul_swap]
    rfl

@[simp] theorem cubicSwapAut_apply (ω : ℂ) (X : CubicOmegaLie ω 2) (i j k : Fin 2) :
    cubicSwapAut ω X i j k = X (Equiv.swap 0 1 j) (Equiv.swap 0 1 i) (Equiv.swap 0 1 k) := by
  change ((toCubicMatrix ω 2).symm (cubicMatrixSwap (toCubicMatrix ω 2 X))) i j k = _
  simp [cubicMatrixSwap]

@[simp] theorem cubicSwapAut_symm (ω : ℂ) : (cubicSwapAut ω).symm = cubicSwapAut ω := by
  have hinvol : ∀ X : CubicOmegaLie ω 2, cubicSwapAut ω (cubicSwapAut ω X) = X := fun X ↦
    CubicOmegaLie.ext fun i j k ↦ by simp [cubicSwapAut_apply]
  apply ComplexTernaryOmegaLieEquiv.ext
  intro X
  calc
    (cubicSwapAut ω).symm X = (cubicSwapAut ω).symm (cubicSwapAut ω (cubicSwapAut ω X)) := by
      rw [hinvol]
    _ = cubicSwapAut ω X := (cubicSwapAut ω).symm_apply_apply _

@[simp] theorem cubicSwapAut_G0 (ω : ℂ) : cubicSwapAut ω (cubicG ω 0) = cubicG ω 1 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicG_zero, cubicG_one]

@[simp] theorem cubicSwapAut_G1 (ω : ℂ) : cubicSwapAut ω (cubicG ω 1) = cubicG ω 0 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubicG_zero, cubicG_one]

@[simp] theorem cubicSwapAut_G2 (ω : ℂ) : cubicSwapAut ω (cubicG ω 2) = cubicG ω 4 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

@[simp] theorem cubicSwapAut_G3 (ω : ℂ) : cubicSwapAut ω (cubicG ω 3) = cubicG ω 5 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

@[simp] theorem cubicSwapAut_G4 (ω : ℂ) : cubicSwapAut ω (cubicG ω 4) = cubicG ω 2 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

@[simp] theorem cubicSwapAut_G5 (ω : ℂ) : cubicSwapAut ω (cubicG ω 5) = cubicG ω 3 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

@[simp] theorem cubicSwapAut_G6 (ω : ℂ) : cubicSwapAut ω (cubicG ω 6) = cubicG ω 7 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

@[simp] theorem cubicSwapAut_G7 (ω : ℂ) : cubicSwapAut ω (cubicG ω 7) = cubicG ω 6 := by
  ext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Coordinate action of `cubicSwapAut ω` in `cubicGBasis ω`, swapping
`0 ↔ 1`, `2 ↔ 4`, `3 ↔ 5`, and `6 ↔ 7`. -/
theorem repr_cubicSwapAut (ω : ℂ) (X : CubicOmegaLie ω 2) (m : Fin 8) :
    (cubicGBasis ω).repr (cubicSwapAut ω X) m =
      (cubicGBasis ω).repr X
        (match m with
          | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 7 | 7 => 6) := by
  have hX := (cubicGBasis ω).sum_repr X
  conv_lhs =>
    rw [← hX]
    change (cubicGBasis ω).repr
      ((cubicSwapAut ω).toLinearEquiv.toLinearMap
        (∑ i : Fin 8, (cubicGBasis ω).repr X i • cubicGBasis ω i)) m
    rw [map_sum (cubicSwapAut ω).toLinearEquiv.toLinearMap]
  simp only [LinearEquiv.coe_coe, ComplexTernaryOmegaLieEquiv.coe_toLinearEquiv, map_smul,
    Fin.sum_univ_eight, cubicGBasis_apply, cubicSwapAut_G0, cubicSwapAut_G1, cubicSwapAut_G2,
    cubicSwapAut_G3, cubicSwapAut_G4, cubicSwapAut_G5, cubicSwapAut_G6, cubicSwapAut_G7]
  simp only [← cubicGBasis_apply, map_add, map_smul, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply]
  fin_cases m <;> simp

/-- `cubicSwapAut ω` maps `0` to `0`. -/
theorem cubicSwapAut_zero (ω : ℂ) : cubicSwapAut ω 0 = 0 :=
  (cubicSwapAut ω).toLinearEquiv.map_zero

/-- `cubicSwapAut ω` preserves negation. -/
theorem cubicSwapAut_neg (ω : ℂ) (X : CubicOmegaLie ω 2) :
    cubicSwapAut ω (-X) = -cubicSwapAut ω X :=
  (cubicSwapAut ω).toLinearEquiv.map_neg X

/-- `cubicSwapAut ω` preserves subtraction. -/
theorem cubicSwapAut_sub (ω : ℂ) (X Y : CubicOmegaLie ω 2) :
    cubicSwapAut ω (X - Y) = cubicSwapAut ω X - cubicSwapAut ω Y :=
  (cubicSwapAut ω).toLinearEquiv.map_sub X Y

/-! ### Part 3: Shared Bracket Identities, Closure Criteria, and 2D Model Bridges -/

/-- For a primitive cube root of unity `ω : ℂ`, `star ω = -1 - ω`. -/
theorem cubic_star_cubeRoot_sub {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : star ω = -1 - ω := by
  linear_combination cubeRoot_add_star_eq_neg_one hω

/-- Cyclic shift `[b, c, a] = star ω • [a, b, c]` in `CubicOmegaLie ω 2`. -/
theorem cubic_br_cyclic_shift_one {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (a b c : CubicOmegaLie ω 2) :
    Ternar.br b c a = star ω • Ternar.br a b c :=
  (toCubicMatrix ω 2).injective <| by
    let _ := cubicMulTernar 2
    rw [toCubicMatrix_br, map_smul, toCubicMatrix_br]
    exact omegaCommutator_omega_conj_symm hω _ _ _

/-- Double cyclic shift `[c, a, b] = ω • [a, b, c]` in `CubicOmegaLie ω 2`. -/
theorem cubic_br_cyclic_shift_two {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (a b c : CubicOmegaLie ω 2) :
    Ternar.br c a b = ω • Ternar.br a b c :=
  (toCubicMatrix ω 2).injective <| by
    let _ := cubicMulTernar 2
    rw [toCubicMatrix_br, map_smul, toCubicMatrix_br]
    exact omegaCommutator_omega_symm hω _ _ _

/-- Diagonal vanishing `[a, a, a] = 0` in `CubicOmegaLie ω 2`. -/
theorem cubic_br_self_self_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (a : CubicOmegaLie ω 2) :
    Ternar.br a a a = 0 :=
  (toCubicMatrix ω 2).injective <| by
    simp only [toCubicMatrix_br, omegaCommutator_apply, map_zero]
    have hsum : (1 : ℂ) + ω + star ω = 0 := one_add_cubeRoot_add_star hω
    funext i j k
    simp only [cubicMulTernar_br, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination (2 * cubicMul (toCubicMatrix ω 2 a) (toCubicMatrix ω 2 a)
      (toCubicMatrix ω 2 a) i j k) * hsum

/-- Explicit `ω`-free expansion of `[X, Y, X]` in `CubicOmegaLie ω 2` using `ω + star ω = -1`. -/
theorem br_aba_eq_of_hω {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (X Y : CubicOmegaLie ω 2) :
    Ternar.br X Y X =
      (2 : ℂ) • (toCubicMatrix ω 2).symm
        (cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 X)) -
      (toCubicMatrix ω 2).symm
        (cubicMul (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X)) -
      (toCubicMatrix ω 2).symm
        (cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y)) := by
  have hsum : ω + star ω = -1 := cubeRoot_add_star_eq_neg_one hω
  ext i j k
  let _ := cubicMulTernar 2
  rw [CubicOmegaLie.br_apply, omegaCommutator_apply, CubicOmegaLie.sub_apply,
    CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply]
  simp only [cubicMulTernar_br, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    toCubicMatrix_symm_apply]
  linear_combination
    (cubicMul (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X) i j k +
      cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y) i j k) * hsum

/-- Entrywise check reducing `Ternar.br X Y X = Z` to an `8`-entry `cubicMul` identity. -/
theorem br_aba_check {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (X Y Z : CubicOmegaLie ω 2)
    (h : ∀ i j k : Fin 2,
      (2 : ℂ) * cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 X) i j k -
        cubicMul (toCubicMatrix ω 2 Y) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X) i j k -
        cubicMul (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 X) (toCubicMatrix ω 2 Y) i j k =
        Z i j k) :
    Ternar.br X Y X = Z := by
  rw [br_aba_eq_of_hω hω]; ext i j k
  simpa only [CubicOmegaLie.sub_apply, CubicOmegaLie.smul_apply, toCubicMatrix_symm_apply] using
    h i j k

/-- Trilinearity criterion showing `Submodule.span ℂ s` is closed under `Ternar.br` whenever all
generator triples have brackets in `Submodule.span ℂ s`. -/
theorem isTernarySubalgebra_span {ω : ℂ} {s : Set (CubicOmegaLie ω 2)}
    (hs : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, Ternar.br a b c ∈ Submodule.span ℂ s) :
    IsTernarySubalgebra (Submodule.span ℂ s) := by
  rw [isTernarySubalgebra_iff]
  let S := Submodule.span ℂ s
  have hL : ∀ {a b c : CubicOmegaLie ω 2},
      a ∈ S → b ∈ s → c ∈ s → Ternar.br a b c ∈ S := by
    intro a b c ha hb hc
    induction ha using Submodule.span_induction with
    | mem x hx => exact hs x hx b hb c hc
    | zero =>
      have h0 : Ternar.br (0 : CubicOmegaLie ω 2) b c = 0 := by
        simpa using CubicOmegaLie.br_smul_left 0 (0 : CubicOmegaLie ω 2) b c
      rw [h0]; exact S.zero_mem
    | add x y _ _ ihx ihy =>
      rw [CubicOmegaLie.br_add_left]; exact S.add_mem ihx ihy
    | smul r x _ ihx =>
      rw [CubicOmegaLie.br_smul_left]; exact S.smul_mem r ihx
  have hM : ∀ {a b c : CubicOmegaLie ω 2},
      a ∈ S → b ∈ S → c ∈ s → Ternar.br a b c ∈ S := by
    intro a b c ha hb hc
    induction hb using Submodule.span_induction with
    | mem y hy => exact hL ha hy hc
    | zero =>
      have h0 : Ternar.br a (0 : CubicOmegaLie ω 2) c = 0 := by
        simpa using CubicOmegaLie.br_smul_mid 0 a (0 : CubicOmegaLie ω 2) c
      rw [h0]; exact S.zero_mem
    | add y₁ y₂ _ _ ihy₁ ihy₂ =>
      rw [CubicOmegaLie.br_add_mid]; exact S.add_mem ihy₁ ihy₂
    | smul r y _ ihy =>
      rw [CubicOmegaLie.br_smul_mid]; exact S.smul_mem r ihy
  intro a b c ha hb hc
  induction hc using Submodule.span_induction with
  | mem z hz => exact hM ha hb hz
  | zero =>
    have h0 : Ternar.br a b (0 : CubicOmegaLie ω 2) = 0 := by
      simpa using CubicOmegaLie.br_smul_right 0 a b (0 : CubicOmegaLie ω 2)
    rw [h0]; exact S.zero_mem
  | add z₁ z₂ _ _ ihz₁ ihz₂ =>
    rw [CubicOmegaLie.br_add_right]; exact S.add_mem ihz₁ ihz₂
  | smul r z _ ihz =>
    rw [CubicOmegaLie.br_smul_right]; exact S.smul_mem r ihz

/-- Expansion of `Ternar.br` on linear combinations of two vectors `u, v : CubicOmegaLie ω 2`
in terms of `[u, v, u]` and `[v, u, v]`. -/
theorem br_pair_comb {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (u v : CubicOmegaLie ω 2)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℂ) :
    Ternar.br (a₁ • u + b₁ • v) (a₂ • u + b₂ • v) (a₃ • u + b₃ • v) =
      (a₁ * b₂ * a₃ + star ω * (b₁ * a₂ * a₃) + ω * (a₁ * a₂ * b₃)) • Ternar.br u v u +
      (b₁ * a₂ * b₃ + star ω * (a₁ * b₂ * b₃) + ω * (b₁ * b₂ * a₃)) • Ternar.br v u v := by
  have haddL := @CubicOmegaLie.br_add_left ω 2
  have haddM := @CubicOmegaLie.br_add_mid ω 2
  have haddR := @CubicOmegaLie.br_add_right ω 2
  have hsmL := @CubicOmegaLie.br_smul_left ω 2
  have hsmM := @CubicOmegaLie.br_smul_mid ω 2
  have hsmR := @CubicOmegaLie.br_smul_right ω 2
  rw [haddL, haddM, haddM, haddR, haddR, haddR, haddR]
  simp only [hsmL, hsmM, hsmR, cubic_br_self_self_eq_zero hω, smul_zero, add_zero, zero_add]
  rw [cubic_br_cyclic_shift_one hω u v u, cubic_br_cyclic_shift_two hω u v u,
    cubic_br_cyclic_shift_one hω v u v, cubic_br_cyclic_shift_two hω v u v]
  module

/-- A 2-generator span `cubicGPairSpan ω i j` is a ternary subalgebra whenever `[G_i, G_j, G_i]`
and `[G_j, G_i, G_j]` lie in `cubicGPairSpan ω i j`. -/
theorem isTernarySubalgebra_pair_of_br {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {i j : Fin 8}
    (h1 : Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) ∈ cubicGPairSpan ω i j)
    (h2 : Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) ∈ cubicGPairSpan ω i j) :
    IsTernarySubalgebra (cubicGPairSpan ω i j) := by
  rw [isTernarySubalgebra_iff]
  intro x y z hx hy hz
  rw [cubicGPairSpan_def, Submodule.mem_span_pair] at hx hy hz
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  rcases hz with ⟨a₃, b₃, rfl⟩
  rw [br_pair_comb hω]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- If `[G_i, G_j, G_i] = 0` and `[G_j, G_i, G_j] = 0`, then all ternary brackets vanish
identically on `cubicGPairSpan ω i j`. -/
theorem pair_br_eq_zero_of_basis {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {i j : Fin 8}
    (h1 : Ternar.br (cubicG ω i) (cubicG ω j) (cubicG ω i) = 0)
    (h2 : Ternar.br (cubicG ω j) (cubicG ω i) (cubicG ω j) = 0) :
    ∀ x y z : cubicGPairSpan ω i j, Ternar.br (x : CubicOmegaLie ω 2) y z = 0 := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  rw [cubicGPairSpan_def, Submodule.mem_span_pair] at hx hy hz
  rcases hx with ⟨a₁, b₁, rfl⟩
  rcases hy with ⟨a₂, b₂, rfl⟩
  rcases hz with ⟨a₃, b₃, rfl⟩
  dsimp only
  rw [br_pair_comb hω, h1, h2, smul_zero, smul_zero, add_zero]

/-- Coercion of scalar multiplication on a `TernaryOmegaLieSubalgebra` of `CubicOmegaLie ω 2`. -/
theorem cubicSubalg_coe_smul {ω : ℂ}
    (S : TernaryOmegaLieSubalgebra ω (CubicOmegaLie ω 2)) (c : ℂ) (x : S) :
    ((c • x : S) : CubicOmegaLie ω 2) = c • (x : CubicOmegaLie ω 2) := by
  rfl

/-- Canonical `ℂ`-linear equivalence between `TernaryOmegaLieSubalgebra.ofSubmodule M hM` and
the underlying `Submodule ℂ (CubicOmegaLie ω 2)` `M`. -/
noncomputable def ofSubmoduleLinearEquiv {ω : ℂ} (M : Submodule ℂ (CubicOmegaLie ω 2))
    (hM : IsTernarySubalgebra M) :
    TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM ≃ₗ[ℂ] M where
  toFun x := ⟨x.1, TernaryOmegaLieSubalgebra.mem_ofSubmodule.mp x.2⟩
  invFun x := ⟨x.1, TernaryOmegaLieSubalgebra.mem_ofSubmodule.mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem coe_ofSubmoduleLinearEquiv {ω : ℂ}
    (M : Submodule ℂ (CubicOmegaLie ω 2)) (hM : IsTernarySubalgebra M)
    (x : TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM) :
    ((ofSubmoduleLinearEquiv M hM x : M) : CubicOmegaLie ω 2) = (x : CubicOmegaLie ω 2) := by
  rfl

@[simp] theorem coe_ofSubmoduleLinearEquiv_symm {ω : ℂ}
    (M : Submodule ℂ (CubicOmegaLie ω 2)) (hM : IsTernarySubalgebra M) (x : M) :
    (((ofSubmoduleLinearEquiv (ω := ω) M hM).symm x :
      TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM) : CubicOmegaLie ω 2) =
      (x : CubicOmegaLie ω 2) := by
  rfl

/-- Builds a `ComplexTernaryOmegaLieEquiv` from a 2-dimensional subalgebra
`TernaryOmegaLieSubalgebra.ofSubmodule M hM` to `TwoDimModel ω a b₁ c d` given a `Fin 2`-basis
`b` satisfying `[u, v, u] = a • u + b₁ • v` and `[v, u, v] = c • u + d • v`. -/
noncomputable def pairSubalgEquivTwoDimModel {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    {M : Submodule ℂ (CubicOmegaLie ω 2)} (hM : IsTernarySubalgebra M)
    (b : Module.Basis (Fin 2) ℂ (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM))
    {u v : CubicOmegaLie ω 2}
    (hb0 : ((b 0 : TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM) :
      CubicOmegaLie ω 2) = u)
    (hb1 : ((b 1 : TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM) :
      CubicOmegaLie ω 2) = v)
    {a b₁ c d : ℂ}
    (h010 : Ternar.br u v u = a • u + b₁ • v)
    (h101 : Ternar.br v u v = c • u + d • v) :
    ComplexTernaryOmegaLieEquiv
      (TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM) (TwoDimModel ω a b₁ c d) :=
  { b.equivFun.trans toFin2.symm with
    map_br' := fun x y z ↦ by
      have hbr0 : Ternar.br (b 0) (b 1) (b 0) = a • b 0 + b₁ • b 1 := Subtype.ext <| by
        change Ternar.br (b 0 : CubicOmegaLie ω 2) (b 1) (b 0) =
          a • (b 0 : CubicOmegaLie ω 2) + b₁ • (b 1 : CubicOmegaLie ω 2)
        rw [hb0, hb1]; exact h010
      have hbr1 : Ternar.br (b 1) (b 0) (b 1) = c • b 0 + d • b 1 := Subtype.ext <| by
        change Ternar.br (b 1 : CubicOmegaLie ω 2) (b 0) (b 1) =
          c • (b 0 : CubicOmegaLie ω 2) + d • (b 1 : CubicOmegaLie ω 2)
        rw [hb0, hb1]; exact h101
      have hcoe : ∀ t : TernaryOmegaLieSubalgebra.ofSubmodule (ω := ω) M hM,
          (t : CubicOmegaLie ω 2) = b.repr t 0 • (b 0 : CubicOmegaLie ω 2) +
            b.repr t 1 • (b 1 : CubicOmegaLie ω 2) :=
        fun t ↦ congrArg Subtype.val ((b.sum_repr t).symm.trans (Fin.sum_univ_two _))
      have hcomb : Ternar.br x y z =
          (b.repr x 0 * b.repr y 1 * b.repr z 0 +
            star ω * (b.repr x 1 * b.repr y 0 * b.repr z 0) +
            ω * (b.repr x 0 * b.repr y 0 * b.repr z 1)) • Ternar.br (b 0) (b 1) (b 0) +
          (b.repr x 1 * b.repr y 0 * b.repr z 1 +
            star ω * (b.repr x 0 * b.repr y 1 * b.repr z 1) +
            ω * (b.repr x 1 * b.repr y 1 * b.repr z 0)) • Ternar.br (b 1) (b 0) (b 1) := by
        apply Subtype.ext
        rw [TernaryOmegaLieSubalgebra.coe_br, hcoe x, hcoe y, hcoe z, br_pair_comb hω]
        rfl
      ext k
      change b.repr (Ternar.br x y z) k = _
      rw [hcomb, hbr0, hbr1]
      fin_cases k <;> simp [Module.Basis.equivFun_apply, Module.Basis.repr_self] }

end Papers.arxiv_2510_23433
