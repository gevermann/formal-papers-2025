module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrés
   Pérez-Rodríguez, "A note on complete evolution algebras", arXiv:2512.12418,
   https://arxiv.org/abs/2512.12418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Complete
public import Papers.arxiv_2512_12418.ProperSubalgebras

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 3.2: Characterising Complete Evolution Algebras

Formalization of Section 3.2 of Xabier García-Martínez and Andrés
Pérez-Rodríguez, *A note on complete evolution algebras* (`arXiv:2512.12418`), resolving
Conjectures 5.2 and 5.3 of Camacho, Khudoyberdiyev, and Omirov (2019):

1. **Natural-vector obstruction and Theorem 3.2**:
   - `vector_two_support_not_naturalVector`: any vector supported on at least two natural basis
     elements whose squares are linearly independent fails to be a natural vector
     (`conjectures_evolution.tex:278-279`, using `[BCS_22, Theorem 2.4]`).
   - `theorem_3_2_regular_not_complete`: every complex regular evolution algebra of dimension
     greater than one is not complete (`[CKO_19, Conjecture 5.2]`).
   - `theorem_3_2_dim_one_sharpness`: sharpness in dimension $1$ ($\{e_1^2 = e_1\}$ is complete).
2. **Theorem 3.3**:
   - `theorem_3_3_nonNilpotent_complete_classification`: every $n$-dimensional complex
     non-nilpotent complete evolution algebra is isomorphic either to $\{e_1^2 = e_1\} \oplus
     \mathbb{C}^{n-1}$ or to $\{e_1^2 = e_1\} \oplus \widetilde{\mathcal{E}} \oplus
     \mathbb{C}^{n-s-1}$ where $\widetilde{\mathcal{E}}$ is an $s$-dimensional evolution algebra
     of maximal nilpotency index $2^{s-1} + 1$ (`[CKO_19, Conjecture 5.3]`).
   - `theorem_3_3_pairwise_non_isomorphic` and `theorem_3_3_distinct_block_size_non_isomorphic`:
     pairwise non-isomorphism of the two families and across distinct nilpotent block sizes $s$.
3. **Corollary 3.4 (`corollary_3_4_complete_classification`)**:
   - Complete classification of all $n$-dimensional ($n \ge 1$) complex complete evolution algebras
     into the four normal-form families (combining Theorems 3.2 and 3.3 with
     `[CKO_19, Theorem 4.2]`), together with pairwise non-isomorphism for $n \ge 2$
     (`corollary_3_4_pairwise_non_isomorphic`,
     `corollary_3_4_distinct_nilpotent_block_size_non_isomorphic`), the $n = 1$ coincidence note
     (`corollary_3_4_dim_one_coincidence`), and the joint non-vacuity witness
     (`complete_classification_nonvacuous_witness`).

## Main declarations

- `Papers.arxiv_2512_12418.vector_two_support_not_naturalVector`
- `Papers.arxiv_2512_12418.theorem_3_2_regular_not_complete`
- `Papers.arxiv_2512_12418.theorem_3_2_dim_one_sharpness`
- `Papers.arxiv_2512_12418.theorem_3_3_nonNilpotent_complete_classification`
- `Papers.arxiv_2512_12418.theorem_3_3_pairwise_non_isomorphic`
- `Papers.arxiv_2512_12418.theorem_3_3_distinct_block_size_non_isomorphic`
- `Papers.arxiv_2512_12418.corollary_3_4_complete_classification`
- `Papers.arxiv_2512_12418.corollary_3_4_pairwise_non_isomorphic`
- `Papers.arxiv_2512_12418.corollary_3_4_distinct_nilpotent_block_size_non_isomorphic`
- `Papers.arxiv_2512_12418.corollary_3_4_dim_one_coincidence`
- `Papers.arxiv_2512_12418.complete_classification_nonvacuous_witness`

## Source correspondence

- `conjectures_evolution.tex` (`\label{sec_3}`, Subsection 3.2):
  - Proof outline natural-vector obstruction (`L275-279`):
    `vector_two_support_not_naturalVector`.
  - Theorem 3.2 (`\label{conj_1}`, `L266-268`): `theorem_3_2_regular_not_complete`,
    `theorem_3_2_dim_one_sharpness`.
  - Theorem 3.3 (`\label{conj_2}`, `L269-273`): `theorem_3_3_nonNilpotent_complete_classification`,
    `theorem_3_3_pairwise_non_isomorphic`, `theorem_3_3_distinct_block_size_non_isomorphic`.
  - Corollary 3.4 (`L281-286`): `corollary_3_4_complete_classification`,
    `corollary_3_4_pairwise_non_isomorphic`,
    `corollary_3_4_distinct_nilpotent_block_size_non_isomorphic`,
    `corollary_3_4_dim_one_coincidence`, `complete_classification_nonvacuous_witness`.

## Formalization notes

- Corollary 3.4 (`conjectures_evolution.tex:282-286`): pairwise non-isomorphism of the four
  listed forms holds for $n \ge 2$; for $n = 1$, $\{e_1^2 = e_1\}$ and
  $\{e_1^2 = e_1\} \oplus \mathbb{C}^{1-1}$ are isomorphic (`corollary_3_4_dim_one_coincidence`).
  See `Papers/arxiv_2512_12418/README.md`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_12418

open EvolutionAlgebra

/-! ### 1. Natural-Vector Obstruction and Theorem 3.2 -/

section Theorem32

/-- **Natural-vector obstruction (`conjectures_evolution.tex:278-279`)**: any vector supported on
at least two natural basis elements whose squares are linearly independent fails to be a natural
vector. -/
theorem vector_two_support_not_naturalVector {ι : Type*} [Finite ι] {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    (b : Module.Basis ι ℂ E) (hb : IsNaturalBasis b) {u : E}
    (hli : LinearIndependent ℂ (fun i : support b u ↦ b i * b i))
    (hcard : 2 ≤ (support b u).card) :
    ¬ IsNaturalVector ℂ E u := by
  intro hnat
  have hle := card_support_le_one_of_isNaturalVector_of_linearIndependent b hb hnat hli
  omega

/-- **Theorem 3.2 (`\label{conj_1}`, `[CKO_19, Conjecture 5.2]`)**: let $\mathcal{E}$ be a
complex regular evolution algebra of dimension greater than one. Then $\mathcal{E}$ is not
complete. -/
theorem theorem_3_2_regular_not_complete {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hE : IsEvolutionAlgebra ℂ E)
    (hperf : NonAssocAlgebra.IsPerfect ℂ E) (hdim : 2 ≤ Module.finrank ℂ E) :
    ¬ IsComplete ℂ E :=
  not_isComplete_of_isPerfect hE hperf hdim

/-- **Sharpness in dimension $1$**: the 1-dimensional complex regular evolution algebra
$\{e_1^2 = e_1\}$ (`OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)`) is complete. -/
theorem theorem_3_2_dim_one_sharpness :
    IsComplete ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
  isComplete_ofMatrix_one

end Theorem32

/-! ### 2. Theorem 3.3 -/

section Theorem33

/-- **Theorem 3.3 (`\label{conj_2}`, `[CKO_19, Conjecture 5.3]`)**: let $\mathcal{E}$ be an
$n$-dimensional complex non-nilpotent complete evolution algebra. Then $\mathcal{E}$ is isomorphic
either to $\{e_1^2 = e_1\} \oplus \mathbb{C}^{n-1}$ or to
$\{e_1^2 = e_1\} \oplus \widetilde{\mathcal{E}} \oplus \mathbb{C}^{n-s-1}$, where
$\widetilde{\mathcal{E}}$ is an $s$-dimensional evolution algebra with maximal index of
nilpotency $2^{s-1} + 1$ ($2 \le s$, $s + 1 \le n$). -/
theorem theorem_3_3_nonNilpotent_complete_classification {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hcomp : IsComplete ℂ E)
    (hnotnil : ¬ NonAssocAlgebra.IsNilpotent ℂ E) {n : ℕ} (hdim : Module.finrank ℂ E = n) :
    Nonempty (E ≃ₙₐ[ℂ]
        OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)) ∨
      ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) ℂ),
        2 ≤ s ∧ s + 1 ≤ n ∧
        NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[ℂ]
          OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
            (OfMatrix ω ×
              OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) ℂ))) :=
  exists_iso_idem_of_not_isNilpotent_of_isComplete hcomp hnotnil hdim

/-- The two non-nilpotent normal-form families in Theorem 3.3 are non-isomorphic. -/
theorem theorem_3_3_pairwise_non_isomorphic {n s : ℕ} (hs : 2 ≤ s) (hsn : s + 1 ≤ n)
    (ω : Matrix (Fin s) (Fin s) ℂ)
    (hidx : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω) (2 ^ (s - 1) + 1)) :
    IsEmpty
      ((OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)) ≃ₙₐ[ℂ]
        (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          (OfMatrix ω ×
            OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) ℂ)))) :=
  (pairwise_nonIso_complete_families (by omega : 2 ≤ n) hs (by omega : s ≤ n) ω hidx
    hs hsn ω hidx).2.2.2.2.2

/-- Within the second family of Theorem 3.3, distinct nilpotent block sizes $s_1 \neq s_2$ yield
non-isomorphic evolution algebras (distinguished by $\dim \mathcal{E}^2 = s$). -/
theorem theorem_3_3_distinct_block_size_non_isomorphic {n s₁ s₂ : ℕ}
    (hs₁ : 2 ≤ s₁) (_hs₁n : s₁ + 1 ≤ n) (ω₁ : Matrix (Fin s₁) (Fin s₁) ℂ)
    (hidx₁ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₁) (2 ^ (s₁ - 1) + 1))
    (hs₂ : 2 ≤ s₂) (_hs₂n : s₂ + 1 ≤ n) (ω₂ : Matrix (Fin s₂) (Fin s₂) ℂ)
    (hidx₂ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₂) (2 ^ (s₂ - 1) + 1))
    (hne : s₁ ≠ s₂) :
    IsEmpty
      ((OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          (OfMatrix ω₁ ×
            OfMatrix (0 : Matrix (Fin (n - s₁ - 1)) (Fin (n - s₁ - 1)) ℂ))) ≃ₙₐ[ℂ]
        (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          (OfMatrix ω₂ ×
            OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) ℂ)))) := by
  refine ⟨fun e ↦ hne ?_⟩
  have : Module.Finite ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have : Module.Finite ℂ (OfMatrix ω₁) := Module.Finite.of_basis (stdBasis ω₁)
  have : Module.Finite ℂ (OfMatrix ω₂) := Module.Finite.of_basis (stdBasis ω₂)
  have : Module.Finite ℂ (OfMatrix (0 : Matrix (Fin (n - s₁ - 1)) (Fin (n - s₁ - 1)) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have : Module.Finite ℂ (OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have hfin := finrank_squareSubmodule_eq_of_equiv e
  have h1 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ
      (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
        (OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁ - 1)) (Fin (n - s₁ - 1)) ℂ)))) = s₁ := by
    rw [finrank_squareSubmodule_prod, finrank_squareSubmodule_ofMatrix_one,
      finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by simp; omega)
        (isEvolutionAlgebra_ofMatrix ω₁) (finrank_ofMatrix ω₁) (by simpa using hidx₁),
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
    simp
    omega
  have h2 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ
      (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
        (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) ℂ)))) = s₂ := by
    rw [finrank_squareSubmodule_prod, finrank_squareSubmodule_ofMatrix_one,
      finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by simp; omega)
        (isEvolutionAlgebra_ofMatrix ω₂) (finrank_ofMatrix ω₂) (by simpa using hidx₂),
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
    simp
    omega
  omega

end Theorem33

/-! ### 3. Corollary 3.4 -/

section Corollary34

/-- **Corollary 3.4**: every $n$-dimensional ($n \ge 1$) complex complete evolution algebra is
isomorphic to one of the four families:
1. $\{e_1^2 = e_1\}$ ($n = 1$),
2. $\mathbb{C}^n$ or $\widetilde{\mathcal{E}} \oplus \mathbb{C}^{n-s}$ ($2 \le s \le n$),
3. $\{e_1^2 = e_1\} \oplus \mathbb{C}^{n-1}$ ($n \ge 2$),
4. $\{e_1^2 = e_1\} \oplus \widetilde{\mathcal{E}} \oplus \mathbb{C}^{n-s-1}$
   ($2 \le s$, $s + 1 \le n$). -/
theorem corollary_3_4_complete_classification {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hcomp : IsComplete ℂ E) {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℂ E = n) :
    (n = 1 ∧ Nonempty (E ≃ₙₐ[ℂ] OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ))) ∨
    (Nonempty (E ≃ₙₐ[ℂ] OfMatrix (0 : Matrix (Fin n) (Fin n) ℂ)) ∨
      ∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) ℂ),
        2 ≤ s ∧ s ≤ n ∧
        NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
        Nonempty (E ≃ₙₐ[ℂ]
          OfMatrix ω × OfMatrix (0 : Matrix (Fin (n - s)) (Fin (n - s)) ℂ))) ∨
    Nonempty (E ≃ₙₐ[ℂ]
      OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
        OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)) ∨
    (∃ (s : ℕ) (ω : Matrix (Fin s) (Fin s) ℂ),
      2 ≤ s ∧ s + 1 ≤ n ∧
      NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω) (2 ^ (s - 1) + 1) ∧
      Nonempty (E ≃ₙₐ[ℂ]
        OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          (OfMatrix ω ×
            OfMatrix (0 : Matrix (Fin (n - s - 1)) (Fin (n - s - 1)) ℂ)))) :=
  exists_iso_complete_classification hcomp hn hdim

/-- For $n \ge 2$, the complete evolution algebra normal-form families in Corollary 3.4 are
pairwise non-isomorphic. -/
theorem corollary_3_4_pairwise_non_isomorphic {n s₁ s₂ : ℕ} (hn : 2 ≤ n)
    (hs₁ : 2 ≤ s₁) (hs₁n : s₁ ≤ n) (ω₁ : Matrix (Fin s₁) (Fin s₁) ℂ)
    (hidx₁ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₁) (2 ^ (s₁ - 1) + 1))
    (hs₂ : 2 ≤ s₂) (hs₂n : s₂ + 1 ≤ n) (ω₂ : Matrix (Fin s₂) (Fin s₂) ℂ)
    (hidx₂ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₂) (2 ^ (s₂ - 1) + 1)) :
    let E₂₀ := OfMatrix (0 : Matrix (Fin n) (Fin n) ℂ)
    let E₂ := OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) ℂ)
    let E₃ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
      OfMatrix (0 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)
    let E₄ := OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
      (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂ - 1)) (Fin (n - s₂ - 1)) ℂ))
    IsEmpty (E₂₀ ≃ₙₐ[ℂ] E₂) ∧
    IsEmpty (E₂₀ ≃ₙₐ[ℂ] E₃) ∧
    IsEmpty (E₂₀ ≃ₙₐ[ℂ] E₄) ∧
    IsEmpty (E₂ ≃ₙₐ[ℂ] E₃) ∧
    IsEmpty (E₂ ≃ₙₐ[ℂ] E₄) ∧
    IsEmpty (E₃ ≃ₙₐ[ℂ] E₄) :=
  pairwise_nonIso_complete_families hn hs₁ hs₁n ω₁ hidx₁ hs₂ hs₂n ω₂ hidx₂

/-- For $n = 1$, $\{e_1^2 = e_1\}$ and $\{e_1^2 = e_1\} \oplus \mathbb{C}^{1-1}$ are isomorphic
(documenting the $n \ge 2$ scope of pairwise non-isomorphism in Corollary 3.4). -/
def corollary_3_4_dim_one_coincidence :
    OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ≃ₙₐ[ℂ]
      (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
        OfMatrix (0 : Matrix (Fin 0) (Fin 0) ℂ)) where
  toFun x := (x, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl
    ((ofMatrixEquiv (0 : Matrix (Fin 0) (Fin 0) ℂ)).injective (funext fun i ↦ Fin.elim0 i))
  map_add' _ _ := Prod.ext rfl (add_zero (0 : OfMatrix (0 : Matrix (Fin 0) (Fin 0) ℂ))).symm
  map_smul' c _ := Prod.ext rfl (smul_zero c).symm
  map_mul' _ _ := Prod.ext rfl (mul_zero (0 : OfMatrix (0 : Matrix (Fin 0) (Fin 0) ℂ))).symm

/-- Within the nilpotent family of Corollary 3.4, distinct maximal-index block sizes
$s_1 \neq s_2$ yield non-isomorphic evolution algebras (distinguished by
$\dim \mathcal{E}^2 = s - 1$). -/
theorem corollary_3_4_distinct_nilpotent_block_size_non_isomorphic {n s₁ s₂ : ℕ}
    (hs₁ : 2 ≤ s₁) (_hs₁n : s₁ ≤ n) (ω₁ : Matrix (Fin s₁) (Fin s₁) ℂ)
    (hidx₁ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₁) (2 ^ (s₁ - 1) + 1))
    (hs₂ : 2 ≤ s₂) (_hs₂n : s₂ ≤ n) (ω₂ : Matrix (Fin s₂) (Fin s₂) ℂ)
    (hidx₂ : NonAssocAlgebra.IsNilpotentOfIndex ℂ (OfMatrix ω₂) (2 ^ (s₂ - 1) + 1))
    (hne : s₁ ≠ s₂) :
    IsEmpty
      ((OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) ℂ)) ≃ₙₐ[ℂ]
        (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂)) (Fin (n - s₂)) ℂ))) := by
  refine ⟨fun e ↦ hne ?_⟩
  have : Module.Finite ℂ (OfMatrix ω₁) := Module.Finite.of_basis (stdBasis ω₁)
  have : Module.Finite ℂ (OfMatrix ω₂) := Module.Finite.of_basis (stdBasis ω₂)
  have : Module.Finite ℂ (OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have : Module.Finite ℂ (OfMatrix (0 : Matrix (Fin (n - s₂)) (Fin (n - s₂)) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have hfin := finrank_squareSubmodule_eq_of_equiv e
  have h1 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ
      (OfMatrix ω₁ × OfMatrix (0 : Matrix (Fin (n - s₁)) (Fin (n - s₁)) ℂ))) = s₁ - 1 := by
    rw [finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by simp; omega)
        (isEvolutionAlgebra_ofMatrix ω₁) (finrank_ofMatrix ω₁) (by simpa using hidx₁),
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
    simp
  have h2 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ
      (OfMatrix ω₂ × OfMatrix (0 : Matrix (Fin (n - s₂)) (Fin (n - s₂)) ℂ))) = s₂ - 1 := by
    rw [finrank_squareSubmodule_prod,
      finrank_squareSubmodule_eq_of_isNilpotentOfIndex (by simp; omega)
        (isEvolutionAlgebra_ofMatrix ω₂) (finrank_ofMatrix ω₂) (by simpa using hidx₂),
      squareSubmodule_ofMatrix_zero, finrank_bot, add_zero]
    simp
  omega

/-- Joint-hypothesis non-vacuity witness for Theorems 3.2, 3.3, and Corollary 3.4 on
non-degenerate 2-dimensional complex evolution algebras. -/
theorem complete_classification_nonvacuous_witness :
    (IsEvolutionAlgebra ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      NonAssocAlgebra.IsPerfect ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      2 ≤ Module.finrank ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    (IsComplete ℂ
        (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      ¬ NonAssocAlgebra.IsNilpotent ℂ
        (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      Module.finrank ℂ
        (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ×
          OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 2) := by
  have : Module.Finite ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  have : Module.Finite ℂ (OfMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Module.Finite.of_basis (stdBasis _)
  refine ⟨⟨isEvolutionAlgebra_ofMatrix _, (isPerfect_ofMatrix_iff_det_ne_zero _).mpr (by simp),
    ?_⟩, ⟨isComplete_ofMatrix_one_prod_zero 1, not_isNilpotent_ofMatrix_one_prod, ?_⟩⟩
  · rw [finrank_ofMatrix, Fintype.card_fin]
  · rw [Module.finrank_prod, finrank_ofMatrix, finrank_ofMatrix, Fintype.card_fin]

end Corollary34

end Papers.arxiv_2512_12418
