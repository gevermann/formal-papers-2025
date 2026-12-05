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
public import Papers.arxiv_2512_12418.QuadraticSystem

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Section 3.1: Existence of Non-Zero Proper Subalgebras

Formalization of Section 3.1 of Xabier García-Martínez and Andrés
Pérez-Rodríguez, *A note on complete evolution algebras* (`arXiv:2512.12418v1`):

1. **System `\eqref{sist_2}` and 1-to-1 bijection with 1-dimensional subalgebras**:
   - `SatisfiesSist2 M x`: $(x_1^2, \dots, x_n^2)^t = (M^t)^{-1} (x_1, \dots, x_n)^t$.
   - `satisfiesSist2_iff_satisfiesSist1_transpose_inv` and `satisfiesSist2_iff_transpose_mulVec`:
     equivalence with `\eqref{sist_1}` for $(M^t)^{-1}$ and with $M^t (x_1^2, \dots, x_n^2)^t = x$.
   - `isUnit_structureMatrix_of_isPerfect` and `isPerfect_iff_isUnit_structureMatrix_paper`: a
     finite-dimensional evolution algebra is regular ($\mathcal{E}^2 = \mathcal{E}$) iff its
     structure matrix $M_B(\mathcal{E})$ is invertible.
   - `oneDimSubalgOfSol`, `oneDimSubalgOfSol_finrank`, and `oneDimSubalgEquivSist2`: explicit
     1-to-1 correspondence (`[LP_25_regular, Lemma 1]`) between non-zero 1-dimensional subalgebras
     of a regular evolution algebra $\mathcal{E}$ and non-trivial solutions of `\eqref{sist_2}`.
2. **Theorem 3.1 (`theorem_3_1_exists_nonzero_proper_subalgebra`)**:
   - Every complex finite-dimensional evolution algebra $\mathcal{E}$ with $\dim \mathcal{E} \ge 2$
     admits a non-zero proper subalgebra, proved by the paper's exact three-way case split
     (regular via Theorem 2.1, abelian $\mathcal{E}^2 = 0$ via any 1-dimensional subspace, and
     $0 \subsetneq \mathcal{E}^2 \subsetneq \mathcal{E}$ via $\mathcal{E}^2$).
   - `not_exists_nonzero_proper_subalgebra_dim_one` and `theorem_3_1_nonvacuous_witness`:
     sharpness for $\dim \mathcal{E} = 1$ and non-degenerate $2$-dimensional witness.

## Main declarations

- `Papers.arxiv_2512_12418.SatisfiesSist2`
- `Papers.arxiv_2512_12418.satisfiesSist2_iff_transpose_mulVec`
- `Papers.arxiv_2512_12418.isUnit_structureMatrix_of_isPerfect`,
  `Papers.arxiv_2512_12418.isPerfect_iff_isUnit_structureMatrix_paper`
- `Papers.arxiv_2512_12418.oneDimSubalgOfSol`
- `Papers.arxiv_2512_12418.oneDimSubalgOfSol_finrank`
- `Papers.arxiv_2512_12418.oneDimSubalgEquivSist2`
- `Papers.arxiv_2512_12418.theorem_3_1_exists_nonzero_proper_subalgebra`
- `Papers.arxiv_2512_12418.not_exists_nonzero_proper_subalgebra_dim_one`
- `Papers.arxiv_2512_12418.theorem_3_1_nonvacuous_witness`

## Source correspondence

- `conjectures_evolution.tex` (`\label{sec_3}`, Subsection 3.1):
  - System `\eqref{sist_2}` (`L248-254`): `SatisfiesSist2`, `satisfiesSist2_def`,
    `satisfiesSist2_iff`, `satisfiesSist2_iff_satisfiesSist1_transpose_inv`,
    `satisfiesSist2_iff_transpose_mulVec`.
  - Bijection with 1D subalgebras (`L247-255`): `isUnit_structureMatrix_of_isPerfect`,
    `isPerfect_iff_isUnit_structureMatrix_paper`, `oneDimSubalgOfSol`,
    `oneDimSubalgOfSol_finrank`, `oneDimSubalgEquivSist2`.
  - Theorem 3.1 (`L256-261`): `theorem_3_1_exists_nonzero_proper_subalgebra`,
    `not_exists_nonzero_proper_subalgebra_dim_one`, `theorem_3_1_nonvacuous_witness`.

## Formalization notes

- Theorem 3.1 (`conjectures_evolution.tex:256-258`, `arXiv:2512.12418v1`) omits the hypothesis
  $\dim \mathcal{E} \ge 2$; for $\dim \mathcal{E} = 1$ (such as $\{e_1^2 = e_1\}$), the only
  subalgebras are $0$ and $\mathcal{E}$ (`not_exists_nonzero_proper_subalgebra_dim_one`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12418

open EvolutionAlgebra
open scoped Matrix

/-! ### 1. System (3.1) (`\eqref{sist_2}`) and Regularity -/

section System2AndRegularity

/-- The quadratic system `\eqref{sist_2}`:
$(x_1^2, \dots, x_n^2)^t = (M^t)^{-1} (x_1, \dots, x_n)^t$. -/
def SatisfiesSist2 {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, (Mᵀ)⁻¹ i j * x j

theorem satisfiesSist2_def {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist2 M x = (∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, (Mᵀ)⁻¹ i j * x j) := rfl

@[simp, grind =] theorem satisfiesSist2_iff {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist2 M x ↔ ∀ i : Fin n, x i ^ 2 = ∑ j : Fin n, (Mᵀ)⁻¹ i j * x j := Iff.rfl

/-- System `\eqref{sist_2}` for $M$ is literally system `\eqref{sist_1}` for $(M^t)^{-1}$. -/
theorem satisfiesSist2_iff_satisfiesSist1_transpose_inv {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist2 M x ↔ SatisfiesSist1 (Mᵀ)⁻¹ x := Iff.rfl

lemma isUnit_transpose {n : ℕ} {K : Type*} [CommRing K]
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) : IsUnit Mᵀ :=
  (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM)

lemma isUnit_transpose_inv {n : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) : IsUnit (Mᵀ)⁻¹ :=
  (Matrix.isUnit_iff_isUnit_det (Mᵀ)⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hM).ringInverse)

/-- When $M$ is invertible, `SatisfiesSist2 M x` is equivalent to
$M^t (x_1^2, \dots, x_n^2)^t = (x_1, \dots, x_n)^t$, i.e., $\sum_i x_i^2 M_{ij} = x_j$. -/
theorem satisfiesSist2_iff_transpose_mulVec {n : ℕ} {K : Type*} [CommRing K]
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) (x : Fin n → K) :
    SatisfiesSist2 M x ↔ ∀ j : Fin n, ∑ i : Fin n, x i ^ 2 * M i j = x j := by
  have hMT : IsUnit Mᵀ := isUnit_transpose hM
  have hmul_vec : (fun j : Fin n ↦ ∑ i : Fin n, x i ^ 2 * M i j) =
      Mᵀ *ᵥ (fun i : Fin n ↦ x i ^ 2) := by
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  constructor
  · intro hx
    have heq : (fun i : Fin n ↦ x i ^ 2) = (Mᵀ)⁻¹ *ᵥ x := funext hx
    have hmul : Mᵀ *ᵥ (fun i : Fin n ↦ x i ^ 2) = x := by
      rw [heq, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT), Matrix.one_mulVec]
    exact fun j ↦ (congrFun hmul_vec j).trans (congrFun hmul j)
  · intro hx
    have heq : Mᵀ *ᵥ (fun i : Fin n ↦ x i ^ 2) = x := hmul_vec.symm.trans (funext hx)
    have hinv : (fun i : Fin n ↦ x i ^ 2) = (Mᵀ)⁻¹ *ᵥ x := by
      calc (fun i : Fin n ↦ x i ^ 2)
          = ((Mᵀ)⁻¹ * Mᵀ) *ᵥ (fun i : Fin n ↦ x i ^ 2) := by
              rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT),
                Matrix.one_mulVec]
        _ = (Mᵀ)⁻¹ *ᵥ (Mᵀ *ᵥ (fun i : Fin n ↦ x i ^ 2)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = (Mᵀ)⁻¹ *ᵥ x := by rw [heq]
    exact fun i ↦ congrFun hinv i

/-- A finite-dimensional evolution algebra is regular ($\mathcal{E}^2 = \mathcal{E}$) iff its
structure matrix $M_B(\mathcal{E})$ relative to any natural basis $B$ is invertible. -/
theorem isUnit_structureMatrix_of_isPerfect {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K E) :
    IsUnit (structureMatrix b) := by
  have hspan_top : Submodule.span K (Set.range fun i : Fin n ↦ b i * b i) = ⊤ :=
    eq_top_iff.mpr (by rw [← hperf, squareSubmodule_eq_span_mul_self b hb])
  let f : E →ₗ[K] E := b.constr K (fun i : Fin n ↦ b i * b i)
  have hf_range : LinearMap.range f = Submodule.span K (Set.range fun i : Fin n ↦ b i * b i) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, Module.Basis.constr_basis]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨b i, b.constr_basis K _ i⟩)
  have hf_surj : Function.Surjective f :=
    LinearMap.range_eq_top.mp (hf_range.trans hspan_top)
  have hf_inj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hf_surj
  have hli : LinearIndependent K (fun i : Fin n ↦ b i * b i) := by
    have h1 := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf_inj)
    convert h1 using 1
    ext i
    exact (b.constr_basis K (fun i : Fin n ↦ b i * b i) i).symm
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hlin : (∑ i : Fin n, v i • (b i * b i)) = 0 := by
    apply b.repr.injective
    ext j
    rw [map_sum]
    simp_rw [map_smul]
    have hsum_j : ∀ s : Finset (Fin n),
        (∑ i ∈ s, v i • b.repr (b i * b i)) j = ∑ i ∈ s, (v i • b.repr (b i * b i)) j := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_j, map_zero, Finsupp.zero_apply]
    have hrow := congrFun hv_mul j
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.zero_apply] at hrow
    simpa [Finsupp.smul_apply, smul_eq_mul, structureMatrix_apply, mul_comm] using hrow
  exact hv0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hli v hlin i)

/-- A finite-dimensional evolution algebra is regular ($\mathcal{E}^2 = \mathcal{E}$) iff its
structure matrix $M_B(\mathcal{E})$ relative to any natural basis $B$ is invertible. -/
theorem isPerfect_iff_isUnit_structureMatrix_paper {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsPerfect K E ↔ IsUnit (structureMatrix b) :=
  EvolutionAlgebra.isPerfect_iff_isUnit_structureMatrix b hb

end System2AndRegularity

/-! ### 2. 1-to-1 Bijection between 1-Dimensional Subalgebras and System (3.1) -/

section OneDimSubalgebraBijection

/-- Given a natural basis $b$ with invertible structure matrix $M_B(\mathcal{E})$ and a solution $x$
of `\eqref{sist_2}`, the span $K \cdot (\sum_i x_i e_i)$ is closed under multiplication, hence
defines a non-unital subalgebra of $\mathcal{E}$. -/
noncomputable def oneDimSubalgOfSol {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hM : IsUnit (structureMatrix b)) (x : Fin n → K) (hx : SatisfiesSist2 (structureMatrix b) x) :
    NonUnitalSubalgebra K E where
  carrier := Submodule.span K {∑ i : Fin n, x i • b i}
  mul_mem' {u v} hu hv := by
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hu hv ⊢
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨c, rfl⟩ := hv
    set w : E := ∑ i : Fin n, x i • b i
    have hw_sq : w * w = w := by
      simp only [w, Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
      have hdiag : (∑ j : Fin n, ∑ i : Fin n, (x i * x j) • (b i * b j)) =
          ∑ i : Fin n, (x i ^ 2) • (b i * b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [sq]
        · intro j _ hji
          rw [(isNaturalBasis_iff b).mp hb i j hji.symm, smul_zero]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      rw [hdiag]
      simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      exact (satisfiesSist2_iff_transpose_mulVec hM x).mp hx j
    refine ⟨a * c, ?_⟩
    rw [smul_mul_smul, hw_sq]
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb' := Submodule.add_mem _ ha hb'
  smul_mem' c {a} ha := Submodule.smul_mem (Submodule.span K {∑ i : Fin n, x i • b i}) c ha

/-- When $x \neq 0$, the subalgebra `oneDimSubalgOfSol` has dimension $1$. -/
theorem oneDimSubalgOfSol_finrank {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hM : IsUnit (structureMatrix b)) {x : Fin n → K} (hx0 : x ≠ 0)
    (hx : SatisfiesSist2 (structureMatrix b) x) :
    Module.finrank K (oneDimSubalgOfSol b hb hM x hx) = 1 := by
  have hw0 : (∑ i : Fin n, x i • b i) ≠ 0 := by
    intro h0
    exact hx0 (funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent x h0 i)
  exact finrank_span_singleton (K := K) hw0

/-- In a regular finite-dimensional evolution algebra, every 1-dimensional subalgebra $S$
contains a unique non-zero idempotent $u = (\sum x_i^2)^{-1} v$ obtained by rescaling any
non-zero generator $v \in S$. -/
noncomputable def idempotentInOneDimSubalg {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hM : IsUnit (structureMatrix b)) (S : NonUnitalSubalgebra K E)
    (hS : Module.finrank K S = 1) :
    {u : E // u ∈ S ∧ u ≠ 0 ∧ u * u = u} := by
  have : FiniteDimensional K S :=
    FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  have hS_pos : 0 < Module.finrank K S := by omega
  let ex := Module.finrank_pos_iff_exists_ne_zero.mp hS_pos
  let v : E := ex.choose.1
  have hvS : v ∈ S := ex.choose.2
  have hv0 : ex.choose ≠ 0 := ex.choose_spec
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hspan_S : (⊤ : Submodule K S) = Submodule.span K ({ex.choose} : Set S) :=
    (Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_top, hS, finrank_span_singleton (K := K) hv0])).symm
  have hv_sq_mem : (⟨v * v, S.mul_mem hvS hvS⟩ : S) ∈
      Submodule.span K ({ex.choose} : Set S) := by
    rw [← hspan_S]
    exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hv_sq_mem
  let c : K := hv_sq_mem.choose
  have hc_eq : c • ex.choose = ⟨v * v, S.mul_mem hvS hvS⟩ := hv_sq_mem.choose_spec
  have hv_sq : v * v = c • v := (congrArg Subtype.val hc_eq).symm
  have hv_sq_expand :
      v * v = ∑ j : Fin n, (∑ i : Fin n, b.repr v i ^ 2 * structureMatrix b i j) • b j := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
    have hdiag : (∑ j : Fin n, ∑ i : Fin n, (b.repr v i * b.repr v j) • (b i * b j)) =
        ∑ i : Fin n, (b.repr v i ^ 2) • (b i * b i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [sq]
      · intro j _ hji
        rw [(isNaturalBasis_iff b).mp hb i j hji.symm, smul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim
    rw [hdiag]
    simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hv_sq
    have hcoord0 : ∀ j : Fin n, ∑ i : Fin n, b.repr v i ^ 2 * structureMatrix b i j = 0 := by
      have hlin : (∑ j : Fin n, (∑ i : Fin n, b.repr v i ^ 2 * structureMatrix b i j) • b j) = 0 :=
        hv_sq_expand.symm.trans hv_sq
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hlin
    have hmulVec0 : (structureMatrix b)ᵀ *ᵥ (fun i : Fin n ↦ b.repr v i ^ 2) = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoord0 j
    have hsq0 : (fun i : Fin n ↦ b.repr v i ^ 2) = 0 := by
      have hMT : IsUnit (structureMatrix b)ᵀ := isUnit_transpose hM
      calc (fun i : Fin n ↦ b.repr v i ^ 2)
          = ((structureMatrix b)ᵀ⁻¹ * (structureMatrix b)ᵀ) *ᵥ
              (fun i : Fin n ↦ b.repr v i ^ 2) := by
              rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMT),
                Matrix.one_mulVec]
        _ = (structureMatrix b)ᵀ⁻¹ *ᵥ 0 := by rw [← Matrix.mulVec_mulVec, hmulVec0]
        _ = 0 := Matrix.mulVec_zero _
    apply hv_ne
    apply b.repr.injective
    ext i
    have hi2 := congrFun hsq0 i
    simp only [Pi.zero_apply, sq_eq_zero_iff] at hi2
    simp [hi2]
  let u : E := c⁻¹ • v
  have huS : u ∈ S := S.smul_mem c⁻¹ hvS
  have hu_ne : u ≠ 0 := smul_ne_zero (inv_ne_zero hc_ne) hv_ne
  have hu_sq : u * u = u := by
    simp only [u, smul_mul_smul, hv_sq, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
  exact ⟨u, huS, hu_ne, hu_sq⟩

/-- Coordinate vector of the unique non-zero idempotent inside a 1-dimensional subalgebra $S$,
yielding a non-trivial solution of `\eqref{sist_2}`. -/
noncomputable def solOfOneDimSubalg {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hM : IsUnit (structureMatrix b)) (S : NonUnitalSubalgebra K E)
    (hS : Module.finrank K S = 1) :
    {x : Fin n → K // x ≠ 0 ∧ SatisfiesSist2 (structureMatrix b) x} := by
  let idm := idempotentInOneDimSubalg b hb hM S hS
  let u : E := idm.1
  have hu_ne : u ≠ 0 := idm.2.2.1
  have hu_sq : u * u = u := idm.2.2.2
  let x : Fin n → K := fun i ↦ b.repr u i
  have hx0 : x ≠ 0 := by
    intro h0
    apply hu_ne
    apply b.repr.injective
    ext i
    have hi : b.repr u i = 0 := congrFun h0 i
    simp [hi]
  have hu_sum : u = ∑ i : Fin n, x i • b i := (b.sum_repr u).symm
  have hx_sol : SatisfiesSist2 (structureMatrix b) x := by
    rw [satisfiesSist2_iff_transpose_mulVec hM]
    have hu_sq' : (∑ j : Fin n, (∑ i : Fin n, x i ^ 2 * structureMatrix b i j) • b j) =
        ∑ j : Fin n, x j • b j := by
      calc (∑ j : Fin n, (∑ i : Fin n, x i ^ 2 * structureMatrix b i j) • b j)
          = (∑ i : Fin n, x i • b i) * (∑ i : Fin n, x i • b i) := by
              simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
              have hdiag : (∑ j : Fin n, ∑ i : Fin n, (x i * x j) • (b i * b j)) =
                  ∑ i : Fin n, (x i ^ 2) • (b i * b i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_eq_single i]
                · rw [sq]
                · intro j _ hji
                  rw [(isNaturalBasis_iff b).mp hb i j hji.symm, smul_zero]
                · intro hni; exact (hni (Finset.mem_univ i)).elim
              rw [hdiag]
              simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_smul]
        _ = u * u := by rw [← hu_sum]
        _ = u := hu_sq
        _ = ∑ j : Fin n, x j • b j := hu_sum
    have hdiff :
        (∑ j : Fin n, ((∑ i : Fin n, x i ^ 2 * structureMatrix b i j) - x j) • b j) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hu_sq', sub_self]
    intro j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hdiff j)
  exact ⟨x, hx0, hx_sol⟩

/-- The basis expansion of `solOfOneDimSubalg` lies in the 1-dimensional subalgebra $S$. -/
lemma sum_solOfOneDimSubalg_mem {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hM : IsUnit (structureMatrix b)) (S : NonUnitalSubalgebra K E)
    (hS : Module.finrank K S = 1) :
    (∑ i : Fin n, (solOfOneDimSubalg b hb hM S hS).1 i • b i) ∈ S := by
  have hu_sum : (∑ i : Fin n, (solOfOneDimSubalg b hb hM S hS).1 i • b i) =
      (idempotentInOneDimSubalg b hb hM S hS).1 :=
    b.sum_repr (idempotentInOneDimSubalg b hb hM S hS).1
  rw [hu_sum]
  exact (idempotentInOneDimSubalg b hb hM S hS).2.1

/-- **1-to-1 correspondence (`[LP_25_regular, Lemma 1]`)**: for a regular finite-dimensional
evolution algebra $\mathcal{E}$ with natural basis $B$, non-zero 1-dimensional subalgebras of
$\mathcal{E}$ are in canonical bijection with non-trivial solutions of `\eqref{sist_2}`. -/
noncomputable def oneDimSubalgEquivSist2 {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K E) :
    {S : NonUnitalSubalgebra K E // Module.finrank K S = 1} ≃
      {x : Fin n → K // x ≠ 0 ∧ SatisfiesSist2 (structureMatrix b) x} := by
  have hM : IsUnit (structureMatrix b) := isUnit_structureMatrix_of_isPerfect b hb hperf
  refine
    { toFun := fun S ↦ solOfOneDimSubalg b hb hM S.1 S.2
      invFun := fun x ↦
        ⟨oneDimSubalgOfSol b hb hM x.1 x.2.2,
          oneDimSubalgOfSol_finrank b hb hM x.2.1 x.2.2⟩
      left_inv := fun S ↦ ?_
      right_inv := fun x ↦ ?_ }
  · apply Subtype.ext
    have : FiniteDimensional K S.1 :=
      FiniteDimensional.of_injective S.1.toSubmodule.subtype Subtype.val_injective
    set y := (solOfOneDimSubalg b hb hM S.1 S.2).1
    have hy0 := (solOfOneDimSubalg b hb hM S.1 S.2).2.1
    have hy_sol := (solOfOneDimSubalg b hb hM S.1 S.2).2.2
    have hsub_le : oneDimSubalgOfSol b hb hM y hy_sol ≤ S.1 := by
      intro z hz
      change z ∈ Submodule.span K {∑ i : Fin n, y i • b i} at hz
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨a, rfl⟩ := hz
      exact S.1.smul_mem a (sum_solOfOneDimSubalg_mem b hb hM S.1 S.2)
    have hsub_eq : (oneDimSubalgOfSol b hb hM y hy_sol).toSubmodule = S.1.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hsub_le
        ((oneDimSubalgOfSol_finrank b hb hM hy0 hy_sol).trans S.2.symm)
    exact NonUnitalSubalgebra.toSubmodule_injective hsub_eq
  · apply Subtype.ext
    ext i
    set S₀ := oneDimSubalgOfSol b hb hM x.1 x.2.2
    have : FiniteDimensional K S₀ :=
      FiniteDimensional.of_injective S₀.toSubmodule.subtype Subtype.val_injective
    have hS₀ : Module.finrank K S₀ = 1 := oneDimSubalgOfSol_finrank b hb hM x.2.1 x.2.2
    set y := (solOfOneDimSubalg b hb hM S₀ hS₀).1
    have hy_sol := (solOfOneDimSubalg b hb hM S₀ hS₀).2.2
    set w : E := ∑ j : Fin n, x.1 j • b j
    have hw_sq : w * w = w := by
      simp only [w, Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
      have hdiag : (∑ j : Fin n, ∑ i : Fin n, (x.1 i * x.1 j) • (b i * b j)) =
          ∑ i : Fin n, (x.1 i ^ 2) • (b i * b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [sq]
        · intro j _ hji
          rw [(isNaturalBasis_iff b).mp hb i j hji.symm, smul_zero]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      rw [hdiag]
      simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      exact (satisfiesSist2_iff_transpose_mulVec hM x.1).mp x.2.2 j
    set u : E := ∑ j : Fin n, y j • b j
    have hu_sq : u * u = u := by
      simp only [u, Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
      have hdiag : (∑ j : Fin n, ∑ i : Fin n, (y i * y j) • (b i * b j)) =
          ∑ i : Fin n, (y i ^ 2) • (b i * b i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [sq]
        · intro j _ hji
          rw [(isNaturalBasis_iff b).mp hb i j hji.symm, smul_zero]
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      rw [hdiag]
      simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      exact (satisfiesSist2_iff_transpose_mulVec hM y).mp hy_sol j
    have hu_mem : u ∈ S₀ := sum_solOfOneDimSubalg_mem b hb hM S₀ hS₀
    change u ∈ Submodule.span K {w} at hu_mem
    rw [Submodule.mem_span_singleton] at hu_mem
    obtain ⟨α, hα⟩ := hu_mem
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply (solOfOneDimSubalg b hb hM S₀ hS₀).2.1
      exact funext fun j ↦ Fintype.linearIndependent_iff.mp b.linearIndependent y hu0 j
    have hα_sq : (α ^ 2 - α) • w = 0 := by
      have h1 : (α ^ 2) • w = α • w := by
        calc (α ^ 2) • w = (α • w) * (α • w) := by rw [smul_mul_smul, hw_sq, sq]
          _ = u * u := by rw [hα]
          _ = u := hu_sq
          _ = α • w := hα.symm
      rw [sub_smul, h1, sub_self]
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, smul_zero] at hα
      exact hu_ne hα.symm
    have hα_or : α = 0 ∨ α = 1 := by
      have h0 : α ^ 2 - α = 0 := (smul_eq_zero.mp hα_sq).resolve_right hw_ne
      have hfac : α * (α - 1) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
    have hα1 : α = 1 := hα_or.resolve_left fun hα0 ↦ hu_ne (by rw [← hα, hα0, zero_smul])
    have hu_eq_w : u = w := by rw [← hα, hα1, one_smul]
    have hcoord := congrArg (fun z : E ↦ b.repr z i) hu_eq_w
    simpa [u, w, Finsupp.single_apply] using hcoord

end OneDimSubalgebraBijection

/-! ### 3. Theorem 3.1 and Dimension-1 Sharpness -/

section Theorem31

/-- **Theorem 3.1**: every complex finite-dimensional evolution algebra $\mathcal{E}$ with
$\dim \mathcal{E} \ge 2$ admits a non-zero proper subalgebra, proved by the paper's exact
three-way case split:
1. $\mathcal{E}$ is regular ($\mathcal{E}^2 = \mathcal{E}$): by Theorem 2.1
   and the bijection with 1-dimensional subalgebras (`oneDimSubalgOfSol`), $\mathcal{E}$ has a
   1-dimensional subalgebra $S$, which satisfies $0 \subsetneq S \subsetneq \mathcal{E}$ since
   $\dim \mathcal{E} \ge 2$.
2. $\mathcal{E}$ is abelian ($\mathcal{E}^2 = 0$): any 1-dimensional subspace is automatically a
   subalgebra.
3. Neither regular nor abelian ($0 \subsetneq \mathcal{E}^2 \subsetneq \mathcal{E}$):
   $\mathcal{E}^2$ itself is a non-zero proper subalgebra. -/
theorem theorem_3_1_exists_nonzero_proper_subalgebra {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hE : IsEvolutionAlgebra ℂ E) (hdim : 2 ≤ Module.finrank ℂ E) :
    ∃ S : NonUnitalSubalgebra ℂ E, S ≠ ⊥ ∧ S ≠ ⊤ := by
  by_cases hperf : NonAssocAlgebra.IsPerfect ℂ E
  · obtain ⟨U, b₀, hb₀⟩ := hE
    have hfinU : Finite U := Module.Finite.finite_basis b₀
    let _ : Fintype U := Fintype.ofFinite U
    set n := Module.finrank ℂ E
    have hcard : Fintype.card U = n := (Module.finrank_eq_card_basis b₀).symm
    let b : Module.Basis (Fin n) ℂ E := b₀.reindex ((Fintype.equivFin U).trans (finCongr hcard))
    have hb : IsNaturalBasis b := fun i j hij ↦ by
      simp only [b, Module.Basis.reindex_apply]
      exact hb₀ _ _ (((Fintype.equivFin U).trans (finCongr hcard)).symm.injective.ne hij)
    have hM : IsUnit (structureMatrix b) := isUnit_structureMatrix_of_isPerfect b hb hperf
    obtain ⟨x, hx0, hx⟩ := theorem_2_1_exists_nontrivial_sol (by omega : 1 ≤ n)
      (structureMatrix b)ᵀ⁻¹ (isUnit_transpose_inv hM)
    let S := oneDimSubalgOfSol b hb hM x hx
    have hfinS : Module.finrank ℂ S = 1 := oneDimSubalgOfSol_finrank b hb hM hx0 hx
    refine ⟨S, ?_, ?_⟩
    · intro hbot
      have h0 : Module.finrank ℂ S = 0 := by
        rw [hbot]
        exact Submodule.finrank_eq_zero.mpr (by ext z; exact NonUnitalAlgebra.mem_bot)
      omega
    · intro htop
      have htop_dim : Module.finrank ℂ S = n := by rw [htop]; exact finrank_top ℂ E
      omega
  · by_cases hsq0 : NonAssocAlgebra.squareSubmodule ℂ E = ⊥
    · obtain ⟨v, hv0⟩ :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℂ E)
      let S : NonUnitalSubalgebra ℂ E :=
        { carrier := Submodule.span ℂ {v}
          mul_mem' := fun {a c} _ _ ↦ by
            have hmul0 : a * c ∈ NonAssocAlgebra.squareSubmodule ℂ E :=
              NonAssocAlgebra.mul_mem_squareSubmodule a c
            rw [hsq0, Submodule.mem_bot] at hmul0
            rw [hmul0]
            exact Submodule.zero_mem _
          zero_mem' := Submodule.zero_mem _
          add_mem' := fun ha hc ↦ Submodule.add_mem _ ha hc
          smul_mem' := fun r {a} ha ↦ Submodule.smul_mem (Submodule.span ℂ {v}) r ha }
      have hfinS : Module.finrank ℂ S = 1 := finrank_span_singleton (K := ℂ) hv0
      refine ⟨S, ?_, ?_⟩
      · intro hbot
        have h0 : Module.finrank ℂ S = 0 := by
          rw [hbot]
          exact Submodule.finrank_eq_zero.mpr (by ext z; exact NonUnitalAlgebra.mem_bot)
        omega
      · intro htop
        have htop_dim : Module.finrank ℂ S = Module.finrank ℂ E := by
          rw [htop]; exact finrank_top ℂ E
        omega
    · let S : NonUnitalSubalgebra ℂ E :=
        { carrier := NonAssocAlgebra.squareSubmodule ℂ E
          mul_mem' := fun {a c} _ _ ↦ NonAssocAlgebra.mul_mem_squareSubmodule a c
          zero_mem' := (NonAssocAlgebra.squareSubmodule ℂ E).zero_mem
          add_mem' := fun ha hc ↦ (NonAssocAlgebra.squareSubmodule ℂ E).add_mem ha hc
          smul_mem' := fun r {a} ha ↦ (NonAssocAlgebra.squareSubmodule ℂ E).smul_mem r ha }
      refine ⟨S, ?_, ?_⟩
      · intro hbot
        exact hsq0 ((congrArg NonUnitalSubalgebra.toSubmodule hbot).trans
          (by ext z; exact NonUnitalAlgebra.mem_bot))
      · intro htop
        exact hperf (congrArg NonUnitalSubalgebra.toSubmodule htop)

/-- **Sharpness of $\dim \mathcal{E} \ge 2$ in Theorem 3.1**: the 1-dimensional complex regular
evolution algebra $\{e_1^2 = e_1\}$ (`OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)`) admits no
non-zero proper subalgebra. -/
theorem not_exists_nonzero_proper_subalgebra_dim_one :
    ¬ ∃ S : NonUnitalSubalgebra ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)),
      S ≠ ⊥ ∧ S ≠ ⊤ := by
  rintro ⟨S, hbot, htop⟩
  have : FiniteDimensional ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Module.Finite.of_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective S.toSubmodule.subtype Subtype.val_injective
  have hle : Module.finrank ℂ S ≤ Module.finrank ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
    Submodule.finrank_le S.toSubmodule
  have hdim1 : Module.finrank ℂ (OfMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
    rw [Module.finrank_eq_card_basis (stdBasis (1 : Matrix (Fin 1) (Fin 1) ℂ)), Fintype.card_fin]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdim1 ▸ hle) with h0 | h1
  · have hsub0 : S.toSubmodule = (⊥ : NonUnitalSubalgebra ℂ _).toSubmodule :=
      (Submodule.finrank_eq_zero.mp h0).trans (by ext z; exact NonUnitalAlgebra.mem_bot.symm)
    exact hbot (NonUnitalSubalgebra.toSubmodule_injective hsub0)
  · have hsub_top : S.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h1.trans hdim1.symm)
    exact htop (NonUnitalSubalgebra.toSubmodule_injective hsub_top)

/-- Non-degenerate $2$-dimensional witness for Theorem 3.1: `OfMatrix (1 : Matrix (Fin 2)
(Fin 2) ℂ)` is a complex evolution algebra of dimension $2 \ge 2$. -/
theorem theorem_3_1_nonvacuous_witness :
    IsEvolutionAlgebra ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      2 ≤ Module.finrank ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨isEvolutionAlgebra_ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
  rw [finrank_ofMatrix, Fintype.card_fin]

end Theorem31

end Papers.arxiv_2512_12418
