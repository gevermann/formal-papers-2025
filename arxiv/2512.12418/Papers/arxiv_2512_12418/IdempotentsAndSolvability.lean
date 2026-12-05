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

public import PaperLib.Algebra.EvolutionAlgebra.QuadraticSystem
public import Papers.arxiv_2512_12418.ProperSubalgebras

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Section 3.3: Idempotents and Solvability Conjecture

Formalization of Section 3.3 of Xabier García-Martínez and Andrés
Pérez-Rodríguez, *A note on complete evolution algebras* (`arXiv:2512.12418`):

1. **System `\eqref{sist_3}` and correspondence with idempotents (`SatisfiesSist3`)**:
   - `SatisfiesSist3 M x`: $M^t (x_1^2, \dots, x_n^2)^t = (x_1, \dots, x_n)^t$, i.e.,
     $\sum_{j=1}^n x_j^2 a_{ji} = x_i$ for all $i$.
   - `satisfiesSist3_iff_mul_self_eq`: $u = \sum_i x_i e_i$ is an idempotent ($u^2 = u$) iff $x$
     solves `\eqref{sist_3}`, and $u$ is a non-zero idempotent iff $x \neq 0$ solves
     `\eqref{sist_3}`.
   - `satisfiesSist3_iff_satisfiesSist2`: equivalence between `\eqref{sist_3}` and `\eqref{sist_2}`
     whenever $M_B(\mathcal{E})$ is invertible.
   - `nonzeroIdempotentsEquivOneDimSubalg`: explicit 1-to-1 bijection between non-zero idempotents
     and 1-dimensional subalgebras of a regular evolution algebra (`conjectures_evolution.tex:301`).
2. **Theorem 3.5 (`\label{th:idem}`, `theorem_3_5_regular_exists_nonzero_idempotent`)**:
   - Every complex finite-dimensional regular evolution algebra of dimension $\ge 1$ admits a
     non-zero idempotent (`theorem_3_5_regular_exists_nonzero_idempotent`), together with
     the trivial zero idempotent (`zero_is_idempotent`), dimension-zero boundary sharpness
     (`not_exists_nonzero_idempotent_dim_zero`), and a 2-dimensional witness
     (`theorem_3_5_nonvacuous_witness`).
3. **Derived series persistence & Solvability Conjecture**:
   - `mem_derivedSeries_of_mul_self_eq` and `not_isSolvable_of_exists_nonzero_idempotent`: any
     idempotent $u \in \mathcal{E}$ belongs to $\mathcal{E}^{(k)}$ for all $k$, obstructing
     solvability (`conjectures_evolution.tex:305`).
   - `conjecture_3_6_iff_paper_formulation`: equivalence of `EvolutionAlgebra.SolvabilityConjecture`
     with the three-item formulation in Conjecture 3.6 (`\label{conj}`, `L306-313`).
   - `conjecture_3_6_holds_dim_one` and `conjecture_3_6_holds_dim_two`: verification of
     Conjecture 3.6 for $\dim \mathcal{E} = 1$ and $\dim \mathcal{E} = 2$, together with the two
     non-solvable 2-dimensional model algebras $\mathcal{E}_1 : e_1^2 = e_1, e_2^2 = 0$ and
     $\mathcal{E}_2 : e_1^2 = e_2^2 = e_1$ (`modelE1`, `modelE2`,
     `modelE1_and_modelE2_witnesses`, `modelE1_and_modelE2_dim_and_evolution`, `L318-320`).

## Main declarations

- `Papers.arxiv_2512_12418.SatisfiesSist3`
- `Papers.arxiv_2512_12418.satisfiesSist3_iff_mul_self_eq`
- `Papers.arxiv_2512_12418.satisfiesSist3_iff_satisfiesSist2`
- `Papers.arxiv_2512_12418.nonzeroIdempotentsEquivOneDimSubalg`
- `Papers.arxiv_2512_12418.theorem_3_5_regular_exists_nonzero_idempotent`
- `Papers.arxiv_2512_12418.zero_is_idempotent`
- `Papers.arxiv_2512_12418.not_exists_nonzero_idempotent_dim_zero`
- `Papers.arxiv_2512_12418.theorem_3_5_nonvacuous_witness`
- `Papers.arxiv_2512_12418.mem_derivedSeries_of_mul_self_eq`
- `Papers.arxiv_2512_12418.not_isSolvable_of_exists_nonzero_idempotent`
- `Papers.arxiv_2512_12418.conjecture_3_6_iff_paper_formulation`
- `Papers.arxiv_2512_12418.conjecture_3_6_holds_dim_one`
- `Papers.arxiv_2512_12418.conjecture_3_6_holds_dim_two`
- `Papers.arxiv_2512_12418.modelE1`, `Papers.arxiv_2512_12418.modelE2`
- `Papers.arxiv_2512_12418.modelE1_and_modelE2_witnesses`
- `Papers.arxiv_2512_12418.modelE1_and_modelE2_dim_and_evolution`

## Source correspondence

- `conjectures_evolution.tex` (`\label{sec_3}`, Subsection 3.3):
  - System `\eqref{sist_3}` (`L292-301`): `SatisfiesSist3`, `satisfiesSist3_def`,
    `satisfiesSist3_iff`, `satisfiesSist3_iff_mul_self_eq`, `satisfiesSist3_iff_satisfiesSist2`,
    `nonzeroIdempotentsEquivOneDimSubalg`.
  - Theorem 3.5 (`\label{th:idem}`, `L302-304`):
    `theorem_3_5_regular_exists_nonzero_idempotent`, `zero_is_idempotent`,
    `not_exists_nonzero_idempotent_dim_zero`, `theorem_3_5_nonvacuous_witness`.
  - Derived series & Conjecture 3.6 (`\label{conj}`, `L305-321`):
    `mem_derivedSeries_of_mul_self_eq`, `not_isSolvable_of_exists_nonzero_idempotent`,
    `conjecture_3_6_iff_paper_formulation`, `conjecture_3_6_holds_dim_one`,
    `conjecture_3_6_holds_dim_two`, `modelE1`, `modelE2`,
    `modelE1_and_modelE2_witnesses`, `modelE1_and_modelE2_dim_and_evolution`.

## Formalization notes

- Theorem 3.5 (`conjectures_evolution.tex:302-304`) states "Every complex regular evolution algebra
  admits an idempotent"; since $0$ is trivially an idempotent in every algebra
  (`zero_is_idempotent`), the intended non-trivial statement is the existence of a non-zero
  idempotent when $\dim \mathcal{E} \ge 1$ (`theorem_3_5_regular_exists_nonzero_idempotent`,
  sharp at $\dim \mathcal{E} = 0$ by `not_exists_nonzero_idempotent_dim_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2512_12418

open EvolutionAlgebra
open scoped Matrix

/-! ### 1. System (3.2) (`\eqref{sist_3}`) and Idempotents -/

section System3AndIdempotents

/-- The quadratic system `\eqref{sist_3}`:
$M^t (x_1^2, \dots, x_n^2)^t = (x_1, \dots, x_n)^t$, i.e., $\sum_{j=1}^n x_j^2 M_{ji} = x_i$
for all $i \in \{0, \dots, n - 1\}$. -/
def SatisfiesSist3 {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ i : Fin n, ∑ j : Fin n, x j ^ 2 * M j i = x i

theorem satisfiesSist3_def {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist3 M x = (∀ i : Fin n, ∑ j : Fin n, x j ^ 2 * M j i = x i) := rfl

@[simp, grind =] theorem satisfiesSist3_iff {n : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    SatisfiesSist3 M x ↔ ∀ i : Fin n, ∑ j : Fin n, x j ^ 2 * M j i = x i := Iff.rfl

/-- An element $u = \sum_i x_i e_i$ in an evolution algebra with natural basis $B$ satisfies
$u^2 = u$ iff $x$ solves `\eqref{sist_3}` for $M_B(\mathcal{E})$. -/
theorem satisfiesSist3_iff_mul_self_eq {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b) (x : Fin n → K) :
    SatisfiesSist3 (structureMatrix b) x ↔
      (∑ i : Fin n, x i • b i) * (∑ i : Fin n, x i • b i) = ∑ i : Fin n, x i • b i := by
  have hexpand : (∑ i : Fin n, x i • b i) * (∑ i : Fin n, x i • b i) =
      ∑ i : Fin n, (∑ j : Fin n, x j ^ 2 * structureMatrix b j i) • b i := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul]
    rw [Finset.sum_comm]
    have hdiag : (∑ j : Fin n, ∑ k : Fin n, (x j * x k) • (b j * b k)) =
        ∑ j : Fin n, (x j ^ 2) • (b j * b j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [sq]
      · intro k _ hkj
        rw [(isNaturalBasis_iff b).mp hb j k hkj.symm, smul_zero]
      · intro hni; exact (hni (Finset.mem_univ j)).elim
    rw [hdiag]
    simp_rw [mul_self_eq_sum_structureMatrix b, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
  rw [hexpand]
  constructor
  · intro hx
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx i]
  · intro heq i
    have hdiff :
        (∑ i : Fin n, ((∑ j : Fin n, x j ^ 2 * structureMatrix b j i) - x i) • b i) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ hdiff i)

/-- When $M_B(\mathcal{E})$ is invertible, system `\eqref{sist_3}` is equivalent to
system `\eqref{sist_2}`. -/
theorem satisfiesSist3_iff_satisfiesSist2 {n : ℕ} {K : Type*} [CommRing K]
    {M : Matrix (Fin n) (Fin n) K} (hM : IsUnit M) (x : Fin n → K) :
    SatisfiesSist3 M x ↔ SatisfiesSist2 M x :=
  (satisfiesSist2_iff_transpose_mulVec hM x).symm

/-- For a regular finite-dimensional evolution algebra $\mathcal{E}$, non-zero idempotents of
$\mathcal{E}$ are in canonical 1-to-1 bijection with 1-dimensional subalgebras of $\mathcal{E}$
(`conjectures_evolution.tex:301`). -/
noncomputable def nonzeroIdempotentsEquivOneDimSubalg {n : ℕ} {K E : Type*} [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    [FiniteDimensional K E] (b : Module.Basis (Fin n) K E) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K E) :
    NonAssocAlgebra.nonzeroIdempotents E ≃
      {S : NonUnitalSubalgebra K E // Module.finrank K S = 1} := by
  have hM : IsUnit (structureMatrix b) := isUnit_structureMatrix_of_isPerfect b hb hperf
  let eSol : NonAssocAlgebra.nonzeroIdempotents E ≃
      {x : Fin n → K // x ≠ 0 ∧ SatisfiesSist2 (structureMatrix b) x} :=
    { toFun := fun u ↦
        ⟨fun i ↦ b.repr u.1 i,
          fun h0 ↦ u.2.1 (b.repr.injective (Finsupp.ext fun i ↦ by
            have hi := congrFun h0 i
            simp [hi])),
          (satisfiesSist3_iff_satisfiesSist2 hM _).mp
            ((satisfiesSist3_iff_mul_self_eq b hb _).mpr (by
              have hsum : (∑ i : Fin n, b.repr u.1 i • b i) = u.1 := b.sum_repr u.1
              rw [hsum]
              exact u.2.2))⟩
      invFun := fun x ↦
        ⟨∑ i : Fin n, x.1 i • b i,
          fun h0 ↦ x.2.1 (funext fun i ↦
            Fintype.linearIndependent_iff.mp b.linearIndependent x.1 h0 i),
          (satisfiesSist3_iff_mul_self_eq b hb x.1).mp
            ((satisfiesSist3_iff_satisfiesSist2 hM x.1).mpr x.2.2)⟩
      left_inv := fun u ↦ Subtype.ext (b.sum_repr u.1)
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp [Finsupp.single_apply]) }
  exact eSol.trans (oneDimSubalgEquivSist2 b hb hperf).symm

end System3AndIdempotents

/-! ### 2. Theorem 3.5 -/

section Theorem35

/-- **Theorem 3.5**: every complex finite-dimensional regular evolution
algebra $\mathcal{E}$ with $\dim \mathcal{E} \ge 1$ admits a non-zero idempotent. -/
theorem theorem_3_5_regular_exists_nonzero_idempotent {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hE : IsEvolutionAlgebra ℂ E)
    (hperf : NonAssocAlgebra.IsPerfect ℂ E) (hdim : 1 ≤ Module.finrank ℂ E) :
    ∃ u : E, NonAssocAlgebra.IsNonzeroIdempotent u := by
  obtain ⟨U, b₀, hb₀⟩ := hE
  have hfinU : Finite U := Module.Finite.finite_basis b₀
  let _ : Fintype U := Fintype.ofFinite U
  set n := Module.finrank ℂ E
  have hcard : Fintype.card U = n := (Module.finrank_eq_card_basis b₀).symm
  let b : Module.Basis (Fin n) ℂ E := b₀.reindex ((Fintype.equivFin U).trans (finCongr hcard))
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.reindex_apply]
    exact hb₀ _ _ (((Fintype.equivFin U).trans (finCongr hcard)).symm.injective.ne hij)
  have hM : IsUnit (structureMatrix b) := isUnit_structureMatrix_of_isPerfect b hb hperf
  obtain ⟨x, hx0, hx2⟩ := theorem_2_1_exists_nontrivial_sol hdim
    (structureMatrix b)ᵀ⁻¹ (isUnit_transpose_inv hM)
  have hx3 : SatisfiesSist3 (structureMatrix b) x :=
    (satisfiesSist3_iff_satisfiesSist2 hM x).mpr hx2
  refine ⟨∑ i : Fin n, x i • b i, ?_, ?_⟩
  · intro h0
    exact hx0 (funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent x h0 i)
  · exact (satisfiesSist3_iff_mul_self_eq b hb x).mp hx3

/-- Every non-associative algebra trivially admits the zero idempotent $0^2 = 0$. -/
theorem zero_is_idempotent {A : Type*} [NonUnitalNonAssocSemiring A] : (0 : A) * 0 = 0 :=
  zero_mul 0

/-- Boundary sharpness of $\dim \mathcal{E} \ge 1$ in Theorem 3.5: a $0$-dimensional
algebra admits no non-zero idempotent. -/
theorem not_exists_nonzero_idempotent_dim_zero {E : Type*}
    [NonUnitalNonAssocRing E] [Module ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 0) :
    ¬ ∃ u : E, NonAssocAlgebra.IsNonzeroIdempotent u := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hdim
  rintro ⟨u, hu0, _⟩
  exact hu0 (Subsingleton.elim u 0)

/-- Joint-hypothesis non-vacuity witness for Theorem 3.5 on the 2-dimensional regular
evolution algebra `OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)`. -/
theorem theorem_3_5_nonvacuous_witness :
    IsEvolutionAlgebra ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      NonAssocAlgebra.IsPerfect ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      1 ≤ Module.finrank ℂ (OfMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨isEvolutionAlgebra_ofMatrix _, (isPerfect_ofMatrix_iff_det_ne_zero _).mpr ?_, ?_⟩
  · rw [Matrix.det_one]
    exact one_ne_zero
  · rw [finrank_ofMatrix, Fintype.card_fin]
    decide

end Theorem35

/-! ### 3. Derived Series Persistence and Solvability Conjecture -/

section SolvabilityConjecture

/-- **Derived-series persistence of idempotents (`conjectures_evolution.tex:305`)**: if
$u \in \mathcal{E}$ satisfies $u^2 = u$, then $u \in \mathcal{E}^{(k)}$ for every
$k \in \mathbb{N}$. -/
theorem mem_derivedSeries_of_mul_self_eq {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {u : A} (hu : u * u = u) (k : ℕ) :
    u ∈ NonAssocAlgebra.derivedSeries R A k := by
  induction k with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero]
    exact Submodule.mem_top
  | succ k ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, ← hu]
    exact NonAssocAlgebra.mul_mem_mulSubmodule ih ih

/-- Consequently, if an algebra admits a non-zero idempotent, it cannot be solvable. -/
theorem not_isSolvable_of_exists_nonzero_idempotent {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A]
    (hex : ∃ u : A, NonAssocAlgebra.IsNonzeroIdempotent u) :
    ¬ NonAssocAlgebra.IsSolvable R A := by
  obtain ⟨u, hu0, hu_sq⟩ := hex
  exact not_isSolvable_of_exists_isNonzeroIdempotent ⟨u, hu0, hu_sq⟩

/-- **Equivalence with the three-item formulation of Conjecture 3.6**:
`EvolutionAlgebra.SolvabilityConjecture.{u}` holds iff for every finite-dimensional complex
evolution algebra $\mathcal{E}$ (`E : Type u`), the following three assertions are equivalent:
- `(i)` $\mathcal{E}$ is solvable,
- `(ii)` $\mathcal{E}$ admits no non-zero idempotent,
- `(iii)` for every natural basis $B$, system `\eqref{sist_3}` only admits $x = 0$. -/
theorem conjecture_3_6_iff_paper_formulation.{u} :
    SolvabilityConjecture.{u} ↔
      ∀ (E : Type u) [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E]
        [SMulCommClass ℂ E E] [FiniteDimensional ℂ E],
        IsEvolutionAlgebra ℂ E →
          ((NonAssocAlgebra.IsSolvable ℂ E ↔
              ¬ ∃ v : E, NonAssocAlgebra.IsNonzeroIdempotent v) ∧
            ((¬ ∃ v : E, NonAssocAlgebra.IsNonzeroIdempotent v) ↔
              ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
                ∀ x : Fin n → ℂ, SatisfiesSist3 (structureMatrix b) x → x = 0)) := by
  rw [solvabilityConjecture_iff]
  refine forall_congr' fun E ↦ ?_
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hemp : (NonAssocAlgebra.nonzeroIdempotents E = ∅) ↔
      ¬ ∃ v : E, NonAssocAlgebra.IsNonzeroIdempotent v := by
    simp only [Set.eq_empty_iff_forall_notMem, NonAssocAlgebra.mem_nonzeroIdempotents_iff,
      not_exists]
  have hsist : (∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
        ∀ x : Fin n → ℂ, (∀ i, ∑ j, structureMatrix b j i * x j ^ 2 = x i) → x = 0) ↔
      (∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
        ∀ x : Fin n → ℂ, SatisfiesSist3 (structureMatrix b) x → x = 0) := by
    refine forall_congr' fun n ↦ forall_congr' fun b ↦ forall_congr' fun hb ↦
      forall_congr' fun x ↦ ?_
    simp only [SatisfiesSist3, mul_comm]
  rw [hemp, hsist]

/-- **Conjecture 3.6 holds in dimension $1$ (`conjectures_evolution.tex:316`)**:
every 1-dimensional complex evolution algebra satisfies the equivalence of Conjecture 3.6. -/
theorem conjecture_3_6_holds_dim_one (E : Type*)
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hE : IsEvolutionAlgebra ℂ E) (hdim : Module.finrank ℂ E = 1) :
    (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
      (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
        ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
          ∀ x : Fin n → ℂ, SatisfiesSist3 (structureMatrix b) x → x = 0) := by
  have h1 := solvabilityConjecture_of_finrank_eq_one E hE hdim
  refine ⟨h1.1, h1.2.trans ?_⟩
  refine forall_congr' fun n ↦ forall_congr' fun b ↦ forall_congr' fun hb ↦
    forall_congr' fun x ↦ ?_
  simp only [SatisfiesSist3, mul_comm]

/-- **Conjecture 3.6 holds in dimension $2$ (`conjectures_evolution.tex:317-321`)**:
every 2-dimensional complex evolution algebra satisfies the equivalence of Conjecture 3.6. -/
theorem conjecture_3_6_holds_dim_two (E : Type*)
    [NonUnitalNonAssocRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [FiniteDimensional ℂ E] (hE : IsEvolutionAlgebra ℂ E) (hdim : Module.finrank ℂ E = 2) :
    (NonAssocAlgebra.IsSolvable ℂ E ↔ NonAssocAlgebra.nonzeroIdempotents E = ∅) ∧
      (NonAssocAlgebra.nonzeroIdempotents E = ∅ ↔
        ∀ {n : ℕ} (b : Module.Basis (Fin n) ℂ E), IsNaturalBasis b →
          ∀ x : Fin n → ℂ, SatisfiesSist3 (structureMatrix b) x → x = 0) := by
  have h2 := solvabilityConjecture_of_finrank_eq_two E hE hdim
  refine ⟨h2.1, h2.2.trans ?_⟩
  refine forall_congr' fun n ↦ forall_congr' fun b ↦ forall_congr' fun hb ↦
    forall_congr' fun x ↦ ?_
  simp only [SatisfiesSist3, mul_comm]

/-- The first 2-dimensional non-solvable model evolution algebra
$\mathcal{E}_1 : e_1^2 = e_1, e_2^2 = 0$ (`conjectures_evolution.tex:319`). -/
abbrev modelE1 : Type := OfMatrix solvableTestMatrix₁

/-- The second 2-dimensional non-solvable model evolution algebra
$\mathcal{E}_2 : e_1^2 = e_2^2 = e_1$ (`conjectures_evolution.tex:319`). -/
abbrev modelE2 : Type := OfMatrix solvableTestMatrix₂

/-- Both $\mathcal{E}_1$ and $\mathcal{E}_2$ contain the non-zero idempotent $e_1$ and are
non-solvable (`conjectures_evolution.tex:319-320`). -/
theorem modelE1_and_modelE2_witnesses :
    (NonAssocAlgebra.IsNonzeroIdempotent (stdBasis solvableTestMatrix₁ 0) ∧
      ¬ NonAssocAlgebra.IsSolvable ℂ modelE1) ∧
    (NonAssocAlgebra.IsNonzeroIdempotent (stdBasis solvableTestMatrix₂ 0) ∧
      ¬ NonAssocAlgebra.IsSolvable ℂ modelE2) :=
  ⟨⟨stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₁,
      not_isSolvable_ofMatrix_solvableTestMatrix₁⟩,
   ⟨stdBasis_zero_mem_nonzeroIdempotents_solvableTestMatrix₂,
      not_isSolvable_ofMatrix_solvableTestMatrix₂⟩⟩

/-- Both $\mathcal{E}_1$ (`modelE1`) and $\mathcal{E}_2$ (`modelE2`) are 2-dimensional
complex evolution algebras, providing non-degenerate witnesses for
`conjecture_3_6_holds_dim_two`. -/
theorem modelE1_and_modelE2_dim_and_evolution :
    (IsEvolutionAlgebra ℂ modelE1 ∧ Module.finrank ℂ modelE1 = 2) ∧
    (IsEvolutionAlgebra ℂ modelE2 ∧ Module.finrank ℂ modelE2 = 2) :=
  ⟨⟨isEvolutionAlgebra_ofMatrix _, (finrank_ofMatrix _).trans (Fintype.card_fin 2)⟩,
   ⟨isEvolutionAlgebra_ofMatrix _, (finrank_ofMatrix _).trans (Fintype.card_fin 2)⟩⟩

end SolvabilityConjecture

end Papers.arxiv_2512_12418
