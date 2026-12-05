module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, "A note on matrices over
   $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once
   pure and once taken modulo $2$", arXiv:2502.01343, https://arxiv.org/abs/2502.01343v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01343.Defs
public import Papers.arxiv_2502_01343.PascalPure
public import Papers.arxiv_2502_01343.PascalModTwo
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Niederreiter $(t, s)$-Sequences from Pure and Modulo-2 Pascal Families

Qualification criteria and explicit constructions for digital $(t, s)$-sequences in the sense of
Niederreiter over finite prime fields $\mathbb{F}_p$:

1. **Qualification criterion for digital $(t, s)$-sequences**:
   `stackedSubmatrix` vertically stacks the upper $d_r \times m$ submatrices $C_r^{(d_r, m, 0)}$ of
   $s$ matrices $C_0, \dots, C_{s-1} \in F^{\mathbb{N}_0 \times \mathbb{N}_0}$, and
   `IsQualifiedTSSeq` requires full row linear independence for all $m > t$ and $d_0 + \dots +
   d_{s-1} = m - t$. Equivalent characterizations in terms of matrix rank
   (`isQualifiedTSSeq_iff_rank`), square determinants when $t = 0$ (`isQualifiedZeroSSeq_iff_det`),
   and invariance under right multiplication by nonsingular upper-triangular column-finite matrices
   (`isQualifiedZeroSSeq_right_mul`) are established.
2. **Faure / pure Pascal $(0, p)$-sequences**:
   `theoremA_item4_pascalUpperFamily_qualified` proves via Hasse derivatives over $\mathbb{F}_p$
   that $P_1(0), P_1(1), \dots, P_1(p - 1) \bmod p$ are qualified to construct a $(0, p)$-sequence.
3. **Modulo-2 Pascal $(0, 2)$-sequences**:
   `corollary3_pascalUpperModTwoFamily_qualified` proves that for any two distinct residues
   $a \not\equiv b \pmod{p}$, the pair $M_1(a), M_1(b) \bmod p$ is qualified to construct a
   $(0, 2)$-sequence over $\mathbb{F}_p$.
4. **Three-dimensional contrast**:
   `remark2_pure_dim3_qualified` shows that $P_1(0), P_1(1), P_1(2) \bmod p$ form a qualified
   $(0, 3)$-sequence family whenever $p \ge 3$, whereas `remark2_modTwo_dim3_not_qualified` shows
   that $M_1(0), M_1(1), M_1(2) \bmod p$ fail the $(0, 3)$-qualification criterion for every prime
   $p$.

## Main declarations

* `Papers.arxiv_2502_01343.stackedSubmatrix`
* `Papers.arxiv_2502_01343.IsQualifiedTSSeq`
* `Papers.arxiv_2502_01343.stackedSubmatrix_rank_eq_iff_linearIndependent`
* `Papers.arxiv_2502_01343.isQualifiedTSSeq_iff_rank`
* `Papers.arxiv_2502_01343.isQualifiedZeroSSeq_iff_det`
* `Papers.arxiv_2502_01343.isQualifiedZeroSSeq_right_mul`
* `Papers.arxiv_2502_01343.theoremA_item4_pascalUpperFamily_qualified`
* `Papers.arxiv_2502_01343.corollary3_pascalUpperModTwoFamily_qualified`
* `Papers.arxiv_2502_01343.remark2_pure_dim3_qualified`
* `Papers.arxiv_2502_01343.remark2_modTwo_dim3_not_qualified`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343`):
  - Section 2, Theorem A, Item 4 (line 87): `theoremA_item4_pascalUpperFamily_qualified`.
  - Section 2, Remark 1 (lines 95–97): `stackedSubmatrix`, `IsQualifiedTSSeq`,
    `stackedSubmatrix_rank_eq_iff_linearIndependent`, `isQualifiedTSSeq_iff_rank`,
    `isQualifiedZeroSSeq_iff_det`, `isQualifiedZeroSSeq_right_mul`.
  - Section 2, Corollary `\ref{cor:4}` (lines 191–200):
    `corollary3_pascalUpperModTwoFamily_qualified`.
  - Section 2, Remark `\ref{rem:1}` (lines 202–204):
    `remark2_pure_dim3_qualified`, `remark2_modTwo_dim3_not_qualified`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2502_01343

/-! ### 1. Qualification criteria for digital (t, s)-sequences -/

section QualificationCriteria

/-- Vertically stacked `(∑ r, d r) × m` matrix formed by stacking the upper `d r × m` submatrices
`(C r)^{(d r, m, 0)}` of `s` infinite `(ℕ × ℕ)`-matrices `C 0, ..., C (s - 1)`. -/
def stackedSubmatrix {R : Type*} {s : ℕ} (C : Fin s → Matrix ℕ ℕ R) (d : Fin s → ℕ) (m : ℕ) :
    Matrix (Σ r : Fin s, Fin (d r)) (Fin m) R :=
  Matrix.of fun p j ↦ upperSubmatrix (C p.1) (d p.1) m 0 p.2 j

/-- Definitional formula for `stackedSubmatrix`. -/
theorem stackedSubmatrix_def {R : Type*} {s : ℕ} (C : Fin s → Matrix ℕ ℕ R)
    (d : Fin s → ℕ) (m : ℕ) :
    stackedSubmatrix C d m =
      Matrix.of fun p j ↦ upperSubmatrix (C p.1) (d p.1) m 0 p.2 j := rfl

/-- Entry evaluation of `stackedSubmatrix`. -/
@[simp, grind =]
theorem stackedSubmatrix_apply {R : Type*} {s : ℕ} (C : Fin s → Matrix ℕ ℕ R)
    (d : Fin s → ℕ) (m : ℕ) (r : Fin s) (i : Fin (d r)) (j : Fin m) :
    stackedSubmatrix C d m ⟨r, i⟩ j = C r i.1 j.1 := by
  simp [stackedSubmatrix_def]

/-- Entrywise identification of a block row of `stackedSubmatrix` with `upperSubmatrix`. -/
theorem stackedSubmatrix_apply_eq_upperSubmatrix {R : Type*} {s : ℕ}
    (C : Fin s → Matrix ℕ ℕ R) (d : Fin s → ℕ) (m : ℕ)
    (r : Fin s) (i : Fin (d r)) (j : Fin m) :
    stackedSubmatrix C d m ⟨r, i⟩ j = upperSubmatrix (C r) (d r) m 0 i j := rfl

/-- Qualification predicate for `s` infinite `(ℕ × ℕ)`-matrices over a field `F` to generate a
digital `(t, s)`-sequence in the sense of Niederreiter: for every `m > t` and every tuple
`d : Fin s → ℕ` summing to `m - t`, the stacked `(m - t) × m` submatrix has linearly independent
rows. -/
def IsQualifiedTSSeq {F : Type*} [Field F] (t s : ℕ) (C : Fin s → Matrix ℕ ℕ F) : Prop :=
  ∀ m : ℕ, t < m → ∀ d : Fin s → ℕ, (∑ r : Fin s, d r = m - t) →
    LinearIndependent F (stackedSubmatrix C d m)

/-- Definitional formula for `IsQualifiedTSSeq`. -/
theorem isQualifiedTSSeq_def {F : Type*} [Field F] (t s : ℕ) (C : Fin s → Matrix ℕ ℕ F) :
    IsQualifiedTSSeq t s C =
      (∀ m : ℕ, t < m → ∀ d : Fin s → ℕ, (∑ r : Fin s, d r = m - t) →
        LinearIndependent F (stackedSubmatrix C d m)) := rfl

/-- Equivalence characterization of `IsQualifiedTSSeq`. -/
theorem isQualifiedTSSeq_iff {F : Type*} [Field F] (t s : ℕ) (C : Fin s → Matrix ℕ ℕ F) :
    IsQualifiedTSSeq t s C ↔
      ∀ m : ℕ, t < m → ∀ d : Fin s → ℕ, (∑ r : Fin s, d r = m - t) →
        LinearIndependent F (stackedSubmatrix C d m) := Iff.rfl

/-- For any finite matrix `A : Matrix ι κ F` over a field `F`, `A.rank = Fintype.card ι` if and
only if the rows of `A` are linearly independent over `F`. -/
theorem stackedSubmatrix_rank_eq_iff_linearIndependent
    {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ F) :
    A.rank = Fintype.card ι ↔ LinearIndependent F A := by
  rw [Matrix.rank_eq_finrank_span_row, eq_comm]
  exact linearIndependent_iff_card_eq_finrank_span.symm

/-- Full-row-rank characterization of digital `(t, s)`-sequence qualification: `C` is qualified
for `(t, s)` if and only if every stacked submatrix for `∑ r, d r = m - t` has rank `m - t`. -/
theorem isQualifiedTSSeq_iff_rank {F : Type*} [Field F] (t s : ℕ)
    (C : Fin s → Matrix ℕ ℕ F) :
    IsQualifiedTSSeq t s C ↔
      ∀ m : ℕ, t < m → ∀ d : Fin s → ℕ, (∑ r : Fin s, d r = m - t) →
        (stackedSubmatrix C d m).rank = m - t := by
  rw [isQualifiedTSSeq_iff]
  refine forall_congr' fun m ↦ forall_congr' fun _ ↦ forall_congr' fun d ↦
    forall_congr' fun hm ↦ ?_
  have hcard : Fintype.card (Σ r : Fin s, Fin (d r)) = m - t := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using hm
  rw [← hcard, stackedSubmatrix_rank_eq_iff_linearIndependent]

private theorem det_stackedSubmatrix_ne_zero_iff_linearIndependent
    {F : Type*} [Field F] {s : ℕ} (C : Fin s → Matrix ℕ ℕ F)
    (d : Fin s → ℕ) (m : ℕ) (hm : ∑ r : Fin s, d r = m) :
    ((stackedSubmatrix C d m).submatrix finSigmaFinEquiv.symm (Fin.cast hm)).det ≠ 0 ↔
      LinearIndependent F (stackedSubmatrix C d m) := by
  let A := stackedSubmatrix C d m
  let e₂ : Fin (∑ r : Fin s, d r) ≃ Fin m :=
    { toFun := Fin.cast hm
      invFun := Fin.cast hm.symm
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun i ↦ Fin.ext rfl }
  change (A.submatrix finSigmaFinEquiv.symm e₂).det ≠ 0 ↔ LinearIndependent F A
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff]
  let L : (Fin m → F) ≃ₗ[F] (Fin (∑ r : Fin s, d r) → F) := LinearEquiv.funCongrLeft F F e₂
  have hcomp :
      (A.submatrix finSigmaFinEquiv.symm e₂).row =
        (L : (Fin m → F) →ₗ[F] (Fin (∑ r : Fin s, d r) → F)) ∘
          ((fun i ↦ A i) ∘ finSigmaFinEquiv.symm) := rfl
  rw [hcomp, L.linearIndependent_iff L.ker, linearIndependent_equiv finSigmaFinEquiv.symm]

/-- Determinant characterization of digital `(0, s)`-sequence qualification: `C` is qualified for
`(0, s)` if and only if for every `m : ℕ` and every `d : Fin s → ℕ` summing to `m`, the square
reindexing of `stackedSubmatrix C d m` has nonzero determinant. -/
theorem isQualifiedZeroSSeq_iff_det {F : Type*} [Field F] (s : ℕ)
    (C : Fin s → Matrix ℕ ℕ F) :
    IsQualifiedTSSeq 0 s C ↔
      ∀ m : ℕ, ∀ d : Fin s → ℕ, (hm : ∑ r : Fin s, d r = m) →
        ((stackedSubmatrix C d m).submatrix finSigmaFinEquiv.symm (Fin.cast hm)).det ≠ 0 := by
  rw [isQualifiedTSSeq_iff]
  constructor
  · intro h m d hm
    rw [det_stackedSubmatrix_ne_zero_iff_linearIndependent C d m hm]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hempty : IsEmpty (Σ r : Fin s, Fin (d r)) := by
        rw [← Fintype.card_eq_zero_iff]
        simpa [Fintype.card_sigma, Fintype.card_fin] using hm
      exact linearIndependent_empty_type
    · exact h m hm_pos d (by simpa using hm)
  · intro h m hm_pos d hm
    have hm' : ∑ r : Fin s, d r = m := by simpa using hm
    exact (det_stackedSubmatrix_ne_zero_iff_linearIndependent C d m hm').mp (h m d hm')

private theorem stackedSubmatrix_rowColMul {R : Type*} [Ring R] {s : ℕ}
    (C : Fin s → Matrix ℕ ℕ R) (B : Matrix.ColFinite ℕ R)
    (hB_tri : ∀ i j : ℕ, j < i → B i j = 0) (d : Fin s → ℕ) (m : ℕ) :
    stackedSubmatrix (fun r ↦ rowColMul (C r) B) d m =
      stackedSubmatrix C d m * principalSubmatrix B.toMatrix m := by
  ext ⟨r, i⟩ j
  simp only [stackedSubmatrix_apply, Matrix.mul_apply, principalSubmatrix_apply,
    Matrix.ColFinite.toMatrix_apply]
  rw [rowColMul_apply_eq_sum_finset _ _ i.1 j.1 (s := Finset.range m)]
  · exact (Fin.sum_univ_eq_sum_range (fun k ↦ C r i.1 k * B k j.1) m).symm
  · intro k hk
    rw [Finset.mem_range]
    by_contra hlt
    have hjk : j.1 < k := by omega
    exact hk (hB_tri k j.1 hjk)

private theorem linearIndependent_mul_of_det_ne_zero
    {F : Type*} [Field F] {ι : Type*} {m : ℕ}
    (A : Matrix ι (Fin m) F) (P : Matrix (Fin m) (Fin m) F) (hP : P.det ≠ 0) :
    LinearIndependent F (A * P) ↔ LinearIndependent F A := by
  have hunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hP)
  have hinj : Function.Injective P.vecMulLinear :=
    Matrix.vecMul_injective_iff_isUnit.mpr hunit
  have hcomp : (fun i ↦ (A * P) i) = P.vecMulLinear ∘ (fun i ↦ A i) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  change LinearIndependent F (fun i ↦ (A * P) i) ↔ LinearIndependent F (fun i ↦ A i)
  rw [hcomp, LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.mpr hinj)]

/-- Right-multiplication invariance for `(0, s)`-qualification: multiplying each matrix `C r` on
the right by an upper-triangular column-finite matrix `B` whose principal submatrices all have
nonzero determinant preserves `IsQualifiedTSSeq 0 s`. -/
theorem isQualifiedZeroSSeq_right_mul {F : Type*} [Field F] (s : ℕ)
    (C : Fin s → Matrix ℕ ℕ F) (B : Matrix.ColFinite ℕ F)
    (hB_tri : ∀ i j : ℕ, j < i → B i j = 0)
    (hB_det : ∀ n : ℕ, (principalSubmatrix B.toMatrix n).det ≠ 0) :
    IsQualifiedTSSeq 0 s (fun r ↦ rowColMul (C r) B) ↔ IsQualifiedTSSeq 0 s C := by
  rw [isQualifiedTSSeq_iff, isQualifiedTSSeq_iff]
  refine forall_congr' fun m ↦ forall_congr' fun _ ↦ forall_congr' fun d ↦
    forall_congr' fun _ ↦ ?_
  rw [stackedSubmatrix_rowColMul C B hB_tri d m]
  exact linearIndependent_mul_of_det_ne_zero
    (stackedSubmatrix C d m) (principalSubmatrix B.toMatrix m) (hB_det m)

end QualificationCriteria

/-! ### 2. Pure Pascal family over F_p -/

section PurePascalQualification

private theorem hasseDeriv_sum_C_mul_X_pow {F : Type*} [Field F] (i m : ℕ)
    (y : Fin m → F) (x : F) :
    (Polynomial.hasseDeriv i
      (∑ j : Fin m, Polynomial.C (y j) * Polynomial.X ^ j.1)).eval x =
      ∑ j : Fin m, y j * ((Nat.choose j.1 i : F) * x ^ (j.1 - i)) := by
  change (Polynomial.evalRingHom x)
    (Polynomial.hasseDeriv i (∑ j : Fin m, Polynomial.C (y j) * Polynomial.X ^ j.1)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (Polynomial.hasseDeriv i (Polynomial.C (y j) * Polynomial.X ^ j.1)).eval x = _
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_monomial]
  ring

private theorem pow_X_sub_C_dvd_of_hasseDeriv {R : Type*} [CommRing R]
    (f : Polynomial R) (r : R) (d : ℕ)
    (h : ∀ i < d, (Polynomial.hasseDeriv i f).eval r = 0) :
    (Polynomial.X - Polynomial.C r) ^ d ∣ f := by
  rw [← Polynomial.sum_taylor_eq f r, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi ↦ ?_
  rw [Polynomial.mem_support_iff, Polynomial.taylor_coeff] at hi
  have hle : d ≤ i := by
    by_contra hlt
    exact hi (h i (Nat.not_le.mp hlt))
  exact dvd_mul_of_dvd_right (pow_dvd_pow (Polynomial.X - Polynomial.C r) hle) _

/-- The pure Pascal family `P₁(0), P₁(1), ..., P₁(p - 1)` reduced modulo a prime `p` is qualified
to construct a digital `(0, p)`-sequence over `ZMod p`. -/
theorem theoremA_item4_pascalUpperFamily_qualified (p : ℕ) [Fact p.Prime] :
    IsQualifiedTSSeq (F := ZMod p) 0 p
      (fun r : Fin p ↦ (pascalUpperFamily (r.1 : ℤ)).toMatrix.map Int.cast) := by
  rw [isQualifiedZeroSSeq_iff_det]
  intro m d hm
  let P : Fin p → Matrix ℕ ℕ (ZMod p) :=
    fun r : Fin p ↦ (pascalUpperFamily (r.1 : ℤ)).toMatrix.map Int.cast
  let M : Matrix (Fin (∑ r : Fin p, d r)) (Fin (∑ r : Fin p, d r)) (ZMod p) :=
    (stackedSubmatrix P d m).submatrix finSigmaFinEquiv.symm (Fin.cast hm)
  change M.det ≠ 0
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.isLeftRegular_iff_nonsingular,
    Matrix.isLeftRegular_iff_mulVec_injective]
  intro v₁ v₂ hv12
  have hv : M *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv12, sub_self]
  suffices hzero : v₁ - v₂ = 0 from sub_eq_zero.mp hzero
  set v : Fin (∑ r : Fin p, d r) → ZMod p := v₁ - v₂
  let y : Fin m → ZMod p := fun j ↦ v (Fin.cast hm.symm j)
  let Q : Polynomial (ZMod p) := ∑ j : Fin m, Polynomial.C (y j) * Polynomial.X ^ j.1
  have hQ_hasse : ∀ (r : Fin p) (i : Fin (d r)),
      (Polynomial.hasseDeriv i.1 Q).eval (r.1 : ZMod p) = 0 := by
    intro r i
    rw [hasseDeriv_sum_C_mul_X_pow]
    have hrow : (M *ᵥ v) (finSigmaFinEquiv ⟨r, i⟩) = 0 := congrFun hv (finSigmaFinEquiv ⟨r, i⟩)
    have hsum_eq :
        (∑ j : Fin m, y j * ((Nat.choose j.1 i.1 : ZMod p) * (r.1 : ZMod p) ^ (j.1 - i.1))) =
          (M *ᵥ v) (finSigmaFinEquiv ⟨r, i⟩) := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        stackedSubmatrix_apply, P, Matrix.map_apply, Matrix.ColFinite.toMatrix_apply,
        pascalUpperFamily_apply]
      let e : Fin (∑ r : Fin p, d r) ≃ Fin m :=
        { toFun := Fin.cast hm
          invFun := Fin.cast hm.symm
          left_inv := fun k ↦ Fin.ext rfl
          right_inv := fun j ↦ Fin.ext rfl }
      rw [← Equiv.sum_comp e fun j : Fin m ↦
        y j * ((Nat.choose j.1 i.1 : ZMod p) * (r.1 : ZMod p) ^ (j.1 - i.1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (e k).1 = (Fin.cast hm k).1 := rfl
      have hk2 : y (e k) = v k := rfl
      rw [hk1, hk2]
      push_cast
      ring
    exact hsum_eq.trans hrow
  have hdvd_each : ∀ r : Fin p,
      (Polynomial.X - Polynomial.C (r.1 : ZMod p)) ^ d r ∣ Q :=
    fun r ↦ pow_X_sub_C_dvd_of_hasseDeriv Q (r.1 : ZMod p) (d r) fun i hi ↦ hQ_hasse r ⟨i, hi⟩
  have hcop : Pairwise fun r₁ r₂ : Fin p ↦
      IsCoprime ((Polynomial.X - Polynomial.C (r₁.1 : ZMod p)) ^ d r₁)
        ((Polynomial.X - Polynomial.C (r₂.1 : ZMod p)) ^ d r₂) := by
    intro r₁ r₂ hne
    have hne_mod : (r₁.1 : ZMod p) ≠ (r₂.1 : ZMod p) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r₁.2,
        Nat.mod_eq_of_lt r₂.2] at hval
      exact hne (Fin.ext hval)
    have hunit : IsUnit ((r₁.1 : ZMod p) - (r₂.1 : ZMod p)) :=
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_mod)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub hunit).pow
  let D : Polynomial (ZMod p) :=
    ∏ r : Fin p, (Polynomial.X - Polynomial.C (r.1 : ZMod p)) ^ d r
  have hdvd : D ∣ Q :=
    Finset.prod_dvd_of_coprime (fun r₁ _ r₂ _ hne ↦ hcop hne) (fun r _ ↦ hdvd_each r)
  have hD_monic : D.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun r _ ↦
      (Polynomial.monic_X_sub_C (r.1 : ZMod p)).pow (d r)
  have hD_deg : D.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦
      (Polynomial.monic_X_sub_C (r.1 : ZMod p)).pow (d r))]
    simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact hm
  have hQ0 : Q = 0 := by
    by_contra hne
    have hle : D.natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact hne (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j)
    · have hQ_deg : Q.natDegree ≤ m - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦ ?_
        have hj1 : (Polynomial.C (y j) * Polynomial.X ^ j.1).natDegree ≤ j.1 :=
          Polynomial.natDegree_C_mul_X_pow_le (y j) j.1
        omega
      omega
  ext k
  have hk : y (Fin.cast hm k) = 0 := by
    have hcoeff := congrArg (Polynomial.lcoeff (ZMod p) (Fin.cast hm k).1) hQ0
    simp only [Q, map_sum, map_zero, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single (Fin.cast hm k)] at hcoeff
    · simpa using hcoeff
    · intro j _ hj
      have hval : (Fin.cast hm k).1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      exact ite_eq_right hval
    · simp
  simpa [y] using hk

end PurePascalQualification

/-! ### 3. Modulo-2 Pascal family over F_p -/

section ModTwoPascalQualification

private noncomputable def colFiniteIntCast (A : Matrix.ColFinite ℕ ℤ)
    (R : Type*) [Ring R] : Matrix.ColFinite ℕ R :=
  ⟨A.toMatrix.map Int.cast, fun j ↦ (A.col_finite j).subset fun i hi ↦ by
    intro h0
    apply hi
    simp [Matrix.map_apply, Matrix.ColFinite.toMatrix_apply, h0]⟩

@[simp]
private theorem colFiniteIntCast_apply (A : Matrix.ColFinite ℕ ℤ)
    (R : Type*) [Ring R] (i j : ℕ) :
    colFiniteIntCast A R i j = (A i j : R) := rfl

private theorem rowColMul_map_intCast_eq_of_upperTriangular
    (A B : Matrix.ColFinite ℕ ℤ) (hB : ∀ i j : ℕ, j < i → B i j = 0)
    (R : Type*) [Ring R] :
    rowColMul (A.toMatrix.map (Int.cast : ℤ → R)) (colFiniteIntCast B R) =
      (A * B).toMatrix.map Int.cast := by
  ext i j
  rw [rowColMul_apply_eq_sum_finset _ _ i j (s := Finset.range (j + 1))]
  · simp only [Matrix.map_apply, Matrix.ColFinite.toMatrix_apply]
    rw [Matrix.ColFinite.mul_apply_eq_sum_finset A B i j (s := Finset.range (j + 1))]
    · simp
    · intro k hk
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra hlt
      exact hk (hB k j (Nat.not_le.mp hlt))
  · intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    apply hk
    simp [hB k j (Nat.not_le.mp hlt)]

private theorem det_principalSubmatrix_pascalUpperModTwoFamily_zmod_ne_zero
    (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) :
    (principalSubmatrix (colFiniteIntCast (pascalUpperModTwoFamily a) (ZMod p)).toMatrix n).det ≠
      0 := by
  have hmap :
      principalSubmatrix (colFiniteIntCast (pascalUpperModTwoFamily a) (ZMod p)).toMatrix n =
        (upperSquareSubmatrix (pascalUpperModTwoFamily a).toMatrix n 0).map Int.cast := by
    ext i j
    simp
  rw [hmap, ← Int.cast_det]
  have hdet := det_upperSquareSubmatrix_pascalUpperModTwoFamily_int n 0 a
  simp only [Nat.add_zero, tsub_self, pow_zero] at hdet
  rcases hdet with h | h <;> rw [h]
  · simp
  · simp

private theorem det_upperSquareSubmatrix_pascalUpperModTwoFamily_zmod_ne_zero
    (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : (c : ZMod p) ≠ 0) (n k : ℕ) :
    ((upperSquareSubmatrix (pascalUpperModTwoFamily c).toMatrix n k).map
      (Int.cast : ℤ → ZMod p)).det ≠ 0 := by
  rw [← Int.cast_det]
  set e : ℕ := ∑ i ∈ Finset.range n, (i + k).popcount - ∑ i ∈ Finset.range n, i.popcount
  rcases det_upperSquareSubmatrix_pascalUpperModTwoFamily_int n k c with h | h <;> rw [h]
  · push_cast
    exact pow_ne_zero e hc
  · push_cast
    exact neg_ne_zero.mpr (pow_ne_zero e hc)

private theorem isQualifiedZeroSSeq_modTwo_zero_and_nonzero
    (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : (c : ZMod p) ≠ 0) :
    IsQualifiedTSSeq (F := ZMod p) 0 2
      (fun r : Fin 2 ↦
        (if r.1 = 0 then pascalUpperModTwoFamily 0 else pascalUpperModTwoFamily c).toMatrix.map
          Int.cast) := by
  rw [isQualifiedTSSeq_iff]
  intro m _ d hm
  let C₀ : Fin 2 → Matrix ℕ ℕ (ZMod p) := fun r : Fin 2 ↦
    (if r.1 = 0 then pascalUpperModTwoFamily 0 else pascalUpperModTwoFamily c).toMatrix.map Int.cast
  change LinearIndependent (ZMod p) (fun x : Σ r : Fin 2, Fin (d r) ↦ stackedSubmatrix C₀ d m x)
  rw [Fintype.linearIndependent_iff]
  intro u hsum
  have hsum_coord : ∀ j : Fin m,
      (∑ i : Fin (d 0), u ⟨0, i⟩ * C₀ 0 i.1 j.1) +
        (∑ i : Fin (d 1), u ⟨1, i⟩ * C₀ 1 i.1 j.1) = 0 := by
    intro j
    have hj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [Fintype.sum_sigma, Fin.sum_univ_two] at hj
    simpa [stackedSubmatrix_apply] using hj
  have hu1 : ∀ i : Fin (d 1), u ⟨1, i⟩ = 0 := by
    let U : Matrix (Fin (d 1)) (Fin (d 1)) (ZMod p) :=
      (upperSquareSubmatrix (pascalUpperModTwoFamily c).toMatrix (d 1) (d 0)).map Int.cast
    have hU_det : U.det ≠ 0 :=
      det_upperSquareSubmatrix_pascalUpperModTwoFamily_zmod_ne_zero p hc (d 1) (d 0)
    have hvec : (fun i : Fin (d 1) ↦ u ⟨1, i⟩) ᵥ* U = 0 := by
      ext k
      have hk_lt : d 0 + k.1 < m := by
        have hsum_d : d 0 + d 1 = m := by
          simpa [Fin.sum_univ_two] using hm
        omega
      have hj := hsum_coord ⟨d 0 + k.1, hk_lt⟩
      have hzero0 : (∑ i : Fin (d 0), u ⟨0, i⟩ * C₀ 0 i.1 (d 0 + k.1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : i.1 ≠ d 0 + k.1 := by omega
        have h0 : C₀ 0 i.1 (d 0 + k.1) = 0 := by
          simp [C₀, Matrix.ColFinite.one_apply_ne hne]
        rw [h0, mul_zero]
      rw [hzero0, zero_add] at hj
      simpa [Matrix.vecMul, dotProduct, U, C₀] using hj
    have hU_inj : Function.Injective U.vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU_det))
    have hvec0 : (fun i : Fin (d 1) ↦ u ⟨1, i⟩) = 0 :=
      hU_inj (hvec.trans (Matrix.zero_vecMul (A := U)).symm)
    exact congrFun hvec0
  have hu0 : ∀ i : Fin (d 0), u ⟨0, i⟩ = 0 := by
    intro i₀
    have hi_lt : i₀.1 < m := by
      have hsum_d : d 0 + d 1 = m := by
        simpa [Fin.sum_univ_two] using hm
      omega
    have hj := hsum_coord ⟨i₀.1, hi_lt⟩
    have hzero1 : (∑ i : Fin (d 1), u ⟨1, i⟩ * C₀ 1 i.1 i₀.1) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hu1 i, zero_mul]
    rw [hzero1, add_zero] at hj
    have hdiag : (∑ i : Fin (d 0), u ⟨0, i⟩ * C₀ 0 i.1 i₀.1) = u ⟨0, i₀⟩ := by
      rw [Finset.sum_eq_single i₀]
      · simp [C₀]
      · intro i _ hne
        have hne_val : i.1 ≠ i₀.1 := Fin.val_ne_of_ne hne
        have h0 : C₀ 0 i.1 i₀.1 = 0 := by
          simp [C₀, Matrix.ColFinite.one_apply_ne hne_val]
        rw [h0, mul_zero]
      · simp
    exact hdiag.symm.trans hj
  rintro ⟨r, i⟩
  fin_cases r
  · exact hu0 i
  · exact hu1 i

/-- For any prime `p` and any two integers `a, b` with `(a : ZMod p) ≠ (b : ZMod p)`, the
modulo-2 Pascal matrices `M₁(a)` and `M₁(b)` reduced modulo `p` are qualified to construct a
digital `(0, 2)`-sequence over `ZMod p`. -/
theorem corollary3_pascalUpperModTwoFamily_qualified (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hab : (a : ZMod p) ≠ (b : ZMod p)) :
    IsQualifiedTSSeq (F := ZMod p) 0 2
      (fun r : Fin 2 ↦
        (if r.1 = 0 then pascalUpperModTwoFamily a else pascalUpperModTwoFamily b).toMatrix.map
          Int.cast) := by
  let c : ℤ := b - a
  have hc : (c : ZMod p) ≠ 0 := by
    change ((b - a : ℤ) : ZMod p) ≠ 0
    push_cast
    exact sub_ne_zero.mpr hab.symm
  let B : Matrix.ColFinite ℕ (ZMod p) := colFiniteIntCast (pascalUpperModTwoFamily a) (ZMod p)
  have hB_tri : ∀ i j : ℕ, j < i → B i j = 0 := by
    intro i j hij
    simp [B, Nat.choose_eq_zero_of_lt hij]
  have hB_det : ∀ n : ℕ, (principalSubmatrix B.toMatrix n).det ≠ 0 :=
    det_principalSubmatrix_pascalUpperModTwoFamily_zmod_ne_zero p a
  let C₀ : Fin 2 → Matrix ℕ ℕ (ZMod p) := fun r : Fin 2 ↦
    (if r.1 = 0 then pascalUpperModTwoFamily 0 else pascalUpperModTwoFamily c).toMatrix.map Int.cast
  let C : Fin 2 → Matrix ℕ ℕ (ZMod p) := fun r : Fin 2 ↦
    (if r.1 = 0 then pascalUpperModTwoFamily a else pascalUpperModTwoFamily b).toMatrix.map Int.cast
  have hC_eq : C = fun r : Fin 2 ↦ rowColMul (C₀ r) B := by
    ext r i j
    fin_cases r
    · have hmul :
          rowColMul ((pascalUpperModTwoFamily 0).toMatrix.map (Int.cast : ℤ → ZMod p)) B =
            (pascalUpperModTwoFamily a).toMatrix.map Int.cast := by
        rw [rowColMul_map_intCast_eq_of_upperTriangular _ _
          (fun x y hxy ↦ by simp [Nat.choose_eq_zero_of_lt hxy]),
          pascalUpperModTwoFamily_mul, zero_add]
      simpa [C, C₀] using (congrFun (congrFun hmul i) j).symm
    · have hmul :
          rowColMul ((pascalUpperModTwoFamily c).toMatrix.map (Int.cast : ℤ → ZMod p)) B =
            (pascalUpperModTwoFamily b).toMatrix.map Int.cast := by
        rw [rowColMul_map_intCast_eq_of_upperTriangular _ _
          (fun x y hxy ↦ by simp [Nat.choose_eq_zero_of_lt hxy]),
          pascalUpperModTwoFamily_mul, show c + a = b by ring]
      simpa [C, C₀] using (congrFun (congrFun hmul i) j).symm
  change IsQualifiedTSSeq (F := ZMod p) 0 2 C
  rw [hC_eq, isQualifiedZeroSSeq_right_mul 2 C₀ B hB_tri hB_det]
  exact isQualifiedZeroSSeq_modTwo_zero_and_nonzero p hc

end ModTwoPascalQualification

/-! ### 4. Three-dimensional Faure vs modulo-2 failure -/

section DimThreeComparison

/-- For any prime `p ≥ 3`, the first three pure Pascal matrices `P₁(0), P₁(1), P₁(2)` reduced
modulo `p` are qualified to construct a digital `(0, 3)`-sequence over `ZMod p`. -/
theorem remark2_pure_dim3_qualified (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    IsQualifiedTSSeq (F := ZMod p) 0 3
      (fun r : Fin 3 ↦ (pascalUpperFamily (r.1 : ℤ)).toMatrix.map Int.cast) := by
  have hp_qual := theoremA_item4_pascalUpperFamily_qualified p
  rw [isQualifiedTSSeq_iff] at hp_qual ⊢
  intro m hm_pos d hm
  let P : Fin p → Matrix ℕ ℕ (ZMod p) :=
    fun r : Fin p ↦ (pascalUpperFamily (r.1 : ℤ)).toMatrix.map Int.cast
  let C : Fin 3 → Matrix ℕ ℕ (ZMod p) :=
    fun r : Fin 3 ↦ (pascalUpperFamily (r.1 : ℤ)).toMatrix.map Int.cast
  let d' : Fin p → ℕ := fun r ↦ if h : r.1 < 3 then d ⟨r.1, h⟩ else 0
  have hd'_eq : ∀ r : Fin 3, d' (Fin.castLE hp r) = d r := by
    intro r
    simp [d', r.2]
  have hm' : ∑ r : Fin p, d' r = m - 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if h : k < 3 then d ⟨k, h⟩ else 0) p]
    have hsub : Finset.range 3 ⊆ Finset.range p := Finset.range_mono hp
    rw [← Finset.sum_subset hsub]
    · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if h : k < 3 then d ⟨k, h⟩ else 0) 3]
      have hsum3 : (∑ r : Fin 3, if h : r.1 < 3 then d ⟨r.1, h⟩ else 0) = ∑ r : Fin 3, d r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [r.2]
      exact hsum3.trans hm
    · intro k _ hk3
      rw [Finset.mem_range] at hk3
      simp [hk3]
  have hli := hp_qual m hm_pos d' hm'
  let φ : (Σ r : Fin 3, Fin (d r)) → (Σ r : Fin p, Fin (d' r)) :=
    fun ⟨r, i⟩ ↦ ⟨Fin.castLE hp r, Fin.cast (hd'_eq r).symm i⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
    have hr_val : r₁.1 = r₂.1 := congrArg (fun x ↦ x.1.1) heq
    have hr : r₁ = r₂ := Fin.ext hr_val
    subst hr
    have h2 : Fin.cast (hd'_eq r₁).symm i₁ = Fin.cast (hd'_eq r₁).symm i₂ :=
      eq_of_heq (Sigma.mk.inj heq).2
    have hi_val : i₁.1 = i₂.1 :=
      @congrArg (Fin (d' (Fin.castLE hp r₁))) ℕ _ _ Fin.val h2
    exact congrArg (Sigma.mk r₁) (Fin.ext hi_val)
  have hcomp :
      (fun x : Σ r : Fin 3, Fin (d r) ↦ stackedSubmatrix C d m x) =
        (fun x : Σ r : Fin p, Fin (d' r) ↦ stackedSubmatrix P d' m x) ∘ φ := by
    ext ⟨r, i⟩ j
    simp [φ, C, P]
  change LinearIndependent (ZMod p) (fun x : Σ r : Fin 3, Fin (d r) ↦ stackedSubmatrix C d m x)
  rw [hcomp]
  exact hli.comp φ hφ_inj

/-- For every prime `p`, the three modulo-2 Pascal matrices `M₁(0), M₁(1), M₁(2)` reduced modulo
`p` fail to be qualified to construct a digital `(0, 3)`-sequence over `ZMod p`. -/
theorem remark2_modTwo_dim3_not_qualified (p : ℕ) [Fact p.Prime] :
    ¬ IsQualifiedTSSeq (F := ZMod p) 0 3
      (fun r : Fin 3 ↦ (pascalUpperModTwoFamily (r.1 : ℤ)).toMatrix.map Int.cast) := by
  intro hqual
  let C : Fin 3 → Matrix ℕ ℕ (ZMod p) :=
    fun r : Fin 3 ↦ (pascalUpperModTwoFamily (r.1 : ℤ)).toMatrix.map Int.cast
  let d : Fin 3 → ℕ := fun _ ↦ 1
  have hm : ∑ r : Fin 3, d r = 3 - 0 := by decide
  have hli : LinearIndependent (ZMod p)
      (fun x : Σ r : Fin 3, Fin (d r) ↦ stackedSubmatrix C d 3 x) :=
    hqual 3 (by decide) d hm
  rw [Fintype.linearIndependent_iff] at hli
  let c : (Σ r : Fin 3, Fin (d r)) → ZMod p :=
    fun ⟨r, _⟩ ↦ if r.1 = 0 then 1 else if r.1 = 1 then -2 else 1
  have hsum : (∑ x : (Σ r : Fin 3, Fin (d r)), c x • (stackedSubmatrix C d 3) x) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fintype.sum_sigma, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, stackedSubmatrix_apply, c, C,
      Matrix.map_apply, Matrix.ColFinite.toMatrix_apply]
    have hp2 : (2 : ℕ).popcount = 1 := Nat.popcount_two_pow 1
    fin_cases j
    · simp
      ring
    · simp [Matrix.ColFinite.one_apply_ne (by decide : (0 : ℕ) ≠ 1)]
    · simp [Matrix.ColFinite.one_apply_ne (by decide : (0 : ℕ) ≠ 2), hp2]
  have hc0 : c ⟨0, 0⟩ = 0 := hli c hsum ⟨0, 0⟩
  simp [c] at hc0

end DimThreeComparison

end Papers.arxiv_2502_01343
