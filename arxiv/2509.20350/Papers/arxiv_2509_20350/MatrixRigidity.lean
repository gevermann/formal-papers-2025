module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Rigidity and Approximate Projection (`arXiv:2509.20350`)

This module establishes the finite-dimensional matrix-analysis lemmas used throughout Fu, Qin, Xu,
and Yao (`arXiv:2509.20350`):

* Hilbert–Schmidt inner product Cauchy–Schwarz (`norm_hsInner_le`, `re_hsInner_le`,
  `normFrob_mul_sq_le`) and contraction-multiplication bounds.
* `fact_approx_multiply` (`approx_multiply`): stability of matrix products under normalized
  Frobenius approximation.
* `lemma_closetobservable` (`closetobservable`): `Tr̄(Q²) ≈ 1` implies `Q² ≈ I` for Hermitian
  contractions.
* `fact_sqrt_approx_project` (`sqrt-approx-project`): spectral rounding of a Hermitian matrix
  with `A² ≈ I` to orthogonal projectors `P₀ - P₁`.
* `lemma_approx0` (`lem:approx0`): near-orthogonality `AB ≈ 0` of positive contractions summing
  approximately to two projectors and the identity.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Hilbert–Schmidt inner product and contraction bounds -/

section HilbertSchmidt

variable {ι : Type*}

/-- Sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_finset_sum {α : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  change (∑ a ∈ s, f a)ᴴ = ∑ a ∈ s, f a
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha => (hf a ha).eq

private noncomputable def vecEuc (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p : ι × ι => A p.1 p.2

private theorem hsInner_eq_inner_vecEuc [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = (Fintype.card ι : ℂ)⁻¹ * inner ℂ (vecEuc A) (vecEuc B) := by
  rw [hsInner_eq, normTrace_eq]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, vecEuc,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem hsInner_conj_symm [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner B A = star (hsInner A B) := by
  rw [hsInner_eq, hsInner_eq, ← normTrace_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

theorem norm_hsInner_le [Fintype ι] (A B : Matrix ι ι ℂ) :
    ‖hsInner A B‖ ≤ normFrob A * normFrob B := by
  rw [hsInner_eq_inner_vecEuc, norm_mul, norm_inv, Complex.norm_natCast]
  have hnorm (M : Matrix ι ι ℂ) : ‖vecEuc M‖ = Real.sqrt (Fintype.card ι) * normFrob M := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (normFrob_nonneg _)),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), normFrob_sq_eq_sum_norm_sq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    by_cases h0 : Fintype.card ι = 0
    · simp only [h0, Nat.cast_zero, zero_mul]
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      simp
    · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rfl
  calc (Fintype.card ι : ℝ)⁻¹ * ‖inner ℂ (vecEuc A) (vecEuc B)‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * (‖vecEuc A‖ * ‖vecEuc B‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card ι : ℝ)⁻¹ *
          ((Real.sqrt (Fintype.card ι) * normFrob A) *
            (Real.sqrt (Fintype.card ι) * normFrob B)) := by rw [hnorm A, hnorm B]
    _ = ((Fintype.card ι : ℝ)⁻¹ * (Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι))) *
          (normFrob A * normFrob B) := by ring
    _ ≤ 1 * (normFrob A * normFrob B) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (normFrob_nonneg _) (normFrob_nonneg _))
        by_cases h0 : Fintype.card ι = 0
        · simp [h0]
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0)]
    _ = normFrob A * normFrob B := one_mul _

theorem re_hsInner_le [Fintype ι] (A B : Matrix ι ι ℂ) :
    |(hsInner A B).re| ≤ normFrob A * normFrob B :=
  (Complex.abs_re_le_norm _).trans (norm_hsInner_le A B)

theorem normFrob_add_sq [Fintype ι] (A B : Matrix ι ι ℂ) :
    normFrob (A + B) ^ 2 = normFrob A ^ 2 + normFrob B ^ 2 + 2 * (hsInner A B).re := by
  rw [normFrob_sq, normFrob_sq, normFrob_sq, hsInner_eq, hsInner_eq, hsInner_eq,
    conjTranspose_add, add_mul, mul_add, mul_add, normTrace_add, normTrace_add, normTrace_add,
    Complex.add_re, Complex.add_re, Complex.add_re]
  have hba : (normTrace (Bᴴ * A)).re = (normTrace (Aᴴ * B)).re := by
    have h := hsInner_conj_symm A B
    rw [hsInner_eq, hsInner_eq, Complex.star_def] at h
    simpa only [Complex.conj_re] using congrArg Complex.re h
  rw [hba, hsInner_eq]
  ring

theorem normFrob_sub_sq [Fintype ι] (A B : Matrix ι ι ℂ) :
    normFrob (A - B) ^ 2 = normFrob A ^ 2 + normFrob B ^ 2 - 2 * (hsInner A B).re := by
  have h := normFrob_add_sq A (-B)
  rw [← sub_eq_add_neg, normFrob_neg, hsInner_eq, Matrix.mul_neg, normTrace_neg,
    Complex.neg_re, ← hsInner_eq] at h
  linarith

/-- For any matrix `Y`, `‖Yᴴ Y‖_2 = ‖Y Yᴴ‖_2`. -/
theorem normFrob_conjTranspose_mul_self_eq [Fintype ι] (Y : Matrix ι ι ℂ) :
    normFrob (Yᴴ * Y) = normFrob (Y * Yᴴ) := by
  rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq, normFrob_sq,
    hsInner_eq, hsInner_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 1
  rw [Matrix.mul_assoc, normTrace_mul_comm Yᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Cauchy–Schwarz factorization bound `‖Y Z‖_2² ≤ ‖Y Yᴴ‖_2 ‖Zᴴ Z‖_2`. -/
theorem normFrob_mul_sq_le [Fintype ι] (Y Z : Matrix ι ι ℂ) :
    normFrob (Y * Z) ^ 2 ≤ normFrob (Y * Yᴴ) * normFrob (Zᴴ * Z) := by
  rw [normFrob_sq, hsInner_eq, conjTranspose_mul, Matrix.mul_assoc,
    normTrace_mul_comm Zᴴ]
  have hhh : (Yᴴ * Y)ᴴ = Yᴴ * Y := (posSemidef_conjTranspose_mul_self Y).isHermitian.eq
  have hcs := re_hsInner_le (Yᴴ * Y) (Z * Zᴴ)
  rw [hsInner_eq, hhh] at hcs
  have hassoc : Yᴴ * (Y * Z) * Zᴴ = (Yᴴ * Y) * (Z * Zᴴ) := by simp only [Matrix.mul_assoc]
  have h1 : (normTrace (Yᴴ * (Y * Z) * Zᴴ)).re ≤ normFrob (Yᴴ * Y) * normFrob (Z * Zᴴ) := by
    rw [hassoc]
    exact (le_abs_self _).trans hcs
  rw [normFrob_conjTranspose_mul_self_eq Y, ← normFrob_conjTranspose_mul_self_eq Z] at h1
  exact h1

/-- If `c² I - Aᴴ A ≥ 0` (`c ≥ 0`), then left multiplication by `A` scales `normFrob` by `≤ c`. -/
theorem normFrob_mul_le_of_posSemidef_sub [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℂ}
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).PosSemidef) (B : Matrix ι ι ℂ) :
    normFrob (A * B) ≤ c * normFrob B := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (mul_nonneg hc (normFrob_nonneg _)), mul_pow,
    normFrob_sq, normFrob_sq, hsInner_eq, hsInner_eq]
  have hpsd : (Bᴴ * ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A)) * B).PosSemidef :=
    hA.conjTranspose_mul_mul_same B
  have hnn := normTrace_re_nonneg_of_posSemidef hpsd
  have hexp : Bᴴ * ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A)) * B =
      ((c ^ 2 : ℝ) : ℂ) • (Bᴴ * B) - (A * B)ᴴ * (A * B) := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hexp, normTrace_sub, normTrace_smul, Complex.sub_re, Complex.re_ofReal_mul] at hnn
  linarith

/-- If `c² I - A Aᴴ ≥ 0` (`c ≥ 0`), then right multiplication by `A` scales `normFrob` by `≤ c`. -/
theorem normFrob_mul_right_le_of_posSemidef_sub [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix ι ι ℂ}
    (hA : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A * Aᴴ).PosSemidef) (B : Matrix ι ι ℂ) :
    normFrob (B * A) ≤ c * normFrob B := by
  rw [← normFrob_conjTranspose, conjTranspose_mul, ← normFrob_conjTranspose B]
  have hA' : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (Aᴴ)ᴴ * Aᴴ).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hA
  exact normFrob_mul_le_of_posSemidef_sub hc hA' Bᴴ

/-- Left multiplication by an observable (`IsObservable A`) does not increase `normFrob`. -/
theorem normFrob_mul_le_of_isObservable_left [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsObservable A) (B : Matrix ι ι ℂ) :
    normFrob (A * B) ≤ normFrob B := by
  have h1 : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - Aᴴ * A).PosSemidef := by
    simpa only [one_pow, Complex.ofReal_one, one_smul, hA.isHermitian.eq] using
      hA.posSemidef_one_sub_sq
  simpa only [one_mul] using normFrob_mul_le_of_posSemidef_sub zero_le_one h1 B

/-- Right multiplication by an observable (`IsObservable A`) does not increase `normFrob`. -/
theorem normFrob_mul_le_of_isObservable_right [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsObservable A) (B : Matrix ι ι ℂ) :
    normFrob (B * A) ≤ normFrob B := by
  have h1 : (((1 ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A * Aᴴ).PosSemidef := by
    simpa only [one_pow, Complex.ofReal_one, one_smul, hA.isHermitian.eq] using
      hA.posSemidef_one_sub_sq
  simpa only [one_mul] using normFrob_mul_right_le_of_posSemidef_sub zero_le_one h1 B

/-- Any positive semidefinite contraction (`0 ≤ P ≤ 1`) is an observable (`IsObservable P`). -/
theorem isObservable_of_posSemidef_le_one [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    IsObservable P := by
  refine ⟨hP.isHermitian, ?_⟩
  have hR : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hR2 : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hterm : (CFC.sqrt P * (1 - P) * CFC.sqrt P).PosSemidef := by
    simpa only [hR.isHermitian.eq] using hP1.conjTranspose_mul_mul_same (CFC.sqrt P)
  have heq : 1 - P * P = (1 - P) + CFC.sqrt P * (1 - P) * CFC.sqrt P := by
    rw [mul_sub, sub_mul, Matrix.mul_one, hR2]
    have hcomm : CFC.sqrt P * P * CFC.sqrt P = P * P := by
      calc CFC.sqrt P * P * CFC.sqrt P
          = CFC.sqrt P * (CFC.sqrt P * CFC.sqrt P) * CFC.sqrt P := by rw [hR2]
        _ = (CFC.sqrt P * CFC.sqrt P) * (CFC.sqrt P * CFC.sqrt P) := by
            simp only [Matrix.mul_assoc]
        _ = P * P := by rw [hR2]
    rw [hcomm]
    abel
  rw [heq]
  exact hP1.add hterm

/-- Every orthogonal projector is an observable (`IsObservable P`). -/
theorem IsProjector.isObservable [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : IsObservable P := by
  refine ⟨hP.isHermitian, ?_⟩
  rw [hP.mul_self]
  have h1 : 1 - P = (1 - P)ᴴ * (1 - P) := by
    simp only [conjTranspose_sub, conjTranspose_one, hP.isHermitian.eq, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP.mul_self]
    abel
  rw [h1]
  exact posSemidef_conjTranspose_mul_self (1 - P)

/-- The complement `1 - P` of an orthogonal projector is an orthogonal projector. -/
theorem IsProjector.one_sub [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsProjector P) : IsProjector (1 - P) := by
  refine ⟨isHermitian_one.sub hP.isHermitian, ?_⟩
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP.mul_self]
  abel

/-- For PSD matrices `X, Y`, `‖X‖_2 ≤ ‖X + Y‖_2`. -/
theorem normFrob_le_normFrob_add_of_posSemidef [Fintype ι]
    {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    normFrob X ≤ normFrob (X + Y) := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_add_sq]
  have hxy : 0 ≤ (hsInner X Y).re := by
    rw [hsInner_eq, hX.isHermitian.eq, normTrace_eq]
    have htr := (Complex.nonneg_iff.mp (hX.trace_mul_nonneg hY)).1
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) htr
  nlinarith [sq_nonneg (normFrob Y)]

/-- If `0 ≤ A ≤ B` in the Loewner order, then `Tr̄(A²) ≤ Tr̄(B²)`. -/
theorem normTrace_sq_le_of_posSemidef_sub [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hBA : (B - A).PosSemidef) :
    (normTrace (A * A)).re ≤ (normTrace (B * B)).re := by
  have h1 : 0 ≤ ((B - A) * B).trace.re :=
    (Complex.nonneg_iff.mp (hBA.trace_mul_nonneg hB)).1
  have h2 : 0 ≤ (A * (B - A)).trace.re :=
    (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hBA)).1
  have hdiff : (B * B).trace.re - (A * A).trace.re =
      ((B - A) * B).trace.re + (A * (B - A)).trace.re := by
    rw [sub_mul, mul_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re]
    linarith
  rw [normTrace_eq, normTrace_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The operator square root `√P` of a positive contraction `0 ≤ P ≤ 1` is also a positive
contraction (`IsObservable (CFC.sqrt P)`). -/
theorem isObservable_sqrt_of_posSemidef_le_one [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef) :
    IsObservable (CFC.sqrt P) := by
  have hR : (CFC.sqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  refine ⟨hR.isHermitian, ?_⟩
  rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]
  exact hP1

end HilbertSchmidt

/-! ### Approximate multiplication, closeness to binary observables, and spectral rounding -/

section ApproxLemmas

variable {ι : Type*}

/-- **Approximate multiplication** (`approx_multiply`, Appendix A): if `A₁` and `B₂` are
observables (operator norm `≤ 1`), then
`‖A₁ B₁ - A₂ B₂‖_2 ≤ ‖B₁ - B₂‖_2 + ‖A₁ - A₂‖_2`. -/
theorem fact_approx_multiply [Fintype ι] [DecidableEq ι]
    {A₁ B₁ A₂ B₂ : Matrix ι ι ℂ} (hA₁ : IsObservable A₁) (hB₂ : IsObservable B₂) :
    normFrob (A₁ * B₁ - A₂ * B₂) ≤ normFrob (B₁ - B₂) + normFrob (A₁ - A₂) := by
  have hsplit : A₁ * B₁ - A₂ * B₂ = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂ := by
    rw [mul_sub, sub_mul]; abel
  rw [hsplit]
  exact (normFrob_add_le _ _).trans
    (add_le_add (normFrob_mul_le_of_isObservable_left hA₁ _)
      (normFrob_mul_le_of_isObservable_right hB₂ _))

/-- Scaled version of `approx_multiply` for general matrices with operator norms bounded by
`c₁, c₂ ≥ 0`. -/
theorem fact_approx_multiply_scaled [Fintype ι] [DecidableEq ι]
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {A₁ B₁ A₂ B₂ : Matrix ι ι ℂ}
    (hA₁ : (((c₁ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A₁ᴴ * A₁).PosSemidef)
    (hB₂ : (((c₂ ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - B₂ * B₂ᴴ).PosSemidef) :
    normFrob (A₁ * B₁ - A₂ * B₂) ≤ c₁ * normFrob (B₁ - B₂) + c₂ * normFrob (A₁ - A₂) := by
  have hsplit : A₁ * B₁ - A₂ * B₂ = A₁ * (B₁ - B₂) + (A₁ - A₂) * B₂ := by
    rw [mul_sub, sub_mul]; abel
  rw [hsplit]
  exact (normFrob_add_le _ _).trans
    (add_le_add (normFrob_mul_le_of_posSemidef_sub hc₁ hA₁ _)
      (normFrob_mul_right_le_of_posSemidef_sub hc₂ hB₂ _))

/-- **Closeness to binary observable** (`closetobservable`, Appendix A): if `Q` is an observable
(`Qᴴ = Q`, `Q² ≤ 1`), then `‖Q² - I‖_2² ≤ 2 (1 - Tr̄(Q²))`. -/
theorem lemma_closetobservable [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Q : Matrix ι ι ℂ} (hQ : IsObservable Q) :
    normFrob (Q * Q - 1) ^ 2 ≤ 2 * (1 - (normTrace (Q * Q)).re) := by
  have hQ2_le : (normTrace (Q * Q * (Q * Q))).re ≤ (normTrace (Q * Q)).re := by
    have hpsd : (Q * (1 - Q * Q) * Q).PosSemidef := by
      simpa only [hQ.isHermitian.eq] using hQ.posSemidef_one_sub_sq.conjTranspose_mul_mul_same Q
    have hnn := normTrace_re_nonneg_of_posSemidef hpsd
    have hexp : Q * (1 - Q * Q) * Q = Q * Q - Q * Q * (Q * Q) := by
      rw [mul_sub, sub_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hexp, normTrace_sub, Complex.sub_re] at hnn
    linarith
  have hsq : normFrob (Q * Q - 1) ^ 2 =
      (normTrace (Q * Q * (Q * Q))).re + 1 - 2 * (normTrace (Q * Q)).re := by
    rw [normFrob_sub_sq, normFrob_sq, normFrob_one, one_pow, hsInner_eq, hsInner_eq,
      conjTranspose_mul, hQ.isHermitian.eq, Matrix.mul_one]
  linarith [hQ.normTrace_sq_le_one]

/-- **Spectral rounding to orthogonal projectors** (`sqrt-approx-project`, Appendix A): for any
Hermitian matrix `A`, there exist orthogonal projectors `P₀, P₁` with `P₀ + P₁ = 1` and
`P₀ P₁ = 0` such that `‖A - (P₀ - P₁)‖_2 ≤ ‖A² - 1‖_2`. -/
theorem fact_sqrt_approx_project [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ P₀ P₁ : Matrix ι ι ℂ,
      IsProjector P₀ ∧ IsProjector P₁ ∧ P₀ + P₁ = 1 ∧ P₀ * P₁ = 0 ∧
      IsBinaryObservable (P₀ - P₁) ∧
      normFrob (A - (P₀ - P₁)) ≤ normFrob (A * A - 1) := by
  set U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hA.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  set lam : ι → ℝ := hA.eigenvalues
  have hA_eq : A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hA.spectral_theorem
  let d0 : ι → ℂ := fun i => if 0 ≤ lam i then 1 else 0
  let d1 : ι → ℂ := fun i => if 0 ≤ lam i then 0 else 1
  let P₀ : Matrix ι ι ℂ := U * diagonal d0 * Uᴴ
  let P₁ : Matrix ι ι ℂ := U * diagonal d1 * Uᴴ
  have hd0_star : ∀ i, star (d0 i) = d0 i := fun i => by simp only [d0]; split_ifs <;> simp
  have hd1_star : ∀ i, star (d1 i) = d1 i := fun i => by simp only [d1]; split_ifs <;> simp
  have hP0_proj : IsProjector P₀ := by
    refine ⟨?_, ?_⟩
    · change (U * diagonal d0 * Uᴴ)ᴴ = U * diagonal d0 * Uᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      have hstar : star d0 = d0 := funext hd0_star
      rw [hstar, Matrix.mul_assoc]
    · calc (U * diagonal d0 * Uᴴ) * (U * diagonal d0 * Uᴴ)
          = U * diagonal d0 * (Uᴴ * U) * diagonal d0 * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal d0 * diagonal d0) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal d0 * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp only [d0]; split_ifs <;> simp
  have hP1_proj : IsProjector P₁ := by
    refine ⟨?_, ?_⟩
    · change (U * diagonal d1 * Uᴴ)ᴴ = U * diagonal d1 * Uᴴ
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      have hstar : star d1 = d1 := funext hd1_star
      rw [hstar, Matrix.mul_assoc]
    · calc (U * diagonal d1 * Uᴴ) * (U * diagonal d1 * Uᴴ)
          = U * diagonal d1 * (Uᴴ * U) * diagonal d1 * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal d1 * diagonal d1) * Uᴴ := by
            rw [hUHU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal d1 * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; congr 1; funext i; simp only [d1]; split_ifs <;> simp
  have hsum : P₀ + P₁ = 1 := by
    calc U * diagonal d0 * Uᴴ + U * diagonal d1 * Uᴴ
        = U * (diagonal d0 + diagonal d1) * Uᴴ := by rw [← add_mul, ← mul_add]
      _ = U * 1 * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq, d0, d1]
            split_ifs <;> simp
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hmul0 : P₀ * P₁ = 0 := by
    calc (U * diagonal d0 * Uᴴ) * (U * diagonal d1 * Uᴴ)
        = U * (diagonal d0 * diagonal d1) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * 0 * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j
          · subst h; simp only [diagonal_apply_eq, Matrix.zero_apply, d0, d1]; split_ifs <;> simp
          · simp [h]
      _ = 0 := by simp
  have hmul10 : P₁ * P₀ = 0 := by
    have h := congrArg Matrix.conjTranspose hmul0
    rwa [conjTranspose_mul, hP0_proj.isHermitian.eq, hP1_proj.isHermitian.eq,
      conjTranspose_zero] at h
  have hbin : IsBinaryObservable (P₀ - P₁) := by
    refine ⟨hP0_proj.isHermitian.sub hP1_proj.isHermitian, ?_⟩
    rw [sub_mul, mul_sub, mul_sub, hP0_proj.mul_self, hP1_proj.mul_self, hmul0, hmul10]
    simpa [sub_zero, sub_neg_eq_add] using hsum
  refine ⟨P₀, P₁, hP0_proj, hP1_proj, hsum, hmul0, hbin, ?_⟩
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _)]
  have hdiff : A - (P₀ - P₁) =
      U * diagonal (fun i => ((lam i - if 0 ≤ lam i then 1 else -1 : ℝ) : ℂ)) * Uᴴ := by
    have h1 : P₀ - P₁ =
        U * diagonal (fun i => ((if 0 ≤ lam i then (1 : ℝ) else -1 : ℝ) : ℂ)) * Uᴴ := by
      calc U * diagonal d0 * Uᴴ - U * diagonal d1 * Uᴴ
          = U * (diagonal d0 - diagonal d1) * Uᴴ := by rw [← sub_mul, ← mul_sub]
        _ = U * diagonal (fun i => ((if 0 ≤ lam i then (1 : ℝ) else -1 : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h, d0, d1]; split_ifs <;> simp
    rw [hA_eq, h1, ← sub_mul, ← mul_sub]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have hsq_eq : A * A - 1 = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc A * A - 1
        = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ))) * Uᴴ -
            U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hA_eq, Matrix.mul_one, hUU]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by
          rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [h, sq]
  rw [hdiff, hsq_eq, normFrob_conj_unitary hU, normFrob_conj_unitary hU,
    normFrob_sq_eq_sum_norm_sq, normFrob_sq_eq_sum_norm_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    split_ifs with h
    · have h2 : (lam i - 1) ^ 2 * 1 ≤ (lam i - 1) ^ 2 * (lam i + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith
    · push Not at h
      have h2 : (lam i - -1) ^ 2 * 1 ≤ (lam i - -1) ^ 2 * (lam i - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      linarith
  · simp [diagonal_apply_ne _ hij]

/-- For a positive semidefinite matrix `H`, `‖H - 1‖_2 ≤ ‖H² - 1‖_2`. -/
theorem normFrob_sub_one_le_sq_sub_one_of_posSemidef [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    normFrob (H - 1) ≤ normFrob (H * H - 1) := by
  set U : Matrix ι ι ℂ := ↑hH.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  set lam : ι → ℝ := hH.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hH.eigenvalues_nonneg
  have hH_eq : H = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      star_eq_conjTranspose] using hH.isHermitian.spectral_theorem
  have h1 : H - 1 = U * diagonal (fun i => ((lam i - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc H - 1
        = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ - U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hH_eq, Matrix.mul_one, hUU]
      _ = U * (diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
  have h2 : H * H - 1 = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
    calc H * H - 1
        = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ))) * Uᴴ -
            U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [hH_eq, Matrix.mul_one, hUU]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
      _ = U * (diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ)) - 1) * Uᴴ := by
          rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => ((lam i ^ 2 - 1 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; rw [diagonal_mul_diagonal]
          ext i j; by_cases h : i = j <;> simp [h, sq]
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), h1, h2,
    normFrob_conj_unitary hU, normFrob_conj_unitary hU,
    normFrob_sq_eq_sum_norm_sq, normFrob_sq_eq_sum_norm_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnn := hlam i
    have hmul : (lam i - 1) ^ 2 * 1 ≤ (lam i - 1) ^ 2 * (lam i + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith
  · simp [diagonal_apply_ne _ hij]

end ApproxLemmas

/-! ### Four-effect near-orthogonality (`lem:approx0`) -/

section ApproxZero

variable {ι : Type*}

private theorem normFrob_proj_offdiag_sq_le [Fintype ι] [DecidableEq ι]
    {M X Y : Matrix ι ι ℂ} (hM0 : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hX : IsProjector X) (hY : IsProjector Y) :
    normFrob ((X * M * Y) * (X * M * Y)ᴴ) ≤ normFrob (Y * M * Y) := by
  set R := CFC.sqrt M
  have hRo : IsObservable R := isObservable_sqrt_of_posSemidef_le_one hM0 hM1
  have hR2 : R * R = M := CFC.sqrt_mul_sqrt_self M hM0.nonneg
  have hXo : IsObservable X := hX.isObservable
  have hprod : (X * M * Y) * (X * M * Y)ᴴ = X * R * (R * Y * R) * R * X := by
    rw [conjTranspose_mul, conjTranspose_mul, hX.isHermitian.eq, hY.isHermitian.eq,
      hM0.isHermitian.eq]
    calc X * M * Y * (Y * (M * X))
        = X * M * (Y * Y) * M * X := by simp only [Matrix.mul_assoc]
      _ = X * (R * R) * Y * (R * R) * X := by rw [hY.mul_self, hR2]
      _ = X * R * (R * Y * R) * R * X := by simp only [Matrix.mul_assoc]
  have hSnorm : normFrob (R * Y * R) = normFrob (Y * M * Y) := by
    have h1 : R * Y * R = (R * Y) * (R * Y)ᴴ := by
      calc R * Y * R
          = R * (Y * Y) * R := by rw [hY.mul_self]
        _ = (R * Y) * (R * Y)ᴴ := by
            rw [conjTranspose_mul, hY.isHermitian.eq, hRo.isHermitian.eq]
            simp only [Matrix.mul_assoc]
    have h2 : (R * Y)ᴴ * (R * Y) = Y * M * Y := by
      rw [conjTranspose_mul, hY.isHermitian.eq, hRo.isHermitian.eq]
      calc Y * R * (R * Y) = Y * (R * R) * Y := by simp only [Matrix.mul_assoc]
        _ = Y * M * Y := by rw [hR2]
    rw [h1, ← normFrob_conjTranspose_mul_self_eq, h2]
  rw [hprod]
  calc normFrob (X * R * (R * Y * R) * R * X)
      ≤ normFrob (X * R * (R * Y * R) * R) := normFrob_mul_le_of_isObservable_right hXo _
    _ ≤ normFrob (X * R * (R * Y * R)) := normFrob_mul_le_of_isObservable_right hRo _
    _ = normFrob (X * (R * (R * Y * R))) := by simp only [Matrix.mul_assoc]
    _ ≤ normFrob (R * (R * Y * R)) := normFrob_mul_le_of_isObservable_left hXo _
    _ ≤ normFrob (R * Y * R) := normFrob_mul_le_of_isObservable_left hRo _
    _ = normFrob (Y * M * Y) := hSnorm

private theorem approx0_corner_Q_bound [Fintype ι] [DecidableEq ι]
    {A B C P Q : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hAo : IsObservable A) (hCo : IsObservable C)
    (hP : IsProjector P) (hQ : IsProjector Q)
    (hABP : normFrob (A + B - P) ≤ ε)
    (hACQ : normFrob (A + C - Q) ≤ ε)
    (hC11 : normFrob (P * C * P) ≤ 2 * ε)
    (hXAA : normFrob ((P * A * (1 - P)) * (P * A * (1 - P))ᴴ) ≤ ε)
    (hXCC : normFrob ((P * C * (1 - P)) * (P * C * (1 - P))ᴴ) ≤ 2 * ε) :
    normFrob (P * A * P * (P * B * P)) ≤ 16 * ε := by
  set P' : Matrix ι ι ℂ := 1 - P
  have hP' : IsProjector P' := hP.one_sub
  have hPo : IsObservable P := hP.isObservable
  have hP'o : IsObservable P' := hP'.isObservable
  have hQo : IsObservable Q := hQ.isObservable
  have hQ'o : IsObservable (1 - Q) := hQ.one_sub.isObservable
  set XA := P * A * P'
  set XC := P * C * P'
  set XQ := P * Q * P'
  have hXQh : XQᴴ = P' * Q * P := by
    simp [XQ, conjTranspose_mul, hP.isHermitian.eq, hP'.isHermitian.eq, hQ.isHermitian.eq,
      Matrix.mul_assoc]
  have hproj (M X Y : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y) :
      normFrob (X * M * Y) ≤ normFrob M :=
    (normFrob_mul_le_of_isObservable_right hY _).trans
      (normFrob_mul_le_of_isObservable_left hX _)
  have hXAC : normFrob (XA * XCᴴ) ≤ (3 / 2 : ℝ) * ε := by
    have hsq := normFrob_mul_sq_le XA XCᴴ
    rw [conjTranspose_conjTranspose] at hsq
    have h94 : normFrob (XA * XCᴴ) ^ 2 ≤ ((3 / 2 : ℝ) * ε) ^ 2 := by
      calc normFrob (XA * XCᴴ) ^ 2
          ≤ normFrob (XA * XAᴴ) * normFrob (XC * XCᴴ) := hsq
        _ ≤ ε * (2 * ε) := mul_le_mul hXAA hXCC (normFrob_nonneg _) hε
        _ ≤ ((3 / 2 : ℝ) * ε) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mp h94
  have hXCA : normFrob (XC * XAᴴ) ≤ (3 / 2 : ℝ) * ε := by
    rw [← normFrob_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    exact hXAC
  have hA11_Q11 : normFrob (P * A * P - P * Q * P) ≤ 3 * ε := by
    have heq : P * A * P - P * Q * P = P * (A + C - Q) * P - P * C * P := by
      simp only [mul_add, mul_sub, add_mul, sub_mul]; abel
    rw [heq, sub_eq_add_neg]
    calc normFrob (P * (A + C - Q) * P + -(P * C * P))
        ≤ normFrob (P * (A + C - Q) * P) + normFrob (-(P * C * P)) := normFrob_add_le _ _
      _ = normFrob (P * (A + C - Q) * P) + normFrob (P * C * P) := by rw [normFrob_neg]
      _ ≤ ε + 2 * ε := add_le_add ((hproj _ P P hPo hPo).trans hACQ) hC11
      _ = 3 * ε := by ring
  have hB11_Q11 : normFrob (P * B * P - P * (1 - Q) * P) ≤ 4 * ε := by
    have heq : P * B * P - P * (1 - Q) * P =
        P * (A + B - P) * P - (P * A * P - P * Q * P) := by
      simp only [mul_add, mul_sub, add_mul, sub_mul, Matrix.mul_one, hP.mul_self]; abel
    rw [heq, sub_eq_add_neg]
    calc normFrob (P * (A + B - P) * P + -(P * A * P - P * Q * P))
        ≤ normFrob (P * (A + B - P) * P) + normFrob (-(P * A * P - P * Q * P)) :=
          normFrob_add_le _ _
      _ = normFrob (P * (A + B - P) * P) + normFrob (P * A * P - P * Q * P) := by
          rw [normFrob_neg]
      _ ≤ ε + 3 * ε := add_le_add ((hproj _ P P hPo hPo).trans hABP) hA11_Q11
      _ = 4 * ε := by ring
  have hQ_corner : P * Q * P * (P * (1 - Q) * P) = XQ * XQᴴ := by
    rw [hXQh]
    calc P * Q * P * (P * (1 - Q) * P)
        = P * Q * (P * P) * (1 - Q) * P := by simp only [Matrix.mul_assoc]
      _ = P * Q * P * (1 - Q) * P := by rw [hP.mul_self]
      _ = P * Q * (P * P) - P * Q * P * Q * P := by
          simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * Q * P - P * Q * P * Q * P := by rw [hP.mul_self]
      _ = P * (Q * Q) * P - P * Q * P * Q * P := by rw [hQ.mul_self]
      _ = P * Q * (1 - P) * Q * P := by
          simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = P * Q * ((1 - P) * (1 - P)) * Q * P := by rw [hP'.mul_self]
      _ = XQ * (P' * Q * P) := by simp only [XQ, P', Matrix.mul_assoc]
  have hXAC_Q : normFrob (XQ - (XA + XC)) ≤ ε := by
    have heq : XQ - (XA + XC) = -(P * (A + C - Q) * P') := by
      simp only [XQ, XA, XC, mul_add, mul_sub, add_mul, sub_mul]; abel
    rw [heq, normFrob_neg]
    exact (hproj _ P P' hPo hP'o).trans hACQ
  have hmul3L (X Y Z M : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y)
      (hZ : IsObservable Z) : normFrob ((X * Y * Z) * M) ≤ normFrob M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    exact (normFrob_mul_le_of_isObservable_left hX _).trans
      ((normFrob_mul_le_of_isObservable_left hY _).trans
        (normFrob_mul_le_of_isObservable_left hZ _))
  have hmul3R (M X Y Z : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y)
      (hZ : IsObservable Z) : normFrob (M * (X * Y * Z)) ≤ normFrob M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (normFrob_mul_le_of_isObservable_right hZ _).trans
      ((normFrob_mul_le_of_isObservable_right hY _).trans
        (normFrob_mul_le_of_isObservable_right hX _))
  have hXQQ : normFrob (XQ * XQᴴ) ≤ 9 * ε := by
    have hsplit : XQ * XQᴴ = (XQ - (XA + XC)) * XQᴴ +
        (XA + XC) * (XQ - (XA + XC))ᴴ + (XA + XC) * (XA + XC)ᴴ := by
      rw [conjTranspose_sub, sub_mul, mul_sub]; abel
    have hterm1 : normFrob ((XQ - (XA + XC)) * XQᴴ) ≤ ε := by
      rw [hXQh]
      exact (hmul3R _ P' Q P hP'o hQo hPo).trans hXAC_Q
    have hterm2 : normFrob ((XA + XC) * (XQ - (XA + XC))ᴴ) ≤ 2 * ε := by
      rw [add_mul]
      have hA_t : normFrob (XA * (XQ - (XA + XC))ᴴ) ≤ ε :=
        (hmul3L P A P' _ hPo hAo hP'o).trans (by rw [normFrob_conjTranspose]; exact hXAC_Q)
      have hC_t : normFrob (XC * (XQ - (XA + XC))ᴴ) ≤ ε :=
        (hmul3L P C P' _ hPo hCo hP'o).trans (by rw [normFrob_conjTranspose]; exact hXAC_Q)
      exact (normFrob_add_le _ _).trans (by linarith)
    have hterm3 : normFrob ((XA + XC) * (XA + XC)ᴴ) ≤ 6 * ε := by
      rw [conjTranspose_add, add_mul, mul_add, mul_add]
      calc normFrob (XA * XAᴴ + XA * XCᴴ + (XC * XAᴴ + XC * XCᴴ))
          ≤ normFrob (XA * XAᴴ + XA * XCᴴ) + normFrob (XC * XAᴴ + XC * XCᴴ) :=
            normFrob_add_le _ _
        _ ≤ (normFrob (XA * XAᴴ) + normFrob (XA * XCᴴ)) +
              (normFrob (XC * XAᴴ) + normFrob (XC * XCᴴ)) :=
            add_le_add (normFrob_add_le _ _) (normFrob_add_le _ _)
        _ ≤ (ε + (3 / 2 : ℝ) * ε) + ((3 / 2 : ℝ) * ε + 2 * ε) := by linarith
        _ = 6 * ε := by ring
    rw [hsplit]
    calc normFrob ((XQ - (XA + XC)) * XQᴴ + (XA + XC) * (XQ - (XA + XC))ᴴ +
            (XA + XC) * (XA + XC)ᴴ)
        ≤ normFrob ((XQ - (XA + XC)) * XQᴴ + (XA + XC) * (XQ - (XA + XC))ᴴ) +
            normFrob ((XA + XC) * (XA + XC)ᴴ) := normFrob_add_le _ _
      _ ≤ normFrob ((XQ - (XA + XC)) * XQᴴ) + normFrob ((XA + XC) * (XQ - (XA + XC))ᴴ) +
            normFrob ((XA + XC) * (XA + XC)ᴴ) :=
          add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ ε + 2 * ε + 6 * ε := by linarith
      _ = 9 * ε := by ring
  have hsplit : P * A * P * (P * B * P) =
      (P * Q * P) * (P * (1 - Q) * P) +
      (P * A * P - P * Q * P) * (P * (1 - Q) * P) +
      (P * A * P) * (P * B * P - P * (1 - Q) * P) := by
    have h1 : (P * A * P - P * Q * P) * (P * (1 - Q) * P) =
        P * A * P * (P * (1 - Q) * P) - P * Q * P * (P * (1 - Q) * P) := sub_mul _ _ _
    have h2 : P * A * P * (P * B * P - P * (1 - Q) * P) =
        P * A * P * (P * B * P) - P * A * P * (P * (1 - Q) * P) := mul_sub _ _ _
    rw [h1, h2]
    abel
  have ht2 : normFrob ((P * A * P - P * Q * P) * (P * (1 - Q) * P)) ≤ 3 * ε :=
    (hmul3R _ P (1 - Q) P hPo hQ'o hPo).trans hA11_Q11
  have ht3 : normFrob ((P * A * P) * (P * B * P - P * (1 - Q) * P)) ≤ 4 * ε :=
    (hmul3L P A P _ hPo hAo hPo).trans hB11_Q11
  rw [hsplit, hQ_corner]
  calc normFrob (XQ * XQᴴ + (P * A * P - P * Q * P) * (P * (1 - Q) * P) +
          P * A * P * (P * B * P - P * (1 - Q) * P))
      ≤ normFrob (XQ * XQᴴ + (P * A * P - P * Q * P) * (P * (1 - Q) * P)) +
          normFrob (P * A * P * (P * B * P - P * (1 - Q) * P)) := normFrob_add_le _ _
    _ ≤ normFrob (XQ * XQᴴ) + normFrob ((P * A * P - P * Q * P) * (P * (1 - Q) * P)) +
          normFrob (P * A * P * (P * B * P - P * (1 - Q) * P)) :=
        add_le_add (normFrob_add_le _ _) le_rfl
    _ ≤ 9 * ε + 3 * ε + 4 * ε := by linarith
    _ = 16 * ε := by ring

/-- **Four-effect near-orthogonality** (`lem:approx0`, Appendix C): if `A, B, C, D` are positive
contractions (`0 ≤ · ≤ 1`), `P, Q` are orthogonal projectors, and `A + B ≈_ε P`, `A + C ≈_ε Q`,
`A + B + C + D ≈_ε 1`, then `‖A B‖_2 ≤ 31 ε`. -/
theorem lemma_approx0 [Fintype ι] [DecidableEq ι]
    {A B C D P Q : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA0 : A.PosSemidef) (hA1 : (1 - A).PosSemidef)
    (hB0 : B.PosSemidef) (hB1 : (1 - B).PosSemidef)
    (hC0 : C.PosSemidef) (hC1 : (1 - C).PosSemidef)
    (hD0 : D.PosSemidef)
    (hP : IsProjector P) (hQ : IsProjector Q)
    (hABP : normFrob (A + B - P) ≤ ε)
    (hACQ : normFrob (A + C - Q) ≤ ε)
    (hsum : normFrob (A + B + C + D - 1) ≤ ε) :
    normFrob (A * B) ≤ 31 * ε := by
  set P' : Matrix ι ι ℂ := 1 - P
  have hP' : IsProjector P' := hP.one_sub
  have hPo : IsObservable P := hP.isObservable
  have hP'o : IsObservable P' := hP'.isObservable
  have hAo : IsObservable A := isObservable_of_posSemidef_le_one hA0 hA1
  have hBo : IsObservable B := isObservable_of_posSemidef_le_one hB0 hB1
  have hCo : IsObservable C := isObservable_of_posSemidef_le_one hC0 hC1
  have hPP' : P * P' = 0 := by simp [P', mul_sub, hP.mul_self]
  have hP'P : P' * P = 0 := by simp [P', sub_mul, hP.mul_self]
  have hproj (M X Y : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y) :
      normFrob (X * M * Y) ≤ normFrob M :=
    (normFrob_mul_le_of_isObservable_right hY _).trans
      (normFrob_mul_le_of_isObservable_left hX _)
  -- Step 1: Corner bounds `P' A P'`, `P' B P'`, `P C P`.
  have hAB22 : normFrob (P' * A * P' + P' * B * P') ≤ ε := by
    have heq : P' * A * P' + P' * B * P' = P' * (A + B - P) * P' := by
      simp only [mul_sub, mul_add, add_mul, hP'P, sub_zero]
    rw [heq]
    exact (hproj _ P' P' hP'o hP'o).trans hABP
  have hA22 : normFrob (P' * A * P') ≤ ε :=
    (normFrob_le_normFrob_add_of_posSemidef
      (by simpa [hP'.isHermitian.eq] using hA0.conjTranspose_mul_mul_same P')
      (by simpa [hP'.isHermitian.eq] using hB0.conjTranspose_mul_mul_same P')).trans hAB22
  have hB22 : normFrob (P' * B * P') ≤ ε := by
    rw [add_comm] at hAB22
    exact (normFrob_le_normFrob_add_of_posSemidef
      (by simpa [hP'.isHermitian.eq] using hB0.conjTranspose_mul_mul_same P')
      (by simpa [hP'.isHermitian.eq] using hA0.conjTranspose_mul_mul_same P')).trans hAB22
  have hCDP' : normFrob (C + D - P') ≤ 2 * ε := by
    have heq : C + D - P' = (A + B + C + D - 1) - (A + B - P) := by
      simp only [P']; abel
    rw [heq, sub_eq_add_neg]
    calc normFrob ((A + B + C + D - 1) + -(A + B - P))
        ≤ normFrob (A + B + C + D - 1) + normFrob (-(A + B - P)) := normFrob_add_le _ _
      _ = normFrob (A + B + C + D - 1) + normFrob (A + B - P) := by rw [normFrob_neg]
      _ ≤ ε + ε := add_le_add hsum hABP
      _ = 2 * ε := by ring
  have hC11 : normFrob (P * C * P) ≤ 2 * ε := by
    have hCD11 : normFrob (P * C * P + P * D * P) ≤ 2 * ε := by
      have heq : P * C * P + P * D * P = P * (C + D - P') * P := by
        simp only [mul_sub, mul_add, add_mul, hPP', sub_zero]
      rw [heq]
      exact (hproj _ P P hPo hPo).trans hCDP'
    exact (normFrob_le_normFrob_add_of_posSemidef
      (by simpa [hP.isHermitian.eq] using hC0.conjTranspose_mul_mul_same P)
      (by simpa [hP.isHermitian.eq] using hD0.conjTranspose_mul_mul_same P)).trans hCD11
  -- Step 2: Off-diagonal quadratic bounds and `P A P (P B P) ≤ 16 ε`.
  set XA := P * A * P'
  set XB := P * B * P'
  set XC := P * C * P'
  have hXAh : XAᴴ = P' * A * P := by
    simp [XA, conjTranspose_mul, hP.isHermitian.eq, hP'.isHermitian.eq, hA0.isHermitian.eq,
      Matrix.mul_assoc]
  have hXBh : XBᴴ = P' * B * P := by
    simp [XB, conjTranspose_mul, hP.isHermitian.eq, hP'.isHermitian.eq, hB0.isHermitian.eq,
      Matrix.mul_assoc]
  have hXCh : XCᴴ = P' * C * P := by
    simp [XC, conjTranspose_mul, hP.isHermitian.eq, hP'.isHermitian.eq, hC0.isHermitian.eq,
      Matrix.mul_assoc]
  have hXAA : normFrob (XA * XAᴴ) ≤ ε :=
    (normFrob_proj_offdiag_sq_le hA0 hA1 hP hP').trans hA22
  have hXCC : normFrob (XC * XCᴴ) ≤ 2 * ε := by
    rw [← normFrob_conjTranspose_mul_self_eq, hXCh]
    have h1 := normFrob_proj_offdiag_sq_le hC0 hC1 hP' hP
    have h2 : (P' * C * P)ᴴ = P * C * P' := by rw [← hXCh, conjTranspose_conjTranspose]
    rw [h2] at h1
    exact h1.trans hC11
  have hA11B11 : normFrob (P * A * P * (P * B * P)) ≤ 16 * ε :=
    approx0_corner_Q_bound hε hAo hCo hP hQ hABP hACQ hC11 hXAA hXCC
  -- Step 3: Remaining 7 blocks of `A * B = (P + P') A (P + P') B (P + P')`.
  have hmul3L (X Y Z M : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y)
      (hZ : IsObservable Z) : normFrob ((X * Y * Z) * M) ≤ normFrob M := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    exact (normFrob_mul_le_of_isObservable_left hX _).trans
      ((normFrob_mul_le_of_isObservable_left hY _).trans
        (normFrob_mul_le_of_isObservable_left hZ _))
  have hmul3R (M X Y Z : Matrix ι ι ℂ) (hX : IsObservable X) (hY : IsObservable Y)
      (hZ : IsObservable Z) : normFrob (M * (X * Y * Z)) ≤ normFrob M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (normFrob_mul_le_of_isObservable_right hZ _).trans
      ((normFrob_mul_le_of_isObservable_right hY _).trans
        (normFrob_mul_le_of_isObservable_right hX _))
  have ht_12_21 : normFrob (XA * XBᴴ) ≤ 2 * ε := by
    have heq : XA * XBᴴ = XA * (P' * (A + B - P) * P) - XA * XAᴴ := by
      rw [hXBh, hXAh]
      simp only [mul_add, mul_sub, add_mul, hP'P, sub_zero]; abel
    rw [heq, sub_eq_add_neg]
    have h1 : normFrob (XA * (P' * (A + B - P) * P)) ≤ ε :=
      (hmul3L P A P' _ hPo hAo hP'o).trans ((hproj _ P' P hP'o hPo).trans hABP)
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have ht_21_12 : normFrob (XAᴴ * XB) ≤ 2 * ε := by
    have heq : XAᴴ * XB = XAᴴ * (P * (A + B - P) * P') - XAᴴ * XA := by
      have h1 : P * (A + B - P) * P' = XA + XB := by
        simp only [XA, XB, mul_add, mul_sub, add_mul, sub_mul]
        have h2 : P * P * P' = 0 := by rw [hP.mul_self, hPP']
        rw [h2, sub_zero]
      rw [h1, mul_add]; abel
    rw [heq, sub_eq_add_neg]
    have h1 : normFrob (XAᴴ * (P * (A + B - P) * P')) ≤ ε := by
      rw [hXAh]
      exact (hmul3L P' A P _ hP'o hAo hPo).trans ((hproj _ P P' hPo hP'o).trans hABP)
    have h2 : normFrob (XAᴴ * XA) ≤ ε := by
      rwa [normFrob_conjTranspose_mul_self_eq]
    exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
  have ht_12_22 : normFrob (XA * (P' * B * P')) ≤ ε :=
    (hmul3L P A P' _ hPo hAo hP'o).trans hB22
  have ht_22_21 : normFrob ((P' * A * P') * XBᴴ) ≤ ε := by
    rw [hXBh]
    exact (hmul3R _ P' B P hP'o hBo hPo).trans hA22
  have ht_22_22 : normFrob ((P' * A * P') * (P' * B * P')) ≤ ε :=
    (hmul3R _ P' B P' hP'o hBo hP'o).trans hA22
  have ht_11_12 : normFrob ((P * A * P) * XB) ≤ 4 * ε := by
    set RB := CFC.sqrt B
    have hRBo : IsObservable RB := isObservable_sqrt_of_posSemidef_le_one hB0 hB1
    have hRB2 : RB * RB = B := CFC.sqrt_mul_sqrt_self B hB0.nonneg
    have hfac : (P * A * P) * XB = (P * A * P * RB) * (RB * P') := by
      simp only [XB, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP.mul_self, ← Matrix.mul_assoc RB RB, hRB2]
    have hsq := normFrob_mul_sq_le (P * A * P * RB) (RB * P')
    rw [← hfac] at hsq
    have hleft : normFrob ((P * A * P * RB) * (P * A * P * RB)ᴴ) ≤ 16 * ε := by
      have heq : (P * A * P * RB) * (P * A * P * RB)ᴴ =
          (P * A * P * (P * B * P)) * (A * P) := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hP.isHermitian.eq,
          hA0.isHermitian.eq, hRBo.isHermitian.eq]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc RB RB, hRB2, ← Matrix.mul_assoc P P (B * _), hP.mul_self]
      rw [heq]
      calc normFrob (P * A * P * (P * B * P) * (A * P))
          = normFrob (P * A * P * (P * B * P) * A * P) := by simp only [Matrix.mul_assoc]
        _ ≤ normFrob (P * A * P * (P * B * P) * A) := normFrob_mul_le_of_isObservable_right hPo _
        _ ≤ normFrob (P * A * P * (P * B * P)) := normFrob_mul_le_of_isObservable_right hAo _
        _ ≤ 16 * ε := hA11B11
    have hright : normFrob ((RB * P')ᴴ * (RB * P')) ≤ ε := by
      have heq : (RB * P')ᴴ * (RB * P') = P' * B * P' := by
        rw [conjTranspose_mul, hP'.isHermitian.eq, hRBo.isHermitian.eq]
        calc P' * RB * (RB * P') = P' * (RB * RB) * P' := by simp only [Matrix.mul_assoc]
          _ = P' * B * P' := by rw [hRB2]
      rw [heq]
      exact hB22
    have h16 : normFrob ((P * A * P) * XB) ^ 2 ≤ (4 * ε) ^ 2 := by
      calc normFrob ((P * A * P) * XB) ^ 2
          ≤ normFrob ((P * A * P * RB) * (P * A * P * RB)ᴴ) *
              normFrob ((RB * P')ᴴ * (RB * P')) := hsq
        _ ≤ (16 * ε) * ε := mul_le_mul hleft hright (normFrob_nonneg _) (by positivity)
        _ = (4 * ε) ^ 2 := by ring
    exact (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mp h16
  have ht_21_11 : normFrob (XAᴴ * (P * B * P)) ≤ 4 * ε := by
    set RA := CFC.sqrt A
    have hRAo : IsObservable RA := isObservable_sqrt_of_posSemidef_le_one hA0 hA1
    have hRA2 : RA * RA = A := CFC.sqrt_mul_sqrt_self A hA0.nonneg
    have hfac : XAᴴ * (P * B * P) = (P' * RA) * (RA * P * B * P) := by
      rw [hXAh]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP.mul_self, ← Matrix.mul_assoc RA RA, hRA2]
    have hsq := normFrob_mul_sq_le (P' * RA) (RA * P * B * P)
    rw [← hfac] at hsq
    have hleft : normFrob ((P' * RA) * (P' * RA)ᴴ) ≤ ε := by
      have heq : (P' * RA) * (P' * RA)ᴴ = P' * A * P' := by
        rw [conjTranspose_mul, hP'.isHermitian.eq, hRAo.isHermitian.eq]
        calc P' * RA * (RA * P') = P' * (RA * RA) * P' := by simp only [Matrix.mul_assoc]
          _ = P' * A * P' := by rw [hRA2]
      rw [heq]
      exact hA22
    have hright : normFrob ((RA * P * B * P)ᴴ * (RA * P * B * P)) ≤ 16 * ε := by
      have heq : (RA * P * B * P)ᴴ * (RA * P * B * P) =
          (P * B) * (P * A * P * (P * B * P)) := by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hP.isHermitian.eq,
          hB0.isHermitian.eq, hRAo.isHermitian.eq]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc RA RA, hRA2, ← Matrix.mul_assoc P P (B * P), hP.mul_self]
      rw [heq]
      calc normFrob (P * B * (P * A * P * (P * B * P)))
          = normFrob (P * (B * (P * A * P * (P * B * P)))) := by simp only [Matrix.mul_assoc]
        _ ≤ normFrob (B * (P * A * P * (P * B * P))) := normFrob_mul_le_of_isObservable_left hPo _
        _ ≤ normFrob (P * A * P * (P * B * P)) := normFrob_mul_le_of_isObservable_left hBo _
        _ ≤ 16 * ε := hA11B11
    have h16 : normFrob (XAᴴ * (P * B * P)) ^ 2 ≤ (4 * ε) ^ 2 := by
      calc normFrob (XAᴴ * (P * B * P)) ^ 2
          ≤ normFrob ((P' * RA) * (P' * RA)ᴴ) *
              normFrob ((RA * P * B * P)ᴴ * (RA * P * B * P)) := hsq
        _ ≤ ε * (16 * ε) := mul_le_mul hleft hright (normFrob_nonneg _) hε
        _ = (4 * ε) ^ 2 := by ring
    exact (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mp h16
  -- Assemble all 8 blocks of `A * B = (P + P') A (P + P') B (P + P')`.
  have hdecomp : A * B =
      (P * A * P * (P * B * P) + XA * XBᴴ) +
      ((P * A * P) * XB + XA * (P' * B * P')) +
      (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ) +
      (XAᴴ * XB + (P' * A * P') * (P' * B * P')) := by
    have hA_split : A = P * A * P + XA + XAᴴ + P' * A * P' := by
      rw [hXAh]
      simp only [XA, P', mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    have hB_split : B = P * B * P + XB + XBᴴ + P' * B * P' := by
      rw [hXBh]
      simp only [XB, P', mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    have hkill1 : (P * A * P) * XBᴴ = 0 := by
      rw [hXBh]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P', hPP', Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill2 : (P * A * P) * (P' * B * P') = 0 := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P', hPP', Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill3 : XA * (P * B * P) = 0 := by
      simp only [XA, Matrix.mul_assoc, ← Matrix.mul_assoc P' P, hP'P, Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill4 : XA * XB = 0 := by
      simp only [XA, XB, Matrix.mul_assoc, ← Matrix.mul_assoc P' P, hP'P, Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill5 : XAᴴ * XBᴴ = 0 := by
      rw [hXAh, hXBh]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P', hPP',
        Matrix.zero_mul, Matrix.mul_zero]
    have hkill6 : XAᴴ * (P' * B * P') = 0 := by
      rw [hXAh]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P', hPP', Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill7 : (P' * A * P') * (P * B * P) = 0 := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P' P, hP'P, Matrix.zero_mul,
        Matrix.mul_zero]
    have hkill8 : (P' * A * P') * XB = 0 := by
      simp only [XB, Matrix.mul_assoc, ← Matrix.mul_assoc P' P, hP'P, Matrix.zero_mul,
        Matrix.mul_zero]
    conv_lhs => rw [hA_split, hB_split]
    simp only [add_mul, mul_add, hkill1, hkill2, hkill3, hkill4, hkill5, hkill6, hkill7, hkill8,
      add_zero, zero_add]
    abel
  rw [hdecomp]
  have h12 : normFrob (P * A * P * (P * B * P) + XA * XBᴴ) ≤ 18 * ε :=
    (normFrob_add_le _ _).trans (by linarith)
  have h34 : normFrob ((P * A * P) * XB + XA * (P' * B * P')) ≤ 5 * ε :=
    (normFrob_add_le _ _).trans (by linarith)
  have h56 : normFrob (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ) ≤ 5 * ε :=
    (normFrob_add_le _ _).trans (by linarith)
  have h78 : normFrob (XAᴴ * XB + (P' * A * P') * (P' * B * P')) ≤ 3 * ε :=
    (normFrob_add_le _ _).trans (by linarith)
  calc normFrob ((P * A * P * (P * B * P) + XA * XBᴴ) +
          ((P * A * P) * XB + XA * (P' * B * P')) +
          (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ) +
          (XAᴴ * XB + (P' * A * P') * (P' * B * P')))
      ≤ normFrob ((P * A * P * (P * B * P) + XA * XBᴴ) +
            ((P * A * P) * XB + XA * (P' * B * P')) +
            (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ)) +
          normFrob (XAᴴ * XB + (P' * A * P') * (P' * B * P')) := normFrob_add_le _ _
    _ ≤ normFrob ((P * A * P * (P * B * P) + XA * XBᴴ) +
            ((P * A * P) * XB + XA * (P' * B * P'))) +
          normFrob (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ) +
          normFrob (XAᴴ * XB + (P' * A * P') * (P' * B * P')) :=
        add_le_add (normFrob_add_le _ _) le_rfl
    _ ≤ normFrob (P * A * P * (P * B * P) + XA * XBᴴ) +
          normFrob ((P * A * P) * XB + XA * (P' * B * P')) +
          normFrob (XAᴴ * (P * B * P) + (P' * A * P') * XBᴴ) +
          normFrob (XAᴴ * XB + (P' * A * P') * (P' * B * P')) :=
        add_le_add (add_le_add (normFrob_add_le _ _) le_rfl) le_rfl
    _ ≤ 18 * ε + 5 * ε + 5 * ε + 3 * ε := by linarith
    _ = 31 * ε := by ring

end ApproxZero

end Papers.arxiv_2509_20350
