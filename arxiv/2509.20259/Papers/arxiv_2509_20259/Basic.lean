module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Divisors

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Core Definitions

This module defines the set `detMatrixSet` of $2 \times 2$ integer matrices with a given determinant
$h$, the finite entry-bounded box `boxMatrices`, the filtered counting finset `detMatrixBox` and
its cardinality `matrixDetCount`, the restricted divisor function `restrictedDivisorCount`, and the
main term `detCountMainTerm` and error term `detCountError`, together with the exact
divisor-correlation identities and concrete non-vacuity and negative witnesses.

## Main declarations

* `detMatrixSet`, `detMatrixSet_def`, `mem_detMatrixSet_iff`,
  `detMatrixSetEquivFixedDetMatrix`, `detMatrixSetEquivFixedDetMatrix_coe`,
  `detMatrixSetEquivFixedDetMatrix_symm_coe`, `detMatrixEquivQuadruple`:
  the set of $2 \times 2$ integer matrices of determinant $h$, its equivalence with Mathlib's
  `FixedDetMatrix (Fin 2) ℤ h`, and its coordinate equivalence with $\mathbb{Z}^4$.
* `boxMatrices`, `mem_boxMatrices_iff`, `mem_boxMatrices_iff_Icc`, `detMatrixBox`,
  `detMatrixBox_def`, `mem_detMatrixBox_iff`, `matrixDetCount`, `matrixDetCount_def`,
  `matrixDetCount_eq_card_quadruple`:
  entry-bounded matrices in $[-N, N]^4$, the determinant-$h$ slice $T(h, N)$, and its quadruple
  cardinality form.
* `restrictedDivisorCount`, `restrictedDivisorCount_def`,
  `restrictedDivisorCount_eq_zero_of_sq_lt`, `restrictedDivisorCount_neg`:
  the restricted divisor function $d'(n) = \sum_{|x|, |y| \le N} \mathbf{1}_{n = xy}$.
* `matrixDetCount_eq_sum_restrictedDivisorCount`, `matrixDetCount_eq_tsum_restrictedDivisorCount`:
  exact correlation identities $T(h, N) = \sum_{n \in \mathbb{Z}} d'(n) d'(n + h)$.
* `detCountMainTerm`, `detCountMainTerm_def`, `detCountMainTerm_eq_pi_sq`, `riemannZeta_two_im`,
  `detCountMainTerm_complex`, `detCountError`, `detCountError_def`,
  `matrixDetCount_eq_main_add_error`:
  the main term $(16 / \zeta(2)) N^2 \sum_{d \mid h} 1/d = (96 / \pi^2) N^2 \sum_{d \mid h} 1/d$
  (in real and complex forms) and error term $E_{\ell^\infty}(h, N)$.
* `identity_mem_detMatrixBox_one`, `matrixDetCount_one_one_pos`, `restrictedDivisorCount_one_one`,
  `not_ones_mem_detMatrixBox_one`, `two_mul_sq_mem_regime`:
  concrete non-vacuity, regime, and negative witnesses.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`), Section 1:
  - Set $\mathcal{D}_h$ and box count $T(h, N) = |\mathcal{D}_h \cap [-N, N]^4|$ (`Paper_1.tex`,
    lines 158--160, 192--193).
  - Restricted divisor function $d'(n)$ and correlation identity
    $T(h, N) = \sum_{n \in \mathbb{Z}} d'(n) d'(n + h)$ (`Paper_1.tex`, line 193).
  - Main term and error term decomposition `\eqref{defthn}` (`Paper_1.tex`, lines 195--197).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Determinant Set and Entry-Bounded Box -/

/-- The set $\mathcal{D}_h$ of $2 \times 2$ integer matrices with determinant equal to $h$. -/
def detMatrixSet (h : ℤ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {A | A.det = h}

/-- Definitional unfolding of `detMatrixSet`. -/
lemma detMatrixSet_def (h : ℤ) :
    detMatrixSet h = {A : Matrix (Fin 2) (Fin 2) ℤ | A.det = h} := rfl

@[simp, grind =]
lemma mem_detMatrixSet_iff (h : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ detMatrixSet h ↔ A.det = h := Iff.rfl

/-- Canonical equivalence identifying `detMatrixSet h` with Mathlib's `FixedDetMatrix (Fin 2) ℤ h`.
-/
def detMatrixSetEquivFixedDetMatrix (h : ℤ) :
    detMatrixSet h ≃ FixedDetMatrix (Fin 2) ℤ h where
  toFun A := ⟨A.1, A.2⟩
  invFun A := ⟨A.1, A.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The underlying matrix of `detMatrixSetEquivFixedDetMatrix h A` equals `A`. -/
@[simp]
lemma detMatrixSetEquivFixedDetMatrix_coe (h : ℤ) (A : detMatrixSet h) :
    (detMatrixSetEquivFixedDetMatrix h A).1 = (A : Matrix (Fin 2) (Fin 2) ℤ) := rfl

/-- The underlying matrix of `(detMatrixSetEquivFixedDetMatrix h).symm A` equals `A`. -/
@[simp]
lemma detMatrixSetEquivFixedDetMatrix_symm_coe (h : ℤ) (A : FixedDetMatrix (Fin 2) ℤ h) :
    ((detMatrixSetEquivFixedDetMatrix h).symm A : Matrix (Fin 2) (Fin 2) ℤ) = A.1 := rfl

/-- Equivalence between $2 \times 2$ integer matrices and quadruples $(a, b, c, d) \in \mathbb{Z}^4$
via row-major entries `A 0 0`, `A 0 1`, `A 1 0`, `A 1 1`. -/
def detMatrixEquivQuadruple : Matrix (Fin 2) (Fin 2) ℤ ≃ ℤ × ℤ × ℤ × ℤ where
  toFun A := (A 0 0, A 0 1, A 1 0, A 1 1)
  invFun q := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => q.1
    | 0, 1 => q.2.1
    | 1, 0 => q.2.2.1
    | 1, 1 => q.2.2.2
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv q := by
    rcases q with ⟨a, b, c, d⟩
    rfl

@[simp]
lemma detMatrixEquivQuadruple_apply (A : Matrix (Fin 2) (Fin 2) ℤ) :
    detMatrixEquivQuadruple A = (A 0 0, A 0 1, A 1 0, A 1 1) := rfl

@[simp]
lemma detMatrixEquivQuadruple_symm_apply (q : ℤ × ℤ × ℤ × ℤ) (i j : Fin 2) :
    detMatrixEquivQuadruple.symm q i j =
      match i, j with
      | 0, 0 => q.1
      | 0, 1 => q.2.1
      | 1, 0 => q.2.2.1
      | 1, 1 => q.2.2.2 := rfl

/-- The determinant of a $2 \times 2$ integer matrix in terms of its `detMatrixEquivQuadruple`
coordinates. -/
lemma det_eq_of_detMatrixEquivQuadruple (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.det = (detMatrixEquivQuadruple A).1 * (detMatrixEquivQuadruple A).2.2.2 -
      (detMatrixEquivQuadruple A).2.1 * (detMatrixEquivQuadruple A).2.2.1 := by
  simpa [detMatrixEquivQuadruple_apply] using Matrix.det_fin_two A

/-- The finite set of $2 \times 2$ integer matrices whose entries lie in $[-N, N]$. -/
def boxMatrices (N : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  let I := Finset.Icc (-N : ℤ) N
  ((I ×ˢ I) ×ˢ (I ×ˢ I)).map
    ⟨fun p ↦ detMatrixEquivQuadruple.symm (p.1.1, p.1.2, p.2.1, p.2.2), by
      intro p₁ p₂ h
      have h' := congrArg detMatrixEquivQuadruple h
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h'
      rcases p₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases p₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq]
      exact ⟨⟨h'.1, h'.2.1⟩, ⟨h'.2.2.1, h'.2.2.2⟩⟩⟩

/-- Membership in `boxMatrices` holds if and only if each entry belongs to
`Finset.Icc (-N : ℤ) N`. -/
lemma mem_boxMatrices_iff_Icc (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ boxMatrices N ↔ ∀ i j : Fin 2, A i j ∈ Finset.Icc (-N : ℤ) N := by
  simp only [boxMatrices, Finset.mem_map, Finset.mem_product, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> simp_all
  · intro hA
    refine ⟨((A 0 0, A 0 1), (A 1 0, A 1 1)),
      ⟨⟨hA 0 0, hA 0 1⟩, ⟨hA 1 0, hA 1 1⟩⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Membership in `boxMatrices` holds if and only if every matrix entry has
absolute value at most `N`. -/
lemma mem_boxMatrices_iff (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ boxMatrices N ↔ ∀ i j : Fin 2, |A i j| ≤ (N : ℤ) := by
  rw [mem_boxMatrices_iff_Icc]
  refine forall₂_congr fun i j ↦ ?_
  rw [Finset.mem_Icc, abs_le]

/-- The finite set of $2 \times 2$ integer matrices with determinant `h` and entries in
$[-N, N]$. -/
def detMatrixBox (h : ℤ) (N : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  (boxMatrices N).filter (fun A ↦ A.det = h)

/-- Definitional unfolding of `detMatrixBox`. -/
lemma detMatrixBox_def (h : ℤ) (N : ℕ) :
    detMatrixBox h N = (boxMatrices N).filter (fun A ↦ A.det = h) := rfl

@[simp, grind =]
lemma mem_detMatrixBox_iff (h : ℤ) (N : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A ∈ detMatrixBox h N ↔ A ∈ detMatrixSet h ∧ ∀ i j : Fin 2, |A i j| ≤ (N : ℤ) := by
  simp only [detMatrixBox, Finset.mem_filter, mem_boxMatrices_iff, mem_detMatrixSet_iff, and_comm]

/-- The count $T(h, N)$ of $2 \times 2$ integer matrices with determinant `h` and all entries in
$[-N, N]$. -/
def matrixDetCount (h : ℤ) (N : ℕ) : ℕ :=
  (detMatrixBox h N).card

/-- Definitional unfolding of `matrixDetCount`. -/
lemma matrixDetCount_def (h : ℤ) (N : ℕ) :
    matrixDetCount h N = (detMatrixBox h N).card := rfl

/-- Exact bijection cardinality identifying `matrixDetCount h N` with the number of pairs
`((a, d), (b, c))` or `((a, b), (c, d))` in `([-N, N] × [-N, N]) × ([-N, N] × [-N, N])`
satisfying `a * d - b * c = h`. -/
lemma matrixDetCount_eq_card_quadruple (h : ℤ) (N : ℕ) :
    matrixDetCount h N =
      (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
        (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
          (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = h)).card := by
  rw [matrixDetCount_def, detMatrixBox_def, boxMatrices]
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_product, Function.comp_apply,
    Function.Embedding.coeFn_mk, and_congr_right_iff]
  intro _
  rw [Matrix.det_fin_two]
  simp only [detMatrixEquivQuadruple_symm_apply]

/-! ### Restricted Divisor Function and Exact Correlation Identities -/

/-- The restricted divisor function $d'(n) = \sum_{|x|, |y| \le N} \mathbf{1}_{n = xy}$ counting
pairs $(x, y) \in [-N, N]^2$ with $xy = n$. -/
def restrictedDivisorCount (N : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter (fun p ↦ p.1 * p.2 = n)).card

/-- Definitional unfolding of `restrictedDivisorCount`. -/
lemma restrictedDivisorCount_def (N : ℕ) (n : ℤ) :
    restrictedDivisorCount N n =
      ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N).filter (fun p ↦ p.1 * p.2 = n)).card :=
  rfl

/-- If $|n| > N^2$, then $n$ has no factorisation $x y = n$ with $x, y \in [-N, N]$, so
`restrictedDivisorCount N n = 0`. -/
lemma restrictedDivisorCount_eq_zero_of_sq_lt {N : ℕ} {n : ℤ} (hn : (N : ℤ) ^ 2 < |n|) :
    restrictedDivisorCount N n = 0 := by
  rw [restrictedDivisorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le] at hp
  intro hmul
  have hle : |p.1 * p.2| ≤ (N : ℤ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hp.1 hp.2 (abs_nonneg p.2) (Nat.cast_nonneg N)
  rw [hmul] at hle
  omega

/-- Negation symmetry $d'(-n) = d'(n)$ of the restricted divisor function, induced by
$(x, y) \mapsto (-x, y)$. -/
lemma restrictedDivisorCount_neg (N : ℕ) (n : ℤ) :
    restrictedDivisorCount N (-n) = restrictedDivisorCount N n := by
  rw [restrictedDivisorCount_def, restrictedDivisorCount_def]
  refine Finset.card_bij (fun p _ ↦ (-p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨⟨by omega, by omega⟩, hp.1.2⟩, ?_⟩
    linarith [hp.2]
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (by omega) h2
  · intro p hp
    refine ⟨(-p.1, p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨⟨by omega, by omega⟩, hp.1.2⟩, ?_⟩
    linarith [hp.2]

/-- Exact finite correlation identity:
$T(h, N) = \sum_{n = -N^2}^{N^2} d'(n) \, d'(n + h)$. -/
lemma matrixDetCount_eq_sum_restrictedDivisorCount (h : ℤ) (N : ℕ) :
    matrixDetCount h N =
      ∑ n ∈ Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2),
        restrictedDivisorCount N n * restrictedDivisorCount N (n + h) := by
  rw [matrixDetCount_eq_card_quadruple]
  let I := Finset.Icc (-N : ℤ) N
  let S := (I ×ˢ I) ×ˢ (I ×ˢ I)
  have hcard :
      (S.filter (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = h)).card =
        (S.filter (fun q ↦ q.1.1 * q.1.2 - h = q.2.1 * q.2.2)).card := by
    refine Finset.card_bij (fun q _ ↦ ((q.1.1, q.2.2), (q.1.2, q.2.1))) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, S, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, by linarith [hq.2]⟩
    · intro q₁ _ q₂ _ hq
      rcases q₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at hq
      simp [hq]
    · intro q hq
      refine ⟨((q.1.1, q.2.1), (q.2.2, q.1.2)), ?_, by rfl⟩
      simp only [Finset.mem_filter, S, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, by linarith [hq.2]⟩
  rw [hcard]
  let T := Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2)
  have hmaps :
      ∀ q ∈ S.filter (fun q ↦ q.1.1 * q.1.2 - h = q.2.1 * q.2.2), q.2.1 * q.2.2 ∈ T := by
    intro q hq
    simp only [Finset.mem_filter, S, I, Finset.mem_product, Finset.mem_Icc, ← abs_le] at hq
    rw [Finset.mem_Icc, ← abs_le, abs_mul, sq]
    exact mul_le_mul hq.1.2.1 hq.1.2.2 (abs_nonneg q.2.2) (Nat.cast_nonneg N)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [restrictedDivisorCount_def, restrictedDivisorCount_def]
  have hprod :
      ((S.filter (fun q ↦ q.1.1 * q.1.2 - h = q.2.1 * q.2.2)).filter
          (fun q ↦ q.2.1 * q.2.2 = n)).card =
        (((I ×ˢ I).filter (fun p ↦ p.1 * p.2 = n + h)) ×ˢ
          ((I ×ˢ I).filter (fun p ↦ p.1 * p.2 = n))).card := by
    refine Finset.card_bij (fun q _ ↦ q) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro q hq
      simp only [Finset.mem_filter, S, Finset.mem_product] at hq ⊢
      refine ⟨⟨hq.1.1.1, by omega⟩, ⟨hq.1.1.2, hq.2⟩⟩
    · intro q hq
      refine ⟨q, ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_filter, S] at hq ⊢
      exact ⟨⟨⟨hq.1.1, hq.2.1⟩, by omega⟩, hq.2.2⟩
  rw [hprod, Finset.card_product, mul_comm]

/-- Exact infinite-sum correlation identity over `ℤ`:
$(T(h, N) : \mathbb{R}) = \sum'_{n : \mathbb{Z}} d'(n) \, d'(n + h)$. -/
lemma matrixDetCount_eq_tsum_restrictedDivisorCount (h : ℤ) (N : ℕ) :
    (matrixDetCount h N : ℝ) =
      ∑' n : ℤ, (restrictedDivisorCount N n : ℝ) * (restrictedDivisorCount N (n + h) : ℝ) := by
  rw [matrixDetCount_eq_sum_restrictedDivisorCount h N, Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2))]
  intro n hn
  rw [Finset.mem_Icc, ← abs_le, not_le] at hn
  rw [restrictedDivisorCount_eq_zero_of_sq_lt hn, Nat.cast_zero, zero_mul]

/-! ### Main Term and Error Term Decomposition -/

/-- The asymptotic main term $\frac{16}{\zeta(2)} N^2 \sum_{d \mid h} \frac{1}{d}$ for $T(h, N)$,
written using `(riemannZeta 2).re` since `riemannZeta` is complex-valued. -/
noncomputable def detCountMainTerm (h N : ℕ) : ℝ :=
  (16 / (riemannZeta 2).re) * (N : ℝ) ^ 2 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹

/-- Definitional unfolding of `detCountMainTerm`. -/
lemma detCountMainTerm_def (h N : ℕ) :
    detCountMainTerm h N =
      (16 / (riemannZeta 2).re) * (N : ℝ) ^ 2 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹ := rfl

/-- Evaluation of the main term using $\zeta(2) = \pi^2 / 6$, yielding
$\frac{96}{\pi^2} N^2 \sum_{d \mid h} \frac{1}{d}$. -/
lemma detCountMainTerm_eq_pi_sq (h N : ℕ) :
    detCountMainTerm h N = (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 * ∑ d ∈ h.divisors, (d : ℝ)⁻¹ := by
  rw [detCountMainTerm_def, riemannZeta_two]
  have hre : (((Real.pi : ℂ) ^ 2 / 6)).re = Real.pi ^ 2 / 6 := by
    norm_cast
  rw [hre]
  ring

/-- The value $\zeta(2) = \pi^2 / 6$ is real, so its imaginary part vanishes. -/
lemma riemannZeta_two_im : (riemannZeta 2).im = 0 := by
  rw [riemannZeta_two]
  norm_cast

/-- Complex-valued form of `detCountMainTerm`, showing that `(riemannZeta 2).re` captures the
exact complex value of $\zeta(2)$. -/
lemma detCountMainTerm_complex (h N : ℕ) :
    (detCountMainTerm h N : ℂ) =
      (16 / riemannZeta 2) * (N : ℂ) ^ 2 * ∑ d ∈ h.divisors, (d : ℂ)⁻¹ := by
  have hzeta : ((riemannZeta 2).re : ℂ) = riemannZeta 2 := by
    have h := Complex.re_add_im (riemannZeta 2)
    rw [riemannZeta_two_im] at h
    simpa using h
  rw [detCountMainTerm_def]
  push_cast
  rw [hzeta]

/-- The error term $E_{\ell^\infty}(h, N) = T(h, N) - \frac{16}{\zeta(2)} N^2 \sum_{d \mid h} 1/d$.
-/
noncomputable def detCountError (h N : ℕ) : ℝ :=
  (matrixDetCount h N : ℝ) - detCountMainTerm h N

/-- Definitional unfolding of `detCountError`. -/
lemma detCountError_def (h N : ℕ) :
    detCountError h N = (matrixDetCount h N : ℝ) - detCountMainTerm h N := rfl

/-- Exact decomposition $T(h, N) = \text{main term} + E_{\ell^\infty}(h, N)$. -/
lemma matrixDetCount_eq_main_add_error (h N : ℕ) :
    (matrixDetCount h N : ℝ) = detCountMainTerm h N + detCountError h N := by
  rw [detCountError_def]
  ring

/-! ### Concrete Non-Vacuity and Negative Witnesses -/

/-- The $2 \times 2$ identity matrix lies in `detMatrixBox 1 N` whenever `1 ≤ N`. -/
lemma identity_mem_detMatrixBox_one (N : ℕ) (hN : 1 ≤ N) :
    (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ detMatrixBox 1 N := by
  rw [mem_detMatrixBox_iff]
  refine ⟨by simp, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Non-vacuity witness: `0 < matrixDetCount 1 1`. -/
lemma matrixDetCount_one_one_pos : 0 < matrixDetCount 1 1 := by
  rw [matrixDetCount_def]
  exact Finset.card_pos.mpr ⟨1, identity_mem_detMatrixBox_one 1 le_rfl⟩

/-- Concrete evaluation witness: `restrictedDivisorCount 1 1 = 2`, corresponding to
`(1, 1)` and `(-1, -1)`. -/
lemma restrictedDivisorCount_one_one : restrictedDivisorCount 1 1 = 2 := by
  rw [restrictedDivisorCount_def]
  decide

/-- Negative witness: the all-ones $2 \times 2$ matrix has determinant $0 \neq 1$ and hence never
belongs to `detMatrixBox 1 N`. -/
lemma not_ones_mem_detMatrixBox_one (N : ℕ) :
    Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ)) ∉ detMatrixBox 1 N := by
  rw [mem_detMatrixBox_iff, mem_detMatrixSet_iff]
  intro h
  have hdet : (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ))).det = 0 := by
    rw [Matrix.det_fin_two]
    simp
  omega

/-- Regime non-vacuity witness: for every $\delta \in (0, 1]$ and $N \ge 1$, the choice
$h = 2 N^2$ satisfies $1 \le h \le 2 N^2$ and $N \le N^{1 + \delta} \le h$. -/
lemma two_mul_sq_mem_regime {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ 2 * N ^ 2 ∧ 2 * N ^ 2 ≤ 2 * N ^ 2 ∧
      (N : ℝ) ≤ (N : ℝ) ^ (1 + δ) ∧ (N : ℝ) ^ (1 + δ) ≤ ((2 * N ^ 2 : ℕ) : ℝ) := by
  have hN_pos : 0 < N := by omega
  have hsq : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨by omega, le_rfl, ?_, ?_⟩
  · calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  · calc
      (N : ℝ) ^ (1 + δ) ≤ (N : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ = (N : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (N : ℝ) 2
      _ ≤ ((2 * N ^ 2 : ℕ) : ℝ) := by
        push_cast
        linarith [sq_nonneg (N : ℝ)]

end Papers.arxiv_2509_20259

