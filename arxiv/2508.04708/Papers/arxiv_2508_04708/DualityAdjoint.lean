module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramamonjy Andriamifidisoa (arXiv metadata:
   Ramamonjy Aandriamifidisoa) and Loukman Ben Saindou, "Algebraic Framework for Discrete
   Dynamical Systems over Laurent Series", arXiv:2508.04708 (v1),
   https://arxiv.org/abs/2508.04708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2508_04708.Defs

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic Framework for Discrete Dynamical Systems over Laurent Series: Duality and Adjointness

This module establishes, under standard Lean axioms, the algebraic duality between the ring of
multivariate Laurent polynomials $\mathbf{D}' = F[X_1, X_1^{-1}, \dots, X_r, X_r^{-1}]$
(`LaurentPolyRing F r`) and the space of formal bilateral Laurent series
$\mathbf{A}' = F[[Y_1, Y_1^{-1}, \dots, Y_r, Y_r^{-1}]]$ (`LaurentSeriesSpace F r`), proves that
the shift operator $\sigma_d$ on $\mathbf{A}'$ is the algebraic transpose adjoint of the
multiplication operator $m_d$ on $\mathbf{D}'$, derives the resulting behavioral orthogonality
characterization of autoregressive systems, and analyzes bidirectional sequence filtering.

## Main declarations

* `Papers.arxiv_2508_04708.dualityLeftHom`, `Papers.arxiv_2508_04708.dualityRightHom`,
  `Papers.arxiv_2508_04708.dualityRightEquiv`:
  the canonical $F$-linear pairing maps $\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$ and
  $\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$, injectivity of both maps
  (`dualityLeftHom_injective`, `dualityRightHom_injective`), bijectivity and linear equivalence
  $\mathbf{A}' \simeq_F \mathrm{Hom}_F(\mathbf{D}', F)$ (`dualityRightHom_surjective`,
  `dualityRightHom_bijective`, `dualityRightEquiv`), nondegeneracy of `scalarProduct`
  (`eq_zero_of_forall_scalarProduct_right`, `eq_zero_of_forall_scalarProduct_left`), and strict
  non-surjectivity of `dualityLeftHom` for $r \ge 1$ over any field
  (`not_surjective_dualityLeftHom`, `duality_summary_of_field`, `duality_summary_real_witness`).
* `Papers.arxiv_2508_04708.mulOp`, `Papers.arxiv_2508_04708.mulOpDLinear`,
  `Papers.arxiv_2508_04708.shiftOpDLinear`:
  the $F$-linear and $\mathbf{D}'$-linear multiplication operator $m_d : c \mapsto c \cdot d$ on
  $\mathbf{D}'$ with convolution coefficient formula `coeff_mulOp`, together with the
  $\mathbf{D}'$-linear lift of the shift operator $\sigma_d$ on $\mathbf{A}'$ and symmetric shift
  coefficient formula `coeff_shiftOp_comm`.
* `Papers.arxiv_2508_04708.scalarProduct_mulOp_left`,
  `Papers.arxiv_2508_04708.dualTranspose_mulOp_comp_dualityRightHom`,
  `Papers.arxiv_2508_04708.adjoint_mulOp_eq_shiftOp`,
  `Papers.arxiv_2508_04708.dualTranspose_mulOp_eq_conj_shiftOp`,
  `Papers.arxiv_2508_04708.adjoint_mulOp_real_witness`,
  `Papers.arxiv_2508_04708.eq_shiftOp_of_forall_scalarProduct_eq`:
  pairing adjointness $\langle m_d(c), W \rangle = \langle c, \sigma_d(W) \rangle$, commutation of
  $\mathrm{Hom}_F(m_d, F)$ (`Module.Dual.transpose (mulOp d)`) with `dualityRightHom`, the
  transported and conjugated adjoint identities identifying $\sigma_d$ as the adjoint of $m_d$,
  and uniqueness of the adjoint operator.
* `Papers.arxiv_2508_04708.mem_autoregressiveBehavior_iff_forall_scalarProduct_mul`,
  `Papers.arxiv_2508_04708.mem_autoregressiveBehavior_singleton_iff_ideal_orthog`:
  behavioral orthogonality characterizing membership in $\ker R(X)$ via vanishing scalar pairings
  against polynomial multiples of the rows of $R(X)$ (and ideal orthogonality against
  $\langle P \rangle \subseteq \mathbf{D}'$ in the scalar case $k = l = 1$).
* `Papers.arxiv_2508_04708.symSumFilterPoly`, `Papers.arxiv_2508_04708.bistFilterPoly`,
  `Papers.arxiv_2508_04708.bistInputSeries`,
  `Papers.arxiv_2508_04708.shiftOp_bistFilterPoly_bistInputSeries_eq`:
  univariate bidirectional sequence filters $X^{-1} + X$ and $\frac{1}{2} X^{-1} + \frac{1}{2} X$,
  action on $W(Y) = Y^{-1} + 2 + 3 Y$, and the exact five-term output identity.

## Source correspondence

* `ART-LA.tex` (`arXiv:2508.04708v1`):
  - Section 3, Proposition 3.1 and Definition 3.2:
    duality properties of the scalar product (`dualityLeftHom`, `dualityRightHom`,
    `dualityLeftHom_injective`, `dualityRightHom_injective`, `dualityRightHom_surjective`,
    `dualityRightEquiv`, `not_surjective_dualityLeftHom`, `duality_summary_of_field`,
    `duality_summary_real_witness`).
  - Section 3, Example 3.4: dual pairing evaluation on $d(X) = X^{-1} + X$ and
    $W(Y) = Y^{-1} + 2 Y$ (`dualityLeftHom_example34`, `dualityRightHom_example34`).
  - Section 3, Lemma 3.5: multiplication and shift operators on $\mathbf{D}'$ and $\mathbf{A}'$
    (`mulOp`, `coeff_mulOp`, `mulOpDLinear`, `coeff_shiftOp_comm`, `shiftOpDLinear`).
  - Section 3, Theorem 3.6 and behavioral duality connection to Section 2.3, Definition 2.11:
    adjoint of the multiplication operator (`scalarProduct_mulOp_left`,
    `dualTranspose_mulOp_comp_dualityRightHom`, `adjoint_mulOp_eq_shiftOp`,
    `dualTranspose_mulOp_eq_conj_shiftOp`, `adjoint_mulOp_real_witness`,
    `eq_shiftOp_of_forall_scalarProduct_eq`,
    `mem_autoregressiveBehavior_iff_forall_scalarProduct_mul`,
    `mem_autoregressiveBehavior_singleton_iff_ideal_orthog`).
  - Section 3, Example 3.7: symmetric bidirectional sum filter $P(X) = X^{-1} + X$
    (`symSumFilterPoly`, `coeff_shiftOp_symSumFilterPoly`).
  - Section 3, Example 3.8 and Section 2.2, Example 2.5: weighted-average
    bidirectional smoothing filter $P(X) = 0.5 X^{-1} + 0.5 X$ applied to
    $W(Y) = Y^{-1} + 2 + 3 Y$ (`bistFilterPoly`, `bistInputSeries`, `coeff_shiftOp_bistFilterPoly`,
    `coeff_shiftOp_bist_neg_one`, `coeff_shiftOp_bist_zero`, `coeff_shiftOp_bist_one`,
    `shiftOp_bistFilterPoly_bistInputSeries_eq`).

## Formalization notes

* Section 3, Example 3.8 (`\label{ex:bist}`, `arXiv:2508.04708v1`, lines 470–496): for the input
  sequence $W(Y) = Y^{-1} + 2 + 3 Y$ ($W_{-1} = 1$, $W_0 = 2$, $W_1 = 3$, and $W_k = 0$ otherwise)
  and the bidirectional averaging filter $P(X) = 0.5 X^{-1} + 0.5 X$ with
  $(P(X) \circ W(Y))_k = 0.5 (W_{k-1} + W_{k+1})$, the itemized calculation evaluates only
  $k = -1, 0, 1$ (obtaining $1, 2, 1$) and concludes on line 481 and in Table 1 (line 492) that
  $P(X) \circ W(Y) = Y^{-1} + 2 + Y$ with output $0$ at $k = -2$ and $k = 2$. At the adjacent
  indices $k = -2$ and $k = 2$, the formula gives
  $(P(X) \circ W(Y))_{-2} = 0.5 (W_{-3} + W_{-1}) = 0.5 (0 + 1) = 0.5$ and
  $(P(X) \circ W(Y))_2 = 0.5 (W_1 + W_3) = 0.5 (3 + 0) = 1.5$ (`coeff_shiftOp_bist_neg_two`,
  `coeff_shiftOp_bist_two`), while all indices with $|k| > 2$ vanish
  (`coeff_shiftOp_bist_of_abs_gt_two`). Consequently, the three-term truncation differs from
  $P(X) \circ W(Y)$ (`shiftOp_bist_ne_threeTermTruncated`), and the exact transformed series is
  $0.5 Y^{-2} + Y^{-1} + 2 + Y + 1.5 Y^2$ (`shiftOp_bistFilterPoly_bistInputSeries_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2508_04708

/-! ### Duality Properties of the Scalar Product -/

/-- The canonical $F$-linear homomorphism $\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$ sending
each Laurent polynomial $d(X)$ to the functional $W(Y) \mapsto \langle d(X), W(Y) \rangle$. -/
noncomputable def dualityLeftHom (F : Type*) [CommRing F] (r : ℕ) :
    LaurentPolyRing F r →ₗ[F] Module.Dual F (LaurentSeriesSpace F r) :=
  scalarProduct F r

theorem dualityLeftHom_def (F : Type*) [CommRing F] (r : ℕ) :
    dualityLeftHom F r = scalarProduct F r :=
  rfl

@[simp, grind =]
theorem dualityLeftHom_apply {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    dualityLeftHom F r d W = scalarProduct F r d W :=
  rfl

/-- The canonical $F$-linear homomorphism $\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$ sending
each formal Laurent series $W(Y)$ to the linear functional
$d(X) \mapsto \langle d(X), W(Y) \rangle$. -/
noncomputable def dualityRightHom (F : Type*) [CommRing F] (r : ℕ) :
    LaurentSeriesSpace F r →ₗ[F] Module.Dual F (LaurentPolyRing F r) :=
  (scalarProduct F r).flip

theorem dualityRightHom_def (F : Type*) [CommRing F] (r : ℕ) :
    dualityRightHom F r = (scalarProduct F r).flip :=
  rfl

@[simp, grind =]
theorem dualityRightHom_apply {F : Type*} [CommRing F] {r : ℕ}
    (W : LaurentSeriesSpace F r) (d : LaurentPolyRing F r) :
    dualityRightHom F r W d = scalarProduct F r d W :=
  rfl

/-- Injectivity of the left pairing homomorphism
$\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$, proved by evaluating functionals on formal
series monomials $Y^\gamma$. -/
theorem dualityLeftHom_injective (F : Type*) [CommRing F] (r : ℕ) :
    Function.Injective (dualityLeftHom F r) := by
  intro d₁ d₂ h
  ext γ
  have hγ := DFunLike.congr_fun h (seriesMonomial F γ)
  simpa only [dualityLeftHom_apply, scalarProduct_seriesMonomial_right] using hγ

@[simp]
theorem ker_dualityLeftHom (F : Type*) [CommRing F] (r : ℕ) :
    LinearMap.ker (dualityLeftHom F r) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (dualityLeftHom_injective F r)

/-- Left nondegeneracy of the scalar product: if $\langle d, W \rangle = 0$ for every Laurent
series $W \in \mathbf{A}'$, then $d = 0$. -/
theorem eq_zero_of_forall_scalarProduct_right {F : Type*} [CommRing F] {r : ℕ}
    {d : LaurentPolyRing F r}
    (h : ∀ W : LaurentSeriesSpace F r, scalarProduct F r d W = 0) :
    d = 0 := by
  apply dualityLeftHom_injective F r
  refine LinearMap.ext fun W ↦ ?_
  simp [h W]

theorem scalarProduct_ext_left {F : Type*} [CommRing F] {r : ℕ}
    {d₁ d₂ : LaurentPolyRing F r}
    (h : ∀ W : LaurentSeriesSpace F r, scalarProduct F r d₁ W = scalarProduct F r d₂ W) :
    d₁ = d₂ := by
  apply dualityLeftHom_injective F r
  refine LinearMap.ext fun W ↦ ?_
  simpa using h W

/-- Injectivity of the right pairing homomorphism
$\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$, proved by evaluating functionals on Laurent
polynomial monomials $X^\gamma$. -/
theorem dualityRightHom_injective (F : Type*) [CommRing F] (r : ℕ) :
    Function.Injective (dualityRightHom F r) := by
  intro W₁ W₂ h
  ext γ
  have hγ := DFunLike.congr_fun h (laurentMonomial F γ)
  simpa only [dualityRightHom_apply, scalarProduct_laurentMonomial_left] using hγ

@[simp]
theorem ker_dualityRightHom (F : Type*) [CommRing F] (r : ℕ) :
    LinearMap.ker (dualityRightHom F r) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (dualityRightHom_injective F r)

/-- Right nondegeneracy of the scalar product: if $\langle d, W \rangle = 0$ for every Laurent
polynomial $d \in \mathbf{D}'$, then $W = 0$. -/
theorem eq_zero_of_forall_scalarProduct_left {F : Type*} [CommRing F] {r : ℕ}
    {W : LaurentSeriesSpace F r}
    (h : ∀ d : LaurentPolyRing F r, scalarProduct F r d W = 0) :
    W = 0 := by
  apply dualityRightHom_injective F r
  refine LinearMap.ext fun d ↦ ?_
  simp [h d]

theorem scalarProduct_ext_right {F : Type*} [CommRing F] {r : ℕ}
    {W₁ W₂ : LaurentSeriesSpace F r}
    (h : ∀ d : LaurentPolyRing F r, scalarProduct F r d W₁ = scalarProduct F r d W₂) :
    W₁ = W₂ := by
  apply dualityRightHom_injective F r
  refine LinearMap.ext fun d ↦ ?_
  simpa using h d

private lemma dualityRightHom_ofCoeff_apply {F : Type*} [CommRing F] {r : ℕ}
    (ψ : Module.Dual F (LaurentPolyRing F r)) (d : LaurentPolyRing F r) :
    dualityRightHom F r
        (TotalAddMonoidAlgebra.ofCoeff fun α ↦ ψ (laurentMonomial F α)) d = ψ d := by
  rw [dualityRightHom_apply, scalarProduct_apply]
  conv_rhs => rw [← sum_laurentTerm_eq d]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeff_ofCoeff_laurentSeries, ← smul_laurentMonomial, map_smul, smul_eq_mul]

/-- Surjectivity of the right pairing homomorphism
$\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$: every $F$-linear functional $\psi$ on
$\mathbf{D}'$ is represented by the Laurent series with coefficients
$W_\alpha = \psi(X^\alpha)$. -/
theorem dualityRightHom_surjective (F : Type*) [CommRing F] (r : ℕ) :
    Function.Surjective (dualityRightHom F r) := by
  intro ψ
  refine ⟨TotalAddMonoidAlgebra.ofCoeff fun α ↦ ψ (laurentMonomial F α), ?_⟩
  refine LinearMap.ext fun d ↦ ?_
  exact dualityRightHom_ofCoeff_apply ψ d

@[simp]
theorem range_dualityRightHom (F : Type*) [CommRing F] (r : ℕ) :
    LinearMap.range (dualityRightHom F r) = ⊤ :=
  LinearMap.range_eq_top.mpr (dualityRightHom_surjective F r)

/-- Bijectivity of the right pairing homomorphism
$\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$. -/
theorem dualityRightHom_bijective (F : Type*) [CommRing F] (r : ℕ) :
    Function.Bijective (dualityRightHom F r) :=
  ⟨dualityRightHom_injective F r, dualityRightHom_surjective F r⟩

/-- Canonical $F$-linear isomorphism $\mathbf{A}' \simeq_F \mathrm{Hom}_F(\mathbf{D}', F)$
identifying formal bilateral Laurent series with $F$-linear functionals on multivariate Laurent
polynomials via the scalar product. -/
noncomputable def dualityRightEquiv (F : Type*) [CommRing F] (r : ℕ) :
    LaurentSeriesSpace F r ≃ₗ[F] Module.Dual F (LaurentPolyRing F r) where
  __ := dualityRightHom F r
  invFun ψ := TotalAddMonoidAlgebra.ofCoeff fun α ↦ ψ (laurentMonomial F α)
  left_inv W := by
    ext α
    simp
  right_inv ψ := by
    refine LinearMap.ext fun d ↦ ?_
    exact dualityRightHom_ofCoeff_apply ψ d

theorem dualityRightEquiv_def (F : Type*) [CommRing F] (r : ℕ) :
    (dualityRightEquiv F r).toLinearMap = dualityRightHom F r :=
  rfl

@[simp, grind =]
theorem dualityRightEquiv_apply {F : Type*} [CommRing F] {r : ℕ}
    (W : LaurentSeriesSpace F r) (d : LaurentPolyRing F r) :
    dualityRightEquiv F r W d = scalarProduct F r d W :=
  rfl

@[simp, grind =]
theorem coeff_dualityRightEquiv_symm {F : Type*} [CommRing F] {r : ℕ}
    (ψ : Module.Dual F (LaurentPolyRing F r)) (α : Fin r → ℤ) :
    ((dualityRightEquiv F r).symm ψ).coeff α = ψ (laurentMonomial F α) :=
  rfl

theorem scalarProduct_dualityRightEquiv_symm {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (ψ : Module.Dual F (LaurentPolyRing F r)) :
    scalarProduct F r d ((dualityRightEquiv F r).symm ψ) = ψ d := by
  rw [← dualityRightEquiv_apply, LinearEquiv.apply_symm_apply]

/-- In dimension $r = 0$, the lattice $\mathbb{Z}^0$ is a singleton, so the left duality map
$\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$ is surjective (showing that the dimension bound
$1 \le r$ for non-surjectivity is sharp). -/
theorem dualityLeftHom_zero_surjective (F : Type*) [CommRing F] :
    Function.Surjective (dualityLeftHom F 0) := by
  intro φ
  refine ⟨laurentTerm F 0 (φ (seriesMonomial F 0)), ?_⟩
  refine LinearMap.ext fun W ↦ ?_
  have hW : W = W.coeff 0 • seriesMonomial F 0 := by
    ext α
    rw [Subsingleton.elim α 0, coeff_smul_laurentSeries_apply, coeff_seriesMonomial_self,
      smul_eq_mul, mul_one]
  conv_rhs => rw [hW]
  rw [dualityLeftHom_apply, scalarProduct_laurentTerm_left, map_smul, smul_eq_mul, mul_comm]

/-- For $r \ge 1$ over any field $F$, the left duality homomorphism
$\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$ is strictly non-surjective: any functional on
$\mathbf{A}'$ vanishing on finitely supported series while taking a nonzero value on the constant
all-ones series cannot be represented by a Laurent polynomial. -/
theorem not_surjective_dualityLeftHom {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r) :
    ¬ Function.Surjective (dualityLeftHom F r) := by
  let S : Submodule F (LaurentSeriesSpace F r) :=
    (finSuppSeqSubmodule F r).comap (laurentSeriesEquivSeq F r).toLinearMap
  let u : LaurentSeriesSpace F r := TotalAddMonoidAlgebra.ofCoeff fun _ ↦ (1 : F)
  have hu : u ∉ S := by
    intro huS
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, laurentSeriesEquivSeq_apply,
      mem_finSuppSeqSubmodule_iff] at huS
    have hsupp : u.coeff.support = Set.univ := by
      ext α
      simp [u]
    rw [hsupp] at huS
    let emb : ℤ → (Fin r → ℤ) := fun n _ ↦ n
    have hemb : Function.Injective emb := by
      intro m n hmn
      exact congr_fun hmn ⟨0, hr⟩
    have : Infinite (Fin r → ℤ) := Infinite.of_injective emb hemb
    exact Set.infinite_univ huS
  obtain ⟨φ, hφu, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  intro hsurj
  obtain ⟨d, hd⟩ := hsurj φ
  have hd0 : d = 0 := by
    ext α
    have hmem : seriesMonomial F α ∈ S := by
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, laurentSeriesEquivSeq_seriesMonomial]
      exact kroneckerSeq_mem_finSuppSeqSubmodule F α
    have hφmono : φ (seriesMonomial F α) = 0 := by
      rw [← Submodule.mem_bot (R := F), ← hφS]
      exact Submodule.mem_map_of_mem hmem
    calc
      d.coeff α = dualityLeftHom F r d (seriesMonomial F α) := by
        rw [dualityLeftHom_apply, scalarProduct_seriesMonomial_right]
      _ = φ (seriesMonomial F α) := by rw [hd]
      _ = 0 := hφmono
      _ = (0 : LaurentPolyRing F r).coeff α := rfl
  rw [hd0, map_zero] at hd
  exact hφu (by rw [← hd]; rfl)

/-- Complete duality profile over a field $F$ in dimension $r \ge 1$: the left pairing map
$\mathbf{D}' \to \mathrm{Hom}_F(\mathbf{A}', F)$ is injective but not surjective, whereas the
right pairing map $\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$ is bijective. -/
theorem duality_summary_of_field {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (dualityLeftHom F r) ∧
      ¬ Function.Surjective (dualityLeftHom F r) ∧
      Function.Bijective (dualityRightHom F r) :=
  ⟨dualityLeftHom_injective F r, not_surjective_dualityLeftHom hr, dualityRightHom_bijective F r⟩

/-- Concrete intended-domain witness for the duality profile over $\mathbb{R}$ in dimension
$r = 2$: `dualityLeftHom ℝ 2` is injective but not surjective, while `dualityRightHom ℝ 2` is
bijective. -/
theorem duality_summary_real_witness :
    Function.Injective (dualityLeftHom ℝ 2) ∧
      ¬ Function.Surjective (dualityLeftHom ℝ 2) ∧
      Function.Bijective (dualityRightHom ℝ 2) :=
  duality_summary_of_field (F := ℝ) (r := 2) (by decide)

/-- Evaluation of the left duality functional of $d(X) = X^{-1} + X$ on $W(Y) = Y^{-1} + 2 Y$. -/
theorem dualityLeftHom_example34 (F : Type*) [CommRing F] :
    dualityLeftHom F 1 (example34Poly F) (example34Series F) = 3 := by
  rw [dualityLeftHom_apply, scalarProduct_example34]

/-- Evaluation of the right duality functional of $W(Y) = Y^{-1} + 2 Y$ on $d(X) = X^{-1} + X$. -/
theorem dualityRightHom_example34 (F : Type*) [CommRing F] :
    dualityRightHom F 1 (example34Series F) (example34Poly F) = 3 := by
  rw [dualityRightHom_apply, scalarProduct_example34]

/-! ### Multiplication and Shift Operators on $\mathbf{D}'$ and $\mathbf{A}'$ -/

/-- The $F$-linear multiplication operator $m_d : \mathbf{D}' \to_F \mathbf{D}'$ associated to a
Laurent polynomial $d(X) \in \mathbf{D}'$, sending $c(X) \mapsto c(X) \cdot d(X)$. -/
noncomputable def mulOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) : LaurentPolyRing F r →ₗ[F] LaurentPolyRing F r where
  toFun c := c * d
  map_add' c₁ c₂ := add_mul c₁ c₂ d
  map_smul' a c := smul_mul_assoc a c d

theorem mulOp_def {F : Type*} [CommRing F] {r : ℕ} (d c : LaurentPolyRing F r) :
    mulOp d c = c * d :=
  rfl

@[simp, grind =]
theorem mulOp_apply {F : Type*} [CommRing F] {r : ℕ} (d c : LaurentPolyRing F r) :
    mulOp d c = c * d :=
  rfl

@[simp]
theorem mulOp_zero {F : Type*} [CommRing F] {r : ℕ} :
    mulOp (0 : LaurentPolyRing F r) = 0 := by
  ext c
  simp

@[simp]
theorem mulOp_one {F : Type*} [CommRing F] {r : ℕ} :
    mulOp (1 : LaurentPolyRing F r) = LinearMap.id := by
  ext c
  simp

theorem mulOp_add {F : Type*} [CommRing F] {r : ℕ} (d₁ d₂ : LaurentPolyRing F r) :
    mulOp (d₁ + d₂) = mulOp d₁ + mulOp d₂ := by
  refine LinearMap.ext fun c ↦ ?_
  simp [mul_add]

theorem mulOp_neg {F : Type*} [CommRing F] {r : ℕ} (d : LaurentPolyRing F r) :
    mulOp (-d) = -mulOp d := by
  refine LinearMap.ext fun c ↦ ?_
  simp

theorem mulOp_sub {F : Type*} [CommRing F] {r : ℕ} (d₁ d₂ : LaurentPolyRing F r) :
    mulOp (d₁ - d₂) = mulOp d₁ - mulOp d₂ := by
  refine LinearMap.ext fun c ↦ ?_
  simp [mul_sub]

theorem mulOp_smul {F : Type*} [CommRing F] {r : ℕ} (a : F) (d : LaurentPolyRing F r) :
    mulOp (a • d) = a • mulOp d := by
  refine LinearMap.ext fun c ↦ ?_
  simp

theorem mulOp_mul {F : Type*} [CommRing F] {r : ℕ} (d₁ d₂ : LaurentPolyRing F r) :
    mulOp (d₁ * d₂) = (mulOp d₁).comp (mulOp d₂) := by
  refine LinearMap.ext fun c ↦ ?_
  simp [mul_assoc, mul_comm d₁ d₂]

theorem mulOp_sum {F : Type*} [CommRing F] {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolyRing F r) :
    mulOp (∑ i ∈ s, f i) = ∑ i ∈ s, mulOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, mulOp_add, ih, Finset.sum_insert hi]

/-- Bundled ring homomorphism $\mathbf{D}' \to \mathrm{End}_F(\mathbf{D}')$ sending $d(X)$ to the
multiplication operator $m_d$. -/
noncomputable def mulOpRingHom (F : Type*) [CommRing F] (r : ℕ) :
    LaurentPolyRing F r →+* Module.End F (LaurentPolyRing F r) where
  toFun := mulOp
  map_one' := mulOp_one
  map_mul' := mulOp_mul
  map_zero' := mulOp_zero
  map_add' := mulOp_add

@[simp]
theorem mulOpRingHom_apply {F : Type*} [CommRing F] {r : ℕ} (d : LaurentPolyRing F r) :
    mulOpRingHom F r d = mulOp d :=
  rfl

theorem mulOp_laurentTerm {F : Type*} [CommRing F] {r : ℕ}
    (β α : Fin r → ℤ) (b a : F) :
    mulOp (laurentTerm F β b) (laurentTerm F α a) = laurentTerm F (α + β) (a * b) := by
  rw [mulOp_apply, laurentTerm_mul]

theorem mulOp_laurentMonomial {F : Type*} [CommRing F] {r : ℕ}
    (β α : Fin r → ℤ) :
    mulOp (laurentMonomial F β) (laurentMonomial F α) = laurentMonomial F (α + β) := by
  rw [mulOp_apply, laurentMonomial_mul]

private lemma coeff_finset_sum_laurentPoly {F : Type*} [CommRing F] {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolyRing F r) (α : Fin r → ℤ) :
    (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  simp only [← scalarProduct_seriesMonomial_right, map_sum, LinearMap.sum_apply]

/-- Convolution formula for the coefficients of the multiplication operator $m_d(c) = c \cdot d$
in $\mathbf{D}'$:
$(c \cdot d)_\alpha = \sum_{\gamma \in \mathbb{Z}^r} c_\gamma d_{\alpha - \gamma}$. -/
theorem coeff_mulOp {F : Type*} [CommRing F] {r : ℕ}
    (d c : LaurentPolyRing F r) (α : Fin r → ℤ) :
    (mulOp d c).coeff α = c.coeff.sum fun γ a ↦ a * d.coeff (α - γ) := by
  classical
  rw [mulOp_apply]
  conv_lhs => rw [← sum_laurentTerm_eq c, ← sum_laurentTerm_eq d]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, laurentTerm_mul]
  rw [coeff_finset_sum_laurentPoly, Finsupp.sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [coeff_finset_sum_laurentPoly]
  simp_rw [coeff_laurentTerm]
  by_cases hmem : α - γ ∈ d.coeff.support
  · rw [Finset.sum_eq_single (α - γ)]
    · rw [ite_eq_left_iff]
      intro hne
      exact (hne (add_sub_cancel γ α)).elim
    · intro β _ hβ
      rw [ite_eq_right_iff]
      intro hEq
      exact (hβ (eq_sub_of_add_eq' hEq)).elim
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [ite_eq_right_iff]
    intro hEq
    exact (hmem (eq_sub_of_add_eq' hEq ▸ hβ)).elim

/-- Over an integral domain $F$, multiplication $m_d$ on $\mathbf{D}'$ by any nonzero Laurent
polynomial $d \neq 0$ is injective. -/
theorem mulOp_injective {F : Type*} [CommRing F] [IsDomain F] {r : ℕ}
    {d : LaurentPolyRing F r} (hd : d ≠ 0) :
    Function.Injective (mulOp d) := by
  have hDom : IsDomain (LaurentPolyRing F r) := isDomain_laurentPolyRing F r
  intro c₁ c₂ h
  exact mul_right_cancel₀ hd h

/-- The multiplication operator $m_d : \mathbf{D}' \to_{\mathbf{D}'} \mathbf{D}'$ as an
endomorphism of $\mathbf{D}'$ preserving its $\mathbf{D}'$-module structure. -/
noncomputable def mulOpDLinear {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    LaurentPolyRing F r →ₗ[LaurentPolyRing F r] LaurentPolyRing F r where
  toFun c := c * d
  map_add' c₁ c₂ := add_mul c₁ c₂ d
  map_smul' p c := mul_assoc p c d

theorem mulOpDLinear_def {F : Type*} [CommRing F] {r : ℕ} (d c : LaurentPolyRing F r) :
    mulOpDLinear d c = c * d :=
  rfl

@[simp, grind =]
theorem mulOpDLinear_apply {F : Type*} [CommRing F] {r : ℕ} (d c : LaurentPolyRing F r) :
    mulOpDLinear d c = c * d :=
  rfl

@[simp]
theorem restrictScalars_mulOpDLinear {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    (mulOpDLinear d).restrictScalars F = mulOp d :=
  rfl

theorem shiftOp_smul {F : Type*} [CommRing F] {r : ℕ}
    (a : F) (d : LaurentPolyRing F r) :
    shiftOp (a • d) = a • shiftOp d := by
  refine LinearMap.ext fun W ↦ ?_
  rw [Algebra.smul_def, shiftOp_mul, LinearMap.comp_apply, shiftOp_algebraMap, LinearMap.smul_apply]

/-- Symmetric-index shift formula $(d(X) \circ W(Y))_\alpha = \sum_{\beta \in \mathbb{Z}^r}
d_\beta W_{\alpha + \beta}$ on $\mathbf{A}'$. -/
theorem coeff_shiftOp_comm {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    (shiftOp d W).coeff α = d.coeff.sum fun β b ↦ b * W.coeff (α + β) := by
  rw [coeff_shiftOp, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [add_comm]

/-- The shift operator $\sigma_d : \mathbf{A}' \to_{\mathbf{D}'} \mathbf{A}'$ as a
$\mathbf{D}'$-module endomorphism of $\mathbf{A}'$. -/
noncomputable def shiftOpDLinear {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    LaurentSeriesSpace F r →ₗ[LaurentPolyRing F r] LaurentSeriesSpace F r where
  toFun := shiftOp d
  map_add' := map_add (shiftOp d)
  map_smul' p W := by
    simp only [RingHom.id_apply, smul_laurentPoly_eq_shiftOp, ← LinearMap.comp_apply,
      ← shiftOp_mul, mul_comm d p]

theorem shiftOpDLinear_def {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    shiftOpDLinear d W = shiftOp d W :=
  rfl

@[simp, grind =]
theorem shiftOpDLinear_apply {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    shiftOpDLinear d W = shiftOp d W :=
  rfl

@[simp]
theorem restrictScalars_shiftOpDLinear {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    (shiftOpDLinear d).restrictScalars F = shiftOp d :=
  rfl

/-! ### Adjointness of Multiplication and Shift Operators and Behavioral Orthogonality -/

/-- Fundamental scalar-product adjointness between the multiplication operator $m_d$ on
$\mathbf{D}'$ and the shift operator $\sigma_d$ on $\mathbf{A}'$:
$\langle m_d(c), W \rangle = \langle c, \sigma_d(W) \rangle$. -/
theorem scalarProduct_mulOp_left {F : Type*} [CommRing F] {r : ℕ}
    (d c : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    scalarProduct F r (mulOp d c) W = scalarProduct F r c (shiftOp d W) := by
  rw [mulOp_apply, scalarProduct_shiftOp_right]

/-- Action of the dual transpose $\mathrm{Hom}_F(m_{X^\beta}, F)$ on the functional induced by
$W(Y)$ evaluated at a monomial $X^\alpha$:
$\mathrm{Hom}_F(m_{X^\beta}, F)(\langle \cdot, W \rangle)(X^\alpha) = W_{\alpha + \beta}$. -/
theorem dualTranspose_mulOp_laurentMonomial_apply {F : Type*} [CommRing F] {r : ℕ}
    (β α : Fin r → ℤ) (W : LaurentSeriesSpace F r) :
    Module.Dual.transpose (mulOp (laurentMonomial F β)) (dualityRightHom F r W)
        (laurentMonomial F α) =
      W.coeff (α + β) := by
  rw [Module.Dual.transpose_apply, LinearMap.comp_apply, mulOp_laurentMonomial,
    dualityRightHom_apply, scalarProduct_laurentMonomial_left]

/-- Linearity of the transposed multiplication operator $d \mapsto \mathrm{Hom}_F(m_d, F)$ over
finite sums in $\mathbf{D}'$. -/
theorem dualTranspose_mulOp_sum {F : Type*} [CommRing F] {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolyRing F r) :
    Module.Dual.transpose (mulOp (∑ i ∈ s, f i)) =
      ∑ i ∈ s, Module.Dual.transpose (mulOp (f i)) := by
  rw [mulOp_sum, map_sum]

/-- Commutation of the dual transpose $\mathrm{Hom}_F(m_d, F)$ (`Module.Dual.transpose (mulOp d)`)
with the canonical right duality map $\mathbf{A}' \to \mathrm{Hom}_F(\mathbf{D}', F)$. -/
theorem dualTranspose_mulOp_comp_dualityRightHom {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    (Module.Dual.transpose (mulOp d)).comp (dualityRightHom F r) =
      (dualityRightHom F r).comp (shiftOp d) := by
  refine LinearMap.ext fun W ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, dualityRightHom_apply,
    scalarProduct_mulOp_left]

theorem dualityRightEquiv_shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    dualityRightEquiv F r (shiftOp d W) =
      Module.Dual.transpose (mulOp d) (dualityRightEquiv F r W) := by
  refine LinearMap.ext fun c ↦ ?_
  simp only [dualityRightEquiv_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    scalarProduct_mulOp_left]

theorem dualityRightEquiv_symm_dualTranspose_mulOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (ψ : Module.Dual F (LaurentPolyRing F r)) :
    (dualityRightEquiv F r).symm (Module.Dual.transpose (mulOp d) ψ) =
      shiftOp d ((dualityRightEquiv F r).symm ψ) := by
  apply (dualityRightEquiv F r).injective
  rw [LinearEquiv.apply_symm_apply, dualityRightEquiv_shiftOp, LinearEquiv.apply_symm_apply]

/-- Transported along the canonical duality isomorphism
$\mathbf{A}' \simeq_F \mathrm{Hom}_F(\mathbf{D}', F)$, the dual transpose
$\mathrm{Hom}_F(m_d, F)$ of the multiplication operator $m_d$ on $\mathbf{D}'$ equals the shift
operator $\sigma_d$ on $\mathbf{A}'$. -/
theorem adjoint_mulOp_eq_shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    (dualityRightEquiv F r).symm.toLinearMap.comp
        ((Module.Dual.transpose (mulOp d)).comp (dualityRightEquiv F r).toLinearMap) =
      shiftOp d := by
  ext W α
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coeff_dualityRightEquiv_symm,
    Module.Dual.transpose_apply, dualityRightEquiv_apply, scalarProduct_mulOp_left,
    scalarProduct_laurentMonomial_left]

/-- Field-level specialization identifying the vector-space dual transpose of $m_d$ with the shift
operator $\sigma_d$ under $\mathbf{A}' \simeq_F \mathrm{Hom}_F(\mathbf{D}', F)$. -/
theorem adjoint_mulOp_eq_shiftOp_of_field {F : Type*} [Field F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    (dualityRightEquiv F r).symm.toLinearMap.comp
        ((Module.Dual.transpose (mulOp d)).comp (dualityRightEquiv F r).toLinearMap) =
      shiftOp d :=
  adjoint_mulOp_eq_shiftOp d

/-- Conjugated form of the adjoint identity: on $\mathrm{Hom}_F(\mathbf{D}', F)$, the dual
transpose $\mathrm{Hom}_F(m_d, F)$ equals the shift operator $\sigma_d$ transported along the
canonical duality isomorphism $\mathbf{A}' \simeq_F \mathrm{Hom}_F(\mathbf{D}', F)$. -/
theorem dualTranspose_mulOp_eq_conj_shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    Module.Dual.transpose (mulOp d) =
      (dualityRightEquiv F r).toLinearMap.comp
        ((shiftOp d).comp (dualityRightEquiv F r).symm.toLinearMap) := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dualityRightEquiv_shiftOp,
    LinearEquiv.apply_symm_apply]

/-- Concrete intended-domain witness for the adjointness identity over $\mathbb{R}$ in dimension
$r = 2$ with the nontrivial bivariate Laurent polynomial $d(X_1, X_2) = X_1^{-1} X_2 +
3 X_1^2 X_2^{-2}$ (`example23Two ℝ`). -/
theorem adjoint_mulOp_real_witness :
    example23Two ℝ ≠ 0 ∧
      (dualityRightEquiv ℝ 2).symm.toLinearMap.comp
          ((Module.Dual.transpose (mulOp (example23Two ℝ))).comp
            (dualityRightEquiv ℝ 2).toLinearMap) =
        shiftOp (example23Two ℝ) := by
  refine ⟨fun h ↦ ?_, adjoint_mulOp_eq_shiftOp (example23Two ℝ)⟩
  have hcoeff : (example23Two ℝ).coeff ![-1, 1] = 0 := by
    rw [h]
    rfl
  rw [coeff_example23Two_first] at hcoeff
  exact one_ne_zero hcoeff

/-- Uniqueness of the adjoint of $m_d$ on $\mathbf{A}'$: any $F$-linear operator $T$ satisfying
$\langle m_d(c), W \rangle = \langle c, T(W) \rangle$ for all $c \in \mathbf{D}'$ and
$W \in \mathbf{A}'$ equals $\sigma_d$. -/
theorem eq_shiftOp_of_forall_scalarProduct_eq {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r)
    (T : LaurentSeriesSpace F r →ₗ[F] LaurentSeriesSpace F r)
    (hT : ∀ (c : LaurentPolyRing F r) (W : LaurentSeriesSpace F r),
      scalarProduct F r (mulOp d c) W = scalarProduct F r c (T W)) :
    T = shiftOp d := by
  refine LinearMap.ext fun W ↦ ?_
  apply dualityRightHom_injective F r
  refine LinearMap.ext fun c ↦ ?_
  rw [dualityRightHom_apply, dualityRightHom_apply, ← hT c W, scalarProduct_mulOp_left]

/-- Dual uniqueness of the pre-adjoint $m_d$ on $\mathbf{D}'$: any $F$-linear operator $S$ on
$\mathbf{D}'$ satisfying $\langle S(c), W \rangle = \langle c, \sigma_d(W) \rangle$ for all
$c \in \mathbf{D}'$ and $W \in \mathbf{A}'$ equals $m_d$. -/
theorem eq_mulOp_of_forall_scalarProduct_eq {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r)
    (S : LaurentPolyRing F r →ₗ[F] LaurentPolyRing F r)
    (hS : ∀ (c : LaurentPolyRing F r) (W : LaurentSeriesSpace F r),
      scalarProduct F r (S c) W = scalarProduct F r c (shiftOp d W)) :
    S = mulOp d := by
  refine LinearMap.ext fun c ↦ ?_
  apply dualityLeftHom_injective F r
  refine LinearMap.ext fun W ↦ ?_
  rw [dualityLeftHom_apply, dualityLeftHom_apply, hS c W, ← scalarProduct_mulOp_left]

/-- A Laurent series $W \in \mathbf{A}'$ is annihilated by the shift operator $\sigma_d$ if and
only if it is orthogonal under `scalarProduct` to every polynomial multiple $c \cdot d$. -/
theorem shiftOp_eq_zero_iff_forall_scalarProduct {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    shiftOp d W = 0 ↔ ∀ c : LaurentPolyRing F r, scalarProduct F r (c * d) W = 0 := by
  constructor
  · intro hW c
    rw [← mulOp_apply, scalarProduct_mulOp_left, hW, map_zero]
  · intro h
    apply eq_zero_of_forall_scalarProduct_left
    intro c
    rw [← scalarProduct_mulOp_left, mulOp_apply]
    exact h c

/-- Behavioral orthogonality characterization of autoregressive systems: a multi-channel
trajectory $W \in (\mathbf{A}')^l$ belongs to $\ker R(X)$ if and only if for every row index $i$
and test polynomial $c \in \mathbf{D}'$, $\sum_{j=1}^l \langle c \cdot R_{ij}, W_j \rangle = 0$. -/
theorem mem_autoregressiveBehavior_iff_forall_scalarProduct_mul
    {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ autoregressiveBehavior R ↔
      ∀ (i : Fin k) (c : LaurentPolyRing F r),
        ∑ j : Fin l, scalarProduct F r (c * R i j) (W j) = 0 := by
  rw [mem_autoregressiveBehavior_iff_forall_row]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro hi c
    calc
      ∑ j : Fin l, scalarProduct F r (c * R i j) (W j)
          = ∑ j : Fin l, scalarProduct F r c (shiftOp (R i j) (W j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mulOp_apply, scalarProduct_mulOp_left]
      _ = scalarProduct F r c (∑ j : Fin l, shiftOp (R i j) (W j)) := by
            rw [map_sum]
      _ = 0 := by rw [hi, map_zero]
  · intro hi
    apply eq_zero_of_forall_scalarProduct_left
    intro c
    rw [map_sum]
    calc
      ∑ j : Fin l, scalarProduct F r c (shiftOp (R i j) (W j))
          = ∑ j : Fin l, scalarProduct F r (c * R i j) (W j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← scalarProduct_mulOp_left, mulOp_apply]
      _ = 0 := hi c

/-- Scalar ($k = l = 1$) ideal-orthogonality characterization of autoregressive behaviors: a
single-channel trajectory $W$ lies in the autoregressive kernel of $P \in \mathbf{D}'$ if and only
if $W_0$ annihilates the principal ideal $\langle P \rangle \subseteq \mathbf{D}'$ under the
scalar product. -/
theorem mem_autoregressiveBehavior_singleton_iff_ideal_orthog
    {F : Type*} [CommRing F] {r : ℕ}
    (P : LaurentPolyRing F r) (W : Fin 1 → LaurentSeriesSpace F r) :
    W ∈ autoregressiveBehavior (Matrix.of fun (_ _ : Fin 1) ↦ P) ↔
      ∀ q ∈ Ideal.span ({P} : Set (LaurentPolyRing F r)),
        scalarProduct F r q (W 0) = 0 := by
  rw [mem_autoregressiveBehavior_iff_forall_scalarProduct_mul]
  constructor
  · intro h q hq
    rw [Ideal.mem_span_singleton'] at hq
    obtain ⟨c, rfl⟩ := hq
    have hc := h 0 c
    simpa only [Fin.sum_univ_one, Matrix.of_apply] using hc
  · intro h i c
    rw [Fin.eq_zero i, Fin.sum_univ_one, Matrix.of_apply]
    exact h (c * P) (Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩)

/-! ### Bidirectional Sequence Transformations and Smoothing Filter Case Study -/

private lemma finOne_vec_eq_iff {a b : ℤ} :
    (![a] : Fin 1 → ℤ) = ![b] ↔ a = b := by
  constructor
  · intro h
    exact congr_fun h 0
  · rintro rfl
    rfl

private lemma finOne_neg_one_add (k : ℤ) :
    (![(-1 : ℤ)] : Fin 1 → ℤ) + ![k] = ![k - 1] := by
  ext i
  rw [Fin.eq_zero i]
  change -1 + k = k - 1
  omega

private lemma finOne_one_add (k : ℤ) :
    (![(1 : ℤ)] : Fin 1 → ℤ) + ![k] = ![k + 1] := by
  ext i
  rw [Fin.eq_zero i]
  change 1 + k = k + 1
  omega

/-- Symmetric univariate bidirectional sum filter $P(X) = X^{-1} + X \in \mathbf{D}'$. -/
noncomputable def symSumFilterPoly (F : Type*) [CommRing F] : LaurentPolyRing F 1 :=
  laurentMonomial F ![-1] + laurentMonomial F ![1]

theorem symSumFilterPoly_def (F : Type*) [CommRing F] :
    symSumFilterPoly F = laurentMonomial F ![-1] + laurentMonomial F ![1] :=
  rfl

@[simp]
theorem coeff_symSumFilterPoly_neg_one (F : Type*) [CommRing F] :
    (symSumFilterPoly F).coeff ![-1] = 1 := by
  have hne : (![1] : Fin 1 → ℤ) ≠ ![-1] := by decide
  simp [symSumFilterPoly, coeff_laurentMonomial_of_ne F hne]

@[simp]
theorem coeff_symSumFilterPoly_one (F : Type*) [CommRing F] :
    (symSumFilterPoly F).coeff ![1] = 1 := by
  have hne : (![-1] : Fin 1 → ℤ) ≠ ![1] := by decide
  simp [symSumFilterPoly, coeff_laurentMonomial_of_ne F hne]

/-- Bidirectional sequence sum transformation: applying $\sigma_{X^{-1} + X}$ to any univariate
Laurent series $W(Y)$ produces coefficients $(P(X) \circ W(Y))_k = W_{k-1} + W_{k+1}$. -/
@[grind =]
theorem coeff_shiftOp_symSumFilterPoly {F : Type*} [CommRing F]
    (W : LaurentSeriesSpace F 1) (k : ℤ) :
    (shiftOp (symSumFilterPoly F) W).coeff ![k] =
      W.coeff ![k - 1] + W.coeff ![k + 1] := by
  rw [symSumFilterPoly, shiftOp_add, LinearMap.add_apply, coeff_add_laurentSeries_apply,
    coeff_shiftOp_laurentMonomial, coeff_shiftOp_laurentMonomial,
    finOne_neg_one_add, finOne_one_add]

/-- Bidirectional weighted-average smoothing filter
$P(X) = \frac{1}{2} X^{-1} + \frac{1}{2} X \in \mathbf{D}'$ over $\mathbb{R}$. -/
noncomputable def bistFilterPoly : LaurentPolyRing ℝ 1 :=
  (1 / 2 : ℝ) • laurentMonomial ℝ ![-1] + (1 / 2 : ℝ) • laurentMonomial ℝ ![1]

theorem bistFilterPoly_def :
    bistFilterPoly =
      (1 / 2 : ℝ) • laurentMonomial ℝ ![-1] + (1 / 2 : ℝ) • laurentMonomial ℝ ![1] :=
  rfl

theorem bistFilterPoly_eq_smul_symSumFilterPoly :
    bistFilterPoly = (1 / 2 : ℝ) • symSumFilterPoly ℝ := by
  rw [bistFilterPoly, symSumFilterPoly, smul_add]

@[simp]
theorem coeff_bistFilterPoly_neg_one :
    bistFilterPoly.coeff ![-1] = 1 / 2 := by
  rw [bistFilterPoly_eq_smul_symSumFilterPoly, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_symSumFilterPoly_neg_one, smul_eq_mul, mul_one]

@[simp]
theorem coeff_bistFilterPoly_one :
    bistFilterPoly.coeff ![1] = 1 / 2 := by
  rw [bistFilterPoly_eq_smul_symSumFilterPoly, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_symSumFilterPoly_one, smul_eq_mul, mul_one]

/-- The smoothing filter $P(X) = \frac{1}{2} X^{-1} + \frac{1}{2} X$ is genuinely bidirectional
(non-causal), since its coefficient at index $-1$ is nonzero. -/
theorem not_isCausalSeq_bistFilterPoly :
    ¬ IsCausalSeq (⇑bistFilterPoly.coeff) := by
  rw [isCausalSeq_iff_forall_neg]
  intro h
  have h0 : bistFilterPoly.coeff ![-1] = 0 := h ![-1] ⟨0, by norm_num⟩
  rw [coeff_bistFilterPoly_neg_one] at h0
  norm_num at h0

/-- Weighted-average shift action of $P(X) = \frac{1}{2} X^{-1} + \frac{1}{2} X$:
$(P(X) \circ W(Y))_k = \frac{1}{2} (W_{k-1} + W_{k+1})$ for all $k \in \mathbb{Z}$. -/
@[grind =]
theorem coeff_shiftOp_bistFilterPoly (W : LaurentSeriesSpace ℝ 1) (k : ℤ) :
    (shiftOp bistFilterPoly W).coeff ![k] =
      (1 / 2 : ℝ) * (W.coeff ![k - 1] + W.coeff ![k + 1]) := by
  rw [bistFilterPoly_eq_smul_symSumFilterPoly, shiftOp_smul, LinearMap.smul_apply,
    coeff_smul_laurentSeries_apply, smul_eq_mul, coeff_shiftOp_symSumFilterPoly]

/-- Bidirectional input sequence $W(Y) = Y^{-1} + 2 + 3 Y \in \mathbf{A}'$ over $\mathbb{R}$, with
$W_{-1} = 1$, $W_0 = 2$, $W_1 = 3$, and $W_k = 0$ for $|k| > 1$. -/
noncomputable def bistInputSeries : LaurentSeriesSpace ℝ 1 :=
  seriesTerm ℝ ![-1] 1 + seriesTerm ℝ ![0] 2 + seriesTerm ℝ ![1] 3

theorem bistInputSeries_def :
    bistInputSeries = seriesTerm ℝ ![-1] 1 + seriesTerm ℝ ![0] 2 + seriesTerm ℝ ![1] 3 :=
  rfl

/-- Explicit piecewise formula for all coefficients of $W(Y) = Y^{-1} + 2 + 3 Y$. -/
theorem coeff_bistInputSeries (k : ℤ) :
    bistInputSeries.coeff ![k] =
      if k = -1 then 1 else if k = 0 then 2 else if k = 1 then 3 else 0 := by
  rw [bistInputSeries, coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply,
    coeff_seriesTerm, coeff_seriesTerm, coeff_seriesTerm]
  simp only [finOne_vec_eq_iff]
  by_cases h1 : k = -1
  · rw [h1]; norm_num
  · by_cases h0 : k = 0
    · rw [h0]; norm_num
    · by_cases hp1 : k = 1
      · rw [hp1]; norm_num
      · simp [h1, h0, hp1, Ne.symm h1, Ne.symm h0, Ne.symm hp1]

@[simp]
theorem coeff_bistInputSeries_neg_two :
    bistInputSeries.coeff ![-2] = 0 := by
  rw [coeff_bistInputSeries]
  norm_num

@[simp]
theorem coeff_bistInputSeries_neg_one :
    bistInputSeries.coeff ![-1] = 1 := by
  rw [coeff_bistInputSeries]
  norm_num

@[simp]
theorem coeff_bistInputSeries_zero :
    bistInputSeries.coeff ![0] = 2 := by
  rw [coeff_bistInputSeries]
  norm_num

@[simp]
theorem coeff_bistInputSeries_one :
    bistInputSeries.coeff ![1] = 3 := by
  rw [coeff_bistInputSeries]
  norm_num

@[simp]
theorem coeff_bistInputSeries_two :
    bistInputSeries.coeff ![2] = 0 := by
  rw [coeff_bistInputSeries]
  norm_num

theorem coeff_bistInputSeries_of_abs_gt_one {k : ℤ} (hk : 1 < |k|) :
    bistInputSeries.coeff ![k] = 0 := by
  have hk' : k < -1 ∨ 1 < k := by
    rcases lt_abs.mp hk with hpos | hneg
    · exact Or.inr hpos
    · exact Or.inl (by omega)
  rw [coeff_bistInputSeries]
  rcases hk' with hlt | hgt <;> split_ifs <;> first | rfl | (exfalso; omega)

/-- The input sequence $W(Y) = Y^{-1} + 2 + 3 Y$ is genuinely bidirectional (non-causal). -/
theorem not_isCausalSeq_bistInputSeries :
    ¬ IsCausalSeq bistInputSeries.coeff := by
  rw [isCausalSeq_iff_forall_neg]
  intro h
  have h0 : bistInputSeries.coeff ![-1] = 0 := h ![-1] ⟨0, by norm_num⟩
  rw [coeff_bistInputSeries_neg_one] at h0
  norm_num at h0

/-- Filtered output at $k = -1$: $\frac{1}{2}(W_{-2} + W_0) = \frac{1}{2}(0 + 2) = 1$. -/
@[simp]
theorem coeff_shiftOp_bist_neg_one :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![-1] = 1 := by
  rw [coeff_shiftOp_bistFilterPoly]
  norm_num

/-- Filtered output at $k = 0$: $\frac{1}{2}(W_{-1} + W_1) = \frac{1}{2}(1 + 3) = 2$. -/
@[simp]
theorem coeff_shiftOp_bist_zero :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![0] = 2 := by
  rw [coeff_shiftOp_bistFilterPoly]
  norm_num

/-- Filtered output at $k = 1$: $\frac{1}{2}(W_0 + W_2) = \frac{1}{2}(2 + 0) = 1$. -/
@[simp]
theorem coeff_shiftOp_bist_one :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![1] = 1 := by
  rw [coeff_shiftOp_bistFilterPoly]
  norm_num

/-- Boundary output at $k = -2$:
$\frac{1}{2}(W_{-3} + W_{-1}) = \frac{1}{2}(0 + 1) = \frac{1}{2}$. -/
@[simp]
theorem coeff_shiftOp_bist_neg_two :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![-2] = 1 / 2 := by
  rw [coeff_shiftOp_bistFilterPoly, coeff_bistInputSeries, coeff_bistInputSeries]
  norm_num

/-- Boundary output at $k = 2$: $\frac{1}{2}(W_1 + W_3) = \frac{1}{2}(3 + 0) = \frac{3}{2}$. -/
@[simp]
theorem coeff_shiftOp_bist_two :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![2] = 3 / 2 := by
  rw [coeff_shiftOp_bistFilterPoly, coeff_bistInputSeries, coeff_bistInputSeries]
  norm_num

/-- Outside the five-point support $\{-2, -1, 0, 1, 2\}$, all filtered coefficients vanish. -/
theorem coeff_shiftOp_bist_of_abs_gt_two {k : ℤ} (hk : 2 < |k|) :
    (shiftOp bistFilterPoly bistInputSeries).coeff ![k] = 0 := by
  have hbounds : k < -2 ∨ 2 < k := by
    rcases lt_abs.mp hk with hpos | hneg
    · exact Or.inr hpos
    · exact Or.inl (by omega)
  have h₁ : 1 < |k - 1| := by
    rw [lt_abs]
    rcases hbounds with hlt | hgt
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have h₂ : 1 < |k + 1| := by
    rw [lt_abs]
    rcases hbounds with hlt | hgt
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  rw [coeff_shiftOp_bistFilterPoly, coeff_bistInputSeries_of_abs_gt_one h₁,
    coeff_bistInputSeries_of_abs_gt_one h₂]
  norm_num

/-- The filtered series $P(X) \circ W(Y)$ differs from the three-term truncation
$Y^{-1} + 2 + Y$ because its boundary coefficients at $k = \pm 2$ are nonzero. -/
theorem shiftOp_bist_ne_threeTermTruncated :
    shiftOp bistFilterPoly bistInputSeries ≠
      seriesTerm ℝ ![-1] 1 + seriesTerm ℝ ![0] 2 + seriesTerm ℝ ![1] 1 := by
  intro h
  have hcoeff := congr_arg (fun S : LaurentSeriesSpace ℝ 1 ↦ S.coeff ![-2]) h
  have h₁ : (![-1] : Fin 1 → ℤ) ≠ ![-2] := by decide
  have h₂ : (![0] : Fin 1 → ℤ) ≠ ![-2] := by decide
  have h₃ : (![1] : Fin 1 → ℤ) ≠ ![-2] := by decide
  rw [coeff_shiftOp_bist_neg_two, coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply,
    coeff_seriesTerm_of_ne ℝ _ h₁, coeff_seriesTerm_of_ne ℝ _ h₂,
    coeff_seriesTerm_of_ne ℝ _ h₃] at hcoeff
  norm_num at hcoeff

/-- Exact five-term closed form for the bidirectional smoothing filter output:
$P(X) \circ W(Y) = \frac{1}{2} Y^{-2} + Y^{-1} + 2 + Y + \frac{3}{2} Y^2$. -/
theorem shiftOp_bistFilterPoly_bistInputSeries_eq :
    shiftOp bistFilterPoly bistInputSeries =
      seriesTerm ℝ ![-2] (1 / 2) + seriesTerm ℝ ![-1] 1 + seriesTerm ℝ ![0] 2 +
        seriesTerm ℝ ![1] 1 + seriesTerm ℝ ![2] (3 / 2) := by
  ext α
  have hα : α = ![α 0] := by
    ext i
    rw [Fin.eq_zero i]
    rfl
  rw [hα]
  set k : ℤ := α 0
  rw [coeff_shiftOp_bistFilterPoly, coeff_bistInputSeries, coeff_bistInputSeries,
    coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply, coeff_add_laurentSeries_apply,
    coeff_add_laurentSeries_apply, coeff_seriesTerm, coeff_seriesTerm, coeff_seriesTerm,
    coeff_seriesTerm, coeff_seriesTerm]
  simp only [finOne_vec_eq_iff]
  by_cases hk2 : k = -2
  · rw [hk2]; norm_num
  · by_cases hk1 : k = -1
    · rw [hk1]; norm_num
    · by_cases hk0 : k = 0
      · rw [hk0]; norm_num
      · by_cases hkp1 : k = 1
        · rw [hkp1]; norm_num
        · by_cases hkp2 : k = 2
          · rw [hkp2]; norm_num
          · have hk3 : k - 1 ≠ -1 ∧ k - 1 ≠ 0 ∧ k - 1 ≠ 1 := by omega
            have hk4 : k + 1 ≠ -1 ∧ k + 1 ≠ 0 ∧ k + 1 ≠ 1 := by omega
            simp [Ne.symm hk2, Ne.symm hk1, Ne.symm hk0, Ne.symm hkp1, Ne.symm hkp2,
              hk3.1, hk3.2.1, hk3.2.2, hk4.1, hk4.2.1, hk4.2.2]

end Papers.arxiv_2508_04708
