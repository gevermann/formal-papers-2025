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

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.TotalMonoidAlgebra.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Algebraic Framework for Discrete Dynamical Systems over Laurent Series: Core Definitions

This module develops, under standard Lean axioms, the algebraic spaces, canonical module
isomorphisms, bilinear scalar pairing, shift action, and behavioral dynamical structures for
multidimensional discrete-time signals indexed by $\mathbb{Z}^r$.

Extending unidirectional causal indexing on $\mathbb{N}^r$ to the bidirectional lattice
$\mathbb{Z}^r$ replaces multivariate polynomials and unilateral formal series by the ring of
multivariate Laurent polynomials
$\mathbf{D}' = F[X_1, X_1^{-1}, \dots, X_r, X_r^{-1}]$ (`LaurentPolyRing F r`) and the module of
formal bilateral Laurent series
$\mathbf{A}' = F[[Y_1, Y_1^{-1}, \dots, Y_r, Y_r^{-1}]]$ (`LaurentSeriesSpace F r`).

## Main declarations

* `Papers.arxiv_2508_04708.IsCausalSeq`, `Papers.arxiv_2508_04708.extendCausalSeq`:
  causal sequences supported on $\mathbb{N}^r \subseteq \mathbb{Z}^r$, zero-extension from
  $\mathbb{N}^r$ to $\mathbb{Z}^r$, and bidirectional grid separation (`causalSeq_set_ne_univ`,
  `fig1b_negQuadrant_not_isCausalSeq`).
* `Papers.arxiv_2508_04708.finSuppSeqSubmodule`, `Papers.arxiv_2508_04708.kroneckerSeq`:
  the submodule $F^{(\mathbb{Z}^r)} \subseteq F^{\mathbb{Z}^r}$ of finitely supported sequences and
  Kronecker basis sequences $\delta_\alpha$.
* `Papers.arxiv_2508_04708.LaurentPolyRing`, `Papers.arxiv_2508_04708.LaurentSeriesSpace`:
  the multivariate Laurent polynomial ring $\mathbf{D}'$ (`AddMonoidAlgebra F (Fin r → ℤ)`) and
  bilateral Laurent series space $\mathbf{A}'$ (`TotalAddMonoidAlgebra F (Fin r → ℤ)`), together
  with monomials `laurentMonomial`, `seriesMonomial`, coordinate units `laurentVarUnit`, the
  multivariate monomial factorization `prod_laurentVarUnit_zpow`, integral domain theorem
  `isDomain_laurentPolyRing`, and univariate equivalence `laurentPolyFinOneRingEquiv`.
* `Papers.arxiv_2508_04708.laurentPolyEquivFinSupp`,
  `Papers.arxiv_2508_04708.laurentPolyEquivFinsupp`,
  `Papers.arxiv_2508_04708.laurentSeriesEquivSeq`:
  canonical $F$-linear isomorphisms $\mathbf{D}' \simeq_F F^{(\mathbb{Z}^r)}$ and
  $\mathbf{A}' \simeq_F F^{\mathbb{Z}^r}$.
* `Papers.arxiv_2508_04708.scalarProduct`:
  the $F$-bilinear scalar product $\langle d(X), W(Y) \rangle = \sum_{\alpha \in \mathbb{Z}^r}
  d_\alpha W_\alpha$ between $\mathbf{D}'$ and $\mathbf{A}'$.
* `Papers.arxiv_2508_04708.shiftOp`, `Papers.arxiv_2508_04708.shiftOpRingHom`,
  `Papers.arxiv_2508_04708.instModuleLaurentPolySeries`:
  the shift operator $(P(X) \circ W(Y))_\beta = \sum_\alpha P_\alpha W_{\alpha + \beta}$ and the
  induced $\mathbf{D}'$-module structure on $\mathbf{A}'$.
* `Papers.arxiv_2508_04708.DiscreteLinearBehavior`, `Papers.arxiv_2508_04708.matrixShiftOp`,
  `Papers.arxiv_2508_04708.autoregressiveBehavior`:
  Willems-type discrete linear dynamical behaviors $\mathcal{B} \subseteq (\mathbf{A}')^l$ and
  autoregressive behaviors $\ker R(X)$ for $R(X) \in (\mathbf{D}')^{k \times l}$.

## Source correspondence

* `ART-LA.tex` (`arXiv:2508.04708v1`):
  - Section 1, Figure 1 and Section 2.2, Example 2.5: unidirectional
    $\mathbb{N}^r$ vs. bidirectional $\mathbb{Z}^r$ indexing (`IsCausalSeq`, `extendCausalSeq`,
    `fig1b_negQuadrant_not_isCausalSeq`).
  - Section 2.1: sequence spaces $F^{\mathbb{Z}^r}$, $F^{(\mathbb{Z}^r)}$, and Kronecker delta
    $\delta_\alpha$ (`finSuppSeqSubmodule`, `kroneckerSeq`).
  - Section 2.2, Definition 2.1 and Examples 2.3–2.4: spaces $\mathbf{D}'$ and $\mathbf{A}'$
    (`LaurentPolyRing`, `LaurentSeriesSpace`, `example23One`, `example23Two`).
  - Section 2.2, Proposition 2.6: linear isomorphisms $\mathbf{D}' \simeq F^{(\mathbb{Z}^r)}$ and
    $\mathbf{A}' \simeq F^{\mathbb{Z}^r}$ (`laurentPolyEquivFinSupp`, `laurentPolyEquivFinsupp`,
    `laurentSeriesEquivSeq`).
  - Section 2.3, Definitions 2.7 and 2.11: general discrete linear dynamical behaviors and
    autoregressive behaviors (`DiscreteLinearBehavior`, `matrixShiftOp`,
    `autoregressiveBehavior`).
  - Section 2.3, Definitions 2.15 and 2.17, Examples 2.16 and 2.18;
    Section 3, Definition 3.2, Example 3.4, and Lemma 3.5(2) module core:
    bilinear pairing and shift action (`scalarProduct`, `example216Poly`, `example34Poly`,
    `shiftOp`, `shiftOpRingHom`, `example218_coeff`).

## Formalization notes

None in this module (see DynamicalBehaviors and DualityAdjoint for Section 2.3 and 3.8 example
notes).
-/

@[expose] public section

namespace Papers.arxiv_2508_04708

/-! ### Unidirectional vs. Bidirectional Indexing and Sequence Spaces -/

/-- A multi-indexed sequence $W : \mathbb{Z}^r \to F$ is causal (supported on the unidirectional
non-negative orthant $\mathbb{N}^r$) if $W_\alpha = 0$ whenever some coordinate $\alpha_i$ is
strictly negative. -/
def IsCausalSeq {F : Type*} [Zero F] {r : ℕ} (W : (Fin r → ℤ) → F) : Prop :=
  ∀ α : Fin r → ℤ, (∃ i : Fin r, α i < 0) → W α = 0

theorem isCausalSeq_def {F : Type*} [Zero F] {r : ℕ} (W : (Fin r → ℤ) → F) :
    IsCausalSeq W = ∀ α : Fin r → ℤ, (∃ i : Fin r, α i < 0) → W α = 0 :=
  rfl

@[simp, grind =]
lemma isCausalSeq_iff_forall_neg {F : Type*} [Zero F] {r : ℕ} {W : (Fin r → ℤ) → F} :
    IsCausalSeq W ↔ ∀ α : Fin r → ℤ, (∃ i : Fin r, α i < 0) → W α = 0 :=
  Iff.rfl

theorem isCausalSeq_zero {F : Type*} [Zero F] {r : ℕ} :
    IsCausalSeq (0 : (Fin r → ℤ) → F) :=
  fun _ _ ↦ rfl

/-- Zero-extension of a unidirectional sequence $u : \mathbb{N}^r \to F$ to a bidirectional
sequence on $\mathbb{Z}^r$ by setting all entries outside $\mathbb{N}^r$ to $0$. -/
def extendCausalSeq {F : Type*} [Zero F] {r : ℕ} (u : (Fin r → ℕ) → F) : (Fin r → ℤ) → F :=
  fun α ↦ if ∀ i : Fin r, 0 ≤ α i then u (fun i ↦ (α i).toNat) else 0

private lemma natCastPi_injective {r : ℕ} :
    Function.Injective (fun (n : Fin r → ℕ) (i : Fin r) ↦ (n i : ℤ)) := by
  intro n₁ n₂ h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

@[simp]
theorem extendCausalSeq_natCast {F : Type*} [Zero F] {r : ℕ}
    (u : (Fin r → ℕ) → F) (n : Fin r → ℕ) :
    extendCausalSeq u (fun i ↦ (n i : ℤ)) = u n := by
  have hnonneg : ∀ i : Fin r, (0 : ℤ) ≤ (n i : ℤ) := fun i ↦ Int.natCast_nonneg (n i)
  simp [extendCausalSeq, hnonneg]

theorem extendCausalSeq_of_neg {F : Type*} [Zero F] {r : ℕ}
    (u : (Fin r → ℕ) → F) {α : Fin r → ℤ} (h : ∃ i : Fin r, α i < 0) :
    extendCausalSeq u α = 0 := by
  rcases h with ⟨i, hi⟩
  have hnot : ¬ ∀ j : Fin r, 0 ≤ α j := fun hall ↦ not_lt_of_ge (hall i) hi
  simp [extendCausalSeq, hnot]

theorem extendCausalSeq_def {F : Type*} [Zero F] {r : ℕ} (u : (Fin r → ℕ) → F) :
    extendCausalSeq u = Function.extend (fun (n : Fin r → ℕ) (i : Fin r) ↦ (n i : ℤ)) u 0 := by
  ext α
  by_cases h : ∀ i : Fin r, 0 ≤ α i
  · let n : Fin r → ℕ := fun i ↦ (α i).toNat
    have hn : (fun i ↦ (n i : ℤ)) = α := by
      ext i
      exact Int.toNat_of_nonneg (h i)
    rw [← hn, extendCausalSeq_natCast, natCastPi_injective.extend_apply]
  · push Not at h
    rw [extendCausalSeq_of_neg u h, Function.extend_apply']
    · rfl
    · rintro ⟨n, rfl⟩
      rcases h with ⟨i, hi⟩
      exact (Int.natCast_nonneg (n i)).not_gt hi

theorem extendCausalSeq_injective {F : Type*} [Zero F] {r : ℕ} :
    Function.Injective (extendCausalSeq (F := F) (r := r)) := by
  intro u₁ u₂ h
  ext n
  have hn := congr_fun h (fun i ↦ (n i : ℤ))
  simpa using hn

theorem isCausalSeq_extendCausalSeq {F : Type*} [Zero F] {r : ℕ} (u : (Fin r → ℕ) → F) :
    IsCausalSeq (extendCausalSeq u) :=
  fun _ hneg ↦ extendCausalSeq_of_neg u hneg

theorem range_extendCausalSeq_eq {F : Type*} [Zero F] {r : ℕ} :
    Set.range (extendCausalSeq (F := F) (r := r)) = {W | IsCausalSeq W} := by
  ext W
  constructor
  · rintro ⟨u, rfl⟩
    exact isCausalSeq_extendCausalSeq u
  · intro hW
    refine ⟨fun n ↦ W (fun i ↦ (n i : ℤ)), ?_⟩
    ext α
    by_cases h : ∀ i : Fin r, 0 ≤ α i
    · let n : Fin r → ℕ := fun i ↦ (α i).toNat
      have hn : (fun i ↦ (n i : ℤ)) = α := by
        ext i
        exact Int.toNat_of_nonneg (h i)
      rw [← hn, extendCausalSeq_natCast]
    · push Not at h
      rw [extendCausalSeq_of_neg _ h, hW α h]

/-- The $F$-submodule $F^{(\mathbb{Z}^r)} \subseteq F^{\mathbb{Z}^r}$ consisting of multi-indexed
sequences $W : \mathbb{Z}^r \to F$ with finite support. -/
def finSuppSeqSubmodule (F : Type*) [Semiring F] (r : ℕ) :
    Submodule F ((Fin r → ℤ) → F) where
  carrier := {W | W.support.Finite}
  zero_mem' := by simp
  add_mem' {W₁ W₂} h₁ h₂ := (h₁.union h₂).subset (Function.support_add W₁ W₂)
  smul_mem' c {W} h := h.subset (Function.support_const_smul_subset c W)

theorem finSuppSeqSubmodule_def (F : Type*) [Semiring F] (r : ℕ) :
    (finSuppSeqSubmodule F r : Set ((Fin r → ℤ) → F)) = {W | W.support.Finite} :=
  rfl

@[simp, grind =]
theorem mem_finSuppSeqSubmodule_iff {F : Type*} [Semiring F] {r : ℕ} (W : (Fin r → ℤ) → F) :
    W ∈ finSuppSeqSubmodule F r ↔ W.support.Finite :=
  Iff.rfl

/-- The Kronecker delta sequence $\delta_\alpha : \mathbb{Z}^r \to F$, taking value $1$ at
$\alpha$ and $0$ at all other lattice points $\beta \neq \alpha$. -/
noncomputable def kroneckerSeq (F : Type*) [Zero F] [One F] {r : ℕ}
    (α : Fin r → ℤ) : (Fin r → ℤ) → F := by
  classical exact Pi.single α 1

theorem kroneckerSeq_def (F : Type*) [Zero F] [One F] {r : ℕ} (α : Fin r → ℤ) :
    kroneckerSeq F α = by classical exact Pi.single α 1 :=
  rfl

theorem kroneckerSeq_apply_ite (F : Type*) [Zero F] [One F] {r : ℕ} (α β : Fin r → ℤ) :
    kroneckerSeq F α β = if α = β then 1 else 0 := by
  classical
  change (Pi.single α (1 : F) : (Fin r → ℤ) → F) β = if α = β then 1 else 0
  simp [Pi.single_apply, eq_comm]

@[simp, grind =]
theorem kroneckerSeq_self (F : Type*) [Zero F] [One F] {r : ℕ} (α : Fin r → ℤ) :
    kroneckerSeq F α α = 1 := by
  rw [kroneckerSeq_apply_ite, ite_eq_left_iff]
  intro h
  exact (h rfl).elim

theorem kroneckerSeq_of_ne (F : Type*) [Zero F] [One F] {r : ℕ} {α β : Fin r → ℤ}
    (h : α ≠ β) : kroneckerSeq F α β = 0 := by
  rw [kroneckerSeq_apply_ite, ite_eq_right_iff]
  intro heq
  exact (h heq).elim

theorem kroneckerSeq_mem_finSuppSeqSubmodule (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    kroneckerSeq F α ∈ finSuppSeqSubmodule F r := by
  rw [mem_finSuppSeqSubmodule_iff]
  refine (Set.finite_singleton α).subset ?_
  intro β hβ
  rw [Function.mem_support] at hβ
  rw [Set.mem_singleton_iff]
  by_contra hne
  exact hβ (kroneckerSeq_of_ne F (Ne.symm hne))

theorem isCausalSeq_kroneckerSeq_iff {F : Type*} [MulZeroOneClass F] [Nontrivial F] {r : ℕ}
    (α : Fin r → ℤ) :
    IsCausalSeq (kroneckerSeq F α) ↔ ∀ i : Fin r, 0 ≤ α i := by
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    have hzero : kroneckerSeq F α α = 0 := h α ⟨i, hlt⟩
    rw [kroneckerSeq_self] at hzero
    exact one_ne_zero hzero
  · intro hall β ⟨i, hi⟩
    apply kroneckerSeq_of_ne
    intro hαβ
    rw [← hαβ] at hi
    exact (hall i).not_gt hi

theorem causalSeq_set_ne_univ {F : Type*} [Zero F] [Nontrivial F] {r : ℕ} (hr : 1 ≤ r) :
    {W : (Fin r → ℤ) → F | IsCausalSeq W} ≠ Set.univ := by
  intro huniv
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  have hmem : (fun _ : Fin r → ℤ ↦ c) ∈ ({W | IsCausalSeq W} : Set ((Fin r → ℤ) → F)) := by
    rw [huniv]
    trivial
  have hc0 : c = 0 := hmem (fun _ ↦ -1) ⟨⟨0, hr⟩, by norm_num⟩
  exact hc hc0

/-- On the two-dimensional bidirectional grid $\mathbb{Z}^2$, the five lattice points with at
least one negative coordinate carry non-causal Kronecker sequences over any nontrivial scalar
semiring. -/
theorem fig1b_negQuadrant_not_isCausalSeq (F : Type*) [MulZeroOneClass F] [Nontrivial F] :
    ¬ IsCausalSeq (kroneckerSeq F ![(-1 : ℤ), 0]) ∧
      ¬ IsCausalSeq (kroneckerSeq F ![0, (-1 : ℤ)]) ∧
      ¬ IsCausalSeq (kroneckerSeq F ![(-1 : ℤ), -1]) ∧
      ¬ IsCausalSeq (kroneckerSeq F ![(1 : ℤ), -1]) ∧
      ¬ IsCausalSeq (kroneckerSeq F ![(-1 : ℤ), 1]) := by
  simp only [isCausalSeq_kroneckerSeq_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  decide

/-- On the two-dimensional grid $\mathbb{Z}^2$, non-negative quadrant points lie in the causal
locus. -/
theorem fig1a_nonnegQuadrant_isCausalSeq (F : Type*) [MulZeroOneClass F] [Nontrivial F] :
    IsCausalSeq (kroneckerSeq F ![(0 : ℤ), 0]) ∧
      IsCausalSeq (kroneckerSeq F ![(1 : ℤ), 0]) ∧
      IsCausalSeq (kroneckerSeq F ![(0 : ℤ), 1]) ∧
      IsCausalSeq (kroneckerSeq F ![(1 : ℤ), 1]) := by
  simp only [isCausalSeq_kroneckerSeq_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  decide

/-- All nine lattice points $\{0, 1, 2\}^2 \subseteq \mathbb{N}^2$ displayed in Figure 1(a) carry
causal Kronecker sequences over any nontrivial scalar semiring. -/
theorem fig1a_grid_isCausalSeq (F : Type*) [MulZeroOneClass F] [Nontrivial F] :
    ∀ i j : Fin 3, IsCausalSeq (kroneckerSeq F ![(i : ℤ), (j : ℤ)]) := by
  intro i j
  rw [isCausalSeq_kroneckerSeq_iff, Fin.forall_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-! ### Multivariate Laurent Polynomials $\mathbf{D}'$ and Laurent Series $\mathbf{A}'$ -/

/-- The ring $\mathbf{D}' = F[X_1, X_1^{-1}, \dots, X_r, X_r^{-1}]$ of $r$-variate Laurent
polynomials over $F$, realized as the additive monoid algebra of $\mathbb{Z}^r$. -/
abbrev LaurentPolyRing (F : Type*) [Semiring F] (r : ℕ) :=
  AddMonoidAlgebra F (Fin r → ℤ)

/-- The space $\mathbf{A}' = F[[Y_1, Y_1^{-1}, \dots, Y_r, Y_r^{-1}]]$ of formal bilateral
$r$-variate Laurent series over $F$, realized as the total additive monoid algebra of
$\mathbb{Z}^r$. -/
abbrev LaurentSeriesSpace (F : Type*) [Semiring F] (r : ℕ) :=
  TotalAddMonoidAlgebra F (Fin r → ℤ)

/-- Additive group structure on $\mathbf{A}'$ under coefficientwise negation and subtraction,
inheriting `TotalAddMonoidAlgebra.instAddCommMonoid` without `nsmul` diamonds. -/
scoped instance instAddCommGroupLaurentSeries {F : Type*} [Ring F] {r : ℕ} :
    AddCommGroup (LaurentSeriesSpace F r) where
  __ := (inferInstance : AddCommMonoid (LaurentSeriesSpace F r))
  neg W := TotalAddMonoidAlgebra.ofCoeff (-W.coeff)
  sub W₁ W₂ := TotalAddMonoidAlgebra.ofCoeff (W₁.coeff - W₂.coeff)
  zsmul n W := n • W
  neg_add_cancel W := by
    ext α
    exact neg_add_cancel (W.coeff α)
  sub_eq_add_neg W₁ W₂ := by
    ext α
    exact sub_eq_add_neg (W₁.coeff α) (W₂.coeff α)
  zsmul_zero' W := by
    ext α
    exact zero_zsmul (W.coeff α)
  zsmul_succ' n W := by
    ext α
    simp [TotalAddMonoidAlgebra.coeff_add, TotalAddMonoidAlgebra.coeff_smul, add_smul]
  zsmul_neg' n W := by
    ext α
    rw [TotalAddMonoidAlgebra.coeff_smul, TotalAddMonoidAlgebra.coeff_ofCoeff,
      TotalAddMonoidAlgebra.coeff_smul, Int.negSucc_eq, neg_zsmul]
    rfl

/-- Pointwise scalar module structure on $\mathbf{A}'$ transferred from coefficients
$\mathbb{Z}^r \to F$, inheriting `TotalAddMonoidAlgebra.distribSMul` without `SMul` diamonds. -/
scoped instance instModuleLaurentSeries {A F : Type*} [Semiring A] [Semiring F]
    [Module A F] {r : ℕ} : Module A (LaurentSeriesSpace F r) where
  __ := (inferInstance : DistribSMul A (LaurentSeriesSpace F r))
  one_smul W := by
    ext α
    exact one_smul A (W.coeff α)
  mul_smul a b W := by
    ext α
    exact mul_smul a b (W.coeff α)
  add_smul a b W := by
    ext α
    exact add_smul a b (W.coeff α)
  zero_smul W := by
    ext α
    exact zero_smul A (W.coeff α)

@[scoped ext]
theorem laurentPolyRing_ext {F : Type*} [Semiring F] {r : ℕ} {d₁ d₂ : LaurentPolyRing F r}
    (h : ∀ α : Fin r → ℤ, d₁.coeff α = d₂.coeff α) : d₁ = d₂ := by
  ext α
  exact h α

@[scoped ext]
theorem laurentSeriesSpace_ext {F : Type*} [Semiring F] {r : ℕ} {W₁ W₂ : LaurentSeriesSpace F r}
    (h : ∀ α : Fin r → ℤ, W₁.coeff α = W₂.coeff α) : W₁ = W₂ := by
  ext α
  exact h α

theorem coeff_ofCoeff_laurentSeries {F : Type*} [Semiring F] {r : ℕ} (f : (Fin r → ℤ) → F) :
    (TotalAddMonoidAlgebra.ofCoeff f : LaurentSeriesSpace F r).coeff = f :=
  rfl

@[scoped simp, scoped grind =]
theorem coeff_neg_laurentSeries {F : Type*} [Ring F] {r : ℕ} (W : LaurentSeriesSpace F r) :
    (-W).coeff = -W.coeff :=
  rfl

@[scoped simp, scoped grind =]
theorem coeff_sub_laurentSeries {F : Type*} [Ring F] {r : ℕ}
    (W₁ W₂ : LaurentSeriesSpace F r) :
    (W₁ - W₂).coeff = W₁.coeff - W₂.coeff :=
  rfl

theorem coeff_zero_laurentSeries_apply {F : Type*} [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    (0 : LaurentSeriesSpace F r).coeff α = 0 :=
  rfl

theorem coeff_add_laurentSeries_apply {F : Type*} [Semiring F] {r : ℕ}
    (W₁ W₂ : LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    (W₁ + W₂).coeff α = W₁.coeff α + W₂.coeff α :=
  rfl

theorem coeff_neg_laurentSeries_apply {F : Type*} [Ring F] {r : ℕ}
    (W : LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    (-W).coeff α = -W.coeff α :=
  rfl

theorem coeff_sub_laurentSeries_apply {F : Type*} [Ring F] {r : ℕ}
    (W₁ W₂ : LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    (W₁ - W₂).coeff α = W₁.coeff α - W₂.coeff α :=
  rfl

theorem coeff_smul_laurentSeries_apply {A F : Type*} [Semiring F] [SMulZeroClass A F] {r : ℕ}
    (a : A) (W : LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    (a • W).coeff α = a • W.coeff α :=
  rfl

/-- Integral domain structure on multivariate Laurent polynomials $\mathbf{D}'$ over an integral
domain $F$. -/
theorem isDomain_laurentPolyRing (F : Type*) [CommRing F] [IsDomain F] (r : ℕ) :
    IsDomain (LaurentPolyRing F r) :=
  inferInstance

/-- A single Laurent polynomial term $c X^\alpha \in \mathbf{D}'$ supported at multi-index
$\alpha \in \mathbb{Z}^r$. -/
noncomputable def laurentTerm (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) (c : F) : LaurentPolyRing F r :=
  AddMonoidAlgebra.single α c

/-- The multivariate Laurent monomial $X^\alpha = X_1^{\alpha_1} \cdots X_r^{\alpha_r} \in
\mathbf{D}'$ for $\alpha \in \mathbb{Z}^r$. -/
noncomputable def laurentMonomial (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) : LaurentPolyRing F r :=
  AddMonoidAlgebra.single α 1

theorem laurentTerm_def (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    laurentTerm F α c = AddMonoidAlgebra.single α c :=
  rfl

theorem laurentMonomial_def (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    laurentMonomial F α = AddMonoidAlgebra.single α 1 :=
  rfl

@[simp, grind =]
theorem laurentTerm_zero (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    laurentTerm F α 0 = 0 :=
  AddMonoidAlgebra.single_zero α

@[simp, grind =]
theorem laurentTerm_one (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    laurentTerm F α 1 = laurentMonomial F α :=
  rfl

theorem laurentTerm_add (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c₁ c₂ : F) :
    laurentTerm F α (c₁ + c₂) = laurentTerm F α c₁ + laurentTerm F α c₂ :=
  AddMonoidAlgebra.single_add α c₁ c₂

theorem laurentTerm_neg (F : Type*) [Ring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    laurentTerm F α (-c) = -laurentTerm F α c :=
  AddMonoidAlgebra.single_neg α c

theorem laurentTerm_sub (F : Type*) [Ring F] {r : ℕ} (α : Fin r → ℤ) (c₁ c₂ : F) :
    laurentTerm F α (c₁ - c₂) = laurentTerm F α c₁ - laurentTerm F α c₂ :=
  AddMonoidAlgebra.single_sub α c₁ c₂

@[simp, grind =]
theorem laurentTerm_mul (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) (c₁ c₂ : F) :
    laurentTerm F α c₁ * laurentTerm F β c₂ = laurentTerm F (α + β) (c₁ * c₂) :=
  AddMonoidAlgebra.single_mul_single α β c₁ c₂

@[simp, grind =]
theorem laurentMonomial_zero (F : Type*) [Semiring F] {r : ℕ} :
    laurentMonomial F (0 : Fin r → ℤ) = 1 :=
  rfl

@[simp, grind =]
theorem laurentMonomial_mul (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) :
    laurentMonomial F α * laurentMonomial F β = laurentMonomial F (α + β) := by
  simp [laurentMonomial]

@[simp, grind =]
theorem smul_laurentMonomial {F : Type*} [Semiring F] {r : ℕ} (c : F) (α : Fin r → ℤ) :
    c • laurentMonomial F α = laurentTerm F α c := by
  simp [laurentMonomial, laurentTerm]

@[simp, grind =]
theorem smul_laurentTerm {F : Type*} [Semiring F] {r : ℕ} (c₁ : F) (α : Fin r → ℤ) (c₂ : F) :
    c₁ • laurentTerm F α c₂ = laurentTerm F α (c₁ * c₂) :=
  AddMonoidAlgebra.smul_single' c₁ α c₂

theorem coeff_laurentTerm (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) (c : F) :
    (laurentTerm F α c).coeff β = if α = β then c else 0 := by
  change Finsupp.single α c β = if α = β then c else 0
  rw [Finsupp.single_apply]

@[simp, grind =]
theorem coeff_laurentTerm_self (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    (laurentTerm F α c).coeff α = c := by
  simp [coeff_laurentTerm]

theorem coeff_laurentTerm_of_ne (F : Type*) [Semiring F] {r : ℕ} {α β : Fin r → ℤ} (c : F)
    (h : α ≠ β) : (laurentTerm F α c).coeff β = 0 := by
  simp [coeff_laurentTerm, h]

theorem coeff_laurentMonomial (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) :
    (laurentMonomial F α).coeff β = if α = β then 1 else 0 :=
  coeff_laurentTerm F α β 1

@[simp, grind =]
theorem coeff_laurentMonomial_self (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    (laurentMonomial F α).coeff α = 1 :=
  coeff_laurentTerm_self F α 1

theorem coeff_laurentMonomial_of_ne (F : Type*) [Semiring F] {r : ℕ} {α β : Fin r → ℤ}
    (h : α ≠ β) : (laurentMonomial F α).coeff β = 0 :=
  coeff_laurentTerm_of_ne F 1 h

theorem coeff_laurentMonomial_eq_kroneckerSeq (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    ⇑(laurentMonomial F α).coeff = kroneckerSeq F α := by
  ext β
  rw [coeff_laurentMonomial, kroneckerSeq_apply_ite]

@[simp]
theorem sum_laurentTerm_eq {F : Type*} [Semiring F] {r : ℕ} (d : LaurentPolyRing F r) :
    d.coeff.sum (fun α c ↦ laurentTerm F α c) = d :=
  AddMonoidAlgebra.sum_coeff_single d

/-- The $i$-th coordinate indeterminate $X_i \in (\mathbf{D}')^\times$ as an invertible unit with
inverse $X_i^{-1}$. -/
noncomputable def laurentVarUnit (F : Type*) [Semiring F] {r : ℕ} (i : Fin r) :
    (LaurentPolyRing F r)ˣ where
  val := laurentMonomial F (Pi.single i 1)
  inv := laurentMonomial F (Pi.single i (-1))
  val_inv := by rw [laurentMonomial_mul, ← Pi.single_add, add_neg_cancel, Pi.single_zero,
    laurentMonomial_zero]
  inv_val := by rw [laurentMonomial_mul, ← Pi.single_add, neg_add_cancel, Pi.single_zero,
    laurentMonomial_zero]

@[simp]
theorem val_laurentVarUnit (F : Type*) [Semiring F] {r : ℕ} (i : Fin r) :
    ((laurentVarUnit F i : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) =
      laurentMonomial F (Pi.single i 1) :=
  rfl

@[simp]
theorem val_inv_laurentVarUnit (F : Type*) [Semiring F] {r : ℕ} (i : Fin r) :
    (((laurentVarUnit F i)⁻¹ : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) =
      laurentMonomial F (Pi.single i (-1)) :=
  rfl

@[simp]
theorem val_laurentVarUnit_zpow (F : Type*) [Semiring F] {r : ℕ} (i : Fin r) (n : ℤ) :
    ((laurentVarUnit F i ^ n : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r) =
      laurentMonomial F (Pi.single i n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_laurentVarUnit, laurentMonomial_mul, ← Pi.single_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, val_inv_laurentVarUnit, laurentMonomial_mul,
      ← Pi.single_add, ← sub_eq_add_neg]

/-- Multi-index factorization $X_1^{\alpha_1} \cdots X_r^{\alpha_r} = X^\alpha$ in $\mathbf{D}'$. -/
theorem prod_laurentVarUnit_zpow (F : Type*) [CommSemiring F] {r : ℕ} (α : Fin r → ℤ) :
    (∏ i : Fin r, ((laurentVarUnit F i ^ α i : (LaurentPolyRing F r)ˣ) : LaurentPolyRing F r)) =
      laurentMonomial F α := by
  simp only [val_laurentVarUnit_zpow, laurentMonomial_def, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, Finset.univ_sum_single]

/-- Canonical ring isomorphism between $1$-variate Laurent polynomials $\mathbf{D}'$ (`Fin 1 → ℤ`)
and Mathlib's univariate `LaurentPolynomial F` (`ℤ`). -/
noncomputable def laurentPolyFinOneRingEquiv (F : Type*) [Semiring F] :
    LaurentPolyRing F 1 ≃+* LaurentPolynomial F :=
  AddMonoidAlgebra.mapDomainRingEquiv F
    { Equiv.funUnique (Fin 1) ℤ with map_add' := fun _ _ ↦ rfl }

@[simp]
theorem laurentPolyFinOneRingEquiv_laurentTerm (F : Type*) [Semiring F]
    (α : Fin 1 → ℤ) (c : F) :
    laurentPolyFinOneRingEquiv F (laurentTerm F α c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (α 0) := by
  rw [laurentPolyFinOneRingEquiv, laurentTerm_def, AddMonoidAlgebra.mapDomainRingEquiv_single]
  exact LaurentPolynomial.single_eq_C_mul_T c (α 0)

@[simp]
theorem laurentPolyFinOneRingEquiv_laurentMonomial (F : Type*) [Semiring F] (α : Fin 1 → ℤ) :
    laurentPolyFinOneRingEquiv F (laurentMonomial F α) = LaurentPolynomial.T (α 0) := by
  rw [laurentPolyFinOneRingEquiv, laurentMonomial_def, AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

@[simp]
theorem laurentPolyFinOneRingEquiv_symm_T (F : Type*) [Semiring F] (n : ℤ) :
    (laurentPolyFinOneRingEquiv F).symm (LaurentPolynomial.T n) = laurentMonomial F ![n] := by
  rw [laurentPolyFinOneRingEquiv, AddMonoidAlgebra.symm_mapDomainRingEquiv, LaurentPolynomial.T,
    AddMonoidAlgebra.mapDomainRingEquiv_single, laurentMonomial_def]
  congr 1
  ext i
  rw [Fin.eq_zero i]
  rfl

@[simp]
theorem coeff_laurentPolyFinOneRingEquiv (F : Type*) [Semiring F]
    (d : LaurentPolyRing F 1) (n : ℤ) :
    (laurentPolyFinOneRingEquiv F d).coeff n = d.coeff ![n] := by
  simp only [laurentPolyFinOneRingEquiv, AddMonoidAlgebra.coeff_mapDomainRingEquiv,
    Finsupp.equivMapDomain_apply]
  congr 1
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- A single formal Laurent series term $c Y^\alpha \in \mathbf{A}'$ supported at multi-index
$\alpha \in \mathbb{Z}^r$. -/
noncomputable def seriesTerm (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) (c : F) : LaurentSeriesSpace F r := by
  classical exact TotalAddMonoidAlgebra.single α c

/-- The formal Laurent series monomial $Y^\alpha = Y_1^{\alpha_1} \cdots Y_r^{\alpha_r} \in
\mathbf{A}'$ for $\alpha \in \mathbb{Z}^r$. -/
noncomputable def seriesMonomial (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) : LaurentSeriesSpace F r := by
  classical exact TotalAddMonoidAlgebra.single α 1

theorem seriesTerm_def (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    seriesTerm F α c = by classical exact TotalAddMonoidAlgebra.single α c :=
  rfl

theorem seriesMonomial_def (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    seriesMonomial F α = by classical exact TotalAddMonoidAlgebra.single α 1 :=
  rfl

@[simp, grind =]
theorem seriesTerm_zero (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    seriesTerm F α 0 = 0 := by
  classical exact TotalAddMonoidAlgebra.single_zero α

@[simp, grind =]
theorem seriesTerm_one (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    seriesTerm F α 1 = seriesMonomial F α :=
  rfl

theorem seriesTerm_add (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c₁ c₂ : F) :
    seriesTerm F α (c₁ + c₂) = seriesTerm F α c₁ + seriesTerm F α c₂ := by
  classical exact TotalAddMonoidAlgebra.single_add α c₁ c₂

theorem seriesTerm_neg (F : Type*) [Ring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    seriesTerm F α (-c) = -seriesTerm F α c := by
  classical
  ext β
  simp only [seriesTerm, TotalAddMonoidAlgebra.coeff_single, coeff_neg_laurentSeries,
    Pi.neg_apply, Pi.single_apply]
  split_ifs <;> simp

theorem seriesTerm_sub (F : Type*) [Ring F] {r : ℕ} (α : Fin r → ℤ) (c₁ c₂ : F) :
    seriesTerm F α (c₁ - c₂) = seriesTerm F α c₁ - seriesTerm F α c₂ := by
  rw [sub_eq_add_neg, seriesTerm_add, seriesTerm_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem smul_seriesMonomial {F : Type*} [Semiring F] {r : ℕ} (c : F) (α : Fin r → ℤ) :
    c • seriesMonomial F α = seriesTerm F α c := by
  classical simp [seriesMonomial, seriesTerm]

@[simp, grind =]
theorem smul_seriesTerm {F : Type*} [Semiring F] {r : ℕ} (c₁ : F) (α : Fin r → ℤ) (c₂ : F) :
    c₁ • seriesTerm F α c₂ = seriesTerm F α (c₁ * c₂) := by
  classical exact TotalAddMonoidAlgebra.smul_single' c₁ α c₂

theorem coeff_seriesTerm (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) (c : F) :
    (seriesTerm F α c).coeff β = if α = β then c else 0 := by
  classical
  change (TotalAddMonoidAlgebra.single α c).coeff β = if α = β then c else 0
  rw [TotalAddMonoidAlgebra.coeff_single_apply]

@[simp, grind =]
theorem coeff_seriesTerm_self (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) (c : F) :
    (seriesTerm F α c).coeff α = c := by
  simp [coeff_seriesTerm]

theorem coeff_seriesTerm_of_ne (F : Type*) [Semiring F] {r : ℕ} {α β : Fin r → ℤ} (c : F)
    (h : α ≠ β) : (seriesTerm F α c).coeff β = 0 := by
  simp [coeff_seriesTerm, h]

theorem coeff_seriesMonomial (F : Type*) [Semiring F] {r : ℕ} (α β : Fin r → ℤ) :
    (seriesMonomial F α).coeff β = if α = β then 1 else 0 :=
  coeff_seriesTerm F α β 1

@[simp, grind =]
theorem coeff_seriesMonomial_self (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    (seriesMonomial F α).coeff α = 1 :=
  coeff_seriesTerm_self F α 1

theorem coeff_seriesMonomial_of_ne (F : Type*) [Semiring F] {r : ℕ} {α β : Fin r → ℤ}
    (h : α ≠ β) : (seriesMonomial F α).coeff β = 0 :=
  coeff_seriesTerm_of_ne F 1 h

theorem coeff_seriesMonomial_eq_kroneckerSeq (F : Type*) [Semiring F] {r : ℕ} (α : Fin r → ℤ) :
    (seriesMonomial F α).coeff = kroneckerSeq F α := by
  ext β
  rw [coeff_seriesMonomial, kroneckerSeq_apply_ite]

/-! ### Explicit Laurent Polynomial Examples -/

/-- Univariate Laurent polynomial $d(X) = 5 X^{-1} - 3 X^2 \in \mathbf{D}'$ ($r = 1$). -/
noncomputable def example23One (F : Type*) [Ring F] : LaurentPolyRing F 1 :=
  (5 : F) • laurentMonomial F ![-1] - (3 : F) • laurentMonomial F ![2]

@[simp]
theorem coeff_example23One_neg_one (F : Type*) [Ring F] :
    (example23One F).coeff ![-1] = 5 := by
  have hne : (![2] : Fin 1 → ℤ) ≠ ![-1] := by decide
  simp [example23One, coeff_laurentTerm_of_ne F _ hne]

@[simp]
theorem coeff_example23One_two (F : Type*) [Ring F] :
    (example23One F).coeff ![2] = -3 := by
  have hne : (![-1] : Fin 1 → ℤ) ≠ ![2] := by decide
  simp [example23One, coeff_laurentTerm_of_ne F _ hne]

theorem coeff_example23One_of_ne (F : Type*) [Ring F] {α : Fin 1 → ℤ}
    (h₁ : α ≠ ![-1]) (h₂ : α ≠ ![2]) :
    (example23One F).coeff α = 0 := by
  simp [example23One, coeff_laurentTerm_of_ne F _ h₁.symm, coeff_laurentTerm_of_ne F _ h₂.symm]

/-- Bivariate Laurent polynomial $d(X_1, X_2) = X_1^{-1} X_2 + 3 X_1^2 X_2^{-2} \in \mathbf{D}'$
($r = 2$). -/
noncomputable def example23Two (F : Type*) [Semiring F] : LaurentPolyRing F 2 :=
  laurentMonomial F ![-1, 1] + (3 : F) • laurentMonomial F ![2, -2]

theorem example23Two_eq_varUnits (F : Type*) [CommSemiring F] :
    example23Two F =
      ((laurentVarUnit F 0 ^ (-1 : ℤ) : (LaurentPolyRing F 2)ˣ) : LaurentPolyRing F 2) *
          ((laurentVarUnit F 1 ^ (1 : ℤ) : (LaurentPolyRing F 2)ˣ) : LaurentPolyRing F 2) +
        (3 : F) •
          (((laurentVarUnit F 0 ^ (2 : ℤ) : (LaurentPolyRing F 2)ˣ) : LaurentPolyRing F 2) *
            ((laurentVarUnit F 1 ^ (-2 : ℤ) : (LaurentPolyRing F 2)ˣ) : LaurentPolyRing F 2)) := by
  rw [example23Two, ← prod_laurentVarUnit_zpow F ![-1, 1], ← prod_laurentVarUnit_zpow F ![2, -2],
    Fin.prod_univ_two, Fin.prod_univ_two]
  rfl

@[simp]
theorem coeff_example23Two_first (F : Type*) [Semiring F] :
    (example23Two F).coeff ![-1, 1] = 1 := by
  have hne : (![2, -2] : Fin 2 → ℤ) ≠ ![-1, 1] := by decide
  simp [example23Two, coeff_laurentTerm_of_ne F _ hne]

@[simp]
theorem coeff_example23Two_second (F : Type*) [Semiring F] :
    (example23Two F).coeff ![2, -2] = 3 := by
  have hne : (![-1, 1] : Fin 2 → ℤ) ≠ ![2, -2] := by decide
  simp [example23Two, coeff_laurentMonomial_of_ne F hne]

theorem coeff_example23Two_of_ne (F : Type*) [Semiring F] {α : Fin 2 → ℤ}
    (h₁ : α ≠ ![-1, 1]) (h₂ : α ≠ ![2, -2]) :
    (example23Two F).coeff α = 0 := by
  simp [example23Two, coeff_laurentMonomial_of_ne F h₁.symm, coeff_laurentTerm_of_ne F _ h₂.symm]

theorem support_example23Two (F : Type*) [Semiring F] [CharZero F] :
    (example23Two F).coeff.support = {![-1, 1], ![2, -2]} := by
  ext α
  rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases h₁ : α = ![-1, 1]
  · subst h₁
    simp
  · by_cases h₂ : α = ![2, -2]
    · subst h₂
      have h3 : (3 : F) ≠ 0 := by exact_mod_cast (by decide : (3 : ℕ) ≠ 0)
      simp [h₁, h3]
    · simp [h₁, h₂, coeff_example23Two_of_ne F h₁ h₂]

/-! ### Canonical Module Isomorphisms -/

/-- Canonical $F$-linear isomorphism $\mathbf{D}' \simeq_F (\mathbb{Z}^r \to_0 F)$ identifying each
Laurent polynomial with its finitely supported coefficient function. -/
noncomputable def laurentPolyEquivFinsupp (F : Type*) [Semiring F] (r : ℕ) :
    LaurentPolyRing F r ≃ₗ[F] ((Fin r → ℤ) →₀ F) where
  toFun := AddMonoidAlgebra.coeff
  invFun := AddMonoidAlgebra.ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem laurentPolyEquivFinsupp_def (F : Type*) [Semiring F] (r : ℕ) :
    ⇑(laurentPolyEquivFinsupp F r) = AddMonoidAlgebra.coeff :=
  rfl

@[simp, grind =]
theorem laurentPolyEquivFinsupp_apply {F : Type*} [Semiring F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    laurentPolyEquivFinsupp F r d = d.coeff :=
  rfl

@[simp, grind =]
theorem laurentPolyEquivFinsupp_symm_apply {F : Type*} [Semiring F] {r : ℕ}
    (f : (Fin r → ℤ) →₀ F) :
    (laurentPolyEquivFinsupp F r).symm f = AddMonoidAlgebra.ofCoeff f :=
  rfl

theorem laurentPolyEquivFinsupp_laurentMonomial (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) :
    laurentPolyEquivFinsupp F r (laurentMonomial F α) = Finsupp.single α 1 :=
  rfl

theorem laurentPolyEquivFinsupp_symm_single (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) (c : F) :
    (laurentPolyEquivFinsupp F r).symm (Finsupp.single α c) = laurentTerm F α c :=
  rfl

/-- Canonical $F$-linear isomorphism $\mathbf{D}' \simeq_F F^{(\mathbb{Z}^r)}$ sending each
monomial $X^\alpha$ to the Kronecker sequence $\delta_\alpha$. -/
noncomputable def laurentPolyEquivFinSupp (F : Type*) [Semiring F] (r : ℕ) :
    LaurentPolyRing F r ≃ₗ[F] finSuppSeqSubmodule F r where
  toFun d := ⟨⇑d.coeff, d.coeff.support.finite_toSet.subset fun _ h ↦ Finsupp.mem_support_iff.mpr h⟩
  invFun W := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite W.1 W.2)
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem laurentPolyEquivFinSupp_def (F : Type*) [Semiring F] (r : ℕ)
    (d : LaurentPolyRing F r) :
    (laurentPolyEquivFinSupp F r d : (Fin r → ℤ) → F) = ⇑d.coeff :=
  rfl

@[simp, grind =]
theorem coe_laurentPolyEquivFinSupp_apply {F : Type*} [Semiring F] {r : ℕ}
    (d : LaurentPolyRing F r) :
    ((laurentPolyEquivFinSupp F r d : finSuppSeqSubmodule F r) : (Fin r → ℤ) → F) = ⇑d.coeff :=
  rfl

@[simp, grind =]
theorem coeff_laurentPolyEquivFinSupp_symm_apply {F : Type*} [Semiring F] {r : ℕ}
    (W : finSuppSeqSubmodule F r) (α : Fin r → ℤ) :
    ((laurentPolyEquivFinSupp F r).symm W).coeff α = (W : (Fin r → ℤ) → F) α :=
  rfl

@[simp]
theorem laurentPolyEquivFinSupp_laurentMonomial (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) :
    laurentPolyEquivFinSupp F r (laurentMonomial F α) =
      ⟨kroneckerSeq F α, kroneckerSeq_mem_finSuppSeqSubmodule F α⟩ := by
  ext β
  change (laurentMonomial F α).coeff β = kroneckerSeq F α β
  rw [coeff_laurentMonomial, kroneckerSeq_apply_ite]

@[simp]
theorem laurentPolyEquivFinSupp_symm_kroneckerSeq (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) :
    (laurentPolyEquivFinSupp F r).symm
        ⟨kroneckerSeq F α, kroneckerSeq_mem_finSuppSeqSubmodule F α⟩ =
      laurentMonomial F α := by
  rw [← laurentPolyEquivFinSupp_laurentMonomial F α, LinearEquiv.symm_apply_apply]

/-- Uniqueness of the $F$-linear isomorphism $\mathbf{D}' \simeq_F F^{(\mathbb{Z}^r)}$ mapping
each monomial $X^\alpha$ to $\delta_\alpha$. -/
theorem laurentPolyEquivFinSupp_unique {F : Type*} [Semiring F] {r : ℕ}
    (φ : LaurentPolyRing F r →ₗ[F] finSuppSeqSubmodule F r)
    (hφ : ∀ α : Fin r → ℤ,
      φ (laurentMonomial F α) = ⟨kroneckerSeq F α, kroneckerSeq_mem_finSuppSeqSubmodule F α⟩) :
    φ = (laurentPolyEquivFinSupp F r).toLinearMap := by
  refine LinearMap.ext fun d ↦ ?_
  conv_lhs => rw [← sum_laurentTerm_eq d]
  conv_rhs => rw [← sum_laurentTerm_eq d]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← smul_laurentMonomial, map_smul, map_smul, LinearEquiv.coe_coe,
    laurentPolyEquivFinSupp_laurentMonomial, hφ α]

/-- Canonical $F$-linear isomorphism $\mathbf{A}' \simeq_F F^{\mathbb{Z}^r}$ identifying each
formal Laurent series $W(Y) = \sum_{\alpha \in \mathbb{Z}^r} W_\alpha Y^\alpha$ with its full
multi-indexed coefficient sequence $(W_\alpha)_{\alpha \in \mathbb{Z}^r}$. -/
noncomputable def laurentSeriesEquivSeq (F : Type*) [Semiring F] (r : ℕ) :
    LaurentSeriesSpace F r ≃ₗ[F] ((Fin r → ℤ) → F) where
  toFun := TotalAddMonoidAlgebra.coeff
  invFun := TotalAddMonoidAlgebra.ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem laurentSeriesEquivSeq_def (F : Type*) [Semiring F] (r : ℕ) :
    ⇑(laurentSeriesEquivSeq F r) = TotalAddMonoidAlgebra.coeff :=
  rfl

@[simp, grind =]
theorem laurentSeriesEquivSeq_apply {F : Type*} [Semiring F] {r : ℕ}
    (W : LaurentSeriesSpace F r) :
    laurentSeriesEquivSeq F r W = W.coeff :=
  rfl

@[simp, grind =]
theorem laurentSeriesEquivSeq_symm_apply {F : Type*} [Semiring F] {r : ℕ}
    (f : (Fin r → ℤ) → F) :
    (laurentSeriesEquivSeq F r).symm f = TotalAddMonoidAlgebra.ofCoeff f :=
  rfl

theorem laurentSeriesEquivSeq_seriesMonomial (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) :
    laurentSeriesEquivSeq F r (seriesMonomial F α) = kroneckerSeq F α :=
  coeff_seriesMonomial_eq_kroneckerSeq F α

theorem laurentSeriesEquivSeq_symm_kroneckerSeq (F : Type*) [Semiring F] {r : ℕ}
    (α : Fin r → ℤ) :
    (laurentSeriesEquivSeq F r).symm (kroneckerSeq F α) = seriesMonomial F α := by
  rw [← laurentSeriesEquivSeq_seriesMonomial F α, LinearEquiv.symm_apply_apply]

/-! ### Bilinear Pairing / Scalar Product between $\mathbf{D}'$ and $\mathbf{A}'$ -/

/-- The canonical $F$-bilinear scalar product $\langle \cdot, \cdot \rangle : \mathbf{D}' \times
\mathbf{A}' \to F$ given by $\langle d(X), W(Y) \rangle = \sum_{\alpha \in \mathbb{Z}^r}
d_\alpha W_\alpha$, well-defined because $d$ has finite support. -/
noncomputable def scalarProduct (F : Type*) [CommSemiring F] (r : ℕ) :
    LaurentPolyRing F r →ₗ[F] LaurentSeriesSpace F r →ₗ[F] F where
  toFun d :=
    { toFun := fun W ↦ d.coeff.sum fun α c ↦ c * W.coeff α
      map_add' := fun W₁ W₂ ↦ by
        simp only [TotalAddMonoidAlgebra.coeff_add, Pi.add_apply, mul_add]
        exact Finset.sum_add_distrib
      map_smul' := fun a W ↦ by
        simp only [TotalAddMonoidAlgebra.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        ring }
  map_add' d₁ d₂ := by
    ext W
    simp only [AddMonoidAlgebra.coeff_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' a d := by
    ext W
    simp only [AddMonoidAlgebra.coeff_smul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact mul_assoc a (d.coeff α) (W.coeff α)

theorem scalarProduct_def (F : Type*) [CommSemiring F] (r : ℕ)
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    scalarProduct F r d W = d.coeff.sum fun α c ↦ c * W.coeff α :=
  rfl

theorem scalarProduct_apply {F : Type*} [CommSemiring F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    scalarProduct F r d W = d.coeff.sum fun α c ↦ c * W.coeff α :=
  rfl

@[simp, grind =]
theorem scalarProduct_laurentTerm_left {F : Type*} [CommSemiring F] {r : ℕ}
    (α : Fin r → ℤ) (c : F) (W : LaurentSeriesSpace F r) :
    scalarProduct F r (laurentTerm F α c) W = c * W.coeff α := by
  rw [scalarProduct_apply, laurentTerm_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =]
theorem scalarProduct_laurentMonomial_left {F : Type*} [CommSemiring F] {r : ℕ}
    (α : Fin r → ℤ) (W : LaurentSeriesSpace F r) :
    scalarProduct F r (laurentMonomial F α) W = W.coeff α := by
  rw [← laurentTerm_one, scalarProduct_laurentTerm_left, one_mul]

@[simp, grind =]
theorem scalarProduct_seriesTerm_right {F : Type*} [CommSemiring F] {r : ℕ}
    (d : LaurentPolyRing F r) (α : Fin r → ℤ) (c : F) :
    scalarProduct F r d (seriesTerm F α c) = d.coeff α * c := by
  classical
  rw [scalarProduct_apply, Finsupp.sum]
  by_cases hmem : α ∈ d.coeff.support
  · rw [Finset.sum_eq_single α]
    · rw [coeff_seriesTerm_self]
    · intro β _ hβα
      rw [coeff_seriesTerm_of_ne F c hβα.symm, mul_zero]
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hβα : α ≠ β := fun hEq ↦ hmem (hEq ▸ hβ)
    rw [coeff_seriesTerm_of_ne F c hβα, mul_zero]

@[simp, grind =]
theorem scalarProduct_seriesMonomial_right {F : Type*} [CommSemiring F] {r : ℕ}
    (d : LaurentPolyRing F r) (α : Fin r → ℤ) :
    scalarProduct F r d (seriesMonomial F α) = d.coeff α := by
  rw [← seriesTerm_one, scalarProduct_seriesTerm_right, mul_one]

@[simp, grind =]
theorem scalarProduct_one_left {F : Type*} [CommSemiring F] {r : ℕ}
    (W : LaurentSeriesSpace F r) :
    scalarProduct F r 1 W = W.coeff 0 := by
  rw [← laurentMonomial_zero, scalarProduct_laurentMonomial_left]

/-- Univariate Laurent polynomial $d(X) = X^{-1} + 2 X^2 \in \mathbf{D}'$ for the scalar pairing
illustration. -/
noncomputable def example216Poly (F : Type*) [Semiring F] : LaurentPolyRing F 1 :=
  laurentMonomial F ![-1] + (2 : F) • laurentMonomial F ![2]

/-- Univariate Laurent series $W(Y) = 3 Y^{-1} + 4 Y^2 \in \mathbf{A}'$ with $W_{-1} = 3$,
$W_2 = 4$, and $W_k = 0$ otherwise. -/
noncomputable def example216Series (F : Type*) [Semiring F] : LaurentSeriesSpace F 1 :=
  (3 : F) • seriesMonomial F ![-1] + (4 : F) • seriesMonomial F ![2]

theorem scalarProduct_example216Poly_of_coeff {F : Type*} [CommSemiring F]
    {W : LaurentSeriesSpace F 1} (h₁ : W.coeff ![-1] = 3) (h₂ : W.coeff ![2] = 4) :
    scalarProduct F 1 (example216Poly F) W = 11 := by
  rw [example216Poly, map_add, LinearMap.add_apply, smul_laurentMonomial,
    scalarProduct_laurentMonomial_left, scalarProduct_laurentTerm_left, h₁, h₂]
  norm_num

@[simp]
theorem scalarProduct_example216 (F : Type*) [CommSemiring F] :
    scalarProduct F 1 (example216Poly F) (example216Series F) = 11 := by
  have hne : (![-1] : Fin 1 → ℤ) ≠ ![2] := by decide
  refine scalarProduct_example216Poly_of_coeff ?_ ?_
  · simp [example216Series, coeff_seriesTerm_of_ne F _ hne.symm]
  · simp [example216Series, coeff_seriesTerm_of_ne F _ hne]

/-- Symmetric univariate Laurent polynomial $d(X) = X^{-1} + X \in \mathbf{D}'$. -/
noncomputable def example34Poly (F : Type*) [Semiring F] : LaurentPolyRing F 1 :=
  laurentMonomial F ![-1] + laurentMonomial F ![1]

/-- Univariate Laurent series $W(Y) = Y^{-1} + 2 Y \in \mathbf{A}'$. -/
noncomputable def example34Series (F : Type*) [Semiring F] : LaurentSeriesSpace F 1 :=
  seriesMonomial F ![-1] + (2 : F) • seriesMonomial F ![1]

@[simp]
theorem scalarProduct_example34 (F : Type*) [CommSemiring F] :
    scalarProduct F 1 (example34Poly F) (example34Series F) = 3 := by
  have hne : (![-1] : Fin 1 → ℤ) ≠ ![1] := by decide
  simp [example34Poly, example34Series, coeff_seriesMonomial_of_ne F hne,
    coeff_seriesTerm_of_ne F _ hne.symm]
  norm_num

/-! ### Shift Operator and $\mathbf{D}'$-Module Structure on $\mathbf{A}'$ -/

/-- The shift operator $d(X) \circ - : \mathbf{A}' \to_F \mathbf{A}'$ associated to a Laurent
polynomial $d(X) = \sum_\alpha d_\alpha X^\alpha \in \mathbf{D}'$, acting on coefficients by
$(d(X) \circ W(Y))_\beta = \sum_{\alpha \in \mathbb{Z}^r} d_\alpha W_{\alpha + \beta}$. -/
noncomputable def shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) : LaurentSeriesSpace F r →ₗ[F] LaurentSeriesSpace F r where
  toFun W := TotalAddMonoidAlgebra.ofCoeff fun β ↦ d.coeff.sum fun α c ↦ c * W.coeff (α + β)
  map_add' W₁ W₂ := by
    ext β
    simp only [TotalAddMonoidAlgebra.coeff_add, Pi.add_apply, mul_add]
    exact Finset.sum_add_distrib
  map_smul' a W := by
    ext β
    simp only [TotalAddMonoidAlgebra.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring

@[grind =]
theorem coeff_shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) (β : Fin r → ℤ) :
    (shiftOp d W).coeff β = d.coeff.sum fun α c ↦ c * W.coeff (α + β) :=
  rfl

@[simp]
theorem shiftOp_zero {F : Type*} [CommRing F] {r : ℕ} :
    shiftOp (0 : LaurentPolyRing F r) = 0 := by
  ext W β
  simp [coeff_shiftOp]

@[simp]
theorem shiftOp_one {F : Type*} [CommRing F] {r : ℕ} :
    shiftOp (1 : LaurentPolyRing F r) = LinearMap.id := by
  ext W β
  simp [coeff_shiftOp, AddMonoidAlgebra.one_def]

theorem shiftOp_add {F : Type*} [CommRing F] {r : ℕ} (c d : LaurentPolyRing F r) :
    shiftOp (c + d) = shiftOp c + shiftOp d := by
  ext W β
  simp only [coeff_shiftOp, AddMonoidAlgebra.coeff_add, LinearMap.add_apply,
    TotalAddMonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem shiftOp_neg {F : Type*} [CommRing F] {r : ℕ} (d : LaurentPolyRing F r) :
    shiftOp (-d) = -shiftOp d := by
  rw [← add_eq_zero_iff_eq_neg, ← shiftOp_add, neg_add_cancel, shiftOp_zero]

theorem shiftOp_sub {F : Type*} [CommRing F] {r : ℕ} (c d : LaurentPolyRing F r) :
    shiftOp (c - d) = shiftOp c - shiftOp d := by
  rw [sub_eq_add_neg, shiftOp_add, shiftOp_neg, ← sub_eq_add_neg]

theorem shiftOp_sum {F : Type*} [CommRing F] {r : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → LaurentPolyRing F r) :
    shiftOp (∑ i ∈ s, f i) = ∑ i ∈ s, shiftOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, shiftOp_add, ih, Finset.sum_insert hi]

@[simp, grind =]
theorem coeff_shiftOp_laurentTerm {F : Type*} [CommRing F] {r : ℕ}
    (α : Fin r → ℤ) (c : F) (W : LaurentSeriesSpace F r) (β : Fin r → ℤ) :
    (shiftOp (laurentTerm F α c) W).coeff β = c * W.coeff (α + β) := by
  rw [coeff_shiftOp, laurentTerm_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =]
theorem coeff_shiftOp_laurentMonomial {F : Type*} [CommRing F] {r : ℕ}
    (α : Fin r → ℤ) (W : LaurentSeriesSpace F r) (β : Fin r → ℤ) :
    (shiftOp (laurentMonomial F α) W).coeff β = W.coeff (α + β) := by
  rw [← laurentTerm_one, coeff_shiftOp_laurentTerm, one_mul]

theorem shiftOp_mul {F : Type*} [CommRing F] {r : ℕ} (c d : LaurentPolyRing F r) :
    shiftOp (c * d) = (shiftOp c).comp (shiftOp d) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    rw [add_mul, shiftOp_add, shiftOp_add, ih₁, ih₂, LinearMap.add_comp]
  | single α₁ r₁ =>
    induction d using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add d₁ d₂ ih₁ ih₂ =>
      rw [mul_add, shiftOp_add, shiftOp_add, ih₁, ih₂, LinearMap.comp_add]
    | single α₂ r₂ =>
      ext W β
      rw [AddMonoidAlgebra.single_mul_single, ← laurentTerm_def, ← laurentTerm_def,
        ← laurentTerm_def, LinearMap.comp_apply, coeff_shiftOp_laurentTerm,
        coeff_shiftOp_laurentTerm, coeff_shiftOp_laurentTerm, mul_assoc, add_comm α₁ α₂,
        add_assoc]

/-- Bundled ring homomorphism $\mathbf{D}' \to \mathrm{End}_F(\mathbf{A}')$ sending $d(X)$ to the
shift endomorphism $d(X) \circ -$. -/
noncomputable def shiftOpRingHom (F : Type*) [CommRing F] (r : ℕ) :
    LaurentPolyRing F r →+* Module.End F (LaurentSeriesSpace F r) where
  toFun := shiftOp
  map_one' := shiftOp_one
  map_mul' := shiftOp_mul
  map_zero' := shiftOp_zero
  map_add' := shiftOp_add

@[simp]
theorem shiftOpRingHom_apply {F : Type*} [CommRing F] {r : ℕ} (d : LaurentPolyRing F r) :
    shiftOpRingHom F r d = shiftOp d :=
  rfl

/-- Canonical $\mathbf{D}'$-module structure on $\mathbf{A}'$ induced by the shift operator
$d \cdot W = d(X) \circ W(Y)$. -/
noncomputable scoped instance instModuleLaurentPolySeries {F : Type*} [CommRing F] {r : ℕ} :
    Module (LaurentPolyRing F r) (LaurentSeriesSpace F r) :=
  Module.compHom (LaurentSeriesSpace F r) (shiftOpRingHom F r)

theorem smul_laurentPoly_eq_shiftOp {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    d • W = shiftOp d W :=
  rfl

@[grind =]
theorem shiftOp_algebraMap {F : Type*} [CommRing F] {r : ℕ}
    (c : F) (W : LaurentSeriesSpace F r) :
    shiftOp (algebraMap F (LaurentPolyRing F r) c) W = c • W := by
  ext β
  change (shiftOp (laurentTerm F 0 c) W).coeff β = c * W.coeff β
  rw [coeff_shiftOp_laurentTerm, zero_add]

/-- Scalar-tower compatibility between the base ring $F$, the Laurent polynomial ring $\mathbf{D}'$,
and the Laurent series module $\mathbf{A}'$. -/
scoped instance instIsScalarTowerLaurentPolySeries {F : Type*} [CommRing F] {r : ℕ} :
    IsScalarTower F (LaurentPolyRing F r) (LaurentSeriesSpace F r) :=
  IsScalarTower.of_algebraMap_smul fun c W ↦ shiftOp_algebraMap c W

@[simp, grind =]
theorem shiftOp_laurentTerm_seriesTerm {F : Type*} [CommRing F] {r : ℕ}
    (α γ : Fin r → ℤ) (c₁ c₂ : F) :
    shiftOp (laurentTerm F α c₁) (seriesTerm F γ c₂) = seriesTerm F (γ - α) (c₁ * c₂) := by
  ext β
  rw [coeff_shiftOp_laurentTerm, coeff_seriesTerm, coeff_seriesTerm]
  have heq : (γ = α + β) ↔ (γ - α = β) := by
    rw [sub_eq_iff_eq_add, add_comm]
  simp only [heq]
  split_ifs <;> simp

@[simp, grind =]
theorem shiftOp_laurentMonomial_seriesMonomial {F : Type*} [CommRing F] {r : ℕ}
    (α γ : Fin r → ℤ) :
    shiftOp (laurentMonomial F α) (seriesMonomial F γ) = seriesMonomial F (γ - α) := by
  rw [← laurentTerm_one, ← seriesTerm_one, shiftOp_laurentTerm_seriesTerm, one_mul, seriesTerm_one]

theorem coeff_shiftOp_zero_eq_scalarProduct {F : Type*} [CommRing F] {r : ℕ}
    (d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    (shiftOp d W).coeff 0 = scalarProduct F r d W := by
  simp [coeff_shiftOp, scalarProduct_apply]

theorem scalarProduct_shiftOp_right {F : Type*} [CommRing F] {r : ℕ}
    (c d : LaurentPolyRing F r) (W : LaurentSeriesSpace F r) :
    scalarProduct F r c (shiftOp d W) = scalarProduct F r (c * d) W := by
  rw [← coeff_shiftOp_zero_eq_scalarProduct, ← coeff_shiftOp_zero_eq_scalarProduct, shiftOp_mul,
    LinearMap.comp_apply]

/-- Univariate forward shift $(X^1 \circ W(Y))_k = W_{k + 1}$ ($r = 1$). -/
theorem example218_coeff {F : Type*} [CommRing F] (W : LaurentSeriesSpace F 1) (k : ℤ) :
    (shiftOp (laurentMonomial F ![1]) W).coeff ![k] = W.coeff ![k + 1] := by
  rw [coeff_shiftOp_laurentMonomial]
  congr 1
  ext i
  rw [Fin.eq_zero i]
  simp [add_comm]

/-! ### Discrete Linear Dynamical Behaviors and Autoregressive Behaviors -/

/-- Evaluation of an $l$-component Laurent-series trajectory $W \in (\mathbf{A}')^l$ at lattice
time $\alpha \in \mathbb{Z}^r$, producing a signal vector in $F^l$. -/
def evalTrajectory {F : Type*} [Semiring F] {r l : ℕ}
    (W : Fin l → LaurentSeriesSpace F r) (α : Fin r → ℤ) : Fin l → F :=
  fun j ↦ (W j).coeff α

theorem evalTrajectory_def {F : Type*} [Semiring F] {r l : ℕ}
    (W : Fin l → LaurentSeriesSpace F r) (α : Fin r → ℤ) :
    evalTrajectory W α = fun j ↦ (W j).coeff α :=
  rfl

@[simp, grind =]
theorem evalTrajectory_apply {F : Type*} [Semiring F] {r l : ℕ}
    (W : Fin l → LaurentSeriesSpace F r) (α : Fin r → ℤ) (j : Fin l) :
    evalTrajectory W α j = (W j).coeff α :=
  rfl

/-- A discrete linear dynamical behavior over time lattice $\mathbb{Z}^r$ with signal space $F^l$,
consisting of a $\mathbf{D}'$-submodule $\mathcal{B} \subseteq (\mathbf{A}')^l$ of admissible
signal trajectories. -/
@[ext]
structure DiscreteLinearBehavior (F : Type*) [CommRing F] (r l : ℕ) where
  /-- The admissible behavior $\mathcal{B} \subseteq (\mathbf{A}')^l$ as a
  $\mathbf{D}'$-submodule. -/
  behavior : Submodule (LaurentPolyRing F r) (Fin l → LaurentSeriesSpace F r)

/-- Membership of trajectories $W \in (\mathbf{A}')^l$ in a discrete linear behavior. -/
noncomputable instance instSetLikeDiscreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ} :
    SetLike (DiscreteLinearBehavior F r l) (Fin l → LaurentSeriesSpace F r) where
  coe B := (B.behavior : Set (Fin l → LaurentSeriesSpace F r))
  coe_injective _ _ h := DiscreteLinearBehavior.ext (SetLike.coe_injective h)

/-- Inclusion order on discrete linear dynamical behaviors by trajectory subsets. -/
noncomputable instance instPartialOrderDiscreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ} :
    PartialOrder (DiscreteLinearBehavior F r l) :=
  .ofSetLike (DiscreteLinearBehavior F r l)

/-- Full behavior $(\mathbf{A}')^l$ admitting all trajectories. -/
noncomputable instance instTopDiscreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ} :
    Top (DiscreteLinearBehavior F r l) :=
  ⟨⟨⊤⟩⟩

/-- Zero behavior $\{0\} \subseteq (\mathbf{A}')^l$ admitting only the zero trajectory. -/
noncomputable instance instBotDiscreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ} :
    Bot (DiscreteLinearBehavior F r l) :=
  ⟨⟨⊥⟩⟩

@[grind =]
theorem mem_discreteLinearBehavior_iff {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ B ↔ W ∈ B.behavior :=
  Iff.rfl

@[simp, grind =]
theorem mem_mk_discreteLinearBehavior_iff {F : Type*} [CommRing F] {r l : ℕ}
    (s : Submodule (LaurentPolyRing F r) (Fin l → LaurentSeriesSpace F r))
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ (⟨s⟩ : DiscreteLinearBehavior F r l) ↔ W ∈ s :=
  Iff.rfl

@[simp]
theorem mem_top_discreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ}
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ (⊤ : DiscreteLinearBehavior F r l) :=
  Submodule.mem_top

@[simp]
theorem mem_bot_discreteLinearBehavior {F : Type*} [CommRing F] {r l : ℕ}
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ (⊥ : DiscreteLinearBehavior F r l) ↔ W = 0 :=
  Submodule.mem_bot (R := LaurentPolyRing F r)

@[simp]
theorem DiscreteLinearBehavior.zero_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) :
    (0 : Fin l → LaurentSeriesSpace F r) ∈ B :=
  B.behavior.zero_mem

theorem DiscreteLinearBehavior.add_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) {W₁ W₂ : Fin l → LaurentSeriesSpace F r}
    (h₁ : W₁ ∈ B) (h₂ : W₂ ∈ B) :
    W₁ + W₂ ∈ B :=
  B.behavior.add_mem h₁ h₂

theorem DiscreteLinearBehavior.neg_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) {W : Fin l → LaurentSeriesSpace F r} (h : W ∈ B) :
    -W ∈ B :=
  B.behavior.neg_mem h

theorem DiscreteLinearBehavior.sub_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) {W₁ W₂ : Fin l → LaurentSeriesSpace F r}
    (h₁ : W₁ ∈ B) (h₂ : W₂ ∈ B) :
    W₁ - W₂ ∈ B :=
  B.behavior.sub_mem h₁ h₂

theorem DiscreteLinearBehavior.smul_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) (d : LaurentPolyRing F r)
    {W : Fin l → LaurentSeriesSpace F r} (h : W ∈ B) :
    d • W ∈ B :=
  B.behavior.smul_mem d h

/-- Closure of a discrete linear dynamical behavior under componentwise shift by any Laurent
polynomial $d(X) \in \mathbf{D}'$. -/
theorem shiftOp_Trajectory_mem {F : Type*} [CommRing F] {r l : ℕ}
    (B : DiscreteLinearBehavior F r l) (d : LaurentPolyRing F r)
    {W : Fin l → LaurentSeriesSpace F r} (h : W ∈ B) :
    (fun j ↦ shiftOp d (W j)) ∈ B :=
  B.smul_mem d h

/-- Componentwise matrix shift operator $R(X) \circ - : (\mathbf{A}')^l \to_{\mathbf{D}'}
(\mathbf{A}')^k$ for a Laurent polynomial matrix $R(X) \in (\mathbf{D}')^{k \times l}$, defined at
row $i$ by $\sum_{j=1}^l R_{ij}(X) \circ W_j(Y)$. -/
noncomputable def matrixShiftOp {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    (Fin l → LaurentSeriesSpace F r) →ₗ[LaurentPolyRing F r]
      (Fin k → LaurentSeriesSpace F r) where
  toFun W i := ∑ j : Fin l, shiftOp (R i j) (W j)
  map_add' W₁ W₂ := by
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' d W := by
    funext i
    change ∑ j : Fin l, shiftOp (R i j) (shiftOp d (W j)) =
      shiftOp d (∑ j : Fin l, shiftOp (R i j) (W j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← LinearMap.comp_apply, ← shiftOp_mul, mul_comm, shiftOp_mul, LinearMap.comp_apply]

theorem matrixShiftOp_def {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) :
    matrixShiftOp R W = fun i ↦ ∑ j : Fin l, shiftOp (R i j) (W j) :=
  rfl

@[simp, grind =]
theorem matrixShiftOp_apply {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) (i : Fin k) :
    matrixShiftOp R W i = ∑ j : Fin l, shiftOp (R i j) (W j) :=
  rfl

theorem coeff_matrixShiftOp_apply {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) (i : Fin k) (β : Fin r → ℤ) :
    (matrixShiftOp R W i).coeff β =
      ∑ j : Fin l, (R i j).coeff.sum fun α c ↦ c * (W j).coeff (α + β) := by
  simp [matrixShiftOp_apply, coeff_shiftOp]

@[simp]
theorem matrixShiftOp_zero {F : Type*} [CommRing F] {r k l : ℕ} :
    matrixShiftOp (0 : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) = 0 := by
  refine LinearMap.ext fun W ↦ funext fun i ↦ ?_
  simp

@[simp]
theorem matrixShiftOp_one {F : Type*} [CommRing F] {r l : ℕ} :
    matrixShiftOp (1 : Matrix (Fin l) (Fin l) (LaurentPolyRing F r)) = LinearMap.id := by
  refine LinearMap.ext fun W ↦ funext fun i ↦ ?_
  rw [matrixShiftOp_apply, LinearMap.id_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Matrix.one_apply_ne hji.symm, shiftOp_zero, LinearMap.zero_apply]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem matrixShiftOp_add {F : Type*} [CommRing F] {r k l : ℕ}
    (R₁ R₂ : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    matrixShiftOp (R₁ + R₂) = matrixShiftOp R₁ + matrixShiftOp R₂ := by
  refine LinearMap.ext fun W ↦ funext fun i ↦ ?_
  simp [shiftOp_add, Finset.sum_add_distrib]

theorem matrixShiftOp_mul {F : Type*} [CommRing F] {r m k l : ℕ}
    (M : Matrix (Fin m) (Fin k) (LaurentPolyRing F r))
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    matrixShiftOp (M * R) = (matrixShiftOp M).comp (matrixShiftOp R) := by
  refine LinearMap.ext fun W ↦ funext fun i ↦ ?_
  simp only [matrixShiftOp_apply, Matrix.mul_apply, LinearMap.comp_apply, shiftOp_sum,
    LinearMap.sum_apply, map_sum, shiftOp_mul]
  exact Finset.sum_comm

/-- The autoregressive discrete linear dynamical behavior $\mathcal{B} = \ker R(X) =
\{W \in (\mathbf{A}')^l \mid R(X) \circ W(Y) = 0\}$ defined by a Laurent polynomial matrix
$R(X) \in (\mathbf{D}')^{k \times l}$. -/
noncomputable def autoregressiveBehavior {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    DiscreteLinearBehavior F r l :=
  ⟨LinearMap.ker (matrixShiftOp R)⟩

theorem autoregressiveBehavior_def {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    (autoregressiveBehavior R).behavior = LinearMap.ker (matrixShiftOp R) :=
  rfl

@[simp, grind =]
theorem mem_autoregressiveBehavior_iff {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ autoregressiveBehavior R ↔ matrixShiftOp R W = 0 :=
  Iff.rfl

theorem mem_autoregressiveBehavior_iff_forall_row {F : Type*} [CommRing F] {r k l : ℕ}
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r))
    (W : Fin l → LaurentSeriesSpace F r) :
    W ∈ autoregressiveBehavior R ↔ ∀ i : Fin k, ∑ j : Fin l, shiftOp (R i j) (W j) = 0 := by
  rw [mem_autoregressiveBehavior_iff, funext_iff]
  rfl

@[simp]
theorem autoregressiveBehavior_zero {F : Type*} [CommRing F] {r k l : ℕ} :
    autoregressiveBehavior (0 : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) = ⊤ :=
  SetLike.ext fun _ ↦ by simp

@[simp]
theorem autoregressiveBehavior_one {F : Type*} [CommRing F] {r l : ℕ} :
    autoregressiveBehavior (1 : Matrix (Fin l) (Fin l) (LaurentPolyRing F r)) = ⊥ :=
  SetLike.ext fun _ ↦ by simp

theorem autoregressiveBehavior_le_mul_left {F : Type*} [CommRing F] {r m k l : ℕ}
    (M : Matrix (Fin m) (Fin k) (LaurentPolyRing F r))
    (R : Matrix (Fin k) (Fin l) (LaurentPolyRing F r)) :
    autoregressiveBehavior R ≤ autoregressiveBehavior (M * R) := by
  intro W hW
  rw [mem_autoregressiveBehavior_iff] at hW ⊢
  rw [matrixShiftOp_mul, LinearMap.comp_apply, hW, map_zero]

end Papers.arxiv_2508_04708
