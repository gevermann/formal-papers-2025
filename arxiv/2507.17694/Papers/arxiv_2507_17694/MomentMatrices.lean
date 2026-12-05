module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuel Mañas, Miguel Rojas, and JianWen Wu,
"Bivariate multiple orthogonal polynomials of mixed type on the step-line", arXiv:2507.17694 (v2),
https://arxiv.org/abs/2507.17694v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.InfiniteGaussBorel
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Papers.arxiv_2507_17694.GrlexMonomials
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Signed-Measure Matrix Integration and Mixed-Type Moment Matrices

Formalization under standard Lean axioms of bivariate polynomial evaluation on $\mathbb{R}^2$,
signed-measure integration over compact subsets $\Delta \subseteq \mathbb{R}^2$ via Jordan
decomposition and its equivalence with `MeasureTheory.VectorMeasure` set integration, rectangular
polynomial-matrix integrals and their support-finite `Matrix.supportMul` bilinearity, and
mixed-type moment matrices $\mathscr{M}$ together with their block-wise symmetry and nonsymmetric
Gauss–Borel factorizations $\mathscr{M} = S^{-1} H \bar{S}^{-\top}$.

## Main declarations

- **Evaluation and signed-measure integration**: `evalBiv`, `signedIntegral`,
  `signedIntegral_eq_vectorMeasure_setIntegral`, `polyMatrixIntegral`,
  `supportMul_polyMatrixIntegral`, `polyMatrixIntegral_supportMul`, `mul_polyMatrixIntegral`,
  `polyMatrixIntegral_mul`.
- **Moment matrix and Gauss–Borel link**: `momentMatrix`, `momentMatrix_blockEntry`,
  `momentMatrix_blockEntry_pow_add`, `momentMatrix_blockEntry_symm`,
  `momentMatrix_exists_isSemiInfGaussBorel_iff`,
  `momentMatrix_existsUnique_isSemiInfGaussBorel_iff`, `polyMatrixIntegral_wave_eq_diagonal`.

## Source correspondence

- Section 3 (`arXiv:2507.17694v2`, lines 612–667): Definition 3.1, Definition 3.2,
  Proposition 3.3, and the moment-matrix Gauss–Borel identities on lines 653–665.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2507_17694

/-! ### 1. Bivariate Polynomial Evaluation and Signed-Measure Matrix Integration -/

/-- Evaluation of a bivariate real polynomial $P \in \mathbb{R}[x_1, x_2]$ at
$\boldsymbol{x} = (x_1, x_2) \in \mathbb{R}^2$. -/
noncomputable def evalBiv (x : ℝ × ℝ) (P : MvPolynomial (Fin 2) ℝ) : ℝ :=
  MvPolynomial.eval ![x.1, x.2] P

/-- Definitional unfolding of `evalBiv`. -/
theorem evalBiv_def (x : ℝ × ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    evalBiv x P = MvPolynomial.eval ![x.1, x.2] P := by rfl

@[simp, grind =] theorem evalBiv_C (x : ℝ × ℝ) (c : ℝ) : evalBiv x (MvPolynomial.C c) = c := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_X_zero (x : ℝ × ℝ) : evalBiv x (MvPolynomial.X 0) = x.1 := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_X_one (x : ℝ × ℝ) : evalBiv x (MvPolynomial.X 1) = x.2 := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_zero (x : ℝ × ℝ) : evalBiv x 0 = 0 := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_one (x : ℝ × ℝ) : evalBiv x 1 = 1 := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_add (x : ℝ × ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    evalBiv x (P + Q) = evalBiv x P + evalBiv x Q := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_sub (x : ℝ × ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    evalBiv x (P - Q) = evalBiv x P - evalBiv x Q := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_neg (x : ℝ × ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    evalBiv x (-P) = -evalBiv x P := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_mul (x : ℝ × ℝ) (P Q : MvPolynomial (Fin 2) ℝ) :
    evalBiv x (P * Q) = evalBiv x P * evalBiv x Q := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_pow (x : ℝ × ℝ) (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    evalBiv x (P ^ k) = evalBiv x P ^ k := by
  simp [evalBiv_def]

@[simp, grind =] theorem evalBiv_smul (x : ℝ × ℝ) (c : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    evalBiv x (c • P) = c * evalBiv x P := by
  simp [evalBiv_def]

/-- Finite-sum linearity of `evalBiv`. -/
theorem evalBiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (x : ℝ × ℝ) : evalBiv x (∑ i ∈ s, f i) = ∑ i ∈ s, evalBiv x (f i) := by
  simp [evalBiv_def]

/-- Continuity of `x ↦ evalBiv x P` on `ℝ × ℝ` for every bivariate polynomial `P`. -/
theorem continuous_evalBiv (P : MvPolynomial (Fin 2) ℝ) : Continuous fun x ↦ evalBiv x P := by
  have hcoord : Continuous fun x : ℝ × ℝ ↦ (![x.1, x.2] : Fin 2 → ℝ) :=
    continuous_pi (Fin.forall_fin_two.mpr ⟨continuous_fst, continuous_snd⟩)
  exact (MvPolynomial.continuous_eval (p := P)).comp hcoord

/-- Entrywise compatibility between `monomialMatrixEval` and `evalBiv`. -/
theorem monomialMatrixEval_apply_eq_evalBiv (r : ℕ) (x : ℝ × ℝ) (n : ℕ) (b : Fin r) :
    monomialMatrixEval r x n b = evalBiv x (monomialMatrix r n b) := by
  rw [monomialMatrixEval_apply, evalBiv_def]

/-- Integral of `f : ℝ × ℝ → ℝ` over `Δ ⊆ ℝ × ℝ` against a signed Borel measure `ν` via its
Jordan decomposition `ν⁺ - ν⁻`. -/
noncomputable def signedIntegral (Δ : Set (ℝ × ℝ)) (ν : SignedMeasure (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x in Δ, f x ∂ν.toJordanDecomposition.posPart) -
    (∫ x in Δ, f x ∂ν.toJordanDecomposition.negPart)

/-- Definitional unfolding of `signedIntegral`. -/
theorem signedIntegral_def (Δ : Set (ℝ × ℝ)) (ν : SignedMeasure (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    signedIntegral Δ ν f =
      (∫ x in Δ, f x ∂ν.toJordanDecomposition.posPart) -
        (∫ x in Δ, f x ∂ν.toJordanDecomposition.negPart) := by rfl

@[simp, grind =] theorem signedIntegral_zero_right (Δ : Set (ℝ × ℝ))
    (ν : SignedMeasure (ℝ × ℝ)) : signedIntegral Δ ν (fun _ ↦ 0) = 0 := by
  simp [signedIntegral_def]

@[simp, grind =] theorem signedIntegral_zero_measure (Δ : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    signedIntegral Δ 0 f = 0 := by
  rw [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero]
  simp

/-- Pointwise congruence for `signedIntegral` on a measurable domain `Δ`. -/
theorem signedIntegral_congr {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (ν : SignedMeasure (ℝ × ℝ)) {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g Δ) :
    signedIntegral Δ ν f = signedIntegral Δ ν g := by
  rw [signedIntegral_def, signedIntegral_def, setIntegral_congr_fun hΔ hfg,
    setIntegral_congr_fun hΔ hfg]

@[simp] theorem signedIntegral_const_mul (Δ : Set (ℝ × ℝ)) (ν : SignedMeasure (ℝ × ℝ))
    (c : ℝ) (f : ℝ × ℝ → ℝ) :
    signedIntegral Δ ν (fun x ↦ c * f x) = c * signedIntegral Δ ν f := by
  rw [signedIntegral_def, signedIntegral_def, integral_const_mul, integral_const_mul, mul_sub]

@[simp] theorem signedIntegral_mul_const (Δ : Set (ℝ × ℝ)) (ν : SignedMeasure (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (c : ℝ) :
    signedIntegral Δ ν (fun x ↦ f x * c) = signedIntegral Δ ν f * c := by
  rw [signedIntegral_def, signedIntegral_def, integral_mul_const, integral_mul_const, sub_mul]

@[simp] theorem signedIntegral_neg (Δ : Set (ℝ × ℝ)) (ν : SignedMeasure (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) :
    signedIntegral Δ ν (fun x ↦ -f x) = -signedIntegral Δ ν f := by
  rw [signedIntegral_def, signedIntegral_def, integral_neg, integral_neg]
  ring

/-- Addition linearity of `signedIntegral` for continuous functions on compact `Δ`. -/
theorem signedIntegral_add {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    (ν : SignedMeasure (ℝ × ℝ)) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f Δ) (hg : ContinuousOn g Δ) :
    signedIntegral Δ ν (fun x ↦ f x + g x) = signedIntegral Δ ν f + signedIntegral Δ ν g := by
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def,
    integral_add (hf.integrableOn_compact hΔ) (hg.integrableOn_compact hΔ),
    integral_add (hf.integrableOn_compact hΔ) (hg.integrableOn_compact hΔ)]
  ring

/-- Subtraction linearity of `signedIntegral` for continuous functions on compact `Δ`. -/
theorem signedIntegral_sub {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    (ν : SignedMeasure (ℝ × ℝ)) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f Δ) (hg : ContinuousOn g Δ) :
    signedIntegral Δ ν (fun x ↦ f x - g x) = signedIntegral Δ ν f - signedIntegral Δ ν g := by
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def,
    integral_sub (hf.integrableOn_compact hΔ) (hg.integrableOn_compact hΔ),
    integral_sub (hf.integrableOn_compact hΔ) (hg.integrableOn_compact hΔ)]
  ring

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {Δ : Set (ℝ × ℝ)}
    {f : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) Δ) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) Δ := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a t hat ih =>
      simp_rw [Finset.sum_cons]
      exact ContinuousOn.add (hf a (Finset.mem_cons_self a t))
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Finite-sum linearity of `signedIntegral` for continuous functions on compact `Δ`. -/
theorem signedIntegral_finset_sum {ι : Type*} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    (ν : SignedMeasure (ℝ × ℝ)) (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) Δ) :
    signedIntegral Δ ν (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, signedIntegral Δ ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : ContinuousOn (f a) Δ := hf a (Finset.mem_insert_self a s)
      have hfs : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) Δ :=
        continuousOn_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [signedIntegral_add hΔ ν hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Bridge to Mathlib vector-measure set integration**: for any continuous function `f` on a
compact set `Δ ⊆ ℝ × ℝ` and any signed Borel measure `ν`, `signedIntegral Δ ν f` coincides with
`∫ᵛ x in Δ, f x ∂<•ν`. -/
theorem signedIntegral_eq_vectorMeasure_setIntegral {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f Δ) (ν : SignedMeasure (ℝ × ℝ)) :
    signedIntegral Δ ν f = ∫ᵛ x in Δ, f x ∂<•ν := by
  have hm : MeasurableSet Δ := hΔ.isClosed.measurableSet
  let μp := ν.toJordanDecomposition.posPart
  let μn := ν.toJordanDecomposition.negPart
  have hp_int : (μp.toSignedMeasure.restrict Δ).Integrable f := by
    rw [VectorMeasure.Integrable, VectorMeasure.restrict_toSignedMeasure hm,
      Measure.variation_toSignedMeasure]
    exact hf.integrableOn_compact hΔ
  have hn_int : (μn.toSignedMeasure.restrict Δ).Integrable f := by
    rw [VectorMeasure.Integrable, VectorMeasure.restrict_toSignedMeasure hm,
      Measure.variation_toSignedMeasure]
    exact hf.integrableOn_compact hΔ
  have hν : ν.restrict Δ = μp.toSignedMeasure.restrict Δ - μn.toSignedMeasure.restrict Δ := by
    conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition ν,
      JordanDecomposition.toSignedMeasure]
    exact VectorMeasure.restrict_sub _ _ Δ
  rw [hν, VectorMeasure.integral_sub_vectorMeasure hp_int hn_int,
    VectorMeasure.setIntegral_toSignedMeasure hm, VectorMeasure.setIntegral_toSignedMeasure hm,
    signedIntegral_def]

/-- Rectangular matrix integral $\int_\Delta L(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
R(\boldsymbol{x})$ against a $q \times p$ matrix of signed Borel measures on $\Delta$. -/
noncomputable def polyMatrixIntegral {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) : Matrix α β ℝ :=
  Matrix.of fun i j ↦
    ∑ b : Fin q, ∑ a : Fin p,
      signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a j))

/-- Definitional unfolding of `polyMatrixIntegral`. -/
theorem polyMatrixIntegral_def {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral Δ μ L R = Matrix.of fun i j ↦
      ∑ b : Fin q, ∑ a : Fin p,
        signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a j)) := by rfl

@[simp, grind =] theorem polyMatrixIntegral_apply {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) (i : α) (j : β) :
    polyMatrixIntegral Δ μ L R i j =
      ∑ b : Fin q, ∑ a : Fin p,
        signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a j)) := by rfl

@[simp] theorem zero_polyMatrixIntegral {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral Δ μ (0 : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ)) R = 0 := by
  ext i j; simp

@[simp] theorem polyMatrixIntegral_zero {α β : Type*} {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral Δ μ L (0 : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) = 0 := by
  ext i j; simp

/-- Left `Matrix.supportMul` linearity of `polyMatrixIntegral` for row-finite scalar matrices on a
compact domain `Δ`. -/
theorem supportMul_polyMatrixIntegral {α β γ : Type*} {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    {C : Matrix γ α ℝ} (hC : C.HasFiniteRows)
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral Δ μ ((C.map MvPolynomial.C).supportMul L) R =
      C.supportMul (polyMatrixIntegral Δ μ L R) := by
  ext i j
  let F : Finset α := (hC i).toFinset
  let Cpoly : Matrix γ α (MvPolynomial (Fin 2) ℝ) := C.map MvPolynomial.C
  have hsub : {k : α | C i k ≠ 0} ⊆ (F : Set α) := by simp [F]
  have hsubC : {k : α | Cpoly i k ≠ 0} ⊆ (F : Set α) := fun k hk ↦
    (hC i).mem_toFinset.mpr fun h0 ↦ hk (by simp [Cpoly, h0])
  rw [polyMatrixIntegral_apply, Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsub]
  simp_rw [polyMatrixIntegral_apply, Finset.mul_sum]
  have hstep : ∀ (b : Fin q) (a : Fin p),
      signedIntegral Δ (μ b a)
        (fun x ↦ evalBiv x ((Cpoly.supportMul L) i b) * evalBiv x (R a j)) =
        ∑ k ∈ F, C i k *
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L k b) * evalBiv x (R a j)) := by
    intro b a
    rw [Matrix.supportMul_apply_eq_sum_of_rowSupport_subset hsubC]
    simp_rw [Cpoly, Matrix.map_apply, evalBiv_finset_sum, evalBiv_mul, evalBiv_C, Finset.sum_mul,
      mul_assoc]
    rw [signedIntegral_finset_sum hΔ (μ b a) F (f := fun k x ↦
      C i k * (evalBiv x (L k b) * evalBiv x (R a j))) fun k _ ↦
      (continuous_evalBiv (MvPolynomial.C (C i k) * (L k b * R a j))).continuousOn.congr
        fun x _ ↦ by simp]
    exact Finset.sum_congr rfl fun k _ ↦ signedIntegral_const_mul _ _ _ _
  calc ∑ b : Fin q, ∑ a : Fin p,
          signedIntegral Δ (μ b a)
            (fun x ↦ evalBiv x ((Cpoly.supportMul L) i b) * evalBiv x (R a j))
      = ∑ b : Fin q, ∑ a : Fin p, ∑ k ∈ F, C i k *
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L k b) * evalBiv x (R a j)) := by
        simp_rw [hstep]
    _ = ∑ b : Fin q, ∑ k ∈ F, ∑ a : Fin p, C i k *
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L k b) * evalBiv x (R a j)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ F, ∑ b : Fin q, ∑ a : Fin p, C i k *
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L k b) * evalBiv x (R a j)) :=
        Finset.sum_comm

/-- Right `Matrix.supportMul` linearity of `polyMatrixIntegral` for column-finite scalar matrices on
compact domain `Δ`. -/
theorem polyMatrixIntegral_supportMul {α β δ : Type*} {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ))
    {D : Matrix β δ ℝ} (hD : D.HasFiniteCols) :
    polyMatrixIntegral Δ μ L (R.supportMul (D.map MvPolynomial.C)) =
      (polyMatrixIntegral Δ μ L R).supportMul D := by
  ext i j
  let F : Finset β := (hD j).toFinset
  let Dpoly : Matrix β δ (MvPolynomial (Fin 2) ℝ) := D.map MvPolynomial.C
  have hsub : {k : β | D k j ≠ 0} ⊆ (F : Set β) := by simp [F]
  have hsubD : {k : β | Dpoly k j ≠ 0} ⊆ (F : Set β) := fun k hk ↦
    (hD j).mem_toFinset.mpr fun h0 ↦ hk (by simp [Dpoly, h0])
  rw [polyMatrixIntegral_apply, Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsub]
  simp_rw [polyMatrixIntegral_apply, Finset.sum_mul]
  have hstep : ∀ (b : Fin q) (a : Fin p),
      signedIntegral Δ (μ b a)
        (fun x ↦ evalBiv x (L i b) * evalBiv x ((R.supportMul Dpoly) a j)) =
        ∑ k ∈ F,
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a k)) * D k j := by
    intro b a
    rw [Matrix.supportMul_apply_eq_sum_of_colSupport_subset hsubD]
    simp_rw [Dpoly, Matrix.map_apply, evalBiv_finset_sum, evalBiv_mul, evalBiv_C, Finset.mul_sum,
      ← mul_assoc]
    rw [signedIntegral_finset_sum hΔ (μ b a) F (f := fun k x ↦
      evalBiv x (L i b) * evalBiv x (R a k) * D k j) fun k _ ↦
      (continuous_evalBiv (L i b * R a k * MvPolynomial.C (D k j))).continuousOn.congr
        fun x _ ↦ by simp]
    exact Finset.sum_congr rfl fun k _ ↦ signedIntegral_mul_const _ _ _ _
  calc ∑ b : Fin q, ∑ a : Fin p,
          signedIntegral Δ (μ b a)
            (fun x ↦ evalBiv x (L i b) * evalBiv x ((R.supportMul Dpoly) a j))
      = ∑ b : Fin q, ∑ a : Fin p, ∑ k ∈ F,
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a k)) * D k j := by
        simp_rw [hstep]
    _ = ∑ b : Fin q, ∑ k ∈ F, ∑ a : Fin p,
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a k)) * D k j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ F, ∑ b : Fin q, ∑ a : Fin p,
          signedIntegral Δ (μ b a) (fun x ↦ evalBiv x (L i b) * evalBiv x (R a k)) * D k j :=
        Finset.sum_comm

/-- Finite-matrix left multiplication linearity of `polyMatrixIntegral` on compact `Δ`. -/
theorem mul_polyMatrixIntegral {α β γ : Type*} [Fintype α] {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (C : Matrix γ α ℝ)
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ)) :
    polyMatrixIntegral Δ μ ((C.map MvPolynomial.C) * L) R =
      C * polyMatrixIntegral Δ μ L R := by
  rw [← Matrix.supportMul_eq_mul, ← Matrix.supportMul_eq_mul,
    supportMul_polyMatrixIntegral hΔ μ (Matrix.hasFiniteRows_of_finite C) L R]

/-- Finite-matrix right multiplication linearity of `polyMatrixIntegral` on compact `Δ`. -/
theorem polyMatrixIntegral_mul {α β δ : Type*} [Fintype β] {q p : ℕ} {Δ : Set (ℝ × ℝ)}
    (hΔ : IsCompact Δ) (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    (L : Matrix α (Fin q) (MvPolynomial (Fin 2) ℝ))
    (R : Matrix (Fin p) β (MvPolynomial (Fin 2) ℝ))
    (D : Matrix β δ ℝ) :
    polyMatrixIntegral Δ μ L (R * (D.map MvPolynomial.C)) =
      polyMatrixIntegral Δ μ L R * D := by
  rw [← Matrix.supportMul_eq_mul, ← Matrix.supportMul_eq_mul,
    polyMatrixIntegral_supportMul hΔ μ L R (Matrix.hasFiniteCols_of_finite D)]

/-! ### 2. Semi-Infinite Moment Matrix, Block Symmetry, and Gauss–Borel Link -/

/-- Semi-infinite mixed-type moment matrix
$\mathscr{M} = \int_\Delta X_{[q]}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
X_{[p]}^\top(\boldsymbol{x})$. -/
noncomputable def momentMatrix (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) : Matrix ℕ ℕ ℝ :=
  polyMatrixIntegral Δ μ (monomialMatrix q) (monomialMatrix p)ᵀ

/-- Definitional unfolding of `momentMatrix`. -/
theorem momentMatrix_def (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) :
    momentMatrix q p Δ μ = polyMatrixIntegral Δ μ (monomialMatrix q) (monomialMatrix p)ᵀ := by rfl

@[simp, grind =] theorem momentMatrix_apply (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) (m n : ℕ) :
    momentMatrix q p Δ μ m n =
      ∑ b : Fin q, ∑ a : Fin p,
        signedIntegral Δ (μ b a)
          (fun x ↦ evalBiv x (monomialMatrix q m b) * evalBiv x (monomialMatrix p n a)) := by rfl

/-- Entrywise formula for `momentMatrix` in terms of `monomialMatrixEval`. -/
theorem momentMatrix_apply_eq_monomialMatrixEval (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) (m n : ℕ) :
    momentMatrix q p Δ μ m n =
      ∑ b : Fin q, ∑ a : Fin p,
        signedIntegral Δ (μ b a)
          (fun x ↦ monomialMatrixEval q x m b * monomialMatrixEval p x n a) := by
  simp_rw [monomialMatrixEval_apply_eq_evalBiv]
  exact momentMatrix_apply q p Δ μ m n

/-- Explicit $q \times p$ block formula for $\mathscr{M}_{(I, K)}$ when $I \sim (i, j)$ and
$K \sim (k, l)$. -/
theorem momentMatrix_blockEntry {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    {I i j K k l : ℕ} (hI : GrlexRel I i j) (hK : GrlexRel K k l) :
    blockEntry q p (momentMatrix q p Δ μ) I K =
      Matrix.of fun b a ↦
        signedIntegral Δ (μ b a)
          (fun x ↦ (x.1 ^ (i - j) * x.2 ^ j) * (x.1 ^ (k - l) * x.2 ^ l)) := by
  ext u v
  rw [blockEntry_apply, momentMatrix_apply_eq_monomialMatrixEval, Matrix.of_apply]
  have hRow : ∀ x : ℝ × ℝ, ∀ b : Fin q,
      monomialMatrixEval q x (I * q + u) b =
        if u = b then x.1 ^ (i - j) * x.2 ^ j else 0 := fun x b ↦ by
    have h := congr_fun₂ (monomialMatrixEval_block (r := q) x hI) u b
    simpa [Matrix.one_apply, smul_eq_mul] using h
  have hCol : ∀ x : ℝ × ℝ, ∀ a : Fin p,
      monomialMatrixEval p x (K * p + v) a =
        if v = a then x.1 ^ (k - l) * x.2 ^ l else 0 := fun x a ↦ by
    have h := congr_fun₂ (monomialMatrixEval_block (r := p) x hK) v a
    simpa [Matrix.one_apply, smul_eq_mul] using h
  rw [Finset.sum_eq_single u (fun b _ hbu ↦ Finset.sum_eq_zero fun a _ ↦ ?_)
      (fun hu ↦ absurd (Finset.mem_univ u) hu),
    Finset.sum_eq_single v (fun a _ hav ↦ ?_) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
  · simp_rw [hRow _ u, hCol _ v, ite_true]
  · have h0 : (fun x ↦ monomialMatrixEval q x (I * q + u) u *
        monomialMatrixEval p x (K * p + v) a) = fun _ ↦ 0 := by
      ext x; rw [hCol x a, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hav, mul_zero]
    rw [h0, signedIntegral_zero_right]
  · have h0 : (fun x ↦ monomialMatrixEval q x (I * q + u) b *
        monomialMatrixEval p x (K * p + v) a) = fun _ ↦ 0 := by
      ext x; rw [hRow x b, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbu, zero_mul]
    rw [h0, signedIntegral_zero_right]

/-- Combined-exponent block formula for $\mathscr{M}_{(I, K)}$ when $I \sim (i, j)$ and
$K \sim (k, l)$. -/
theorem momentMatrix_blockEntry_pow_add {q p : ℕ} (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ)))
    {I i j K k l : ℕ} (hI : GrlexRel I i j) (hK : GrlexRel K k l) :
    blockEntry q p (momentMatrix q p Δ μ) I K =
      Matrix.of fun b a ↦
        signedIntegral Δ (μ b a) (fun x ↦ x.1 ^ ((i - j) + (k - l)) * x.2 ^ (j + l)) := by
  rw [momentMatrix_blockEntry Δ μ hI hK]
  ext b a
  simp only [Matrix.of_apply, pow_add]
  congr 1; ext x; ring

/-- Block-wise symmetry $\mathscr{M}_{(I, K)} = \mathscr{M}_{(K, I)}$ of the mixed-type moment
matrix for all block indices $I, K \in \mathbb{N}_0$. -/
theorem momentMatrix_blockEntry_symm (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) (I K : ℕ) :
    blockEntry q p (momentMatrix q p Δ μ) I K =
      blockEntry q p (momentMatrix q p Δ μ) K I := by
  have hI : GrlexRel I (grlexEquiv.symm I).1.1 (grlexEquiv.symm I).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  have hK : GrlexRel K (grlexEquiv.symm K).1.1 (grlexEquiv.symm K).1.2 :=
    (grlexRel_iff_grlexEquiv_symm _ _ _).mpr rfl
  rw [momentMatrix_blockEntry Δ μ hI hK, momentMatrix_blockEntry Δ μ hK hI]
  ext b a
  simp only [Matrix.of_apply, mul_comm]

/-- Existence criterion for a semi-infinite Gauss–Borel factorization of `momentMatrix`. -/
theorem momentMatrix_exists_isSemiInfGaussBorel_iff (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) :
    (∃ S h Sbar, (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) ↔
      ∀ n, ((momentMatrix q p Δ μ).semiInfTrunc n).det ≠ 0 :=
  Matrix.exists_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero _

/-- Unique-existence criterion for the semi-infinite Gauss–Borel factorization
$\mathscr{M} = S^{-1} H \bar{S}^{-\top}$ of `momentMatrix` via non-vanishing leading principal
minors. -/
theorem momentMatrix_existsUnique_isSemiInfGaussBorel_iff (q p : ℕ) (Δ : Set (ℝ × ℝ))
    (μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))) :
    (∃! f : Matrix ℕ ℕ ℝ × (ℕ → ℝ) × Matrix ℕ ℕ ℝ,
      (momentMatrix q p Δ μ).IsSemiInfGaussBorel f.1 f.2.1 f.2.2) ↔
      ∀ n, ((momentMatrix q p Δ μ).semiInfTrunc n).det ≠ 0 :=
  Matrix.existsUnique_isSemiInfGaussBorel_iff_forall_det_semiInfTrunc_ne_zero _

/-- Diagonalized integral identity
$\int_\Delta S X_{[q]}(\boldsymbol{x}) \, \mathrm{d}\mu(\boldsymbol{x}) \,
X_{[p]}^\top(\boldsymbol{x}) \bar{S}^\top = H$ under a semi-infinite Gauss–Borel factorization of
the moment matrix on compact $\Delta$. -/
theorem polyMatrixIntegral_wave_eq_diagonal {q p : ℕ} {Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ)
    {μ : Matrix (Fin q) (Fin p) (SignedMeasure (ℝ × ℝ))}
    {S Sbar : Matrix ℕ ℕ ℝ} {h : ℕ → ℝ}
    (hGB : (momentMatrix q p Δ μ).IsSemiInfGaussBorel S h Sbar) :
    polyMatrixIntegral Δ μ ((S.map MvPolynomial.C).supportMul (monomialMatrix q))
      ((monomialMatrix p)ᵀ.supportMul (Sbarᵀ.map MvPolynomial.C)) = Matrix.diagonal h := by
  rw [supportMul_polyMatrixIntegral hΔ μ
      hGB.isUnitLowerTriangular_left.isLowerTriangular.hasFiniteRows_nat,
    polyMatrixIntegral_supportMul hΔ μ _ _
      hGB.isUnitLowerTriangular_right.transpose.isUpperTriangular.hasFiniteCols_nat,
    ← momentMatrix_def, hGB.biorthogonal_right_assoc]

end Papers.arxiv_2507_17694
