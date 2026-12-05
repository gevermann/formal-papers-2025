module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2506_07952.DSRepresentability

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# DS Applications: Quadratic Programming, Sparse Learning, and UBQP (`arXiv:2506.07952`)

Natural DS decompositions for quadratic programming (`applications.tex`), least squares, and
sparse learning with separable regularizers, together with the binary quadratic (UBQP)
reformulation (`eq: ubqp`) of integer least squares on `{-1, 0, 2, 3}^n` from George Orfanides,
Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of Submodular Minimization*
(`arXiv:2506.07952v1`).

## Main declarations

- **Matrix splitting & QP**: `Papers.arxiv_2506_07952.QNeg`,
  `Papers.arxiv_2506_07952.QPos`, `Papers.arxiv_2506_07952.QNeg_add_QPos`,
  `Papers.arxiv_2506_07952.isSubmodularOn_quad_add_linear`,
  `Papers.arxiv_2506_07952.qp_ds_decomp`, `Papers.arxiv_2506_07952.qp_half_ds_decomp`,
  `Papers.arxiv_2506_07952.erratum_qp_half_factor`, `Papers.arxiv_2506_07952.qp_isDSOn`.
- **Least squares & sparse learning**: `Papers.arxiv_2506_07952.leastSquares_eq_qp`,
  `Papers.arxiv_2506_07952.leastSquares_ds_decomp`,
  `Papers.arxiv_2506_07952.leastSquares_isDSOn`,
  `Papers.arxiv_2506_07952.add_separable_ds_decomp`,
  `Papers.arxiv_2506_07952.sparseLearning_lsmooth_ds_decomp`,
  `Papers.arxiv_2506_07952.sparseLearning_leastSquares_ds_decomp`.
- **UBQP reformulation (`eq: ubqp`)**: `Papers.arxiv_2506_07952.ubqpMatrix`,
  `Papers.arxiv_2506_07952.ubqpMap`, `Papers.arxiv_2506_07952.ubqpMatrix_mulVec`,
  `Papers.arxiv_2506_07952.ubqp_bijOn`, `Papers.arxiv_2506_07952.ubqp_objective_eq`.

## Source correspondence

- `applications.tex`: QP and sparse learning DS decompositions.
- `experiments.tex` & `appendix-experiment-details.tex`: integer least
  squares, integer compressed sensing, and the Kronecker UBQP equivalence on `{-1, 0, 2, 3}^n`.

## Formalization Notes

- `applications.tex:23`: writes `G(x) = xᵀ Q⁻ x + cᵀ x` and `H(x) = xᵀ (-Q⁺) x` without the
  factor `1/2` from `(1/2) xᵀ Q x + cᵀ x` on line 7; `erratum_qp_half_factor` witnesses this and
  `qp_half_ds_decomp` gives the scaled decomposition.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

open scoped Matrix Kronecker

section QuadraticAndSparse

/-- Entrywise negative part `min (Q i j) 0` of a real matrix `Q`. -/
def QNeg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ min (Q i j) 0

/-- Entrywise positive part `max (Q i j) 0` of a real matrix `Q`. -/
def QPos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ max (Q i j) 0

theorem QNeg_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    QNeg Q = Matrix.of fun i j ↦ min (Q i j) 0 := rfl

theorem QPos_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    QPos Q = Matrix.of fun i j ↦ max (Q i j) 0 := rfl

@[simp, grind =] theorem QNeg_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    QNeg Q i j = min (Q i j) 0 := rfl

@[simp, grind =] theorem QPos_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    QPos Q i j = max (Q i j) 0 := rfl

/-- Splitting identity `QNeg Q + QPos Q = Q`. -/
theorem QNeg_add_QPos {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : QNeg Q + QPos Q = Q := by
  ext i j; simp [min_add_max]

private lemma quad_add_linear_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) :
    dotProduct x (Q *ᵥ x) + dotProduct c x =
      (∑ i, ∑ j, Q i j * (x i * x j)) + ∑ i, c i * x i := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]

private lemma hasFDerivAt_quad_add_linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ dotProduct y (Q *ᵥ y) + dotProduct c y)
      ((∑ a, ∑ b, Q a b • (x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) b +
        x b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a)) +
        ∑ a, c a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a) x := by
  let e := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have he : ∀ k, HasFDerivAt (fun y : Fin n → ℝ ↦ y k) (e k) x := fun k ↦ by
    convert! (e k).hasFDerivAt
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ a, ∑ b, Q a b * (y a * y b))
      (∑ a, ∑ b, Q a b • (x a • e b + x b • e a)) x :=
    HasFDerivAt.fun_sum fun a _ ↦ HasFDerivAt.fun_sum fun b _ ↦
      ((he a).mul (he b)).const_mul (Q a b)
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ a, c a * y a) (∑ a, c a • e a) x :=
    HasFDerivAt.fun_sum fun a _ ↦ (he a).const_mul (c a)
  convert! h1.add h2 using 1; ext y; simp [quad_add_linear_eq]

private lemma contDiff_quad_add_linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ dotProduct x (Q *ᵥ x) + dotProduct c x) := by
  rw [show (fun x : Fin n → ℝ ↦ dotProduct x (Q *ᵥ x) + dotProduct c x) =
      fun x ↦ (∑ i, ∑ j, Q i j * (x i * x j)) + ∑ i, c i * x i from funext (quad_add_linear_eq Q c)]
  have hproj : ∀ k : Fin n, ContDiff ℝ 2 (fun x : Fin n → ℝ ↦ x k) := fun k ↦ by
    convert! (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).contDiff.of_le le_top
  exact (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul ((hproj i).mul (hproj j))).add
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (hproj i))

private lemma sndPartialDeriv_quad_add_linear {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (c x : Fin n → ℝ) (i j : Fin n) :
    partialDeriv (partialDeriv (fun y ↦ dotProduct y (Q *ᵥ y) + dotProduct c y) i) j x =
      Q i j + Q j i := by
  have hpd1 : ∀ y : Fin n → ℝ,
      partialDeriv (fun z ↦ dotProduct z (Q *ᵥ z) + dotProduct c z) i y =
        (∑ k, (Q i k + Q k i) * y k) + c i := fun y ↦ by
    have hf := hasFDerivAt_quad_add_linear Q c y
    rw [partialDeriv_eq_fderiv hf.differentiableAt i, hf.fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hf2 : HasFDerivAt (fun y : Fin n → ℝ ↦ (∑ k, (Q i k + Q k i) * y k) + c i)
      (∑ k, (Q i k + Q k i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k) x := by
    refine (HasFDerivAt.fun_sum fun k _ ↦ ?_).add_const _
    convert! ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt).const_mul
      (Q i k + Q k i)
  rw [show partialDeriv (fun z ↦ dotProduct z (Q *ᵥ z) + dotProduct c z) i =
      fun y ↦ (∑ k, (Q i k + Q k i) * y k) + c i from funext hpd1,
    partialDeriv_eq_fderiv hf2.differentiableAt j, hf2.fderiv]
  simp [Pi.single_apply]

/-- A quadratic plus linear form `x ↦ xᵀ Q x + cᵀ x` is submodular on any `S` whenever
`Q i j + Q j i ≤ 0` for all `i ≠ j` (`applications.tex:23`). -/
theorem isSubmodularOn_quad_add_linear {n : ℕ} (S : Set (Fin n → ℝ))
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ : ∀ i j : Fin n, i ≠ j → Q i j + Q j i ≤ 0) :
    IsSubmodularOn S (fun x ↦ dotProduct x (Q *ᵥ x) + dotProduct c x) := by
  rw [isSubmodularOn_iff]; intro x _ y _; let a := x ⊓ y; let b := x ⊔ y
  have hbox := isSubmodularOn_boxIcc_of_contDiffOn (a := a) (b := b) isOpen_univ
    (Set.subset_univ _) (contDiff_quad_add_linear Q c).contDiffOn fun z _ i j hij ↦ by
      rw [sndPartialDeriv_quad_add_linear]; exact hQ i j hij
  rw [isSubmodularOn_iff] at hbox
  exact hbox x ((mem_boxIcc_iff a b x).mpr fun _ ↦ ⟨min_le_left _ _, le_max_left _ _⟩)
    y ((mem_boxIcc_iff a b y).mpr fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)

/-- **Quadratic Programming DS decomposition (`applications.tex:23`)**. -/
theorem qp_ds_decomp {n : ℕ} (X : Fin n → Set ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    let G := fun x ↦ dotProduct x (QNeg Q *ᵥ x) + dotProduct c x
    let H := fun x ↦ dotProduct x ((-QPos Q) *ᵥ x)
    IsSubmodularOn (Set.univ.pi X) G ∧ IsSubmodularOn (Set.univ.pi X) H ∧
      (∀ x, dotProduct x (Q *ᵥ x) + dotProduct c x = G x - H x) := by
  intro G H
  refine ⟨isSubmodularOn_quad_add_linear _ (QNeg Q) c fun i j _ ↦
      add_nonpos (min_le_right _ _) (min_le_right _ _), ?_, fun x ↦ ?_⟩
  · simpa [H] using isSubmodularOn_quad_add_linear (Set.univ.pi X) (-QPos Q) 0 fun i j _ ↦ by
      simp only [Matrix.neg_apply, QPos_apply]
      linarith [le_max_right (Q i j) 0, le_max_right (Q j i) 0]
  · nth_rw 1 [show Q = QNeg Q - (-QPos Q) from by rw [sub_neg_eq_add, QNeg_add_QPos]]
    simp only [G, H, Matrix.sub_mulVec, dotProduct_sub]; ring

/-- **Half-scaled QP DS decomposition (`applications.tex:7, 23`)**. -/
theorem qp_half_ds_decomp {n : ℕ} (X : Fin n → Set ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) :
    let G := fun x ↦ (1 / 2 : ℝ) * dotProduct x (QNeg Q *ᵥ x) + dotProduct c x
    let H := fun x ↦ (1 / 2 : ℝ) * dotProduct x ((-QPos Q) *ᵥ x)
    IsSubmodularOn (Set.univ.pi X) G ∧ IsSubmodularOn (Set.univ.pi X) H ∧
      (∀ x, (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct c x = G x - H x) := by
  intro G H; obtain ⟨hG₁, hH₁, heq⟩ := qp_ds_decomp X Q ((2 : ℝ) • c)
  have hG : IsSubmodularOn (Set.univ.pi X) G := by
    convert hG₁.smul_pos (show (0 : ℝ) < 1 / 2 by norm_num) using 1
    ext x; simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct, G]; ring
  have hH : IsSubmodularOn (Set.univ.pi X) H := by
    convert hH₁.smul_pos (show (0 : ℝ) < 1 / 2 by norm_num) using 1
  refine ⟨hG, hH, fun x ↦ ?_⟩
  have h := heq x; simp only [smul_dotProduct, smul_eq_mul] at h; dsimp [G, H]; linarith

/-- Counterexample witnessing the missing factor `1/2` in `applications.tex:23` relative to
line 7: `xᵀ Q⁻ x + cᵀ x - xᵀ (-Q⁺) x ≠ (1/2) xᵀ Q x + cᵀ x` for `Q = [[2]]` at `x = [1]`. -/
theorem erratum_qp_half_factor :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let c : Fin 1 → ℝ := 0
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let F_half : (Fin 1 → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * dotProduct z (Q *ᵥ z) + dotProduct c z
    let G_unscaled : (Fin 1 → ℝ) → ℝ := fun z ↦ dotProduct z (QNeg Q *ᵥ z) + dotProduct c z
    let H_unscaled : (Fin 1 → ℝ) → ℝ := fun z ↦ dotProduct z ((-QPos Q) *ᵥ z)
    G_unscaled x - H_unscaled x ≠ F_half x := by
  intro Q c x F_half G_unscaled H_unscaled
  have hneg : QNeg Q = 0 := by ext i j; simp [Q]
  have hpos : QPos Q = Q := by ext i j; simp [Q]
  dsimp only [F_half, G_unscaled, H_unscaled]
  rw [hneg, hpos]
  simp [c, dotProduct, Matrix.mulVec, Q, x]

/-- Normalized `IsDSOn` formulation of `qp_ds_decomp` when `Set.univ.pi X` has a least element. -/
theorem qp_isDSOn {n : ℕ} {X : Fin n → Set ℝ} {xMin : Fin n → ℝ}
    (hxMin : xMin ∈ Set.univ.pi X) (hmin : ∀ x ∈ Set.univ.pi X, xMin ≤ x)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    let F := fun x ↦ dotProduct x (Q *ᵥ x) + dotProduct c x
    IsDSOn (Set.univ.pi X) (fun x ↦ F x - F xMin) := by
  intro F; obtain ⟨hGs, hHs, heq⟩ := qp_ds_decomp X Q c
  exact (isDSOn_iff _ _).mpr ⟨fun x ↦ (dotProduct x (QNeg Q *ᵥ x) + dotProduct c x) -
      (dotProduct xMin (QNeg Q *ᵥ xMin) + dotProduct c xMin),
    fun x ↦ dotProduct x ((-QPos Q) *ᵥ x) - dotProduct xMin ((-QPos Q) *ᵥ xMin),
    isNormalizedOn_sub_const hxMin hmin _, isNormalizedOn_sub_const hxMin hmin _,
    hGs.sub_const _, hHs.sub_const _, fun x _ ↦ by dsimp only [F]; rw [heq x, heq xMin]; ring⟩

/-- **Least squares quadratic identity (`applications.tex:35`, `experiments.tex:53-56`)**. -/
theorem leastSquares_eq_qp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 =
      dotProduct x ((Aᵀ * A) *ᵥ x) + dotProduct ((-2 : ℝ) • (Aᵀ *ᵥ b)) x +
        ‖WithLp.toLp 2 b‖ ^ 2 := by
  have hnorm : ∀ v : Fin m → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := fun v ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rw [hnorm, hnorm]; simp only [dotProduct_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : dotProduct (A *ᵥ x) (A *ᵥ x) = dotProduct x ((Aᵀ * A) *ᵥ x) := by
    calc dotProduct (A *ᵥ x) (A *ᵥ x)
        = dotProduct (x ᵥ* Aᵀ) (A *ᵥ x) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct x (Aᵀ *ᵥ (A *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct x ((Aᵀ * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  have h2 : dotProduct (A *ᵥ x) b = dotProduct (Aᵀ *ᵥ b) x := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : dotProduct b (A *ᵥ x) = dotProduct (Aᵀ *ᵥ b) x := by rw [← h2, dotProduct_comm]
  linarith

/-- **Least squares DS decomposition (`applications.tex:35`, `experiments.tex:56`)**. -/
theorem leastSquares_ds_decomp {m n : ℕ} (X : Fin n → Set ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    let Q := Aᵀ * A; let c := (-2 : ℝ) • (Aᵀ *ᵥ b)
    let G := fun x ↦ dotProduct x (QNeg Q *ᵥ x) + dotProduct c x + ‖WithLp.toLp 2 b‖ ^ 2
    let H := fun x ↦ dotProduct x ((-QPos Q) *ᵥ x)
    IsSubmodularOn (Set.univ.pi X) G ∧ IsSubmodularOn (Set.univ.pi X) H ∧
      (∀ x, ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 = G x - H x) := by
  intro Q c G H; obtain ⟨hGs, hHs, heq⟩ := qp_ds_decomp X Q c
  exact ⟨hGs.add_const _, hHs, fun x ↦ by rw [leastSquares_eq_qp, heq x]; dsimp [G, H]; ring⟩

/-- Normalized `IsDSOn` formulation of least squares when `Set.univ.pi X` has a least element. -/
theorem leastSquares_isDSOn {m n : ℕ} {X : Fin n → Set ℝ} {xMin : Fin n → ℝ}
    (hxMin : xMin ∈ Set.univ.pi X) (hmin : ∀ x ∈ Set.univ.pi X, xMin ≤ x)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsDSOn (Set.univ.pi X) (fun x ↦
      ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ xMin - b)‖ ^ 2) := by
  have h := qp_isDSOn hxMin hmin (Aᵀ * A) ((-2 : ℝ) • (Aᵀ *ᵥ b))
  convert h using 2 with x; rw [leastSquares_eq_qp A b x, leastSquares_eq_qp A b xMin]; ring

/-- Adding a normalized separable regularizer preserves `IsDSOn` on `S`. -/
theorem add_separable_ds_decomp {n : ℕ} {S : Set (Fin n → ℝ)} {ℓ : (Fin n → ℝ) → ℝ}
    (hℓ : IsDSOn S ℓ) (r : Fin n → ℝ → ℝ) (lam : ℝ) :
    ∃ xMin ∈ S, (∀ x ∈ S, xMin ≤ x) ∧
      IsDSOn S (fun x ↦ ℓ x + lam * ∑ i, (r i (x i) - r i (xMin i))) := by
  rcases (isNormalizedOn_iff _ _).mp hℓ.isNormalizedOn with ⟨xMin, hxMin, hmin, _⟩
  exact ⟨xMin, hxMin, hmin, hℓ.add (IsDSOn.of_isSubmodularOn
    ((isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp⟩)
    ((isModularOn_of_separable S (fun i t ↦ r i t - r i (xMin i))).smul lam).isSubmodularOn)⟩

/-- **Sparse learning DS decomposition (`applications.tex:28-35`)** for smooth `ℓ` on `boxIcc`. -/
theorem sparseLearning_lsmooth_ds_decomp {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {ℓ : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hdiff : DifferentiableOn ℝ ℓ U)
    (hLF : ∃ L_F ≥ 0, ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      -L_F * t ≤ partialDeriv ℓ i x - partialDeriv ℓ i (x + t • Pi.single j 1))
    (r : Fin n → ℝ → ℝ) (lam : ℝ) :
    IsDSOn (boxIcc a b) (fun x ↦ (ℓ x - ℓ a) + lam * ∑ i, (r i (x i) - r i (a i))) := by
  have ha : a ∈ boxIcc a b := (mem_boxIcc_iff a b a).mpr fun i ↦ ⟨le_rfl, hab i⟩
  have hmin : ∀ x ∈ boxIcc a b, a ≤ x := fun x hx i ↦ ((mem_boxIcc_iff a b x).mp hx i).1
  have hLF' : ∃ L_F ≥ 0, ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      -L_F * t ≤ partialDeriv (fun y ↦ ℓ y - ℓ a) i x -
        partialDeriv (fun y ↦ ℓ y - ℓ a) i (x + t • Pi.single j 1) := by
    obtain ⟨L_F, hL0, hL⟩ := hLF
    exact ⟨L_F, hL0, fun x hx i j hij t ht hxt ↦ by
      simp only [partialDeriv_sub_const]; exact hL x hx i j hij t ht hxt⟩
  have hds := lsmooth_ds_decomp hab hU hsub (hdiff.sub_const _) (isNormalizedOn_sub_const ha hmin ℓ)
    hLF'
  obtain ⟨xMin, hxMin, hmin', hres⟩ := add_separable_ds_decomp hds r lam
  obtain rfl : xMin = a := le_antisymm (hmin' a ha) (hmin xMin hxMin)
  exact hres

/-- **Sparse least-squares DS decomposition (`applications.tex:35`, `experiments.tex:103`)**. -/
theorem sparseLearning_leastSquares_ds_decomp {m n : ℕ} {X : Fin n → Set ℝ} {xMin : Fin n → ℝ}
    (hxMin : xMin ∈ Set.univ.pi X) (hmin : ∀ x ∈ Set.univ.pi X, xMin ≤ x)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (r : Fin n → ℝ → ℝ) (lam : ℝ) :
    IsDSOn (Set.univ.pi X) (fun x ↦
      (‖WithLp.toLp 2 (A *ᵥ x - b)‖ ^ 2 - ‖WithLp.toLp 2 (A *ᵥ xMin - b)‖ ^ 2) +
        lam * ∑ i, (r i (x i) - r i (xMin i))) := by
  obtain ⟨x', hx', hmin', hres⟩ := add_separable_ds_decomp
    (leastSquares_isDSOn hxMin hmin A b) r lam
  obtain rfl : x' = xMin := le_antisymm (hmin' xMin hxMin) (hmin x' hx')
  exact hres

end QuadraticAndSparse

section UBQP

/-- Kronecker reduction matrix `M = I_n ⊗ [3, 1] ∈ ℝ^{n × 2n}` (`eq: ubqp`). -/
noncomputable def ubqpMatrix (n : ℕ) : Matrix (Fin n) (Fin (2 * n)) ℝ :=
  ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
      Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (3 : ℝ) else 1)).submatrix
    (fun i ↦ (i, 0)) (finProdFinEquiv.symm ∘ Fin.cast (mul_comm 2 n))

theorem ubqpMatrix_def (n : ℕ) :
    ubqpMatrix n = ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
        Matrix.of (fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (3 : ℝ) else 1)).submatrix
      (fun i ↦ (i, 0)) (finProdFinEquiv.symm ∘ Fin.cast (mul_comm 2 n)) := rfl

private lemma finProdFinEquiv_symm_cast_even {n : ℕ} (i : Fin n) :
    finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) ⟨2 * i.1, by omega⟩) = (i, 0) := by
  apply finProdFinEquiv.symm_apply_eq.mpr; ext; simp [finProdFinEquiv]

private lemma finProdFinEquiv_symm_cast_odd {n : ℕ} (i : Fin n) :
    finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) ⟨2 * i.1 + 1, by omega⟩) = (i, 1) := by
  apply finProdFinEquiv.symm_apply_eq.mpr; ext; simp [finProdFinEquiv]; omega

/-- Action of `ubqpMatrix n *ᵥ x`: coordinate `i` equals `3 * x (2*i) + x (2*i + 1)`. -/
theorem ubqpMatrix_mulVec {n : ℕ} (x : Fin (2 * n) → ℝ) (i : Fin n) :
    (ubqpMatrix n *ᵥ x) i = 3 * x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩ := by
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (mul_comm 2 n)).trans finProdFinEquiv.symm
  have he_symm_zero : e.symm (i, 0) = ⟨2 * i.1, by omega⟩ := by
    ext; simp [e, finProdFinEquiv]
  have he_symm_one : e.symm (i, 1) = ⟨2 * i.1 + 1, by omega⟩ := by
    ext; simp [e, finProdFinEquiv, add_comm]
  calc (ubqpMatrix n *ᵥ x) i
      = ∑ k : Fin (2 * n), ubqpMatrix n i k * x k := rfl
    _ = ∑ p : Fin n × Fin 2, ubqpMatrix n i (e.symm p) * x (e.symm p) := by
          simpa using (Equiv.sum_comp e.symm
            (fun k ↦ ubqpMatrix n i k * x k)).symm
    _ = ∑ i' : Fin n, ∑ j : Fin 2,
          ((1 : Matrix (Fin n) (Fin n) ℝ) i i' *
            (if j = 0 then (3 : ℝ) else 1)) * x (e.symm (i', j)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [ubqpMatrix_def, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
            Matrix.of_apply, Function.comp_apply]
          have hsymm : finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) (e.symm (i', j))) =
              (i', j) := by
            simp [e]
          rw [hsymm]
    _ = ∑ j : Fin 2, (if j = 0 then (3 : ℝ) else 1) * x (e.symm (i, j)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hi'
            simp [Matrix.one_apply_ne (Ne.symm hi')]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = 3 * x ⟨2 * i.1, by omega⟩ + x ⟨2 * i.1 + 1, by omega⟩ := by
          rw [Fin.sum_univ_two, he_symm_zero, he_symm_one]; simp

/-- Affine map `x ↦ M x - 1` used in `eq: ubqp` (`appendix-experiment-details.tex:36`). -/
noncomputable def ubqpMap (n : ℕ) (x : Fin (2 * n) → ℝ) : Fin n → ℝ :=
  ubqpMatrix n *ᵥ x - 1

theorem ubqpMap_def (n : ℕ) (x : Fin (2 * n) → ℝ) : ubqpMap n x = ubqpMatrix n *ᵥ x - 1 := rfl

private lemma bit_pair_mem_ils {a b : ℝ} (ha : a ∈ ({0, 1} : Set ℝ)) (hb : b ∈ ({0, 1} : Set ℝ)) :
    3 * a + b - 1 ∈ ({-1, 0, 2, 3} : Set ℝ) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma bit_pair_inj {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ ({0, 1} : Set ℝ)) (hb₁ : b₁ ∈ ({0, 1} : Set ℝ))
    (ha₂ : a₂ ∈ ({0, 1} : Set ℝ)) (hb₂ : b₂ ∈ ({0, 1} : Set ℝ))
    (heq : 3 * a₁ + b₁ - 1 = 3 * a₂ + b₂ - 1) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
    rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
    norm_num at heq <;> exact ⟨rfl, rfl⟩

/-- **UBQP bijection (`appendix-experiment-details.tex:36`)**: `x ↦ M x - 1` maps `{0, 1}^{2n}`
bijectively onto `{-1, 0, 2, 3}^n`. -/
theorem ubqp_bijOn (n : ℕ) :
    Set.BijOn (ubqpMap n) (Set.univ.pi fun _ : Fin (2 * n) ↦ ({0, 1} : Set ℝ))
      (Set.univ.pi fun _ : Fin n ↦ ({-1, 0, 2, 3} : Set ℝ)) := by
  refine ⟨fun x hx i _ ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [ubqpMap_def, Pi.sub_apply, Pi.one_apply, ubqpMatrix_mulVec]
    exact bit_pair_mem_ils (hx _ (Set.mem_univ _)) (hx _ (Set.mem_univ _))
  · ext k
    let p := finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) k)
    have hk_val : (k : ℕ) = 2 * p.1.1 + p.2.1 := by
      have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (Fin.cast (mul_comm 2 n) k))
      change (p.2 : ℕ) + 2 * (p.1 : ℕ) = (k : ℕ) at hp
      omega
    have hrow := congrFun hxy p.1
    simp only [ubqpMap_def, Pi.sub_apply, Pi.one_apply, ubqpMatrix_mulVec] at hrow
    obtain ⟨h0, h1⟩ := bit_pair_inj (hx _ (Set.mem_univ _)) (hx _ (Set.mem_univ _))
      (hy _ (Set.mem_univ _)) (hy _ (Set.mem_univ _)) hrow
    rcases (by omega : p.2.1 = 0 ∨ p.2.1 = 1) with hp2 | hp2
    · have hk_eq : k = ⟨2 * p.1.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hk_eq]
    · have hk_eq : k = ⟨2 * p.1.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hk_eq]
  · let z : Fin (2 * n) → ℝ := fun k ↦
      let p := finProdFinEquiv.symm (Fin.cast (mul_comm 2 n) k)
      if p.2 = 0 then (if y p.1 = 2 ∨ y p.1 = 3 then 1 else 0)
      else (if y p.1 = 0 ∨ y p.1 = 3 then 1 else 0)
    refine ⟨z, fun k _ ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only [z]; split_ifs <;> simp
    · simp only [ubqpMap_def, Pi.sub_apply, Pi.one_apply, ubqpMatrix_mulVec]
      have hz0 : z ⟨2 * i.1, by omega⟩ = if y i = 2 ∨ y i = 3 then 1 else 0 := by
        dsimp only [z]; rw [finProdFinEquiv_symm_cast_even i]; simp
      have hz1 : z ⟨2 * i.1 + 1, by omega⟩ = if y i = 0 ∨ y i = 3 then 1 else 0 := by
        dsimp only [z]; rw [finProdFinEquiv_symm_cast_odd i]; simp
      rw [hz0, hz1]
      rcases hy i (Set.mem_univ _) with h | h | h | h <;> rw [h] <;> norm_num

/-- **UBQP objective identity (`eq: ubqp`, `appendix-experiment-details.tex:34-36`)**:
for `U = Mᵀ * Aᵀ * A * M` and `d = -2 * (Mᵀ * (Aᵀ * (A *ᵥ 1 + b)))`,
`‖A(Mx - 1) - b‖₂² = xᵀ U x + dᵀ x + ‖A 1 + b‖₂²`. -/
theorem ubqp_objective_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin (2 * n) → ℝ) :
    let M := ubqpMatrix n
    let U := Mᵀ * Aᵀ * A * M
    let d := (-2 : ℝ) • ((A * M)ᵀ *ᵥ (A *ᵥ 1 + b))
    ‖WithLp.toLp 2 (A *ᵥ ubqpMap n x - b)‖ ^ 2 =
      dotProduct x (U *ᵥ x) + dotProduct d x + ‖WithLp.toLp 2 (A *ᵥ 1 + b)‖ ^ 2 := by
  intro M U d
  have harg : A *ᵥ ubqpMap n x - b = (A * M) *ᵥ x - (A *ᵥ 1 + b) := by
    rw [ubqpMap_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; ext i; simp; ring
  rw [harg, leastSquares_eq_qp (A * M) (A *ᵥ 1 + b) x]
  have hmat : (A * M)ᵀ * (A * M) = U := by
    simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmat]

end UBQP

end Papers.arxiv_2506_07952
