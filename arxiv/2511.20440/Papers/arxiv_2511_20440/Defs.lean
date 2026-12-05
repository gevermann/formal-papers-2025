module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Core Definitions for Classical Constrained GUP Theories

Shared definitions and structures for Matteo Bruno and Sebastiano Segreto, *"Generalized
Uncertainty Principle theory with a single constraint"* (`arXiv:2511.20440`).

## Main declarations

* `Papers.arxiv_2511_20440.gupPoissonMatrix` and
  `Papers.arxiv_2511_20440.gupSymplecticMatrix`: the $2d \times 2d$ Poisson bivector and
  symplectic form matrices of eqs. `\eqref{PoissonMat}` and `\eqref{Sp-form}`.
* `Papers.arxiv_2511_20440.gupBilinForm`, `Papers.arxiv_2511_20440.gupLinearSymplecticForm`,
  `Papers.arxiv_2511_20440.gupPoissonBracket`, and `Papers.arxiv_2511_20440.gupSmoothTwoForm`:
  canonical bilinear, linear-symplectic, Poisson-bracket, and `TauCeti.SmoothTwoForm` carriers for
  Definition `\ref{class}`.
* `Papers.arxiv_2511_20440.IsNaturalReductionChart`: natural coordinate charts on symplectic
  reductions $\mathcal{M} \sslash G$ (Section 2, `main.tex` lines 154–156).
* `Papers.arxiv_2511_20440.IsInvariantVectorBundle`,
  `Papers.arxiv_2511_20440.IsInvariantSection`,
  `Papers.arxiv_2511_20440.IsInvariantGlobalFrame`,
  `Papers.arxiv_2511_20440.IsEquivariantlyTrivialBundle`, and
  `Papers.arxiv_2511_20440.IsTrivialBundle`: $G$-invariant smooth vector bundles, invariant
  global frames (built on `IsLocalFrameOn`), and equivariant smooth bundle trivializations
  (Appendix A).

## Source correspondence

* Definition `\ref{class}` (`main.tex`, lines 108–120): `gupPoissonBracket`, `gupSmoothTwoForm`.
* Eqs. `\eqref{PoissonMat}`–`\eqref{Sp-form}` (`main.tex`, lines 122–138): `gupPoissonMatrix`,
  `gupSymplecticMatrix`, `gupBilinForm`, `gupLinearSymplecticForm`.
* Definition in Section 2 (`main.tex`, lines 154–156): `IsNaturalReductionChart`.
* Appendix A (`\label{App:A}`, `main.tex`, lines 499–524): `IsInvariantVectorBundle`,
  `IsInvariantSection`, `IsInvariantGlobalFrame`, `IsEquivariantlyTrivialBundle`,
  `IsTrivialBundle`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ContDiff Manifold

namespace Papers.arxiv_2511_20440

/-! ### Classical GUP matrices, bilinear form, Poisson bracket, and smooth two-form -/

/-- The $2d \times 2d$ Poisson bivector matrix $\omega^{ab} = \{x^a, x^b\}$ of
eq. `\eqref{PoissonMat}` in block form $\begin{pmatrix} L & f I_d \\ -f I_d & 0 \end{pmatrix}$
with respect to $x^a = (q_1, \dots, q_d, p_1, \dots, p_d)$. -/
def gupPoissonMatrix (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks L (f • (1 : Matrix (Fin d) (Fin d) ℝ))
    (-f • (1 : Matrix (Fin d) (Fin d) ℝ)) 0

/-- Block-matrix unfolding of `gupPoissonMatrix`. -/
lemma gupPoissonMatrix_def (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    gupPoissonMatrix d f L =
      Matrix.fromBlocks L (f • (1 : Matrix (Fin d) (Fin d) ℝ))
        (-f • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 := by
  rfl

@[simp]
lemma gupPoissonMatrix_inl_inl (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupPoissonMatrix d f L (Sum.inl i) (Sum.inl j) = L i j := by
  rfl

@[simp]
lemma gupPoissonMatrix_inl_inr (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupPoissonMatrix d f L (Sum.inl i) (Sum.inr j) = if i = j then f else 0 := by
  simp [gupPoissonMatrix, Matrix.one_apply]

@[simp]
lemma gupPoissonMatrix_inr_inl (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupPoissonMatrix d f L (Sum.inr i) (Sum.inl j) = if i = j then -f else 0 := by
  by_cases h : i = j <;> simp [gupPoissonMatrix, h]

@[simp]
lemma gupPoissonMatrix_inr_inr (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupPoissonMatrix d f L (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- The $2d \times 2d$ symplectic form matrix $\omega_{ab}$ of eq. `\eqref{Sp-form}` in block form
$\begin{pmatrix} 0 & -f^{-1} I_d \\ f^{-1} I_d & f^{-2} L \end{pmatrix}$. -/
noncomputable def gupSymplecticMatrix (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 (-f⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (f⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ((f ^ 2)⁻¹ • L)

/-- Block-matrix unfolding of `gupSymplecticMatrix`. -/
lemma gupSymplecticMatrix_def (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    gupSymplecticMatrix d f L =
      Matrix.fromBlocks 0 (-f⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
        (f⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) ((f ^ 2)⁻¹ • L) := by
  rfl

@[simp]
lemma gupSymplecticMatrix_inl_inl (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupSymplecticMatrix d f L (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp]
lemma gupSymplecticMatrix_inl_inr (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupSymplecticMatrix d f L (Sum.inl i) (Sum.inr j) = if i = j then -f⁻¹ else 0 := by
  by_cases h : i = j <;> simp [gupSymplecticMatrix, h]

@[simp]
lemma gupSymplecticMatrix_inr_inl (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupSymplecticMatrix d f L (Sum.inr i) (Sum.inl j) = if i = j then f⁻¹ else 0 := by
  simp [gupSymplecticMatrix, Matrix.one_apply]

@[simp]
lemma gupSymplecticMatrix_inr_inr (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    gupSymplecticMatrix d f L (Sum.inr i) (Sum.inr j) = (f ^ 2)⁻¹ * L i j := by
  rfl

/-- The bilinear form on $(\mathbb{R}^d \times \mathbb{R}^d)$ induced by `gupSymplecticMatrix`. -/
noncomputable def gupBilinForm (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.BilinForm ℝ ((Fin d → ℝ) × (Fin d → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ -f⁻¹ * (∑ i, u.1 i * w.2 i) + f⁻¹ * (∑ i, u.2 i * w.1 i) +
      (f ^ 2)⁻¹ * (∑ i, ∑ j, u.2 i * L i j * w.2 j))
    (fun u₁ u₂ w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c u w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun u w₁ w₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c u w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]
      ring)

@[simp]
lemma gupBilinForm_apply (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (u w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupBilinForm d f L u w =
      -f⁻¹ * (∑ i, u.1 i * w.2 i) + f⁻¹ * (∑ i, u.2 i * w.1 i) +
        (f ^ 2)⁻¹ * (∑ i, ∑ j, u.2 i * L i j * w.2 j) := by
  rfl

/-- `gupBilinForm` is alternating whenever $L^{\mathsf{T}} = -L$. -/
theorem gupBilinForm_isAlt (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : L.transpose = -L) :
    (gupBilinForm d f L).IsAlt := by
  intro u
  rw [gupBilinForm_apply]
  have h1 : -f⁻¹ * (∑ i, u.1 i * u.2 i) + f⁻¹ * (∑ i, u.2 i * u.1 i) = 0 := by
    have hcomm : ∑ i, u.2 i * u.1 i = ∑ i, u.1 i * u.2 i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  have h2 : ∑ i, ∑ j, u.2 i * L i j * u.2 j = 0 := by
    have hswap : ∑ i, ∑ j, u.2 i * L i j * u.2 j = -(∑ i, ∑ j, u.2 i * L i j * u.2 j) := by
      calc
        ∑ i, ∑ j, u.2 i * L i j * u.2 j = ∑ j, ∑ i, u.2 i * L i j * u.2 j := Finset.sum_comm
        _ = ∑ j, ∑ i, -(u.2 j * L j i * u.2 i) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hLji : L i j = -L j i := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hL j) i
          rw [hLji]
          ring
        _ = -(∑ j, ∑ i, u.2 j * L j i * u.2 i) := by
          simp only [Finset.sum_neg_distrib]
    linarith
  rw [h1, h2, mul_zero, add_zero]

/-- `gupBilinForm` is nondegenerate whenever $f \neq 0$. -/
theorem gupBilinForm_nondegenerate (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : f ≠ 0) :
    (gupBilinForm d f L).Nondegenerate := by
  have hfinv : f⁻¹ ≠ 0 := inv_ne_zero hf
  refine ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · have hp0 : ∑ i, u.2 i ^ 2 = 0 := by
      have h1 := hu (u.2, 0)
      simp only [gupBilinForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, ← sq] at h1
      exact (mul_eq_zero.mp h1).resolve_left hfinv
    have hu2 : u.2 = 0 := funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u.2 j)).mp hp0 i (Finset.mem_univ i))
    have hq0 : ∑ i, u.1 i ^ 2 = 0 := by
      have h2 := hu (0, u.1)
      simp only [gupBilinForm_apply, hu2, Pi.zero_apply, zero_mul, mul_zero,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero, ← sq] at h2
      exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hfinv)
    have hu1 : u.1 = 0 := funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (u.1 j)).mp hq0 i (Finset.mem_univ i))
    exact Prod.ext hu1 hu2
  · have hp0 : ∑ i, w.2 i ^ 2 = 0 := by
      have h1 := hw (w.2, 0)
      simp only [gupBilinForm_apply, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, ← sq] at h1
      exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hfinv)
    have hw2 : w.2 = 0 := funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w.2 j)).mp hp0 i (Finset.mem_univ i))
    have hq0 : ∑ i, w.1 i ^ 2 = 0 := by
      have h2 := hw (0, w.1)
      simp only [gupBilinForm_apply, hw2, Pi.zero_apply, mul_zero,
        zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add, add_zero, ← sq] at h2
      exact (mul_eq_zero.mp h2).resolve_left hfinv
    have hw1 : w.1 = 0 := funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w.1 j)).mp hq0 i (Finset.mem_univ i))
    exact Prod.ext hw1 hw2

/-- The linear `TauCeti.SymplecticForm` on $(\mathbb{R}^d \times \mathbb{R}^d)$ induced by
`gupSymplecticMatrix d f L` whenever $f \neq 0$ and $L^{\mathsf{T}} = -L$. -/
noncomputable def gupLinearSymplecticForm (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : f ≠ 0) (hL : L.transpose = -L) :
    TauCeti.SymplecticForm ((Fin d → ℝ) × (Fin d → ℝ)) where
  toBilinForm := gupBilinForm d f L
  isAlt := gupBilinForm_isAlt d f L hL
  nondegenerate := gupBilinForm_nondegenerate d f L hf

@[simp]
lemma gupLinearSymplecticForm_apply (d : ℕ) (f : ℝ) (L : Matrix (Fin d) (Fin d) ℝ)
    (hf : f ≠ 0) (hL : L.transpose = -L) (u w : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupLinearSymplecticForm d f L hf hL u w = gupBilinForm d f L u w := by
  rfl

/-- Canonical basis vector in $(\mathbb{R}^d \times \mathbb{R}^d)$ corresponding to the $i$-th
position coordinate (`Sum.inl i`) or $i$-th momentum coordinate (`Sum.inr i`). -/
def gupCoordVec {d : ℕ} : Fin d ⊕ Fin d → (Fin d → ℝ) × (Fin d → ℝ)
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr i => (0, Pi.single i 1)

@[simp]
lemma gupCoordVec_inl {d : ℕ} (i : Fin d) :
    gupCoordVec (Sum.inl i) = ((Pi.single i 1 : Fin d → ℝ), (0 : Fin d → ℝ)) := by
  rfl

@[simp]
lemma gupCoordVec_inr {d : ℕ} (i : Fin d) :
    gupCoordVec (Sum.inr i) = ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
  rfl

/-- Classical GUP Poisson bracket $\{F, G\}(q, p) = \sum_{a, b} \partial_a F \, \omega^{ab} \,
\partial_b G$ on $(\mathbb{R}^d \times \mathbb{R}^d)$ induced by `gupPoissonMatrix`
(Definition `\ref{class}`, eq. `\eqref{Poisson}`). -/
noncomputable def gupPoissonBracket {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (F G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ a : Fin d ⊕ Fin d, ∑ b : Fin d ⊕ Fin d,
    fderiv ℝ F x (gupCoordVec a) * gupPoissonMatrix d (f x) (L x) a b *
      fderiv ℝ G x (gupCoordVec b)

/-- Coordinate-sum unfolding of `gupPoissonBracket`. -/
lemma gupPoissonBracket_def {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (F G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) :
    gupPoissonBracket f L F G x =
      ∑ a : Fin d ⊕ Fin d, ∑ b : Fin d ⊕ Fin d,
        fderiv ℝ F x (gupCoordVec a) * gupPoissonMatrix d (f x) (L x) a b *
          fderiv ℝ G x (gupCoordVec b) := by
  rfl

private noncomputable def canonMomPosBilin (d : ℕ) :
    LinearMap.BilinForm ℝ ((Fin d → ℝ) × (Fin d → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ -(∑ i, u.1 i * w.2 i) + ∑ i, u.2 i * w.1 i)
    (fun u₁ u₂ w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c u w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun u w₁ w₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c u w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]
      ring)

private noncomputable def momProdBilin (d : ℕ) (i j : Fin d) :
    LinearMap.BilinForm ℝ ((Fin d → ℝ) × (Fin d → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ u.2 i * w.2 j)
    (fun u₁ u₂ w ↦ by simp [add_mul])
    (fun c u w ↦ by simp [mul_assoc])
    (fun u w₁ w₂ ↦ by simp [mul_add])
    (fun c u w ↦ by simp [mul_left_comm])

private noncomputable def invSmoothFn {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0) :
    C^∞⟮𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)), (Fin d → ℝ) × (Fin d → ℝ); ℝ⟯ :=
  ⟨fun x ↦ (f x)⁻¹, (hf.inv hf0).contMDiff⟩

private noncomputable def invSqEntrySmoothFn {d : ℕ}
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (i j : Fin d) :
    C^∞⟮𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)), (Fin d → ℝ) × (Fin d → ℝ); ℝ⟯ :=
  ⟨fun x ↦ ((f x) ^ 2)⁻¹ * L x i j,
    (((hf.pow 2).inv fun x ↦ pow_ne_zero 2 (hf0 x)).mul (hL i j)).contMDiff⟩

private lemma eval₂_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ)))
    (x : (Fin d → ℝ) × (Fin d → ℝ))
    (v w : TangentSpace 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (∑ i ∈ s, φ i) x v w =
      ∑ i ∈ s, TauCeti.SmoothBundleForm.eval₂ (φ i) x v w := by
  simp only [TauCeti.SmoothBundleForm.eval₂_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]

/-- The smooth differential two-form on $(\mathbb{R}^d \times \mathbb{R}^d)$ representing
$\omega_{ab}(q, p)$ from eq. `\eqref{Sp-form}` for smooth nonvanishing $f$ and entrywise smooth
$L$. -/
noncomputable def gupSmoothTwoForm (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j)) :
    TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ)) :=
  TauCeti.SmoothForm.funSMulₗ (invSmoothFn f hf hf0)
      (TauCeti.SmoothTwoForm.const (canonMomPosBilin d).toContinuousBilinearMap) +
    ∑ i : Fin d, ∑ j : Fin d,
      TauCeti.SmoothForm.funSMulₗ (invSqEntrySmoothFn f L hf hf0 hL i j)
        (TauCeti.SmoothTwoForm.const (momProdBilin d i j).toContinuousBilinearMap)

/-- Ordered-pair evaluation of `gupSmoothTwoForm` agrees pointwise with `gupBilinForm`
whenever $L(x)^{\mathsf{T}} = -L(x)$. -/
theorem gupSmoothTwoForm_eval₂ (d : ℕ)
    (f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ)
    (L : (Fin d → ℝ) × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (hL : ∀ i j, ContDiff ℝ ∞ (fun x ↦ L x i j))
    (hL_skew : ∀ x, (L x).transpose = -(L x))
    (x : (Fin d → ℝ) × (Fin d → ℝ))
    (v w : TangentSpace 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) x) :
    TauCeti.SmoothBundleForm.eval₂ (gupSmoothTwoForm d f L hf hf0 hL) x v w =
      gupBilinForm d (f x) (L x)
        (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  set v₀ : (Fin d → ℝ) × (Fin d → ℝ) := NormedSpace.fromTangentSpace x v
  set w₀ : (Fin d → ℝ) × (Fin d → ℝ) := NormedSpace.fromTangentSpace x w
  have hcanon_alt : ∀ u : (Fin d → ℝ) × (Fin d → ℝ),
      (canonMomPosBilin d).toContinuousBilinearMap u u = 0 := by
    intro u
    rw [LinearMap.toContinuousBilinearMap_apply]
    simp only [canonMomPosBilin, LinearMap.mk₂_apply]
    have hcomm : ∑ i, u.2 i * u.1 i = ∑ i, u.1 i * u.2 i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  have hcanon_eval :
      TauCeti.SmoothBundleForm.eval₂
        (TauCeti.SmoothTwoForm.const (canonMomPosBilin d).toContinuousBilinearMap) x v w =
      -(∑ i, v₀.1 i * w₀.2 i) + ∑ i, v₀.2 i * w₀.1 i := by
    rw [TauCeti.SmoothTwoForm.const_apply (canonMomPosBilin d).toContinuousBilinearMap
      hcanon_alt x v w, LinearMap.toContinuousBilinearMap_apply]
    rfl
  have hmom_eval (i j : Fin d) :
      TauCeti.SmoothBundleForm.eval₂
        (TauCeti.SmoothTwoForm.const (momProdBilin d i j).toContinuousBilinearMap) x v w =
      (2⁻¹ : ℝ) * (v₀.2 i * w₀.2 j - w₀.2 i * v₀.2 j) := by
    rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothTwoForm.const_eq,
      TauCeti.SmoothForm.const_apply, ContinuousAlternatingMap.smul_apply,
      TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply]
    simp [momProdBilin, v₀, w₀]
  have hfun_eval
      (g : C^∞⟮𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)), (Fin d → ℝ) × (Fin d → ℝ); ℝ⟯)
      (η : TauCeti.SmoothTwoForm 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) ((Fin d → ℝ) × (Fin d → ℝ))) :
      TauCeti.SmoothBundleForm.eval₂ (TauCeti.SmoothForm.funSMulₗ g η) x v w =
        g x * TauCeti.SmoothBundleForm.eval₂ η x v w := by
    rw [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothForm.coe_funSMulₗ]
    dsimp only
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← TauCeti.SmoothBundleForm.eval₂_apply]
  have hinv_fn : invSmoothFn f hf hf0 x = (f x)⁻¹ := rfl
  have hinvSq_fn (i j : Fin d) :
      invSqEntrySmoothFn f L hf hf0 hL i j x = ((f x) ^ 2)⁻¹ * L x i j := rfl
  have hsum_eval :
      TauCeti.SmoothBundleForm.eval₂
        (∑ i : Fin d, ∑ j : Fin d,
          TauCeti.SmoothForm.funSMulₗ (invSqEntrySmoothFn f L hf hf0 hL i j)
            (TauCeti.SmoothTwoForm.const (momProdBilin d i j).toContinuousBilinearMap)) x v w =
      (f x ^ 2)⁻¹ * ∑ i, ∑ j, v₀.2 i * L x i j * w₀.2 j := by
    rw [eval₂_sum]
    have hinner :
        (∑ i : Fin d, TauCeti.SmoothBundleForm.eval₂
          (∑ j : Fin d, TauCeti.SmoothForm.funSMulₗ (invSqEntrySmoothFn f L hf hf0 hL i j)
            (TauCeti.SmoothTwoForm.const (momProdBilin d i j).toContinuousBilinearMap)) x v w) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((f x) ^ 2)⁻¹ * L x i j * ((2⁻¹ : ℝ) * (v₀.2 i * w₀.2 j - w₀.2 i * v₀.2 j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval₂_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hfun_eval, hinvSq_fn, hmom_eval]
    rw [hinner]
    have hterm :
        (∑ i : Fin d, ∑ j : Fin d,
          ((f x) ^ 2)⁻¹ * L x i j *
            ((2⁻¹ : ℝ) * (v₀.2 i * w₀.2 j - w₀.2 i * v₀.2 j))) =
        ((f x) ^ 2)⁻¹ * (2⁻¹ : ℝ) *
          ((∑ i : Fin d, ∑ j : Fin d, L x i j * (v₀.2 i * w₀.2 j)) -
            (∑ i : Fin d, ∑ j : Fin d, L x i j * (w₀.2 i * v₀.2 j))) := by
      have hsub :
          (∑ i : Fin d, ∑ j : Fin d,
            ((f x) ^ 2)⁻¹ * L x i j *
              ((2⁻¹ : ℝ) * (v₀.2 i * w₀.2 j - w₀.2 i * v₀.2 j))) =
          ∑ i : Fin d,
            ((f x) ^ 2)⁻¹ * (2⁻¹ : ℝ) *
              ((∑ j : Fin d, L x i j * (v₀.2 i * w₀.2 j)) -
                (∑ j : Fin d, L x i j * (w₀.2 i * v₀.2 j))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hswap :
        (∑ i : Fin d, ∑ j : Fin d, L x i j * (w₀.2 i * v₀.2 j)) =
          -(∑ i : Fin d, ∑ j : Fin d, L x i j * (v₀.2 i * w₀.2 j)) := by
      calc
        ∑ i, ∑ j, L x i j * (w₀.2 i * v₀.2 j) = ∑ j, ∑ i, L x i j * (w₀.2 i * v₀.2 j) :=
          Finset.sum_comm
        _ = ∑ j, ∑ i, -(L x j i * (v₀.2 j * w₀.2 i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hLji : L x i j = -L x j i := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hL_skew x) j) i
          rw [hLji]
          ring
        _ = -(∑ j, ∑ i, L x j i * (v₀.2 j * w₀.2 i)) := by
          simp only [Finset.sum_neg_distrib]
    have hclean :
        (∑ i : Fin d, ∑ j : Fin d, L x i j * (v₀.2 i * w₀.2 j)) =
          ∑ i : Fin d, ∑ j : Fin d, v₀.2 i * L x i j * w₀.2 j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hterm, hswap, hclean]
    ring
  rw [gupSmoothTwoForm, TauCeti.SmoothBundleForm.eval₂_add, hfun_eval, hinv_fn, hcanon_eval,
    hsum_eval, gupBilinForm_apply]
  ring

/-! ### Natural coordinate charts on symplectic reductions -/

/-- Definition 2.2 in Section 2 (`main.tex`, lines 154–156): a coordinate chart `chartX` on an
open set `U_Q` of a reduced quotient manifold `Q` (modelling $\mathcal{M} \sslash G$) is **natural**
with respect to the classical GUP coordinates `coord : M → (Fin d → ℝ) × (Fin d → ℝ)` and
quotient projection `π : μ ⁻¹' {0} → Q` when `coord` and `chartX` are smooth coordinate maps
(local diffeomorphisms, with `chartX` injective on `U_Q`), `param : Θ → M` is a smooth
parametrization covering $\pi^{-1}(U_Q) \subseteq \mu^{-1}(0)$ with smooth projection
$\pi \circ \mathrm{param}$ onto `U_Q`, pulling back `form` to `formRed`, and preserving the
Darboux frame property when $f \equiv 1$ and $L \equiv 0$. -/
structure IsNaturalReductionChart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E_Q H_Q Q : Type*} [NormedAddCommGroup E_Q] [NormedSpace ℝ E_Q] [TopologicalSpace H_Q]
    {I_Q : ModelWithCorners ℝ E_Q H_Q} [TopologicalSpace Q] [ChartedSpace H_Q Q]
    [IsManifold I_Q ∞ Q]
    {E_Θ H_Θ Θ : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ] [TopologicalSpace H_Θ]
    (I_Θ : ModelWithCorners ℝ E_Θ H_Θ) [TopologicalSpace Θ] [ChartedSpace H_Θ Θ]
    [IsManifold I_Θ ∞ Θ]
    {G_dual : Type*} [Zero G_dual] {d r : ℕ}
    (coord : M → (Fin d → ℝ) × (Fin d → ℝ))
    (μ : M → G_dual)
    (π : (μ ⁻¹' {0}) → Q)
    (form : TauCeti.SmoothTwoForm I M)
    (formRed : TauCeti.SmoothTwoForm I_Q Q)
    (U_Q : TopologicalSpace.Opens Q)
    (chartX : U_Q → (Fin r → ℝ) × (Fin r → ℝ))
    (param : Θ → M)
    (projX : Θ → (Fin r → ℝ) × (Fin r → ℝ)) : Prop where
  /-- The parametric description $\theta \mapsto (q(\theta), p(\theta))$ lands in $\mu^{-1}(0)$. -/
  param_mem_zero : ∀ θ : Θ, param θ ∈ μ ⁻¹' {0}
  /-- The quotient projection maps the parametrized constraint surface into `U_Q`. -/
  proj_mem_domain : ∀ θ : Θ, π ⟨param θ, param_mem_zero θ⟩ ∈ U_Q
  /-- The reduced chart coordinates agree with the projection coordinates `projX`. -/
  chartX_comp_proj :
    ∀ θ : Θ, chartX ⟨π ⟨param θ, param_mem_zero θ⟩, proj_mem_domain θ⟩ = projX θ
  /-- The ambient coordinate map `coord` is a smooth local diffeomorphism on `M`. -/
  coord_isLocalDiffeomorph :
    IsLocalDiffeomorph I 𝓘(ℝ, (Fin d → ℝ) × (Fin d → ℝ)) ∞ coord
  /-- `chartX` is a smooth local diffeomorphism on `U_Q`. -/
  chartX_isLocalDiffeomorph :
    IsLocalDiffeomorph I_Q 𝓘(ℝ, (Fin r → ℝ) × (Fin r → ℝ)) ∞ chartX
  /-- `chartX` is injective on `U_Q`, giving a coordinate chart on `U_Q`. -/
  chartX_injective : Function.Injective chartX
  /-- The parametrization `param : Θ → M` is smooth ($C^\infty$). -/
  param_contMDiff : ContMDiff I_Θ I ∞ param
  /-- The projected map $\pi \circ \mathrm{param} : \Theta \to Q$ is smooth ($C^\infty$). -/
  πparam_contMDiff : ContMDiff I_Θ I_Q ∞ (fun θ ↦ π ⟨param θ, param_mem_zero θ⟩)
  /-- The parameter domain covers the chart domain `U_Q` via `π`. -/
  surj_on_domain :
    ∀ y : U_Q, ∃ θ : Θ, ⟨π ⟨param θ, param_mem_zero θ⟩, proj_mem_domain θ⟩ = y
  /-- The parametrization `param` surjects onto $\pi^{-1}(U_Q) \subseteq \mu^{-1}(0)$. -/
  param_surj_on_domain :
    ∀ x : μ ⁻¹' {0}, π x ∈ U_Q → ∃ θ : Θ, param θ = x.1
  /-- Pullback compatibility $\omega|_{\mu^{-1}(0)} = \pi^* \tilde{\omega}$ along `param`. -/
  pullback_compat :
    TauCeti.SmoothForm.mpullback param param_contMDiff form =
      TauCeti.SmoothForm.mpullback (fun θ ↦ π ⟨param θ, param_mem_zero θ⟩)
        πparam_contMDiff formRed
  /-- If `(q, p)` is a Darboux frame ($f \equiv 1, L \equiv 0$), then `chartX` is a Darboux
  frame for `formRed` on `U_Q`. -/
  darboux_preserved :
    TauCeti.SmoothForm.mpullback coord coord_isLocalDiffeomorph.contMDiff
        (gupLinearSymplecticForm d 1 0 one_ne_zero (by simp)).constSmooth = form →
      TauCeti.SmoothForm.mpullback chartX chartX_isLocalDiffeomorph.contMDiff
          (gupLinearSymplecticForm r 1 0 one_ne_zero (by simp)).constSmooth =
        TauCeti.SmoothForm.mpullback (Subtype.val : U_Q → Q) contMDiff_subtype_val formRed

/-! ### Invariant vector bundles, invariant frames, and equivariant trivializations -/

/-- A smooth vector bundle `E → B` equipped with a smooth action of a Lie group `G` on
`Bundle.TotalSpace F E` covering a smooth action of `G` on `B` is a `G`-*invariant vector bundle*
(`main.tex`, Appendix A, lines 512–516) if the action commutes with the bundle projection and maps
each fiber `E x` `ℝ`-linearly into `E (g • x)`. -/
structure IsInvariantVectorBundle
    (G : Type*) [Group G] [TopologicalSpace G] {HG : Type*} [TopologicalSpace HG]
    [ChartedSpace HG G] {IG : Type*} [NormedAddCommGroup IG] [NormedSpace ℝ IG]
    (I_G : ModelWithCorners ℝ IG HG)
    [LieGroup I_G ∞ G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [MulAction G B] [ContMDiffSMul I_G IB ∞ G B]
    [MulAction G (Bundle.TotalSpace F E)]
    [ContMDiffSMul I_G (IB.prod 𝓘(ℝ, F)) ∞ G (Bundle.TotalSpace F E)] : Prop where
  /-- Projection equivariance: `π (g • u) = g • π u`. -/
  proj_smul : ∀ (g : G) (u : Bundle.TotalSpace F E), (g • u).proj = g • u.proj
  /-- Fiberwise linearity: for each `g : G` and `x : B`, the induced map `E x → E (g • x)` is
  `ℝ`-linear. -/
  exists_fiberLinear : ∀ (g : G) (x : B), ∃ f : E x →ₗ[ℝ] E (g • x),
    ∀ v : E x, g • Bundle.TotalSpace.mk' F x v = Bundle.TotalSpace.mk' F (g • x) (f v)

/-- A global section `σ : Π x : B, E x` is `G`-*invariant* (`main.tex`, eq. `(A.2)`, lines 516–519)
if `σ (g • x) = g • σ x` in `Bundle.TotalSpace F E` for all `g : G` and `x : B`. -/
def IsInvariantSection
    (G : Type*) [Group G] {B : Type*} (F : Type*) (E : B → Type*)
    [MulAction G B] [MulAction G (Bundle.TotalSpace F E)]
    (σ : ∀ x : B, E x) : Prop :=
  ∀ (g : G) (x : B),
    Bundle.TotalSpace.mk' F (g • x) (σ (g • x)) = g • Bundle.TotalSpace.mk' F x (σ x)

@[simp]
lemma isInvariantSection_iff
    {G : Type*} [Group G] {B : Type*} {F : Type*} {E : B → Type*}
    [MulAction G B] [MulAction G (Bundle.TotalSpace F E)]
    (σ : ∀ x : B, E x) :
    IsInvariantSection G F E σ ↔
      ∀ (g : G) (x : B),
        Bundle.TotalSpace.mk' F (g • x) (σ (g • x)) = g • Bundle.TotalSpace.mk' F x (σ x) := by
  rfl

/-- A `G`-*invariant smooth global frame* (`main.tex`, line 520) indexed by `ι` consists of a
smooth global frame `frame : ι → Π x : B, E x` (stated via Mathlib's `IsLocalFrameOn` over
`Set.univ`) each of whose constituent sections is `G`-invariant. -/
structure IsInvariantGlobalFrame
    (G : Type*) [Group G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [MulAction G B] [MulAction G (Bundle.TotalSpace F E)]
    (ι : Type*) where
  /-- The family of global sections forming the frame. -/
  frame : ι → ∀ x : B, E x
  /-- `frame` is a `C^∞` global frame on `Set.univ` (`Mathlib.IsLocalFrameOn`). -/
  isLocalFrameOn_univ : IsLocalFrameOn IB F ∞ frame Set.univ
  /-- Each frame section is `G`-invariant. -/
  invariant : ∀ i : ι, IsInvariantSection G F E (frame i)

/-- A smooth vector bundle `E → B` with a `G`-action is *equivariantly trivial* (`main.tex`,
Proposition in Appendix A, line 522) if there exists a smooth diffeomorphism
`φ : Bundle.TotalSpace F E ≃ₘ^∞ (B × F)` preserving the base projection, acting `ℝ`-linearly on
each fiber, and intertwining the `G`-action on `Bundle.TotalSpace F E` with `(g • ·, id)` on
`B × F`. -/
def IsEquivariantlyTrivialBundle
    (G : Type*) [Group G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [MulAction G B] [MulAction G (Bundle.TotalSpace F E)] : Prop :=
  ∃ φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F),
    (∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) ∧
    (∀ (x : B) (v w : E x),
      (φ (Bundle.TotalSpace.mk' F x (v + w))).2 =
        (φ (Bundle.TotalSpace.mk' F x v)).2 + (φ (Bundle.TotalSpace.mk' F x w)).2) ∧
    (∀ (x : B) (c : ℝ) (v : E x),
      (φ (Bundle.TotalSpace.mk' F x (c • v))).2 =
        c • (φ (Bundle.TotalSpace.mk' F x v)).2) ∧
    (∀ (g : G) (u : Bundle.TotalSpace F E),
      φ (g • u) = (g • (φ u).1, (φ u).2))

/-- Existential unfolding of `IsEquivariantlyTrivialBundle`. -/
lemma isEquivariantlyTrivialBundle_def
    (G : Type*) [Group G]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [MulAction G B] [MulAction G (Bundle.TotalSpace F E)] :
    IsEquivariantlyTrivialBundle G IB B F E ↔
      ∃ φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F),
        (∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) ∧
        (∀ (x : B) (v w : E x),
          (φ (Bundle.TotalSpace.mk' F x (v + w))).2 =
            (φ (Bundle.TotalSpace.mk' F x v)).2 + (φ (Bundle.TotalSpace.mk' F x w)).2) ∧
        (∀ (x : B) (c : ℝ) (v : E x),
          (φ (Bundle.TotalSpace.mk' F x (c • v))).2 =
            c • (φ (Bundle.TotalSpace.mk' F x v)).2) ∧
        (∀ (g : G) (u : Bundle.TotalSpace F E),
          φ (g • u) = (g • (φ u).1, (φ u).2)) := by
  rfl

/-- A smooth vector bundle `E → B` is *trivial* (`main.tex`, line 508) if there exists a smooth
bundle diffeomorphism `φ : Bundle.TotalSpace F E ≃ₘ^∞ (B × F)` preserving the base projection and
acting `ℝ`-linearly on each fiber. -/
def IsTrivialBundle
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] : Prop :=
  ∃ φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F),
    (∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) ∧
    (∀ (x : B) (v w : E x),
      (φ (Bundle.TotalSpace.mk' F x (v + w))).2 =
        (φ (Bundle.TotalSpace.mk' F x v)).2 + (φ (Bundle.TotalSpace.mk' F x w)).2) ∧
    (∀ (x : B) (c : ℝ) (v : E x),
      (φ (Bundle.TotalSpace.mk' F x (c • v))).2 =
        c • (φ (Bundle.TotalSpace.mk' F x v)).2)

/-- Existential unfolding of `IsTrivialBundle`. -/
lemma isTrivialBundle_def
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
    (B : Type*) [TopologicalSpace B] [ChartedSpace HB B]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] :
    IsTrivialBundle IB B F E ↔
      ∃ φ : Bundle.TotalSpace F E ≃ₘ^∞⟮IB.prod 𝓘(ℝ, F), IB.prod 𝓘(ℝ, F)⟯ (B × F),
        (∀ u : Bundle.TotalSpace F E, (φ u).1 = u.proj) ∧
        (∀ (x : B) (v w : E x),
          (φ (Bundle.TotalSpace.mk' F x (v + w))).2 =
            (φ (Bundle.TotalSpace.mk' F x v)).2 + (φ (Bundle.TotalSpace.mk' F x w)).2) ∧
        (∀ (x : B) (c : ℝ) (v : E x),
          (φ (Bundle.TotalSpace.mk' F x (c • v))).2 =
            c • (φ (Bundle.TotalSpace.mk' F x v)).2) := by
  rfl

end Papers.arxiv_2511_20440

end
