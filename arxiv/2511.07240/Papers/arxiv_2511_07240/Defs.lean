module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential
public import PaperLib.Analysis.Bochner.MatrixSpectralDensity

/-!
# Definitions for Multidimensional Stationary Process Interpolation with Missing Observations

Core definitions, spectral functional spaces, integral operators, mean-square error functionals,
minimax-robust optimality definitions, and admissible spectral density classes for
Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for Multidimensional Stationary
Processes with Missing Observations* (`arXiv:2511.07240`, *Stat. Optim. Inf. Comput.* 7 (2019),
118–136).

## Main declarations

* `missingSet`, `missingIntegral`: the union $S = \bigcup_{l=1}^s [-M_l - N_l, -M_l]$ of missing
  observation intervals and integration over $S$.
* `IsSpectralDensityMatrix`, `IsPosDefSpectralDensity`: Hermitian positive-semidefinite (and
  positive-definite) integrable matrix-valued spectral densities on $\mathbb{R}$.
* `quadForm`, `rankOneMatrix`, `hsInner`: sesquilinear matrix quadratic form
  $u^\top M \overline{v}$, outer product $r r^*$, and Hilbert–Schmidt inner product
  $\langle B, F \rangle = \mathrm{Tr}(B F^*)$.
* `functionalTransform`, `residualTransform`: Fourier transforms $A_s(\lambda)$ and $C_s(\lambda)$
  supported on $S$.
* `spectralWeightedInner`, `spectralWeightedNormSq`, `InSpectralL2`, `observedSpectralSubspace`:
  weighted Hilbert space $L_2(F+G)$ and observation subspace $L_2^s(F+G)$.
* `mseFunctional`: mean-square estimation error functional $\Delta(h; F, G)$.
* `opB`, `opR`, `opQ`, `missingL2Inner`, `MinimalityCond`, `NoiselessMinimalityCond`:
  frequency-domain integral operators on $L_2(S)$ and minimality conditions.
* `optimalSpectralChar`, `noiselessOptimalSpectralChar`: optimal spectral characteristics
  $h(F, G)$ and $h(F)$.
* `IsLeastFavorable`, `IsMinimaxRobust`, `commonAdmissibleSubspace`, `minimaxObjective`:
  minimax-robust estimation definitions and extended-real objective $\Delta_D(F, G)$.
* `classD0_1`..`classD0_4`, `classDeps_1`..`classDeps_4`, `classDVU_1`..`classDVU_4`,
  `classD2delta_1`..`classD2delta_4`: admissible spectral density classes for
  $\varepsilon$-contamination and $L_2$-neighborhood / strip models.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240v1`), Sections 2–5 (Eqs. (1), (8), (12), (14), (18), and Definitions 3.1–3.2).
No discrepancies occur in core definitions; see `README.md#formalization-notes` for statement
adjustments in Sections 3–5.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section MatrixAlgebra

variable {ι : Type*} [Fintype ι]

/-- Sesquilinear quadratic form
$u^\top M \overline{v} = \sum_{k, l} u_k M_{kl} \overline{v_l}$. -/
@[expose] def quadForm (M : Matrix ι ι ℂ) (u v : ι → ℂ) : ℂ :=
  ∑ k : ι, ∑ l : ι, u k * M k l * star (v l)

lemma quadForm_def (M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    quadForm M u v = ∑ k : ι, ∑ l : ι, u k * M k l * star (v l) := rfl

@[simp]
lemma quadForm_zero_left (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    quadForm M 0 v = 0 := by
  simp [quadForm]

@[simp]
lemma quadForm_zero_right (M : Matrix ι ι ℂ) (u : ι → ℂ) :
    quadForm M u 0 = 0 := by
  simp [quadForm]

@[simp]
lemma quadForm_zero_matrix (u v : ι → ℂ) :
    quadForm (0 : Matrix ι ι ℂ) u v = 0 := by
  simp [quadForm]

lemma quadForm_add_matrix (M₁ M₂ : Matrix ι ι ℂ) (u v : ι → ℂ) :
    quadForm (M₁ + M₂) u v = quadForm M₁ u v + quadForm M₂ u v := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma quadForm_sub_left (M : Matrix ι ι ℂ) (u₁ u₂ v : ι → ℂ) :
    quadForm M (u₁ - u₂) v = quadForm M u₁ v - quadForm M u₂ v := by
  simp only [quadForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma quadForm_sub_right (M : Matrix ι ι ℂ) (u v₁ v₂ : ι → ℂ) :
    quadForm M u (v₁ - v₂) = quadForm M u v₁ - quadForm M u v₂ := by
  simp only [quadForm, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

lemma quadForm_add_left (M : Matrix ι ι ℂ) (u₁ u₂ v : ι → ℂ) :
    quadForm M (u₁ + u₂) v = quadForm M u₁ v + quadForm M u₂ v := by
  simp only [quadForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma quadForm_add_right (M : Matrix ι ι ℂ) (u v₁ v₂ : ι → ℂ) :
    quadForm M u (v₁ + v₂) = quadForm M u v₁ + quadForm M u v₂ := by
  simp only [quadForm, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

lemma quadForm_smul_left (M : Matrix ι ι ℂ) (c : ℂ) (u v : ι → ℂ) :
    quadForm M (c • u) v = c * quadForm M u v := by
  simp only [quadForm, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma quadForm_smul_right (M : Matrix ι ι ℂ) (c : ℂ) (u v : ι → ℂ) :
    quadForm M u (c • v) = star c * quadForm M u v := by
  simp only [quadForm, Pi.smul_apply, smul_eq_mul, star_mul']
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

omit [Fintype ι] in
/-- Rank-one Hermitian outer product matrix $r r^*$ with entries $r_k \overline{r_l}$. -/
@[expose] def rankOneMatrix (r : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun k l ↦ r k * star (r l)

omit [Fintype ι] in
@[simp]
lemma rankOneMatrix_apply (r : ι → ℂ) (k l : ι) :
    rankOneMatrix r k l = r k * star (r l) := rfl

/-- Trace duality $\mathrm{Tr}(\mathrm{rankOneMatrix}(\overline{w}) F) = w^\top F \overline{w}$. -/
theorem trace_rankOneMatrix_star_mul (w : ι → ℂ) (F : Matrix ι ι ℂ) :
    Matrix.trace (rankOneMatrix (star w) * F) = quadForm F w w := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMatrix_apply, Pi.star_apply,
    quadForm, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Matrix trace pairing
$\langle B, F \rangle = \mathrm{Tr}(B^\top F) = \sum_{k, l} B_{kl} F_{kl}$. -/
@[expose] def hsInner (B F : Matrix ι ι ℂ) : ℂ :=
  Matrix.trace (Bᵀ * F)

lemma hsInner_def (B F : Matrix ι ι ℂ) :
    hsInner B F = Matrix.trace (Bᵀ * F) := rfl

@[simp]
lemma hsInner_apply (B F : Matrix ι ι ℂ) :
    hsInner B F = ∑ k : ι, ∑ l : ι, B k l * F k l := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- By definition, $\langle B, F \rangle = \mathrm{Tr}(B^\top F)$. -/
theorem hsInner_eq_trace_transpose_mul (B F : Matrix ι ι ℂ) :
    hsInner B F = Matrix.trace (Bᵀ * F) := rfl

/-- For Hermitian matrices $B, F$, $\langle B, F \rangle$ has zero imaginary part. -/
theorem hsInner_im_eq_zero {B F : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hF : F.IsHermitian) :
    (hsInner B F).im = 0 := by
  have hstar : star (hsInner B F) = hsInner B F := by
    simp only [hsInner_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hBkl : star (B l k) = B k l := hB.apply k l
    have hFkl : star (F l k) = F k l := hF.apply k l
    rw [hBkl, hFkl]
  exact Complex.conj_eq_iff_im.mp hstar

end MatrixAlgebra

section MissingIntervals

/-- The union $S = \bigcup_{l=1}^s [-M_l - N_l, -M_l]$ of missing observation intervals. -/
@[expose] def missingSet {s : ℕ} (M N : Fin s → ℝ) : Set ℝ :=
  ⋃ l : Fin s, Set.Icc (-M l - N l) (-M l)

lemma mem_missingSet_iff {s : ℕ} (M N : Fin s → ℝ) (t : ℝ) :
    t ∈ missingSet M N ↔ ∃ l : Fin s, t ∈ Set.Icc (-M l - N l) (-M l) :=
  Set.mem_iUnion

/-- Sum of interval integrals $\sum_{l=1}^s \int_{-M_l - N_l}^{-M_l} g(t)\,dt$ over $S$. -/
@[expose] noncomputable def missingIntegral {s : ℕ} (M N : Fin s → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) : E :=
  ∑ l : Fin s, ∫ t in (-M l - N l)..(-M l), g t

lemma missingIntegral_def {s : ℕ} (M N : Fin s → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    missingIntegral M N g = ∑ l : Fin s, ∫ t in (-M l - N l)..(-M l), g t := rfl

end MissingIntervals

section SpectralDensities

variable {ι : Type*} [Fintype ι]

/-- A matrix-valued function $F : \mathbb{R} \to \mathrm{Mat}_{\iota \times \iota}(\mathbb{C})$
is a spectral density matrix if its entries are integrable on $\mathbb{R}$ and $F(\lambda)$ is
positive semidefinite for all $\lambda \in \mathbb{R}$. -/
structure IsSpectralDensityMatrix (F : ℝ → Matrix ι ι ℂ) : Prop where
  integrable : ∀ k l : ι, Integrable (fun lam : ℝ ↦ F lam k l)
  posSemidef : ∀ lam : ℝ, (F lam).PosSemidef

/-- A spectral density matrix $F$ is strictly positive definite pointwise on $\mathbb{R}$. -/
structure IsPosDefSpectralDensity (F : ℝ → Matrix ι ι ℂ) : Prop extends
    IsSpectralDensityMatrix F where
  posDef : ∀ lam : ℝ, (F lam).PosDef

omit [Fintype ι] in
/-- Frequency-domain transform $A_s(\lambda) = \sum_{l=1}^s \int_{-M_l - N_l}^{-M_l}
\vec{a}(t) e^{it\lambda}\,dt$. -/
@[expose] noncomputable def functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    (a : ℝ → ι → ℂ) (lam : ℝ) : ι → ℂ :=
  fun k ↦ missingIntegral M N (fun t ↦ a t k * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)))

omit [Fintype ι] in
@[simp]
lemma functionalTransform_apply {s : ℕ} (M N : Fin s → ℝ)
    (a : ℝ → ι → ℂ) (lam : ℝ) (k : ι) :
    functionalTransform M N a lam k =
      missingIntegral M N (fun t ↦ a t k * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ))) := rfl

omit [Fintype ι] in
/-- Residual function $C_s(\lambda) = \sum_{l=1}^s \int_{-M_l - N_l}^{-M_l}
\vec{c}(t) e^{it\lambda}\,dt$ supported in frequency on $S$. -/
@[expose] noncomputable def residualTransform {s : ℕ} (M N : Fin s → ℝ)
    (c : ℝ → ι → ℂ) (lam : ℝ) : ι → ℂ :=
  functionalTransform M N c lam

omit [Fintype ι] in
@[simp]
lemma residualTransform_apply {s : ℕ} (M N : Fin s → ℝ)
    (c : ℝ → ι → ℂ) (lam : ℝ) (k : ι) :
    residualTransform M N c lam k = functionalTransform M N c lam k := rfl

/-- Weighted spectral inner product
$\frac{1}{2\pi}\int_{-\infty}^\infty h_1(\lambda)^\top W(\lambda) \overline{h_2(\lambda)} d\lambda$.
-/
@[expose] noncomputable def spectralWeightedInner (W : ℝ → Matrix ι ι ℂ)
    (h₁ h₂ : ℝ → ι → ℂ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ, quadForm (W lam) (h₁ lam) (h₂ lam)

lemma spectralWeightedInner_def (W : ℝ → Matrix ι ι ℂ) (h₁ h₂ : ℝ → ι → ℂ) :
    spectralWeightedInner W h₁ h₂ =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ, quadForm (W lam) (h₁ lam) (h₂ lam) := rfl

/-- Weighted spectral squared norm
$\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Re}(h(\lambda)^\top W(\lambda) \overline{h(\lambda)})
d\lambda$. -/
@[expose] noncomputable def spectralWeightedNormSq (W : ℝ → Matrix ι ι ℂ) (h : ℝ → ι → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (quadForm (W lam) (h lam) (h lam)).re

lemma spectralWeightedNormSq_def (W : ℝ → Matrix ι ι ℂ) (h : ℝ → ι → ℂ) :
    spectralWeightedNormSq W h =
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (quadForm (W lam) (h lam) (h lam)).re := rfl

/-- Membership $h \in L_2(W)$: measurability and integrability of the weighted quadratic form. -/
def InSpectralL2 (W : ℝ → Matrix ι ι ℂ) (h : ℝ → ι → ℂ) : Prop :=
  (∀ k : ι, Measurable (fun lam : ℝ ↦ h lam k)) ∧
    Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h lam) (h lam)).re)

lemma inSpectralL2_iff (W : ℝ → Matrix ι ι ℂ) (h : ℝ → ι → ℂ) :
    InSpectralL2 W h ↔
      (∀ k : ι, Measurable (fun lam : ℝ ↦ h lam k)) ∧
        Integrable (fun lam : ℝ ↦ (quadForm (W lam) (h lam) (h lam)).re) :=
  Iff.rfl

/-- Subspace $L_2^s(W) \subseteq L_2(W)$ generated in the $W$-weighted norm by
$\{e^{it\lambda}\delta_k : t \in \mathbb{R} \setminus S,\; k \in \iota\}$. -/
def observedSpectralSubspace {s : ℕ} (M N : Fin s → ℝ) (W : ℝ → Matrix ι ι ℂ) :
    Set (ℝ → ι → ℂ) :=
  {h | InSpectralL2 W h ∧
    ∀ (ε : ℝ), 0 < ε → ∃ (n : ℕ) (t : Fin n → ℝ) (k : Fin n → ι) (α : Fin n → ℂ),
      (∀ j : Fin n, t j ∉ missingSet M N) ∧
      spectralWeightedNormSq W
        (fun lam r ↦ h lam r - ∑ j : Fin n, α j *
          Complex.exp (Complex.I * (t j : ℂ) * (lam : ℂ)) *
            (by classical exact if r = k j then 1 else 0)) < ε}

lemma mem_observedSpectralSubspace_iff {s : ℕ} (M N : Fin s → ℝ)
    (W : ℝ → Matrix ι ι ℂ) (h : ℝ → ι → ℂ) :
    h ∈ observedSpectralSubspace M N W ↔
      InSpectralL2 W h ∧
        ∀ (ε : ℝ), 0 < ε → ∃ (n : ℕ) (t : Fin n → ℝ) (k : Fin n → ι) (α : Fin n → ℂ),
          (∀ j : Fin n, t j ∉ missingSet M N) ∧
          spectralWeightedNormSq W
            (fun lam r ↦ h lam r - ∑ j : Fin n, α j *
              Complex.exp (Complex.I * (t j : ℂ) * (lam : ℂ)) *
                (by classical exact if r = k j then 1 else 0)) < ε :=
  Iff.rfl

/-- Mean-square estimation error functional $\Delta(h; F, G)$:
$\Delta(h; F, G) = \frac{1}{2\pi}\int (A_s - h)^\top F \overline{(A_s - h)} d\lambda
+ \frac{1}{2\pi}\int h^\top G \overline{h} d\lambda$. -/
@[expose] noncomputable def mseFunctional (As : ℝ → ι → ℂ) (h : ℝ → ι → ℂ)
    (F G : ℝ → Matrix ι ι ℂ) : ℝ :=
  spectralWeightedNormSq F (fun lam ↦ As lam - h lam) + spectralWeightedNormSq G h

lemma mseFunctional_def (As : ℝ → ι → ℂ) (h : ℝ → ι → ℂ) (F G : ℝ → Matrix ι ι ℂ) :
    mseFunctional As h F G =
      spectralWeightedNormSq F (fun lam ↦ As lam - h lam) + spectralWeightedNormSq G h := rfl

end SpectralDensities

section OperatorsAndMinimality

variable {ι : Type*} [Fintype ι]

/-- Kernel-generated integral operator on $S$:
$(\mathbf{K}_s \mathbf{a})(t) = \frac{1}{2\pi} \sum_{l=1}^s \int_{-M_l - N_l}^{-M_l}
\int_{-\infty}^\infty (\vec{a}(u))^\top K(\lambda) e^{i\lambda(u - t)}\,d\lambda\,du$. -/
@[expose] noncomputable def spectralKernelOp {s : ℕ} (M N : Fin s → ℝ)
    (K : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  fun r ↦ ((2 * Real.pi)⁻¹ : ℂ) * missingIntegral M N (fun u ↦
    ∫ lam : ℝ, (∑ k : ι, a u k * K lam k r) *
      Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)))

@[simp]
lemma spectralKernelOp_apply {s : ℕ} (M N : Fin s → ℝ)
    (K : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) (r : ι) :
    spectralKernelOp M N K a t r =
      ((2 * Real.pi)⁻¹ : ℂ) * missingIntegral M N (fun u ↦
        ∫ lam : ℝ, (∑ k : ι, a u k * K lam k r) *
          Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ))) := rfl

/-- Operator $\mathbf{B}_s$ with kernel $(F(\lambda) + G(\lambda))^{-1}$. -/
@[expose] noncomputable def opB {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  spectralKernelOp M N (fun lam ↦ (F lam + G lam)⁻¹) a t

@[simp]
lemma opB_apply {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) (r : ι) :
    opB M N F G a t r = spectralKernelOp M N (fun lam ↦ (F lam + G lam)⁻¹) a t r := rfl

/-- Operator $\mathbf{R}_s$ with kernel $F(\lambda)(F(\lambda) + G(\lambda))^{-1}$. -/
@[expose] noncomputable def opR {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  spectralKernelOp M N (fun lam ↦ F lam * (F lam + G lam)⁻¹) a t

@[simp]
lemma opR_apply {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) (r : ι) :
    opR M N F G a t r = spectralKernelOp M N (fun lam ↦ F lam * (F lam + G lam)⁻¹) a t r := rfl

/-- Operator $\mathbf{Q}_s$ with kernel $F(\lambda)(F(\lambda) + G(\lambda))^{-1} G(\lambda)$. -/
@[expose] noncomputable def opQ {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) : ι → ℂ :=
  spectralKernelOp M N (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) a t

@[simp]
lemma opQ_apply {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (a : ℝ → ι → ℂ) (t : ℝ) (r : ι) :
    opQ M N F G a t r =
      spectralKernelOp M N (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) a t r := rfl

/-- Inner product $\langle a, b \rangle_{L_2(S)} = \sum_{l=1}^s \int_{-M_l - N_l}^{-M_l}
\sum_k a_k(t) \overline{b_k(t)}\,dt$ on $L_2(S)$. -/
@[expose] noncomputable def missingL2Inner {s : ℕ} (M N : Fin s → ℝ)
    (a b : ℝ → ι → ℂ) : ℂ :=
  missingIntegral M N (fun t ↦ ∑ k : ι, a t k * star (b t k))

lemma missingL2Inner_def {s : ℕ} (M N : Fin s → ℝ) (a b : ℝ → ι → ℂ) :
    missingL2Inner M N a b = missingIntegral M N (fun t ↦ ∑ k : ι, a t k * star (b t k)) := rfl

/-- Minimality condition (`\label{minimal}`): existence of a nontrivial exponential-type transform
$b(\lambda)$ with $\int_{-\infty}^\infty b(\lambda)^\top (F(\lambda) + G(\lambda))^{-1}
\overline{b(\lambda)}\,d\lambda < \infty$. -/
def MinimalityCond {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) : Prop :=
  ∃ α : ℝ → ι → ℂ,
    (∃ lam : ℝ, functionalTransform M N α lam ≠ 0) ∧
    Integrable (fun lam : ℝ ↦
      (quadForm ((F lam + G lam)⁻¹) (functionalTransform M N α lam)
        (functionalTransform M N α lam)).re)

lemma minimalityCond_iff {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) :
    MinimalityCond M N F G ↔
      ∃ α : ℝ → ι → ℂ,
        (∃ lam : ℝ, functionalTransform M N α lam ≠ 0) ∧
        Integrable (fun lam : ℝ ↦
          (quadForm ((F lam + G lam)⁻¹) (functionalTransform M N α lam)
            (functionalTransform M N α lam)).re) :=
  Iff.rfl

/-- Noiseless minimality condition (`\label{minimal1}`) for $F(\lambda)$ alone. -/
def NoiselessMinimalityCond {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) : Prop :=
  MinimalityCond M N F (fun _ ↦ 0)

lemma noiselessMinimalityCond_iff {s : ℕ} (M N : Fin s → ℝ) [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) :
    NoiselessMinimalityCond M N F ↔ MinimalityCond M N F (fun _ ↦ 0) :=
  Iff.rfl

/-- Optimal spectral characteristic $h(F, G)$ (`\label{4}`):
$(h(\lambda))^\top = (A_s(\lambda))^\top F(\lambda)(F(\lambda) + G(\lambda))^{-1} -
(C_s(\lambda))^\top (F(\lambda) + G(\lambda))^{-1}$. -/
@[expose] noncomputable def optimalSpectralChar (As Cs : ℝ → ι → ℂ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (lam : ℝ) : ι → ℂ :=
  fun r ↦ ∑ k : ι,
    (As lam k * (F lam * (F lam + G lam)⁻¹) k r - Cs lam k * (F lam + G lam)⁻¹ k r)

@[simp]
lemma optimalSpectralChar_apply (As Cs : ℝ → ι → ℂ) [DecidableEq ι]
    (F G : ℝ → Matrix ι ι ℂ) (lam : ℝ) (r : ι) :
    optimalSpectralChar As Cs F G lam r =
      ∑ k : ι, (As lam k * (F lam * (F lam + G lam)⁻¹) k r -
        Cs lam k * (F lam + G lam)⁻¹ k r) := rfl

/-- Noiseless optimal spectral characteristic $h(F)$ (`\label{spchar2}`):
$(h(\lambda))^\top = (A_s(\lambda))^\top - (C_s(\lambda))^\top (F(\lambda))^{-1}$. -/
@[expose] noncomputable def noiselessOptimalSpectralChar (As Cs : ℝ → ι → ℂ) [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) (lam : ℝ) : ι → ℂ :=
  fun r ↦ As lam r - ∑ k : ι, Cs lam k * (F lam)⁻¹ k r

@[simp]
lemma noiselessOptimalSpectralChar_apply (As Cs : ℝ → ι → ℂ) [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℂ) (lam : ℝ) (r : ι) :
    noiselessOptimalSpectralChar As Cs F lam r =
      As lam r - ∑ k : ι, Cs lam k * (F lam)⁻¹ k r := rfl

end OperatorsAndMinimality

section MinimaxDefinitions

variable {ι : Type*} [Fintype ι]

/-- Common admissible spectral characteristic class
$H_D = \bigcap_{(F, G) \in D_F \times D_G} L_2^s(F + G)$ (Definition 3.2). -/
def commonAdmissibleSubspace {s : ℕ} (M N : Fin s → ℝ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ)) : Set (ℝ → ι → ℂ) :=
  ⋂ F ∈ DF, ⋂ G ∈ DG, observedSpectralSubspace M N (fun lam ↦ F lam + G lam)

lemma mem_commonAdmissibleSubspace_iff {s : ℕ} (M N : Fin s → ℝ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ)) (h : ℝ → ι → ℂ) :
    h ∈ commonAdmissibleSubspace M N DF DG ↔
      ∀ F ∈ DF, ∀ G ∈ DG, h ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam) := by
  simp [commonAdmissibleSubspace]

/-- Definition 3.1: $(F^0, G^0) \in D_F \times D_G$ are least favorable spectral densities in
$D = D_F \times D_G$ for an estimator family $h_{\mathrm{opt}} : (F, G) \mapsto h(F, G)$ if
$\Delta(h(F, G); F, G) \le \Delta(h(F^0, G^0); F^0, G^0)$ for all $(F, G) \in D_F \times D_G$. -/
def IsLeastFavorable (As : ℝ → ι → ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (F0 G0 : ℝ → Matrix ι ι ℂ) : Prop :=
  F0 ∈ DF ∧ G0 ∈ DG ∧
    ∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As (hOpt F G) F G ≤ mseFunctional As (hOpt F0 G0) F0 G0

lemma isLeastFavorable_iff (As : ℝ → ι → ℂ)
    (hOpt : (ℝ → Matrix ι ι ℂ) → (ℝ → Matrix ι ι ℂ) → (ℝ → ι → ℂ))
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (F0 G0 : ℝ → Matrix ι ι ℂ) :
    IsLeastFavorable As hOpt DF DG F0 G0 ↔
      F0 ∈ DF ∧ G0 ∈ DG ∧
        ∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As (hOpt F G) F G ≤ mseFunctional As (hOpt F0 G0) F0 G0 :=
  Iff.rfl

/-- Definition 3.2: $h^0 \in H_D$ is a minimax-robust spectral characteristic on
$D = D_F \times D_G$ if $\sup_{(F, G) \in D} \Delta(h^0; F, G) \le
\sup_{(F, G) \in D} \Delta(h; F, G)$ for all $h \in H_D$. -/
def IsMinimaxRobust {s : ℕ} (M N : Fin s → ℝ) (As : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ)) (h0 : ℝ → ι → ℂ) : Prop :=
  h0 ∈ commonAdmissibleSubspace M N DF DG ∧
    ∀ h ∈ commonAdmissibleSubspace M N DF DG, ∀ C : ℝ,
      (∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As h F G ≤ C) →
      (∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As h0 F G ≤ C)

lemma isMinimaxRobust_iff {s : ℕ} (M N : Fin s → ℝ) (As : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ)) (h0 : ℝ → ι → ℂ) :
    IsMinimaxRobust M N As DF DG h0 ↔
      h0 ∈ commonAdmissibleSubspace M N DF DG ∧
        ∀ h ∈ commonAdmissibleSubspace M N DF DG, ∀ C : ℝ,
          (∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As h F G ≤ C) →
          (∀ F ∈ DF, ∀ G ∈ DG, mseFunctional As h0 F G ≤ C) :=
  Iff.rfl

/-- Extended-real objective
$\Delta_D(F, G) = -\Delta(h^0; F, G) + \delta((F, G) \mid D_F \times D_G)$
(`-Δ(h^0; F, G)` inside $D_F \times D_G$, `⊤` outside) for subdifferential optimality
(`\label{8}`). -/
@[expose] noncomputable def minimaxObjective (As h0 : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (p : (ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) : EReal := by
  classical
  exact if p.1 ∈ DF ∧ p.2 ∈ DG then ((-mseFunctional As h0 p.1 p.2 : ℝ) : EReal) else ⊤

@[simp]
lemma minimaxObjective_apply (As h0 : ℝ → ι → ℂ)
    (DF DG : Set (ℝ → Matrix ι ι ℂ))
    (p : (ℝ → Matrix ι ι ℂ) × (ℝ → Matrix ι ι ℂ)) :
    minimaxObjective As h0 DF DG p =
      by classical exact if p.1 ∈ DF ∧ p.2 ∈ DG then
        ((-mseFunctional As h0 p.1 p.2 : ℝ) : EReal) else ⊤ := rfl

end MinimaxDefinitions

section AdmissibleClasses

variable {ι : Type*} [Fintype ι]

/-- Admissible class $D_0^1$: spectral densities with prescribed total trace integral
$\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Tr}\,F(\lambda)\,d\lambda = p$. -/
def classD0_1 (p : ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (F lam)).re = p}

@[simp]
lemma mem_classD0_1_iff (p : ℝ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classD0_1 p ↔ IsSpectralDensityMatrix F ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (F lam)).re = p :=
  Iff.rfl

/-- Admissible class $D_\varepsilon^1$: $\varepsilon$-contamination class with trace constraint
$\mathrm{Tr}\,G(\lambda) = (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda) +
\varepsilon\mathrm{Tr}\,W(\lambda)$
and $\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Tr}\,G(\lambda)\,d\lambda = q$. -/
def classDeps_1 (ε q : ℝ) (G1 : ℝ → Matrix ι ι ℂ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
      ∀ lam : ℝ, (Matrix.trace (G lam)).re =
        (1 - ε) * (Matrix.trace (G1 lam)).re + ε * (Matrix.trace (W lam)).re) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (G lam)).re = q}

@[simp]
lemma mem_classDeps_1_iff (ε q : ℝ) (G1 G : ℝ → Matrix ι ι ℂ) :
    G ∈ classDeps_1 ε q G1 ↔ IsSpectralDensityMatrix G ∧
      (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
        ∀ lam : ℝ, (Matrix.trace (G lam)).re =
          (1 - ε) * (Matrix.trace (G1 lam)).re + ε * (Matrix.trace (W lam)).re) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (G lam)).re = q :=
  Iff.rfl

/-- Admissible class $D_0^2$: spectral densities with prescribed diagonal integrals
$\frac{1}{2\pi}\int_{-\infty}^\infty f_{kk}(\lambda)\,d\lambda = p_k$. -/
def classD0_2 (p : ι → ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (F lam k k).re = p k}

omit [Fintype ι] in
@[simp]
lemma mem_classD0_2_iff (p : ι → ℝ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classD0_2 p ↔ IsSpectralDensityMatrix F ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (F lam k k).re = p k :=
  Iff.rfl

/-- Admissible class $D_\varepsilon^2$: diagonal $\varepsilon$-contamination class. -/
def classDeps_2 (ε : ℝ) (q : ι → ℝ) (G1 : ℝ → Matrix ι ι ℂ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
      ∀ lam : ℝ, ∀ k : ι, (G lam k k).re = (1 - ε) * (G1 lam k k).re + ε * (W lam k k).re) ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (G lam k k).re = q k}

omit [Fintype ι] in
@[simp]
lemma mem_classDeps_2_iff (ε : ℝ) (q : ι → ℝ) (G1 G : ℝ → Matrix ι ι ℂ) :
    G ∈ classDeps_2 ε q G1 ↔ IsSpectralDensityMatrix G ∧
      (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
        ∀ lam : ℝ, ∀ k : ι, (G lam k k).re = (1 - ε) * (G1 lam k k).re + ε * (W lam k k).re) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (G lam k k).re = q k :=
  Iff.rfl

/-- Admissible class $D_0^3$: weighted trace inner product constraint
$\frac{1}{2\pi}\int_{-\infty}^\infty \langle B_1, F(\lambda) \rangle\,d\lambda = p$. -/
def classD0_3 (B1 : Matrix ι ι ℂ) (p : ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B1 (F lam)).re = p}

@[simp]
lemma mem_classD0_3_iff (B1 : Matrix ι ι ℂ) (p : ℝ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classD0_3 B1 p ↔ IsSpectralDensityMatrix F ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B1 (F lam)).re = p :=
  Iff.rfl

/-- Admissible class $D_\varepsilon^3$: weighted trace $\varepsilon$-contamination class. -/
def classDeps_3 (ε : ℝ) (B2 : Matrix ι ι ℂ) (q : ℝ) (G1 : ℝ → Matrix ι ι ℂ) :
    Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
      ∀ lam : ℝ, (hsInner B2 (G lam)).re =
        (1 - ε) * (hsInner B2 (G1 lam)).re + ε * (hsInner B2 (W lam)).re) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B2 (G lam)).re = q}

@[simp]
lemma mem_classDeps_3_iff (ε : ℝ) (B2 : Matrix ι ι ℂ) (q : ℝ) (G1 G : ℝ → Matrix ι ι ℂ) :
    G ∈ classDeps_3 ε B2 q G1 ↔ IsSpectralDensityMatrix G ∧
      (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
        ∀ lam : ℝ, (hsInner B2 (G lam)).re =
          (1 - ε) * (hsInner B2 (G1 lam)).re + ε * (hsInner B2 (W lam)).re) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B2 (G lam)).re = q :=
  Iff.rfl

/-- Admissible class $D_0^4$: full matrix integral constraint
$\frac{1}{2\pi}\int_{-\infty}^\infty F(\lambda)\,d\lambda = P$. -/
def classD0_4 (P : Matrix ι ι ℂ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, F lam k l = P k l}

omit [Fintype ι] in
@[simp]
lemma mem_classD0_4_iff (P : Matrix ι ι ℂ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classD0_4 P ↔ IsSpectralDensityMatrix F ∧
      ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, F lam k l = P k l :=
  Iff.rfl

/-- Admissible class $D_\varepsilon^4$: matrix-valued $\varepsilon$-contamination class
$G(\lambda) = (1-\varepsilon) G_1(\lambda) + \varepsilon W(\lambda)$ with
$\frac{1}{2\pi}\int_{-\infty}^\infty G(\lambda)\,d\lambda = Q$. -/
def classDeps_4 (ε : ℝ) (Q : Matrix ι ι ℂ) (G1 : ℝ → Matrix ι ι ℂ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
      ∀ lam : ℝ, G lam = (1 - ε) • G1 lam + ε • W lam) ∧
    ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, G lam k l = Q k l}

omit [Fintype ι] in
@[simp]
lemma mem_classDeps_4_iff (ε : ℝ) (Q : Matrix ι ι ℂ) (G1 G : ℝ → Matrix ι ι ℂ) :
    G ∈ classDeps_4 ε Q G1 ↔ IsSpectralDensityMatrix G ∧
      (∃ W : ℝ → Matrix ι ι ℂ, IsSpectralDensityMatrix W ∧
        ∀ lam : ℝ, G lam = (1 - ε) • G1 lam + ε • W lam) ∧
      ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, G lam k l = Q k l :=
  Iff.rfl

/-- Strip class $(D_V^U)^1$: trace strip
$\mathrm{Tr}\,V(\lambda) \le \mathrm{Tr}\,F(\lambda) \le \mathrm{Tr}\,U(\lambda)$ with
$\frac{1}{2\pi}\int_{-\infty}^\infty \mathrm{Tr}\,F(\lambda)\,d\lambda = p$. -/
def classDVU_1 (V U : ℝ → Matrix ι ι ℂ) (p : ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (∀ lam : ℝ, (Matrix.trace (V lam)).re ≤ (Matrix.trace (F lam)).re ∧
      (Matrix.trace (F lam)).re ≤ (Matrix.trace (U lam)).re) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (F lam)).re = p}

@[simp]
lemma mem_classDVU_1_iff (V U : ℝ → Matrix ι ι ℂ) (p : ℝ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classDVU_1 V U p ↔ IsSpectralDensityMatrix F ∧
      (∀ lam : ℝ, (Matrix.trace (V lam)).re ≤ (Matrix.trace (F lam)).re ∧
        (Matrix.trace (F lam)).re ≤ (Matrix.trace (U lam)).re) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (Matrix.trace (F lam)).re = p :=
  Iff.rfl

/-- $L_2$-neighborhood class $D_{2\delta}^1$:
$\frac{1}{2\pi}\int_{-\infty}^\infty |\mathrm{Tr}(G(\lambda) - G_1(\lambda))|^2\,d\lambda
\le \delta$. -/
def classD2delta_1 (G1 : ℝ → Matrix ι ι ℂ) (δ : ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    Integrable (fun lam : ℝ ↦ ‖Matrix.trace (G lam - G1 lam)‖ ^ 2) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (G lam - G1 lam)‖ ^ 2 ≤ δ}

@[simp]
lemma mem_classD2delta_1_iff (G1 : ℝ → Matrix ι ι ℂ) (δ : ℝ) (G : ℝ → Matrix ι ι ℂ) :
    G ∈ classD2delta_1 G1 δ ↔ IsSpectralDensityMatrix G ∧
      Integrable (fun lam : ℝ ↦ ‖Matrix.trace (G lam - G1 lam)‖ ^ 2) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖Matrix.trace (G lam - G1 lam)‖ ^ 2 ≤ δ :=
  Iff.rfl

/-- Strip class $(D_V^U)^2$: diagonal strip
$v_{kk}(\lambda) \le f_{kk}(\lambda) \le u_{kk}(\lambda)$ with
$\frac{1}{2\pi}\int_{-\infty}^\infty f_{kk}(\lambda)\,d\lambda = p_k$. -/
def classDVU_2 (V U : ℝ → Matrix ι ι ℂ) (p : ι → ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (∀ lam : ℝ, ∀ k : ι, (V lam k k).re ≤ (F lam k k).re ∧ (F lam k k).re ≤ (U lam k k).re) ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (F lam k k).re = p k}

omit [Fintype ι] in
@[simp]
lemma mem_classDVU_2_iff (V U : ℝ → Matrix ι ι ℂ) (p : ι → ℝ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classDVU_2 V U p ↔ IsSpectralDensityMatrix F ∧
      (∀ lam : ℝ, ∀ k : ι, (V lam k k).re ≤ (F lam k k).re ∧ (F lam k k).re ≤ (U lam k k).re) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (F lam k k).re = p k :=
  Iff.rfl

/-- $L_2$-neighborhood class $D_{2\delta}^2$: diagonal $L_2$ balls. -/
def classD2delta_2 (G1 : ℝ → Matrix ι ι ℂ) (δ : ι → ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    ∀ k : ι, Integrable (fun lam : ℝ ↦ ‖G lam k k - G1 lam k k‖ ^ 2) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G lam k k - G1 lam k k‖ ^ 2 ≤ δ k}

omit [Fintype ι] in
@[simp]
lemma mem_classD2delta_2_iff (G1 : ℝ → Matrix ι ι ℂ) (δ : ι → ℝ) (G : ℝ → Matrix ι ι ℂ) :
    G ∈ classD2delta_2 G1 δ ↔ IsSpectralDensityMatrix G ∧
      ∀ k : ι, Integrable (fun lam : ℝ ↦ ‖G lam k k - G1 lam k k‖ ^ 2) ∧
        (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G lam k k - G1 lam k k‖ ^ 2 ≤ δ k :=
  Iff.rfl

/-- Strip class $(D_V^U)^3$: weighted inner product strip
$\langle B_1, V(\lambda)\rangle \le \langle B_1, F(\lambda)\rangle \le
\langle B_1, U(\lambda)\rangle$. -/
def classDVU_3 (B1 : Matrix ι ι ℂ) (V U : ℝ → Matrix ι ι ℂ) (p : ℝ) :
    Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (∀ lam : ℝ, (hsInner B1 (V lam)).re ≤ (hsInner B1 (F lam)).re ∧
      (hsInner B1 (F lam)).re ≤ (hsInner B1 (U lam)).re) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B1 (F lam)).re = p}

@[simp]
lemma mem_classDVU_3_iff (B1 : Matrix ι ι ℂ) (V U : ℝ → Matrix ι ι ℂ) (p : ℝ)
    (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classDVU_3 B1 V U p ↔ IsSpectralDensityMatrix F ∧
      (∀ lam : ℝ, (hsInner B1 (V lam)).re ≤ (hsInner B1 (F lam)).re ∧
        (hsInner B1 (F lam)).re ≤ (hsInner B1 (U lam)).re) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, (hsInner B1 (F lam)).re = p :=
  Iff.rfl

/-- $L_2$-neighborhood class $D_{2\delta}^3$: weighted inner product $L_2$ ball. -/
def classD2delta_3 (B2 : Matrix ι ι ℂ) (G1 : ℝ → Matrix ι ι ℂ) (δ : ℝ) :
    Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    Integrable (fun lam : ℝ ↦ ‖hsInner B2 (G lam - G1 lam)‖ ^ 2) ∧
    (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (G lam - G1 lam)‖ ^ 2 ≤ δ}

@[simp]
lemma mem_classD2delta_3_iff (B2 : Matrix ι ι ℂ) (G1 : ℝ → Matrix ι ι ℂ) (δ : ℝ)
    (G : ℝ → Matrix ι ι ℂ) :
    G ∈ classD2delta_3 B2 G1 δ ↔ IsSpectralDensityMatrix G ∧
      Integrable (fun lam : ℝ ↦ ‖hsInner B2 (G lam - G1 lam)‖ ^ 2) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖hsInner B2 (G lam - G1 lam)‖ ^ 2 ≤ δ :=
  Iff.rfl

/-- Strip class $(D_V^U)^4$: Loewner matrix strip $V(\lambda) \le F(\lambda) \le U(\lambda)$
with $\frac{1}{2\pi}\int_{-\infty}^\infty F(\lambda)\,d\lambda = P$. -/
def classDVU_4 (V U : ℝ → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) : Set (ℝ → Matrix ι ι ℂ) :=
  {F | IsSpectralDensityMatrix F ∧
    (∀ lam : ℝ, (F lam - V lam).PosSemidef ∧ (U lam - F lam).PosSemidef) ∧
    ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, F lam k l = P k l}

omit [Fintype ι] in
@[simp]
lemma mem_classDVU_4_iff (V U : ℝ → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) (F : ℝ → Matrix ι ι ℂ) :
    F ∈ classDVU_4 V U P ↔ IsSpectralDensityMatrix F ∧
      (∀ lam : ℝ, (F lam - V lam).PosSemidef ∧ (U lam - F lam).PosSemidef) ∧
      ∀ k l : ι, (2 * Real.pi)⁻¹ * ∫ lam : ℝ, F lam k l = P k l :=
  Iff.rfl

/-- $L_2$-neighborhood class $D_{2\delta}^4$: entrywise $L_2$ balls. -/
def classD2delta_4 (G1 : ℝ → Matrix ι ι ℂ) (δ : ι → ι → ℝ) : Set (ℝ → Matrix ι ι ℂ) :=
  {G | IsSpectralDensityMatrix G ∧
    ∀ i j : ι, Integrable (fun lam : ℝ ↦ ‖G lam i j - G1 lam i j‖ ^ 2) ∧
      (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G lam i j - G1 lam i j‖ ^ 2 ≤ δ i j}

omit [Fintype ι] in
@[simp]
lemma mem_classD2delta_4_iff (G1 : ℝ → Matrix ι ι ℂ) (δ : ι → ι → ℝ) (G : ℝ → Matrix ι ι ℂ) :
    G ∈ classD2delta_4 G1 δ ↔ IsSpectralDensityMatrix G ∧
      ∀ i j : ι, Integrable (fun lam : ℝ ↦ ‖G lam i j - G1 lam i j‖ ^ 2) ∧
        (2 * Real.pi)⁻¹ * ∫ lam : ℝ, ‖G lam i j - G1 lam i j‖ ^ 2 ≤ δ i j :=
  Iff.rfl

end AdmissibleClasses

end Papers.arxiv_2511_07240
