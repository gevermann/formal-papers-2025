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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2511_07240.HilbertProjection

/-!
# Spectral Characteristics and Integral Operators on the Missing Set

Formalization of the spectral-characteristic representation (`\label{sphar}`), Fubini identities
for the integral operators $\mathbf{R}_s$, $\mathbf{B}_s$, $\mathbf{Q}_s$ (`\label{13}`), the
operator equation (`\label{rivn2}`), and Hermitian inverse commutation identities in Section 2 of
Masyutka, Moklyachuk, and Sidei, *Interpolation Problem for Multidimensional Stationary Processes
with Missing Observations* (`arXiv:2511.07240`, *Stat. Optim. Inf. Comput.* 7 (2019), 118–136).

## Main declarations

* `optimalSpectralChar_iff_residual`: equivalence between $h = \mathrm{optimalSpectralChar}\;A_s\;
  C_s\;F\;G$ and $(C_s(\lambda))^\top = (A_s(\lambda))^\top F(\lambda) - (h(\lambda))^\top
  (F(\lambda) + G(\lambda))$ (`\label{sphar}`).
* `sub_optimalSpectralChar_apply`: decomposition of $A_s(\lambda) - h(\lambda)$.
* `spectralKernelOp_eq_fourier_functionalTransform`, `norm_functionalTransform_le`,
  `continuous_functionalTransform`, `integrable_functionalTransform_mul_kernel`,
  `integrable_quadForm_functionalTransform`: regularity and Fubini representation of
  $\mathbf{K}_s \mathbf{f}$.
* `fourier_optimalSpectralChar_eq_opR_sub_opB`: Fourier inversion identity
  $\frac{1}{2\pi}\int_{-\infty}^\infty h(\lambda)_r e^{-it\lambda}\,d\lambda =
  (\mathbf{R}_s \mathbf{a})(t)_r - (\mathbf{B}_s \mathbf{c})(t)_r$ (`\label{13}`, `\label{rivn2}`).
* `hermitian_inv_of_isUnit`, `hermitian_mul_inv_comm`: Hermitian symmetry of $(F + G)^{-1}$ and
  $F(F + G)^{-1}G = G(F + G)^{-1}F$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 2 (eqs. `\label{sphar}`, `\label{13}`, `\label{rivn2}`).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section SpectralCharacteristicAndOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma intervalIntegral_finset_sum {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  simp only [intervalIntegral]
  rw [integral_finsetSum S fun i hi ↦ (hf i hi).1,
    integral_finsetSum S fun i hi ↦ (hf i hi).2, Finset.sum_sub_distrib]

/-- **Spectral characteristic representation (`\label{sphar}`, eq. 273)**:
when $F(\lambda) + G(\lambda)$ is invertible,
$h(\lambda) = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G\;\lambda$ if and only if
$(C_s(\lambda))^\top = (A_s(\lambda))^\top F(\lambda) -
(h(\lambda))^\top (F(\lambda) + G(\lambda))$.
-/
theorem optimalSpectralChar_iff_residual {As Cs h : ℝ → ι → ℂ}
    {F G : ℝ → Matrix ι ι ℂ} {lam : ℝ} (hFG : IsUnit (F lam + G lam)) :
    h lam = optimalSpectralChar As Cs F G lam ↔
      ∀ r : ι, Cs lam r =
        ∑ k : ι, As lam k * F lam k r - ∑ k : ι, h lam k * (F lam + G lam) k r := by
  have hdet : IsUnit (F lam + G lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hFG
  have hmul_inv : (F lam + G lam) * (F lam + G lam)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul : (F lam + G lam)⁻¹ * (F lam + G lam) = 1 := Matrix.nonsing_inv_mul _ hdet
  constructor
  · intro hh r
    rw [hh]
    simp only [optimalSpectralChar_apply, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
    have h1 : (∑ k : ι, ∑ j : ι, As lam j * (F lam * (F lam + G lam)⁻¹) j k *
        (F lam + G lam) k r) = ∑ j : ι, As lam j * F lam j r := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmat : ((F lam * (F lam + G lam)⁻¹) * (F lam + G lam)) j r = F lam j r := by
        rw [Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
      rw [← hmat, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : (∑ k : ι, ∑ j : ι, Cs lam j * (F lam + G lam)⁻¹ j k * (F lam + G lam) k r) =
        Cs lam r := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hsum : (∑ j : ι, Cs lam j * ((F lam + G lam)⁻¹ * (F lam + G lam)) j r) = Cs lam r := by
        rw [hinv_mul]; simp [Matrix.one_apply]
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2]; ring
  · intro hCs
    ext r
    rw [optimalSpectralChar_apply]
    have hsum : (∑ j : ι, Cs lam j * (F lam + G lam)⁻¹ j r) =
        ∑ j : ι, (∑ k : ι, As lam k * F lam k j - ∑ k : ι, h lam k * (F lam + G lam) k j) *
          (F lam + G lam)⁻¹ j r :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hCs j]
    simp only [sub_mul, Finset.sum_sub_distrib] at hsum
    have h1 : (∑ j : ι, (∑ k : ι, As lam k * F lam k j) * (F lam + G lam)⁻¹ j r) =
        ∑ k : ι, As lam k * (F lam * (F lam + G lam)⁻¹) k r := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j : ι, (∑ k : ι, h lam k * (F lam + G lam) k j) * (F lam + G lam)⁻¹ j r) =
        h lam r := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hdiag : (∑ k : ι, h lam k * ((F lam + G lam) * (F lam + G lam)⁻¹) k r) = h lam r := by
        rw [hmul_inv]; simp [Matrix.one_apply]
      rw [← hdiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2] at hsum
    simp only [Finset.sum_sub_distrib]
    rw [hsum]; ring

/-- Decomposition of $A_s(\lambda) - h(\lambda)$ for
$h = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G$:
$(A_s(\lambda) - h(\lambda))^\top = (A_s(\lambda))^\top G(\lambda)(F(\lambda) + G(\lambda))^{-1} +
(C_s(\lambda))^\top (F(\lambda) + G(\lambda))^{-1}$. -/
theorem sub_optimalSpectralChar_apply {As Cs : ℝ → ι → ℂ}
    {F G : ℝ → Matrix ι ι ℂ} {lam : ℝ} (hFG : IsUnit (F lam + G lam)) (r : ι) :
    As lam r - optimalSpectralChar As Cs F G lam r =
      ∑ k : ι, (As lam k * (G lam * (F lam + G lam)⁻¹) k r +
        Cs lam k * (F lam + G lam)⁻¹ k r) := by
  have hdet : IsUnit (F lam + G lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hFG
  have hmul_inv : (F lam + G lam) * (F lam + G lam)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hsplit : F lam * (F lam + G lam)⁻¹ + G lam * (F lam + G lam)⁻¹ = 1 := by
    rw [← Matrix.add_mul, hmul_inv]
  have hAs : As lam r = ∑ k : ι, As lam k * (1 : Matrix ι ι ℂ) k r := by
    simp [Matrix.one_apply]
  rw [hAs, ← hsplit, optimalSpectralChar_apply]
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

omit [DecidableEq ι] in
/-- **Fubini kernel-operator identity**: for any matrix kernel $K(\lambda)$ and function $f(u)$
supported on $S$,
$(\mathbf{K}_s \mathbf{f})(t)_r = \frac{1}{2\pi}\int_{-\infty}^\infty
\left(\sum_{k} (\mathrm{functionalTransform}\;M\;N\;f\;\lambda)_k K(\lambda)_{kr}\right)
e^{-it\lambda}\,d\lambda$. -/
theorem spectralKernelOp_eq_fourier_functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    (K : ℝ → Matrix ι ι ℂ) (f : ℝ → ι → ℂ)
    (hf_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ f u k) volume (-M l - N l) (-M l))
    (hK_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ K lam k r))
    (t : ℝ) (r : ι) :
    spectralKernelOp M N K f t r =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, functionalTransform M N f lam k * K lam k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
  rw [spectralKernelOp_apply, missingIntegral_def]
  congr 1
  have hexp_split : ∀ (u lam : ℝ),
      Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (u : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := fun u lam ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hprod_sum_int : ∀ l : Fin s,
      Integrable (Function.uncurry fun (u lam : ℝ) ↦
        (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)))
        ((volume.restrict (Set.uIoc (-M l - N l) (-M l))).prod volume) := by
    intro l
    have heq : (Function.uncurry fun (u lam : ℝ) ↦
        (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ))) =
        fun p : ℝ × ℝ ↦ ∑ k : ι,
          (f p.1 k * K p.2 k r) * Complex.exp (Complex.I * (p.2 : ℂ) * ((p.1 - t : ℝ) : ℂ)) := by
      ext p; simp [Function.uncurry, Finset.sum_mul]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hbase := (intervalIntegrable_iff.mp (hf_int l k)).mul_prod (hK_int k r)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.2 : ℂ) * ((p.1 - t : ℝ) : ℂ)))
        ((volume.restrict (Set.uIoc (-M l - N l) (-M l))).prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.2 : ℂ) * ((p.1 - t : ℝ) : ℂ))).aestronglyMeasurable
    refine (hbase.bdd_mul (c := 1) hmeas (Filter.Eventually.of_forall fun p ↦ ?_)).congr
      (Filter.Eventually.of_forall fun p ↦ mul_comm _ _)
    have hexp_re : Complex.I * (p.2 : ℂ) * ((p.1 - t : ℝ) : ℂ) =
        ((p.2 * (p.1 - t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp_re, Complex.norm_exp_ofReal_mul_I]
  have hint_lam_l : ∀ l : Fin s,
      Integrable (fun lam : ℝ ↦ ∫ u in (-M l - N l)..(-M l),
        (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)))
        volume := by
    intro l
    rcases le_total (-M l - N l) (-M l) with hle | hle
    · have heq : (fun lam : ℝ ↦ ∫ u in (-M l - N l)..(-M l),
          (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ))) =
          fun lam : ℝ ↦ ∫ u, Function.uncurry (fun (u lam : ℝ) ↦
            (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)))
              (u, lam) ∂(volume.restrict (Set.uIoc (-M l - N l) (-M l))) := by
        funext lam; rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; rfl
      rw [heq]; exact (hprod_sum_int l).integral_prod_right
    · have heq : (fun lam : ℝ ↦ ∫ u in (-M l - N l)..(-M l),
          (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ))) =
          fun lam : ℝ ↦ -∫ u, Function.uncurry (fun (u lam : ℝ) ↦
            (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)))
              (u, lam) ∂(volume.restrict (Set.uIoc (-M l - N l) (-M l))) := by
        funext lam
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle, Set.uIoc_of_ge hle]
        rfl
      rw [heq]; exact (hprod_sum_int l).integral_prod_right.neg
  simp_rw [fun l ↦ intervalIntegral_integral_swap (hprod_sum_int l)]
  rw [← integral_finsetSum Finset.univ fun l _ ↦ hint_lam_l l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  have hinner_l : ∀ l : Fin s,
      (∫ u in (-M l - N l)..(-M l),
        (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ))) =
      ∑ k : ι, (∫ u in (-M l - N l)..(-M l),
        f u k * Complex.exp (Complex.I * (u : ℂ) * (lam : ℂ))) *
        K lam k r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
    intro l
    have hpt : ∀ u : ℝ,
        (∑ k : ι, f u k * K lam k r) * Complex.exp (Complex.I * (lam : ℂ) * ((u - t : ℝ) : ℂ)) =
        ∑ k : ι, (f u k * Complex.exp (Complex.I * (u : ℂ) * (lam : ℂ))) *
          (K lam k r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := fun u ↦ by
      rw [hexp_split, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum Finset.univ _ fun k _ ↦
      ((hf_int l k).mul_continuousOn (by fun_prop)).mul_const _]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_mul_const, ← mul_assoc]
  simp_rw [hinner_l]
  rw [Finset.sum_comm]
  simp only [functionalTransform_apply, missingIntegral_def, Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform norm bound $|(\mathrm{functionalTransform}\;M\;N\;f\;\lambda)_k| \le
\sum_{l=1}^s \int_{I_l} \|f(u)_k\|\,du$. -/
theorem norm_functionalTransform_le {s : ℕ} (M N : Fin s → ℝ)
    (f : ℝ → ι → ℂ) (lam : ℝ) (k : ι) :
    ‖functionalTransform M N f lam k‖ ≤
      ∑ l : Fin s, ∫ u in Set.uIoc (-M l - N l) (-M l), ‖f u k‖ := by
  simp only [functionalTransform_apply, missingIntegral_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans_eq ?_
  refine setIntegral_congr_fun measurableSet_uIoc fun u _ ↦ ?_
  have hexp : Complex.I * (u : ℂ) * (lam : ℂ) = ((u * lam : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- Continuity of $\lambda \mapsto (\mathrm{functionalTransform}\;M\;N\;f\;\lambda)_k$. -/
theorem continuous_functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    (f : ℝ → ι → ℂ)
    (hf_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ f u k) volume (-M l - N l) (-M l))
    (k : ι) :
    Continuous (fun lam : ℝ ↦ functionalTransform M N f lam k) := by
  simp only [functionalTransform_apply, missingIntegral_def, intervalIntegral]
  refine continuous_finsetSum Finset.univ fun l _ ↦ Continuous.sub ?_ ?_
  · refine continuous_of_dominated (bound := fun u : ℝ ↦ ‖f u k‖) ?_ ?_ (hf_int l k).1.norm ?_
    · intro lam
      exact (hf_int l k).1.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (Complex.I * (u : ℂ) * (lam : ℂ))).aestronglyMeasurable
    · intro lam
      filter_upwards with u
      have hexp : Complex.I * (u : ℂ) * (lam : ℂ) = ((u * lam : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    · exact Filter.Eventually.of_forall fun u ↦ by fun_prop
  · refine continuous_of_dominated (bound := fun u : ℝ ↦ ‖f u k‖) ?_ ?_ (hf_int l k).2.norm ?_
    · intro lam
      exact (hf_int l k).2.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (Complex.I * (u : ℂ) * (lam : ℂ))).aestronglyMeasurable
    · intro lam
      filter_upwards with u
      have hexp : Complex.I * (u : ℂ) * (lam : ℂ) = ((u * lam : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    · exact Filter.Eventually.of_forall fun u ↦ by fun_prop

omit [Fintype ι] [DecidableEq ι] in
/-- Integrability of `(functionalTransform M N f lam k) * g lam` when `g` is integrable. -/
theorem integrable_functionalTransform_mul_kernel {s : ℕ} (M N : Fin s → ℝ)
    (f : ℝ → ι → ℂ)
    (hf_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ f u k) volume (-M l - N l) (-M l))
    (g : ℝ → ℂ) (hg_int : Integrable g) (k : ι) :
    Integrable (fun lam : ℝ ↦ functionalTransform M N f lam k * g lam) :=
  hg_int.bdd_mul
    (c := ∑ l : Fin s, ∫ u in Set.uIoc (-M l - N l) (-M l), ‖f u k‖)
    (continuous_functionalTransform M N f hf_int k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun lam ↦ norm_functionalTransform_le M N f lam k)

omit [DecidableEq ι] in
/-- Integrability of `quadForm (K lam) (functionalTransform M N u lam)
(functionalTransform M N u lam)` when `K` has integrable entries and `u` is interval-integrable
on $S$. -/
theorem integrable_quadForm_functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    (K : ℝ → Matrix ι ι ℂ) (hK_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ K lam k r))
    (u : ℝ → ι → ℂ)
    (hu_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun t : ℝ ↦ u t k) volume (-M l - N l) (-M l)) :
    Integrable (fun lam : ℝ ↦ quadForm (K lam) (functionalTransform M N u lam)
      (functionalTransform M N u lam)) := by
  simp only [quadForm_def]
  refine integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ ?_
  have hmul : Integrable (fun lam : ℝ ↦
      (functionalTransform M N u lam k * star (functionalTransform M N u lam r)) *
        K lam k r) := by
    refine (hK_int k r).bdd_mul
      (c := (∑ l : Fin s, ∫ τ in Set.uIoc (-M l - N l) (-M l), ‖u τ k‖) *
        (∑ l : Fin s, ∫ τ in Set.uIoc (-M l - N l) (-M l), ‖u τ r‖))
      (((continuous_functionalTransform M N u hu_int k).mul
        (continuous_functionalTransform M N u hu_int r).star).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun lam ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_functionalTransform_le M N u lam k)
      (norm_functionalTransform_le M N u lam r) (norm_nonneg _)
      (Finset.sum_nonneg fun l _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  refine hmul.congr (Filter.Eventually.of_forall fun lam ↦ by ring)

/-- **Integral operator equation (`\label{13}` & `\label{rivn2}`, eqs. 280 & 294)**:
for $h = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G$ with
$A_s = \mathrm{functionalTransform}\;M\;N\;a$ and $C_s = \mathrm{residualTransform}\;M\;N\;c$,
$\frac{1}{2\pi}\int_{-\infty}^\infty h(\lambda)_r e^{-it\lambda}\,d\lambda =
(\mathbf{R}_s \mathbf{a})(t)_r - (\mathbf{B}_s \mathbf{c})(t)_r$. -/
theorem fourier_optimalSpectralChar_eq_opR_sub_opB {s : ℕ} (M N : Fin s → ℝ)
    {F G : ℝ → Matrix ι ι ℂ} (a c : ℝ → ι → ℂ)
    (ha_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ a u k) volume (-M l - N l) (-M l))
    (hc_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ c u k) volume (-M l - N l) (-M l))
    (hR_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam * (F lam + G lam)⁻¹) k r))
    (hB_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam + G lam)⁻¹ k r))
    (t : ℝ) (r : ι) :
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G lam r *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) =
      opR M N F G a t r - opB M N F G c t r := by
  have h1 := spectralKernelOp_eq_fourier_functionalTransform M N
    (fun lam ↦ F lam * (F lam + G lam)⁻¹) a ha_int hR_int t r
  have h2 := spectralKernelOp_eq_fourier_functionalTransform M N
    (fun lam ↦ (F lam + G lam)⁻¹) c hc_int hB_int t r
  rw [opR_apply, opB_apply, h1, h2, ← mul_sub]
  have hint_a : Integrable (fun lam : ℝ ↦
      (∑ k : ι, functionalTransform M N a lam k * (F lam * (F lam + G lam)⁻¹) k r) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := by
    have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) volume :=
      (by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))).aestronglyMeasurable
    refine ((integrable_finsetSum Finset.univ fun k _ ↦
      integrable_functionalTransform_mul_kernel M N a ha_int _ (hR_int k r) k).bdd_mul
      (c := 1) hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)).congr
      (Filter.Eventually.of_forall fun lam ↦ mul_comm _ _)
    have hexp : -Complex.I * (t : ℂ) * (lam : ℂ) = ((-t * lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hint_c : Integrable (fun lam : ℝ ↦
      (∑ k : ι, functionalTransform M N c lam k * (F lam + G lam)⁻¹ k r) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := by
    have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) volume :=
      (by fun_prop : Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))).aestronglyMeasurable
    refine ((integrable_finsetSum Finset.univ fun k _ ↦
      integrable_functionalTransform_mul_kernel M N c hc_int _ (hB_int k r) k).bdd_mul
      (c := 1) hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)).congr
      (Filter.Eventually.of_forall fun lam ↦ mul_comm _ _)
    have hexp : -Complex.I * (t : ℂ) * (lam : ℂ) = ((-t * lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hint_a hint_c]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  simp only [optimalSpectralChar_apply, residualTransform_apply, Finset.sum_sub_distrib, sub_mul]

/-- The inverse of an invertible Hermitian matrix is Hermitian. -/
theorem hermitian_inv_of_isUnit {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (hU : IsUnit M) :
    M⁻¹.IsHermitian := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hU
  have h1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hct : M⁻¹ᴴ * M = 1 := by
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul, hM.eq] using this
  calc
    M⁻¹ᴴ = M⁻¹ᴴ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ᴴ * (M * M⁻¹) := by rw [h1]
    _ = (M⁻¹ᴴ * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * M⁻¹ := by rw [hct]
    _ = M⁻¹ := Matrix.one_mul _

/-- For Hermitian $F, G$ with $F + G$ invertible, $F(F+G)^{-1}G = G(F+G)^{-1}F$ is Hermitian. -/
theorem hermitian_mul_inv_comm {F G : Matrix ι ι ℂ}
    (hF : F.IsHermitian) (hG : G.IsHermitian) (hFG : IsUnit (F + G)) :
    F * (F + G)⁻¹ * G = G * (F + G)⁻¹ * F ∧ (F * (F + G)⁻¹ * G).IsHermitian := by
  set P : Matrix ι ι ℂ := (F + G)⁻¹
  have hP_herm : P.IsHermitian := hermitian_inv_of_isUnit (hF.add hG) hFG
  have hdet : IsUnit (F + G).det := (Matrix.isUnit_iff_isUnit_det _).mp hFG
  have hmul1 : (F + G) * P = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul2 : P * (F + G) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hGP : G * P = 1 - F * P := eq_sub_of_add_eq' (by rwa [Matrix.add_mul] at hmul1)
  have hPG : P * G = 1 - P * F := eq_sub_of_add_eq' (by rwa [Matrix.mul_add] at hmul2)
  have hcomm : F * P * G = G * P * F := by
    calc
      F * P * G = F * (P * G) := Matrix.mul_assoc _ _ _
      _ = F * (1 - P * F) := by rw [hPG]
      _ = F - F * (P * F) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = F - (F * P) * F := by rw [Matrix.mul_assoc]
      _ = (1 - F * P) * F := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (G * P) * F := by rw [← hGP]
  refine ⟨hcomm, ?_⟩
  change (F * P * G)ᴴ = F * P * G
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.eq, hG.eq, hP_herm.eq,
    ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]

end SpectralCharacteristicAndOperators

end Papers.arxiv_2511_07240
