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

public import Papers.arxiv_2511_07240.SpectralOperators

/-!
# Exact Mean-Square Error and Optimal Interpolation Theorems (Section 2)

Formalization of the exact mean-square error formula (`\label{55}`), Theorem 2.1 (`\label{t1}`)
for noisy observations $F + G$, the noiseless specialization (`\label{spchar2}`, `\label{rivn}`),
and Theorem 2.2 (`\label{t2}`) for noiseless observations ($G = 0$) in Section 2 of Masyutka,
Moklyachuk, and Sidei, *Interpolation Problem for Multidimensional Stationary Processes with Missing
Observations* (`arXiv:2511.07240`, *Stat. Optim. Inf. Comput.* 7 (2019), 118–136).

## Main declarations

* `pointwise_mse_optimalSpectralChar`: pointwise quadratic cancellation identity for
  $(A_s - h)^\top F \overline{(A_s - h)} + h^\top G \overline{h}$.
* `spectralWeightedInner_functionalTransform`, `inSpectralL2_functionalTransform`: Fubini adjoint
  identity $\langle A_s(u), A_s(v) \rangle_{L_2(K)} = \langle \mathbf{K}_s u, v \rangle_{L_2(S)}$
  and $L_2(F)$ membership of $A_s = \mathrm{functionalTransform}\;M\;N\;a$.
* `mseFunctional_optimalSpectralChar_eq_inner`: exact mean-square error formula (`\label{55}`).
* `theorem_t1`: Theorem 2.1 (`\label{t1}`), optimality and MSE of `optimalSpectralChar`.
* `optimalSpectralChar_zero_noise`, `fourier_noiselessOptimalSpectralChar_eq_sub_opB`,
  `theorem_t2`: noiseless specialization (`\label{spchar2}`, `\label{rivn}`) and Theorem 2.2
  (`\label{t2}`, `\label{6}`).

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 2 (eqs. `\label{55}`, `\label{spchar2}`, `\label{rivn}`, `\label{6}`,
and Theorems `\label{t1}` and `\label{t2}`).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section ExactMSEAndMainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma intervalIntegral_finset_sum' {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  simp only [intervalIntegral]
  rw [integral_finsetSum S fun i hi ↦ (hf i hi).1,
    integral_finsetSum S fun i hi ↦ (hf i hi).2, Finset.sum_sub_distrib]

/-- **Pointwise MSE quadratic cancellation identity** (lines 308–311):
for Hermitian $F, G$ with $F + G$ invertible and $h = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G$,
$(A_s - h)^\top F \overline{(A_s - h)} + h^\top G \overline{h} =
C_s^\top (F + G)^{-1} \overline{C_s} + A_s^\top F(F + G)^{-1} G \overline{A_s}$. -/
theorem pointwise_mse_optimalSpectralChar {As Cs : ℝ → ι → ℂ}
    {F G : ℝ → Matrix ι ι ℂ} {lam : ℝ}
    (hF : (F lam).IsHermitian) (hG : (G lam).IsHermitian) (hFG : IsUnit (F lam + G lam)) :
    quadForm (F lam) (As lam - optimalSpectralChar As Cs F G lam)
        (As lam - optimalSpectralChar As Cs F G lam) +
      quadForm (G lam) (optimalSpectralChar As Cs F G lam)
        (optimalSpectralChar As Cs F G lam) =
      quadForm ((F lam + G lam)⁻¹) (Cs lam) (Cs lam) +
        quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (As lam) (As lam) := by
  set P : Matrix ι ι ℂ := (F lam + G lam)⁻¹
  have hP_herm : P.IsHermitian := hermitian_inv_of_isUnit (hF.add hG) hFG
  obtain ⟨hcomm, _⟩ := hermitian_mul_inv_comm hF hG hFG
  have hdet : IsUnit (F lam + G lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hFG
  have hmul1 : (F lam + G lam) * P = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul2 : P * (F lam + G lam) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hGP : G lam * P = 1 - F lam * P := eq_sub_of_add_eq' (by rwa [Matrix.add_mul] at hmul1)
  have hPG : P * G lam = 1 - P * F lam := eq_sub_of_add_eq' (by rwa [Matrix.mul_add] at hmul2)
  have hh_vec : optimalSpectralChar As Cs F G lam =
      vecMulRow (As lam) (F lam * P) - vecMulRow (Cs lam) P := by
    ext r; simp [optimalSpectralChar_apply, vecMulRow_apply, Finset.sum_sub_distrib, P]
  have hAsh_vec : As lam - optimalSpectralChar As Cs F G lam =
      vecMulRow (As lam) (G lam * P) + vecMulRow (Cs lam) P := by
    ext r
    rw [Pi.sub_apply, sub_optimalSpectralChar_apply hFG r]
    simp [vecMulRow_apply, Finset.sum_add_distrib, P]
  rw [hAsh_vec, hh_vec,
    quadForm_add_left, quadForm_add_right, quadForm_add_right,
    quadForm_sub_left, quadForm_sub_right, quadForm_sub_right,
    quadForm_vecMulRow, quadForm_vecMulRow, quadForm_vecMulRow, quadForm_vecMulRow,
    quadForm_vecMulRow, quadForm_vecMulRow, quadForm_vecMulRow, quadForm_vecMulRow]
  have hGP_ct : (G lam * P)ᴴ = P * G lam := by
    rw [Matrix.conjTranspose_mul, hG.eq, hP_herm.eq]
  have hFP_ct : (F lam * P)ᴴ = P * F lam := by
    rw [Matrix.conjTranspose_mul, hF.eq, hP_herm.eq]
  rw [hGP_ct, hFP_ct, hP_herm.eq]
  have hcross1 : G lam * P * F lam * P = F lam * P * G lam * P := by rw [hcomm]
  have hcross2 : P * F lam * (P * G lam) = P * G lam * (P * F lam) := by
    calc
      P * F lam * (P * G lam) = P * (F lam * P * G lam) := by simp [Matrix.mul_assoc]
      _ = P * (G lam * P * F lam) := by rw [hcomm]
      _ = P * G lam * (P * F lam) := by simp [Matrix.mul_assoc]
  have hCC : P * F lam * P + P * G lam * P = P := by
    calc
      P * F lam * P + P * G lam * P = (P * (F lam + G lam)) * P := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = P := by rw [hmul2, Matrix.one_mul]
  have hAA : G lam * P * F lam * (P * G lam) + F lam * P * G lam * (P * F lam) =
      F lam * P * G lam := by
    have hterm1 : G lam * P * F lam * (P * G lam) =
        F lam - F lam * P * F lam - F lam * P * F lam + F lam * P * F lam * P * F lam := by
      rw [hGP, hPG]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hterm2 : F lam * P * G lam * (P * F lam) =
        F lam * P * F lam - F lam * P * F lam * P * F lam := by
      have hG_eq : G lam = (F lam + G lam) - F lam := (add_sub_cancel_left _ _).symm
      calc
        F lam * P * G lam * (P * F lam)
          = F lam * P * ((F lam + G lam) - F lam) * (P * F lam) := by nth_rw 1 [hG_eq]
        _ = F lam * (P * (F lam + G lam)) * (P * F lam) -
              F lam * P * F lam * (P * F lam) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = F lam * P * F lam - F lam * P * F lam * P * F lam := by
            rw [hmul2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hFPG : F lam * P * G lam = F lam - F lam * P * F lam := by
      calc
        F lam * P * G lam = F lam * (P * G lam) := Matrix.mul_assoc _ _ _
        _ = F lam * (1 - P * F lam) := by rw [hPG]
        _ = F lam - F lam * P * F lam := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [hterm1, hterm2, hFPG]; abel
  rw [hcross1, hcross2]
  have hcombine_CC : quadForm (P * F lam * P) (Cs lam) (Cs lam) +
      quadForm (P * G lam * P) (Cs lam) (Cs lam) = quadForm P (Cs lam) (Cs lam) := by
    rw [← quadForm_add_matrix, hCC]
  have hcombine_AA : quadForm (G lam * P * F lam * (P * G lam)) (As lam) (As lam) +
      quadForm (F lam * P * G lam * (P * F lam)) (As lam) (As lam) =
      quadForm (F lam * P * G lam) (As lam) (As lam) := by
    rw [← quadForm_add_matrix, hAA]
  linear_combination hcombine_CC + hcombine_AA

omit [DecidableEq ι] in
/-- **Inner-product Fubini identity**:
$\langle A_s(u), A_s(v) \rangle_{L_2(K)} = \langle \mathbf{K}_s u, v \rangle_{L_2(S)}$. -/
theorem spectralWeightedInner_functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    (K : ℝ → Matrix ι ι ℂ) (u v : ℝ → ι → ℂ)
    (hu_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun t : ℝ ↦ u t k) volume (-M l - N l) (-M l))
    (hv_int : ∀ l : Fin s, ∀ r : ι,
      IntervalIntegrable (fun t : ℝ ↦ v t r) volume (-M l - N l) (-M l))
    (hK_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ K lam k r)) :
    spectralWeightedInner K (functionalTransform M N u) (functionalTransform M N v) =
      missingL2Inner M N (spectralKernelOp M N K u) v := by
  rw [spectralWeightedInner_def, missingL2Inner_def, missingIntegral_def]
  have hstar_v : ∀ (lam : ℝ) (r : ι),
      star (functionalTransform M N v lam r) =
        ∑ l : Fin s, ∫ t in (-M l - N l)..(-M l),
          star (v t r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
    intro lam r
    simp only [functionalTransform_apply, missingIntegral_def, star_sum, intervalIntegral]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_sub]
    change (starL' ℝ : ℂ ≃L[ℝ] ℂ)
          (∫ t in Set.Ioc (-M l - N l) (-M l),
            v t r * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ))) -
        (starL' ℝ : ℂ ≃L[ℝ] ℂ)
          (∫ t in Set.Ioc (-M l) (-M l - N l),
            v t r * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ))) = _
    rw [← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm,
      ← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_ <;>
      · change star (v t r * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ))) = _
        rw [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]
  have hprod_int : ∀ (l : Fin s) (r : ι),
      Integrable (Function.uncurry fun (t lam : ℝ) ↦
        ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r))
        ((volume.restrict (Set.uIoc (-M l - N l) (-M l))).prod volume) := by
    intro l r
    have hvr : Integrable (fun t : ℝ ↦ star (v t r))
        (volume.restrict (Set.uIoc (-M l - N l) (-M l))) :=
      (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp
        (intervalIntegrable_iff.mp (hv_int l r))
    have hlam_int : Integrable (fun lam : ℝ ↦
        ∑ k : ι, functionalTransform M N u lam k * K lam k r) volume :=
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_functionalTransform_mul_kernel M N u hu_int _ (hK_int k r) k
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))
        ((volume.restrict (Set.uIoc (-M l - N l) (-M l))).prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable
    refine ((hvr.mul_prod hlam_int).bdd_mul (c := 1) hmeas
      (Filter.Eventually.of_forall fun p ↦ ?_)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [Function.uncurry]; ring)
    have hexp : -Complex.I * (p.1 : ℂ) * (p.2 : ℂ) = ((-p.1 * p.2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hint_lam_lr : ∀ (l : Fin s) (r : ι),
      Integrable (fun lam : ℝ ↦ ∫ t in (-M l - N l)..(-M l),
        ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r)) volume := by
    intro l r
    rcases le_total (-M l - N l) (-M l) with hle | hle
    · have heq : (fun lam : ℝ ↦ ∫ t in (-M l - N l)..(-M l),
          ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
            Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r)) =
          fun lam : ℝ ↦ ∫ t, Function.uncurry (fun (t lam : ℝ) ↦
            ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
              Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r)) (t, lam)
            ∂(volume.restrict (Set.uIoc (-M l - N l) (-M l))) := by
        funext lam; rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]; rfl
      rw [heq]; exact (hprod_int l r).integral_prod_right
    · have heq : (fun lam : ℝ ↦ ∫ t in (-M l - N l)..(-M l),
          ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
            Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r)) =
          fun lam : ℝ ↦ -∫ t, Function.uncurry (fun (t lam : ℝ) ↦
            ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
              Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r)) (t, lam)
            ∂(volume.restrict (Set.uIoc (-M l - N l) (-M l))) := by
        funext lam
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle, Set.uIoc_of_ge hle]
        rfl
      rw [heq]; exact (hprod_int l r).integral_prod_right.neg
  have hrewrite : (∫ lam : ℝ,
      quadForm (K lam) (functionalTransform M N u lam) (functionalTransform M N v lam)) =
      ∑ l : Fin s, ∑ r : ι, ∫ t in (-M l - N l)..(-M l),
        (∫ lam : ℝ, (∑ k : ι, functionalTransform M N u lam k * K lam k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r) := by
    have hpt : (fun lam : ℝ ↦
        quadForm (K lam) (functionalTransform M N u lam) (functionalTransform M N v lam)) =
        fun lam : ℝ ↦ ∑ l : Fin s, ∑ r : ι, ∫ t in (-M l - N l)..(-M l),
          ((∑ k : ι, functionalTransform M N u lam k * K lam k r) *
            Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * star (v t r) := by
      funext lam
      simp only [quadForm_def, hstar_v, Finset.mul_sum]
      have hswap1 : ∀ k : ι,
          (∑ r : ι, ∑ l : Fin s, (functionalTransform M N u lam k * K lam k r) *
            ∫ t in (-M l - N l)..(-M l),
              star (v t r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) =
          ∑ l : Fin s, ∑ r : ι, (functionalTransform M N u lam k * K lam k r) *
            ∫ t in (-M l - N l)..(-M l),
              star (v t r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral_finset_sum' Finset.univ]
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · intro k _
        have hv_star : IntervalIntegrable (fun t : ℝ ↦ star (v t r)) volume (-M l - N l) (-M l) :=
          ⟨(starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp (hv_int l r).1,
           (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp (hv_int l r).2⟩
        exact (hv_star.mul_continuousOn (by fun_prop)).const_mul _
    rw [hpt, integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ hint_lam_lr l r]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun r _ ↦ hint_lam_lr l r]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← intervalIntegral_integral_swap (hprod_int l r)]
    exact intervalIntegral.integral_congr fun t _ ↦ integral_mul_const _ _
  rw [hrewrite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finset_sum' Finset.univ]
  · simp only [← Finset.mul_sum]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [spectralKernelOp_eq_fourier_functionalTransform M N K u hu_int hK_int t r]; ring
  · intro r _
    have hlam_cont : Continuous (fun t : ℝ ↦
        ∫ lam : ℝ, (∑ k : ι, functionalTransform M N u lam k * K lam k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := by
      have hlam_int : Integrable (fun lam : ℝ ↦
          ∑ k : ι, functionalTransform M N u lam k * K lam k r) volume :=
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_functionalTransform_mul_kernel M N u hu_int _ (hK_int k r) k
      refine continuous_of_dominated
        (bound := fun lam : ℝ ↦ ‖∑ k : ι, functionalTransform M N u lam k * K lam k r‖)
        ?_ ?_ hlam_int.norm ?_
      · intro t
        exact hlam_int.aestronglyMeasurable.mul
          (by fun_prop : Continuous fun lam : ℝ ↦
            Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))).aestronglyMeasurable
      · intro t
        filter_upwards with lam
        have hexp : -Complex.I * (t : ℂ) * (lam : ℂ) = ((-t * lam : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      · exact Filter.Eventually.of_forall fun lam ↦ by fun_prop
    have hv_star : IntervalIntegrable (fun t : ℝ ↦ star (v t r)) volume (-M l - N l) (-M l) :=
      ⟨(starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp (hv_int l r).1,
       (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp (hv_int l r).2⟩
    exact ((hv_star.mul_continuousOn hlam_cont.continuousOn).congr fun t _ ↦ mul_comm _ _).const_mul
      ((2 * Real.pi)⁻¹ : ℂ)

omit [DecidableEq ι] in
/-- For any spectral density $F$ and interval-integrable $a$ on $S$,
$A_s = \mathrm{functionalTransform}\;M\;N\;a$ belongs to $L_2(F)$. -/
theorem inSpectralL2_functionalTransform {s : ℕ} (M N : Fin s → ℝ)
    {F : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F)
    (a : ℝ → ι → ℂ)
    (ha_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ a u k) volume (-M l - N l) (-M l)) :
    InSpectralL2 F (functionalTransform M N a) := by
  rw [inSpectralL2_iff]
  refine ⟨fun k ↦ (continuous_functionalTransform M N a ha_int k).measurable, ?_⟩
  exact (integrable_quadForm_functionalTransform M N F hF.integrable a ha_int).re

/-- **Exact mean-square error formula (`\label{55}`, eq. 313)**:
when $h = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G \in L_2(F + G)$ with
$A_s = \mathrm{functionalTransform}\;M\;N\;a$, $C_s = \mathrm{residualTransform}\;M\;N\;c$, and
$(\mathbf{B}_s \mathbf{c})(t) = (\mathbf{R}_s \mathbf{a})(t)$ for all $t \in S$,
$\Delta(h; F, G) = \mathrm{Re}\!\left(\langle \mathbf{R}_s \mathbf{a}, \mathbf{c} \rangle_{L_2(S)} +
\langle \mathbf{Q}_s \mathbf{a}, \vec{a} \rangle_{L_2(S)}\right)$. -/
theorem mseFunctional_optimalSpectralChar_eq_inner {s : ℕ} (M N : Fin s → ℝ)
    (hN : ∀ l : Fin s, 0 ≤ N l)
    {F G : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    (hFG : ∀ lam : ℝ, IsUnit (F lam + G lam))
    (a c : ℝ → ι → ℂ)
    (ha_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ a u k) volume (-M l - N l) (-M l))
    (hc_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ c u k) volume (-M l - N l) (-M l))
    (hh_L2 : InSpectralL2 (fun lam ↦ F lam + G lam)
      (optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G))
    (hB_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam + G lam)⁻¹ k r))
    (hQ_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam * (F lam + G lam)⁻¹ * G lam) k r))
    (hrivn : ∀ t ∈ missingSet M N, opB M N F G c t = opR M N F G a t) :
    mseFunctional (functionalTransform M N a)
        (optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G) F G =
      (missingL2Inner M N (opR M N F G a) c + missingL2Inner M N (opQ M N F G a) a).re := by
  set As : ℝ → ι → ℂ := functionalTransform M N a
  set Cs : ℝ → ι → ℂ := residualTransform M N c
  set h : ℝ → ι → ℂ := optimalSpectralChar As Cs F G
  obtain ⟨hhF, hhG⟩ := (inSpectralL2_add_iff_left_right hF hG h).mp hh_L2
  have hAsh_L2 := (inSpectralL2_functionalTransform M N hF a ha_int).sub hF hhF
  have hint_B := integrable_quadForm_functionalTransform M N
    (fun lam ↦ (F lam + G lam)⁻¹) hB_int c hc_int
  have hint_Q := integrable_quadForm_functionalTransform M N
    (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) hQ_int a ha_int
  have hmse_eq : mseFunctional As h F G =
      spectralWeightedNormSq (fun lam ↦ (F lam + G lam)⁻¹) Cs +
        spectralWeightedNormSq (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) As := by
    conv_lhs => rw [mseFunctional_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def]
    conv_rhs => rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def]
    rw [← mul_add, ← mul_add]
    change (2 * Real.pi)⁻¹ *
        ((∫ lam : ℝ, (quadForm (F lam) ((As - h) lam) ((As - h) lam)).re) +
          ∫ lam : ℝ, (quadForm (G lam) (h lam) (h lam)).re) =
      (2 * Real.pi)⁻¹ *
        ((∫ lam : ℝ, (quadForm (F lam + G lam)⁻¹ (Cs lam) (Cs lam)).re) +
          ∫ lam : ℝ, (quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (As lam) (As lam)).re)
    rw [← integral_add ((inSpectralL2_iff F (As - h)).mp hAsh_L2).2
        ((inSpectralL2_iff G h).mp hhG).2]
    dsimp only [As, Cs]
    have hres : residualTransform M N c = functionalTransform M N c := by
      ext lam k; exact residualTransform_apply M N c lam k
    simp only [← RCLike.re_eq_complex_re]
    rw [hres, ← integral_add hint_B.re hint_Q.re]
    simp only [RCLike.re_eq_complex_re]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    have h1 := congrArg Complex.re
      (pointwise_mse_optimalSpectralChar (As := As) (Cs := Cs)
        (hF.posSemidef lam).isHermitian (hG.posSemidef lam).isHermitian (hFG lam))
    dsimp only [As, Cs] at h1
    rw [hres, Complex.add_re, Complex.add_re] at h1
    exact h1
  have hnorm_B : spectralWeightedNormSq (fun lam ↦ (F lam + G lam)⁻¹) Cs =
      (missingL2Inner M N (opB M N F G c) c).re := by
    rw [spectralWeightedNormSq_def]
    dsimp only [Cs]
    change (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, Complex.reCLM
          (quadForm (F lam + G lam)⁻¹ (functionalTransform M N c lam)
            (functionalTransform M N c lam))) = _
    rw [Complex.reCLM.integral_comp_comm hint_B]
    change (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, quadForm (F lam + G lam)⁻¹ (Cs lam) (Cs lam)).re = _
    have hpi : (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, quadForm (F lam + G lam)⁻¹ (Cs lam) (Cs lam)).re =
        (((2 * Real.pi)⁻¹ : ℂ) *
          ∫ lam : ℝ, quadForm (F lam + G lam)⁻¹ (Cs lam) (Cs lam)).re := by
      have hc : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by push_cast; rfl
      rw [← hc, Complex.re_ofReal_mul]
    rw [hpi]
    change (spectralWeightedInner (fun lam ↦ (F lam + G lam)⁻¹) Cs Cs).re = _
    dsimp only [Cs]
    exact congrArg Complex.re
      (spectralWeightedInner_functionalTransform M N (fun lam ↦ (F lam + G lam)⁻¹) c c
        hc_int hc_int hB_int)
  have hnorm_Q : spectralWeightedNormSq (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) As =
      (missingL2Inner M N (opQ M N F G a) a).re := by
    rw [spectralWeightedNormSq_def]
    dsimp only [As]
    change (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, Complex.reCLM
          (quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (functionalTransform M N a lam)
            (functionalTransform M N a lam))) = _
    rw [Complex.reCLM.integral_comp_comm hint_Q]
    change (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (As lam) (As lam)).re = _
    have hpi : (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (As lam) (As lam)).re =
        (((2 * Real.pi)⁻¹ : ℂ) *
          ∫ lam : ℝ, quadForm (F lam * (F lam + G lam)⁻¹ * G lam) (As lam) (As lam)).re := by
      have hc : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by push_cast; rfl
      rw [← hc, Complex.re_ofReal_mul]
    rw [hpi]
    change (spectralWeightedInner (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam) As As).re = _
    dsimp only [As]
    exact congrArg Complex.re
      (spectralWeightedInner_functionalTransform M N (fun lam ↦ F lam * (F lam + G lam)⁻¹ * G lam)
        a a ha_int ha_int hQ_int)
  have hinner_eq : missingL2Inner M N (opB M N F G c) c = missingL2Inner M N (opR M N F G a) c := by
    rw [missingL2Inner_def, missingL2Inner_def, missingIntegral_def, missingIntegral_def]
    refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    have htS : t ∈ missingSet M N := by
      rw [mem_missingSet_iff]
      refine ⟨l, ?_⟩
      rwa [Set.uIcc_of_le (by linarith [hN l])] at ht
    rw [hrivn t htS]
  rw [hmse_eq, hnorm_B, hnorm_Q, hinner_eq, Complex.add_re]

/-- **Theorem 2.1 (`\label{t1}`)**:
Let $F(\lambda)$ and $G(\lambda)$ be spectral density matrices with $F(\lambda) + G(\lambda)$
invertible and $h = \mathrm{optimalSpectralChar}\;A_s\;C_s\;F\;G \in L_2^s(F + G)$, where
$A_s = \mathrm{functionalTransform}\;M\;N\;a$ and $C_s = \mathrm{residualTransform}\;M\;N\;c$
with $(\mathbf{B}_s \mathbf{c})(t) = (\mathbf{R}_s \mathbf{a})(t)$ on $S$ and
$\int_{-\infty}^\infty C_s(\lambda)_r e^{-it\lambda}\,d\lambda = 0$ for
$t \in \mathbb{R} \setminus S$.
Then $h$ is mean-square optimal over $L_2^s(F + G)$ and its mean-square error is given by eq.
(`\ref{55}`):
$\Delta(h; F, G) = \mathrm{Re}\!\left(\langle \mathbf{R}_s \mathbf{a}, \mathbf{c} \rangle_{L_2(S)} +
\langle \mathbf{Q}_s \mathbf{a}, \vec{a} \rangle_{L_2(S)}\right)$. -/
theorem theorem_t1 {s : ℕ} (M N : Fin s → ℝ)
    (hN : ∀ l : Fin s, 0 ≤ N l)
    {F G : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    (hFG : ∀ lam : ℝ, IsUnit (F lam + G lam))
    (a c : ℝ → ι → ℂ)
    (ha_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ a u k) volume (-M l - N l) (-M l))
    (hc_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ c u k) volume (-M l - N l) (-M l))
    (hh_sub : optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G ∈
      observedSpectralSubspace M N (fun lam ↦ F lam + G lam))
    (hB_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam + G lam)⁻¹ k r))
    (hQ_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam * (F lam + G lam)⁻¹ * G lam) k r))
    (hCs_orth : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        residualTransform M N c lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0)
    (hrivn : ∀ t ∈ missingSet M N, opB M N F G c t = opR M N F G a t) :
    (∀ h' ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam),
      mseFunctional (functionalTransform M N a)
        (optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G) F G ≤
      mseFunctional (functionalTransform M N a) h' F G) ∧
    mseFunctional (functionalTransform M N a)
        (optimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F G) F G =
      (missingL2Inner M N (opR M N F G a) c + missingL2Inner M N (opQ M N F G a) a).re := by
  set As : ℝ → ι → ℂ := functionalTransform M N a
  set Cs : ℝ → ι → ℂ := residualTransform M N c
  set h : ℝ → ι → ℂ := optimalSpectralChar As Cs F G
  have hh_L2 : InSpectralL2 (fun lam ↦ F lam + G lam) h :=
    ((mem_observedSpectralSubspace_iff M N _ h).mp hh_sub).1
  have horth : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0 := by
    intro t ht r
    have heq : (fun lam : ℝ ↦
        (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) =
        fun lam : ℝ ↦ Cs lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
      funext lam
      rw [Finset.sum_sub_distrib,
        ← (optimalSpectralChar_iff_residual (As := As) (Cs := Cs) (h := h) (hFG lam)).mp rfl r]
    rw [heq]; exact hCs_orth ht r
  exact ⟨fun _ hh' ↦ isMinOn_mseFunctional_of_orthogonalityCond hF hG
      (inSpectralL2_functionalTransform M N hF a ha_int) hh_sub horth hh',
    mseFunctional_optimalSpectralChar_eq_inner M N hN hF hG hFG a c ha_int hc_int hh_L2
      hB_int hQ_int hrivn⟩

/-- Specialization of `optimalSpectralChar` to the noiseless case $G = 0$ (`\label{spchar2}`,
eq. 341): `optimalSpectralChar As Cs F (fun _ ↦ 0) = noiselessOptimalSpectralChar As Cs F`
whenever $F(\lambda)$ is invertible. -/
theorem optimalSpectralChar_zero_noise {As Cs : ℝ → ι → ℂ}
    {F : ℝ → Matrix ι ι ℂ} (hF_unit : ∀ lam : ℝ, IsUnit (F lam)) :
    optimalSpectralChar As Cs F (fun _ ↦ 0) = noiselessOptimalSpectralChar As Cs F := by
  ext lam r
  rw [optimalSpectralChar_apply, noiselessOptimalSpectralChar_apply]
  have hmul : F lam * (F lam)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF_unit lam))
  simp only [add_zero, hmul, Finset.sum_sub_distrib]
  have h1 : (∑ k : ι, As lam k * (1 : Matrix ι ι ℂ) k r) = As lam r := by simp [Matrix.one_apply]
  rw [h1]

/-- **Noiseless operator equation (`\label{rivn}`, eq. 334)**:
when $h = \mathrm{noiselessOptimalSpectralChar}\;A_s\;C_s\;F$ with
$C_s = \mathrm{residualTransform}\;M\;N\;c$ and $A_s$ satisfies Fourier inversion
$\frac{1}{2\pi}\int_{-\infty}^\infty A_s(\lambda)_r e^{-it\lambda}\,d\lambda = a(t)_r$ on $S$,
$\frac{1}{2\pi}\int_{-\infty}^\infty h(\lambda)_r e^{-it\lambda}\,d\lambda =
a(t)_r - (\mathbf{B}_s(F, 0)\,\mathbf{c})(t)_r$. -/
theorem fourier_noiselessOptimalSpectralChar_eq_sub_opB {s : ℕ} (M N : Fin s → ℝ)
    {F : ℝ → Matrix ι ι ℂ} (As a c : ℝ → ι → ℂ)
    (hAs_int : ∀ r : ι, Integrable (fun lam : ℝ ↦ As lam r))
    (hAs_inv : ∀ t ∈ missingSet M N, ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        As lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = a t r)
    (hc_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ c u k) volume (-M l - N l) (-M l))
    (hFinv_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam)⁻¹ k r))
    {t : ℝ} (ht : t ∈ missingSet M N) (r : ι) :
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      noiselessOptimalSpectralChar As (residualTransform M N c) F lam r *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) =
      a t r - opB M N F (fun _ ↦ 0) c t r := by
  have hB : opB M N F (fun _ ↦ 0) c t r =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, residualTransform M N c lam k * (F lam)⁻¹ k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
    have h0 := spectralKernelOp_eq_fourier_functionalTransform M N
      (fun lam ↦ (F lam + 0)⁻¹) c hc_int (by simpa using hFinv_int) t r
    rw [opB_apply]
    simpa only [add_zero, residualTransform_apply] using h0
  rw [hB, ← hAs_inv t ht r, ← mul_sub]
  have hmeas : AEStronglyMeasurable (fun lam : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) volume :=
    (by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))).aestronglyMeasurable
  have hint1 : Integrable (fun lam : ℝ ↦
      As lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := by
    refine ((hAs_int r).bdd_mul (c := 1) hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)).congr
      (Filter.Eventually.of_forall fun lam ↦ mul_comm _ _)
    have hexp : -Complex.I * (t : ℂ) * (lam : ℂ) = ((-t * lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hint2 : Integrable (fun lam : ℝ ↦
      (∑ k : ι, residualTransform M N c lam k * (F lam)⁻¹ k r) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) := by
    refine ((integrable_finsetSum Finset.univ fun k _ ↦
      integrable_functionalTransform_mul_kernel M N c hc_int _ (hFinv_int k r) k).bdd_mul
      (c := 1) hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)).congr
      (Filter.Eventually.of_forall fun lam ↦ mul_comm _ _)
    have hexp : -Complex.I * (t : ℂ) * (lam : ℂ) = ((-t * lam : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hint1 hint2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  simp only [noiselessOptimalSpectralChar_apply, sub_mul]

/-- **Theorem 2.2 (`\label{t2}`)**:
Noiseless interpolation ($G = 0$) for a positive-definite spectral density $F(\lambda)$:
for $h = \mathrm{noiselessOptimalSpectralChar}\;A_s\;C_s\;F \in L_2^s(F)$ with
$A_s = \mathrm{functionalTransform}\;M\;N\;a$, $C_s = \mathrm{residualTransform}\;M\;N\;c$,
$(\mathbf{B}_s(F, 0)\,\mathbf{c})(t) = \vec{a}(t)$ on $S$ (`\label{rivn}`), and
$\int_{-\infty}^\infty C_s(\lambda)_r e^{-it\lambda}\,d\lambda = 0$ on $\mathbb{R} \setminus S$,
$h$ is mean-square optimal over $L_2^s(F)$ and $\Delta(h; F, 0) = \mathrm{Re}\,\langle \mathbf{c},
\vec{a} \rangle_{L_2(S)}$ (`\label{6}`). -/
theorem theorem_t2 {s : ℕ} (M N : Fin s → ℝ)
    (hN : ∀ l : Fin s, 0 ≤ N l)
    {F : ℝ → Matrix ι ι ℂ} (hF : IsPosDefSpectralDensity F)
    (a c : ℝ → ι → ℂ)
    (ha_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ a u k) volume (-M l - N l) (-M l))
    (hc_int : ∀ l : Fin s, ∀ k : ι,
      IntervalIntegrable (fun u : ℝ ↦ c u k) volume (-M l - N l) (-M l))
    (hh_sub :
      noiselessOptimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F ∈
        observedSpectralSubspace M N F)
    (hFinv_int : ∀ k r : ι, Integrable (fun lam : ℝ ↦ (F lam)⁻¹ k r))
    (hCs_orth : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        residualTransform M N c lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0)
    (hrivn : ∀ t ∈ missingSet M N, opB M N F (fun _ ↦ 0) c t = a t) :
    (∀ h' ∈ observedSpectralSubspace M N F,
      mseFunctional (functionalTransform M N a)
        (noiselessOptimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F)
        F (fun _ ↦ 0) ≤
      mseFunctional (functionalTransform M N a) h' F (fun _ ↦ 0)) ∧
    mseFunctional (functionalTransform M N a)
        (noiselessOptimalSpectralChar (functionalTransform M N a) (residualTransform M N c) F)
        F (fun _ ↦ 0) =
      (missingL2Inner M N c a).re := by
  have hF_unit : ∀ lam : ℝ, IsUnit (F lam) := fun lam ↦ (hF.posDef lam).isUnit
  have hG0 : IsSpectralDensityMatrix (fun _ : ℝ ↦ (0 : Matrix ι ι ℂ)) :=
    ⟨fun _ _ ↦ integrable_zero _ _ _, fun _ ↦ Matrix.PosSemidef.zero⟩
  have hchar := optimalSpectralChar_zero_noise
    (As := functionalTransform M N a) (Cs := residualTransform M N c) hF_unit
  have hsub_eq : observedSpectralSubspace M N (fun lam ↦ F lam + (0 : Matrix ι ι ℂ)) =
      observedSpectralSubspace M N F := by simp
  set As : ℝ → ι → ℂ := functionalTransform M N a
  set Cs : ℝ → ι → ℂ := residualTransform M N c
  set h : ℝ → ι → ℂ := noiselessOptimalSpectralChar As Cs F
  have horth : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + 0) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0 := by
    intro t ht r
    have heq : (fun lam : ℝ ↦
        (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + 0) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) =
        fun lam : ℝ ↦ Cs lam r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
      funext lam
      rw [Finset.sum_sub_distrib, ← hchar,
        ← (optimalSpectralChar_iff_residual (As := As) (Cs := Cs)
          (h := optimalSpectralChar As Cs F (fun _ ↦ 0)) (by simpa using hF_unit lam)).mp rfl r]
    rw [heq]; exact hCs_orth ht r
  refine ⟨fun h' hh' ↦ isMinOn_mseFunctional_of_orthogonalityCond
    hF.toIsSpectralDensityMatrix hG0 (inSpectralL2_functionalTransform M N
      hF.toIsSpectralDensityMatrix a ha_int) (by rwa [hsub_eq]) horth (by rwa [hsub_eq]), ?_⟩
  have hint_B := integrable_quadForm_functionalTransform M N
    (fun lam ↦ (F lam)⁻¹) hFinv_int c hc_int
  have hmse_eq : mseFunctional As h F (fun _ ↦ 0) =
      spectralWeightedNormSq (fun lam ↦ (F lam)⁻¹) Cs := by
    rw [mseFunctional_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def,
      spectralWeightedNormSq_def]
    have hG_zero : ∫ lam : ℝ, (quadForm (0 : Matrix ι ι ℂ) (h lam) (h lam)).re = 0 := by simp
    rw [hG_zero, mul_zero, add_zero]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    have h1 := congrArg Complex.re (pointwise_mse_optimalSpectralChar (As := As) (Cs := Cs)
      (F := F) (G := fun _ ↦ 0)
      (hF.posSemidef lam).isHermitian Matrix.isHermitian_zero (by simpa using hF_unit lam))
    rw [hchar] at h1
    simpa only [add_zero, mul_zero, quadForm_zero_matrix, Complex.zero_re, Complex.add_re] using h1
  have hnorm_B : spectralWeightedNormSq (fun lam ↦ (F lam)⁻¹) Cs =
      (missingL2Inner M N (opB M N F (fun _ ↦ 0) c) c).re := by
    rw [spectralWeightedNormSq_def]
    dsimp only [Cs]
    change (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, Complex.reCLM
          (quadForm (F lam)⁻¹ (functionalTransform M N c lam)
            (functionalTransform M N c lam))) = _
    rw [Complex.reCLM.integral_comp_comm hint_B]
    change (2 * Real.pi)⁻¹ * (∫ lam : ℝ, quadForm (F lam)⁻¹ (Cs lam) (Cs lam)).re = _
    have hpi : (2 * Real.pi)⁻¹ *
        (∫ lam : ℝ, quadForm (F lam)⁻¹ (Cs lam) (Cs lam)).re =
        (((2 * Real.pi)⁻¹ : ℂ) *
          ∫ lam : ℝ, quadForm (F lam)⁻¹ (Cs lam) (Cs lam)).re := by
      have hc : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((2 * Real.pi)⁻¹ : ℂ) := by push_cast; rfl
      rw [← hc, Complex.re_ofReal_mul]
    rw [hpi]
    change (spectralWeightedInner (fun lam ↦ (F lam)⁻¹) Cs Cs).re = _
    dsimp only [Cs]
    have h0 := spectralWeightedInner_functionalTransform M N (fun lam ↦ (F lam + 0)⁻¹) c c
      hc_int hc_int (by simpa using hFinv_int)
    have hopB : opB M N F (fun _ ↦ 0) c =
        spectralKernelOp M N (fun lam ↦ (F lam + 0)⁻¹) c := by
      ext t r
      exact opB_apply M N F (fun _ ↦ 0) c t r
    have hres : residualTransform M N c = functionalTransform M N c := by
      ext lam k; exact residualTransform_apply M N c lam k
    rw [hopB, hres]
    exact congrArg Complex.re (by simpa only [add_zero] using h0)
  have hinner_eq : missingL2Inner M N (opB M N F (fun _ ↦ 0) c) c = missingL2Inner M N a c := by
    rw [missingL2Inner_def, missingL2Inner_def, missingIntegral_def, missingIntegral_def]
    refine Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    have htS : t ∈ missingSet M N := by
      rw [mem_missingSet_iff]
      refine ⟨l, ?_⟩
      rwa [Set.uIcc_of_le (by linarith [hN l])] at ht
    rw [hrivn t htS]
  have hconj_re : (missingL2Inner M N a c).re = (missingL2Inner M N c a).re := by
    have hstar : star (missingL2Inner M N a c) = missingL2Inner M N c a := by
      rw [missingL2Inner_def, missingL2Inner_def, missingIntegral_def, missingIntegral_def,
        star_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [intervalIntegral]
      rw [star_sub]
      change (starL' ℝ : ℂ ≃L[ℝ] ℂ) (∫ t in Set.Ioc (-M l - N l) (-M l),
            ∑ k : ι, a t k * star (c t k)) -
          (starL' ℝ : ℂ ≃L[ℝ] ℂ) (∫ t in Set.Ioc (-M l) (-M l - N l),
            ∑ k : ι, a t k * star (c t k)) = _
      rw [← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm,
        ← (starL' ℝ : ℂ ≃L[ℝ] ℂ).integral_comp_comm]
      congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_ <;>
        · change star (∑ k : ι, a t k * star (c t k)) = ∑ k : ι, c t k * star (a t k)
          simp only [star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [← hstar, Complex.star_def, Complex.conj_re]
  rw [hmse_eq, hnorm_B, hinner_eq, hconj_re]

end ExactMSEAndMainTheorems

end Papers.arxiv_2511_07240
