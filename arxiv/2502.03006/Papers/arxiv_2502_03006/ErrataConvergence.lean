module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kusch, Steffen Schotthöfer, Alexandra
   Walter, "An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
   Low-Rank Training", arXiv:2502.03006, https://arxiv.org/abs/2502.03006, DOI:
   https://doi.org/10.1137/25m1730673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03006.Defs
public import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples for Theorem 5.7 (`arXiv:2502.03006`)

This module formalizes concrete, genuine-carrier counterexamples under ALL standing assumptions
(including Algorithm 1's strictly positive truncation tolerance `τ > 0` and rank-`1` iterates)
refuting the three literal discrepancies in Theorem 5.7 (Section 5.7,
`Augmented_backward_corr_PSI.tex:723–778`), all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `not_theorem59_iid_constant_batch`: literal constant-batch-size (`b = 1`) i.i.d. stochastic
   Algorithm 1 with Robbins–Monro step sizes and `τ k = 1 / 2 > 0` fails to have
   `liminf_{t → ∞} 𝔼[‖P(Y_t) ∇ℓ_{ξ_t}(Y_t)‖^2] = 0` (`7 / 8 ≤ 𝔼[‖...‖^2]` for all `t`).
2. `exists_neg_expected_inner_fullGrad_augProj_miniBatchGrad`: correlation bias between the
   stochastic augmented projector `P_{\widehat U_1(ξ)}` and `∇ℓ_ξ(Y₀)` yields
   `𝔼[⟪∇ℒ(Y₀), P_{\widehat U_1(ξ)} ∇ℓ_ξ(Y₀)⟫] = -599 / 4 < 0` and strict expected
   pre-truncation increase in `fullDatasetLoss` for every `τ > 0`.
3. `exists_not_theorem59_truncation_lip_coeff` and `not_theorem59_truncation_lip_coeff`:
   refutes TeX line 745's `ℓ Y - ℓ Y_hat ≤ c_l * ‖Y - Y_hat‖` slip using `c_l = 1 / 100` vs
   `B = 1`.
-/

public section

namespace Papers.arxiv_2502_03006

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 0. Private Helpers: Smooth Sinusoids and Rank-1 Matrix Utilities -/

private theorem frobenius_inner_smul_left_matrix {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪c • A, B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem norm_smul_matrix {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
    Matrix.matrixFrobNorm_smul, Real.norm_eq_abs]

private theorem norm_matrix_eq_of_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : ∑ i : Fin m, ∑ j : Fin n, A i j * A i j = r ^ 2) : ‖A‖ = r := by
  refine (sq_eq_sq₀ (norm_nonneg _) hr).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact h

private theorem norm_e00_fin2 :
    ‖(!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
  norm_matrix_eq_of_sq zero_le_one (by norm_num [Fin.sum_univ_two])

private theorem fin2_e0_mul_e0T :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * (!![(1 : ℝ); (0 : ℝ)])ᵀ =
      !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private noncomputable def sinLoss {m n : ℕ} (c s : ℝ) (W₀ G W : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  c + s * Real.sin (⟪G, W - W₀⟫ / s)

private noncomputable def sinGrad {m n : ℕ} (s : ℝ) (W₀ G W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Real.cos (⟪G, W - W₀⟫ / s) • G

private theorem sinLoss_nonneg {m n : ℕ} {c s : ℝ} (hs : 0 < s) (hc : s ≤ c)
    (W₀ G W : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ sinLoss c s W₀ G W := by
  dsimp only [sinLoss]
  have hsin : -1 ≤ Real.sin (⟪G, W - W₀⟫ / s) := Real.neg_one_le_sin _
  nlinarith

private theorem sinLoss_pos {m n : ℕ} {c s : ℝ} (hs : 0 < s) (hc : s < c)
    (W₀ G W : Matrix (Fin m) (Fin n) ℝ) : 0 < sinLoss c s W₀ G W := by
  dsimp only [sinLoss]
  have hsin : -1 ≤ Real.sin (⟪G, W - W₀⟫ / s) := Real.neg_one_le_sin _
  nlinarith

private theorem norm_sinGrad_le {m n : ℕ} (s : ℝ) (W₀ G W : Matrix (Fin m) (Fin n) ℝ) :
    ‖sinGrad s W₀ G W‖ ≤ ‖G‖ := by
  dsimp only [sinGrad]
  rw [norm_smul_matrix]
  calc |Real.cos (⟪G, W - W₀⟫ / s)| * ‖G‖
      ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
    _ = ‖G‖ := one_mul _

private theorem abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |(a - b) / 2| :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity))
          Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
    _ = |a - b| := by rw [abs_div, abs_two]; ring

private theorem hasFDerivAt_const_smul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f f₀ f₁ : E → ℝ} {g₀ g₁ g : E} {x : E}
    (hf : ∀ w, f w = (2 : ℝ)⁻¹ * (f₀ w + f₁ w))
    (h₀ : HasFDerivAt f₀ (innerSL ℝ g₀) x) (h₁ : HasFDerivAt f₁ (innerSL ℝ g₁) x)
    (hg : ∀ v : E, (2 : ℝ)⁻¹ * (⟪g₀, v⟫ + ⟪g₁, v⟫) = ⟪g, v⟫) :
    HasFDerivAt f (innerSL ℝ g) x := by
  have hf_eq : f = fun w ↦ (2 : ℝ)⁻¹ * (f₀ w + f₁ w) := funext hf
  rw [hf_eq]
  refine ((h₀.add h₁).const_smul (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simpa [smul_eq_mul, mul_add] using hg v

private theorem hasFDerivAt_sinAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {c s : ℝ} (hs : 0 < s) (W₀ G g W : E)
    (hf : ∀ W', f W' = c + s * Real.sin (⟪G, W' - W₀⟫ / s))
    (hg : ∀ v : E, Real.cos (⟪G, W - W₀⟫ / s) * ⟪G, v⟫ = ⟪g, v⟫) :
    HasFDerivAt f (innerSL ℝ g) W := by
  have hf_eq : f = fun W' : E ↦ c + s * Real.sin (⟪G, W' - W₀⟫ / s) := funext hf
  rw [hf_eq]
  have hlin : HasFDerivAt (fun W' : E ↦ ⟪G, W' - W₀⟫) (innerSL ℝ G) W :=
    (innerSL ℝ G).hasFDerivAt.comp W ((hasFDerivAt_id W).sub_const W₀)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / s) (1 / s) ⟪G, W - W₀⟫ := by
    simpa [one_div] using (hasDerivAt_id ⟪G, W - W₀⟫).div_const s
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / s))
      (Real.cos (⟪G, W - W₀⟫ / s) * (1 / s)) ⟪G, W - W₀⟫ := hdiv.sin
  have hscal : HasDerivAt (fun t : ℝ ↦ c + s * Real.sin (t / s))
      (Real.cos (⟪G, W - W₀⟫ / s)) ⟪G, W - W₀⟫ := by
    refine ((hsin.const_mul s).const_add c).congr_deriv ?_
    field_simp [hs.ne']
  refine (hscal.comp_hasFDerivAt W hlin).congr_fderiv ?_
  ext v
  simpa [smul_eq_mul] using hg v

private theorem hasLipschitzGrad_sinLoss {m n : ℕ} {c s L : ℝ} (hs : 0 < s)
    (W₀ G : Matrix (Fin m) (Fin n) ℝ) (hL : ‖G‖ ^ 2 / s ≤ L) :
    TauCeti.HasLipschitzGrad L (sinLoss c s W₀ G) (sinGrad s W₀ G) := by
  have hL0 : 0 ≤ L := (div_nonneg (sq_nonneg _) hs.le).trans hL
  refine ⟨hL0, fun W ↦ ?_, fun x y ↦ ?_⟩
  · exact hasFDerivAt_sinAux hs W₀ G (sinGrad s W₀ G W) W (fun _ ↦ rfl) fun v ↦
      (frobenius_inner_smul_left_matrix _ _ _).symm
  · dsimp only [sinGrad]
    rw [← sub_smul, norm_smul_matrix]
    have hθ : |⟪G, x - W₀⟫ / s - ⟪G, y - W₀⟫ / s| ≤ ‖G‖ * ‖x - y‖ / s := by
      have heq : ⟪G, x - W₀⟫ / s - ⟪G, y - W₀⟫ / s = ⟪G, x - y⟫ / s := by
        rw [← sub_div, ← inner_sub_right, sub_sub_sub_cancel_right]
      rw [heq, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm G (x - y)) hs.le
    calc |Real.cos (⟪G, x - W₀⟫ / s) - Real.cos (⟪G, y - W₀⟫ / s)| * ‖G‖
        ≤ |⟪G, x - W₀⟫ / s - ⟪G, y - W₀⟫ / s| * ‖G‖ :=
          mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le_abs _ _) (norm_nonneg _)
      _ ≤ (‖G‖ * ‖x - y‖ / s) * ‖G‖ := mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
      _ = (‖G‖ ^ 2 / s) * ‖x - y‖ := by ring
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

private theorem abs_sin_sub_le_half_sq (t : ℝ) : |Real.sin t - t| ≤ t ^ 2 / 2 := by
  suffices hpos : ∀ u ≥ (0 : ℝ), 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 2 / 2 by
    rcases le_total 0 t with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (hpos t ht).1]; exact (hpos t ht).2
    · obtain ⟨h0, h1⟩ := hpos (-t) (neg_nonneg.mpr ht)
      rw [Real.sin_neg] at h0 h1
      rw [abs_of_nonneg (by linarith)]
      linarith [h1, show (-t) ^ 2 = t ^ 2 by ring]
  intro u hu
  have hcont : Continuous fun x : ℝ ↦ 1 - Real.cos x := by fun_prop
  have hftc : u - Real.sin u = ∫ x in (0 : ℝ)..u, (1 - Real.cos x) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (hcont.intervalIntegrable 0 u)
    simp only [Pi.sub_apply, id_eq, Real.sin_zero, sub_zero] at h
    exact h.symm
  have h1cos : ∀ x ∈ Set.Icc (0 : ℝ) u, 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x := by
    intro x hx
    refine ⟨sub_nonneg.mpr (Real.cos_le_one x), ?_⟩
    have hc : Continuous fun y : ℝ ↦ 1 - Real.sin y := by fun_prop
    have hi : 0 ≤ ∫ y in (0 : ℝ)..x, (1 - Real.sin y) :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sub_nonneg.mpr (Real.sin_le_one _)
    have hval : ∫ y in (0 : ℝ)..x, (1 - Real.sin y) = x + Real.cos x - 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ ((hasDerivAt_id y).add (Real.hasDerivAt_cos y)).congr_deriv (by ring))
        (hc.intervalIntegrable 0 x)
      simpa [Pi.add_apply, Real.cos_zero] using h
    linarith
  rw [hftc]
  refine ⟨intervalIntegral.integral_nonneg hu fun x hx ↦ (h1cos x hx).1, ?_⟩
  calc ∫ x in (0 : ℝ)..u, (1 - Real.cos x)
      ≤ ∫ x in (0 : ℝ)..u, x :=
        intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable 0 u)
          ((continuous_id : Continuous (fun x : ℝ ↦ x)).intervalIntegrable 0 u)
          fun x hx ↦ (h1cos x hx).2
    _ = u ^ 2 / 2 := by rw [integral_id]; ring

private theorem rank_mul_finOne_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    (u : Matrix (Fin m) (Fin 1) ℝ) (v : Matrix (Fin n) (Fin 1) ℝ)
    (hu : u 0 0 ≠ 0) (hv : v 0 0 ≠ 0) : (u * vᵀ).rank = 1 := by
  refine le_antisymm ((Matrix.rank_mul_le_left u vᵀ).trans (Matrix.rank_le_width u)) ?_
  by_contra hlt
  have h0 : (u * vᵀ).rank = 0 := by omega
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : (u * vᵀ) *ᵥ Pi.single 0 (1 : ℝ) ∈ LinearMap.range (u * vᵀ).mulVecLin :=
    ⟨Pi.single 0 1, rfl⟩
  rw [h0, Submodule.mem_bot] at hmem
  exact mul_ne_zero hu hv (by simpa [Matrix.mulVec_single, Matrix.mul_apply] using congr_fun hmem 0)

private theorem isOrthonormalCols_fin2_e0 :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private theorem basisProj_eq_one_of_isOrthonormalCols_sq {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsOrthonormalCols) : basisProj U = 1 := by
  rw [basisProj_def]
  exact _root_.mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hU)

/-! ### 1. Constant-Batch i.i.d. Obstruction, Correlation Bias, and Truncation Coefficient -/

private noncomputable def iidCounterLoss (i : Fin 2) (W : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if i = 0 then sinLoss 2 1 0 !![0, 0; 1, 0] W else sinLoss 2 1 0 !![0, 0; -1, 0] W

private noncomputable def iidCounterGrad (i : Fin 2) (W : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then sinGrad 1 0 !![0, 0; 1, 0] W else sinGrad 1 0 !![0, 0; -1, 0] W

private noncomputable def iidWSeq (h : ℕ → ℝ) :
    (t : ℕ) → (Fin t → Fin 2) → ℝ
  | 0, _ => 0
  | t + 1, ξ =>
      let w := iidWSeq h t (Fin.init ξ)
      w - h t * (if ξ (Fin.last t) = 0 then Real.cos w else -Real.cos w)

private theorem iidCounterGrad_eval (i : Fin 2) (w : ℝ) :
    iidCounterGrad i !![1, 0; w, 0] =
      !![0, 0; if i = 0 then Real.cos w else -Real.cos w, 0] := by
  have hE1 : ⟪(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ), !![1, 0; w, 0]⟫ = w := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]
  have hE2 : ⟪(!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ), !![1, 0; w, 0]⟫ = -w := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]
  fin_cases i <;> simp [iidCounterGrad, sinGrad, hE1, hE2]

private theorem basisProj_canonicalOrthoAug_fin2 {r : ℕ} (hr : 1 ≤ r)
    (K K₁ : Matrix (Fin 2) (Fin r) ℝ) :
    basisProj (canonicalOrthoAug K K₁) = 1 := by
  have hmin : min 2 (r + r) = 2 := min_eq_left (by omega)
  let U_hat := canonicalOrthoAug K K₁
  have hU : U_hat.IsOrthonormalCols :=
    (isOrthoAugmentation_iff.mp (isOrthoAugmentation_canonicalOrthoAug K K₁)).1
  let U' : Matrix (Fin 2) (Fin 2) ℝ := U_hat.submatrix id (Fin.cast hmin.symm)
  have hU' : U'.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU)
      (Fin.cast hmin.symm i)) (Fin.cast hmin.symm j)
    simpa [U', Matrix.mul_apply, Matrix.one_apply, Fin.cast_inj] using h
  have hproj' : basisProj U' = 1 := basisProj_eq_one_of_isOrthonormalCols_sq hU'
  have hproj_eq : basisProj U_hat = basisProj U' := by
    rw [basisProj_def, basisProj_def]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U', Matrix.submatrix_apply, id_eq]
    exact (Fintype.sum_equiv (finCongr hmin.symm) _ _ fun _ ↦ rfl).symm
  rw [hproj_eq, hproj']

private theorem rank_one_zero_w_zero (w : ℝ) :
    (!![1, 0; w, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  have heq : (!![1, 0; w, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1; w] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [heq]
  exact rank_mul_finOne_eq_one _ _ (by simp) (by simp)

private theorem abcPSIIter_iidCounter_eval (h τ : ℕ → ℝ)
    (hτ0 : ∀ k, 0 ≤ τ k) (hτ1 : ∀ k, τ k < 1) (st₀ : ABCPSIState 2 2)
    (hst₀ : st₀.eval = !![1, 0; 0, 0]) (seq : ℕ → Fin 2) :
    ∀ t : ℕ,
      (abcPSIIter (fun k ↦ iidCounterGrad (seq k)) h τ st₀ t).eval =
        !![1, 0; iidWSeq h t (fun j : Fin t ↦ seq j.1), 0] := by
  intro t
  induction t with
  | zero =>
    simpa [abcPSIIter_zero, iidWSeq] using hst₀
  | succ t ih =>
    set st := abcPSIIter (fun k ↦ iidCounterGrad (seq k)) h τ st₀ t
    have hst_r : 1 ≤ st.r := by
      by_contra hr0
      have hr : st.r = 0 := by omega
      have hev0 : st.eval = 0 := by
        rw [ABCPSIState.eval_def]
        ext i j
        simp [Matrix.mul_apply, hr]
      rw [ih] at hev0
      have h00 := congr_fun (congr_fun hev0 0) 0
      simp at h00
    have hpre :
        (abcPSIStep (iidCounterGrad (seq t)) (h t) (τ t) st).1 =
          !![1, 0; iidWSeq h (t + 1) (fun j : Fin (t + 1) ↦ seq j.1), 0] := by
      rw [abcPSIStep_preTrunc_eq]
      have hproj := basisProj_canonicalOrthoAug_fin2 hst_r st.K
        (abcEulerKStep (iidCounterGrad (seq t)) (h t) st.K st.V)
      rw [hproj, Matrix.one_mul, ih, iidCounterGrad_eval (seq t)]
      have hinit : Fin.init (fun j : Fin (t + 1) ↦ seq j.1) = fun j : Fin t ↦ seq j.1 := by
        ext j; rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [iidWSeq, hinit, Fin.last, smul_eq_mul]
    have hrk_pre : (abcPSIStep (iidCounterGrad (seq t)) (h t) (τ t) st).1.rank = 1 := by
      rw [hpre]
      exact rank_one_zero_w_zero _
    rw [abcPSIIter_succ,
      abcPSIStep_eval_eq_fst_of_rank_one _ _ (hτ0 t) (hτ1 t) st hrk_pre, hpre]

private theorem norm_lowRankTangentProj_iid (w c : ℝ) :
    ‖(!![1, 0; w, 0] : Matrix (Fin 2) (Fin 2) ℝ).lowRankTangentProj !![0, 0; c, 0]‖ ^ 2 =
      c ^ 2 := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; w, 0]
  let G : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; c, 0]
  let r0 : ℝ := √(1 + w ^ 2)
  have hr0_sq : r0 ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hr0_ge : 1 ≤ r0 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w])
  have hr0_ne : r0 ≠ 0 := by linarith
  let U : Matrix (Fin 2) (Fin 1) ℝ := !![1 / r0; w / r0]
  let S : Matrix (Fin 1) (Fin 1) ℝ := !![r0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  have hU : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hr0_ne]; nlinarith [hr0_sq]
  have hS : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]; simpa [S] using isUnit_iff_ne_zero.mpr hr0_ne
  have hY : U * S * Vᵀ = Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, S, V, Y, Matrix.mul_apply, hr0_ne]
  have hBV : basisProj V = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [basisProj_def, V, Matrix.mul_apply]
  have hGV : G * basisProj V = G := by
    rw [hBV]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  have hproj : Y.lowRankTangentProj G = G := by
    rw [← hY, lowRankTangentProj_factored_of_isUnit hU isOrthonormalCols_fin2_e0 hS G,
      factoredTangentProj_apply, Matrix.mul_assoc, hGV]
    abel
  rw [hproj, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [G, Fin.sum_univ_two, sq]

private theorem iidWSeq_sum_sq_le (h : ℕ → ℝ) (t : ℕ) :
    (2 ^ t : ℝ)⁻¹ * ∑ η : Fin t → Fin 2, (iidWSeq h t η) ^ 2 ≤
      ∑ k ∈ Finset.range t, (h k) ^ 2 := by
  induction t with
  | zero => simp [iidWSeq]
  | succ t ih =>
    have hsplit : ∑ ξ : Fin (t + 1) → Fin 2, (iidWSeq h (t + 1) ξ) ^ 2 =
        ∑ η : Fin t → Fin 2,
          ((iidWSeq h t η - h t * Real.cos (iidWSeq h t η)) ^ 2 +
           (iidWSeq h t η + h t * Real.cos (iidWSeq h t η)) ^ 2) := by
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin 2))
        (fun p ↦ (iidWSeq h (t + 1) (Fin.snocEquiv _ p)) ^ 2)
        (fun ξ ↦ (iidWSeq h (t + 1) ξ) ^ 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun η _ ↦ ?_)
        (Finset.sum_congr rfl fun η _ ↦ ?_) <;>
        simp [iidWSeq, Fin.snocEquiv]
    have hstep_le : ∑ ξ : Fin (t + 1) → Fin 2, (iidWSeq h (t + 1) ξ) ^ 2 ≤
        2 * ∑ η : Fin t → Fin 2, (iidWSeq h t η) ^ 2 + 2 * (2 ^ t : ℝ) * (h t) ^ 2 := by
      rw [hsplit]
      have hterm : ∀ η : Fin t → Fin 2,
          (iidWSeq h t η - h t * Real.cos (iidWSeq h t η)) ^ 2 +
            (iidWSeq h t η + h t * Real.cos (iidWSeq h t η)) ^ 2 ≤
          2 * (iidWSeq h t η) ^ 2 + 2 * (h t) ^ 2 := fun η ↦ by
        have hcos : Real.cos (iidWSeq h t η) ^ 2 ≤ 1 := Real.cos_sq_le_one _
        have hsq_ht : 0 ≤ (h t) ^ 2 := sq_nonneg _
        nlinarith
      calc ∑ η : Fin t → Fin 2,
              ((iidWSeq h t η - h t * Real.cos (iidWSeq h t η)) ^ 2 +
               (iidWSeq h t η + h t * Real.cos (iidWSeq h t η)) ^ 2)
          ≤ ∑ η : Fin t → Fin 2, (2 * (iidWSeq h t η) ^ 2 + 2 * (h t) ^ 2) :=
            Finset.sum_le_sum fun η _ ↦ hterm η
        _ = 2 * ∑ η : Fin t → Fin 2, (iidWSeq h t η) ^ 2 + 2 * (2 ^ t : ℝ) * (h t) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fun]
            simp only [Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    rw [Finset.sum_range_succ]
    calc (2 ^ (t + 1) : ℝ)⁻¹ * ∑ ξ : Fin (t + 1) → Fin 2, (iidWSeq h (t + 1) ξ) ^ 2
        ≤ (2 ^ (t + 1) : ℝ)⁻¹ *
            (2 * ∑ η : Fin t → Fin 2, (iidWSeq h t η) ^ 2 + 2 * (2 ^ t : ℝ) * (h t) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep_le (inv_nonneg.mpr hpow_pos.le)
      _ = (2 ^ t : ℝ)⁻¹ * ∑ η : Fin t → Fin 2, (iidWSeq h t η) ^ 2 + (h t) ^ 2 := by
          rw [pow_succ']; field_simp
      _ ≤ ∑ k ∈ Finset.range t, (h k) ^ 2 + (h t) ^ 2 := add_le_add ih le_rfl

private theorem sum_range_polyStepSize_sq_le (t : ℕ) :
    ∑ k ∈ Finset.range t, (ProbabilityTheory.polyStepSize (1 / 4) 1 1 k) ^ 2 ≤ 1 / 8 := by
  have hterm_eq : ∀ k : ℕ,
      (ProbabilityTheory.polyStepSize (1 / 4) 1 1 k) ^ 2 =
        (1 / 16 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := fun k ↦ by
    simp only [ProbabilityTheory.polyStepSize_apply, Real.rpow_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hterm_eq, ← Finset.mul_sum]
  suffices hsum : ∑ k ∈ Finset.range t, (1 / ((k : ℝ) + 1) ^ 2) ≤ 2 by linarith
  cases t with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range m, (1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        1 - 1 / ((m : ℝ) + 1) := by
      clear hterm_eq
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : 1 / ((((k + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
            1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
          rw [hcast]
          have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          rw [div_sub_div _ _ hpos1.ne' hpos2.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        push_cast at ih hstep ⊢
        linarith
    rw [show (1 / (((0 : ℕ) : ℝ) + 1) ^ 2) = 1 by norm_num]
    push_cast at htail ⊢
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnn : (0 : ℝ) < 1 / ((m : ℝ) + 1) := div_pos zero_lt_one hpos
    linarith

/-- **(3a) Falsehood of literal constant-batch-size (`b = 1`) i.i.d. stochastic Theorem 5.7**:
under all standing hypotheses (`0 ≤ ℓ_ξ`, `HasLipschitzGrad 1`, `‖g_ξ‖ ≤ 1`, Robbins–Monro
step sizes `h k = 1 / (4 * (k + 1))`, strictly positive truncation tolerance `τ k = 1 / 2 > 0`,
zero truncation error, and constant rank `1`), the expected squared tangent gradient at every
step `t` satisfies `7 / 8 ≤ 𝔼[‖P(Y_t) g_{ξ_t}(Y_t)‖^2]`, so its `Filter.liminf` at `atTop` is
strictly positive (`≥ 7 / 8 ≠ 0`). -/
theorem not_theorem59_iid_constant_batch :
    ∃ (sampleLoss : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → Unit → ℝ)
      (sampleGrad : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ)
      (dataX : Fin 2 → Fin 2) (dataY : Fin 2 → Unit)
      (h τ : ℕ → ℝ) (st₀ : ABCPSIState 2 2),
      (∀ W i y, 0 ≤ sampleLoss W i y) ∧
      (∀ i y, TauCeti.HasLipschitzGrad 1
        (fun W ↦ sampleLoss W i y) (fun W ↦ sampleGrad W i y)) ∧
      (∀ W i y, ‖sampleGrad W i y‖ ≤ 1) ∧
      (∀ W, fullDatasetLoss sampleLoss dataX dataY W = 2) ∧
      (∀ W, fullDatasetGrad sampleGrad dataX dataY W = 0) ∧
      ProbabilityTheory.IsRobbinsMonroStepSize h ∧
      (∀ k, 0 < τ k) ∧
      st₀.r = 1 ∧ st₀.eval.rank = 1 ∧
      (∀ (seq : ℕ → Fin 1 → Fin 2) (t : ℕ),
        let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY (seq k))
          h τ st₀
        (st t).eval.rank = 1 ∧
          ‖(abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t))
              (h t) (τ t) (st t)).1 - (st (t + 1)).eval‖ = 0) ∧
      (∀ t : ℕ,
        (7 / 8 : ℝ) ≤ (2 ^ (t + 1) : ℝ)⁻¹ * ∑ ξ : Fin (t + 1) → Fin 2,
          let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY
            (fun _ ↦ if hk : k < t then Fin.init ξ ⟨k, hk⟩ else 0)) h τ st₀
          ‖(st t).eval.lowRankTangentProj
            (miniBatchGrad (b := 1) sampleGrad dataX dataY
              (fun _ ↦ ξ (Fin.last t)) (st t).eval)‖ ^ 2) ∧
      Filter.liminf (fun t : ℕ ↦ (2 ^ (t + 1) : ℝ)⁻¹ * ∑ ξ : Fin (t + 1) → Fin 2,
          let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY
            (fun _ ↦ if hk : k < t then Fin.init ξ ⟨k, hk⟩ else 0)) h τ st₀
          ‖(st t).eval.lowRankTangentProj
            (miniBatchGrad (b := 1) sampleGrad dataX dataY
              (fun _ ↦ ξ (Fin.last t)) (st t).eval)‖ ^ 2)
        Filter.atTop ≠ 0 := by
  let sampleLoss : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → Unit → ℝ := fun W i _ ↦ iidCounterLoss i W
  let sampleGrad : Matrix (Fin 2) (Fin 2) ℝ → Fin 2 → Unit → Matrix (Fin 2) (Fin 2) ℝ :=
    fun W i _ ↦ iidCounterGrad i W
  let dataX : Fin 2 → Fin 2 := id
  let dataY : Fin 2 → Unit := fun _ ↦ ()
  let h : ℕ → ℝ := ProbabilityTheory.polyStepSize (1 / 4) 1 1
  let τ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hτ_pos : ∀ k, 0 < τ k := fun _ ↦ by norm_num [τ]
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ (hτ_pos k).le
  have hτ_lt : ∀ k, τ k < 1 := fun _ ↦ by norm_num [τ]
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let st₀ : ABCPSIState 2 2 := ⟨1, e₀, e₀, isOrthonormalCols_fin2_e0⟩
  have hE1 : ‖(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    norm_matrix_eq_of_sq zero_le_one (by norm_num [Fin.sum_univ_two])
  have hE2 : ‖(!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 :=
    norm_matrix_eq_of_sq zero_le_one (by norm_num [Fin.sum_univ_two])
  have hloss_nn : ∀ W i y, 0 ≤ sampleLoss W i y := fun W i _ ↦ by
    fin_cases i
    · exact sinLoss_nonneg zero_lt_one (by norm_num) 0 !![0, 0; 1, 0] W
    · exact sinLoss_nonneg zero_lt_one (by norm_num) 0 !![0, 0; -1, 0] W
  have hsmooth : ∀ i y, TauCeti.HasLipschitzGrad 1
      (fun W ↦ sampleLoss W i y) (fun W ↦ sampleGrad W i y) := fun i _ ↦ by
    fin_cases i
    · exact hasLipschitzGrad_sinLoss zero_lt_one 0 !![0, 0; 1, 0] (by rw [hE1]; norm_num)
    · exact hasLipschitzGrad_sinLoss zero_lt_one 0 !![0, 0; -1, 0] (by rw [hE2]; norm_num)
  have hgrad_bd : ∀ W i y, ‖sampleGrad W i y‖ ≤ 1 := fun W i _ ↦ by
    fin_cases i
    · exact (norm_sinGrad_le 1 0 !![0, 0; 1, 0] W).trans_eq hE1
    · exact (norm_sinGrad_le 1 0 !![0, 0; -1, 0] W).trans_eq hE2
  have hneg_inner : ∀ W : Matrix (Fin 2) (Fin 2) ℝ,
      ⟪(!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ), W⟫ =
        -⟪(!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ), W⟫ := fun W ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two]
  have hfull_loss : ∀ W, fullDatasetLoss sampleLoss dataX dataY W = 2 := fun W ↦ by
    rw [fullDatasetLoss_apply, Fin.sum_univ_two]
    simp only [sampleLoss, dataX, id_eq, dataY, iidCounterLoss, sinLoss, sub_zero, Fin.isValue,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, div_one, one_mul, hneg_inner W, Real.sin_neg]
    ring
  have hfull_grad : ∀ W, fullDatasetGrad sampleGrad dataX dataY W = 0 := fun W ↦ by
    rw [fullDatasetGrad_apply, Fin.sum_univ_two]
    simp only [sampleGrad, dataX, id_eq, dataY, iidCounterGrad, sinGrad, sub_zero, Fin.isValue,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, div_one, hneg_inner W, Real.cos_neg]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  have hRM : ProbabilityTheory.IsRobbinsMonroStepSize h :=
    ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one (by norm_num) zero_lt_one
  have hst₀_eval : st₀.eval = !![1, 0; 0, 0] := by
    dsimp only [st₀, e₀]
    rw [ABCPSIState.eval_mk, fin2_e0_mul_e0T]
  have hmb_eq : ∀ b W,
      miniBatchGrad (b := 1) sampleGrad dataX dataY (fun _ : Fin 1 ↦ b) W =
        iidCounterGrad b W := fun b W ↦ by
    simp [miniBatchGrad_apply, sampleGrad, dataX, dataY]
  have hst_seq : ∀ (seq : ℕ → Fin 1 → Fin 2) (t : ℕ),
      let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY (seq k))
        h τ st₀
      (st t).eval.rank = 1 ∧
        ‖(abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t))
            (h t) (τ t) (st t)).1 - (st (t + 1)).eval‖ = 0 := by
    intro seq t
    have hgrad_seq : (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY (seq k)) =
        fun k ↦ iidCounterGrad (seq k 0) := by
      ext k a b
      have h0 : seq k = fun _ ↦ seq k 0 := funext fun j ↦ by fin_cases j; rfl
      rw [h0, hmb_eq]
    have heval := abcPSIIter_iidCounter_eval h τ hτ_nn hτ_lt st₀ hst₀_eval (fun k ↦ seq k 0) t
    rw [← hgrad_seq] at heval
    refine ⟨?_, ?_⟩
    · rw [heval]
      exact rank_one_zero_w_zero _
    · set st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY (seq k))
        h τ st₀
      have hrk_pre :
          (abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t))
            (h t) (τ t) (st t)).1.rank = 1 := by
        rw [abcPSIStep_preTrunc_eq]
        have hst_r : 1 ≤ (st t).r := by
          by_contra hr0
          have hr : (st t).r = 0 := by omega
          have hev0 : (st t).eval = 0 := by
            rw [ABCPSIState.eval_def]; ext i j; simp [Matrix.mul_apply, hr]
          rw [heval] at hev0
          have h00 := congr_fun (congr_fun hev0 0) 0
          simp at h00
        have hproj := basisProj_canonicalOrthoAug_fin2 hst_r (st t).K
          (abcEulerKStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t))
            (h t) (st t).K (st t).V)
        have h0 : seq t = fun _ ↦ seq t 0 := funext fun j ↦ by fin_cases j; rfl
        rw [hproj, Matrix.one_mul, heval, h0, hmb_eq, iidCounterGrad_eval (seq t 0)]
        let w := iidWSeq h t (fun j : Fin t ↦ seq j.1 0)
        have hmat :
            (!![1, 0; w, 0] : Matrix (Fin 2) (Fin 2) ℝ) -
              h t • !![0, 0; if seq t 0 = 0 then Real.cos w else -Real.cos w, 0] =
            !![1, 0; w - h t * (if seq t 0 = 0 then Real.cos w else -Real.cos w), 0] := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [smul_eq_mul]
        rw [hmat]
        exact rank_one_zero_w_zero _
      have heq_eval := abcPSIStep_eval_eq_fst_of_rank_one
        (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t)) (h t) (hτ_nn t) (hτ_lt t)
        (st t) hrk_pre
      rw [show st (t + 1) = (abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (seq t))
        (h t) (τ t) (st t)).2 from abcPSIIter_succ _ _ _ _ _, heq_eval, sub_self, norm_zero]
  let expTan : ℕ → ℝ := fun t ↦ (2 ^ (t + 1) : ℝ)⁻¹ * (∑ ξ : Fin (t + 1) → Fin 2,
    let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY
      (fun _ ↦ if hk : k < t then Fin.init ξ ⟨k, hk⟩ else 0)) h τ st₀
    ‖(st t).eval.lowRankTangentProj
      (miniBatchGrad (b := 1) sampleGrad dataX dataY
        (fun _ ↦ ξ (Fin.last t)) (st t).eval)‖ ^ 2)
  have hterm_eq : ∀ (t : ℕ) (ξ : Fin (t + 1) → Fin 2),
      let st := abcPSIIter (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY
        (fun _ ↦ if hk : k < t then Fin.init ξ ⟨k, hk⟩ else 0)) h τ st₀
      ‖(st t).eval.lowRankTangentProj
        (miniBatchGrad (b := 1) sampleGrad dataX dataY
          (fun _ ↦ ξ (Fin.last t)) (st t).eval)‖ ^ 2 =
        Real.cos (iidWSeq h t (Fin.init ξ)) ^ 2 := fun t ξ ↦ by
    let seq : ℕ → Fin 2 := fun k ↦ if hk : k < t then Fin.init ξ ⟨k, hk⟩ else 0
    have hgrad_seq :
        (fun k ↦ miniBatchGrad (b := 1) sampleGrad dataX dataY (fun _ ↦ seq k)) =
          fun k ↦ iidCounterGrad (seq k) := funext fun k ↦ funext fun _ ↦ by rw [hmb_eq]
    have heval := abcPSIIter_iidCounter_eval h τ hτ_nn hτ_lt st₀ hst₀_eval seq t
    have hsub : (fun j : Fin t ↦ seq j.1) = Fin.init ξ := by ext j; simp [seq, j.2]
    rw [hsub, ← hgrad_seq] at heval
    dsimp only
    rw [heval, hmb_eq, iidCounterGrad_eval, norm_lowRankTangentProj_iid]
    split_ifs <;> simp [sq]
  have hexp_ge : ∀ t : ℕ, (7 / 8 : ℝ) ≤ expTan t := fun t ↦ by
    dsimp only [expTan]
    simp_rw [hterm_eq t]
    have hcos_ge : ∀ ξ : Fin (t + 1) → Fin 2,
        1 - iidWSeq h t (Fin.init ξ) ^ 2 ≤ Real.cos (iidWSeq h t (Fin.init ξ)) ^ 2 := fun ξ ↦ by
      have h1 : Real.cos (iidWSeq h t (Fin.init ξ)) ^ 2 =
          1 - Real.sin (iidWSeq h t (Fin.init ξ)) ^ 2 := Real.cos_sq' _
      have h2 : Real.sin (iidWSeq h t (Fin.init ξ)) ^ 2 ≤ iidWSeq h t (Fin.init ξ) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs (iidWSeq h t (Fin.init ξ))]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      linarith
    have hsum_ge :
        ∑ ξ : Fin (t + 1) → Fin 2, (1 - iidWSeq h t (Fin.init ξ) ^ 2) =
          2 ^ (t + 1) - 2 * ∑ η : Fin t → Fin 2, iidWSeq h t η ^ 2 := by
      have hsnoc : ∑ ξ : Fin (t + 1) → Fin 2, (1 - iidWSeq h t (Fin.init ξ) ^ 2) =
          ∑ p : Fin 2 × (Fin t → Fin 2), (1 - iidWSeq h t p.2 ^ 2) :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin 2))
          (fun p ↦ 1 - iidWSeq h t p.2 ^ 2)
          (fun ξ ↦ 1 - iidWSeq h t (Fin.init ξ) ^ 2)
          (fun p ↦ by simp [Fin.snocEquiv])).symm
      rw [hsnoc, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hw2_bd : (2 ^ t : ℝ)⁻¹ * ∑ η : Fin t → Fin 2, iidWSeq h t η ^ 2 ≤ 1 / 8 :=
      (iidWSeq_sum_sq_le h t).trans (sum_range_polyStepSize_sq_le t)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    calc (7 / 8 : ℝ)
        ≤ 1 - (2 ^ t : ℝ)⁻¹ * ∑ η : Fin t → Fin 2, iidWSeq h t η ^ 2 := by linarith
      _ = (2 ^ (t + 1) : ℝ)⁻¹ * (2 ^ (t + 1) - 2 * ∑ η : Fin t → Fin 2, iidWSeq h t η ^ 2) := by
          rw [pow_succ']; field_simp
      _ = (2 ^ (t + 1) : ℝ)⁻¹ * ∑ ξ : Fin (t + 1) → Fin 2, (1 - iidWSeq h t (Fin.init ξ) ^ 2) := by
          rw [hsum_ge]
      _ ≤ (2 ^ (t + 1) : ℝ)⁻¹ *
            ∑ ξ : Fin (t + 1) → Fin 2, Real.cos (iidWSeq h t (Fin.init ξ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ ↦ hcos_ge ξ)
            (inv_nonneg.mpr hpow_pos.le)
  have hle_one : ∀ t : ℕ, expTan t ≤ 1 := fun t ↦ by
    dsimp only [expTan]
    simp_rw [hterm_eq t]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    calc (2 ^ (t + 1) : ℝ)⁻¹ * ∑ ξ : Fin (t + 1) → Fin 2,
            Real.cos (iidWSeq h t (Fin.init ξ)) ^ 2
        ≤ (2 ^ (t + 1) : ℝ)⁻¹ * ∑ _ξ : Fin (t + 1) → Fin 2, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Real.cos_sq_le_one _)
            (inv_nonneg.mpr hpow_pos.le)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          push_cast; exact inv_mul_cancel₀ hpow_pos.ne'
  have hlim_ne : Filter.liminf expTan Filter.atTop ≠ 0 := by
    have hge_lim : (7 / 8 : ℝ) ≤ Filter.liminf expTan Filter.atTop := by
      refine Filter.le_liminf_of_le ⟨1, fun a ha ↦ ?_⟩ (Filter.Eventually.of_forall hexp_ge)
      obtain ⟨t, ht⟩ := ((Filter.eventually_map.mp ha).and
        (Filter.Eventually.of_forall hle_one)).exists
      exact ht.1.trans ht.2
    linarith
  refine ⟨sampleLoss, sampleGrad, dataX, dataY, h, τ, st₀, hloss_nn, hsmooth, hgrad_bd,
    hfull_loss, hfull_grad, hRM, hτ_pos, rfl, ?_, hst_seq, hexp_ge, hlim_ne⟩
  rw [hst₀_eval]
  exact rank_one_zero_w_zero 0

private theorem mulVec_eq_zero_of_basisProj_fin3 {U_hat : Matrix (Fin 3) (Fin 2) ℝ}
    (hU : U_hat.IsOrthonormalCols) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.IsOrthonormalCols)
    (h0 : basisProj U_hat *ᵥ (fun i ↦ Q i 0) = fun i ↦ Q i 0)
    (h1 : basisProj U_hat *ᵥ (fun i ↦ Q i 1) = fun i ↦ Q i 1) :
    basisProj U_hat *ᵥ (fun i ↦ Q i 2) = 0 := by
  let P := basisProj U_hat
  have hQ_sq : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hQ)
  have htr_P : P.trace = 2 := by
    dsimp only [P]; rw [basisProj_def, Matrix.trace_mul_comm, Matrix.isOrthonormalCols_iff.mp hU]
    simp
  have htr_Q : (Qᵀ * P * Q).trace = 2 := by
    calc (Qᵀ * P * Q).trace = (Qᵀ * (P * Q)).trace := by rw [Matrix.mul_assoc]
      _ = (P * (Q * Qᵀ)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = 2 := by rw [hQ_sq, Matrix.mul_one, htr_P]
  have hdiag : ∀ j : Fin 3, (Qᵀ * P * Q) j j =
      (fun i ↦ Q i j) ⬝ᵥ (P *ᵥ (fun i ↦ Q i j)) := fun j ↦ by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have h00 : (Qᵀ * P * Q) 0 0 = 1 := by
    rw [hdiag 0, h0]
    simpa [Matrix.mul_apply, dotProduct] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ) 0) 0
  have h11 : (Qᵀ * P * Q) 1 1 = 1 := by
    rw [hdiag 1, h1]
    simpa [Matrix.mul_apply, dotProduct] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ) 1) 1
  have h22 : (Qᵀ * P * Q) 2 2 = ∑ k : Fin 2, (U_hatᵀ *ᵥ (fun i ↦ Q i 2)) k ^ 2 := by
    rw [hdiag 2]; dsimp only [P]; rw [basisProj_def, ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, sq]; ring
  have htr_sum : (Qᵀ * P * Q).trace =
      (Qᵀ * P * Q) 0 0 + (Qᵀ * P * Q) 1 1 + (Qᵀ * P * Q) 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hsq_zero : ∑ k : Fin 2, (U_hatᵀ *ᵥ (fun i ↦ Q i 2)) k ^ 2 = 0 := by linarith
  have hvec_zero : U_hatᵀ *ᵥ (fun i ↦ Q i 2) = 0 := by
    ext k
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg _)).mp hsq_zero k (Finset.mem_univ k))
  rw [basisProj_def, ← Matrix.mulVec_mulVec, hvec_zero, Matrix.mulVec_zero]

/-- **(3b) Correlation bias of `P_{\widehat U_1(ξ)}` on `fullDatasetLoss`**: on
`m = 3, n = 2, r = 1` with dataset size `s = 2` and batch size `b = 1` (`0 < sampleLoss`,
`HasLipschitzGrad 1`, bounded gradients, and rank-`1` `Y₀`), the expected inner product between
`fullDatasetGrad` and `basisProj U_hat * miniBatchGrad ... ξ Y₀` equals `-599 / 4 < 0`, and for
every truncation tolerance `τ > 0` one pre-truncation `abcPSIStep` strictly increases
`fullDatasetLoss` in expectation. -/
theorem exists_neg_expected_inner_fullGrad_augProj_miniBatchGrad :
    ∃ (sampleLoss : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → Unit → ℝ)
      (sampleGrad : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → Unit → Matrix (Fin 3) (Fin 2) ℝ)
      (dataX : Fin 2 → Fin 2) (dataY : Fin 2 → Unit)
      (K₀ : Matrix (Fin 3) (Fin 1) ℝ) (V₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (hV₀ : V₀.IsOrthonormalCols),
      let st₀ : ABCPSIState 3 2 := ⟨1, K₀, V₀, hV₀⟩
      (∀ W i y, 0 < sampleLoss W i y) ∧
      (∀ i y, TauCeti.HasLipschitzGrad 1
        (fun W ↦ sampleLoss W i y) (fun W ↦ sampleGrad W i y)) ∧
      TauCeti.HasLipschitzGrad 1
        (fullDatasetLoss sampleLoss dataX dataY)
        (fullDatasetGrad sampleGrad dataX dataY) ∧
      (∀ W i y, ‖sampleGrad W i y‖ ≤ 51) ∧
      st₀.eval.rank = 1 ∧
      (2 : ℝ)⁻¹ * ∑ ξ : Fin 1 → Fin 2,
        ⟪fullDatasetGrad sampleGrad dataX dataY st₀.eval,
          basisProj (canonicalOrthoAug K₀
            (abcEulerKStep (miniBatchGrad sampleGrad dataX dataY ξ) 1 K₀ V₀)) *
            miniBatchGrad sampleGrad dataX dataY ξ st₀.eval⟫ = -599 / 4 ∧
      (2 : ℝ)⁻¹ * ∑ ξ : Fin 1 → Fin 2,
        ⟪fullDatasetGrad sampleGrad dataX dataY st₀.eval,
          basisProj (canonicalOrthoAug K₀
            (abcEulerKStep (miniBatchGrad sampleGrad dataX dataY ξ) 1 K₀ V₀)) *
            miniBatchGrad sampleGrad dataX dataY ξ st₀.eval⟫ < 0 ∧
      ∀ τ : ℝ, 0 < τ →
        fullDatasetLoss sampleLoss dataX dataY st₀.eval <
          (2 : ℝ)⁻¹ * ∑ ξ : Fin 1 → Fin 2,
            fullDatasetLoss sampleLoss dataX dataY
              (abcPSIStep (miniBatchGrad sampleGrad dataX dataY ξ) 1 τ st₀).1 := by
  let G₀ : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 1, 10; 0, 50]
  let G₁ : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; -1, -30; -1, 10]
  let K₀ : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
  let V₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let Y₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
  let sampleLoss : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → Unit → ℝ := fun W i _ ↦
    sinLoss 200000 100000 Y₀ (if i = 0 then G₀ else G₁) W
  let sampleGrad : Matrix (Fin 3) (Fin 2) ℝ → Fin 2 → Unit → Matrix (Fin 3) (Fin 2) ℝ :=
    fun W i _ ↦ sinGrad 100000 Y₀ (if i = 0 then G₀ else G₁) W
  let dataX : Fin 2 → Fin 2 := id
  let dataY : Fin 2 → Unit := fun _ ↦ ()
  let st₀ : ABCPSIState 3 2 := ⟨1, K₀, V₀, isOrthonormalCols_fin2_e0⟩
  have hKY₀ : K₀ * V₀ᵀ = Y₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₀, V₀, Y₀, Matrix.mul_apply]
  have hst₀_eval : st₀.eval = Y₀ := by
    rw [ABCPSIState.eval_mk, hKY₀]
  have hG₀_norm : ‖G₀‖ = 51 :=
    norm_matrix_eq_of_sq (by norm_num) (by norm_num [G₀, Fin.sum_univ_three, Fin.sum_univ_two])
  have hG₁_sq : ‖G₁‖ ^ 2 = 1002 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [G₁, Fin.sum_univ_three, Fin.sum_univ_two]
  have hG₁_le : ‖G₁‖ ≤ 51 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    linarith [hG₁_sq]
  have hloss_pos : ∀ W i y, 0 < sampleLoss W i y := fun W i _ ↦
    sinLoss_pos (by norm_num) (by norm_num) Y₀ (if i = 0 then G₀ else G₁) W
  have hsmooth_sample : ∀ i y, TauCeti.HasLipschitzGrad 1
      (fun W ↦ sampleLoss W i y) (fun W ↦ sampleGrad W i y) := fun i _ ↦ by
    fin_cases i
    · exact hasLipschitzGrad_sinLoss (by norm_num) Y₀ G₀ (by rw [hG₀_norm]; norm_num)
    · exact hasLipschitzGrad_sinLoss (by norm_num) Y₀ G₁ (by rw [hG₁_sq]; norm_num)
  have hsmooth_full : TauCeti.HasLipschitzGrad 1
      (fullDatasetLoss sampleLoss dataX dataY)
      (fullDatasetGrad sampleGrad dataX dataY) := by
    refine ⟨zero_le_one, fun W ↦ ?_, fun x y ↦ ?_⟩
    · refine hasFDerivAt_const_smul_add
        (fun w ↦ by simp [fullDatasetLoss_apply, Fin.sum_univ_two, dataX, dataY])
        ((hsmooth_sample 0 ()).hasFDerivAt W) ((hsmooth_sample 1 ()).hasFDerivAt W)
        fun v ↦ ?_
      simp only [fullDatasetGrad_apply, Fin.sum_univ_two, dataX, id_eq, dataY]
      rw [frobenius_inner_smul_left_matrix, inner_add_left]; norm_num
    · simp only [fullDatasetGrad_apply, Fin.sum_univ_two, dataX, id_eq, dataY, ← smul_sub]
      rw [show (sampleGrad x 0 () + sampleGrad x 1 ()) - (sampleGrad y 0 () + sampleGrad y 1 ()) =
          (sampleGrad x 0 () - sampleGrad y 0 ()) + (sampleGrad x 1 () - sampleGrad y 1 ()) by abel,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h0 := (hsmooth_sample 0 ()).lipschitz x y
      have h1 := (hsmooth_sample 1 ()).lipschitz x y
      have htr := norm_add_le (sampleGrad x 0 () - sampleGrad y 0 ())
        (sampleGrad x 1 () - sampleGrad y 1 ())
      linarith
  have hgrad_bd : ∀ W i y, ‖sampleGrad W i y‖ ≤ 51 := fun W i _ ↦ by
    fin_cases i
    · exact (norm_sinGrad_le 100000 Y₀ G₀ W).trans_eq hG₀_norm
    · exact (norm_sinGrad_le 100000 Y₀ G₁ W).trans hG₁_le
  have hrank : st₀.eval.rank = 1 := by
    rw [ABCPSIState.eval_mk]
    exact rank_mul_finOne_eq_one K₀ V₀ (by simp [K₀]) (by simp [V₀])
  have hmb_eval : ∀ i : Fin 2,
      miniBatchGrad (b := 1) sampleGrad dataX dataY (fun _ : Fin 1 ↦ i) Y₀ =
        if i = 0 then G₀ else G₁ := fun i ↦ by
    simp [miniBatchGrad_apply, sampleGrad, sinGrad, dataX, dataY]
  have hfull_grad_Y₀ : fullDatasetGrad sampleGrad dataX dataY Y₀ = (2 : ℝ)⁻¹ • (G₀ + G₁) := by
    simp [fullDatasetGrad_apply, Fin.sum_univ_two, sampleGrad, sinGrad, dataX, dataY]
  let U0 := canonicalOrthoAug K₀ (abcEulerKStep (fun _ ↦ G₀) 1 K₀ V₀)
  let U1 := canonicalOrthoAug K₀ (abcEulerKStep (fun _ ↦ G₁) 1 K₀ V₀)
  have hU0_aug : IsOrthoAugmentation K₀ (abcEulerKStep (fun _ ↦ G₀) 1 K₀ V₀) U0 :=
    isOrthoAugmentation_canonicalOrthoAug _ _
  have hU1_aug : IsOrthoAugmentation K₀ (abcEulerKStep (fun _ ↦ G₁) 1 K₀ V₀) U1 :=
    isOrthoAugmentation_canonicalOrthoAug _ _
  have hK0_eq : abcEulerKStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (fun _ ↦ 0)) 1 K₀ V₀ =
      abcEulerKStep (fun _ ↦ G₀) 1 K₀ V₀ := by
    rw [abcEulerKStep_apply, abcEulerKStep_apply, hKY₀, hmb_eval 0]; rfl
  have hK1_eq : abcEulerKStep (miniBatchGrad (b := 1) sampleGrad dataX dataY (fun _ ↦ 1)) 1 K₀ V₀ =
      abcEulerKStep (fun _ ↦ G₁) 1 K₀ V₀ := by
    rw [abcEulerKStep_apply, abcEulerKStep_apply, hKY₀, hmb_eval 1]; rfl
  have hP0_e0 : basisProj U0 *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    ext i; have h := congr_fun (congr_fun hU0_aug.basisProj_mul_left i) 0
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, K₀, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hP0_e1 : basisProj U0 *ᵥ ![0, 1, 0] = ![0, 1, 0] := by
    have hK1 : abcEulerKStep (fun _ ↦ G₀) 1 K₀ V₀ = !![1; -1; 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [abcEulerKStep_apply, K₀, V₀, G₀]
    have h01 : basisProj U0 *ᵥ ![1, -1, 0] = ![1, -1, 0] := by
      ext i; have h := congr_fun (congr_fun hU0_aug.basisProj_mul_right i) 0; rw [hK1] at h
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] using h
    ext i; have h := congr_fun h01 i; have h0 := congr_fun hP0_e0 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at h h0 ⊢
    fin_cases i <;> simp at h h0 ⊢ <;> linarith
  have hP0_e2 : basisProj U0 *ᵥ ![0, 0, 1] = 0 := by
    have hc0 : (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0) = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [Matrix.one_apply]
    have hc1 : (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1) = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.one_apply]
    have hc2 : (fun i ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [Matrix.one_apply]
    have h := mulVec_eq_zero_of_basisProj_fin3 (isOrthoAugmentation_iff.mp hU0_aug).1 1
      Matrix.isOrthonormalCols_one (by rw [hc0]; exact hP0_e0) (by rw [hc1]; exact hP0_e1)
    rwa [hc2] at h
  have hP0_G₀ : basisProj U0 * G₀ = !![0, 0; 1, 10; 0, 0] := by
    ext i j; have hc1 := congr_fun hP0_e1 i; have hz := congr_fun hP0_e2 i
    fin_cases j
    · fin_cases i <;>
        simpa [G₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hc1
    · simp only [G₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue] at hc1 hz ⊢
      fin_cases i <;> simp at hc1 hz ⊢ <;> linarith
  have hP1_e0 : basisProj U1 *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    ext i; have h := congr_fun (congr_fun hU1_aug.basisProj_mul_left i) 0
    fin_cases i <;>
      simpa [Matrix.mulVec, dotProduct, K₀, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hP1_e12 : basisProj U1 *ᵥ ![0, 1, 1] = ![0, 1, 1] := by
    have hK1 : abcEulerKStep (fun _ ↦ G₁) 1 K₀ V₀ = !![1; 1; 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [abcEulerKStep_apply, K₀, V₀, G₁]
    have h11 : basisProj U1 *ᵥ ![1, 1, 1] = ![1, 1, 1] := by
      ext i; have h := congr_fun (congr_fun hU1_aug.basisProj_mul_right i) 0; rw [hK1] at h
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] using h
    ext i; have h := congr_fun h11 i; have h0 := congr_fun hP1_e0 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at h h0 ⊢
    fin_cases i <;> simp at h h0 ⊢ <;> linarith
  have hP1_e1_sub_e2 : basisProj U1 *ᵥ ![0, 1, -1] = 0 := by
    let s2 : ℝ := √2
    have hs2_ne : s2 ≠ 0 := by positivity
    have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, 0, 0; 0, 1 / s2, 1 / s2; 0, 1 / s2, -1 / s2]
    have hQ : Q.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [hs2_ne] <;> nlinarith [hs2_sq]
    have hq0_col : (fun i ↦ Q i 0) = ![1, 0, 0] := by ext i; fin_cases i <;> simp [Q]
    have hq0 : basisProj U1 *ᵥ (fun i ↦ Q i 0) = fun i ↦ Q i 0 := by rw [hq0_col]; exact hP1_e0
    have hq1 : basisProj U1 *ᵥ (fun i ↦ Q i 1) = fun i ↦ Q i 1 := by
      have hsm : (fun i ↦ Q i 1) = (1 / s2) • ![0, 1, 1] := by ext i; fin_cases i <;> simp [Q]
      rw [hsm, Matrix.mulVec_smul, hP1_e12]
    have hq2 := mulVec_eq_zero_of_basisProj_fin3
      (isOrthoAugmentation_iff.mp hU1_aug).1 Q hQ hq0 hq1
    have hsm2 : ![0, 1, -1] = s2 • (fun i ↦ Q i 2) := by
      ext i; fin_cases i <;> simp [Q, div_eq_mul_inv, mul_comm, hs2_ne]
    rw [hsm2, Matrix.mulVec_smul, hq2, smul_zero]
  have hP1_G₁ : basisProj U1 * G₁ = !![0, 0; -1, -10; -1, -10] := by
    ext i j; have hp := congr_fun hP1_e12 i; have hm := congr_fun hP1_e1_sub_e2 i
    fin_cases j
    · simp only [G₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue] at hp ⊢
      fin_cases i <;> simp at hp ⊢ <;> linarith
    · simp only [G₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue] at hp hm ⊢
      fin_cases i <;> simp at hp hm ⊢ <;> linarith
  have hsum_eq : ∀ f : (Fin 1 → Fin 2) → ℝ,
      ∑ ξ : Fin 1 → Fin 2, f ξ = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
    intro f
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
      f (fun i ↦ f (fun _ ↦ i)) (fun ξ ↦ congrArg f (funext fun k ↦ by fin_cases k; rfl)),
      Fin.sum_univ_two]
  have hinner_eq : (2 : ℝ)⁻¹ * ∑ ξ : Fin 1 → Fin 2,
      ⟪fullDatasetGrad sampleGrad dataX dataY st₀.eval,
        basisProj (canonicalOrthoAug K₀
          (abcEulerKStep (miniBatchGrad sampleGrad dataX dataY ξ) 1 K₀ V₀)) *
          miniBatchGrad sampleGrad dataX dataY ξ st₀.eval⟫ = -599 / 4 := by
    rw [hsum_eq, hst₀_eval, hK0_eq, hK1_eq, hmb_eval 0, hmb_eval 1, hfull_grad_Y₀]
    change (2 : ℝ)⁻¹ * (⟪(2 : ℝ)⁻¹ • (G₀ + G₁), basisProj U0 * G₀⟫ +
      ⟪(2 : ℝ)⁻¹ • (G₀ + G₁), basisProj U1 * G₁⟫) = -599 / 4
    rw [hP0_G₀, hP1_G₁, frobenius_inner_smul_left_matrix, frobenius_inner_smul_left_matrix,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    norm_num [G₀, G₁, Fin.sum_univ_three, Fin.sum_univ_two]
  have hloss_lt : ∀ τ : ℝ, 0 < τ →
      fullDatasetLoss sampleLoss dataX dataY st₀.eval <
        (2 : ℝ)⁻¹ * ∑ ξ : Fin 1 → Fin 2,
          fullDatasetLoss sampleLoss dataX dataY
            (abcPSIStep (miniBatchGrad sampleGrad dataX dataY ξ) 1 τ st₀).1 := by
    intro τ _
    rw [hsum_eq, hst₀_eval]
    have hL_Y₀ : fullDatasetLoss sampleLoss dataX dataY Y₀ = 200000 := by
      simp [fullDatasetLoss_apply, Fin.sum_univ_two, sampleLoss, sinLoss, dataX, dataY]
    have hstep0 : (abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY
        (fun _ ↦ 0)) 1 τ st₀).1 = Y₀ - basisProj U0 * G₀ := by
      rw [abcPSIStep_preTrunc_eq, hst₀_eval, hK0_eq, hmb_eval 0, one_smul]; rfl
    have hstep1 : (abcPSIStep (miniBatchGrad (b := 1) sampleGrad dataX dataY
        (fun _ ↦ 1)) 1 τ st₀).1 = Y₀ - basisProj U1 * G₁ := by
      rw [abcPSIStep_preTrunc_eq, hst₀_eval, hK1_eq, hmb_eval 1, one_smul]; rfl
    have hsin_lb : ∀ t : ℝ, t - t ^ 2 / 2 ≤ Real.sin t := fun t ↦ by
      have h := abs_sin_sub_le_half_sq t; rw [abs_le] at h; linarith
    have hL_step0 : 200099 ≤ fullDatasetLoss sampleLoss dataX dataY (Y₀ - basisProj U0 * G₀) := by
      have d00 : ⟪G₀, (Y₀ - basisProj U0 * G₀) - Y₀⟫ = -101 := by
        rw [sub_sub_cancel_left, inner_neg_right, hP0_G₀, Matrix.frobenius_real_inner_eq_sum_mul]
        norm_num [G₀, Fin.sum_univ_three, Fin.sum_univ_two]
      have d01 : ⟪G₁, (Y₀ - basisProj U0 * G₀) - Y₀⟫ = 301 := by
        rw [sub_sub_cancel_left, inner_neg_right, hP0_G₀, Matrix.frobenius_real_inner_eq_sum_mul]
        norm_num [G₁, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [fullDatasetLoss_apply, Fin.sum_univ_two, sampleLoss, sinLoss, dataX, dataY,
        id_eq, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, d00, d01]
      linarith [hsin_lb ((-101 : ℝ) / 100000), hsin_lb ((301 : ℝ) / 100000)]
    have hL_step1 : 200198 ≤ fullDatasetLoss sampleLoss dataX dataY (Y₀ - basisProj U1 * G₁) := by
      have d10 : ⟪G₀, (Y₀ - basisProj U1 * G₁) - Y₀⟫ = 601 := by
        rw [sub_sub_cancel_left, inner_neg_right, hP1_G₁, Matrix.frobenius_real_inner_eq_sum_mul]
        norm_num [G₀, Fin.sum_univ_three, Fin.sum_univ_two]
      have d11 : ⟪G₁, (Y₀ - basisProj U1 * G₁) - Y₀⟫ = -202 := by
        rw [sub_sub_cancel_left, inner_neg_right, hP1_G₁, Matrix.frobenius_real_inner_eq_sum_mul]
        norm_num [G₁, Fin.sum_univ_three, Fin.sum_univ_two]
      simp only [fullDatasetLoss_apply, Fin.sum_univ_two, sampleLoss, sinLoss, dataX, dataY,
        id_eq, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, d10, d11]
      linarith [hsin_lb ((601 : ℝ) / 100000), hsin_lb ((-202 : ℝ) / 100000)]
    rw [hL_Y₀, hstep0, hstep1]; linarith
  exact ⟨sampleLoss, sampleGrad, dataX, dataY, K₀, V₀, isOrthonormalCols_fin2_e0, hloss_pos,
    hsmooth_sample, hsmooth_full, hgrad_bd, hrank, hinner_eq, by linarith, hloss_lt⟩

/-- **(3c) TeX line 745 truncation Lipschitz slip (`c_l` vs `B`)**: concrete counterexample
with `c_l = 1 / 100`, `B = 1`, `0 ≤ ℓ`, `HasLipschitzGrad c_l ℓ g`, `∀ W, ‖g W‖ ≤ B`, and
rank-`1` `Y` satisfying `c_l * ‖Y - Y_hat‖ < ℓ Y - ℓ Y_hat`. -/
theorem exists_not_theorem59_truncation_lip_coeff :
    ∃ (c_l B : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat Y : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ (∀ W, 0 ≤ ℓ W) ∧ TauCeti.HasLipschitzGrad c_l ℓ g ∧
        (∀ W, ‖g W‖ ≤ B) ∧ Y.rank = 1 ∧
        c_l * ‖Y - Y_hat‖ < ℓ Y - ℓ Y_hat := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let ℓ := sinLoss 100 100 0 E
  let g := sinGrad 100 0 E
  let Y_hat : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![100 * (Real.pi / 6), 0; 0, 0]
  have hsmooth : TauCeti.HasLipschitzGrad (1 / 100) ℓ g :=
    hasLipschitzGrad_sinLoss (by norm_num) 0 E (by rw [norm_e00_fin2]; norm_num)
  have hrank : Y.rank = 1 := by
    have hfac : Y =
        (!![100 * (Real.pi / 6); 0] : Matrix (Fin 2) (Fin 1) ℝ) *
          (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply]
    rw [hfac]
    exact rank_mul_finOne_eq_one _ _ (by simp) (by simp)
  refine ⟨1 / 100, 1, ℓ, g, Y_hat, Y, by norm_num, zero_lt_one,
    fun W ↦ sinLoss_nonneg (by norm_num) le_rfl 0 E W, hsmooth,
    fun W ↦ (norm_sinGrad_le 100 0 E W).trans_eq norm_e00_fin2, hrank, ?_⟩
  have hY_hat : ℓ Y_hat = 100 := by simp [ℓ, sinLoss, Y_hat]
  have hY : ℓ Y = 150 := by
    have hinner : ⟪E, Y - 0⟫ = 100 * (Real.pi / 6) := by
      rw [sub_zero, Matrix.frobenius_real_inner_eq_sum_mul]; simp [E, Y, Fin.sum_univ_two]
    have hdiv : 100 * (Real.pi / 6) / 100 = Real.pi / 6 := by ring
    simp only [ℓ, sinLoss, hinner, hdiv, Real.sin_pi_div_six]; norm_num
  have hnorm : ‖Y - Y_hat‖ = 100 * (Real.pi / 6) := by
    have hpi0 : 0 ≤ 100 * (Real.pi / 6) := by linarith [Real.pi_gt_three]
    refine (sq_eq_sq₀ (norm_nonneg _) hpi0).mp ?_
    rw [sub_zero, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Y, Fin.sum_univ_two, sq]
  rw [hY_hat, hY, hnorm]
  linarith [Real.pi_lt_four]

/-- Negation of TeX line 745's `ℓ Y - ℓ Y_hat ≤ c_l * ‖Y - Y_hat‖` bound. -/
theorem not_theorem59_truncation_lip_coeff :
    ¬ ∀ (c_l B : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l → 0 < B → (∀ W, 0 ≤ ℓ W) → TauCeti.HasLipschitzGrad c_l ℓ g →
        (∀ W, ‖g W‖ ≤ B) →
        ∀ Y_hat Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
          ℓ Y - ℓ Y_hat ≤ c_l * ‖Y - Y_hat‖ := by
  intro hall
  obtain ⟨c_l, B, ℓ, g, Y_hat, Y, hc, hB, hnn, hsm, hbd, hrk, hlt⟩ :=
    exists_not_theorem59_truncation_lip_coeff
  linarith [hall c_l B ℓ g hc hB hnn hsm hbd Y_hat Y hrk]

end Papers.arxiv_2502_03006
