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

public import Papers.arxiv_2502_03006.ABCPSIRobustnessAndDescent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples and Non-Vacuity Checks (`arXiv:2502.03006`)

This module formalizes concrete, genuine-carrier counterexamples refuting the literal false
claims and sign/exponent/scaling slips in
`Augmented_backward_corr_PSI.tex` under ALL standing Assumptions
A1–A4 (`0 < c_l`, `0 < B`, `0 < ε`, `0 < δ`, `0 < ϑ`) and non-degenerate rank-`1` low-rank
matrices (`m = 2, n = 2, r = 1` or `m = 3, n = 2, r = 1`), all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Lemma 5.5 (`\label{lemma:loss}`, TeX line 675) inner-product sign slip**:
   `exists_not_lemma57_signed_ineq` and `not_lemma57_signed_ineq` refute the paper's negated
   inner-product bound `ℓ Z₁ ≤ ℓ Z₂ - ⟪g Z₂, Z₁ - Z₂⟫ + (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2`.
2. **Theorem 5.4 (`\label{theorem:Robust_aB_PSI}`, TeX lines 657 and 568) truncation &
   unamplified global slips**:
   - `exists_not_theorem56_local_div_h` and `not_theorem56_local_div_h` refute the local bound
     with `ϑ / h` in place of `ϑ` using `r_hat = 2 * r = 2` and rank-`1` `Y₁`.
   - `not_theorem56_global_unamplified_eps`, `not_theorem56_global_unamplified_theta_div_h`, and
     `not_theorem56_global_unamplified` refute the unamplified `ε + c₁ * h + c₂ * δ + ϑ / h`
     global bound for arbitrary `0 < c_l`, `0 < B`, `1 < T` with `r_hat = 2` and rank-`1` iterates.
3. **Non-vacuity & repaired-bound contrast (`nonvacuous_repaired_bounds_on_errata_witnesses`)**:
   instantiates the repaired `loss_le_add_inner_add_half_mul_norm_sq`,
   `norm_abcPSIStep_sub_gradFlow_le`, and `norm_abcPSIStep_traj_sub_gradFlow_le_horizon` theorems
   from `ABCPSIRobustnessAndDescent.lean` directly on the concrete Lemma 5.5 and Theorem 5.4
   counterexample witnesses.

(Theorem 5.7 counterexamples reside in `Papers.arxiv_2502_03006.ErrataConvergence`.)
-/

public section

namespace Papers.arxiv_2502_03006

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 0. Private Helpers: Smooth Sinusoids, Constant Flows, Rank-1 Matrices, and 3×2 Trace -/

private theorem hasLipschitzGrad_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad c (fun _ : E ↦ (0 : ℝ)) (fun _ : E ↦ (0 : E)) :=
  ⟨hc, fun x ↦ by simpa using hasFDerivAt_const (0 : ℝ) x,
    fun x y ↦ by simpa using mul_nonneg hc (norm_nonneg (x - y))⟩

private theorem hasLipschitzGrad_inner_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E) :
    TauCeti.HasLipschitzGrad 1 (fun W ↦ ⟪G, W⟫) (fun _ ↦ G) :=
  ⟨zero_le_one, fun _ ↦ (innerSL ℝ G).hasFDerivAt, fun _ _ ↦ by simp⟩

private theorem hasDerivAt_const_matrix {m n : ℕ} (t : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun _ : ℝ ↦ A) 0 t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t (A i j)

private theorem frobenius_inner_smul_left_matrix {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪c • A, B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private theorem frobenius_inner_smul_right_matrix {m n : ℕ} (c : ℝ)
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪A, c • B⟫ = c * ⟪A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]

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

private theorem gradFlow_const_eq {m n : ℕ} {c_l : ℝ}
    {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ} (G : Matrix (Fin m) (Fin n) ℝ)
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ (fun _ ↦ G)) (t : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth t W₀ = W₀ - t • G := by
  rw [gradFlow_eq_sub_integral hsmooth t W₀, intervalIntegral.integral_const, sub_zero]

private theorem norm_sub_lowRankTangentProj_le_norm {m n : ℕ} (Y G : Matrix (Fin m) (Fin n) ℝ) :
    ‖G - Y.lowRankTangentProj G‖ ≤ ‖G‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.matrixFrobNorm_sub_lowRankTangentProj_le Y G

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

private theorem fin2_e0_mul_S0 :
    (!![(1 : ℝ); (0 : ℝ)] : Matrix (Fin 2) (Fin 1) ℝ) * (!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![1; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem basisProj_eq_one_of_isOrthonormalCols_sq {m : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U.IsOrthonormalCols) : basisProj U = 1 := by
  rw [basisProj_def]
  exact _root_.mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hU)

/-! ### 1. Lemma 5.5 (`\label{lemma:loss}`, TeX line 675): Wrong Inner-Product Sign -/

/-- Concrete counterexample refuting the sign slip `ℓ Z₁ ≤ ℓ Z₂ - ⟪g Z₂, Z₁ - Z₂⟫ +
(c_l / 2) * ‖Z₁ - Z₂‖ ^ 2` in Lemma 5.5 (`\label{lemma:loss}`, TeX line 675), under `0 < c_l`,
`0 < B`, `0 ≤ ℓ`, `TauCeti.HasLipschitzGrad c_l ℓ g`, and `∀ W, ‖g W‖ ≤ B`. -/
theorem exists_not_lemma57_signed_ineq :
    ∃ (c_l B : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Z₁ Z₂ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ (∀ W, 0 ≤ ℓ W) ∧ TauCeti.HasLipschitzGrad c_l ℓ g ∧
        (∀ W, ‖g W‖ ≤ B) ∧
        ℓ Z₂ - ⟪g Z₂, Z₁ - Z₂⟫ + (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2 < ℓ Z₁ := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let ℓ := sinLoss 1 1 0 E
  let g := sinGrad 1 0 E
  let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := !![Real.pi / 6, 0; 0, 0]
  let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hsmooth : TauCeti.HasLipschitzGrad 1 ℓ g :=
    hasLipschitzGrad_sinLoss zero_lt_one 0 E (by rw [norm_e00_fin2]; norm_num)
  refine ⟨1, 1, ℓ, g, Z₁, Z₂, zero_lt_one, zero_lt_one,
    fun W ↦ sinLoss_nonneg zero_lt_one le_rfl 0 E W, hsmooth,
    fun W ↦ (norm_sinGrad_le 1 0 E W).trans_eq norm_e00_fin2, ?_⟩
  have hZ₂ : ℓ Z₂ = 1 := by simp [ℓ, sinLoss, Z₂]
  have hZ₁ : ℓ Z₁ = 3 / 2 := by
    have hinner : ⟪E, Z₁ - 0⟫ = Real.pi / 6 := by
      rw [sub_zero, Matrix.frobenius_real_inner_eq_sum_mul]; simp [E, Z₁, Fin.sum_univ_two]
    simp only [ℓ, sinLoss, hinner, div_one, Real.sin_pi_div_six]; norm_num
  have hdot : ⟪g Z₂, Z₁ - Z₂⟫ = Real.pi / 6 := by
    have hg0 : g Z₂ = E := by simp [g, sinGrad, Z₂]
    rw [hg0, sub_zero, Matrix.frobenius_real_inner_eq_sum_mul]; simp [E, Z₁, Fin.sum_univ_two]
  have hnorm : ‖Z₁ - Z₂‖ ^ 2 = (Real.pi / 6) ^ 2 := by
    rw [sub_zero, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Z₁, Fin.sum_univ_two, sq]
  rw [hZ₂, hZ₁, hdot, hnorm]
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]

/-- Negation of the literal Lemma 5.5 statement with `- ⟪g Z₂, Z₁ - Z₂⟫`. -/
theorem not_lemma57_signed_ineq :
    ¬ ∀ (c_l B : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l → 0 < B → (∀ W, 0 ≤ ℓ W) → TauCeti.HasLipschitzGrad c_l ℓ g →
        (∀ W, ‖g W‖ ≤ B) →
        ∀ Z₁ Z₂, ℓ Z₁ ≤ ℓ Z₂ - ⟪g Z₂, Z₁ - Z₂⟫ + (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2 := by
  intro h
  obtain ⟨c_l, B, ℓ, g, Z₁, Z₂, hc, hB, hnn, hsm, hbd, hlt⟩ := exists_not_lemma57_signed_ineq
  linarith [h c_l B ℓ g hc hB hnn hsm hbd Z₁ Z₂]

/-! ### 2. Theorem 5.4 (`\label{theorem:Robust_aB_PSI}`): Local `ϑ / h` & Global Slips -/

private theorem local_div_h_step_props :
    let e₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := e₀ * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * e₀ * S₀)ᵀ
    let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
    (e₀ * S₀ * e₀ᵀ).rank = 1 ∧ Y₁.rank = 1 ∧
      IsContABCPSIStep (0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        0 2 1 e₀ S₀ e₀ (fun _ ↦ e₀ * S₀) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ ↦ L₀) (e₀ * S₀ * e₀ᵀ) Y₁ := by
  intro e₀ S₀ L₀ Y₁
  have haug : IsOrthoAugmentation e₀ (e₀ * S₀) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isOrthoAugmentation_iff]
    refine ⟨Matrix.isOrthonormalCols_one, ?_, ?_⟩ <;>
      simp [basisProj_eq_one_of_isOrthonormalCols_sq Matrix.isOrthonormalCols_one]
  have hYhat : e₀ * S₀ * e₀ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) * L₀ᵀ := by
    simp [L₀, Matrix.transpose_mul, Matrix.mul_assoc]
  have hϑ : ‖e₀ * S₀ * e₀ᵀ - Y₁‖ ≤ (1 : ℝ) := by
    have hsub : e₀ * S₀ * e₀ᵀ - Y₁ = -!![1, 0; 0, 0] := by
      rw [fin2_e0_mul_S0, fin2_e0_mul_e0T]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y₁]
    rw [hsub, norm_neg, norm_e00_fin2]
  have hrk1 : (e₀ * S₀ * e₀ᵀ).rank = 1 := by
    rw [fin2_e0_mul_S0]; exact rank_mul_finOne_eq_one e₀ e₀ (by simp [e₀]) (by simp [e₀])
  have hrk2 : Y₁.rank = 1 := by
    have hfac : Y₁ = (!![2; 0] : Matrix (Fin 2) (Fin 1) ℝ) * e₀ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, e₀, Matrix.mul_apply]
    rw [hfac]; exact rank_mul_finOne_eq_one _ e₀ (by simp) (by simp [e₀])
  refine ⟨hrk1, hrk2, ?_⟩
  rw [isContABCPSIStep_iff]
  refine ⟨by norm_num, isOrthonormalCols_fin2_e0, isOrthonormalCols_fin2_e0, rfl, fun t _ ↦ ?_,
    haug, rfl, fun t _ ↦ ?_, hYhat, hϑ⟩
  · simpa using hasDerivAt_const_matrix t (e₀ * S₀)
  · simpa using hasDerivAt_const_matrix t L₀

/-- Concrete counterexample refuting the local `ϑ / h` slip at TeX line 657:
`‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2 + ϑ / h` fails for
`h = 2, ϑ = 1` with `r_hat = 2 * r = 2` and rank-`1` post-truncation `Y₁`. -/
theorem exists_not_theorem56_local_div_h :
    ∃ (c_l B ε h ϑ : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 2) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat₁ Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l ∧ 0 < B ∧ 0 < ε ∧ 0 < h ∧ 0 < ϑ ∧ (∀ W, 0 ≤ ℓ W) ∧
        (∀ W, ‖g W‖ ≤ B) ∧
        (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
          ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε) ∧
        (U₀ * S₀ * V₀ᵀ).rank = 1 ∧ Y₁.rank = 1 ∧
        IsContABCPSIStep g 0 h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ ∧
        h * ε + 3 * c_l * B * h ^ 2 + ϑ / h <
          ‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ := by
  let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := 0
  let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := 0
  have hsmooth : TauCeti.HasLipschitzGrad (1 / 100) ℓ g := hasLipschitzGrad_zero (by norm_num)
  let e₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let L₀ : Matrix (Fin 2) (Fin 2) ℝ := e₀ * ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * e₀ * S₀)ᵀ
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
  obtain ⟨hrank, hrank₁, hstep⟩ := local_div_h_step_props
  refine ⟨1 / 100, 1 / 100, 1 / 100, 2, 1, ℓ, g, hsmooth, e₀, S₀, e₀, fun _ ↦ e₀ * S₀, 1,
    fun _ ↦ L₀, e₀ * S₀ * e₀ᵀ, Y₁, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ le_rfl, fun _ ↦ by simp [g], fun Y _ ↦ by simp [g], hrank, hrank₁, hstep, ?_⟩
  have hflow : gradFlow hsmooth 2 (e₀ * S₀ * e₀ᵀ) = e₀ * S₀ * e₀ᵀ := by
    simpa [g] using gradFlow_const_eq (0 : Matrix (Fin 2) (Fin 2) ℝ) hsmooth 2 (e₀ * S₀ * e₀ᵀ)
  have hsub : Y₁ - e₀ * S₀ * e₀ᵀ = !![1, 0; 0, 0] := by
    rw [fin2_e0_mul_S0, fin2_e0_mul_e0T]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y₁]
  rw [hflow, hsub, norm_e00_fin2]
  norm_num

/-- Negation of the local `ϑ / h` inequality in Theorem 5.4 (TeX line 657) with `r_hat = 2 * r`. -/
theorem not_theorem56_local_div_h :
    ¬ ∀ (c_l B ε h ϑ : ℝ) (ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
      (g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 2) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat₁ Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < c_l → 0 < B → 0 < ε → 0 < h → 0 < ϑ → (∀ W, 0 ≤ ℓ W) →
        (∀ W, ‖g W‖ ≤ B) →
        (∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Y.rank = 1 →
          ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε) →
        (U₀ * S₀ * V₀ᵀ).rank = 1 → Y₁.rank = 1 →
        IsContABCPSIStep g 0 h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ →
        ‖Y₁ - gradFlow hsmooth h (U₀ * S₀ * V₀ᵀ)‖ ≤ h * ε + 3 * c_l * B * h ^ 2 + ϑ / h := by
  intro hall
  obtain ⟨c_l, B, ε, h, ϑ, ℓ, g, hs, U₀, S₀, V₀, K, U_hat, L, Y_hat₁, Y₁,
    hc, hB, hε, hh, hϑ, hnn, hbd, hres, hrk, hrk₁, hstep, hlt⟩ := exists_not_theorem56_local_div_h
  linarith [hall c_l B ε h ϑ ℓ g hs U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁
    hc hB hε hh hϑ hnn hbd hres hrk hrk₁ hstep]

private theorem isContABCPSIStep_fin3_e0
    (g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ) {h ϑ : ℝ} (hh : 0 ≤ h)
    (S₀ : Matrix (Fin 1) (Fin 1) ℝ) (Y₁ : Matrix (Fin 3) (Fin 2) ℝ)
    (hGV : g ((!![(1 : ℝ); 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) * S₀ *
      (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ) *
        (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ) = 0)
    (hGTU : (g ((!![(1 : ℝ); 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) * S₀ *
      (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ))ᵀ *
        (!![(1 : ℝ), 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 0)
    (hϑ : ‖(!![(1 : ℝ); 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) * S₀ *
      (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ - Y₁‖ ≤ ϑ) :
    let e30 : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let e20 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Uhat : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := e20 * (Uhatᵀ * e30 * S₀)ᵀ
    IsContABCPSIStep g 0 h ϑ e30 S₀ e20 (fun _ ↦ e30 * S₀) Uhat (fun _ ↦ L₀)
      (e30 * S₀ * e20ᵀ) Y₁ := by
  intro e30 e20 Uhat L₀
  have he30 : e30.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [e30, Matrix.mul_apply, Fin.sum_univ_three]
  have hUhat : Uhat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uhat, Matrix.mul_apply, Fin.sum_univ_three]
  have hP30 : basisProj Uhat * e30 = e30 := by
    rw [basisProj_def, Matrix.mul_assoc]
    have hUe : Uhatᵀ * e30 = !![1; 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Uhat, e30, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hUe]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Uhat, e30, Matrix.mul_apply, Fin.sum_univ_two]
  have haug : IsOrthoAugmentation e30 (e30 * S₀) Uhat := by
    rw [isOrthoAugmentation_iff]
    refine ⟨hUhat, ?_, ?_⟩
    · rw [Matrix.sub_mul, Matrix.one_mul, hP30, sub_self]
    · rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hP30, sub_self, Matrix.zero_mul]
  have hYhat : e30 * S₀ * e20ᵀ = Uhat * L₀ᵀ := by
    dsimp only [L₀]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← basisProj_def, hP30]
  rw [isContABCPSIStep_iff]
  refine ⟨hh, he30, isOrthonormalCols_fin2_e0, rfl, fun t _ ↦ ?_, haug, rfl, fun t _ ↦ ?_,
    hYhat, hϑ⟩
  · rw [Matrix.neg_mul, show g (e30 * S₀ * e20ᵀ) * e20 = 0 from hGV, neg_zero]
    exact hasDerivAt_const_matrix t (e30 * S₀)
  · rw [← hYhat, Matrix.neg_mul, show (g (e30 * S₀ * e20ᵀ))ᵀ * Uhat = 0 from hGTU, neg_zero]
    exact hasDerivAt_const_matrix t L₀

private theorem norm_sub_gradFlow_sinLoss_ge {m n : ℕ} {c_l a T : ℝ}
    (hc : 0 < c_l) (ha : 0 < a) (hT : 1 < T)
    {G W₀ : Matrix (Fin m) (Fin n) ℝ} (hG : ‖G‖ = a) :
    let k : ℝ := T / (T - 1)
    let s : ℝ := max (a ^ 2 / c_l) (k * T * a ^ 2)
    let ℓ := sinLoss s s W₀ G
    let g := sinGrad s W₀ G
    ∃ hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g,
      (∀ W, 0 ≤ ℓ W) ∧ (∀ W, ‖g W‖ ≤ a) ∧
      ((T + 1) / 2) * a ≤ ‖W₀ - gradFlow hsmooth T W₀‖ := by
  intro k s ℓ g
  have hT1 : 0 < T - 1 := sub_pos.mpr hT
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hk : 1 < k := (one_lt_div hT1).mpr (by linarith)
  have hs : 0 < s := lt_of_lt_of_le (div_pos (sq_pos_of_pos ha) hc) (le_max_left _ _)
  have hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g := by
    refine hasLipschitzGrad_sinLoss hs W₀ G ?_
    rw [hG, div_le_iff₀ hs]
    exact ((div_le_iff₀ hc).mp (le_max_left (a ^ 2 / c_l) (k * T * a ^ 2))).trans_eq
      (mul_comm _ _)
  have hnn : ∀ W, 0 ≤ ℓ W := fun W ↦ sinLoss_nonneg hs le_rfl W₀ G W
  have hbd : ∀ W, ‖g W‖ ≤ a := fun W ↦ (norm_sinGrad_le s W₀ G W).trans_eq hG
  have hcos_lb : ∀ τ ∈ Set.Icc (0 : ℝ) T,
      (T + 1) / (2 * T) ≤ Real.cos (⟪G, gradFlow hsmooth τ W₀ - W₀⟫ / s) := by
    intro τ hτ
    have hdiff : ‖gradFlow hsmooth τ W₀ - W₀‖ ≤ a * T := by
      have h1 := norm_gradFlow_sub_self_le hsmooth hbd τ W₀
      rw [abs_of_nonneg hτ.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hτ.2 ha.le)
    have hinner : |⟪G, gradFlow hsmooth τ W₀ - W₀⟫ / s| ≤ 1 / k := by
      rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs (by positivity)]
      have hcs : |⟪G, gradFlow hsmooth τ W₀ - W₀⟫| ≤ a * (a * T) :=
        (abs_real_inner_le_norm G _).trans (by rw [hG]; exact mul_le_mul_of_nonneg_left hdiff ha.le)
      have hks : k * T * a ^ 2 ≤ s := le_max_right _ _
      nlinarith
    set u := ⟪G, gradFlow hsmooth τ W₀ - W₀⟫ / s
    have h1cos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have hcos : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
        simpa [show 2 * (u / 2) = u by ring] using Real.cos_two_mul (u / 2)
      linarith [hcos, Real.cos_sq_add_sin_sq (u / 2)]
    have hsin : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (u / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hu_sq : u ^ 2 ≤ 1 / k := by
      have hsq : u ^ 2 ≤ (1 / k) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) hinner 2
      have hk_sq : (1 / k) ^ 2 ≤ 1 / k := by
        have h1k : 1 / k ≤ 1 := (div_le_one (by positivity)).mpr hk.le
        nlinarith [show (0 : ℝ) < 1 / k by positivity]
      exact hsq.trans hk_sq
    have hk_eq : 1 / k = (T - 1) / T := by dsimp only [k]; field_simp
    have hlow : 1 - 1 / (2 * k) ≤ Real.cos u := by
      linarith [h1cos, hsin, hu_sq, show 2 * (u / 2) ^ 2 = u ^ 2 / 2 by ring,
        show 1 / (2 * k) = (1 / k) / 2 by ring]
    have hident : 1 - 1 / (2 * k) = (T + 1) / (2 * T) := by
      rw [show 1 / (2 * k) = (1 / k) / 2 by ring, hk_eq]; field_simp; ring
    linarith
  have hflow_cont : Continuous (fun τ ↦ g (gradFlow hsmooth τ W₀)) :=
    hsmooth.continuous_grad.comp
      (Differentiable.continuous fun τ ↦ (hasDerivAt_gradFlow hsmooth τ W₀).differentiableAt)
  let φLM : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ⟪G, W⟫
      map_add' := fun A B ↦ by
        simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by rw [frobenius_inner_smul_right_matrix]; rfl }
  let φ : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ := φLM.toContinuousLinearMap
  have hinner_int : ⟪G, W₀ - gradFlow hsmooth T W₀⟫ =
      ∫ τ in (0 : ℝ)..T, ⟪G, g (gradFlow hsmooth τ W₀)⟫ := by
    rw [gradFlow_eq_sub_integral hsmooth T W₀, sub_sub_cancel]
    change φ (∫ τ in (0 : ℝ)..T, g (gradFlow hsmooth τ W₀)) =
      ∫ τ in (0 : ℝ)..T, φ (g (gradFlow hsmooth τ W₀))
    exact (φ.intervalIntegral_comp_comm (hflow_cont.intervalIntegrable 0 T)).symm
  have hmono : T * (((T + 1) / (2 * T)) * a ^ 2) ≤
      ∫ τ in (0 : ℝ)..T, ⟪G, g (gradFlow hsmooth τ W₀)⟫ := by
    have hconst : ∫ _τ in (0 : ℝ)..T, (((T + 1) / (2 * T)) * a ^ 2) =
        T * (((T + 1) / (2 * T)) * a ^ 2) := by
      simp [smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hT0.le intervalIntegrable_const
      ((φ.continuous.comp hflow_cont).intervalIntegrable 0 T) fun τ hτ ↦ ?_
    change ((T + 1) / (2 * T)) * a ^ 2 ≤ ⟪G, Real.cos (⟪G, gradFlow hsmooth τ W₀ - W₀⟫ / s) • G⟫
    rw [frobenius_inner_smul_right_matrix, real_inner_self_eq_norm_sq, hG]
    exact mul_le_mul_of_nonneg_right (hcos_lb τ hτ) (sq_nonneg a)
  have hcs2 : ⟪G, W₀ - gradFlow hsmooth T W₀⟫ ≤ a * ‖W₀ - gradFlow hsmooth T W₀‖ :=
    (real_inner_le_norm G _).trans_eq (by rw [hG])
  have hsimp : T * (((T + 1) / (2 * T)) * a ^ 2) = a * (((T + 1) / 2) * a) := by
    field_simp
  exact ⟨hsmooth, hnn, hbd, (mul_le_mul_iff_of_pos_left ha).mp (by linarith)⟩

/-- Refutation of Theorem 5.4's unamplified global `ε` term (`ε + c₁ * h + c₂ * δ + ϑ / h`,
TeX line 568) for arbitrary `0 < c_l`, `0 < B`, `1 < T` on `m = 3, n = 2, r = 1, r_hat = 2`:
with `ϑ = h ^ 2` and `ε = a := min B 1`, `‖Y n_steps - gradFlow ...‖ ≥ ((T + 1) / 2) * a > ε`
while `c₁ * h + c₂ * δ + ϑ / h → 0`. -/
theorem not_theorem56_global_unamplified_eps :
    ∀ c_l B T : ℝ, 0 < c_l → 0 < B → 1 < T →
      ¬ ∃ c₁ c₂ : ℝ, ∀ (ε δ ϑ h : ℝ)
        (ℓ : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
        (g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
        (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
        (Y : ℕ → Matrix (Fin 3) (Fin 2) ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ) (n_steps : ℕ),
        0 < ε → 0 < δ → 0 < ϑ → 0 < h →
        ϑ ≤ h ^ 2 →
        (n_steps : ℝ) * h ≤ T →
        (∀ W, 0 ≤ ℓ W) →
        (∀ W, ‖g W‖ ≤ B) →
        (∀ M : Matrix (Fin 3) (Fin 2) ℝ, M.rank = 1 →
          ‖g M - M.lowRankTangentProj (g M)‖ ≤ ε) →
        ‖Y 0 - W₀‖ ≤ δ →
        (∀ k ≤ n_steps, (Y k).rank = 1) →
        (∀ k < n_steps, ∃ (t₀ : ℝ)
          (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
          (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
          (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
          Y k = U₀ * S₀ * V₀ᵀ ∧
            IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ (Y (k + 1))) →
        ‖Y n_steps - gradFlow hsmooth ((n_steps : ℝ) * h) W₀‖ ≤
          ε + c₁ * h + c₂ * δ + ϑ / h := by
  intro c_l B T hc hB hT ⟨c₁, c₂, hall⟩
  let a : ℝ := min B 1
  have ha_pos : 0 < a := lt_min hB zero_lt_one
  have ha_le : a ≤ B := min_le_left B 1
  let G : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 0; 0, -a]
  have hGnorm : ‖G‖ = a :=
    norm_matrix_eq_of_sq ha_pos.le (by simp [G, Fin.sum_univ_three, Fin.sum_univ_two]; ring)
  let e30 : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
  let e20 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := e30 * S₀ * e20ᵀ
  obtain ⟨hsmooth, hnn, hbd_a, hflow_lb⟩ :=
    norm_sub_gradFlow_sinLoss_ge hc ha_pos hT (W₀ := W₀) hGnorm
  let k_s : ℝ := T / (T - 1)
  let s : ℝ := max (a ^ 2 / c_l) (k_s * T * a ^ 2)
  let ℓ := sinLoss s s W₀ G
  let g := sinGrad s W₀ G
  let gap : ℝ := ((T - 1) / 2) * a
  have hgap_pos : 0 < gap := mul_pos (div_pos (sub_pos.mpr hT) zero_lt_two) ha_pos
  let n_steps : ℕ := Nat.ceil (2 * T * (|c₁| + 1) / gap) + 1
  have hn_pos : (0 : ℝ) < n_steps := by exact_mod_cast Nat.succ_pos _
  let h : ℝ := T / (n_steps : ℝ)
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hh_pos : 0 < h := div_pos hT_pos hn_pos
  let ϑ : ℝ := h ^ 2
  have hϑ_pos : 0 < ϑ := sq_pos_of_pos hh_pos
  let δ : ℝ := gap / (4 * (|c₂| + 1))
  have hδ_pos : 0 < δ := by positivity
  let Y : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ W₀
  have hgW₀ : g W₀ = G := by simp [g, sinGrad]
  have hGV : g W₀ * e20 = 0 := by
    rw [hgW₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, e20, Matrix.mul_apply]
  have hGTU : (g W₀)ᵀ * (!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 0 := by
    rw [hgW₀]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_three]
  have hW₀_rank : W₀.rank = 1 := by
    have hS1 : S₀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [S₀]
    have hfac : W₀ = e30 * e20ᵀ := by dsimp only [W₀]; rw [hS1, Matrix.mul_one]
    rw [hfac]; exact rank_mul_finOne_eq_one e30 e20 (by simp [e30]) (by simp [e20])
  have hsteps : ∀ k < n_steps, ∃ (t₀ : ℝ)
      (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
      Y k = U₀ * S * V₀ᵀ ∧
        IsContABCPSIStep g t₀ h ϑ U₀ S V₀ K U_hat L Y_hat₁ (Y (k + 1)) := fun _ _ ↦
    ⟨0, e30, S₀, e20, fun _ ↦ e30 * S₀, !![1, 0; 0, 1; 0, 0],
      fun _ ↦ e20 * ((!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ * e30 * S₀)ᵀ,
      W₀, rfl, isContABCPSIStep_fin3_e0 g hh_pos.le S₀ W₀ hGV hGTU
        (by rw [show e30 * S₀ * e20ᵀ - W₀ = 0 from sub_self _, norm_zero]; exact hϑ_pos.le)⟩
  have hnh : (n_steps : ℝ) * h = T := by dsimp only [h]; field_simp [hn_pos.ne']
  have hbound := hall a δ ϑ h ℓ g hsmooth Y W₀ n_steps ha_pos hδ_pos hϑ_pos hh_pos le_rfl
    hnh.le hnn (fun W ↦ (hbd_a W).trans ha_le)
    (fun M _ ↦ (norm_sub_lowRankTangentProj_le_norm M _).trans (hbd_a M))
    (by simp [Y, hδ_pos.le]) (fun _ _ ↦ hW₀_rank) hsteps
  have hc1_bd : c₁ * h + ϑ / h < gap / 2 := by
    rw [show ϑ / h = h by dsimp only [ϑ]; field_simp [hh_pos.ne']]
    have hceil : 2 * T * (|c₁| + 1) / gap < (n_steps : ℝ) := by
      have hc0 := Nat.le_ceil (2 * T * (|c₁| + 1) / gap)
      dsimp only [n_steps]; push_cast; linarith
    have hmul : (|c₁| + 1) * h < gap / 2 := by
      dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]
      have h1 : 2 * T * (|c₁| + 1) < (n_steps : ℝ) * gap := (div_lt_iff₀ hgap_pos).mp hceil
      linarith
    nlinarith [le_abs_self c₁]
  have hc2_bd : c₂ * δ ≤ gap / 4 := by
    have hmul : |c₂| * δ < gap / 4 := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_right (le_abs_self c₂) hδ_pos.le]
  rw [hnh] at hbound
  have hgap_eq : a + gap = ((T + 1) / 2) * a := by dsimp only [gap]; ring
  linarith

/-- Refutation of Theorem 5.4's unamplified global `ϑ / h` term (`ε + c₁ * h + c₂ * δ + ϑ / h`,
TeX line 568) for arbitrary `0 < c_l`, `0 < B`, `1 < T`: taking `g = 0`, `n_steps = 2`,
`h = T / 2`, and `ϑ` sufficiently large yields `2 * ϑ > ε + c₁ * h + c₂ * δ + 2 * ϑ / T`. -/
theorem not_theorem56_global_unamplified_theta_div_h :
    ∀ c_l B T : ℝ, 0 < c_l → 0 < B → 1 < T →
      ¬ ∃ c₁ c₂ : ℝ, ∀ (ε δ ϑ h : ℝ)
        (ℓ : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
        (g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
        (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
        (Y : ℕ → Matrix (Fin 3) (Fin 2) ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ) (n_steps : ℕ),
        0 < ε → 0 < δ → 0 < ϑ → 0 < h →
        (∀ W, g W = 0) →
        (n_steps : ℝ) * h ≤ T →
        (∀ W, 0 ≤ ℓ W) →
        (∀ W, ‖g W‖ ≤ B) →
        (∀ M : Matrix (Fin 3) (Fin 2) ℝ, M.rank = 1 →
          ‖g M - M.lowRankTangentProj (g M)‖ ≤ ε) →
        ‖Y 0 - W₀‖ ≤ δ →
        (∀ k ≤ n_steps, (Y k).rank = 1) →
        (∀ k < n_steps, ∃ (t₀ : ℝ)
          (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
          (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
          (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
          Y k = U₀ * S₀ * V₀ᵀ ∧
            IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ (Y (k + 1))) →
        ‖Y n_steps - gradFlow hsmooth ((n_steps : ℝ) * h) W₀‖ ≤
          ε + c₁ * h + c₂ * δ + ϑ / h := by
  intro c_l B T hc hB hT ⟨c₁, c₂, hall⟩
  let ℓ : Matrix (Fin 3) (Fin 2) ℝ → ℝ := 0
  let g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ := 0
  have hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g := hasLipschitzGrad_zero hc.le
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hT1_pos : 0 < T - 1 := sub_pos.mpr hT
  let h : ℝ := T / 2
  have hh_pos : 0 < h := by positivity
  let M : ℝ := max 1 (T * (1 + c₁ * h + c₂ + 1) / (2 * (T - 1)))
  let ϑ : ℝ := max 1 M
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let e30 : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
  let e20 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let W₀ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
  let Y : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun k ↦ (1 + (k : ℝ) * ϑ) • W₀
  have hW₀_norm : ‖W₀‖ = 1 :=
    norm_matrix_eq_of_sq zero_le_one (by norm_num [W₀, Fin.sum_univ_three, Fin.sum_univ_two])
  have hY_rank : ∀ k ≤ 2, (Y k).rank = 1 := fun k _ ↦ by
    have hk_ne : 1 + (k : ℝ) * ϑ ≠ 0 := by positivity
    have hfac : Y k = ((1 + (k : ℝ) * ϑ) • e30) * e20ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, W₀, e30, e20, Matrix.mul_apply]
    rw [hfac]; exact rank_mul_finOne_eq_one _ e20 (by simpa [e30]) (by simp [e20])
  have hsteps : ∀ k < 2, ∃ (t₀ : ℝ)
      (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
      Y k = U₀ * S₀ * V₀ᵀ ∧
        IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ (Y (k + 1)) := by
    intro k _
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1 + (k : ℝ) * ϑ]
    have hY_eq : Y k = e30 * S₀ * e20ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, W₀, e30, S₀, e20, Matrix.mul_apply]
    have hϑ_k : ‖e30 * S₀ * e20ᵀ - Y (k + 1)‖ ≤ ϑ := by
      have hsub : Y k - Y (k + 1) = (-ϑ) • W₀ := by
        dsimp only [Y]; push_cast; rw [← sub_smul]; congr 1; ring
      rw [← hY_eq, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hϑ_pos,
        hW₀_norm, mul_one]
    exact ⟨0, e30, S₀, e20, fun _ ↦ e30 * S₀, !![1, 0; 0, 1; 0, 0],
      fun _ ↦ e20 * ((!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ * e30 * S₀)ᵀ,
      e30 * S₀ * e20ᵀ, hY_eq, isContABCPSIStep_fin3_e0 g hh_pos.le S₀ (Y (k + 1))
        (by simp [g]) (by simp [g]) hϑ_k⟩
  have hnh : ((2 : ℕ) : ℝ) * h ≤ T := by dsimp only [h]; norm_num; linarith
  have hbound := hall 1 1 ϑ h ℓ g hsmooth Y W₀ 2 zero_lt_one zero_lt_one hϑ_pos hh_pos
    (fun _ ↦ rfl) hnh (fun _ ↦ le_rfl) (fun _ ↦ by simp [g, hB.le])
    (fun _ _ ↦ by simp [g]) (by simp [Y]) hY_rank hsteps
  have hflow : gradFlow hsmooth (((2 : ℕ) : ℝ) * h) W₀ = W₀ := by
    simpa [g] using gradFlow_const_eq (0 : Matrix (Fin 3) (Fin 2) ℝ) hsmooth (((2 : ℕ) : ℝ) * h) W₀
  have hnorm : ‖Y 2 - gradFlow hsmooth (((2 : ℕ) : ℝ) * h) W₀‖ = 2 * ϑ := by
    have hsub : Y 2 - W₀ = (2 * ϑ) • W₀ := by
      dsimp only [Y]; push_cast; rw [show (1 + 2 * ϑ) • W₀ - W₀ = (1 + 2 * ϑ) • W₀ - (1 : ℝ) • W₀
        by simp, ← sub_smul]; congr 1; ring
    rw [hflow, hsub, norm_smul, Real.norm_of_nonneg (by positivity), hW₀_norm, mul_one]
  rw [hnorm, mul_one] at hbound
  have hdiv : ϑ / h = (2 / T) * ϑ := by dsimp only [h]; field_simp [hT_pos.ne']
  have hM : T * (1 + c₁ * h + c₂ + 1) / (2 * (T - 1)) ≤ ϑ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h2T : 1 + c₁ * h + c₂ + 1 ≤ (2 * (T - 1) / T) * ϑ := by
    rw [div_le_iff₀ (by positivity)] at hM
    rw [div_mul_eq_mul_div, le_div_iff₀ hT_pos]; linarith
  have hkey : (2 - 2 / T) * ϑ = (2 * (T - 1) / T) * ϑ := by field_simp [hT_pos.ne']
  linarith

/-- Full refutation of Theorem 5.4's unamplified global error bound
`ε + c₁ * h + c₂ * δ + ϑ / h` (TeX line 568) for arbitrary `0 < c_l`, `0 < B`, `1 < T`, deduced
directly from `not_theorem56_global_unamplified_eps`. -/
theorem not_theorem56_global_unamplified :
    ∀ c_l B T : ℝ, 0 < c_l → 0 < B → 1 < T →
      ¬ ∃ c₁ c₂ : ℝ, ∀ (ε δ ϑ h : ℝ)
        (ℓ : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
        (g : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 2) ℝ)
        (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
        (Y : ℕ → Matrix (Fin 3) (Fin 2) ℝ) (W₀ : Matrix (Fin 3) (Fin 2) ℝ) (n_steps : ℕ),
        0 < ε → 0 < δ → 0 < ϑ → 0 < h →
        (n_steps : ℝ) * h ≤ T →
        (∀ W, 0 ≤ ℓ W) →
        (∀ W, ‖g W‖ ≤ B) →
        (∀ M : Matrix (Fin 3) (Fin 2) ℝ, M.rank = 1 →
          ‖g M - M.lowRankTangentProj (g M)‖ ≤ ε) →
        ‖Y 0 - W₀‖ ≤ δ →
        (∀ k ≤ n_steps, (Y k).rank = 1) →
        (∀ k < n_steps, ∃ (t₀ : ℝ)
          (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
          (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
          (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
          Y k = U₀ * S₀ * V₀ᵀ ∧
            IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ (Y (k + 1))) →
        ‖Y n_steps - gradFlow hsmooth ((n_steps : ℝ) * h) W₀‖ ≤
          ε + c₁ * h + c₂ * δ + ϑ / h := by
  intro c_l B T hc hB hT ⟨c₁, c₂, hall⟩
  exact not_theorem56_global_unamplified_eps c_l B T hc hB hT
    ⟨c₁, c₂, fun ε δ ϑ h ℓ g hs Y W₀ n_steps hε hδ hϑ hh _ hnT hnn hb hr hi hrk hst ↦
      hall ε δ ϑ h ℓ g hs Y W₀ n_steps hε hδ hϑ hh hnT hnn hb hr hi hrk hst⟩

/-! ### 4. Non-Vacuity & Repaired-Bound Contrast on Counterexample Witnesses -/

/-- Non-vacuity and repaired-bound contrast: the repaired smoothness bound
(`loss_le_add_inner_add_half_mul_norm_sq`), local error bound (`norm_abcPSIStep_sub_gradFlow_le`),
and horizon-uniform global error bound (`norm_abcPSIStep_traj_sub_gradFlow_le_horizon`) from
`ABCPSIRobustnessAndDescent.lean` all hold nontrivially on the exact rank-`1` counterexample
witnesses (with `r_hat = 2`) where the unfixed paper bounds fail. -/
theorem nonvacuous_repaired_bounds_on_errata_witnesses :
    (let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     let ℓ : Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun W ↦ 1 + Real.sin ⟪E, W⟫
     let g : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun W ↦ Real.cos ⟪E, W⟫ • E
     let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := !![Real.pi / 6, 0; 0, 0]
     TauCeti.HasLipschitzGrad 1 ℓ g ∧
       ℓ Z₁ ≤ ℓ 0 + ⟪g 0, Z₁ - 0⟫ + (1 / 2 : ℝ) * ‖Z₁ - 0‖ ^ 2) ∧
    (∃ (hsmooth : TauCeti.HasLipschitzGrad (1 / 100)
        (0 : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
        (0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ))
      (U₀ : Matrix (Fin 2) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
      (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
      (U_hat : Matrix (Fin 2) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat₁ Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      (U₀ * S₀ * V₀ᵀ).rank = 1 ∧ Y₁.rank = 1 ∧
        IsContABCPSIStep (0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
          0 2 1 U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ ∧
        ‖Y₁ - gradFlow hsmooth 2 (U₀ * S₀ * V₀ᵀ)‖ ≤
          2 * (1 / 100) + 3 * (1 / 100) * (1 / 100) * 2 ^ 2 + 1) ∧
    (let G : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 0; 0, -1]
     let e30 : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
     let e20 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
     let W₀ : Matrix (Fin 3) (Fin 2) ℝ := e30 * (!![1] : Matrix (Fin 1) (Fin 1) ℝ) * e20ᵀ
     ∃ (hsmooth : TauCeti.HasLipschitzGrad 1 (fun W ↦ ⟪G, W⟫) (fun _ ↦ G))
       (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ)
       (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
       (U_hat : Matrix (Fin 3) (Fin 2) ℝ) (L : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
       (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
       W₀.rank = 1 ∧ W₀ = U₀ * S₀ * V₀ᵀ ∧
         IsContABCPSIStep (fun _ ↦ G) 0 (1 / 2) (1 / 4) U₀ S₀ V₀ K U_hat L Y_hat₁ W₀ ∧
         ‖W₀ - gradFlow hsmooth ((4 : ℕ) * (1 / 2 : ℝ)) W₀‖ ≤
           (3 * 1 * 1 * gronwallEnvelope 1 2) * (1 / 2) +
             gronwallEnvelope 1 2 * 1 + Real.exp (1 * 2) * (1 / 4) +
             gronwallEnvelope 1 2 * ((1 / 4) / (1 / 2))) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have h1_sm : TauCeti.HasLipschitzGrad 1
      (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ 1 + Real.sin ⟪E, W⟫)
      (fun W ↦ Real.cos ⟪E, W⟫ • E) := by
    refine ⟨zero_le_one, fun W ↦ ?_, fun x y ↦ ?_⟩
    · exact hasFDerivAt_sinAux (c := 1) (s := 1) zero_lt_one 0 E _ W (fun _ ↦ by simp) fun v ↦
        by simpa using (frobenius_inner_smul_left_matrix (Real.cos ⟪E, W⟫) E v).symm
    · simpa [sinGrad] using (hasLipschitzGrad_sinLoss (c := 1) (s := 1) (L := 1)
        zero_lt_one 0 E (by rw [norm_e00_fin2]; norm_num)).lipschitz x y
  refine ⟨⟨h1_sm, loss_le_add_inner_add_half_mul_norm_sq h1_sm _ _⟩, ?_, ?_⟩
  · let e₀ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Uhat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := e₀ * (Uhatᵀ * e₀ * S₀)ᵀ
    let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
    have hsmooth : TauCeti.HasLipschitzGrad (1 / 100)
        (0 : Matrix (Fin 2) (Fin 2) ℝ → ℝ)
        (0 : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
      hasLipschitzGrad_zero (by norm_num)
    obtain ⟨hrank, hrank₁, hstep⟩ := local_div_h_step_props
    exact ⟨hsmooth, e₀, S₀, e₀, fun _ ↦ e₀ * S₀, Uhat, fun _ ↦ L₀, e₀ * S₀ * e₀ᵀ, Y₁,
      hrank, hrank₁, hstep, norm_abcPSIStep_sub_gradFlow_le hsmooth
        (fun _ ↦ by simp) (fun _ _ ↦ by simp) hstep⟩
  · let G : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 0, 0; 0, -1]
    let e30 : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let e20 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Uhat : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := e20 * (Uhatᵀ * e30 * S₀)ᵀ
    let W₀ : Matrix (Fin 3) (Fin 2) ℝ := e30 * S₀ * e20ᵀ
    let hsmooth : TauCeti.HasLipschitzGrad 1 (fun W ↦ ⟪G, W⟫) (fun _ ↦ G) :=
      hasLipschitzGrad_inner_one G
    have hGnorm : ‖G‖ = 1 :=
      norm_matrix_eq_of_sq zero_le_one (by norm_num [G, Fin.sum_univ_three, Fin.sum_univ_two])
    have hGV : G * e20 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, e20, Matrix.mul_apply]
    have hGTU : Gᵀ * Uhat = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Uhat, Matrix.mul_apply, Fin.sum_univ_three]
    have hstep3 : IsContABCPSIStep (fun _ ↦ G) 0 (1 / 2) (1 / 4) e30 S₀ e20
        (fun _ ↦ e30 * S₀) Uhat (fun _ ↦ L₀) W₀ W₀ :=
      isContABCPSIStep_fin3_e0 (fun _ ↦ G) (by norm_num) S₀ W₀ hGV hGTU
        (by rw [show e30 * S₀ * e20ᵀ - W₀ = 0 from sub_self _, norm_zero]; norm_num)
    have hsteps : ∀ k < 4, ∃ (r_hat : ℕ) (t₀ : ℝ)
        (U₀ : Matrix (Fin 3) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
        (V₀ : Matrix (Fin 2) (Fin 1) ℝ) (K : ℝ → Matrix (Fin 3) (Fin 1) ℝ)
        (U_hat : Matrix (Fin 3) (Fin r_hat) ℝ) (L : ℝ → Matrix (Fin 2) (Fin r_hat) ℝ)
        (Y_hat₁ : Matrix (Fin 3) (Fin 2) ℝ),
        W₀ = U₀ * S * V₀ᵀ ∧
          IsContABCPSIStep (fun _ ↦ G) t₀ (1 / 2) (1 / 4) U₀ S V₀ K U_hat L Y_hat₁ W₀ :=
      fun _ _ ↦ ⟨2, 0, e30, S₀, e20, fun _ ↦ e30 * S₀, Uhat, fun _ ↦ L₀, W₀, rfl, hstep3⟩
    have hW₀_rank : W₀.rank = 1 := by
      have hS1 : S₀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [S₀]
      have hfac : W₀ = e30 * e20ᵀ := by dsimp only [W₀]; rw [hS1, Matrix.mul_one]
      rw [hfac]; exact rank_mul_finOne_eq_one e30 e20 (by simp [e30]) (by simp [e20])
    have hbound :
        ‖W₀ - gradFlow hsmooth ((4 : ℕ) * (1 / 2 : ℝ)) W₀‖ ≤
          (3 * 1 * 1 * gronwallEnvelope 1 2) * (1 / 2) +
            gronwallEnvelope 1 2 * 1 + Real.exp (1 * 2) * (1 / 4) +
            gronwallEnvelope 1 2 * ((1 / 4) / (1 / 2)) :=
      norm_abcPSIStep_traj_sub_gradFlow_le_horizon
        (r := 1) (c_l := 1) (B := 1) (ε := 1) (δ := 1 / 4) (ϑ := 1 / 4) (h := 1 / 2) (T := 2)
        hsmooth (fun _ ↦ hGnorm.le)
        (fun M _ ↦ (norm_sub_lowRankTangentProj_le_norm M G).trans hGnorm.le)
        (Y := fun _ ↦ W₀) (W₀ := W₀) (n_steps := 4)
        (by norm_num) (by norm_num) zero_le_one (by norm_num)
        (by rw [sub_self, norm_zero]; norm_num) hsteps
    exact ⟨hsmooth, e30, S₀, e20, fun _ ↦ e30 * S₀, Uhat, fun _ ↦ L₀, W₀,
      hW₀_rank, rfl, hstep3, hbound⟩

end Papers.arxiv_2502_03006
