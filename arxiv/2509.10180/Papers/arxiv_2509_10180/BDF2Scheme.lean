module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danni Zhang, Dongling Wang, "Convergence to
   equilibrium for fully discretizations of nonlocal Cahn-Hilliard equation", arXiv:2509.10180
   (v1), https://arxiv.org/abs/2509.10180. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10180.BackwardEuler

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-! # Second-Order BDF2 Scheme, Product-Space Łojasiewicz Inequality, and Equilibrium Convergence

This module formalizes Section 4.1 of Zhang and Wang (`arXiv:2509.10180v1`), covering the
product-space Euclidean calculus on $\mathbb{R}^{2M}$, preservation of the Łojasiewicz gradient
inequality when adding a positive-definite quadratic form Eq. (4.15), the second-order fully
discrete BDF2 scheme Eq. (4.1) and its matrix form Eq. (4.8), discrete mass conservation,
conditional unique solvability (Theorem 4.1), modified discrete energy dissipation Eq. (4.7) and
monotonicity Eq. (4.3) (Theorem 4.2), modified-energy recovery at infinity, and whole-sequence
convergence to equilibrium under $\tau < \frac{2\gamma_0}{C_J \varepsilon^4}$ (Theorem 4.3).

## Main declarations

- `pairProdEuclid`, `fstProdLinear`, `sndProdLinear`, `invNegLaplacianReduced`,
  `hasGradientAt_separable_prod`, `hasGradientAt_half_symm_quad`, `rpow_add_le_add_rpow`,
  `satisfiesLojasiewiczAt_pair_zero_of_posDef_quad`: product-space Euclidean calculus on
  $\mathbb{R}^{2M}$, reduced $(-\Delta_h)^{-1}$ operator, and explicit Łojasiewicz inequality
  preservation Eq. (4.15) (`\label{equ18}`).
- `bdf2_stencil_identity`, `IsBDF2Step`, `IsBDF2Seq`, `IsBDF2MatrixStep`,
  `isBDF2MatrixStep_iff_step`, `isBDF2Step_iff_backwardEulerStep`: BDF2 stencil Eq. (4.2), BDF2
  scheme Eq. (4.1), matrix form Eq. (4.8), and step reduction to `IsBackwardEulerStep` at step size
  $\frac{2}{3}\tau$.
- `IsBDF2Step.mass_conservation`, `IsBDF2Seq.mass_conservation`, `existsUnique_bdf2Step`,
  `exists_bdf2Seq`: discrete mass conservation, Theorem 4.1 (`\label{Th1}`), and infinite-trajectory
  existence producer.
- `bdf2ModifiedEnergy`, `bdf2ReducedModifiedEnergy`, `IsBDF2Step.energy_dissipation_sharp`,
  `IsBDF2Step.energy_dissipation`, `IsBDF2Seq.modifiedEnergy_antitone`: Theorem 4.2 (`\label{Th2}`,
  Eq. (4.3) and Eq. (4.7)).
- `bdf2Seq_tendsto_steadyState`: Theorem 4.3 (`\label{Th3}`), including modified-energy recovery
  $\lim_{n\to\infty} \widetilde{E}_h(u_h^{n+1}, \delta u_h^{n+1}) = \lim_{n\to\infty} E_h(u_h^n) =
  E_h(u_h^\infty)$.

## Source correspondence

- Section 4.1, Eq. (4.1)–(4.15), Theorem 4.1 (`\label{Th1}`), Theorem 4.2 (`\label{Th2}`),
  Theorem 4.3 (`\label{Th3}`) (`NCHV3.tex`, lines 767–920).
-/

public section

namespace Papers.arxiv_2509_10180

noncomputable section

open scoped BigOperators Gradient Matrix
open Filter Topology

/-! ### Product Euclidean Space $\mathbb{R}^{2M}$ and Łojasiewicz Inequality Preservation -/

/-- Concatenation of two vectors in `EuclideanSpace ℝ (Fin M)` into
`EuclideanSpace ℝ (Fin (M + M))`. -/
def pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin (M + M)) :=
  WithLp.toLp 2 (Fin.addCases y.ofLp v.ofLp)

/-- Continuous linear projection onto the first `M` coordinates of `ℝ^{M + M}`. -/
def fstProdLinear (M : ℕ) : EuclideanSpace ℝ (Fin (M + M)) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin M ↦ w.ofLp (Fin.castAdd M i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

/-- Continuous linear projection onto the last `M` coordinates of `ℝ^{M + M}`. -/
def sndProdLinear (M : ℕ) : EuclideanSpace ℝ (Fin (M + M)) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 (fun i : Fin M ↦ w.ofLp (Fin.natAdd M i))
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp]
theorem fstProdLinear_ofLp {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + M))) (i : Fin M) :
    (fstProdLinear M w).ofLp i = w.ofLp (Fin.castAdd M i) := by rfl

@[simp]
theorem sndProdLinear_ofLp {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + M))) (i : Fin M) :
    (sndProdLinear M w).ofLp i = w.ofLp (Fin.natAdd M i) := by rfl

@[simp]
theorem fstProdLinear_pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) :
    fstProdLinear M (pairProdEuclid y v) = y := by
  ext i; simp [fstProdLinear, pairProdEuclid]

@[simp]
theorem sndProdLinear_pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) :
    sndProdLinear M (pairProdEuclid y v) = v := by
  ext i
  change Fin.addCases y.ofLp v.ofLp (Fin.natAdd M i) = v.ofLp i
  exact Fin.addCases_right i

theorem pairProdEuclid_fst_snd {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + M))) :
    pairProdEuclid (fstProdLinear M w) (sndProdLinear M w) = w := by
  ext k
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ :=
    Fin.addCases (m := M) (n := M)
      (motive := fun k ↦ (∃ i, k = Fin.castAdd M i) ∨ (∃ i, k = Fin.natAdd M i))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
  · change Fin.addCases _ _ (Fin.castAdd M i) = w.ofLp (Fin.castAdd M i)
    exact Fin.addCases_left i
  · change Fin.addCases _ _ (Fin.natAdd M i) = w.ofLp (Fin.natAdd M i)
    exact Fin.addCases_right i

theorem pairProdEuclid_sub {M : ℕ} (y₁ v₁ y₂ v₂ : EuclideanSpace ℝ (Fin M)) :
    pairProdEuclid y₁ v₁ - pairProdEuclid y₂ v₂ = pairProdEuclid (y₁ - y₂) (v₁ - v₂) := by
  ext k
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ :=
    Fin.addCases (m := M) (n := M)
      (motive := fun k ↦ (∃ i, k = Fin.castAdd M i) ∨ (∃ i, k = Fin.natAdd M i))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) k
  · simp only [pairProdEuclid, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply, Fin.addCases_left]
  · simp only [pairProdEuclid, WithLp.ofLp_sub, WithLp.ofLp_toLp, Pi.sub_apply, Fin.addCases_right]

@[simp]
theorem pairProdEuclid_zero {M : ℕ} :
    pairProdEuclid (0 : EuclideanSpace ℝ (Fin M)) 0 = 0 := by
  simpa using (pairProdEuclid_sub (0 : EuclideanSpace ℝ (Fin M)) 0 0 0).symm

theorem inner_prodEuclid {M : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin (M + M))) :
    inner ℝ w₁ w₂ =
      inner ℝ (fstProdLinear M w₁) (fstProdLinear M w₂) +
        inner ℝ (sndProdLinear M w₁) (sndProdLinear M w₂) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
  rfl

theorem norm_sq_prodEuclid {M : ℕ} (w : EuclideanSpace ℝ (Fin (M + M))) :
    ‖w‖ ^ 2 = ‖fstProdLinear M w‖ ^ 2 + ‖sndProdLinear M w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_prodEuclid]

theorem norm_sq_pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) :
    ‖pairProdEuclid y v‖ ^ 2 = ‖y‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_prodEuclid, fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid]

theorem norm_fst_le_pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) :
    ‖y‖ ≤ ‖pairProdEuclid y v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_pairProdEuclid]
  linarith [sq_nonneg ‖v‖]

theorem norm_snd_le_pairProdEuclid {M : ℕ} (y v : EuclideanSpace ℝ (Fin M)) :
    ‖v‖ ≤ ‖pairProdEuclid y v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_pairProdEuclid]
  linarith [sq_nonneg ‖y‖]

/-- Gradient of a separable sum `w ↦ f (fst w) + g (snd w)` on `ℝ^{M + M}`. -/
theorem hasGradientAt_separable_prod {M : ℕ} {f g : EuclideanSpace ℝ (Fin M) → ℝ}
    {gf gg : EuclideanSpace ℝ (Fin M)} {w : EuclideanSpace ℝ (Fin (M + M))}
    (hf : HasGradientAt f gf (fstProdLinear M w))
    (hg : HasGradientAt g gg (sndProdLinear M w)) :
    HasGradientAt (fun z ↦ f (fstProdLinear M z) + g (sndProdLinear M z))
      (pairProdEuclid gf gg) w := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  have h1 := hf.comp w (fstProdLinear M).hasFDerivAt
  have h2 := hg.comp w (sndProdLinear M).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext z
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [inner_prodEuclid, fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid]

/-- Gradient of `(1 / 2) * ⟪v, Q v⟫` for a symmetric continuous linear operator `Q` on `ℝ^M`. -/
theorem hasGradientAt_half_symm_quad {M : ℕ}
    (Q : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hQ_symm : ∀ u v, inner ℝ (Q u) v = inner ℝ u (Q v))
    (v : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * inner ℝ z (Q z)) (Q v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin M) ↦ z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))) v := hasFDerivAt_id v
  have hfd := (hid.inner ℝ Q.hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine hfd.congr_fderiv ?_
  ext z
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [← hQ_symm v z, real_inner_comm z (Q v)]
  ring

/-- Subadditivity `(a + b) ^ r ≤ a ^ r + b ^ r` for `a, b ≥ 0` and `0 < r ≤ 1`, used in Step 3
Eq. (4.15) of Theorem 4.3 (`NCHV3.tex`, line 912). -/
theorem rpow_add_le_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hr0.ne']
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow hr0.ne']
    · set s := a + b
      have hs : 0 < s := add_pos ha_pos hb_pos
      have hp0 : 0 < a / s := div_pos ha_pos hs
      have hq0 : 0 < b / s := div_pos hb_pos hs
      have hp1 : a / s ≤ 1 := (div_le_one hs).mpr (by dsimp [s]; linarith)
      have hq1 : b / s ≤ 1 := (div_le_one hs).mpr (by dsimp [s]; linarith)
      have hp_pow : a / s ≤ (a / s) ^ r := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hr1
      have hq_pow : b / s ≤ (b / s) ^ r := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hr1
      have ha_eq : a ^ r = (a / s) ^ r * s ^ r := by
        rw [← Real.mul_rpow hp0.le hs.le, div_mul_cancel₀ _ hs.ne']
      have hb_eq : b ^ r = (b / s) ^ r * s ^ r := by
        rw [← Real.mul_rpow hq0.le hs.le, div_mul_cancel₀ _ hs.ne']
      have hsum1 : a / s + b / s = 1 := by rw [← add_div, div_self hs.ne']
      calc s ^ r = 1 * s ^ r := (one_mul _).symm
        _ = (a / s + b / s) * s ^ r := by rw [hsum1]
        _ ≤ ((a / s) ^ r + (b / s) ^ r) * s ^ r :=
            mul_le_mul_of_nonneg_right (add_le_add hp_pow hq_pow) (Real.rpow_pos_of_pos hs r).le
        _ = a ^ r + b ^ r := by rw [add_mul, ha_eq, hb_eq]

/-- Explicit Step-3 Łojasiewicz inequality preservation Eq. (4.15) (`\label{equ18}`,
`NCHV3.tex`, lines 911–919): if `Φ` has gradient `∇Φ` and satisfies the Łojasiewicz inequality at
`y_star`, and `Q` is a symmetric positive-definite linear operator on `ℝ^M`, then the modified
product energy `(y, v) ↦ Φ y + (1 / 2) * ⟪v, Q v⟫` satisfies the Łojasiewicz inequality at
`(y_star, 0) ∈ ℝ^{2M}`. -/
theorem satisfiesLojasiewiczAt_pair_zero_of_posDef_quad {M : ℕ}
    {Φ : EuclideanSpace ℝ (Fin M) → ℝ}
    (hΦ_grad : ∀ y, HasGradientAt Φ (gradient Φ y) y)
    {y_star : EuclideanSpace ℝ (Fin M)} (hLoj : SatisfiesLojasiewiczAt Φ y_star)
    (Q : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hQ_symm : ∀ u v, inner ℝ (Q u) v = inner ℝ u (Q v))
    {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hQ_pos : ∀ v, μ_min * ‖v‖ ^ 2 ≤ inner ℝ v (Q v)) :
    SatisfiesLojasiewiczAt
      (fun w : EuclideanSpace ℝ (Fin (M + M)) ↦
        Φ (fstProdLinear M w) +
          (1 / 2 : ℝ) * inner ℝ (sndProdLinear M w) (Q (sndProdLinear M w)))
      (pairProdEuclid y_star 0) := by
  rw [satisfiesLojasiewiczAt_iff] at hLoj ⊢
  obtain ⟨ν, ⟨hν0, hν_half⟩, γ₁, hγ₁, σ, hσ, hLoj_ball⟩ := hLoj
  have h1_sub_pos : 0 < 1 - ν := by linarith
  have h1_sub_le : 1 - ν ≤ 1 := by linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - ν := by linarith
  set K_Q : ℝ := ‖Q‖ + 1
  have hK_pos : 0 < K_Q := by dsimp [K_Q]; positivity
  set C_q : ℝ := K_Q ^ (1 / 2 : ℝ) / μ_min
  have hCq_pos : 0 < C_q := by dsimp [C_q]; positivity
  set σ_prod : ℝ := min σ (1 / K_Q ^ (1 / 2 : ℝ))
  have hσ_prod : 0 < σ_prod := lt_min hσ (by positivity)
  refine ⟨ν, ⟨hν0, hν_half⟩, 2 * (γ₁ + C_q), by positivity, σ_prod, hσ_prod, fun w hw ↦ ?_⟩
  set y := fstProdLinear M w
  set v := sndProdLinear M w
  have hw_sub : w - pairProdEuclid y_star 0 = pairProdEuclid (y - y_star) v := by
    conv_lhs => rw [← pairProdEuclid_fst_snd w]
    rw [pairProdEuclid_sub, sub_zero]
  have hy_lt : ‖y - y_star‖ < σ :=
    lt_of_le_of_lt (norm_fst_le_pairProdEuclid (y - y_star) v)
      (hw_sub ▸ lt_of_lt_of_le hw (min_le_left _ _))
  have hv_lt : ‖v‖ < 1 / K_Q ^ (1 / 2 : ℝ) :=
    lt_of_le_of_lt (norm_snd_le_pairProdEuclid (y - y_star) v)
      (hw_sub ▸ lt_of_lt_of_le hw (min_le_right _ _))
  have hΦ_bound : |Φ y - Φ y_star| ^ (1 - ν) ≤ γ₁ * ‖gradient Φ y‖ := hLoj_ball y hy_lt
  set q : ℝ := (1 / 2 : ℝ) * inner ℝ v (Q v)
  have hq_nn : 0 ≤ q :=
    mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ_min.le (sq_nonneg _)) (hQ_pos v))
  have hQv_upper : inner ℝ v (Q v) ≤ K_Q * ‖v‖ ^ 2 := by
    calc inner ℝ v (Q v) ≤ ‖v‖ * ‖Q v‖ := real_inner_le_norm v (Q v)
      _ ≤ ‖v‖ * (‖Q‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm v) (norm_nonneg v)
      _ ≤ K_Q * ‖v‖ ^ 2 := by dsimp [K_Q]; nlinarith [sq_nonneg ‖v‖]
  have hQv_lower : μ_min * ‖v‖ ≤ ‖Q v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · rw [← hv0, mul_zero]; exact norm_nonneg _
    · have h1 := le_trans (hQ_pos v) (real_inner_le_norm v (Q v))
      nlinarith
  have hK_sq : (K_Q ^ (1 / 2 : ℝ)) ^ 2 = K_Q := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK_pos.le, Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  have hq_le1 : q ≤ 1 := by
    have hv_sq : ‖v‖ ^ 2 ≤ 1 / K_Q := by
      have h1 : ‖v‖ ^ 2 ≤ (1 / K_Q ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) hv_lt.le 2
      rwa [div_pow, one_pow, hK_sq] at h1
    calc q ≤ (1 / 2 : ℝ) * (K_Q * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hQv_upper (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (K_Q * (1 / K_Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_sq hK_pos.le) (by norm_num)
      _ = 1 / 2 := by field_simp [hK_pos.ne']
      _ ≤ 1 := by norm_num
  have hq_bound : q ^ (1 - ν) ≤ C_q * ‖Q v‖ := by
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · rw [← hq0, Real.zero_rpow h1_sub_pos.ne']; positivity
    · have hq_exp : q ^ (1 - ν) ≤ q ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hhalf_le
      have hv_div : ‖v‖ ≤ ‖Q v‖ / μ_min := (le_div_iff₀ hμ_min).mpr (by linarith)
      have hq_sq : q ≤ K_Q * (‖Q v‖ / μ_min) ^ 2 := by
        calc q ≤ inner ℝ v (Q v) := by dsimp only [q] at hq_nn ⊢; linarith
          _ ≤ K_Q * ‖v‖ ^ 2 := hQv_upper
          _ ≤ K_Q * (‖Q v‖ / μ_min) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv_div 2) hK_pos.le
      have hr := Real.rpow_le_rpow hq_nn hq_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hdiv_nn : 0 ≤ ‖Q v‖ / μ_min := div_nonneg (norm_nonneg _) hμ_min.le
      rw [Real.mul_rpow hK_pos.le (sq_nonneg _), ← Real.rpow_natCast (‖Q v‖ / μ_min) 2,
        ← Real.rpow_mul hdiv_nn, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      calc q ^ (1 - ν) ≤ q ^ (1 / 2 : ℝ) := hq_exp
        _ ≤ K_Q ^ (1 / 2 : ℝ) * (‖Q v‖ / μ_min) := hr
        _ = C_q * ‖Q v‖ := by dsimp [C_q]; ring
  have hgrad_prod :
      gradient (fun z : EuclideanSpace ℝ (Fin (M + M)) ↦
        Φ (fstProdLinear M z) +
          (1 / 2 : ℝ) * inner ℝ (sndProdLinear M z) (Q (sndProdLinear M z))) w =
      pairProdEuclid (gradient Φ y) (Q v) :=
    (hasGradientAt_separable_prod (hΦ_grad y) (hasGradientAt_half_symm_quad Q hQ_symm v)).gradient
  have hval_diff :
      |(Φ y + q) -
        (Φ (fstProdLinear M (pairProdEuclid y_star 0)) +
          (1 / 2 : ℝ) * inner ℝ (sndProdLinear M (pairProdEuclid y_star 0))
            (Q (sndProdLinear M (pairProdEuclid y_star 0))))| ≤
        |Φ y - Φ y_star| + q := by
    simp only [fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid, map_zero,
      inner_zero_left, mul_zero, add_zero]
    calc |(Φ y + q) - Φ y_star| = |(Φ y - Φ y_star) + q| := by ring_nf
      _ ≤ |Φ y - Φ y_star| + |q| := abs_add_le _ _
      _ = |Φ y - Φ y_star| + q := by rw [abs_of_nonneg hq_nn]
  have hpow_le :
      |(Φ y + q) -
        (Φ (fstProdLinear M (pairProdEuclid y_star 0)) +
          (1 / 2 : ℝ) * inner ℝ (sndProdLinear M (pairProdEuclid y_star 0))
            (Q (sndProdLinear M (pairProdEuclid y_star 0))))| ^ (1 - ν) ≤
        |Φ y - Φ y_star| ^ (1 - ν) + q ^ (1 - ν) :=
    le_trans (Real.rpow_le_rpow (abs_nonneg _) hval_diff h1_sub_pos.le)
      (rpow_add_le_add_rpow (abs_nonneg _) hq_nn h1_sub_pos h1_sub_le)
  rw [hgrad_prod]
  have hn1 := norm_fst_le_pairProdEuclid (gradient Φ y) (Q v)
  have hn2 := norm_snd_le_pairProdEuclid (gradient Φ y) (Q v)
  have hcomb : γ₁ * ‖gradient Φ y‖ + C_q * ‖Q v‖ ≤
      2 * (γ₁ + C_q) * ‖pairProdEuclid (gradient Φ y) (Q v)‖ := by
    nlinarith [norm_nonneg (pairProdEuclid (gradient Φ y) (Q v))]
  exact le_trans hpow_le (le_trans (add_le_add hΦ_bound hq_bound) hcomb)

/-! ### Reduced Inverse Negative Laplacian Operator $A_h^{-1}$ on $\mathbb{R}^{N^2 - 1}$ -/

/-- Symmetric positive-definite linear operator representing $(-\Delta_h)^{-1}$ in orthonormal
coordinates on $\mathbb{R}^{N^2 - 1}$. -/
def invNegLaplacianReduced (L : ℝ) (hL : 0 < L) (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (Fin (reducedDim N)) →L[ℝ] EuclideanSpace ℝ (Fin (reducedDim N)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ toReduced (invNegLaplacian L hL (fromReduced 0 v))
      map_add' := fun v₁ v₂ ↦ by
        rw [fromReduced_zero_add,
          invNegLaplacian_add_of_mem hL (fromReduced_zero_mem_zeroMeanSubspace v₁)
            (fromReduced_zero_mem_zeroMeanSubspace v₂),
          toReduced_add]
      map_smul' := fun c v ↦ by
        rw [fromReduced_zero_smul,
          invNegLaplacian_smul_of_mem hL c (fromReduced_zero_mem_zeroMeanSubspace v),
          toReduced_smul, RingHom.id_apply] }

theorem invNegLaplacianReduced_toReduced {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N] {ψ : CellGrid N}
    (hψ : ψ ∈ zeroMeanSubspace N) :
    invNegLaplacianReduced L hL N (toReduced ψ) = toReduced (invNegLaplacian L hL ψ) := by
  have hm : cellInner ψ (oneCellGrid N) = cellInner (0 : CellGrid N) (oneCellGrid N) := by
    rw [mem_zeroMeanSubspace_iff.mp hψ]; simp [cellInner_def]
  change toReduced (invNegLaplacian L hL (fromReduced 0 (toReduced ψ))) = _
  rw [fromReduced_toReduced_of_mass_eq hm]

theorem inner_invNegLaplacianReduced_symm {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (v₁ v₂ : EuclideanSpace ℝ (Fin (reducedDim N))) :
    inner ℝ (invNegLaplacianReduced L hL N v₁) v₂ =
      inner ℝ v₁ (invNegLaplacianReduced L hL N v₂) := by
  set ψ₁ := fromReduced (0 : CellGrid N) v₁
  set ψ₂ := fromReduced (0 : CellGrid N) v₂
  have hψ₁ := fromReduced_zero_mem_zeroMeanSubspace v₁
  have hψ₂ := fromReduced_zero_mem_zeroMeanSubspace v₂
  have hv₁ : v₁ = toReduced ψ₁ := (toReduced_fromReduced 0 v₁).symm
  have hv₂ : v₂ = toReduced ψ₂ := (toReduced_fromReduced 0 v₂).symm
  change inner ℝ (toReduced (invNegLaplacian L hL ψ₁)) v₂ =
    inner ℝ v₁ (toReduced (invNegLaplacian L hL ψ₂))
  rw [hv₁, hv₂, inner_toReduced, inner_toReduced,
    zeroMeanProj_eq_self (invNegLaplacian_mem_zeroMeanSubspace L hL ψ₁),
    zeroMeanProj_eq_self hψ₂, zeroMeanProj_eq_self hψ₁,
    zeroMeanProj_eq_self (invNegLaplacian_mem_zeroMeanSubspace L hL ψ₂),
    cellInner_invNegLaplacian_symm L hL hψ₁ hψ₂]

theorem hMinus1Norm_sq_eq_inner_invNegLaplacianReduced {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    {ψ : CellGrid N} (hψ : ψ ∈ zeroMeanSubspace N) :
    hMinus1Norm L hL ψ ^ 2 =
      gridStep L N ^ 2 * inner ℝ (toReduced ψ) (invNegLaplacianReduced L hL N (toReduced ψ)) := by
  rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hψ, invNegLaplacianReduced_toReduced hL hψ,
    inner_toReduced, zeroMeanProj_eq_self hψ,
    zeroMeanProj_eq_self (invNegLaplacian_mem_zeroMeanSubspace L hL ψ), cellInner_comm]

theorem exists_invNegLaplacianReduced_bounds {L : ℝ} (hL : 0 < L) (N : ℕ) [NeZero N] :
    ∃ (μ_min μ_max : ℝ), 0 < μ_min ∧ 0 < μ_max ∧
      ∀ v : EuclideanSpace ℝ (Fin (reducedDim N)),
        μ_min * ‖v‖ ^ 2 ≤ inner ℝ v (invNegLaplacianReduced L hL N v) ∧
        ‖invNegLaplacianReduced L hL N v‖ ≤ μ_max * ‖v‖ := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  refine ⟨c_min / gridStep L N ^ 2, C_inv, by positivity, hC_inv, fun v ↦ ?_⟩
  set ψ := fromReduced (0 : CellGrid N) v
  have hψ := fromReduced_zero_mem_zeroMeanSubspace v
  have hv_eq : toReduced ψ = v := toReduced_fromReduced 0 v
  have h1 := (hspec ψ hψ).1
  have h3 := (hspec ψ hψ).2.2
  rw [hMinus1Norm_sq_eq_inner_invNegLaplacianReduced hL hψ, hv_eq] at h1
  rw [← invNegLaplacianReduced_toReduced hL hψ, hv_eq] at h3
  refine ⟨?_, h3⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hh_sq_pos]
  linarith

/-! ### Section 4.1: BDF2 Scheme, Solvability, Modified Energy Stability, and Convergence -/

/-- Eq. (4.2) (`\label{equ2}`): BDF2 second-order backward difference stencil decomposition
`3 u^{n+1} - 4 u^n + u^{n-1} = 2 δu^{n+1} + (δu^{n+1} - δu^n)`. -/
theorem bdf2_stencil_identity {N : ℕ} (u_prev u_curr u_next : CellGrid N) (p : ZMod N × ZMod N) :
    3 * u_next p - 4 * u_curr p + u_prev p =
      2 * (u_next p - u_curr p) + ((u_next p - u_curr p) - (u_curr p - u_prev p)) := by
  ring

/-- Single step of the fully discrete BDF2 scheme Eq. (4.1) (`\label{equ1}`). -/
def IsBDF2Step (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next ∧
  ω_next = chemPotential L ε J u_next

@[simp]
theorem isBDF2Step_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) :
    IsBDF2Step L τ ε J u_prev u_curr u_next ω_next ↔
      (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next ∧
      ω_next = chemPotential L ε J u_next := by
  delta IsBDF2Step; exact Iff.rfl

theorem IsBDF2Step.lap_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsBDF2Step L τ ε J u_prev u_curr u_next ω_next) :
    (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) = laplacianH L ω_next :=
  hstep.1

theorem IsBDF2Step.pot_eq {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsBDF2Step L τ ε J u_prev u_curr u_next ω_next) :
    ω_next = chemPotential L ε J u_next :=
  hstep.2

/-- Sequence $(u_h^n, \omega_h^n)_{n \ge 0}$ generated by the BDF2 scheme Eq. (4.1) (`n + 2` solves
from `n` and `n + 1` for all `n ≥ 0`). -/
def IsBDF2Seq (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) : Prop :=
  ∀ n : ℕ, IsBDF2Step L τ ε J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2))

@[simp]
theorem isBDF2Seq_iff (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u ω : ℕ → CellGrid N) :
    IsBDF2Seq L τ ε J u ω ↔
      ∀ n : ℕ, IsBDF2Step L τ ε J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2)) := by
  delta IsBDF2Seq; exact Iff.rfl

theorem IsBDF2Seq.step {L τ ε : ℝ} {N : ℕ} [NeZero N] {J : VertexGrid N}
    {u ω : ℕ → CellGrid N} (hseq : IsBDF2Seq L τ ε J u ω) (n : ℕ) :
    IsBDF2Step L τ ε J (u n) (u (n + 1)) (u (n + 2)) (ω (n + 2)) :=
  hseq n

/-- Matrix-form BDF2 step Eq. (4.8) (`\label{equ11}`). -/
def IsBDF2MatrixStep (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) : Prop :=
  (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) =
    -(negLaplacianMatrix L N *ᵥ ω_next) ∧
  ω_next = (fun p ↦ u_next p ^ 3 - u_next p) + ε ^ 2 • (nonlocalMatrix L J *ᵥ u_next)

theorem isBDF2MatrixStep_iff_step (L τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u_prev u_curr u_next ω_next : CellGrid N) :
    IsBDF2MatrixStep L τ ε J u_prev u_curr u_next ω_next ↔
      IsBDF2Step L τ ε J u_prev u_curr u_next ω_next := by
  unfold IsBDF2MatrixStep IsBDF2Step
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq,
      chemPotential_apply]; ring
  · rw [h1]; funext p; simp [negLaplacianMatrix_mulVec_eq_neg_laplacianH]
  · rw [h2]; funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonlocalMatrix_mulVec_eq,
      chemPotential_apply]; ring

/-- Algebraic equivalence between a BDF2 step with step size `τ` and a Backward Euler step with
effective step size `(2 / 3) * τ` from the extrapolated state `(4 / 3) u^n - (1 / 3) u^{n-1}`. -/
theorem isBDF2Step_iff_backwardEulerStep (L : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (ε : ℝ)
    {N : ℕ} [NeZero N] (J : VertexGrid N) (u_prev u_curr u_next ω_next : CellGrid N) :
    IsBDF2Step L τ ε J u_prev u_curr u_next ω_next ↔
      IsBackwardEulerStep L ((2 / 3 : ℝ) * τ) ε J
        (fun p ↦ (4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p) u_next ω_next := by
  rw [isBDF2Step_iff, isBackwardEulerStep_iff]
  have hstencil :
      (fun p ↦ (3 * u_next p - 4 * u_curr p + u_prev p) / (2 * τ)) =
      (fun p ↦ (u_next p - ((4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p)) /
        ((2 / 3 : ℝ) * τ)) := by
    funext p; field_simp [hτ]; ring
  rw [hstencil]

/-- Mass conservation for a single BDF2 step under initial mass compatibility
`(u^n ‖ 1) = (u^{n-1} ‖ 1)` (`NCHV3.tex`, line 777). -/
theorem IsBDF2Step.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsBDF2Step L τ ε J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    cellInner (u_next - u_curr) (oneCellGrid N) = 0 ∧
    cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by
  have hbe := (isBDF2Step_iff_backwardEulerStep L hτ.ne' ε J u_prev u_curr u_next ω_next).mp hstep
  have hm_be := (hbe.mass_conservation hL (by positivity)).2
  have href :
      (fun p ↦ (4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p) =
        (4 / 3 : ℝ) • u_curr - (1 / 3 : ℝ) • u_prev := rfl
  rw [href, cellInner_sub_left, cellInner_smul_left, cellInner_smul_left, ← hmass_prev] at hm_be
  have hm_eq : cellInner u_next (oneCellGrid N) = cellInner u_curr (oneCellGrid N) := by linarith
  exact ⟨by rw [cellInner_sub_left, hm_eq, sub_self], hm_eq⟩

theorem IsBDF2Seq.mass_conservation {L τ ε : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} {u ω : ℕ → CellGrid N}
    (hseq : IsBDF2Seq L τ ε J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
  have hpair : ∀ k : ℕ,
      cellInner (u k) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) ∧
      cellInner (u (k + 1)) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hmass_init⟩
    | succ m ih =>
      have hm_step := ((hseq m).mass_conservation hL hτ (ih.2.trans ih.1.symm)).2
      exact ⟨ih.2, hm_step.trans ih.2⟩
  exact fun n ↦ (hpair n).1

/-- Theorem 4.1 (`\label{Th1}`, unique solvability): when
$\tau \le \frac{2 \gamma_0}{C_J \varepsilon^4}$, the BDF2 scheme Eq. (4.1) has a unique solution
$(u_h^{n+1}, \omega_h^{n+1})$ for every pair $(u_h^{n-1}, u_h^n)$. -/
theorem existsUnique_bdf2Step {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hε : 0 < ε)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    (u_prev u_curr : CellGrid N) :
    ∃ (u_next ω_next : CellGrid N),
      IsBDF2Step L τ ε J u_prev u_curr u_next ω_next ∧
      (∀ u' ω' : CellGrid N,
        IsBDF2Step L τ ε J u_prev u_curr u' ω' → u' = u_next ∧ ω' = ω_next) := by
  have hτ_eff_pos : 0 < (2 / 3 : ℝ) * τ := by positivity
  have hτ_eff_le : (2 / 3 : ℝ) * τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4) := by linarith
  set u_ref : CellGrid N := fun p ↦ (4 / 3 : ℝ) * u_curr p - (1 / 3 : ℝ) * u_prev p
  obtain ⟨u_next, ω_next, hbe, _, _, huniq⟩ :=
    existsUnique_backwardEulerStep hL hτ_eff_pos hε hCJ_pos hJ_nn hJ_even hCJ hτ_eff_le u_ref
  refine ⟨u_next, ω_next,
    (isBDF2Step_iff_backwardEulerStep L hτ.ne' ε J u_prev u_curr u_next ω_next).mpr hbe,
    fun u' ω' h' ↦ huniq u' ω'
      ((isBDF2Step_iff_backwardEulerStep L hτ.ne' ε J u_prev u_curr u' ω').mp h')⟩

/-- Infinite-trajectory existence producer for `IsBDF2Seq`. -/
theorem exists_bdf2Seq {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hε : 0 < ε)
    (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    (u₀ u₁ : CellGrid N) :
    ∃ (u ω : ℕ → CellGrid N), u 0 = u₀ ∧ u 1 = u₁ ∧ IsBDF2Seq L τ ε J u ω := by
  have hex : ∀ p : CellGrid N × CellGrid N, ∃ (u_next ω_next : CellGrid N),
      IsBDF2Step L τ ε J p.1 p.2 u_next ω_next := fun p ↦ by
    obtain ⟨u_next, ω_next, hstep, _⟩ :=
      existsUnique_bdf2Step hL hτ hε hCJ_pos hJ_nn hJ_even hCJ hτ_le p.1 p.2
    exact ⟨u_next, ω_next, hstep⟩
  choose nextU nextW hnext using hex
  let state : ℕ → CellGrid N × CellGrid N :=
    fun n ↦ Nat.rec (u₀, u₁) (fun _ st ↦ (st.2, nextU st)) n
  let u : ℕ → CellGrid N := fun n ↦ (state n).1
  let ω : ℕ → CellGrid N := fun n ↦
    match n with
    | 0 => chemPotential L ε J u₀
    | 1 => chemPotential L ε J u₁
    | k + 2 => nextW (state k)
  have hu1 : u 1 = u₁ := rfl
  have hst2 : ∀ k : ℕ, (state k).2 = u (k + 1) := fun _ ↦ rfl
  have hst_next : ∀ k : ℕ, u (k + 2) = nextU (state k) := fun _ ↦ rfl
  refine ⟨u, ω, rfl, hu1, fun k ↦ ?_⟩
  change IsBDF2Step L τ ε J (state k).1 (u (k + 1)) (u (k + 2)) (nextW (state k))
  rw [← hst2 k, hst_next k]
  exact hnext (state k)

/-- Modified discrete energy $\widetilde{E}_h(u_h, v_h) = E_h(u_h) + \frac{1}{4\tau}\|v_h\|_{-1}^2$
of the BDF2 scheme (`NCHV3.tex`, line 820). -/
def bdf2ModifiedEnergy (L : ℝ) (hL : 0 < L) (τ ε : ℝ) {N : ℕ} [NeZero N] (J : VertexGrid N)
    (u v : CellGrid N) : ℝ :=
  discreteEnergy L ε J u + (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2

@[simp]
theorem bdf2ModifiedEnergy_def (L : ℝ) (hL : 0 < L) (τ ε : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u v : CellGrid N) :
    bdf2ModifiedEnergy L hL τ ε J u v =
      discreteEnergy L ε J u + (1 / (4 * τ)) * hMinus1Norm L hL v ^ 2 := by
  delta bdf2ModifiedEnergy; rfl

/-- Reduced modified discrete energy
$\widetilde{\Phi}(U, V) = \Phi(U) + \frac{1}{4\tau} V^T A_h^{-1} V$ Eq. (4.9) (`\label{equ12}`) on
$\mathbb{R}^{2(N^2 - 1)}$. -/
def bdf2ReducedModifiedEnergy (L : ℝ) (hL : 0 < L) (τ ε : ℝ) {N : ℕ} [NeZero N]
    (J : VertexGrid N) (u₀ : CellGrid N)
    (w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N))) : ℝ :=
  reducedEnergy L ε J u₀ (fstProdLinear (reducedDim N) w) +
    (1 / (4 * τ)) * inner ℝ (sndProdLinear (reducedDim N) w)
      (invNegLaplacianReduced L hL N (sndProdLinear (reducedDim N) w))

theorem bdf2ModifiedEnergy_eq_gridStep_sq_mul_reduced {L : ℝ} (hL : 0 < L) (τ ε : ℝ)
    {N : ℕ} [NeZero N] (J : VertexGrid N) {u₀ u v : CellGrid N}
    (hm : cellInner u (oneCellGrid N) = cellInner u₀ (oneCellGrid N))
    (hv : v ∈ zeroMeanSubspace N) :
    bdf2ModifiedEnergy L hL τ ε J u v =
      gridStep L N ^ 2 * bdf2ReducedModifiedEnergy L hL τ ε J u₀
        (pairProdEuclid (toReduced u) (toReduced v)) := by
  rw [bdf2ModifiedEnergy_def, bdf2ReducedModifiedEnergy,
    fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid,
    discreteEnergy_eq_gridStep_sq_mul_reducedEnergy L ε J hm,
    hMinus1Norm_sq_eq_inner_invNegLaplacianReduced hL hv]
  ring

theorem cellInner_laplacianH_invNegLaplacian {L : ℝ} (hL : 0 < L) {N : ℕ} [NeZero N]
    (ω : CellGrid N) {δ : CellGrid N} (hδ : δ ∈ zeroMeanSubspace N) :
    gridStep L N ^ 2 * cellInner (laplacianH L ω) (invNegLaplacian L hL δ) =
      -(gridStep L N ^ 2 * cellInner ω δ) := by
  set ψ := invNegLaplacian L hL δ
  have hsbp1 := summation_by_parts_grad L ψ ω
  have hsbp2 := summation_by_parts_grad L ω ψ
  have hg_comm : gradInner L ψ ω = gradInner L ω ψ := by
    simp only [gradInner_def, edgeXInner_eq_sum, edgeYInner_eq_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsymm : gridStep L N ^ 2 * cellInner (laplacianH L ω) ψ =
      gridStep L N ^ 2 * cellInner ω (laplacianH L ψ) := by
    rw [cellInner_comm]
    rw [hg_comm] at hsbp1
    linarith
  have hlap_ψ : laplacianH L ψ = -δ := by
    funext p
    have h := congrFun (negLaplacian_invNegLaplacian_of_mem_zeroMeanSubspace L hL hδ) p
    simp only [Pi.neg_apply] at h ⊢
    linarith
  rw [hsymm, hlap_ψ, cellInner_neg_right, mul_neg]

/-- Sharp BDF2 modified-energy dissipation inequality Eq. (4.7) (`\label{equ10}`,
`NCHV3.tex`, line 849). -/
theorem IsBDF2Step.energy_dissipation_sharp {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsBDF2Step L τ ε J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    (3 / (4 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 +
      (nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4) * l2Norm L (u_next - u_curr) ^ 2 +
      (1 / (4 * τ)) * hMinus1Norm L hL ((u_next - u_curr) - (u_curr - u_prev)) ^ 2 +
      bdf2ModifiedEnergy L hL τ ε J u_next (u_next - u_curr) ≤
        bdf2ModifiedEnergy L hL τ ε J u_curr (u_curr - u_prev) := by
  set δ₁ := u_next - u_curr
  set δ₀ := u_curr - u_prev
  have hm_step := hstep.mass_conservation hL hτ hmass_prev
  have hδ₁_mem : δ₁ ∈ zeroMeanSubspace N := mem_zeroMeanSubspace_iff.mpr hm_step.1
  have hδ₀_mem : δ₀ ∈ zeroMeanSubspace N := sub_mem_zeroMeanSubspace_of_mass_eq hmass_prev
  have htest_lap :
      gridStep L N ^ 2 * cellInner (laplacianH L ω_next) (invNegLaplacian L hL δ₁) =
        (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 +
          (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 -
          (1 / (4 * τ)) * hMinus1Norm L hL δ₀ ^ 2 +
          (1 / (4 * τ)) * hMinus1Norm L hL (δ₁ - δ₀) ^ 2 := by
    have hlhs_eq : laplacianH L ω_next = (1 / (2 * τ)) • ((2 : ℝ) • δ₁ + (δ₁ - δ₀)) := by
      rw [← hstep.lap_eq]
      funext p
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, δ₁, δ₀]
      field_simp [hτ.ne']; ring
    rw [hlhs_eq, cellInner_smul_left, cellInner_add_left, cellInner_smul_left]
    have h1 : gridStep L N ^ 2 * cellInner δ₁ (invNegLaplacian L hL δ₁) =
        hMinus1Norm L hL δ₁ ^ 2 := by
      rw [hMinus1Norm_sq_of_mem_zeroMeanSubspace L hL hδ₁_mem, cellInner_comm]
    have h2 : 2 * (gridStep L N ^ 2 * cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁)) =
        hMinus1Norm L hL δ₁ ^ 2 - hMinus1Norm L hL δ₀ ^ 2 + hMinus1Norm L hL (δ₁ - δ₀) ^ 2 := by
      rw [← hMinus1Norm_sq_polarization hL hδ₁_mem hδ₀_mem,
        cellInner_invNegLaplacian_symm L hL (Submodule.sub_mem _ hδ₁_mem hδ₀_mem) hδ₁_mem]
    have hrew :
        gridStep L N ^ 2 * ((1 / (2 * τ)) *
          (2 * cellInner δ₁ (invNegLaplacian L hL δ₁) +
            cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁))) =
        (1 / τ) * (gridStep L N ^ 2 * cellInner δ₁ (invNegLaplacian L hL δ₁)) +
          (1 / (4 * τ)) * (2 * (gridStep L N ^ 2 *
            cellInner (δ₁ - δ₀) (invNegLaplacian L hL δ₁))) := by ring
    rw [hrew, h1, h2]; ring
  have hsum_zero :
      (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 +
        (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 -
        (1 / (4 * τ)) * hMinus1Norm L hL δ₀ ^ 2 +
        (1 / (4 * τ)) * hMinus1Norm L hL (δ₁ - δ₀) ^ 2 +
        gridStep L N ^ 2 * cellInner ω_next δ₁ = 0 := by
    have hc := cellInner_laplacianH_invNegLaplacian hL ω_next hδ₁_mem
    linarith [htest_lap]
  have hdw_ineq :
      gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u_next p)) (oneCellGrid N) -
        gridStep L N ^ 2 * cellInner (fun p ↦ doubleWell (u_curr p)) (oneCellGrid N) -
        (1 / 2 : ℝ) * l2Norm L δ₁ ^ 2 ≤
        gridStep L N ^ 2 * ∑ p : ZMod N × ZMod N, (u_next p ^ 3 - u_next p) * δ₁ p := by
    rw [l2Norm_sq]
    have hpt :
        cellInner (fun p ↦ doubleWell (u_next p)) (oneCellGrid N) -
          cellInner (fun p ↦ doubleWell (u_curr p)) (oneCellGrid N) -
          (1 / 2 : ℝ) * cellInner δ₁ δ₁ ≤
          ∑ p, (u_next p ^ 3 - u_next p) * δ₁ p := by
      simp only [cellInner_def, oneCellGrid_apply, mul_one, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [doubleWell_apply, doubleWell_apply]
      have hid : (u_next p ^ 3 - u_next p) * (u_next p - u_curr p) -
          ((1 / 4 : ℝ) * (u_next p ^ 2 - 1) ^ 2 - (1 / 4 : ℝ) * (u_curr p ^ 2 - 1) ^ 2 -
            (1 / 2 : ℝ) * ((u_next p - u_curr p) * (u_next p - u_curr p))) =
          (1 / 4 : ℝ) * (u_next p - u_curr p) ^ 2 *
            (3 * (u_next p + u_curr p / 3) ^ 2 + (2 / 3 : ℝ) * u_curr p ^ 2) := by ring
      have hnn : 0 ≤ (1 / 4 : ℝ) * (u_next p - u_curr p) ^ 2 *
          (3 * (u_next p + u_curr p / 3) ^ 2 + (2 / 3 : ℝ) * u_curr p ^ 2) := by positivity
      dsimp only [δ₁, Pi.sub_apply]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg (gridStep L N))
    linarith
  have hpol_l2 := cellInner_sub_polarization u_next u_curr
  have hpol_conv := cellInner_gridConv_polarization L hJ_even u_next u_curr
  have hconv_est :
      (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner δ₁ (gridConv L J δ₁) ≤
        (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 + (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by
    have hc := gridStep_sq_cellInner_gridConv_le hL hτ hε hCJ hδ₁_mem
    rw [cellInner_comm] at hc
    have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ ε ^ 2 / 2 by positivity)
    have hrhs : (ε ^ 2 / 2) * ((C_J * τ * ε ^ 2 / 2) * l2Norm L δ₁ ^ 2 +
        (1 / (2 * τ * ε ^ 2)) * hMinus1Norm L hL δ₁ ^ 2) =
        (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 + (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by
      field_simp [hτ.ne', hε.ne']; ring
    rwa [← mul_assoc, hrhs] at hm
  have hω_expand :
      gridStep L N ^ 2 * cellInner ω_next δ₁ =
        gridStep L N ^ 2 * (∑ p, (u_next p ^ 3 - u_next p) * δ₁ p) +
          ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ₁) -
          ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ₁ := by
    rw [hstep.pot_eq]
    simp only [chemPotential_apply, cellInner_def, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have halg_nl :
      ε ^ 2 * convOne L J * (gridStep L N ^ 2 * cellInner u_next δ₁) -
        ε ^ 2 * gridStep L N ^ 2 * cellInner (gridConv L J u_next) δ₁ =
      ((ε ^ 2 * convOne L J / 2) * l2Norm L u_next ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_next (gridConv L J u_next)) -
      ((ε ^ 2 * convOne L J / 2) * l2Norm L u_curr ^ 2 -
        (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner u_curr (gridConv L J u_curr)) +
      (ε ^ 2 * convOne L J / 2) * l2Norm L δ₁ ^ 2 -
      (ε ^ 2 / 2) * gridStep L N ^ 2 * cellInner δ₁ (gridConv L J δ₁) := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq]
    dsimp only [δ₁] at hpol_l2 hpol_conv ⊢
    linear_combination ((ε ^ 2 * convOne L J / 2) * gridStep L N ^ 2) * hpol_l2 -
      ((ε ^ 2 / 2) * gridStep L N ^ 2) * hpol_conv
  have hgap_exp :
      (nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 =
        (ε ^ 2 * convOne L J / 2) * l2Norm L δ₁ ^ 2 - (1 / 2 : ℝ) * l2Norm L δ₁ ^ 2 -
          (ε ^ 4 * C_J * τ / 4) * l2Norm L δ₁ ^ 2 := by
    rw [nonlocalGap_def]; ring
  have hh1_split :
      (1 / τ) * hMinus1Norm L hL δ₁ ^ 2 - (1 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 =
        (3 / (4 * τ)) * hMinus1Norm L hL δ₁ ^ 2 := by ring
  rw [bdf2ModifiedEnergy_def, bdf2ModifiedEnergy_def, discreteEnergy_def, discreteEnergy_def,
    hgap_exp]
  linarith

/-- Theorem 4.2 (`\label{Th2}`, Eq. (4.3)): when $\tau \le \frac{2\gamma_0}{C_J \varepsilon^4}$ and
$(u_h^n \| \mathbf{1}) = (u_h^{n-1} \| \mathbf{1})$, the BDF2 modified energy is nonincreasing:
$\widetilde{E}_h(u_h^{n+1}, \delta u_h^{n+1}) \le \widetilde{E}_h(u_h^n, \delta u_h^n)$. -/
theorem IsBDF2Step.energy_dissipation {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    {u_prev u_curr u_next ω_next : CellGrid N}
    (hstep : IsBDF2Step L τ ε J u_prev u_curr u_next ω_next)
    (hmass_prev : cellInner u_curr (oneCellGrid N) = cellInner u_prev (oneCellGrid N)) :
    bdf2ModifiedEnergy L hL τ ε J u_next (u_next - u_curr) ≤
      bdf2ModifiedEnergy L hL τ ε J u_curr (u_curr - u_prev) := by
  have hsharp := hstep.energy_dissipation_sharp hL hτ hε hJ_even hCJ hmass_prev
  have hpos_den : 0 < C_J * ε ^ 4 := by positivity
  have hmul := (le_div_iff₀ hpos_den).mp hτ_le
  have hgap_nn : 0 ≤ (nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4) *
      l2Norm L (u_next - u_curr) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hh1_nn1 : 0 ≤ (3 / (4 * τ)) * hMinus1Norm L hL (u_next - u_curr) ^ 2 := by positivity
  have hh1_nn2 : 0 ≤ (1 / (4 * τ)) *
      hMinus1Norm L hL ((u_next - u_curr) - (u_curr - u_prev)) ^ 2 := by positivity
  linarith

theorem IsBDF2Seq.modifiedEnergy_antitone {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_le : τ ≤ 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsBDF2Seq L τ ε J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    Antitone (fun n : ℕ ↦ bdf2ModifiedEnergy L hL τ ε J (u (n + 1)) (u (n + 1) - u n)) := by
  have hmass := hseq.mass_conservation hL hτ hmass_init
  exact antitone_nat_of_succ_le fun n ↦
    (hseq n).energy_dissipation hL hτ hε hCJ_pos hJ_even hCJ hτ_le
      ((hmass (n + 1)).trans (hmass n).symm)

theorem analyticOnNhd_inner_clm {M₁ M₂ : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin M₁) →L[ℝ] EuclideanSpace ℝ (Fin M₂)) :
    AnalyticOnNhd ℝ (fun w ↦ inner ℝ (L₁ w) (L₂ w)) Set.univ := by
  have hrew : (fun w ↦ inner ℝ (L₁ w) (L₂ w)) =
      fun w ↦ ∑ i : Fin M₂,
        (EuclideanSpace.proj i |>.comp L₁) w * (EuclideanSpace.proj i |>.comp L₂) w := by
    funext w
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.proj, mul_comm]
  rw [hrew]
  exact analyticOnNhd_finset_sum_fun Finset.univ _ fun i _ ↦
    ((EuclideanSpace.proj i |>.comp L₁).analyticOnNhd Set.univ).mul
      ((EuclideanSpace.proj i |>.comp L₂).analyticOnNhd Set.univ)

theorem analyticOnNhd_bdf2ReducedModifiedEnergy {L : ℝ} (hL : 0 < L) (τ ε : ℝ)
    {N : ℕ} [NeZero N] (J : VertexGrid N) (u₀ : CellGrid N) :
    AnalyticOnNhd ℝ (bdf2ReducedModifiedEnergy L hL τ ε J u₀) Set.univ := by
  unfold bdf2ReducedModifiedEnergy
  have h1 : AnalyticOnNhd ℝ
      (fun w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) ↦
        reducedEnergy L ε J u₀ (fstProdLinear (reducedDim N) w)) Set.univ :=
    (analyticOnNhd_reducedEnergy L ε J u₀).comp
      ((fstProdLinear (reducedDim N)).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
  have h2 : AnalyticOnNhd ℝ
      (fun w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) ↦
        (1 / (4 * τ)) * inner ℝ (sndProdLinear (reducedDim N) w)
          ((invNegLaplacianReduced L hL N |>.comp (sndProdLinear (reducedDim N))) w)) Set.univ :=
    analyticOnNhd_const.mul (analyticOnNhd_inner_clm (sndProdLinear (reducedDim N))
      ((invNegLaplacianReduced L hL N).comp (sndProdLinear (reducedDim N))))
  exact h1.add h2

theorem hasGradientAt_bdf2ReducedModifiedEnergy {L : ℝ} (hL : 0 < L) (τ ε : ℝ)
    {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J) (u₀ : CellGrid N)
    (w : EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N))) :
    HasGradientAt (bdf2ReducedModifiedEnergy L hL τ ε J u₀)
      (pairProdEuclid
        (toReduced (chemPotential L ε J (fromReduced u₀ (fstProdLinear (reducedDim N) w))))
        (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (sndProdLinear (reducedDim N) w))) w := by
  have hQ_symm : ∀ u v,
      inner ℝ (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) u) v =
        inner ℝ u (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) v) := fun u v ↦ by
    simp only [_root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      inner_invNegLaplacianReduced_symm]
  have hfn : bdf2ReducedModifiedEnergy L hL τ ε J u₀ =
      fun z ↦ reducedEnergy L ε J u₀ (fstProdLinear (reducedDim N) z) +
        (1 / 2 : ℝ) * inner ℝ (sndProdLinear (reducedDim N) z)
          (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (sndProdLinear (reducedDim N) z)) := by
    funext z
    simp only [bdf2ReducedModifiedEnergy, _root_.smul_apply, real_inner_smul_right]
    ring
  rw [hfn]
  exact hasGradientAt_separable_prod
    (hasGradientAt_reducedEnergy L ε hJ_even u₀ (fstProdLinear (reducedDim N) w))
    (hasGradientAt_half_symm_quad _ hQ_symm (sndProdLinear (reducedDim N) w))

/-- Explicit Step-3 Łojasiewicz inequality Eq. (4.15) for `bdf2ReducedModifiedEnergy` at
`(y_star, 0)` proved directly via `satisfiesLojasiewiczAt_pair_zero_of_posDef_quad`. -/
theorem satisfiesLojasiewiczAt_bdf2ReducedModifiedEnergy_zero {L τ : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (ε : ℝ) {N : ℕ} [NeZero N] {J : VertexGrid N} (hJ_even : IsEvenVertex J)
    (u₀ : CellGrid N) (y_star : EuclideanSpace ℝ (Fin (reducedDim N))) :
    SatisfiesLojasiewiczAt (bdf2ReducedModifiedEnergy L hL τ ε J u₀)
      (pairProdEuclid y_star 0) := by
  obtain ⟨μ_min, _, hμ_min, _, hQ_bnds⟩ := exists_invNegLaplacianReduced_bounds hL N
  let Q := (1 / (2 * τ)) • invNegLaplacianReduced L hL N
  have hQ_symm : ∀ u v, inner ℝ (Q u) v = inner ℝ u (Q v) := fun u v ↦ by
    simp only [Q, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      inner_invNegLaplacianReduced_symm]
  have hQ_pos : ∀ v, (μ_min / (2 * τ)) * ‖v‖ ^ 2 ≤ inner ℝ v (Q v) := fun v ↦ by
    simp only [Q, _root_.smul_apply, real_inner_smul_right]
    have h := mul_le_mul_of_nonneg_left (hQ_bnds v).1 (show 0 ≤ 1 / (2 * τ) by positivity)
    linarith [show (1 / (2 * τ)) * (μ_min * ‖v‖ ^ 2) = (μ_min / (2 * τ)) * ‖v‖ ^ 2 by ring]
  have hΦ_grad : ∀ y, HasGradientAt (reducedEnergy L ε J u₀)
      (gradient (reducedEnergy L ε J u₀) y) y := fun y ↦ by
    rw [gradient_reducedEnergy L ε hJ_even u₀ y]
    exact hasGradientAt_reducedEnergy L ε hJ_even u₀ y
  have hfn : bdf2ReducedModifiedEnergy L hL τ ε J u₀ =
      fun w ↦ reducedEnergy L ε J u₀ (fstProdLinear (reducedDim N) w) +
        (1 / 2 : ℝ) * inner ℝ (sndProdLinear (reducedDim N) w)
          (Q (sndProdLinear (reducedDim N) w)) := by
    funext w
    simp only [bdf2ReducedModifiedEnergy, Q, _root_.smul_apply, real_inner_smul_right]
    ring
  rw [hfn]
  exact satisfiesLojasiewiczAt_pair_zero_of_posDef_quad hΦ_grad
    (satisfiesLojasiewiczAt_of_analyticOnNhd (analyticOnNhd_reducedEnergy L ε J u₀) y_star)
    Q hQ_symm (by positivity) hQ_pos

/-- Theorem 4.3 (`\label{Th3}`): if $\tau < \frac{2\gamma_0}{C_J \varepsilon^4}$ and
$(u_h^1 \| \mathbf{1}) = (u_h^0 \| \mathbf{1})$, every sequence $(u_h^n, \omega_h^n)_{n \ge 0}$
generated by the BDF2 scheme Eq. (4.1) converges to a steady state $(u_h^\infty, \omega_h^\infty)$
solving `IsSteadyState` Eq. (3.8) with $\Delta_h \omega_h^\infty = 0$, and the modified discrete
energy recovers the original discrete energy at infinity:
$\lim_{n\to\infty} \widetilde{E}_h(u_h^{n+1}, u_h^{n+1} - u_h^n) = \lim_{n\to\infty} E_h(u_h^n) =
E_h(u_h^\infty)$. -/
theorem bdf2Seq_tendsto_steadyState {L τ ε C_J : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hε : 0 < ε) (hCJ_pos : 0 < C_J) {N : ℕ} [NeZero N] {J : VertexGrid N}
    (hJ_nn : ∀ q, 0 ≤ J q) (hJ_even : IsEvenVertex J)
    (hCJ : ∀ (φ ψ : CellGrid N) (α : ℝ), 0 < α →
      -(2 * gridStep L N ^ 2 * cellInner (gridConv L J ψ) (laplacianH L φ)) ≤
        (C_J / α) * l2Norm L ψ ^ 2 + α * h1SemiNorm L φ ^ 2)
    (hτ_lt : τ < 2 * nonlocalGap L ε J / (C_J * ε ^ 4))
    {u ω : ℕ → CellGrid N} (hseq : IsBDF2Seq L τ ε J u ω)
    (hmass_init : cellInner (u 1) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N)) :
    ∃ (u_inf ω_inf : CellGrid N),
      Tendsto u atTop (𝓝 u_inf) ∧
      Tendsto ω atTop (𝓝 ω_inf) ∧
      IsSteadyState L ε J (u 0) u_inf ω_inf ∧
      laplacianH L ω_inf = 0 ∧
      Tendsto (fun n ↦ bdf2ModifiedEnergy L hL τ ε J (u (n + 1)) (u (n + 1) - u n))
        atTop (𝓝 (discreteEnergy L ε J u_inf)) ∧
      Tendsto (fun n ↦ discreteEnergy L ε J (u n))
        atTop (𝓝 (discreteEnergy L ε J u_inf)) := by
  have hh_sq_pos : 0 < gridStep L N ^ 2 := sq_pos_of_pos (gridStep_pos hL N)
  have hmass : ∀ n : ℕ, cellInner (u n) (oneCellGrid N) = cellInner (u 0) (oneCellGrid N) :=
    hseq.mass_conservation hL hτ hmass_init
  have hδ_mem : ∀ n : ℕ, u (n + 1) - u n ∈ zeroMeanSubspace N := fun n ↦
    sub_mem_zeroMeanSubspace_of_mass_eq ((hmass (n + 1)).trans (hmass n).symm)
  have hgap_pos : 0 < nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4 := by
    have hden : 0 < C_J * ε ^ 4 := by positivity
    have hmul := (lt_div_iff₀ hden).mp hτ_lt
    linarith
  have hdiss : ∀ n : ℕ,
      (3 / (4 * τ)) * hMinus1Norm L hL (u (n + 2) - u (n + 1)) ^ 2 +
        (nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4) *
          l2Norm L (u (n + 2) - u (n + 1)) ^ 2 +
        (1 / (4 * τ)) *
          hMinus1Norm L hL ((u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) ^ 2 +
        bdf2ModifiedEnergy L hL τ ε J (u (n + 2)) (u (n + 2) - u (n + 1)) ≤
          bdf2ModifiedEnergy L hL τ ε J (u (n + 1)) (u (n + 1) - u n) := fun n ↦
    (hseq n).energy_dissipation_sharp hL hτ hε hJ_even hCJ
      ((hmass (n + 1)).trans (hmass n).symm)
  have hanti := hseq.modifiedEnergy_antitone hL hτ hε hCJ_pos hJ_even hCJ hτ_lt.le hmass_init
  set E₀ := bdf2ModifiedEnergy L hL τ ε J (u 1) (u 1 - u 0)
  have hl2_succ_bdd : ∀ n : ℕ, l2Norm L (u (n + 1)) ^ 2 ≤ 2 * E₀ + (3 / 2 : ℝ) * L ^ 2 := fun n ↦ by
    have he_le : discreteEnergy L ε J (u (n + 1)) ≤ E₀ := by
      have hmod := hanti (Nat.zero_le n)
      dsimp only at hmod
      rw [bdf2ModifiedEnergy_def] at hmod
      have hnn : 0 ≤ (1 / (4 * τ)) * hMinus1Norm L hL (u (n + 1) - u n) ^ 2 := by positivity
      linarith
    linarith [discreteEnergy_ge_half_l2Norm_sq L ε hJ_nn (u (n + 1))]
  set Y : ℕ → EuclideanSpace ℝ (Fin (reducedDim N)) := fun n ↦ toReduced (u n)
  set Z : ℕ → EuclideanSpace ℝ (Fin (reducedDim N + reducedDim N)) :=
    fun n ↦ pairProdEuclid (Y (n + 1)) (Y (n + 1) - Y n)
  have hY_bdd : Bornology.IsBounded (Set.range Y) := by
    have hb : ∀ n : ℕ, l2Norm L (u n) ^ 2 ≤
        max (l2Norm L (u 0) ^ 2) (2 * E₀ + (3 / 2 : ℝ) * L ^ 2) := fun n ↦ by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (hl2_succ_bdd k) (le_max_right _ _)
    exact isBounded_range_toReduced_of_l2Norm_sq_le hL hb
  have hZ_bdd : Bornology.IsBounded (Set.range Z) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hY_bdd
    have hR_nn : 0 ≤ R := by
      have h0 := hR (Set.mem_range_self 0)
      rw [Metric.mem_closedBall, dist_zero_right] at h0
      exact le_trans (norm_nonneg _) h0
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨3 * R, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖Y (n + 1)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self (n + 1))
    have h0 : ‖Y n‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_range_self n)
    have hdiff : ‖Y (n + 1) - Y n‖ ≤ 2 * R := by
      linarith [norm_sub_le (Y (n + 1)) (Y n)]
    have hsq : ‖Z n‖ ^ 2 ≤ (3 * R) ^ 2 := by
      dsimp only [Z]
      rw [norm_sq_pairProdEuclid]
      nlinarith [norm_nonneg (Y (n + 1)), norm_nonneg (Y (n + 1) - Y n)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨c_min, _, C_inv, hc_min, _, hC_inv, hspec⟩ := exists_invNegLaplacian_spectral_bounds hL N
  set G := bdf2ReducedModifiedEnergy L hL τ ε J (u 0)
  have hG_an := analyticOnNhd_bdf2ReducedModifiedEnergy hL τ ε J (u 0)
  have hH1 : ∃ c₂ > (0 : ℝ), ∀ n : ℕ, G (Z n) - G (Z (n + 1)) ≥ c₂ * ‖Z (n + 1) - Z n‖ ^ 2 := by
    set c_step := min (3 * c_min / (4 * τ * gridStep L N ^ 2))
      (c_min / (4 * τ * gridStep L N ^ 2))
    have hc_pos : 0 < c_step := lt_min (by positivity) (by positivity)
    refine ⟨c_step, hc_pos, fun n ↦ ?_⟩
    have hd := hdiss n
    rw [bdf2ModifiedEnergy_eq_gridStep_sq_mul_reduced hL τ ε J (hmass (n + 2)) (hδ_mem (n + 1)),
      bdf2ModifiedEnergy_eq_gridStep_sq_mul_reduced hL τ ε J (hmass (n + 1)) (hδ_mem n)] at hd
    have hnn_l2 : 0 ≤ (nonlocalGap L ε J / 2 - ε ^ 4 * C_J * τ / 4) *
        l2Norm L (u (n + 2) - u (n + 1)) ^ 2 := mul_nonneg hgap_pos.le (sq_nonneg _)
    have hsp1 : c_min * ‖Y (n + 2) - Y (n + 1)‖ ^ 2 ≤
        hMinus1Norm L hL (u (n + 2) - u (n + 1)) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec _ (hδ_mem (n + 1))).1
    have hdd_mem : (u (n + 2) - u (n + 1)) - (u (n + 1) - u n) ∈ zeroMeanSubspace N :=
      Submodule.sub_mem _ (hδ_mem (n + 1)) (hδ_mem n)
    have hsp2 : c_min * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 ≤
        hMinus1Norm L hL ((u (n + 2) - u (n + 1)) - (u (n + 1) - u n)) ^ 2 := by
      simpa only [Y, toReduced_sub] using (hspec _ hdd_mem).1
    have hZ_norm : ‖Z (n + 1) - Z n‖ ^ 2 =
        ‖Y (n + 2) - Y (n + 1)‖ ^ 2 + ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 := by
      dsimp only [Z]
      rw [pairProdEuclid_sub, norm_sq_pairProdEuclid]
    have hm1 := mul_le_mul_of_nonneg_left hsp1 (show 0 ≤ 3 / (4 * τ) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hsp2 (show 0 ≤ 1 / (4 * τ) by positivity)
    have hm1_eq : (3 / (4 * τ)) * (c_min * ‖Y (n + 2) - Y (n + 1)‖ ^ 2) =
        (3 * c_min / (4 * τ)) * ‖Y (n + 2) - Y (n + 1)‖ ^ 2 := by ring
    have hm2_eq : (1 / (4 * τ)) * (c_min * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2) =
        (c_min / (4 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ^ 2 := by ring
    rw [hm1_eq] at hm1
    rw [hm2_eq] at hm2
    have hc_le1 : c_step * gridStep L N ^ 2 ≤ 3 * c_min / (4 * τ) := by
      have := mul_le_mul_of_nonneg_right (min_le_left
        (3 * c_min / (4 * τ * gridStep L N ^ 2)) (c_min / (4 * τ * gridStep L N ^ 2))) hh_sq_pos.le
      have heq : (3 * c_min / (4 * τ * gridStep L N ^ 2)) * gridStep L N ^ 2 =
          3 * c_min / (4 * τ) := by field_simp [hτ.ne', (gridStep_pos hL N).ne']
      rwa [heq] at this
    have hc_le2 : c_step * gridStep L N ^ 2 ≤ c_min / (4 * τ) := by
      have := mul_le_mul_of_nonneg_right (min_le_right
        (3 * c_min / (4 * τ * gridStep L N ^ 2)) (c_min / (4 * τ * gridStep L N ^ 2))) hh_sq_pos.le
      have heq : (c_min / (4 * τ * gridStep L N ^ 2)) * gridStep L N ^ 2 =
          c_min / (4 * τ) := by field_simp [hτ.ne', (gridStep_pos hL N).ne']
      rwa [heq] at this
    have hprod_le : (c_step * ‖Z (n + 1) - Z n‖ ^ 2) * gridStep L N ^ 2 ≤
        (G (Z n) - G (Z (n + 1))) * gridStep L N ^ 2 := by
      rw [hZ_norm]
      have hsub1 := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg ‖Y (n + 2) - Y (n + 1)‖)
      have hsub2 := mul_le_mul_of_nonneg_right hc_le2
        (sq_nonneg ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖)
      simp only [toReduced_sub] at hd
      dsimp only [G, Z, Y] at hd ⊢
      linarith
    exact le_of_mul_le_mul_right hprod_le hh_sq_pos
  have hH2 : ∃ c₃ > (0 : ℝ), ∀ n : ℕ, ‖gradient G (Z (n + 1))‖ ≤ c₃ * ‖Z (n + 1) - Z n‖ := by
    set c₃ := 2 * C_inv / τ
    refine ⟨c₃, by positivity, fun n ↦ ?_⟩
    set δ₁ := u (n + 2) - u (n + 1)
    set δ₀ := u (n + 1) - u n
    have hδ₁ := hδ_mem (n + 1)
    have hδ₀ := hδ_mem n
    have hdd := Submodule.sub_mem _ hδ₁ hδ₀
    have hgrad_Z : gradient G (Z (n + 1)) =
        pairProdEuclid
          (toReduced (chemPotential L ε J (u (n + 2))))
          (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (Y (n + 2) - Y (n + 1))) := by
      have hg :=
        (hasGradientAt_bdf2ReducedModifiedEnergy hL τ ε hJ_even (u 0) (Z (n + 1))).gradient
      dsimp only [G, Z] at hg ⊢
      rw [hg, fstProdLinear_pairProdEuclid, sndProdLinear_pairProdEuclid,
        fromReduced_toReduced_of_mass_eq (hmass (n + 2))]
    rw [hgrad_Z]
    have hproj_ω : (zeroMeanProj N (ω (n + 2))).1 =
        -(1 / τ) • invNegLaplacian L hL δ₁ -
          (1 / (2 * τ)) • invNegLaplacian L hL (δ₁ - δ₀) := by
      have hlap_eq : (fun p ↦ -laplacianH L (zeroMeanProj N (ω (n + 2))).1 p) =
          -(1 / τ) • δ₁ - (1 / (2 * τ)) • (δ₁ - δ₀) := by
        rw [laplacianH_zeroMeanProj, ← (hseq n).lap_eq]
        funext p
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, δ₁, δ₀]
        field_simp [hτ.ne']; ring
      rw [← invNegLaplacian_negLaplacian_of_mem_zeroMeanSubspace L hL
          (zeroMeanProj N (ω (n + 2))).2, hlap_eq,
        invNegLaplacian_sub_of_mem hL (Submodule.smul_mem _ _ hδ₁) (Submodule.smul_mem _ _ hdd),
        invNegLaplacian_smul_of_mem hL _ hδ₁, invNegLaplacian_smul_of_mem hL _ hdd]
    have hb_fst : ‖toReduced (chemPotential L ε J (u (n + 2)))‖ ≤
        (C_inv / τ) * ‖Y (n + 2) - Y (n + 1)‖ +
          (C_inv / (2 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by
      rw [← (hseq n).pot_eq, ← toReduced_zeroMeanProj (ω (n + 2)), hproj_ω,
        toReduced_sub, toReduced_smul, toReduced_smul]
      have htri := norm_sub_le ((-(1 / τ)) • toReduced (invNegLaplacian L hL δ₁))
        ((1 / (2 * τ)) • toReduced (invNegLaplacian L hL (δ₁ - δ₀)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.mpr hτ), abs_of_pos (by positivity)] at htri
      have hb1 := (hspec δ₁ hδ₁).2.2
      have hb2 := (hspec (δ₁ - δ₀) hdd).2.2
      have hy1 : toReduced δ₁ = Y (n + 2) - Y (n + 1) := toReduced_sub _ _
      have hy2 : toReduced (δ₁ - δ₀) = (Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n) := by
        rw [toReduced_sub, toReduced_sub, toReduced_sub]
      rw [hy1] at hb1; rw [hy2] at hb2
      have hm1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 1 / τ by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ 1 / (2 * τ) by positivity)
      have he1 : (1 / τ) * (C_inv * ‖Y (n + 2) - Y (n + 1)‖) =
          (C_inv / τ) * ‖Y (n + 2) - Y (n + 1)‖ := by ring
      have he2 : (1 / (2 * τ)) * (C_inv * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖) =
          (C_inv / (2 * τ)) * ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ := by ring
      linarith
    have hb_snd : ‖((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (Y (n + 2) - Y (n + 1))‖ ≤
        (C_inv / (2 * τ)) * ‖Y (n + 2) - Y (n + 1)‖ := by
      have hy1 : Y (n + 2) - Y (n + 1) = toReduced δ₁ := (toReduced_sub _ _).symm
      have hlhs : ‖((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (Y (n + 2) - Y (n + 1))‖ =
          (1 / (2 * τ)) * ‖toReduced (invNegLaplacian L hL δ₁)‖ := by
        rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          hy1, invNegLaplacianReduced_toReduced hL hδ₁]
      rw [hlhs]
      have hb1 := (hspec δ₁ hδ₁).2.2
      rw [← hy1] at hb1
      calc (1 / (2 * τ)) * ‖toReduced (invNegLaplacian L hL δ₁)‖
          ≤ (1 / (2 * τ)) * (C_inv * ‖Y (n + 2) - Y (n + 1)‖) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
        _ = (C_inv / (2 * τ)) * ‖Y (n + 2) - Y (n + 1)‖ := by ring
    have hZ_sub : Z (n + 1) - Z n =
        pairProdEuclid (Y (n + 2) - Y (n + 1)) ((Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)) := by
      dsimp only [Z]; exact pairProdEuclid_sub _ _ _ _
    have hn_fst : ‖Y (n + 2) - Y (n + 1)‖ ≤ ‖Z (n + 1) - Z n‖ := by
      rw [hZ_sub]; exact norm_fst_le_pairProdEuclid _ _
    have hn_snd : ‖(Y (n + 2) - Y (n + 1)) - (Y (n + 1) - Y n)‖ ≤ ‖Z (n + 1) - Z n‖ := by
      rw [hZ_sub]; exact norm_snd_le_pairProdEuclid _ _
    have hf1 : ‖toReduced (chemPotential L ε J (u (n + 2)))‖ ≤
        (3 * C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ := by
      have h1 := mul_le_mul_of_nonneg_left hn_fst (show 0 ≤ C_inv / τ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hn_snd (show 0 ≤ C_inv / (2 * τ) by positivity)
      have hsum : (C_inv / τ) * ‖Z (n + 1) - Z n‖ + (C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ =
          (3 * C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ := by ring
      linarith
    have hf2 : ‖((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (Y (n + 2) - Y (n + 1))‖ ≤
        (C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖ :=
      le_trans hb_snd (mul_le_mul_of_nonneg_left hn_fst (by positivity))
    have hsq :
        ‖pairProdEuclid (toReduced (chemPotential L ε J (u (n + 2))))
          (((1 / (2 * τ)) • invNegLaplacianReduced L hL N) (Y (n + 2) - Y (n + 1)))‖ ^ 2 ≤
          (c₃ * ‖Z (n + 1) - Z n‖) ^ 2 := by
      rw [norm_sq_pairProdEuclid]
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) hf1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) hf2 2
      have hcoef : ((3 * C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖) ^ 2 +
          ((C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖) ^ 2 ≤
          ((2 * C_inv / τ) * ‖Z (n + 1) - Z n‖) ^ 2 := by
        have : ((2 * C_inv / τ) * ‖Z (n + 1) - Z n‖) ^ 2 -
            (((3 * C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖) ^ 2 +
              ((C_inv / (2 * τ)) * ‖Z (n + 1) - Z n‖) ^ 2) =
            (3 / 2 : ℝ) * (C_inv / τ) ^ 2 * ‖Z (n + 1) - Z n‖ ^ 2 := by ring
        have hnn : 0 ≤ (3 / 2 : ℝ) * (C_inv / τ) ^ 2 * ‖Z (n + 1) - Z n‖ ^ 2 := by positivity
        linarith
      dsimp only [c₃]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨z_star, hz_lim⟩ := tendsto_of_analytic_gradient_descent hG_an hZ_bdd hH1 hH2
  set y_star := fstProdLinear (reducedDim N) z_star
  have hy_succ : Tendsto (fun n ↦ Y (n + 1)) atTop (𝓝 y_star) := by
    have hc := (fstProdLinear (reducedDim N)).continuous.tendsto z_star |>.comp hz_lim
    have heq : (fstProdLinear (reducedDim N) ∘ Z) = fun n ↦ Y (n + 1) :=
      funext fun n ↦ fstProdLinear_pairProdEuclid _ _
    rwa [heq] at hc
  have hy_lim : Tendsto Y atTop (𝓝 y_star) := (tendsto_add_atTop_iff_nat 1).mp hy_succ
  set u_inf := fromReduced (u 0) y_star
  set ω_inf := chemPotential L ε J u_inf
  have hu_lim : Tendsto u atTop (𝓝 u_inf) := by
    have hc := (continuous_fromReduced (u 0)).tendsto y_star |>.comp hy_lim
    have heq : (fromReduced (u 0) ∘ Y) = u := funext fun n ↦
      fromReduced_toReduced_of_mass_eq (hmass n)
    rwa [heq] at hc
  have hchem_cont : Continuous (chemPotential L ε J) := by
    rw [continuous_pi_iff]
    intro p
    have hconv_cont : Continuous (fun v : CellGrid N ↦ gridConv L J v p) := by
      simp only [gridConv_apply]
      exact continuous_const.mul (continuous_finsetSum _ fun q _ ↦
        continuous_const.mul (continuous_apply _))
    have hpt : (fun v : CellGrid N ↦ chemPotential L ε J v p) =
        fun v ↦ (v p ^ 3 - v p) + ε ^ 2 * convOne L J * v p - ε ^ 2 * gridConv L J v p :=
      funext fun v ↦ chemPotential_apply L ε J v p
    rw [hpt]
    exact ((((continuous_apply p).pow 3).sub (continuous_apply p)).add
      (continuous_const.mul (continuous_apply p))).sub (continuous_const.mul hconv_cont)
  have hω_succ2 : Tendsto (fun n ↦ ω (n + 2)) atTop (𝓝 ω_inf) := by
    have heq : (fun n ↦ ω (n + 2)) = fun n ↦ chemPotential L ε J (u (n + 2)) :=
      funext fun n ↦ (hseq n).pot_eq
    rw [heq]
    exact (hchem_cont.tendsto u_inf).comp (hu_lim.comp (tendsto_add_atTop_nat 2))
  have hω_lim : Tendsto ω atTop (𝓝 ω_inf) := (tendsto_add_atTop_iff_nat 2).mp hω_succ2
  have hlap_cont : Continuous (laplacianH L (N := N)) := by
    rw [continuous_pi_iff]
    intro p
    simp only [laplacianH_apply, diffX_apply, diffY_apply, gradX_apply, gradY_apply]
    fun_prop
  have hlap_zero : laplacianH L ω_inf = 0 := by
    have hlhs : Tendsto (fun n ↦
        (fun p ↦ (3 * u (n + 2) p - 4 * u (n + 1) p + u n p) / (2 * τ))) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro p
      have h2 := tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 2)) p
      have h1 := tendsto_pi_nhds.mp (hu_lim.comp (tendsto_add_atTop_nat 1)) p
      have h0 := tendsto_pi_nhds.mp hu_lim p
      have hlin := (((h2.const_mul 3).sub (h1.const_mul 4)).add h0).div_const (2 * τ)
      have hval : (3 * u_inf p - 4 * u_inf p + u_inf p) / (2 * τ) = 0 := by ring
      rwa [hval] at hlin
    have hrhs : Tendsto (fun n ↦ laplacianH L (ω (n + 2))) atTop (𝓝 (laplacianH L ω_inf)) :=
      (hlap_cont.tendsto ω_inf).comp hω_succ2
    have heq : (fun n ↦ laplacianH L (ω (n + 2))) =
        fun n ↦ (fun p ↦ (3 * u (n + 2) p - 4 * u (n + 1) p + u n p) / (2 * τ)) :=
      funext fun n ↦ ((hseq n).lap_eq).symm
    rw [heq] at hrhs
    exact tendsto_nhds_unique hrhs hlhs
  have he_cont : Continuous (discreteEnergy L ε J (N := N)) := by
    have heq : discreteEnergy L ε J = fun v : CellGrid N ↦
        gridStep L N ^ 2 * (∑ p, doubleWell (v p)) +
          (ε ^ 2 * convOne L J / 2) * (gridStep L N ^ 2 * ∑ p, v p * v p) -
          (ε ^ 2 / 2) * gridStep L N ^ 2 *
            ∑ p, v p * (gridStep L N ^ 2 * ∑ q, J q * v (p.1 - q.1, p.2 - q.2)) := by
      funext v; simp [discreteEnergy_def, l2Norm_sq, cellInner_def, gridConv_apply]
    rw [heq]
    have hdw_c : Continuous doubleWell := by
      have : doubleWell = fun r : ℝ ↦ (1 / 4 : ℝ) * (r ^ 2 - 1) ^ 2 := funext doubleWell_apply
      rw [this]; fun_prop
    exact ((continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        hdw_c.comp (continuous_apply p))).add
      (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).mul (continuous_apply p))))).sub
      (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
        (continuous_apply p).mul (continuous_const.mul (continuous_finsetSum _ fun q _ ↦
          continuous_const.mul (continuous_apply _)))))
  have he_lim : Tendsto (fun n ↦ discreteEnergy L ε J (u n))
      atTop (𝓝 (discreteEnergy L ε J u_inf)) :=
    (he_cont.tendsto u_inf).comp hu_lim
  have hmod_lim : Tendsto (fun n ↦ bdf2ModifiedEnergy L hL τ ε J (u (n + 1)) (u (n + 1) - u n))
      atTop (𝓝 (discreteEnergy L ε J u_inf)) := by
    have hh1_zero : Tendsto (fun n ↦ hMinus1Norm L hL (u (n + 1) - u n) ^ 2) atTop (𝓝 0) := by
      have hc := continuous_hMinus1Norm_sq_fromReduced hL (0 : CellGrid N) |>.tendsto 0
      have hdiff_y : Tendsto (fun n ↦ Y (n + 1) - Y n) atTop (𝓝 0) := by
        simpa [sub_self] using hy_succ.sub hy_lim
      have hcomp := hc.comp hdiff_y
      have h0 : hMinus1Norm L hL (fromReduced 0 0 - (0 : CellGrid N)) ^ 2 = 0 := by
        rw [fromReduced_zero_zero, sub_self, hMinus1Norm_def, invNegLaplacian_zero hL]
        simp [cellInner_def]
      rw [h0] at hcomp
      refine hcomp.congr fun n ↦ ?_
      have heq_u : fromReduced 0 (Y (n + 1) - Y n) - 0 = u (n + 1) - u n := by
        rw [sub_zero, ← toReduced_sub]
        have hm0 : cellInner (u (n + 1) - u n) (oneCellGrid N) =
            cellInner (0 : CellGrid N) (oneCellGrid N) := by
          rw [mem_zeroMeanSubspace_iff.mp (hδ_mem n)]; simp [cellInner_def]
        exact fromReduced_toReduced_of_mass_eq hm0
      dsimp only [Function.comp_apply]
      rw [heq_u]
    have he_succ := he_lim.comp (tendsto_add_atTop_nat 1)
    have hsum := he_succ.add (hh1_zero.const_mul (1 / (4 * τ)))
    simpa [bdf2ModifiedEnergy_def] using hsum
  exact ⟨u_inf, ω_inf, hu_lim, hω_lim,
    (isSteadyState_iff L ε J (u 0) u_inf ω_inf).mpr
      ⟨cellInner_fromReduced_oneCellGrid (u 0) y_star, rfl⟩,
    hlap_zero, hmod_lim, he_lim⟩

end

end Papers.arxiv_2509_10180
