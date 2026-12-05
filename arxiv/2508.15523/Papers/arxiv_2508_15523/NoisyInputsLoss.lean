module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Habib, Remi Chou, Taejoon Kim,
   "Stabilization of Perturbed Loss Function: Differential Privacy without Gradient Noise",
   arXiv:2508.15523 (v1), https://arxiv.org/abs/2508.15523. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15523.Defs
public import Papers.arxiv_2508_15523.TaylorAndNoiselessSPOF

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Noisy-Input Distributed Autoencoder Loss, Theorem 1, and Appendix C.II (`arXiv:2508.15523v1`)

This module formalizes Section V (`main.tex:395-412`, Theorem 1 `\label{eq:lossLjN}`), Appendix
C.II (`main.tex:704-717`), and Appendix E (`main.tex:764-860`) from Habib, Chou, and Kim,
*Stabilization of Perturbed Loss
Function: Differential Privacy without Gradient Noise*, `arXiv:2508.15523v1`, using standard Lean
axioms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Noisy encoder activations and logits (`main.tex:766-827`)**: definitions of `noisyDaHidden`
   ($\hat{h}_{j,r}$) and `noisyDaLogit` ($\hat{z}_{j,i}$), multiplicative scaling identity
   `noisyDaHidden_eq_mul`, affine logit identity `noisyDaLogit_eq_sub`, and
   zero-noise reduction `noisy_reduces_to_noiseless`.
2. **Noisy loss, Taylor coefficients, Theorem 1, and Erratum (`main.tex:399-412, 829-860`)**:
   `noisyUserLoss` ($L_j^{[N]}$), genuine second-order Taylor expansion `noisyUserLossTaylor2`
   and exact affine-substitution coefficient theorem `true_noisy_taylor_coeffs` (showing
   $\tilde{f}_{j,i,k}^{(r)}(a) = b_j^r f_{j,i,k}^{(r)}(a)$ yields quadratic coefficient
   $b_j^2 / 8$ at $a = 0$), the paper's stated `paperNoisyApproxLoss` ($\tilde{L}_j^{[N]}$), and
   `erratum_thm1_quadratic_b_sq` demonstrating that the paper's linear-in-$b_j$ quadratic
   coefficient `b_j * spofAlpha3` disagrees with both the true second-order Taylor polynomial and
   the `b_j ^ 2`-scaled coefficient.
3. **Appendix C.II differential privacy and errata (`main.tex:704-717`)**: positive proof
   `appCII_fixed_b_dp` for a data-independent scalar $b_j > 0$,
   `erratum_appCII_data_dependent_b_fails_dp` proving unbounded Laplace PDF ratios and failure of
   $\varepsilon$-DP when $b_j(\mathcal{D})$ depends on $\mathbf{x}_j$, and
   `erratum_appCII_b_sq_exceeds_scale` showing that for $b_j > 5$ the `b_j ^ 2`-scaled quadratic
   query has $\ell_1$-sensitivity exceeding $b_j \bar{\Delta}_{\mathrm{SPOF}}$.

## Main declarations

- `Papers.arxiv_2508_15523.noisyDaHidden`, `Papers.arxiv_2508_15523.noisyDaLogit`,
  `Papers.arxiv_2508_15523.noisyDaHidden_eq_mul`,
  `Papers.arxiv_2508_15523.noisyDaLogit_eq_sub`,
  `Papers.arxiv_2508_15523.noisy_reduces_to_noiseless`.
- `Papers.arxiv_2508_15523.noisyUserLoss`,
  `Papers.arxiv_2508_15523.noisyUserLossTaylor2`,
  `Papers.arxiv_2508_15523.true_noisy_taylor_coeffs`,
  `Papers.arxiv_2508_15523.paperNoisyApproxLoss`,
  `Papers.arxiv_2508_15523.erratum_thm1_quadratic_b_sq`.
- `Papers.arxiv_2508_15523.fixedScaleSpofQuery`,
  `Papers.arxiv_2508_15523.appCII_fixed_b_dp`,
  `Papers.arxiv_2508_15523.dataDepScale`, `Papers.arxiv_2508_15523.dataDepSpofQuery`,
  `Papers.arxiv_2508_15523.erratum_appCII_data_dependent_b_fails_dp`,
  `Papers.arxiv_2508_15523.fixedScaleBSqSpofQuery`,
  `Papers.arxiv_2508_15523.erratum_appCII_b_sq_exceeds_scale`.

## Source correspondence

- `main.tex:766-827`:
  `noisyDaHidden`, `noisyDaLogit`, `noisyDaHidden_eq_mul`, `noisyDaLogit_eq_sub`,
  `noisy_reduces_to_noiseless`.
- `main.tex:399-412, 829-860`: `noisyUserLoss`, `noisyUserLossTaylor2`,
  `iteratedDeriv_lossSum_comp_affine`, `true_noisy_taylor_coeffs`,
  `true_noisy_taylor_coeffs_zero`, `paperNoisyApproxLoss`, `erratum_thm1_coeff_ne`,
  `erratum_thm1_quadratic_b_sq`.
- `main.tex:704-717`: `fixedScaleSpofQuery`,
  `appCII_fixed_b_dp`, `dataDepScale`, `dataDepSpofQuery`,
  `appCII_data_dependent_b_fails_dp_of_scale_ne`, `erratum_appCII_data_dependent_b_fails_dp`,
  `fixedScaleBSqSpofQuery`, `erratum_appCII_b_sq_exceeds_scale`.

## Formalization Notes

1. `main.tex:403, 408, 849, 852, 856`: Theorem 1 and Appendix E write the
   quadratic coefficient as `b_j * spofAlpha3 = b_j * (0.5 * x - 0.25)` instead of `b_j ^ 2 / 8`
   (the true second-order Taylor coefficient of `lossTerm₁ x + lossTerm₂ x` at `a = 0` under
   `z_hat = b_j * z - t`) or `b_j ^ 2 * spofAlpha3` (from `main.tex:846`).
2. `main.tex:707-716`: When `b_j` depends on the private user input `x_j` via `daHidden`, using
   the data-dependent Laplace scale `b_j(D) * bar_Delta_SPOF / eps` violates `eps`-DP for every
   `eps > 0` (the PDF ratio is unbounded). Moreover, even for constant `b_j > 5`, the
   `b_j ^ 2`-scaled quadratic query has `l1`-sensitivity exceeding `b_j * bar_Delta_SPOF`.
-/

public section

namespace Papers.arxiv_2508_15523

open InformationTheory MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ContDiff Topology NNReal ENNReal

/-! ### 1. Noisy encoder activations and logits -/

section NoisyLogits

/-- Noisy hidden activation $\hat{h}_{j,r} = \sigma((\mathbf{W}_j^\top (\mathbf{x}_j +
\mathbf{n}_j))_r)$ (`main.tex:768`). -/
noncomputable def noisyDaHidden {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) (r : Fin l) : ℝ :=
  Real.sigmoid (((W j)ᵀ *ᵥ (x j + noise)) r)

/-- Unfolding formula for `noisyDaHidden`. -/
lemma noisyDaHidden_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) (r : Fin l) :
    noisyDaHidden W x noise j r = Real.sigmoid (((W j)ᵀ *ᵥ (x j + noise)) r) := by rfl

/-- Positivity of `noisyDaHidden`. -/
lemma noisyDaHidden_pos {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) (r : Fin l) :
    0 < noisyDaHidden W x noise j r :=
  Real.sigmoid_pos _

/-- Upper bound `noisyDaHidden < 1`. -/
lemma noisyDaHidden_lt_one {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) (r : Fin l) :
    noisyDaHidden W x noise j r < 1 :=
  Real.sigmoid_lt_one _

/-- Noisy decoder logit $\hat{z}_{j,i} = \sum_{r=1}^l \hat{W}_{(:i[j]), r} \hat{h}_{j,r}$
(`main.tex:783-785`). -/
noncomputable def noisyDaLogit {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (i : Fin n) : ℝ :=
  ∑ r : Fin l, decoderSubCol W_hat j i r * noisyDaHidden W x noise j r

/-- Unfolding formula for `noisyDaLogit`. -/
lemma noisyDaLogit_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    noisyDaLogit W W_hat x noise j i =
      ∑ r : Fin l, decoderSubCol W_hat j i r * noisyDaHidden W x noise j r := by rfl

/-- Multiplicative scaling identity $\hat{h}_{j,r} = b_{j,r} h_{j,r}$ (`main.tex:768-774`). -/
theorem noisyDaHidden_eq_mul {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) (r : Fin l) :
    noisyDaHidden W x noise j r =
      noisyHiddenScale (daHidden W x j r) (((W j)ᵀ *ᵥ noise) r) * daHidden W x j r := by
  rw [noisyDaHidden_def, daHidden_def, noisyHiddenScale_apply]
  have hlin : ((W j)ᵀ *ᵥ (x j + noise)) r =
      ((W j)ᵀ *ᵥ x j) r + ((W j)ᵀ *ᵥ noise) r := by
    rw [Matrix.mulVec_add, Pi.add_apply]
  rw [hlin, Real.sigmoid_def, Real.sigmoid_def]
  set u : ℝ := ((W j)ᵀ *ᵥ x j) r
  set d : ℝ := ((W j)ᵀ *ᵥ noise) r
  have hexp_neg : Real.exp (-(u + d)) = Real.exp (-u) * (Real.exp d)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have h1 : 1 + Real.exp (-u) ≠ 0 := by positivity
  have h2 : Real.exp d ≠ 0 := Real.exp_ne_zero d
  have h3 : 1 + (Real.exp d - 1) * (1 + Real.exp (-u))⁻¹ ≠ 0 := by
    have hsig_pos : 0 < (1 + Real.exp (-u))⁻¹ := by positivity
    have hsig_le : (1 + Real.exp (-u))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      linarith [Real.exp_pos (-u)]
    have hden_eq : 1 + (Real.exp d - 1) * (1 + Real.exp (-u))⁻¹ =
        (1 - (1 + Real.exp (-u))⁻¹) + Real.exp d * (1 + Real.exp (-u))⁻¹ := by ring
    rw [hden_eq]
    have hpos_prod : 0 < Real.exp d * (1 + Real.exp (-u))⁻¹ := mul_pos (Real.exp_pos d) hsig_pos
    linarith [sub_nonneg.mpr hsig_le]
  have h4 : 1 + Real.exp (-(u + d)) ≠ 0 := by positivity
  have h5 : Real.exp d + Real.exp (-u) ≠ 0 := by positivity
  rw [hexp_neg]
  field_simp [h1, h2, h3, h4, h5]
  rw [eq_div_iff (by linarith [Real.exp_pos (-u), Real.exp_pos d])]
  ring

/-- Affine decomposition of the noisy decoder logit $\hat{z}_{j,i} = b_j z_{j,i} - t_{j,i}$
(`main.tex:782-814`). -/
theorem noisyDaLogit_eq_sub {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (i : Fin n) :
    noisyDaLogit W W_hat x noise j i =
      noisyTotalScale (W j) (daHidden W x j) noise * daLogit W W_hat x j i -
        noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise := by
  rw [noisyDaLogit_def, daLogit_def, noisyShift_def]
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [noisyDaHidden_eq_mul]
  ring

/-- Zero-noise reduction of hidden activations ($\hat{h}_{j,r} = h_{j,r}$). -/
lemma noisyDaHidden_zero {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (x : Fin m → Fin n → ℝ) (j : Fin m) (r : Fin l) :
    noisyDaHidden W x 0 j r = daHidden W x j r := by
  rw [noisyDaHidden_def, daHidden_def, add_zero]

/-- Zero-noise reduction (`main.tex:815-827`): when $\mathbf{n}_j = \mathbf{0}$, every
$b_{j,r} = 1$, $b_j = l$, $t_{j,i} = (l - 1) z_{j,i}$, and $\hat{z}_{j,i} = z_{j,i}$. -/
theorem noisy_reduces_to_noiseless {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (j : Fin m) (i : Fin n) :
    (∀ r : Fin l, noisyHiddenScale (daHidden W x j r) (((W j)ᵀ *ᵥ (0 : Fin n → ℝ)) r) = 1) ∧
    noisyTotalScale (W j) (daHidden W x j) 0 = (l : ℝ) ∧
    noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) 0 =
      ((l : ℝ) - 1) * daLogit W W_hat x j i ∧
    noisyDaLogit W W_hat x 0 j i = daLogit W W_hat x j i := by
  have hb_r : ∀ r : Fin l,
      noisyHiddenScale (daHidden W x j r) (((W j)ᵀ *ᵥ (0 : Fin n → ℝ)) r) = 1 := by
    intro r
    rw [Matrix.mulVec_zero, Pi.zero_apply, noisyHiddenScale_apply, Real.exp_zero]
    ring
  have hbj : noisyTotalScale (W j) (daHidden W x j) 0 = (l : ℝ) := by
    rw [noisyTotalScale_def]
    simp only [hb_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htji : noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) 0 =
      ((l : ℝ) - 1) * daLogit W W_hat x j i := by
    rw [noisyShift_def, daLogit_def]
    dsimp only
    rw [hbj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hb_r r]
    ring
  have hzji : noisyDaLogit W W_hat x 0 j i = daLogit W W_hat x j i := by
    rw [noisyDaLogit_eq_sub, hbj, htji]
    ring
  exact ⟨hb_r, hbj, htji, hzji⟩

end NoisyLogits

/-! ### 2. Noisy loss, genuine Taylor expansion, Theorem 1, and Erratum -/

section NoisyTheorem1

/-- Per-user binary cross-entropy loss $L_j^{[N]}$ under noisy inputs (`main.tex:831-835`). -/
noncomputable def noisyUserLoss {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n, (lossTerm₁ (x j i) (noisyDaLogit W W_hat x noise j i) +
    lossTerm₂ (x j i) (noisyDaLogit W W_hat x noise j i))

/-- Unfolding formula for `noisyUserLoss`. -/
lemma noisyUserLoss_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) :
    noisyUserLoss W W_hat x noise j =
      ∑ i : Fin n, (lossTerm₁ (x j i) (noisyDaLogit W W_hat x noise j i) +
        lossTerm₂ (x j i) (noisyDaLogit W W_hat x noise j i)) := by rfl

/-- Zero-noise reduction of `noisyUserLoss` to `daUserLoss` (`main.tex:827`). -/
lemma noisyUserLoss_zero {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (j : Fin m) :
    noisyUserLoss W W_hat x 0 j = daUserLoss W W_hat x j := by
  rw [noisyUserLoss_def, daUserLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(noisy_reduces_to_noiseless W W_hat x j i).2.2.2]

/-- Genuine second-order Taylor approximation of `noisyUserLoss` around expansion point `a`. -/
noncomputable def noisyUserLossTaylor2 {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (a : ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n,
    (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (noisyDaLogit W W_hat x noise j i) +
      taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a (noisyDaLogit W W_hat x noise j i))

/-- Unfolding formula for `noisyUserLossTaylor2`. -/
lemma noisyUserLossTaylor2_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (a : ℝ) (j : Fin m) :
    noisyUserLossTaylor2 W W_hat x noise a j =
      ∑ i : Fin n,
        (taylorWithinEval (lossTerm₁ (x j i)) 2 Set.univ a (noisyDaLogit W W_hat x noise j i) +
          taylorWithinEval (lossTerm₂ (x j i)) 2 Set.univ a
            (noisyDaLogit W W_hat x noise j i)) := by rfl

/-- Zero-noise reduction of `noisyUserLossTaylor2` to `daUserLossTaylor2`. -/
lemma noisyUserLossTaylor2_zero_noise {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ) (a : ℝ) (j : Fin m) :
    noisyUserLossTaylor2 W W_hat x 0 a j = daUserLossTaylor2 W W_hat x a j := by
  rw [noisyUserLossTaylor2_def, daUserLossTaylor2_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(noisy_reduces_to_noiseless W W_hat x j i).2.2.2]

private lemma iteratedDeriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ω g) (r : ℕ)
    (b t z : ℝ) :
    iteratedDeriv r (fun u ↦ g (b * u - t)) z = b ^ r * iteratedDeriv r g (b * z - t) := by
  have hsub : ContDiff ℝ (r : ℕ∞) (fun v : ℝ ↦ g (v - t)) :=
    (hg.of_le le_top).comp (contDiff_id.sub contDiff_const)
  have hfun : (fun u : ℝ ↦ g (b * u - t)) = fun u ↦ (fun v : ℝ ↦ g (v - t)) (b * u) := rfl
  rw [hfun, iteratedDeriv_comp_const_mul hsub b, iteratedDeriv_comp_sub_const]

/-- Affine chain-rule identity $\tilde{f}_{j,i,k}^{(r)}(a) = b^r f_{j,i,k}^{(r)}(a)$
(`main.tex:846`) for `lossTerm₁`, `lossTerm₂`, and their sum at expansion point `(t + a) / b`. -/
theorem iteratedDeriv_lossSum_comp_affine (r : ℕ) (x a t : ℝ) {b : ℝ} (hb : b ≠ 0) :
    iteratedDeriv r (fun u ↦ lossTerm₁ x (b * u - t)) ((t + a) / b) =
      b ^ r * iteratedDeriv r (lossTerm₁ x) a ∧
    iteratedDeriv r (fun u ↦ lossTerm₂ x (b * u - t)) ((t + a) / b) =
      b ^ r * iteratedDeriv r (lossTerm₂ x) a ∧
    iteratedDeriv r (fun u ↦ lossTerm₁ x (b * u - t) + lossTerm₂ x (b * u - t))
        ((t + a) / b) =
      b ^ r * iteratedDeriv r (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) a := by
  have hpt : b * ((t + a) / b) - t = a := by
    field_simp [hb]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_comp_affine (contDiff_lossTerm₁ x) r b t ((t + a) / b), hpt]
  · rw [iteratedDeriv_comp_affine (contDiff_lossTerm₂ x) r b t ((t + a) / b), hpt]
  · rw [iteratedDeriv_comp_affine (contDiff_lossSum x) r b t ((t + a) / b), hpt]

/-- Substituting $\hat{z} = b z - t$ into `taylorWithinEval` of `lossTerm₁ x + lossTerm₂ x`
around `a` agrees with `taylorWithinEval` in `z` around `(t + a) / b` and yields the genuine
0th-, 1st-, and 2nd-order Taylor coefficients (`main.tex:843-846`). -/
theorem true_noisy_taylor_coeffs (x a t z : ℝ) {b : ℝ} (hb : b ≠ 0) :
    taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      taylorWithinEval (fun u ↦ lossTerm₁ x (b * u - t) + lossTerm₂ x (b * u - t)) 2
        Set.univ ((t + a) / b) z ∧
    taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      (lossTerm₁ x a + lossTerm₂ x a) +
        b * (deriv (lossTerm₁ x) a + deriv (lossTerm₂ x) a) * (z - (t + a) / b) +
        (b ^ 2 / 2 * (deriv (deriv (lossTerm₁ x)) a + deriv (deriv (lossTerm₂ x)) a)) *
          (z - (t + a) / b) ^ 2 ∧
    taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      Real.log (((1 + Real.exp (-a)) / (1 + Real.exp a)) ^ x * (1 + Real.exp a)) +
        b * (1 / (1 + Real.exp (-a)) - x) * (z - (t + a) / b) +
        (b ^ 2 / (2 * (2 + Real.exp a + Real.exp (-a)))) * (z - (t + a) / b) ^ 2 := by
  have hshift : (b * z - t) - a = b * (z - (t + a) / b) := by
    field_simp [hb]
    ring
  have h1 : taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      taylorWithinEval (fun u ↦ lossTerm₁ x (b * u - t) + lossTerm₂ x (b * u - t)) 2
        Set.univ ((t + a) / b) z := by
    let g : ℝ → ℝ := fun w ↦ lossTerm₁ x w + lossTerm₂ x w
    have hpt : b * ((t + a) / b) - t = a := by field_simp [hb]; ring
    have hd1 : deriv (fun u ↦ g (b * u - t)) ((t + a) / b) = b * deriv g a := by
      dsimp only [g]
      have h1' := (iteratedDeriv_lossSum_comp_affine 1 x a t hb).2.2
      rw [iteratedDeriv_one, iteratedDeriv_one, pow_one] at h1'
      exact h1'
    have hd2 : deriv (deriv (fun u ↦ g (b * u - t))) ((t + a) / b) =
        b ^ 2 * deriv (deriv g) a := by
      dsimp only [g]
      have h2' := (iteratedDeriv_lossSum_comp_affine 2 x a t hb).2.2
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h2'
      exact h2'
    rw [TauCeti.taylorWithinEval_univ_two, TauCeti.taylorWithinEval_univ_two, hpt, hd1, hd2,
      hshift]
    ring
  have h3 : taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      Real.log (((1 + Real.exp (-a)) / (1 + Real.exp a)) ^ x * (1 + Real.exp a)) +
        b * (1 / (1 + Real.exp (-a)) - x) * (z - (t + a) / b) +
        (b ^ 2 / (2 * (2 + Real.exp a + Real.exp (-a)))) * (z - (t + a) / b) ^ 2 := by
    rw [taylorWithinEval_lossSum_two, hshift]
    ring
  have h2 : taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ a (b * z - t) =
      (lossTerm₁ x a + lossTerm₂ x a) +
        b * (deriv (lossTerm₁ x) a + deriv (lossTerm₂ x) a) * (z - (t + a) / b) +
        (b ^ 2 / 2 * (deriv (deriv (lossTerm₁ x)) a + deriv (deriv (lossTerm₂ x)) a)) *
          (z - (t + a) / b) ^ 2 := by
    rw [← taylorWithinEval_lossTerm₁_add_lossTerm₂, TauCeti.taylorWithinEval_univ_two,
      TauCeti.taylorWithinEval_univ_two, hshift]
    ring
  exact ⟨h1, h2, h3⟩

/-- Specialization of `true_noisy_taylor_coeffs` at $a = 0$: the true quadratic coefficient is
`b ^ 2 / 8` (compared to `b ^ 2 * spofAlpha3 x` if `1 / 2` is omitted). -/
theorem true_noisy_taylor_coeffs_zero (x t z : ℝ) {b : ℝ} (hb : b ≠ 0) :
    taylorWithinEval (fun w ↦ lossTerm₁ x w + lossTerm₂ x w) 2 Set.univ 0 (b * z - t) =
      spofAlpha1 + b * spofAlpha2 x * (z - t / b) + (b ^ 2 / 8) * (z - t / b) ^ 2 := by
  rw [taylorWithinEval_lossSum_two_zero]
  have hshift : b * z - t = b * (z - t / b) := by
    field_simp [hb]
  rw [hshift]
  ring

/-- Simplified closed form for `noisyUserLossTaylor2` at $a = 0$ when $l \ge 1$. -/
theorem noisyUserLossTaylor2_eq_zero {m n l : ℕ} [NeZero l]
    (W : Fin m → Matrix (Fin n) (Fin l) ℝ) (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ)
    (x : Fin m → Fin n → ℝ) (noise : Fin n → ℝ) (j : Fin m) :
    let bj := noisyTotalScale (W j) (daHidden W x j) noise
    noisyUserLossTaylor2 W W_hat x noise 0 j =
      (n : ℝ) * spofAlpha1 +
        ∑ i : Fin n,
          let zji := daLogit W W_hat x j i
          let tji := noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise
          (bj * spofAlpha2 (x j i) * (zji - tji / bj) + (bj ^ 2 / 8) * (zji - tji / bj) ^ 2) := by
  intro bj
  have hhid : ∀ r : Fin l, daHidden W x j r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦
    ⟨(daHidden_pos W x j r).le, (daHidden_lt_one W x j r).le⟩
  have hbj_ne : noisyTotalScale (W j) (daHidden W x j) noise ≠ 0 :=
    (noisyTotalScale_pos (W j) hhid noise).ne'
  rw [noisyUserLossTaylor2_def]
  simp_rw [taylorWithinEval_lossTerm₁_add_lossTerm₂, noisyDaLogit_eq_sub,
    true_noisy_taylor_coeffs_zero _ _ _ hbj_ne, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [bj]
  ring

/-- Noisy constant coefficient $\alpha_{j,i,1}^{[N]} = \alpha_{j,i,1} = \log 2$
(`main.tex:408`). -/
noncomputable def noisyAlpha1 : ℝ := spofAlpha1

/-- Unfolding formula for `noisyAlpha1`. -/
lemma noisyAlpha1_def : noisyAlpha1 = spofAlpha1 := by rfl

/-- Noisy linear coefficient $\alpha_{j,i,2}^{[N]} = b_j \alpha_{j,i,2}$ (`main.tex:408`). -/
noncomputable def noisyAlpha2 (b x : ℝ) : ℝ := b * spofAlpha2 x

/-- Unfolding formula for `noisyAlpha2`. -/
lemma noisyAlpha2_def (b : ℝ) : noisyAlpha2 b = fun x ↦ b * spofAlpha2 x := by rfl

/-- Evaluation lemma for `noisyAlpha2`. -/
@[simp] lemma noisyAlpha2_apply (b x : ℝ) : noisyAlpha2 b x = b * spofAlpha2 x := by rfl

/-- Paper's stated noisy quadratic coefficient $\alpha_{j,i,3}^{[N]} = b_j \alpha_{j,i,3}$
(`main.tex:403, 408`, omitting both a factor of $b_j$ and the Taylor factor $1/2$). -/
noncomputable def paperNoisyAlpha3 (b x : ℝ) : ℝ := b * spofAlpha3 x

/-- Unfolding formula for `paperNoisyAlpha3`. -/
lemma paperNoisyAlpha3_def (b : ℝ) : paperNoisyAlpha3 b = fun x ↦ b * spofAlpha3 x := by rfl

/-- Evaluation lemma for `paperNoisyAlpha3`. -/
@[simp] lemma paperNoisyAlpha3_apply (b x : ℝ) : paperNoisyAlpha3 b x = b * spofAlpha3 x := by
  rfl

/-- Paper's stated noisy quadratic loss approximation $\tilde{L}_j^{[N]}$ (`main.tex:402-408`). -/
noncomputable def paperNoisyApproxLoss {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) : ℝ :=
  let bj := noisyTotalScale (W j) (daHidden W x j) noise
  (n : ℝ) * noisyAlpha1 +
    ∑ i : Fin n,
      let zji := daLogit W W_hat x j i
      let tji := noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise
      noisyAlpha2 bj (x j i) * (zji - tji / bj) +
        paperNoisyAlpha3 bj (x j i) * (zji - tji / bj) ^ 2

/-- Unfolding formula for `paperNoisyApproxLoss`. -/
lemma paperNoisyApproxLoss_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) :
    paperNoisyApproxLoss W W_hat x noise j =
      let bj := noisyTotalScale (W j) (daHidden W x j) noise
      (n : ℝ) * noisyAlpha1 +
        ∑ i : Fin n,
          let zji := daLogit W W_hat x j i
          let tji := noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise
          noisyAlpha2 bj (x j i) * (zji - tji / bj) +
            paperNoisyAlpha3 bj (x j i) * (zji - tji / bj) ^ 2 := by rfl

/-- Noisy loss approximation using `b_j ^ 2 * spofAlpha3` derived from `main.tex:846`
($\tilde{f}_{j,i,k}^{(2)}(a) = b_j^2 f_{j,i,k}^{(2)}(a)$ without the $1/2$ Taylor factor). -/
noncomputable def bSqNoisyApproxLoss {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) : ℝ :=
  let bj := noisyTotalScale (W j) (daHidden W x j) noise
  (n : ℝ) * noisyAlpha1 +
    ∑ i : Fin n,
      let zji := daLogit W W_hat x j i
      let tji := noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise
      noisyAlpha2 bj (x j i) * (zji - tji / bj) +
        (bj ^ 2 * spofAlpha3 (x j i)) * (zji - tji / bj) ^ 2

/-- Unfolding formula for `bSqNoisyApproxLoss`. -/
lemma bSqNoisyApproxLoss_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (W_hat : Matrix (Fin (m * l)) (Fin n) ℝ) (x : Fin m → Fin n → ℝ)
    (noise : Fin n → ℝ) (j : Fin m) :
    bSqNoisyApproxLoss W W_hat x noise j =
      let bj := noisyTotalScale (W j) (daHidden W x j) noise
      (n : ℝ) * noisyAlpha1 +
        ∑ i : Fin n,
          let zji := daLogit W W_hat x j i
          let tji := noisyShift (W j) (decoderSubCol W_hat j i) (daHidden W x j) noise
          noisyAlpha2 bj (x j i) * (zji - tji / bj) +
            (bj ^ 2 * spofAlpha3 (x j i)) * (zji - tji / bj) ^ 2 := by rfl

/-- Coefficient-level Theorem 1 discrepancy: whenever `b > 0`, `b ∉ {1, 2}`, and `x ∈ {0, 1}`,
`paperNoisyAlpha3 b x` disagrees with both `b ^ 2 / 8` and `b ^ 2 * spofAlpha3 x`. -/
theorem erratum_thm1_coeff_ne {b x : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hb2 : b ≠ 2)
    (hx : x = 0 ∨ x = 1) :
    paperNoisyAlpha3 b x ≠ b ^ 2 / 8 ∧ paperNoisyAlpha3 b x ≠ b ^ 2 * spofAlpha3 x := by
  rw [paperNoisyAlpha3_apply, spofAlpha3_apply]
  rcases hx with rfl | rfl
  · constructor <;> intro hEq
    · nlinarith
    · have : b * (b - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | h1
      · exact hb.ne' rfl
      · exact hb1 (by linarith)
  · constructor <;> intro hEq
    · have : b * (b - 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | h2
      · exact hb.ne' rfl
      · exact hb2 (by linarith)
    · have : b * (b - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | h1
      · exact hb.ne' rfl
      · exact hb1 (by linarith)

/-- Theorem 1 erratum (`main.tex:403, 408, 849, 852, 856`): there exist a normalized dataset `D`,
nonzero environmental noise `noise ≠ 0`, and encoder/decoder weights `W, W_hat` (`m = n = l = 1`)
with `b₀ ∉ {0, 1, 2}` such that `paperNoisyApproxLoss` disagrees with BOTH the genuine
second-order Taylor polynomial `noisyUserLossTaylor2` and the `b₀ ^ 2`-scaled paper approximation
`bSqNoisyApproxLoss`. -/
theorem erratum_thm1_quadratic_b_sq :
    ∃ (D : Fin 1 → Fin 1 → ℝ) (W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ) (noise : Fin 1 → ℝ),
      IsNormalizedDataset D ∧ noise ≠ 0 ∧
      let b0 := noisyTotalScale (W 0) (daHidden W D 0) noise
      b0 ≠ 0 ∧ b0 ≠ 1 ∧ b0 ≠ 2 ∧
      paperNoisyApproxLoss W W_hat D noise 0 ≠ noisyUserLossTaylor2 W W_hat D noise 0 0 ∧
      paperNoisyApproxLoss W W_hat D noise 0 ≠ bSqNoisyApproxLoss W W_hat D noise 0 := by
  let D : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let W_hat : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let noise : Fin 1 → ℝ := fun _ ↦ 1
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hnoise : noise ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [noise] at hval
  have hhid : daHidden W D 0 0 = 1 / 2 := by
    rw [daHidden_eq_sigmoid_sum]
    simp [W, D, Real.sigmoid_zero]
  have hb0_eq : noisyTotalScale (W 0) (daHidden W D 0) noise =
      2 * Real.exp 1 / (Real.exp 1 + 1) := by
    rw [noisyTotalScale_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      noisyHiddenScale_apply, hhid]
    have hmul : ((W 0)ᵀ *ᵥ noise) 0 = 1 := by simp [W, noise, Matrix.mulVec, dotProduct]
    rw [hmul]
    have hden : 1 + (Real.exp 1 - 1) * (1 / 2) ≠ 0 := by nlinarith [Real.exp_pos 1]
    have hden' : Real.exp 1 + 1 ≠ 0 := by positivity
    rw [div_eq_div_iff hden hden']
    ring
  have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hden_pos : 0 < Real.exp 1 + 1 := by positivity
  have hb0_gt1 : 1 < noisyTotalScale (W 0) (daHidden W D 0) noise := by
    rw [hb0_eq, one_lt_div hden_pos]
    linarith
  have hb0_lt2 : noisyTotalScale (W 0) (daHidden W D 0) noise < 2 := by
    rw [hb0_eq, div_lt_iff₀ hden_pos]
    linarith
  have hb0_ne0 : noisyTotalScale (W 0) (daHidden W D 0) noise ≠ 0 := by linarith
  have hb0_ne1 : noisyTotalScale (W 0) (daHidden W D 0) noise ≠ 1 := by linarith
  have hb0_ne2 : noisyTotalScale (W 0) (daHidden W D 0) noise ≠ 2 := by linarith
  have hshift0 : noisyShift (W 0) (decoderSubCol W_hat 0 0) (daHidden W D 0) noise = 0 := by
    rw [noisyShift_def, noisyTotalScale_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_self, zero_mul]
  have hlogit0 : daLogit W W_hat D 0 0 = 1 := by
    rw [daLogit_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, decoderSubCol_apply,
      hhid]
    have hw : W_hat (finProdFinEquiv (0, 0)) 0 = 2 := by simp [W_hat]
    rw [hw]
    norm_num
  refine ⟨D, W, W_hat, noise, hD, hnoise, hb0_ne0, hb0_ne1, hb0_ne2, ?_, ?_⟩
  · rw [paperNoisyApproxLoss_def, noisyUserLossTaylor2_eq_zero]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      one_mul, noisyAlpha1_def, noisyAlpha2_apply, paperNoisyAlpha3_apply, hshift0, zero_div,
      sub_zero, hlogit0, one_pow, mul_one, D, spofAlpha3_apply]
    intro hEq
    nlinarith
  · rw [paperNoisyApproxLoss_def, bSqNoisyApproxLoss_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      one_mul, noisyAlpha1_def, noisyAlpha2_apply, paperNoisyAlpha3_apply, hshift0, zero_div,
      sub_zero, hlogit0, one_pow, mul_one, D, spofAlpha3_apply]
    intro hEq
    nlinarith

end NoisyTheorem1

/-! ### 3. Appendix C.II: Fixed-scale DP vs. data-dependent scale and `b ^ 2` errata -/

section AppendixCII

/-- Constant-scale noisy SPOF query `b * (spofAlpha2 (D j i) + spofAlpha3 (D j i))`
(`main.tex:708-714`). -/
noncomputable def fixedScaleSpofQuery {m n : ℕ} (b : ℝ) (j : Fin m)
    (D : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  b * (spofAlpha2 (D j i) + spofAlpha3 (D j i))

/-- Unfolding formula for `fixedScaleSpofQuery`. -/
lemma fixedScaleSpofQuery_def {m n : ℕ} (b : ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) :
    fixedScaleSpofQuery b j D = fun i ↦ b * (spofAlpha2 (D j i) + spofAlpha3 (D j i)) := by rfl

/-- Evaluation lemma for `fixedScaleSpofQuery`. -/
@[simp] lemma fixedScaleSpofQuery_apply {m n : ℕ} (b : ℝ) (j : Fin m)
    (D : Fin m → Fin n → ℝ) (i : Fin n) :
    fixedScaleSpofQuery b j D i = b * (spofAlpha2 (D j i) + spofAlpha3 (D j i)) := by rfl

/-- Pairwise $\ell_1$-difference bound for `fixedScaleSpofQuery` over normalized datasets. -/
lemma fixedScaleSpofQuery_l1_diff_le {m n : ℕ} {b : ℝ} (hb : 0 ≤ b) (j : Fin m)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D') :
    ∑ i : Fin n, |fixedScaleSpofQuery b j D i - fixedScaleSpofQuery b j D' i| ≤
      b * spofSensitivityBound n := by
  have hsum : ∑ i : Fin n, |fixedScaleSpofQuery b j D i - fixedScaleSpofQuery b j D' i| =
      b * ∑ i : Fin n, |spofQuery j D i - spofQuery j D' i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fixedScaleSpofQuery_apply, fixedScaleSpofQuery_apply, spofQuery_apply, spofQuery_apply,
      ← mul_sub, abs_mul, abs_of_nonneg hb]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (spofQuery_l1_diff_le j hD hD').2 hb

/-- Positive Appendix C.II theorem (`main.tex:707-716`): when `b > 0` is a fixed
data-independent scalar, perturbing `fixedScaleSpofQuery b j` with Laplace noise of scale
`b * spofSensitivityBound n / ε` satisfies both `HasPDFRatioDP` and measure-theoretic
`IsDifferentiallyPrivate`. -/
theorem appCII_fixed_b_dp {m n : ℕ} (hn : 0 < n) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (j : Fin m) :
    HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (fixedScaleSpofQuery (n := n) b j D)
        (b * spofSensitivityBound n / ε) q) ε ∧
    IsDifferentiallyPrivate
      (laplaceVecMechanism (fixedScaleSpofQuery (n := n) b j)
        (b * spofSensitivityBound n / ε)) ε 0 := by
  have hΔ : 0 < b * spofSensitivityBound n := mul_pos hb (spofSensitivityBound_pos hn)
  exact ⟨hasPDFRatioDP_laplaceVecPDF hΔ hε fun _ _ hD hD' _ ↦
      fixedScaleSpofQuery_l1_diff_le hb.le j hD hD',
    isDifferentiallyPrivate_laplaceVecMechanism hΔ hε fun _ _ hD hD' _ ↦
      fixedScaleSpofQuery_l1_diff_le hb.le j hD hD'⟩

/-- Data-dependent noisy scaling factor $b_j(\mathcal{D})$ (`main.tex:778, 799`). -/
noncomputable def dataDepScale {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) : ℝ :=
  noisyTotalScale (W j) (daHidden W D j) noise

/-- Unfolding formula for `dataDepScale`. -/
lemma dataDepScale_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) :
    dataDepScale W noise j D = noisyTotalScale (W j) (daHidden W D j) noise := by rfl

/-- Positivity of `dataDepScale` when `l ≥ 1`. -/
lemma dataDepScale_pos {m n l : ℕ} [NeZero l] (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) :
    0 < dataDepScale W noise j D := by
  rw [dataDepScale_def]
  exact noisyTotalScale_pos (W j)
    (fun r ↦ ⟨(daHidden_pos W D j r).le, (daHidden_lt_one W D j r).le⟩) noise

/-- Data-dependent noisy SPOF query $b_j(\mathcal{D}) (\alpha_{j,i,2} + \alpha_{j,i,3})$. -/
noncomputable def dataDepSpofQuery {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  dataDepScale W noise j D * (spofAlpha2 (D j i) + spofAlpha3 (D j i))

/-- Unfolding formula for `dataDepSpofQuery`. -/
lemma dataDepSpofQuery_def {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) :
    dataDepSpofQuery W noise j D =
      fun i ↦ dataDepScale W noise j D * (spofAlpha2 (D j i) + spofAlpha3 (D j i)) := by rfl

/-- Evaluation lemma for `dataDepSpofQuery`. -/
@[simp] lemma dataDepSpofQuery_apply {m n l : ℕ} (W : Fin m → Matrix (Fin n) (Fin l) ℝ)
    (noise : Fin n → ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) (i : Fin n) :
    dataDepSpofQuery W noise j D i =
      dataDepScale W noise j D * (spofAlpha2 (D j i) + spofAlpha3 (D j i)) := by rfl

private lemma laplaceVecPDF_const_vec_div_eq {n : ℕ} (μ₁ μ₂ : Fin n → ℝ) {d₁ d₂ R : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hR₁ : ∀ i : Fin n, μ₁ i ≤ R)
    (hR₂ : ∀ i : Fin n, μ₂ i ≤ R) :
    laplaceVecPDF μ₁ d₁ (fun _ ↦ R) / laplaceVecPDF μ₂ d₂ (fun _ ↦ R) =
      (d₂ / d₁) ^ n *
        Real.exp ((n : ℝ) * (1 / d₂ - 1 / d₁) * R + ∑ i : Fin n, (μ₁ i / d₁ - μ₂ i / d₂)) := by
  simp only [laplaceVecPDF_apply]
  rw [← Finset.prod_div_distrib]
  have hprod : (∏ i : Fin n,
      TauCeti.Probability.laplacePDFReal (μ₁ i) d₁ R /
        TauCeti.Probability.laplacePDFReal (μ₂ i) d₂ R) =
      ∏ i : Fin n, ((d₂ / d₁) *
        Real.exp ((1 / d₂ - 1 / d₁) * R + (μ₁ i / d₁ - μ₂ i / d₂))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.Probability.laplacePDFReal_of_pos hd₁,
      TauCeti.Probability.laplacePDFReal_of_pos hd₂,
      abs_of_nonneg (sub_nonneg.mpr (hR₁ i)), abs_of_nonneg (sub_nonneg.mpr (hR₂ i))]
    have hexp_eq : Real.exp ((1 / d₂ - 1 / d₁) * R + (μ₁ i / d₁ - μ₂ i / d₂)) =
        Real.exp (-(R - μ₁ i) / d₁) / Real.exp (-(R - μ₂ i) / d₂) := by
      rw [← Real.exp_sub]
      congr 1
      field_simp [hd₁.ne', hd₂.ne']
      ring
    rw [hexp_eq]
    field_simp [hd₁.ne', hd₂.ne', Real.exp_ne_zero]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring_nf

private lemma unbounded_laplaceVecPDF_ratio_of_scale_lt {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Fin n → ℝ)
    {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hlt : d₂ < d₁) (M : ℝ) :
    ∃ q : Fin n → ℝ, M < laplaceVecPDF μ₁ d₁ q / laplaceVecPDF μ₂ d₂ q := by
  have hd₁ : 0 < d₁ := lt_trans hd₂ hlt
  let α : ℝ := (n : ℝ) * (1 / d₂ - 1 / d₁)
  have hα : 0 < α := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : 0 < 1 / d₂ - 1 / d₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hd₂ hlt)
    exact mul_pos hn' hdiff
  let C : ℝ := ∑ i : Fin n, (μ₁ i / d₁ - μ₂ i / d₂)
  let B : ℝ := ∑ i : Fin n, (|μ₁ i| + |μ₂ i|)
  let T : ℝ := Real.log (max 1 M * (d₁ / d₂) ^ n)
  let R : ℝ := max B ((T - C + 1) / α)
  have hR₁ : ∀ i : Fin n, μ₁ i ≤ R := by
    intro i
    have hle : μ₁ i ≤ |μ₁ i| + |μ₂ i| :=
      le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
    have hsum : |μ₁ i| + |μ₂ i| ≤ B :=
      Finset.single_le_sum (f := fun k ↦ |μ₁ k| + |μ₂ k|)
        (fun k _ ↦ by positivity) (Finset.mem_univ i)
    exact (hle.trans hsum).trans (le_max_left _ _)
  have hR₂ : ∀ i : Fin n, μ₂ i ≤ R := by
    intro i
    have hle : μ₂ i ≤ |μ₁ i| + |μ₂ i| :=
      le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
    have hsum : |μ₁ i| + |μ₂ i| ≤ B :=
      Finset.single_le_sum (f := fun k ↦ |μ₁ k| + |μ₂ k|)
        (fun k _ ↦ by positivity) (Finset.mem_univ i)
    exact (hle.trans hsum).trans (le_max_left _ _)
  refine ⟨fun _ ↦ R, ?_⟩
  rw [laplaceVecPDF_const_vec_div_eq μ₁ μ₂ hd₁ hd₂ hR₁ hR₂]
  have hT_lt : T < α * R + C := by
    have hle : (T - C + 1) / α ≤ R := le_max_right _ _
    have hmul : T - C + 1 ≤ α * R := by
      have h := (div_le_iff₀ hα).mp hle
      rwa [mul_comm] at h
    linarith
  have hmax_pos : 0 < max 1 M * (d₁ / d₂) ^ n := by positivity
  have hexp_lt : max 1 M * (d₁ / d₂) ^ n < Real.exp (α * R + C) := by
    rw [← Real.exp_log hmax_pos]
    exact Real.exp_lt_exp.mpr hT_lt
  have hpow_pos : 0 < (d₂ / d₁) ^ n := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left hexp_lt hpow_pos
  have hcancel : (d₂ / d₁) ^ n * (max 1 M * (d₁ / d₂) ^ n) = max 1 M := by
    have h1 : (d₂ / d₁) ^ n * (d₁ / d₂) ^ n = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hd₁.ne', div_self hd₂.ne', one_pow]
    calc
      (d₂ / d₁) ^ n * (max 1 M * (d₁ / d₂) ^ n)
          = max 1 M * ((d₂ / d₁) ^ n * (d₁ / d₂) ^ n) := by ring
      _ = max 1 M := by rw [h1, mul_one]
  rw [hcancel] at hmul_lt
  exact lt_of_le_of_lt (le_max_right 1 M) hmul_lt

private lemma measure_ratio_gt_exp_of_scale_lt {n : ℕ} (hn : 0 < n) (μ₁ μ₂ : Fin n → ℝ)
    {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (hlt : d₂ < d₁) (ε : ℝ) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      Real.exp ε * (laplacePiMeasure μ₂ d₂).real E < (laplacePiMeasure μ₁ d₁).real E := by
  have hd₁ : 0 < d₁ := lt_trans hd₂ hlt
  let α : ℝ := (n : ℝ) * (1 / d₂ - 1 / d₁)
  have hα : 0 < α := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : 0 < 1 / d₂ - 1 / d₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hd₂ hlt)
    exact mul_pos hn' hdiff
  let C : ℝ := ∑ i : Fin n, (μ₁ i / d₁ - μ₂ i / d₂)
  let B : ℝ := ∑ i : Fin n, (|μ₁ i| + |μ₂ i|)
  let R : ℝ := max B ((|ε| - C + 1) / α)
  have hR₁ : ∀ i : Fin n, μ₁ i ≤ R := by
    intro i
    have hle : μ₁ i ≤ |μ₁ i| + |μ₂ i| :=
      le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
    have hsum : |μ₁ i| + |μ₂ i| ≤ B :=
      Finset.single_le_sum (f := fun k ↦ |μ₁ k| + |μ₂ k|)
        (fun k _ ↦ by positivity) (Finset.mem_univ i)
    exact (hle.trans hsum).trans (le_max_left _ _)
  have hR₂ : ∀ i : Fin n, μ₂ i ≤ R := by
    intro i
    have hle : μ₂ i ≤ |μ₁ i| + |μ₂ i| :=
      le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
    have hsum : |μ₁ i| + |μ₂ i| ≤ B :=
      Finset.single_le_sum (f := fun k ↦ |μ₁ k| + |μ₂ k|)
        (fun k _ ↦ by positivity) (Finset.mem_univ i)
    exact (hle.trans hsum).trans (le_max_left _ _)
  let E : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi R
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hpi : ∀ (μ : Fin n → ℝ) {d : ℝ}, 0 < d → (∀ i, μ i ≤ R) →
      (laplacePiMeasure μ d).real E =
        (1 / 2 : ℝ) ^ n * Real.exp (∑ i : Fin n, -(R - μ i) / d) := by
    intro μ d hd hR
    rw [measureReal_def, InformationTheory.laplacePiMeasure_pi, ENNReal.toReal_prod]
    have hcoord : ∀ i : Fin n,
        ((TauCeti.Probability.laplaceMeasure (μ i) d) (Set.Ioi R)).toReal =
          (1 / 2 : ℝ) * Real.exp (-(R - μ i) / d) := by
      intro i
      rw [← measureReal_def, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hd (hR i)]
      ring
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum]
  refine ⟨E, hEm, ?_⟩
  rw [hpi μ₁ hd₁ hR₁, hpi μ₂ hd₂ hR₂]
  have hmul_rhs :
      Real.exp ε * ((1 / 2 : ℝ) ^ n * Real.exp (∑ i : Fin n, -(R - μ₂ i) / d₂)) =
        (1 / 2 : ℝ) ^ n * Real.exp (ε + ∑ i : Fin n, -(R - μ₂ i) / d₂) := by
    rw [← mul_assoc, mul_comm (Real.exp ε) _, mul_assoc, ← Real.exp_add]
  rw [hmul_rhs]
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hhalf
  have hdiff_eq : (∑ i : Fin n, -(R - μ₁ i) / d₁) - (ε + ∑ i : Fin n, -(R - μ₂ i) / d₂) =
      α * R + C - ε := by
    have hsub : (∑ i : Fin n, -(R - μ₁ i) / d₁) - (ε + ∑ i : Fin n, -(R - μ₂ i) / d₂) =
        (∑ i : Fin n, (-(R - μ₁ i) / d₁ - -(R - μ₂ i) / d₂)) - ε := by
      rw [Finset.sum_sub_distrib]
      ring
    have hsum_eq : ∑ i : Fin n, (-(R - μ₁ i) / d₁ - -(R - μ₂ i) / d₂) =
        ∑ i : Fin n, ((1 / d₂ - 1 / d₁) * R + (μ₁ i / d₁ - μ₂ i / d₂)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hd₁.ne', hd₂.ne']
      ring
    rw [hsub, hsum_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [α, C]
    ring
  have hle_R : (|ε| - C + 1) / α ≤ R := le_max_right _ _
  have hαR : |ε| - C + 1 ≤ α * R := by
    have h := (div_le_iff₀ hα).mp hle_R
    rwa [mul_comm] at h
  have hε_le : ε ≤ |ε| := le_abs_self ε
  linarith

/-- General Appendix C.II DP refutation (`main.tex:707-716`): whenever the data-dependent scale
`dataDepScale W noise j` differs on neighboring normalized datasets `D, D'`, both `HasPDFRatioDP`
and measure-theoretic `IsDifferentiallyPrivate` fail for every `ε > 0`, and the Laplace PDF ratio
is unbounded. -/
theorem appCII_data_dependent_b_fails_dp_of_scale_ne {m n l : ℕ} (hn : 0 < n) [NeZero l]
    (W : Fin m → Matrix (Fin n) (Fin l) ℝ) (noise : Fin n → ℝ) (j : Fin m)
    {D D' : Fin m → Fin n → ℝ} (hD : IsNormalizedDataset D) (hD' : IsNormalizedDataset D')
    (hAdj : HammingDistOne D D')
    (hne : dataDepScale W noise j D ≠ dataDepScale W noise j D') {ε : ℝ} (hε : 0 < ε) :
    (¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
        laplaceVecPDF (dataDepSpofQuery W noise j D)
          (dataDepScale W noise j D * spofSensitivityBound n / ε) q /
        laplaceVecPDF (dataDepSpofQuery W noise j D')
          (dataDepScale W noise j D' * spofSensitivityBound n / ε) q) ∨
      ¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
        laplaceVecPDF (dataDepSpofQuery W noise j D')
          (dataDepScale W noise j D' * spofSensitivityBound n / ε) q /
        laplaceVecPDF (dataDepSpofQuery W noise j D)
          (dataDepScale W noise j D * spofSensitivityBound n / ε) q)) ∧
    ¬ HasPDFRatioDP (fun X q ↦ laplaceVecPDF (dataDepSpofQuery W noise j X)
      (dataDepScale W noise j X * spofSensitivityBound n / ε) q) ε ∧
    ¬ IsDifferentiallyPrivate (fun X : Fin m → NormalizedUserVec n ↦
      laplacePiMeasure (dataDepSpofQuery W noise j (normalizedToRealDataset X))
        (dataDepScale W noise j (normalizedToRealDataset X) *
          spofSensitivityBound n / ε)) ε 0 := by
  let d : (Fin m → Fin n → ℝ) → ℝ :=
    fun X ↦ dataDepScale W noise j X * spofSensitivityBound n / ε
  have hd_pos : ∀ X, 0 < d X := fun X ↦
    div_pos (mul_pos (dataDepScale_pos W noise j X) (spofSensitivityBound_pos hn)) hε
  have hnotPDF : ∀ X Y, IsNormalizedDataset X → IsNormalizedDataset Y → HammingDistOne X Y →
      d Y < d X →
      (¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
        laplaceVecPDF (dataDepSpofQuery W noise j X) (d X) q /
          laplaceVecPDF (dataDepSpofQuery W noise j Y) (d Y) q)) ∧
      ¬ HasPDFRatioDP (fun Z q ↦ laplaceVecPDF (dataDepSpofQuery W noise j Z) (d Z) q) ε ∧
      ¬ IsDifferentiallyPrivate (fun Z : Fin m → NormalizedUserVec n ↦
        laplacePiMeasure (dataDepSpofQuery W noise j (normalizedToRealDataset Z))
          (d (normalizedToRealDataset Z))) ε 0 := by
    intro X Y hX hY hXY hlt
    have hunb : ¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
        laplaceVecPDF (dataDepSpofQuery W noise j X) (d X) q /
          laplaceVecPDF (dataDepSpofQuery W noise j Y) (d Y) q) := by
      rintro ⟨M, hM⟩
      obtain ⟨q, hq⟩ := unbounded_laplaceVecPDF_ratio_of_scale_lt hn
        (dataDepSpofQuery W noise j X) (dataDepSpofQuery W noise j Y) (hd_pos Y) hlt M
      have hle : laplaceVecPDF (dataDepSpofQuery W noise j X) (d X) q /
          laplaceVecPDF (dataDepSpofQuery W noise j Y) (d Y) q ≤ M := hM ⟨q, rfl⟩
      linarith
    have hnoPDF : ¬ HasPDFRatioDP (fun Z q ↦ laplaceVecPDF (dataDepSpofQuery W noise j Z) (d Z) q)
        ε := by
      intro hDP
      obtain ⟨q, hq⟩ := unbounded_laplaceVecPDF_ratio_of_scale_lt hn
        (dataDepSpofQuery W noise j X) (dataDepSpofQuery W noise j Y) (hd_pos Y) hlt (Real.exp ε)
      have hpos := laplaceVecPDF_pos (dataDepSpofQuery W noise j Y) (hd_pos Y) q
      have hle := hDP.div_le_exp hX hY hXY q hpos
      linarith
    have hnoDP : ¬ IsDifferentiallyPrivate (fun Z : Fin m → NormalizedUserVec n ↦
        laplacePiMeasure (dataDepSpofQuery W noise j (normalizedToRealDataset Z))
          (d (normalizedToRealDataset Z))) ε 0 := by
      intro hDP
      let ZX : Fin m → NormalizedUserVec n := fun r ↦ ⟨X r, (isNormalizedDataset_iff X).mp hX r⟩
      let ZY : Fin m → NormalizedUserVec n := fun r ↦ ⟨Y r, (isNormalizedDataset_iff Y).mp hY r⟩
      have hAdjZ : AdjacentDatasets ZX ZY := by
        rw [InformationTheory.hammingDistOne_iff] at hXY
        rw [InformationTheory.adjacentDatasets_iff]
        rcases hXY with ⟨j₀, hj₀ne, hj₀eq⟩
        refine ⟨j₀, fun r hr ↦ Subtype.ext (hj₀eq r hr)⟩
      obtain ⟨E, hEm, hgt⟩ := measure_ratio_gt_exp_of_scale_lt hn
        (dataDepSpofQuery W noise j X) (dataDepSpofQuery W noise j Y) (hd_pos Y) hlt ε
      have hInd := ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP ZX ZY hAdjZ)
        |>.approxIndistinguishableReal hEm
      have hX_norm : normalizedToRealDataset ZX = X := by ext r i; simp [ZX]
      have hY_norm : normalizedToRealDataset ZY = Y := by ext r i; simp [ZY]
      have hle := hInd.1
      rw [hX_norm, hY_norm, add_zero] at hle
      linarith
    exact ⟨hunb, hnoPDF, hnoDP⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdlt : d D < d D' :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (spofSensitivityBound_pos hn)) hε
    obtain ⟨hunb, hnoPDF, hnoDP⟩ := hnotPDF D' D hD' hD hAdj.symm hdlt
    exact ⟨Or.inr hunb, hnoPDF, hnoDP⟩
  · have hdlt : d D' < d D :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hgt (spofSensitivityBound_pos hn)) hε
    obtain ⟨hunb, hnoPDF, hnoDP⟩ := hnotPDF D D' hD hD' hAdj hdlt
    exact ⟨Or.inl hunb, hnoPDF, hnoDP⟩

/-- Explicit Appendix C.II erratum witness (`main.tex:707-716`): for any dimensions `n ≥ 1`,
`l ≥ 1`, and user `j`, there exist neighboring normalized datasets `D, D'`, encoder weights `W`,
and nonzero noise `noise ≠ 0` such that `dataDepScale W noise j D' < dataDepScale W noise j D`,
making the Laplace PDF ratio unbounded (`sup_q p_D(q) / p_{D'}(q) = +∞`) and violating both
`HasPDFRatioDP` and `IsDifferentiallyPrivate` for every `ε > 0`. -/
theorem erratum_appCII_data_dependent_b_fails_dp {m n l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (j : Fin m) :
    ∃ (D D' : Fin m → Fin n → ℝ) (W : Fin m → Matrix (Fin n) (Fin l) ℝ) (noise : Fin n → ℝ),
      noise ≠ 0 ∧ IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      dataDepScale W noise j D' < dataDepScale W noise j D ∧
      ∀ {ε : ℝ}, 0 < ε →
        (∀ M : ℝ, ∃ q : Fin n → ℝ,
          M < laplaceVecPDF (dataDepSpofQuery W noise j D)
                (dataDepScale W noise j D * spofSensitivityBound n / ε) q /
              laplaceVecPDF (dataDepSpofQuery W noise j D')
                (dataDepScale W noise j D' * spofSensitivityBound n / ε) q) ∧
        ¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
          laplaceVecPDF (dataDepSpofQuery W noise j D)
            (dataDepScale W noise j D * spofSensitivityBound n / ε) q /
          laplaceVecPDF (dataDepSpofQuery W noise j D')
            (dataDepScale W noise j D' * spofSensitivityBound n / ε) q) ∧
        ¬ HasPDFRatioDP (fun X q ↦ laplaceVecPDF (dataDepSpofQuery W noise j X)
          (dataDepScale W noise j X * spofSensitivityBound n / ε) q) ε ∧
        ¬ IsDifferentiallyPrivate (fun X : Fin m → NormalizedUserVec n ↦
          laplacePiMeasure (dataDepSpofQuery W noise j (normalizedToRealDataset X))
            (dataDepScale W noise j (normalizedToRealDataset X) *
              spofSensitivityBound n / ε)) ε 0 := by
  have : NeZero l := ⟨Nat.pos_iff_ne_zero.mp hl⟩
  let D : Fin m → Fin n → ℝ := fun _ _ ↦ 0
  let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 1)
  let W : Fin m → Matrix (Fin n) (Fin l) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let noise : Fin n → ℝ := fun _ ↦ 1
  have hnoise : noise ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hn⟩
    simp [noise] at hval
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hD' : IsNormalizedDataset D' := by
    rw [isNormalizedDataset_iff]
    intro r i
    by_cases hr : r = j
    · subst hr; simp [D']
    · simp [D', hr, D]
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨j, ?_, fun r hr ↦ by simp [D', hr]⟩
    intro hEq
    have h0 := congrFun hEq ⟨0, hn⟩
    simp [D, D'] at h0
  have hlt : dataDepScale W noise j D' < dataDepScale W noise j D := by
    rw [dataDepScale_def, dataDepScale_def, noisyTotalScale_def, noisyTotalScale_def]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ ?_
    have hd_val : ((W j)ᵀ *ᵥ noise) r = (n : ℝ) := by
      simp [W, noise, Matrix.mulVec, dotProduct]
    have hx_D : ((W j)ᵀ *ᵥ D j) r = 0 := by
      simp [W, D, Matrix.mulVec, dotProduct]
    have hx_D' : ((W j)ᵀ *ᵥ D' j) r = (n : ℝ) := by
      simp [W, D', Matrix.mulVec, dotProduct]
    have hhid_lt : daHidden W D j r < daHidden W D' j r := by
      rw [daHidden_def, daHidden_def, hx_D, hx_D']
      exact Real.sigmoid_strictMono (Nat.cast_pos.mpr hn)
    have hexp_gt : 1 < Real.exp (n : ℝ) := Real.one_lt_exp_iff.mpr (Nat.cast_pos.mpr hn)
    have hden_D : 0 < 1 + (Real.exp (n : ℝ) - 1) * daHidden W D j r := by
      have h0 : 0 ≤ daHidden W D j r := (daHidden_pos W D j r).le
      have h1 : 0 < Real.exp (n : ℝ) - 1 := sub_pos.mpr hexp_gt
      linarith [mul_nonneg h1.le h0]
    have hden_lt : 1 + (Real.exp (n : ℝ) - 1) * daHidden W D j r <
        1 + (Real.exp (n : ℝ) - 1) * daHidden W D' j r := by
      have h1 : 0 < Real.exp (n : ℝ) - 1 := sub_pos.mpr hexp_gt
      linarith [mul_lt_mul_of_pos_left hhid_lt h1]
    rw [hd_val, noisyHiddenScale_apply, noisyHiddenScale_apply]
    exact div_lt_div_of_pos_left (Real.exp_pos (n : ℝ)) hden_D hden_lt
  refine ⟨D, D', W, noise, hnoise, hD, hD', hAdj, hlt, fun {ε} hε ↦ ?_⟩
  have hmain := appCII_data_dependent_b_fails_dp_of_scale_ne hn W noise j hD hD' hAdj hlt.ne' hε
  have hdlt : dataDepScale W noise j D' * spofSensitivityBound n / ε <
      dataDepScale W noise j D * spofSensitivityBound n / ε :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (spofSensitivityBound_pos hn)) hε
  have hd_pos' : 0 < dataDepScale W noise j D' * spofSensitivityBound n / ε :=
    div_pos (mul_pos (dataDepScale_pos W noise j D') (spofSensitivityBound_pos hn)) hε
  have hunb_fn : ∀ M : ℝ, ∃ q : Fin n → ℝ,
      M < laplaceVecPDF (dataDepSpofQuery W noise j D)
            (dataDepScale W noise j D * spofSensitivityBound n / ε) q /
          laplaceVecPDF (dataDepSpofQuery W noise j D')
            (dataDepScale W noise j D' * spofSensitivityBound n / ε) q := fun M ↦
    unbounded_laplaceVecPDF_ratio_of_scale_lt hn (dataDepSpofQuery W noise j D)
      (dataDepSpofQuery W noise j D') hd_pos' hdlt M
  have hunb_bdd : ¬ BddAbove (Set.range fun q : Fin n → ℝ ↦
      laplaceVecPDF (dataDepSpofQuery W noise j D)
        (dataDepScale W noise j D * spofSensitivityBound n / ε) q /
      laplaceVecPDF (dataDepSpofQuery W noise j D')
        (dataDepScale W noise j D' * spofSensitivityBound n / ε) q) := by
    rintro ⟨M, hM⟩
    obtain ⟨q, hq⟩ := hunb_fn M
    have hle := hM ⟨q, rfl⟩
    linarith
  exact ⟨hunb_fn, hunb_bdd, hmain.2.1, hmain.2.2⟩

/-- `b ^ 2`-scaled quadratic SPOF query
`b * spofAlpha2 (D j i) + b ^ 2 * spofAlpha3 (D j i)` arising from `main.tex:846`. -/
noncomputable def fixedScaleBSqSpofQuery {m n : ℕ} (b : ℝ) (j : Fin m)
    (D : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  b * spofAlpha2 (D j i) + b ^ 2 * spofAlpha3 (D j i)

/-- Unfolding formula for `fixedScaleBSqSpofQuery`. -/
lemma fixedScaleBSqSpofQuery_def {m n : ℕ} (b : ℝ) (j : Fin m) (D : Fin m → Fin n → ℝ) :
    fixedScaleBSqSpofQuery b j D =
      fun i ↦ b * spofAlpha2 (D j i) + b ^ 2 * spofAlpha3 (D j i) := by rfl

/-- Evaluation lemma for `fixedScaleBSqSpofQuery`. -/
@[simp] lemma fixedScaleBSqSpofQuery_apply {m n : ℕ} (b : ℝ) (j : Fin m)
    (D : Fin m → Fin n → ℝ) (i : Fin n) :
    fixedScaleBSqSpofQuery b j D i = b * spofAlpha2 (D j i) + b ^ 2 * spofAlpha3 (D j i) := by
  rfl

/-- Appendix C.II `b ^ 2` sensitivity erratum (`main.tex:707-716, 846`): for any constant
`b > 5`, `n ≥ 1`, `ε > 0`, and user `j`, the `b ^ 2`-scaled quadratic query
`fixedScaleBSqSpofQuery b j` has $\ell_1$-sensitivity strictly exceeding
`b * spofSensitivityBound n` (`3 * b * n / 2`), so Laplace noise of scale
`b * spofSensitivityBound n / ε` violates both `HasPDFRatioDP` and `IsDifferentiallyPrivate`. -/
theorem erratum_appCII_b_sq_exceeds_scale {m n : ℕ} (hn : 0 < n) {b ε : ℝ} (hb : 5 < b)
    (hε : 0 < ε) (j : Fin m) :
    b * spofSensitivityBound n < l1Sensitivity (fixedScaleBSqSpofQuery (n := n) b j) ∧
    (∃ D D' : Fin m → Fin n → ℝ,
      IsNormalizedDataset D ∧ IsNormalizedDataset D' ∧ HammingDistOne D D' ∧
      b * spofSensitivityBound n <
        ∑ i : Fin n, |fixedScaleBSqSpofQuery b j D i - fixedScaleBSqSpofQuery b j D' i| ∧
      ∃ q : Fin n → ℝ,
        Real.exp ε <
          laplaceVecPDF (fixedScaleBSqSpofQuery b j D) (b * spofSensitivityBound n / ε) q /
            laplaceVecPDF (fixedScaleBSqSpofQuery b j D')
              (b * spofSensitivityBound n / ε) q) ∧
    ¬ HasPDFRatioDP
      (fun D q ↦ laplaceVecPDF (fixedScaleBSqSpofQuery (n := n) b j D)
        (b * spofSensitivityBound n / ε) q) ε ∧
    ¬ IsDifferentiallyPrivate
      (laplaceVecMechanism (fixedScaleBSqSpofQuery (n := n) b j)
        (b * spofSensitivityBound n / ε)) ε 0 := by
  let D : Fin m → Fin n → ℝ := fun _ _ ↦ 0
  let D' : Fin m → Fin n → ℝ := Function.update D j (fun _ ↦ 1)
  have hD : IsNormalizedDataset D :=
    (isNormalizedDataset_iff D).mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hD' : IsNormalizedDataset D' := by
    rw [isNormalizedDataset_iff]
    intro r i
    by_cases hr : r = j
    · subst hr; simp [D']
    · simp [D', hr, D]
  have hAdj : HammingDistOne D D' := by
    rw [InformationTheory.hammingDistOne_iff]
    refine ⟨j, ?_, fun r hr ↦ by simp [D', hr]⟩
    intro hEq
    have h0 := congrFun hEq ⟨0, hn⟩
    simp [D, D'] at h0
  have hgap_pos : 0 < b * (b / 2 - 1) := by nlinarith
  have hvalD : ∀ i : Fin n, fixedScaleBSqSpofQuery b j D i = b / 2 - b ^ 2 / 4 := by
    intro i
    simp only [fixedScaleBSqSpofQuery_apply, D, spofAlpha2_apply, spofAlpha3_apply]
    ring
  have hvalD' : ∀ i : Fin n, fixedScaleBSqSpofQuery b j D' i = -b / 2 + b ^ 2 / 4 := by
    intro i
    simp only [fixedScaleBSqSpofQuery_apply, D', Function.update_self, spofAlpha2_apply,
      spofAlpha3_apply]
    ring
  have hsum_diff : ∑ i : Fin n,
      |fixedScaleBSqSpofQuery b j D i - fixedScaleBSqSpofQuery b j D' i| =
        (n : ℝ) * (b * (b / 2 - 1)) := by
    have hcoord : ∀ i : Fin n,
        |fixedScaleBSqSpofQuery b j D i - fixedScaleBSqSpofQuery b j D' i| = b * (b / 2 - 1) := by
      intro i
      rw [hvalD, hvalD']
      have heq : (b / 2 - b ^ 2 / 4) - (-b / 2 + b ^ 2 / 4) = -(b * (b / 2 - 1)) := by ring
      rw [heq, abs_neg, abs_of_pos hgap_pos]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlt_bound : b * spofSensitivityBound n <
      ∑ i : Fin n, |fixedScaleBSqSpofQuery b j D i - fixedScaleBSqSpofQuery b j D' i| := by
    rw [hsum_diff, spofSensitivityBound_apply]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h32 : 3 / 2 * b < b * (b / 2 - 1) := by nlinarith
    calc
      b * (3 * (n : ℝ) / 2) = (n : ℝ) * (3 / 2 * b) := by ring
      _ < (n : ℝ) * (b * (b / 2 - 1)) := mul_lt_mul_of_pos_left h32 hn_pos
  have hbdd : BddAbove {r : ℝ | ∃ X Y : Fin m → Fin n → ℝ,
      IsNormalizedDataset X ∧ IsNormalizedDataset Y ∧ HammingDistOne X Y ∧
      r = ∑ i : Fin n, |fixedScaleBSqSpofQuery b j X i - fixedScaleBSqSpofQuery b j Y i|} := by
    refine ⟨(n : ℝ) * |b - b ^ 2 / 2|, ?_⟩
    rintro r ⟨X, Y, hX, hY, _, rfl⟩
    have hX' := (isNormalizedDataset_iff X).mp hX
    have hY' := (isNormalizedDataset_iff Y).mp hY
    calc
      ∑ i : Fin n, |fixedScaleBSqSpofQuery b j X i - fixedScaleBSqSpofQuery b j Y i|
          ≤ ∑ _i : Fin n, |b - b ^ 2 / 2| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiff : fixedScaleBSqSpofQuery b j X i - fixedScaleBSqSpofQuery b j Y i =
            (b - b ^ 2 / 2) * (Y j i - X j i) := by
          simp only [fixedScaleBSqSpofQuery_apply, spofAlpha2_apply, spofAlpha3_apply]
          ring
        rw [hdiff, abs_mul]
        have habs : |Y j i - X j i| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [(hX' j i).2, (hY' j i).1],
            by linarith [(hX' j i).1, (hY' j i).2]⟩
        exact mul_le_of_le_one_right (abs_nonneg _) habs
      _ = (n : ℝ) * |b - b ^ 2 / 2| := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hl1_lt : b * spofSensitivityBound n <
      l1Sensitivity (fixedScaleBSqSpofQuery (n := n) b j) := by
    rw [l1Sensitivity_def]
    exact lt_csSup_of_lt hbdd ⟨D, D', hD, hD', hAdj, rfl⟩ hlt_bound
  let d : ℝ := b * spofSensitivityBound n / ε
  have hb_pos : 0 < b := by linarith
  have hd_pos : 0 < d := div_pos (mul_pos hb_pos (spofSensitivityBound_pos hn)) hε
  let q : Fin n → ℝ := fixedScaleBSqSpofQuery b j D
  have hq_ratio : Real.exp ε <
      laplaceVecPDF (fixedScaleBSqSpofQuery b j D) d q /
        laplaceVecPDF (fixedScaleBSqSpofQuery b j D') d q := by
    rw [laplaceVecPDF_div_eq_exp _ _ hd_pos q]
    simp only [q, sub_self, abs_zero, sub_zero]
    rw [← Finset.sum_div, hsum_diff, Real.exp_lt_exp]
    rw [lt_div_iff₀ hd_pos]
    calc
      ε * d = b * spofSensitivityBound n := by
        dsimp [d]
        field_simp [hε.ne']
      _ < (n : ℝ) * (b * (b / 2 - 1)) := by rwa [← hsum_diff]
  have hnoPDF : ¬ HasPDFRatioDP
      (fun X q' ↦ laplaceVecPDF (fixedScaleBSqSpofQuery (n := n) b j X) d q') ε := by
    intro hDP
    have hle := hDP.div_le_exp hD hD' hAdj q (laplaceVecPDF_pos _ hd_pos q)
    linarith
  have hnoDP : ¬ IsDifferentiallyPrivate
      (laplaceVecMechanism (fixedScaleBSqSpofQuery (n := n) b j) d) ε 0 := by
    intro hDP
    let ZD : Fin m → NormalizedUserVec n := fun r ↦ ⟨D r, (isNormalizedDataset_iff D).mp hD r⟩
    let ZD' : Fin m → NormalizedUserVec n := fun r ↦ ⟨D' r, (isNormalizedDataset_iff D').mp hD' r⟩
    have hAdjZ : AdjacentDatasets ZD ZD' := by
      rw [InformationTheory.adjacentDatasets_iff]
      refine ⟨j, fun r hr ↦ Subtype.ext ?_⟩
      simp [ZD, ZD', D', hr]
    let thr : ℝ := b / 2 - b ^ 2 / 4
    let E : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Iic thr
    have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
    have hInd := ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP ZD ZD' hAdjZ)
      |>.approxIndistinguishableReal hEm
    have hpi : ∀ μ : Fin n → ℝ,
        (laplacePiMeasure μ d).real E =
          ∏ i : Fin n, (TauCeti.Probability.laplaceMeasure (μ i) d).real (Set.Iic thr) := by
      intro μ
      rw [measureReal_def, InformationTheory.laplacePiMeasure_pi, ENNReal.toReal_prod]
      rfl
    have hD_val : (laplaceVecMechanism (fixedScaleBSqSpofQuery b j) d ZD).real E =
        (1 / 2 : ℝ) ^ n := by
      rw [laplaceVecMechanism_apply, hpi]
      have hnorm : normalizedToRealDataset ZD = D := by ext r i; simp [ZD]
      rw [hnorm]
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (fixedScaleBSqSpofQuery b j D i) d).real
            (Set.Iic thr) = 1 / 2 := by
        intro i
        rw [hvalD i, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hd_pos le_rfl]
        norm_num
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hD'_val : (laplaceVecMechanism (fixedScaleBSqSpofQuery b j) d ZD').real E =
        (1 / 2 : ℝ) ^ n * Real.exp (-((n : ℝ) * (b * (b / 2 - 1))) / d) := by
      rw [laplaceVecMechanism_apply, hpi]
      have hnorm : normalizedToRealDataset ZD' = D' := by ext r i; simp [ZD']
      rw [hnorm]
      have hterm : ∀ i : Fin n,
          (TauCeti.Probability.laplaceMeasure (fixedScaleBSqSpofQuery b j D' i) d).real
            (Set.Iic thr) = 1 / 2 * Real.exp (-(b * (b / 2 - 1)) / d) := by
        intro i
        rw [hvalD' i, TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hd_pos
          (by dsimp [thr]; linarith)]
        have hsub : thr - (-b / 2 + b ^ 2 / 4) = -(b * (b / 2 - 1)) := by
          dsimp [thr]; ring
        rw [hsub]
        ring
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← Real.exp_nat_mul]
      congr 2
      ring
    have hle := hInd.1
    rw [hD_val, hD'_val, add_zero] at hle
    have hpos_half : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hmul : (1 / 2 : ℝ) ^ n ≤
        (1 / 2 : ℝ) ^ n * Real.exp (ε - (n : ℝ) * (b * (b / 2 - 1)) / d) := by
      calc
        (1 / 2 : ℝ) ^ n
            ≤ Real.exp ε *
                ((1 / 2 : ℝ) ^ n * Real.exp (-((n : ℝ) * (b * (b / 2 - 1))) / d)) := hle
        _ = (1 / 2 : ℝ) ^ n *
              (Real.exp ε * Real.exp (-((n : ℝ) * (b * (b / 2 - 1))) / d)) := by ring
        _ = (1 / 2 : ℝ) ^ n *
              Real.exp (ε - (n : ℝ) * (b * (b / 2 - 1)) / d) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hexp_ge : 1 ≤ Real.exp (ε - (n : ℝ) * (b * (b / 2 - 1)) / d) :=
      (le_mul_iff_one_le_right hpos_half).mp hmul
    have hnonneg : 0 ≤ ε - (n : ℝ) * (b * (b / 2 - 1)) / d := by
      simpa [Real.log_exp] using Real.log_nonneg hexp_ge
    have hlt_exp : ε < (n : ℝ) * (b * (b / 2 - 1)) / d := by
      rw [lt_div_iff₀ hd_pos]
      calc
        ε * d = b * spofSensitivityBound n := by
          dsimp [d]
          field_simp [hε.ne']
        _ < (n : ℝ) * (b * (b / 2 - 1)) := by rwa [← hsum_diff]
    linarith
  exact ⟨hl1_lt, ⟨D, D', hD, hD', hAdj, hlt_bound, q, hq_ratio⟩, hnoPDF, hnoDP⟩

end AppendixCII

end Papers.arxiv_2508_15523
