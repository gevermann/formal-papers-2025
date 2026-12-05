module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter A. Perry, "The modified
   Novikov-Veslov Equation and the Inverse Scattering Transform", arXiv:2511.20579,
   https://arxiv.org/abs/2511.20579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20579.EvolutionEquation
public import Papers.arxiv_2511_20579.AsymptoticExpansions
import Mathlib.Analysis.Complex.Liouville


/-!
# Evaluation of the mNV Evolution Integrals and Equation of Motion

This file formalizes Section 4 (`\label{sec:DSII-mNV}`, Lemma 4.1 `\label{lemma:g.expand}` and
`\eqref{how.mNV.moves.1}`–`\eqref{mNV.u.eqn}`) and the main Theorem
(`\eqref{the.real.mNV}`–`\eqref{the.real.N-mNV}`) of Peter A. Perry,
*"The Modified Novikov-Veselov Equation and the Inverse Scattering Transform"*,
`arXiv:2511.20579v1`, together with a constructive Schwartz-space verification of the
`\eqref{nu.23}` index/conjugation erratum.
-/

namespace Papers.arxiv_2511_20579

open scoped ComplexConjugate ContDiff SchwartzMap
open Asymptotics Bornology Filter MeasureTheory Metric Topology

public section

end

/-! ### Lemma 4.1 (`\label{lemma:g.expand}`, `\eqref{kn.g.asy}`) -/

private lemma hasAsymptoticExpansion_isLittleO {g : ℂ → ℂ} {a₀ : ℂ} {c : ℕ → ℂ}
    (hg_asy : HasAsymptoticExpansion g a₀ c) (n : ℕ) :
    (fun k : ℂ ↦ g k - (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1))) =o[cobounded ℂ]
      (fun k : ℂ ↦ ‖k‖ ^ (-(n + 1 : ℤ))) := by
  have hsum : ∀ k : ℂ, (∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1)) =
      ∑ j ∈ Finset.range (n + 1), c j / k ^ (j + 1) :=
    fun k ↦ Fin.sum_univ_eq_sum_range (fun j ↦ c j / k ^ (j + 1)) (n + 1)
  have hrew : (fun k : ℂ ↦ g k - (a₀ + ∑ j : Fin (n + 1), c j / k ^ ((j : ℕ) + 1))) =
      fun k : ℂ ↦ g k - a₀ - ∑ j ∈ Finset.range (n + 1), c j / k ^ (j + 1) := by
    funext k; rw [hsum]; ring
  rw [hrew]
  have hlo : (fun k : ℂ ↦ (k ^ (n + 1 + 1))⁻¹) =o[cobounded ℂ]
      (fun k : ℂ ↦ ‖k‖ ^ (-(n + 1 : ℤ))) := by
    rw [isLittleO_iff]
    intro cpos hcpos
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 1 cpos⁻¹)] with k hk
    have hk1 : (1 : ℝ) < ‖k‖ := (le_max_left _ _).trans_lt hk
    have hkc : cpos⁻¹ < ‖k‖ := (le_max_right _ _).trans_lt hk
    have hkpos : 0 < ‖k‖ := zero_lt_one.trans hk1
    have hnn : 0 ≤ ‖k‖ ^ (-(n + 1 : ℤ)) := zpow_nonneg hkpos.le _
    rw [norm_inv, norm_pow, Real.norm_of_nonneg hnn]
    have hpow : ‖k‖ ^ (n + 1 + 1) = ‖k‖ * ‖k‖ ^ (n + 1) := by
      rw [pow_succ']
    have hinv_le : ‖k‖⁻¹ ≤ cpos := by
      rw [inv_le_comm₀ hkpos hcpos]
      exact hkc.le
    calc (‖k‖ ^ (n + 1 + 1))⁻¹
        = ‖k‖⁻¹ * (‖k‖ ^ (n + 1))⁻¹ := by rw [hpow, mul_inv]
      _ ≤ cpos * (‖k‖ ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (pow_nonneg hkpos.le _))
      _ = cpos * ‖k‖ ^ (-(n + 1 : ℤ)) := by
          rw [← zpow_natCast, ← zpow_neg]
          rfl
  exact (hg_asy (n + 1)).trans_isLittleO hlo

/-- **Lemma 4.1** (`\label{lemma:g.expand}`, `\eqref{kn.g.asy}`): if $g \in C^1(\mathbb{C})$ has
rapidly decaying $\overline{\partial}_k g$ (so $k^n \overline{\partial}_k g \in L^1(\mathbb{C})$)
and admits the large-$|k|$ asymptotic expansion
$g(k) \sim a_0 + \sum_{\ell \ge 0} c_\ell k^{-(\ell+1)}$, then for every $n \in \mathbb{N}$,
$$\frac{1}{\pi} \int_{\mathbb{C}} k^n (\overline{\partial}_k g)(k)\,dA(k) = c_n.$$ -/
public theorem lemma_g_expand {g : ℂ → ℂ} {a₀ : ℂ} {c : ℕ → ℂ} {n : ℕ}
    (hg_cd : ContDiff ℝ 1 g)
    (hint : Integrable (fun k : ℂ ↦ k ^ n * TauCeti.conjWirtingerDeriv g k 1) volume)
    (hg_asy : HasAsymptoticExpansion g a₀ c) :
    (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, k ^ n * TauCeti.conjWirtingerDeriv g k 1 = c n :=
  Complex.integral_pow_mul_conjWirtingerDeriv_eq_of_asymptotic hg_cd hint a₀
    (fun j : Fin (n + 1) ↦ c j) (hasAsymptoticExpansion_isLittleO hg_asy n)

/-! ### Decomposition of $\dot{u}$ into $I_1$ and $I_2$
(`\eqref{how.mNV.moves.1}`–`\eqref{u.mNV.I1.bis}`) -/

public section

/-- The integral $I_1(z) = -\frac{1}{\pi} \int_{\mathbb{C}} k^3 \overline{\partial}_k
[\nu_2^\sharp(-z, k)\nu_1(z, k)]\,dA(k)$ (`\eqref{u.mNV.I1}`). -/
@[expose] noncomputable def mNVI1 (ν₁ ν₂Sharp : ℂ → ℂ → ℂ) (z : ℂ) : ℂ :=
  -(Real.pi : ℂ)⁻¹ *
    ∫ k : ℂ, k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1

/-- The integral $I_2(z) = \frac{1}{\pi} \int_{\mathbb{C}} k^3 \overline{\partial}_k
[\nu_1^\sharp(-z, k)\nu_2(z, k)]\,dA(k)$ (`\eqref{u.mNV.I2}`). -/
@[expose] noncomputable def mNVI2 (ν₂ ν₁Sharp : ℂ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ k : ℂ, k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1

end

/-- Defining formula for `mNVI1`. -/
public theorem mNVI1_apply (ν₁ ν₂Sharp : ℂ → ℂ → ℂ) (z : ℂ) :
    mNVI1 ν₁ ν₂Sharp z =
      -(Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1 :=
  rfl

/-- Defining formula for `mNVI2`. -/
public theorem mNVI2_apply (ν₂ ν₁Sharp : ℂ → ℂ → ℂ) (z : ℂ) :
    mNVI2 ν₂ ν₁Sharp z =
      (Real.pi : ℂ)⁻¹ *
        ∫ k : ℂ, k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1 :=
  rfl

/-- Equation `\eqref{how.mNV.moves.1}`–`\eqref{u.mNV.I2}`: specializing `\eqref{more.u.moves}` to
$\varphi_{mNV}(k) = (-i)(\overline{k}^3 - k^3)$ and using `\eqref{eta.is}` and `\eqref{etabar.is}`
yields $\dot{u}(z) = 2(I_1(z) + \overline{I_2(z)})$. -/
public theorem mNV_evolution_eq_two_mul_I1_add_conj_I2
    {ν₁ ν₂ ν₁Sharp ν₂Sharp η : ℂ → ℂ → ℂ} {z : ℂ}
    (heta : ∀ k : ℂ, η z k =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1)
    (hetabar : ∀ k : ℂ, starRingEnd ℂ (η z k) =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1)
    (hint1 : Integrable (fun k : ℂ ↦ k ^ 3 * η z k) volume)
    (hint2 : Integrable (fun k : ℂ ↦ k ^ 3 * starRingEnd ℂ (η z k)) volume) :
    (2 * Complex.I / (Real.pi : ℂ)) * ∫ k : ℂ, varphiMNV k * η z k =
      2 * (mNVI1 ν₁ ν₂Sharp z + starRingEnd ℂ (mNVI2 ν₂ ν₁Sharp z)) := by
  have hconj_int : Integrable (fun k : ℂ ↦ starRingEnd ℂ (k ^ 3 * starRingEnd ℂ (η z k))) volume :=
    ContinuousLinearMap.integrable_comp Complex.conjCLE.toContinuousLinearMap hint2
  have hpt : (fun k : ℂ ↦ varphiMNV k * η z k) =
      fun k : ℂ ↦ (-Complex.I) * (starRingEnd ℂ (k ^ 3 * starRingEnd ℂ (η z k)) -
        k ^ 3 * η z k) := by
    funext k
    simp only [varphiMNV_apply, map_mul, map_pow, starRingEnd_self_apply]
    ring
  rw [hpt, integral_const_mul, integral_sub hconj_int hint1, integral_conj]
  have hI1 : mNVI1 ν₁ ν₂Sharp z = -(Real.pi : ℂ)⁻¹ * ∫ k : ℂ, k ^ 3 * η z k := by
    simp only [mNVI1, heta]
  have hI2 : mNVI2 ν₂ ν₁Sharp z =
      (Real.pi : ℂ)⁻¹ * ∫ k : ℂ, k ^ 3 * starRingEnd ℂ (η z k) := by
    simp only [mNVI2, hetabar]
  rw [hI1, hI2, map_mul, map_inv₀, Complex.conj_ofReal]
  have hIsq : Complex.I * (-Complex.I) = 1 := by
    calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by simp [Complex.I_sq]
  linear_combination (2 * (Real.pi : ℂ)⁻¹ *
    (starRingEnd ℂ (∫ k : ℂ, k ^ 3 * starRingEnd ℂ (η z k)) -
      ∫ k : ℂ, k ^ 3 * η z k)) * hIsq

/-- Evaluation `\eqref{u.mNV.I1.bis}` of $I_1(z)$ via Lemma 4.1 (`n = 3`) and the product
asymptotic expansion `\eqref{I1.expand}`:
$I_1(z) = -[\nu_1(z, \cdot)\nu_2^\sharp(-z, \cdot)]_3$. -/
public theorem mNVI1_eq_neg_coeff_three {u : 𝓢(ℂ, ℂ)} {ν₁ ν₂Sharp : ℂ → ℂ → ℂ} {z : ℂ}
    (hcd1 : ContDiff ℝ 1 (ν₁ z)) (hcd2 : ContDiff ℝ 1 (ν₂Sharp (-z)))
    (hint : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1) volume)
    (hasy1 : HasAsymptoticExpansion (ν₁ z) 1 (fun ℓ ↦ nu1Coeff u ℓ z))
    (hasy2 : HasAsymptoticExpansion (ν₂Sharp (-z)) 0 (fun ℓ ↦ nu2SharpCoeff u ℓ z)) :
    mNVI1 ν₁ ν₂Sharp z =
      -asympProdCoeff 1 (fun ℓ ↦ nu1Coeff u ℓ z) 0 (fun ℓ ↦ nu2SharpCoeff u ℓ z) 3 := by
  have hcomm : (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) = fun w ↦ ν₁ z w * ν₂Sharp (-z) w := by
    funext w; ring
  have hmul := HasAsymptoticExpansion.mul hasy1 hasy2
  rw [← hcomm] at hmul
  have hval := lemma_g_expand (hcd2.mul hcd1) hint hmul
  simp only [mNVI1, neg_mul, hval]

/-- Evaluation `\eqref{u.mNV.I1.bis}` of $I_2(z)$ via Lemma 4.1 (`n = 3`) and the product
asymptotic expansion `\eqref{I2.expand}`:
$I_2(z) = [\nu_2(z, \cdot)\nu_1^\sharp(-z, \cdot)]_3$. -/
public theorem mNVI2_eq_coeff_three {u : 𝓢(ℂ, ℂ)} {ν₂ ν₁Sharp : ℂ → ℂ → ℂ} {z : ℂ}
    (hcd2 : ContDiff ℝ 1 (ν₂ z)) (hcd1 : ContDiff ℝ 1 (ν₁Sharp (-z)))
    (hint : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1) volume)
    (hasy2 : HasAsymptoticExpansion (ν₂ z) 0 (fun ℓ ↦ nu2Coeff u ℓ z))
    (hasy1 : HasAsymptoticExpansion (ν₁Sharp (-z)) 1 (fun ℓ ↦ nu1SharpCoeff u ℓ z)) :
    mNVI2 ν₂ ν₁Sharp z =
      asympProdCoeff 0 (fun ℓ ↦ nu2Coeff u ℓ z) 1 (fun ℓ ↦ nu1SharpCoeff u ℓ z) 3 := by
  have hcomm : (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) = fun w ↦ ν₂ z w * ν₁Sharp (-z) w := by
    funext w; ring
  have hmul := HasAsymptoticExpansion.mul hasy2 hasy1
  rw [← hcomm] at hmul
  have hval := lemma_g_expand (hcd1.mul hcd2) hint hmul
  simp only [mNVI2, hval]

/-! ### Exact Simplification of $I_1$ and $I_2$ (`\eqref{I1.exp.final}`, `\eqref{I2.exp.final}`) -/

private lemma modSqS_apply (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    modSqSchwartz u z = u z * starRingEnd ℂ (u z) :=
  modSqSchwartz_apply u z

private lemma dbarInv_tg (f : 𝓢(ℂ, ℂ)) : (dbarInv f).HasTemperateGrowth :=
  SchwartzMap.hasTemperateGrowth_cauchyTransform f

private lemma dbarInv_cd (f : 𝓢(ℂ, ℂ)) : ContDiff ℝ 1 (dbarInv f) :=
  (SchwartzMap.contDiff_cauchyTransform f).of_le (by simp)

private lemma dbarInv_add' (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv (f + g) z = dbarInv f z + dbarInv g z :=
  SchwartzMap.cauchyTransform_add f g z

private lemma dbarInv_add_schwartz (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv ((f + g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z = dbarInv f z + dbarInv g z :=
  SchwartzMap.cauchyTransform_add f g z

private lemma dbarInv_sub' (f g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv (f - g) z = dbarInv f z - dbarInv g z :=
  SchwartzMap.cauchyTransform_sub f g z

private lemma dbarInv_const_mul' (c : ℂ) (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv (c • f) z = c * dbarInv f z := by
  have h : (c • f : 𝓢(ℂ, ℂ)) = SchwartzMap.smulLeftCLM ℂ (fun _ ↦ c) f := by
    ext w
    simp [smul_eq_mul]
  have hd : dbarInv (c • f) z = dbarInv (SchwartzMap.smulLeftCLM ℂ (fun _ ↦ c) f) z :=
    congrArg (fun g : 𝓢(ℂ, ℂ) ↦ dbarInv g z) h
  rw [hd]
  simp only [dbarInv_apply, TauCeti.cauchyTransform_apply, SchwartzMap.smulLeftCLM_apply_apply
    (Function.HasTemperateGrowth.const c), smul_eq_mul]
  have hrew : (fun ζ : ℂ ↦ (z - ζ)⁻¹ * (c * f ζ)) =
      fun ζ : ℂ ↦ c * ((z - ζ)⁻¹ * f ζ) := by
    funext ζ; ring
  rw [hrew, integral_const_mul]
  ring

private lemma dbarInv_smul_schwartz (c : ℂ) (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    dbarInv ((c • f : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z = c * dbarInv f z :=
  dbarInv_const_mul' c f z

private lemma d_smulLeft {f : ℂ → ℂ} (hf_cd : ContDiff ℝ 1 f) (hf_tg : f.HasTemperateGrowth)
    (g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ f g) z =
      TauCeti.wirtingerDeriv f z 1 * g z + f z * SchwartzMap.wirtingerDerivCLM ℂ g z := by
  rw [SchwartzMap.wirtingerDerivCLM_apply]
  have hfn : (SchwartzMap.smulLeftCLM ℂ f g : ℂ → ℂ) = (f * g) := by
    funext w
    exact SchwartzMap.smulLeftCLM_apply_apply hf_tg g w
  rw [hfn, TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    SchwartzMap.wirtingerDerivCLM_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_mul ((hf_cd.differentiable one_ne_zero).differentiableAt)
      (((g.smooth ⊤).differentiable (by simp)).differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma d_dbarInv (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    TauCeti.wirtingerDeriv (dbarInv f) z 1 = dbarInv (SchwartzMap.wirtingerDerivCLM ℂ f) z :=
  SchwartzMap.wirtingerDeriv_cauchyTransform f z

private lemma d_modSqS (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u) z =
      SchwartzMap.wirtingerDerivCLM ℂ u z * starRingEnd ℂ (u z) +
        u z * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) z := by
  rw [modSqSchwartz_def, d_smulLeft ((u.smooth ⊤).of_le (by simp)) u.hasTemperateGrowth,
    ← SchwartzMap.wirtingerDerivCLM_apply, SchwartzMap.conjSchwartz_apply]

private lemma d2_modSqS (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u)) z =
      SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u) z *
          starRingEnd ℂ (u z) +
        2 * SchwartzMap.wirtingerDerivCLM ℂ u z *
          SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) z +
        u z * SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) z := by
  have hfn : SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.conjSchwartz u) +
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    rw [d_modSqS, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul]
  rw [hfn, map_add, add_apply,
    d_smulLeft (((SchwartzMap.wirtingerDerivCLM ℂ u).smooth ⊤).of_le (by simp))
      (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
    d_smulLeft ((u.smooth ⊤).of_le (by simp)) u.hasTemperateGrowth,
    ← SchwartzMap.wirtingerDerivCLM_apply, ← SchwartzMap.wirtingerDerivCLM_apply,
    SchwartzMap.conjSchwartz_apply]
  ring

private lemma d_dbarInv_smul (h g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ (dbarInv h) g) z =
      dbarInv (SchwartzMap.wirtingerDerivCLM ℂ h) z * g z +
        dbarInv h z * SchwartzMap.wirtingerDerivCLM ℂ g z := by
  rw [d_smulLeft (dbarInv_cd h) (dbarInv_tg h), d_dbarInv]

private lemma d2_dbarInv_smul (h g : 𝓢(ℂ, ℂ)) (z : ℂ) :
    SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ (dbarInv h) g)) z =
      dbarInv (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ h)) z * g z +
        2 * dbarInv (SchwartzMap.wirtingerDerivCLM ℂ h) z *
          SchwartzMap.wirtingerDerivCLM ℂ g z +
        dbarInv h z * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ g) z := by
  have hfn : SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ (dbarInv h) g) =
      SchwartzMap.smulLeftCLM ℂ (dbarInv (SchwartzMap.wirtingerDerivCLM ℂ h)) g +
      SchwartzMap.smulLeftCLM ℂ (dbarInv h) (SchwartzMap.wirtingerDerivCLM ℂ g) := by
    ext w
    rw [d_dbarInv_smul, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      smul_eq_mul, smul_eq_mul]
  rw [hfn, map_add, add_apply, d_dbarInv_smul, d_dbarInv_smul]
  ring

private lemma fifth_order_cancellation (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    let M0 := modSqSchwartz u
    let J0 := dbarInv M0
    let M1 := SchwartzMap.smulLeftCLM ℂ J0 M0
    let J1 := dbarInv M1
    let du := SchwartzMap.wirtingerDerivCLM ℂ u
    let dubar := SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)
    let A := SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ) du
    let B := SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ) dubar
    (32 : ℂ)⁻¹ * (u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ J0 u))) z +
      u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0) z +
      SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ J1 u) z) -
    (32 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ J0 u) z * J0 z -
    (32 : ℂ)⁻¹ * u z * dbarInv A z * J0 z +
    (32 : ℂ)⁻¹ * u z * J0 z * dbarInv B z +
    (32 : ℂ)⁻¹ * du z * J1 z -
    (32 : ℂ)⁻¹ * u z * (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ J0 (SchwartzMap.conjSchwartz u)))) z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv B) M0) z) = 0 := by
  intro M0 J0 M1 J1 du dubar A B
  have hdM0 : SchwartzMap.wirtingerDerivCLM ℂ M0 = A + B := by
    ext w
    dsimp only [M0, A, B, du, dubar]
    rw [d_modSqS, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hdM1 : SchwartzMap.wirtingerDerivCLM ℂ M1 =
      SchwartzMap.smulLeftCLM ℂ (dbarInv ((A + B : 𝓢(ℂ, ℂ)) : ℂ → ℂ)) M0 +
      SchwartzMap.smulLeftCLM ℂ J0 (A + B) := by
    have htg_AB : (dbarInv ((A + B : 𝓢(ℂ, ℂ)) : ℂ → ℂ)).HasTemperateGrowth :=
      dbarInv_tg (A + B)
    ext w
    dsimp only [M1, J0]
    rw [d_dbarInv_smul, hdM0]
    simp only [add_apply, SchwartzMap.smulLeftCLM_apply_apply htg_AB,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg M0), smul_eq_mul]
  have hdJ1 : dbarInv (SchwartzMap.wirtingerDerivCLM ℂ M1) z =
      dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0) z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv B) M0) z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ J0 A) z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ J0 B) z := by
    have hsplit : SchwartzMap.wirtingerDerivCLM ℂ M1 =
        (SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0 +
          SchwartzMap.smulLeftCLM ℂ (dbarInv B) M0) +
        (SchwartzMap.smulLeftCLM ℂ J0 A + SchwartzMap.smulLeftCLM ℂ J0 B) := by
      ext w
      rw [hdM1]
      simp only [map_add, add_apply, SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
        dbarInv_add_schwartz, smul_eq_mul]
      ring
    rw [hsplit, dbarInv_add_schwartz, dbarInv_add_schwartz, dbarInv_add_schwartz]
    ring
  have hJ0_sq : J0 z * J0 z = 2 * J1 z := by
    have h := dbarInv_mul_dbarInv M0 M0 z
    rw [dbarInv_add', ← two_mul] at h
    exact h
  have hA_J0 : dbarInv A z * J0 z =
      dbarInv (SchwartzMap.smulLeftCLM ℂ J0 A) z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0) z := by
    have h := dbarInv_mul_dbarInv A M0 z
    rw [dbarInv_add'] at h
    exact h
  have hterm_uJ0 : SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ J0 u)) =
      SchwartzMap.smulLeftCLM ℂ J0 A +
      SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0 +
      SchwartzMap.smulLeftCLM ℂ (dbarInv B) M0 := by
    ext w
    dsimp only [A, B, M0, J0, du, dubar]
    rw [SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      d_dbarInv_smul (modSqSchwartz u) u w, hdM0, dbarInv_add_schwartz,
      add_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      modSqS_apply, SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hterm_ubarJ0 : SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ J0 (SchwartzMap.conjSchwartz u))) =
      SchwartzMap.smulLeftCLM ℂ J0 B +
      SchwartzMap.smulLeftCLM ℂ (dbarInv A) M0 +
      SchwartzMap.smulLeftCLM ℂ (dbarInv B) M0 := by
    ext w
    dsimp only [A, B, M0, J0, du, dubar]
    rw [SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      d_dbarInv_smul (modSqSchwartz u) (SchwartzMap.conjSchwartz u) w, hdM0,
      dbarInv_add_schwartz, add_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      modSqS_apply, SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [d_dbarInv_smul M1 u z, d_dbarInv_smul M0 u z, hdJ1, hdM0, dbarInv_add_schwartz,
    hterm_uJ0, hterm_ubarJ0, dbarInv_add_schwartz, dbarInv_add_schwartz,
    dbarInv_add_schwartz, dbarInv_add_schwartz]
  dsimp only [J1, J0, du]
  linear_combination -(32 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ u z * hJ0_sq -
    (16 : ℂ)⁻¹ * u z * hA_J0

/-- Exact evaluation `\eqref{I1.exp.final}` of the third-order asymptotic product coefficient
$[\nu_1(z, \cdot)\nu_2^\sharp(-z, \cdot)]_3$:
$$[\nu_1(z,\cdot)\nu_2^\sharp(-z,\cdot)]_3 =
-\frac{3}{8} u \overline{\partial}^{-1}(\overline{u}\partial^2 u)
-\frac{3}{8} \partial u \cdot \overline{\partial}^{-1}(u\partial\overline{u})
-\frac{3}{8} u \overline{\partial}^{-1}(\partial u \cdot \partial\overline{u})
-\frac{3}{8} \partial u \cdot \overline{\partial}^{-1}(\overline{u}\partial u)
+ \frac{1}{2} \partial^3 u.$$ -/
public theorem I1_coeff_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    asympProdCoeff 1 (fun ℓ ↦ nu1Coeff u ℓ z) 0 (fun ℓ ↦ nu2SharpCoeff u ℓ z) 3 =
      -(3 / 8 : ℂ) * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u))) z -
      (3 / 8 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z -
      (3 / 8 : ℂ) * u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z -
      (3 / 8 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      (1 / 2 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z := by
  rw [asympProdCoeff_three_one_zero, nu2Sharp_three_eq, nu2Sharp_two_eq, nu1_zero_eq,
    nu2Sharp_one_eq, nu1_one_eq, nu2Sharp_zero_eq, nu1_two_eq]
  have h5 := fifth_order_cancellation u z
  have hd_uJ0 : SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u) z =
      dbarInv (SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u)) z * u z +
      dbarInv (modSqSchwartz u) z * SchwartzMap.wirtingerDerivCLM ℂ u z :=
    d_dbarInv_smul (modSqSchwartz u) u z
  have hd_ubar_du : SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u))) u) z =
      dbarInv (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u))) z * u z +
      dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u)) z * SchwartzMap.wirtingerDerivCLM ℂ u z :=
    d_dbarInv_smul _ u z
  have hd_ubar_du_in : SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u)) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) +
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u)) := by
    ext w
    rw [d_smulLeft (((SchwartzMap.conjSchwartz u).smooth ⊤).of_le (by simp))
        (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      ← SchwartzMap.wirtingerDerivCLM_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul]
    ring
  have hd2_uJ0 := d2_dbarInv_smul (modSqSchwartz u) u z
  have hd2_M0_split : SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u)) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u)) +
      (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) +
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) := by
    ext w
    rw [d2_modSqS u w]
    simp only [add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul]
    ring
  have hd_mod0 : SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u) +
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    rw [d_modSqS, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hd2_M0_split, dbarInv_add_schwartz, dbarInv_add_schwartz,
    dbarInv_smul_schwartz (2 : ℂ)] at hd2_uJ0
  rw [hd_ubar_du_in, dbarInv_add_schwartz] at hd_ubar_du
  rw [hd2_uJ0, hd_ubar_du, hd_mod0, dbarInv_add_schwartz]
  linear_combination h5

private lemma nu_conj_parity (u : 𝓢(ℂ, ℂ)) (ℓ : ℕ) :
    nu2Schwartz u ℓ = ((-1 : ℂ) ^ ℓ) • nu2SharpSchwartz (SchwartzMap.conjSchwartz u) ℓ := by
  induction ℓ with
  | zero =>
      ext z
      simp [nu2Schwartz_zero, nu2SharpSchwartz_zero, smul_eq_mul]
  | succ ℓ ih =>
      ext z
      have hsub : SchwartzMap.conjSchwartz (SchwartzMap.conjSchwartz u) = u :=
        SchwartzMap.conjSchwartz_conjSchwartz u
      have hsmul : SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (((-1 : ℂ) ^ ℓ) • nu2SharpSchwartz (SchwartzMap.conjSchwartz u) ℓ) =
          ((-1 : ℂ) ^ ℓ) • SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (nu2SharpSchwartz (SchwartzMap.conjSchwartz u) ℓ) := by
        ext w
        simp [SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul]
      simp only [nu2Schwartz_succ, nu2SharpSchwartz_succ, ih, hsub, hsmul, sub_apply,
        add_apply, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _),
        SchwartzMap.conjSchwartz_apply, smul_eq_mul, map_smul]
      rw [dbarInv_smul_schwartz ((-1 : ℂ) ^ ℓ), pow_succ]
      ring

private lemma asympProdCoeff_I2_eq_neg_I1_conj (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    asympProdCoeff 0 (fun ℓ ↦ nu2Coeff u ℓ z) 1 (fun ℓ ↦ nu1SharpCoeff u ℓ z) 3 =
      -asympProdCoeff 1 (fun ℓ ↦ nu1Coeff (SchwartzMap.conjSchwartz u) ℓ z) 0
        (fun ℓ ↦ nu2SharpCoeff (SchwartzMap.conjSchwartz u) ℓ z) 3 := by
  have hnu2 : ∀ ℓ : ℕ, nu2Coeff u ℓ z =
      (-1 : ℂ) ^ ℓ * nu2SharpCoeff (SchwartzMap.conjSchwartz u) ℓ z := by
    intro ℓ
    simp only [nu2Coeff_apply, nu2SharpCoeff_apply, nu_conj_parity u ℓ,
      smul_apply, smul_eq_mul]
  have hnu1s : ∀ ℓ : ℕ, nu1SharpCoeff u ℓ z =
      (-1 : ℂ) ^ (ℓ + 1) * nu1Coeff (SchwartzMap.conjSchwartz u) ℓ z := by
    intro ℓ
    have hu : SchwartzMap.conjSchwartz (SchwartzMap.conjSchwartz u) = u :=
      SchwartzMap.conjSchwartz_conjSchwartz u
    have h2 : nu2SharpSchwartz u ℓ =
        ((-1 : ℂ) ^ ℓ) • nu2Schwartz (SchwartzMap.conjSchwartz u) ℓ := by
      have h := nu_conj_parity (SchwartzMap.conjSchwartz u) ℓ
      rw [hu] at h
      have hmul := congrArg (((-1 : ℂ) ^ ℓ) • ·) h
      have hpow : ((-1 : ℂ) ^ ℓ) * ((-1 : ℂ) ^ ℓ) = 1 := by
        rw [← pow_add, ← two_mul]
        simp [pow_mul]
      simpa [smul_smul, hpow] using hmul.symm
    have hsmul : SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (nu2SharpSchwartz u ℓ) =
        ((-1 : ℂ) ^ ℓ) • SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (nu2Schwartz (SchwartzMap.conjSchwartz u) ℓ) := by
      ext w
      simp [h2, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
        smul_eq_mul]
    rw [nu1SharpCoeff_apply, nu1Coeff_apply, hsmul, dbarInv_smul_schwartz ((-1 : ℂ) ^ ℓ), pow_succ]
    ring
  rw [asympProdCoeff_three_zero_one, asympProdCoeff_three_one_zero]
  simp only [hnu2, hnu1s]
  norm_num
  ring

/-- Exact evaluation `\eqref{I2.exp.final}` of the third-order asymptotic product coefficient
$[\nu_2(z, \cdot)\nu_1^\sharp(-z, \cdot)]_3$:
$$[\nu_2(z,\cdot)\nu_1^\sharp(-z,\cdot)]_3 =
\frac{3}{8} \partial\overline{u}\,\overline{\partial}^{-1}(u\partial\overline{u})
+ \frac{3}{8} \partial\overline{u}\,\overline{\partial}^{-1}(\overline{u}\partial u)
+ \frac{3}{8} \overline{u}\,\overline{\partial}^{-1}(\partial u \cdot \partial\overline{u})
+ \frac{3}{8} \overline{u}\,\overline{\partial}^{-1}(u\partial^2\overline{u})
- \frac{1}{2}\partial^3\overline{u}.$$ -/
public theorem I2_coeff_eq (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    asympProdCoeff 0 (fun ℓ ↦ nu2Coeff u ℓ z) 1 (fun ℓ ↦ nu1SharpCoeff u ℓ z) 3 =
      (3 / 8 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 8 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      (3 / 8 : ℂ) * starRingEnd ℂ (u z) *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 8 : ℂ) * starRingEnd ℂ (u z) *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z -
      (1 / 2 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z := by
  rw [asympProdCoeff_I2_eq_neg_I1_conj, I1_coeff_eq (SchwartzMap.conjSchwartz u) z]
  have hu : SchwartzMap.conjSchwartz (SchwartzMap.conjSchwartz u) = u :=
    SchwartzMap.conjSchwartz_conjSchwartz u
  have hcomm_prod : SchwartzMap.smulLeftCLM ℂ
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ u) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    simp [SchwartzMap.smulLeftCLM_apply_apply
      (SchwartzMap.wirtingerDerivCLM ℂ _).hasTemperateGrowth]
    ring
  simp only [hu, SchwartzMap.conjSchwartz_apply, hcomm_prod]
  ring

/-! ### Equation of Motion (`\eqref{mNV.u.eqn}`, `\eqref{the.real.mNV}`–`\eqref{the.real.N-mNV}`) -/

public section

/-- The modified Novikov-Veselov nonlinearity $N_{mNV}(u)$ defined by `\eqref{the.real.N-mNV}`
and `\eqref{mNV.u.eqn}`:
$$N_{mNV}(u) = \frac{3}{4} u \overline{\partial}^{-1}(\partial(\overline{u}\partial u)) +
\frac{3}{4} \partial u \cdot \overline{\partial}^{-1}(\partial(|u|^2)) +
\frac{3}{4} u \partial^{-1}(\overline{\partial}(\overline{u}\overline{\partial} u)) +
\frac{3}{4} (\overline{\partial} u) \cdot \partial^{-1}(\overline{\partial}(|u|^2)).$$ -/
@[expose] noncomputable def mNVNonlinearity (u : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  (3 / 4 : ℂ) * u z * dbarInv (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u))) z +
    (3 / 4 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
      dbarInv (SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u)) z +
    (3 / 4 : ℂ) * u z * dInv (SchwartzMap.conjWirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ u))) z +
    (3 / 4 : ℂ) * SchwartzMap.conjWirtingerDerivCLM ℂ u z *
      dInv (SchwartzMap.conjWirtingerDerivCLM ℂ (modSqSchwartz u)) z

end

/-- Defining formula for `mNVNonlinearity`. -/
public theorem mNVNonlinearity_apply (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    mNVNonlinearity u z =
      (3 / 4 : ℂ) * u z * dbarInv (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ u))) z +
        (3 / 4 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
          dbarInv (SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u)) z +
        (3 / 4 : ℂ) * u z * dInv (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
            (SchwartzMap.conjWirtingerDerivCLM ℂ u))) z +
        (3 / 4 : ℂ) * SchwartzMap.conjWirtingerDerivCLM ℂ u z *
          dInv (SchwartzMap.conjWirtingerDerivCLM ℂ (modSqSchwartz u)) z :=
  rfl

/-- Equivalence between the 8-term expression in Section 4.2 (lines 775–787 of `main.tex`)
and the compact 4-term nonlinearity $N_{mNV}(u)$ (`\eqref{mNV.u.eqn}`, `\eqref{the.real.N-mNV}`). -/
public theorem mNV_nonlinearity_eq_eight_terms (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    mNVNonlinearity u z =
      (3 / 4 : ℂ) * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u))) z +
      (3 / 4 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 4 : ℂ) * u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 4 : ℂ) * SchwartzMap.wirtingerDerivCLM ℂ u z *
        dbarInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      (3 / 4 : ℂ) * SchwartzMap.conjWirtingerDerivCLM ℂ u z *
        dInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) z +
      (3 / 4 : ℂ) * SchwartzMap.conjWirtingerDerivCLM ℂ u z *
        dInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 4 : ℂ) * u z *
        dInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ u : ℂ → ℂ)
          (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z +
      (3 / 4 : ℂ) * u z * dInv (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ u))) z := by
  have hd1 : SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u)) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) +
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u)) := by
    ext w
    rw [d_smulLeft (((SchwartzMap.conjSchwartz u).smooth ⊤).of_le (by simp))
        (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      ← SchwartzMap.wirtingerDerivCLM_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul]
    ring
  have hd2 : SchwartzMap.wirtingerDerivCLM ℂ (modSqSchwartz u) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ u) +
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    rw [d_modSqS, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.conjSchwartz_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hd3 : SchwartzMap.conjWirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ u)) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) +
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) := by
    ext w
    apply (starRingEnd ℂ).injective
    have hconj_eq : ∀ f : 𝓢(ℂ, ℂ),
        starRingEnd ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ f w) =
          SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz f) w :=
      fun f ↦ SchwartzMap.conj_conjWirtingerDerivCLM_apply f w
    have hcomm : SchwartzMap.conjSchwartz
        (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) =
        SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
      ext y
      rw [SchwartzMap.conjSchwartz_apply,
        SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
        smul_eq_mul, smul_eq_mul, map_mul,
        SchwartzMap.conjSchwartz_apply, starRingEnd_self_apply,
        SchwartzMap.conj_conjWirtingerDerivCLM_apply]
    have hconj_bar : SchwartzMap.conjSchwartz (SchwartzMap.conjWirtingerDerivCLM ℂ u) =
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u) := by
      ext y
      rw [SchwartzMap.conjSchwartz_apply, SchwartzMap.conj_conjWirtingerDerivCLM_apply]
    rw [hconj_eq, hcomm,
      d_smulLeft ((u.smooth ⊤).of_le (by simp)) u.hasTemperateGrowth,
      ← SchwartzMap.wirtingerDerivCLM_apply, add_apply, map_add,
      SchwartzMap.smulLeftCLM_apply_apply
        (SchwartzMap.conjWirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      hconj_eq, hconj_eq, hconj_eq, hconj_bar, SchwartzMap.conjSchwartz_apply,
      starRingEnd_self_apply, SchwartzMap.conjSchwartz_conjSchwartz u]
    ring
  have hd4 : SchwartzMap.conjWirtingerDerivCLM ℂ (modSqSchwartz u) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ u) +
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    apply (starRingEnd ℂ).injective
    have hconj_eq : ∀ f : 𝓢(ℂ, ℂ),
        starRingEnd ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ f w) =
          SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz f) w :=
      fun f ↦ SchwartzMap.conj_conjWirtingerDerivCLM_apply f w
    have hmod_conj : SchwartzMap.conjSchwartz (modSqSchwartz u) = modSqSchwartz u := by
      ext y
      rw [SchwartzMap.conjSchwartz_apply, modSqS_apply, map_mul, starRingEnd_self_apply]
      ring
    rw [hconj_eq, hmod_conj, d_modSqS, add_apply, map_add,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      hconj_eq, hconj_eq, SchwartzMap.conjSchwartz_apply, starRingEnd_self_apply,
      SchwartzMap.conjSchwartz_conjSchwartz u]
    ring
  have hdInv_add : ∀ f g : 𝓢(ℂ, ℂ),
      dInv ((f + g : 𝓢(ℂ, ℂ)) : ℂ → ℂ) z = dInv f z + dInv g z := by
    intro f g
    apply (starRingEnd ℂ).injective
    rw [map_add, conj_dInv, conj_dInv, conj_dInv]
    have hsum : (fun w ↦ starRingEnd ℂ ((f + g : 𝓢(ℂ, ℂ)) w)) =
        (SchwartzMap.conjSchwartz f + SchwartzMap.conjSchwartz g : 𝓢(ℂ, ℂ)) := by
      ext w
      simp only [add_apply, SchwartzMap.conjSchwartz_apply, map_add]
    change dbarInv (fun w ↦ starRingEnd ℂ ((f + g : 𝓢(ℂ, ℂ)) w)) z =
      dbarInv (⇑(SchwartzMap.conjSchwartz f)) z + dbarInv (⇑(SchwartzMap.conjSchwartz g)) z
    rw [hsum]
    exact dbarInv_add_schwartz _ _ z
  dsimp only [mNVNonlinearity]
  rw [hd1, hd2, hd3, hd4]
  simp only [dbarInv_add_schwartz, hdInv_add]
  ring

/-- **Main Equation of Motion** (`\eqref{mNV.u.eqn}`,
`\eqref{the.real.mNV}`–`\eqref{the.real.N-mNV}`): combining $I_1 = -[\nu_1\nu_2^\sharp]_3$
(`I1_coeff_eq`) and $I_2 = [\nu_2\nu_1^\sharp]_3$ (`I2_coeff_eq`) in
$\dot{u} = 2(I_1 + \overline{I_2})$ yields
$$2(I_1(z) + \overline{I_2(z)}) + (\partial^3 + \overline{\partial}^3) u(z) = N_{mNV}(u)(z).$$ -/
public theorem mNV_evolution_theorem (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    2 * (-asympProdCoeff 1 (fun ℓ ↦ nu1Coeff u ℓ z) 0 (fun ℓ ↦ nu2SharpCoeff u ℓ z) 3 +
      starRingEnd ℂ (asympProdCoeff 0 (fun ℓ ↦ nu2Coeff u ℓ z) 1
        (fun ℓ ↦ nu1SharpCoeff u ℓ z) 3)) +
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      SchwartzMap.conjWirtingerDerivCLM ℂ
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) z) =
      mNVNonlinearity u z := by
  rw [I1_coeff_eq u z, I2_coeff_eq u z, mNV_nonlinearity_eq_eight_terms u z]
  have hconj_d : ∀ f : 𝓢(ℂ, ℂ),
      starRingEnd ℂ (SchwartzMap.wirtingerDerivCLM ℂ f z) =
        SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz f) z :=
    fun f ↦ SchwartzMap.conj_wirtingerDerivCLM_apply f z
  have hu : SchwartzMap.conjSchwartz (SchwartzMap.conjSchwartz u) = u :=
    SchwartzMap.conjSchwartz_conjSchwartz u
  have hconj_dbarInv : ∀ f : 𝓢(ℂ, ℂ),
      starRingEnd ℂ (dbarInv f z) = dInv (SchwartzMap.conjSchwartz f) z := by
    intro f
    rw [conj_dbarInv]
    rfl
  have h1 : SchwartzMap.conjSchwartz (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ u) := by
    ext w
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul,
      SchwartzMap.conj_wirtingerDerivCLM_apply, hu, SchwartzMap.conjSchwartz_apply]
  have h2 : SchwartzMap.conjSchwartz (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ u)) =
      SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul,
      SchwartzMap.conjSchwartz_apply, starRingEnd_self_apply,
      SchwartzMap.conj_wirtingerDerivCLM_apply]
  have h3 : SchwartzMap.conjSchwartz
      (SchwartzMap.smulLeftCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjWirtingerDerivCLM ℂ u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
    ext w
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.wirtingerDerivCLM ℂ u).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply
        (SchwartzMap.conjWirtingerDerivCLM ℂ u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul,
      SchwartzMap.conj_wirtingerDerivCLM_apply,
      SchwartzMap.conj_wirtingerDerivCLM_apply, hu]
    ring
  have hd_w2_conj : SchwartzMap.conjSchwartz
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) =
      SchwartzMap.conjWirtingerDerivCLM ℂ u := by
    ext y
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.conj_wirtingerDerivCLM_apply, hu]
  have h4 : SchwartzMap.conjSchwartz (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) =
      SchwartzMap.smulLeftCLM ℂ (SchwartzMap.conjSchwartz u : ℂ → ℂ)
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) := by
    ext w
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.conjSchwartz u).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, map_mul,
      SchwartzMap.conj_wirtingerDerivCLM_apply, hd_w2_conj, SchwartzMap.conjSchwartz_apply]
  have h5 : SchwartzMap.conjSchwartz
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) =
      SchwartzMap.conjWirtingerDerivCLM ℂ
        (SchwartzMap.conjWirtingerDerivCLM ℂ u) := by
    ext y
    rw [SchwartzMap.conjSchwartz_apply,
      SchwartzMap.conj_wirtingerDerivCLM_apply, hd_w2_conj]
  simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat, starRingEnd_self_apply,
    hconj_d, hconj_dbarInv, hu, h1, h2, h3, h4, h5]
  ring

/-- **End-to-End mNV Evolution Theorem** (`\eqref{the.real.mNV}`–`\eqref{the.real.N-mNV}`):
starting from the Section 3 evolution integral
$\dot{u}(z) = \frac{2i}{\pi}\int_{\mathbb{C}} \varphi_{\mathrm{mNV}}(k)\eta(z,k)\,dA(k)$
(`\eqref{more.u.moves}`) for scattering solutions $(\nu_1, \nu_2)$ and
$(\nu_1^\sharp(-z, \cdot), \nu_2^\sharp(-z, \cdot))$ with large-$|k|$ asymptotic expansions
(`Appendix A`), applying Lemma 4.1 and the third-order asymptotic
expansions (`\eqref{I1.exp.final}`, `\eqref{I2.exp.final}`) yields
$$\frac{2i}{\pi}\int_{\mathbb{C}} \varphi_{\mathrm{mNV}}(k)\eta(z,k)\,dA(k)
+ (\partial^3 + \overline{\partial}^3) u(z) = N_{mNV}(u)(z).$$ -/
public theorem mNV_evolution_from_eta {u : 𝓢(ℂ, ℂ)} {ν₁ ν₂ ν₁Sharp ν₂Sharp η : ℂ → ℂ → ℂ} {z : ℂ}
    (heta : ∀ k : ℂ, η z k =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1)
    (hetabar : ∀ k : ℂ, starRingEnd ℂ (η z k) =
      TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1)
    (hint1 : Integrable (fun k : ℂ ↦ k ^ 3 * η z k) volume)
    (hint2 : Integrable (fun k : ℂ ↦ k ^ 3 * starRingEnd ℂ (η z k)) volume)
    (hcd1 : ContDiff ℝ 1 (ν₁ z)) (hcd2 : ContDiff ℝ 1 (ν₂ z))
    (hcd1S : ContDiff ℝ 1 (ν₁Sharp (-z))) (hcd2S : ContDiff ℝ 1 (ν₂Sharp (-z)))
    (hintI1 : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ z w) k 1) volume)
    (hintI2 : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1) volume)
    (hasy1 : HasAsymptoticExpansion (ν₁ z) 1 (fun ℓ ↦ nu1Coeff u ℓ z))
    (hasy2 : HasAsymptoticExpansion (ν₂ z) 0 (fun ℓ ↦ nu2Coeff u ℓ z))
    (hasy1S : HasAsymptoticExpansion (ν₁Sharp (-z)) 1 (fun ℓ ↦ nu1SharpCoeff u ℓ z))
    (hasy2S : HasAsymptoticExpansion (ν₂Sharp (-z)) 0 (fun ℓ ↦ nu2SharpCoeff u ℓ z)) :
    ((2 * Complex.I / (Real.pi : ℂ)) * ∫ k : ℂ, varphiMNV k * η z k) +
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ u)) z +
      SchwartzMap.conjWirtingerDerivCLM ℂ
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ u)) z) =
      mNVNonlinearity u z := by
  rw [mNV_evolution_eq_two_mul_I1_add_conj_I2 (η := η) heta hetabar hint1 hint2,
    mNVI1_eq_neg_coeff_three hcd1 hcd2S hintI1 hasy1 hasy2S,
    mNVI2_eq_coeff_three hcd2 hcd1S hintI2 hasy2 hasy1S]
  exact mNV_evolution_theorem u z

/-- **Main Theorem: Time-Dependent IST Solution of the Modified Novikov–Veselov Equation**
(`\eqref{IST.mNV}`, `\eqref{the.real.mNV}`–`\eqref{the.real.N-mNV}`, `\eqref{mNV.u.eqn}`):
for $r(t, k) = e^{i t \varphi_{\mathrm{mNV}}(k)} r_0(k)$, inverse and dual scattering solutions
$(\nu_1, \nu_2)$ and $(\nu_1^\sharp, \nu_2^\sharp)$ for $u(t_0) = \mathcal{I}(r(t_0))$ with
large-$|k|$ asymptotic expansions (`Appendix A`), $u(t, z) = \mathcal{I}(r(t))(z)$ is
differentiable at $t_0$ and satisfies the modified Novikov–Veselov PDE
$$\partial_t u(t_0, z) + (\partial_z^3 + \overline{\partial}_z^3)u(t_0)(z) =
N_{\mathrm{mNV}}(u(t_0))(z).$$ -/
public theorem mNV_ist_evolution_theorem
    {r₀ : ℂ → ℂ} {r : ℝ → 𝓢(ℂ, ℂ)}
    (hr_eq : ∀ (t : ℝ) (k : ℂ), r t k = evolvedScatteringData varphiMNV r₀ t k)
    {u : ℝ → 𝓢(ℂ, ℂ)}
    {ν₁ : ℝ → ℂ → ℂ → ℂ} {ν₂ ν₁Sharp ν₂Sharp ν₁Dot : ℂ → ℂ → ℂ}
    {z : ℂ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hmeas : ∀ᶠ t : ℝ in 𝓝 t₀,
      AEStronglyMeasurable (fun k : ℂ ↦ phaseKernel (-k) z * r t k * ν₁ t z k) volume)
    (hint₀ : Integrable (fun k : ℂ ↦ phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k) volume)
    (hint_term1 : Integrable
      (fun k : ℂ ↦
        phaseKernel (-k) z * (Complex.I * varphiMNV k * r t₀ k * ν₁ t₀ z k)) volume)
    (hint_term2 : Integrable
      (fun k : ℂ ↦ phaseKernel (-k) z * (r t₀ k * ν₁Dot z k)) volume)
    {bound : ℂ → ℝ}
    (hbound : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      ‖phaseKernel (-k) z *
        (Complex.I * varphiMNV k * r t k * ν₁ t z k + r t k * ν₁Dot z k)‖ ≤ bound k)
    (hint_bound : Integrable bound volume)
    (hν₁_deriv : ∀ᵐ k : ℂ ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ : ℝ ↦ ν₁ τ z k) (ν₁Dot z k) t)
    (hν_sol : InverseScatteringSolution (r t₀) z (ν₁ t₀ z) (ν₂ z))
    (hνSharp_sol : DualScatteringSolution (r t₀) (-z) (ν₁Sharp (-z)) (ν₂Sharp (-z)))
    (hν_fp : InverseScatteringFixedPoint (r t₀) z (ν₁ t₀ z) (ν₂ z))
    (hνSharp_fp : DualScatteringFixedPoint (r t₀) z (ν₁Sharp (-z)) (ν₂Sharp (-z)))
    (hdot_res : ∀ k : ℂ,
      ν₁Dot z k - scatteringOp (r t₀) z (ν₁Dot z) k =
        -(Complex.I / 4) * dbarInv (fun w ↦
          phaseKernel w z * starRingEnd ℂ (r t₀ w) *
            (varphiMNV w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
              dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ) w)) k)
    (hint_adj : innerProd (scatteringOpAdj (r t₀) z
      (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k)) (ν₁Dot z) =
      innerProd (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k)
        (scatteringOp (r t₀) z (ν₁Dot z)))
    (hint_comm1 : innerProd
      (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k)
      (dbarInv (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        (varphiMNV w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
          dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ) w))) =
      -innerProd (dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k))
        (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
          (varphiMNV w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w -
            dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ) w)))
    (hint_comm2 : innerProd
      (dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k))
      (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ) w) =
      -innerProd (dbarInv (fun w ↦ phaseKernel (-w) z * r t₀ w *
        dInv (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k) w))
        (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ))
    (hint_sub_comm : Integrable (fun w : ℂ ↦
      starRingEnd ℂ (dInv
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k) w) *
      (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        (varphiMNV w * dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * ν₁ t₀ z ζ) w))) volume)
    (hint_sub_comm2 : Integrable (fun w : ℂ ↦
      starRingEnd ℂ (dInv
        (fun k ↦ phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k) w) *
      (phaseKernel w z * starRingEnd ℂ (r t₀ w) *
        dInv (fun ζ ↦ phaseKernel (-ζ) z * r t₀ ζ * varphiMNV ζ * ν₁ t₀ z ζ) w)) volume)
    (hint_sub_res : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k) *
        ν₁Dot z k) volume)
    (hint_sub_res2 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (scatteringOpAdj (r t₀) z
        (fun w ↦ phaseKernel w z * starRingEnd ℂ (r t₀ w) * ν₁Sharp (-z) w) k) *
        ν₁Dot z k) volume)
    (hint_sub_dot : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (phaseKernel k z * starRingEnd ℂ (r t₀ k) * ν₁Sharp (-z) k) *
        scatteringOp (r t₀) z (ν₁Dot z) k) volume)
    (hint1 : Integrable (fun k : ℂ ↦
      ν₂Sharp (-z) k *
        (varphiMNV k * phaseKernel k z * starRingEnd ℂ (r t₀ k) *
          starRingEnd ℂ (ν₂ z k))) volume)
    (hint2 : Integrable (fun k : ℂ ↦
      starRingEnd ℂ (ν₁Sharp (-z) k) *
        (varphiMNV k * phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k)) volume)
    (hint3 : Integrable (fun k : ℂ ↦
      varphiMNV k * phaseKernel (-k) z * r t₀ k * ν₁ t₀ z k) volume)
    (hint_eta1 : Integrable (fun k : ℂ ↦
      k ^ 3 * etaKernel (r t₀) (ν₁ t₀) ν₂
        (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)) z k) volume)
    (hint_eta2 : Integrable (fun k : ℂ ↦
      k ^ 3 * starRingEnd ℂ (etaKernel (r t₀) (ν₁ t₀) ν₂
        (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)) z k)) volume)
    (hintI1 : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ t₀ z w) k 1) volume)
    (hintI2 : Integrable (fun k : ℂ ↦
      k ^ 3 * TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1) volume)
    (hasy1 : HasAsymptoticExpansion (ν₁ t₀ z) 1 (fun ℓ ↦ nu1Coeff (u t₀) ℓ z))
    (hasy2 : HasAsymptoticExpansion (ν₂ z) 0 (fun ℓ ↦ nu2Coeff (u t₀) ℓ z))
    (hasy1S : HasAsymptoticExpansion (ν₁Sharp (-z)) 1 (fun ℓ ↦ nu1SharpCoeff (u t₀) ℓ z))
    (hasy2S : HasAsymptoticExpansion (ν₂Sharp (-z)) 0 (fun ℓ ↦ nu2SharpCoeff (u t₀) ℓ z)) :
    HasDerivAt (fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z)
      (mNVNonlinearity (u t₀) z -
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ
            (SchwartzMap.wirtingerDerivCLM ℂ (u t₀))) z +
        SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ
            (SchwartzMap.conjWirtingerDerivCLM ℂ (u t₀))) z)) t₀ ∧
    deriv (fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z) t₀ +
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (u t₀))) z +
      SchwartzMap.conjWirtingerDerivCLM ℂ
        (SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ (u t₀))) z) =
      mNVNonlinearity (u t₀) z := by
  have hφ_real : ∀ k : ℂ, starRingEnd ℂ (varphiMNV k) = varphiMNV k := by
    intro k
    have him := varphiMNV_real k
    exact Complex.conj_eq_iff_im.mpr him
  have hderiv := hasDerivAt_evolved_mNV_integral
    (ν₁SharpNeg := fun w ↦ ν₁Sharp (-w)) (ν₂SharpNeg := fun w ↦ ν₂Sharp (-w))
    hφ_real hr_eq hs hmeas hint₀ hint_term1
    hint_term2 hbound hint_bound hν₁_deriv hν_fp hνSharp_fp hdot_res hint_adj hint_comm1
    hint_comm2 hint_sub_comm hint_sub_comm2 hint_sub_res hint_sub_res2 hint_sub_dot
    hint1 hint2 hint3
  have heta : ∀ k : ℂ,
      etaKernel (r t₀) (ν₁ t₀) ν₂
        (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)) z k =
        TauCeti.conjWirtingerDeriv (fun w ↦ ν₂Sharp (-z) w * ν₁ t₀ z w) k 1 :=
    fun k ↦ etaKernel_eq_conjWirtingerDeriv hν_sol hνSharp_sol k
  have hetabar : ∀ k : ℂ,
      starRingEnd ℂ (etaKernel (r t₀) (ν₁ t₀) ν₂
        (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)) z k) =
        TauCeti.conjWirtingerDeriv (fun w ↦ ν₁Sharp (-z) w * ν₂ z w) k 1 :=
    fun k ↦ conj_etaKernel_eq_conjWirtingerDeriv hν_sol hνSharp_sol k
  have hpde := mNV_evolution_from_eta (u := u t₀)
    (η := etaKernel (r t₀) (ν₁ t₀) ν₂ (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)))
    heta hetabar hint_eta1 hint_eta2
    hν_sol.1 hν_sol.2.1 hνSharp_sol.1 hνSharp_sol.2.1
    hintI1 hintI2 hasy1 hasy2 hasy1S hasy2S
  have heq_rhs :
      (2 * Complex.I / (Real.pi : ℂ)) *
        ∫ k : ℂ, varphiMNV k *
          etaKernel (r t₀) (ν₁ t₀) ν₂ (fun w ↦ ν₁Sharp (-w)) (fun w ↦ ν₂Sharp (-w)) z k =
      mNVNonlinearity (u t₀) z -
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ
            (SchwartzMap.wirtingerDerivCLM ℂ (u t₀))) z +
        SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ
            (SchwartzMap.conjWirtingerDerivCLM ℂ (u t₀))) z) := by
    linear_combination hpde
  have hd : HasDerivAt (fun t : ℝ ↦ inverseScatteringTransform (r t) (ν₁ t) z)
      (mNVNonlinearity (u t₀) z -
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ
            (SchwartzMap.wirtingerDerivCLM ℂ (u t₀))) z +
        SchwartzMap.conjWirtingerDerivCLM ℂ
          (SchwartzMap.conjWirtingerDerivCLM ℂ
            (SchwartzMap.conjWirtingerDerivCLM ℂ (u t₀))) z)) t₀ := by
    rwa [heq_rhs] at hderiv
  refine ⟨hd, ?_⟩
  rw [hd.deriv, sub_add_cancel]

/-! ### Non-Vacuity & Source Erratum Verification (`\eqref{nu.23}`) -/

public section

/-- The formula for $\nu_{2,3}$ as printed in `arXiv:2511.20579v1`, Appendix A.1,
eq. `\eqref{nu.23}` (lines 893–940 of `main.tex`), which writes $u$ instead of $\overline{u}$ in
three places (cf. Section 4.1.2 eq. `\eqref{I2.expand.1}`). -/
@[expose] noncomputable def nu2ThreePrinted (u : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  (128 : ℂ)⁻¹ * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ
    (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
    (modSqSchwartz u)) z -
  (32 : ℂ)⁻¹ * (starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
    (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)))) z +
    starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ
      (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
      (modSqSchwartz u)) z +
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
      (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
      (SchwartzMap.conjSchwartz u)) z) +
  (8 : ℂ)⁻¹ * (u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
    (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z +
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u)) z +
    SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
      (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
      (SchwartzMap.conjSchwartz u)) z) -
  (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
    (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z

end

/-- Defining formula for `nu2ThreePrinted`. -/
public theorem nu2ThreePrinted_apply (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2ThreePrinted u z =
      (128 : ℂ)⁻¹ * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z -
      (32 : ℂ)⁻¹ * (starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (SchwartzMap.conjSchwartz u)))) z +
        starRingEnd ℂ (u z) * dbarInv (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (modSqSchwartz u)) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
          (SchwartzMap.conjSchwartz u)) z) +
      (8 : ℂ)⁻¹ * (u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u)) z +
        SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.smulLeftCLM ℂ
          (dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))))
          (SchwartzMap.conjSchwartz u)) z) -
      (2 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) z :=
  rfl

/-- Exact discrepancy between `\eqref{nu.23}` as printed (`nu2ThreePrinted`) and the true
coefficient `nu2Coeff u 3` derived from `\eqref{nu2.recur}` and `\eqref{nu1.recur}`. -/
public theorem nu2ThreePrinted_sub_nu2Coeff_three (u : 𝓢(ℂ, ℂ)) (z : ℂ) :
    nu2ThreePrinted u z - nu2Coeff u 3 z =
      (128 : ℂ)⁻¹ * (u z - starRingEnd ℂ (u z)) * dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (modSqSchwartz u)))
        (modSqSchwartz u)) z +
      (8 : ℂ)⁻¹ * (u z - starRingEnd ℂ (u z)) * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z +
      (8 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u))
          (u - SchwartzMap.conjSchwartz u))) z := by
  rw [nu2_three_eq]
  dsimp only [nu2ThreePrinted]
  have hsub :
      SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) (u - SchwartzMap.conjSchwartz u) =
        SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u)) u -
          SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz u))
            (SchwartzMap.conjSchwartz u) := by
    ext w
    simp [SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _)]
  rw [hsub, map_sub, map_sub, sub_apply]
  ring

/-- Counterexample on a non-zero smooth compactly supported Schwartz potential
$u \in \mathcal{S}(\mathbb{C})$ demonstrating that `\eqref{nu.23}` as printed in
`arXiv:2511.20579v1` differs from `nu2Coeff u 3`. -/
public theorem errata_nu23_counterexample :
    ∃ u : 𝓢(ℂ, ℂ), nu2ThreePrinted u ≠ nu2Coeff u 3 := by
  let φ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u₀ : 𝓢(ℂ, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hu₀ : ∀ w : ℂ, u₀ w = (φ w : ℂ) := fun _ ↦ rfl
  let u : 𝓢(ℂ, ℂ) := Complex.I • u₀
  have hu_conj : SchwartzMap.conjSchwartz u = -u := by
    ext w
    rw [SchwartzMap.conjSchwartz_apply, neg_apply]
    simp only [u, smul_apply, smul_eq_mul, hu₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  let J0 : ℂ → ℂ := dbarInv (modSqSchwartz u)
  let M1 : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ J0 (modSqSchwartz u)
  let J1 : ℂ → ℂ := dbarInv M1
  let M2 : 𝓢(ℂ, ℂ) := SchwartzMap.smulLeftCLM ℂ J1 (modSqSchwartz u)
  let J2 : ℂ → ℂ := dbarInv M2
  let T7 : ℂ → ℂ := fun z ↦ (64 : ℂ)⁻¹ * u z * J2 z
  let T3 : ℂ → ℂ := fun z ↦
    (4 : ℂ)⁻¹ * u z * dbarInv (SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
      (SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)))) z +
    (4 : ℂ)⁻¹ * SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.wirtingerDerivCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ J0 u)) z
  have hscale : ∀ (c : ℝ) (z : ℂ),
      nu2ThreePrinted ((c : ℂ) • u) z - nu2Coeff ((c : ℂ) • u) 3 z =
        (c : ℂ) ^ 7 * T7 z + (c : ℂ) ^ 3 * T3 z := by
    intro c z
    let uc : 𝓢(ℂ, ℂ) := (c : ℂ) • u
    have hsmul_apply : ∀ (α : ℂ) (f : 𝓢(ℂ, ℂ)) (w : ℂ), (α • f) w = α * f w := fun _ _ _ ↦ rfl
    have huc_apply : ∀ w : ℂ, uc w = (c : ℂ) * u w := fun _ ↦ rfl
    have huc_conj : SchwartzMap.conjSchwartz uc = -uc := by
      ext w
      have hw := congrFun (congrArg DFunLike.coe hu_conj) w
      simp only [SchwartzMap.conjSchwartz_apply, neg_apply] at hw ⊢
      rw [huc_apply, map_mul, Complex.conj_ofReal, hw]
      ring
    have huc_diff : ∀ w : ℂ, uc w - starRingEnd ℂ (uc w) = 2 * (c : ℂ) * u w := by
      intro w
      have hw := congrFun (congrArg DFunLike.coe huc_conj) w
      simp only [SchwartzMap.conjSchwartz_apply, neg_apply] at hw
      rw [hw, huc_apply]
      ring
    have huc_sub_conj : uc - SchwartzMap.conjSchwartz uc = (2 * (c : ℂ)) • u := by
      rw [huc_conj]
      ext w
      rw [sub_apply, neg_apply, hsmul_apply (2 * (c : ℂ)) u w, huc_apply]
      ring
    have hmod_uc : modSqSchwartz uc = ((c : ℂ) ^ 2) • modSqSchwartz u := by
      ext w
      have hw := congrFun (congrArg DFunLike.coe huc_conj) w
      have hw_u := congrFun (congrArg DFunLike.coe hu_conj) w
      simp only [SchwartzMap.conjSchwartz_apply, neg_apply] at hw hw_u
      rw [modSqS_apply, hw, huc_apply, hsmul_apply ((c : ℂ) ^ 2) (modSqSchwartz u) w,
        modSqS_apply, hw_u]
      ring
    have hJ0_uc : dbarInv (modSqSchwartz uc) = fun w ↦ (c : ℂ) ^ 2 * J0 w := by
      funext w
      rw [hmod_uc]
      exact dbarInv_const_mul' ((c : ℂ) ^ 2) (modSqSchwartz u) w
    have hM1_uc : SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz uc)) (modSqSchwartz uc) =
        ((c : ℂ) ^ 4) • M1 := by
      have htg0 : (fun w ↦ (c : ℂ) ^ 2 * J0 w).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const ((c : ℂ) ^ 2)).mul (dbarInv_tg _)
      ext w
      rw [hJ0_uc, hmod_uc, SchwartzMap.smulLeftCLM_apply_apply htg0,
        hsmul_apply ((c : ℂ) ^ 2) (modSqSchwartz u) w, hsmul_apply ((c : ℂ) ^ 4) M1 w]
      dsimp only [M1]
      rw [SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _), smul_eq_mul]
      ring
    have hJ1_uc :
        dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz uc)) (modSqSchwartz uc)) =
          fun w ↦ (c : ℂ) ^ 4 * J1 w := by
      funext w
      rw [hM1_uc]
      exact dbarInv_const_mul' ((c : ℂ) ^ 4) M1 w
    have hM2_uc : SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz uc)) (modSqSchwartz uc)))
        (modSqSchwartz uc) = ((c : ℂ) ^ 6) • M2 := by
      have htg1 : (fun w ↦ (c : ℂ) ^ 4 * J1 w).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const ((c : ℂ) ^ 4)).mul (dbarInv_tg _)
      ext w
      rw [hJ1_uc, hmod_uc, SchwartzMap.smulLeftCLM_apply_apply htg1,
        hsmul_apply ((c : ℂ) ^ 2) (modSqSchwartz u) w, hsmul_apply ((c : ℂ) ^ 6) M2 w]
      dsimp only [M2]
      rw [SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _), smul_eq_mul]
      ring
    have hJ2_uc : dbarInv (SchwartzMap.smulLeftCLM ℂ
        (dbarInv (SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz uc)) (modSqSchwartz uc)))
        (modSqSchwartz uc)) z = (c : ℂ) ^ 6 * J2 z := by
      rw [hM2_uc]
      exact dbarInv_const_mul' ((c : ℂ) ^ 6) M2 z
    have hd2_uc : SchwartzMap.wirtingerDerivCLM ℂ
        (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz uc)) =
        (c : ℂ) • SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u)) := by
      rw [huc_conj, hu_conj]
      ext w
      simp only [uc, neg_apply, map_neg, map_smul, hsmul_apply]
      ring
    have hcub_uc : SchwartzMap.smulLeftCLM ℂ (uc : ℂ → ℂ)
        (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz uc))) =
        ((c : ℂ) ^ 2) • SchwartzMap.smulLeftCLM ℂ (u : ℂ → ℂ)
          (SchwartzMap.wirtingerDerivCLM ℂ
            (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) := by
      ext w
      rw [hd2_uc, SchwartzMap.smulLeftCLM_apply_apply uc.hasTemperateGrowth,
        hsmul_apply ((c : ℂ) ^ 2) _ w,
        hsmul_apply (c : ℂ) (SchwartzMap.wirtingerDerivCLM ℂ
          (SchwartzMap.wirtingerDerivCLM ℂ (SchwartzMap.conjSchwartz u))) w,
        huc_apply, SchwartzMap.smulLeftCLM_apply_apply u.hasTemperateGrowth, smul_eq_mul]
      ring
    have hlin_uc : SchwartzMap.smulLeftCLM ℂ (dbarInv (modSqSchwartz uc))
        (uc - SchwartzMap.conjSchwartz uc) =
        (2 * (c : ℂ) ^ 3) • SchwartzMap.smulLeftCLM ℂ J0 u := by
      have htg : (fun w ↦ (c : ℂ) ^ 2 * J0 w).HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const ((c : ℂ) ^ 2)).mul (dbarInv_tg _)
      ext w
      rw [hJ0_uc, huc_sub_conj, SchwartzMap.smulLeftCLM_apply_apply htg,
        hsmul_apply (2 * (c : ℂ) ^ 3) _ w, hsmul_apply (2 * (c : ℂ)) u w,
        SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _), smul_eq_mul]
      ring
    rw [nu2ThreePrinted_sub_nu2Coeff_three, huc_diff, hJ2_uc, hcub_uc, hlin_uc,
      dbarInv_smul_schwartz ((c : ℂ) ^ 2), map_smul, map_smul,
      hsmul_apply (2 * (c : ℂ) ^ 3) _ z]
    dsimp only [T7, T3, smul_eq_mul]
    ring
  by_contra hall
  push Not at hall
  have hT7_zero : ∀ z : ℂ, T7 z = 0 := by
    intro z
    have h_at_1 : nu2ThreePrinted (((1 : ℝ) : ℂ) • u) z -
        nu2Coeff (((1 : ℝ) : ℂ) • u) 3 z = 0 := by
      rw [hall]
      ring
    have h_at_2 : nu2ThreePrinted (((2 : ℝ) : ℂ) • u) z -
        nu2Coeff (((2 : ℝ) : ℂ) • u) 3 z = 0 := by
      rw [hall]
      ring
    rw [hscale 1 z] at h_at_1
    rw [hscale 2 z] at h_at_2
    norm_num at h_at_1 h_at_2
    linear_combination (120 : ℂ)⁻¹ * h_at_2 - (15 : ℂ)⁻¹ * h_at_1
  have hball_u : ∀ z ∈ ball (0 : ℂ) 1, u z = Complex.I := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hφ1 : φ z = 1 := φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le)
    simp only [u, smul_apply, smul_eq_mul, hu₀, hφ1, Complex.ofReal_one, mul_one]
  have hball_mod : ∀ z ∈ ball (0 : ℂ) 1, modSqSchwartz u z = 1 := by
    intro z hz
    rw [modSqS_apply, hball_u z hz, Complex.conj_I]
    calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by simp [Complex.I_sq]
  have hJ2_ball : ∀ z ∈ ball (0 : ℂ) 1, J2 z = 0 := by
    intro z hz
    have h0 := hT7_zero z
    dsimp only [T7] at h0
    rw [hball_u z hz] at h0
    have hne : (64 : ℂ)⁻¹ * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hJ1_ball : ∀ z ∈ ball (0 : ℂ) 1, J1 z = 0 := by
    intro z hz
    have hev : J2 =ᶠ[𝓝 z] fun _ : ℂ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hJ2_ball w hw
    have hd : TauCeti.conjWirtingerDeriv J2 z 1 = 0 := by
      rw [hev.conjWirtingerDeriv_eq]
      simp only [DifferentiableAt.conjWirtingerDeriv_eq_zero (differentiableAt_const (0 : ℂ)),
        zero_apply]
    have hd_eq : TauCeti.conjWirtingerDeriv J2 z 1 = modSqSchwartz u z * J1 z := by
      dsimp only [J2, M2]
      rw [dbar_dbarInv, SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _), smul_eq_mul, mul_comm]
    rw [hd_eq, hball_mod z hz, one_mul] at hd
    exact hd
  have hJ0_ball : ∀ z ∈ ball (0 : ℂ) 1, J0 z = 0 := by
    intro z hz
    have hev : J1 =ᶠ[𝓝 z] fun _ : ℂ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hJ1_ball w hw
    have hd : TauCeti.conjWirtingerDeriv J1 z 1 = 0 := by
      rw [hev.conjWirtingerDeriv_eq]
      simp only [DifferentiableAt.conjWirtingerDeriv_eq_zero (differentiableAt_const (0 : ℂ)),
        zero_apply]
    have hd_eq : TauCeti.conjWirtingerDeriv J1 z 1 = modSqSchwartz u z * J0 z := by
      dsimp only [J1, M1]
      rw [dbar_dbarInv, SchwartzMap.smulLeftCLM_apply_apply (dbarInv_tg _), smul_eq_mul, mul_comm]
    rw [hd_eq, hball_mod z hz, one_mul] at hd
    exact hd
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hev0 : J0 =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
    exact hJ0_ball w hw
  have hd0 : TauCeti.conjWirtingerDeriv J0 0 1 = 0 := by
    rw [hev0.conjWirtingerDeriv_eq]
    simp only [DifferentiableAt.conjWirtingerDeriv_eq_zero (differentiableAt_const (0 : ℂ)),
      zero_apply]
  have hd0_eq : TauCeti.conjWirtingerDeriv J0 0 1 = modSqSchwartz u 0 := by
    dsimp only [J0]
    rw [dbar_dbarInv]
  rw [hd0_eq, hball_mod 0 h0_mem] at hd0
  exact one_ne_zero hd0

end Papers.arxiv_2511_20579
