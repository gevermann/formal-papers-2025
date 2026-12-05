module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.ModularRep
public import Papers.arxiv_2508_12537.ChiFunction
public import Papers.arxiv_2508_12537.SpecialFunctions
public import Papers.arxiv_2508_12537.VForm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of Modular Representations and Co-product Parameters (Sections 6.2–6.3)

Formalization of Sections 6.2 and 6.3 of Sergey Sergeev, *On algebraic structures underlying
the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- Prefactor $G(x)$ (`modG`, eq. `MG`) and wave-function $\Psi(\sigma, x)$ (`modPsi`, eq. `MPsi`),
  with evenness $\Psi(\sigma, -x) = \Psi(\sigma, x)$ and strong-coupling reality.
- Matrix elements $\langle \sigma | x \rangle$, $\langle x | \sigma \rangle$ (`modMatElem`,
  `modDualMatElem`, eq. `Bsol`), normalisation constant $N$ (`modNormN`, eq. 6.13).
- Proposition 6.1 (`prop9.1`): $\mathcal{K}_0$ / $\overline{\mathcal{K}}_0$ eigenvalue equations
  (`Bev`, eq. 6.14), $\mathcal{E}^\pm$ and dual intertwining with `MF`, pole cancellation on
  the theta zero lattice $x = i(b m + b^{-1} n)$ via eq. (6.15), and second-order zeros at
  $\sigma = i(b - b^{-1}) n$ (eq. 6.16).
- Case-1 source discrepancy in eq. (6.7) (`MV`): using $1 / S(x)$ instead of
  $1 / (2 \sinh(\pi b x))$ violates $\mathcal{E}^+\mathcal{E}^- = 1 - q^{-1}\mathcal{K}
  \mathcal{K}'$ (`errata_eq_6_7_counterexample`), whereas `modRepMV` uses $2 \sinh(\pi b x)$.
- Section 6.3 co-product parameters $(A, B, \varepsilon) = (1, -1, -1)$ (`mod_coprod_vBarReq`).
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti GenQOscillator

/-! ### Section 6.2: Prefactor $G(x)$, Kernel $\Psi(\sigma, x)$, and Matrix Elements -/

section ModularPsi

/-- Modular prefactor $G(x) = \exp(-i\pi/8 + i\pi x^2/2) / (b^{1/2} q^{1/4} \mathsf{H}(u; q))$
(Section 6.2, eq. `MG`). -/
noncomputable def modG (b x : ℂ) : ℂ :=
  exp (-I * Real.pi / 8 + I * Real.pi * x ^ 2 / 2) /
    (b ^ (1 / 2 : ℂ) * modQQtr b * thetaH (modQ b) (modU b x))

theorem modG_def (b x : ℂ) :
    modG b x = exp (-I * Real.pi / 8 + I * Real.pi * x ^ 2 / 2) /
      (b ^ (1 / 2 : ℂ) * modQQtr b * thetaH (modQ b) (modU b x)) := by rfl

/-- Unnormalized numerator of $\Psi(\sigma, x)$:
$e^{i\pi\sigma x} \overline{\chi(1/u)}\chi(u) - e^{-i\pi\sigma x}\overline{\chi(u)}\chi(1/u)$. -/
noncomputable def modPsiNum (b σ x : ℂ) : ℂ :=
  exp (I * Real.pi * σ * x) *
      chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ) *
      chiFn (modQ b) (modU b x) (modZ b σ) -
    exp (-I * Real.pi * σ * x) *
      chiFn (modQBar b) (modUBar b x) (modZBar b σ) *
      chiFn (modQ b) (modU b x)⁻¹ (modZ b σ)

theorem modPsiNum_def (b σ x : ℂ) :
    modPsiNum b σ x =
      exp (I * Real.pi * σ * x) *
          chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ) *
          chiFn (modQ b) (modU b x) (modZ b σ) -
        exp (-I * Real.pi * σ * x) *
          chiFn (modQBar b) (modUBar b x) (modZBar b σ) *
          chiFn (modQ b) (modU b x)⁻¹ (modZ b σ) := by rfl

/-- Transition kernel $\Psi(\sigma, x) = G(x) (e^{i\pi\sigma x}\overline{\chi(1/u)}\chi(u) -
e^{-i\pi\sigma x}\overline{\chi(u)}\chi(1/u))$ (Section 6.2, eq. `MPsi`). -/
noncomputable def modPsi (b σ x : ℂ) : ℂ :=
  modG b x * modPsiNum b σ x

theorem modPsi_def (b σ x : ℂ) : modPsi b σ x = modG b x * modPsiNum b σ x := by rfl

/-- Normalisation constant $N = 2 / ((q\overline{q})^{1/4} (q^2; q^2)_\infty
(\overline{q}^2; \overline{q}^2)_\infty)$ (Section 6.2, eq. 6.13). -/
noncomputable def modNormN (b : ℂ) : ℂ :=
  2 / (modQQtr b * modQBarQtr b *
    qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) *
    qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2))

theorem modNormN_def (b : ℂ) :
    modNormN b = 2 / (modQQtr b * modQBarQtr b *
      qPochhammerInf (modQ b ^ 2) (modQ b ^ 2) *
      qPochhammerInf (modQBar b ^ 2) (modQBar b ^ 2)) := by rfl

/-- Transition matrix element $\langle \sigma | x \rangle = e^{2\pi i(\lambda - \mu)\sigma}
\Psi(\sigma, x)$ (Section 6.2, eq. `Bsol`). -/
noncomputable def modMatElem (b lam mu σ x : ℂ) : ℂ :=
  exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ x

theorem modMatElem_def (b lam mu σ x : ℂ) :
    modMatElem b lam mu σ x = exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ x := by rfl

/-- Dual transition matrix element $\langle x | \sigma \rangle = N^{-1} e^{2\pi i(\mu-\lambda)
\sigma} \Psi(\sigma, x)$ (Section 6.2, eq. `Bsol`). -/
noncomputable def modDualMatElem (b lam mu x σ : ℂ) : ℂ :=
  (modNormN b)⁻¹ * exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ x

theorem modDualMatElem_def (b lam mu x σ : ℂ) :
    modDualMatElem b lam mu x σ =
      (modNormN b)⁻¹ * exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ x := by rfl

theorem modNormN_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) : modNormN b ≠ 0 := by
  have hq : ‖modQ b ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (modQ b), norm_modQ_lt_one hbre hbim]
  have hqb : ‖modQBar b ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (modQBar b), norm_modQBar_lt_one hbre hbim]
  exact div_ne_zero two_ne_zero
    (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (modQQtr_ne_zero b) (modQBarQtr_ne_zero b))
        (qPochhammerInf_ne_zero_of_norm_lt_one hq hq))
      (qPochhammerInf_ne_zero_of_norm_lt_one hqb hqb))

theorem chiFn_neg_u (q u z : ℂ) : chiFn q (-u) z = chiFn q u z := by
  simp only [chiFn_def, chiTerm_def]
  refine tsum_congr fun n => ?_
  have hpow : (-u) ^ (2 * n) = u ^ (2 * n) := by rw [pow_mul, neg_sq, ← pow_mul]
  rw [hpow]

private lemma star_chiFn {q u z : ℂ} (hq : ‖q‖ < 1) :
    star (chiFn q u z) = chiFn (star q) (star u) (star z) := by
  simp only [chiFn_def]
  have hs : Summable (chiTerm q u z) := summable_chiTerm hq
  have hstar : HasSum (fun n => star (chiTerm q u z n)) (star (∑' n, chiTerm q u z n)) := by
    have h1 := continuous_star.continuousAt.tendsto.comp hs.hasSum
    have hfun : (star ∘ fun s : Finset ℕ => ∑ b ∈ s, chiTerm q u z b) =
        fun s : Finset ℕ => ∑ b ∈ s, star (chiTerm q u z b) := by
      ext s; exact map_sum (starRingEnd ℂ) _ s
    simpa only [HasSum, hfun] using h1
  rw [← hstar.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [chiTerm_def, star_mul, star_div₀, star_pow, star_neg, star_one,
    TauCeti.star_qPochhammer]
  ring

private lemma mod_star_exp (z : ℂ) : star (exp z) = exp (star z) :=
  (exp_conj z).symm

private lemma modG_shift_helper {a₁ a₂ d₁ c_num c_den h₁ h₂ : ℂ}
    (hden0 : d₁ ≠ 0) (hc0 : c_den ≠ 0) (hnum : a₂ = c_num * a₁) (hh : h₂ = c_den * h₁) :
    a₂ / (d₁ * h₂) = (c_num / c_den) * (a₁ / (d₁ * h₁)) := by
  by_cases hh1 : h₁ = 0
  · subst hh1; simp [hh, hnum]
  · rw [hnum, hh]; field_simp [hden0, hc0, hh1]

/-- Reflection $\modG b (-x) = -\modG b x$. -/
theorem modG_neg_x {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    modG b (-x) = -modG b x := by
  rw [modG_def, modG_def, neg_sq, modU_neg,
    thetaH_inv (norm_modQ_lt_one hbre hbim) (modU_ne_zero b x), mul_neg, div_neg]

/-- Reflection $\modPsiNum b \sigma (-x) = -\modPsiNum b \sigma x$. -/
theorem modPsiNum_neg_x (b σ x : ℂ) : modPsiNum b σ (-x) = -modPsiNum b σ x := by
  simp only [modPsiNum_def, modUBar_neg, modU_neg, inv_inv, mul_neg]
  ring

/-- Evenness $\Psi(\sigma, -x) = \Psi(\sigma, x)$. -/
theorem modPsi_neg_x {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modPsi b σ (-x) = modPsi b σ x := by
  rw [modPsi_def, modG_neg_x hbre hbim, modPsiNum_neg_x, neg_mul_neg, ← modPsi_def]

/-- Shift law for $G(x + ib)$. -/
theorem modG_add_I_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    modG b (x + I * b) = -modQHalf b * modU b x * modG b x := by
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hbase : b ^ (1 / 2 : ℂ) * modQQtr b ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hb0)) (modQQtr_ne_zero b)
  have hnum : exp (-I * Real.pi / 8 + I * Real.pi * (x + I * b) ^ 2 / 2) =
      ((modU b x)⁻¹ * (modQHalf b)⁻¹) *
        exp (-I * Real.pi / 8 + I * Real.pi * x ^ 2 / 2) := by
    rw [modU_def, modQHalf_def, ← exp_neg, ← exp_neg, ← exp_add, ← exp_add]
    congr 1; ring_nf; simp only [I_sq, I_pow_three]; ring
  have hH : thetaH (modQ b) (modU b (x + I * b)) =
      (-(modQ b)⁻¹ * (modU b x)⁻¹ ^ 2) * thetaH (modQ b) (modU b x) := by
    rw [modU_add_I_mul,
      thetaH_mul_q (norm_modQ_lt_one hbre hbim) (modQ_ne_zero b) (modU_ne_zero b x)]
  have hc0 : -(modQ b)⁻¹ * (modU b x)⁻¹ ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (modQ_ne_zero b)))
      (pow_ne_zero 2 (inv_ne_zero (modU_ne_zero b x)))
  rw [modG_def, modG_def, modG_shift_helper hbase hc0 hnum hH, ← modQHalf_sq b]
  field_simp [modQHalf_ne_zero b, modU_ne_zero b x]

/-- Shift law for $G(x - ib)$. -/
theorem modG_sub_I_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (x : ℂ) :
    modG b (x - I * b) = -modQHalf b * (modU b x)⁻¹ * modG b x := by
  have h := modG_add_I_mul hbre hbim (x - I * b)
  rw [sub_add_cancel, modU_sub_I_mul] at h
  set Gsub := modG b (x - I * b)
  rw [h, ← modQHalf_sq b]
  field_simp [modQHalf_ne_zero b, modU_ne_zero b x]

/-- Shift law for $G(x + ib^{-1})$. -/
theorem modG_add_I_div {b : ℂ} (hbre : 0 < b.re) (x : ℂ) :
    modG b (x + I * b⁻¹) = -modQBarHalf b * (modUBar b x)⁻¹ * modG b x := by
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hbase : b ^ (1 / 2 : ℂ) * modQQtr b ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hb0)) (modQQtr_ne_zero b)
  have hnum : exp (-I * Real.pi / 8 + I * Real.pi * (x + I * b⁻¹) ^ 2 / 2) =
      ((modUBar b x)⁻¹ * modQBarHalf b) *
        exp (-I * Real.pi / 8 + I * Real.pi * x ^ 2 / 2) := by
    rw [modUBar_def, modQBarHalf_def, ← exp_neg, ← exp_add, ← exp_add]
    congr 1; field_simp [hb0]; ring_nf; simp only [I_sq, I_pow_three]; ring
  have hH : thetaH (modQ b) (modU b (x + I * b⁻¹)) =
      (-1 : ℂ) * thetaH (modQ b) (modU b x) := by
    rw [modU_add_I_div hb0, thetaH_neg]; ring
  rw [modG_def, modG_def, modG_shift_helper hbase (by norm_num) hnum hH]
  ring

/-- Shift law for $G(x - ib^{-1})$. -/
theorem modG_sub_I_div {b : ℂ} (hbre : 0 < b.re) (x : ℂ) :
    modG b (x - I * b⁻¹) = -modQBarHalf b * modUBar b x * modG b x := by
  have h := modG_add_I_div hbre (x - I * b⁻¹)
  rw [sub_add_cancel, modUBar_sub_I_div] at h
  set Gsub := modG b (x - I * b⁻¹)
  rw [h, ← modQBarHalf_sq b]
  field_simp [modQBarHalf_ne_zero b, modUBar_ne_zero b x]

private lemma cpow_half_strongCoupling {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    (exp (I * θ)) ^ (1 / 2 : ℂ) = exp (I * θ / 2) := by
  have hne : exp (I * (θ : ℂ)) ≠ 0 := exp_ne_zero _
  have him1 : -Real.pi < (I * (θ : ℂ)).im := by simp; linarith [Real.pi_pos]
  have him2 : (I * (θ : ℂ)).im ≤ Real.pi := by simp; linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero hne, log_exp him1 him2]; congr 1; ring

/-- Reality of $\Psi(\sigma, x)$ in the strong-coupling regime $b = e^{i\theta}$
($0 < \theta < \pi / 2$, $\sigma, x \in \mathbb{R}$, Prop. 6.1). -/
theorem star_modPsi_strongCoupling {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2)
    (σ x : ℝ) :
    star (modPsi (exp (I * θ)) σ x) = modPsi (exp (I * θ)) σ x := by
  set b : ℂ := exp (I * θ)
  have hbre : 0 < b.re := strongCoupling_re_pos hθ0 hθpi
  have hbim : 0 < b.im := strongCoupling_im_pos hθ0 hθpi
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hstarb : star b = b⁻¹ := star_strongCoupling_b θ
  have hq0 : star (modQ b) = modQBar b := star_modQ_strongCoupling θ
  have hqb0 : star (modQBar b) = modQ b := by rw [← hq0, star_star]
  have hu0 : star (modU b x) = modUBar b x := star_modU_strongCoupling θ x
  have hub0 : star (modUBar b x) = modU b x := by rw [← hu0, star_star]
  have hz0 : star (modZ b σ) = modZBar b σ := star_modZ_strongCoupling θ σ
  have hzb0 : star (modZBar b σ) = modZ b σ := by rw [← hz0, star_star]
  have htheta : star (thetaH (modQ b) (modU b x)) = thetaH (modQBar b) (modUBar b x) := by
    have hq2 : ‖modQ b ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (modQ b), hq]
    simp only [thetaH_def, star_mul, star_inv₀, star_pow, hq0, hu0,
      TauCeti.star_qPochhammerInf hq2]
    ring
  have hGstar : star (modG b x) = -modG b x := by
    have hjac := thetaH_jacobi_transform hbre hbim x
    dsimp only at hjac
    rw [← modQ_def, ← modQBar_def, ← modU_def, ← modUBar_def, ← modQQtr_def,
      ← modQBarQtr_def] at hjac
    have hnum_star : star (exp (-I * Real.pi / 8 + I * Real.pi * (x : ℂ) ^ 2 / 2)) =
        exp (I * Real.pi / 8 - I * Real.pi * (x : ℂ) ^ 2 / 2) := by
      rw [mod_star_exp]; congr 1; simp; ring
    have hqqtr_star : star (modQQtr b) = modQBarQtr b := star_modQQtr_strongCoupling θ
    have hb_half_star : star (b ^ (1 / 2 : ℂ)) = exp (-I * θ / 2) := by
      rw [cpow_half_strongCoupling hθ0 hθpi, mod_star_exp]; congr 1; simp
    rw [modG_def, star_div₀, star_mul, star_mul, hnum_star, hb_half_star, hqqtr_star, htheta]
    by_cases hH : thetaH (modQ b) (modU b x) = 0
    · have hHb : thetaH (modQBar b) (modUBar b x) = 0 := by
        simpa [hH] using congrArg star htheta.symm
      rw [hH, hHb]; simp
    · have hb0 : b ≠ 0 := exp_ne_zero _
      have hratio : modQBarQtr b * thetaH (modQBar b) (modUBar b x) =
          (exp (-3 * Real.pi * I / 4 - I * Real.pi * (x : ℂ) ^ 2) * b) *
            (modQQtr b * thetaH (modQ b) (modU b x)) := by
        rw [hjac]
        have he1 : exp (-3 * Real.pi * I / 4 - I * Real.pi * (x : ℂ) ^ 2) *
            exp (3 * Real.pi * I / 4 + I * Real.pi * (x : ℂ) ^ 2) = 1 := by
          rw [← exp_add,
            show (-3 * Real.pi * I / 4 - I * Real.pi * (x : ℂ) ^ 2) +
              (3 * Real.pi * I / 4 + I * Real.pi * (x : ℂ) ^ 2) = 0 by ring,
            exp_zero]
        calc modQBarQtr b * thetaH (modQBar b) (modUBar b x)
            = (exp (-3 * Real.pi * I / 4 - I * Real.pi * (x : ℂ) ^ 2) *
                exp (3 * Real.pi * I / 4 + I * Real.pi * (x : ℂ) ^ 2)) * (b * b⁻¹) *
                (modQBarQtr b * thetaH (modQBar b) (modUBar b x)) := by
              rw [he1, mul_inv_cancel₀ hb0, mul_one, one_mul]
          _ = _ := by ring
      rw [show thetaH (modQBar b) (modUBar b x) * (modQBarQtr b * exp (-I * θ / 2)) =
          exp (-I * θ / 2) * (modQBarQtr b * thetaH (modQBar b) (modUBar b x)) by ring,
        hratio, cpow_half_strongCoupling hθ0 hθpi]
      have hphase : exp (I * Real.pi / 8 - I * Real.pi * (x : ℂ) ^ 2 / 2) =
          -(exp (-I * θ / 2) * (exp (-3 * Real.pi * I / 4 - I * Real.pi * (x : ℂ) ^ 2) * b) /
            exp (I * θ / 2) * exp (-I * Real.pi / 8 + I * Real.pi * (x : ℂ) ^ 2 / 2)) := by
        dsimp only [b]
        rw [neg_eq_neg_one_mul, ← exp_pi_mul_I]
        simp only [div_eq_mul_inv, ← exp_neg, ← exp_add]
        congr 1; ring
      rw [hphase]
      field_simp [exp_ne_zero _, modQQtr_ne_zero b, hH]
  have hNumStar : star (modPsiNum b σ x) = -modPsiNum b σ x := by
    have hexp_star : star (exp (I * Real.pi * (σ : ℂ) * x)) =
        exp (-I * Real.pi * (σ : ℂ) * x) := by
      rw [mod_star_exp]; congr 1; simp
    have hexp_neg_star : star (exp (-I * Real.pi * (σ : ℂ) * x)) =
        exp (I * Real.pi * (σ : ℂ) * x) := by
      rw [mod_star_exp]; congr 1; simp
    simp only [modPsiNum_def, star_sub, star_mul, star_inv₀, hexp_star, hexp_neg_star,
      star_chiFn hqb, star_chiFn hq, hq0, hqb0, hu0, hub0, hz0, hzb0]
    ring
  rw [modPsi_def, star_mul, hGstar, hNumStar, neg_mul_neg, mul_comm]

end ModularPsi

/-! ### Proposition 6.1 (`Bev`), Intertwining with `MF`, Pole Cancellation, and Zeros -/

section Prop61

theorem modMatElem_neg_x {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (lam mu σ x : ℂ) :
    modMatElem b lam mu σ (-x) = modMatElem b lam mu σ x := by
  rw [modMatElem_def, modPsi_neg_x hbre hbim, ← modMatElem_def]

theorem modDualMatElem_neg_x {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (lam mu x σ : ℂ) :
    modDualMatElem b lam mu (-x) σ = modDualMatElem b lam mu x σ := by
  rw [modDualMatElem_def, modPsi_neg_x hbre hbim, ← modDualMatElem_def]

private lemma modZ_add_I_div {b : ℂ} (hb : b ≠ 0) (σ : ℂ) :
    modZ b (σ + I * b⁻¹) = modZ b σ := by
  rw [modZ_def, modZ_def, show -2 * Real.pi * b * (σ + I * b⁻¹) =
    -2 * Real.pi * b * σ + -(2 * Real.pi * I) by field_simp [hb]; ring,
    exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]

private lemma modZ_sub_I_div {b : ℂ} (hb : b ≠ 0) (σ : ℂ) :
    modZ b (σ - I * b⁻¹) = modZ b σ := by
  have h := modZ_add_I_div hb (σ - I * b⁻¹)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma modZ_mul_exp (b σ : ℂ) :
    modZ b σ * exp (Real.pi * b * σ) = (exp (Real.pi * b * σ))⁻¹ := by
  rw [modZ_def, ← exp_neg, ← exp_add]
  congr 1; ring

private lemma modZBar_mul_exp (b σ : ℂ) :
    modZBar b σ * exp (Real.pi * b⁻¹ * σ) = (exp (Real.pi * b⁻¹ * σ))⁻¹ := by
  rw [modZBar_def, ← exp_neg, ← exp_add]
  congr 1; ring

private lemma modPsiNum_shifts_I_mul {b : ℂ} (hb0 : b ≠ 0) (σ x : ℂ) :
    let u := modU b x
    let q := modQ b
    let z := modZ b σ
    let cp := chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ)
    let cm := chiFn (modQBar b) (modUBar b x) (modZBar b σ)
    let ep := exp (I * Real.pi * σ * x)
    let em := exp (-I * Real.pi * σ * x)
    let s := exp (Real.pi * b * σ)
    modPsiNum b σ (x + I * b) =
      s⁻¹ * ep * cp * chiFn q (q * u) z - s * em * cm * chiFn q (q * u)⁻¹ z ∧
    modPsiNum b σ (x - I * b) =
      s * ep * cp * chiFn q (u / q) z - s⁻¹ * em * cm * chiFn q (u / q)⁻¹ z := by
  intro u q z cp cm ep em s
  have hep_p : exp (I * Real.pi * σ * (x + I * b)) = s⁻¹ * ep := by
    dsimp only [s, ep]
    rw [← exp_neg, ← exp_add]
    congr 1; linear_combination (Real.pi * b * σ) * I_sq
  have hem_p : exp (-I * Real.pi * σ * (x + I * b)) = s * em := by
    dsimp only [s, em]
    rw [← exp_add]
    congr 1; linear_combination -(Real.pi * b * σ) * I_sq
  have hep_m : exp (I * Real.pi * σ * (x - I * b)) = s * ep := by
    dsimp only [s, ep]
    rw [← exp_add]
    congr 1; linear_combination -(Real.pi * b * σ) * I_sq
  have hem_m : exp (-I * Real.pi * σ * (x - I * b)) = s⁻¹ * em := by
    dsimp only [s, em]
    rw [← exp_neg, ← exp_add]
    congr 1; linear_combination (Real.pi * b * σ) * I_sq
  refine ⟨?_, ?_⟩
  · rw [modPsiNum_def, modUBar_add_I_mul hb0, modU_add_I_mul, inv_neg, chiFn_neg_u, chiFn_neg_u,
      hep_p, hem_p]
  · rw [modPsiNum_def, modUBar_sub_I_mul hb0, modU_sub_I_mul, inv_neg, chiFn_neg_u, chiFn_neg_u,
      show (modQ b)⁻¹ * u = u / q by rw [div_eq_mul_inv, mul_comm], hep_m, hem_m]

private lemma modPsiNum_shifts_I_div {b : ℂ} (hb0 : b ≠ 0) (σ x : ℂ) :
    let ub := modUBar b x
    let qb := modQBar b
    let zb := modZBar b σ
    let cu := chiFn (modQ b) (modU b x) (modZ b σ)
    let cui := chiFn (modQ b) (modU b x)⁻¹ (modZ b σ)
    let ep := exp (I * Real.pi * σ * x)
    let em := exp (-I * Real.pi * σ * x)
    let sb := exp (Real.pi * b⁻¹ * σ)
    modPsiNum b σ (x - I * b⁻¹) =
      sb * ep * chiFn qb (qb * ub)⁻¹ zb * cu - sb⁻¹ * em * chiFn qb (qb * ub) zb * cui ∧
    modPsiNum b σ (x + I * b⁻¹) =
      sb⁻¹ * ep * chiFn qb (ub / qb)⁻¹ zb * cu - sb * em * chiFn qb (ub / qb) zb * cui := by
  intro ub qb zb cu cui ep em sb
  have hep_m : exp (I * Real.pi * σ * (x - I * b⁻¹)) = sb * ep := by
    dsimp only [sb, ep]
    rw [← exp_add]
    congr 1; linear_combination -(Real.pi * b⁻¹ * σ) * I_sq
  have hem_m : exp (-I * Real.pi * σ * (x - I * b⁻¹)) = sb⁻¹ * em := by
    dsimp only [sb, em]
    rw [← exp_neg, ← exp_add]
    congr 1; linear_combination (Real.pi * b⁻¹ * σ) * I_sq
  have hep_p : exp (I * Real.pi * σ * (x + I * b⁻¹)) = sb⁻¹ * ep := by
    dsimp only [sb, ep]
    rw [← exp_neg, ← exp_add]
    congr 1; linear_combination (Real.pi * b⁻¹ * σ) * I_sq
  have hem_p : exp (-I * Real.pi * σ * (x + I * b⁻¹)) = sb * em := by
    dsimp only [sb, em]
    rw [← exp_add]
    congr 1; linear_combination -(Real.pi * b⁻¹ * σ) * I_sq
  refine ⟨?_, ?_⟩
  · rw [modPsiNum_def, modU_sub_I_div hb0, modUBar_sub_I_div, inv_neg, chiFn_neg_u, chiFn_neg_u,
      hep_m, hem_m]
  · rw [modPsiNum_def, modU_add_I_div hb0, modUBar_add_I_div, inv_neg, chiFn_neg_u, chiFn_neg_u,
      show (modQBar b)⁻¹ * ub = ub / qb by rw [div_eq_mul_inv, mul_comm], hep_p, hem_p]

private lemma modPsi_diff_I_mul_of_num {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (σ x α β R1 R2 : ℂ)
    (h1 : α * modU b x * (exp (Real.pi * b * σ))⁻¹ *
        chiFn (modQ b) (modQ b * modU b x) (modZ b σ) +
      β * (modU b x)⁻¹ * exp (Real.pi * b * σ) *
        chiFn (modQ b) (modU b x / modQ b) (modZ b σ) =
      exp (Real.pi * b * σ) * (modU b x - (modU b x)⁻¹) * R1)
    (h2 : α * modU b x * exp (Real.pi * b * σ) *
        chiFn (modQ b) (modQ b * modU b x)⁻¹ (modZ b σ) +
      β * (modU b x)⁻¹ * (exp (Real.pi * b * σ))⁻¹ *
        chiFn (modQ b) (modU b x / modQ b)⁻¹ (modZ b σ) =
      exp (Real.pi * b * σ) * (modU b x - (modU b x)⁻¹) * R2) :
    α * modPsi b σ (x + I * b) + β * modPsi b σ (x - I * b) =
      2 * sinh (Real.pi * b * x) * modK b σ * modG b x *
        (exp (I * Real.pi * σ * x) * chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ) * R1 -
         exp (-I * Real.pi * σ * x) * chiFn (modQBar b) (modUBar b x) (modZBar b σ) * R2) := by
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  obtain ⟨hqp_exp, hqm_exp⟩ := modPsiNum_shifts_I_mul hb0 σ x
  rw [modPsi_def, modPsi_def, modG_add_I_mul hbre hbim, modG_sub_I_mul hbre hbim,
    hqp_exp, hqm_exp, two_mul_sinh_modU, modK_def]
  linear_combination (-modQHalf b * modG b x) *
    (exp (I * Real.pi * σ * x) * chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ) * h1 -
     exp (-I * Real.pi * σ * x) * chiFn (modQBar b) (modUBar b x) (modZBar b σ) * h2)

/-- Eigenvalue difference equation for $\mathcal{K}_0$ on $\Psi(\sigma, x)$ without dividing
by $\sinh(\pi b x)$ (Section 6.2, eq. `Bev`). -/
theorem modPsi_k0_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modPsi b σ (x + I * b) - modPsi b σ (x - I * b) =
      2 * sinh (Real.pi * b * x) * modK b σ * modPsi b σ x := by
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  set u := modU b x; set q := modQ b; set z := modZ b σ; set s := exp (Real.pi * b * σ)
  have hu0 : u ≠ 0 := modU_ne_zero b x
  have hzs : z * s = s⁻¹ := modZ_mul_exp b σ
  have hchi1 := chiFn_diff_u (q := q) (u := u) (z := z) hq hq0
  have hchi2 := chiFn_diff_u (q := q) (u := u⁻¹) (z := z) hq hq0
  rw [show u⁻¹ / q = (q * u)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
    show q * u⁻¹ = (u / q)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hchi2
  have hbridge := modPsi_diff_I_mul_of_num hbre hbim σ x 1 (-1) (chiFn q u z) (chiFn q u⁻¹ z)
    (by
      calc 1 * u * s⁻¹ * chiFn q (q * u) z + -1 * u⁻¹ * s * chiFn q (u / q) z
          = u * ((z * s) * chiFn q (q * u) z) -
              u⁻¹ * (s * ((1 - u ^ 2) * chiFn q u z + z * u ^ 2 * chiFn q (q * u) z)) := by
            rw [← hzs, hchi1]; ring
        _ = s * (u - u⁻¹) * chiFn q u z := by field_simp [hu0]; ring)
    (by
      calc 1 * u * s * chiFn q (q * u)⁻¹ z + -1 * u⁻¹ * s⁻¹ * chiFn q (u / q)⁻¹ z
          = u * (s * ((1 - u⁻¹ ^ 2) * chiFn q u⁻¹ z + z * u⁻¹ ^ 2 * chiFn q (u / q)⁻¹ z)) -
              u⁻¹ * ((z * s) * chiFn q (u / q)⁻¹ z) := by
            rw [← hzs, hchi2]; ring
        _ = s * (u - u⁻¹) * chiFn q u⁻¹ z := by field_simp [hu0]; ring)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at hbridge
  rw [hbridge, modPsi_def, modPsiNum_def]; ring

/-- Eigenvalue difference equation for $\mathcal{K}_0$ on $\Psi(\sigma, x)$
(Proposition 6.1, eq. `Bev` line 1). -/
theorem modPsi_k0_diff {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ)
    (hx : sinh (Real.pi * b * x) ≠ 0) :
    (modPsi b σ (x + I * b) - modPsi b σ (x - I * b)) / (2 * sinh (Real.pi * b * x)) =
      modK b σ * modPsi b σ x := by
  rw [modPsi_k0_diff_mul hbre hbim, mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hx)]

private lemma modPsi_diff_I_div_of_num {b : ℂ} (hbre : 0 < b.re)
    (σ x α β R1 R2 : ℂ)
    (h1 : α * modUBar b x * exp (Real.pi * b⁻¹ * σ) *
        chiFn (modQBar b) (modQBar b * modUBar b x)⁻¹ (modZBar b σ) +
      β * (modUBar b x)⁻¹ * (exp (Real.pi * b⁻¹ * σ))⁻¹ *
        chiFn (modQBar b) (modUBar b x / modQBar b)⁻¹ (modZBar b σ) =
      exp (Real.pi * b⁻¹ * σ) * (modUBar b x - (modUBar b x)⁻¹) * R1)
    (h2 : α * modUBar b x * (exp (Real.pi * b⁻¹ * σ))⁻¹ *
        chiFn (modQBar b) (modQBar b * modUBar b x) (modZBar b σ) +
      β * (modUBar b x)⁻¹ * exp (Real.pi * b⁻¹ * σ) *
        chiFn (modQBar b) (modUBar b x / modQBar b) (modZBar b σ) =
      exp (Real.pi * b⁻¹ * σ) * (modUBar b x - (modUBar b x)⁻¹) * R2) :
    α * modPsi b σ (x - I * b⁻¹) + β * modPsi b σ (x + I * b⁻¹) =
      2 * sinh (Real.pi * b⁻¹ * x) * modKBar b σ * modG b x *
        (exp (I * Real.pi * σ * x) * chiFn (modQ b) (modU b x) (modZ b σ) * R1 -
         exp (-I * Real.pi * σ * x) * chiFn (modQ b) (modU b x)⁻¹ (modZ b σ) * R2) := by
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  obtain ⟨hqm_exp, hqp_exp⟩ := modPsiNum_shifts_I_div hb0 σ x
  rw [modPsi_def, modPsi_def, modG_sub_I_div hbre, modG_add_I_div hbre,
    hqm_exp, hqp_exp, two_mul_sinh_modUBar, modKBar_def]
  linear_combination (-modQBarHalf b * modG b x) *
    (exp (I * Real.pi * σ * x) * chiFn (modQ b) (modU b x) (modZ b σ) * h1 -
     exp (-I * Real.pi * σ * x) * chiFn (modQ b) (modU b x)⁻¹ (modZ b σ) * h2)

/-- Eigenvalue difference equation for $\overline{\mathcal{K}}_0$ on $\Psi(\sigma, x)$ without
dividing by $\sinh(\pi b^{-1} x)$ (Section 6.2, eq. `Bev`). -/
theorem modPsi_k0Bar_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modPsi b σ (x - I * b⁻¹) - modPsi b σ (x + I * b⁻¹) =
      2 * sinh (Real.pi * b⁻¹ * x) * modKBar b σ * modPsi b σ x := by
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  set ub := modUBar b x; set qb := modQBar b; set zb := modZBar b σ
  set sb := exp (Real.pi * b⁻¹ * σ)
  have hub0 : ub ≠ 0 := modUBar_ne_zero b x
  have hzs : zb * sb = sb⁻¹ := modZBar_mul_exp b σ
  have hchi1 := chiFn_diff_u (q := qb) (u := ub⁻¹) (z := zb) hqb hqb0
  have hchi2 := chiFn_diff_u (q := qb) (u := ub) (z := zb) hqb hqb0
  rw [show ub⁻¹ / qb = (qb * ub)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
    show qb * ub⁻¹ = (ub / qb)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hchi1
  have hbridge := modPsi_diff_I_div_of_num hbre σ x 1 (-1) (chiFn qb ub⁻¹ zb) (chiFn qb ub zb)
    (by
      calc 1 * ub * sb * chiFn qb (qb * ub)⁻¹ zb + -1 * ub⁻¹ * sb⁻¹ * chiFn qb (ub / qb)⁻¹ zb
          = ub * (sb * ((1 - ub⁻¹ ^ 2) * chiFn qb ub⁻¹ zb +
                zb * ub⁻¹ ^ 2 * chiFn qb (ub / qb)⁻¹ zb)) -
              ub⁻¹ * ((zb * sb) * chiFn qb (ub / qb)⁻¹ zb) := by
            rw [← hzs, hchi1]; ring
        _ = sb * (ub - ub⁻¹) * chiFn qb ub⁻¹ zb := by field_simp [hub0]; ring)
    (by
      calc 1 * ub * sb⁻¹ * chiFn qb (qb * ub) zb + -1 * ub⁻¹ * sb * chiFn qb (ub / qb) zb
          = ub * ((zb * sb) * chiFn qb (qb * ub) zb) -
              ub⁻¹ * (sb * ((1 - ub ^ 2) * chiFn qb ub zb +
                zb * ub ^ 2 * chiFn qb (qb * ub) zb)) := by
            rw [← hzs, hchi2]; ring
        _ = sb * (ub - ub⁻¹) * chiFn qb ub zb := by field_simp [hub0]; ring)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at hbridge
  rw [hbridge, modPsi_def, modPsiNum_def]; ring

/-- Eigenvalue difference equation for $\overline{\mathcal{K}}_0$ on $\Psi(\sigma, x)$
(Proposition 6.1, eq. `Bev` line 2). -/
theorem modPsi_k0Bar_diff {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ)
    (hx : sinh (Real.pi * b⁻¹ * x) ≠ 0) :
    (modPsi b σ (x - I * b⁻¹) - modPsi b σ (x + I * b⁻¹)) / (2 * sinh (Real.pi * b⁻¹ * x)) =
      modKBar b σ * modPsi b σ x := by
  rw [modPsi_k0Bar_diff_mul hbre hbim, mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hx)]

/-- Eq. `Bev` (6.14) directly on the transition matrix element $\langle \sigma | x \rangle$. -/
theorem modMatElem_k0_and_k0Bar_diff {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (lam mu σ x : ℂ) (hx : sinh (Real.pi * b * x) ≠ 0) (hxb : sinh (Real.pi * b⁻¹ * x) ≠ 0) :
    ((modMatElem b lam mu σ (x + I * b) - modMatElem b lam mu σ (x - I * b)) /
        (2 * sinh (Real.pi * b * x)) =
      modK b σ * modMatElem b lam mu σ x) ∧
    ((modMatElem b lam mu σ (x - I * b⁻¹) - modMatElem b lam mu σ (x + I * b⁻¹)) /
        (2 * sinh (Real.pi * b⁻¹ * x)) =
      modKBar b σ * modMatElem b lam mu σ x) := by
  simp only [modMatElem_def, ← mul_sub]
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc, modPsi_k0_diff hbre hbim σ x hx]; ring
  · rw [mul_div_assoc, modPsi_k0Bar_diff hbre hbim σ x hxb]; ring

/-- Raising action on $\Psi(\sigma, x)$: $(u \Psi(\sigma, x - ib) - u^{-1} \Psi(\sigma, x + ib)) =
2\sinh(\pi b x) (-k(\sigma)(1 - z(\sigma))) \Psi(\sigma - ib, x)$ (Prop. 6.1). -/
theorem modPsi_ep_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modU b x * modPsi b σ (x - I * b) - (modU b x)⁻¹ * modPsi b σ (x + I * b) =
      2 * sinh (Real.pi * b * x) * (-modK b σ * (1 - modZ b σ)) *
        modPsi b (σ - I * b) x := by
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  set u := modU b x; set q := modQ b; set z := modZ b σ; set s := exp (Real.pi * b * σ)
  have hu0 : u ≠ 0 := modU_ne_zero b x
  have hzs : z * s = s⁻¹ := modZ_mul_exp b σ
  have hchi1 : chiFn q (u / q) z - z * chiFn q (q * u) z =
      (1 - z) * (1 - u ^ 2) * chiFn q u (q ^ 2 * z) :=
    (chiFn_shift_z_up (q := q) (u := u) (z := z) hq hq0).symm
  have hchi2 : chiFn q (q * u)⁻¹ z - z * chiFn q (u / q)⁻¹ z =
      (1 - z) * (1 - u⁻¹ ^ 2) * chiFn q u⁻¹ (q ^ 2 * z) := by
    have hzup := (chiFn_shift_z_up (q := q) (u := u⁻¹) (z := z) hq hq0).symm
    rw [show u⁻¹ / q = (q * u)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
      show q * u⁻¹ = (u / q)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hzup
    exact hzup
  have hbridge := modPsi_diff_I_mul_of_num hbre hbim σ x (-u⁻¹) u
    (-(1 - z) * (u * chiFn q u (q ^ 2 * z))) (-(1 - z) * (u⁻¹ * chiFn q u⁻¹ (q ^ 2 * z)))
    (by
      calc -u⁻¹ * u * s⁻¹ * chiFn q (q * u) z + u * u⁻¹ * s * chiFn q (u / q) z
          = -(u⁻¹ * u) * (z * s) * chiFn q (q * u) z +
              (u * u⁻¹) * s * chiFn q (u / q) z := by rw [← hzs]; ring
        _ = s * (chiFn q (u / q) z - z * chiFn q (q * u) z) := by
            rw [inv_mul_cancel₀ hu0, mul_inv_cancel₀ hu0]; ring
        _ = s * ((1 - z) * (1 - u ^ 2) * chiFn q u (q ^ 2 * z)) := by rw [hchi1]
        _ = s * (u - u⁻¹) * (-(1 - z) * (u * chiFn q u (q ^ 2 * z))) := by
            field_simp [hu0]; ring)
    (by
      calc -u⁻¹ * u * s * chiFn q (q * u)⁻¹ z + u * u⁻¹ * s⁻¹ * chiFn q (u / q)⁻¹ z
          = -(u⁻¹ * u) * s * chiFn q (q * u)⁻¹ z +
              (u * u⁻¹) * (z * s) * chiFn q (u / q)⁻¹ z := by rw [← hzs]; ring
        _ = -s * (chiFn q (q * u)⁻¹ z - z * chiFn q (u / q)⁻¹ z) := by
            rw [inv_mul_cancel₀ hu0, mul_inv_cancel₀ hu0]; ring
        _ = -s * ((1 - z) * (1 - u⁻¹ ^ 2) * chiFn q u⁻¹ (q ^ 2 * z)) := by rw [hchi2]
        _ = s * (u - u⁻¹) * (-(1 - z) * (u⁻¹ * chiFn q u⁻¹ (q ^ 2 * z))) := by
            field_simp [hu0])
  have hep_s : exp (I * Real.pi * (σ - I * b) * x) = u * exp (I * Real.pi * σ * x) := by
    dsimp only [u]; rw [modU_def, ← exp_add]; congr 1
    linear_combination -(Real.pi * b * x) * I_sq
  have hem_s : exp (-I * Real.pi * (σ - I * b) * x) = u⁻¹ * exp (-I * Real.pi * σ * x) := by
    dsimp only [u]; rw [modU_def, ← exp_neg, ← exp_add]; congr 1
    linear_combination (Real.pi * b * x) * I_sq
  rw [show modU b x * modPsi b σ (x - I * b) - (modU b x)⁻¹ * modPsi b σ (x + I * b) =
      -u⁻¹ * modPsi b σ (x + I * b) + u * modPsi b σ (x - I * b) by ring,
    hbridge, modPsi_def, modPsiNum_def, modZBar_sub_I_mul hb0, modZ_sub_I_mul, hep_s, hem_s]
  ring

/-- Lowering action on $\Psi(\sigma, x)$: $(u \Psi(\sigma, x + ib) - u^{-1} \Psi(\sigma, x - ib)) =
2\sinh(\pi b x) k(\sigma) \Psi(\sigma + ib, x)$ (Prop. 6.1). -/
theorem modPsi_em_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modU b x * modPsi b σ (x + I * b) - (modU b x)⁻¹ * modPsi b σ (x - I * b) =
      2 * sinh (Real.pi * b * x) * modK b σ * modPsi b (σ + I * b) x := by
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  set u := modU b x; set q := modQ b; set z := modZ b σ; set s := exp (Real.pi * b * σ)
  have hu0 : u ≠ 0 := modU_ne_zero b x
  have hzs : z * s = s⁻¹ := modZ_mul_exp b σ
  have hchi1 := chiFn_diff_u (q := q) (u := u) (z := z) hq hq0
  have hchi2 := chiFn_diff_u (q := q) (u := u⁻¹) (z := z) hq hq0
  rw [show u⁻¹ / q = (q * u)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
    show q * u⁻¹ = (u / q)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hchi2
  have hzd1 := chiFn_shift_z_down_unfactored (q := q) (u := u) (z := z) hq hq0
  have hzd2 := chiFn_shift_z_down_unfactored (q := q) (u := u⁻¹) (z := z) hq hq0
  rw [show q * u⁻¹ = (u / q)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hzd2
  have hbridge := modPsi_diff_I_mul_of_num hbre hbim σ x u (-u⁻¹)
    (u⁻¹ * chiFn q u (q⁻¹ ^ 2 * z)) (u * chiFn q u⁻¹ (q⁻¹ ^ 2 * z))
    (by
      calc u * u * s⁻¹ * chiFn q (q * u) z + -u⁻¹ * u⁻¹ * s * chiFn q (u / q) z
          = u ^ 2 * ((z * s) * chiFn q (q * u) z) -
              u⁻¹ ^ 2 * (s * ((1 - u ^ 2) * chiFn q u z + z * u ^ 2 * chiFn q (q * u) z)) := by
            rw [← hzs, hchi1]; ring
        _ = s * (u - u⁻¹) * (u⁻¹ * (chiFn q u z + z * u ^ 2 * chiFn q (q * u) z)) := by
            field_simp [hu0]; ring
        _ = s * (u - u⁻¹) * (u⁻¹ * chiFn q u (q⁻¹ ^ 2 * z)) := by rw [← hzd1])
    (by
      calc u * u * s * chiFn q (q * u)⁻¹ z + -u⁻¹ * u⁻¹ * s⁻¹ * chiFn q (u / q)⁻¹ z
          = u ^ 2 * (s * ((1 - u⁻¹ ^ 2) * chiFn q u⁻¹ z +
                z * u⁻¹ ^ 2 * chiFn q (u / q)⁻¹ z)) -
              u⁻¹ ^ 2 * ((z * s) * chiFn q (u / q)⁻¹ z) := by
            rw [← hzs, hchi2]; ring
        _ = s * (u - u⁻¹) * (u * (chiFn q u⁻¹ z + z * u⁻¹ ^ 2 * chiFn q (u / q)⁻¹ z)) := by
            field_simp [hu0]; ring
        _ = s * (u - u⁻¹) * (u * chiFn q u⁻¹ (q⁻¹ ^ 2 * z)) := by rw [← hzd2])
  have hep_s : exp (I * Real.pi * (σ + I * b) * x) = u⁻¹ * exp (I * Real.pi * σ * x) := by
    dsimp only [u]; rw [modU_def, ← exp_neg, ← exp_add]; congr 1
    linear_combination (Real.pi * b * x) * I_sq
  have hem_s : exp (-I * Real.pi * (σ + I * b) * x) = u * exp (-I * Real.pi * σ * x) := by
    dsimp only [u]; rw [modU_def, ← exp_add]; congr 1
    linear_combination -(Real.pi * b * x) * I_sq
  rw [sub_eq_add_neg, ← neg_mul, hbridge, modPsi_def, modPsiNum_def,
    modZBar_add_I_mul hb0, modZ_add_I_mul, hep_s, hem_s]
  ring

/-- Dual raising action on $\Psi(\sigma, x)$ for $\overline{\mathcal{E}}^+$. -/
theorem modPsi_epBar_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modUBar b x * modPsi b σ (x + I * b⁻¹) - (modUBar b x)⁻¹ * modPsi b σ (x - I * b⁻¹) =
      2 * sinh (Real.pi * b⁻¹ * x) * (-modKBar b σ * (1 - modZBar b σ)) *
        modPsi b (σ + I * b⁻¹) x := by
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  set ub := modUBar b x; set qb := modQBar b; set zb := modZBar b σ
  set sb := exp (Real.pi * b⁻¹ * σ)
  have hub0 : ub ≠ 0 := modUBar_ne_zero b x
  have hzs : zb * sb = sb⁻¹ := modZBar_mul_exp b σ
  have hchi1 : chiFn qb (qb * ub)⁻¹ zb - zb * chiFn qb (ub / qb)⁻¹ zb =
      (1 - zb) * (1 - ub⁻¹ ^ 2) * chiFn qb ub⁻¹ (qb ^ 2 * zb) := by
    have hzup := (chiFn_shift_z_up (q := qb) (u := ub⁻¹) (z := zb) hqb hqb0).symm
    rw [show ub⁻¹ / qb = (qb * ub)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
      show qb * ub⁻¹ = (ub / qb)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hzup
    exact hzup
  have hchi2 : chiFn qb (ub / qb) zb - zb * chiFn qb (qb * ub) zb =
      (1 - zb) * (1 - ub ^ 2) * chiFn qb ub (qb ^ 2 * zb) :=
    (chiFn_shift_z_up (q := qb) (u := ub) (z := zb) hqb hqb0).symm
  have hbridge := modPsi_diff_I_div_of_num hbre σ x (-ub⁻¹) ub
    (-(1 - zb) * (ub⁻¹ * chiFn qb ub⁻¹ (qb ^ 2 * zb)))
    (-(1 - zb) * (ub * chiFn qb ub (qb ^ 2 * zb)))
    (by
      calc -ub⁻¹ * ub * sb * chiFn qb (qb * ub)⁻¹ zb +
              ub * ub⁻¹ * sb⁻¹ * chiFn qb (ub / qb)⁻¹ zb
          = -(ub⁻¹ * ub) * sb * chiFn qb (qb * ub)⁻¹ zb +
              (ub * ub⁻¹) * (zb * sb) * chiFn qb (ub / qb)⁻¹ zb := by rw [← hzs]; ring
        _ = -sb * (chiFn qb (qb * ub)⁻¹ zb - zb * chiFn qb (ub / qb)⁻¹ zb) := by
            rw [inv_mul_cancel₀ hub0, mul_inv_cancel₀ hub0]; ring
        _ = -sb * ((1 - zb) * (1 - ub⁻¹ ^ 2) * chiFn qb ub⁻¹ (qb ^ 2 * zb)) := by rw [hchi1]
        _ = sb * (ub - ub⁻¹) * (-(1 - zb) * (ub⁻¹ * chiFn qb ub⁻¹ (qb ^ 2 * zb))) := by
            field_simp [hub0])
    (by
      calc -ub⁻¹ * ub * sb⁻¹ * chiFn qb (qb * ub) zb +
              ub * ub⁻¹ * sb * chiFn qb (ub / qb) zb
          = -(ub⁻¹ * ub) * (zb * sb) * chiFn qb (qb * ub) zb +
              (ub * ub⁻¹) * sb * chiFn qb (ub / qb) zb := by rw [← hzs]; ring
        _ = sb * (chiFn qb (ub / qb) zb - zb * chiFn qb (qb * ub) zb) := by
            rw [inv_mul_cancel₀ hub0, mul_inv_cancel₀ hub0]; ring
        _ = sb * ((1 - zb) * (1 - ub ^ 2) * chiFn qb ub (qb ^ 2 * zb)) := by rw [hchi2]
        _ = sb * (ub - ub⁻¹) * (-(1 - zb) * (ub * chiFn qb ub (qb ^ 2 * zb))) := by
            field_simp [hub0]; ring)
  have hep_s : exp (I * Real.pi * (σ + I * b⁻¹) * x) = ub⁻¹ * exp (I * Real.pi * σ * x) := by
    dsimp only [ub]; rw [modUBar_def, ← exp_neg, ← exp_add]; congr 1
    linear_combination (Real.pi * b⁻¹ * x) * I_sq
  have hem_s : exp (-I * Real.pi * (σ + I * b⁻¹) * x) = ub * exp (-I * Real.pi * σ * x) := by
    dsimp only [ub]; rw [modUBar_def, ← exp_add]; congr 1
    linear_combination -(Real.pi * b⁻¹ * x) * I_sq
  rw [show modUBar b x * modPsi b σ (x + I * b⁻¹) - (modUBar b x)⁻¹ * modPsi b σ (x - I * b⁻¹) =
      -ub⁻¹ * modPsi b σ (x - I * b⁻¹) + ub * modPsi b σ (x + I * b⁻¹) by ring,
    hbridge, modPsi_def, modPsiNum_def, modZ_add_I_div hb0, modZBar_add_I_div, hep_s, hem_s]
  ring

/-- Dual lowering action on $\Psi(\sigma, x)$ for $\overline{\mathcal{E}}^-$. -/
theorem modPsi_emBar_diff_mul {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ x : ℂ) :
    modUBar b x * modPsi b σ (x - I * b⁻¹) - (modUBar b x)⁻¹ * modPsi b σ (x + I * b⁻¹) =
      2 * sinh (Real.pi * b⁻¹ * x) * modKBar b σ * modPsi b (σ - I * b⁻¹) x := by
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  set ub := modUBar b x; set qb := modQBar b; set zb := modZBar b σ
  set sb := exp (Real.pi * b⁻¹ * σ)
  have hub0 : ub ≠ 0 := modUBar_ne_zero b x
  have hzs : zb * sb = sb⁻¹ := modZBar_mul_exp b σ
  have hchi1 := chiFn_diff_u (q := qb) (u := ub⁻¹) (z := zb) hqb hqb0
  rw [show ub⁻¹ / qb = (qb * ub)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm],
    show qb * ub⁻¹ = (ub / qb)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hchi1
  have hchi2 := chiFn_diff_u (q := qb) (u := ub) (z := zb) hqb hqb0
  have hzd1 := chiFn_shift_z_down_unfactored (q := qb) (u := ub⁻¹) (z := zb) hqb hqb0
  rw [show qb * ub⁻¹ = (ub / qb)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]] at hzd1
  have hzd2 := chiFn_shift_z_down_unfactored (q := qb) (u := ub) (z := zb) hqb hqb0
  have hbridge := modPsi_diff_I_div_of_num hbre σ x ub (-ub⁻¹)
    (ub * chiFn qb ub⁻¹ (qb⁻¹ ^ 2 * zb)) (ub⁻¹ * chiFn qb ub (qb⁻¹ ^ 2 * zb))
    (by
      calc ub * ub * sb * chiFn qb (qb * ub)⁻¹ zb +
              -ub⁻¹ * ub⁻¹ * sb⁻¹ * chiFn qb (ub / qb)⁻¹ zb
          = ub ^ 2 * (sb * ((1 - ub⁻¹ ^ 2) * chiFn qb ub⁻¹ zb +
                zb * ub⁻¹ ^ 2 * chiFn qb (ub / qb)⁻¹ zb)) -
              ub⁻¹ ^ 2 * ((zb * sb) * chiFn qb (ub / qb)⁻¹ zb) := by
            rw [← hzs, hchi1]; ring
        _ = sb * (ub - ub⁻¹) *
              (ub * (chiFn qb ub⁻¹ zb + zb * ub⁻¹ ^ 2 * chiFn qb (ub / qb)⁻¹ zb)) := by
            field_simp [hub0]; ring
        _ = sb * (ub - ub⁻¹) * (ub * chiFn qb ub⁻¹ (qb⁻¹ ^ 2 * zb)) := by rw [← hzd1])
    (by
      calc ub * ub * sb⁻¹ * chiFn qb (qb * ub) zb +
              -ub⁻¹ * ub⁻¹ * sb * chiFn qb (ub / qb) zb
          = ub ^ 2 * ((zb * sb) * chiFn qb (qb * ub) zb) -
              ub⁻¹ ^ 2 * (sb * ((1 - ub ^ 2) * chiFn qb ub zb +
                zb * ub ^ 2 * chiFn qb (qb * ub) zb)) := by
            rw [← hzs, hchi2]; ring
        _ = sb * (ub - ub⁻¹) *
              (ub⁻¹ * (chiFn qb ub zb + zb * ub ^ 2 * chiFn qb (qb * ub) zb)) := by
            field_simp [hub0]; ring
        _ = sb * (ub - ub⁻¹) * (ub⁻¹ * chiFn qb ub (qb⁻¹ ^ 2 * zb)) := by rw [← hzd2])
  have hep_s : exp (I * Real.pi * (σ - I * b⁻¹) * x) = ub * exp (I * Real.pi * σ * x) := by
    dsimp only [ub]; rw [modUBar_def, ← exp_add]; congr 1
    linear_combination -(Real.pi * b⁻¹ * x) * I_sq
  have hem_s : exp (-I * Real.pi * (σ - I * b⁻¹) * x) = ub⁻¹ * exp (-I * Real.pi * σ * x) := by
    dsimp only [ub]; rw [modUBar_def, ← exp_neg, ← exp_add]; congr 1
    linear_combination (Real.pi * b⁻¹ * x) * I_sq
  rw [sub_eq_add_neg, ← neg_mul, hbridge, modPsi_def, modPsiNum_def,
    modZ_sub_I_div hb0, modZBar_sub_I_div, hep_s, hem_s]
  ring

/-- Normalised matrix-element intertwining for $\mathcal{K}, \mathcal{K}', \mathcal{E}^+,
$\mathcal{E}^-$ between `MV` (on $x$) and `MF` (on $\sigma$, eqs. 6.5–6.6, Prop. 6.1). -/
theorem modMatElem_intertwines_MF {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (ω lam mu σ x : ℂ) (hx : sinh (Real.pi * b * x) ≠ 0) :
    let normMat := fun s => modMatElem b lam mu s x /
      (qPochhammerInf (modZ b s) (modQ b ^ 2) * qPochhammerInf (modZBar b s) (modQBar b ^ 2))
    (exp (2 * Real.pi * b * ω) *
        (modMatElem b lam mu σ (x + I * b) - modMatElem b lam mu σ (x - I * b)) /
          (2 * sinh (Real.pi * b * x)) =
      modRepMFK b ω (fun s => modMatElem b lam mu s x) σ) ∧
    (exp (-2 * Real.pi * b * ω) *
        (modMatElem b lam mu σ (x + I * b) - modMatElem b lam mu σ (x - I * b)) /
          (2 * sinh (Real.pi * b * x)) =
      modRepMFKPrime b ω (fun s => modMatElem b lam mu s x) σ) ∧
    (qPochhammerInf (modZ b σ) (modQ b ^ 2) ≠ 0 →
      exp (-2 * Real.pi * b * mu) *
          (modU b x * modMatElem b lam mu σ (x - I * b) -
            (modU b x)⁻¹ * modMatElem b lam mu σ (x + I * b)) /
            (2 * sinh (Real.pi * b * x)) /
            (qPochhammerInf (modZ b σ) (modQ b ^ 2) *
              qPochhammerInf (modZBar b σ) (modQBar b ^ 2)) =
        modRepMFEPlus b lam normMat σ) ∧
    (modZ b σ ≠ modQ b ^ 2 → qPochhammerInf (modZ b σ) (modQ b ^ 2) ≠ 0 →
      exp (2 * Real.pi * b * mu) *
          (modU b x * modMatElem b lam mu σ (x + I * b) -
            (modU b x)⁻¹ * modMatElem b lam mu σ (x - I * b)) /
            (2 * sinh (Real.pi * b * x)) /
            (qPochhammerInf (modZ b σ) (modQ b ^ 2) *
              qPochhammerInf (modZBar b σ) (modQBar b ^ 2)) =
        modRepMFEMinus b lam normMat σ) := by
  intro normMat
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hq2 : ‖modQ b ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (modQ b), hq]
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  have hsinh0 : 2 * sinh (Real.pi * b * x) ≠ 0 := mul_ne_zero two_ne_zero hx
  have hphase_sub : exp (2 * Real.pi * I * (lam - mu) * σ) * exp (-2 * Real.pi * b * mu) =
      exp (-2 * Real.pi * b * lam) * exp (2 * Real.pi * I * (lam - mu) * (σ - I * b)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (2 * Real.pi * b * (lam - mu)) * I_sq
  have hphase_add : exp (2 * Real.pi * I * (lam - mu) * σ) * exp (2 * Real.pi * b * mu) =
      exp (2 * Real.pi * b * lam) * exp (2 * Real.pi * I * (lam - mu) * (σ + I * b)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination -(2 * Real.pi * b * (lam - mu)) * I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [modRepMFK_apply, modMatElem_def, ← mul_sub]
    rw [mul_left_comm (exp (2 * Real.pi * b * ω)), mul_div_assoc, mul_div_assoc,
      modPsi_k0_diff hbre hbim σ x hx]; ring
  · simp only [modRepMFKPrime_apply, modMatElem_def, ← mul_sub]
    rw [mul_left_comm (exp (-2 * Real.pi * b * ω)), mul_div_assoc, mul_div_assoc,
      modPsi_k0_diff hbre hbim σ x hx]; ring
  · intro hzσ
    have hk_sub : -modQ b * modK b (σ - I * b) = -modK b σ := by
      rw [modK_sub_I_mul]; field_simp [hq0]
    have hpoch : qPochhammerInf (modZ b σ) (modQ b ^ 2) =
        (1 - modZ b σ) * qPochhammerInf (modZ b (σ - I * b)) (modQ b ^ 2) := by
      rw [modZ_sub_I_mul, mul_comm (modQ b ^ 2), qPochhammerInf_eq_mul_shift hq2]
    have hmul0 : (1 - modZ b σ) * qPochhammerInf (modZ b (σ - I * b)) (modQ b ^ 2) ≠ 0 := by
      rwa [← hpoch]
    obtain ⟨h1z, hpi⟩ := mul_ne_zero_iff.mp hmul0
    dsimp only [normMat]
    rw [modRepMFEPlus_apply, hk_sub, hpoch, modZBar_sub_I_mul hb0]
    by_cases hzb : qPochhammerInf (modZBar b σ) (modQBar b ^ 2) = 0
    · simp [hzb]
    · have hdiff := modPsi_ep_diff_mul hbre hbim σ x
      simp only [modMatElem_def]
      have hnum : exp (-2 * Real.pi * b * mu) *
            (modU b x * (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x - I * b)) -
              (modU b x)⁻¹ *
                (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x + I * b))) =
          -(2 * sinh (Real.pi * b * x) * (1 - modZ b σ) * modK b σ *
            exp (-2 * Real.pi * b * lam) *
            (exp (2 * Real.pi * I * (lam - mu) * (σ - I * b)) * modPsi b (σ - I * b) x)) := by
        calc exp (-2 * Real.pi * b * mu) *
              (modU b x * (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x - I * b)) -
                (modU b x)⁻¹ *
                  (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x + I * b)))
            = (exp (2 * Real.pi * I * (lam - mu) * σ) * exp (-2 * Real.pi * b * mu)) *
                (modU b x * modPsi b σ (x - I * b) -
                  (modU b x)⁻¹ * modPsi b σ (x + I * b)) := by ring
          _ = (exp (-2 * Real.pi * b * lam) *
                exp (2 * Real.pi * I * (lam - mu) * (σ - I * b))) *
                (2 * sinh (Real.pi * b * x) * (-modK b σ * (1 - modZ b σ)) *
                  modPsi b (σ - I * b) x) := by rw [hphase_sub, hdiff]
          _ = _ := by ring
      rw [hnum]
      field_simp [hsinh0, h1z, hpi, hzb]
  · intro hz1 hpi
    have hpoch : qPochhammerInf (modZ b (σ + I * b)) (modQ b ^ 2) =
        (1 - (modQ b)⁻¹ ^ 2 * modZ b σ) * qPochhammerInf (modZ b σ) (modQ b ^ 2) := by
      rw [modZ_add_I_mul, qPochhammerInf_eq_mul_shift hq2]
      congr 2; field_simp [hq0]
    have hnz : 1 - (modQ b)⁻¹ ^ 2 * modZ b σ ≠ 0 := by
      intro h; apply hz1
      have h1 : (modQ b)⁻¹ ^ 2 * modZ b σ = 1 := (sub_eq_zero.mp h).symm
      rw [mul_comm, ← eq_div_iff (pow_ne_zero 2 (inv_ne_zero hq0))] at h1
      simpa [inv_pow] using h1
    have hk_add : (modQ b)⁻¹ * modK b (σ + I * b) - (modK b (σ + I * b))⁻¹ =
        modK b σ * (1 - (modQ b)⁻¹ ^ 2 * modZ b σ) := by
      rw [modK_add_I_mul, modZ_eq b σ]
      field_simp [hq0, modK_ne_zero b σ]
    dsimp only [normMat]
    rw [modRepMFEMinus_apply, hk_add, hpoch, modZBar_add_I_mul hb0]
    by_cases hzb : qPochhammerInf (modZBar b σ) (modQBar b ^ 2) = 0
    · simp [hzb]
    · have hdiff := modPsi_em_diff_mul hbre hbim σ x
      simp only [modMatElem_def]
      have hnum : exp (2 * Real.pi * b * mu) *
            (modU b x * (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x + I * b)) -
              (modU b x)⁻¹ *
                (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x - I * b))) =
          2 * sinh (Real.pi * b * x) * modK b σ * exp (2 * Real.pi * b * lam) *
            (exp (2 * Real.pi * I * (lam - mu) * (σ + I * b)) * modPsi b (σ + I * b) x) := by
        calc exp (2 * Real.pi * b * mu) *
              (modU b x * (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x + I * b)) -
                (modU b x)⁻¹ *
                  (exp (2 * Real.pi * I * (lam - mu) * σ) * modPsi b σ (x - I * b)))
            = (exp (2 * Real.pi * I * (lam - mu) * σ) * exp (2 * Real.pi * b * mu)) *
                (modU b x * modPsi b σ (x + I * b) -
                  (modU b x)⁻¹ * modPsi b σ (x - I * b)) := by ring
          _ = (exp (2 * Real.pi * b * lam) *
                exp (2 * Real.pi * I * (lam - mu) * (σ + I * b))) *
                (2 * sinh (Real.pi * b * x) * modK b σ * modPsi b (σ + I * b) x) := by
              rw [hphase_add, hdiff]
          _ = _ := by ring
      rw [hnum]
      field_simp [hsinh0, hnz, hpi, hzb]

/-- Dual modular partner intertwining between $x$-shifts and `modRepMFBar` on the conjugate
matrix element `modMatElem b mu lam σ x = exp(2πi(μ - λ)σ) Ψ(σ, x)` (Section 6.1–6.2,
L1812 and Prop. 6.1). -/
theorem modMatElem_intertwines_MFBar {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (ω lam mu σ x : ℂ) (hx : sinh (Real.pi * b⁻¹ * x) ≠ 0) :
    let normMat := fun s => modMatElem b mu lam s x /
      (qPochhammerInf (modZ b s) (modQ b ^ 2) * qPochhammerInf (modZBar b s) (modQBar b ^ 2))
    (exp (2 * Real.pi * b⁻¹ * ω) *
        (modMatElem b mu lam σ (x - I * b⁻¹) - modMatElem b mu lam σ (x + I * b⁻¹)) /
          (2 * sinh (Real.pi * b⁻¹ * x)) =
      modRepMFBarK b ω (fun s => modMatElem b mu lam s x) σ) ∧
    (exp (-2 * Real.pi * b⁻¹ * ω) *
        (modMatElem b mu lam σ (x - I * b⁻¹) - modMatElem b mu lam σ (x + I * b⁻¹)) /
          (2 * sinh (Real.pi * b⁻¹ * x)) =
      modRepMFBarKPrime b ω (fun s => modMatElem b mu lam s x) σ) ∧
    (qPochhammerInf (modZBar b σ) (modQBar b ^ 2) ≠ 0 →
      exp (-2 * Real.pi * b⁻¹ * mu) *
          (modUBar b x * modMatElem b mu lam σ (x + I * b⁻¹) -
            (modUBar b x)⁻¹ * modMatElem b mu lam σ (x - I * b⁻¹)) /
            (2 * sinh (Real.pi * b⁻¹ * x)) /
            (qPochhammerInf (modZ b σ) (modQ b ^ 2) *
              qPochhammerInf (modZBar b σ) (modQBar b ^ 2)) =
        modRepMFBarEPlus b lam normMat σ) ∧
    (modZBar b σ ≠ modQBar b ^ 2 → qPochhammerInf (modZBar b σ) (modQBar b ^ 2) ≠ 0 →
      exp (2 * Real.pi * b⁻¹ * mu) *
          (modUBar b x * modMatElem b mu lam σ (x - I * b⁻¹) -
            (modUBar b x)⁻¹ * modMatElem b mu lam σ (x + I * b⁻¹)) /
            (2 * sinh (Real.pi * b⁻¹ * x)) /
            (qPochhammerInf (modZ b σ) (modQ b ^ 2) *
              qPochhammerInf (modZBar b σ) (modQBar b ^ 2)) =
        modRepMFBarEMinus b lam normMat σ) := by
  intro normMat
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hqb2 : ‖modQBar b ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (modQBar b), hqb]
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  have hsinh0 : 2 * sinh (Real.pi * b⁻¹ * x) ≠ 0 := mul_ne_zero two_ne_zero hx
  have hphase_add : exp (2 * Real.pi * I * (mu - lam) * σ) * exp (-2 * Real.pi * b⁻¹ * mu) =
      exp (-2 * Real.pi * b⁻¹ * lam) * exp (2 * Real.pi * I * (mu - lam) * (σ + I * b⁻¹)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination -(2 * Real.pi * b⁻¹ * (mu - lam)) * I_sq
  have hphase_sub : exp (2 * Real.pi * I * (mu - lam) * σ) * exp (2 * Real.pi * b⁻¹ * mu) =
      exp (2 * Real.pi * b⁻¹ * lam) * exp (2 * Real.pi * I * (mu - lam) * (σ - I * b⁻¹)) := by
    rw [← exp_add, ← exp_add]; congr 1
    linear_combination (2 * Real.pi * b⁻¹ * (mu - lam)) * I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [modRepMFBarK_apply, modMatElem_def, ← mul_sub]
    rw [mul_left_comm (exp (2 * Real.pi * b⁻¹ * ω)), mul_div_assoc, mul_div_assoc,
      modPsi_k0Bar_diff hbre hbim σ x hx]; ring
  · simp only [modRepMFBarKPrime_apply, modMatElem_def, ← mul_sub]
    rw [mul_left_comm (exp (-2 * Real.pi * b⁻¹ * ω)), mul_div_assoc, mul_div_assoc,
      modPsi_k0Bar_diff hbre hbim σ x hx]; ring
  · intro hzbσ
    have hk_add : -modQBar b * modKBar b (σ + I * b⁻¹) = -modKBar b σ := by
      rw [modKBar_add_I_div]; field_simp [hqb0]
    have hpoch : qPochhammerInf (modZBar b σ) (modQBar b ^ 2) =
        (1 - modZBar b σ) * qPochhammerInf (modZBar b (σ + I * b⁻¹)) (modQBar b ^ 2) := by
      rw [modZBar_add_I_div, mul_comm (modQBar b ^ 2), qPochhammerInf_eq_mul_shift hqb2]
    have hmul0 : (1 - modZBar b σ) * qPochhammerInf (modZBar b (σ + I * b⁻¹)) (modQBar b ^ 2) ≠
        0 := by
      rwa [← hpoch]
    obtain ⟨h1z, hpi⟩ := mul_ne_zero_iff.mp hmul0
    dsimp only [normMat]
    rw [modRepMFBarEPlus_apply, hk_add, hpoch, modZ_add_I_div hb0]
    by_cases hz : qPochhammerInf (modZ b σ) (modQ b ^ 2) = 0
    · simp [hz]
    · have hdiff := modPsi_epBar_diff_mul hbre hbim σ x
      simp only [modMatElem_def]
      have hnum : exp (-2 * Real.pi * b⁻¹ * mu) *
            (modUBar b x *
                (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x + I * b⁻¹)) -
              (modUBar b x)⁻¹ *
                (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x - I * b⁻¹))) =
          -(2 * sinh (Real.pi * b⁻¹ * x) * (1 - modZBar b σ) * modKBar b σ *
            exp (-2 * Real.pi * b⁻¹ * lam) *
            (exp (2 * Real.pi * I * (mu - lam) * (σ + I * b⁻¹)) *
              modPsi b (σ + I * b⁻¹) x)) := by
        calc exp (-2 * Real.pi * b⁻¹ * mu) *
              (modUBar b x *
                  (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x + I * b⁻¹)) -
                (modUBar b x)⁻¹ *
                  (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x - I * b⁻¹)))
            = (exp (2 * Real.pi * I * (mu - lam) * σ) * exp (-2 * Real.pi * b⁻¹ * mu)) *
                (modUBar b x * modPsi b σ (x + I * b⁻¹) -
                  (modUBar b x)⁻¹ * modPsi b σ (x - I * b⁻¹)) := by ring
          _ = (exp (-2 * Real.pi * b⁻¹ * lam) *
                exp (2 * Real.pi * I * (mu - lam) * (σ + I * b⁻¹))) *
                (2 * sinh (Real.pi * b⁻¹ * x) * (-modKBar b σ * (1 - modZBar b σ)) *
                  modPsi b (σ + I * b⁻¹) x) := by rw [hphase_add, hdiff]
          _ = _ := by ring
      rw [hnum, div_div]
      simp only [← mul_div_assoc]
      rw [div_eq_div_iff (mul_ne_zero hsinh0 (mul_ne_zero hz (mul_ne_zero h1z hpi)))
        (mul_ne_zero hz hpi)]
      ring
  · intro hz1 hpi
    have hpoch : qPochhammerInf (modZBar b (σ - I * b⁻¹)) (modQBar b ^ 2) =
        (1 - (modQBar b)⁻¹ ^ 2 * modZBar b σ) *
          qPochhammerInf (modZBar b σ) (modQBar b ^ 2) := by
      rw [modZBar_sub_I_div, qPochhammerInf_eq_mul_shift hqb2]
      congr 2; field_simp [hqb0]
    have hnz : 1 - (modQBar b)⁻¹ ^ 2 * modZBar b σ ≠ 0 := by
      intro h; apply hz1
      have h1 : (modQBar b)⁻¹ ^ 2 * modZBar b σ = 1 := (sub_eq_zero.mp h).symm
      rw [mul_comm, ← eq_div_iff (pow_ne_zero 2 (inv_ne_zero hqb0))] at h1
      simpa [inv_pow] using h1
    have hk_sub : (modQBar b)⁻¹ * modKBar b (σ - I * b⁻¹) - (modKBar b (σ - I * b⁻¹))⁻¹ =
        modKBar b σ * (1 - (modQBar b)⁻¹ ^ 2 * modZBar b σ) := by
      rw [modKBar_sub_I_div, modZBar_eq b σ]
      field_simp [hqb0, modKBar_ne_zero b σ]
    dsimp only [normMat]
    rw [modRepMFBarEMinus_apply, hk_sub, hpoch, modZ_sub_I_div hb0]
    by_cases hz : qPochhammerInf (modZ b σ) (modQ b ^ 2) = 0
    · simp [hz]
    · have hdiff := modPsi_emBar_diff_mul hbre hbim σ x
      simp only [modMatElem_def]
      have hnum : exp (2 * Real.pi * b⁻¹ * mu) *
            (modUBar b x *
                (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x - I * b⁻¹)) -
              (modUBar b x)⁻¹ *
                (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x + I * b⁻¹))) =
          2 * sinh (Real.pi * b⁻¹ * x) * modKBar b σ * exp (2 * Real.pi * b⁻¹ * lam) *
            (exp (2 * Real.pi * I * (mu - lam) * (σ - I * b⁻¹)) *
              modPsi b (σ - I * b⁻¹) x) := by
        calc exp (2 * Real.pi * b⁻¹ * mu) *
              (modUBar b x *
                  (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x - I * b⁻¹)) -
                (modUBar b x)⁻¹ *
                  (exp (2 * Real.pi * I * (mu - lam) * σ) * modPsi b σ (x + I * b⁻¹)))
            = (exp (2 * Real.pi * I * (mu - lam) * σ) * exp (2 * Real.pi * b⁻¹ * mu)) *
                (modUBar b x * modPsi b σ (x - I * b⁻¹) -
                  (modUBar b x)⁻¹ * modPsi b σ (x + I * b⁻¹)) := by ring
          _ = (exp (2 * Real.pi * b⁻¹ * lam) *
                exp (2 * Real.pi * I * (mu - lam) * (σ - I * b⁻¹))) *
                (2 * sinh (Real.pi * b⁻¹ * x) * modKBar b σ * modPsi b (σ - I * b⁻¹) x) := by
              rw [hphase_sub, hdiff]
          _ = _ := by ring
      rw [hnum, div_div]
      simp only [← mul_div_assoc]
      rw [div_eq_div_iff (mul_ne_zero hsinh0 (mul_ne_zero hz hpi))
        (mul_ne_zero hz (mul_ne_zero hnz hpi))]
      ring

private lemma zpow_neg_one_sq (m : ℤ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast _ 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]

private lemma thetaH_eq_zero_of_sq_eq_qpow {q u : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (m : ℤ) (hu : u ^ 2 = (q ^ 2) ^ m) : thetaH q u = 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q, hq]
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hu
    rcases eq_or_ne k 0 with rfl | hk
    · rw [pow_zero] at hu
      rw [thetaH_def, hu, qPochhammerInf_one_left, mul_zero, zero_mul, zero_mul]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hinv : q ^ 2 * u⁻¹ ^ 2 = (q ^ 2) ^ (-((k : ℤ) - 1)) := by
        calc q ^ 2 * u⁻¹ ^ 2
            = (q ^ 2) ^ (1 : ℤ) * (q ^ 2) ^ (-(k : ℤ)) := by
              rw [zpow_one, inv_pow, hu, ← zpow_natCast (q ^ 2) k, ← zpow_neg]
          _ = (q ^ 2) ^ (1 + -(k : ℤ)) := (zpow_add₀ hq20 1 (-(k : ℤ))).symm
          _ = (q ^ 2) ^ (-((k : ℤ) - 1)) := by congr 1; ring
      have heq := qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2 * u⁻¹ ^ 2) (k - 1)
      have hzero : qPochhammerInf (q ^ 2 * u⁻¹ ^ 2 * (q ^ 2) ^ (k - 1)) (q ^ 2) = 0 := by
        rw [hinv, ← zpow_natCast (q ^ 2) (k - 1), ← zpow_add₀ hq20,
          show -((k : ℤ) - 1) + ((k - 1 : ℕ) : ℤ) = 0 by
            rw [Int.ofNat_sub hk1]; push_cast; ring,
          zpow_zero, qPochhammerInf_one_left]
      rw [hzero, mul_zero] at heq
      rw [thetaH_def, heq, mul_zero, zero_mul]
  | negSucc k =>
    have heq := qPochhammerInf_eq_qPochhammer_mul hq2 (u ^ 2) (k + 1)
    have hzero : qPochhammerInf (u ^ 2 * (q ^ 2) ^ (k + 1)) (q ^ 2) = 0 := by
      rw [hu, Int.negSucc_eq, ← zpow_natCast (q ^ 2) (k + 1), ← zpow_add₀ hq20,
        show -((k : ℤ) + 1) + ((k + 1 : ℕ) : ℤ) = 0 by push_cast; ring,
        zpow_zero, qPochhammerInf_one_left]
    rw [hzero, mul_zero] at heq
    rw [thetaH_def, heq, mul_zero, zero_mul, zero_mul]

/-- Pole cancellation (Proposition 6.1, eq. 6.15): at every simple lattice zero
$x = i(b m + b^{-1} n)$ ($m, n \in \mathbb{Z}$) of the denominator $\mathsf{H}(u; q)$ of
$G(x)$, the numerator `modPsiNum` vanishes identically. -/
theorem modPsiNum_pole_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (σ : ℂ) (m n : ℤ) :
    let x := I * (b * m + b⁻¹ * n)
    thetaH (modQ b) (modU b x) = 0 ∧ modPsiNum b σ x = 0 := by
  intro x
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  have hu : modU b x = (-1 : ℂ) ^ n * modQ b ^ m := by
    rw [modU_def, modQ_def, ← exp_int_mul,
      show (-1 : ℂ) ^ n = exp ((n : ℂ) * (I * Real.pi)) by
        rw [exp_int_mul, mul_comm I, exp_pi_mul_I],
      ← exp_add]
    congr 1; simp only [x]; field_simp [hb0]; ring
  have hub : modUBar b x = (-1 : ℂ) ^ m * modQBar b ^ (-n) := by
    rw [modUBar_def, modQBar_def, ← exp_int_mul,
      show (-1 : ℂ) ^ m = exp ((m : ℂ) * (I * Real.pi)) by
        rw [exp_int_mul, mul_comm I, exp_pi_mul_I],
      ← exp_add]
    congr 1; simp only [x]; push_cast; field_simp [hb0]
  have husq : modU b x ^ 2 = (modQ b ^ 2) ^ m := by
    rw [hu, mul_pow, zpow_neg_one_sq, one_mul, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm m _]
  have hTheta0 : thetaH (modQ b) (modU b x) = 0 := thetaH_eq_zero_of_sq_eq_qpow hq hq0 m husq
  have hexp2 : exp (2 * I * Real.pi * σ * x) = modZ b σ ^ m * modZBar b σ ^ n := by
    rw [modZ_def, modZBar_def, ← exp_int_mul, ← exp_int_mul, ← exp_add]
    congr 1; simp only [x]; linear_combination (2 * Real.pi * σ * (b * m + b⁻¹ * n)) * I_sq
  have hep_split : exp (I * Real.pi * σ * x) =
      exp (2 * I * Real.pi * σ * x) * exp (-I * Real.pi * σ * x) := by
    rw [← exp_add]; congr 1; ring
  have hchi_flip : ∀ (q' z' sgn : ℂ) (k : ℤ), sgn ^ 2 = 1 →
      chiFn q' (sgn * q' ^ k) z' = chiFn q' (q' ^ k) z' := by
    intro q' z' sgn k hsgn
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> simp [chiFn_neg_u]
  have hchi_u : chiFn (modQ b) (modU b x) (modZ b σ) =
      chiFn (modQ b) (modQ b ^ m) (modZ b σ) := by
    rw [hu]; exact hchi_flip _ _ _ _ (zpow_neg_one_sq n)
  have hchi_ui : chiFn (modQ b) (modU b x)⁻¹ (modZ b σ) =
      modZ b σ ^ m * chiFn (modQ b) (modQ b ^ m) (modZ b σ) := by
    rw [hu, mul_inv, ← zpow_neg (modQ b) m,
      hchi_flip _ _ _ (-m) (by rw [inv_pow, zpow_neg_one_sq, inv_one]),
      chiFn_pow_neg_eq hq hq0 (modZ_ne_zero b σ) m]
  have hchi_ub : chiFn (modQBar b) (modUBar b x) (modZBar b σ) =
      modZBar b σ ^ n * chiFn (modQBar b) (modQBar b ^ n) (modZBar b σ) := by
    rw [hub, hchi_flip _ _ _ (-n) (zpow_neg_one_sq m),
      chiFn_pow_neg_eq hqb hqb0 (modZBar_ne_zero b σ) n]
  have hchi_ubi : chiFn (modQBar b) (modUBar b x)⁻¹ (modZBar b σ) =
      chiFn (modQBar b) (modQBar b ^ n) (modZBar b σ) := by
    rw [hub, mul_inv, ← zpow_neg (modQBar b) (-n), neg_neg,
      hchi_flip _ _ _ n (by rw [inv_pow, zpow_neg_one_sq, inv_one])]
  refine ⟨hTheta0, ?_⟩
  rw [modPsiNum_def, hep_split, hexp2, hchi_u, hchi_ui, hchi_ub, hchi_ubi]
  ring

/-- Second-order zeros of the measure $(z; q^2)_\infty (\overline{z}; \overline{q}^2)_\infty$
and vanishing of $\Psi(\sigma, x)$ at $\sigma = i(b - b^{-1}) n$ ($n \in \mathbb{N}$,
Section 6.2 Comment, eq. 6.16). -/
theorem modMFNorm_second_order_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (n : ℕ) (x : ℂ) :
    let σ := I * (b - b⁻¹) * (n : ℂ)
    qPochhammerInf (modZ b σ) (modQ b ^ 2) = 0 ∧
    qPochhammerInf (modZBar b σ) (modQBar b ^ 2) = 0 ∧
    modPsiNum b σ x = 0 ∧ modPsi b σ x = 0 := by
  intro σ
  have hb0 : b ≠ 0 := mod_b_ne_zero_of_pos hbre
  have hq : ‖modQ b‖ < 1 := norm_modQ_lt_one hbre hbim
  have hqb : ‖modQBar b‖ < 1 := norm_modQBar_lt_one hbre hbim
  have hq0 : modQ b ≠ 0 := modQ_ne_zero b
  have hqb0 : modQBar b ≠ 0 := modQBar_ne_zero b
  have hq2 : ‖modQ b ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (modQ b), hq]
  have hqb2 : ‖modQBar b ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (modQBar b), hqb]
  have hz : modZ b σ = modQ b ^ (-(2 * (n : ℤ))) := by
    rw [modZ_def, modQ_def, ← exp_int_mul,
      show -2 * Real.pi * b * σ =
          (-(2 * (n : ℤ)) : ℤ) * (I * Real.pi * b ^ 2) + (n : ℕ) * (2 * Real.pi * I) by
        dsimp only [σ]; push_cast; field_simp [hb0]; ring,
      exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]
  have hzb : modZBar b σ = modQBar b ^ (-(2 * (n : ℤ))) := by
    rw [modZBar_def, modQBar_def, ← exp_int_mul,
      show -2 * Real.pi * b⁻¹ * σ =
          (-(2 * (n : ℤ)) : ℤ) * (-I * Real.pi * b⁻¹ ^ 2) + (n : ℕ) * -(2 * Real.pi * I) by
        dsimp only [σ]; push_cast; field_simp [hb0]; ring,
      exp_add, exp_nat_mul, exp_neg, exp_two_pi_mul_I, inv_one, one_pow, mul_one]
  have hp1 : qPochhammerInf (modZ b σ) (modQ b ^ 2) = 0 := by
    have heq := qPochhammerInf_eq_qPochhammer_mul hq2 (modZ b σ) n
    have hzero : qPochhammerInf (modZ b σ * (modQ b ^ 2) ^ n) (modQ b ^ 2) = 0 := by
      rw [hz, ← pow_mul, ← zpow_natCast (modQ b) (2 * n), ← zpow_add₀ hq0,
        show -(2 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; ring,
        zpow_zero, qPochhammerInf_one_left]
    rw [heq, hzero, mul_zero]
  have hp2 : qPochhammerInf (modZBar b σ) (modQBar b ^ 2) = 0 := by
    have heq := qPochhammerInf_eq_qPochhammer_mul hqb2 (modZBar b σ) n
    have hzero : qPochhammerInf (modZBar b σ * (modQBar b ^ 2) ^ n) (modQBar b ^ 2) = 0 := by
      rw [hzb, ← pow_mul, ← zpow_natCast (modQBar b) (2 * n), ← zpow_add₀ hqb0,
        show -(2 * (n : ℤ)) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; ring,
        zpow_zero, qPochhammerInf_one_left]
    rw [heq, hzero, mul_zero]
  have hexp_p : exp (I * Real.pi * σ * x) = (modU b x)⁻¹ ^ n * modUBar b x ^ n := by
    rw [modU_def, modUBar_def, ← exp_neg, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1; dsimp only [σ]
    linear_combination (Real.pi * (b - b⁻¹) * (n : ℂ) * x) * I_sq
  have hexp_m : exp (-I * Real.pi * σ * x) = modU b x ^ n * (modUBar b x)⁻¹ ^ n := by
    rw [modU_def, modUBar_def, ← exp_neg, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1; dsimp only [σ]
    linear_combination -(Real.pi * (b - b⁻¹) * (n : ℂ) * x) * I_sq
  have hu0 : modU b x ≠ 0 := modU_ne_zero b x
  have hub0 : modUBar b x ≠ 0 := modUBar_ne_zero b x
  have hnum0 : modPsiNum b σ x = 0 := by
    rw [modPsiNum_def, hz, hzb, hexp_p, hexp_m,
      chiFn_pow_neg_two_mul hq hq0 hu0 n,
      chiFn_pow_neg_two_mul hq hq0 (inv_ne_zero hu0) n,
      chiFn_pow_neg_two_mul hqb hqb0 (inv_ne_zero hub0) n,
      chiFn_pow_neg_two_mul hqb hqb0 hub0 n,
      polyP_inv (modQ b) n (modU b x), polyP_inv (modQBar b) n (modUBar b x)]
    ring
  refine ⟨hp1, hp2, hnum0, ?_⟩
  rw [modPsi_def, hnum0, mul_zero]

/-! #### Case-1 Erratum for eq. (6.7) (`MV`): $S(x)$ vs. $2 \sinh(\pi b x)$ -/

/-- Literal eq. (6.7) $\mathcal{K}$-operator with $S(x)$ (`modS`) in place of $2\sinh(\pi b x)$. -/
noncomputable def modRepMVWithSK (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (2 * Real.pi * b * ω) *
    (f (x - I * b) / modS b (x - I * b) - f (x + I * b) / modS b (x + I * b))
  map_add' _ _ := (by ext x; simp [add_div, mul_sub]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)

/-- Literal eq. (6.7) $\mathcal{K}'$-operator with $S(x)$ (`modS`) in place of $2\sinh(\pi b x)$. -/
noncomputable def modRepMVWithSKPrime (b ω : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (-2 * Real.pi * b * ω) *
    (f (x - I * b) / modS b (x - I * b) - f (x + I * b) / modS b (x + I * b))
  map_add' _ _ := (by ext x; simp [add_div, mul_sub]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)

/-- Literal eq. (6.7) $\mathcal{E}^+$-operator with $S(x)$ (`modS`) instead of
$2\sinh(\pi b x)$. -/
noncomputable def modRepMVWithSEPlus (b μ : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (-2 * Real.pi * b * μ) *
    (modU b (x + I * b) * f (x + I * b) / modS b (x + I * b) -
      (modU b (x - I * b))⁻¹ * f (x - I * b) / modS b (x - I * b))
  map_add' _ _ := (by ext x; simp [mul_add, add_div]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)

/-- Literal eq. (6.7) $\mathcal{E}^-$-operator with $S(x)$ (`modS`) instead of
$2\sinh(\pi b x)$. -/
noncomputable def modRepMVWithSEMinus (b μ : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := exp (2 * Real.pi * b * μ) *
    (modU b (x - I * b) * f (x - I * b) / modS b (x - I * b) -
      (modU b (x + I * b))⁻¹ * f (x + I * b) / modS b (x + I * b))
  map_add' _ _ := (by ext x; simp [mul_add, add_div]; ring)
  map_smul' _ _ := (by ext x; simp [mul_div_assoc]; ring)

private lemma mod_sinh_pi_mul_I : sinh (Real.pi * I) = 0 := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [mul_zero, two_sinh, exp_pi_mul_I, exp_neg, exp_pi_mul_I, inv_neg, inv_one, sub_self]

private lemma mod_cosh_pi_mul_I : cosh (Real.pi * I) = -1 := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [two_cosh, exp_pi_mul_I, exp_neg, exp_pi_mul_I, inv_neg, inv_one]; ring

private lemma modS_shift_eq {b : ℂ} (hb : b ≠ 0) (y : ℂ) :
    modS b (y + I * b) = -(2 * sinh (Real.pi * b * (y + I * b))) * sinh (Real.pi * b⁻¹ * y) ∧
    modS b (y - I * b) = -(2 * sinh (Real.pi * b * (y - I * b))) * sinh (Real.pi * b⁻¹ * y) := by
  have h1 : Real.pi * b⁻¹ * (y + I * b) = Real.pi * b⁻¹ * y + Real.pi * I := by
    field_simp [hb]
  have h2 : Real.pi * b⁻¹ * (y - I * b) = Real.pi * b⁻¹ * y - Real.pi * I := by
    field_simp [hb]
  have hs1 : sinh (Real.pi * b⁻¹ * y + Real.pi * I) = -sinh (Real.pi * b⁻¹ * y) := by
    rw [sinh_add, mod_sinh_pi_mul_I, mod_cosh_pi_mul_I]; ring
  have hs2 : sinh (Real.pi * b⁻¹ * y - Real.pi * I) = -sinh (Real.pi * b⁻¹ * y) := by
    rw [sinh_sub, mod_sinh_pi_mul_I, mod_cosh_pi_mul_I]; ring
  refine ⟨?_, ?_⟩
  · rw [modS_def, h1, hs1]; ring
  · rw [modS_def, h2, hs2]; ring

private lemma sinh_shift_pair_neg {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    sinh (Real.pi * b⁻¹ * (x + I * b)) = -sinh (Real.pi * b⁻¹ * x) ∧
    sinh (Real.pi * b⁻¹ * (x - I * b)) = -sinh (Real.pi * b⁻¹ * x) := by
  have h1 : Real.pi * b⁻¹ * (x + I * b) = Real.pi * b⁻¹ * x + Real.pi * I := by
    field_simp [hb]
  have h2 : Real.pi * b⁻¹ * (x - I * b) = Real.pi * b⁻¹ * x - Real.pi * I := by
    field_simp [hb]
  refine ⟨?_, ?_⟩
  · rw [h1, sinh_add, mod_sinh_pi_mul_I, mod_cosh_pi_mul_I]; ring
  · rw [h2, sinh_sub, mod_sinh_pi_mul_I, mod_cosh_pi_mul_I]; ring

/-- Case-1 counterexample to literal eq. (6.7) (`MV`): substituting $S(x)$ (`modS`) instead of
$2\sinh(\pi b x)$ violates the $q$-oscillator relation
$\mathcal{E}^+\mathcal{E}^- = 1 - q^{-1}\mathcal{K}\mathcal{K}'$ at $b = 1 + i$, $x = 1/3$,
for arbitrary $\omega, \mu \in \mathbb{C}$ (and constant test function $f \equiv 1$).
Comparing against `modRepMV` (which uses $2\sinh(\pi b x)$) shows `LHS - RHS` equals
$-(1 + (\sinh(\pi b^{-1} x)^2)^{-1}) f(x) \neq 0$. -/
theorem errata_eq_6_7_counterexample (ω μ : ℂ) :
    let b : ℂ := 1 + I
    let x : ℂ := 1 / 3
    let f : ℂ → ℂ := fun _ => 1
    (modRepMVWithSEPlus b μ * modRepMVWithSEMinus b μ) f x ≠
      f x - (modQ b)⁻¹ * (modRepMVWithSK b ω * modRepMVWithSKPrime b ω) f x := by
  intro b x f
  have hb0 : b ≠ 0 := by intro h; simpa [b] using congrArg Complex.re h
  have hreg' : ∀ k : ℤ, sinh (Real.pi * b * (x + (k : ℂ) * I * b)) ≠ 0 := by
    intro k hk
    obtain ⟨m, hm⟩ := (exp_eq_one_iff.mp (show exp (2 * (Real.pi * b * (x + k * I * b))) = 1 by
      have h2 := sub_eq_zero.mp (by rw [← two_sinh, hk]; ring)
      rw [two_mul, exp_add]; nth_rw 2 [h2]; rw [← exp_add]; simp))
    have hline : Real.pi * b * (x + (k : ℂ) * I * b) = Real.pi * b * ((m : ℂ) * (I / b)) := by
      rw [mul_assoc (Real.pi : ℂ) b ((m : ℂ) * (I / b)), mul_left_comm b (m : ℂ),
        mul_div_cancel₀ _ hb0]
      linear_combination (1 / 2 : ℂ) * hm
    have hquot := mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hb0) hline
    have hre := congrArg Complex.re (congrArg (· * 6) hquot)
    rw [show I / b = b / 2 by
        dsimp only [b]; rw [div_eq_iff hb0]; linear_combination -(1 / 2 : ℂ) * I_sq,
      show ((x + (k : ℂ) * I * b) * 6).re = 2 - 6 * (k : ℝ) by
        dsimp only [b, x]; simp [mul_re]; ring,
      show ((m : ℂ) * (b / 2) * 6).re = 3 * (m : ℝ) by
        dsimp only [b]; simp [mul_re]; ring] at hre
    exact absurd (by exact_mod_cast hre : (2 : ℤ) - 6 * k = 3 * m) (by omega)
  have hK : ∀ g y, modRepMVWithSK b ω g y = -(sinh (Real.pi * b⁻¹ * y))⁻¹ * modRepMVK b ω g y := by
    intro g y
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 y
    dsimp only [modRepMVWithSK, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp, hm, modRepMVK_apply]
    ring
  have hKp : ∀ g y,
      modRepMVWithSKPrime b ω g y =
        -(sinh (Real.pi * b⁻¹ * y))⁻¹ * modRepMVKPrime b ω g y := by
    intro g y
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 y
    dsimp only [modRepMVWithSKPrime, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp, hm, modRepMVKPrime_apply]
    ring
  have hEp : ∀ g y,
      modRepMVWithSEPlus b μ g y =
        -(sinh (Real.pi * b⁻¹ * y))⁻¹ * modRepMVEPlus b μ g y := by
    intro g y
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 y
    dsimp only [modRepMVWithSEPlus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp, hm, modRepMVEPlus_apply]
    ring
  have hEm : ∀ g y,
      modRepMVWithSEMinus b μ g y =
        -(sinh (Real.pi * b⁻¹ * y))⁻¹ * modRepMVEMinus b μ g y := by
    intro g y
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 y
    dsimp only [modRepMVWithSEMinus, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp, hm, modRepMVEMinus_apply]
    ring
  have hcompEpEm :
      (modRepMVWithSEPlus b μ * modRepMVWithSEMinus b μ) f x =
        -(sinh (Real.pi * b⁻¹ * x) ^ 2)⁻¹ * (modRepMVEPlus b μ * modRepMVEMinus b μ) f x := by
    rw [mul_apply_eq_comp]
    dsimp only [modRepMVWithSEPlus, LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 x
    obtain ⟨hsp, hsm⟩ := sinh_shift_pair_neg hb0 x
    rw [hp, hm, hEm _ (x + I * b), hEm _ (x - I * b), hsp, hsm,
      mul_apply_eq_comp, modRepMVEPlus_apply]
    ring
  have hcompKKp :
      (modRepMVWithSK b ω * modRepMVWithSKPrime b ω) f x =
        -(sinh (Real.pi * b⁻¹ * x) ^ 2)⁻¹ * (modRepMVK b ω * modRepMVKPrime b ω) f x := by
    rw [mul_apply_eq_comp]
    dsimp only [modRepMVWithSK, LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨hp, hm⟩ := modS_shift_eq hb0 x
    obtain ⟨hsp, hsm⟩ := sinh_shift_pair_neg hb0 x
    rw [hp, hm, hKp _ (x - I * b), hKp _ (x + I * b), hsp, hsm,
      mul_apply_eq_comp, modRepMVK_apply]
    ring
  rw [hcompEpEm, hcompKKp, modRepMV_ep_em_at b ω μ f x hreg']
  intro heq
  have hfx : f x = 1 := rfl
  have hlin : (-(sinh (Real.pi * b⁻¹ * x) ^ 2)⁻¹ - 1) * f x = 0 := by
    linear_combination heq
  rw [hfx, mul_one, sub_eq_zero] at hlin
  have hnz : sinh (Real.pi * b⁻¹ * x) ^ 2 ≠ 0 := by
    intro h0; rw [h0, inv_zero, neg_zero] at hlin; exact one_ne_zero hlin.symm
  have hsq : sinh (Real.pi * b⁻¹ * x) ^ 2 = -1 := by
    have := congrArg (· * sinh (Real.pi * b⁻¹ * x) ^ 2) hlin
    rw [neg_mul, inv_mul_cancel₀ hnz, one_mul] at this
    exact this.symm
  have hcosh0 : cosh (Real.pi * b⁻¹ * x) ^ 2 = 0 := by
    linear_combination hsq + cosh_sq_sub_sinh_sq (Real.pi * b⁻¹ * x)
  have hcosh_eq : cosh (Real.pi * b⁻¹ * x) = 0 := sq_eq_zero_iff.mp hcosh0
  have harg : Real.pi * b⁻¹ * x = (Real.pi / 6 : ℝ) - (Real.pi / 6 : ℝ) * I := by
    have hbinv : (1 + I : ℂ)⁻¹ = (1 - I) / 2 := by
      rw [inv_eq_one_div,
        div_eq_div_iff (fun h => by simpa using congrArg Complex.re h) two_ne_zero]
      linear_combination I_sq
    dsimp only [b, x]
    rw [hbinv]; push_cast; ring
  have hre : (cosh (Real.pi * b⁻¹ * x)).re =
      Real.cosh (Real.pi / 6) * Real.cos (Real.pi / 6) := by
    rw [harg, sub_eq_add_neg, cosh_add,
      show -(↑(Real.pi / 6) * I) = (↑(-(Real.pi / 6)) : ℂ) * I by push_cast; ring,
      cosh_mul_I, sinh_mul_I, add_re, ← mul_assoc (sinh _), mul_I_re, mul_re, mul_im]
    simp only [cosh_ofReal_re, cosh_ofReal_im, cos_ofReal_re, cos_ofReal_im,
      sinh_ofReal_re, sinh_ofReal_im, sin_ofReal_re, sin_ofReal_im, Real.cos_neg]
    ring
  rw [hcosh_eq, zero_re] at hre
  have hpos : 0 < Real.cosh (Real.pi / 6) * Real.cos (Real.pi / 6) := by
    refine mul_pos (Real.cosh_pos _) ?_
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

end Prop61

/-! ### Section 6.3: Co-product Parameters $(A, B, \varepsilon) = (1, -1, -1)$ -/

section Section63

/-- $q$-lattice $\xi_m = \exp(\pi b (x_0 + m i b))$ along imaginary shifts $x_0 + m i b$. -/
noncomputable def modLattice (b x₀ : ℂ) (m : ℤ) : ℂˣ :=
  Units.mk0 (modU b (x₀ + (m : ℂ) * I * b)) (modU_ne_zero _ _)

@[simp] theorem modLattice_val (b x₀ : ℂ) (m : ℤ) :
    (modLattice b x₀ m : ℂ) = modU b (x₀ + (m : ℂ) * I * b) := by rfl

theorem modLattice_step (b x₀ : ℂ) (m : ℤ) :
    modLattice b x₀ (m + 1) = Units.mk0 (modQ b) (modQ_ne_zero b) * modLattice b x₀ m := by
  ext
  simp only [modLattice_val, Units.val_mul, Units.val_mk0]
  rw [show x₀ + ((m + 1 : ℤ) : ℂ) * I * b = (x₀ + (m : ℂ) * I * b) + I * b by
      push_cast; ring,
    modU_add_I_mul]

/-- Section 6.3 co-product parameters: with $A = 1$, $B = -1$, $\varepsilon = -1$ and
$q \mu' / \mu = \varepsilon z$ (i.e. $\mu / \mu' = -q / z$), any `V` satisfying `SatisfiesVReq` on
`modLattice b x₀` satisfies the diagonal co-product intertwining recursion `SatisfiesVBarReq`
(with $\varepsilon = -1$), and (away from zero denominators) `VIntertwines`. -/
theorem mod_coprod_vBarReq {b x₀ : ℂ} {μ μ' z : ℂˣ} {V : ℤ → ℤ → ℂ}
    (hlam : (modQ b : ℂ) * (μ' : ℂ) / (μ : ℂ) = (-1 : ℂ) * (z : ℂ))
    (hreq : SatisfiesVReq (Units.mk0 (modQ b) (modQ_ne_zero b)) μ μ'
      (modLattice b x₀) (fun _ => 1) (fun _ => -1) V) :
    SatisfiesVBarReq (-1 : ℂˣ) z (modLattice b x₀) V :=
  vBarReq_of_vReq (ε := (-1 : ℂˣ)) (by ext; simp)
    (by simpa [Units.val_neg, Units.val_one] using hlam) hreq

theorem mod_coprod_vIntertwines {b x₀ : ℂ} {μ μ' : ℂˣ} {V : ℤ → ℤ → ℂ}
    (hbr : ∀ m, qBracket (modLattice b x₀ m : ℂ) ≠ 0)
    (hd1 : ∀ m n, (modLattice b x₀ n : ℂ) -
      (modLattice b x₀ m : ℂ) * ((modQ b : ℂ) * (μ' : ℂ) / (μ : ℂ)) ≠ 0)
    (hd2 : ∀ m n, 1 - (modLattice b x₀ m : ℂ) * (modLattice b x₀ n : ℂ) *
      ((modQ b : ℂ) * (μ' : ℂ) / (μ : ℂ)) ≠ 0)
    (hreq : SatisfiesVReq (Units.mk0 (modQ b) (modQ_ne_zero b)) μ μ'
      (modLattice b x₀) (fun _ => 1) (fun _ => -1) V) :
    VIntertwines (Units.mk0 (modQ b) (modQ_ne_zero b)) μ μ'
      (modLattice b x₀) (fun _ => 1) (fun _ => -1) V :=
  vIntertwines_of_req (modLattice_step b x₀) hbr (fun _ => one_ne_zero)
    (fun _ => neg_ne_zero.mpr one_ne_zero) hd1 hd2 hreq

end Section63

end Papers.arxiv_2508_12537
