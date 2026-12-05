module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Direct sampling method to
   retrieve small objects from two-dimensional limited-aperture scattered field data",
   arXiv:2504.18036 (v1), https://arxiv.org/abs/2504.18036, DOI:
   https://doi.org/10.3390/math13182923. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18036.JacobiAngerArc

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mathematical Structure and Properties of the Single-Source DSM Indicator

This module formalizes Theorem 3.1 and Discussions 3.1–3.4
(`\label{discussion1}`–`\label{discussion4}`) of Won-Kwang Park, *Direct sampling method to
retrieve small objects from two-dimensional limited-aperture scattered field data*
(`arXiv:2504.18036v1`).

## Main declarations

* **Single-source structural kernels**:
  - `singleSourcePhi`: target-contribution integral $\Phi(\mathbf{r})$ involving
    $J_0(k\|\mathbf{r} - \mathbf{r}'\|) +
    \mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta_m, \alpha)$.
  - `singleSourcePsi`, `singleSourcePsiPaper`, `norm_singleSourcePsi_eq_norm_singleSourcePsiPaper`:
    converted-constant artifact term $\Psi(\mathbf{r})$ involving
    $J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta_m, \alpha)$, verifying equality
    of moduli between the phase-exact form and the unphased form.
  - `l2Inner_convertedMeasurement_rxTestVec_eq`: exact decomposition of
    $\langle \mathbb{S}(C, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})}$ into active
    and blocked receiver sums.
  - `norm_l2Inner_zero_C_sub_phi_le`, `norm_l2Inner_singleSource_sub_asymp_le`,
    `abs_classicalIndicator_sub_structure_le`, `abs_dsmIndicatorSingle_sub_structure_le`:
    **Theorem 3.1** (`\eqref{Structure_Single}`, `\eqref{Structure_InnerProduct}`) establishing the
    asymptotic Bessel-series structure of $\mathfrak{F}_{\mathrm{DSM}}(\mathbf{r}, m, C)$ in the
    far-field dense-aperture regime with explicit quantitative error bounds.
* **Analytical properties (`\label{discussion1}`–`\label{discussion4}`)**:
  - `singleSourceKernel_self`, `singleSourcePsi_at_zero`, `norm_singleSourcePsi_at_zero`,
    `norm_singleSourcePsi_le_at_zero`:
    target peak property $J_0(0) + \mathcal{E}_1(\mathbf{r}', \mathbf{r}', \vartheta_m, \alpha) = 1$
    and global origin peak inequality $\|\Psi(\mathbf{r})\| \le \|\Psi(\mathbf{0})\|$.
  - `tendsto_singleSourcePhi_nhdsGT_zero`, `singleSourcePhiBlindLimit`,
    `tendsto_singleSourcePhi_nhdsLT_pi`, `norm_singleSourcePhiBlindLimit_const`:
    elimination of $\mathcal{E}_1$ as $\alpha \to 0^+$ and constant modulus of $\Phi$ in the
    full-blind limit $\alpha \to \pi^-$.
  - `singleSource_target_dominates_of_norm_C_lt`, `singleSource_origin_dominates_of_norm_C_gt`,
    `singleSourcePhi_add_singleSourcePsi_zero_C`: critical threshold inequalities for $\|C\|$ and
    optimality of $C = 0$.

## Source correspondence

* `DSM.tex` (`arXiv:2504.18036v1`):
  - Section 3.2 (`\label{Theorem_Single}`, `\eqref{Structure_Single}`,
    `\eqref{Structure_InnerProduct}`, lines 267–337): `singleSourcePhi`, `singleSourcePsi`,
    `l2Inner_convertedMeasurement_rxTestVec_eq`, `norm_l2Inner_singleSource_sub_asymp_le`,
    `abs_dsmIndicatorSingle_sub_structure_le`.
  - Section 3.3 (`\label{discussion1}`–`\label{discussion4}`, lines 342–380):
    `singleSourceKernel_self`, `singleSourcePsi_at_zero`, `norm_singleSourcePsi_le_at_zero`,
    `tendsto_singleSourcePhi_nhdsGT_zero`, `singleSourcePhiBlindLimit`,
    `tendsto_singleSourcePhi_nhdsLT_pi`, `norm_singleSourcePhiBlindLimit_const`,
    `singleSource_target_dominates_of_norm_C_lt`, `singleSource_origin_dominates_of_norm_C_gt`,
    `singleSourcePhi_add_singleSourcePsi_zero_C`.

## Formalization Notes

See `README.md#formalization-notes` regarding the unit-modulus factor $(1 - i)e^{-ikQ}$ vs
$(1 + i)$ in $\Psi(\mathbf{r})$ (`DSM.tex` lines 275 and 333).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2504_18036

private lemma norm_one_sub_I_eq : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  norm_num

private lemma norm_cexp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-I * (x : ℂ))‖ = 1 := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### Single-source structural kernels $\Phi$ and $\Psi$ -/

/-- Target-contribution integral $\Phi(\mathbf{r})$ in Theorem 3.1 (`\eqref{Structure_Single}`,
line 273):
$$\Phi(\mathbf{r}) = \frac{k^2 \#[\mathcal{I}(m)]}{2\sqrt{kQ\pi}}
  \int_D \mathcal{O}(\mathbf{r}') G(\mathbf{p}_m, \mathbf{r}')
  \Big(J_0(k\|\mathbf{r} - \mathbf{r}'\|) +
  \mathcal{E}_1(\mathbf{r}, \mathbf{r}', \vartheta_m, \alpha)\Big)\,\mathrm{d}\mathbf{r}'.$$ -/
def singleSourcePhi (k Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (p_m : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((k ^ 2 * (activeCount : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
    ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
      ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α)

/-- Definitional unfolding of `singleSourcePhi`. -/
theorem singleSourcePhi_def (k Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (p_m : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePhi k Q activeCount D O p_m ϑ α r =
      ((k ^ 2 * (activeCount : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
        ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α) :=
  rfl

/-- Phase-exact converted-constant artifact term $\Psi_{\mathrm{exact}}(\mathbf{r})$ obtained by
dividing `\eqref{Structure_InnerProduct}` (`DSM.tex` line 333) by $\frac{i}{4\sqrt{kQ\pi}}$:
$$\Psi_{\mathrm{exact}}(\mathbf{r}) = -C (1 - i) e^{-i k Q} \#[\mathcal{J}(m)]
  \Big(J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta_m, \alpha)\Big).$$ -/
def singleSourcePsi (k Q : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -C * (1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) * (missingCount : ℂ) *
    ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α)

/-- Definitional unfolding of `singleSourcePsi`. -/
theorem singleSourcePsi_def (k Q : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePsi k Q missingCount C ϑ α r =
      -C * (1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) * (missingCount : ℂ) *
        ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α) :=
  rfl

/-- Unphased converted-constant term $\Psi(\mathbf{r})$ as written on line 275 of `DSM.tex`:
$$\Psi(\mathbf{r}) = -C (1 + i) \#[\mathcal{J}(m)]
  \Big(J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta_m, \alpha)\Big).$$ -/
def singleSourcePsiPaper (k : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -C * (1 + I) * (missingCount : ℂ) *
    ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α)

/-- Definitional unfolding lemma for `singleSourcePsiPaper`. -/
theorem singleSourcePsiPaper_def (k : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePsiPaper k missingCount C ϑ α r =
      -C * (1 + I) * (missingCount : ℂ) *
        ((Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α) := rfl

/-- Both forms of $\Psi(\mathbf{r})$ vanish identically when $C = 0$. -/
@[simp]
theorem singleSourcePsi_zero_C (k Q : ℝ) (missingCount : ℕ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePsi k Q missingCount 0 ϑ α r = 0 := by
  simp [singleSourcePsi]

/-- Unphased $\Psi(\mathbf{r})$ also vanishes identically when $C = 0$. -/
@[simp]
theorem singleSourcePsiPaper_zero_C (k : ℝ) (missingCount : ℕ) (ϑ α : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePsiPaper k missingCount 0 ϑ α r = 0 := by
  simp [singleSourcePsiPaper]

/-- Equality of moduli $\|\Psi_{\mathrm{exact}}(\mathbf{r})\| = \|\Psi(\mathbf{r})\| =
\sqrt{2}\|C\|\#[\mathcal{J}(m)]
|J_0(k\|\mathbf{r}\|) + \mathcal{E}_2(\mathbf{r}, \vartheta, \alpha)|$
for all parameters. -/
theorem norm_singleSourcePsi_eq_norm_singleSourcePsiPaper (k Q : ℝ) (missingCount : ℕ) (C : ℂ)
    (ϑ α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖singleSourcePsi k Q missingCount C ϑ α r‖ =
      ‖singleSourcePsiPaper k missingCount C ϑ α r‖ := by
  have h1mI : ‖(1 - I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have h1pI : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hexp : ‖Complex.exp (-I * ((k * Q : ℝ) : ℂ))‖ = 1 := by
    rw [show -I * ((k * Q : ℝ) : ℂ) = ((-(k * Q) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp only [singleSourcePsi, singleSourcePsiPaper, norm_mul, norm_neg, h1mI, h1pI, hexp, mul_one]

/-! ### Exact discrete inner product decomposition and Theorem 3.1 -/

/-- Exact decomposition of
$\langle \mathbb{S}(C, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})}$
into active-receiver and blocked-receiver sums (`DSM.tex` lines 302–305). -/
theorem l2Inner_convertedMeasurement_rxTestVec_eq {M N : ℕ} (uScat : Fin N → Fin M → ℂ)
    (k Q α : ℝ) (C : ℂ) (m : Fin M) (r : EuclideanSpace ℝ (Fin 2)) :
    l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r) =
      (∑ n ∈ activeRxSet M N α m, uScat n m * star (helmholtzGreen2D k (rxPos Q N n) r)) +
        C * ∑ n ∈ missingRxSet M N α m, star (helmholtzGreen2D k (rxPos Q N n) r) := by
  rw [l2Inner_def]
  simp_rw [convertedMeasurement_apply, rxTestVec_apply]
  have hsplit : ∀ n : Fin N,
      (if n ∈ activeRxSet M N α m then uScat n m else C) *
        star (helmholtzGreen2D k (rxPos Q N n) r) =
      (if n ∈ activeRxSet M N α m then
        uScat n m * star (helmholtzGreen2D k (rxPos Q N n) r)
      else 0) +
      (if n ∉ activeRxSet M N α m then
        C * star (helmholtzGreen2D k (rxPos Q N n) r)
      else 0) := by
    intro n
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hcompl : Finset.univ.filter (fun n : Fin N ↦ n ∉ activeRxSet M N α m) =
      missingRxSet M N α m := by
    ext n
    rw [Finset.mem_filter, mem_missingRxSet_iff]
    exact and_iff_right (Finset.mem_univ n)
  rw [hcompl, Finset.mul_sum, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Far-field conjugate Green's function approximation:
$\overline{G(Q\boldsymbol{\theta}, \mathbf{r})} \approx
-\frac{(1 - i)e^{-i k Q}}{4\sqrt{k Q \pi}}
e^{i k \langle \boldsymbol{\theta}, \mathbf{r}\rangle}$. -/
theorem exists_norm_star_helmholtzGreen2D_farField_sub_le {k rMax : ℝ} (hk : 0 < k)
    (hr : 0 ≤ rMax) :
    ∃ Q₀ ≥ 1, ∃ C ≥ 0, ∀ Q : ℝ, Q₀ ≤ Q → ∀ (θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)),
      ‖r‖ ≤ rMax →
      ‖star (helmholtzGreen2D k (Q • unitVec2D θ) r) -
          (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            Complex.exp (I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ))‖ ≤
        C * Q ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨Q₀, hQ₀, C, hC, hbd⟩ := exists_norm_helmholtzGreen2D_farField_sub_le hk hr
  refine ⟨Q₀, hQ₀, C, hC, fun Q hQ θ r hrm ↦ ?_⟩
  have hstar_rhs :
      (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
          (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
        Complex.exp (I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ)) =
      star ((-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
          (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
        Complex.exp (-I * ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ))) := by
    simp only [star_mul, star_div₀, star_add, star_neg, star_one, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.exp_conj, map_mul, map_neg]
    ring_nf
  rw [hstar_rhs, ← star_sub, norm_star]
  exact hbd Q hQ θ r hrm

/-- **Theorem 3.1 (Inner-product structure, `\eqref{Structure_InnerProduct}`)** for $C = 0$:
when $u_{\mathrm{scat}}(\mathbf{q}_n, \mathbf{p}_m) =
u_{\mathrm{scat}}^{\mathrm{Born}}(\mathbf{q}_n, \mathbf{p}_m)$
on a bounded measurable domain $D \subset B(0, r_{\max})$ and the active-receiver average
approximates the arc integral on $[\vartheta_m + \alpha, \vartheta_m + 2\pi - \alpha]$ within
$\delta_{\mathrm{quad}}$, the inner product
$\langle \mathbb{S}(0, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})}$ is within
$O(Q^{-3/2} + Q^{-1} \delta_{\mathrm{quad}})$ of $\frac{1}{4\sqrt{k Q \pi}} \Phi(\mathbf{r})$. -/
theorem norm_l2Inner_zero_C_sub_phi_le {k Q rMax M_O volD Gp_bound δ_quad : ℝ}
    (hk : 0 < k) (hQ : 1 ≤ Q) (hr : 0 ≤ rMax)
    (hMO : 0 ≤ M_O) (hvol : 0 ≤ volD) (hGp : 0 ≤ Gp_bound) (hδ : 0 ≤ δ_quad)
    {M N : ℕ} (m : Fin M) {α : ℝ} (hαπ : α < Real.pi)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hD_sub : ∀ r' ∈ D, ‖r'‖ ≤ rMax) (hD_vol : volume.real D ≤ volD)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (hO_bd : ∀ r' ∈ D, |O r'| ≤ M_O)
    (p_m : EuclideanSpace ℝ (Fin 2)) (hGp_bd : ∀ r' ∈ D, ‖helmholtzGreen2D k p_m r'‖ ≤ Gp_bound)
    (r : EuclideanSpace ℝ (Fin 2)) (hr_norm : ‖r‖ ≤ rMax)
    {C_ff : ℝ} (hC_ff : 0 ≤ C_ff)
    (hff_r : ∀ n : Fin N, ‖star (helmholtzGreen2D k (rxPos Q N n) r) -
        (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ))‖ ≤
      C_ff * Q ^ (-(3 / 2 : ℝ)))
    (hff_r' : ∀ (n : Fin N) (r' : EuclideanSpace ℝ (Fin 2)), r' ∈ D →
      ‖helmholtzGreen2D k (rxPos Q N n) r' -
          (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))‖ ≤
        C_ff * Q ^ (-(3 / 2 : ℝ)))
    {G_bound : ℝ} (hG : 0 ≤ G_bound)
    (hG_bd : ∀ (n : Fin N) (r' : EuclideanSpace ℝ (Fin 2)), r' ∈ D →
      ‖helmholtzGreen2D k (rxPos Q N n) r'‖ ≤ G_bound)
    (hint : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m) D)
    (hint_ff : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) D)
    (hint_exp : IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))) D)
    (hquad : ∀ r' ∈ D,
      ‖(∑ n ∈ activeRxSet M N α m,
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) -
        ((activeRxSet M N α m).card : ℂ) * (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))‖ ≤
      (activeRxSet M N α m).card * δ_quad) :
    let uScat_m : Fin N → Fin M → ℂ := fun n _ ↦
      bornScatteredField k D O (rxPos Q N n) p_m
    ‖l2Inner (convertedMeasurement uScat_m α 0 m) (rxTestVec k Q N r) -
        (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          singleSourcePhi k Q (activeRxSet M N α m).card D O p_m (txAngle M m) α r‖ ≤
      ((activeRxSet M N α m).card : ℝ) * k ^ 2 * M_O * Gp_bound * volD *
        (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
          (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
          (1 / (8 * k * Q * Real.pi)) * δ_quad) := by
  have _ := hr
  have _ := hr_norm
  have _ := hD_sub
  intro uScat_m
  rw [l2Inner_convertedMeasurement_rxTestVec_eq, zero_mul, add_zero]
  have hQ_pos : 0 < Q := by linarith
  have hkQpi_pos : 0 < k * Q * Real.pi := by positivity
  have hsqrt_pos : 0 < Real.sqrt (k * Q * Real.pi) := Real.sqrt_pos.mpr hkQpi_pos
  have hsqrt_ne : (Real.sqrt (k * Q * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  let A_q : ℂ := -(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
    (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))
  let A_p : ℂ := -(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
    (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))
  have hAq_norm : ‖A_q‖ = Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi)) := by
    dsimp only [A_q]
    rw [norm_div, norm_mul, norm_neg, norm_one_sub_I_eq, norm_cexp_neg_I_mul_ofReal, mul_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hAqAp : A_p * A_q = 1 / (8 * (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ)) := by
    dsimp only [A_p, A_q]
    have hexp : Complex.exp (I * ((k * Q : ℝ) : ℂ)) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have h1I : (-(1 + I : ℂ)) * (-(1 - I : ℂ)) = 2 := by
      linear_combination -I_sq
    have hsq : (Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * Q * Real.pi) : ℂ) =
        (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hkQpi_pos.le
    calc (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * Q * Real.pi) : ℂ)))
        = ((-(1 + I)) * (-(1 - I)) *
            (Complex.exp (I * ((k * Q : ℝ) : ℂ)) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)))) /
          (16 * ((Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * Q * Real.pi) : ℂ))) := by
          ring
      _ = (2 * 1) / (16 * ((k : ℂ) * (Q : ℂ) * (Real.pi : ℂ))) := by rw [h1I, hexp, hsq]
      _ = 1 / (8 * (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ)) := by ring
  have hApAq_norm : ‖A_p * A_q‖ = 1 / (8 * k * Q * Real.pi) := by
    rw [hAqAp, norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hQ_pos.le,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hphi_eq :
      (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
        singleSourcePhi k Q (activeRxSet M N α m).card D O p_m (txAngle M m) α r =
      (k : ℂ) ^ 2 * ((activeRxSet M N α m).card : ℂ) * (A_p * A_q) *
        ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
            ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
              Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))) := by
    simp only [singleSourcePhi, integral_activeArc_cexp_eq k r _ (txAngle M m) hαπ, hAqAp]
    have hsq : (Real.sqrt (k * Q * Real.pi) : ℂ) * (Real.sqrt (k * Q * Real.pi) : ℂ) =
        (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hkQpi_pos.le
    rw [← mul_assoc]
    congr 1
    push_cast
    rw [show 8 * (k : ℂ) * (Q : ℂ) * (Real.pi : ℂ) =
      8 * ((k : ℂ) * (Q : ℂ) * (Real.pi : ℂ)) by ring, ← hsq]
    field_simp [hsqrt_ne]
    ring
  let I_n (n : Fin N) : ℂ :=
    ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m
  let I_ff (n : Fin N) : ℂ :=
    ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
      (A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ)))
  let g_n (n : Fin N) : ℂ := star (helmholtzGreen2D k (rxPos Q N n) r)
  let g_ff (n : Fin N) : ℂ :=
    A_q * Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ))
  have hlhs_eq :
      (∑ n ∈ activeRxSet M N α m, uScat_m n m * star (helmholtzGreen2D k (rxPos Q N n) r)) =
      (k : ℂ) ^ 2 * ∑ n ∈ activeRxSet M N α m, I_n n * g_n n := by
    simp only [uScat_m, bornScatteredField_def, I_n, g_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_ff' : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        (A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ)))) D := by
    intro n
    have hfun : (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        (A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ)))) =
      fun r' ↦ A_p * ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
        Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) := by
      ext r'
      ring
    rw [hfun]
    exact (hint_ff n).const_mul A_p
  have hint_diff : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) D := by
    intro n
    have hfun : (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) =
        fun r' ↦ Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℂ)) *
          ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
            Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) := by
      ext r'
      rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
        ← Complex.exp_neg]
      have hexp_eq : Complex.exp (-(I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℂ))) =
          Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ)) := by
        congr 1
        push_cast
        ring
      rw [hexp_eq]
      ring
    rw [hfun]
    exact (hint_ff n).const_mul _
  have hT_eq : ∀ n : Fin N,
      I_ff n * g_ff n =
        (A_p * A_q) * ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ)) := by
    intro n
    dsimp only [I_ff, g_ff]
    rw [mul_comm _ (A_q * _), ← integral_const_mul]
    have hmul_eq : (A_p * A_q) * ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ)) =
        ∫ r' in D, (A_p * A_q) * ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) :=
      (integral_const_mul _ _).symm
    rw [hmul_eq]
    refine setIntegral_congr_fun hD_meas fun r' _ ↦ ?_
    rw [inner_sub_right, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv,
      ← Complex.exp_neg]
    have hexp_eq : Complex.exp (-(I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℂ))) =
        Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    have hexp_eq' : Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [hexp_eq, hexp_eq']
    ring
  have hIn_norm : ∀ n : Fin N, ‖I_n n‖ ≤ M_O * G_bound * Gp_bound * volD := by
    intro n
    dsimp only [I_n]
    calc ‖∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m‖
        ≤ (M_O * G_bound * Gp_bound) * volume.real D := by
          refine norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            helmholtzGreen2D_symm k r' p_m]
          exact mul_le_mul (mul_le_mul (hO_bd r' hr') (hG_bd n r' hr')
            (norm_nonneg _) hMO) (hGp_bd r' hr') (norm_nonneg _)
            (mul_nonneg hMO ((norm_nonneg _).trans (hG_bd n r' hr')))
      _ ≤ (M_O * G_bound * Gp_bound) * volD :=
          mul_le_mul_of_nonneg_left hD_vol (mul_nonneg (mul_nonneg hMO hG) hGp)
      _ = M_O * G_bound * Gp_bound * volD := by ring
  have hIn_diff : ∀ n : Fin N,
      ‖I_n n - I_ff n‖ ≤ M_O * Gp_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) * volD := by
    intro n
    dsimp only [I_n, I_ff]
    rw [← integral_sub (hint n) (hint_ff' n)]
    calc ‖∫ r' in D, ((O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m -
            (O r' : ℂ) * helmholtzGreen2D k p_m r' *
              (A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))))‖
        ≤ (M_O * Gp_bound * (C_ff * Q ^ (-(3 / 2 : ℝ)))) * volume.real D := by
          refine norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_
          have hfac :
              (O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m -
                (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                  (A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) =
              (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                (helmholtzGreen2D k (rxPos Q N n) r' -
                  A_p * Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) := by
            rw [helmholtzGreen2D_symm k r' p_m]
            ring
          rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul (hO_bd r' hr') (hGp_bd r' hr')
            (norm_nonneg _) hMO) (hff_r' n r' hr') (norm_nonneg _) (mul_nonneg hMO hGp)
      _ ≤ (M_O * Gp_bound * (C_ff * Q ^ (-(3 / 2 : ℝ)))) * volD :=
          mul_le_mul_of_nonneg_left hD_vol (mul_nonneg (mul_nonneg hMO hGp) (by positivity))
      _ = M_O * Gp_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) * volD := by ring
  have hgff_norm : ∀ n : Fin N, ‖g_ff n‖ = Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi)) := by
    intro n
    dsimp only [g_ff]
    have hexp : ‖Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ))‖ = 1 := by
      rw [show I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ) =
        ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hAq_norm, hexp, mul_one]
  have hterm_diff : ∀ n : Fin N,
      ‖I_n n * g_n n - I_ff n * g_ff n‖ ≤
        M_O * Gp_bound * volD *
          (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * (C_ff * Q ^ (-(3 / 2 : ℝ)))) := by
    intro n
    have hsplit : I_n n * g_n n - I_ff n * g_ff n =
        I_n n * (g_n n - g_ff n) + (I_n n - I_ff n) * g_ff n := by ring
    rw [hsplit]
    calc ‖I_n n * (g_n n - g_ff n) + (I_n n - I_ff n) * g_ff n‖
        ≤ ‖I_n n * (g_n n - g_ff n)‖ + ‖(I_n n - I_ff n) * g_ff n‖ := norm_add_le _ _
      _ = ‖I_n n‖ * ‖g_n n - g_ff n‖ + ‖I_n n - I_ff n‖ * ‖g_ff n‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (M_O * G_bound * Gp_bound * volD) * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (M_O * Gp_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) * volD) *
              (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) :=
          add_le_add
            (mul_le_mul (hIn_norm n) (hff_r n) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg hMO hG) hGp) hvol))
            (mul_le_mul (hIn_diff n) (hgff_norm n).le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg hMO hGp) (by positivity)) hvol))
      _ = M_O * Gp_bound * volD *
            (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
              (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
                (C_ff * Q ^ (-(3 / 2 : ℝ)))) := by ring
  have hquad_err :
      ‖(∑ n ∈ activeRxSet M N α m, I_ff n * g_ff n) -
          ((activeRxSet M N α m).card : ℂ) * (A_p * A_q) *
            ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
              (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                  Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))‖ ≤
        ((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
          ((1 / (8 * k * Q * Real.pi)) * δ_quad) := by
    simp_rw [hT_eq]
    have hint_sum : ∀ s : Finset (Fin N), IntegrableOn
        (fun r' ↦ ∑ n ∈ s, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) D := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hint_diff a).add ih
    have hsum_int :
        (∑ n ∈ activeRxSet M N α m, ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) =
        ∫ r' in D, ∑ n ∈ activeRxSet M N α m, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ)) := by
      induction activeRxSet M N α m using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [ih, integral_add (hint_diff a) (hint_sum s)]
    rw [← Finset.mul_sum, hsum_int]
    have hpull :
        ((activeRxSet M N α m).card : ℂ) * (A_p * A_q) *
          ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
            (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
              ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))) =
        (A_p * A_q) *
          ∫ r' in D, ((activeRxSet M N α m).card : ℂ) *
            ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
              (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                  Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun hD_meas fun r' _ ↦ by ring
    rw [hpull, ← mul_sub, ← integral_sub
      (hint_sum (activeRxSet M N α m)) (hint_exp.const_mul _),
      norm_mul, hApAq_norm]
    have hint_bd :
        ‖∫ r' in D, ((∑ n ∈ activeRxSet M N α m,
              (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) -
            ((activeRxSet M N α m).card : ℂ) *
              ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
                (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                  ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                    Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))))‖ ≤
          (M_O * Gp_bound * ((activeRxSet M N α m).card * δ_quad)) * volD := by
      calc ‖∫ r' in D, _‖
          ≤ (M_O * Gp_bound * ((activeRxSet M N α m).card * δ_quad)) * volume.real D := by
            refine norm_setIntegral_le_of_norm_le_const hD_fin.lt_top fun r' hr' ↦ ?_
            have hfac :
                (∑ n ∈ activeRxSet M N α m,
                    (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                      Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) -
                  ((activeRxSet M N α m).card : ℂ) *
                    ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
                      (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                        ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                          Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))) =
                (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                  ((∑ n ∈ activeRxSet M N α m,
                      Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) -
                    ((activeRxSet M N α m).card : ℂ) *
                      (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                        ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                          Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))) := by
              rw [← Finset.mul_sum]
              ring
            rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (mul_le_mul (hO_bd r' hr') (hGp_bd r' hr') (norm_nonneg _) hMO)
              (hquad r' hr') (norm_nonneg _) (mul_nonneg hMO hGp)
        _ ≤ (M_O * Gp_bound * ((activeRxSet M N α m).card * δ_quad)) * volD :=
            mul_le_mul_of_nonneg_left hD_vol (mul_nonneg (mul_nonneg hMO hGp) (by positivity))
    calc (1 / (8 * k * Q * Real.pi)) * ‖∫ r' in D, _‖
        ≤ (1 / (8 * k * Q * Real.pi)) *
            ((M_O * Gp_bound * ((activeRxSet M N α m).card * δ_quad)) * volD) := by
          gcongr
      _ = ((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
            ((1 / (8 * k * Q * Real.pi)) * δ_quad) := by ring
  rw [hlhs_eq, hphi_eq]
  have hcombine :
      (k : ℂ) ^ 2 * (∑ n ∈ activeRxSet M N α m, I_n n * g_n n) -
        (k : ℂ) ^ 2 * ((activeRxSet M N α m).card : ℂ) * (A_p * A_q) *
          ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
            (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
              ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))) =
      (k : ℂ) ^ 2 *
        ((∑ n ∈ activeRxSet M N α m, (I_n n * g_n n - I_ff n * g_ff n)) +
          ((∑ n ∈ activeRxSet M N α m, I_ff n * g_ff n) -
            ((activeRxSet M N α m).card : ℂ) * (A_p * A_q) *
              ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
                (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
                  ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
                    Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))))) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcombine, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
  have hsum_bd :
      ‖∑ n ∈ activeRxSet M N α m, (I_n n * g_n n - I_ff n * g_ff n)‖ ≤
        ((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
          (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
              (C_ff * Q ^ (-(3 / 2 : ℝ)))) := by
    calc ‖∑ n ∈ activeRxSet M N α m, (I_n n * g_n n - I_ff n * g_ff n)‖
        ≤ ∑ _n ∈ activeRxSet M N α m,
            M_O * Gp_bound * volD *
              (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
                (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
                  (C_ff * Q ^ (-(3 / 2 : ℝ)))) :=
          norm_sum_le_of_le _ fun n _ ↦ hterm_diff n
      _ = ((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
            (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
              (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
                (C_ff * Q ^ (-(3 / 2 : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  calc k ^ 2 * ‖_ + _‖
      ≤ k ^ 2 * (‖∑ n ∈ activeRxSet M N α m, (I_n n * g_n n - I_ff n * g_ff n)‖ + ‖_‖) := by
        gcongr
        exact norm_add_le _ _
    _ ≤ k ^ 2 * (((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
          (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
              (C_ff * Q ^ (-(3 / 2 : ℝ)))) +
          ((activeRxSet M N α m).card : ℝ) * M_O * Gp_bound * volD *
            ((1 / (8 * k * Q * Real.pi)) * δ_quad)) := by
        gcongr
    _ = ((activeRxSet M N α m).card : ℝ) * k ^ 2 * M_O * Gp_bound * volD *
          (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (1 / (8 * k * Q * Real.pi)) * δ_quad) := by ring

/-- **Theorem 3.1 (Full inner-product structure, `\eqref{Structure_InnerProduct}`)** for
arbitrary converted constant $C \in \mathbb{C}$ and $0 < \alpha < \pi$:
$$\left\|\langle \mathbb{S}(C, m), \mathbb{Q}(\mathbf{r}) \rangle_{\ell^2(\mathcal{Q})} -
  \frac{\Phi(\mathbf{r}) + \Psi_{\mathrm{exact}}(\mathbf{r})}{4\sqrt{k Q \pi}}\right\| \le
  \varepsilon_{\Phi} + \varepsilon_{\Psi}.$$ -/
theorem norm_l2Inner_singleSource_sub_asymp_le {k Q rMax M_O volD Gp_bound δ_quad δ_miss : ℝ}
    (hk : 0 < k) (hQ : 1 ≤ Q) (hr : 0 ≤ rMax)
    (hMO : 0 ≤ M_O) (hvol : 0 ≤ volD) (hGp : 0 ≤ Gp_bound)
    (hδ : 0 ≤ δ_quad) (hδ_miss : 0 ≤ δ_miss)
    {M N : ℕ} (m : Fin M) {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) (C : ℂ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (hD_sub : ∀ r' ∈ D, ‖r'‖ ≤ rMax) (hD_vol : volume.real D ≤ volD)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (hO_bd : ∀ r' ∈ D, |O r'| ≤ M_O)
    (p_m : EuclideanSpace ℝ (Fin 2)) (hGp_bd : ∀ r' ∈ D, ‖helmholtzGreen2D k p_m r'‖ ≤ Gp_bound)
    (r : EuclideanSpace ℝ (Fin 2)) (hr_norm : ‖r‖ ≤ rMax)
    {C_ff : ℝ} (hC_ff : 0 ≤ C_ff)
    (hff_r : ∀ n : Fin N, ‖star (helmholtzGreen2D k (rxPos Q N n) r) -
        (-(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
            (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ))‖ ≤
      C_ff * Q ^ (-(3 / 2 : ℝ)))
    (hff_r' : ∀ (n : Fin N) (r' : EuclideanSpace ℝ (Fin 2)), r' ∈ D →
      ‖helmholtzGreen2D k (rxPos Q N n) r' -
          (-(1 + I) * Complex.exp (I * ((k * Q : ℝ) : ℂ)) /
              (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))‖ ≤
        C_ff * Q ^ (-(3 / 2 : ℝ)))
    {G_bound : ℝ} (hG : 0 ≤ G_bound)
    (hG_bd : ∀ (n : Fin N) (r' : EuclideanSpace ℝ (Fin 2)), r' ∈ D →
      ‖helmholtzGreen2D k (rxPos Q N n) r'‖ ≤ G_bound)
    (hint : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k (rxPos Q N n) r' * helmholtzGreen2D k r' p_m) D)
    (hint_ff : ∀ n : Fin N, IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        Complex.exp (-I * ((k * ⟪unitVec2D (rxAngle N n), r'⟫_ℝ : ℝ) : ℂ))) D)
    (hint_exp : IntegrableOn
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))) D)
    (hquad : ∀ r' ∈ D,
      ‖(∑ n ∈ activeRxSet M N α m,
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r - r'⟫_ℝ : ℂ))) -
        ((activeRxSet M N α m).card : ℂ) * (((2 * Real.pi - 2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m + α)..(txAngle M m + 2 * Real.pi - α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ)))‖ ≤
      (activeRxSet M N α m).card * δ_quad)
    (hquad_miss :
      ‖(∑ n ∈ missingRxSet M N α m,
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℂ))) -
        ((missingRxSet M N α m).card : ℂ) * (((2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m - α)..(txAngle M m + α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ)))‖ ≤
      (missingRxSet M N α m).card * δ_miss) :
    let uScat_m : Fin N → Fin M → ℂ := fun n _ ↦
      bornScatteredField k D O (rxPos Q N n) p_m
    ‖l2Inner (convertedMeasurement uScat_m α C m) (rxTestVec k Q N r) -
        (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          (singleSourcePhi k Q (activeRxSet M N α m).card D O p_m (txAngle M m) α r +
            singleSourcePsi k Q (missingRxSet M N α m).card C (txAngle M m) α r)‖ ≤
      ((activeRxSet M N α m).card : ℝ) * k ^ 2 * M_O * Gp_bound * volD *
        (G_bound * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
          (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
          (1 / (8 * k * Q * Real.pi)) * δ_quad) +
      ‖C‖ * ((missingRxSet M N α m).card : ℝ) *
        (C_ff * Q ^ (-(3 / 2 : ℝ)) +
          (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * δ_miss) := by
  have _ := hδ_miss
  intro uScat_m
  have hphi_bd := norm_l2Inner_zero_C_sub_phi_le hk hQ hr hMO hvol hGp hδ m hαπ D hD_meas
    hD_fin hD_sub hD_vol O hO_bd p_m hGp_bd r hr_norm hC_ff hff_r hff_r' hG hG_bd hint hint_ff
    hint_exp hquad
  have hQ_pos : 0 < Q := by linarith
  have hkQpi_pos : 0 < k * Q * Real.pi := by positivity
  have hsqrt_pos : 0 < Real.sqrt (k * Q * Real.pi) := Real.sqrt_pos.mpr hkQpi_pos
  let A_q : ℂ := -(1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) /
    (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))
  have hAq_norm : ‖A_q‖ = Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi)) := by
    dsimp only [A_q]
    rw [norm_div, norm_mul, norm_neg, norm_one_sub_I_eq, norm_cexp_neg_I_mul_ofReal, mul_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hpsi_eq :
      (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
        singleSourcePsi k Q (missingRxSet M N α m).card C (txAngle M m) α r =
      C * ((missingRxSet M N α m).card : ℂ) * A_q *
        (((2 * α : ℝ) : ℂ)⁻¹ *
          ∫ θ in (txAngle M m - α)..(txAngle M m + α),
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))) := by
    rw [integral_missingArc_cexp_eq k r (txAngle M m) hα0]
    dsimp only [singleSourcePsi, A_q]
    ring
  have hmiss_bd :
      ‖C * (∑ n ∈ missingRxSet M N α m, star (helmholtzGreen2D k (rxPos Q N n) r)) -
          (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
            singleSourcePsi k Q (missingRxSet M N α m).card C (txAngle M m) α r‖ ≤
        ‖C‖ * ((missingRxSet M N α m).card : ℝ) *
          (C_ff * Q ^ (-(3 / 2 : ℝ)) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * δ_miss) := by
    rw [hpsi_eq]
    have hfac :
        C * (∑ n ∈ missingRxSet M N α m, star (helmholtzGreen2D k (rxPos Q N n) r)) -
          C * ((missingRxSet M N α m).card : ℂ) * A_q *
            (((2 * α : ℝ) : ℂ)⁻¹ *
              ∫ θ in (txAngle M m - α)..(txAngle M m + α),
                Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))) =
        C * ((∑ n ∈ missingRxSet M N α m,
              (star (helmholtzGreen2D k (rxPos Q N n) r) -
                A_q * Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ)))) +
            A_q * ((∑ n ∈ missingRxSet M N α m,
                Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℂ))) -
              ((missingRxSet M N α m).card : ℂ) *
                (((2 * α : ℝ) : ℂ)⁻¹ *
                  ∫ θ in (txAngle M m - α)..(txAngle M m + α),
                    Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))))) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hexp_congr :
          (∑ x ∈ missingRxSet M N α m,
            Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N x), r⟫_ℝ : ℝ) : ℂ))) =
          ∑ x ∈ missingRxSet M N α m,
            Complex.exp (I * (k : ℂ) * (⟪unitVec2D (rxAngle N x), r⟫_ℝ : ℂ)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1
        push_cast
        ring
      rw [hexp_congr]
      ring
    rw [hfac, norm_mul]
    have hsum1 :
        ‖∑ n ∈ missingRxSet M N α m,
            (star (helmholtzGreen2D k (rxPos Q N n) r) -
              A_q * Complex.exp (I * ((k * ⟪unitVec2D (rxAngle N n), r⟫_ℝ : ℝ) : ℂ)))‖ ≤
          ((missingRxSet M N α m).card : ℝ) * (C_ff * Q ^ (-(3 / 2 : ℝ))) := by
      calc ‖∑ n ∈ missingRxSet M N α m, _‖
          ≤ ∑ _n ∈ missingRxSet M N α m, C_ff * Q ^ (-(3 / 2 : ℝ)) :=
            norm_sum_le_of_le _ fun n _ ↦ hff_r n
        _ = ((missingRxSet M N α m).card : ℝ) * (C_ff * Q ^ (-(3 / 2 : ℝ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc ‖C‖ * ‖_ + _‖
        ≤ ‖C‖ * (‖∑ n ∈ missingRxSet M N α m, _‖ +
            ‖A_q * ((∑ n ∈ missingRxSet M N α m, _) - _)‖) := by
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖C‖ * (((missingRxSet M N α m).card : ℝ) * (C_ff * Q ^ (-(3 / 2 : ℝ))) +
            (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) *
              (((missingRxSet M N α m).card : ℝ) * δ_miss)) := by
          rw [norm_mul, hAq_norm]
          gcongr
      _ = ‖C‖ * ((missingRxSet M N α m).card : ℝ) *
            (C_ff * Q ^ (-(3 / 2 : ℝ)) +
              (Real.sqrt 2 / (4 * Real.sqrt (k * Q * Real.pi))) * δ_miss) := by ring
  have hsplit_all :
      l2Inner (convertedMeasurement uScat_m α C m) (rxTestVec k Q N r) -
        (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          (singleSourcePhi k Q (activeRxSet M N α m).card D O p_m (txAngle M m) α r +
            singleSourcePsi k Q (missingRxSet M N α m).card C (txAngle M m) α r) =
      (l2Inner (convertedMeasurement uScat_m α 0 m) (rxTestVec k Q N r) -
        (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          singleSourcePhi k Q (activeRxSet M N α m).card D O p_m (txAngle M m) α r) +
      (C * (∑ n ∈ missingRxSet M N α m, star (helmholtzGreen2D k (rxPos Q N n) r)) -
        (1 / (4 * (Real.sqrt (k * Q * Real.pi) : ℂ))) *
          singleSourcePsi k Q (missingRxSet M N α m).card C (txAngle M m) α r) := by
    rw [l2Inner_convertedMeasurement_rxTestVec_eq, l2Inner_convertedMeasurement_rxTestVec_eq]
    ring
  rw [hsplit_all]
  exact (norm_add_le _ _).trans (add_le_add hphi_bd hmiss_bd)

/-- Quantitative normalized-indicator approximation bound for `classicalIndicator` when
$\langle \mathbf{u}, \mathbf{v} \rangle_{\ell^2} \approx c \cdot W$:
$$\left|\frac{|\langle \mathbf{u}, \mathbf{v} \rangle|}{\|\mathbf{u}\|\|\mathbf{v}\|} -
  \frac{\|W\|}{M_{\max}}\right| \le
  \frac{\varepsilon_{\mathrm{ip}}}{\|\mathbf{u}\|\|\mathbf{v}\|} +
  \|W\|\left|\frac{c}{\|\mathbf{u}\|\|\mathbf{v}\|} - \frac{1}{M_{\max}}\right|.$$ -/
theorem abs_classicalIndicator_sub_structure_le {K : ℕ} (u v : Fin K → ℂ)
    (W : ℂ) {c M_max ε_ip : ℝ} (hc : 0 ≤ c) (hu : 0 < l2Norm u) (hv : 0 < l2Norm v)
    (hnorm : ‖l2Inner u v - (c : ℂ) * W‖ ≤ ε_ip) :
    |classicalIndicator u v - ‖W‖ / M_max| ≤
      ε_ip / (l2Norm u * l2Norm v) +
        ‖W‖ * |c / (l2Norm u * l2Norm v) - 1 / M_max| := by
  have hdenom_pos : 0 < l2Norm u * l2Norm v := mul_pos hu hv
  have hnum : |‖l2Inner u v‖ - c * ‖W‖| ≤ ε_ip := by
    calc |‖l2Inner u v‖ - c * ‖W‖|
        = |‖l2Inner u v‖ - ‖(c : ℂ) * W‖| := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      _ ≤ ‖l2Inner u v - (c : ℂ) * W‖ := abs_norm_sub_norm_le _ _
      _ ≤ ε_ip := hnorm
  have hsplit :
      classicalIndicator u v - ‖W‖ / M_max =
        (‖l2Inner u v‖ - c * ‖W‖) / (l2Norm u * l2Norm v) +
          ‖W‖ * (c / (l2Norm u * l2Norm v) - 1 / M_max) := by
    rw [classicalIndicator_def]
    field_simp [hdenom_pos.ne']
    ring
  rw [hsplit]
  calc |((‖l2Inner u v‖ - c * ‖W‖) / (l2Norm u * l2Norm v)) +
          ‖W‖ * (c / (l2Norm u * l2Norm v) - 1 / M_max)|
      ≤ |(‖l2Inner u v‖ - c * ‖W‖) / (l2Norm u * l2Norm v)| +
          |‖W‖ * (c / (l2Norm u * l2Norm v) - 1 / M_max)| := abs_add_le _ _
    _ = |‖l2Inner u v‖ - c * ‖W‖| / (l2Norm u * l2Norm v) +
          ‖W‖ * |c / (l2Norm u * l2Norm v) - 1 / M_max| := by
        rw [abs_div, abs_of_pos hdenom_pos, abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ε_ip / (l2Norm u * l2Norm v) +
          ‖W‖ * |c / (l2Norm u * l2Norm v) - 1 / M_max| := by
        gcongr

/-- **Theorem 3.1 (Normalized indicator approximation, `\eqref{Structure_Single}`)** (`DSM.tex`
line 270): specialization of `abs_classicalIndicator_sub_structure_le` to
$\mathfrak{F}_{\mathrm{DSM}}(\mathbf{r}, m, C)$ and $\Phi(\mathbf{r}) +
\Psi_{\mathrm{exact}}(\mathbf{r})$. -/
theorem abs_dsmIndicatorSingle_sub_structure_le {M N : ℕ} (uScat : Fin N → Fin M → ℂ)
    (k Q α : ℝ) (C : ℂ) (m : Fin M) (r : EuclideanSpace ℝ (Fin 2))
    (Φ Ψ : ℂ) {c M_max ε_ip : ℝ} (hc : 0 ≤ c)
    (hS : 0 < l2Norm (convertedMeasurement uScat α C m))
    (hQ : 0 < l2Norm (rxTestVec k Q N r))
    (hnorm : ‖l2Inner (convertedMeasurement uScat α C m) (rxTestVec k Q N r) -
      (c : ℂ) * (Φ + Ψ)‖ ≤ ε_ip) :
    |dsmIndicatorSingle uScat k Q α C m r - ‖Φ + Ψ‖ / M_max| ≤
      ε_ip / (l2Norm (convertedMeasurement uScat α C m) * l2Norm (rxTestVec k Q N r)) +
        ‖Φ + Ψ‖ *
          |c / (l2Norm (convertedMeasurement uScat α C m) * l2Norm (rxTestVec k Q N r)) -
            1 / M_max| :=
  abs_classicalIndicator_sub_structure_le _ _ _ hc hS hQ hnorm

/-! ### Analytical properties of the single-source indicator
(`\label{discussion1}`–`\label{discussion4}`) -/

/-- **Target peak property** (`\label{discussion1}`, line 343): at $\mathbf{r} = \mathbf{r}'$,
$J_0(k\|\mathbf{r} - \mathbf{r}'\|) + \mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}',
\vartheta, \alpha) = 1$. -/
theorem singleSourceKernel_self (k : ℝ) (r' : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) :
    (Real.besselJ 0 (k * ‖r' - r'‖) : ℂ) + disturbFactor1 k r' r' ϑ α = 1 := by
  simp [disturbFactor1_self]

/-- **Value of $\Psi_{\mathrm{exact}}$ at the origin** (`\label{discussion1}`, line 343):
$$\Psi_{\mathrm{exact}}(\mathbf{0}) = -C (1 - i) e^{-i k Q} \#[\mathcal{J}(m)].$$ -/
@[simp]
theorem singleSourcePsi_at_zero (k Q : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ) :
    singleSourcePsi k Q missingCount C ϑ α 0 =
      -C * (1 - I) * Complex.exp (-I * ((k * Q : ℝ) : ℂ)) * (missingCount : ℂ) := by
  simp [singleSourcePsi, disturbFactor2_zero]

/-- **Modulus of $\Psi_{\mathrm{exact}}$ at the origin**:
$\|\Psi_{\mathrm{exact}}(\mathbf{0})\| = \sqrt{2} \|C\| \#[\mathcal{J}(m)]$. -/
theorem norm_singleSourcePsi_at_zero (k Q : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ α : ℝ) :
    ‖singleSourcePsi k Q missingCount C ϑ α 0‖ =
      Real.sqrt 2 * ‖C‖ * (missingCount : ℝ) := by
  simp only [singleSourcePsi_at_zero, norm_mul, norm_neg, norm_one_sub_I_eq,
    norm_cexp_neg_I_mul_ofReal, mul_one, Complex.norm_natCast]
  ring

/-- **Global origin peak property of $\Psi_{\mathrm{exact}}$** (`\label{discussion1}`, line 343):
for every $\alpha > 0$ and every search point $\mathbf{r} \in \mathbb{R}^2$,
$$\|\Psi_{\mathrm{exact}}(\mathbf{r})\| \le \|\Psi_{\mathrm{exact}}(\mathbf{0})\|.$$ -/
theorem norm_singleSourcePsi_le_at_zero (k Q : ℝ) (missingCount : ℕ) (C : ℂ) (ϑ : ℝ)
    {α : ℝ} (hα0 : 0 < α) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖singleSourcePsi k Q missingCount C ϑ α r‖ ≤
      ‖singleSourcePsi k Q missingCount C ϑ α 0‖ := by
  have hker_le : ‖(Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α‖ ≤ 1 := by
    rw [← integral_missingArc_cexp_eq k r ϑ hα0, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hint_le :
        ‖∫ θ in (ϑ - α)..(ϑ + α), Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))‖ ≤
          1 * |(ϑ + α) - (ϑ - α)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      rw [show I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ) =
        ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc (2 * α)⁻¹ * ‖∫ θ in (ϑ - α)..(ϑ + α), _‖
        ≤ (2 * α)⁻¹ * (1 * |(ϑ + α) - (ϑ - α)|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity))
      _ = (2 * α)⁻¹ * (2 * α) := by
          rw [show (ϑ + α) - (ϑ - α) = 2 * α by ring, abs_of_pos (by positivity), one_mul]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  rw [norm_singleSourcePsi_at_zero]
  simp only [singleSourcePsi, norm_mul, norm_neg, norm_one_sub_I_eq,
    norm_cexp_neg_I_mul_ofReal, mul_one, Complex.norm_natCast]
  calc ‖C‖ * Real.sqrt 2 * (missingCount : ℝ) *
          ‖(Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α‖
      ≤ ‖C‖ * Real.sqrt 2 * (missingCount : ℝ) * 1 := by gcongr
    _ = Real.sqrt 2 * ‖C‖ * (missingCount : ℝ) := by ring

/-- Uniform unit bound $\|J_0(k\|\mathbf{r} - \mathbf{r}'\|) +
\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', \vartheta, \alpha)\| \le 1$
for $\alpha < \pi$. -/
theorem norm_besselJ_zero_add_disturbFactor1_le_one (k : ℝ)
    (r r' : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) {α : ℝ} (hαπ : α < Real.pi) :
    ‖(Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α‖ ≤ 1 := by
  rw [← integral_activeArc_cexp_eq k r r' ϑ hαπ, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  have hint_le :
      ‖∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α),
          Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ))‖ ≤
        1 * |(ϑ + 2 * Real.pi - α) - (ϑ + α)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [show I * (k : ℂ) * (⟪unitVec2D θ, r - r'⟫_ℝ : ℂ) =
      ((k * ⟪unitVec2D θ, r - r'⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc (2 * Real.pi - 2 * α)⁻¹ * ‖∫ θ in (ϑ + α)..(ϑ + 2 * Real.pi - α), _‖
      ≤ (2 * Real.pi - 2 * α)⁻¹ * (1 * |(ϑ + 2 * Real.pi - α) - (ϑ + α)|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by linarith))
    _ = (2 * Real.pi - 2 * α)⁻¹ * (2 * Real.pi - 2 * α) := by
        rw [show (ϑ + 2 * Real.pi - α) - (ϑ + α) = 2 * Real.pi - 2 * α by ring,
          abs_of_pos (by linarith), one_mul]
    _ = 1 := inv_mul_cancel₀ (by linarith)

/-- Uniform unit bound $\|J_0(k\|\mathbf{r}\|) +
\mathcal{E}_2(\mathbf{r}, \vartheta, \alpha)\| \le 1$ for $0 < \alpha$. -/
theorem norm_besselJ_zero_add_disturbFactor2_le_one (k : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ) {α : ℝ} (hα0 : 0 < α) :
    ‖(Real.besselJ 0 (k * ‖r‖) : ℂ) + disturbFactor2 k r ϑ α‖ ≤ 1 := by
  rw [← integral_missingArc_cexp_eq k r ϑ hα0, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hint_le :
      ‖∫ θ in (ϑ - α)..(ϑ + α), Complex.exp (I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ))‖ ≤
        1 * |(ϑ + α) - (ϑ - α)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [show I * (k : ℂ) * (⟪unitVec2D θ, r⟫_ℝ : ℂ) =
      ((k * ⟪unitVec2D θ, r⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc (2 * α)⁻¹ * ‖∫ θ in (ϑ - α)..(ϑ + α), _‖
      ≤ (2 * α)⁻¹ * (1 * |(ϑ + α) - (ϑ - α)|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity))
    _ = (2 * α)⁻¹ * (2 * α) := by
        rw [show (ϑ + α) - (ϑ - α) = 2 * α by ring, abs_of_pos (by positivity), one_mul]
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- **Small bistatic angle limit for $\Phi(\mathbf{r})$** (`\label{discussion2}`, line 350):
as $\alpha \to 0^+$, the disturbance $\mathcal{E}_{1,\mathrm{exact}}$ vanishes and
$$\Phi(\mathbf{r}) \longrightarrow \frac{k^2 \#[\mathcal{I}(m)]}{2\sqrt{k Q \pi}}
  \int_D \mathcal{O}(\mathbf{r}') G(\mathbf{p}_m, \mathbf{r}') J_0(k\|\mathbf{r} - \mathbf{r}'\|)
  \,\mathrm{d}\mathbf{r}'.$$ -/
theorem tendsto_singleSourcePhi_nhdsGT_zero {k Q M_O Gp_bound : ℝ}
    (hMO : 0 ≤ M_O) (hGp : 0 ≤ Gp_bound) (activeCount : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (hO_bd : ∀ r' ∈ D, |O r'| ≤ M_O)
    (p_m : EuclideanSpace ℝ (Fin 2)) (hGp_bd : ∀ r' ∈ D, ‖helmholtzGreen2D k p_m r'‖ ≤ Gp_bound)
    (ϑ : ℝ) (r : EuclideanSpace ℝ (Fin 2))
    (haes : ∀ α ∈ Ioo (0 : ℝ) Real.pi, AEStronglyMeasurable
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α))
      (volume.restrict D)) :
    Tendsto (fun α : ℝ ↦ singleSourcePhi k Q activeCount D O p_m ϑ α r) (𝓝[>] 0)
      (𝓝 (((k ^ 2 * (activeCount : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
        ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          (Real.besselJ 0 (k * ‖r - r'‖) : ℂ))) := by
  have hev : Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
  have hint_dom : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M_O * Gp_bound) D :=
    integrableOn_const (hs := hD_fin)
  have hint_lim : Tendsto
      (fun α : ℝ ↦ ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α))
      (𝓝[>] 0)
      (𝓝 (∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        (Real.besselJ 0 (k * ‖r - r'‖) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M_O * Gp_bound)
      (Eventually.mono hev haes)
      (Eventually.mono hev fun α hα ↦ ?_)
      hint_dom
      (ae_restrict_of_forall_mem hD_meas fun r' _ ↦ ?_)
    · refine ae_restrict_of_forall_mem hD_meas fun r' hr' ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |O r'| * ‖helmholtzGreen2D k p_m r'‖ *
              ‖(Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α‖
          ≤ M_O * Gp_bound * 1 := by
            gcongr
            · exact hO_bd r' hr'
            · exact hGp_bd r' hr'
            · exact norm_besselJ_zero_add_disturbFactor1_le_one k r r' ϑ hα.2
        _ = M_O * Gp_bound := mul_one _
    · have hker : Tendsto (fun α : ℝ ↦
          (Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α)
          (𝓝[>] 0) (𝓝 ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + 0)) :=
        (tendsto_disturbFactor1_nhdsGT_zero k r r' ϑ).const_add _
      rw [add_zero] at hker
      exact hker.const_mul _
  exact hint_lim.const_mul _

/-- Full-blind limit $\alpha \to \pi^-$ of $\Phi(\mathbf{r})$ (with exact active-arc phase
$e^{-i k \langle \boldsymbol{\vartheta}_m, \mathbf{r} - \mathbf{r}'\rangle}$, `\label{discussion2}`
line 361). -/
def singleSourcePhiBlindLimit (k Q : ℝ) (activeCount : ℕ) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (p_m : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((k ^ 2 * (activeCount : ℝ) / (2 * Real.sqrt (k * Q * Real.pi)) : ℝ) : ℂ) *
    ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
      Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, r - r'⟫_ℝ : ℂ))

/-- **Full-blind limit convergence** (`\label{discussion2}`, line 361): as $\alpha \to \pi^-$,
$\Phi(\mathbf{r}) \to \Phi_{\mathrm{blind}}(\mathbf{r})$. -/
theorem tendsto_singleSourcePhi_nhdsLT_pi {k Q M_O Gp_bound : ℝ}
    (hMO : 0 ≤ M_O) (hGp : 0 ≤ Gp_bound) (activeCount : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD_meas : MeasurableSet D) (hD_fin : volume D ≠ ⊤)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (hO_bd : ∀ r' ∈ D, |O r'| ≤ M_O)
    (p_m : EuclideanSpace ℝ (Fin 2)) (hGp_bd : ∀ r' ∈ D, ‖helmholtzGreen2D k p_m r'‖ ≤ Gp_bound)
    (ϑ : ℝ) (r : EuclideanSpace ℝ (Fin 2))
    (haes : ∀ α ∈ Iio Real.pi, AEStronglyMeasurable
      (fun r' ↦ (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α))
      (volume.restrict D)) :
    Tendsto (fun α : ℝ ↦ singleSourcePhi k Q activeCount D O p_m ϑ α r) (𝓝[<] Real.pi)
      (𝓝 (singleSourcePhiBlindLimit k Q activeCount D O p_m ϑ r)) := by
  have hev : Iio Real.pi ∈ 𝓝[<] Real.pi := self_mem_nhdsWithin
  have hint_dom : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M_O * Gp_bound) D :=
    integrableOn_const (hs := hD_fin)
  have hint_lim : Tendsto
      (fun α : ℝ ↦ ∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        ((Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α))
      (𝓝[<] Real.pi)
      (𝓝 (∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
        Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, r - r'⟫_ℝ : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M_O * Gp_bound)
      (Eventually.mono hev haes)
      (Eventually.mono hev fun α hα ↦ ?_)
      hint_dom
      (ae_restrict_of_forall_mem hD_meas fun r' _ ↦
        (tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi k r r' ϑ).const_mul _)
    refine ae_restrict_of_forall_mem hD_meas fun r' hr' ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |O r'| * ‖helmholtzGreen2D k p_m r'‖ *
            ‖(Real.besselJ 0 (k * ‖r - r'‖) : ℂ) + disturbFactor1 k r r' ϑ α‖
        ≤ M_O * Gp_bound * 1 := by
          gcongr
          · exact hO_bd r' hr'
          · exact hGp_bd r' hr'
          · exact norm_besselJ_zero_add_disturbFactor1_le_one k r r' ϑ hα
      _ = M_O * Gp_bound := mul_one _
  exact hint_lim.const_mul _

/-- **Loss of localization in the full-blind limit $\alpha \to \pi^-$** (`\label{discussion2}`,
line 363): $\|\Phi_{\mathrm{blind}}(\mathbf{r})\| = \|\Phi_{\mathrm{blind}}(\mathbf{0})\|$ is
spatially constant across all search points $\mathbf{r} \in \mathbb{R}^2$. -/
theorem norm_singleSourcePhiBlindLimit_const (k Q : ℝ) (activeCount : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (hD_meas : MeasurableSet D)
    (O : EuclideanSpace ℝ (Fin 2) → ℝ) (p_m : EuclideanSpace ℝ (Fin 2)) (ϑ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖singleSourcePhiBlindLimit k Q activeCount D O p_m ϑ r‖ =
      ‖singleSourcePhiBlindLimit k Q activeCount D O p_m ϑ 0‖ := by
  have hfactor : ∀ x : EuclideanSpace ℝ (Fin 2),
      singleSourcePhiBlindLimit k Q activeCount D O p_m ϑ x =
        Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, x⟫_ℝ : ℂ)) *
          singleSourcePhiBlindLimit k Q activeCount D O p_m ϑ 0 := by
    intro x
    dsimp only [singleSourcePhiBlindLimit]
    have hcongr :
        (∫ r' in D, (O r' : ℂ) * helmholtzGreen2D k p_m r' *
          Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, x - r'⟫_ℝ : ℂ))) =
        ∫ r' in D, Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, x⟫_ℝ : ℂ)) *
          ((O r' : ℂ) * helmholtzGreen2D k p_m r' *
            Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, 0 - r'⟫_ℝ : ℂ))) := by
      refine setIntegral_congr_fun hD_meas fun r' _ ↦ ?_
      rw [inner_sub_right, inner_sub_right, inner_zero_right, Complex.ofReal_sub,
        Complex.ofReal_sub, Complex.ofReal_zero, mul_sub, mul_sub, mul_zero, Complex.exp_sub,
        Complex.exp_sub, Complex.exp_zero]
      ring
    rw [hcongr, integral_const_mul]
    ring
  rw [hfactor r, norm_mul]
  have hexp : ‖Complex.exp (-I * (k : ℂ) * (⟪unitVec2D ϑ, r⟫_ℝ : ℂ))‖ = 1 := by
    rw [show -I * (k : ℂ) * (⟪unitVec2D ϑ, r⟫_ℝ : ℂ) =
      ((-(k * ⟪unitVec2D ϑ, r⟫_ℝ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]

/-- **Small-$|C|$ target dominance** (`\label{discussion3}`, line 370): if
$\sqrt{2}\|C\|\#[\mathcal{J}(m)]\,|J_0(k\|\mathbf{r}_s\|) + \mathcal{E}_2(\mathbf{r}_s, m)| <
|\Phi(\mathbf{r}_s)|$, then $|\Psi_{\mathrm{exact}}(\mathbf{r}_s)| < |\Phi(\mathbf{r}_s)|$
(so $|\Phi(\mathbf{r}_s) + \Psi_{\mathrm{exact}}(\mathbf{r}_s)| > 0$). -/
theorem singleSource_target_dominates_of_norm_C_lt {k Q : ℝ} {missingCount : ℕ} {C : ℂ}
    {ϑ α : ℝ} {r_s : EuclideanSpace ℝ (Fin 2)} {Φ_val : ℂ}
    (hC : Real.sqrt 2 * ‖C‖ * (missingCount : ℝ) *
      ‖(Real.besselJ 0 (k * ‖r_s‖) : ℂ) + disturbFactor2 k r_s ϑ α‖ < ‖Φ_val‖) :
    ‖singleSourcePsi k Q missingCount C ϑ α r_s‖ < ‖Φ_val‖ ∧
      0 < ‖Φ_val + singleSourcePsi k Q missingCount C ϑ α r_s‖ := by
  have hpsi_norm : ‖singleSourcePsi k Q missingCount C ϑ α r_s‖ =
      Real.sqrt 2 * ‖C‖ * (missingCount : ℝ) *
        ‖(Real.besselJ 0 (k * ‖r_s‖) : ℂ) + disturbFactor2 k r_s ϑ α‖ := by
    simp only [singleSourcePsi, norm_mul, norm_neg, norm_one_sub_I_eq,
      norm_cexp_neg_I_mul_ofReal, mul_one, Complex.norm_natCast]
    ring
  rw [← hpsi_norm] at hC
  refine ⟨hC, ?_⟩
  have hrev := norm_sub_norm_le Φ_val (-singleSourcePsi k Q missingCount C ϑ α r_s)
  rw [norm_neg, sub_neg_eq_add] at hrev
  linarith

/-- **Large-$|C|$ origin artifact dominance** (`\label{discussion3}`, line 372): if
$\#[\mathcal{J}(m)] > 0$ and $|\Phi(\mathbf{r})| / (\sqrt{2}\#[\mathcal{J}(m)]) < \|C\|$,
then $|\Phi(\mathbf{r})| < |\Psi_{\mathrm{exact}}(\mathbf{0})|$. -/
theorem singleSource_origin_dominates_of_norm_C_gt {k Q : ℝ} {missingCount : ℕ}
    (hmiss : 0 < missingCount) {C : ℂ} (ϑ α : ℝ) {Φ_val : ℂ}
    (hC : ‖Φ_val‖ / (Real.sqrt 2 * (missingCount : ℝ)) < ‖C‖) :
    ‖Φ_val‖ < ‖singleSourcePsi k Q missingCount C ϑ α 0‖ := by
  have hpos : 0 < Real.sqrt 2 * (missingCount : ℝ) := by positivity
  rw [norm_singleSourcePsi_at_zero]
  have hmul : ‖Φ_val‖ < ‖C‖ * (Real.sqrt 2 * (missingCount : ℝ)) :=
    (div_lt_iff₀ hpos).mp hC
  linarith [show ‖C‖ * (Real.sqrt 2 * (missingCount : ℝ)) =
    Real.sqrt 2 * ‖C‖ * (missingCount : ℝ) by ring]

/-- **Optimality of zero conversion $C = 0$** (`\label{discussion4}`, line 379): when $C = 0$,
the origin artifact vanishes completely: $\Phi(\mathbf{r}) + \Psi_{\mathrm{exact}}(\mathbf{r}) =
\Phi(\mathbf{r})$. -/
theorem singleSourcePhi_add_singleSourcePsi_zero_C (k Q : ℝ) (activeCount missingCount : ℕ)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (O : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p_m : EuclideanSpace ℝ (Fin 2)) (ϑ α : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    singleSourcePhi k Q activeCount D O p_m ϑ α r +
        singleSourcePsi k Q missingCount 0 ϑ α r =
      singleSourcePhi k Q activeCount D O p_m ϑ α r := by
  simp

end Papers.arxiv_2504_18036
