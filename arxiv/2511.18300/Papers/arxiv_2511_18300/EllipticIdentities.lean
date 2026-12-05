module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import TauCeti.Analysis.SpecialFunctions.Elliptic.WeierstrassZeta

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Elliptic Function Identities for the Lattice CKP Direct Linearisation Scheme

This module defines the Lamé-type function $\Phi_x(y)$ and the three-argument elliptic function
$\boldsymbol{h}(\alpha, \beta, x)$ associated with a complex period pair `L : PeriodPair`, and
proves the algebraic and analytic elliptic function identities used throughout
`arXiv:2511.18300v1` (`Ell-CKP.tex`).

## Main definitions

* `Papers.arxiv_2511_18300.lamePhi`: the Lamé-type function
  $\Phi_x(y) = \sigma(x + y) / (\sigma(x)\,\sigma(y))$ (`\eqref{eq:Phi}`).
* `Papers.arxiv_2511_18300.hKernel`: the elliptic kernel function
  $\boldsymbol{h}(\alpha, \beta, x) =
  \zeta(\alpha) + \zeta(\beta) + \zeta(x) - \zeta(\alpha + \beta + x)$ (`\eqref{chi-1}`).

## Main results

* `Papers.arxiv_2511_18300.lamePhi_comm`, `Papers.arxiv_2511_18300.lamePhi_neg_neg`,
  `Papers.arxiv_2511_18300.lamePhi_div_lamePhi`, `Papers.arxiv_2511_18300.lamePhi_three_term`:
  symmetry, oddness, ratio-shift identity (Appendix), and three-term addition identity for
  $\Phi_x(y)$ derived from Riemann's three-term addition identity for $\sigma$.
* `Papers.arxiv_2511_18300.hKernel_eq_lamePhi_div`: Frobenius–Stickelberger / Weierstrass
  $\zeta$–$\sigma$ factorization
  $\boldsymbol{h}(\alpha, \beta, x) = \Phi_\alpha(x)\,\Phi_\beta(x) / \Phi_{\alpha + \beta}(x)$
  (`\eqref{chi-1}`).
* `Papers.arxiv_2511_18300.hKernel_div_hKernel`: AKP partial-fraction ratio identity
  (`\eqref{eq:h-identity}`).
* `Papers.arxiv_2511_18300.hKernel_ckp_partial_fraction`,
  `Papers.arxiv_2511_18300.hKernel_ckp_partial_fraction_rev`: CKP partial-fraction identities
  (`\eqref{eq:hh-identity}`, `\eqref{eq:hhh-identity}`, and Appendix
  `\eqref{eq:PhiPhi}`–`\eqref{eq:Phisum}`).
* `Papers.arxiv_2511_18300.lamePhi_ckp_cauchy_identity`: CKP elliptic Cauchy-kernel identity
  (`\eqref{eq:ellid1}`).
* `Papers.arxiv_2511_18300.hKernel_three_param_id`,
  `Papers.arxiv_2511_18300.hKernel_two_param_sq_id`: three-parameter and two-parameter
  $\boldsymbol{h}$-function identities (`\eqref{re-kai-2}` and `\eqref{re-kai-1}`).

## Source correspondence

* `Ell-CKP.tex`:
  - Section 2.1, `\eqref{eq:Phi}`: `lamePhi`.
  - Section 2.2, `\eqref{chi-1}`: `hKernel`, `hKernel_eq_lamePhi_div`.
  - Section 2.2, `\eqref{eq:h-identity}`: `hKernel_div_hKernel`.
  - Section 3.1, `\eqref{eq:ellid1}`: `lamePhi_ckp_cauchy_identity`.
  - Section 3.1 & Appendix, `\eqref{eq:hh-identity}`, `\eqref{eq:hhh-identity}`:
    `hKernel_ckp_partial_fraction`, `hKernel_ckp_partial_fraction_rev`.
  - Section 3.1–3.2, `\eqref{re-kai-2}` and `\eqref{re-kai-1}`: `hKernel_three_param_id`,
    `hKernel_two_param_sq_id`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter PeriodPair Set Topology

namespace Papers.arxiv_2511_18300

/-! ### Lamé-type function $\Phi_x(y)$ and basic identities -/

/-- The Lamé-type elliptic function $\Phi_x(y) = \frac{\sigma_L(x + y)}{\sigma_L(x)\,\sigma_L(y)}$
associated with a complex period pair `L` (`\eqref{eq:Phi}`). -/
@[expose] def lamePhi (L : PeriodPair) (x y : ℂ) : ℂ :=
  L.weierstrassSigma (x + y) / (L.weierstrassSigma x * L.weierstrassSigma y)

/-- Definitional unfolding of `lamePhi`. -/
theorem lamePhi_def (L : PeriodPair) (x y : ℂ) :
    lamePhi L x y = L.weierstrassSigma (x + y) / (L.weierstrassSigma x * L.weierstrassSigma y) :=
  rfl

/-- Symmetry of the Lamé function in its two arguments: $\Phi_x(y) = \Phi_y(x)$. -/
theorem lamePhi_comm (L : PeriodPair) (x y : ℂ) :
    lamePhi L x y = lamePhi L y x := by
  simp only [lamePhi_def, add_comm, mul_comm]

/-- Oddness of the Lamé function under simultaneous negation: $\Phi_{-x}(-y) = -\Phi_x(y)$. -/
@[simp, grind =]
theorem lamePhi_neg_neg (L : PeriodPair) (x y : ℂ) :
    lamePhi L (-x) (-y) = -lamePhi L x y := by
  simp only [lamePhi_def, show -x + -y = -(x + y) by ring, L.weierstrassSigma_neg]
  ring

/-- Nonvanishing of $\Phi_x(y)$ when $x + y \notin \Lambda_L$. -/
theorem lamePhi_ne_zero (L : PeriodPair) {x y : ℂ} (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (hxy : x + y ∉ L.lattice) : lamePhi L x y ≠ 0 := by
  rw [lamePhi_def]
  have h1 : L.weierstrassSigma (x + y) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hxy
  have h2 : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hx
  have h3 : L.weierstrassSigma y ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hy
  exact div_ne_zero h1 (mul_ne_zero h2 h3)

/-- Ratio-shift identity for $\Phi$ (Appendix):
$\frac{\Phi_\alpha(x)}{\Phi_\beta(x)} =
\frac{\Phi_{\alpha - \beta}(\beta + x)}{\Phi_{\alpha - \beta}(\beta)}$. -/
theorem lamePhi_div_lamePhi (L : PeriodPair) {α β x : ℂ}
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice) (hx : x ∉ L.lattice)
    (hαβ : α - β ∉ L.lattice) (hβx : β + x ∉ L.lattice) :
    lamePhi L α x / lamePhi L β x = lamePhi L (α - β) (β + x) / lamePhi L (α - β) β := by
  have hσα : L.weierstrassSigma α ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hα
  have hσβ : L.weierstrassSigma β ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hβ
  have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hx
  have hσαβ : L.weierstrassSigma (α - β) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαβ
  have hσβx : L.weierstrassSigma (β + x) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hβx
  simp only [lamePhi_def, show α - β + (β + x) = α + x by ring, show α - β + β = α by ring]
  field_simp [hσα, hσβ, hσx, hσαβ, hσβx]

/-- Three-term addition identity for $\Phi$ (Appendix):
$\Phi_\alpha(x)\,\Phi_\beta(y) =
\Phi_{\alpha + \beta}(x)\,\Phi_\beta(y - x) + \Phi_\alpha(x - y)\,\Phi_{\alpha + \beta}(y)$. -/
theorem lamePhi_three_term (L : PeriodPair) {α β x y : ℂ}
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice) (hαβ : α + β ∉ L.lattice)
    (hx : x ∉ L.lattice) (hy : y ∉ L.lattice) (hxy : x - y ∉ L.lattice) :
    lamePhi L α x * lamePhi L β y =
      lamePhi L (α + β) x * lamePhi L β (y - x) +
        lamePhi L α (x - y) * lamePhi L (α + β) y := by
  have hσα : L.weierstrassSigma α ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hα
  have hσβ : L.weierstrassSigma β ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hβ
  have hσαβ : L.weierstrassSigma (α + β) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαβ
  have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hx
  have hσy : L.weierstrassSigma y ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hy
  have hσxy : L.weierstrassSigma (x - y) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hxy
  have hriem := L.weierstrassSigma_riemann_addition
    ((2 * α + β + x) / 2) ((β + x) / 2)
    ((β + 2 * y - x) / 2) ((β - x) / 2)
  have e1 : (2 * α + β + x) / 2 + (β + x) / 2 = α + β + x := by ring
  have e2 : (2 * α + β + x) / 2 - (β + x) / 2 = α := by ring
  have e3 : (β + 2 * y - x) / 2 + (β - x) / 2 = β + y - x := by ring
  have e4 : (β + 2 * y - x) / 2 - (β - x) / 2 = y := by ring
  have e5 : (2 * α + β + x) / 2 + (β + 2 * y - x) / 2 = α + β + y := by ring
  have e6 : (2 * α + β + x) / 2 - (β + 2 * y - x) / 2 = α + x - y := by ring
  have e7 : (β + x) / 2 + (β - x) / 2 = β := by ring
  have e8 : (β + x) / 2 - (β - x) / 2 = x := by ring
  have e9 : (2 * α + β + x) / 2 + (β - x) / 2 = α + β := by ring
  have e10 : (2 * α + β + x) / 2 - (β - x) / 2 = α + x := by ring
  have e11 : (β + x) / 2 + (β + 2 * y - x) / 2 = β + y := by ring
  have e12 : (β + x) / 2 - (β + 2 * y - x) / 2 = x - y := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at hriem
  simp only [lamePhi_def, show β + (y - x) = β + y - x by ring,
    show α + (x - y) = α + x - y by ring]
  rw [show L.weierstrassSigma (y - x) = -L.weierstrassSigma (x - y) by
    rw [show y - x = -(x - y) by ring, L.weierstrassSigma_neg]]
  field_simp [hσα, hσβ, hσαβ, hσx, hσy, hσxy]
  linear_combination hriem

private lemma lamePhi_ckp_aux (L : PeriodPair) {δ ξ lam : ℂ}
    (hδ : δ ∉ L.lattice) (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice)
    (hξ2δ : ξ - 2 * δ ∉ L.lattice) (hlam : lam ∉ L.lattice) :
    lamePhi L δ lam * lamePhi L (ξ - 2 * δ) lam + lamePhi L δ (-lam) * lamePhi L ξ lam =
      lamePhi L (ξ - δ) lam *
        (L.weierstrassSigma (2 * δ) * L.weierstrassSigma (ξ - δ) ^ 2 /
          (L.weierstrassSigma ξ * L.weierstrassSigma δ ^ 2 * L.weierstrassSigma (ξ - 2 * δ))) := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσlam : L.weierstrassSigma lam ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlam
  have hriem := L.weierstrassSigma_riemann_addition
    ((2 * lam + ξ - δ) / 2) ((ξ - δ) / 2) ((ξ + δ) / 2) ((ξ - 3 * δ) / 2)
  have e1 : (2 * lam + ξ - δ) / 2 + (ξ - δ) / 2 = ξ - δ + lam := by ring
  have e2 : (2 * lam + ξ - δ) / 2 - (ξ - δ) / 2 = lam := by ring
  have e3 : (ξ + δ) / 2 + (ξ - 3 * δ) / 2 = ξ - δ := by ring
  have e4 : (ξ + δ) / 2 - (ξ - 3 * δ) / 2 = 2 * δ := by ring
  have e5 : (2 * lam + ξ - δ) / 2 + (ξ + δ) / 2 = ξ + lam := by ring
  have e6 : (2 * lam + ξ - δ) / 2 - (ξ + δ) / 2 = lam - δ := by ring
  have e7 : (ξ - δ) / 2 + (ξ - 3 * δ) / 2 = ξ - 2 * δ := by ring
  have e8 : (ξ - δ) / 2 - (ξ - 3 * δ) / 2 = δ := by ring
  have e9 : (2 * lam + ξ - δ) / 2 + (ξ - 3 * δ) / 2 = ξ - 2 * δ + lam := by ring
  have e10 : (2 * lam + ξ - δ) / 2 - (ξ - 3 * δ) / 2 = lam + δ := by ring
  have e11 : (ξ - δ) / 2 + (ξ + δ) / 2 = ξ := by ring
  have e12 : (ξ - δ) / 2 - (ξ + δ) / 2 = -δ := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, L.weierstrassSigma_neg δ] at hriem
  simp only [lamePhi_def, show δ + lam = lam + δ by ring,
    show δ + -lam = -(lam - δ) by ring, L.weierstrassSigma_neg]
  set sξ2δ : ℂ := L.weierstrassSigma (ξ - 2 * δ)
  set s2δ : ℂ := L.weierstrassSigma (2 * δ)
  set sξ2δlam : ℂ := L.weierstrassSigma (ξ - 2 * δ + lam)
  field_simp [hσδ, hσξ, hσξδ, hσξ2δ, hσlam]
  ring_nf at hriem ⊢
  linear_combination -hriem

/-- CKP elliptic Cauchy-kernel identity (`\eqref{eq:ellid1}`):
both the symmetric middle form and the factored right-hand form. -/
theorem lamePhi_ckp_cauchy_identity (L : PeriodPair) {δ ξ κ lam : ℂ}
    (hδ : δ ∉ L.lattice) (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice)
    (hξ2δ : ξ - 2 * δ ∉ L.lattice) (hκ : κ ∉ L.lattice) (hlam : lam ∉ L.lattice)
    (hκδ : κ - δ ∉ L.lattice) (hlamδ : lam + δ ∉ L.lattice) (hκlam : κ + lam ∉ L.lattice) :
    lamePhi L δ lam * lamePhi L δ κ * lamePhi L (ξ - 2 * δ) (κ + lam) -
        lamePhi L δ (-lam) * lamePhi L δ (-κ) * lamePhi L ξ (κ + lam) =
      lamePhi L (ξ - δ) lam * lamePhi L (ξ - δ) κ *
        (L.weierstrassSigma (2 * δ) * L.weierstrassSigma (ξ - δ) ^ 2 /
          (L.weierstrassSigma ξ * L.weierstrassSigma δ ^ 2 * L.weierstrassSigma (ξ - 2 * δ))) ∧
    lamePhi L (ξ - δ) lam * lamePhi L (ξ - δ) κ *
        (L.weierstrassSigma (2 * δ) * L.weierstrassSigma (ξ - δ) ^ 2 /
          (L.weierstrassSigma ξ * L.weierstrassSigma δ ^ 2 * L.weierstrassSigma (ξ - 2 * δ))) =
      -L.weierstrassSigma (2 * δ) * lamePhi L (-δ) κ * lamePhi L δ lam *
        lamePhi L (ξ - 2 * δ) (lam + δ) * lamePhi L ξ (κ - δ) := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ
  have hσlam : L.weierstrassSigma lam ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlam
  have hσκδ : L.weierstrassSigma (κ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκδ
  have hσlamδ : L.weierstrassSigma (lam + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlamδ
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hsub : κ - (κ + lam) ∉ L.lattice := by
    rw [show κ - (κ + lam) = -lam by ring]
    exact mt L.lattice.neg_mem_iff.mp hlam
  constructor
  · have h1 := lamePhi_three_term L hδ hξ2δ (by rwa [show δ + (ξ - 2 * δ) = ξ - δ by ring])
      hκ hκlam hsub
    have h2 := lamePhi_three_term L hnδ hξ (by rwa [show -δ + ξ = ξ - δ by ring])
      hκ hκlam hsub
    rw [show κ + lam - κ = lam by ring, show κ - (κ + lam) = -lam by ring,
      show δ + (ξ - 2 * δ) = ξ - δ by ring] at h1
    rw [show κ + lam - κ = lam by ring, show κ - (κ + lam) = -lam by ring,
      show -δ + ξ = ξ - δ by ring] at h2
    have hnegκ : lamePhi L δ (-κ) = -lamePhi L (-δ) κ := by
      rw [← lamePhi_neg_neg L (-δ) κ]
      simp
    have hneglam : lamePhi L (-δ) (-lam) = -lamePhi L δ lam := lamePhi_neg_neg L δ lam
    have haux := lamePhi_ckp_aux L hδ hξ hξδ hξ2δ hlam
    calc lamePhi L δ lam * lamePhi L δ κ * lamePhi L (ξ - 2 * δ) (κ + lam) -
          lamePhi L δ (-lam) * lamePhi L δ (-κ) * lamePhi L ξ (κ + lam)
        = lamePhi L δ lam * (lamePhi L δ κ * lamePhi L (ξ - 2 * δ) (κ + lam)) -
            lamePhi L δ (-lam) * (-lamePhi L (-δ) κ * lamePhi L ξ (κ + lam)) := by
            rw [hnegκ]; ring
      _ = lamePhi L δ lam *
            (lamePhi L (ξ - δ) κ * lamePhi L (ξ - 2 * δ) lam +
              lamePhi L δ (-lam) * lamePhi L (ξ - δ) (κ + lam)) +
            lamePhi L δ (-lam) *
              (lamePhi L (ξ - δ) κ * lamePhi L ξ lam +
                -lamePhi L δ lam * lamePhi L (ξ - δ) (κ + lam)) := by
            rw [h1, neg_mul, h2, hneglam]; ring
      _ = lamePhi L (ξ - δ) κ *
            (lamePhi L δ lam * lamePhi L (ξ - 2 * δ) lam +
              lamePhi L δ (-lam) * lamePhi L ξ lam) := by ring
      _ = lamePhi L (ξ - δ) lam * lamePhi L (ξ - δ) κ *
            (L.weierstrassSigma (2 * δ) * L.weierstrassSigma (ξ - δ) ^ 2 /
              (L.weierstrassSigma ξ * L.weierstrassSigma δ ^ 2 *
                L.weierstrassSigma (ξ - 2 * δ))) := by
            rw [haux]
            ring
  · simp only [lamePhi_def, show -δ + κ = κ - δ by ring,
      show ξ - 2 * δ + (lam + δ) = ξ - δ + lam by ring,
      show ξ + (κ - δ) = ξ - δ + κ by ring, show δ + lam = lam + δ by ring,
      L.weierstrassSigma_neg]
    field_simp [hσδ, hσξ, hσξδ, hσξ2δ, hσκ, hσlam, hσκδ, hσlamδ]

/-! ### Three-argument kernel $\boldsymbol{h}(\alpha, \beta, x)$ and Frobenius–Stickelberger -/

/-- The three-argument elliptic function
$\boldsymbol{h}(\alpha, \beta, x) =
\zeta_L(\alpha) + \zeta_L(\beta) + \zeta_L(x) - \zeta_L(\alpha + \beta + x)$
(`\eqref{chi-1}`). -/
@[expose] def hKernel (L : PeriodPair) (α β x : ℂ) : ℂ :=
  L.weierstrassZeta α + L.weierstrassZeta β + L.weierstrassZeta x -
    L.weierstrassZeta (α + β + x)

/-- Definitional unfolding of `hKernel`. -/
theorem hKernel_def (L : PeriodPair) (α β x : ℂ) :
    hKernel L α β x = L.weierstrassZeta α + L.weierstrassZeta β + L.weierstrassZeta x -
      L.weierstrassZeta (α + β + x) :=
  rfl

/-- Symmetry of `hKernel` in its first two arguments. -/
theorem hKernel_comm_left (L : PeriodPair) (α β x : ℂ) :
    hKernel L α β x = hKernel L β α x := by
  simp only [hKernel_def, show α + β + x = β + α + x by ring]
  ring

/-- Symmetry of `hKernel` in its last two arguments. -/
theorem hKernel_comm_right (L : PeriodPair) (α β x : ℂ) :
    hKernel L α β x = hKernel L α x β := by
  simp only [hKernel_def, show α + β + x = α + x + β by ring]
  ring

/-- Oddness of `hKernel` under simultaneous negation of all three arguments. -/
@[simp, grind =]
theorem hKernel_neg_neg_neg (L : PeriodPair) (α β x : ℂ) :
    hKernel L (-α) (-β) (-x) = -hKernel L α β x := by
  simp only [hKernel_def, show -α + -β + -x = -(α + β + x) by ring, L.weierstrassZeta_neg]
  ring

private lemma weierstrassZeta_sub_inv_analytic (L : PeriodPair) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0 : ℂ), y ≠ 0 → L.weierstrassZeta y = 1 / y + G y := by
  let g : ℂ → ℂ := dslope L.weierstrassSigma 0
  have hg_an : ∀ w : ℂ, AnalyticAt ℂ g w := fun w ↦ (L.analyticAt_weierstrassSigma w).dslope 0
  have hg0 : g 0 = 1 := by dsimp only [g]; rw [dslope_same, L.deriv_weierstrassSigma_zero]
  let G : ℂ → ℂ := fun y ↦ deriv g y / g y
  have hG_an : AnalyticAt ℂ G 0 := (hg_an 0).deriv.div (hg_an 0) (by norm_num [hg0])
  have hG0 : G 0 = 0 := by
    have hg_even : ∀ y : ℂ, g (-y) = g y := fun y ↦ by
      by_cases hy : y = 0
      · simp [hy]
      · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
        simp only [g, dslope_of_ne _ hny, dslope_of_ne _ hy, slope_def_field,
          L.weierstrassSigma_zero, sub_zero, L.weierstrassSigma_neg, neg_div_neg_eq]
    have hd1 : HasDerivAt (fun y ↦ g (-y)) (-deriv g 0) 0 := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hg_an 0).differentiableAt.hasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
          neg_zero.symm
    have hd2 : HasDerivAt (fun y ↦ g (-y)) (deriv g 0) 0 :=
      (hg_an 0).differentiableAt.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall hg_even)
    have hdg0 : deriv g 0 = 0 := CharZero.eq_neg_self_iff.mp (hd2.unique hd1)
    simp [G, hdg0]
  refine ⟨G, hG_an, hG0, ?_⟩
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0,
    (hg_an 0).continuousAt.eventually_ne (show g 0 ≠ 0 by simp [hg0])] with y hy hgy hy0
  have hyL : y ∉ L.lattice := fun hmem ↦ hy ⟨hmem, hy0⟩
  have hfac : ∀ w : ℂ, L.weierstrassSigma w = w * g w := fun w ↦ by
    simpa [g, L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 w).symm
  have hd : HasDerivAt L.weierstrassSigma (1 * g y + y * deriv g y) y := by
    refine ((hasDerivAt_id y).mul ((hg_an y).differentiableAt.hasDerivAt)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall hfac
  have hσy : L.weierstrassSigma y = y * g y := hfac y
  rw [← L.hasDerivAt_weierstrassSigma_div hyL, hd.deriv, hσy]
  dsimp only [G]
  field_simp [hy0, hgy]

private lemma sigma_ratio_periodic (L : PeriodPair) (α β : ℂ) (l : L.lattice) (x : ℂ) :
    (L.weierstrassSigma (α + (x + l)) * L.weierstrassSigma (β + (x + l)) *
        L.weierstrassSigma (α + β)) /
      (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (x + l) *
        L.weierstrassSigma (α + β + (x + l))) =
    (L.weierstrassSigma (α + x) * L.weierstrassSigma (β + x) * L.weierstrassSigma (α + β)) /
      (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma x *
        L.weierstrassSigma (α + β + x)) := by
  obtain ⟨ε, hε, hσ⟩ := L.weierstrassSigma_add_coe l
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have he : ∀ z : ℂ, cexp (L.quasiPeriod l * z) ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have e1 : α + (x + l) = (α + x) + l := by ring
  have e2 : β + (x + l) = (β + x) + l := by ring
  have e3 : α + β + (x + l) = (α + β + x) + l := by ring
  rw [e1, e2, e3, hσ (α + x), hσ (β + x), hσ x, hσ (α + β + x)]
  have hexp :
      cexp (L.quasiPeriod l * (α + x + (l : ℂ) / 2)) *
        cexp (L.quasiPeriod l * (β + x + (l : ℂ) / 2)) =
      cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) *
        cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    (ε * cexp (L.quasiPeriod l * (α + x + (l : ℂ) / 2)) * L.weierstrassSigma (α + x)) *
          (ε * cexp (L.quasiPeriod l * (β + x + (l : ℂ) / 2)) * L.weierstrassSigma (β + x)) *
          L.weierstrassSigma (α + β) /
        (L.weierstrassSigma α * L.weierstrassSigma β *
          (ε * cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) * L.weierstrassSigma x) *
          (ε * cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2)) *
            L.weierstrassSigma (α + β + x)))
      = ((cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) *
            cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2))) *
          (L.weierstrassSigma (α + x) * L.weierstrassSigma (β + x) * L.weierstrassSigma (α + β))) /
        ((cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) *
            cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2))) *
          (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma x *
            L.weierstrassSigma (α + β + x))) := by
          have hnum : (ε * cexp (L.quasiPeriod l * (α + x + (l : ℂ) / 2)) *
                L.weierstrassSigma (α + x)) *
              (ε * cexp (L.quasiPeriod l * (β + x + (l : ℂ) / 2)) * L.weierstrassSigma (β + x)) *
              L.weierstrassSigma (α + β) =
            (ε * ε) * (cexp (L.quasiPeriod l * (α + x + (l : ℂ) / 2)) *
              cexp (L.quasiPeriod l * (β + x + (l : ℂ) / 2))) *
              (L.weierstrassSigma (α + x) * L.weierstrassSigma (β + x) *
                L.weierstrassSigma (α + β)) := by ring
          have hden : L.weierstrassSigma α * L.weierstrassSigma β *
              (ε * cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) * L.weierstrassSigma x) *
              (ε * cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2)) *
                L.weierstrassSigma (α + β + x)) =
            (ε * ε) * (cexp (L.quasiPeriod l * (x + (l : ℂ) / 2)) *
              cexp (L.quasiPeriod l * (α + β + x + (l : ℂ) / 2))) *
              (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma x *
                L.weierstrassSigma (α + β + x)) := by ring
          rw [hnum, hden, hexp, hε2, one_mul]
    _ = _ := mul_div_mul_left _ _ (mul_ne_zero (he _) (he _))

/-- **Frobenius–Stickelberger / Weierstrass $\zeta$–$\sigma$ factorization** (`\eqref{chi-1}`):
$\boldsymbol{h}(\alpha, \beta, x) =
\frac{\Phi_\alpha(x)\,\Phi_\beta(x)}{\Phi_{\alpha + \beta}(x)}$. -/
theorem hKernel_eq_lamePhi_div (L : PeriodPair) {α β x : ℂ}
    (hα : α ∉ L.lattice) (hβ : β ∉ L.lattice) (hαβ : α + β ∉ L.lattice)
    (hx : x ∉ L.lattice) (hαβx : α + β + x ∉ L.lattice) :
    hKernel L α β x = lamePhi L α x * lamePhi L β x / lamePhi L (α + β) x := by
  classical
  have hσα : L.weierstrassSigma α ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hα
  have hσβ : L.weierstrassSigma β ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hβ
  have hσαβ : L.weierstrassSigma (α + β) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαβ
  have hσx : L.weierstrassSigma x ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hx
  have hσαβx : L.weierstrassSigma (α + β + x) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαβx
  suffices hmain : ∀ z : ℂ, z ∉ L.lattice → α + β + z ∉ L.lattice →
      hKernel L α β z =
        (L.weierstrassSigma (α + z) * L.weierstrassSigma (β + z) * L.weierstrassSigma (α + β)) /
          (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma z *
            L.weierstrassSigma (α + β + z)) by
    rw [hmain x hx hαβx]
    simp only [lamePhi_def]
    field_simp [hσα, hσβ, hσαβ, hσx, hσαβx]
  obtain ⟨G, hG_an, _, hζG⟩ := weierstrassZeta_sub_inv_analytic L
  let g : ℂ → ℂ := dslope L.weierstrassSigma 0
  have hg_an : ∀ w : ℂ, AnalyticAt ℂ g w := fun w ↦ (L.analyticAt_weierstrassSigma w).dslope 0
  have hg0 : g 0 = 1 := by dsimp only [g]; rw [dslope_same, L.deriv_weierstrassSigma_zero]
  have hfac : ∀ w : ℂ, L.weierstrassSigma w = w * g w := fun w ↦ by
    simpa [g, L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 w).symm
  -- Removable singularity at 0:
  let C₁ : ℂ := L.weierstrassZeta α + L.weierstrassZeta β
  let A₁ : ℂ → ℂ := fun y ↦
    L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β + y) *
        (g y + y * g y * (C₁ + G y - L.weierstrassZeta (α + β + y))) -
      L.weierstrassSigma (α + y) * L.weierstrassSigma (β + y) * L.weierstrassSigma (α + β)
  let B₁ : ℂ → ℂ := fun y ↦
    y * (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β + y) * g y)
  have hA₁_an : AnalyticAt ℂ A₁ 0 := by
    have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (α + β + y)) 0 :=
      (L.analyticAt_weierstrassSigma (α + β)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    have h2 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (α + y)) 0 :=
      (L.analyticAt_weierstrassSigma α).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
    have h3 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (β + y)) 0 :=
      (L.analyticAt_weierstrassSigma β).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
    have h4 : AnalyticAt ℂ (fun y ↦ L.weierstrassZeta (α + β + y)) 0 :=
      (L.analyticAt_weierstrassZeta_of_notMem_lattice hαβ).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    fun_prop
  have hB₁_an : AnalyticAt ℂ B₁ 0 := by
    have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (α + β + y)) 0 :=
      (L.analyticAt_weierstrassSigma (α + β)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    fun_prop
  have hb₁ :
      L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β) * g 0 ≠ 0 := by
    simp only [hg0, mul_one]
    exact mul_ne_zero (mul_ne_zero hσα hσβ) hσαβ
  have hdB₁ : HasDerivAt B₁
      (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β) * g 0) 0 := by
    let Q₁ : ℂ → ℂ := fun y ↦
      L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β + y) * g y
    have hQ₁_an : AnalyticAt ℂ Q₁ 0 := by
      have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (α + β + y)) 0 :=
        (L.analyticAt_weierstrassSigma (α + β)).comp_of_eq
          (analyticAt_const.add analyticAt_id) (by simp)
      fun_prop
    have hmul : HasDerivAt (fun y : ℂ ↦ y * Q₁ y) (1 * Q₁ 0 + 0 * deriv Q₁ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hQ₁_an.differentiableAt.hasDerivAt
    simpa [B₁, Q₁] using hmul
  set c₁ : ℂ := deriv A₁ 0 /
    (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β) * g 0)
  let H₁ : ℂ → ℂ := fun y ↦ if y = 0 then c₁ else A₁ y / B₁ y
  have hA₁0 : A₁ 0 = 0 := by simp [A₁, hg0]
  have hB₁0 : B₁ 0 = 0 := by simp [B₁]
  have hH₁0 : H₁ 0 = c₁ := by simp [H₁]
  have hdA₁ : HasDerivAt A₁
      (c₁ *
        (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β) * g 0)) 0 := by
    have hmul : deriv A₁ 0 = c₁ *
        (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (α + β) * g 0) :=
      (div_mul_cancel₀ _ hb₁).symm
    have hd0 : HasDerivAt A₁ (deriv A₁ 0) 0 := hA₁_an.differentiableAt.hasDerivAt
    rwa [hmul] at hd0
  have hH₁_diff : DifferentiableAt ℂ H₁ 0 := by
    refine TauCeti.differentiableAt_of_eventuallyEq_div hA₁_an hB₁_an hA₁0 hB₁0
      hdA₁ hdB₁ hb₁ hH₁0 ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [H₁, hy]
  -- Removable singularity at `-α - β`:
  have hnαβ : -α - β ∉ L.lattice := by
    rw [show -α - β = -(α + β) by ring]
    exact mt L.lattice.neg_mem_iff.mp hαβ
  have hσnαβ : L.weierstrassSigma (-α - β) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hnαβ
  let C₂ : ℂ := L.weierstrassZeta α + L.weierstrassZeta β
  let A₂ : ℂ → ℂ := fun y ↦
    L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β + y) *
        (y * g y * (C₂ + L.weierstrassZeta (-α - β + y) - G y) - g y) -
      L.weierstrassSigma (-β + y) * L.weierstrassSigma (-α + y) * L.weierstrassSigma (α + β)
  let B₂ : ℂ → ℂ := fun y ↦
    y * (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β + y) * g y)
  have hA₂_an : AnalyticAt ℂ A₂ 0 := by
    have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (-α - β + y)) 0 :=
      (L.analyticAt_weierstrassSigma (-α - β)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    have h2 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (-β + y)) 0 :=
      (L.analyticAt_weierstrassSigma (-β)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    have h3 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (-α + y)) 0 :=
      (L.analyticAt_weierstrassSigma (-α)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    have h4 : AnalyticAt ℂ (fun y ↦ L.weierstrassZeta (-α - β + y)) 0 :=
      (L.analyticAt_weierstrassZeta_of_notMem_lattice hnαβ).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    fun_prop
  have hB₂_an : AnalyticAt ℂ B₂ 0 := by
    have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (-α - β + y)) 0 :=
      (L.analyticAt_weierstrassSigma (-α - β)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    fun_prop
  have hA₂0 : A₂ 0 = 0 := by
    simp only [A₂, add_zero, hg0, zero_mul, zero_sub, mul_neg, mul_one,
      show -α - β = -(α + β) by ring, L.weierstrassSigma_neg]
    ring
  have hb₂ :
      L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β) * g 0 ≠ 0 := by
    simp only [hg0, mul_one]
    exact mul_ne_zero (mul_ne_zero hσα hσβ) hσnαβ
  have hdB₂ : HasDerivAt B₂
      (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β) * g 0) 0 := by
    let Q₂ : ℂ → ℂ := fun y ↦
      L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β + y) * g y
    have hQ₂_an : AnalyticAt ℂ Q₂ 0 := by
      have h1 : AnalyticAt ℂ (fun y ↦ L.weierstrassSigma (-α - β + y)) 0 :=
        (L.analyticAt_weierstrassSigma (-α - β)).comp_of_eq
          (analyticAt_const.add analyticAt_id) (by simp)
      fun_prop
    have hmul : HasDerivAt (fun y : ℂ ↦ y * Q₂ y) (1 * Q₂ 0 + 0 * deriv Q₂ 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hQ₂_an.differentiableAt.hasDerivAt
    simpa [B₂, Q₂] using hmul
  set c₂ : ℂ := deriv A₂ 0 /
    (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β) * g 0)
  let H₂ : ℂ → ℂ := fun y ↦ if y = 0 then c₂ else A₂ y / B₂ y
  have hB₂0 : B₂ 0 = 0 := by simp [B₂]
  have hH₂0 : H₂ 0 = c₂ := by simp [H₂]
  have hdA₂ : HasDerivAt A₂
      (c₂ *
        (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β) * g 0)) 0 := by
    have hmul : deriv A₂ 0 = c₂ *
        (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma (-α - β) * g 0) :=
      (div_mul_cancel₀ _ hb₂).symm
    have hd0 : HasDerivAt A₂ (deriv A₂ 0) 0 := hA₂_an.differentiableAt.hasDerivAt
    rwa [hmul] at hd0
  have hH₂_diff : DifferentiableAt ℂ H₂ 0 := by
    refine TauCeti.differentiableAt_of_eventuallyEq_div hA₂_an hB₂_an hA₂0 hB₂0
      hdA₂ hdB₂ hb₂ hH₂0 ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [H₂, hy]
  let D : ℂ → ℂ := fun z ↦
    if z ∈ L.lattice then c₁
    else if α + β + z ∈ L.lattice then c₂
    else hKernel L α β z -
      (L.weierstrassSigma (α + z) * L.weierstrassSigma (β + z) * L.weierstrassSigma (α + β)) /
        (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma z *
          L.weierstrassSigma (α + β + z))
  have hD_per : ∀ w ∈ L.lattice, Function.Periodic D w := fun w hw z ↦ by
    have hz1 : z + w ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hw
    have hz2 : α + β + (z + w) ∈ L.lattice ↔ α + β + z ∈ L.lattice := by
      rw [show α + β + (z + w) = (α + β + z) + w by ring]
      exact L.lattice.add_mem_iff_left hw
    simp only [D, hz1, hz2]
    split_ifs with h1 h2
    · rfl
    · rfl
    · have hker : hKernel L α β (z + (⟨w, hw⟩ : L.lattice)) = hKernel L α β z := by
        simp only [hKernel_def, show α + β + (z + w) = (α + β + z) + w by ring]
        change L.weierstrassZeta α + L.weierstrassZeta β +
          L.weierstrassZeta (z + (⟨w, hw⟩ : L.lattice)) -
          L.weierstrassZeta ((α + β + z) + (⟨w, hw⟩ : L.lattice)) = _
        rw [L.weierstrassZeta_add_coe, L.weierstrassZeta_add_coe]
        ring
      have hrat := sigma_ratio_periodic L α β ⟨w, hw⟩ z
      dsimp only at hrat
      rw [hker, hrat]
  have hD_zero : DifferentiableAt ℂ D 0 := by
    refine hH₁_diff.congr_of_eventuallyEq ?_
    have hmap0 : Tendsto (fun y : ℂ ↦ α + β + y) (𝓝 0) (𝓝 (α + β)) := by
      have hc : ContinuousAt (fun y : ℂ ↦ α + β + y) 0 := continuousAt_const.add continuousAt_id
      simpa using hc.tendsto
    have hnhds_αβ : ∀ᶠ y in 𝓝 (0 : ℂ), α + β + y ∉ L.lattice :=
      hmap0.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hαβ)
    have hnhds_σαβ : ∀ᶠ y in 𝓝 (0 : ℂ), L.weierstrassSigma (α + β + y) ≠ 0 :=
      hmap0.eventually
        ((L.continuous_weierstrassSigma.continuousAt (x := α + β)).eventually_ne hσαβ)
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0, hnhds_αβ, hζG,
      ((hg_an 0).continuousAt.eventually_ne (show g 0 ≠ 0 by simp [hg0])), hnhds_σαβ] with
      y hyL hyαβ' hζy hgy hσαβy
    by_cases hy0 : y = 0
    · subst hy0; simp [D, H₁, L.lattice.zero_mem]
    · have hyL' : y ∉ L.lattice := fun hm ↦ hyL ⟨hm, hy0⟩
      simp only [D, H₁, hy0, hyL', hyαβ', ↓reduceIte, hKernel_def, C₁, A₁, B₁, hζy hy0, hfac y]
      field_simp [hy0, hgy, hσα, hσβ, hσαβy]
      ring
  have hD_nαβ : DifferentiableAt ℂ D (-α - β) := by
    have hcomp : DifferentiableAt ℂ (fun z ↦ H₂ (z - (-α - β))) (-α - β) := by
      have hsub : DifferentiableAt ℂ (fun z : ℂ ↦ z - (-α - β)) (-α - β) :=
        differentiableAt_id.sub (differentiableAt_const (-α - β))
      have h0 : (-α - β) - (-α - β) = 0 := sub_self _
      have hH₂' : DifferentiableAt ℂ H₂ ((-α - β) - (-α - β)) := by rwa [h0]
      exact DifferentiableAt.comp (g := H₂) (f := fun z : ℂ ↦ z - (-α - β)) (-α - β) hH₂' hsub
    refine hcomp.congr_of_eventuallyEq ?_
    have hmap : Tendsto (fun z : ℂ ↦ α + β + z) (𝓝 (-α - β)) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ α + β + z) (-α - β) :=
        continuousAt_const.add continuousAt_id
      have h0 : α + β + (-α - β) = 0 := by ring
      simpa [h0] using hc.tendsto
    have hnhds1 : ∀ᶠ z in 𝓝 (-α - β), z ∉ L.lattice :=
      L.isClosed_lattice.isOpen_compl.mem_nhds hnαβ
    have hnhds2 : ∀ᶠ z in 𝓝 (-α - β), (α + β + z) ∈ ((L.lattice : Set ℂ) \ {0})ᶜ :=
      hmap.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0)
    have hnhds3' : ∀ᶠ z in 𝓝 (-α - β), α + β + z ≠ 0 →
        L.weierstrassZeta (α + β + z) = 1 / (α + β + z) + G (α + β + z) :=
      hmap.eventually hζG
    have hnhds4 : ∀ᶠ z in 𝓝 (-α - β), g (α + β + z) ≠ 0 :=
      hmap.eventually ((hg_an 0).continuousAt.eventually_ne (show g 0 ≠ 0 by simp [hg0]))
    have hnhds5 : ∀ᶠ z in 𝓝 (-α - β), L.weierstrassSigma z ≠ 0 :=
      L.continuous_weierstrassSigma.continuousAt.eventually_ne hσnαβ
    filter_upwards [hnhds1, hnhds2, hnhds3', hnhds4, hnhds5] with z hzL hzαβ hζz hgz hσz
    by_cases hz0 : z = -α - β
    · subst hz0
      simp [D, H₂, hnαβ]
    · have hy0 : α + β + z ≠ 0 := fun h0 ↦ hz0 (by linear_combination h0)
      have hzαβ' : α + β + z ∉ L.lattice := fun hm ↦ hzαβ ⟨hm, hy0⟩
      have hsub : z - (-α - β) = α + β + z := by ring
      have h1 : α + z = -β + (α + β + z) := by ring
      have h2 : β + z = -α + (α + β + z) := by ring
      have h3 : z = -α - β + (α + β + z) := by ring
      simp only [D, H₂, hsub, hy0, hzL, hzαβ', ↓reduceIte, hKernel_def, C₂, A₂, B₂, hζz hy0,
        hfac (α + β + z)]
      rw [← h1, ← h2, ← h3]
      field_simp [hy0, hgz, hσα, hσβ, hσz]
      ring
  have hD_off : ∀ z ∉ L.lattice, DifferentiableAt ℂ D z := fun z hzL ↦ by
    by_cases hzαβ : α + β + z ∈ L.lattice
    · let l : L.lattice := ⟨α + β + z, hzαβ⟩
      have heq : z = (-α - β) + (l : ℂ) := by dsimp [l]; ring
      have hshift : DifferentiableAt ℂ (fun w ↦ D (w - (l : ℂ))) z := by
        have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - (l : ℂ)) z :=
          differentiableAt_id.sub (differentiableAt_const (l : ℂ))
        have hDn' : DifferentiableAt ℂ D (z - (l : ℂ)) := by
          simpa [show z - (l : ℂ) = -α - β by rw [heq]; ring] using hD_nαβ
        exact hDn'.comp z hsub
      exact hshift.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        have := hD_per (l : ℂ) l.2 (w - (l : ℂ))
        simpa using this)
    · have hσz : L.weierstrassSigma z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzL
      have hσαβz : L.weierstrassSigma (α + β + z) ≠ 0 :=
        mt (L.weierstrassSigma_eq_zero_iff _).mp hzαβ
      have hdiff_rhs : DifferentiableAt ℂ
          (fun w ↦ hKernel L α β w -
            (L.weierstrassSigma (α + w) * L.weierstrassSigma (β + w) *
              L.weierstrassSigma (α + β)) /
              (L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma w *
                L.weierstrassSigma (α + β + w))) z := by
        have hζ1 : DifferentiableAt ℂ L.weierstrassZeta z :=
          (L.hasDerivAt_weierstrassZeta hzL).differentiableAt
        have hζ2 : DifferentiableAt ℂ (fun w ↦ L.weierstrassZeta (α + β + w)) z :=
          ((L.hasDerivAt_weierstrassZeta hzαβ).differentiableAt).comp z
            (differentiableAt_const (α + β) |>.add differentiableAt_id)
        have hs1 : DifferentiableAt ℂ (fun w ↦ L.weierstrassSigma (α + w)) z :=
          (L.differentiable_weierstrassSigma.comp
            (differentiable_const α |>.add differentiable_id)) z
        have hs2 : DifferentiableAt ℂ (fun w ↦ L.weierstrassSigma (β + w)) z :=
          (L.differentiable_weierstrassSigma.comp
            (differentiable_const β |>.add differentiable_id)) z
        have hs3 : DifferentiableAt ℂ (fun w ↦ L.weierstrassSigma (α + β + w)) z :=
          (L.differentiable_weierstrassSigma.comp
            (differentiable_const (α + β) |>.add differentiable_id)) z
        have hden : L.weierstrassSigma α * L.weierstrassSigma β * L.weierstrassSigma z *
            L.weierstrassSigma (α + β + z) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hσα hσβ) hσz) hσαβz
        exact (((differentiableAt_const _).add (differentiableAt_const _) |>.add hζ1).sub hζ2).sub
          (((hs1.mul hs2).mul_const _).div
            ((((differentiableAt_const _).mul (differentiableAt_const _)).mul
              (L.differentiable_weierstrassSigma z)).mul hs3) hden)
      refine hdiff_rhs.congr_of_eventuallyEq ?_
      have hmapz : Tendsto (fun w : ℂ ↦ α + β + w) (𝓝 z) (𝓝 (α + β + z)) :=
        (continuousAt_const.add continuousAt_id : ContinuousAt (fun w : ℂ ↦ α + β + w) z).tendsto
      have hnhds_w : ∀ᶠ w in 𝓝 z, w ∉ L.lattice :=
        L.isClosed_lattice.isOpen_compl.mem_nhds hzL
      have hnhds_αβw : ∀ᶠ w in 𝓝 z, α + β + w ∉ L.lattice :=
        hmapz.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hzαβ)
      filter_upwards [hnhds_w, hnhds_αβw] with w hwL hwαβ
      simp [D, hwL, hwαβ]
  have hD_diff : Differentiable ℂ D := L.differentiable_of_periodic hD_per hD_zero hD_off
  have hD_const : ∀ z : ℂ, D z = D (-α) := fun z ↦
    hD_diff.apply_eq_apply_of_bounded
      (IsZLattice.isCompact_range_of_periodic L.lattice D hD_diff.continuous
        fun y w hw ↦ hD_per w hw y).isBounded z (-α)
  have hnα : -α ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hα
  have hDnα : D (-α) = 0 := by
    simp [D, hnα, hβ, hKernel_def, show α + (-α) = 0 by ring,
      show α + β + (-α) = β by ring, L.weierstrassSigma_zero, L.weierstrassZeta_neg]
  intro z hzL hzαβ
  have hDz := hD_const z
  rw [hDnα] at hDz
  simp only [D, hzL, hzαβ, ↓reduceIte] at hDz
  exact sub_eq_zero.mp hDz

/-! ### Algebraic consequences for $\boldsymbol{h}(\alpha, \beta, x)$ -/

/-- AKP ratio identity for $\boldsymbol{h}$ (`\eqref{eq:h-identity}`):
$\frac{\boldsymbol{h}(\xi, \delta, \lambda)}{\boldsymbol{h}(\xi, \alpha, \lambda)} =
1 + \frac{\zeta(\delta) + \zeta(\xi + \alpha) - \zeta(\alpha) - \zeta(\xi + \delta)}
{\boldsymbol{h}(\xi + \delta, \alpha, \lambda)}$. -/
theorem hKernel_div_hKernel (L : PeriodPair) {ξ δ α lam : ℂ}
    (hξ : ξ ∉ L.lattice) (hδ : δ ∉ L.lattice) (hα : α ∉ L.lattice) (hlam : lam ∉ L.lattice)
    (hξδ : ξ + δ ∉ L.lattice) (hξα : ξ + α ∉ L.lattice) (hξδα : ξ + δ + α ∉ L.lattice)
    (hξlam : ξ + lam ∉ L.lattice) (hδlam : δ + lam ∉ L.lattice) (hαlam : α + lam ∉ L.lattice)
    (hξδlam : ξ + δ + lam ∉ L.lattice) (hξαlam : ξ + α + lam ∉ L.lattice)
    (hξδαlam : ξ + δ + α + lam ∉ L.lattice) :
    hKernel L ξ δ lam / hKernel L ξ α lam =
      1 + (L.weierstrassZeta δ + L.weierstrassZeta (ξ + α) -
        L.weierstrassZeta α - L.weierstrassZeta (ξ + δ)) / hKernel L (ξ + δ) α lam := by
  have h1 := hKernel_eq_lamePhi_div L hξ hδ hξδ hlam hξδlam
  have h2 := hKernel_eq_lamePhi_div L hξ hα hξα hlam hξαlam
  have h3 := hKernel_eq_lamePhi_div L hξδ hα hξδα hlam hξδαlam
  have h4 := hKernel_eq_lamePhi_div L hξα hδ (by rwa [show ξ + α + δ = ξ + δ + α by ring])
    hlam (by rwa [show ξ + α + δ + lam = ξ + δ + α + lam by ring])
  have hsum : hKernel L (ξ + δ) α lam +
      (L.weierstrassZeta δ + L.weierstrassZeta (ξ + α) -
        L.weierstrassZeta α - L.weierstrassZeta (ξ + δ)) = hKernel L (ξ + α) δ lam := by
    simp only [hKernel_def, show ξ + α + δ + lam = ξ + δ + α + lam by ring]
    ring
  have hne2 : hKernel L ξ α lam ≠ 0 := by
    rw [h2]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξ hlam hξlam)
      (lamePhi_ne_zero L hα hlam hαlam)) (lamePhi_ne_zero L hξα hlam hξαlam)
  have hne3 : hKernel L (ξ + δ) α lam ≠ 0 := by
    rw [h3]
    exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero L hξδ hlam hξδlam)
      (lamePhi_ne_zero L hα hlam hαlam)) (lamePhi_ne_zero L hξδα hlam hξδαlam)
  rw [one_add_div hne3, hsum, h1, h2, h3, h4]
  have hp1 : lamePhi L ξ lam ≠ 0 := lamePhi_ne_zero L hξ hlam hξlam
  have hp2 : lamePhi L δ lam ≠ 0 := lamePhi_ne_zero L hδ hlam hδlam
  have hp3 : lamePhi L α lam ≠ 0 := lamePhi_ne_zero L hα hlam hαlam
  have hp4 : lamePhi L (ξ + δ) lam ≠ 0 := lamePhi_ne_zero L hξδ hlam hξδlam
  have hp5 : lamePhi L (ξ + α) lam ≠ 0 := lamePhi_ne_zero L hξα hlam hξαlam
  have hp6 : lamePhi L (ξ + δ + α) lam ≠ 0 := lamePhi_ne_zero L hξδα hlam hξδαlam
  rw [show ξ + α + δ = ξ + δ + α by ring]
  field_simp [hp1, hp2, hp3, hp4, hp5, hp6]

/-- Appendix CKP partial-fraction identity for $\boldsymbol{h}$ (`\eqref{eq:hh-identity}`),
with $\widetilde{\xi} = \xi - 2\delta$. -/
theorem hKernel_ckp_partial_fraction (L : PeriodPair) {ξ δ α lam : ℂ}
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hα : α ∉ L.lattice) (hlam : lam ∉ L.lattice)
    (hξα : ξ + α ∉ L.lattice) (hξδα : ξ - δ + α ∉ L.lattice) (hξ2δα : ξ - 2 * δ + α ∉ L.lattice)
    (hαδ : α + δ ∉ L.lattice) (hαnδ : α - δ ∉ L.lattice)
    (hξlam : ξ + lam ∉ L.lattice) (hξδlam : ξ - δ + lam ∉ L.lattice)
    (hξ2δlam : ξ - 2 * δ + lam ∉ L.lattice)
    (hlamδ : lam + δ ∉ L.lattice) (hlamnδ : lam - δ ∉ L.lattice)
    (hαlam : α + lam ∉ L.lattice) (hξαlam : ξ + α + lam ∉ L.lattice)
    (hξ2δαlam : ξ - 2 * δ + α + lam ∉ L.lattice) :
    hKernel L (ξ - 2 * δ) δ lam /
        (hKernel L (ξ - 2 * δ) α lam * hKernel L ξ (-δ) lam) =
      (1 / hKernel L (ξ - 2 * δ) δ α) *
        (hKernel L ξ α (-δ) / hKernel L ξ α lam -
          hKernel L ξ (-δ) (-δ) / hKernel L ξ (-δ) lam) := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : -2 * δ ∉ L.lattice := by
    rw [show -2 * δ = -(2 * δ) by ring]
    exact mt L.lattice.neg_mem_iff.mp h2δ
  have h1 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hlam (by rwa [show ξ - 2 * δ + δ + lam = ξ - δ + lam by ring])
  have h2 := hKernel_eq_lamePhi_div L hξ2δ hα hξ2δα hlam hξ2δαlam
  have h3 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hlam (by rwa [show ξ + -δ + lam = ξ - δ + lam by ring])
  have h4 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hα (by rwa [show ξ - 2 * δ + δ + α = ξ - δ + α by ring])
  have h5 := hKernel_eq_lamePhi_div L hξ hα hξα hnδ (by rwa [show ξ + α + -δ = ξ - δ + α by ring])
  have h6 := hKernel_eq_lamePhi_div L hξ hα hξα hlam hξαlam
  have h7 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hnδ (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [show ξ - 2 * δ + δ = ξ - δ by ring, show ξ + -δ = ξ - δ by ring]
  have hthree := lamePhi_three_term L hξ2δ h2δ (by rwa [show ξ - 2 * δ + 2 * δ = ξ by ring])
    hαlam hlamnδ (by
      rw [show α + lam - (lam - δ) = α + δ by ring]
      exact hαδ)
  rw [show ξ - 2 * δ + 2 * δ = ξ by ring,
    show lam - δ - (α + lam) = -(α + δ) by ring,
    show α + lam - (lam - δ) = α + δ by ring] at hthree
  have hshift := lamePhi_div_lamePhi L hξ2δα hα hlam
    (by rwa [show ξ - 2 * δ + α - α = ξ - 2 * δ by ring]) hαlam
  rw [show ξ - 2 * δ + α - α = ξ - 2 * δ by ring] at hshift
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσnδ : L.weierstrassSigma (-δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hnδ
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσα : L.weierstrassSigma α ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hα
  have hσlam : L.weierstrassSigma lam ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlam
  have hσξα : L.weierstrassSigma (ξ + α) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξα
  have hσξδα : L.weierstrassSigma (ξ - δ + α) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδα
  have hσξ2δα : L.weierstrassSigma (ξ - 2 * δ + α) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δα
  have hσαδ : L.weierstrassSigma (α + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαδ
  have hσαnδ : L.weierstrassSigma (α - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hαnδ
  have hσξlam : L.weierstrassSigma (ξ + lam) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξlam
  have hσξδlam : L.weierstrassSigma (ξ - δ + lam) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδlam
  have hσξ2δlam : L.weierstrassSigma (ξ - 2 * δ + lam) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δlam
  have hσlamδ : L.weierstrassSigma (lam + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlamδ
  have hσlamnδ : L.weierstrassSigma (lam - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hlamnδ
  have hσαlam : L.weierstrassSigma (α + lam) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hαlam
  have hσξαlam : L.weierstrassSigma (ξ + α + lam) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξαlam
  have hσξ2δαlam : L.weierstrassSigma (ξ - 2 * δ + α + lam) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δαlam
  simp only [lamePhi_def, show -δ + lam = lam - δ by ring,
    show -δ + -δ = -2 * δ by ring, show -2 * δ = -(2 * δ) by ring,
    show 2 * δ + -(α + δ) = -(α - δ) by ring,
    show ξ - 2 * δ + (α + δ) = ξ - δ + α by ring,
    show ξ + (lam - δ) = ξ - δ + lam by ring,
    show ξ - 2 * δ + (α + lam) = ξ - 2 * δ + α + lam by ring,
    show 2 * δ + (lam - δ) = lam + δ by ring,
    show ξ + (α + lam) = ξ + α + lam by ring,
    show ξ + α + -δ = ξ - δ + α by ring,
    show δ + α = α + δ by ring,
    show δ + lam = lam + δ by ring,
    show ξ + -δ = ξ - δ by ring,
    show α + -δ = α - δ by ring,
    L.weierstrassSigma_neg] at hthree hshift ⊢
  simp only [show ξ - δ + -δ = ξ - 2 * δ by ring] at hthree hshift ⊢
  set s2δ : ℂ := L.weierstrassSigma (2 * δ)
  set sξ2δ : ℂ := L.weierstrassSigma (ξ - 2 * δ)
  set sξ2δα : ℂ := L.weierstrassSigma (ξ - 2 * δ + α)
  set sξ2δlam : ℂ := L.weierstrassSigma (ξ - 2 * δ + lam)
  set sξ2δαlam : ℂ := L.weierstrassSigma (ξ - 2 * δ + α + lam)
  field_simp [hσ2δ, hσδ, hσξ, hσξδ, hσξ2δ, hσα, hσlam, hσξα, hσξδα, hσξ2δα,
    hσαδ, hσαnδ, hσξlam, hσξδlam, hσξ2δlam, hσlamδ, hσlamnδ, hσαlam, hσξαlam, hσξ2δαlam]
    at hthree hshift ⊢
  rw [hthree]
  ring

/-- Reversed CKP partial-fraction identity for $\boldsymbol{h}$ (`\eqref{eq:hhh-identity}`),
obtained from `hKernel_ckp_partial_fraction` via
$(\xi, \delta, \alpha) \mapsto (\xi - 2\delta, -\delta, \beta)$. -/
theorem hKernel_ckp_partial_fraction_rev (L : PeriodPair) {ξ δ β lam : ℂ}
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hβ : β ∉ L.lattice) (hlam : lam ∉ L.lattice)
    (hξβ : ξ + β ∉ L.lattice) (hξδβ : ξ - δ + β ∉ L.lattice) (hξ2δβ : ξ - 2 * δ + β ∉ L.lattice)
    (hβδ : β + δ ∉ L.lattice) (hβnδ : β - δ ∉ L.lattice)
    (hξlam : ξ + lam ∉ L.lattice) (hξδlam : ξ - δ + lam ∉ L.lattice)
    (hξ2δlam : ξ - 2 * δ + lam ∉ L.lattice)
    (hlamδ : lam + δ ∉ L.lattice) (hlamnδ : lam - δ ∉ L.lattice)
    (hβlam : β + lam ∉ L.lattice) (hξβlam : ξ + β + lam ∉ L.lattice)
    (hξ2δβlam : ξ - 2 * δ + β + lam ∉ L.lattice) :
    hKernel L ξ (-δ) lam /
        (hKernel L ξ β lam * hKernel L (ξ - 2 * δ) δ lam) =
      (1 / hKernel L ξ (-δ) β) *
        (hKernel L (ξ - 2 * δ) β δ / hKernel L (ξ - 2 * δ) β lam -
          hKernel L (ξ - 2 * δ) δ δ / hKernel L (ξ - 2 * δ) δ lam) := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hn2δ : 2 * (-δ) ∉ L.lattice := by
    rw [show 2 * (-δ) = -(2 * δ) by ring]
    exact mt L.lattice.neg_mem_iff.mp h2δ
  have h := hKernel_ckp_partial_fraction L (ξ := ξ - 2 * δ) (δ := -δ) (α := β) (lam := lam)
    hξ2δ (by rwa [show ξ - 2 * δ - -δ = ξ - δ by ring])
    (by rwa [show ξ - 2 * δ - 2 * -δ = ξ by ring])
    hnδ hn2δ hβ hlam hξ2δβ
    (by rwa [show ξ - 2 * δ - -δ + β = ξ - δ + β by ring])
    (by rwa [show ξ - 2 * δ - 2 * -δ + β = ξ + β by ring])
    (by rwa [show β + -δ = β - δ by ring])
    (by rwa [show β - -δ = β + δ by ring])
    hξ2δlam
    (by rwa [show ξ - 2 * δ - -δ + lam = ξ - δ + lam by ring])
    (by rwa [show ξ - 2 * δ - 2 * -δ + lam = ξ + lam by ring])
    (by rwa [show lam + -δ = lam - δ by ring])
    (by rwa [show lam - -δ = lam + δ by ring])
    hβlam hξ2δβlam
    (by rwa [show ξ - 2 * δ - 2 * -δ + β + lam = ξ + β + lam by ring])
  simpa only [show ξ - 2 * δ - 2 * -δ = ξ by ring, neg_neg] using h

/-- Three-parameter identity for $\boldsymbol{h}$ (`\eqref{re-kai-2}`). -/
theorem hKernel_three_param_id (L : PeriodPair) {ξ δ ε ν : ℂ}
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (hεν : ε + ν ∉ L.lattice) (hξε : ξ + ε ∉ L.lattice) (hξν : ξ + ν ∉ L.lattice)
    (hξδε : ξ - δ + ε ∉ L.lattice) (hξ2δε : ξ - 2 * δ + ε ∉ L.lattice)
    (hξδν : ξ - δ + ν ∉ L.lattice) (hξ2δν : ξ - 2 * δ + ν ∉ L.lattice)
    (hξεν : ξ + ε + ν ∉ L.lattice) (hξ2δεν : ξ - 2 * δ + ε + ν ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice)
    (hνδ : ν + δ ∉ L.lattice) (hνnδ : ν - δ ∉ L.lattice) :
    1 - (hKernel L (ξ - 2 * δ) ε δ * hKernel L (ξ - 2 * δ) δ ν) /
          (hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) ε ν) -
        (hKernel L ξ ε (-δ) * hKernel L ξ (-δ) ν) /
          (hKernel L ξ (-δ) (-δ) * hKernel L ξ ε ν) = 0 := by
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have h1 := hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε hδ
    (by rwa [show ξ - 2 * δ + ε + δ = ξ - δ + ε by ring])
  have h2 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hν (by rwa [show ξ - 2 * δ + δ + ν = ξ - δ + ν by ring])
  have h3 := hKernel_eq_lamePhi_div L hξ2δ hδ (by rwa [show ξ - 2 * δ + δ = ξ - δ by ring])
    hδ (by rwa [show ξ - 2 * δ + δ + δ = ξ by ring])
  have h4 := hKernel_eq_lamePhi_div L hξ2δ hε hξ2δε hν hξ2δεν
  have h5 := hKernel_eq_lamePhi_div L hξ hε hξε hnδ
    (by rwa [show ξ + ε + -δ = ξ - δ + ε by ring])
  have h6 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hν (by rwa [show ξ + -δ + ν = ξ - δ + ν by ring])
  have h7 := hKernel_eq_lamePhi_div L hξ hnδ (by rwa [show ξ + -δ = ξ - δ by ring])
    hnδ (by rwa [show ξ + -δ + -δ = ξ - 2 * δ by ring])
  have h8 := hKernel_eq_lamePhi_div L hξ hε hξε hν hξεν
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  have hriem := L.weierstrassSigma_riemann_addition
    ((2 * ξ - 2 * δ + ε + ν) / 2) ((ε - ν) / 2)
    ((ε + ν + 2 * δ) / 2) ((ε + ν - 2 * δ) / 2)
  have e1 : (2 * ξ - 2 * δ + ε + ν) / 2 + (ε - ν) / 2 = ξ - δ + ε := by ring
  have e2 : (2 * ξ - 2 * δ + ε + ν) / 2 - (ε - ν) / 2 = ξ - δ + ν := by ring
  have e3 : (ε + ν + 2 * δ) / 2 + (ε + ν - 2 * δ) / 2 = ε + ν := by ring
  have e4 : (ε + ν + 2 * δ) / 2 - (ε + ν - 2 * δ) / 2 = 2 * δ := by ring
  have e5 : (2 * ξ - 2 * δ + ε + ν) / 2 + (ε + ν + 2 * δ) / 2 = ξ + ε + ν := by ring
  have e6 : (2 * ξ - 2 * δ + ε + ν) / 2 - (ε + ν + 2 * δ) / 2 = ξ - 2 * δ := by ring
  have e7 : (ε - ν) / 2 + (ε + ν - 2 * δ) / 2 = ε - δ := by ring
  have e8 : (ε - ν) / 2 - (ε + ν - 2 * δ) / 2 = -(ν - δ) := by ring
  have e9 : (2 * ξ - 2 * δ + ε + ν) / 2 + (ε + ν - 2 * δ) / 2 = ξ - 2 * δ + ε + ν := by ring
  have e10 : (2 * ξ - 2 * δ + ε + ν) / 2 - (ε + ν - 2 * δ) / 2 = ξ := by ring
  have e11 : (ε - ν) / 2 + (ε + ν + 2 * δ) / 2 = ε + δ := by ring
  have e12 : (ε - ν) / 2 - (ε + ν + 2 * δ) / 2 = -(ν + δ) := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
    L.weierstrassSigma_neg (ν - δ), L.weierstrassSigma_neg (ν + δ)] at hriem
  have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσξ : L.weierstrassSigma ξ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ
  have hσξδ : L.weierstrassSigma (ξ - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξδ
  have hσξ2δ : L.weierstrassSigma (ξ - 2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  have hσν : L.weierstrassSigma ν ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hν
  have hσεν : L.weierstrassSigma (ε + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hεν
  have hσξε : L.weierstrassSigma (ξ + ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξε
  have hσξν : L.weierstrassSigma (ξ + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξν
  have hσξδε : L.weierstrassSigma (ξ - δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδε
  have hσξ2δε : L.weierstrassSigma (ξ - 2 * δ + ε) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δε
  have hσξδν : L.weierstrassSigma (ξ - δ + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξδν
  have hσξ2δν : L.weierstrassSigma (ξ - 2 * δ + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δν
  have hσξεν : L.weierstrassSigma (ξ + ε + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξεν
  have hσξ2δεν : L.weierstrassSigma (ξ - 2 * δ + ε + ν) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp hξ2δεν
  have hσεδ : L.weierstrassSigma (ε + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hεδ
  have hσενδ : L.weierstrassSigma (ε - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hενδ
  have hσνδ : L.weierstrassSigma (ν + δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hνδ
  have hσνnδ : L.weierstrassSigma (ν - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hνnδ
  simp only [lamePhi_def, show ξ - 2 * δ + δ = ξ - δ by ring,
    show ξ - 2 * δ + ε + δ = ξ - δ + ε by ring, show ξ + -δ = ξ - δ by ring,
    show ξ + ε + -δ = ξ - δ + ε by ring, show -δ + ν = ν - δ by ring,
    show -δ + -δ = -(2 * δ) by ring, show δ + δ = 2 * δ by ring,
    show δ + ν = ν + δ by ring, L.weierstrassSigma_neg]
  simp only [show (ξ - δ) + δ = ξ by ring, show (ξ - δ) + -δ = ξ - 2 * δ by ring]
  set s2δ : ℂ := L.weierstrassSigma (2 * δ)
  set sξ2δ : ℂ := L.weierstrassSigma (ξ - 2 * δ)
  set sξ2δε : ℂ := L.weierstrassSigma (ξ - 2 * δ + ε)
  set sξ2δν : ℂ := L.weierstrassSigma (ξ - 2 * δ + ν)
  set sξ2δεν : ℂ := L.weierstrassSigma (ξ - 2 * δ + ε + ν)
  field_simp [hσ2δ, hσδ, hσξ, hσξδ, hσξ2δ, hσε, hσν, hσεν, hσξε, hσξν, hσξδε, hσξ2δε,
    hσξδν, hσξ2δν, hσξεν, hσξ2δεν, hσεδ, hσενδ, hσνδ, hσνnδ]
  linear_combination hriem

/-- Two-parameter squared identity for $\boldsymbol{h}$ (`\eqref{re-kai-1}`),
obtained from `hKernel_three_param_id` by setting $\nu = \varepsilon$. -/
theorem hKernel_two_param_sq_id (L : PeriodPair) {ξ δ ε : ℂ}
    (hξ : ξ ∉ L.lattice) (hξδ : ξ - δ ∉ L.lattice) (hξ2δ : ξ - 2 * δ ∉ L.lattice)
    (hδ : δ ∉ L.lattice) (h2δ : 2 * δ ∉ L.lattice) (hε : ε ∉ L.lattice)
    (h2ε : 2 * ε ∉ L.lattice) (hξε : ξ + ε ∉ L.lattice)
    (hξδε : ξ - δ + ε ∉ L.lattice) (hξ2δε : ξ - 2 * δ + ε ∉ L.lattice)
    (hξ2ε : ξ + 2 * ε ∉ L.lattice) (hξ2δ2ε : ξ - 2 * δ + 2 * ε ∉ L.lattice)
    (hεδ : ε + δ ∉ L.lattice) (hενδ : ε - δ ∉ L.lattice) :
    1 - hKernel L (ξ - 2 * δ) δ ε ^ 2 /
          (hKernel L (ξ - 2 * δ) δ δ * hKernel L (ξ - 2 * δ) ε ε) -
        hKernel L ξ (-δ) ε ^ 2 /
          (hKernel L ξ (-δ) (-δ) * hKernel L ξ ε ε) = 0 := by
  have h := hKernel_three_param_id L hξ hξδ hξ2δ hδ h2δ hε hε
    (by rwa [← two_mul]) hξε hξε hξδε hξ2δε hξδε hξ2δε
    (by rwa [show ξ + ε + ε = ξ + 2 * ε by ring])
    (by rwa [show ξ - 2 * δ + ε + ε = ξ - 2 * δ + 2 * ε by ring])
    hεδ hενδ hεδ hενδ
  rw [hKernel_comm_right L (ξ - 2 * δ) ε δ, ← sq, hKernel_comm_right L ξ ε (-δ), ← sq] at h
  exact h

/-- Non-vacuity witness on the lemniscatic period pair: $\boldsymbol{h}(1/4, 1/4, 1/4) \neq 0$. -/
theorem hKernel_lemniscatic_witness :
    hKernel PeriodPair.lemniscatic (1 / 4) (1 / 4) (1 / 4) ≠ 0 := by
  have h14 : (1 / 4 : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
    have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 4) (β := 0)).not.mpr
      (by norm_num)
    simpa [PeriodPair.lemniscatic_ω₁] using h
  have h12 : (1 / 4 : ℂ) + 1 / 4 ∉ PeriodPair.lemniscatic.lattice := by
    have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 0)).not.mpr
      (by norm_num)
    convert h using 1
    simp [PeriodPair.lemniscatic_ω₁]
    norm_num
  have h34 : (1 / 4 : ℂ) + 1 / 4 + 1 / 4 ∉ PeriodPair.lemniscatic.lattice := by
    have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := 3 / 4) (β := 0)).not.mpr
      (by norm_num)
    convert h using 1
    simp [PeriodPair.lemniscatic_ω₁]
    norm_num
  rw [hKernel_eq_lamePhi_div PeriodPair.lemniscatic h14 h14 h12 h14 h34]
  exact div_ne_zero (mul_ne_zero (lamePhi_ne_zero _ h14 h14 h12) (lamePhi_ne_zero _ h14 h14 h12))
    (lamePhi_ne_zero _ h12 h14 h34)

end Papers.arxiv_2511_18300
