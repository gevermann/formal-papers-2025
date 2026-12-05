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

public import Papers.arxiv_2511_18300.EllipticIdentities

/-!
# The Parameter-Free and Elliptically Parametrized Lattice CKP Equations

This module formalizes the 3D lattice shift operators (`\eqref{shift-thb}`), the parameter-free
lattice CKP equation (`\eqref{eq:CKP}`), the elliptically parametrized lattice CKP equations
(`\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP-tau-ff}`), and the exact gauge equivalence relating
them (Section 1 and Section 3.2 of `arXiv:2511.18300v1`).

## Main definitions

* `Papers.arxiv_2511_18300.shiftN`, `Papers.arxiv_2511_18300.shiftM`,
  `Papers.arxiv_2511_18300.shiftL`: forward lattice shift operators
  $\widetilde{F}, \widehat{F}, \overline{F}$ (`\eqref{shift-thb}`).
* `Papers.arxiv_2511_18300.unshiftN`, `Papers.arxiv_2511_18300.unshiftM`,
  `Papers.arxiv_2511_18300.unshiftL`: backward lattice shift operators
  $\undertilde{F}, \underhat{F}, \underline{F}$.
* `Papers.arxiv_2511_18300.latticeCKPResidual`, `Papers.arxiv_2511_18300.IsLatticeCKP`:
  the parameter-free lattice CKP equation (Cayley $2 \times 2 \times 2$ hyperdeterminant,
  `\eqref{eq:CKP}`).
* `Papers.arxiv_2511_18300.ellipticLatticeCKPResidual`,
  `Papers.arxiv_2511_18300.IsEllipticLatticeCKP`: the elliptically parametrized lattice CKP
  equation in Weierstrass $\sigma$-form (`\eqref{eq:CKP-tau-f}`).
* `Papers.arxiv_2511_18300.ellipticLatticeCKPPhiResidual`,
  `Papers.arxiv_2511_18300.IsEllipticLatticeCKPPhi`: the Lamé $\Phi$-form of the elliptic
  lattice CKP equation (`\eqref{eq:CKP-tau-ff}`).
* `Papers.arxiv_2511_18300.ellipticCKPGaugeFactor`: the exponential-of-quadratic gauge factor
  connecting `IsEllipticLatticeCKP` and `IsLatticeCKP` (Section 3.2).

## Main results

* `Papers.arxiv_2511_18300.ellipticLatticeCKPPhiResidual_eq`,
  `Papers.arxiv_2511_18300.isEllipticLatticeCKPPhi_iff_isEllipticLatticeCKP`: equivalence
  between the $\Phi$-form `\eqref{eq:CKP-tau-ff}` and $\sigma$-form `\eqref{eq:CKP-tau-f}`.
* `Papers.arxiv_2511_18300.ellipticLatticeCKPResidual_gauge_eq`,
  `Papers.arxiv_2511_18300.isEllipticLatticeCKP_gauge_iff`: gauge equivalence between
  `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}`.
* `Papers.arxiv_2511_18300.isLatticeCKP_const`,
  `Papers.arxiv_2511_18300.isEllipticLatticeCKP_lemniscatic_witness`: non-vacuity witnesses.

## Source correspondence

* `Ell-CKP.tex`:
  - Section 1, `\eqref{eq:CKP}`, `\eqref{shift-thb}`: `shiftN`, `shiftM`,
    `shiftL`, `unshiftN`, `unshiftM`, `unshiftL`, `IsLatticeCKP`.
  - Section 1, `\eqref{eq:CKP-tau-f}`: `IsEllipticLatticeCKP`.
  - Section 3.2, `\eqref{eq:CKP-tau-ff}` and gauge transformation: `IsEllipticLatticeCKPPhi`,
    `ellipticCKPGaugeFactor`, `isEllipticLatticeCKP_gauge_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex PeriodPair

namespace Papers.arxiv_2511_18300

/-! ### 3D lattice shift operators (`\eqref{shift-thb}`) -/

section LatticeShifts

variable {α : Type*}

/-- Forward shift in the first lattice direction $n \mapsto n + 1$ ($\widetilde{F}$). -/
@[expose] def shiftN (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F (n + 1) m l

/-- Forward shift in the second lattice direction $m \mapsto m + 1$ ($\widehat{F}$). -/
@[expose] def shiftM (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F n (m + 1) l

/-- Forward shift in the third lattice direction $l \mapsto l + 1$ ($\overline{F}$). -/
@[expose] def shiftL (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F n m (l + 1)

/-- Backward shift in the first lattice direction $n \mapsto n - 1$ ($\undertilde{F}$). -/
@[expose] def unshiftN (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F (n - 1) m l

/-- Backward shift in the second lattice direction $m \mapsto m - 1$ ($\underhat{F}$). -/
@[expose] def unshiftM (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F n (m - 1) l

/-- Backward shift in the third lattice direction $l \mapsto l - 1$ ($\underline{F}$). -/
@[expose] def unshiftL (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) : α := F n m (l - 1)

@[simp, grind =] theorem shiftN_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftN F n m l = F (n + 1) m l := rfl

@[simp, grind =] theorem shiftM_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftM F n m l = F n (m + 1) l := rfl

@[simp, grind =] theorem shiftL_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftL F n m l = F n m (l + 1) := rfl

@[simp, grind =] theorem unshiftN_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    unshiftN F n m l = F (n - 1) m l := rfl

@[simp, grind =] theorem unshiftM_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    unshiftM F n m l = F n (m - 1) l := rfl

@[simp, grind =] theorem unshiftL_apply (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    unshiftL F n m l = F n m (l - 1) := rfl

theorem shiftN_shiftM (F : ℤ → ℤ → ℤ → α) : shiftN (shiftM F) = shiftM (shiftN F) := rfl

theorem shiftM_shiftL (F : ℤ → ℤ → ℤ → α) : shiftM (shiftL F) = shiftL (shiftM F) := rfl

theorem shiftN_shiftL (F : ℤ → ℤ → ℤ → α) : shiftN (shiftL F) = shiftL (shiftN F) := rfl

theorem shiftN_unshiftN (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftN (unshiftN F) n m l = F n m l := by
  simp

theorem shiftM_unshiftM (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftM (unshiftM F) n m l = F n m l := by
  simp

theorem shiftL_unshiftL (F : ℤ → ℤ → ℤ → α) (n m l : ℤ) :
    shiftL (unshiftL F) n m l = F n m l := by
  simp

end LatticeShifts

/-! ### Parameter-free and elliptically parametrized lattice CKP equations -/

/-- The quartic Cayley hyperdeterminant residual of the parameter-free lattice CKP equation
(`\eqref{eq:CKP}`) at `(n, m, l)`. -/
@[expose] def latticeCKPResidual (F : ℤ → ℤ → ℤ → ℂ) (n m l : ℤ) : ℂ :=
  (F n m l * shiftM (shiftN (shiftL F)) n m l +
      shiftN F n m l * shiftM (shiftL F) n m l -
      shiftM F n m l * shiftN (shiftL F) n m l -
      shiftL F n m l * shiftM (shiftN F) n m l) ^ 2 -
    4 * (shiftM (shiftN F) n m l * shiftN (shiftL F) n m l -
          shiftN F n m l * shiftM (shiftN (shiftL F)) n m l) *
      (shiftM F n m l * shiftL F n m l - F n m l * shiftM (shiftL F) n m l)

/-- Definitional unfolding of `latticeCKPResidual`. -/
theorem latticeCKPResidual_def (F : ℤ → ℤ → ℤ → ℂ) (n m l : ℤ) :
    latticeCKPResidual F n m l =
      (F n m l * shiftM (shiftN (shiftL F)) n m l +
          shiftN F n m l * shiftM (shiftL F) n m l -
          shiftM F n m l * shiftN (shiftL F) n m l -
          shiftL F n m l * shiftM (shiftN F) n m l) ^ 2 -
        4 * (shiftM (shiftN F) n m l * shiftN (shiftL F) n m l -
              shiftN F n m l * shiftM (shiftN (shiftL F)) n m l) *
          (shiftM F n m l * shiftL F n m l - F n m l * shiftM (shiftL F) n m l) :=
  rfl

/-- Predicate asserting that `F : ℤ → ℤ → ℤ → ℂ` satisfies the parameter-free lattice CKP
equation (`\eqref{eq:CKP}`) everywhere on $\mathbb{Z}^3$. -/
@[expose] def IsLatticeCKP (F : ℤ → ℤ → ℤ → ℂ) : Prop :=
  ∀ n m l : ℤ, latticeCKPResidual F n m l = 0

/-- The residual of the elliptically parametrized lattice CKP equation in Weierstrass
$\sigma$-form (`\eqref{eq:CKP-tau-f}`) at `(n, m, l)`. -/
@[expose] def ellipticLatticeCKPResidual (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ)
    (n m l : ℤ) : ℂ :=
  let s_ed_m := L.weierstrassSigma (ε - δ) ^ 2
  let s_ed_p := L.weierstrassSigma (ε + δ) ^ 2
  let s_ne_m := L.weierstrassSigma (ν - ε) ^ 2
  let s_en_p := L.weierstrassSigma (ε + ν) ^ 2
  let s_dn_m := L.weierstrassSigma (δ - ν) ^ 2
  let s_dn_p := L.weierstrassSigma (δ + ν) ^ 2
  (s_ed_m * s_ne_m * s_dn_m * (f n m l * shiftM (shiftN (shiftL f)) n m l) +
      s_ed_p * s_ne_m * s_dn_p * (shiftN f n m l * shiftM (shiftL f) n m l) -
      s_ed_p * s_en_p * s_dn_m * (shiftM f n m l * shiftN (shiftL f) n m l) -
      s_ed_m * s_en_p * s_dn_p * (shiftL f n m l * shiftM (shiftN f) n m l)) ^ 2 -
    4 * (s_ed_m * s_ed_p * s_dn_m * s_dn_p) *
      (s_en_p * (shiftN (shiftL f) n m l * shiftM (shiftN f) n m l) -
        s_ne_m * (shiftM (shiftN (shiftL f)) n m l * shiftN f n m l)) *
      (s_en_p * (shiftL f n m l * shiftM f n m l) -
        s_ne_m * (shiftM (shiftL f) n m l * f n m l))

/-- Definitional unfolding of `ellipticLatticeCKPResidual`. -/
theorem ellipticLatticeCKPResidual_def (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ)
    (n m l : ℤ) :
    ellipticLatticeCKPResidual L δ ε ν f n m l =
      let s_ed_m := L.weierstrassSigma (ε - δ) ^ 2
      let s_ed_p := L.weierstrassSigma (ε + δ) ^ 2
      let s_ne_m := L.weierstrassSigma (ν - ε) ^ 2
      let s_en_p := L.weierstrassSigma (ε + ν) ^ 2
      let s_dn_m := L.weierstrassSigma (δ - ν) ^ 2
      let s_dn_p := L.weierstrassSigma (δ + ν) ^ 2
      (s_ed_m * s_ne_m * s_dn_m * (f n m l * shiftM (shiftN (shiftL f)) n m l) +
          s_ed_p * s_ne_m * s_dn_p * (shiftN f n m l * shiftM (shiftL f) n m l) -
          s_ed_p * s_en_p * s_dn_m * (shiftM f n m l * shiftN (shiftL f) n m l) -
          s_ed_m * s_en_p * s_dn_p * (shiftL f n m l * shiftM (shiftN f) n m l)) ^ 2 -
        4 * (s_ed_m * s_ed_p * s_dn_m * s_dn_p) *
          (s_en_p * (shiftN (shiftL f) n m l * shiftM (shiftN f) n m l) -
            s_ne_m * (shiftM (shiftN (shiftL f)) n m l * shiftN f n m l)) *
          (s_en_p * (shiftL f n m l * shiftM f n m l) -
            s_ne_m * (shiftM (shiftL f) n m l * f n m l)) :=
  rfl

/-- Predicate asserting that `f : ℤ → ℤ → ℤ → ℂ` satisfies the elliptically parametrized
lattice CKP equation (`\eqref{eq:CKP-tau-f}`). -/
@[expose] def IsEllipticLatticeCKP (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ) : Prop :=
  ∀ n m l : ℤ, ellipticLatticeCKPResidual L δ ε ν f n m l = 0

/-- The residual of the Lamé $\Phi$-form of the elliptically parametrized lattice CKP equation
(`\eqref{eq:CKP-tau-ff}`) at `(n, m, l)`. -/
@[expose] def ellipticLatticeCKPPhiResidual (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ)
    (n m l : ℤ) : ℂ :=
  let p_nd_e := lamePhi L (-δ) ε ^ 2
  let p_d_e := lamePhi L δ ε ^ 2
  let p_ne_n := lamePhi L (-ε) ν ^ 2
  let p_n_e := lamePhi L ν ε ^ 2
  let p_nn_d := lamePhi L (-ν) δ ^ 2
  let p_n_d := lamePhi L ν δ ^ 2
  (p_nd_e * p_ne_n * p_nn_d * (f n m l * shiftL (shiftM (shiftN f)) n m l) +
      p_d_e * p_ne_n * p_n_d * (shiftN f n m l * shiftM (shiftL f) n m l) -
      p_d_e * p_n_e * p_nn_d * (shiftM f n m l * shiftL (shiftN f) n m l) -
      p_nd_e * p_n_e * p_n_d * (shiftL f n m l * shiftM (shiftN f) n m l)) ^ 2 -
    4 * (p_nd_e * p_d_e * p_nn_d * p_n_d) *
      (p_n_e * (shiftL (shiftN f) n m l * shiftM (shiftN f) n m l) -
        p_ne_n * (shiftL (shiftM (shiftN f)) n m l * shiftN f n m l)) *
      (p_n_e * (shiftL f n m l * shiftM f n m l) -
        p_ne_n * (shiftL (shiftM f) n m l * f n m l))

/-- Definitional unfolding of `ellipticLatticeCKPPhiResidual`. -/
theorem ellipticLatticeCKPPhiResidual_def (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ)
    (n m l : ℤ) :
    ellipticLatticeCKPPhiResidual L δ ε ν f n m l =
      let p_nd_e := lamePhi L (-δ) ε ^ 2
      let p_d_e := lamePhi L δ ε ^ 2
      let p_ne_n := lamePhi L (-ε) ν ^ 2
      let p_n_e := lamePhi L ν ε ^ 2
      let p_nn_d := lamePhi L (-ν) δ ^ 2
      let p_n_d := lamePhi L ν δ ^ 2
      (p_nd_e * p_ne_n * p_nn_d * (f n m l * shiftL (shiftM (shiftN f)) n m l) +
          p_d_e * p_ne_n * p_n_d * (shiftN f n m l * shiftM (shiftL f) n m l) -
          p_d_e * p_n_e * p_nn_d * (shiftM f n m l * shiftL (shiftN f) n m l) -
          p_nd_e * p_n_e * p_n_d * (shiftL f n m l * shiftM (shiftN f) n m l)) ^ 2 -
        4 * (p_nd_e * p_d_e * p_nn_d * p_n_d) *
          (p_n_e * (shiftL (shiftN f) n m l * shiftM (shiftN f) n m l) -
            p_ne_n * (shiftL (shiftM (shiftN f)) n m l * shiftN f n m l)) *
          (p_n_e * (shiftL f n m l * shiftM f n m l) -
            p_ne_n * (shiftL (shiftM f) n m l * f n m l)) :=
  rfl

/-- Predicate asserting that `f : ℤ → ℤ → ℤ → ℂ` satisfies the Lamé $\Phi$-form of the
elliptically parametrized lattice CKP equation (`\eqref{eq:CKP-tau-ff}`). -/
@[expose] def IsEllipticLatticeCKPPhi (L : PeriodPair) (δ ε ν : ℂ) (f : ℤ → ℤ → ℤ → ℂ) : Prop :=
  ∀ n m l : ℤ, ellipticLatticeCKPPhiResidual L δ ε ν f n m l = 0

/-- Exact algebraic relation between the $\Phi$-form residual (`\eqref{eq:CKP-tau-ff}`) and the
$\sigma$-form residual (`\eqref{eq:CKP-tau-f}`). -/
theorem ellipticLatticeCKPPhiResidual_eq (L : PeriodPair) {δ ε ν : ℂ}
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (f : ℤ → ℤ → ℤ → ℂ) (n m l : ℤ) :
    (L.weierstrassSigma δ * L.weierstrassSigma ε * L.weierstrassSigma ν) ^ 8 *
        ellipticLatticeCKPPhiResidual L δ ε ν f n m l =
      ellipticLatticeCKPResidual L δ ε ν f n m l := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  have hσν : L.weierstrassSigma ν ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hν
  simp only [ellipticLatticeCKPPhiResidual, ellipticLatticeCKPResidual, lamePhi_def,
    shiftN_apply, shiftM_apply, shiftL_apply,
    show -δ + ε = ε - δ by ring, show δ + ε = ε + δ by ring,
    show -ε + ν = ν - ε by ring, show ν + ε = ε + ν by ring,
    show -ν + δ = δ - ν by ring, show ν + δ = δ + ν by ring,
    L.weierstrassSigma_neg]
  field_simp [hσδ, hσε, hσν]

/-- Equivalence between `\eqref{eq:CKP-tau-ff}` and `\eqref{eq:CKP-tau-f}` when
$\delta, \varepsilon, \nu \notin \Lambda_L$. -/
theorem isEllipticLatticeCKPPhi_iff_isEllipticLatticeCKP (L : PeriodPair) {δ ε ν : ℂ}
    (hδ : δ ∉ L.lattice) (hε : ε ∉ L.lattice) (hν : ν ∉ L.lattice)
    (f : ℤ → ℤ → ℤ → ℂ) :
    IsEllipticLatticeCKPPhi L δ ε ν f ↔ IsEllipticLatticeCKP L δ ε ν f := by
  have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
  have hσε : L.weierstrassSigma ε ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hε
  have hσν : L.weierstrassSigma ν ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hν
  have hpre : (L.weierstrassSigma δ * L.weierstrassSigma ε * L.weierstrassSigma ν) ^ 8 ≠ 0 :=
    pow_ne_zero 8 (mul_ne_zero (mul_ne_zero hσδ hσε) hσν)
  constructor <;> intro h n m l
  · rw [← ellipticLatticeCKPPhiResidual_eq L hδ hε hν, h n m l, mul_zero]
  · have := ellipticLatticeCKPPhiResidual_eq L hδ hε hν f n m l
    rw [h n m l, mul_eq_zero] at this
    exact this.resolve_left hpre

/-! ### Gauge equivalence between `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}` -/

/-- The gauge factor relating solutions $f$ of `\eqref{eq:CKP-tau-f}` and solutions $F$ of
`\eqref{eq:CKP}` (Section 3.2):
$G_{n,m,l} = \left(\frac{\sigma(-\delta-\varepsilon)}{\sigma(-\delta+\varepsilon)}\right)^{2nm}
\left(\frac{\sigma(-\varepsilon-\nu)}{\sigma(-\varepsilon+\nu)}\right)^{2ml}
\left(\frac{\sigma(-\nu-\delta)}{\sigma(-\nu+\delta)}\right)^{2nl}$. -/
def ellipticCKPGaugeFactor (L : PeriodPair) (δ ε ν : ℂ) (n m l : ℤ) : ℂ :=
  (L.weierstrassSigma (-δ - ε) / L.weierstrassSigma (-δ + ε)) ^ (2 * n * m) *
    (L.weierstrassSigma (-ε - ν) / L.weierstrassSigma (-ε + ν)) ^ (2 * m * l) *
    (L.weierstrassSigma (-ν - δ) / L.weierstrassSigma (-ν + δ)) ^ (2 * n * l)

/-- Nonvanishing of `ellipticCKPGaugeFactor` off the period lattice. -/
theorem ellipticCKPGaugeFactor_ne_zero (L : PeriodPair) {δ ε ν : ℂ}
    (h1 : δ + ε ∉ L.lattice) (h2 : ε - δ ∉ L.lattice)
    (h3 : ε + ν ∉ L.lattice) (h4 : ν - ε ∉ L.lattice)
    (h5 : δ + ν ∉ L.lattice) (h6 : δ - ν ∉ L.lattice) (n m l : ℤ) :
    ellipticCKPGaugeFactor L δ ε ν n m l ≠ 0 := by
  have s1 : L.weierstrassSigma (-δ - ε) ≠ 0 := by
    rw [show -δ - ε = -(δ + ε) by ring, L.weierstrassSigma_neg]
    exact neg_ne_zero.mpr (mt (L.weierstrassSigma_eq_zero_iff _).mp h1)
  have s2 : L.weierstrassSigma (-δ + ε) ≠ 0 := by
    rw [show -δ + ε = ε - δ by ring]
    exact mt (L.weierstrassSigma_eq_zero_iff _).mp h2
  have s3 : L.weierstrassSigma (-ε - ν) ≠ 0 := by
    rw [show -ε - ν = -(ε + ν) by ring, L.weierstrassSigma_neg]
    exact neg_ne_zero.mpr (mt (L.weierstrassSigma_eq_zero_iff _).mp h3)
  have s4 : L.weierstrassSigma (-ε + ν) ≠ 0 := by
    rw [show -ε + ν = ν - ε by ring]
    exact mt (L.weierstrassSigma_eq_zero_iff _).mp h4
  have s5 : L.weierstrassSigma (-ν - δ) ≠ 0 := by
    rw [show -ν - δ = -(δ + ν) by ring, L.weierstrassSigma_neg]
    exact neg_ne_zero.mpr (mt (L.weierstrassSigma_eq_zero_iff _).mp h5)
  have s6 : L.weierstrassSigma (-ν + δ) ≠ 0 := by
    rw [show -ν + δ = δ - ν by ring]
    exact mt (L.weierstrassSigma_eq_zero_iff _).mp h6
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (div_ne_zero s1 s2))
    (zpow_ne_zero _ (div_ne_zero s3 s4))) (zpow_ne_zero _ (div_ne_zero s5 s6))

/-- Exact residual transformation under the gauge map
$f_{n,m,l} = G_{n,m,l}\,F_{n,m,l}$ (Section 3.2). -/
theorem ellipticLatticeCKPResidual_gauge_eq (L : PeriodPair) {δ ε ν : ℂ}
    (h1 : δ + ε ∉ L.lattice) (h2 : ε - δ ∉ L.lattice)
    (h3 : ε + ν ∉ L.lattice) (h4 : ν - ε ∉ L.lattice)
    (h5 : δ + ν ∉ L.lattice) (h6 : δ - ν ∉ L.lattice)
    (F : ℤ → ℤ → ℤ → ℂ) (n m l : ℤ) :
    let a := L.weierstrassSigma (-δ - ε) / L.weierstrassSigma (-δ + ε)
    let b := L.weierstrassSigma (-ε - ν) / L.weierstrassSigma (-ε + ν)
    let c := L.weierstrassSigma (-ν - δ) / L.weierstrassSigma (-ν + δ)
    let pre := ellipticCKPGaugeFactor L δ ε ν n m l ^ 2 *
      a ^ (2 * (n + m)) * b ^ (2 * (m + l)) * c ^ (2 * (n + l)) *
      (L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
        L.weierstrassSigma (δ + ν) ^ 2)
    ellipticLatticeCKPResidual L δ ε ν
      (fun n' m' l' ↦ ellipticCKPGaugeFactor L δ ε ν n' m' l' * F n' m' l') n m l =
      pre ^ 2 * latticeCKPResidual F n m l := by
  intro a b c pre
  have hσ_ed_m : L.weierstrassSigma (ε - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2
  have hσ_ne_m : L.weierstrassSigma (ν - ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h4
  have hσ_dn_m : L.weierstrassSigma (δ - ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h6
  have hσ_ed_p : L.weierstrassSigma (ε + δ) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (by rwa [add_comm])
  have hσ_en_p : L.weierstrassSigma (ε + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h3
  have hσ_dn_p : L.weierstrassSigma (δ + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h5
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [show -δ - ε = -(ε + δ) by ring, show -δ + ε = ε - δ by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_ed_p) hσ_ed_m
  have hb : b ≠ 0 := by
    dsimp [b]
    rw [show -ε - ν = -(ε + ν) by ring, show -ε + ν = ν - ε by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_en_p) hσ_ne_m
  have hc : c ≠ 0 := by
    dsimp [c]
    rw [show -ν - δ = -(δ + ν) by ring, show -ν + δ = δ - ν by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_dn_p) hσ_dn_m
  have ha2 : a ^ (2 : ℤ) * L.weierstrassSigma (ε - δ) ^ 2 = L.weierstrassSigma (ε + δ) ^ 2 := by
    dsimp [a]
    rw [show -δ - ε = -(ε + δ) by ring, show -δ + ε = ε - δ by ring, L.weierstrassSigma_neg]
    norm_cast
    field_simp [hσ_ed_m]
  have hb2 : b ^ (2 : ℤ) * L.weierstrassSigma (ν - ε) ^ 2 = L.weierstrassSigma (ε + ν) ^ 2 := by
    dsimp [b]
    rw [show -ε - ν = -(ε + ν) by ring, show -ε + ν = ν - ε by ring, L.weierstrassSigma_neg]
    norm_cast
    field_simp [hσ_ne_m]
  have hc2 : c ^ (2 : ℤ) * L.weierstrassSigma (δ - ν) ^ 2 = L.weierstrassSigma (δ + ν) ^ 2 := by
    dsimp [c]
    rw [show -ν - δ = -(δ + ν) by ring, show -ν + δ = δ - ν by ring, L.weierstrassSigma_neg]
    norm_cast
    field_simp [hσ_dn_m]
  have hG000 : ellipticCKPGaugeFactor L δ ε ν n m l =
      a ^ (2 * n * m) * b ^ (2 * m * l) * c ^ (2 * n * l) := rfl
  have hG100 : ellipticCKPGaugeFactor L δ ε ν (n + 1) m l =
      ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * m) * c ^ (2 * l)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' : a ^ (2 * (n + 1) * m) = a ^ (2 * n * m) * a ^ (2 * m) := by
      rw [← zpow_add₀ ha]; congr 1; ring
    have hc' : c ^ (2 * (n + 1) * l) = c ^ (2 * n * l) * c ^ (2 * l) := by
      rw [← zpow_add₀ hc]; congr 1; ring
    rw [ha', hc']; ring
  have hG010 : ellipticCKPGaugeFactor L δ ε ν n (m + 1) l =
      ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * n) * b ^ (2 * l)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' : a ^ (2 * n * (m + 1)) = a ^ (2 * n * m) * a ^ (2 * n) := by
      rw [← zpow_add₀ ha]; congr 1; ring
    have hb' : b ^ (2 * (m + 1) * l) = b ^ (2 * m * l) * b ^ (2 * l) := by
      rw [← zpow_add₀ hb]; congr 1; ring
    rw [ha', hb']; ring
  have hG001 : ellipticCKPGaugeFactor L δ ε ν n m (l + 1) =
      ellipticCKPGaugeFactor L δ ε ν n m l * (b ^ (2 * m) * c ^ (2 * n)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have hb' : b ^ (2 * m * (l + 1)) = b ^ (2 * m * l) * b ^ (2 * m) := by
      rw [← zpow_add₀ hb]; congr 1; ring
    have hc' : c ^ (2 * n * (l + 1)) = c ^ (2 * n * l) * c ^ (2 * n) := by
      rw [← zpow_add₀ hc]; congr 1; ring
    rw [hb', hc']; ring
  have hG110 : ellipticCKPGaugeFactor L δ ε ν (n + 1) (m + 1) l =
      ellipticCKPGaugeFactor L δ ε ν n m l *
        (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * l) * c ^ (2 * l)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' :
        a ^ (2 * (n + 1) * (m + 1)) = a ^ (2 * n * m) * a ^ (2 * (n + m)) * a ^ (2 : ℤ) := by
      rw [← zpow_add₀ ha, ← zpow_add₀ ha]; congr 1; ring
    have hb' : b ^ (2 * (m + 1) * l) = b ^ (2 * m * l) * b ^ (2 * l) := by
      rw [← zpow_add₀ hb]; congr 1; ring
    have hc' : c ^ (2 * (n + 1) * l) = c ^ (2 * n * l) * c ^ (2 * l) := by
      rw [← zpow_add₀ hc]; congr 1; ring
    rw [ha', hb', hc']; ring
  have hG101 : ellipticCKPGaugeFactor L δ ε ν (n + 1) m (l + 1) =
      ellipticCKPGaugeFactor L δ ε ν n m l *
        (a ^ (2 * m) * b ^ (2 * m) * c ^ (2 * (n + l)) * c ^ (2 : ℤ)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' : a ^ (2 * (n + 1) * m) = a ^ (2 * n * m) * a ^ (2 * m) := by
      rw [← zpow_add₀ ha]; congr 1; ring
    have hb' : b ^ (2 * m * (l + 1)) = b ^ (2 * m * l) * b ^ (2 * m) := by
      rw [← zpow_add₀ hb]; congr 1; ring
    have hc' :
        c ^ (2 * (n + 1) * (l + 1)) = c ^ (2 * n * l) * c ^ (2 * (n + l)) * c ^ (2 : ℤ) := by
      rw [← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1; ring
    rw [ha', hb', hc']; ring
  have hG011 : ellipticCKPGaugeFactor L δ ε ν n (m + 1) (l + 1) =
      ellipticCKPGaugeFactor L δ ε ν n m l *
        (a ^ (2 * n) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) * c ^ (2 * n)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' : a ^ (2 * n * (m + 1)) = a ^ (2 * n * m) * a ^ (2 * n) := by
      rw [← zpow_add₀ ha]; congr 1; ring
    have hb' :
        b ^ (2 * (m + 1) * (l + 1)) = b ^ (2 * m * l) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) := by
      rw [← zpow_add₀ hb, ← zpow_add₀ hb]; congr 1; ring
    have hc' : c ^ (2 * n * (l + 1)) = c ^ (2 * n * l) * c ^ (2 * n) := by
      rw [← zpow_add₀ hc]; congr 1; ring
    rw [ha', hb', hc']; ring
  have hG111 : ellipticCKPGaugeFactor L δ ε ν (n + 1) (m + 1) (l + 1) =
      ellipticCKPGaugeFactor L δ ε ν n m l *
        (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) *
          c ^ (2 * (n + l)) * c ^ (2 : ℤ)) := by
    dsimp only [ellipticCKPGaugeFactor]
    have ha' :
        a ^ (2 * (n + 1) * (m + 1)) = a ^ (2 * n * m) * a ^ (2 * (n + m)) * a ^ (2 : ℤ) := by
      rw [← zpow_add₀ ha, ← zpow_add₀ ha]; congr 1; ring
    have hb' :
        b ^ (2 * (m + 1) * (l + 1)) = b ^ (2 * m * l) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) := by
      rw [← zpow_add₀ hb, ← zpow_add₀ hb]; congr 1; ring
    have hc' :
        c ^ (2 * (n + 1) * (l + 1)) = c ^ (2 * n * l) * c ^ (2 * (n + l)) * c ^ (2 : ℤ) := by
      rw [← zpow_add₀ hc, ← zpow_add₀ hc]; congr 1; ring
    rw [ha', hb', hc']
    ring
  simp only [ellipticLatticeCKPResidual, latticeCKPResidual,
    shiftN_apply, shiftM_apply, shiftL_apply, hG100, hG010, hG001, hG110, hG101, hG011, hG111]
  dsimp only [pre]
  have ha_split : a ^ (2 * (n + m)) = a ^ (2 * n) * a ^ (2 * m) := by
    rw [← zpow_add₀ ha]; congr 1; ring
  have hb_split : b ^ (2 * (m + l)) = b ^ (2 * m) * b ^ (2 * l) := by
    rw [← zpow_add₀ hb]; congr 1; ring
  have hc_split : c ^ (2 * (n + l)) = c ^ (2 * n) * c ^ (2 * l) := by
    rw [← zpow_add₀ hc]; congr 1; ring
  calc
    (L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
          L.weierstrassSigma (δ - ν) ^ 2 *
          (ellipticCKPGaugeFactor L δ ε ν n m l * F n m l *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) *
                c ^ (2 * (n + l)) * c ^ (2 : ℤ)) *
              F (n + 1) (m + 1) (l + 1))) +
        L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ν - ε) ^ 2 *
          L.weierstrassSigma (δ + ν) ^ 2 *
          (ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * m) * c ^ (2 * l)) * F (n + 1) m l *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * n) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) * c ^ (2 * n)) *
              F n (m + 1) (l + 1))) -
        L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
          L.weierstrassSigma (δ - ν) ^ 2 *
          (ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * n) * b ^ (2 * l)) * F n (m + 1) l *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * m) * b ^ (2 * m) * c ^ (2 * (n + l)) * c ^ (2 : ℤ)) *
              F (n + 1) m (l + 1))) -
        L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
          L.weierstrassSigma (δ + ν) ^ 2 *
          (ellipticCKPGaugeFactor L δ ε ν n m l * (b ^ (2 * m) * c ^ (2 * n)) * F n m (l + 1) *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * l) * c ^ (2 * l)) *
              F (n + 1) (m + 1) l))) ^ 2 -
      4 * (L.weierstrassSigma (ε - δ) ^ 2 * L.weierstrassSigma (ε + δ) ^ 2 *
            L.weierstrassSigma (δ - ν) ^ 2 * L.weierstrassSigma (δ + ν) ^ 2) *
        (L.weierstrassSigma (ε + ν) ^ 2 *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * m) * b ^ (2 * m) * c ^ (2 * (n + l)) * c ^ (2 : ℤ)) *
              F (n + 1) m (l + 1) *
              (ellipticCKPGaugeFactor L δ ε ν n m l *
                (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * l) * c ^ (2 * l)) *
                F (n + 1) (m + 1) l)) -
          L.weierstrassSigma (ν - ε) ^ 2 *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * (n + m)) * a ^ (2 : ℤ) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) *
                c ^ (2 * (n + l)) * c ^ (2 : ℤ)) *
              F (n + 1) (m + 1) (l + 1) *
              (ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * m) * c ^ (2 * l)) *
                F (n + 1) m l))) *
        (L.weierstrassSigma (ε + ν) ^ 2 *
            (ellipticCKPGaugeFactor L δ ε ν n m l * (b ^ (2 * m) * c ^ (2 * n)) * F n m (l + 1) *
              (ellipticCKPGaugeFactor L δ ε ν n m l * (a ^ (2 * n) * b ^ (2 * l)) *
                F n (m + 1) l)) -
          L.weierstrassSigma (ν - ε) ^ 2 *
            (ellipticCKPGaugeFactor L δ ε ν n m l *
              (a ^ (2 * n) * b ^ (2 * (m + l)) * b ^ (2 : ℤ) * c ^ (2 * n)) *
              F n (m + 1) (l + 1) *
              (ellipticCKPGaugeFactor L δ ε ν n m l * F n m l)))
      = (ellipticCKPGaugeFactor L δ ε ν n m l ^ 2 *
          a ^ (2 * (n + m)) * b ^ (2 * (m + l)) * c ^ (2 * (n + l)) *
          ((a ^ (2 : ℤ) * L.weierstrassSigma (ε - δ) ^ 2) *
              (b ^ (2 : ℤ) * L.weierstrassSigma (ν - ε) ^ 2) *
              (c ^ (2 : ℤ) * L.weierstrassSigma (δ - ν) ^ 2) *
              (F n m l * F (n + 1) (m + 1) (l + 1)) +
            L.weierstrassSigma (ε + δ) ^ 2 *
              (b ^ (2 : ℤ) * L.weierstrassSigma (ν - ε) ^ 2) *
              L.weierstrassSigma (δ + ν) ^ 2 *
              (F (n + 1) m l * F n (m + 1) (l + 1)) -
            L.weierstrassSigma (ε + δ) ^ 2 * L.weierstrassSigma (ε + ν) ^ 2 *
              (c ^ (2 : ℤ) * L.weierstrassSigma (δ - ν) ^ 2) *
              (F n (m + 1) l * F (n + 1) m (l + 1)) -
            (a ^ (2 : ℤ) * L.weierstrassSigma (ε - δ) ^ 2) *
              L.weierstrassSigma (ε + ν) ^ 2 * L.weierstrassSigma (δ + ν) ^ 2 *
              (F n m (l + 1) * F (n + 1) (m + 1) l))) ^ 2 -
        4 * (ellipticCKPGaugeFactor L δ ε ν n m l ^ 2 *
              a ^ (2 * (n + m)) * b ^ (2 * (m + l)) * c ^ (2 * (n + l))) ^ 2 *
          ((a ^ (2 : ℤ) * L.weierstrassSigma (ε - δ) ^ 2) * L.weierstrassSigma (ε + δ) ^ 2 *
            (c ^ (2 : ℤ) * L.weierstrassSigma (δ - ν) ^ 2) * L.weierstrassSigma (δ + ν) ^ 2) *
          (L.weierstrassSigma (ε + ν) ^ 2 * (F (n + 1) m (l + 1) * F (n + 1) (m + 1) l) -
            (b ^ (2 : ℤ) * L.weierstrassSigma (ν - ε) ^ 2) *
              (F (n + 1) (m + 1) (l + 1) * F (n + 1) m l)) *
          (L.weierstrassSigma (ε + ν) ^ 2 * (F n m (l + 1) * F n (m + 1) l) -
            (b ^ (2 : ℤ) * L.weierstrassSigma (ν - ε) ^ 2) *
              (F n (m + 1) (l + 1) * F n m l)) := by
          rw [ha_split, hb_split, hc_split]
          ring
    _ = _ := by
          norm_cast at ha2 hb2 hc2 ⊢
          rw [ha2, hb2, hc2]
          ring

/-- Gauge equivalence between `\eqref{eq:CKP-tau-f}` and `\eqref{eq:CKP}` (Section 3.2):
for $f_{n,m,l} = G_{n,m,l}\,F_{n,m,l}$, $f$ solves the elliptically parametrized lattice CKP
equation if and only if $F$ solves the parameter-free lattice CKP equation. -/
theorem isEllipticLatticeCKP_gauge_iff (L : PeriodPair) {δ ε ν : ℂ}
    (h1 : δ + ε ∉ L.lattice) (h2 : ε - δ ∉ L.lattice)
    (h3 : ε + ν ∉ L.lattice) (h4 : ν - ε ∉ L.lattice)
    (h5 : δ + ν ∉ L.lattice) (h6 : δ - ν ∉ L.lattice)
    (F : ℤ → ℤ → ℤ → ℂ) :
    IsEllipticLatticeCKP L δ ε ν
        (fun n m l ↦ ellipticCKPGaugeFactor L δ ε ν n m l * F n m l) ↔
      IsLatticeCKP F := by
  have hσ_ed_p : L.weierstrassSigma (ε + δ) ≠ 0 :=
    mt (L.weierstrassSigma_eq_zero_iff _).mp (by rwa [add_comm])
  have hσ_en_p : L.weierstrassSigma (ε + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h3
  have hσ_dn_p : L.weierstrassSigma (δ + ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h5
  have hσ_ed_m : L.weierstrassSigma (ε - δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2
  have hσ_ne_m : L.weierstrassSigma (ν - ε) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h4
  have hσ_dn_m : L.weierstrassSigma (δ - ν) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h6
  have ha : L.weierstrassSigma (-δ - ε) / L.weierstrassSigma (-δ + ε) ≠ 0 := by
    rw [show -δ - ε = -(ε + δ) by ring, show -δ + ε = ε - δ by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_ed_p) hσ_ed_m
  have hb : L.weierstrassSigma (-ε - ν) / L.weierstrassSigma (-ε + ν) ≠ 0 := by
    rw [show -ε - ν = -(ε + ν) by ring, show -ε + ν = ν - ε by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_en_p) hσ_ne_m
  have hc : L.weierstrassSigma (-ν - δ) / L.weierstrassSigma (-ν + δ) ≠ 0 := by
    rw [show -ν - δ = -(δ + ν) by ring, show -ν + δ = δ - ν by ring, L.weierstrassSigma_neg]
    exact div_ne_zero (neg_ne_zero.mpr hσ_dn_p) hσ_dn_m
  constructor <;> intro h n m l
  · have heq := ellipticLatticeCKPResidual_gauge_eq L h1 h2 h3 h4 h5 h6 F n m l
    dsimp only at heq
    rw [h n m l, eq_comm, mul_eq_zero] at heq
    refine heq.resolve_left ?_
    simp [ellipticCKPGaugeFactor_ne_zero L h1 h2 h3 h4 h5 h6 n m l, zpow_ne_zero, ha, hb, hc,
      hσ_ed_p, hσ_en_p, hσ_dn_p]
  · rw [ellipticLatticeCKPResidual_gauge_eq L h1 h2 h3 h4 h5 h6 F n m l, h n m l, mul_zero]

/-- Constant functions solve the parameter-free lattice CKP equation (`\eqref{eq:CKP}`). -/
theorem isLatticeCKP_const (c : ℂ) : IsLatticeCKP (fun _ _ _ ↦ c) := by
  intro n m l
  simp [latticeCKPResidual]

/-- Non-vacuity witness on `PeriodPair.lemniscatic`: the gauge factor itself solves
`IsEllipticLatticeCKP` for $(\delta, \varepsilon, \nu) = (1/8, 1/4, 3/8)$. -/
theorem isEllipticLatticeCKP_lemniscatic_witness :
    IsEllipticLatticeCKP PeriodPair.lemniscatic (1 / 8) (1 / 4) (3 / 8)
      (fun n m l ↦
        ellipticCKPGaugeFactor PeriodPair.lemniscatic (1 / 8) (1 / 4) (3 / 8) n m l) := by
  have hnot (q : ℚ) (hq : q.den ≠ 1) : (q : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
    have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).not.mpr
      (by simp [hq])
    simpa [PeriodPair.lemniscatic_ω₁] using h
  have h1 : (1 / 8 : ℂ) + 1 / 4 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (3 / 8) (by norm_num) using 1; norm_num
  have h2 : (1 / 4 : ℂ) - 1 / 8 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (1 / 8) (by norm_num) using 1; norm_num
  have h3 : (1 / 4 : ℂ) + 3 / 8 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (5 / 8) (by norm_num) using 1; norm_num
  have h4 : (3 / 8 : ℂ) - 1 / 4 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (1 / 8) (by norm_num) using 1; norm_num
  have h5 : (1 / 8 : ℂ) + 3 / 8 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (1 / 2) (by norm_num) using 1; norm_num
  have h6 : (1 / 8 : ℂ) - 3 / 8 ∉ PeriodPair.lemniscatic.lattice := by
    convert hnot (-1 / 4) (by norm_num) using 1; norm_num
  simpa using (isEllipticLatticeCKP_gauge_iff PeriodPair.lemniscatic h1 h2 h3 h4 h5 h6
    (fun _ _ _ ↦ 1)).mpr (isLatticeCKP_const 1)

end Papers.arxiv_2511_18300
