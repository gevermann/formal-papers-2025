module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.PtExtensions

/-!
# Rationally-Extended PDM Radial Harmonic Oscillator (Section 3.2)

Formalizes the inverse point canonical transformation construction of the rationally-extended
position-dependent mass (PDM) radial harmonic oscillator from Section 3.2 of Christiane Quesne's
*Rationally-extended radial harmonic oscillator in a position-dependent mass background*
(`arXiv:2512.16510v1`):

* Virtual-state seed wavefunctions `pdmSeedWave`, seed energies `pdmSeedEnergy`, and
  disconjugacy sector inequalities `pdmSeedEnergy_lt_groundEnergy`.
* Partner oscillator parameters `pdmPartnerL`, `pdmPartnerOmega`, additive partner shift
  `pdmPartnerGamma`, Jacobi denominator polynomials `pdmDenomPoly`, rational correction
  potentials `pdmRationalPotential`, and extended potentials `pdmExtPotential`.
* Extended energy spectra `pdmExtEigenvalue`, `X_m`-Jacobi polynomials `pdmXmJacobiPoly`,
  and exact bound-state wavefunctions `pdmExtWave` (`n ≥ 0`) and `pdmExtGroundIII`
  (`n = -m - 1` for Type III).
* Exact PCT bridge theorems (`pdmExtPotential_eq_pct`, `pdmExtEigenvalue_eq_pct`,
  `pdmExtWave_eq_pct`, `pdmExtGroundIII_eq_pct`) and main deformed eigenvalue equations
  `deformedOscillatorOp_pdmExtWave` and `deformedOscillatorOp_pdmExtGroundIII`.

## Main declarations

* `Papers.arxiv_2512_16510.pdmSeedWave`, `Papers.arxiv_2512_16510.pdmSeedEnergy`,
  `Papers.arxiv_2512_16510.pdmSeedEnergy_lt_groundEnergy`.
* `Papers.arxiv_2512_16510.pdmPartnerL`, `Papers.arxiv_2512_16510.pdmPartnerOmega`,
  `Papers.arxiv_2512_16510.pdmPartnerGamma`, `Papers.arxiv_2512_16510.pdmDenomPoly`,
  `Papers.arxiv_2512_16510.pdmRationalPotential`, `Papers.arxiv_2512_16510.pdmExtPotential`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue`, `Papers.arxiv_2512_16510.pdmXmJacobiPoly`,
  `Papers.arxiv_2512_16510.pdmExtWave`, `Papers.arxiv_2512_16510.pdmExtGroundIII`.
* `Papers.arxiv_2512_16510.pdmExtPotential_eq_pct`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue_eq_pct`,
  `Papers.arxiv_2512_16510.pdmExtEigenvalue_eq_partner`,
  `Papers.arxiv_2512_16510.pdmExtWave_eq_pct`,
  `Papers.arxiv_2512_16510.pdmExtGroundIII_eq_pct`,
  `Papers.arxiv_2512_16510.deformedOscillatorOp_pdmExtWave`,
  `Papers.arxiv_2512_16510.deformedOscillatorOp_pdmExtGroundIII`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 3.2):
  - `\label{eq:chi}`–Eq. (3.14) (`pdmSeedWave`, `pdmSeedEnergy`,
    `pdmSeedEnergy_lt_groundEnergy`).
  - `\label{eq:V_0-V_1}`–`\label{eq:wf-ext-2}` (`pdmPartnerL`, `pdmPartnerOmega`,
    `pdmPartnerGamma`, `pdmDenomPoly`, `pdmRationalPotential`, `pdmExtPotential`,
    `pdmExtEigenvalue`, `pdmXmJacobiPoly`, `pdmExtWave`, `pdmExtGroundIII`,
    `pdmExtPotential_eq_pct`, `pdmExtEigenvalue_eq_pct`, `pdmExtEigenvalue_eq_partner`,
    `pdmExtWave_eq_pct`, `pdmExtGroundIII_eq_pct`, `deformedOscillatorOp_pdmExtWave`,
    `deformedOscillatorOp_pdmExtGroundIII`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-- Virtual-state seed wavefunction `χ_m^{type}(r; L, ω)` for the PDM radial harmonic oscillator. -/
def pdmSeedWave (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) : ℝ :=
  let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  match tp with
  | .typeI =>
      r ^ (L + 1) * deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 - ptDelta α ω / (2 * α))) *
        (Polynomial.jacobiPoly ℝ (L + 1 / 2) (-ptDelta α ω / (2 * α)) m).eval t
  | .typeII =>
      r ^ (-L) * deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 + ptDelta α ω / (2 * α))) *
        (Polynomial.jacobiPoly ℝ (-L - 1 / 2) (ptDelta α ω / (2 * α)) m).eval t
  | .typeIII =>
      r ^ (-L) * deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 - ptDelta α ω / (2 * α))) *
        (Polynomial.jacobiPoly ℝ (-L - 1 / 2) (-ptDelta α ω / (2 * α)) m).eval t

/-- Definitional formula for `pdmSeedWave`. -/
theorem pdmSeedWave_def (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) :
    pdmSeedWave tp m α L ω r =
      let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
      match tp with
      | .typeI =>
          r ^ (L + 1) * deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 - ptDelta α ω / (2 * α))) *
            (Polynomial.jacobiPoly ℝ (L + 1 / 2) (-ptDelta α ω / (2 * α)) m).eval t
      | .typeII =>
          r ^ (-L) * deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 + ptDelta α ω / (2 * α))) *
            (Polynomial.jacobiPoly ℝ (-L - 1 / 2) (ptDelta α ω / (2 * α)) m).eval t
      | .typeIII =>
          r ^ (-L) * deformingFn α r ^ (-(1 / 2 : ℝ) * (-L + 3 / 2 - ptDelta α ω / (2 * α))) *
            (Polynomial.jacobiPoly ℝ (-L - 1 / 2) (-ptDelta α ω / (2 * α)) m).eval t := rfl

/-- Virtual-state seed energy `ℰ_m^{type}(L, ω)` for the PDM radial harmonic oscillator
(Eq. (3.14)). -/
def pdmSeedEnergy (tp : ExtensionType) (m : ℕ) (α L ω : ℝ) : ℝ :=
  match tp with
  | .typeI =>
      α * (2 * L + 5 / 2) - (L + 3 / 2) * ptDelta α ω +
        4 * (α * (L + 3 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2
  | .typeII =>
      α * (-2 * L + 1 / 2) - (L - 1 / 2) * ptDelta α ω +
        4 * (α * (-L + 1 / 2) + ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2
  | .typeIII =>
      α * (-2 * L + 1 / 2) + (L - 1 / 2) * ptDelta α ω +
        4 * (α * (-L + 1 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2

/-- Definitional formula for `pdmSeedEnergy`. -/
theorem pdmSeedEnergy_def (tp : ExtensionType) (m : ℕ) (α L ω : ℝ) :
    pdmSeedEnergy tp m α L ω =
      match tp with
      | .typeI =>
          α * (2 * L + 5 / 2) - (L + 3 / 2) * ptDelta α ω +
            4 * (α * (L + 3 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2
      | .typeII =>
          α * (-2 * L + 1 / 2) - (L - 1 / 2) * ptDelta α ω +
            4 * (α * (-L + 1 / 2) + ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2
      | .typeIII =>
          α * (-2 * L + 1 / 2) + (L - 1 / 2) * ptDelta α ω +
            4 * (α * (-L + 1 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2 := rfl

/-- **Disconjugacy sector inequalities** (line 630): under the seed parameter conditions
(`m < Δ/(2α)` for Type I; `m < L + 1/2` for Types II and III), every seed energy lies strictly
below the ground-state energy `E_0^{(α)}(L, ω)`. -/
theorem pdmSeedEnergy_lt_groundEnergy (tp : ExtensionType) (m : ℕ) {α L ω : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L)
    (hm : match tp with
      | .typeI => (m : ℝ) < ptDelta α ω / (2 * α)
      | .typeII | .typeIII => (m : ℝ) < L + 1 / 2) :
    pdmSeedEnergy tp m α L ω < pdmEigenvalue α L ω 0 := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases tp with
  | typeI =>
    simp only [pdmSeedEnergy_def, pdmEigenvalue_def]
    have h1 : 2 * α * (m : ℝ) < ptDelta α ω := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * α)).mp hm; linarith
    have hdiff : α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
          4 * (α * (L + 3 / 2) + 1 / 2 * ptDelta α ω) * (0 : ℕ) + 4 * α * ((0 : ℕ) : ℝ) ^ 2 -
          (α * (2 * L + 5 / 2) - (L + 3 / 2) * ptDelta α ω +
            4 * (α * (L + 3 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2) =
        (2 * L + 3 + 2 * (m : ℝ)) * (ptDelta α ω - 2 * α * (m : ℝ)) := by
      push_cast; ring
    have hpos : 0 < (2 * L + 3 + 2 * (m : ℝ)) * (ptDelta α ω - 2 * α * (m : ℝ)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  | typeII =>
    simp only [pdmSeedEnergy_def, pdmEigenvalue_def]
    have hdiff : α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
          4 * (α * (L + 3 / 2) + 1 / 2 * ptDelta α ω) * (0 : ℕ) + 4 * α * ((0 : ℕ) : ℝ) ^ 2 -
          (α * (-2 * L + 1 / 2) - (L - 1 / 2) * ptDelta α ω +
            4 * (α * (-L + 1 / 2) + ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2) =
        (2 * L + 1 - 2 * (m : ℝ)) * (2 * α * ((m : ℝ) + 1) + ptDelta α ω) := by
      push_cast; ring
    have hpos : 0 < (2 * L + 1 - 2 * (m : ℝ)) * (2 * α * ((m : ℝ) + 1) + ptDelta α ω) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  | typeIII =>
    simp only [pdmSeedEnergy_def, pdmEigenvalue_def]
    have hdiff : α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
          4 * (α * (L + 3 / 2) + 1 / 2 * ptDelta α ω) * (0 : ℕ) + 4 * α * ((0 : ℕ) : ℝ) ^ 2 -
          (α * (-2 * L + 1 / 2) + (L - 1 / 2) * ptDelta α ω +
            4 * (α * (-L + 1 / 2) - ptDelta α ω / 2) * (m : ℝ) + 4 * α * (m : ℝ) ^ 2) =
        2 * ((m : ℝ) + 1) * (α * (2 * L + 1 - 2 * (m : ℝ)) + ptDelta α ω) := by
      push_cast; ring
    have hpos : 0 < 2 * ((m : ℝ) + 1) * (α * (2 * L + 1 - 2 * (m : ℝ)) + ptDelta α ω) :=
      mul_pos (by linarith) (by nlinarith)
    linarith

/-- Partner angular momentum parameter `L'` for target `(L, ω)`. -/
def pdmPartnerL (tp : ExtensionType) (L : ℝ) : ℝ :=
  match tp with
  | .typeI => L - 1
  | .typeII | .typeIII => L + 1

/-- Definitional formula for `pdmPartnerL`. -/
theorem pdmPartnerL_def (tp : ExtensionType) (L : ℝ) :
    pdmPartnerL tp L =
      match tp with
      | .typeI => L - 1
      | .typeII | .typeIII => L + 1 := rfl

/-- Partner oscillator frequency `ω'` for target `(L, ω)`. -/
def pdmPartnerOmega (tp : ExtensionType) (α ω : ℝ) : ℝ :=
  match tp with
  | .typeI | .typeIII => Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω)
  | .typeII => Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω)

/-- Definitional formula for `pdmPartnerOmega`. -/
theorem pdmPartnerOmega_def (tp : ExtensionType) (α ω : ℝ) :
    pdmPartnerOmega tp α ω =
      match tp with
      | .typeI | .typeIII => Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω)
      | .typeII => Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) := rfl

/-- Additive partner energy shift `γ`. -/
def pdmPartnerGamma (tp : ExtensionType) (α L ω : ℝ) : ℝ :=
  match tp with
  | .typeI => α * (2 * L - 1) - ptDelta α ω
  | .typeII => -α * (2 * L + 3) + ptDelta α ω
  | .typeIII => -α * (2 * L + 3) - ptDelta α ω

/-- Definitional formula for `pdmPartnerGamma`. -/
theorem pdmPartnerGamma_def (tp : ExtensionType) (α L ω : ℝ) :
    pdmPartnerGamma tp α L ω =
      match tp with
      | .typeI => α * (2 * L - 1) - ptDelta α ω
      | .typeII => -α * (2 * L + 3) + ptDelta α ω
      | .typeIII => -α * (2 * L + 3) - ptDelta α ω := rfl

/-- Jacobi denominator polynomial `p_m^{(L, Δ)}(t)` of the rationally-extended PDM potential. -/
def pdmDenomPoly (tp : ExtensionType) (m : ℕ) (α L ω : ℝ) : ℝ[X] :=
  ptDenomPoly tp m (ptParamA L) (ptParamB α ω)

/-- Definitional formula for `pdmDenomPoly`. -/
theorem pdmDenomPoly_def (tp : ExtensionType) (m : ℕ) (α L ω : ℝ) :
    pdmDenomPoly tp m α L ω = ptDenomPoly tp m (ptParamA L) (ptParamB α ω) := rfl

/-- Rational correction potential `V_{rat}^{(m)}(r; L, ω)` for the PDM radial harmonic
oscillator. -/
def pdmRationalPotential (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) : ℝ :=
  let p := pdmDenomPoly tp m α L ω
  let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  8 * α * (t * (p.derivative.eval t / p.eval t) -
    (1 - t ^ 2) * (p.derivative.derivative.eval t / p.eval t -
      (p.derivative.eval t / p.eval t) ^ 2))

/-- Definitional formula for `pdmRationalPotential`. -/
theorem pdmRationalPotential_def (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) :
    pdmRationalPotential tp m α L ω r =
      let p := pdmDenomPoly tp m α L ω
      let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
      8 * α * (t * (p.derivative.eval t / p.eval t) -
        (1 - t ^ 2) * (p.derivative.derivative.eval t / p.eval t -
          (p.derivative.eval t / p.eval t) ^ 2)) := rfl

/-- Rationally-extended PDM radial harmonic oscillator potential
`V_{ext}^{(m)}(r; L, ω) = V(r; L, ω) + V_{rat}^{(m)}(r; L, ω)`. -/
def pdmExtPotential (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) : ℝ :=
  radialOscPotential L ω r + pdmRationalPotential tp m α L ω r

/-- Definitional formula for `pdmExtPotential`. -/
theorem pdmExtPotential_def (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) :
    pdmExtPotential tp m α L ω r =
      radialOscPotential L ω r + pdmRationalPotential tp m α L ω r := rfl

/-- Exact energy spectrum `E_n^{(ext)}(L, ω)` of the rationally-extended PDM radial harmonic
oscillator (Eqs. (3.18)–(3.19)). -/
def pdmExtEigenvalue (tp : ExtensionType) (α L ω : ℝ) (n : ℤ) : ℝ :=
  match tp with
  | .typeI | .typeII =>
      α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
        4 * (α * (L + 3 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2
  | .typeIII =>
      α * (6 * L + 25 / 2) + (L + 7 / 2) * ptDelta α ω +
        4 * (α * (L + 7 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2

/-- Definitional formula for `pdmExtEigenvalue`. -/
theorem pdmExtEigenvalue_def (tp : ExtensionType) (α L ω : ℝ) (n : ℤ) :
    pdmExtEigenvalue tp α L ω n =
      match tp with
      | .typeI | .typeII =>
          α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
            4 * (α * (L + 3 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2
      | .typeIII =>
          α * (6 * L + 25 / 2) + (L + 7 / 2) * ptDelta α ω +
            4 * (α * (L + 7 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2 := rfl

/-- `X_m`-Jacobi polynomial `Q_n^{(m)}(t; L, ω) = Q_n^{(m)}(t; ptParamA L, ptParamB α ω)`
for the rationally-extended PDM radial harmonic oscillator (`\label{eq:wf-ext-1a}`–
`\label{eq:wf-ext-2}`). -/
def pdmXmJacobiPoly (tp : ExtensionType) (m n : ℕ) (α L ω : ℝ) : ℝ[X] :=
  xmJacobiPoly tp m n (ptParamA L) (ptParamB α ω)

/-- Definitional formula for `pdmXmJacobiPoly`. -/
theorem pdmXmJacobiPoly_def (tp : ExtensionType) (m n : ℕ) (α L ω : ℝ) :
    pdmXmJacobiPoly tp m n α L ω = xmJacobiPoly tp m n (ptParamA L) (ptParamB α ω) := rfl

/-- Unnormalized bound-state wavefunction (`n ≥ 0`) of the rationally-extended PDM radial
harmonic oscillator:
`ψ_n^{(ext)}(r; L, ω) = (ψ_0^{(α)}(r; L, ω) / p_m^{(L, Δ)}(t)) Q_n^{(m)}(t; L, ω)`. -/
def pdmExtWave (tp : ExtensionType) (m n : ℕ) (α L ω r : ℝ) : ℝ :=
  let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  (pdmWavefunction α L ω 0 r / (pdmDenomPoly tp m α L ω).eval t) *
    (pdmXmJacobiPoly tp m n α L ω).eval t

/-- Definitional formula for `pdmExtWave`. -/
theorem pdmExtWave_def (tp : ExtensionType) (m n : ℕ) (α L ω r : ℝ) :
    pdmExtWave tp m n α L ω r =
      let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
      (pdmWavefunction α L ω 0 r / (pdmDenomPoly tp m α L ω).eval t) *
        (pdmXmJacobiPoly tp m n α L ω).eval t := rfl

/-- Extra below-spectrum bound-state wavefunction (`n = -m - 1`, `Q_{-m-1}^{(m)} = 1`) for Type III
extended PDM radial harmonic oscillators. -/
def pdmExtGroundIII (m : ℕ) (α L ω r : ℝ) : ℝ :=
  pdmWavefunction α L ω 0 r /
    (pdmDenomPoly .typeIII m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))

/-- Definitional formula for `pdmExtGroundIII`. -/
theorem pdmExtGroundIII_def (m : ℕ) (α L ω r : ℝ) :
    pdmExtGroundIII m α L ω r =
      pdmWavefunction α L ω 0 r /
        (pdmDenomPoly .typeIII m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := rfl

/-- Potential PCT bridge `V_{ext}^{(m)}(r; L, ω) + γ = α U_{ext}^{(m)}(u; A, B) + c'`. Under the
Type II regularity condition `α < |ω| / (2 √2)`, `ω'^2 = ω^2 + 4 α^2 - 4 α Δ > 0`. -/
theorem pdmExtPotential_eq_pct (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    pdmExtPotential tp m α L ω r + pdmPartnerGamma tp α L ω =
      α * ptExtPotential tp m (ptParamA L) (ptParamB α ω) (pctCoord α r) +
        ptEnergyShift α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hDsq := ptDelta_sq α ω
  have hbase := radialOscPotential_eq_poschlTellerI hα hr L ω
  have hrat : pdmRationalPotential tp m α L ω r =
      α * ptRationalPotential tp m (ptParamA L) (ptParamB α ω) (pctCoord α r) := by
    rw [pdmRationalPotential_def, ptRationalPotential_def, pdmDenomPoly_def,
      cos_two_mul_pctCoord hα r]
    dsimp only; ring
  have hshift : ptEnergyShift α L ω + pdmPartnerGamma tp α L ω =
      ptEnergyShift α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) := by
    cases tp with
    | typeI =>
      have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
          ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
      rw [ptEnergyShift_def, pdmPartnerGamma_def, pdmPartnerL_def, pdmPartnerOmega_def,
        ptEnergyShift_def, hsq]
      field_simp [hα.ne']; ring
    | typeII =>
      have hαlt : α < |ω| / (2 * Real.sqrt 2) := hreg rfl
      have h1 : α * (2 * Real.sqrt 2) < |ω| := (lt_div_iff₀ (by positivity)).mp hαlt
      have h2 : 8 * α ^ 2 < ω ^ 2 := by
        have hsq1 : (α * (2 * Real.sqrt 2)) ^ 2 < |ω| ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact h1)
        have h2sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
          calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
            _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 8 := by norm_num
        rw [mul_pow, h2sq, sq_abs] at hsq1
        linarith
      have hnonneg : 0 ≤ ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := by
        have hsq_lt : (4 * α * ptDelta α ω) ^ 2 < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by
          calc (4 * α * ptDelta α ω) ^ 2 = 16 * α ^ 2 * ptDelta α ω ^ 2 := by ring
            _ = 16 * α ^ 2 * (ω ^ 2 + α ^ 2) := by rw [hDsq]
            _ = (ω ^ 2 + 4 * α ^ 2) ^ 2 - ω ^ 2 * (ω ^ 2 - 8 * α ^ 2) := by ring
            _ < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by nlinarith
        have hlt : 4 * α * ptDelta α ω < ω ^ 2 + 4 * α ^ 2 := by nlinarith
        linarith
      have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) ^ 2 =
          ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := Real.sq_sqrt hnonneg
      rw [ptEnergyShift_def, pdmPartnerGamma_def, pdmPartnerL_def, pdmPartnerOmega_def,
        ptEnergyShift_def, hsq]
      field_simp [hα.ne']; ring
    | typeIII =>
      have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
          ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
      rw [ptEnergyShift_def, pdmPartnerGamma_def, pdmPartnerL_def, pdmPartnerOmega_def,
        ptEnergyShift_def, hsq]
      field_simp [hα.ne']; ring
  rw [pdmExtPotential_def, ptExtPotential_def, hbase, hrat]
  linarith

/-- Algebraic spectrum bridge `E_n^{(ext)}(L, ω) = α ε_n^{(ext)}(A, B) + c`
(Eqs. (3.18)–(3.19)). -/
theorem pdmExtEigenvalue_eq_pct (tp : ExtensionType) {α : ℝ} (hα : α ≠ 0) (L ω : ℝ) (n : ℤ) :
    pdmExtEigenvalue tp α L ω n =
      α * ptExtEigenvalue tp (ptParamA L) (ptParamB α ω) n + ptEnergyShift α L ω := by
  have hDsq := ptDelta_sq α ω
  cases tp with
  | typeI | typeII =>
    rw [pdmExtEigenvalue_def, ptExtEigenvalue_def, ptParamA_def, ptParamB_def, ptEnergyShift_def]
    calc α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
            4 * (α * (L + 3 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2
        = α * (L + 1 + 1 / 2 * (1 + ptDelta α ω / α) + 2 * (n : ℝ)) ^ 2 -
            α * L * (L + 1) - (ptDelta α ω ^ 2 - α ^ 2) / (4 * α) := by field_simp [hα]; ring
      _ = _ := by rw [hDsq]; ring
  | typeIII =>
    rw [pdmExtEigenvalue_def, ptExtEigenvalue_def, ptParamA_def, ptParamB_def, ptEnergyShift_def]
    calc α * (6 * L + 25 / 2) + (L + 7 / 2) * ptDelta α ω +
            4 * (α * (L + 7 / 2) + ptDelta α ω / 2) * (n : ℝ) + 4 * α * (n : ℝ) ^ 2
        = α * (L + 1 + 1 / 2 * (1 + ptDelta α ω / α) + 2 * (n : ℝ) + 2) ^ 2 -
            α * L * (L + 1) - (ptDelta α ω ^ 2 - α ^ 2) / (4 * α) := by field_simp [hα]; ring
      _ = _ := by rw [hDsq]; ring

/-- Isospectral partner relation `E_n^{(ext)}(L, ω) = E_n^{(α)}(L', ω') - γ` for Types I and II
(Eq. (3.18)). -/
theorem pdmExtEigenvalue_eq_partner {tp : ExtensionType} (htp : tp = .typeI ∨ tp = .typeII)
    {α ω : ℝ} (hα : 0 < α) (L : ℝ) (n : ℕ)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    pdmExtEigenvalue tp α L ω n =
      pdmEigenvalue α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) n -
        pdmPartnerGamma tp α L ω := by
  have h1 := pdmExtEigenvalue_eq_pct tp hα.ne' L ω n
  have h2 := pdmEigenvalue_eq_pct hα.ne' (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) n
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hDsq := ptDelta_sq α ω
  have hAB_eq : ptParamA (pdmPartnerL tp L) + ptParamB α (pdmPartnerOmega tp α ω) =
      ptParamA L + ptParamB α ω := by
    rcases htp with rfl | rfl
    · have hD' : ptDelta α (pdmPartnerOmega .typeI α ω) = ptDelta α ω + 2 * α := by
        rw [ptDelta_def, pdmPartnerOmega_def]
        have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
            ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
        have hsum : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 + α ^ 2 =
            (ptDelta α ω + 2 * α) ^ 2 := by rw [hsq]; linear_combination -hDsq
        rw [hsum, Real.sqrt_sq (by positivity)]
      rw [ptParamA_def, ptParamB_def, ptParamA_def, ptParamB_def, pdmPartnerL_def, hD']
      field_simp [hα.ne']; ring
    · have hαlt : α < |ω| / (2 * Real.sqrt 2) := hreg rfl
      have h1' : α * (2 * Real.sqrt 2) < |ω| := (lt_div_iff₀ (by positivity)).mp hαlt
      have h2' : 8 * α ^ 2 < ω ^ 2 := by
        have hsq1 : (α * (2 * Real.sqrt 2)) ^ 2 < |ω| ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact h1')
        have h2sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
          calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
            _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 8 := by norm_num
        rw [mul_pow, h2sq, sq_abs] at hsq1
        linarith
      have hnonneg : 0 ≤ ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := by
        have hsq_lt : (4 * α * ptDelta α ω) ^ 2 < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by
          calc (4 * α * ptDelta α ω) ^ 2 = 16 * α ^ 2 * ptDelta α ω ^ 2 := by ring
            _ = 16 * α ^ 2 * (ω ^ 2 + α ^ 2) := by rw [hDsq]
            _ = (ω ^ 2 + 4 * α ^ 2) ^ 2 - ω ^ 2 * (ω ^ 2 - 8 * α ^ 2) := by ring
            _ < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by nlinarith
        have hlt : 4 * α * ptDelta α ω < ω ^ 2 + 4 * α ^ 2 := by nlinarith
        linarith
      have hD_gt : 2 * α < ptDelta α ω := by
        have hsq_gt : (2 * α) ^ 2 < ptDelta α ω ^ 2 := by rw [hDsq]; nlinarith
        nlinarith
      have hD' : ptDelta α (pdmPartnerOmega .typeII α ω) = ptDelta α ω - 2 * α := by
        rw [ptDelta_def, pdmPartnerOmega_def]
        have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) ^ 2 =
            ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := Real.sq_sqrt hnonneg
        have hsum : Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) ^ 2 + α ^ 2 =
            (ptDelta α ω - 2 * α) ^ 2 := by rw [hsq]; linear_combination -hDsq
        rw [hsum, Real.sqrt_sq (by linarith)]
      rw [ptParamA_def, ptParamB_def, ptParamA_def, ptParamB_def, pdmPartnerL_def, hD']
      field_simp [hα.ne']; ring
  have heig_eq : ptExtEigenvalue tp (ptParamA L) (ptParamB α ω) n =
      ptEigenvalue (ptParamA (pdmPartnerL tp L)) (ptParamB α (pdmPartnerOmega tp α ω)) n := by
    rcases htp with rfl | rfl <;>
      simp only [ptExtEigenvalue_def, ptEigenvalue_def, hAB_eq] <;> norm_cast
  have hshift : ptEnergyShift α L ω + pdmPartnerGamma tp α L ω =
      ptEnergyShift α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) := by
    have hpot := pdmExtPotential_eq_pct tp 0 hα one_pos L hreg
    rw [pdmExtPotential_def, ptExtPotential_def, radialOscPotential_eq_poschlTellerI hα one_pos L ω]
      at hpot
    have hrat : pdmRationalPotential tp 0 α L ω 1 =
        α * ptRationalPotential tp 0 (ptParamA L) (ptParamB α ω) (pctCoord α 1) := by
      rw [pdmRationalPotential_def, ptRationalPotential_def, pdmDenomPoly_def,
        cos_two_mul_pctCoord hα 1]
      dsimp only; ring
    linarith
  rw [h1, h2, heig_eq]
  linarith

/-- PCT wavefunction bridge for extended bound states (`n ≥ 0`). -/
theorem pdmExtWave_eq_pct (tp : ExtensionType) (m n : ℕ) {α r L : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 3 / 2) (ω : ℝ) :
    pdmExtWave tp m n α L ω r =
      (α ^ (1 / 4 : ℝ) * ptNormConst (ptParamA L) (ptParamB α ω) 0) *
        (Real.sqrt (deformingFn α r))⁻¹ *
        ptExtWave tp m n (ptParamA L) (ptParamB α ω) (pctCoord α r) := by
  rw [pdmExtWave_def, pdmWavefunction_eq_pct hα hr hL ω 0, ptWavefunction_def,
    Polynomial.jacobiWave_def, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
    ptExtWave_def, pdmDenomPoly_def, pdmXmJacobiPoly_def, cos_two_mul_pctCoord hα r]
  dsimp only; ring

/-- PCT wavefunction bridge for the Type III extra state (`n = -m - 1`). -/
theorem pdmExtGroundIII_eq_pct (m : ℕ) {α r L : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 3 / 2) (ω : ℝ) :
    pdmExtGroundIII m α L ω r =
      (α ^ (1 / 4 : ℝ) * ptNormConst (ptParamA L) (ptParamB α ω) 0) *
        (Real.sqrt (deformingFn α r))⁻¹ *
        ptExtGroundIII m (ptParamA L) (ptParamB α ω) (pctCoord α r) := by
  rw [pdmExtGroundIII_def, pdmWavefunction_eq_pct hα hr hL ω 0, ptWavefunction_def,
    Polynomial.jacobiWave_def, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
    ptExtGroundIII_def, pdmDenomPoly_def, cos_two_mul_pctCoord hα r]
  ring

private lemma sin_pos_Ioo_pdm {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin u :=
  Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])

private lemma cos_pos_Ioo_pdm {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos u :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩

private lemma contDiffAt_poly_eval_pdm (p : ℝ[X]) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ p.eval t) x := by
  have heq : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

private lemma contDiffAt_ptExtWave (tp : ExtensionType) (m n : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly tp m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ContDiffAt ℝ 2 (ptExtWave tp m n A B) u := by
  have hs := sin_pos_Ioo_pdm hu
  have hc := cos_pos_Ioo_pdm hu
  have hcos2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hnum : ContDiffAt ℝ 2 (fun t ↦ Polynomial.jacobiGround A B t) u := by
    have hgr : Polynomial.jacobiGround A B = fun t ↦ Real.sin t ^ A * Real.cos t ^ B :=
      funext (Polynomial.jacobiGround_def A B)
    rw [hgr]
    exact (Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne').mul
      (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne')
  have hden : ContDiffAt ℝ 2 (fun t ↦ (ptDenomPoly tp m A B).eval (Real.cos (2 * t))) u :=
    (contDiffAt_poly_eval_pdm _ _).comp u (hcos2.contDiffAt.of_le le_top)
  have hxm : ContDiffAt ℝ 2 (fun t ↦ (xmJacobiPoly tp m n A B).eval (Real.cos (2 * t))) u :=
    (contDiffAt_poly_eval_pdm _ _).comp u (hcos2.contDiffAt.of_le le_top)
  have hfn : ptExtWave tp m n A B = fun t ↦
      Polynomial.jacobiGround A B t / (ptDenomPoly tp m A B).eval (Real.cos (2 * t)) *
        (xmJacobiPoly tp m n A B).eval (Real.cos (2 * t)) :=
    funext (ptExtWave_def tp m n A B)
  rw [hfn]
  exact (hnum.div hden hg).mul hxm

private lemma contDiffAt_ptExtGroundIII (m : ℕ) (A B : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2))
    (hg : (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * u)) ≠ 0) :
    ContDiffAt ℝ 2 (ptExtGroundIII m A B) u := by
  have hs := sin_pos_Ioo_pdm hu
  have hc := cos_pos_Ioo_pdm hu
  have hcos2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (2 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hnum : ContDiffAt ℝ 2 (fun t ↦ Polynomial.jacobiGround A B t) u := by
    have hgr : Polynomial.jacobiGround A B = fun t ↦ Real.sin t ^ A * Real.cos t ^ B :=
      funext (Polynomial.jacobiGround_def A B)
    rw [hgr]
    exact (Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne').mul
      (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne')
  have hden : ContDiffAt ℝ 2 (fun t ↦ (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * t))) u :=
    (contDiffAt_poly_eval_pdm _ _).comp u (hcos2.contDiffAt.of_le le_top)
  have hfn : ptExtGroundIII m A B = fun t ↦
      Polynomial.jacobiGround A B t / (ptDenomPoly .typeIII m A B).eval (Real.cos (2 * t)) :=
    funext (ptExtGroundIII_def m A B)
  rw [hfn]
  exact hnum.div hden hg

/-- **Main Eigenvalue Theorem for Rationally-Extended PDM Oscillators** (`n ≥ 0`,
Eqs. (3.18)–`\label{eq:wf-ext-1a}`): on `(0, ∞)` away from denominator zeros,
`[π_r^2 + V_{ext}^{(m)}(r; L, ω)] ψ_n^{(ext)}(r; L, ω) = E_n^{(ext)}(L, ω) ψ_n^{(ext)}(r; L, ω)`.
-/
theorem deformedOscillatorOp_pdmExtWave (tp : ExtensionType) (m n : ℕ) {α r L : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 3 / 2) (ω : ℝ)
    (hp : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0) :
    deformedKineticOp α (pdmExtWave tp m n α L ω) r +
        pdmExtPotential tp m α L ω r * pdmExtWave tp m n α L ω r =
      pdmExtEigenvalue tp α L ω n * pdmExtWave tp m n α L ω r := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hu := pctCoord_mem_Ioo hα hr
  have hg : (ptDenomPoly tp m (ptParamA L) (ptParamB α ω)).eval
      (Real.cos (2 * pctCoord α r)) ≠ 0 := by
    rwa [← pdmDenomPoly_def, cos_two_mul_pctCoord hα r]
  have hnorm_pos : 0 < ptNormConst (ptParamA L) (ptParamB α ω) 0 := by
    rw [ptNormConst_def, ptParamA_def, ptParamB_def]
    have hb : 0 < ptDelta α ω / α := div_pos hD hα
    have ha1 : 0 < L + 1 + 1 / 2 := by linarith
    have hb1 : 0 < 1 / 2 * (1 + ptDelta α ω / α) + 1 / 2 := by positivity
    have hab : 0 < L + 1 + 1 / 2 * (1 + ptDelta α ω / α) := by linarith
    simp only [Nat.factorial_zero, Nat.cast_zero, add_zero, Nat.cast_one, mul_one]
    exact Real.sqrt_pos.mpr (div_pos
      (mul_pos (by linarith) (Real.Gamma_pos_of_pos hab))
      (mul_pos (Real.Gamma_pos_of_pos ha1) (Real.Gamma_pos_of_pos hb1)))
  let κ := (α ^ (1 / 4 : ℝ) * ptNormConst (ptParamA L) (ptParamB α ω) 0)⁻¹
  have hκ : κ ≠ 0 := inv_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hα _).ne' hnorm_pos.ne')
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hu_cd : ContDiffAt ℝ 2 (pctCoord α) r :=
    Real.contDiff_arctan.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id)
  have huderiv : ∀ᶠ s in 𝓝 r, deriv (pctCoord α) s = Real.sqrt α / deformingFn α s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt (pctCoord α)
        (1 / (1 + (Real.sqrt α * s) ^ 2) * (Real.sqrt α * 1)) s :=
      (Real.hasDerivAt_arctan (Real.sqrt α * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt α))
    rw [hd.deriv, deformingFn_def, mul_pow, Real.sq_sqrt hα.le]; ring
  have hwave : ∀ᶠ s in 𝓝 r, pdmExtWave tp m n α L ω s =
      κ⁻¹ * (Real.sqrt (deformingFn α s))⁻¹ *
        ptExtWave tp m n (ptParamA L) (ptParamB α ω) (pctCoord α s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [pdmExtWave_eq_pct tp m n hα hs hL ω, inv_inv]
  have hpot : pdmExtPotential tp m α L ω r =
      Real.sqrt α ^ 2 * ptExtPotential tp m (ptParamA L) (ptParamB α ω) (pctCoord α r) +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le, pdmExtPotential_def, ptExtPotential_def,
      radialOscPotential_eq_poschlTellerI hα hr L ω, pdmRationalPotential_def,
      ptRationalPotential_def, pdmDenomPoly_def, cos_two_mul_pctCoord hα r]
    dsimp only; ring
  have heig : pdmExtEigenvalue tp α L ω n =
      Real.sqrt α ^ 2 * ptExtEigenvalue tp (ptParamA L) (ptParamB α ω) n +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le, pdmExtEigenvalue_eq_pct tp hα.ne' L ω n]
  rw [deformedKineticOp_def, pct_deformedOscillator_iff_schrodingerOp hf_cd hu_cd
      (contDiffAt_ptExtWave tp m n _ _ hu hg) (deformingFn_pos hα r)
      (Real.sqrt_pos.mpr hα).ne' hκ huderiv hwave hpot heig]
  exact schrodingerOp_ptExtWave tp m n _ _ hu hg

/-- **Extra Below-Spectrum Eigenvalue Theorem for Type III PDM Extensions** (`n = -m - 1`,
Eq. (3.19) & `\label{eq:wf-ext-2}`). -/
theorem deformedOscillatorOp_pdmExtGroundIII (m : ℕ) {α r L : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 3 / 2) (ω : ℝ)
    (hp : (pdmDenomPoly .typeIII m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0) :
    deformedKineticOp α (pdmExtGroundIII m α L ω) r +
        pdmExtPotential .typeIII m α L ω r * pdmExtGroundIII m α L ω r =
      pdmExtEigenvalue .typeIII α L ω (-(m : ℤ) - 1) * pdmExtGroundIII m α L ω r := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hu := pctCoord_mem_Ioo hα hr
  have hg : (ptDenomPoly .typeIII m (ptParamA L) (ptParamB α ω)).eval
      (Real.cos (2 * pctCoord α r)) ≠ 0 := by
    rwa [← pdmDenomPoly_def, cos_two_mul_pctCoord hα r]
  have hnorm_pos : 0 < ptNormConst (ptParamA L) (ptParamB α ω) 0 := by
    rw [ptNormConst_def, ptParamA_def, ptParamB_def]
    have hb : 0 < ptDelta α ω / α := div_pos hD hα
    have ha1 : 0 < L + 1 + 1 / 2 := by linarith
    have hb1 : 0 < 1 / 2 * (1 + ptDelta α ω / α) + 1 / 2 := by positivity
    have hab : 0 < L + 1 + 1 / 2 * (1 + ptDelta α ω / α) := by linarith
    simp only [Nat.factorial_zero, Nat.cast_zero, add_zero, Nat.cast_one, mul_one]
    exact Real.sqrt_pos.mpr (div_pos
      (mul_pos (by linarith) (Real.Gamma_pos_of_pos hab))
      (mul_pos (Real.Gamma_pos_of_pos ha1) (Real.Gamma_pos_of_pos hb1)))
  let κ := (α ^ (1 / 4 : ℝ) * ptNormConst (ptParamA L) (ptParamB α ω) 0)⁻¹
  have hκ : κ ≠ 0 := inv_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hα _).ne' hnorm_pos.ne')
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hu_cd : ContDiffAt ℝ 2 (pctCoord α) r :=
    Real.contDiff_arctan.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id)
  have huderiv : ∀ᶠ s in 𝓝 r, deriv (pctCoord α) s = Real.sqrt α / deformingFn α s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt (pctCoord α)
        (1 / (1 + (Real.sqrt α * s) ^ 2) * (Real.sqrt α * 1)) s :=
      (Real.hasDerivAt_arctan (Real.sqrt α * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt α))
    rw [hd.deriv, deformingFn_def, mul_pow, Real.sq_sqrt hα.le]; ring
  have hwave : ∀ᶠ s in 𝓝 r, pdmExtGroundIII m α L ω s =
      κ⁻¹ * (Real.sqrt (deformingFn α s))⁻¹ *
        ptExtGroundIII m (ptParamA L) (ptParamB α ω) (pctCoord α s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [pdmExtGroundIII_eq_pct m hα hs hL ω, inv_inv]
  have hpot : pdmExtPotential .typeIII m α L ω r =
      Real.sqrt α ^ 2 * ptExtPotential .typeIII m (ptParamA L) (ptParamB α ω) (pctCoord α r) +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le, pdmExtPotential_def, ptExtPotential_def,
      radialOscPotential_eq_poschlTellerI hα hr L ω, pdmRationalPotential_def,
      ptRationalPotential_def, pdmDenomPoly_def, cos_two_mul_pctCoord hα r]
    dsimp only; ring
  have heig : pdmExtEigenvalue .typeIII α L ω (-(m : ℤ) - 1) =
      Real.sqrt α ^ 2 * ptExtEigenvalue .typeIII (ptParamA L) (ptParamB α ω) (-(m : ℤ) - 1) +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le, pdmExtEigenvalue_eq_pct .typeIII hα.ne' L ω (-(m : ℤ) - 1)]
  rw [deformedKineticOp_def, pct_deformedOscillator_iff_schrodingerOp hf_cd hu_cd
      (contDiffAt_ptExtGroundIII m _ _ hu hg) (deformingFn_pos hα r)
      (Real.sqrt_pos.mpr hα).ne' hκ huderiv hwave hpot heig]
  exact schrodingerOp_ptExtGroundIII m _ _ hu hg

end Papers.arxiv_2512_16510
