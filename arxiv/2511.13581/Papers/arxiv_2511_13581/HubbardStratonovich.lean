module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.FockMajorana
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.JordanBanach.LieTrotter
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hubbard–Stratonovich Factorization, Lie–Trotter Limit, and Exact Atomistic Limit

Formalizes Section 2.2 (three-channel Hubbard–Stratonovich quartic identities, exact Gaussian HS
integrals eq. `n2.22`, four-factor Lie–Trotter formula eq. `2.17`), the number-sector exact
diagonalization decomposition of Section 4.2 (`arXiv:2511.13581v1`), and the exact atomistic-limit
thermodynamics of Section 4.2 (eq. `1397`) of Lehmann (2025), *Thermodynamics of the Fermi-Hubbard
Model through Stochastic Calculus and Girsanov Transformation* (`arXiv:2511.13581v1`).

## Main definitions
* `hsSiteOp1`, `hsSiteOp2`, `hsSiteOp3`, `hubbardH1`, `hubbardH2`, `hubbardH3`: three-channel
  Hubbard–Stratonovich site operators and interaction channels (eqs. `2.12`–`2.15`).
* `grandCanonicalExpect`: grand canonical expectation $\langle A \rangle_\beta =
  \mathrm{Tr}_{\mathcal{F}}(A e^{-\beta H}) / \mathrm{Tr}_{\mathcal{F}}(e^{-\beta H})$.
* `atomisticEig`: occupation-basis eigenvalues of the atomistic interaction $H_{\mathrm{int}}$.
* `fockSectorBlock`: canonical $N$-particle Fock-sector submatrix $H_N$.

## Main results
* `quartic_eq_hsSiteOp1`, `quartic_eq_hsSiteOp2`, `quartic_eq_hsSiteOp3`,
  `hubbardInt_eq_H1_add_H2_add_H3`: exact three-channel HS quartic decomposition
  (eqs. `2.12`–`2.14`).
* `exp_smul_of_cube_eq_neg_four`, `gaussian_integral_exp_of_cube_eq_neg_four`,
  `exp_neg_dt_hubbardH1_eq_prod_gaussian`, `exp_neg_dt_hubbardH2_eq_prod_gaussian`,
  `exp_neg_dt_hubbardH3_eq_prod_gaussian`: exact Gaussian Hubbard–Stratonovich integrals
  (eq. `n2.22`).
* `majoranaQuad_chanD_eq`, `majoranaQuad_chanE_eq`, `majoranaQuad_chanF_eq`: correspondence with
  the $4|\Gamma| \times 4|\Gamma|$ skew-symmetric channel matrices $D_j, E_j, F_j$.
* `tendsto_lieTrotter_four`, `tendsto_lieTrotter_hubbard`: four-factor Lie–Trotter product formula
  (eq. `2.17`).
* `hubbardSectorBlock_isHermitian`, `fockSectorBlock_exp_of_diagBlocks`,
  `grandCanonicalExpect_exactDiag`, `grandCanonicalExpect_exactDiag_halfFilling`: canonical
  number-sector block decomposition $H = \bigoplus_{N=0}^{2|\Gamma|} H_N$ and exact-diagonalization
  spectral expectation formula (Section 4.2).
* `atomistic_partition_eq`, `atomistic_energy_per_site`: exact atomistic partition function and
  grand canonical energy per site (Section 4.2, eq. `1397`).
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open scoped Matrix
open Filter Topology MeasureTheory ProbabilityTheory

section HubbardStratonovich

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Channel 1 site Majorana bilinear operator $X^{(1)}_j = a_{j\uparrow} b_{j\uparrow} -
\varepsilon_1 a_{j\downarrow} b_{j\downarrow}$. -/
noncomputable def hsSiteOp1 (ε₁ : ℝ) (j : Γ) : FockMat Γ :=
  majoranaA (.up, j) * majoranaB (.up, j) - (ε₁ : ℂ) • (majoranaA (.down, j) * majoranaB (.down, j))

/-- Channel 2 site Majorana bilinear operator $X^{(2)}_j = a_{j\uparrow} b_{j\downarrow} +
\varepsilon_2 a_{j\downarrow} b_{j\uparrow}$. -/
noncomputable def hsSiteOp2 (ε₂ : ℝ) (j : Γ) : FockMat Γ :=
  majoranaA (.up, j) * majoranaB (.down, j) +
    (ε₂ : ℂ) • (majoranaA (.down, j) * majoranaB (.up, j))

/-- Channel 3 site Majorana bilinear operator $X^{(3)}_j = a_{j\uparrow} a_{j\downarrow} +
\varepsilon_3 b_{j\uparrow} b_{j\downarrow}$. -/
noncomputable def hsSiteOp3 (ε₃ : ℝ) (j : Γ) : FockMat Γ :=
  majoranaA (.up, j) * majoranaA (.down, j) +
    (ε₃ : ℂ) • (majoranaB (.up, j) * majoranaB (.down, j))

/-- Channel 1 Hubbard–Stratonovich interaction term $H_1$. -/
noncomputable def hubbardH1 (u w₁ ε₁ : ℝ) : FockMat Γ :=
  ((u / 8 * w₁ * ε₁ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp1 ε₁ j * hsSiteOp1 ε₁ j

/-- Channel 2 Hubbard–Stratonovich interaction term $H_2$. -/
noncomputable def hubbardH2 (u w₂ ε₂ : ℝ) : FockMat Γ :=
  ((u / 8 * w₂ * ε₂ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp2 ε₂ j * hsSiteOp2 ε₂ j

/-- Channel 3 Hubbard–Stratonovich interaction term $H_3$. -/
noncomputable def hubbardH3 (u w₃ ε₃ : ℝ) : FockMat Γ :=
  ((u / 8 * w₃ * ε₃ : ℝ) : ℂ) • ∑ j : Γ, hsSiteOp3 ε₃ j * hsSiteOp3 ε₃ j

private lemma majorana_pair_sq {x y : MajoranaIdx Γ} (h : x ≠ y) :
    (majoranaOp x * majoranaOp y) * (majoranaOp x * majoranaOp y) = -1 := by
  calc majoranaOp x * majoranaOp y * (majoranaOp x * majoranaOp y)
      = majoranaOp x * (majoranaOp y * majoranaOp x) * majoranaOp y := by simp only [mul_assoc]
    _ = majoranaOp x * (-(majoranaOp x * majoranaOp y)) * majoranaOp y := by
      rw [majoranaOp_mul_swap h.symm]
    _ = -((majoranaOp x * majoranaOp x) * (majoranaOp y * majoranaOp y)) := by
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [majoranaOp_sq, majoranaOp_sq, mul_one]

private lemma majorana_disjoint_pairs_comm {x₁ x₂ y₁ y₂ : MajoranaIdx Γ}
    (h11 : x₁ ≠ y₁) (h12 : x₁ ≠ y₂) (h21 : x₂ ≠ y₁) (h22 : x₂ ≠ y₂) :
    Commute (majoranaOp x₁ * majoranaOp x₂) (majoranaOp y₁ * majoranaOp y₂) := by
  change (majoranaOp x₁ * majoranaOp x₂) * (majoranaOp y₁ * majoranaOp y₂) =
    (majoranaOp y₁ * majoranaOp y₂) * (majoranaOp x₁ * majoranaOp x₂)
  calc majoranaOp x₁ * majoranaOp x₂ * (majoranaOp y₁ * majoranaOp y₂)
      = majoranaOp x₁ * (majoranaOp x₂ * majoranaOp y₁) * majoranaOp y₂ := by simp only [mul_assoc]
    _ = -(majoranaOp x₁ * majoranaOp y₁ * (majoranaOp x₂ * majoranaOp y₂)) := by
      rw [majoranaOp_mul_swap h21]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = majoranaOp y₁ * (majoranaOp x₁ * (majoranaOp x₂ * majoranaOp y₂)) := by
      rw [majoranaOp_mul_swap h11]; simp only [neg_mul, neg_neg, mul_assoc]
    _ = -(majoranaOp y₁ * (majoranaOp x₁ * majoranaOp y₂) * majoranaOp x₂) := by
      rw [majoranaOp_mul_swap h22]; simp only [mul_neg, mul_assoc]
    _ = majoranaOp y₁ * majoranaOp y₂ * (majoranaOp x₁ * majoranaOp x₂) := by
      rw [majoranaOp_mul_swap h12]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

private lemma channel_sq_identity {P Q : FockMat Γ} {c : ℂ}
    (hP : P * P = -1) (hQ : Q * Q = -1) (hcomm : Commute P Q) (hc : c * c = 1) :
    (P + c • Q) * (P + c • Q) = (-2 : ℂ) • 1 + (2 * c) • (P * Q) := by
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_smul, hc, one_smul, hP, hQ, ← hcomm.eq]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma channel_cube_eq_neg_four {P Q : FockMat Γ} {c : ℂ}
    (hP : P * P = -1) (hQ : Q * Q = -1) (hcomm : Commute P Q) (hc : c * c = 1) :
    (P + c • Q) * ((P + c • Q) * (P + c • Q)) = (-4 : ℂ) • (P + c • Q) := by
  rw [channel_sq_identity hP hQ hcomm hc]
  have hQPQ : Q * (P * Q) = -P := by
    rw [← mul_assoc, ← hcomm.eq, mul_assoc, hQ, mul_neg, mul_one]
  have hPPQ : P * (P * Q) = -Q := by
    rw [← mul_assoc, hP, neg_one_mul]
  rw [mul_add, add_mul, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, mul_one, mul_one, hPPQ, hQPQ, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination (-2 * P a b) * hc

/-- Channel 1 quartic Majorana identity expressing $a_{j\uparrow} a_{j\downarrow} b_{j\uparrow}
b_{j\downarrow}$ in terms of $(X^{(1)}_j)^2$. -/
theorem quartic_eq_hsSiteOp1 {ε : ℝ} (hε : ε ^ 2 = 1) (j : Γ) :
    majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) =
      ((ε / 2 : ℝ) : ℂ) • (hsSiteOp1 ε j * hsSiteOp1 ε j) + (ε : ℂ) • 1 := by
  have hεC : (-(ε : ℂ)) * (-(ε : ℂ)) = 1 := by
    rw [neg_mul_neg]; exact_mod_cast (by simpa [sq] using hε)
  have hsq : hsSiteOp1 ε j * hsSiteOp1 ε j =
      (-2 : ℂ) • 1 + (2 * -(ε : ℂ)) • ((majoranaA (.up, j) * majoranaB (.up, j)) *
        (majoranaA (.down, j) * majoranaB (.down, j))) := by
    simpa [hsSiteOp1, sub_eq_add_neg, neg_smul] using channel_sq_identity
      (P := majoranaA (.up, j) * majoranaB (.up, j))
      (Q := majoranaA (.down, j) * majoranaB (.down, j)) (c := -(ε : ℂ))
      (majorana_pair_sq (x := (0, .up, j)) (y := (1, .up, j)) (by simp))
      (majorana_pair_sq (x := (0, .down, j)) (y := (1, .down, j)) (by simp))
      (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (1, .up, j))
        (y₁ := (0, .down, j)) (y₂ := (1, .down, j))
        (by simp) (by simp) (by simp) (by simp))
      hεC
  have hswap : majoranaB (.up, j) * majoranaA (.down, j) =
      -(majoranaA (.down, j) * majoranaB (.up, j)) :=
    majoranaOp_mul_swap (x := (1, .up, j)) (y := (0, .down, j)) (by simp)
  have hprod : majoranaA (.up, j) * majoranaB (.up, j) *
      (majoranaA (.down, j) * majoranaB (.down, j)) =
      -(majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) *
        majoranaB (.down, j)) := by
    calc _ = majoranaA (.up, j) * (majoranaB (.up, j) * majoranaA (.down, j)) *
          majoranaB (.down, j) := by simp only [mul_assoc]
      _ = _ := by rw [hswap]; simp only [mul_neg, neg_mul, mul_assoc]
  rw [hsq, hprod]
  simp only [smul_add, smul_neg, smul_smul]
  have hεC' : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  linear_combination -(majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) *
    majoranaB (.down, j)) a b * hεC'

/-- Channel 2 quartic Majorana identity expressing $a_{j\uparrow} a_{j\downarrow} b_{j\uparrow}
b_{j\downarrow}$ in terms of $(X^{(2)}_j)^2$. -/
theorem quartic_eq_hsSiteOp2 {ε : ℝ} (hε : ε ^ 2 = 1) (j : Γ) :
    majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) =
      ((ε / 2 : ℝ) : ℂ) • (hsSiteOp2 ε j * hsSiteOp2 ε j) + (ε : ℂ) • 1 := by
  have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  have hsq : hsSiteOp2 ε j * hsSiteOp2 ε j =
      (-2 : ℂ) • 1 + (2 * (ε : ℂ)) • ((majoranaA (.up, j) * majoranaB (.down, j)) *
        (majoranaA (.down, j) * majoranaB (.up, j))) :=
    channel_sq_identity
      (P := majoranaA (.up, j) * majoranaB (.down, j))
      (Q := majoranaA (.down, j) * majoranaB (.up, j)) (c := (ε : ℂ))
      (majorana_pair_sq (x := (0, .up, j)) (y := (1, .down, j)) (by simp))
      (majorana_pair_sq (x := (0, .down, j)) (y := (1, .up, j)) (by simp))
      (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (1, .down, j))
        (y₁ := (0, .down, j)) (y₂ := (1, .up, j))
        (by simp) (by simp) (by simp) (by simp))
      hεC
  have hswap1 : majoranaB (.down, j) * majoranaA (.down, j) =
      -(majoranaA (.down, j) * majoranaB (.down, j)) :=
    majoranaOp_mul_swap (x := (1, .down, j)) (y := (0, .down, j)) (by simp)
  have hswap2 : majoranaB (.down, j) * majoranaB (.up, j) =
      -(majoranaB (.up, j) * majoranaB (.down, j)) :=
    majoranaOp_mul_swap (x := (1, .down, j)) (y := (1, .up, j)) (by simp)
  have hprod : majoranaA (.up, j) * majoranaB (.down, j) *
      (majoranaA (.down, j) * majoranaB (.up, j)) =
      majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) := by
    calc _ = majoranaA (.up, j) * (majoranaB (.down, j) * majoranaA (.down, j)) *
          majoranaB (.up, j) := by simp only [mul_assoc]
      _ = -(majoranaA (.up, j) * majoranaA (.down, j) *
          (majoranaB (.down, j) * majoranaB (.up, j))) := by
        rw [hswap1]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [hswap2]; simp only [mul_neg, neg_neg, mul_assoc]
  rw [hsq, hprod, smul_add, smul_smul, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  linear_combination -(majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) *
    majoranaB (.down, j)) a b * hεC

/-- Channel 3 quartic Majorana identity expressing $a_{j\uparrow} a_{j\downarrow} b_{j\uparrow}
b_{j\downarrow}$ in terms of $(X^{(3)}_j)^2$. -/
theorem quartic_eq_hsSiteOp3 {ε : ℝ} (hε : ε ^ 2 = 1) (j : Γ) :
    majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) =
      ((ε / 2 : ℝ) : ℂ) • (hsSiteOp3 ε j * hsSiteOp3 ε j) + (ε : ℂ) • 1 := by
  have hεC : (ε : ℂ) * (ε : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  have hsq : hsSiteOp3 ε j * hsSiteOp3 ε j =
      (-2 : ℂ) • 1 + (2 * (ε : ℂ)) • ((majoranaA (.up, j) * majoranaA (.down, j)) *
        (majoranaB (.up, j) * majoranaB (.down, j))) :=
    channel_sq_identity
      (P := majoranaA (.up, j) * majoranaA (.down, j))
      (Q := majoranaB (.up, j) * majoranaB (.down, j)) (c := (ε : ℂ))
      (majorana_pair_sq (x := (0, .up, j)) (y := (0, .down, j)) (by simp))
      (majorana_pair_sq (x := (1, .up, j)) (y := (1, .down, j)) (by simp))
      (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (0, .down, j))
        (y₁ := (1, .up, j)) (y₂ := (1, .down, j))
        (by simp) (by simp) (by simp) (by simp))
      hεC
  rw [hsq, ← mul_assoc (majoranaA (.up, j) * majoranaA (.down, j)), smul_add, smul_smul, smul_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  linear_combination -(majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) *
    majoranaB (.down, j)) a b * hεC

/-- Three-channel Hubbard–Stratonovich interaction decomposition
$H_{\mathrm{int}} = H_1 + H_2 + H_3 + \frac{u}{4} (w\varepsilon) |\Gamma| I$ whenever
$w_1 + w_2 + w_3 = 1$ and $\varepsilon_m^2 = 1$. -/
theorem hubbardInt_eq_H1_add_H2_add_H3 (u w₁ w₂ w₃ ε₁ ε₂ ε₃ : ℝ)
    (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) :
    hubbardInt (Γ := Γ) u = hubbardH1 u w₁ ε₁ + hubbardH2 u w₂ ε₂ + hubbardH3 u w₃ ε₃ +
      ((u / 4 * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) * (Fintype.card Γ : ℝ) : ℝ) : ℂ) •
        (1 : FockMat Γ) := by
  rw [hubbardInt_eq_majorana]
  have hdecomp : ∀ j : Γ,
      majoranaA (.up, j) * majoranaA (.down, j) * majoranaB (.up, j) * majoranaB (.down, j) =
      (w₁ : ℂ) • (((ε₁ / 2 : ℝ) : ℂ) • (hsSiteOp1 ε₁ j * hsSiteOp1 ε₁ j) + (ε₁ : ℂ) • 1) +
      (w₂ : ℂ) • (((ε₂ / 2 : ℝ) : ℂ) • (hsSiteOp2 ε₂ j * hsSiteOp2 ε₂ j) + (ε₂ : ℂ) • 1) +
      (w₃ : ℂ) • (((ε₃ / 2 : ℝ) : ℂ) • (hsSiteOp3 ε₃ j * hsSiteOp3 ε₃ j) + (ε₃ : ℂ) • 1) := by
    intro j
    rw [← quartic_eq_hsSiteOp1 h1 j, ← quartic_eq_hsSiteOp2 h2 j, ← quartic_eq_hsSiteOp3 h3 j,
      ← add_smul, ← add_smul]
    have hwC : (w₁ : ℂ) + (w₂ : ℂ) + (w₃ : ℂ) = 1 := by exact_mod_cast hw
    rw [hwC, one_smul]
  simp only [hdecomp, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    hubbardH1, hubbardH2, hubbardH3]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem hsSiteOp1_cube {ε₁ : ℝ} (hε : ε₁ ^ 2 = 1) (j : Γ) :
    hsSiteOp1 ε₁ j * (hsSiteOp1 ε₁ j * hsSiteOp1 ε₁ j) = (-4 : ℂ) • hsSiteOp1 ε₁ j := by
  have hεC : (-(ε₁ : ℂ)) * (-(ε₁ : ℂ)) = 1 := by
    rw [neg_mul_neg]; exact_mod_cast (by simpa [sq] using hε)
  simpa [hsSiteOp1, sub_eq_add_neg, neg_smul] using channel_cube_eq_neg_four
    (P := majoranaA (.up, j) * majoranaB (.up, j))
    (Q := majoranaA (.down, j) * majoranaB (.down, j)) (c := -(ε₁ : ℂ))
    (majorana_pair_sq (x := (0, .up, j)) (y := (1, .up, j)) (by simp))
    (majorana_pair_sq (x := (0, .down, j)) (y := (1, .down, j)) (by simp))
    (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (1, .up, j))
      (y₁ := (0, .down, j)) (y₂ := (1, .down, j)) (by simp) (by simp) (by simp) (by simp))
    hεC

theorem hsSiteOp2_cube {ε₂ : ℝ} (hε : ε₂ ^ 2 = 1) (j : Γ) :
    hsSiteOp2 ε₂ j * (hsSiteOp2 ε₂ j * hsSiteOp2 ε₂ j) = (-4 : ℂ) • hsSiteOp2 ε₂ j := by
  have hεC : (ε₂ : ℂ) * (ε₂ : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  exact channel_cube_eq_neg_four
    (P := majoranaA (.up, j) * majoranaB (.down, j))
    (Q := majoranaA (.down, j) * majoranaB (.up, j)) (c := (ε₂ : ℂ))
    (majorana_pair_sq (x := (0, .up, j)) (y := (1, .down, j)) (by simp))
    (majorana_pair_sq (x := (0, .down, j)) (y := (1, .up, j)) (by simp))
    (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (1, .down, j))
      (y₁ := (0, .down, j)) (y₂ := (1, .up, j)) (by simp) (by simp) (by simp) (by simp))
    hεC

theorem hsSiteOp3_cube {ε₃ : ℝ} (hε : ε₃ ^ 2 = 1) (j : Γ) :
    hsSiteOp3 ε₃ j * (hsSiteOp3 ε₃ j * hsSiteOp3 ε₃ j) = (-4 : ℂ) • hsSiteOp3 ε₃ j := by
  have hεC : (ε₃ : ℂ) * (ε₃ : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hε)
  exact channel_cube_eq_neg_four
    (P := majoranaA (.up, j) * majoranaA (.down, j))
    (Q := majoranaB (.up, j) * majoranaB (.down, j)) (c := (ε₃ : ℂ))
    (majorana_pair_sq (x := (0, .up, j)) (y := (0, .down, j)) (by simp))
    (majorana_pair_sq (x := (1, .up, j)) (y := (1, .down, j)) (by simp))
    (majorana_disjoint_pairs_comm (x₁ := (0, .up, j)) (x₂ := (0, .down, j))
      (y₁ := (1, .up, j)) (y₂ := (1, .down, j)) (by simp) (by simp) (by simp) (by simp))
    hεC

section ExactHSIntegrals

open scoped Matrix.Norms.Operator

/-- Closed-form exponential of any matrix $X$ satisfying $X^3 = -4 X$:
$\exp(z X) = I + \frac{\sin(2z)}{2} X + \frac{1 - \cos(2z)}{4} X^2$. -/
theorem exp_smul_of_cube_eq_neg_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X * (X * X) = (-4 : ℂ) • X) (z : ℂ) :
    NormedSpace.exp (z • X) =
      1 + (Complex.sin (2 * z) / 2) • X + ((1 - Complex.cos (2 * z)) / 4) • (X * X) := by
  let g : ℂ → Matrix ι ι ℂ := fun w ↦
    1 + (Complex.sin (2 * w) / 2) • X + ((1 - Complex.cos (2 * w)) / 4) • (X * X)
  let h : ℂ → Matrix ι ι ℂ := fun w ↦ NormedSpace.exp (w • (-X)) * g w
  have hg_deriv : ∀ w : ℂ, HasDerivAt g (X * g w) w := by
    intro w
    have hd1 : HasDerivAt (fun w ↦ Complex.sin (2 * w) / 2) (Complex.cos (2 * w)) w := by
      have h1 := ((Complex.hasDerivAt_sin (2 * w)).comp w
        ((hasDerivAt_id w).const_mul (2 : ℂ))).div_const 2
      have hfn : (fun x ↦ (Complex.sin ∘ (2 * ·)) x / 2) = fun w ↦ Complex.sin (2 * w) / 2 := rfl
      rw [hfn] at h1
      convert h1 using 1
      ring
    have hd2 : HasDerivAt (fun w ↦ (1 - Complex.cos (2 * w)) / 4)
        (Complex.sin (2 * w) / 2) w := by
      have h1 := (((Complex.hasDerivAt_cos (2 * w)).comp w
        ((hasDerivAt_id w).const_mul (2 : ℂ))).const_sub 1).div_const 4
      have hfn : (fun x ↦ (1 - (Complex.cos ∘ (2 * ·)) x) / 4) =
          fun w ↦ (1 - Complex.cos (2 * w)) / 4 := rfl
      rw [hfn] at h1
      convert h1 using 1
      ring
    have hsum := ((hasDerivAt_const w (1 : Matrix ι ι ℂ)).add (hd1.smul_const X)).add
      (hd2.smul_const (X * X))
    have hval : 0 + Complex.cos (2 * w) • X + (Complex.sin (2 * w) / 2) • (X * X) = X * g w := by
      simp only [g, zero_add, mul_add, mul_one, mul_smul_comm, hX, smul_smul]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hval] at hsum
    exact hsum
  have hh_deriv : ∀ w : ℂ, HasDerivAt h 0 w := by
    intro w
    have hexp := hasDerivAt_exp_smul_const (-X) w
    have hprod := hexp.fun_mul (hg_deriv w)
    have hzero : NormedSpace.exp (w • (-X)) * (-X) * g w +
        NormedSpace.exp (w • (-X)) * (X * g w) = 0 := by
      simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    exact hprod.congr_deriv hzero
  have hh_const : h z = h 0 := is_const_of_deriv_eq_zero (fun w ↦ (hh_deriv w).differentiableAt)
    (fun w ↦ (hh_deriv w).deriv) z 0
  have h0 : h 0 = 1 := by simp [h, g]
  have hz : NormedSpace.exp (z • (-X)) * g z = 1 := hh_const.trans h0
  calc NormedSpace.exp (z • X) = NormedSpace.exp (z • X) * (NormedSpace.exp (z • (-X)) * g z) := by
        rw [hz, mul_one]
    _ = (NormedSpace.exp (z • X) * NormedSpace.exp (z • (-X))) * g z := by rw [mul_assoc]
    _ = g z := by
        rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), smul_neg,
          add_neg_cancel, NormedSpace.exp_zero, one_mul]

/-- Closed-form exponential of the square $X^2$ when $X^3 = -4 X$:
$\exp(a X^2) = I + \frac{1 - e^{-4 a}}{4} X^2$. -/
theorem exp_smul_sq_of_cube_eq_neg_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X * (X * X) = (-4 : ℂ) • X) (a : ℂ) :
    NormedSpace.exp (a • (X * X)) = 1 + ((1 - Complex.exp (-4 * a)) / 4) • (X * X) := by
  have hX4 : (X * X) * (X * X) = (-4 : ℂ) • (X * X) := by
    rw [mul_assoc, hX, mul_smul_comm]
  let g : ℂ → Matrix ι ι ℂ := fun w ↦ 1 + ((1 - Complex.exp (-4 * w)) / 4) • (X * X)
  let h : ℂ → Matrix ι ι ℂ := fun w ↦ NormedSpace.exp (w • (-(X * X))) * g w
  have hg_deriv : ∀ w : ℂ, HasDerivAt g ((X * X) * g w) w := by
    intro w
    have hd : HasDerivAt (fun w ↦ (1 - Complex.exp (-4 * w)) / 4)
        (Complex.exp (-4 * w)) w := by
      have h1 := (((Complex.hasDerivAt_exp (-4 * w)).comp w
        ((hasDerivAt_id w).const_mul (-4 : ℂ))).const_sub 1).div_const 4
      have hfn : (fun x ↦ (1 - (Complex.exp ∘ ((-4 : ℂ) * ·)) x) / 4) =
          fun w ↦ (1 - Complex.exp (-4 * w)) / 4 := rfl
      rw [hfn] at h1
      convert h1 using 1
      ring
    have hsum := (hasDerivAt_const w (1 : Matrix ι ι ℂ)).add (hd.smul_const (X * X))
    have hval : 0 + Complex.exp (-4 * w) • (X * X) = (X * X) * g w := by
      simp only [g, zero_add, mul_add, mul_one, mul_smul_comm, hX4, smul_smul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hval] at hsum
    exact hsum
  have hh_deriv : ∀ w : ℂ, HasDerivAt h 0 w := by
    intro w
    have hexp := hasDerivAt_exp_smul_const (-(X * X)) w
    have hprod := hexp.fun_mul (hg_deriv w)
    have hzero : NormedSpace.exp (w • (-(X * X))) * (-(X * X)) * g w +
        NormedSpace.exp (w • (-(X * X))) * ((X * X) * g w) = 0 := by
      simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    exact hprod.congr_deriv hzero
  have hh_const : h a = h 0 := is_const_of_deriv_eq_zero (fun w ↦ (hh_deriv w).differentiableAt)
    (fun w ↦ (hh_deriv w).deriv) a 0
  have h0 : h 0 = 1 := by simp [h, g]
  have ha : NormedSpace.exp (a • (-(X * X))) * g a = 1 := hh_const.trans h0
  calc NormedSpace.exp (a • (X * X))
      = NormedSpace.exp (a • (X * X)) * (NormedSpace.exp (a • (-(X * X))) * g a) := by
        rw [ha, mul_one]
    _ = g a := by
        rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]),
          smul_neg, add_neg_cancel, NormedSpace.exp_zero, one_mul]

private lemma integral_complex_exp_gaussianReal (z : ℂ) :
    ∫ φ : ℝ, Complex.exp (z * (φ : ℂ)) ∂(gaussianReal 0 1) = Complex.exp (z ^ 2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  simpa [complexMGF] using h

private lemma integrable_complex_exp_gaussianReal (z : ℂ) :
    Integrable (fun φ : ℝ ↦ Complex.exp (z * (φ : ℂ))) (gaussianReal 0 1) := by
  have hnorm : ∀ φ : ℝ, ‖Complex.exp (z * (φ : ℂ))‖ = Real.exp (z.re * φ) := fun φ ↦ by
    rw [Complex.norm_exp]; simp
  refine (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) z.re).mono' ?_
    (ae_of_all _ fun φ ↦ by rw [hnorm])
  exact (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable

/-- Exact Gaussian Hubbard–Stratonovich integral for any matrix $X$ satisfying $X^3 = -4 X$ and
any complex coupling $c \in \mathbb{C}$:
$\int_{\mathbb{R}} \exp(c \phi X)\, d\mathcal{N}(0,1)(\phi) = \exp(\frac{c^2}{2} X^2)$. -/
theorem gaussian_integral_exp_of_cube_eq_neg_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) (hX : X * (X * X) = (-4 : ℂ) • X) (c : ℂ) :
    ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • X) ∂(gaussianReal 0 1) =
      NormedSpace.exp ((c ^ 2 / 2) • (X * X)) := by
  simp_rw [exp_smul_of_cube_eq_neg_four X hX]
  rw [exp_smul_sq_of_cube_eq_neg_four X hX]
  have hsin_eq : ∀ φ : ℝ, Complex.sin (2 * (c * (φ : ℂ))) =
      (Complex.exp ((2 * c * Complex.I) * (φ : ℂ)) -
        Complex.exp ((-(2 * c * Complex.I)) * (φ : ℂ))) / (2 * Complex.I) := fun φ ↦ by
    rw [Complex.sin,
      show -(2 * (c * (φ : ℂ))) * Complex.I = (-(2 * c * Complex.I)) * (φ : ℂ) by ring,
      show 2 * (c * (φ : ℂ)) * Complex.I = (2 * c * Complex.I) * (φ : ℂ) by ring]
    field_simp [Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  have hcos_eq : ∀ φ : ℝ, Complex.cos (2 * (c * (φ : ℂ))) =
      (Complex.exp ((2 * c * Complex.I) * (φ : ℂ)) +
        Complex.exp ((-(2 * c * Complex.I)) * (φ : ℂ))) / 2 := fun φ ↦ by
    rw [Complex.cos,
      show 2 * (c * (φ : ℂ)) * Complex.I = (2 * c * Complex.I) * (φ : ℂ) by ring,
      show -(2 * (c * (φ : ℂ))) * Complex.I = (-(2 * c * Complex.I)) * (φ : ℂ) by ring]
  have hint_pos := integrable_complex_exp_gaussianReal (2 * c * Complex.I)
  have hint_neg := integrable_complex_exp_gaussianReal (-(2 * c * Complex.I))
  have hint_sin : Integrable (fun φ : ℝ ↦ Complex.sin (2 * (c * (φ : ℂ))) / 2)
      (gaussianReal 0 1) := by
    simp_rw [hsin_eq]
    exact ((hint_pos.sub hint_neg).div_const _).div_const _
  have hint_cos_add : Integrable
      (fun φ : ℝ ↦ (Complex.exp ((2 * c * Complex.I) * (φ : ℂ)) +
        Complex.exp ((-(2 * c * Complex.I)) * (φ : ℂ))) / 2) (gaussianReal 0 1) :=
    (hint_pos.add hint_neg).div_const _
  have hint_cos : Integrable (fun φ : ℝ ↦ (1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4)
      (gaussianReal 0 1) := by
    simp_rw [hcos_eq]
    exact ((integrable_const (1 : ℂ)).sub hint_cos_add).div_const _
  have hI_sin : ∫ φ : ℝ, Complex.sin (2 * (c * (φ : ℂ))) / 2 ∂(gaussianReal 0 1) = 0 := by
    simp_rw [hsin_eq]
    rw [integral_div, integral_div, integral_sub hint_pos hint_neg,
      integral_complex_exp_gaussianReal, integral_complex_exp_gaussianReal]
    have heq : (-(2 * c * Complex.I)) ^ 2 / 2 = (2 * c * Complex.I) ^ 2 / 2 := by ring
    rw [heq, sub_self, zero_div, zero_div]
  have hI_cos : ∫ φ : ℝ, (1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4 ∂(gaussianReal 0 1) =
      (1 - Complex.exp (-4 * (c ^ 2 / 2))) / 4 := by
    simp_rw [hcos_eq]
    rw [integral_div, integral_sub (integrable_const (1 : ℂ)) hint_cos_add,
      integral_const, probReal_univ, one_smul, integral_div, integral_add hint_pos hint_neg,
      integral_complex_exp_gaussianReal, integral_complex_exp_gaussianReal]
    have hsq : (2 * c * Complex.I) ^ 2 / 2 = -4 * (c ^ 2 / 2) := by
      ring_nf; simp [Complex.I_sq]
    have hsq' : (-(2 * c * Complex.I)) ^ 2 / 2 = -4 * (c ^ 2 / 2) := by
      ring_nf; simp [Complex.I_sq]
    rw [hsq, hsq']
    ring
  have hfn : (fun φ : ℝ ↦ (1 : Matrix ι ι ℂ) + (Complex.sin (2 * (c * (φ : ℂ))) / 2) • X +
      ((1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4) • (X * X)) =
      fun φ : ℝ ↦ ((fun _ : ℝ ↦ (1 : Matrix ι ι ℂ)) +
        fun φ : ℝ ↦ (Complex.sin (2 * (c * (φ : ℂ))) / 2) • X) φ +
      ((1 - Complex.cos (2 * (c * (φ : ℂ)))) / 4) • (X * X) := rfl
  rw [hfn, integral_add ((integrable_const (1 : Matrix ι ι ℂ)).add (hint_sin.smul_const X))
    (hint_cos.smul_const (X * X))]
  change (∫ φ : ℝ, (1 : Matrix ι ι ℂ) +
      (Complex.sin (2 * (c * (φ : ℂ))) / 2) • X ∂(gaussianReal 0 1)) + _ = _
  rw [integral_add (integrable_const (1 : Matrix ι ι ℂ)) (hint_sin.smul_const X),
    integral_const, probReal_univ, one_smul,
    integral_smul_const, integral_smul_const, hI_sin, hI_cos, zero_smul, add_zero]

private lemma majorana_site_pairs_comm {i j : Γ} (hij : i ≠ j)
    (f₁ : Fin 2) (σ₁ : Spin) (f₂ : Fin 2) (σ₂ : Spin)
    (g₁ : Fin 2) (τ₁ : Spin) (g₂ : Fin 2) (τ₂ : Spin) :
    Commute (majoranaOp (f₁, σ₁, i) * majoranaOp (f₂, σ₂, i))
      (majoranaOp (g₁, τ₁, j) * majoranaOp (g₂, τ₂, j)) :=
  majorana_disjoint_pairs_comm (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp [hij])

/-- Channel-1 site operators on distinct lattice sites commute. -/
theorem hsSiteOp1_commute (ε₁ : ℝ) {i j : Γ} (hij : i ≠ j) :
    Commute (hsSiteOp1 ε₁ i) (hsSiteOp1 ε₁ j) :=
  ((majorana_site_pairs_comm hij 0 .up 1 .up 0 .up 1 .up).sub_right
    ((majorana_site_pairs_comm hij 0 .up 1 .up 0 .down 1 .down).smul_right _)).sub_left
    (((majorana_site_pairs_comm hij 0 .down 1 .down 0 .up 1 .up).sub_right
      ((majorana_site_pairs_comm hij 0 .down 1 .down 0 .down 1 .down).smul_right _)).smul_left _)

/-- Channel-2 site operators on distinct lattice sites commute. -/
theorem hsSiteOp2_commute (ε₂ : ℝ) {i j : Γ} (hij : i ≠ j) :
    Commute (hsSiteOp2 ε₂ i) (hsSiteOp2 ε₂ j) :=
  ((majorana_site_pairs_comm hij 0 .up 1 .down 0 .up 1 .down).add_right
    ((majorana_site_pairs_comm hij 0 .up 1 .down 0 .down 1 .up).smul_right _)).add_left
    (((majorana_site_pairs_comm hij 0 .down 1 .up 0 .up 1 .down).add_right
      ((majorana_site_pairs_comm hij 0 .down 1 .up 0 .down 1 .up).smul_right _)).smul_left _)

/-- Channel-3 site operators on distinct lattice sites commute. -/
theorem hsSiteOp3_commute (ε₃ : ℝ) {i j : Γ} (hij : i ≠ j) :
    Commute (hsSiteOp3 ε₃ i) (hsSiteOp3 ε₃ j) :=
  ((majorana_site_pairs_comm hij 0 .up 0 .down 0 .up 0 .down).add_right
    ((majorana_site_pairs_comm hij 0 .up 0 .down 1 .up 1 .down).smul_right _)).add_left
    (((majorana_site_pairs_comm hij 1 .up 1 .down 0 .up 0 .down).add_right
      ((majorana_site_pairs_comm hij 1 .up 1 .down 1 .up 1 .down).smul_right _)).smul_left _)

/-- Gaussian Hubbard–Stratonovich integrals of commuting site operators satisfying $X^3 = -4 X$
commute. -/
theorem commute_gaussian_exp_site {X Y : FockMat Γ} (c : ℂ)
    (hX : X * (X * X) = (-4 : ℂ) • X) (hY : Y * (Y * Y) = (-4 : ℂ) • Y)
    (hcomm : Commute X Y) :
    Commute
      (∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • X) ∂(gaussianReal 0 1))
      (∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • Y) ∂(gaussianReal 0 1)) := by
  rw [gaussian_integral_exp_of_cube_eq_neg_four X hX c,
    gaussian_integral_exp_of_cube_eq_neg_four Y hY c]
  exact ((hcomm.mul_left hcomm).mul_right (hcomm.mul_left hcomm)).smul_left _
    |>.smul_right _ |>.exp

private lemma exp_hubbardChannel_eq_prod_gaussian (X : Γ → FockMat Γ)
    (hcube : ∀ j, X j * (X j * X j) = (-4 : ℂ) • X j)
    (hcomm : ∀ i j, i ≠ j → Commute (X i) (X j))
    (u dt w ε : ℝ) (c : ℂ) (hc : c ^ 2 = -((dt * (u / 4 * w * ε) : ℝ) : ℂ)) :
    NormedSpace.exp (-(dt : ℂ) • (((u / 8 * w * ε : ℝ) : ℂ) • ∑ j : Γ, X j * X j)) =
      Finset.univ.noncommProd
        (fun j ↦ ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • X j) ∂(gaussianReal 0 1))
        (fun i _ j _ hij ↦ commute_gaussian_exp_site c (hcube i) (hcube j) (hcomm i j hij)) := by
  have hcoeff : -(dt : ℂ) * ((u / 8 * w * ε : ℝ) : ℂ) = c ^ 2 / 2 := by
    rw [hc]; push_cast; ring
  rw [smul_smul, hcoeff, Finset.smul_sum]
  rw [Matrix.exp_sum_of_commute Finset.univ (fun j ↦ (c ^ 2 / 2) • (X j * X j))
    (fun i _ j _ hij ↦
      (((hcomm i j hij).mul_left (hcomm i j hij)).mul_right
        ((hcomm i j hij).mul_left (hcomm i j hij))).smul_left _ |>.smul_right _)]
  refine Finset.noncommProd_congr rfl (fun j _ ↦ ?_) _
  exact (gaussian_integral_exp_of_cube_eq_neg_four (X j) (hcube j) c).symm

/-- Exact Hubbard–Stratonovich Gaussian integral for interaction channel 1. -/
theorem exp_neg_dt_hubbardH1_eq_prod_gaussian (u dt w₁ ε₁ : ℝ) (hε : ε₁ ^ 2 = 1) (c : ℂ)
    (hc : c ^ 2 = -((dt * (u / 4 * w₁ * ε₁) : ℝ) : ℂ)) :
    NormedSpace.exp (-(dt : ℂ) • hubbardH1 (Γ := Γ) u w₁ ε₁) =
      Finset.univ.noncommProd
        (fun j ↦ ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • hsSiteOp1 ε₁ j) ∂(gaussianReal 0 1))
        (fun i _ j _ hij ↦
          commute_gaussian_exp_site c (hsSiteOp1_cube hε i) (hsSiteOp1_cube hε j)
            (hsSiteOp1_commute ε₁ hij)) :=
  exp_hubbardChannel_eq_prod_gaussian (hsSiteOp1 ε₁) (hsSiteOp1_cube hε)
    (fun _ _ h ↦ hsSiteOp1_commute ε₁ h) u dt w₁ ε₁ c hc

/-- Exact Hubbard–Stratonovich Gaussian integral for interaction channel 2. -/
theorem exp_neg_dt_hubbardH2_eq_prod_gaussian (u dt w₂ ε₂ : ℝ) (hε : ε₂ ^ 2 = 1) (c : ℂ)
    (hc : c ^ 2 = -((dt * (u / 4 * w₂ * ε₂) : ℝ) : ℂ)) :
    NormedSpace.exp (-(dt : ℂ) • hubbardH2 (Γ := Γ) u w₂ ε₂) =
      Finset.univ.noncommProd
        (fun j ↦ ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • hsSiteOp2 ε₂ j) ∂(gaussianReal 0 1))
        (fun i _ j _ hij ↦
          commute_gaussian_exp_site c (hsSiteOp2_cube hε i) (hsSiteOp2_cube hε j)
            (hsSiteOp2_commute ε₂ hij)) :=
  exp_hubbardChannel_eq_prod_gaussian (hsSiteOp2 ε₂) (hsSiteOp2_cube hε)
    (fun _ _ h ↦ hsSiteOp2_commute ε₂ h) u dt w₂ ε₂ c hc

/-- Exact Hubbard–Stratonovich Gaussian integral for interaction channel 3. -/
theorem exp_neg_dt_hubbardH3_eq_prod_gaussian (u dt w₃ ε₃ : ℝ) (hε : ε₃ ^ 2 = 1) (c : ℂ)
    (hc : c ^ 2 = -((dt * (u / 4 * w₃ * ε₃) : ℝ) : ℂ)) :
    NormedSpace.exp (-(dt : ℂ) • hubbardH3 (Γ := Γ) u w₃ ε₃) =
      Finset.univ.noncommProd
        (fun j ↦ ∫ φ : ℝ, NormedSpace.exp ((c * (φ : ℂ)) • hsSiteOp3 ε₃ j) ∂(gaussianReal 0 1))
        (fun i _ j _ hij ↦
          commute_gaussian_exp_site c (hsSiteOp3_cube hε i) (hsSiteOp3_cube hε j)
            (hsSiteOp3_commute ε₃ hij)) :=
  exp_hubbardChannel_eq_prod_gaussian (hsSiteOp3 ε₃) (hsSiteOp3_cube hε)
    (fun _ _ h ↦ hsSiteOp3_commute ε₃ h) u dt w₃ ε₃ c hc

end ExactHSIntegrals

private lemma majoranaQuad_eq (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) :
    majoranaQuad M = (Complex.I / 4) •
      ∑ x : MajoranaIdx Γ, ∑ y : MajoranaIdx Γ, M x y • (majoranaOp x * majoranaOp y) := rfl

private lemma majoranaQuad_site_eq (M : Matrix (MajoranaIdx Γ) (MajoranaIdx Γ) ℂ) (j : Γ)
    (hsupp : ∀ f₁ σ₁ i f₂ σ₂ k, (i ≠ j ∨ k ≠ j) → M (f₁, σ₁, i) (f₂, σ₂, k) = 0) :
    majoranaQuad M = (Complex.I / 4) •
      ∑ f₁ : Fin 2, ∑ σ₁ : Spin, ∑ f₂ : Fin 2, ∑ σ₂ : Spin,
        M (f₁, σ₁, j) (f₂, σ₂, j) •
          (majoranaOp (f₁, σ₁, j) * majoranaOp (f₂, σ₂, j)) := by
  rw [majoranaQuad_eq]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f₁ _ ↦ Finset.sum_congr rfl fun σ₁ _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun f₂ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · intro k _ hkj; rw [hsupp f₁ σ₁ j f₂ σ₂ k (Or.inr hkj), zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i _ hij
    refine Finset.sum_eq_zero fun f₂ _ ↦ Finset.sum_eq_zero fun σ₂ _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hsupp f₁ σ₁ i f₂ σ₂ k (Or.inl hij), zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma unitDiag_eq_zero_of_ne {α : Type*} [DecidableEq α] {j i k : α}
    (h : i ≠ j ∨ k ≠ j) : unitDiag (R := ℂ) j i k = 0 := by
  rw [unitDiag_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact False.elim (h.elim (fun hi ↦ hi rfl) (fun hk ↦ hk rfl))

private lemma chanD_eq {α : Type*} [DecidableEq α] (ν₁ ε₁ : ℂ) (j₀ : α) :
    chanD ν₁ ε₁ j₀ = ν₁ • ofFlavorBlocks 0
      (ofSpinBlocks (unitDiag j₀) 0 0 (-(ε₁ • unitDiag j₀)))
      (ofSpinBlocks (-unitDiag j₀) 0 0 (ε₁ • unitDiag j₀)) 0 := rfl

private lemma chanE_eq {α : Type*} [DecidableEq α] (ν₂ ε₂ : ℂ) (j₀ : α) :
    chanE ν₂ ε₂ j₀ = ν₂ • ofFlavorBlocks 0
      (ofSpinBlocks 0 (unitDiag j₀) (ε₂ • unitDiag j₀) 0)
      (ofSpinBlocks 0 (-(ε₂ • unitDiag j₀)) (-unitDiag j₀) 0) 0 := rfl

private lemma chanF_eq {α : Type*} [DecidableEq α] (ν₃ ε₃ : ℂ) (j₀ : α) :
    chanF ν₃ ε₃ j₀ = ν₃ • ofFlavorBlocks
      (ofSpinBlocks 0 (unitDiag j₀) (-unitDiag j₀) 0) 0 0
      (ofSpinBlocks 0 (ε₃ • unitDiag j₀) (-(ε₃ • unitDiag j₀)) 0) := rfl

/-- Matrix-quadratic form of channel 1 site operator $D_j$. -/
theorem majoranaQuad_chanD_eq (ν₁ : ℂ) (ε₁ : ℝ) (j : Γ) :
    majoranaQuad (chanD ν₁ (ε₁ : ℂ) j) = (ν₁ * (Complex.I / 2)) • hsSiteOp1 ε₁ j := by
  rw [majoranaQuad_site_eq _ j (fun f₁ σ₁ i f₂ σ₂ k h ↦ by
    have h0 : unitDiag (R := ℂ) j i k = 0 := unitDiag_eq_zero_of_ne h
    rw [chanD_eq]
    fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> simp_all)]
  have hba : ∀ σ : Spin, majoranaB (σ, j) * majoranaA (σ, j) =
      -(majoranaA (σ, j) * majoranaB (σ, j)) := fun σ ↦
    eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm (σ, j) (σ, j))
  simp only [Fin.sum_univ_two, Spin.sum_eq, majoranaOp_zero, majoranaOp_one]
  rw [chanD_eq]
  simp only [Matrix.smul_apply, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_10,
    ofFlavorBlocks_11, ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up,
    ofSpinBlocks_down_down, Matrix.zero_apply, Matrix.neg_apply, unitDiag_apply, and_self,
    ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, zero_add, hba, hsSiteOp1]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Matrix-quadratic form of channel 2 site operator $E_j$. -/
theorem majoranaQuad_chanE_eq (ν₂ : ℂ) (ε₂ : ℝ) (j : Γ) :
    majoranaQuad (chanE ν₂ (ε₂ : ℂ) j) = (ν₂ * (Complex.I / 2)) • hsSiteOp2 ε₂ j := by
  rw [majoranaQuad_site_eq _ j (fun f₁ σ₁ i f₂ σ₂ k h ↦ by
    have h0 : unitDiag (R := ℂ) j i k = 0 := unitDiag_eq_zero_of_ne h
    rw [chanE_eq]
    fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> simp_all)]
  have hba : ∀ σ τ : Spin, majoranaB (σ, j) * majoranaA (τ, j) =
      -(majoranaA (τ, j) * majoranaB (σ, j)) := fun σ τ ↦
    eq_neg_of_add_eq_zero_right (majoranaA_majoranaB_anticomm (τ, j) (σ, j))
  simp only [Fin.sum_univ_two, Spin.sum_eq, majoranaOp_zero, majoranaOp_one]
  rw [chanE_eq]
  simp only [Matrix.smul_apply, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_10,
    ofFlavorBlocks_11, ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up,
    ofSpinBlocks_down_down, Matrix.zero_apply, Matrix.neg_apply, unitDiag_apply, and_self,
    ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, zero_add, hba, hsSiteOp2]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Matrix-quadratic form of channel 3 site operator $F_j$. -/
theorem majoranaQuad_chanF_eq (ν₃ : ℂ) (ε₃ : ℝ) (j : Γ) :
    majoranaQuad (chanF ν₃ (ε₃ : ℂ) j) = (ν₃ * (Complex.I / 2)) • hsSiteOp3 ε₃ j := by
  rw [majoranaQuad_site_eq _ j (fun f₁ σ₁ i f₂ σ₂ k h ↦ by
    have h0 : unitDiag (R := ℂ) j i k = 0 := unitDiag_eq_zero_of_ne h
    rw [chanF_eq]
    fin_cases f₁ <;> fin_cases f₂ <;> cases σ₁ <;> cases σ₂ <;> simp_all)]
  have haa : majoranaA (.down, j) * majoranaA (.up, j) =
      -(majoranaA (.up, j) * majoranaA (.down, j)) :=
    majoranaOp_mul_swap (x := (0, .down, j)) (y := (0, .up, j)) (by simp)
  have hbb : majoranaB (.down, j) * majoranaB (.up, j) =
      -(majoranaB (.up, j) * majoranaB (.down, j)) :=
    majoranaOp_mul_swap (x := (1, .down, j)) (y := (1, .up, j)) (by simp)
  simp only [Fin.sum_univ_two, Spin.sum_eq, majoranaOp_zero, majoranaOp_one]
  rw [chanF_eq]
  simp only [Matrix.smul_apply, ofFlavorBlocks_00, ofFlavorBlocks_01, ofFlavorBlocks_10,
    ofFlavorBlocks_11, ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up,
    ofSpinBlocks_down_down, Matrix.zero_apply, Matrix.neg_apply, unitDiag_apply, and_self,
    ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_smul, add_zero, zero_add, haa, hbb, hsSiteOp3]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

end HubbardStratonovich

section ThermodynamicsAndAtomistic

variable {Γ : Type*} [Fintype Γ] [LinearOrder Γ]

/-- Grand canonical expectation value
$\langle A \rangle_\beta =
\mathrm{Tr}_{\mathcal{F}}(A e^{-\beta H}) / \mathrm{Tr}_{\mathcal{F}}(e^{-\beta H})$. -/
noncomputable def grandCanonicalExpect (β : ℝ) (H A : FockMat Γ) : ℂ :=
  Matrix.trace (A * NormedSpace.exp (-(β : ℂ) • H)) /
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • H))

open PaperLib (NormSymAlg)

private lemma ofNormSym_rightMulPow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (M : A) (n : ℕ) :
    NormSymAlg.ofNormSym (rightMulPow (NormSymAlg.toNormSym ℂ M) n) = M ^ (n + 1) := by
  induction n with
  | zero => simp [rightMulPow_zero]
  | succ n ih =>
    rw [rightMulPow_succ, NormSymAlg.ofNormSym_mul, ih, NormSymAlg.ofNormSym_toNormSym]
    have hcomm : M * M ^ (n + 1) = M ^ (n + 1) * M := (Commute.pow_self M (n + 1)).symm
    rw [hcomm, ← two_smul ℂ, invOf_eq_inv, smul_smul, ← pow_succ]
    norm_num

private lemma ofNormSym_unitalMulPow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (M : A) (n : ℕ) :
    NormSymAlg.ofNormSym (unitalMulPow (NormSymAlg.toNormSym ℂ M) n) = M ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [unitalMulPow_succ]
    exact ofNormSym_rightMulPow M n

private lemma summable_inv_fact_pow_banach {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (M : A) :
    Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • M ^ n) := by
  let eOf : NormSymAlg ℂ A →L[ℂ] A :=
    { toFun := NormSymAlg.ofNormSym
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Isometry.continuous (Isometry.of_dist_eq fun _ _ ↦ rfl) }
  have hs := (JordanBanach.summable_expTerm ℂ (NormSymAlg.toNormSym ℂ M)).map
    eOf.toLinearMap.toAddMonoidHom eOf.continuous
  refine hs.congr fun n ↦ ?_
  change NormSymAlg.ofNormSym (JordanBanach.expTerm ℂ (NormSymAlg.toNormSym ℂ M) n) = _
  rw [JordanBanach.expTerm_def, NormSymAlg.ofNormSym_smul, ofNormSym_unitalMulPow]

private lemma tendsto_lieTrotter_four_banach {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (A₀ A₁ A₂ A₃ : A) (t : ℝ) :
    Tendsto
      (fun k : ℕ ↦ (NormedSpace.exp (((t / k : ℝ) : ℂ) • A₀) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₁) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₂) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₃)) ^ k)
      atTop (𝓝 (NormedSpace.exp ((t : ℂ) • (A₀ + A₁ + A₂ + A₃)))) := by
  let f : ℂ → A := fun z ↦
    NormedSpace.exp (z • A₀) * NormedSpace.exp (z • A₁) *
    NormedSpace.exp (z • A₂) * NormedSpace.exp (z • A₃)
  have hfD : HasDerivAt f (A₀ + A₁ + A₂ + A₃) 0 := by
    have h0 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A₀)) A₀ 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const A₀ (0 : ℂ)
    have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A₁)) A₁ 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const A₁ (0 : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A₂)) A₂ 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const A₂ (0 : ℂ)
    have h3 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A₃)) A₃ 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const A₃ (0 : ℂ)
    have h0123 := ((h0.fun_mul h1).fun_mul h2).fun_mul h3
    simpa [f, NormedSpace.exp_zero, add_assoc] using h0123
  let g : ℂ → NormSymAlg ℂ A := fun z ↦ NormSymAlg.toNormSym ℂ (f z)
  have hg0 : g 0 = 1 := by
    apply NormSymAlg.ext
    simp [g, f, NormedSpace.exp_zero]
  let eTo : A →L[ℂ] NormSymAlg ℂ A :=
    { toFun := NormSymAlg.toNormSym ℂ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Isometry.continuous (Isometry.of_dist_eq fun _ _ ↦ rfl) }
  have hgD : HasDerivAt g (NormSymAlg.toNormSym ℂ (A₀ + A₁ + A₂ + A₃)) 0 :=
    eTo.hasFDerivAt.comp_hasDerivAt 0 hfD
  have hlim := JordanBanach.tendsto_unitalMulPow_div_exp (𝕜 := ℂ) (𝔽 := ℂ) g
    (NormSymAlg.toNormSym ℂ (A₀ + A₁ + A₂ + A₃)) hg0 hgD (t : ℂ)
  let eOf : NormSymAlg ℂ A →L[ℂ] A :=
    { toFun := NormSymAlg.ofNormSym
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Isometry.continuous (Isometry.of_dist_eq fun _ _ ↦ rfl) }
  have hofExp : ∀ M : A,
      NormSymAlg.ofNormSym (JordanBanach.exp ℂ (NormSymAlg.toNormSym ℂ M)) =
        NormedSpace.exp M := by
    intro M
    rw [JordanBanach.exp_def, NormedSpace.exp_eq_tsum ℂ]
    change eOf (∑' n, JordanBanach.expTerm ℂ (NormSymAlg.toNormSym ℂ M) n) = _
    rw [eOf.map_tsum (JordanBanach.summable_expTerm ℂ (NormSymAlg.toNormSym ℂ M))]
    congr 1
    funext n
    change NormSymAlg.ofNormSym (JordanBanach.expTerm ℂ (NormSymAlg.toNormSym ℂ M) n) = _
    rw [JordanBanach.expTerm_def, NormSymAlg.ofNormSym_smul, ofNormSym_unitalMulPow]
  have hlim' := (eOf.continuous.tendsto _).comp hlim
  have hrhs : eOf (JordanBanach.exp ℂ
      ((t : ℂ) • NormSymAlg.toNormSym ℂ (A₀ + A₁ + A₂ + A₃))) =
      NormedSpace.exp ((t : ℂ) • (A₀ + A₁ + A₂ + A₃)) :=
    hofExp ((t : ℂ) • (A₀ + A₁ + A₂ + A₃))
  rw [hrhs] at hlim'
  refine hlim'.congr fun k ↦ ?_
  have hk : ((t / (k : ℝ) : ℝ) : ℂ) = (t : ℂ) / (k : ℂ) := by push_cast; rfl
  change NormSymAlg.ofNormSym (unitalMulPow (g ((t : ℂ) / (k : ℂ))) k) = _
  simpa [g, f, hk] using ofNormSym_unitalMulPow (f ((t : ℂ) / (k : ℂ))) k

/-- Four-factor Lie–Trotter product formula for complex matrices. -/
theorem tendsto_lieTrotter_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ A₁ A₂ A₃ : Matrix ι ι ℂ) (t : ℝ) :
    Tendsto
      (fun k : ℕ ↦ (NormedSpace.exp (((t / k : ℝ) : ℂ) • A₀) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₁) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₂) *
        NormedSpace.exp (((t / k : ℝ) : ℂ) • A₃)) ^ k)
      atTop (𝓝 (NormedSpace.exp ((t : ℂ) • (A₀ + A₁ + A₂ + A₃)))) := by
  let toCLM : Matrix ι ι ℂ →ₐ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    { toFun := fun M ↦ (Matrix.toLin' M).toContinuousLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun M N ↦ by ext v i; simp [Matrix.toLin'_mul]
      map_zero' := by ext v i; simp
      map_add' := fun M N ↦ by ext v i; simp
      commutes' := fun c ↦ by ext v i; simp [Algebra.algebraMap_eq_smul_one] }
  let ofCLM : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun T ↦ Matrix.toLinAlgEquiv'.symm T.toLinearMap
      map_one' := by
        change Matrix.toLinAlgEquiv'.symm (1 : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1
        exact map_one _
      map_mul' := fun S T ↦ by
        change Matrix.toLinAlgEquiv'.symm (S.toLinearMap * T.toLinearMap) = _
        exact map_mul _ _ _
      map_zero' := by
        change Matrix.toLinAlgEquiv'.symm (0 : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 0
        exact map_zero _
      map_add' := fun S T ↦ by
        change Matrix.toLinAlgEquiv'.symm (S.toLinearMap + T.toLinearMap) = _
        exact map_add _ _ _
      commutes' := fun c ↦ by
        change Matrix.toLinAlgEquiv'.symm (algebraMap ℂ ((ι → ℂ) →ₗ[ℂ] (ι → ℂ)) c) = _
        exact AlgEquiv.commutes _ c }
  have hof_to : ∀ M : Matrix ι ι ℂ, ofCLM (toCLM M) = M := fun M ↦
    Matrix.toLinAlgEquiv'.symm_apply_apply M
  have hcont_of : Continuous ofCLM := ofCLM.toLinearMap.continuous_of_finiteDimensional
  let ofCLML : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] Matrix ι ι ℂ :=
    { toLinearMap := ofCLM.toLinearMap, cont := hcont_of }
  have hlim := (hcont_of.tendsto _).comp
    (tendsto_lieTrotter_four_banach (toCLM A₀) (toCLM A₁) (toCLM A₂) (toCLM A₃) t)
  have hmap_exp : ∀ M : Matrix ι ι ℂ, ofCLM (NormedSpace.exp (toCLM M)) = NormedSpace.exp M := by
    intro M
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    change ofCLML (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
    rw [ofCLML.map_tsum (summable_inv_fact_pow_banach (toCLM M))]
    congr 1
    funext n
    change ofCLM ((n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
    rw [map_smul, map_pow, hof_to]
  have hrhs : ofCLM (NormedSpace.exp ((t : ℂ) • (toCLM A₀ + toCLM A₁ + toCLM A₂ + toCLM A₃))) =
      NormedSpace.exp ((t : ℂ) • (A₀ + A₁ + A₂ + A₃)) := by
    rw [← map_add, ← map_add, ← map_add, ← map_smul, hmap_exp]
  rw [hrhs] at hlim
  refine hlim.congr fun k ↦ ?_
  simp only [Function.comp_apply, map_pow, map_mul, ← map_smul, hmap_exp]

private lemma hubbardH_eq (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ) :
    hubbardH (Γ := Γ) ε μ r s u = hubbardH0 ε μ r s + hubbardInt u := rfl

private lemma hubbardInt_eq (u : ℝ) :
    hubbardInt (Γ := Γ) u =
      (u : ℂ) • ∑ j : Γ, (numberMat (.up, j) - (2⁻¹ : ℂ) • 1) *
        (numberMat (.down, j) - (2⁻¹ : ℂ) • 1) := rfl

/-- Four-factor Lie–Trotter product formula for the Hubbard Boltzmann operator $e^{-\beta H}$. -/
theorem tendsto_lieTrotter_hubbard (ε : Matrix Γ Γ ℝ) (μ r s u w₁ w₂ w₃ ε₁ ε₂ ε₃ β : ℝ)
    (hw : w₁ + w₂ + w₃ = 1) (h1 : ε₁ ^ 2 = 1) (h2 : ε₂ ^ 2 = 1) (h3 : ε₃ ^ 2 = 1) :
    Tendsto
      (fun k : ℕ ↦
        (NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH0 ε μ r s) *
          NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH1 u w₁ ε₁) *
          NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH2 u w₂ ε₂) *
          NormedSpace.exp (-((β / k : ℝ) : ℂ) • hubbardH3 u w₃ ε₃)) ^ k *
        Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
          (Fintype.card Γ : ℝ) : ℝ) : ℂ)) • (1 : FockMat Γ))
      atTop (𝓝 (NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u))) := by
  have hlt := tendsto_lieTrotter_four (hubbardH0 (Γ := Γ) ε μ r s)
    (hubbardH1 u w₁ ε₁) (hubbardH2 u w₂ ε₂) (hubbardH3 u w₃ ε₃) (-β)
  have hmul := hlt.mul_const
    (Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
      (Fintype.card Γ : ℝ) : ℝ) : ℂ)) • (1 : FockMat Γ))
  have htarget : NormedSpace.exp (((-β : ℝ) : ℂ) •
      (hubbardH0 (Γ := Γ) ε μ r s + hubbardH1 u w₁ ε₁ + hubbardH2 u w₂ ε₂ + hubbardH3 u w₃ ε₃)) *
      (Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
        (Fintype.card Γ : ℝ) : ℝ) : ℂ)) • (1 : FockMat Γ)) =
      NormedSpace.exp (-(β : ℂ) • hubbardH ε μ r s u) := by
    have hscalar : Complex.exp (-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
        (Fintype.card Γ : ℝ) : ℝ) : ℂ)) • (1 : FockMat Γ) =
        NormedSpace.exp ((-((β * (u / 4) * (w₁ * ε₁ + w₂ * ε₂ + w₃ * ε₃) *
          (Fintype.card Γ : ℝ) : ℝ) : ℂ)) • (1 : FockMat Γ)) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
        Matrix.exp_diagonal]
      ext a b
      by_cases hab : a = b <;> simp [hab, Pi.exp_def, Complex.exp_eq_exp_ℂ]
    rw [hscalar, ← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy])]
    congr 1
    rw [hubbardH_eq, hubbardInt_eq_H1_add_H2_add_H3 u w₁ w₂ w₃ ε₁ ε₂ ε₃ hw h1 h2 h3]
    push_cast
    simp only [smul_add, neg_smul, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [htarget] at hmul
  refine hmul.congr fun k ↦ ?_
  simp [neg_div]

/-- Eigenvalue of the atomistic interaction $H_{\mathrm{int}}$ on occupation basis state `s`. -/
noncomputable def atomisticEig (u : ℝ) (s : Finset (SpinSite Γ)) : ℂ :=
  (u / 4 : ℂ) * ∑ j : Γ, if ((.up, j) ∈ s ↔ (.down, j) ∈ s) then (1 : ℂ) else -1

theorem hubbardInt_eq_diagonal (u : ℝ) :
    hubbardInt (Γ := Γ) u = Matrix.diagonal (atomisticEig u) := by
  ext s t
  rw [hubbardInt_eq, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, numberMat_eq_diagonal, smul_eq_mul, atomisticEig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hsum : ∑ x : Finset (SpinSite Γ),
        ((if s = x then (if (.up, j) ∈ s then (1 : ℂ) else 0) else 0) -
          2⁻¹ * if s = x then 1 else 0) *
        ((if x = s then (if (.down, j) ∈ x then (1 : ℂ) else 0) else 0) -
          2⁻¹ * if x = s then 1 else 0) =
        ((if (.up, j) ∈ s then (1 : ℂ) else 0) - 2⁻¹) *
        ((if (.down, j) ∈ s then (1 : ℂ) else 0) - 2⁻¹) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs; simp [hbs, hbs.symm]
      · intro h; exact absurd (Finset.mem_univ s) h
    rw [hsum]
    by_cases h1 : (.up, j) ∈ s <;> by_cases h2 : (.down, j) ∈ s <;> simp [h1, h2] <;> ring
  · simp only [hst, ↓reduceIte, smul_eq_mul, mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [numberMat_eq_diagonal, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hsk : s = k
    · subst hsk; simp [hst]
    · simp [hsk]

/-- Exact grand canonical partition function in the atomistic limit ($\varepsilon = 0$,
$\mu = r = s = 0$):
$\mathrm{Tr}_{\mathcal{F}}(e^{-\beta H_{\mathrm{int}}}) = (4 \cosh(\beta u / 4))^{|\Gamma|}$.
-/
theorem atomistic_partition_eq (β u : ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • hubbardInt (Γ := Γ) u)) =
      (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ Fintype.card Γ := by
  classical
  rw [hubbardInt_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Matrix.trace_diagonal]
  have hexp : ∀ s : Finset (SpinSite Γ),
      NormedSpace.exp ((-(β : ℂ) • atomisticEig u) s) =
      ∏ j : Γ, Complex.exp (-(β * u / 4 : ℂ) *
        if ((.up, j) ∈ s ↔ (.down, j) ∈ s) then (1 : ℂ) else -1) := fun s ↦ by
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_sum, atomisticEig]
    congr 1
    rw [← Finset.mul_sum]
    ring
  simp only [Pi.exp_def, hexp]
  let e : (Γ → Bool × Bool) ≃ Finset (SpinSite Γ) :=
    { toFun := fun f ↦ Finset.univ.filter fun p ↦ match p.1 with
        | .up => (f p.2).1
        | .down => (f p.2).2
      invFun := fun s j ↦ (decide ((.up, j) ∈ s), decide ((.down, j) ∈ s))
      left_inv := fun f ↦ by ext j <;> simp
      right_inv := fun s ↦ by ext ⟨σ, j⟩; cases σ <;> simp }
  rw [← Fintype.sum_equiv e
      (fun f ↦ ∏ j : Γ, Complex.exp (-(β * u / 4 : ℂ) *
        if ((f j).1 = (f j).2) then (1 : ℂ) else -1))
      (fun s ↦ ∏ j : Γ, Complex.exp (-(β * u / 4 : ℂ) *
        if ((.up, j) ∈ s ↔ (.down, j) ∈ s) then (1 : ℂ) else -1))
      (fun f ↦ by refine Finset.prod_congr rfl fun j _ ↦ ?_; simp [e])]
  rw [← Fintype.prod_sum (fun (_ : Γ) (p : Bool × Bool) ↦
      Complex.exp (-(β * u / 4 : ℂ) * if p.1 = p.2 then (1 : ℂ) else -1)),
    Finset.prod_const, Finset.card_univ]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false,
    Bool.false_eq_true, mul_one, mul_neg, neg_neg, Complex.cosh]
  push_cast
  ring

/-- Exact grand canonical energy per site in the atomistic limit ($\varepsilon = 0$,
$\mu = r = s = 0$):
$\langle H_{\mathrm{int}} \rangle_\beta / |\Gamma| = -\frac{u}{4}\tanh(\beta u / 4) =
-\frac{|u|}{4}\tanh(\beta |u| / 4)$. -/
theorem atomistic_energy_per_site [Nonempty Γ] (β u : ℝ) :
    grandCanonicalExpect (Γ := Γ) β (hubbardInt u) (hubbardInt u) / (Fintype.card Γ : ℂ) =
      ((-(u / 4) * Real.tanh (β * u / 4) : ℝ) : ℂ) ∧
    (-(u / 4) * Real.tanh (β * u / 4)) = -(|u| / 4) * Real.tanh (β * |u| / 4) := by
  refine ⟨?_, ?_⟩
  · have hpart := atomistic_partition_eq (Γ := Γ) β u
    have hcosh_ne : Complex.cosh (((β * u / 4 : ℝ) : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hcard_ne : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnum : Matrix.trace (hubbardInt (Γ := Γ) u *
        NormedSpace.exp (-(β : ℂ) • hubbardInt (Γ := Γ) u)) =
        -(Fintype.card Γ : ℂ) * (u / 4 : ℂ) * (4 * Complex.sinh (((β * u / 4 : ℝ) : ℂ))) *
          (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ (Fintype.card Γ - 1) := by
      have hderiv_lhs : HasDerivAt
          (fun b : ℝ ↦ Matrix.trace (NormedSpace.exp (-(b : ℂ) • hubbardInt (Γ := Γ) u)))
          (-Matrix.trace (hubbardInt (Γ := Γ) u *
            NormedSpace.exp (-(β : ℂ) • hubbardInt (Γ := Γ) u))) β := by
        have hfn : (fun b : ℝ ↦ Matrix.trace (NormedSpace.exp (-(b : ℂ) • hubbardInt (Γ := Γ) u))) =
            fun b : ℝ ↦ ∑ s : Finset (SpinSite Γ), Complex.exp (-(b : ℂ) * atomisticEig u s) := by
          ext b
          rw [hubbardInt_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
            Matrix.trace_diagonal]
          simp [Complex.exp_eq_exp_ℂ]
        have hval : -Matrix.trace (hubbardInt (Γ := Γ) u *
              NormedSpace.exp (-(β : ℂ) • hubbardInt (Γ := Γ) u)) =
            ∑ s : Finset (SpinSite Γ),
              Complex.exp (-(β : ℂ) * atomisticEig u s) * (-atomisticEig u s) := by
          rw [hubbardInt_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
            Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Pi.exp_def, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
          ring
        rw [hfn, hval]
        refine HasDerivAt.fun_sum fun s _ ↦ ?_
        have hlin : HasDerivAt (fun b : ℝ ↦ -(b : ℂ) * atomisticEig u s)
            (-atomisticEig u s) β := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := β)).neg).mul_const (atomisticEig u s)
        exact hlin.cexp
      have hderiv_rhs : HasDerivAt
          (fun b : ℝ ↦ (4 * Complex.cosh (((b * u / 4 : ℝ) : ℂ))) ^ Fintype.card Γ)
          ((Fintype.card Γ : ℂ) *
            (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ (Fintype.card Γ - 1) *
            (4 * Complex.sinh (((β * u / 4 : ℝ) : ℂ)) * (u / 4 : ℂ))) β := by
        have harg : HasDerivAt (fun b : ℝ ↦ ((b : ℂ) * (u : ℂ) / 4)) (u / 4 : ℂ) β := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := β)).mul_const (u : ℂ)).div_const 4
        have harg' : HasDerivAt (fun b : ℝ ↦ (((b * u / 4 : ℝ) : ℂ))) (u / 4 : ℂ) β := by
          convert harg using 1; ext b; push_cast; rfl
        have hch : HasDerivAt (fun b : ℝ ↦ 4 * Complex.cosh (((b * u / 4 : ℝ) : ℂ)))
            (4 * (Complex.sinh (((β * u / 4 : ℝ) : ℂ)) * (u / 4 : ℂ))) β := by
          have := (Complex.hasDerivAt_cosh _).comp β harg'
          simpa [mul_assoc] using this.const_mul (4 : ℂ)
        have hpow := hch.pow (Fintype.card Γ)
        convert hpow using 1
        ring
      have heq_fn : (fun b : ℝ ↦ Matrix.trace (NormedSpace.exp (-(b : ℂ) •
          hubbardInt (Γ := Γ) u))) =
          (fun b : ℝ ↦ (4 * Complex.cosh (((b * u / 4 : ℝ) : ℂ))) ^ Fintype.card Γ) :=
        funext fun b ↦ atomistic_partition_eq b u
      rw [heq_fn] at hderiv_lhs
      have heq := hderiv_lhs.unique hderiv_rhs
      have hsol := neg_eq_iff_eq_neg.mp heq
      rw [hsol]
      ring
    rw [grandCanonicalExpect, hnum, hpart]
    have hpow_split : (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ Fintype.card Γ =
        (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ (Fintype.card Γ - 1) *
        (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt Fintype.card_pos), pow_succ]
    rw [hpow_split, Real.tanh_eq_sinh_div_cosh]
    have hpow_ne : (4 * Complex.cosh (((β * u / 4 : ℝ) : ℂ))) ^ (Fintype.card Γ - 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) hcosh_ne)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sinh,
      Complex.ofReal_cosh, Complex.ofReal_ofNat]
    push_cast at hcosh_ne hpow_ne ⊢
    rw [mul_comm (β : ℂ) (u : ℂ)] at hcosh_ne hpow_ne ⊢
    field_simp [hcard_ne, hcosh_ne, hpow_ne]
  · rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, show β * (-u) / 4 = -(β * u / 4) by ring, Real.tanh_neg]
      ring

end ThermodynamicsAndAtomistic

section ExactDiagonalization

/-- Canonical $N$-particle Fock-sector submatrix $H_N$ obtained by restricting `M : FockMat Γ` to
occupation-number basis states of cardinality `N`. -/
def fockSectorBlock {Γ : Type*} (M : FockMat Γ) (N : ℕ) :
    Matrix {s : Finset (SpinSite Γ) // s.card = N}
      {s : Finset (SpinSite Γ) // s.card = N} ℂ :=
  fun s t ↦ M s.1 t.1

private def fockSectorEquiv (Γ : Type*) [Fintype Γ] :
    Finset (SpinSite Γ) ≃
      Σ N : Fin (2 * Fintype.card Γ + 1), {s : Finset (SpinSite Γ) // s.card = N.1} where
  toFun s :=
    ⟨⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (by
      simp [Fintype.card_prod, Spin.card]))⟩, ⟨s, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨N, hN⟩, ⟨s, hs⟩⟩
    dsimp only at hs
    cases hs
    rfl

/-- Restriction of any Hermitian Fock-space operator to the $N$-particle sector is Hermitian. -/
theorem fockSectorBlock_isHermitian {Γ : Type*} (M : FockMat Γ) (hM : M.IsHermitian) (N : ℕ) :
    (fockSectorBlock M N).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, fockSectorBlock]
  exact congr_fun (congr_fun hM.eq s.1) t.1

/-- For zero pairing ($r = 0$) and symmetric hopping ($\varepsilon^T = \varepsilon$), each
canonical $N$-particle Hubbard block $H_N$ is Hermitian. -/
theorem hubbardSectorBlock_isHermitian {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ s u : ℝ) (N : ℕ) :
    (fockSectorBlock (hubbardH ε μ 0 s u) N).IsHermitian :=
  fockSectorBlock_isHermitian _ (hubbardH_r_zero_isHermitian hε μ s u) N

/-- Multiplication of particle-number-preserving Fock operators preserves block-diagonality and
commutes with `fockSectorBlock`. -/
theorem fockSectorBlock_mul_of_diagBlocks {Γ : Type*} [Fintype Γ] {M K : FockMat Γ}
    (hM : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → M a b = 0)
    (hK : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → K a b = 0) :
    (∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → (M * K) a b = 0) ∧
    (∀ N : ℕ, fockSectorBlock (M * K) N = fockSectorBlock M N * fockSectorBlock K N) := by
  refine ⟨fun a b hab ↦ ?_, fun N ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hax : a.card = x.card
    · rw [hK x b (hax ▸ hab), mul_zero]
    · rw [hM a x hax, zero_mul]
  · ext s t
    change (M * K) s.1 t.1 =
      ∑ x : {x : Finset (SpinSite Γ) // x.card = N}, M s.1 x.1 * K x.1 t.1
    rw [Matrix.mul_apply, Fintype.sum_equiv (fockSectorEquiv Γ)
      (fun x ↦ M s.1 x * K x t.1)
      (fun p ↦ M s.1 p.2.1 * K p.2.1 t.1)
      (fun _ ↦ rfl), Fintype.sum_sigma]
    have hN : N < 2 * Fintype.card Γ + 1 :=
      Nat.lt_succ_of_le (s.2 ▸ s.1.card_le_univ.trans_eq (by
        simp [Fintype.card_prod, Spin.card]))
    rw [Finset.sum_eq_single ⟨N, hN⟩]
    · intro k _ hkN
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : s.1.card ≠ x.1.card := by
        rw [s.2, x.2]
        exact fun h ↦ hkN (Fin.ext h.symm)
      rw [hM s.1 x.1 hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨N, hN⟩ : Fin (2 * Fintype.card Γ + 1))) hmem

/-- Powers of a particle-number-preserving Fock operator remain sector-diagonal and agree
blockwise with `(fockSectorBlock H N) ^ n`. -/
theorem fockSectorBlock_pow_of_diagBlocks {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (H : FockMat Γ)
    (hH : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → H a b = 0) :
    ∀ n : ℕ, (∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → (H ^ n) a b = 0) ∧
      (∀ N : ℕ, fockSectorBlock (H ^ n) N = (fockSectorBlock H N) ^ n)
  | 0 => by
    refine ⟨fun a b hab ↦ ?_, fun N ↦ ?_⟩
    · simp only [pow_zero]
      exact Matrix.one_apply_ne (fun h ↦ hab (congrArg Finset.card h))
    · ext s t
      simp only [pow_zero, fockSectorBlock, Matrix.one_apply, Subtype.ext_iff]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := fockSectorBlock_pow_of_diagBlocks H hH n
    obtain ⟨hm1, hm2⟩ := fockSectorBlock_mul_of_diagBlocks ih1 hH
    refine ⟨fun a b hab ↦ ?_, fun N ↦ ?_⟩
    · simpa only [pow_succ] using hm1 a b hab
    · simp only [pow_succ, hm2 N, ih2 N]

private lemma matrix_exp_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    NormedSpace.exp M = ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • M ^ n ∧
    Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • M ^ n) := by
  let toCLM : Matrix ι ι ℂ →ₐ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    { toFun := fun X ↦ (Matrix.toLin' X).toContinuousLinearMap
      map_one' := by ext v i; simp
      map_mul' := fun X Y ↦ by ext v i; simp [Matrix.toLin'_mul]
      map_zero' := by ext v i; simp
      map_add' := fun X Y ↦ by ext v i; simp
      commutes' := fun c ↦ by ext v i; simp [Algebra.algebraMap_eq_smul_one] }
  let ofCLM : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun T ↦ Matrix.toLinAlgEquiv'.symm T.toLinearMap
      map_one' := by
        change Matrix.toLinAlgEquiv'.symm (1 : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1
        exact map_one _
      map_mul' := fun S T ↦ by
        change Matrix.toLinAlgEquiv'.symm (S.toLinearMap * T.toLinearMap) = _
        exact map_mul _ _ _
      map_zero' := by
        change Matrix.toLinAlgEquiv'.symm (0 : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 0
        exact map_zero _
      map_add' := fun S T ↦ by
        change Matrix.toLinAlgEquiv'.symm (S.toLinearMap + T.toLinearMap) = _
        exact map_add _ _ _
      commutes' := fun c ↦ by
        change Matrix.toLinAlgEquiv'.symm (algebraMap ℂ ((ι → ℂ) →ₗ[ℂ] (ι → ℂ)) c) = _
        exact AlgEquiv.commutes _ c }
  have hof_to : ∀ X : Matrix ι ι ℂ, ofCLM (toCLM X) = X := fun X ↦
    Matrix.toLinAlgEquiv'.symm_apply_apply X
  let ofCLML : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] Matrix ι ι ℂ :=
    { toLinearMap := ofCLM.toLinearMap
      cont := ofCLM.toLinearMap.continuous_of_finiteDimensional }
  have hs := summable_inv_fact_pow_banach (toCLM M)
  have hmap : ofCLM (NormedSpace.exp (toCLM M)) = NormedSpace.exp M := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    change ofCLML (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
    rw [ofCLML.map_tsum hs]
    refine tsum_congr fun n ↦ ?_
    change ofCLM ((n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
    rw [map_smul, map_pow, hof_to]
  have hs' : Summable (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • M ^ n) := by
    refine (hs.map ofCLML.toLinearMap.toAddMonoidHom ofCLML.continuous).congr fun n ↦ ?_
    change ofCLM ((n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
    rw [map_smul, map_pow, hof_to]
  refine ⟨?_, hs'⟩
  rw [← hmap, NormedSpace.exp_eq_tsum ℂ]
  change ofCLML (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
  rw [ofCLML.map_tsum hs]
  refine tsum_congr fun n ↦ ?_
  change ofCLM ((n.factorial : ℂ)⁻¹ • (toCLM M) ^ n) = _
  rw [map_smul, map_pow, hof_to]

/-- Exponential of a particle-number-preserving Fock operator decomposes blockwise over canonical
$N$-particle sectors. -/
theorem fockSectorBlock_exp_of_diagBlocks {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (H : FockMat Γ)
    (hH : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → H a b = 0) (z : ℂ) :
    (∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → (NormedSpace.exp (z • H)) a b = 0) ∧
    (∀ N : ℕ, fockSectorBlock (NormedSpace.exp (z • H)) N =
      NormedSpace.exp (z • fockSectorBlock H N)) := by
  have hzH : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → (z • H) a b = 0 := fun a b hab ↦ by
    rw [Matrix.smul_apply, hH a b hab, smul_zero]
  obtain ⟨hexp, hs⟩ := matrix_exp_eq_tsum (z • H)
  refine ⟨fun a b hab ↦ ?_, fun N ↦ ?_⟩
  · let entryCLM : FockMat Γ →L[ℂ] ℂ :=
      { toFun := fun M ↦ M a b
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply b).comp (continuous_apply a) }
    change entryCLM (NormedSpace.exp (z • H)) = 0
    rw [hexp, entryCLM.map_tsum hs]
    have hzero : (fun n : ℕ ↦ entryCLM ((n.factorial : ℂ)⁻¹ • (z • H) ^ n)) = fun _ ↦ 0 := by
      funext n
      change ((n.factorial : ℂ)⁻¹ • (z • H) ^ n) a b = 0
      rw [Matrix.smul_apply, (fockSectorBlock_pow_of_diagBlocks (z • H) hzH n).1 a b hab, smul_zero]
    rw [hzero, tsum_zero]
  · let sectorCLM : FockMat Γ →L[ℂ]
        Matrix {s : Finset (SpinSite Γ) // s.card = N}
          {s : Finset (SpinSite Γ) // s.card = N} ℂ :=
      { toFun := fun M ↦ fockSectorBlock M N
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun s ↦ continuous_pi fun t ↦
          (continuous_apply t.1).comp (continuous_apply s.1) }
    change sectorCLM (NormedSpace.exp (z • H)) = NormedSpace.exp (z • fockSectorBlock H N)
    rw [hexp, sectorCLM.map_tsum hs, (matrix_exp_eq_tsum (z • fockSectorBlock H N)).1]
    refine tsum_congr fun n ↦ ?_
    change fockSectorBlock ((n.factorial : ℂ)⁻¹ • (z • H) ^ n) N = _
    have hpow := (fockSectorBlock_pow_of_diagBlocks (z • H) hzH n).2 N
    have hsm : fockSectorBlock (z • H) N = z • fockSectorBlock H N := rfl
    change (n.factorial : ℂ)⁻¹ • fockSectorBlock ((z • H) ^ n) N = _
    rw [hpow, hsm]

private lemma trace_hermitian_exp_and_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (β : ℝ) :
    Matrix.trace (NormedSpace.exp (-(β : ℂ) • A)) =
      ∑ i : ι, Complex.exp (-(β : ℂ) * (hA.eigenvalues i : ℂ)) ∧
    Matrix.trace (A * NormedSpace.exp (-(β : ℂ) • A)) =
      ∑ i : ι, (hA.eigenvalues i : ℂ) * Complex.exp (-(β : ℂ) * (hA.eigenvalues i : ℂ)) := by
  let U : (Matrix ι ι ℂ)ˣ :=
    ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), (star hA.eigenvectorUnitary : Matrix ι ι ℂ),
      Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hspec : A = (U : Matrix ι ι ℂ) * D * (↑(U⁻¹) : Matrix ι ι ℂ) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hsmul : -(β : ℂ) • A = (U : Matrix ι ι ℂ) * (-(β : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ) := by
    rw [hspec, ← smul_mul_assoc, ← mul_smul_comm]
  have hexp : NormedSpace.exp (-(β : ℂ) • A) =
      (U : Matrix ι ι ℂ) * NormedSpace.exp (-(β : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ) := by
    rw [hsmul]
    simpa using Matrix.exp_units_conj' U⁻¹ (-(β : ℂ) • D)
  have hexpD : NormedSpace.exp (-(β : ℂ) • D) =
      Matrix.diagonal fun i ↦ Complex.exp (-(β : ℂ) * (hA.eigenvalues i : ℂ)) := by
    dsimp only [D]
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    ext a b
    by_cases hab : a = b <;> simp [hab, Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hmul : A * NormedSpace.exp (-(β : ℂ) • A) =
      (U : Matrix ι ι ℂ) * (D * NormedSpace.exp (-(β : ℂ) • D)) * (↑(U⁻¹) : Matrix ι ι ℂ) := by
    rw [hexp]
    conv_lhs => rw [hspec]
    calc (U : Matrix ι ι ℂ) * D * (↑(U⁻¹) : Matrix ι ι ℂ) *
          ((U : Matrix ι ι ℂ) * NormedSpace.exp (-(β : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ))
        = (U : Matrix ι ι ℂ) * D * ((↑(U⁻¹) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)) *
            NormedSpace.exp (-(β : ℂ) • D) * (↑(U⁻¹) : Matrix ι ι ℂ) := by
          simp only [mul_assoc]
      _ = (U : Matrix ι ι ℂ) * (D * NormedSpace.exp (-(β : ℂ) • D)) *
            (↑(U⁻¹) : Matrix ι ι ℂ) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          simp only [mul_assoc]
  have htr_conj : ∀ X : Matrix ι ι ℂ,
      Matrix.trace ((U : Matrix ι ι ℂ) * X * (↑(U⁻¹) : Matrix ι ι ℂ)) = Matrix.trace X := fun X ↦ by
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hexp, htr_conj, hexpD, Matrix.trace_diagonal]
  · rw [hmul, htr_conj, hexpD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- Canonical number-sector spectral decomposition and exact-diagonalization expectation formula
$\langle H \rangle_\beta = \langle H \rangle_\beta^{\mathrm{ED}}$ for $r = 0$ and real symmetric
hopping $\varepsilon^T = \varepsilon$. -/
theorem grandCanonicalExpect_exactDiag {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (μ s u β : ℝ) :
    let H := hubbardH (Γ := Γ) ε μ 0 s u
    let hH_N := fun N : ℕ ↦ hubbardSectorBlock_isHermitian (Γ := Γ) hε μ s u N
    grandCanonicalExpect (Γ := Γ) β H H =
      (∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        ∑ i : {x : Finset (SpinSite Γ) // x.card = N},
          ((hH_N N).eigenvalues i : ℂ) *
            Complex.exp (-(β : ℂ) * ((hH_N N).eigenvalues i : ℂ))) /
      (∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        ∑ i : {x : Finset (SpinSite Γ) // x.card = N},
          Complex.exp (-(β : ℂ) * ((hH_N N).eigenvalues i : ℂ))) := by
  intro H hH_N
  let H_N := fun N : ℕ ↦ fockSectorBlock H N
  have hdiag : ∀ a b : Finset (SpinSite Γ), a.card ≠ b.card → H a b = 0 := fun _ _ hne ↦
    hubbardH_r_zero_card_eq hε μ s u hne
  have hexp := fockSectorBlock_exp_of_diagBlocks H hdiag (-(β : ℂ))
  have hsum_part : Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)) =
      ∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        Matrix.trace (NormedSpace.exp (-(β : ℂ) • H_N N)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_equiv (fockSectorEquiv Γ)
      (fun x ↦ NormedSpace.exp (-(β : ℂ) • H) x x)
      (fun p ↦ (NormedSpace.exp (-(β : ℂ) • H_N p.1.1)) p.2 p.2)
      (fun x ↦ by
        change (NormedSpace.exp (-(β : ℂ) • H)) x x =
          (NormedSpace.exp (-(β : ℂ) • H_N x.card)) ⟨x, rfl⟩ ⟨x, rfl⟩
        rw [← hexp.2 x.card]; rfl),
      Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun N ↦ ∑ x,
        (NormedSpace.exp (-(β : ℂ) • H_N N)) x x) (2 * Fintype.card Γ + 1)]
  have hsum_num : Matrix.trace (H * NormedSpace.exp (-(β : ℂ) • H)) =
      ∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        Matrix.trace (H_N N * NormedSpace.exp (-(β : ℂ) • H_N N)) := by
    have hmul_N : ∀ N : ℕ, fockSectorBlock (H * NormedSpace.exp (-(β : ℂ) • H)) N =
        H_N N * NormedSpace.exp (-(β : ℂ) • H_N N) := fun N ↦ by
      rw [(fockSectorBlock_mul_of_diagBlocks hdiag hexp.1).2 N, hexp.2 N]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_equiv (fockSectorEquiv Γ)
      (fun x ↦ (H * NormedSpace.exp (-(β : ℂ) • H)) x x)
      (fun p ↦ (H_N p.1.1 * NormedSpace.exp (-(β : ℂ) • H_N p.1.1)) p.2 p.2)
      (fun x ↦ by
        change (H * NormedSpace.exp (-(β : ℂ) • H)) x x =
          (H_N x.card * NormedSpace.exp (-(β : ℂ) • H_N x.card)) ⟨x, rfl⟩ ⟨x, rfl⟩
        rw [← hmul_N x.card]; rfl),
      Fintype.sum_sigma, Fin.sum_univ_eq_sum_range (fun N ↦ ∑ x,
        (H_N N * NormedSpace.exp (-(β : ℂ) • H_N N)) x x) (2 * Fintype.card Γ + 1)]
  rw [grandCanonicalExpect, hsum_num, hsum_part]
  congr 1
  · refine Finset.sum_congr rfl fun N _ ↦ ?_
    exact (trace_hermitian_exp_and_mul_exp (hH_N N) β).2
  · refine Finset.sum_congr rfl fun N _ ↦ ?_
    exact (trace_hermitian_exp_and_mul_exp (hH_N N) β).1

/-- Exact-diagonalization formula at half-filling ($\mu = r = s = 0$, $\mathrm{Tr}(\varepsilon) =
0$), explicitly matching the particle-number Hamiltonian decomposition of
`hubbardH_halfFilling_eq`. -/
theorem grandCanonicalExpect_exactDiag_halfFilling {Γ : Type*} [Fintype Γ] [LinearOrder Γ]
    {ε : Matrix Γ Γ ℝ} (hε : εᵀ = ε) (htr : Matrix.trace ε = 0) (u β : ℝ) :
    let H := hubbardH (Γ := Γ) ε 0 0 0 u
    let hH_N := fun N : ℕ ↦ hubbardSectorBlock_isHermitian (Γ := Γ) hε 0 0 u N
    H = (∑ i : Γ, ∑ j : Γ, (ε i j : ℂ) •
          (createMat (.up, i) * annihilMat (.up, j) +
            createMat (.down, i) * annihilMat (.down, j))) +
        (u : ℂ) • (∑ j : Γ, numberMat (.up, j) * numberMat (.down, j)) -
        (u / 2 : ℂ) • (∑ j : Γ, (numberMat (.up, j) + numberMat (.down, j))) +
        ((u / 4 * (Fintype.card Γ : ℝ) : ℝ) : ℂ) • (1 : FockMat Γ) ∧
    grandCanonicalExpect (Γ := Γ) β H H =
      (∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        ∑ i : {x : Finset (SpinSite Γ) // x.card = N},
          ((hH_N N).eigenvalues i : ℂ) *
            Complex.exp (-(β : ℂ) * ((hH_N N).eigenvalues i : ℂ))) /
      (∑ N ∈ Finset.range (2 * Fintype.card Γ + 1),
        ∑ i : {x : Finset (SpinSite Γ) // x.card = N},
          Complex.exp (-(β : ℂ) * ((hH_N N).eigenvalues i : ℂ))) :=
  ⟨hubbardH_halfFilling_eq hε htr u, grandCanonicalExpect_exactDiag hε 0 0 u β⟩

end ExactDiagonalization

end Papers.arxiv_2511_13581
