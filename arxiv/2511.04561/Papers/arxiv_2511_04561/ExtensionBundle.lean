module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.CurveBlowups
public import Papers.arxiv_2511_04561.RationalCalculus

import all Papers.arxiv_2511_04561.CurveBlowups
import Mathlib.Tactic.LinearCombination

/-!
# Extension of the Line Bundle `𝒪_{M̃}(D)`, Compactification `X`, and Theorem B (`Section 4.4`)

Formalization of Section 4.4 (`Extension of the line bundle`, lines 1400–1486) and Introduction
Theorem B (`\label{thm:B}`, lines 271–275) of Mattia Morbello's paper `arXiv:2511.04561`, under
standard Lean axioms:

1. **Extension divisor `D` and Proposition 4.21 (`main.tex` lines 1410–1438):** defines
   `picMtDivRaw = -B₀¹ + 2 Q^∞ + 2 B_∞^∞ + A_∞` and
   `picMtExtDiv = A₀ + 2 Q¹ + 2 B₀¹ - B_∞⁰ - B_∞^∞`, proves `picMtDivRaw = picMtExtDiv` via
   `picMTilde_linear_equivalences`, and verifies `D · A₀ = D · B₀¹ = D · B_∞⁰ = D · B_∞^∞ = 1`.
2. **Trivializing coordinates, cocycles, and orders of `p̂ = 1` (`main.tex` lines 1405–1418,
   1458–1465):** defines `coordP0`, `coordP1Ext`, `coordPInfExt`, `coordPInfQ`, `coordP10`,
   `coordP0RT`, `coordPInfST`, `coordP1ExtT`, proves all transition ratios and blowup cocycles,
   and verifies the exact local orders of `p̂ = 1` across all 8 boundary components (`picMtDivRaw`).
3. **Global 3-chart Čech cocycle and total space `ExtLineBundle` of `𝒪_{M̃}(D)`:** constructs the
   3-chart open cover `{c0, c1, c10}` of `BlowupMTilde`, proves coverage and the Čech 1-cocycle
   condition `g_{ij} g_{jk} = g_{ik}`, glues `ExtLineBundle` over `M̃`, and embeds `M × ℂ` via
   `openTrivialBundleEmbed`.
4. **Triviality over `Q⁰, Q¹, Q^∞, A_∞` and Proposition 4.22 (`main.tex` lines 1440–1466):** proves
   `D · Q⁰ = D · Q¹ = D · Q^∞ = D · A_∞ = 0`, verifies the exact summands of `D_raw · Q¹`, builds
   explicit global trivializations of `ExtLineBundle` over `mtQ0`, `mtQ1`, `mtQInf`, `mtAInf`, and
   constructs the special sections `P⁰ = 0, +κ₀` on `𝒬⁰` and `P¹ = 0, -1` on `𝒬¹`.
5. **Compactified 3-fold `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` and Proposition 4.24 (`main.tex` lines 1469–1485):**
   constructs `CompactThreefoldX` with disjoint sections `zeroSectionX` (`S_0 = M̃`) and
   `infinitySectionX` (`S_∞ = 𝒲`), proves `𝒜_∞ ≃ P1Point × P1Point` (matching `hirzebruchZero ℂ`),
   models `Pic(X) ≅ Pic(M̃) × ℤ` with adjunction `K_X|_{S_0} = K_{M̃} - S_0|_{S_0}`, proves
   `(K_X · A_∞)_X = 0`, `(𝒜_∞ · A_∞)_X = -2 = -2 - (A_∞)²_{𝒜_∞}`, and unique discrepancy `α = 0`.
6. **Introduction Theorem B (`\label{thm:B}`, lines 271–275):** `intro_theorem_B`.

## Formalization notes

- `main.tex` line 1428: prints `A_∞ = A₀ + B₀⁰ - B_∞⁰ - B_∞^∞` (`B₀⁰` typo for `B₀¹`), immediately
  self-corrected in line 1435 (`picMtAInf_eq_linEquiv`).
- `main.tex` line 1449: prints `(D · Q¹) = -2 + 0 + 0 + 2 = 0`; the exact summands of
  `(-B₀¹ + 2 Q^∞ + 2 B_∞^∞ + A_∞) · Q¹` are `-1 + 0 + 0 + 1 = 0` (`picMTildeForm_divRaw_Q1_terms`).
- `main.tex` line 1465: prints `P⁰ = -κ₀` for the second special section on `𝒬⁰`; with
  `P⁰ = -p̂ / (q - 1)²` (line 1459), substituting `q = 0` and `p̂ = -κ₀` gives `P⁰ = +κ₀`
  (`coordP0_at_zero_neg_kappa0`, `specialSectionQ0Kappa0`; cf. `boundaryP0_sign_counterexample` in
  `Symmetries.lean`).
- `main.tex` line 1479: drops the leading minus sign on `2(Q⁰ + A₀)` in `K_{M̃}`, printing
  `2(Q⁰ + A₀) - B₀¹ - B_∞⁰ + B_∞^∞` instead of `-2(Q⁰ + A₀) - B₀¹ - B_∞⁰ + B_∞^∞` (cf. line 936;
  verified in `picMTildeCanonical_ne_line1479_typo`).
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Section 1: Extension Divisor `D` and Proposition 4.21 (`main.tex` lines 1410–1438) -/

/-- Raw extension divisor `D_raw = -B₀¹ + 2 Q^∞ + 2 B_∞^∞ + A_∞` from the zeros and poles of the
global section `p̂ = 1` across the boundary of `M̃` (`main.tex` line 1417). -/
def picMtDivRaw : PicMTilde :=
  -picMtB01 + (2 : ℤ) • picMtQInf + (2 : ℤ) • picMtBInfInf + picMtAInf

theorem picMtDivRaw_def :
    picMtDivRaw = -picMtB01 + (2 : ℤ) • picMtQInf + (2 : ℤ) • picMtBInfInf + picMtAInf := by rfl

/-- Target extension divisor `D = A₀ + 2 Q¹ + 2 B₀¹ - B_∞⁰ - B_∞^∞` in `Pic(M̃)` (`main.tex`
lines 273, 1412). -/
def picMtExtDiv : PicMTilde :=
  picMtA0 + (2 : ℤ) • picMtQ1 + (2 : ℤ) • picMtB01 - picMtBInf0 - picMtBInfInf

theorem picMtExtDiv_def :
    picMtExtDiv =
      picMtA0 + (2 : ℤ) • picMtQ1 + (2 : ℤ) • picMtB01 - picMtBInf0 - picMtBInfInf := by rfl

/-- Linear equivalence `A_∞ = A₀ + B₀¹ - B_∞⁰ - B_∞^∞` in `Pic(M̃)` deduced from
`picMTilde_linear_equivalences` (correcting the `B₀⁰` typo for `B₀¹` in `main.tex` line 1428,
already self-corrected in line 1435). -/
theorem picMtAInf_eq_linEquiv :
    picMtAInf = picMtA0 + picMtB01 - picMtBInf0 - picMtBInfInf := by
  have h := picMTilde_linear_equivalences.1
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  exact h.symm

/-- Linear equivalence `Q⁰ = Q¹ + B₀¹ - B_∞⁰` in `Pic(M̃)` (`main.tex` line 1429). -/
theorem picMtQ0_eq_linEquiv : picMtQ0 = picMtQ1 + picMtB01 - picMtBInf0 := by
  rw [eq_sub_iff_add_eq]; exact picMTilde_linear_equivalences.2.1

/-- Linear equivalence `Q^∞ = Q¹ + B₀¹ - B_∞^∞` in `Pic(M̃)` (`main.tex` line 1430). -/
theorem picMtQInf_eq_linEquiv : picMtQInf = picMtQ1 + picMtB01 - picMtBInfInf := by
  rw [eq_sub_iff_add_eq]; exact picMTilde_linear_equivalences.2.2.symm

/-- **Proposition 4.21 (`main.tex` lines 1412–1437):** `picMtDivRaw = picMtExtDiv` in `Pic(M̃)`. -/
theorem picMtDivRaw_eq_picMtExtDiv : picMtDivRaw = picMtExtDiv := by
  rw [picMtDivRaw_def, picMtExtDiv_def, picMtQInf_eq_linEquiv, picMtAInf_eq_linEquiv]
  abel

theorem picMtExtDiv_coords : picMtExtDiv = (1, 2, -1, -1, -1) := by decide

theorem picMTildeForm_extDiv_A0 : picMTildeForm picMtExtDiv picMtA0 = 1 := by decide

theorem picMTildeForm_extDiv_B01 : picMTildeForm picMtExtDiv picMtB01 = 1 := by decide

theorem picMTildeForm_extDiv_BInf0 : picMTildeForm picMtExtDiv picMtBInf0 = 1 := by decide

theorem picMTildeForm_extDiv_BInfInf : picMTildeForm picMtExtDiv picMtBInfInf = 1 := by decide

/-! ### Section 2: Trivializing Vertical Coordinates, Cocycles, and Order of `p̂ = 1` -/

/-- Trivializing vertical coordinate `P⁰ = -p̂ / (q - 1)²` on `Q⁰` and `A₀ \ B₀¹` (line 1459). -/
def coordP0 (q pHat : ℂ) : ℂ := -pHat / (q - 1) ^ 2

theorem coordP0_def (q pHat : ℂ) : coordP0 q pHat = -pHat / (q - 1) ^ 2 := by rfl

/-- Trivializing vertical coordinate `P¹ = -p̂ / (q t)` on `Q¹` and `A_∞` (line 1459). -/
def coordP1Ext (t q pHat : ℂ) : ℂ := -pHat / (q * t)

theorem coordP1Ext_def (t q pHat : ℂ) : coordP1Ext t q pHat = -pHat / (q * t) := by rfl

/-- Trivializing vertical coordinate `P^∞ = -p̂ / (q - 1)²` in `q` (line 1459; named `coordPInfExt`
to avoid colliding with `coordPInf` in `BoundaryConnections`). -/
def coordPInfExt (q pHat : ℂ) : ℂ := -pHat / (q - 1) ^ 2

theorem coordPInfExt_def (q pHat : ℂ) : coordPInfExt q pHat = -pHat / (q - 1) ^ 2 := by rfl

/-- Trivializing vertical coordinate `P^∞ = -p̂ / (1 / Q - 1)²` in `Q = 1 / q` (line 1459). -/
def coordPInfQ (Q pHat : ℂ) : ℂ := -pHat / (1 / Q - 1) ^ 2

theorem coordPInfQ_def (Q pHat : ℂ) : coordPInfQ Q pHat = -pHat / (1 / Q - 1) ^ 2 := by rfl

/-- Trivializing vertical coordinate `P¹₀ = -p̂ / (q - 1)` at `A₀ ∩ B₀¹` (line 1460). -/
def coordP10 (q pHat : ℂ) : ℂ := -pHat / (q - 1)

theorem coordP10_def (q pHat : ℂ) : coordP10 q pHat = -pHat / (q - 1) := by rfl

/-- Blowup-chart coordinate `P⁰ = -p̂ / (R T - 1)²` near `B_∞⁰` (`q = R T`, `t = 1 / T`). -/
def coordP0RT (R T pHat : ℂ) : ℂ := -pHat / (R * T - 1) ^ 2

theorem coordP0RT_def (R T pHat : ℂ) : coordP0RT R T pHat = -pHat / (R * T - 1) ^ 2 := by rfl

/-- Blowup-chart coordinate `P^∞ = -p̂ / (1 / (S T) - 1)²` near `B_∞^∞` (`Q = S T`, `t = 1 / T`). -/
def coordPInfST (S T pHat : ℂ) : ℂ := -pHat / (1 / (S * T) - 1) ^ 2

theorem coordPInfST_def (S T pHat : ℂ) :
    coordPInfST S T pHat = -pHat / (1 / (S * T) - 1) ^ 2 := by rfl

/-- Infinity-chart coordinate `P¹ = -p̂ T / q` near `A_∞` (`T = 1 / t`, line 1459). -/
def coordP1ExtT (T q pHat : ℂ) : ℂ := -pHat * T / q

theorem coordP1ExtT_def (T q pHat : ℂ) : coordP1ExtT T q pHat = -pHat * T / q := by rfl

theorem coordP0_eq_coordP0RT (R T pHat : ℂ) : coordP0 (R * T) pHat = coordP0RT R T pHat := by rfl

theorem coordPInfQ_inv_q (q pHat : ℂ) : coordPInfQ (1 / q) pHat = coordPInfExt q pHat := by
  simp [coordPInfQ_def, coordPInfExt_def]

theorem coordPInfQ_eq_coordPInfST (S T pHat : ℂ) :
    coordPInfQ (S * T) pHat = coordPInfST S T pHat := by rfl

theorem coordP1Ext_inv_T {T : ℂ} (hT : T ≠ 0) (q pHat : ℂ) :
    coordP1Ext (1 / T) q pHat = coordP1ExtT T q pHat := by
  rw [coordP1Ext_def, coordP1ExtT_def]; field_simp [hT]

theorem coordP1Ext_ratio_coordP0 {t q pHat : ℂ} (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hp : pHat ≠ 0) :
    coordP1Ext t q pHat / coordP0 q pHat = (q - 1) ^ 2 / (q * t) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [coordP1Ext_def, coordP0_def]; field_simp [ht, hq0, hq1', hp]

theorem coordP10_ratio_coordP0 {q pHat : ℂ} (hq1 : q ≠ 1) (hp : pHat ≠ 0) :
    coordP10 q pHat / coordP0 q pHat = q - 1 := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [coordP10_def, coordP0_def]; field_simp [hq1', hp]

theorem coordP1Ext_ratio_coordP10 {t q pHat : ℂ} (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hp : pHat ≠ 0) :
    coordP1Ext t q pHat / coordP10 q pHat = (q - 1) / (q * t) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [coordP1Ext_def, coordP10_def]; field_simp [ht, hq0, hq1', hp]

/-- Multiplicative cocycle identity `(P¹ / P¹₀) · (P¹₀ / P⁰) = P¹ / P⁰` on the open locus `M`. -/
theorem coord_ratio_cocycle_M {t q pHat : ℂ} (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hp : pHat ≠ 0) :
    (coordP1Ext t q pHat / coordP10 q pHat) * (coordP10 q pHat / coordP0 q pHat) =
      coordP1Ext t q pHat / coordP0 q pHat := by
  rw [coordP1Ext_ratio_coordP10 ht hq0 hq1 hp, coordP10_ratio_coordP0 hq1 hp,
    coordP1Ext_ratio_coordP0 ht hq0 hq1 hp]
  field_simp [ht, hq0]

/-- Transition `P¹ / P⁰ = (R T - 1)² / R` in `(R, T)` blowup coordinates along `B_∞⁰`. -/
theorem coordP1Ext_ratio_coordP0_RT {R T pHat : ℂ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hRT1 : R * T ≠ 1) (hp : pHat ≠ 0) :
    coordP1Ext (1 / T) (R * T) pHat / coordP0RT R T pHat = (R * T - 1) ^ 2 / R := by
  have hRT1' : R * T - 1 ≠ 0 := sub_ne_zero.mpr hRT1
  rw [coordP1Ext_def, coordP0RT_def]; field_simp [hR, hT, hRT1', hp]

/-- Transition `P¹ / P^∞ = (1 - S T)² / S` in `(S, T)` blowup coordinates along `B_∞^∞`. -/
theorem coordP1Ext_ratio_coordPInfST {S T pHat : ℂ} (hS : S ≠ 0) (hT : T ≠ 0)
    (hST1 : S * T ≠ 1) (hp : pHat ≠ 0) :
    coordP1Ext (1 / T) (1 / (S * T)) pHat / coordPInfST S T pHat = (1 - S * T) ^ 2 / S := by
  have h1ST : 1 - S * T ≠ 0 := sub_ne_zero.mpr hST1.symm
  rw [coordP1Ext_def, coordPInfST_def]; field_simp [hS, hT, h1ST, hp]

/-- Transition `P¹ / P¹₀ = 1 / (q B)` in `(B, q)` blowup coordinates along `B₀¹`. -/
theorem coordP1Ext_ratio_coordP10_Bq {B q pHat : ℂ} (hB : B ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hp : pHat ≠ 0) :
    coordP1Ext (B * (q - 1)) q pHat / coordP10 q pHat = 1 / (q * B) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [coordP1Ext_def, coordP10_def]; field_simp [hB, hq0, hq1', hp]

/-- Order of vanishing (positive) or pole (negative) of the global section `p̂ = 1` across the 8
boundary curves `(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)` of `M̃`. -/
def pHatSectionOrder : Fin 8 → ℤ := ![0, 1, 0, 0, 2, -1, 0, 2]

theorem pHatSectionOrder_def : pHatSectionOrder = ![0, 1, 0, 0, 2, -1, 0, 2] := by rfl

/-- Exact local factorizations of `p̂ = 1` across all 8 boundary components
`(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)`, exhibiting the exponents `pHatSectionOrder`:
`0` on `A₀, Q⁰, Q¹, B_∞⁰`, `+1` on `A_∞`, `+2` on `Q^∞, B_∞^∞`, and `-1` on `B₀¹`. -/
theorem pHat_one_local_orders :
    (∀ q : ℂ, q ≠ 1 → coordP0 q 1 = -1 / (q - 1) ^ 2 ∧ -1 / (q - 1) ^ 2 ≠ 0) ∧
    (∀ T q : ℂ, T ≠ 0 → q ≠ 0 →
      coordP1Ext (1 / T) q 1 = T ^ (pHatSectionOrder 1) * (-1 / q) ∧ -1 / q ≠ 0) ∧
    (∀ r q : ℂ, r ≠ 0 → q ≠ 0 → coordP1Ext (1 / (r * q)) q 1 = -r) ∧
    (coordP0 0 1 = -1 ∧ (-1 : ℂ) ≠ 0) ∧
    (∀ t : ℂ, t ≠ 0 → coordP1Ext t 1 1 = -1 / t ∧ -1 / t ≠ 0) ∧
    (∀ Q : ℂ, Q ≠ 0 → Q ≠ 1 →
      coordPInfQ Q 1 = Q ^ (pHatSectionOrder 4) * (-1 / (1 - Q) ^ 2) ∧
        -1 / (1 - (0 : ℂ)) ^ 2 ≠ 0) ∧
    (∀ w : ℂ, w ≠ 0 → coordP10 (1 + w) 1 = w ^ (pHatSectionOrder 5) * (-1)) ∧
    (∀ b t : ℂ, t ≠ 0 → 1 + b * t ≠ 0 →
      coordP1Ext t (1 + b * t) 1 = t ^ (pHatSectionOrder 5) * (-1 / (1 + b * t))) ∧
    (∀ R : ℂ, coordP0RT R 0 1 = -1 ∧ (-1 : ℂ) ≠ 0) ∧
    (∀ S T : ℂ, S ≠ 0 → T ≠ 0 → S * T ≠ 1 →
      coordPInfST S T 1 =
        S ^ (pHatSectionOrder 4) * T ^ (pHatSectionOrder 7) * (-1 / (1 - S * T) ^ 2) ∧
        -1 / (1 - (0 : ℂ)) ^ 2 ≠ 0) ∧
    (∀ s Q : ℂ, s ≠ 0 → Q ≠ 0 →
      coordP1Ext (1 / (s * Q)) (1 / Q) 1 =
        -(s ^ (pHatSectionOrder 1) * Q ^ (pHatSectionOrder 7))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq1; exact ⟨rfl, div_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hq1))⟩
  · intro T q hT hq
    refine ⟨?_, div_ne_zero (by norm_num) hq⟩
    simp only [pHatSectionOrder_def, Matrix.cons_val_one, Matrix.cons_val_zero, zpow_one,
      coordP1Ext_def]
    field_simp [hT, hq]
  · intro r q hr hq; rw [coordP1Ext_def]; field_simp [hr, hq]
  · simp [coordP0_def]
  · intro t ht; exact ⟨by simp [coordP1Ext_def], div_ne_zero (by norm_num) ht⟩
  · intro Q hQ0 hQ1
    have h1Q : 1 - Q ≠ 0 := sub_ne_zero.mpr hQ1.symm
    refine ⟨?_, by norm_num⟩
    simp only [pHatSectionOrder_def, Fin.isValue, Matrix.cons_val, zpow_ofNat, coordPInfQ_def]
    field_simp [hQ0, h1Q]
  · intro w hw
    simp only [pHatSectionOrder_def, Fin.isValue, Matrix.cons_val, zpow_neg, zpow_one, coordP10_def]
    field_simp [hw]; ring
  · intro b t ht hbt
    simp only [pHatSectionOrder_def, Fin.isValue, Matrix.cons_val, zpow_neg, zpow_one,
      coordP1Ext_def]
    field_simp [ht, hbt]
  · intro R; simp [coordP0RT_def]
  · intro S T hS hT hST1
    have h1ST : 1 - S * T ≠ 0 := sub_ne_zero.mpr hST1.symm
    refine ⟨?_, by norm_num⟩
    simp only [pHatSectionOrder_def, Fin.isValue, Matrix.cons_val, zpow_ofNat, coordPInfST_def]
    field_simp [hS, hT, h1ST]
  · intro s Q hs hQ
    simp only [pHatSectionOrder_def, Fin.isValue, Matrix.cons_val, zpow_ofNat, coordP1Ext_def]
    field_simp [hs, hQ]

/-- The divisor assembled from the 8 boundary orders of `p̂ = 1` equals `picMtDivRaw`. -/
theorem sum_pHatSectionOrder_eq_picMtDivRaw :
    (∑ i : Fin 8, pHatSectionOrder i • picMtBoundary i) = picMtDivRaw := by decide

/-- **Proposition 4.21 (`main.tex` lines 1410–1438):** the divisor of `p̂ = 1` equals `picMtDivRaw`,
linearly equivalent in `Pic(M̃)` to `D = A₀ + 2 Q¹ + 2 B₀¹ - B_∞⁰ - B_∞^∞`, with boundary
intersection numbers `D · A₀ = D · B₀¹ = D · B_∞⁰ = D · B_∞^∞ = 1`. -/
theorem prop_4_21_extDiv_equiv :
    (∑ i : Fin 8, pHatSectionOrder i • picMtBoundary i) = picMtDivRaw ∧
    picMtDivRaw = picMtExtDiv ∧
    picMtExtDiv = picMtA0 + (2 : ℤ) • picMtQ1 + (2 : ℤ) • picMtB01 - picMtBInf0 - picMtBInfInf ∧
    picMTildeForm picMtExtDiv picMtA0 = 1 ∧
    picMTildeForm picMtExtDiv picMtB01 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInf0 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInfInf = 1 :=
  ⟨sum_pHatSectionOrder_eq_picMtDivRaw, picMtDivRaw_eq_picMtExtDiv, picMtExtDiv_def,
   picMTildeForm_extDiv_A0, picMTildeForm_extDiv_B01, picMTildeForm_extDiv_BInf0,
   picMTildeForm_extDiv_BInfInf⟩

/-! ### Section 3: Global 3-Chart Čech Cocycle and Total Space `ExtLineBundle` over `M̃` -/

private theorem blowup_h1 (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 1 * y.u.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1

private theorem blowup_h2 (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 0 * y.v.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2

private theorem blowup_h3 (y : BlowupMTilde) :
    y.u.rep 0 * y.v.rep 1 * y.q.rep 0 = y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := y.h3

private theorem p1_rep_snd_ne_zero {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1_rep_fst_ne_zero {p : P1Point} (h1 : p.rep 1 = 0) : p.rep 0 ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem eq_p1Zero_of_rep_zero' {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]

private theorem eq_p1Inf_of_rep_one' {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

private theorem eq_p1One_of_rep_eq' {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

private theorem rep_mkP1' (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

/-- Index set for the 3-chart trivializing open cover `{U₀, U₁, U₁₀}` of `𝒪_{M̃}(D)` on `M̃`:
`c0` uses `P⁰ = P^∞`, `c1` uses `P¹`, and `c10` uses `P¹₀`. -/
inductive ExtChart : Type
  | c0 | c1 | c10
  deriving DecidableEq

/-- The three open trivializing loci of `𝒪_{M̃}(D)` inside `BlowupMTilde`. -/
def extChartOpen : ExtChart → Set BlowupMTilde
  | .c0 => (mtB01 ∪ mtQ1 ∪ mtAInf)ᶜ
  | .c1 => (mtA0 ∪ mtQ0 ∪ mtQInf)ᶜ
  | .c10 => (mtQ1 ∪ mtQInf ∪ mtAInf ∪ mtBInf0 ∪ mtBInfInf)ᶜ

theorem extChartOpen_c0_def : extChartOpen .c0 = (mtB01 ∪ mtQ1 ∪ mtAInf)ᶜ := by rfl

theorem extChartOpen_c1_def : extChartOpen .c1 = (mtA0 ∪ mtQ0 ∪ mtQInf)ᶜ := by rfl

theorem extChartOpen_c10_def :
    extChartOpen .c10 = (mtQ1 ∪ mtQInf ∪ mtAInf ∪ mtBInf0 ∪ mtBInfInf)ᶜ := by rfl

/-- The three charts `{U₀, U₁, U₁₀}` cover the entire smooth blowup surface `M̃`. -/
theorem extChartOpen_covers (y : BlowupMTilde) : ∃ i : ExtChart, y ∈ extChartOpen i := by
  by_cases h0 : y ∈ extChartOpen .c0
  · exact ⟨.c0, h0⟩
  · by_cases h1 : y ∈ extChartOpen .c1
    · exact ⟨.c1, h1⟩
    · refine ⟨.c10, ?_⟩
      simp only [extChartOpen_c0_def, extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union,
        not_not] at h0 h1
      simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or]
      rcases h0 with (hB01 | hQ1) | hAInf
      · rcases h1 with (hA0 | hQ0) | hQInf
        · exact ⟨⟨⟨⟨fun h ↦ p1Zero_ne_p1Inf (hA0.2.1.symm.trans h.2.1),
            fun h ↦ p1One_ne_p1Inf (hB01.2.symm.trans h.1)⟩,
            fun h ↦ p1Zero_ne_p1Inf (hB01.1.symm.trans h.1)⟩,
            fun h ↦ p1Zero_ne_p1Inf (hB01.1.symm.trans h.1)⟩,
            fun h ↦ p1Zero_ne_p1Inf (hB01.1.symm.trans h.1)⟩
        · exact (p1Zero_ne_p1One (hQ0.1.symm.trans hB01.2)).elim
        · exact (p1One_ne_p1Inf (hB01.2.symm.trans hQInf.1)).elim
      · rcases h1 with (hA0 | hQ0) | hQInf
        · exact (p1Zero_ne_p1Inf (hA0.2.1.symm.trans hQ1.2.1)).elim
        · exact (p1Zero_ne_p1One (hQ0.1.symm.trans hQ1.1)).elim
        · exact (p1One_ne_p1Inf (hQ1.1.symm.trans hQInf.1)).elim
      · rcases h1 with (hA0 | hQ0) | hQInf
        · exact (p1Zero_ne_p1Inf (hA0.1.symm.trans hAInf.1)).elim
        · exact (p1Zero_ne_p1Inf (hQ0.2.symm.trans hAInf.2.2)).elim
        · exact (p1Zero_ne_p1Inf (hQInf.2.symm.trans hAInf.2.1)).elim

theorem mtQ0_subset_extChartOpen_c0 : mtQ0 ⊆ extChartOpen .c0 := fun _ hy ↦ by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1One (hy.1.symm.trans h.2),
    fun h ↦ p1Zero_ne_p1One (hy.1.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (hy.2.symm.trans h.2.2)⟩

theorem mtQInf_subset_extChartOpen_c0 : mtQInf ⊆ extChartOpen .c0 := fun _ hy ↦ by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1One_ne_p1Inf (h.2.symm.trans hy.1),
    fun h ↦ p1One_ne_p1Inf (h.1.symm.trans hy.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (hy.2.symm.trans h.2.1)⟩

theorem mtQ1_subset_extChartOpen_c1 : mtQ1 ⊆ extChartOpen .c1 := fun _ hy ↦ by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.2.1.symm.trans hy.2.1),
    fun h ↦ p1Zero_ne_p1One (h.1.symm.trans hy.1)⟩,
    fun h ↦ p1One_ne_p1Inf (hy.1.symm.trans h.1)⟩

theorem mtAInf_subset_extChartOpen_c1 : mtAInf ⊆ extChartOpen .c1 := fun _ hy ↦ by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hy.1),
    fun h ↦ p1Zero_ne_p1Inf (h.2.symm.trans hy.2.2)⟩,
    fun h ↦ p1Zero_ne_p1Inf (h.2.symm.trans hy.2.1)⟩

/-- Every point of the open locus `M` lies in all three trivializing charts of `𝒪_{M̃}(D)`. -/
theorem embedOpenCurve_mem_all_charts (p : OpenModuliCurveM) (i : ExtChart) :
    embedOpenCurve p ∈ extChartOpen i := by
  have hp := p.2
  simp only [openModuliCurveM_def, Set.mem_ofPred_eq] at hp
  cases i
  · simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ hp.1 h.1, fun h ↦ hp.2.2.2.1 h.1⟩, fun h ↦ hp.2.1 h.1⟩
  · simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ hp.1 h.1, fun h ↦ hp.2.2.1 h.1⟩, fun h ↦ hp.2.2.2.2 h.1⟩
  · simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨⟨⟨⟨fun h ↦ hp.2.2.2.1 h.1, fun h ↦ hp.2.2.2.2 h.1⟩, fun h ↦ hp.2.1 h.1⟩,
      fun h ↦ hp.2.1 h.1⟩, fun h ↦ hp.2.1 h.1⟩

private def cocycle10 (y : BlowupMTilde) : ℂ :=
  if y.q.rep 1 ≠ 0 then
    (y.v.rep 1 / y.v.rep 0) * ((y.q.rep 0 - y.q.rep 1) / y.q.rep 1)
  else
    (y.u.rep 1 / y.u.rep 0) * ((y.q.rep 0 - y.q.rep 1) / y.q.rep 0)

/-- Čech 1-cocycle `g_{ij}(y)` of `𝒪_{M̃}(D)` transforming vertical coordinates by
`P_i = extCocycle i j y * P_j` on `extChartOpen i ∩ extChartOpen j`. -/
def extCocycle : ExtChart → ExtChart → BlowupMTilde → ℂ
  | .c0, .c0, _ => 1
  | .c1, .c1, _ => 1
  | .c10, .c10, _ => 1
  | .c1, .c0, y => cocycle10 y
  | .c10, .c0, y => (y.q.rep 0 - y.q.rep 1) / y.q.rep 1
  | .c1, .c10, y => y.v.rep 1 / y.v.rep 0
  | .c0, .c1, y => (cocycle10 y)⁻¹
  | .c0, .c10, y => ((y.q.rep 0 - y.q.rep 1) / y.q.rep 1)⁻¹
  | .c10, .c1, y => (y.v.rep 1 / y.v.rep 0)⁻¹

theorem extCocycle_self (i : ExtChart) (y : BlowupMTilde) : extCocycle i i y = 1 := by
  cases i <;> rfl

theorem extCocycle_c10_c0_apply (y : BlowupMTilde) :
    extCocycle .c10 .c0 y = (y.q.rep 0 - y.q.rep 1) / y.q.rep 1 := by rfl

theorem extCocycle_c1_c10_apply (y : BlowupMTilde) :
    extCocycle .c1 .c10 y = y.v.rep 1 / y.v.rep 0 := by rfl

theorem extCocycle_c0_c10_apply (y : BlowupMTilde) :
    extCocycle .c0 .c10 y = ((y.q.rep 0 - y.q.rep 1) / y.q.rep 1)⁻¹ := by rfl

theorem extCocycle_c10_c1_apply (y : BlowupMTilde) :
    extCocycle .c10 .c1 y = (y.v.rep 1 / y.v.rep 0)⁻¹ := by rfl

theorem extCocycle_c0_c1_apply (y : BlowupMTilde) :
    extCocycle .c0 .c1 y = (extCocycle .c1 .c0 y)⁻¹ := by rfl

theorem extCocycle_c1_c0_of_q1_ne_zero {y : BlowupMTilde} (hq1 : y.q.rep 1 ≠ 0) :
    extCocycle .c1 .c0 y =
      (y.v.rep 1 / y.v.rep 0) * ((y.q.rep 0 - y.q.rep 1) / y.q.rep 1) := by
  simp [extCocycle, cocycle10, hq1]

theorem extCocycle_c1_c0_of_q1_eq_zero {y : BlowupMTilde} (hq1 : y.q.rep 1 = 0) :
    extCocycle .c1 .c0 y =
      (y.u.rep 1 / y.u.rep 0) * ((y.q.rep 0 - y.q.rep 1) / y.q.rep 0) := by
  simp [extCocycle, cocycle10, hq1]

private theorem q0_ne_q1_of_not_B01_Q1 {y : BlowupMTilde}
    (hB01 : y ∉ mtB01) (hQ1 : y ∉ mtQ1) : y.q.rep 0 ≠ y.q.rep 1 := by
  intro hq01
  have hq0 : y.q.rep 0 ≠ 0 := fun h0 ↦
    y.q.rep_ne_zero (funext fun i ↦ match i with | 0 => h0 | 1 => hq01.symm.trans h0)
  have hq1 : y.q.rep 1 ≠ 0 := hq01 ▸ hq0
  have hh1 := blowup_h1 y; have hh2 := blowup_h2 y
  rw [hq01, sub_self, mul_zero, zero_mul] at hh1 hh2
  by_cases ht0 : y.t.rep 0 = 0
  · exact hB01 ⟨eq_p1Zero_of_rep_zero' ht0, eq_p1One_of_rep_eq' hq01⟩
  · exact hQ1 ⟨eq_p1One_of_rep_eq' hq01,
      eq_p1Inf_of_rep_one' ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
      eq_p1Inf_of_rep_one' ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq1))⟩

private theorem v0_ne_zero_of_c1 {y : BlowupMTilde} (h1 : y ∈ extChartOpen .c1) :
    y.v.rep 0 ≠ 0 := by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or] at h1
  intro hv0
  have hv1 : y.v.rep 1 ≠ 0 := p1_rep_snd_ne_zero hv0
  have hh2 := blowup_h2 y; rw [hv0, mul_zero] at hh2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2).resolve_right hv1) with ht0 | hq0
  · have hq0 : y.q.rep 0 ≠ 0 := fun hq0 ↦
      h1.1.2 ⟨eq_p1Zero_of_rep_zero' hq0, eq_p1Zero_of_rep_zero' hv0⟩
    have hh3 := blowup_h3 y; rw [hv0, zero_mul, zero_mul] at hh3
    have hu0 : y.u.rep 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hh3).resolve_right hq0)).resolve_right hv1
    exact h1.1.1 ⟨eq_p1Zero_of_rep_zero' ht0, eq_p1Zero_of_rep_zero' hu0,
      eq_p1Zero_of_rep_zero' hv0⟩
  · exact h1.1.2 ⟨eq_p1Zero_of_rep_zero' hq0, eq_p1Zero_of_rep_zero' hv0⟩

private theorem cocycle10_ne_zero {y : BlowupMTilde}
    (h0 : y ∈ extChartOpen .c0) (h1 : y ∈ extChartOpen .c1) : cocycle10 y ≠ 0 := by
  have hv0 : y.v.rep 0 ≠ 0 := v0_ne_zero_of_c1 h1
  simp only [extChartOpen_c0_def, extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union,
    not_or] at h0 h1
  have hsub : y.q.rep 0 - y.q.rep 1 ≠ 0 :=
    sub_ne_zero.mpr (q0_ne_q1_of_not_B01_Q1 h0.1.1 h0.1.2)
  unfold cocycle10
  split_ifs with hq1
  · have hv1 : y.v.rep 1 ≠ 0 := by
      intro hv1
      have hh2 := blowup_h2 y; rw [hv1, mul_zero] at hh2
      have ht1 : y.t.rep 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hh2.symm).resolve_right hv0)).resolve_right hsub
      have hh1 := blowup_h1 y; rw [ht1, zero_mul, zero_mul] at hh1
      have hu1 := (mul_eq_zero.mp hh1).resolve_left (mul_ne_zero (p1_rep_fst_ne_zero ht1) hq1)
      exact h0.2 ⟨eq_p1Inf_of_rep_one' ht1, eq_p1Inf_of_rep_one' hu1, eq_p1Inf_of_rep_one' hv1⟩
    exact mul_ne_zero (div_ne_zero hv1 hv0) (div_ne_zero hsub hq1)
  · have hq1' : y.q.rep 1 = 0 := not_not.mp hq1
    have hq0 : y.q.rep 0 ≠ 0 := p1_rep_fst_ne_zero hq1'
    have hu0 : y.u.rep 0 ≠ 0 := fun hu0 ↦
      h1.2 ⟨eq_p1Inf_of_rep_one' hq1', eq_p1Zero_of_rep_zero' hu0⟩
    have hu1 : y.u.rep 1 ≠ 0 := by
      intro hu1
      have hh1 := blowup_h1 y; rw [hu1, mul_zero] at hh1
      have ht1 : y.t.rep 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hh1.symm).resolve_right hu0)).resolve_right hsub
      have hh2 := blowup_h2 y; rw [ht1, zero_mul, zero_mul] at hh2
      have hv1 := (mul_eq_zero.mp hh2).resolve_left (mul_ne_zero (p1_rep_fst_ne_zero ht1) hq0)
      exact h0.2 ⟨eq_p1Inf_of_rep_one' ht1, eq_p1Inf_of_rep_one' hu1, eq_p1Inf_of_rep_one' hv1⟩
    exact mul_ne_zero (div_ne_zero hu1 hu0) (div_ne_zero hsub hq0)

private theorem q1_ne_zero_of_c10 {y : BlowupMTilde} (h10 : y ∈ extChartOpen .c10) :
    y.q.rep 1 ≠ 0 := by
  simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or] at h10
  intro hq1
  have hq0 : y.q.rep 0 ≠ 0 := p1_rep_fst_ne_zero hq1
  have hh1 := blowup_h1 y; rw [hq1, mul_zero, zero_mul, sub_zero] at hh1
  rcases mul_eq_zero.mp hh1.symm with htq | hu0
  · exact h10.2 ⟨eq_p1Inf_of_rep_one' ((mul_eq_zero.mp htq).resolve_right hq0),
      eq_p1Inf_of_rep_one' hq1⟩
  · exact h10.1.1.1.2 ⟨eq_p1Inf_of_rep_one' hq1, eq_p1Zero_of_rep_zero' hu0⟩

private theorem v1_ne_zero_of_c10 {y : BlowupMTilde} (h10 : y ∈ extChartOpen .c10) :
    y.v.rep 1 ≠ 0 := by
  have hq1 : y.q.rep 1 ≠ 0 := q1_ne_zero_of_c10 h10
  simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or] at h10
  intro hv1
  have hv0 : y.v.rep 0 ≠ 0 := p1_rep_fst_ne_zero hv1
  have hh2 := blowup_h2 y; rw [hv1, mul_zero] at hh2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2.symm).resolve_right hv0) with ht1 | hsub
  · have hh1 := blowup_h1 y; rw [ht1, zero_mul, zero_mul] at hh1
    have hu1 := (mul_eq_zero.mp hh1).resolve_left (mul_ne_zero (p1_rep_fst_ne_zero ht1) hq1)
    exact h10.1.1.2 ⟨eq_p1Inf_of_rep_one' ht1, eq_p1Inf_of_rep_one' hu1, eq_p1Inf_of_rep_one' hv1⟩
  · have hh3 := blowup_h3 y; rw [hv1, mul_zero, zero_mul] at hh3
    have hu1 := (mul_eq_zero.mp ((mul_eq_zero.mp hh3.symm).resolve_right hq1)).resolve_left hv0
    exact h10.1.1.1.1 ⟨eq_p1One_of_rep_eq' (sub_eq_zero.mp hsub), eq_p1Inf_of_rep_one' hu1,
      eq_p1Inf_of_rep_one' hv1⟩

/-- Every transition function `extCocycle i j y` is nonvanishing on `U_i ∩ U_j`. -/
theorem extCocycle_ne_zero {i j : ExtChart} {y : BlowupMTilde}
    (hi : y ∈ extChartOpen i) (hj : y ∈ extChartOpen j) : extCocycle i j y ≠ 0 := by
  cases i <;> cases j
  · exact one_ne_zero
  · exact inv_ne_zero (cocycle10_ne_zero hi hj)
  · simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or] at hi
    exact inv_ne_zero (div_ne_zero (sub_ne_zero.mpr (q0_ne_q1_of_not_B01_Q1 hi.1.1 hi.1.2))
      (q1_ne_zero_of_c10 hj))
  · exact cocycle10_ne_zero hj hi
  · exact one_ne_zero
  · exact div_ne_zero (v1_ne_zero_of_c10 hj) (v0_ne_zero_of_c1 hi)
  · simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or] at hj
    exact div_ne_zero (sub_ne_zero.mpr (q0_ne_q1_of_not_B01_Q1 hj.1.1 hj.1.2))
      (q1_ne_zero_of_c10 hi)
  · exact inv_ne_zero (div_ne_zero (v1_ne_zero_of_c10 hi) (v0_ne_zero_of_c1 hj))
  · exact one_ne_zero

/-- The Čech 1-cocycle condition `g_{ij}(y) · g_{jk}(y) = g_{ik}(y)` on all triple overlaps. -/
theorem extCocycle_mul {i j k : ExtChart} {y : BlowupMTilde}
    (hi : y ∈ extChartOpen i) (hj : y ∈ extChartOpen j) (hk : y ∈ extChartOpen k) :
    extCocycle i j y * extCocycle j k y = extCocycle i k y := by
  have hrel : ∀ (_ : y ∈ extChartOpen .c0) (_ : y ∈ extChartOpen .c1)
      (h10 : y ∈ extChartOpen .c10),
      extCocycle .c1 .c10 y * extCocycle .c10 .c0 y = extCocycle .c1 .c0 y := fun _ _ h10 ↦ by
    simp [extCocycle, cocycle10, q1_ne_zero_of_c10 h10]
  have hne := fun a b ha hb ↦ @extCocycle_ne_zero a b y ha hb
  cases i <;> cases j <;> cases k <;>
    first
    | (simp [extCocycle]; done)
    | exact mul_inv_cancel₀ (hne _ _ hi hj)
    | exact inv_mul_cancel₀ (hne _ _ hj hi)
    | exact hrel hk hi hj
    | (have hr := hrel hi hj hk; have h2 := hne .c10 .c0 hk hi; have h3 := hne .c1 .c10 hj hk
       change (extCocycle .c1 .c0 y)⁻¹ * extCocycle .c1 .c10 y = (extCocycle .c10 .c0 y)⁻¹
       rw [← hr]; field_simp [h2, h3])
    | (have hr := hrel hi hk hj; have h2 := hne .c10 .c0 hj hi; have h3 := hne .c1 .c10 hk hj
       change (extCocycle .c10 .c0 y)⁻¹ * (extCocycle .c1 .c10 y)⁻¹ = (extCocycle .c1 .c0 y)⁻¹
       rw [← hr]; field_simp [h2, h3])
    | (have hr := hrel hj hi hk; have h2 := hne .c10 .c0 hk hj
       change extCocycle .c1 .c0 y * (extCocycle .c10 .c0 y)⁻¹ = extCocycle .c1 .c10 y
       rw [← hr]; field_simp [h2])
    | (have hr := hrel hj hk hi; have h2 := hne .c10 .c0 hi hj; have h3 := hne .c1 .c10 hk hi
       change extCocycle .c10 .c0 y * (extCocycle .c1 .c0 y)⁻¹ = (extCocycle .c1 .c10 y)⁻¹
       rw [← hr]; field_simp [h2, h3])
    | (have hr := hrel hk hj hi; have h3 := hne .c1 .c10 hj hi
       change (extCocycle .c1 .c10 y)⁻¹ * extCocycle .c1 .c0 y = extCocycle .c10 .c0 y
       rw [← hr]; field_simp [h3])

theorem extCocycle_mul_symm {i j : ExtChart} {y : BlowupMTilde}
    (hi : y ∈ extChartOpen i) (hj : y ∈ extChartOpen j) :
    extCocycle i j y * extCocycle j i y = 1 := by
  rw [extCocycle_mul hi hj hi, extCocycle_self]

/-- On the open moduli locus `M`, `extCocycle` evaluates identically to `(q - 1)² / (q t)`,
`q - 1`, and `(q - 1) / (q t)`. -/
theorem extCocycle_on_openModuliCurveM {t q : ℂ} (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    let pt : P1Point := mkP1 ![t, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
    let pq : P1Point := mkP1 ![q, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
    let hm : (pt, pq) ∈ OpenModuliCurveM :=
      (mkP1_mem_openModuliCurveM_iff _ _ _ _).mpr ⟨ht, one_ne_zero, hq0, one_ne_zero, hq1⟩
    let y : BlowupMTilde := embedOpenCurve ⟨(pt, pq), hm⟩
    extCocycle .c1 .c0 y = (q - 1) ^ 2 / (q * t) ∧
    extCocycle .c10 .c0 y = q - 1 ∧
    extCocycle .c1 .c10 y = (q - 1) / (q * t) := by
  intro pt pq hm y
  obtain ⟨ct, hct, htrep⟩ := rep_mkP1' ![t, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
  obtain ⟨cq, hcq, hqrep⟩ := rep_mkP1' ![q, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
  have hpt0 : pt.rep 0 = ct * t := by simpa using congrFun htrep 0
  have hpt1 : pt.rep 1 = ct := by simpa using congrFun htrep 1
  have hpq0 : pq.rep 0 = cq * q := by simpa using congrFun hqrep 0
  have hpq1 : pq.rep 1 = cq := by simpa using congrFun hqrep 1
  have hne : ![pt.rep 0 * pq.rep 0, pt.rep 1 * (pq.rep 0 - pq.rep 1)] ≠ 0 :=
    Function.ne_iff.mpr ⟨0, by
      simp only [Matrix.cons_val_zero, hpt0, hpq0]
      exact mul_ne_zero (mul_ne_zero hct ht) (mul_ne_zero hcq hq0)⟩
  have hv_def : y.v = mkP1 ![pt.rep 0 * pq.rep 0, pt.rep 1 * (pq.rep 0 - pq.rep 1)] hne := rfl
  obtain ⟨cv, hcv, hvrep⟩ := rep_mkP1' ![pt.rep 0 * pq.rep 0, pt.rep 1 * (pq.rep 0 - pq.rep 1)] hne
  have hv0 : y.v.rep 0 = cv * (ct * t * (cq * q)) := by
    rw [hv_def]; simpa [hpt0, hpq0] using congrFun hvrep 0
  have hv1 : y.v.rep 1 = cv * (ct * (cq * q - cq)) := by
    rw [hv_def]; simpa [hpt1, hpq0, hpq1] using congrFun hvrep 1
  have h10_0 : extCocycle .c10 .c0 y = q - 1 := by
    rw [extCocycle_c10_c0_apply]; change (pq.rep 0 - pq.rep 1) / pq.rep 1 = q - 1
    rw [hpq0, hpq1]; field_simp [hcq]
  have h1_10 : extCocycle .c1 .c10 y = (q - 1) / (q * t) := by
    rw [extCocycle_c1_c10_apply, hv0, hv1]; field_simp [hcv, hct, hcq, ht, hq0]
  refine ⟨?_, h10_0, h1_10⟩
  have h1_0 := (extCocycle_mul (embedOpenCurve_mem_all_charts ⟨(pt, pq), hm⟩ .c1)
    (embedOpenCurve_mem_all_charts ⟨(pt, pq), hm⟩ .c10)
    (embedOpenCurve_mem_all_charts ⟨(pt, pq), hm⟩ .c0)).symm
  rw [h1_0, h1_10, h10_0]; field_simp [ht, hq0]

/-- Disjoint union of the three trivialized chart domains of `𝒪_{M̃}(D)`. -/
abbrev ExtLineBundlePre : Type :=
  Σ i : ExtChart, {y : BlowupMTilde // y ∈ extChartOpen i} × ℂ

/-- Gluing equivalence relation `(i, y, z) ~ (j, y, extCocycle j i y * z)` for `𝒪_{M̃}(D)`. -/
def extLineBundleSetoid : Setoid ExtLineBundlePre where
  r a b := a.2.1.1 = b.2.1.1 ∧ b.2.2 = extCocycle b.1 a.1 a.2.1.1 * a.2.2
  iseqv :=
    { refl := fun a ↦ ⟨rfl, by rw [extCocycle_self, one_mul]⟩
      symm := fun {a b} ⟨hy, hz⟩ ↦
        ⟨hy.symm, by
          have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
          rw [← hy, hz, ← mul_assoc, extCocycle_mul_symm a.2.1.2 hb, one_mul]⟩
      trans := fun {a b c} ⟨hy1, hz1⟩ ⟨hy2, hz2⟩ ↦
        ⟨hy1.trans hy2, by
          have hb : a.2.1.1 ∈ extChartOpen b.1 := hy1 ▸ b.2.1.2
          have hc : a.2.1.1 ∈ extChartOpen c.1 := (hy1.trans hy2) ▸ c.2.1.2
          rw [hz2, ← hy1, hz1, ← mul_assoc, extCocycle_mul hc hb a.2.1.2]⟩ }

/-- Total space of the extended line bundle `𝒪_{M̃}(D)` over `M̃ = BlowupMTilde`. -/
abbrev ExtLineBundle : Type := Quotient extLineBundleSetoid

/-- Canonical bundle projection `π : 𝒪_{M̃}(D) → M̃`. -/
def extLineBundleProj : ExtLineBundle → BlowupMTilde :=
  Quotient.lift (fun a ↦ a.2.1.1) (fun _ _ h ↦ h.1)

@[simp]
theorem extLineBundleProj_mk (i : ExtChart) (y : BlowupMTilde) (hy : y ∈ extChartOpen i) (z : ℂ) :
    extLineBundleProj (Quotient.mk extLineBundleSetoid ⟨i, ⟨y, hy⟩, z⟩) = y := by rfl

/-- Canonical open embedding `M × ℂ ↪ 𝒪_{M̃}(D)` agreeing with `P⁰`, `P¹`, and `P¹₀`. -/
def openTrivialBundleEmbed (m : OpenModuliCurveM × ℂ) : ExtLineBundle :=
  let q := m.1.1.2.rep 0 / m.1.1.2.rep 1
  Quotient.mk extLineBundleSetoid
    ⟨.c0, ⟨embedOpenCurve m.1, embedOpenCurve_mem_all_charts m.1 .c0⟩, coordP0 q m.2⟩

theorem openTrivialBundleEmbed_proj (m : OpenModuliCurveM × ℂ) :
    extLineBundleProj (openTrivialBundleEmbed m) = embedOpenCurve m.1 := by rfl

/-- On `(t, q, p̂) ∈ M × ℂ`, `openTrivialBundleEmbed` agrees with `coordP0`, `coordP1Ext`, and
`coordP10` in the three charts `c0`, `c1`, `c10`. -/
theorem openTrivialBundleEmbed_chart_coords {t q : ℂ} (ht : t ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (pHat : ℂ) :
    let pt : P1Point := mkP1 ![t, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
    let pq : P1Point := mkP1 ![q, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
    let hm : (pt, pq) ∈ OpenModuliCurveM :=
      (mkP1_mem_openModuliCurveM_iff _ _ _ _).mpr ⟨ht, one_ne_zero, hq0, one_ne_zero, hq1⟩
    let y : BlowupMTilde := embedOpenCurve ⟨(pt, pq), hm⟩
    openTrivialBundleEmbed (⟨(pt, pq), hm⟩, pHat) =
      Quotient.mk extLineBundleSetoid
        ⟨.c0, ⟨y, embedOpenCurve_mem_all_charts _ .c0⟩, coordP0 q pHat⟩ ∧
    openTrivialBundleEmbed (⟨(pt, pq), hm⟩, pHat) =
      Quotient.mk extLineBundleSetoid
        ⟨.c1, ⟨y, embedOpenCurve_mem_all_charts _ .c1⟩, coordP1Ext t q pHat⟩ ∧
    openTrivialBundleEmbed (⟨(pt, pq), hm⟩, pHat) =
      Quotient.mk extLineBundleSetoid
        ⟨.c10, ⟨y, embedOpenCurve_mem_all_charts _ .c10⟩, coordP10 q pHat⟩ := by
  intro pt pq hm y
  obtain ⟨cq, hcq, hqrep⟩ := rep_mkP1' ![q, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
  have hqratio : pq.rep 0 / pq.rep 1 = q := by
    have h0 : pq.rep 0 = cq * q := by simpa using congrFun hqrep 0
    have h1 : pq.rep 1 = cq := by simpa using congrFun hqrep 1
    rw [h0, h1]; field_simp [hcq]
  have hc0 : openTrivialBundleEmbed (⟨(pt, pq), hm⟩, pHat) =
      Quotient.mk extLineBundleSetoid
        ⟨.c0, ⟨y, embedOpenCurve_mem_all_charts _ .c0⟩, coordP0 q pHat⟩ := by
    unfold openTrivialBundleEmbed; dsimp only; rw [hqratio]
  obtain ⟨hg10, hg10_0, -⟩ := extCocycle_on_openModuliCurveM ht hq0 hq1
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  refine ⟨hc0, ?_, ?_⟩
  · rw [hc0]; apply Quotient.sound; refine ⟨rfl, ?_⟩
    rw [hg10, coordP1Ext_def, coordP0_def]; field_simp [ht, hq0, hq1']
  · rw [hc0]; apply Quotient.sound; refine ⟨rfl, ?_⟩
    rw [hg10_0, coordP10_def, coordP0_def]; field_simp [hq1']

theorem openTrivialBundleEmbed_injective : Function.Injective openTrivialBundleEmbed := by
  intro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ heq
  have hproj : embedOpenCurve m₁ = embedOpenCurve m₂ := by
    simpa [openTrivialBundleEmbed_proj] using congrArg extLineBundleProj heq
  have hm : m₁ = m₂ := Subtype.ext (Prod.ext (congrArg BlowupMTilde.t hproj)
    (congrArg BlowupMTilde.q hproj))
  subst hm
  have hz : coordP0 (m₁.1.2.rep 0 / m₁.1.2.rep 1) p₂ =
      coordP0 (m₁.1.2.rep 0 / m₁.1.2.rep 1) p₁ := by
    simpa [extCocycle_self] using (Quotient.exact heq).2
  have hM := (mkP1_mem_openModuliCurveM_iff m₁.1.1.rep m₁.1.2.rep m₁.1.1.rep_ne_zero
    m₁.1.2.rep_ne_zero).mp (by rw [mkP1_def, m₁.1.1.mk_rep, mkP1_def, m₁.1.2.mk_rep]; exact m₁.2)
  have hq1 : m₁.1.2.rep 0 / m₁.1.2.rep 1 - 1 ≠ 0 := fun h ↦
    hM.2.2.2.2 ((div_eq_one_iff_eq hM.2.2.2.1).mp (sub_eq_zero.mp h))
  rw [coordP0_def, coordP0_def] at hz
  have hneg : -p₂ = -p₁ := by
    have hmul := congrArg (· * (m₁.1.2.rep 0 / m₁.1.2.rep 1 - 1) ^ 2) hz
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hq1), div_mul_cancel₀ _ (pow_ne_zero 2 hq1)] at hmul
  exact Prod.ext rfl (neg_inj.mp hneg.symm)

/-! ### Section 4: Triviality over `Q⁰, Q¹, Q^∞, A_∞` and Proposition 4.22 -/

theorem picMTildeForm_extDiv_Q0 : picMTildeForm picMtExtDiv picMtQ0 = 0 := by decide

theorem picMTildeForm_extDiv_Q1 : picMTildeForm picMtExtDiv picMtQ1 = 0 := by decide

theorem picMTildeForm_extDiv_QInf : picMTildeForm picMtExtDiv picMtQInf = 0 := by decide

theorem picMTildeForm_extDiv_AInf : picMTildeForm picMtExtDiv picMtAInf = 0 := by decide

/-- Exact term-by-term summands of `(D_raw · Q¹) = (-B₀¹ + 2 Q^∞ + 2 B_∞^∞ + A_∞) · Q¹` equal
`-1 + 0 + 0 + 1 = 0` (recording the harmless misprint `-2 + 0 + 0 + 2 = 0` in `main.tex`
line 1449 while the total `0` is exact). -/
theorem picMTildeForm_divRaw_Q1_terms :
    picMTildeForm (-picMtB01) picMtQ1 = -1 ∧
    picMTildeForm ((2 : ℤ) • picMtQInf) picMtQ1 = 0 ∧
    picMTildeForm ((2 : ℤ) • picMtBInfInf) picMtQ1 = 0 ∧
    picMTildeForm picMtAInf picMtQ1 = 1 ∧
    picMTildeForm picMtDivRaw picMtQ1 = 0 := by decide

private def extLineBundleCoord (i : ExtChart) : ExtLineBundle → ℂ :=
  Quotient.lift
    (fun a ↦ by
      classical
      exact if a.2.1.1 ∈ extChartOpen i then extCocycle i a.1 a.2.1.1 * a.2.2 else 0)
    (fun a b ⟨hy, hz⟩ ↦ by
      classical
      rw [← hy]
      split_ifs with hi
      · have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
        rw [hz, ← mul_assoc, extCocycle_mul hi hb a.2.1.2]
      · rfl)

/-- Global trivialization of `ExtLineBundle` (`𝒪_{M̃}(D)`) over any locus `S ⊆ extChartOpen i`. -/
def extLineBundleOverChartEquiv (i : ExtChart) (S : Set BlowupMTilde)
    (hS : S ⊆ extChartOpen i) :
    {p : ExtLineBundle // extLineBundleProj p ∈ S} ≃ S × ℂ where
  toFun p := ⟨⟨extLineBundleProj p.1, p.2⟩, extLineBundleCoord i p.1⟩
  invFun q := ⟨Quotient.mk extLineBundleSetoid ⟨i, ⟨q.1.1, hS q.1.2⟩, q.2⟩, q.1.2⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    induction p using Quotient.ind with
    | _ a =>
      rcases a with ⟨j, ⟨y, hy⟩, z⟩
      have hi : y ∈ extChartOpen i := hS hp
      apply Subtype.ext; apply Quotient.sound
      refine ⟨rfl, ?_⟩
      have hc : extLineBundleCoord i (Quotient.mk extLineBundleSetoid ⟨j, ⟨y, hy⟩, z⟩) =
          extCocycle i j y * z := by
        classical
        change (if y ∈ extChartOpen i then extCocycle i j y * z else 0) = _
        simp only [hi, ↓reduceIte]
      simp only [extLineBundleProj_mk, hc, ← mul_assoc, extCocycle_mul_symm hy hi, one_mul]
  right_inv q := by
    refine Prod.ext (Subtype.ext rfl) ?_
    classical
    change (if q.1.1 ∈ extChartOpen i then extCocycle i i q.1.1 * q.2 else 0) = q.2
    simp only [hS q.1.2, ↓reduceIte, extCocycle_self, one_mul]

/-- Global trivialization `𝒪_{Q⁰}(D) ≃ Q⁰ × ℂ` via `P⁰` (`main.tex` lines 1459, 1465). -/
def extLineBundleOverQ0Equiv :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ0} ≃ mtQ0 × ℂ :=
  extLineBundleOverChartEquiv .c0 mtQ0 mtQ0_subset_extChartOpen_c0

/-- Global trivialization `𝒪_{Q¹}(D) ≃ Q¹ × ℂ` via `P¹` (`main.tex` lines 1459, 1465). -/
def extLineBundleOverQ1Equiv :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ1} ≃ mtQ1 × ℂ :=
  extLineBundleOverChartEquiv .c1 mtQ1 mtQ1_subset_extChartOpen_c1

/-- Global trivialization `𝒪_{Q^∞}(D) ≃ Q^∞ × ℂ` via `P^∞` (`main.tex` line 1459). -/
def extLineBundleOverQInfEquiv :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQInf} ≃ mtQInf × ℂ :=
  extLineBundleOverChartEquiv .c0 mtQInf mtQInf_subset_extChartOpen_c0

/-- Global trivialization `𝒪_{A_∞}(D) ≃ A_∞ × ℂ` via `P¹` (`main.tex` lines 1459, 1473). -/
def extLineBundleOverAInfEquiv :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtAInf} ≃ mtAInf × ℂ :=
  extLineBundleOverChartEquiv .c1 mtAInf mtAInf_subset_extChartOpen_c1

/-- Special section `P⁰ = 0` on `𝒬⁰ = 𝒪_{Q⁰}(D)` (`main.tex` line 1465). -/
def specialSectionQ0Zero (y : mtQ0) :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ0} :=
  extLineBundleOverQ0Equiv.symm (y, 0)

theorem specialSectionQ0Zero_def (y : mtQ0) :
    specialSectionQ0Zero y = extLineBundleOverQ0Equiv.symm (y, 0) := by rfl

/-- Evaluating `P⁰ = -p̂ / (q - 1)²` along `Q⁰` (`q = 0`) at `p̂ = -κ₀` gives `+κ₀`
(repairing the `-κ₀` sign misprint at `main.tex` line 1465; cf. `boundaryP0_sign_counterexample`
in `Symmetries.lean`). -/
theorem coordP0_at_zero_neg_kappa0 (κ : SpectralData) :
    coordP0 0 (-κ.κ₀) = κ.κ₀ := by
  simp [coordP0_def]

/-- Special section `P⁰ = +κ₀` on `𝒬⁰ = 𝒪_{Q⁰}(D)` (repaired sign from `main.tex` line 1465,
matching `coordP0 0 (-κ.κ₀) = κ.κ₀` and `Symmetries.lean`). -/
def specialSectionQ0Kappa0 (κ : SpectralData) (y : mtQ0) :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ0} :=
  extLineBundleOverQ0Equiv.symm (y, κ.κ₀)

theorem specialSectionQ0Kappa0_def (κ : SpectralData) (y : mtQ0) :
    specialSectionQ0Kappa0 κ y = extLineBundleOverQ0Equiv.symm (y, κ.κ₀) := by rfl

/-- Special section `P¹ = 0` on `𝒬¹ = 𝒪_{Q¹}(D)` (`main.tex` line 1465). -/
def specialSectionQ1Zero (y : mtQ1) :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ1} :=
  extLineBundleOverQ1Equiv.symm (y, 0)

theorem specialSectionQ1Zero_def (y : mtQ1) :
    specialSectionQ1Zero y = extLineBundleOverQ1Equiv.symm (y, 0) := by rfl

/-- Special section `P¹ = -1` on `𝒬¹ = 𝒪_{Q¹}(D)` (`main.tex` line 1465). -/
def specialSectionQ1NegOne (y : mtQ1) :
    {p : ExtLineBundle // extLineBundleProj p ∈ mtQ1} :=
  extLineBundleOverQ1Equiv.symm (y, -1)

theorem specialSectionQ1NegOne_def (y : mtQ1) :
    specialSectionQ1NegOne y = extLineBundleOverQ1Equiv.symm (y, -1) := by rfl

/-- The special sections on `𝒬⁰` (`P⁰ = 0, +κ₀`) and `𝒬¹` (`P¹ = 0, -1`) are global sections of
`π`, matching `coordP0 0 (-κ.κ₀) = κ.κ₀` and everywhere disjoint whenever `κ.IsGeneric`. -/
theorem specialSections_properties (κ : SpectralData) (hκ : κ.IsGeneric) :
    (∀ y : mtQ0, extLineBundleProj (specialSectionQ0Zero y).1 = y.1) ∧
    (∀ y : mtQ0, extLineBundleProj (specialSectionQ0Kappa0 κ y).1 = y.1) ∧
    (∀ y : mtQ0, (extLineBundleOverQ0Equiv (specialSectionQ0Kappa0 κ y)).2 =
      coordP0 0 (-κ.κ₀)) ∧
    (∀ y : mtQ0, specialSectionQ0Zero y ≠ specialSectionQ0Kappa0 κ y) ∧
    (∀ y : mtQ1, extLineBundleProj (specialSectionQ1Zero y).1 = y.1) ∧
    (∀ y : mtQ1, extLineBundleProj (specialSectionQ1NegOne y).1 = y.1) ∧
    (∀ y : mtQ1, specialSectionQ1Zero y ≠ specialSectionQ1NegOne y) := by
  have hk0 : κ.κ₀ ≠ 0 := fun h0 ↦ ((isGenericSpectralData_def κ).mp hκ).1 ⟨0, by simpa using h0⟩
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro y
    simp only [specialSectionQ0Kappa0_def, Equiv.apply_symm_apply, coordP0_at_zero_neg_kappa0]
  · intro y h
    have hval := congrArg (fun p ↦ (extLineBundleOverQ0Equiv p).2) h
    simp only [specialSectionQ0Zero_def, specialSectionQ0Kappa0_def, Equiv.apply_symm_apply] at hval
    exact hk0 hval.symm
  · intro y h
    have hval := congrArg (fun p ↦ (extLineBundleOverQ1Equiv p).2) h
    simp only [specialSectionQ1Zero_def, specialSectionQ1NegOne_def, Equiv.apply_symm_apply] at hval
    norm_num at hval

theorem specialSections_benchmark :
    (∀ y : mtQ0, specialSectionQ0Zero y ≠ specialSectionQ0Kappa0 benchmarkSpectralData y) ∧
    (∀ y : mtQ1, specialSectionQ1Zero y ≠ specialSectionQ1NegOne y) :=
  let h := specialSections_properties benchmarkSpectralData benchmarkSpectralData_isGeneric
  ⟨h.2.2.2.1, h.2.2.2.2.2.2⟩

/-- **Proposition 4.22 (`main.tex` lines 1440–1454):** `𝒪_{M̃}(D)` has degree `0` and is globally
trivial over `Q⁰`, `Q¹`, `Q^∞`, and `A_∞`. -/
theorem prop_4_22_extDiv_trivial_on_boundary :
    picMTildeForm picMtExtDiv picMtQ0 = 0 ∧
    picMTildeForm picMtExtDiv picMtQ1 = 0 ∧
    picMTildeForm picMtExtDiv picMtQInf = 0 ∧
    picMTildeForm picMtExtDiv picMtAInf = 0 ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQ0} ≃ mtQ0 × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQ1} ≃ mtQ1 × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQInf} ≃ mtQInf × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtAInf} ≃ mtAInf × ℂ) :=
  ⟨picMTildeForm_extDiv_Q0, picMTildeForm_extDiv_Q1, picMTildeForm_extDiv_QInf,
   picMTildeForm_extDiv_AInf, ⟨extLineBundleOverQ0Equiv⟩, ⟨extLineBundleOverQ1Equiv⟩,
   ⟨extLineBundleOverQInfEquiv⟩, ⟨extLineBundleOverAInfEquiv⟩⟩

/-! ### Section 5: Compactified 3-Fold `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` and Proposition 4.24 -/

private theorem scaleP1Vec_ne_zero {c : ℂ} (hc : c ≠ 0) (z : P1Point) :
    ![c * z.rep 0, z.rep 1] ≠ 0 :=
  fun h0 ↦ z.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp (congrFun h0 0)).resolve_left hc
    · exact congrFun h0 1)

/-- Action of `c ∈ ℂ` on `ℙ¹_ℂ` scaling `[z₀ : z₁] ↦ [c z₀ : z₁]` for `c ≠ 0` (identity at `0`),
preserving `p1Zero = [0 : 1]` and `p1Inf = [1 : 0]`. -/
def scaleP1First (c : ℂ) (z : P1Point) : P1Point :=
  if hc : c ≠ 0 then mkP1 ![c * z.rep 0, z.rep 1] (scaleP1Vec_ne_zero hc z) else z

theorem scaleP1First_of_ne_zero {c : ℂ} (hc : c ≠ 0) (z : P1Point)
    (hv : (![c * z.rep 0, z.rep 1] : Fin 2 → ℂ) ≠ 0) :
    scaleP1First c z = mkP1 ![c * z.rep 0, z.rep 1] hv := by
  unfold scaleP1First; simp only [hc, ne_eq, not_false_eq_true, ↓reduceDIte]

theorem scaleP1First_one (z : P1Point) : scaleP1First 1 z = z := by
  unfold scaleP1First
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceDIte]
  conv_rhs => rw [← z.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]; simp [mul_comm]

theorem scaleP1First_mul {c₁ c₂ : ℂ} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (z : P1Point) :
    scaleP1First c₁ (scaleP1First c₂ z) = scaleP1First (c₁ * c₂) z := by
  unfold scaleP1First
  simp only [h₁, h₂, mul_ne_zero h₁ h₂, ne_eq, not_false_eq_true, ↓reduceDIte]
  obtain ⟨k, -, hrep⟩ := rep_mkP1' ![c₂ * z.rep 0, z.rep 1] (scaleP1Vec_ne_zero h₂ z)
  have h0 : (mkP1 ![c₂ * z.rep 0, z.rep 1] (scaleP1Vec_ne_zero h₂ z)).rep 0 = k * (c₂ * z.rep 0) :=
    by simpa using congrFun hrep 0
  have h1 : (mkP1 ![c₂ * z.rep 0, z.rep 1] (scaleP1Vec_ne_zero h₂ z)).rep 1 = k * z.rep 1 := by
    simpa using congrFun hrep 1
  rw [mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]; ring

theorem scaleP1First_p1Zero (c : ℂ) : scaleP1First c p1Zero = p1Zero := by
  unfold scaleP1First
  split_ifs with hc
  · obtain ⟨k, -, hrep⟩ := rep_mkP1' ![0, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)
    have h0 : p1Zero.rep 0 = 0 := by simpa [p1Zero_def] using congrFun hrep 0
    conv_rhs => rw [p1Zero_def]
    rw [mkP1_eq_iff_cross]; simp [h0]
  · rfl

theorem scaleP1First_p1Inf (c : ℂ) : scaleP1First c p1Inf = p1Inf := by
  unfold scaleP1First
  split_ifs with hc
  · obtain ⟨k, -, hrep⟩ := rep_mkP1' ![1, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    have h1 : p1Inf.rep 1 = 0 := by simpa [p1Inf_def] using congrFun hrep 1
    conv_rhs => rw [p1Inf_def]
    rw [mkP1_eq_iff_cross]; simp [h1]
  · rfl

/-- Disjoint union of the three trivialized `ℙ¹`-bundle charts of `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))`. -/
abbrev CompactThreefoldPre : Type :=
  Σ i : ExtChart, {y : BlowupMTilde // y ∈ extChartOpen i} × P1Point

/-- Gluing equivalence relation `(i, y, [z₀ : z₁]) ~ (j, y, [extCocycle j i y * z₀ : z₁])` defining
`X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` over `M̃`. -/
def compactThreefoldSetoid : Setoid CompactThreefoldPre where
  r a b := a.2.1.1 = b.2.1.1 ∧ b.2.2 = scaleP1First (extCocycle b.1 a.1 a.2.1.1) a.2.2
  iseqv :=
    { refl := fun a ↦ ⟨rfl, by rw [extCocycle_self, scaleP1First_one]⟩
      symm := fun {a b} ⟨hy, hz⟩ ↦
        ⟨hy.symm, by
          have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
          rw [← hy, hz, scaleP1First_mul (extCocycle_ne_zero a.2.1.2 hb)
            (extCocycle_ne_zero hb a.2.1.2), extCocycle_mul_symm a.2.1.2 hb, scaleP1First_one]⟩
      trans := fun {a b c} ⟨hy1, hz1⟩ ⟨hy2, hz2⟩ ↦
        ⟨hy1.trans hy2, by
          have hb : a.2.1.1 ∈ extChartOpen b.1 := hy1 ▸ b.2.1.2
          have hc : a.2.1.1 ∈ extChartOpen c.1 := (hy1.trans hy2) ▸ c.2.1.2
          rw [hz2, ← hy1, hz1, scaleP1First_mul (extCocycle_ne_zero hc hb)
            (extCocycle_ne_zero hb a.2.1.2), extCocycle_mul hc hb a.2.1.2]⟩ }

/-- Total space of the compactified 3-fold `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` over `M̃` (`main.tex` L285,
L1470). -/
abbrev CompactThreefoldX : Type := Quotient compactThreefoldSetoid

/-- Canonical projection `π : X → M̃`. -/
def compactThreefoldProj : CompactThreefoldX → BlowupMTilde :=
  Quotient.lift (fun a ↦ a.2.1.1) (fun _ _ h ↦ h.1)

@[simp]
theorem compactThreefoldProj_mk (i : ExtChart) (y : BlowupMTilde) (hy : y ∈ extChartOpen i)
    (z : P1Point) :
    compactThreefoldProj (Quotient.mk compactThreefoldSetoid ⟨i, ⟨y, hy⟩, z⟩) = y := by rfl

/-- The zero section `S_0 = M̃ ⊂ X` (`z = [0 : 1] = p1Zero`). -/
def zeroSectionX (y : BlowupMTilde) : CompactThreefoldX :=
  let h := extChartOpen_covers y
  Quotient.mk compactThreefoldSetoid ⟨h.choose, ⟨y, h.choose_spec⟩, p1Zero⟩

theorem zeroSectionX_eq_mk (i : ExtChart) {y : BlowupMTilde} (hy : y ∈ extChartOpen i) :
    zeroSectionX y = Quotient.mk compactThreefoldSetoid ⟨i, ⟨y, hy⟩, p1Zero⟩ :=
  Quotient.sound ⟨rfl, (scaleP1First_p1Zero _).symm⟩

theorem compactThreefoldProj_zeroSectionX (y : BlowupMTilde) :
    compactThreefoldProj (zeroSectionX y) = y := by rfl

/-- The infinity section `S_∞ = 𝒲 = ℙ(𝒪) ⊂ X` (`z = [1 : 0] = p1Inf`, `main.tex` line 285). -/
def infinitySectionX (y : BlowupMTilde) : CompactThreefoldX :=
  let h := extChartOpen_covers y
  Quotient.mk compactThreefoldSetoid ⟨h.choose, ⟨y, h.choose_spec⟩, p1Inf⟩

theorem infinitySectionX_eq_mk (i : ExtChart) {y : BlowupMTilde} (hy : y ∈ extChartOpen i) :
    infinitySectionX y = Quotient.mk compactThreefoldSetoid ⟨i, ⟨y, hy⟩, p1Inf⟩ :=
  Quotient.sound ⟨rfl, (scaleP1First_p1Inf _).symm⟩

theorem compactThreefoldProj_infinitySectionX (y : BlowupMTilde) :
    compactThreefoldProj (infinitySectionX y) = y := by rfl

theorem zeroSectionX_ne_infinitySectionX (y : BlowupMTilde) :
    zeroSectionX y ≠ infinitySectionX y := by
  obtain ⟨i, hi⟩ := extChartOpen_covers y
  rw [zeroSectionX_eq_mk i hi, infinitySectionX_eq_mk i hi]
  intro h
  have hz := (Quotient.exact h).2
  simp only [extCocycle_self, scaleP1First_one] at hz
  exact p1Zero_ne_p1Inf hz.symm

/-- Open embedding `𝒪_{M̃}(D) ↪ X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` sending `z ∈ ℂ` to `[z : 1] ∈ ℙ¹_ℂ`. -/
def extLineBundleToX : ExtLineBundle → CompactThreefoldX :=
  Quotient.lift
    (fun a ↦ Quotient.mk compactThreefoldSetoid
      ⟨a.1, a.2.1, mkP1 ![a.2.2, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)⟩)
    (fun a b ⟨hy, hz⟩ ↦ by
      apply Quotient.sound; refine ⟨hy, ?_⟩
      have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
      have hne := extCocycle_ne_zero hb a.2.1.2
      unfold scaleP1First
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte]
      have hv : ![a.2.2, 1] ≠ 0 := Function.ne_iff.mpr ⟨1, one_ne_zero⟩
      obtain ⟨k, -, hrep⟩ := rep_mkP1' ![a.2.2, 1] hv
      have h0 : (mkP1 ![a.2.2, 1] hv).rep 0 = k * a.2.2 := by simpa using congrFun hrep 0
      have h1 : (mkP1 ![a.2.2, 1] hv).rep 1 = k := by simpa using congrFun hrep 1
      rw [mkP1_eq_iff_cross]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, hz]; ring)

theorem extLineBundleToX_injective : Function.Injective extLineBundleToX := by
  intro p₁ p₂
  induction p₁ using Quotient.ind with
  | _ a =>
    induction p₂ using Quotient.ind with
    | _ b =>
      intro h
      obtain ⟨hy, hz⟩ := Quotient.exact h
      apply Quotient.sound; refine ⟨hy, ?_⟩
      have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
      have hne := extCocycle_ne_zero hb a.2.1.2
      unfold scaleP1First at hz
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceDIte] at hz
      have hv : ![a.2.2, 1] ≠ 0 := Function.ne_iff.mpr ⟨1, one_ne_zero⟩
      obtain ⟨k, hk, hrep⟩ := rep_mkP1' ![a.2.2, 1] hv
      have h0 : (mkP1 ![a.2.2, 1] hv).rep 0 = k * a.2.2 := by simpa using congrFun hrep 0
      have h1 : (mkP1 ![a.2.2, 1] hv).rep 1 = k := by simpa using congrFun hrep 1
      rw [mkP1_eq_iff_cross] at hz
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1] at hz
      have hsub : k * (b.2.2 - extCocycle b.1 a.1 a.2.1.1 * a.2.2) = 0 := by linear_combination hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hk)

theorem extLineBundleToX_ne_infinitySectionX (p : ExtLineBundle) (y : BlowupMTilde) :
    extLineBundleToX p ≠ infinitySectionX y := by
  induction p using Quotient.ind with
  | _ a =>
    intro h
    have hy : a.2.1.1 = y := congrArg compactThreefoldProj h
    subst hy
    rw [infinitySectionX_eq_mk a.1 a.2.1.2] at h
    have hz := (Quotient.exact h).2
    simp only [extCocycle_self, scaleP1First_one, p1Inf_def, mkP1_eq_iff_cross] at hz
    norm_num at hz

private def compactThreefoldCoord (i : ExtChart) : CompactThreefoldX → P1Point :=
  Quotient.lift
    (fun a ↦ by
      classical
      exact if a.2.1.1 ∈ extChartOpen i then
        scaleP1First (extCocycle i a.1 a.2.1.1) a.2.2
      else p1Zero)
    (fun a b ⟨hy, hz⟩ ↦ by
      classical
      rw [← hy]
      split_ifs with hi
      · have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
        rw [hz, scaleP1First_mul (extCocycle_ne_zero hi hb) (extCocycle_ne_zero hb a.2.1.2),
          extCocycle_mul hi hb a.2.1.2]
      · rfl)

/-- The compactified surface `𝒜_∞ = ℙ(𝒪_{A_∞} ⊕ 𝒪_{A_∞}(D)) ⊂ X` over `A_∞ ⊂ M̃` (L1473). -/
def surfaceAInfX : Set CompactThreefoldX := {p | compactThreefoldProj p ∈ mtAInf}

theorem surfaceAInfX_def : surfaceAInfX = {p | compactThreefoldProj p ∈ mtAInf} := by rfl

/-- Canonical isomorphism `mtAInf ≃ ℙ¹_ℂ` identifying `A_∞ = {(∞, q, ∞, ∞)}` with `ℙ¹_ℂ`. -/
def mtAInfEquivP1 : mtAInf ≃ P1Point where
  toFun y := y.1.q
  invFun q :=
    have hinf1 : p1Inf.rep 1 = 0 := by
      obtain ⟨_, -, ht⟩ := rep_mkP1' ![1, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
      simpa [p1Inf_def] using congrFun ht 1
    ⟨{ t := p1Inf, q := q, u := p1Inf, v := p1Inf
       h1 := by change p1Inf.rep 0 * q.rep 1 * p1Inf.rep 1 = _; simp [hinf1]
       h2 := by change p1Inf.rep 0 * q.rep 0 * p1Inf.rep 1 = _; simp [hinf1]
       h3 := by change p1Inf.rep 0 * p1Inf.rep 1 * q.rep 0 = _; simp [hinf1] },
     ⟨rfl, rfl, rfl⟩⟩
  left_inv y := Subtype.ext (by
    ext1
    · exact y.2.1.symm
    · rfl
    · exact y.2.2.1.symm
    · exact y.2.2.2.symm)
  right_inv _ := rfl

/-- **Proposition 4.24 (first part, `main.tex` line 1473):** explicit isomorphism
`𝒜_∞ = ℙ(𝒪_{A_∞} ⊕ 𝒪_{A_∞}(D)) ≃ ℙ¹_ℂ × ℙ¹_ℂ` (matching the `ℂ`-points of
`P1ProdP1 = AlgebraicGeometry.hirzebruchZero ℂ`). -/
def surfaceAInfXEquivP1ProdP1 : surfaceAInfX ≃ P1Point × P1Point where
  toFun p := (mtAInfEquivP1 ⟨compactThreefoldProj p.1, p.2⟩, compactThreefoldCoord .c1 p.1)
  invFun pq :=
    let y := mtAInfEquivP1.symm pq.1
    ⟨Quotient.mk compactThreefoldSetoid
      ⟨.c1, ⟨y.1, mtAInf_subset_extChartOpen_c1 y.2⟩, pq.2⟩, y.2⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    induction p using Quotient.ind with
    | _ a =>
      rcases a with ⟨j, ⟨y, hy⟩, z⟩
      have hi : y ∈ extChartOpen .c1 := mtAInf_subset_extChartOpen_c1 hp
      have hy' : (mtAInfEquivP1.symm (mtAInfEquivP1 ⟨y, hp⟩)).1 = y :=
        congrArg Subtype.val (mtAInfEquivP1.left_inv ⟨y, hp⟩)
      apply Subtype.ext; apply Quotient.sound
      refine ⟨hy', ?_⟩
      simp only [compactThreefoldProj_mk, hy']
      have hc : compactThreefoldCoord .c1 (Quotient.mk compactThreefoldSetoid ⟨j, ⟨y, hy⟩, z⟩) =
          scaleP1First (extCocycle .c1 j y) z := by
        classical
        change (if y ∈ extChartOpen .c1 then scaleP1First (extCocycle .c1 j y) z else p1Zero) = _
        simp only [hi, ↓reduceIte]
      rw [hc, scaleP1First_mul (extCocycle_ne_zero hy hi) (extCocycle_ne_zero hi hy),
        extCocycle_mul_symm hy hi, scaleP1First_one]
  right_inv pq := by
    refine Prod.ext (mtAInfEquivP1.right_inv pq.1) ?_
    classical
    let y := mtAInfEquivP1.symm pq.1
    change (if y.1 ∈ extChartOpen .c1 then scaleP1First (extCocycle .c1 .c1 y.1) pq.2
      else p1Zero) = pq.2
    simp only [mtAInf_subset_extChartOpen_c1 y.2, ↓reduceIte, extCocycle_self, scaleP1First_one]

/-- Horizontal fiber `C_a = ℙ¹ × {a} ⊂ 𝒜_∞ ⊂ X` for `a ∈ ℙ¹_ℂ` (`main.tex` line 1474). -/
def horizontalFiberAInf (a : P1Point) : Set CompactThreefoldX :=
  {p | ∃ h : p ∈ surfaceAInfX, (surfaceAInfXEquivP1ProdP1 ⟨p, h⟩).2 = a}

theorem horizontalFiberAInf_def (a : P1Point) :
    horizontalFiberAInf a =
      {p | ∃ h : p ∈ surfaceAInfX, (surfaceAInfXEquivP1ProdP1 ⟨p, h⟩).2 = a} := by rfl

/-- Distinct horizontal fibers `C_a, C_b ⊂ 𝒜_∞` are disjoint (matching
`AlgebraicGeometry.disjoint_range_hirzebruchZeroSection` on `P1ProdP1 = hirzebruchZero ℂ`). -/
theorem disjoint_horizontalFiberAInf {a b : P1Point} (hab : a ≠ b) :
    Disjoint (horizontalFiberAInf a) (horizontalFiberAInf b) := by
  rw [Set.disjoint_left]
  rintro p ⟨_, ha⟩ ⟨_, hb⟩
  exact hab (ha.symm.trans hb)

/-- The horizontal fiber `C_0 = ℙ¹ × {0}` coincides with `A_∞` inside `S_0 = M̃ ⊂ X` (L1474). -/
theorem horizontalFiberAInf_p1Zero_eq_zeroSectionX_AInf :
    horizontalFiberAInf p1Zero = zeroSectionX '' mtAInf := by
  ext p; constructor
  · rintro ⟨hp, h0⟩
    refine ⟨compactThreefoldProj p, hp, ?_⟩
    have hinv : (surfaceAInfXEquivP1ProdP1.symm (surfaceAInfXEquivP1ProdP1 ⟨p, hp⟩)).1 = p :=
      congrArg Subtype.val (surfaceAInfXEquivP1ProdP1.left_inv ⟨p, hp⟩)
    conv_rhs => rw [← hinv]
    change zeroSectionX (compactThreefoldProj p) =
      Quotient.mk compactThreefoldSetoid ⟨.c1, _, (surfaceAInfXEquivP1ProdP1 ⟨p, hp⟩).2⟩
    rw [h0, zeroSectionX_eq_mk .c1 (mtAInf_subset_extChartOpen_c1 hp)]
    have hy : (mtAInfEquivP1.symm (mtAInfEquivP1 ⟨compactThreefoldProj p, hp⟩)).1 =
        compactThreefoldProj p :=
      congrArg Subtype.val (mtAInfEquivP1.left_inv ⟨compactThreefoldProj p, hp⟩)
    exact Quotient.sound ⟨hy.symm, by rw [extCocycle_self, scaleP1First_one]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨hy, ?_⟩
    change compactThreefoldCoord .c1 (zeroSectionX y) = p1Zero
    rw [zeroSectionX_eq_mk .c1 (mtAInf_subset_extChartOpen_c1 hy)]
    classical
    change (if y ∈ extChartOpen .c1 then scaleP1First (extCocycle .c1 .c1 y) p1Zero
      else p1Zero) = p1Zero
    simp only [mtAInf_subset_extChartOpen_c1 hy, ↓reduceIte, extCocycle_self, scaleP1First_one]

/-- Picard group `Pic(X) ≅ Pic(M̃) × ℤ` of `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` in the basis `(π^* E, [S_∞])`,
where `(E, m)` represents `π^* E + m S_∞` (`S_0 ≡ S_∞ + π^* D`). -/
abbrev PicThreefoldX : Type := PicMTilde × ℤ

/-- Pullback class `π^* E` in `Pic(X)`. -/
def picXPullback (E : PicMTilde) : PicThreefoldX := (E, 0)

theorem picXPullback_def (E : PicMTilde) : picXPullback E = (E, 0) := by rfl

/-- Infinity section class `[S_∞] = [𝒲]` in `Pic(X)`. -/
def picXSInf : PicThreefoldX := (0, 1)

theorem picXSInf_def : picXSInf = (0, 1) := by rfl

/-- Zero section class `[S_0] = [M̃] = [S_∞] + π^* D` in `Pic(X)`. -/
def picXS0 : PicThreefoldX := (picMtExtDiv, 1)

theorem picXS0_def : picXS0 = (picMtExtDiv, 1) := by rfl

/-- Canonical class `K_X = π^* K_{M̃} - S_0 - S_∞ = π^* (K_{M̃} - D) - 2 S_∞` of `X`. -/
def picXCanonical : PicThreefoldX := (picMTildeCanonical - picMtExtDiv, -2)

theorem picXCanonical_def : picXCanonical = (picMTildeCanonical - picMtExtDiv, -2) := by rfl

theorem picXCanonical_eq_sub_sections :
    picXCanonical = picXPullback picMTildeCanonical - picXS0 - picXSInf := by decide

/-- Restriction `Pic(X) → Pic(M̃)` along `S_0 ≅ M̃`: `(π^* E + m S_∞)|_{S_0} = E`. -/
def picXRestrictS0 (L : PicThreefoldX) : PicMTilde := L.1

theorem picXRestrictS0_def (L : PicThreefoldX) : picXRestrictS0 L = L.1 := by rfl

/-- Restriction `Pic(X) → Pic(M̃)` along `S_∞ ≅ M̃`: `(π^* E + m S_∞)|_{S_∞} = E - m D`. -/
def picXRestrictSInf (L : PicThreefoldX) : PicMTilde := L.1 - L.2 • picMtExtDiv

theorem picXRestrictSInf_def (L : PicThreefoldX) :
    picXRestrictSInf L = L.1 - L.2 • picMtExtDiv := by rfl

/-- Normal bundle identities `S_0|_{S_0} = D`, `S_∞|_{S_0} = 0`, `S_0|_{S_∞} = 0`,
`S_∞|_{S_∞} = -D`. -/
theorem picX_section_restrictions :
    picXRestrictS0 picXS0 = picMtExtDiv ∧
    picXRestrictS0 picXSInf = 0 ∧
    picXRestrictSInf picXS0 = 0 ∧
    picXRestrictSInf picXSInf = -picMtExtDiv := by decide

/-- Adjunction formula `K_X|_{S_0} = K_{M̃} - S_0|_{S_0} = K_{M̃} - D` on `S_0 = M̃ ⊂ X` (L1475). -/
theorem picX_adjunction_S0 :
    picXRestrictS0 picXCanonical = picMTildeCanonical - picXRestrictS0 picXS0 ∧
    picXRestrictS0 (picXCanonical + picXS0) = picMTildeCanonical := by decide

/-- Intersection pairing `(L · C)_X = (L|_{S_0} · C)_{M̃}` with a curve `C ⊂ S_0 = M̃ ⊂ X`. -/
def picXIntersectS0Curve (L : PicThreefoldX) (C : PicMTilde) : ℤ :=
  picMTildeForm (picXRestrictS0 L) C

theorem picXIntersectS0Curve_def (L : PicThreefoldX) (C : PicMTilde) :
    picXIntersectS0Curve L C = picMTildeForm (picXRestrictS0 L) C := by rfl

/-- `K_X · A_∞ = (K_{M̃} · A_∞) - (D · A_∞) = 0 - 0 = 0` (`main.tex` lines 1477–1480). -/
theorem picXIntersectS0Curve_canonical_AInf :
    picXIntersectS0Curve picXCanonical picMtAInf = 0 := by
  rw [picXIntersectS0Curve_def, picX_adjunction_S0.1, picX_section_restrictions.1, map_sub,
    LinearMap.sub_apply, picMTildeForm_canonical_AInf, picMTildeForm_extDiv_AInf, sub_self]

/-- Erratum verification (`main.tex` line 1479): dropping the leading minus sign on `2(Q⁰ + A₀)`
yields a class distinct from `K_{M̃}` (cf. `picMTildeCanonical_eq_paper_formula`). -/
theorem picMTildeCanonical_ne_line1479_typo :
    picMTildeCanonical ≠
      (2 : ℤ) • (picMtQ0 + picMtA0) - picMtB01 - picMtBInf0 + picMtBInfInf := by decide

/-- `(𝒜_∞ · A_∞)_X = (π^* A_∞ · A_∞)_X = (A_∞)²_{M̃} = -2` (`main.tex` line 1484). -/
theorem picXIntersectS0Curve_surfaceAInf_AInf :
    picXIntersectS0Curve (picXPullback picMtAInf) picMtAInf = -2 := by
  rw [picXIntersectS0Curve_def, picXRestrictS0_def, picXPullback_def]
  exact picMTildeForm_AInf_self

/-- Intersection form `(a₁, b₁) · (a₂, b₂) = a₁ b₂ + b₁ a₂` on `Pic(ℙ¹ × ℙ¹) ≅ ℤ × ℤ`. -/
def p1ProdP1Form (u v : ℤ × ℤ) : ℤ := u.1 * v.2 + u.2 * v.1

theorem p1ProdP1Form_def (u v : ℤ × ℤ) : p1ProdP1Form u v = u.1 * v.2 + u.2 * v.1 := by rfl

/-- On `𝒜_∞ ≅ ℙ¹ × ℙ¹`, `(A_∞)²_{𝒜_∞} = 0`, matching `(𝒜_∞ · A_∞)_X = -2 - (A_∞)²_{𝒜_∞} = -2`. -/
theorem surfaceAInf_adjunction_self_intersection :
    p1ProdP1Form (1, 0) (1, 0) = 0 ∧
    picXIntersectS0Curve (picXPullback picMtAInf) picMtAInf =
      -2 - p1ProdP1Form (1, 0) (1, 0) := by
  refine ⟨by decide, ?_⟩
  rw [picXIntersectS0Curve_surfaceAInf_AInf]; decide

/-- Discrepancy equation `(K_X · A_∞) = 0 + α · (𝒜_∞ · A_∞)` for contracting `𝒜_∞` (L1481–1484). -/
def surfaceAInfDiscrepancyEq (α : ℚ) : Prop :=
  (picXIntersectS0Curve picXCanonical picMtAInf : ℚ) =
    0 + α * (picXIntersectS0Curve (picXPullback picMtAInf) picMtAInf : ℚ)

theorem surfaceAInfDiscrepancyEq_def (α : ℚ) :
    surfaceAInfDiscrepancyEq α =
      ((picXIntersectS0Curve picXCanonical picMtAInf : ℚ) =
        0 + α * (picXIntersectS0Curve (picXPullback picMtAInf) picMtAInf : ℚ)) := by rfl

theorem surfaceAInfDiscrepancyEq_iff (α : ℚ) : surfaceAInfDiscrepancyEq α ↔ α = 0 := by
  rw [surfaceAInfDiscrepancyEq_def, picXIntersectS0Curve_canonical_AInf,
    picXIntersectS0Curve_surfaceAInf_AInf]
  norm_num

/-- **Proposition 4.24 (`main.tex` lines 1469–1485):** `𝒜_∞ ≅ ℙ¹ × ℙ¹`, its horizontal fibers are
`K_X`-trivial (`(K_X · A_∞)_X = 0`), `(𝒜_∞ · A_∞)_X = -2`, and contracting `𝒜_∞` along its
horizontal fibers has unique discrepancy `α = 0` (strictly canonical singularities). -/
theorem prop_4_24_contract_AInf_canonical :
    Nonempty (surfaceAInfX ≃ P1Point × P1Point) ∧
    horizontalFiberAInf p1Zero = zeroSectionX '' mtAInf ∧
    picXRestrictS0 picXCanonical = picMTildeCanonical - picXRestrictS0 picXS0 ∧
    picXIntersectS0Curve picXCanonical picMtAInf = 0 ∧
    picXIntersectS0Curve (picXPullback picMtAInf) picMtAInf = -2 ∧
    p1ProdP1Form (1, 0) (1, 0) = 0 ∧
    (∀ α : ℚ, surfaceAInfDiscrepancyEq α ↔ α = 0) ∧
    (∃! α : ℚ, surfaceAInfDiscrepancyEq α) ∧
    (∀ α : ℚ, surfaceAInfDiscrepancyEq α → 0 ≤ α ∧ ¬ (0 < α)) :=
  ⟨⟨surfaceAInfXEquivP1ProdP1⟩, horizontalFiberAInf_p1Zero_eq_zeroSectionX_AInf,
   picX_adjunction_S0.1, picXIntersectS0Curve_canonical_AInf,
   picXIntersectS0Curve_surfaceAInf_AInf, surfaceAInf_adjunction_self_intersection.1,
   surfaceAInfDiscrepancyEq_iff,
   ⟨0, (surfaceAInfDiscrepancyEq_iff 0).mpr rfl,
     fun α h ↦ (surfaceAInfDiscrepancyEq_iff α).mp h⟩,
   fun α h ↦ by rw [(surfaceAInfDiscrepancyEq_iff α).mp h]; exact ⟨le_rfl, lt_irrefl 0⟩⟩

/-! ### Section 6: Introduction Theorem B (`\label{thm:B}`, `main.tex` lines 271–275) -/

/-- **Introduction Theorem B (`\label{thm:B}`, `main.tex` lines 271–275):**
The trivial line bundle `U = M × ℂ` extends to `M̃` as `𝒪_{M̃}(D)` (via the 3-chart cocycle
`extCocycle` and open embedding `openTrivialBundleEmbed`), where
`D = div(p̂) ≡ A₀ + 2 Q¹ + 2 B₀¹ - B_∞⁰ - B_∞^∞`. Moreover, `𝒪_{M̃}(D)` is trivial when restricted
to `Q⁰, Q¹, Q^∞` and to the `(-2)`-curve `A_∞`. -/
theorem intro_theorem_B :
    (∑ i : Fin 8, pHatSectionOrder i • picMtBoundary i) = picMtDivRaw ∧
    picMtDivRaw = picMtExtDiv ∧
    picMtExtDiv = picMtA0 + (2 : ℤ) • picMtQ1 + (2 : ℤ) • picMtB01 - picMtBInf0 - picMtBInfInf ∧
    Function.Injective openTrivialBundleEmbed ∧
    picMTildeForm picMtExtDiv picMtQ0 = 0 ∧
    picMTildeForm picMtExtDiv picMtQ1 = 0 ∧
    picMTildeForm picMtExtDiv picMtQInf = 0 ∧
    picMTildeForm picMtExtDiv picMtAInf = 0 ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQ0} ≃ mtQ0 × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQ1} ≃ mtQ1 × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtQInf} ≃ mtQInf × ℂ) ∧
    Nonempty ({p : ExtLineBundle // extLineBundleProj p ∈ mtAInf} ≃ mtAInf × ℂ) :=
  ⟨sum_pHatSectionOrder_eq_picMtDivRaw, picMtDivRaw_eq_picMtExtDiv, picMtExtDiv_def,
   openTrivialBundleEmbed_injective, picMTildeForm_extDiv_Q0, picMTildeForm_extDiv_Q1,
   picMTildeForm_extDiv_QInf, picMTildeForm_extDiv_AInf, ⟨extLineBundleOverQ0Equiv⟩,
   ⟨extLineBundleOverQ1Equiv⟩, ⟨extLineBundleOverQInfEquiv⟩, ⟨extLineBundleOverAInfEquiv⟩⟩

end

end Papers.arxiv_2511_04561
