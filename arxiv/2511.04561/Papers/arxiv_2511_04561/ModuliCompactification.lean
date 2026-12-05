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

public import Papers.arxiv_2511_04561.BoundaryConnectionsInfty
public import Papers.arxiv_2511_04561.CurveCompactificationA1
public import Papers.arxiv_2511_04561.ExtensionBundle
public import Papers.arxiv_2511_04561.OkamotoSurface
public import Papers.arxiv_2511_04561.PVConfluence
public import Papers.arxiv_2511_04561.Symmetries
public import Papers.arxiv_2511_04561.ThreefoldBlowup
public import Papers.arxiv_2511_04561.ThreefoldContraction
public import Papers.arxiv_2511_04561.ThreefoldFibers
public import Papers.arxiv_2511_04561.ThreefoldFibersInfty

import all Papers.arxiv_2511_04561.CurveBlowups
import all Papers.arxiv_2511_04561.ExtensionBundle
import all Papers.arxiv_2511_04561.OkamotoSurface
import all Papers.arxiv_2511_04561.ThreefoldBlowup
import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Compactified Moduli Space `Con̄^V_Θ`, Fibration `π : Con̄^V_Θ → ℙ¹`, Theorems C–D (`Section 4.5`)

Complete formalization of Section 4.5 (`\label{seccomp}`, lines 1487–1519) and Introduction
Theorems C and D (`\label{thm:fibtA}`, lines 284–300) of Mattia Morbello's paper
*Moduli space of connections on rational irregular curves* (`arXiv:2511.04561`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hirzebruch and Okamoto surface lattice invariants (`ruledBlowupForm`)**:
   explicit intersection forms for `𝔽₀` (`K² = 8`), `𝔽₁` (`K² = 8`), `Bl₂(𝔽₁)` (`K² = 6`),
   `Bl₄(𝔽₁)` (`K² = 4`), and `Bl₈(𝔽₂)` (`K² = 0`), matching the ruled components over `A_∞`,
   `A₀`, `B₀¹`, `B_∞⁰`, `B_∞^∞`, and generic fibers `t ∈ ℂˣ`.
2. **Threefold Okamoto divisor and `A_∞` blowup coordinates (`main.tex` lines 1491–1495)**:
   the threefold divisor `2[𝒮_∞] + [𝒬⁰] + [𝒬¹] + [𝒬^∞] + [ℰ⁺] + [ℰ⁻]` (together with its
   anticanonical fiber restriction recovering `Ok^V = -K_{Bl₈(𝔽₂)}`) and the blowup coordinates
   `P_∞⁺` and `P_∞⁻` for blowing up the sections `P¹ = 0, -1` in `𝒜_∞`, proved identical to
   `coordPInfPlus` and `coordPInfMinus` via `coord_relations_AInf`.
3. **Generic Okamoto fibers `π⁻¹(t) ≃ OkamotoModuliSpace κ t` and surjectivity**:
   for generic `κ` (`κ.κ₀ ≠ 0`, `κ.κInf ≠ 0`) and every `t ∈ ℂˣ`, explicit bijection between
   `{x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t}` and
   `OkamotoModuliSpace κ t = Bl₈(𝔽₂) \ Ok^V`, matching `openModuliEmbed` identically to
   `OkamotoModuliSpace.openPt` via `P⁰ = -p̂ / (q - 1)²`.
4. **Introduction Theorems C–D, Theorem 4.25 (`\label{thm:fibt}`), and Case-1 refinement**:
   wires unpunctured `BlowupThreefoldXTilde κ`, `CompactModuliSpace κ`, `moduliFibration`, both
   pre-blowup `𝔽₁` isomorphisms in `CompactThreefoldX` and true post-blowup full-preimage surface
   isomorphisms (`xTildeA0EquivBl4F1`, `xTildeB01EquivBl2InfNearF1`, `xTildeBInf0EquivBl4F1`,
   `xTildeBInfInfEquivBl4F1`, `ℱ_∞^± ≃ ℙ¹ × ℙ¹`), generic `OkamotoModuliSpace κ t`, and the
   explicit Case-1 special-fiber blow-up count counterexample (`K² = 4 ≠ 8, 6`).
5. **Concrete intended-domain joint non-vacuity witness**:
   `joint_main_theorems_benchmark_witness` simultaneously instantiates `benchmarkSpectralData`,
   Introduction Theorems A, B, C, D, Theorem 4.25, the Case-1 blow-up count counterexample,
   Proposition 4.26, `pvConnO0O2_isPVType`, `okamotoConnection_injective_of_isGeneric`, and
   `fiberOverCStarEquivOkamoto_openModuli` on `(t = 1, q = 2, pHat = 0)`.
-/

public section

open Complex Filter Matrix Topology
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### 1. Hirzebruch and Okamoto Surface Lattice Invariants -/

/-- Intersection bilinear form on `Pic(𝔽₀) = Pic(ℙ¹ × ℙ¹)` (`ruledBlowupForm 0 0`). -/
abbrev hirzebruchF0Form : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin 0 → ℤ)) :=
  ruledBlowupForm 0 0

/-- Intersection bilinear form on `Pic(𝔽₁)` (`ruledBlowupForm 1 0`). -/
abbrev hirzebruchF1Form : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin 0 → ℤ)) :=
  ruledBlowupForm 1 0

/-- Intersection bilinear form on `Pic(Bl₂(𝔽₁))` (`ruledBlowupForm 1 2`). -/
abbrev bl2F1Form : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin 2 → ℤ)) :=
  ruledBlowupForm 1 2

/-- Intersection bilinear form on `Pic(Bl₄(𝔽₁))` (`ruledBlowupForm 1 4`). -/
abbrev bl4F1Form : LinearMap.BilinForm ℤ ((ℤ × ℤ) × (Fin 4 → ℤ)) :=
  ruledBlowupForm 1 4

/-- Anticanonical degree `K_{𝔽₀}² = 8` for `𝒜_∞ ≅ 𝔽₀ = ℙ(𝒪 ⊕ 𝒪_{A_∞}(D))` (`D · A_∞ = 0`). -/
theorem hirzebruchF0_canonical_self :
    hirzebruchF0Form (ruledBlowupCanonical 0 0 0)
      (ruledBlowupCanonical 0 0 0) = 8 :=
  ruledBlowupForm_canonical_self 0 0 0

/-- Anticanonical degree `K_{𝔽₁}² = 8` for `𝒜₀ ≅ 𝔽₁ = ℙ(𝒪 ⊕ 𝒪_{A₀}(D))` (`D · A₀ = 1`). -/
theorem hirzebruchF1_canonical_self :
    hirzebruchF1Form (ruledBlowupCanonical 1 0 0)
      (ruledBlowupCanonical 1 0 0) = 8 :=
  ruledBlowupForm_canonical_self 1 0 0

/-- Negative section self-intersection `s₋² = -1` on `𝔽₁`. -/
theorem hirzebruchF1_negSection_self :
    hirzebruchF1Form (ruledBlowupNegSec 0) (ruledBlowupNegSec 0) = -1 :=
  ruledBlowupForm_negSec_self 1 0

/-- Fiber self-intersection `f² = 0` on `𝔽₁`. -/
theorem hirzebruchF1_fiber_self :
    hirzebruchF1Form (ruledBlowupFiber 0) (ruledBlowupFiber 0) = 0 :=
  ruledBlowupForm_fiber_self 1 0

/-- Anticanonical degree `K_{Bl₂(𝔽₁)}² = 6`. -/
theorem bl2F1_canonical_self :
    bl2F1Form (ruledBlowupCanonical 1 0 2)
      (ruledBlowupCanonical 1 0 2) = 6 :=
  ruledBlowupForm_canonical_self 1 0 2

/-- Anticanonical degree `K_{Bl₄(𝔽₁)}² = 4` for the full-preimage special-fiber surfaces
`xTildeA0`, `xTildeB01`, `xTildeBInf0`, and `xTildeBInfInf`. -/
theorem bl4F1_canonical_self :
    bl4F1Form (ruledBlowupCanonical 1 0 4)
      (ruledBlowupCanonical 1 0 4) = 4 :=
  ruledBlowupForm_canonical_self 1 0 4

/-- Exceptional `(-1)`-curves of `Bl₂(𝔽₁)` have self-intersection `-1`. -/
theorem bl2F1_exc_self (i : Fin 2) :
    bl2F1Form (ruledBlowupExc 2 i) (ruledBlowupExc 2 i) = -1 :=
  ruledBlowupForm_exc_self 1 2 i

/-- Anticanonical degree `K_{Bl₈(𝔽₂)}² = 0` for the generic Okamoto fiber `π⁻¹(t)` (`t ∈ ℂˣ`). -/
theorem bl8F2_canonical_self :
    bl8F2Form (ruledBlowupCanonical 2 0 8)
      (ruledBlowupCanonical 2 0 8) = 0 :=
  ruledBlowupForm_canonical_self 2 0 8

/-! ### 2. Threefold Okamoto Divisor and `A_∞` Blowup Coordinates (`main.tex` L1491–1495) -/

/-- The six irreducible hypersurface components appearing in the threefold Okamoto divisor
remark (`main.tex` lines 1491–1493): `𝒮_∞, 𝒬⁰, 𝒬¹, 𝒬^∞, ℰ⁺, ℰ⁻`. -/
inductive Okamoto3FoldComp : Type where
  | sInf : Okamoto3FoldComp
  | q0 : Okamoto3FoldComp
  | q1 : Okamoto3FoldComp
  | qInf : Okamoto3FoldComp
  | ePlus : Okamoto3FoldComp
  | eMinus : Okamoto3FoldComp
  deriving DecidableEq

/-- Literal threefold Okamoto divisor `2[𝒮_∞] + [𝒬⁰] + [𝒬¹] + [𝒬^∞] + [ℰ⁺] + [ℰ⁻]`
stated in the Remark (`main.tex` line 1492). -/
def okamotoDivisor3Fold : Okamoto3FoldComp → ℤ
  | .sInf => 2
  | .q0 => 1
  | .q1 => 1
  | .qInf => 1
  | .ePlus => 1
  | .eMinus => 1

/-- Anticanonical threefold Okamoto divisor `2[𝒮_∞] + [𝒬⁰] + 2[𝒬¹] + [𝒬^∞] + [ℰ⁺] + [ℰ⁻]`
carrying multiplicity `2` on `[𝒬¹]` so that its generic fiber restriction equals
`Ok^V = -K_{Bl₈(𝔽₂)}` (same support as `okamotoDivisor3Fold`). -/
def okamotoDivisor3FoldFull : Okamoto3FoldComp → ℤ
  | .sInf => 2
  | .q0 => 1
  | .q1 => 2
  | .qInf => 1
  | .ePlus => 1
  | .eMinus => 1

/-- Restriction of a threefold Okamoto divisor `c` to the generic fiber `Pic(Bl₈(𝔽₂))`
(`t ∈ ℂˣ`). -/
def restrictOkamoto3Fold (c : Okamoto3FoldComp → ℤ) : (ℤ × ℤ) × (Fin 8 → ℤ) :=
  c .sInf • okSectionInf + c .q0 • okFiberZero + c .q1 • okFiberOne +
    c .qInf • okFiberInfty + c .ePlus • okExcOnePlus + c .eMinus • okExcOneMinus

theorem restrictOkamoto3Fold_def (c : Okamoto3FoldComp → ℤ) :
    restrictOkamoto3Fold c =
      c .sInf • okSectionInf + c .q0 • okFiberZero + c .q1 • okFiberOne +
        c .qInf • okFiberInfty + c .ePlus • okExcOnePlus + c .eMinus • okExcOneMinus := by rfl

/-- Restricting `okamotoDivisor3Fold` to a generic fiber reproduces the literal `main.tex`
line 676 sum `okamotoDivisorPVPaper`, while restricting `okamotoDivisor3FoldFull` reproduces
the exact anticanonical `D₅⁽¹⁾` Okamoto divisor `okamotoDivisorPV = -K_{Bl₈(𝔽₂)}`. -/
theorem okamotoDivisor3Fold_restrict_generic :
    restrictOkamoto3Fold okamotoDivisor3Fold = okamotoDivisorPVPaper ∧
    restrictOkamoto3Fold okamotoDivisor3FoldFull = okamotoDivisorPV ∧
    ∀ comp : Okamoto3FoldComp,
      (okamotoDivisor3Fold comp ≠ 0 ↔ okamotoDivisor3FoldFull comp ≠ 0) := by
  refine ⟨?_, ?_, fun comp ↦ by cases comp <;> decide⟩
  · rw [restrictOkamoto3Fold_def, okamotoDivisorPVPaper_def]
    simp only [okamotoDivisor3Fold, one_zsmul]
  · rw [restrictOkamoto3Fold_def, okamotoDivisorPV_def]
    simp only [okamotoDivisor3FoldFull, one_zsmul]

/-- First blowup coordinate `P_∞⁺ = P¹ q / (T (q - 1)²)` for blowing up the section
`P¹ = 0` inside `𝒜_∞` (`main.tex` line 1494). -/
def blowupCoordPInfPlus (T q P1 : ℂ) : ℂ := P1 * q / (T * (q - 1) ^ 2)

theorem blowupCoordPInfPlus_def (T q P1 : ℂ) :
    blowupCoordPInfPlus T q P1 = P1 * q / (T * (q - 1) ^ 2) := by rfl

/-- Second blowup coordinate `P_∞⁻ = q (P¹ + 1) / (T (q - 1)²) - κ₁ / (q - 1)` for blowing up
the section `P¹ = -1` inside `𝒜_∞` (`main.tex` line 1494). -/
def blowupCoordPInfMinus (κ : SpectralData) (T q P1 : ℂ) : ℂ :=
  q * (P1 + 1) / (T * (q - 1) ^ 2) - κ.κ₁ / (q - 1)

theorem blowupCoordPInfMinus_def (κ : SpectralData) (T q P1 : ℂ) :
    blowupCoordPInfMinus κ T q P1 =
      q * (P1 + 1) / (T * (q - 1) ^ 2) - κ.κ₁ / (q - 1) := by rfl

/-- Under `P¹ = coordP1 (1 / T) q pHat`, the blowup coordinates `blowupCoordPInfPlus` and
`blowupCoordPInfMinus` coincide identically with `coordPInfPlus` and `coordPInfMinus` from
Section 4.3 (`coord_relations_AInf`). -/
theorem blowupCoords_AInf_eq (κ : SpectralData) {T q : ℂ} (hT : T ≠ 0) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (pHat : ℂ) :
    blowupCoordPInfPlus T q (coordP1 (1 / T) q pHat) = coordPInfPlus q pHat ∧
    blowupCoordPInfMinus κ T q (coordP1 (1 / T) q pHat) = coordPInfMinus κ T q pHat := by
  have h := coord_relations_AInf κ hT hq0 hq1 pHat
  exact ⟨h.1.symm, h.2.symm⟩

/-! ### 3. Generic Fiber `π⁻¹(t) ≃ OkamotoModuliSpace κ t` (`t ∈ ℂˣ`) & Surjectivity -/

private theorem rep_mkP1_mc (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

private def p1OfSlope_mc (z : ℂ) : P1Point := mkP1 ![1, z] (mkP1_one_w_ne_zero z)

private def p1Slope_mc (p : P1Point) : ℂ := p.rep 1 / p.rep 0

private abbrev p1AffineVal_mc (p : P1Point) : ℂ := p.rep 0 / p.rep 1

private theorem eq_p1Zero_of_rep_zero_mc {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]

private theorem eq_p1Inf_of_rep_one_mc {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

private theorem eq_p1One_of_rep_eq_mc {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

private theorem p1Zero_rep_mc {p : P1Point} (h : p = p1Zero) : p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  have h0 : p.rep 0 = 0 := by simpa using hmk
  exact ⟨h0, fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)⟩

private theorem p1Inf_rep_mc {p : P1Point} (h : p = p1Inf) : p.rep 1 = 0 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Inf := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Inf_def, mkP1_eq_iff_cross] at hmk
  have h1 : p.rep 1 = 0 := by simpa using hmk.symm
  exact ⟨h1, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)⟩

private theorem p1One_rep_mc {p : P1Point} (h : p = p1One) : p.rep 0 = p.rep 1 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1One := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1One_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = p.rep 1 := by simpa using hmk
  exact ⟨heq, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact h0; exact heq ▸ h0])⟩

private theorem p1OfComplex_rep_mc {p : P1Point} {c : ℂ} (h : p = p1OfComplex c) :
    p.rep 1 ≠ 0 ∧ p.rep 0 = c * p.rep 1 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1OfComplex c := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1OfComplex_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = c * p.rep 1 := by simpa [mul_comm] using hmk
  exact ⟨fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i <;> [simpa [h1] using heq; exact h1]), heq⟩

private theorem eq_p1OfComplex_iff_rep_mc {p : P1Point} (c : ℂ) :
    p = p1OfComplex c ↔ p.rep 0 = c * p.rep 1 := by
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]
  rw [p1OfComplex_def, mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm, one_mul]

private theorem p1OfComplex_p1AffineVal_mc {p : P1Point} (hp : p ≠ p1Inf) :
    p = p1OfComplex (p1AffineVal_mc p) := by
  have h1 : p.rep 1 ≠ 0 := fun h ↦ hp (eq_p1Inf_of_rep_one_mc h)
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]
  rw [p1OfComplex_def, mkP1_eq_iff_cross, p1AffineVal_mc]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; field_simp [h1]

private theorem p1AffineVal_p1OfComplex_mc (c : ℂ) : p1AffineVal_mc (p1OfComplex c) = c := by
  obtain ⟨h1, h0⟩ := p1OfComplex_rep_mc (p := p1OfComplex c) rfl
  rw [p1AffineVal_mc, h0]; exact mul_div_cancel_right₀ c h1

private theorem eq_p1OfSlope_iff_rep_mc {p : P1Point} (z : ℂ) :
    p = p1OfSlope_mc z ↔ p.rep 1 = z * p.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]; rw [p1OfSlope_mc, mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm, eq_comm]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private theorem p1OfSlope_rep_mc (z : ℂ) :
    (p1OfSlope_mc z).rep 0 ≠ 0 ∧ (p1OfSlope_mc z).rep 1 = z * (p1OfSlope_mc z).rep 0 := by
  have h1 : (p1OfSlope_mc z).rep 1 = z * (p1OfSlope_mc z).rep 0 :=
    (eq_p1OfSlope_iff_rep_mc z).mp rfl
  exact ⟨fun h0 ↦ (p1OfSlope_mc z).rep_ne_zero (funext fun i ↦ by
    fin_cases i <;> [exact h0; simp [h1, h0]]), h1⟩

private theorem eq_p1OfSlope_of_ne_p1Zero_mc {p : P1Point} (hp : p ≠ p1Zero) :
    p = p1OfSlope_mc (p1Slope_mc p) := by
  have h0 : p.rep 0 ≠ 0 := fun h0 ↦ hp (eq_p1Zero_of_rep_zero_mc h0)
  rw [eq_p1OfSlope_iff_rep_mc, p1Slope_mc]; exact (div_mul_cancel₀ _ h0).symm

private theorem p1Slope_p1OfSlope_mc (z : ℂ) : p1Slope_mc (p1OfSlope_mc z) = z := by
  obtain ⟨h0, h1⟩ := p1OfSlope_rep_mc z; rw [p1Slope_mc, h1]; exact mul_div_cancel_right₀ z h0

private theorem p1OfSlope_ne_p1Zero_mc (z : ℂ) : p1OfSlope_mc z ≠ p1Zero :=
  fun h ↦ (p1OfSlope_rep_mc z).1 (p1Zero_rep_mc h).1

private theorem p1_unique_of_cross_mc {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {e₁ e₂ : P1Point}
    (h₁ : a * e₁.rep 1 = b * e₁.rep 0) (h₂ : a * e₂.rep 1 = b * e₂.rep 0) : e₁ = e₂ := by
  conv_lhs => rw [← e₁.mk_rep, ← mkP1_def]
  conv_rhs => rw [← e₂.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linear_combination e₁.rep 0 * h₂ - e₂.rep 0 * h₁)
  · exact mul_left_cancel₀ hb (by linear_combination e₁.rep 1 * h₂ - e₂.rep 1 * h₁)

private theorem scaleP1First_eq_p1Inf_iff_mc {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First c p = p1Inf ↔ p = p1Inf :=
  ⟨fun h ↦ by
    have h' := congrArg (scaleP1First c⁻¹) h
    rwa [scaleP1First_mul (inv_ne_zero hc) hc, inv_mul_cancel₀ hc, scaleP1First_one,
      scaleP1First_p1Inf] at h',
   fun h ↦ h ▸ scaleP1First_p1Inf c⟩

private theorem y_h1_rep_mc (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 1 * y.u.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := by
  have h := y.h1; rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.u.mk_rep, ← mkP1_def, ← mkP1_def,
    ← mkP1_def] at h
  exact (incM1_mk y.t.rep y.q.rep y.u.rep y.t.rep_ne_zero y.q.rep_ne_zero y.u.rep_ne_zero).mp h

private theorem y_h2_rep_mc (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 0 * y.v.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := by
  have h := y.h2; rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.v.mk_rep, ← mkP1_def, ← mkP1_def,
    ← mkP1_def] at h
  exact (incM2_mk y.t.rep y.q.rep y.v.rep y.t.rep_ne_zero y.q.rep_ne_zero y.v.rep_ne_zero).mp h

private def xCoordC0 : CompactThreefoldX → P1Point :=
  Quotient.lift
    (fun a ↦ by
      classical
      exact if a.2.1.1 ∈ extChartOpen .c0 then scaleP1First (extCocycle .c0 a.1 a.2.1.1) a.2.2
      else p1Zero)
    (fun a b ⟨hy, hz⟩ ↦ by
      classical
      rw [← hy]; split_ifs with hi
      · have hb : a.2.1.1 ∈ extChartOpen b.1 := hy ▸ b.2.1.2
        rw [hz, scaleP1First_mul (extCocycle_ne_zero hi hb) (extCocycle_ne_zero hb a.2.1.2),
          extCocycle_mul hi hb a.2.1.2]
      · rfl)

private theorem xCoordC0_mk {y : BlowupMTilde} (hy : y ∈ extChartOpen .c0) (z : P1Point) :
    xCoordC0 (Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨y, hy⟩, z⟩) = z := by
  classical
  change (if y ∈ extChartOpen .c0 then scaleP1First (extCocycle .c0 .c0 y) z else p1Zero) = z
  simp only [hy, ↓reduceIte, extCocycle_self, scaleP1First_one]

private theorem xCoordC0_ne_p1Inf_of_not_W {x₀ : CompactThreefoldX}
    (hy : compactThreefoldProj x₀ ∈ extChartOpen .c0)
    (hW : x₀ ∉ Set.range infinitySectionX) : xCoordC0 x₀ ≠ p1Inf := by
  intro hinf
  induction x₀ using Quotient.ind with | _ a =>
  rcases a with ⟨j, ⟨y, hyj⟩, z⟩
  rw [compactThreefoldProj_mk] at hy
  classical
  change (if y ∈ extChartOpen .c0 then scaleP1First (extCocycle .c0 j y) z else p1Zero) =
    p1Inf at hinf
  simp only [hy, ↓reduceIte] at hinf
  have hzinf : z = p1Inf := (scaleP1First_eq_p1Inf_iff_mc (extCocycle_ne_zero hy hyj) z).mp hinf
  exact hW ⟨y, by rw [infinitySectionX_eq_mk j hyj, hzinf]⟩

private theorem compactThreefold_eq_of_c0 {x₀ x₁ : CompactThreefoldX}
    (hproj : compactThreefoldProj x₀ = compactThreefoldProj x₁)
    (hy0 : compactThreefoldProj x₀ ∈ extChartOpen .c0) (hc : xCoordC0 x₀ = xCoordC0 x₁) :
    x₀ = x₁ := by
  induction x₀ using Quotient.ind with | _ a =>
  induction x₁ using Quotient.ind with | _ b =>
  rcases a with ⟨ia, ⟨ya, hya⟩, za⟩; rcases b with ⟨ib, ⟨yb, hyb⟩, zb⟩
  rw [compactThreefoldProj_mk, compactThreefoldProj_mk] at hproj
  rw [compactThreefoldProj_mk] at hy0
  subst hproj
  classical
  change (if ya ∈ extChartOpen .c0 then scaleP1First (extCocycle .c0 ia ya) za else p1Zero) =
    (if ya ∈ extChartOpen .c0 then scaleP1First (extCocycle .c0 ib ya) zb else p1Zero) at hc
  simp only [hy0, ↓reduceIte] at hc
  apply Quotient.sound; refine ⟨rfl, ?_⟩
  have hmul := congrArg (scaleP1First (extCocycle ib .c0 ya)) hc
  rw [scaleP1First_mul (extCocycle_ne_zero hyb hy0) (extCocycle_ne_zero hy0 hya),
    extCocycle_mul hyb hy0 hya,
    scaleP1First_mul (extCocycle_ne_zero hyb hy0) (extCocycle_ne_zero hy0 hyb),
    extCocycle_mul_symm hyb hy0, scaleP1First_one] at hmul
  exact hmul.symm

private theorem inftyBranchPlus_sub_minus_mc (κ : SpectralData) :
    inftyBranchPlus κ - inftyBranchMinus κ = κ.κInf := by
  have hadd : inftyBranchPlus κ + inftyBranchMinus κ = -(κ.κ₀ + κ.κ₁ - 1) := by
    linear_combination (pvOmegaZero_res_infty_eigen κ 1).1 - (pvOmegaZero_res_infty_eigen κ 0).1
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ 1 1 (inftyBranchPlus κ) 0 0
  have hc₁ : inftyBranchPlus κ ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * inftyBranchPlus κ + κ.rhoV = 0 :=
    (pvOmegaZero_res_infty_eigen κ (inftyBranchPlus κ)).2.mpr (Or.inl rfl)
  have hL := tendsto_nhds_unique hg ((confl_infty_tendsto_plus κ 1 1 0 0).congr'
    (by filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]))
  linear_combination hL - 2 * hc₁ - hadd

private def mtQ0Pt (t : ℂˣ) : BlowupMTilde where
  t := p1OfComplex t
  q := p1Zero
  u := mkP1 ![t.1, -1] (Function.ne_iff.mpr ⟨1, by norm_num⟩)
  v := p1Zero
  h1 := by
    change (p1OfComplex t).rep 0 * p1Zero.rep 1 * _ = _
    obtain ⟨_, ht0⟩ := p1OfComplex_rep_mc (p := p1OfComplex t) rfl
    obtain ⟨hz0, _⟩ := p1Zero_rep_mc rfl
    obtain ⟨cu, _, hurep⟩ := rep_mkP1_mc ![t.1, -1] (Function.ne_iff.mpr ⟨1, by norm_num⟩)
    have h0 : (mkP1 ![t.1, -1] (Function.ne_iff.mpr ⟨1, by norm_num⟩)).rep 0 = cu * t.1 := by
      simpa using congrFun hurep 0
    have h1 : (mkP1 ![t.1, -1] (Function.ne_iff.mpr ⟨1, by norm_num⟩)).rep 1 = cu * (-1) := by
      simpa using congrFun hurep 1
    rw [ht0, hz0, zero_sub, h0, h1]; ring
  h2 := by
    change (p1OfComplex t).rep 0 * p1Zero.rep 0 * p1Zero.rep 1 = _
    obtain ⟨hz0, _⟩ := p1Zero_rep_mc rfl; simp [hz0]
  h3 := by
    change _ * p1Zero.rep 1 * p1Zero.rep 0 = p1Zero.rep 0 * _ * p1Zero.rep 1
    obtain ⟨hz0, _⟩ := p1Zero_rep_mc rfl; simp [hz0]

private theorem mtQ0Pt_eq_of {t : ℂˣ} {y : BlowupMTilde} (ht : y.t = p1OfComplex t)
    (hq : y.q = p1Zero) : y = mtQ0Pt t := by
  obtain ⟨ht1, ht0⟩ := p1OfComplex_rep_mc ht; obtain ⟨hq0, hq1⟩ := p1Zero_rep_mc hq
  have hv : y.v = p1Zero := by
    have hh2 := y_h2_rep_mc y; rw [hq0, zero_sub, mul_zero, zero_mul] at hh2
    exact eq_p1Zero_of_rep_zero_mc
      ((mul_eq_zero.mp hh2.symm).resolve_left (mul_ne_zero ht1 (neg_ne_zero.mpr hq1)))
  have hu : y.u = mkP1 ![t.1, -1] (Function.ne_iff.mpr ⟨1, by norm_num⟩) := by
    have hh1 := y_h1_rep_mc y; rw [ht0, hq0, zero_sub] at hh1
    have hmul := mul_left_cancel₀ (mul_ne_zero ht1 hq1)
      (by linear_combination hh1 : (y.t.rep 1 * y.q.rep 1) * (t.1 * y.u.rep 1) =
        (y.t.rep 1 * y.q.rep 1) * (-y.u.rep 0))
    conv_lhs => rw [← y.u.mk_rep, ← mkP1_def]
    rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -hmul
  ext1 <;> [exact ht; exact hq; exact hu; exact hv]

private def mtQInfPt (t : ℂˣ) : BlowupMTilde where
  t := p1OfComplex t
  q := p1Inf
  u := p1Zero
  v := p1OfComplex t
  h1 := by
    change (p1OfComplex t).rep 0 * p1Inf.rep 1 * p1Zero.rep 1 = _
    obtain ⟨hz0, _⟩ := p1Zero_rep_mc rfl; obtain ⟨hq1, _⟩ := p1Inf_rep_mc rfl; simp [hz0, hq1]
  h2 := by
    change (p1OfComplex t).rep 0 * p1Inf.rep 0 * (p1OfComplex t).rep 1 = _
    obtain ⟨hq1, _⟩ := p1Inf_rep_mc rfl
    obtain ⟨_, ht0⟩ := p1OfComplex_rep_mc (p := p1OfComplex t) rfl; rw [hq1, sub_zero, ht0]; ring
  h3 := by
    change p1Zero.rep 0 * _ * p1Inf.rep 0 = _
    obtain ⟨hz0, _⟩ := p1Zero_rep_mc rfl; obtain ⟨hq1, _⟩ := p1Inf_rep_mc rfl; simp [hz0, hq1]

private theorem mtQInfPt_eq_of {t : ℂˣ} {y : BlowupMTilde} (ht : y.t = p1OfComplex t)
    (hq : y.q = p1Inf) : y = mtQInfPt t := by
  obtain ⟨ht1, ht0⟩ := p1OfComplex_rep_mc ht; obtain ⟨hq1, hq0⟩ := p1Inf_rep_mc hq
  have hu : y.u = p1Zero := by
    have hh1 := y_h1_rep_mc y; rw [hq1, sub_zero, mul_zero, zero_mul] at hh1
    exact eq_p1Zero_of_rep_zero_mc ((mul_eq_zero.mp hh1.symm).resolve_left (mul_ne_zero ht1 hq0))
  have hv : y.v = p1OfComplex t := by
    have hh2 := y_h2_rep_mc y; rw [ht0, hq1, sub_zero] at hh2
    have hmul := mul_left_cancel₀ (mul_ne_zero ht1 hq0)
      (by linear_combination hh2 : (y.t.rep 1 * y.q.rep 0) * (t.1 * y.v.rep 1) =
        (y.t.rep 1 * y.q.rep 0) * y.v.rep 0)
    exact (eq_p1OfComplex_iff_rep_mc t.1).mpr hmul.symm
  ext1 <;> [exact ht; exact hq; exact hu; exact hv]

private def mtQ1Pt (t : ℂˣ) : BlowupMTilde where
  t := p1OfComplex t
  q := p1One
  u := p1Inf
  v := p1Inf
  h1 := by
    change (p1OfComplex t).rep 0 * p1One.rep 1 * p1Inf.rep 1 = _
    obtain ⟨hq01, _⟩ := p1One_rep_mc rfl; obtain ⟨hi1, _⟩ := p1Inf_rep_mc rfl; simp [hq01, hi1]
  h2 := by
    change (p1OfComplex t).rep 0 * p1One.rep 0 * p1Inf.rep 1 = _
    obtain ⟨hq01, _⟩ := p1One_rep_mc rfl; obtain ⟨hi1, _⟩ := p1Inf_rep_mc rfl; simp [hq01, hi1]
  h3 := by
    change p1Inf.rep 0 * p1Inf.rep 1 * p1One.rep 0 = _
    obtain ⟨hq01, _⟩ := p1One_rep_mc rfl; rw [hq01]

private theorem mtQ1Pt_eq_of {t : ℂˣ} {y : BlowupMTilde} (ht : y.t = p1OfComplex t)
    (hq : y.q = p1One) : y = mtQ1Pt t := by
  obtain ⟨ht1, ht0⟩ := p1OfComplex_rep_mc ht; obtain ⟨hq01, hq0⟩ := p1One_rep_mc hq
  have ht0' : y.t.rep 0 ≠ 0 := by rw [ht0]; exact mul_ne_zero t.ne_zero ht1
  have hq1 : y.q.rep 1 ≠ 0 := hq01 ▸ hq0
  have hh1 := y_h1_rep_mc y; rw [hq01, sub_self, mul_zero, zero_mul] at hh1
  have hh2 := y_h2_rep_mc y; rw [hq01, sub_self, mul_zero, zero_mul] at hh2
  have hu : y.u = p1Inf :=
    eq_p1Inf_of_rep_one_mc ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0' hq1))
  have hv : y.v = p1Inf :=
    eq_p1Inf_of_rep_one_mc ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0' hq1))
  ext1 <;> [exact ht; exact hq; exact hu; exact hv]

private theorem embedOpenCurve_eq_of_tq {t : ℂˣ} {q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}} {y : BlowupMTilde}
    (ht : y.t = p1OfComplex t) (hq : y.q = p1OfComplex q.1) :
    y = embedOpenCurve (openModuliCurveOfParams ⟨t, q, 0⟩) := by
  let y' := embedOpenCurve (openModuliCurveOfParams ⟨t, q, 0⟩)
  have ht' : y'.t = p1OfComplex t := rfl; have hq' : y'.q = p1OfComplex q.1 := rfl
  have h_uv : ∀ y₀ : BlowupMTilde, y₀.t = p1OfComplex t → y₀.q = p1OfComplex q.1 →
      t.1 * y₀.u.rep 1 = (q.1 - 1) * y₀.u.rep 0 ∧
      (t.1 * q.1) * y₀.v.rep 1 = (q.1 - 1) * y₀.v.rep 0 := fun y₀ ht₀ hq₀ ↦ by
    obtain ⟨ht1, ht0⟩ := p1OfComplex_rep_mc ht₀; obtain ⟨hq1, hq0⟩ := p1OfComplex_rep_mc hq₀
    have h1 := y_h1_rep_mc y₀; have h2 := y_h2_rep_mc y₀; rw [ht0, hq0] at h1 h2
    exact ⟨mul_left_cancel₀ (mul_ne_zero ht1 hq1) (by linear_combination h1),
      mul_left_cancel₀ (mul_ne_zero ht1 hq1) (by linear_combination h2)⟩
  have hy := h_uv y ht hq; have hy' := h_uv y' ht' hq'
  ext1 <;> [exact ht.trans ht'.symm; exact hq.trans hq'.symm;
    exact p1_unique_of_cross_mc (Or.inl t.ne_zero) hy.1 hy'.1;
    exact p1_unique_of_cross_mc (Or.inl (mul_ne_zero t.ne_zero q.2.1)) hy.2 hy'.2]

private theorem generic_q0_chart {κ : SpectralData} {t : ℂˣ} {x : BlowupThreefoldXTilde κ}
    (ht : (compactThreefoldProj (xTildeProj x)).t = p1OfComplex t)
    (hq : (compactThreefoldProj (xTildeProj x)).q = p1Zero) :
    ∃ a : XTildeChartQ0Fin κ, x = Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∧
      a.y = mtQ0Pt t := by
  have hy_eq := mtQ0Pt_eq_of ht hq
  have hyQ0 : compactThreefoldProj (xTildeProj x) ∈ mtQ0 := hy_eq ▸ ⟨rfl, rfl⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | b | a | a | a | a | a
  · exact ⟨a, rfl, hy_eq⟩
  · have hby : b.y = mtQ0Pt t := by
      simpa [xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk] using hy_eq
    obtain ⟨a, ha, hay, _⟩ := q0InfToQ0Fin b (hby ▸ ⟨rfl, rfl⟩)
      (fun hB ↦ p1OfComplex_ne_inf t ((congrArg BlowupMTilde.t hby).symm.trans hB.1))
    exact ⟨a, ha.symm, hay.trans hby⟩
  · exact absurd hyQ0 (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hyQ0 (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
  · have hc1 := a.hy.1; simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union] at hc1
    exact absurd hyQ0 (fun h ↦ hc1 (Or.inl (Or.inr h)))
  · have hc1 := a.hy; simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union] at hc1
    exact absurd hyQ0 (fun h ↦ hc1 (Or.inl (Or.inr h)))
  · exact absurd hyQ0 (fun h ↦ a.hx (Or.inl (Or.inl (Or.inl h))))

private theorem generic_qInf_chart {κ : SpectralData} {t : ℂˣ} {x : BlowupThreefoldXTilde κ}
    (ht : (compactThreefoldProj (xTildeProj x)).t = p1OfComplex t)
    (hq : (compactThreefoldProj (xTildeProj x)).q = p1Inf) :
    ∃ a : XTildeChartQInfFin κ, x = Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∧
      a.y = mtQInfPt t := by
  have hy_eq := mtQInfPt_eq_of ht hq
  have hyQI : compactThreefoldProj (xTildeProj x) ∈ mtQInf := hy_eq ▸ ⟨rfl, rfl⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | b | a | a | a
  · exact absurd hyQI (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hyQI (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
  · exact ⟨a, rfl, hy_eq⟩
  · have hby : b.y = mtQInfPt t := by
      simpa [xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk] using hy_eq
    obtain ⟨a, ha, hay, _⟩ := qInfInfToQInfFin b (hby ▸ ⟨rfl, rfl⟩)
      (fun hB ↦ p1OfComplex_ne_inf t ((congrArg BlowupMTilde.t hby).symm.trans hB.1))
    exact ⟨a, ha.symm, hay.trans hby⟩
  · have hc1 := a.hy.1; simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union] at hc1
    exact absurd hyQI (fun h ↦ hc1 (Or.inr h))
  · have hc1 := a.hy; simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union] at hc1
    exact absurd hyQI (fun h ↦ hc1 (Or.inr h))
  · exact absurd hyQI (fun h ↦ a.hx (Or.inl (Or.inr h)))

private theorem generic_q1_chart {κ : SpectralData} {t : ℂˣ} {x : BlowupThreefoldXTilde κ}
    (ht : (compactThreefoldProj (xTildeProj x)).t = p1OfComplex t)
    (hq : (compactThreefoldProj (xTildeProj x)).q = p1One) :
    ∃ a : XTildeChartQ1 κ, x = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
      a.y = mtQ1Pt t := by
  have hy_eq := mtQ1Pt_eq_of ht hq
  have hyQ1 : compactThreefoldProj (xTildeProj x) ∈ mtQ1 := hy_eq ▸ ⟨rfl, rfl, rfl⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd hyQ1 (fun h ↦ a.hy.1 (Or.inl (Or.inr h)))
  · exact absurd hyQ1 (fun h ↦ a.hy.1 (Or.inl (Or.inr h)))
  · exact absurd hyQ1 (fun h ↦ a.hy.1 (Or.inl (Or.inr h)))
  · exact absurd hyQ1 (fun h ↦ a.hy.1 (Or.inl (Or.inr h)))
  · exact ⟨a, rfl, hy_eq⟩
  · rcases a.hyDom with ⟨hnot, _⟩ | hAI
    · exact absurd hyQ1 hnot
    · exact absurd (ht.symm.trans hAI.1) (p1OfComplex_ne_inf t)
  · exact absurd hyQ1 (fun h ↦ a.hx (Or.inl (Or.inl (Or.inr h))))

private theorem notMem_div_of_parts_mc {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hW : x ∉ strictWX κ) (hQ0 : x ∉ strictQ0X κ) (hQI : x ∉ strictQInfX κ)
    (hQ1 : compactThreefoldProj (xTildeProj x) ∉ mtQ1)
    (hAI : compactThreefoldProj (xTildeProj x) ∉ mtAInf) :
    x ∉ okamotoThreefoldDivisorSet κ := by
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨⟨hW, hQ0⟩, hQI⟩, notMem_strictQ1X_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1PlusX_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1MinusX_of_notMem_mtQ1 hQ1⟩, notMem_strictAInfX_of_notMem_mtAInf hAI⟩

private theorem generic_q0_notMem_divisor {κ : SpectralData} {a : XTildeChartQ0Fin κ} {t : ℂˣ}
    (hay : a.y = mtQ0Pt t) (hz : a.z = p1Zero ∨ a.z = p1OfComplex κ.κ₀)
    (hp : a.z = p1Zero → a.eQ0Plus ≠ p1Zero)
    (hm : a.z = p1OfComplex κ.κ₀ → a.eQ0Minus ≠ p1Zero) :
    Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∉ okamotoThreefoldDivisorSet κ := by
  have hyQ0 : a.y ∈ mtQ0 := hay ▸ ⟨rfl, rfl⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q0Fin a))) =
      mtQ0Pt t := by rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk, hay]
  have hzinf : a.z ≠ p1Inf := hz.elim (fun h ↦ h ▸ p1Zero_ne_p1Inf)
    (fun h ↦ h ▸ p1OfComplex_ne_inf κ.κ₀)
  refine notMem_div_of_parts_mc
    (notMem_strictWX_of_chart .c0 a.hy.1 hzinf (by rw [xTildeProj_mk, xTildePreProj_q0Fin]))
    (fun hQ0 ↦ ?_)
    (notMem_strictQInfX_of_notMem_mtQInf (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf h.1))
    (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1One h.1)
    (by rw [hproj]; exact fun h ↦ p1OfComplex_ne_inf t h.1)
  rcases (mem_strictQ0X_q0Fin_iff a hyQ0).mp hQ0 with hc | hc | hc
  · exact hz.elim hc.1 hc.2
  · exact hp hc.1 hc.2
  · exact hm hc.1 hc.2

private theorem generic_qInf_notMem_divisor {κ : SpectralData} {a : XTildeChartQInfFin κ} {t : ℂˣ}
    (hay : a.y = mtQInfPt t)
    (hz : a.z = p1OfComplex (-inftyBranchPlus κ) ∨ a.z = p1OfComplex (-inftyBranchMinus κ))
    (hp : a.z = p1OfComplex (-inftyBranchPlus κ) → a.eQInfPlus ≠ p1Zero)
    (hm : a.z = p1OfComplex (-inftyBranchMinus κ) → a.eQInfMinus ≠ p1Zero) :
    Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∉ okamotoThreefoldDivisorSet κ := by
  have hyQI : a.y ∈ mtQInf := hay ▸ ⟨rfl, rfl⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.qInfFin a))) =
      mtQInfPt t := by rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk, hay]
  have hzinf : a.z ≠ p1Inf := hz.elim (fun h ↦ h ▸ p1OfComplex_ne_inf _)
    (fun h ↦ h ▸ p1OfComplex_ne_inf _)
  refine notMem_div_of_parts_mc
    (notMem_strictWX_of_chart .c0 a.hy.1 hzinf (by rw [xTildeProj_mk, xTildePreProj_qInfFin]))
    (notMem_strictQ0X_of_notMem_mtQ0 (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf h.1.symm))
    (fun hQI ↦ ?_)
    (by rw [hproj]; exact fun h ↦ p1One_ne_p1Inf h.1.symm)
    (by rw [hproj]; exact fun h ↦ p1OfComplex_ne_inf t h.1)
  rcases (mem_strictQInfX_qInfFin_iff a hyQI).mp hQI with hc | hc | hc
  · exact hz.elim hc.1 hc.2
  · exact hp hc.1 hc.2
  · exact hm hc.1 hc.2

private theorem generic_q1_notMem_divisor {κ : SpectralData} {a : XTildeChartQ1 κ} {t : ℂˣ}
    (hay : a.y = mtQ1Pt t) (hz : a.z = p1Zero ∨ a.z = p1OfComplex (-1))
    (hp : a.z = p1Zero → a.e10Plus = p1Inf ∧ a.e11Plus ≠ p1Zero)
    (hm : a.z = p1OfComplex (-1) → a.e10Minus = p1OfSlope_mc κ.κ₁ ∧ a.e11Minus ≠ p1Zero) :
    Quotient.mk (xTildeSetoid κ) (.q1 a) ∉ okamotoThreefoldDivisorSet κ := by
  have hyQ1 : a.y ∈ mtQ1 := hay ▸ ⟨rfl, rfl, rfl⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q1 a))) =
      mtQ1Pt t := by rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk, hay]
  have hzinf : a.z ≠ p1Inf := hz.elim (fun h ↦ h ▸ p1Zero_ne_p1Inf)
    (fun h ↦ h ▸ p1OfComplex_ne_inf (-1))
  have hW := notMem_strictWX_of_chart (κ := κ) .c1 a.hy.1 hzinf
    (by rw [xTildeProj_mk, xTildePreProj_q1])
  have hQ0 : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q1 a))) ∉
      mtQ0 := by rw [hproj]; exact fun h ↦ p1Zero_ne_p1One h.1.symm
  have hQI : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q1 a))) ∉
      mtQInf := by rw [hproj]; exact fun h ↦ p1One_ne_p1Inf h.1
  have hAI : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q1 a))) ∉
      mtAInf := by rw [hproj]; exact fun h ↦ p1OfComplex_ne_inf t h.1
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  refine ⟨⟨⟨⟨⟨⟨hW, notMem_strictQ0X_of_notMem_mtQ0 hQ0⟩, notMem_strictQInfX_of_notMem_mtQInf hQI⟩,
    ?_⟩, ?_⟩, ?_⟩, notMem_strictAInfX_of_notMem_mtAInf hAI⟩
  · rintro ⟨b, hb, _, hc⟩
    have hb_eq := xTilde_q1_unique hyQ1 hb; subst hb_eq
    rcases hc with ⟨h1, h2⟩ | ⟨h0, hep⟩ | ⟨hk, hem⟩
    · exact hz.elim h1 h2
    · exact p1Zero_ne_p1Inf (hep ▸ (hp h0).1)
    · exact p1OfSlope_ne_p1Zero_mc κ.κ₁ ((hm hk).1 ▸ hem)
  · rintro ⟨b, hb, _, hz0, hc⟩
    have hb_eq := xTilde_q1_unique hyQ1 hb; subst hb_eq
    exact hc.elim (fun h ↦ h (hp hz0).1) (hp hz0).2
  · rintro ⟨b, hb, _, hz1, hc⟩
    have hb_eq := xTilde_q1_unique hyQ1 hb; subst hb_eq
    exact hc.elim (fun h ↦ h (hm hz1).1) (hm hz1).2

private theorem mtQ0Pt_dom (t : ℂˣ) :
    mtQ0Pt t ∈ extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf) :=
  ⟨mtQ0_subset_extChartOpen_c0 ⟨rfl, rfl⟩, fun h ↦ h.elim (fun h' ↦ h'.elim
    (fun hQ ↦ p1Zero_ne_p1Inf hQ.1) (fun hB ↦ p1OfComplex_ne_inf t hB.1))
    (fun hB ↦ p1OfComplex_ne_inf t hB.1)⟩

private theorem mtQ1Pt_dom (t : ℂˣ) : mtQ1Pt t ∈ extChartOpen .c1 \ (mtAInf ∪ mtBInfInf) :=
  ⟨mtQ1_subset_extChartOpen_c1 ⟨rfl, rfl, rfl⟩,
    fun h ↦ h.elim (fun hAI ↦ p1OfComplex_ne_inf t hAI.1) (fun hBI ↦ p1OfComplex_ne_inf t hBI.1)⟩

private theorem mtQInfPt_dom (t : ℂˣ) :
    mtQInfPt t ∈ extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf) :=
  ⟨mtQInf_subset_extChartOpen_c0 ⟨rfl, rfl⟩, fun h ↦ h.elim (fun h' ↦ h'.elim
    (fun hQ0 ↦ p1Zero_ne_p1Inf hQ0.1.symm) (fun hB0 ↦ p1OfComplex_ne_inf t hB0.1))
    (fun hBI ↦ p1OfComplex_ne_inf t hBI.1)⟩

private def mtQ0FinChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) (b0 : Bool) : XTildeChartQ0Fin κ :=
  let y := mtQ0Pt t
  have hq0 : y.q.rep 0 = 0 := (p1Zero_rep_mc rfl).1
  if b0 then
    ⟨y, mtQ0Pt_dom t, p1Zero, p1OfSlope_mc (t.1⁻¹ * α), p1Zero,
      by simp [hq0, (p1Zero_rep_mc rfl).1], by simp [hq0, (p1Zero_rep_mc rfl).1]⟩
  else
    have hz0 : (p1OfComplex κ.κ₀).rep 0 = κ.κ₀ * (p1OfComplex κ.κ₀).rep 1 :=
      (p1OfComplex_rep_mc (p := p1OfComplex κ.κ₀) rfl).2
    ⟨y, mtQ0Pt_dom t, p1OfComplex κ.κ₀, p1Zero, p1OfSlope_mc (t.1⁻¹ * (α + 2 * κ.κ₀)),
      by simp [hq0, (p1Zero_rep_mc rfl).1], by simp [hq0, hz0]⟩

private def mtQ1FinChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) (b2 : Bool) : XTildeChartQ1 κ :=
  let y := mtQ1Pt t
  have hv1 : y.v.rep 1 = 0 := (p1Inf_rep_mc rfl).1
  have hz0 : p1Zero.rep 0 = 0 := (p1Zero_rep_mc rfl).1
  if b2 then
    have he10 : p1Inf.rep 1 = 0 := (p1Inf_rep_mc rfl).1
    ⟨y, mtQ1Pt_dom t, p1Zero, p1Inf, p1OfSlope_mc (-t.1 * α), p1Zero, p1Zero,
      by simp [hv1, hz0], by simp [hv1, he10], by simp [hv1, hz0], by simp [hv1, hz0]⟩
  else
    have hm1 : (p1OfComplex (-1)).rep 0 + (p1OfComplex (-1)).rep 1 = 0 := by
      rw [(p1OfComplex_rep_mc (p := p1OfComplex (-1)) rfl).2]; ring
    have he10 : (p1OfSlope_mc κ.κ₁).rep 1 - κ.κ₁ * (p1OfSlope_mc κ.κ₁).rep 0 = 0 := by
      rw [(p1OfSlope_rep_mc κ.κ₁).2]; ring
    ⟨y, mtQ1Pt_dom t, p1OfComplex (-1), p1Zero, p1Zero, p1OfSlope_mc κ.κ₁,
      p1OfSlope_mc (-t.1 * α), by simp [hv1, hz0], by simp [hv1, hz0], by simp [hv1, hm1],
      by simp [hv1, he10]⟩

private def mtQInfFinChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) (b4 : Bool) :
    XTildeChartQInfFin κ :=
  let y := mtQInfPt t
  have hq1 : y.q.rep 1 = 0 := (p1Inf_rep_mc rfl).1
  if b4 then
    have hz0 : (p1OfComplex (-inftyBranchPlus κ)).rep 0 +
        inftyBranchPlus κ * (p1OfComplex (-inftyBranchPlus κ)).rep 1 = 0 := by
      rw [(p1OfComplex_rep_mc (p := p1OfComplex (-inftyBranchPlus κ)) rfl).2]; ring
    ⟨y, mtQInfPt_dom t, p1OfComplex (-inftyBranchPlus κ),
      p1OfSlope_mc (-(t.1⁻¹) * (α + 2 * inftyBranchPlus κ)), p1Zero,
      by simp [hq1, hz0], by simp [hq1, (p1Zero_rep_mc rfl).1]⟩
  else
    have hz0 : (p1OfComplex (-inftyBranchMinus κ)).rep 0 +
        inftyBranchMinus κ * (p1OfComplex (-inftyBranchMinus κ)).rep 1 = 0 := by
      rw [(p1OfComplex_rep_mc (p := p1OfComplex (-inftyBranchMinus κ)) rfl).2]; ring
    ⟨y, mtQInfPt_dom t, p1OfComplex (-inftyBranchMinus κ),
      p1Zero, p1OfSlope_mc (-(t.1⁻¹) * (α + 2 * inftyBranchMinus κ)),
      by simp [hq1, (p1Zero_rep_mc rfl).1], by simp [hq1, hz0]⟩

private def genericToOkamotoCoords {κ : SpectralData} {t : ℂˣ}
    (x : {x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t}) :
    ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) := by
  classical
  let y := compactThreefoldProj (xTildeProj x.1.1)
  have ht : y.t = p1OfComplex t := by
    have h := x.2; rw [moduliFibration_def, xTildeFibration_def] at h; exact h
  exact if hq0 : y.q = p1Zero then
    let a := (generic_q0_chart ht hq0).choose
    if a.z = p1Zero then .inr (0, t.1 * p1Slope_mc a.eQ0Plus)
    else .inr (1, t.1 * p1Slope_mc a.eQ0Minus - 2 * κ.κ₀)
  else if hqI : y.q = p1Inf then
    let a := (generic_qInf_chart ht hqI).choose
    if a.z = p1OfComplex (-inftyBranchPlus κ) then
      .inr (4, -t.1 * p1Slope_mc a.eQInfPlus - 2 * inftyBranchPlus κ)
    else .inr (5, -t.1 * p1Slope_mc a.eQInfMinus - 2 * inftyBranchMinus κ)
  else if hq1 : y.q = p1One then
    let a := (generic_q1_chart ht hq1).choose
    if a.z = p1Zero then .inr (2, -(t.1⁻¹) * p1Slope_mc a.e11Plus)
    else .inr (3, -(t.1⁻¹) * p1Slope_mc a.e11Minus)
  else
    let q₀ := p1AffineVal_mc y.q
    have hq₀_ne0 : q₀ ≠ 0 := div_ne_zero (fun h ↦ hq0 (eq_p1Zero_of_rep_zero_mc h))
      (fun h ↦ hqI (eq_p1Inf_of_rep_one_mc h))
    have hq₀_ne1 : q₀ ≠ 1 := fun h ↦ hq1 (eq_p1One_of_rep_eq_mc
      ((div_eq_one_iff_eq (fun h' ↦ hqI (eq_p1Inf_of_rep_one_mc h'))).mp h))
    .inl (⟨q₀, hq₀_ne0, hq₀_ne1⟩, -(q₀ - 1) ^ 2 * p1AffineVal_mc (xCoordC0 (xTildeProj x.1.1)))

private def okamotoCoordsToGeneric {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) (hκInf : κ.κInf ≠ 0)
    (t : ℂˣ) :
    ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) →
      {x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t}
  | .inl (q, pHat) => ⟨openModuliEmbed ⟨t, q, pHat⟩, moduliFibration_openModuli ⟨t, q, pHat⟩⟩
  | .inr (0, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (mtQ0FinChart κ t α true)),
      generic_q0_notMem_divisor rfl (Or.inl rfl) (fun _ ↦ p1OfSlope_ne_p1Zero_mc _)
        (fun h ↦ absurd (p1OfComplex_zero.trans h)
          (fun heq ↦ hκ₀ (p1OfComplex_injective heq).symm))⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_q0Fin,
        compactThreefoldProj_mk]; rfl⟩
  | .inr (1, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (mtQ0FinChart κ t α false)),
      generic_q0_notMem_divisor rfl (Or.inr rfl)
        (fun h ↦ False.elim (hκ₀ (p1OfComplex_injective
          ((h : p1OfComplex κ.κ₀ = p1Zero).trans p1OfComplex_zero.symm))))
        (fun _ ↦ p1OfSlope_ne_p1Zero_mc _)⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_q0Fin,
        compactThreefoldProj_mk]; rfl⟩
  | .inr (2, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.q1 (mtQ1FinChart κ t α true)),
      generic_q1_notMem_divisor rfl (Or.inl rfl) (fun _ ↦ ⟨rfl, p1OfSlope_ne_p1Zero_mc _⟩)
        (fun h ↦ absurd (p1OfComplex_zero.trans h)
          (fun heq ↦ by have := p1OfComplex_injective heq; norm_num at this))⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_q1,
        compactThreefoldProj_mk]; rfl⟩
  | .inr (3, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.q1 (mtQ1FinChart κ t α false)),
      generic_q1_notMem_divisor rfl (Or.inr rfl)
        (fun h ↦ by have := p1OfComplex_injective ((h : p1OfComplex (-1) = p1Zero).trans
          p1OfComplex_zero.symm); norm_num at this)
        (fun _ ↦ ⟨rfl, p1OfSlope_ne_p1Zero_mc _⟩)⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_q1,
        compactThreefoldProj_mk]; rfl⟩
  | .inr (4, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (mtQInfFinChart κ t α true)),
      generic_qInf_notMem_divisor rfl (Or.inl rfl) (fun _ ↦ p1OfSlope_ne_p1Zero_mc _)
        (fun h ↦ absurd (p1OfComplex_injective h) (fun heq ↦ hκInf <| by
          rw [← inftyBranchPlus_sub_minus_mc κ]; linear_combination -heq))⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_qInfFin,
        compactThreefoldProj_mk]; rfl⟩
  | .inr (5, α) =>
    ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (mtQInfFinChart κ t α false)),
      generic_qInf_notMem_divisor rfl (Or.inr rfl)
        (fun h ↦ absurd (p1OfComplex_injective h) (fun heq ↦ hκInf <| by
          rw [← inftyBranchPlus_sub_minus_mc κ]; linear_combination heq))
        (fun _ ↦ p1OfSlope_ne_p1Zero_mc _)⟩,
      by rw [moduliFibration_def, xTildeFibration_def, xTildeProj_mk, xTildePreProj_qInfFin,
        compactThreefoldProj_mk]; rfl⟩

private theorem p1OfSlope_inv_mul_mc {t : ℂˣ} {p : P1Point} (hp : p ≠ p1Zero) :
    p1OfSlope_mc (t.1⁻¹ * (t.1 * p1Slope_mc p)) = p := by
  rw [inv_mul_cancel_left₀ t.ne_zero]; exact (eq_p1OfSlope_of_ne_p1Zero_mc hp).symm

private theorem p1OfSlope_neg_mul_mc {t : ℂˣ} {p : P1Point} (hp : p ≠ p1Zero) :
    p1OfSlope_mc (-t.1 * (-(t.1⁻¹) * p1Slope_mc p)) = p := by
  rw [show -t.1 * (-(t.1⁻¹) * p1Slope_mc p) = t.1 * t.1⁻¹ * p1Slope_mc p by ring,
    mul_inv_cancel₀ t.ne_zero, one_mul]; exact (eq_p1OfSlope_of_ne_p1Zero_mc hp).symm

private theorem p1OfSlope_neg_inv_sub_mc {t : ℂˣ} (b : ℂ) {p : P1Point} (hp : p ≠ p1Zero) :
    p1OfSlope_mc (-(t.1⁻¹) * (-t.1 * p1Slope_mc p - b + b)) = p := by
  rw [sub_add_cancel, show -(t.1⁻¹) * (-t.1 * p1Slope_mc p) = t.1⁻¹ * t.1 * p1Slope_mc p by ring,
    inv_mul_cancel₀ t.ne_zero, one_mul]; exact (eq_p1OfSlope_of_ne_p1Zero_mc hp).symm

private theorem genericToOkamoto_q0 {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) {t : ℂˣ} (α : ℂ)
    (b : Bool)
    (hnot : Quotient.mk (xTildeSetoid κ) (.q0Fin (mtQ0FinChart κ t α b)) ∉
      okamotoThreefoldDivisorSet κ)
    (ht : moduliFibration (⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (mtQ0FinChart κ t α b)),
      hnot⟩ : CompactModuliSpace κ) = p1OfComplex t) :
    genericToOkamotoCoords ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (mtQ0FinChart κ t α b)), hnot⟩,
      ht⟩ = cond b (.inr (0, t.1 * p1Slope_mc (mtQ0FinChart κ t α b).eQ0Plus))
        (.inr (1, t.1 * p1Slope_mc (mtQ0FinChart κ t α b).eQ0Minus - 2 * κ.κ₀)) := by
  classical
  have ht' := ht; rw [moduliFibration_def, xTildeFibration_def] at ht'
  have hay : (mtQ0FinChart κ t α b).y = mtQ0Pt t := by cases b <;> rfl
  have hyQ : (compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ)
      (.q0Fin (mtQ0FinChart κ t α b))))).q = p1Zero := by
    rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk, hay]; rfl
  dsimp only [genericToOkamotoCoords]
  rw [dite_eq_left_of_eq_true (eq_true hyQ),
    (xTilde_q0Fin_unique (hay ▸ ⟨rfl, rfl⟩) (generic_q0_chart ht' hyQ).choose_spec.1).symm]
  cases b
  · have hne : (mtQ0FinChart κ t α false).z ≠ p1Zero := fun h ↦ hκ₀ (p1OfComplex_injective
      ((h : p1OfComplex κ.κ₀ = p1Zero).trans p1OfComplex_zero.symm))
    simp [hne]
  · simp [mtQ0FinChart]

private theorem genericToOkamoto_qInf {κ : SpectralData} (hκInf : κ.κInf ≠ 0) {t : ℂˣ} (α : ℂ)
    (b : Bool)
    (hnot : Quotient.mk (xTildeSetoid κ) (.qInfFin (mtQInfFinChart κ t α b)) ∉
      okamotoThreefoldDivisorSet κ)
    (ht : moduliFibration (⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (mtQInfFinChart κ t α b)),
      hnot⟩ : CompactModuliSpace κ) = p1OfComplex t) :
    genericToOkamotoCoords ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (mtQInfFinChart κ t α b)),
      hnot⟩, ht⟩ = cond b
        (.inr (4, -t.1 * p1Slope_mc (mtQInfFinChart κ t α b).eQInfPlus - 2 * inftyBranchPlus κ))
        (.inr (5, -t.1 * p1Slope_mc (mtQInfFinChart κ t α b).eQInfMinus -
          2 * inftyBranchMinus κ)) := by
  classical
  have ht' := ht; rw [moduliFibration_def, xTildeFibration_def] at ht'
  have hay : (mtQInfFinChart κ t α b).y = mtQInfPt t := by cases b <;> rfl
  have hyQ : (compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ)
      (.qInfFin (mtQInfFinChart κ t α b))))).q = p1Inf := by
    rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk, hay]; rfl
  dsimp only [genericToOkamotoCoords]
  rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ p1Zero_ne_p1Inf (h.symm.trans hyQ))),
    dite_eq_left_of_eq_true (eq_true hyQ),
    (xTilde_qInfFin_unique (hay ▸ ⟨rfl, rfl⟩) (generic_qInf_chart ht' hyQ).choose_spec.1).symm]
  cases b
  · have hne : (mtQInfFinChart κ t α false).z ≠ p1OfComplex (-inftyBranchPlus κ) := fun h ↦
      hκInf <| by rw [← inftyBranchPlus_sub_minus_mc κ]; linear_combination p1OfComplex_injective h
    simp [hne]
  · simp [mtQInfFinChart]

private theorem genericToOkamoto_q1 {κ : SpectralData} {t : ℂˣ} (α : ℂ) (b : Bool)
    (hnot : Quotient.mk (xTildeSetoid κ) (.q1 (mtQ1FinChart κ t α b)) ∉
      okamotoThreefoldDivisorSet κ)
    (ht : moduliFibration (⟨Quotient.mk (xTildeSetoid κ) (.q1
      (mtQ1FinChart κ t α b)), hnot⟩ : CompactModuliSpace κ) = p1OfComplex t) :
    genericToOkamotoCoords ⟨⟨Quotient.mk (xTildeSetoid κ) (.q1
      (mtQ1FinChart κ t α b)), hnot⟩, ht⟩ =
      cond b (.inr (2, -(t.1⁻¹) * p1Slope_mc (mtQ1FinChart κ t α b).e11Plus))
        (.inr (3, -(t.1⁻¹) * p1Slope_mc (mtQ1FinChart κ t α b).e11Minus)) := by
  classical
  have ht' := ht; rw [moduliFibration_def, xTildeFibration_def] at ht'
  have hay : (mtQ1FinChart κ t α b).y = mtQ1Pt t := by cases b <;> rfl
  have hyQ : (compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ)
      (.q1 (mtQ1FinChart κ t α b))))).q = p1One := by
    rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk, hay]; rfl
  dsimp only [genericToOkamotoCoords]
  rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ p1Zero_ne_p1One (h.symm.trans hyQ))),
    dite_eq_right_of_eq_false (eq_false (fun h ↦ p1One_ne_p1Inf (hyQ.symm.trans h))),
    dite_eq_left_of_eq_true (eq_true hyQ),
    (xTilde_q1_unique (hay ▸ ⟨rfl, rfl, rfl⟩) (generic_q1_chart ht' hyQ).choose_spec.1).symm]
  cases b
  · have hne : (mtQ1FinChart κ t α false).z ≠ p1Zero := fun h ↦ by
      have := p1OfComplex_injective ((h : p1OfComplex (-1) = p1Zero).trans p1OfComplex_zero.symm)
      norm_num at this
    simp [hne]
  · simp [mtQ1FinChart]

private theorem xCoordC0_extLineBundleToX_c0 {y : BlowupMTilde} (hy : y ∈ extChartOpen .c0)
    (c : ℂ) :
    xCoordC0 (extLineBundleToX (Quotient.mk extLineBundleSetoid ⟨.c0, ⟨y, hy⟩, c⟩)) =
      p1OfComplex c := by
  have heq : extLineBundleToX (Quotient.mk extLineBundleSetoid ⟨.c0, ⟨y, hy⟩, c⟩) =
      Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨y, hy⟩, p1OfComplex c⟩ := by
    rw [p1OfComplex_def]; rfl
  rw [heq, xCoordC0_mk]

private theorem xCoordC0_openModuliEmbed {κ : SpectralData} {t : ℂˣ}
    {q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}} (pHat : ℂ) :
    xCoordC0 (xTildeProj (openModuliEmbed (κ := κ) ⟨t, q, pHat⟩).1) =
      p1OfComplex (coordP0 q.1 pHat) := by
  rw [xTildeProj_openModuliEmbed]
  have hcc := (openTrivialBundleEmbed_chart_coords t.ne_zero q.2.1 q.2.2 pHat).1
  have hm_eq : openModuliCurveOfParams ⟨t, q, pHat⟩ =
      ⟨(mkP1 ![t.1, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩),
          mkP1 ![q.1, 1] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)),
        (mkP1_mem_openModuliCurveM_iff _ _ _ _).mpr
          ⟨t.ne_zero, one_ne_zero, q.2.1, one_ne_zero, q.2.2⟩⟩ :=
    Subtype.ext (Prod.ext (p1OfComplex_def _) (p1OfComplex_def _))
  dsimp only; rw [hm_eq, hcc, xCoordC0_extLineBundleToX_c0]

private def genericEquivOkamotoCoords {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) (hκInf : κ.κInf ≠ 0)
    (t : ℂˣ) :
    {x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t} ≃
      ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) where
  toFun := genericToOkamotoCoords
  invFun := okamotoCoordsToGeneric hκ₀ hκInf t
  left_inv x := by
    classical
    rcases x with ⟨⟨x, hx⟩, ht⟩
    have hnot_div := hx
    simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or] at hnot_div
    apply Subtype.ext; apply Subtype.ext; dsimp only [genericToOkamotoCoords]
    set y := compactThreefoldProj (xTildeProj x)
    have ht' : y.t = p1OfComplex t := by
      have h := ht; rw [moduliFibration_def, xTildeFibration_def] at h; exact h
    by_cases hq0 : y.q = p1Zero
    · rw [dite_eq_left_of_eq_true (eq_true hq0)]
      set a := (generic_q0_chart ht' hq0).choose
      have ha := (generic_q0_chart ht' hq0).choose_spec
      have hnotQ0 : ¬ ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex κ.κ₀) ∨
          (a.z = p1Zero ∧ a.eQ0Plus = p1Zero) ∨ (a.z = p1OfComplex κ.κ₀ ∧ a.eQ0Minus = p1Zero)) :=
        fun hc ↦ hnot_div.1.1.1.1.1.2
          (ha.1 ▸ (mem_strictQ0X_q0Fin_iff a (ha.2 ▸ ⟨rfl, rfl⟩)).mpr hc)
      push Not at hnotQ0
      have hq0' : a.y.q.rep 0 = 0 := (p1Zero_rep_mc (ha.2 ▸ rfl)).1
      have hq1' : a.y.q.rep 1 ≠ 0 := (p1Zero_rep_mc (ha.2 ▸ rfl)).2
      by_cases haz : a.z = p1Zero
      · simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQ0FinChart]
        have hm := a.inc_Q0Minus; obtain ⟨hz0, hz1⟩ := p1Zero_rep_mc haz
        rw [hq0', zero_mul, zero_mul, hz0, zero_sub] at hm
        have hem : a.eQ0Minus = p1Zero := eq_p1Zero_of_rep_zero_mc
          ((mul_eq_zero.mp hm.symm).resolve_left
            (mul_ne_zero hq1' (neg_ne_zero.mpr (mul_ne_zero hκ₀ hz1))))
        rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.q0Fin c))
        exact XTildeChartQ0Fin.ext ha.2.symm haz.symm
          (p1OfSlope_inv_mul_mc (hnotQ0.2.1 haz)) hem.symm
      · have hazk := hnotQ0.1 haz
        simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQ0FinChart]
        have hp := a.inc_Q0Plus; obtain ⟨hz1, hz0⟩ := p1OfComplex_rep_mc hazk
        have hz0ne : a.z.rep 0 ≠ 0 := by rw [hz0]; exact mul_ne_zero hκ₀ hz1
        rw [hq0', zero_mul, zero_mul] at hp
        have hep : a.eQ0Plus = p1Zero := eq_p1Zero_of_rep_zero_mc
          ((mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero hq1' hz0ne))
        have hem : p1OfSlope_mc (t.1⁻¹ * ((t.1 * p1Slope_mc a.eQ0Minus - 2 * κ.κ₀) +
            2 * κ.κ₀)) = a.eQ0Minus := by
          rw [sub_add_cancel]; exact p1OfSlope_inv_mul_mc (hnotQ0.2.2 hazk)
        rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.q0Fin c))
        exact XTildeChartQ0Fin.ext ha.2.symm hazk.symm hep.symm hem
    · by_cases hqI : y.q = p1Inf
      · rw [dite_eq_right_of_eq_false (eq_false hq0), dite_eq_left_of_eq_true (eq_true hqI)]
        set a := (generic_qInf_chart ht' hqI).choose
        have ha := (generic_qInf_chart ht' hqI).choose_spec
        have hnotQI : ¬ ((a.z ≠ p1OfComplex (-inftyBranchPlus κ) ∧
              a.z ≠ p1OfComplex (-inftyBranchMinus κ)) ∨
            (a.z = p1OfComplex (-inftyBranchPlus κ) ∧ a.eQInfPlus = p1Zero) ∨
            (a.z = p1OfComplex (-inftyBranchMinus κ) ∧ a.eQInfMinus = p1Zero)) :=
          fun hc ↦ hnot_div.1.1.1.1.2
            (ha.1 ▸ (mem_strictQInfX_qInfFin_iff a (ha.2 ▸ ⟨rfl, rfl⟩)).mpr hc)
        push Not at hnotQI
        have hq1' : a.y.q.rep 1 = 0 := (p1Inf_rep_mc (ha.2 ▸ rfl)).1
        have hq0' : a.y.q.rep 0 ≠ 0 := (p1Inf_rep_mc (ha.2 ▸ rfl)).2
        by_cases haz : a.z = p1OfComplex (-inftyBranchPlus κ)
        · simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQInfFinChart]
          have hm := a.inc_QInfMinus; obtain ⟨hz1, hz0⟩ := p1OfComplex_rep_mc haz
          have hsub : a.z.rep 0 + inftyBranchMinus κ * a.z.rep 1 ≠ 0 := by
            rw [hz0, neg_mul, neg_add_eq_sub, ← sub_mul]
            exact mul_ne_zero (fun hd ↦ hκInf (by
              rw [← inftyBranchPlus_sub_minus_mc κ]; linear_combination -hd)) hz1
          rw [hq1', zero_mul, zero_mul] at hm
          have hem : a.eQInfMinus = p1Zero := eq_p1Zero_of_rep_zero_mc
            ((mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero hq0' hsub))
          rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.qInfFin c))
          exact XTildeChartQInfFin.ext ha.2.symm haz.symm
            (p1OfSlope_neg_inv_sub_mc (2 * inftyBranchPlus κ) (hnotQI.2.1 haz)) hem.symm
        · have hazm := hnotQI.1 haz
          simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQInfFinChart]
          have hp := a.inc_QInfPlus; obtain ⟨hz1, hz0⟩ := p1OfComplex_rep_mc hazm
          have hadd : a.z.rep 0 + inftyBranchPlus κ * a.z.rep 1 ≠ 0 := by
            rw [hz0, neg_mul, ← sub_eq_neg_add, ← sub_mul]
            exact mul_ne_zero (fun hd ↦ hκInf (by
              rw [← inftyBranchPlus_sub_minus_mc κ]; linear_combination hd)) hz1
          rw [hq1', zero_mul, zero_mul] at hp
          have hep : a.eQInfPlus = p1Zero := eq_p1Zero_of_rep_zero_mc
            ((mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero hq0' hadd))
          rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.qInfFin c))
          exact XTildeChartQInfFin.ext ha.2.symm hazm.symm hep.symm
            (p1OfSlope_neg_inv_sub_mc (2 * inftyBranchMinus κ) (hnotQI.2.2 hazm))
      · by_cases hq1 : y.q = p1One
        · rw [dite_eq_right_of_eq_false (eq_false hq0),
            dite_eq_right_of_eq_false (eq_false hqI), dite_eq_left_of_eq_true (eq_true hq1)]
          set a := (generic_q1_chart ht' hq1).choose
          have ha := (generic_q1_chart ht' hq1).choose_spec
          have hQ1 : a.y ∈ mtQ1 := ha.2 ▸ ⟨rfl, rfl, rfl⟩
          have hnotQ1 : ¬ ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex (-1)) ∨
              (a.z = p1Zero ∧ a.e10Plus = p1Zero) ∨
              (a.z = p1OfComplex (-1) ∧ a.e10Minus = p1Zero)) :=
            fun hc ↦ hnot_div.1.1.1.2 ⟨a, ha.1, hQ1, hc⟩
          have hnotEp : ¬ (a.z = p1Zero ∧ (a.e10Plus ≠ p1Inf ∨ a.e11Plus = p1Zero)) :=
            fun hc ↦ hnot_div.1.1.2 ⟨a, ha.1, hQ1, hc.1, hc.2⟩
          have hnotEm : ¬ (a.z = p1OfComplex (-1) ∧
              (a.e10Minus ≠ p1OfSlope_mc κ.κ₁ ∨ a.e11Minus = p1Zero)) :=
            fun hc ↦ hnot_div.1.2 ⟨a, ha.1, hQ1, hc.1, hc.2⟩
          push Not at hnotQ1 hnotEp hnotEm
          have hv1 : a.y.v.rep 1 = 0 := (p1Inf_rep_mc (ha.2 ▸ rfl)).1
          have hv0 : a.y.v.rep 0 ≠ 0 := (p1Inf_rep_mc (ha.2 ▸ rfl)).2
          by_cases haz : a.z = p1Zero
          · simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQ1FinChart]
            obtain ⟨hz0, hz1⟩ := p1Zero_rep_mc haz
            have h10m : a.e10Minus = p1Zero := by
              have h := a.inc_10Minus; rw [hv1, zero_mul, zero_mul, hz0, zero_add] at h
              exact eq_p1Zero_of_rep_zero_mc ((mul_eq_zero.mp h.symm).resolve_left
                (mul_ne_zero hv0 hz1))
            have h11m : a.e11Minus = p1Zero := by
              have h := a.inc_11Minus; obtain ⟨he0, he1⟩ := p1Zero_rep_mc h10m
              rw [hv1, zero_mul, zero_mul, he0, mul_zero, sub_zero] at h
              exact eq_p1Zero_of_rep_zero_mc ((mul_eq_zero.mp h.symm).resolve_left
                (mul_ne_zero hv0 he1))
            rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.q1 c))
            exact XTildeChartQ1.ext ha.2.symm haz.symm (hnotEp haz).1.symm
              (p1OfSlope_neg_mul_mc (hnotEp haz).2) h10m.symm h11m.symm
          · have hazm := hnotQ1.1 haz
            simp only [haz, ↓reduceIte, okamotoCoordsToGeneric, mtQ1FinChart]
            obtain ⟨hz1, hz0⟩ := p1OfComplex_rep_mc hazm
            have hz0ne : a.z.rep 0 ≠ 0 := by rw [hz0]; exact mul_ne_zero (by norm_num) hz1
            have h10p : a.e10Plus = p1Zero := by
              have h := a.inc_10Plus; rw [hv1, zero_mul, zero_mul] at h
              exact eq_p1Zero_of_rep_zero_mc ((mul_eq_zero.mp h.symm).resolve_left
                (mul_ne_zero hv0 hz0ne))
            have h11p : a.e11Plus = p1Zero := by
              have h := a.inc_11Plus; obtain ⟨_, he1⟩ := p1Zero_rep_mc h10p
              rw [hv1, zero_mul, zero_mul] at h
              exact eq_p1Zero_of_rep_zero_mc ((mul_eq_zero.mp h.symm).resolve_left
                (mul_ne_zero hv0 he1))
            rw [ha.1]; apply congrArg (fun c ↦ Quotient.mk (xTildeSetoid κ) (.q1 c))
            exact XTildeChartQ1.ext ha.2.symm hazm.symm h10p.symm h11p.symm
              (hnotEm hazm).1.symm (p1OfSlope_neg_mul_mc (hnotEm hazm).2)
        · rw [dite_eq_right_of_eq_false (eq_false hq0),
            dite_eq_right_of_eq_false (eq_false hqI), dite_eq_right_of_eq_false (eq_false hq1)]
          dsimp only [okamotoCoordsToGeneric]
          set q₀ := p1AffineVal_mc y.q
          have hq₀_ne0 : q₀ ≠ 0 := div_ne_zero (fun h ↦ hq0 (eq_p1Zero_of_rep_zero_mc h))
            (fun h ↦ hqI (eq_p1Inf_of_rep_one_mc h))
          have hq₀_ne1 : q₀ ≠ 1 := fun h ↦ hq1 (eq_p1One_of_rep_eq_mc
            ((div_eq_one_iff_eq (fun h' ↦ hqI (eq_p1Inf_of_rep_one_mc h'))).mp h))
          set qSub : {z : ℂ // z ≠ 0 ∧ z ≠ 1} := ⟨q₀, hq₀_ne0, hq₀_ne1⟩
          set z₀ := p1AffineVal_mc (xCoordC0 (xTildeProj x))
          set pHat := -(q₀ - 1) ^ 2 * z₀
          have hy_eq := embedOpenCurve_eq_of_tq (q := qSub) ht' (p1OfComplex_p1AffineVal_mc hqI)
          have hnot_centers : y ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
            simp only [Set.mem_union, not_or]
            refine ⟨⟨⟨fun h ↦ hq0 h.1, fun h ↦ hq1 h.1⟩, fun h ↦ hqI h.1⟩,
              fun h ↦ p1OfComplex_ne_inf t (ht'.symm.trans h.1)⟩
          have hy0 : y ∈ extChartOpen .c0 := hy_eq ▸ embedOpenCurve_mem_all_charts _ .c0
          have hz_ne_inf : xCoordC0 (xTildeProj x) ≠ p1Inf :=
            xCoordC0_ne_p1Inf_of_not_W hy0 hnot_div.1.1.1.1.1.1
          have hproj_eq :
              xTildeProj (openModuliEmbed (κ := κ) ⟨t, qSub, pHat⟩).1 = xTildeProj x := by
            refine compactThreefold_eq_of_c0 ?_ ?_ ?_
            · rw [xTildeProj_openModuliEmbed]; exact hy_eq.symm
            · rw [xTildeProj_openModuliEmbed]; exact embedOpenCurve_mem_all_charts _ .c0
            · rw [xCoordC0_openModuliEmbed, coordP0_def]
              have hqsub1 : q₀ - 1 ≠ 0 := sub_ne_zero.mpr hq₀_ne1
              rw [show -pHat / (qSub.1 - 1) ^ 2 = z₀ by
                dsimp only [pHat, qSub]; field_simp [hqsub1]]
              exact (p1OfComplex_p1AffineVal_mc hz_ne_inf).symm
          exact xTildeProj_inj_of_notMem_centers hproj_eq (by
            rw [hproj_eq]; exact hnot_centers)
  right_inv w := by
    classical
    rcases w with ⟨q, pHat⟩ | ⟨i, α⟩
    · dsimp only [okamotoCoordsToGeneric, genericToOkamotoCoords]
      set y := compactThreefoldProj (xTildeProj (openModuliEmbed (κ := κ) ⟨t, q, pHat⟩).1)
      have hq' : y.q = p1OfComplex q.1 := by dsimp only [y]; rw [xTildeProj_openModuliEmbed]; rfl
      have hq0 : y.q ≠ p1Zero := by rw [hq']; exact p1OfComplex_ne_zero q.2.1
      have hqI : y.q ≠ p1Inf := by rw [hq']; exact p1OfComplex_ne_inf q.1
      have hq1 : y.q ≠ p1One := by
        rw [hq', ← p1OfComplex_one]; exact fun h ↦ q.2.2 (p1OfComplex_injective h)
      rw [dite_eq_right_of_eq_false (eq_false hq0),
        dite_eq_right_of_eq_false (eq_false hqI), dite_eq_right_of_eq_false (eq_false hq1)]
      have hq0_eq : p1AffineVal_mc y.q = q.1 := by rw [hq', p1AffineVal_p1OfComplex_mc]
      have hz0_eq : p1AffineVal_mc (xCoordC0 (xTildeProj
          (openModuliEmbed (κ := κ) ⟨t, q, pHat⟩).1)) = coordP0 q.1 pHat := by
        rw [xCoordC0_openModuliEmbed, p1AffineVal_p1OfComplex_mc]
      refine congrArg Sum.inl (Prod.ext (Subtype.ext hq0_eq) ?_)
      dsimp only; rw [hq0_eq, hz0_eq, coordP0_def]; field_simp [sub_ne_zero.mpr q.2.2]
    · fin_cases i <;> dsimp only [okamotoCoordsToGeneric]
      · rw [genericToOkamoto_q0 hκ₀ α true]; simp [mtQ0FinChart, p1Slope_p1OfSlope_mc]
      · rw [genericToOkamoto_q0 hκ₀ α false]; simp [mtQ0FinChart, p1Slope_p1OfSlope_mc]
      · rw [genericToOkamoto_q1 α true]; simp [mtQ1FinChart, p1Slope_p1OfSlope_mc]
      · rw [genericToOkamoto_q1 α false]; simp [mtQ1FinChart, p1Slope_p1OfSlope_mc]
      · rw [genericToOkamoto_qInf hκInf α true]; simp [mtQInfFinChart, p1Slope_p1OfSlope_mc]
      · rw [genericToOkamoto_qInf hκInf α false]; simp [mtQInfFinChart, p1Slope_p1OfSlope_mc]

/-- **Theorem 4.25 (i) — Generic fiber isomorphism:** for generic spectral data (`κ.κ₀ ≠ 0`,
`κ.κInf ≠ 0`) and every `t ∈ ℂˣ`, the fiber `π⁻¹(t) ⊆ CompactModuliSpace κ` is canonically
isomorphic to the Okamoto moduli space `OkamotoModuliSpace κ t = Bl₈(𝔽₂) \ Ok^V`. -/
def fiberOverCStarEquivOkamoto {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) (hκInf : κ.κInf ≠ 0)
    (t : ℂˣ) :
    {x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t} ≃ OkamotoModuliSpace κ t :=
  (genericEquivOkamotoCoords hκ₀ hκInf t).trans (okamotoModuliSpaceEquiv hκ₀ hκInf t).symm

/-- `fiberOverCStarEquivOkamoto` sends the open embedding `openModuliEmbed ⟨t, q, pHat⟩`
identically to `OkamotoModuliSpace.openPt q pHat`. -/
theorem fiberOverCStarEquivOkamoto_openModuli {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0)
    (hκInf : κ.κInf ≠ 0) (t : ℂˣ) (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    fiberOverCStarEquivOkamoto hκ₀ hκInf t
        ⟨openModuliEmbed ⟨t, q, pHat⟩, moduliFibration_openModuli ⟨t, q, pHat⟩⟩ =
      OkamotoModuliSpace.openPt q pHat := by
  have h := (genericEquivOkamotoCoords hκ₀ hκInf t).apply_symm_apply (Sum.inl (q, pHat))
  change genericToOkamotoCoords ⟨openModuliEmbed ⟨t, q, pHat⟩,
    moduliFibration_openModuli ⟨t, q, pHat⟩⟩ = Sum.inl (q, pHat) at h
  change (okamotoModuliSpaceEquiv hκ₀ hκInf t).symm (genericToOkamotoCoords _) = _
  rw [h]; rfl

/-- Surjectivity of `moduliFibration : CompactModuliSpace κ → ℙ¹_ℂ` (`Theorem 4.25`). -/
theorem moduliFibration_surjective (κ : SpectralData) :
    Function.Surjective (moduliFibration (κ := κ)) := by
  intro z
  rcases p1Point_eq_cases z with rfl | rfl | ⟨t, rfl⟩
  · obtain ⟨x, hx, _⟩ := stratumA0_inter_stratumB01_nonempty κ
    rw [stratumA0_def] at hx; exact ⟨x, hx.1⟩
  · obtain ⟨x, hx, _⟩ := stratumBInf0_inter_stratumFInfPlus_nonempty κ
    rw [stratumBInf0_def] at hx; exact ⟨x, hx.1⟩
  · exact ⟨openModuliEmbed ⟨t, ⟨2, by norm_num, by norm_num⟩, 0⟩,
      moduliFibration_openModuli ⟨t, ⟨2, by norm_num, by norm_num⟩, 0⟩⟩

/-! ### 4. Intro Theorems C & D (`\label{thm:fibtA}`) and Theorem 4.25 (`\label{thm:fibt}`) -/

/-- Nonvanishing of `κ.κ₀` for generic spectral data. -/
theorem generic_κ₀_ne_zero {κ : SpectralData} (hκ : κ.IsGeneric) : κ.κ₀ ≠ 0 :=
  fun h0 ↦ ((isGenericSpectralData_def κ).mp hκ).1 ⟨0, by simpa using h0⟩

/-- Nonvanishing of `κ.κInf` for generic spectral data. -/
theorem generic_κInf_ne_zero {κ : SpectralData} (hκ : κ.IsGeneric) : κ.κInf ≠ 0 :=
  fun h0 ↦ ((isGenericSpectralData_def κ).mp hκ).2.2.1 ⟨0, by simpa using h0⟩

/-- **Introduction Theorem C (`main.tex` lines 284–287):**
Starting from `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` (`CompactThreefoldX`) with infinity section `𝒲 = ℙ(𝒪)`
(`infinitySectionX`), blowing up the special sections in `𝒬⁰, 𝒬¹, 𝒬^∞` and `𝒜_∞` produces the
genuine blown-up threefold `BlowupThreefoldXTilde κ` (`xTildeProj` surjective onto
`CompactThreefoldX`) and deleting `⋃_{i ∈ {0, 1, ∞}} Q̃^i ∪ Ẽ⁺ ∪ Ẽ⁻ ∪ Ã_∞ ∪ W̃`
yields `CompactModuliSpace κ`, containing `M × ℂ` injectively via `openModuliEmbed`
(compatibly with `extLineBundleToX ∘ openTrivialBundleEmbed`), with blowup coordinates
`P_∞⁺, P_∞⁻` over `𝒜_∞ ≅ 𝔽₀` and `ℱ_∞^± ≃ ℙ¹ × ℙ¹`, threefold Okamoto divisor restricting to
`Ok^V`, and every generic fiber `t ∈ ℂˣ` isomorphic to `OkamotoModuliSpace κ t`. -/
theorem intro_theorem_C {κ : SpectralData} (hκ : κ.IsGeneric) :
    Function.Surjective (xTildeProj (κ := κ)) ∧
    Function.Injective (openModuliEmbed (κ := κ)) ∧
    (∀ p : GenericPVParams, xTildeProj (openModuliEmbed (κ := κ) p).1 =
      extLineBundleToX (openTrivialBundleEmbed (openModuliCurveOfParams p, p.pHat))) ∧
    (∀ p : ExtLineBundle, ∀ y : BlowupMTilde, extLineBundleToX p ≠ infinitySectionX y) ∧
    Nonempty (surfaceAInfX ≃ P1Point × P1Point) ∧
    Nonempty (excFInfPlusX κ ≃ P1Point × P1Point) ∧
    Nonempty (excFInfMinusX κ ≃ P1Point × P1Point) ∧
    (∀ T q pHat : ℂ, T ≠ 0 → q ≠ 0 → q ≠ 1 →
      blowupCoordPInfPlus T q (coordP1 (1 / T) q pHat) = coordPInfPlus q pHat ∧
      blowupCoordPInfMinus κ T q (coordP1 (1 / T) q pHat) = coordPInfMinus κ T q pHat) ∧
    restrictOkamoto3Fold okamotoDivisor3FoldFull = okamotoDivisorPV ∧
    (∀ t : ℂˣ,
      Nonempty ({x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t} ≃
        OkamotoModuliSpace κ t)) :=
  ⟨xTildeProj_surjective κ,
   openModuliEmbed_injective κ,
   fun p ↦ xTildeProj_openModuliEmbed p,
   extLineBundleToX_ne_infinitySectionX,
   ⟨surfaceAInfXEquivP1ProdP1⟩,
   ⟨excFInfPlusEquivP1ProdP1 κ⟩,
   ⟨excFInfMinusEquivP1ProdP1 κ⟩,
   fun _ _ pHat hT hq0 hq1 ↦ blowupCoords_AInf_eq κ hT hq0 hq1 pHat,
   okamotoDivisor3Fold_restrict_generic.2.1,
   fun t ↦ ⟨fiberOverCStarEquivOkamoto (generic_κ₀_ne_zero hκ) (generic_κInf_ne_zero hκ) t⟩⟩

/-- **Case-1 Special-Fiber Blow-Up Count Refinement (`Theorem 4.25` / `Intro Theorem D`):**
Although the pre-blowup strata in `CompactThreefoldX` satisfy `A₀, B₀¹, B_∞⁰, B_∞^∞ ≃ 𝔽₁`
(`K_{𝔽₁}² = 8`), after blowing up `𝒬⁰, 𝒬¹, 𝒬^∞, 𝒜_∞` in `BlowupThreefoldXTilde κ`, every one of
their full preimages `xTildeA0`, `xTildeB01`, `xTildeBInf0`, `xTildeBInfInf` meets four centers
(twice along `Q⁰ ∪ Q^∞` on `A₀`, `2 + 2` infinitely near over `Q¹` on `B₀¹`, and twice along each
of `Q^{0,∞}` and `A_∞` on `B_∞^{0,∞}`), yielding `K² = 4 ≠ 8, 6` and surviving exceptional curves
in `CompactModuliSpace κ` over every single one of those centers. -/
theorem theorem_4_25_specialFiber_blowupCount_counterexample {κ : SpectralData}
    (hκ : κ.IsGeneric) :
    (bl4F1Form (ruledBlowupCanonical 1 0 4) (ruledBlowupCanonical 1 0 4) = 4 ∧
      (4 : ℤ) ≠ 8 ∧ (4 : ℤ) ≠ 6) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumA0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ0 ∧
      ∃ a : XTildeChartQ0Fin κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∧
        a.z = p1Zero ∧ a.eQ0Plus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumA0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQInf ∧
      ∃ a : XTildeChartQInfFin κ, x.1 = Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∧
        a.z = p1OfComplex (-inftyBranchPlus κ) ∧ a.eQInfPlus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumB01 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ1 ∧
      ∃ a : XTildeChartQ1 κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
        a.z = p1Zero ∧ a.e10Plus = p1Inf ∧ a.e11Plus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumBInf0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ0 ∧
      ∃ b : XTildeChartQ0Inf κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∧
        b.z = p1Zero ∧ b.eQ0Plus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumBInf0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtAInf ∧
      ∃ a : XTildeChartAInf, x.1 = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
        a.z = p1Zero ∧ a.e1Plus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumBInfInf κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQInf ∧
      ∃ b : XTildeChartQInfInf κ, x.1 = Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∧
        b.z = p1OfComplex (-inftyBranchPlus κ) ∧ b.eQInfPlus = p1One) ∧
    (∃ x : CompactModuliSpace κ, x ∈ stratumBInfInf κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtAInf ∧
      ∃ a : XTildeChartAInf, x.1 = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
        a.z = p1Zero ∧ a.e1Plus = p1One) :=
  ⟨⟨bl4F1_canonical_self, by decide, by decide⟩,
   stratumA0_q0_exceptional_witness (generic_κ₀_ne_zero hκ),
   stratumA0_qInf_exceptional_witness (generic_κInf_ne_zero hκ),
   stratumB01_q1_secondStage_exceptional_witness κ,
   stratumBInf0_q0_exceptional_witness (generic_κ₀_ne_zero hκ),
   stratumBInf0_aInf_exceptional_witness κ,
   stratumBInfInf_qInf_exceptional_witness (generic_κInf_ne_zero hκ),
   stratumBInfInf_aInf_exceptional_witness κ⟩

/-- **Theorem 4.25 (`\label{thm:fibt}`, `main.tex` lines 1501–1519):**
The compactified moduli space `Con̄^V_Θ` (`CompactModuliSpace κ`) admits a surjective fibration
`π : Con̄^V_Θ → ℙ¹_ℂ` (`moduliFibration`) such that:
- **(i)** For every `t ∈ ℂˣ`, `π⁻¹(t)` in `CompactThreefoldX` is `HirzebruchSurface 2` and in
  `CompactModuliSpace κ` is canonically isomorphic to `OkamotoModuliSpace κ t = Bl₈(𝔽₂) \ Ok^V`
  with `K_{Bl₈(𝔽₂)}² = 0` and anticanonical `D₅⁽¹⁾` Okamoto divisor `Ok^V = -K_{Bl₈(𝔽₂)}`.
- **(ii)** `π⁻¹(0) = 𝒜₀ ∪ ℬ₀¹` with nonempty intersection `𝒜₀ ∩ ℬ₀¹ ≠ ∅`, `D · A₀ = D · B₀¹ = 1`,
  pre-blowup surfaces `A₀, B₀¹ ≃ 𝔽₁` (`K² = 8`), and post-blowup full preimages `xTildeA0 ≃ Bl₄(𝔽₁)`
  and `xTildeB01 ≃ Bl₂₊₂(𝔽₁)` (`K² = 4`).
- **(iii)** `π⁻¹(∞) = ℬ_∞⁰ ∪ ℬ_∞^∞ ∪ ℱ_∞⁺ ∪ ℱ_∞⁻` with nonempty intersections `ℬ_∞^{0,∞} ∩ ℱ_∞^±`,
  `D · B_∞⁰ = D · B_∞^∞ = 1`, pre-blowup `B_∞⁰, B_∞^∞ ≃ 𝔽₁`, post-blowup full preimages
  `xTildeBInf0, xTildeBInfInf ≃ Bl₄(𝔽₁)` (`K² = 4`), `D · A_∞ = 0` (`𝒜_∞ ≃ 𝔽₀`, `K² = 8`), and
  `ℱ_∞^± ≃ ℙ¹ × ℙ¹`. -/
theorem theorem_4_25_fibration {κ : SpectralData} (hκ : κ.IsGeneric) :
    Function.Surjective (moduliFibration (κ := κ)) ∧
    -- (i) Generic fibers t ∈ ℂˣ are Okamoto spaces (Bl₈(𝔽₂) \ Ok^V)
    (∀ t : ℂˣ,
      Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtGenericT t} ≃
        HirzebruchSurface 2)) ∧
    (∀ t : ℂˣ,
      Nonempty ({x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t} ≃
        OkamotoModuliSpace κ t)) ∧
    bl8F2Form (ruledBlowupCanonical 2 0 8) (ruledBlowupCanonical 2 0 8) = 0 ∧
    okamotoDivisorPV = -ruledBlowupCanonical 2 0 8 ∧
    -- (ii) Fiber over t = 0: 𝒜₀ ∪ ℬ₀¹, pre-blowup 𝔽₁ & post-blowup Bl₄(𝔽₁) / Bl₂₊₂(𝔽₁)
    (moduliFibration (κ := κ)) ⁻¹' {p1Zero} = stratumA0 κ ∪ stratumB01 κ ∧
    (stratumA0 κ ∩ stratumB01 κ).Nonempty ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtA0} ≃
      HirzebruchSurface 1) ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtB01} ≃
      HirzebruchSurface 1) ∧
    Nonempty (xTildeA0 κ ≃ Bl4F1 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ)) ∧
    Nonempty (xTildeB01 κ ≃ Bl2InfNearF1 0 (-1) 0 κ.κ₁) ∧
    picMTildeForm picMtExtDiv picMtA0 = 1 ∧
    picMTildeForm picMtExtDiv picMtB01 = 1 ∧
    hirzebruchF1Form (ruledBlowupCanonical 1 0 0)
      (ruledBlowupCanonical 1 0 0) = 8 ∧
    bl4F1Form (ruledBlowupCanonical 1 0 4) (ruledBlowupCanonical 1 0 4) = 4 ∧
    -- (iii) Fiber over t = ∞: ℬ_∞⁰ ∪ ℬ_∞^∞ ∪ ℱ_∞⁺ ∪ ℱ_∞⁻, pre-blowup 𝔽₁ & post-blowup Bl₄(𝔽₁)
    (moduliFibration (κ := κ)) ⁻¹' {p1Inf} =
      stratumBInf0 κ ∪ stratumBInfInf κ ∪ stratumFInfPlus κ ∪ stratumFInfMinus κ ∧
    (stratumBInf0 κ ∩ stratumFInfPlus κ).Nonempty ∧
    (stratumBInf0 κ ∩ stratumFInfMinus κ).Nonempty ∧
    (stratumBInfInf κ ∩ stratumFInfPlus κ).Nonempty ∧
    (stratumBInfInf κ ∩ stratumFInfMinus κ).Nonempty ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInf0} ≃
      HirzebruchSurface 1) ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInfInf} ≃
      HirzebruchSurface 1) ∧
    Nonempty (xTildeBInf0 κ ≃ Bl4F1 0 κ.κ₀ 0 1) ∧
    Nonempty (xTildeBInfInf κ ≃ Bl4F1 (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1)) ∧
    Nonempty (excFInfPlusX κ ≃ P1Point × P1Point) ∧
    Nonempty (excFInfMinusX κ ≃ P1Point × P1Point) ∧
    picMTildeForm picMtExtDiv picMtBInf0 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInfInf = 1 ∧
    picMTildeForm picMtExtDiv picMtAInf = 0 ∧
    hirzebruchF0Form (ruledBlowupCanonical 0 0 0)
      (ruledBlowupCanonical 0 0 0) = 8 :=
  ⟨moduliFibration_surjective κ,
   fun t ↦ ⟨surfaceGenericTEquivHirzebruch2 t⟩,
   fun t ↦ ⟨fiberOverCStarEquivOkamoto (generic_κ₀_ne_zero hκ) (generic_κInf_ne_zero hκ) t⟩,
   bl8F2_canonical_self,
   okamotoDivisorPV_eq_neg_canonical.1,
   fiberZero_eq_union κ,
   stratumA0_inter_stratumB01_nonempty κ,
   ⟨surfaceA0EquivHirzebruch1⟩,
   ⟨surfaceB01EquivHirzebruch1⟩,
   ⟨xTildeA0EquivBl4F1 κ⟩,
   ⟨xTildeB01EquivBl2InfNearF1 κ⟩,
   picMTildeForm_extDiv_A0,
   picMTildeForm_extDiv_B01,
   hirzebruchF1_canonical_self,
   bl4F1_canonical_self,
   fiberInfty_eq_union κ,
   stratumBInf0_inter_stratumFInfPlus_nonempty κ,
   stratumBInf0_inter_stratumFInfMinus_nonempty κ,
   stratumBInfInf_inter_stratumFInfPlus_nonempty κ,
   stratumBInfInf_inter_stratumFInfMinus_nonempty κ,
   ⟨surfaceBInf0EquivHirzebruch1⟩,
   ⟨surfaceBInfInfEquivHirzebruch1⟩,
   ⟨xTildeBInf0EquivBl4F1 κ⟩,
   ⟨xTildeBInfInfEquivBl4F1 κ⟩,
   ⟨excFInfPlusEquivP1ProdP1 κ⟩,
   ⟨excFInfMinusEquivP1ProdP1 κ⟩,
   picMTildeForm_extDiv_BInf0,
   picMTildeForm_extDiv_BInfInf,
   picMTildeForm_extDiv_AInf,
   hirzebruchF0_canonical_self⟩

/-- **Introduction Theorem D (`\label{thm:fibtA}`, `main.tex` lines 292–300):**
Restatement of Theorem 4.25 in the Introduction. -/
theorem intro_theorem_D {κ : SpectralData} (hκ : κ.IsGeneric) :
    Function.Surjective (moduliFibration (κ := κ)) ∧
    (∀ t : ℂˣ,
      Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtGenericT t} ≃
        HirzebruchSurface 2)) ∧
    (∀ t : ℂˣ,
      Nonempty ({x : CompactModuliSpace κ // moduliFibration x = p1OfComplex t} ≃
        OkamotoModuliSpace κ t)) ∧
    bl8F2Form (ruledBlowupCanonical 2 0 8) (ruledBlowupCanonical 2 0 8) = 0 ∧
    okamotoDivisorPV = -ruledBlowupCanonical 2 0 8 ∧
    (moduliFibration (κ := κ)) ⁻¹' {p1Zero} = stratumA0 κ ∪ stratumB01 κ ∧
    (stratumA0 κ ∩ stratumB01 κ).Nonempty ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtA0} ≃
      HirzebruchSurface 1) ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtB01} ≃
      HirzebruchSurface 1) ∧
    Nonempty (xTildeA0 κ ≃ Bl4F1 0 (-κ.κ₀) (-inftyBranchPlus κ) (-inftyBranchMinus κ)) ∧
    Nonempty (xTildeB01 κ ≃ Bl2InfNearF1 0 (-1) 0 κ.κ₁) ∧
    picMTildeForm picMtExtDiv picMtA0 = 1 ∧
    picMTildeForm picMtExtDiv picMtB01 = 1 ∧
    hirzebruchF1Form (ruledBlowupCanonical 1 0 0)
      (ruledBlowupCanonical 1 0 0) = 8 ∧
    bl4F1Form (ruledBlowupCanonical 1 0 4) (ruledBlowupCanonical 1 0 4) = 4 ∧
    (moduliFibration (κ := κ)) ⁻¹' {p1Inf} =
      stratumBInf0 κ ∪ stratumBInfInf κ ∪ stratumFInfPlus κ ∪ stratumFInfMinus κ ∧
    (stratumBInf0 κ ∩ stratumFInfPlus κ).Nonempty ∧
    (stratumBInf0 κ ∩ stratumFInfMinus κ).Nonempty ∧
    (stratumBInfInf κ ∩ stratumFInfPlus κ).Nonempty ∧
    (stratumBInfInf κ ∩ stratumFInfMinus κ).Nonempty ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInf0} ≃
      HirzebruchSurface 1) ∧
    Nonempty ({x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInfInf} ≃
      HirzebruchSurface 1) ∧
    Nonempty (xTildeBInf0 κ ≃ Bl4F1 0 κ.κ₀ 0 1) ∧
    Nonempty (xTildeBInfInf κ ≃ Bl4F1 (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1)) ∧
    Nonempty (excFInfPlusX κ ≃ P1Point × P1Point) ∧
    Nonempty (excFInfMinusX κ ≃ P1Point × P1Point) ∧
    picMTildeForm picMtExtDiv picMtBInf0 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInfInf = 1 ∧
    picMTildeForm picMtExtDiv picMtAInf = 0 ∧
    hirzebruchF0Form (ruledBlowupCanonical 0 0 0)
      (ruledBlowupCanonical 0 0 0) = 8 :=
  theorem_4_25_fibration hκ

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Witness -/

/-- Concrete generic open PV parameter `(t = 1, q = 2, pHat = 0)` on `M × ℂ`. -/
def benchmarkOpenParam : GenericPVParams where
  t := 1
  q := ⟨2, by norm_num, by norm_num⟩
  pHat := 0

theorem benchmarkOpenParam_def :
    benchmarkOpenParam = ⟨1, ⟨2, by norm_num, by norm_num⟩, 0⟩ := by rfl

/-- **Joint intended-domain non-vacuity witness:** simultaneously instantiates generic
spectral data (`benchmarkSpectralData`), PV-type minimality (`pvConnO0O2_isPVType`),
Okamoto parametrization injectivity (`okamotoConnection_injective_of_isGeneric`),
compatibility of `openModuliEmbed` with `fiberOverCStarEquivOkamoto`, nonempty special-fiber
intersections, the order-16 symmetry group (`prop_4_26_symmetry_group`), Introduction Theorems
A, B, C, D, Theorem 4.25, and `theorem_4_25_specialFiber_blowupCount_counterexample` on
concrete generic parameters `(t = 1, q = 2, pHat = 0)`. -/
theorem joint_main_theorems_benchmark_witness :
    benchmarkSpectralData.IsGeneric ∧
    IsPVType (pvConnO0O2 benchmarkSpectralData benchmarkOpenParam.t
      benchmarkOpenParam.q benchmarkOpenParam.pHat) ∧
    Function.Injective (okamotoConnection benchmarkSpectralData benchmarkOpenParam.t) ∧
    moduliFibration (openModuliEmbed (κ := benchmarkSpectralData) benchmarkOpenParam) =
      p1OfComplex (1 : ℂ) ∧
    fiberOverCStarEquivOkamoto (generic_κ₀_ne_zero benchmarkSpectralData_isGeneric)
        (generic_κInf_ne_zero benchmarkSpectralData_isGeneric) benchmarkOpenParam.t
        ⟨openModuliEmbed benchmarkOpenParam, moduliFibration_openModuli benchmarkOpenParam⟩ =
      OkamotoModuliSpace.openPt benchmarkOpenParam.q benchmarkOpenParam.pHat ∧
    (stratumA0 benchmarkSpectralData ∩ stratumB01 benchmarkSpectralData).Nonempty ∧
    (stratumBInf0 benchmarkSpectralData ∩ stratumFInfPlus benchmarkSpectralData).Nonempty ∧
    (stratumBInfInf benchmarkSpectralData ∩ stratumFInfMinus benchmarkSpectralData).Nonempty ∧
    Nat.card pvSymmetrySubgroup = 16 ∧
    picMTildeForm picMTildeCanonical picMTildeCanonical = 5 ∧
    picMtDivRaw = picMtExtDiv ∧
    Function.Surjective (xTildeProj (κ := benchmarkSpectralData)) ∧
    Function.Surjective (moduliFibration (κ := benchmarkSpectralData)) ∧
    (bl4F1Form (ruledBlowupCanonical 1 0 4) (ruledBlowupCanonical 1 0 4) = 4 ∧
      (4 : ℤ) ≠ 8 ∧ (4 : ℤ) ≠ 6) ∧
    picMTildeForm picMtExtDiv picMtA0 = 1 ∧
    picMTildeForm picMtExtDiv picMtB01 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInf0 = 1 ∧
    picMTildeForm picMtExtDiv picMtBInfInf = 1 :=
  ⟨benchmarkSpectralData_isGeneric,
   pvConnO0O2_isPVType benchmarkSpectralData_isGeneric benchmarkOpenParam.t
     benchmarkOpenParam.q benchmarkOpenParam.pHat,
   okamotoConnection_injective_of_isGeneric benchmarkSpectralData_isGeneric benchmarkOpenParam.t,
   by rw [moduliFibration_openModuli, benchmarkOpenParam_def]; rfl,
   fiberOverCStarEquivOkamoto_openModuli (generic_κ₀_ne_zero benchmarkSpectralData_isGeneric)
     (generic_κInf_ne_zero benchmarkSpectralData_isGeneric) benchmarkOpenParam.t
     benchmarkOpenParam.q benchmarkOpenParam.pHat,
   stratumA0_inter_stratumB01_nonempty benchmarkSpectralData,
   stratumBInf0_inter_stratumFInfPlus_nonempty benchmarkSpectralData,
   stratumBInfInf_inter_stratumFInfMinus_nonempty benchmarkSpectralData,
   prop_4_26_symmetry_group.1,
   intro_theorem_A.1,
   intro_theorem_B.2.1,
   (intro_theorem_C benchmarkSpectralData_isGeneric).1,
   (intro_theorem_D benchmarkSpectralData_isGeneric).1,
   (theorem_4_25_specialFiber_blowupCount_counterexample benchmarkSpectralData_isGeneric).1,
   picMTildeForm_extDiv_A0,
   picMTildeForm_extDiv_B01,
   picMTildeForm_extDiv_BInf0,
   picMTildeForm_extDiv_BInfInf⟩

end

end Papers.arxiv_2511_04561
