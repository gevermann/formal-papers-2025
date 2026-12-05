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

public import Papers.arxiv_2511_04561.BlowupSurfacesF1
public import Papers.arxiv_2511_04561.BoundaryConnectionsInfty
public import Papers.arxiv_2511_04561.PVConfluence
public import Papers.arxiv_2511_04561.ThreefoldContraction

import all Papers.arxiv_2511_04561.CurveBlowups
import all Papers.arxiv_2511_04561.ExtensionBundle
import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Unpunctured Threefold Blow-up `X̃ → X` and Compactified Moduli Space `Con̄^V_Θ` (`Section 4.5`)

Constructs the genuine unpunctured blown-up threefold `BlowupThreefoldXTilde κ` over
`CompactThreefoldX` (`X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))`), the deleted threefold Okamoto divisor
`okamotoThreefoldDivisorSet κ`, and the compactified moduli space
`CompactModuliSpace κ = {x : BlowupThreefoldXTilde κ // x ∉ D̃}` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Genuine unpunctured 7-chart blow-up `BlowupThreefoldXTilde κ` of `CompactThreefoldX`:**
   - `XTildeChartQ0Fin κ` (`U₀ \ (Q^∞ ∪ B_∞⁰ ∪ B_∞^∞)`) and `XTildeChartQ0Inf κ`
     (`U₀ \ (A₀ ∪ Q^∞ ∪ B_∞^∞)`), blowing up `P⁰ = 0, κ₀` along the full closed surface `𝒬⁰`
     (including `𝒜₀ ∩ 𝒬⁰` and `ℬ_∞⁰ ∩ 𝒬⁰`) and glued via `(t₀ q₁) / (t₁ (q₀ - q₁))`.
   - `XTildeChartQInfFin κ` (`U₀ \ (Q⁰ ∪ B_∞⁰ ∪ B_∞^∞)`) and `XTildeChartQInfInf κ`
     (`U₀ \ (A₀ ∪ Q⁰ ∪ B_∞⁰)`), blowing up `P⁰ = -β_±` along the full closed surface `𝒬^∞`
     (including `𝒜₀ ∩ 𝒬^∞` and `ℬ_∞^∞ ∩ 𝒬^∞`) and glued via `(t₀ q₀) / (t₁ (q₀ - q₁))`.
   - `XTildeChartQ1 κ` (`U₁ \ (A_∞ ∪ B_∞^∞)`), performing the full 2-stage blow-up of
     `P¹ = 0, -1` and `e₁₀⁺ = [1 : 0]`, `e₁₀⁻ = [1 : κ₁]` along `𝒬¹ \ 𝒜_∞` (including
     `ℬ₀¹ ∩ 𝒬¹`, with zero `ℬ₀¹` excision).
   - `XTildeChartAInf` (`U₁ ∩ ((Q¹ᶜ ∩ B_∞^∞ᶜ) ∪ A_∞)`), performing the 1-stage blow-up of
     `P¹ = 0, -1` along all of `𝒜_∞`.
   - `XTildeChartPlain`, covering `(Q⁰ ∪ Q¹ ∪ Q^∞ ∪ A_∞)ᶜ` (with zero `𝒜₀` exception).
   Glued into `BlowupThreefoldXTilde κ` with surjective blow-down `xTildeProj` (bijective off
   `𝒬⁰ ∪ 𝒬¹ ∪ 𝒬^∞ ∪ 𝒜_∞`) and `xTildeFibration : BlowupThreefoldXTilde κ → P1Point`.
2. **Strict transforms, deleted divisor, and `CompactModuliSpace κ`:**
   explicit geometric strict-transform loci `strictWX`, `strictQ0X`, `strictQInfX`, `strictQ1X`,
   `strictExcQ1PlusX`, `strictExcQ1MinusX`, `strictAInfX`, their union
   `okamotoThreefoldDivisorSet κ`, complement `CompactModuliSpace κ`, fibration
   `moduliFibration`, and injective open embedding `openModuliEmbed : GenericPVParams → ...`.
-/

public section

open Complex Matrix
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### 1. Private Projective & `BlowupMTilde` Helpers -/

private theorem rep_mkP1_tb (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

private theorem p1_rep_fst_ne_zero_tb {p : P1Point} (h1 : p.rep 1 = 0) : p.rep 0 ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1_rep_snd_ne_zero_tb {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem eq_p1Zero_of_rep_zero_tb {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]

private theorem eq_p1Inf_of_rep_one_tb {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

private theorem eq_p1One_of_rep_eq_tb {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

private theorem p1Zero_rep_tb {p : P1Point} (h : p = p1Zero) : p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk, p1_rep_snd_ne_zero_tb (by simpa using hmk)⟩

private theorem p1Inf_rep_tb {p : P1Point} (h : p = p1Inf) : p.rep 1 = 0 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Inf := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Inf_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk.symm, p1_rep_fst_ne_zero_tb (by simpa using hmk.symm)⟩

private theorem p1_eq_iff_rep_cross_tb {p q : P1Point} :
    p = q ↔ p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep, ← mkP1_def, ← mkP1_def]
  exact mkP1_eq_iff_cross

private theorem p1_unique_of_cross_tb {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {e₁ e₂ : P1Point}
    (h₁ : a * e₁.rep 1 = b * e₁.rep 0) (h₂ : a * e₂.rep 1 = b * e₂.rep 0) : e₁ = e₂ := by
  rw [p1_eq_iff_rep_cross_tb]
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linear_combination e₁.rep 0 * h₂ - e₂.rep 0 * h₁)
  · exact mul_left_cancel₀ hb (by linear_combination e₁.rep 1 * h₂ - e₂.rep 1 * h₁)

private def mkP1Cross (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    {e : P1Point // a * e.rep 1 = b * e.rep 0} :=
  have hne : (![a, b] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ hab.elim
    (fun ha ↦ ha (by simpa using congrFun h0 0)) (fun hb ↦ hb (by simpa using congrFun h0 1))
  ⟨mkP1 ![a, b] hne, by
    obtain ⟨c, -, hc⟩ := rep_mkP1_tb ![a, b] hne
    rw [congrFun hc 0, congrFun hc 1]; simp; ring⟩

private theorem scaleP1First_inv_self_tb {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First c⁻¹ (scaleP1First c p) = p := by
  rw [scaleP1First_mul (inv_ne_zero hc) hc, inv_mul_cancel₀ hc, scaleP1First_one]

private theorem scaleP1First_inj_tb {c : ℂ} (hc : c ≠ 0) {p₁ p₂ : P1Point}
    (h : scaleP1First c p₁ = scaleP1First c p₂) : p₁ = p₂ := by
  have h' := congrArg (scaleP1First c⁻¹) h
  rwa [scaleP1First_inv_self_tb hc, scaleP1First_inv_self_tb hc] at h'

private theorem scaleP1First_eq_p1Zero_iff_tb {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First c p = p1Zero ↔ p = p1Zero :=
  ⟨fun h ↦ scaleP1First_inj_tb hc (h.trans (scaleP1First_p1Zero c).symm),
   fun h ↦ h ▸ scaleP1First_p1Zero c⟩

private theorem scaleP1First_rep_tb {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    ∃ k : ℂ, k ≠ 0 ∧
      (scaleP1First c p).rep 0 = k * (c * p.rep 0) ∧
      (scaleP1First c p).rep 1 = k * p.rep 1 := by
  have hv : (![c * p.rep 0, p.rep 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp (congrFun h0 0)).resolve_left hc
    · exact congrFun h0 1)
  rw [scaleP1First_of_ne_zero hc p hv]
  obtain ⟨k, hk, hrep⟩ := rep_mkP1_tb ![c * p.rep 0, p.rep 1] hv
  exact ⟨k, hk, by simpa using congrFun hrep 0, by simpa using congrFun hrep 1⟩

private theorem y_h1_rep (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 1 * y.u.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := by
  have h := y.h1
  rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.u.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incM1_mk y.t.rep y.q.rep y.u.rep y.t.rep_ne_zero y.q.rep_ne_zero y.u.rep_ne_zero).mp h

private theorem y_h2_rep (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 0 * y.v.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := by
  have h := y.h2
  rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.v.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incM2_mk y.t.rep y.q.rep y.v.rep y.t.rep_ne_zero y.q.rep_ne_zero y.v.rep_ne_zero).mp h

private theorem y_h3_rep (y : BlowupMTilde) :
    y.u.rep 0 * y.v.rep 1 * y.q.rep 0 = y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := by
  have h := y.h3
  rw [← y.q.mk_rep, ← y.u.mk_rep, ← y.v.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incABC_mk y.q.rep y.u.rep y.v.rep y.q.rep_ne_zero y.u.rep_ne_zero y.v.rep_ne_zero).mp h

/-! ### 2. Unpunctured 7-Chart Blow-up `BlowupThreefoldXTilde κ` of `CompactThreefoldX` -/

/-- Chart `Q0Fin` of `X̃`: over `extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf)`, blowing up
`P⁰ = 0` and `P⁰ = κ.κ₀` along `y.q.rep 0 = 0` (covering `mtQ0 \ mtBInf0`, including `mtA0 ∩ mtQ0`).
-/
@[ext]
structure XTildeChartQ0Fin (κ : SpectralData) where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership excluding `Q^∞, B_∞⁰, B_∞^∞`. -/
  hy : y ∈ extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf)
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P⁰ : 1] ∈ ℙ¹_ℂ` in chart `.c0`. -/
  z : P1Point
  /-- Blow-up coordinate along `P⁰ = 0` over `Q⁰`. -/
  eQ0Plus : P1Point
  /-- Blow-up coordinate along `P⁰ = κ.κ₀` over `Q⁰`. -/
  eQ0Minus : P1Point
  /-- Incidence equation for `P⁰ = 0` along `y.q.rep 0 = 0`. -/
  inc_Q0Plus : y.q.rep 0 * z.rep 1 * eQ0Plus.rep 1 = y.q.rep 1 * z.rep 0 * eQ0Plus.rep 0
  /-- Incidence equation for `P⁰ = κ.κ₀` along `y.q.rep 0 = 0`. -/
  inc_Q0Minus :
    y.q.rep 0 * z.rep 1 * eQ0Minus.rep 1 =
      y.q.rep 1 * (z.rep 0 - κ.κ₀ * z.rep 1) * eQ0Minus.rep 0

/-- Chart `Q0Inf` of `X̃`: over `extChartOpen .c0 \ (mtA0 ∪ mtQInf ∪ mtBInfInf)`, blowing up
`P⁰ = 0` and `P⁰ = κ.κ₀` along `y.v.rep 0 = 0` (covering `mtQ0 \ mtA0`, including `mtBInf0 ∩ mtQ0`).
-/
@[ext]
structure XTildeChartQ0Inf (κ : SpectralData) where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership excluding `A₀, Q^∞, B_∞^∞`. -/
  hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQInf ∪ mtBInfInf)
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P⁰ : 1] ∈ ℙ¹_ℂ` in chart `.c0`. -/
  z : P1Point
  /-- Blow-up coordinate along `P⁰ = 0` over `Q⁰`. -/
  eQ0Plus : P1Point
  /-- Blow-up coordinate along `P⁰ = κ.κ₀` over `Q⁰`. -/
  eQ0Minus : P1Point
  /-- Incidence equation for `P⁰ = 0` along `y.v.rep 0 = 0`. -/
  inc_Q0Plus : y.v.rep 0 * z.rep 1 * eQ0Plus.rep 1 = y.v.rep 1 * z.rep 0 * eQ0Plus.rep 0
  /-- Incidence equation for `P⁰ = κ.κ₀` along `y.v.rep 0 = 0`. -/
  inc_Q0Minus :
    y.v.rep 0 * z.rep 1 * eQ0Minus.rep 1 =
      y.v.rep 1 * (z.rep 0 - κ.κ₀ * z.rep 1) * eQ0Minus.rep 0

/-- Chart `QInfFin` of `X̃`: over `extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf)`, blowing up
`P⁰ = -β_+` and `P⁰ = -β_-` along `y.q.rep 1 = 0` (covering `mtQInf \ mtBInfInf`, including
`mtA0 ∩ mtQInf`). -/
@[ext]
structure XTildeChartQInfFin (κ : SpectralData) where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership excluding `Q⁰, B_∞⁰, B_∞^∞`. -/
  hy : y ∈ extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf)
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P⁰ : 1] ∈ ℙ¹_ℂ` in chart `.c0`. -/
  z : P1Point
  /-- Blow-up coordinate along `P⁰ = -β_+` over `Q^∞`. -/
  eQInfPlus : P1Point
  /-- Blow-up coordinate along `P⁰ = -β_-` over `Q^∞`. -/
  eQInfMinus : P1Point
  /-- Incidence equation for `P⁰ = -β_+` along `y.q.rep 1 = 0`. -/
  inc_QInfPlus :
    y.q.rep 1 * z.rep 1 * eQInfPlus.rep 1 =
      y.q.rep 0 * (z.rep 0 + inftyBranchPlus κ * z.rep 1) * eQInfPlus.rep 0
  /-- Incidence equation for `P⁰ = -β_-` along `y.q.rep 1 = 0`. -/
  inc_QInfMinus :
    y.q.rep 1 * z.rep 1 * eQInfMinus.rep 1 =
      y.q.rep 0 * (z.rep 0 + inftyBranchMinus κ * z.rep 1) * eQInfMinus.rep 0

/-- Chart `QInfInf` of `X̃`: over `extChartOpen .c0 \ (mtA0 ∪ mtQ0 ∪ mtBInf0)`, blowing up
`P⁰ = -β_+` and `P⁰ = -β_-` along `y.u.rep 0 = 0` (covering `mtQInf \ mtA0`, including
`mtBInfInf ∩ mtQInf`). -/
@[ext]
structure XTildeChartQInfInf (κ : SpectralData) where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership excluding `A₀, Q⁰, B_∞⁰`. -/
  hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQ0 ∪ mtBInf0)
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P⁰ : 1] ∈ ℙ¹_ℂ` in chart `.c0`. -/
  z : P1Point
  /-- Blow-up coordinate along `P⁰ = -β_+` over `Q^∞`. -/
  eQInfPlus : P1Point
  /-- Blow-up coordinate along `P⁰ = -β_-` over `Q^∞`. -/
  eQInfMinus : P1Point
  /-- Incidence equation for `P⁰ = -β_+` along `y.u.rep 0 = 0`. -/
  inc_QInfPlus :
    y.u.rep 0 * z.rep 1 * eQInfPlus.rep 1 =
      y.u.rep 1 * (z.rep 0 + inftyBranchPlus κ * z.rep 1) * eQInfPlus.rep 0
  /-- Incidence equation for `P⁰ = -β_-` along `y.u.rep 0 = 0`. -/
  inc_QInfMinus :
    y.u.rep 0 * z.rep 1 * eQInfMinus.rep 1 =
      y.u.rep 1 * (z.rep 0 + inftyBranchMinus κ * z.rep 1) * eQInfMinus.rep 0

/-- Chart `Q1` of `X̃`: over `extChartOpen .c1 \ (mtAInf ∪ mtBInfInf)`, full 2-stage blow-up of
`P¹ = 0` (then `e₁₀⁺ = [1 : 0]`) and `P¹ = -1` (then `e₁₀⁻ = [1 : κ₁]`) along `𝒬¹ \ 𝒜_∞`,
including all of `ℬ₀¹ ∩ 𝒬¹`. -/
@[ext]
structure XTildeChartQ1 (κ : SpectralData) where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership excluding `A_∞, B_∞^∞`. -/
  hy : y ∈ extChartOpen .c1 \ (mtAInf ∪ mtBInfInf)
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P¹ : 1] ∈ ℙ¹_ℂ` in chart `.c1`. -/
  z : P1Point
  /-- First-stage blow-up coordinate along `P¹ = 0` over `Q¹`. -/
  e10Plus : P1Point
  /-- Second-stage blow-up coordinate along `e₁₀⁺ = [1 : 0]` over `Q¹`. -/
  e11Plus : P1Point
  /-- First-stage blow-up coordinate along `P¹ = -1` over `Q¹`. -/
  e10Minus : P1Point
  /-- Second-stage blow-up coordinate along `e₁₀⁻ = [1 : κ₁]` over `Q¹`. -/
  e11Minus : P1Point
  /-- First-stage incidence for `P¹ = 0`. -/
  inc_10Plus : y.v.rep 1 * z.rep 1 * e10Plus.rep 1 = y.v.rep 0 * z.rep 0 * e10Plus.rep 0
  /-- Second-stage incidence for `e₁₀⁺ = [1 : 0]`. -/
  inc_11Plus :
    y.v.rep 1 * e10Plus.rep 0 * e11Plus.rep 1 = y.v.rep 0 * e10Plus.rep 1 * e11Plus.rep 0
  /-- First-stage incidence for `P¹ = -1`. -/
  inc_10Minus :
    y.v.rep 1 * z.rep 1 * e10Minus.rep 1 = y.v.rep 0 * (z.rep 0 + z.rep 1) * e10Minus.rep 0
  /-- Second-stage incidence for `e₁₀⁻ = [1 : κ₁]`. -/
  inc_11Minus :
    y.v.rep 1 * e10Minus.rep 0 * e11Minus.rep 1 =
      y.v.rep 0 * (e10Minus.rep 1 - κ.κ₁ * e10Minus.rep 0) * e11Minus.rep 0

/-- Chart `AInf` of `X̃`: 1-stage blow-up of `P¹ = 0` and `P¹ = -1` over
`extChartOpen .c1 ∩ ((mtQ1ᶜ ∩ mtBInfInfᶜ) ∪ mtAInf)`, covering all of `𝒜_∞` (including
`ℬ_∞⁰ ∩ 𝒜_∞`, `ℬ_∞^∞ ∩ 𝒜_∞`, and `𝒬¹ ∩ 𝒜_∞`). -/
@[ext]
structure XTildeChartAInf where
  /-- Base point `y ∈ M̃`. -/
  y : BlowupMTilde
  /-- Chart membership in `extChartOpen .c1`. -/
  hy : y ∈ extChartOpen .c1
  /-- Exclusion of `(Q¹ ∪ B_∞^∞) \ A_∞`. -/
  hyDom : (y ∉ mtQ1 ∧ y ∉ mtBInfInf) ∨ y ∈ mtAInf
  /-- Vertical projective fiber coordinate `[z₀ : z₁] = [P¹ : 1] ∈ ℙ¹_ℂ` in chart `.c1`. -/
  z : P1Point
  /-- Blow-up coordinate along `P¹ = 0` over `A_∞`. -/
  e1Plus : P1Point
  /-- Blow-up coordinate along `P¹ = -1` over `A_∞`. -/
  e1Minus : P1Point
  /-- Incidence equation for `P¹ = 0`. -/
  inc_1Plus : y.v.rep 1 * z.rep 1 * e1Plus.rep 1 = y.v.rep 0 * z.rep 0 * e1Plus.rep 0
  /-- Incidence equation for `P¹ = -1`. -/
  inc_1Minus :
    y.v.rep 1 * z.rep 1 * e1Minus.rep 1 = y.v.rep 0 * (z.rep 0 + z.rep 1) * e1Minus.rep 0

/-- Chart `Plain` of `X̃`: purely the unblown-up locus `{x : X // π(x) ∉ Q⁰ ∪ Q¹ ∪ Q^∞ ∪ A_∞}`
(with zero `𝒜₀` exception). -/
@[ext]
structure XTildeChartPlain where
  /-- Point of `CompactThreefoldX`. -/
  x : CompactThreefoldX
  /-- Strictly away from all four blow-up base curves `Q⁰ ∪ Q¹ ∪ Q^∞ ∪ A_∞`. -/
  hx : compactThreefoldProj x ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf

/-- Disjoint union of all seven unpunctured blow-up charts of `BlowupThreefoldXTilde κ`. -/
inductive XTildePre (κ : SpectralData) : Type where
  /-- Chart `Q0Fin` over `U₀ \ (Q^∞ ∪ B_∞⁰ ∪ B_∞^∞)`. -/
  | q0Fin : XTildeChartQ0Fin κ → XTildePre κ
  /-- Chart `Q0Inf` over `U₀ \ (A₀ ∪ Q^∞ ∪ B_∞^∞)`. -/
  | q0Inf : XTildeChartQ0Inf κ → XTildePre κ
  /-- Chart `QInfFin` over `U₀ \ (Q⁰ ∪ B_∞⁰ ∪ B_∞^∞)`. -/
  | qInfFin : XTildeChartQInfFin κ → XTildePre κ
  /-- Chart `QInfInf` over `U₀ \ (A₀ ∪ Q⁰ ∪ B_∞⁰)`. -/
  | qInfInf : XTildeChartQInfInf κ → XTildePre κ
  /-- Chart `Q1` over `U₁ \ (A_∞ ∪ B_∞^∞)`. -/
  | q1 : XTildeChartQ1 κ → XTildePre κ
  /-- Chart `AInf` covering all of `A_∞`. -/
  | aInf : XTildeChartAInf → XTildePre κ
  /-- Chart `Plain` away from `Q⁰ ∪ Q¹ ∪ Q^∞ ∪ A_∞`. -/
  | plain : XTildeChartPlain → XTildePre κ

/-- Projection from the 7-chart pre-quotient `XTildePre κ` to `CompactThreefoldX`. -/
def xTildePreProj {κ : SpectralData} : XTildePre κ → CompactThreefoldX
  | .q0Fin a => Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩
  | .q0Inf a => Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩
  | .qInfFin a => Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩
  | .qInfInf a => Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩
  | .q1 a => Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨a.y, a.hy.1⟩, a.z⟩
  | .aInf a => Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨a.y, a.hy⟩, a.z⟩
  | .plain a => a.x

@[simp] theorem xTildePreProj_q0Fin {κ : SpectralData} (a : XTildeChartQ0Fin κ) :
    xTildePreProj (.q0Fin a) = Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_q0Inf {κ : SpectralData} (a : XTildeChartQ0Inf κ) :
    xTildePreProj (.q0Inf a) = Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_qInfFin {κ : SpectralData} (a : XTildeChartQInfFin κ) :
    xTildePreProj (.qInfFin a) =
      Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_qInfInf {κ : SpectralData} (a : XTildeChartQInfInf κ) :
    xTildePreProj (.qInfInf a) =
      Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨a.y, a.hy.1⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_q1 {κ : SpectralData} (a : XTildeChartQ1 κ) :
    xTildePreProj (.q1 a) = Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨a.y, a.hy.1⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_aInf {κ : SpectralData} (a : XTildeChartAInf) :
    xTildePreProj (.aInf a : XTildePre κ) =
      Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨a.y, a.hy⟩, a.z⟩ := by
  rfl

@[simp] theorem xTildePreProj_plain {κ : SpectralData} (a : XTildeChartPlain) :
    xTildePreProj (.plain a : XTildePre κ) = a.x := by rfl

private theorem c0_v1_ne_zero {y : BlowupMTilde} (hy0 : y ∈ extChartOpen .c0)
    (hBInfInf : y ∉ mtBInfInf) : y.v.rep 1 ≠ 0 := by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or] at hy0
  intro hv1
  have hv0 := p1_rep_fst_ne_zero_tb hv1
  have hh2 := y_h2_rep y; rw [hv1, mul_zero] at hh2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2.symm).resolve_right hv0) with ht1 | hsub
  · have hh1 := y_h1_rep y; rw [ht1, zero_mul, zero_mul] at hh1
    rcases mul_eq_zero.mp hh1 with htq | hu1
    · rcases mul_eq_zero.mp htq with ht0 | hq1
      · exact p1_rep_fst_ne_zero_tb ht1 ht0
      · exact hBInfInf ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Inf_of_rep_one_tb hq1⟩
    · exact hy0.2 ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Inf_of_rep_one_tb hu1,
        eq_p1Inf_of_rep_one_tb hv1⟩
  · have hq01 : y.q.rep 0 = y.q.rep 1 := sub_eq_zero.mp hsub
    have hq1 : y.q.rep 1 ≠ 0 := fun h1 ↦
      y.q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact hq01.trans h1; exact h1])
    have hh1 := y_h1_rep y; rw [hq01, sub_self, mul_zero, zero_mul] at hh1
    rcases mul_eq_zero.mp hh1 with htq | hu1
    · exact hy0.1.1 ⟨eq_p1Zero_of_rep_zero_tb ((mul_eq_zero.mp htq).resolve_right hq1),
        eq_p1One_of_rep_eq_tb hq01⟩
    · exact hy0.1.2 ⟨eq_p1One_of_rep_eq_tb hq01, eq_p1Inf_of_rep_one_tb hu1,
        eq_p1Inf_of_rep_one_tb hv1⟩

private theorem c0_v0_eq_zero_iff {y : BlowupMTilde} (hA0 : y ∉ mtA0) :
    y.v.rep 0 = 0 ↔ y ∈ mtQ0 := by
  refine ⟨fun hv0 ↦ ?_, fun hy ↦ (p1Zero_rep_tb hy.2).1⟩
  have hv1 := p1_rep_snd_ne_zero_tb hv0
  have hh2 := y_h2_rep y; rw [hv0, mul_zero] at hh2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2).resolve_right hv1) with ht0 | hq0
  · have hh3 := y_h3_rep y; rw [hv0, zero_mul, zero_mul] at hh3
    rcases mul_eq_zero.mp hh3 with huv | hq0'
    · rcases mul_eq_zero.mp huv with hu0 | hv1'
      · exact (hA0 ⟨eq_p1Zero_of_rep_zero_tb ht0, eq_p1Zero_of_rep_zero_tb hu0,
          eq_p1Zero_of_rep_zero_tb hv0⟩).elim
      · exact (hv1 hv1').elim
    · exact ⟨eq_p1Zero_of_rep_zero_tb hq0', eq_p1Zero_of_rep_zero_tb hv0⟩
  · exact ⟨eq_p1Zero_of_rep_zero_tb hq0, eq_p1Zero_of_rep_zero_tb hv0⟩

private theorem c0_u1_ne_zero {y : BlowupMTilde} (hy0 : y ∈ extChartOpen .c0)
    (hBInf0 : y ∉ mtBInf0) : y.u.rep 1 ≠ 0 := by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or] at hy0
  intro hu1
  have hu0 := p1_rep_fst_ne_zero_tb hu1
  have hh1 := y_h1_rep y; rw [hu1, mul_zero] at hh1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh1.symm).resolve_right hu0) with ht1 | hsub
  · have hh2 := y_h2_rep y; rw [ht1, zero_mul, zero_mul] at hh2
    rcases mul_eq_zero.mp hh2 with htq | hv1
    · rcases mul_eq_zero.mp htq with ht0 | hq0
      · exact p1_rep_fst_ne_zero_tb ht1 ht0
      · exact hBInf0 ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Zero_of_rep_zero_tb hq0⟩
    · exact hy0.2 ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Inf_of_rep_one_tb hu1,
        eq_p1Inf_of_rep_one_tb hv1⟩
  · have hq01 : y.q.rep 0 = y.q.rep 1 := sub_eq_zero.mp hsub
    have hq1 : y.q.rep 1 ≠ 0 := fun h1 ↦
      y.q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact hq01.trans h1; exact h1])
    have hh2 := y_h2_rep y; rw [hq01, sub_self, mul_zero, zero_mul] at hh2
    rcases mul_eq_zero.mp hh2 with htq | hv1
    · exact hy0.1.1 ⟨eq_p1Zero_of_rep_zero_tb ((mul_eq_zero.mp htq).resolve_right hq1),
        eq_p1One_of_rep_eq_tb hq01⟩
    · exact hy0.1.2 ⟨eq_p1One_of_rep_eq_tb hq01, eq_p1Inf_of_rep_one_tb hu1,
        eq_p1Inf_of_rep_one_tb hv1⟩

private theorem c0_u0_eq_zero_iff {y : BlowupMTilde} (hA0 : y ∉ mtA0) :
    y.u.rep 0 = 0 ↔ y ∈ mtQInf := by
  refine ⟨fun hu0 ↦ ?_, fun hy ↦ (p1Zero_rep_tb hy.2).1⟩
  have hu1 := p1_rep_snd_ne_zero_tb hu0
  have hh1 := y_h1_rep y; rw [hu0, mul_zero] at hh1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh1).resolve_right hu1) with ht0 | hq1
  · have hh3 := y_h3_rep y; rw [hu0, zero_mul, zero_mul] at hh3
    rcases mul_eq_zero.mp hh3.symm with hvu | hq1'
    · rcases mul_eq_zero.mp hvu with hv0 | hu1'
      · exact (hA0 ⟨eq_p1Zero_of_rep_zero_tb ht0, eq_p1Zero_of_rep_zero_tb hu0,
          eq_p1Zero_of_rep_zero_tb hv0⟩).elim
      · exact (hu1 hu1').elim
    · exact ⟨eq_p1Inf_of_rep_one_tb hq1', eq_p1Zero_of_rep_zero_tb hu0⟩
  · exact ⟨eq_p1Inf_of_rep_one_tb hq1, eq_p1Zero_of_rep_zero_tb hu0⟩

private theorem c0_q0_eq_zero_iff {y : BlowupMTilde} (hBInf0 : y ∉ mtBInf0) :
    y.q.rep 0 = 0 ↔ y ∈ mtQ0 := by
  refine ⟨fun hq0 ↦ ?_, fun hy ↦ (p1Zero_rep_tb hy.1).1⟩
  have hq1 := p1_rep_snd_ne_zero_tb hq0
  have hh2 := y_h2_rep y; rw [hq0, mul_zero, zero_mul, zero_sub] at hh2
  rcases mul_eq_zero.mp hh2.symm with htnq | hv0
  · exact (hBInf0 ⟨eq_p1Inf_of_rep_one_tb
        ((mul_eq_zero.mp htnq).resolve_right (neg_ne_zero.mpr hq1)),
      eq_p1Zero_of_rep_zero_tb hq0⟩).elim
  · exact ⟨eq_p1Zero_of_rep_zero_tb hq0, eq_p1Zero_of_rep_zero_tb hv0⟩

private theorem c0_q1_eq_zero_iff {y : BlowupMTilde} (hBInfInf : y ∉ mtBInfInf) :
    y.q.rep 1 = 0 ↔ y ∈ mtQInf := by
  refine ⟨fun hq1 ↦ ?_, fun hy ↦ (p1Inf_rep_tb hy.1).1⟩
  have hq0 := p1_rep_fst_ne_zero_tb hq1
  have hh1 := y_h1_rep y; rw [hq1, mul_zero, zero_mul, sub_zero] at hh1
  rcases mul_eq_zero.mp hh1.symm with htq | hu0
  · exact (hBInfInf ⟨eq_p1Inf_of_rep_one_tb ((mul_eq_zero.mp htq).resolve_right hq0),
      eq_p1Inf_of_rep_one_tb hq1⟩).elim
  · exact ⟨eq_p1Inf_of_rep_one_tb hq1, eq_p1Zero_of_rep_zero_tb hu0⟩

private theorem c1_v0_ne_zero {y : BlowupMTilde} (hy1 : y ∈ extChartOpen .c1) : y.v.rep 0 ≠ 0 := by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or] at hy1
  intro hv0
  have hv1 := p1_rep_snd_ne_zero_tb hv0
  have hh2 := y_h2_rep y; rw [hv0, mul_zero] at hh2
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2).resolve_right hv1) with ht0 | hq0
  · have hq0 : y.q.rep 0 ≠ 0 := fun h0 ↦
      hy1.1.2 ⟨eq_p1Zero_of_rep_zero_tb h0, eq_p1Zero_of_rep_zero_tb hv0⟩
    have hh3 := y_h3_rep y; rw [hv0, zero_mul, zero_mul] at hh3
    have hu0 : y.u.rep 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hh3).resolve_right hq0)).resolve_right hv1
    exact hy1.1.1 ⟨eq_p1Zero_of_rep_zero_tb ht0, eq_p1Zero_of_rep_zero_tb hu0,
      eq_p1Zero_of_rep_zero_tb hv0⟩
  · exact hy1.1.2 ⟨eq_p1Zero_of_rep_zero_tb hq0, eq_p1Zero_of_rep_zero_tb hv0⟩

private theorem c1_v1_eq_zero_iff {y : BlowupMTilde} (hy1 : y ∈ extChartOpen .c1) :
    y.v.rep 1 = 0 ↔ y ∈ mtQ1 ∪ mtAInf ∪ mtBInfInf := by
  refine ⟨fun hv1 ↦ ?_, fun hy ↦ ?_⟩
  · have hv0 := c1_v0_ne_zero hy1
    have hh2 := y_h2_rep y; rw [hv1, mul_zero] at hh2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hh2.symm).resolve_right hv0) with ht1 | hsub
    · have hh1 := y_h1_rep y; rw [ht1, zero_mul, zero_mul] at hh1
      rcases mul_eq_zero.mp hh1 with htq | hu1
      · rcases mul_eq_zero.mp htq with ht0 | hq1
        · exact absurd ht0 (p1_rep_fst_ne_zero_tb ht1)
        · exact Or.inr ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Inf_of_rep_one_tb hq1⟩
      · exact Or.inl (Or.inr ⟨eq_p1Inf_of_rep_one_tb ht1, eq_p1Inf_of_rep_one_tb hu1,
          eq_p1Inf_of_rep_one_tb hv1⟩)
    · have hq01 : y.q.rep 0 = y.q.rep 1 := sub_eq_zero.mp hsub
      have hq1 : y.q.rep 1 ≠ 0 := fun h1 ↦
        y.q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact hq01.trans h1; exact h1])
      have hh1 := y_h1_rep y; rw [hq01, sub_self, mul_zero, zero_mul] at hh1
      rcases mul_eq_zero.mp hh1 with htq | hu1
      · have _ht0 : y.t.rep 0 = 0 := (mul_eq_zero.mp htq).resolve_right hq1
        have hh3 := y_h3_rep y; rw [hv1, hq01, mul_zero, zero_mul] at hh3
        have hu1' := (mul_eq_zero.mp ((mul_eq_zero.mp hh3.symm).resolve_right hq1)).resolve_left hv0
        exact Or.inl (Or.inl ⟨eq_p1One_of_rep_eq_tb hq01, eq_p1Inf_of_rep_one_tb hu1',
          eq_p1Inf_of_rep_one_tb hv1⟩)
      · exact Or.inl (Or.inl ⟨eq_p1One_of_rep_eq_tb hq01, eq_p1Inf_of_rep_one_tb hu1,
          eq_p1Inf_of_rep_one_tb hv1⟩)
  · rcases hy with (h | h) | h
    · exact (p1Inf_rep_tb h.2.2).1
    · exact (p1Inf_rep_tb h.2.2).1
    · obtain ⟨ht1, ht0⟩ := p1Inf_rep_tb h.1
      obtain ⟨hq1, hq0⟩ := p1Inf_rep_tb h.2
      have hh2 := y_h2_rep y; rw [ht1, zero_mul, zero_mul] at hh2
      exact (mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0)

private theorem c1_q1_v1_ne_zero_of_not_Q1_AInf_BInfInf {y : BlowupMTilde}
    (hy1 : y ∈ extChartOpen .c1) (hQ1 : y ∉ mtQ1) (hAInf : y ∉ mtAInf)
    (hBInfInf : y ∉ mtBInfInf) : y.v.rep 1 ≠ 0 := fun h ↦ by
  rcases (c1_v1_eq_zero_iff hy1).mp h with (h' | h') | h'
  · exact hQ1 h'
  · exact hAInf h'
  · exact hBInfInf h'

private def cQ0Glue (y : BlowupMTilde) : ℂ :=
  (y.t.rep 0 * y.q.rep 1) / (y.t.rep 1 * (y.q.rep 0 - y.q.rep 1))

private def cQInfGlue (y : BlowupMTilde) : ℂ :=
  (y.t.rep 0 * y.q.rep 0) / (y.t.rep 1 * (y.q.rep 0 - y.q.rep 1))

private theorem c0_overlap_t_q_sub_ne_zero {y : BlowupMTilde} (hc0 : y ∈ extChartOpen .c0)
    (hA0 : y ∉ mtA0) (hBInf0 : y ∉ mtBInf0) (hBInfInf : y ∉ mtBInfInf) :
    y.t.rep 0 ≠ 0 ∧ y.t.rep 1 ≠ 0 ∧ y.q.rep 0 - y.q.rep 1 ≠ 0 := by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or] at hc0
  have hqsub : y.q.rep 0 - y.q.rep 1 ≠ 0 := fun h ↦ by
    have hq01 := sub_eq_zero.mp h
    have hq1 : y.q.rep 1 ≠ 0 := fun h1 ↦
      y.q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact hq01.trans h1; exact h1])
    have hh1 := y_h1_rep y; rw [hq01, sub_self, mul_zero, zero_mul] at hh1
    rcases mul_eq_zero.mp hh1 with htq | hu1
    · exact hc0.1.1 ⟨eq_p1Zero_of_rep_zero_tb ((mul_eq_zero.mp htq).resolve_right hq1),
        eq_p1One_of_rep_eq_tb hq01⟩
    · have hh2 := y_h2_rep y; rw [hq01, sub_self, mul_zero, zero_mul] at hh2
      have hv1 := (mul_eq_zero.mp hh2).resolve_left (mul_ne_zero (fun ht0 ↦
        hc0.1.1 ⟨eq_p1Zero_of_rep_zero_tb ht0, eq_p1One_of_rep_eq_tb hq01⟩) hq1)
      exact hc0.1.2 ⟨eq_p1One_of_rep_eq_tb hq01, eq_p1Inf_of_rep_one_tb hu1,
        eq_p1Inf_of_rep_one_tb hv1⟩
  have ht1 : y.t.rep 1 ≠ 0 := fun h ↦ by
    have ht0 := p1_rep_fst_ne_zero_tb h
    have hh1 := y_h1_rep y; rw [h, zero_mul, zero_mul] at hh1
    rcases mul_eq_zero.mp hh1 with htq | hu1
    · exact hBInfInf ⟨eq_p1Inf_of_rep_one_tb h,
        eq_p1Inf_of_rep_one_tb ((mul_eq_zero.mp htq).resolve_left ht0)⟩
    · have hh2 := y_h2_rep y; rw [h, zero_mul, zero_mul] at hh2
      rcases mul_eq_zero.mp hh2 with htq | hv1
      · exact hBInf0 ⟨eq_p1Inf_of_rep_one_tb h,
          eq_p1Zero_of_rep_zero_tb ((mul_eq_zero.mp htq).resolve_left ht0)⟩
      · exact hc0.2 ⟨eq_p1Inf_of_rep_one_tb h, eq_p1Inf_of_rep_one_tb hu1,
          eq_p1Inf_of_rep_one_tb hv1⟩
  have ht0 : y.t.rep 0 ≠ 0 := fun h ↦ by
    have hh1 := y_h1_rep y; rw [h, zero_mul, zero_mul] at hh1
    have hu0 := (mul_eq_zero.mp hh1.symm).resolve_left (mul_ne_zero ht1 hqsub)
    have hh2 := y_h2_rep y; rw [h, zero_mul, zero_mul] at hh2
    have hv0 := (mul_eq_zero.mp hh2.symm).resolve_left (mul_ne_zero ht1 hqsub)
    exact hA0 ⟨eq_p1Zero_of_rep_zero_tb h, eq_p1Zero_of_rep_zero_tb hu0,
      eq_p1Zero_of_rep_zero_tb hv0⟩
  exact ⟨ht0, ht1, hqsub⟩

private theorem cQ0Glue_ne_zero {y : BlowupMTilde} (hc0 : y ∈ extChartOpen .c0)
    (hA0 : y ∉ mtA0) (hQI : y ∉ mtQInf) (hBInf0 : y ∉ mtBInf0) (hBInfInf : y ∉ mtBInfInf) :
    cQ0Glue y ≠ 0 := by
  obtain ⟨ht0, ht1, hqsub⟩ := c0_overlap_t_q_sub_ne_zero hc0 hA0 hBInf0 hBInfInf
  have hq1 : y.q.rep 1 ≠ 0 := fun h ↦ hQI ((c0_q1_eq_zero_iff hBInfInf).mp h)
  exact div_ne_zero (mul_ne_zero ht0 hq1) (mul_ne_zero ht1 hqsub)

private theorem cQInfGlue_ne_zero {y : BlowupMTilde} (hc0 : y ∈ extChartOpen .c0)
    (hA0 : y ∉ mtA0) (hQ0 : y ∉ mtQ0) (hBInf0 : y ∉ mtBInf0) (hBInfInf : y ∉ mtBInfInf) :
    cQInfGlue y ≠ 0 := by
  obtain ⟨ht0, ht1, hqsub⟩ := c0_overlap_t_q_sub_ne_zero hc0 hA0 hBInf0 hBInfInf
  have hq0 : y.q.rep 0 ≠ 0 := fun h ↦ hQ0 ((c0_q0_eq_zero_iff hBInf0).mp h)
  exact div_ne_zero (mul_ne_zero ht0 hq0) (mul_ne_zero ht1 hqsub)

private def xTildeGlueQ0 {κ : SpectralData} (a : XTildeChartQ0Fin κ) (b : XTildeChartQ0Inf κ) :
    Prop :=
  a.y = b.y ∧ a.z = b.z ∧
    b.eQ0Plus = scaleP1First (cQ0Glue a.y) a.eQ0Plus ∧
    b.eQ0Minus = scaleP1First (cQ0Glue a.y) a.eQ0Minus

private def xTildeGlueQInf {κ : SpectralData} (a : XTildeChartQInfFin κ)
    (b : XTildeChartQInfInf κ) : Prop :=
  a.y = b.y ∧ a.z = b.z ∧
    b.eQInfPlus = scaleP1First (cQInfGlue a.y) a.eQInfPlus ∧
    b.eQInfMinus = scaleP1First (cQInfGlue a.y) a.eQInfMinus

private theorem xTildeGlueQ0_c_ne_zero {κ : SpectralData} {a : XTildeChartQ0Fin κ}
    {b : XTildeChartQ0Inf κ} (hy : a.y = b.y) : cQ0Glue a.y ≠ 0 :=
  cQ0Glue_ne_zero a.hy.1 (fun h ↦ b.hy.2 (hy ▸ Or.inl (Or.inl h)))
    (fun h ↦ a.hy.2 (Or.inl (Or.inl h))) (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
    (fun h ↦ a.hy.2 (Or.inr h))

private theorem xTildeGlueQInf_c_ne_zero {κ : SpectralData} {a : XTildeChartQInfFin κ}
    {b : XTildeChartQInfInf κ} (hy : a.y = b.y) : cQInfGlue a.y ≠ 0 :=
  cQInfGlue_ne_zero a.hy.1 (fun h ↦ b.hy.2 (hy ▸ Or.inl (Or.inl h)))
    (fun h ↦ a.hy.2 (Or.inl (Or.inl h))) (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
    (fun h ↦ a.hy.2 (Or.inr h))

private def xTildeGlueRel {κ : SpectralData} : XTildePre κ → XTildePre κ → Prop
  | .q0Fin a, .q0Inf b => xTildeGlueQ0 a b
  | .q0Inf b, .q0Fin a => xTildeGlueQ0 a b
  | .qInfFin a, .qInfInf b => xTildeGlueQInf a b
  | .qInfInf b, .qInfFin a => xTildeGlueQInf a b
  | _, _ => False

private theorem xTildeGlueRel_symm {κ : SpectralData} {s₁ s₂ : XTildePre κ} :
    xTildeGlueRel s₁ s₂ → xTildeGlueRel s₂ s₁ := by
  cases s₁ <;> cases s₂ <;> exact id

private theorem xTildeGlueRel_proj {κ : SpectralData} {s₁ s₂ : XTildePre κ}
    (h : xTildeGlueRel s₁ s₂) : xTildePreProj s₁ = xTildePreProj s₂ := by
  cases s₁ <;> cases s₂ <;> try contradiction
  all_goals
    obtain ⟨hy, hz, _⟩ := h
    simp [hy, hz]

private theorem xTildeGlueRel_trans {κ : SpectralData} {s₁ s₂ s₃ : XTildePre κ}
    (h₁ : xTildeGlueRel s₁ s₂) (h₂ : xTildeGlueRel s₂ s₃) : s₁ = s₃ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> try contradiction
  · obtain ⟨hy1, hz1, hp1, hm1⟩ := h₁; obtain ⟨hy2, hz2, hp2, hm2⟩ := h₂
    have hc := xTildeGlueQ0_c_ne_zero hy1
    have hy' : _ := hy1.trans hy2.symm
    have hp := scaleP1First_inj_tb hc (hp1.symm.trans (hy' ▸ hp2))
    have hm := scaleP1First_inj_tb hc (hm1.symm.trans (hy' ▸ hm2))
    exact congrArg XTildePre.q0Fin (XTildeChartQ0Fin.ext hy' (hz1.trans hz2.symm) hp hm)
  · obtain ⟨hy1, hz1, hp1, hm1⟩ := h₁; obtain ⟨hy2, hz2, hp2, hm2⟩ := h₂
    have hy' : _ := hy1.symm.trans hy2
    exact congrArg XTildePre.q0Inf (XTildeChartQ0Inf.ext hy' (hz1.symm.trans hz2)
      (hp1.trans (hy1 ▸ hp2.symm)) (hm1.trans (hy1 ▸ hm2.symm)))
  · obtain ⟨hy1, hz1, hp1, hm1⟩ := h₁; obtain ⟨hy2, hz2, hp2, hm2⟩ := h₂
    have hc := xTildeGlueQInf_c_ne_zero hy1
    have hy' : _ := hy1.trans hy2.symm
    have hp := scaleP1First_inj_tb hc (hp1.symm.trans (hy' ▸ hp2))
    have hm := scaleP1First_inj_tb hc (hm1.symm.trans (hy' ▸ hm2))
    exact congrArg XTildePre.qInfFin (XTildeChartQInfFin.ext hy' (hz1.trans hz2.symm) hp hm)
  · obtain ⟨hy1, hz1, hp1, hm1⟩ := h₁; obtain ⟨hy2, hz2, hp2, hm2⟩ := h₂
    have hy' : _ := hy1.symm.trans hy2
    exact congrArg XTildePre.qInfInf (XTildeChartQInfInf.ext hy' (hz1.symm.trans hz2)
      (hp1.trans (hy1 ▸ hp2.symm)) (hm1.trans (hy1 ▸ hm2.symm)))

/-- Gluing equivalence relation on `XTildePre κ` identifying points in `(Q0Fin, Q0Inf)` via
`cQ0Glue`, points in `(QInfFin, QInfInf)` via `cQInfGlue`, and all chart pairs whose projections to
`CompactThreefoldX` agree away from `mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf`. -/
def xTildeSetoid (κ : SpectralData) : Setoid (XTildePre κ) where
  r s₁ s₂ := s₁ = s₂ ∨
    (xTildePreProj s₁ = xTildePreProj s₂ ∧
      compactThreefoldProj (xTildePreProj s₁) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf) ∨
    xTildeGlueRel s₁ s₂
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun {s₁ s₂} h ↦ by
        rcases h with rfl | ⟨hp, hnot⟩ | hg
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hp.symm, hp ▸ hnot⟩)
        · exact Or.inr (Or.inr (xTildeGlueRel_symm hg))
      trans := fun {s₁ s₂ s₃} h₁ h₂ ↦ by
        rcases h₁ with rfl | ⟨hp₁, hnot₁⟩ | hg₁
        · exact h₂
        · rcases h₂ with rfl | ⟨hp₂, _⟩ | hg₂
          · exact Or.inr (Or.inl ⟨hp₁, hnot₁⟩)
          · exact Or.inr (Or.inl ⟨hp₁.trans hp₂, hnot₁⟩)
          · exact Or.inr (Or.inl ⟨hp₁.trans (xTildeGlueRel_proj hg₂), hnot₁⟩)
        · rcases h₂ with rfl | ⟨hp₂, hnot₂⟩ | hg₂
          · exact Or.inr (Or.inr hg₁)
          · exact Or.inr (Or.inl ⟨(xTildeGlueRel_proj hg₁).trans hp₂,
              xTildeGlueRel_proj hg₁ ▸ hnot₂⟩)
          · exact Or.inl (xTildeGlueRel_trans hg₁ hg₂) }

/-- Genuine unpunctured 7-chart blow-up `X̃` of `CompactThreefoldX = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` along the
special sections in `𝒬⁰`, `𝒬^∞`, twice along each of the two special sections in `𝒬¹ \ 𝒜_∞`
(including `ℬ₀¹ ∩ 𝒬¹`), and once along `P¹ = 0, -1` in `𝒜_∞`. -/
abbrev BlowupThreefoldXTilde (κ : SpectralData) : Type := Quotient (xTildeSetoid κ)

/-- Blow-down morphism `X̃ → X = CompactThreefoldX`. -/
def xTildeProj {κ : SpectralData} : BlowupThreefoldXTilde κ → CompactThreefoldX :=
  Quotient.lift xTildePreProj (fun _ _ h ↦ by
    rcases h with rfl | ⟨hp, _⟩ | hg
    · rfl
    · exact hp
    · exact xTildeGlueRel_proj hg)

@[simp] theorem xTildeProj_mk {κ : SpectralData} (s : XTildePre κ) :
    xTildeProj (Quotient.mk (xTildeSetoid κ) s) = xTildePreProj s := by rfl

/-- Fibration `X̃ → ℙ¹_ℂ` projecting onto the irregular-curve parameter `t ∈ ℙ¹_ℂ`. -/
def xTildeFibration {κ : SpectralData} (x : BlowupThreefoldXTilde κ) : P1Point :=
  (compactThreefoldProj (xTildeProj x)).t

theorem xTildeFibration_def {κ : SpectralData} (x : BlowupThreefoldXTilde κ) :
    xTildeFibration x = (compactThreefoldProj (xTildeProj x)).t := by rfl

private theorem mtQ0_disjoint_QInf_BInfInf {y : BlowupMTilde} (h : y ∈ mtQ0) :
    y ∉ mtQInf ∧ y ∉ mtBInfInf :=
  ⟨fun h' ↦ p1Zero_ne_p1Inf (h.1.symm.trans h'.1),
   fun h' ↦ p1Zero_ne_p1Inf (h.1.symm.trans h'.2)⟩

private theorem mtQInf_disjoint_Q0_BInf0 {y : BlowupMTilde} (h : y ∈ mtQInf) :
    y ∉ mtQ0 ∧ y ∉ mtBInf0 :=
  ⟨fun h' ↦ p1Zero_ne_p1Inf (h'.1.symm.trans h.1),
   fun h' ↦ p1Zero_ne_p1Inf (h'.2.symm.trans h.1)⟩

private theorem mtQ1_not_BInfInf {y : BlowupMTilde} (h : y ∈ mtQ1) : y ∉ mtBInfInf :=
  fun h' ↦ p1One_ne_p1Inf (h.1.symm.trans h'.2)

private def liftChartQ0Fin (κ : SpectralData) (y : BlowupMTilde)
    (hy : y ∈ extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf)) (z : P1Point) :
    XTildeChartQ0Fin κ := by
  classical
  exact if hQ0 : y ∈ mtQ0 then
    let hq0 : y.q.rep 0 = 0 := (p1Zero_rep_tb hQ0.1).1
    ⟨y, hy, z, p1Zero, p1Zero,
      by simp [hq0, (p1Zero_rep_tb rfl).1], by simp [hq0, (p1Zero_rep_tb rfl).1]⟩
  else
    let hq0 : y.q.rep 0 ≠ 0 := fun h ↦ hQ0 ((c0_q0_eq_zero_iff
      (fun h0 ↦ hy.2 (Or.inl (Or.inr h0)))).mp h)
    let hq1 : y.q.rep 1 ≠ 0 := fun h ↦ hy.2 (Or.inl (Or.inl
      ((c0_q1_eq_zero_iff (fun h0 ↦ hy.2 (Or.inr h0))).mp h)))
    let hne : ∀ s : ℂ, y.q.rep 0 * z.rep 1 ≠ 0 ∨ y.q.rep 1 * (z.rep 0 - s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hq1 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hq0 hz1)
    let ep := mkP1Cross (y.q.rep 0 * z.rep 1) (y.q.rep 1 * (z.rep 0 - 0 * z.rep 1)) (hne 0)
    let em := mkP1Cross (y.q.rep 0 * z.rep 1) (y.q.rep 1 * (z.rep 0 - κ.κ₀ * z.rep 1)) (hne κ.κ₀)
    ⟨y, hy, z, ep.1, em.1, by simpa using ep.2, em.2⟩

private def liftChartQ0Inf (κ : SpectralData) (y : BlowupMTilde)
    (hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQInf ∪ mtBInfInf)) (z : P1Point) :
    XTildeChartQ0Inf κ := by
  classical
  exact if hQ0 : y ∈ mtQ0 then
    let hv0 : y.v.rep 0 = 0 := (p1Zero_rep_tb hQ0.2).1
    ⟨y, hy, z, p1Zero, p1Zero,
      by simp [hv0, (p1Zero_rep_tb rfl).1], by simp [hv0, (p1Zero_rep_tb rfl).1]⟩
  else
    let hv0 : y.v.rep 0 ≠ 0 := fun h ↦ hQ0 ((c0_v0_eq_zero_iff
      (fun h0 ↦ hy.2 (Or.inl (Or.inl h0)))).mp h)
    let hv1 : y.v.rep 1 ≠ 0 := c0_v1_ne_zero hy.1 (fun h0 ↦ hy.2 (Or.inr h0))
    let hne : ∀ s : ℂ, y.v.rep 0 * z.rep 1 ≠ 0 ∨ y.v.rep 1 * (z.rep 0 - s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hv1 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hv0 hz1)
    let ep := mkP1Cross (y.v.rep 0 * z.rep 1) (y.v.rep 1 * (z.rep 0 - 0 * z.rep 1)) (hne 0)
    let em := mkP1Cross (y.v.rep 0 * z.rep 1) (y.v.rep 1 * (z.rep 0 - κ.κ₀ * z.rep 1)) (hne κ.κ₀)
    ⟨y, hy, z, ep.1, em.1, by simpa using ep.2, em.2⟩

private def liftChartQInfFin (κ : SpectralData) (y : BlowupMTilde)
    (hy : y ∈ extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf)) (z : P1Point) :
    XTildeChartQInfFin κ := by
  classical
  exact if hQI : y ∈ mtQInf then
    let hq1 : y.q.rep 1 = 0 := (p1Inf_rep_tb hQI.1).1
    ⟨y, hy, z, p1Zero, p1Zero,
      by simp [hq1, (p1Zero_rep_tb rfl).1], by simp [hq1, (p1Zero_rep_tb rfl).1]⟩
  else
    let hq0 : y.q.rep 0 ≠ 0 := fun h ↦ hy.2 (Or.inl (Or.inl
      ((c0_q0_eq_zero_iff (fun h0 ↦ hy.2 (Or.inl (Or.inr h0)))).mp h)))
    let hq1 : y.q.rep 1 ≠ 0 := fun h ↦ hQI ((c0_q1_eq_zero_iff
      (fun h0 ↦ hy.2 (Or.inr h0))).mp h)
    let hne : ∀ s : ℂ, y.q.rep 1 * z.rep 1 ≠ 0 ∨ y.q.rep 0 * (z.rep 0 + s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hq0 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hq1 hz1)
    let ep := mkP1Cross (y.q.rep 1 * z.rep 1)
      (y.q.rep 0 * (z.rep 0 + inftyBranchPlus κ * z.rep 1)) (hne (inftyBranchPlus κ))
    let em := mkP1Cross (y.q.rep 1 * z.rep 1)
      (y.q.rep 0 * (z.rep 0 + inftyBranchMinus κ * z.rep 1)) (hne (inftyBranchMinus κ))
    ⟨y, hy, z, ep.1, em.1, ep.2, em.2⟩

private def liftChartQInfInf (κ : SpectralData) (y : BlowupMTilde)
    (hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQ0 ∪ mtBInf0)) (z : P1Point) :
    XTildeChartQInfInf κ := by
  classical
  exact if hQI : y ∈ mtQInf then
    let hu0 : y.u.rep 0 = 0 := (p1Zero_rep_tb hQI.2).1
    ⟨y, hy, z, p1Zero, p1Zero,
      by simp [hu0, (p1Zero_rep_tb rfl).1], by simp [hu0, (p1Zero_rep_tb rfl).1]⟩
  else
    let hu0 : y.u.rep 0 ≠ 0 := fun h ↦ hQI ((c0_u0_eq_zero_iff
      (fun h0 ↦ hy.2 (Or.inl (Or.inl h0)))).mp h)
    let hu1 : y.u.rep 1 ≠ 0 := c0_u1_ne_zero hy.1 (fun h0 ↦ hy.2 (Or.inr h0))
    let hne : ∀ s : ℂ, y.u.rep 0 * z.rep 1 ≠ 0 ∨ y.u.rep 1 * (z.rep 0 + s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hu1 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hu0 hz1)
    let ep := mkP1Cross (y.u.rep 0 * z.rep 1)
      (y.u.rep 1 * (z.rep 0 + inftyBranchPlus κ * z.rep 1)) (hne (inftyBranchPlus κ))
    let em := mkP1Cross (y.u.rep 0 * z.rep 1)
      (y.u.rep 1 * (z.rep 0 + inftyBranchMinus κ * z.rep 1)) (hne (inftyBranchMinus κ))
    ⟨y, hy, z, ep.1, em.1, ep.2, em.2⟩

private def liftChartQ1 (κ : SpectralData) (y : BlowupMTilde)
    (hy : y ∈ extChartOpen .c1 \ (mtAInf ∪ mtBInfInf)) (z : P1Point) : XTildeChartQ1 κ := by
  classical
  exact if hQ1 : y ∈ mtQ1 then
    let hv1 : y.v.rep 1 = 0 := (p1Inf_rep_tb hQ1.2.2).1
    ⟨y, hy, z, p1Zero, p1Zero, p1Zero, p1Zero,
      by simp [hv1, (p1Zero_rep_tb rfl).1], by simp [hv1, (p1Zero_rep_tb rfl).1],
      by simp [hv1, (p1Zero_rep_tb rfl).1], by simp [hv1, (p1Zero_rep_tb rfl).1]⟩
  else
    let hv0 : y.v.rep 0 ≠ 0 := c1_v0_ne_zero hy.1
    let hv1 : y.v.rep 1 ≠ 0 := c1_q1_v1_ne_zero_of_not_Q1_AInf_BInfInf hy.1 hQ1
      (fun h ↦ hy.2 (Or.inl h)) (fun h ↦ hy.2 (Or.inr h))
    let hneZ : ∀ s : ℂ, y.v.rep 1 * z.rep 1 ≠ 0 ∨ y.v.rep 0 * (z.rep 0 + s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hv0 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hv1 hz1)
    let e10p := mkP1Cross (y.v.rep 1 * z.rep 1) (y.v.rep 0 * (z.rep 0 + 0 * z.rep 1)) (hneZ 0)
    let e10m := mkP1Cross (y.v.rep 1 * z.rep 1) (y.v.rep 0 * (z.rep 0 + 1 * z.rep 1)) (hneZ 1)
    let hneE : ∀ (e : P1Point) (s : ℂ),
        y.v.rep 1 * e.rep 0 ≠ 0 ∨ y.v.rep 0 * (e.rep 1 - s * e.rep 0) ≠ 0 := fun e s ↦ by
      by_cases he0 : e.rep 0 = 0
      · exact Or.inr (mul_ne_zero hv0 (by simpa [he0] using p1_rep_snd_ne_zero_tb he0))
      · exact Or.inl (mul_ne_zero hv1 he0)
    let e11p := mkP1Cross (y.v.rep 1 * e10p.1.rep 0)
      (y.v.rep 0 * (e10p.1.rep 1 - 0 * e10p.1.rep 0)) (hneE e10p.1 0)
    let e11m := mkP1Cross (y.v.rep 1 * e10m.1.rep 0)
      (y.v.rep 0 * (e10m.1.rep 1 - κ.κ₁ * e10m.1.rep 0)) (hneE e10m.1 κ.κ₁)
    ⟨y, hy, z, e10p.1, e11p.1, e10m.1, e11m.1, by simpa using e10p.2, by simpa using e11p.2,
      by simpa using e10m.2, e11m.2⟩

private def liftChartAInf (y : BlowupMTilde) (hy : y ∈ extChartOpen .c1)
    (hyDom : (y ∉ mtQ1 ∧ y ∉ mtBInfInf) ∨ y ∈ mtAInf) (z : P1Point) : XTildeChartAInf :=
  if hv1 : y.v.rep 1 = 0 then
    ⟨y, hy, hyDom, z, p1Zero, p1Zero,
      by simp [hv1, (p1Zero_rep_tb rfl).1], by simp [hv1, (p1Zero_rep_tb rfl).1]⟩
  else
    let hv0 : y.v.rep 0 ≠ 0 := c1_v0_ne_zero hy
    let hneZ : ∀ s : ℂ, y.v.rep 1 * z.rep 1 ≠ 0 ∨ y.v.rep 0 * (z.rep 0 + s * z.rep 1) ≠ 0 :=
      fun s ↦ by
        by_cases hz1 : z.rep 1 = 0
        · exact Or.inr (mul_ne_zero hv0 (by simpa [hz1] using p1_rep_fst_ne_zero_tb hz1))
        · exact Or.inl (mul_ne_zero hv1 hz1)
    let ep := mkP1Cross (y.v.rep 1 * z.rep 1) (y.v.rep 0 * (z.rep 0 + 0 * z.rep 1)) (hneZ 0)
    let em := mkP1Cross (y.v.rep 1 * z.rep 1) (y.v.rep 0 * (z.rep 0 + 1 * z.rep 1)) (hneZ 1)
    ⟨y, hy, hyDom, z, ep.1, em.1, by simpa using ep.2, by simpa using em.2⟩

private theorem compactThreefold_mem_chart_of {x : CompactThreefoldX} {i : ExtChart}
    (hy : compactThreefoldProj x ∈ extChartOpen i) :
    ∃ z : P1Point, x = Quotient.mk compactThreefoldSetoid ⟨i, ⟨compactThreefoldProj x, hy⟩, z⟩ := by
  induction x using Quotient.ind with | _ a =>
  rcases a with ⟨j, ⟨y, hyj⟩, z⟩
  refine ⟨scaleP1First (extCocycle i j y) z, Quotient.sound ⟨rfl, rfl⟩⟩

/-- Surjectivity of `xTildeProj : BlowupThreefoldXTilde κ → CompactThreefoldX`. -/
theorem xTildeProj_surjective (κ : SpectralData) :
    Function.Surjective (xTildeProj (κ := κ)) := by
  intro x
  set y := compactThreefoldProj x
  by_cases hQ0 : y ∈ mtQ0
  · have hy0 := mtQ0_subset_extChartOpen_c0 hQ0
    obtain ⟨z, hz⟩ := compactThreefold_mem_chart_of hy0
    have hnot := mtQ0_disjoint_QInf_BInfInf hQ0
    by_cases hBInf0 : y ∈ mtBInf0
    · have hA0 : y ∉ mtA0 := fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hBInf0.1)
      have hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQInf ∪ mtBInfInf) :=
        ⟨hy0, fun h ↦ h.elim (fun h' ↦ h'.elim hA0 hnot.1) hnot.2⟩
      exact ⟨Quotient.mk (xTildeSetoid κ) (.q0Inf (liftChartQ0Inf κ y hy z)),
        (xTildeProj_mk _).trans (by
          dsimp [xTildePreProj, liftChartQ0Inf]; split_ifs; exact hz.symm)⟩
    · have hy : y ∈ extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf) :=
        ⟨hy0, fun h ↦ h.elim (fun h' ↦ h'.elim hnot.1 hBInf0) hnot.2⟩
      exact ⟨Quotient.mk (xTildeSetoid κ) (.q0Fin (liftChartQ0Fin κ y hy z)),
        (xTildeProj_mk _).trans (by
          dsimp [xTildePreProj, liftChartQ0Fin]; split_ifs; exact hz.symm)⟩
  · by_cases hQI : y ∈ mtQInf
    · have hy0 := mtQInf_subset_extChartOpen_c0 hQI
      obtain ⟨z, hz⟩ := compactThreefold_mem_chart_of hy0
      have hnot := mtQInf_disjoint_Q0_BInf0 hQI
      by_cases hBInfInf : y ∈ mtBInfInf
      · have hA0 : y ∉ mtA0 := fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hBInfInf.1)
        have hy : y ∈ extChartOpen .c0 \ (mtA0 ∪ mtQ0 ∪ mtBInf0) :=
          ⟨hy0, fun h ↦ h.elim (fun h' ↦ h'.elim hA0 hnot.1) hnot.2⟩
        exact ⟨Quotient.mk (xTildeSetoid κ) (.qInfInf (liftChartQInfInf κ y hy z)),
          (xTildeProj_mk _).trans (by
            dsimp [xTildePreProj, liftChartQInfInf]; split_ifs; exact hz.symm)⟩
      · have hy : y ∈ extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf) :=
          ⟨hy0, fun h ↦ h.elim (fun h' ↦ h'.elim hnot.1 hnot.2) hBInfInf⟩
        exact ⟨Quotient.mk (xTildeSetoid κ) (.qInfFin (liftChartQInfFin κ y hy z)),
          (xTildeProj_mk _).trans (by
            dsimp [xTildePreProj, liftChartQInfFin]; split_ifs; exact hz.symm)⟩
    · by_cases hAInf : y ∈ mtAInf
      · have hy1 := mtAInf_subset_extChartOpen_c1 hAInf
        obtain ⟨z, hz⟩ := compactThreefold_mem_chart_of hy1
        exact ⟨Quotient.mk (xTildeSetoid κ) (.aInf (liftChartAInf y hy1 (Or.inr hAInf) z)),
          (xTildeProj_mk _).trans (by
            dsimp [xTildePreProj, liftChartAInf]; split_ifs <;> exact hz.symm)⟩
      · by_cases hQ1 : y ∈ mtQ1
        · have hy1 := mtQ1_subset_extChartOpen_c1 hQ1
          obtain ⟨z, hz⟩ := compactThreefold_mem_chart_of hy1
          have hy : y ∈ extChartOpen .c1 \ (mtAInf ∪ mtBInfInf) :=
            ⟨hy1, fun h ↦ h.elim hAInf (mtQ1_not_BInfInf hQ1)⟩
          exact ⟨Quotient.mk (xTildeSetoid κ) (.q1 (liftChartQ1 κ y hy z)),
            (xTildeProj_mk _).trans (by
              dsimp [xTildePreProj, liftChartQ1]; split_ifs; exact hz.symm)⟩
        · exact ⟨Quotient.mk (xTildeSetoid κ) (.plain ⟨x, by
            simp only [Set.mem_union, not_or]; exact ⟨⟨⟨hQ0, hQ1⟩, hQI⟩, hAInf⟩⟩), rfl⟩

/-- Injectivity of `xTildeProj` away from the blown-up surfaces `𝒬⁰ ∪ 𝒬¹ ∪ 𝒬^∞ ∪ 𝒜_∞`. -/
theorem xTildeProj_inj_of_notMem_centers {κ : SpectralData} {x₁ x₂ : BlowupThreefoldXTilde κ}
    (hproj : xTildeProj x₁ = xTildeProj x₂)
    (hbase : compactThreefoldProj (xTildeProj x₁) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf) :
    x₁ = x₂ := by
  induction x₁ using Quotient.ind with | _ s₁ =>
  induction x₂ using Quotient.ind with | _ s₂ =>
  exact Quotient.sound (Or.inr (Or.inl ⟨by simpa [xTildeProj_mk] using hproj,
    by simpa [xTildeProj_mk] using hbase⟩))

/-! ### 3. Chart Uniqueness & Gluing Conversion Helpers -/

/-- Uniqueness of `q0Fin` chart representatives over `mtQ0`. -/
theorem xTilde_q0Fin_unique {κ : SpectralData} {a₁ a₂ : XTildeChartQ0Fin κ} (hy : a₁.y ∈ mtQ0)
    (h : Quotient.mk (xTildeSetoid κ) (.q0Fin a₁) = Quotient.mk (xTildeSetoid κ) (.q0Fin a₂)) :
    a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.q0Fin.inj heq
  · rw [xTildePreProj_q0Fin, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inl (Or.inl (Or.inl hy))) hnot
  · contradiction

/-- Uniqueness of `q0Inf` chart representatives over `mtQ0`. -/
theorem xTilde_q0Inf_unique {κ : SpectralData} {a₁ a₂ : XTildeChartQ0Inf κ} (hy : a₁.y ∈ mtQ0)
    (h : Quotient.mk (xTildeSetoid κ) (.q0Inf a₁) = Quotient.mk (xTildeSetoid κ) (.q0Inf a₂)) :
    a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.q0Inf.inj heq
  · rw [xTildePreProj_q0Inf, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inl (Or.inl (Or.inl hy))) hnot
  · contradiction

/-- Uniqueness of `qInfFin` chart representatives over `mtQInf`. -/
theorem xTilde_qInfFin_unique {κ : SpectralData} {a₁ a₂ : XTildeChartQInfFin κ}
    (hy : a₁.y ∈ mtQInf)
    (h : Quotient.mk (xTildeSetoid κ) (.qInfFin a₁) =
      Quotient.mk (xTildeSetoid κ) (.qInfFin a₂)) : a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.qInfFin.inj heq
  · rw [xTildePreProj_qInfFin, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inl (Or.inr hy)) hnot
  · contradiction

/-- Uniqueness of `qInfInf` chart representatives over `mtQInf`. -/
theorem xTilde_qInfInf_unique {κ : SpectralData} {a₁ a₂ : XTildeChartQInfInf κ}
    (hy : a₁.y ∈ mtQInf)
    (h : Quotient.mk (xTildeSetoid κ) (.qInfInf a₁) =
      Quotient.mk (xTildeSetoid κ) (.qInfInf a₂)) : a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.qInfInf.inj heq
  · rw [xTildePreProj_qInfInf, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inl (Or.inr hy)) hnot
  · contradiction

/-- Uniqueness of `q1` chart representatives over `mtQ1`. -/
theorem xTilde_q1_unique {κ : SpectralData} {a₁ a₂ : XTildeChartQ1 κ} (hy : a₁.y ∈ mtQ1)
    (h : Quotient.mk (xTildeSetoid κ) (.q1 a₁) = Quotient.mk (xTildeSetoid κ) (.q1 a₂)) :
    a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.q1.inj heq
  · rw [xTildePreProj_q1, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inl (Or.inl (Or.inr hy))) hnot
  · contradiction

/-- Uniqueness of `aInf` chart representatives over `mtAInf`. -/
theorem xTilde_aInf_unique {κ : SpectralData} {a₁ a₂ : XTildeChartAInf} (hy : a₁.y ∈ mtAInf)
    (h : Quotient.mk (xTildeSetoid κ) (.aInf a₁) = Quotient.mk (xTildeSetoid κ) (.aInf a₂)) :
    a₁ = a₂ := by
  rcases Quotient.exact h with heq | ⟨_, hnot⟩ | hg
  · exact XTildePre.aInf.inj heq
  · rw [xTildePreProj_aInf, compactThreefoldProj_mk] at hnot
    exact absurd (Or.inr hy) hnot
  · contradiction

/-- Converts an `XTildeChartQ0Inf` point over `mtQ0 \ (mtBInf0 ∪ mtBInfInf)` into an equivalent
`XTildeChartQ0Fin` representative inside `BlowupThreefoldXTilde κ`. -/
def q0InfToQ0Fin {κ : SpectralData} (b : XTildeChartQ0Inf κ) (hb : b.y ∈ mtQ0)
    (hb0 : b.y ∉ mtBInf0) :
    {a : XTildeChartQ0Fin κ //
      Quotient.mk (xTildeSetoid κ) (.q0Fin a) = Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∧
      a.y = b.y ∧ a.z = b.z} :=
  have hyFin : b.y ∈ extChartOpen .c0 \ (mtQInf ∪ mtBInf0 ∪ mtBInfInf) :=
    ⟨b.hy.1, fun h ↦ h.elim (fun h' ↦ h'.elim (fun hq ↦ b.hy.2 (Or.inl (Or.inr hq))) hb0)
      (fun hbi ↦ b.hy.2 (Or.inr hbi))⟩
  have hA0 : b.y ∉ mtA0 := fun h ↦ b.hy.2 (Or.inl (Or.inl h))
  have hc : cQ0Glue b.y ≠ 0 := cQ0Glue_ne_zero b.hy.1 hA0 (fun h ↦ b.hy.2 (Or.inl (Or.inr h)))
    hb0 (fun h ↦ b.hy.2 (Or.inr h))
  let ep := scaleP1First (cQ0Glue b.y)⁻¹ b.eQ0Plus
  let em := scaleP1First (cQ0Glue b.y)⁻¹ b.eQ0Minus
  have hq0 : b.y.q.rep 0 = 0 := (p1Zero_rep_tb hb.1).1
  have hv0 : b.y.v.rep 0 = 0 := (p1Zero_rep_tb hb.2).1
  have hv1 : b.y.v.rep 1 ≠ 0 := (p1Zero_rep_tb hb.2).2
  have hincP : b.y.q.rep 0 * b.z.rep 1 * ep.rep 1 = b.y.q.rep 1 * b.z.rep 0 * ep.rep 0 := by
    obtain ⟨k, _, hk0, _⟩ := scaleP1First_rep_tb (inv_ne_zero hc) b.eQ0Plus
    have h := b.inc_Q0Plus; rw [hv0, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
    rw [hq0, zero_mul, zero_mul, hk0,
      show b.y.q.rep 1 * b.z.rep 0 * (k * ((cQ0Glue b.y)⁻¹ * b.eQ0Plus.rep 0)) =
        b.y.q.rep 1 * k * (cQ0Glue b.y)⁻¹ * (b.z.rep 0 * b.eQ0Plus.rep 0) by ring,
      h.resolve_left hv1, mul_zero]
  have hincM : b.y.q.rep 0 * b.z.rep 1 * em.rep 1 =
      b.y.q.rep 1 * (b.z.rep 0 - κ.κ₀ * b.z.rep 1) * em.rep 0 := by
    obtain ⟨k, _, hk0, _⟩ := scaleP1First_rep_tb (inv_ne_zero hc) b.eQ0Minus
    have h := b.inc_Q0Minus; rw [hv0, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
    rw [hq0, zero_mul, zero_mul, hk0,
      show b.y.q.rep 1 * (b.z.rep 0 - κ.κ₀ * b.z.rep 1) *
          (k * ((cQ0Glue b.y)⁻¹ * b.eQ0Minus.rep 0)) =
        b.y.q.rep 1 * k * (cQ0Glue b.y)⁻¹ *
          ((b.z.rep 0 - κ.κ₀ * b.z.rep 1) * b.eQ0Minus.rep 0) by ring,
      h.resolve_left hv1, mul_zero]
  let a : XTildeChartQ0Fin κ := ⟨b.y, hyFin, b.z, ep, em, hincP, hincM⟩
  ⟨a, Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl,
    ((scaleP1First_mul hc (inv_ne_zero hc) b.eQ0Plus).trans
      (by rw [mul_inv_cancel₀ hc, scaleP1First_one])).symm,
    ((scaleP1First_mul hc (inv_ne_zero hc) b.eQ0Minus).trans
      (by rw [mul_inv_cancel₀ hc, scaleP1First_one])).symm⟩)), rfl, rfl⟩

/-- Converts an `XTildeChartQInfInf` point over `mtQInf \ mtBInfInf` into an equivalent
`XTildeChartQInfFin` representative inside `BlowupThreefoldXTilde κ`. -/
def qInfInfToQInfFin {κ : SpectralData} (b : XTildeChartQInfInf κ) (hb : b.y ∈ mtQInf)
    (hbi : b.y ∉ mtBInfInf) :
    {a : XTildeChartQInfFin κ //
      Quotient.mk (xTildeSetoid κ) (.qInfFin a) = Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∧
      a.y = b.y ∧ a.z = b.z} :=
  have hyFin : b.y ∈ extChartOpen .c0 \ (mtQ0 ∪ mtBInf0 ∪ mtBInfInf) :=
    ⟨b.hy.1, fun h ↦ h.elim (fun h' ↦ h'.elim (fun hq ↦ b.hy.2 (Or.inl (Or.inr hq)))
      (fun hb0 ↦ b.hy.2 (Or.inr hb0))) hbi⟩
  have hA0 : b.y ∉ mtA0 := fun h ↦ b.hy.2 (Or.inl (Or.inl h))
  have hc : cQInfGlue b.y ≠ 0 := cQInfGlue_ne_zero b.hy.1 hA0 (fun h ↦ b.hy.2 (Or.inl (Or.inr h)))
    (fun h ↦ b.hy.2 (Or.inr h)) hbi
  let ep := scaleP1First (cQInfGlue b.y)⁻¹ b.eQInfPlus
  let em := scaleP1First (cQInfGlue b.y)⁻¹ b.eQInfMinus
  have hq1 : b.y.q.rep 1 = 0 := (p1Inf_rep_tb hb.1).1
  have hu0 : b.y.u.rep 0 = 0 := (p1Zero_rep_tb hb.2).1
  have hu1 : b.y.u.rep 1 ≠ 0 := (p1Zero_rep_tb hb.2).2
  have hincP : b.y.q.rep 1 * b.z.rep 1 * ep.rep 1 =
      b.y.q.rep 0 * (b.z.rep 0 + inftyBranchPlus κ * b.z.rep 1) * ep.rep 0 := by
    obtain ⟨k, _, hk0, _⟩ := scaleP1First_rep_tb (inv_ne_zero hc) b.eQInfPlus
    have h := b.inc_QInfPlus; rw [hu0, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
    rw [hq1, zero_mul, zero_mul, hk0,
      show b.y.q.rep 0 * (b.z.rep 0 + inftyBranchPlus κ * b.z.rep 1) *
          (k * ((cQInfGlue b.y)⁻¹ * b.eQInfPlus.rep 0)) =
        b.y.q.rep 0 * k * (cQInfGlue b.y)⁻¹ *
          ((b.z.rep 0 + inftyBranchPlus κ * b.z.rep 1) * b.eQInfPlus.rep 0) by ring,
      h.resolve_left hu1, mul_zero]
  have hincM : b.y.q.rep 1 * b.z.rep 1 * em.rep 1 =
      b.y.q.rep 0 * (b.z.rep 0 + inftyBranchMinus κ * b.z.rep 1) * em.rep 0 := by
    obtain ⟨k, _, hk0, _⟩ := scaleP1First_rep_tb (inv_ne_zero hc) b.eQInfMinus
    have h := b.inc_QInfMinus; rw [hu0, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
    rw [hq1, zero_mul, zero_mul, hk0,
      show b.y.q.rep 0 * (b.z.rep 0 + inftyBranchMinus κ * b.z.rep 1) *
          (k * ((cQInfGlue b.y)⁻¹ * b.eQInfMinus.rep 0)) =
        b.y.q.rep 0 * k * (cQInfGlue b.y)⁻¹ *
          ((b.z.rep 0 + inftyBranchMinus κ * b.z.rep 1) * b.eQInfMinus.rep 0) by ring,
      h.resolve_left hu1, mul_zero]
  let a : XTildeChartQInfFin κ := ⟨b.y, hyFin, b.z, ep, em, hincP, hincM⟩
  ⟨a, Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl,
    ((scaleP1First_mul hc (inv_ne_zero hc) b.eQInfPlus).trans
      (by rw [mul_inv_cancel₀ hc, scaleP1First_one])).symm,
    ((scaleP1First_mul hc (inv_ne_zero hc) b.eQInfMinus).trans
      (by rw [mul_inv_cancel₀ hc, scaleP1First_one])).symm⟩)), rfl, rfl⟩

/-! ### 4. Strict Transforms, Deleted Divisor, and `CompactModuliSpace` -/

/-- Strict transform `𝒲̃` of the infinity section `𝒲 = infinitySectionX` inside `X̃`. -/
def strictWX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | xTildeProj x ∈ Set.range infinitySectionX}

theorem strictWX_def (κ : SpectralData) :
    strictWX κ = {x | xTildeProj x ∈ Set.range infinitySectionX} := by rfl

/-- Strict transform `𝒬̃⁰` of `𝒬⁰ = π⁻¹(Q⁰)` inside `BlowupThreefoldXTilde κ`. -/
def strictQ0X (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | (∃ a : XTildeChartQ0Fin κ, x = Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∧ a.y ∈ mtQ0 ∧
      ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex κ.κ₀) ∨
        (a.z = p1Zero ∧ a.eQ0Plus = p1Zero) ∨
        (a.z = p1OfComplex κ.κ₀ ∧ a.eQ0Minus = p1Zero))) ∨
    (∃ b : XTildeChartQ0Inf κ, x = Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∧ b.y ∈ mtQ0 ∧
      ((b.z ≠ p1Zero ∧ b.z ≠ p1OfComplex κ.κ₀) ∨
        (b.z = p1Zero ∧ b.eQ0Plus = p1Zero) ∨
        (b.z = p1OfComplex κ.κ₀ ∧ b.eQ0Minus = p1Zero)))}

/-- Strict transform `𝒬̃^∞` of `𝒬^∞ = π⁻¹(Q^∞)` inside `BlowupThreefoldXTilde κ`. -/
def strictQInfX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | (∃ a : XTildeChartQInfFin κ, x = Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∧
      a.y ∈ mtQInf ∧
      ((a.z ≠ p1OfComplex (-inftyBranchPlus κ) ∧ a.z ≠ p1OfComplex (-inftyBranchMinus κ)) ∨
        (a.z = p1OfComplex (-inftyBranchPlus κ) ∧ a.eQInfPlus = p1Zero) ∨
        (a.z = p1OfComplex (-inftyBranchMinus κ) ∧ a.eQInfMinus = p1Zero))) ∨
    (∃ b : XTildeChartQInfInf κ, x = Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∧
      b.y ∈ mtQInf ∧
      ((b.z ≠ p1OfComplex (-inftyBranchPlus κ) ∧ b.z ≠ p1OfComplex (-inftyBranchMinus κ)) ∨
        (b.z = p1OfComplex (-inftyBranchPlus κ) ∧ b.eQInfPlus = p1Zero) ∨
        (b.z = p1OfComplex (-inftyBranchMinus κ) ∧ b.eQInfMinus = p1Zero)))}

/-- Strict transform `𝒬̃¹` of `𝒬¹ = π⁻¹(Q¹)` inside `BlowupThreefoldXTilde κ`. -/
def strictQ1X (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartQ1 κ, x = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
    a.y ∈ mtQ1 ∧
    ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex (-1)) ∨
      (a.z = p1Zero ∧ a.e10Plus = p1Zero) ∨
      (a.z = p1OfComplex (-1) ∧ a.e10Minus = p1Zero))}

/-- Strict transform `Ẽ⁺` of the first-stage exceptional divisor over `(Q¹, P¹ = 0)`. -/
def strictExcQ1PlusX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartQ1 κ, x = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
    a.y ∈ mtQ1 ∧ a.z = p1Zero ∧
    (a.e10Plus ≠ p1Inf ∨ a.e11Plus = p1Zero)}

/-- Strict transform `Ẽ⁻` of the first-stage exceptional divisor over `(Q¹, P¹ = -1)`. -/
def strictExcQ1MinusX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartQ1 κ, x = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
    a.y ∈ mtQ1 ∧ a.z = p1OfComplex (-1) ∧
    (a.e10Minus ≠ mkP1 ![1, κ.κ₁] (mkP1_one_w_ne_zero κ.κ₁) ∨ a.e11Minus = p1Zero)}

/-- Strict transform `Ã_∞` of `𝒜_∞ = π⁻¹(A_∞)` inside `BlowupThreefoldXTilde κ`. -/
def strictAInfX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
    a.y ∈ mtAInf ∧
    ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex (-1)) ∨
      (a.z = p1Zero ∧ a.e1Plus = p1Zero) ∨
      (a.z = p1OfComplex (-1) ∧ a.e1Minus = p1Zero))}

theorem mem_strictQ0X_q0Fin_iff {κ : SpectralData} (a : XTildeChartQ0Fin κ) (ha : a.y ∈ mtQ0) :
    Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∈ strictQ0X κ ↔
      (a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex κ.κ₀) ∨
      (a.z = p1Zero ∧ a.eQ0Plus = p1Zero) ∨
      (a.z = p1OfComplex κ.κ₀ ∧ a.eQ0Minus = p1Zero) := by
  refine ⟨?_, fun hc ↦ Or.inl ⟨a, rfl, ha, hc⟩⟩
  rintro (⟨a', ha', _, hc⟩ | ⟨b, hb, _, hc⟩)
  · rcases Quotient.exact ha' with heq | ⟨_, hnot⟩ | hg
    · obtain rfl := XTildePre.q0Fin.inj heq; exact hc
    · rw [xTildePreProj_q0Fin, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inl (Or.inl ha))) hnot
    · contradiction
  · rcases Quotient.exact hb with heq | ⟨_, hnot⟩ | hg
    · cases heq
    · rw [xTildePreProj_q0Fin, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inl (Or.inl ha))) hnot
    · obtain ⟨hy, hz, hp, hm⟩ := hg
      have hc0 := xTildeGlueQ0_c_ne_zero hy
      rw [← hz, hp, hm, scaleP1First_eq_p1Zero_iff_tb hc0, scaleP1First_eq_p1Zero_iff_tb hc0] at hc
      exact hc

theorem mem_strictQ0X_q0Inf_iff {κ : SpectralData} (b : XTildeChartQ0Inf κ) (hb : b.y ∈ mtQ0) :
    Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∈ strictQ0X κ ↔
      (b.z ≠ p1Zero ∧ b.z ≠ p1OfComplex κ.κ₀) ∨
      (b.z = p1Zero ∧ b.eQ0Plus = p1Zero) ∨
      (b.z = p1OfComplex κ.κ₀ ∧ b.eQ0Minus = p1Zero) := by
  refine ⟨?_, fun hc ↦ Or.inr ⟨b, rfl, hb, hc⟩⟩
  rintro (⟨a, ha, _, hc⟩ | ⟨b', hb', _, hc⟩)
  · rcases Quotient.exact ha with heq | ⟨_, hnot⟩ | hg
    · cases heq
    · rw [xTildePreProj_q0Inf, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inl (Or.inl hb))) hnot
    · obtain ⟨hy, hz, hp, hm⟩ := hg
      have hc0 := xTildeGlueQ0_c_ne_zero hy
      rw [← hz, hp, hm, scaleP1First_eq_p1Zero_iff_tb hc0, scaleP1First_eq_p1Zero_iff_tb hc0]
      exact hc
  · rcases Quotient.exact hb' with heq | ⟨_, hnot⟩ | hg
    · obtain rfl := XTildePre.q0Inf.inj heq; exact hc
    · rw [xTildePreProj_q0Inf, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inl (Or.inl hb))) hnot
    · contradiction

theorem mem_strictQInfX_qInfFin_iff {κ : SpectralData} (a : XTildeChartQInfFin κ)
    (ha : a.y ∈ mtQInf) :
    Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∈ strictQInfX κ ↔
      (a.z ≠ p1OfComplex (-inftyBranchPlus κ) ∧ a.z ≠ p1OfComplex (-inftyBranchMinus κ)) ∨
      (a.z = p1OfComplex (-inftyBranchPlus κ) ∧ a.eQInfPlus = p1Zero) ∨
      (a.z = p1OfComplex (-inftyBranchMinus κ) ∧ a.eQInfMinus = p1Zero) := by
  refine ⟨?_, fun hc ↦ Or.inl ⟨a, rfl, ha, hc⟩⟩
  rintro (⟨a', ha', _, hc⟩ | ⟨b, hb, _, hc⟩)
  · rcases Quotient.exact ha' with heq | ⟨_, hnot⟩ | hg
    · obtain rfl := XTildePre.qInfFin.inj heq; exact hc
    · rw [xTildePreProj_qInfFin, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inr ha)) hnot
    · contradiction
  · rcases Quotient.exact hb with heq | ⟨_, hnot⟩ | hg
    · cases heq
    · rw [xTildePreProj_qInfFin, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inr ha)) hnot
    · obtain ⟨hy, hz, hp, hm⟩ := hg
      have hc0 := xTildeGlueQInf_c_ne_zero hy
      rw [← hz, hp, hm, scaleP1First_eq_p1Zero_iff_tb hc0, scaleP1First_eq_p1Zero_iff_tb hc0] at hc
      exact hc

theorem mem_strictQInfX_qInfInf_iff {κ : SpectralData} (b : XTildeChartQInfInf κ)
    (hb : b.y ∈ mtQInf) :
    Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∈ strictQInfX κ ↔
      (b.z ≠ p1OfComplex (-inftyBranchPlus κ) ∧ b.z ≠ p1OfComplex (-inftyBranchMinus κ)) ∨
      (b.z = p1OfComplex (-inftyBranchPlus κ) ∧ b.eQInfPlus = p1Zero) ∨
      (b.z = p1OfComplex (-inftyBranchMinus κ) ∧ b.eQInfMinus = p1Zero) := by
  refine ⟨?_, fun hc ↦ Or.inr ⟨b, rfl, hb, hc⟩⟩
  rintro (⟨a, ha, _, hc⟩ | ⟨b', hb', _, hc⟩)
  · rcases Quotient.exact ha with heq | ⟨_, hnot⟩ | hg
    · cases heq
    · rw [xTildePreProj_qInfInf, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inr hb)) hnot
    · obtain ⟨hy, hz, hp, hm⟩ := hg
      have hc0 := xTildeGlueQInf_c_ne_zero hy
      rw [← hz, hp, hm, scaleP1First_eq_p1Zero_iff_tb hc0, scaleP1First_eq_p1Zero_iff_tb hc0]
      exact hc
  · rcases Quotient.exact hb' with heq | ⟨_, hnot⟩ | hg
    · obtain rfl := XTildePre.qInfInf.inj heq; exact hc
    · rw [xTildePreProj_qInfInf, compactThreefoldProj_mk] at hnot
      exact absurd (Or.inl (Or.inr hb)) hnot
    · contradiction

theorem notMem_strictQ0X_of_notMem_mtQ0 {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQ0) : x ∉ strictQ0X κ := by
  rintro (⟨a, rfl, ha, _⟩ | ⟨b, rfl, hb, _⟩) <;> apply hx
  · rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk]; exact ha
  · rw [xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk]; exact hb

theorem notMem_strictQInfX_of_notMem_mtQInf {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQInf) : x ∉ strictQInfX κ := by
  rintro (⟨a, rfl, ha, _⟩ | ⟨b, rfl, hb, _⟩) <;> apply hx
  · rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk]; exact ha
  · rw [xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk]; exact hb

theorem notMem_strictQ1X_of_notMem_mtQ1 {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQ1) : x ∉ strictQ1X κ := by
  rintro ⟨a, rfl, ha, _⟩; apply hx
  rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]; exact ha

theorem notMem_strictExcQ1PlusX_of_notMem_mtQ1 {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQ1) : x ∉ strictExcQ1PlusX κ := by
  rintro ⟨a, rfl, ha, _⟩; apply hx
  rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]; exact ha

theorem notMem_strictExcQ1MinusX_of_notMem_mtQ1 {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQ1) : x ∉ strictExcQ1MinusX κ := by
  rintro ⟨a, rfl, ha, _⟩; apply hx
  rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]; exact ha

theorem notMem_strictAInfX_of_notMem_mtAInf {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtAInf) : x ∉ strictAInfX κ := by
  rintro ⟨a, rfl, ha, _⟩; apply hx
  rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]; exact ha

/-- Deleted divisor `⋃_{i ∈ {0, 1, ∞}} Q̃^i ∪ Ẽ⁺ ∪ Ẽ⁻ ∪ Ã_∞ ∪ W̃` inside `BlowupThreefoldXTilde κ`.
-/
def okamotoThreefoldDivisorSet (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  strictWX κ ∪ strictQ0X κ ∪ strictQInfX κ ∪ strictQ1X κ ∪
    strictExcQ1PlusX κ ∪ strictExcQ1MinusX κ ∪ strictAInfX κ

theorem okamotoThreefoldDivisorSet_def (κ : SpectralData) :
    okamotoThreefoldDivisorSet κ =
      strictWX κ ∪ strictQ0X κ ∪ strictQInfX κ ∪ strictQ1X κ ∪
        strictExcQ1PlusX κ ∪ strictExcQ1MinusX κ ∪ strictAInfX κ := by rfl

/-- **Introduction Theorem C (`main.tex` lines 284–287):**
The compactified moduli space `Con̄^V_Θ = X̃ \ (⋃_{i ∈ {0, 1, ∞}} Q̃^i ∪ Ẽ⁺ ∪ Ẽ⁻ ∪ Ã_∞ ∪ W̃)`
constructed directly as an open subset of the genuine unpunctured blown-up threefold
`BlowupThreefoldXTilde κ`. -/
abbrev CompactModuliSpace (κ : SpectralData) : Type :=
  {x : BlowupThreefoldXTilde κ // x ∉ okamotoThreefoldDivisorSet κ}

/-- The fibration `π : Con̄^V_Θ → ℙ¹_ℂ` projecting onto the irregular-curve parameter `t ∈ ℙ¹_ℂ`. -/
def moduliFibration {κ : SpectralData} (x : CompactModuliSpace κ) : P1Point :=
  xTildeFibration x.1

theorem moduliFibration_def {κ : SpectralData} (x : CompactModuliSpace κ) :
    moduliFibration x = xTildeFibration x.1 := by rfl

private theorem embedOpenCurve_notMem_boundary (m : OpenModuliCurveM) :
    embedOpenCurve m ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
  have hm := m.2
  simp only [openModuliCurveM_def, Set.mem_ofPred_eq] at hm
  simp only [Set.mem_union, not_or]
  exact ⟨⟨⟨fun h ↦ hm.2.2.1 h.1, fun h ↦ hm.2.2.2.1 h.1⟩, fun h ↦ hm.2.2.2.2 h.1⟩,
    fun h ↦ hm.2.1 h.1⟩

/-- Canonical embedding of `GenericPVParams` base coordinates `(t, q)` into `OpenModuliCurveM`. -/
def openModuliCurveOfParams (p : GenericPVParams) : OpenModuliCurveM :=
  ⟨(p1OfComplex p.t, p1OfComplex p.q.1), by
    rw [openModuliCurveM_def, Set.mem_ofPred_eq]
    refine ⟨p1OfComplex_ne_zero p.t.ne_zero, p1OfComplex_ne_inf p.t,
      p1OfComplex_ne_zero p.q.2.1, ?_, p1OfComplex_ne_inf p.q.1⟩
    rw [← p1OfComplex_one]
    exact fun h ↦ p.q.2.2 (p1OfComplex_injective h)⟩

theorem openModuliCurveOfParams_def (p : GenericPVParams) :
    (openModuliCurveOfParams p).1 = (p1OfComplex p.t, p1OfComplex p.q.1) := by rfl

private theorem embedOpenCurve_notMem_divisor_parts {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf)
    (hW : xTildeProj x ∉ Set.range infinitySectionX) :
    x ∉ okamotoThreefoldDivisorSet κ := by
  have hx' := hx
  simp only [Set.mem_union, not_or] at hx'
  rcases hx' with ⟨⟨⟨hQ0, hQ1⟩, hQInf⟩, hAInf⟩
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨⟨hW, notMem_strictQ0X_of_notMem_mtQ0 hQ0⟩,
    notMem_strictQInfX_of_notMem_mtQInf hQInf⟩,
    notMem_strictQ1X_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1PlusX_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1MinusX_of_notMem_mtQ1 hQ1⟩,
    notMem_strictAInfX_of_notMem_mtAInf hAInf⟩

/-- Open embedding `GenericPVParams ↪ CompactModuliSpace κ` lifting `extLineBundleToX`
(and hence `openTrivialBundleEmbed`) into `BlowupThreefoldXTilde κ`. -/
def openModuliEmbed {κ : SpectralData} (p : GenericPVParams) : CompactModuliSpace κ :=
  let m := openModuliCurveOfParams p
  let x₀ := extLineBundleToX (openTrivialBundleEmbed (m, p.pHat))
  have hx₀ : compactThreefoldProj x₀ ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
    change compactThreefoldProj (extLineBundleToX (openTrivialBundleEmbed (m, p.pHat))) ∉ _
    rw [show compactThreefoldProj (extLineBundleToX (openTrivialBundleEmbed (m, p.pHat))) =
        embedOpenCurve m from rfl]
    exact embedOpenCurve_notMem_boundary m
  let xTilde : BlowupThreefoldXTilde κ := Quotient.mk (xTildeSetoid κ) (.plain ⟨x₀, hx₀⟩)
  have hx₀' : compactThreefoldProj (xTildeProj xTilde) ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
    rw [xTildeProj_mk, xTildePreProj_plain]; exact hx₀
  have hW : xTildeProj xTilde ∉ Set.range infinitySectionX := by
    rintro ⟨y, hy⟩
    rw [xTildeProj_mk, xTildePreProj_plain] at hy
    dsimp only [x₀] at hy
    exact extLineBundleToX_ne_infinitySectionX _ _ hy.symm
  ⟨xTilde, embedOpenCurve_notMem_divisor_parts hx₀' hW⟩

theorem xTildeProj_openModuliEmbed {κ : SpectralData} (p : GenericPVParams) :
    xTildeProj (openModuliEmbed (κ := κ) p).1 =
      extLineBundleToX (openTrivialBundleEmbed (openModuliCurveOfParams p, p.pHat)) := by
  rw [openModuliEmbed, xTildeProj_mk, xTildePreProj_plain]

theorem moduliFibration_openModuli {κ : SpectralData} (p : GenericPVParams) :
    moduliFibration (openModuliEmbed (κ := κ) p) = p1OfComplex p.t := by
  rw [moduliFibration_def, xTildeFibration_def, xTildeProj_openModuliEmbed]; rfl

theorem openModuliEmbed_injective (κ : SpectralData) :
    Function.Injective (openModuliEmbed (κ := κ)) := by
  intro p₁ p₂ h
  have hproj : extLineBundleToX (openTrivialBundleEmbed (openModuliCurveOfParams p₁, p₁.pHat)) =
      extLineBundleToX (openTrivialBundleEmbed (openModuliCurveOfParams p₂, p₂.pHat)) := by
    rw [← xTildeProj_openModuliEmbed (κ := κ) p₁, ← xTildeProj_openModuliEmbed (κ := κ) p₂]
    exact congrArg (fun x : CompactModuliSpace κ ↦ xTildeProj x.1) h
  have hpair := openTrivialBundleEmbed_injective (extLineBundleToX_injective hproj)
  have hm : (openModuliCurveOfParams p₁).1 = (openModuliCurveOfParams p₂).1 :=
    congrArg (fun x : OpenModuliCurveM × ℂ ↦ x.1.1) hpair
  have ht : p₁.t = p₂.t := Units.ext (p1OfComplex_injective (congrArg Prod.fst hm))
  have hq : p₁.q = p₂.q := Subtype.ext (p1OfComplex_injective (congrArg Prod.snd hm))
  have hp : p₁.pHat = p₂.pHat := congrArg Prod.snd hpair
  exact GenericPVParams.ext ht hq hp

end

end Papers.arxiv_2511_04561
