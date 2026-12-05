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

public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import Papers.arxiv_2511_04561.CurveBlowups

import all Papers.arxiv_2511_04561.CurveBlowups
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Anticanonical Compactification `M̄` and Contraction of `A_∞` (`Section 4.1`)

Formalization of Section 4.1 Part 3 (Theorem 4.6 `\label{compbasis}`, lines 904–930 of
`main.tex`). The `A₁` Du Val chart isomorphism, discrepancy `0`
(Proposition 4.7 `\label{Msing}`), and Introduction Theorem A (`intro_theorem_A`) live in
`CurveCompactificationA1.lean`.

1. **Uniqueness of the `(-2)`-curve `A_∞` in `M̃`:** using `picXToMTilde` and the boundary-nef
   dual cone `IsEffectiveClassMTilde` on `Pic(M̃)`, we prove that `picMtAInf` is the unique
   effective `(-2)`-root of `M̃` (and the unique `(-2)`-curve among the 8 boundary curves).
2. **Anticanonical contraction `Φ : M̃ → ℙ⁵_ℂ` and Theorem 4.6 (`\label{compbasis}`):** we
   explicitly construct the 6 basepoint-free anticanonical sections of `|-K_{M̃}|` via 4
   mutually compatible multihomogeneous charts on `BlowupMTilde`, define `BarM = range Φ`,
   prove that `BarM` equals the zero locus of 5 explicit quadrics in `ℙ⁵_ℂ`, that `Φ` contracts
   `mtAInf` to `pSing = [1 : 0 : 0 : 0 : 0 : 0]` (`Φ y = pSing ↔ y ∈ mtAInf`), and that `Φ`
   embeds `BlowupMTilde \ mtAInf` bijectively onto `BarM \ {pSing}`, yielding canonical
   bijections `Quotient contractAInfSetoid ≃ BarM` and `Quotient p1p2Setoid ≃ BarM`.

## Main declarations

- `IsNefClassMTilde`, `IsEffectiveClassMTilde`, `picMtAInf_unique_effective_root`,
  `picMtAInf_unique_boundary_minusTwo`
- `antiVec0`, `antiVec1`, `antiVec2`, `antiVec3`, `anticanonicalMap`, `pSing`, `BarM`
- `barMQuadrics`, `barMQuadricLocus`, `barMInv`, `BarM_eq_barMQuadricLocus`,
  `anticanonicalMap_eq_pSing_iff`, `anticanonicalMap_injOn_compl_AInf`,
  `contractAInfQuotientEquivBarM`, `markedConicCompactEquivBarM`

(The `A₁` Du Val chart isomorphism, discrepancy `0`, `prop_4_7_barM_strictlyCanonical_A1`, and
`intro_theorem_A` live in `CurveCompactificationA1.lean`.)

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 4.1 Theorem 4.6 (`\label{compbasis}`, lines 905–918): `anticanonicalMap`, `BarM`,
    `BarM_eq_barMQuadricLocus`, `anticanonicalMap_eq_pSing_iff`,
    `anticanonicalMap_injOn_compl_AInf`, `contractAInfQuotientEquivBarM`,
    `markedConicCompactEquivBarM`.
  - Section 4.1 Proposition 4.7 (`\label{Msing}`) and Introduction Theorem A (`\label{A}`) are
    formalized in `CurveCompactificationA1.lean`.

## Formalization notes

None in this module (the boundary-table `Q⁰`/`Q^∞` swap at lines 925–927 is documented and
refuted in `CurveBlowups.lean`).
-/

public section

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Section 1: Uniqueness of the `(-2)`-Curve `A_∞` in `Pic(M̃)` -/

/-- A divisor class `w ∈ Pic(M̃)` is boundary-nef if it intersects every one of the 8 boundary
curves `(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)` non-negatively. -/
def IsNefClassMTilde (w : PicMTilde) : Prop :=
  ∀ i : Fin 8, 0 ≤ picMTildeForm w (picMtBoundary i)

theorem isNefClassMTilde_def (w : PicMTilde) :
    IsNefClassMTilde w = ∀ i : Fin 8, 0 ≤ picMTildeForm w (picMtBoundary i) := by rfl

/-- Effective curve cone `NE(M̃)` characterized by duality against boundary-nef classes. -/
def IsEffectiveClassMTilde (v : PicMTilde) : Prop :=
  ∀ w : PicMTilde, IsNefClassMTilde w → 0 ≤ picMTildeForm w v

theorem isEffectiveClassMTilde_def (v : PicMTilde) :
    IsEffectiveClassMTilde v =
      ∀ w : PicMTilde, IsNefClassMTilde w → 0 ≤ picMTildeForm w v := by rfl

/-- Every `ℕ`-linear combination of the 8 boundary curves lies in `IsEffectiveClassMTilde`. -/
theorem isEffectiveClassMTilde_of_nonneg_comb (c : Fin 8 → ℕ) :
    IsEffectiveClassMTilde (∑ i : Fin 8, (c i : ℤ) • picMtBoundary i) := by
  intro w hw
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (hw i)

/-- Every boundary curve class `picMtBoundary i` is effective (in particular `picMtAInf`). -/
theorem isEffectiveClassMTilde_boundary (i : Fin 8) :
    IsEffectiveClassMTilde (picMtBoundary i) := fun _ hw ↦ hw i

/-- The `(-2)`-curve class `[A_∞]` is effective in `Pic(M̃)`. -/
theorem isEffectiveClassMTilde_picMtAInf : IsEffectiveClassMTilde picMtAInf :=
  isEffectiveClassMTilde_boundary 1

/-- Among the 8 boundary curves of `M̃`, `A_∞` (`i = 1`) is the unique `(-2)`-curve. -/
theorem picMtAInf_unique_boundary_minusTwo (i : Fin 8) :
    picMTildeForm (picMtBoundary i) (picMtBoundary i) = -2 ↔ i = 1 := by
  fin_cases i <;> decide

/-- **Uniqueness of the `(-2)`-curve `A_∞` in `M̃`:** `picMtAInf` is the unique effective
`(-2)`-root in `Pic(M̃)`. -/
theorem picMtAInf_unique_effective_root (v : PicMTilde)
    (hself : picMTildeForm v v = -2)
    (hcan : picMTildeForm picMTildeCanonical v = 0)
    (heff : IsEffectiveClassMTilde v) :
    v = picMtAInf := by
  obtain ⟨⟨d, a⟩, hv⟩ : ∃ u : PicX, picXToMTilde u = v :=
    ⟨picXToMTilde.symm v, picXToMTilde.apply_symm_apply v⟩
  have hroot : IsDelPezzoRoot 4 (d, a) := by
    rw [isDelPezzoRoot_iff]
    refine ⟨?_, ?_⟩
    · rw [← picXToMTilde.map_app, hv, hself]
    · rw [← picXToMTilde.map_app, picXToMTilde_canonical, hv, hcan]
  obtain ⟨hsum, hsumsq⟩ := sum_and_sum_sq_of_isDelPezzoRoot hroot
  rw [Fin.sum_univ_four] at hsum hsumsq
  have hpair : ∀ (x : PicX) (w : PicMTilde), picXToMTilde x = w →
      (∀ i : Fin 8, 0 ≤ picMTildeForm w (picMtBoundary i)) →
      0 ≤ delPezzoForm 4 x (d, a) := by
    intro x w hxw hnef
    have h := heff w hnef
    rw [← hxw, ← hv, picXToMTilde.map_app] at h
    exact h
  have hH : 0 ≤ d := by
    have h := hpair (1, ![0, 0, 0, 0]) (1, 2, -1, -1, -1) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simpa using h
  have hFt : 0 ≤ 2 * d + (a 0 + a 1 + a 2 + a 3) := by
    have h := hpair (2, ![-1, -1, -1, -1]) (1, 0, 0, 0, 0) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simp at h; linarith
  have hd : d = 0 := by linarith
  have ha0 : 0 ≤ a 0 := by
    have h := hpair (1, ![-1, 0, 0, 0]) (0, 1, 0, 0, 0) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simp [hd] at h; linarith
  have ha1 : 0 ≤ a 1 := by
    have h := hpair (1, ![0, -1, 0, 0]) (1, 1, -1, 0, -1) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simp [hd] at h; linarith
  have ha2 : 0 ≤ a 2 := by
    have h := hpair (1, ![0, 0, -1, 0]) (1, 1, -1, -1, 0) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simp [hd] at h; linarith
  have ha03 : 0 ≤ a 0 + a 3 := by
    have h := hpair (2, ![-1, 0, 0, -1]) (1, 2, 0, -1, -1) (by decide)
      (fun i ↦ by fin_cases i <;> decide)
    rw [delPezzoForm_apply, Fin.sum_univ_four] at h; simp [hd] at h; linarith
  rw [hd] at hsum hsumsq
  have hu_eq : (d, a) = picEA := by
    refine Prod.ext hd (funext fun i ↦ ?_)
    fin_cases i
    · change a 0 = 1; nlinarith
    · change a 1 = 0; nlinarith
    · change a 2 = 0; nlinarith
    · change a 3 = -1; nlinarith
  rw [← hv, hu_eq, picXToMTilde_boundary_classes.1]

/-- Exact characterization of effective `(-2)`-roots in `Pic(M̃)`. -/
theorem isEffective_minusTwo_root_iff (v : PicMTilde) :
    (picMTildeForm v v = -2 ∧ picMTildeForm picMTildeCanonical v = 0 ∧
      IsEffectiveClassMTilde v) ↔ v = picMtAInf := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact picMtAInf_unique_effective_root v h1 h2 h3
  · rintro rfl
    exact ⟨picMTildeForm_AInf_self, picMTildeForm_canonical_AInf,
      isEffectiveClassMTilde_picMtAInf⟩

/-! ### Section 2: Basepoint-Free Anticanonical Map `Φ : M̃ → ℙ⁵_ℂ` and Contraction of `A_∞` -/

/-- First anticanonical section chart on `BlowupMTilde` (regular away from `Q^∞ ∪ B_∞⁰ ∪ B_∞^∞`). -/
def antiVec0 (y : BlowupMTilde) : Fin 6 → ℂ :=
  let t := y.t.rep; let q := y.q.rep; let u := y.u.rep
  ![t 0 * q 0 * q 1 * u 0, t 1 * q 1 ^ 2 * u 0, t 1 * q 0 * q 1 * u 0,
    t 1 * q 0 ^ 2 * u 0, t 1 * q 1 ^ 2 * u 1, t 1 * q 0 * q 1 * u 1]

/-- Second anticanonical section chart on `BlowupMTilde` (regular away from `Q⁰ ∪ B_∞⁰ ∪ B_∞^∞`). -/
def antiVec1 (y : BlowupMTilde) : Fin 6 → ℂ :=
  let t := y.t.rep; let q := y.q.rep; let v := y.v.rep
  ![t 0 * q 0 * q 1 * v 0, t 1 * q 1 ^ 2 * v 0, t 1 * q 0 * q 1 * v 0,
    t 1 * q 0 ^ 2 * v 0, t 1 * q 0 * q 1 * v 1, t 1 * q 0 ^ 2 * v 1]

/-- Third anticanonical section chart on `BlowupMTilde` (regular along `B_∞⁰`). -/
def antiVec2 (y : BlowupMTilde) : Fin 6 → ℂ :=
  let t := y.t.rep; let q := y.q.rep; let v := y.v.rep
  ![t 0 * q 1 * (q 0 - q 1) * v 0, t 0 * q 1 ^ 2 * v 1, t 1 * q 1 * (q 0 - q 1) * v 0,
    t 1 * q 0 * (q 0 - q 1) * v 0, t 1 * q 1 * (q 0 - q 1) * v 1, t 1 * q 0 * (q 0 - q 1) * v 1]

/-- Fourth anticanonical section chart on `BlowupMTilde` (regular along `B_∞^∞`). -/
def antiVec3 (y : BlowupMTilde) : Fin 6 → ℂ :=
  let t := y.t.rep; let q := y.q.rep; let u := y.u.rep
  ![t 0 * q 0 * (q 0 - q 1) * u 0, t 1 * q 1 * (q 0 - q 1) * u 0, t 1 * q 0 * (q 0 - q 1) * u 0,
    t 0 * q 0 ^ 2 * u 1, t 1 * q 1 * (q 0 - q 1) * u 1, t 1 * q 0 * (q 0 - q 1) * u 1]

theorem antiVec0_def (y : BlowupMTilde) :
    antiVec0 y =
      ![y.t.rep 0 * y.q.rep 0 * y.q.rep 1 * y.u.rep 0,
        y.t.rep 1 * y.q.rep 1 ^ 2 * y.u.rep 0,
        y.t.rep 1 * y.q.rep 0 * y.q.rep 1 * y.u.rep 0,
        y.t.rep 1 * y.q.rep 0 ^ 2 * y.u.rep 0,
        y.t.rep 1 * y.q.rep 1 ^ 2 * y.u.rep 1,
        y.t.rep 1 * y.q.rep 0 * y.q.rep 1 * y.u.rep 1] := by rfl

theorem antiVec1_def (y : BlowupMTilde) :
    antiVec1 y =
      ![y.t.rep 0 * y.q.rep 0 * y.q.rep 1 * y.v.rep 0,
        y.t.rep 1 * y.q.rep 1 ^ 2 * y.v.rep 0,
        y.t.rep 1 * y.q.rep 0 * y.q.rep 1 * y.v.rep 0,
        y.t.rep 1 * y.q.rep 0 ^ 2 * y.v.rep 0,
        y.t.rep 1 * y.q.rep 0 * y.q.rep 1 * y.v.rep 1,
        y.t.rep 1 * y.q.rep 0 ^ 2 * y.v.rep 1] := by rfl

theorem antiVec2_def (y : BlowupMTilde) :
    antiVec2 y =
      ![y.t.rep 0 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0,
        y.t.rep 0 * y.q.rep 1 ^ 2 * y.v.rep 1,
        y.t.rep 1 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0,
        y.t.rep 1 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0,
        y.t.rep 1 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 1,
        y.t.rep 1 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 1] := by rfl

theorem antiVec3_def (y : BlowupMTilde) :
    antiVec3 y =
      ![y.t.rep 0 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0,
        y.t.rep 1 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0,
        y.t.rep 1 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0,
        y.t.rep 0 * y.q.rep 0 ^ 2 * y.u.rep 1,
        y.t.rep 1 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 1,
        y.t.rep 1 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 1] := by rfl

private theorem p1_rep_other_ne_zero {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1_rep_zero_ne_zero {p : P1Point} (h1 : p.rep 1 = 0) : p.rep 0 ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem smul_antiVec0_eq_antiVec1 (y : BlowupMTilde) :
    y.v.rep 0 • antiVec0 y = y.u.rep 0 • antiVec1 y := by
  have h3 : y.u.rep 0 * y.v.rep 1 * y.q.rep 0 = y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := y.h3
  funext i; fin_cases i <;> simp [antiVec0, antiVec1]
  · ring
  · ring
  · ring
  · ring
  · linear_combination -y.t.rep 1 * y.q.rep 1 * h3
  · linear_combination -y.t.rep 1 * y.q.rep 0 * h3

private theorem smul_antiVec0_eq_antiVec1' (y : BlowupMTilde) :
    (y.q.rep 0 * y.v.rep 1) • antiVec0 y = (y.q.rep 1 * y.u.rep 1) • antiVec1 y := by
  have h3 : y.u.rep 0 * y.v.rep 1 * y.q.rep 0 = y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := y.h3
  funext i; fin_cases i <;> simp [antiVec0, antiVec1]
  · linear_combination y.t.rep 0 * y.q.rep 0 * y.q.rep 1 * h3
  · linear_combination y.t.rep 1 * y.q.rep 1 ^ 2 * h3
  · linear_combination y.t.rep 1 * y.q.rep 0 * y.q.rep 1 * h3
  · linear_combination y.t.rep 1 * y.q.rep 0 ^ 2 * h3
  · ring
  · ring

private theorem smul_antiVec2_eq_antiVec1 (y : BlowupMTilde) :
    y.q.rep 0 • antiVec2 y = (y.q.rep 0 - y.q.rep 1) • antiVec1 y := by
  have h2 : y.t.rep 0 * y.q.rep 0 * y.v.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2
  funext i; fin_cases i <;> simp [antiVec2, antiVec1]
  · ring
  · linear_combination y.q.rep 1 ^ 2 * h2
  · ring
  · ring
  · ring
  · ring

private theorem smul_antiVec3_eq_antiVec0 (y : BlowupMTilde) :
    y.q.rep 1 • antiVec3 y = (y.q.rep 0 - y.q.rep 1) • antiVec0 y := by
  have h1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
  funext i; fin_cases i <;> simp [antiVec3, antiVec0]
  · ring
  · ring
  · ring
  · linear_combination y.q.rep 0 ^ 2 * h1
  · ring
  · ring

private theorem mkP5_eq_of_smul_eq {v w : Fin 6 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    {a b : ℂ} (ha : a ≠ 0) (hab : a • v = b • w) : mkP5 v hv = mkP5 w hw := by
  have hb : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, zero_smul] at hab
    exact hv ((smul_eq_zero.mp hab).resolve_left ha)
  rw [mkP5_eq_mkP5_iff]
  refine ⟨b / a, div_ne_zero hb ha, funext fun i ↦ ?_⟩
  have hi := congrFun hab i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  calc v i = (a * v i) / a := by field_simp [ha]
    _ = (b * w i) / a := by rw [hi]
    _ = b / a * w i := by ring

private theorem mkP5_antiVec0_eq_antiVec1 (y : BlowupMTilde)
    (h0 : antiVec0 y ≠ 0) (h1 : antiVec1 y ≠ 0) :
    mkP5 (antiVec0 y) h0 = mkP5 (antiVec1 y) h1 := by
  by_cases hv0 : y.v.rep 0 = 0
  · have hu0 : y.u.rep 0 = 0 := by
      have h := smul_antiVec0_eq_antiVec1 y
      rw [hv0, zero_smul] at h
      exact (smul_eq_zero.mp h.symm).resolve_right h1
    have hq0 : y.q.rep 0 ≠ 0 := fun hq0 ↦ h1 (funext fun i ↦ by
      fin_cases i <;> simp [antiVec1, hv0, hq0])
    exact mkP5_eq_of_smul_eq h0 h1 (mul_ne_zero hq0 (p1_rep_other_ne_zero hv0))
      (smul_antiVec0_eq_antiVec1' y)
  · exact mkP5_eq_of_smul_eq h0 h1 hv0 (smul_antiVec0_eq_antiVec1 y)

private theorem mkP5_antiVec2_eq_antiVec1 (y : BlowupMTilde)
    (h2 : antiVec2 y ≠ 0) (h1 : antiVec1 y ≠ 0) :
    mkP5 (antiVec2 y) h2 = mkP5 (antiVec1 y) h1 := by
  have hq0 : y.q.rep 0 ≠ 0 := fun hq0 ↦ by
    have h := smul_antiVec2_eq_antiVec1 y
    rw [hq0, zero_smul, zero_sub] at h
    exact h1 ((smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (p1_rep_other_ne_zero hq0)))
  exact mkP5_eq_of_smul_eq h2 h1 hq0 (smul_antiVec2_eq_antiVec1 y)

private theorem mkP5_antiVec3_eq_antiVec0 (y : BlowupMTilde)
    (h3 : antiVec3 y ≠ 0) (h0 : antiVec0 y ≠ 0) :
    mkP5 (antiVec3 y) h3 = mkP5 (antiVec0 y) h0 := by
  have hq1 : y.q.rep 1 ≠ 0 := fun hq1 ↦ by
    have h := smul_antiVec3_eq_antiVec0 y
    rw [hq1, zero_smul, sub_zero] at h
    exact h0 ((smul_eq_zero.mp h.symm).resolve_left (p1_rep_zero_ne_zero hq1))
  exact mkP5_eq_of_smul_eq h3 h0 hq1 (smul_antiVec3_eq_antiVec0 y)

private theorem mkP5_antiVec0_eq_antiVec2 (y : BlowupMTilde)
    (h0 : antiVec0 y ≠ 0) (h2 : antiVec2 y ≠ 0) :
    mkP5 (antiVec0 y) h0 = mkP5 (antiVec2 y) h2 := by
  by_cases h1 : antiVec1 y = 0
  · have hq0 : y.q.rep 0 = 0 := by
      have h := smul_antiVec2_eq_antiVec1 y
      rw [h1, smul_zero] at h; exact (smul_eq_zero.mp h).resolve_right h2
    have hq1 : y.q.rep 1 ≠ 0 := p1_rep_other_ne_zero hq0
    have ht1 : y.t.rep 1 ≠ 0 := fun ht1 ↦ h0 (funext fun i ↦ by
      fin_cases i <;> simp [antiVec0, hq0, ht1])
    have hv0 : y.v.rep 0 = 0 := by
      have h11 : antiVec1 y 1 = 0 := congrFun h1 1
      simp only [antiVec1, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
      exact (mul_eq_zero.mp h11).resolve_left (mul_ne_zero ht1 (pow_ne_zero 2 hq1))
    have heq : y.v.rep 1 • antiVec0 y = (-y.u.rep 1) • antiVec2 y := by
      have hh1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
          y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
      rw [hq0, zero_sub] at hh1
      funext i; fin_cases i <;> simp [antiVec0, antiVec2, hq0, hv0]
      · linear_combination y.q.rep 1 * y.v.rep 1 * hh1
      · ring
    exact mkP5_eq_of_smul_eq h0 h2 (p1_rep_other_ne_zero hv0) heq
  · exact (mkP5_antiVec0_eq_antiVec1 y h0 h1).trans (mkP5_antiVec2_eq_antiVec1 y h2 h1).symm

private theorem mkP5_antiVec1_eq_antiVec3 (y : BlowupMTilde)
    (h1 : antiVec1 y ≠ 0) (h3 : antiVec3 y ≠ 0) :
    mkP5 (antiVec1 y) h1 = mkP5 (antiVec3 y) h3 := by
  by_cases h0 : antiVec0 y = 0
  · have hq1 : y.q.rep 1 = 0 := by
      have h := smul_antiVec3_eq_antiVec0 y
      rw [h0, smul_zero] at h; exact (smul_eq_zero.mp h).resolve_right h3
    have hq0 : y.q.rep 0 ≠ 0 := p1_rep_zero_ne_zero hq1
    have ht1 : y.t.rep 1 ≠ 0 := fun ht1 ↦ h1 (funext fun i ↦ by
      fin_cases i <;> simp [antiVec1, hq1, ht1])
    have hu0 : y.u.rep 0 = 0 := by
      have h03 : antiVec0 y 3 = 0 := congrFun h0 3
      simp only [antiVec0, Fin.isValue, Matrix.cons_val] at h03
      exact (mul_eq_zero.mp h03).resolve_left (mul_ne_zero ht1 (pow_ne_zero 2 hq0))
    have heq : y.u.rep 1 • antiVec1 y = y.v.rep 1 • antiVec3 y := by
      have hh2 : y.t.rep 0 * y.q.rep 0 * y.v.rep 1 =
          y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2
      rw [hq1, sub_zero] at hh2
      funext i; fin_cases i <;> simp [antiVec1, antiVec3, hq1, hu0]
      · linear_combination -y.q.rep 0 * y.u.rep 1 * hh2
      · ring
    exact mkP5_eq_of_smul_eq h1 h3 (p1_rep_other_ne_zero hu0) heq
  · exact (mkP5_antiVec0_eq_antiVec1 y h0 h1).symm.trans (mkP5_antiVec3_eq_antiVec0 y h3 h0).symm

/-- **Basepoint-freeness of `|-K_{M̃}|`:** at every point `y ∈ BlowupMTilde`, at least one of the
four anticanonical charts `antiVec0, antiVec1, antiVec2, antiVec3` is nonzero. -/
theorem anticanonicalMap_basepointFree (y : BlowupMTilde) :
    antiVec0 y ≠ 0 ∨ antiVec1 y ≠ 0 ∨ antiVec2 y ≠ 0 ∨ antiVec3 y ≠ 0 := by
  by_cases ht1 : y.t.rep 1 = 0
  · have ht0 : y.t.rep 0 ≠ 0 := p1_rep_zero_ne_zero ht1
    by_cases hq0 : y.q.rep 0 = 0
    · have hq1 : y.q.rep 1 ≠ 0 := p1_rep_other_ne_zero hq0
      right; right; left; intro h2
      have h20 : y.t.rep 0 * y.q.rep 1 * (0 - y.q.rep 1) * y.v.rep 0 = 0 := by
        simpa [antiVec2, hq0] using congrFun h2 0
      have h21 : y.t.rep 0 * y.q.rep 1 ^ 2 * y.v.rep 1 = 0 := by
        simpa [antiVec2] using congrFun h2 1
      have hv0 : y.v.rep 0 = 0 := (mul_eq_zero.mp h20).resolve_left
        (mul_ne_zero (mul_ne_zero ht0 hq1) (by simpa using neg_ne_zero.mpr hq1))
      have hv1 : y.v.rep 1 = 0 := (mul_eq_zero.mp h21).resolve_left
        (mul_ne_zero ht0 (pow_ne_zero 2 hq1))
      exact y.v.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
    · by_cases hq1 : y.q.rep 1 = 0
      · right; right; right; intro h3
        have h30 : y.t.rep 0 * y.q.rep 0 * (y.q.rep 0 - 0) * y.u.rep 0 = 0 := by
          simpa [antiVec3, hq1] using congrFun h3 0
        have h33 : y.t.rep 0 * y.q.rep 0 ^ 2 * y.u.rep 1 = 0 := by
          simpa [antiVec3] using congrFun h3 3
        have hu0 : y.u.rep 0 = 0 := (mul_eq_zero.mp h30).resolve_left
          (mul_ne_zero (mul_ne_zero ht0 hq0) (by simpa using hq0))
        have hu1 : y.u.rep 1 = 0 := (mul_eq_zero.mp h33).resolve_left
          (mul_ne_zero ht0 (pow_ne_zero 2 hq0))
        exact y.u.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      · left
        have hh1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
            y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
        rw [ht1, zero_mul, zero_mul] at hh1
        have hu0 := p1_rep_zero_ne_zero ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1))
        exact Function.ne_iff.mpr ⟨0, by simp [antiVec0, ht0, hq0, hq1, hu0]⟩
  · by_cases hu0 : y.u.rep 0 = 0
    · have hu1 : y.u.rep 1 ≠ 0 := p1_rep_other_ne_zero hu0
      by_cases hq1 : y.q.rep 1 = 0
      · have hq0 : y.q.rep 0 ≠ 0 := p1_rep_zero_ne_zero hq1
        right; left
        by_cases hv0 : y.v.rep 0 = 0
        · exact Function.ne_iff.mpr ⟨5, by
            simp [antiVec1, ht1, hq0, p1_rep_other_ne_zero hv0]⟩
        · exact Function.ne_iff.mpr ⟨3, by simp [antiVec1, ht1, hq0, hv0]⟩
      · left; exact Function.ne_iff.mpr ⟨4, by simp [antiVec0, ht1, hq1, hu1]⟩
    · left
      by_cases hq1 : y.q.rep 1 = 0
      · exact Function.ne_iff.mpr ⟨3, by simp [antiVec0, ht1, p1_rep_zero_ne_zero hq1, hu0]⟩
      · exact Function.ne_iff.mpr ⟨1, by simp [antiVec0, ht1, hq1, hu0]⟩

/-- **Anticanonical morphism `Φ : M̃ → ℙ⁵_ℂ`** determined by the 6-dimensional basepoint-free
linear system `|-K_{M̃}|`. -/
def anticanonicalMap (y : BlowupMTilde) : P5Point :=
  by
    classical
    exact if h0 : antiVec0 y ≠ 0 then mkP5 (antiVec0 y) h0
      else if h1 : antiVec1 y ≠ 0 then mkP5 (antiVec1 y) h1
      else if h2 : antiVec2 y ≠ 0 then mkP5 (antiVec2 y) h2
      else mkP5 (antiVec3 y) (by
        rcases anticanonicalMap_basepointFree y with h | h | h | h
        · exact (h0 h).elim
        · exact (h1 h).elim
        · exact (h2 h).elim
        · exact h)

theorem anticanonicalMap_eq_antiVec0 (y : BlowupMTilde) (h0 : antiVec0 y ≠ 0) :
    anticanonicalMap y = mkP5 (antiVec0 y) h0 := by
  classical
  unfold anticanonicalMap; simp [h0]

theorem anticanonicalMap_eq_antiVec1 (y : BlowupMTilde) (h1 : antiVec1 y ≠ 0) :
    anticanonicalMap y = mkP5 (antiVec1 y) h1 := by
  classical
  unfold anticanonicalMap; split_ifs with h0
  · exact mkP5_antiVec0_eq_antiVec1 y h0 h1
  · rfl

theorem anticanonicalMap_eq_antiVec2 (y : BlowupMTilde) (h2 : antiVec2 y ≠ 0) :
    anticanonicalMap y = mkP5 (antiVec2 y) h2 := by
  classical
  unfold anticanonicalMap; split_ifs with h0 h1
  · exact mkP5_antiVec0_eq_antiVec2 y h0 h2
  · exact (mkP5_antiVec2_eq_antiVec1 y h2 h1).symm
  · rfl

theorem anticanonicalMap_eq_antiVec3 (y : BlowupMTilde) (h3 : antiVec3 y ≠ 0) :
    anticanonicalMap y = mkP5 (antiVec3 y) h3 := by
  classical
  unfold anticanonicalMap; split_ifs with h0 h1 h2
  · exact (mkP5_antiVec3_eq_antiVec0 y h3 h0).symm
  · exact mkP5_antiVec1_eq_antiVec3 y h1 h3
  · exfalso; push Not at h0 h1
    have hq0 : y.q.rep 0 = 0 := by
      have h := smul_antiVec2_eq_antiVec1 y; rw [h1, smul_zero] at h
      exact (smul_eq_zero.mp h).resolve_right h2
    have hq1 : y.q.rep 1 = 0 := by
      have h := smul_antiVec3_eq_antiVec0 y; rw [h0, smul_zero] at h
      exact (smul_eq_zero.mp h).resolve_right h3
    exact y.q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
  · rfl

/-- The unique singular point `pSing = [1 : 0 : 0 : 0 : 0 : 0] ∈ ℙ⁵_ℂ` of `M̄`. -/
def pSing : P5Point :=
  mkP5 ![1, 0, 0, 0, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

theorem pSing_def :
    pSing = mkP5 ![1, 0, 0, 0, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by rfl

/-- The compactified moduli space `M̄ ⊂ ℙ⁵_ℂ`, defined as the anticanonical image of `M̃`. -/
def BarM : Set P5Point := Set.range anticanonicalMap

theorem barM_def : BarM = Set.range anticanonicalMap := by rfl

private theorem mkP5_eq_pSing_iff {v : Fin 6 → ℂ} (hv : v ≠ 0) :
    mkP5 v hv = pSing ↔ v 0 ≠ 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 := by
  rw [pSing_def, mkP5_eq_mkP5_iff]
  constructor
  · rintro ⟨c, hc, hvec⟩
    have h0 : v 0 = c := by simpa using congrFun hvec 0
    exact ⟨h0 ▸ hc, by simpa using congrFun hvec 1, by simpa using congrFun hvec 2,
      by simpa using congrFun hvec 3, by simpa using congrFun hvec 4,
      by simpa using congrFun hvec 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨v 0, h0, funext fun i ↦ by fin_cases i <;> simp [h1, h2, h3, h4, h5]⟩

/-- **Contraction of the `(-2)`-curve `A_∞`:** `Φ(y) = pSing ↔ y ∈ A_∞`. -/
theorem anticanonicalMap_eq_pSing_iff (y : BlowupMTilde) :
    anticanonicalMap y = pSing ↔ y ∈ mtAInf := by
  constructor
  · intro h
    have hh1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
        y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
    have hh2 : y.t.rep 0 * y.q.rep 0 * y.v.rep 1 =
        y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2
    rcases anticanonicalMap_basepointFree y with h0 | h1 | h2 | h3
    · rw [anticanonicalMap_eq_antiVec0 y h0, mkP5_eq_pSing_iff] at h
      simp only [antiVec0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_ne_zero_iff, mul_eq_zero, sq_eq_zero_iff] at h
      obtain ⟨⟨⟨⟨ht0, hq0⟩, hq1⟩, hu0⟩, h01, -, -, -, -⟩ := h
      have ht1 : y.t.rep 1 = 0 := (h01.resolve_right hu0).resolve_right hq1
      rw [ht1, zero_mul, zero_mul] at hh1 hh2
      exact ⟨eq_p1Inf_of_rep_one ht1,
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))⟩
    · rw [anticanonicalMap_eq_antiVec1 y h1, mkP5_eq_pSing_iff] at h
      simp only [antiVec1, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_ne_zero_iff, mul_eq_zero, sq_eq_zero_iff] at h
      obtain ⟨⟨⟨⟨ht0, hq0⟩, hq1⟩, hv0⟩, h11, -, -, -, -⟩ := h
      have ht1 : y.t.rep 1 = 0 := (h11.resolve_right hv0).resolve_right hq1
      rw [ht1, zero_mul, zero_mul] at hh1 hh2
      exact ⟨eq_p1Inf_of_rep_one ht1,
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))⟩
    · rw [anticanonicalMap_eq_antiVec2 y h2, mkP5_eq_pSing_iff] at h
      simp only [antiVec2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_ne_zero_iff, mul_eq_zero,
        sq_eq_zero_iff] at h
      obtain ⟨⟨⟨⟨ht0, hq1⟩, hqd⟩, hv0⟩, h21, h22, -, -, -⟩ := h
      have hv1 : y.v.rep 1 = 0 := h21.resolve_left (not_or.mpr ⟨ht0, hq1⟩)
      have ht1 : y.t.rep 1 = 0 := ((h22.resolve_right hv0).resolve_right hqd).resolve_right hq1
      rw [ht1, zero_mul, zero_mul] at hh1
      exact ⟨eq_p1Inf_of_rep_one ht1,
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
        eq_p1Inf_of_rep_one hv1⟩
    · rw [anticanonicalMap_eq_antiVec3 y h3, mkP5_eq_pSing_iff] at h
      simp only [antiVec3, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.tail_cons, Matrix.head_cons,
        mul_ne_zero_iff, mul_eq_zero, sq_eq_zero_iff] at h
      obtain ⟨⟨⟨⟨ht0, hq0⟩, hqd⟩, hu0⟩, -, h32, h33, -, -⟩ := h
      have hu1 : y.u.rep 1 = 0 := h33.resolve_left (not_or.mpr ⟨ht0, hq0⟩)
      have ht1 : y.t.rep 1 = 0 := ((h32.resolve_right hu0).resolve_right hqd).resolve_right hq0
      rw [ht1, zero_mul, zero_mul] at hh2
      exact ⟨eq_p1Inf_of_rep_one ht1, eq_p1Inf_of_rep_one hu1,
        eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))⟩
  · rintro ⟨ht, hu, hv⟩
    obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf y.t ht
    obtain ⟨hu1, hu0⟩ := p1_rep_eq_zero_of_p1Inf y.u hu
    obtain ⟨hv1, hv0⟩ := p1_rep_eq_zero_of_p1Inf y.v hv
    by_cases hq0 : y.q.rep 0 = 0
    · have hq1 : y.q.rep 1 ≠ 0 := p1_rep_other_ne_zero hq0
      have h20 : antiVec2 y 0 ≠ 0 := by simp [antiVec2, ht0, hq0, hq1, hv0]
      rw [anticanonicalMap_eq_antiVec2 y (Function.ne_iff.mpr ⟨0, h20⟩), mkP5_eq_pSing_iff]
      exact ⟨h20, by simp [antiVec2, hv1], by simp [antiVec2, ht1], by simp [antiVec2, ht1],
        by simp [antiVec2, ht1], by simp [antiVec2, ht1]⟩
    · by_cases hq1 : y.q.rep 1 = 0
      · have h30 : antiVec3 y 0 ≠ 0 := by simp [antiVec3, ht0, hq0, hq1, hu0]
        rw [anticanonicalMap_eq_antiVec3 y (Function.ne_iff.mpr ⟨0, h30⟩), mkP5_eq_pSing_iff]
        exact ⟨h30, by simp [antiVec3, ht1], by simp [antiVec3, ht1], by simp [antiVec3, hu1],
          by simp [antiVec3, ht1], by simp [antiVec3, ht1]⟩
      · have h00 : antiVec0 y 0 ≠ 0 := by simp [antiVec0, ht0, hq0, hq1, hu0]
        rw [anticanonicalMap_eq_antiVec0 y (Function.ne_iff.mpr ⟨0, h00⟩), mkP5_eq_pSing_iff]
        exact ⟨h00, by simp [antiVec0, ht1], by simp [antiVec0, ht1], by simp [antiVec0, ht1],
          by simp [antiVec0, ht1], by simp [antiVec0, ht1]⟩

/-- The singular point `pSing` lies in `BarM`. -/
theorem pSing_mem_barM : pSing ∈ BarM := by
  let y : BlowupMTilde :=
    { t := p1Inf, q := p1One, u := p1Inf, v := p1Inf
      h1 := by rw [p1Inf_def, p1One_def, incM1_mk]; simp
      h2 := by rw [p1Inf_def, p1One_def, incM2_mk]; simp
      h3 := by rw [p1Inf_def, p1One_def, incABC_mk]; simp }
  exact ⟨y, (anticanonicalMap_eq_pSing_iff y).mpr ⟨rfl, rfl, rfl⟩⟩

/-! ### Section 3: Five Quadrics, Explicit Inverse, and Theorem 4.6 (`\label{compbasis}`) -/

/-- The 5 homogeneous quadrics in `ℂ[Z₀, …, Z₅]` cutting out the quintic weak del Pezzo
compactification `M̄ ⊂ ℙ⁵_ℂ`. -/
def barMQuadrics : Fin 5 → MvPolynomial (Fin 6) ℂ
  | 0 => MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2
  | 1 => MvPolynomial.X 1 * MvPolynomial.X 5 - MvPolynomial.X 2 * MvPolynomial.X 4
  | 2 => MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4
  | 3 => MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 2 ^ 2
  | 4 => MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 2 ^ 2 -
      MvPolynomial.X 2 * MvPolynomial.X 3

theorem barMQuadrics_def (i : Fin 5) :
    barMQuadrics i = match i with
      | 0 => MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2
      | 1 => MvPolynomial.X 1 * MvPolynomial.X 5 - MvPolynomial.X 2 * MvPolynomial.X 4
      | 2 => MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4
      | 3 => MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 2 -
          MvPolynomial.X 2 ^ 2
      | 4 => MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 2 ^ 2 -
          MvPolynomial.X 2 * MvPolynomial.X 3 := by
  fin_cases i <;> rfl

/-- Each of the 5 defining polynomials `barMQuadrics i` is homogeneous of degree `2`. -/
theorem isHomogeneous_barMQuadrics (i : Fin 5) : (barMQuadrics i).IsHomogeneous 2 := by
  have hsq : ∀ k : Fin 6, (MvPolynomial.X k ^ 2 : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 :=
    fun k ↦ by simpa [sq] using (isHomogeneous_X ℂ k).mul (isHomogeneous_X ℂ k)
  have hmul : ∀ j k : Fin 6,
      (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 :=
    fun j k ↦ (isHomogeneous_X ℂ j).mul (isHomogeneous_X ℂ k)
  fin_cases i
  · exact (hmul 1 3).sub (hsq 2)
  · exact (hmul 1 5).sub (hmul 2 4)
  · exact (hmul 2 5).sub (hmul 3 4)
  · exact ((hmul 0 4).add (hmul 1 2)).sub (hsq 2)
  · exact ((hmul 0 5).add (hsq 2)).sub (hmul 2 3)

/-- Projective zero locus in `ℙ⁵_ℂ` cut out by the 5 quadrics `barMQuadrics`. -/
def barMQuadricLocus : Set P5Point :=
  TauCeti.complexProjectiveZeroLocus barMQuadrics

theorem barMQuadricLocus_def :
    barMQuadricLocus = TauCeti.complexProjectiveZeroLocus barMQuadrics := by rfl

private theorem eval_barMQuadrics_iff (v : Fin 6 → ℂ) :
    (∀ i : Fin 5, eval v (barMQuadrics i) = 0) ↔
      v 1 * v 3 - v 2 ^ 2 = 0 ∧
      v 1 * v 5 - v 2 * v 4 = 0 ∧
      v 2 * v 5 - v 3 * v 4 = 0 ∧
      v 0 * v 4 + v 1 * v 2 - v 2 ^ 2 = 0 ∧
      v 0 * v 5 + v 2 ^ 2 - v 2 * v 3 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [barMQuadrics] using h 0, by simpa [barMQuadrics] using h 1,
      by simpa [barMQuadrics] using h 2, by simpa [barMQuadrics] using h 3,
      by simpa [barMQuadrics] using h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> simpa [barMQuadrics]

/-- Every image point of `anticanonicalMap` lies on the 5-quadric locus `barMQuadricLocus`. -/
theorem anticanonicalMap_mem_barMQuadricLocus (y : BlowupMTilde) :
    anticanonicalMap y ∈ barMQuadricLocus := by
  have hh1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
  have hh2 : y.t.rep 0 * y.q.rep 0 * y.v.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2
  rcases anticanonicalMap_basepointFree y with h0 | h1 | h2 | h3
  · rw [anticanonicalMap_eq_antiVec0 y h0, barMQuadricLocus_def, mkP5_def,
      TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2) isHomogeneous_barMQuadrics,
      eval_barMQuadrics_iff]
    refine ⟨by simp [antiVec0]; ring, by simp [antiVec0]; ring, by simp [antiVec0]; ring, ?_, ?_⟩
    · simp [antiVec0]; linear_combination y.t.rep 1 * y.q.rep 0 * y.q.rep 1 ^ 2 * y.u.rep 0 * hh1
    · simp [antiVec0]; linear_combination y.t.rep 1 * y.q.rep 0 ^ 2 * y.q.rep 1 * y.u.rep 0 * hh1
  · rw [anticanonicalMap_eq_antiVec1 y h1, barMQuadricLocus_def, mkP5_def,
      TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2) isHomogeneous_barMQuadrics,
      eval_barMQuadrics_iff]
    refine ⟨by simp [antiVec1]; ring, by simp [antiVec1]; ring, by simp [antiVec1]; ring, ?_, ?_⟩
    · simp [antiVec1]; linear_combination y.t.rep 1 * y.q.rep 0 * y.q.rep 1 ^ 2 * y.v.rep 0 * hh2
    · simp [antiVec1]; linear_combination y.t.rep 1 * y.q.rep 0 ^ 2 * y.q.rep 1 * y.v.rep 0 * hh2
  · rw [anticanonicalMap_eq_antiVec2 y h2, barMQuadricLocus_def, mkP5_def,
      TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2) isHomogeneous_barMQuadrics,
      eval_barMQuadrics_iff]
    refine ⟨?_, ?_, by simp [antiVec2]; ring, ?_, ?_⟩
    · simp [antiVec2]
      linear_combination y.t.rep 1 * y.q.rep 1 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 * hh2
    · simp [antiVec2]
      linear_combination y.t.rep 1 * y.q.rep 1 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 1 * hh2
    · simp [antiVec2]
      linear_combination y.t.rep 1 * y.q.rep 1 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 * hh2
    · simp [antiVec2]
      linear_combination y.t.rep 1 * y.q.rep 1 * (y.q.rep 0 - y.q.rep 1) ^ 2 * y.v.rep 0 * hh2
  · rw [anticanonicalMap_eq_antiVec3 y h3, barMQuadricLocus_def, mkP5_def,
      TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 2) isHomogeneous_barMQuadrics,
      eval_barMQuadrics_iff]
    refine ⟨?_, by simp [antiVec3]; ring, ?_, ?_, ?_⟩
    · simp [antiVec3]
      linear_combination y.t.rep 1 * y.q.rep 0 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 * hh1
    · simp [antiVec3]
      linear_combination -y.t.rep 1 * y.q.rep 0 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 1 * hh1
    · simp [antiVec3]
      linear_combination y.t.rep 1 * y.q.rep 0 * (y.q.rep 0 - y.q.rep 1) ^ 2 * y.u.rep 0 * hh1
    · simp [antiVec3]
      linear_combination -y.t.rep 1 * y.q.rep 0 ^ 2 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 * hh1

private theorem mkP1_rep_coords {p : P1Point} {v : Fin 2 → ℂ} {hv : v ≠ 0} (h : p = mkP1 v hv) :
    ∃ c : ℂ, c ≠ 0 ∧ p.rep 0 = c * v 0 ∧ p.rep 1 = c * v 1 := by
  obtain ⟨c, hc, hrep⟩ := mkP1_eq_mkP1_iff.mp
    (show mkP1 p.rep p.rep_ne_zero = mkP1 v hv from by rw [mkP1_def, p.mk_rep]; exact h)
  exact ⟨c, hc, by simpa using congrFun hrep 0, by simpa using congrFun hrep 1⟩

private theorem anticanonicalMap_eq_of_antiVec0_rep {y : BlowupMTilde}
    {t q u : Fin 2 → ℂ} {ht : t ≠ 0} {hq : q ≠ 0} {hu : u ≠ 0}
    (hyt : y.t = mkP1 t ht) (hyq : y.q = mkP1 q hq) (hyu : y.u = mkP1 u hu)
    {v : Fin 6 → ℂ} (hv : v ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (hvec : ![t 0 * q 0 * q 1 * u 0, t 1 * q 1 ^ 2 * u 0, t 1 * q 0 * q 1 * u 0,
      t 1 * q 0 ^ 2 * u 0, t 1 * q 1 ^ 2 * u 1, t 1 * q 0 * q 1 * u 1] = k • v) :
    anticanonicalMap y = mkP5 v hv := by
  obtain ⟨ct, hct, h0t, h1t⟩ := mkP1_rep_coords hyt
  obtain ⟨cq, hcq, h0q, h1q⟩ := mkP1_rep_coords hyq
  obtain ⟨cu, hcu, h0u, h1u⟩ := mkP1_rep_coords hyu
  have hscal : antiVec0 y = (ct * cq ^ 2 * cu * k) • v := by
    funext i; have hvi := congrFun hvec i
    fin_cases i <;> simp [antiVec0] at hvi ⊢ <;>
      simp only [h0t, h1t, h0q, h1q, h0u, h1u] <;> linear_combination ct * cq ^ 2 * cu * hvi
  have hc : ct * cq ^ 2 * cu * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hct (pow_ne_zero 2 hcq)) hcu) hk
  rw [anticanonicalMap_eq_antiVec0 y (by rw [hscal]; exact smul_ne_zero hc hv), mkP5_eq_mkP5_iff]
  exact ⟨ct * cq ^ 2 * cu * k, hc, hscal⟩

private theorem anticanonicalMap_eq_of_antiVec1_rep {y : BlowupMTilde}
    {t q w : Fin 2 → ℂ} {ht : t ≠ 0} {hq : q ≠ 0} {hw : w ≠ 0}
    (hyt : y.t = mkP1 t ht) (hyq : y.q = mkP1 q hq) (hyv : y.v = mkP1 w hw)
    {v : Fin 6 → ℂ} (hv : v ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (hvec : ![t 0 * q 0 * q 1 * w 0, t 1 * q 1 ^ 2 * w 0, t 1 * q 0 * q 1 * w 0,
      t 1 * q 0 ^ 2 * w 0, t 1 * q 0 * q 1 * w 1, t 1 * q 0 ^ 2 * w 1] = k • v) :
    anticanonicalMap y = mkP5 v hv := by
  obtain ⟨ct, hct, h0t, h1t⟩ := mkP1_rep_coords hyt
  obtain ⟨cq, hcq, h0q, h1q⟩ := mkP1_rep_coords hyq
  obtain ⟨cv, hcv, h0v, h1v⟩ := mkP1_rep_coords hyv
  have hscal : antiVec1 y = (ct * cq ^ 2 * cv * k) • v := by
    funext i; have hvi := congrFun hvec i
    fin_cases i <;> simp [antiVec1] at hvi ⊢ <;>
      simp only [h0t, h1t, h0q, h1q, h0v, h1v] <;> linear_combination ct * cq ^ 2 * cv * hvi
  have hc : ct * cq ^ 2 * cv * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hct (pow_ne_zero 2 hcq)) hcv) hk
  rw [anticanonicalMap_eq_antiVec1 y (by rw [hscal]; exact smul_ne_zero hc hv), mkP5_eq_mkP5_iff]
  exact ⟨ct * cq ^ 2 * cv * k, hc, hscal⟩

private theorem anticanonicalMap_eq_of_antiVec2_rep {y : BlowupMTilde}
    {t q w : Fin 2 → ℂ} {ht : t ≠ 0} {hq : q ≠ 0} {hw : w ≠ 0}
    (hyt : y.t = mkP1 t ht) (hyq : y.q = mkP1 q hq) (hyv : y.v = mkP1 w hw)
    {v : Fin 6 → ℂ} (hv : v ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (hvec : ![t 0 * q 1 * (q 0 - q 1) * w 0, t 0 * q 1 ^ 2 * w 1,
      t 1 * q 1 * (q 0 - q 1) * w 0, t 1 * q 0 * (q 0 - q 1) * w 0,
      t 1 * q 1 * (q 0 - q 1) * w 1, t 1 * q 0 * (q 0 - q 1) * w 1] = k • v) :
    anticanonicalMap y = mkP5 v hv := by
  obtain ⟨ct, hct, h0t, h1t⟩ := mkP1_rep_coords hyt
  obtain ⟨cq, hcq, h0q, h1q⟩ := mkP1_rep_coords hyq
  obtain ⟨cv, hcv, h0v, h1v⟩ := mkP1_rep_coords hyv
  have hscal : antiVec2 y = (ct * cq ^ 2 * cv * k) • v := by
    funext i; have hvi := congrFun hvec i
    fin_cases i <;> simp [antiVec2] at hvi ⊢ <;>
      simp only [h0t, h1t, h0q, h1q, h0v, h1v] <;> linear_combination ct * cq ^ 2 * cv * hvi
  have hc : ct * cq ^ 2 * cv * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hct (pow_ne_zero 2 hcq)) hcv) hk
  rw [anticanonicalMap_eq_antiVec2 y (by rw [hscal]; exact smul_ne_zero hc hv), mkP5_eq_mkP5_iff]
  exact ⟨ct * cq ^ 2 * cv * k, hc, hscal⟩

private theorem anticanonicalMap_eq_of_antiVec3_rep {y : BlowupMTilde}
    {t q u : Fin 2 → ℂ} {ht : t ≠ 0} {hq : q ≠ 0} {hu : u ≠ 0}
    (hyt : y.t = mkP1 t ht) (hyq : y.q = mkP1 q hq) (hyu : y.u = mkP1 u hu)
    {v : Fin 6 → ℂ} (hv : v ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (hvec : ![t 0 * q 0 * (q 0 - q 1) * u 0, t 1 * q 1 * (q 0 - q 1) * u 0,
      t 1 * q 0 * (q 0 - q 1) * u 0, t 0 * q 0 ^ 2 * u 1,
      t 1 * q 1 * (q 0 - q 1) * u 1, t 1 * q 0 * (q 0 - q 1) * u 1] = k • v) :
    anticanonicalMap y = mkP5 v hv := by
  obtain ⟨ct, hct, h0t, h1t⟩ := mkP1_rep_coords hyt
  obtain ⟨cq, hcq, h0q, h1q⟩ := mkP1_rep_coords hyq
  obtain ⟨cu, hcu, h0u, h1u⟩ := mkP1_rep_coords hyu
  have hscal : antiVec3 y = (ct * cq ^ 2 * cu * k) • v := by
    funext i; have hvi := congrFun hvec i
    fin_cases i <;> simp [antiVec3] at hvi ⊢ <;>
      simp only [h0t, h1t, h0q, h1q, h0u, h1u] <;> linear_combination ct * cq ^ 2 * cu * hvi
  have hc : ct * cq ^ 2 * cu * k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hct (pow_ne_zero 2 hcq)) hcu) hk
  rw [anticanonicalMap_eq_antiVec3 y (by rw [hscal]; exact smul_ne_zero hc hv), mkP5_eq_mkP5_iff]
  exact ⟨ct * cq ^ 2 * cu * k, hc, hscal⟩

private theorem barMQuadricLocus_rep_eqs {P : P5Point} (hP : P ∈ barMQuadricLocus) :
    P.rep 1 * P.rep 3 - P.rep 2 ^ 2 = 0 ∧
    P.rep 1 * P.rep 5 - P.rep 2 * P.rep 4 = 0 ∧
    P.rep 2 * P.rep 5 - P.rep 3 * P.rep 4 = 0 ∧
    P.rep 0 * P.rep 4 + P.rep 1 * P.rep 2 - P.rep 2 ^ 2 = 0 ∧
    P.rep 0 * P.rep 5 + P.rep 2 ^ 2 - P.rep 2 * P.rep 3 = 0 := by
  rw [barMQuadricLocus_def, TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep
    (d := fun _ ↦ 2) isHomogeneous_barMQuadrics, eval_barMQuadrics_iff] at hP
  exact hP

/-- Explicit inverse morphism `M̄ \ {pSing} → M̃` reconstructing `(t, q, u, v) ∈ BlowupMTilde`
from homogeneous coordinates `[Z₀ : … : Z₅] ∈ barMQuadricLocus \ {pSing}`. -/
def barMInv (P : P5Point) (hQ : P ∈ barMQuadricLocus) (_hP : P ≠ pSing) : BlowupMTilde :=
  by
    classical
    let z := P.rep
    have hqs := barMQuadricLocus_rep_eqs hQ
    exact if hz2 : z 2 ≠ 0 then
      if hz0 : z 0 ≠ 0 then
        have hz1 : z 1 ≠ 0 := fun h1 ↦
          hz2 (sq_eq_zero_iff.mp (by linear_combination -hqs.1 + h1 * z 3))
        { t := mkP1 ![z 0, z 2] (Function.ne_iff.mpr ⟨0, hz0⟩)
          q := mkP1 ![z 2, z 1] (Function.ne_iff.mpr ⟨0, hz2⟩)
          u := mkP1 ![z 0 * z 1, z 2 * (z 2 - z 1)]
            (Function.ne_iff.mpr ⟨0, mul_ne_zero hz0 hz1⟩)
          v := mkP1 ![z 0, z 2 - z 1] (Function.ne_iff.mpr ⟨0, hz0⟩)
          h1 := by rw [incM1_mk]; simp; ring
          h2 := by rw [incM2_mk]; simp; ring
          h3 := by rw [incABC_mk]; simp; ring }
      else
        { t := p1Zero
          q := p1One
          u := mkP1 ![z 2, z 4] (Function.ne_iff.mpr ⟨0, hz2⟩)
          v := mkP1 ![z 2, z 4] (Function.ne_iff.mpr ⟨0, hz2⟩)
          h1 := by rw [p1Zero_def, p1One_def, incM1_mk]; simp
          h2 := by rw [p1Zero_def, p1One_def, incM2_mk]; simp
          h3 := by rw [p1One_def, incABC_mk]; simp }
    else if hz0 : z 0 ≠ 0 then
      if hz1 : z 1 ≠ 0 then
        { t := p1Inf
          q := p1Zero
          u := p1Inf
          v := mkP1 ![-z 0, z 1] (Function.ne_iff.mpr ⟨1, hz1⟩)
          h1 := by rw [p1Inf_def, p1Zero_def, incM1_mk]; simp
          h2 := by rw [p1Inf_def, p1Zero_def, incM2_mk]; simp
          h3 := by rw [p1Inf_def, p1Zero_def, incABC_mk]; simp }
      else
        { t := p1Inf
          q := p1Inf
          u := mkP1 ![z 0, z 3] (Function.ne_iff.mpr ⟨0, hz0⟩)
          v := p1Inf
          h1 := by rw [p1Inf_def, incM1_mk]; simp
          h2 := by rw [p1Inf_def, incM2_mk]; simp
          h3 := by rw [p1Inf_def, incABC_mk]; simp }
    else if hz1 : z 1 ≠ 0 then
      { t := mkP1 ![z 1, -z 4] (Function.ne_iff.mpr ⟨0, hz1⟩)
        q := p1Zero
        u := mkP1 ![z 1, z 4] (Function.ne_iff.mpr ⟨0, hz1⟩)
        v := p1Zero
        h1 := by rw [p1Zero_def, incM1_mk]; simp; ring
        h2 := by rw [p1Zero_def, incM2_mk]; simp
        h3 := by rw [p1Zero_def, incABC_mk]; simp }
    else if hz3 : z 3 ≠ 0 then
      { t := mkP1 ![z 3, z 5] (Function.ne_iff.mpr ⟨0, hz3⟩)
        q := p1Inf
        u := p1Zero
        v := mkP1 ![z 3, z 5] (Function.ne_iff.mpr ⟨0, hz3⟩)
        h1 := by rw [p1Inf_def, p1Zero_def, incM1_mk]; simp
        h2 := by rw [p1Inf_def, incM2_mk]; simp; ring
        h3 := by rw [p1Inf_def, p1Zero_def, incABC_mk]; simp }
    else
      have h45 : ![z 5, z 4] ≠ 0 := fun h0 ↦
        P.rep_ne_zero (funext fun i ↦ by
          fin_cases i
          · exact not_not.mp hz0
          · exact not_not.mp hz1
          · exact not_not.mp hz2
          · exact not_not.mp hz3
          · exact congrFun h0 1
          · exact congrFun h0 0)
      { t := p1Zero
        q := mkP1 ![z 5, z 4] h45
        u := p1Zero
        v := p1Zero
        h1 := by rw [p1Zero_def, incM1_mk]; simp
        h2 := by rw [p1Zero_def, incM2_mk]; simp
        h3 := by rw [p1Zero_def, incABC_mk]; simp }

/-- Right-inverse property: `Φ(barMInv P) = P` on `barMQuadricLocus \ {pSing}`. -/
theorem anticanonicalMap_barMInv (P : P5Point) (hQ : P ∈ barMQuadricLocus) (hP : P ≠ pSing) :
    anticanonicalMap (barMInv P hQ hP) = P := by
  classical
  have hmkP : mkP5 P.rep P.rep_ne_zero = P := by rw [mkP5_def]; exact P.mk_rep
  obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := barMQuadricLocus_rep_eqs hQ
  conv_rhs => rw [← hmkP]
  unfold barMInv; dsimp only
  split_ifs with hz2 hz0 hz0 hz1 hz1 hz3
  · have hz1' : P.rep 1 ≠ 0 :=
      fun h1 ↦ hz2 (sq_eq_zero_iff.mp (by linear_combination -hq0 + h1 * P.rep 3))
    refine anticanonicalMap_eq_of_antiVec0_rep rfl rfl rfl P.rep_ne_zero
      (mul_ne_zero (mul_ne_zero hz0 (pow_ne_zero 2 hz1')) hz2) (funext fun i ↦ ?_)
    fin_cases i <;> simp
    · ring
    · ring
    · ring
    · linear_combination -P.rep 0 * P.rep 1 * P.rep 2 * hq0
    · linear_combination -P.rep 1 ^ 2 * P.rep 2 * hq3
    · linear_combination -P.rep 1 * P.rep 2 ^ 2 * hq0 - P.rep 1 ^ 2 * P.rep 2 * hq4
  · push Not at hz0
    have h12 : P.rep 1 = P.rep 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hq3 - hz0 * P.rep 4)).resolve_left hz2)
    have h32 : P.rep 3 = P.rep 2 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hq4 - hz0 * P.rep 5)).resolve_left
        hz2)).symm
    have h54 : P.rep 5 = P.rep 4 := by
      rw [h12] at hq1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hq1)).resolve_left hz2)
    refine anticanonicalMap_eq_of_antiVec0_rep p1Zero_def p1One_def rfl P.rep_ne_zero one_ne_zero
      (funext fun i ↦ by fin_cases i <;> simp [hz0, h12, h32, h54])
  · push Not at hz2
    have hz4 : P.rep 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq3 + hz2 * (P.rep 2 - P.rep 1))).resolve_left hz0
    have hz5 : P.rep 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq4 + hz2 * (P.rep 3 - P.rep 2))).resolve_left hz0
    have hz3 : P.rep 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq0 + hz2 * P.rep 2)).resolve_left hz1
    refine anticanonicalMap_eq_of_antiVec2_rep p1Inf_def p1Zero_def rfl P.rep_ne_zero one_ne_zero
      (funext fun i ↦ by fin_cases i <;> simp [hz2, hz3, hz4, hz5])
  · push Not at hz2 hz1
    have hz4 : P.rep 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq3 + hz2 * (P.rep 2 - P.rep 1))).resolve_left hz0
    have hz5 : P.rep 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq4 + hz2 * (P.rep 3 - P.rep 2))).resolve_left hz0
    refine anticanonicalMap_eq_of_antiVec3_rep p1Inf_def p1Inf_def rfl P.rep_ne_zero one_ne_zero
      (funext fun i ↦ by fin_cases i <;> simp [hz1, hz2, hz4, hz5])
  · push Not at hz2 hz0
    have hz3 : P.rep 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq0 + hz2 * P.rep 2)).resolve_left hz1
    have hz5 : P.rep 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination hq1 + hz2 * P.rep 4)).resolve_left hz1
    by_cases hz4 : P.rep 4 = 0
    · refine anticanonicalMap_eq_of_antiVec2_rep rfl p1Zero_def p1Zero_def P.rep_ne_zero
        one_ne_zero (funext fun i ↦ by fin_cases i <;> simp [hz0, hz2, hz3, hz4, hz5])
    · refine anticanonicalMap_eq_of_antiVec0_rep rfl p1Zero_def rfl P.rep_ne_zero
        (neg_ne_zero.mpr hz4) (funext fun i ↦ by fin_cases i <;> simp [hz0, hz2, hz3, hz5])
  · push Not at hz2 hz0 hz1
    have hz4 : P.rep 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hq2 + hz2 * P.rep 5)).resolve_left hz3
    by_cases hz5 : P.rep 5 = 0
    · refine anticanonicalMap_eq_of_antiVec3_rep rfl p1Inf_def p1Zero_def P.rep_ne_zero
        one_ne_zero (funext fun i ↦ by fin_cases i <;> simp [hz0, hz1, hz2, hz4, hz5])
    · refine anticanonicalMap_eq_of_antiVec1_rep rfl p1Inf_def rfl P.rep_ne_zero hz5
        (funext fun i ↦ by fin_cases i <;> simp [hz0, hz1, hz2, hz4])
  · push Not at hz2 hz0 hz1 hz3
    by_cases hz4 : P.rep 4 = 0
    · have hz5 : P.rep 5 ≠ 0 := fun hz5 ↦ P.rep_ne_zero (funext fun i ↦ by
        fin_cases i <;> assumption)
      refine anticanonicalMap_eq_of_antiVec1_rep p1Zero_def rfl p1Zero_def P.rep_ne_zero hz5
        (funext fun i ↦ by fin_cases i <;> simp [hz0, hz1, hz2, hz3, hz4, sq])
    · refine anticanonicalMap_eq_of_antiVec0_rep p1Zero_def rfl p1Zero_def P.rep_ne_zero hz4
        (funext fun i ↦ by fin_cases i <;> simp [hz0, hz1, hz2, hz3, sq, mul_comm])

/-- **Quintic del Pezzo quadric characterization:** `BarM` equals the zero locus of the 5
explicit quadrics `barMQuadrics` in `ℙ⁵_ℂ`. -/
theorem BarM_eq_barMQuadricLocus : BarM = barMQuadricLocus := by
  ext P
  constructor
  · rintro ⟨y, rfl⟩; exact anticanonicalMap_mem_barMQuadricLocus y
  · intro hQ
    by_cases hP : P = pSing
    · exact hP ▸ pSing_mem_barM
    · exact ⟨barMInv P hQ hP, anticanonicalMap_barMInv P hQ hP⟩

private theorem p1_eq_mkP1_of_cross {p : P1Point} {a b : ℂ} (hab : ![a, b] ≠ 0)
    (h : p.rep 0 * b = p.rep 1 * a) : p = mkP1 ![a, b] hab := by
  rw [← p.mk_rep, ← mkP1_def, mkP1_eq_iff_cross]; simpa using h

private theorem mkP5_rep_coords {P : P5Point} {v : Fin 6 → ℂ} {hv : v ≠ 0} (h : P = mkP5 v hv) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i : Fin 6, P.rep i = c * v i := by
  obtain ⟨c, hc, hrep⟩ := mkP5_eq_mkP5_iff.mp
    (show mkP5 P.rep P.rep_ne_zero = mkP5 v hv from by rw [mkP5_def, P.mk_rep]; exact h)
  exact ⟨c, hc, fun i ↦ by simpa using congrFun hrep i⟩

/-- Left-inverse property: `barMInv (Φ y) = y` for every `y ∈ BlowupMTilde \ mtAInf`. -/
theorem barMInv_anticanonicalMap (y : BlowupMTilde) (hy : y ∉ mtAInf) :
    barMInv (anticanonicalMap y) (anticanonicalMap_mem_barMQuadricLocus y)
      (fun h ↦ hy ((anticanonicalMap_eq_pSing_iff y).mp h)) = y := by
  classical
  let P := anticanonicalMap y
  have hQ := anticanonicalMap_mem_barMQuadricLocus y
  have hP : P ≠ pSing := fun h ↦ hy ((anticanonicalMap_eq_pSing_iff y).mp h)
  have hh1 : y.t.rep 0 * y.q.rep 1 * y.u.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := y.h1
  have hh2 : y.t.rep 0 * y.q.rep 0 * y.v.rep 1 =
      y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := y.h2
  have hh3 : y.u.rep 0 * y.v.rep 1 * y.q.rep 0 =
      y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := y.h3
  change barMInv P hQ hP = y
  by_cases ht1 : y.t.rep 1 = 0
  · have ht0 : y.t.rep 0 ≠ 0 := p1_rep_zero_ne_zero ht1
    by_cases hq0 : y.q.rep 0 = 0
    · have hq1 : y.q.rep 1 ≠ 0 := p1_rep_other_ne_zero hq0
      rw [ht1, zero_mul, zero_mul] at hh1
      have hu1 : y.u.rep 1 = 0 := (mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)
      have hv1 : y.v.rep 1 ≠ 0 := fun hv1 ↦
        hy ⟨eq_p1Inf_of_rep_one ht1, eq_p1Inf_of_rep_one hu1, eq_p1Inf_of_rep_one hv1⟩
      have h2 : antiVec2 y ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [antiVec2, ht0, hq1, hv1]⟩
      obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec2 y h2)
      have hz1 : P.rep 1 ≠ 0 := by rw [hrep 1]; simp [antiVec2, hc, ht0, hq1, hv1]
      have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec2, ht1]
      have hz4 : P.rep 4 = 0 := by rw [hrep 4]; simp [antiVec2, ht1]
      unfold barMInv; dsimp only
      by_cases hv0 : y.v.rep 0 = 0
      · have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec2, hv0]
        simp only [hz2, hz0, hz1, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
        ext1
        · exact (p1_eq_mkP1_of_cross _ (by simp [ht1, hz4])).symm
        · exact (eq_p1Zero_of_rep_zero hq0).symm
        · exact (p1_eq_mkP1_of_cross _ (by simp [hu1, hz4])).symm
        · exact (eq_p1Zero_of_rep_zero hv0).symm
      · have hz0 : P.rep 0 ≠ 0 := by rw [hrep 0]; simp [antiVec2, hc, ht0, hq0, hq1, hv0]
        simp only [hz2, hz0, hz1, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
        ext1
        · exact (eq_p1Inf_of_rep_one ht1).symm
        · exact (eq_p1Zero_of_rep_zero hq0).symm
        · exact (eq_p1Inf_of_rep_one hu1).symm
        · exact (p1_eq_mkP1_of_cross _ (by
            rw [hrep 0, hrep 1]; simp [antiVec2, hq0]; ring)).symm
    · by_cases hq1 : y.q.rep 1 = 0
      · rw [ht1, zero_mul, zero_mul] at hh2
        have hv1 : y.v.rep 1 = 0 := (mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0)
        have hu1 : y.u.rep 1 ≠ 0 := fun hu1 ↦
          hy ⟨eq_p1Inf_of_rep_one ht1, eq_p1Inf_of_rep_one hu1, eq_p1Inf_of_rep_one hv1⟩
        have h3 : antiVec3 y ≠ 0 := Function.ne_iff.mpr ⟨3, by simp [antiVec3, ht0, hq0, hu1]⟩
        obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec3 y h3)
        have hz1 : P.rep 1 = 0 := by rw [hrep 1]; simp [antiVec3, ht1]
        have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec3, ht1]
        have hz3 : P.rep 3 ≠ 0 := by rw [hrep 3]; simp [antiVec3, hc, ht0, hq0, hu1]
        have hz5 : P.rep 5 = 0 := by rw [hrep 5]; simp [antiVec3, ht1]
        unfold barMInv; dsimp only
        by_cases hu0 : y.u.rep 0 = 0
        · have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec3, hu0]
          simp only [hz2, hz0, hz1, hz3, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
          ext1
          · exact (p1_eq_mkP1_of_cross _ (by simp [ht1, hz5])).symm
          · exact (eq_p1Inf_of_rep_one hq1).symm
          · exact (eq_p1Zero_of_rep_zero hu0).symm
          · exact (p1_eq_mkP1_of_cross _ (by simp [hv1, hz5])).symm
        · have hz0 : P.rep 0 ≠ 0 := by rw [hrep 0]; simp [antiVec3, hc, ht0, hq0, hq1, hu0]
          simp only [hz2, hz0, hz1, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
          ext1
          · exact (eq_p1Inf_of_rep_one ht1).symm
          · exact (eq_p1Inf_of_rep_one hq1).symm
          · exact (p1_eq_mkP1_of_cross _ (by
              rw [hrep 0, hrep 3]; simp [antiVec3, hq1]; ring)).symm
          · exact (eq_p1Inf_of_rep_one hv1).symm
      · exfalso; rw [ht1, zero_mul, zero_mul] at hh1 hh2
        exact hy ⟨eq_p1Inf_of_rep_one ht1,
          eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
          eq_p1Inf_of_rep_one ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))⟩
  · by_cases hq0 : y.q.rep 0 = 0
    · have hq1 : y.q.rep 1 ≠ 0 := p1_rep_other_ne_zero hq0
      rw [hq0, zero_sub, mul_zero, zero_mul] at hh2
      have hv0 : y.v.rep 0 = 0 :=
        (mul_eq_zero.mp hh2.symm).resolve_left (mul_ne_zero ht1 (neg_ne_zero.mpr hq1))
      by_cases hu0 : y.u.rep 0 = 0
      · have hu1 : y.u.rep 1 ≠ 0 := p1_rep_other_ne_zero hu0
        rw [hq0, hu0, mul_zero] at hh1
        have ht0 : y.t.rep 0 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hh1).resolve_right hu1)).resolve_right hq1
        have h0 : antiVec0 y ≠ 0 := Function.ne_iff.mpr ⟨4, by simp [antiVec0, ht1, hq1, hu1]⟩
        obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec0 y h0)
        have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec0, hq0]
        have hz1 : P.rep 1 = 0 := by rw [hrep 1]; simp [antiVec0, hu0]
        have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec0, hq0]
        have hz3 : P.rep 3 = 0 := by rw [hrep 3]; simp [antiVec0, hq0]
        unfold barMInv; dsimp only
        simp only [hz2, hz0, hz1, hz3, ne_eq, not_true_eq_false, ↓reduceDIte]
        ext1
        · exact (eq_p1Zero_of_rep_zero ht0).symm
        · exact (p1_eq_mkP1_of_cross _ (by
            rw [hrep 4, hrep 5]; simp [antiVec0, hq0])).symm
        · exact (eq_p1Zero_of_rep_zero hu0).symm
        · exact (eq_p1Zero_of_rep_zero hv0).symm
      · have h0 : antiVec0 y ≠ 0 := Function.ne_iff.mpr ⟨1, by simp [antiVec0, ht1, hq1, hu0]⟩
        obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec0 y h0)
        have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec0, hq0]
        have hz1 : P.rep 1 ≠ 0 := by rw [hrep 1]; simp [antiVec0, hc, ht1, hq1, hu0]
        have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec0, hq0]
        unfold barMInv; dsimp only
        simp only [hz2, hz0, hz1, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
        ext1
        · exact (p1_eq_mkP1_of_cross _ (by
            rw [hrep 1, hrep 4]; simp [antiVec0]
            rw [hq0, zero_sub] at hh1
            linear_combination -c * y.t.rep 1 * y.q.rep 1 * hh1)).symm
        · exact (eq_p1Zero_of_rep_zero hq0).symm
        · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 1, hrep 4]; simp [antiVec0]; ring)).symm
        · exact (eq_p1Zero_of_rep_zero hv0).symm
    · by_cases hq1 : y.q.rep 1 = 0
      · rw [hq1, sub_zero, mul_zero, zero_mul] at hh1
        have hu0 : y.u.rep 0 = 0 :=
          (mul_eq_zero.mp hh1.symm).resolve_left (mul_ne_zero ht1 hq0)
        by_cases hv0 : y.v.rep 0 = 0
        · have hv1 : y.v.rep 1 ≠ 0 := p1_rep_other_ne_zero hv0
          rw [hq1, hv0, mul_zero] at hh2
          have ht0 : y.t.rep 0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hh2).resolve_right hv1)).resolve_right hq0
          have h1 : antiVec1 y ≠ 0 := Function.ne_iff.mpr ⟨5, by simp [antiVec1, ht1, hq0, hv1]⟩
          obtain ⟨c, -, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec1 y h1)
          have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec1, hq1]
          have hz1 : P.rep 1 = 0 := by rw [hrep 1]; simp [antiVec1, hq1]
          have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec1, hq1]
          have hz3 : P.rep 3 = 0 := by rw [hrep 3]; simp [antiVec1, hv0]
          unfold barMInv; dsimp only
          simp only [hz2, hz0, hz1, hz3, ne_eq, not_true_eq_false, ↓reduceDIte]
          ext1
          · exact (eq_p1Zero_of_rep_zero ht0).symm
          · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 4, hrep 5]; simp [antiVec1, hq1])).symm
          · exact (eq_p1Zero_of_rep_zero hu0).symm
          · exact (eq_p1Zero_of_rep_zero hv0).symm
        · have h1 : antiVec1 y ≠ 0 := Function.ne_iff.mpr ⟨3, by simp [antiVec1, ht1, hq0, hv0]⟩
          obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec1 y h1)
          have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec1, hq1]
          have hz1 : P.rep 1 = 0 := by rw [hrep 1]; simp [antiVec1, hq1]
          have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec1, hq1]
          have hz3 : P.rep 3 ≠ 0 := by rw [hrep 3]; simp [antiVec1, hc, ht1, hq0, hv0]
          unfold barMInv; dsimp only
          simp only [hz2, hz0, hz1, hz3, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
          ext1
          · exact (p1_eq_mkP1_of_cross _ (by
              rw [hrep 3, hrep 5]; simp [antiVec1]
              rw [hq1, sub_zero] at hh2
              linear_combination c * y.t.rep 1 * y.q.rep 0 * hh2)).symm
          · exact (eq_p1Inf_of_rep_one hq1).symm
          · exact (eq_p1Zero_of_rep_zero hu0).symm
          · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 3, hrep 5]; simp [antiVec1]; ring)).symm
      · by_cases hu0 : y.u.rep 0 = 0
        · have hu1 : y.u.rep 1 ≠ 0 := p1_rep_other_ne_zero hu0
          rw [hu0, zero_mul, zero_mul] at hh3
          have hv0 : y.v.rep 0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hh3.symm).resolve_right hq1)).resolve_right hu1
          rw [hu0, mul_zero] at hh1
          have ht0 : y.t.rep 0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hh1).resolve_right hu1)).resolve_right hq1
          have h0 : antiVec0 y ≠ 0 := Function.ne_iff.mpr ⟨4, by simp [antiVec0, ht1, hq1, hu1]⟩
          obtain ⟨c, -, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec0 y h0)
          have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec0, hu0]
          have hz1 : P.rep 1 = 0 := by rw [hrep 1]; simp [antiVec0, hu0]
          have hz2 : P.rep 2 = 0 := by rw [hrep 2]; simp [antiVec0, hu0]
          have hz3 : P.rep 3 = 0 := by rw [hrep 3]; simp [antiVec0, hu0]
          unfold barMInv; dsimp only
          simp only [hz2, hz0, hz1, hz3, ne_eq, not_true_eq_false, ↓reduceDIte]
          ext1
          · exact (eq_p1Zero_of_rep_zero ht0).symm
          · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 4, hrep 5]; simp [antiVec0]; ring)).symm
          · exact (eq_p1Zero_of_rep_zero hu0).symm
          · exact (eq_p1Zero_of_rep_zero hv0).symm
        · have h0 : antiVec0 y ≠ 0 :=
            Function.ne_iff.mpr ⟨2, by simp [antiVec0, ht1, hq0, hq1, hu0]⟩
          obtain ⟨c, hc, hrep⟩ := mkP5_rep_coords (anticanonicalMap_eq_antiVec0 y h0)
          have hz2 : P.rep 2 ≠ 0 := by rw [hrep 2]; simp [antiVec0, hc, ht1, hq0, hq1, hu0]
          unfold barMInv; dsimp only
          by_cases ht0 : y.t.rep 0 = 0
          · have hz0 : P.rep 0 = 0 := by rw [hrep 0]; simp [antiVec0, ht0]
            simp only [hz2, hz0, ne_eq, not_true_eq_false, ↓reduceDIte, not_false_eq_true]
            rw [ht0, zero_mul, zero_mul] at hh1
            have hq01 : y.q.rep 0 = y.q.rep 1 :=
              sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh1.symm).resolve_right
                hu0)).resolve_left ht1)
            ext1
            · exact (eq_p1Zero_of_rep_zero ht0).symm
            · exact (eq_p1One_of_rep_eq hq01).symm
            · exact (p1_eq_mkP1_of_cross _ (by
                rw [hrep 2, hrep 4]; simp [antiVec0, hq01]; ring)).symm
            · exact (p1_eq_mkP1_of_cross _ (by
                have huv : y.u.rep 0 * y.v.rep 1 = y.v.rep 0 * y.u.rep 1 :=
                  mul_right_cancel₀ hq1 (by rw [hq01] at hh3; exact hh3)
                rw [hrep 2, hrep 4]
                dsimp [antiVec0]; rw [hq01]
                linear_combination -c * y.t.rep 1 * y.q.rep 1 ^ 2 * huv)).symm
          · have hz0 : P.rep 0 ≠ 0 := by rw [hrep 0]; simp [antiVec0, hc, ht0, hq0, hq1, hu0]
            simp only [hz2, hz0, ne_eq, not_false_eq_true, ↓reduceDIte]
            ext1
            · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 0, hrep 2]; simp [antiVec0]; ring)).symm
            · exact (p1_eq_mkP1_of_cross _ (by rw [hrep 1, hrep 2]; simp [antiVec0]; ring)).symm
            · exact (p1_eq_mkP1_of_cross _ (by
                rw [hrep 0, hrep 1, hrep 2]; simp [antiVec0]
                linear_combination
                  -c ^ 2 * y.t.rep 1 * y.q.rep 0 * y.q.rep 1 ^ 2 * y.u.rep 0 ^ 2 * hh1)).symm
            · exact (p1_eq_mkP1_of_cross _ (by
                rw [hrep 0, hrep 1, hrep 2]; simp [antiVec0]
                linear_combination -c * y.q.rep 1 * y.u.rep 0 * hh2)).symm

/-- `anticanonicalMap` is injective on `BlowupMTilde \ mtAInf`. -/
theorem anticanonicalMap_injOn_compl_AInf :
    Set.InjOn anticanonicalMap (mtAInfᶜ) := by
  intro y₁ hy₁ y₂ hy₂ heq
  rw [← barMInv_anticanonicalMap y₁ hy₁, ← barMInv_anticanonicalMap y₂ hy₂]
  congr 1

/-- `anticanonicalMap` maps `BlowupMTilde \ mtAInf` bijectively onto `BarM \ {pSing}`. -/
theorem anticanonicalMap_bijOn_compl_AInf :
    Set.BijOn anticanonicalMap (mtAInfᶜ) (BarM \ {pSing}) := by
  refine ⟨?_, anticanonicalMap_injOn_compl_AInf, ?_⟩
  · intro y hy
    exact ⟨⟨y, rfl⟩, fun h ↦ hy ((anticanonicalMap_eq_pSing_iff y).mp h)⟩
  · rintro P ⟨hBar, hne⟩
    have hQ : P ∈ barMQuadricLocus := BarM_eq_barMQuadricLocus ▸ hBar
    have hImg : anticanonicalMap (barMInv P hQ hne) = P := anticanonicalMap_barMInv P hQ hne
    refine ⟨barMInv P hQ hne, ?_, hImg⟩
    intro hA
    exact hne (hImg.symm.trans ((anticanonicalMap_eq_pSing_iff _).mpr hA))

/-- **Theorem 4.6 (`\label{compbasis}`):** Canonical bijection `M̃ / A_∞ ≃ M̄` induced by the
anticanonical contraction `anticanonicalMap : BlowupMTilde → BarM`. -/
def contractAInfQuotientEquivBarM : Quotient contractAInfSetoid ≃ BarM where
  toFun := Quotient.lift (fun y ↦ ⟨anticanonicalMap y, y, rfl⟩) (by
    intro y₁ y₂ h
    rcases h with rfl | ⟨h1, h2⟩
    · rfl
    · exact Subtype.ext (((anticanonicalMap_eq_pSing_iff y₁).mpr h1).trans
        ((anticanonicalMap_eq_pSing_iff y₂).mpr h2).symm))
  invFun P := by
    classical
    exact if hP : P.1 = pSing then
      Quotient.mk contractAInfSetoid
        { t := p1Inf, q := p1One, u := p1Inf, v := p1Inf
          h1 := by rw [p1Inf_def, p1One_def, incM1_mk]; simp
          h2 := by rw [p1Inf_def, p1One_def, incM2_mk]; simp
          h3 := by rw [p1Inf_def, p1One_def, incABC_mk]; simp }
    else
      Quotient.mk contractAInfSetoid (barMInv P.1 (BarM_eq_barMQuadricLocus ▸ P.2) hP)
  left_inv := Quotient.ind fun y ↦ by
    classical
    change (if hP : anticanonicalMap y = pSing then _ else _) = Quotient.mk contractAInfSetoid y
    split_ifs with hP
    · exact Quotient.sound (show contractAInfSetoid.r _ y from
        Or.inr ⟨⟨rfl, rfl, rfl⟩, (anticanonicalMap_eq_pSing_iff y).mp hP⟩)
    · have hy : y ∉ mtAInf := fun h ↦ hP ((anticanonicalMap_eq_pSing_iff y).mpr h)
      exact congrArg (Quotient.mk contractAInfSetoid) (barMInv_anticanonicalMap y hy)
  right_inv P := by
    classical
    dsimp only
    split_ifs with hP
    · simp only [Quotient.lift_mk]
      exact Subtype.ext (((anticanonicalMap_eq_pSing_iff _).mpr ⟨rfl, rfl, rfl⟩).trans hP.symm)
    · simp only [Quotient.lift_mk]
      exact Subtype.ext (anticanonicalMap_barMInv P.1 (BarM_eq_barMQuadricLocus ▸ P.2) hP)

/-- **Theorem 4.6 (`\label{compbasis}`, marked-conics form):** Canonical bijection
`((X \ E_A) ∪ {P₁, P₂}) / (P₁ ~ P₂) ≃ M̄` identifying the compactified moduli space of marked
conics with the anticanonical image `BarM ⊂ ℙ⁵_ℂ`. -/
def markedConicCompactEquivBarM : Quotient p1p2Setoid ≃ BarM :=
  (quotient_p1p2_equiv_contractEA.trans phiTilde_contract_equiv).trans
    contractAInfQuotientEquivBarM

theorem markedConicCompactEquivBarM_def :
    markedConicCompactEquivBarM =
      (quotient_p1p2_equiv_contractEA.trans phiTilde_contract_equiv).trans
        contractAInfQuotientEquivBarM := by rfl


end

end Papers.arxiv_2511_04561
