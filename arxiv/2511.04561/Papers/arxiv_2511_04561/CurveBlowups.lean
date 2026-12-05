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

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Basic
public import Papers.arxiv_2511_04561.BirationalCurvePhi

import all Papers.arxiv_2511_04561.BirationalCurvePhi
import Mathlib.Tactic.LinearCombination

/-!
# Blowup Surfaces `X` and `M̃`, Lemmas 4.4–4.5, and Degree-5 Del Pezzo Lattice (`Section 4.1`)

Formalization of Section 4.1 Part 2 (`\label{subs:compM}`, lines 864–930 of
`main.tex`): the 4-point blowup `X = Bl_{A,L,B,C}(ℙ²)` of `ℙ²_ℂ`
at `A = [1:0:0]`, the tangent direction `L ∈ E_A` along `l = AD`, `B = [0:1:0]`, and
`C = [0:0:1]`; the 3-point blowup `M̃ = Bl_{(0,1),(∞,0),(∞,∞)}(ℙ¹ × ℙ¹)`; Lemma 4.4
(`\label{modC}`) identifying `(X \ E_A) ∪ {P₁, P₂} / (P₁ ~ P₂)` with compactified marked conics
and with the contraction `X / E_A`; Lemma 4.5 (`\label{lemma3}`) constructing the explicit
isomorphism `φ̃ : X ≃ M̃` lifting `φ|_ℂ : ℂ ≃ M` with all 8 boundary-curve correspondences; and
the Picard intersection lattice isomorphism `(Pic X, delPezzoForm 4) ≃ (Pic M̃, picMTildeForm)`
verifying `K_{M̃}² = 5`, `K_{M̃} = -2(Q⁰ + A₀) - B₀¹ - B_∞⁰ + B_∞^∞`, `K_{M̃} · A_∞ = 0`,
`A_∞² = -2`, and the full `8 × 8` boundary intersection matrix.

## Main declarations

- `BlowupX`, `BlowupMTilde`, `embedOpenConic`, `embedOpenCurve`, `phiTilde`,
  `phiTilde_embedOpenConic`
- `curveEA`, `curveEB`, `curveEC`, `curveEL`, `strictAB`, `strictAC`, `strictBC`, `strictAD`
- `mtA0`, `mtAInf`, `mtQ0`, `mtQ1`, `mtQInf`, `mtB01`, `mtBInf0`, `mtBInfInf`
- `pointP1`, `pointP2`, `swapBCGL3`, `swapBCBlowupX`, `pencilConicPoly`, `CompactMarkedConic`,
  `BlowupXSubset`, `blowupXSubset_equiv_compactMarkedConic`, `p1p2Setoid`, `contractEASetoid`,
  `quotient_p1p2_equiv_contractEA`
- `phiTilde_curveEA_eq_mtAInf`, `phiTilde_curveEB_eq_mtQ0`, `phiTilde_curveEC_eq_mtQInf`,
  `phiTilde_curveEL_eq_mtQ1`, `phiTilde_strictBC_eq_mtA0`, `phiTilde_strictAB_eq_mtBInf0`,
  `phiTilde_strictAC_eq_mtBInfInf`, `phiTilde_strictAD_eq_mtB01`,
  `phiTilde_curveEB_ne_mtQInf`, `phiTilde_curveEC_ne_mtQ0`
- `PicX`, `PicMTilde`, `picMTildeForm`, `picMTildeCanonical`, `picXToMTilde`,
  `picMTildeForm_canonical_self`, `picMTildeCanonical_eq_paper_formula`,
  `picMTildeForm_canonical_AInf`, `picMTildeForm_AInf_self`, `picMTildeForm_boundary_matrix`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 4.1 (`\label{subs:compM}`, lines 864–930):
    - Blowup `X` and Lemma 4.4 (`\label{modC}`, lines 864–884): `BlowupX`, `pointP1`, `pointP2`,
      `swapBCGL3`, `swapBCBlowupX`, `CompactMarkedConic`,
      `blowupXSubset_equiv_compactMarkedConic`, `quotient_p1p2_equiv_contractEA`.
    - Blowup `M̃` and Lemma 4.5 (`\label{lemma3}`, lines 886–903): `BlowupMTilde`, `phiTilde`,
      `phiTilde_embedOpenConic`, all 8 boundary-curve image identities.
    - Boundary comparison & canonical class (lines 919–943, 1419–1431): `PicX`, `PicMTilde`,
      `picXToMTilde`, `picMTildeForm_boundary_matrix`, `picMTildeCanonical_eq_paper_formula`.

## Formalization notes

- `main.tex`, Section 4.1, display at lines 924–928: the table prints `E_B ⇝ Q^∞` and
  `E_C ⇝ Q⁰`, contradicting the paper's own computation at line 899 (`φ(E_B) = Q⁰`,
  `φ(E_C) = Q^∞`). Formalized and verified in `phiTilde_curveEB_eq_mtQ0`,
  `phiTilde_curveEC_eq_mtQInf`, `phiTilde_curveEB_ne_mtQInf`, and `phiTilde_curveEC_ne_mtQ0`.
-/

public section

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Multihomogeneous Blowup Incidence Equations -/

/-- Scaling-invariant blowup incidence equation `X₂ a₁ = X₁ a₀` at `A = [1 : 0 : 0]`. -/
def incA (P : P2Point) (eA : P1Point) : Prop :=
  P.rep 2 * eA.rep 1 = P.rep 1 * eA.rep 0

/-- Scaling-invariant blowup incidence equation `X₀ b₁ = X₂ b₀` at `B = [0 : 1 : 0]`. -/
def incB (P : P2Point) (eB : P1Point) : Prop :=
  P.rep 0 * eB.rep 1 = P.rep 2 * eB.rep 0

/-- Scaling-invariant blowup incidence equation `X₀ c₁ = X₁ c₀` at `C = [0 : 0 : 1]`. -/
def incC (P : P2Point) (eC : P1Point) : Prop :=
  P.rep 0 * eC.rep 1 = P.rep 1 * eC.rep 0

/-- Trilinear compatibility `b₀ c₁ a₀ = c₀ b₁ a₁` linking `[X₂:X₁]`, `[X₀:X₂]`, `[X₀:X₁]`. -/
def incABC (eA eB eC : P1Point) : Prop :=
  eB.rep 0 * eC.rep 1 * eA.rep 0 = eC.rep 0 * eB.rep 1 * eA.rep 1

/-- Blowup incidence `t₀ q₁ u₁ = t₁ (q₀ - q₁) u₀` resolving `(t, q) ∈ {(0, 1), (∞, ∞)}`. -/
def incM1 (t q u : P1Point) : Prop :=
  t.rep 0 * q.rep 1 * u.rep 1 = t.rep 1 * (q.rep 0 - q.rep 1) * u.rep 0

/-- Blowup incidence `t₀ q₀ v₁ = t₁ (q₀ - q₁) v₀` resolving `(t, q) ∈ {(0, 1), (∞, 0)}`. -/
def incM2 (t q v : P1Point) : Prop :=
  t.rep 0 * q.rep 0 * v.rep 1 = t.rep 1 * (q.rep 0 - q.rep 1) * v.rep 0

private theorem rep_mkP2 (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP2 v hv).rep = c • v :=
  mkP2_eq_mkP2_iff.mp (by rw [mkP2_def]; exact (mkP2 v hv).mk_rep)

private theorem rep_mkP1 (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

private theorem p1_rep_eq_zero_of_p1Zero (p : P1Point) (h : p = p1Zero) :
    p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  have h0 : p.rep 0 = 0 := by simpa using hmk
  exact ⟨h0, fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)⟩

private theorem p1_rep_eq_zero_of_p1Inf (p : P1Point) (h : p = p1Inf) :
    p.rep 1 = 0 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Inf := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Inf_def, mkP1_eq_iff_cross] at hmk
  have h1 : p.rep 1 = 0 := by simpa using hmk.symm
  exact ⟨h1, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)⟩

private theorem p1_rep_eq_of_p1One (p : P1Point) (h : p = p1One) :
    p.rep 0 = p.rep 1 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1One := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1One_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = p.rep 1 := by simpa using hmk
  exact ⟨heq, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact h0
    · exact heq.symm.trans h0)⟩

private theorem eq_p1Zero_of_rep_zero {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]

private theorem eq_p1Inf_of_rep_one {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

private theorem eq_p1One_of_rep_eq {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

private theorem p1_eq_iff_rep_cross {p q : P1Point} :
    p = q ↔ p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep, ← mkP1_def, ← mkP1_def]
  exact mkP1_eq_iff_cross

private theorem mul_cancel_iff_of_ne_zero {c x y : ℂ} (hc : c ≠ 0) :
    c * x = c * y ↔ x = y := by
  constructor
  · intro h
    have h' : c * (x - y) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc)
  · intro h; linear_combination c * h

@[simp]
theorem incA_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) (a : Fin 2 → ℂ) (ha : a ≠ 0) :
    incA (mkP2 v hv) (mkP1 a ha) ↔ v 2 * a 1 = v 1 * a 0 := by
  obtain ⟨c₁, hc₁, h1⟩ := rep_mkP2 v hv; obtain ⟨c₂, hc₂, h2⟩ := rep_mkP1 a ha
  unfold incA; rw [congrFun h1 1, congrFun h1 2, congrFun h2 0, congrFun h2 1]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := v 2 * a 1) (y := v 1 * a 0) (mul_ne_zero hc₁ hc₂)

@[simp]
theorem incB_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) (b : Fin 2 → ℂ) (hb : b ≠ 0) :
    incB (mkP2 v hv) (mkP1 b hb) ↔ v 0 * b 1 = v 2 * b 0 := by
  obtain ⟨c₁, hc₁, h1⟩ := rep_mkP2 v hv; obtain ⟨c₂, hc₂, h2⟩ := rep_mkP1 b hb
  unfold incB; rw [congrFun h1 0, congrFun h1 2, congrFun h2 0, congrFun h2 1]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := v 0 * b 1) (y := v 2 * b 0) (mul_ne_zero hc₁ hc₂)

@[simp]
theorem incC_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) (c : Fin 2 → ℂ) (hc : c ≠ 0) :
    incC (mkP2 v hv) (mkP1 c hc) ↔ v 0 * c 1 = v 1 * c 0 := by
  obtain ⟨c₁, hc₁, h1⟩ := rep_mkP2 v hv; obtain ⟨c₂, hc₂, h2⟩ := rep_mkP1 c hc
  unfold incC; rw [congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := v 0 * c 1) (y := v 1 * c 0) (mul_ne_zero hc₁ hc₂)

@[simp]
theorem incABC_mk (a b c : Fin 2 → ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    incABC (mkP1 a ha) (mkP1 b hb) (mkP1 c hc) ↔ b 0 * c 1 * a 0 = c 0 * b 1 * a 1 := by
  obtain ⟨k₁, hk₁, h1⟩ := rep_mkP1 a ha; obtain ⟨k₂, hk₂, h2⟩ := rep_mkP1 b hb
  obtain ⟨k₃, hk₃, h3⟩ := rep_mkP1 c hc
  unfold incABC
  rw [congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1, congrFun h3 0, congrFun h3 1]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := b 0 * c 1 * a 0) (y := c 0 * b 1 * a 1)
      (mul_ne_zero (mul_ne_zero hk₁ hk₂) hk₃)

@[simp]
theorem incM1_mk (t q u : Fin 2 → ℂ) (ht : t ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) :
    incM1 (mkP1 t ht) (mkP1 q hq) (mkP1 u hu) ↔
      t 0 * q 1 * u 1 = t 1 * (q 0 - q 1) * u 0 := by
  obtain ⟨k₁, hk₁, h1⟩ := rep_mkP1 t ht; obtain ⟨k₂, hk₂, h2⟩ := rep_mkP1 q hq
  obtain ⟨k₃, hk₃, h3⟩ := rep_mkP1 u hu
  unfold incM1
  rw [congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1, congrFun h3 0, congrFun h3 1]
  have hsub : k₂ * q 0 - k₂ * q 1 = k₂ * (q 0 - q 1) := by ring
  simpa [Pi.smul_apply, smul_eq_mul, hsub, mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := t 0 * q 1 * u 1) (y := t 1 * (q 0 - q 1) * u 0)
      (mul_ne_zero (mul_ne_zero hk₁ hk₂) hk₃)

@[simp]
theorem incM2_mk (t q v : Fin 2 → ℂ) (ht : t ≠ 0) (hq : q ≠ 0) (hv : v ≠ 0) :
    incM2 (mkP1 t ht) (mkP1 q hq) (mkP1 v hv) ↔
      t 0 * q 0 * v 1 = t 1 * (q 0 - q 1) * v 0 := by
  obtain ⟨k₁, hk₁, h1⟩ := rep_mkP1 t ht; obtain ⟨k₂, hk₂, h2⟩ := rep_mkP1 q hq
  obtain ⟨k₃, hk₃, h3⟩ := rep_mkP1 v hv
  unfold incM2
  rw [congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1, congrFun h3 0, congrFun h3 1]
  have hsub : k₂ * q 0 - k₂ * q 1 = k₂ * (q 0 - q 1) := by ring
  simpa [Pi.smul_apply, smul_eq_mul, hsub, mul_assoc, mul_left_comm, mul_comm] using
    mul_cancel_iff_of_ne_zero (x := t 0 * q 0 * v 1) (y := t 1 * (q 0 - q 1) * v 0)
      (mul_ne_zero (mul_ne_zero hk₁ hk₂) hk₃)

/-! ### Blowup Surfaces `X = Bl_{A,L,B,C}(ℙ²)` and `M̃ = Bl_{(0,1),(∞,0),(∞,∞)}(ℙ¹ × ℙ¹)` -/

/-- The 4-point blowup `X = Bl_{A, L, B, C}(ℙ²_ℂ)` (Section 4.1, Figure `\ref{p2blow}`),
realized as the closed algebraic incidence variety inside `ℙ²_ℂ × (ℙ¹_ℂ)⁴` with coordinates
`(P, eA, eB, eC, eL)` where `eA = [X₂ : X₁]`, `eB = [X₀ : X₂]`, `eC = [X₀ : X₁]`, and
`eL = [X₀(X₂ - X₁) : X₁ X₂]` resolves `L = (A, [1 : 1]) ∈ E_A`. -/
@[ext]
structure BlowupX where
  /-- Underlying point `P = [X₀ : X₁ : X₂] ∈ ℙ²_ℂ`. -/
  P : P2Point
  /-- Slope `eA = [X₂ : X₁] ∈ ℙ¹_ℂ` at `A = [1 : 0 : 0]` (`L` corresponds to `[1 : 1]`). -/
  eA : P1Point
  /-- Slope `eB = [X₀ : X₂] ∈ ℙ¹_ℂ` at `B = [0 : 1 : 0]`. -/
  eB : P1Point
  /-- Slope `eC = [X₀ : X₁] ∈ ℙ¹_ℂ` at `C = [0 : 0 : 1]`. -/
  eC : P1Point
  /-- Slope `eL = [X₀(X₂ - X₁) : X₁ X₂] ∈ ℙ¹_ℂ` at `L ∈ E_A`. -/
  eL : P1Point
  /-- Incidence `X₂ eA₁ = X₁ eA₀` of the blowup at `A`. -/
  hA : incA P eA
  /-- Incidence `X₀ eB₁ = X₂ eB₀` of the blowup at `B`. -/
  hB : incB P eB
  /-- Incidence `X₀ eC₁ = X₁ eC₀` of the blowup at `C`. -/
  hC : incC P eC
  /-- Compatibility `eB₀ eC₁ eA₀ = eC₀ eB₁ eA₁`. -/
  hABC : incABC eA eB eC
  /-- First blowup equation at `L`: `eL₀ eA₁ eB₁ = eL₁ (eA₀ - eA₁) eB₀`. -/
  hL1 : incM1 eL eA eB
  /-- Second blowup equation at `L`: `eL₀ eA₀ eC₁ = eL₁ (eA₀ - eA₁) eC₀`. -/
  hL2 : incM2 eL eA eC

/-- The 3-point blowup `M̃ = Bl_{(0,1), (∞,0), (∞,∞)}(ℙ¹_ℂ × ℙ¹_ℂ)` (Section 4.1, Lemma 4.5,
Figure `\ref{p1blow}`), realized inside `(ℙ¹_ℂ)⁴` by coordinates `(t, q, u, v)` where
`u = [t₀ q₁ : t₁(q₀ - q₁)]` resolves `(0, 1)` and `(∞, ∞)`, `v = [t₀ q₀ : t₁(q₀ - q₁)]`
resolves `(0, 1)` and `(∞, 0)`, and `u₀ v₁ q₀ = v₀ u₁ q₁` glues `u = v` along `B₀¹`. -/
@[ext]
structure BlowupMTilde where
  /-- First coordinate `t ∈ ℙ¹_ℂ`. -/
  t : P1Point
  /-- Second coordinate `q ∈ ℙ¹_ℂ`. -/
  q : P1Point
  /-- Blowup coordinate `u = [t₀ q₁ : t₁(q₀ - q₁)]` resolving `B₀¹` and `B_∞^∞`. -/
  u : P1Point
  /-- Blowup coordinate `v = [t₀ q₀ : t₁(q₀ - q₁)]` resolving `B₀¹` and `B_∞⁰`. -/
  v : P1Point
  /-- Incidence `t₀ q₁ u₁ = t₁ (q₀ - q₁) u₀`. -/
  h1 : incM1 t q u
  /-- Incidence `t₀ q₀ v₁ = t₁ (q₀ - q₁) v₀`. -/
  h2 : incM2 t q v
  /-- Compatibility `u₀ v₁ q₀ = v₀ u₁ q₁`. -/
  h3 : incABC q u v

/-- Unique reconstruction of `P ∈ ℙ²_ℂ` from `(q, u, v)` satisfying `incABC q u v`. -/
def recoverP2Point (q u v : P1Point) : P2Point :=
  by
    classical
    exact if h : u.rep 0 = 0 ∧ v.rep 0 = 0 then
      mkP2 ![0, q.rep 1, q.rep 0] (fun h0 ↦ q.rep_ne_zero (funext fun i ↦ by
        fin_cases i
        · exact congrFun h0 2
        · exact congrFun h0 1))
    else
      mkP2 ![u.rep 0 * v.rep 0, u.rep 0 * v.rep 1, u.rep 1 * v.rep 0] (fun h0 ↦ by
        have h00 : u.rep 0 * v.rep 0 = 0 := congrFun h0 0
        have h01 : u.rep 0 * v.rep 1 = 0 := congrFun h0 1
        have h10 : u.rep 1 * v.rep 0 = 0 := congrFun h0 2
        apply h
        constructor
        · by_contra hu0
          have hv0 : v.rep 0 = 0 := (mul_eq_zero.mp h00).resolve_left hu0
          have hv1 : v.rep 1 = 0 := (mul_eq_zero.mp h01).resolve_left hu0
          exact v.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
        · by_contra hv0
          have hu0 : u.rep 0 = 0 := (mul_eq_zero.mp h00).resolve_right hv0
          have hu1 : u.rep 1 = 0 := (mul_eq_zero.mp h10).resolve_right hv0
          exact u.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption))

theorem recoverP2Point_inc {q u v : P1Point} (h3 : incABC q u v) :
    incA (recoverP2Point q u v) q ∧ incB (recoverP2Point q u v) u ∧
      incC (recoverP2Point q u v) v := by
  classical
  have hmkq : mkP1 q.rep q.rep_ne_zero = q := by rw [mkP1_def]; exact q.mk_rep
  have hmku : mkP1 u.rep u.rep_ne_zero = u := by rw [mkP1_def]; exact u.mk_rep
  have hmkv : mkP1 v.rep v.rep_ne_zero = v := by rw [mkP1_def]; exact v.mk_rep
  unfold recoverP2Point
  split_ifs with h
  · refine ⟨?_, ?_, ?_⟩
    · conv_rhs => rw [← hmkq]
      rw [incA_mk]; simp [mul_comm]
    · conv_rhs => rw [← hmku]
      rw [incB_mk]; simp [h.1]
    · conv_rhs => rw [← hmkv]
      rw [incC_mk]; simp [h.2]
  · refine ⟨?_, ?_, ?_⟩
    · conv_rhs => rw [← hmkq]
      rw [incA_mk]; change u.rep 1 * v.rep 0 * q.rep 1 = u.rep 0 * v.rep 1 * q.rep 0
      unfold incABC at h3; linear_combination -h3
    · conv_rhs => rw [← hmku]
      rw [incB_mk]; simp; ring
    · conv_rhs => rw [← hmkv]
      rw [incC_mk]; simp; ring

theorem eq_recoverP2Point_of_inc {P : P2Point} {q u v : P1Point}
    (hA : incA P q) (hB : incB P u) (hC : incC P v) :
    P = recoverP2Point q u v := by
  classical
  unfold incA at hA; unfold incB at hB; unfold incC at hC
  unfold recoverP2Point
  rw [← P.mk_rep, ← mkP2_def]
  split_ifs with h
  · have hu1 : u.rep 1 ≠ 0 := fun hu1 ↦
      u.rep_ne_zero (funext fun i ↦ by
        fin_cases i
        · exact h.1
        · exact hu1)
    have hP0 : P.rep 0 = 0 := (mul_eq_zero.mp (by rw [hB, h.1, mul_zero])).resolve_right hu1
    rw [mkP2_eq_mkP2_iff]
    by_cases hq0 : q.rep 0 = 0
    · have hq1 : q.rep 1 ≠ 0 := fun hq1 ↦
        q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      have hP2 : P.rep 2 = 0 := (mul_eq_zero.mp (by rw [hA, hq0, mul_zero])).resolve_right hq1
      have hP1 : P.rep 1 ≠ 0 := fun hP1 ↦
        P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨P.rep 1 / q.rep 1, div_ne_zero hP1 hq1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hP0, hP2, hq0, div_mul_cancel₀ _ hq1]
    · have hP2 : P.rep 2 ≠ 0 := fun hP2 ↦ by
        rw [hP2, zero_mul] at hA
        have hP1 : P.rep 1 = 0 := (mul_eq_zero.mp hA.symm).resolve_right hq0
        exact P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨P.rep 2 / q.rep 0, div_ne_zero hP2 hq0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [hP0]
      · change P.rep 1 = P.rep 2 / q.rep 0 * q.rep 1
        rw [div_mul_eq_mul_div, hA, mul_div_cancel_right₀ _ hq0]
      · simp [div_mul_cancel₀ _ hq0]
  · rw [mkP2_eq_mkP2_iff]
    by_cases hu0 : u.rep 0 = 0
    · have hv0 : v.rep 0 ≠ 0 := fun hv0 ↦ h ⟨hu0, hv0⟩
      have hu1 : u.rep 1 ≠ 0 := fun hu1 ↦
        u.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      have hP0 : P.rep 0 = 0 := (mul_eq_zero.mp (by rw [hB, hu0, mul_zero])).resolve_right hu1
      have hP1 : P.rep 1 = 0 := (mul_eq_zero.mp (by rw [← hC, hP0, zero_mul])).resolve_right hv0
      have hP2 : P.rep 2 ≠ 0 := fun hP2 ↦
        P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨P.rep 2 / (u.rep 1 * v.rep 0), div_ne_zero hP2 (mul_ne_zero hu1 hv0),
        funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hP0, hP1, hu0, div_mul_cancel₀ _ (mul_ne_zero hu1 hv0)]
    · by_cases hv0 : v.rep 0 = 0
      · have hv1 : v.rep 1 ≠ 0 := fun hv1 ↦
          v.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
        have hP0 : P.rep 0 = 0 := (mul_eq_zero.mp (by rw [hC, hv0, mul_zero])).resolve_right hv1
        have hP2 : P.rep 2 = 0 := (mul_eq_zero.mp (by rw [← hB, hP0, zero_mul])).resolve_right hu0
        have hP1 : P.rep 1 ≠ 0 := fun hP1 ↦
          P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
        refine ⟨P.rep 1 / (u.rep 0 * v.rep 1), div_ne_zero hP1 (mul_ne_zero hu0 hv1),
          funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hP0, hP2, hv0, div_mul_cancel₀ _ (mul_ne_zero hu0 hv1)]
      · have hP0 : P.rep 0 ≠ 0 := fun hP0 ↦ by
          have hP2 : P.rep 2 = 0 := (mul_eq_zero.mp (by rw [← hB, hP0, zero_mul])).resolve_right hu0
          have hP1 : P.rep 1 = 0 := (mul_eq_zero.mp (by rw [← hC, hP0, zero_mul])).resolve_right hv0
          exact P.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
        refine ⟨P.rep 0 / (u.rep 0 * v.rep 0), div_ne_zero hP0 (mul_ne_zero hu0 hv0),
          funext fun i ↦ ?_⟩
        fin_cases i
        · simp [div_mul_cancel₀ _ (mul_ne_zero hu0 hv0)]
        · change P.rep 1 = P.rep 0 / (u.rep 0 * v.rep 0) * (u.rep 0 * v.rep 1)
          have : P.rep 0 / (u.rep 0 * v.rep 0) * (u.rep 0 * v.rep 1) =
              (P.rep 0 * v.rep 1) / v.rep 0 := by field_simp [hu0, hv0]
          rw [this, hC, mul_div_cancel_right₀ _ hv0]
        · change P.rep 2 = P.rep 0 / (u.rep 0 * v.rep 0) * (u.rep 1 * v.rep 0)
          have : P.rep 0 / (u.rep 0 * v.rep 0) * (u.rep 1 * v.rep 0) =
              (P.rep 0 * u.rep 1) / u.rep 0 := by field_simp [hu0, hv0]
          rw [this, hB, mul_div_cancel_right₀ _ hu0]

/-- **Lemma 4.5 (`\label{lemma3}`):** Explicit isomorphism `φ̃ : X ≃ M̃` between the 4-point
blowup `X = Bl_{A,L,B,C}(ℙ²)` and the 3-point blowup `M̃ = Bl_{(0,1),(∞,0),(∞,∞)}(ℙ¹ × ℙ¹)`. -/
def phiTilde : BlowupX ≃ BlowupMTilde where
  toFun x := ⟨x.eL, x.eA, x.eB, x.eC, x.hL1, x.hL2, x.hABC⟩
  invFun y :=
    have hinc := recoverP2Point_inc y.h3
    ⟨recoverP2Point y.q y.u y.v, y.q, y.u, y.v, y.t,
      hinc.1, hinc.2.1, hinc.2.2, y.h3, y.h1, y.h2⟩
  left_inv x := by
    ext1
    · exact (eq_recoverP2Point_of_inc x.hA x.hB x.hC).symm
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv _ := rfl

/-- Canonical embedding of the open conic moduli locus `ℂ` into `BlowupX`. -/
def embedOpenConic (P : OpenModuliConicC) : BlowupX :=
  let v := P.1.rep
  have hv : v ≠ 0 := P.1.rep_ne_zero
  have hmk : mkP2 v hv = P.1 := by rw [mkP2_def]; exact P.1.mk_rep
  have hC : v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 ∧ v 1 ≠ v 2 :=
    (mkP2_mem_openModuliConicC_iff v hv).mp (hmk ▸ P.2)
  have heA : ![v 2, v 1] ≠ 0 := Function.ne_iff.mpr ⟨0, hC.2.2.1⟩
  have heB : ![v 0, v 2] ≠ 0 := Function.ne_iff.mpr ⟨0, hC.1⟩
  have heC : ![v 0, v 1] ≠ 0 := Function.ne_iff.mpr ⟨0, hC.1⟩
  have heL : ![v 0 * (v 2 - v 1), v 1 * v 2] ≠ 0 :=
    Function.ne_iff.mpr ⟨1, mul_ne_zero hC.2.1 hC.2.2.1⟩
  { P := P.1
    eA := mkP1 ![v 2, v 1] heA
    eB := mkP1 ![v 0, v 2] heB
    eC := mkP1 ![v 0, v 1] heC
    eL := mkP1 ![v 0 * (v 2 - v 1), v 1 * v 2] heL
    hA := by rw [← hmk, incA_mk]; simp; ring
    hB := by rw [← hmk, incB_mk]; simp; ring
    hC := by rw [← hmk, incC_mk]; simp; ring
    hABC := by rw [incABC_mk]; simp; ring
    hL1 := by rw [incM1_mk]; simp; ring
    hL2 := by rw [incM2_mk]; simp; ring }

/-- Canonical embedding of the open curve moduli locus `M` into `BlowupMTilde`. -/
def embedOpenCurve (p : OpenModuliCurveM) : BlowupMTilde :=
  let t := p.1.1.rep
  let q := p.1.2.rep
  have ht : t ≠ 0 := p.1.1.rep_ne_zero
  have hq : q ≠ 0 := p.1.2.rep_ne_zero
  have hmkt : mkP1 t ht = p.1.1 := by rw [mkP1_def]; exact p.1.1.mk_rep
  have hmkq : mkP1 q hq = p.1.2 := by rw [mkP1_def]; exact p.1.2.mk_rep
  have hM : t 0 ≠ 0 ∧ t 1 ≠ 0 ∧ q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ q 0 ≠ q 1 :=
    (mkP1_mem_openModuliCurveM_iff t q ht hq).mp (by rw [hmkt, hmkq]; exact p.2)
  have hu : ![t 0 * q 1, t 1 * (q 0 - q 1)] ≠ 0 :=
    Function.ne_iff.mpr ⟨0, mul_ne_zero hM.1 hM.2.2.2.1⟩
  have hv : ![t 0 * q 0, t 1 * (q 0 - q 1)] ≠ 0 :=
    Function.ne_iff.mpr ⟨0, mul_ne_zero hM.1 hM.2.2.1⟩
  { t := p.1.1
    q := p.1.2
    u := mkP1 ![t 0 * q 1, t 1 * (q 0 - q 1)] hu
    v := mkP1 ![t 0 * q 0, t 1 * (q 0 - q 1)] hv
    h1 := by rw [← hmkt, ← hmkq, incM1_mk]; simp; ring
    h2 := by rw [← hmkt, ← hmkq, incM2_mk]; simp; ring
    h3 := by rw [← hmkq, incABC_mk]; simp; ring }

/-- **Lemma 4.5 (`\label{lemma3}`, restriction):** `φ̃ : X ≃ M̃` restricts on the open locus
`ℂ ⊂ X` to the birational isomorphism `φ|_ℂ : ℂ ≃ M` of Lemma 4.3. -/
theorem phiTilde_embedOpenConic (P : OpenModuliConicC) :
    phiTilde (embedOpenConic P) = embedOpenCurve (phiRestrict_iso_M P) := by
  let v := P.1.rep; have hv : v ≠ 0 := P.1.rep_ne_zero
  have hmk : mkP2 v hv = P.1 := by rw [mkP2_def]; exact P.1.mk_rep
  have hC := (mkP2_mem_openModuliConicC_iff v hv).mp (hmk ▸ P.2)
  have hP2 : P.1 ∉ lineAB ∧ P.1 ∉ lineAC ∧ P.1 ∉ lineBC ∧ P.1 ∉ lineAD := by
    simpa [openModuliConicC_def] using P.2
  have hnot : P.1 ∉ ({pointA, pointB, pointC} : Set P2Point) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hP2.1 (h ▸ pointA_mem_lineAB),
      fun h ↦ hP2.2.2.1 (h ▸ pointB_mem_lineBC),
      fun h ↦ hP2.2.2.1 (h ▸ pointC_mem_lineBC)⟩
  have hnot' : mkP2 v hv ∉ ({pointA, pointB, pointC} : Set P2Point) := hmk ▸ hnot
  have hphi : (phiRestrict_iso_M P).1 =
      (mkP1 ![v 0 * (v 2 - v 1), v 1 * v 2]
        (Function.ne_iff.mpr ⟨1, mul_ne_zero hC.2.1 hC.2.2.1⟩),
       mkP1 ![v 2, v 1] (Function.ne_iff.mpr ⟨0, hC.2.2.1⟩)) := by
    have hval : (phiRestrict_iso_M P).1 = phiRatMap P.1 hnot := rfl
    have heq : phiRatMap P.1 hnot = phiRatMap (mkP2 v hv) hnot' := by congr 1; exact hmk.symm
    rw [hval, heq, phiRatMap_mk]; simp [phiHom_def]
  have ht_eq : (phiRestrict_iso_M P).1.1 =
      mkP1 ![v 0 * (v 2 - v 1), v 1 * v 2]
        (Function.ne_iff.mpr ⟨1, mul_ne_zero hC.2.1 hC.2.2.1⟩) := congrArg Prod.fst hphi
  have hq_eq : (phiRestrict_iso_M P).1.2 =
      mkP1 ![v 2, v 1] (Function.ne_iff.mpr ⟨0, hC.2.2.1⟩) := congrArg Prod.snd hphi
  have hmkt : mkP1 (phiRestrict_iso_M P).1.1.rep (phiRestrict_iso_M P).1.1.rep_ne_zero =
      mkP1 ![v 0 * (v 2 - v 1), v 1 * v 2]
        (Function.ne_iff.mpr ⟨1, mul_ne_zero hC.2.1 hC.2.2.1⟩) := by
    rw [mkP1_def, (phiRestrict_iso_M P).1.1.mk_rep]; exact ht_eq
  have hmkq : mkP1 (phiRestrict_iso_M P).1.2.rep (phiRestrict_iso_M P).1.2.rep_ne_zero =
      mkP1 ![v 2, v 1] (Function.ne_iff.mpr ⟨0, hC.2.2.1⟩) := by
    rw [mkP1_def, (phiRestrict_iso_M P).1.2.mk_rep]; exact hq_eq
  obtain ⟨ct, -, htrep⟩ := mkP1_eq_mkP1_iff.mp hmkt
  obtain ⟨cq, -, hqrep⟩ := mkP1_eq_mkP1_iff.mp hmkq
  have ht0 := congrFun htrep 0; have ht1 := congrFun htrep 1
  have hq0 := congrFun hqrep 0; have hq1 := congrFun hqrep 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    at ht0 ht1 hq0 hq1
  ext1
  · exact ht_eq.symm
  · exact hq_eq.symm
  · change mkP1 ![v 0, v 2] _ = mkP1 _ _
    rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht0, ht1, hq0, hq1]; ring
  · change mkP1 ![v 0, v 1] _ = mkP1 _ _
    rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht0, ht1, hq0, hq1]; ring

/-! ### The 8 Boundary Curves in `X` and `M̃` and Lemma 4.5 Correspondences -/

/-- Strict transform `E_A ⊂ X` (the `(-2)`-curve) of the exceptional divisor over `A`. -/
def curveEA : Set BlowupX := {x | x.P = pointA ∧ x.eL = p1Inf}

/-- Exceptional divisor `E_B ⊂ X` over `B = [0 : 1 : 0]`. -/
def curveEB : Set BlowupX := {x | x.P = pointB}

/-- Exceptional divisor `E_C ⊂ X` over `C = [0 : 0 : 1]`. -/
def curveEC : Set BlowupX := {x | x.P = pointC}

/-- Exceptional divisor `E_L ⊂ X` over `L = (A, [1 : 1]) ∈ E_A`. -/
def curveEL : Set BlowupX := {x | x.P = pointA ∧ x.eA = p1One}

/-- Strict transform `l̄_{AB} ⊂ X` of the line `AB = {X₂ = 0}`. -/
def strictAB : Set BlowupX := {x | x.P ∈ lineAB ∧ x.eA = p1Zero ∧ x.eB = p1Inf}

/-- Strict transform `l̄_{AC} ⊂ X` of the line `AC = {X₁ = 0}`. -/
def strictAC : Set BlowupX := {x | x.P ∈ lineAC ∧ x.eA = p1Inf ∧ x.eC = p1Inf}

/-- Strict transform `l̄_{BC} ⊂ X` of the line `BC = {X₀ = 0}`. -/
def strictBC : Set BlowupX := {x | x.P ∈ lineBC ∧ x.eB = p1Zero ∧ x.eC = p1Zero}

/-- Strict transform `l̄_{AD} ⊂ X` of the tangent line `AD = {X₁ = X₂}`. -/
def strictAD : Set BlowupX := {x | x.P ∈ lineAD ∧ x.eA = p1One ∧ x.eL = p1Zero}

/-- Strict transform `A₀ ⊂ M̃` of `{t = 0}`. -/
def mtA0 : Set BlowupMTilde := {y | y.t = p1Zero ∧ y.u = p1Zero ∧ y.v = p1Zero}

/-- Strict transform `A_∞ ⊂ M̃` (the `(-2)`-curve) of `{t = ∞}`. -/
def mtAInf : Set BlowupMTilde := {y | y.t = p1Inf ∧ y.u = p1Inf ∧ y.v = p1Inf}

/-- Strict transform `Q⁰ ⊂ M̃` of `{q = 0}`. -/
def mtQ0 : Set BlowupMTilde := {y | y.q = p1Zero ∧ y.v = p1Zero}

/-- Strict transform `Q¹ ⊂ M̃` of `{q = 1}`. -/
def mtQ1 : Set BlowupMTilde := {y | y.q = p1One ∧ y.u = p1Inf ∧ y.v = p1Inf}

/-- Strict transform `Q^∞ ⊂ M̃` of `{q = ∞}`. -/
def mtQInf : Set BlowupMTilde := {y | y.q = p1Inf ∧ y.u = p1Zero}

/-- Exceptional divisor `B₀¹ ⊂ M̃` over `(t, q) = (0, 1)`. -/
def mtB01 : Set BlowupMTilde := {y | y.t = p1Zero ∧ y.q = p1One}

/-- Exceptional divisor `B_∞⁰ ⊂ M̃` over `(t, q) = (∞, 0)`. -/
def mtBInf0 : Set BlowupMTilde := {y | y.t = p1Inf ∧ y.q = p1Zero}

/-- Exceptional divisor `B_∞^∞ ⊂ M̃` over `(t, q) = (∞, ∞)`. -/
def mtBInfInf : Set BlowupMTilde := {y | y.t = p1Inf ∧ y.q = p1Inf}

private theorem blowupX_eB_eC_of_pointA {x : BlowupX} (hA : x.P = pointA) :
    x.eB = p1Inf ∧ x.eC = p1Inf := by
  have hmk : mkP2 x.P.rep x.P.rep_ne_zero = pointA := by rw [mkP2_def, x.P.mk_rep]; exact hA
  rw [pointA_def] at hmk
  obtain ⟨c, hc, hrep⟩ := mkP2_eq_mkP2_iff.mp hmk
  have h0 : x.P.rep 0 = c := by simpa using congrFun hrep 0
  have h1 : x.P.rep 1 = 0 := by simpa using congrFun hrep 1
  have h2 : x.P.rep 2 = 0 := by simpa using congrFun hrep 2
  have hb := x.hB; unfold incB at hb; rw [h0, h2, zero_mul] at hb
  have hc' := x.hC; unfold incC at hc'; rw [h0, h1, zero_mul] at hc'
  exact ⟨eq_p1Inf_of_rep_one ((mul_eq_zero.mp hb).resolve_left hc),
    eq_p1Inf_of_rep_one ((mul_eq_zero.mp hc').resolve_left hc)⟩

private theorem blowupX_eA_eC_of_pointB {x : BlowupX} (hB : x.P = pointB) :
    x.eA = p1Zero ∧ x.eC = p1Zero := by
  have hmk : mkP2 x.P.rep x.P.rep_ne_zero = pointB := by rw [mkP2_def, x.P.mk_rep]; exact hB
  rw [pointB_def] at hmk
  obtain ⟨c, hc, hrep⟩ := mkP2_eq_mkP2_iff.mp hmk
  have h0 : x.P.rep 0 = 0 := by simpa using congrFun hrep 0
  have h1 : x.P.rep 1 = c := by simpa using congrFun hrep 1
  have h2 : x.P.rep 2 = 0 := by simpa using congrFun hrep 2
  have ha := x.hA; unfold incA at ha; rw [h1, h2, zero_mul] at ha
  have hc' := x.hC; unfold incC at hc'; rw [h0, h1, zero_mul] at hc'
  exact ⟨eq_p1Zero_of_rep_zero ((mul_eq_zero.mp ha.symm).resolve_left hc),
    eq_p1Zero_of_rep_zero ((mul_eq_zero.mp hc'.symm).resolve_left hc)⟩

private theorem blowupX_eA_eB_of_pointC {x : BlowupX} (hC : x.P = pointC) :
    x.eA = p1Inf ∧ x.eB = p1Zero := by
  have hmk : mkP2 x.P.rep x.P.rep_ne_zero = pointC := by rw [mkP2_def, x.P.mk_rep]; exact hC
  rw [pointC_def] at hmk
  obtain ⟨c, hc, hrep⟩ := mkP2_eq_mkP2_iff.mp hmk
  have h0 : x.P.rep 0 = 0 := by simpa using congrFun hrep 0
  have h1 : x.P.rep 1 = 0 := by simpa using congrFun hrep 1
  have h2 : x.P.rep 2 = c := by simpa using congrFun hrep 2
  have ha := x.hA; unfold incA at ha; rw [h1, h2, zero_mul] at ha
  have hb := x.hB; unfold incB at hb; rw [h0, h2, zero_mul] at hb
  exact ⟨eq_p1Inf_of_rep_one ((mul_eq_zero.mp ha).resolve_left hc),
    eq_p1Zero_of_rep_zero ((mul_eq_zero.mp hb.symm).resolve_left hc)⟩

private theorem recoverP2Point_eq_pointA {q u v : P1Point} (hu : u = p1Inf) (hv : v = p1Inf) :
    recoverP2Point q u v = pointA := by
  classical
  obtain ⟨hu1, hu0⟩ := p1_rep_eq_zero_of_p1Inf u hu
  obtain ⟨hv1, hv0⟩ := p1_rep_eq_zero_of_p1Inf v hv
  unfold recoverP2Point
  split_ifs with h
  · exact (hu0 h.1).elim
  · exact mkP2_eq_pointA_of_zero _ (by simp [hv1]) (by simp [hu1])

/-- **Lemma 4.5 (`E_A ↦ A_∞`):** `φ̃` maps the `(-2)`-curve `E_A ⊂ X` onto `A_∞ ⊂ M̃`. -/
theorem phiTilde_curveEA_eq_mtAInf : phiTilde '' curveEA = mtAInf := by
  ext y; constructor
  · rintro ⟨x, ⟨hA, hL⟩, rfl⟩
    obtain ⟨hB, hC⟩ := blowupX_eB_eC_of_pointA hA
    exact ⟨hL, hB, hC⟩
  · rintro ⟨ht, hu, hv⟩
    exact ⟨phiTilde.symm y, ⟨recoverP2Point_eq_pointA hu hv, ht⟩, phiTilde.apply_symm_apply y⟩

/-- **Lemma 4.5 (`E_B ↦ Q⁰`, verifying `main.tex` L899 and refuting the L925–927 swap):**
`φ̃` maps the exceptional divisor `E_B ⊂ X` onto `Q⁰ ⊂ M̃`. -/
theorem phiTilde_curveEB_eq_mtQ0 : phiTilde '' curveEB = mtQ0 := by
  ext y; constructor
  · rintro ⟨x, hB, rfl⟩
    exact blowupX_eA_eC_of_pointB hB
  · rintro ⟨hq, hv⟩
    refine ⟨phiTilde.symm y, ?_, phiTilde.apply_symm_apply y⟩
    classical
    obtain ⟨hq0, hq1⟩ := p1_rep_eq_zero_of_p1Zero y.q hq
    obtain ⟨hv0, hv1⟩ := p1_rep_eq_zero_of_p1Zero y.v hv
    change recoverP2Point y.q y.u y.v = pointB
    unfold recoverP2Point
    split_ifs with h
    · exact mkP2_eq_pointB_of_zero _ rfl (by simp [hq0])
    · exact mkP2_eq_pointB_of_zero _ (by simp [hv0]) (by simp [hv0])

/-- **Lemma 4.5 (`E_C ↦ Q^∞`, verifying `main.tex` L899 and refuting the L925–927 swap):**
`φ̃` maps the exceptional divisor `E_C ⊂ X` onto `Q^∞ ⊂ M̃`. -/
theorem phiTilde_curveEC_eq_mtQInf : phiTilde '' curveEC = mtQInf := by
  ext y; constructor
  · rintro ⟨x, hC, rfl⟩
    exact blowupX_eA_eB_of_pointC hC
  · rintro ⟨hq, hu⟩
    refine ⟨phiTilde.symm y, ?_, phiTilde.apply_symm_apply y⟩
    classical
    obtain ⟨hq1, hq0⟩ := p1_rep_eq_zero_of_p1Inf y.q hq
    obtain ⟨hu0, hu1⟩ := p1_rep_eq_zero_of_p1Zero y.u hu
    change recoverP2Point y.q y.u y.v = pointC
    unfold recoverP2Point
    split_ifs with h
    · exact mkP2_eq_pointC_of_zero _ rfl (by simp [hq1])
    · exact mkP2_eq_pointC_of_zero _ (by simp [hu0]) (by simp [hu0])

/-- **Erratum (`main.tex` L925–927):** `φ̃(E_B) ≠ Q^∞` (the table at L925–927 swaps `Q⁰` and
`Q^∞`). -/
theorem phiTilde_curveEB_ne_mtQInf : phiTilde '' curveEB ≠ mtQInf := by
  rw [phiTilde_curveEB_eq_mtQ0]
  intro h
  let y : BlowupMTilde :=
    { t := p1Zero, q := p1Zero, u := p1Zero, v := p1Zero
      h1 := by rw [p1Zero_def, incM1_mk]; simp
      h2 := by rw [p1Zero_def, incM2_mk]; simp
      h3 := by rw [p1Zero_def, incABC_mk]; simp }
  have hy0 : y ∈ mtQ0 := ⟨rfl, rfl⟩
  have hyInf : y ∈ mtQInf := h ▸ hy0
  exact p1Zero_ne_p1Inf hyInf.1

/-- **Erratum (`main.tex` L925–927):** `φ̃(E_C) ≠ Q⁰`. -/
theorem phiTilde_curveEC_ne_mtQ0 : phiTilde '' curveEC ≠ mtQ0 := by
  rw [phiTilde_curveEC_eq_mtQInf]
  intro h
  let y : BlowupMTilde :=
    { t := p1Zero, q := p1Inf, u := p1Zero, v := p1Zero
      h1 := by rw [p1Zero_def, p1Inf_def, incM1_mk]; simp
      h2 := by rw [p1Zero_def, p1Inf_def, incM2_mk]; simp
      h3 := by rw [p1Zero_def, p1Inf_def, incABC_mk]; simp }
  have hyInf : y ∈ mtQInf := ⟨rfl, rfl⟩
  have hy0 : y ∈ mtQ0 := h ▸ hyInf
  exact p1Zero_ne_p1Inf hy0.1.symm

/-- **Lemma 4.5 (`E_L ↦ Q¹`):** `φ̃` maps `E_L ⊂ X` onto `Q¹ ⊂ M̃`. -/
theorem phiTilde_curveEL_eq_mtQ1 : phiTilde '' curveEL = mtQ1 := by
  ext y; constructor
  · rintro ⟨x, ⟨hA, heA⟩, rfl⟩
    obtain ⟨hB, hC⟩ := blowupX_eB_eC_of_pointA hA
    exact ⟨heA, hB, hC⟩
  · rintro ⟨hq, hu, hv⟩
    exact ⟨phiTilde.symm y, ⟨recoverP2Point_eq_pointA hu hv, hq⟩, phiTilde.apply_symm_apply y⟩

/-- **Lemma 4.5 (`l̄_{BC} ↦ A₀`):** `φ̃` maps `strictBC ⊂ X` onto `A₀ ⊂ M̃`. -/
theorem phiTilde_strictBC_eq_mtA0 : phiTilde '' strictBC = mtA0 := by
  ext y; constructor
  · rintro ⟨x, ⟨-, heB, heC⟩, rfl⟩
    obtain ⟨hb0, hb1⟩ := p1_rep_eq_zero_of_p1Zero x.eB heB
    obtain ⟨hc0, hc1⟩ := p1_rep_eq_zero_of_p1Zero x.eC heC
    have h1 := x.hL1; unfold incM1 at h1; rw [hb0, mul_zero] at h1
    have h2 := x.hL2; unfold incM2 at h2; rw [hc0, mul_zero] at h2
    have hl0 : x.eL.rep 0 = 0 := by
      by_contra hl0
      have ha1 : x.eA.rep 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hb1)).resolve_left hl0
      have ha0 : x.eA.rep 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hc1)).resolve_left hl0
      exact x.eA.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
    exact ⟨eq_p1Zero_of_rep_zero hl0, heB, heC⟩
  · rintro ⟨ht, hu, hv⟩
    refine ⟨phiTilde.symm y, ⟨?_, hu, hv⟩, phiTilde.apply_symm_apply y⟩
    classical
    obtain ⟨hu0, -⟩ := p1_rep_eq_zero_of_p1Zero y.u hu
    obtain ⟨hv0, -⟩ := p1_rep_eq_zero_of_p1Zero y.v hv
    change recoverP2Point y.q y.u y.v ∈ lineBC
    unfold recoverP2Point
    split_ifs with h
    · rw [mkP2_mem_lineBC_iff]; rfl
    · exact (h ⟨hu0, hv0⟩).elim

/-- **Lemma 4.5 (`l̄_{AB} ↦ B_∞⁰`):** `φ̃` maps `strictAB ⊂ X` onto `B_∞⁰ ⊂ M̃`. -/
theorem phiTilde_strictAB_eq_mtBInf0 : phiTilde '' strictAB = mtBInf0 := by
  ext y; constructor
  · rintro ⟨x, ⟨-, heA, heB⟩, rfl⟩
    obtain ⟨ha0, ha1⟩ := p1_rep_eq_zero_of_p1Zero x.eA heA
    obtain ⟨hb1, hb0⟩ := p1_rep_eq_zero_of_p1Inf x.eB heB
    have h1 := x.hL1; unfold incM1 at h1; rw [ha0, hb1, mul_zero, zero_sub] at h1
    have hl1 : x.eL.rep 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hb0)).resolve_right
        (neg_ne_zero.mpr ha1)
    exact ⟨eq_p1Inf_of_rep_one hl1, heA⟩
  · rintro ⟨ht, hq⟩
    obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf y.t ht
    obtain ⟨hq0, hq1⟩ := p1_rep_eq_zero_of_p1Zero y.q hq
    have h1 := y.h1; unfold incM1 at h1; rw [ht1, zero_mul, zero_mul] at h1
    have hu1 : y.u.rep 1 = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ht0 hq1)
    have hu : y.u = p1Inf := eq_p1Inf_of_rep_one hu1
    obtain ⟨-, hu0⟩ := p1_rep_eq_zero_of_p1Inf y.u hu
    refine ⟨phiTilde.symm y, ⟨?_, hq, hu⟩, phiTilde.apply_symm_apply y⟩
    classical
    change recoverP2Point y.q y.u y.v ∈ lineAB
    unfold recoverP2Point
    split_ifs with h
    · exact (hu0 h.1).elim
    · rw [mkP2_mem_lineAB_iff]; simp [hu1]

/-- **Lemma 4.5 (`l̄_{AC} ↦ B_∞^∞`):** `φ̃` maps `strictAC ⊂ X` onto `B_∞^∞ ⊂ M̃`. -/
theorem phiTilde_strictAC_eq_mtBInfInf : phiTilde '' strictAC = mtBInfInf := by
  ext y; constructor
  · rintro ⟨x, ⟨-, heA, heC⟩, rfl⟩
    obtain ⟨ha1, ha0⟩ := p1_rep_eq_zero_of_p1Inf x.eA heA
    obtain ⟨hc1, hc0⟩ := p1_rep_eq_zero_of_p1Inf x.eC heC
    have h2 := x.hL2; unfold incM2 at h2; rw [ha1, hc1, mul_zero, sub_zero] at h2
    have hl1 : x.eL.rep 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2.symm).resolve_right hc0)).resolve_right ha0
    exact ⟨eq_p1Inf_of_rep_one hl1, heA⟩
  · rintro ⟨ht, hq⟩
    obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf y.t ht
    obtain ⟨hq1, hq0⟩ := p1_rep_eq_zero_of_p1Inf y.q hq
    have h2 := y.h2; unfold incM2 at h2; rw [ht1, zero_mul, zero_mul] at h2
    have hv1 : y.v.rep 1 = 0 := (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ht0 hq0)
    have hv : y.v = p1Inf := eq_p1Inf_of_rep_one hv1
    obtain ⟨-, hv0⟩ := p1_rep_eq_zero_of_p1Inf y.v hv
    refine ⟨phiTilde.symm y, ⟨?_, hq, hv⟩, phiTilde.apply_symm_apply y⟩
    classical
    change recoverP2Point y.q y.u y.v ∈ lineAC
    unfold recoverP2Point
    split_ifs with h
    · exact (hv0 h.2).elim
    · rw [mkP2_mem_lineAC_iff]; simp [hv1]

/-- **Lemma 4.5 (`l̄_{AD} ↦ B₀¹`):** `φ̃` maps `strictAD ⊂ X` onto `B₀¹ ⊂ M̃`. -/
theorem phiTilde_strictAD_eq_mtB01 : phiTilde '' strictAD = mtB01 := by
  ext y; constructor
  · rintro ⟨x, ⟨-, heA, heL⟩, rfl⟩
    exact ⟨heL, heA⟩
  · rintro ⟨ht, hq⟩
    obtain ⟨hq01, hq0⟩ := p1_rep_eq_of_p1One y.q hq
    have h3 := y.h3; unfold incABC at h3; rw [hq01] at h3
    have huv : y.u.rep 0 * y.v.rep 1 = y.v.rep 0 * y.u.rep 1 :=
      mul_right_cancel₀ (hq01 ▸ hq0) h3
    refine ⟨phiTilde.symm y, ⟨?_, hq, ht⟩, phiTilde.apply_symm_apply y⟩
    classical
    change recoverP2Point y.q y.u y.v ∈ lineAD
    unfold recoverP2Point
    split_ifs with h
    · rw [mkP2_mem_lineAD_iff]; simp [hq01]
    · rw [mkP2_mem_lineAD_iff]
      change y.u.rep 0 * y.v.rep 1 = y.u.rep 1 * y.v.rep 0
      linear_combination huv

/-! ### Lemma 4.4 (`\label{modC}`): Marked Conics, `P₁ ~ P₂` Swap, and Contraction of `E_A` -/

/-- Intersection point `P₁ = E_A ∩ l̄_{AB}` inside `BlowupX`. -/
def pointP1 : BlowupX where
  P := pointA
  eA := p1Zero
  eB := p1Inf
  eC := p1Inf
  eL := p1Inf
  hA := by rw [pointA_def, p1Zero_def, incA_mk]; simp
  hB := by rw [pointA_def, p1Inf_def, incB_mk]; simp
  hC := by rw [pointA_def, p1Inf_def, incC_mk]; simp
  hABC := by rw [p1Zero_def, p1Inf_def, incABC_mk]; simp
  hL1 := by rw [p1Zero_def, p1Inf_def, incM1_mk]; simp
  hL2 := by rw [p1Zero_def, p1Inf_def, incM2_mk]; simp

/-- Intersection point `P₂ = E_A ∩ l̄_{AC}` inside `BlowupX`. -/
def pointP2 : BlowupX where
  P := pointA
  eA := p1Inf
  eB := p1Inf
  eC := p1Inf
  eL := p1Inf
  hA := by rw [pointA_def, p1Inf_def, incA_mk]; simp
  hB := by rw [pointA_def, p1Inf_def, incB_mk]; simp
  hC := by rw [pointA_def, p1Inf_def, incC_mk]; simp
  hABC := by rw [p1Inf_def, incABC_mk]; simp
  hL1 := by rw [p1Inf_def, incM1_mk]; simp
  hL2 := by rw [p1Inf_def, incM2_mk]; simp

theorem pointP1_ne_pointP2 : pointP1 ≠ pointP2 := fun h ↦
  p1Zero_ne_p1Inf (congrArg BlowupX.eA h)

theorem curveEA_inter_strictAB : curveEA ∩ strictAB = {pointP1} := by
  ext x; constructor
  · rintro ⟨⟨hA, hL⟩, ⟨-, heA, heB⟩⟩
    obtain ⟨-, heC⟩ := blowupX_eB_eC_of_pointA hA
    exact BlowupX.ext hA heA heB heC hL
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨pointA_mem_lineAB, rfl, rfl⟩⟩

theorem curveEA_inter_strictAC : curveEA ∩ strictAC = {pointP2} := by
  ext x; constructor
  · rintro ⟨⟨hA, hL⟩, ⟨-, heA, heC⟩⟩
    obtain ⟨heB, -⟩ := blowupX_eB_eC_of_pointA hA
    exact BlowupX.ext hA heA heB heC hL
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨pointA_mem_lineAC, rfl, rfl⟩⟩

/-- Pencil conic polynomial `t₀ X₁ X₂ + t₁ (X₀ X₁ - X₀ X₂)` parametrized by `t = [t₀ : t₁] ∈ ℙ¹`.
For `t = [1 : a]` (`a ∈ ℂ*`), this is the smooth conic `conicPoly a`; for `t = ∞`, the blue
singular conic `X₁ X₂ = 0` (`AB ∪ AC`); for `t = 0`, the yellow singular conic `X₀(X₁ - X₂) = 0`
(`BC ∪ AD`). -/
def pencilConicPoly (t : P1Point) : MvPolynomial (Fin 3) ℂ :=
  C (t.rep 0) * (MvPolynomial.X 1 * MvPolynomial.X 2) +
    C (t.rep 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2)

theorem isHomogeneous_pencilConicPoly (t : P1Point) : (pencilConicPoly t).IsHomogeneous 2 := by
  unfold pencilConicPoly
  have h1 : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)
  have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).sub
      ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2))
  have h1' : (C (t.rep 0) * (MvPolynomial.X 1 * MvPolynomial.X 2) :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 3) (t.rep 0)).mul h1
  have h2' : (C (t.rep 1) * (MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.X 0 * MvPolynomial.X 2) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 3) (t.rep 1)).mul h2
  exact h1'.add h2'

/-- Every point `x ∈ BlowupX` lies on the conic `pencilConicPoly x.eL` of the pencil. -/
theorem BlowupX.on_pencilConic (x : BlowupX) :
    x.P ∈ TauCeti.complexProjectiveZeroLocus ![pencilConicPoly x.eL] := by
  rw [← x.P.mk_rep, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![pencilConicPoly x.eL])
    (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_pencilConicPoly x.eL)]
  intro i; fin_cases i
  change eval x.P.rep (pencilConicPoly x.eL) = 0
  simp only [pencilConicPoly, eval_add, eval_mul, eval_C, eval_X, eval_sub]
  have hA := x.hA; unfold incA at hA
  have hB := x.hB; unfold incB at hB
  have hC := x.hC; unfold incC at hC
  have hL1 := x.hL1; unfold incM1 at hL1
  have hL2 := x.hL2; unfold incM2 at hL2
  by_cases hx0 : x.P.rep 0 = 0
  · by_cases hx1 : x.P.rep 1 = 0
    · simp [hx0, hx1]
    · by_cases hx2 : x.P.rep 2 = 0
      · simp [hx0, hx2]
      · have hb0 : x.eB.rep 0 = 0 := (mul_eq_zero.mp (by rw [← hB, hx0, zero_mul])).resolve_left hx2
        have hb1 : x.eB.rep 1 ≠ 0 := fun hb1 ↦
          x.eB.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        have hc0 : x.eC.rep 0 = 0 := (mul_eq_zero.mp (by rw [← hC, hx0, zero_mul])).resolve_left hx1
        have hc1 : x.eC.rep 1 ≠ 0 := fun hc1 ↦
          x.eC.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        rw [hb0, mul_zero] at hL1; rw [hc0, mul_zero] at hL2
        have hl0 : x.eL.rep 0 = 0 := by
          by_contra hl0
          have ha1 : x.eA.rep 1 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hL1).resolve_right hb1)).resolve_left hl0
          have ha0 : x.eA.rep 0 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hL2).resolve_right hc1)).resolve_left hl0
          exact x.eA.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        simp [hx0, hl0]
  · by_cases hx2 : x.P.rep 2 = 0
    · by_cases hx1 : x.P.rep 1 = 0
      · simp [hx1, hx2]
      · have ha0 : x.eA.rep 0 = 0 := (mul_eq_zero.mp (by rw [← hA, hx2, zero_mul])).resolve_left hx1
        have ha1 : x.eA.rep 1 ≠ 0 := fun ha1 ↦
          x.eA.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        have hb1 : x.eB.rep 1 = 0 := (mul_eq_zero.mp (by rw [hB, hx2, zero_mul])).resolve_left hx0
        have hb0 : x.eB.rep 0 ≠ 0 := fun hb0 ↦
          x.eB.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        rw [ha0, hb1, mul_zero, zero_sub] at hL1
        have hl1 : x.eL.rep 1 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hL1.symm).resolve_right hb0)).resolve_right
            (neg_ne_zero.mpr ha1)
        simp [hx2, hl1]
    · by_cases hx1 : x.P.rep 1 = 0
      · have ha1 : x.eA.rep 1 = 0 := (mul_eq_zero.mp (by rw [hA, hx1, zero_mul])).resolve_left hx2
        have ha0 : x.eA.rep 0 ≠ 0 := fun ha0 ↦
          x.eA.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        have hc1 : x.eC.rep 1 = 0 := (mul_eq_zero.mp (by rw [hC, hx1, zero_mul])).resolve_left hx0
        have hc0 : x.eC.rep 0 ≠ 0 := fun hc0 ↦
          x.eC.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        rw [ha1, hc1, mul_zero, sub_zero] at hL2
        have hl1 : x.eL.rep 1 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hL2.symm).resolve_right hc0)).resolve_right ha0
        simp [hx1, hl1]
      · have ha1 : x.eA.rep 1 ≠ 0 := fun ha1 ↦ by
          rw [ha1, mul_zero] at hA
          have ha0 : x.eA.rep 0 = 0 := (mul_eq_zero.mp hA.symm).resolve_left hx1
          exact x.eA.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        have hb0 : x.eB.rep 0 ≠ 0 := fun hb0 ↦ by
          rw [hb0, mul_zero] at hB
          have hb1 : x.eB.rep 1 = 0 := (mul_eq_zero.mp hB).resolve_left hx0
          exact x.eB.rep_ne_zero (funext fun j ↦ by fin_cases j <;> assumption)
        have hmul : (x.eA.rep 1 * x.eB.rep 0) *
            (x.eL.rep 0 * (x.P.rep 1 * x.P.rep 2) +
              x.eL.rep 1 * (x.P.rep 0 * x.P.rep 1 - x.P.rep 0 * x.P.rep 2)) = 0 := by
          linear_combination
            x.P.rep 0 * x.P.rep 1 * hL1 -
            x.P.rep 1 * x.eL.rep 0 * x.eA.rep 1 * hB -
            x.P.rep 0 * x.eL.rep 1 * x.eB.rep 0 * hA
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha1 hb0)

/-- The blue singular conic `pencilConicPoly p1Inf` cuts out `lineAB ∪ lineAC`. -/
theorem pencilConicPoly_p1Inf_zeroLocus :
    TauCeti.complexProjectiveZeroLocus ![pencilConicPoly p1Inf] = lineAB ∪ lineAC := by
  obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf p1Inf rfl
  ext P
  rw [← P.mk_rep, ← mkP2_def, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff
    (p := ![pencilConicPoly p1Inf]) (d := fun _ ↦ 2)
    (fun i ↦ by fin_cases i; exact isHomogeneous_pencilConicPoly p1Inf),
    Set.mem_union, ← mkP2_def, mkP2_mem_lineAB_iff, mkP2_mem_lineAC_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [Matrix.cons_val_zero, pencilConicPoly, ht1, map_zero, zero_mul, add_zero,
      eval_mul, eval_C, eval_X] at h0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht0) with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · intro h i; fin_cases i
    change eval P.rep (pencilConicPoly p1Inf) = 0
    simp only [pencilConicPoly, ht1, map_zero, zero_mul, add_zero, eval_mul, eval_C, eval_X]
    rcases h with h | h <;> simp [h]

/-- Coordinate-swap automorphism `[X₀ : X₁ : X₂] ↦ [X₀ : X₂ : X₁]` in `GL₃(ℂ)` exchanging
the two blue branches `AB ↔ AC` while fixing `A` and the tangent line `l = AD`. -/
def swapBCGL3 : GL3 :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun v ↦ ![v 0, v 2, v 1]
      invFun := fun v ↦ ![v 0, v 2, v 1]
      left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun c v ↦ funext fun i ↦ by fin_cases i <;> simp }

theorem swapBCGL3_apply (v : Fin 3 → ℂ) : swapBCGL3 • v = ![v 0, v 2, v 1] := by rfl

theorem swapBCGL3_fixes_pointA : swapBCGL3 • pointA = pointA := by
  rw [pointA_def, mkP2_def, Projectivization.smul_mk]
  congr 1

theorem swapBCGL3_fixes_lineAD (P : P2Point) (hP : P ∈ lineAD) : swapBCGL3 • P ∈ lineAD := by
  rw [← P.mk_rep, ← mkP2_def] at hP ⊢
  have h12 : P.rep 1 = P.rep 2 := (mkP2_mem_lineAD_iff P.rep P.rep_ne_zero).mp hP
  rw [mkP2_def, Projectivization.smul_mk, ← mkP2_def, mkP2_mem_lineAD_iff]
  simp [swapBCGL3_apply, h12]

theorem swapBCGL3_swaps_BC :
    swapBCGL3 • pointB = pointC ∧ swapBCGL3 • pointC = pointB := by
  constructor <;>
    · rw [pointB_def, pointC_def, mkP2_def, mkP2_def, Projectivization.smul_mk]
      congr 1

theorem swapBCGL3_preserves_blueConic (P : P2Point) :
    P ∈ TauCeti.complexProjectiveZeroLocus ![pencilConicPoly p1Inf] ↔
      swapBCGL3 • P ∈ TauCeti.complexProjectiveZeroLocus ![pencilConicPoly p1Inf] := by
  rw [pencilConicPoly_p1Inf_zeroLocus]
  conv_lhs => rw [← P.mk_rep, ← mkP2_def]
  conv_rhs => rw [← P.mk_rep, Projectivization.smul_mk, ← mkP2_def]
  simp only [Set.mem_union, mkP2_mem_lineAB_iff, mkP2_mem_lineAC_iff, swapBCGL3_apply,
    Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact or_comm

private def swapP1 (p : P1Point) : P1Point :=
  mkP1 ![p.rep 1, p.rep 0] (fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact congrFun h0 1
    · exact congrFun h0 0))

private def negP1 (p : P1Point) : P1Point :=
  mkP1 ![-p.rep 0, p.rep 1] (fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact neg_eq_zero.mp (congrFun h0 0)
    · exact congrFun h0 1))

private theorem swapP1_involutive (p : P1Point) : swapP1 (swapP1 p) = p := by
  unfold swapP1
  obtain ⟨c, -, hrep⟩ := rep_mkP1 ![p.rep 1, p.rep 0] (fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact congrFun h0 1
    · exact congrFun h0 0))
  have h0 := congrFun hrep 0; have h1 := congrFun hrep 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  conv_rhs => rw [← p.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]
  simp [h0, h1]; ring

private theorem negP1_involutive (p : P1Point) : negP1 (negP1 p) = p := by
  unfold negP1
  obtain ⟨c, -, hrep⟩ := rep_mkP1 ![-p.rep 0, p.rep 1] (fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact neg_eq_zero.mp (congrFun h0 0)
    · exact congrFun h0 1))
  have h0 := congrFun hrep 0; have h1 := congrFun hrep 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  conv_rhs => rw [← p.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]
  simp [h0, h1]; ring

private def swapBCBlowupXFun (x : BlowupX) : BlowupX where
  P := swapBCGL3 • x.P
  eA := swapP1 x.eA
  eB := x.eC
  eC := x.eB
  eL := negP1 x.eL
  hA := by
    rw [← x.P.mk_rep, Projectivization.smul_mk, ← mkP2_def, swapP1, incA_mk]
    simp only [swapBCGL3_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact x.hA.symm
  hB := by
    rw [← x.P.mk_rep, Projectivization.smul_mk, ← mkP2_def, ← x.eC.mk_rep, ← mkP1_def, incB_mk]
    exact x.hC
  hC := by
    rw [← x.P.mk_rep, Projectivization.smul_mk, ← mkP2_def, ← x.eB.mk_rep, ← mkP1_def, incC_mk]
    exact x.hB
  hABC := by
    rw [swapP1, ← x.eB.mk_rep, ← x.eC.mk_rep, ← mkP1_def, ← mkP1_def, incABC_mk]
    exact x.hABC.symm
  hL1 := by
    rw [negP1, swapP1, ← x.eC.mk_rep, ← mkP1_def, incM1_mk]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 := x.hL2; unfold incM2 at h2; linear_combination -h2
  hL2 := by
    rw [negP1, swapP1, ← x.eB.mk_rep, ← mkP1_def, incM2_mk]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := x.hL1; unfold incM1 at h1; linear_combination -h1

/-- Involution on `BlowupX` lifting `swapBCGL3` and exchanging `P₁ ↔ P₂`. -/
def swapBCBlowupX : BlowupX ≃ BlowupX where
  toFun := swapBCBlowupXFun
  invFun := swapBCBlowupXFun
  left_inv x := by
    ext1
    · change swapBCGL3 • (swapBCGL3 • x.P) = x.P
      rw [← x.P.mk_rep, Projectivization.smul_mk, Projectivization.smul_mk]
      congr 1; funext i; fin_cases i <;> rfl
    · exact swapP1_involutive x.eA
    · rfl
    · rfl
    · exact negP1_involutive x.eL
  right_inv x := by
    ext1
    · change swapBCGL3 • (swapBCGL3 • x.P) = x.P
      rw [← x.P.mk_rep, Projectivization.smul_mk, Projectivization.smul_mk]
      congr 1; funext i; fin_cases i <;> rfl
    · exact swapP1_involutive x.eA
    · rfl
    · rfl
    · exact negP1_involutive x.eL

theorem swapBCBlowupX_pointP1 : swapBCBlowupX pointP1 = pointP2 := by
  ext1
  · exact swapBCGL3_fixes_pointA
  · change swapP1 p1Zero = p1Inf
    obtain ⟨h0, -⟩ := p1_rep_eq_zero_of_p1Zero p1Zero rfl
    unfold swapP1; conv_rhs => rw [p1Inf_def]
    rw [mkP1_eq_iff_cross]; simp [h0]
  · rfl
  · rfl
  · change negP1 p1Inf = p1Inf
    obtain ⟨h1, -⟩ := p1_rep_eq_zero_of_p1Inf p1Inf rfl
    unfold negP1; conv_rhs => rw [p1Inf_def]
    rw [mkP1_eq_iff_cross]; simp [h1]

theorem swapBCBlowupX_pointP2 : swapBCBlowupX pointP2 = pointP1 := by
  rw [← swapBCBlowupX_pointP1]; exact swapBCBlowupX.left_inv pointP1

/-- The subset `(X \ E_A) ∪ {P₁, P₂} ⊂ X` appearing in Lemma 4.4 (`\label{modC}`). -/
def BlowupXSubset : Set BlowupX :=
  {x | x ∉ curveEA ∨ x = pointP1 ∨ x = pointP2}

/-- Compactified marked conic `(C_t; A, B, C, x, l)` in the pencil `t ∈ ℙ¹` of conics through
`A, B, C` with tangent `l = AD` at `A`, with resolved marking `x ∈ (X \ E_A) ∪ {P₁, P₂}` on the
strict transform of `C_t` (so `x.eL = t`). -/
@[ext]
structure CompactMarkedConic where
  /-- Pencil parameter `t ∈ ℙ¹_ℂ` selecting the conic `pencilConicPoly t`. -/
  conicParam : P1Point
  /-- Resolved marked point on `X = Bl_{A,L,B,C}(ℙ²_ℂ)`. -/
  markedPoint : BlowupX
  /-- The marked point lies on the strict transform of `C_t`. -/
  on_strictTransform : markedPoint.eL = conicParam
  /-- Admissibility: the marked point lies in `(X \ E_A) ∪ {P₁, P₂}`. -/
  mem_admissible : markedPoint ∈ BlowupXSubset

/-- Embedding of smooth marked conics (`MarkedConic`) into `CompactMarkedConic`. -/
def markedConicToCompact : MarkedConic ↪ CompactMarkedConic where
  toFun M :=
    let P := openModuliConicC_equiv_markedConics.symm M
    let x := embedOpenConic P
    { conicParam := x.eL
      markedPoint := x
      on_strictTransform := rfl
      mem_admissible := Or.inl fun hEA ↦
        (by simpa [openModuliConicC_def] using P.2 :
          P.1 ∉ lineAB ∧ P.1 ∉ lineAC ∧ P.1 ∉ lineBC ∧ P.1 ∉ lineAD).1
          (by have hP : P.1 = pointA := hEA.1; exact hP ▸ pointA_mem_lineAB) }
  inj' M₁ M₂ h := by
    have hP : (openModuliConicC_equiv_markedConics.symm M₁).1 =
        (openModuliConicC_equiv_markedConics.symm M₂).1 :=
      congrArg (fun C ↦ C.markedPoint.P) h
    exact openModuliConicC_equiv_markedConics.symm.injective (Subtype.ext hP)

/-- **Lemma 4.4 (`\label{modC}`, Part 1):** Canonical bijection between `(X \ E_A) ∪ {P₁, P₂}`
and `CompactMarkedConic`. -/
def blowupXSubset_equiv_compactMarkedConic : BlowupXSubset ≃ CompactMarkedConic where
  toFun x := ⟨x.1.eL, x.1, rfl, x.2⟩
  invFun C := ⟨C.markedPoint, C.mem_admissible⟩
  left_inv _ := rfl
  right_inv C := CompactMarkedConic.ext C.on_strictTransform rfl

/-- Equivalence relation on `(X \ E_A) ∪ {P₁, P₂}` identifying the isomorphic marked conics
`P₁ ~ P₂` (exchanged by `swapBCBlowupX`). -/
def p1p2Setoid : Setoid BlowupXSubset where
  r x y := x = y ∨ (x.1 = pointP1 ∧ y.1 = pointP2) ∨ (x.1 = pointP2 ∧ y.1 = pointP1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩ | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hy', hz⟩)
        · exact Or.inr (Or.inr ⟨hy', hz⟩)
        · exact Or.inr (Or.inl ⟨hx, hy⟩)
        · exact (pointP1_ne_pointP2 (hy'.symm.trans hy)).elim
        · exact Or.inl (Subtype.ext (hx.trans hz.symm))
        · exact Or.inr (Or.inr ⟨hx, hy⟩)
        · exact Or.inl (Subtype.ext (hx.trans hz.symm))
        · exact (pointP1_ne_pointP2 (hy.symm.trans hy')).elim }

/-- Equivalence relation contracting the `(-2)`-curve `E_A ⊂ X` to a single point. -/
def contractEASetoid : Setoid BlowupX where
  r x y := x = y ∨ (x ∈ curveEA ∧ y ∈ curveEA)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | ⟨hx, hy⟩) <;> tauto
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

/-- Equivalence relation contracting the `(-2)`-curve `A_∞ ⊂ M̃` to a single point. -/
def contractAInfSetoid : Setoid BlowupMTilde where
  r x y := x = y ∨ (x ∈ mtAInf ∧ y ∈ mtAInf)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro x y (rfl | ⟨hx, hy⟩) <;> tauto
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

private theorem pointP1_mem_blowupXSubset : pointP1 ∈ BlowupXSubset := by
  exact Or.inr (Or.inl rfl)

private theorem mem_blowupXSubset_of_not_curveEA {x : BlowupX} (hx : x ∉ curveEA) :
    x ∈ BlowupXSubset := by
  exact Or.inl hx

private theorem quotient_p1p2_toFun_sound (x y : BlowupXSubset) (h : p1p2Setoid.r x y) :
    Quotient.mk contractEASetoid x.1 = Quotient.mk contractEASetoid y.1 := by
  apply Quotient.sound
  rcases h with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hx ▸ ⟨rfl, rfl⟩, hy ▸ ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨hx ▸ ⟨rfl, rfl⟩, hy ▸ ⟨rfl, rfl⟩⟩

private theorem quotient_p1p2_invFun_sound (x y : BlowupX) (h : contractEASetoid.r x y) :
    (by classical
      exact if hx : x ∈ curveEA then
        Quotient.mk p1p2Setoid ⟨pointP1, pointP1_mem_blowupXSubset⟩
      else
        Quotient.mk p1p2Setoid ⟨x, mem_blowupXSubset_of_not_curveEA hx⟩) =
    (by classical
      exact if hy : y ∈ curveEA then
        Quotient.mk p1p2Setoid ⟨pointP1, pointP1_mem_blowupXSubset⟩
      else
        Quotient.mk p1p2Setoid ⟨y, mem_blowupXSubset_of_not_curveEA hy⟩) := by
  classical
  rcases h with rfl | ⟨hx, hy⟩
  · rfl
  · simp [hx, hy]

/-- **Lemma 4.4 (`\label{modC}`, Part 2):** The quotient `((X \ E_A) ∪ {P₁, P₂}) / (P₁ ~ P₂)`
is canonically isomorphic to the contraction `X / E_A` of the `(-2)`-curve `E_A` inside `X`. -/
def quotient_p1p2_equiv_contractEA :
    Quotient p1p2Setoid ≃ Quotient contractEASetoid where
  toFun := Quotient.lift (fun x : BlowupXSubset ↦ Quotient.mk contractEASetoid x.1)
    quotient_p1p2_toFun_sound
  invFun := Quotient.lift (fun x : BlowupX ↦ by
    classical
    exact if hx : x ∈ curveEA then
      Quotient.mk p1p2Setoid ⟨pointP1, pointP1_mem_blowupXSubset⟩
    else
      Quotient.mk p1p2Setoid ⟨x, mem_blowupXSubset_of_not_curveEA hx⟩)
    quotient_p1p2_invFun_sound
  left_inv := Quotient.ind fun x ↦ by
    classical
    simp only [Quotient.lift_mk]
    split_ifs with hx
    · apply Quotient.sound
      rcases x.2 with hnot | h1 | h2
      · exact (hnot hx).elim
      · exact Or.inl (Subtype.ext h1.symm)
      · exact Or.inr (Or.inl ⟨rfl, h2⟩)
    · rfl
  right_inv := Quotient.ind fun x ↦ by
    classical
    simp only [Quotient.lift_mk]
    split_ifs with hx
    · exact Quotient.sound (Or.inr ⟨⟨rfl, rfl⟩, hx⟩)
    · rfl

/-- Descent of `φ̃ : X ≃ M̃` to a bijection `X / E_A ≃ M̃ / A_∞` between the contracted surfaces. -/
def phiTilde_contract_equiv :
    Quotient contractEASetoid ≃ Quotient contractAInfSetoid where
  toFun := Quotient.lift (fun x ↦ Quotient.mk contractAInfSetoid (phiTilde x)) (by
    intro x y h
    apply Quotient.sound
    rcases h with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨phiTilde_curveEA_eq_mtAInf ▸ ⟨x, hx, rfl⟩,
        phiTilde_curveEA_eq_mtAInf ▸ ⟨y, hy, rfl⟩⟩)
  invFun := Quotient.lift (fun y ↦ Quotient.mk contractEASetoid (phiTilde.symm y)) (by
    intro x y h
    apply Quotient.sound
    rcases h with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · have hx' : phiTilde.symm x ∈ curveEA := by
        rw [← phiTilde_curveEA_eq_mtAInf] at hx
        rcases hx with ⟨a, ha, rfl⟩; simpa using ha
      have hy' : phiTilde.symm y ∈ curveEA := by
        rw [← phiTilde_curveEA_eq_mtAInf] at hy
        rcases hy with ⟨b, hb, rfl⟩; simpa using hb
      exact Or.inr ⟨hx', hy'⟩)
  left_inv := Quotient.ind fun x ↦ by simp
  right_inv := Quotient.ind fun y ↦ by simp

/-! ### Picard Lattice, Weak Del Pezzo Degree 5 (`delPezzoForm 4`), and Intersection Matrix -/

/-- Picard lattice `Pic(X) = ℤ × (Fin 4 → ℤ)` in the blowup basis `(H; E_A^{tot}, E_B, E_C, E_L)`
equipped with the canonical Lorentzian form `AlgebraicGeometry.delPezzoForm 4`. -/
abbrev PicX : Type := ℤ × (Fin 4 → ℤ)

/-- Strict transform class `[E_A] = E_A^{tot} - E_L` in `PicX`. -/
def picEA : PicX := delPezzoExceptional 4 0 - delPezzoExceptional 4 3

/-- Exceptional class `[E_B]` in `PicX`. -/
def picEB : PicX := delPezzoExceptional 4 1

/-- Exceptional class `[E_C]` in `PicX`. -/
def picEC : PicX := delPezzoExceptional 4 2

/-- Exceptional class `[E_L]` in `PicX`. -/
def picEL : PicX := delPezzoExceptional 4 3

/-- Strict transform class `[l̄_{BC}] = H - E_B - E_C` in `PicX`. -/
def picStrictBC : PicX := delPezzoHyperplane 4 - delPezzoExceptional 4 1 - delPezzoExceptional 4 2

/-- Strict transform class `[l̄_{AB}] = H - E_A^{tot} - E_B` in `PicX`. -/
def picStrictAB : PicX := delPezzoHyperplane 4 - delPezzoExceptional 4 0 - delPezzoExceptional 4 1

/-- Strict transform class `[l̄_{AC}] = H - E_A^{tot} - E_C` in `PicX`. -/
def picStrictAC : PicX := delPezzoHyperplane 4 - delPezzoExceptional 4 0 - delPezzoExceptional 4 2

/-- Strict transform class `[l̄_{AD}] = H - E_A^{tot} - E_L` in `PicX`. -/
def picStrictAD : PicX := delPezzoHyperplane 4 - delPezzoExceptional 4 0 - delPezzoExceptional 4 3

/-- `[E_A] = E_A^{tot} - E_L` is a `(-2)`-root in `AlgebraicGeometry.delPezzoRootSet 4`. -/
theorem picEA_mem_delPezzoRootSet : picEA ∈ delPezzoRootSet 4 := by
  simp [mem_delPezzoRootSet_iff, isDelPezzoRoot_iff, picEA, delPezzoForm_apply,
    delPezzoExceptional_def, delPezzoCanonical_def, Fin.sum_univ_four]

/-- All seven `(-1)`-curves `E_B, E_C, E_L, l̄_{BC}, l̄_{AB}, l̄_{AC}, l̄_{AD}` belong to
`AlgebraicGeometry.delPezzoMinusOneSet 4`. -/
theorem picX_minusOne_curves_mem :
    picEB ∈ delPezzoMinusOneSet 4 ∧ picEC ∈ delPezzoMinusOneSet 4 ∧
    picEL ∈ delPezzoMinusOneSet 4 ∧ picStrictBC ∈ delPezzoMinusOneSet 4 ∧
    picStrictAB ∈ delPezzoMinusOneSet 4 ∧ picStrictAC ∈ delPezzoMinusOneSet 4 ∧
    picStrictAD ∈ delPezzoMinusOneSet 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [mem_delPezzoMinusOneSet_iff, isDelPezzoMinusOne_iff, picEB, picEC, picEL,
      picStrictBC, picStrictAB, picStrictAC, picStrictAD, delPezzoForm_apply,
      delPezzoHyperplane_def, delPezzoExceptional_def, delPezzoCanonical_def, Fin.sum_univ_four]

/-- Picard lattice `Pic(M̃) = ℤ⁵` in the orthogonal fiber-exceptional basis
`(F_t, F_q, B₀¹, B_∞⁰, B_∞^∞)` where `F_t = A₀ + B₀¹` and `F_q = Q⁰ + B_∞⁰`. -/
abbrev PicMTilde : Type := ℤ × ℤ × ℤ × ℤ × ℤ

/-- Intersection bilinear form on `Pic(M̃)`:
`(a₁, b₁, c₁, d₁, e₁) · (a₂, b₂, c₂, d₂, e₂) = a₁ b₂ + b₁ a₂ - c₁ c₂ - d₁ d₂ - e₁ e₂`. -/
def picMTildeForm : LinearMap.BilinForm ℤ PicMTilde :=
  LinearMap.mk₂ ℤ
    (fun u v ↦ u.1 * v.2.1 + u.2.1 * v.1 -
      u.2.2.1 * v.2.2.1 - u.2.2.2.1 * v.2.2.2.1 - u.2.2.2.2 * v.2.2.2.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp]
theorem picMTildeForm_apply (u v : PicMTilde) :
    picMTildeForm u v = u.1 * v.2.1 + u.2.1 * v.1 -
      u.2.2.1 * v.2.2.1 - u.2.2.2.1 * v.2.2.2.1 - u.2.2.2.2 * v.2.2.2.2 := by rfl

/-- Canonical class `K_{M̃} = -2 F_t - 2 F_q + B₀¹ + B_∞⁰ + B_∞^∞` in `PicMTilde`. -/
def picMTildeCanonical : PicMTilde := (-2, -2, 1, 1, 1)

/-- Class `[A₀] = F_t - B₀¹` in `PicMTilde`. -/
def picMtA0 : PicMTilde := (1, 0, -1, 0, 0)

/-- Class `[A_∞] = F_t - B_∞⁰ - B_∞^∞` in `PicMTilde`. -/
def picMtAInf : PicMTilde := (1, 0, 0, -1, -1)

/-- Class `[Q⁰] = F_q - B_∞⁰` in `PicMTilde`. -/
def picMtQ0 : PicMTilde := (0, 1, 0, -1, 0)

/-- Class `[Q¹] = F_q - B₀¹` in `PicMTilde`. -/
def picMtQ1 : PicMTilde := (0, 1, -1, 0, 0)

/-- Class `[Q^∞] = F_q - B_∞^∞` in `PicMTilde`. -/
def picMtQInf : PicMTilde := (0, 1, 0, 0, -1)

/-- Exceptional class `[B₀¹]` in `PicMTilde`. -/
def picMtB01 : PicMTilde := (0, 0, 1, 0, 0)

/-- Exceptional class `[B_∞⁰]` in `PicMTilde`. -/
def picMtBInf0 : PicMTilde := (0, 0, 0, 1, 0)

/-- Exceptional class `[B_∞^∞]` in `PicMTilde`. -/
def picMtBInfInf : PicMTilde := (0, 0, 0, 0, 1)

/-- Linear equivalences in `Pic(M̃)` (`main.tex` L1423–1424):
`A₀ + B₀¹ = A_∞ + B_∞⁰ + B_∞^∞` and `Q⁰ + B_∞⁰ = Q¹ + B₀¹ = Q^∞ + B_∞^∞`. -/
theorem picMTilde_linear_equivalences :
    picMtA0 + picMtB01 = picMtAInf + picMtBInf0 + picMtBInfInf ∧
    picMtQ0 + picMtBInf0 = picMtQ1 + picMtB01 ∧
    picMtQ1 + picMtB01 = picMtQInf + picMtBInfInf := by
  decide

/-- Explicit `ℤ`-linear equivalence `Pic(X) ≃ₗ[ℤ] Pic(M̃)` induced by `φ̃_*`. -/
def picXToMTildeLinear : PicX ≃ₗ[ℤ] PicMTilde where
  toFun u :=
    (u.1 + u.2 0, 2 * u.1 + u.2 0 + u.2 1 + u.2 2 + u.2 3,
      -u.1 - u.2 0 - u.2 3, -u.1 - u.2 0 - u.2 1, -u.1 - u.2 0 - u.2 2)
  invFun v :=
    (2 * v.1 + v.2.1 + v.2.2.1 + v.2.2.2.1 + v.2.2.2.2,
      ![-v.1 - v.2.1 - v.2.2.1 - v.2.2.2.1 - v.2.2.2.2,
        -v.1 - v.2.2.2.1, -v.1 - v.2.2.2.2, -v.1 - v.2.2.1])
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.mk_add_mk]; refine Prod.ext ?_ ?_
    · ring
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_mk]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ring
  left_inv u := by
    refine Prod.ext (by ring) (funext fun i ↦ ?_)
    fin_cases i <;> simp <;> ring
  right_inv v := by
    refine Prod.ext (by simp; ring)
      (Prod.ext (by simp; ring)
        (Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))))

/-- Lattice isometry `(Pic X, delPezzoForm 4) ≃ (Pic M̃, picMTildeForm)` realizing both `X` and
`M̃` as weak del Pezzo surfaces of degree `5`. -/
def picXToMTilde : (delPezzoForm 4).IsometryEquiv picMTildeForm where
  toLinearEquiv := picXToMTildeLinear
  map_app' u v := by
    simp only [picXToMTildeLinear, picMTildeForm_apply, delPezzoForm_apply, Fin.sum_univ_four]
    ring

@[simp]
theorem picXToMTilde_apply (u : PicX) :
    picXToMTilde u = (u.1 + u.2 0, 2 * u.1 + u.2 0 + u.2 1 + u.2 2 + u.2 3,
      -u.1 - u.2 0 - u.2 3, -u.1 - u.2 0 - u.2 1, -u.1 - u.2 0 - u.2 2) := by rfl

theorem picXToMTilde_canonical : picXToMTilde (delPezzoCanonical 4) = picMTildeCanonical := by
  decide

/-- `picXToMTilde` sends all 8 boundary divisor classes of `X` to the corresponding 8 classes
of `M̃`. -/
theorem picXToMTilde_boundary_classes :
    picXToMTilde picEA = picMtAInf ∧
    picXToMTilde picEB = picMtQ0 ∧
    picXToMTilde picEC = picMtQInf ∧
    picXToMTilde picEL = picMtQ1 ∧
    picXToMTilde picStrictBC = picMtA0 ∧
    picXToMTilde picStrictAB = picMtBInf0 ∧
    picXToMTilde picStrictAC = picMtBInfInf ∧
    picXToMTilde picStrictAD = picMtB01 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [picEA, picEB, picEC, picEL, picStrictBC, picStrictAB, picStrictAC, picStrictAD,
      picMtAInf, picMtQ0, picMtQInf, picMtQ1, picMtA0, picMtBInf0, picMtBInfInf, picMtB01,
      delPezzoHyperplane_def, delPezzoExceptional_def]

/-- Anticanonical degree `K_{M̃}² = 5` (weak del Pezzo surface of degree 5). -/
theorem picMTildeForm_canonical_self :
    picMTildeForm picMTildeCanonical picMTildeCanonical = 5 := by
  have h := picXToMTilde.map_app (delPezzoCanonical 4) (delPezzoCanonical 4)
  rw [picXToMTilde_canonical, delPezzoForm_canonical_self] at h
  norm_num at h; exact h

/-- Exact formula `K_{M̃} = -2(Q⁰ + A₀) - B₀¹ - B_∞⁰ + B_∞^∞` (`main.tex` L936). -/
theorem picMTildeCanonical_eq_paper_formula :
    picMTildeCanonical =
      (-2 : ℤ) • (picMtQ0 + picMtA0) - picMtB01 - picMtBInf0 + picMtBInfInf := by
  decide

/-- `K_{M̃} · A_∞ = 0` (`main.tex` L938). -/
theorem picMTildeForm_canonical_AInf :
    picMTildeForm picMTildeCanonical picMtAInf = 0 := by decide

/-- `A_∞² = -2` (`A_∞` is a smooth `(-2)`-curve). -/
theorem picMTildeForm_AInf_self :
    picMTildeForm picMtAInf picMtAInf = -2 := by decide

/-- Indexed family of the 8 boundary divisor classes of `M̃` in order
`(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)`. -/
def picMtBoundary : Fin 8 → PicMTilde
  | 0 => picMtA0
  | 1 => picMtAInf
  | 2 => picMtQ0
  | 3 => picMtQ1
  | 4 => picMtQInf
  | 5 => picMtB01
  | 6 => picMtBInf0
  | 7 => picMtBInfInf

/-- Expected `8 × 8` intersection matrix of `(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)`. -/
def picMtBoundaryExpected : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  1,  0,  1,  1,  0,  0;
      0, -2,  0,  1,  0,  0,  1,  1;
      1,  0, -1,  0,  0,  0,  1,  0;
      0,  1,  0, -1,  0,  1,  0,  0;
      1,  0,  0,  0, -1,  0,  0,  1;
      1,  0,  0,  1,  0, -1,  0,  0;
      0,  1,  1,  0,  0,  0, -1,  0;
      0,  1,  0,  0,  1,  0,  0, -1]

/-- Complete verification of all 64 pairwise intersection numbers among the 8 boundary curves
`(A₀, A_∞, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞)` in `Pic(M̃)` (matching Figure `\ref{p1blow}`). -/
theorem picMTildeForm_boundary_matrix (i j : Fin 8) :
    picMTildeForm (picMtBoundary i) (picMtBoundary j) = picMtBoundaryExpected i j := by
  fin_cases i <;> fin_cases j <;> decide

end

end Papers.arxiv_2511_04561
