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

public import Papers.arxiv_2511_04561.PVConfluence
public import Papers.arxiv_2511_04561.ThreefoldContraction

import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Okamoto Surface `Bl₈(𝔽₂)`, Okamoto Divisor `Ok^V`, and Moduli Space (`Section 2.3`)

Formalization of Corollary 2.3 (`\label{okmodsp}`, `main.tex` lines 669–715, Figures `F2` and
`Okam`) of Mattia Morbello's paper `arXiv:2511.04561` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Genuine 8-point blow-up `Bl8F2 κ t` of `HirzebruchSurface 2` (`𝔽₂`):**
   two multihomogeneous charts `Bl8F2FinChart` and `Bl8F2InfChart` blowing up `P₀±`, `P_{1,0}±`,
   `P_∞±` and the infinitely near points `P_{1,1}±`, with surjective blow-down `bl8F2Proj`.
2. **Okamoto divisor `okamotoDivisorSet κ t` and `OkamotoModuliSpace κ t`:**
   union of the six strict-transform `(-2)`-curves `s̃_∞`, `F̃₀`, `F̃₁`, `F̃_∞`, `Ẽ_{1,0}⁺`,
   `Ẽ_{1,0}⁻`, and its complement decomposed via `okamotoModuliSpaceEquiv`.
3. **Confluence limit connection map `okamotoConnection`:**
   agrees with `pvOmegaZero` on `openPt` and the six Theorem 2.2 pointwise `Tendsto` limit
   connections on `E₀±, E₁±, E_∞±`, proved injective for generic `κ.IsGeneric` and `t : ℂˣ`.
-/

public section

open Complex Filter Function Matrix Polynomial Topology
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Private `P1Point`, Scaling, and Blow-Up Incidence Helpers -/

private theorem rep_mkP1_ok (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)
private theorem p1_rep_snd_ne_zero {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
private theorem p1_eq_iff_rep_cross {p q : P1Point} :
    p = q ↔ p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep, ← mkP1_def, ← mkP1_def]
  exact mkP1_eq_iff_cross
private theorem eq_p1Zero_of_rep_zero {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]
private theorem p1Zero_rep {p : P1Point} (h : p = p1Zero) : p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk, p1_rep_snd_ne_zero (by simpa using hmk)⟩
private theorem ne_p1Zero_iff_rep_fst_ne_zero {p : P1Point} : p ≠ p1Zero ↔ p.rep 0 ≠ 0 :=
  ⟨fun h h0 ↦ h (eq_p1Zero_of_rep_zero h0), fun h0 h ↦ h0 (p1Zero_rep h).1⟩
private def p1OfSlope (z : ℂ) : P1Point := mkP1 ![1, z] (mkP1_one_w_ne_zero z)
private def p1Slope (p : P1Point) : ℂ := p.rep 1 / p.rep 0
private theorem p1OfSlope_eq_iff (z₁ z₂ : ℂ) : p1OfSlope z₁ = p1OfSlope z₂ ↔ z₁ = z₂ := by
  rw [p1OfSlope, p1OfSlope, mkP1_eq_iff_cross]; simp [eq_comm]
private theorem p1OfSlope_ne_p1Zero (z : ℂ) : p1OfSlope z ≠ p1Zero := by
  rw [ne_eq, p1OfSlope, p1Zero_def, mkP1_eq_iff_cross]; simp
private theorem eq_p1OfSlope_of_ne_p1Zero {p : P1Point} (hp : p ≠ p1Zero) :
    p = p1OfSlope (p1Slope p) := by
  have h0 := ne_p1Zero_iff_rep_fst_ne_zero.mp hp
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]
  rw [p1OfSlope, mkP1_eq_iff_cross, p1Slope]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [h0]
private theorem eq_p1OfSlope_iff_rep_cross {p : P1Point} (z : ℂ) :
    p = p1OfSlope z ↔ p.rep 1 = z * p.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]
  rw [p1OfSlope, mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm, eq_comm]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
private theorem p1OfSlope_rep (z : ℂ) : (p1OfSlope z).rep 1 = z * (p1OfSlope z).rep 0 :=
  (eq_p1OfSlope_iff_rep_cross z).mp rfl
private theorem p1Slope_p1OfSlope (z : ℂ) : p1Slope (p1OfSlope z) = z := by
  rw [p1Slope, p1OfSlope_rep z]
  exact mul_div_cancel_right₀ z (ne_p1Zero_iff_rep_fst_ne_zero.mp (p1OfSlope_ne_p1Zero z))
private theorem p1OfSlope_rep_sub_ne_zero {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    (p1OfSlope z₁).rep 1 - z₂ * (p1OfSlope z₁).rep 0 ≠ 0 := by
  rw [p1OfSlope_rep z₁, ← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hne)
    (ne_p1Zero_iff_rep_fst_ne_zero.mp (p1OfSlope_ne_p1Zero z₁))
private theorem p1_unique_of_cross {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {e₁ e₂ : P1Point}
    (h₁ : a * e₁.rep 1 = b * e₁.rep 0) (h₂ : a * e₂.rep 1 = b * e₂.rep 0) : e₁ = e₂ := by
  rw [p1_eq_iff_rep_cross]
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linear_combination e₁.rep 0 * h₂ - e₂.rep 0 * h₁)
  · exact mul_left_cancel₀ hb (by linear_combination e₁.rep 1 * h₂ - e₂.rep 1 * h₁)
private theorem blowup_unique_of_fst {u s : ℂ} (hu : u ≠ 0) {p₁ p₂ e₁ e₂ : P1Point}
    (hp : p₁ = p₂) (h₁ : u * p₁.rep 0 * e₁.rep 1 = (p₁.rep 1 - s * p₁.rep 0) * e₁.rep 0)
    (h₂ : u * p₂.rep 0 * e₂.rep 1 = (p₂.rep 1 - s * p₂.rep 0) * e₂.rep 0) : e₁ = e₂ := by
  subst hp; by_cases h0 : p₁.rep 0 = 0
  · exact p1_unique_of_cross (Or.inr (by simpa [h0] using p1_rep_snd_ne_zero h0)) h₁ h₂
  · exact p1_unique_of_cross (Or.inl (mul_ne_zero hu h0)) h₁ h₂
private theorem blowup_unique_of_snd {u s : ℂ} {p₁ p₂ e₁ e₂ : P1Point} (hp : p₁ = p₂)
    (hsnd : p₁.rep 1 - s * p₁.rep 0 ≠ 0)
    (h₁ : u * p₁.rep 0 * e₁.rep 1 = (p₁.rep 1 - s * p₁.rep 0) * e₁.rep 0)
    (h₂ : u * p₂.rep 0 * e₂.rep 1 = (p₂.rep 1 - s * p₂.rep 0) * e₂.rep 0) : e₁ = e₂ := by
  subst hp; exact p1_unique_of_cross (Or.inr hsnd) h₁ h₂
private theorem blowup_eq_p1Zero_of_fst_zero {u s : ℂ} (hu : u = 0) {p e : P1Point}
    (hsnd : p.rep 1 - s * p.rep 0 ≠ 0)
    (h : u * p.rep 0 * e.rep 1 = (p.rep 1 - s * p.rep 0) * e.rep 0) : e = p1Zero := by
  rw [hu, zero_mul, zero_mul, zero_eq_mul] at h
  exact eq_p1Zero_of_rep_zero (h.resolve_left hsnd)
private def mkBlowupPt {u : ℂ} (hu : u ≠ 0) (p : P1Point) (s : ℂ) :
    {e : P1Point // u * p.rep 0 * e.rep 1 = (p.rep 1 - s * p.rep 0) * e.rep 0} :=
  have hne : (![u * p.rep 0, p.rep 1 - s * p.rep 0] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by
    by_cases hp0 : p.rep 0 = 0
    · exact p1_rep_snd_ne_zero hp0 (by simpa [hp0] using congrFun h0 1)
    · exact mul_ne_zero hu hp0 (congrFun h0 0)
  ⟨mkP1 ![u * p.rep 0, p.rep 1 - s * p.rep 0] hne, by
    obtain ⟨c, -, hc⟩ := rep_mkP1_ok _ hne; rw [congrFun hc 0, congrFun hc 1]; simp; ring⟩
private theorem scaleP1First_inj {c : ℂ} (hc : c ≠ 0) {p₁ p₂ : P1Point}
    (h : scaleP1First c p₁ = scaleP1First c p₂) : p₁ = p₂ := by
  have hmul := congrArg (scaleP1First c⁻¹) h
  rwa [scaleP1First_mul (inv_ne_zero hc) hc, scaleP1First_mul (inv_ne_zero hc) hc,
    inv_mul_cancel₀ hc, scaleP1First_one, scaleP1First_one] at hmul
private theorem scaleP1First_eq_p1Zero_iff {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First c p = p1Zero ↔ p = p1Zero :=
  ⟨fun h ↦ scaleP1First_inj hc (h.trans (scaleP1First_p1Zero c).symm),
   fun h ↦ h ▸ scaleP1First_p1Zero c⟩
private theorem scaleP1First_sq_inv {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First (c⁻¹ ^ 2) (scaleP1First (c ^ 2) p) = p := by
  rw [scaleP1First_mul (pow_ne_zero 2 (inv_ne_zero hc)) (pow_ne_zero 2 hc),
    ← mul_pow, inv_mul_cancel₀ hc, one_pow, scaleP1First_one]
private theorem scaleP1First_p1OfSlope {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    scaleP1First c (p1OfSlope z) = p1OfSlope (c⁻¹ * z) := by
  have hv : (![c * (p1OfSlope z).rep 0, (p1OfSlope z).rep 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦
    p1OfSlope_ne_p1Zero z (eq_p1Zero_of_rep_zero ((mul_eq_zero.mp (congrFun h0 0)).resolve_left hc))
  rw [scaleP1First_of_ne_zero hc _ hv, eq_p1OfSlope_iff_rep_cross]
  obtain ⟨k, -, hrep⟩ := rep_mkP1_ok _ hv; rw [congrFun hrep 0, congrFun hrep 1]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [p1OfSlope_rep z]; field_simp [hc]

/-! ### 1. Hirzebruch Surface `𝔽₂` and Genuine 8-Point Blow-up `Bl8F2 κ t` -/

/-- Affine chart point `(q, [1 : pHat]) ∈ 𝔽₂` in chart `false` of `HirzebruchSurface 2`. -/
def f2AffinePt (q pHat : ℂ) : HirzebruchSurface 2 :=
  Quotient.mk (hirzebruchSetoid 2) ((false, q), p1OfSlope pHat)
theorem f2AffinePt_def (q pHat : ℂ) : f2AffinePt q pHat =
    Quotient.mk (hirzebruchSetoid 2)
      ((false, q), mkP1 ![1, pHat] (mkP1_one_w_ne_zero pHat)) := by rfl

/-- Infinity chart point `(w, [1 : yInf]) ∈ 𝔽₂` in chart `true` of `HirzebruchSurface 2`. -/
def f2InftyPt (w yInf : ℂ) : HirzebruchSurface 2 :=
  Quotient.mk (hirzebruchSetoid 2) ((true, w), p1OfSlope yInf)
theorem f2InftyPt_def (w yInf : ℂ) : f2InftyPt w yInf =
    Quotient.mk (hirzebruchSetoid 2)
      ((true, w), mkP1 ![1, yInf] (mkP1_one_w_ne_zero yInf)) := by rfl

/-- Overlap gluing on `HirzebruchSurface 2`: `(q, [1 : pHat]) = (q⁻¹, [1 : q^(-2) * pHat])`. -/
theorem f2AffinePt_eq_f2InftyPt {q : ℂ} (hq : q ≠ 0) (pHat : ℂ) :
    f2AffinePt q pHat = f2InftyPt q⁻¹ (q ^ (-2 : ℤ) * pHat) := by
  apply Quotient.sound; refine Or.inr ⟨Bool.false_ne_true, hq, rfl, ?_⟩
  rw [scaleP1First_p1OfSlope (zpow_ne_zero 2 hq)]; simp [_root_.zpow_neg]

/-- Base point `P₀⁺ = (0, [1 : 0]) ∈ 𝔽₂`. -/
def okBaseP0Plus : HirzebruchSurface 2 := f2AffinePt 0 0
/-- Base point `P₀⁻ = (0, [1 : -κ₀]) ∈ 𝔽₂`. -/
def okBaseP0Minus (κ : SpectralData) : HirzebruchSurface 2 := f2AffinePt 0 (-κ.κ₀)
/-- Base point `P_{1,0}⁺ = (1, [1 : 0]) ∈ 𝔽₂`. -/
def okBaseP10Plus : HirzebruchSurface 2 := f2AffinePt 1 0
/-- Base point `P_{1,0}⁻ = (1, [1 : t]) ∈ 𝔽₂`. -/
def okBaseP10Minus (t : ℂˣ) : HirzebruchSurface 2 := f2AffinePt 1 (t : ℂ)
/-- Base point `P_∞⁺ = (w = 0, [1 : β_+]) ∈ 𝔽₂`. -/
def okBasePInfPlus (κ : SpectralData) : HirzebruchSurface 2 := f2InftyPt 0 (inftyBranchPlus κ)
/-- Base point `P_∞⁻ = (w = 0, [1 : β_-]) ∈ 𝔽₂`. -/
def okBasePInfMinus (κ : SpectralData) : HirzebruchSurface 2 := f2InftyPt 0 (inftyBranchMinus κ)
theorem okBaseP0Plus_def : okBaseP0Plus = f2AffinePt 0 0 := by rfl
theorem okBaseP0Minus_def (κ : SpectralData) : okBaseP0Minus κ = f2AffinePt 0 (-κ.κ₀) := by rfl
theorem okBaseP10Plus_def : okBaseP10Plus = f2AffinePt 1 0 := by rfl
theorem okBaseP10Minus_def (t : ℂˣ) : okBaseP10Minus t = f2AffinePt 1 (t : ℂ) := by rfl
theorem okBasePInfPlus_def (κ : SpectralData) :
    okBasePInfPlus κ = f2InftyPt 0 (inftyBranchPlus κ) := by rfl
theorem okBasePInfMinus_def (κ : SpectralData) :
    okBasePInfMinus κ = f2InftyPt 0 (inftyBranchMinus κ) := by rfl

/-- Finite chart (`q ∈ ℂ`, `q ≠ ∞`) of `Bl₈(𝔽₂)` blowing up `P₀±, P_{1,0}±, P_{1,1}±`. -/
@[ext] structure Bl8F2FinChart (κ : SpectralData) (t : ℂˣ) where
  /-- Affine base coordinate `q ∈ ℂ`. -/
  q : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ` in the finite chart of `𝔽₂`. -/
  p : P1Point
  /-- Blow-up coordinate at `P₀⁺ = (0, [1 : 0])`. -/
  e0Plus : P1Point
  /-- Blow-up coordinate at `P₀⁻ = (0, [1 : -κ₀])`. -/
  e0Minus : P1Point
  /-- Blow-up coordinate at `P_{1,0}⁺ = (1, [1 : 0])`. -/
  e10Plus : P1Point
  /-- Second-step blow-up coordinate at `P_{1,1}⁺`. -/
  e11Plus : P1Point
  /-- Blow-up coordinate at `P_{1,0}⁻ = (1, [1 : t])`. -/
  e10Minus : P1Point
  /-- Second-step blow-up coordinate at `P_{1,1}⁻`. -/
  e11Minus : P1Point
  /-- Incidence equation for `P₀⁺`. -/
  inc_0Plus : q * p.rep 0 * e0Plus.rep 1 = p.rep 1 * e0Plus.rep 0
  /-- Incidence equation for `P₀⁻`. -/
  inc_0Minus : q * p.rep 0 * e0Minus.rep 1 = (p.rep 1 + κ.κ₀ * p.rep 0) * e0Minus.rep 0
  /-- Incidence equation for `P_{1,0}⁺`. -/
  inc_10Plus : (q - 1) * p.rep 0 * e10Plus.rep 1 = p.rep 1 * e10Plus.rep 0
  /-- Incidence equation for `P_{1,1}⁺`. -/
  inc_11Plus : (q - 1) * e10Plus.rep 0 * e11Plus.rep 1 = e10Plus.rep 1 * e11Plus.rep 0
  /-- Incidence equation for `P_{1,0}⁻`. -/
  inc_10Minus : (q - 1) * p.rep 0 * e10Minus.rep 1 = (p.rep 1 - (t : ℂ) * p.rep 0) * e10Minus.rep 0
  /-- Incidence equation for `P_{1,1}⁻`. -/
  inc_11Minus :
    (q - 1) * e10Minus.rep 0 * e11Minus.rep 1 =
      (e10Minus.rep 1 - ((t : ℂ) - κ.κ₁) * e10Minus.rep 0) * e11Minus.rep 0

/-- Infinity chart (`w = q⁻¹ ∈ ℂ \ {1}`) of `Bl₈(𝔽₂)` blowing up `P_∞± = (w = 0, [1 : β_±])`. -/
@[ext]
structure Bl8F2InfChart (κ : SpectralData) where
  /-- Coordinate `w = q⁻¹ ∈ ℂ`. -/
  w : ℂ
  /-- Exclusion of `q = 1` (`w ≠ 1`). -/
  hw1 : w ≠ 1
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ` in the infinity chart of `𝔽₂`. -/
  p : P1Point
  /-- Blow-up coordinate at `P_∞⁺`. -/
  eInfPlus : P1Point
  /-- Blow-up coordinate at `P_∞⁻`. -/
  eInfMinus : P1Point
  /-- Incidence equation for `P_∞⁺`. -/
  inc_infPlus :
    w * p.rep 0 * eInfPlus.rep 1 = (p.rep 1 - inftyBranchPlus κ * p.rep 0) * eInfPlus.rep 0
  /-- Incidence equation for `P_∞⁻`. -/
  inc_infMinus :
    w * p.rep 0 * eInfMinus.rep 1 = (p.rep 1 - inftyBranchMinus κ * p.rep 0) * eInfMinus.rep 0

private theorem finChart_e0_unique {κ : SpectralData} {t : ℂˣ} {a₁ a₂ : Bl8F2FinChart κ t}
    (hq : a₁.q = a₂.q) (hp : a₁.p = a₂.p) (hq0 : a₁.q ≠ 0) :
    a₁.e0Plus = a₂.e0Plus ∧ a₁.e0Minus = a₂.e0Minus :=
  ⟨blowup_unique_of_fst (s := 0) hq0 hp (by simpa using a₁.inc_0Plus)
      (by simpa [hq] using a₂.inc_0Plus),
   blowup_unique_of_fst (s := -κ.κ₀) hq0 hp (by simpa [sub_neg_eq_add] using a₁.inc_0Minus)
      (by simpa [hq, sub_neg_eq_add] using a₂.inc_0Minus)⟩
private theorem finChart_e1_unique {κ : SpectralData} {t : ℂˣ} {a₁ a₂ : Bl8F2FinChart κ t}
    (hq : a₁.q = a₂.q) (hp : a₁.p = a₂.p) (hq1 : a₁.q ≠ 1) :
    a₁.e10Plus = a₂.e10Plus ∧ a₁.e11Plus = a₂.e11Plus ∧
    a₁.e10Minus = a₂.e10Minus ∧ a₁.e11Minus = a₂.e11Minus := by
  have hq1' := sub_ne_zero.mpr hq1
  have he10p := blowup_unique_of_fst (s := 0) hq1' hp (by simpa using a₁.inc_10Plus)
    (by simpa [hq] using a₂.inc_10Plus)
  have he10m := blowup_unique_of_fst (s := (t : ℂ)) hq1' hp a₁.inc_10Minus (hq ▸ a₂.inc_10Minus)
  exact ⟨he10p,
    blowup_unique_of_fst (s := 0) hq1' he10p (by simpa using a₁.inc_11Plus)
      (by simpa [hq] using a₂.inc_11Plus),
    he10m,
    blowup_unique_of_fst (s := (t : ℂ) - κ.κ₁) hq1' he10m a₁.inc_11Minus (hq ▸ a₂.inc_11Minus)⟩

/-- On the overlap `q ∉ {0, 1}`, all six blow-up coordinates of `Bl8F2FinChart` are uniquely
determined by `(q, p)`. -/
theorem bl8F2FinChart_eq_of_ne_zero_one {κ : SpectralData} {t : ℂˣ}
    {a₁ a₂ : Bl8F2FinChart κ t} (hq : a₁.q = a₂.q) (hp : a₁.p = a₂.p)
    (hq0 : a₁.q ≠ 0) (hq1 : a₁.q ≠ 1) : a₁ = a₂ := by
  obtain ⟨h1, h2⟩ := finChart_e0_unique hq hp hq0
  obtain ⟨h3, h4, h5, h6⟩ := finChart_e1_unique hq hp hq1
  exact Bl8F2FinChart.ext hq hp h1 h2 h3 h4 h5 h6

/-- On the overlap `w ≠ 0`, both blow-up coordinates of `Bl8F2InfChart` are uniquely determined
by `(w, p)`. -/
theorem bl8F2InfChart_eq_of_ne_zero {κ : SpectralData} {b₁ b₂ : Bl8F2InfChart κ}
    (hw : b₁.w = b₂.w) (hp : b₁.p = b₂.p) (hw0 : b₁.w ≠ 0) : b₁ = b₂ :=
  Bl8F2InfChart.ext hw hp
    (blowup_unique_of_fst (s := inftyBranchPlus κ) hw0 hp b₁.inc_infPlus (hw ▸ b₂.inc_infPlus))
    (blowup_unique_of_fst (s := inftyBranchMinus κ) hw0 hp b₁.inc_infMinus (hw ▸ b₂.inc_infMinus))

private def mkFinOfNeZeroOne (κ : SpectralData) (t : ℂˣ) {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (p : P1Point) : Bl8F2FinChart κ t :=
  let hq1' := sub_ne_zero.mpr hq1
  let e0p := mkBlowupPt hq0 p 0; let e0m := mkBlowupPt hq0 p (-κ.κ₀)
  let e10p := mkBlowupPt hq1' p 0; let e11p := mkBlowupPt hq1' e10p.1 0
  let e10m := mkBlowupPt hq1' p (t : ℂ); let e11m := mkBlowupPt hq1' e10m.1 ((t : ℂ) - κ.κ₁)
  ⟨q, p, e0p.1, e0m.1, e10p.1, e11p.1, e10m.1, e11m.1,
    by simpa using e0p.2, by simpa [sub_neg_eq_add] using e0m.2, by simpa using e10p.2,
    by simpa using e11p.2, e10m.2, e11m.2⟩
private def mkInfOfNeZero (κ : SpectralData) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (p : P1Point) :
    Bl8F2InfChart κ :=
  let eip := mkBlowupPt hw0 p (inftyBranchPlus κ)
  let eim := mkBlowupPt hw0 p (inftyBranchMinus κ)
  ⟨w, hw1, p, eip.1, eim.1, eip.2, eim.2⟩

/-- Gluing equivalence relation on `Bl8F2FinChart κ t ⊕ Bl8F2InfChart κ` along `q ∉ {0, 1}`,
lifting the `𝔽₂` transition `w = q⁻¹`, `p' = scaleP1First (q ^ 2) p`. -/
def bl8F2Setoid (κ : SpectralData) (t : ℂˣ) :
    Setoid (Bl8F2FinChart κ t ⊕ Bl8F2InfChart κ) where
  r x y := match x, y with
    | .inl a, .inl a' => a = a'
    | .inr b, .inr b' => b = b'
    | .inl a, .inr b | .inr b, .inl a =>
      a.q ≠ 0 ∧ a.q ≠ 1 ∧ b.w = a.q⁻¹ ∧ b.p = scaleP1First (a.q ^ 2) a.p
  iseqv :=
    { refl := fun x ↦ by cases x <;> rfl
      symm := fun {x y} h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃
        · exact h₁.trans h₂
        · subst h₁; exact h₂
        · rcases h₁ with ⟨hq0, hq1, hw1, hp1⟩; rcases h₂ with ⟨_, _, hw2, hp2⟩
          have hqeq : a₁.q = a₃.q := inv_inj.mp (hw1.symm.trans hw2)
          exact bl8F2FinChart_eq_of_ne_zero_one hqeq
            (scaleP1First_inj (pow_ne_zero 2 hq0) (hp1.symm.trans (hqeq ▸ hp2))) hq0 hq1
        · subst h₂; exact h₁
        · subst h₂; exact h₁
        · rcases h₁ with ⟨hq0, _, hw1, hp1⟩; rcases h₂ with ⟨_, _, hw2, hp2⟩
          exact bl8F2InfChart_eq_of_ne_zero (hw1.trans hw2.symm) (hp1.trans hp2.symm)
            (hw1 ▸ inv_ne_zero hq0)
        · subst h₁; exact h₂
        · exact h₁.trans h₂ }

/-- Genuine 8-point blow-up `Bl₈(𝔽₂)` of `HirzebruchSurface 2` at `P₀±`, `P_{1,0}±`, `P_∞±`
and the two infinitely near points `P_{1,1}±`. -/
abbrev Bl8F2 (κ : SpectralData) (t : ℂˣ) : Type := Quotient (bl8F2Setoid κ t)

/-- Blow-down morphism `Bl₈(𝔽₂) → 𝔽₂ = HirzebruchSurface 2`. -/
def bl8F2Proj {κ : SpectralData} {t : ℂˣ} : Bl8F2 κ t → HirzebruchSurface 2 :=
  Quotient.lift
    (fun s ↦ match s with
      | .inl a => Quotient.mk (hirzebruchSetoid 2) ((false, a.q), a.p)
      | .inr b => Quotient.mk (hirzebruchSetoid 2) ((true, b.w), b.p))
    (fun s₁ s₂ h ↦ by
      rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
      · subst h; rfl
      · rcases h with ⟨hq0, -, hw, hp⟩
        exact Quotient.sound (Or.inr ⟨Bool.false_ne_true, hq0, hw, by simpa using hp⟩)
      · rcases h with ⟨hq0, -, hw, hp⟩
        refine Quotient.sound (Or.inr ⟨Bool.false_ne_true.symm, hw ▸ inv_ne_zero hq0,
          by rw [hw, inv_inv], ?_⟩)
        change a₂.p = scaleP1First (b₁.w ^ 2) b₁.p
        rw [hw, hp]; exact (scaleP1First_sq_inv hq0 a₂.p).symm
      · subst h; rfl)

@[simp] theorem bl8F2Proj_mk_fin {κ : SpectralData} {t : ℂˣ} (a : Bl8F2FinChart κ t) :
    bl8F2Proj (Quotient.mk (bl8F2Setoid κ t) (.inl a)) =
      Quotient.mk (hirzebruchSetoid 2) ((false, a.q), a.p) := by rfl
@[simp] theorem bl8F2Proj_mk_inf {κ : SpectralData} {t : ℂˣ} (b : Bl8F2InfChart κ) :
    bl8F2Proj (Quotient.mk (bl8F2Setoid κ t) (.inr b)) =
      Quotient.mk (hirzebruchSetoid 2) ((true, b.w), b.p) := by rfl

private def mkFinZeroFiber (κ : SpectralData) (t : ℂˣ) (p : P1Point) : Bl8F2FinChart κ t :=
  let hm1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let e10p := mkBlowupPt hm1 p 0; let e11p := mkBlowupPt hm1 e10p.1 0
  let e10m := mkBlowupPt hm1 p (t : ℂ); let e11m := mkBlowupPt hm1 e10m.1 ((t : ℂ) - κ.κ₁)
  ⟨0, p, p1Zero, p1Zero, e10p.1, e11p.1, e10m.1, e11m.1,
    by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1], by simpa using e10p.2,
    by simpa using e11p.2, by simpa using e10m.2, by simpa using e11m.2⟩
private def mkFinOneFiber (κ : SpectralData) (t : ℂˣ) (p : P1Point) : Bl8F2FinChart κ t :=
  let e0m := mkBlowupPt one_ne_zero p (-κ.κ₀)
  ⟨1, p, p, e0m.1, p1Zero, p1Zero, p1Zero, p1Zero, by ring,
    by simpa [sub_neg_eq_add] using e0m.2, by simp [(p1Zero_rep rfl).1],
    by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1]⟩

/-- Surjectivity of the blow-down map `bl8F2Proj : Bl8F2 κ t → 𝔽₂`. -/
theorem bl8F2Proj_surjective (κ : SpectralData) (t : ℂˣ) :
    Function.Surjective (bl8F2Proj (κ := κ) (t := t)) := by
  intro y; induction y using Quotient.ind with
  | _ a =>
    rcases a with ⟨⟨b, z⟩, p⟩; cases b
    · by_cases hz0 : z = 0
      · subst hz0; exact ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (mkFinZeroFiber κ t p)), rfl⟩
      · by_cases hz1 : z = 1
        · subst hz1; exact ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (mkFinOneFiber κ t p)), rfl⟩
        · exact ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (mkFinOfNeZeroOne κ t hz0 hz1 p)), rfl⟩
    · by_cases hw1 : z = 1
      · subst hw1
        refine ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (mkFinOneFiber κ t p)),
          Quotient.sound (Or.inr ⟨Bool.false_ne_true, one_ne_zero, inv_one.symm, ?_⟩)⟩
        change p = scaleP1First ((1 : ℂ) ^ 2) p; simp [scaleP1First_one]
      · by_cases hw0 : z = 0
        · subst hw0
          exact ⟨Quotient.mk (bl8F2Setoid κ t) (.inr ⟨0, hw1, p, p1Zero, p1Zero,
            by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1]⟩), rfl⟩
        · exact ⟨Quotient.mk (bl8F2Setoid κ t) (.inr (mkInfOfNeZero κ hw0 hw1 p)), rfl⟩

private theorem rep_sub_ne_zero_of_chart_ne {b : Bool} {q₀ s : ℂ} {p : P1Point}
    (hne : Quotient.mk (hirzebruchSetoid 2) ((b, q₀), p) ≠
      Quotient.mk (hirzebruchSetoid 2) ((b, q₀), p1OfSlope s)) :
    p.rep 1 - s * p.rep 0 ≠ 0 := fun h ↦ hne <|
  congrArg (Quotient.mk (hirzebruchSetoid 2) ∘ ((b, q₀), ·))
    ((eq_p1OfSlope_iff_rep_cross s).mpr (sub_eq_zero.mp h))

/-- Injectivity of `bl8F2Proj` away from the six base points `P₀±`, `P_{1,0}±`, `P_∞±`. -/
theorem bl8F2Proj_inj_of_notMem_base {κ : SpectralData} {t : ℂˣ} {x₁ x₂ : Bl8F2 κ t}
    (hproj : bl8F2Proj x₁ = bl8F2Proj x₂)
    (hbase : bl8F2Proj x₁ ∉ ({okBaseP0Plus, okBaseP0Minus κ, okBaseP10Plus,
      okBaseP10Minus t, okBasePInfPlus κ, okBasePInfMinus κ} : Set (HirzebruchSurface 2))) :
    x₁ = x₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbase
  rcases hbase with ⟨hb0p, hb0m, hb10p, hb10m, hbip, hbim⟩
  induction x₁ using Quotient.ind with | _ s₁ =>
  induction x₂ using Quotient.ind with | _ s₂ =>
  apply Quotient.sound
  rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
  · rcases Quotient.exact hproj with ⟨_, hq, hp⟩ | ⟨hne, _⟩
    · dsimp only at hq hp
      by_cases hq0 : a₁.q = 0
      · have hne1 := rep_sub_ne_zero_of_chart_ne
          (by simpa [hq0, okBaseP0Plus_def, f2AffinePt] using hb0p)
        have hnek := rep_sub_ne_zero_of_chart_ne
          (by simpa [hq0, okBaseP0Minus_def, f2AffinePt] using hb0m)
        obtain ⟨h3, h4, h5, h6⟩ := finChart_e1_unique hq hp (hq0 ▸ zero_ne_one)
        exact Bl8F2FinChart.ext hq hp
          (blowup_unique_of_snd hp hne1 (by simpa using a₁.inc_0Plus)
            (by simpa [hq] using a₂.inc_0Plus))
          (blowup_unique_of_snd hp hnek (by simpa [sub_neg_eq_add] using a₁.inc_0Minus)
            (by simpa [hq, sub_neg_eq_add] using a₂.inc_0Minus)) h3 h4 h5 h6
      · by_cases hq1 : a₁.q = 1
        · have hne1 := rep_sub_ne_zero_of_chart_ne
            (by simpa [hq1, okBaseP10Plus_def, f2AffinePt] using hb10p)
          have hnet := rep_sub_ne_zero_of_chart_ne
            (by simpa [hq1, okBaseP10Minus_def, f2AffinePt] using hb10m)
          have he10p := blowup_unique_of_snd hp hne1 (by simpa using a₁.inc_10Plus)
            (by simpa [hq] using a₂.inc_10Plus)
          have h0p := p1Zero_rep (blowup_eq_p1Zero_of_fst_zero (sub_eq_zero.mpr hq1) hne1
            (by simpa using a₁.inc_10Plus))
          have he10m := blowup_unique_of_snd hp hnet a₁.inc_10Minus (hq ▸ a₂.inc_10Minus)
          have h0m := p1Zero_rep (blowup_eq_p1Zero_of_fst_zero (sub_eq_zero.mpr hq1) hnet
            a₁.inc_10Minus)
          obtain ⟨h1, h2⟩ := finChart_e0_unique hq hp hq0
          exact Bl8F2FinChart.ext hq hp h1 h2 he10p
            (blowup_unique_of_snd (u := a₁.q - 1) (s := 0) he10p (by simpa [h0p.1] using h0p.2)
              (by simpa using a₁.inc_11Plus) (by simpa [hq] using a₂.inc_11Plus))
            he10m (blowup_unique_of_snd he10m (by simpa [h0m.1] using h0m.2)
              a₁.inc_11Minus (hq ▸ a₂.inc_11Minus))
        · exact bl8F2FinChart_eq_of_ne_zero_one hq hp hq0 hq1
    · exact absurd rfl hne
  · rcases Quotient.exact hproj with ⟨hbf, _⟩ | ⟨_, hq0, hw, hp⟩
    · exact absurd hbf Bool.false_ne_true
    · dsimp only at hq0 hw hp
      exact ⟨hq0, fun hq1 ↦ b₂.hw1 (by rw [hw, hq1, inv_one]), hw, by simpa using hp⟩
  · rcases Quotient.exact hproj with ⟨hbt, _⟩ | ⟨_, hw0, hq, hp⟩
    · exact absurd hbt Bool.false_ne_true.symm
    · dsimp only at hw0 hq hp
      have hq0 : a₂.q ≠ 0 := hq ▸ inv_ne_zero hw0
      have hbw : b₁.w = a₂.q⁻¹ := by rw [hq, inv_inv]
      refine ⟨hq0, fun hq1 ↦ b₁.hw1 (by rw [hbw, hq1, inv_one]), hbw, ?_⟩
      change a₂.p = scaleP1First (b₁.w ^ 2) b₁.p at hp; rw [hp, hbw]
      have hinv := (scaleP1First_sq_inv (inv_ne_zero hq0) b₁.p).symm; rwa [inv_inv] at hinv
  · rcases Quotient.exact hproj with ⟨_, hw, hp⟩ | ⟨hne, _⟩
    · dsimp only at hw hp
      by_cases hw0 : b₁.w = 0
      · have hnep := rep_sub_ne_zero_of_chart_ne
          (by simpa [hw0, okBasePInfPlus_def, f2InftyPt] using hbip)
        have hnem := rep_sub_ne_zero_of_chart_ne
          (by simpa [hw0, okBasePInfMinus_def, f2InftyPt] using hbim)
        exact Bl8F2InfChart.ext hw hp
          (blowup_unique_of_snd hp hnep b₁.inc_infPlus (hw ▸ b₂.inc_infPlus))
          (blowup_unique_of_snd hp hnem b₁.inc_infMinus (hw ▸ b₂.inc_infMinus))
      · exact bl8F2InfChart_eq_of_ne_zero hw hp hw0
    · exact absurd rfl hne

/-! ### 2. Geometric Okamoto Divisor `okamotoDivisorSet` and `OkamotoModuliSpace` -/

/-- Strict transform `s̃_∞ = {p = [0 : 1]}` of the `(-2)`-section `s_∞` inside `Bl8F2 κ t`. -/
def strictSectionInfSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | Quotient.lift
    (fun s ↦ match s with | .inl a => a.p = p1Zero | .inr b => b.p = p1Zero)
    (fun s₁ s₂ h ↦ by
      rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
      · subst h; rfl
      · rcases h with ⟨hq0, -, -, hp⟩; dsimp only; rw [hp]
        exact propext (scaleP1First_eq_p1Zero_iff (pow_ne_zero 2 hq0) _).symm
      · rcases h with ⟨hq0, -, -, hp⟩; dsimp only; rw [hp]
        exact propext (scaleP1First_eq_p1Zero_iff (pow_ne_zero 2 hq0) _)
      · subst h; rfl) x}

/-- Strict transform `F̃₀` of the fiber `F₀ = {q = 0}` inside `Bl8F2 κ t`. -/
def strictFiberZeroSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | ∃ a : Bl8F2FinChart κ t, x = Quotient.mk (bl8F2Setoid κ t) (.inl a) ∧ a.q = 0 ∧
    ((a.p ≠ mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∧
        a.p ≠ mkP1 ![1, -κ.κ₀] (mkP1_one_w_ne_zero (-κ.κ₀))) ∨
      (a.p = mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∧ a.e0Plus = p1Zero) ∨
      (a.p = mkP1 ![1, -κ.κ₀] (mkP1_one_w_ne_zero (-κ.κ₀)) ∧ a.e0Minus = p1Zero))}

/-- Strict transform `F̃₁` of the fiber `F₁ = {q = 1}` inside `Bl8F2 κ t`. -/
def strictFiberOneSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | ∃ a : Bl8F2FinChart κ t, x = Quotient.mk (bl8F2Setoid κ t) (.inl a) ∧ a.q = 1 ∧
    ((a.p ≠ mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∧
        a.p ≠ mkP1 ![1, (t : ℂ)] (mkP1_one_w_ne_zero (t : ℂ))) ∨
      (a.p = mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∧ a.e10Plus = p1Zero) ∨
      (a.p = mkP1 ![1, (t : ℂ)] (mkP1_one_w_ne_zero (t : ℂ)) ∧ a.e10Minus = p1Zero))}

/-- Strict transform `F̃_∞` of the fiber `F_∞ = {w = 0}` inside `Bl8F2 κ t`. -/
def strictFiberInftySet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | ∃ b : Bl8F2InfChart κ, x = Quotient.mk (bl8F2Setoid κ t) (.inr b) ∧ b.w = 0 ∧
    ((b.p ≠ mkP1 ![1, inftyBranchPlus κ] (mkP1_one_w_ne_zero (inftyBranchPlus κ)) ∧
        b.p ≠ mkP1 ![1, inftyBranchMinus κ] (mkP1_one_w_ne_zero (inftyBranchMinus κ))) ∨
      (b.p = mkP1 ![1, inftyBranchPlus κ] (mkP1_one_w_ne_zero (inftyBranchPlus κ)) ∧
        b.eInfPlus = p1Zero) ∨
      (b.p = mkP1 ![1, inftyBranchMinus κ] (mkP1_one_w_ne_zero (inftyBranchMinus κ)) ∧
        b.eInfMinus = p1Zero))}

/-- Strict transform `Ẽ_{1,0}⁺` of the intermediate exceptional divisor at `P_{1,0}⁺`. -/
def strictExcOnePlusSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | ∃ a : Bl8F2FinChart κ t, x = Quotient.mk (bl8F2Setoid κ t) (.inl a) ∧
    a.q = 1 ∧ a.p = mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∧
    (a.e10Plus ≠ mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) ∨ a.e11Plus = p1Zero)}

/-- Strict transform `Ẽ_{1,0}⁻` of the intermediate exceptional divisor at `P_{1,0}⁻`. -/
def strictExcOneMinusSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  {x | ∃ a : Bl8F2FinChart κ t, x = Quotient.mk (bl8F2Setoid κ t) (.inl a) ∧
    a.q = 1 ∧ a.p = mkP1 ![1, (t : ℂ)] (mkP1_one_w_ne_zero (t : ℂ)) ∧
    (a.e10Minus ≠ mkP1 ![1, (t : ℂ) - κ.κ₁] (mkP1_one_w_ne_zero ((t : ℂ) - κ.κ₁)) ∨
      a.e11Minus = p1Zero)}

/-- Support of the affine `D₅⁽¹⁾` Okamoto divisor `Ok^V ⊂ Bl₈(𝔽₂)` consisting of the six
`(-2)`-curves `s̃_∞`, `F̃₀`, `F̃₁`, `F̃_∞`, `Ẽ_{1,0}⁺`, `Ẽ_{1,0}⁻`. -/
def okamotoDivisorSet (κ : SpectralData) (t : ℂˣ) : Set (Bl8F2 κ t) :=
  strictSectionInfSet κ t ∪ strictFiberZeroSet κ t ∪ strictFiberOneSet κ t ∪
    strictFiberInftySet κ t ∪ strictExcOnePlusSet κ t ∪ strictExcOneMinusSet κ t

theorem okamotoDivisorSet_def (κ : SpectralData) (t : ℂˣ) :
    okamotoDivisorSet κ t =
      strictSectionInfSet κ t ∪ strictFiberZeroSet κ t ∪ strictFiberOneSet κ t ∪
        strictFiberInftySet κ t ∪ strictExcOnePlusSet κ t ∪ strictExcOneMinusSet κ t := by rfl

/-- Geometric Okamoto moduli space `Bl₈(𝔽₂) \ Ok^V` (`Corollary 2.3`, `\label{okmodsp}`). -/
abbrev OkamotoModuliSpace (κ : SpectralData) (t : ℂˣ) : Type :=
  {x : Bl8F2 κ t // x ∉ okamotoDivisorSet κ t}

private theorem fin_notMem_divisor_of_ne {κ : SpectralData} {t : ℂˣ} (a : Bl8F2FinChart κ t)
    (hp : a.p ≠ p1Zero) (hq0 : a.q ≠ 0) (hq1 : a.q ≠ 1) :
    Quotient.mk (bl8F2Setoid κ t) (.inl a) ∉ okamotoDivisorSet κ t := by
  simp only [okamotoDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨fun h ↦ hp h, fun ⟨_, h, hq, _⟩ ↦ hq0 ((Quotient.exact h).symm ▸ hq)⟩,
    fun ⟨_, h, hq, _⟩ ↦ hq1 ((Quotient.exact h).symm ▸ hq)⟩,
    fun ⟨_, h, hw, _⟩ ↦ inv_ne_zero (Quotient.exact h).1 ((Quotient.exact h).2.2.1.symm.trans hw)⟩,
    fun ⟨_, h, hq, _⟩ ↦ hq1 ((Quotient.exact h).symm ▸ hq)⟩,
    fun ⟨_, h, hq, _⟩ ↦ hq1 ((Quotient.exact h).symm ▸ hq)⟩
private theorem fin_notMem_divisor_of_q0 {κ : SpectralData} {t : ℂˣ} (a : Bl8F2FinChart κ t)
    (hp : a.p ≠ p1Zero) (hq0 : a.q = 0)
    (hnot : ¬ ((a.p ≠ p1OfSlope 0 ∧ a.p ≠ p1OfSlope (-κ.κ₀)) ∨
      (a.p = p1OfSlope 0 ∧ a.e0Plus = p1Zero) ∨
      (a.p = p1OfSlope (-κ.κ₀) ∧ a.e0Minus = p1Zero))) :
    Quotient.mk (bl8F2Setoid κ t) (.inl a) ∉ okamotoDivisorSet κ t := by
  simp only [okamotoDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨fun h ↦ hp h, fun ⟨_, h, _, hc⟩ ↦ hnot ((Quotient.exact h : a = _) ▸ hc)⟩,
    fun ⟨_, h, hq, _⟩ ↦ zero_ne_one (hq0.symm.trans ((Quotient.exact h).symm ▸ hq))⟩,
    fun ⟨_, h, _⟩ ↦ (Quotient.exact h).1 hq0⟩,
    fun ⟨_, h, hq, _⟩ ↦ zero_ne_one (hq0.symm.trans ((Quotient.exact h).symm ▸ hq))⟩,
    fun ⟨_, h, hq, _⟩ ↦ zero_ne_one (hq0.symm.trans ((Quotient.exact h).symm ▸ hq))⟩
private theorem fin_notMem_divisor_of_q1 {κ : SpectralData} {t : ℂˣ} (a : Bl8F2FinChart κ t)
    (hp : a.p ≠ p1Zero) (hq1 : a.q = 1)
    (hF1 : ¬ ((a.p ≠ p1OfSlope 0 ∧ a.p ≠ p1OfSlope (t : ℂ)) ∨
      (a.p = p1OfSlope 0 ∧ a.e10Plus = p1Zero) ∨
      (a.p = p1OfSlope (t : ℂ) ∧ a.e10Minus = p1Zero)))
    (hE1p : ¬ (a.p = p1OfSlope 0 ∧ (a.e10Plus ≠ p1OfSlope 0 ∨ a.e11Plus = p1Zero)))
    (hE1m : ¬ (a.p = p1OfSlope (t : ℂ) ∧
      (a.e10Minus ≠ p1OfSlope ((t : ℂ) - κ.κ₁) ∨ a.e11Minus = p1Zero))) :
    Quotient.mk (bl8F2Setoid κ t) (.inl a) ∉ okamotoDivisorSet κ t := by
  simp only [okamotoDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨fun h ↦ hp h,
    fun ⟨_, h, hq, _⟩ ↦ one_ne_zero (hq1.symm.trans ((Quotient.exact h).symm ▸ hq))⟩,
    fun ⟨_, h, _, hc⟩ ↦ hF1 ((Quotient.exact h : a = _) ▸ hc)⟩,
    fun ⟨_, h, _⟩ ↦ (Quotient.exact h).2.1 hq1⟩,
    fun ⟨_, h, _, hp0, hc⟩ ↦ hE1p ((Quotient.exact h : a = _) ▸ ⟨hp0, hc⟩)⟩,
    fun ⟨_, h, _, hpt, hc⟩ ↦ hE1m ((Quotient.exact h : a = _) ▸ ⟨hpt, hc⟩)⟩
private theorem inf_notMem_divisor_of_w0 {κ : SpectralData} (t : ℂˣ) (b : Bl8F2InfChart κ)
    (hp : b.p ≠ p1Zero)
    (hnot : ¬ ((b.p ≠ p1OfSlope (inftyBranchPlus κ) ∧ b.p ≠ p1OfSlope (inftyBranchMinus κ)) ∨
      (b.p = p1OfSlope (inftyBranchPlus κ) ∧ b.eInfPlus = p1Zero) ∨
      (b.p = p1OfSlope (inftyBranchMinus κ) ∧ b.eInfMinus = p1Zero))) :
    Quotient.mk (bl8F2Setoid κ t) (.inr b) ∉ okamotoDivisorSet κ t := by
  simp only [okamotoDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨fun h ↦ hp h, fun ⟨_, h, hq, _⟩ ↦ (Quotient.exact h).1 hq⟩,
    fun ⟨_, h, hq, _⟩ ↦ (Quotient.exact h).2.1 hq⟩,
    fun ⟨_, h, _, hc⟩ ↦ hnot ((Quotient.exact h : b = _) ▸ hc)⟩,
    fun ⟨_, h, hq, _⟩ ↦ (Quotient.exact h).2.1 hq⟩,
    fun ⟨_, h, hq, _⟩ ↦ (Quotient.exact h).2.1 hq⟩

/-- Open stratum constructor `(q, pHat) ↦ OkamotoModuliSpace κ t` for `q ∈ ℂ \ {0, 1}`. -/
def OkamotoModuliSpace.openPt {κ : SpectralData} {t : ℂˣ}
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) : OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (mkFinOfNeZeroOne κ t q.2.1 q.2.2 (p1OfSlope pHat))),
    fin_notMem_divisor_of_ne _ (p1OfSlope_ne_p1Zero pHat) q.2.1 q.2.2⟩

/-- Unconditional injectivity of `OkamotoModuliSpace.openPt` for all `κ` and `t`. -/
theorem OkamotoModuliSpace.openPt_injective {κ : SpectralData} {t : ℂˣ}
    {q₁ q₂ : {z : ℂ // z ≠ 0 ∧ z ≠ 1}} {p₁ p₂ : ℂ}
    (h : OkamotoModuliSpace.openPt (κ := κ) (t := t) q₁ p₁ =
      OkamotoModuliSpace.openPt (κ := κ) (t := t) q₂ p₂) :
    q₁ = q₂ ∧ p₁ = p₂ := by
  have ha := Quotient.exact (congrArg Subtype.val h)
  change mkFinOfNeZeroOne κ t q₁.2.1 q₁.2.2 (p1OfSlope p₁) =
    mkFinOfNeZeroOne κ t q₂.2.1 q₂.2.2 (p1OfSlope p₂) at ha
  exact ⟨Subtype.ext (congrArg Bl8F2FinChart.q ha),
    (p1OfSlope_eq_iff p₁ p₂).mp (congrArg Bl8F2FinChart.p ha)⟩

private def conflZeroPlusChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Bl8F2FinChart κ t :=
  ⟨0, p1OfSlope 0, p1OfSlope α, if κ.κ₀ = 0 then p1OfSlope α else p1Zero,
    p1OfSlope 0, p1OfSlope 0, p1OfSlope (t : ℂ), p1OfSlope (-κ.κ₁),
    by rw [p1OfSlope_rep 0]; ring,
    by by_cases hk : κ.κ₀ = 0 <;> simp [hk, p1OfSlope_rep 0, (p1Zero_rep rfl).1],
    by rw [p1OfSlope_rep 0]; ring, by rw [p1OfSlope_rep 0]; ring,
    by rw [p1OfSlope_rep 0, p1OfSlope_rep (t : ℂ)]; ring,
    by rw [p1OfSlope_rep (t : ℂ), p1OfSlope_rep (-κ.κ₁)]; ring⟩

/-- Confluent exceptional line `E₀⁺` (`q → 0`, `pHat = α q`) inside `OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflZeroPlus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (conflZeroPlusChart κ t α)),
    fin_notMem_divisor_of_q0 _ (p1OfSlope_ne_p1Zero 0) rfl (by
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
      · exact h1 rfl
      · exact p1OfSlope_ne_p1Zero α h2
      · have hk : κ.κ₀ = 0 := neg_eq_zero.mp ((p1OfSlope_eq_iff 0 (-κ.κ₀)).mp h1).symm
        exact p1OfSlope_ne_p1Zero α (by simpa [conflZeroPlusChart, hk] using h2))⟩

private def conflZeroMinusChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Bl8F2FinChart κ t :=
  ⟨0, p1OfSlope (-κ.κ₀), if κ.κ₀ = 0 then p1OfSlope α else p1Zero, p1OfSlope α,
    p1OfSlope κ.κ₀, p1OfSlope (-κ.κ₀), p1OfSlope (κ.κ₀ + (t : ℂ)), p1OfSlope (-(κ.κ₀ + κ.κ₁)),
    by by_cases hk : κ.κ₀ = 0 <;> simp [hk, p1OfSlope_rep 0, (p1Zero_rep rfl).1],
    by rw [p1OfSlope_rep (-κ.κ₀)]; ring,
    by rw [p1OfSlope_rep (-κ.κ₀), p1OfSlope_rep κ.κ₀]; ring,
    by rw [p1OfSlope_rep κ.κ₀, p1OfSlope_rep (-κ.κ₀)]; ring,
    by rw [p1OfSlope_rep (-κ.κ₀), p1OfSlope_rep (κ.κ₀ + (t : ℂ))]; ring,
    by rw [p1OfSlope_rep (κ.κ₀ + (t : ℂ)), p1OfSlope_rep (-(κ.κ₀ + κ.κ₁))]; ring⟩

/-- Confluent exceptional line `E₀⁻` (`q → 0`, `pHat = α q - κ₀`) inside
`OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflZeroMinus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (conflZeroMinusChart κ t α)),
    fin_notMem_divisor_of_q0 _ (p1OfSlope_ne_p1Zero (-κ.κ₀)) rfl (by
      rintro (⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact h2 rfl
      · have hk : κ.κ₀ = 0 := neg_eq_zero.mp ((p1OfSlope_eq_iff (-κ.κ₀) 0).mp h1)
        exact p1OfSlope_ne_p1Zero α (by simpa [conflZeroMinusChart, hk] using h2)
      · exact p1OfSlope_ne_p1Zero α h2)⟩

private def conflOnePlusChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Bl8F2FinChart κ t :=
  ⟨1, p1OfSlope 0, p1OfSlope 0, p1OfSlope κ.κ₀, p1OfSlope 0, p1OfSlope α, p1Zero, p1Zero,
    by rw [p1OfSlope_rep 0]; ring, by rw [p1OfSlope_rep 0, p1OfSlope_rep κ.κ₀]; ring,
    by rw [p1OfSlope_rep 0]; ring, by rw [p1OfSlope_rep 0]; ring,
    by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1]⟩

/-- Confluent exceptional line `E₁⁺` (`q → 1`, `pHat = α (q - 1)²`) inside
`OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflOnePlus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (conflOnePlusChart κ t α)),
    fin_notMem_divisor_of_q1 _ (p1OfSlope_ne_p1Zero 0) rfl
      (by rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact h1 rfl
          · exact p1OfSlope_ne_p1Zero 0 h2
          · exact t.ne_zero ((p1OfSlope_eq_iff 0 (t : ℂ)).mp h1).symm)
      (fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1 rfl) (p1OfSlope_ne_p1Zero α))
      (fun ⟨h1, _⟩ ↦ t.ne_zero ((p1OfSlope_eq_iff 0 (t : ℂ)).mp h1).symm)⟩

private def conflOneMinusChart (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Bl8F2FinChart κ t :=
  ⟨1, p1OfSlope (t : ℂ), p1OfSlope (t : ℂ), p1OfSlope ((t : ℂ) + κ.κ₀),
    p1Zero, p1Zero, p1OfSlope ((t : ℂ) - κ.κ₁), p1OfSlope α,
    by rw [p1OfSlope_rep (t : ℂ)]; ring,
    by rw [p1OfSlope_rep (t : ℂ), p1OfSlope_rep ((t : ℂ) + κ.κ₀)]; ring,
    by simp [(p1Zero_rep rfl).1], by simp [(p1Zero_rep rfl).1],
    by rw [p1OfSlope_rep (t : ℂ)]; ring, by rw [p1OfSlope_rep ((t : ℂ) - κ.κ₁)]; ring⟩

/-- Confluent exceptional line `E₁⁻` (`q → 1`, `pHat = α (q - 1)² + (t - κ₁)(q - 1) + t`) inside
`OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflOneMinus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inl (conflOneMinusChart κ t α)),
    fin_notMem_divisor_of_q1 _ (p1OfSlope_ne_p1Zero (t : ℂ)) rfl
      (by rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h2 rfl
          · exact t.ne_zero ((p1OfSlope_eq_iff (t : ℂ) 0).mp h1)
          · exact p1OfSlope_ne_p1Zero ((t : ℂ) - κ.κ₁) h2)
      (fun ⟨h1, _⟩ ↦ t.ne_zero ((p1OfSlope_eq_iff (t : ℂ) 0).mp h1))
      (fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1 rfl) (p1OfSlope_ne_p1Zero α))⟩

private theorem inftyBranchPlus_sub_minus (κ : SpectralData) :
    inftyBranchPlus κ - inftyBranchMinus κ = κ.κInf := by
  have hadd : inftyBranchPlus κ + inftyBranchMinus κ = -(κ.κ₀ + κ.κ₁ - 1) := by
    linear_combination (pvOmegaZero_res_infty_eigen κ 1).1 - (pvOmegaZero_res_infty_eigen κ 0).1
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ 1 1 (inftyBranchPlus κ) 0 0
  have hc₁ : inftyBranchPlus κ ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * inftyBranchPlus κ + κ.rhoV = 0 :=
    (pvOmegaZero_res_infty_eigen κ (inftyBranchPlus κ)).2.mpr (Or.inl rfl)
  have hL := tendsto_nhds_unique hg ((confl_infty_tendsto_plus κ 1 1 0 0).congr'
    (by filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]))
  linear_combination hL - 2 * hc₁ - hadd

private def conflInftyPlusChart (κ : SpectralData) (α : ℂ) : Bl8F2InfChart κ :=
  ⟨0, zero_ne_one, p1OfSlope (inftyBranchPlus κ), p1OfSlope α,
    if κ.κInf = 0 then p1OfSlope α else p1Zero,
    by rw [p1OfSlope_rep (inftyBranchPlus κ)]; ring,
    by by_cases hk : κ.κInf = 0
       · simp [hk, sub_eq_zero.mp ((inftyBranchPlus_sub_minus κ).trans hk), p1OfSlope_rep]
       · simp [hk, (p1Zero_rep rfl).1]⟩

/-- Confluent exceptional line `E_∞⁺` (`q → ∞`, `pHat = β_+ q² + α q + γ`) inside
`OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflInftyPlus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inr (conflInftyPlusChart κ α)),
    inf_notMem_divisor_of_w0 t _ (p1OfSlope_ne_p1Zero (inftyBranchPlus κ)) (by
      rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩)
      · exact h1 rfl
      · exact p1OfSlope_ne_p1Zero α h2
      · have hk : κ.κInf = 0 := (inftyBranchPlus_sub_minus κ) ▸
          sub_eq_zero.mpr ((p1OfSlope_eq_iff _ _).mp h1)
        exact p1OfSlope_ne_p1Zero α (by simpa [conflInftyPlusChart, hk] using h2))⟩

private def conflInftyMinusChart (κ : SpectralData) (α : ℂ) : Bl8F2InfChart κ :=
  ⟨0, zero_ne_one, p1OfSlope (inftyBranchMinus κ),
    if κ.κInf = 0 then p1OfSlope α else p1Zero, p1OfSlope α,
    by by_cases hk : κ.κInf = 0
       · simp [hk, sub_eq_zero.mp ((inftyBranchPlus_sub_minus κ).trans hk), p1OfSlope_rep]
       · simp [hk, (p1Zero_rep rfl).1],
    by rw [p1OfSlope_rep (inftyBranchMinus κ)]; ring⟩

/-- Confluent exceptional line `E_∞⁻` (`q → ∞`, `pHat = β_- q² + α q + γ`) inside
`OkamotoModuliSpace κ t`. -/
def OkamotoModuliSpace.conflInftyMinus {κ : SpectralData} {t : ℂˣ} (α : ℂ) :
    OkamotoModuliSpace κ t :=
  ⟨Quotient.mk (bl8F2Setoid κ t) (.inr (conflInftyMinusChart κ α)),
    inf_notMem_divisor_of_w0 t _ (p1OfSlope_ne_p1Zero (inftyBranchMinus κ)) (by
      rintro (⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact h2 rfl
      · have hk : κ.κInf = 0 := (inftyBranchPlus_sub_minus κ) ▸
          sub_eq_zero.mpr ((p1OfSlope_eq_iff _ _).mp h1).symm
        exact p1OfSlope_ne_p1Zero α (by simpa [conflInftyMinusChart, hk] using h2)
      · exact p1OfSlope_ne_p1Zero α h2)⟩

private def chartCoords {κ : SpectralData} {t : ℂˣ} :
    Bl8F2FinChart κ t ⊕ Bl8F2InfChart κ → ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ)
  | .inl a =>
    if hq0 : a.q = 0 then
      if (Classical.propDecidable (a.p = p1OfSlope 0)).decide then .inr (0, p1Slope a.e0Plus)
      else .inr (1, p1Slope a.e0Minus)
    else if hq1 : a.q = 1 then
      if (Classical.propDecidable (a.p = p1OfSlope 0)).decide then .inr (2, p1Slope a.e11Plus)
      else .inr (3, p1Slope a.e11Minus)
    else .inl (⟨a.q, hq0, hq1⟩, p1Slope a.p)
  | .inr b =>
    if hw0 : b.w = 0 then
      if (Classical.propDecidable (b.p = p1OfSlope (inftyBranchPlus κ))).decide then
        .inr (4, p1Slope b.eInfPlus)
      else .inr (5, p1Slope b.eInfMinus)
    else .inl (⟨b.w⁻¹, inv_ne_zero hw0, fun h ↦ b.hw1 (inv_eq_one.mp h)⟩,
      p1Slope (scaleP1First (b.w ^ 2) b.p))
private theorem chartCoords_overlap {κ : SpectralData} {t : ℂˣ} {a : Bl8F2FinChart κ t}
    {b : Bl8F2InfChart κ} (h : a.q ≠ 0 ∧ a.q ≠ 1 ∧ b.w = a.q⁻¹ ∧ b.p = scaleP1First (a.q ^ 2) a.p) :
    chartCoords (.inl a) = chartCoords (t := t) (.inr b) := by
  rcases h with ⟨hq0, hq1, hbw, hbp⟩
  have hw0 : b.w ≠ 0 := hbw ▸ inv_ne_zero hq0
  have hp0 : scaleP1First (b.w ^ 2) b.p = a.p := by rw [hbw, hbp]; exact scaleP1First_sq_inv hq0 a.p
  simp only [chartCoords, hq0, ↓reduceDIte, hq1, hw0]
  exact congrArg Sum.inl (Prod.ext (Subtype.ext (by simp [hbw])) (congrArg p1Slope hp0.symm))
private def bl8F2Coords {κ : SpectralData} {t : ℂˣ} :
    Bl8F2 κ t → ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) :=
  Quotient.lift chartCoords (fun s₁ s₂ h ↦ by
    rcases s₁ with a | b <;> rcases s₂ with a' | b'
    · subst h; rfl
    · exact chartCoords_overlap h
    · exact (chartCoords_overlap h).symm
    · subst h; rfl)
private def invOfCoords {κ : SpectralData} {t : ℂˣ} :
    ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) → OkamotoModuliSpace κ t
  | .inl (q, pHat) => OkamotoModuliSpace.openPt q pHat
  | .inr (0, α) => OkamotoModuliSpace.conflZeroPlus α
  | .inr (1, α) => OkamotoModuliSpace.conflZeroMinus α
  | .inr (2, α) => OkamotoModuliSpace.conflOnePlus α
  | .inr (3, α) => OkamotoModuliSpace.conflOneMinus α
  | .inr (4, α) => OkamotoModuliSpace.conflInftyPlus α
  | .inr (5, α) => OkamotoModuliSpace.conflInftyMinus α
private theorem finChart_conflZero_eq {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) {t : ℂˣ}
    (a : Bl8F2FinChart κ t) (hq0 : a.q = 0) :
    (a.p = p1OfSlope 0 → a.e0Plus ≠ p1Zero → a = conflZeroPlusChart κ t (p1Slope a.e0Plus)) ∧
    (a.p = p1OfSlope (-κ.κ₀) → a.e0Minus ≠ p1Zero →
      a = conflZeroMinusChart κ t (p1Slope a.e0Minus)) := by
  have h1 : a.q ≠ 1 := hq0 ▸ zero_ne_one
  refine ⟨fun hp he0p ↦ ?_, fun hp he0m ↦ ?_⟩
  · have he0m := blowup_eq_p1Zero_of_fst_zero hq0
      (hp ▸ p1OfSlope_rep_sub_ne_zero (neg_ne_zero.mpr hκ₀).symm)
      (by simpa [sub_neg_eq_add] using a.inc_0Minus)
    obtain ⟨h3, h4, h5, h6⟩ := finChart_e1_unique (a₂ := conflZeroPlusChart κ t (p1Slope a.e0Plus))
      hq0 hp h1
    exact Bl8F2FinChart.ext hq0 hp (eq_p1OfSlope_of_ne_p1Zero he0p)
      (by simp [conflZeroPlusChart, hκ₀, he0m]) h3 h4 h5 h6
  · have he0p := blowup_eq_p1Zero_of_fst_zero hq0
      (hp ▸ p1OfSlope_rep_sub_ne_zero (neg_ne_zero.mpr hκ₀)) (by simpa using a.inc_0Plus)
    obtain ⟨h3, h4, h5, h6⟩ := finChart_e1_unique
      (a₂ := conflZeroMinusChart κ t (p1Slope a.e0Minus)) hq0 hp h1
    exact Bl8F2FinChart.ext hq0 hp (by simp [conflZeroMinusChart, hκ₀, he0p])
      (eq_p1OfSlope_of_ne_p1Zero he0m) h3 h4 h5 h6
private theorem finChart_conflOne_eq {κ : SpectralData} {t : ℂˣ}
    (a : Bl8F2FinChart κ t) (hq1 : a.q = 1) :
    (a.p = p1OfSlope 0 → a.e10Plus = p1OfSlope 0 → a.e11Plus ≠ p1Zero →
      a = conflOnePlusChart κ t (p1Slope a.e11Plus)) ∧
    (a.p = p1OfSlope (t : ℂ) → a.e10Minus = p1OfSlope ((t : ℂ) - κ.κ₁) → a.e11Minus ≠ p1Zero →
      a = conflOneMinusChart κ t (p1Slope a.e11Minus)) := by
  have h0 : a.q ≠ 0 := hq1 ▸ one_ne_zero; have hq1' := sub_eq_zero.mpr hq1
  refine ⟨fun hp he10p he11p ↦ ?_, fun hp he10m he11m ↦ ?_⟩
  · have he10m := blowup_eq_p1Zero_of_fst_zero hq1'
      (hp ▸ p1OfSlope_rep_sub_ne_zero t.ne_zero.symm) a.inc_10Minus
    have h0m := p1Zero_rep he10m
    have he11m := blowup_eq_p1Zero_of_fst_zero hq1' (by simpa [h0m.1] using h0m.2) a.inc_11Minus
    obtain ⟨h1, h2⟩ := finChart_e0_unique (a₂ :=
      conflOnePlusChart κ t (p1Slope a.e11Plus)) hq1 hp h0
    exact Bl8F2FinChart.ext hq1 hp h1 h2 he10p (eq_p1OfSlope_of_ne_p1Zero he11p) he10m he11m
  · have he10p := blowup_eq_p1Zero_of_fst_zero hq1'
      (hp ▸ p1OfSlope_rep_sub_ne_zero t.ne_zero) (by simpa using a.inc_10Plus)
    have h0p := p1Zero_rep he10p
    have he11p := blowup_eq_p1Zero_of_fst_zero hq1'
      (show a.e10Plus.rep 1 - 0 * a.e10Plus.rep 0 ≠ 0 by simpa [h0p.1] using h0p.2)
      (by simpa using a.inc_11Plus)
    obtain ⟨h1, h2⟩ := finChart_e0_unique
      (a₂ := conflOneMinusChart κ t (p1Slope a.e11Minus)) hq1 hp h0
    exact Bl8F2FinChart.ext hq1 hp h1 h2 he10p he11p he10m (eq_p1OfSlope_of_ne_p1Zero he11m)

/-- Explicit stratification equivalence decomposing `OkamotoModuliSpace κ t` into the dense open
stratum `(ℂ \ {0, 1}) × ℂ` and the six confluent exceptional lines `Fin 6 × ℂ`. -/
def okamotoModuliSpaceEquiv {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) (hκInf : κ.κInf ≠ 0)
    (t : ℂˣ) :
    OkamotoModuliSpace κ t ≃ ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) where
  toFun x := bl8F2Coords x.1
  invFun := invOfCoords
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩
    simp only [okamotoDivisorSet_def, Set.mem_union, not_or] at hx
    rcases hx with ⟨⟨⟨⟨⟨hsInf, hF0⟩, hF1⟩, hFInf⟩, hE1p⟩, hE1m⟩
    induction x using Quotient.ind with | _ s =>
    apply Subtype.ext; dsimp only
    rcases s with a | b
    · have hap : a.p ≠ p1Zero := fun h ↦ hsInf h
      by_cases hq0 : a.q = 0
      · have hnot0 : ¬ ((a.p ≠ p1OfSlope 0 ∧ a.p ≠ p1OfSlope (-κ.κ₀)) ∨
            (a.p = p1OfSlope 0 ∧ a.e0Plus = p1Zero) ∨
            (a.p = p1OfSlope (-κ.κ₀) ∧ a.e0Minus = p1Zero)) := fun h ↦ hF0 ⟨a, rfl, hq0, h⟩
        push Not at hnot0; rcases hnot0 with ⟨hmem, h1, h2⟩
        by_cases hp0 : a.p = p1OfSlope 0 <;>
          (change (invOfCoords (chartCoords (.inl a))).1 = _;
           simp only [chartCoords, hq0, ↓reduceDIte, hp0, decide_true, decide_false,
             Bool.false_eq_true, ↓reduceIte, invOfCoords])
        · exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inl)
            ((finChart_conflZero_eq hκ₀ a hq0).1 hp0 (h1 hp0)).symm
        · exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inl)
            ((finChart_conflZero_eq hκ₀ a hq0).2 (hmem hp0) (h2 (hmem hp0))).symm
      · by_cases hq1 : a.q = 1
        · have hnot1 : ¬ ((a.p ≠ p1OfSlope 0 ∧ a.p ≠ p1OfSlope (t : ℂ)) ∨
              (a.p = p1OfSlope 0 ∧ a.e10Plus = p1Zero) ∨
              (a.p = p1OfSlope (t : ℂ) ∧ a.e10Minus = p1Zero)) := fun h ↦ hF1 ⟨a, rfl, hq1, h⟩
          push Not at hnot1
          by_cases hp0 : a.p = p1OfSlope 0 <;>
            (change (invOfCoords (chartCoords (.inl a))).1 = _;
             simp only [chartCoords, hq1, one_ne_zero, ↓reduceDIte, hp0, decide_true, decide_false,
               Bool.false_eq_true, ↓reduceIte, invOfCoords])
          · have hep : ¬ (a.e10Plus ≠ p1OfSlope 0 ∨ a.e11Plus = p1Zero) :=
              fun h ↦ hE1p ⟨a, rfl, hq1, hp0, h⟩
            push Not at hep
            exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inl)
              ((finChart_conflOne_eq a hq1).1 hp0 hep.1 hep.2).symm
          · have hem : ¬ (a.e10Minus ≠ p1OfSlope ((t : ℂ) - κ.κ₁) ∨ a.e11Minus = p1Zero) :=
              fun h ↦ hE1m ⟨a, rfl, hq1, hnot1.1 hp0, h⟩
            push Not at hem
            exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inl)
              ((finChart_conflOne_eq a hq1).2 (hnot1.1 hp0) hem.1 hem.2).symm
        · change (invOfCoords (chartCoords (.inl a))).1 = _
          simp only [chartCoords, hq0, hq1, ↓reduceDIte, invOfCoords]
          exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inl)
            (bl8F2FinChart_eq_of_ne_zero_one (a₁ := a)
              (a₂ := mkFinOfNeZeroOne κ t hq0 hq1 (p1OfSlope (p1Slope a.p)))
              rfl (eq_p1OfSlope_of_ne_p1Zero hap) hq0 hq1).symm
    · have hbp : b.p ≠ p1Zero := fun h ↦ hsInf h
      by_cases hw0 : b.w = 0
      · have hnotI : ¬ ((b.p ≠ p1OfSlope (inftyBranchPlus κ) ∧
              b.p ≠ p1OfSlope (inftyBranchMinus κ)) ∨
            (b.p = p1OfSlope (inftyBranchPlus κ) ∧ b.eInfPlus = p1Zero) ∨
            (b.p = p1OfSlope (inftyBranchMinus κ) ∧ b.eInfMinus = p1Zero)) :=
          fun h ↦ hFInf ⟨b, rfl, hw0, h⟩
        push Not at hnotI; rcases hnotI with ⟨hmem, h1, h2⟩
        have hpm : inftyBranchPlus κ ≠ inftyBranchMinus κ :=
          sub_ne_zero.mp ((inftyBranchPlus_sub_minus κ).symm ▸ hκInf)
        by_cases hpp : b.p = p1OfSlope (inftyBranchPlus κ) <;>
          (change (invOfCoords (chartCoords (t := t) (.inr b))).1 = _;
           simp only [chartCoords, hw0, ↓reduceDIte, hpp, decide_true, decide_false,
             Bool.false_eq_true, ↓reduceIte, invOfCoords])
        · have he0 := blowup_eq_p1Zero_of_fst_zero hw0
            (hpp ▸ p1OfSlope_rep_sub_ne_zero hpm) b.inc_infMinus
          exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inr) (Bl8F2InfChart.ext hw0 hpp
            (eq_p1OfSlope_of_ne_p1Zero (h1 hpp)) (by simp [conflInftyPlusChart, hκInf, he0])).symm
        · have he0 := blowup_eq_p1Zero_of_fst_zero hw0
            (hmem hpp ▸ p1OfSlope_rep_sub_ne_zero hpm.symm) b.inc_infPlus
          exact congrArg (Quotient.mk (bl8F2Setoid κ t) ∘ .inr) (Bl8F2InfChart.ext hw0 (hmem hpp)
            (by simp [conflInftyMinusChart, hκInf, he0])
            (eq_p1OfSlope_of_ne_p1Zero (h2 (hmem hpp)))).symm
      · change (invOfCoords (chartCoords (t := t) (.inr b))).1 = _
        simp only [chartCoords, hw0, ↓reduceDIte, invOfCoords]; apply Quotient.sound
        have hp0 : scaleP1First (b.w ^ 2) b.p ≠ p1Zero :=
          mt (scaleP1First_eq_p1Zero_iff (pow_ne_zero 2 hw0) b.p).mp hbp
        refine ⟨inv_ne_zero hw0, fun h ↦ b.hw1 (inv_eq_one.mp h), (inv_inv b.w).symm, ?_⟩
        change b.p = scaleP1First ((b.w⁻¹) ^ 2) (p1OfSlope (p1Slope (scaleP1First (b.w ^ 2) b.p)))
        rw [← eq_p1OfSlope_of_ne_p1Zero hp0]; exact (scaleP1First_sq_inv hw0 b.p).symm
  right_inv y := by
    classical
    rcases y with ⟨q, pHat⟩ | ⟨i, α⟩
    · change chartCoords (.inl (mkFinOfNeZeroOne κ t q.2.1 q.2.2 (p1OfSlope pHat))) = _
      simp [chartCoords, mkFinOfNeZeroOne, q.2.1, q.2.2, p1Slope_p1OfSlope]
    · have h0 : p1OfSlope (-κ.κ₀) ≠ p1OfSlope 0 :=
        fun h ↦ hκ₀ (neg_eq_zero.mp ((p1OfSlope_eq_iff _ _).mp h))
      have h1 : p1OfSlope (t : ℂ) ≠ p1OfSlope 0 :=
        fun h ↦ t.ne_zero ((p1OfSlope_eq_iff _ _).mp h)
      have hI : p1OfSlope (inftyBranchMinus κ) ≠ p1OfSlope (inftyBranchPlus κ) := fun h ↦
        hκInf ((inftyBranchPlus_sub_minus κ) ▸ sub_eq_zero.mpr ((p1OfSlope_eq_iff _ _).mp h).symm)
      fin_cases i <;>
        (try change chartCoords (.inl _) = _) <;>
        (try change chartCoords (t := t) (.inr _) = _) <;>
        simp [chartCoords, conflZeroPlusChart, conflZeroMinusChart, conflOnePlusChart,
          conflOneMinusChart, conflInftyPlusChart, conflInftyMinusChart,
          h0, h1, hI, p1Slope_p1OfSlope]

/-! ### 3. Confluence Limit Connections, `okamotoConnection`, Injectivity & Corollary 2.3 -/

private abbrev mkConflOmega (e10 e11 : RatFunc ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X
    | 1, 0 => e10 | 1, 1 => e11

/-- Confluence limit connection matrix on `E₀⁺` (`q → 0`, `pHat = α q`). -/
def conflZeroPlusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C (κ.κ₀ * α))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C (κ.κ₀ + 1) / RatFunc.X)

/-- Confluence limit connection matrix on `E₀⁻` (`q → 0`, `pHat = α q - κ₀`). -/
def conflZeroMinusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C κ.rhoV * RatFunc.X - RatFunc.C κ.κ₀ / RatFunc.X +
      RatFunc.C (2 * κ.κ₀ ^ 2 + (-α + (t : ℂ) + κ.κ₁) * κ.κ₀))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C (κ.κ₀ + 1) / RatFunc.X)

/-- Confluence limit connection matrix on `E₁⁺` (`q → 1`, `pHat = α (q - 1)²`). -/
def conflOnePlusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C (-(t : ℂ) * α + κ.rhoV))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C (κ.κ₁ + 1) / (RatFunc.X - 1) -
      RatFunc.C κ.κ₀ / RatFunc.X)

/-- Confluence limit connection matrix on `E₁⁻`
(`q → 1`, `pHat = α (q - 1)² + (t - κ₁)(q - 1) + t`). -/
def conflOneMinusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C (t : ℂ) / (RatFunc.X - 1) +
      RatFunc.C ((t : ℂ) * α + (κ.κ₀ + κ.κ₁) * (t : ℂ) + κ.rhoV))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C (κ.κ₁ + 1) / (RatFunc.X - 1) -
      RatFunc.C κ.κ₀ / RatFunc.X)

/-- Confluence limit connection matrix on `E_∞⁺` (`q → ∞`, `pHat = β_+ q² + α q + γ`). -/
def conflInftyPlusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C (κ.rhoV + inftyBranchPlus κ) * RatFunc.X +
      RatFunc.C (κ.κInf * α - 2 * κ.rhoV + (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchPlus κ))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C κ.κ₀ / RatFunc.X)

/-- Confluence limit connection matrix on `E_∞⁻` (`q → ∞`, `pHat = β_- q² + α q + γ`). -/
def conflInftyMinusOmega (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  mkConflOmega (-RatFunc.C (κ.rhoV + inftyBranchMinus κ) * RatFunc.X +
      RatFunc.C (-κ.κInf * α - 2 * κ.rhoV + (2 - 2 * κ.κ₀ - κ.κ₁ - (t : ℂ)) * inftyBranchMinus κ))
    (RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C κ.κ₀ / RatFunc.X)

private def connectionOfCoords (κ : SpectralData) (t : ℂˣ) :
    ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ) → Matrix (Fin 2) (Fin 2) (RatFunc ℂ)
  | .inl (q, pHat) => pvOmegaZero κ t q pHat
  | .inr (0, α) => conflZeroPlusOmega κ t α
  | .inr (1, α) => conflZeroMinusOmega κ t α
  | .inr (2, α) => conflOnePlusOmega κ t α
  | .inr (3, α) => conflOneMinusOmega κ t α
  | .inr (4, α) => conflInftyPlusOmega κ t α
  | .inr (5, α) => conflInftyMinusOmega κ t α

/-- Canonical connection map `OkamotoModuliSpace κ t → M₂(ℂ(x))` agreeing with `pvOmegaZero` on
`openPt` and with the six Theorem 2.2 confluence limits along the six exceptional lines. -/
def okamotoConnection (κ : SpectralData) (t : ℂˣ) (x : OkamotoModuliSpace κ t) :
    Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
  connectionOfCoords κ t (bl8F2Coords x.1)

@[simp] theorem okamotoConnection_openPt (κ : SpectralData) (t : ℂˣ)
    (q : {z : ℂ // z ≠ 0 ∧ z ≠ 1}) (pHat : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.openPt q pHat) = pvOmegaZero κ t q pHat := by
  change connectionOfCoords κ t (chartCoords (.inl (mkFinOfNeZeroOne κ t q.2.1 q.2.2 _))) = _
  simp [chartCoords, mkFinOfNeZeroOne, q.2.1, q.2.2, p1Slope_p1OfSlope, connectionOfCoords]

@[simp] theorem okamotoConnection_conflZeroPlus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflZeroPlus α) = conflZeroPlusOmega κ t α := by
  change connectionOfCoords κ t (chartCoords (.inl (conflZeroPlusChart κ t α))) = _
  simp [chartCoords, conflZeroPlusChart, p1Slope_p1OfSlope, connectionOfCoords]

theorem okamotoConnection_conflZeroMinus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflZeroMinus α) = conflZeroMinusOmega κ t α := by
  by_cases hκ₀ : κ.κ₀ = 0
  · have hpts : OkamotoModuliSpace.conflZeroMinus (κ := κ) (t := t) α =
        OkamotoModuliSpace.conflZeroPlus α := by
      apply Subtype.ext
      change Quotient.mk (bl8F2Setoid κ t) (.inl (conflZeroMinusChart κ t α)) =
        Quotient.mk (bl8F2Setoid κ t) (.inl (conflZeroPlusChart κ t α))
      congr 2; apply Bl8F2FinChart.ext <;> simp [conflZeroMinusChart, conflZeroPlusChart, hκ₀]
    rw [hpts, okamotoConnection_conflZeroPlus]
    ext i j; fin_cases i <;> fin_cases j <;> simp [conflZeroPlusOmega, conflZeroMinusOmega, hκ₀]
  · have hne : p1OfSlope (-κ.κ₀) ≠ p1OfSlope 0 :=
      fun h ↦ hκ₀ (neg_eq_zero.mp ((p1OfSlope_eq_iff _ _).mp h))
    change connectionOfCoords κ t (chartCoords (.inl (conflZeroMinusChart κ t α))) = _
    simp [chartCoords, conflZeroMinusChart, hne, p1Slope_p1OfSlope, connectionOfCoords]

@[simp] theorem okamotoConnection_conflOnePlus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflOnePlus α) = conflOnePlusOmega κ t α := by
  change connectionOfCoords κ t (chartCoords (.inl (conflOnePlusChart κ t α))) = _
  simp [chartCoords, conflOnePlusChart, p1Slope_p1OfSlope, connectionOfCoords]

@[simp] theorem okamotoConnection_conflOneMinus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflOneMinus α) = conflOneMinusOmega κ t α := by
  have hne : p1OfSlope (t : ℂ) ≠ p1OfSlope 0 := fun h ↦ t.ne_zero ((p1OfSlope_eq_iff _ _).mp h)
  change connectionOfCoords κ t (chartCoords (.inl (conflOneMinusChart κ t α))) = _
  simp [chartCoords, conflOneMinusChart, hne, p1Slope_p1OfSlope, connectionOfCoords]

@[simp] theorem okamotoConnection_conflInftyPlus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflInftyPlus α) = conflInftyPlusOmega κ t α := by
  change connectionOfCoords κ t (chartCoords (t := t) (.inr (conflInftyPlusChart κ α))) = _
  simp [chartCoords, conflInftyPlusChart, p1Slope_p1OfSlope, connectionOfCoords]

theorem okamotoConnection_conflInftyMinus (κ : SpectralData) (t : ℂˣ) (α : ℂ) :
    okamotoConnection κ t (OkamotoModuliSpace.conflInftyMinus α) = conflInftyMinusOmega κ t α := by
  by_cases hκInf : κ.κInf = 0
  · have hbm := (sub_eq_zero.mp ((inftyBranchPlus_sub_minus κ).trans hκInf)).symm
    have hpts : OkamotoModuliSpace.conflInftyMinus (κ := κ) (t := t) α =
        OkamotoModuliSpace.conflInftyPlus α := by
      apply Subtype.ext
      change Quotient.mk (bl8F2Setoid κ t) (.inr (conflInftyMinusChart κ α)) =
        Quotient.mk (bl8F2Setoid κ t) (.inr (conflInftyPlusChart κ α))
      congr 2; apply Bl8F2InfChart.ext <;> simp [conflInftyMinusChart, conflInftyPlusChart,
        hκInf, hbm]
    rw [hpts, okamotoConnection_conflInftyPlus]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conflInftyPlusOmega, conflInftyMinusOmega, hκInf, hbm]
  · have hne : p1OfSlope (inftyBranchMinus κ) ≠ p1OfSlope (inftyBranchPlus κ) := fun h ↦
      hκInf ((inftyBranchPlus_sub_minus κ) ▸ sub_eq_zero.mpr ((p1OfSlope_eq_iff _ _).mp h).symm)
    change connectionOfCoords κ t (chartCoords (t := t) (.inr (conflInftyMinusChart κ α))) = _
    simp [chartCoords, conflInftyMinusChart, hne, p1Slope_p1OfSlope, connectionOfCoords]

private theorem eval_diag_11_eq (a b c : ℂ) {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (RatFunc.C a / (RatFunc.X - 1) ^ 2 - RatFunc.C b / (RatFunc.X - 1) -
      RatFunc.C c / RatFunc.X : RatFunc ℂ).eval (RingHom.id ℂ) x =
      a / (x - 1) ^ 2 - b / (x - 1) - c / x := by
  have hx0r : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1r : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  have hr : (RatFunc.C a / (RatFunc.X - 1) ^ 2 - RatFunc.C b / (RatFunc.X - 1) -
      RatFunc.C c / RatFunc.X : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C a * Polynomial.X -
        Polynomial.C b * Polynomial.X * (Polynomial.X - 1) -
        Polynomial.C c * (Polynomial.X - 1) ^ 2) /
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X * (Polynomial.X - 1) ^ 2) := by
    simp only [map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp
  rw [(ratFunc_eval_eq_div_of_ne_zero hr (by simp [hx0, sub_ne_zero.mpr hx1])).2]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  field_simp [hx0, sub_ne_zero.mpr hx1]
private theorem eval_01_eq {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X : RatFunc ℂ).eval
      (RingHom.id ℂ) x = 1 / (x - 1) ^ 2 - 1 / (x - 1) + 1 / x := by
  have h := eval_diag_11_eq 1 1 (-1) hx0 hx1
  simp only [map_one, map_neg, neg_div, sub_neg_eq_add] at h; exact h
private theorem eval_linear_pole_eq (a b c r x : ℂ) (hxr : x - r ≠ 0) :
    (-RatFunc.C a * RatFunc.X + RatFunc.C b / (RatFunc.X - RatFunc.C r) +
      RatFunc.C c : RatFunc ℂ).eval (RingHom.id ℂ) x = -a * x + b / (x - r) + c := by
  have hxr' : (RatFunc.X : RatFunc ℂ) - RatFunc.C r ≠ 0 := ratFunc_X_sub_C_ne_zero r
  have hr : (-RatFunc.C a * RatFunc.X + RatFunc.C b / (RatFunc.X - RatFunc.C r) +
      RatFunc.C c : RatFunc ℂ) =
      algebraMap ℂ[X] (RatFunc ℂ) ((-Polynomial.C a * Polynomial.X + Polynomial.C c) *
        (Polynomial.X - Polynomial.C r) + Polynomial.C b) /
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C r) := by
    simp only [map_add, map_sub, map_mul, map_neg, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp; ring
  rw [(ratFunc_eval_eq_div_of_ne_zero hr (by simpa using hxr)).2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
  field_simp [hxr]; ring
private theorem pvOmegaZeroFun_entries_of_ne {κ : SpectralData} {t : ℂˣ} {q : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (pHat x : ℂ) :
    pvOmegaZeroFun κ t q pHat x 0 0 = 0 ∧
    pvOmegaZeroFun κ t q pHat x 0 1 = 1 / (x - 1) ^ 2 - 1 / (x - 1) + 1 / x ∧
    pvOmegaZeroFun κ t q pHat x 1 0 = -κ.rhoV * x + pHat / (x - q) + hatKFun κ t q pHat ∧
    pvOmegaZeroFun κ t q pHat x 1 1 =
      (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q) := by
  let q' : {z : ℂ // z ≠ 0 ∧ z ≠ 1} := ⟨q, hq0, hq1⟩
  have h := pvOmegaZeroFun_eq_eval κ t q' pHat x
  have h00 := congrFun (congrFun h 0) 0; have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0; have h11 := congrFun (congrFun h 1) 1
  rw [pvOmegaZeroEval_def] at h00 h01 h10 h11
  rw [← hatKFun_eq_hatK κ t q' pHat] at h10; exact ⟨h00, h01, h10, h11⟩

private theorem tendsto_pvOmegaZero_entries {κ : SpectralData} {t : ℂˣ} {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) {l : Filter ℂ} (hl : ∀ᶠ q in l, q ≠ 0 ∧ q ≠ 1)
    {pHat : ℂ → ℂ} {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h00 : M 0 0 = 0)
    (h01 : M 0 1 = 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X)
    (h10 : Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x 1 0) l
      (𝓝 (evalConnMatrix M x 1 0)))
    (h11 : Tendsto (fun q ↦ 1 / (x - q)) l
      (𝓝 ((t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - evalConnMatrix M x 1 1))) :
    Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x) l (𝓝 (evalConnMatrix M x)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · change Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x 0 0) l (𝓝 (evalConnMatrix M x 0 0))
    rw [evalConnMatrix_apply, h00, RatFunc.eval_zero]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [hl] with q hq
      exact (pvOmegaZeroFun_entries_of_ne (κ := κ) (t := t) hq.1 hq.2 (pHat q) x).1.symm)
  · change Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x 0 1) l (𝓝 (evalConnMatrix M x 0 1))
    rw [evalConnMatrix_apply, h01, eval_01_eq hx0 hx1]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [hl] with q hq
      exact (pvOmegaZeroFun_entries_of_ne (κ := κ) (t := t) hq.1 hq.2 (pHat q) x).2.1.symm)
  · exact h10
  · change Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x 1 1) l (𝓝 (evalConnMatrix M x 1 1))
    set c : ℂ := (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x
    have hsub : Tendsto (fun q ↦ c - 1 / (x - q)) l (𝓝 (evalConnMatrix M x 1 1)) := by
      simpa [sub_sub_cancel] using (tendsto_const_nhds (x := c)).sub h11
    exact hsub.congr' (by
      filter_upwards [hl] with q hq
      exact (pvOmegaZeroFun_entries_of_ne (κ := κ) (t := t) hq.1 hq.2 (pHat q) x).2.2.2.symm)

private theorem tendsto_pvOmegaZero_finite {κ : SpectralData} {t : ℂˣ} {q₀ x LK : ℂ}
    (hq₀ : q₀ = 0 ∨ q₀ = 1) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxq : x - q₀ ≠ 0)
    {pHat : ℂ → ℂ} {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h00 : M 0 0 = 0)
    (h01 : M 0 1 = 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X)
    (hM10 : evalConnMatrix M x 1 0 = -κ.rhoV * x + pHat q₀ / (x - q₀) + LK)
    (hM11 : evalConnMatrix M x 1 1 =
      (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q₀))
    (hpCont : ContinuousAt pHat q₀)
    (hK : Tendsto (fun q ↦ hatKFun κ t q (pHat q)) (𝓝[≠] q₀) (𝓝 LK)) :
    Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x) (𝓝[≠] q₀) (𝓝 (evalConnMatrix M x)) := by
  have hl : ∀ᶠ q : ℂ in 𝓝[≠] q₀, q ≠ 0 ∧ q ≠ 1 := by
    rcases hq₀ with rfl | rfl
    · exact Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds zero_ne_one))
    · exact Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero))
        self_mem_nhdsWithin
  refine tendsto_pvOmegaZero_entries hx0 hx1 hl h00 h01 ?_ ?_
  · rw [hM10]
    have hq_lim : Tendsto (fun q : ℂ ↦ pHat q / (x - q)) (𝓝[≠] q₀) (𝓝 (pHat q₀ / (x - q₀))) :=
      (hpCont.div ((continuous_const.sub continuous_id).continuousAt) hxq).tendsto.mono_left
        nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.add hq_lim).add hK).congr' (by
      filter_upwards [hl] with q hq
      exact (pvOmegaZeroFun_entries_of_ne (κ := κ) (t := t) hq.1 hq.2 (pHat q) x).2.2.1.symm)
  · rw [hM11, show (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x -
      ((t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - q₀)) = 1 / (x - q₀) by ring]
    exact (by fun_prop (disch := exact hxq) :
      ContinuousAt (fun q : ℂ ↦ 1 / (x - q)) q₀).tendsto.mono_left nhdsWithin_le_nhds

private theorem eval_11_zero {κ : SpectralData} {t : ℂˣ} {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h11 : M 1 1 = RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C (κ.κ₀ + 1) / RatFunc.X) {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    evalConnMatrix M x 1 1 =
      (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - 0) := by
  rw [evalConnMatrix_apply, h11, eval_diag_11_eq _ _ _ hx0 hx1]; field_simp [hx0]; ring
private theorem eval_11_one {κ : SpectralData} {t : ℂˣ} {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h11 : M 1 1 = RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 -
      RatFunc.C (κ.κ₁ + 1) / (RatFunc.X - 1) - RatFunc.C κ.κ₀ / RatFunc.X)
    {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    evalConnMatrix M x 1 1 =
      (t : ℂ) / (x - 1) ^ 2 - κ.κ₁ / (x - 1) - κ.κ₀ / x - 1 / (x - 1) := by
  rw [evalConnMatrix_apply, h11, eval_diag_11_eq _ _ _ hx0 hx1]
  field_simp [sub_ne_zero.mpr hx1]; ring
private theorem tendsto_pvOmegaZero_infty {κ : SpectralData} {t : ℂˣ} {x a c : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) {pHat : ℂ → ℂ} {M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)}
    (h00 : M 0 0 = 0)
    (h01 : M 0 1 = 1 / (RatFunc.X - 1) ^ 2 - 1 / (RatFunc.X - 1) + 1 / RatFunc.X)
    (h10M : M 1 0 = -RatFunc.C a * RatFunc.X + RatFunc.C c)
    (h11M : M 1 1 = RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
      RatFunc.C κ.κ₀ / RatFunc.X)
    (h10 : Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x 1 0) (cocompact ℂ) (𝓝 (-a * x + c))) :
    Tendsto (fun q ↦ pvOmegaZeroFun κ t q (pHat q) x) (cocompact ℂ) (𝓝 (evalConnMatrix M x)) := by
  have hl : ∀ᶠ q : ℂ in cocompact ℂ, q ≠ 0 ∧ q ≠ 1 := Filter.Eventually.mono
    (Filter.mem_cocompact.mpr ⟨({0, 1} : Set ℂ), isCompact_singleton.insert 0, fun _ h ↦ h⟩)
    fun q hq ↦ ⟨fun h ↦ hq (by simp [h]), fun h ↦ hq (by simp [h])⟩
  refine tendsto_pvOmegaZero_entries hx0 hx1 hl h00 h01 ?_ ?_
  · rw [evalConnMatrix_apply, h10M]
    have hlin := eval_linear_pole_eq a 0 c 0 x (by simpa using hx0)
    rw [show -RatFunc.C a * RatFunc.X + RatFunc.C c =
      -RatFunc.C a * RatFunc.X + RatFunc.C 0 / (RatFunc.X - RatFunc.C 0) + RatFunc.C c by simp]
    rw [hlin, zero_div, add_zero]; exact h10
  · rw [evalConnMatrix_apply, h11M, eval_diag_11_eq _ _ _ hx0 hx1, sub_self]
    have hinv : Tendsto (fun w : ℂ ↦ 1 / w) (cocompact ℂ) (𝓝 0) := by
      simp only [one_div]; rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    exact hinv.comp (Homeomorph.subLeft x).isClosedEmbedding.tendsto_cocompact

/-- Confluence limit `q → 0` along `pHat = α q` matches
`okamotoConnection κ t (.conflZeroPlus α)`. -/
theorem okamotoConnection_tendsto_zeroPlus (κ : SpectralData) (t : ℂˣ) (α : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * q) x) (𝓝[≠] 0)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflZeroPlus α)) x)) := by
  rw [okamotoConnection_conflZeroPlus]
  have hx0' : x - 0 ≠ 0 := by simpa using hx0
  exact tendsto_pvOmegaZero_finite (Or.inl rfl) hx0 hx1 hx0' rfl rfl
    (by simpa [evalConnMatrix_apply, conflZeroPlusOmega] using
      eval_linear_pole_eq κ.rhoV 0 (κ.κ₀ * α) 0 x hx0')
    (eval_11_zero rfl hx0 hx1) (by fun_prop) (confl_zero_tendsto_plus κ t α)

/-- Confluence limit `q → 0` along `pHat = α q - κ₀` matches
`okamotoConnection κ t (.conflZeroMinus α)`. -/
theorem okamotoConnection_tendsto_zeroMinus (κ : SpectralData) (t : ℂˣ) (α : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * q - κ.κ₀) x) (𝓝[≠] 0)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflZeroMinus α)) x)) := by
  rw [okamotoConnection_conflZeroMinus]
  have hx0' : x - 0 ≠ 0 := by simpa using hx0
  refine tendsto_pvOmegaZero_finite (Or.inl rfl) hx0 hx1 hx0' rfl rfl ?_
    (eval_11_zero rfl hx0 hx1) (by fun_prop) (confl_zero_tendsto_minus κ t α)
  simp only [evalConnMatrix_apply, conflZeroMinusOmega, Matrix.of_apply]
  rw [show -RatFunc.C κ.rhoV * RatFunc.X - RatFunc.C κ.κ₀ / RatFunc.X +
      RatFunc.C (2 * κ.κ₀ ^ 2 + (-α + (t : ℂ) + κ.κ₁) * κ.κ₀) =
    -RatFunc.C κ.rhoV * RatFunc.X + RatFunc.C (-κ.κ₀) / (RatFunc.X - RatFunc.C 0) +
      RatFunc.C (2 * κ.κ₀ ^ 2 + (-α + (t : ℂ) + κ.κ₁) * κ.κ₀) by simp; ring]
  rw [eval_linear_pole_eq _ _ _ 0 x hx0']; simp only [mul_zero, zero_sub]

/-- Confluence limit `q → 1` along `pHat = α (q - 1)²` matches
`okamotoConnection κ t (.conflOnePlus α)`. -/
theorem okamotoConnection_tendsto_onePlus (κ : SpectralData) (t : ℂˣ) (α : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * (q - 1) ^ 2) x) (𝓝[≠] 1)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflOnePlus α)) x)) := by
  rw [okamotoConnection_conflOnePlus]
  have hx1' := sub_ne_zero.mpr hx1
  exact tendsto_pvOmegaZero_finite (Or.inr rfl) hx0 hx1 hx1' rfl rfl
    (by simpa [evalConnMatrix_apply, conflOnePlusOmega] using
      eval_linear_pole_eq κ.rhoV 0 (-(t : ℂ) * α + κ.rhoV) 1 x hx1')
    (eval_11_one rfl hx0 hx1) (by fun_prop) (confl_one_tendsto_plus κ t α)

/-- Confluence limit `q → 1` along `pHat = α (q - 1)² + (t - κ₁)(q - 1) + t` matches
`okamotoConnection κ t (.conflOneMinus α)`. -/
theorem okamotoConnection_tendsto_oneMinus (κ : SpectralData) (t : ℂˣ) (α : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto
      (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * (q - 1) ^ 2 + ((t : ℂ) - κ.κ₁) * (q - 1) + (t : ℂ)) x)
      (𝓝[≠] 1)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflOneMinus α)) x)) := by
  rw [okamotoConnection_conflOneMinus]
  have hx1' := sub_ne_zero.mpr hx1
  refine tendsto_pvOmegaZero_finite (Or.inr rfl) hx0 hx1 hx1' rfl rfl ?_
    (eval_11_one rfl hx0 hx1) (by fun_prop) (confl_one_tendsto_minus κ t α)
  simp only [evalConnMatrix_apply, conflOneMinusOmega, Matrix.of_apply]
  rw [show RatFunc.X - 1 = RatFunc.X - RatFunc.C (1 : ℂ) by simp,
    eval_linear_pole_eq _ _ _ 1 x hx1']
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, zero_add]

/-- Confluence limit `q → ∞` along `pHat = β_+ q² + α q + γ` matches
`okamotoConnection κ t (.conflInftyPlus α)`. -/
theorem okamotoConnection_tendsto_inftyPlus (κ : SpectralData) (t : ℂˣ) (α γ : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (inftyBranchPlus κ * q ^ 2 + α * q + γ) x)
      (cocompact ℂ)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflInftyPlus α)) x)) := by
  rw [okamotoConnection_conflInftyPlus]
  exact tendsto_pvOmegaZero_infty hx0 hx1 rfl rfl rfl rfl
    (by simpa [add_assoc, sub_eq_add_neg] using confl_infty_tendsto_plus κ t α γ x)

/-- Confluence limit `q → ∞` along `pHat = β_- q² + α q + γ` matches
`okamotoConnection κ t (.conflInftyMinus α)`. -/
theorem okamotoConnection_tendsto_inftyMinus (κ : SpectralData) (t : ℂˣ) (α γ : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (inftyBranchMinus κ * q ^ 2 + α * q + γ) x)
      (cocompact ℂ)
      (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflInftyMinus α)) x)) := by
  rw [okamotoConnection_conflInftyMinus]
  exact tendsto_pvOmegaZero_infty hx0 hx1 rfl rfl rfl rfl
    (by simpa [add_assoc, sub_eq_add_neg] using confl_infty_tendsto_minus κ t α γ x)

private theorem ratFunc_neg_inv_X_sub_C_inj {a b : ℂ}
    (h : -1 / (RatFunc.X - RatFunc.C a) = -1 / (RatFunc.X - RatFunc.C b)) : a = b := by
  have ha := ratFunc_X_sub_C_ne_zero a; have hb := ratFunc_X_sub_C_ne_zero b
  have hmul : -(RatFunc.X - RatFunc.C b) = -(RatFunc.X - RatFunc.C a) := by
    field_simp [ha, hb] at h; exact h
  exact RatFunc.C_injective (by linear_combination -hmul)
private theorem ratFunc_neg_inv_X_sub_C_ne_zero (a : ℂ) :
    (-1 / (RatFunc.X - RatFunc.C a) : RatFunc ℂ) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr one_ne_zero) (ratFunc_X_sub_C_ne_zero a)
private theorem ratFunc_lin_pole_eq {a₁ a₂ r₁ r₂ b₁ b₂ c : ℂ}
    (h : -RatFunc.C a₁ * RatFunc.X + RatFunc.C r₁ / (RatFunc.X - RatFunc.C c) + RatFunc.C b₁ =
      -RatFunc.C a₂ * RatFunc.X + RatFunc.C r₂ / (RatFunc.X - RatFunc.C c) + RatFunc.C b₂) :
    a₁ = a₂ ∧ r₁ = r₂ ∧ b₁ = b₂ := by
  have hxc := ratFunc_X_sub_C_ne_zero c
  have hmul : (-RatFunc.C a₁ * RatFunc.X + RatFunc.C r₁ / (RatFunc.X - RatFunc.C c) +
        RatFunc.C b₁) * (RatFunc.X - RatFunc.C c) =
      (-RatFunc.C a₂ * RatFunc.X + RatFunc.C r₂ / (RatFunc.X - RatFunc.C c) +
        RatFunc.C b₂) * (RatFunc.X - RatFunc.C c) := by rw [h]
  rw [add_mul, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hxc, div_mul_cancel₀ _ hxc] at hmul
  have hp := IsFractionRing.injective ℂ[X] (RatFunc ℂ) (show algebraMap ℂ[X] (RatFunc ℂ)
      (Polynomial.C (-a₁) * Polynomial.X ^ 2 + Polynomial.C (b₁ + a₁ * c) * Polynomial.X +
        Polynomial.C (r₁ - b₁ * c)) =
      algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.C (-a₂) * Polynomial.X ^ 2 + Polynomial.C (b₂ + a₂ * c) * Polynomial.X +
          Polynomial.C (r₂ - b₂ * c)) by
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
    linear_combination hmul)
  have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hp
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hp
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hp
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨hc2, by linear_combination hc0 + c * (hc1 - c * hc2), by linear_combination hc1 - c * hc2⟩
private theorem ratFunc_lin_eq {a₁ a₂ b₁ b₂ : ℂ}
    (h : -RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁ = -RatFunc.C a₂ * RatFunc.X + RatFunc.C b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hp := ratFunc_lin_pole_eq (c := 0) (r₁ := 0) (r₂ := 0)
    (by simp only [map_zero, zero_div, add_zero]; exact h)
  exact ⟨hp.1, hp.2.2⟩
private theorem ratFunc_lin_ne_lin_pole {a₁ a₂ r b₁ b₂ c : ℂ} (hr : r ≠ 0)
    (h : -RatFunc.C a₁ * RatFunc.X + RatFunc.C b₁ =
      -RatFunc.C a₂ * RatFunc.X + RatFunc.C r / (RatFunc.X - RatFunc.C c) + RatFunc.C b₂) :
    False :=
  hr (ratFunc_lin_pole_eq (a₁ := a₁) (a₂ := a₂) (r₁ := 0) (r₂ := r) (b₁ := b₁) (b₂ := b₂) (c := c)
    (by simp only [map_zero, zero_div, add_zero]; exact h)).2.1.symm
private def baseEntry11 (κ : SpectralData) (t : ℂˣ) : RatFunc ℂ :=
  RatFunc.C (t : ℂ) / (RatFunc.X - 1) ^ 2 - RatFunc.C κ.κ₁ / (RatFunc.X - 1) -
    RatFunc.C κ.κ₀ / RatFunc.X
private theorem diff11_of_coords (κ : SpectralData) (t : ℂˣ)
    (c : ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ)) :
    connectionOfCoords κ t c 1 1 - baseEntry11 κ t = match c with
      | .inl (q, _) => -1 / (RatFunc.X - RatFunc.C q.1)
      | .inr (0, _) | .inr (1, _) => -1 / (RatFunc.X - RatFunc.C 0)
      | .inr (2, _) | .inr (3, _) => -1 / (RatFunc.X - RatFunc.C 1)
      | .inr (4, _) | .inr (5, _) => 0 := by
  have hx0 : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := ratFunc_X_sub_one_ne_zero
  rcases c with ⟨q, pHat⟩ | ⟨i, α⟩
  · simp only [connectionOfCoords, pvOmegaZero_one_one, baseEntry11]; ring
  · fin_cases i <;>
      simp only [connectionOfCoords, conflZeroPlusOmega, conflZeroMinusOmega, conflOnePlusOmega,
        conflOneMinusOmega, conflInftyPlusOmega, conflInftyMinusOmega, Matrix.of_apply, baseEntry11,
        map_add, map_one, map_zero, sub_zero] <;> field_simp <;> ring
private theorem connectionOfCoords_zero_inj {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) (t : ℂˣ)
    {i₁ i₂ : Fin 6} (hi₁ : i₁ = 0 ∨ i₁ = 1) (hi₂ : i₂ = 0 ∨ i₂ = 1) {α₁ α₂ : ℂ}
    (h10 : connectionOfCoords κ t (.inr (i₁, α₁)) 1 0 =
      connectionOfCoords κ t (.inr (i₂, α₂)) 1 0) : i₁ = i₂ ∧ α₁ = α₂ := by
  have h0m : ∀ u : RatFunc ℂ, u - RatFunc.C κ.κ₀ / RatFunc.X =
      u + RatFunc.C (-κ.κ₀) / (RatFunc.X - RatFunc.C 0) := fun u ↦ by simp; ring
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;>
    simp only [connectionOfCoords, conflZeroPlusOmega, conflZeroMinusOmega, Matrix.of_apply] at h10
  · exact ⟨rfl, mul_left_cancel₀ hκ₀ (ratFunc_lin_eq h10).2⟩
  · rw [h0m] at h10; exact (ratFunc_lin_ne_lin_pole (neg_ne_zero.mpr hκ₀) h10).elim
  · rw [h0m] at h10; exact (ratFunc_lin_ne_lin_pole (neg_ne_zero.mpr hκ₀) h10.symm).elim
  · rw [h0m] at h10
    exact ⟨rfl, mul_left_cancel₀ (neg_ne_zero.mpr hκ₀)
      (by linear_combination (ratFunc_lin_pole_eq h10).2.2)⟩
private theorem connectionOfCoords_one_inj (κ : SpectralData) (t : ℂˣ)
    {i₁ i₂ : Fin 6} (hi₁ : i₁ = 2 ∨ i₁ = 3) (hi₂ : i₂ = 2 ∨ i₂ = 3) {α₁ α₂ : ℂ}
    (h10 : connectionOfCoords κ t (.inr (i₁, α₁)) 1 0 =
      connectionOfCoords κ t (.inr (i₂, α₂)) 1 0) : i₁ = i₂ ∧ α₁ = α₂ := by
  have h1m : (RatFunc.X : RatFunc ℂ) - 1 = RatFunc.X - RatFunc.C 1 := by simp
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;>
    simp only [connectionOfCoords, conflOnePlusOmega, conflOneMinusOmega, Matrix.of_apply] at h10
  · exact ⟨rfl, mul_left_cancel₀ (neg_ne_zero.mpr t.ne_zero)
      (by linear_combination (ratFunc_lin_eq h10).2)⟩
  · rw [h1m] at h10; exact (ratFunc_lin_ne_lin_pole t.ne_zero h10).elim
  · rw [h1m] at h10; exact (ratFunc_lin_ne_lin_pole t.ne_zero h10.symm).elim
  · rw [h1m] at h10
    exact ⟨rfl, mul_left_cancel₀ t.ne_zero (by linear_combination (ratFunc_lin_pole_eq h10).2.2)⟩
private theorem connectionOfCoords_infty_inj {κ : SpectralData} (hκInf : κ.κInf ≠ 0) (t : ℂˣ)
    {i₁ i₂ : Fin 6} (hi₁ : i₁ = 4 ∨ i₁ = 5) (hi₂ : i₂ = 4 ∨ i₂ = 5) {α₁ α₂ : ℂ}
    (h10 : connectionOfCoords κ t (.inr (i₁, α₁)) 1 0 =
      connectionOfCoords κ t (.inr (i₂, α₂)) 1 0) : i₁ = i₂ ∧ α₁ = α₂ := by
  rcases hi₁ with rfl | rfl <;> rcases hi₂ with rfl | rfl <;>
    simp only [connectionOfCoords, conflInftyPlusOmega, conflInftyMinusOmega,
      Matrix.of_apply] at h10 <;> have hp := ratFunc_lin_eq h10
  · exact ⟨rfl, mul_left_cancel₀ hκInf (by linear_combination hp.2)⟩
  · exact absurd (by rw [← inftyBranchPlus_sub_minus κ]; linear_combination hp.1) hκInf
  · exact absurd (by rw [← inftyBranchPlus_sub_minus κ]; linear_combination -hp.1) hκInf
  · exact ⟨rfl, mul_left_cancel₀ (neg_ne_zero.mpr hκInf) (by linear_combination hp.2)⟩

private theorem connectionOfCoords_injective {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0)
    (hκInf : κ.κInf ≠ 0) (t : ℂˣ) : Function.Injective (connectionOfCoords κ t) := by
  intro c₁ c₂ h
  have h11 : connectionOfCoords κ t c₁ 1 1 - baseEntry11 κ t =
      connectionOfCoords κ t c₂ 1 1 - baseEntry11 κ t := by rw [congrArg (fun M ↦ M 1 1) h]
  have h10 : connectionOfCoords κ t c₁ 1 0 = connectionOfCoords κ t c₂ 1 0 :=
    congrArg (fun M ↦ M 1 0) h
  rw [diff11_of_coords, diff11_of_coords] at h11
  rcases c₁ with ⟨q₁, p₁⟩ | ⟨i₁, α₁⟩ <;> rcases c₂ with ⟨q₂, p₂⟩ | ⟨i₂, α₂⟩
  · obtain rfl : q₁ = q₂ := Subtype.ext (ratFunc_neg_inv_X_sub_C_inj h11)
    simp only [connectionOfCoords, pvOmegaZero_one_zero] at h10
    rw [(ratFunc_lin_pole_eq h10).2.1]
  · exfalso; fin_cases i₂ <;> first
      | exact q₁.2.1 (ratFunc_neg_inv_X_sub_C_inj h11)
      | exact q₁.2.2 (ratFunc_neg_inv_X_sub_C_inj h11)
      | exact ratFunc_neg_inv_X_sub_C_ne_zero q₁.1 h11
  · exfalso; fin_cases i₁ <;> first
      | exact q₂.2.1 (ratFunc_neg_inv_X_sub_C_inj h11).symm
      | exact q₂.2.2 (ratFunc_neg_inv_X_sub_C_inj h11).symm
      | exact ratFunc_neg_inv_X_sub_C_ne_zero q₂.1 h11.symm
  · suffices hpair : i₁ = i₂ ∧ α₁ = α₂ by rw [hpair.1, hpair.2]
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at h11 <;> first
      | exact absurd h11 (ratFunc_neg_inv_X_sub_C_ne_zero _)
      | exact absurd h11.symm (ratFunc_neg_inv_X_sub_C_ne_zero _)
      | exact absurd (ratFunc_neg_inv_X_sub_C_inj h11) zero_ne_one
      | exact absurd (ratFunc_neg_inv_X_sub_C_inj h11) one_ne_zero
      | exact connectionOfCoords_zero_inj hκ₀ t (by decide) (by decide) h10
      | exact connectionOfCoords_one_inj κ t (by decide) (by decide) h10
      | exact connectionOfCoords_infty_inj hκInf t (by decide) (by decide) h10

/-- Injectivity of `okamotoConnection κ t` whenever `κ.κ₀ ≠ 0` and `κ.κInf ≠ 0`. -/
theorem okamotoConnection_injective_of_ne_zero {κ : SpectralData}
    (hκ₀ : κ.κ₀ ≠ 0) (hκInf : κ.κInf ≠ 0) (t : ℂˣ) :
    Function.Injective (okamotoConnection κ t) := fun _ _ h ↦
  (okamotoModuliSpaceEquiv hκ₀ hκInf t).injective (connectionOfCoords_injective hκ₀ hκInf t h)

/-- Injectivity of `okamotoConnection κ t : OkamotoModuliSpace κ t → M₂(ℂ(x))` for every
generic spectral parameter `κ.IsGeneric` and `t : ℂˣ`. -/
theorem okamotoConnection_injective_of_isGeneric {κ : SpectralData} (hκ : κ.IsGeneric)
    (t : ℂˣ) : Function.Injective (okamotoConnection κ t) := by
  have hκ' := (isGenericSpectralData_def κ).mp hκ
  exact okamotoConnection_injective_of_ne_zero
    (fun h0 ↦ hκ'.1 ⟨0, by simpa using h0⟩) (fun h0 ↦ hκ'.2.2.1 ⟨0, by simpa using h0⟩) t

/-- **Corollary 2.3 (`\label{okmodsp}`, `main.tex` lines 706–715):**
For fixed `t ∈ ℂˣ` and generic spectral data `κ.IsGeneric`, the moduli space of PV-type
connections is realized as `OkamotoModuliSpace κ t = Bl₈(𝔽₂) \ Ok^V`, decomposing into the open
stratum `(ℂ \ {0, 1}) × ℂ` and six confluent exceptional lines `E₀±, E₁±, E_∞±`, injecting
into rational connection matrices via `okamotoConnection`, recovering the six Theorem 2.2
confluence limits, and carrying the anticanonical `D₅⁽¹⁾` divisor `Ok^V = -K_{Bl₈(𝔽₂)}` of
self-intersection `0`. -/
theorem corollary_2_3_okamotoModuliSpace {κ : SpectralData} (hκ : κ.IsGeneric) (t : ℂˣ) :
    Function.Surjective (bl8F2Proj (κ := κ) (t := t)) ∧
    Nonempty (OkamotoModuliSpace κ t ≃ ({z : ℂ // z ≠ 0 ∧ z ≠ 1} × ℂ) ⊕ (Fin 6 × ℂ)) ∧
    Function.Injective (okamotoConnection κ t) ∧
    (∀ q pHat, okamotoConnection κ t (OkamotoModuliSpace.openPt q pHat) = pvOmegaZero κ t q pHat) ∧
    (∀ α {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * q) x) (𝓝[≠] 0)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflZeroPlus α)) x))) ∧
    (∀ α {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * q - κ.κ₀) x) (𝓝[≠] 0)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflZeroMinus α)) x))) ∧
    (∀ α {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (α * (q - 1) ^ 2) x) (𝓝[≠] 1)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflOnePlus α)) x))) ∧
    (∀ α {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦
          pvOmegaZeroFun κ t q (α * (q - 1) ^ 2 + ((t : ℂ) - κ.κ₁) * (q - 1) + (t : ℂ)) x)
        (𝓝[≠] 1)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflOneMinus α)) x))) ∧
    (∀ α γ {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (inftyBranchPlus κ * q ^ 2 + α * q + γ) x)
        (cocompact ℂ)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflInftyPlus α)) x))) ∧
    (∀ α γ {x : ℂ}, x ≠ 0 → x ≠ 1 →
      Tendsto (fun q : ℂ ↦ pvOmegaZeroFun κ t q (inftyBranchMinus κ * q ^ 2 + α * q + γ) x)
        (cocompact ℂ)
        (𝓝 (evalConnMatrix (okamotoConnection κ t (OkamotoModuliSpace.conflInftyMinus α)) x))) ∧
    okamotoDivisorPV = -ruledBlowupCanonical 2 0 8 ∧
    bl8F2Form okamotoDivisorPV okamotoDivisorPV = 0 := by
  have hκ' := (isGenericSpectralData_def κ).mp hκ
  exact ⟨bl8F2Proj_surjective κ t,
    ⟨okamotoModuliSpaceEquiv
      (fun h0 ↦ hκ'.1 ⟨0, by simpa using h0⟩)
      (fun h0 ↦ hκ'.2.2.1 ⟨0, by simpa using h0⟩) t⟩,
    okamotoConnection_injective_of_isGeneric hκ t,
    okamotoConnection_openPt κ t,
    fun α _ hx0 hx1 ↦ okamotoConnection_tendsto_zeroPlus κ t α hx0 hx1,
    fun α _ hx0 hx1 ↦ okamotoConnection_tendsto_zeroMinus κ t α hx0 hx1,
    fun α _ hx0 hx1 ↦ okamotoConnection_tendsto_onePlus κ t α hx0 hx1,
    fun α _ hx0 hx1 ↦ okamotoConnection_tendsto_oneMinus κ t α hx0 hx1,
    fun α γ _ hx0 hx1 ↦ okamotoConnection_tendsto_inftyPlus κ t α γ hx0 hx1,
    fun α γ _ hx0 hx1 ↦ okamotoConnection_tendsto_inftyMinus κ t α γ hx0 hx1,
    okamotoDivisorPV_eq_neg_canonical.1, okamotoDivisorPV_eq_neg_canonical.2.1⟩

end

end Papers.arxiv_2511_04561
