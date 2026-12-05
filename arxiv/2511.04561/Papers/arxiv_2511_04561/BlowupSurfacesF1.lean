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

public import Papers.arxiv_2511_04561.ThreefoldContraction

import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Blow-ups of the First Hirzebruch Surface `𝔽₁`: `Bl₂(𝔽₁)`, `Bl₄(𝔽₁)`, and `Bl₂₊₂(𝔽₁)`

Constructs the projective line helpers, `HirzebruchSurface` base automorphisms
(`hirzebruchSwapBase`, `hirzebruchShiftBase`), and genuine blown-up surfaces over
`HirzebruchSurface 1` (`𝔽₁`) used for the special fibers of `BlowupThreefoldXTilde`:

1. **Projective line and `HirzebruchSurface` automorphisms:** `p1OfComplex`,
   `hirzebruchSwapBase`, and `hirzebruchShiftBase`.
2. **Double blow-up `Bl2F1 a₁ a₂` (`Bl₂(𝔽₁)`):** 2-point blow-up at `((false, 0), [1 : a₁])`
   and `((false, 0), [1 : a₂])` with blow-down `bl2F1Proj`.
3. **Four-point blow-up `Bl4F1 a₁ a₂ b₁ b₂` (`Bl₄(𝔽₁)`):** genuine blow-up of
   `HirzebruchSurface 1` at two points `((false, 0), [1 : a₁])`, `((false, 0), [1 : a₂])` on the
   `z = 0` fiber and two points `((true, 0), [1 : b₁])`, `((true, 0), [1 : b₂])` on the `w = 0`
   fiber, with surjective blow-down `bl4F1Proj` bijective off the four centers.
4. **Iterated `2 + 2` blow-up `Bl2InfNearF1 a₁ a₂ s₁ s₂` (`Bl₂₊₂(𝔽₁)`):** genuine 2-stage
   iterated blow-up of `HirzebruchSurface 1` at `((false, 0), [1 : a₁])` (infinitely near slope
   `s₁`) and `((false, 0), [1 : a₂])` (infinitely near slope `s₂`), with surjective blow-down
   `bl2InfNearF1Proj` bijective off the two base centers.
-/

public section

open Complex Matrix
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### 1. Projective Line Helpers and `HirzebruchSurface` Base Automorphisms -/

/-- Affine embedding `ℂ → ℙ¹_ℂ`, sending `t ↦ [t : 1]`. -/
def p1OfComplex (t : ℂ) : P1Point :=
  mkP1 ![t, 1] (mkP1_z_one_ne_zero t)

theorem p1OfComplex_def (t : ℂ) :
    p1OfComplex t = mkP1 ![t, 1] (mkP1_z_one_ne_zero t) := by rfl

theorem p1OfComplex_injective : Function.Injective p1OfComplex := by
  intro a b h
  rw [p1OfComplex_def, p1OfComplex_def, mkP1_eq_iff_cross] at h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul] at h
  exact h

theorem p1OfComplex_zero : p1OfComplex 0 = p1Zero := by
  rw [p1OfComplex_def, p1Zero_def, mkP1_eq_iff_cross]; simp

theorem p1OfComplex_one : p1OfComplex 1 = p1One := by
  rw [p1OfComplex_def, p1One_def, mkP1_eq_iff_cross]; simp

theorem p1OfComplex_ne_zero {t : ℂ} (ht : t ≠ 0) : p1OfComplex t ≠ p1Zero := by
  rw [← p1OfComplex_zero]
  exact fun h ↦ ht (p1OfComplex_injective h)

theorem p1OfComplex_ne_inf (t : ℂ) : p1OfComplex t ≠ p1Inf := by
  intro h
  rw [p1OfComplex_def, p1Inf_def, mkP1_eq_iff_cross] at h
  simp at h

theorem p1Point_eq_cases (z : P1Point) :
    z = p1Zero ∨ z = p1Inf ∨ ∃ t : ℂˣ, z = p1OfComplex t := by
  have hz_mk : z = mkP1 z.rep z.rep_ne_zero := by rw [mkP1_def]; exact z.mk_rep.symm
  by_cases hz1 : z.rep 1 = 0
  · right; left
    calc z = mkP1 z.rep z.rep_ne_zero := hz_mk
      _ = p1Inf := by rw [p1Inf_def, mkP1_eq_iff_cross]; simp [hz1]
  · by_cases hz0 : z.rep 0 = 0
    · left
      calc z = mkP1 z.rep z.rep_ne_zero := hz_mk
        _ = p1Zero := by rw [p1Zero_def, mkP1_eq_iff_cross]; simp [hz0]
    · right; right
      refine ⟨Units.mk0 (z.rep 0 / z.rep 1) (div_ne_zero hz0 hz1), ?_⟩
      calc z = mkP1 z.rep z.rep_ne_zero := hz_mk
        _ = p1OfComplex (z.rep 0 / z.rep 1) := by
          rw [p1OfComplex_def, mkP1_eq_iff_cross]
          simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
          field_simp [hz1]

private theorem rep_mkP1_bs (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

private theorem p1_rep_fst_ne_zero_bs {p : P1Point} (h1 : p.rep 1 = 0) : p.rep 0 ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1_rep_snd_ne_zero_bs {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1Zero_rep_bs {p : P1Point} (h : p = p1Zero) : p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk, p1_rep_snd_ne_zero_bs (by simpa using hmk)⟩

private theorem eq_p1Slope_iff_rep_bs {p : P1Point} (s : ℂ) :
    p = mkP1 ![1, s] (mkP1_one_w_ne_zero s) ↔ p.rep 1 = s * p.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm, mul_comm]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private theorem p1_eq_iff_rep_cross_bs {p q : P1Point} :
    p = q ↔ p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep, ← mkP1_def, ← mkP1_def]
  exact mkP1_eq_iff_cross

private theorem p1_unique_of_cross_bs {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0) {e₁ e₂ : P1Point}
    (h₁ : a * e₁.rep 1 = b * e₁.rep 0) (h₂ : a * e₂.rep 1 = b * e₂.rep 0) : e₁ = e₂ := by
  rw [p1_eq_iff_rep_cross_bs]
  rcases hab with ha | hb
  · exact mul_left_cancel₀ ha (by linear_combination e₁.rep 0 * h₂ - e₂.rep 0 * h₁)
  · exact mul_left_cancel₀ hb (by linear_combination e₁.rep 1 * h₂ - e₂.rep 1 * h₁)

private def mkP1Cross_bs (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    {e : P1Point // a * e.rep 1 = b * e.rep 0} :=
  have hne : (![a, b] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ hab.elim
    (fun ha ↦ ha (by simpa using congrFun h0 0)) (fun hb ↦ hb (by simpa using congrFun h0 1))
  ⟨mkP1 ![a, b] hne, by
    obtain ⟨c, -, hc⟩ := rep_mkP1_bs ![a, b] hne
    rw [congrFun hc 0, congrFun hc 1]; simp; ring⟩

private theorem scaleP1First_inv_self_bs {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    scaleP1First c⁻¹ (scaleP1First c p) = p := by
  rw [scaleP1First_mul (inv_ne_zero hc) hc, inv_mul_cancel₀ hc, scaleP1First_one]

private theorem scaleP1First_inj_bs {c : ℂ} (hc : c ≠ 0) {p₁ p₂ : P1Point}
    (h : scaleP1First c p₁ = scaleP1First c p₂) : p₁ = p₂ := by
  have h' := congrArg (scaleP1First c⁻¹) h
  rwa [scaleP1First_inv_self_bs hc, scaleP1First_inv_self_bs hc] at h'

/-- Involution on `HirzebruchSurface n` exchanging the two base charts `false ↔ true` via
`z ↔ w = z` (`0 ↔ ∞` on the base `ℙ¹_ℂ`). -/
def hirzebruchSwapBase {n : ℤ} : HirzebruchSurface n ≃ HirzebruchSurface n where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (hirzebruchSetoid n) ((!a.1.1, a.1.2), a.2))
    (fun a b h ↦ Quotient.sound (by
      rcases h with ⟨hb, hz, hp⟩ | ⟨hne, ha0, hbz, hbp⟩
      · exact Or.inl ⟨congrArg (!·) hb, hz, hp⟩
      · exact Or.inr ⟨fun heq ↦ hne (Bool.not_inj heq), ha0, hbz, hbp⟩))
  invFun := Quotient.lift (fun a ↦ Quotient.mk (hirzebruchSetoid n) ((!a.1.1, a.1.2), a.2))
    (fun a b h ↦ Quotient.sound (by
      rcases h with ⟨hb, hz, hp⟩ | ⟨hne, ha0, hbz, hbp⟩
      · exact Or.inl ⟨congrArg (!·) hb, hz, hp⟩
      · exact Or.inr ⟨fun heq ↦ hne (Bool.not_inj heq), ha0, hbz, hbp⟩))
  left_inv := Quotient.ind fun a ↦ by simp
  right_inv := Quotient.ind fun a ↦ by simp

@[simp] theorem hirzebruchSwapBase_mk {n : ℤ} (b : Bool) (z : ℂ) (p : P1Point) :
    hirzebruchSwapBase (Quotient.mk (hirzebruchSetoid n) ((b, z), p)) =
      Quotient.mk (hirzebruchSetoid n) ((!b, z), p) := by rfl

@[simp] theorem hirzebruchSwapBase_symm_mk {n : ℤ} (b : Bool) (z : ℂ) (p : P1Point) :
    hirzebruchSwapBase.symm (Quotient.mk (hirzebruchSetoid n) ((b, z), p)) =
      Quotient.mk (hirzebruchSetoid n) ((!b, z), p) := by rfl

private def hirzShiftPre (c : ℂ) : (Bool × ℂ) × P1Point → HirzebruchSurface 1
  | ((false, z), p) => Quotient.mk (hirzebruchSetoid 1) ((false, z + c), p)
  | ((true, w), p) => by
      classical
      exact if 1 + c * w = 0 then
        Quotient.mk (hirzebruchSetoid 1) ((false, 0), scaleP1First w p)
      else
        Quotient.mk (hirzebruchSetoid 1) ((true, w / (1 + c * w)), scaleP1First (1 + c * w) p)

private theorem hirzShiftPre_glue (c : ℂ) {z w : ℂ} {p q : P1Point}
    (hz : z ≠ 0) (hw : w = z⁻¹) (hq : q = scaleP1First (z ^ (1 : ℤ)) p) :
    hirzShiftPre c ((false, z), p) = hirzShiftPre c ((true, w), q) := by
  classical
  dsimp only [hirzShiftPre]
  have hcw_eq : 1 + c * w = (z + c) * z⁻¹ := by rw [hw]; field_simp [hz]
  split_ifs with hcw
  · have hzc : z + c = 0 := (mul_eq_zero.mp (hcw_eq.symm.trans hcw)).resolve_right (inv_ne_zero hz)
    rw [hzc, hw, hq, zpow_one, scaleP1First_inv_self_bs hz]
  · have hzc : z + c ≠ 0 := fun h ↦ hcw (by rw [hcw_eq, h, zero_mul])
    apply Quotient.sound
    refine Or.inr ⟨Bool.false_ne_true, hzc, ?_, ?_⟩
    · rw [hcw_eq, hw]; field_simp [hz, hzc]
    · rw [hq, zpow_one, zpow_one, scaleP1First_mul hcw hz]
      rw [hw]; field_simp [hz]

private def hirzShiftLift (c : ℂ) : HirzebruchSurface 1 → HirzebruchSurface 1 :=
  Quotient.lift (hirzShiftPre c) (fun a b h ↦ by
    rcases a with ⟨⟨ba, za⟩, pa⟩; rcases b with ⟨⟨bb, zb⟩, pb⟩
    rcases h with ⟨hb, hz, hp⟩ | ⟨hne, ha0, hbz, hbp⟩
    · dsimp only at hb hz hp; subst hb hz hp; rfl
    · dsimp only at hne ha0 hbz hbp
      cases ba <;> cases bb
      · exact (hne rfl).elim
      · exact hirzShiftPre_glue c ha0 hbz hbp
      · have hzb0 : zb ≠ 0 := hbz ▸ inv_ne_zero ha0
        have hza : za = zb⁻¹ := by rw [hbz, inv_inv]
        have hpb : pa = scaleP1First (zb ^ (1 : ℤ)) pb := by
          rw [hbz, hbp, zpow_one, zpow_one, scaleP1First_inv_self_bs ha0]
        exact (hirzShiftPre_glue c hzb0 hza hpb).symm
      · exact (hne rfl).elim)

private theorem hirzShiftLift_left_inv (c : ℂ) (x : HirzebruchSurface 1) :
    hirzShiftLift (-c) (hirzShiftLift c x) = x := by
  classical
  induction x using Quotient.ind with | _ a =>
  rcases a with ⟨⟨b, z⟩, p⟩
  cases b
  · change hirzShiftPre (-c) ((false, z + c), p) = _
    dsimp only [hirzShiftPre]
    rw [add_neg_cancel_right]
  · change hirzShiftLift (-c) (hirzShiftPre c ((true, z), p)) = _
    dsimp only [hirzShiftPre]
    split_ifs with hcw
    · have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hcw
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hcw
      have hcz : (-c) * z = 1 := by linear_combination -hcw
      have hz_inv : z = (-c)⁻¹ := eq_inv_of_mul_eq_one_right hcz
      change hirzShiftPre (-c) ((false, 0), scaleP1First z p) = _
      dsimp only [hirzShiftPre]
      rw [zero_add]
      apply Quotient.sound
      refine Or.inr ⟨Bool.false_ne_true, neg_ne_zero.mpr hc0, hz_inv, ?_⟩
      rw [zpow_one, scaleP1First_mul (neg_ne_zero.mpr hc0) hz0, hcz, scaleP1First_one]
    · have hcw' : 1 + (-c) * (z / (1 + c * z)) = (1 + c * z)⁻¹ := by
        field_simp [hcw]; ring
      change hirzShiftPre (-c)
          ((true, z / (1 + c * z)), scaleP1First (1 + c * z) p) = _
      dsimp only [hirzShiftPre]
      rw [hcw', ite_eq_right_iff.mpr (fun h ↦ absurd h (inv_ne_zero hcw))]
      have hz_eq : z / (1 + c * z) / (1 + c * z)⁻¹ = z := by
        rw [div_inv_eq_mul, div_mul_cancel₀ _ hcw]
      rw [hz_eq, scaleP1First_mul (inv_ne_zero hcw) hcw, inv_mul_cancel₀ hcw, scaleP1First_one]

/-- Base-translation automorphism of `HirzebruchSurface 1` sending `(false, z, p) ↦
(false, z + c, p)` and fixing `(true, 0, p)` over `∞ ∈ ℙ¹_ℂ`. -/
def hirzebruchShiftBase (c : ℂ) : HirzebruchSurface 1 ≃ HirzebruchSurface 1 where
  toFun := hirzShiftLift c
  invFun := hirzShiftLift (-c)
  left_inv := hirzShiftLift_left_inv c
  right_inv x := by simpa using hirzShiftLift_left_inv (-c) x

@[simp] theorem hirzebruchShiftBase_mk_false (c z : ℂ) (p : P1Point) :
    hirzebruchShiftBase c (Quotient.mk (hirzebruchSetoid 1) ((false, z), p)) =
      Quotient.mk (hirzebruchSetoid 1) ((false, z + c), p) := by rfl

@[simp] theorem hirzebruchShiftBase_mk_true_zero (c : ℂ) (p : P1Point) :
    hirzebruchShiftBase c (Quotient.mk (hirzebruchSetoid 1) ((true, 0), p)) =
      Quotient.mk (hirzebruchSetoid 1) ((true, 0), p) := by
  classical
  change hirzShiftPre c ((true, 0), p) = _
  dsimp only [hirzShiftPre]
  simp [scaleP1First_one]

theorem hirzebruchShiftBase_symm_mk_false (c z : ℂ) (p : P1Point) :
    (hirzebruchShiftBase c).symm (Quotient.mk (hirzebruchSetoid 1) ((false, z), p)) =
      Quotient.mk (hirzebruchSetoid 1) ((false, z - c), p) := by
  change hirzShiftPre (-c) ((false, z), p) = _
  dsimp only [hirzShiftPre, sub_eq_add_neg]; rfl

@[simp] theorem hirzebruchShiftBase_symm_mk_true_zero (c : ℂ) (p : P1Point) :
    (hirzebruchShiftBase c).symm (Quotient.mk (hirzebruchSetoid 1) ((true, 0), p)) =
      Quotient.mk (hirzebruchSetoid 1) ((true, 0), p) :=
  hirzebruchShiftBase_mk_true_zero (-c) p

theorem hirzebruchProj_shiftBase_eq_p1Zero_iff (c : ℂ) (h : HirzebruchSurface 1) :
    hirzebruchProj (hirzebruchShiftBase c h) = p1Zero ↔
      hirzebruchProj h = mkP1 ![-c, 1] (mkP1_z_one_ne_zero (-c)) := by
  classical
  induction h using Quotient.ind with | _ a =>
  rcases a with ⟨⟨b, z⟩, p⟩
  cases b
  · rw [hirzebruchShiftBase_mk_false, hirzebruchProj_mk_false, hirzebruchProj_mk_false,
      p1Zero_def, mkP1_eq_iff_cross, mkP1_eq_iff_cross]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero]
    exact ⟨fun hz ↦ by linear_combination hz, fun hz ↦ by linear_combination hz⟩
  · change hirzebruchProj (hirzShiftPre c ((true, z), p)) = p1Zero ↔ _
    dsimp only [hirzShiftPre]
    split_ifs with hcw
    · have hz : 1 = z * -c := by linear_combination hcw
      rw [hirzebruchProj_mk_false, hirzebruchProj_mk_true, p1Zero_def, mkP1_eq_iff_cross,
        mkP1_eq_iff_cross]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        true_iff]
      exact hz
    · rw [hirzebruchProj_mk_true, hirzebruchProj_mk_true, p1Zero_def, mkP1_eq_iff_cross,
        mkP1_eq_iff_cross]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        one_ne_zero, false_iff]
      intro hcz; apply hcw; linear_combination hcz

theorem hirzebruchProj_shiftBase_eq_p1Inf_iff (c : ℂ) (h : HirzebruchSurface 1) :
    hirzebruchProj (hirzebruchShiftBase c h) = p1Inf ↔ hirzebruchProj h = p1Inf := by
  classical
  induction h using Quotient.ind with | _ a =>
  rcases a with ⟨⟨b, z⟩, p⟩
  cases b
  · rw [hirzebruchShiftBase_mk_false, hirzebruchProj_mk_false, hirzebruchProj_mk_false,
      p1Inf_def, mkP1_eq_iff_cross, mkP1_eq_iff_cross]
    simp
  · change hirzebruchProj (hirzShiftPre c ((true, z), p)) = p1Inf ↔ _
    dsimp only [hirzShiftPre]
    split_ifs with hcw
    · have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hcw
      rw [hirzebruchProj_mk_false, hirzebruchProj_mk_true, p1Inf_def, mkP1_eq_iff_cross,
        mkP1_eq_iff_cross]
      simp [hz0.symm]
    · rw [hirzebruchProj_mk_true, hirzebruchProj_mk_true, p1Inf_def, mkP1_eq_iff_cross,
        mkP1_eq_iff_cross]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one]
      rw [eq_comm (a := (0 : ℂ)), div_eq_zero_iff, or_iff_left hcw]; exact eq_comm

/-! ### 2. Double Blow-up `Bl2F1 a₁ a₂` of `HirzebruchSurface 1` (`𝔽₁`) -/

/-- Finite chart (`false`, `z ∈ ℂ`) of the double blow-up `Bl₂(𝔽₁)` blowing up the two points
`((false, 0), [1 : a₁])` and `((false, 0), [1 : a₂])` on `HirzebruchSurface 1`. -/
@[ext]
structure Bl2F1FinChart (a₁ a₂ : ℂ) where
  /-- Base coordinate `z ∈ ℂ` in the `false` chart of `𝔽₁`. -/
  z : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point
  /-- First exceptional coordinate at `((false, 0), [1 : a₁])`. -/
  e1 : P1Point
  /-- Second exceptional coordinate at `((false, 0), [1 : a₂])`. -/
  e2 : P1Point
  /-- Blow-up incidence equation at `((false, 0), [1 : a₁])`. -/
  inc1 : z * p.rep 0 * e1.rep 1 = (p.rep 1 - a₁ * p.rep 0) * e1.rep 0
  /-- Blow-up incidence equation at `((false, 0), [1 : a₂])`. -/
  inc2 : z * p.rep 0 * e2.rep 1 = (p.rep 1 - a₂ * p.rep 0) * e2.rep 0

/-- Infinity chart (`true`, `w = z⁻¹ ∈ ℂ`) of `Bl₂(𝔽₁)` (no blown-up points over `w = 0`). -/
@[ext]
structure Bl2F1InfChart where
  /-- Base coordinate `w = z⁻¹ ∈ ℂ` in the `true` chart of `𝔽₁`. -/
  w : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point

private theorem bl2F1FinChart_eq_of_ne_zero {a₁ a₂ : ℂ} {c₁ c₂ : Bl2F1FinChart a₁ a₂}
    (hz : c₁.z = c₂.z) (hp : c₁.p = c₂.p) (hz0 : c₁.z ≠ 0) : c₁ = c₂ := by
  have hne : ∀ s : ℂ, c₁.z * c₁.p.rep 0 ≠ 0 ∨ c₁.p.rep 1 - s * c₁.p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : c₁.p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hz0 hp0)
  have he1 : c₁.e1 = c₂.e1 :=
    p1_unique_of_cross_bs (hne a₁) c₁.inc1 (hz ▸ hp ▸ c₂.inc1)
  have he2 : c₁.e2 = c₂.e2 :=
    p1_unique_of_cross_bs (hne a₂) c₁.inc2 (hz ▸ hp ▸ c₂.inc2)
  exact Bl2F1FinChart.ext hz hp he1 he2

/-- Gluing equivalence relation on `Bl2F1FinChart a₁ a₂ ⊕ Bl2F1InfChart` lifting
`hirzebruchSetoid 1` along `z ≠ 0`, `w = z⁻¹`, `p_inf = scaleP1First z p_fin`. -/
def bl2F1Setoid (a₁ a₂ : ℂ) : Setoid (Bl2F1FinChart a₁ a₂ ⊕ Bl2F1InfChart) where
  r x y := match x, y with
    | .inl c₁, .inl c₂ => c₁ = c₂
    | .inr d₁, .inr d₂ => d₁ = d₂
    | .inl c, .inr d | .inr d, .inl c =>
      c.z ≠ 0 ∧ d.w = c.z⁻¹ ∧ d.p = scaleP1First c.z c.p
  iseqv :=
    { refl := fun x ↦ by cases x <;> rfl
      symm := fun {x y} h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases x with c₁ | d₁ <;> rcases y with c₂ | d₂ <;> rcases z with c₃ | d₃
        · exact h₁.trans h₂
        · subst h₁; exact h₂
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          have hzeq : c₁.z = c₃.z := inv_inj.mp (hw1.symm.trans hw2)
          exact bl2F1FinChart_eq_of_ne_zero hzeq
            (scaleP1First_inj_bs hz0 (hp1.symm.trans (hzeq ▸ hp2))) hz0
        · subst h₂; exact h₁
        · subst h₂; exact h₁
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          exact Bl2F1InfChart.ext (hw1.trans hw2.symm) (hp1.trans hp2.symm)
        · subst h₁; exact h₂
        · exact h₁.trans h₂ }

/-- Genuine double blow-up `Bl₂(𝔽₁)` of `HirzebruchSurface 1` at `((false, 0), [1 : a₁])` and
`((false, 0), [1 : a₂])`. -/
abbrev Bl2F1 (a₁ a₂ : ℂ) : Type := Quotient (bl2F1Setoid a₁ a₂)

/-- Blow-down morphism `Bl2F1 a₁ a₂ → HirzebruchSurface 1`. -/
def bl2F1Proj {a₁ a₂ : ℂ} : Bl2F1 a₁ a₂ → HirzebruchSurface 1 :=
  Quotient.lift
    (fun s ↦ match s with
      | .inl c => Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p)
      | .inr d => Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p))
    (fun s₁ s₂ h ↦ by
      rcases s₁ with c₁ | d₁ <;> rcases s₂ with c₂ | d₂
      · subst h; rfl
      · rcases h with ⟨hz0, hw, hp⟩
        exact Quotient.sound (Or.inr ⟨Bool.false_ne_true, hz0, hw, by simpa using hp⟩)
      · rcases h with ⟨hz0, hw, hp⟩
        refine Quotient.sound (Or.inr ⟨Bool.false_ne_true.symm, hw ▸ inv_ne_zero hz0,
          by rw [hw, inv_inv], ?_⟩)
        change c₂.p = scaleP1First (d₁.w ^ (1 : ℤ)) d₁.p
        rw [hw, hp, zpow_one, scaleP1First_inv_self_bs hz0]
      · subst h; rfl)

@[simp] theorem bl2F1Proj_mk_fin {a₁ a₂ : ℂ} (c : Bl2F1FinChart a₁ a₂) :
    bl2F1Proj (Quotient.mk (bl2F1Setoid a₁ a₂) (.inl c)) =
      Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p) := by rfl

@[simp] theorem bl2F1Proj_mk_inf {a₁ a₂ : ℂ} (d : Bl2F1InfChart) :
    bl2F1Proj (Quotient.mk (bl2F1Setoid a₁ a₂) (.inr d)) =
      Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p) := by rfl

private def mkBl2F1FinOfNeZero (a₁ a₂ : ℂ) {z : ℂ} (hz0 : z ≠ 0) (p : P1Point) :
    Bl2F1FinChart a₁ a₂ :=
  let hne : ∀ s : ℂ, z * p.rep 0 ≠ 0 ∨ p.rep 1 - s * p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hz0 hp0)
  let e1 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₁ * p.rep 0) (hne a₁)
  let e2 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₂ * p.rep 0) (hne a₂)
  ⟨z, p, e1.1, e2.1, e1.2, e2.2⟩

/-- Surjectivity of `bl2F1Proj : Bl2F1 a₁ a₂ → HirzebruchSurface 1`. -/
theorem bl2F1Proj_surjective (a₁ a₂ : ℂ) :
    Function.Surjective (bl2F1Proj (a₁ := a₁) (a₂ := a₂)) := by
  intro y
  induction y using Quotient.ind with
  | _ a =>
    rcases a with ⟨⟨b, z⟩, p⟩
    cases b
    · by_cases hz0 : z = 0
      · subst hz0
        exact ⟨Quotient.mk (bl2F1Setoid a₁ a₂) (.inl ⟨0, p, p1Zero, p1Zero,
          by simp [(p1Zero_rep_bs rfl).1], by simp [(p1Zero_rep_bs rfl).1]⟩), rfl⟩
      · exact ⟨Quotient.mk (bl2F1Setoid a₁ a₂) (.inl (mkBl2F1FinOfNeZero a₁ a₂ hz0 p)), rfl⟩
    · exact ⟨Quotient.mk (bl2F1Setoid a₁ a₂) (.inr ⟨z, p⟩), rfl⟩

private theorem hirzebruch1_false_eq_true_bs {z w : ℂ} {p q : P1Point}
    (h : Quotient.mk (hirzebruchSetoid 1) ((false, z), p) =
      Quotient.mk (hirzebruchSetoid 1) ((true, w), q)) :
    z ≠ 0 ∧ w = z⁻¹ ∧ q = scaleP1First z p := by
  rcases Quotient.exact h with ⟨hbf, _⟩ | ⟨_, hz0, hw, hp⟩
  · exact absurd hbf Bool.false_ne_true
  · exact ⟨hz0, hw, by simpa [zpow_one] using hp⟩

private theorem hirzebruch1_true_eq_false_bs {w z : ℂ} {q p : P1Point}
    (h : Quotient.mk (hirzebruchSetoid 1) ((true, w), q) =
      Quotient.mk (hirzebruchSetoid 1) ((false, z), p)) :
    z ≠ 0 ∧ w = z⁻¹ ∧ q = scaleP1First z p :=
  hirzebruch1_false_eq_true_bs h.symm

/-- Injectivity of `bl2F1Proj` away from the two blown-up centers `((false, 0), [1 : a₁])` and
`((false, 0), [1 : a₂])`. -/
theorem bl2F1Proj_inj_of_notMem_centers {a₁ a₂ : ℂ} {x₁ x₂ : Bl2F1 a₁ a₂}
    (hproj : bl2F1Proj x₁ = bl2F1Proj x₂)
    (hbase : bl2F1Proj x₁ ∉
      ({Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₁] (mkP1_one_w_ne_zero a₁)),
        Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₂] (mkP1_one_w_ne_zero a₂))} :
        Set (HirzebruchSurface 1))) : x₁ = x₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbase
  rcases hbase with ⟨hb1, hb2⟩
  induction x₁ using Quotient.ind with | _ s₁ =>
  induction x₂ using Quotient.ind with | _ s₂ =>
  apply Quotient.sound
  rcases s₁ with c₁ | d₁ <;> rcases s₂ with c₂ | d₂
  · rcases Quotient.exact hproj with ⟨_, hz, hp⟩ | ⟨hne, _⟩
    · dsimp only at hz hp
      by_cases hz0 : c₁.z = 0
      · have hs1 : c₁.p.rep 1 - a₁ * c₁.p.rep 0 ≠ 0 := fun h ↦ hb1 <| by
          have hp1 := (eq_p1Slope_iff_rep_bs a₁).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp1]
        have hs2 : c₁.p.rep 1 - a₂ * c₁.p.rep 0 ≠ 0 := fun h ↦ hb2 <| by
          have hp2 := (eq_p1Slope_iff_rep_bs a₂).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp2]
        have he1 := p1_unique_of_cross_bs (Or.inr hs1) c₁.inc1 (hz ▸ hp ▸ c₂.inc1)
        have he2 := p1_unique_of_cross_bs (Or.inr hs2) c₁.inc2 (hz ▸ hp ▸ c₂.inc2)
        exact Bl2F1FinChart.ext hz hp he1 he2
      · exact bl2F1FinChart_eq_of_ne_zero hz hp hz0
    · exact absurd rfl hne
  · exact hirzebruch1_false_eq_true_bs hproj
  · exact hirzebruch1_true_eq_false_bs hproj
  · rcases Quotient.exact hproj with ⟨_, hw, hp⟩ | ⟨hne, _⟩
    · exact Bl2F1InfChart.ext hw hp
    · exact absurd rfl hne

/-! ### 3. Genuine 4-Point Blow-up `Bl4F1 a₁ a₂ b₁ b₂` of `HirzebruchSurface 1` (`𝔽₁`) -/

/-- Finite chart (`false`, `z ∈ ℂ`) of `Bl₄(𝔽₁)` blowing up `((false, 0), [1 : a₁])` and
`((false, 0), [1 : a₂])` on the `z = 0` fiber of `HirzebruchSurface 1`. -/
@[ext]
structure Bl4F1FinChart (a₁ a₂ : ℂ) where
  /-- Base coordinate `z ∈ ℂ` in the `false` chart of `𝔽₁`. -/
  z : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point
  /-- First exceptional coordinate at `((false, 0), [1 : a₁])`. -/
  e1 : P1Point
  /-- Second exceptional coordinate at `((false, 0), [1 : a₂])`. -/
  e2 : P1Point
  /-- Blow-up incidence equation at `((false, 0), [1 : a₁])`. -/
  inc1 : z * p.rep 0 * e1.rep 1 = (p.rep 1 - a₁ * p.rep 0) * e1.rep 0
  /-- Blow-up incidence equation at `((false, 0), [1 : a₂])`. -/
  inc2 : z * p.rep 0 * e2.rep 1 = (p.rep 1 - a₂ * p.rep 0) * e2.rep 0

/-- Infinity chart (`true`, `w = z⁻¹ ∈ ℂ`) of `Bl₄(𝔽₁)` blowing up `((true, 0), [1 : b₁])` and
`((true, 0), [1 : b₂])` on the `w = 0` fiber of `HirzebruchSurface 1`. -/
@[ext]
structure Bl4F1InfChart (b₁ b₂ : ℂ) where
  /-- Base coordinate `w = z⁻¹ ∈ ℂ` in the `true` chart of `𝔽₁`. -/
  w : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point
  /-- First exceptional coordinate at `((true, 0), [1 : b₁])`. -/
  f1 : P1Point
  /-- Second exceptional coordinate at `((true, 0), [1 : b₂])`. -/
  f2 : P1Point
  /-- Blow-up incidence equation at `((true, 0), [1 : b₁])`. -/
  inc1 : w * p.rep 0 * f1.rep 1 = (p.rep 1 - b₁ * p.rep 0) * f1.rep 0
  /-- Blow-up incidence equation at `((true, 0), [1 : b₂])`. -/
  inc2 : w * p.rep 0 * f2.rep 1 = (p.rep 1 - b₂ * p.rep 0) * f2.rep 0

private theorem bl4F1FinChart_eq_of_ne_zero {a₁ a₂ : ℂ} {c₁ c₂ : Bl4F1FinChart a₁ a₂}
    (hz : c₁.z = c₂.z) (hp : c₁.p = c₂.p) (hz0 : c₁.z ≠ 0) : c₁ = c₂ := by
  have hne : ∀ s : ℂ, c₁.z * c₁.p.rep 0 ≠ 0 ∨ c₁.p.rep 1 - s * c₁.p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : c₁.p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hz0 hp0)
  have he1 := p1_unique_of_cross_bs (hne a₁) c₁.inc1 (hz ▸ hp ▸ c₂.inc1)
  have he2 := p1_unique_of_cross_bs (hne a₂) c₁.inc2 (hz ▸ hp ▸ c₂.inc2)
  exact Bl4F1FinChart.ext hz hp he1 he2

private theorem bl4F1InfChart_eq_of_ne_zero {b₁ b₂ : ℂ} {d₁ d₂ : Bl4F1InfChart b₁ b₂}
    (hw : d₁.w = d₂.w) (hp : d₁.p = d₂.p) (hw0 : d₁.w ≠ 0) : d₁ = d₂ := by
  have hne : ∀ s : ℂ, d₁.w * d₁.p.rep 0 ≠ 0 ∨ d₁.p.rep 1 - s * d₁.p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : d₁.p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hw0 hp0)
  have hf1 := p1_unique_of_cross_bs (hne b₁) d₁.inc1 (hw ▸ hp ▸ d₂.inc1)
  have hf2 := p1_unique_of_cross_bs (hne b₂) d₁.inc2 (hw ▸ hp ▸ d₂.inc2)
  exact Bl4F1InfChart.ext hw hp hf1 hf2

/-- Gluing equivalence relation on `Bl4F1FinChart a₁ a₂ ⊕ Bl4F1InfChart b₁ b₂` lifting
`hirzebruchSetoid 1` along `z ≠ 0`, `w = z⁻¹`, `p_inf = scaleP1First z p_fin`. -/
def bl4F1Setoid (a₁ a₂ b₁ b₂ : ℂ) : Setoid (Bl4F1FinChart a₁ a₂ ⊕ Bl4F1InfChart b₁ b₂) where
  r x y := match x, y with
    | .inl c₁, .inl c₂ => c₁ = c₂
    | .inr d₁, .inr d₂ => d₁ = d₂
    | .inl c, .inr d | .inr d, .inl c =>
      c.z ≠ 0 ∧ d.w = c.z⁻¹ ∧ d.p = scaleP1First c.z c.p
  iseqv :=
    { refl := fun x ↦ by cases x <;> rfl
      symm := fun {x y} h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases x with c₁ | d₁ <;> rcases y with c₂ | d₂ <;> rcases z with c₃ | d₃
        · exact h₁.trans h₂
        · subst h₁; exact h₂
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          have hzeq : c₁.z = c₃.z := inv_inj.mp (hw1.symm.trans hw2)
          exact bl4F1FinChart_eq_of_ne_zero hzeq
            (scaleP1First_inj_bs hz0 (hp1.symm.trans (hzeq ▸ hp2))) hz0
        · subst h₂; exact h₁
        · subst h₂; exact h₁
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          exact bl4F1InfChart_eq_of_ne_zero (hw1.trans hw2.symm) (hp1.trans hp2.symm)
            (hw1 ▸ inv_ne_zero hz0)
        · subst h₁; exact h₂
        · exact h₁.trans h₂ }

/-- Genuine 4-point blow-up `Bl₄(𝔽₁)` of `HirzebruchSurface 1` at `((false, 0), [1 : a₁])`,
`((false, 0), [1 : a₂])` on the `z = 0` fiber and `((true, 0), [1 : b₁])`,
`((true, 0), [1 : b₂])` on the `w = 0` fiber. -/
abbrev Bl4F1 (a₁ a₂ b₁ b₂ : ℂ) : Type := Quotient (bl4F1Setoid a₁ a₂ b₁ b₂)

/-- Blow-down morphism `Bl4F1 a₁ a₂ b₁ b₂ → HirzebruchSurface 1`. -/
def bl4F1Proj {a₁ a₂ b₁ b₂ : ℂ} : Bl4F1 a₁ a₂ b₁ b₂ → HirzebruchSurface 1 :=
  Quotient.lift
    (fun s ↦ match s with
      | .inl c => Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p)
      | .inr d => Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p))
    (fun s₁ s₂ h ↦ by
      rcases s₁ with c₁ | d₁ <;> rcases s₂ with c₂ | d₂
      · subst h; rfl
      · rcases h with ⟨hz0, hw, hp⟩
        exact Quotient.sound (Or.inr ⟨Bool.false_ne_true, hz0, hw, by simpa using hp⟩)
      · rcases h with ⟨hz0, hw, hp⟩
        refine Quotient.sound (Or.inr ⟨Bool.false_ne_true.symm, hw ▸ inv_ne_zero hz0,
          by rw [hw, inv_inv], ?_⟩)
        change c₂.p = scaleP1First (d₁.w ^ (1 : ℤ)) d₁.p
        rw [hw, hp, zpow_one, scaleP1First_inv_self_bs hz0]
      · subst h; rfl)

@[simp] theorem bl4F1Proj_mk_fin {a₁ a₂ b₁ b₂ : ℂ} (c : Bl4F1FinChart a₁ a₂) :
    bl4F1Proj (Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c)) =
      Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p) := by rfl

@[simp] theorem bl4F1Proj_mk_inf {a₁ a₂ b₁ b₂ : ℂ} (d : Bl4F1InfChart b₁ b₂) :
    bl4F1Proj (Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d)) =
      Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p) := by rfl

private def mkBl4F1FinOfNeZero (a₁ a₂ : ℂ) {z : ℂ} (hz0 : z ≠ 0) (p : P1Point) :
    Bl4F1FinChart a₁ a₂ :=
  let hne : ∀ s : ℂ, z * p.rep 0 ≠ 0 ∨ p.rep 1 - s * p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hz0 hp0)
  let e1 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₁ * p.rep 0) (hne a₁)
  let e2 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₂ * p.rep 0) (hne a₂)
  ⟨z, p, e1.1, e2.1, e1.2, e2.2⟩

private def mkBl4F1InfOfNeZero (b₁ b₂ : ℂ) {w : ℂ} (hw0 : w ≠ 0) (p : P1Point) :
    Bl4F1InfChart b₁ b₂ :=
  let hne : ∀ s : ℂ, w * p.rep 0 ≠ 0 ∨ p.rep 1 - s * p.rep 0 ≠ 0 := fun s ↦ by
    by_cases hp0 : p.rep 0 = 0
    · exact Or.inr (by simpa [hp0] using p1_rep_snd_ne_zero_bs hp0)
    · exact Or.inl (mul_ne_zero hw0 hp0)
  let f1 := mkP1Cross_bs (w * p.rep 0) (p.rep 1 - b₁ * p.rep 0) (hne b₁)
  let f2 := mkP1Cross_bs (w * p.rep 0) (p.rep 1 - b₂ * p.rep 0) (hne b₂)
  ⟨w, p, f1.1, f2.1, f1.2, f2.2⟩

/-- Surjectivity of `bl4F1Proj : Bl4F1 a₁ a₂ b₁ b₂ → HirzebruchSurface 1`. -/
theorem bl4F1Proj_surjective (a₁ a₂ b₁ b₂ : ℂ) :
    Function.Surjective (bl4F1Proj (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)) := by
  intro y
  induction y using Quotient.ind with
  | _ a =>
    rcases a with ⟨⟨b, z⟩, p⟩
    cases b
    · by_cases hz0 : z = 0
      · subst hz0
        exact ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl ⟨0, p, p1Zero, p1Zero,
          by simp [(p1Zero_rep_bs rfl).1], by simp [(p1Zero_rep_bs rfl).1]⟩), rfl⟩
      · exact ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂)
          (.inl (mkBl4F1FinOfNeZero a₁ a₂ hz0 p)), rfl⟩
    · by_cases hw0 : z = 0
      · subst hw0
        exact ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr ⟨0, p, p1Zero, p1Zero,
          by simp [(p1Zero_rep_bs rfl).1], by simp [(p1Zero_rep_bs rfl).1]⟩), rfl⟩
      · exact ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂)
          (.inr (mkBl4F1InfOfNeZero b₁ b₂ hw0 p)), rfl⟩

/-- Injectivity of `bl4F1Proj` away from the four blown-up centers `((false, 0), [1 : a₁])`,
`((false, 0), [1 : a₂])`, `((true, 0), [1 : b₁])`, and `((true, 0), [1 : b₂])`. -/
theorem bl4F1Proj_inj_of_notMem_centers {a₁ a₂ b₁ b₂ : ℂ} {x₁ x₂ : Bl4F1 a₁ a₂ b₁ b₂}
    (hproj : bl4F1Proj x₁ = bl4F1Proj x₂)
    (hbase : bl4F1Proj x₁ ∉
      ({Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₁] (mkP1_one_w_ne_zero a₁)),
        Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₂] (mkP1_one_w_ne_zero a₂)),
        Quotient.mk (hirzebruchSetoid 1) ((true, 0), mkP1 ![1, b₁] (mkP1_one_w_ne_zero b₁)),
        Quotient.mk (hirzebruchSetoid 1) ((true, 0), mkP1 ![1, b₂] (mkP1_one_w_ne_zero b₂))} :
        Set (HirzebruchSurface 1))) : x₁ = x₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbase
  rcases hbase with ⟨ha1, ha2, hb1, hb2⟩
  induction x₁ using Quotient.ind with | _ s₁ =>
  induction x₂ using Quotient.ind with | _ s₂ =>
  apply Quotient.sound
  rcases s₁ with c₁ | d₁ <;> rcases s₂ with c₂ | d₂
  · rcases Quotient.exact hproj with ⟨_, hz, hp⟩ | ⟨hne, _⟩
    · dsimp only at hz hp
      by_cases hz0 : c₁.z = 0
      · have hs1 : c₁.p.rep 1 - a₁ * c₁.p.rep 0 ≠ 0 := fun h ↦ ha1 <| by
          have hp1 := (eq_p1Slope_iff_rep_bs a₁).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp1]
        have hs2 : c₁.p.rep 1 - a₂ * c₁.p.rep 0 ≠ 0 := fun h ↦ ha2 <| by
          have hp2 := (eq_p1Slope_iff_rep_bs a₂).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp2]
        have he1 := p1_unique_of_cross_bs (Or.inr hs1) c₁.inc1 (hz ▸ hp ▸ c₂.inc1)
        have he2 := p1_unique_of_cross_bs (Or.inr hs2) c₁.inc2 (hz ▸ hp ▸ c₂.inc2)
        exact Bl4F1FinChart.ext hz hp he1 he2
      · exact bl4F1FinChart_eq_of_ne_zero hz hp hz0
    · exact absurd rfl hne
  · exact hirzebruch1_false_eq_true_bs hproj
  · exact hirzebruch1_true_eq_false_bs hproj
  · rcases Quotient.exact hproj with ⟨_, hw, hp⟩ | ⟨hne, _⟩
    · dsimp only at hw hp
      by_cases hw0 : d₁.w = 0
      · have hs1 : d₁.p.rep 1 - b₁ * d₁.p.rep 0 ≠ 0 := fun h ↦ hb1 <| by
          have hp1 := (eq_p1Slope_iff_rep_bs b₁).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((true, d₁.w), d₁.p) = _
          rw [hw0, hp1]
        have hs2 : d₁.p.rep 1 - b₂ * d₁.p.rep 0 ≠ 0 := fun h ↦ hb2 <| by
          have hp2 := (eq_p1Slope_iff_rep_bs b₂).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((true, d₁.w), d₁.p) = _
          rw [hw0, hp2]
        have hf1 := p1_unique_of_cross_bs (Or.inr hs1) d₁.inc1 (hw ▸ hp ▸ d₂.inc1)
        have hf2 := p1_unique_of_cross_bs (Or.inr hs2) d₁.inc2 (hw ▸ hp ▸ d₂.inc2)
        exact Bl4F1InfChart.ext hw hp hf1 hf2
      · exact bl4F1InfChart_eq_of_ne_zero hw hp hw0
    · exact absurd rfl hne

/-! ### 4. Iterated `2 + 2` Blow-up `Bl2InfNearF1 a₁ a₂ s₁ s₂` of `𝔽₁` (`Bl₂₊₂(𝔽₁)`) -/

/-- Finite chart (`false`, `z ∈ ℂ`) of `Bl2InfNearF1 a₁ a₂ s₁ s₂`, blowing up
`((false, 0), [1 : a₁])` (then infinitely near slope `[1 : s₁]`) and `((false, 0), [1 : a₂])`
(then infinitely near slope `[1 : s₂]`) on `HirzebruchSurface 1`. -/
@[ext]
structure Bl2InfNearF1FinChart (a₁ a₂ s₁ s₂ : ℂ) where
  /-- Base coordinate `z ∈ ℂ` in the `false` chart of `𝔽₁`. -/
  z : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point
  /-- First-stage exceptional coordinate at `((false, 0), [1 : a₁])`. -/
  e10 : P1Point
  /-- Second-stage (infinitely near) exceptional coordinate at `e10 = [1 : s₁]`. -/
  e11 : P1Point
  /-- First-stage exceptional coordinate at `((false, 0), [1 : a₂])`. -/
  e20 : P1Point
  /-- Second-stage (infinitely near) exceptional coordinate at `e20 = [1 : s₂]`. -/
  e21 : P1Point
  /-- First-stage incidence at `((false, 0), [1 : a₁])`. -/
  inc10 : z * p.rep 0 * e10.rep 1 = (p.rep 1 - a₁ * p.rep 0) * e10.rep 0
  /-- Second-stage incidence at `e10 = [1 : s₁]`. -/
  inc11 : z * e10.rep 0 * e11.rep 1 = (e10.rep 1 - s₁ * e10.rep 0) * e11.rep 0
  /-- First-stage incidence at `((false, 0), [1 : a₂])`. -/
  inc20 : z * p.rep 0 * e20.rep 1 = (p.rep 1 - a₂ * p.rep 0) * e20.rep 0
  /-- Second-stage incidence at `e20 = [1 : s₂]`. -/
  inc21 : z * e20.rep 0 * e21.rep 1 = (e20.rep 1 - s₂ * e20.rep 0) * e21.rep 0

/-- Infinity chart (`true`, `w = z⁻¹ ∈ ℂ`) of `Bl2InfNearF1` (unblown-up over `w = 0`). -/
@[ext]
structure Bl2InfNearF1InfChart where
  /-- Base coordinate `w = z⁻¹ ∈ ℂ` in the `true` chart of `𝔽₁`. -/
  w : ℂ
  /-- Fiber coordinate `p ∈ ℙ¹_ℂ`. -/
  p : P1Point

private theorem bl2InfNearF1FinChart_eq_of_ne_zero {a₁ a₂ s₁ s₂ : ℂ}
    {c₁ c₂ : Bl2InfNearF1FinChart a₁ a₂ s₁ s₂}
    (hz : c₁.z = c₂.z) (hp : c₁.p = c₂.p) (hz0 : c₁.z ≠ 0) : c₁ = c₂ := by
  have hne : ∀ (q : P1Point) (s : ℂ),
      c₁.z * q.rep 0 ≠ 0 ∨ q.rep 1 - s * q.rep 0 ≠ 0 := fun q s ↦ by
    by_cases hq0 : q.rep 0 = 0
    · exact Or.inr (by simpa [hq0] using p1_rep_snd_ne_zero_bs hq0)
    · exact Or.inl (mul_ne_zero hz0 hq0)
  have he10 := p1_unique_of_cross_bs (hne c₁.p a₁) c₁.inc10 (hz ▸ hp ▸ c₂.inc10)
  have he11 := p1_unique_of_cross_bs (hne c₁.e10 s₁) c₁.inc11 (hz ▸ he10 ▸ c₂.inc11)
  have he20 := p1_unique_of_cross_bs (hne c₁.p a₂) c₁.inc20 (hz ▸ hp ▸ c₂.inc20)
  have he21 := p1_unique_of_cross_bs (hne c₁.e20 s₂) c₁.inc21 (hz ▸ he20 ▸ c₂.inc21)
  exact Bl2InfNearF1FinChart.ext hz hp he10 he11 he20 he21

/-- Gluing equivalence relation on `Bl2InfNearF1FinChart a₁ a₂ s₁ s₂ ⊕ Bl2InfNearF1InfChart`
lifting `hirzebruchSetoid 1` along `z ≠ 0`, `w = z⁻¹`, `p_inf = scaleP1First z p_fin`. -/
def bl2InfNearF1Setoid (a₁ a₂ s₁ s₂ : ℂ) :
    Setoid (Bl2InfNearF1FinChart a₁ a₂ s₁ s₂ ⊕ Bl2InfNearF1InfChart) where
  r x y := match x, y with
    | .inl c₁, .inl c₂ => c₁ = c₂
    | .inr d₁, .inr d₂ => d₁ = d₂
    | .inl c, .inr d | .inr d, .inl c =>
      c.z ≠ 0 ∧ d.w = c.z⁻¹ ∧ d.p = scaleP1First c.z c.p
  iseqv :=
    { refl := fun x ↦ by cases x <;> rfl
      symm := fun {x y} h ↦ by cases x <;> cases y <;> first | exact h.symm | exact h
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases x with c₁ | d₁ <;> rcases y with c₂ | d₂ <;> rcases z with c₃ | d₃
        · exact h₁.trans h₂
        · subst h₁; exact h₂
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          have hzeq : c₁.z = c₃.z := inv_inj.mp (hw1.symm.trans hw2)
          exact bl2InfNearF1FinChart_eq_of_ne_zero hzeq
            (scaleP1First_inj_bs hz0 (hp1.symm.trans (hzeq ▸ hp2))) hz0
        · subst h₂; exact h₁
        · subst h₂; exact h₁
        · rcases h₁ with ⟨hz0, hw1, hp1⟩; rcases h₂ with ⟨_, hw2, hp2⟩
          exact Bl2InfNearF1InfChart.ext (hw1.trans hw2.symm) (hp1.trans hp2.symm)
        · subst h₁; exact h₂
        · exact h₁.trans h₂ }

/-- Genuine iterated `2 + 2`-point blow-up `Bl₂₊₂(𝔽₁)` of `HirzebruchSurface 1` at
`((false, 0), [1 : a₁])` (infinitely near slope `[1 : s₁]`) and `((false, 0), [1 : a₂])`
(infinitely near slope `[1 : s₂]`). -/
abbrev Bl2InfNearF1 (a₁ a₂ s₁ s₂ : ℂ) : Type := Quotient (bl2InfNearF1Setoid a₁ a₂ s₁ s₂)

/-- Blow-down morphism `Bl2InfNearF1 a₁ a₂ s₁ s₂ → HirzebruchSurface 1`. -/
def bl2InfNearF1Proj {a₁ a₂ s₁ s₂ : ℂ} :
    Bl2InfNearF1 a₁ a₂ s₁ s₂ → HirzebruchSurface 1 :=
  Quotient.lift
    (fun s ↦ match s with
      | .inl c => Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p)
      | .inr d => Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p))
    (fun s₁ s₂ h ↦ by
      rcases s₁ with c₁ | d₁ <;> rcases s₂ with c₂ | d₂
      · subst h; rfl
      · rcases h with ⟨hz0, hw, hp⟩
        exact Quotient.sound (Or.inr ⟨Bool.false_ne_true, hz0, hw, by simpa using hp⟩)
      · rcases h with ⟨hz0, hw, hp⟩
        refine Quotient.sound (Or.inr ⟨Bool.false_ne_true.symm, hw ▸ inv_ne_zero hz0,
          by rw [hw, inv_inv], ?_⟩)
        change c₂.p = scaleP1First (d₁.w ^ (1 : ℤ)) d₁.p
        rw [hw, hp, zpow_one, scaleP1First_inv_self_bs hz0]
      · subst h; rfl)

@[simp] theorem bl2InfNearF1Proj_mk_fin {a₁ a₂ s₁ s₂ : ℂ}
    (c : Bl2InfNearF1FinChart a₁ a₂ s₁ s₂) :
    bl2InfNearF1Proj (Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inl c)) =
      Quotient.mk (hirzebruchSetoid 1) ((false, c.z), c.p) := by rfl

@[simp] theorem bl2InfNearF1Proj_mk_inf {a₁ a₂ s₁ s₂ : ℂ}
    (d : Bl2InfNearF1InfChart) :
    bl2InfNearF1Proj (Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr d)) =
      Quotient.mk (hirzebruchSetoid 1) ((true, d.w), d.p) := by rfl

private def mkBl2InfNearF1FinOfNeZero (a₁ a₂ s₁ s₂ : ℂ) {z : ℂ} (hz0 : z ≠ 0) (p : P1Point) :
    Bl2InfNearF1FinChart a₁ a₂ s₁ s₂ :=
  let hne : ∀ (q : P1Point) (s : ℂ), z * q.rep 0 ≠ 0 ∨ q.rep 1 - s * q.rep 0 ≠ 0 := fun q s ↦ by
    by_cases hq0 : q.rep 0 = 0
    · exact Or.inr (by simpa [hq0] using p1_rep_snd_ne_zero_bs hq0)
    · exact Or.inl (mul_ne_zero hz0 hq0)
  let e10 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₁ * p.rep 0) (hne p a₁)
  let e11 := mkP1Cross_bs (z * e10.1.rep 0) (e10.1.rep 1 - s₁ * e10.1.rep 0) (hne e10.1 s₁)
  let e20 := mkP1Cross_bs (z * p.rep 0) (p.rep 1 - a₂ * p.rep 0) (hne p a₂)
  let e21 := mkP1Cross_bs (z * e20.1.rep 0) (e20.1.rep 1 - s₂ * e20.1.rep 0) (hne e20.1 s₂)
  ⟨z, p, e10.1, e11.1, e20.1, e21.1, e10.2, e11.2, e20.2, e21.2⟩

/-- Surjectivity of `bl2InfNearF1Proj : Bl2InfNearF1 a₁ a₂ s₁ s₂ → HirzebruchSurface 1`. -/
theorem bl2InfNearF1Proj_surjective (a₁ a₂ s₁ s₂ : ℂ) :
    Function.Surjective (bl2InfNearF1Proj (a₁ := a₁) (a₂ := a₂) (s₁ := s₁) (s₂ := s₂)) := by
  intro y
  induction y using Quotient.ind with
  | _ a =>
    rcases a with ⟨⟨b, z⟩, p⟩
    cases b
    · by_cases hz0 : z = 0
      · subst hz0
        exact ⟨Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂)
          (.inl ⟨0, p, p1Zero, p1Zero, p1Zero, p1Zero,
            by simp [(p1Zero_rep_bs rfl).1], by simp [(p1Zero_rep_bs rfl).1],
            by simp [(p1Zero_rep_bs rfl).1], by simp [(p1Zero_rep_bs rfl).1]⟩), rfl⟩
      · exact ⟨Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂)
          (.inl (mkBl2InfNearF1FinOfNeZero a₁ a₂ s₁ s₂ hz0 p)), rfl⟩
    · exact ⟨Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr ⟨z, p⟩), rfl⟩

/-- Injectivity of `bl2InfNearF1Proj` away from the two base centers `((false, 0), [1 : a₁])` and
`((false, 0), [1 : a₂])`. -/
theorem bl2InfNearF1Proj_inj_of_notMem_centers {a₁ a₂ s₁ s₂ : ℂ}
    {x₁ x₂ : Bl2InfNearF1 a₁ a₂ s₁ s₂}
    (hproj : bl2InfNearF1Proj x₁ = bl2InfNearF1Proj x₂)
    (hbase : bl2InfNearF1Proj x₁ ∉
      ({Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₁] (mkP1_one_w_ne_zero a₁)),
        Quotient.mk (hirzebruchSetoid 1) ((false, 0), mkP1 ![1, a₂] (mkP1_one_w_ne_zero a₂))} :
        Set (HirzebruchSurface 1))) : x₁ = x₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbase
  rcases hbase with ⟨hb1, hb2⟩
  induction x₁ using Quotient.ind with | _ r₁ =>
  induction x₂ using Quotient.ind with | _ r₂ =>
  apply Quotient.sound
  rcases r₁ with c₁ | d₁ <;> rcases r₂ with c₂ | d₂
  · rcases Quotient.exact hproj with ⟨_, hz, hp⟩ | ⟨hne, _⟩
    · dsimp only at hz hp
      by_cases hz0 : c₁.z = 0
      · have hs1 : c₁.p.rep 1 - a₁ * c₁.p.rep 0 ≠ 0 := fun h ↦ hb1 <| by
          have hp1 := (eq_p1Slope_iff_rep_bs a₁).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp1]
        have hs2 : c₁.p.rep 1 - a₂ * c₁.p.rep 0 ≠ 0 := fun h ↦ hb2 <| by
          have hp2 := (eq_p1Slope_iff_rep_bs a₂).mpr (sub_eq_zero.mp h)
          change Quotient.mk (hirzebruchSetoid 1) ((false, c₁.z), c₁.p) = _
          rw [hz0, hp2]
        have he10 := p1_unique_of_cross_bs (Or.inr hs1) c₁.inc10 (hz ▸ hp ▸ c₂.inc10)
        have he10_z : c₁.e10 = p1Zero := by
          have h := c₁.inc10; rw [hz0, zero_mul, zero_mul, zero_eq_mul] at h
          have h0 : c₁.e10.rep 0 = 0 := h.resolve_left hs1
          rw [← c₁.e10.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]
        have he10_ne : c₁.e10.rep 1 - s₁ * c₁.e10.rep 0 ≠ 0 := by
          have hrep := p1Zero_rep_bs he10_z; simpa [hrep.1] using hrep.2
        have he11 := p1_unique_of_cross_bs (Or.inr he10_ne) c₁.inc11 (hz ▸ he10 ▸ c₂.inc11)
        have he20 := p1_unique_of_cross_bs (Or.inr hs2) c₁.inc20 (hz ▸ hp ▸ c₂.inc20)
        have he20_z : c₁.e20 = p1Zero := by
          have h := c₁.inc20; rw [hz0, zero_mul, zero_mul, zero_eq_mul] at h
          have h0 : c₁.e20.rep 0 = 0 := h.resolve_left hs2
          rw [← c₁.e20.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]
        have he20_ne : c₁.e20.rep 1 - s₂ * c₁.e20.rep 0 ≠ 0 := by
          have hrep := p1Zero_rep_bs he20_z; simpa [hrep.1] using hrep.2
        have he21 := p1_unique_of_cross_bs (Or.inr he20_ne) c₁.inc21 (hz ▸ he20 ▸ c₂.inc21)
        exact Bl2InfNearF1FinChart.ext hz hp he10 he11 he20 he21
      · exact bl2InfNearF1FinChart_eq_of_ne_zero hz hp hz0
    · exact absurd rfl hne
  · exact hirzebruch1_false_eq_true_bs hproj
  · exact hirzebruch1_true_eq_false_bs hproj
  · rcases Quotient.exact hproj with ⟨_, hw, hp⟩ | ⟨hne, _⟩
    · exact Bl2InfNearF1InfChart.ext hw hp
    · exact absurd rfl hne

private theorem hirzebruchProj_mk_false_eq_p1Zero_iff (z : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid 1) ((false, z), p)) = p1Zero ↔ z = 0 := by
  rw [hirzebruchProj_mk_false, p1Zero_def, mkP1_eq_iff_cross]; simp

private theorem hirzebruchProj_mk_true_ne_p1Zero (w : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid 1) ((true, w), p)) ≠ p1Zero := by
  rw [hirzebruchProj_mk_true, p1Zero_def, ne_eq, mkP1_eq_iff_cross]; simp

private theorem hirzebruchProj_mk_false_ne_p1Inf (z : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid 1) ((false, z), p)) ≠ p1Inf := by
  rw [hirzebruchProj_mk_false, p1Inf_def, ne_eq, mkP1_eq_iff_cross]; simp

private theorem hirzebruchProj_mk_true_eq_p1Inf_iff (w : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid 1) ((true, w), p)) = p1Inf ↔ w = 0 := by
  rw [hirzebruchProj_mk_true, p1Inf_def, mkP1_eq_iff_cross]; simp [eq_comm]

private theorem bl4F1_zero_fiber_exists {a₁ a₂ b₁ b₂ : ℂ} {x : Bl4F1 a₁ a₂ b₁ b₂}
    (hx : hirzebruchProj (bl4F1Proj x) = p1Zero) :
    ∃ c : Bl4F1FinChart a₁ a₂, x = Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c) ∧ c.z = 0 := by
  induction x using Quotient.ind with | _ s =>
  rcases s with c | d
  · exact ⟨c, rfl, (hirzebruchProj_mk_false_eq_p1Zero_iff c.z c.p).mp hx⟩
  · exact absurd hx (hirzebruchProj_mk_true_ne_p1Zero d.w d.p)

private theorem bl4F1_inf_fiber_exists {a₁ a₂ b₁ b₂ : ℂ} {x : Bl4F1 a₁ a₂ b₁ b₂}
    (hx : hirzebruchProj (bl4F1Proj x) = p1Inf) :
    ∃ d : Bl4F1InfChart b₁ b₂, x = Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d) ∧ d.w = 0 := by
  induction x using Quotient.ind with | _ s =>
  rcases s with c | d
  · exact absurd hx (hirzebruchProj_mk_false_ne_p1Inf c.z c.p)
  · exact ⟨d, rfl, (hirzebruchProj_mk_true_eq_p1Inf_iff d.w d.p).mp hx⟩

private theorem bl4F1_zero_chart_inj {a₁ a₂ b₁ b₂ : ℂ} {c₁ c₂ : Bl4F1FinChart a₁ a₂}
    (h : Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c₁) =
      Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c₂)) : c₁ = c₂ :=
  Quotient.exact h

private theorem bl4F1_inf_chart_inj {a₁ a₂ b₁ b₂ : ℂ} {d₁ d₂ : Bl4F1InfChart b₁ b₂}
    (h : Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d₁) =
      Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d₂)) : d₁ = d₂ :=
  Quotient.exact h

/-- Explicit bijection between the `z = 0` fiber of `Bl4F1 a₁ a₂ b₁ b₂` and
`{c : Bl4F1FinChart a₁ a₂ // c.z = 0}`. -/
def bl4F1ZeroFiberEquiv (a₁ a₂ b₁ b₂ : ℂ) :
    {x : Bl4F1 a₁ a₂ b₁ b₂ // hirzebruchProj (bl4F1Proj x) = p1Zero} ≃
      {c : Bl4F1FinChart a₁ a₂ // c.z = 0} where
  toFun x := ⟨(bl4F1_zero_fiber_exists x.2).choose, (bl4F1_zero_fiber_exists x.2).choose_spec.2⟩
  invFun c := ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c.1), by
    rw [bl4F1Proj_mk_fin]; exact (hirzebruchProj_mk_false_eq_p1Zero_iff c.1.z c.1.p).mpr c.2⟩
  left_inv x := Subtype.ext (bl4F1_zero_fiber_exists x.2).choose_spec.1.symm
  right_inv c := Subtype.ext (bl4F1_zero_chart_inj (b₁ := b₁) (b₂ := b₂)
    (bl4F1_zero_fiber_exists (x := Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inl c.1))
      (by rw [bl4F1Proj_mk_fin]
          exact (hirzebruchProj_mk_false_eq_p1Zero_iff c.1.z c.1.p).mpr c.2)).choose_spec.1).symm

/-- Explicit bijection between the `w = 0` fiber of `Bl4F1 a₁ a₂ b₁ b₂` and
`{d : Bl4F1InfChart b₁ b₂ // d.w = 0}`. -/
def bl4F1InfFiberEquiv (a₁ a₂ b₁ b₂ : ℂ) :
    {x : Bl4F1 a₁ a₂ b₁ b₂ // hirzebruchProj (bl4F1Proj x) = p1Inf} ≃
      {d : Bl4F1InfChart b₁ b₂ // d.w = 0} where
  toFun x := ⟨(bl4F1_inf_fiber_exists x.2).choose, (bl4F1_inf_fiber_exists x.2).choose_spec.2⟩
  invFun d := ⟨Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d.1), by
    rw [bl4F1Proj_mk_inf]; exact (hirzebruchProj_mk_true_eq_p1Inf_iff d.1.w d.1.p).mpr d.2⟩
  left_inv x := Subtype.ext (bl4F1_inf_fiber_exists x.2).choose_spec.1.symm
  right_inv d := Subtype.ext (bl4F1_inf_chart_inj (a₁ := a₁) (a₂ := a₂)
    (bl4F1_inf_fiber_exists (x := Quotient.mk (bl4F1Setoid a₁ a₂ b₁ b₂) (.inr d.1))
      (by rw [bl4F1Proj_mk_inf]
          exact (hirzebruchProj_mk_true_eq_p1Inf_iff d.1.w d.1.p).mpr d.2)).choose_spec.1).symm

private theorem bl2InfNearF1_zero_fiber_exists {a₁ a₂ s₁ s₂ : ℂ} {x : Bl2InfNearF1 a₁ a₂ s₁ s₂}
    (hx : hirzebruchProj (bl2InfNearF1Proj x) = p1Zero) :
    ∃ c : Bl2InfNearF1FinChart a₁ a₂ s₁ s₂,
      x = Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inl c) ∧ c.z = 0 := by
  induction x using Quotient.ind with | _ s =>
  rcases s with c | d
  · exact ⟨c, rfl, (hirzebruchProj_mk_false_eq_p1Zero_iff c.z c.p).mp hx⟩
  · exact absurd hx (hirzebruchProj_mk_true_ne_p1Zero d.w d.p)

private theorem bl2InfNearF1_inf_fiber_exists {a₁ a₂ s₁ s₂ : ℂ} {x : Bl2InfNearF1 a₁ a₂ s₁ s₂}
    (hx : hirzebruchProj (bl2InfNearF1Proj x) = p1Inf) :
    ∃ d : Bl2InfNearF1InfChart,
      x = Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr d) ∧ d.w = 0 := by
  induction x using Quotient.ind with | _ s =>
  rcases s with c | d
  · exact absurd hx (hirzebruchProj_mk_false_ne_p1Inf c.z c.p)
  · exact ⟨d, rfl, (hirzebruchProj_mk_true_eq_p1Inf_iff d.w d.p).mp hx⟩

/-- Explicit bijection between the `z = 0` fiber of `Bl2InfNearF1 a₁ a₂ s₁ s₂` and
`{c : Bl2InfNearF1FinChart a₁ a₂ s₁ s₂ // c.z = 0}`. -/
def bl2InfNearF1ZeroFiberEquiv (a₁ a₂ s₁ s₂ : ℂ) :
    {x : Bl2InfNearF1 a₁ a₂ s₁ s₂ // hirzebruchProj (bl2InfNearF1Proj x) = p1Zero} ≃
      {c : Bl2InfNearF1FinChart a₁ a₂ s₁ s₂ // c.z = 0} where
  toFun x := ⟨(bl2InfNearF1_zero_fiber_exists x.2).choose,
    (bl2InfNearF1_zero_fiber_exists x.2).choose_spec.2⟩
  invFun c := ⟨Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inl c.1), by
    rw [bl2InfNearF1Proj_mk_fin]; exact (hirzebruchProj_mk_false_eq_p1Zero_iff c.1.z c.1.p).mpr c.2⟩
  left_inv x := Subtype.ext (bl2InfNearF1_zero_fiber_exists x.2).choose_spec.1.symm
  right_inv c := Subtype.ext (by
    have h : c.1 = (bl2InfNearF1_zero_fiber_exists
        (x := Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inl c.1))
        (by rw [bl2InfNearF1Proj_mk_fin]
            exact (hirzebruchProj_mk_false_eq_p1Zero_iff c.1.z c.1.p).mpr c.2)).choose :=
      Quotient.exact (bl2InfNearF1_zero_fiber_exists
        (x := Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inl c.1))
        (by rw [bl2InfNearF1Proj_mk_fin]
            exact (hirzebruchProj_mk_false_eq_p1Zero_iff c.1.z c.1.p).mpr c.2)).choose_spec.1
    exact h.symm)

/-- Explicit bijection between the `w = 0` fiber of `Bl2InfNearF1 a₁ a₂ s₁ s₂` and
`{d : Bl2InfNearF1InfChart // d.w = 0}`. -/
def bl2InfNearF1InfFiberEquiv (a₁ a₂ s₁ s₂ : ℂ) :
    {x : Bl2InfNearF1 a₁ a₂ s₁ s₂ // hirzebruchProj (bl2InfNearF1Proj x) = p1Inf} ≃
      {d : Bl2InfNearF1InfChart // d.w = 0} where
  toFun x := ⟨(bl2InfNearF1_inf_fiber_exists x.2).choose,
    (bl2InfNearF1_inf_fiber_exists x.2).choose_spec.2⟩
  invFun d := ⟨Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr d.1), by
    rw [bl2InfNearF1Proj_mk_inf]; exact (hirzebruchProj_mk_true_eq_p1Inf_iff d.1.w d.1.p).mpr d.2⟩
  left_inv x := Subtype.ext (bl2InfNearF1_inf_fiber_exists x.2).choose_spec.1.symm
  right_inv d := Subtype.ext (by
    have h : d.1 = (bl2InfNearF1_inf_fiber_exists
        (x := Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr d.1))
        (by rw [bl2InfNearF1Proj_mk_inf]
            exact (hirzebruchProj_mk_true_eq_p1Inf_iff d.1.w d.1.p).mpr d.2)).choose :=
      Quotient.exact (bl2InfNearF1_inf_fiber_exists
        (x := Quotient.mk (bl2InfNearF1Setoid a₁ a₂ s₁ s₂) (.inr d.1))
        (by rw [bl2InfNearF1Proj_mk_inf]
            exact (hirzebruchProj_mk_true_eq_p1Inf_iff d.1.w d.1.p).mpr d.2)).choose_spec.1
    exact h.symm)

/-! ### 5. Shared Projective, Incidence, and `HirzebruchSurface` Fiber Helpers -/

theorem bsRep_mkP1 (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  rep_mkP1_bs v hv

theorem bsEq_p1Zero {p : P1Point} (h0 : p.rep 0 = 0) : p = p1Zero := by
  rw [← p.mk_rep, ← mkP1_def, p1Zero_def, mkP1_eq_iff_cross]; simp [h0]

theorem bsEq_p1Inf {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

theorem bsEq_p1One {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

theorem bsP1Zero_rep {p : P1Point} (h : p = p1Zero) : p.rep 0 = 0 ∧ p.rep 1 ≠ 0 :=
  p1Zero_rep_bs h

theorem bsP1Inf_rep {p : P1Point} (h : p = p1Inf) : p.rep 1 = 0 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Inf := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Inf_def, mkP1_eq_iff_cross] at hmk
  have h1 : p.rep 1 = 0 := by simpa using hmk.symm
  exact ⟨h1, p1_rep_fst_ne_zero_bs h1⟩

theorem bsP1One_rep {p : P1Point} (h : p = p1One) : p.rep 0 = p.rep 1 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1One := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1One_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = p.rep 1 := by simpa using hmk
  exact ⟨heq, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact h0; exact heq ▸ h0])⟩

theorem bsP1OfComplex_rep {p : P1Point} {c : ℂ} (h : p = p1OfComplex c) :
    p.rep 1 ≠ 0 ∧ p.rep 0 = c * p.rep 1 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1OfComplex c := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1OfComplex_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = c * p.rep 1 := by simpa [mul_comm] using hmk
  exact ⟨fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i <;> [simpa [h1] using heq; exact h1]), heq⟩

theorem bsP1_eq_iff_cross {p q : P1Point} :
    p = q ↔ p.rep 0 * q.rep 1 = p.rep 1 * q.rep 0 :=
  p1_eq_iff_rep_cross_bs

theorem bsM_h1_rep (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 1 * y.u.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.u.rep 0 := by
  have h := y.h1
  rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.u.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incM1_mk y.t.rep y.q.rep y.u.rep y.t.rep_ne_zero y.q.rep_ne_zero y.u.rep_ne_zero).mp h

theorem bsM_h2_rep (y : BlowupMTilde) :
    y.t.rep 0 * y.q.rep 0 * y.v.rep 1 = y.t.rep 1 * (y.q.rep 0 - y.q.rep 1) * y.v.rep 0 := by
  have h := y.h2
  rw [← y.t.mk_rep, ← y.q.mk_rep, ← y.v.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incM2_mk y.t.rep y.q.rep y.v.rep y.t.rep_ne_zero y.q.rep_ne_zero y.v.rep_ne_zero).mp h

theorem bsM_h3_rep (y : BlowupMTilde) :
    y.u.rep 0 * y.v.rep 1 * y.q.rep 0 = y.v.rep 0 * y.u.rep 1 * y.q.rep 1 := by
  have h := y.h3
  rw [← y.q.mk_rep, ← y.u.mk_rep, ← y.v.mk_rep, ← mkP1_def, ← mkP1_def, ← mkP1_def] at h
  exact (incABC_mk y.q.rep y.u.rep y.v.rep y.q.rep_ne_zero y.u.rep_ne_zero y.v.rep_ne_zero).mp h

theorem bsSwapP1_rep (p : P1Point) :
    ∃ k : ℂ, k ≠ 0 ∧ (swapP1 p).rep 0 = k * p.rep 1 ∧ (swapP1 p).rep 1 = k * p.rep 0 := by
  have hv : (![p.rep 1, p.rep 0] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i <;> [simpa using congrFun h0 1; simpa using congrFun h0 0])
  obtain ⟨k, hk, hrep⟩ := rep_mkP1_bs ![p.rep 1, p.rep 0] hv
  have hmk : swapP1 p = mkP1 ![p.rep 1, p.rep 0] hv := rfl
  exact ⟨k, hk, by rw [hmk]; simpa using congrFun hrep 0,
    by rw [hmk]; simpa using congrFun hrep 1⟩

theorem bsScaleP1First_rep {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    ∃ k : ℂ, k ≠ 0 ∧ (scaleP1First c p).rep 0 = k * (c * p.rep 0) ∧
      (scaleP1First c p).rep 1 = k * p.rep 1 := by
  have hne : (![c * p.rep 0, p.rep 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i
    · exact (mul_eq_zero.mp (by simpa using congrFun h0 0)).resolve_left hc
    · simpa using congrFun h0 1)
  obtain ⟨k, hk, hrep⟩ := rep_mkP1_bs ![c * p.rep 0, p.rep 1] hne
  rw [scaleP1First_of_ne_zero hc p hne]
  exact ⟨k, hk, by simpa using congrFun hrep 0, by simpa using congrFun hrep 1⟩

theorem bsSwapP1_inc_to_bl {a b s : ℂ} (ha : a = 0) (hb : b ≠ 0) {z e : P1Point}
    (h : a * z.rep 1 * e.rep 1 = b * (z.rep 0 + s * z.rep 1) * e.rep 0) :
    (0 : ℂ) * (swapP1 z).rep 0 * e.rep 1 =
      ((swapP1 z).rep 1 - (-s) * (swapP1 z).rep 0) * e.rep 0 := by
  obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep z
  rw [ha, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
  rw [hk0, hk1]; linear_combination -k * (h.resolve_left hb)

theorem bsBl_inc_to_swapP1 {a b s : ℂ} (ha : a = 0) {z : ℂ} (hz : z = 0) {p e : P1Point}
    (h : z * p.rep 0 * e.rep 1 = (p.rep 1 - (-s) * p.rep 0) * e.rep 0) :
    a * (swapP1 p).rep 1 * e.rep 1 = b * ((swapP1 p).rep 0 + s * (swapP1 p).rep 1) * e.rep 0 := by
  obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep p
  rw [hz, zero_mul, zero_mul] at h
  rw [ha, zero_mul, zero_mul, hk0, hk1]; linear_combination b * k * h

theorem bsBl_inc_to_neg_swapP1 {a b s : ℂ} (ha : a = 0) {z : ℂ} (hz : z = 0) {p e : P1Point}
    (h : z * p.rep 0 * e.rep 1 = (p.rep 1 - (-s) * p.rep 0) * e.rep 0) :
    a * (scaleP1First (-1) (swapP1 p)).rep 1 * e.rep 1 =
      b * ((scaleP1First (-1) (swapP1 p)).rep 0 - s *
        (scaleP1First (-1) (swapP1 p)).rep 1) * e.rep 0 := by
  obtain ⟨k₁, _, hk10, hk11⟩ := bsSwapP1_rep p
  obtain ⟨k₂, _, hk20, hk21⟩ := bsScaleP1First_rep (by norm_num : (-1 : ℂ) ≠ 0) (swapP1 p)
  rw [hz, zero_mul, zero_mul] at h
  rw [ha, zero_mul, zero_mul, hk20, hk21, hk10, hk11]; linear_combination -b * k₂ * k₁ * h

theorem bsNeg_swapP1_inc_to_bl {a b s : ℂ} (ha : a = 0) (hb : b ≠ 0) {z e : P1Point}
    (h : a * z.rep 1 * e.rep 1 = b * (z.rep 0 - s * z.rep 1) * e.rep 0) :
    (0 : ℂ) * (swapP1 (scaleP1First (-1) z)).rep 0 * e.rep 1 =
      ((swapP1 (scaleP1First (-1) z)).rep 1 - (-s) *
        (swapP1 (scaleP1First (-1) z)).rep 0) * e.rep 0 := by
  obtain ⟨k₁, _, hk10, hk11⟩ := bsScaleP1First_rep (by norm_num : (-1 : ℂ) ≠ 0) z
  obtain ⟨k₂, _, hk20, hk21⟩ := bsSwapP1_rep (scaleP1First (-1) z)
  rw [ha, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
  rw [hk20, hk21, hk10, hk11]; linear_combination k₂ * k₁ * (h.resolve_left hb)

theorem bsNeg_swapP1_inc_to_bl_inf {a b s : ℂ} (ha : a = 0) (hb : b ≠ 0) {z e : P1Point}
    (h : a * z.rep 1 * e.rep 1 = b * (z.rep 0 + s * z.rep 1) * e.rep 0) :
    (0 : ℂ) * (scaleP1First (-1) (swapP1 z)).rep 0 * e.rep 1 =
      ((scaleP1First (-1) (swapP1 z)).rep 1 - s *
        (scaleP1First (-1) (swapP1 z)).rep 0) * e.rep 0 := by
  obtain ⟨k₁, _, hk10, hk11⟩ := bsSwapP1_rep z
  obtain ⟨k₂, _, hk20, hk21⟩ := bsScaleP1First_rep (by norm_num : (-1 : ℂ) ≠ 0) (swapP1 z)
  rw [ha, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
  rw [hk20, hk21, hk10, hk11]; linear_combination -k₂ * k₁ * (h.resolve_left hb)

theorem hirzebruchProj_swapBase {n : ℤ} (h : HirzebruchSurface n) :
    hirzebruchProj (hirzebruchSwapBase h) = swapP1 (hirzebruchProj h) := by
  induction h using Quotient.ind with | _ a =>
  rcases a with ⟨⟨b, z⟩, p⟩
  cases b
  · simp only [hirzebruchSwapBase_mk, Bool.not_false, hirzebruchProj_mk_true,
      hirzebruchProj_mk_false]
    obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep (mkP1 ![z, 1] (mkP1_z_one_ne_zero z))
    obtain ⟨c, _, hc⟩ := bsRep_mkP1 ![z, 1] (mkP1_z_one_ne_zero z)
    rw [bsP1_eq_iff_cross, hk0, hk1, congrFun hc 0, congrFun hc 1]
    obtain ⟨d, _, hd⟩ := bsRep_mkP1 ![1, z] (mkP1_one_w_ne_zero z)
    rw [congrFun hd 0, congrFun hd 1]; simp; ring
  · simp only [hirzebruchSwapBase_mk, Bool.not_true, hirzebruchProj_mk_false,
      hirzebruchProj_mk_true]
    obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep (mkP1 ![1, z] (mkP1_one_w_ne_zero z))
    obtain ⟨c, _, hc⟩ := bsRep_mkP1 ![1, z] (mkP1_one_w_ne_zero z)
    rw [bsP1_eq_iff_cross, hk0, hk1, congrFun hc 0, congrFun hc 1]
    obtain ⟨d, _, hd⟩ := bsRep_mkP1 ![z, 1] (mkP1_z_one_ne_zero z)
    rw [congrFun hd 0, congrFun hd 1]; simp; ring

/-- Fiber coordinate of `HirzebruchSurface 1` over `w = 0` (`p1Inf`). -/
def hirzInfFiberCoord : HirzebruchSurface 1 → P1Point :=
  Quotient.lift (fun a ↦ if a.1.1 ∧ a.1.2 = 0 then a.2 else p1Zero)
    (fun a b h ↦ by
      rcases h with ⟨hb, hz, hp⟩ | ⟨_, ha0, _, _⟩
      · simp [hb, hz, hp]
      · have ha' : ¬ (a.1.1 ∧ a.1.2 = 0) := fun ⟨_, hz⟩ ↦ ha0 hz
        have hb' : ¬ (b.1.1 ∧ b.1.2 = 0) := fun ⟨_, hz⟩ ↦ by
          rcases a with ⟨⟨ba, za⟩, _⟩; rcases b with ⟨⟨bb, zb⟩, _⟩
          dsimp only at *; simp_all
        simp [ha', hb'])

theorem hirzInfFiberCoord_mk_true_zero (p : P1Point) :
    hirzInfFiberCoord (Quotient.mk (hirzebruchSetoid 1) ((true, 0), p)) = p := by
  change (if true ∧ (0 : ℂ) = 0 then p else p1Zero) = p; simp

theorem hirz_eq_mk_true_zero_of_proj_inf {h : HirzebruchSurface 1}
    (hp : hirzebruchProj h = p1Inf) :
    h = Quotient.mk (hirzebruchSetoid 1) ((true, 0), hirzInfFiberCoord h) := by
  induction h using Quotient.ind with | _ a =>
  rcases a with ⟨⟨b, z⟩, p⟩
  cases b
  · rw [hirzebruchProj_mk_false, p1Inf_def, mkP1_eq_iff_cross] at hp; simp at hp
  · rw [hirzebruchProj_mk_true, p1Inf_def, mkP1_eq_iff_cross] at hp
    have hz : z = 0 := by simpa using hp.symm
    subst hz; rw [hirzInfFiberCoord_mk_true_zero]

end

end Papers.arxiv_2511_04561
