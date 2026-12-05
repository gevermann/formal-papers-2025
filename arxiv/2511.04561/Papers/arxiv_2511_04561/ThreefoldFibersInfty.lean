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

public import Papers.arxiv_2511_04561.ThreefoldFibers

import all Papers.arxiv_2511_04561.BlowupSurfacesF1
import all Papers.arxiv_2511_04561.CurveBlowups
import all Papers.arxiv_2511_04561.ExtensionBundle
import all Papers.arxiv_2511_04561.ThreefoldBlowup
import all Papers.arxiv_2511_04561.ThreefoldContraction
import Mathlib.Tactic.LinearCombination

/-!
# Special Surface Fiber over `t = ∞` and Exceptional-Line Witnesses (`Theorem 4.25 (iii)`)

Constructs the genuine full-preimage surface fiber equivalences over `t = ∞` for
`BlowupThreefoldXTilde κ` and `CompactModuliSpace κ`, together with surviving exceptional-line
witnesses over all four special-fiber surfaces `A₀, B₀¹, B_∞⁰, B_∞^∞`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Fiber over `t = ∞` (`Theorem 4.25 (iii)`):**
   `xTildeBInf0EquivBl4F1 : xTildeBInf0 κ ≃ Bl4F1 0 κ.κ₀ 0 1`,
   `xTildeBInfInfEquivBl4F1 : xTildeBInfInf κ ≃ Bl4F1 (-β_+) (-β_-) 0 (-1)`,
   `excFInfPlusEquivP1ProdP1`, `excFInfMinusEquivP1ProdP1`, `fiberInfty_eq_union`, and all four
   nonempty pairwise intersections `ℬ_∞^{0,∞} ∩ ℱ_∞^{±}`.
2. **Surviving exceptional-line witnesses inside `CompactModuliSpace κ`:**
   explicit non-deleted exceptional points in `stratumA0`, `stratumB01`, `stratumBInf0`, and
   `stratumBInfInf` over every single one of the four blow-up centers on each surface.
-/

public section

open Complex Matrix
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### 1. Fiber over `t = ∞`: `ℬ_∞⁰`, `ℬ_∞^∞`, `ℱ_∞⁺`, `ℱ_∞⁻` (`Theorem 4.25 (iii)`) -/

/-- Exceptional divisor `ℱ_∞⁺ = ℙ¹_ℂ × ℙ¹_ℂ` over `(𝒜_∞, P¹ = 0)` inside
`BlowupThreefoldXTilde κ`. -/
def excFInfPlusX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
    a.y ∈ mtAInf ∧ a.z = p1Zero}

theorem excFInfPlusX_def (κ : SpectralData) :
    excFInfPlusX κ = {x | ∃ a : XTildeChartAInf,
      x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧ a.y ∈ mtAInf ∧ a.z = p1Zero} := by rfl

/-- Exceptional divisor `ℱ_∞⁻ = ℙ¹_ℂ × ℙ¹_ℂ` over `(𝒜_∞, P¹ = -1)` inside
`BlowupThreefoldXTilde κ`. -/
def excFInfMinusX (κ : SpectralData) : Set (BlowupThreefoldXTilde κ) :=
  {x | ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
    a.y ∈ mtAInf ∧ a.z = p1OfComplex (-1)}

theorem excFInfMinusX_def (κ : SpectralData) :
    excFInfMinusX κ = {x | ∃ a : XTildeChartAInf,
      x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧ a.y ∈ mtAInf ∧ a.z = p1OfComplex (-1)} := by
  rfl

private def excFInfPlusChart (qe : P1Point × P1Point) : XTildeChartAInf :=
  let y := mtAInfEquivP1.symm qe.1
  have hv1 := (bsP1Inf_rep y.2.2.2).1; have hz0 := (bsP1Zero_rep rfl).1
  ⟨y.1, mtAInf_subset_extChartOpen_c1 y.2, Or.inr y.2, p1Zero, qe.2, p1Zero,
    by simp [hv1, hz0], by simp [hv1, hz0]⟩

/-- Explicit isomorphism `ℱ_∞⁺ ≃ ℙ¹_ℂ × ℙ¹_ℂ` (`Theorem 4.25 (iii)`). -/
def excFInfPlusEquivP1ProdP1 (κ : SpectralData) : excFInfPlusX κ ≃ P1Point × P1Point where
  toFun x := (mtAInfEquivP1 ⟨x.2.choose.y, x.2.choose_spec.2.1⟩, x.2.choose.e1Plus)
  invFun qe :=
    ⟨Quotient.mk (xTildeSetoid κ) (.aInf (excFInfPlusChart qe)),
      ⟨excFInfPlusChart qe, rfl, (mtAInfEquivP1.symm qe.1).2, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    have ha := hx.choose_spec; let a := hx.choose
    have he1m : a.e1Minus = p1Zero := by
      have hv1 := (bsP1Inf_rep ha.2.1.2.2).1; have hv0 := (bsP1Inf_rep ha.2.1.2.2).2
      have hz0 := (bsP1Zero_rep ha.2.2).1; have hz1 := (bsP1Zero_rep ha.2.2).2
      have hm := a.inc_1Minus; rw [hv1, zero_mul, zero_mul, hz0, zero_add] at hm
      exact bsEq_p1Zero ((mul_eq_zero.mp hm.symm).resolve_left (mul_ne_zero hv0 hz1))
    apply Subtype.ext; dsimp only; conv_rhs => rw [ha.1]
    exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.aInf u))
      (XTildeChartAInf.ext (congrArg Subtype.val (mtAInfEquivP1.left_inv ⟨a.y, ha.2.1⟩))
        ha.2.2.symm rfl he1m.symm)
  right_inv qe := by
    dsimp only; set y := mtAInfEquivP1.symm qe.1
    have hx₀ : Quotient.mk (xTildeSetoid κ) (.aInf (excFInfPlusChart qe)) ∈ excFInfPlusX κ :=
      ⟨excFInfPlusChart qe, rfl, y.2, rfl⟩
    have hex := xTilde_aInf_unique hx₀.choose_spec.2.1 hx₀.choose_spec.1.symm
    have hy_sub : (⟨hx₀.choose.y, hx₀.choose_spec.2.1⟩ : mtAInf) = y :=
      Subtype.ext (congrArg XTildeChartAInf.y hex)
    refine Prod.ext ?_ (congrArg XTildeChartAInf.e1Plus hex)
    rw [hy_sub]; exact mtAInfEquivP1.right_inv qe.1

private def excFInfMinusChart (qe : P1Point × P1Point) : XTildeChartAInf :=
  let y := mtAInfEquivP1.symm qe.1
  have hv1 := (bsP1Inf_rep y.2.2.2).1
  have hz0' : (p1OfComplex (-1)).rep 0 + (p1OfComplex (-1)).rep 1 = 0 := by
    rw [(bsP1OfComplex_rep (p := p1OfComplex (-1)) rfl).2]; ring
  ⟨y.1, mtAInf_subset_extChartOpen_c1 y.2, Or.inr y.2, p1OfComplex (-1),
    p1Zero, qe.2, by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, hz0']⟩

/-- Explicit isomorphism `ℱ_∞⁻ ≃ ℙ¹_ℂ × ℙ¹_ℂ` (`Theorem 4.25 (iii)`). -/
def excFInfMinusEquivP1ProdP1 (κ : SpectralData) : excFInfMinusX κ ≃ P1Point × P1Point where
  toFun x := (mtAInfEquivP1 ⟨x.2.choose.y, x.2.choose_spec.2.1⟩, x.2.choose.e1Minus)
  invFun qe :=
    ⟨Quotient.mk (xTildeSetoid κ) (.aInf (excFInfMinusChart qe)),
      ⟨excFInfMinusChart qe, rfl, (mtAInfEquivP1.symm qe.1).2, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    have ha := hx.choose_spec; let a := hx.choose
    have he1p : a.e1Plus = p1Zero := by
      have hv1 := (bsP1Inf_rep ha.2.1.2.2).1; have hv0 := (bsP1Inf_rep ha.2.1.2.2).2
      obtain ⟨hz1, hz0⟩ := bsP1OfComplex_rep ha.2.2
      have hz0ne : a.z.rep 0 ≠ 0 := by rw [hz0]; exact mul_ne_zero (by norm_num) hz1
      have hp := a.inc_1Plus; rw [hv1, zero_mul, zero_mul] at hp
      exact bsEq_p1Zero ((mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero hv0 hz0ne))
    apply Subtype.ext; dsimp only; conv_rhs => rw [ha.1]
    exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.aInf u))
      (XTildeChartAInf.ext (congrArg Subtype.val (mtAInfEquivP1.left_inv ⟨a.y, ha.2.1⟩))
        ha.2.2.symm he1p.symm rfl)
  right_inv qe := by
    dsimp only; set y := mtAInfEquivP1.symm qe.1
    have hx₀ : Quotient.mk (xTildeSetoid κ) (.aInf (excFInfMinusChart qe)) ∈ excFInfMinusX κ :=
      ⟨excFInfMinusChart qe, rfl, y.2, rfl⟩
    have hex := xTilde_aInf_unique hx₀.choose_spec.2.1 hx₀.choose_spec.1.symm
    have hy_sub : (⟨hx₀.choose.y, hx₀.choose_spec.2.1⟩ : mtAInf) = y :=
      Subtype.ext (congrArg XTildeChartAInf.y hex)
    refine Prod.ext ?_ (congrArg XTildeChartAInf.e1Minus hex)
    rw [hy_sub]; exact mtAInfEquivP1.right_inv qe.1

/-- Full strict-transform surface `ℬ_∞⁰ ⊆ BlowupThreefoldXTilde κ` (`π⁻¹(B_∞⁰)` in `X̃`,
genuine `Bl₄(𝔽₁)`). -/
abbrev xTildeBInf0 (κ : SpectralData) : Type :=
  {x : BlowupThreefoldXTilde κ // compactThreefoldProj (xTildeProj x) ∈ mtBInf0}

/-- Full strict-transform surface `ℬ_∞^∞ ⊆ BlowupThreefoldXTilde κ` (`π⁻¹(B_∞^∞)` in `X̃`,
genuine `Bl₄(𝔽₁)`). -/
abbrev xTildeBInfInf (κ : SpectralData) : Type :=
  {x : BlowupThreefoldXTilde κ // compactThreefoldProj (xTildeProj x) ∈ mtBInfInf}

private theorem mtBInf0_mem_AInf_iff {y : BlowupMTilde} (hy : y ∈ mtBInf0) :
    y ∈ mtAInf ↔ y.v = p1Inf := by
  refine ⟨fun h ↦ h.2.2, fun hv ↦ ?_⟩
  obtain ⟨ht1, ht0⟩ := bsP1Inf_rep hy.1; obtain ⟨_, hq1⟩ := bsP1Zero_rep hy.2
  have hh1 := bsM_h1_rep y; rw [ht1, zero_mul, zero_mul] at hh1
  exact ⟨hy.1, bsEq_p1Inf ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)), hv⟩

private theorem mtBInf0_notMem_centers_of {y : BlowupMTilde} (hy : y ∈ mtBInf0)
    (hv0 : y.v ≠ p1Zero) (hvinf : y.v ≠ p1Inf) : y ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
  simp only [Set.mem_union, not_or]
  exact ⟨⟨⟨fun h ↦ hv0 h.2, fun h ↦ p1Zero_ne_p1One (hy.2.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (hy.2.symm.trans h.1)⟩, fun h ↦ hvinf h.2.2⟩

private theorem hirz_binf0_proj_cases {x₀ : CompactThreefoldX}
    (hx : compactThreefoldProj x₀ ∈ mtBInf0) :
    (hirzebruchProj (surfaceBInf0EquivHirzebruch1 ⟨x₀, hx⟩) = p1Zero ↔
      (compactThreefoldProj x₀).v = p1Zero) ∧
    (hirzebruchProj (surfaceBInf0EquivHirzebruch1 ⟨x₀, hx⟩) = p1Inf ↔
      (compactThreefoldProj x₀).v = p1Inf) := by
  rw [surfaceBInf0EquivHirzebruch1_props.1 ⟨x₀, hx⟩]; exact ⟨Iff.rfl, Iff.rfl⟩

private theorem binf0_at_zero_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtBInf0)
    (hv : (compactThreefoldProj (xTildeProj x)).v = p1Zero) :
    ∃ a : XTildeChartQ0Inf κ, x = Quotient.mk (xTildeSetoid κ) (.q0Inf a) ∧
      a.y ∈ mtBInf0 ∧ a.y.v = p1Zero := by
  have hQ0 : compactThreefoldProj (xTildeProj x) ∈ mtQ0 := ⟨hx.2, hv⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
  · exact ⟨a, rfl, hx, hv⟩
  · exact absurd hQ0 (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inr h))
  · exact absurd (Or.inl (Or.inr hQ0)) a.hy.1
  · exact absurd (Or.inl (Or.inr hQ0)) a.hy
  · exact absurd hQ0 (fun h ↦ a.hx (Or.inl (Or.inl (Or.inl h))))

private theorem aInf_chart_of_mem {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hAI : compactThreefoldProj (xTildeProj x) ∈ mtAInf) :
    ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
      a.y = compactThreefoldProj (xTildeProj x) := by
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd (Or.inr hAI) a.hy.1
  · exact absurd (Or.inr hAI) a.hy.1
  · exact absurd (Or.inr hAI) a.hy.1
  · exact absurd (Or.inr hAI) a.hy.1
  · exact absurd hAI (fun h ↦ a.hy.2 (Or.inl h))
  · exact ⟨a, rfl, rfl⟩
  · exact absurd hAI (fun h ↦ a.hx (Or.inr h))

private theorem binf0_at_inf_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtBInf0)
    (hv : (compactThreefoldProj (xTildeProj x)).v = p1Inf) :
    ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
      a.y ∈ mtBInf0 ∧ a.y ∈ mtAInf := by
  have hAI := (mtBInf0_mem_AInf_iff hx).mpr hv
  obtain ⟨a, rfl, hay⟩ := aInf_chart_of_mem hAI; exact ⟨a, rfl, hay.symm ▸ hx, hay.symm ▸ hAI⟩

private def binf0AtZeroChart (κ : SpectralData) (c : {c : Bl4F1FinChart 0 κ.κ₀ // c.z = 0}) :
    XTildeChartQ0Inf κ :=
  let y := mtBInf0EquivP1.symm p1Zero
  have hyv : y.1.v = p1Zero := mtBInf0EquivP1.apply_symm_apply p1Zero
  have hnot : y.1 ∉ mtA0 ∪ mtQInf ∪ mtBInfInf := fun h ↦ h.elim (fun h' ↦ h'.elim
    (fun hA ↦ p1Zero_ne_p1Inf (hA.1.symm.trans y.2.1))
    (fun hQ ↦ p1Zero_ne_p1Inf (y.2.2.symm.trans hQ.1)))
    (fun hB ↦ p1Zero_ne_p1Inf (y.2.2.symm.trans hB.2))
  ⟨y.1, ⟨mtBInf0_chart_F y (bsP1Zero_rep hyv).2, hnot⟩, swapP1 c.1.p, c.1.e1, c.1.e2,
    by simpa using bsBl_inc_to_swapP1 (s := 0) (bsP1Zero_rep hyv).1 c.2 (by simpa using c.1.inc1),
    by obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep c.1.p
       have h := c.1.inc2; rw [c.2, zero_mul, zero_mul] at h
       rw [(bsP1Zero_rep hyv).1, zero_mul, zero_mul, hk0, hk1]
       linear_combination y.1.v.rep 1 * k * h⟩

private def binf0AtInfChart (d : {d : Bl4F1InfChart 0 1 // d.w = 0}) : XTildeChartAInf :=
  let y := mtBInf0EquivP1.symm p1Inf
  have hyv : y.1.v = p1Inf := mtBInf0EquivP1.apply_symm_apply p1Inf
  have hAI : y.1 ∈ mtAInf := (mtBInf0_mem_AInf_iff y.2).mpr hyv
  have h1 := bsBl_inc_to_neg_swapP1 (a := y.1.v.rep 1) (b := y.1.v.rep 0) (s := 0)
    (bsP1Inf_rep hyv).1 d.2 (by simpa using d.1.inc1)
  have h2 := bsBl_inc_to_neg_swapP1 (a := y.1.v.rep 1) (b := y.1.v.rep 0) (s := -1)
    (bsP1Inf_rep hyv).1 d.2 (by simpa using d.1.inc2)
  have hsp : scaleP1First (-1) (swapP1 d.1.p) = swapP1 (scaleP1First (-1) d.1.p) := by
    rw [swapP1_scaleP1First (by norm_num : (-1 : ℂ) ≠ 0), inv_neg, inv_one]
  ⟨y.1, mtBInf0_chart_T y (bsP1Inf_rep hyv).2, Or.inr hAI,
    swapP1 (scaleP1First (-1) d.1.p), d.1.f1, d.1.f2,
    by simpa [hsp] using h1, by simpa [hsp] using h2⟩

/-- Explicit full-preimage surface isomorphism `xTildeBInf0 κ ≃ Bl4F1 0 κ.κ₀ 0 1`
(`Bl₄(𝔽₁)` with two centers over `B_∞⁰ ∩ Q⁰` and two centers over `B_∞⁰ ∩ A_∞`). -/
def xTildeBInf0EquivBl4F1 (κ : SpectralData) : xTildeBInf0 κ ≃ Bl4F1 0 κ.κ₀ 0 1 :=
  let S := {x : BlowupThreefoldXTilde κ | compactThreefoldProj (xTildeProj x) ∈ mtBInf0}
  let eZeroChart :
      {x : S // hirzebruchProj (surfaceBInf0EquivHirzebruch1 ⟨xTildeProj x.1, x.2⟩) = p1Zero} ≃
      {c : Bl4F1FinChart 0 κ.κ₀ // c.z = 0} :=
    { toFun x :=
        let a := (binf0_at_zero_exists x.1.2 ((hirz_binf0_proj_cases x.1.2).1.mp x.2)).choose
        have ha := (binf0_at_zero_exists x.1.2 ((hirz_binf0_proj_cases x.1.2).1.mp x.2)).choose_spec
        have hv0 := (bsP1Zero_rep ha.2.2).1; have hv1 := (bsP1Zero_rep ha.2.2).2
        ⟨⟨0, swapP1 a.z, a.eQ0Plus, a.eQ0Minus,
          by simpa using bsSwapP1_inc_to_bl (s := 0) hv0 hv1 (by simpa using a.inc_Q0Plus),
          by obtain ⟨k, _, hk0, hk1⟩ := bsSwapP1_rep a.z
             have h := a.inc_Q0Minus; rw [hv0, zero_mul, zero_mul, mul_assoc, zero_eq_mul] at h
             rw [hk0, hk1]; linear_combination -k * (h.resolve_left hv1)⟩, rfl⟩
      invFun c :=
        let y := mtBInf0EquivP1.symm p1Zero
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Inf (binf0AtZeroChart κ c)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_q0Inf,
                 compactThreefoldProj_mk]; exact y.2⟩,
          (hirz_binf0_proj_cases _).1.mpr (by
            rw [xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk]
            exact mtBInf0EquivP1.apply_symm_apply p1Zero)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, h0⟩
        set a := (binf0_at_zero_exists hx ((hirz_binf0_proj_cases hx).1.mp h0)).choose
        have ha := (binf0_at_zero_exists hx ((hirz_binf0_proj_cases hx).1.mp h0)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtBInf0EquivP1.symm p1Zero).1 = a.y := by
          have hm := congrArg Subtype.val (mtBInf0EquivP1.left_inv ⟨a.y, ha.2.1⟩)
          change (mtBInf0EquivP1.symm a.y.v).1 = a.y at hm; rw [ha.2.2] at hm; exact hm
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.q0Inf u))
          (XTildeChartQ0Inf.ext hy_eq (swapP1_involutive a.z) rfl rfl)
      right_inv c := by
        rcases c with ⟨c, hz⟩; dsimp only
        have hyB := (mtBInf0EquivP1.symm p1Zero).2
        have hyv : (mtBInf0EquivP1.symm p1Zero).1.v = p1Zero :=
          mtBInf0EquivP1.apply_symm_apply p1Zero
        let a₀ := binf0AtZeroChart κ ⟨c, hz⟩
        have haeq := (xTilde_q0Inf_unique ⟨hyB.2, hyv⟩
          (binf0_at_zero_exists (x := Quotient.mk (xTildeSetoid κ) (.q0Inf a₀))
            (by rw [xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk]; exact hyB)
            (by rw [xTildeProj_mk, xTildePreProj_q0Inf,
              compactThreefoldProj_mk]; exact hyv)).choose_spec.1).symm
        apply Subtype.ext; refine Bl4F1FinChart.ext hz.symm
          (by dsimp only; rw [haeq]; exact swapP1_involutive c.p)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  let eInfChart :
      {x : S // hirzebruchProj (surfaceBInf0EquivHirzebruch1 ⟨xTildeProj x.1, x.2⟩) = p1Inf} ≃
      {d : Bl4F1InfChart 0 1 // d.w = 0} :=
    { toFun x :=
        let a := (binf0_at_inf_exists x.1.2 ((hirz_binf0_proj_cases x.1.2).2.mp x.2)).choose
        have ha := (binf0_at_inf_exists x.1.2 ((hirz_binf0_proj_cases x.1.2).2.mp x.2)).choose_spec
        have hv1 := (bsP1Inf_rep ha.2.2.2.2).1; have hv0 := (bsP1Inf_rep ha.2.2.2.2).2
        ⟨⟨0, scaleP1First (-1) (swapP1 a.z), a.e1Plus, a.e1Minus,
          by simpa using bsNeg_swapP1_inc_to_bl_inf (s := 0) hv1 hv0 (by simpa using a.inc_1Plus),
          by simpa using bsNeg_swapP1_inc_to_bl_inf (s := 1) hv1 hv0 (by simpa using a.inc_1Minus)⟩,
          rfl⟩
      invFun d :=
        let y := mtBInf0EquivP1.symm p1Inf
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.aInf (binf0AtInfChart d)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_aInf,
                 compactThreefoldProj_mk]; exact y.2⟩,
          (hirz_binf0_proj_cases _).2.mpr (by
            rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]
            exact mtBInf0EquivP1.apply_symm_apply p1Inf)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, hi⟩
        set a := (binf0_at_inf_exists hx ((hirz_binf0_proj_cases hx).2.mp hi)).choose
        have ha := (binf0_at_inf_exists hx ((hirz_binf0_proj_cases hx).2.mp hi)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtBInf0EquivP1.symm p1Inf).1 = a.y := by
          have hm := congrArg Subtype.val (mtBInf0EquivP1.left_inv ⟨a.y, ha.2.1⟩)
          change (mtBInf0EquivP1.symm a.y.v).1 = a.y at hm; rw [ha.2.2.2.2] at hm; exact hm
        have hzeq : swapP1 (scaleP1First (-1) (scaleP1First (-1) (swapP1 a.z))) = a.z := by
          rw [scaleP1First_mul (by norm_num) (by norm_num), neg_mul_neg, one_mul, scaleP1First_one,
            swapP1_involutive]
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.aInf u))
          (XTildeChartAInf.ext hy_eq hzeq rfl rfl)
      right_inv d := by
        rcases d with ⟨d, hw⟩; dsimp only
        have hyB := (mtBInf0EquivP1.symm p1Inf).2
        have hAI : (mtBInf0EquivP1.symm p1Inf).1 ∈ mtAInf :=
          (mtBInf0_mem_AInf_iff hyB).mpr (mtBInf0EquivP1.apply_symm_apply p1Inf)
        let a₀ := binf0AtInfChart ⟨d, hw⟩
        have haeq := (xTilde_aInf_unique hAI
          (binf0_at_inf_exists (x := Quotient.mk (xTildeSetoid κ) (.aInf a₀))
            (by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]; exact hyB)
            (by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]
                exact mtBInf0EquivP1.apply_symm_apply p1Inf)).choose_spec.1).symm
        have hpeq : scaleP1First (-1) (swapP1 (swapP1 (scaleP1First (-1) d.p))) = d.p := by
          rw [swapP1_involutive, scaleP1First_mul (by norm_num) (by norm_num), neg_mul_neg, one_mul,
            scaleP1First_one]
        apply Subtype.ext; refine Bl4F1InfChart.ext hw.symm (by dsimp only; rw [haeq]; exact hpeq)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  blowupCurveEquivSurface S mtBInf0 bl4F1Proj (bl4F1Proj_surjective 0 κ.κ₀ 0 1)
    (fun _ _ hp h0 hi ↦
      bl4F1Proj_inj_of_notMem_centers hp (bl4F1Proj_notMem_centers_of_proj_ne h0 hi))
    surfaceBInf0EquivHirzebruch1 (fun _ hx ↦ hx)
    (fun x h0 hi ↦ mtBInf0_notMem_centers_of x.2
      (fun hv0 ↦ h0 ((hirz_binf0_proj_cases x.2).1.mpr hv0))
      (fun hvi ↦ hi ((hirz_binf0_proj_cases x.2).2.mpr hvi)))
    (fun h h0 hi ↦ by
      set x₀ := surfaceBInf0EquivHirzebruch1.symm h
      have hnv0 : (compactThreefoldProj x₀.1).v ≠ p1Zero := fun hv0 ↦ h0 <| by
        have hb := (hirz_binf0_proj_cases x₀.2).1.mpr hv0; simpa [x₀] using hb
      have hnvi : (compactThreefoldProj x₀.1).v ≠ p1Inf := fun hvi ↦ hi <| by
        have hb := (hirz_binf0_proj_cases x₀.2).2.mpr hvi; simpa [x₀] using hb
      refine ⟨mtBInf0_notMem_centers_of x₀.2 hnv0 hnvi, ?_⟩
      rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_plain]; exact x₀.2)
    (eZeroChart.trans (bl4F1ZeroFiberEquiv 0 κ.κ₀ 0 1).symm)
    (eInfChart.trans (bl4F1InfFiberEquiv 0 κ.κ₀ 0 1).symm)

private theorem mtBInfInf_mem_AInf_iff {y : BlowupMTilde} (hy : y ∈ mtBInfInf) :
    y ∈ mtAInf ↔ y.u = p1Inf := by
  refine ⟨fun h ↦ h.2.1, fun hu ↦ ?_⟩
  obtain ⟨ht1, ht0⟩ := bsP1Inf_rep hy.1; obtain ⟨_, hq0⟩ := bsP1Inf_rep hy.2
  have hh2 := bsM_h2_rep y; rw [ht1, zero_mul, zero_mul] at hh2
  exact ⟨hy.1, hu, bsEq_p1Inf ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))⟩

private theorem mtBInfInf_notMem_centers_of {y : BlowupMTilde} (hy : y ∈ mtBInfInf)
    (hu0 : y.u ≠ p1Zero) (hui : y.u ≠ p1Inf) : y ∉ mtQ0 ∪ mtQ1 ∪ mtQInf ∪ mtAInf := by
  simp only [Set.mem_union, not_or]
  exact ⟨⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hy.2),
    fun h ↦ p1One_ne_p1Inf (h.1.symm.trans hy.2)⟩, fun h ↦ hu0 h.2⟩, fun h ↦ hui h.2.1⟩

private theorem hirz_binfinf_proj_cases {x₀ : CompactThreefoldX}
    (hx : compactThreefoldProj x₀ ∈ mtBInfInf) :
    (hirzebruchProj (surfaceBInfInfEquivHirzebruch1 ⟨x₀, hx⟩) = p1Zero ↔
      (compactThreefoldProj x₀).u = p1Zero) ∧
    (hirzebruchProj (surfaceBInfInfEquivHirzebruch1 ⟨x₀, hx⟩) = p1Inf ↔
      (compactThreefoldProj x₀).u = p1Inf) := by
  rw [surfaceBInfInfEquivHirzebruch1_props.1 ⟨x₀, hx⟩]; exact ⟨Iff.rfl, Iff.rfl⟩

private theorem binfinf_at_zero_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtBInfInf)
    (hu : (compactThreefoldProj (xTildeProj x)).u = p1Zero) :
    ∃ a : XTildeChartQInfInf κ, x = Quotient.mk (xTildeSetoid κ) (.qInfInf a) ∧
      a.y ∈ mtBInfInf ∧ a.y.u = p1Zero := by
  have hQInf : compactThreefoldProj (xTildeProj x) ∈ mtQInf := ⟨hx.2, hu⟩
  induction x using Quotient.ind with | _ s =>
  rcases s with a | a | a | a | a | a | a
  · exact absurd hQInf (fun h ↦ a.hy.2 (Or.inl (Or.inl h)))
  · exact absurd hQInf (fun h ↦ a.hy.2 (Or.inl (Or.inr h)))
  · exact absurd hx (fun h ↦ a.hy.2 (Or.inr h))
  · exact ⟨a, rfl, hx, hu⟩
  · exact absurd (Or.inr hQInf) a.hy.1
  · exact absurd (Or.inr hQInf) a.hy
  · exact absurd hQInf (fun h ↦ a.hx (Or.inl (Or.inr h)))

private theorem binfinf_at_inf_exists {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hx : compactThreefoldProj (xTildeProj x) ∈ mtBInfInf)
    (hu : (compactThreefoldProj (xTildeProj x)).u = p1Inf) :
    ∃ a : XTildeChartAInf, x = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
      a.y ∈ mtBInfInf ∧ a.y ∈ mtAInf := by
  have hAI := (mtBInfInf_mem_AInf_iff hx).mpr hu
  obtain ⟨a, rfl, hay⟩ := aInf_chart_of_mem hAI; exact ⟨a, rfl, hay.symm ▸ hx, hay.symm ▸ hAI⟩

private def binfinfAtZeroChart (κ : SpectralData)
    (c : {c : Bl4F1FinChart (-inftyBranchPlus κ) (-inftyBranchMinus κ) // c.z = 0}) :
    XTildeChartQInfInf κ :=
  let y := mtBInfInfEquivP1.symm p1Zero
  have hyu : y.1.u = p1Zero := mtBInfInfEquivP1.apply_symm_apply p1Zero
  have hnot : y.1 ∉ mtA0 ∪ mtQ0 ∪ mtBInf0 := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
        fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.2)⟩,
      fun h ↦ p1Zero_ne_p1Inf (h.2.symm.trans y.2.2)⟩
  ⟨y.1, ⟨mtBInfInf_chart_F y (bsP1Zero_rep hyu).2, hnot⟩, swapP1 c.1.p, c.1.e1, c.1.e2,
    bsBl_inc_to_swapP1 (bsP1Zero_rep hyu).1 c.2 (by simpa using c.1.inc1),
    bsBl_inc_to_swapP1 (bsP1Zero_rep hyu).1 c.2 (by simpa using c.1.inc2)⟩

private def binfinfAtInfChart (d : {d : Bl4F1InfChart 0 (-1) // d.w = 0}) : XTildeChartAInf :=
  let y := mtBInfInfEquivP1.symm p1Inf
  have hyu : y.1.u = p1Inf := mtBInfInfEquivP1.apply_symm_apply p1Inf
  have hAI : y.1 ∈ mtAInf := (mtBInfInf_mem_AInf_iff y.2).mpr hyu
  ⟨y.1, mtBInfInf_chart_T y (bsP1Inf_rep hyu).2, Or.inr hAI, swapP1 d.1.p, d.1.f1, d.1.f2,
    by simpa using bsBl_inc_to_swapP1 (s :=
      0) (bsP1Inf_rep hAI.2.2).1 d.2 (by simpa using d.1.inc1),
    by simpa using bsBl_inc_to_swapP1 (s :=
      1) (bsP1Inf_rep hAI.2.2).1 d.2 (by simpa using d.1.inc2)⟩

/-- Explicit full-preimage surface isomorphism
`xTildeBInfInf κ ≃ Bl4F1 (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1)`
(`Bl₄(𝔽₁)` with two centers over `B_∞^∞ ∩ Q^∞` and two centers over `B_∞^∞ ∩ A_∞`). -/
def xTildeBInfInfEquivBl4F1 (κ : SpectralData) :
    xTildeBInfInf κ ≃ Bl4F1 (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1) :=
  let S := {x : BlowupThreefoldXTilde κ | compactThreefoldProj (xTildeProj x) ∈ mtBInfInf}
  let eZeroChart :
      {x : S // hirzebruchProj (surfaceBInfInfEquivHirzebruch1 ⟨xTildeProj x.1, x.2⟩) = p1Zero} ≃
      {c : Bl4F1FinChart (-inftyBranchPlus κ) (-inftyBranchMinus κ) // c.z = 0} :=
    { toFun x :=
        let a := (binfinf_at_zero_exists x.1.2 ((hirz_binfinf_proj_cases x.1.2).1.mp x.2)).choose
        have ha :=
          (binfinf_at_zero_exists x.1.2 ((hirz_binfinf_proj_cases x.1.2).1.mp x.2)).choose_spec
        have hu0 := (bsP1Zero_rep ha.2.2).1; have hu1 := (bsP1Zero_rep ha.2.2).2
        ⟨⟨0, swapP1 a.z, a.eQInfPlus, a.eQInfMinus,
          bsSwapP1_inc_to_bl hu0 hu1 a.inc_QInfPlus,
          bsSwapP1_inc_to_bl hu0 hu1 a.inc_QInfMinus⟩, rfl⟩
      invFun c :=
        let y := mtBInfInfEquivP1.symm p1Zero
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfInf (binfinfAtZeroChart κ c)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_qInfInf,
                 compactThreefoldProj_mk]; exact y.2⟩,
          (hirz_binfinf_proj_cases _).1.mpr (by
            rw [xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk]
            exact mtBInfInfEquivP1.apply_symm_apply p1Zero)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, h0⟩
        set a := (binfinf_at_zero_exists hx ((hirz_binfinf_proj_cases hx).1.mp h0)).choose
        have ha := (binfinf_at_zero_exists hx ((hirz_binfinf_proj_cases hx).1.mp h0)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtBInfInfEquivP1.symm p1Zero).1 = a.y := by
          have hm := congrArg Subtype.val (mtBInfInfEquivP1.left_inv ⟨a.y, ha.2.1⟩)
          change (mtBInfInfEquivP1.symm a.y.u).1 = a.y at hm; rw [ha.2.2] at hm; exact hm
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.qInfInf u))
          (XTildeChartQInfInf.ext hy_eq (swapP1_involutive a.z) rfl rfl)
      right_inv c := by
        rcases c with ⟨c, hz⟩; dsimp only
        have hyB := (mtBInfInfEquivP1.symm p1Zero).2
        have hyu : (mtBInfInfEquivP1.symm p1Zero).1.u = p1Zero :=
          mtBInfInfEquivP1.apply_symm_apply p1Zero
        let a₀ := binfinfAtZeroChart κ ⟨c, hz⟩
        have haeq := (xTilde_qInfInf_unique ⟨hyB.2, hyu⟩
          (binfinf_at_zero_exists (x := Quotient.mk (xTildeSetoid κ) (.qInfInf a₀))
            (by rw [xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk]; exact hyB)
            (by rw [xTildeProj_mk, xTildePreProj_qInfInf,
              compactThreefoldProj_mk]; exact hyu)).choose_spec.1).symm
        apply Subtype.ext; refine Bl4F1FinChart.ext hz.symm
          (by dsimp only; rw [haeq]; exact swapP1_involutive c.p)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  let eInfChart :
      {x : S // hirzebruchProj (surfaceBInfInfEquivHirzebruch1 ⟨xTildeProj x.1, x.2⟩) = p1Inf} ≃
      {d : Bl4F1InfChart 0 (-1) // d.w = 0} :=
    { toFun x :=
        let a := (binfinf_at_inf_exists x.1.2 ((hirz_binfinf_proj_cases x.1.2).2.mp x.2)).choose
        have ha :=
          (binfinf_at_inf_exists x.1.2 ((hirz_binfinf_proj_cases x.1.2).2.mp x.2)).choose_spec
        have hv1 := (bsP1Inf_rep ha.2.2.2.2).1; have hv0 := (bsP1Inf_rep ha.2.2.2.2).2
        ⟨⟨0, swapP1 a.z, a.e1Plus, a.e1Minus,
          by simpa using bsSwapP1_inc_to_bl (s := 0) hv1 hv0 (by simpa using a.inc_1Plus),
          by simpa using bsSwapP1_inc_to_bl (s := 1) hv1 hv0 (by simpa using a.inc_1Minus)⟩, rfl⟩
      invFun d :=
        let y := mtBInfInfEquivP1.symm p1Inf
        ⟨⟨Quotient.mk (xTildeSetoid κ) (.aInf (binfinfAtInfChart d)),
            by rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_aInf,
                 compactThreefoldProj_mk]; exact y.2⟩,
          (hirz_binfinf_proj_cases _).2.mpr (by
            rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]
            exact mtBInfInfEquivP1.apply_symm_apply p1Inf)⟩
      left_inv x := by
        rcases x with ⟨⟨x, hx⟩, hi⟩
        set a := (binfinf_at_inf_exists hx ((hirz_binfinf_proj_cases hx).2.mp hi)).choose
        have ha := (binfinf_at_inf_exists hx ((hirz_binfinf_proj_cases hx).2.mp hi)).choose_spec
        apply Subtype.ext; apply Subtype.ext; dsimp only
        have hy_eq : (mtBInfInfEquivP1.symm p1Inf).1 = a.y := by
          have hm := congrArg Subtype.val (mtBInfInfEquivP1.left_inv ⟨a.y, ha.2.1⟩)
          change (mtBInfInfEquivP1.symm a.y.u).1 = a.y at hm; rw [ha.2.2.2.1] at hm; exact hm
        conv_rhs => rw [ha.1]
        exact congrArg (fun u ↦ Quotient.mk (xTildeSetoid κ) (.aInf u))
          (XTildeChartAInf.ext hy_eq (swapP1_involutive a.z) rfl rfl)
      right_inv d := by
        rcases d with ⟨d, hw⟩; dsimp only
        have hyB := (mtBInfInfEquivP1.symm p1Inf).2
        have hAI : (mtBInfInfEquivP1.symm p1Inf).1 ∈ mtAInf :=
          (mtBInfInf_mem_AInf_iff hyB).mpr (mtBInfInfEquivP1.apply_symm_apply p1Inf)
        let a₀ := binfinfAtInfChart ⟨d, hw⟩
        have haeq := (xTilde_aInf_unique hAI
          (binfinf_at_inf_exists (x := Quotient.mk (xTildeSetoid κ) (.aInf a₀))
            (by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]; exact hyB)
            (by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]
                exact mtBInfInfEquivP1.apply_symm_apply p1Inf)).choose_spec.1).symm
        apply Subtype.ext; refine Bl4F1InfChart.ext hw.symm
          (by dsimp only; rw [haeq]; exact swapP1_involutive d.p)
          (by dsimp only; rw [haeq]; rfl) (by dsimp only; rw [haeq]; rfl) }
  blowupCurveEquivSurface S mtBInfInf bl4F1Proj
    (bl4F1Proj_surjective (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1))
    (fun _ _ hp h0 hi ↦
      bl4F1Proj_inj_of_notMem_centers hp (bl4F1Proj_notMem_centers_of_proj_ne h0 hi))
    surfaceBInfInfEquivHirzebruch1 (fun _ hx ↦ hx)
    (fun x h0 hi ↦ mtBInfInf_notMem_centers_of x.2
      (fun hu0 ↦ h0 ((hirz_binfinf_proj_cases x.2).1.mpr hu0))
      (fun hui ↦ hi ((hirz_binfinf_proj_cases x.2).2.mpr hui)))
    (fun h h0 hi ↦ by
      set x₀ := surfaceBInfInfEquivHirzebruch1.symm h
      have hnu0 : (compactThreefoldProj x₀.1).u ≠ p1Zero := fun hu0 ↦ h0 <| by
        have hb := (hirz_binfinf_proj_cases x₀.2).1.mpr hu0; simpa [x₀] using hb
      have hnui : (compactThreefoldProj x₀.1).u ≠ p1Inf := fun hui ↦ hi <| by
        have hb := (hirz_binfinf_proj_cases x₀.2).2.mpr hui; simpa [x₀] using hb
      refine ⟨mtBInfInf_notMem_centers_of x₀.2 hnu0 hnui, ?_⟩
      rw [Set.mem_ofPred_eq, xTildeProj_mk, xTildePreProj_plain]; exact x₀.2)
    (eZeroChart.trans
      (bl4F1ZeroFiberEquiv (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1)).symm)
    (eInfChart.trans
      (bl4F1InfFiberEquiv (-inftyBranchPlus κ) (-inftyBranchMinus κ) 0 (-1)).symm)

/-- Stratum `ℬ_∞⁰ ⊆ π⁻¹(∞)` inside `CompactModuliSpace κ`. -/
def stratumBInf0 (κ : SpectralData) : Set (CompactModuliSpace κ) :=
  {x | compactThreefoldProj (xTildeProj x.1) ∈ mtBInf0}

theorem stratumBInf0_def (κ : SpectralData) :
    stratumBInf0 κ = {x | compactThreefoldProj (xTildeProj x.1) ∈ mtBInf0} := by rfl

/-- Stratum `ℬ_∞^∞ ⊆ π⁻¹(∞)` inside `CompactModuliSpace κ`. -/
def stratumBInfInf (κ : SpectralData) : Set (CompactModuliSpace κ) :=
  {x | compactThreefoldProj (xTildeProj x.1) ∈ mtBInfInf}

theorem stratumBInfInf_def (κ : SpectralData) :
    stratumBInfInf κ = {x | compactThreefoldProj (xTildeProj x.1) ∈ mtBInfInf} := by rfl

/-- Stratum `ℱ_∞⁺ ⊆ π⁻¹(∞)` inside `CompactModuliSpace κ`. -/
def stratumFInfPlus (κ : SpectralData) : Set (CompactModuliSpace κ) := {x | x.1 ∈ excFInfPlusX κ}

theorem stratumFInfPlus_def (κ : SpectralData) :
    stratumFInfPlus κ = {x | x.1 ∈ excFInfPlusX κ} := by rfl

/-- Stratum `ℱ_∞⁻ ⊆ π⁻¹(∞)` inside `CompactModuliSpace κ`. -/
def stratumFInfMinus (κ : SpectralData) : Set (CompactModuliSpace κ) := {x | x.1 ∈ excFInfMinusX κ}

theorem stratumFInfMinus_def (κ : SpectralData) :
    stratumFInfMinus κ = {x | x.1 ∈ excFInfMinusX κ} := by rfl

/-- **Special fiber over `t = ∞` (`Theorem 4.25 (iii)`):**
`π⁻¹(∞) = ℬ_∞⁰ ∪ ℬ_∞^∞ ∪ ℱ_∞⁺ ∪ ℱ_∞⁻`. -/
theorem fiberInfty_eq_union (κ : SpectralData) :
    (moduliFibration (κ := κ)) ⁻¹' {p1Inf} =
      stratumBInf0 κ ∪ stratumBInfInf κ ∪ stratumFInfPlus κ ∪ stratumFInfMinus κ := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
    moduliFibration_def, xTildeFibration_def, stratumBInf0_def, stratumBInfInf_def,
    stratumFInfPlus_def, stratumFInfMinus_def]
  constructor
  · intro ht
    set y := compactThreefoldProj (xTildeProj x.1)
    by_cases hq0 : y.q = p1Zero
    · left; left; left; exact ⟨ht, hq0⟩
    · by_cases hqi : y.q = p1Inf
      · left; left; right; exact ⟨ht, hqi⟩
      · have hyAI : y ∈ mtAInf := by
          obtain ⟨ht1, ht0⟩ := bsP1Inf_rep ht
          have hq1 : y.q.rep 1 ≠ 0 := fun h ↦ hqi (bsEq_p1Inf h)
          have hq0' : y.q.rep 0 ≠ 0 := fun h ↦ hq0 (bsEq_p1Zero h)
          have hh1 := bsM_h1_rep y; rw [ht1, zero_mul, zero_mul] at hh1
          have hh2 := bsM_h2_rep y; rw [ht1, zero_mul, zero_mul] at hh2
          exact ⟨ht, bsEq_p1Inf ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1)),
            bsEq_p1Inf ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0'))⟩
        have hnot := x.2
        simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or] at hnot
        rcases aInf_chart_of_mem hyAI with ⟨a, ha, hay⟩
        have haAI : a.y ∈ mtAInf := hay ▸ hyAI
        have hnotAInf : ¬ ((a.z ≠ p1Zero ∧ a.z ≠ p1OfComplex (-1)) ∨
            (a.z = p1Zero ∧ a.e1Plus = p1Zero) ∨
            (a.z = p1OfComplex (-1) ∧ a.e1Minus = p1Zero)) :=
          fun hc ↦ hnot.2 ⟨a, ha, haAI, hc⟩
        push Not at hnotAInf
        by_cases hz0 : a.z = p1Zero
        · left; right; exact ⟨a, ha, haAI, hz0⟩
        · right; exact ⟨a, ha, haAI, hnotAInf.1 hz0⟩
  · rintro (((h | h) | ⟨a, ha, haAI, _⟩) | ⟨a, ha, haAI, _⟩) <;>
      first | exact h.1 | (rw [ha, xTildeProj_mk, xTildePreProj_aInf,
        compactThreefoldProj_mk]; exact haAI.1)

private theorem ainf_notMem_divisor {κ : SpectralData} (a : XTildeChartAInf)
    (hy : a.y ∈ mtAInf) (hz : a.z = p1Zero ∨ a.z = p1OfComplex (-1))
    (hplus : a.z = p1Zero → a.e1Plus ≠ p1Zero)
    (hminus : a.z = p1OfComplex (-1) → a.e1Minus ≠ p1Zero) :
    Quotient.mk (xTildeSetoid κ) (.aInf a) ∉ okamotoThreefoldDivisorSet κ := by
  have hnot_eq : ∀ s : XTildePre κ,
      Quotient.mk (xTildeSetoid κ) (.aInf a) = Quotient.mk (xTildeSetoid κ) s → s = .aInf a :=
    fun s heq ↦ by
      rcases Quotient.exact heq with rfl | ⟨_, hnot⟩ | hg
      · rfl
      · rw [xTildePreProj_aInf, compactThreefoldProj_mk] at hnot; exact absurd (Or.inr hy) hnot
      · cases hg
  have hzinf : a.z ≠ p1Inf := hz.elim (fun h ↦ h ▸ p1Zero_ne_p1Inf)
    (fun h ↦ h ▸ p1OfComplex_ne_inf (-1))
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  refine ⟨⟨⟨⟨⟨⟨notMem_strictWX_of_chart .c1 a.hy hzinf
    (by rw [xTildeProj_mk, xTildePreProj_aInf]), ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals first
    | (rintro ⟨b, hb, _, hc⟩; have hbeq := xTilde_aInf_unique hy hb; subst hbeq
       exact hc.elim (fun h ↦ hz.elim h.1 h.2)
         (fun h ↦ h.elim (fun hp ↦ hplus hp.1 hp.2) (fun hm ↦ hminus hm.1 hm.2)))
    | (rintro (⟨b, hb, _⟩ | ⟨b, hb, _⟩) <;> cases hnot_eq _ hb)
    | (rintro ⟨b, hb, _⟩; cases hnot_eq _ hb)

private theorem ainf_witness_helper {κ : SpectralData} {S : Set BlowupMTilde}
    (y : S) (hyAI : y.1 ∈ mtAInf) (hplus : Bool) :
    ∃ x : CompactModuliSpace κ, compactThreefoldProj (xTildeProj x.1) ∈ S ∧
      (if hplus then x.1 ∈ excFInfPlusX κ else x.1 ∈ excFInfMinusX κ) := by
  have hy1 := mtAInf_subset_extChartOpen_c1 hyAI; have hv1 := (bsP1Inf_rep hyAI.2.2).1
  have hm1_ne0 : p1OfComplex (-1) ≠ p1Zero := fun h ↦ by
    have := p1OfComplex_injective (h.trans p1OfComplex_zero.symm); norm_num at this
  cases hplus
  · have hz0' : (p1OfComplex (-1)).rep 0 + (p1OfComplex (-1)).rep 1 = 0 := by
      rw [(bsP1OfComplex_rep (p := p1OfComplex (-1)) rfl).2]; ring
    let a : XTildeChartAInf := ⟨y.1, hy1, Or.inr hyAI, p1OfComplex (-1),
      p1Zero, p1One, by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, hz0']⟩
    exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.aInf a), ainf_notMem_divisor a hyAI (Or.inr rfl)
        (fun h ↦ absurd h hm1_ne0) (fun _ ↦ p1Zero_ne_p1One.symm)⟩,
      by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]; exact y.2,
      ⟨a, rfl, hyAI, rfl⟩⟩
  · let a : XTildeChartAInf := ⟨y.1, hy1, Or.inr hyAI, p1Zero,
      p1One, p1Zero, by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, (bsP1Zero_rep rfl).1]⟩
    exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.aInf a), ainf_notMem_divisor a hyAI (Or.inl rfl)
        (fun _ ↦ p1Zero_ne_p1One.symm) (fun h ↦ absurd h.symm hm1_ne0)⟩,
      by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk]; exact y.2,
      ⟨a, rfl, hyAI, rfl⟩⟩

/-- Nonempty intersection `ℬ_∞⁰ ∩ ℱ_∞⁺ ≠ ∅` in `CompactModuliSpace κ`. -/
theorem stratumBInf0_inter_stratumFInfPlus_nonempty (κ : SpectralData) :
    (stratumBInf0 κ ∩ stratumFInfPlus κ).Nonempty :=
  let y := mtBInf0EquivP1.symm p1Inf
  ainf_witness_helper y
    ((mtBInf0_mem_AInf_iff y.2).mpr (mtBInf0EquivP1.apply_symm_apply p1Inf)) true

/-- Nonempty intersection `ℬ_∞⁰ ∩ ℱ_∞⁻ ≠ ∅` in `CompactModuliSpace κ`. -/
theorem stratumBInf0_inter_stratumFInfMinus_nonempty (κ : SpectralData) :
    (stratumBInf0 κ ∩ stratumFInfMinus κ).Nonempty :=
  let y := mtBInf0EquivP1.symm p1Inf
  ainf_witness_helper y
    ((mtBInf0_mem_AInf_iff y.2).mpr (mtBInf0EquivP1.apply_symm_apply p1Inf)) false

/-- Nonempty intersection `ℬ_∞^∞ ∩ ℱ_∞⁺ ≠ ∅` in `CompactModuliSpace κ`. -/
theorem stratumBInfInf_inter_stratumFInfPlus_nonempty (κ : SpectralData) :
    (stratumBInfInf κ ∩ stratumFInfPlus κ).Nonempty :=
  let y := mtBInfInfEquivP1.symm p1Inf
  ainf_witness_helper y
    ((mtBInfInf_mem_AInf_iff y.2).mpr (mtBInfInfEquivP1.apply_symm_apply p1Inf)) true

/-- Nonempty intersection `ℬ_∞^∞ ∩ ℱ_∞⁻ ≠ ∅` in `CompactModuliSpace κ`. -/
theorem stratumBInfInf_inter_stratumFInfMinus_nonempty (κ : SpectralData) :
    (stratumBInfInf κ ∩ stratumFInfMinus κ).Nonempty :=
  let y := mtBInfInfEquivP1.symm p1Inf
  ainf_witness_helper y
    ((mtBInfInf_mem_AInf_iff y.2).mpr (mtBInfInfEquivP1.apply_symm_apply p1Inf)) false

/-! ### 2. Surviving Exceptional-Line Witnesses in `CompactModuliSpace κ` -/

private theorem inftyBranchPlus_sub_minus_tf (κ : SpectralData) :
    inftyBranchPlus κ - inftyBranchMinus κ = κ.κInf := by
  have hadd : inftyBranchPlus κ + inftyBranchMinus κ = -(κ.κ₀ + κ.κ₁ - 1) := by
    linear_combination (pvOmegaZero_res_infty_eigen κ 1).1 - (pvOmegaZero_res_infty_eigen κ 0).1
  obtain ⟨g, hg, hev⟩ := pvOmegaZeroFun_one_zero_asymp_infty κ 1 1 (inftyBranchPlus κ) 0 0
  have hc₁ : inftyBranchPlus κ ^ 2 + (κ.κ₀ + κ.κ₁ - 1) * inftyBranchPlus κ + κ.rhoV = 0 :=
    (pvOmegaZero_res_infty_eigen κ (inftyBranchPlus κ)).2.mpr (Or.inl rfl)
  have hL := tendsto_nhds_unique hg ((confl_infty_tendsto_plus κ 1 1 0 0).congr'
    (by filter_upwards [hev] with q hq; rw [hq, hc₁, zero_mul, zero_add]))
  linear_combination hL - 2 * hc₁ - hadd

private theorem notMem_div_of_parts {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hW : x ∉ strictWX κ) (hQ0 : x ∉ strictQ0X κ) (hQI : x ∉ strictQInfX κ)
    (hQ1 : compactThreefoldProj (xTildeProj x) ∉ mtQ1)
    (hAI : compactThreefoldProj (xTildeProj x) ∉ mtAInf) :
    x ∉ okamotoThreefoldDivisorSet κ := by
  simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨⟨⟨hW, hQ0⟩, hQI⟩, notMem_strictQ1X_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1PlusX_of_notMem_mtQ1 hQ1⟩,
    notMem_strictExcQ1MinusX_of_notMem_mtQ1 hQ1⟩, notMem_strictAInfX_of_notMem_mtAInf hAI⟩

private theorem notMem_div_of_mtQ0 {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hW : x ∉ strictWX κ) (hQ0 : x ∉ strictQ0X κ)
    (hyQ0 : compactThreefoldProj (xTildeProj x) ∈ mtQ0)
    (hAI : compactThreefoldProj (xTildeProj x) ∉ mtAInf) :
    x ∉ okamotoThreefoldDivisorSet κ :=
  notMem_div_of_parts hW hQ0
    (notMem_strictQInfX_of_notMem_mtQInf fun h ↦ p1Zero_ne_p1Inf (hyQ0.1.symm.trans h.1))
    (fun h ↦ p1Zero_ne_p1One (hyQ0.1.symm.trans h.1)) hAI

private theorem notMem_div_of_mtQInf {κ : SpectralData} {x : BlowupThreefoldXTilde κ}
    (hW : x ∉ strictWX κ) (hQI : x ∉ strictQInfX κ)
    (hyQI : compactThreefoldProj (xTildeProj x) ∈ mtQInf)
    (hAI : compactThreefoldProj (xTildeProj x) ∉ mtAInf) :
    x ∉ okamotoThreefoldDivisorSet κ :=
  notMem_div_of_parts hW
    (notMem_strictQ0X_of_notMem_mtQ0 fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hyQI.1))
    hQI (fun h ↦ p1One_ne_p1Inf (h.1.symm.trans hyQI.1)) hAI

/-- Surviving exceptional point in `stratumA0 κ` over `mtA0 ∩ mtQ0` (`eQ0Plus = p1One`). -/
theorem stratumA0_q0_exceptional_witness {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumA0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ0 ∧
      ∃ a : XTildeChartQ0Fin κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∧
        a.z = p1Zero ∧ a.eQ0Plus = p1One := by
  let y := mtA0EquivP1.symm (mkP1 ![-1, 1] (mkP1_z_one_ne_zero (-1)))
  have hyq : y.1.q = p1Zero := a0_zero_pt_eq
  have hyQ0 : y.1 ∈ mtQ0 := ⟨hyq, y.2.2.2⟩
  have hnot : y.1 ∉ mtQInf ∪ mtBInf0 ∪ mtBInfInf := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (hyq.symm.trans h.1),
        fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩
  let a : XTildeChartQ0Fin κ := ⟨y.1, ⟨mtQ0_subset_extChartOpen_c0 hyQ0, hnot⟩,
    p1Zero, p1One, p1Zero,
    by simp [(bsP1Zero_rep hyq).1, (bsP1Zero_rep rfl).1],
    by simp [(bsP1Zero_rep hyq).1, (bsP1Zero_rep rfl).1]⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q0Fin a))) = y.1 :=
    by rw [xTildeProj_mk, xTildePreProj_q0Fin, compactThreefoldProj_mk]
  have hnotDiv : Quotient.mk (xTildeSetoid κ) (.q0Fin a) ∉ okamotoThreefoldDivisorSet κ := by
    refine notMem_div_of_mtQ0 (notMem_strictWX_of_chart .c0 a.hy.1 p1Zero_ne_p1Inf
        (by rw [xTildeProj_mk, xTildePreProj_q0Fin])) (fun hQ0 ↦ ?_)
      (by rw [hproj]; exact hyQ0)
      (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1))
    rcases (mem_strictQ0X_q0Fin_iff a hyQ0).mp hQ0 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact h1 rfl
    · exact p1Zero_ne_p1One h2.symm
    · exact hκ₀ (p1OfComplex_injective (p1OfComplex_zero.trans h3)).symm
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Fin a), hnotDiv⟩,
    by rw [stratumA0_def, Set.mem_ofPred_eq, hproj]; exact y.2,
    by rw [hproj]; exact hyQ0, a, rfl, rfl, rfl⟩

/-- Surviving exceptional point in `stratumA0 κ` over `mtA0 ∩ mtQInf` (`eQInfPlus = p1One`). -/
theorem stratumA0_qInf_exceptional_witness {κ : SpectralData} (hκInf : κ.κInf ≠ 0) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumA0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQInf ∧
      ∃ a : XTildeChartQInfFin κ, x.1 = Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∧
        a.z = p1OfComplex (-inftyBranchPlus κ) ∧ a.eQInfPlus = p1One := by
  let y := mtA0EquivP1.symm p1Inf
  have hyq : y.1.q = p1Inf := a0_inf_pt_eq
  have hyQI : y.1 ∈ mtQInf := ⟨hyq, y.2.2.1⟩
  have hnot : y.1 ∉ mtQ0 ∪ mtBInf0 ∪ mtBInfInf := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans hyq),
        fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩
  have hz0 : (p1OfComplex (-inftyBranchPlus κ)).rep 0 +
      inftyBranchPlus κ * (p1OfComplex (-inftyBranchPlus κ)).rep 1 = 0 := by
    rw [(bsP1OfComplex_rep (p := p1OfComplex (-inftyBranchPlus κ)) rfl).2]; ring
  let a : XTildeChartQInfFin κ := ⟨y.1, ⟨mtQInf_subset_extChartOpen_c0 hyQI, hnot⟩,
    p1OfComplex (-inftyBranchPlus κ), p1One, p1Zero,
    by simp [(bsP1Inf_rep hyq).1, hz0], by simp [(bsP1Inf_rep hyq).1, (bsP1Zero_rep rfl).1]⟩
  have hproj :
      compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.qInfFin a))) = y.1 := by
    rw [xTildeProj_mk, xTildePreProj_qInfFin, compactThreefoldProj_mk]
  have hnotDiv : Quotient.mk (xTildeSetoid κ) (.qInfFin a) ∉ okamotoThreefoldDivisorSet κ := by
    refine notMem_div_of_mtQInf (notMem_strictWX_of_chart .c0 a.hy.1 (p1OfComplex_ne_inf _)
        (by rw [xTildeProj_mk, xTildePreProj_qInfFin])) (fun hQI ↦ ?_)
      (by rw [hproj]; exact hyQI)
      (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1))
    rcases (mem_strictQInfX_qInfFin_iff a hyQI).mp hQI with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact h1 rfl
    · exact p1Zero_ne_p1One h2.symm
    · exact hκInf (by
        rw [← inftyBranchPlus_sub_minus_tf κ]; linear_combination -p1OfComplex_injective h3)
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfFin a), hnotDiv⟩,
    by rw [stratumA0_def, Set.mem_ofPred_eq, hproj]; exact y.2,
    by rw [hproj]; exact hyQI, a, rfl, rfl, rfl⟩

private theorem ainf_p1One_witness (κ : SpectralData) {y : BlowupMTilde} (hyAI : y ∈ mtAInf) :
    ∃ x : CompactModuliSpace κ, compactThreefoldProj (xTildeProj x.1) = y ∧
      ∃ a : XTildeChartAInf, x.1 = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
        a.z = p1Zero ∧ a.e1Plus = p1One := by
  have hv1 := (bsP1Inf_rep hyAI.2.2).1
  have hm1_ne0 : p1OfComplex (-1) ≠ p1Zero := fun h ↦ by
    have := p1OfComplex_injective (h.trans p1OfComplex_zero.symm); norm_num at this
  let a : XTildeChartAInf := ⟨y, mtAInf_subset_extChartOpen_c1 hyAI, Or.inr hyAI, p1Zero,
    p1One, p1Zero, by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, (bsP1Zero_rep rfl).1]⟩
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.aInf a), ainf_notMem_divisor a hyAI (Or.inl rfl)
      (fun _ ↦ p1Zero_ne_p1One.symm) (fun h ↦ absurd h.symm hm1_ne0)⟩,
    by rw [xTildeProj_mk, xTildePreProj_aInf, compactThreefoldProj_mk], a, rfl, rfl, rfl⟩

/-- Surviving 2nd-stage exceptional point in `stratumB01 κ` over `mtB01 ∩ mtQ1`
(`e10Plus = p1Inf`, `e11Plus = p1One`). -/
theorem stratumB01_q1_secondStage_exceptional_witness (κ : SpectralData) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumB01 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ1 ∧
      ∃ a : XTildeChartQ1 κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q1 a) ∧
        a.z = p1Zero ∧ a.e10Plus = p1Inf ∧ a.e11Plus = p1One := by
  let y := mtB01EquivP1.symm p1Inf
  have hyv : y.1.v = p1Inf := mtB01EquivP1.apply_symm_apply p1Inf
  have hyQ1 : y.1 ∈ mtQ1 := (mtB01_mem_Q1_iff_v_eq_p1Inf y.2).mpr hyv
  have hnot : y.1 ∉ mtAInf ∪ mtBInfInf := fun h ↦
    p1Zero_ne_p1Inf (y.2.1.symm.trans (h.elim (fun hA ↦ hA.1) (fun hB ↦ hB.1)))
  have hv1 := (bsP1Inf_rep hyv).1
  let a : XTildeChartQ1 κ := ⟨y.1, ⟨mtQ1_subset_extChartOpen_c1 hyQ1, hnot⟩,
    p1Zero, p1Inf, p1One, p1Zero, p1Zero,
    by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, (bsP1Inf_rep rfl).1],
    by simp [hv1, (bsP1Zero_rep rfl).1], by simp [hv1, (bsP1Zero_rep rfl).1]⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q1 a))) = y.1 :=
    by rw [xTildeProj_mk, xTildePreProj_q1, compactThreefoldProj_mk]
  have hm1_ne0 : p1OfComplex (-1) ≠ p1Zero := fun h ↦ by
    have := p1OfComplex_injective (h.trans p1OfComplex_zero.symm); norm_num at this
  have hnotDiv : Quotient.mk (xTildeSetoid κ) (.q1 a) ∉ okamotoThreefoldDivisorSet κ := by
    simp only [okamotoThreefoldDivisorSet_def, Set.mem_union, not_or]
    refine ⟨⟨⟨⟨⟨⟨notMem_strictWX_of_chart .c1 a.hy.1 p1Zero_ne_p1Inf
          (by rw [xTildeProj_mk, xTildePreProj_q1]),
        notMem_strictQ0X_of_notMem_mtQ0 (by
          rw [hproj]; exact fun h ↦ p1Zero_ne_p1One (h.1.symm.trans y.2.2))⟩,
        notMem_strictQInfX_of_notMem_mtQInf (by
          rw [hproj]; exact fun h ↦ p1One_ne_p1Inf (y.2.2.symm.trans h.1))⟩,
        ?_⟩, ?_⟩, ?_⟩,
      notMem_strictAInfX_of_notMem_mtAInf (by
        rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1))⟩
    · rintro ⟨b, hb, _, hc⟩
      have hbeq := xTilde_q1_unique hyQ1 hb; subst hbeq
      rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
      · exact h1 rfl
      · exact p1Zero_ne_p1Inf h2.symm
      · exact hm1_ne0 h3.symm
    · rintro ⟨b, hb, _, _, hc⟩
      have hbeq := xTilde_q1_unique hyQ1 hb; subst hbeq
      exact hc.elim (fun h ↦ h rfl) (fun h ↦ p1Zero_ne_p1One h.symm)
    · rintro ⟨b, hb, _, h3, _⟩
      have hbeq := xTilde_q1_unique hyQ1 hb; subst hbeq; exact hm1_ne0 h3.symm
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.q1 a), hnotDiv⟩,
    by rw [stratumB01_def, Set.mem_ofPred_eq, hproj]; exact y.2,
    by rw [hproj]; exact hyQ1, a, rfl, rfl, rfl, rfl⟩

/-- Surviving exceptional point in `stratumBInf0 κ` over `mtBInf0 ∩ mtQ0` (`eQ0Plus = p1One`). -/
theorem stratumBInf0_q0_exceptional_witness {κ : SpectralData} (hκ₀ : κ.κ₀ ≠ 0) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumBInf0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQ0 ∧
      ∃ b : XTildeChartQ0Inf κ, x.1 = Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∧
        b.z = p1Zero ∧ b.eQ0Plus = p1One := by
  let y := mtBInf0EquivP1.symm p1Zero
  have hyv : y.1.v = p1Zero := mtBInf0EquivP1.apply_symm_apply p1Zero
  have hyQ0 : y.1 ∈ mtQ0 := ⟨y.2.2, hyv⟩
  have hnot : y.1 ∉ mtA0 ∪ mtQInf ∪ mtBInfInf := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
        fun h ↦ p1Zero_ne_p1Inf (y.2.2.symm.trans h.1)⟩,
      fun h ↦ p1Zero_ne_p1Inf (y.2.2.symm.trans h.2)⟩
  let b : XTildeChartQ0Inf κ := ⟨y.1, ⟨mtBInf0_chart_F y (bsP1Zero_rep hyv).2, hnot⟩,
    p1Zero, p1One, p1Zero,
    by simp [(bsP1Zero_rep hyv).1, (bsP1Zero_rep rfl).1],
    by simp [(bsP1Zero_rep hyv).1, (bsP1Zero_rep rfl).1]⟩
  have hproj : compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.q0Inf b))) = y.1 :=
    by rw [xTildeProj_mk, xTildePreProj_q0Inf, compactThreefoldProj_mk]
  have hnotDiv : Quotient.mk (xTildeSetoid κ) (.q0Inf b) ∉ okamotoThreefoldDivisorSet κ := by
    refine notMem_div_of_mtQ0 (notMem_strictWX_of_chart .c0 b.hy.1 p1Zero_ne_p1Inf
        (by rw [xTildeProj_mk, xTildePreProj_q0Inf])) (fun hQ0 ↦ ?_)
      (by rw [hproj]; exact hyQ0)
      (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf (hyv.symm.trans h.2.2))
    rcases (mem_strictQ0X_q0Inf_iff b hyQ0).mp hQ0 with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact h1 rfl
    · exact p1Zero_ne_p1One h2.symm
    · exact hκ₀ (p1OfComplex_injective (p1OfComplex_zero.trans h3)).symm
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.q0Inf b), hnotDiv⟩,
    by rw [stratumBInf0_def, Set.mem_ofPred_eq, hproj]; exact y.2,
    by rw [hproj]; exact hyQ0, b, rfl, rfl, rfl⟩

/-- Surviving exceptional point in `stratumBInf0 κ` over `mtBInf0 ∩ mtAInf` (`e1Plus = p1One`). -/
theorem stratumBInf0_aInf_exceptional_witness (κ : SpectralData) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumBInf0 κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtAInf ∧
      ∃ a : XTildeChartAInf, x.1 = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
        a.z = p1Zero ∧ a.e1Plus = p1One := by
  let y := mtBInf0EquivP1.symm p1Inf
  have hyAI : y.1 ∈ mtAInf := (mtBInf0_mem_AInf_iff y.2).mpr (mtBInf0EquivP1.apply_symm_apply p1Inf)
  obtain ⟨x, hproj, hx⟩ := ainf_p1One_witness κ hyAI
  exact ⟨x, by rw [stratumBInf0_def, Set.mem_ofPred_eq, hproj]; exact y.2, hproj ▸ hyAI, hx⟩

/-- Surviving exceptional point in `stratumBInfInf κ` over `mtBInfInf ∩ mtQInf`
(`eQInfPlus = p1One`). -/
theorem stratumBInfInf_qInf_exceptional_witness {κ : SpectralData} (hκInf : κ.κInf ≠ 0) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumBInfInf κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtQInf ∧
      ∃ b : XTildeChartQInfInf κ, x.1 = Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∧
        b.z = p1OfComplex (-inftyBranchPlus κ) ∧ b.eQInfPlus = p1One := by
  let y := mtBInfInfEquivP1.symm p1Zero
  have hyu : y.1.u = p1Zero := mtBInfInfEquivP1.apply_symm_apply p1Zero
  have hyQI : y.1 ∈ mtQInf := ⟨y.2.2, hyu⟩
  have hnot : y.1 ∉ mtA0 ∪ mtQ0 ∪ mtBInf0 := by
    simp only [Set.mem_union, not_or]
    exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
        fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.2)⟩,
      fun h ↦ p1Zero_ne_p1Inf (h.2.symm.trans y.2.2)⟩
  have hz0 : (p1OfComplex (-inftyBranchPlus κ)).rep 0 +
      inftyBranchPlus κ * (p1OfComplex (-inftyBranchPlus κ)).rep 1 = 0 := by
    rw [(bsP1OfComplex_rep (p := p1OfComplex (-inftyBranchPlus κ)) rfl).2]; ring
  let b : XTildeChartQInfInf κ := ⟨y.1, ⟨mtBInfInf_chart_F y (bsP1Zero_rep hyu).2, hnot⟩,
    p1OfComplex (-inftyBranchPlus κ), p1One, p1Zero,
    by simp [(bsP1Zero_rep hyu).1, hz0], by simp [(bsP1Zero_rep hyu).1, (bsP1Zero_rep rfl).1]⟩
  have hproj :
      compactThreefoldProj (xTildeProj (Quotient.mk (xTildeSetoid κ) (.qInfInf b))) = y.1 := by
    rw [xTildeProj_mk, xTildePreProj_qInfInf, compactThreefoldProj_mk]
  have hnotDiv : Quotient.mk (xTildeSetoid κ) (.qInfInf b) ∉ okamotoThreefoldDivisorSet κ := by
    refine notMem_div_of_mtQInf (notMem_strictWX_of_chart .c0 b.hy.1 (p1OfComplex_ne_inf _)
        (by rw [xTildeProj_mk, xTildePreProj_qInfInf])) (fun hQI ↦ ?_)
      (by rw [hproj]; exact hyQI)
      (by rw [hproj]; exact fun h ↦ p1Zero_ne_p1Inf (hyu.symm.trans h.2.1))
    rcases (mem_strictQInfX_qInfInf_iff b hyQI).mp hQI with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
    · exact h1 rfl
    · exact p1Zero_ne_p1One h2.symm
    · exact hκInf (by
        rw [← inftyBranchPlus_sub_minus_tf κ]; linear_combination -p1OfComplex_injective h3)
  exact ⟨⟨Quotient.mk (xTildeSetoid κ) (.qInfInf b), hnotDiv⟩,
    by rw [stratumBInfInf_def, Set.mem_ofPred_eq, hproj]; exact y.2,
    by rw [hproj]; exact hyQI, b, rfl, rfl, rfl⟩

/-- Surviving exceptional point in `stratumBInfInf κ` over `mtBInfInf ∩ mtAInf` (`e1Plus = p1One`).
-/
theorem stratumBInfInf_aInf_exceptional_witness (κ : SpectralData) :
    ∃ x : CompactModuliSpace κ, x ∈ stratumBInfInf κ ∧
      compactThreefoldProj (xTildeProj x.1) ∈ mtAInf ∧
      ∃ a : XTildeChartAInf, x.1 = Quotient.mk (xTildeSetoid κ) (.aInf a) ∧
        a.z = p1Zero ∧ a.e1Plus = p1One := by
  let y := mtBInfInfEquivP1.symm p1Inf
  have hyAI : y.1 ∈ mtAInf :=
    (mtBInfInf_mem_AInf_iff y.2).mpr (mtBInfInfEquivP1.apply_symm_apply p1Inf)
  obtain ⟨x, hproj, hx⟩ := ainf_p1One_witness κ hyAI
  exact ⟨x, by rw [stratumBInfInf_def, Set.mem_ofPred_eq, hproj]; exact y.2, hproj ▸ hyAI, hx⟩

end

end Papers.arxiv_2511_04561
