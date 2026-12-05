module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2507_03426.ConvexAnalysis
public import Papers.arxiv_2507_03426.Defs
public import Papers.arxiv_2507_03426.FiniteApproximation
public import Papers.arxiv_2507_03426.ResistanceDefs

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The $t$-Resistance and Resistance Pseudometrics

Formalization of Section 4.1 (`\label{subsection:resistance}`, lines 1433--1616) and the
pseudometric and shift-invariance results of Section 4.3 (lines 1775--1918) of *Nonlinear
resistance forms* by Simon Puchert and Marcel Schmidt (`arXiv:2507.03426v1`), proved under
standard Lean axioms: $\mathcal{R}_{t,\infty}$ boundary extension, convexity/LSC/symmetry/Fenchel
identities for $\mathcal{R}_t$, finiteness equivalences, $p$-homogeneous formulas, shifted-modulus
triangle inequality, $\nabla_2$ and $R^q$ pseudometrics, and constant-shift invariance.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Local Dual-Orlicz, Weak-Pairing, and Boundary-Extension Helpers -/

private lemma holderConj_gt_one {p q : ℝ} (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) : 1 < q :=
  (Real.holderConjugate_iff.mpr ⟨hp, by linarith⟩).symm.lt

private lemma elementaryResistance_eq_orliczFunctional {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    elementaryResistance ℰ x y = Convex.orliczFunctional (finsuppPairing X).flip
      (Convex.convexConjugate (finsuppPairing X) ℰ) (diracFinsupp x - diracFinsupp y) := by
  rw [orliczFunctional_convexConjugate_apply (finsuppPairing_surjective X) hℰ hlsc,
    elementaryResistance_apply]; simp_rw [finsuppPairing_sub_diracFinsupp]; rfl

private lemma elementaryResistanceInfty_eq_orliczFunctional {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x : X) :
    elementaryResistanceInfty ℰ x = Convex.orliczFunctional (finsuppPairing X).flip
      (Convex.convexConjugate (finsuppPairing X) ℰ) (diracFinsupp x) := by
  rw [orliczFunctional_convexConjugate_apply (finsuppPairing_surjective X) hℰ hlsc,
    elementaryResistanceInfty_apply]; simp_rw [finsuppPairing_diracFinsupp]; rfl

private def toWeakFinsupp {X : Type*} (g : X →₀ ℝ) : WeakBilin (finsuppPairing X) := g
private def ofWeakFinsupp {X : Type*} (g : WeakBilin (finsuppPairing X)) : X →₀ ℝ := g
private def weakFinsuppPairing (X : Type*) :
    (X → ℝ) →ₗ[ℝ] WeakBilin (finsuppPairing X) →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp (WeakBilin.eval (finsuppPairing X))
private lemma weakFinsuppPairing_surjective (X : Type*) :
    ∀ ℓ : WeakBilin (finsuppPairing X) →L[ℝ] ℝ, ∃ f : X → ℝ,
      ∀ g : WeakBilin (finsuppPairing X), weakFinsuppPairing X f g = ℓ g := fun ℓ ↦
  let ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (finsuppPairing X) ℓ
  ⟨f, fun g ↦ by rw [← hf]; rfl⟩
private def weakConj {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞)
    (g : WeakBilin (finsuppPairing X)) : ℝ≥0∞ :=
  Convex.convexConjugate (finsuppPairing X) ℰ (ofWeakFinsupp g)
private lemma weakConj_isGroundedConvex {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) : Convex.IsGroundedConvex (weakConj ℰ) :=
  (Convex.isGroundedConvex_iff _).mpr ((Convex.isGroundedConvex_iff _).mp
    (hℰ.convexConjugate_isGroundedConvex (finsuppPairing X)))

private lemma orliczFunctional_weakFinsuppPairing_eq {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞)
    (g : X →₀ ℝ) :
    Convex.orliczFunctional (weakFinsuppPairing X) (weakConj ℰ) (toWeakFinsupp g) =
      Convex.orliczFunctional (finsuppPairing X).flip
        (Convex.convexConjugate (finsuppPairing X) ℰ) g := by
  have hconj (f : X → ℝ) : Convex.convexConjugate (weakFinsuppPairing X) (weakConj ℰ) f =
      Convex.convexConjugate (finsuppPairing X).flip
        (Convex.convexConjugate (finsuppPairing X) ℰ) f := by
    rw [Convex.convexConjugate_apply, Convex.convexConjugate_apply]
    exact le_antisymm
      (iSup_le fun y ↦ le_iSup (fun z : X →₀ ℝ ↦ ENNReal.ofReal ((finsuppPairing X).flip f z) -
        Convex.convexConjugate (finsuppPairing X) ℰ z) (ofWeakFinsupp y))
      (iSup_le fun y ↦ le_iSup (fun z : WeakBilin (finsuppPairing X) ↦
        ENNReal.ofReal (weakFinsuppPairing X f z) - weakConj ℰ z) (toWeakFinsupp y))
  simp_rw [Convex.orliczFunctional_apply, hconj]; rfl

private lemma elementaryResistance_boundaryExtension_some_none {X : Type*}
    (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    elementaryResistance (boundaryExtension ℰ) (some x) none = elementaryResistanceInfty ℰ x := by
  rw [elementaryResistance_apply, elementaryResistanceInfty_apply]
  refine le_antisymm (iSup₂_le fun f hf ↦ le_iSup₂ (f := fun h (_ : ℰ h ≤ 1) ↦
    ENNReal.ofReal (h x)) _ (by rwa [boundaryExtension_apply] at hf)) (iSup₂_le fun g hg ↦ ?_)
  simpa using le_iSup₂ (f := fun f (_ : boundaryExtension ℰ f ≤ 1) ↦
    ENNReal.ofReal (f (some x) - f none)) (Option.elim' 0 g) (by simpa [boundaryExtension_apply])

private lemma boundaryExtension_isGroundedConvex {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) : Convex.IsGroundedConvex (boundaryExtension ℰ) :=
  (Convex.isGroundedConvex_iff _).mpr ⟨by rw [boundaryExtension_apply]; convert hℰ.map_zero; simp,
    fun f g a b ha hb hab ↦ by
      simp only [boundaryExtension_apply]
      convert hℰ.convex_combo ha hb hab using 2; ext x; simp; ring⟩

private lemma boundaryExtension_lowerSemicontinuous {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hlsc : LowerSemicontinuous ℰ) : LowerSemicontinuous (boundaryExtension ℰ) :=
  (funext (boundaryExtension_apply ℰ)).symm ▸ hlsc.comp (continuous_pi fun x ↦
    (continuous_apply (some x)).sub (continuous_apply none))

private lemma boundaryExtension_isPosHomogeneous {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous p ℰ) : Convex.IsPosHomogeneous p (boundaryExtension ℰ) :=
  (Convex.isPosHomogeneous_iff _ _).mpr fun f c hc ↦ by
    simp only [boundaryExtension_apply]
    convert hhom.smul (fun x ↦ f (some x) - f none) hc using 2; ext x; simp; ring

/-! ### 2. Boundary-Point Interpretation and Elementary Properties of $t$-Resistance -/

/-- The $t$-resistance between `some x` and `none` for `boundaryExtension ℰ` equals
`tResistanceInfty ℰ t x`. -/
theorem tResistance_boundaryExtension_some_none {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ)
    (x : X) : tResistance (boundaryExtension ℰ) t (some x) none = tResistanceInfty ℰ t x := by
  rw [tResistance_apply, tResistanceInfty_apply]
  refine le_antisymm (iSup_le fun f ↦ (boundaryExtension_apply ℰ f).symm ▸ le_iSup
    (fun h : X → ℝ ↦ ENNReal.ofReal (t * h x) - ℰ h) fun z ↦ f (some z) - f none)
    (iSup_le fun g ↦ ?_)
  simpa [boundaryExtension_apply] using le_iSup (fun f : Option X → ℝ ↦
    ENNReal.ofReal (t * (f (some x) - f none)) - boundaryExtension ℰ f) (Option.elim' 0 g)

/-- The $t$-resistance between `some x` and `some y` for `boundaryExtension ℰ` equals
`tResistance ℰ t x y`. -/
theorem tResistance_boundaryExtension_some_some {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ)
    (x y : X) : tResistance (boundaryExtension ℰ) t (some x) (some y) = tResistance ℰ t x y := by
  rw [tResistance_apply, tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ (boundaryExtension_apply ℰ f).symm ▸ le_trans
    (by ring_nf; rfl) (le_iSup (fun h : X → ℝ ↦ ENNReal.ofReal (t * (h x - h y)) - ℰ h)
      fun z ↦ f (some z) - f none)) (iSup_le fun g ↦ ?_)
  simpa [boundaryExtension_apply] using le_iSup (fun f : Option X → ℝ ↦
    ENNReal.ofReal (t * (f (some x) - f (some y))) - boundaryExtension ℰ f) (Option.elim' 0 g)

/-- The $0$-resistance vanishes identically. -/
@[simp] theorem tResistance_zero {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    tResistance ℰ 0 x y = 0 := by simp [tResistance_apply]

/-- The $0$-resistance to infinity vanishes identically. -/
@[simp] theorem tResistanceInfty_zero {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    tResistanceInfty ℰ 0 x = 0 := by simp [tResistanceInfty_apply]

/-- The function `t ↦ tResistance ℰ t x y` is grounded convex on `ℝ`. -/
theorem isGroundedConvex_tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    Convex.IsGroundedConvex (fun t : ℝ ↦ tResistance ℰ t x y) := by
  rw [Convex.isGroundedConvex_iff]; refine ⟨tResistance_zero ℰ x y, fun t₁ t₂ a b ha hb hab ↦ ?_⟩
  rw [tResistance_apply]; refine iSup_le fun f ↦ tsub_le_iff_right.mpr ?_
  have hsup (s : ℝ) : ENNReal.ofReal (s * (f x - f y)) ≤ tResistance ℰ s x y + ℰ f :=
    tsub_le_iff_right.mp (tResistance_apply ℰ s x y ▸ le_iSup
      (fun g : X → ℝ ↦ ENNReal.ofReal (s * (g x - g y)) - ℰ g) f)
  rw [show (a • t₁ + b • t₂) * (f x - f y) =
    a * (t₁ * (f x - f y)) + b * (t₂ * (f x - f y)) by simp only [smul_eq_mul]; ring]
  refine ENNReal.ofReal_add_le.trans ?_; rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  refine (add_le_add (mul_le_mul' le_rfl (hsup t₁)) (mul_le_mul' le_rfl (hsup t₂))).trans_eq ?_
  rw [mul_add, mul_add, add_add_add_comm, ← add_mul, ← ENNReal.ofReal_add ha hb, hab]; simp

/-- The function `t ↦ tResistanceInfty ℰ t x` is grounded convex on `ℝ`. -/
theorem isGroundedConvex_tResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    Convex.IsGroundedConvex (fun t : ℝ ↦ tResistanceInfty ℰ t x) := by
  simpa only [← tResistance_boundaryExtension_some_none] using
    isGroundedConvex_tResistance (boundaryExtension ℰ) (some x) none

/-- Segment convexity of `t ↦ tResistance ℰ t x y` on `ℝ`. -/
theorem convex_tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X)
    {t₁ t₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tResistance ℰ (a * t₁ + b * t₂) x y ≤
      ENNReal.ofReal a * tResistance ℰ t₁ x y + ENNReal.ofReal b * tResistance ℰ t₂ x y :=
  (isGroundedConvex_tResistance ℰ x y).convex_combo ha hb hab

/-- Segment convexity of `t ↦ tResistanceInfty ℰ t x` on `ℝ`. -/
theorem convex_tResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X)
    {t₁ t₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tResistanceInfty ℰ (a * t₁ + b * t₂) x ≤
      ENNReal.ofReal a * tResistanceInfty ℰ t₁ x + ENNReal.ofReal b * tResistanceInfty ℰ t₂ x :=
  (isGroundedConvex_tResistanceInfty ℰ x).convex_combo ha hb hab

private lemma convexOn_toReal_of_isGroundedConvex {φ : ℝ → ℝ≥0∞}
    (hφ : Convex.IsGroundedConvex φ) : ConvexOn ℝ {t : ℝ | φ t < ⊤} (fun t : ℝ ↦ (φ t).toReal) := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩ <;>
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ht₁ ht₂ ⊢
  · exact (hφ.convex_combo (x := t₁) (y := t₂) ha hb hab).trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht₁, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht₂⟩)
  · have hle := hφ.convex_combo (x := t₁) (y := t₂) ha hb hab
    rw [← ENNReal.ofReal_toReal ht₁.ne, ← ENNReal.ofReal_toReal ht₂.ne, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-- Convexity of `t ↦ (tResistance ℰ t x y).toReal` on its effective domain. -/
theorem convexOn_tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    ConvexOn ℝ {t : ℝ | tResistance ℰ t x y < ⊤} (fun t : ℝ ↦ (tResistance ℰ t x y).toReal) :=
  convexOn_toReal_of_isGroundedConvex (isGroundedConvex_tResistance ℰ x y)

/-- Convexity of `t ↦ (tResistance ℰ t x y).toReal` on `Ioi 0` within its effective domain. -/
theorem convexOn_tResistance_Ioi {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ∩ {t : ℝ | tResistance ℰ t x y < ⊤})
      (fun t : ℝ ↦ (tResistance ℰ t x y).toReal) :=
  (convexOn_tResistance ℰ x y).subset inter_subset_right
    ((convex_Ioi (0 : ℝ)).inter (convexOn_tResistance ℰ x y).1)

/-- Convexity of `t ↦ (tResistanceInfty ℰ t x).toReal` on its effective domain. -/
theorem convexOn_tResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    ConvexOn ℝ {t : ℝ | tResistanceInfty ℰ t x < ⊤} (fun t : ℝ ↦ (tResistanceInfty ℰ t x).toReal) :=
  convexOn_toReal_of_isGroundedConvex (isGroundedConvex_tResistanceInfty ℰ x)

/-- Convexity of `t ↦ (tResistanceInfty ℰ t x).toReal` on `Ioi 0` within its effective domain. -/
theorem convexOn_tResistanceInfty_Ioi {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ∩ {t : ℝ | tResistanceInfty ℰ t x < ⊤})
      (fun t : ℝ ↦ (tResistanceInfty ℰ t x).toReal) :=
  (convexOn_tResistanceInfty ℰ x).subset inter_subset_right
    ((convex_Ioi (0 : ℝ)).inter (convexOn_tResistanceInfty ℰ x).1)

private lemma lowerSemicontinuous_ofReal_mul_sub (c : ℝ) (E : ℝ≥0∞) :
    LowerSemicontinuous (fun t : ℝ ↦ ENNReal.ofReal (t * c) - E) := by
  rcases eq_or_ne E ⊤ with rfl | hE
  · simpa using (continuous_const (y := (0 : ℝ≥0∞))).lowerSemicontinuous
  · exact (show (fun t : ℝ ↦ ENNReal.ofReal (t * c) - E) =
        fun t : ℝ ↦ ENNReal.ofReal (t * c - E.toReal) from funext fun t ↦ by
      conv_lhs => rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]) ▸
      (ENNReal.continuous_ofReal.comp
        ((continuous_id.mul continuous_const).sub continuous_const)).lowerSemicontinuous

/-- Lower semicontinuity of `t ↦ tResistance ℰ t x y` on `ℝ`. -/
theorem lowerSemicontinuous_tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    LowerSemicontinuous (fun t : ℝ ↦ tResistance ℰ t x y) :=
  tResistance_def ℰ ▸ lowerSemicontinuous_iSup fun f ↦
    lowerSemicontinuous_ofReal_mul_sub (f x - f y) (ℰ f)

/-- Lower semicontinuity of `t ↦ tResistance ℰ t x y` on `Set.Ioi (0 : ℝ)`. -/
theorem lowerSemicontinuousOn_tResistance_Ioi {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x y : X) :
    LowerSemicontinuousOn (fun t : ℝ ↦ tResistance ℰ t x y) (Set.Ioi (0 : ℝ)) :=
  (lowerSemicontinuous_tResistance ℰ x y).lowerSemicontinuousOn (Set.Ioi (0 : ℝ))

/-- Lower semicontinuity of `t ↦ tResistanceInfty ℰ t x` on `ℝ`. -/
theorem lowerSemicontinuous_tResistanceInfty {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    LowerSemicontinuous (fun t : ℝ ↦ tResistanceInfty ℰ t x) := by
  simpa only [← tResistance_boundaryExtension_some_none] using
    lowerSemicontinuous_tResistance (boundaryExtension ℰ) (some x) none

/-- Lower semicontinuity of `t ↦ tResistanceInfty ℰ t x` on `Set.Ioi (0 : ℝ)`. -/
theorem lowerSemicontinuousOn_tResistanceInfty_Ioi {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (x : X) :
    LowerSemicontinuousOn (fun t : ℝ ↦ tResistanceInfty ℰ t x) (Set.Ioi (0 : ℝ)) :=
  (lowerSemicontinuous_tResistanceInfty ℰ x).lowerSemicontinuousOn (Set.Ioi (0 : ℝ))

private lemma iSup_ofReal_mul_abs_eq {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hsym : ∀ f, ℰ (-f) = ℰ f) (u : (X → ℝ) → ℝ) (hu : ∀ f, u (-f) = -u f)
    {t : ℝ} (ht : 0 ≤ t) :
    (⨆ f : X → ℝ, ENNReal.ofReal (t * u f) - ℰ f) =
      ⨆ f : X → ℝ, ENNReal.ofReal (t * |u f|) - ℰ f := by
  refine le_antisymm (iSup_le fun f ↦ (tsub_le_tsub_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_abs_self _) ht)) _).trans (le_iSup
      (fun g : X → ℝ ↦ ENNReal.ofReal (t * |u g|) - ℰ g) f)) (iSup_le fun f ↦ ?_)
  rcases le_total 0 (u f) with h | h
  · rw [abs_of_nonneg h]; exact le_iSup (fun g : X → ℝ ↦ ENNReal.ofReal (t * u g) - ℰ g) f
  · exact le_trans (by rw [abs_of_nonpos h, ← hu f, ← hsym f])
      (le_iSup (fun g : X → ℝ ↦ ENNReal.ofReal (t * u g) - ℰ g) (-f))

/-- Symmetry representation of `tResistance` for even functionals and `0 ≤ t`. -/
theorem tResistance_eq_iSup_abs {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞} (hsym : ∀ f, ℰ (-f) = ℰ f)
    {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    tResistance ℰ t x y = ⨆ f : X → ℝ, (ENNReal.ofReal (t * |f x - f y|) - ℰ f) :=
  tResistance_apply ℰ t x y ▸ iSup_ofReal_mul_abs_eq hsym _ (fun f ↦ by simp; ring) ht

/-- Symmetry representation of `tResistanceInfty` for even functionals and `0 ≤ t`. -/
theorem tResistanceInfty_eq_iSup_abs {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hsym : ∀ f, ℰ (-f) = ℰ f) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    tResistanceInfty ℰ t x = ⨆ f : X → ℝ, (ENNReal.ofReal (t * |f x|) - ℰ f) :=
  tResistanceInfty_apply ℰ t x ▸ iSup_ofReal_mul_abs_eq hsym (fun f ↦ f x) (fun _ ↦ rfl) ht

/-- Conjugate representation `tResistance ℰ t x y = ℰ^*(t • (δ_x - δ_y))`. -/
theorem tResistance_eq_convexConjugate {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x y : X) :
    tResistance ℰ t x y =
      Convex.convexConjugate (finsuppPairing X) ℰ (t • (diracFinsupp x - diracFinsupp y)) := by
  rw [tResistance_apply, Convex.convexConjugate_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, finsuppPairing_sub_diracFinsupp]

/-- Conjugate representation `tResistanceInfty ℰ t x = ℰ^*(t • δ_x)`. -/
theorem tResistanceInfty_eq_convexConjugate {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x : X) :
    tResistanceInfty ℰ t x = Convex.convexConjugate (finsuppPairing X) ℰ (t • diracFinsupp x) := by
  rw [tResistanceInfty_apply, Convex.convexConjugate_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, finsuppPairing_diracFinsupp]

/-- Elementary resistance comparison `t * R(x, y) ≤ 1 + R_t(x, y)` for `0 < t`. -/
theorem mul_elementaryResistance_le_one_add_tResistance {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    ENNReal.ofReal t * elementaryResistance ℰ x y ≤ 1 + tResistance ℰ t x y := by
  rw [elementaryResistance_apply]; simp_rw [ENNReal.mul_iSup]; refine iSup₂_le fun f hf ↦ ?_
  rw [← ENNReal.ofReal_mul ht.le]
  exact le_tsub_add.trans ((add_le_add (tResistance_apply ℰ t x y ▸ le_iSup
    (fun g : X → ℝ ↦ ENNReal.ofReal (t * (g x - g y)) - ℰ g) f) hf).trans_eq (add_comm _ _))

/-- Elementary resistance to infinity comparison `t * R_∞(x) ≤ 1 + R_{t,∞}(x)` for `0 < t`. -/
theorem mul_elementaryResistanceInfty_le_one_add_tResistanceInfty {X : Type*}
    (ℰ : (X → ℝ) → ℝ≥0∞) {t : ℝ} (ht : 0 < t) (x : X) :
    ENNReal.ofReal t * elementaryResistanceInfty ℰ x ≤ 1 + tResistanceInfty ℰ t x := by
  rw [← elementaryResistance_boundaryExtension_some_none, ← tResistance_boundaryExtension_some_none]
  exact mul_elementaryResistance_le_one_add_tResistance (boundaryExtension ℰ) ht (some x) none

/-! ### 3. Finiteness Equivalences for $t$-Resistance and $t$-Resistance to Infinity -/

private lemma finiteness_modularCone_tfae {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (g : X →₀ ℝ) :
    List.TFAE [g ∈ Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ),
      Convex.orliczFunctional (finsuppPairing X).flip
        (Convex.convexConjugate (finsuppPairing X) ℰ) g < ⊤,
      ∃ t : ℝ, 0 < t ∧ Convex.convexConjugate (finsuppPairing X) ℰ (t • g) < ⊤] := by
  tfae_have 1 ↔ 2 := by
    rw [← orliczFunctional_weakFinsuppPairing_eq ℰ g]
    exact ((weakConj_isGroundedConvex hℰ).mem_modularCone_iff_orliczFunctional_lt_top
      (weakFinsuppPairing_surjective X) (Convex.lowerSemicontinuous_convexConjugate _ ℰ)
      (toWeakFinsupp g)).symm
  tfae_have 1 ↔ 3 :=
    (hℰ.convexConjugate_isGroundedConvex (finsuppPairing X)).mem_modularCone_iff _ |>.trans <|
      exists_congr fun t ↦ and_congr_right fun _ ↦ Convex.mem_modularDomain_iff _ _
  tfae_finish

/-- Equivalence of modular-cone membership of `δ_x - δ_y` in `M(ℰ^*)`, finiteness of
`elementaryResistance ℰ x y`, and finiteness of `tResistance ℰ t x y` for some `t > 0`. -/
theorem finiteness_tResistance_tfae {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    List.TFAE [diracFinsupp x - diracFinsupp y ∈
        Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ),
      elementaryResistance ℰ x y < ⊤, ∃ t : ℝ, 0 < t ∧ tResistance ℰ t x y < ⊤] := by
  simpa only [← elementaryResistance_eq_orliczFunctional hℰ hlsc, ← tResistance_eq_convexConjugate]
    using finiteness_modularCone_tfae hℰ (diracFinsupp x - diracFinsupp y)

/-- `δ_x - δ_y ∈ M(ℰ^*)` iff `elementaryResistance ℰ x y < ⊤`. -/
theorem mem_modularCone_iff_elementaryResistance_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    diracFinsupp x - diracFinsupp y ∈
        Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ) ↔
      elementaryResistance ℰ x y < ⊤ := (finiteness_tResistance_tfae hℰ hlsc x y).out 1 2

/-- `δ_x - δ_y ∈ M(ℰ^*)` iff `tResistance ℰ t x y < ⊤` for some `t > 0`. -/
theorem mem_modularCone_iff_exists_tResistance_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    diracFinsupp x - diracFinsupp y ∈
        Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ) ↔
      ∃ t : ℝ, 0 < t ∧ tResistance ℰ t x y < ⊤ := (finiteness_tResistance_tfae hℰ hlsc x y).out 1 3

/-- `elementaryResistance ℰ x y < ⊤` iff `tResistance ℰ t x y < ⊤` for some `t > 0`. -/
theorem exists_tResistance_lt_top_iff_elementaryResistance_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x y : X) :
    (∃ t : ℝ, 0 < t ∧ tResistance ℰ t x y < ⊤) ↔ elementaryResistance ℰ x y < ⊤ :=
  (finiteness_tResistance_tfae hℰ hlsc x y).out 3 2

/-- Finiteness of `tResistance ℰ t x y` for `t > 0` implies `elementaryResistance ℰ x y < ⊤`. -/
theorem elementaryResistance_lt_top_of_tResistance_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    {t : ℝ} (ht : 0 < t) {x y : X} (hR : tResistance ℰ t x y < ⊤) :
    elementaryResistance ℰ x y < ⊤ := by
  by_contra hnot; rw [not_lt, top_le_iff] at hnot
  have hlt := (mul_elementaryResistance_le_one_add_tResistance ℰ ht x y).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hR⟩)
  simp [hnot, (ENNReal.ofReal_pos.mpr ht).ne'] at hlt

/-- Equivalence of modular-cone membership of `δ_x` in `M(ℰ^*)`, finiteness of
`elementaryResistanceInfty ℰ x`, and finiteness of `tResistanceInfty ℰ t x` for some `t > 0`. -/
theorem finiteness_tResistanceInfty_tfae {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x : X) :
    List.TFAE [diracFinsupp x ∈ Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ),
      elementaryResistanceInfty ℰ x < ⊤, ∃ t : ℝ, 0 < t ∧ tResistanceInfty ℰ t x < ⊤] := by
  simpa only [← elementaryResistanceInfty_eq_orliczFunctional hℰ hlsc,
    ← tResistanceInfty_eq_convexConjugate] using finiteness_modularCone_tfae hℰ (diracFinsupp x)

/-- `δ_x ∈ M(ℰ^*)` iff `elementaryResistanceInfty ℰ x < ⊤`. -/
theorem mem_modularCone_iff_elementaryResistanceInfty_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x : X) :
    diracFinsupp x ∈ Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ) ↔
      elementaryResistanceInfty ℰ x < ⊤ := (finiteness_tResistanceInfty_tfae hℰ hlsc x).out 1 2

/-- `δ_x ∈ M(ℰ^*)` iff `tResistanceInfty ℰ t x < ⊤` for some `t > 0`. -/
theorem mem_modularCone_iff_exists_tResistanceInfty_lt_top {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ) (x : X) :
    diracFinsupp x ∈ Convex.modularCone (Convex.convexConjugate (finsuppPairing X) ℰ) ↔
      ∃ t : ℝ, 0 < t ∧ tResistanceInfty ℰ t x < ⊤ :=
  (finiteness_tResistanceInfty_tfae hℰ hlsc x).out 1 3

/-- `elementaryResistanceInfty ℰ x < ⊤` iff `tResistanceInfty ℰ t x < ⊤` for some `t > 0`. -/
theorem exists_tResistanceInfty_lt_top_iff_elementaryResistanceInfty_lt_top {X : Type*}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (x : X) : (∃ t : ℝ, 0 < t ∧ tResistanceInfty ℰ t x < ⊤) ↔ elementaryResistanceInfty ℰ x < ⊤ :=
  (finiteness_tResistanceInfty_tfae hℰ hlsc x).out 3 2

/-- Finiteness of `tResistanceInfty ℰ t x` for `t > 0` implies
`elementaryResistanceInfty ℰ x < ⊤`. -/
theorem elementaryResistanceInfty_lt_top_of_tResistanceInfty_lt_top {X : Type*}
    {ℰ : (X → ℝ) → ℝ≥0∞} {t : ℝ} (ht : 0 < t) {x : X} (hR : tResistanceInfty ℰ t x < ⊤) :
    elementaryResistanceInfty ℰ x < ⊤ :=
  elementaryResistance_boundaryExtension_some_none ℰ x ▸
    elementaryResistance_lt_top_of_tResistance_lt_top ht
      (by simpa only [tResistance_boundaryExtension_some_none] using hR)

/-! ### 4. Explicit Formulas for Positively Homogeneous Functionals -/

private lemma convexConjugate_rpow_eq_orlicz {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p)
    (hpq : q⁻¹ + p⁻¹ = 1) (g : X →₀ ℝ) :
    Convex.convexConjugate (finsuppPairing X) ℰ g =
      ENNReal.ofReal ((p - 1) / p ^ q) * Convex.orliczFunctional (finsuppPairing X).flip
        (Convex.convexConjugate (finsuppPairing X) ℰ) g ^ q := by
  have hhomq : Convex.IsPosHomogeneous q (weakConj ℰ) := (Convex.isPosHomogeneous_iff _ _).mpr
    fun z _ hc ↦ (isPosHomogeneous_convexConjugate (finsuppPairing X) hhom hp hpq).smul
      (ofWeakFinsupp z) hc
  have hdual := (eq_orliczFunctional_rpow_of_isPosHomogeneous (weakFinsuppPairing_surjective X)
    (weakConj_isGroundedConvex hℰ) hhomq (Convex.lowerSemicontinuous_convexConjugate _ ℰ)
    (holderConj_gt_one hp hpq) (by linarith) (toWeakFinsupp g)).2
  rw [orliczFunctional_weakFinsuppPairing_eq] at hdual; exact hdual

/-- Explicit formula for `tResistance ℰ t x y` when `ℰ` is positively `p`-homogeneous with
`1 < p` and `q⁻¹ + p⁻¹ = 1`. -/
theorem tResistance_of_isPosHomogeneous_gt_one {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    tResistance ℰ t x y =
      ENNReal.ofReal (p - 1) * ENNReal.ofReal (t / p) ^ q * elementaryResistance ℰ x y ^ q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [tResistance_eq_convexConjugate,
    (isPosHomogeneous_convexConjugate (finsuppPairing X) hhom hp hpq).smul _ ht.le,
    convexConjugate_rpow_eq_orlicz hℰ hhom hp hpq,
    ← elementaryResistance_eq_orliczFunctional hℰ hlsc, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le q),
    show t ^ q * ((p - 1) / p ^ q) = (p - 1) * (t / p) ^ q by
      rw [Real.div_rpow ht.le hp0.le]; ring,
    ENNReal.ofReal_mul (sub_nonneg.mpr hp.le), ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg ht.le hp0.le) (zero_lt_one.trans (holderConj_gt_one hp hpq)).le]

/-- Explicit formula for `tResistanceInfty ℰ t x` when `ℰ` is positively `p`-homogeneous with
`1 < p` and `q⁻¹ + p⁻¹ = 1`. -/
theorem tResistanceInfty_of_isPosHomogeneous_gt_one {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1)
    {t : ℝ} (ht : 0 < t) (x : X) :
    tResistanceInfty ℰ t x = ENNReal.ofReal (p - 1) * ENNReal.ofReal (t / p) ^ q *
      elementaryResistanceInfty ℰ x ^ q := by
  rw [← tResistance_boundaryExtension_some_none, ← elementaryResistance_boundaryExtension_some_none]
  exact tResistance_of_isPosHomogeneous_gt_one (boundaryExtension_isGroundedConvex hℰ)
    (boundaryExtension_lowerSemicontinuous hlsc) (boundaryExtension_isPosHomogeneous hhom)
    hp hpq ht (some x) none

private lemma forall_ofReal_mul_le_of_isPosHomogeneous_one {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous 1 ℰ) {t : ℝ} (ht : 0 < t) (φ : X →₀ ℝ) (R : ℝ≥0∞)
    (hR : R = ⨆ (f : X → ℝ) (_ : ℰ f ≤ 1), ENNReal.ofReal (finsuppPairing X φ f)) :
    (∀ f : X → ℝ, ENNReal.ofReal (t * finsuppPairing X φ f) ≤ ℰ f) ↔ R ≤ ENNReal.ofReal t⁻¹ := by
  refine ⟨fun hall ↦ hR ▸ iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_, fun hle f ↦ ?_⟩
  · have h1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp <|
      (hall f).trans (hf.trans_eq ENNReal.ofReal_one.symm)
    rw [inv_eq_one_div, le_div_iff₀ ht]; linarith
  · rcases eq_or_ne (ℰ f) ⊤ with htop | hfin; · rw [htop]; exact le_top
    have hsup {c : ℝ} (hcf : ℰ (c • f) ≤ 1) : c * finsuppPairing X φ f ≤ t⁻¹ :=
      (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr ht.le)).mp <| le_trans (by
        rw [hR]; simpa only [map_smul, smul_eq_mul] using le_iSup₂
          (f := fun g (_ : ℰ g ≤ 1) ↦ ENNReal.ofReal (finsuppPairing X φ g)) (c • f) hcf) hle
    rcases eq_or_ne (ℰ f) 0 with h0 | hne0
    · rw [h0]; refine nonpos_iff_eq_zero.mpr (ENNReal.ofReal_eq_zero.mpr ?_)
      by_contra! hpos; have hfp : 0 < finsuppPairing X φ f := pos_of_mul_pos_right hpos ht.le
      linarith [div_mul_cancel₀ (t⁻¹ + 1) hfp.ne' ▸ hsup (c := (t⁻¹ + 1) / finsuppPairing X φ f)
        (by rw [hhom.smul f (by positivity), h0, mul_zero]; exact zero_le_one)]
    · set r := (ℰ f).toReal; have hr0 : 0 < r := ENNReal.toReal_pos hne0 hfin
      have hb := hsup (c := r⁻¹) (by rw [hhom.smul f (by positivity), Real.rpow_one,
        ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one])
      rw [← ENNReal.ofReal_toReal hfin]
      change ENNReal.ofReal (t * finsuppPairing X φ f) ≤ ENNReal.ofReal r
      exact ENNReal.ofReal_le_ofReal (((mul_le_mul_of_nonneg_left hb
        (mul_pos ht hr0).le).trans_eq' (by field_simp)).trans_eq (by field_simp))

/-- Dichotomy formula for `tResistance ℰ t x y` when `ℰ` is positively `1`-homogeneous. -/
theorem tResistance_of_isPosHomogeneous_one {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous 1 ℰ) {t : ℝ} (ht : 0 < t) (x y : X) :
    tResistance ℰ t x y =
      @ite ℝ≥0∞ (elementaryResistance ℰ x y ≤ ENNReal.ofReal t⁻¹)
        (Classical.propDecidable _) 0 ⊤ := by
  classical
  rw [tResistance_eq_convexConjugate, convexConjugate_of_isPosHomogeneous_one _ hhom]
  have heq : (∀ f : X → ℝ, ENNReal.ofReal (finsuppPairing X (t • (diracFinsupp x -
        diracFinsupp y)) f) ≤ Convex.luxemburgFunctional ℰ f) ↔
      elementaryResistance ℰ x y ≤ ENNReal.ofReal t⁻¹ := by
    simp_rw [luxemburgFunctional_eq_rpow zero_lt_one hhom, div_one, ENNReal.rpow_one,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact forall_ofReal_mul_le_of_isPosHomogeneous_one hhom ht (diracFinsupp x - diracFinsupp y)
      _ (by rw [elementaryResistance_apply]; simp_rw [finsuppPairing_sub_diracFinsupp])
  split_ifs with h1 h2 h2; exacts [rfl, absurd (heq.mp h1) h2, absurd (heq.mpr h2) h1, rfl]

/-- Dichotomy formula for `tResistanceInfty ℰ t x` when `ℰ` is positively `1`-homogeneous. -/
theorem tResistanceInfty_of_isPosHomogeneous_one {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hhom : Convex.IsPosHomogeneous 1 ℰ) {t : ℝ} (ht : 0 < t) (x : X) :
    tResistanceInfty ℰ t x =
      @ite ℝ≥0∞ (elementaryResistanceInfty ℰ x ≤ ENNReal.ofReal t⁻¹)
        (Classical.propDecidable _) 0 ⊤ := by
  rw [← tResistance_boundaryExtension_some_none, ← elementaryResistance_boundaryExtension_some_none]
  exact tResistance_of_isPosHomogeneous_one (boundaryExtension_isPosHomogeneous hhom) ht
    (some x) none

/-- In the $2$-homogeneous case, `tResistance ℰ 2 x y = elementaryResistance ℰ x y ^ 2`. -/
theorem tResistance_of_isPosHomogeneous_two {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous 2 ℰ) (x y : X) :
    tResistance ℰ 2 x y = elementaryResistance ℰ x y ^ (2 : ℝ) := by
  simpa [show (2 : ℝ) - 1 = 1 by norm_num] using tResistance_of_isPosHomogeneous_gt_one
    hℰ hlsc hhom one_lt_two (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1) zero_lt_two x y

/-- Evaluating at `t = p` for `1 < p` gives `tResistance ℰ p x y = (p - 1) * R(x, y) ^ q`. -/
theorem tResistance_at_p_eq {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x y : X) :
    tResistance ℰ p x y = ENNReal.ofReal (p - 1) * elementaryResistance ℰ x y ^ q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa [div_self hp0.ne'] using
    tResistance_of_isPosHomogeneous_gt_one hℰ hlsc hhom hp hpq hp0 x y

/-- Writing `R^q = (R^p)^(1/(p-1))` in the evaluation of `tResistance ℰ p x y` for `1 < p`. -/
theorem tResistance_at_p_eq_rpow {X : Type*} {p : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (x y : X) :
    tResistance ℰ p x y =
      ENNReal.ofReal (p - 1) * (elementaryResistance ℰ x y ^ p) ^ (1 / (p - 1)) := by
  set q : ℝ := p / (p - 1)
  have hpq : q⁻¹ + p⁻¹ = 1 := by
    simp only [q]; field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring
  rw [tResistance_at_p_eq hℰ hlsc hhom hp hpq x y, ← ENNReal.rpow_mul]
  congr 2; simp only [q]; field_simp [show p - 1 ≠ 0 by linarith]

/-! ### 5. Triangle Inequality, Pseudometric Structure, and Homogeneous Corollary -/

private lemma half_add_absShift (u α : ℝ) :
    u / 2 + (|u / 2 - α / 2| - |α / 2|) = max u α - max α 0 := by
  rcases abs_cases (u / 2 - α / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases (α / 2) with
    ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

private lemma half_sub_absShift (u α : ℝ) :
    u / 2 - (|u / 2 - α / 2| - |α / 2|) = min u α + max (-α) 0 := by
  rcases abs_cases (u / 2 - α / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases (α / 2) with
    ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- Sharp triangle inequality for `tResistance`: only requires grounded convexity and compatibility
with the shifted-modulus contractions `Convex.absShiftContraction β` (no LSC needed). -/
theorem tResistance_triangle_of_absShiftContraction {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ)
    (habs : ∀ β : ℝ, Convex.OperatesOn ℰ (Convex.absShiftContraction β))
    {t : ℝ} (ht : 0 ≤ t) (x y z : X) :
    tResistance ℰ t x z ≤ tResistance ℰ t x y + tResistance ℰ t y z := by
  rw [tResistance_apply]; refine iSup_le fun f ↦ tsub_le_iff_right.mpr ?_
  have hsup (a b : X) (g : X → ℝ) : ENNReal.ofReal (t * (g a - g b)) ≤ tResistance ℰ t a b + ℰ g :=
    tsub_le_iff_right.mp (tResistance_apply ℰ t a b ▸ le_iSup
      (fun h : X → ℝ ↦ ENNReal.ofReal (t * (h a - h b)) - ℰ h) g)
  rcases lt_or_ge (f x) (f y) with hxy | hxy
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hxy.le _) ht)).trans ((hsup y z f).trans (add_le_add le_add_self le_rfl))
  rcases lt_or_ge (f y) (f z) with hyz | hyz
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hyz.le _) ht)).trans ((hsup x y f).trans (add_le_add le_self_add le_rfl))
  set α : ℝ := f y; let f₀ : X → ℝ := fun w ↦ f w / 2
  let g₁ : X → ℝ := f₀ + Convex.absShiftContraction (α / 2) ∘ f₀
  let g₂ : X → ℝ := f₀ - Convex.absShiftContraction (α / 2) ∘ f₀
  have hop : ℰ g₁ + ℰ g₂ ≤ ℰ f := by
    have h0 := (Convex.operatesOn_iff _ _).mp (habs (α / 2)) f₀ f₀
    rwa [show f₀ + f₀ = f by ext w; simp [f₀], sub_self f₀, hℰ.map_zero, add_zero] at h0
  have hd₁ : g₁ x - g₁ y = f x - f y := by
    have h1 (w) : g₁ w = max (f w) α - max α 0 := by simpa [g₁, f₀] using half_add_absShift (f w) α
    rw [h1 x, h1 y, max_eq_left hxy, max_eq_left le_rfl]; simp only [α]; ring
  have hd₂ : g₂ y - g₂ z = f y - f z := by
    have h2 (w) : g₂ w = min (f w) α + max (-α) 0 := by
      simpa [g₂, f₀] using half_sub_absShift (f w) α
    rw [h2 y, h2 z, min_eq_left le_rfl, min_eq_left hyz]; simp only [α]; ring
  refine (le_trans (le_of_eq (congrArg ENNReal.ofReal (by ring))) ENNReal.ofReal_add_le :
    ENNReal.ofReal (t * (f x - f z)) ≤
      ENNReal.ofReal (t * (f x - f y)) + ENNReal.ofReal (t * (f y - f z))).trans ?_
  exact (add_le_add (hd₁ ▸ hsup x y g₁) (hd₂ ▸ hsup y z g₂)).trans
    ((add_add_add_comm _ _ _ _).trans_le (add_le_add le_rfl hop))

/-- Triangle inequality for `tResistance` of a nonlinear resistance form. -/
theorem tResistance_triangle {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) {t : ℝ} (ht : 0 ≤ t) (x y z : X) :
    tResistance ℰ t x z ≤ tResistance ℰ t x y + tResistance ℰ t y z :=
  tResistance_triangle_of_absShiftContraction hℰ.groundedConvex
    (fun β ↦ hℰ.operatesOn (Convex.isNormalContraction_absShiftContraction β)) ht x y z

/-- Symmetry of `tResistance` when `ℰ` is even (`ℰ (-f) = ℰ f`). -/
theorem tResistance_comm {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (t : ℝ) (x y : X) : tResistance ℰ t x y = tResistance ℰ t y x := by
  rw [tResistance_apply, tResistance_apply, ← (Equiv.neg (X → ℝ)).iSup_comp]
  exact iSup_congr fun f ↦ by simp only [Equiv.neg_apply, hsym f, Pi.neg_apply, neg_sub_neg]

/-- Diagonal vanishing of `tResistance`: `tResistance ℰ t x x = 0`. -/
@[simp] theorem tResistance_self {X : Type*} (ℰ : (X → ℝ) → ℝ≥0∞) (t : ℝ) (x : X) :
    tResistance ℰ t x x = 0 := by simp [tResistance_apply]

/-- Under the $\nabla_2$-condition, finiteness of `tResistance ℰ t x y` for any fixed `t > 0`
is equivalent to finiteness of `elementaryResistance ℰ x y`. -/
theorem tResistance_lt_top_iff_elementaryResistance_lt_top_of_hasNabla2 {X : Type*}
    {ℰ : (X → ℝ) → ℝ≥0∞} (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hNabla : Convex.HasNabla2 ℰ) {t : ℝ} (ht : 0 < t) (x y : X) :
    tResistance ℰ t x y < ⊤ ↔ elementaryResistance ℰ x y < ⊤ := by
  refine ⟨elementaryResistance_lt_top_of_tResistance_lt_top ht, fun hR ↦ ?_⟩
  have hc := hℰ.convexConjugate_isGroundedConvex (finsuppPairing X)
  obtain ⟨c, hc0, hcmem⟩ := (hc.mem_modularCone_iff _).mp
    ((mem_modularCone_iff_elementaryResistance_lt_top hℰ hlsc x y).mpr hR)
  rw [tResistance_eq_convexConjugate, ← Convex.mem_modularDomain_iff,
    modularDomain_eq_modularCone_of_hasDelta2 hc
      (hasDelta2_convexConjugate_of_hasNabla2 (finsuppPairing X) hℰ hNabla), hc.mem_modularCone_iff]
  exact ⟨c / t, div_pos hc0 ht, by rwa [smul_smul, div_mul_cancel₀ _ ht.ne']⟩

/-- Under the $\nabla_2$-condition, `tResistance ℰ t x y < ⊤` for all `x, y : X` and `t ≥ 0`. -/
theorem tResistance_lt_top_of_hasNabla2_of_nonneg {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hNabla : Convex.HasNabla2 ℰ)
    {t : ℝ} (ht : 0 ≤ t) (x y : X) : tResistance ℰ t x y < ⊤ :=
  (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ by simp) fun htpos ↦
    (tResistance_lt_top_iff_elementaryResistance_lt_top_of_hasNabla2
      hℰ.groundedConvex hℰ.lowerSemicontinuous hNabla htpos x y).mpr
      (hℰ.elementaryResistance_lt_top x y)

/-- Under the $\nabla_2$-condition, `tResistance ℰ t x y < ⊤` for all `x, y : X` and `t > 0`. -/
theorem tResistance_lt_top_of_hasNabla2 {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hNabla : Convex.HasNabla2 ℰ) :
    ∀ x y : X, ∀ t > 0, tResistance ℰ t x y < ⊤ := fun x y _ ht ↦
  tResistance_lt_top_of_hasNabla2_of_nonneg hℰ hNabla ht.le x y

/-- Explicit `PseudoMetricSpace X` induced by `(tResistance ℰ t x y).toReal` for a symmetric
nonlinear resistance form satisfying $\nabla_2$ and `0 ≤ t`. -/
@[expose, instance_reducible]
def tResistancePseudoMetric {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hNabla : Convex.HasNabla2 ℰ) {t : ℝ} (ht : 0 ≤ t) : PseudoMetricSpace X where
  dist x y := (tResistance ℰ t x y).toReal
  dist_self x := by simp
  dist_comm x y := by rw [tResistance_comm ℰ hsym]
  dist_triangle x y z := by
    have hx := (tResistance_lt_top_of_hasNabla2_of_nonneg hℰ hNabla ht x y).ne
    have hy := (tResistance_lt_top_of_hasNabla2_of_nonneg hℰ hNabla ht y z).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
      (tResistance_triangle hℰ ht x y z)).trans_eq (ENNReal.toReal_add hx hy)

/-- Distance formula for `tResistancePseudoMetric`. -/
theorem tResistancePseudoMetric_dist {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hNabla : Convex.HasNabla2 ℰ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    @dist X (tResistancePseudoMetric hℰ hsym hNabla ht).toDist x y =
      (tResistance ℰ t x y).toReal := rfl

/-- Extended distance formula for `tResistancePseudoMetric`. -/
theorem tResistancePseudoMetric_edist {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hNabla : Convex.HasNabla2 ℰ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    @edist X (tResistancePseudoMetric hℰ hsym hNabla ht).toEDist x y = tResistance ℰ t x y := by
  change (tResistancePseudoMetric hℰ hsym hNabla ht).edist x y = tResistance ℰ t x y
  rw [(tResistancePseudoMetric hℰ hsym hNabla ht).edist_dist x y, tResistancePseudoMetric_dist,
    ENNReal.ofReal_toReal (tResistance_lt_top_of_hasNabla2_of_nonneg hℰ hNabla ht x y).ne]

/-- Finiteness of `elementaryResistance ℰ x y ^ q` for `1 < p`, `q⁻¹ + p⁻¹ = 1`. -/
theorem elementaryResistance_rpow_lt_top {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x y : X) :
    elementaryResistance ℰ x y ^ q < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans (holderConj_gt_one hp hpq)).le
    (hℰ.elementaryResistance_lt_top x y).ne

/-- Diagonal vanishing `elementaryResistance ℰ x x ^ q = 0` for `1 < p`, `q⁻¹ + p⁻¹ = 1`. -/
theorem elementaryResistance_rpow_self {X : Type*} {p q : ℝ} (ℰ : (X → ℝ) → ℝ≥0∞)
    (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x : X) : elementaryResistance ℰ x x ^ q = 0 := by
  rw [show elementaryResistance ℰ x x = 0 by simp [elementaryResistance_apply],
    ENNReal.zero_rpow_of_pos (zero_lt_one.trans (holderConj_gt_one hp hpq))]

/-- Symmetry of `elementaryResistance ℰ x y ^ q` when `ℰ` is even (`ℰ (-f) = ℰ f`). -/
theorem elementaryResistance_rpow_comm {X : Type*} (q : ℝ) {ℰ : (X → ℝ) → ℝ≥0∞}
    (hsym : ∀ f, ℰ (-f) = ℰ f) (x y : X) :
    elementaryResistance ℰ x y ^ q = elementaryResistance ℰ y x ^ q := by
  congr 1; rw [elementaryResistance_apply, elementaryResistance_apply]
  rw [← (Equiv.neg (X → ℝ)).iSup_comp]
  exact iSup_congr fun f ↦ by simp only [Equiv.neg_apply, hsym f, Pi.neg_apply, neg_sub_neg]

/-- Triangle inequality for `elementaryResistance ℰ · · ^ q` when `1 < p`, `q⁻¹ + p⁻¹ = 1`. -/
theorem elementaryResistance_rpow_triangle {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hhom : Convex.IsPosHomogeneous p ℰ)
    (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x y z : X) :
    elementaryResistance ℰ x z ^ q ≤
      elementaryResistance ℰ x y ^ q + elementaryResistance ℰ y z ^ q := by
  have htri := tResistance_triangle hℰ (zero_lt_one.trans hp).le x y z (t := p)
  rw [tResistance_at_p_eq hℰ.groundedConvex hℰ.lowerSemicontinuous hhom hp hpq x z,
    tResistance_at_p_eq hℰ.groundedConvex hℰ.lowerSemicontinuous hhom hp hpq x y,
    tResistance_at_p_eq hℰ.groundedConvex hℰ.lowerSemicontinuous hhom hp hpq y z, ← mul_add] at htri
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)).ne'
    ENNReal.ofReal_ne_top).mp htri

/-- Explicit `PseudoMetricSpace X` induced by `(elementaryResistance ℰ x y ^ q).toReal` for a
symmetric positively `p`-homogeneous nonlinear resistance form (`1 < p`, `q⁻¹ + p⁻¹ = 1`). -/
@[expose, instance_reducible]
def elementaryResistance_rpow_pseudometric {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) :
    PseudoMetricSpace X where
  dist x y := (elementaryResistance ℰ x y ^ q).toReal
  dist_self x := by rw [elementaryResistance_rpow_self ℰ hp hpq x, ENNReal.toReal_zero]
  dist_comm x y := by rw [elementaryResistance_rpow_comm q hsym]
  dist_triangle x y z := by
    have hx := (elementaryResistance_rpow_lt_top hℰ hp hpq x y).ne
    have hy := (elementaryResistance_rpow_lt_top hℰ hp hpq y z).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx, hy⟩)
      (elementaryResistance_rpow_triangle hℰ hhom hp hpq x y z)).trans_eq
      (ENNReal.toReal_add hx hy)

/-- Distance formula for `elementaryResistance_rpow_pseudometric`. -/
theorem elementaryResistance_rpow_pseudometric_dist {X : Type*} {p q : ℝ} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : IsNonlinearResistanceForm ℰ) (hsym : ∀ f, ℰ (-f) = ℰ f)
    (hhom : Convex.IsPosHomogeneous p ℰ) (hp : 1 < p) (hpq : q⁻¹ + p⁻¹ = 1) (x y : X) :
    @dist X (elementaryResistance_rpow_pseudometric hℰ hsym hhom hp hpq).toDist x y =
      (elementaryResistance ℰ x y ^ q).toReal := rfl

/-! ### 6. Luxemburg Kernel Inclusion and Constant-Shift Invariance -/

/-- For any grounded convex functional `ρ`, the kernel of the Luxemburg gauge is contained in
`{f | ρ f = 0}` (no lower semicontinuity needed). -/
theorem luxemburgKernel_subset_zero_set {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) {f : V}
    (hf : Convex.luxemburgFunctional ρ f = 0) : ρ f = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_) bot_le
  rcases eq_or_ne r ⊤ with rfl | hrne; · exact le_top
  set ε : ℝ := min r.toReal 1
  have hε : 0 < ε := lt_min (ENNReal.toReal_pos hr.ne' hrne) zero_lt_one
  have hlt : Convex.luxemburgFunctional ρ f < ENNReal.ofReal ε := hf ▸ ENNReal.ofReal_pos.mpr hε
  obtain ⟨_, ⟨c, hc, rfl, hcf⟩, hceps⟩ :=
    sInf_lt_iff.mp (Convex.luxemburgFunctional_apply ρ f ▸ hlt)
  have hrho := hρ.smul_le_of_le_one (c⁻¹ • f) hc.le
    (((ENNReal.ofReal_lt_ofReal_iff hε).mp hceps).le.trans (min_le_right _ _))
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at hrho
  exact hrho.trans ((mul_le_of_le_one_right' hcf).trans (hceps.le.trans
    ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal hrne))))

/-- Adding any constant leaves a lower semicontinuous grounded convex functional invariant when
all constant functions lie in its zero set. -/
theorem add_const_eq_of_const_eq_zero {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hconst : ∀ c : ℝ, ℰ (Function.const X c) = 0) (f : X → ℝ) (c : ℝ) :
    ℰ (f + Function.const X c) = ℰ f := by
  have hle (g : X → ℝ) (d : ℝ) : ℰ (g + Function.const X d) ≤ ℰ g := by
    have htend : Tendsto (fun ε : ℝ ↦ (1 - ε) • g + Function.const X d)
        (𝓝[>] 0) (𝓝 (g + Function.const X d)) := tendsto_pi_nhds.mpr fun x ↦ by
      simpa using (((continuous_const (y := (1 : ℝ))).sub continuous_id).mul_const
        (g x)).add_const d |>.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    refine (LowerSemicontinuous.le_liminf_of_tendsto hlsc htend).trans <|
      Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨ε, hεb, hε0, hε1⟩ := (hb.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    refine hεb.trans <| (show (1 - ε) • g + Function.const X d = (1 - ε) • g +
        ε • Function.const X (ε⁻¹ * d) by ext x; simp [mul_inv_cancel_left₀ hε0.ne']) ▸
      (hℰ.convex_combo (sub_nonneg.mpr hε1.le) hε0.le (sub_add_cancel 1 ε)).trans ?_
    rw [hconst, mul_zero, add_zero]; exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr
      (sub_le_self 1 hε0.le)) le_rfl).trans_eq (one_mul _)
  exact le_antisymm (hle f c) <|
    (hle (f + Function.const X c) (-c)).trans_eq' (by congr 1; ext x; simp)

/-- Under constant-shift invariance, `tResistance ℰ t x y` can be evaluated over functions
`f ∈ Convex.modularDomain ℰ` vanishing at a chosen basepoint `z : X`. -/
theorem tResistance_eq_iSup_vanish_at {X : Type*} {ℰ : (X → ℝ) → ℝ≥0∞}
    (hℰ : Convex.IsGroundedConvex ℰ) (hlsc : LowerSemicontinuous ℰ)
    (hconst : ∀ c : ℝ, ℰ (Function.const X c) = 0) (t : ℝ) (x y z : X) :
    tResistance ℰ t x y =
      ⨆ f ∈ {f : X → ℝ | f ∈ Convex.modularDomain ℰ ∧ f z = 0},
        ENNReal.ofReal (t * (f x - f y)) - ℰ f := by
  rw [tResistance_apply]
  refine le_antisymm (iSup_le fun f ↦ ?_) (iSup₂_le fun f _ ↦ le_iSup
    (fun g : X → ℝ ↦ ENNReal.ofReal (t * (g x - g y)) - ℰ g) f)
  rcases eq_or_ne (ℰ f) ⊤ with htop | hfin; · simp [htop]
  set g : X → ℝ := f + Function.const X (-f z)
  have hgE : ℰ g = ℰ f := add_const_eq_of_const_eq_zero hℰ hlsc hconst f (-f z)
  exact le_trans (le_of_eq (by rw [hgE, show g x - g y = f x - f y by simp [g]])) (le_iSup₂
    (f := fun h (_ : h ∈ {f : X → ℝ | f ∈ Convex.modularDomain ℰ ∧ f z = 0}) ↦
      ENNReal.ofReal (t * (h x - h y)) - ℰ h) g
    ⟨(Convex.mem_modularDomain_iff _ _).mpr (hgE ▸ hfin.lt_top), by simp [g]⟩)

end Papers.arxiv_2507_03426
