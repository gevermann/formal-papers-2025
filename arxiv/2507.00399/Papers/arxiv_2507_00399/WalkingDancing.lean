module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2507_00399.AffineDimension
public import Papers.arxiv_2507_00399.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Walking and Dancing: Phase Subgroups, Annihilators, and the Dance Function

Harmonic-analytic structure of the unit-modulus character subgroup $\Omega(p)$, annihilator
duality with $G_p$, the dance function $\Theta_p$, finite-group local limit theorems, periodic
coset partitions, and isomorphism invariance (`arXiv:2507.00399v1`), under standard Lean axioms.

## Main declarations
* `omegaSubgroup`, `omegaPhaseHom`, `mem_walkSubgroup_iff_forall_omegaSubgroup`,
  `quotientDualEquivOmega`, `finite_omegaSubgroup_iff_finite_quotient`.
* `danceFnComplexWith`, `danceFnWith`, `canonicalOmegaMeasure`, `danceFn`,
  `danceFnWith_eq_indicator`, `danceFn_eq_indicator`, `canonicalOmegaMeasure_eq_count_of_finite`.
* `finiteSpectralRadius`, `convPow_sub_danceFn_div_card_le`,
  `convPow_sub_indicator_div_card_walkSubgroup_le`.
* `omegaSubgroup_eq_bot_of_isIrreducible_of_isAperiodic`, `walkPeriod_nsmul_mem_walkSubgroup`,
  `periodicClass`, `walkSubgroup_coset_eq_periodicClass`, `index_walkSubgroup_eq_walkPeriod`,
  `sum_danceFn_div_walkPeriod_eq_one`, `omegaEquiv`, `danceFn_map_addEquiv`.

## Source correspondence
* `arXiv:2507.00399v1`: Section 1 (Propositions 1.1, 1.3); Section 2 (Propositions 2.2–2.5,
  Lemma 2.6, Proposition 2.7, Corollary 2.8, Proposition 2.9); Section 3 (Remark 2); Section 4
  (Proposition 4.10); Appendix A.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory NNReal Pointwise

/-! ### Subgroup `\Omega(p)` & Proposition 2.2 -/
section OmegaSubgroup
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
local notation "Ĝ" => PontryaginDual (Multiplicative G)

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {w : ℂ} (hn : ‖w‖ = 1) (hr : w.re = 1) :
    w = 1 := by
  have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [Complex.normSq_apply, hr, mul_one] at h1
  exact Complex.ext hr (mul_self_eq_zero.mp (by linarith))
private lemma fourierTransform_eq_of_forall_support {p : PMF G} {ξ : Ĝ} {c : ℂ}
    (h : ∀ x ∈ p.support, charEval ξ x = c) : fourierTransform p ξ = c := by
  rw [fourierTransform_def, show (fun x : G ↦ ((p x).toReal : ℂ) * charEval ξ x) =
      fun x : G ↦ ((p x).toReal : ℂ) * c from funext fun x ↦ by
    by_cases hx : x ∈ p.support
    · rw [h x hx]
    · simp [not_not.mp ((p.mem_support_iff x).not.mp hx)],
    tsum_mul_right, ← Complex.ofReal_tsum, tsum_pmf_toReal p, Complex.ofReal_one, one_mul]
private lemma fourierTransform_eq_charEval_of_norm_eq_one {p : PMF G} {ξ : Ĝ}
    (hξ : ‖fourierTransform p ξ‖ = 1) {x : G} (hx : x ∈ p.support) :
    fourierTransform p ξ = charEval ξ x := by
  classical
  set u : ℂ := fourierTransform p ξ
  have hu_mul : u * star u = 1 := by rw [Complex.star_def, Complex.mul_conj', hξ]; norm_num
  have hsum_s : Summable fun y : G ↦ ((p y).toReal : ℂ) * (star u * charEval ξ y) :=
    ((summable_pmf_mul_charEval p ξ).mul_left (star u)).congr fun _ ↦ by ring
  have hsum_re : ∑' y : G, (p y).toReal * (star u * charEval ξ y).re = 1 := by
    have h := congrArg Complex.re <| show star u * u =
      ∑' y : G, ((p y).toReal : ℂ) * (star u * charEval ξ y) by
      rw [show u = _ from fourierTransform_def p ξ, ← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
    rw [show (star u * u).re = 1 by rw [mul_comm, hu_mul]; rfl, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hsum_s] at h
    exact (tsum_congr fun _ ↦ by simp [Complex.mul_re]).trans h.symm
  let f : G → ℝ := fun y ↦ (p y).toReal * (1 - (star u * charEval ξ y).re)
  have hf_nonneg (y : G) : 0 ≤ f y := mul_nonneg ENNReal.toReal_nonneg <| sub_nonneg.mpr <|
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hξ, norm_charEval, mul_one])
  have hrs : Summable fun y : G ↦ (p y).toReal * (star u * charEval ξ y).re :=
    (Complex.reCLM.summable hsum_s).congr fun _ ↦ by simp [Complex.mul_re]
  have hf_tsum : ∑' y : G, f y = 0 := by
    have hf_sum : Summable f := ((summable_pmf_toReal p).sub hrs).congr fun _ ↦ by dsimp [f]; ring
    rw [show f = fun y ↦ (p y).toReal - (p y).toReal * (star u * charEval ξ y).re from
      funext fun _ ↦ by dsimp [f]; ring, (summable_pmf_toReal p).tsum_sub hrs,
      tsum_pmf_toReal p, hsum_re, sub_self]
  have hfx : f x = 0 := le_antisymm (hf_tsum ▸ by
    simpa using (((summable_pmf_toReal p).sub hrs).congr fun _ ↦ by dsimp [f]; ring).sum_le_tsum
      {x} fun y _ ↦ hf_nonneg y) (hf_nonneg x)
  have hw1 : star u * charEval ξ x = 1 := complex_eq_one_of_norm_eq_one_of_re_eq_one
    (by rw [norm_mul, norm_star, hξ, norm_charEval, mul_one])
    (sub_eq_zero.mp ((mul_eq_zero.mp hfx).resolve_left
      (ENNReal.toReal_ne_zero.mpr ⟨(p.mem_support_iff x).mp hx, p.apply_ne_top x⟩))).symm
  calc u = (u * star u) * charEval ξ x := by rw [mul_assoc, hw1, mul_one]
    _ = charEval ξ x := by rw [hu_mul, one_mul]
/-- Phase subgroup `\Omega(p) = \{\xi \in \widehat{G} : |\widehat{p}(\xi)| = 1\}`. -/
def omegaSubgroup (p : PMF G) : Subgroup Ĝ where
  carrier := {ξ : Ĝ | ‖fourierTransform p ξ‖ = 1}
  one_mem' := by simp
  mul_mem' {ξ₁ ξ₂} h₁ h₂ := by
    change ‖fourierTransform p (ξ₁ * ξ₂)‖ = 1
    rw [fourierTransform_eq_of_forall_support fun _ hx ↦ by
      rw [charEval_mul, ← fourierTransform_eq_charEval_of_norm_eq_one h₁ hx,
        ← fourierTransform_eq_charEval_of_norm_eq_one h₂ hx], norm_mul, h₁, h₂, mul_one]
  inv_mem' {ξ} h := by
    change ‖fourierTransform p ξ⁻¹‖ = 1
    rw [fourierTransform_eq_of_forall_support fun _ hx ↦ by
      rw [charEval_inv, ← fourierTransform_eq_charEval_of_norm_eq_one h hx], norm_star, h]
@[simp, grind =] theorem mem_omegaSubgroup (p : PMF G) (ξ : Ĝ) :
    ξ ∈ omegaSubgroup p ↔ ‖fourierTransform p ξ‖ = 1 := by rfl
/-- Constant-phase property `\widehat{p}(\xi) = \chi_\xi(x)` for `\xi \in \Omega(p)`,
`x \in \mathrm{supp}(p)`. -/
theorem fourierTransform_eq_charEval_of_mem_omegaSubgroup {p : PMF G} {ξ : Ĝ}
    (hξ : ξ ∈ omegaSubgroup p) {x : G} (hx : x ∈ p.support) :
    fourierTransform p ξ = charEval ξ x := fourierTransform_eq_charEval_of_norm_eq_one hξ hx
/-- If `0 \in \mathrm{supp}(p)`, then `\widehat{p}(\xi) = 1` for every `\xi \in \Omega(p)`. -/
theorem fourierTransform_eq_one_of_zero_mem_support {p : PMF G} (h0 : (0 : G) ∈ p.support)
    {ξ : Ĝ} (hξ : ξ ∈ omegaSubgroup p) : fourierTransform p ξ = 1 := by
  rw [fourierTransform_eq_charEval_of_mem_omegaSubgroup hξ h0, charEval_zero]
/-- Multiplicativity of `\widehat{p}` on `\Omega(p)`. -/
theorem fourierTransform_mul_of_mem_omegaSubgroup {p : PMF G} {ξ₁ ξ₂ : Ĝ}
    (h₁ : ξ₁ ∈ omegaSubgroup p) (h₂ : ξ₂ ∈ omegaSubgroup p) :
    fourierTransform p (ξ₁ * ξ₂) = fourierTransform p ξ₁ * fourierTransform p ξ₂ :=
  fourierTransform_eq_of_forall_support fun _ hx ↦ by
    rw [charEval_mul, ← fourierTransform_eq_charEval_of_mem_omegaSubgroup h₁ hx,
      ← fourierTransform_eq_charEval_of_mem_omegaSubgroup h₂ hx]
/-- Inversion formula `\widehat{p}(\xi^{-1}) = \overline{\widehat{p}(\xi)}` on `\Omega(p)`. -/
theorem fourierTransform_inv_of_mem_omegaSubgroup {p : PMF G} {ξ : Ĝ} (hξ : ξ ∈ omegaSubgroup p) :
    fourierTransform p ξ⁻¹ = star (fourierTransform p ξ) :=
  fourierTransform_eq_of_forall_support fun _ hx ↦ by
    rw [charEval_inv, ← fourierTransform_eq_charEval_of_mem_omegaSubgroup hξ hx]
/-- The phase subgroup `\Omega(p)` is closed in `\widehat{G}`. -/
theorem isClosed_omegaSubgroup (p : PMF G) : IsClosed (omegaSubgroup p : Set Ĝ) :=
  isClosed_eq (continuous_fourierTransform p).norm continuous_const
/-- On a discrete abelian group `G`, `\Omega(p)` is a compact subgroup of `\widehat{G}`. -/
scoped instance instCompactSpaceOmegaSubgroup [DiscreteTopology G] (p : PMF G) :
    CompactSpace (omegaSubgroup p) :=
  isCompact_iff_compactSpace.mp (isClosed_omegaSubgroup p).isCompact
/-- Restriction of `\widehat{p}` to `\Omega(p)` as a continuous homomorphism into `Circle`. -/
def omegaPhaseHom (p : PMF G) : omegaSubgroup p →ₜ* Circle where
  toFun ξ := ⟨fourierTransform p ξ.1, mem_sphere_zero_iff_norm.mpr ξ.2⟩
  map_one' := Subtype.ext (fourierTransform_one p)
  map_mul' ξ₁ ξ₂ := Subtype.ext (fourierTransform_mul_of_mem_omegaSubgroup ξ₁.2 ξ₂.2)
  continuous_toFun := ((continuous_fourierTransform p).comp continuous_subtype_val).subtype_mk _
@[simp] theorem coe_omegaPhaseHom_apply (p : PMF G) (ξ : omegaSubgroup p) :
    (omegaPhaseHom p ξ : ℂ) = fourierTransform p ξ.1 := by rfl
end OmegaSubgroup

/-! ### Annihilator Duality & Quotient Dual Isomorphism -/
section AnnihilatorDuality
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
local notation "Ĝ" => PontryaginDual (Multiplicative G)

/-- A character `\xi \in \widehat{G}` lies in `\Omega(p)` iff `\xi` annihilates `walkSubgroup p`. -/
theorem mem_omegaSubgroup_iff_forall_walkSubgroup (p : PMF G) (ξ : Ĝ) :
    ξ ∈ omegaSubgroup p ↔ ∀ y ∈ walkSubgroup p, charEval ξ y = 1 := by
  refine ⟨fun hξ ↦ ?_, fun hall ↦ ?_⟩
  · let K : AddSubgroup G :=
      { carrier := {y : G | charEval ξ y = 1}, zero_mem' := charEval_zero ξ
        add_mem' := fun ha hb ↦ by rw [Set.mem_ofPred_eq, charEval_add, ha, hb, mul_one]
        neg_mem' := fun ha ↦ by rw [Set.mem_ofPred_eq, charEval_neg, ha, star_one] }
    exact fun y hy ↦ ((walkSubgroup_def p ▸ AddSubgroup.closure_le K).mpr <| by
      rintro _ ⟨x, hx, y, hy, rfl⟩; change charEval ξ (x - y) = 1
      rw [charEval_sub, ← fourierTransform_eq_charEval_of_mem_omegaSubgroup hξ hx,
        ← fourierTransform_eq_charEval_of_mem_omegaSubgroup hξ hy, Complex.star_def,
        Complex.mul_conj', (mem_omegaSubgroup p ξ).mp hξ]; norm_num) hy
  · obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    rw [mem_omegaSubgroup, fourierTransform_eq_of_forall_support fun x hx ↦ by
      rw [show charEval ξ x = charEval ξ ((x - x₀) + x₀) by rw [sub_add_cancel], charEval_add,
        hall (x - x₀) (sub_mem_walkSubgroup hx hx₀), one_mul], norm_charEval]
private instance instDiscreteTopologyQuotient [DiscreteTopology G] (H : AddSubgroup G) :
    DiscreteTopology (G ⧸ H) :=
  discreteTopology_iff_forall_isOpen.mpr fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.mp (isOpen_discrete _)
omit [TopologicalSpace G] in
private instance instAddGroupFGQuotient [AddGroup.FG G] (H : AddSubgroup G) :
    AddGroup.FG (G ⧸ H) := AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective H)
private lemma dualMap_quotient_mem_omegaSubgroup [DiscreteTopology G] (p : PMF G)
    (ζ : PontryaginDual (Multiplicative (G ⧸ walkSubgroup p))) :
    dualMap (QuotientAddGroup.mk' (walkSubgroup p)) ζ ∈ omegaSubgroup p :=
  (mem_omegaSubgroup_iff_forall_walkSubgroup p _).mpr fun y hy ↦ by
    have hy0 : QuotientAddGroup.mk' (walkSubgroup p) y = 0 := by
      simpa using (QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [charEval_dualMap, hy0, charEval_zero]
/-- On a finitely-generated discrete abelian group, `x \in G_p` iff every `\xi \in \Omega(p)`
evaluates to `1` at `x`. -/
theorem mem_walkSubgroup_iff_forall_omegaSubgroup [AddGroup.FG G] [DiscreteTopology G]
    (p : PMF G) (x : G) : x ∈ walkSubgroup p ↔ ∀ ξ ∈ omegaSubgroup p, charEval ξ x = 1 := by
  refine ⟨fun hx ξ hξ ↦ (mem_omegaSubgroup_iff_forall_walkSubgroup p ξ).mp hξ x hx, fun hall ↦ ?_⟩
  by_contra hx
  have hπx : QuotientAddGroup.mk' (walkSubgroup p) x ≠ 0 := fun h0 ↦
    hx ((QuotientAddGroup.eq_zero_iff x).mp (by simpa using h0))
  obtain ⟨ζ, hζ⟩ := exists_pontryaginDual_ne_one_of_ne_zero hπx
  have h1 := hall _ (dualMap_quotient_mem_omegaSubgroup p ζ)
  rw [charEval_dualMap, charEval_def] at h1; exact hζ (Subtype.ext h1)
/-- Annihilator identity `G_p = \Omega(p)^\dagger`. -/
theorem walkSubgroup_eq_omegaAnnihilator [AddGroup.FG G] [DiscreteTopology G] (p : PMF G) :
    (walkSubgroup p : Set G) = {x : G | ∀ ξ ∈ omegaSubgroup p, charEval ξ x = 1} :=
  Set.ext (mem_walkSubgroup_iff_forall_omegaSubgroup p)
/-- Canonical topological group isomorphism `\widehat{G / G_p} \simeq_{t*} \Omega(p)`. -/
def quotientDualEquivOmega [DiscreteTopology G] (p : PMF G) :
    PontryaginDual (Multiplicative (G ⧸ walkSubgroup p)) ≃ₜ* omegaSubgroup p := by
  let π : G →+ G ⧸ walkSubgroup p := QuotientAddGroup.mk' (walkSubgroup p)
  let liftChar (ξ : omegaSubgroup p) : G ⧸ walkSubgroup p →+ Additive Circle :=
    QuotientAddGroup.lift (walkSubgroup p)
      { toFun := fun g ↦ Additive.ofMul (ξ.1 (ofAdd g)), map_zero' := by simp
        map_add' := fun a b ↦ by simp [ofAdd_add, map_mul, ← ofMul_mul] } fun y hy ↦ by
      have h1 := (mem_omegaSubgroup_iff_forall_walkSubgroup p ξ.1).mp ξ.2 y hy
      rw [charEval_def] at h1
      have h1x : ξ.1 (ofAdd y) = (1 : Circle) := Subtype.ext h1
      change (Additive.ofMul (ξ.1 (ofAdd y)) : Additive Circle) = 0; simp [h1x]
  let invFun : omegaSubgroup p → PontryaginDual (Multiplicative (G ⧸ walkSubgroup p)) := fun ξ ↦
    { toFun := fun q ↦ Additive.toMul (liftChar ξ q.toAdd), map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul, map_add]
      continuous_toFun := continuous_of_discreteTopology }
  let e : PontryaginDual (Multiplicative (G ⧸ walkSubgroup p)) ≃ omegaSubgroup p :=
    { toFun := fun ζ ↦ ⟨dualMap π ζ, dualMap_quotient_mem_omegaSubgroup p ζ⟩, invFun := invFun
      left_inv := fun ζ ↦ PontryaginDual.ext fun q ↦ by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) q.toAdd
        rw [← ofAdd_toAdd q, ← hx]
        change Additive.toMul (liftChar ⟨dualMap π ζ, _⟩ (QuotientAddGroup.mk' _ x)) = _
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]; exact dualMap_apply π ζ x
      right_inv := fun ξ ↦ Subtype.ext <| PontryaginDual.ext fun g ↦ by
        rw [← ofAdd_toAdd g]; exact dualMap_apply π (invFun ξ) g.toAdd }
  exact { ((dualMap π).continuous.subtype_mk _).homeoOfEquivCompactToT2 (f := e) with
    map_mul' := fun ζ₁ ζ₂ ↦ Subtype.ext (map_mul (dualMap π) ζ₁ ζ₂) }
@[simp] theorem coe_quotientDualEquivOmega_apply [DiscreteTopology G] (p : PMF G)
    (ζ : PontryaginDual (Multiplicative (G ⧸ walkSubgroup p))) :
    (quotientDualEquivOmega p ζ : Ĝ) =
      dualMap (QuotientAddGroup.mk' (walkSubgroup p)) ζ := by rfl
private lemma not_finite_circle : ¬ Finite Circle := fun _ ↦ by
  let M : ℕ := Nat.card Circle + 1; have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have h := Nat.card_le_card_of_injective (ZMod.toCircle : ZMod M → Circle) ZMod.injective_toCircle
  simp [M] at h
/-- On a finitely-generated discrete abelian group, `\Omega(p)` is finite iff `G / G_p` is
finite. -/
theorem finite_omegaSubgroup_iff_finite_quotient [AddGroup.FG G] [DiscreteTopology G]
    (p : PMF G) : Finite (omegaSubgroup p) ↔ Finite (G ⧸ walkSubgroup p) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : Finite (PontryaginDual (Multiplicative (G ⧸ walkSubgroup p))) :=
      Finite.of_equiv _ (quotientDualEquivOmega p).toEquiv.symm
    refine (finrank_int_eq_zero_iff_finite (G ⧸ walkSubgroup p)).mp ?_; by_contra hr_ne
    obtain ⟨e⟩ := exists_torsion_prod_free_equiv (G ⧸ walkSubgroup p)
    let i₀ : Fin (Module.finrank ℤ (G ⧸ walkSubgroup p)) := ⟨0, Nat.pos_of_ne_zero hr_ne⟩
    let φ : G ⧸ walkSubgroup p →+ ℤ := ⟨⟨fun q ↦ (e q).2 i₀, by simp⟩, fun _ _ ↦ by simp⟩
    have hinj : Function.Injective (dualMap φ) := fun _ _ h ↦ PontryaginDual.ext fun m ↦ by
      simpa [dualMap_apply, φ] using
        congrArg (fun ξ ↦ ξ (ofAdd (e.symm (0, Pi.single i₀ m.toAdd)))) h
    have : Finite (PontryaginDual (Multiplicative ℤ)) := Finite.of_injective _ hinj
    exact not_finite_circle (Finite.of_equiv _ TauCeti.circleEquivPontryaginDualInt.toEquiv.symm)
  · have : CompactSpace (Multiplicative (G ⧸ walkSubgroup p)) := Finite.compactSpace
    exact Finite.of_equiv _ (quotientDualEquivOmega p).toEquiv
/-- When `G / G_p` is finite, `|\Omega(p)| = |G / G_p|`. -/
theorem card_omegaSubgroup_eq_quotient_card [DiscreteTopology G] (p : PMF G)
    [Finite (G ⧸ walkSubgroup p)] :
    Nat.card (omegaSubgroup p) = Nat.card (G ⧸ walkSubgroup p) :=
  (Nat.card_congr (quotientDualEquivOmega p).toEquiv.symm).trans
    (card_pontryaginDual_eq (G ⧸ walkSubgroup p))
end AnnihilatorDuality

/-! ### Dance Function, Canonical Haar Measure, Props 2.3, 2.4 & 4.10 -/
section DanceFunction
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Complex-valued dance integral `\int_{\Omega(p)} \widehat{p}(\xi)^n \chi_\xi(-x)\,d\omega`. -/
def danceFnComplexWith (p : PMF G) (ω : Measure (omegaSubgroup p)) (n : ℕ) (x : G) : ℂ :=
  ∫ ξ : omegaSubgroup p, fourierTransform p ξ.1 ^ n * charEval ξ.1 (-x) ∂ω
@[simp] theorem danceFnComplexWith_apply (p : PMF G) (ω : Measure (omegaSubgroup p)) (n : ℕ)
    (x : G) : danceFnComplexWith p ω n x =
      ∫ ξ : omegaSubgroup p, fourierTransform p ξ.1 ^ n * charEval ξ.1 (-x) ∂ω := by rfl
/-- Real-valued dance function `\Theta_p(n, x)` with respect to `\omega` on `\Omega(p)`. -/
def danceFnWith (p : PMF G) (ω : Measure (omegaSubgroup p)) (n : ℕ) (x : G) : ℝ :=
  (danceFnComplexWith p ω n x).re
@[simp] theorem danceFnWith_apply (p : PMF G) (ω : Measure (omegaSubgroup p)) (n : ℕ) (x : G) :
    danceFnWith p ω n x = (danceFnComplexWith p ω n x).re := by rfl
/-- Step-shift identity `\Theta_p(n, x) = \Theta_p(0, x - n x_0)` (complex form). -/
theorem danceFnComplexWith_eq_zero_step {p : PMF G} (ω : Measure (omegaSubgroup p)) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) :
    danceFnComplexWith p ω n x = danceFnComplexWith p ω 0 (x - n • x₀) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
  rw [pow_zero, one_mul, fourierTransform_eq_charEval_of_mem_omegaSubgroup ξ.2 hx₀,
    ← charEval_nsmul, ← charEval_add, show n • x₀ + -x = -(x - n • x₀) by abel]
/-- Step-shift identity `\Theta_p(n, x) = \Theta_p(0, x - n x_0)` for `x₀ ∈ p.support`. -/
theorem danceFnWith_eq_zero_step {p : PMF G} (ω : Measure (omegaSubgroup p)) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) :
    danceFnWith p ω n x = danceFnWith p ω 0 (x - n • x₀) :=
  congrArg Complex.re (danceFnComplexWith_eq_zero_step ω hx₀ n x)
/-- For finite nonzero `\omega` on `\Omega(p)`, `\mathrm{supp}(p^{(n)}) \subseteq
\mathrm{supp}(\Theta_p(n, \cdot))`. -/
theorem support_convPow_subset_support_danceFnWith (p : PMF G) (ω : Measure (omegaSubgroup p))
    [IsFiniteMeasure ω] [NeZero ω] (n : ℕ) :
    (convPow p n).support ⊆ Function.support (danceFnWith p ω n) := by
  induction n with
  | zero =>
    intro x hx; rw [show x = 0 by simpa [convPow_zero] using hx, Function.mem_support,
      danceFnWith_apply, danceFnComplexWith_apply]
    simp only [pow_zero, neg_zero, charEval_zero, mul_one, integral_const, Complex.real_smul,
      Complex.ofReal_re, Measure.real_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨NeZero.ne (ω Set.univ), measure_ne_top ω Set.univ⟩
  | succ n ih =>
    intro x hx; rw [convPow_succ, support_conv] at hx
    obtain ⟨z, hz, y, hy, rfl⟩ := Set.mem_add.mp hx
    have hshift : danceFnWith p ω (n + 1) (z + y) = danceFnWith p ω n z := congrArg Complex.re <| by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
      rw [pow_succ, fourierTransform_eq_charEval_of_mem_omegaSubgroup ξ.2 hy, mul_assoc,
        ← charEval_add, show y + -(z + y) = -z by abel]
    rw [Function.mem_support, hshift]; exact ih hz
/-- If `danceFnWith p ω n x = 0` for finite nonzero `\omega`, then `convPow p n x = 0`. -/
theorem convPow_eq_zero_of_danceFnWith_eq_zero {p : PMF G} {ω : Measure (omegaSubgroup p)}
    [IsFiniteMeasure ω] [NeZero ω] {n : ℕ} {x : G} (h0 : danceFnWith p ω n x = 0) :
    convPow p n x = 0 :=
  by_contra fun hne ↦ support_convPow_subset_support_danceFnWith p ω n
    ((convPow p n).mem_support_iff x |>.mpr hne) h0

variable [DiscreteTopology G]
private lemma danceFnComplexWith_zero_eq_indicator [AddGroup.FG G] (p : PMF G)
    (ω : Measure (omegaSubgroup p)) [ω.IsMulLeftInvariant] (x : G) :
    danceFnComplexWith p ω 0 x =
      (walkSubgroup p : Set G).indicator (fun _ ↦ (ω.real Set.univ : ℂ)) x := by
  rw [danceFnComplexWith_apply]; simp only [pow_zero, one_mul]
  by_cases hx : x ∈ walkSubgroup p
  · rw [Set.indicator_of_mem hx]
    have h1 : ∀ ξ : omegaSubgroup p, charEval ξ.1 (-x) = 1 := fun ξ ↦ by
      rw [charEval_neg, (mem_walkSubgroup_iff_forall_omegaSubgroup p x).mp hx ξ.1 ξ.2, star_one]
    simp_rw [h1, integral_const, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hx]
    have hnot := (mem_walkSubgroup_iff_forall_omegaSubgroup p x).not.mp hx
    push Not at hnot; obtain ⟨ξ₀, hξ₀, hne1⟩ := hnot
    let I : ℂ := ∫ ξ : omegaSubgroup p, charEval ξ.1 (-x) ∂ω
    have hmul_int : ∀ ξ : omegaSubgroup p,
        charEval (ξ₀ * ξ.1) (-x) = charEval ξ₀ (-x) * charEval ξ.1 (-x) :=
      fun ξ ↦ charEval_mul ξ₀ ξ.1 (-x)
    have hshift : I = charEval ξ₀ (-x) * I :=
      (MeasureTheory.integral_mul_left_eq_self (μ := ω)
        (fun ξ : omegaSubgroup p ↦ charEval ξ.1 (-x)) ⟨ξ₀, hξ₀⟩).symm.trans <|
        (integral_congr_ae (Filter.Eventually.of_forall hmul_int)).trans (integral_const_mul _ _)
    exact (mul_eq_zero.mp (by linear_combination hshift.symm : (charEval ξ₀ (-x) - 1) * I = 0))
      |>.resolve_left (sub_ne_zero.mpr fun hs ↦
        hne1 (by simpa [charEval_neg] using congrArg star hs))
/-- Complex coset-indicator identity `\Theta_p(n, x) = \omega(\Omega(p))
\mathbf{1}_{G_p}(x - n x_0)`. -/
theorem danceFnComplexWith_eq_indicator [AddGroup.FG G] {p : PMF G}
    (ω : Measure (omegaSubgroup p)) [ω.IsMulLeftInvariant] {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) : danceFnComplexWith p ω n x =
      (walkSubgroup p : Set G).indicator (fun _ ↦ (ω.real Set.univ : ℂ)) (x - n • x₀) := by
  rw [danceFnComplexWith_eq_zero_step ω hx₀, danceFnComplexWith_zero_eq_indicator]
/-- For any left-invariant measure `\omega` on `\Omega(p)`, `danceFnComplexWith` is real. -/
theorem ofReal_danceFnWith [AddGroup.FG G] (p : PMF G) (ω : Measure (omegaSubgroup p))
    [ω.IsMulLeftInvariant] (n : ℕ) (x : G) :
    (danceFnWith p ω n x : ℂ) = danceFnComplexWith p ω n x := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  rw [danceFnWith_apply, danceFnComplexWith_eq_indicator ω hx₀]
  by_cases h : x - n • x₀ ∈ walkSubgroup p <;> simp [h]
/-- Coset-indicator identity `\Theta_p(n, x) = \omega(\Omega(p)) \mathbf{1}_{G_p}(x - n x_0)`. -/
theorem danceFnWith_eq_indicator [AddGroup.FG G] {p : PMF G} (ω : Measure (omegaSubgroup p))
    [ω.IsMulLeftInvariant] {x₀ : G} (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) :
    danceFnWith p ω n x =
      (walkSubgroup p : Set G).indicator (fun _ ↦ ω.real Set.univ) (x - n • x₀) := by
  rw [danceFnWith_apply, danceFnComplexWith_eq_indicator ω hx₀]
  by_cases h : x - n • x₀ ∈ walkSubgroup p <;> simp [h]
/-- Canonical Haar measure `\omega_p = |\mathrm{Tor}(G / G_p)| \cdot \mu_{\mathrm{prob}}` on
`\Omega(p)`. -/
def canonicalOmegaMeasure (p : PMF G) : Measure (omegaSubgroup p) :=
  (Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) : ℝ≥0∞) •
    TauCeti.haarProb (omegaSubgroup p)
/-- Canonically normalized dance function `\Theta_p(n, x)`. -/
def danceFn (p : PMF G) (n : ℕ) (x : G) : ℝ :=
  danceFnWith p (canonicalOmegaMeasure p) n x
/-- Step-shift identity `\Theta_p(n, x) = \Theta_p(0, x - n x_0)` for `danceFn`. -/
theorem danceFn_eq_zero_step {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support) (n : ℕ)
    (x : G) : danceFn p n x = danceFn p 0 (x - n • x₀) :=
  danceFnWith_eq_zero_step (canonicalOmegaMeasure p) hx₀ n x

/-- `canonicalOmegaMeasure p` is a finite measure on `\Omega(p)`. -/
scoped instance instIsFiniteMeasureCanonicalOmegaMeasure (p : PMF G) :
    IsFiniteMeasure (canonicalOmegaMeasure p) := ⟨by simp [canonicalOmegaMeasure]⟩
@[simp] theorem canonicalOmegaMeasure_univ (p : PMF G) :
    canonicalOmegaMeasure p Set.univ =
      Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by simp [canonicalOmegaMeasure]
@[simp] theorem canonicalOmegaMeasure_real_univ (p : PMF G) :
    (canonicalOmegaMeasure p).real Set.univ =
      Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by simp [Measure.real]

variable [AddGroup.FG G]
omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma card_torsion_quotient_pos (p : PMF G) :
    0 < Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
  have := finite_torsion_of_fg (G ⧸ walkSubgroup p); exact Nat.card_pos
/-- `canonicalOmegaMeasure p` is a Haar measure on `\Omega(p)`. -/
scoped instance instIsHaarMeasureCanonicalOmegaMeasure (p : PMF G) :
    (canonicalOmegaMeasure p).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul (TauCeti.haarProb (omegaSubgroup p))
    (Nat.cast_ne_zero.mpr (card_torsion_quotient_pos p).ne') (ENNReal.natCast_ne_top _)
/-- `canonicalOmegaMeasure p` is nonzero. -/
scoped instance instNeZeroCanonicalOmegaMeasure (p : PMF G) : NeZero (canonicalOmegaMeasure p) :=
  ⟨fun h0 ↦ (card_torsion_quotient_pos p).ne' <| Nat.cast_eq_zero.mp <|
    canonicalOmegaMeasure_univ p ▸ Measure.measure_univ_eq_zero.mpr h0⟩
@[simp] theorem ofReal_danceFn (p : PMF G) (n : ℕ) (x : G) :
    (danceFn p n x : ℂ) = danceFnComplexWith p (canonicalOmegaMeasure p) n x :=
  ofReal_danceFnWith p (canonicalOmegaMeasure p) n x
/-- Indicator representation
`\Theta_p(n, x) = |\mathrm{Tor}(G / G_p)| \mathbf{1}_{G_p}(x - n x_0)`. -/
theorem danceFn_eq_indicator {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) :
    danceFn p n x = (walkSubgroup p : Set G).indicator
      (fun _ ↦ (Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) : ℝ)) (x - n • x₀) := by
  rw [danceFn, danceFnWith_eq_indicator (canonicalOmegaMeasure p) hx₀,
    canonicalOmegaMeasure_real_univ]
@[simp] theorem danceFn_zero_zero (p : PMF G) :
    danceFn p 0 0 = Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  rw [danceFn_eq_indicator hx₀, zero_smul, sub_zero, Set.indicator_of_mem (zero_mem _)]
/-- Support containment `\mathrm{supp}(p^{(n)}) \subseteq \mathrm{supp}(\Theta_p(n, \cdot))`. -/
theorem support_convPow_subset_support_danceFn (p : PMF G) (n : ℕ) :
    (convPow p n).support ⊆ Function.support (danceFn p n) :=
  support_convPow_subset_support_danceFnWith p (canonicalOmegaMeasure p) n
/-- If `danceFn p n x = 0`, then `convPow p n x = 0`. -/
theorem convPow_eq_zero_of_danceFn_eq_zero {p : PMF G} {n : ℕ} {x : G} (h0 : danceFn p n x = 0) :
    convPow p n x = 0 := convPow_eq_zero_of_danceFnWith_eq_zero h0
/-- The dance function `danceFn` is everywhere non-negative. -/
theorem danceFn_nonneg (p : PMF G) (n : ℕ) (x : G) : 0 ≤ danceFn p n x := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; rw [danceFn_eq_indicator hx₀]
  by_cases h : x - n • x₀ ∈ walkSubgroup p <;> simp [h]
/-- The dance function `danceFn` is bounded above by `|\mathrm{Tor}(G / G_p)|`. -/
theorem danceFn_le_card_torsion_quotient (p : PMF G) (n : ℕ) (x : G) :
    danceFn p n x ≤ Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; rw [danceFn_eq_indicator hx₀]
  by_cases h : x - n • x₀ ∈ walkSubgroup p <;> simp [h]
private lemma card_torsion_eq_card_of_finite (Q : Type*) [AddCommGroup Q] [Finite Q] :
    Nat.card (AddCommGroup.torsion Q) = Nat.card Q := by
  rw [show AddCommGroup.torsion Q = ⊤ from eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
private lemma discreteTopology_of_finite_t1 {α : Type*} [TopologicalSpace α] [T1Space α]
    [Finite α] : DiscreteTopology α :=
  discreteTopology_iff_forall_isOpen.mpr fun s ↦ isClosed_compl_iff.mp sᶜ.toFinite.isClosed
/-- Whenever `\Omega(p)` is finite, `canonicalOmegaMeasure p` equals counting measure. -/
theorem canonicalOmegaMeasure_eq_count_of_finite (p : PMF G) [Finite (omegaSubgroup p)] :
    canonicalOmegaMeasure p = Measure.count := by
  have : Finite (G ⧸ walkSubgroup p) := (finite_omegaSubgroup_iff_finite_quotient p).mp ‹_›
  have : DiscreteTopology (omegaSubgroup p) := discreteTopology_of_finite_t1
  rw [canonicalOmegaMeasure, card_torsion_eq_card_of_finite (G ⧸ walkSubgroup p),
    ← card_omegaSubgroup_eq_quotient_card p, TauCeti.haarProb_eq_smul_count (omegaSubgroup p),
    smul_smul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.card_pos).ne')
      (ENNReal.natCast_ne_top _), one_smul]
/-- Finite-`\Omega(p)` sum formula `\Theta_p(n, x) = \sum_{\xi \in \Omega(p)}
\widehat{p}(\xi)^n \chi_\xi(-x)` using `Fintype`. -/
theorem ofReal_danceFn_eq_sum (p : PMF G) [Fintype (omegaSubgroup p)] (n : ℕ) (x : G) :
    (danceFn p n x : ℂ) =
      ∑ ξ : omegaSubgroup p, fourierTransform p ξ.1 ^ n * charEval ξ.1 (-x) := by
  have : Finite (G ⧸ walkSubgroup p) :=
    (finite_omegaSubgroup_iff_finite_quotient p).mp (Finite.of_fintype _)
  have : DiscreteTopology (omegaSubgroup p) := discreteTopology_of_finite_t1
  rw [ofReal_danceFn, danceFnComplexWith_apply, canonicalOmegaMeasure, integral_smul_measure,
    TauCeti.integral_haarProb_eq_inv_mul_sum (omegaSubgroup p),
    card_torsion_eq_card_of_finite (G ⧸ walkSubgroup p), ← card_omegaSubgroup_eq_quotient_card p,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos).ne'), one_mul]
/-- Finite-`\Omega(p)` series evaluation assuming only `[Finite (omegaSubgroup p)]`. -/
theorem ofReal_danceFn_eq_tsum_of_finite (p : PMF G) [Finite (omegaSubgroup p)] (n : ℕ) (x : G) :
    (danceFn p n x : ℂ) =
      ∑' ξ : omegaSubgroup p, fourierTransform p ξ.1 ^ n * charEval ξ.1 (-x) := by
  cases nonempty_fintype (omegaSubgroup p); rw [tsum_fintype, ofReal_danceFn_eq_sum]
end DanceFunction

/-! ### Finite Group LLTs -/
section FiniteGroupLLT
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
local notation "Ĝ" => PontryaginDual (Multiplicative G)

/-- Spectral radius `\rho = \max \{|\widehat{p}(\xi)| : \xi \in \widehat{G} \setminus \Omega(p)\}`
(equal to `0` when `\Omega(p) = \widehat{G}`). -/
def finiteSpectralRadius (p : PMF G) : ℝ :=
  sSup ((fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖) '' (omegaSubgroup p : Set Ĝ)ᶜ)
theorem finiteSpectralRadius_def (p : PMF G) :
    finiteSpectralRadius p =
      sSup ((fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖) '' (omegaSubgroup p : Set Ĝ)ᶜ) := by rfl
variable [Finite G] [DiscreteTopology G]
omit [TopologicalSpace G] [DiscreteTopology G] in
private instance instAddGroupFGOfFinite : AddGroup.FG G :=
  AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
omit [DiscreteTopology G] in
private instance instCompactSpaceOfFinite : CompactSpace (Multiplicative G) := Finite.compactSpace
/-- `finiteSpectralRadius p` is non-negative. -/
theorem finiteSpectralRadius_nonneg (p : PMF G) : 0 ≤ finiteSpectralRadius p := by
  rcases Set.eq_empty_or_nonempty ((omegaSubgroup p : Set Ĝ)ᶜ) with hemp | ⟨ξ, hξ⟩
  · simp [finiteSpectralRadius, hemp]
  · exact (norm_nonneg _).trans (le_csSup (Set.toFinite _).bddAbove ⟨ξ, hξ, rfl⟩)
/-- `finiteSpectralRadius p` is strictly less than `1`. -/
theorem finiteSpectralRadius_lt_one (p : PMF G) : finiteSpectralRadius p < 1 := by
  rcases Set.eq_empty_or_nonempty ((omegaSubgroup p : Set Ĝ)ᶜ) with hemp | hne
  · simp [finiteSpectralRadius, hemp]
  · obtain ⟨ξ, hξ, hsup⟩ :=
      (hne.image (fun ξ : Ĝ ↦ ‖fourierTransform p ξ‖)).csSup_mem (Set.toFinite _)
    exact (show finiteSpectralRadius p = _ from rfl).trans_lt
      (hsup.symm.trans_lt (lt_of_le_of_ne (norm_fourierTransform_le_one p ξ) hξ))
/-- Every `\xi \notin \Omega(p)` satisfies `‖fourierTransform p ξ‖ ≤ finiteSpectralRadius p`. -/
theorem norm_fourierTransform_le_finiteSpectralRadius_of_notMem (p : PMF G) {ξ : Ĝ}
    (hξ : ξ ∉ omegaSubgroup p) : ‖fourierTransform p ξ‖ ≤ finiteSpectralRadius p :=
  le_csSup (Set.toFinite _).bddAbove ⟨ξ, hξ, rfl⟩
/-- Quantitative finite-group LLT bound `|p^{(n)}(x) - \Theta_p(n, x) / |G|| \le \rho^n`. -/
theorem convPow_sub_danceFn_div_card_le (p : PMF G) (n : ℕ) (x : G) :
    |(convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ)| ≤ finiteSpectralRadius p ^ n := by
  classical
  let f : Ĝ → ℂ := fun ξ ↦ fourierTransform p ξ ^ n * charEval ξ (-x)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ omegaSubgroup p) f).symm
  have homega : ∑ ξ ∈ Finset.univ.filter (· ∈ omegaSubgroup p), f ξ = (danceFn p n x : ℂ) :=
    (Finset.sum_subtype _ (fun ξ ↦ Finset.mem_filter_univ ξ) f).trans
      (ofReal_danceFn_eq_sum p n x).symm
  have hdiff : (((convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ) : ℝ) : ℂ) =
      (Nat.card G : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.filter (· ∉ omegaSubgroup p), f ξ := by
    push_cast; rw [convPow_toReal_eq_sum_pontryaginDual p n x, hsplit, homega, mul_add,
      div_eq_inv_mul, add_sub_cancel_left]
  have hcardG : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  let s := Finset.univ.filter fun ξ : Ĝ ↦ ξ ∉ omegaSubgroup p
  have hpt (ξ : Ĝ) (hξ : ξ ∈ s) : ‖f ξ‖ ≤ finiteSpectralRadius p ^ n := by
    dsimp [f]; rw [norm_mul, norm_pow, norm_charEval, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_fourierTransform_le_finiteSpectralRadius_of_notMem p (Finset.mem_filter.mp hξ).2) n
  have hsum_le : ‖∑ ξ ∈ s, f ξ‖ ≤ (s.card : ℝ) * finiteSpectralRadius p ^ n :=
    (norm_sum_le s f).trans
      ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hscard : (s.card : ℝ) ≤ Nat.card G := by
    have hle : s.card ≤ Nat.card Ĝ :=
      (Nat.card_eq_fintype_card (α := Ĝ)).symm ▸ Finset.card_le_univ s
    rw [card_pontryaginDual_eq G] at hle; exact_mod_cast hle
  calc (Nat.card G : ℝ)⁻¹ * ‖∑ ξ ∈ s, f ξ‖
      ≤ (Nat.card G : ℝ)⁻¹ * ((Nat.card G : ℝ) * finiteSpectralRadius p ^ n) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_right hscard
          (pow_nonneg (finiteSpectralRadius_nonneg p) n))) (inv_nonneg.mpr hcardG.le)
    _ = finiteSpectralRadius p ^ n := inv_mul_cancel_left₀ hcardG.ne' _
/-- Uniform exponential LLT `p^{(n)}(x) = \Theta_p(n, x) / |G| + O(\rho^n)` with `0 ≤ ρ < 1`. -/
theorem exists_lt_one_convPow_approx_danceFn (p : PMF G) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : G),
      |(convPow p n x).toReal - danceFn p n x / (Nat.card G : ℝ)| ≤ C * ρ ^ n :=
  ⟨finiteSpectralRadius p, finiteSpectralRadius_nonneg p, finiteSpectralRadius_lt_one p,
    1, zero_le_one, fun n x ↦ by simpa using convPow_sub_danceFn_div_card_le p n x⟩
/-- Order-factorization identity `|\Omega(p)| \cdot |G_p| = |G|` on a finite abelian group. -/
theorem card_omegaSubgroup_mul_card_walkSubgroup (p : PMF G) :
    Nat.card (omegaSubgroup p) * Nat.card (walkSubgroup p) = Nat.card G := by
  rw [card_omegaSubgroup_eq_quotient_card p,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (walkSubgroup p)]
/-- Quantitative coset-indicator LLT bound
`|p^{(n)}(x) - \mathbf{1}_{G_p}(x - n x_0) / |G_p|| \le \rho^n`. -/
theorem convPow_sub_indicator_div_card_walkSubgroup_le {p : PMF G} {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (n : ℕ) (x : G) :
    |(convPow p n x).toReal - (walkSubgroup p : Set G).indicator (fun _ ↦ (1 : ℝ)) (x - n • x₀) /
      (Nat.card (walkSubgroup p) : ℝ)| ≤ finiteSpectralRadius p ^ n := by
  have heq : danceFn p n x / (Nat.card G : ℝ) =
      (walkSubgroup p : Set G).indicator (fun _ ↦ (1 : ℝ)) (x - n • x₀) /
        (Nat.card (walkSubgroup p) : ℝ) := by
    rw [danceFn_eq_indicator hx₀, card_torsion_eq_card_of_finite (G ⧸ walkSubgroup p),
      ← card_omegaSubgroup_eq_quotient_card p]
    have hmul : (Nat.card G : ℝ) =
        (Nat.card (omegaSubgroup p) : ℝ) * (Nat.card (walkSubgroup p) : ℝ) := by
      exact_mod_cast (card_omegaSubgroup_mul_card_walkSubgroup p).symm
    have hpos : (Nat.card (omegaSubgroup p) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := omegaSubgroup p)).ne'
    by_cases h : x - n • x₀ ∈ walkSubgroup p
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hmul]; field_simp [hpos]
    · simp [h]
  rw [← heq]; exact convPow_sub_danceFn_div_card_le p n x
/-- Uniform `O(\rho^n)` coset-indicator LLT on a finite abelian group. -/
theorem exists_lt_one_convPow_approx_indicator (p : PMF G) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {x₀ : G}, x₀ ∈ p.support → ∀ (n : ℕ) (x : G),
      |(convPow p n x).toReal - (walkSubgroup p : Set G).indicator (fun _ ↦ (1 : ℝ)) (x - n • x₀) /
        (Nat.card (walkSubgroup p) : ℝ)| ≤ C * ρ ^ n :=
  ⟨finiteSpectralRadius p, finiteSpectralRadius_nonneg p, finiteSpectralRadius_lt_one p,
    1, zero_le_one, fun hx₀ n x ↦ by
      simpa using convPow_sub_indicator_div_card_walkSubgroup_le hx₀ n x⟩
end FiniteGroupLLT

/-! ### Irreducible & Periodic Walks (`\label{prop:AperAndIrreduc}`–`\label{cor:ThetaAverage}`) -/
section IrreduciblePeriodic
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- If `p` is irreducible and aperiodic, then `\Omega(p)` is trivial. -/
theorem omegaSubgroup_eq_bot_of_isIrreducible_of_isAperiodic {p : PMF G}
    (hirr : IsIrreducible p) (hap : IsAperiodic p) : omegaSubgroup p = ⊥ := by
  rw [eq_bot_iff]; intro ξ hξ; rw [Subgroup.mem_bot]; refine PontryaginDual.ext fun g ↦ ?_
  obtain ⟨n, _, h0, hx⟩ := exists_pos_convPow_zero_and_apply hirr hap g.toAdd
  have hξn : ξ ∈ omegaSubgroup (convPow p n) := by
    rw [mem_omegaSubgroup, fourierTransform_convPow, norm_pow, (mem_omegaSubgroup p ξ).mp hξ,
      one_pow]
  have heq : charEval ξ g.toAdd = 1 := by
    rw [← fourierTransform_eq_charEval_of_mem_omegaSubgroup hξn
        ((convPow p n).mem_support_iff _ |>.mpr hx.ne'),
      fourierTransform_eq_one_of_zero_mem_support
        ((convPow p n).mem_support_iff 0 |>.mpr h0.ne') hξn]
  rw [charEval_def] at heq; rw [← ofAdd_toAdd g]; exact Subtype.ext heq
/-- Periodic class `C_k = \{y \in G : \exists n \in \mathbb{N},\, p^{(n s + k)}(y) > 0\}`. -/
def periodicClass {H : Type*} [AddCommGroup H] (p : PMF H) (k : ℕ) : Set H :=
  {y : H | ∃ n : ℕ, 0 < convPow p (n * walkPeriod p + k) y}
@[simp, grind =] theorem mem_periodicClass {H : Type*} [AddCommGroup H] (p : PMF H) (k : ℕ)
    (y : H) : y ∈ periodicClass p k ↔ ∃ n : ℕ, 0 < convPow p (n * walkPeriod p + k) y := by rfl
private lemma convPow_nsmul_pos_of_mem_support {H : Type*} [AddCommGroup H] {p : PMF H} {x₀ : H}
    (hx₀ : x₀ ∈ p.support) (k : ℕ) : 0 < convPow p k (k • x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx1 : 0 < convPow p 1 x₀ := by simpa [pos_iff_ne_zero] using (p.mem_support_iff x₀).mp hx₀
    rw [succ_nsmul]; exact (ENNReal.mul_pos ih.ne' hx1.ne').trans_le (mul_le_convPow_add p k 1 _ _)

variable [AddGroup.FG G] [DiscreteTopology G]
/-- If `p` is irreducible and aperiodic, then `walkSubgroup p = ⊤`. -/
theorem walkSubgroup_eq_top_of_isIrreducible_of_isAperiodic {p : PMF G}
    (hirr : IsIrreducible p) (hap : IsAperiodic p) : walkSubgroup p = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [mem_walkSubgroup_iff_forall_omegaSubgroup,
    omegaSubgroup_eq_bot_of_isIrreducible_of_isAperiodic hirr hap]
  rintro _ rfl; exact charEval_one x
/-- If `p` is irreducible and aperiodic, then `danceFn p n x = 1` for all `n` and `x`. -/
theorem danceFn_eq_one_of_isIrreducible_of_isAperiodic {p : PMF G}
    (hirr : IsIrreducible p) (hap : IsAperiodic p) (n : ℕ) (x : G) : danceFn p n x = 1 := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have htop := walkSubgroup_eq_top_of_isIrreducible_of_isAperiodic hirr hap
  have : Subsingleton (G ⧸ walkSubgroup p) := ⟨fun a b ↦ by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) a
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) b
    exact QuotientAddGroup.eq.mpr (by simp [htop])⟩
  rw [danceFn_eq_indicator hx₀, Nat.card_unique,
    Set.indicator_of_mem (htop ▸ AddSubgroup.mem_top _), Nat.cast_one]
private lemma sub_nsmul_mem_walkSubgroup_of_convPow_pos {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support)
    {m : ℕ} {y : G} (hy : 0 < convPow p m y) : y - m • x₀ ∈ walkSubgroup p := by
  have hne := Function.mem_support.mp (support_convPow_subset_support_danceFn p m
    ((convPow p m).mem_support_iff y |>.mpr hy.ne'))
  rw [danceFn_eq_indicator hx₀] at hne
  exact by_contra fun hnot ↦ hne (Set.indicator_of_notMem hnot _)
/-- For any `x₀ ∈ p.support`, `walkPeriod p • x₀ ∈ walkSubgroup p`. -/
theorem walkPeriod_nsmul_mem_walkSubgroup {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support) :
    walkPeriod p • x₀ ∈ walkSubgroup p := by
  let I : Ideal ℤ := (walkSubgroup p).toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ G x₀)
  have hret_le : Ideal.span (((↑) : ℕ → ℤ) '' returnTimes p) ≤ I := Ideal.span_le.mpr <| by
    rintro _ ⟨n, hn, rfl⟩
    have hsub := sub_nsmul_mem_walkSubgroup_of_convPow_pos hx₀ ((mem_returnTimes p n).mp hn).2
    rw [zero_sub] at hsub; change (n : ℤ) • x₀ ∈ walkSubgroup p
    rw [natCast_zsmul]; exact (walkSubgroup p).neg_mem_iff.mp hsub
  rw [← Nat.span_singleton_setGcd, ← walkPeriod_def] at hret_le
  have hmemI : (walkPeriod p : ℤ) • x₀ ∈ walkSubgroup p :=
    hret_le (Ideal.subset_span (Set.mem_singleton _))
  rwa [natCast_zsmul] at hmemI
/-- For an irreducible random walk on `G`, every coset `G_p + k x_0` equals `periodicClass p k`. -/
theorem walkSubgroup_coset_eq_periodicClass {p : PMF G} (hirr : IsIrreducible p) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) (k : ℕ) :
    (walkSubgroup p : Set G) + {k • x₀} = periodicClass p k := by
  let s := walkPeriod p
  have hC0 : (walkSubgroup p : Set G) = periodicClass p 0 := by
    let C₀ : AddSubgroup G :=
      { carrier := periodicClass p 0
        zero_mem' := by
          obtain ⟨m, hm⟩ := returnTimes_nonempty_of_isIrreducible hirr
          obtain ⟨q, rfl⟩ := walkPeriod_dvd_of_mem_returnTimes hm
          exact ⟨q, by rw [Nat.add_zero, mul_comm]; exact ((mem_returnTimes p _).mp hm).2⟩
        add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by
          rw [Nat.add_zero] at hn hm ⊢; rw [add_mul]
          exact (ENNReal.mul_pos hn.ne' hm.ne').trans_le (mul_le_convPow_add p (n * s) (m * s) _ _)⟩
        neg_mem' := fun {a} ⟨n, hn⟩ ↦ by
          rw [Nat.add_zero] at hn; obtain ⟨l, hl_pos, hl⟩ := (isIrreducible_iff p).mp hirr (-a)
          have hle := mul_le_convPow_add p l (n * s) (-a) a; rw [neg_add_cancel] at hle
          have hdvd : s ∣ l + s * n := mul_comm n s ▸ walkPeriod_dvd_of_mem_returnTimes
            ((mem_returnTimes p _).mpr ⟨by omega, (ENNReal.mul_pos hl.ne' hn.ne').trans_le hle⟩)
          obtain ⟨q, hq⟩ := (Nat.dvd_add_left (dvd_mul_right s n)).mp hdvd
          exact ⟨q, by rw [Nat.add_zero, mul_comm, ← hq]; exact hl⟩ }
    have hle₁ : walkSubgroup p ≤ C₀ := by
      rw [walkSubgroup_eq_closure_sub hx₀, AddSubgroup.closure_le]; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, _, hm⟩ := (isIrreducible_iff p).mp hirr (-x₀)
      have hx0_pos : 0 < convPow p 1 x₀ := by
        simpa [pos_iff_ne_zero] using (p.mem_support_iff x₀).mp hx₀
      have hx_pos : 0 < convPow p 1 x := by
        simpa [pos_iff_ne_zero] using (p.mem_support_iff x).mp hx
      have hle0 := mul_le_convPow_add p m 1 (-x₀) x₀; rw [neg_add_cancel] at hle0
      obtain ⟨n, hn⟩ := walkPeriod_dvd_of_mem_returnTimes ((mem_returnTimes p _).mpr ⟨by omega,
        (ENNReal.mul_pos hm.ne' hx0_pos.ne').trans_le hle0⟩)
      have hpos := (ENNReal.mul_pos hm.ne' hx_pos.ne').trans_le (mul_le_convPow_add p m 1 (-x₀) x)
      refine ⟨n, ?_⟩; dsimp only
      rw [Nat.add_zero, mul_comm, ← hn, sub_eq_add_neg, add_comm x (-x₀)]; exact hpos
    have hle₂ : C₀ ≤ walkSubgroup p := fun y ⟨n, hn⟩ ↦ by
      rw [Nat.add_zero] at hn
      have hns : (n * walkPeriod p) • x₀ ∈ walkSubgroup p :=
        mul_nsmul' x₀ n (walkPeriod p) ▸ nsmul_mem (walkPeriod_nsmul_mem_walkSubgroup hx₀) n
      convert add_mem (sub_nsmul_mem_walkSubgroup_of_convPow_pos hx₀ hn) hns using 1; abel
    exact congrArg SetLike.coe (le_antisymm hle₁ hle₂)
  ext y; constructor
  · rintro ⟨w, hw, z, hz, rfl⟩; rw [Set.mem_singleton_iff.mp hz]
    obtain ⟨n, hn⟩ : w ∈ periodicClass p 0 := hC0 ▸ hw; rw [Nat.add_zero] at hn
    exact ⟨n, (ENNReal.mul_pos hn.ne' (convPow_nsmul_pos_of_mem_support hx₀ k).ne').trans_le
      (mul_le_convPow_add p (n * s) k w (k • x₀))⟩
  · rintro ⟨n, hn⟩
    have hns : (n * s) • x₀ ∈ walkSubgroup p :=
      mul_nsmul' x₀ n s ▸ nsmul_mem (walkPeriod_nsmul_mem_walkSubgroup hx₀) n
    have heq : y - k • x₀ = (y - (n * s + k) • x₀) + (n * s) • x₀ := by rw [add_nsmul]; abel
    exact ⟨y - k • x₀, heq ▸ add_mem (sub_nsmul_mem_walkSubgroup_of_convPow_pos hx₀ hn) hns,
      k • x₀, Set.mem_singleton _, sub_add_cancel _ _⟩
/-- For an irreducible walk, the cosets `G_p + k x_0` (`0 ≤ k < walkPeriod p`) are pairwise
disjoint. -/
theorem pairwise_disjoint_walkSubgroup_cosets {p : PMF G} (hirr : IsIrreducible p) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) : Pairwise fun j k : Fin (walkPeriod p) ↦
      Disjoint ((walkSubgroup p : Set G) + {(j : ℕ) • x₀})
        ((walkSubgroup p : Set G) + {(k : ℕ) • x₀}) := by
  intro j k hjk; rw [Set.disjoint_left]; intro y hyj hyk
  rw [walkSubgroup_coset_eq_periodicClass hirr hx₀] at hyj hyk
  obtain ⟨n, hn⟩ := hyj; obtain ⟨m, hm⟩ := hyk
  obtain ⟨l, hl_pos, hl⟩ := (isIrreducible_iff p).mp hirr (-y)
  have hret {q r : ℕ} (hqr : 0 < convPow p (q * walkPeriod p + r) y) :
      (walkPeriod p : ℤ) ∣ ((q * walkPeriod p + r + l : ℕ) : ℤ) := by
    have hle := mul_le_convPow_add p (q * walkPeriod p + r) l y (-y); rw [add_neg_cancel] at hle
    exact Int.natCast_dvd_natCast.mpr <| walkPeriod_dvd_of_mem_returnTimes <|
      (mem_returnTimes p _).mpr ⟨by omega, (ENNReal.mul_pos hqr.ne' hl.ne').trans_le hle⟩
  have hsub := dvd_sub (hret hn) (hret hm)
  rw [show ((n * walkPeriod p + (j : ℕ) + l : ℕ) : ℤ) - ((m * walkPeriod p + (k : ℕ) + l : ℕ) : ℤ) =
    ((n : ℤ) - (m : ℤ)) * (walkPeriod p : ℤ) + (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)) by push_cast; ring]
    at hsub
  have hdvd := (dvd_add_right (dvd_mul_left (walkPeriod p : ℤ) ((n : ℤ) - (m : ℤ)))).mp hsub
  have habs : |((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)| < (walkPeriod p : ℤ) := by
    rw [abs_lt]; have := j.isLt; have := k.isLt; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  exact hjk (Fin.ext (by omega))
/-- For an irreducible walk, the cosets `G_p + k x_0` for `k : Fin (walkPeriod p)` cover `G`. -/
theorem iUnion_walkSubgroup_cosets_eq_univ {p : PMF G} (hirr : IsIrreducible p) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) :
    (⋃ k : Fin (walkPeriod p), ((walkSubgroup p : Set G) + {(k : ℕ) • x₀})) = Set.univ := by
  have hs := walkPeriod_pos_of_isIrreducible hirr; refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨n, hn⟩ := (isIrreducible_iff_exists_nat p).mp hirr x
  refine Set.mem_iUnion.mpr ⟨⟨n % walkPeriod p, Nat.mod_lt n hs⟩, ?_⟩
  rw [walkSubgroup_coset_eq_periodicClass hirr hx₀]
  exact ⟨n / walkPeriod p, by simpa [Nat.div_add_mod'] using hn⟩
/-- For an irreducible walk, `k ↦ [k • x₀]` is a bijection `Fin (walkPeriod p) → G ⧸ G_p`. -/
theorem bijective_quotient_mk_nsmul_fin_walkPeriod {p : PMF G} (hirr : IsIrreducible p) {x₀ : G}
    (hx₀ : x₀ ∈ p.support) : Function.Bijective
      (fun k : Fin (walkPeriod p) ↦ QuotientAddGroup.mk' (walkSubgroup p) ((k : ℕ) • x₀)) := by
  refine ⟨fun j k hjk ↦ ?_, fun q ↦ ?_⟩
  · dsimp only at hjk; by_contra hne
    have h0 : QuotientAddGroup.mk' (walkSubgroup p) ((j : ℕ) • x₀ - (k : ℕ) • x₀) = 0 := by
      rw [map_sub, hjk, sub_self]
    have hsub : (j : ℕ) • x₀ - (k : ℕ) • x₀ ∈ walkSubgroup p :=
      (QuotientAddGroup.eq_zero_iff _).mp (by simpa using h0)
    exact Set.disjoint_left.mp (pairwise_disjoint_walkSubgroup_cosets hirr hx₀ hne)
      ⟨0, zero_mem _, (j : ℕ) • x₀, Set.mem_singleton _, zero_add _⟩
      ⟨(j : ℕ) • x₀ - (k : ℕ) • x₀, hsub, (k : ℕ) • x₀, Set.mem_singleton _, sub_add_cancel _ _⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) q
    obtain ⟨k, w, hw, z, hz, rfl⟩ := Set.mem_iUnion.mp
      (Set.eq_univ_iff_forall.mp (iUnion_walkSubgroup_cosets_eq_univ hirr hx₀) x)
    rw [Set.mem_singleton_iff.mp hz]
    have hw0 : QuotientAddGroup.mk' (walkSubgroup p) w = 0 := by
      simpa using (QuotientAddGroup.eq_zero_iff w).mpr hw
    exact ⟨k, by rw [map_add, hw0, zero_add]⟩
/-- For an irreducible walk, `|G / G_p| = walkPeriod p`. -/
theorem card_quotient_walkSubgroup_eq_walkPeriod {p : PMF G} (hirr : IsIrreducible p) :
    Nat.card (G ⧸ walkSubgroup p) = walkPeriod p := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  exact (Nat.card_congr
    (Equiv.ofBijective _ (bijective_quotient_mk_nsmul_fin_walkPeriod hirr hx₀)).symm).trans
    (Nat.card_fin _)
/-- For an irreducible walk, `[G : G_p] = walkPeriod p`. -/
theorem index_walkSubgroup_eq_walkPeriod {p : PMF G} (hirr : IsIrreducible p) :
    (walkSubgroup p).index = walkPeriod p := card_quotient_walkSubgroup_eq_walkPeriod hirr
/-- If `p` is irreducible, then `\Omega(p)` is finite. -/
theorem finite_omegaSubgroup_of_isIrreducible {p : PMF G} (hirr : IsIrreducible p) :
    Finite (omegaSubgroup p) :=
  (finite_omegaSubgroup_iff_finite_quotient p).mpr <| Nat.finite_of_card_ne_zero <|
    card_quotient_walkSubgroup_eq_walkPeriod hirr ▸ (walkPeriod_pos_of_isIrreducible hirr).ne'
/-- If `p` is irreducible, then `|\Omega(p)| = walkPeriod p`. -/
theorem card_omegaSubgroup_eq_walkPeriod_of_isIrreducible {p : PMF G} (hirr : IsIrreducible p) :
    Nat.card (omegaSubgroup p) = walkPeriod p := by
  have :=
    (finite_omegaSubgroup_iff_finite_quotient p).mp (finite_omegaSubgroup_of_isIrreducible hirr)
  rw [card_omegaSubgroup_eq_quotient_card p, card_quotient_walkSubgroup_eq_walkPeriod hirr]
/-- If `p` is irreducible, then `canonicalOmegaMeasure p` is counting measure on `\Omega(p)`. -/
theorem canonicalOmegaMeasure_eq_count_of_isIrreducible {p : PMF G} (hirr : IsIrreducible p) :
    canonicalOmegaMeasure p = Measure.count :=
  have := finite_omegaSubgroup_of_isIrreducible hirr
  canonicalOmegaMeasure_eq_count_of_finite p
/-- For an irreducible walk of period `s`,
`\frac{1}{s} \sum_{k=0}^{s-1} \Theta_p(n + k, x) = 1`. -/
theorem sum_danceFn_div_walkPeriod_eq_one {p : PMF G} (hirr : IsIrreducible p) (n : ℕ) (x : G) :
    (∑ k ∈ Finset.range (walkPeriod p), danceFn p (n + k) x) / (walkPeriod p : ℝ) = 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; have hs := walkPeriod_pos_of_isIrreducible hirr
  have :=
    (finite_omegaSubgroup_iff_finite_quotient p).mp (finite_omegaSubgroup_of_isIrreducible hirr)
  have htor : Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) = walkPeriod p := by
    rw [card_torsion_eq_card_of_finite, card_quotient_walkSubgroup_eq_walkPeriod hirr]
  let π : G →+ G ⧸ walkSubgroup p := QuotientAddGroup.mk' (walkSubgroup p)
  have hbij := bijective_quotient_mk_nsmul_fin_walkPeriod hirr hx₀
  obtain ⟨k₀, hk₀⟩ := hbij.2 (π (x - n • x₀))
  have hterm (k : Fin (walkPeriod p)) :
      danceFn p (n + (k : ℕ)) x = if k = k₀ then (walkPeriod p : ℝ) else 0 := by
    rw [danceFn_eq_indicator hx₀, htor]
    have hmem : x - (n + (k : ℕ)) • x₀ ∈ walkSubgroup p ↔ k = k₀ := by
      rw [add_nsmul, sub_add_eq_sub_sub, ← QuotientAddGroup.eq_zero_iff]
      change π (x - n • x₀ - (k : ℕ) • x₀) = 0 ↔ k = k₀
      rw [map_sub, sub_eq_zero, ← hk₀]; exact ⟨fun h ↦ hbij.1 h.symm, fun h ↦ h ▸ rfl⟩
    by_cases hk : k = k₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Set.indicator_of_mem (hmem.mpr hk)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Set.indicator_of_notMem (hmem.not.mpr hk)]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ danceFn p (n + k) x),
    show ∑ k : Fin (walkPeriod p), danceFn p (n + k) x = (walkPeriod p : ℝ) by simp [hterm],
    div_self (Nat.cast_ne_zero.mpr hs.ne')]
end IrreduciblePeriodic

/-! ### Isomorphism Invariance -/
section IsomorphismInvariance
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H]

private lemma fourierTransform_map_addEquiv (T : G ≃+ H) (p : PMF G)
    (ζ : PontryaginDual (Multiplicative H)) :
    fourierTransform (p.map T) ζ = fourierTransform p (dualEquiv T ζ) := by
  rw [show p.map T = p.map (T : G →+ H) from PMF.ext fun _ ↦ rfl, dualEquiv_apply,
    fourierTransform_map_addMonoidHom]
private lemma mem_omegaSubgroup_dualEquiv (T : G ≃+ H) (p : PMF G)
    {ζ : PontryaginDual (Multiplicative H)} (hζ : ζ ∈ omegaSubgroup (p.map T)) :
    dualEquiv T ζ ∈ omegaSubgroup p := by
  rw [mem_omegaSubgroup, ← fourierTransform_map_addEquiv]; exact (mem_omegaSubgroup _ _).mp hζ
private lemma mem_omegaSubgroup_dualEquiv_symm (T : G ≃+ H) (p : PMF G)
    {ξ : PontryaginDual (Multiplicative G)} (hξ : ξ ∈ omegaSubgroup p) :
    (dualEquiv T).symm ξ ∈ omegaSubgroup (p.map T) := by
  rw [mem_omegaSubgroup, fourierTransform_map_addEquiv, ContinuousMulEquiv.apply_symm_apply]
  exact (mem_omegaSubgroup _ _).mp hξ
/-- Additive isomorphism `T : G ≃+ H` induces `\Omega(T_* p) \simeq_{t*} \Omega(p)`. -/
def omegaEquiv (T : G ≃+ H) (p : PMF G) : omegaSubgroup (p.map T) ≃ₜ* omegaSubgroup p where
  toFun ζ := ⟨dualEquiv T ζ.1, mem_omegaSubgroup_dualEquiv T p ζ.2⟩
  invFun ξ := ⟨(dualEquiv T).symm ξ.1, mem_omegaSubgroup_dualEquiv_symm T p ξ.2⟩
  left_inv ζ := Subtype.ext ((dualEquiv T).symm_apply_apply ζ.1)
  right_inv ξ := Subtype.ext ((dualEquiv T).apply_symm_apply ξ.1)
  map_mul' ζ₁ ζ₂ := Subtype.ext (map_mul (dualEquiv T) ζ₁.1 ζ₂.1)
  continuous_toFun := ((dualEquiv T).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((dualEquiv T).symm.continuous.comp continuous_subtype_val).subtype_mk _
@[simp] theorem coe_omegaEquiv_apply (T : G ≃+ H) (p : PMF G) (ζ : omegaSubgroup (p.map T)) :
    (omegaEquiv T p ζ : PontryaginDual (Multiplicative G)) = dualEquiv T ζ.1 := by rfl
/-- Compatibly normalized Haar measures match under pushforward along `omegaEquiv T p`. -/
theorem map_omegaEquiv_eq_of_measure_univ_eq (T : G ≃+ H) (p : PMF G)
    (ωq : Measure (omegaSubgroup (p.map T))) [ωq.IsMulLeftInvariant]
    (ωp : Measure (omegaSubgroup p)) [ωp.IsHaarMeasure] [IsFiniteMeasure ωp]
    (huniv : ωq Set.univ = ωp Set.univ) : ωq.map (omegaEquiv T p) = ωp := by
  let e := omegaEquiv T p
  have : (ωq.map e).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map e.toMulHom (map_continuous e).measurable e.surjective
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq (ωq.map e) ωp ?_
  rw [Measure.map_apply (map_continuous e).measurable MeasurableSet.univ, Set.preimage_univ, huniv]
/-- Under compatibly normalized Haar measures, `\Theta_p(n, x) = \Theta_{T_* p}(n, T(x))`. -/
theorem danceFnWith_eq_danceFnWith_map (T : G ≃+ H) (p : PMF G)
    (ωq : Measure (omegaSubgroup (p.map T))) [ωq.IsMulLeftInvariant]
    (ωp : Measure (omegaSubgroup p)) [ωp.IsHaarMeasure] [IsFiniteMeasure ωp]
    (huniv : ωq Set.univ = ωp Set.univ) (n : ℕ) (x : G) :
    danceFnWith p ωp n x = danceFnWith (p.map T) ωq n (T x) := by
  refine congrArg Complex.re ?_
  rw [danceFnComplexWith_apply, danceFnComplexWith_apply,
    ← map_omegaEquiv_eq_of_measure_univ_eq T p ωq ωp huniv]
  have hcont : Continuous (fun ξ : omegaSubgroup p ↦
      fourierTransform p ξ.1 ^ n * charEval ξ.1 (-x)) :=
    (((continuous_fourierTransform p).comp continuous_subtype_val).pow n).mul
      ((continuous_charEval (-x)).comp continuous_subtype_val)
  rw [integral_map (map_continuous (omegaEquiv T p)).aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_); dsimp only
  rw [coe_omegaEquiv_apply, fourierTransform_map_addEquiv, dualEquiv_apply, charEval_dualMap,
    map_neg]; rfl
omit [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H] in
private def quotientWalkSubgroupAddEquiv (T : G ≃+ H) (p : PMF G) :
    (G ⧸ walkSubgroup p) ≃+ (H ⧸ walkSubgroup (p.map T)) := by
  have hpmf : p.map T = p.map (T : G →+ H) := PMF.ext fun _ ↦ rfl
  have hmap : (walkSubgroup p).map (T : G →+ H) = walkSubgroup (p.map T) :=
    (walkSubgroup_map (T : G →+ H) p).symm.trans (congrArg walkSubgroup hpmf.symm)
  have hmap_symm : (walkSubgroup (p.map T)).map (T.symm : H →+ G) = walkSubgroup p := by
    rw [← walkSubgroup_map (T.symm : H →+ G) (p.map T), hpmf, PMF.map_comp]
    congr 1; exact (congrArg (PMF.map · p) (funext T.symm_apply_apply)).trans p.map_id
  let f' : (G ⧸ walkSubgroup p) →+ (H ⧸ walkSubgroup (p.map T)) :=
    QuotientAddGroup.lift (walkSubgroup p)
      ((QuotientAddGroup.mk' (walkSubgroup (p.map T))).comp (T : G →+ H)) fun _ hy ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, ← hmap]
        exact AddSubgroup.mem_map_of_mem _ hy
  let g' : (H ⧸ walkSubgroup (p.map T)) →+ (G ⧸ walkSubgroup p) :=
    QuotientAddGroup.lift (walkSubgroup (p.map T))
      ((QuotientAddGroup.mk' (walkSubgroup p)).comp (T.symm : H →+ G)) fun _ hy ↦ by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff, ← hmap_symm]
        exact AddSubgroup.mem_map_of_mem _ hy
  exact { toFun := f', invFun := g', map_add' := map_add f'
          left_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) q
            exact congrArg (QuotientAddGroup.mk' (walkSubgroup p)) (T.symm_apply_apply x)
          right_inv := fun q ↦ by
            obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup (p.map T)) q
            exact congrArg (QuotientAddGroup.mk' (walkSubgroup (p.map T))) (T.apply_symm_apply y) }
private lemma map_isOfFinAddOrder {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂]
    (f : Q₁ →+ Q₂) {u : Q₁} (hu : IsOfFinAddOrder u) : IsOfFinAddOrder (f u) := by
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hu
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩
private def torsionAddEquiv {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂] (e : Q₁ ≃+ Q₂) :
    AddCommGroup.torsion Q₁ ≃+ AddCommGroup.torsion Q₂ :=
  { toFun := fun u ↦ ⟨e u.1, map_isOfFinAddOrder e.toAddMonoidHom u.2⟩
    invFun := fun v ↦ ⟨e.symm v.1, map_isOfFinAddOrder e.symm.toAddMonoidHom v.2⟩
    left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
    right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
    map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add e u₁.1 u₂.1) }
private lemma canonicalOmegaMeasure_map_univ (T : G ≃+ H) (p : PMF G) :
    canonicalOmegaMeasure (p.map T) Set.univ = canonicalOmegaMeasure p Set.univ := by
  rw [canonicalOmegaMeasure_univ, canonicalOmegaMeasure_univ]
  exact congrArg Nat.cast
    (Nat.card_congr (torsionAddEquiv (quotientWalkSubgroupAddEquiv T p)).toEquiv.symm)
/-- Pushforward along `omegaEquiv T p` sends `canonicalOmegaMeasure (p.map T)` to
`canonicalOmegaMeasure p`. -/
theorem map_omegaEquiv_canonicalOmegaMeasure [AddGroup.FG G] [AddGroup.FG H] (T : G ≃+ H)
    (p : PMF G) :
    (canonicalOmegaMeasure (p.map T)).map (omegaEquiv T p) = canonicalOmegaMeasure p :=
  map_omegaEquiv_eq_of_measure_univ_eq T p _ _ (canonicalOmegaMeasure_map_univ T p)
/-- Isomorphism invariance `\Theta_{T_* p}(n, T(x)) = \Theta_p(n, x)` of `danceFn`. -/
theorem danceFn_map_addEquiv [AddGroup.FG G] [AddGroup.FG H] (T : G ≃+ H) (p : PMF G) (n : ℕ)
    (x : G) : danceFn (p.map T) n (T x) = danceFn p n x :=
  (danceFnWith_eq_danceFnWith_map T p _ _ (canonicalOmegaMeasure_map_univ T p) n x).symm
end IsomorphismInvariance
end Papers.arxiv_2507_00399
end
end
