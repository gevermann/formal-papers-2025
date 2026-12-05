module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyoji Saito, "Winding quotients for virtual
   period maps of rank 1", arXiv:2510.04558, https://arxiv.org/abs/2510.04558. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_04558/README.md.
-/

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Virtual period maps of rank 1 and winding quotients

This module formalizes Sections 2–5 of Kyoji Saito's preprint *Winding quotients for virtual
period maps of rank 1* (`arXiv:2510.04558`, distributed under CC0 1.0).

For `τ` in the upper half-plane `ℍ`, the rank-1 virtual period ODE `z * w'(z) = τ * w(z)` on
subsets of `ℂ \ {0}` lifts along `exp : ℂ → ℂ \ {0}` to `u ↦ exp (τ * u)` (`virtualPeriodLift`),
which has monodromy multiplier `q = exp (2πi τ)` (`monodromyMultiplier`) with `‖q‖ < 1` under the
deck group `Γ_g = 2πi ℤ` (`monodromyGroup`). Because `τ ∉ ℝ`, no single-valued inverse map from
`ℂ \ {0}` to `ℂ \ {0}` can intertwine `virtualPeriodLift τ` with `exp`. Instead,
`virtualPeriodLift τ` is a quotient covering map for the winding group `Γ_w = (2πi / τ) ℤ`
(`windingGroup`), and the combined lattice `Γ_g ⊔ Γ_w` (`windingLatticePeriodPair`) identifies
the double quotient with the complex elliptic curve `E_τ(ℂ)` via the Cartesian diagram `(*)`.

## Main declarations

* `Papers.arxiv_2510_04558.IsVirtualPeriodSolution`,
  `Papers.arxiv_2510_04558.isVirtualPeriodSolution_iff`:
  solutions to the rank-1 virtual period ODE `z * w'(z) = τ * w(z)`.
* `Papers.arxiv_2510_04558.virtualPeriodLift`,
  `Papers.arxiv_2510_04558.hasDerivAt_virtualPeriodLift`:
  the universal-cover lift `u ↦ exp (τ * u)`.
* `Papers.arxiv_2510_04558.hasDerivAt_comp_exp_of_isVirtualPeriodSolution`,
  `Papers.arxiv_2510_04558.eq_mul_virtualPeriodLift_of_isVirtualPeriodSolution`,
  `Papers.arxiv_2510_04558.eq_mul_virtualPeriodLift_of_hasDerivAt`,
  `Papers.arxiv_2510_04558.eq_virtualPeriodLift_of_hasDerivAt`: ODE characterization on
  `Complex.exp ⁻¹' U` and uniqueness on `ℂ`.
* `Papers.arxiv_2510_04558.monodromyGroup`,
  `Papers.arxiv_2510_04558.isAddQuotientCoveringMap_exp`,
  `Papers.arxiv_2510_04558.monodromyMultiplier`,
  `Papers.arxiv_2510_04558.norm_monodromyMultiplier_lt_one`,
  `Papers.arxiv_2510_04558.monodromyRep`,
  `Papers.arxiv_2510_04558.monodromyRep_injective`,
  `Papers.arxiv_2510_04558.virtualPeriodLift_add_monodromy`: monodromy group `Γ_g`, multiplier
  `q`, and faithful representation of `ℤ`.
* `Papers.arxiv_2510_04558.not_exists_singleValued_inverse`,
  `Papers.arxiv_2510_04558.not_exists_holomorphic_singleValued_inverse`: impossibility of a
  single-valued inverse map for `z^τ`.
* `Papers.arxiv_2510_04558.windingGroup`,
  `Papers.arxiv_2510_04558.re_two_pi_I_div_pos`,
  `Papers.arxiv_2510_04558.im_two_pi_I_div_eq_zero_iff`,
  `Papers.arxiv_2510_04558.isAddQuotientCoveringMap_virtualPeriodLift`,
  `Papers.arxiv_2510_04558.isCoveringMap_virtualPeriodLift`,
  `Papers.arxiv_2510_04558.virtualPeriodLift_add_winding`,
  `Papers.arxiv_2510_04558.virtualPeriodLift_add_monodromy_eq_iff`,
  `Papers.arxiv_2510_04558.two_pi_I_notMem_windingGroup`: winding group `Γ_w` and quotient
  covering.
* `Papers.arxiv_2510_04558.windingLatticePeriodPair`,
  `Papers.arxiv_2510_04558.monodromyGroup_sup_windingGroup_eq`,
  `Papers.arxiv_2510_04558.monodromyGroup_inf_windingGroup_eq_bot`,
  `Papers.arxiv_2510_04558.rescaledCoord`,
  `Papers.arxiv_2510_04558.ellipticCurvePoint`,
  `Papers.arxiv_2510_04558.ellipticCurveHom`,
  `Papers.arxiv_2510_04558.ker_ellipticCurveHom`,
  `Papers.arxiv_2510_04558.windingQuotientCurveEquiv`:
  the lattice `Γ_g + Γ_w` and its uniformization isomorphism `(ℂ ⧸ (Γ_g ⊔ Γ_w)) ≃+ E_τ(ℂ)`.
* `Papers.arxiv_2510_04558.domainToEllipticCurve`,
  `Papers.arxiv_2510_04558.rangeToEllipticCurve`,
  `Papers.arxiv_2510_04558.rangeToEllipticCurve_mul_monodromyMultiplier`,
  `Papers.arxiv_2510_04558.rangeToEllipticCurve_zpow_mul_monodromyMultiplier`,
  `Papers.arxiv_2510_04558.domainToEllipticCurve_mul_winding`,
  `Papers.arxiv_2510_04558.diagram_cartesian`:
  the quotient maps to `E_τ(ℂ)` and the Cartesian property of diagram `(*)`.
* `Papers.arxiv_2510_04558.isVirtualPeriodSolution_slitPlane`,
  `Papers.arxiv_2510_04558.witness_upperHalfPlaneI`,
  `Papers.arxiv_2510_04558.witness_oneAddI`: concrete witnesses on the slit plane, `τ = i`, and
  `τ = 1 + i`.

## Source correspondence

Formalizes Sections 2–5 of `WindMorphism12_5Final.tex` (lines
155–291):
* Section 2 (lines 155–178): `IsVirtualPeriodSolution`, `virtualPeriodLift`, ODE pullback and
  uniqueness, `monodromyGroup`, `isAddQuotientCoveringMap_exp`, `monodromyMultiplier`,
  `monodromyRep`, `monodromyRep_injective`, `virtualPeriodLift_add_monodromy`.
* Section 3 (lines 182–199): `not_exists_singleValued_inverse`,
  `not_exists_holomorphic_singleValued_inverse`.
* Section 4 (lines 202–227): `windingGroup`, `re_two_pi_I_div_pos`,
  `isAddQuotientCoveringMap_virtualPeriodLift`, `virtualPeriodLift_add_winding`, and contrast with
  `monodromyGroup`.
* Section 5 (lines 241–291, diagram `(*)`): `windingLatticePeriodPair`,
  `monodromyGroup_sup_windingGroup_eq`, `monodromyGroup_inf_windingGroup_eq_bot`, `rescaledCoord`,
  `ellipticCurvePoint`, `ellipticCurveHom`, `ker_ellipticCurveHom`, `windingQuotientCurveEquiv`,
  `domainToEllipticCurve`, `rangeToEllipticCurve`, `diagram_cartesian`.

## Formalization Notes

* Line 214 of `WindMorphism12_5Final.tex` states `2π√(-1)/τ ∈ ℝ_{>0}`. For general `τ ∈ ℍ`, one
  has `Im(τ) > 0` and therefore `Re(2πi/τ) = 2π Im(τ) / |τ|² > 0` (`re_two_pi_I_div_pos`), while
  `Im(2πi/τ) = 2π Re(τ) / |τ|²` vanishes if and only if `Re(τ) = 0` (`im_two_pi_I_div_eq_zero_iff`).
  At `τ = 1 + i`, `2πi/τ = π + πi` has strictly positive real part and nonzero imaginary part
  (`witness_oneAddI`).
-/

public section

open Complex Topology UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2510_04558

/-! ### Section 2: Virtual period ODE, universal cover lift, and monodromy -/

/-- A function `w : ℂ → ℂ` satisfies the rank-1 virtual period ODE with exponent `τ ∈ ℍ` on
`U ⊆ ℂ` if `w'(z) = τ * w(z) / z` at every nonzero `z ∈ U`. -/
def IsVirtualPeriodSolution (τ : ℍ) (U : Set ℂ) (w : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, z ≠ 0 → HasDerivAt w ((τ : ℂ) * w z / z) z

@[simp]
theorem isVirtualPeriodSolution_iff (τ : ℍ) (U : Set ℂ) (w : ℂ → ℂ) :
    IsVirtualPeriodSolution τ U w ↔ ∀ z ∈ U, z ≠ 0 → HasDerivAt w ((τ : ℂ) * w z / z) z :=
  Iff.rfl

/-- The universal-cover lift `u ↦ exp (τ * u)` of the rank-1 virtual period map `z^τ` along
`z = exp u`. -/
noncomputable def virtualPeriodLift (τ : ℍ) (u : ℂ) : ℂ :=
  Complex.exp ((τ : ℂ) * u)

theorem virtualPeriodLift_def (τ : ℍ) (u : ℂ) :
    virtualPeriodLift τ u = Complex.exp ((τ : ℂ) * u) := by
  rfl

@[simp]
theorem virtualPeriodLift_zero (τ : ℍ) : virtualPeriodLift τ 0 = 1 := by
  simp [virtualPeriodLift]

@[simp]
theorem virtualPeriodLift_ne_zero (τ : ℍ) (u : ℂ) : virtualPeriodLift τ u ≠ 0 :=
  Complex.exp_ne_zero _

theorem virtualPeriodLift_add (τ : ℍ) (u v : ℂ) :
    virtualPeriodLift τ (u + v) = virtualPeriodLift τ u * virtualPeriodLift τ v := by
  simp only [virtualPeriodLift, mul_add, Complex.exp_add]

theorem virtualPeriodLift_neg (τ : ℍ) (u : ℂ) :
    virtualPeriodLift τ (-u) = (virtualPeriodLift τ u)⁻¹ := by
  simp only [virtualPeriodLift, mul_neg, Complex.exp_neg]

/-- The lifted function `virtualPeriodLift τ` satisfies `g'(u) = τ * g(u)` everywhere on `ℂ`. -/
theorem hasDerivAt_virtualPeriodLift (τ : ℍ) (u : ℂ) :
    HasDerivAt (virtualPeriodLift τ) ((τ : ℂ) * virtualPeriodLift τ u) u := by
  have hid : HasDerivAt (fun x : ℂ ↦ (τ : ℂ) * x) (τ : ℂ) u := by
    simpa using (hasDerivAt_id' u).const_mul (τ : ℂ)
  exact ((Complex.hasDerivAt_exp ((τ : ℂ) * u)).comp u hid).congr_deriv
    (by rw [virtualPeriodLift_def]; ring)

/-- Pulling back a virtual period solution `w` on `U` along `Complex.exp` yields a solution to the
constant-coefficient ODE `(w ∘ exp)'(u) = τ * (w ∘ exp)(u)` on `Complex.exp ⁻¹' U`. -/
theorem hasDerivAt_comp_exp_of_isVirtualPeriodSolution {τ : ℍ} {U : Set ℂ} {w : ℂ → ℂ}
    (hw : IsVirtualPeriodSolution τ U w) {u : ℂ} (hu : u ∈ Complex.exp ⁻¹' U) :
    HasDerivAt (w ∘ Complex.exp) ((τ : ℂ) * (w ∘ Complex.exp) u) u := by
  have hce := (hw (Complex.exp u) hu (Complex.exp_ne_zero u)).comp u (Complex.hasDerivAt_exp u)
  simpa [Function.comp_apply, div_mul_cancel₀ _ (Complex.exp_ne_zero u)] using hce

/-- On any open, preconnected subset `V ⊆ Complex.exp ⁻¹' U` containing `u₀`, any virtual period
solution `w` on `U` pulls back to a constant multiple of `virtualPeriodLift τ`. -/
theorem eq_mul_virtualPeriodLift_of_isVirtualPeriodSolution {τ : ℍ} {U V : Set ℂ}
    {w : ℂ → ℂ} (hw : IsVirtualPeriodSolution τ U w) (hVopen : IsOpen V)
    (hVconn : IsPreconnected V) (hVU : V ⊆ Complex.exp ⁻¹' U) {u₀ u : ℂ}
    (hu₀ : u₀ ∈ V) (hu : u ∈ V) :
    w (Complex.exp u) =
      (w (Complex.exp u₀) / virtualPeriodLift τ u₀) * virtualPeriodLift τ u := by
  let q : ℂ → ℂ := fun x ↦ w (Complex.exp x) / virtualPeriodLift τ x
  have hq_deriv : ∀ x ∈ V, HasDerivAt q 0 x := fun x hx ↦ by
    have h1 := hasDerivAt_comp_exp_of_isVirtualPeriodSolution hw (hVU hx)
    have h2 := hasDerivAt_virtualPeriodLift τ x
    exact (h1.div h2 (virtualPeriodLift_ne_zero τ x)).congr_deriv (by ring)
  have hq_diff : DifferentiableOn ℂ q V := fun x hx ↦
    (hq_deriv x hx).differentiableAt.differentiableWithinAt
  have hq_zero : V.EqOn (deriv q) 0 := fun x hx ↦ (hq_deriv x hx).deriv
  have hconst : q u = q u₀ := hVopen.is_const_of_deriv_eq_zero hVconn hq_diff hq_zero hu hu₀
  dsimp only [q] at hconst
  exact (div_eq_iff (virtualPeriodLift_ne_zero τ u)).mp hconst

/-- Any entire solution `g` of `g'(u) = τ * g(u)` is a constant multiple of
`virtualPeriodLift τ`. -/
theorem eq_mul_virtualPeriodLift_of_hasDerivAt {τ : ℍ} {g : ℂ → ℂ}
    (hg : ∀ u : ℂ, HasDerivAt g ((τ : ℂ) * g u) u) (u : ℂ) :
    g u = g 0 * virtualPeriodLift τ u := by
  let q : ℂ → ℂ := fun x ↦ g x / virtualPeriodLift τ x
  have hq_deriv : ∀ x : ℂ, HasDerivAt q 0 x := fun x ↦ by
    convert (hg x).div (hasDerivAt_virtualPeriodLift τ x) (virtualPeriodLift_ne_zero τ x) using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hq_deriv x).differentiableAt)
    (fun x ↦ (hq_deriv x).deriv) u 0
  dsimp only [q] at hconst
  rw [virtualPeriodLift_zero, div_one] at hconst
  exact (div_eq_iff (virtualPeriodLift_ne_zero τ u)).mp hconst

/-- The unique entire solution `g` of `g'(u) = τ * g(u)` with `g 0 = 1` is `virtualPeriodLift τ`. -/
theorem eq_virtualPeriodLift_of_hasDerivAt {τ : ℍ} {g : ℂ → ℂ}
    (hg : ∀ u : ℂ, HasDerivAt g ((τ : ℂ) * g u) u) (hg0 : g 0 = 1) :
    g = virtualPeriodLift τ := by
  ext u
  rw [eq_mul_virtualPeriodLift_of_hasDerivAt hg u, hg0, one_mul]

/-- The monodromy covering group `Γ_g = 2πi ℤ` acting by translation on `ℂ`. -/
noncomputable def monodromyGroup : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (2 * π * Complex.I)

theorem monodromyGroup_def : monodromyGroup = AddSubgroup.zmultiples (2 * π * Complex.I) := by
  rfl

@[simp]
theorem mem_monodromyGroup_iff {v : ℂ} :
    v ∈ monodromyGroup ↔ ∃ n : ℤ, (n : ℂ) * (2 * π * Complex.I) = v := by
  simp only [monodromyGroup, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

/-- `Complex.exp` is an additive quotient covering map onto `ℂ \ {0}` with deck group
`monodromyGroup`. -/
theorem isAddQuotientCoveringMap_exp :
    IsAddQuotientCoveringMap
      (fun z : ℂ ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      monodromyGroup :=
  Complex.isAddQuotientCoveringMap_exp

/-- The monodromy multiplier `q = exp (2πi τ)` corresponding to a counterclockwise loop around `0`
in `ℂ \ {0}`. -/
noncomputable def monodromyMultiplier (τ : ℍ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ)

theorem monodromyMultiplier_def (τ : ℍ) :
    monodromyMultiplier τ = Complex.exp (2 * π * Complex.I * τ) := by
  rfl

@[simp]
theorem monodromyMultiplier_ne_zero (τ : ℍ) : monodromyMultiplier τ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Since `Im(τ) > 0`, the monodromy multiplier satisfies `‖exp (2πi τ)‖ < 1`. -/
theorem norm_monodromyMultiplier_lt_one (τ : ℍ) : ‖monodromyMultiplier τ‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

/-- Since `q = exp (2πi τ)` has `0 < ‖q‖ < 1`, `q ^ n = 1` if and only if `n = 0`. -/
theorem monodromyMultiplier_zpow_eq_one_iff (τ : ℍ) {n : ℤ} :
    monodromyMultiplier τ ^ n = 1 ↔ n = 0 := by
  constructor
  · intro h
    have hnorm : ‖monodromyMultiplier τ‖ ^ n = 1 := by
      rw [← norm_zpow, h, norm_one]
    have hpos : 0 < ‖monodromyMultiplier τ‖ := norm_pos_iff.mpr (monodromyMultiplier_ne_zero τ)
    have hlt : ‖monodromyMultiplier τ‖ < 1 := norm_monodromyMultiplier_lt_one τ
    by_contra hn
    rcases Int.lt_or_gt_of_ne hn with hneg | hpos_n
    · have : 1 < ‖monodromyMultiplier τ‖ ^ n := one_lt_zpow_of_neg₀ hpos hlt hneg
      linarith
    · have : ‖monodromyMultiplier τ‖ ^ n < 1 := zpow_lt_one₀ hpos hlt hpos_n
      linarith
  · rintro rfl
    simp

/-- The monodromy representation `ℤ → ℂˣ`, `n ↦ exp (2πi τ) ^ n`, using `Multiplicative ℤ` to
represent the additive group `ℤ` multiplicatively as the fundamental group of `ℂ \ {0}`. -/
noncomputable def monodromyRep (τ : ℍ) : Multiplicative ℤ →* ℂˣ :=
  zpowersHom ℂˣ (Units.mk0 (monodromyMultiplier τ) (monodromyMultiplier_ne_zero τ))

@[simp]
theorem monodromyRep_apply (τ : ℍ) (n : ℤ) :
    monodromyRep τ (Multiplicative.ofAdd n) =
      Units.mk0 (monodromyMultiplier τ) (monodromyMultiplier_ne_zero τ) ^ n := by
  rfl

/-- Because `‖exp (2πi τ)‖ < 1`, the monodromy representation `monodromyRep τ` is faithful. -/
theorem monodromyRep_injective (τ : ℍ) : Function.Injective (monodromyRep τ) := by
  intro a b hab
  have hdiv : monodromyRep τ (a * b⁻¹) = 1 := by
    rw [map_mul, map_inv, hab, mul_inv_cancel]
  have hval : monodromyMultiplier τ ^ (a * b⁻¹).toAdd = 1 := by
    have hcoe := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hdiv
    simpa [monodromyRep] using hcoe
  have hzero : (a * b⁻¹).toAdd = 0 := (monodromyMultiplier_zpow_eq_one_iff τ).mp hval
  have heq : a * b⁻¹ = 1 := Equiv.injective Multiplicative.toAdd hzero
  exact eq_of_mul_inv_eq_one heq

/-- Translating `u` by `2πi n ∈ Γ_g` multiplies `virtualPeriodLift τ u` by `q ^ n`. -/
theorem virtualPeriodLift_add_monodromy (τ : ℍ) (u : ℂ) (n : ℤ) :
    virtualPeriodLift τ (u + 2 * π * Complex.I * n) =
      monodromyMultiplier τ ^ n * virtualPeriodLift τ u := by
  rw [virtualPeriodLift_def, mul_add, Complex.exp_add, mul_comm (Complex.exp _),
    monodromyMultiplier_def, ← Complex.exp_int_mul]
  congr 2
  ring

/-! ### Section 3: Impossibility of a naive single-valued inverse -/

/-- No single-valued map `f : ℂ \ {0} → ℂ \ {0}` can invert `virtualPeriodLift τ` compatibly with
`Complex.exp`, i.e., satisfy `f (exp (τ u)) = exp u` for all `u ∈ ℂ`. -/
theorem not_exists_singleValued_inverse (τ : ℍ) :
    ¬ ∃ f : {w : ℂ // w ≠ 0} → {z : ℂ // z ≠ 0},
      ∀ u : ℂ,
        f ⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ =
          ⟨Complex.exp u, Complex.exp_ne_zero u⟩ := by
  rintro ⟨f, hf⟩
  have hlift : virtualPeriodLift τ (2 * π * Complex.I / (τ : ℂ)) = virtualPeriodLift τ 0 := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, virtualPeriodLift_zero]
    exact Complex.exp_two_pi_mul_I
  have harg : (⟨virtualPeriodLift τ (2 * π * Complex.I / (τ : ℂ)),
      virtualPeriodLift_ne_zero τ _⟩ : {w : ℂ // w ≠ 0}) =
      ⟨virtualPeriodLift τ 0, virtualPeriodLift_ne_zero τ 0⟩ :=
    Subtype.ext hlift
  have hfeq := congrArg f harg
  rw [hf, hf] at hfeq
  have hexp : Complex.exp (2 * π * Complex.I / (τ : ℂ)) = 1 := by
    simpa [Complex.exp_zero] using congrArg Subtype.val hfeq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hdiv : (1 : ℂ) / (τ : ℂ) = n := by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    calc
      1 / (τ : ℂ) * (2 * π * Complex.I) = 2 * π * Complex.I / (τ : ℂ) := by ring
      _ = n * (2 * π * Complex.I) := hn
  rcases eq_or_ne n 0 with rfl | hn0
  · have : (1 : ℂ) / (τ : ℂ) = 0 := by simpa using hdiv
    exact (one_div_ne_zero τ.ne_zero) this
  · have htau : (τ : ℂ) = ((n : ℝ)⁻¹ : ℝ) := by
      have : (τ : ℂ) = (n : ℂ)⁻¹ := by
        rw [← one_div, ← hdiv, one_div_one_div]
      simpa using this
    exact τ.ne_ofReal (n : ℝ)⁻¹ htau

/-- In particular, no holomorphic (or even arbitrary) function `f : ℂ → ℂ` on `{0}ᶜ` satisfies
`f (virtualPeriodLift τ u) = Complex.exp u` for all `u ∈ ℂ`. -/
theorem not_exists_holomorphic_singleValued_inverse (τ : ℍ) :
    ¬ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f {0}ᶜ ∧ ∀ u : ℂ, f (virtualPeriodLift τ u) = Complex.exp u := by
  rintro ⟨f, -, hf⟩
  apply not_exists_singleValued_inverse τ
  refine ⟨fun w ↦ ⟨f w.1, ?_⟩, fun u ↦ Subtype.ext (hf u)⟩
  have hw : virtualPeriodLift τ (Complex.log w.1 / (τ : ℂ)) = w.1 := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w.2]
  rw [← hw, hf]
  exact Complex.exp_ne_zero _

/-! ### Section 4: Winding group `Γ_w` and winding quotient covering -/

/-- The winding group `Γ_w = (2πi / τ) ℤ` acting by translation on `ℂ`. -/
noncomputable def windingGroup (τ : ℍ) : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (2 * π * Complex.I / (τ : ℂ))

theorem windingGroup_def (τ : ℍ) :
    windingGroup τ = AddSubgroup.zmultiples (2 * π * Complex.I / (τ : ℂ)) := by
  rfl

theorem two_pi_I_div_ne_zero (τ : ℍ) : (2 * π * Complex.I / (τ : ℂ)) ≠ 0 :=
  div_ne_zero Complex.two_pi_I_ne_zero τ.ne_zero

@[simp]
theorem mem_windingGroup_iff (τ : ℍ) {v : ℂ} :
    v ∈ windingGroup τ ↔ ∃ n : ℤ, (n : ℂ) * (2 * π * Complex.I / (τ : ℂ)) = v := by
  simp only [windingGroup, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

/-- The generator `2πi / τ` of `windingGroup τ` always has strictly positive real part; it is
a positive real number if and only if `τ.re = 0` (`im_two_pi_I_div_eq_zero_iff`). -/
theorem re_two_pi_I_div_pos (τ : ℍ) : 0 < (2 * π * Complex.I / (τ : ℂ)).re := by
  rw [Complex.div_re]
  have hre0 : (2 * π * Complex.I : ℂ).re = 0 := by simp
  have him : (2 * π * Complex.I : ℂ).im = 2 * π := by simp
  rw [hre0, him, zero_mul, zero_div, zero_add]
  exact div_pos (mul_pos (mul_pos two_pos Real.pi_pos) τ.im_pos) τ.normSq_pos

/-- The generator `2πi / τ` is real (and hence positive real) if and only if `τ.re = 0`. -/
theorem im_two_pi_I_div_eq_zero_iff (τ : ℍ) :
    (2 * π * Complex.I / (τ : ℂ)).im = 0 ↔ τ.re = 0 := by
  rw [Complex.div_im]
  have hre0 : (2 * π * Complex.I : ℂ).re = 0 := by simp
  have him : (2 * π * Complex.I : ℂ).im = 2 * π := by simp
  rw [hre0, him, zero_mul, zero_div, sub_zero, div_eq_zero_iff]
  simp [Real.pi_ne_zero, τ.normSq_ne_zero]

/-- `virtualPeriodLift τ` is an additive quotient covering map onto `ℂ \ {0}` with deck group
`windingGroup τ`. -/
theorem isAddQuotientCoveringMap_virtualPeriodLift (τ : ℍ) :
    IsAddQuotientCoveringMap
      (fun u : ℂ ↦ (⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ : {w : ℂ // w ≠ 0}))
      (windingGroup τ) := by
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (τ : ℂ) τ.ne_zero
  have hq : IsQuotientMap
      (fun u : ℂ ↦
        (⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ : {w : ℂ // w ≠ 0})) := by
    change IsQuotientMap
      ((fun v : ℂ ↦ (⟨Complex.exp v, Complex.exp_ne_zero v⟩ : {w : ℂ // w ≠ 0})) ∘ m)
    exact isAddQuotientCoveringMap_exp.toIsQuotientMap.comp m.isQuotientMap
  refine hq.isAddQuotientCoveringMap_of_addSubgroup (windingGroup τ)
    ⟨NormedSpace.discreteTopology_zmultiples _⟩ fun {u₁ u₂} ↦ ?_
  rw [Subtype.ext_iff]
  dsimp only
  rw [virtualPeriodLift_def, virtualPeriodLift_def, Complex.exp_eq_exp_iff_exists_int,
    mem_windingGroup_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    apply mul_left_cancel₀ τ.ne_zero
    calc
      (τ : ℂ) * ((-n : ℤ) * (2 * π * Complex.I / (τ : ℂ)))
          = -(n : ℂ) * (2 * π * Complex.I) := by
        push_cast
        field_simp [τ.ne_zero]
      _ = (τ : ℂ) * (u₂ + -u₁) := by
        rw [mul_add, mul_neg, hn]
        ring
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have hmul' : (n : ℂ) * (2 * π * Complex.I) = (τ : ℂ) * u₂ - (τ : ℂ) * u₁ := by
      calc
        (n : ℂ) * (2 * π * Complex.I)
            = (τ : ℂ) * ((n : ℂ) * (2 * π * Complex.I / (τ : ℂ))) := by
          field_simp [τ.ne_zero]
        _ = (τ : ℂ) * (u₂ + -u₁) := by rw [hn]
        _ = (τ : ℂ) * u₂ - (τ : ℂ) * u₁ := by ring
    push_cast
    linear_combination hmul'

/-- In particular, `virtualPeriodLift τ : ℂ → ℂ \ {0}` is a covering map. -/
theorem isCoveringMap_virtualPeriodLift (τ : ℍ) :
    IsCoveringMap
      (fun u : ℂ ↦ (⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ : {w : ℂ // w ≠ 0})) :=
  (isAddQuotientCoveringMap_virtualPeriodLift τ).isCoveringMap

/-- Two points `u₁, u₂ ∈ ℂ` have the same image under `virtualPeriodLift τ` if and only if their
difference lies in `windingGroup τ`. -/
theorem virtualPeriodLift_eq_iff (τ : ℍ) {u₁ u₂ : ℂ} :
    virtualPeriodLift τ u₁ = virtualPeriodLift τ u₂ ↔ u₁ - u₂ ∈ windingGroup τ := by
  have h := (isAddQuotientCoveringMap_virtualPeriodLift τ).apply_eq_iff_mem_orbit
    (e₁ := u₁) (e₂ := u₂)
  rw [Subtype.ext_iff] at h
  refine h.trans ?_
  simp only [AddAction.mem_orbit_iff, AddSubgroup.vadd_def, vadd_eq_add]
  exact ⟨fun ⟨g, hg⟩ ↦ by simp [← hg],
    fun hg ↦ ⟨⟨u₁ - u₂, hg⟩, sub_add_cancel u₁ u₂⟩⟩

/-- `virtualPeriodLift τ` is invariant under translation by `windingGroup τ`. -/
theorem virtualPeriodLift_add_winding (τ : ℍ) (u : ℂ) {v : ℂ} (hv : v ∈ windingGroup τ) :
    virtualPeriodLift τ (u + v) = virtualPeriodLift τ u :=
  (virtualPeriodLift_eq_iff τ).mpr (by simpa using hv)

/-- Contrasting with `windingGroup τ`, translation by `2πi n ∈ monodromyGroup` preserves
`virtualPeriodLift τ u` if and only if `n = 0`. -/
theorem virtualPeriodLift_add_monodromy_eq_iff (τ : ℍ) (u : ℂ) (n : ℤ) :
    virtualPeriodLift τ (u + 2 * π * Complex.I * n) = virtualPeriodLift τ u ↔ n = 0 := by
  rw [virtualPeriodLift_add_monodromy, mul_eq_right₀ (virtualPeriodLift_ne_zero τ u),
    monodromyMultiplier_zpow_eq_one_iff]

/-- In particular, `2πi` does not belong to `windingGroup τ`. -/
theorem two_pi_I_notMem_windingGroup (τ : ℍ) : 2 * π * Complex.I ∉ windingGroup τ := by
  intro h
  have h1 : virtualPeriodLift τ (0 + 2 * π * Complex.I * (1 : ℤ)) = virtualPeriodLift τ 0 := by
    simpa using virtualPeriodLift_add_winding τ 0 h
  have := (virtualPeriodLift_add_monodromy_eq_iff τ 0 1).mp h1
  omega

/-! ### Section 5: The lattice `Γ_g + Γ_w`, the elliptic curve `E_τ`, and Cartesian diagram `(*)` -/

/-- The period pair `(2πi, 2πi / τ) = (2πi / τ) • (τ, 1)` generating the lattice `Γ_g + Γ_w`. -/
noncomputable def windingLatticePeriodPair (τ : ℍ) : PeriodPair :=
  Units.mk0 (2 * π * Complex.I / (τ : ℂ)) (two_pi_I_div_ne_zero τ) • τ.periodPair

@[simp]
theorem windingLatticePeriodPair_ω₁ (τ : ℍ) :
    (windingLatticePeriodPair τ).ω₁ = 2 * π * Complex.I := by
  simp [windingLatticePeriodPair, div_mul_cancel₀ _ τ.ne_zero]

@[simp]
theorem windingLatticePeriodPair_ω₂ (τ : ℍ) :
    (windingLatticePeriodPair τ).ω₂ = 2 * π * Complex.I / (τ : ℂ) := by
  simp [windingLatticePeriodPair]

/-- The sum `monodromyGroup ⊔ windingGroup τ` equals the lattice of `windingLatticePeriodPair τ`. -/
theorem monodromyGroup_sup_windingGroup_eq (τ : ℍ) :
    monodromyGroup ⊔ windingGroup τ = (windingLatticePeriodPair τ).lattice.toAddSubgroup := by
  ext x
  rw [AddSubgroup.mem_sup, Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice,
    windingLatticePeriodPair_ω₁, windingLatticePeriodPair_ω₂]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := mem_monodromyGroup_iff.mp ha
    obtain ⟨n, rfl⟩ := (mem_windingGroup_iff τ).mp hb
    exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m : ℂ) * (2 * π * Complex.I), mem_monodromyGroup_iff.mpr ⟨m, rfl⟩,
      (n : ℂ) * (2 * π * Complex.I / (τ : ℂ)), (mem_windingGroup_iff τ).mpr ⟨n, rfl⟩, rfl⟩

/-- The monodromy and winding groups have trivial intersection: `Γ_g ⊓ Γ_w = ⊥`. -/
theorem monodromyGroup_inf_windingGroup_eq_bot (τ : ℍ) :
    monodromyGroup ⊓ windingGroup τ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_inf] at hx
  obtain ⟨m, hm⟩ := mem_monodromyGroup_iff.mp hx.1
  obtain ⟨n, hn⟩ := (mem_windingGroup_iff τ).mp hx.2
  have heq : (m : ℂ) * (τ : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ (two_pi_I_div_ne_zero τ)
    calc
      (m : ℂ) * (τ : ℂ) * (2 * π * Complex.I / (τ : ℂ))
          = (m : ℂ) * (2 * π * Complex.I) := by
        rw [mul_assoc, mul_div_cancel₀ _ τ.ne_zero]
      _ = x := hm
      _ = (n : ℂ) * (2 * π * Complex.I / (τ : ℂ)) := hn.symm
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
    UpperHalfPlane.coe_im] at him
  have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.im_ne_zero
  have hm_int : m = 0 := by exact_mod_cast hm0
  rw [AddSubgroup.mem_bot, ← hm, hm_int, Int.cast_zero, zero_mul]

/-- The rescaled coordinate `u ↦ (τ / (2πi)) * u` sending the lattice `Γ_g + Γ_w` to `ℤ τ + ℤ`. -/
noncomputable def rescaledCoord (τ : ℍ) (u : ℂ) : ℂ :=
  (τ : ℂ) / (2 * π * Complex.I) * u

theorem rescaledCoord_def (τ : ℍ) (u : ℂ) :
    rescaledCoord τ u = (τ : ℂ) / (2 * π * Complex.I) * u := by
  rfl

@[simp]
theorem rescaledCoord_zero (τ : ℍ) : rescaledCoord τ 0 = 0 := by
  simp [rescaledCoord]

@[simp]
theorem rescaledCoord_add (τ : ℍ) (u v : ℂ) :
    rescaledCoord τ (u + v) = rescaledCoord τ u + rescaledCoord τ v := by
  simp [rescaledCoord, mul_add]

@[simp]
theorem rescaledCoord_neg (τ : ℍ) (u : ℂ) :
    rescaledCoord τ (-u) = -rescaledCoord τ u := by
  simp [rescaledCoord]

@[simp]
theorem rescaledCoord_sub (τ : ℍ) (u v : ℂ) :
    rescaledCoord τ (u - v) = rescaledCoord τ u - rescaledCoord τ v := by
  simp [rescaledCoord, mul_sub]

@[simp]
theorem rescaledCoord_two_pi_I (τ : ℍ) : rescaledCoord τ (2 * π * Complex.I) = τ := by
  simp [rescaledCoord, div_mul_cancel₀ _ Complex.two_pi_I_ne_zero]

@[simp]
theorem rescaledCoord_two_pi_I_div (τ : ℍ) :
    rescaledCoord τ (2 * π * Complex.I / (τ : ℂ)) = 1 := by
  rw [rescaledCoord_def, div_mul_div_comm, mul_comm (τ : ℂ) (2 * π * Complex.I),
    div_self (mul_ne_zero Complex.two_pi_I_ne_zero τ.ne_zero)]

theorem rescaledCoord_mem_lattice_iff (τ : ℍ) (u : ℂ) :
    rescaledCoord τ u ∈ τ.periodPair.lattice ↔ u ∈ monodromyGroup ⊔ windingGroup τ := by
  rw [monodromyGroup_sup_windingGroup_eq, Submodule.mem_toAddSubgroup,
    ← PeriodPair.mul_mem_lattice_smul_iff (L := τ.periodPair)
      (c := Units.mk0 (2 * π * Complex.I / (τ : ℂ)) (two_pi_I_div_ne_zero τ))]
  have hmul : ((Units.mk0 (2 * π * Complex.I / (τ : ℂ)) (two_pi_I_div_ne_zero τ) : ℂˣ) : ℂ) *
      rescaledCoord τ u = u := by
    simp only [Units.val_mk0, rescaledCoord_def]
    field_simp [Complex.two_pi_I_ne_zero, τ.ne_zero]
  rw [hmul]
  rfl

/-- The point map `ℂ → E_τ(ℂ)` given by `u ↦ τ.periodPair.weierstrassPoint (rescaledCoord τ u)`. -/
noncomputable def ellipticCurvePoint (τ : ℍ) (u : ℂ) :
    τ.periodPair.weierstrassCurve.toAffine.Point :=
  τ.periodPair.weierstrassPoint (rescaledCoord τ u)

theorem ellipticCurvePoint_def (τ : ℍ) (u : ℂ) :
    ellipticCurvePoint τ u = τ.periodPair.weierstrassPoint (rescaledCoord τ u) := by
  rfl

@[simp]
theorem ellipticCurvePoint_zero (τ : ℍ) : ellipticCurvePoint τ 0 = 0 := by
  simp [ellipticCurvePoint]

@[simp]
theorem ellipticCurvePoint_add (τ : ℍ) (u v : ℂ) :
    ellipticCurvePoint τ (u + v) = ellipticCurvePoint τ u + ellipticCurvePoint τ v := by
  simp [ellipticCurvePoint, PeriodPair.weierstrassPoint_add]

@[simp]
theorem ellipticCurvePoint_neg (τ : ℍ) (u : ℂ) :
    ellipticCurvePoint τ (-u) = -ellipticCurvePoint τ u := by
  simp [ellipticCurvePoint]

@[simp]
theorem ellipticCurvePoint_sub (τ : ℍ) (u v : ℂ) :
    ellipticCurvePoint τ (u - v) = ellipticCurvePoint τ u - ellipticCurvePoint τ v := by
  rw [sub_eq_add_neg, ellipticCurvePoint_add, ellipticCurvePoint_neg, sub_eq_add_neg]

@[simp]
theorem ellipticCurvePoint_eq_zero_iff (τ : ℍ) (u : ℂ) :
    ellipticCurvePoint τ u = 0 ↔ u ∈ monodromyGroup ⊔ windingGroup τ := by
  rw [ellipticCurvePoint_def, PeriodPair.weierstrassPoint_eq_zero_iff,
    rescaledCoord_mem_lattice_iff]

theorem ellipticCurvePoint_surjective (τ : ℍ) : Function.Surjective (ellipticCurvePoint τ) := by
  intro P
  obtain ⟨v, hv⟩ := τ.periodPair.weierstrassPoint_surjective P
  refine ⟨(2 * π * Complex.I / (τ : ℂ)) * v, ?_⟩
  rw [ellipticCurvePoint_def, rescaledCoord_def]
  have hmul : (τ : ℂ) / (2 * π * Complex.I) * ((2 * π * Complex.I / (τ : ℂ)) * v) = v := by
    field_simp [Complex.two_pi_I_ne_zero, τ.ne_zero]
  rwa [hmul]

/-- The point map `ellipticCurvePoint τ` bundled as an additive group homomorphism `ℂ →+ E_τ(ℂ)`. -/
noncomputable def ellipticCurveHom (τ : ℍ) : ℂ →+ τ.periodPair.weierstrassCurve.toAffine.Point where
  toFun := ellipticCurvePoint τ
  map_zero' := ellipticCurvePoint_zero τ
  map_add' := ellipticCurvePoint_add τ

@[simp]
theorem ellipticCurveHom_apply (τ : ℍ) (u : ℂ) :
    ellipticCurveHom τ u = ellipticCurvePoint τ u := by
  rfl

/-- The kernel of `ellipticCurveHom τ` is `monodromyGroup ⊔ windingGroup τ`. -/
theorem ker_ellipticCurveHom (τ : ℍ) :
    (ellipticCurveHom τ).ker = monodromyGroup ⊔ windingGroup τ := by
  ext u
  simp

/-- The group isomorphism `(ℂ ⧸ (Γ_g ⊔ Γ_w)) ≃+ E_τ(ℂ)` induced by `ellipticCurveHom τ`. -/
noncomputable def windingQuotientCurveEquiv (τ : ℍ) :
    (ℂ ⧸ (monodromyGroup ⊔ windingGroup τ)) ≃+ τ.periodPair.weierstrassCurve.toAffine.Point :=
  QuotientAddGroup.liftEquiv (monodromyGroup ⊔ windingGroup τ)
    (fun P ↦ by simpa using ellipticCurvePoint_surjective τ P) (ker_ellipticCurveHom τ).symm

@[simp]
theorem windingQuotientCurveEquiv_mk (τ : ℍ) (u : ℂ) :
    windingQuotientCurveEquiv τ (QuotientAddGroup.mk u) = ellipticCurvePoint τ u :=
  (QuotientAddGroup.liftEquiv_mk _ _ _ u).trans (ellipticCurveHom_apply τ u)

@[simp]
theorem windingQuotientCurveEquiv_symm_ellipticCurvePoint (τ : ℍ) (u : ℂ) :
    (windingQuotientCurveEquiv τ).symm (ellipticCurvePoint τ u) = QuotientAddGroup.mk u := by
  rw [AddEquiv.symm_apply_eq, windingQuotientCurveEquiv_mk]

/-- The induced quotient morphism `ℂ \ {0} → E_τ(ℂ)` from the domain `ℂ_z^×`, defined via
`Complex.log` and independent of the branch choice. -/
noncomputable def domainToEllipticCurve (τ : ℍ) (z : {z : ℂ // z ≠ 0}) :
    τ.periodPair.weierstrassCurve.toAffine.Point :=
  ellipticCurvePoint τ (Complex.log z.1)

theorem domainToEllipticCurve_def (τ : ℍ) (z : {z : ℂ // z ≠ 0}) :
    domainToEllipticCurve τ z = ellipticCurvePoint τ (Complex.log z.1) := by
  rfl

/-- `domainToEllipticCurve τ` is independent of the branch of `Log z`: any `u` with `exp u = z`
maps to the same point of `E_τ(ℂ)`. -/
theorem domainToEllipticCurve_eq_of_exp_eq (τ : ℍ) {z : {z : ℂ // z ≠ 0}} {u : ℂ}
    (hu : Complex.exp u = z.1) :
    domainToEllipticCurve τ z = ellipticCurvePoint τ u := by
  have hexp : Complex.exp (Complex.log z.1) = Complex.exp u := by
    rw [Complex.exp_log z.2, hu]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hsub : Complex.log z.1 - u ∈ monodromyGroup ⊔ windingGroup τ := by
    refine AddSubgroup.mem_sup_left (mem_monodromyGroup_iff.mpr ⟨n, ?_⟩)
    linear_combination -hn
  have hpt : ellipticCurvePoint τ (Complex.log z.1 - u) = 0 :=
    (ellipticCurvePoint_eq_zero_iff τ _).mpr hsub
  rw [domainToEllipticCurve_def, show Complex.log z.1 = (Complex.log z.1 - u) + u by ring,
    ellipticCurvePoint_add, hpt, zero_add]

@[simp]
theorem domainToEllipticCurve_exp (τ : ℍ) (u : ℂ) :
    domainToEllipticCurve τ ⟨Complex.exp u, Complex.exp_ne_zero u⟩ = ellipticCurvePoint τ u :=
  domainToEllipticCurve_eq_of_exp_eq τ rfl

/-- The induced quotient morphism `ℂ \ {0} → E_τ(ℂ)` from the range `ℂ_w^×`, defined via
`Complex.log w / τ` and independent of the branch choice. -/
noncomputable def rangeToEllipticCurve (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    τ.periodPair.weierstrassCurve.toAffine.Point :=
  ellipticCurvePoint τ (Complex.log w.1 / (τ : ℂ))

theorem rangeToEllipticCurve_def (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    rangeToEllipticCurve τ w = ellipticCurvePoint τ (Complex.log w.1 / (τ : ℂ)) := by
  rfl

/-- `rangeToEllipticCurve τ` is independent of the choice of lift `u` satisfying
`virtualPeriodLift τ u = w`. -/
theorem rangeToEllipticCurve_eq_of_virtualPeriodLift_eq (τ : ℍ) {w : {w : ℂ // w ≠ 0}} {u : ℂ}
    (hu : virtualPeriodLift τ u = w.1) :
    rangeToEllipticCurve τ w = ellipticCurvePoint τ u := by
  have hlift : virtualPeriodLift τ (Complex.log w.1 / (τ : ℂ)) = virtualPeriodLift τ u := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w.2, hu]
  have hsub : Complex.log w.1 / (τ : ℂ) - u ∈ monodromyGroup ⊔ windingGroup τ :=
    AddSubgroup.mem_sup_right ((virtualPeriodLift_eq_iff τ).mp hlift)
  have hpt : ellipticCurvePoint τ (Complex.log w.1 / (τ : ℂ) - u) = 0 :=
    (ellipticCurvePoint_eq_zero_iff τ _).mpr hsub
  rw [rangeToEllipticCurve_def,
    show Complex.log w.1 / (τ : ℂ) = (Complex.log w.1 / (τ : ℂ) - u) + u by ring,
    ellipticCurvePoint_add, hpt, zero_add]

@[simp]
theorem rangeToEllipticCurve_virtualPeriodLift (τ : ℍ) (u : ℂ) :
    rangeToEllipticCurve τ ⟨virtualPeriodLift τ u, virtualPeriodLift_ne_zero τ u⟩ =
      ellipticCurvePoint τ u :=
  rangeToEllipticCurve_eq_of_virtualPeriodLift_eq τ rfl

/-- `rangeToEllipticCurve τ` is invariant under multiplication by `q ^ n` (`n : ℤ`). -/
theorem rangeToEllipticCurve_zpow_mul_monodromyMultiplier (τ : ℍ) (w : {w : ℂ // w ≠ 0})
    (n : ℤ) :
    rangeToEllipticCurve τ
      ⟨monodromyMultiplier τ ^ n * w.1,
        mul_ne_zero (zpow_ne_zero n (monodromyMultiplier_ne_zero τ)) w.2⟩ =
      rangeToEllipticCurve τ w := by
  let u : ℂ := Complex.log w.1 / (τ : ℂ)
  have hu : virtualPeriodLift τ u = w.1 := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w.2]
  have hlift : virtualPeriodLift τ (u + 2 * π * Complex.I * n) =
      monodromyMultiplier τ ^ n * w.1 := by
    rw [virtualPeriodLift_add_monodromy, hu]
  rw [rangeToEllipticCurve_eq_of_virtualPeriodLift_eq τ hlift,
    rangeToEllipticCurve_eq_of_virtualPeriodLift_eq τ hu, ellipticCurvePoint_add]
  have hmem : 2 * π * Complex.I * n ∈ monodromyGroup ⊔ windingGroup τ :=
    AddSubgroup.mem_sup_left (mem_monodromyGroup_iff.mpr ⟨n, mul_comm _ _⟩)
  rw [(ellipticCurvePoint_eq_zero_iff τ _).mpr hmem, add_zero]

/-- `rangeToEllipticCurve τ` is invariant under multiplication by `q = exp (2πi τ)`. -/
theorem rangeToEllipticCurve_mul_monodromyMultiplier (τ : ℍ) (w : {w : ℂ // w ≠ 0}) :
    rangeToEllipticCurve τ
      ⟨monodromyMultiplier τ * w.1, mul_ne_zero (monodromyMultiplier_ne_zero τ) w.2⟩ =
      rangeToEllipticCurve τ w := by
  simpa only [zpow_one] using rangeToEllipticCurve_zpow_mul_monodromyMultiplier τ w 1

/-- Two points of `ℂ \ {0}` have the same image under `rangeToEllipticCurve τ` if and only if they
lie in the same `q^ℤ`-orbit. -/
theorem rangeToEllipticCurve_eq_iff (τ : ℍ) (w₁ w₂ : {w : ℂ // w ≠ 0}) :
    rangeToEllipticCurve τ w₁ = rangeToEllipticCurve τ w₂ ↔
      ∃ n : ℤ, w₁.1 = monodromyMultiplier τ ^ n * w₂.1 := by
  constructor
  · intro h
    let u₁ : ℂ := Complex.log w₁.1 / (τ : ℂ)
    let u₂ : ℂ := Complex.log w₂.1 / (τ : ℂ)
    have hu₁ : virtualPeriodLift τ u₁ = w₁.1 := by
      rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w₁.2]
    have hu₂ : virtualPeriodLift τ u₂ = w₂.1 := by
      rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w₂.2]
    have hker : u₁ - u₂ ∈ monodromyGroup ⊔ windingGroup τ := by
      rw [← ellipticCurvePoint_eq_zero_iff, ellipticCurvePoint_sub,
        ← rangeToEllipticCurve_def, ← rangeToEllipticCurve_def, h, sub_self]
    obtain ⟨g, hg, v, hv, hgv⟩ := AddSubgroup.mem_sup.mp hker
    obtain ⟨n, hn⟩ := mem_monodromyGroup_iff.mp hg
    refine ⟨n, ?_⟩
    have hu : u₁ = (u₂ + 2 * π * Complex.I * n) + v := by
      rw [← mul_comm (n : ℂ), hn]
      linear_combination -hgv
    calc
      w₁.1 = virtualPeriodLift τ u₁ := hu₁.symm
      _ = virtualPeriodLift τ ((u₂ + 2 * π * Complex.I * n) + v) := by rw [hu]
      _ = virtualPeriodLift τ (u₂ + 2 * π * Complex.I * n) :=
        virtualPeriodLift_add_winding τ _ hv
      _ = monodromyMultiplier τ ^ n * w₂.1 := by
        rw [virtualPeriodLift_add_monodromy, hu₂]
  · rintro ⟨n, hn⟩
    have hw : w₁ = ⟨monodromyMultiplier τ ^ n * w₂.1,
        mul_ne_zero (zpow_ne_zero n (monodromyMultiplier_ne_zero τ)) w₂.2⟩ := Subtype.ext hn
    rw [hw]
    exact rangeToEllipticCurve_zpow_mul_monodromyMultiplier τ w₂ n

/-- `domainToEllipticCurve τ` is invariant under the multiplicative action of `exp (Γ_w)`. -/
theorem domainToEllipticCurve_mul_winding (τ : ℍ) (z : {z : ℂ // z ≠ 0}) {v : ℂ}
    (hv : v ∈ windingGroup τ) :
    domainToEllipticCurve τ
      ⟨Complex.exp v * z.1, mul_ne_zero (Complex.exp_ne_zero v) z.2⟩ =
      domainToEllipticCurve τ z := by
  have hlift : Complex.exp (v + Complex.log z.1) = Complex.exp v * z.1 := by
    rw [Complex.exp_add, Complex.exp_log z.2]
  rw [domainToEllipticCurve_eq_of_exp_eq τ hlift, domainToEllipticCurve_def,
    ellipticCurvePoint_add, (ellipticCurvePoint_eq_zero_iff τ v).mpr (AddSubgroup.mem_sup_right hv),
    zero_add]

/-- Two points of `ℂ \ {0}` have the same image under `domainToEllipticCurve τ` if and only if they
differ multiplicatively by an element of `exp (Γ_w)`. -/
theorem domainToEllipticCurve_eq_iff (τ : ℍ) (z₁ z₂ : {z : ℂ // z ≠ 0}) :
    domainToEllipticCurve τ z₁ = domainToEllipticCurve τ z₂ ↔
      ∃ v ∈ windingGroup τ, z₁.1 = Complex.exp v * z₂.1 := by
  constructor
  · intro h
    have hker : Complex.log z₁.1 - Complex.log z₂.1 ∈ monodromyGroup ⊔ windingGroup τ := by
      rw [← ellipticCurvePoint_eq_zero_iff, ellipticCurvePoint_sub,
        ← domainToEllipticCurve_def, ← domainToEllipticCurve_def, h, sub_self]
    obtain ⟨g, hg, v, hv, hgv⟩ := AddSubgroup.mem_sup.mp hker
    refine ⟨v, hv, ?_⟩
    have hz : Complex.log z₁.1 = (v + Complex.log z₂.1) + g := by
      linear_combination -hgv
    obtain ⟨n, hn⟩ := mem_monodromyGroup_iff.mp hg
    calc
      z₁.1 = Complex.exp (Complex.log z₁.1) := (Complex.exp_log z₁.2).symm
      _ = Complex.exp ((v + Complex.log z₂.1) + g) := by rw [hz]
      _ = Complex.exp (v + Complex.log z₂.1) * Complex.exp g := Complex.exp_add _ _
      _ = Complex.exp v * z₂.1 := by
        rw [← hn, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
          Complex.exp_log z₂.2]
  · rintro ⟨v, hv, hz⟩
    have hz' : z₁ = ⟨Complex.exp v * z₂.1, mul_ne_zero (Complex.exp_ne_zero v) z₂.2⟩ :=
      Subtype.ext hz
    rw [hz']
    exact domainToEllipticCurve_mul_winding τ z₂ hv

/-- Diagram `(*)` is Cartesian: whenever `w, z ∈ ℂ \ {0}` map to the same point of `E_τ(ℂ)` under
`rangeToEllipticCurve τ` and `domainToEllipticCurve τ`, there exists a unique common lift `u ∈ ℂ`
with `virtualPeriodLift τ u = w` and `exp u = z`. -/
theorem diagram_cartesian (τ : ℍ) (w z : {x : ℂ // x ≠ 0}) :
    rangeToEllipticCurve τ w = domainToEllipticCurve τ z →
      ∃! u : ℂ, virtualPeriodLift τ u = w.1 ∧ Complex.exp u = z.1 := by
  intro heq
  let u₁ : ℂ := Complex.log w.1 / (τ : ℂ)
  let u₂ : ℂ := Complex.log z.1
  have hu₁ : virtualPeriodLift τ u₁ = w.1 := by
    rw [virtualPeriodLift_def, mul_div_cancel₀ _ τ.ne_zero, Complex.exp_log w.2]
  have hu₂ : Complex.exp u₂ = z.1 := Complex.exp_log z.2
  have hker : u₁ - u₂ ∈ monodromyGroup ⊔ windingGroup τ := by
    rw [← ellipticCurvePoint_eq_zero_iff, ellipticCurvePoint_sub,
      ← rangeToEllipticCurve_def, ← domainToEllipticCurve_def, heq, sub_self]
  obtain ⟨g, hg, v, hv, hgv⟩ := AddSubgroup.mem_sup.mp hker
  let u : ℂ := u₁ + (-v)
  have hu_eq : u = u₂ + g := by
    dsimp only [u]
    linear_combination -hgv
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · rw [virtualPeriodLift_add_winding τ u₁ (AddSubgroup.neg_mem _ hv), hu₁]
  · obtain ⟨n, hn⟩ := mem_monodromyGroup_iff.mp hg
    rw [hu_eq, Complex.exp_add, ← hn, Complex.exp_int_mul_two_pi_mul_I, mul_one, hu₂]
  · intro u' ⟨hw', hz'⟩
    have h1 : u' - u ∈ windingGroup τ := by
      rw [← virtualPeriodLift_eq_iff, hw', virtualPeriodLift_add_winding τ u₁
        (AddSubgroup.neg_mem _ hv), hu₁]
    have h2 : u' - u ∈ monodromyGroup := by
      have hexp : Complex.exp (u' - u) = 1 := by
        rw [Complex.exp_sub, hz', hu_eq, Complex.exp_add]
        obtain ⟨n, hn⟩ := mem_monodromyGroup_iff.mp hg
        rw [← hn, Complex.exp_int_mul_two_pi_mul_I, mul_one, hu₂, div_self z.2]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
      exact mem_monodromyGroup_iff.mpr ⟨n, hn.symm⟩
    have hbot : u' - u ∈ monodromyGroup ⊓ windingGroup τ := AddSubgroup.mem_inf.mpr ⟨h2, h1⟩
    rw [monodromyGroup_inf_windingGroup_eq_bot, AddSubgroup.mem_bot] at hbot
    exact sub_eq_zero.mp hbot

/-! ### Non-vacuity and concrete witnesses on the slit plane, `τ = i`, and `τ = 1 + i` -/

/-- The principal branch `z ↦ exp (τ * log z)` is a genuine solution to the virtual period ODE on
the slit plane `Complex.slitPlane` for every `τ ∈ ℍ`. -/
theorem isVirtualPeriodSolution_slitPlane (τ : ℍ) :
    IsVirtualPeriodSolution τ Complex.slitPlane
      (fun z ↦ Complex.exp ((τ : ℂ) * Complex.log z)) := by
  intro z hz _
  have hlog : HasDerivAt (fun x : ℂ ↦ (τ : ℂ) * Complex.log x) ((τ : ℂ) * z⁻¹) z :=
    (Complex.hasDerivAt_log hz).const_mul (τ : ℂ)
  have hexp := (Complex.hasDerivAt_exp ((τ : ℂ) * Complex.log z)).comp z hlog
  exact hexp.congr_deriv (by rw [div_eq_mul_inv]; ring)

/-- Concrete non-vacuity witness at `τ = UpperHalfPlane.I`: `2πi / i = 2π ∈ ℝ_{>0}`, `‖q‖ < 1`,
`ellipticCurvePoint UpperHalfPlane.I (π * i) ≠ 0`, and `diagram_cartesian` reconciles distinct
branch choices `Complex.log (-1) / i = π` and `Complex.log (exp (3π)) = 3π` at `u = 3π`. -/
theorem witness_upperHalfPlaneI :
    0 < (2 * π * Complex.I / (UpperHalfPlane.I : ℂ)).re ∧
      (2 * π * Complex.I / (UpperHalfPlane.I : ℂ)).im = 0 ∧
      ‖monodromyMultiplier UpperHalfPlane.I‖ < 1 ∧
      ellipticCurvePoint UpperHalfPlane.I (π * Complex.I) ≠ 0 ∧
      ∃! u : ℂ, virtualPeriodLift UpperHalfPlane.I u = -1 ∧
        Complex.exp u = Complex.exp (3 * π) := by
  have hre : 0 < (2 * π * Complex.I / (UpperHalfPlane.I : ℂ)).re :=
    re_two_pi_I_div_pos UpperHalfPlane.I
  have him : (2 * π * Complex.I / (UpperHalfPlane.I : ℂ)).im = 0 :=
    (im_two_pi_I_div_eq_zero_iff UpperHalfPlane.I).mpr UpperHalfPlane.I_re
  have hq : ‖monodromyMultiplier UpperHalfPlane.I‖ < 1 :=
    norm_monodromyMultiplier_lt_one UpperHalfPlane.I
  have hpt_ne : ellipticCurvePoint UpperHalfPlane.I (π * Complex.I) ≠ 0 := by
    intro h0
    rw [ellipticCurvePoint_eq_zero_iff, ← rescaledCoord_mem_lattice_iff] at h0
    have hval : rescaledCoord UpperHalfPlane.I (π * Complex.I) =
        UpperHalfPlane.I.periodPair.ω₁ / 2 := by
      rw [rescaledCoord_def, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.coe_I]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]
    rw [hval] at h0
    exact UpperHalfPlane.I.periodPair.ω₁_div_two_notMem_lattice h0
  have heq :
      rangeToEllipticCurve UpperHalfPlane.I ⟨-1, by norm_num⟩ =
        domainToEllipticCurve UpperHalfPlane.I
          ⟨Complex.exp (3 * π), Complex.exp_ne_zero _⟩ := by
    have hv : virtualPeriodLift UpperHalfPlane.I (3 * π) = -1 := by
      rw [virtualPeriodLift_def, UpperHalfPlane.coe_I,
        show Complex.I * (3 * (π : ℂ)) = π * Complex.I + 2 * π * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]
    rw [rangeToEllipticCurve_eq_of_virtualPeriodLift_eq UpperHalfPlane.I hv,
      domainToEllipticCurve_exp]
  exact ⟨hre, him, hq, hpt_ne, diagram_cartesian UpperHalfPlane.I _ _ heq⟩

/-- Concrete non-vacuity witness at `τ₁ = 1 + i`: `2πi / τ₁ = π + πi` has strictly positive real
part and nonzero imaginary part (illustrating why `2πi / τ ∈ ℝ_{>0}` fails off the imaginary axis),
`‖q‖ < 1`, `ellipticCurvePoint τ₁ (π * i) ≠ 0`, and `diagram_cartesian` holds on a non-identity
point of `E_{1+i}`. -/
theorem witness_oneAddI :
    let τ₁ : ℍ := UpperHalfPlane.mk (1 + Complex.I) (by simp)
    0 < (2 * π * Complex.I / (τ₁ : ℂ)).re ∧
      (2 * π * Complex.I / (τ₁ : ℂ)).im ≠ 0 ∧
      ‖monodromyMultiplier τ₁‖ < 1 ∧
      ellipticCurvePoint τ₁ (π * Complex.I) ≠ 0 ∧
      ∃! u : ℂ, virtualPeriodLift τ₁ u = virtualPeriodLift τ₁ (π * Complex.I) ∧
        Complex.exp u = -Complex.exp (2 * π * Complex.I / (τ₁ : ℂ)) := by
  intro τ₁
  have hre : 0 < (2 * π * Complex.I / (τ₁ : ℂ)).re := re_two_pi_I_div_pos τ₁
  have him : (2 * π * Complex.I / (τ₁ : ℂ)).im ≠ 0 := by
    rw [ne_eq, im_two_pi_I_div_eq_zero_iff]
    simp [τ₁]
  have hq : ‖monodromyMultiplier τ₁‖ < 1 := norm_monodromyMultiplier_lt_one τ₁
  have hpt_ne : ellipticCurvePoint τ₁ (π * Complex.I) ≠ 0 := by
    intro h0
    rw [ellipticCurvePoint_eq_zero_iff, ← rescaledCoord_mem_lattice_iff] at h0
    have hval : rescaledCoord τ₁ (π * Complex.I) = τ₁.periodPair.ω₁ / 2 := by
      rw [rescaledCoord_def, UpperHalfPlane.periodPair_ω₁]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]
    rw [hval] at h0
    exact τ₁.periodPair.ω₁_div_two_notMem_lattice h0
  have heq :
      rangeToEllipticCurve τ₁
          ⟨virtualPeriodLift τ₁ (π * Complex.I), virtualPeriodLift_ne_zero _ _⟩ =
        domainToEllipticCurve τ₁
          ⟨-Complex.exp (2 * π * Complex.I / (τ₁ : ℂ)),
            neg_ne_zero.mpr (Complex.exp_ne_zero _)⟩ := by
    have hexp : Complex.exp (π * Complex.I + 2 * π * Complex.I / (τ₁ : ℂ)) =
        -Complex.exp (2 * π * Complex.I / (τ₁ : ℂ)) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    have hzero : ellipticCurvePoint τ₁ (2 * π * Complex.I / (τ₁ : ℂ)) = 0 :=
      (ellipticCurvePoint_eq_zero_iff τ₁ _).mpr
        (AddSubgroup.mem_sup_right ((mem_windingGroup_iff τ₁).mpr ⟨1, by simp⟩))
    rw [rangeToEllipticCurve_virtualPeriodLift,
      domainToEllipticCurve_eq_of_exp_eq τ₁ hexp, ellipticCurvePoint_add, hzero, add_zero]
  exact ⟨hre, him, hq, hpt_ne, diagram_cartesian τ₁ _ _ heq⟩

end Papers.arxiv_2510_04558
