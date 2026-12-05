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

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2507_00399.AffineDimension
public import Papers.arxiv_2507_00399.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Torus Pontryagin Duality and Haar Box Integration

This module establishes Pontryagin duality $\mathbb{T}^d \cong \widehat{\mathbb{Z}^d}$ on the
flat torus `Torus d = Fin d → AddCircle (2 * Real.pi)`, its normalized probability Haar measure
`torusHaar d`, the Haar box change-of-variables formula `setIntegral_torusBox_eq`, and the
Euclidean Fourier transform `fourierTransformIntVec` for Evan Randles and Yutong Yan,
*"The predicable dance of random walk: local limit theorems on finitely-generated abelian groups"*,
`arXiv:2507.00399v1`, under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_00399

open MeasureTheory Multiplicative
open scoped BigOperators ENNReal MeasureTheory Real Topology

/-! ### Torus Pontryagin Duality (`\mathbb{T}^d` ↔ `\widehat{\mathbb{Z}^d}`) -/
/-- Positivity witness `0 < 2 * Real.pi` enabling `AddCircle.haarAddCircle` on
`AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
/-- The `d`-dimensional flat torus `\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d`. -/
abbrev Torus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)
/-- Canonical quotient projection `\mathbb{R}^d \to \mathbb{T}^d` coordinatewise modulo `2π`. -/
def realToTorus {d : ℕ} (u : Fin d → ℝ) : Torus d :=
  fun i ↦ (u i : AddCircle (2 * Real.pi))
theorem realToTorus_def {d : ℕ} (u : Fin d → ℝ) :
    realToTorus u = fun i ↦ (u i : AddCircle (2 * Real.pi)) := by rfl
@[simp] theorem realToTorus_apply {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    realToTorus u i = (u i : AddCircle (2 * Real.pi)) := by rfl
@[simp] theorem realToTorus_zero (d : ℕ) : realToTorus (0 : Fin d → ℝ) = 0 := by ext i; simp
@[simp] theorem realToTorus_add {d : ℕ} (u v : Fin d → ℝ) :
    realToTorus (u + v) = realToTorus u + realToTorus v := by ext i; simp
@[simp] theorem realToTorus_neg {d : ℕ} (u : Fin d → ℝ) :
    realToTorus (-u) = -realToTorus u := by ext i; simp
@[simp] theorem realToTorus_sub {d : ℕ} (u v : Fin d → ℝ) :
    realToTorus (u - v) = realToTorus u - realToTorus v := by ext i; simp
/-- Coordinatewise projection `realToTorus : (Fin d → ℝ) → Torus d` is continuous. -/
theorem continuous_realToTorus (d : ℕ) : Continuous (realToTorus (d := d)) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply i)
/-- Normalized probability Haar measure `(d\eta / 2\pi)^d` on `Torus d`. -/
def torusHaar (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := 2 * Real.pi)
theorem torusHaar_def (d : ℕ) :
    torusHaar d = Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle (T := 2 * Real.pi) := by rfl
/-- `torusHaar d` is a probability measure on `Torus d`. -/
scoped instance instIsProbabilityMeasureTorusHaar (d : ℕ) :
    IsProbabilityMeasure (torusHaar d) := by rw [torusHaar_def]; infer_instance
/-- `torusHaar d` is translation-invariant on `Torus d`. -/
scoped instance instIsAddLeftInvariantTorusHaar (d : ℕ) :
    (torusHaar d).IsAddLeftInvariant := ⟨fun η₀ ↦ (Measure.pi_eq fun s hs ↦ by
  have hpre : (η₀ + ·) ⁻¹' Set.univ.pi s = Set.univ.pi fun i ↦ (η₀ i + ·) ⁻¹' s i := by
    ext η; simp
  rw [Measure.map_apply (measurable_const_add η₀) (MeasurableSet.univ_pi hs), hpre, torusHaar_def,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap := congrArg (fun μ : Measure (AddCircle (2 * Real.pi)) ↦ μ (s i))
    (map_add_left_eq_self (AddCircle.haarAddCircle (T := 2 * Real.pi)) (η₀ i))
  rwa [Measure.map_apply (measurable_const_add (η₀ i)) (hs i)] at hmap).symm⟩
private def torusDualToFun (d : ℕ) (η : Multiplicative (Torus d)) :
    PontryaginDual (Multiplicative (Fin d → ℤ)) where
  toFun b := ∏ i : Fin d, AddCircle.homeomorphCircle' (η.toAdd i) ^ (b.toAdd i)
  map_one' := by simp
  map_mul' b₁ b₂ := by simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib]
  continuous_toFun := continuous_of_discreteTopology
@[simp] private lemma torusDualToFun_apply (d : ℕ) (η : Multiplicative (Torus d))
    (b : Multiplicative (Fin d → ℤ)) :
    torusDualToFun d η b =
      ∏ i : Fin d, AddCircle.homeomorphCircle' (η.toAdd i) ^ (b.toAdd i) := rfl
/-- Topological group isomorphism between `Multiplicative (Torus d)` and
`PontryaginDual (Multiplicative (Fin d → ℤ))` sending `η` to `b ↦ ∏ i, e^{i η_i b_i}`. -/
def torusDualEquiv (d : ℕ) :
    Multiplicative (Torus d) ≃ₜ* PontryaginDual (Multiplicative (Fin d → ℤ)) where
  toFun := torusDualToFun d
  invFun χ := ofAdd fun i : Fin d ↦
    AddCircle.homeomorphCircle'.symm (χ (ofAdd ((Pi.single i 1 : Fin d → ℤ))))
  left_inv η := by
    apply toAdd.injective; ext i; simp only [toAdd_ofAdd, torusDualToFun_apply]
    have hprod : (∏ j : Fin d,
        AddCircle.homeomorphCircle' (η.toAdd j) ^ ((Pi.single i 1 : Fin d → ℤ) j)) =
          AddCircle.homeomorphCircle' (η.toAdd i) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod, AddCircle.homeomorphCircle'.symm_apply_apply]
  right_inv χ := PontryaginDual.ext fun b ↦ by
    rw [torusDualToFun_apply]; dsimp only [toAdd_ofAdd]
    simp_rw [Homeomorph.apply_symm_apply]
    have hb : b = ∏ i : Fin d, (ofAdd ((Pi.single i 1 : Fin d → ℤ))) ^ (b.toAdd i) := by
      apply toAdd.injective; rw [toAdd_prod]; ext j
      simp [toAdd_zpow, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hb, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (map_zpow χ _ _).symm
  map_mul' η₁ η₂ := PontryaginDual.ext fun b ↦ by
    change torusDualToFun d (η₁ * η₂) b = torusDualToFun d η₁ b * torusDualToFun d η₂ b
    simp only [torusDualToFun_apply, toAdd_mul, Pi.add_apply]
    have hmul (i : Fin d) : AddCircle.homeomorphCircle' (η₁.toAdd i + η₂.toAdd i) =
        AddCircle.homeomorphCircle' (η₁.toAdd i) * AddCircle.homeomorphCircle' (η₂.toAdd i) :=
      Real.Angle.toCircle_add (η₁.toAdd i) (η₂.toAdd i)
    simp_rw [hmul, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
      continuous_prod_of_discrete_right.mpr fun b ↦ by
        change Continuous fun η : Multiplicative (Torus d) ↦
          ∏ i : Fin d, AddCircle.homeomorphCircle' (η.toAdd i) ^ (b.toAdd i)
        fun_prop
  continuous_invFun :=
    continuous_ofAdd.comp <| continuous_pi fun i ↦
      AddCircle.homeomorphCircle'.symm.continuous.comp
        (continuous_eval_const (F := Multiplicative (Fin d → ℤ) →ₜ* Circle)
          (ofAdd ((Pi.single i 1 : Fin d → ℤ))))
@[simp] theorem torusDualEquiv_apply {d : ℕ} (η : Multiplicative (Torus d))
    (b : Multiplicative (Fin d → ℤ)) :
    torusDualEquiv d η b =
      ∏ i : Fin d, AddCircle.homeomorphCircle' (η.toAdd i) ^ (b.toAdd i) := by rfl
private lemma circle_exp_int_mul (x : ℝ) (n : ℤ) :
    Circle.exp x ^ n = Circle.exp ((n : ℝ) * x) := by
  induction n using Int.induction_on with
  | zero => simp [Circle.exp_zero]
  | succ k ih => rw [zpow_add, zpow_one, ih, ← Circle.exp_add]; push_cast; ring_nf
  | pred k ih =>
    rw [zpow_sub, zpow_one, ih, ← Circle.exp_neg, ← Circle.exp_add]; push_cast; ring_nf
private lemma prod_circle_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, Circle.exp (f i)) = Circle.exp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Circle.exp_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Circle.exp_add]
/-- Evaluating `torusDualEquiv d (ofAdd (realToTorus u))` at `b ∈ ℤ^d` yields `e^{i (u · b)}`. -/
@[simp] theorem charEval_torusDualEquiv_realToTorus {d : ℕ} (u : Fin d → ℝ) (b : Fin d → ℤ) :
    charEval (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) b =
      Complex.exp (Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ)) := by
  rw [charEval_def, torusDualEquiv_apply]
  simp only [toAdd_ofAdd, realToTorus_apply, AddCircle.homeomorphCircle'_apply_mk,
    circle_exp_int_mul]
  rw [prod_circle_exp, Circle.coe_exp]
  congr 1; simp [dotProduct, Complex.ofReal_sum, Finset.mul_sum, mul_comm]
/-- Pushforward of `torusHaar d` along `torusDualEquiv d ∘ ofAdd` equals `TauCeti.haarProb` on
`PontryaginDual (Multiplicative (Fin d → ℤ))`. -/
theorem map_torusDualEquiv_torusHaar (d : ℕ) :
    (torusHaar d).map (torusDualEquiv d ∘ Multiplicative.ofAdd) =
      TauCeti.haarProb (PontryaginDual (Multiplicative (Fin d → ℤ))) := by
  set φ : Torus d → PontryaginDual (Multiplicative (Fin d → ℤ)) :=
    torusDualEquiv d ∘ Multiplicative.ofAdd
  have hφ_meas : Measurable φ := ((torusDualEquiv d).continuous.comp continuous_ofAdd).measurable
  have : ((torusHaar d).map φ).IsMulLeftInvariant := ⟨fun χ ↦ by
    let η₀ : Torus d := toAdd ((torusDualEquiv d).symm χ)
    have hcomp : (χ * ·) ∘ φ = φ ∘ (η₀ + ·) := funext fun η ↦ by simp [φ, η₀, ofAdd_add, map_mul]
    rw [Measure.map_map (measurable_const_mul χ) hφ_meas, hcomp,
      ← Measure.map_map hφ_meas (measurable_const_add η₀),
      map_add_left_eq_self (torusHaar d) η₀]⟩
  exact Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _
    (by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; simp)
/-- Centered open cube `(-\delta, \delta)^d` in `\mathbb{R}^d`. -/
def euclidBox (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-δ) δ
theorem euclidBox_def (d : ℕ) (δ : ℝ) :
    euclidBox d δ = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-δ) δ := by rfl
@[simp] theorem mem_euclidBox {d : ℕ} {δ : ℝ} {u : Fin d → ℝ} :
    u ∈ euclidBox d δ ↔ ∀ i : Fin d, u i ∈ Set.Ioo (-δ) δ := by simp [euclidBox]
/-- Centered open box `realToTorus '' (-\delta, \delta)^d` around `0` in `Torus d`. -/
def torusBox (d : ℕ) (δ : ℝ) : Set (Torus d) := realToTorus '' euclidBox d δ
theorem torusBox_def (d : ℕ) (δ : ℝ) : torusBox d δ = realToTorus '' euclidBox d δ := by rfl
private lemma torusBox_eq_pi (d : ℕ) (δ : ℝ) :
    torusBox d δ =
      Set.pi Set.univ fun _ : Fin d ↦ ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-δ) δ := by
  ext η; simp only [torusBox, Set.mem_image, mem_euclidBox, Set.mem_univ_pi]
  exact ⟨fun ⟨u, hu, hη⟩ i ↦ ⟨u i, hu i, congrFun hη i⟩, fun h ↦
    let ⟨u, hu⟩ := Classical.axiomOfChoice h; ⟨u, fun i ↦ (hu i).1, funext fun i ↦ (hu i).2⟩⟩
/-- Every box `torusBox d δ` is open in `Torus d`. -/
theorem isOpen_torusBox {d : ℕ} {δ : ℝ} : IsOpen (torusBox d δ) := by
  rw [torusBox_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
/-- `0` belongs to `torusBox d δ` whenever `0 < δ`. -/
theorem zero_mem_torusBox {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) : (0 : Torus d) ∈ torusBox d δ :=
  ⟨0, fun _ _ ↦ ⟨neg_lt_zero.mpr hδ0, hδ0⟩, realToTorus_zero d⟩
/-- `realToTorus` is injective on `euclidBox d δ` whenever `δ ≤ Real.pi`. -/
theorem injOn_realToTorus_euclidBox {d : ℕ} {δ : ℝ} (hδπ : δ ≤ Real.pi) :
    Set.InjOn (realToTorus (d := d)) (euclidBox d δ) := fun u hu v hv huv ↦ funext fun i ↦ by
  have hmem {x : ℝ} (hx : x ∈ Set.Ioo (-δ) δ) : x ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (mem_euclidBox.mp hu i))
    (hmem (mem_euclidBox.mp hv i))).mp (congrFun huv i)
private lemma haarAddCircle_restrict_image_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi) :
    (AddCircle.haarAddCircle (T := 2 * Real.pi)).restrict
        (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-δ) δ) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ •
        (volume.restrict (Set.Ioo (-δ) δ)).map ((↑) : ℝ → AddCircle (2 * Real.pi)) := by
  have hπ0 : 0 < Real.pi := lt_of_lt_of_le hδ0 hδπ
  set q : ℝ → AddCircle (2 * Real.pi) := (↑)
  set I : Set ℝ := Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  have hq_meas : Measurable q := AddCircle.measurable_mk'
  have hvol_eq : (volume : Measure (AddCircle (2 * Real.pi))) = (volume.restrict I).map q :=
    (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).map_eq.symm
  have ht_open : IsOpen (q '' Set.Ioo (-δ) δ) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hpre : q ⁻¹' (q '' Set.Ioo (-δ) δ) ∩ I = Set.Ioo (-δ) δ := Set.ext fun x ↦
    ⟨fun ⟨⟨y, hy, hyx⟩, hxI⟩ ↦ by
      have hyI : y ∈ I := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rwa [← (AddCircle.coe_eq_coe_iff_of_mem_Ioc hyI hxI).mp hyx],
     fun hx ↦ ⟨⟨x, hx, rfl⟩, ⟨by linarith [hx.1, hπ0], by linarith [hx.2, hπ0]⟩⟩⟩
  rw [AddCircle.haarAddCircle_eq_smul_volume, Measure.restrict_smul, hvol_eq,
    Measure.restrict_map hq_meas ht_open.measurableSet,
    Measure.restrict_restrict (hq_meas ht_open.measurableSet), hpre]
/-- Change-of-variables formula converting a Haar box integral on `torusBox d δ` into a Euclidean
box integral on `euclidBox d δ`. -/
theorem setIntegral_torusBox_eq {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ ≤ Real.pi)
    {F : Torus d → ℂ} (hF : ContinuousOn F (torusBox d δ)) :
    ∫ η in torusBox d δ, F η ∂(torusHaar d) =
      (2 * Real.pi) ^ (-(d : ℝ)) • ∫ u in euclidBox d δ, F (realToTorus u) := by
  let t₁ : Set (AddCircle (2 * Real.pi)) := ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-δ) δ
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹
  have h1d : (AddCircle.haarAddCircle (T := 2 * Real.pi)).restrict t₁ =
      c • (volume.restrict (Set.Ioo (-δ) δ)).map ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    haarAddCircle_restrict_image_Ioo hδ0 hδπ
  have hpi₁ : (torusHaar d).restrict (torusBox d δ) =
      Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle (T := 2 * Real.pi)).restrict t₁) :=
    (Measure.pi_eq fun s hs ↦ by
      have hinter : Set.univ.pi s ∩ torusBox d δ = Set.univ.pi fun i ↦ s i ∩ t₁ := by
        ext η; simp [torusBox_eq_pi, t₁, forall_and]
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, torusHaar_def, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm).symm
  have hpi₂ : c ^ d • (volume.restrict (euclidBox d δ)).map realToTorus =
      Measure.pi (fun _ : Fin d ↦ (AddCircle.haarAddCircle (T := 2 * Real.pi)).restrict t₁) :=
    (Measure.pi_eq fun s hs ↦ by
      have hpre : realToTorus ⁻¹' Set.univ.pi s ∩ euclidBox d δ =
          Set.univ.pi fun i ↦ ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' s i ∩ Set.Ioo (-δ) δ := by
        ext u; simp [euclidBox, forall_and]
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_realToTorus d).measurable (MeasurableSet.univ_pi hs),
        Measure.restrict_apply ((continuous_realToTorus d).measurable (MeasurableSet.univ_pi hs)),
        hpre, volume_pi_pi]
      have hrhs (i : Fin d) :
          ((AddCircle.haarAddCircle (T := 2 * Real.pi)).restrict t₁) (s i) =
            c * volume (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' s i ∩ Set.Ioo (-δ) δ) := by
        rw [h1d, smul_apply, smul_eq_mul, Measure.map_apply AddCircle.measurable_mk' (hs i),
          Measure.restrict_apply (AddCircle.measurable_mk' (hs i))]
      simp_rw [hrhs]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]).symm
  have hmeas_eq : (torusHaar d).restrict (torusBox d δ) =
      c ^ d • (volume.restrict (euclidBox d δ)).map realToTorus := hpi₁.trans hpi₂.symm
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (euclidBox d δ)).map realToTorus) := by
    have hc0 : c ^ d ≠ 0 := pow_ne_zero d (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    have hcT : c ^ d ≠ ⊤ := ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
    have hinv : (volume.restrict (euclidBox d δ)).map realToTorus =
        (c ^ d)⁻¹ • (torusHaar d).restrict (torusBox d δ) := by
      rw [hmeas_eq, smul_smul, ENNReal.inv_mul_cancel hc0 hcT, one_smul]
    rw [hinv]
    exact (hF.aestronglyMeasurable isOpen_torusBox.measurableSet).smul_measure _
  rw [hmeas_eq, integral_smul_measure, integral_map (continuous_realToTorus d).aemeasurable hF_meas]
  congr 1
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg Real.two_pi_pos.le]
/-- Euclidean Fourier transform `\widehat{p}(u)` of `p : PMF (Fin d → ℤ)` at `u ∈ ℝ^d`. -/
def fourierTransformIntVec {d : ℕ} (p : PMF (Fin d → ℤ)) (u : Fin d → ℝ) : ℂ :=
  fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u)))
theorem fourierTransformIntVec_def {d : ℕ} (p : PMF (Fin d → ℤ)) (u : Fin d → ℝ) :
    fourierTransformIntVec p u =
      fourierTransform p (torusDualEquiv d (Multiplicative.ofAdd (realToTorus u))) := by rfl
@[simp] theorem fourierTransformIntVec_zero {d : ℕ} (p : PMF (Fin d → ℤ)) :
    fourierTransformIntVec p 0 = 1 := by simp [fourierTransformIntVec]
/-- Series expansion `\widehat{p}(u) = \sum_{b \in \mathbb{Z}^d} p(b) e^{i (u \cdot b)}`. -/
theorem fourierTransformIntVec_eq_tsum {d : ℕ} (p : PMF (Fin d → ℤ)) (u : Fin d → ℝ) :
    fourierTransformIntVec p u = ∑' b : Fin d → ℤ,
      ((p b).toReal : ℂ) * Complex.exp (Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ)) := by
  simp [fourierTransformIntVec, fourierTransform_def]
/-- `fourierTransformIntVec p` is continuous on `ℝ^d`. -/
theorem continuous_fourierTransformIntVec {d : ℕ} (p : PMF (Fin d → ℤ)) :
    Continuous (fourierTransformIntVec p) :=
  (continuous_fourierTransform p).comp <|
    (torusDualEquiv d).continuous.comp (continuous_ofAdd.comp (continuous_realToTorus d))
/-- Uniform bound `‖fourierTransformIntVec p u‖ ≤ 1`. -/
theorem norm_fourierTransformIntVec_le_one {d : ℕ} (p : PMF (Fin d → ℤ)) (u : Fin d → ℝ) :
    ‖fourierTransformIntVec p u‖ ≤ 1 := norm_fourierTransform_le_one p _
end Papers.arxiv_2507_00399
end
end
