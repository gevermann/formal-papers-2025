module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20631.EllipticTate
public import Papers.arxiv_2511_20631.ManifoldIso
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Surjectivity
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Differential

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import PaperLib.NumberTheory.LocalField.PadicJacobian

/-!
# Analytic $1$-Manifold Structure and Invariant Measure of Tate Elliptic Curves

This module formalizes the $p$-adic analytic $1$-manifold structure, invariant differential
$1$-form $du/u$, and translation-invariant volume measure on Tate elliptic curves
(`SerreNumber.tex`, Section 4.2, lines 609–649) of Bradley and Morán Ledezma,
*Hearing the Serre invariant of a compact $p$-adic analytic manifold* (`arXiv:2511.20631`),
unconditionally under standard Lean axioms:

1. **Tate fundamental domain bijection and algebraic differential recall**:
   `tateChartResidue`, `tateFundamentalEquiv`, `tateCurveEquiv`, and
   `tateCurve_invariantDifferential_eq_eulerDiff`.
2. **Genuine invariant $1$-form $du/u = \frac{\varpi}{\eta(c) + \varpi z}\,dz$ and
   translation-invariant volume measure**:
   `tateChartDenom_abs_eq_one`, `tateFundamentalTopForm`, `tateFundamentalVolumeMeasure`,
   `tateCurveTopForm`, `tateCurveVolumeMeasure`, `measure_tateCurve_analyticVolume_eq`, and
   `tateCurveVolumeMeasure_translate`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

private theorem analyticAt_finOne_eval_zero {K : Type*} [NontriviallyNormedField K]
    (z : Fin 1 → K) : AnalyticAt K (fun w : Fin 1 → K ↦ w 0) z :=
  (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin 1 ↦ K) 0).analyticAt z

/-! ### 1. Fundamental Domain Bijection and Invariant Differential Recall -/

section TateFundamentalDomain

open scoped NormedField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Normalized nontrivially normed field structure on `K` matching `EllipticTate`. -/
noncomputable local instance instNormedFieldTateSpec : NontriviallyNormedField K :=
  TauCeti.normalizedNontriviallyNormedField K

local instance instCompleteSpaceTateSpec : CompleteSpace K :=
  TauCeti.normalizedNormedField_completeSpace K

local instance instUltrametricDistTateSpec : IsUltrametricDist K :=
  TauCeti.normalizedNormedField_isUltrametricDist K

/-- Enumeration of nonzero residue classes `{c : 𝓀[K] // c ≠ 0}` by `Fin (Nat.card 𝓀[K] - 1)`. -/
noncomputable def tateResidueEquiv : Fin (Nat.card 𝓀[K] - 1) ≃ {c : 𝓀[K] // c ≠ 0} := by
  classical
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  have hcard_nz : Fintype.card {c : 𝓀[K] // c ≠ 0} = Nat.card 𝓀[K] - 1 := by
    rw [← Fintype.card_congr unitsEquivNeZero, Fintype.card_units, Nat.card_eq_fintype_card]
  exact (Fintype.equivFinOfCardEq hcard_nz).symm

/-- Nonzero residue class `c ∈ k^\times` indexing the `i`-th fundamental-domain chart
`disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i`. -/
noncomputable def tateChartResidue (m : ℕ) (i : Fin (m * (Nat.card 𝓀[K] - 1))) :
    {c : 𝓀[K] // c ≠ 0} :=
  tateResidueEquiv K (finProdFinEquiv.symm i).2

private theorem tateChartResidue_def (m : ℕ) (i : Fin (m * (Nat.card 𝓀[K] - 1))) :
    tateChartResidue K m i = tateResidueEquiv K (finProdFinEquiv.symm i).2 := rfl

/-- On `z ∈ coordBall K 1 0 0` (so `z 0 ∈ 𝒪[K]`), `η(c) + ϖ * z 0` has normalized absolute
value `1` (`|η(c)|_K = 1 > q⁻¹ ≥ |ϖ * z 0|_K`). -/
theorem tateChartDenom_abs_eq_one {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (c : {c : 𝓀[K] // c ≠ 0}) {z : Fin 1 → K} (hz : z ∈ coordBall K 1 0 0) :
    TauCeti.normalizedAbsoluteValue K ((residueSection K c.1 : K) + (ϖ : K) * z 0) = 1 := by
  have hres_unit : IsUnit (residueSection K c.1) := by
    refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ c.2 ?_
    rw [← residue_residueSection K c.1]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  obtain ⟨u, hu⟩ := hres_unit
  have ha : TauCeti.normalizedAbsoluteValue K (residueSection K c.1 : K) = 1 := by
    rw [← hu]; exact TauCeti.normalizedAbsoluteValue_coe_unit u
  have hϖ_abs : TauCeti.normalizedAbsoluteValue K (ϖ : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
    rw [TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one]
  have hz0 : TauCeti.normalizedAbsoluteValue K (z 0) ≤ 1 := by
    rw [← TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
    exact (coordBall_zero_zero K 1 ▸ hz) 0
  have hq_gt1 : (1 : ℚ≥0) < (Nat.card 𝓀[K] : ℚ≥0) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hb : TauCeti.normalizedAbsoluteValue K ((ϖ : K) * z 0) < 1 := by
    rw [map_mul, hϖ_abs]
    exact (mul_le_of_le_one_right zero_le hz0).trans_lt (inv_lt_one_of_one_lt₀ hq_gt1)
  have hne : TauCeti.normalizedAbsoluteValue K (residueSection K c.1 : K) ≠
      TauCeti.normalizedAbsoluteValue K ((ϖ : K) * z 0) :=
    ha.symm ▸ hb.ne.symm
  have hmap_neg : ∀ x : K,
      TauCeti.normalizedAbsoluteValue K (-x) = TauCeti.normalizedAbsoluteValue K x := fun x ↦ by
    have hm1 : TauCeti.normalizedAbsoluteValue K (-1 : K) = 1 :=
      TauCeti.normalizedAbsoluteValue_coe_unit (-1 : 𝒪[K]ˣ)
    rw [← neg_one_mul x, map_mul, hm1, one_mul]
  have heq : TauCeti.normalizedAbsoluteValue K ((residueSection K c.1 : K) + (ϖ : K) * z 0) =
      max (TauCeti.normalizedAbsoluteValue K (residueSection K c.1 : K))
        (TauCeti.normalizedAbsoluteValue K ((ϖ : K) * z 0)) :=
    IsNonarchimedean.add_eq_max_of_ne (f := fun x ↦ TauCeti.normalizedAbsoluteValue K x)
      hmap_neg (fun x y ↦ TauCeti.isNonarchimedean_normalizedAbsoluteValue x y) hne
  rw [heq, ha, max_eq_left hb.le]

/-- On `z ∈ coordBall K 1 0 0`, the denominator `η(c) + ϖ * z 0` is nonzero. -/
theorem tateChartDenom_ne_zero {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (c : {c : 𝓀[K] // c ≠ 0}) {z : Fin 1 → K} (hz : z ∈ coordBall K 1 0 0) :
    (residueSection K c.1 : K) + (ϖ : K) * z 0 ≠ 0 := by
  intro h0
  have habs := tateChartDenom_abs_eq_one K hϖ c hz
  rw [h0, map_zero] at habs
  exact zero_ne_one habs

/-- On `z ∈ coordBall K 1 0 0`, the coefficient `ϖ / (η(c) + ϖ * z 0)` of `du / u` has constant
normalized absolute value `q⁻¹`. -/
theorem tateChartCoeff_abs_eq {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (c : {c : 𝓀[K] // c ≠ 0}) {z : Fin 1 → K} (hz : z ∈ coordBall K 1 0 0) :
    TauCeti.normalizedAbsoluteValue K
        ((ϖ : K) / ((residueSection K c.1 : K) + (ϖ : K) * z 0)) =
      (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
  rw [map_div₀, TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd, zpow_neg_one,
    tateChartDenom_abs_eq_one K hϖ c hz, div_one]

/-- The local coefficient `z ↦ ϖ / (η(c) + ϖ * z 0)` of `du / u` is $K$-analytic on
`coordBall K 1 0 0`. -/
theorem isPadicAnalyticOn_tateChartCoeff {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (c : {c : 𝓀[K] // c ≠ 0}) :
    let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
    AnalyticOnNhd K
      (fun z : Fin 1 → K ↦ (ϖ : K) / ((residueSection K c.1 : K) + (ϖ : K) * z 0))
      (coordBall K 1 0 0) := by
  dsimp only
  let _ : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
  have hnum : AnalyticOnNhd K (fun _ : Fin 1 → K ↦ (ϖ : K)) (coordBall K 1 0 0) :=
    analyticOnNhd_const
  have hden : AnalyticOnNhd K
      (fun z : Fin 1 → K ↦ (residueSection K c.1 : K) + (ϖ : K) * z 0) (coordBall K 1 0 0) :=
    fun z _ ↦ analyticAt_const.add (analyticAt_const.mul (analyticAt_finOne_eval_zero z))
  exact hnum.div hden fun z hz ↦ tateChartDenom_ne_zero K hϖ c hz

/-- Unit lift `η(c) + ϖ * y ∈ Kˣ` for `c ∈ k^\times` and `y ∈ 𝒪_K`. -/
noncomputable def tateUnitLift {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (c : {c : 𝓀[K] // c ≠ 0}) (y : 𝒪[K]) : Kˣ :=
  Units.mk0 ((residueSection K c.1 : K) + (ϖ : K) * (y : K))
    (tateChartDenom_ne_zero K hϖ c (z := fun _ ↦ (y : K))
      (by rw [coordBall_zero_zero]; exact fun _ ↦ y.2))

@[simp] theorem tateUnitLift_coe {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (c : {c : 𝓀[K] // c ≠ 0}) (y : 𝒪[K]) :
    (tateUnitLift K hϖ c y : K) = (residueSection K c.1 : K) + (ϖ : K) * (y : K) := by
  unfold tateUnitLift; rfl

private theorem normalizedValuation_tateUnitLift {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (c : {c : 𝓀[K] // c ≠ 0}) (y : 𝒪[K]) :
    TauCeti.normalizedValuation K (tateUnitLift K hϖ c y) = 1 := by
  rw [TauCeti.normalizedValuation_eq_one_iff, ← TauCeti.normalizedAbsoluteValue_eq_one_iff,
    tateUnitLift_coe]
  exact tateChartDenom_abs_eq_one K hϖ c (z := fun _ ↦ (y : K))
    (by rw [coordBall_zero_zero]; exact fun _ ↦ y.2)

/-- Explicit bijection between the fundamental domain of `m` concentric unit-group shells
$\bigsqcup_{r=0}^{m-1} \bigsqcup_{c \in k^\times} \varpi^r (\eta(c) + \varpi \mathcal{O}_K)$
(`DisjointPolydisc K (m * (q - 1)) 1`) and the multiplicative Tate quotient
$K^\times / \tilde{q}^{\mathbb{Z}}$ (`Section 4.2`, lines 609–628). -/
noncomputable def tateFundamentalEquiv (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1 ≃ (Kˣ ⧸ Subgroup.zpowers qtilde) := by
  classical
  let q := Nat.card 𝓀[K]
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  have hϖ₀ : Irreducible ϖ₀ := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  let toFun : DisjointPolydisc K (m * (q - 1)) 1 → (Kˣ ⧸ Subgroup.zpowers qtilde) := fun p ↦
    QuotientGroup.mk
      (ϖ ^ ((finProdFinEquiv.symm p.1).1.1 : ℤ) *
        tateUnitLift K hϖ (tateChartResidue K m p.1) (p.2 0))
  let unzeroVal : Kˣ → ℤ := fun x ↦ Multiplicative.toAdd (TauCeti.normalizedValuation K x)
  have hval_x : ∀ x : Kˣ, TauCeti.normalizedValuation K x = .ofAdd (unzeroVal x) := fun _ ↦
    (ofAdd_toAdd _).symm
  have hval_qpow : ∀ (x : Kˣ) (n : ℤ),
      unzeroVal (x * qtilde ^ n) = unzeroVal x + n * (m : ℤ) := fun x n ↦ by
    dsimp only [unzeroVal]
    rw [map_mul, map_zpow, hqt, ← ofAdd_zsmul, hval_x, ← ofAdd_add]
    simp only [toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
  let normUnitOfValOne : ∀ (w : Kˣ) (hw : TauCeti.normalizedValuation K w = 1),
      IsUnit (⟨(w : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg w).mpr
        (by simp [hw])⟩ : 𝒪[K]) := fun w hw ↦
    isUnit_iff_exists_inv.mpr ⟨⟨((w⁻¹ : Kˣ) : K),
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg w⁻¹).mpr
        (by rw [map_inv, hw]; simp)⟩, Subtype.ext w.mul_inv⟩
  let decompResidue : Kˣ → {c : 𝓀[K] // c ≠ 0} × 𝒪[K] := fun w ↦
    if hw : TauCeti.normalizedValuation K w = 1 then
      let wR : 𝒪[K] := ⟨(w : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg w).mpr
        (by rw [hw]; simp)⟩
      let ry := Classical.choose (existsUnique_integer_decomp K hϖ₀ wR)
      have hry : wR = residueSection K ry.1 + ϖ₀ * ry.2 :=
        (Classical.choose_spec (existsUnique_integer_decomp K hϖ₀ wR)).1
      have hc0 : ry.1 ≠ 0 := fun h0 ↦ by
        apply IsLocalRing.notMem_maximalIdeal.mpr (normUnitOfValOne w hw)
        rw [← IsLocalRing.residue_eq_zero_iff]
        change IsLocalRing.residue 𝒪[K] wR = 0
        rw [hry, h0, residueSection_zero, zero_add,
          RingHom.map_mul, (hϖ₀.residue_eq_zero_iff_dvd ϖ₀).mpr dvd_rfl, zero_mul]
      (⟨ry.1, hc0⟩, ry.2)
    else (tateResidueEquiv K ⟨0, Nat.sub_pos_of_lt Finite.one_lt_card⟩, 0)
  let invRaw : Kˣ → DisjointPolydisc K (m * (q - 1)) 1 := fun x ↦
    let v := unzeroVal x
    let kQuot : ℤ := v / (m : ℤ)
    let rMod : ℤ := v % (m : ℤ)
    have hr_nonneg : 0 ≤ rMod := Int.emod_nonneg v (by omega)
    have hr_lt : rMod < (m : ℤ) := Int.emod_lt_of_pos v (by omega)
    let rNat : ℕ := rMod.toNat
    have hrNat : rNat < m := by omega
    let cy := decompResidue (x * qtilde ^ (-kQuot) * ϖ ^ (-(rNat : ℤ)))
    (finProdFinEquiv (⟨rNat, hrNat⟩, (tateResidueEquiv K).symm cy.1), fun _ ↦ cy.2)
  have hinvRaw_congr : ∀ x₁ x₂ : Kˣ,
      (QuotientGroup.leftRel (Subgroup.zpowers qtilde)) x₁ x₂ → invRaw x₁ = invRaw x₂ := by
    intro x₁ x₂ hrel
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.leftRel_apply.mp hrel)
    have hx₂ : x₂ = x₁ * qtilde ^ n := by rw [hn, mul_inv_cancel_left]
    have hv₂ : unzeroVal x₂ = unzeroVal x₁ + n * (m : ℤ) := hx₂ ▸ hval_qpow x₁ n
    have hk₂ : unzeroVal x₂ / (m : ℤ) = unzeroVal x₁ / (m : ℤ) + n := by
      rw [hv₂]; exact Int.add_mul_ediv_right _ _ (by omega)
    have hr₂ : unzeroVal x₂ % (m : ℤ) = unzeroVal x₁ % (m : ℤ) := by
      rw [hv₂]; exact Int.add_mul_emod_self_right _ _ _
    have hw₂ : x₂ * qtilde ^ (-(unzeroVal x₂ / (m : ℤ))) *
        ϖ ^ (-((unzeroVal x₂ % (m : ℤ)).toNat : ℤ)) =
        x₁ * qtilde ^ (-(unzeroVal x₁ / (m : ℤ))) *
        ϖ ^ (-((unzeroVal x₁ % (m : ℤ)).toNat : ℤ)) := by
      rw [hk₂, hr₂, hx₂]; congr 1
      rw [mul_assoc, ← zpow_add, show n + -(unzeroVal x₁ / (m : ℤ) + n) =
        -(unzeroVal x₁ / (m : ℤ)) by omega]
    dsimp only [invRaw]; rw [hw₂]; simp only [hr₂]
  let invFun : (Kˣ ⧸ Subgroup.zpowers qtilde) → DisjointPolydisc K (m * (q - 1)) 1 :=
    Quotient.lift invRaw hinvRaw_congr
  have hw_val_one : ∀ x : Kˣ, TauCeti.normalizedValuation K
      (x * qtilde ^ (-(unzeroVal x / (m : ℤ))) *
        ϖ ^ (-((unzeroVal x % (m : ℤ)).toNat : ℤ))) = 1 := fun x ↦ by
    rw [map_mul, map_mul, map_zpow, map_zpow, hval_x, hqt, hϖ, ← ofAdd_zsmul, ← ofAdd_zsmul,
      ← ofAdd_add, ← ofAdd_add]
    have hdiv : (m : ℤ) * (unzeroVal x / (m : ℤ)) + unzeroVal x % (m : ℤ) = unzeroVal x :=
      Int.mul_ediv_add_emod _ _
    have hnonneg : 0 ≤ unzeroVal x % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hexp : unzeroVal x + -(unzeroVal x / (m : ℤ)) • (m : ℤ) +
        -((unzeroVal x % (m : ℤ)).toNat : ℤ) • (1 : ℤ) = 0 := by
      simp only [Int.toNat_of_nonneg hnonneg, zsmul_eq_mul, Int.cast_id]; linarith
    rw [hexp]; rfl
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    dsimp only [invFun, toFun]
    let rc := finProdFinEquiv.symm p.1
    let c := tateChartResidue K m p.1
    let u := tateUnitLift K hϖ c (p.2 0)
    change invRaw (ϖ ^ (rc.1.1 : ℤ) * u) = p
    have hvu : TauCeti.normalizedValuation K u = 1 :=
      normalizedValuation_tateUnitLift K hϖ c (p.2 0)
    have hv_prod : unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) = (rc.1.1 : ℤ) := by
      dsimp only [unzeroVal]
      rw [map_mul, map_zpow, hϖ, hvu, mul_one, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul, mul_one]
      rfl
    have hdiv0 : unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) / (m : ℤ) = 0 := by
      rw [hv_prod]; exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr rc.1.2)
    have hmod_r : unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) % (m : ℤ) = (rc.1.1 : ℤ) := by
      rw [hv_prod]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr rc.1.2)
    have hw_eq_u : (ϖ ^ (rc.1.1 : ℤ) * u) *
        qtilde ^ (-(unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) / (m : ℤ))) *
        ϖ ^ (-((unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) % (m : ℤ)).toNat : ℤ)) = u := by
      rw [hdiv0, hmod_r, Int.toNat_natCast, neg_zero, zpow_zero, mul_one,
        mul_comm (ϖ ^ (rc.1.1 : ℤ)) u, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    have hdecomp_u : decompResidue u = (c, p.2 0) := by
      dsimp only [decompResidue]; split_ifs
      have hunique := (Classical.choose_spec (existsUnique_integer_decomp K hϖ₀
        ⟨(u : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
          (by rw [hvu]; simp)⟩)).2 (c.1, p.2 0) (Subtype.ext (tateUnitLift_coe K hϖ c (p.2 0)))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hunique).symm)
        (congrArg Prod.snd hunique).symm
    dsimp only [invRaw]
    have _hlt_r : (unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) % (m : ℤ)).toNat < m := by
      rw [hmod_r, Int.toNat_natCast]; exact rc.1.2
    rw [hw_eq_u, hdecomp_u]
    ext i
    · have hfst : (⟨(unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) % (m : ℤ)).toNat,
          by rw [hmod_r, Int.toNat_natCast]; exact rc.1.2⟩ : Fin m) = rc.1 := by
        ext; dsimp only; rw [hmod_r, Int.toNat_natCast]
      have hpair : (⟨(unzeroVal (ϖ ^ (rc.1.1 : ℤ) * u) % (m : ℤ)).toNat,
          by rw [hmod_r, Int.toNat_natCast]; exact rc.1.2⟩,
          (tateResidueEquiv K).symm (c, p.2 0).1) = rc :=
        Prod.ext hfst (Equiv.symm_apply_apply (tateResidueEquiv K) rc.2)
      exact (congrArg (fun z : Fin m × Fin (q - 1) ↦ (finProdFinEquiv z : ℕ)) hpair).trans
        (congrArg Fin.val (Equiv.apply_symm_apply finProdFinEquiv p.1))
    · fin_cases i; rfl
  have hright : Function.RightInverse invFun toFun := Quotient.ind fun x ↦ by
    dsimp only [invFun, toFun, Quotient.lift_mk, invRaw]
    simp only [tateChartResidue_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    let kQuot := unzeroVal x / (m : ℤ)
    let rNat := (unzeroVal x % (m : ℤ)).toNat
    let w := x * qtilde ^ (-kQuot) * ϖ ^ (-(rNat : ℤ))
    have hw_val : TauCeti.normalizedValuation K w = 1 := hw_val_one x
    have hmk_w : tateUnitLift K hϖ (decompResidue w).1 (decompResidue w).2 = w := by
      apply Units.ext; rw [tateUnitLift_coe]; dsimp only [decompResidue]; split_ifs
      exact (congrArg Subtype.val (Classical.choose_spec (existsUnique_integer_decomp K hϖ₀
        ⟨(w : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg w).mpr
          (by rw [hw_val]; simp)⟩)).1).symm
    dsimp only [kQuot, rNat, w] at hmk_w
    rw [hmk_w, QuotientGroup.eq]
    have hquot_mem : (ϖ ^ (rNat : ℤ) * w)⁻¹ * x = qtilde ^ kQuot := by
      dsimp only [w]; simp only [mul_inv_rev, zpow_neg, inv_inv]
      have hac : ϖ ^ (rNat : ℤ) * (qtilde ^ kQuot * x⁻¹) * (ϖ ^ (rNat : ℤ))⁻¹ * x =
          (ϖ ^ (rNat : ℤ) * (ϖ ^ (rNat : ℤ))⁻¹) * (x⁻¹ * x) * qtilde ^ kQuot := by ac_rfl
      rw [hac, mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]
    rw [hquot_mem]; exact Subgroup.zpow_mem_zpowers qtilde kQuot
  exact { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }

/-- Evaluation formula for `tateFundamentalEquiv`. -/
theorem tateFundamentalEquiv_apply (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (p : DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :
    tateFundamentalEquiv K qtilde hm hqt hϖ p =
      QuotientGroup.mk
        (ϖ ^ ((finProdFinEquiv.symm p.1).1.1 : ℤ) *
          tateUnitLift K hϖ (tateChartResidue K m p.1) (p.2 0)) := by
  unfold tateFundamentalEquiv; rfl

/-- Explicit bijection between `DisjointPolydisc K (m * (q - 1)) 1` and
`(TauCeti.tateCurveAt qtilde hq).toAffine.Point` via `TauCeti.tateUniformizationEquiv`. -/
noncomputable def tateCurveEquiv (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1 ≃
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point :=
  let _ : DecidableEq K := Classical.decEq K
  (tateFundamentalEquiv K qtilde hm hqt hϖ).trans
    (Additive.ofMul.trans
      (TauCeti.tateUniformizationEquiv qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toEquiv)

/-- Evaluation formula for `tateCurveEquiv`. -/
theorem tateCurveEquiv_apply (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (p : DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :
    tateCurveEquiv K qtilde hm hqt hϖ p =
      TauCeti.tateUniformization qtilde (norm_tateParam_lt_one K qtilde hm hqt)
        (tateFundamentalEquiv K qtilde hm hqt hϖ p) := by
  let _ : DecidableEq K := Classical.decEq K
  unfold tateCurveEquiv
  dsimp only [Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  rw [TauCeti.tateUniformizationEquiv_apply, toMul_ofMul]

/-- Compatibility of `tateCurveEquiv` with the canonical `AddEquiv`
`TauCeti.tateUniformizationEquiv` for any `[DecidableEq K]` instance. -/
theorem tateCurveEquiv_eq_tateUniformizationEquiv [DecidableEq K] (qtilde : Kˣ) {m : ℕ}
    (hm : 1 ≤ m) (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (p : DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :
    tateCurveEquiv K qtilde hm hqt hϖ p =
      TauCeti.tateUniformizationEquiv qtilde (norm_tateParam_lt_one K qtilde hm hqt)
        (Additive.ofMul (tateFundamentalEquiv K qtilde hm hqt hϖ p)) := by
  rw [tateCurveEquiv_apply, TauCeti.tateUniformizationEquiv_apply, toMul_ofMul]

/-- **Algebraic-analytic invariant differential match (`SerreNumber.tex:617-625`):**
Under Tate's formal uniformization $(X(u), Y(u))$ with Euler derivation
$D = u \frac{\partial}{\partial u} - v \frac{\partial}{\partial v}$ dual to $\frac{du}{u}$,
$W_Y(X, Y) = 2Y + X = D X$ and $W_X(X, Y) = -D Y$, so $\frac{dX}{2Y + X}$ pulls back to
$\frac{du}{u}$. -/
theorem tateCurve_invariantDifferential_eq_eulerDiff (R : Type*) [CommRing R] :
    PowerSeries.eulerDiffDerivation R (TauCeti.tateFormalX R) =
        2 * TauCeti.tateFormalY R + TauCeti.tateFormalX R ∧
      (TauCeti.tateCurve.map (TauCeti.tateParamHom R)).toAffine.polynomialY.evalEval
          (TauCeti.tateFormalX R) (TauCeti.tateFormalY R) =
        PowerSeries.eulerDiffDerivation R (TauCeti.tateFormalX R) ∧
      (TauCeti.tateCurve.map (TauCeti.tateParamHom R)).toAffine.polynomialX.evalEval
          (TauCeti.tateFormalX R) (TauCeti.tateFormalY R) =
        -PowerSeries.eulerDiffDerivation R (TauCeti.tateFormalY R) :=
  ⟨TauCeti.eulerDiffDerivation_tateFormalX,
    TauCeti.evalEval_polynomialY_tateFormalX_tateFormalY,
    TauCeti.evalEval_polynomialX_tateFormalX_tateFormalY⟩

end TateFundamentalDomain

/-! ### 2. Genuine Invariant $1$-Form $du/u$, Glued Measure, and Translation Invariance -/

section TateCurveMeasure

open scoped NormedField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Normalized nontrivially normed field structure on `K` for the Tate curve measure. -/
noncomputable local instance instNormedFieldTateMeas : NontriviallyNormedField K :=
  TauCeti.normalizedNontriviallyNormedField K

local instance instCompleteSpaceTateMeas : CompleteSpace K :=
  TauCeti.normalizedNormedField_completeSpace K

local instance instUltrametricDistTateMeas : IsUltrametricDist K :=
  TauCeti.normalizedNormedField_isUltrametricDist K

/-- The genuine invariant $1$-form $du / u$ on `DisjointPolydisc K (m * (q - 1)) 1`, whose local
coefficient on chart `i` (`u(z) = ϖ^r (η(c) + ϖ z_0)`) is
$\frac{\varpi}{\eta(c) + \varpi z_0}$ (`SerreNumber.tex:617-625`). -/
noncomputable def tateFundamentalTopForm (m : ℕ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @NowhereVanishingAnalyticForm K _ _ _ _ 1 (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) _
      (disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1)
      (disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1) := by
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  refine
    { coeff := fun e z ↦
        let c := tateChartResidue K m (e.symm 0).1
        (ϖ : K) / ((residueSection K c.1 : K) + (ϖ : K) * z 0)
      analyticOn_coeff := fun e he ↦ ?_
      coeff_ne_zero := fun e he z hz ↦ ?_
      cocycle := fun e₁ he₁ e₂ he₂ z hz ↦ ?_ }
  · rcases he with ⟨i, rfl⟩
    simp only [disjointPolydiscChart_symm_fst, disjointPolydiscChart_target]
    exact isPadicAnalyticOn_tateChartCoeff K hϖ (tateChartResidue K m i)
  · rcases he with ⟨i, rfl⟩
    simp only [disjointPolydiscChart_symm_fst, disjointPolydiscChart_target] at hz ⊢
    exact div_ne_zero ϖ.ne_zero (tateChartDenom_ne_zero K hϖ (tateChartResidue K m i) hz)
  · rcases he₁ with ⟨i₁, rfl⟩; rcases he₂ with ⟨i₂, rfl⟩
    have hi : i₁ = i₂ := by
      have h2 : ((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).symm z).1 = i₂ := by
        have h := hz.2; rw [disjointPolydiscChart_source] at h; exact h
      have h1 : ((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).symm z).1 = i₁ :=
        disjointPolydiscChart_symm_fst K (m * (Nat.card 𝓀[K] - 1)) 1 i₁ z
      exact h1.symm.trans h2
    subst hi
    have hev : (↑((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).symm ≫ₕ
        disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁) :
        (Fin 1 → K) → (Fin 1 → K)) =ᶠ[𝓝 z] id := by
      filter_upwards [((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).symm ≫ₕ
        disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).open_source.mem_nhds hz]
        with w hw
      exact (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).right_inv hw.1
    have hid : @fderiv K (TauCeti.normalizedNontriviallyNormedField K) (Fin 1 → K) _ _ _
        (Fin 1 → K) _ _ _ id z = ContinuousLinearMap.id K (Fin 1 → K) := by
      let instNorm : NontriviallyNormedField K := TauCeti.normalizedNontriviallyNormedField K
      convert @fderiv_id K instNorm (Fin 1 → K) _ _
        (@Pi.topologicalSpace (Fin 1) (fun _ ↦ K)
          (fun _ ↦ instNorm.toUniformSpace.toTopologicalSpace))
        z _ _ _ using 2 <;>
        exact congrArg (fun τ : TopologicalSpace K ↦
          @Pi.topologicalSpace (Fin 1) (fun _ ↦ K) (fun _ ↦ τ))
          (TauCeti.normalizedNormedField_topology_eq K).symm
    have hpt : ((disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).symm ≫ₕ
        disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁) z = z :=
      (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i₁).right_inv hz.1
    dsimp only; rw [fderiv_eq_of_eventuallyEq_normed K hev, hid, hpt]; simp

omit [MeasurableSpace K] [BorelSpace K] in
/-- Local coefficient formula for `tateFundamentalTopForm`. -/
@[simp]
theorem tateFundamentalTopForm_coeff (m : ℕ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin (m * (Nat.card 𝓀[K] - 1))) (z : Fin 1 → K) :
    let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
      disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
    let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
      disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
    (tateFundamentalTopForm K m hϖ).coeff
        (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i) z =
      (ϖ : K) / ((residueSection K (tateChartResidue K m i).1 : K) + (ϖ : K) * z 0) := by
  dsimp only; unfold tateFundamentalTopForm; simp only [disjointPolydiscChart_symm_fst]

/-- The glued Borel volume measure on `DisjointPolydisc K (m * (q - 1)) 1` associated with
`tateFundamentalTopForm K m hϖ`. -/
noncomputable def tateFundamentalVolumeMeasure (m : ℕ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @AnalyticVolumeMeasure K _ _ _ _ _ _ 1 (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) _ _
      (disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1)
      (disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1)
      (tateFundamentalTopForm K m hϖ) := by
  let N := m * (Nat.card 𝓀[K] - 1)
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K N 1) :=
    disjointPolydiscChartedSpace K N 1
  let _ : HasGroupoid (DisjointPolydisc K N 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K N 1
  let μ : Measure (DisjointPolydisc K N 1) :=
    Measure.sum fun i : Fin N ↦
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
        Measure.map (disjointPolydiscChart K N 1 i).symm
          ((haarProd K 1).restrict (coordBall K 1 0 0))
  have huniv : μ Set.univ = ((N : ℝ≥0∞) / (Nat.card 𝓀[K] : ℝ≥0∞)) := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ i : Fin N,
        ((Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
          Measure.map (disjointPolydiscChart K N 1 i).symm
            ((haarProd K 1).restrict (coordBall K 1 0 0))) Set.univ =
          (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_disjointPolydiscChart_symm K N 1 i) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ, haarProd_coordBall_zero_zero, mul_one]
    simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_eq_mul_inv]
  have hfin : IsFiniteMeasure μ :=
    ⟨huniv ▸ ENNReal.div_lt_top (ENNReal.natCast_ne_top N) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')⟩
  refine { measure := μ, isFiniteMeasure := hfin, measure_eq_chart_integral :=
    fun e he A hA hAsub ↦ ?_ }
  rcases he with ⟨i₀, rfl⟩
  have himg_eq : disjointPolydiscChart K N 1 i₀ '' A =
      coordBall K 1 0 0 ∩ (disjointPolydiscChart K N 1 i₀).symm ⁻¹' A := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hpA, rfl⟩
      refine ⟨(disjointPolydiscChart_target K N 1 i₀) ▸
          (disjointPolydiscChart K N 1 i₀).map_source (hAsub hpA), ?_⟩
      rwa [(disjointPolydiscChart K N 1 i₀).left_inv (hAsub hpA)]
    · rintro ⟨hzB, hzA⟩
      have hzT : z ∈ (disjointPolydiscChart K N 1 i₀).target :=
        (disjointPolydiscChart_target K N 1 i₀).symm ▸ hzB
      exact ⟨(disjointPolydiscChart K N 1 i₀).symm z, hzA,
        (disjointPolydiscChart K N 1 i₀).right_inv hzT⟩
  have himg_meas : MeasurableSet (disjointPolydiscChart K N 1 i₀ '' A) := by
    rw [himg_eq]
    exact (measurableSet_coordBall K 1 0 0).inter
      ((measurable_disjointPolydiscChart_symm K N 1 i₀) hA)
  have hrhs : (∫⁻ z in disjointPolydiscChart K N 1 i₀ '' A,
      ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
        ((tateFundamentalTopForm K m hϖ).coeff (disjointPolydiscChart K N 1 i₀) z))
      ∂(haarProd K 1)) =
      (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ * haarProd K 1 (disjointPolydiscChart K N 1 i₀ '' A) := by
    have hconst : Set.EqOn
        (fun z ↦ ENNReal.ofReal (TauCeti.normalizedAbsoluteValue K
          ((tateFundamentalTopForm K m hϖ).coeff (disjointPolydiscChart K N 1 i₀) z)))
        (fun _ ↦ (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) (disjointPolydiscChart K N 1 i₀ '' A) := by
      rintro z ⟨p, hpA, rfl⟩
      have hz0 : disjointPolydiscChart K N 1 i₀ p ∈ coordBall K 1 0 0 :=
        (disjointPolydiscChart_target K N 1 i₀) ▸
          (disjointPolydiscChart K N 1 i₀).map_source (hAsub hpA)
      dsimp only
      rw [tateFundamentalTopForm_coeff, tateChartCoeff_abs_eq K hϖ (tateChartResidue K m i₀) hz0,
        NNRat.cast_inv, NNRat.cast_natCast,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos), ENNReal.ofReal_natCast]
    rw [setLIntegral_congr_fun himg_meas hconst, setLIntegral_const, mul_comm]
  rw [hrhs, Measure.sum_apply _ hA, tsum_eq_single i₀]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_disjointPolydiscChart_symm K N 1 i₀) hA,
      Measure.restrict_apply ((measurable_disjointPolydiscChart_symm K N 1 i₀) hA),
      Set.inter_comm, ← himg_eq]
  · intro i hi
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_disjointPolydiscChart_symm K N 1 i) hA,
      Measure.restrict_apply ((measurable_disjointPolydiscChart_symm K N 1 i) hA)]
    have hemp : (disjointPolydiscChart K N 1 i).symm ⁻¹' A ∩ coordBall K 1 0 0 = ∅ := by
      ext z; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      intro hzA _
      have hp1 : ((disjointPolydiscChart K N 1 i).symm z).1 = i₀ := by
        have h := hAsub hzA; rw [disjointPolydiscChart_source] at h; exact h
      have hp2 : ((disjointPolydiscChart K N 1 i).symm z).1 = i :=
        disjointPolydiscChart_symm_fst K N 1 i z
      exact hi (hp2.symm.trans hp1)
    rw [hemp, measure_empty, mul_zero]

private theorem tateFundamentalVolumeMeasure_measure_eq (m : ℕ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
      disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
    let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
      disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
    (tateFundamentalVolumeMeasure K m hϖ).measure =
      Measure.sum fun i : Fin (m * (Nat.card 𝓀[K] - 1)) ↦
        (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
          Measure.map (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i).symm
            ((haarProd K 1).restrict (coordBall K 1 0 0)) := rfl

/-- The $p$-adic analytic $1$-manifold `ChartedSpace (Fin 1 → K)` on $E_{\tilde{q}}(K)$. -/
@[expose, instance_reducible]
noncomputable def tateCurveChartedSpace (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    @ChartedSpace (Fin 1 → K) _
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point
      (transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)) :=
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  transportChartedSpace K (tateCurveEquiv K qtilde hm hqt hϖ)

omit [MeasurableSpace K] [BorelSpace K] in
/-- The Tate elliptic curve $E_{\tilde{q}}(K)$ carries a $p$-adic analytic $1$-manifold atlas. -/
theorem tateCurve_hasGroupoid (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    HasGroupoid
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point
      (analyticGroupoid K 1) :=
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  transport_hasGroupoid K (tateCurveEquiv K qtilde hm hqt hϖ)

/-- The invariant nowhere-vanishing analytic $1$-form $du / u$ on $E_{\tilde{q}}(K)$. -/
noncomputable def tateCurveTopForm (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    NowhereVanishingAnalyticForm K 1
      (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point :=
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  transportTopForm K (tateCurveEquiv K qtilde hm hqt hϖ) (tateFundamentalTopForm K m hϖ)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Coefficient evaluation of `tateCurveTopForm` on each transported fundamental-domain chart. -/
theorem tateCurveTopForm_coeff_transportChart (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin (m * (Nat.card 𝓀[K] - 1))) (z : Fin 1 → K) :
    let e := tateCurveEquiv K qtilde hm hqt hϖ
    let _ := transportTopologicalSpace e
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
      disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
    let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
      disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
    (tateCurveTopForm K qtilde hm hqt hϖ).coeff
        (transportChart K e (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i)) z =
      (tateFundamentalTopForm K m hϖ).coeff
        (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i) z := by
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  exact transportTopForm_coeff_transportChart K (tateCurveEquiv K qtilde hm hqt hϖ)
    (tateFundamentalTopForm K m hϖ) (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i) z

/-- The glued Borel volume measure $\mu_{\omega}$ on $E_{\tilde{q}}(K)$ associated with
`tateCurveTopForm`. -/
noncomputable def tateCurveVolumeMeasure (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    AnalyticVolumeMeasure K (tateCurveTopForm K qtilde hm hqt hϖ) :=
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  transportVolumeMeasure K (tateCurveEquiv K qtilde hm hqt hϖ)
    (tateFundamentalVolumeMeasure K m hϖ)

/-- **Remark 4.7 (`SerreNumber.tex` lines 643–649, analytic volume on $E_{\tilde{q}}(K)$):**
$\mu_\omega(E_{\tilde{q}}(K)) = m(q - 1) / q$. -/
theorem measure_tateCurve_analyticVolume_eq (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure.real Set.univ =
      ((m : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1)) / (Nat.card 𝓀[K] : ℝ) := by
  intro _ _ _ _
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  unfold Measure.real
  change ((transportVolumeMeasure K (tateCurveEquiv K qtilde hm hqt hϖ)
    (tateFundamentalVolumeMeasure K m hϖ)).measure Set.univ).toReal = _
  rw [transportVolumeMeasure_measure_univ, tateFundamentalVolumeMeasure_measure_eq,
    Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ i : Fin (m * (Nat.card 𝓀[K] - 1)),
      ((Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
        Measure.map (disjointPolydiscChart K (m * (Nat.card 𝓀[K] - 1)) 1 i).symm
          ((haarProd K 1).restrict (coordBall K 1 0 0))) Set.univ =
        (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply
        (measurable_disjointPolydiscChart_symm K (m * (Nat.card 𝓀[K] - 1)) 1 i) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, haarProd_coordBall_zero_zero, mul_one]
  simp only [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_one,
    div_eq_mul_inv]

private theorem haarProd_one_map_affine (a : K) (ha : a ∈ 𝒪[K]) (u : Kˣ)
    (hu : TauCeti.normalizedAbsoluteValue K (u : K) = 1) :
    Measure.map (fun z : Fin 1 → K ↦ fun _ ↦ a + (u : K) * z 0)
        ((haarProd K 1).restrict (coordBall K 1 0 0)) =
      (haarProd K 1).restrict (coordBall K 1 0 0) := by
  let _ : Measure.IsAddHaarMeasure (haarProd K 1) := LocalField.isAddHaarMeasure_haarProd K 1
  let L : (Fin 1 → K) ≃ₗ[K] (Fin 1 → K) :=
    { toFun := fun z ↦ (u : K) • z
      invFun := fun z ↦ ((u⁻¹ : Kˣ) : K) • z
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun c _ ↦ smul_comm (u : K) c _
      left_inv := fun z ↦ by ext i; simp
      right_inv := fun z ↦ by ext i; simp }
  have hL_cont : Continuous L := continuous_const_smul (u : K)
  have hu_inv : TauCeti.normalizedAbsoluteValue K ((u⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  have hdet_symm : (L.symm : (Fin 1 → K) →ₗ[K] (Fin 1 → K)).toMatrix'.det =
      ((u⁻¹ : Kˣ) : K) := by
    rw [Matrix.det_fin_one, LinearMap.toMatrix'_apply]
    change (((u⁻¹ : Kˣ) : K) • (Pi.single 0 (1 : K) : Fin 1 → K)) 0 = _
    simp
  have hmap_L : Measure.map L (haarProd K 1) = haarProd K 1 := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hL_cont.measurable hs]
    have hpre : L ⁻¹' s = L.symm '' s := by
      ext z; simp only [mem_preimage, mem_image]
      refine ⟨fun hz ↦ ⟨L z, hz, L.left_inv z⟩, fun ⟨w, hw, hweq⟩ ↦ ?_⟩
      change L.symm w = z at hweq
      rw [← hweq]; simpa using hw
    rw [hpre, LocalField.haarProd_image_linearEquiv, hdet_symm, hu_inv]
    simp
  let Ta : (Fin 1 → K) → (Fin 1 → K) := fun w ↦ (fun _ ↦ a) + w
  have hmap_Ta : Measure.map Ta (haarProd K 1) = haarProd K 1 := map_add_left_eq_self _ _
  have hcomp : (fun z : Fin 1 → K ↦ fun _ ↦ a + (u : K) * z 0) = Ta ∘ L := by
    ext z i; fin_cases i; simp [Ta, L]
  have hmap_full : Measure.map (fun z : Fin 1 → K ↦ fun _ ↦ a + (u : K) * z 0) (haarProd K 1) =
      haarProd K 1 := by
    rw [hcomp, ← Measure.map_map (continuous_const_add _).measurable hL_cont.measurable,
      hmap_L, hmap_Ta]
  have hu_mem : (u : K) ∈ 𝒪[K] :=
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr hu.le
  have hu_inv_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪[K] :=
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr hu_inv.le
  have hpre_ball : (fun z : Fin 1 → K ↦ fun _ ↦ a + (u : K) * z 0) ⁻¹' coordBall K 1 0 0 =
      coordBall K 1 0 0 := by
    ext z
    simp only [mem_preimage, coordBall_zero_zero, Set.mem_ofPred_eq, Fin.forall_fin_one]
    refine ⟨fun h ↦ ?_, fun hz ↦ add_mem ha (mul_mem hu_mem hz)⟩
    have hz_eq : z 0 = ((u⁻¹ : Kˣ) : K) * ((a + (u : K) * z 0) - a) := by
      calc z 0 = 1 * z 0 := (one_mul _).symm
        _ = ((u⁻¹ : Kˣ) : K) * (u : K) * z 0 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = ((u⁻¹ : Kˣ) : K) * ((a + (u : K) * z 0) - a) := by ring
    rw [hz_eq]; exact mul_mem hu_inv_mem (sub_mem h ha)
  have hφ_meas : Measurable (fun z : Fin 1 → K ↦ fun _ ↦ a + (u : K) * z 0) :=
    hcomp ▸ (continuous_const_add _).measurable.comp hL_cont.measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hφ_meas hs, Measure.restrict_apply (hφ_meas hs), Measure.restrict_apply hs]
  conv_lhs =>
    rw [← hpre_ball, ← Set.preimage_inter,
      ← Measure.map_apply hφ_meas (hs.inter (measurableSet_coordBall K 1 0 0)), hmap_full]

omit [MeasurableSpace K] [BorelSpace K] in
private theorem tateFundamental_leftMul_description (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) (g : Kˣ) :
    let N := m * (Nat.card 𝓀[K] - 1)
    let Tg : DisjointPolydisc K N 1 → DisjointPolydisc K N 1 := fun p ↦
      (tateFundamentalEquiv K qtilde hm hqt hϖ).symm
        (QuotientGroup.mk g * tateFundamentalEquiv K qtilde hm hqt hϖ p)
    ∃ (σ : Equiv.Perm (Fin N)) (α : Fin N → 𝒪[K]) (u : Fin N → Kˣ)
      (hu : ∀ i, TauCeti.normalizedAbsoluteValue K (u i : K) = 1 ∧ (u i : K) ∈ 𝒪[K]),
      ∀ (i : Fin N) (z : 𝒪[K]),
        Tg (i, fun _ ↦ z) = (σ i, fun _ ↦ α i + ⟨(u i : K), (hu i).2⟩ * z) := by
  classical
  let N := m * (Nat.card 𝓀[K] - 1)
  let eF := tateFundamentalEquiv K qtilde hm hqt hϖ
  let Tg : DisjointPolydisc K N 1 → DisjointPolydisc K N 1 := fun p ↦
    eF.symm (QuotientGroup.mk g * eF p)
  have hTg_inj : Function.Injective Tg := fun _ _ hp ↦ by
    have hq := congrArg ((QuotientGroup.mk g)⁻¹ * ·) (eF.symm.injective hp)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at hq
    exact eF.injective hq
  let ϖ₀ : 𝒪[K] := ⟨(ϖ : K), (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg ϖ).mpr
    (by simp [hϖ])⟩
  have hϖ₀ : Irreducible ϖ₀ := irreducible_integer_of_normalizedValuation_eq_ofAdd_one K hϖ
  let unzeroVal : Kˣ → ℤ := fun x ↦ Multiplicative.toAdd (TauCeti.normalizedValuation K x)
  have hval_x : ∀ x : Kˣ, TauCeti.normalizedValuation K x = .ofAdd (unzeroVal x) := fun _ ↦
    (ofAdd_toAdd _).symm
  let rOf : Fin N → Fin m := fun i ↦ (finProdFinEquiv.symm i).1
  let kOf : Fin N → ℤ := fun i ↦ unzeroVal (g * ϖ ^ ((rOf i).1 : ℤ)) / (m : ℤ)
  let r'Mod : Fin N → ℤ := fun i ↦ unzeroVal (g * ϖ ^ ((rOf i).1 : ℤ)) % (m : ℤ)
  have hr'_lt : ∀ i, 0 ≤ r'Mod i ∧ r'Mod i < (m : ℤ) := fun i ↦
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  let r'Of : Fin N → Fin m := fun i ↦ ⟨(r'Mod i).toNat, by have := hr'_lt i; omega⟩
  let u : Fin N → Kˣ := fun i ↦
    g * ϖ ^ ((rOf i).1 : ℤ) * qtilde ^ (-kOf i) * ϖ ^ (-((r'Of i).1 : ℤ))
  have hu_val : ∀ i, TauCeti.normalizedValuation K (u i) = 1 := fun i ↦ by
    have hvu : unzeroVal (u i) = 0 := by
      have hval_u : TauCeti.normalizedValuation K (u i) =
          TauCeti.normalizedValuation K (g * ϖ ^ ((rOf i).1 : ℤ)) *
            Multiplicative.ofAdd (-kOf i • (m : ℤ)) *
            Multiplicative.ofAdd (-((r'Of i).1 : ℤ) • (1 : ℤ)) := by
        dsimp only [u]
        rw [map_mul, map_mul, map_zpow, map_zpow, hqt, hϖ, ← ofAdd_zsmul, ← ofAdd_zsmul]
      dsimp only [unzeroVal]
      rw [hval_u, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
      have hdiv : (m : ℤ) * kOf i + r'Mod i =
          (TauCeti.normalizedValuation K (g * ϖ ^ ((rOf i).1 : ℤ))).toAdd :=
        Int.mul_ediv_add_emod _ _
      have hnonneg : 0 ≤ r'Mod i := (hr'_lt i).1
      simp only [r'Of, Int.toNat_of_nonneg hnonneg, zsmul_eq_mul, Int.cast_id]
      linarith
    rw [hval_x, hvu]; rfl
  have hu_abs : ∀ i, TauCeti.normalizedAbsoluteValue K (u i : K) = 1 ∧ (u i : K) ∈ 𝒪[K] :=
    fun i ↦
      ⟨(TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr
          ((TauCeti.normalizedValuation_eq_one_iff _).mp (hu_val i)),
        (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr (by rw [hu_val i]; simp)⟩
  let uR : Fin N → 𝒪[K] := fun i ↦ ⟨(u i : K), (hu_abs i).2⟩
  have huR_unit : ∀ i, IsUnit (uR i) := fun i ↦
    isUnit_iff_exists_inv.mpr ⟨⟨(((u i)⁻¹ : Kˣ) : K),
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr
        (by rw [map_inv, hu_val i]; simp)⟩, Subtype.ext (u i).mul_inv⟩
  let cU : Fin N → 𝓀[K] := fun i ↦ IsLocalRing.residue 𝒪[K] (uR i)
  have hcU_ne : ∀ i, cU i ≠ 0 := fun i h0 ↦
    IsLocalRing.notMem_maximalIdeal.mpr (huR_unit i) ((IsLocalRing.residue_eq_zero_iff _).mp h0)
  let c' : Fin N → {c : 𝓀[K] // c ≠ 0} := fun i ↦
    ⟨cU i * (tateChartResidue K m i).1, mul_ne_zero (hcU_ne i) (tateChartResidue K m i).2⟩
  let σRaw : Fin N → Fin N := fun i ↦ finProdFinEquiv (r'Of i, (tateResidueEquiv K).symm (c' i))
  have hα_ex : ∀ i : Fin N, ∃ αi : 𝒪[K],
      uR i * residueSection K (tateChartResidue K m i).1 - residueSection K (c' i).1 = ϖ₀ * αi :=
    fun i ↦ Ideal.mem_span_singleton.mp (by
      rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ₀).mp hϖ₀,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, residue_residueSection,
        residue_residueSection]
      exact sub_self _)
  choose α hα using hα_ex
  have hTg_eq : ∀ (i : Fin N) (z : 𝒪[K]),
      Tg (i, fun _ ↦ z) = (σRaw i, fun _ ↦ α i + uR i * z) := fun i z ↦ by
    apply eF.injective
    rw [Equiv.apply_symm_apply, tateFundamentalEquiv_apply, tateFundamentalEquiv_apply,
      ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hfst : finProdFinEquiv.symm (σRaw i) = (r'Of i, (tateResidueEquiv K).symm (c' i)) :=
      Equiv.symm_apply_apply finProdFinEquiv _
    have hres_eq : tateChartResidue K m (σRaw i) = c' i := by
      rw [tateChartResidue_def, hfst, Equiv.apply_symm_apply]
    have hlift_eq :
        tateUnitLift K hϖ (tateChartResidue K m (σRaw i)) (α i + uR i * z) =
          u i * tateUnitLift K hϖ (tateChartResidue K m i) z := by
      apply Units.ext
      rw [hres_eq, tateUnitLift_coe, Units.val_mul, tateUnitLift_coe]
      have hα_val : (uR i : K) * (residueSection K (tateChartResidue K m i).1 : K) -
          (residueSection K (c' i).1 : K) = (ϖ : K) * (α i : K) :=
        congrArg Subtype.val (hα i)
      change (residueSection K (c' i).1 : K) + (ϖ : K) * ((α i : K) + (u i : K) * (z : K)) =
        (u i : K) * ((residueSection K (tateChartResidue K m i).1 : K) + (ϖ : K) * (z : K))
      linear_combination -hα_val
    have hprod_eq :
        (g * (ϖ ^ ((rOf i).1 : ℤ) * tateUnitLift K hϖ (tateChartResidue K m i) z))⁻¹ *
          (ϖ ^ (((finProdFinEquiv.symm (σRaw i)).1.1 : ℤ)) *
            tateUnitLift K hϖ (tateChartResidue K m (σRaw i)) (α i + uR i * z)) =
          qtilde ^ (-kOf i) := by
      rw [hlift_eq, hfst]
      dsimp only [u, rOf]
      calc (g * (ϖ ^ ((finProdFinEquiv.symm i).1.1 : ℤ) *
              tateUnitLift K hϖ (tateChartResidue K m i) z))⁻¹ *
            (ϖ ^ ((r'Of i).1 : ℤ) *
              (g * ϖ ^ ((finProdFinEquiv.symm i).1.1 : ℤ) * qtilde ^ (-kOf i) *
                ϖ ^ (-((r'Of i).1 : ℤ)) *
                tateUnitLift K hϖ (tateChartResidue K m i) z))
        _ = (g⁻¹ * g) *
              (ϖ ^ ((finProdFinEquiv.symm i).1.1 : ℤ) *
                (ϖ ^ ((finProdFinEquiv.symm i).1.1 : ℤ))⁻¹) *
              (ϖ ^ ((r'Of i).1 : ℤ) * ϖ ^ (-((r'Of i).1 : ℤ))) *
              (tateUnitLift K hϖ (tateChartResidue K m i) z *
                (tateUnitLift K hϖ (tateChartResidue K m i) z)⁻¹) *
              qtilde ^ (-kOf i) := by simp only [mul_inv_rev]; ac_rfl
        _ = qtilde ^ (-kOf i) := by
            rw [inv_mul_cancel, mul_inv_cancel, ← zpow_add, add_neg_cancel, zpow_zero,
              mul_inv_cancel, one_mul, one_mul, one_mul, one_mul]
    rw [hprod_eq]
    exact Subgroup.zpow_mem_zpowers qtilde (-kOf i)
  have hσ_inj : Function.Injective σRaw := fun i₁ i₂ hσ ↦ by
    obtain ⟨u₁inv, hu₁inv⟩ := isUnit_iff_exists_inv.mp (huR_unit i₁)
    obtain ⟨u₂inv, hu₂inv⟩ := isUnit_iff_exists_inv.mp (huR_unit i₂)
    have hz₁ : α i₁ + uR i₁ * (u₁inv * (-α i₁)) = 0 := by
      rw [← mul_assoc, hu₁inv, one_mul, add_neg_cancel]
    have hz₂ : α i₂ + uR i₂ * (u₂inv * (-α i₂)) = 0 := by
      rw [← mul_assoc, hu₂inv, one_mul, add_neg_cancel]
    have heq : Tg (i₁, fun _ ↦ u₁inv * (-α i₁)) = Tg (i₂, fun _ ↦ u₂inv * (-α i₂)) := by
      rw [hTg_eq, hTg_eq, hσ, hz₁, hz₂]
    exact congrArg Prod.fst (hTg_inj heq)
  exact ⟨Equiv.ofBijective σRaw ((Fintype.bijective_iff_injective_and_card σRaw).mpr ⟨hσ_inj, rfl⟩),
    α, u, hu_abs, fun i z ↦ hTg_eq i z⟩

/-- **Translation invariance of $\mu_\omega$ on $E_{\tilde{q}}(K)$ (`SerreNumber.tex`, line 626):**
For every $P \in E_{\tilde{q}}(K)$, left translation $(P +
  \cdot)$ preserves `tateCurveVolumeMeasure`. -/
theorem tateCurveVolumeMeasure_translate [DecidableEq K] (qtilde : Kˣ) {m : ℕ} (hm : 1 ≤ m)
    (hqt : TauCeti.normalizedValuation K qtilde = .ofAdd (m : ℤ))
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (P : (TauCeti.tateCurveAt qtilde (norm_tateParam_lt_one K qtilde hm hqt)).toAffine.Point) :
    let _ := transportTopologicalSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := transportMeasurableSpace (tateCurveEquiv K qtilde hm hqt hϖ)
    let _ := tateCurveChartedSpace K qtilde hm hqt hϖ
    let _ := tateCurve_hasGroupoid K qtilde hm hqt hϖ
    Measure.map (fun Q ↦ P + Q) (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure =
      (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure := by
  intro _ _ _ _
  let _ : ChartedSpace (Fin 1 → K) (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) :=
    disjointPolydiscChartedSpace K (m * (Nat.card 𝓀[K] - 1)) 1
  let _ : HasGroupoid (DisjointPolydisc K (m * (Nat.card 𝓀[K] - 1)) 1) (analyticGroupoid K 1) :=
    disjointPolydisc_hasGroupoid K (m * (Nat.card 𝓀[K] - 1)) 1
  let e := tateCurveEquiv K qtilde hm hqt hϖ
  let hq := norm_tateParam_lt_one K qtilde hm hqt
  obtain ⟨a, ha⟩ := TauCeti.tateUniformization_surjective qtilde hq P
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  let N := m * (Nat.card 𝓀[K] - 1)
  let eF := tateFundamentalEquiv K qtilde hm hqt hϖ
  let Tg : DisjointPolydisc K N 1 → DisjointPolydisc K N 1 := fun p ↦
    eF.symm (QuotientGroup.mk g * eF p)
  obtain ⟨σ, α, u, hu_abs, hTg_eq⟩ := tateFundamental_leftMul_description K qtilde hm hqt hϖ g
  have hTg_formula : ∀ p : DisjointPolydisc K N 1,
      Tg p = (σ p.1, fun _ ↦ α p.1 + ⟨(u p.1 : K), (hu_abs p.1).2⟩ * p.2 0) := fun p ↦ by
    have hp_eq : p = (p.1, fun _ ↦ p.2 0) :=
      Prod.ext rfl (funext fun j ↦ by fin_cases j; rfl)
    dsimp only [Tg]
    conv_lhs => rw [hp_eq]
    exact hTg_eq p.1 (p.2 0)
  have hTg_meas : Measurable Tg := by
    rw [funext hTg_formula]
    refine (Measurable.of_discrete.comp measurable_fst).prodMk (Measurable.of_eval fun _ ↦ ?_)
    refine Measurable.subtype_mk ?_
    have hα_m : Measurable (fun p : DisjointPolydisc K N 1 ↦ (α p.1 : K)) :=
      (Measurable.of_discrete (f := fun i : Fin N ↦ (α i : K))).comp measurable_fst
    have hu_m : Measurable (fun p : DisjointPolydisc K N 1 ↦ (u p.1 : K)) :=
      (Measurable.of_discrete (f := fun i : Fin N ↦ (u i : K))).comp measurable_fst
    have hz_m : Measurable (fun p : DisjointPolydisc K N 1 ↦ (p.2 0 : K)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact hα_m.add (hu_m.mul hz_m)
  have hcomm : (fun Q ↦ P + Q) ∘ e = e ∘ Tg := by
    ext p; dsimp only [Function.comp_def, e]
    rw [tateCurveEquiv_apply, tateCurveEquiv_apply, ← ha,
      ← TauCeti.tateUniformization_mul qtilde hq, Equiv.apply_symm_apply]
  have htrans_meas : Measurable (fun Q ↦ P + Q) := by
    have h_eq : (fun Q ↦ P + Q) = (transportMeasurableEquiv e) ∘ Tg ∘
        (transportMeasurableEquiv e).symm := by
      ext Q
      have h1 := congrFun hcomm (e.symm Q)
      dsimp only [Function.comp_def] at h1 ⊢
      change P + Q = e (Tg (e.symm Q))
      rwa [e.apply_symm_apply] at h1
    rw [h_eq]
    exact (transportMeasurableEquiv e).measurable.comp
      (hTg_meas.comp (transportMeasurableEquiv e).symm.measurable)
  have hmap_fund : Measure.map Tg (tateFundamentalVolumeMeasure K m hϖ).measure =
      (tateFundamentalVolumeMeasure K m hϖ).measure := by
    rw [tateFundamentalVolumeMeasure_measure_eq, Measure.map_sum hTg_meas.aemeasurable]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    have hterm : ∀ i : Fin N,
        Measure.map Tg ((Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
          Measure.map (disjointPolydiscChart K N 1 i).symm
            ((haarProd K 1).restrict (coordBall K 1 0 0))) =
        (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
          Measure.map (disjointPolydiscChart K N 1 (σ i)).symm
            ((haarProd K 1).restrict (coordBall K 1 0 0)) := fun i ↦ by
      rw [Measure.map_smul _ hTg_meas.aemeasurable,
        Measure.map_map hTg_meas (measurable_disjointPolydiscChart_symm K N 1 i)]
      congr 1
      let φᵢ : (Fin 1 → K) → (Fin 1 → K) := fun z _ ↦ (α i : K) + (u i : K) * z 0
      have hcongr : (Tg ∘ (disjointPolydiscChart K N 1 i).symm) =ᵐ[(haarProd K 1).restrict
          (coordBall K 1 0 0)] ((disjointPolydiscChart K N 1 (σ i)).symm ∘ φᵢ) := by
        filter_upwards [ae_restrict_mem (measurableSet_coordBall K 1 0 0)] with z hz
        dsimp only [Function.comp_def]
        have hz0 : z 0 ∈ 𝒪[K] := (coordBall_zero_zero K 1 ▸ hz) 0
        have hchart_i : (disjointPolydiscChart K N 1 i).symm z = (i, fun _ ↦ ⟨z 0, hz0⟩) := by
          apply Prod.ext (disjointPolydiscChart_symm_fst K N 1 i z)
          ext j; fin_cases j
          exact disjointPolydiscChart_symm_snd_of_mem K N 1 i hz 0
        have hφ_mem : φᵢ z ∈ coordBall K 1 0 0 := by
          rw [coordBall_zero_zero]; intro _; exact add_mem (α i).2 (mul_mem (hu_abs i).2 hz0)
        have hchart_σ : (disjointPolydiscChart K N 1 (σ i)).symm (φᵢ z) =
            (σ i, fun _ ↦ α i + ⟨(u i : K), (hu_abs i).2⟩ * ⟨z 0, hz0⟩) := by
          apply Prod.ext (disjointPolydiscChart_symm_fst K N 1 (σ i) (φᵢ z))
          ext j; fin_cases j
          exact disjointPolydiscChart_symm_snd_of_mem K N 1 (σ i) hφ_mem 0
        rw [hchart_i, hTg_formula, hchart_σ]
      have hφᵢ_meas : Measurable φᵢ :=
        Measurable.of_eval fun _ ↦ measurable_const.add
          (measurable_const.mul (measurable_pi_apply 0))
      rw [Measure.map_congr hcongr,
        ← Measure.map_map (measurable_disjointPolydiscChart_symm K N 1 (σ i)) hφᵢ_meas,
        haarProd_one_map_affine K (α i : K) (α i).2 (u i) (hu_abs i).1]
    exact (tsum_congr fun i ↦ congrArg (fun μ : Measure (DisjointPolydisc K N 1) ↦ μ s)
      (hterm i)).trans
      (σ.tsum_eq fun j ↦ ((Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ •
        Measure.map (disjointPolydiscChart K N 1 j).symm
          ((haarProd K 1).restrict (coordBall K 1 0 0))) s)
  have hmeas_eq : (tateCurveVolumeMeasure K qtilde hm hqt hϖ).measure =
      Measure.map (transportMeasurableEquiv e) (tateFundamentalVolumeMeasure K m hϖ).measure := by
    unfold tateCurveVolumeMeasure
    exact transportVolumeMeasure_measure_eq K e (tateFundamentalVolumeMeasure K m hϖ)
  rw [hmeas_eq, Measure.map_map htrans_meas (transportMeasurableEquiv e).measurable,
    show (fun Q ↦ P + Q) ∘ transportMeasurableEquiv e =
      (transportMeasurableEquiv e) ∘ Tg from hcomm,
    ← Measure.map_map (transportMeasurableEquiv e).measurable hTg_meas, hmap_fund]

end TateCurveMeasure

end Papers.arxiv_2511_20631
