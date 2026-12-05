module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.CertifiedOrbits
public import Papers.arxiv_2509_12943.InvariantCurves
public import Papers.arxiv_2509_12943.KamiyamaMobius.Engine
public import Papers.arxiv_2509_12943.KamiyamaMobius.Map
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Fast Periodic-Orbit and Spectral Certifiers for the 3D Möbius Kamiyama Map

This module provides the kernel-reducible (`decide`) spectral root-isolation, Krawczyk, and
O(1)-depth stepwise checkpoint periodic-orbit certifiers and soundness theorems for
`kamiyamaMobiusMap` and `kamiyamaMobiusMapPrinted` on `ScaledInterval`, `ScaledVec3`, and
`ScaledMat3` under standard Lean axioms, reusing `CertifiedOrbits.{Basic,Spectral}` and the shallow
interval engine in `KamiyamaMobius/Engine.lean`.

## Main declarations

* **Iterated enclosures & 6-node spectral check**: `kamiyamaMobIterVec_mem_scaled`,
  `kamiyamaMobIterVec_mem_ball`, `kamiyamaMobIter_mem_box`, `kamiyamaMobPrintedIterVec_mem_scaled`,
  `kamiyamaMobPrintedIter_mem_box`, `kamiyamaMobCheckCharpoly6Mat`.
* **O(1)-depth stepwise orbit & Krawczyk certifiers**: `kamiyamaMobCheckVecChain`,
  `kamiyamaMobCheckBoxChain`, `kamiyamaMobCheckStepChain5`, `kamiyamaMobCheckStepChain10`,
  `kamiyamaMobVecChain_mem`, `kamiyamaMobJacChain_mem`, `kamiyamaMobBoxChain_mem`,
  `certify_kamiyamaMob5_stepChain`, `certify_kamiyamaMob10_stepChain`.
* **Legacy recursive & `KamiyamaMobCoreRes` upgrades**: `KamiyamaMobCoreRes`,
  `kamiyamaMobCheckKrawczyk`, `kamiyamaMobCheckNotPeriod`, `kamiyamaMobCheckCharpoly6`,
  `certify_kamiyamaMob5_threeReal`, `certify_kamiyamaMob10_threeReal`,
  `kamiyamaMob_isPSSS_of_core`, `kamiyamaMob_isQUSS_of_core`, `kamiyamaMob_isPUSS_of_core`,
  `kamiyamaMob_isQUUS_of_core`.

## Source correspondence

* Specification file: `main.tex`.
* Section 5.3 (periodic orbits and stability multipliers): `certify_kamiyamaMob5_stepChain`,
  `certify_kamiyamaMob10_stepChain`, `kamiyamaMob_isPSSS_of_core`, `kamiyamaMob_isQUSS_of_core`,
  `kamiyamaMob_isPUSS_of_core`, `kamiyamaMob_isQUUS_of_core`.

## Formalization Notes

None (Erratum 3 is documented in `KamiyamaMobius/Map.lean`; chain and MVT certifiers reside in
`KamiyamaMobius/ChainCertifiers.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix Set

/-! ### Section 1: Core periodic-orbit, multiplier, and stepwise checkpoint certifiers -/

/-- Soundness of `kamiyamaMobGenIterVecIv false` at scaled point `x0`. -/
lemma kamiyamaMobIterVec_mem_scaled {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) (k : ℕ) (x0 : Fin 3 → ℤ) :
    (kamiyamaMobGenIterVecIv false cf k (ScaledVec3.ofScaled x0)).mem
      ((kamiyamaMobiusMap R θDeg E)^[k] (scaledVec3 x0)) := by
  rw [← kamiyamaMobGenMap_false R θDeg E]
  exact kamiyamaMobGenIterVecIv_mem false hcf k (ScaledVec3.ofScaled_mem x0)

/-- Soundness of `kamiyamaMobGenIterVecIv false` across a scaled `delta`-ball around `x0`. -/
lemma kamiyamaMobIterVec_mem_ball {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) (k : ℕ) {x0 : Fin 3 → ℤ} {delta : ℤ}
    (hdelta : 0 ≤ delta) {x : Fin 3 → ℝ}
    (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    (kamiyamaMobGenIterVecIv false cf k (ScaledVec3.ball x0 delta)).mem
      ((kamiyamaMobiusMap R θDeg E)^[k] x) := by
  rw [← kamiyamaMobGenMap_false R θDeg E]
  exact kamiyamaMobGenIterVecIv_mem false hcf k ((mem_closedBall_scaledVec3_iff_ball hdelta).mp hx)

/-- Soundness of `kamiyamaMobGenIterIv false` Jacobian component for an enclosed point `x`. -/
lemma kamiyamaMobIter_mem_box {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) (p : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}
    (hx : v.mem x) :
    (kamiyamaMobGenIterIv false cf p (v, ScaledMat3.id)).2.mem
      (Dynamics.jacobianMatrix ((kamiyamaMobiusMap R θDeg E)^[p]) x) := by
  rw [← kamiyamaMobGenMap_false R θDeg E,
    ← mul_one (Dynamics.jacobianMatrix ((kamiyamaMobGenMap false R θDeg E)^[p]) x)]
  exact (kamiyamaMobGenIterIv_mem false hcf p hx ScaledMat3.id_mem).2

/-- Soundness of `kamiyamaMobGenIterVecIv true` (printed variant) at scaled point `x0`. -/
lemma kamiyamaMobPrintedIterVec_mem_scaled {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) (k : ℕ) (x0 : Fin 3 → ℤ) :
    (kamiyamaMobGenIterVecIv true cf k (ScaledVec3.ofScaled x0)).mem
      ((kamiyamaMobiusMapPrinted R θDeg E)^[k] (scaledVec3 x0)) := by
  rw [← kamiyamaMobGenMap_true R θDeg E]
  exact kamiyamaMobGenIterVecIv_mem true hcf k (ScaledVec3.ofScaled_mem x0)

/-- Soundness of `kamiyamaMobGenIterIv true` (printed variant) Jacobian component. -/
lemma kamiyamaMobPrintedIter_mem_box {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) (p : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}
    (hx : v.mem x) :
    (kamiyamaMobGenIterIv true cf p (v, ScaledMat3.id)).2.mem
      (Dynamics.jacobianMatrix ((kamiyamaMobiusMapPrinted R θDeg E)^[p]) x) := by
  rw [← kamiyamaMobGenMap_true R θDeg E,
    ← mul_one (Dynamics.jacobianMatrix ((kamiyamaMobGenMap true R θDeg E)^[p]) x)]
  exact (kamiyamaMobGenIterIv_mem true hcf p hx ScaledMat3.id_mem).2

/-- Decidable six-node characteristic-polynomial root isolation check on `J : ScaledMat3`. -/
def kamiyamaMobCheckCharpoly6Mat (J : ScaledMat3) (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Bool :=
  decide (a₁ < b₁) && decide (b₁ ≤ a₂) && decide (a₂ < b₂) && decide (b₂ ≤ a₃) &&
    decide (a₃ < b₃) && decide ((J.charpolyAt (ivOfScaled a₁)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled b₁)).lo) &&
    decide (0 < (J.charpolyAt (ivOfScaled a₂)).lo) &&
    decide ((J.charpolyAt (ivOfScaled b₂)).hi < 0) &&
    decide ((J.charpolyAt (ivOfScaled a₃)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled b₃)).lo)

/-- Decidable Krawczyk fixed-point check for `(kamiyamaMobiusMap ...)^[p]` near `x0`. -/
def kamiyamaMobCheckKrawczyk (cf : KamiyamaMobIvCoeffs) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (Bint : Fin 3 → Fin 3 → ℤ) : Bool :=
  let fx0 := kamiyamaMobGenIterVecIv false cf p (ScaledVec3.ofScaled x0)
  let jbox := (kamiyamaMobGenIterIv false cf p (ScaledVec3.ball x0 delta, ScaledMat3.id)).2
  let eps0 := krawczykEps0 Bint fx0 x0
  let alpha := krawczykAlpha Bint jbox
  decide (ivMat3DetInt Bint ≠ 0) && decide (eps0 * ivScale + alpha * delta < delta * ivScale)

/-- Decidable exclusion of lower period `k` across the box around `x0`. -/
def kamiyamaMobCheckNotPeriod (cf : KamiyamaMobIvCoeffs) (k : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) : Bool :=
  let fk := kamiyamaMobGenIterVecIv false cf k (ScaledVec3.ball x0 delta)
  decide (0 < (fk.sub (ScaledVec3.ball x0 delta)).absMinMax)

/-- Decidable six-node characteristic-polynomial root isolation check. -/
def kamiyamaMobCheckCharpoly6 (cf : KamiyamaMobIvCoeffs) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Bool :=
  kamiyamaMobCheckCharpoly6Mat
    (kamiyamaMobGenIterIv false cf p (ScaledVec3.ball x0 delta, ScaledMat3.id)).2
    a₁ b₁ a₂ b₂ a₃ b₃

/-- Six-node certified periodic-orbit specification isolating all three real multipliers into
`Ioo (aᵢ / ivScale) (bᵢ / ivScale)`. -/
abbrev KamiyamaMobCoreRes (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (B : Set (Fin 3 → ℝ)) (p : ℕ)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Prop :=
  (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
    ∀ x ∈ B, Function.IsFixedPt (f^[p]) x → Function.minimalPeriod f x = p ∧
      ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
        ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
          ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
            HasThreeRealMultipliers f p x r₁ r₂ r₃

private lemma kamiyamaMob_notPeriod_of_check {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) R θDeg E)
    {k : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta)
    (hnp : kamiyamaMobCheckNotPeriod
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) k x0 delta = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ((kamiyamaMobiusMap R θDeg E)^[k]) x ≠ x := by
  simp only [kamiyamaMobCheckNotPeriod, decide_eq_true_eq] at hnp
  exact not_isFixedPt_of_scaledVec3 (kamiyamaMobIterVec_mem_ball hcf k hdelta hx)
    ((mem_closedBall_scaledVec3_iff_ball hdelta).mp hx) hnp

private lemma kamiyamaMob_krawczyk_and_mults {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true) {p : ℕ} (hp : 1 ≤ p)
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 < delta) {Bint : Fin 3 → Fin 3 → ℤ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hkraw : kamiyamaMobCheckKrawczyk
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) p x0 delta Bint = true)
    (hcp6 : kamiyamaMobCheckCharpoly6
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) p x0 delta
      a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    let f := kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)
    let B := Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
          ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
            ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
              HasThreeRealMultipliers f p x r₁ r₂ r₃ := by
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  simp only [kamiyamaMobCheckKrawczyk, Bool.and_eq_true, decide_eq_true_eq] at hkraw
  let cf := kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen
  let fx0 := kamiyamaMobGenIterVecIv false cf p (ScaledVec3.ofScaled x0)
  let jbox := (kamiyamaMobGenIterIv false cf p (ScaledVec3.ball x0 delta, ScaledMat3.id)).2
  have hbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      jbox.mem (Dynamics.jacobianMatrix ((kamiyamaMobiusMap ((rNum : ℝ) / rDen)
        ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[p]) y) := fun y hy ↦
    kamiyamaMobIter_mem_box hcf p (kamiyamaMobIterVec_mem_ball hcf 0 hdelta.le hy)
  refine ⟨existsUnique_fixedPt_of_ivKrawczyk (differentiable_kamiyamaMobiusMap_iterate _ _ _ p)
    x0 delta hdelta Bint fx0 jbox (kamiyamaMobIterVec_mem_scaled hcf p x0) hbox hkraw.1 hkraw.2,
    fun x hx hfp ↦ ?_⟩
  simp only [kamiyamaMobCheckCharpoly6, kamiyamaMobCheckCharpoly6Mat, Bool.and_eq_true,
    decide_eq_true_eq] at hcp6
  rcases hcp6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h12⟩, h2⟩, h23⟩, h3⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩
  exact hasThreeRealMultipliers_of_ivCharpoly6 hp hfp
    ((differentiable_kamiyamaMobiusMap_iterate _ _ _ p) x) (hbox x hx)
    h1 h12 h2 h23 h3 hs1 hs2 hs3 hs4 hs5 hs6

/-- Certifies a minimal-period-`5` cycle of `kamiyamaMobiusMap` with six-node multiplier bounds. -/
theorem certify_kamiyamaMob5_threeReal {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true)
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 < delta) {Bint : Fin 3 → Fin 3 → ℤ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hkraw : kamiyamaMobCheckKrawczyk
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 5 x0 delta Bint = true)
    (hnp1 : kamiyamaMobCheckNotPeriod
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 1 x0 delta = true)
    (hcp6 : kamiyamaMobCheckCharpoly6
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 5 x0 delta
      a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaMobCoreRes
      (kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))
      (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) 5 a₁ b₁ a₂ b₂ a₃ b₃ := by
  have hcore :=
    kamiyamaMob_krawczyk_and_mults hrDen heDen hang (by decide : 1 ≤ 5) hdelta hkraw hcp6
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  exact ⟨hcore.1, fun x hx hfp ↦ ⟨minimalPeriod_eq_five hfp (by
    simpa [Function.iterate_one] using kamiyamaMob_notPeriod_of_check hcf hdelta.le hnp1 hx),
    hcore.2 x hx hfp⟩⟩

/-- Certifies a minimal-period-`10` cycle of `kamiyamaMobiusMap` with six-node multiplier bounds.
-/
theorem certify_kamiyamaMob10_threeReal {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true)
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 < delta) {Bint : Fin 3 → Fin 3 → ℤ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hkraw : kamiyamaMobCheckKrawczyk
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 10 x0 delta Bint = true)
    (hnp1 : kamiyamaMobCheckNotPeriod
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 1 x0 delta = true)
    (hnp2 : kamiyamaMobCheckNotPeriod
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 2 x0 delta = true)
    (hnp5 : kamiyamaMobCheckNotPeriod
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 5 x0 delta = true)
    (hcp6 : kamiyamaMobCheckCharpoly6
      (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen) 10 x0 delta
      a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaMobCoreRes
      (kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))
      (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) 10 a₁ b₁ a₂ b₂ a₃ b₃ := by
  have hcore :=
    kamiyamaMob_krawczyk_and_mults hrDen heDen hang (by decide : 1 ≤ 10) hdelta hkraw hcp6
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  exact ⟨hcore.1, fun x hx hfp ↦ ⟨minimalPeriod_eq_ten hfp
    (by simpa [Function.iterate_one] using kamiyamaMob_notPeriod_of_check hcf hdelta.le hnp1 hx)
    (kamiyamaMob_notPeriod_of_check hcf hdelta.le hnp2 hx)
    (kamiyamaMob_notPeriod_of_check hcf hdelta.le hnp5 hx), hcore.2 x hx hfp⟩⟩

/-- Stepwise checkpoint check for `p`-step point vector trace `pt : Fin (p + 1) → ScaledVec3`. -/
def kamiyamaMobCheckVecChain (printed : Bool) (cf : KamiyamaMobIvCoeffs) (p : ℕ)
    (x0 : Fin 3 → ℤ) (pt : Fin (p + 1) → ScaledVec3) : Bool :=
  decide (pt 0 = ScaledVec3.ofScaled x0) &&
    finAllBool p fun k ↦
      decide (kamiyamaMobGenStepVecIv printed cf (pt k.castSucc) = pt k.succ)

/-- Stepwise checkpoint check for `p`-step box+Jacobian trace
`st : Fin (p + 1) → ScaledVec3 × ScaledMat3`. -/
def kamiyamaMobCheckBoxChain (printed : Bool) (cf : KamiyamaMobIvCoeffs) (p : ℕ)
    (x0 : Fin 3 → ℤ) (delta : ℤ) (st : Fin (p + 1) → ScaledVec3 × ScaledMat3) : Bool :=
  decide (st 0 = (ScaledVec3.ball x0 delta, ScaledMat3.id)) &&
    finAllBool p fun k ↦
      decide (kamiyamaMobGenStepIv printed cf (st k.castSucc) = st k.succ)

/-- Constant-depth checkpointed certifier for period-`5` cycles (Krawczyk, non-period `1`, and
6-node real multiplier isolation). -/
def kamiyamaMobCheckStepChain5 (cf : KamiyamaMobIvCoeffs) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (Bint : Fin 3 → Fin 3 → ℤ) (pt : Fin 6 → ScaledVec3) (st : Fin 6 → ScaledVec3 × ScaledMat3)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Bool :=
  let J := (st 5).2; let ball := ScaledVec3.ball x0 delta
  let eps0 := krawczykEps0 Bint (pt 5) x0; let alpha := krawczykAlpha Bint J
  decide (0 < delta) &&
    kamiyamaMobCheckVecChain false cf 5 x0 pt &&
    kamiyamaMobCheckBoxChain false cf 5 x0 delta st &&
    decide (ivMat3DetInt Bint ≠ 0) &&
    decide (eps0 * ivScale + alpha * delta < delta * ivScale) &&
    decide (0 < ((st 1).1.sub ball).absMinMax) &&
    kamiyamaMobCheckCharpoly6Mat J a₁ b₁ a₂ b₂ a₃ b₃

/-- Constant-depth checkpointed certifier for period-`10` cycles (Krawczyk, non-period `1, 2, 5`,
and 6-node real multiplier isolation). -/
def kamiyamaMobCheckStepChain10 (cf : KamiyamaMobIvCoeffs) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (Bint : Fin 3 → Fin 3 → ℤ) (pt : Fin 11 → ScaledVec3) (st : Fin 11 → ScaledVec3 × ScaledMat3)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Bool :=
  let J := (st 10).2; let ball := ScaledVec3.ball x0 delta
  let eps0 := krawczykEps0 Bint (pt 10) x0; let alpha := krawczykAlpha Bint J
  decide (0 < delta) &&
    kamiyamaMobCheckVecChain false cf 10 x0 pt &&
    kamiyamaMobCheckBoxChain false cf 10 x0 delta st &&
    decide (ivMat3DetInt Bint ≠ 0) &&
    decide (eps0 * ivScale + alpha * delta < delta * ivScale) &&
    decide (0 < ((st 1).1.sub ball).absMinMax) &&
    decide (0 < ((st 2).1.sub ball).absMinMax) &&
    decide (0 < ((st 5).1.sub ball).absMinMax) &&
    kamiyamaMobCheckCharpoly6Mat J a₁ b₁ a₂ b₂ a₃ b₃

/-- Soundness of a verified pointwise checkpoint trace `kamiyamaMobCheckVecChain`. -/
lemma kamiyamaMobVecChain_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {p : ℕ} {x0 : Fin 3 → ℤ}
    {pt : Fin (p + 1) → ScaledVec3}
    (hpt : kamiyamaMobCheckVecChain printed cf p x0 pt = true) :
    ∀ (k : ℕ) (hk : k ≤ p),
      (pt ⟨k, by omega⟩).mem (((kamiyamaMobGenMap printed R θDeg E)^[k]) (scaledVec3 x0)) := by
  simp only [kamiyamaMobCheckVecChain, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hpt
  intro k; induction k with
  | zero =>
      intro _; rw [show (⟨0, by omega⟩ : Fin (p + 1)) = 0 from rfl, hpt.1, Function.iterate_zero]
      exact ScaledVec3.ofScaled_mem x0
  | succ j ih =>
      intro hk; have hj := hpt.2 ⟨j, by omega⟩
      rw [Function.iterate_succ_apply',
        show (⟨j + 1, by omega⟩ : Fin (p + 1)) = (⟨j, by omega⟩ : Fin p).succ from rfl, ← hj]
      exact kamiyamaMobGenStepVecIv_mem printed hcf (ih (by omega))

/-- Soundness of a verified stepwise map+Jacobian trace starting from `(v0, ScaledMat3.id)`. -/
lemma kamiyamaMobJacChain_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {p : ℕ} {v0 : ScaledVec3} {x : Fin 3 → ℝ}
    (hx : v0.mem x) {st : Fin (p + 1) → ScaledVec3 × ScaledMat3}
    (h0 : st 0 = (v0, ScaledMat3.id))
    (hstep : ∀ j : Fin p, kamiyamaMobGenStepIv printed cf (st j.castSucc) = st j.succ) :
    ∀ (k : ℕ) (hk : k ≤ p),
      (st ⟨k, by omega⟩).1.mem (((kamiyamaMobGenMap printed R θDeg E)^[k]) x) ∧
        (st ⟨k, by omega⟩).2.mem
          (Dynamics.jacobianMatrix ((kamiyamaMobGenMap printed R θDeg E)^[k]) x) := by
  have hdiff : Differentiable ℝ (kamiyamaMobGenMap printed R θDeg E) := by
    cases printed
    · exact differentiable_kamiyamaMobiusMap R θDeg E
    · exact differentiable_kamiyamaMobiusMapPrinted R θDeg E
  intro k; induction k with
  | zero =>
      intro _; rw [show (⟨0, by omega⟩ : Fin (p + 1)) = 0 from rfl, h0, Function.iterate_zero,
        jacobianMatrix_id]
      exact ⟨hx, ScaledMat3.id_mem⟩
  | succ j ih =>
      intro hk; obtain ⟨ihv, ihm⟩ := ih (by omega); have hj := hstep ⟨j, by omega⟩
      rw [Function.iterate_succ_apply', jacobianMatrix_iterate_succ hdiff,
        show (⟨j + 1, by omega⟩ : Fin (p + 1)) = (⟨j, by omega⟩ : Fin p).succ from rfl, ← hj]
      exact kamiyamaMobGenStepIv_mem printed hcf ihv ihm

/-- Soundness of a verified box+Jacobian checkpoint trace `kamiyamaMobCheckBoxChain`. -/
lemma kamiyamaMobBoxChain_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {p : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ}
    (hdel : 0 ≤ delta) {st : Fin (p + 1) → ScaledVec3 × ScaledMat3}
    (hst : kamiyamaMobCheckBoxChain printed cf p x0 delta st = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ∀ (k : ℕ) (hk : k ≤ p),
      (st ⟨k, by omega⟩).1.mem (((kamiyamaMobGenMap printed R θDeg E)^[k]) x) ∧
        (st ⟨k, by omega⟩).2.mem
          (Dynamics.jacobianMatrix ((kamiyamaMobGenMap printed R θDeg E)^[k]) x) := by
  simp only [kamiyamaMobCheckBoxChain, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hst
  exact kamiyamaMobJacChain_mem printed hcf ((mem_closedBall_scaledVec3_iff_ball hdel).mp hx)
    hst.1 hst.2

/-- Soundness of the O(1)-depth checkpointed period-`5` certifier `kamiyamaMobCheckStepChain5`. -/
theorem certify_kamiyamaMob5_stepChain {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hcf : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true)
    {x0 : Fin 3 → ℤ} {delta : ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {pt : Fin 6 → ScaledVec3}
    {st : Fin 6 → ScaledVec3 × ScaledMat3} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hchk : kamiyamaMobCheckStepChain5 cf x0 delta Bint pt st a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaMobCoreRes
      (kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))
      (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) 5 a₁ b₁ a₂ b₂ a₃ b₃ := by
  obtain ⟨_, _, hcfm⟩ := kamiyamaMobCoeffsMem_of_check hcf
  simp only [kamiyamaMobCheckStepChain5, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hdel, hpt⟩, hst⟩, hdet⟩, hctr⟩, hnp1⟩, hcp6⟩
  have hfx0 : (pt 5).mem
      (((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[5])
        (scaledVec3 x0)) := by
    rw [← kamiyamaMobGenMap_false]; exact kamiyamaMobVecChain_mem false hcfm hpt 5 le_rfl
  have hbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      (st 5).2.mem (Dynamics.jacobianMatrix ((kamiyamaMobiusMap ((rNum : ℝ) / rDen)
        ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[5]) y) := fun y hy ↦ by
    rw [← kamiyamaMobGenMap_false]
    exact (kamiyamaMobBoxChain_mem false hcfm hdel.le hst hy 5 le_rfl).2
  refine ⟨existsUnique_fixedPt_of_ivKrawczyk (differentiable_kamiyamaMobiusMap_iterate _ _ _ 5)
    x0 delta hdel Bint _ _ hfx0 hbox hdet hctr, fun x hx hfp ↦ ⟨?_, ?_⟩⟩
  · have hb := (mem_closedBall_scaledVec3_iff_ball hdel.le).mp hx
    have hbx1 : (st 1).1.mem
        ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)) x) := by
      rw [← Function.iterate_one (kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
        ((eNum : ℝ) / eDen)), ← kamiyamaMobGenMap_false]
      exact (kamiyamaMobBoxChain_mem false hcfm hdel.le hst hx 1 (by decide)).1
    exact minimalPeriod_eq_five hfp (not_isFixedPt_of_scaledVec3 hbx1 hb hnp1)
  · simp only [kamiyamaMobCheckCharpoly6Mat, Bool.and_eq_true, decide_eq_true_eq] at hcp6
    rcases hcp6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h12⟩, h2⟩, h23⟩, h3⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩
    exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) hfp
      ((differentiable_kamiyamaMobiusMap_iterate _ _ _ 5) x) (hbox x hx)
      h1 h12 h2 h23 h3 hs1 hs2 hs3 hs4 hs5 hs6

/-- Soundness of the O(1)-depth checkpointed period-`10` certifier `kamiyamaMobCheckStepChain10`.
-/
theorem certify_kamiyamaMob10_stepChain {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hcf : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true)
    {x0 : Fin 3 → ℤ} {delta : ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {pt : Fin 11 → ScaledVec3}
    {st : Fin 11 → ScaledVec3 × ScaledMat3} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hchk : kamiyamaMobCheckStepChain10 cf x0 delta Bint pt st a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaMobCoreRes
      (kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))
      (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) 10 a₁ b₁ a₂ b₂ a₃ b₃ := by
  obtain ⟨_, _, hcfm⟩ := kamiyamaMobCoeffsMem_of_check hcf
  simp only [kamiyamaMobCheckStepChain10, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hdel, hpt⟩, hst⟩, hdet⟩, hctr⟩, hnp1⟩, hnp2⟩, hnp5⟩, hcp6⟩
  have hfx0 : (pt 10).mem
      (((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[10])
        (scaledVec3 x0)) := by
    rw [← kamiyamaMobGenMap_false]; exact kamiyamaMobVecChain_mem false hcfm hpt 10 le_rfl
  have hbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      (st 10).2.mem (Dynamics.jacobianMatrix ((kamiyamaMobiusMap
        ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[10]) y) :=
    fun y hy ↦ by
    rw [← kamiyamaMobGenMap_false]
    exact (kamiyamaMobBoxChain_mem false hcfm hdel.le hst hy 10 le_rfl).2
  refine ⟨existsUnique_fixedPt_of_ivKrawczyk (differentiable_kamiyamaMobiusMap_iterate _ _ _ 10)
    x0 delta hdel Bint _ _ hfx0 hbox hdet hctr, fun x hx hfp ↦ ⟨?_, ?_⟩⟩
  · have hb := (mem_closedBall_scaledVec3_iff_ball hdel.le).mp hx
    have hbx := kamiyamaMobBoxChain_mem false hcfm hdel.le hst hx
    exact minimalPeriod_eq_ten hfp
      (not_isFixedPt_of_scaledVec3 (by
        rw [← Function.iterate_one (kamiyamaMobiusMap _ _ _), ← kamiyamaMobGenMap_false]
        exact (hbx 1 (by decide)).1) hb hnp1)
      (not_isFixedPt_of_scaledVec3 (by
        rw [← kamiyamaMobGenMap_false]; exact (hbx 2 (by decide)).1) hb hnp2)
      (not_isFixedPt_of_scaledVec3 (by
        rw [← kamiyamaMobGenMap_false]; exact (hbx 5 (by decide)).1) hb hnp5)
  · simp only [kamiyamaMobCheckCharpoly6Mat, Bool.and_eq_true, decide_eq_true_eq] at hcp6
    rcases hcp6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h12⟩, h2⟩, h23⟩, h3⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩
    exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) hfp
      ((differentiable_kamiyamaMobiusMap_iterate _ _ _ 10) x) (hbox x hx)
      h1 h12 h2 h23 h3 hs1 hs2 hs3 hs4 hs5 hs6

/-- Upgrades `KamiyamaMobCoreRes` to `IsPSSSPt` and `IsDiscreteAttractingPt`. -/
theorem kamiyamaMob_isPSSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1l : -ivScale ≤ a₁) (h1u : b₁ ≤ ivScale)
    (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale) (h3l : -ivScale ≤ a₃) (h3u : b₃ ≤ ivScale)
    (hcore : KamiyamaMobCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsPSSSPt f p x ∧
          Dynamics.IsDiscreteAttractingPt (f^[p]) x ∧
          ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
            ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
              ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
                HasThreeRealMultipliers f p x r₁ r₂ r₃ :=
  ⟨hcore.1, fun x hx hfp ↦ by
    obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
    have hp : IsPSSSPt f p x := ⟨r₁, r₂, r₃, hmult, abs_lt_one_of_Ioo_scaled h1l h1u hr1,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, abs_lt_one_of_Ioo_scaled h3l h3u hr3⟩
    exact ⟨hmp, hp, hp.isDiscreteAttractingPt, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩⟩

/-- Upgrades `KamiyamaMobCoreRes` to `IsQUSSPt` and `IsDiscreteSaddlePt` (`|r₁| < 1`, `|r₂| < 1`,
`1 < r₃`). -/
theorem kamiyamaMob_isQUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1l : -ivScale ≤ a₁) (h1u : b₁ ≤ ivScale)
    (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale) (h3l : ivScale ≤ a₃)
    (hcore : KamiyamaMobCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsQUSSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x ∧
          ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
            ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
              ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
                HasThreeRealMultipliers f p x r₁ r₂ r₃ :=
  ⟨hcore.1, fun x hx hfp ↦ by
    obtain ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hcore.2 x hx hfp
    have hq : IsQUSSPt f p x := ⟨r₂, r₃, r₁, hasThreeRealMultipliers_perm231 hmult,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, one_lt_abs_of_Ioo_scaled (Or.inr h3l) hr3,
      abs_lt_one_of_Ioo_scaled h1l h1u hr1⟩
    exact ⟨hmp, hq, hq.isDiscreteSaddlePt, r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩⟩

/-- Upgrades `KamiyamaMobCoreRes` to `IsPUSSPt` and `IsDiscreteSaddlePt` (`r₁ < -1`, `|r₂| < 1`,
`|r₃| < 1`). -/
theorem kamiyamaMob_isPUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1u : b₁ ≤ -ivScale) (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale)
    (h3l : -ivScale ≤ a₃) (h3u : b₃ ≤ ivScale)
    (hcore : KamiyamaMobCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsPUSSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦ by
    obtain ⟨hmp, r₁, hr1, _, hr2, _, hr3, hmult⟩ := hcore.2 x hx hfp
    have hp : IsPUSSPt f p x := ⟨_, _, r₁, hasThreeRealMultipliers_perm231 hmult,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, abs_lt_one_of_Ioo_scaled h3l h3u hr3,
      one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
    exact ⟨hmp, hp, hp.isDiscreteSaddlePt⟩⟩

/-- Upgrades `KamiyamaMobCoreRes` to `IsQUUSPt` and `IsDiscreteSaddlePt` (`r₁ < -1`, `|r₂| < 1`,
`1 < r₃`). -/
theorem kamiyamaMob_isQUUS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1u : b₁ ≤ -ivScale) (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale)
    (h3l : ivScale ≤ a₃) (hcore : KamiyamaMobCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsQUUSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦ by
    obtain ⟨hmp, r₁, hr1, _, hr2, _, hr3, hmult⟩ := hcore.2 x hx hfp
    have hq : IsQUUSPt f p x := ⟨_, _, r₁, hasThreeRealMultipliers_perm231 hmult,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, one_lt_abs_of_Ioo_scaled (Or.inr h3l) hr3,
      one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
    exact ⟨hmp, hq, hq.isDiscreteSaddlePt⟩⟩

end Papers.arxiv_2509_12943
