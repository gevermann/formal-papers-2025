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
public import Papers.arxiv_2509_12943.KamiyamaMobius.Map

/-!
# Scaled-Integer Interval Engine for the 3D Möbius Kamiyama Map

This module provides the packed interval coefficients (`KamiyamaMobIvCoeffs`), memoized parameter
verification (`kamiyamaMobCheckCoeffs`), and stepwise map + Jacobian propagators
(`kamiyamaMobGenStepVecIv`, `kamiyamaMobGenStepIv`) on `ScaledInterval`, `ScaledVec3`, and
`ScaledMat3` (reusing `CertifiedOrbits.Basic` and `ivCosSinDegFast`) for `kamiyamaMobiusMap` and
`kamiyamaMobiusMapPrinted` under standard Lean axioms.

## Main declarations

* Packed coefficients and steppers: `KamiyamaMobIvCoeffs`, `kamiyamaMobCheckAngle`,
  `kamiyamaMobMakeCoeffs`, `kamiyamaMobMakeCoeffsFast`, `kamiyamaMobCheckCoeffs`,
  `kamiyamaMobGenStepVecIv`, `kamiyamaMobGenStepIv`, `kamiyamaMobGenIterVecIv`,
  `kamiyamaMobGenIterIv`.
* Selector and soundness lemmas: `kamiyamaMobGenMap`, `kamiyamaMobGenMap_def`,
  `kamiyamaMobGenMap_false`, `kamiyamaMobGenMap_true`, `kamiyamaMobCoeffsMem`,
  `kamiyamaMobMakeCoeffs_mem`, `kamiyamaMobCoeffsMem_of_check`, `kamiyamaMobGenStepVecIv_mem`,
  `kamiyamaMobGenIterVecIv_mem`, `kamiyamaMobGenStepIv_mem`, `kamiyamaMobGenIterIv_mem`.

## Source correspondence

* Specification file: `main.tex`.
* Rigorous interval engine supporting Sections 4.2, 5.3, and 5.4 (`KamiyamaMobius/Certifiers.lean`,
  `KamiyamaMobius/ChainCertifiers.lean`, and the orbit modules).

## Formalization Notes

None (Erratum 3 is documented in `KamiyamaMobius/Map.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix

/-! ### Section 1: Memoized interval coefficients and map/Jacobian steppers -/

/-- Precomputed interval coefficients `(R cos θ, R sin θ, R - 9/10, 2(R - 9/10), E)`. -/
structure KamiyamaMobIvCoeffs where
  /-- Enclosure of `R * cos θ`. -/
  rc : ScaledInterval
  /-- Enclosure of `R * sin θ`. -/
  rs : ScaledInterval
  /-- Enclosure of `R - 9 / 10`. -/
  k : ScaledInterval
  /-- Enclosure of `2 * (R - 9 / 10)`. -/
  twok : ScaledInterval
  /-- Enclosure of `E`. -/
  e : ScaledInterval
  deriving DecidableEq

/-- Decidable angle-range validity check (`10 * |θ / 4| ≤ 4`) for `ivCosSinDegFast_mem`. -/
def kamiyamaMobCheckAngle (thNum : ℤ) (thDen : ℕ) : Bool :=
  decide (0 < thDen) &&
    decide (10 * ivAbsMax (ivCosSinDegU thNum thDen) ≤ 4 * ivScale)

/-- Precompute interval coefficients for rational `(R, θDeg, E)` via `ivCosSinDegFast`. -/
def kamiyamaMobMakeCoeffs (rNum : ℤ) (rDen : ℕ) (thNum : ℤ) (thDen : ℕ)
    (eNum : ℤ) (eDen : ℕ) : KamiyamaMobIvCoeffs :=
  let rIv := ivOfRat rNum rDen; let cs := ivCosSinDegFast thNum thDen
  let kIv := rIv.sub (ivOfRat 9 10)
  ⟨rIv.mul ivScaleNat cs.1, rIv.mul ivScaleNat cs.2, kIv, ivScaleInt 2 kIv,
    ivOfRat eNum eDen⟩

/-- Precompute interval coefficients for rational `(R, θDeg, E)` via `ivCosSinDegFast`. -/
def kamiyamaMobMakeCoeffsFast (rNum : ℤ) (rDen : ℕ) (thNum : ℤ) (thDen : ℕ)
    (eNum : ℤ) (eDen : ℕ) : KamiyamaMobIvCoeffs :=
  kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen

/-- Decidable verification of parameter positivity, angle bound, and exact memoized `cf`. -/
def kamiyamaMobCheckCoeffs (rNum : ℤ) (rDen : ℕ) (thNum : ℤ) (thDen : ℕ)
    (eNum : ℤ) (eDen : ℕ) (cf : KamiyamaMobIvCoeffs) : Bool :=
  decide (0 < rDen) && decide (0 < eDen) && kamiyamaMobCheckAngle thNum thDen &&
    decide (kamiyamaMobMakeCoeffsFast rNum rDen thNum thDen eNum eDen = cf)

/-- One interval evaluation step of `kamiyamaMobiusMap` (`printed = false`) or
`kamiyamaMobiusMapPrinted` (`printed = true`). -/
def kamiyamaMobGenStepVecIv (printed : Bool) (cf : KamiyamaMobIvCoeffs)
    (v : ScaledVec3) : ScaledVec3 :=
  let r2 := (v.x0.sq ivScaleNat).add (v.x1.sq ivScaleNat)
  let kr2 := cf.k.mul ivScaleNat r2
  let nx := (((cf.rc.mul ivScaleNat v.x0).sub (cf.rs.mul ivScaleNat v.x1)).sub kr2).add
    (cf.e.mul ivScaleNat v.x2)
  let ny := if printed
    then ((cf.rs.mul ivScaleNat v.x0).sub (cf.rc.mul ivScaleNat v.x1)).sub kr2
    else ((cf.rs.mul ivScaleNat v.x0).add (cf.rc.mul ivScaleNat v.x1)).sub kr2
  ⟨nx, ny, v.x0⟩

/-- One interval evaluation step of map + Jacobian product. -/
def kamiyamaMobGenStepIv (printed : Bool) (cf : KamiyamaMobIvCoeffs)
    (st : ScaledVec3 × ScaledMat3) : ScaledVec3 × ScaledMat3 :=
  let v := st.1; let m := st.2
  let j00 := cf.rc.sub (cf.twok.mul ivScaleNat v.x0)
  let j01 := cf.rs.neg.sub (cf.twok.mul ivScaleNat v.x1)
  let j10 := cf.rs.sub (cf.twok.mul ivScaleNat v.x0)
  let j11 := (if printed then cf.rc.neg else cf.rc).sub (cf.twok.mul ivScaleNat v.x1)
  let r0 : ScaledVec3 :=
    ⟨((j00.mul ivScaleNat m.r0.x0).add (j01.mul ivScaleNat m.r1.x0)).add
        (cf.e.mul ivScaleNat m.r2.x0),
     ((j00.mul ivScaleNat m.r0.x1).add (j01.mul ivScaleNat m.r1.x1)).add
        (cf.e.mul ivScaleNat m.r2.x1),
     ((j00.mul ivScaleNat m.r0.x2).add (j01.mul ivScaleNat m.r1.x2)).add
        (cf.e.mul ivScaleNat m.r2.x2)⟩
  let r1 : ScaledVec3 :=
    ⟨(j10.mul ivScaleNat m.r0.x0).add (j11.mul ivScaleNat m.r1.x0),
     (j10.mul ivScaleNat m.r0.x1).add (j11.mul ivScaleNat m.r1.x1),
     (j10.mul ivScaleNat m.r0.x2).add (j11.mul ivScaleNat m.r1.x2)⟩
  (kamiyamaMobGenStepVecIv printed cf v, ⟨r0, r1, m.r0⟩)

/-- Iterated interval evaluation of `kamiyamaMobiusMap` / `kamiyamaMobiusMapPrinted`. -/
def kamiyamaMobGenIterVecIv (printed : Bool) (cf : KamiyamaMobIvCoeffs) :
    ℕ → ScaledVec3 → ScaledVec3
  | 0, v => v
  | k + 1, v => kamiyamaMobGenStepVecIv printed cf (kamiyamaMobGenIterVecIv printed cf k v)

/-- Iterated interval evaluation of map + Jacobian. -/
def kamiyamaMobGenIterIv (printed : Bool) (cf : KamiyamaMobIvCoeffs) :
    ℕ → ScaledVec3 × ScaledMat3 → ScaledVec3 × ScaledMat3
  | 0, st => st
  | k + 1, st => kamiyamaMobGenStepIv printed cf (kamiyamaMobGenIterIv printed cf k st)

/-- Selector between `kamiyamaMobiusMap` (`printed = false`) and `kamiyamaMobiusMapPrinted`. -/
noncomputable def kamiyamaMobGenMap (printed : Bool) (R θDeg E : ℝ) :
    (Fin 3 → ℝ) → Fin 3 → ℝ :=
  if printed then kamiyamaMobiusMapPrinted R θDeg E else kamiyamaMobiusMap R θDeg E

/-- Definitional unfolding of `kamiyamaMobGenMap`. -/
lemma kamiyamaMobGenMap_def (printed : Bool) (R θDeg E : ℝ) :
    kamiyamaMobGenMap printed R θDeg E =
      if printed then kamiyamaMobiusMapPrinted R θDeg E else kamiyamaMobiusMap R θDeg E := rfl

/-- Specialization of `kamiyamaMobGenMap` at `printed = false`. -/
@[simp] lemma kamiyamaMobGenMap_false (R θDeg E : ℝ) :
    kamiyamaMobGenMap false R θDeg E = kamiyamaMobiusMap R θDeg E := rfl

/-- Specialization of `kamiyamaMobGenMap` at `printed = true`. -/
@[simp] lemma kamiyamaMobGenMap_true (R θDeg E : ℝ) :
    kamiyamaMobGenMap true R θDeg E = kamiyamaMobiusMapPrinted R θDeg E := rfl

/-- Membership predicate for `KamiyamaMobIvCoeffs` relative to real `(R, θDeg, E)`. -/
def kamiyamaMobCoeffsMem (cf : KamiyamaMobIvCoeffs) (R θDeg E : ℝ) : Prop :=
  let θ := θDeg * Real.pi / 180
  cf.rc.mem ivScaleNat (R * Real.cos θ) ∧ cf.rs.mem ivScaleNat (R * Real.sin θ) ∧
    cf.k.mem ivScaleNat (R - 9 / 10) ∧ cf.twok.mem ivScaleNat (2 * (R - 9 / 10)) ∧
    cf.e.mem ivScaleNat E

/-- Soundness of `kamiyamaMobMakeCoeffs` under `kamiyamaMobCheckAngle`. -/
lemma kamiyamaMobMakeCoeffs_mem {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hr : 0 < rDen) (he : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true) :
    kamiyamaMobCoeffsMem (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen)
      ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen) := by
  simp only [kamiyamaMobCheckAngle, Bool.and_eq_true, decide_eq_true_eq] at hang
  have hrIv := ivOfRat_mem rNum hr
  obtain ⟨hc, hs⟩ := ivCosSinDegFast_mem thNum hang.1 hang.2
  have h910 : (ivOfRat 9 10).mem ivScaleNat (9 / 10 : ℝ) := by
    rw [show (9 / 10 : ℝ) = ((9 : ℤ) : ℝ) / (10 : ℕ) by norm_num]
    exact ivOfRat_mem 9 (by decide)
  have hk := ScaledInterval.mem_sub hrIv h910
  have h2k : (ivScaleInt 2 ((ivOfRat rNum rDen).sub (ivOfRat 9 10))).mem ivScaleNat
      (2 * ((rNum : ℝ) / rDen - 9 / 10)) := by
    rw [← show ((2 : ℤ) : ℝ) = 2 by norm_num]; exact ivScaleInt_mem 2 hk
  exact ⟨ScaledInterval.mem_mul ivScaleNat_pos hrIv hc,
    ScaledInterval.mem_mul ivScaleNat_pos hrIv hs, hk, h2k, ivOfRat_mem eNum he⟩

/-- Soundness of `kamiyamaMobCheckCoeffs`. -/
lemma kamiyamaMobCoeffsMem_of_check {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hchk : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true) :
    0 < rDen ∧ 0 < eDen ∧ kamiyamaMobCoeffsMem cf
      ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen) := by
  simp only [kamiyamaMobCheckCoeffs, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hr, he⟩, hang⟩, rfl⟩
  exact ⟨hr, he, kamiyamaMobMakeCoeffs_mem hr he hang⟩

private lemma kamiyamaMob_mul_row (j00 j01 e j10 j11 : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    (!![j00, j01, e; j10, j11, 0; 1, 0, 0] * M) i j = match i with
      | 0 => j00 * M 0 j + j01 * M 1 j + e * M 2 j
      | 1 => j10 * M 0 j + j11 * M 1 j
      | 2 => M 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  match i with
  | 0 => change j00 * _ + j01 * _ + e * _ = _; ring
  | 1 => change j10 * _ + j11 * _ + 0 * _ = _; ring
  | 2 => change 1 * _ + 0 * _ + 0 * _ = _; ring

/-- One-step soundness of `kamiyamaMobGenStepVecIv`. -/
lemma kamiyamaMobGenStepVecIv_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs}
    {R θDeg E : ℝ} (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {v : ScaledVec3} {x : Fin 3 → ℝ}
    (hx : v.mem x) :
    (kamiyamaMobGenStepVecIv printed cf v).mem (kamiyamaMobGenMap printed R θDeg E x) := by
  rcases hcf with ⟨hrc, hrs, hk, _, he⟩
  have hr2 := ScaledInterval.mem_add (ScaledInterval.mem_sq ivScaleNat_pos hx.1)
    (ScaledInterval.mem_sq ivScaleNat_pos hx.2.1)
  have hkr2 := ScaledInterval.mem_mul ivScaleNat_pos hk hr2
  cases printed
  · simp only [kamiyamaMobGenStepVecIv, kamiyamaMobGenMap_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [kamiyamaMobiusMap_apply]
      exact ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.2.1)) hkr2)
        (ScaledInterval.mem_mul ivScaleNat_pos he hx.2.2)
    · rw [kamiyamaMobiusMap_apply]
      exact ScaledInterval.mem_sub (ScaledInterval.mem_add
        (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.2.1)) hkr2
    · rw [kamiyamaMobiusMap_apply]; exact hx.1
  · simp only [kamiyamaMobGenStepVecIv, kamiyamaMobGenMap_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [kamiyamaMobiusMapPrinted_apply]
      exact ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.2.1)) hkr2)
        (ScaledInterval.mem_mul ivScaleNat_pos he hx.2.2)
    · rw [kamiyamaMobiusMapPrinted_apply]
      exact ScaledInterval.mem_sub (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.2.1)) hkr2
    · rw [kamiyamaMobiusMapPrinted_apply]; exact hx.1

/-- Iterated soundness of `kamiyamaMobGenIterVecIv`. -/
lemma kamiyamaMobGenIterVecIv_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs}
    {R θDeg E : ℝ} (hcf : kamiyamaMobCoeffsMem cf R θDeg E) :
    ∀ (k : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}, v.mem x →
      (kamiyamaMobGenIterVecIv printed cf k v).mem ((kamiyamaMobGenMap printed R θDeg E)^[k] x)
  | 0, _, _, hx => hx
  | k + 1, v, x, hx => by
      rw [kamiyamaMobGenIterVecIv, Function.iterate_succ_apply']
      exact kamiyamaMobGenStepVecIv_mem printed hcf (kamiyamaMobGenIterVecIv_mem printed hcf k hx)

/-- One-step soundness of `kamiyamaMobGenStepIv`. -/
lemma kamiyamaMobGenStepIv_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs}
    {R θDeg E : ℝ} (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {v : ScaledVec3} {m : ScaledMat3}
    {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hx : v.mem x) (hm : m.mem M) :
    (kamiyamaMobGenStepIv printed cf (v, m)).1.mem (kamiyamaMobGenMap printed R θDeg E x) ∧
      (kamiyamaMobGenStepIv printed cf (v, m)).2.mem
        (Dynamics.jacobianMatrix (kamiyamaMobGenMap printed R θDeg E) x * M) := by
  refine ⟨kamiyamaMobGenStepVecIv_mem printed hcf hx, ?_⟩
  rcases hcf with ⟨hrc, hrs, _, h2k, he⟩
  have hx0 : v.x0.mem ivScaleNat (x 0) := hx.1
  have hx1 : v.x1.mem ivScaleNat (x 1) := hx.2.1
  let θ := θDeg * Real.pi / 180
  let j00r := R * Real.cos θ - 2 * (R - 9 / 10) * x 0
  let j01r := -(R * Real.sin θ) - 2 * (R - 9 / 10) * x 1
  let j10r := R * Real.sin θ - 2 * (R - 9 / 10) * x 0
  let j11r := (if printed then -(R * Real.cos θ) else R * Real.cos θ) - 2 * (R - 9 / 10) * x 1
  have hj00 : (cf.rc.sub (cf.twok.mul ivScaleNat v.x0)).mem ivScaleNat j00r :=
    ScaledInterval.mem_sub hrc (ScaledInterval.mem_mul ivScaleNat_pos h2k hx0)
  have hj01 : (cf.rs.neg.sub (cf.twok.mul ivScaleNat v.x1)).mem ivScaleNat j01r :=
    ScaledInterval.mem_sub (ScaledInterval.mem_neg hrs)
      (ScaledInterval.mem_mul ivScaleNat_pos h2k hx1)
  have hj10 : (cf.rs.sub (cf.twok.mul ivScaleNat v.x0)).mem ivScaleNat j10r :=
    ScaledInterval.mem_sub hrs (ScaledInterval.mem_mul ivScaleNat_pos h2k hx0)
  have hj11 : ((if printed then cf.rc.neg else cf.rc).sub
      (cf.twok.mul ivScaleNat v.x1)).mem ivScaleNat j11r := by
    cases printed
    · exact ScaledInterval.mem_sub hrc (ScaledInterval.mem_mul ivScaleNat_pos h2k hx1)
    · exact ScaledInterval.mem_sub (ScaledInterval.mem_neg hrc)
        (ScaledInterval.mem_mul ivScaleNat_pos h2k hx1)
  have hjac : Dynamics.jacobianMatrix (kamiyamaMobGenMap printed R θDeg E) x =
      !![j00r, j01r, E; j10r, j11r, 0; 1, 0, 0] := by
    cases printed <;>
      simp [kamiyamaMobGenMap, jacobianMatrix_kamiyamaMobiusMap,
        jacobianMatrix_kamiyamaMobiusMapPrinted, j00r, j01r, j10r, j11r, θ, neg_mul]
  rw [hjac]; dsimp [kamiyamaMobGenStepIv]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.1))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.1)
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.2.1)
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.2.2)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.2.2))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.2.2)
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.1)
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.2.1)
  · rw [kamiyamaMob_mul_row]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.2.2)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.2.2)
  · have hrow2 : (!![j00r, j01r, E; j10r, j11r, 0; 1, 0, 0] * M) 2 = M 0 :=
      funext fun j ↦ kamiyamaMob_mul_row j00r j01r E j10r j11r M 2 j
    rw [hrow2]; exact hm.1

/-- Iterated soundness of `kamiyamaMobGenIterIv`. -/
lemma kamiyamaMobGenIterIv_mem (printed : Bool) {cf : KamiyamaMobIvCoeffs}
    {R θDeg E : ℝ} (hcf : kamiyamaMobCoeffsMem cf R θDeg E) :
    ∀ (k : ℕ) {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ},
      v.mem x → m.mem M →
      (kamiyamaMobGenIterIv printed cf k (v, m)).1.mem
          ((kamiyamaMobGenMap printed R θDeg E)^[k] x) ∧
        (kamiyamaMobGenIterIv printed cf k (v, m)).2.mem
          (Dynamics.jacobianMatrix ((kamiyamaMobGenMap printed R θDeg E)^[k]) x * M)
  | 0, _, _, _, _, hx, hm => by
      rw [kamiyamaMobGenIterIv, Function.iterate_zero, jacobianMatrix_id, one_mul]
      exact ⟨hx, hm⟩
  | k + 1, v, m, x, M, hx, hm => by
      obtain ⟨ihv, ihm⟩ := kamiyamaMobGenIterIv_mem printed hcf k hx hm
      have hdiff : Differentiable ℝ (kamiyamaMobGenMap printed R θDeg E) := by
        cases printed
        · exact differentiable_kamiyamaMobiusMap R θDeg E
        · exact differentiable_kamiyamaMobiusMapPrinted R θDeg E
      rw [kamiyamaMobGenIterIv, Function.iterate_succ_apply',
        jacobianMatrix_iterate_succ hdiff, Matrix.mul_assoc]
      exact kamiyamaMobGenStepIv_mem printed hcf ihv ihm

end Papers.arxiv_2509_12943
