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
public import Papers.arxiv_2509_12943.KamiyamaCylinder.IntervalFunctions
public import Papers.arxiv_2509_12943.KamiyamaCylinder.Map

/-!
# Fast Interval Arithmetic Certifier Engine for the Cylindrical Kamiyama Map

Kernel-decidable (`decide`) `ScaledInterval`/`ScaledVec3`/`ScaledMat3` certifiers and soundness
theorems for periodic orbits, real multiplier isolation, complex saddle-focus classification,
5-point orbit eigenvector holonomy, and 10-point cylindrical doubling chains of
`kamiyamaCylinderMap` under standard Lean axioms, using `KamiyamaPreIv` memoization and
checkpointed iteration traces.

## Main declarations

* Carriers & steppers: `KamiyamaCylRat`, `KamiyamaPreIv`, `kamiyamaCheckPreIv`,
  `kamiyamaStepVecIv`, `kamiyamaStepIv`, `kamiyamaIterVecIv`, `kamiyamaIterIv`,
  `kamiyamaBlockEigVecIv`, `kamiyamaCylInterleavedOrd`, `KamiyamaCylRat.toMap`.
* Certifiers & soundness: `kamiyamaCheckKrawczyk` (`existsUnique_kamiyama_of_check`),
  `kamiyamaCheckNotPeriod` (`not_isFixedPt_kamiyama_of_check`, `minimalPeriod_kamiyama5_of_check`),
  `kamiyamaCheckCharpoly6` (`hasThreeRealMultipliers_kamiyama_of_check6`,
  `certify_kamiyama5_threeReal`), `kamiyamaCheckStepChain10` (`certify_kamiyama10_stepChain`),
  `kamiyamaCyl_is{PSSS,QUSS,PUSS,QUUS}_of_core`, `certify_kamiyama_focus_{attracting,saddle}`,
  `certify_kamiyama_cylindrical{Doubling,Eig}Chain10`, `certify_kamiyama_orbit_cylindricalChain5`.

## Source correspondence

* Specification file: `main.tex` (Sections 5.1 & 5.5).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_12943

open Dynamics Function Matrix Polynomial Set
open scoped InnerProductSpace

@[expose] public section

/-! ### Section 1: Computable structures, interval steppers, and certifier checks -/

/-- Rational parameter tuple `(R, θDeg, E, C, D)` for certified interval evaluation of
`kamiyamaCylinderMap`. -/
structure KamiyamaCylRat where
  /-- Numerator of `R`. -/ rNum : ℤ
  /-- Denominator of `R`. -/ rDen : ℕ
  /-- Numerator of `θDeg` (in degrees). -/ θNum : ℤ
  /-- Denominator of `θDeg`. -/ θDen : ℕ
  /-- Numerator of `E`. -/ eNum : ℤ
  /-- Denominator of `E`. -/ eDen : ℕ
  /-- Numerator of `C`. -/ cNum : ℤ
  /-- Denominator of `C`. -/ cDen : ℕ
  /-- Numerator of `D`. -/ dNum : ℤ
  /-- Denominator of `D`. -/ dDen : ℕ
  deriving DecidableEq, Repr

/-- Decidable validity check for `KamiyamaCylRat` (positive denominators and quarter-angle bound).
-/
def KamiyamaCylRat.valid (P : KamiyamaCylRat) : Bool :=
  decide (0 < P.rDen) && decide (0 < P.θDen) && decide (0 < P.eDen) &&
    decide (0 < P.cDen) && decide (0 < P.dDen) &&
    decide (10 * ivAbsMax (ivCosSinDegU P.θNum P.θDen) ≤ 4 * ivScale)

/-- Pre-evaluated parameter intervals `(R cos θ, R sin θ, R - 9/10, 2(R - 9/10), E, C, D)`. -/
structure KamiyamaPreIv where
  /-- `R * cos θ` interval. -/ rc : ScaledInterval
  /-- `R * sin θ` interval. -/ rs : ScaledInterval
  /-- `R - 9 / 10` interval. -/ a : ScaledInterval
  /-- `2 * (R - 9 / 10)` interval. -/ twoa : ScaledInterval
  /-- `E` interval. -/ e : ScaledInterval
  /-- `C` interval. -/ c : ScaledInterval
  /-- `D` interval. -/ d : ScaledInterval
  deriving DecidableEq, Repr

/-- Build `KamiyamaPreIv` from rational parameters `P`. -/
def KamiyamaCylRat.toPreIv (P : KamiyamaCylRat) : KamiyamaPreIv :=
  let rIv := ivOfRat P.rNum P.rDen; let cs := ivCosSinDegFast P.θNum P.θDen
  let aIv := rIv.sub (ivOfRat 9 10)
  { rc := rIv.mul ivScaleNat cs.1, rs := rIv.mul ivScaleNat cs.2, a := aIv,
    twoa := ivScaleInt 2 aIv, e := ivOfRat P.eNum P.eDen, c := ivOfRat P.cNum P.cDen,
    d := ivOfRat P.dNum P.dDen }

/-- Decidable check verifying `P.valid` and exact memoized `Q = P.toPreIv`. -/
def kamiyamaCheckPreIv (P : KamiyamaCylRat) (Q : KamiyamaPreIv) : Bool :=
  P.valid && decide (P.toPreIv = Q)

/-- One interval vector step of `kamiyamaCylinderMap`, paired with `kamiyamaTanhOk`. -/
def kamiyamaStepVecIv (Q : KamiyamaPreIv) (v : ScaledVec3) : ScaledVec3 × Bool :=
  let r2 := (v.x0.sq ivScaleNat).add (v.x1.sq ivScaleNat); let ar2 := Q.a.mul ivScaleNat r2
  let ok := kamiyamaTanhOk v.x2; let th := kcTanhFast v.x2
  let nx := (((Q.rc.mul ivScaleNat v.x0).sub (Q.rs.mul ivScaleNat v.x1)).sub ar2).add
    (Q.e.mul ivScaleNat v.x2)
  let ny := ((Q.rs.mul ivScaleNat v.x0).add (Q.rc.mul ivScaleNat v.x1)).sub ar2
  (⟨nx, ny, (Q.c.mul ivScaleNat th).add Q.d⟩, ok)

/-- One interval value-and-Jacobian step of `kamiyamaCylinderMap`. -/
def kamiyamaStepIv (Q : KamiyamaPreIv) (v : ScaledVec3) (m : ScaledMat3) :
    ScaledVec3 × ScaledMat3 × Bool :=
  let s := kamiyamaStepVecIv Q v; let th := kcTanhFast v.x2
  let twoAx := Q.twoa.mul ivScaleNat v.x0; let twoAy := Q.twoa.mul ivScaleNat v.x1
  let j00 := Q.rc.sub twoAx; let j01 := Q.rs.neg.sub twoAy
  let j10 := Q.rs.sub twoAx; let j11 := Q.rc.sub twoAy
  let j22 := Q.c.mul ivScaleNat ((ScaledInterval.ofInt ivScaleNat 1).sub (th.sq ivScaleNat))
  (s.1,
   ⟨⟨((j00.mul ivScaleNat m.r0.x0).add (j01.mul ivScaleNat m.r1.x0)).add
       (Q.e.mul ivScaleNat m.r2.x0),
     ((j00.mul ivScaleNat m.r0.x1).add (j01.mul ivScaleNat m.r1.x1)).add
       (Q.e.mul ivScaleNat m.r2.x1),
     ((j00.mul ivScaleNat m.r0.x2).add (j01.mul ivScaleNat m.r1.x2)).add
       (Q.e.mul ivScaleNat m.r2.x2)⟩,
    ⟨(j10.mul ivScaleNat m.r0.x0).add (j11.mul ivScaleNat m.r1.x0),
     (j10.mul ivScaleNat m.r0.x1).add (j11.mul ivScaleNat m.r1.x1),
     (j10.mul ivScaleNat m.r0.x2).add (j11.mul ivScaleNat m.r1.x2)⟩,
    ⟨j22.mul ivScaleNat m.r2.x0, j22.mul ivScaleNat m.r2.x1, j22.mul ivScaleNat m.r2.x2⟩⟩, s.2)

/-- `n`-step interval vector evaluation of `kamiyamaCylinderMap`. -/
def kamiyamaIterVecIv (Q : KamiyamaPreIv) : ℕ → ScaledVec3 → ScaledVec3 × Bool
  | 0, v => (v, true)
  | k + 1, v =>
      let r := kamiyamaIterVecIv Q k v; let s := kamiyamaStepVecIv Q r.1; (s.1, r.2 && s.2)

/-- `n`-step interval value-and-Jacobian evaluation of `kamiyamaCylinderMap`. -/
def kamiyamaIterIv (Q : KamiyamaPreIv) :
    ℕ → ScaledVec3 → ScaledMat3 → ScaledVec3 × ScaledMat3 × Bool
  | 0, v, m => (v, m, true)
  | k + 1, v, m =>
      let r := kamiyamaIterIv Q k v m; let s := kamiyamaStepIv Q r.1 r.2.1
      (s.1, s.2.1, r.2.2 && s.2.2)

/-- Decidable Krawczyk fixed-point check using pre-evaluated `Q : KamiyamaPreIv`. -/
def kamiyamaCheckKrawczyk (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (Bint : Fin 3 → Fin 3 → ℤ) (fx0 : ScaledVec3) (jbox : ScaledMat3) : Bool :=
  let r0 := kamiyamaIterVecIv Q p (ScaledVec3.ofScaled x0)
  let r1 := kamiyamaIterIv Q p (ScaledVec3.ball x0 delta) ScaledMat3.id
  let eps0 := krawczykEps0 Bint fx0 x0; let alpha := krawczykAlpha Bint jbox
  kamiyamaCheckPreIv P Q && decide (0 < delta) && r0.2 && decide (r0.1 = fx0) &&
    r1.2.2 && decide (r1.2.1 = jbox) && decide (ivMat3DetInt Bint ≠ 0) &&
    decide (eps0 * ivScale + alpha * delta < delta * ivScale)

/-- Decidable check excluding period-`k` fixed points on `closedBall x0 delta`. -/
def kamiyamaCheckNotPeriod (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (k : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) : Bool :=
  let (fk, okk) := kamiyamaIterVecIv Q k (ScaledVec3.ball x0 delta)
  kamiyamaCheckPreIv P Q && decide (0 ≤ delta) && okk &&
    decide (0 < (fk.sub (ScaledVec3.ball x0 delta)).absMinMax)

/-- Decidable 6-node charpoly sign-change check isolating three real multipliers. -/
def kamiyamaCheckCharpoly6 (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (jbox : ScaledMat3) (a1 b1 a2 b2 a3 b3 : ℤ) : Bool :=
  let r := kamiyamaIterIv Q p (ScaledVec3.ball x0 delta) ScaledMat3.id
  kamiyamaCheckPreIv P Q && decide (1 ≤ p) && decide (0 ≤ delta) && r.2.2 &&
    decide (r.2.1 = jbox) && decide (a1 < b1 ∧ b1 ≤ a2 ∧ a2 < b2 ∧ b2 ≤ a3 ∧ a3 < b3) &&
    decide ((jbox.charpolyAt (ivOfScaled a1)).hi < 0) &&
    decide (0 < (jbox.charpolyAt (ivOfScaled b1)).lo) &&
    decide (0 < (jbox.charpolyAt (ivOfScaled a2)).lo) &&
    decide ((jbox.charpolyAt (ivOfScaled b2)).hi < 0) &&
    decide ((jbox.charpolyAt (ivOfScaled a3)).hi < 0) &&
    decide (0 < (jbox.charpolyAt (ivOfScaled b3)).lo)

/-- Stepwise checkpoint check for 10-step point vector trace `pt : Fin 11 → ScaledVec3`. -/
def kamiyamaCheckVecChain10 (Q : KamiyamaPreIv) (x0 : Fin 3 → ℤ)
    (pt : Fin 11 → ScaledVec3) : Bool :=
  decide (pt 0 = ScaledVec3.ofScaled x0) &&
    finAllBool 10 fun k ↦
      let s := kamiyamaStepVecIv Q (pt k.castSucc); s.2 && decide (s.1 = pt k.succ)

/-- Stepwise checkpoint check for 10-step box+Jacobian trace. -/
def kamiyamaCheckBoxChain10 (Q : KamiyamaPreIv) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (st : Fin 11 → ScaledVec3 × ScaledMat3) : Bool :=
  decide (st 0 = (ScaledVec3.ball x0 delta, ScaledMat3.id)) &&
    finAllBool 10 fun k ↦
      let s := kamiyamaStepIv Q (st k.castSucc).1 (st k.castSucc).2
      s.2.2 && decide (s.1 = (st k.succ).1) && decide (s.2.1 = (st k.succ).2)

/-- Checkpointed period-`10` certifier (Krawczyk, non-period `1, 2, 5`, 6-node multipliers). -/
def kamiyamaCheckStepChain10 (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (Bint : Fin 3 → Fin 3 → ℤ) (pt : Fin 11 → ScaledVec3)
    (st : Fin 11 → ScaledVec3 × ScaledMat3) (a1 b1 a2 b2 a3 b3 : ℤ) : Bool :=
  let J := (st 10).2; let ball := ScaledVec3.ball x0 delta
  let eps0 := krawczykEps0 Bint (pt 10) x0; let alpha := krawczykAlpha Bint J
  kamiyamaCheckPreIv P Q && decide (0 < delta) &&
    kamiyamaCheckVecChain10 Q x0 pt && kamiyamaCheckBoxChain10 Q x0 delta st &&
    decide (ivMat3DetInt Bint ≠ 0) && decide (eps0 * ivScale + alpha * delta < delta * ivScale) &&
    decide (0 < ((st 1).1.sub ball).absMinMax) &&
    decide (0 < ((st 2).1.sub ball).absMinMax) &&
    decide (0 < ((st 5).1.sub ball).absMinMax) &&
    decide (a1 < b1 ∧ b1 ≤ a2 ∧ a2 < b2 ∧ b2 ≤ a3 ∧ a3 < b3) &&
    decide ((J.charpolyAt (ivOfScaled a1)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled b1)).lo) &&
    decide (0 < (J.charpolyAt (ivOfScaled a2)).lo) &&
    decide ((J.charpolyAt (ivOfScaled b2)).hi < 0) &&
    decide ((J.charpolyAt (ivOfScaled a3)).hi < 0) &&
    decide (0 < (J.charpolyAt (ivOfScaled b3)).lo)

/-- Decidable attracting complex-focus check for `(P.toMap)^[2 * m + 1]` at `D = 0, C ≤ 0`. -/
def kamiyamaCheckFocusAttracting (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (m : ℕ)
    (x0 : Fin 3 → ℤ) (delta : ℤ) (jbox : ScaledMat3) : Bool :=
  let r := kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta) ScaledMat3.id
  kamiyamaCheckPreIv P Q && decide (P.dNum = 0) && decide (P.cNum ≤ 0) && decide (0 ≤ delta) &&
    r.2.2 && decide (r.2.1 = jbox) && decide (jbox.blockDisc.hi < 0) &&
    decide (jbox.blockDet2.hi < ivScale) && decide (-ivScale < jbox.r2.x2.lo) &&
    decide (jbox.r2.x2.hi < ivScale)

/-- Decidable saddle-focus check for `(P.toMap)^[2 * m + 1]` at `D = 0, C ≤ 0`. -/
def kamiyamaCheckFocusSaddle (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (m : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (jbox : ScaledMat3) : Bool :=
  let r := kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta) ScaledMat3.id
  kamiyamaCheckPreIv P Q && decide (P.dNum = 0) && decide (P.cNum ≤ 0) && decide (0 ≤ delta) &&
    r.2.2 && decide (r.2.1 = jbox) && decide (jbox.blockDisc.hi < 0) &&
    decide (jbox.blockDet2.hi < ivScale) &&
    decide (jbox.r2.x2.hi < -ivScale ∨ ivScale < jbox.r2.x2.lo)

/-- Interval enclosure of `(kamiyamaBlockEigVec J lam, det2, divOk)` from `M` and `lamIv`. -/
def kamiyamaBlockEigVecIv (M : ScaledMat3) (lamIv : ScaledInterval) :
    ScaledVec3 × ScaledInterval × Bool :=
  let a00 := M.r0.x0.sub lamIv; let a01 := M.r0.x1
  let a10 := M.r1.x0; let a11 := M.r1.x1.sub lamIv
  let det2 := (a00.mul ivScaleNat a11).sub (a01.mul ivScaleNat a10)
  let num0 := (a11.mul ivScaleNat M.r0.x2).sub (a01.mul ivScaleNat M.r1.x2)
  let num1 := (a00.mul ivScaleNat M.r1.x2).sub (a10.mul ivScaleNat M.r0.x2)
  let w0 := (ivDiv num0 det2).neg
  let w1 := (ivDiv num1 det2).neg
  (⟨w0, w1, ⟨ivScale, ivScale⟩⟩, det2,
    (num0.div? ivScaleNat det2).isSome && (num1.div? ivScaleNat det2).isSome)

/-- Stepwise 5-orbit box check (`0..4`) avoiding deep recursion across chains. -/
def kamiyamaCheckOrbitBoxes5 (Q : KamiyamaPreIv) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (seq : Fin 5 → ScaledVec3) : Bool :=
  decide (seq 0 = ScaledVec3.ball x0 delta) &&
    finAllBool 4 fun k ↦
      let s := kamiyamaStepVecIv Q (seq ⟨k.1, by omega⟩)
      s.2 && decide (s.1 = seq ⟨k.1 + 1, by omega⟩)

/-- Standard interleaved ordering `P₀, Q₀, P₁, Q₁, ..., P₄, Q₄` on `Fin 10`. -/
def kamiyamaCylInterleavedOrd (k : Fin 10) : Bool × Fin 5 :=
  (decide (k.1 % 2 = 0), ⟨k.1 / 2, by omega⟩)

/-- Decidable certifier for an arbitrary ordered 10-point doubling chain specified by `ord`. -/
def kamiyamaCheckDoublingChain10 (P : KamiyamaCylRat) (Q : KamiyamaPreIv)
    (ord : Fin 10 → Bool × Fin 5) (xP0 xQ0 : Fin 3 → ℤ) (delta rLo rHi tLo tHi : ℤ)
    (pSeq qSeq : Fin 5 → ScaledVec3) (jac10 : Fin 10 → ScaledMat3) : Bool :=
  let lamIv := Q.c.pow ivScaleNat 5
  let ptBox (k : Fin 10) := let idx := ord k; if idx.1 then pSeq idx.2 else qSeq idx.2
  let vecAt := tab10 fun k ↦ kamiyamaBlockEigVecIv (jac10 k) lamIv
  kamiyamaCheckPreIv P Q && decide (P.dNum = 0) && decide (P.cNum < 0) && decide (0 ≤ delta) &&
    decide (lamIv.hi < rLo) && decide (rLo < rHi) && decide (rHi < 0) &&
    decide (-rLo ≤ tLo) && decide (tLo < tHi) &&
    kamiyamaCheckOrbitBoxes5 Q xP0 delta pSeq && kamiyamaCheckOrbitBoxes5 Q xQ0 delta qSeq &&
    finAllBool 10 (fun k ↦
      let (_, jb, okk) := kamiyamaIterIv Q 5 (ptBox k) ScaledMat3.id
      let J := jac10 k
      okk && decide (jb = jac10 k) && (get10 vecAt k).2.2 &&
        decide (0 < (get10 vecAt k).2.1.lo) &&
        decide (0 < (J.charpolyAt (ivOfScaled rLo)).lo) &&
        decide ((J.charpolyAt (ivOfScaled rHi)).hi < 0) &&
        decide ((J.charpolyAt (ivOfScaled tLo)).hi < 0) &&
        decide (0 < (J.charpolyAt (ivOfScaled tHi)).lo) &&
        finAllBool 10 (fun l ↦ decide (k = l) ||
          decide (0 < ((ptBox k).sub (ptBox l)).absMinMax))) &&
    decide (finProdInt 10 (fun k ↦ (get10 vecAt k).1.stepSign (get10 vecAt (k + 1)).1) = 1)

/-- Decidable certifier for an ordered 10-point doubling eigenvector chain specified by `ord`. -/
def kamiyamaCheckEigChain10 (P : KamiyamaCylRat) (Q : KamiyamaPreIv)
    (ord : Fin 10 → Bool × Fin 5) (xP0 xQ0 : Fin 3 → ℤ) (delta : ℤ)
    (pSeq qSeq : Fin 5 → ScaledVec3) (jac10 : Fin 10 → ScaledMat3) : Bool :=
  let lamIv := Q.c.pow ivScaleNat 5
  let ptBox (k : Fin 10) := let idx := ord k; if idx.1 then pSeq idx.2 else qSeq idx.2
  let vecAt := tab10 fun k ↦ kamiyamaBlockEigVecIv (jac10 k) lamIv
  kamiyamaCheckPreIv P Q && decide (P.dNum = 0) && decide (P.cNum < 0) && decide (0 ≤ delta) &&
    kamiyamaCheckOrbitBoxes5 Q xP0 delta pSeq && kamiyamaCheckOrbitBoxes5 Q xQ0 delta qSeq &&
    finAllBool 10 (fun k ↦
      let (_, jb, okk) := kamiyamaIterIv Q 5 (ptBox k) ScaledMat3.id
      okk && decide (jb = jac10 k) && (get10 vecAt k).2.2 &&
        decide (0 < (get10 vecAt k).2.1.lo) &&
        finAllBool 10 (fun l ↦ decide (k = l) ||
          decide (0 < ((ptBox k).sub (ptBox l)).absMinMax))) &&
    decide (finProdInt 10 (fun k ↦ (get10 vecAt k).1.stepSign (get10 vecAt (k + 1)).1) = 1)

/-- Decidable certifier for the 5-cycle doubling eigenvector holonomy along `(f^[k]) x0`. -/
def kamiyamaCheckOrbitChain5 (P : KamiyamaCylRat) (Q : KamiyamaPreIv) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (pSeq : Fin 5 → ScaledVec3) (jac5 : Fin 5 → ScaledMat3) : Bool :=
  let lamIv := Q.c.pow ivScaleNat 5
  let vecAt := tab5 fun k ↦ kamiyamaBlockEigVecIv (jac5 k) lamIv
  kamiyamaCheckPreIv P Q && decide (P.dNum = 0) && decide (P.cNum < 0) && decide (0 ≤ delta) &&
    kamiyamaCheckOrbitBoxes5 Q x0 delta pSeq &&
    finAllBool 5 (fun k ↦
      let (_, jb, okk) := kamiyamaIterIv Q 5 (pSeq k) ScaledMat3.id
      okk && decide (jb = jac5 k) && (get5 vecAt k).2.2 &&
        decide (0 < (get5 vecAt k).2.1.lo)) &&
    decide (finProdInt 5 (fun k ↦ (get5 vecAt k).1.stepSign (get5 vecAt (k + 1)).1) = 1)

/-! ### Section 2: Soundness of interval certifiers -/

/-- Real map `kamiyamaCylinderMap` evaluated at the rational parameters `P : KamiyamaCylRat`. -/
noncomputable def KamiyamaCylRat.toMap (P : KamiyamaCylRat) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  kamiyamaCylinderMap ((P.rNum : ℝ) / P.rDen) ((P.θNum : ℝ) / P.θDen)
    ((P.eNum : ℝ) / P.eDen) ((P.cNum : ℝ) / P.cDen) ((P.dNum : ℝ) / P.dDen)

/-- Definitional unfolding of `KamiyamaCylRat.toMap`. -/
lemma KamiyamaCylRat.toMap_def (P : KamiyamaCylRat) :
    P.toMap = kamiyamaCylinderMap ((P.rNum : ℝ) / P.rDen) ((P.θNum : ℝ) / P.θDen)
      ((P.eNum : ℝ) / P.eDen) ((P.cNum : ℝ) / P.cDen) ((P.dNum : ℝ) / P.dDen) := rfl

private lemma kamiyamaPreIv_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hchk : kamiyamaCheckPreIv P Q = true) :
    let R := (P.rNum : ℝ) / P.rDen; let θ := ((P.θNum : ℝ) / P.θDen) * Real.pi / 180
    P.valid = true ∧ Q.rc.mem ivScaleNat (R * Real.cos θ) ∧
      Q.rs.mem ivScaleNat (R * Real.sin θ) ∧ Q.a.mem ivScaleNat (R - 9 / 10) ∧
      Q.twoa.mem ivScaleNat (2 * (R - 9 / 10)) ∧
      Q.e.mem ivScaleNat ((P.eNum : ℝ) / P.eDen) ∧
      Q.c.mem ivScaleNat ((P.cNum : ℝ) / P.cDen) ∧
      Q.d.mem ivScaleNat ((P.dNum : ℝ) / P.dDen) := by
  simp only [kamiyamaCheckPreIv, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hval, rfl⟩; have hval' := hval
  simp only [KamiyamaCylRat.valid, Bool.and_eq_true, decide_eq_true_eq] at hval'
  rcases hval' with ⟨⟨⟨⟨⟨hr, hθ⟩, he⟩, hc⟩, hd⟩, hcs_bd⟩
  have hR := ivOfRat_mem P.rNum hr
  obtain ⟨hcos, hsin⟩ := ivCosSinDegFast_mem P.θNum hθ hcs_bd
  have h910 : (ivOfRat 9 10).mem ivScaleNat (9 / 10 : ℝ) := by
    rw [show (9 / 10 : ℝ) = ((9 : ℤ) : ℝ) / (10 : ℕ) by norm_num]
    exact ivOfRat_mem 9 (by decide : 0 < 10)
  have ha := ScaledInterval.mem_sub hR h910
  have h2a : (ivScaleInt 2 ((ivOfRat P.rNum P.rDen).sub (ivOfRat 9 10))).mem ivScaleNat
      (2 * ((P.rNum : ℝ) / P.rDen - 9 / 10)) := by
    simpa using ivScaleInt_mem 2 ha
  dsimp only [KamiyamaCylRat.toPreIv]
  exact ⟨hval, ScaledInterval.mem_mul ivScaleNat_pos hR hcos,
    ScaledInterval.mem_mul ivScaleNat_pos hR hsin, ha, h2a,
    ivOfRat_mem P.eNum he, ivOfRat_mem P.cNum hc, ivOfRat_mem P.dNum hd⟩

private lemma kamiyamaStepVecIv_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {v : ScaledVec3} {x : Fin 3 → ℝ}
    (hx : v.mem x) (hok : (kamiyamaStepVecIv Q v).2 = true) :
    (kamiyamaStepVecIv Q v).1.mem (P.toMap x) := by
  obtain ⟨_, hrc, hrs, ha, _, he, hc, hd⟩ := kamiyamaPreIv_mem hQ
  have hth := kamiyamaTanh_mem_of_ok hx.2.2 hok
  have har2 := ScaledInterval.mem_mul ivScaleNat_pos ha
    (ScaledInterval.mem_add (ScaledInterval.mem_sq ivScaleNat_pos hx.1)
      (ScaledInterval.mem_sq ivScaleNat_pos hx.2.1))
  rw [P.toMap_def, kamiyamaCylinderMap_def]; dsimp only [kamiyamaStepVecIv]
  refine ⟨?_, ?_, ?_⟩
  · simpa using ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.2.1)) har2)
      (ScaledInterval.mem_mul ivScaleNat_pos he hx.2.2)
  · simpa using ScaledInterval.mem_sub (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hrs hx.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hrc hx.2.1)) har2
  · simpa using ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hc hth) hd

private lemma kamiyamaIterVecIv_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) :
    ∀ (k : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}, v.mem x →
      (kamiyamaIterVecIv Q k v).2 = true →
      (kamiyamaIterVecIv Q k v).1.mem ((P.toMap^[k]) x)
  | 0, _, _, hx, _ => hx
  | k + 1, v, x, hx, hok => by
      simp only [kamiyamaIterVecIv, Bool.and_eq_true] at hok
      rw [kamiyamaIterVecIv, Function.iterate_succ_apply']
      exact kamiyamaStepVecIv_mem hQ (kamiyamaIterVecIv_mem hQ k hx hok.1) hok.2

private lemma kamiyamaStepIv_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {v : ScaledVec3} {m : ScaledMat3}
    {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ} (hx : v.mem x)
    (hm : m.mem M) (hok : (kamiyamaStepIv Q v m).2.2 = true) :
    (kamiyamaStepIv Q v m).1.mem (P.toMap x) ∧
      (kamiyamaStepIv Q v m).2.1.mem (Dynamics.jacobianMatrix P.toMap x * M) := by
  have hvec := kamiyamaStepVecIv_mem hQ hx hok
  obtain ⟨_, hrc, hrs, _, h2a, he, hc, _⟩ := kamiyamaPreIv_mem hQ
  have hth := kamiyamaTanh_mem_of_ok hx.2.2 hok
  let θ := ((P.θNum : ℝ) / P.θDen) * Real.pi / 180; let R := (P.rNum : ℝ) / P.rDen
  have hj00 : (Q.rc.sub (Q.twoa.mul ivScaleNat v.x0)).mem ivScaleNat
      (R * Real.cos θ - 2 * (R - 9 / 10) * x 0) :=
    ScaledInterval.mem_sub hrc (ScaledInterval.mem_mul ivScaleNat_pos h2a hx.1)
  have hj01 : (Q.rs.neg.sub (Q.twoa.mul ivScaleNat v.x1)).mem ivScaleNat
      (-(R * Real.sin θ) - 2 * (R - 9 / 10) * x 1) :=
    ScaledInterval.mem_sub (ScaledInterval.mem_neg hrs)
      (ScaledInterval.mem_mul ivScaleNat_pos h2a hx.2.1)
  have hj10 : (Q.rs.sub (Q.twoa.mul ivScaleNat v.x0)).mem ivScaleNat
      (R * Real.sin θ - 2 * (R - 9 / 10) * x 0) :=
    ScaledInterval.mem_sub hrs (ScaledInterval.mem_mul ivScaleNat_pos h2a hx.1)
  have hj11 : (Q.rc.sub (Q.twoa.mul ivScaleNat v.x1)).mem ivScaleNat
      (R * Real.cos θ - 2 * (R - 9 / 10) * x 1) :=
    ScaledInterval.mem_sub hrc (ScaledInterval.mem_mul ivScaleNat_pos h2a hx.2.1)
  have h1 : (ScaledInterval.ofInt ivScaleNat 1).mem ivScaleNat (1 : ℝ) := by
    simpa using ScaledInterval.mem_ofInt ivScaleNat_pos 1
  have hj22 : (Q.c.mul ivScaleNat
      ((ScaledInterval.ofInt ivScaleNat 1).sub ((kcTanhFast v.x2).sq ivScaleNat))).mem ivScaleNat
      (((P.cNum : ℝ) / P.cDen) * (1 - Real.tanh (x 2) ^ 2)) :=
    ScaledInterval.mem_mul ivScaleNat_pos hc
      (ScaledInterval.mem_sub h1 (ScaledInterval.mem_sq ivScaleNat_pos hth))
  dsimp only [θ, R] at hj00 hj01 hj10 hj11
  have hmul (i j : Fin 3) : (Dynamics.jacobianMatrix P.toMap x * M) i j =
      Dynamics.jacobianMatrix P.toMap x i 0 * M 0 j +
        Dynamics.jacobianMatrix P.toMap x i 1 * M 1 j +
        Dynamics.jacobianMatrix P.toMap x i 2 * M 2 j := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp only [kamiyamaStepIv]
  refine ⟨hvec, ?_⟩
  rw [P.toMap_def, jacobianMatrix_kamiyamaCylinderMap] at hmul ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hij := hmul 0 0; simp only [Matrix.of_apply, Matrix.cons_val_zero] at hij; rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.1))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.1)
  · have hij := hmul 0 1; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at hij; rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.2.1)
  · have hij := hmul 0 2; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val] at hij
    rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScaleNat_pos hj00 hm.1.2.2)
      (ScaledInterval.mem_mul ivScaleNat_pos hj01 hm.2.1.2.2))
      (ScaledInterval.mem_mul ivScaleNat_pos he hm.2.2.2.2)
  · have hij := hmul 1 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] at hij; rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.1)
  · have hij := hmul 1 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] at hij; rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.2.1)
  · have hij := hmul 1 2
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero] at hij; rw [hij]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hj10 hm.1.2.2)
      (ScaledInterval.mem_mul ivScaleNat_pos hj11 hm.2.1.2.2)
  · have hij := hmul 2 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val, zero_mul, zero_add] at hij
    rw [hij]; exact ScaledInterval.mem_mul ivScaleNat_pos hj22 hm.2.2.1
  · have hij := hmul 2 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, zero_add] at hij
    rw [hij]; exact ScaledInterval.mem_mul ivScaleNat_pos hj22 hm.2.2.2.1
  · have hij := hmul 2 2
    simp only [Matrix.of_apply, Matrix.cons_val, zero_mul, zero_add] at hij
    rw [hij]; exact ScaledInterval.mem_mul ivScaleNat_pos hj22 hm.2.2.2.2

private lemma kamiyamaIterIv_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) :
    ∀ (k : ℕ) {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ}
      {M : Matrix (Fin 3) (Fin 3) ℝ},
      v.mem x → m.mem M → (kamiyamaIterIv Q k v m).2.2 = true →
      (kamiyamaIterIv Q k v m).1.mem ((P.toMap^[k]) x) ∧
        (kamiyamaIterIv Q k v m).2.1.mem (Dynamics.jacobianMatrix (P.toMap^[k]) x * M)
  | 0, _, _, _, _, hx, hm, _ => by
      simp only [kamiyamaIterIv, Function.iterate_zero, jacobianMatrix_id, one_mul]
      exact ⟨hx, hm⟩
  | k + 1, v, m, x, M, hx, hm, hok => by
      simp only [kamiyamaIterIv, Bool.and_eq_true] at hok
      obtain ⟨ihv, ihm⟩ := kamiyamaIterIv_mem hQ k hx hm hok.1
      have hdiff : Differentiable ℝ P.toMap :=
        P.toMap_def ▸ differentiable_kamiyamaCylinderMap _ _ _ _ _
      rw [kamiyamaIterIv, Function.iterate_succ_apply',
        jacobianMatrix_iterate_succ hdiff k x, Matrix.mul_assoc]
      exact kamiyamaStepIv_mem hQ ihv ihm hok.2

/-- Krawczyk fixed-point soundness for `kamiyamaCheckKrawczyk`. -/
theorem existsUnique_kamiyama_of_check {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {p : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {fx0 : ScaledVec3}
    {jbox : ScaledMat3}
    (hchk : kamiyamaCheckKrawczyk P Q p x0 delta Bint fx0 jbox = true) :
    ∃! x : Fin 3 → ℝ,
      x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale) ∧
        Function.IsFixedPt (P.toMap^[p]) x := by
  simp only [kamiyamaCheckKrawczyk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hQ, hdel⟩, hok0⟩, heq0⟩, hokb⟩, heqb⟩, hdet⟩, hctr⟩
  exact existsUnique_fixedPt_of_ivKrawczyk
    (P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ p) x0 delta hdel Bint _ _
    (heq0 ▸ kamiyamaIterVecIv_mem hQ p (ScaledVec3.ofScaled_mem x0) hok0)
    (fun y hy ↦ by
      have hm := (kamiyamaIterIv_mem hQ p
        ((mem_closedBall_scaledVec3_iff_ball hdel.le).mp hy) ScaledMat3.id_mem hokb).2
      rwa [mul_one, heqb] at hm) hdet hctr

/-- Period-`k` fixed-point exclusion soundness for `kamiyamaCheckNotPeriod`. -/
theorem not_isFixedPt_kamiyama_of_check {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {k : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hchk : kamiyamaCheckNotPeriod P Q k x0 delta = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    (P.toMap^[k]) x ≠ x := by
  simp only [kamiyamaCheckNotPeriod, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hQ, hdel⟩, hokk⟩, hsep⟩
  have hxb := (mem_closedBall_scaledVec3_iff_ball hdel).mp hx
  exact not_isFixedPt_of_scaledVec3 (kamiyamaIterVecIv_mem hQ k hxb hokk) hxb hsep

/-- Minimal period `5` from `IsFixedPt (P.toMap^[5]) x` and `kamiyamaCheckNotPeriod P Q 1`. -/
theorem minimalPeriod_kamiyama5_of_check {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hnp1 : kamiyamaCheckNotPeriod P Q 1 x0 delta = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[5]) x) : Function.minimalPeriod P.toMap x = 5 :=
  minimalPeriod_eq_five hfp
    (by simpa [Function.iterate_one] using not_isFixedPt_kamiyama_of_check hnp1 hx)

/-- Soundness of the 6-node real multiplier isolator `kamiyamaCheckCharpoly6`. -/
theorem hasThreeRealMultipliers_kamiyama_of_check6 {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {p : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} {jbox : ScaledMat3} {a1 b1 a2 b2 a3 b3 : ℤ}
    (hchk : kamiyamaCheckCharpoly6 P Q p x0 delta jbox a1 b1 a2 b2 a3 b3 = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[p]) x) :
    ∃ r₁ ∈ Set.Ioo ((a1 : ℝ) / ivScale) ((b1 : ℝ) / ivScale),
      ∃ r₂ ∈ Set.Ioo ((a2 : ℝ) / ivScale) ((b2 : ℝ) / ivScale),
        ∃ r₃ ∈ Set.Ioo ((a3 : ℝ) / ivScale) ((b3 : ℝ) / ivScale),
          HasThreeRealMultipliers P.toMap p x r₁ r₂ r₃ := by
  simp only [kamiyamaCheckCharpoly6, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hp⟩, hdel⟩, hokb⟩, heqb⟩, ⟨hab1, hba12, hab2, hba23, hab3⟩⟩, hs1a⟩,
      hs1b⟩, hs2a⟩, hs2b⟩, hs3a⟩, hs3b⟩
  have hm := (kamiyamaIterIv_mem hQ p ((mem_closedBall_scaledVec3_iff_ball hdel).mp hx)
    ScaledMat3.id_mem hokb).2
  rw [mul_one, heqb] at hm
  exact hasThreeRealMultipliers_of_ivCharpoly6 hp hfp.eq
    ((P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ p) x)
    hm hab1 hba12 hab2 hba23 hab3 hs1a hs1b hs2a hs2b hs3a hs3b

/-- Six-node certified periodic-orbit specification isolating all three real multipliers. -/
abbrev KamiyamaCylCoreRes (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (B : Set (Fin 3 → ℝ)) (p : ℕ)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℤ) : Prop :=
  (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
    ∀ x ∈ B, Function.IsFixedPt (f^[p]) x → Function.minimalPeriod f x = p ∧
      ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
        ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
          ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
            HasThreeRealMultipliers f p x r₁ r₂ r₃

/-- Combined Krawczyk, minimal-period-5, and 6-node real multiplier certifier. -/
theorem certify_kamiyama5_threeReal {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {x0 : Fin 3 → ℤ}
    {delta : ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {fx0 : ScaledVec3} {jbox : ScaledMat3}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (hkraw : kamiyamaCheckKrawczyk P Q 5 x0 delta Bint fx0 jbox = true)
    (hnp1 : kamiyamaCheckNotPeriod P Q 1 x0 delta = true)
    (hcp6 : kamiyamaCheckCharpoly6 P Q 5 x0 delta jbox a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaCylCoreRes P.toMap (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
      5 a₁ b₁ a₂ b₂ a₃ b₃ :=
  ⟨existsUnique_kamiyama_of_check hkraw, fun _ hx hfp ↦
    ⟨minimalPeriod_kamiyama5_of_check hnp1 hx hfp,
      hasThreeRealMultipliers_kamiyama_of_check6 hcp6 hx hfp⟩⟩

private lemma vecChain10_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {x0 : Fin 3 → ℤ} {pt : Fin 11 → ScaledVec3}
    (hpt : kamiyamaCheckVecChain10 Q x0 pt = true) : ∀ (k : ℕ) (hk : k ≤ 10),
      (pt ⟨k, by omega⟩).mem ((P.toMap^[k]) (scaledVec3 x0)) := by
  simp only [kamiyamaCheckVecChain10, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hpt
  intro k; induction k with
  | zero =>
    intro _; rw [show (⟨0, by omega⟩ : Fin 11) = 0 from rfl, hpt.1, Function.iterate_zero]
    exact ScaledVec3.ofScaled_mem x0
  | succ j ih =>
    intro hk; have hj := hpt.2 ⟨j, by omega⟩; rw [Function.iterate_succ_apply',
      show (⟨j + 1, by omega⟩ : Fin 11) = (⟨j, by omega⟩ : Fin 10).succ from rfl, ← hj.2]
    exact kamiyamaStepVecIv_mem hQ (ih (by omega)) hj.1

private lemma boxChain10_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {x0 : Fin 3 → ℤ} {delta : ℤ} (hdel : 0 ≤ delta)
    {st : Fin 11 → ScaledVec3 × ScaledMat3}
    (hst : kamiyamaCheckBoxChain10 Q x0 delta st = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ∀ (k : ℕ) (hk : k ≤ 10), (st ⟨k, by omega⟩).1.mem ((P.toMap^[k]) x) ∧
      (st ⟨k, by omega⟩).2.mem (Dynamics.jacobianMatrix (P.toMap^[k]) x) := by
  simp only [kamiyamaCheckBoxChain10, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hst
  have hdiff : Differentiable ℝ P.toMap :=
    P.toMap_def ▸ differentiable_kamiyamaCylinderMap _ _ _ _ _
  intro k; induction k with
  | zero =>
    intro _; rw [show (⟨0, by omega⟩ : Fin 11) = 0 from rfl, hst.1, Function.iterate_zero,
      jacobianMatrix_id]
    exact ⟨(mem_closedBall_scaledVec3_iff_ball hdel).mp hx, ScaledMat3.id_mem⟩
  | succ j ih =>
    intro hk; obtain ⟨ihv, ihm⟩ := ih (by omega); have hj := hst.2 ⟨j, by omega⟩
    rw [Function.iterate_succ_apply', jacobianMatrix_iterate_succ hdiff j x,
      show (⟨j + 1, by omega⟩ : Fin 11) = (⟨j, by omega⟩ : Fin 10).succ from rfl, ← hj.1.2, ← hj.2]
    exact kamiyamaStepIv_mem hQ ihv ihm hj.1.1

/-- Soundness of `kamiyamaCheckStepChain10`. -/
theorem certify_kamiyama10_stepChain {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {x0 : Fin 3 → ℤ}
    {delta : ℤ} {Bint : Fin 3 → Fin 3 → ℤ} {pt : Fin 11 → ScaledVec3}
    {st : Fin 11 → ScaledVec3 × ScaledMat3} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (hchk : kamiyamaCheckStepChain10 P Q x0 delta Bint pt st a₁ b₁ a₂ b₂ a₃ b₃ = true) :
    KamiyamaCylCoreRes P.toMap (Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
      10 a₁ b₁ a₂ b₂ a₃ b₃ := by
  simp only [kamiyamaCheckStepChain10, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hdel⟩, hpt⟩, hst⟩, hdet⟩, hctr⟩, hnp1⟩, hnp2⟩, hnp5⟩,
      ⟨hab1, hba12, hab2, hba23, hab3⟩⟩, hs1a⟩, hs1b⟩, hs2a⟩, hs2b⟩, hs3a⟩, hs3b⟩
  have hbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      (st 10).2.mem (Dynamics.jacobianMatrix (P.toMap^[10]) y) :=
    fun y hy ↦ (boxChain10_mem hQ hdel.le hst hy 10 le_rfl).2
  refine ⟨existsUnique_fixedPt_of_ivKrawczyk
      (P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ 10) x0 delta hdel Bint
      _ _ (vecChain10_mem hQ hpt 10 le_rfl) hbox hdet hctr, fun x hx hfp ↦ ⟨?_, ?_⟩⟩
  · have hb := (mem_closedBall_scaledVec3_iff_ball hdel.le).mp hx
    have hbx := boxChain10_mem hQ hdel.le hst hx
    exact minimalPeriod_eq_ten hfp (fun h ↦ not_isFixedPt_of_scaledVec3 (hbx 1 (by decide)).1
        hb hnp1 (Function.iterate_one P.toMap ▸ h))
      (not_isFixedPt_of_scaledVec3 (hbx 2 (by decide)).1 hb hnp2)
      (not_isFixedPt_of_scaledVec3 (hbx 5 (by decide)).1 hb hnp5)
  · exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) hfp.eq
      ((P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ 10) x)
      (hbox x hx) hab1 hba12 hab2 hba23 hab3 hs1a hs1b hs2a hs2b hs3a hs3b

/-- Upgrades `KamiyamaCylCoreRes` to `IsPSSSPt` and `IsDiscreteAttractingPt`. -/
theorem kamiyamaCyl_isPSSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1l : -ivScale ≤ a₁) (h1u : b₁ ≤ ivScale)
    (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale) (h3l : -ivScale ≤ a₃) (h3u : b₃ ≤ ivScale)
    (hcore : KamiyamaCylCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsPSSSPt f p x ∧
          Dynamics.IsDiscreteAttractingPt (f^[p]) x ∧
          ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
            ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
              ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
                HasThreeRealMultipliers f p x r₁ r₂ r₃ :=
  ⟨hcore.1, fun x hx hfp ↦
    let ⟨hmp, r₁, hr1, r₂, hr2, r₃, hr3, hm⟩ := hcore.2 x hx hfp
    have hp : IsPSSSPt f p x := ⟨r₁, r₂, r₃, hm, abs_lt_one_of_Ioo_scaled h1l h1u hr1,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, abs_lt_one_of_Ioo_scaled h3l h3u hr3⟩
    ⟨hmp, hp, hp.isDiscreteAttractingPt, r₁, hr1, r₂, hr2, r₃, hr3, hm⟩⟩

/-- Upgrades `KamiyamaCylCoreRes` to `IsQUSSPt` and `IsDiscreteSaddlePt`. -/
theorem kamiyamaCyl_isQUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1l : -ivScale ≤ a₁) (h1u : b₁ ≤ ivScale)
    (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale) (h3l : ivScale ≤ a₃)
    (hcore : KamiyamaCylCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsQUSSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦
    let ⟨hmp, _, hr1, _, hr2, _, hr3, hm⟩ := hcore.2 x hx hfp
    have hq : IsQUSSPt f p x := ⟨_, _, _, hasThreeRealMultipliers_perm231 hm,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, one_lt_abs_of_Ioo_scaled (Or.inr h3l) hr3,
      abs_lt_one_of_Ioo_scaled h1l h1u hr1⟩
    ⟨hmp, hq, hq.isDiscreteSaddlePt⟩⟩

/-- Upgrades `KamiyamaCylCoreRes` to `IsPUSSPt` and `IsDiscreteSaddlePt`. -/
theorem kamiyamaCyl_isPUSS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1u : b₁ ≤ -ivScale) (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale)
    (h3l : -ivScale ≤ a₃) (h3u : b₃ ≤ ivScale)
    (hcore : KamiyamaCylCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsPUSSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦
    let ⟨hmp, _, hr1, _, hr2, _, hr3, hm⟩ := hcore.2 x hx hfp
    have hp : IsPUSSPt f p x := ⟨_, _, _, hasThreeRealMultipliers_perm231 hm,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, abs_lt_one_of_Ioo_scaled h3l h3u hr3,
      one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
    ⟨hmp, hp, hp.isDiscreteSaddlePt⟩⟩

/-- Upgrades `KamiyamaCylCoreRes` to `IsQUUSPt` and `IsDiscreteSaddlePt`. -/
theorem kamiyamaCyl_isQUUS_of_core {p : ℕ} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {B : Set (Fin 3 → ℝ)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} (h1u : b₁ ≤ -ivScale) (h2l : -ivScale ≤ a₂) (h2u : b₂ ≤ ivScale)
    (h3l : ivScale ≤ a₃) (hcore : KamiyamaCylCoreRes f B p a₁ b₁ a₂ b₂ a₃ b₃) :
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[p]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[p]) x →
        Function.minimalPeriod f x = p ∧ IsQUUSPt f p x ∧
          Dynamics.IsDiscreteSaddlePt (f^[p]) x :=
  ⟨hcore.1, fun x hx hfp ↦
    let ⟨hmp, _, hr1, _, hr2, _, hr3, hm⟩ := hcore.2 x hx hfp
    have hq : IsQUUSPt f p x := ⟨_, _, _, hasThreeRealMultipliers_perm231 hm,
      abs_lt_one_of_Ioo_scaled h2l h2u hr2, one_lt_abs_of_Ioo_scaled (Or.inr h3l) hr3,
      one_lt_abs_of_Ioo_scaled (Or.inl h1u) hr1⟩
    ⟨hmp, hq, hq.isDiscreteSaddlePt⟩⟩

private lemma exists_isSaddleFocusJacobian_of_row2_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0)
    (hdisc : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0) :
    ∃ α β : ℝ, IsSaddleFocusJacobian A (A 2 2) α β := by
  let tr2 := A 0 0 + A 1 1; let det2 := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hpos : 0 < 4 * det2 - tr2 ^ 2 := by dsimp [tr2, det2]; linarith
  refine ⟨tr2 / 2, Real.sqrt (4 * det2 - tr2 ^ 2) / 2,
    div_ne_zero (Real.sqrt_pos.mpr hpos).ne' two_ne_zero, ?_⟩
  rw [charpoly_of_row2_zero h20 h21]
  refine congrArg ((Polynomial.X - Polynomial.C (A 2 2)) * ·) (Polynomial.funext fun t ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [div_pow, Real.sq_sqrt hpos.le]; dsimp [tr2, det2]; ring

private lemma kamiyama_focus_common {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {m : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} (hQ : kamiyamaCheckPreIv P Q = true) (hd0 : P.dNum = 0)
    (hc_le : P.cNum ≤ 0) (hdel : 0 ≤ delta)
    (hokb : (kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta) ScaledMat3.id).2.2 = true)
    (hdisc : (kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta)
      ScaledMat3.id).2.1.blockDisc.hi < 0)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[2 * m + 1]) x) :
    let C := (P.cNum : ℝ) / P.cDen; let A := Dynamics.jacobianMatrix (P.toMap^[2 * m + 1]) x
    x 2 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 2 2 = C ^ (2 * m + 1) ∧
      (kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta) ScaledMat3.id).2.1.mem A ∧
      (∃ α β : ℝ, IsSaddleFocusJacobian A (C ^ (2 * m + 1)) α β) := by
  have hval := (kamiyamaPreIv_mem hQ).1
  simp only [KamiyamaCylRat.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
  have hC_le : ((P.cNum : ℝ) / P.cDen) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast hc_le) (by exact_mod_cast hval.1.1.2 : (0 : ℝ) < P.cDen).le
  have hmap0 : P.toMap = kamiyamaCylinderMap ((P.rNum : ℝ) / P.rDen) ((P.θNum : ℝ) / P.θDen)
      ((P.eNum : ℝ) / P.eDen) ((P.cNum : ℝ) / P.cDen) 0 := by rw [P.toMap_def, hd0]; simp
  have hx2 : x 2 = 0 := third_coord_eq_zero_of_isFixedPt_odd_iterate hC_le
    (by change ((kamiyamaCylinderMap _ _ _ _ _)^[2 * m + 1]) x = x; rw [← hmap0]; exact hfp)
  obtain ⟨h20, h21, h22⟩ := jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero
    (R := (P.rNum : ℝ) / P.rDen) (θDeg := (P.θNum : ℝ) / P.θDen)
    (E := (P.eNum : ℝ) / P.eDen) (C := (P.cNum : ℝ) / P.cDen) hx2 (2 * m + 1)
  rw [← hmap0] at h20 h21 h22
  have hM : (kamiyamaIterIv Q (2 * m + 1) (ScaledVec3.ball x0 delta) ScaledMat3.id).2.1.mem
      (Dynamics.jacobianMatrix (P.toMap^[2 * m + 1]) x) := by
    have hm := (kamiyamaIterIv_mem hQ (2 * m + 1)
      ((mem_closedBall_scaledVec3_iff_ball hdel).mp hx) ScaledMat3.id_mem hokb).2
    rwa [mul_one] at hm
  have h1 := neg_of_iv_hi_neg (ScaledMat3.blockDisc_mem hM) hdisc
  obtain ⟨α, β, hsf⟩ := exists_isSaddleFocusJacobian_of_row2_zero h20 h21 h1
  exact ⟨hx2, h20, h21, h22, hM, α, β, h22 ▸ hsf⟩

/-- Soundness of `kamiyamaCheckFocusAttracting`. -/
theorem certify_kamiyama_focus_attracting {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {m : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} {jbox : ScaledMat3}
    (hchk : kamiyamaCheckFocusAttracting P Q m x0 delta jbox = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[2 * m + 1]) x) :
    let C := (P.cNum : ℝ) / P.cDen
    x 2 = 0 ∧ Dynamics.IsDiscreteAttractingPt (P.toMap^[2 * m + 1]) x ∧
      (∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ (P.toMap^[2 * m + 1]) x).toLinearMap =
          {μ, star μ, ((C ^ (2 * m + 1) : ℝ) : ℂ)}) ∧
      ∃ α β : ℝ, IsSaddleFocusJacobian (Dynamics.jacobianMatrix (P.toMap^[2 * m + 1]) x)
        (C ^ (2 * m + 1)) α β := by
  simp only [kamiyamaCheckFocusAttracting, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hd0⟩, hc_le⟩, hdel⟩, hokb⟩, heqb⟩, hdisc⟩, hdet⟩, hd3_lo⟩, hd3_hi⟩
  obtain ⟨hx2, h20, h21, h22, hM, α, β, hsf⟩ :=
    kamiyama_focus_common hQ hd0 hc_le hdel hokb (heqb ▸ hdisc) hx hfp; rw [heqb] at hM
  obtain ⟨hatt, μ, hμ_im, hμ_norm, hspec⟩ := isDiscreteAttractingPt_and_focus_of_ivBlockZero12
    hfp ((P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ (2 * m + 1)) x)
    h20 h21 hM hdisc hdet hd3_lo hd3_hi
  exact ⟨hx2, hatt, ⟨μ, hμ_im, hμ_norm, h22 ▸ hspec⟩, α, β, hsf⟩

/-- Soundness of `kamiyamaCheckFocusSaddle`. -/
theorem certify_kamiyama_focus_saddle {P : KamiyamaCylRat} {Q : KamiyamaPreIv} {m : ℕ}
    {x0 : Fin 3 → ℤ} {delta : ℤ} {jbox : ScaledMat3}
    (hchk : kamiyamaCheckFocusSaddle P Q m x0 delta jbox = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[2 * m + 1]) x) :
    let C := (P.cNum : ℝ) / P.cDen
    x 2 = 0 ∧ Dynamics.IsDiscreteSaddlePt (P.toMap^[2 * m + 1]) x ∧
      (∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ (P.toMap^[2 * m + 1]) x).toLinearMap =
          {μ, star μ, ((C ^ (2 * m + 1) : ℝ) : ℂ)}) ∧
      ∃ α β : ℝ, IsSaddleFocusJacobian (Dynamics.jacobianMatrix (P.toMap^[2 * m + 1]) x)
        (C ^ (2 * m + 1)) α β := by
  simp only [kamiyamaCheckFocusSaddle, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hQ, hd0⟩, hc_le⟩, hdel⟩, hokb⟩, heqb⟩, hdisc⟩, hdet⟩, hd3⟩
  obtain ⟨hx2, h20, h21, h22, hM, α, β, hsf⟩ :=
    kamiyama_focus_common hQ hd0 hc_le hdel hokb (heqb ▸ hdisc) hx hfp; rw [heqb] at hM
  obtain ⟨hsad, μ, hμ_im, hμ_norm, hspec⟩ := isDiscreteSaddlePt_and_focus_of_ivBlockZero12
    hfp ((P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ (2 * m + 1)) x)
    h20 h21 hM hdisc hdet hd3
  exact ⟨hx2, hsad, ⟨μ, hμ_im, hμ_norm, h22 ▸ hspec⟩, α, β, hsf⟩

private lemma kamiyamaBlockEigVecIv_mem {M : ScaledMat3} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.mem J) {lamIv : ScaledInterval} {lam : ℝ} (hlam : lamIv.mem ivScaleNat lam)
    (hok : (kamiyamaBlockEigVecIv M lamIv).2.2 = true)
    (hdet : 0 < (kamiyamaBlockEigVecIv M lamIv).2.1.lo) :
    (kamiyamaBlockEigVecIv M lamIv).1.mem (kamiyamaBlockEigVec J lam).ofLp ∧
      (J 0 0 - lam) * (J 1 1 - lam) - J 0 1 * J 1 0 ≠ 0 := by
  have ha00 := ScaledInterval.mem_sub hM.1.1 hlam
  have ha11 := ScaledInterval.mem_sub hM.2.1.2.1 hlam
  have hdet_mem : (kamiyamaBlockEigVecIv M lamIv).2.1.mem ivScaleNat
      ((J 0 0 - lam) * (J 1 1 - lam) - J 0 1 * J 1 0) :=
    ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos ha00 ha11)
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.1)
  have hnum0 := ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos ha11 hM.1.2.2)
    (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.2.2)
  have hnum1 := ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos ha00 hM.2.1.2.2)
    (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.1 hM.1.2.2)
  dsimp only [kamiyamaBlockEigVecIv] at hok
  rw [Bool.and_eq_true] at hok
  refine ⟨⟨?_, ?_, ?_⟩, (pos_of_iv_lo_pos hdet_mem hdet).ne'⟩
  · rw [kamiyamaBlockEigVec_def]; dsimp only [kamiyamaBlockEigVecIv, Matrix.cons_val_zero]
    exact ScaledInterval.mem_neg (ivDiv_mem_of_isSome hnum0 hdet_mem hok.1)
  · rw [kamiyamaBlockEigVec_def]
    dsimp only [kamiyamaBlockEigVecIv, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ScaledInterval.mem_neg (ivDiv_mem_of_isSome hnum1 hdet_mem hok.2)
  · rw [kamiyamaBlockEigVec_def]; dsimp only [kamiyamaBlockEigVecIv, Matrix.cons_val]
    rw [ScaledInterval.mem_def, show ((ivScaleNat : ℕ) : ℝ) = (ivScale : ℝ) from rfl,
      div_self ivScale_real_ne_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem chainHolonomySign_eq_one_of_scaledVec3 {N : ℕ} [NeZero N]
    {W : Fin N → ScaledVec3} {v : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hW : ∀ k, (W k).mem (v k).ofLp)
    (hprod : finProdInt N (fun k ↦ (W k).stepSign (W (k + 1))) = 1) :
    chainHolonomySign v = 1 := by
  rw [finProdInt_eq_prod] at hprod
  have hstep (k : Fin N) : innerSign (v k) (v (k + 1)) = ((W k).stepSign (W (k + 1)) : ℝ) := by
    have hnz : (W k).stepSign (W (k + 1)) ≠ 0 := fun h0 ↦ by
      have hp0 := Finset.prod_eq_zero (f := fun j : Fin N ↦ (W j).stepSign (W (j + 1)))
        (Finset.mem_univ k) h0; omega
    have hmem := ScaledVec3.dot_mem_inner (hW k) (hW (k + 1))
    have hss : (W k).stepSign (W (k + 1)) =
        if 0 < ((W k).dot (W (k + 1))).lo then 1
        else if ((W k).dot (W (k + 1))).hi < 0 then -1 else 0 := rfl
    rw [hss] at hnz ⊢; split_ifs at hnz ⊢ with hlo hhi
    · rw [innerSign_of_nonneg (pos_of_iv_lo_pos hmem hlo).le]; norm_num
    · rw [innerSign_of_neg (neg_of_iv_hi_neg hmem hhi)]; norm_num
    · exact False.elim (hnz rfl)
  rw [chainHolonomySign_def, Finset.prod_congr rfl fun k _ ↦ hstep k,
    show (∏ k : Fin N, ((W k).stepSign (W (k + 1)) : ℝ)) =
      ((∏ k : Fin N, (W k).stepSign (W (k + 1)) : ℤ) : ℝ) by push_cast; rfl, hprod]
  norm_num

private lemma orbitBoxes5_mem {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {x0 : Fin 3 → ℤ} {delta : ℤ} (hdel : 0 ≤ delta)
    {seq : Fin 5 → ScaledVec3} (hseq : kamiyamaCheckOrbitBoxes5 Q x0 delta seq = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ∀ k : Fin 5, (seq k).mem ((P.toMap^[k.1]) x) := by
  simp only [kamiyamaCheckOrbitBoxes5, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hseq
  let rec aux : ∀ (j : ℕ) (hj : j < 5), (seq ⟨j, hj⟩).mem ((P.toMap^[j]) x)
    | 0, _ => by
      rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, hseq.1, Function.iterate_zero]
      exact (mem_closedBall_scaledVec3_iff_ball hdel).mp hx
    | i + 1, hj => by
      have hi := hseq.2 ⟨i, by omega⟩; rw [Function.iterate_succ_apply', ← hi.2]
      exact kamiyamaStepVecIv_mem hQ (aux i (by omega)) hi.1
  intro k; exact aux k.1 k.2

private lemma iterate5_comm_apply (f : (Fin 3 → ℝ) → Fin 3 → ℝ) {x : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt (f^[5]) x) (k : ℕ) : (f^[5]) ((f^[k]) x) = (f^[k]) x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hfp.eq]

private lemma kamiyama_negC_setup {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) (hd0 : P.dNum = 0) (hc_neg : P.cNum < 0) :
    let C := (P.cNum : ℝ) / P.cDen
    C < 0 ∧ P.toMap = kamiyamaCylinderMap ((P.rNum : ℝ) / P.rDen) ((P.θNum : ℝ) / P.θDen)
      ((P.eNum : ℝ) / P.eDen) C 0 ∧ (Q.c.pow ivScaleNat 5).mem ivScaleNat (C ^ 5) := by
  have hval := (kamiyamaPreIv_mem hQ).1
  simp only [KamiyamaCylRat.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
  have hcDen : (0 : ℝ) < P.cDen := by exact_mod_cast hval.1.1.2
  have hmap0 : P.toMap = kamiyamaCylinderMap ((P.rNum : ℝ) / P.rDen) ((P.θNum : ℝ) / P.θDen)
      ((P.eNum : ℝ) / P.eDen) ((P.cNum : ℝ) / P.cDen) 0 := by rw [P.toMap_def, hd0]; simp
  exact ⟨div_neg_of_neg_of_pos (by exact_mod_cast hc_neg) hcDen, hmap0,
    ScaledInterval.mem_pow ivScaleNat_pos (kamiyamaPreIv_mem hQ).2.2.2.2.2.2.1 5⟩

private lemma kamiyama_cylindricalEigChain_core {N : ℕ} [NeZero N] {P : KamiyamaCylRat}
    {Q : KamiyamaPreIv} (hQ : kamiyamaCheckPreIv P Q = true) (hd0 : P.dNum = 0)
    (hc_neg : P.cNum < 0) {pts : Fin N → Fin 3 → ℝ}
    (hpts_fp : ∀ k, (P.toMap^[5]) (pts k) = pts k) {ptBox : Fin N → ScaledVec3}
    (hpt_mem : ∀ k, (ptBox k).mem (pts k)) {jac : Fin N → ScaledMat3}
    (hiter : ∀ k : Fin N, (kamiyamaIterIv Q 5 (ptBox k) ScaledMat3.id).2.2 = true ∧
      (kamiyamaIterIv Q 5 (ptBox k) ScaledMat3.id).2.1 = jac k)
    (vec : Fin N → ScaledVec3 × ScaledInterval × Bool)
    (hvec : ∀ k, vec k = kamiyamaBlockEigVecIv (jac k) (Q.c.pow ivScaleNat 5))
    (hdet : ∀ k : Fin N, (vec k).2.2 = true ∧ 0 < (vec k).2.1.lo)
    (hprod : finProdInt N (fun k ↦ (vec k).1.stepSign (vec (k + 1)).1) = 1) :
    let C := (P.cNum : ℝ) / P.cDen
    let v : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦
      kamiyamaBlockEigVec (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)) (C ^ 5)
    C ^ 5 < 0 ∧ (∀ k, pts k 2 = 0) ∧
      (∀ k, (jac k).mem (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k))) ∧
      (∀ k, v k ≠ 0) ∧
      (∀ k, Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) *ᵥ (v k).ofLp = (C ^ 5) • (v k).ofLp) ∧
      chainHolonomySign v = 1 ∧ IsCylindricalDoubling (chainToOrthogonalCocycle v) := by
  obtain ⟨hC_neg, hmap0, hlam_iv⟩ := kamiyama_negC_setup hQ hd0 hc_neg
  let C : ℝ := (P.cNum : ℝ) / P.cDen
  let v : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦
    kamiyamaBlockEigVec (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)) (C ^ 5)
  have hpts_z0 : ∀ k : Fin N, pts k 2 = 0 := fun k ↦
    third_coord_eq_zero_of_isFixedPt_odd_iterate (m := 2) hC_neg.le
      (by change ((kamiyamaCylinderMap _ _ _ _ _)^[5]) _ = _; rw [← hmap0]; exact hpts_fp k)
  have hJ_mem : ∀ k : Fin N,
      (jac k).mem (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)) := fun k ↦ by
    have hm := (kamiyamaIterIv_mem hQ 5 (hpt_mem k) ScaledMat3.id_mem (hiter k).1).2
    rwa [mul_one, (hiter k).2] at hm
  have hv_mem_det : ∀ k : Fin N, (vec k).1.mem (v k).ofLp ∧
      (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) 0 0 - C ^ 5) *
        (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) 1 1 - C ^ 5) -
        Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) 0 1 *
          Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) 1 0 ≠ 0 := fun k ↦ by
    have hok' : (kamiyamaBlockEigVecIv (jac k) (Q.c.pow ivScaleNat 5)).2.2 = true := by
      rw [← hvec k]; exact (hdet k).1
    have hdet' : 0 < (kamiyamaBlockEigVecIv (jac k) (Q.c.pow ivScaleNat 5)).2.1.lo := by
      rw [← hvec k]; exact (hdet k).2
    have res := kamiyamaBlockEigVecIv_mem (hJ_mem k) hlam_iv hok' hdet'
    rwa [← hvec k] at res
  have hhol : chainHolonomySign v = 1 :=
    chainHolonomySign_eq_one_of_scaledVec3 (fun k ↦ (hv_mem_det k).1) hprod
  refine ⟨Odd.pow_neg ⟨2, rfl⟩ hC_neg, hpts_z0, hJ_mem,
    fun k ↦ kamiyamaBlockEigVec_ne_zero _ _, fun k ↦ ?_, hhol,
    (isCylindricalDoubling_chainToOrthogonalCocycle_iff v).mpr hhol⟩
  obtain ⟨h20, h21, h22⟩ := jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero
    (R := (P.rNum : ℝ) / P.rDen) (θDeg := (P.θNum : ℝ) / P.θDen)
    (E := (P.eNum : ℝ) / P.eDen) (C := C) (hpts_z0 k) 5
  rw [← hmap0] at h20 h21 h22; exact kamiyamaBlockEigVec_mulVec h20 h21 h22 (hv_mem_det k).2

private lemma chain10_pts_setup {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    (hQ : kamiyamaCheckPreIv P Q = true) {ord : Fin 10 → Bool × Fin 5}
    {xP0 xQ0 : Fin 3 → ℤ} {delta : ℤ} (hdel : 0 ≤ delta) {pSeq qSeq : Fin 5 → ScaledVec3}
    (hpSeq : kamiyamaCheckOrbitBoxes5 Q xP0 delta pSeq = true)
    (hqSeq : kamiyamaCheckOrbitBoxes5 Q xQ0 delta qSeq = true)
    {xP xQ : Fin 3 → ℝ} (hxP : xP ∈ Metric.closedBall (scaledVec3 xP0) ((delta : ℝ) / ivScale))
    (hfpP : Function.IsFixedPt (P.toMap^[5]) xP)
    (hxQ : xQ ∈ Metric.closedBall (scaledVec3 xQ0) ((delta : ℝ) / ivScale))
    (hfpQ : Function.IsFixedPt (P.toMap^[5]) xQ)
    (hinj_chk : ∀ k l : Fin 10, k = l ∨
      0 < ((if (ord k).1 then pSeq (ord k).2 else qSeq (ord k).2).sub
        (if (ord l).1 then pSeq (ord l).2 else qSeq (ord l).2)).absMinMax) :
    let pts : Fin 10 → Fin 3 → ℝ := fun k ↦
      if (ord k).1 then (P.toMap^[(ord k).2.1]) xP else (P.toMap^[(ord k).2.1]) xQ
    (∀ k, (P.toMap^[5]) (pts k) = pts k) ∧
      (∀ k, (if (ord k).1 then pSeq (ord k).2 else qSeq (ord k).2).mem (pts k)) ∧
      Function.Injective pts := by
  intro pts
  have hp_mem := orbitBoxes5_mem hQ hdel hpSeq hxP; have hq_mem := orbitBoxes5_mem hQ hdel hqSeq hxQ
  have hpts_fp : ∀ k : Fin 10, (P.toMap^[5]) (pts k) = pts k := fun k ↦ by
    dsimp [pts]; split_ifs <;> exact iterate5_comm_apply P.toMap (by assumption) (ord k).2.1
  have hpt_mem : ∀ k : Fin 10,
      (if (ord k).1 then pSeq (ord k).2 else qSeq (ord k).2).mem (pts k) :=
    fun k ↦ by dsimp only [pts]; split_ifs <;> [exact hp_mem (ord k).2; exact hq_mem (ord k).2]
  refine ⟨hpts_fp, hpt_mem, fun k l hkl ↦ ?_⟩
  rcases hinj_chk k l with h_eq | h_sep
  · exact h_eq
  · exact absurd hkl (ScaledVec3.ne_of_sub_absMinMax_pos (hpt_mem k) (hpt_mem l) h_sep)

/-- Soundness of `kamiyamaCheckDoublingChain10`. -/
theorem certify_kamiyama_cylindricalDoublingChain10 {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    {ord : Fin 10 → Bool × Fin 5} {xP0 xQ0 : Fin 3 → ℤ} {delta rLo rHi tLo tHi : ℤ}
    {pSeq qSeq : Fin 5 → ScaledVec3} {jac10 : Fin 10 → ScaledMat3}
    (hchk :
      kamiyamaCheckDoublingChain10 P Q ord xP0 xQ0 delta rLo rHi tLo tHi pSeq qSeq jac10 = true)
    {xP xQ : Fin 3 → ℝ}
    (hxP : xP ∈ Metric.closedBall (scaledVec3 xP0) ((delta : ℝ) / ivScale))
    (hfpP : Function.IsFixedPt (P.toMap^[5]) xP)
    (hxQ : xQ ∈ Metric.closedBall (scaledVec3 xQ0) ((delta : ℝ) / ivScale))
    (hfpQ : Function.IsFixedPt (P.toMap^[5]) xQ) :
    ∃ (pts : Fin 10 → Fin 3 → ℝ) (v : Fin 10 → EuclideanSpace ℝ (Fin 3))
      (eigDbl eigRad eigTan : Fin 10 → ℝ),
      (∀ k : Fin 10, pts k =
        if (ord k).1 then (P.toMap^[(ord k).2.1]) xP else (P.toMap^[(ord k).2.1]) xQ) ∧
      Function.Injective pts ∧ (∀ k, pts k 2 = 0) ∧
      IsDiscreteDoublingChain P.toMap 5 pts v eigDbl eigRad eigTan ∧
      chainHolonomySign v = 1 ∧ IsCylindricalDoubling (chainToOrthogonalCocycle v) ∧
      (∀ k, eigRad k < 0) ∧ ¬ GardiniSushkoPrediction v eigRad := by
  simp only [kamiyamaCheckDoublingChain10, Bool.and_eq_true, finAllBool_eq_true_iff,
    Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hd0⟩, hc_neg⟩, hdel⟩, hlam_rLo⟩, hr_lt⟩, hr_neg⟩, hrt⟩, ht_lt⟩, hpSeq⟩,
      hqSeq⟩, hall⟩, hprod⟩
  let pts : Fin 10 → Fin 3 → ℝ := fun k ↦
    if (ord k).1 then (P.toMap^[(ord k).2.1]) xP else (P.toMap^[(ord k).2.1]) xQ
  let vecAt := tab10 fun k ↦ kamiyamaBlockEigVecIv (jac10 k) (Q.c.pow ivScaleNat 5)
  obtain ⟨hpts_fp, hpt_mem, hinj⟩ :=
    chain10_pts_setup hQ hdel hpSeq hqSeq hxP hfpP hxQ hfpQ fun k l ↦ (hall k).2 l
  obtain ⟨hlam_neg, hpts_z0, hJ_mem, hv_ne, hv_eig, hhol, hcyl⟩ :=
    kamiyama_cylindricalEigChain_core hQ hd0 hc_neg hpts_fp hpt_mem
      (fun k ↦ ⟨(hall k).1.1.1.1.1.1.1.1, (hall k).1.1.1.1.1.1.1.2⟩) (fun k ↦ get10 vecAt k)
      (fun k ↦ get10_tab10 _ k)
      (fun k ↦ ⟨(hall k).1.1.1.1.1.1.2, (hall k).1.1.1.1.1.2⟩) hprod
  obtain ⟨hC_neg, hmap0, hlam_iv⟩ := kamiyama_negC_setup hQ hd0 hc_neg
  have hS := ivScale_real_pos
  have hrad_ex : ∀ k : Fin 10, ∃ r ∈ Set.Ioo ((rLo : ℝ) / ivScale) ((rHi : ℝ) / ivScale),
      (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)).charpoly.eval r = 0 := fun k ↦
    ivCharpoly_root_Ioo_pos_neg (hJ_mem k) hr_lt (hall k).1.1.1.1.2 (hall k).1.1.1.2
  have htan_ex : ∀ k : Fin 10, ∃ t ∈ Set.Ioo ((tLo : ℝ) / ivScale) ((tHi : ℝ) / ivScale),
      (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)).charpoly.eval t = 0 := fun k ↦
    ivCharpoly_root_Ioo_neg_pos (hJ_mem k) ht_lt (hall k).1.1.2 (hall k).1.2
  let eigDbl : Fin 10 → ℝ := fun _ ↦ ((P.cNum : ℝ) / P.cDen) ^ 5
  let eigRad : Fin 10 → ℝ := fun k ↦ (hrad_ex k).choose
  let eigTan : Fin 10 → ℝ := fun k ↦ (htan_ex k).choose
  have hC5_le : ((P.cNum : ℝ) / P.cDen) ^ 5 ≤ ((Q.c.pow ivScaleNat 5).hi : ℝ) / ivScale :=
    ivMem_le_hi_div hlam_iv
  have hlam_rLo' : ((Q.c.pow ivScaleNat 5).hi : ℝ) / ivScale < (rLo : ℝ) / ivScale :=
    div_lt_div_of_pos_right (by exact_mod_cast hlam_rLo) hS
  have hneg_rLo_pos : (0 : ℝ) < ((-rLo : ℤ) : ℝ) / ivScale :=
    div_pos (by exact_mod_cast (by omega : (0 : ℤ) < -rLo)) hS
  have htLo_ge : ((-rLo : ℤ) : ℝ) / ivScale ≤ (tLo : ℝ) / ivScale :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrt) hS.le
  have hrad_neg : ∀ k, eigRad k < 0 := fun k ↦
    (hrad_ex k).choose_spec.1.2.trans (div_neg_of_neg_of_pos (by exact_mod_cast hr_neg) hS)
  have htan_pos : ∀ k, 0 < eigTan k := fun k ↦
    hneg_rLo_pos.trans_le (htLo_ge.trans (htan_ex k).choose_spec.1.1.le)
  have hdbl_lt_rad : ∀ k, eigDbl k < eigRad k := fun k ↦
    hC5_le.trans_lt (hlam_rLo'.trans (hrad_ex k).choose_spec.1.1)
  have habs_rad_lt_tan : ∀ k, |eigRad k| < eigTan k := fun k ↦ by
    rw [abs_of_neg (hrad_neg k)]
    have h1 : -eigRad k < -((rLo : ℝ) / ivScale) := neg_lt_neg (hrad_ex k).choose_spec.1.1
    rw [show -((rLo : ℝ) / ivScale) = ((-rLo : ℤ) : ℝ) / ivScale by push_cast; ring] at h1
    exact h1.trans (htLo_ge.trans_lt (htan_ex k).choose_spec.1.1)
  have hmult : ∀ k, HasThreeRealMultipliers P.toMap 5 (pts k) (eigDbl k) (eigRad k) (eigTan k) :=
    fun k ↦ by
      obtain ⟨h20, h21, h22⟩ := jacobianMatrix_kamiyamaCylinderMap_iterate_row2_of_eq_zero
        (R := (P.rNum : ℝ) / P.rDen) (θDeg := (P.θNum : ℝ) / P.θDen)
        (E := (P.eNum : ℝ) / P.eDen) (C := (P.cNum : ℝ) / P.cDen) (hpts_z0 k) 5
      rw [← hmap0] at h20 h21 h22
      have hdbl_root : (Dynamics.jacobianMatrix (P.toMap^[5]) (pts k)).charpoly.IsRoot
          (eigDbl k) := by
        rw [Polynomial.IsRoot, charpoly_of_row2_zero h20 h21, h22]; simp [eigDbl]
      exact ⟨by decide, hpts_fp k,
        (P.toMap_def ▸ differentiable_kamiyamaCylinderMap_iterate _ _ _ _ _ 5) (pts k),
        monic_cubic_eq_prod_of_roots (Matrix.charpoly_monic _)
          (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
          (hdbl_lt_rad k).ne (hlam_neg.trans (htan_pos k)).ne ((hrad_neg k).trans (htan_pos k)).ne
          hdbl_root (hrad_ex k).choose_spec.2 (htan_ex k).choose_spec.2⟩
  exact ⟨pts, _, eigDbl, eigRad, eigTan, fun _ ↦ rfl, hinj, hpts_z0,
    ⟨by decide, hpts_fp, hv_ne, hv_eig, fun _ ↦ hlam_neg, htan_pos, hmult,
      fun k ↦ ⟨(hdbl_lt_rad k).ne', ((hrad_neg k).trans (htan_pos k)).ne,
        (hlam_neg.trans (htan_pos k)).ne'⟩,
      habs_rad_lt_tan, fun k ↦ (hrad_neg k).ne⟩,
    hhol, hcyl, hrad_neg, not_gardiniSushkoPrediction_of_cylindrical_neg_rad hhol hrad_neg⟩

/-- Soundness of `kamiyamaCheckEigChain10`. -/
theorem certify_kamiyama_cylindricalEigChain10 {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    {ord : Fin 10 → Bool × Fin 5} {xP0 xQ0 : Fin 3 → ℤ} {delta : ℤ}
    {pSeq qSeq : Fin 5 → ScaledVec3} {jac10 : Fin 10 → ScaledMat3}
    (hchk : kamiyamaCheckEigChain10 P Q ord xP0 xQ0 delta pSeq qSeq jac10 = true)
    {xP xQ : Fin 3 → ℝ}
    (hxP : xP ∈ Metric.closedBall (scaledVec3 xP0) ((delta : ℝ) / ivScale))
    (hfpP : Function.IsFixedPt (P.toMap^[5]) xP)
    (hxQ : xQ ∈ Metric.closedBall (scaledVec3 xQ0) ((delta : ℝ) / ivScale))
    (hfpQ : Function.IsFixedPt (P.toMap^[5]) xQ) :
    let C := (P.cNum : ℝ) / P.cDen
    ∃ (pts : Fin 10 → Fin 3 → ℝ) (v : Fin 10 → EuclideanSpace ℝ (Fin 3)),
      (∀ k : Fin 10, pts k =
        if (ord k).1 then (P.toMap^[(ord k).2.1]) xP else (P.toMap^[(ord k).2.1]) xQ) ∧
      Function.Injective pts ∧ (∀ k, pts k 2 = 0) ∧
      (∀ k, (P.toMap^[5]) (pts k) = pts k) ∧ (∀ k, v k ≠ 0) ∧
      (∀ k, Dynamics.jacobianMatrix (P.toMap^[5]) (pts k) *ᵥ (v k).ofLp =
        (C ^ 5) • (v k).ofLp) ∧
      chainHolonomySign v = 1 ∧ IsCylindricalDoubling (chainToOrthogonalCocycle v) := by
  simp only [kamiyamaCheckEigChain10, Bool.and_eq_true, finAllBool_eq_true_iff,
    Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hQ, hd0⟩, hc_neg⟩, hdel⟩, hpSeq⟩, hqSeq⟩, hall⟩, hprod⟩
  let pts : Fin 10 → Fin 3 → ℝ := fun k ↦
    if (ord k).1 then (P.toMap^[(ord k).2.1]) xP else (P.toMap^[(ord k).2.1]) xQ
  let vecAt := tab10 fun k ↦ kamiyamaBlockEigVecIv (jac10 k) (Q.c.pow ivScaleNat 5)
  obtain ⟨hpts_fp, hpt_mem, hinj⟩ :=
    chain10_pts_setup hQ hdel hpSeq hqSeq hxP hfpP hxQ hfpQ fun k l ↦ (hall k).2 l
  obtain ⟨_, hpts_z0, _, hv_ne, hv_eig, hhol, hcyl⟩ :=
    kamiyama_cylindricalEigChain_core hQ hd0 hc_neg hpts_fp hpt_mem
      (fun k ↦ (hall k).1.1.1) (fun k ↦ get10 vecAt k)
      (fun k ↦ get10_tab10 _ k) (fun k ↦ ⟨(hall k).1.1.2, (hall k).1.2⟩) hprod
  exact ⟨pts, _, fun _ ↦ rfl, hinj, hpts_z0, hpts_fp, hv_ne, hv_eig, hhol, hcyl⟩

/-- Soundness of `kamiyamaCheckOrbitChain5`. -/
theorem certify_kamiyama_orbit_cylindricalChain5 {P : KamiyamaCylRat} {Q : KamiyamaPreIv}
    {x0 : Fin 3 → ℤ} {delta : ℤ} {pSeq : Fin 5 → ScaledVec3} {jac5 : Fin 5 → ScaledMat3}
    (hchk : kamiyamaCheckOrbitChain5 P Q x0 delta pSeq jac5 = true) {x : Fin 3 → ℝ}
    (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale))
    (hfp : Function.IsFixedPt (P.toMap^[5]) x) :
    let C := (P.cNum : ℝ) / P.cDen
    ∃ v : Fin 5 → EuclideanSpace ℝ (Fin 3),
      (∀ k : Fin 5, v k ≠ 0) ∧
      (∀ k : Fin 5,
        Dynamics.jacobianMatrix (P.toMap^[5]) ((P.toMap^[k.1]) x) *ᵥ (v k).ofLp =
          (C ^ 5) • (v k).ofLp) ∧
      chainHolonomySign v = 1 ∧
      IsCylindricalDoubling (chainToOrthogonalCocycle v) := by
  simp only [kamiyamaCheckOrbitChain5, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hQ, hd0⟩, hc_neg⟩, hdel⟩, hpSeq⟩, hall⟩, hprod⟩
  let vecAt := tab5 fun k ↦ kamiyamaBlockEigVecIv (jac5 k) (Q.c.pow ivScaleNat 5)
  obtain ⟨_, _, _, hv_ne, hv_eig, hhol, hcyl⟩ :=
    kamiyama_cylindricalEigChain_core hQ hd0 hc_neg
      (fun k ↦ iterate5_comm_apply P.toMap hfp k.1) (orbitBoxes5_mem hQ hdel hpSeq hx)
      (fun k ↦ (hall k).1.1) (fun k ↦ get5 vecAt k)
      (fun k ↦ get5_tab5 _ k) (fun k ↦ ⟨(hall k).1.2, (hall k).2⟩) hprod
  exact ⟨_, hv_ne, hv_eig, hhol, hcyl⟩

end

end Papers.arxiv_2509_12943
