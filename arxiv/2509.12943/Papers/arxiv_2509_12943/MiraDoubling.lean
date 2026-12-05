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

public import Papers.arxiv_2509_12943.MiraMap
public import Papers.arxiv_2509_12943.CertifiedOrbits
public import Papers.arxiv_2509_12943.InvariantCurves.DoublingBundle
public import Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cylindrical Doubling of Resonant and Quasiperiodic ICCs in the 3D Mira Map

Certified interval-arithmetic verification of the Mira map doubling phenomena:

1. **Tight Point A multiplier bounds (`miraA_P5_reported_multipliers`)**: refines `miraA_P5` at
   parameter Point A `(a, b, c) = (-2.5, -0.85578, -2.45869)` to isolate the three real
   multipliers of `(f^[5])` within `10⁻⁶` of `-0.99767964`, `0.53415424`, and `0.86129688`.
2. **Resonant cylindrical doubling chain (`miraA_cylindricalDoublingChain`)**: orders the 10
   resonant period-5 node and saddle iterates at Point A cyclically around the invariant loop
   (`P0, Q2, P3, Q0, P1, Q3, P4, Q1, P2, Q4`), certifies `IsDiscreteDoublingChain` via cofactor
   eigenvectors of `J - eigDbl • 1` together with distinct radial and tangential multipliers, proves
   positive radial eigenvalues `0 < eigRad k`, cylindrical holonomy `chainHolonomySign v = 1`,
   `IsCylindricalDoubling (chainToOrthogonalCocycle v)`, and conformance with
   `GardiniSushkoPrediction v eigRad`.
3. **Quasiperiodic ICC cylindrical sample chain (`miraQA_chainX0`,
   `miraQA_cylindricalSampleChain`)**: constructs a 12-point cyclically ordered sample chain along
   the pre-bifurcation quasiperiodic orbit at Mira Q A `(a, b, c) = (-2.5, -0.862501, -2.463746)`
   starting from `miraQA_sampleX0`, certifying non-periodicity under `f^[5]`, doubling eigenvalues
   in `(-1, -0.95)`, nonzero cofactor eigenvectors, cylindrical holonomy `chainHolonomySign v = 1`,
   and `IsCylindricalDoubling (chainToOrthogonalCocycle v)`.

## Main declarations

* `miraA_P5_reported_multipliers`
* `miraA_cylindricalDoublingChain`
* `miraQA_chainX0`, `miraQA_chainX0_def`, `miraQA_chainX0_apply`
* `miraQA_cylindricalSampleChain`

## Source correspondence

* Specification file: `main.tex`.
* Section 5.1 (Fig. 7(a,b), Point A multipliers and Gardini–Sushko conformance, lines 515–555):
  `miraA_P5_reported_multipliers`, `miraA_cylindricalDoublingChain`.
* Section 5.2 (Fig. 9(a,b), Mira Q A cylindrical doubling tangent space, lines 571–609):
  `miraQA_chainX0`, `miraQA_cylindricalSampleChain`.

## Formalization Notes

None (Erratum 2 on Eq. (1) is formalized in `Papers.arxiv_2509_12943.MiraMap`).
-/

public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix Polynomial Set

/-! ### Section 1: Private Mira interval steppers and cofactor eigenvectors -/

private def ivAdjCol1 (M : ScaledMat3) (lam : ScaledInterval) : ScaledVec3 :=
  let b00 := lam.sub M.r0.x0; let b01 := M.r0.x1.neg; let b02 := M.r0.x2.neg
  let b20 := M.r2.x0.neg; let b21 := M.r2.x1.neg; let b22 := lam.sub M.r2.x2
  ⟨((b01.mul ivScaleNat b22).sub (b02.mul ivScaleNat b21)).neg,
   (b00.mul ivScaleNat b22).sub (b02.mul ivScaleNat b20),
   ((b00.mul ivScaleNat b21).sub (b01.mul ivScaleNat b20)).neg⟩

private noncomputable def adjCol1 (A : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (Matrix.scalar (Fin 3) lam - A).adjugate i 1

private lemma adjCol1_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {lamIv : ScaledInterval} {lam : ℝ} (hM : M.mem A) (hlam : lamIv.mem ivScaleNat lam) :
    (ivAdjCol1 M lamIv).mem (adjCol1 A lam) := by
  let B := Matrix.scalar (Fin 3) lam - A
  have hadj : ∀ i : Fin 3, adjCol1 A lam i = match i with
      | 0 => -((-A 0 1) * (lam - A 2 2) - (-A 0 2) * (-A 2 1))
      | 1 => (lam - A 0 0) * (lam - A 2 2) - (-A 0 2) * (-A 2 0)
      | 2 => -((lam - A 0 0) * (-A 2 1) - (-A 0 1) * (-A 2 0)) := fun i ↦ by
    dsimp [adjCol1, B]; rw [Matrix.adjugate_fin_three]; fin_cases i <;> simp <;> ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hadj _]
  · exact ScaledInterval.mem_neg (ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_neg hM.1.2.1)
        (ScaledInterval.mem_sub hlam hM.2.2.2.2))
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_neg hM.1.2.2)
        (ScaledInterval.mem_neg hM.2.2.2.1)))
  · exact ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_sub hlam hM.1.1)
        (ScaledInterval.mem_sub hlam hM.2.2.2.2))
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_neg hM.1.2.2)
        (ScaledInterval.mem_neg hM.2.2.1))
  · exact ScaledInterval.mem_neg (ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_sub hlam hM.1.1)
        (ScaledInterval.mem_neg hM.2.2.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_neg hM.1.2.1)
        (ScaledInterval.mem_neg hM.2.2.1)))

private lemma adjCol1_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hroot : A.charpoly.eval lam = 0) : A *ᵥ adjCol1 A lam = lam • adjCol1 A lam := by
  let B := Matrix.scalar (Fin 3) lam - A
  have hdet : B.det = 0 := (Matrix.eval_charpoly A lam).symm.trans hroot
  have hmul : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hBw : B *ᵥ adjCol1 A lam = 0 := by
    ext i; have hrow := congrFun (congrFun hmul i) 1
    simpa [adjCol1, B, Matrix.mulVec_apply, dotProduct, Matrix.mul_apply] using hrow
  ext i; have hi := congrFun hBw i
  have hBsub : (B *ᵥ adjCol1 A lam) i = lam * adjCol1 A lam i - (A *ᵥ adjCol1 A lam) i := by
    dsimp [B]
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp
  rw [hBsub] at hi; exact (sub_eq_zero.mp hi).symm

private def miraStepVecFast (a b c : ScaledInterval) (v : ScaledVec3) : ScaledVec3 :=
  ⟨v.x1, v.x2,
    ((((b.mul ivScaleNat v.x0).add (c.mul ivScaleNat v.x1)).add
      (a.mul ivScaleNat v.x2)).sub (v.x1.sq ivScaleNat))⟩

private def miraStepFast (a b c : ScaledInterval) (st : ScaledVec3 × ScaledMat3) :
    ScaledVec3 × ScaledMat3 :=
  let v := st.1; let m := st.2; let c' := c.sub (ivScaleInt 2 v.x1)
  let r2 : ScaledVec3 :=
    ⟨((b.mul ivScaleNat m.r0.x0).add (c'.mul ivScaleNat m.r1.x0)).add
        (a.mul ivScaleNat m.r2.x0),
     ((b.mul ivScaleNat m.r0.x1).add (c'.mul ivScaleNat m.r1.x1)).add
        (a.mul ivScaleNat m.r2.x1),
     ((b.mul ivScaleNat m.r0.x2).add (c'.mul ivScaleNat m.r1.x2)).add
        (a.mul ivScaleNat m.r2.x2)⟩
  (miraStepVecFast a b c v, ⟨m.r1, m.r2, r2⟩)

private def miraIterVecFast (a b c : ScaledInterval) : ℕ → ScaledVec3 → ScaledVec3
  | 0, v => v | k + 1, v => miraStepVecFast a b c (miraIterVecFast a b c k v)

private def miraIterFast (a b c : ScaledInterval) :
    ℕ → ScaledVec3 × ScaledMat3 → ScaledVec3 × ScaledMat3
  | 0, st => st | k + 1, st => miraStepFast a b c (miraIterFast a b c k st)

private lemma differentiable_miraMap (a b c : ℝ) : Differentiable ℝ (miraMap a b c) :=
  (contDiff_miraMap a b c).differentiable (by simp)

private lemma miraStepVecFast_mem {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c)
    {v : ScaledVec3} {x : Fin 3 → ℝ} (hx : v.mem x) :
    (miraStepVecFast aIv bIv cIv v).mem (miraMap a b c x) := by
  rw [miraMap_def]
  exact ⟨hx.2.1, hx.2.2, ScaledInterval.mem_sub
    (ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hb hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hc hx.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos ha hx.2.2))
    (ScaledInterval.mem_sq ivScaleNat_pos hx.2.1)⟩

private lemma miraIterVecFast_mem {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c) :
    ∀ (k : ℕ) {v : ScaledVec3} {x : Fin 3 → ℝ}, v.mem x →
      (miraIterVecFast aIv bIv cIv k v).mem ((miraMap a b c)^[k] x)
  | 0, _, _, hx => hx
  | k + 1, v, x, hx => by
      rw [miraIterVecFast, Function.iterate_succ_apply']
      exact miraStepVecFast_mem ha hb hc (miraIterVecFast_mem ha hb hc k hx)

private lemma companion_mul_row (b c a : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (!![0, 1, 0; 0, 0, 1; b, c, a] * M) i j = match i with
      | 0 => M 1 j | 1 => M 2 j | 2 => b * M 0 j + c * M 1 j + a * M 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  match i with
  | 0 => change 0 * _ + 1 * _ + 0 * _ = _; ring
  | 1 => change 0 * _ + 0 * _ + 1 * _ = _; ring
  | 2 => change b * _ + c * _ + a * _ = _; ring

private lemma miraStepFast_mem {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c)
    {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hx : v.mem x) (hm : m.mem M) :
    (miraStepFast aIv bIv cIv (v, m)).1.mem (miraMap a b c x) ∧
      (miraStepFast aIv bIv cIv (v, m)).2.mem (Dynamics.jacobianMatrix (miraMap a b c) x * M) := by
  have hc' : (cIv.sub (ivScaleInt 2 v.x1)).mem ivScaleNat (c - 2 * x 1) := by
    have hs := ivScaleInt_mem 2 hx.2.1; norm_cast at hs; exact ScaledInterval.mem_sub hc hs
  refine ⟨miraStepVecFast_mem ha hb hc hx, ?_⟩
  rw [jacobianMatrix_miraMap]; dsimp only [miraStepFast]
  have hr0 : (!![0, 1, 0; 0, 0, 1; b, c - 2 * x 1, a] * M) 0 = M 1 := by
    ext j; rw [companion_mul_row]
  have hr1 : (!![0, 1, 0; 0, 0, 1; b, c - 2 * x 1, a] * M) 1 = M 2 := by
    ext j; rw [companion_mul_row]
  refine ⟨hr0 ▸ hm.2.1, hr1 ▸ hm.2.2, ?_, ?_, ?_⟩
  · rw [companion_mul_row]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hb hm.1.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hc' hm.2.1.1))
      (ScaledInterval.mem_mul ivScaleNat_pos ha hm.2.2.1)
  · rw [companion_mul_row]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hb hm.1.2.1)
        (ScaledInterval.mem_mul ivScaleNat_pos hc' hm.2.1.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos ha hm.2.2.2.1)
  · rw [companion_mul_row]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hb hm.1.2.2)
        (ScaledInterval.mem_mul ivScaleNat_pos hc' hm.2.1.2.2))
      (ScaledInterval.mem_mul ivScaleNat_pos ha hm.2.2.2.2)

private lemma miraIterFast_mem {aIv bIv cIv : ScaledInterval} {a b c : ℝ}
    (ha : aIv.mem ivScaleNat a) (hb : bIv.mem ivScaleNat b) (hc : cIv.mem ivScaleNat c) :
    ∀ (k : ℕ) {v : ScaledVec3} {m : ScaledMat3} {x : Fin 3 → ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ},
      v.mem x → m.mem M →
      (miraIterFast aIv bIv cIv k (v, m)).1.mem ((miraMap a b c)^[k] x) ∧
        (miraIterFast aIv bIv cIv k (v, m)).2.mem
          (Dynamics.jacobianMatrix ((miraMap a b c)^[k]) x * M)
  | 0, _, _, _, _, hx, hm => by
      rw [miraIterFast, Function.iterate_zero, jacobianMatrix_id, one_mul]; exact ⟨hx, hm⟩
  | k + 1, v, m, x, M, hx, hm => by
      obtain ⟨ihv, ihm⟩ := miraIterFast_mem ha hb hc k hx hm
      rw [miraIterFast, Function.iterate_succ_apply',
        jacobianMatrix_iterate_succ (differentiable_miraMap a b c), Matrix.mul_assoc]
      exact miraStepFast_mem ha hb hc ihv ihm

/-! ### Section 2: Tight Point A multiplier bounds matching the reported values -/

private lemma miraA_P5_reported_checks :
    let aIv := ivOfRat (-5) 2
    let bIv := ivOfRat (-85578) 100000
    let cIv := ivOfRat (-245869) 100000
    let M := (miraIterFast aIv bIv cIv 5 (ScaledVec3.ball miraA_P5X0 100000000,
      ScaledMat3.id)).2
    (M.charpolyAt (ivOfScaled (-9976810000000000000000))).hi < 0 ∧
      0 < (M.charpolyAt (ivOfScaled (-9976780000000000000000))).lo ∧
      0 < (M.charpolyAt (ivOfScaled 5341530000000000000000)).lo ∧
      (M.charpolyAt (ivOfScaled 5341560000000000000000)).hi < 0 ∧
      (M.charpolyAt (ivOfScaled 8612950000000000000000)).hi < 0 ∧
      0 < (M.charpolyAt (ivOfScaled 8612980000000000000000)).lo := by
  decide

/-- At parameter Point A, the three real multipliers of `(f^[5])` at the unique period-5 node
inside `Metric.closedBall (scaledVec3 miraA_P5X0) ((10 ^ 8 : ℝ) / ivScale)` lie within `10⁻⁶` of
`-0.99767964`, `0.53415424`, and `0.86129688`. -/
theorem miraA_P5_reported_multipliers :
    let f := miraMap (-5 / 2) (-85578 / 100000) (-245869 / 100000)
    let B := Metric.closedBall (scaledVec3 miraA_P5X0) ((10 ^ 8 : ℝ) / ivScale)
    (∃! x : Fin 3 → ℝ, x ∈ B ∧ Function.IsFixedPt (f^[5]) x) ∧
      ∀ x ∈ B, Function.IsFixedPt (f^[5]) x →
        ∃ r₁ ∈ Set.Ioo (-0.997681 : ℝ) (-0.997678),
          ∃ r₂ ∈ Set.Ioo (0.534153 : ℝ) 0.534156,
            ∃ r₃ ∈ Set.Ioo (0.861295 : ℝ) 0.861298,
              HasThreeRealMultipliers f 5 x r₁ r₂ r₃ := by
  intro f B
  refine ⟨miraA_P5.1, fun x hx hfp ↦ ?_⟩
  have ha : (ivOfRat (-5) 2).mem ivScaleNat (-5 / 2 : ℝ) := by
    simpa using ivOfRat_mem (-5) (by decide : 0 < 2)
  have hb : (ivOfRat (-85578) 100000).mem ivScaleNat (-85578 / 100000 : ℝ) := by
    simpa using ivOfRat_mem (-85578) (by decide : 0 < 100000)
  have hc : (ivOfRat (-245869) 100000).mem ivScaleNat (-245869 / 100000 : ℝ) := by
    simpa using ivOfRat_mem (-245869) (by decide : 0 < 100000)
  have hx' : x ∈ Metric.closedBall (scaledVec3 miraA_P5X0) ((100000000 : ℤ) / ivScale) := by
    dsimp [B] at hx; norm_num at hx ⊢; exact hx
  have hM : ScaledMat3.mem
      (miraIterFast (ivOfRat (-5) 2) (ivOfRat (-85578) 100000)
        (ivOfRat (-245869) 100000) 5 (ScaledVec3.ball miraA_P5X0 100000000, ScaledMat3.id)).2
      (Dynamics.jacobianMatrix (f^[5]) x) := by
    simpa [f] using (miraIterFast_mem ha hb hc 5
      ((mem_closedBall_scaledVec3_iff_ball (by decide)).mp hx') ScaledMat3.id_mem).2
  obtain ⟨hs0, hs1, hs2l, hs2r, hs3l, hs3r⟩ := miraA_P5_reported_checks
  obtain ⟨r₁, hr1, r₂, hr2, r₃, hr3, hmult⟩ := hasThreeRealMultipliers_of_ivCharpoly4 (by decide)
    hfp ((differentiable_miraMap _ _ _).iterate 5 x) hM (by decide) (by decide) (by decide)
    hs0 hs1 hs2r hs3r
  obtain ⟨r₂', hr2', hz2'⟩ := ivCharpoly_root_Ioo_pos_neg hM (by decide) hs2l hs2r
  obtain ⟨r₃', hr3', hz3'⟩ := ivCharpoly_root_Ioo_neg_pos hM (by decide) hs3l hs3r
  have hsEq : ∀ z : ℝ, z ∈ Set.Ioo (0.534153 : ℝ) 0.534156 →
      (Dynamics.jacobianMatrix (f^[5]) x).charpoly.eval z = 0 → z = r₂ := fun z hz hev ↦ by
    have hprod : ((z - r₁) * (z - r₂)) * (z - r₃) = 0 := by
      have h := congrArg (Polynomial.eval z) hmult.2.2.2
      rw [hev] at h
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] using h.symm
    have hr1u : r₁ < -0.997678 := by norm_num [ivScale_def] at hr1 ⊢; exact hr1.2
    have hr3l : 0.534156 < r₃ := by norm_num [ivScale_def] at hr3 ⊢; exact hr3.1
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (sub_ne_zero.mpr (hz.2.trans hr3l).ne))).resolve_left
      (sub_ne_zero.mpr (hr1u.trans (by linarith [hz.1])).ne'))
  have hsEq3 : ∀ z : ℝ, z ∈ Set.Ioo (0.861295 : ℝ) 0.861298 →
      (Dynamics.jacobianMatrix (f^[5]) x).charpoly.eval z = 0 → z = r₃ := fun z hz hev ↦ by
    have hprod : ((z - r₁) * (z - r₂)) * (z - r₃) = 0 := by
      have h := congrArg (Polynomial.eval z) hmult.2.2.2
      rw [hev] at h
      simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] using h.symm
    have hr1u : r₁ < -0.997678 := by norm_num [ivScale_def] at hr1 ⊢; exact hr1.2
    have hr2u : r₂ < 0.534156 := by norm_num [ivScale_def] at hr2 ⊢; exact hr2.2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero
      (sub_ne_zero.mpr (hr1u.trans (by linarith [hz.1])).ne')
      (sub_ne_zero.mpr (hr2u.trans (by linarith [hz.1])).ne')))
  have hr2'_Ioo : r₂' ∈ Set.Ioo (0.534153 : ℝ) 0.534156 := by
    norm_num [ivScale_def] at hr2' ⊢; exact hr2'
  have hr3'_Ioo : r₃' ∈ Set.Ioo (0.861295 : ℝ) 0.861298 := by
    norm_num [ivScale_def] at hr3' ⊢; exact hr3'
  have hr1_Ioo : r₁ ∈ Set.Ioo (-0.997681 : ℝ) (-0.997678) := by
    norm_num [ivScale_def] at hr1 ⊢; exact hr1
  exact ⟨r₁, hr1_Ioo, r₂, (hsEq r₂' hr2'_Ioo hz2') ▸ hr2'_Ioo,
    r₃, (hsEq3 r₃' hr3'_Ioo hz3') ▸ hr3'_Ioo, hmult⟩

/-! ### Section 3: Certified 10-point resonant cylindrical doubling chain at Mira Point A -/

private def miraAChainIsP : Fin 10 → Bool
  | 0 => true  | 1 => false | 2 => true  | 3 => false | 4 => true
  | 5 => false | 6 => true  | 7 => false | 8 => true  | 9 => false

private def miraAChainIter : Fin 10 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 0 | 4 => 1
  | 5 => 3 | 6 => 4 | 7 => 1 | 8 => 2 | 9 => 4

private def miraAChainPtBox (k : Fin 10) : ScaledVec3 :=
  let aIv := ivOfRat (-5) 2
  let bIv := ivOfRat (-85578) 100000
  let cIv := ivOfRat (-245869) 100000
  let base := ScaledVec3.ball (if miraAChainIsP k then miraA_P5X0 else miraA_Q5X0) 100000000
  miraIterVecFast aIv bIv cIv (miraAChainIter k) base

private def miraAChainMatBox (k : Fin 10) : ScaledMat3 :=
  let aIv := ivOfRat (-5) 2
  let bIv := ivOfRat (-85578) 100000
  let cIv := ivOfRat (-245869) 100000
  (miraIterFast aIv bIv cIv 5 (miraAChainPtBox k, ScaledMat3.id)).2

private def miraAChainDblIv (k : Fin 10) : ScaledInterval :=
  if miraAChainIsP k then ⟨-9976810000000000000000, -9976780000000000000000⟩
  else ⟨-9320800000000000000000, -9320700000000000000000⟩

private def miraAChainRadIv (k : Fin 10) : ScaledInterval :=
  if miraAChainIsP k then ⟨5341530000000000000000, 5341560000000000000000⟩
  else ⟨4441500000000000000000, 4441700000000000000000⟩

private def miraAChainTanIv (k : Fin 10) : ScaledInterval :=
  if miraAChainIsP k then ⟨7000000000000000000000, ivScale⟩
  else ⟨ivScale, 15000000000000000000000⟩

private def miraAChainVBox (k : Fin 10) : ScaledVec3 :=
  ivAdjCol1 (miraAChainMatBox k) (miraAChainDblIv k)

private lemma miraAChain_disjoint_ok :
    (∀ i j : Fin 10, i ≠ j → 0 < ((miraAChainPtBox i).sub (miraAChainPtBox j)).absMinMax) := by
  decide

private lemma miraAChain_spec_ok :
    ∀ k : Fin 10,
      let M := miraAChainMatBox k
      let dIv := miraAChainDblIv k
      let rIv := miraAChainRadIv k
      let tIv := miraAChainTanIv k
      dIv.lo < dIv.hi ∧ dIv.hi < 0 ∧ 0 < rIv.lo ∧ rIv.lo < rIv.hi ∧
        rIv.hi ≤ tIv.lo ∧ tIv.lo < tIv.hi ∧
        (M.charpolyAt (ivOfScaled dIv.lo)).hi < 0 ∧
        0 < (M.charpolyAt (ivOfScaled dIv.hi)).lo ∧
        0 < (M.charpolyAt (ivOfScaled rIv.lo)).lo ∧
        (M.charpolyAt (ivOfScaled rIv.hi)).hi < 0 ∧
        (M.charpolyAt (ivOfScaled tIv.lo)).hi < 0 ∧
        0 < (M.charpolyAt (ivOfScaled tIv.hi)).lo ∧
        0 < (miraAChainVBox k).absMinMax ∧
        0 < ((miraAChainVBox k).dot (miraAChainVBox (k + 1))).lo := by
  decide +kernel

/-- Certified 10-point cyclic resonant doubling chain at parameter Point A (`P0, Q2, P3, Q0,
P1, Q3, P4, Q1, P2, Q4`), proving `IsDiscreteDoublingChain` with distinct radial and tangential
multipliers, positivity of radial eigenvalues, cylindrical holonomy `chainHolonomySign v = 1`,
`IsCylindricalDoubling`, and conformance with `GardiniSushkoPrediction`. -/
theorem miraA_cylindricalDoublingChain :
    let f := miraMap (-5 / 2) (-85578 / 100000) (-245869 / 100000)
    let BP := Metric.closedBall (scaledVec3 miraA_P5X0) ((10 ^ 8 : ℝ) / ivScale)
    let BQ := Metric.closedBall (scaledVec3 miraA_Q5X0) ((10 ^ 8 : ℝ) / ivScale)
    ∀ xP ∈ BP, Function.IsFixedPt (f^[5]) xP →
      ∀ xQ ∈ BQ, Function.IsFixedPt (f^[5]) xQ →
        let pts : Fin 10 → Fin 3 → ℝ :=
          ![xP, (f^[2]) xQ, (f^[3]) xP, xQ, f xP, (f^[3]) xQ, (f^[4]) xP, f xQ,
            (f^[2]) xP, (f^[4]) xQ]
        Function.Injective pts ∧
          ∃ (v : Fin 10 → EuclideanSpace ℝ (Fin 3)) (eigDbl eigRad eigTan : Fin 10 → ℝ),
            IsDiscreteDoublingChain f 5 pts v eigDbl eigRad eigTan ∧
              (∀ k, 0 < eigRad k) ∧
              chainHolonomySign v = 1 ∧
              IsCylindricalDoubling (chainToOrthogonalCocycle v) ∧
              GardiniSushkoPrediction v eigRad := by
  intro f BP BQ xP hxP hfpP xQ hxQ hfpQ pts
  have ha : (ivOfRat (-5) 2).mem ivScaleNat (-5 / 2 : ℝ) := by
    simpa using ivOfRat_mem (-5) (by decide : 0 < 2)
  have hb : (ivOfRat (-85578) 100000).mem ivScaleNat (-85578 / 100000 : ℝ) := by
    simpa using ivOfRat_mem (-85578) (by decide : 0 < 100000)
  have hc : (ivOfRat (-245869) 100000).mem ivScaleNat (-245869 / 100000 : ℝ) := by
    simpa using ivOfRat_mem (-245869) (by decide : 0 < 100000)
  have hxP' : xP ∈ Metric.closedBall (scaledVec3 miraA_P5X0) ((100000000 : ℤ) / ivScale) := by
    dsimp [BP] at hxP; norm_num at hxP ⊢; exact hxP
  have hxQ' : xQ ∈ Metric.closedBall (scaledVec3 miraA_Q5X0) ((100000000 : ℤ) / ivScale) := by
    dsimp [BQ] at hxQ; norm_num at hxQ ⊢; exact hxQ
  have hpts_eq : ∀ k : Fin 10,
      pts k = (f^[miraAChainIter k]) (if miraAChainIsP k then xP else xQ) := fun k ↦ by
    fin_cases k <;> simp [pts, miraAChainIsP, miraAChainIter]
  have hpts_mem : ∀ k : Fin 10, (miraAChainPtBox k).mem (pts k) := fun k ↦ by
    rw [hpts_eq k]
    refine miraIterVecFast_mem ha hb hc (miraAChainIter k) ?_
    cases hpq : miraAChainIsP k
    · exact (mem_closedBall_scaledVec3_iff_ball (by decide)).mp hxQ'
    · exact (mem_closedBall_scaledVec3_iff_ball (by decide)).mp hxP'
  have hinj : Function.Injective pts := fun i j hij ↦ by
    by_contra hne
    exact ScaledVec3.ne_of_sub_absMinMax_pos (hpts_mem i) (hpts_mem j)
      (miraAChain_disjoint_ok i j hne) hij
  have hfp_pts : ∀ k : Fin 10, (f^[5]) (pts k) = pts k := fun k ↦ by
    rw [hpts_eq k, ← Function.iterate_add_apply, Nat.add_comm 5, Function.iterate_add_apply]
    by_cases h : miraAChainIsP k = true
    · simp [h, Function.IsFixedPt.eq hfpP]
    · simp [h, Function.IsFixedPt.eq hfpQ]
  have hM : ∀ k : Fin 10, (miraAChainMatBox k).mem
      (Dynamics.jacobianMatrix (f^[5]) (pts k)) := fun k ↦ by
    simpa [f, miraAChainMatBox] using
      (miraIterFast_mem ha hb hc 5 (hpts_mem k) ScaledMat3.id_mem).2
  have hex_roots : ∀ k : Fin 10,
      ∃ d ∈ Set.Ioo (((miraAChainDblIv k).lo : ℝ) / ivScale)
          (((miraAChainDblIv k).hi : ℝ) / ivScale),
        ∃ r ∈ Set.Ioo (((miraAChainRadIv k).lo : ℝ) / ivScale)
            (((miraAChainRadIv k).hi : ℝ) / ivScale),
          ∃ t ∈ Set.Ioo (((miraAChainTanIv k).lo : ℝ) / ivScale)
              (((miraAChainTanIv k).hi : ℝ) / ivScale),
            HasThreeRealMultipliers f 5 (pts k) d r t := fun k ↦ by
    obtain ⟨hd_ord, hd_hi0, hr_pos0, hr_ord, hrt, ht_ord, hd_lo, hd_hi, hr_lo, hr_hi,
      ht_lo, ht_hi, _, _⟩ := miraAChain_spec_ok k
    exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) (hfp_pts k)
      ((differentiable_miraMap _ _ _).iterate 5 (pts k)) (hM k) hd_ord
      (hd_hi0.trans hr_pos0).le hr_ord hrt ht_ord hd_lo hd_hi hr_lo hr_hi ht_lo ht_hi
  let eigDbl : Fin 10 → ℝ := fun k ↦ (hex_roots k).choose
  let eigRad : Fin 10 → ℝ := fun k ↦ (hex_roots k).choose_spec.2.choose
  let eigTan : Fin 10 → ℝ := fun k ↦ (hex_roots k).choose_spec.2.choose_spec.2.choose
  have hmult : ∀ k, HasThreeRealMultipliers f 5 (pts k) (eigDbl k) (eigRad k) (eigTan k) :=
    fun k ↦ (hex_roots k).choose_spec.2.choose_spec.2.choose_spec.2
  have hd_Ioo : ∀ k, eigDbl k ∈ Set.Ioo (((miraAChainDblIv k).lo : ℝ) / ivScale)
      (((miraAChainDblIv k).hi : ℝ) / ivScale) := fun k ↦ (hex_roots k).choose_spec.1
  have hr_Ioo : ∀ k, eigRad k ∈ Set.Ioo (((miraAChainRadIv k).lo : ℝ) / ivScale)
      (((miraAChainRadIv k).hi : ℝ) / ivScale) := fun k ↦ (hex_roots k).choose_spec.2.choose_spec.1
  have ht_Ioo : ∀ k, eigTan k ∈ Set.Ioo (((miraAChainTanIv k).lo : ℝ) / ivScale)
      (((miraAChainTanIv k).hi : ℝ) / ivScale) :=
    fun k ↦ (hex_roots k).choose_spec.2.choose_spec.2.choose_spec.1
  have hd_root : ∀ k, (Dynamics.jacobianMatrix (f^[5]) (pts k)).charpoly.eval (eigDbl k) = 0 :=
    fun k ↦ by rw [(hmult k).2.2.2]; simp
  let v : Fin 10 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 (adjCol1 (Dynamics.jacobianMatrix (f^[5]) (pts k)) (eigDbl k))
  have hd_mem : ∀ k : Fin 10, (miraAChainDblIv k).mem ivScaleNat (eigDbl k) := fun k ↦ by
    rw [ScaledInterval.mem_def]; exact ⟨(hd_Ioo k).1.le, (hd_Ioo k).2.le⟩
  have hv_mem : ∀ k : Fin 10, (miraAChainVBox k).mem (v k).ofLp :=
    fun k ↦ adjCol1_mem (hM k) (hd_mem k)
  have hv_ne : ∀ k : Fin 10, v k ≠ 0 := fun k hk ↦
    ScaledVec3.ne_zero_of_absMinMax_pos (hv_mem k)
      (miraAChain_spec_ok k).2.2.2.2.2.2.2.2.2.2.2.2.1 (congrArg WithLp.ofLp hk)
  have hv_eig : ∀ k : Fin 10,
      Dynamics.jacobianMatrix (f^[5]) (pts k) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp :=
    fun k ↦ adjCol1_mulVec (hd_root k)
  have hd_neg : ∀ k : Fin 10, eigDbl k < 0 := fun k ↦
    (hd_Ioo k).2.trans (div_neg_of_neg_of_pos
      (by exact_mod_cast (miraAChain_spec_ok k).2.1) ivScale_real_pos)
  have hr_pos : ∀ k : Fin 10, 0 < eigRad k := fun k ↦
    (div_pos (by exact_mod_cast (miraAChain_spec_ok k).2.2.1) ivScale_real_pos).trans
      (hr_Ioo k).1
  have hr_lt_t : ∀ k : Fin 10, eigRad k < eigTan k := fun k ↦
    (hr_Ioo k).2.trans_le ((div_le_div_of_nonneg_right
      (by exact_mod_cast (miraAChain_spec_ok k).2.2.2.2.1) ivScale_real_pos.le).trans
      (ht_Ioo k).1.le)
  have ht_pos : ∀ k : Fin 10, 0 < eigTan k := fun k ↦ (hr_pos k).trans (hr_lt_t k)
  have hdist : ∀ k : Fin 10, eigRad k ≠ eigDbl k ∧ eigRad k ≠ eigTan k ∧ eigTan k ≠ eigDbl k :=
    fun k ↦ ⟨((hd_neg k).trans (hr_pos k)).ne', (hr_lt_t k).ne, ((hd_neg k).trans (ht_pos k)).ne'⟩
  have hrad_abs : ∀ k : Fin 10, |eigRad k| < eigTan k := fun k ↦
    by rw [abs_of_pos (hr_pos k)]; exact hr_lt_t k
  have hinner_pos : ∀ k : Fin 10, 0 ≤ inner ℝ (v k) (v (k + 1)) := fun k ↦
    (pos_of_iv_lo_pos (ScaledVec3.dot_mem_inner (hv_mem k) (hv_mem (k + 1)))
      (miraAChain_spec_ok k).2.2.2.2.2.2.2.2.2.2.2.2.2).le
  have hhol : chainHolonomySign v = 1 := chainHolonomySign_eq_one_of_forall_pos_inner hinner_pos
  have hcyl : IsCylindricalDoubling (chainToOrthogonalCocycle v) :=
    (isCylindricalDoubling_chainToOrthogonalCocycle_iff v).mpr hhol
  have hgs : GardiniSushkoPrediction v eigRad := by
    rw [gardiniSushkoPrediction_iff]
    exact ⟨fun _ ↦ hhol, fun hneg ↦ False.elim (lt_asymm (hr_pos 0) (hneg 0))⟩
  exact ⟨hinj, v, eigDbl, eigRad, eigTan, ⟨by decide, hfp_pts, hv_ne, hv_eig, hd_neg, ht_pos,
    hmult, hdist, hrad_abs, fun k ↦ (hr_pos k).ne'⟩, hr_pos, hhol, hcyl, hgs⟩

/-! ### Section 4: Certified 12-point quasiperiodic ICC sample chain at Mira Q A -/

/-- Scaled integer coordinates (`10²²`-scaled) of a 12-point cyclically ordered sample chain along
the pre-bifurcation quasiperiodic orbit of `miraQA_sampleX0` at parameters `Mira Q A`. -/
def miraQA_chainX0 : Fin 12 → Fin 3 → ℤ
  | 0  => miraQA_sampleX0
  | 1  => ![2931978708380361056758, -1008287094129687038249, -1506637197751862583005]
  | 2  => ![3558125807793670922347, -2209697682062781755014, -485345268740470743457]
  | 3  => ![3968210732568191171121, -4591966728808411667277, 2184227648343640294866]
  | 4  => ![2821867441052291781080, -4614791408184634673543, 3794159833589398065265]
  | 5  => ![1352867480265343446256, -3632995809329994699531, 4252889726716578411402]
  | 6  => ![-2357066601895820500248, -365720013242646353629, 3032665724556928181022]
  | 7  => ![-3140854203960175257543, 254098861212080121509, 2655585098032971294295]
  | 8  => ![-4129352818190446084487, 1213151207963201765727, 1763476609845089406116]
  | 9  => ![-4504838437483364739624, 1909460688456269476994, 771169391895961034619]
  | 10 => ![-4694569450748021218080, 3303991240784284645844, -1714059188942138533652]
  | 11 => ![-1845651183952043992910, 3766535758043733641915, -4670277558591483493841]

/-- Definitional unfolding of `miraQA_chainX0`. -/
lemma miraQA_chainX0_def (k : Fin 12) :
    miraQA_chainX0 k = match k with
      | 0  => miraQA_sampleX0
      | 1  => ![2931978708380361056758, -1008287094129687038249, -1506637197751862583005]
      | 2  => ![3558125807793670922347, -2209697682062781755014, -485345268740470743457]
      | 3  => ![3968210732568191171121, -4591966728808411667277, 2184227648343640294866]
      | 4  => ![2821867441052291781080, -4614791408184634673543, 3794159833589398065265]
      | 5  => ![1352867480265343446256, -3632995809329994699531, 4252889726716578411402]
      | 6  => ![-2357066601895820500248, -365720013242646353629, 3032665724556928181022]
      | 7  => ![-3140854203960175257543, 254098861212080121509, 2655585098032971294295]
      | 8  => ![-4129352818190446084487, 1213151207963201765727, 1763476609845089406116]
      | 9  => ![-4504838437483364739624, 1909460688456269476994, 771169391895961034619]
      | 10 => ![-4694569450748021218080, 3303991240784284645844, -1714059188942138533652]
      | 11 => ![-1845651183952043992910, 3766535758043733641915, -4670277558591483493841] := by
  fin_cases k <;> rfl

/-- Coordinate evaluation of `miraQA_chainX0`. -/
@[simp, grind =] lemma miraQA_chainX0_apply (k : Fin 12) (i : Fin 3) :
    miraQA_chainX0 k i = (match k with
      | 0  => miraQA_sampleX0
      | 1  => ![2931978708380361056758, -1008287094129687038249, -1506637197751862583005]
      | 2  => ![3558125807793670922347, -2209697682062781755014, -485345268740470743457]
      | 3  => ![3968210732568191171121, -4591966728808411667277, 2184227648343640294866]
      | 4  => ![2821867441052291781080, -4614791408184634673543, 3794159833589398065265]
      | 5  => ![1352867480265343446256, -3632995809329994699531, 4252889726716578411402]
      | 6  => ![-2357066601895820500248, -365720013242646353629, 3032665724556928181022]
      | 7  => ![-3140854203960175257543, 254098861212080121509, 2655585098032971294295]
      | 8  => ![-4129352818190446084487, 1213151207963201765727, 1763476609845089406116]
      | 9  => ![-4504838437483364739624, 1909460688456269476994, 771169391895961034619]
      | 10 => ![-4694569450748021218080, 3303991240784284645844, -1714059188942138533652]
      | 11 => ![-1845651183952043992910, 3766535758043733641915, -4670277558591483493841]) i := by
  rw [miraQA_chainX0_def]

private def miraQASampleSt (k : Fin 12) : ScaledVec3 × ScaledMat3 :=
  let aIv := ivOfRat (-5) 2
  let bIv := ivOfRat (-862501) 1000000
  let cIv := ivOfRat (-2463746) 1000000
  miraIterFast aIv bIv cIv 5 (ScaledVec3.ofScaled (miraQA_chainX0 k), ScaledMat3.id)

private def miraQADblIv : ScaledInterval := ⟨-ivScale, -9500000000000000000000⟩

private def miraQAVBox (k : Fin 12) : ScaledVec3 :=
  ivAdjCol1 (miraQASampleSt k).2 miraQADblIv

private lemma miraQA_chainX0_inj_ok :
    ∀ i j : Fin 12, i ≠ j → miraQA_chainX0 i 0 ≠ miraQA_chainX0 j 0 := by
  decide

private lemma miraQA_chain_checks :
    ∀ k : Fin 12,
      let st := miraQASampleSt k
      let vBox := ivAdjCol1 st.2 miraQADblIv
      0 < (st.1.sub (ScaledVec3.ofScaled (miraQA_chainX0 k))).absMinMax ∧
        (st.2.charpolyAt (ivOfScaled (-ivScale))).hi < 0 ∧
        0 < (st.2.charpolyAt (ivOfScaled (-9500000000000000000000))).lo ∧
        0 < vBox.absMinMax ∧
        0 < (vBox.dot (miraQAVBox (k + 1))).lo := by
  decide

/-- Certified 12-point cyclically ordered quasiperiodic ICC sample chain at parameters `Mira Q A`:
all 12 sample points are distinct and non-period-5 fixed under `F`, possess real doubling
eigenvalues in `(-1, -0.95)` with nonzero cofactor eigenvectors aligned positively around the
loop, and induce cylindrical doubling holonomy `chainHolonomySign v = 1` and
`IsCylindricalDoubling (chainToOrthogonalCocycle v)`. -/
theorem miraQA_cylindricalSampleChain :
    let F := miraMap (-5 / 2) (-862501 / 1000000) (-2463746 / 1000000)
    let pts : Fin 12 → Fin 3 → ℝ := fun k ↦ scaledVec3 (miraQA_chainX0 k)
    Function.Injective pts ∧
      (∀ k, (F^[5]) (pts k) ≠ pts k) ∧
      ∃ (v : Fin 12 → EuclideanSpace ℝ (Fin 3)) (eigDbl : Fin 12 → ℝ),
        (∀ k, eigDbl k ∈ Set.Ioo (-1 : ℝ) (-95 / 100)) ∧
          (∀ k, v k ≠ 0) ∧
          (∀ k, Dynamics.jacobianMatrix (F^[5]) (pts k) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
          chainHolonomySign v = 1 ∧
          IsCylindricalDoubling (chainToOrthogonalCocycle v) := by
  intro F pts
  have ha : (ivOfRat (-5) 2).mem ivScaleNat (-5 / 2 : ℝ) := by
    simpa using ivOfRat_mem (-5) (by decide : 0 < 2)
  have hb : (ivOfRat (-862501) 1000000).mem ivScaleNat (-862501 / 1000000 : ℝ) := by
    simpa using ivOfRat_mem (-862501) (by decide : 0 < 1000000)
  have hc : (ivOfRat (-2463746) 1000000).mem ivScaleNat (-2463746 / 1000000 : ℝ) := by
    simpa using ivOfRat_mem (-2463746) (by decide : 0 < 1000000)
  have hinj : Function.Injective pts := fun i j hij ↦ by
    by_contra hne
    have h0 := congrFun hij 0
    simp only [pts, scaledVec3_apply] at h0
    have h0' : (miraQA_chainX0 i 0 : ℝ) = miraQA_chainX0 j 0 :=
      (div_left_inj₀ ivScale_real_ne_zero).mp h0
    exact miraQA_chainX0_inj_ok i j hne (Int.cast_injective h0')
  have hst : ∀ k : Fin 12,
      (miraQASampleSt k).1.mem ((F^[5]) (pts k)) ∧
        (miraQASampleSt k).2.mem (Dynamics.jacobianMatrix (F^[5]) (pts k)) := fun k ↦ by
    have hmem := miraIterFast_mem ha hb hc 5 (ScaledVec3.ofScaled_mem (miraQA_chainX0 k))
      ScaledMat3.id_mem
    simpa [F, pts, miraQASampleSt] using hmem
  have hne5 : ∀ k : Fin 12, (F^[5]) (pts k) ≠ pts k := fun k ↦
    ScaledVec3.ne_of_sub_absMinMax_pos (hst k).1 (ScaledVec3.ofScaled_mem (miraQA_chainX0 k))
      (miraQA_chain_checks k).1
  have hm1_eq : ((-ivScale : ℤ) : ℝ) / ivScale = -1 := by norm_num [ivScale_def]
  have hm95_eq : ((-9500000000000000000000 : ℤ) : ℝ) / ivScale = -95 / 100 := by
    norm_num [ivScale_def]
  have hex_dbl : ∀ k : Fin 12, ∃ d ∈ Set.Ioo (-1 : ℝ) (-95 / 100),
      (Dynamics.jacobianMatrix (F^[5]) (pts k)).charpoly.eval d = 0 := fun k ↦ by
    obtain ⟨d, hd, hzd⟩ := ivCharpoly_root_Ioo_neg_pos (hst k).2 (by decide)
      (miraQA_chain_checks k).2.1 (miraQA_chain_checks k).2.2.1
    rw [hm1_eq, hm95_eq] at hd
    exact ⟨d, hd, hzd⟩
  let eigDbl : Fin 12 → ℝ := fun k ↦ (hex_dbl k).choose
  have hd_spec : ∀ k : Fin 12, eigDbl k ∈ Set.Ioo (-1 : ℝ) (-95 / 100) ∧
      (Dynamics.jacobianMatrix (F^[5]) (pts k)).charpoly.eval (eigDbl k) = 0 :=
    fun k ↦ (hex_dbl k).choose_spec
  have hd_mem : ∀ k : Fin 12, miraQADblIv.mem ivScaleNat (eigDbl k) := fun k ↦ by
    rw [ScaledInterval.mem_def]
    have hIoo := (hd_spec k).1
    rw [← hm1_eq, ← hm95_eq] at hIoo
    exact ⟨hIoo.1.le, hIoo.2.le⟩
  let v : Fin 12 → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 (adjCol1 (Dynamics.jacobianMatrix (F^[5]) (pts k)) (eigDbl k))
  have hv_mem : ∀ k : Fin 12, (miraQAVBox k).mem (v k).ofLp :=
    fun k ↦ adjCol1_mem (hst k).2 (hd_mem k)
  have hv_ne : ∀ k : Fin 12, v k ≠ 0 := fun k hk ↦
    ScaledVec3.ne_zero_of_absMinMax_pos (hv_mem k) (miraQA_chain_checks k).2.2.2.1
      (congrArg WithLp.ofLp hk)
  have hv_eig : ∀ k : Fin 12,
      Dynamics.jacobianMatrix (F^[5]) (pts k) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp :=
    fun k ↦ adjCol1_mulVec (hd_spec k).2
  have hinner_pos : ∀ k : Fin 12, 0 ≤ inner ℝ (v k) (v (k + 1)) := fun k ↦
    (pos_of_iv_lo_pos (ScaledVec3.dot_mem_inner (hv_mem k) (hv_mem (k + 1)))
      (miraQA_chain_checks k).2.2.2.2).le
  have hhol : chainHolonomySign v = 1 := chainHolonomySign_eq_one_of_forall_pos_inner hinner_pos
  exact ⟨hinj, hne5, v, eigDbl, fun k ↦ (hd_spec k).1, hv_ne, hv_eig, hhol,
    (isCylindricalDoubling_chainToOrthogonalCocycle_iff v).mpr hhol⟩

end Papers.arxiv_2509_12943
