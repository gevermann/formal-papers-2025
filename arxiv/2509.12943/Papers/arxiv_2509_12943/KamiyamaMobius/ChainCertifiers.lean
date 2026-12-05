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
public import Papers.arxiv_2509_12943.KamiyamaMobius.Certifiers
public import Papers.arxiv_2509_12943.KamiyamaMobius.Engine
public import Papers.arxiv_2509_12943.KamiyamaMobius.Map

/-!
# Doubling-Chain Holonomy and MVT Exclusion Certifiers for the 3D Möbius Kamiyama Map

This module provides the kernel-reducible (`decide`) cofactor-chain holonomy, O(1)-depth stepwise
10-point resonant and `N`-point quasiperiodic doubling-chain certifiers, and MVT fixed-point
exclusion certifiers for `kamiyamaMobiusMap` and `kamiyamaMobiusMapPrinted` on `ScaledInterval`,
`ScaledVec3`, and `ScaledMat3` under standard Lean axioms, reusing
`CertifiedOrbits.{Basic,Spectral}`.

## Main declarations

* **Interval cofactor holonomy**: `ivCofactorVec01`.
* **O(1)-depth stepwise chain & MVT certifiers**: `kamiyamaMobCheckOrbitBoxes5`,
  `kamiyamaMobCheckDoublingChain10Steps`, `certify_kamiyamaMob_periodic_doublingChain_steps`,
  `kamiyamaMobCheckSampleChainSteps`, `certify_kamiyamaMob_sample_doublingChain_steps`,
  `kamiyamaMobPrintedCheckMVTChain`, `not_isFixedPt_kamiyamaMobPrinted_ball_of_mvtChain`.
* **Legacy recursive chain & MVT certifiers**: `kamiyamaMobChain10Check`,
  `certify_kamiyamaMob_periodic_doublingChain`, `kamiyamaMobSampleChainCheck`,
  `certify_kamiyamaMob_sample_doublingChain`, `kamiyamaMobPointNotPeriodCheck`,
  `not_isFixedPt_kamiyamaMob_point_of_check`, `kamiyamaMobPrintedMVTCheck`,
  `not_isFixedPt_kamiyamaMobPrinted_ball_of_mvtCheck`.

## Source correspondence

* Specification file: `main.tex`.
* Sections 5.3 & 5.4 (Möbius doubling chains):
  `certify_kamiyamaMob_periodic_doublingChain_steps`,
  `certify_kamiyamaMob_sample_doublingChain_steps`.
* Section 4.2 (Eq. (3) Erratum 3 nonlinear exclusion):
  `not_isFixedPt_kamiyamaMobPrinted_ball_of_mvtChain`.

## Formalization Notes

None (Erratum 3 is documented in `KamiyamaMobius/Map.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Matrix Set

/-- Interval cofactor vector from rows `0` and `1` of `M - lamIv • 1`. -/
def ivCofactorVec01 (M : ScaledMat3) (lamIv : ScaledInterval) : ScaledVec3 :=
  ⟨(M.r0.x1.mul ivScaleNat M.r1.x2).sub (M.r0.x2.mul ivScaleNat (M.r1.x1.sub lamIv)),
   (M.r0.x2.mul ivScaleNat M.r1.x0).sub ((M.r0.x0.sub lamIv).mul ivScaleNat M.r1.x2),
   ((M.r0.x0.sub lamIv).mul ivScaleNat (M.r1.x1.sub lamIv)).sub
     (M.r0.x1.mul ivScaleNat M.r1.x0)⟩

private lemma ivCofactorVec01_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {lamIv : ScaledInterval} {lam : ℝ} (hM : M.mem A) (hlam : lamIv.mem ivScaleNat lam) :
    (ivCofactorVec01 M lamIv).mem (cofactorVec01 A lam) := by
  rw [ScaledVec3.mem_def, cofactorVec01_def]
  exact ⟨ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.2.2)
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.2 (ScaledInterval.mem_sub hM.2.1.2.1 hlam)),
    ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.2 hM.2.1.1)
      (ScaledInterval.mem_mul ivScaleNat_pos (ScaledInterval.mem_sub hM.1.1 hlam) hM.2.1.2.2),
    ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos
      (ScaledInterval.mem_sub hM.1.1 hlam) (ScaledInterval.mem_sub hM.2.1.2.1 hlam))
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.1)⟩

private lemma iterate_fixedPt_comm {α : Type*} {f : α → α} {x : α} (p n : ℕ)
    (hx : Function.IsFixedPt (f^[p]) x) : (f^[p]) ((f^[n]) x) = (f^[n]) x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx.eq]

private lemma injective_of_lt_ne {N : ℕ} {α : Type*} {f : Fin N → α}
    (hsep : ∀ {a b : Fin N}, a.1 < b.1 → f a ≠ f b) : Function.Injective f := fun k l hkl ↦ by
  rcases lt_trichotomy k.1 l.1 with hlt | heq | hgt
  · exact False.elim (hsep hlt hkl)
  · exact Fin.ext heq
  · exact False.elim (hsep hgt hkl.symm)

private theorem chainHolonomySign_eq_neg_one_of_scaledVec3 {N : ℕ} [NeZero N]
    {W : Fin N → ScaledVec3} {v : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hW : ∀ k, (W k).mem (v k).ofLp)
    (hprod : finProdInt N (fun k ↦ (W k).stepSign (W (k + 1))) = -1) :
    chainHolonomySign v = -1 := by
  rw [finProdInt_eq_prod] at hprod
  have hstep : ∀ k : Fin N, innerSign (v k) (v (k + 1)) =
      ((W k).stepSign (W (k + 1)) : ℝ) := fun k ↦ by
    have hnz : (W k).stepSign (W (k + 1)) ≠ 0 := fun h0 ↦ by
      have : (∏ j : Fin N, (W j).stepSign (W (j + 1))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      omega
    have hmem := ScaledVec3.dot_mem_inner (hW k) (hW (k + 1))
    have hstep_def : (W k).stepSign (W (k + 1)) =
        if 0 < ((W k).dot (W (k + 1))).lo then 1
        else if ((W k).dot (W (k + 1))).hi < 0 then -1 else 0 := rfl
    rw [hstep_def] at hnz ⊢; split_ifs at hnz ⊢ with hlo hhi
    · rw [innerSign_of_nonneg (pos_of_iv_lo_pos hmem hlo).le]; norm_num
    · rw [innerSign_of_neg (neg_of_iv_hi_neg hmem hhi)]; norm_num
    · exact False.elim (hnz rfl)
  rw [chainHolonomySign_def]
  calc ∏ k : Fin N, innerSign (v k) (v (k + 1))
      = ∏ k : Fin N, ((W k).stepSign (W (k + 1)) : ℝ) := Finset.prod_congr rfl fun k _ ↦ hstep k
    _ = ((∏ k : Fin N, (W k).stepSign (W (k + 1)) : ℤ) : ℝ) := by push_cast; rfl
    _ = -1 := by rw [hprod]; norm_num

/-- Stepwise 5-orbit box check (`0..4`) avoiding deep recursion across chains. -/
def kamiyamaMobCheckOrbitBoxes5 (cf : KamiyamaMobIvCoeffs) (x0 : Fin 3 → ℤ) (delta : ℤ)
    (seq : Fin 5 → ScaledVec3) : Bool :=
  decide (seq 0 = ScaledVec3.ball x0 delta) &&
    finAllBool 4 fun k ↦
      decide (kamiyamaMobGenStepVecIv false cf (seq ⟨k.1, by omega⟩) = seq ⟨k.1 + 1, by omega⟩)

private lemma kamiyamaMobOrbitBoxes5_mem {cf : KamiyamaMobIvCoeffs} {R θDeg E : ℝ}
    (hcf : kamiyamaMobCoeffsMem cf R θDeg E) {x0 : Fin 3 → ℤ} {delta : ℤ} (hdel : 0 ≤ delta)
    {seq : Fin 5 → ScaledVec3} (hseq : kamiyamaMobCheckOrbitBoxes5 cf x0 delta seq = true)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)) :
    ∀ k : Fin 5, (seq k).mem (((kamiyamaMobiusMap R θDeg E)^[k.1]) x) := by
  simp only [kamiyamaMobCheckOrbitBoxes5, Bool.and_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hseq
  have aux : ∀ (j : ℕ) (hj : j < 5),
      (seq ⟨j, hj⟩).mem (((kamiyamaMobiusMap R θDeg E)^[j]) x) := by
    intro j; induction j with
    | zero =>
        intro _; rw [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl, hseq.1, Function.iterate_zero]
        exact (mem_closedBall_scaledVec3_iff_ball hdel).mp hx
    | succ i ih =>
        intro hj; have hi := hseq.2 ⟨i, by omega⟩; rw [Function.iterate_succ_apply', ← hi]
        rw [← kamiyamaMobGenMap_false R θDeg E]
        exact kamiyamaMobGenStepVecIv_mem false hcf (ih (by omega))
  intro k; exact aux k.1 k.2

/-- O(1)-depth stepwise certifier for a 10-point interleaved Möbius doubling chain. -/
def kamiyamaMobCheckDoublingChain10Steps (cf : KamiyamaMobIvCoeffs)
    (nodeX0 saddleX0 : Fin 3 → ℤ) (delta : ℤ) (pSeq qSeq : Fin 5 → ScaledVec3)
    (jacSt : Fin 10 → Fin 6 → ScaledVec3 × ScaledMat3)
    (pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi : ℤ) : Bool :=
  let vk (k : Fin 10) : ScaledVec3 :=
    if k.1 % 2 = 0 then pSeq ⟨k.1 / 2, by omega⟩ else qSeq ⟨k.1 / 2, by omega⟩
  let dLo (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblLo else qDblLo
  let dHi (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblHi else qDblHi
  let Wk := tab10 fun k ↦ ivCofactorVec01 (jacSt k 5).2 ⟨dLo k, dHi k⟩
  decide (0 < radLo) && decide (radLo < radHi) && decide (radHi ≤ tanLo) &&
    decide (tanLo < tanHi) &&
    kamiyamaMobCheckOrbitBoxes5 cf nodeX0 delta pSeq &&
    kamiyamaMobCheckOrbitBoxes5 cf saddleX0 delta qSeq &&
    finAllBool 10 (fun k ↦
      let J := (jacSt k 5).2
      decide (jacSt k 0 = (vk k, ScaledMat3.id)) &&
        finAllBool 5 (fun j ↦
          decide (kamiyamaMobGenStepIv false cf (jacSt k j.castSucc) = jacSt k j.succ)) &&
        decide (dLo k < dHi k) && decide (dHi k ≤ radLo) && decide (dHi k < 0) &&
        decide ((J.charpolyAt (ivOfScaled (dLo k))).hi < 0) &&
        decide (0 < (J.charpolyAt (ivOfScaled (dHi k))).lo) &&
        decide (0 < (J.charpolyAt (ivOfScaled radLo)).lo) &&
        decide ((J.charpolyAt (ivOfScaled radHi)).hi < 0) &&
        decide ((J.charpolyAt (ivOfScaled tanLo)).hi < 0) &&
        decide (0 < (J.charpolyAt (ivOfScaled tanHi)).lo) &&
        decide (0 < (get10 Wk k).absMinMax) &&
        finAllBool 10 (fun l ↦
          decide (l.1 ≤ k.1) || decide (0 < ((vk k).sub (vk l)).absMinMax))) &&
    decide (finProdInt 10 (fun k ↦ (get10 Wk k).stepSign (get10 Wk (k + 1))) = -1)

/-- O(1)-depth stepwise certification of a 10-point resonant Möbius doubling chain on
`interleavedOrbit10 f pNode qSaddle`. -/
theorem certify_kamiyamaMob_periodic_doublingChain_steps {rNum : ℤ} {rDen : ℕ} {thNum : ℤ}
    {thDen : ℕ} {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hcf : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true)
    {nodeX0 saddleX0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta)
    {pNode qSaddle : Fin 3 → ℝ}
    (hpB : pNode ∈ Metric.closedBall (scaledVec3 nodeX0) ((delta : ℝ) / ivScale))
    (hpF : Function.IsFixedPt ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
      ((eNum : ℝ) / eDen))^[5]) pNode)
    (hqB : qSaddle ∈ Metric.closedBall (scaledVec3 saddleX0) ((delta : ℝ) / ivScale))
    (hqF : Function.IsFixedPt ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
      ((eNum : ℝ) / eDen))^[5]) qSaddle)
    {pSeq qSeq : Fin 5 → ScaledVec3} {jacSt : Fin 10 → Fin 6 → ScaledVec3 × ScaledMat3}
    {pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi : ℤ}
    (hchk : kamiyamaMobCheckDoublingChain10Steps cf nodeX0 saddleX0 delta pSeq qSeq jacSt
      pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi = true) :
    let f := kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)
    let pts := interleavedOrbit10 f pNode qSaddle
    Function.Injective pts ∧
      ∃ (v : Fin 10 → EuclideanSpace ℝ (Fin 3)) (eigDbl eigRad eigTan : Fin 10 → ℝ),
        IsDiscreteDoublingChain f 5 pts v eigDbl eigRad eigTan ∧ (∀ k, 0 < eigRad k) ∧
        chainHolonomySign v = -1 ∧ IsMobiusDoubling (chainToOrthogonalCocycle v) ∧
        ¬ GardiniSushkoPrediction v eigRad := by
  intro f pts
  obtain ⟨_, _, hcfm⟩ := kamiyamaMobCoeffsMem_of_check hcf
  let vk (k : Fin 10) : ScaledVec3 :=
    if k.1 % 2 = 0 then pSeq ⟨k.1 / 2, by omega⟩ else qSeq ⟨k.1 / 2, by omega⟩
  let dLo (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblLo else qDblLo
  let dHi (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblHi else qDblHi
  let Wk (k : Fin 10) : ScaledVec3 := ivCofactorVec01 (jacSt k 5).2 ⟨dLo k, dHi k⟩
  simp only [kamiyamaMobCheckDoublingChain10Steps, Bool.and_eq_true, Bool.or_eq_true,
    finAllBool_eq_true_iff, decide_eq_true_eq, get10_tab10] at hchk
  rcases hchk with
    ⟨⟨⟨⟨⟨⟨⟨hrad0, hrad12⟩, hrad_tan⟩, htan12⟩, hpSeq⟩, hqSeq⟩, hall⟩, hprod⟩
  have hS := ivScale_real_pos
  have hpts_fp : ∀ k : Fin 10, (f^[5]) (pts k) = pts k := fun k ↦ by
    dsimp [pts]; rw [interleavedOrbit10_def]; split_ifs
    · exact iterate_fixedPt_comm 5 (k.1 / 2) hpF
    · exact iterate_fixedPt_comm 5 (k.1 / 2) hqF
  have hp_mem := kamiyamaMobOrbitBoxes5_mem hcfm hdelta hpSeq hpB
  have hq_mem := kamiyamaMobOrbitBoxes5_mem hcfm hdelta hqSeq hqB
  have hvk_mem : ∀ k : Fin 10, (vk k).mem (pts k) := fun k ↦ by
    dsimp [vk, pts]; rw [interleavedOrbit10_def]; split_ifs
    · exact hp_mem ⟨k.1 / 2, by omega⟩
    · exact hq_mem ⟨k.1 / 2, by omega⟩
  have hJk_mem : ∀ k : Fin 10,
      (jacSt k 5).2.mem (Dynamics.jacobianMatrix (f^[5]) (pts k)) := fun k ↦ by
    dsimp [f, pts]; rw [← kamiyamaMobGenMap_false]
    exact (kamiyamaMobJacChain_mem false hcfm (hvk_mem k)
      (hall k).1.1.1.1.1.1.1.1.1.1.1.1 (hall k).1.1.1.1.1.1.1.1.1.1.1.2 5 le_rfl).2
  have hinj : Function.Injective pts := injective_of_lt_ne fun {a b} hab hEq ↦ by
    have hsep : 0 < ((vk a).sub (vk b)).absMinMax := by
      rcases (hall a).2 b with hle | h0
      · omega
      · exact h0
    have hsub := ScaledVec3.sub_mem (hvk_mem a) (hvk_mem b); rw [hEq, sub_self] at hsub
    obtain ⟨i, hi⟩ := (vk a |>.sub (vk b)).exists_absMinMax_le_of_mem hsub
    have hpos : (0 : ℝ) < (((vk a).sub (vk b)).absMinMax : ℝ) / ivScale :=
      div_pos (by exact_mod_cast hsep) hS
    simp only [Pi.zero_apply, abs_zero] at hi; linarith
  have hex_mult : ∀ k : Fin 10,
      ∃ r₁ ∈ Set.Ioo ((dLo k : ℝ) / ivScale) ((dHi k : ℝ) / ivScale),
        ∃ r₂ ∈ Set.Ioo ((radLo : ℝ) / ivScale) ((radHi : ℝ) / ivScale),
          ∃ r₃ ∈ Set.Ioo ((tanLo : ℝ) / ivScale) ((tanHi : ℝ) / ivScale),
            HasThreeRealMultipliers f 5 (pts k) r₁ r₂ r₃ := fun k ↦ by
    rcases (hall k).1 with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd1⟩, hd_le⟩, _⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, _⟩
    exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) (hpts_fp k)
      (differentiable_kamiyamaMobiusMap_iterate _ _ _ 5 (pts k)) (hJk_mem k)
      hd1 hd_le hrad12 hrad_tan htan12 hs1 hs2 hs3 hs4 hs5 hs6
  let eigDbl : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose
  let eigRad : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose_spec.2.choose
  let eigTan : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose_spec.2.choose_spec.2.choose
  let v : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 (cofactorVec01 (Dynamics.jacobianMatrix (f^[5]) (pts k)) (eigDbl k))
  have hdbl_mem (k : Fin 10) := (hex_mult k).choose_spec.1
  have hrad_mem (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.1
  have htan_mem (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.2.choose_spec.1
  have hmult (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.2.choose_spec.2
  have hroot (k : Fin 10) :
      (Dynamics.jacobianMatrix (f^[5]) (pts k)).charpoly.eval (eigDbl k) = 0 := by
    rw [(hmult k).2.2.2]; simp [eigDbl]
  have hW_mem : ∀ k : Fin 10, (Wk k).mem (v k).ofLp := fun k ↦
    ivCofactorVec01_mem (hJk_mem k) (mem_iv_of_Ioo_scaled (hdbl_mem k))
  have hhol : chainHolonomySign v = -1 := chainHolonomySign_eq_neg_one_of_scaledVec3 hW_mem hprod
  have hrad_pos : ∀ k : Fin 10, 0 < eigRad k := fun k ↦
    (div_pos (by exact_mod_cast hrad0) hS).trans (hrad_mem k).1
  have hdbl_lt_rad : ∀ k : Fin 10, eigDbl k < eigRad k := fun k ↦
    ((hdbl_mem k).2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (hall k).1.1.1.1.1.1.1.1.1.2) hS.le)).trans
      (hrad_mem k).1
  have hrad_lt_tan : ∀ k : Fin 10, eigRad k < eigTan k := fun k ↦
    ((hrad_mem k).2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hrad_tan) hS.le)).trans (htan_mem k).1
  have htan_pos : ∀ k : Fin 10, 0 < eigTan k := fun k ↦ (hrad_pos k).trans (hrad_lt_tan k)
  refine ⟨hinj, v, eigDbl, eigRad, eigTan, ⟨by decide, hpts_fp,
    fun k ↦ (Wk k).vec_ne_zero (hW_mem k) (hall k).1.2,
    fun k ↦ mulVec_cofactorVec01_eq_smul (hroot k),
    fun k ↦ (hdbl_mem k).2.trans
      (div_neg_of_neg_of_pos (by exact_mod_cast (hall k).1.1.1.1.1.1.1.1.2) hS),
    htan_pos, hmult,
    fun k ↦ ⟨(hdbl_lt_rad k).ne', (hrad_lt_tan k).ne,
      ((hdbl_lt_rad k).trans (hrad_lt_tan k)).ne'⟩,
    fun k ↦ by rw [abs_of_pos (hrad_pos k)]; exact hrad_lt_tan k,
    fun k ↦ (hrad_pos k).ne'⟩,
    hrad_pos, hhol, (isMobiusDoubling_chainToOrthogonalCocycle_iff v).mpr hhol,
    not_gardiniSushkoPrediction_of_mobius_pos_rad hhol hrad_pos⟩

/-- Decidable certifier for a 10-point interleaved Möbius doubling chain around `nodeX0` and
`saddleX0` with pairwise separated points, positive third multipliers, and Möbius holonomy `-1`.
-/
def kamiyamaMobChain10Check (cf : KamiyamaMobIvCoeffs) (nodeX0 saddleX0 : Fin 3 → ℤ)
    (delta : ℤ) (pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi : ℤ) : Bool :=
  let vk (k : Fin 10) : ScaledVec3 :=
    let base := ScaledVec3.ball (if k.1 % 2 = 0 then nodeX0 else saddleX0) delta
    kamiyamaMobGenIterVecIv false cf (k.1 / 2) base
  let Jk (k : Fin 10) : ScaledMat3 :=
    (kamiyamaMobGenIterIv false cf 5 (vk k, ScaledMat3.id)).2
  let dLo (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblLo else qDblLo
  let dHi (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblHi else qDblHi
  let Wk (k : Fin 10) : ScaledVec3 := ivCofactorVec01 (Jk k) ⟨dLo k, dHi k⟩
  decide (0 < radLo) && decide (radLo < radHi) && decide (radHi ≤ tanLo) &&
    decide (tanLo < tanHi) &&
    finAllBool 10 (fun k ↦
      let J := Jk k
      decide (dLo k < dHi k) && decide (dHi k ≤ radLo) && decide (dHi k < 0) &&
        decide ((J.charpolyAt (ivOfScaled (dLo k))).hi < 0) &&
        decide (0 < (J.charpolyAt (ivOfScaled (dHi k))).lo) &&
        decide (0 < (J.charpolyAt (ivOfScaled radLo)).lo) &&
        decide ((J.charpolyAt (ivOfScaled radHi)).hi < 0) &&
        decide ((J.charpolyAt (ivOfScaled tanLo)).hi < 0) &&
        decide (0 < (J.charpolyAt (ivOfScaled tanHi)).lo) &&
        decide (0 < (Wk k).absMinMax) &&
        finAllBool 10 (fun l ↦
          decide (l.1 ≤ k.1) || decide (0 < ((vk k).sub (vk l)).absMinMax))) &&
    decide (finProdInt 10 (fun k ↦ (Wk k).stepSign (Wk (k + 1))) = -1)

/-- Certifies a 10-point resonant Möbius doubling chain on `interleavedOrbit10 f pNode qSaddle`
with `Function.Injective pts`, strictly positive third/radial multipliers, and refutation of
`GardiniSushkoPrediction`. -/
theorem certify_kamiyamaMob_periodic_doublingChain {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true)
    {nodeX0 saddleX0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta)
    {pNode qSaddle : Fin 3 → ℝ}
    (hpB : pNode ∈ Metric.closedBall (scaledVec3 nodeX0) ((delta : ℝ) / ivScale))
    (hpF : Function.IsFixedPt ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
      ((eNum : ℝ) / eDen))^[5]) pNode)
    (hqB : qSaddle ∈ Metric.closedBall (scaledVec3 saddleX0) ((delta : ℝ) / ivScale))
    (hqF : Function.IsFixedPt ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
      ((eNum : ℝ) / eDen))^[5]) qSaddle)
    {pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi : ℤ}
    (hchk : kamiyamaMobChain10Check (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen)
      nodeX0 saddleX0 delta pDblLo pDblHi qDblLo qDblHi radLo radHi tanLo tanHi = true) :
    let f := kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)
    let pts := interleavedOrbit10 f pNode qSaddle
    Function.Injective pts ∧
      ∃ (v : Fin 10 → EuclideanSpace ℝ (Fin 3)) (eigDbl eigRad eigTan : Fin 10 → ℝ),
        IsDiscreteDoublingChain f 5 pts v eigDbl eigRad eigTan ∧ (∀ k, 0 < eigRad k) ∧
        chainHolonomySign v = -1 ∧ IsMobiusDoubling (chainToOrthogonalCocycle v) ∧
        ¬ GardiniSushkoPrediction v eigRad := by
  intro f pts
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  let cf := kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen
  let vk (k : Fin 10) : ScaledVec3 :=
    let base := ScaledVec3.ball (if k.1 % 2 = 0 then nodeX0 else saddleX0) delta
    kamiyamaMobGenIterVecIv false cf (k.1 / 2) base
  let Jk (k : Fin 10) : ScaledMat3 :=
    (kamiyamaMobGenIterIv false cf 5 (vk k, ScaledMat3.id)).2
  let dLo (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblLo else qDblLo
  let dHi (k : Fin 10) : ℤ := if k.1 % 2 = 0 then pDblHi else qDblHi
  let Wk (k : Fin 10) : ScaledVec3 := ivCofactorVec01 (Jk k) ⟨dLo k, dHi k⟩
  simp only [kamiyamaMobChain10Check, Bool.and_eq_true, Bool.or_eq_true, finAllBool_eq_true_iff,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hrad0, hrad12⟩, hrad_tan⟩, htan12⟩, hall⟩, hprod⟩
  have hS := ivScale_real_pos
  have hpts_fp : ∀ k : Fin 10, (f^[5]) (pts k) = pts k := fun k ↦ by
    dsimp [pts]; rw [interleavedOrbit10_def]; split_ifs
    · exact iterate_fixedPt_comm 5 (k.1 / 2) hpF
    · exact iterate_fixedPt_comm 5 (k.1 / 2) hqF
  have hvk_mem : ∀ k : Fin 10, (vk k).mem (pts k) := fun k ↦ by
    dsimp [vk, pts]; rw [interleavedOrbit10_def]; split_ifs
    · exact kamiyamaMobIterVec_mem_ball hcf (k.1 / 2) hdelta hpB
    · exact kamiyamaMobIterVec_mem_ball hcf (k.1 / 2) hdelta hqB
  have hJk_mem : ∀ k : Fin 10, (Jk k).mem (Dynamics.jacobianMatrix (f^[5]) (pts k)) :=
    fun k ↦ kamiyamaMobIter_mem_box hcf 5 (hvk_mem k)
  have hinj : Function.Injective pts := injective_of_lt_ne fun {a b} hab hEq ↦ by
    have hsep : 0 < ((vk a).sub (vk b)).absMinMax := by
      rcases (hall a).2 b with hle | h0
      · omega
      · exact h0
    have hsub := ScaledVec3.sub_mem (hvk_mem a) (hvk_mem b); rw [hEq, sub_self] at hsub
    obtain ⟨i, hi⟩ := (vk a |>.sub (vk b)).exists_absMinMax_le_of_mem hsub
    have hpos : (0 : ℝ) < (((vk a).sub (vk b)).absMinMax : ℝ) / ivScale :=
      div_pos (by exact_mod_cast hsep) hS
    simp only [Pi.zero_apply, abs_zero] at hi; linarith
  have hex_mult : ∀ k : Fin 10,
      ∃ r₁ ∈ Set.Ioo ((dLo k : ℝ) / ivScale) ((dHi k : ℝ) / ivScale),
        ∃ r₂ ∈ Set.Ioo ((radLo : ℝ) / ivScale) ((radHi : ℝ) / ivScale),
          ∃ r₃ ∈ Set.Ioo ((tanLo : ℝ) / ivScale) ((tanHi : ℝ) / ivScale),
            HasThreeRealMultipliers f 5 (pts k) r₁ r₂ r₃ := fun k ↦ by
    rcases (hall k).1 with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd1, hd_le⟩, _⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, _⟩
    exact hasThreeRealMultipliers_of_ivCharpoly6 (by decide) (hpts_fp k)
      (differentiable_kamiyamaMobiusMap_iterate _ _ _ 5 (pts k)) (hJk_mem k)
      hd1 hd_le hrad12 hrad_tan htan12 hs1 hs2 hs3 hs4 hs5 hs6
  let eigDbl : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose
  let eigRad : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose_spec.2.choose
  let eigTan : Fin 10 → ℝ := fun k ↦ (hex_mult k).choose_spec.2.choose_spec.2.choose
  let v : Fin 10 → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 (cofactorVec01 (Dynamics.jacobianMatrix (f^[5]) (pts k)) (eigDbl k))
  have hdbl_mem (k : Fin 10) := (hex_mult k).choose_spec.1
  have hrad_mem (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.1
  have htan_mem (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.2.choose_spec.1
  have hmult (k : Fin 10) := (hex_mult k).choose_spec.2.choose_spec.2.choose_spec.2
  have hroot (k : Fin 10) :
      (Dynamics.jacobianMatrix (f^[5]) (pts k)).charpoly.eval (eigDbl k) = 0 := by
    rw [(hmult k).2.2.2]; simp [eigDbl]
  have hW_mem : ∀ k : Fin 10, (Wk k).mem (v k).ofLp := fun k ↦
    ivCofactorVec01_mem (hJk_mem k) (mem_iv_of_Ioo_scaled (hdbl_mem k))
  have hhol : chainHolonomySign v = -1 := chainHolonomySign_eq_neg_one_of_scaledVec3 hW_mem hprod
  have hrad_pos : ∀ k : Fin 10, 0 < eigRad k := fun k ↦
    (div_pos (by exact_mod_cast hrad0) hS).trans (hrad_mem k).1
  have hdbl_lt_rad : ∀ k : Fin 10, eigDbl k < eigRad k := fun k ↦
    ((hdbl_mem k).2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (hall k).1.1.1.1.1.1.1.1.1.2) hS.le)).trans
      (hrad_mem k).1
  have hrad_lt_tan : ∀ k : Fin 10, eigRad k < eigTan k := fun k ↦
    ((hrad_mem k).2.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast hrad_tan) hS.le)).trans (htan_mem k).1
  have htan_pos : ∀ k : Fin 10, 0 < eigTan k := fun k ↦ (hrad_pos k).trans (hrad_lt_tan k)
  refine ⟨hinj, v, eigDbl, eigRad, eigTan, ⟨by decide, hpts_fp,
    fun k ↦ (Wk k).vec_ne_zero (hW_mem k) (hall k).1.2,
    fun k ↦ mulVec_cofactorVec01_eq_smul (hroot k),
    fun k ↦ (hdbl_mem k).2.trans
      (div_neg_of_neg_of_pos (by exact_mod_cast (hall k).1.1.1.1.1.1.1.1.2) hS),
    htan_pos, hmult,
    fun k ↦ ⟨(hdbl_lt_rad k).ne', (hrad_lt_tan k).ne,
      ((hdbl_lt_rad k).trans (hrad_lt_tan k)).ne'⟩,
    fun k ↦ by rw [abs_of_pos (hrad_pos k)]; exact hrad_lt_tan k,
    fun k ↦ (hrad_pos k).ne'⟩,
    hrad_pos, hhol, (isMobiusDoubling_chainToOrthogonalCocycle_iff v).mpr hhol,
    not_gardiniSushkoPrediction_of_mobius_pos_rad hhol hrad_pos⟩

/-- O(1)-depth stepwise certifier for an `N`-point quasiperiodic sample chain with distinct
points, non-periodicity, negative doubling eigenvalues, and Möbius holonomy `-1`. -/
def kamiyamaMobCheckSampleChainSteps {N : ℕ} [NeZero N] (cf : KamiyamaMobIvCoeffs) (p : ℕ)
    (x0 : Fin N → Fin 3 → ℤ) (dblLo dblHi : Fin N → ℤ)
    (st : Fin N → Fin (p + 1) → ScaledVec3 × ScaledMat3) : Bool :=
  let last : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let Wk (k : Fin N) : ScaledVec3 := ivCofactorVec01 (st k last).2 ⟨dblLo k, dblHi k⟩
  finAllBool N (fun k ↦
    let fx := (st k last).1; let J := (st k last).2
    decide (st k 0 = (ScaledVec3.ofScaled (x0 k), ScaledMat3.id)) &&
      finAllBool p (fun j ↦
        decide (kamiyamaMobGenStepIv false cf (st k j.castSucc) = st k j.succ)) &&
      decide (0 < (fx.sub (ScaledVec3.ofScaled (x0 k))).absMinMax) &&
      decide (dblLo k < dblHi k) && decide (dblHi k < 0) &&
      decide ((J.charpolyAt (ivOfScaled (dblLo k))).hi < 0) &&
      decide (0 < (J.charpolyAt (ivOfScaled (dblHi k))).lo) &&
      decide (0 < (Wk k).absMinMax) &&
      finAllBool N (fun l ↦ decide (l.1 ≤ k.1) ||
        decide (x0 k 0 ≠ x0 l 0 ∨ x0 k 1 ≠ x0 l 1 ∨ x0 k 2 ≠ x0 l 2))) &&
    decide (finProdInt N (fun k ↦ (Wk k).stepSign (Wk (k + 1))) = -1)

/-- O(1)-depth stepwise certification of an `N`-point quasiperiodic sample chain
`pts k = scaledVec3 (x0 k)`. -/
theorem certify_kamiyamaMob_sample_doublingChain_steps {N : ℕ} [NeZero N] {rNum : ℤ} {rDen : ℕ}
    {thNum : ℤ} {thDen : ℕ} {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hcf : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true)
    (p : ℕ) (x0 : Fin N → Fin 3 → ℤ) (dblLo dblHi : Fin N → ℤ)
    (st : Fin N → Fin (p + 1) → ScaledVec3 × ScaledMat3)
    (hchk : kamiyamaMobCheckSampleChainSteps cf p x0 dblLo dblHi st = true) :
    let f := kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)
    let pts : Fin N → Fin 3 → ℝ := fun k ↦ scaledVec3 (x0 k)
    Function.Injective pts ∧ (∀ k, (f^[p]) (pts k) ≠ pts k) ∧
      ∃ (v : Fin N → EuclideanSpace ℝ (Fin 3)) (eigDbl : Fin N → ℝ),
        (∀ k, eigDbl k ∈ Set.Ioo ((dblLo k : ℝ) / ivScale) ((dblHi k : ℝ) / ivScale)) ∧
        (∀ k, eigDbl k < 0) ∧ (∀ k, v k ≠ 0) ∧
        (∀ k, Dynamics.jacobianMatrix (f^[p]) (pts k) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
        chainHolonomySign v = -1 ∧ IsMobiusDoubling (chainToOrthogonalCocycle v) := by
  intro f pts
  obtain ⟨_, _, hcfm⟩ := kamiyamaMobCoeffsMem_of_check hcf
  let last : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let Wk (k : Fin N) : ScaledVec3 := ivCofactorVec01 (st k last).2 ⟨dblLo k, dblHi k⟩
  simp only [kamiyamaMobCheckSampleChainSteps, Bool.and_eq_true, Bool.or_eq_true,
    finAllBool_eq_true_iff, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hall, hprod⟩
  have hS := ivScale_real_pos
  have hinj : Function.Injective pts := injective_of_lt_ne fun {a b} hab hEq ↦ by
    have hcoord : ∀ i : Fin 3, x0 a i = x0 b i := fun i ↦ by
      have hi := congrFun hEq i; simp only [pts, scaledVec3_apply] at hi
      exact_mod_cast (div_left_inj₀ ivScale_real_ne_zero).mp hi
    rcases (hall a).2 b with hle | hne
    · omega
    · rcases hne with h0 | h1 | h2; exacts [h0 (hcoord 0), h1 (hcoord 1), h2 (hcoord 2)]
  have hst_mem : ∀ k : Fin N, (st k last).1.mem ((f^[p]) (pts k)) ∧
      (st k last).2.mem (Dynamics.jacobianMatrix (f^[p]) (pts k)) := fun k ↦ by
    dsimp [f, pts, last]; rw [← kamiyamaMobGenMap_false]
    exact kamiyamaMobJacChain_mem false hcfm (ScaledVec3.ofScaled_mem (x0 k))
      (hall k).1.1.1.1.1.1.1.1 (hall k).1.1.1.1.1.1.1.2 p le_rfl
  have hne : ∀ k : Fin N, (f^[p]) (pts k) ≠ pts k := fun k ↦
    not_isFixedPt_of_scaledVec3 (hst_mem k).1 (ScaledVec3.ofScaled_mem (x0 k))
      (hall k).1.1.1.1.1.1.2
  have hex_dbl : ∀ k : Fin N, ∃ r ∈ Set.Ioo ((dblLo k : ℝ) / ivScale) ((dblHi k : ℝ) / ivScale),
      (Dynamics.jacobianMatrix (f^[p]) (pts k)).charpoly.eval r = 0 := fun k ↦ by
    rcases (hall k).1 with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hd1⟩, _⟩, hs1⟩, hs2⟩, _⟩
    exact ivCharpoly_root_Ioo_neg_pos (hst_mem k).2 hd1 hs1 hs2
  let eigDbl : Fin N → ℝ := fun k ↦ (hex_dbl k).choose
  let v : Fin N → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 (cofactorVec01 (Dynamics.jacobianMatrix (f^[p]) (pts k)) (eigDbl k))
  have hdbl_spec := fun k ↦ (hex_dbl k).choose_spec
  have hW_mem : ∀ k : Fin N, (Wk k).mem (v k).ofLp := fun k ↦
    ivCofactorVec01_mem (hst_mem k).2 (mem_iv_of_Ioo_scaled (hdbl_spec k).1)
  have hhol : chainHolonomySign v = -1 := chainHolonomySign_eq_neg_one_of_scaledVec3 hW_mem hprod
  refine ⟨hinj, hne, v, eigDbl, fun k ↦ (hdbl_spec k).1,
    fun k ↦ (hdbl_spec k).1.2.trans
      (div_neg_of_neg_of_pos (by exact_mod_cast (hall k).1.1.1.1.2) hS),
    fun k ↦ (Wk k).vec_ne_zero (hW_mem k) (hall k).1.2,
    fun k ↦ mulVec_cofactorVec01_eq_smul (hdbl_spec k).2,
    hhol, (isMobiusDoubling_chainToOrthogonalCocycle_iff v).mpr hhol⟩

/-- Decidable certifier for an `N`-point quasiperiodic sample chain with distinct points,
non-periodicity, negative doubling eigenvalues, and Möbius holonomy `-1`. -/
def kamiyamaMobSampleChainCheck {N : ℕ} [NeZero N] (cf : KamiyamaMobIvCoeffs) (p : ℕ)
    (x0 : Fin N → Fin 3 → ℤ) (dblLo dblHi : Fin N → ℤ) : Bool :=
  let st (k : Fin N) := kamiyamaMobGenIterIv false cf p (ScaledVec3.ofScaled (x0 k), ScaledMat3.id)
  let Wk (k : Fin N) : ScaledVec3 := ivCofactorVec01 (st k).2 ⟨dblLo k, dblHi k⟩
  finAllBool N (fun k ↦
    let fx := (st k).1; let J := (st k).2
    decide (0 < (fx.sub (ScaledVec3.ofScaled (x0 k))).absMinMax) &&
      decide (dblLo k < dblHi k) && decide (dblHi k < 0) &&
      decide ((J.charpolyAt (ivOfScaled (dblLo k))).hi < 0) &&
      decide (0 < (J.charpolyAt (ivOfScaled (dblHi k))).lo) &&
      decide (0 < (Wk k).absMinMax) &&
      finAllBool N (fun l ↦ decide (l.1 ≤ k.1) ||
        decide (x0 k 0 ≠ x0 l 0 ∨ x0 k 1 ≠ x0 l 1 ∨ x0 k 2 ≠ x0 l 2))) &&
    decide (finProdInt N (fun k ↦ (Wk k).stepSign (Wk (k + 1))) = -1)

/-- Certifies an `N`-point quasiperiodic sample chain `pts k = scaledVec3 (x0 k)` with distinct
points, no period-`p` fixed points, negative doubling eigenvalues `eigDbl k ∈ Ioo (dblLo k /
ivScale) (dblHi k / ivScale)` with nonzero eigenvectors `v k`, and Möbius holonomy `-1`. -/
theorem certify_kamiyamaMob_sample_doublingChain {N : ℕ} [NeZero N] {rNum : ℤ} {rDen : ℕ}
    {thNum : ℤ} {thDen : ℕ} {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true)
    (p : ℕ) (x0 : Fin N → Fin 3 → ℤ) (dblLo dblHi : Fin N → ℤ)
    (hchk : kamiyamaMobSampleChainCheck (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen)
      p x0 dblLo dblHi = true) :
    let f := kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen)
    let pts : Fin N → Fin 3 → ℝ := fun k ↦ scaledVec3 (x0 k)
    Function.Injective pts ∧ (∀ k, (f^[p]) (pts k) ≠ pts k) ∧
      ∃ (v : Fin N → EuclideanSpace ℝ (Fin 3)) (eigDbl : Fin N → ℝ),
        (∀ k, eigDbl k ∈ Set.Ioo ((dblLo k : ℝ) / ivScale) ((dblHi k : ℝ) / ivScale)) ∧
        (∀ k, eigDbl k < 0) ∧ (∀ k, v k ≠ 0) ∧
        (∀ k, Dynamics.jacobianMatrix (f^[p]) (pts k) *ᵥ (v k).ofLp = eigDbl k • (v k).ofLp) ∧
        chainHolonomySign v = -1 ∧ IsMobiusDoubling (chainToOrthogonalCocycle v) := by
  intro f pts
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  let cf := kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen
  let st (k : Fin N) := kamiyamaMobGenIterIv false cf p (ScaledVec3.ofScaled (x0 k), ScaledMat3.id)
  let Wk (k : Fin N) : ScaledVec3 := ivCofactorVec01 (st k).2 ⟨dblLo k, dblHi k⟩
  simp only [kamiyamaMobSampleChainCheck, Bool.and_eq_true, Bool.or_eq_true,
    finAllBool_eq_true_iff, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hall, hprod⟩
  have hS := ivScale_real_pos
  have hinj : Function.Injective pts := injective_of_lt_ne fun {a b} hab hEq ↦ by
    have hcoord : ∀ i : Fin 3, x0 a i = x0 b i := fun i ↦ by
      have hi := congrFun hEq i; simp only [pts, scaledVec3_apply] at hi
      exact_mod_cast (div_left_inj₀ ivScale_real_ne_zero).mp hi
    rcases (hall a).2 b with hle | hne
    · omega
    · rcases hne with h0 | h1 | h2; exacts [h0 (hcoord 0), h1 (hcoord 1), h2 (hcoord 2)]
  have hst_mem : ∀ k : Fin N, (st k).1.mem ((f^[p]) (pts k)) ∧
      (st k).2.mem (Dynamics.jacobianMatrix (f^[p]) (pts k)) := fun k ↦ by
    dsimp [st, f, pts]
    rw [← kamiyamaMobGenMap_false, ← mul_one
      (Dynamics.jacobianMatrix ((kamiyamaMobGenMap false _ _ _)^[p]) (scaledVec3 (x0 k)))]
    exact kamiyamaMobGenIterIv_mem false hcf p (ScaledVec3.ofScaled_mem (x0 k)) ScaledMat3.id_mem
  have hne : ∀ k : Fin N, (f^[p]) (pts k) ≠ pts k := fun k ↦
    not_isFixedPt_of_scaledVec3 (hst_mem k).1 (ScaledVec3.ofScaled_mem (x0 k))
      (hall k).1.1.1.1.1.1
  have hex_dbl : ∀ k : Fin N, ∃ r ∈ Set.Ioo ((dblLo k : ℝ) / ivScale) ((dblHi k : ℝ) / ivScale),
      (Dynamics.jacobianMatrix (f^[p]) (pts k)).charpoly.eval r = 0 := fun k ↦ by
    rcases (hall k).1 with ⟨⟨⟨⟨⟨_, hd1⟩, _⟩, hs1⟩, hs2⟩, _⟩
    exact ivCharpoly_root_Ioo_neg_pos (hst_mem k).2 hd1 hs1 hs2
  let eigDbl : Fin N → ℝ := fun k ↦ (hex_dbl k).choose
  let v : Fin N → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 (cofactorVec01 (Dynamics.jacobianMatrix (f^[p]) (pts k)) (eigDbl k))
  have hdbl_spec := fun k ↦ (hex_dbl k).choose_spec
  have hW_mem : ∀ k : Fin N, (Wk k).mem (v k).ofLp := fun k ↦
    ivCofactorVec01_mem (hst_mem k).2 (mem_iv_of_Ioo_scaled (hdbl_spec k).1)
  have hhol : chainHolonomySign v = -1 := chainHolonomySign_eq_neg_one_of_scaledVec3 hW_mem hprod
  refine ⟨hinj, hne, v, eigDbl, fun k ↦ (hdbl_spec k).1,
    fun k ↦ (hdbl_spec k).1.2.trans
      (div_neg_of_neg_of_pos (by exact_mod_cast (hall k).1.1.1.1.2) hS),
    fun k ↦ (Wk k).vec_ne_zero (hW_mem k) (hall k).1.2,
    fun k ↦ mulVec_cofactorVec01_eq_smul (hdbl_spec k).2,
    hhol, (isMobiusDoubling_chainToOrthogonalCocycle_iff v).mpr hhol⟩

/-- Decidable pointwise non-periodicity check `(f^[k]) (scaledVec3 x0) ≠ scaledVec3 x0`. -/
def kamiyamaMobPointNotPeriodCheck (cf : KamiyamaMobIvCoeffs) (k : ℕ) (x0 : Fin 3 → ℤ) : Bool :=
  let fk := kamiyamaMobGenIterVecIv false cf k (ScaledVec3.ofScaled x0)
  decide (0 < (fk.sub (ScaledVec3.ofScaled x0)).absMinMax)

/-- Pointwise fixed-point exclusion `(f^[k]) (scaledVec3 x0) ≠ scaledVec3 x0`. -/
theorem not_isFixedPt_kamiyamaMob_point_of_check {rNum : ℤ} {rDen : ℕ} {thNum : ℤ} {thDen : ℕ}
    {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true) {k : ℕ} {x0 : Fin 3 → ℤ}
    (hchk : kamiyamaMobPointNotPeriodCheck (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen)
      k x0 = true) :
    ((kamiyamaMobiusMap ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[k])
      (scaledVec3 x0) ≠ scaledVec3 x0 := by
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  simp only [kamiyamaMobPointNotPeriodCheck, decide_eq_true_eq] at hchk
  exact not_isFixedPt_of_scaledVec3 (kamiyamaMobIterVec_mem_scaled hcf k x0)
    (ScaledVec3.ofScaled_mem x0) hchk

/-- Decidable MVT fixed-point exclusion check on `kamiyamaMobiusMapPrinted`. -/
def kamiyamaMobPrintedMVTCheck (cf : KamiyamaMobIvCoeffs) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) : Bool :=
  let fx0 := kamiyamaMobGenIterVecIv true cf p (ScaledVec3.ofScaled x0)
  let jbox := (kamiyamaMobGenIterIv true cf p (ScaledVec3.ball x0 delta, ScaledMat3.id)).2
  decide ((jbox.sub ScaledMat3.id).rowNormInfBound * delta <
    (fx0.sub (ScaledVec3.ofScaled x0)).absMinMax * ivScale)

/-- MVT exclusion of period-`p` fixed points of `kamiyamaMobiusMapPrinted` inside
`Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)`. -/
theorem not_isFixedPt_kamiyamaMobPrinted_ball_of_mvtCheck {rNum : ℤ} {rDen : ℕ}
    {thNum : ℤ} {thDen : ℕ} {eNum : ℤ} {eDen : ℕ} (hrDen : 0 < rDen) (heDen : 0 < eDen)
    (hang : kamiyamaMobCheckAngle thNum thDen = true) {p : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ}
    (hdelta : 0 < delta)
    (hchk : kamiyamaMobPrintedMVTCheck (kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen)
      p x0 delta = true) :
    ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      ¬ Function.IsFixedPt ((kamiyamaMobiusMapPrinted ((rNum : ℝ) / rDen)
        ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[p]) y := by
  have hcf := kamiyamaMobMakeCoeffs_mem (rNum := rNum) (eNum := eNum) hrDen heDen hang
  simp only [kamiyamaMobPrintedMVTCheck, decide_eq_true_eq] at hchk
  let cf := kamiyamaMobMakeCoeffs rNum rDen thNum thDen eNum eDen
  let fx0 := kamiyamaMobGenIterVecIv true cf p (ScaledVec3.ofScaled x0)
  let jbox := (kamiyamaMobGenIterIv true cf p (ScaledVec3.ball x0 delta, ScaledMat3.id)).2
  exact not_isFixedPt_in_ball_of_ivMVT (differentiable_kamiyamaMobiusMapPrinted_iterate _ _ _ p)
    x0 delta hdelta fx0 jbox (kamiyamaMobPrintedIterVec_mem_scaled hcf p x0)
    (fun y hy ↦ kamiyamaMobPrintedIter_mem_box hcf p
      ((mem_closedBall_scaledVec3_iff_ball hdelta.le).mp hy))
    hchk

/-- O(1)-depth stepwise MVT fixed-point exclusion check on `kamiyamaMobiusMapPrinted`. -/
def kamiyamaMobPrintedCheckMVTChain (cf : KamiyamaMobIvCoeffs) (p : ℕ) (x0 : Fin 3 → ℤ)
    (delta : ℤ) (pt : Fin (p + 1) → ScaledVec3) (st : Fin (p + 1) → ScaledVec3 × ScaledMat3) :
    Bool :=
  let last : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  let fx0 := pt last; let jbox := (st last).2
  decide (0 < delta) &&
    kamiyamaMobCheckVecChain true cf p x0 pt &&
    kamiyamaMobCheckBoxChain true cf p x0 delta st &&
    decide ((jbox.sub ScaledMat3.id).rowNormInfBound * delta <
      (fx0.sub (ScaledVec3.ofScaled x0)).absMinMax * ivScale)

/-- O(1)-depth stepwise MVT exclusion of period-`p` fixed points of `kamiyamaMobiusMapPrinted`
inside `Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)`. -/
theorem not_isFixedPt_kamiyamaMobPrinted_ball_of_mvtChain {rNum : ℤ} {rDen : ℕ}
    {thNum : ℤ} {thDen : ℕ} {eNum : ℤ} {eDen : ℕ} {cf : KamiyamaMobIvCoeffs}
    (hcf : kamiyamaMobCheckCoeffs rNum rDen thNum thDen eNum eDen cf = true)
    {p : ℕ} {x0 : Fin 3 → ℤ} {delta : ℤ} {pt : Fin (p + 1) → ScaledVec3}
    {st : Fin (p + 1) → ScaledVec3 × ScaledMat3}
    (hchk : kamiyamaMobPrintedCheckMVTChain cf p x0 delta pt st = true) :
    ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      ¬ Function.IsFixedPt ((kamiyamaMobiusMapPrinted ((rNum : ℝ) / rDen)
        ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[p]) y := by
  obtain ⟨_, _, hcfm⟩ := kamiyamaMobCoeffsMem_of_check hcf
  simp only [kamiyamaMobPrintedCheckMVTChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hdelta, hpt⟩, hst⟩, hmvt⟩
  let last : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hfx0 : (pt last).mem
      (((kamiyamaMobiusMapPrinted ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen)
        ((eNum : ℝ) / eDen))^[p]) (scaledVec3 x0)) := by
    dsimp [last]; rw [← kamiyamaMobGenMap_true]
    exact kamiyamaMobVecChain_mem true hcfm hpt p le_rfl
  have hbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      (st last).2.mem (Dynamics.jacobianMatrix ((kamiyamaMobiusMapPrinted
        ((rNum : ℝ) / rDen) ((thNum : ℝ) / thDen) ((eNum : ℝ) / eDen))^[p]) y) := fun y hy ↦ by
    dsimp [last]; rw [← kamiyamaMobGenMap_true]
    exact (kamiyamaMobBoxChain_mem true hcfm hdelta.le hst hy p le_rfl).2
  exact not_isFixedPt_in_ball_of_ivMVT (differentiable_kamiyamaMobiusMapPrinted_iterate _ _ _ p)
    x0 delta hdelta (pt last) (st last).2 hfx0 hbox hmvt

end Papers.arxiv_2509_12943
