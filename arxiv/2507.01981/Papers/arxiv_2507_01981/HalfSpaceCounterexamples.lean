module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed,
   "Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions",
   arXiv:2507.01981v1, https://arxiv.org/abs/2507.01981v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01981.HalfSpaceBohr

/-!
# Verbatim Counterexamples and Intended-Domain Non-Vacuity for Half-Space Bohr Inequalities

Explicit compiled counterexamples on genuine octonionic slice regular functions showing why the
half-space Bohr inequalities in `Papers/arxiv_2507_01981/HalfSpaceBohr.lean` require the constant
term $f(0)$ to be real and nonnegative, together with a non-constant, genuinely non-quaternionic
octonionic slice regular witness demonstrating joint intended-domain non-vacuity of the repaired
hypotheses.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_01981.imI`,
  `Papers.arxiv_2507_01981.nonRealHalfSpaceCounterex`,
  `Papers.arxiv_2507_01981.sliceMaclaurinCoeff_nonRealHalfSpaceCounterex`:
  the non-constant slice regular half-space map $x \mapsto \frac{1}{2}\mathbf{i} + g_0(x)$ with
  $\mathrm{Re}(f(0)) = 0 \in [0, 1)$ and $\|f(0)\| = 1 / 2$.
- `Papers.arxiv_2507_01981.counterexample_theorem_1_5_verbatim`,
  `Papers.arxiv_2507_01981.counterexample_theorem_1_5_neg_real`,
  `Papers.arxiv_2507_01981.counterexample_theorem_1_6_verbatim`,
  `Papers.arxiv_2507_01981.counterexample_theorem_1_7_verbatim`:
  strict counterexamples to the verbatim statements without the real-nonnegative $f(0)$ condition.
- `Papers.arxiv_2507_01981.octonionHalfSpaceWitness`,
  `Papers.arxiv_2507_01981.halfSpace_theorems_nonvacuous`:
  genuinely non-quaternionic octonionic slice regular witness jointly inhabiting all hypotheses of
  the repaired half-space Bohr inequalities.

## Source correspondence

Corresponds to `README.md#formalization-notes` and Theorems 1.5, 1.6, and 1.7 of
`P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex` (`arXiv:2507.01981v1`).

## Formalization Notes

Documents and formally proves the counterexamples underlying the real-nonnegative $a_0$ hypothesis
required by the half-space Bohr theorems.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal

/-! ### 1. Non-real constant-term counterexample family -/

section Counterexamples

/-- The standard imaginary unit $\mathbf{i} \in \mathbb{O}$. -/
def imI : DivisionOctonionReal :=
  ⟨⟨0, 1, 0, 0⟩, 0⟩

/-- Definitional unfolding of `imI`. -/
theorem imI_def : imI = ⟨⟨0, 1, 0, 0⟩, 0⟩ :=
  rfl

/-- Real part of `imI`. -/
@[simp]
theorem imI_re : imI.fst.re = 0 :=
  rfl

/-- Unit norm of `imI`. -/
@[simp]
theorem norm_imI : ‖imI‖ = 1 :=
  norm_eq_one_of_mem_imaginaryUnitSphere imI_mem_imaginaryUnitSphere

/-- Genuine non-constant slice regular half-space function
$f(x) := \frac{1}{2}\mathbf{i} + g_0(x)$ with $\mathrm{Re}(f(0)) = 0 \in [0, 1)$ and
$\|f(0)\| = 1 / 2$. -/
noncomputable def nonRealHalfSpaceCounterex (x : DivisionOctonionReal) : DivisionOctonionReal :=
  (1 / 2 : ℝ) • imI + sliceHalfSpaceExtremal 0 x

/-- Definitional unfolding of `nonRealHalfSpaceCounterex`. -/
theorem nonRealHalfSpaceCounterex_def (x : DivisionOctonionReal) :
    nonRealHalfSpaceCounterex x = (1 / 2 : ℝ) • imI + sliceHalfSpaceExtremal 0 x :=
  rfl

/-- Left slice regularity of `nonRealHalfSpaceCounterex` on $\mathbb{B}$. -/
theorem isLeftSliceRegularOn_nonRealHalfSpaceCounterex :
    IsLeftSliceRegularOn nonRealHalfSpaceCounterex unitBall :=
  (IsLeftSliceRegularOn.const ((1 / 2 : ℝ) • imI) unitBall).add
    (isLeftSliceRegularOn_sliceHalfSpaceExtremal 0)

/-- `nonRealHalfSpaceCounterex` maps the open unit ball $\mathbb{B}$ into $\Pi$. -/
theorem nonRealHalfSpaceCounterex_mem_halfSpacePi {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    nonRealHalfSpaceCounterex x ∈ halfSpacePi := by
  rw [mem_halfSpacePi_iff, nonRealHalfSpaceCounterex_def, TauCeti.CayleyDickson.add_fst,
    TauCeti.CayleyDickson.smul_fst, Quaternion.re_add, Quaternion.re_smul, imI_re, smul_eq_mul,
    mul_zero, zero_add]
  exact (re_sliceHalfSpaceExtremal_lt_one (by norm_num) hx).le

/-- Value of `nonRealHalfSpaceCounterex` at $0$. -/
@[simp]
theorem nonRealHalfSpaceCounterex_zero :
    nonRealHalfSpaceCounterex 0 = (1 / 2 : ℝ) • imI := by
  rw [nonRealHalfSpaceCounterex_def, sliceHalfSpaceExtremal_zero, zero_smul, add_zero]

/-- Real part of `nonRealHalfSpaceCounterex 0` vanishes. -/
theorem nonRealHalfSpaceCounterex_zero_re : (nonRealHalfSpaceCounterex 0).fst.re = 0 := by
  rw [nonRealHalfSpaceCounterex_zero, TauCeti.CayleyDickson.smul_fst, Quaternion.re_smul, imI_re,
    smul_eq_mul, mul_zero]

/-- Norm of `nonRealHalfSpaceCounterex 0` equals $1 / 2$. -/
theorem norm_nonRealHalfSpaceCounterex_zero : ‖nonRealHalfSpaceCounterex 0‖ = 1 / 2 := by
  rw [nonRealHalfSpaceCounterex_zero, norm_smul, norm_imI, mul_one,
    Real.norm_of_nonneg (by norm_num)]

/-- Exact Maclaurin coefficients of `nonRealHalfSpaceCounterex`. -/
theorem sliceMaclaurinCoeff_nonRealHalfSpaceCounterex (n : ℕ) :
    sliceMaclaurinCoeff nonRealHalfSpaceCounterex n =
      if n = 0 then (1 / 2 : ℝ) • imI else -((2 : ℝ) • (1 : DivisionOctonionReal)) := by
  let c : ℕ → DivisionOctonionReal :=
    fun k ↦ if k = 0 then (1 / 2 : ℝ) • imI else -((2 : ℝ) • (1 : DivisionOctonionReal))
  refine sliceMaclaurinCoeff_eq_of_hasSum (b := c) (fun x hx ↦ ?_) n
  have h0 : HasSum (fun k : ℕ ↦ if k = 0 then (1 / 2 : ℝ) • imI else 0) ((1 / 2 : ℝ) • imI) :=
    hasSum_ite_eq 0 ((1 / 2 : ℝ) • imI)
  have h1 := hasSum_sliceHalfSpaceExtremal 0 hx
  refine (h0.add h1).congr_fun fun k ↦ ?_
  rcases k with _ | k
  · simp [c, DivisionOctonionReal.pow_zero]
  · simp [c]

private lemma nonRealHalfSpaceCounterex_sub_zero_smul_one {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    nonRealHalfSpaceCounterex (r • (1 : DivisionOctonionReal)) - nonRealHalfSpaceCounterex 0 =
      -((2 * (r / (1 - r))) • (1 : DivisionOctonionReal)) := by
  rw [nonRealHalfSpaceCounterex_def, nonRealHalfSpaceCounterex_zero, add_sub_cancel_left,
    sliceHalfSpaceExtremal_def, zero_smul, zero_sub]
  congr 1
  have hterm : ∀ k : ℕ, pow (r • (1 : DivisionOctonionReal)) (k + 1) *
      ((2 * (1 - (0 : ℝ))) • (1 : DivisionOctonionReal)) =
      (2 * r ^ (k + 1)) • (1 : DivisionOctonionReal) := fun k ↦ by
    rw [pow_smul_one, sub_zero, mul_one, smul_mul_smul_comm, one_mul, mul_comm]
  simp_rw [hterm]
  have hgeom : Summable fun k : ℕ ↦ 2 * r ^ (k + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr.1 hr.2)).mul_left 2
  have hsum : HasSum (fun k : ℕ ↦ 2 * r ^ (k + 1)) (2 * (r / (1 - r))) := by
    simpa [tsum_mul_left, tsum_geom_succ_eq hr.1 hr.2] using hgeom.hasSum
  exact (hsum.smul_const (1 : DivisionOctonionReal)).tsum_eq

/-- `nonRealHalfSpaceCounterex` is non-constant on $\mathbb{B}$. -/
theorem nonRealHalfSpaceCounterex_nonconst :
    nonRealHalfSpaceCounterex ((1 / 2 : ℝ) • (1 : DivisionOctonionReal)) ≠
      nonRealHalfSpaceCounterex 0 := by
  intro heq
  have hsub := nonRealHalfSpaceCounterex_sub_zero_smul_one (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [heq, sub_self] at hsub
  have hre := congrArg (fun w : DivisionOctonionReal ↦ w.fst.re) hsub
  simp only [TauCeti.CayleyDickson.zero_fst, TauCeti.CayleyDickson.neg_fst,
    TauCeti.CayleyDickson.smul_fst, TauCeti.CayleyDickson.one_fst, Quaternion.re_zero,
    Quaternion.re_neg, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one] at hre
  norm_num at hre

private lemma bohrFunctionalE_nonRealHalfSpaceCounterex_eq {x : DivisionOctonionReal}
    (hx : x ∈ unitBall) :
    bohrFunctionalE nonRealHalfSpaceCounterex x =
      1 / 2 + bohrFunctionalE (sliceHalfSpaceExtremal 0) x := by
  have hf1 := isLeftSliceRegularOn_nonRealHalfSpaceCounterex
  have hf2 := isLeftSliceRegularOn_sliceHalfSpaceExtremal 0
  have htail_eq : ∀ k : ℕ, sliceMaclaurinCoeff nonRealHalfSpaceCounterex (k + 1) =
      sliceMaclaurinCoeff (sliceHalfSpaceExtremal 0) (k + 1) := fun k ↦ by
    rw [sliceMaclaurinCoeff_nonRealHalfSpaceCounterex, sliceMaclaurinCoeff_sliceHalfSpaceExtremal]
    simp
  rw [bohrFunctionalE_def, bohrFunctionalE_def,
    (summable_norm_pow_mul_sliceMaclaurinCoeff hf1 hx).tsum_eq_zero_add,
    (summable_norm_pow_mul_sliceMaclaurinCoeff hf2 hx).tsum_eq_zero_add]
  simp only [DivisionOctonionReal.pow_zero, one_mul, sliceMaclaurinCoeff_zero,
    norm_nonRealHalfSpaceCounterex_zero, nonRealHalfSpaceCounterex_zero_re,
    sliceHalfSpaceExtremal_zero, zero_smul, norm_zero, zero_add,
    TauCeti.CayleyDickson.zero_fst, Quaternion.re_zero]
  simp_rw [htail_eq]
  ring

/-- Strict counterexample to the verbatim refined half-space Bohr inequality with remainder term
when $f(0)$ is non-real: at $m = 1$, $\lambda = 1$, $j = 2$ and $x = (\sqrt{5} - 2) \cdot 1$,
$\mathcal{B}_f(x) = 3 / 2 > 1$. -/
theorem counterexample_theorem_1_5_verbatim :
    bohrFunctionalB 1 1 2 nonRealHalfSpaceCounterex
        ((Real.sqrt 5 - 2) • (1 : DivisionOctonionReal)) = 3 / 2 ∧
      1 < bohrFunctionalB 1 1 2 nonRealHalfSpaceCounterex
        ((Real.sqrt 5 - 2) • (1 : DivisionOctonionReal)) := by
  set r : ℝ := Real.sqrt 5 - 2
  have hr_eq : r = bohrRadiusHalfSpace 1 1 2 := bohrRadiusHalfSpace_one_one_two.symm
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hr_eq]; exact bohrRadiusHalfSpace_mem_Ioo ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)
  set x : DivisionOctonionReal := r • (1 : DivisionOctonionReal)
  have hx_norm : ‖x‖ = r := by rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr_oo.1.le]
  have htail : (∑' k : ℕ, ‖pow x (k + 1) *
      sliceMaclaurinCoeff nonRealHalfSpaceCounterex (k + 1)‖) = 2 * (r / (1 - r)) := by
    have hterm : (fun k : ℕ ↦ ‖pow x (k + 1) *
        sliceMaclaurinCoeff nonRealHalfSpaceCounterex (k + 1)‖) =
        fun k : ℕ ↦ 2 * r ^ (k + 1) := by
      ext k
      rw [sliceMaclaurinCoeff_nonRealHalfSpaceCounterex]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [norm_mul, DivisionOctonionReal.norm_pow, hx_norm, norm_neg, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (by norm_num), mul_comm]
    rw [hterm, tsum_mul_left, tsum_geom_succ_eq hr_oo.1.le hr_oo.2]
  have hsub : ‖nonRealHalfSpaceCounterex x - nonRealHalfSpaceCounterex 0‖ = 2 * (r / (1 - r)) := by
    rw [nonRealHalfSpaceCounterex_sub_zero_smul_one ⟨hr_oo.1.le, hr_oo.2⟩, norm_neg, norm_smul,
      norm_one, mul_one, Real.norm_of_nonneg (mul_nonneg (by norm_num)
        (div_nonneg hr_oo.1.le (by linarith [hr_oo.2])))]
  have hroot := bohrEqHalfSpace_bohrRadiusHalfSpace (m := 1) (lam := 1) (j := 2)
    ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)
  rw [← hr_eq, bohrEqHalfSpace_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two] at hroot
  have heq : bohrFunctionalB 1 1 2 nonRealHalfSpaceCounterex x = 3 / 2 := by
    rw [bohrFunctionalB_eq_sub_zero, bohrFunctionalA_def, sliceMaclaurinCoeff_zero,
      norm_nonRealHalfSpaceCounterex_zero, Real.rpow_one, htail, hsub, Real.rpow_two]
    linarith
  exact ⟨heq, by linarith⟩

/-- Strict counterexample to the verbatim refined half-space Bohr inequality when $f(0)$ is real
and negative: the non-constant slice regular map $g_{-2} = \mathrm{sliceHalfSpaceExtremal}\,(-2)$
maps $\mathbb{B}$ into $\Pi$ with real $g_{-2}(0) = -2 \cdot 1$, yet $\mathcal{B}_{g_{-2}}(0) =
2 > 1$. -/
theorem counterexample_theorem_1_5_neg_real :
    let f : DivisionOctonionReal → DivisionOctonionReal := sliceHalfSpaceExtremal (-2)
    IsLeftSliceRegularOn f unitBall ∧
    (∀ x ∈ unitBall, f x ∈ halfSpacePi) ∧
    f 0 = (f 0).fst.re • (1 : DivisionOctonionReal) ∧
    f ((1 / 2 : ℝ) • (1 : DivisionOctonionReal)) ≠ f 0 ∧
    bohrFunctionalB 1 1 2 f 0 = 2 ∧
    1 < bohrFunctionalB 1 1 2 f 0 := by
  dsimp only
  set f : DivisionOctonionReal → DivisionOctonionReal := sliceHalfSpaceExtremal (-2)
  have hf_val : bohrFunctionalB 1 1 2 f 0 = 2 := by
    rw [bohrFunctionalB_eq_sub_zero, bohrFunctionalA_def, sliceMaclaurinCoeff_zero, sub_self,
      norm_zero, Real.zero_rpow (by norm_num), mul_zero, add_zero, Real.rpow_one]
    have htail : (∑' k : ℕ, ‖pow (0 : DivisionOctonionReal) (k + 1) *
        sliceMaclaurinCoeff f (k + 1)‖) = 0 := by
      simp
    rw [htail, add_zero]
    simp only [f, sliceHalfSpaceExtremal_zero, norm_smul, norm_one, mul_one, Real.norm_eq_abs]
    norm_num
  have hnonconst : f ((1 / 2 : ℝ) • (1 : DivisionOctonionReal)) ≠ f 0 := by
    intro heq
    have h1 := congrArg (fun w : DivisionOctonionReal ↦ w.fst.re) heq
    have hval := sliceHalfSpaceExtremal_sliceEmbed (-2) imI_mem_imaginaryUnitSphere
      (z := (1 / 2 : ℂ)) (by rw [mem_ball_zero_iff]; norm_num)
    have hslice : sliceEmbed (⟨⟨0, 1, 0, 0⟩, 0⟩ : DivisionOctonionReal) (1 / 2 : ℂ) =
        (1 / 2 : ℝ) • (1 : DivisionOctonionReal) := by
      rw [sliceEmbed_def]; simp
    rw [hslice] at hval
    have hre1 : (f ((1 / 2 : ℝ) • (1 : DivisionOctonionReal))).fst.re = -8 := by
      dsimp only [f]
      rw [hval, re_sliceEmbed imI_mem_imaginaryUnitSphere, Complex.cayleyCaratheodoryKernel_apply]
      norm_num
    have hre0 : (f 0).fst.re = -2 := by
      simp [f, sliceHalfSpaceExtremal_zero, TauCeti.CayleyDickson.smul_fst,
        TauCeti.CayleyDickson.one_fst]
    linarith
  refine ⟨isLeftSliceRegularOn_sliceHalfSpaceExtremal (-2),
    fun _ hx ↦ (re_sliceHalfSpaceExtremal_lt_one (by norm_num) hx).le,
    by simp [f, sliceHalfSpaceExtremal_zero, TauCeti.CayleyDickson.smul_fst,
      TauCeti.CayleyDickson.one_fst],
    hnonconst, hf_val, by linarith⟩

/-- Strict counterexample to the verbatim refined half-space Bohr inequality with quadratic tail
when $f(0)$ is non-real with $\mathrm{Re}(f(0)) = 0 \in [0, 1)$: at $x = R_* \cdot 1$,
$\mathcal{E}_f(x) = 3 / 2 > 1$. -/
theorem counterexample_theorem_1_6_verbatim :
    bohrFunctionalE nonRealHalfSpaceCounterex (bohrRadiusE • (1 : DivisionOctonionReal)) = 3 / 2 ∧
      1 < bohrFunctionalE nonRealHalfSpaceCounterex (bohrRadiusE • (1 : DivisionOctonionReal)) := by
  set r : ℝ := bohrRadiusE
  have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := bohrRadiusE_mem_Ioo
  set x : DivisionOctonionReal := r • (1 : DivisionOctonionReal)
  have hx_norm : ‖x‖ = r := by rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr_oo.1.le]
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (hx_norm.trans_lt hr_oo.2)
  have heq : bohrFunctionalE nonRealHalfSpaceCounterex x = 3 / 2 := by
    rw [bohrFunctionalE_nonRealHalfSpaceCounterex_eq hx_ball,
      bohrFunctionalE_sliceHalfSpaceExtremal ⟨le_rfl, zero_lt_one⟩ hx_ball, hx_norm]
    have h1r : 0 < 1 - r := by linarith [hr_oo.2]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr_oo.1]
    have hid := halfSpaceQ_majorant_eq (α := 1) (r := r) (by norm_num) h1r.ne' h1r2.ne'
    rw [halfSpaceQ_one, cubicHalfSpace_bohrRadiusE, zero_div, mul_zero, sub_zero] at hid
    norm_num at hid ⊢
    linarith
  exact ⟨heq, by linarith⟩

/-- Strict counterexample to the verbatim area-improved half-space Bohr inequality when $f(0)$ is
non-real with $\mathrm{Re}(f(0)) = 0 \in [0, 1)$: at $x = R(0) \cdot 1 = \frac{1}{5} \cdot 1$,
$\mathcal{F}_{8/9, f}(x) = 883 / 648 > 1$. -/
theorem counterexample_theorem_1_7_verbatim :
    bohrFunctionalF (8 / 9) nonRealHalfSpaceCounterex
        ((halfSpaceRadius 0) • (1 : DivisionOctonionReal)) = 883 / 648 ∧
      1 < bohrFunctionalF (8 / 9) nonRealHalfSpaceCounterex
        ((halfSpaceRadius 0) • (1 : DivisionOctonionReal)) := by
  set r : ℝ := halfSpaceRadius 0
  have hr_eq : r = 1 / 5 := by
    rw [show r = halfSpaceRadius 0 from rfl, halfSpaceRadius_def]; norm_num
  set x : DivisionOctonionReal := r • (1 : DivisionOctonionReal)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
  have hx_ball : x ∈ unitBall := mem_unitBall_iff.mpr (by rw [hx_norm, hr_eq]; norm_num)
  have harea_eq : areaWeightedSum nonRealHalfSpaceCounterex x =
      areaWeightedSum (sliceHalfSpaceExtremal 0) x := by
    rw [areaWeightedSum_def, areaWeightedSum_def]
    congr 1; ext k
    rw [sliceMaclaurinCoeff_nonRealHalfSpaceCounterex, sliceMaclaurinCoeff_sliceHalfSpaceExtremal]
    simp
  have heq : bohrFunctionalF (8 / 9) nonRealHalfSpaceCounterex x = 883 / 648 := by
    rw [bohrFunctionalF_def, bohrFunctionalE_nonRealHalfSpaceCounterex_eq hx_ball, harea_eq,
      add_assoc, ← bohrFunctionalF_def,
      bohrFunctionalF_sliceHalfSpaceExtremal ⟨le_rfl, zero_lt_one⟩ hx_ball hx_norm, halfSpaceG_def]
    norm_num
  exact ⟨heq, by linarith⟩

end Counterexamples

/-! ### 2. Intended-domain non-vacuity via a genuinely octonionic witness -/

section NonVacuity

/-- A non-constant, genuinely non-quaternionic octonionic slice regular map
$g(x) := \frac{1}{2} \cdot 1 + x \cdot \left(\frac{1}{4} e_2\right)$ mapping $\mathbb{B}$ into
$\Pi$ with real constant term $g(0) = \frac{1}{2} \cdot 1 \in [0, 1) \cdot 1$. -/
noncomputable def octonionHalfSpaceWitness (x : DivisionOctonionReal) : DivisionOctonionReal :=
  (1 / 2 : ℝ) • (1 : DivisionOctonionReal) + x * ((1 / 4 : ℝ) • splittingFrame 2)

/-- Definitional unfolding of `octonionHalfSpaceWitness`. -/
theorem octonionHalfSpaceWitness_def (x : DivisionOctonionReal) :
    octonionHalfSpaceWitness x =
      (1 / 2 : ℝ) • (1 : DivisionOctonionReal) + x * ((1 / 4 : ℝ) • splittingFrame 2) :=
  rfl

/-- Left slice regularity of `octonionHalfSpaceWitness` on $\mathbb{B}$. -/
theorem isLeftSliceRegularOn_octonionHalfSpaceWitness :
    IsLeftSliceRegularOn octonionHalfSpaceWitness unitBall := by
  have hlin : IsLeftSliceRegularOn (fun x ↦ x * ((1 / 4 : ℝ) • splittingFrame 2)) unitBall :=
    (IsLeftSliceRegularOn.pow_mul_const 1 ((1 / 4 : ℝ) • splittingFrame 2) unitBall).congr_of_isOpen
      isOpen_ball fun x _ ↦ by rw [DivisionOctonionReal.pow_one]
  exact (IsLeftSliceRegularOn.const ((1 / 2 : ℝ) • (1 : DivisionOctonionReal)) unitBall).add hlin

/-- `octonionHalfSpaceWitness` maps $\mathbb{B}$ into the half-space $\Pi$. -/
theorem octonionHalfSpaceWitness_mem_halfSpacePi {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    octonionHalfSpaceWitness x ∈ halfSpacePi := by
  rw [mem_halfSpacePi_iff, octonionHalfSpaceWitness_def, TauCeti.CayleyDickson.add_fst,
    TauCeti.CayleyDickson.smul_fst, TauCeti.CayleyDickson.one_fst, Quaternion.re_add,
    Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one]
  set y : DivisionOctonionReal := x * ((1 / 4 : ℝ) • splittingFrame 2)
  have hre_le : y.fst.re ≤ ‖y‖ := by
    have hsq := norm_sq_eq_sum y
    have hle : y.fst.re ^ 2 ≤ ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg y.fst.imI, sq_nonneg y.fst.imJ, sq_nonneg y.fst.imK,
        sq_nonneg y.snd.re, sq_nonneg y.snd.imI, sq_nonneg y.snd.imJ, sq_nonneg y.snd.imK]
    nlinarith [norm_nonneg y]
  have hy_norm : ‖y‖ < 1 / 4 := by
    have hx1 : ‖x‖ < 1 := mem_unitBall_iff.mp hx
    rw [show y = x * ((1 / 4 : ℝ) • splittingFrame 2) from rfl, norm_mul, norm_smul,
      norm_splittingFrame 2, mul_one, Real.norm_of_nonneg (by norm_num)]
    linarith
  linarith

/-- Evaluation of `octonionHalfSpaceWitness` at $0$. -/
@[simp]
theorem octonionHalfSpaceWitness_zero :
    octonionHalfSpaceWitness 0 = (1 / 2 : ℝ) • (1 : DivisionOctonionReal) := by
  rw [octonionHalfSpaceWitness_def, zero_mul, add_zero]

/-- `octonionHalfSpaceWitness` takes genuinely non-quaternionic octonion values on $\mathbb{B}$. -/
theorem octonionHalfSpaceWitness_nonquaternionic :
    (octonionHalfSpaceWitness ((1 / 2 : ℝ) • (1 : DivisionOctonionReal))).snd ≠ 0 := by
  intro h0
  have hre := congrArg (fun q ↦ q.re) h0
  rw [octonionHalfSpaceWitness_def, splittingFrame_two] at hre
  simp [TauCeti.CayleyDickson.add_snd, TauCeti.CayleyDickson.smul_snd,
    TauCeti.CayleyDickson.one_snd] at hre

/-- Joint intended-domain non-vacuity of the repaired half-space Bohr inequalities:
`octonionHalfSpaceWitness` is a non-constant, genuinely non-quaternionic octonionic slice regular
map into $\Pi$ satisfying every hypothesis and conclusion of all three half-space Bohr theorems at
the non-quaternionic point $x = \frac{1}{5} e_2 \in \mathbb{B}$. -/
theorem halfSpace_theorems_nonvacuous :
    let f := octonionHalfSpaceWitness
    let x : DivisionOctonionReal := (1 / 5 : ℝ) • splittingFrame 2
    IsLeftSliceRegularOn f unitBall ∧
    (∀ y ∈ unitBall, f y ∈ halfSpacePi) ∧
    f 0 = (f 0).fst.re • (1 : DivisionOctonionReal) ∧
    (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1 ∧
    (f ((1 / 2 : ℝ) • (1 : DivisionOctonionReal))).snd ≠ 0 ∧
    x.snd ≠ 0 ∧
    bohrFunctionalB 1 1 2 f x ≤ 1 ∧
    bohrFunctionalE f x ≤ 1 ∧
    bohrFunctionalF (8 / 9) f x ≤ 1 := by
  dsimp only
  set f := octonionHalfSpaceWitness
  set x : DivisionOctonionReal := (1 / 5 : ℝ) • splittingFrame 2
  have hf : IsLeftSliceRegularOn f unitBall := isLeftSliceRegularOn_octonionHalfSpaceWitness
  have hre : ∀ y ∈ unitBall, f y ∈ halfSpacePi := fun _ hy ↦
    octonionHalfSpaceWitness_mem_halfSpacePi hy
  have hf0_re : (f 0).fst.re = 1 / 2 := by
    simp [f, TauCeti.CayleyDickson.smul_fst, TauCeti.CayleyDickson.one_fst]
  have hf0_real : f 0 = (f 0).fst.re • (1 : DivisionOctonionReal) := by
    rw [hf0_re]; exact octonionHalfSpaceWitness_zero
  have hf0_mem : (f 0).fst.re ∈ Set.Ico (0 : ℝ) 1 := by rw [hf0_re]; norm_num
  have hx_norm : ‖x‖ = 1 / 5 := by
    rw [norm_smul, norm_splittingFrame 2, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hx_snd : x.snd ≠ 0 := by
    intro h0
    have hq := congrArg (fun q ↦ q.re) h0
    rw [show x = (1 / 5 : ℝ) • splittingFrame 2 from rfl, splittingFrame_two] at hq
    simp [TauCeti.CayleyDickson.smul_snd] at hq
  have hx_B : ‖x‖ ≤ bohrRadiusHalfSpace 1 1 2 := by
    linarith [bohrRadiusHalfSpace_one_one_two_bounds.1]
  have hx_E : ‖x‖ ≤ bohrRadiusE := by linarith [bohrRadiusE_bounds.1]
  have hx_F : ‖x‖ ≤ halfSpaceRadius (f 0).fst.re := by
    rw [hx_norm, hf0_re, halfSpaceRadius_def]; norm_num
  exact ⟨hf, hre, hf0_real, hf0_mem, octonionHalfSpaceWitness_nonquaternionic, hx_snd,
    theorem_1_5_halfSpace_bohr ⟨by norm_num, le_rfl⟩ zero_le_one (by norm_num)
      hf hre hf0_real hf0_mem.1 hx_B,
    theorem_1_6_halfSpace_refined hf hre hf0_real hf0_mem hx_E,
    theorem_1_7_halfSpace_area hf hre hf0_real hf0_mem hx_F⟩

end NonVacuity

end Papers.arxiv_2507_01981
