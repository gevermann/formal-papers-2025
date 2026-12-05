module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2509_08924.PositiveSuperOperators

/-!
# Projective Metric on Quantum States and Contraction Coefficient of Positive Super-Operators

Formalizes the cone dominance ratio $m(A, B)$, the projective metric $d(A, B)$ on $\mathbb{S}_D$,
Proposition 2.1, the contraction coefficient $c(\varphi)$, Lemma 2.3, Corollary 2.4, and Lemma 2.5
from Section 2.2 of Pathirana and Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».coneRatio`, `projectiveDist`, `ProjectiveState`,
  `interiorStateHomeomorphProjective`: Equation 2.9 and Proposition 2.1 (`\label{prop:d}`).
* `Papers.«arxiv-2509.08924».contractionCoeff`, `projectiveDist_projectiveAction_le`,
  `contractionCoeff_comp_le`, `contractionCoeff_eq_adjoint`,
  `contractionCoeff_eq_sSup_interiorStates`,
  `contractionCoeff_lt_one_iff_isStrictlyPositiveSuperOp`: Equation 2.8, Lemma 2.3 & Corollary 2.4.
* `Papers.«arxiv-2509.08924».BothPosFaithfulCone`, `lowerSemicontinuousOn_contractionCoeff`,
  `measurable_ite_bothPosFaithfulCone_contractionCoeff`, `aemeasurable_contractionCoeff_comp`:
  Lemma 2.5 (`\label{lemma:continuityOfC}`).

## Source correspondence

Corresponds to `Sections/2_prelim.tex`, lines 99–213.

-/

public section

open Filter Function MeasureTheory Metric Set Topology Matrix
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2509_08924

private lemma isHermitian_ofReal_smul {D : ℕ} (r : ℝ) {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]
private lemma posSemidef_ofReal_smul {D : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {M : Matrix (Fin D) (Fin D) ℂ} (hM : M.PosSemidef) : ((r : ℂ) • M).PosSemidef :=
  hM.smul (RCLike.ofReal_nonneg.mpr hr)
private lemma posDef_ofReal_smul {D : ℕ} {r : ℝ} (hr : 0 < r)
    {M : Matrix (Fin D) (Fin D) ℂ} (hM : M.PosDef) : ((r : ℂ) • M).PosDef := by
  have h : (r : ℂ) • M = r • M := by ext i j; simp [Complex.real_smul]
  rw [h]; exact hM.smul hr
private lemma re_hsInner_comm {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    (hsInner A B).re = (hsInner B A).re := by rw [← hsInner_conj_symm B A, Complex.conj_re]
private lemma re_hsInner_sub_smul {D : ℕ} (M A B : Matrix (Fin D) (Fin D) ℂ) (r : ℝ) :
    (hsInner M (A - (r : ℂ) • B)).re = (hsInner M A).re - r * (hsInner M B).re := by
  have h : hsInner M (A - (r : ℂ) • B) = hsInner M A - (r : ℂ) * hsInner M B := by
    rw [sub_eq_add_neg, hsInner_add_right, ← neg_one_smul ℂ ((r : ℂ) • B),
      hsInner_smul_right, hsInner_smul_right]; ring
  rw [h, Complex.sub_re, Complex.re_ofReal_mul]
private lemma re_hsInner_one_sub {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) (ρ : DensityMatrix D) :
    (hsInner (1 - P) ρ.mat).re = 1 - (hsInner P ρ.mat).re := by
  have h : hsInner (1 - P) ρ.mat = 1 - hsInner P ρ.mat := by
    rw [sub_eq_add_neg, hsInner_add_left, hsInner_one_left, ρ.trace_eq_one,
      ← neg_one_smul ℂ P, hsInner_smul_left]; simp; ring
  rw [h, Complex.sub_re, Complex.one_re]
private lemma mobius_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 - v) / (1 + v) ≤ (1 - u) / (1 + u) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! ### 1. Cone dominance ratio $m(A, B)$ -/

/-- Cone dominance ratio $m(A, B) = \sup \{\lambda \ge 0 : \lambda B \le A\}$. -/
noncomputable def coneRatio {D : ℕ} (A B : DensityMatrix D) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ (A.mat - (r : ℂ) • B.mat).PosSemidef}
lemma coneRatio_def {D : ℕ} (A B : DensityMatrix D) :
    coneRatio A B = sSup {r : ℝ | 0 ≤ r ∧ (A.mat - (r : ℂ) • B.mat).PosSemidef} := by rfl
private lemma le_one_of_sub_posSemidef {D : ℕ} {A B : DensityMatrix D} {r : ℝ}
    (h : (A.mat - (r : ℂ) • B.mat).PosSemidef) : r ≤ 1 := by
  have htr := re_hsInner_nonneg_of_posSemidef Matrix.PosSemidef.one h
  rw [re_hsInner_sub_smul, hsInner_one_left, hsInner_one_left, A.trace_eq_one, B.trace_eq_one,
    Complex.one_re, mul_one] at htr; linarith
private lemma bddAbove_coneRatio_set {D : ℕ} (A B : DensityMatrix D) :
    BddAbove {r : ℝ | 0 ≤ r ∧ (A.mat - (r : ℂ) • B.mat).PosSemidef} :=
  ⟨1, fun _ hr ↦ le_one_of_sub_posSemidef hr.2⟩
lemma coneRatio_nonneg {D : ℕ} (A B : DensityMatrix D) : 0 ≤ coneRatio A B :=
  le_csSup (bddAbove_coneRatio_set A B) ⟨le_rfl, by simpa using A.posSemidef⟩
lemma coneRatio_le_one {D : ℕ} (A B : DensityMatrix D) : coneRatio A B ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ le_one_of_sub_posSemidef hr.2) zero_le_one
/-- Supremum attainment: $A - m(A, B) B \ge 0$ in Loewner order. -/
lemma posSemidef_sub_coneRatio_smul {D : ℕ} (A B : DensityMatrix D) :
    (A.mat - (coneRatio A B : ℂ) • B.mat).PosSemidef := by
  have hherm := A.posSemidef.isHermitian.sub
    (isHermitian_ofReal_smul (coneRatio A B) B.posSemidef.isHermitian)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ Complex.nonneg_iff.mpr
    ⟨?_, (im_dotProduct_mulVec_of_isHermitian hherm x).symm⟩
  have hq : ∀ s : ℝ, (star x ⬝ᵥ (A.mat - (s : ℂ) • B.mat) *ᵥ x).re =
      (star x ⬝ᵥ A.mat *ᵥ x).re - s * (star x ⬝ᵥ B.mat *ᵥ x).re := fun s ↦ by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul]
  rw [hq]; have ha := (Complex.nonneg_iff.mp (A.posSemidef.dotProduct_mulVec_nonneg x)).1
  have hb := (Complex.nonneg_iff.mp (B.posSemidef.dotProduct_mulVec_nonneg x)).1
  rcases eq_or_lt_of_le hb with hb0 | hb_pos
  · rw [← hb0, mul_zero, sub_zero]; exact ha
  · refine sub_nonneg.mpr ((le_div_iff₀ hb_pos).mp (Real.sSup_le (fun r hr ↦
      (le_div_iff₀ hb_pos).mpr ?_) (div_nonneg ha hb)))
    have hrx := (Complex.nonneg_iff.mp (hr.2.dotProduct_mulVec_nonneg x)).1
    rw [hq r] at hrx; linarith
/-- Order characterization of $m(A, B)$: for $r \ge 0$, $r \le m(A, B) \iff A - r B \ge 0$. -/
lemma le_coneRatio_iff {D : ℕ} {A B : DensityMatrix D} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ coneRatio A B ↔ (A.mat - (r : ℂ) • B.mat).PosSemidef := by
  refine ⟨fun hle ↦ ?_, fun hpsd ↦ le_csSup (bddAbove_coneRatio_set A B) ⟨hr, hpsd⟩⟩
  have hd : A.mat - (r : ℂ) • B.mat =
      (A.mat - (coneRatio A B : ℂ) • B.mat) + ((coneRatio A B - r : ℝ) : ℂ) • B.mat := by
    ext i j; simp [Complex.ofReal_sub]; ring
  rw [hd]; exact (posSemidef_sub_coneRatio_smul A B).add
    (posSemidef_ofReal_smul (sub_nonneg.mpr hle) B.posSemidef)
@[simp, grind =] lemma coneRatio_self {D : ℕ} (A : DensityMatrix D) : coneRatio A A = 1 :=
  le_antisymm (coneRatio_le_one A A)
    ((le_coneRatio_iff zero_le_one).mpr (by simpa using Matrix.PosSemidef.zero))
lemma coneRatio_mul_le {D : ℕ} (A B C : DensityMatrix D) :
    coneRatio A B * coneRatio B C ≤ coneRatio A C := by
  rw [le_coneRatio_iff (mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B C))]
  have hd : A.mat - ((coneRatio A B * coneRatio B C : ℝ) : ℂ) • C.mat = (A.mat -
      (coneRatio A B : ℂ) • B.mat) + (coneRatio A B : ℂ) • (B.mat - (coneRatio B C : ℂ) • C.mat) :=
    by ext i j; simp [Complex.ofReal_mul]; ring
  rw [hd]; exact (posSemidef_sub_coneRatio_smul A B).add
    (posSemidef_ofReal_smul (coneRatio_nonneg A B) (posSemidef_sub_coneRatio_smul B C))
lemma coneRatio_mul_le_one {D : ℕ} (A B : DensityMatrix D) : coneRatio A B * coneRatio B A ≤ 1 :=
  (coneRatio_mul_le A B A).trans_eq (coneRatio_self A)
lemma coneRatio_eq_one_iff {D : ℕ} (A B : DensityMatrix D) : coneRatio A B = 1 ↔ A = B := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ h ▸ coneRatio_self A⟩
  have hpsd : (A.mat - B.mat).PosSemidef := by simpa [h1] using posSemidef_sub_coneRatio_smul A B
  have htn : (A.mat - B.mat).traceNorm = 0 := by
    rw [hpsd.traceNorm_eq_re_trace, RCLike.re_eq_complex_re, Matrix.trace_sub,
      A.trace_eq_one, B.trace_eq_one, sub_self, Complex.zero_re]
  ext1; exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp htn)
lemma coneRatio_mul_eq_one_iff {D : ℕ} (A B : DensityMatrix D) :
    coneRatio A B * coneRatio B A = 1 ↔ A = B := by
  refine ⟨fun hmul ↦ (coneRatio_eq_one_iff A B).mp ?_, fun h ↦ by simp [h]⟩
  nlinarith [coneRatio_nonneg A B, coneRatio_le_one A B, coneRatio_nonneg B A, coneRatio_le_one B A]
lemma smallestEigenvalue_le_coneRatio {D : ℕ} (A B : DensityMatrix D) :
    smallestEigenvalue A ≤ coneRatio A B := by
  rw [le_coneRatio_iff (smallestEigenvalue_nonneg A)]
  have hd : A.mat - (smallestEigenvalue A : ℂ) • B.mat =
      (A.mat - (smallestEigenvalue A : ℂ) • 1) + (smallestEigenvalue A : ℂ) • (1 - B.mat) := by
    ext i j; simp; ring
  rw [hd]; exact (smallestEigenvalue_smul_one_le A).add
    (posSemidef_ofReal_smul (smallestEigenvalue_nonneg A) B.one_sub_posSemidef)
lemma coneRatio_pos_of_isInteriorState {D : ℕ} {A : DensityMatrix D}
    (hA : IsInteriorState A) (B : DensityMatrix D) : 0 < coneRatio A B :=
  ((smallestEigenvalue_pos_iff A).mpr hA).trans_le (smallestEigenvalue_le_coneRatio A B)
lemma coneRatio_eq_zero_of_isInteriorState_of_isBoundaryState {D : ℕ}
    {A B : DensityMatrix D} (hB : IsInteriorState B) (hA : IsBoundaryState A) :
    coneRatio A B = 0 := by
  by_contra hne
  have hr_pos : 0 < coneRatio A B := lt_of_le_of_ne (coneRatio_nonneg A B) (Ne.symm hne)
  have hpd : A.mat.PosDef := by
    rw [(sub_add_cancel A.mat ((coneRatio A B : ℂ) • B.mat)).symm]
    exact (posDef_ofReal_smul hr_pos ((isInteriorState_iff B).mp hB)).posSemidef_add
      (posSemidef_sub_coneRatio_smul A B)
  exact (isBoundaryState_iff A).mp hA ((isInteriorState_iff A).mpr hpd)

/-! ### 2. Projective metric $d(A, B)$ -/

/-- Projective metric $d(A, B) = \frac{1 - m(A, B) m(B, A)}{1 + m(A, B) m(B, A)}$. -/
noncomputable def projectiveDist {D : ℕ} (A B : DensityMatrix D) : ℝ :=
  (1 - coneRatio A B * coneRatio B A) / (1 + coneRatio A B * coneRatio B A)
lemma projectiveDist_def {D : ℕ} (A B : DensityMatrix D) : projectiveDist A B =
    (1 - coneRatio A B * coneRatio B A) / (1 + coneRatio A B * coneRatio B A) := by rfl
lemma projectiveDist_comm {D : ℕ} (A B : DensityMatrix D) :
    projectiveDist A B = projectiveDist B A := by simp only [projectiveDist_def, mul_comm]
lemma projectiveDist_nonneg {D : ℕ} (A B : DensityMatrix D) : 0 ≤ projectiveDist A B := by
  rw [projectiveDist_def]; have h0 := mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B A)
  have h1 := coneRatio_mul_le_one A B; exact div_nonneg (by linarith) (by linarith)
lemma projectiveDist_le_one {D : ℕ} (A B : DensityMatrix D) : projectiveDist A B ≤ 1 := by
  rw [projectiveDist_def]; have h0 := mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B A)
  exact (div_le_one (by linarith)).mpr (by linarith)
@[simp, grind =] lemma projectiveDist_self {D : ℕ} (A : DensityMatrix D) : projectiveDist A A = 0 :=
  by rw [projectiveDist_def, coneRatio_self]; norm_num
@[simp] lemma projectiveDist_eq_zero_iff {D : ℕ} (A B : DensityMatrix D) :
    projectiveDist A B = 0 ↔ A = B := by
  rw [projectiveDist_def, div_eq_zero_iff]
  have h0 := mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B A)
  rw [or_iff_left (by linarith), sub_eq_zero, eq_comm]; exact coneRatio_mul_eq_one_iff A B
lemma projectiveDist_eq_one_iff {D : ℕ} (A B : DensityMatrix D) :
    projectiveDist A B = 1 ↔ coneRatio A B = 0 ∨ coneRatio B A = 0 := by
  rw [projectiveDist_def]; have h0 := mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B A)
  rw [div_eq_iff (by linarith), one_mul]
  exact ⟨fun h ↦ mul_eq_zero.mp (by linarith), fun h ↦ by rw [mul_eq_zero.mpr h]; ring⟩
/-- Triangle inequality for the projective metric $d$ on $\mathbb{S}_D$. -/
theorem projectiveDist_triangle {D : ℕ} (A B C : DensityMatrix D) :
    projectiveDist A C ≤ projectiveDist A B + projectiveDist B C := by
  set x := coneRatio A B * coneRatio B A; set y := coneRatio B C * coneRatio C B
  have hx0 : 0 ≤ x := mul_nonneg (coneRatio_nonneg A B) (coneRatio_nonneg B A)
  have hy0 : 0 ≤ y := mul_nonneg (coneRatio_nonneg B C) (coneRatio_nonneg C B)
  have hx1 : x ≤ 1 := coneRatio_mul_le_one A B; have hy1 : y ≤ 1 := coneRatio_mul_le_one B C
  have hxy_le : x * y ≤ coneRatio A C * coneRatio C A :=
    (by ring : x * y = (coneRatio A B * coneRatio B C) * (coneRatio C B * coneRatio B A)).trans_le
      (mul_le_mul (coneRatio_mul_le A B C) (coneRatio_mul_le C B A)
        (mul_nonneg (coneRatio_nonneg C B) (coneRatio_nonneg B A)) (coneRatio_nonneg A C))
  refine (mobius_anti (mul_nonneg hx0 hy0) hxy_le).trans ?_
  have hdx : 0 < 1 + x := by linarith
  have hdy : 0 < 1 + y := by linarith
  change (1 - x * y) / (1 + x * y) ≤ (1 - x) / (1 + x) + (1 - y) / (1 + y)
  rw [div_add_div _ _ hdx.ne' hdy.ne', div_le_div_iff₀ (by nlinarith) (mul_pos hdx hdy)]
  linear_combination (mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by linarith) :
    0 ≤ (1 - x * y) * (1 - x) * (1 - y))
/-- Type wrapper equipping $\mathbb{S}_D$ with the projective metric $(\mathbb{S}_D, d)$. -/
@[ext] structure ProjectiveState (D : ℕ) where
  /-- Underlying density matrix in $\mathbb{S}_D$. -/
  state : DensityMatrix D
noncomputable instance instMetricSpaceProjectiveState (D : ℕ) :
    MetricSpace (ProjectiveState D) where
  dist x y := projectiveDist x.state y.state
  dist_self x := projectiveDist_self x.state
  dist_comm x y := projectiveDist_comm x.state y.state
  dist_triangle x y z := projectiveDist_triangle x.state y.state z.state
  eq_of_dist_eq_zero h := ProjectiveState.ext ((projectiveDist_eq_zero_iff _ _).mp h)
lemma ProjectiveState.dist_eq {D : ℕ} (x y : ProjectiveState D) :
    dist x y = projectiveDist x.state y.state := by rfl
/-- Subspace of interior states $\mathbb{S}_D^\circ$ with the $d$-induced metric topology. -/
abbrev ProjectiveInteriorState (D : ℕ) := {x : ProjectiveState D // IsInteriorState x.state}

/-! ### 3. Metric bounds, boundary characterization, and topology on $\mathbb{S}_D$ -/

/-- Lower bound relating trace-norm distance and the projective metric:
$\frac{1}{2} \|\rho - \delta\|_1 \le d(\rho, \delta)$. -/
theorem half_mul_dist_le_projectiveDist {D : ℕ} (ρ δ : DensityMatrix D) :
    (1 / 2 : ℝ) * dist ρ δ ≤ projectiveDist ρ δ := by
  obtain ⟨Hpos, Hneg, Ppos, hHpos, hHneg, hPpos, hPcomp, hHeq, hPHpos, hPHneg, htrnorm⟩ :=
    exists_posSemidef_jordan_decomposition (ρ.posSemidef.isHermitian.sub δ.posSemidef.isHermitian)
  set ε := (1 / 2 : ℝ) * dist ρ δ; have hε_nonneg : 0 ≤ ε := mul_nonneg (by norm_num) dist_nonneg
  have hpos_tn : Hpos.traceNorm = ε := by
    have htr0 : (ρ.mat - δ.mat).trace.re = 0 := by
      rw [Matrix.trace_sub, ρ.trace_eq_one, δ.trace_eq_one, sub_self, Complex.zero_re]
    rw [hHeq, Matrix.trace_sub, Complex.sub_re] at htr0
    have hp := hHpos.traceNorm_eq_re_trace; have hn := hHneg.traceNorm_eq_re_trace
    rw [RCLike.re_eq_complex_re] at hp hn
    linarith [(by rw [← DensityMatrix.dist_eq] : ε = (1 / 2 : ℝ) * (ρ.mat - δ.mat).traceNorm)]
  set r := (hsInner Ppos ρ.mat).re
  have hPδ : (hsInner Ppos δ.mat).re = r - ε := by
    have hPdiff : (hsInner Ppos (ρ.mat - δ.mat)).re = ε := by
      rw [hsInner_def, hPpos.isHermitian.eq, hHeq, Matrix.mul_sub, hPHpos, hPHneg, sub_zero]
      have hp := hHpos.traceNorm_eq_re_trace
      rw [RCLike.re_eq_complex_re, hpos_tn] at hp; exact hp.symm
    have hsub := re_hsInner_sub_smul Ppos ρ.mat δ.mat 1
    simp only [Complex.ofReal_one, one_smul, one_mul] at hsub; linarith
  set a := coneRatio ρ δ; set b := coneRatio δ ρ
  have ha0 : 0 ≤ a := coneRatio_nonneg ρ δ; have ha1 : a ≤ 1 := coneRatio_le_one ρ δ
  have hb0 : 0 ≤ b := coneRatio_nonneg δ ρ; have hb1 : b ≤ 1 := coneRatio_le_one δ ρ
  have hineq1 : ε ≤ (1 - b) * r := by
    have h := re_hsInner_nonneg_of_posSemidef hPpos (posSemidef_sub_coneRatio_smul δ ρ)
    rw [re_hsInner_sub_smul, hPδ] at h; linarith
  rcases eq_or_lt_of_le hb1 with hb_eq | hb_lt
  · rw [le_antisymm (by rw [hb_eq] at hineq1; linarith) hε_nonneg]; exact projectiveDist_nonneg ρ δ
  · have hineq2 : a * ε ≤ (1 - a) * (1 - r) := by
      have h := re_hsInner_nonneg_of_posSemidef hPcomp (posSemidef_sub_coneRatio_smul ρ δ)
      rw [re_hsInner_sub_smul, re_hsInner_one_sub, re_hsInner_one_sub, hPδ] at h; nlinarith
    have hcomb : (1 - a * b) * ε ≤ (1 - a) * (1 - b) := by
      nlinarith [mul_le_mul_of_nonneg_left hineq1 (sub_nonneg.mpr ha1),
        mul_le_mul_of_nonneg_left hineq2 (sub_nonneg.mpr hb_lt.le)]
    rw [projectiveDist_def, le_div_iff₀ (by nlinarith)]
    nlinarith [add_nonneg (mul_nonneg ha0 (sq_nonneg (1 - b))) (mul_nonneg hb0 (sq_nonneg (1 - a))),
      mul_le_mul_of_nonneg_right hcomb (by nlinarith : 0 ≤ 1 + a * b)]
lemma dist_le_two_mul_projectiveDist {D : ℕ} (ρ δ : DensityMatrix D) :
    dist ρ δ ≤ 2 * projectiveDist ρ δ := by linarith [half_mul_dist_le_projectiveDist ρ δ]
/-- Upper bound on the projective metric from an interior state:
$d(\rho, \delta) \le \eta(\rho)^{-1} \|\rho - \delta\|_1$. -/
theorem projectiveDist_le_inv_smallestEigenvalue_mul_dist {D : ℕ} {ρ : DensityMatrix D}
    (hρ : IsInteriorState ρ) (δ : DensityMatrix D) :
    projectiveDist ρ δ ≤ (smallestEigenvalue ρ)⁻¹ * dist ρ δ := by
  set η := smallestEigenvalue ρ; set r := dist ρ δ
  have hη : 0 < η := (smallestEigenvalue_pos_iff ρ).mpr hρ; have hr : 0 ≤ r := dist_nonneg
  rcases le_or_gt η r with hge | hlt
  · exact (projectiveDist_le_one ρ δ).trans ((inv_mul_cancel₀ hη.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hη.le)))
  · have h1 := le_traceNorm_smul_one_of_isHermitian
      (δ.posSemidef.isHermitian.sub ρ.posSemidef.isHermitian)
      (by rw [← DensityMatrix.dist_eq, dist_comm])
    have h2 := le_traceNorm_smul_one_of_isHermitian
      (ρ.posSemidef.isHermitian.sub δ.posSemidef.isHermitian) (by rw [← DensityMatrix.dist_eq])
    have h3 := posSemidef_ofReal_smul (div_nonneg hr hη.le) (smallestEigenvalue_smul_one_le ρ)
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    have ha : η / (η + r) ≤ coneRatio ρ δ := by
      rw [le_coneRatio_iff (div_nonneg hη.le (by linarith))]
      have hid : ρ.mat - ((η / (η + r) : ℝ) : ℂ) • δ.mat = ((η / (η + r) : ℝ) : ℂ) •
          (((r : ℂ) • 1 - (δ.mat - ρ.mat)) + ((r / η : ℝ) : ℂ) • (ρ.mat - (η : ℂ) • 1)) := by
        have hsc : (η : ℂ) + (r : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_add]; field_simp [hηc, hsc]; ring
      rw [hid]; exact posSemidef_ofReal_smul (div_nonneg hη.le (by linarith)) (h1.add h3)
    have hb : (η - r) / η ≤ coneRatio δ ρ := by
      rw [le_coneRatio_iff (div_nonneg (by linarith) hη.le)]
      have hid : δ.mat - (((η - r) / η : ℝ) : ℂ) • ρ.mat =
          ((r : ℂ) • 1 - (ρ.mat - δ.mat)) + ((r / η : ℝ) : ℂ) • (ρ.mat - (η : ℂ) • 1) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_sub]; field_simp [hηc]; ring
      rw [hid]; exact h2.add h3
    have hprod : (η - r) / (η + r) ≤ coneRatio ρ δ * coneRatio δ ρ :=
      (by field_simp [hη.ne'] : (η - r) / (η + r) = (η / (η + r)) * ((η - r) / η)).trans_le
        (mul_le_mul ha hb (div_nonneg (by linarith) hη.le) (coneRatio_nonneg ρ δ))
    refine (mobius_anti (div_nonneg (by linarith) (by linarith)) hprod).trans_eq ?_
    field_simp [(by linarith : η + r ≠ 0), hη.ne']; ring
/-- Boundary characterization via the projective metric from any interior state:
$d(\rho, \delta) = 1 \iff \delta \in \partial\mathbb{S}_D$. -/
theorem projectiveDist_eq_one_iff_isBoundaryState {D : ℕ} {ρ : DensityMatrix D}
    (hρ : IsInteriorState ρ) (δ : DensityMatrix D) :
    projectiveDist ρ δ = 1 ↔ IsBoundaryState δ := by
  rw [projectiveDist_eq_one_iff, or_iff_right (coneRatio_pos_of_isInteriorState hρ δ).ne']
  exact ⟨fun h0 ↦ (isBoundaryState_iff δ).mpr fun hδ_int ↦
    (coneRatio_pos_of_isInteriorState hδ_int ρ).ne' h0,
    coneRatio_eq_zero_of_isInteriorState_of_isBoundaryState hρ⟩
/-- Diameter of $\mathbb{S}_D$ in the projective metric:
for $D \ge 2$, $\sup d(\rho, \delta) = 1$. -/
theorem sSup_projectiveDist {D : ℕ} (hD : 2 ≤ D) :
    sSup {x : ℝ | ∃ ρ δ : DensityMatrix D, x = projectiveDist ρ δ} = 1 := by
  have : NeZero D := ⟨by omega⟩
  have h1mem : (1 : ℝ) ∈ {x : ℝ | ∃ ρ δ : DensityMatrix D, x = projectiveDist ρ δ} :=
    ⟨maximallyMixedState D, pureBasisState ⟨0, by omega⟩,
      ((projectiveDist_eq_one_iff_isBoundaryState (isInteriorState_maximallyMixedState D) _).mpr
        (isBoundaryState_pureBasisState hD _)).symm⟩
  exact le_antisymm (Real.sSup_le (fun _ ⟨ρ, δ, hx⟩ ↦ hx ▸ projectiveDist_le_one ρ δ) zero_le_one)
    (le_csSup ⟨1, fun _ ⟨ρ, δ, hx⟩ ↦ hx ▸ projectiveDist_le_one ρ δ⟩ h1mem)
/-- Homeomorphism between the trace-norm topology and the projective-metric topology on
$\mathbb{S}_D^\circ$. -/
noncomputable def interiorStateHomeomorphProjective (D : ℕ) :
    InteriorState D ≃ₜ ProjectiveInteriorState D where
  toFun ρ := ⟨⟨ρ.1⟩, ρ.2⟩
  invFun x := ⟨x.1.state, x.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  continuous_toFun := Metric.continuous_iff.mpr fun ρ ε hε ↦ by
    have hη : 0 < smallestEigenvalue ρ.1 := (smallestEigenvalue_pos_iff ρ.1).mpr ρ.2
    refine ⟨smallestEigenvalue ρ.1 * ε, mul_pos hη hε, fun δ hδ ↦ ?_⟩
    change projectiveDist δ.1 ρ.1 < ε; rw [projectiveDist_comm]
    refine (projectiveDist_le_inv_smallestEigenvalue_mul_dist ρ.2 δ.1).trans_lt ?_
    rw [← Subtype.dist_eq, dist_comm]
    exact (mul_lt_mul_of_pos_left hδ (inv_pos.mpr hη)).trans_eq (inv_mul_cancel_left₀ hη.ne' ε)
  continuous_invFun := Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / 2, half_pos hε, fun y hy ↦ by
    change dist y.1.state x.1.state < ε
    have hy' : projectiveDist y.1.state x.1.state < ε / 2 := hy
    linarith [dist_le_two_mul_projectiveDist y.1.state x.1.state]⟩
@[simp] lemma interiorStateHomeomorphProjective_apply_state {D : ℕ} (ρ : InteriorState D) :
    ((interiorStateHomeomorphProjective D ρ).1).state = ρ.1 := by rfl
@[simp] lemma interiorStateHomeomorphProjective_symm_apply {D : ℕ} (x : ProjectiveInteriorState D) :
    ((interiorStateHomeomorphProjective D).symm x).1 = x.1.state := by rfl
/-- Convergence in $\mathbb{S}_D^\circ$ under the trace norm is equivalent to convergence in $d$. -/
theorem tendsto_interiorState_iff_projectiveDist {D : ℕ} {α : Type*} {l : Filter α}
    {u : α → InteriorState D} {ρ : InteriorState D} :
    Tendsto u l (𝓝 ρ) ↔ Tendsto (fun a ↦ projectiveDist (u a).1 ρ.1) l (𝓝 0) := by
  refine ⟨fun h ↦ tendsto_iff_dist_tendsto_zero.mp
      (((interiorStateHomeomorphProjective D).continuous.tendsto ρ).comp h), fun h ↦ ?_⟩
  have ht : Tendsto (fun a ↦ interiorStateHomeomorphProjective D (u a)) l
      (𝓝 (interiorStateHomeomorphProjective D ρ)) := tendsto_iff_dist_tendsto_zero.mpr h
  exact ((interiorStateHomeomorphProjective D).symm.continuous.tendsto _).comp ht

/-! ### 4. Contraction coefficient $c(\varphi)$, Birkhoff contraction, and strict positivity -/

/-- Contraction coefficient $c(\varphi)$ on $\mathbb{S}_D$. -/
noncomputable def contractionCoeff {D : ℕ} (φ : SuperOp D) : ℝ :=
  sSup {x : ℝ | ∃ A B : DensityMatrix D,
    x = projectiveDist (projectiveAction φ A) (projectiveAction φ B)}
lemma contractionCoeff_def {D : ℕ} (φ : SuperOp D) : contractionCoeff φ =
    sSup {x : ℝ | ∃ A B : DensityMatrix D,
      x = projectiveDist (projectiveAction φ A) (projectiveAction φ B)} := by rfl
private lemma contractionCoeff_zero (φ : SuperOp 0) : contractionCoeff φ = 0 := by
  have hemp : {x : ℝ | ∃ A B : DensityMatrix 0,
      x = projectiveDist (projectiveAction φ A) (projectiveAction φ B)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨A, _, _⟩ ↦ Nat.not_lt_zero 0 A.pos_dim
  rw [contractionCoeff_def, hemp, Real.sSup_empty]
lemma projectiveDist_projectiveAction_le_contractionCoeff {D : ℕ} (φ : SuperOp D)
    (A B : DensityMatrix D) :
    projectiveDist (projectiveAction φ A) (projectiveAction φ B) ≤ contractionCoeff φ :=
  le_csSup ⟨1, fun _ ⟨_, _, hx⟩ ↦ hx ▸ projectiveDist_le_one _ _⟩ ⟨A, B, rfl⟩
lemma contractionCoeff_nonneg {D : ℕ} (φ : SuperOp D) : 0 ≤ contractionCoeff φ :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ projectiveDist_nonneg _ _
/-- Contraction coefficient upper bound $c(\varphi) \le 1$. -/
lemma contractionCoeff_le_one {D : ℕ} (φ : SuperOp D) : contractionCoeff φ ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, hx⟩ ↦ hx ▸ projectiveDist_le_one _ _) zero_le_one
private lemma action_comb_of_state_comb {D : ℕ} {φ : SuperOp D} (hφ : InPosFaithfulCone φ)
    {P U V : DensityMatrix D} {c r s : ℝ}
    (hcomb : (c : ℂ) • P.mat = (r : ℂ) • U.mat + (s : ℂ) • V.mat) :
    ((r * (φ U.mat).trace.re + s * (φ V.mat).trace.re : ℝ) : ℂ) • (projectiveAction φ P).mat =
      ((r * (φ U.mat).trace.re : ℝ) : ℂ) • (projectiveAction φ U).mat +
        ((s * (φ V.mat).trace.re : ℝ) : ℂ) • (projectiveAction φ V).mat := by
  have hφP : (c : ℂ) • φ P.mat = ((r * (φ U.mat).trace.re : ℝ) : ℂ) • (projectiveAction φ U).mat +
      ((s * (φ V.mat).trace.re : ℝ) : ℂ) • (projectiveAction φ V).mat := by
    have h : φ ((c : ℂ) • P.mat) = φ ((r : ℂ) • U.mat + (s : ℂ) • V.mat) := by rw [hcomb]
    rwa [φ.map_smul, φ.map_add, φ.map_smul, φ.map_smul, ← hφ.trace_smul_projectiveAction_mat U,
      ← hφ.trace_smul_projectiveAction_mat V, hφ.trace_eq_ofReal_re U, hφ.trace_eq_ofReal_re V,
      smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  have htr := congrArg Matrix.trace hφP
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    (projectiveAction φ U).trace_eq_one, (projectiveAction φ V).trace_eq_one,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add] at htr
  rw [← htr, ← smul_smul, hφ.trace_smul_projectiveAction_mat P, hφP]
private lemma coneRatio_linear_comb_ge {D : ℕ} {P Q U' V' : DensityMatrix D} {a b p q α : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a * b < 1) (hp : 0 < p) (hq : 0 < q) (hα : 0 ≤ α)
    (hP : ((p + a * q : ℝ) : ℂ) • P.mat = (p : ℂ) • U'.mat + ((a * q : ℝ) : ℂ) • V'.mat)
    (hQ : ((q + b * p : ℝ) : ℂ) • Q.mat = (q : ℂ) • V'.mat + ((b * p : ℝ) : ℂ) • U'.mat)
    (hUV : (U'.mat - (α : ℂ) • V'.mat).PosSemidef) :
    ((p * α + a * q) / (b * p * α + q)) * ((q + b * p) / (p + a * q)) ≤ coneRatio P Q := by
  have hd1 : 0 < b * p * α + q := by positivity
  have hd2 : 0 < p + a * q := by positivity
  rw [le_coneRatio_iff (by positivity)]
  set c : ℝ := (p * q * (1 - a * b)) / ((p + a * q) * (b * p * α + q))
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (mul_pos hp hq).le (sub_nonneg.mpr hab.le))
    (mul_pos hd2 hd1).le
  have hid : P.mat -
      ((((p * α + a * q) / (b * p * α + q)) * ((q + b * p) / (p + a * q)) : ℝ) : ℂ) • Q.mat =
      (c : ℂ) • (U'.mat - (α : ℂ) • V'.mat) := by
    have hd1c : ((b * p * α + q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1.ne'
    have hd2c : ((p + a * q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd2.ne'
    ext i j; have hPi := congrFun (congrFun hP i) j; have hQi := congrFun (congrFun hQ i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hPi hQi
    simp only [c, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_div]; field_simp [hd1c, hd2c]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      at hPi hQi ⊢
    linear_combination ((b : ℂ) * (p : ℂ) * (α : ℂ) + (q : ℂ)) * hPi -
      ((p : ℂ) * (α : ℂ) + (a : ℂ) * (q : ℂ)) * hQi
  rw [hid]; exact posSemidef_ofReal_smul hc0 hUV
/-- Birkhoff contraction inequality on $\mathbb{S}_D$:
$d(\varphi \cdot \rho, \varphi \cdot \delta) \le c(\varphi) \, d(\rho, \delta)$. -/
theorem projectiveDist_projectiveAction_le {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (ρ δ : DensityMatrix D) :
    projectiveDist (projectiveAction φ ρ) (projectiveAction φ δ) ≤
      contractionCoeff φ * projectiveDist ρ δ := by
  set a := coneRatio ρ δ; set b := coneRatio δ ρ
  have ha0 : 0 ≤ a := coneRatio_nonneg ρ δ; have hb0 : 0 ≤ b := coneRatio_nonneg δ ρ
  rcases eq_or_lt_of_le (mul_nonneg ha0 hb0) with hab0 | hab_pos
  · have hd1 : projectiveDist ρ δ = 1 := by rw [projectiveDist_def, ← hab0]; norm_num
    rw [hd1, mul_one]; exact projectiveDist_projectiveAction_le_contractionCoeff φ ρ δ
  · rcases eq_or_lt_of_le (coneRatio_mul_le_one ρ δ) with hab1 | hab_lt
    · obtain rfl := (coneRatio_mul_eq_one_iff ρ δ).mp hab1; simp
    · have hne : ρ ≠ δ := fun h ↦ hab_lt.ne (by subst h; simp)
      have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h0 ↦ hab_pos.ne (by rw [← h0, zero_mul])
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h0 ↦ hab_pos.ne (by rw [← h0, mul_zero])
      have ha_lt : a < 1 := lt_of_le_of_ne (coneRatio_le_one _ _)
        (mt (coneRatio_eq_one_iff _ _).mp hne)
      have hb_lt : b < 1 := lt_of_le_of_ne (coneRatio_le_one _ _)
        (mt (coneRatio_eq_one_iff _ _).mp hne.symm)
      have sub_ne : ∀ (X Y : DensityMatrix D) (s : ℝ), s < 1 → X.mat - (s : ℂ) • Y.mat ≠ 0 :=
        fun X Y s hs h0 ↦ by
          have ht := congrArg (Complex.re ∘ Matrix.trace) h0
          simp only [Function.comp_apply, Matrix.trace_sub, Matrix.trace_smul, X.trace_eq_one,
            Y.trace_eq_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re,
            Complex.ofReal_re, Matrix.trace_zero, Complex.zero_re] at ht; linarith
      obtain ⟨tU, U, htU, _, hU_eq⟩ := exists_densityMatrix_smul_of_posSemidef
        (posSemidef_sub_coneRatio_smul ρ δ) (sub_ne ρ δ a ha_lt)
      obtain ⟨tV, V, htV, _, hV_eq⟩ := exists_densityMatrix_smul_of_posSemidef
        (posSemidef_sub_coneRatio_smul δ ρ) (sub_ne δ ρ b hb_lt)
      have hcomb1 : ((1 - a * b : ℝ) : ℂ) • ρ.mat = (tU : ℂ) • U.mat + ((a * tV : ℝ) : ℂ) • V.mat :=
        by rw [Complex.ofReal_mul, ← smul_smul, ← hU_eq, ← hV_eq]
           ext i j; simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
      have hcomb2 : ((1 - b * a : ℝ) : ℂ) • δ.mat = (tV : ℂ) • V.mat + ((b * tU : ℝ) : ℂ) • U.mat :=
        by rw [Complex.ofReal_mul, ← smul_smul, ← hV_eq, ← hU_eq]
           ext i j; simp [Complex.ofReal_sub, Complex.ofReal_mul]; ring
      set U' := projectiveAction φ U; set V' := projectiveAction φ V
      set p := tU * (φ U.mat).trace.re; set q := tV * (φ V.mat).trace.re
      have hp_pos : 0 < p := mul_pos htU (hφ.re_trace_pos U)
      have hq_pos : 0 < q := mul_pos htV (hφ.re_trace_pos V)
      have hP_act : ((p + a * q : ℝ) : ℂ) • (projectiveAction φ ρ).mat =
          (p : ℂ) • U'.mat + ((a * q : ℝ) : ℂ) • V'.mat := by
        simpa only [p, q, U', V', mul_assoc] using action_comb_of_state_comb hφ hcomb1
      have hQ_act : ((q + b * p : ℝ) : ℂ) • (projectiveAction φ δ).mat =
          (q : ℂ) • V'.mat + ((b * p : ℝ) : ℂ) • U'.mat := by
        simpa only [p, q, U', V', mul_assoc] using action_comb_of_state_comb hφ hcomb2
      set α := coneRatio U' V'; set β := coneRatio V' U'
      have hα0 : 0 ≤ α := coneRatio_nonneg U' V'; have hβ0 : 0 ≤ β := coneRatio_nonneg V' U'
      have hαβ1 : α * β ≤ 1 := coneRatio_mul_le_one U' V'
      have hm1 := coneRatio_linear_comb_ge ha_pos hb_pos hab_lt hp_pos hq_pos hα0 hP_act hQ_act
        (posSemidef_sub_coneRatio_smul U' V')
      have hm2 := coneRatio_linear_comb_ge hb_pos ha_pos (by linarith) hq_pos hp_pos hβ0
        hQ_act hP_act (posSemidef_sub_coneRatio_smul V' U')
      set Θ := ((p * α + a * q) * (q * β + b * p)) / ((b * p * α + q) * (a * q * β + p))
      have hd1 : 0 < b * p * α + q := by positivity
      have hd2 : 0 < a * q * β + p := by positivity
      have hΘ_le : Θ ≤ coneRatio (projectiveAction φ ρ) (projectiveAction φ δ) *
          coneRatio (projectiveAction φ δ) (projectiveAction φ ρ) := by
        have hmul := mul_le_mul hm1 hm2 (by positivity)
          (coneRatio_nonneg (projectiveAction φ ρ) (projectiveAction φ δ))
        have hs : (((p * α + a * q) / (b * p * α + q)) * ((q + b * p) / (p + a * q))) *
            (((q * β + b * p) / (a * q * β + p)) * ((p + a * q) / (q + b * p))) = Θ := by
          dsimp [Θ]; field_simp [hd1.ne', hd2.ne', (by positivity : p + a * q ≠ 0),
            (by positivity : q + b * p ≠ 0)]
        exact hs ▸ hmul
      have hstep2 : (1 - Θ) / (1 + Θ) ≤ projectiveDist U' V' * projectiveDist ρ δ := by
        rw [projectiveDist_def U' V', projectiveDist_def ρ δ]
        change (1 - Θ) / (1 + Θ) ≤ ((1 - α * β) / (1 + α * β)) * ((1 - a * b) / (1 + a * b))
        have h1Θ : 0 < 1 + Θ := by positivity
        have hden : 0 < p * q * (1 + a * b) * (1 + α * β) +
            2 * b * p ^ 2 * α + 2 * a * q ^ 2 * β := by positivity
        have hfrac : (1 - Θ) / (1 + Θ) = (p * q * (1 - a * b) * (1 - α * β)) /
            (p * q * (1 + a * b) * (1 + α * β) + 2 * b * p ^ 2 * α + 2 * a * q ^ 2 * β) := by
          rw [div_eq_div_iff h1Θ.ne' hden.ne']; dsimp [Θ]; field_simp [hd1.ne', hd2.ne']; ring
        rw [hfrac, div_mul_div_comm, div_le_div_iff₀ hden (mul_pos (by nlinarith) (by nlinarith))]
        have hw : 0 ≤ 2 * b * p ^ 2 * α + 2 * a * q ^ 2 * β := by positivity
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - α * β)
          (by linarith : 0 ≤ 1 - a * b)) hw]
      exact ((mobius_anti (by positivity) hΘ_le).trans hstep2).trans (mul_le_mul_of_nonneg_right
        (projectiveDist_projectiveAction_le_contractionCoeff φ U V) (projectiveDist_nonneg ρ δ))
/-- Strict contraction $c(\varphi) < 1$ when $\varphi$ is strictly positive. -/
theorem IsStrictlyPositiveSuperOp.contractionCoeff_lt_one {D : ℕ} {φ : SuperOp D}
    (hφ : IsStrictlyPositiveSuperOp φ) : contractionCoeff φ < 1 := by
  by_cases hD : D = 0
  · subst hD; rw [contractionCoeff_zero]; exact zero_lt_one
  · have : NeZero D := ⟨hD⟩
    let g : DensityMatrix D → ProjectiveInteriorState D := fun ρ ↦
      interiorStateHomeomorphProjective D
        ⟨projectiveAction φ ρ, hφ.isInteriorState_projectiveAction ρ⟩
    have hg : Continuous g := (interiorStateHomeomorphProjective D).continuous.comp
      (hφ.inPosFaithfulCone.continuous_projectiveAction.subtype_mk _)
    have hF : Continuous (fun p : DensityMatrix D × DensityMatrix D ↦ dist (g p.1) (g p.2)) :=
      continuous_dist.comp ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_univ (X := DensityMatrix D × DensityMatrix D)).exists_isMaxOn
      Set.univ_nonempty hF.continuousOn
    have hlt : dist (g p₀.1) (g p₀.2) < 1 := lt_of_le_of_ne (projectiveDist_le_one _ _) fun h1 ↦
      (isBoundaryState_iff _).mp ((projectiveDist_eq_one_iff_isBoundaryState
        (hφ.isInteriorState_projectiveAction p₀.1) (projectiveAction φ p₀.2)).mp h1)
        (hφ.isInteriorState_projectiveAction p₀.2)
    refine (Real.sSup_le ?_ dist_nonneg).trans_lt hlt
    rintro _ ⟨A, B, rfl⟩; exact isMaxOn_iff.mp hp₀ (A, B) (Set.mem_univ _)
/-- If $\varphi$ maps some state to $\mathbb{S}_D^\circ$ and some state to $\partial\mathbb{S}_D$,
then $c(\varphi) = 1$. -/
theorem contractionCoeff_eq_one_of_interior_of_boundary {D : ℕ} (φ : SuperOp D)
    {ρ δ : DensityMatrix D} (hρ : IsInteriorState (projectiveAction φ ρ))
    (hδ : IsBoundaryState (projectiveAction φ δ)) : contractionCoeff φ = 1 :=
  le_antisymm (contractionCoeff_le_one φ) (((projectiveDist_eq_one_iff_isBoundaryState hρ _).mpr hδ)
    ▸ projectiveDist_projectiveAction_le_contractionCoeff φ ρ δ)
/-- Submultiplicativity of the contraction coefficient:
$c(\varphi \circ \psi) \le c(\varphi) \, c(\psi)$. -/
theorem contractionCoeff_comp_le {D : ℕ} {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) :
    contractionCoeff (φ.comp ψ) ≤ contractionCoeff φ * contractionCoeff ψ := by
  refine Real.sSup_le (fun _ ⟨A, B, hx⟩ ↦ ?_)
    (mul_nonneg (contractionCoeff_nonneg φ) (contractionCoeff_nonneg ψ))
  rw [hx, hφ.projectiveAction_comp hψ A, hφ.projectiveAction_comp hψ B]
  exact (projectiveDist_projectiveAction_le hφ _ _).trans
    (mul_le_mul_of_nonneg_left (projectiveDist_projectiveAction_le_contractionCoeff ψ A B)
      (contractionCoeff_nonneg φ))
private lemma re_hsInner_pos_of_interiorState {D : ℕ} (δ : InteriorState D) (B : DensityMatrix D) :
    0 < (hsInner δ.1.mat B.mat).re := by
  rw [re_hsInner_comm]
  have hB0 : B.mat ≠ 0 := fun h0 ↦ by
    have htr := B.trace_eq_one; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  exact re_hsInner_pos_of_posSemidef_of_posDef B.posSemidef hB0 ((isInteriorState_iff δ.1).mp δ.2)
private lemma coneRatio_le_re_hsInner_div {D : ℕ} (A B σ : DensityMatrix D)
    (hpos : 0 < (hsInner B.mat σ.mat).re) :
    coneRatio A B ≤ (hsInner A.mat σ.mat).re / (hsInner B.mat σ.mat).re := by
  rw [le_div_iff₀ hpos]
  have hp := re_hsInner_nonneg_of_posSemidef σ.posSemidef (posSemidef_sub_coneRatio_smul A B)
  rw [re_hsInner_sub_smul, re_hsInner_comm σ.mat A.mat, re_hsInner_comm σ.mat B.mat] at hp; linarith
private lemma le_coneRatio_iff_forall_interiorState {D : ℕ} [NeZero D]
    {A B : DensityMatrix D} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ coneRatio A B ↔ ∀ δ : InteriorState D,
      r ≤ (hsInner δ.1.mat A.mat).re / (hsInner δ.1.mat B.mat).re := by
  refine ⟨fun hle δ ↦ hle.trans (by
    rw [re_hsInner_comm δ.1.mat A.mat, re_hsInner_comm δ.1.mat B.mat]
    exact coneRatio_le_re_hsInner_div A B δ.1
      (re_hsInner_comm δ.1.mat B.mat ▸ re_hsInner_pos_of_interiorState δ B)), fun hall ↦ ?_⟩
  rw [le_coneRatio_iff hr]; set H := A.mat - (r : ℂ) • B.mat
  have hH := A.posSemidef.isHermitian.sub (isHermitian_ofReal_smul r B.posSemidef.isHermitian)
  have hpair_int : ∀ δ : InteriorState D, 0 ≤ (hsInner δ.1.mat H).re := fun δ ↦ by
    have hle := (le_div_iff₀ (re_hsInner_pos_of_interiorState δ B)).mp (hall δ)
    change 0 ≤ (hsInner δ.1.mat (A.mat - (r : ℂ) • B.mat)).re; rw [re_hsInner_sub_smul]; linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ Complex.nonneg_iff.mpr
    ⟨?_, (im_dotProduct_mulVec_of_isHermitian hH v).symm⟩
  rw [← hsInner_outerProductMatrix_left]
  by_cases hP0 : outerProductMatrix v = 0
  · rw [hP0, hsInner_def]; simp
  · obtain ⟨S, σ, hS_pos, _, hP_eq⟩ :=
      exists_densityMatrix_smul_of_posSemidef (outerProductMatrix_posSemidef v) hP0
    rw [hP_eq, hsInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    refine mul_nonneg hS_pos.le ?_; by_contra! hX_neg
    set X := (hsInner σ.mat H).re; set Y := (hsInner (maximallyMixedState D).mat H).re
    set M := max Y 0 + 1; have hden : 0 < -X + 2 * M := by linarith [le_max_right Y 0]
    set t := (-X) / (-X + 2 * M); have ht0 : 0 < t := div_pos (neg_pos.mpr hX_neg) hden
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [le_max_right Y 0])
    have hval := hpair_int ⟨convexCombState σ (maximallyMixedState D) ht0.le ht1,
      isInteriorState_convexCombState σ (isInteriorState_maximallyMixedState D) ht0 ht1⟩
    rw [convexCombState_mat, hsInner_add_left, hsInner_smul_left, hsInner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hval
    have hmul := mul_nonneg hden.le hval
    have hcalc : (-X + 2 * M) * ((1 - t) * X + t * Y) = X * (2 * M - Y) := by
      dsimp [t]; field_simp [hden.ne']; ring
    rw [hcalc] at hmul; nlinarith [le_max_left Y 0, le_max_right Y 0]
private noncomputable def interiorContractionCoeff {D : ℕ} (φ : SuperOp D) : ℝ :=
  sSup {x : ℝ | ∃ δ δ' : InteriorState D,
    x = projectiveDist (projectiveAction φ δ.1) (projectiveAction φ δ'.1)}
private lemma bddAbove_interior_set {D : ℕ} (φ : SuperOp D) : BddAbove {x : ℝ | ∃ δ δ' :
    InteriorState D, x = projectiveDist (projectiveAction φ δ.1) (projectiveAction φ δ'.1)} :=
  ⟨1, fun _ ⟨_, _, h⟩ ↦ h ▸ projectiveDist_le_one _ _⟩
private lemma interiorContractionCoeff_le_contractionCoeff {D : ℕ} (φ : SuperOp D) :
    interiorContractionCoeff φ ≤ contractionCoeff φ :=
  Real.sSup_le (fun _ ⟨δ, δ', hx⟩ ↦ hx ▸ projectiveDist_projectiveAction_le_contractionCoeff φ
    δ.1 δ'.1) (contractionCoeff_nonneg φ)
private lemma contractionCoeff_le_interiorContractionCoeff_adjoint {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ)) :
    contractionCoeff φ ≤ interiorContractionCoeff (superOpAdjoint φ) := by
  let φ' := superOpAdjoint φ; set C := interiorContractionCoeff φ'
  have hC0 : 0 ≤ C := Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ projectiveDist_nonneg _ _
  have hC1 : C ≤ 1 :=
    (interiorContractionCoeff_le_contractionCoeff _).trans (contractionCoeff_le_one _)
  refine Real.sSup_le (fun _ ⟨ρ, ρ', hx⟩ ↦ ?_) hC0; rw [hx]; have : NeZero D := ⟨ρ.pos_dim.ne'⟩
  let A := projectiveAction φ ρ; let B := projectiveAction φ ρ'
  set θ := (1 - C) / (1 + C); have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hφ'_adj : InPosFaithfulCone (superOpAdjoint φ') := by rwa [superOpAdjoint_involutive]
  have hadj_int : ∀ δ : InteriorState D, IsInteriorState (projectiveAction φ' δ.1) :=
    fun δ ↦ hφ_adj.isInteriorState_projectiveAction_of_adjoint hφ'_adj δ.2
  have hpair_eq : ∀ (δ : InteriorState D) (σ : DensityMatrix D),
      (hsInner δ.1.mat (projectiveAction φ σ).mat).re = (φ σ.mat).trace.re⁻¹ *
        (φ' δ.1.mat).trace.re * (hsInner (projectiveAction φ' δ.1).mat σ.mat).re := fun δ σ ↦ by
    rw [hφ.projectiveAction_mat_re σ, hsInner_smul_right, Complex.re_ofReal_mul,
      re_hsInner_comm δ.1.mat (φ σ.mat), hsInner_superOp_apply, re_hsInner_comm σ.mat (φ' δ.1.mat)]
    have hadj_smul : φ' δ.1.mat = ((φ' δ.1.mat).trace.re : ℂ) • (projectiveAction φ' δ.1).mat := by
      rw [← hφ_adj.trace_eq_ofReal_re δ.1]; exact (hφ_adj.trace_smul_projectiveAction_mat δ.1).symm
    conv_lhs => rw [hadj_smul]
    rw [hsInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, mul_assoc]
  let F : InteriorState D → ℝ := fun δ ↦ (hsInner δ.1.mat A.mat).re / (hsInner δ.1.mat B.mat).re
  let G : InteriorState D → ℝ := fun δ' ↦ (hsInner δ'.1.mat B.mat).re / (hsInner δ'.1.mat A.mat).re
  have hG_pos : ∀ δ' : InteriorState D, 0 < G δ' := fun δ' ↦
    div_pos (re_hsInner_pos_of_interiorState δ' B) (re_hsInner_pos_of_interiorState δ' A)
  have hFG_ge : ∀ δ δ' : InteriorState D, θ ≤ F δ * G δ' := fun δ δ' ↦ by
    let X := projectiveAction φ' δ.1; let X' := projectiveAction φ' δ'.1
    have hpos1 := re_hsInner_pos_of_interiorState ⟨X', hadj_int δ'⟩ ρ
    have hpos2 := re_hsInner_pos_of_interiorState ⟨X, hadj_int δ⟩ ρ'
    have htρ := hφ.re_trace_pos ρ; have htρ' := hφ.re_trace_pos ρ'
    have hsδ := hφ_adj.re_trace_pos δ.1; have hsδ' := hφ_adj.re_trace_pos δ'.1
    have hFG_id : F δ * G δ' = ((hsInner X.mat ρ.mat).re / (hsInner X'.mat ρ.mat).re) *
        ((hsInner X'.mat ρ'.mat).re / (hsInner X.mat ρ'.mat).re) := by
      dsimp [F, G, A, B, X, X'] at hpos1 hpos2 ⊢
      rw [hpair_eq δ ρ, hpair_eq δ ρ', hpair_eq δ' ρ', hpair_eq δ' ρ]; dsimp [φ'] at hsδ hsδ' ⊢
      field_simp [htρ.ne', htρ'.ne', hsδ.ne', hsδ'.ne', hpos1.ne', hpos2.ne']
    have hd_le_C : projectiveDist X X' ≤ C := le_csSup (bddAbove_interior_set _) ⟨δ, δ', rfl⟩
    have hθ_le_m : θ ≤ coneRatio X X' * coneRatio X' X := by
      rw [projectiveDist_def] at hd_le_C
      have hm0 := mul_nonneg (coneRatio_nonneg X X') (coneRatio_nonneg X' X)
      rw [div_le_iff₀ (by linarith)] at hd_le_C
      dsimp [θ]; rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [hFG_id]; exact hθ_le_m.trans (mul_le_mul (coneRatio_le_re_hsInner_div X X' ρ hpos1)
      (coneRatio_le_re_hsInner_div X' X ρ' hpos2) (coneRatio_nonneg X' X)
      ((coneRatio_nonneg X X').trans (coneRatio_le_re_hsInner_div X X' ρ hpos1)))
  have hm1_G : ∀ δ' : InteriorState D, θ ≤ coneRatio A B * G δ' := fun δ' ↦ by
    rw [← div_le_iff₀ (hG_pos δ'),
      le_coneRatio_iff_forall_interiorState (div_nonneg hθ0 (hG_pos δ').le)]
    exact fun δ ↦ (div_le_iff₀ (hG_pos δ')).mpr (hFG_ge δ δ')
  have hθ_le_prod : θ ≤ coneRatio A B * coneRatio B A := by
    rcases eq_or_lt_of_le (coneRatio_nonneg A B) with hm₁0 | hm₁_pos
    · have h0 := hm1_G default; rw [← hm₁0, zero_mul] at h0 ⊢; exact h0
    · rw [mul_comm, ← div_le_iff₀ hm₁_pos,
        le_coneRatio_iff_forall_interiorState (div_nonneg hθ0 hm₁_pos.le)]
      exact fun δ' ↦ (div_le_iff₀ hm₁_pos).mpr (by linarith [hm1_G δ'])
  refine (mobius_anti hθ0 hθ_le_prod).trans_eq ?_
  dsimp [θ]; field_simp [(by linarith : 1 + C ≠ 0)]; ring
/-- Adjoint invariance of the contraction coefficient: $c(\varphi) = c(\varphi^\dagger)$. -/
theorem contractionCoeff_eq_adjoint {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ)) :
    contractionCoeff φ = contractionCoeff (superOpAdjoint φ) := by
  have h1 := (contractionCoeff_le_interiorContractionCoeff_adjoint hφ hφ_adj).trans
    (interiorContractionCoeff_le_contractionCoeff (superOpAdjoint φ))
  have h2 := contractionCoeff_le_interiorContractionCoeff_adjoint hφ_adj
    (by rwa [superOpAdjoint_involutive])
  rw [superOpAdjoint_involutive] at h2
  exact le_antisymm h1 (h2.trans (interiorContractionCoeff_le_contractionCoeff φ))
/-- Characterization of $c(\varphi)$ as the supremum of $d(\varphi \cdot \delta, \varphi \cdot
\delta')$ over interior states $\delta, \delta' \in \mathbb{S}_D^\circ$. -/
theorem contractionCoeff_eq_sSup_interiorStates {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ)) :
    contractionCoeff φ = sSup {x : ℝ | ∃ δ δ' : InteriorState D,
      x = projectiveDist (projectiveAction φ δ.1) (projectiveAction φ δ'.1)} := by
  change contractionCoeff φ = interiorContractionCoeff φ
  refine le_antisymm ?_ (interiorContractionCoeff_le_contractionCoeff φ)
  rw [contractionCoeff_eq_adjoint hφ hφ_adj]
  have h := contractionCoeff_le_interiorContractionCoeff_adjoint hφ_adj
    (by rwa [superOpAdjoint_involutive])
  rwa [superOpAdjoint_involutive] at h
/-- Strict contraction characterization: $c(\varphi) < 1 \iff \varphi$ is strictly positive
whenever $\varphi, \varphi^\dagger \in \mathcal{P}(\mathbb{M}_D)$. -/
theorem contractionCoeff_lt_one_iff_isStrictlyPositiveSuperOp {D : ℕ} {φ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hφ_adj : InPosFaithfulCone (superOpAdjoint φ)) :
    contractionCoeff φ < 1 ↔ IsStrictlyPositiveSuperOp φ := by
  refine ⟨fun hlt ↦ ?_, IsStrictlyPositiveSuperOp.contractionCoeff_lt_one⟩
  by_contra hnot; rw [isStrictlyPositiveSuperOp_def] at hnot; push Not at hnot
  obtain ⟨X, hX⟩ := hnot; have : NeZero D := ⟨X.pos_dim.ne'⟩
  have hX_bnd : IsBoundaryState (projectiveAction φ X) := by
    rw [isBoundaryState_iff, isInteriorState_iff]; intro hpd; apply hX; change (φ X.mat).PosDef
    rw [← hφ.trace_smul_projectiveAction_mat X, hφ.trace_eq_ofReal_re X]
    exact posDef_ofReal_smul (hφ.re_trace_pos X) hpd
  linarith [contractionCoeff_eq_one_of_interior_of_boundary φ
    (hφ.isInteriorState_projectiveAction_of_adjoint hφ_adj (isInteriorState_maximallyMixedState D))
    hX_bnd]

/-! ### 5. Lower semi-continuity and Borel measurability of `contractionCoeff` -/

/-- Symmetric faithful positive cone $\mathcal{P}(\mathbb{M}_D) \cap \mathcal{P}^\dagger$. -/
def BothPosFaithfulCone (D : ℕ) : Set (SuperOp D) :=
  {φ : SuperOp D | InPosFaithfulCone φ ∧ InPosFaithfulCone (superOpAdjoint φ)}
lemma bothPosFaithfulCone_def (D : ℕ) : BothPosFaithfulCone D =
    {φ : SuperOp D | InPosFaithfulCone φ ∧ InPosFaithfulCone (superOpAdjoint φ)} := by rfl
@[simp, grind =] lemma mem_bothPosFaithfulCone_iff {D : ℕ} (φ : SuperOp D) :
    φ ∈ BothPosFaithfulCone D ↔ InPosFaithfulCone φ ∧ InPosFaithfulCone (superOpAdjoint φ) := by rfl
private lemma projectiveDist_action_perturbation_lt {D : ℕ} {φ ψ : SuperOp D}
    (hφ : InPosFaithfulCone φ) (hψ : InPosFaithfulCone ψ) {δ : DensityMatrix D}
    (hint : IsInteriorState (projectiveAction φ δ)) {η₀ ε : ℝ} (hη₀_pos : 0 < η₀)
    (hη₀ : η₀ ≤ (φ δ.mat).trace.re)
    (hdist : ‖ψ - φ‖ < η₀ * smallestEigenvalue (projectiveAction φ δ) * ε / 4) :
    projectiveDist (projectiveAction φ δ) (projectiveAction ψ δ) < ε / 2 := by
  set η := smallestEigenvalue (projectiveAction φ δ)
  have hη : 0 < η := (smallestEigenvalue_pos_iff _).mpr hint
  have h1 := projectiveDist_le_inv_smallestEigenvalue_mul_dist hint (projectiveAction ψ δ)
  rw [dist_comm] at h1
  have h3 : η⁻¹ * ((2 / η₀) * ‖ψ - φ‖) < η⁻¹ * ((2 / η₀) * (η₀ * η * ε / 4)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdist (div_pos zero_lt_two hη₀_pos))
      (inv_pos.mpr hη)
  have h4 : η⁻¹ * ((2 / η₀) * (η₀ * η * ε / 4)) = ε / 2 := by field_simp [hη.ne', hη₀_pos.ne']; ring
  exact (h1.trans (mul_le_mul_of_nonneg_left (hφ.dist_projectiveAction_le hψ δ hη₀_pos hη₀)
    (inv_nonneg.mpr hη.le))).trans_lt (h3.trans_eq h4)
/-- Lower semi-continuity of $c(\cdot)$ on $\mathcal{P}(\mathbb{M}_D) \cap \mathcal{P}^\dagger$. -/
theorem lowerSemicontinuousOn_contractionCoeff (D : ℕ) :
    LowerSemicontinuousOn contractionCoeff (BothPosFaithfulCone D) := by
  rw [lowerSemicontinuousOn_iff]; intro φ hφ y hy
  rcases lt_or_ge y 0 with hy_neg | hy0
  · exact Filter.Eventually.of_forall fun ψ ↦ hy_neg.trans_le (contractionCoeff_nonneg ψ)
  · have : NeZero D := ⟨fun h0 ↦ by subst h0; rw [contractionCoeff_zero] at hy; linarith⟩
    obtain ⟨hφ_cone, hφ_adj⟩ := (mem_bothPosFaithfulCone_iff φ).mp hφ
    rw [contractionCoeff_eq_sSup_interiorStates hφ_cone hφ_adj] at hy
    obtain ⟨_, ⟨δ, δ', rfl⟩, hy_lt⟩ := (lt_csSup_iff (bddAbove_interior_set φ)
      ⟨0, default, default, (projectiveDist_self _).symm⟩).mp hy
    set d₀ := projectiveDist (projectiveAction φ δ.1) (projectiveAction φ δ'.1)
    set ε := (d₀ - y) / 2; have hε : 0 < ε := half_pos (sub_pos.mpr hy_lt)
    have hint1 := hφ_cone.isInteriorState_projectiveAction_of_adjoint hφ_adj δ.2
    have hint2 := hφ_cone.isInteriorState_projectiveAction_of_adjoint hφ_adj δ'.2
    have hη₁ := (smallestEigenvalue_pos_iff _).mpr hint1
    have hη₂ := (smallestEigenvalue_pos_iff _).mpr hint2
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := hφ_cone.exists_lower_bound_re_trace
    refine Metric.mem_nhdsWithin_iff.mpr ⟨min (η₀ * smallestEigenvalue (projectiveAction φ δ.1) *
      ε / 4) (η₀ * smallestEigenvalue (projectiveAction φ δ'.1) * ε / 4),
      lt_min (by positivity) (by positivity), ?_⟩
    rintro ψ ⟨hball, hψ⟩; obtain ⟨hψ_cone, _⟩ := (mem_bothPosFaithfulCone_iff ψ).mp hψ
    rw [Metric.mem_ball, SuperOp.dist_eq] at hball
    have hb1 := projectiveDist_action_perturbation_lt hφ_cone hψ_cone hint1 hη₀_pos (hη₀ δ.1)
      (hball.trans_le (min_le_left _ _))
    have hb2 := projectiveDist_action_perturbation_lt hφ_cone hψ_cone hint2 hη₀_pos (hη₀ δ'.1)
      (hball.trans_le (min_le_right _ _))
    rw [projectiveDist_comm] at hb2; change y < contractionCoeff ψ; dsimp [d₀, ε] at hb1 hb2 ⊢
    linarith [projectiveDist_triangle (projectiveAction φ δ.1) (projectiveAction ψ δ.1)
      (projectiveAction φ δ'.1), projectiveDist_triangle (projectiveAction ψ δ.1)
      (projectiveAction ψ δ'.1) (projectiveAction φ δ'.1),
      projectiveDist_projectiveAction_le_contractionCoeff ψ δ.1 δ'.1]
lemma measurableSet_bothPosFaithfulCone (D : ℕ) : MeasurableSet (BothPosFaithfulCone D) :=
  (measurableSet_inPosFaithfulCone D).inter
    ((continuous_superOpAdjoint D).measurable (measurableSet_inPosFaithfulCone D))
lemma measurableSet_bothPosFaithfulCone_lt_contractionCoeff (D : ℕ) (t : ℝ) :
    MeasurableSet {φ : SuperOp D | φ ∈ BothPosFaithfulCone D ∧ t < contractionCoeff φ} := by
  obtain ⟨U, hU_open, hU_eq⟩ :=
    lowerSemicontinuousOn_iff_preimage_Ioi.mp (lowerSemicontinuousOn_contractionCoeff D) t
  change MeasurableSet (BothPosFaithfulCone D ∩ contractionCoeff ⁻¹' Set.Ioi t)
  rw [hU_eq]; exact (measurableSet_bothPosFaithfulCone D).inter hU_open.measurableSet
/-- Borel measurability of the guarded contraction coefficient on $\mathcal{L}(\mathbb{M}_D)$. -/
theorem measurable_ite_bothPosFaithfulCone_contractionCoeff (D : ℕ)
    [DecidablePred (· ∈ BothPosFaithfulCone D)] (c : ℝ) :
    Measurable (fun φ : SuperOp D ↦
      if φ ∈ BothPosFaithfulCone D then contractionCoeff φ else c) := by
  refine measurable_of_Ioi fun t ↦ ?_
  have heq : (fun φ : SuperOp D ↦
      if φ ∈ BothPosFaithfulCone D then contractionCoeff φ else c) ⁻¹' Set.Ioi t =
      {φ : SuperOp D | φ ∈ BothPosFaithfulCone D ∧ t < contractionCoeff φ} ∪
        (if t < c then (BothPosFaithfulCone D)ᶜ else ∅) := by
    ext φ; by_cases hφ : φ ∈ BothPosFaithfulCone D
    · simp only [hφ, ↓reduceIte, Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq,
        true_and]; split_ifs <;> simp [hφ]
    · simp only [hφ, ↓reduceIte, Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq,
        false_and, false_or]; split_ifs with htc <;> simp [hφ, htc]
  rw [heq]; refine (measurableSet_bothPosFaithfulCone_lt_contractionCoeff D t).union ?_
  split_ifs; exacts [(measurableSet_bothPosFaithfulCone D).compl, MeasurableSet.empty]
/-- Almost-everywhere Borel measurability of $\omega \mapsto c(f(\omega))$. -/
lemma aemeasurable_contractionCoeff_comp {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → SuperOp D} (hf : AEMeasurable f μ)
    (hcone : ∀ᵐ ω ∂μ, f ω ∈ BothPosFaithfulCone D) :
    AEMeasurable (fun ω ↦ contractionCoeff (f ω)) μ := by
  classical
  refine ((measurable_ite_bothPosFaithfulCone_contractionCoeff D 1).comp_aemeasurable hf).congr ?_
  filter_upwards [hcone] with ω hω; simp only [Function.comp_apply, hω, ↓reduceIte]
lemma aestronglyMeasurable_contractionCoeff_comp {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → SuperOp D} (hf : AEMeasurable f μ)
    (hcone : ∀ᵐ ω ∂μ, f ω ∈ BothPosFaithfulCone D) :
    AEStronglyMeasurable (fun ω ↦ contractionCoeff (f ω)) μ :=
  (aemeasurable_contractionCoeff_comp hf hcone).aestronglyMeasurable

end Papers.arxiv_2509_08924
