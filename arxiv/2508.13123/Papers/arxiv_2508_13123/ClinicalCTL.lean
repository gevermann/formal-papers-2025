module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Beilina, I. Gainova, G. Bocharov, "A
   time-adaptive optimization approach for reconstructing immune response in a mathematical
   model of acute HIV infection using clinical data", arXiv:2508.13123 (v1),
   https://arxiv.org/abs/2508.13123v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13123.ForwardModel
public import Papers.arxiv_2508_13123.TimeMeshFEM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clinical Acute HIV-1 Datasets, Linear Spline Interpolation, Residuals, and CTL Response

This module formalizes in Lean under standard Lean axioms the clinical data-assimilation and
cytotoxic
T-lymphocyte (CTL) initialization framework for the acute HIV-1 parameter identification problem:
continuous piecewise-linear spline interpolation and nodal mesh-to-mesh re-interpolation on
arbitrary finite-element time partitions, the untreated one-year clinical viral-load and CD4+
T-cell datasets for four patients, node-normalized logarithmic relative residuals $R_1$ and $R_2$,
and the CTL effector immune-response model for $d(t)$ and $E^0(t)$ across all four patient
parameter regimes.

## Main declarations

* `Papers.arxiv_2508_13123.TimePartition.linearSplineInterp`,
  `Papers.arxiv_2508_13123.TimePartition.reinterpolateNodal`: continuous piecewise-linear
  spline interpolation across the ordered nodes of any `TimePartition T` and nodal mesh-to-mesh
  re-interpolation, with exact nodal reproduction `TimePartition.linearSplineInterp_nodes`, global
  continuity `TimePartition.continuous_linearSplineInterp`, and convex-hull range preservation.
* `Papers.arxiv_2508_13123.ClinicalPatientSample`,
  `Papers.arxiv_2508_13123.patient1Sample`, `Papers.arxiv_2508_13123.patient2Sample`,
  `Papers.arxiv_2508_13123.patient3Sample`, `Papers.arxiv_2508_13123.patient4Sample`,
  `Papers.arxiv_2508_13123.clinicalSamplePartition`: exact rational 8-point untreated acute
  HIV-1 clinical datasets and the one-year sampling partition on $[0, 363]$.
* `Papers.arxiv_2508_13123.interpTCellObs`, `Papers.arxiv_2508_13123.interpVirusObs`,
  `Papers.arxiv_2508_13123.interpVirusLogSplineObs`: linearly interpolated CD4+ T-cell and
  viral-load observation curves $g_1^0(t)$ and $g_2^0(t)$, proved globally continuous, strictly
  positive ($g_1^0(t) \ge 280000$, $g_2^0(t) \ge 1$), and bounded in base-10 logarithm by the
  sharp patient peaks ($31/4$, $7$, $37/5$, $6$) both directly and after nodal re-interpolation
  onto `TimePartition.initialClinicalMesh`.
* `Papers.arxiv_2508_13123.TimePartition.nodeCount`,
  `Papers.arxiv_2508_13123.TimePartition.relativeVirusResidual`,
  `Papers.arxiv_2508_13123.TimePartition.relativeTCellResidual`,
  `Papers.arxiv_2508_13123.TimePartition.relativeVirusResidualL2`,
  `Papers.arxiv_2508_13123.TimePartition.relativeTCellResidualL2`: mesh node count $\mathrm{nno}$
  and logarithmic relative residuals $R_1$, $R_2$ together with their $L^2(0, T)$ norms and exact
  vanishing characterizations.
* `Papers.arxiv_2508_13123.CTLResponseParams`, `Papers.arxiv_2508_13123.ctlKappa`,
  `Papers.arxiv_2508_13123.ctlResponseFactor`, `Papers.arxiv_2508_13123.ctlDelta1`,
  `Papers.arxiv_2508_13123.ctlDeathRate`, `Papers.arxiv_2508_13123.ctlInitControl`,
  `Papers.arxiv_2508_13123.patient1CTLParams`, `Papers.arxiv_2508_13123.patient2CTLParams`,
  `Papers.arxiv_2508_13123.patient3CTLParams`, `Papers.arxiv_2508_13123.patient4CTLParams`:
  the CTL effector response model, equal-onset continuity and full `IsAdmissibleDeathRate` /
  `admissibleControlSet` membership for Patients 1 and 4, and box bounds, $L^2$ integrability, and
  the $t = 1$ onset jump discontinuity characterization for Patients 2 and 3.

## Source correspondence

* `HIV_2025_v14.tex`, Section 2, Tables 2--3, lines 595--695: `ClinicalPatientSample`,
  `patient1Sample`,
  `patient2Sample`, `patient3Sample`, `patient4Sample`, `clinicalSamplePartition`.
* `HIV_2025_v14.tex`, Section 8, lines
  1755--1763: `TimePartition.linearSplineInterp`, `TimePartition.reinterpolateNodal`,
  `interpTCellObs`, `interpVirusObs`, `interpVirusLogSplineObs`.
* `HIV_2025_v14.tex`, Section 8, `\label{residR}` and Table 4, lines 1775--1783 and 1888--1963:
  `TimePartition.nodeCount`,
  `TimePartition.relativeVirusResidual`, `TimePartition.relativeTCellResidual`,
  `TimePartition.relativeVirusResidualL2`, `TimePartition.relativeTCellResidualL2`.
* `HIV_2025_v14.tex`, Section 8, lines 1808--2350: `CTLResponseParams`,
  `ctlKappa`, `ctlResponseFactor`, `ctlDelta1`, `ctlDeathRate`, `ctlInitControl`,
  `patient1CTLParams`, `patient2CTLParams`, `patient3CTLParams`, `patient4CTLParams`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2508_13123

/-! ### 1. Piecewise-Linear Spline Interpolation on Arbitrary `TimePartition T` -/

namespace TimePartition

variable {T : ℝ}

/-- Continuous piecewise-linear spline interpolation of nodal values `y : Fin (Q.N + 1) → ℝ`
across the ordered mesh nodes `Q.nodes j` of `Q : TimePartition T`, clamped to `y 0` on
$(-\infty, 0]$ and to `y (Fin.last Q.N)` on $(T, \infty)$. -/
noncomputable def linearSplineInterp (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then y 0
  else if T < t then y (Fin.last Q.N)
  else ∑ k : Fin Q.N, Set.indicator (Q.cell k)
    (fun s ↦ y k.castSucc +
      ((s - Q.nodes k.castSucc) / Q.step k) * (y k.succ - y k.castSucc)) t

/-- Explicit unfolding of `TimePartition.linearSplineInterp`. -/
theorem linearSplineInterp_def (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) (t : ℝ) :
    Q.linearSplineInterp y t =
      if t ≤ 0 then y 0
      else if T < t then y (Fin.last Q.N)
      else ∑ k : Fin Q.N, Set.indicator (Q.cell k)
        (fun s ↦ y k.castSucc +
          ((s - Q.nodes k.castSucc) / Q.step k) * (y k.succ - y k.castSucc)) t := rfl

/-- On $(-\infty, 0]$, `linearSplineInterp` takes the left endpoint value `y 0`. -/
theorem linearSplineInterp_of_le_zero (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) {t : ℝ}
    (ht : t ≤ 0) : Q.linearSplineInterp y t = y 0 := by simp [linearSplineInterp, ht]

/-- Evaluation of `linearSplineInterp` at $t = 0$. -/
@[simp, grind =] theorem linearSplineInterp_zero (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) :
    Q.linearSplineInterp y 0 = y 0 := Q.linearSplineInterp_of_le_zero y le_rfl

/-- On $(T, \infty)$, `linearSplineInterp` takes the right endpoint value `y (Fin.last Q.N)`. -/
theorem linearSplineInterp_of_gt_horizon (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) {t : ℝ}
    (ht : T < t) : Q.linearSplineInterp y t = y (Fin.last Q.N) := by
  simp [linearSplineInterp, not_le.mpr (Q.pos_horizon.trans ht), ht]

/-- On the $k$-th cell $J_k = (t_k, t_{k+1}]$, `linearSplineInterp` agrees with the local affine
interpolant between `Q.nodes k.castSucc` and `Q.nodes k.succ`. -/
theorem linearSplineInterp_of_mem_cell (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ)
    {k : Fin Q.N} {t : ℝ} (ht : t ∈ Q.cell k) :
    Q.linearSplineInterp y t =
      y k.castSucc + ((t - Q.nodes k.castSucc) / Q.step k) * (y k.succ - y k.castSucc) := by
  have htIoc := Q.cell_subset_Ioc k ht
  simp only [linearSplineInterp, not_le.mpr htIoc.1, not_lt.mpr htIoc.2, ↓reduceIte]
  rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ Set.indicator_of_notMem (fun htj ↦ hjk (Q.eq_of_mem_cell htj ht)) _)
      (fun hk_mem ↦ absurd (Finset.mem_univ k) hk_mem), Set.indicator_of_mem ht]

/-- Exact nodal interpolation: `Q.linearSplineInterp y (Q.nodes j) = y j` for every node `j`. -/
@[simp, grind =] theorem linearSplineInterp_nodes (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ)
    (j : Fin (Q.N + 1)) : Q.linearSplineInterp y (Q.nodes j) = y j := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [Q.nodes_zero, Q.linearSplineInterp_zero]
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    rw [Q.linearSplineInterp_of_mem_cell y (Q.nodes_succ_mem_cell k), ← Q.step_def k,
      div_self (Q.step_pos k).ne', one_mul, add_sub_cancel]

/-- Evaluation of `linearSplineInterp` at the terminal horizon $t = T$. -/
@[simp, grind =] theorem linearSplineInterp_last (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) :
    Q.linearSplineInterp y T = y (Fin.last Q.N) := by
  simpa only [Q.nodes_last] using Q.linearSplineInterp_nodes y (Fin.last Q.N)

/-- On $[T, \infty)$, `linearSplineInterp` equals `y (Fin.last Q.N)`. -/
theorem linearSplineInterp_of_ge_horizon (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) {t : ℝ}
    (ht : T ≤ t) : Q.linearSplineInterp y t = y (Fin.last Q.N) :=
  (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ Q.linearSplineInterp_last y)
    (Q.linearSplineInterp_of_gt_horizon y)

/-- On the closed subinterval $[t_k, t_{k+1}]$, `linearSplineInterp` agrees with cell $k$'s
affine formula. -/
theorem linearSplineInterp_of_mem_Icc_nodes (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ)
    {k : Fin Q.N} {t : ℝ} (ht : t ∈ Set.Icc (Q.nodes k.castSucc) (Q.nodes k.succ)) :
    Q.linearSplineInterp y t =
      y k.castSucc + ((t - Q.nodes k.castSucc) / Q.step k) * (y k.succ - y k.castSucc) := by
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · rw [← heq, Q.linearSplineInterp_nodes, sub_self, zero_div, zero_mul, add_zero]
  · exact Q.linearSplineInterp_of_mem_cell y ⟨hlt, ht.2⟩

/-- Pointwise monotonicity of `linearSplineInterp` with respect to the nodal vector `y`. -/
theorem linearSplineInterp_mono (Q : TimePartition T) {y₁ y₂ : Fin (Q.N + 1) → ℝ}
    (h : ∀ j : Fin (Q.N + 1), y₁ j ≤ y₂ j) (t : ℝ) :
    Q.linearSplineInterp y₁ t ≤ Q.linearSplineInterp y₂ t := by
  by_cases ht0 : t ≤ 0
  · rw [Q.linearSplineInterp_of_le_zero y₁ ht0, Q.linearSplineInterp_of_le_zero y₂ ht0]; exact h 0
  · by_cases htT : T < t
    · rw [Q.linearSplineInterp_of_gt_horizon y₁ htT, Q.linearSplineInterp_of_gt_horizon y₂ htT]
      exact h (Fin.last Q.N)
    · obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc ⟨not_le.mp ht0, not_lt.mp htT⟩
      rw [Q.linearSplineInterp_of_mem_cell y₁ hk, Q.linearSplineInterp_of_mem_cell y₂ hk]
      set θ : ℝ := (t - Q.nodes k.castSucc) / Q.step k
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hk.1.le) (Q.step_pos k).le
      have hθ1 : θ ≤ 1 := (div_le_one (Q.step_pos k)).mpr (by rw [Q.step_def]; linarith [hk.2])
      nlinarith [h k.castSucc, h k.succ]

private lemma linearSplineInterp_const_apply_aux (Q : TimePartition T) (c t : ℝ) :
    Q.linearSplineInterp (fun _ ↦ c) t = c := by
  by_cases ht0 : t ≤ 0
  · exact Q.linearSplineInterp_of_le_zero _ ht0
  · by_cases htT : T < t
    · exact Q.linearSplineInterp_of_gt_horizon _ htT
    · obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc ⟨not_le.mp ht0, not_lt.mp htT⟩
      rw [Q.linearSplineInterp_of_mem_cell _ hk, sub_self, mul_zero, add_zero]

/-- Constant reproduction: `linearSplineInterp` maps `fun _ ↦ c` to `fun _ ↦ c`. -/
@[simp] theorem linearSplineInterp_const (Q : TimePartition T) (c : ℝ) :
    Q.linearSplineInterp (fun _ ↦ c) = fun _ ↦ c := funext (Q.linearSplineInterp_const_apply_aux c)

/-- Global lower-bound preservation: `(∀ j, m ≤ y j) → ∀ t, m ≤ Q.linearSplineInterp y t`. -/
theorem le_linearSplineInterp (Q : TimePartition T) {y : Fin (Q.N + 1) → ℝ} {m : ℝ}
    (hm : ∀ j : Fin (Q.N + 1), m ≤ y j) (t : ℝ) : m ≤ Q.linearSplineInterp y t := by
  simpa using Q.linearSplineInterp_mono hm t

/-- Global upper-bound preservation: `(∀ j, y j ≤ M) → ∀ t, Q.linearSplineInterp y t ≤ M`. -/
theorem linearSplineInterp_le (Q : TimePartition T) {y : Fin (Q.N + 1) → ℝ} {M : ℝ}
    (hM : ∀ j : Fin (Q.N + 1), y j ≤ M) (t : ℝ) : Q.linearSplineInterp y t ≤ M := by
  simpa using Q.linearSplineInterp_mono hM t

/-- Interval range preservation: if all nodal values lie in $[m, M]$, so does the spline. -/
theorem linearSplineInterp_mem_Icc (Q : TimePartition T) {y : Fin (Q.N + 1) → ℝ} {m M : ℝ}
    (hy : ∀ j : Fin (Q.N + 1), y j ∈ Set.Icc m M) (t : ℝ) :
    Q.linearSplineInterp y t ∈ Set.Icc m M :=
  ⟨Q.le_linearSplineInterp (fun j ↦ (hy j).1) t, Q.linearSplineInterp_le (fun j ↦ (hy j).2) t⟩

/-- Global continuity of `Q.linearSplineInterp y` on $\mathbb{R}$, proved via the finite closed
cover $(-\infty, 0] \cup \bigcup_k [t_k, t_{k+1}] \cup [T, \infty)$. -/
theorem continuous_linearSplineInterp (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) :
    Continuous (Q.linearSplineInterp y) := by
  rw [continuous_iff_isClosed]; intro F hF
  let g : Fin Q.N → ℝ → ℝ := fun k s ↦
    y k.castSucc + ((s - Q.nodes k.castSucc) / Q.step k) * (y k.succ - y k.castSucc)
  have hg_cont : ∀ k : Fin Q.N, Continuous (g k) := fun _ ↦ by fun_prop
  let C_left : Set ℝ := Set.Iic 0 ∩ (fun _ : ℝ ↦ y 0) ⁻¹' F
  let C_cell : Fin Q.N → Set ℝ := fun k ↦
    Set.Icc (Q.nodes k.castSucc) (Q.nodes k.succ) ∩ g k ⁻¹' F
  let C_right : Set ℝ := Set.Ici T ∩ (fun _ : ℝ ↦ y (Fin.last Q.N)) ⁻¹' F
  have hpre : Q.linearSplineInterp y ⁻¹' F = C_left ∪ (⋃ k : Fin Q.N, C_cell k) ∪ C_right := by
    ext t
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, C_left, C_cell, C_right]
    refine ⟨fun htF ↦ ?_, ?_⟩
    · by_cases ht0 : t ≤ 0
      · exact Or.inl (Or.inl ⟨ht0, by rwa [Q.linearSplineInterp_of_le_zero y ht0] at htF⟩)
      · by_cases htT : T ≤ t
        · exact Or.inr ⟨htT, by rwa [Q.linearSplineInterp_of_ge_horizon y htT] at htF⟩
        · obtain ⟨k, hk⟩ := Q.exists_mem_cell_of_mem_Ioc ⟨not_le.mp ht0, (not_le.mp htT).le⟩
          have hkIcc : Q.nodes k.castSucc ≤ t ∧ t ≤ Q.nodes k.succ := ⟨hk.1.le, hk.2⟩
          exact Or.inl (Or.inr ⟨k, hkIcc, by rwa [Q.linearSplineInterp_of_mem_Icc_nodes y hkIcc]
            at htF⟩)
    · rintro ((⟨ht0, h0F⟩ | ⟨k, hkIcc, hkF⟩) | ⟨htT, hTF⟩)
      · rwa [Q.linearSplineInterp_of_le_zero y ht0]
      · rwa [Q.linearSplineInterp_of_mem_Icc_nodes y hkIcc]
      · rwa [Q.linearSplineInterp_of_ge_horizon y htT]
  rw [hpre]
  exact ((isClosed_Iic.inter (hF.preimage continuous_const)).union
    (isClosed_iUnion_of_finite fun k ↦ isClosed_Icc.inter (hF.preimage (hg_cont k)))).union
    (isClosed_Ici.inter (hF.preimage continuous_const))

/-- Continuity of `Q.linearSplineInterp y` on the closed time horizon $[0, T]$. -/
theorem continuousOn_linearSplineInterp (Q : TimePartition T) (y : Fin (Q.N + 1) → ℝ) :
    ContinuousOn (Q.linearSplineInterp y) (Set.Icc 0 T) :=
  (Q.continuous_linearSplineInterp y).continuousOn

/-- Mesh-to-mesh piecewise-linear nodal re-interpolation onto the nodes of `P : TimePartition T`. -/
noncomputable def reinterpolateNodal (P : TimePartition T) (f : ℝ → ℝ) : ℝ → ℝ :=
  P.linearSplineInterp (fun j ↦ f (P.nodes j))

/-- Explicit unfolding of `TimePartition.reinterpolateNodal`. -/
theorem reinterpolateNodal_def (P : TimePartition T) (f : ℝ → ℝ) :
    P.reinterpolateNodal f = P.linearSplineInterp (fun j ↦ f (P.nodes j)) := rfl

/-- Nodal reproduction for `reinterpolateNodal` at every mesh node `P.nodes j`. -/
@[simp, grind =] theorem reinterpolateNodal_nodes (P : TimePartition T) (f : ℝ → ℝ)
    (j : Fin (P.N + 1)) : P.reinterpolateNodal f (P.nodes j) = f (P.nodes j) :=
  P.linearSplineInterp_nodes _ j

/-- Left-endpoint reproduction `P.reinterpolateNodal f 0 = f 0`. -/
@[simp, grind =] theorem reinterpolateNodal_zero (P : TimePartition T) (f : ℝ → ℝ) :
    P.reinterpolateNodal f 0 = f 0 := by
  rw [reinterpolateNodal, P.linearSplineInterp_zero, P.nodes_zero]

/-- Right-endpoint reproduction `P.reinterpolateNodal f T = f T`. -/
@[simp, grind =] theorem reinterpolateNodal_last (P : TimePartition T) (f : ℝ → ℝ) :
    P.reinterpolateNodal f T = f T := by
  rw [reinterpolateNodal, P.linearSplineInterp_last, P.nodes_last]

/-- Constant reproduction for `reinterpolateNodal`. -/
@[simp] theorem reinterpolateNodal_const (P : TimePartition T) (c : ℝ) :
    P.reinterpolateNodal (fun _ ↦ c) = fun _ ↦ c := P.linearSplineInterp_const c

/-- Global continuity of `P.reinterpolateNodal f` on $\mathbb{R}$. -/
theorem continuous_reinterpolateNodal (P : TimePartition T) (f : ℝ → ℝ) :
    Continuous (P.reinterpolateNodal f) := P.continuous_linearSplineInterp _

/-- Continuity of `P.reinterpolateNodal f` on $[0, T]$. -/
theorem continuousOn_reinterpolateNodal (P : TimePartition T) (f : ℝ → ℝ) :
    ContinuousOn (P.reinterpolateNodal f) (Set.Icc 0 T) :=
  (P.continuous_reinterpolateNodal f).continuousOn

/-- Lower-bound preservation under `reinterpolateNodal` from bounds on $[0, T]$. -/
theorem le_reinterpolateNodal (P : TimePartition T) {f : ℝ → ℝ} {m : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 T, m ≤ f s) (t : ℝ) : m ≤ P.reinterpolateNodal f t :=
  P.le_linearSplineInterp (fun j ↦ hf (P.nodes j) (P.nodes_mem_Icc j)) t

/-- Upper-bound preservation under `reinterpolateNodal` from bounds on $[0, T]$. -/
theorem reinterpolateNodal_le (P : TimePartition T) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 T, f s ≤ M) (t : ℝ) : P.reinterpolateNodal f t ≤ M :=
  P.linearSplineInterp_le (fun j ↦ hf (P.nodes j) (P.nodes_mem_Icc j)) t

end TimePartition

open TimePartition

/-! ### 2. Untreated Acute HIV-1 Clinical Datasets for Patients 1--4 -/

/-- Exact identity $\log_{10}(10^b) = b$ for all $b \in \mathbb{R}$. -/
@[simp] theorem log10_ten_rpow (b : ℝ) : log10 ((10 : ℝ) ^ b) = b := by
  rw [log10_def, Real.log_rpow (by norm_num : (0 : ℝ) < 10),
    mul_div_cancel_right₀ b (Real.log_pos (by norm_num)).ne']

/-- Exact inversion $10^{\log_{10}(x)} = x$ for all $x > 0$. -/
@[simp] theorem ten_rpow_log10 {x : ℝ} (hx : 0 < x) : (10 : ℝ) ^ log10 x = x := by
  rw [log10_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hx]

/-- Eight-point untreated hyperacute/acute HIV-1 clinical sample recording plasma viral load
$\log_{10} V(t)$ (in $\mathrm{copies}\,\mathrm{ml}^{-1}$) and total CD4+ T-cell count $\Sigma(t)$
(in $10^3\,\mathrm{cells}\,\mathrm{ml}^{-1}$). -/
@[ext]
structure ClinicalPatientSample where
  /-- Base-10 logarithmic plasma viral load $\log_{10} V$ at the 8 clinical sampling times. -/
  log10V : Fin 8 → ℝ
  /-- Total CD4+ T-cell count $\Sigma = T + I$ in thousands of cells per milliliter. -/
  sigmaKilo : Fin 8 → ℝ

/-- Untreated acute HIV-1 clinical dataset for Patient 1. -/
def patient1Sample : ClinicalPatientSample :=
  { log10V := ![0, 11 / 2, 31 / 4, 13 / 2, 11 / 2, 53 / 10, 9 / 2, 51 / 10]
    sigmaKilo := ![1125, 825, 675, 525, 540, 525, 550, 600] }

/-- Untreated acute HIV-1 clinical dataset for Patient 2. -/
def patient2Sample : ClinicalPatientSample :=
  { log10V := ![0, 11 / 2, 7, 23 / 4, 24 / 5, 19 / 5, 43 / 10, 4]
    sigmaKilo := ![750, 630, 450, 280, 750, 570, 450, 530] }

/-- Untreated acute HIV-1 clinical dataset for Patient 3. -/
def patient3Sample : ClinicalPatientSample :=
  { log10V := ![0, 57 / 10, 37 / 5, 34 / 5, 21 / 5, 19 / 5, 16 / 5, 37 / 10]
    sigmaKilo := ![700, 430, 300, 480, 570, 450, 630, 510] }

/-- Untreated acute HIV-1 clinical dataset for Patient 4. -/
def patient4Sample : ClinicalPatientSample :=
  { log10V := ![0, 37 / 10, 57 / 10, 6, 39 / 10, 7 / 2, 3, 3]
    sigmaKilo := ![615, 700, 450, 615, 575, 520, 450, 615] }

/-- Eight-node one-year clinical sampling partition of $[0, 363]$ at days
$0, 7, 14, 21, 28, 35, 182, 363$ (pre-infection, 0w, 1w, 2w, 3w, 4w, 6m, 1y). -/
def clinicalSamplePartition : TimePartition 363 where
  N := 7
  N_pos := by decide
  nodes := ![0, 7, 14, 21, 28, 35, 182, 363]
  nodes_zero := by rfl
  nodes_last := by rfl
  strictMono_nodes := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Number of subintervals in `clinicalSamplePartition` is $7$. -/
@[simp] theorem clinicalSamplePartition_N : clinicalSamplePartition.N = 7 := rfl

/-- Explicit node vector of `clinicalSamplePartition`. -/
theorem clinicalSamplePartition_nodes :
    clinicalSamplePartition.nodes = ![0, 7, 14, 21, 28, 35, 182, 363] := rfl

/-- Linearly interpolated total CD4+ T-cell observation curve
$g_1^0(t) = 10^3 \cdot \mathrm{spline}_Q(\Sigma)(t)$ (in $\mathrm{cells}\,\mathrm{ml}^{-1}$) on
any 7-cell partition `Q : TimePartition 363`. -/
noncomputable def interpTCellObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ℝ → ℝ :=
  fun t ↦ 10 ^ 3 * Q.linearSplineInterp (fun j ↦ S.sigmaKilo (Fin.cast (congrArg (· + 1) hQ) j)) t

/-- Explicit unfolding of `interpTCellObs`. -/
theorem interpTCellObs_def (Q : TimePartition 363) (hQ : Q.N = 7) (S : ClinicalPatientSample)
    (t : ℝ) : interpTCellObs Q hQ S t =
      10 ^ 3 * Q.linearSplineInterp (fun j ↦ S.sigmaKilo (Fin.cast (congrArg (· + 1) hQ) j)) t :=
  rfl

/-- Nodal evaluation of `interpTCellObs` at `Q.nodes j`. -/
@[simp] theorem interpTCellObs_nodes (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) (j : Fin (Q.N + 1)) :
    interpTCellObs Q hQ S (Q.nodes j) =
      10 ^ 3 * S.sigmaKilo (Fin.cast (congrArg (· + 1) hQ) j) := by simp [interpTCellObs]

/-- Linearly interpolated plasma viral-load observation curve
$g_2^0(t) = \mathrm{spline}_Q(10^{\log_{10} V})(t)$ (in $\mathrm{copies}\,\mathrm{ml}^{-1}$) on
any 7-cell partition `Q : TimePartition 363`. -/
noncomputable def interpVirusObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ℝ → ℝ :=
  Q.linearSplineInterp (fun j ↦ (10 : ℝ) ^ S.log10V (Fin.cast (congrArg (· + 1) hQ) j))

/-- Explicit unfolding of `interpVirusObs`. -/
theorem interpVirusObs_def (Q : TimePartition 363) (hQ : Q.N = 7) (S : ClinicalPatientSample)
    (t : ℝ) : interpVirusObs Q hQ S t =
      Q.linearSplineInterp (fun j ↦ (10 : ℝ) ^ S.log10V (Fin.cast (congrArg (· + 1) hQ) j)) t :=
  rfl

/-- Nodal evaluation of `interpVirusObs` at `Q.nodes j`. -/
@[simp] theorem interpVirusObs_nodes (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) (j : Fin (Q.N + 1)) :
    interpVirusObs Q hQ S (Q.nodes j) =
      (10 : ℝ) ^ S.log10V (Fin.cast (congrArg (· + 1) hQ) j) := by simp [interpVirusObs]

/-- Log-scale spline plasma viral-load observation curve $10^{\mathrm{spline}_Q(\log_{10} V)(t)}$
on any 7-cell partition `Q : TimePartition 363`. -/
noncomputable def interpVirusLogSplineObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ℝ → ℝ :=
  fun t ↦ (10 : ℝ) ^ Q.linearSplineInterp (fun j ↦ S.log10V (Fin.cast (congrArg (· + 1) hQ) j)) t

/-- Explicit unfolding of `interpVirusLogSplineObs`. -/
theorem interpVirusLogSplineObs_def (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) (t : ℝ) : interpVirusLogSplineObs Q hQ S t =
      (10 : ℝ) ^ Q.linearSplineInterp (fun j ↦ S.log10V (Fin.cast (congrArg (· + 1) hQ) j)) t :=
  rfl

/-- Nodal evaluation of `interpVirusLogSplineObs` agrees with `interpVirusObs` at every node. -/
@[simp] theorem interpVirusLogSplineObs_nodes (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) (j : Fin (Q.N + 1)) :
    interpVirusLogSplineObs Q hQ S (Q.nodes j) =
      (10 : ℝ) ^ S.log10V (Fin.cast (congrArg (· + 1) hQ) j) := by simp [interpVirusLogSplineObs]

/-- Exact base-10 logarithm of `interpVirusLogSplineObs` recovers the linear spline of
`S.log10V`. -/
@[simp] theorem log10_interpVirusLogSplineObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) (t : ℝ) :
    log10 (interpVirusLogSplineObs Q hQ S t) =
      Q.linearSplineInterp (fun j ↦ S.log10V (Fin.cast (congrArg (· + 1) hQ) j)) t :=
  log10_ten_rpow _

/-- Global continuity of `interpTCellObs Q hQ S` on $\mathbb{R}$. -/
theorem continuous_interpTCellObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : Continuous (interpTCellObs Q hQ S) :=
  continuous_const.mul (Q.continuous_linearSplineInterp _)

/-- Continuity of `interpTCellObs Q hQ S` on $[0, 363]$. -/
theorem continuousOn_interpTCellObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ContinuousOn (interpTCellObs Q hQ S) (Set.Icc 0 363) :=
  (continuous_interpTCellObs Q hQ S).continuousOn

/-- Global continuity of `interpVirusObs Q hQ S` on $\mathbb{R}$. -/
theorem continuous_interpVirusObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : Continuous (interpVirusObs Q hQ S) := by
  unfold interpVirusObs; exact Q.continuous_linearSplineInterp _

/-- Continuity of `interpVirusObs Q hQ S` on $[0, 363]$. -/
theorem continuousOn_interpVirusObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ContinuousOn (interpVirusObs Q hQ S) (Set.Icc 0 363) :=
  (continuous_interpVirusObs Q hQ S).continuousOn

/-- Global and $[0, 363]$ continuity of nodally re-interpolated clinical T-cell and viral-load
curves on `initialClinicalMesh`. -/
theorem continuous_reinterpolate_clinicalObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) :
    Continuous (initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ S)) ∧
      ContinuousOn (initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ S))
        (Set.Icc 0 363) ∧
      Continuous (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ S)) ∧
      ContinuousOn (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ S))
        (Set.Icc 0 363) :=
  ⟨initialClinicalMesh.continuous_reinterpolateNodal _,
   initialClinicalMesh.continuousOn_reinterpolateNodal _,
   initialClinicalMesh.continuous_reinterpolateNodal _,
   initialClinicalMesh.continuousOn_reinterpolateNodal _⟩

/-- Global continuity of `interpVirusLogSplineObs Q hQ S` on $\mathbb{R}$. -/
theorem continuous_interpVirusLogSplineObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : Continuous (interpVirusLogSplineObs Q hQ S) := by
  have heq : interpVirusLogSplineObs Q hQ S = fun t ↦ Real.exp (Real.log 10 *
      Q.linearSplineInterp (fun j ↦ S.log10V (Fin.cast (congrArg (· + 1) hQ) j)) t) :=
    funext fun _ ↦ Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10) _
  rw [heq]
  exact Real.continuous_exp.comp (continuous_const.mul (Q.continuous_linearSplineInterp _))

/-- Continuity of `interpVirusLogSplineObs Q hQ S` on $[0, 363]$. -/
theorem continuousOn_interpVirusLogSplineObs (Q : TimePartition 363) (hQ : Q.N = 7)
    (S : ClinicalPatientSample) : ContinuousOn (interpVirusLogSplineObs Q hQ S) (Set.Icc 0 363) :=
  (continuous_interpVirusLogSplineObs Q hQ S).continuousOn

private lemma obs_bounds_of_sample (Q : TimePartition 363) (hQ : Q.N = 7)
    {S : ClinicalPatientSample} {B : ℝ} (hσ : ∀ i : Fin 8, 280 ≤ S.sigmaKilo i)
    (hv0 : ∀ i : Fin 8, 0 ≤ S.log10V i) (hvB : ∀ i : Fin 8, S.log10V i ≤ B) (t : ℝ) :
    (280000 ≤ interpTCellObs Q hQ S t ∧ 0 < interpTCellObs Q hQ S t ∧
      1 ≤ interpVirusObs Q hQ S t ∧ 0 < interpVirusObs Q hQ S t ∧
      log10 (interpVirusObs Q hQ S t) ≤ B) ∧
    (280000 ≤ initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ S) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ S) t ∧
      1 ≤ initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ S) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ S) t ∧
      log10 (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ S) t) ≤ B) := by
  have hg1 : ∀ s, 280000 ≤ interpTCellObs Q hQ S s := fun s ↦
    (by norm_num : (280000 : ℝ) = 10 ^ 3 * 280).trans_le
      (mul_le_mul_of_nonneg_left (Q.le_linearSplineInterp (fun _ ↦ hσ _) s) (by positivity))
  have hv1 : ∀ s, 1 ≤ interpVirusObs Q hQ S s := fun s ↦ Q.le_linearSplineInterp (fun _ ↦ by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) (hv0 _)) s
  have hvup : ∀ s, interpVirusObs Q hQ S s ≤ (10 : ℝ) ^ B := fun s ↦
    Q.linearSplineInterp_le (fun _ ↦
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) (hvB _)) s
  have hg1_tau := initialClinicalMesh.le_reinterpolateNodal (fun s _ ↦ hg1 s) t
  have hv1_tau := initialClinicalMesh.le_reinterpolateNodal (fun s _ ↦ hv1 s) t
  have hvup_tau := initialClinicalMesh.reinterpolateNodal_le (fun s _ ↦ hvup s) t
  have hB_pos : 0 < (10 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  exact ⟨⟨hg1 t, lt_of_lt_of_le (by norm_num) (hg1 t), hv1 t, zero_lt_one.trans_le (hv1 t),
      (strictMonoOn_log10.monotoneOn (zero_lt_one.trans_le (hv1 t)) hB_pos (hvup t)).trans_eq
        (log10_ten_rpow B)⟩,
    ⟨hg1_tau, lt_of_lt_of_le (by norm_num) hg1_tau, hv1_tau, zero_lt_one.trans_le hv1_tau,
      (strictMonoOn_log10.monotoneOn (zero_lt_one.trans_le hv1_tau) hB_pos hvup_tau).trans_eq
        (log10_ten_rpow B)⟩⟩

private lemma one_lt_interpVirusObs_sample_at_one {S : ClinicalPatientSample}
    (h0 : S.log10V 0 = 0) (h1 : 0 < S.log10V 1) :
    1 < interpVirusObs clinicalSamplePartition (by rfl) S 1 := by
  let k₀ : Fin clinicalSamplePartition.N := ⟨0, by decide⟩
  have hmem : (1 : ℝ) ∈ clinicalSamplePartition.cell k₀ := by
    rw [TimePartition.cell_def]; simp [clinicalSamplePartition, k₀]
  have hstep : clinicalSamplePartition.step k₀ = 7 := by
    rw [TimePartition.step_def]; simp [clinicalSamplePartition, k₀]
  have hn0 : clinicalSamplePartition.nodes k₀.castSucc = 0 := rfl
  unfold interpVirusObs
  rw [clinicalSamplePartition.linearSplineInterp_of_mem_cell _ hmem, hn0, hstep]
  change 1 < (10 : ℝ) ^ S.log10V 0 +
    ((1 - 0) / 7) * ((10 : ℝ) ^ S.log10V 1 - (10 : ℝ) ^ S.log10V 0)
  rw [h0, Real.rpow_zero]
  have hy1 : (1 : ℝ) < (10 : ℝ) ^ S.log10V 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) h1
  linarith

private lemma reinterpolateNodal_initialClinicalMesh_at_one (f : ℝ → ℝ) :
    initialClinicalMesh.reinterpolateNodal f 1 = f 1 := by
  let k₀ : Fin initialClinicalMesh.N := ⟨0, by decide⟩
  have hk0 : k₀.castSucc = 0 := rfl
  have hstep : initialClinicalMesh.nodes k₀.succ - initialClinicalMesh.nodes k₀.castSucc = 1 :=
    (initialClinicalMesh.step_def k₀).symm.trans (initialClinicalMesh_step ⟨0, by decide⟩)
  have hj₁ : initialClinicalMesh.nodes k₀.succ = 1 := by
    have h0 := initialClinicalMesh.nodes_zero
    linarith [show initialClinicalMesh.nodes k₀.castSucc = 0 from hk0.symm ▸ h0]
  simpa only [hj₁] using initialClinicalMesh.reinterpolateNodal_nodes f k₀.succ

/-- Physiological positivity ($280000 \le g_1^0(t)$, $1 \le g_2^0(t)$) and sharp viral-load peak
bound $\log_{10} g_2^0(t) \le 31 / 4$ for Patient 1, both directly and after nodal
re-interpolation onto `initialClinicalMesh`. -/
theorem patient1_clinical_obs_bounds (Q : TimePartition 363) (hQ : Q.N = 7) (t : ℝ) :
    (280000 ≤ interpTCellObs Q hQ patient1Sample t ∧ 0 < interpTCellObs Q hQ patient1Sample t ∧
      1 ≤ interpVirusObs Q hQ patient1Sample t ∧ 0 < interpVirusObs Q hQ patient1Sample t ∧
      log10 (interpVirusObs Q hQ patient1Sample t) ≤ 31 / 4) ∧
    (280000 ≤ initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient1Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient1Sample) t ∧
      1 ≤ initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient1Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient1Sample) t ∧
      log10 (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient1Sample) t) ≤
        31 / 4) :=
  obs_bounds_of_sample Q hQ
    (fun i ↦ by fin_cases i <;> simp [patient1Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient1Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient1Sample] <;> norm_num) t

/-- Physiological positivity ($280000 \le g_1^0(t)$, $1 \le g_2^0(t)$) and sharp viral-load peak
bound $\log_{10} g_2^0(t) \le 7$ for Patient 2, both directly and after nodal re-interpolation
onto `initialClinicalMesh`. -/
theorem patient2_clinical_obs_bounds (Q : TimePartition 363) (hQ : Q.N = 7) (t : ℝ) :
    (280000 ≤ interpTCellObs Q hQ patient2Sample t ∧ 0 < interpTCellObs Q hQ patient2Sample t ∧
      1 ≤ interpVirusObs Q hQ patient2Sample t ∧ 0 < interpVirusObs Q hQ patient2Sample t ∧
      log10 (interpVirusObs Q hQ patient2Sample t) ≤ 7) ∧
    (280000 ≤ initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient2Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient2Sample) t ∧
      1 ≤ initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient2Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient2Sample) t ∧
      log10 (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient2Sample) t) ≤ 7) :=
  obs_bounds_of_sample Q hQ
    (fun i ↦ by fin_cases i <;> simp [patient2Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient2Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient2Sample] <;> norm_num) t

/-- Strict inequality $1 < g_2^0(1)$ at day $t = 1$ for Patient 2 on `clinicalSamplePartition`. -/
theorem one_lt_patient2_interpVirusObs_one :
    1 < interpVirusObs clinicalSamplePartition rfl patient2Sample 1 :=
  one_lt_interpVirusObs_sample_at_one rfl (by norm_num [patient2Sample])

/-- Physiological positivity ($280000 \le g_1^0(t)$, $1 \le g_2^0(t)$) and sharp viral-load peak
bound $\log_{10} g_2^0(t) \le 37 / 5$ for Patient 3, both directly and after nodal
re-interpolation onto `initialClinicalMesh`. -/
theorem patient3_clinical_obs_bounds (Q : TimePartition 363) (hQ : Q.N = 7) (t : ℝ) :
    (280000 ≤ interpTCellObs Q hQ patient3Sample t ∧ 0 < interpTCellObs Q hQ patient3Sample t ∧
      1 ≤ interpVirusObs Q hQ patient3Sample t ∧ 0 < interpVirusObs Q hQ patient3Sample t ∧
      log10 (interpVirusObs Q hQ patient3Sample t) ≤ 37 / 5) ∧
    (280000 ≤ initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient3Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient3Sample) t ∧
      1 ≤ initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient3Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient3Sample) t ∧
      log10 (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient3Sample) t) ≤
        37 / 5) :=
  obs_bounds_of_sample Q hQ
    (fun i ↦ by fin_cases i <;> simp [patient3Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient3Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient3Sample] <;> norm_num) t

/-- Strict inequality $1 < g_2^0(1)$ at day $t = 1$ for Patient 3 on `clinicalSamplePartition`. -/
theorem one_lt_patient3_interpVirusObs_one :
    1 < interpVirusObs clinicalSamplePartition rfl patient3Sample 1 :=
  one_lt_interpVirusObs_sample_at_one rfl (by norm_num [patient3Sample])

/-- Physiological positivity ($280000 \le g_1^0(t)$, $1 \le g_2^0(t)$) and sharp viral-load peak
bound $\log_{10} g_2^0(t) \le 6$ for Patient 4, both directly and after nodal re-interpolation
onto `initialClinicalMesh`. -/
theorem patient4_clinical_obs_bounds (Q : TimePartition 363) (hQ : Q.N = 7) (t : ℝ) :
    (280000 ≤ interpTCellObs Q hQ patient4Sample t ∧ 0 < interpTCellObs Q hQ patient4Sample t ∧
      1 ≤ interpVirusObs Q hQ patient4Sample t ∧ 0 < interpVirusObs Q hQ patient4Sample t ∧
      log10 (interpVirusObs Q hQ patient4Sample t) ≤ 6) ∧
    (280000 ≤ initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient4Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpTCellObs Q hQ patient4Sample) t ∧
      1 ≤ initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient4Sample) t ∧
      0 < initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient4Sample) t ∧
      log10 (initialClinicalMesh.reinterpolateNodal (interpVirusObs Q hQ patient4Sample) t) ≤ 6) :=
  obs_bounds_of_sample Q hQ
    (fun i ↦ by fin_cases i <;> simp [patient4Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient4Sample] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [patient4Sample] <;> norm_num) t

/-! ### 3. Node-Normalized Logarithmic Relative Residuals $R_1$ and $R_2$ -/

namespace TimePartition

variable {T : ℝ}

/-- Total number of mesh nodes $\mathrm{nno} = N + 1$ of a time partition `P : TimePartition T`. -/
def nodeCount (P : TimePartition T) : ℕ := P.N + 1

/-- Explicit unfolding of `TimePartition.nodeCount`. -/
theorem nodeCount_def (P : TimePartition T) : P.nodeCount = P.N + 1 := rfl

/-- Strict positivity $0 < \mathrm{nno}$ of the mesh node count. -/
theorem nodeCount_pos (P : TimePartition T) : 0 < P.nodeCount := Nat.succ_pos P.N

/-- Node count of `initialClinicalMesh` equals $364$. -/
@[simp] theorem initialClinicalMesh_nodeCount : initialClinicalMesh.nodeCount = 364 := rfl

/-- Node-normalized base-10 logarithmic viral-load relative residual
$R_1(t) = |\log_{10} u_3(t) - \log_{10} g_2(t)| / \mathrm{nno}$. -/
noncomputable def relativeVirusResidual (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  |log10 (u₃ t) - log10 (g₂ t)| / (P.nodeCount : ℝ)

/-- Explicit unfolding of `TimePartition.relativeVirusResidual`. -/
theorem relativeVirusResidual_def (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) (t : ℝ) :
    P.relativeVirusResidual u₃ g₂ t = |log10 (u₃ t) - log10 (g₂ t)| / (P.nodeCount : ℝ) := rfl

/-- Node-normalized base-10 logarithmic CD4+ T-cell relative residual
$R_2(t) = |\log_{10}(u_1(t) + u_2(t)) - \log_{10} g_1(t)| / \mathrm{nno}$. -/
noncomputable def relativeTCellResidual (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  |log10 (u₁ t + u₂ t) - log10 (g₁ t)| / (P.nodeCount : ℝ)

/-- Explicit unfolding of `TimePartition.relativeTCellResidual`. -/
theorem relativeTCellResidual_def (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) (t : ℝ) :
    P.relativeTCellResidual u₁ u₂ g₁ t =
      |log10 (u₁ t + u₂ t) - log10 (g₁ t)| / (P.nodeCount : ℝ) := rfl

/-- Pointwise nonnegativity of `relativeVirusResidual`. -/
theorem relativeVirusResidual_nonneg (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) (t : ℝ) :
    0 ≤ P.relativeVirusResidual u₃ g₂ t := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- Pointwise nonnegativity of `relativeTCellResidual`. -/
theorem relativeTCellResidual_nonneg (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) (t : ℝ) :
    0 ≤ P.relativeTCellResidual u₁ u₂ g₁ t := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

/-- Self-vanishing of `relativeVirusResidual`. -/
@[simp] theorem relativeVirusResidual_self (P : TimePartition T) (u₃ : ℝ → ℝ) (t : ℝ) :
    P.relativeVirusResidual u₃ u₃ t = 0 := by simp [relativeVirusResidual]

/-- Self-vanishing of `relativeTCellResidual` when $g_1 = u_1 + u_2$. -/
@[simp] theorem relativeTCellResidual_self (P : TimePartition T) (u₁ u₂ : ℝ → ℝ) (t : ℝ) :
    P.relativeTCellResidual u₁ u₂ (fun s ↦ u₁ s + u₂ s) t = 0 := by simp [relativeTCellResidual]

/-- Exact vanishing characterization of $R_1(t)$ for $u_3(t) > 0$ and $g_2(t) > 0$. -/
theorem relativeVirusResidual_eq_zero_iff (P : TimePartition T) {u₃ g₂ : ℝ → ℝ} {t : ℝ}
    (hu : 0 < u₃ t) (hg : 0 < g₂ t) :
    P.relativeVirusResidual u₃ g₂ t = 0 ↔ u₃ t = g₂ t := by
  rw [relativeVirusResidual, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr P.nodeCount_pos.ne'), abs_eq_zero, sub_eq_zero]
  exact strictMonoOn_log10.injOn.eq_iff hu hg

/-- Exact vanishing characterization of $R_2(t)$ for $u_1(t) + u_2(t) > 0$ and $g_1(t) > 0$. -/
theorem relativeTCellResidual_eq_zero_iff (P : TimePartition T) {u₁ u₂ g₁ : ℝ → ℝ} {t : ℝ}
    (hu : 0 < u₁ t + u₂ t) (hg : 0 < g₁ t) :
    P.relativeTCellResidual u₁ u₂ g₁ t = 0 ↔ u₁ t + u₂ t = g₁ t := by
  rw [relativeTCellResidual, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr P.nodeCount_pos.ne'), abs_eq_zero, sub_eq_zero]
  exact strictMonoOn_log10.injOn.eq_iff hu hg

/-- $L^2(0, T)$ norm $\|R_1\|_{L^2(\Omega_t)}$ of the viral-load relative residual. -/
noncomputable def relativeVirusResidualL2 (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, P.relativeVirusResidual u₃ g₂ t ^ 2)

/-- Explicit unfolding of `TimePartition.relativeVirusResidualL2`. -/
theorem relativeVirusResidualL2_def (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) :
    P.relativeVirusResidualL2 u₃ g₂ =
      Real.sqrt (∫ t in (0 : ℝ)..T, P.relativeVirusResidual u₃ g₂ t ^ 2) := rfl

/-- $L^2(0, T)$ norm $\|R_2\|_{L^2(\Omega_t)}$ of the total CD4+ T-cell relative residual. -/
noncomputable def relativeTCellResidualL2 (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..T, P.relativeTCellResidual u₁ u₂ g₁ t ^ 2)

/-- Explicit unfolding of `TimePartition.relativeTCellResidualL2`. -/
theorem relativeTCellResidualL2_def (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) :
    P.relativeTCellResidualL2 u₁ u₂ g₁ =
      Real.sqrt (∫ t in (0 : ℝ)..T, P.relativeTCellResidual u₁ u₂ g₁ t ^ 2) := rfl

/-- Nonnegativity of `relativeVirusResidualL2`. -/
theorem relativeVirusResidualL2_nonneg (P : TimePartition T) (u₃ g₂ : ℝ → ℝ) :
    0 ≤ P.relativeVirusResidualL2 u₃ g₂ := Real.sqrt_nonneg _

/-- Nonnegativity of `relativeTCellResidualL2`. -/
theorem relativeTCellResidualL2_nonneg (P : TimePartition T) (u₁ u₂ g₁ : ℝ → ℝ) :
    0 ≤ P.relativeTCellResidualL2 u₁ u₂ g₁ := Real.sqrt_nonneg _

/-- Self-vanishing of `relativeVirusResidualL2`. -/
@[simp] theorem relativeVirusResidualL2_self (P : TimePartition T) (u₃ : ℝ → ℝ) :
    P.relativeVirusResidualL2 u₃ u₃ = 0 := by simp [relativeVirusResidualL2]

/-- Self-vanishing of `relativeTCellResidualL2` when $g_1 = u_1 + u_2$. -/
@[simp] theorem relativeTCellResidualL2_self (P : TimePartition T) (u₁ u₂ : ℝ → ℝ) :
    P.relativeTCellResidualL2 u₁ u₂ (fun s ↦ u₁ s + u₂ s) = 0 := by simp [relativeTCellResidualL2]

private lemma sqrt_integral_sq_eq_zero_iff_of_continuousOn (P : TimePartition T) {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Set.Icc 0 T)) :
    Real.sqrt (∫ t in (0 : ℝ)..T, r t ^ 2) = 0 ↔ ∀ t ∈ Set.Icc 0 T, r t = 0 := by
  rw [Real.sqrt_eq_zero (intervalIntegral.integral_nonneg P.pos_horizon.le fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h0 ↦ ?_, fun hzero ↦ ?_⟩
  · rw [intervalIntegral.integral_of_le P.pos_horizon.le, ← integral_Icc_eq_integral_Ioc] at h0
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hr_cont.pow 2).integrableOn_Icc).mp h0
    exact fun _ ht ↦ sq_eq_zero_iff.mp
      (Measure.eqOn_Icc_of_ae_eq volume P.pos_horizon.ne hae (hr_cont.pow 2) continuousOn_const ht)
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun t ht ↦ by rw [Set.uIcc_of_le P.pos_horizon.le] at ht; simp [hzero t ht]),
      intervalIntegral.integral_zero]

/-- Exact $L^2(0, T)$ vanishing characterization for `relativeVirusResidualL2` on continuous
positive viral-load profiles. -/
theorem relativeVirusResidualL2_eq_zero_iff (P : TimePartition T) {u₃ g₂ : ℝ → ℝ}
    (hu_cont : ContinuousOn u₃ (Set.Icc 0 T)) (hg_cont : ContinuousOn g₂ (Set.Icc 0 T))
    (hu_pos : ∀ t ∈ Set.Icc 0 T, 0 < u₃ t) (hg_pos : ∀ t ∈ Set.Icc 0 T, 0 < g₂ t) :
    P.relativeVirusResidualL2 u₃ g₂ = 0 ↔ ∀ t ∈ Set.Icc 0 T, u₃ t = g₂ t := by
  have hr_cont : ContinuousOn (P.relativeVirusResidual u₃ g₂) (Set.Icc 0 T) :=
    (((continuousOn_log10.comp hu_cont hu_pos).sub
      (continuousOn_log10.comp hg_cont hg_pos)).abs).div_const _
  rw [relativeVirusResidualL2, P.sqrt_integral_sq_eq_zero_iff_of_continuousOn hr_cont]
  exact forall₂_congr fun t ht ↦ P.relativeVirusResidual_eq_zero_iff (hu_pos t ht) (hg_pos t ht)

/-- Exact $L^2(0, T)$ vanishing characterization for `relativeTCellResidualL2` on continuous
profiles with positive total T-cells and clinical target. -/
theorem relativeTCellResidualL2_eq_zero_iff (P : TimePartition T) {u₁ u₂ g₁ : ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Set.Icc 0 T)) (hu₂_cont : ContinuousOn u₂ (Set.Icc 0 T))
    (hg_cont : ContinuousOn g₁ (Set.Icc 0 T))
    (hu_pos : ∀ t ∈ Set.Icc 0 T, 0 < u₁ t + u₂ t) (hg_pos : ∀ t ∈ Set.Icc 0 T, 0 < g₁ t) :
    P.relativeTCellResidualL2 u₁ u₂ g₁ = 0 ↔ ∀ t ∈ Set.Icc 0 T, u₁ t + u₂ t = g₁ t := by
  have hr_cont : ContinuousOn (P.relativeTCellResidual u₁ u₂ g₁) (Set.Icc 0 T) :=
    (((continuousOn_log10.comp (hu₁_cont.add hu₂_cont) hu_pos).sub
      (continuousOn_log10.comp hg_cont hg_pos)).abs).div_const _
  rw [relativeTCellResidualL2, P.sqrt_integral_sq_eq_zero_iff_of_continuousOn hr_cont]
  exact forall₂_congr fun t ht ↦ P.relativeTCellResidual_eq_zero_iff (hu_pos t ht) (hg_pos t ht)

end TimePartition

/-! ### 4. Cytotoxic T-Lymphocyte (CTL) Immune-Response Model and Patient 1--4 Regimes -/

/-- Parameter record $(d_0, \beta_{\mathrm{CTL}}, \delta T_1, \delta T_2, E_0^0, t_1, t_2)$ for
the cytotoxic T-lymphocyte (CTL) effector response model of $d(t)$ and $E^0(t)$. -/
@[ext]
structure CTLResponseParams where
  /-- Baseline infected-cell death rate $d_0$. -/
  d₀ : ℝ
  /-- CTL effector response amplitude $\beta_{\mathrm{CTL}}$. -/
  βCTL : ℝ
  /-- CTL activation time-scale $\delta T_1$. -/
  δT₁ : ℝ
  /-- CTL contraction/saturation time-scale $\delta T_2$. -/
  δT₂ : ℝ
  /-- Baseline pre-onset immune-response control level $E_0^0$. -/
  E₀Base : ℝ
  /-- Onset time $t_1$ of CTL-mediated viral clearance. -/
  t₁ : ℝ
  /-- Secondary logistic shift time $t_2$. -/
  t₂ : ℝ

/-- Steepness parameter $\kappa = 1 + 10^5 \beta_{\mathrm{CTL}}$ in the CTL logistic difference. -/
def ctlKappa (βCTL : ℝ) : ℝ := 1 + 10 ^ 5 * βCTL

/-- Explicit unfolding of `ctlKappa`. -/
theorem ctlKappa_def (βCTL : ℝ) : ctlKappa βCTL = 1 + 10 ^ 5 * βCTL := rfl

/-- Strict positivity $0 < \kappa$ whenever $0 \le \beta_{\mathrm{CTL}}$. -/
theorem ctlKappa_pos {βCTL : ℝ} (hβ : 0 ≤ βCTL) : 0 < ctlKappa βCTL := by
  unfold ctlKappa; linarith

/-- Difference-of-logistics CTL effector factor
$f(t) = \frac{\beta_{\mathrm{CTL}}}{1 + \kappa e^{-(t - t_1)/\delta T_1}} -
\frac{\beta_{\mathrm{CTL}}}{1 + \kappa e^{-(t - t_2)/\delta T_2}}$. -/
noncomputable def ctlResponseFactor (par : CTLResponseParams) (t : ℝ) : ℝ :=
  par.βCTL / (1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₁) / par.δT₁)) -
    par.βCTL / (1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₂) / par.δT₂))

/-- Explicit unfolding of `ctlResponseFactor`. -/
theorem ctlResponseFactor_def (par : CTLResponseParams) (t : ℝ) :
    ctlResponseFactor par t =
      par.βCTL / (1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₁) / par.δT₁)) -
        par.βCTL / (1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₂) / par.δT₂)) := rfl

/-- Viral-load-coupled CTL increment $d_1(t, V)$: zero prior to $t_1$, and
$f(t) \log_{10} V(t)$ for $t \ge t_1$. -/
noncomputable def ctlDelta1 (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < par.t₁ then 0 else ctlResponseFactor par t * log10 (V t)

/-- Explicit unfolding of `ctlDelta1`. -/
theorem ctlDelta1_def (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) :
    ctlDelta1 par V t = if t < par.t₁ then 0 else ctlResponseFactor par t * log10 (V t) := rfl

/-- Prior to $t_1$, `ctlDelta1` vanishes identically. -/
theorem ctlDelta1_of_lt (par : CTLResponseParams) (V : ℝ → ℝ) {t : ℝ} (ht : t < par.t₁) :
    ctlDelta1 par V t = 0 := by simp [ctlDelta1, ht]

/-- For $t \ge t_1$, `ctlDelta1 par V t = ctlResponseFactor par t * log10 (V t)`. -/
theorem ctlDelta1_of_le (par : CTLResponseParams) (V : ℝ → ℝ) {t : ℝ} (ht : par.t₁ ≤ t) :
    ctlDelta1 par V t = ctlResponseFactor par t * log10 (V t) := by simp [ctlDelta1, not_lt.mpr ht]

/-- CTL-modulated infected-cell death rate $d(t) = d_0 + d_1(t, V)$. -/
noncomputable def ctlDeathRate (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  par.d₀ + ctlDelta1 par V t

/-- Explicit unfolding of `ctlDeathRate`. -/
theorem ctlDeathRate_def (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) :
    ctlDeathRate par V t = par.d₀ + ctlDelta1 par V t := rfl

/-- Initial immune-response guess $E^0(t) = E_0^0 + d_1(t, V)$ with CTL effector coupling. -/
noncomputable def ctlInitControl (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  par.E₀Base + ctlDelta1 par V t

/-- Explicit unfolding of `ctlInitControl`. -/
theorem ctlInitControl_def (par : CTLResponseParams) (V : ℝ → ℝ) (t : ℝ) :
    ctlInitControl par V t = par.E₀Base + ctlDelta1 par V t := rfl

/-- CTL parameter regime for Patient 1 ($d_0 = 0.26$, $\beta_{\mathrm{CTL}} = 0.015$,
$\delta T_1 = 2.5$, $\delta T_2 = 5$, $E_0^0 = 1$, $t_1 = t_2 = 1$). -/
def patient1CTLParams : CTLResponseParams :=
  { d₀ := 26 / 100, βCTL := 15 / 1000, δT₁ := 5 / 2, δT₂ := 5, E₀Base := 1, t₁ := 1, t₂ := 1 }

/-- CTL parameter regime for Patient 2 ($d_0 = 0.26$, $\beta_{\mathrm{CTL}} = 0.1$,
$\delta T_1 = 2.5$, $\delta T_2 = 5$, $E_0^0 = 1$, $t_1 = 1$, $t_2 = 50$). -/
def patient2CTLParams : CTLResponseParams :=
  { d₀ := 26 / 100, βCTL := 1 / 10, δT₁ := 5 / 2, δT₂ := 5, E₀Base := 1, t₁ := 1, t₂ := 50 }

/-- CTL parameter regime for Patient 3, coinciding with `patient2CTLParams`. -/
def patient3CTLParams : CTLResponseParams := patient2CTLParams

/-- Explicit identity `patient3CTLParams = patient2CTLParams`. -/
theorem patient3CTLParams_def : patient3CTLParams = patient2CTLParams := rfl

/-- CTL parameter regime for Patient 4 ($d_0 = 0.26$, $\beta_{\mathrm{CTL}} = 0.1$,
$\delta T_1 = 2.5$, $\delta T_2 = 5$, $E_0^0 = 1.4$, $t_1 = t_2 = 1$). -/
def patient4CTLParams : CTLResponseParams :=
  { d₀ := 26 / 100, βCTL := 1 / 10, δT₁ := 5 / 2, δT₂ := 5, E₀Base := 7 / 5, t₁ := 1, t₂ := 1 }

/-- Strict upper bound `ctlResponseFactor par t < par.βCTL` whenever $0 < \beta_{\mathrm{CTL}}$. -/
theorem ctlResponseFactor_lt_betaCTL {par : CTLResponseParams} (hβ : 0 < par.βCTL) (t : ℝ) :
    ctlResponseFactor par t < par.βCTL := by
  have hκ : 0 < ctlKappa par.βCTL := ctlKappa_pos hβ.le
  have hlt₁ := div_lt_self hβ (lt_add_of_pos_right 1
    (mul_pos hκ (Real.exp_pos (-(t - par.t₁) / par.δT₁))))
  have hpos₂ := div_pos hβ (add_pos zero_lt_one
    (mul_pos hκ (Real.exp_pos (-(t - par.t₂) / par.δT₂))))
  rw [ctlResponseFactor_def]; linarith

/-- Nonnegativity `0 ≤ ctlResponseFactor par t` for $t \ge t_1$ whenever
$0 < \beta_{\mathrm{CTL}}$, $0 < \delta T_1 \le \delta T_2$, and $t_1 \le t_2$. -/
theorem ctlResponseFactor_nonneg {par : CTLResponseParams} (hβ : 0 < par.βCTL)
    (hδ₁ : 0 < par.δT₁) (hδ : par.δT₁ ≤ par.δT₂) (ht₁₂ : par.t₁ ≤ par.t₂) {t : ℝ}
    (ht : par.t₁ ≤ t) : 0 ≤ ctlResponseFactor par t := by
  have hκ : 0 < ctlKappa par.βCTL := ctlKappa_pos hβ.le
  have hq₁ : (t - par.t₂) / par.δT₂ ≤ (t - par.t₁) / par.δT₂ :=
    div_le_div_of_nonneg_right (by linarith) (hδ₁.trans_le hδ).le
  have hq₂ : (t - par.t₁) / par.δT₂ ≤ (t - par.t₁) / par.δT₁ :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr ht) hδ₁ hδ
  have hexp : Real.exp (-(t - par.t₁) / par.δT₁) ≤ Real.exp (-(t - par.t₂) / par.δT₂) := by
    rw [neg_div, neg_div]; exact Real.exp_le_exp.mpr (neg_le_neg (hq₁.trans hq₂))
  rw [ctlResponseFactor_def]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left hβ.le
    (add_pos zero_lt_one (mul_pos hκ (Real.exp_pos _)))
    (add_le_add_right (mul_le_mul_of_nonneg_left hexp hκ.le) 1))

/-- Combined half-open interval bound `ctlResponseFactor par t ∈ Set.Ico 0 par.βCTL` for
$t \ge t_1$. -/
theorem ctlResponseFactor_mem_Ico {par : CTLResponseParams} (hβ : 0 < par.βCTL)
    (hδ₁ : 0 < par.δT₁) (hδ : par.δT₁ ≤ par.δT₂) (ht₁₂ : par.t₁ ≤ par.t₂) {t : ℝ}
    (ht : par.t₁ ≤ t) : ctlResponseFactor par t ∈ Set.Ico 0 par.βCTL :=
  ⟨ctlResponseFactor_nonneg hβ hδ₁ hδ ht₁₂ ht, ctlResponseFactor_lt_betaCTL hβ t⟩

/-- Global continuity of `ctlResponseFactor par` whenever $0 \le \beta_{\mathrm{CTL}}$. -/
theorem continuous_ctlResponseFactor {par : CTLResponseParams} (hβ : 0 ≤ par.βCTL) :
    Continuous (ctlResponseFactor par) := by
  have hκ : 0 ≤ ctlKappa par.βCTL := (ctlKappa_pos hβ).le
  have hden₁ : ∀ t : ℝ, 1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₁) / par.δT₁) ≠ 0 :=
    fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ (Real.exp_pos _).le)).ne'
  have hden₂ : ∀ t : ℝ, 1 + ctlKappa par.βCTL * Real.exp (-(t - par.t₂) / par.δT₂) ≠ 0 :=
    fun _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ (Real.exp_pos _).le)).ne'
  refine (continuous_const.div ?_ hden₁).sub (continuous_const.div ?_ hden₂) <;> fun_prop

/-- Equal-onset vanishing: when $t_1 = t_2$, `ctlResponseFactor par par.t₁ = 0`. -/
theorem ctlResponseFactor_of_eq_onset {par : CTLResponseParams} (ht : par.t₁ = par.t₂) :
    ctlResponseFactor par par.t₁ = 0 := by
  rw [ctlResponseFactor_def, ← ht, sub_self, neg_zero, zero_div, zero_div, sub_self]

/-- At $t = 1$, `ctlResponseFactor patient1CTLParams 1 = 0`. -/
@[simp] theorem ctlResponseFactor_patient1_one : ctlResponseFactor patient1CTLParams 1 = 0 :=
  ctlResponseFactor_of_eq_onset (par := patient1CTLParams) rfl

/-- At $t = 1$, `ctlResponseFactor patient4CTLParams 1 = 0`. -/
@[simp] theorem ctlResponseFactor_patient4_one : ctlResponseFactor patient4CTLParams 1 = 0 :=
  ctlResponseFactor_of_eq_onset (par := patient4CTLParams) rfl

/-- Equal-onset continuity of `ctlDelta1 par V` on $[0, T]$ when $t_1 = t_2$ and
$0 \le \beta_{\mathrm{CTL}}$. -/
theorem continuousOn_ctlDelta1_of_eq_onset {par : CTLResponseParams} {T : ℝ} {V : ℝ → ℝ}
    (hβ : 0 ≤ par.βCTL) (ht₁₂ : par.t₁ = par.t₂) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t) :
    ContinuousOn (ctlDelta1 par V) (Set.Icc 0 T) := by
  let g : ℝ → ℝ := fun t ↦ ctlResponseFactor par t * log10 (V t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuous_ctlResponseFactor hβ).continuousOn.mul (continuousOn_log10.comp hV_cont hV_pos)
  let A₁ : Set ℝ := Set.Icc 0 T ∩ Set.Iic par.t₁
  let A₂ : Set ℝ := Set.Icc 0 T ∩ Set.Ici par.t₁
  have hunion : A₁ ∪ A₂ = Set.Icc 0 T := by
    ext t; simp only [A₁, A₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun ht ↦ (le_total t par.t₁).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩)⟩
  have hA₁ : ContinuousOn (ctlDelta1 par V) A₁ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun _ ht ↦
      (lt_or_eq_of_le ht.2).elim (ctlDelta1_of_lt par V) fun h ↦ by
        rw [h, ctlDelta1_of_le par V le_rfl, ctlResponseFactor_of_eq_onset ht₁₂, zero_mul]
  have hA₂ : ContinuousOn (ctlDelta1 par V) A₂ :=
    (hg_cont.mono Set.inter_subset_left).congr fun _ ht ↦ ctlDelta1_of_le par V ht.2
  rw [← hunion, continuousOn_iff_isClosed]; intro F hF
  obtain ⟨C₁, hC₁_cl, hC₁_eq⟩ := continuousOn_iff_isClosed.mp hA₁ F hF
  obtain ⟨C₂, hC₂_cl, hC₂_eq⟩ := continuousOn_iff_isClosed.mp hA₂ F hF
  refine ⟨(C₁ ∩ A₁) ∪ (C₂ ∩ A₂),
    (hC₁_cl.inter (isClosed_Icc.inter isClosed_Iic)).union
      (hC₂_cl.inter (isClosed_Icc.inter isClosed_Ici)), ?_⟩
  rw [Set.inter_union_distrib_left, hC₁_eq, hC₂_eq]
  exact (Set.inter_eq_left.mpr (Set.union_subset
    (Set.inter_subset_right.trans Set.subset_union_left)
    (Set.inter_subset_right.trans Set.subset_union_right))).symm

/-- Equal-onset continuity of `ctlDeathRate par V` on $[0, T]$. -/
theorem continuousOn_ctlDeathRate_of_eq_onset {par : CTLResponseParams} {T : ℝ} {V : ℝ → ℝ}
    (hβ : 0 ≤ par.βCTL) (ht₁₂ : par.t₁ = par.t₂) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t) :
    ContinuousOn (ctlDeathRate par V) (Set.Icc 0 T) :=
  continuousOn_const.add (continuousOn_ctlDelta1_of_eq_onset hβ ht₁₂ hV_cont hV_pos)

/-- Equal-onset continuity of `ctlInitControl par V` on $[0, T]$. -/
theorem continuousOn_ctlInitControl_of_eq_onset {par : CTLResponseParams} {T : ℝ} {V : ℝ → ℝ}
    (hβ : 0 ≤ par.βCTL) (ht₁₂ : par.t₁ = par.t₂) (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t) :
    ContinuousOn (ctlInitControl par V) (Set.Icc 0 T) :=
  continuousOn_const.add (continuousOn_ctlDelta1_of_eq_onset hβ ht₁₂ hV_cont hV_pos)

/-- Pointwise box bounds $0 \le d_1(t, V) \le \beta_{\mathrm{CTL}} B$ whenever $1 \le V(t)$ and
$\log_{10} V(t) \le B$. -/
theorem ctlDelta1_mem_Icc {par : CTLResponseParams} (hβ : 0 < par.βCTL) (hδ₁ : 0 < par.δT₁)
    (hδ : par.δT₁ ≤ par.δT₂) (ht₁₂ : par.t₁ ≤ par.t₂) {V : ℝ → ℝ} {B t : ℝ}
    (hV1 : 1 ≤ V t) (hVB : log10 (V t) ≤ B) :
    ctlDelta1 par V t ∈ Set.Icc 0 (par.βCTL * B) := by
  have hlog_nn : 0 ≤ log10 (V t) := log10_nonneg hV1
  rw [ctlDelta1_def]; split_ifs with hlt
  · exact ⟨le_rfl, mul_nonneg hβ.le (hlog_nn.trans hVB)⟩
  · have hmem := ctlResponseFactor_mem_Ico hβ hδ₁ hδ ht₁₂ (not_lt.mp hlt)
    exact ⟨mul_nonneg hmem.1 hlog_nn, mul_le_mul hmem.2.le hVB hlog_nn hβ.le⟩

/-- General $L^2((0, T])$ membership for `ctlDelta1 par V` when $0 \le \beta_{\mathrm{CTL}}$ and
$V$ is continuous with $V(t) \ge 1$ on $[0, T]$. -/
theorem memLp_ctlDelta1 {par : CTLResponseParams} {T : ℝ} (hβ : 0 ≤ par.βCTL)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV1 : ∀ t ∈ Set.Icc 0 T, 1 ≤ V t) :
    MemLp (ctlDelta1 par V) 2 (volume.restrict (Set.Ioc 0 T)) := by
  let g : ℝ → ℝ := fun t ↦ ctlResponseFactor par t * log10 (V t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuous_ctlResponseFactor hβ).continuousOn.mul
      (continuousOn_log10.comp hV_cont fun t ht ↦ zero_lt_one.trans_le (hV1 t ht))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hind_eq : ctlDelta1 par V = Set.indicator (Set.Ici par.t₁) g := by
    ext t; by_cases hlt : t < par.t₁
    · simp [ctlDelta1, Set.indicator, hlt, not_le.mpr hlt]
    · simp [ctlDelta1, g, Set.indicator, hlt, not_lt.mp hlt]
  have haesm : AEStronglyMeasurable (ctlDelta1 par V) (volume.restrict (Set.Ioc 0 T)) := by
    rw [hind_eq]
    exact ((hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).indicator
      measurableSet_Ici
  let _ : Fact (volume (Set.Ioc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine (memLp_top_of_bound haesm (max M 0) ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [ctlDelta1_def]; split_ifs
  · simp
  · exact (hM t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left M 0)

/-- General interval integrability and $L^2((0, T])$ membership for `ctlDeathRate` and
`ctlInitControl` ($T \ge 0$, $0 \le \beta_{\mathrm{CTL}}$). -/
theorem ctl_integrable_and_memLp {par : CTLResponseParams} {T : ℝ} (hT : 0 ≤ T)
    (hβ : 0 ≤ par.βCTL) {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV1 : ∀ t ∈ Set.Icc 0 T, 1 ≤ V t) :
    IntervalIntegrable (ctlDeathRate par V) volume 0 T ∧
      MemLp (ctlDeathRate par V) 2 (volume.restrict (Set.Ioc 0 T)) ∧
      IntervalIntegrable (ctlInitControl par V) volume 0 T ∧
      MemLp (ctlInitControl par V) 2 (volume.restrict (Set.Ioc 0 T)) := by
  let _ : Fact (volume (Set.Ioc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hΔ_lp := memLp_ctlDelta1 hβ hV_cont hV1
  have hΔ_ii : IntervalIntegrable (ctlDelta1 par V) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hΔ_lp.integrable one_le_two)
  exact ⟨intervalIntegrable_const.add hΔ_ii, (memLp_const par.d₀).add hΔ_lp,
    intervalIntegrable_const.add hΔ_ii, (memLp_const par.E₀Base).add hΔ_lp⟩

/-! #### 4.1 Patient 1 and Patient 4 Full Admissibility -/

private lemma ctl_admissible_of_eq_onset {par : CTLResponseParams} {T B : ℝ}
    (hd₀ : 0 < par.d₀) (hβ : 0 < par.βCTL) (hδ₁ : 0 < par.δT₁) (hδ : par.δT₁ ≤ par.δT₂)
    (ht₁₂ : par.t₁ = par.t₂) (hE_lo : 1 ≤ par.E₀Base) (hE_hi : par.E₀Base + par.βCTL * B ≤ 10)
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 T))
    (hV : ∀ t ∈ Set.Icc 0 T, 1 ≤ V t ∧ log10 (V t) ≤ B) :
    IsAdmissibleDeathRate T (ctlDeathRate par V) ∧
      ctlInitControl par V ∈ admissibleControlSet T := by
  have hV_pos : ∀ t ∈ Set.Icc 0 T, 0 < V t := fun t ht ↦ zero_lt_one.trans_le (hV t ht).1
  refine ⟨⟨continuousOn_ctlDeathRate_of_eq_onset hβ.le ht₁₂ hV_cont hV_pos, fun t ht ↦ ?_⟩,
    ⟨continuousOn_ctlInitControl_of_eq_onset hβ.le ht₁₂ hV_cont hV_pos, fun t ht ↦ ?_⟩⟩
  · have hΔ := (ctlDelta1_mem_Icc hβ hδ₁ hδ ht₁₂.le (hV t ht).1 (hV t ht).2).1
    rw [ctlDeathRate_def]; linarith
  · obtain ⟨h1, h2⟩ := ctlDelta1_mem_Icc hβ hδ₁ hδ ht₁₂.le (hV t ht).1 (hV t ht).2
    rw [ctlInitControl_def]; exact ⟨by linarith, by linarith⟩

/-- Full `IsAdmissibleDeathRate 363` and `admissibleControlSet 363` membership for Patient 1 on
any continuous viral-load profile $V$ on $[0, 363]$ with $1 \le V(t)$ and $\log_{10} V(t) \le 8$. -/
theorem patient1_ctl_admissible {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 363))
    (hV : ∀ t ∈ Set.Icc 0 363, 1 ≤ V t ∧ log10 (V t) ≤ 8) :
    IsAdmissibleDeathRate 363 (ctlDeathRate patient1CTLParams V) ∧
      ctlInitControl patient1CTLParams V ∈ admissibleControlSet 363 :=
  ctl_admissible_of_eq_onset (by norm_num [patient1CTLParams]) (by norm_num [patient1CTLParams])
    (by norm_num [patient1CTLParams]) (by norm_num [patient1CTLParams]) rfl
    (by norm_num [patient1CTLParams]) (by norm_num [patient1CTLParams]) hV_cont hV

/-- Full admissibility of Patient 1 CTL death rate and initial control on both
`interpVirusObs Q hQ patient1Sample` and its nodal re-interpolation onto `initialClinicalMesh`. -/
theorem patient1_ctl_admissible_clinical (Q : TimePartition 363) (hQ : Q.N = 7) :
    let V₀ := interpVirusObs Q hQ patient1Sample
    let V_tau := initialClinicalMesh.reinterpolateNodal V₀
    (IsAdmissibleDeathRate 363 (ctlDeathRate patient1CTLParams V₀) ∧
      ctlInitControl patient1CTLParams V₀ ∈ admissibleControlSet 363) ∧
    (IsAdmissibleDeathRate 363 (ctlDeathRate patient1CTLParams V_tau) ∧
      ctlInitControl patient1CTLParams V_tau ∈ admissibleControlSet 363) :=
  ⟨patient1_ctl_admissible (continuousOn_interpVirusObs Q hQ patient1Sample) fun t _ ↦
    ⟨(patient1_clinical_obs_bounds Q hQ t).1.2.2.1,
     (patient1_clinical_obs_bounds Q hQ t).1.2.2.2.2.trans (by norm_num)⟩,
   patient1_ctl_admissible (initialClinicalMesh.continuousOn_reinterpolateNodal _) fun t _ ↦
    ⟨(patient1_clinical_obs_bounds Q hQ t).2.2.2.1,
     (patient1_clinical_obs_bounds Q hQ t).2.2.2.2.2.trans (by norm_num)⟩⟩

/-- Full `IsAdmissibleDeathRate 363` and `admissibleControlSet 363` membership for Patient 4 on
any continuous viral-load profile $V$ on $[0, 363]$ with $1 \le V(t)$ and $\log_{10} V(t) \le 8$. -/
theorem patient4_ctl_admissible {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 363))
    (hV : ∀ t ∈ Set.Icc 0 363, 1 ≤ V t ∧ log10 (V t) ≤ 8) :
    IsAdmissibleDeathRate 363 (ctlDeathRate patient4CTLParams V) ∧
      ctlInitControl patient4CTLParams V ∈ admissibleControlSet 363 :=
  ctl_admissible_of_eq_onset (by norm_num [patient4CTLParams]) (by norm_num [patient4CTLParams])
    (by norm_num [patient4CTLParams]) (by norm_num [patient4CTLParams]) rfl
    (by norm_num [patient4CTLParams]) (by norm_num [patient4CTLParams]) hV_cont hV

/-- Full admissibility of Patient 4 CTL death rate and initial control on both
`interpVirusObs Q hQ patient4Sample` and its nodal re-interpolation onto `initialClinicalMesh`. -/
theorem patient4_ctl_admissible_clinical (Q : TimePartition 363) (hQ : Q.N = 7) :
    let V₀ := interpVirusObs Q hQ patient4Sample
    let V_tau := initialClinicalMesh.reinterpolateNodal V₀
    (IsAdmissibleDeathRate 363 (ctlDeathRate patient4CTLParams V₀) ∧
      ctlInitControl patient4CTLParams V₀ ∈ admissibleControlSet 363) ∧
    (IsAdmissibleDeathRate 363 (ctlDeathRate patient4CTLParams V_tau) ∧
      ctlInitControl patient4CTLParams V_tau ∈ admissibleControlSet 363) :=
  ⟨patient4_ctl_admissible (continuousOn_interpVirusObs Q hQ patient4Sample) fun t _ ↦
    ⟨(patient4_clinical_obs_bounds Q hQ t).1.2.2.1,
     (patient4_clinical_obs_bounds Q hQ t).1.2.2.2.2.trans (by norm_num)⟩,
   patient4_ctl_admissible (initialClinicalMesh.continuousOn_reinterpolateNodal _) fun t _ ↦
    ⟨(patient4_clinical_obs_bounds Q hQ t).2.2.2.1,
     (patient4_clinical_obs_bounds Q hQ t).2.2.2.2.2.trans (by norm_num)⟩⟩

/-- Global forward-model well-posedness on $[0, 363]$ for the Patient 1 and Patient 4 clinical CTL
initializations with baseline `table1Rates` and `paperInitState`. -/
theorem isForwardSolution_patient1_and_patient4_clinical :
    let V₁ := interpVirusObs clinicalSamplePartition rfl patient1Sample
    let d₁ := ctlDeathRate patient1CTLParams V₁
    let E₁ := ctlInitControl patient1CTLParams V₁
    let V₄ := interpVirusObs clinicalSamplePartition rfl patient4Sample
    let d₄ := ctlDeathRate patient4CTLParams V₄
    let E₄ := ctlInitControl patient4CTLParams V₄
    IsForwardSolution table1Rates d₁ E₁ paperInitState 363
      (forwardTrajectory table1Rates d₁ E₁ paperInitState 363) ∧
    IsForwardSolution table1Rates d₄ E₄ paperInitState 363
      (forwardTrajectory table1Rates d₄ E₄ paperInitState 363) := by
  obtain ⟨⟨hd₁, hE₁⟩, _⟩ := patient1_ctl_admissible_clinical clinicalSamplePartition rfl
  obtain ⟨⟨hd₄, hE₄⟩, _⟩ := patient4_ctl_admissible_clinical clinicalSamplePartition rfl
  exact ⟨isForwardSolution_forwardTrajectory table1Rates (by norm_num) hd₁ hE₁.1
    (fun _ ht ↦ (pos_of_mem_admissibleControlSet hE₁ ht).le) isAdmissibleInitState_paperInitState,
   isForwardSolution_forwardTrajectory table1Rates (by norm_num) hd₄ hE₄.1
    (fun _ ht ↦ (pos_of_mem_admissibleControlSet hE₄ ht).le) isAdmissibleInitState_paperInitState⟩

/-! #### 4.2 Patient 2 and Patient 3 Box Bounds, $L^2$ Integrability, and $t = 1$ Jump -/

/-- Pointwise physiological lower bound $26 / 100 \le d(t)$ and control box bound
$E^0(t) \in [1, 10]$ for Patient 2 (and Patient 3) whenever $1 \le V(t)$ and
$\log_{10} V(t) \le 8$. -/
theorem patient2_ctl_box_bounds {V : ℝ → ℝ} {t : ℝ} (hV1 : 1 ≤ V t) (hVB : log10 (V t) ≤ 8) :
    26 / 100 ≤ ctlDeathRate patient2CTLParams V t ∧
      ctlInitControl patient2CTLParams V t ∈ Set.Icc (1 : ℝ) 10 := by
  obtain ⟨h1, h2⟩ := ctlDelta1_mem_Icc (par := patient2CTLParams)
    (by norm_num [patient2CTLParams]) (by norm_num [patient2CTLParams])
    (by norm_num [patient2CTLParams]) (by norm_num [patient2CTLParams]) hV1 hVB
  have h2' : ctlDelta1 patient2CTLParams V t ≤ 4 / 5 :=
    h2.trans_eq (by norm_num [patient2CTLParams])
  have hd0 : patient2CTLParams.d₀ = 26 / 100 := rfl
  have hE0 : patient2CTLParams.E₀Base = 1 := rfl
  rw [ctlDeathRate_def, ctlInitControl_def, hd0, hE0]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Pointwise death-rate and control box bounds for Patient 3. -/
theorem patient3_ctl_box_bounds {V : ℝ → ℝ} {t : ℝ} (hV1 : 1 ≤ V t) (hVB : log10 (V t) ≤ 8) :
    26 / 100 ≤ ctlDeathRate patient3CTLParams V t ∧
      ctlInitControl patient3CTLParams V t ∈ Set.Icc (1 : ℝ) 10 :=
  patient2_ctl_box_bounds hV1 hVB

/-- Box bounds for Patient 2 and Patient 3 evaluated on their clinical viral-load curves. -/
theorem patient2_and_patient3_ctl_box_bounds_clinical (Q : TimePartition 363) (hQ : Q.N = 7)
    (t : ℝ) :
    (26 / 100 ≤ ctlDeathRate patient2CTLParams (interpVirusObs Q hQ patient2Sample) t ∧
      ctlInitControl patient2CTLParams (interpVirusObs Q hQ patient2Sample) t ∈
        Set.Icc (1 : ℝ) 10) ∧
    (26 / 100 ≤ ctlDeathRate patient3CTLParams (interpVirusObs Q hQ patient3Sample) t ∧
      ctlInitControl patient3CTLParams (interpVirusObs Q hQ patient3Sample) t ∈
        Set.Icc (1 : ℝ) 10) :=
  ⟨patient2_ctl_box_bounds (patient2_clinical_obs_bounds Q hQ t).1.2.2.1
    ((patient2_clinical_obs_bounds Q hQ t).1.2.2.2.2.trans (by norm_num)),
   patient3_ctl_box_bounds (patient3_clinical_obs_bounds Q hQ t).1.2.2.1
    ((patient3_clinical_obs_bounds Q hQ t).1.2.2.2.2.trans (by norm_num))⟩

/-- Interval integrability and $L^2((0, 363])$ membership of `ctlDeathRate` and `ctlInitControl`
for Patient 2 (and Patient 3) on any continuous viral-load profile $V \ge 1$ on $[0, 363]$. -/
theorem patient2_ctl_integrable_and_memLp {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 363))
    (hV1 : ∀ t ∈ Set.Icc 0 363, 1 ≤ V t) :
    IntervalIntegrable (ctlDeathRate patient2CTLParams V) volume 0 363 ∧
      MemLp (ctlDeathRate patient2CTLParams V) 2 (volume.restrict (Set.Ioc 0 363)) ∧
      IntervalIntegrable (ctlInitControl patient2CTLParams V) volume 0 363 ∧
      MemLp (ctlInitControl patient2CTLParams V) 2 (volume.restrict (Set.Ioc 0 363)) :=
  ctl_integrable_and_memLp (by norm_num) (by norm_num [patient2CTLParams]) hV_cont hV1

/-- Interval integrability and $L^2((0, 363])$ membership for Patient 3. -/
theorem patient3_ctl_integrable_and_memLp {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Set.Icc 0 363))
    (hV1 : ∀ t ∈ Set.Icc 0 363, 1 ≤ V t) :
    IntervalIntegrable (ctlDeathRate patient3CTLParams V) volume 0 363 ∧
      MemLp (ctlDeathRate patient3CTLParams V) 2 (volume.restrict (Set.Ioc 0 363)) ∧
      IntervalIntegrable (ctlInitControl patient3CTLParams V) volume 0 363 ∧
      MemLp (ctlInitControl patient3CTLParams V) 2 (volume.restrict (Set.Ioc 0 363)) :=
  patient2_ctl_integrable_and_memLp hV_cont hV1

/-- Strict positivity `0 < ctlResponseFactor patient2CTLParams 1` at the onset time $t = 1$
induced by the delayed contraction shift $t_1 = 1 < t_2 = 50$. -/
theorem ctlResponseFactor_patient2_one_pos : 0 < ctlResponseFactor patient2CTLParams 1 := by
  rw [ctlResponseFactor_def]
  have hκ : ctlKappa patient2CTLParams.βCTL = 10001 := by norm_num [ctlKappa, patient2CTLParams]
  have h1 : -(1 - patient2CTLParams.t₁) / patient2CTLParams.δT₁ = 0 := by
    norm_num [patient2CTLParams]
  have h2 : -(1 - patient2CTLParams.t₂) / patient2CTLParams.δT₂ = 49 / 5 := by
    norm_num [patient2CTLParams]
  rw [hκ, h1, h2, Real.exp_zero, mul_one]
  have hexp : (1 : ℝ) < Real.exp (49 / 5) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hβ : patient2CTLParams.βCTL = 1 / 10 := rfl
  rw [hβ]; exact sub_pos.mpr (div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith))

/-- Left-hand limit $\lim_{t \to 1^-} E^0(t) = 1$ for `patient2CTLParams` on every profile $V$. -/
theorem tendsto_ctlInitControl_patient2_nhdsWithin_Iio_one (V : ℝ → ℝ) :
    Filter.Tendsto (ctlInitControl patient2CTLParams V) (𝓝[<] 1) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  have ht' : t < patient2CTLParams.t₁ := ht
  rw [ctlInitControl_def, ctlDelta1_of_lt patient2CTLParams V ht']; norm_num [patient2CTLParams]

/-- Whenever $1 < V(1)$, the Patient 2 (and Patient 3) initial CTL control jumps strictly above $1$
at $t = 1$, has left limit $1$, and is discontinuous at $t = 1$ and on $[0, 363]$. -/
theorem patient2_ctlInitControl_jump_at_one {V : ℝ → ℝ} (hV1 : 1 < V 1) :
    Filter.Tendsto (ctlInitControl patient2CTLParams V) (𝓝[<] 1) (𝓝 1) ∧
      1 < ctlInitControl patient2CTLParams V 1 ∧
      ¬ ContinuousAt (ctlInitControl patient2CTLParams V) 1 ∧
      ¬ ContinuousOn (ctlInitControl patient2CTLParams V) (Set.Icc 0 363) := by
  have hleft := tendsto_ctlInitControl_patient2_nhdsWithin_Iio_one V
  have hlog : 0 < log10 (V 1) := (log10_pos_iff (zero_lt_one.trans hV1)).mpr hV1
  have hgt : 1 < ctlInitControl patient2CTLParams V 1 := by
    have hE0 : patient2CTLParams.E₀Base = 1 := rfl
    rw [ctlInitControl_def, hE0,
      ctlDelta1_of_le patient2CTLParams V (by norm_num [patient2CTLParams])]
    linarith [mul_pos ctlResponseFactor_patient2_one_pos hlog]
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Iio])
  have hnot_contOn : ¬ ContinuousOn (ctlInitControl patient2CTLParams V) (Set.Icc 0 363) := by
    intro hcont
    have hnhds : Set.Icc (0 : ℝ) 363 ∈ 𝓝[<] (1 : ℝ) := mem_nhdsWithin.mpr
      ⟨Set.Ioo 0 2, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
        fun _ ht ↦ ⟨ht.1.1.le, ht.2.le.trans (by norm_num)⟩⟩
    exact hgt.ne (tendsto_nhds_unique hleft
      ((hcont 1 ⟨by norm_num, by norm_num⟩).mono_of_mem_nhdsWithin hnhds))
  exact ⟨hleft, hgt, fun hc ↦ hgt.ne (tendsto_nhds_unique hleft hc.continuousWithinAt),
    hnot_contOn⟩

/-- Explicit onset-jump and non-continuity characterization at $t = 1$ for Patient 2 on both
`interpVirusObs clinicalSamplePartition rfl patient2Sample` and its nodal re-interpolation onto
`initialClinicalMesh`. -/
theorem patient2_clinical_jump_at_one :
    let V₀ := interpVirusObs clinicalSamplePartition rfl patient2Sample
    let V_tau := initialClinicalMesh.reinterpolateNodal V₀
    (Filter.Tendsto (ctlInitControl patient2CTLParams V₀) (𝓝[<] 1) (𝓝 1) ∧
      1 < ctlInitControl patient2CTLParams V₀ 1 ∧
      ¬ ContinuousOn (ctlInitControl patient2CTLParams V₀) (Set.Icc 0 363)) ∧
    (Filter.Tendsto (ctlInitControl patient2CTLParams V_tau) (𝓝[<] 1) (𝓝 1) ∧
      1 < ctlInitControl patient2CTLParams V_tau 1 ∧
      ¬ ContinuousOn (ctlInitControl patient2CTLParams V_tau) (Set.Icc 0 363)) := by
  intro V₀ V_tau
  obtain ⟨hl₀, hg₀, _, hnc₀⟩ :=
    patient2_ctlInitControl_jump_at_one one_lt_patient2_interpVirusObs_one
  have hVtau1 : 1 < V_tau 1 := by
    dsimp only [V_tau]; rw [reinterpolateNodal_initialClinicalMesh_at_one]
    exact one_lt_patient2_interpVirusObs_one
  obtain ⟨hlt, hgt, _, hnct⟩ := patient2_ctlInitControl_jump_at_one hVtau1
  exact ⟨⟨hl₀, hg₀, hnc₀⟩, ⟨hlt, hgt, hnct⟩⟩

/-- Explicit onset-jump and non-continuity characterization at $t = 1$ for Patient 3 on both
`interpVirusObs clinicalSamplePartition rfl patient3Sample` and its nodal re-interpolation onto
`initialClinicalMesh`. -/
theorem patient3_clinical_jump_at_one :
    let V₀ := interpVirusObs clinicalSamplePartition rfl patient3Sample
    let V_tau := initialClinicalMesh.reinterpolateNodal V₀
    (Filter.Tendsto (ctlInitControl patient3CTLParams V₀) (𝓝[<] 1) (𝓝 1) ∧
      1 < ctlInitControl patient3CTLParams V₀ 1 ∧
      ¬ ContinuousOn (ctlInitControl patient3CTLParams V₀) (Set.Icc 0 363)) ∧
    (Filter.Tendsto (ctlInitControl patient3CTLParams V_tau) (𝓝[<] 1) (𝓝 1) ∧
      1 < ctlInitControl patient3CTLParams V_tau 1 ∧
      ¬ ContinuousOn (ctlInitControl patient3CTLParams V_tau) (Set.Icc 0 363)) := by
  intro V₀ V_tau
  obtain ⟨hl₀, hg₀, _, hnc₀⟩ :=
    patient2_ctlInitControl_jump_at_one one_lt_patient3_interpVirusObs_one
  have hVtau1 : 1 < V_tau 1 := by
    dsimp only [V_tau]; rw [reinterpolateNodal_initialClinicalMesh_at_one]
    exact one_lt_patient3_interpVirusObs_one
  obtain ⟨hlt, hgt, _, hnct⟩ := patient2_ctlInitControl_jump_at_one hVtau1
  exact ⟨⟨hl₀, hg₀, hnc₀⟩, ⟨hlt, hgt, hnct⟩⟩

end Papers.arxiv_2508_13123
