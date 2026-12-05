module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21443.WellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conforming $hp$-Galerkin Finite Element Discretization and Error Bounds

Formalization of Section 4.1 (`hp_DDM_draft.tex`, lines 408-437, Eq. (24)) of Mallikarjunaiah
(`arXiv:2512.21443v1`):
- Reference square `[0, 1]^2` bilinear $\mathbb{Q}_1$ shape functions (`q1RefVertex`, `q1RefBasis`),
  partition of unity, Kronecker-delta nodal interpolation, linear independence, and local
  tensor-product $\mathbb{Q}_{p_K}$ degree-of-freedom counts (`qpElementLocalDofs`).
- Conforming $hp$-Galerkin finite element subspace
  `V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)`,
  discrete nonlinear residual (`discreteResidual`, Eq. (24)) built directly over
  `WeakFormulation.nonlinearElasticPairing`, Galerkin consistency, nonlinear Galerkin orthogonality,
  discrete uniqueness (`discreteWeakSolution_unique`), and Céa-type quasi-optimality error estimate
  (`cea_quasi_optimality_error_bound`).
- Small-data discrete weak existence and uniqueness (`existsUnique_smallData_discreteWeakSolution`)
  on any complete conforming subspace satisfying a discrete $L^\infty$–$H^1$ divergence inverse
  inequality, together with universal 1D-span inverse bounds (`discreteInverseBound_span_singleton`)
  and a concrete nonzero quadratic bubble witness on the 2D unit disk `B(0, 1) ⊆ ℝ²`
  (`unitDiskBubbleField`, `planarDiskDiscreteGalerkin_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Reference element basis and $\mathbb{Q}_{p_K}$ local DOFs:
  `q1RefVertex`, `q1RefBasis`, `sum_q1RefBasis_eq_one`, `q1RefBasis_at_q1RefVertex`,
  `q1RefBasis_nonneg`, `linearIndependent_q1RefBasis`, `qpElementLocalDofs`,
  `qpElementLocalDofs_q1_planar`, `qpElementLocalDofs_strictMono`.
- Conforming Galerkin residual, uniqueness, and Céa quasi-optimality:
  `discreteResidual`, `isWeakNonlinearElasticSolution_iff_discreteResidual_eq_zero`,
  `IsDiscreteWeakSolution`, `galerkin_orthogonality_nonlinear`, `InEllipticVolumetricInterval`,
  `nonlinearElasticPairing_strongly_monotone`, `nonlinearElasticPairing_lipschitz`,
  `discreteWeakSolution_unique`, `cea_quasi_optimality_error_bound`.
- Discrete small-data solvability and 2D unit-disk bubble witness:
  `existsUnique_smallData_discreteWeakSolution`, `discreteInverseBound_span_singleton`,
  `planarUnitDisk`, `planarUnitDisk_isBoundedLipschitzDomain`,
  `unitDiskBubbleW1p`, `unitDiskBubbleField`, `planarDiskDiscreteGalerkin_witness`.

## Source correspondence
- Conforming $hp$-Galerkin discretization, variable polynomial degrees $p_K$, and discrete nonlinear
  residual Eq. (24): Section 4.1 (`hp_DDM_draft.tex`, lines 413-437).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

section Q1ReferenceBasis

/-- Counter-clockwise vertices `(0, 0), (1, 0), (1, 1), (0, 1)` of `[0, 1]^2`. -/
def q1RefVertex (i : Fin 4) : ℝ × ℝ :=
  match i with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)

theorem q1RefVertex_def (i : Fin 4) :
    q1RefVertex i =
      match i with
      | 0 => (0, 0)
      | 1 => (1, 0)
      | 2 => (1, 1)
      | 3 => (0, 1) := by
  unfold q1RefVertex; rfl

@[simp] theorem q1RefVertex_zero : q1RefVertex 0 = (0, 0) := by unfold q1RefVertex; rfl
@[simp] theorem q1RefVertex_one : q1RefVertex 1 = (1, 0) := by unfold q1RefVertex; rfl
@[simp] theorem q1RefVertex_two : q1RefVertex 2 = (1, 1) := by unfold q1RefVertex; rfl
@[simp] theorem q1RefVertex_three : q1RefVertex 3 = (0, 1) := by unfold q1RefVertex; rfl

/-- Standard bilinear $\mathbb{Q}_1$ nodal shape functions on `[0, 1]^2`. -/
def q1RefBasis (i : Fin 4) (x y : ℝ) : ℝ :=
  match i with
  | 0 => (1 - x) * (1 - y)
  | 1 => x * (1 - y)
  | 2 => x * y
  | 3 => (1 - x) * y

theorem q1RefBasis_def (i : Fin 4) (x y : ℝ) :
    q1RefBasis i x y =
      match i with
      | 0 => (1 - x) * (1 - y)
      | 1 => x * (1 - y)
      | 2 => x * y
      | 3 => (1 - x) * y := by
  unfold q1RefBasis; rfl

@[simp] theorem q1RefBasis_zero (x y : ℝ) : q1RefBasis 0 x y = (1 - x) * (1 - y) := by
  unfold q1RefBasis; rfl

@[simp] theorem q1RefBasis_one (x y : ℝ) : q1RefBasis 1 x y = x * (1 - y) := by
  unfold q1RefBasis; rfl

@[simp] theorem q1RefBasis_two (x y : ℝ) : q1RefBasis 2 x y = x * y := by
  unfold q1RefBasis; rfl

@[simp] theorem q1RefBasis_three (x y : ℝ) : q1RefBasis 3 x y = (1 - x) * y := by
  unfold q1RefBasis; rfl

/-- Partition of unity property `∑ i, φ_i(x, y) = 1` of the $\mathbb{Q}_1$ reference basis. -/
theorem sum_q1RefBasis_eq_one (x y : ℝ) : ∑ i : Fin 4, q1RefBasis i x y = 1 := by
  simp only [Fin.sum_univ_four, q1RefBasis_zero, q1RefBasis_one, q1RefBasis_two,
    q1RefBasis_three]
  ring

/-- Kronecker-delta nodal interpolation `φ_i(x_j, y_j) = δ_{ij}` at the four vertices of
`[0, 1]^2`. -/
theorem q1RefBasis_at_q1RefVertex (i j : Fin 4) :
    q1RefBasis i (q1RefVertex j).1 (q1RefVertex j).2 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Nonnegativity of the $\mathbb{Q}_1$ shape functions on `[0, 1]^2`. -/
theorem q1RefBasis_nonneg {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (i : Fin 4) : 0 ≤ q1RefBasis i x y := by
  fin_cases i <;> simp <;> nlinarith

/-- Linear independence of the four $\mathbb{Q}_1$ reference basis functions on `ℝ × ℝ`. -/
theorem linearIndependent_q1RefBasis :
    LinearIndependent ℝ (fun i : Fin 4 ↦ fun p : ℝ × ℝ ↦ q1RefBasis i p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrFun hc (q1RefVertex j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q1RefBasis_at_q1RefVertex,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hj
  exact hj

/-- Local element degree-of-freedom count `d * (p_K + 1)^d` for the vector-valued tensor-product
polynomial space $[\mathbb{Q}_{p_K}(\hat{K})]^d$ on $\hat{K} = [0, 1]^d$ (`hp_DDM_draft.tex`,
Section 4.1, lines 417-423). -/
def qpElementLocalDofs (d pK : ℕ) : ℕ :=
  d * (pK + 1) ^ d

theorem qpElementLocalDofs_def (d pK : ℕ) : qpElementLocalDofs d pK = d * (pK + 1) ^ d := by
  unfold qpElementLocalDofs; rfl

@[simp]
theorem qpElementLocalDofs_q1_planar : qpElementLocalDofs 2 1 = 8 := by
  rw [qpElementLocalDofs_def]; norm_num

/-- Polynomial $p$-enrichment (`p₁ < p₂`) strictly increases local element DOFs in any dimension
`0 < d`. -/
theorem qpElementLocalDofs_strictMono {d p₁ p₂ : ℕ} (hd : 0 < d) (hp : p₁ < p₂) :
    qpElementLocalDofs d p₁ < qpElementLocalDofs d p₂ := by
  rw [qpElementLocalDofs_def, qpElementLocalDofs_def]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) hd.ne') hd

end Q1ReferenceBasis

section AbstractLpHelpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma integrable_mul_lp_of_ae_bound_lp {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {M : ℝ} (f₁ f₂ : Lp ℝ 2 μ) (hM : ∀ᵐ x ∂μ, |g x| ≤ M * |f₁ x|) :
    Integrable (fun x ↦ g x * f₂ x) μ := by
  have hint1 : Integrable (fun x ↦ ‖f₁ x‖ ^ 2) μ := (Lp.memLp f₁).norm.integrable_sq
  have hint2 : Integrable (fun x ↦ ‖f₂ x‖ ^ 2) μ := (Lp.memLp f₂).norm.integrable_sq
  have hdom : Integrable (fun x ↦ (|M| / 2) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)) μ :=
    (hint1.add hint2).const_mul (|M| / 2)
  refine hdom.mono' (hg.mul (Lp.aestronglyMeasurable f₂)) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  have hhx : |g x| ≤ |M| * |f₁ x| :=
    hx.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _))
  have hsq1 : ‖f₁ x‖ ^ 2 = |f₁ x| ^ 2 := by rw [Real.norm_eq_abs]
  have hsq2 : ‖f₂ x‖ ^ 2 = |f₂ x| ^ 2 := by rw [Real.norm_eq_abs]
  have h12 : |f₁ x| * |f₂ x| ≤ (1 / 2 : ℝ) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) := by
    rw [hsq1, hsq2]; nlinarith [sq_nonneg (|f₁ x| - |f₂ x|)]
  calc |g x| * |f₂ x| ≤ (|M| * |f₁ x|) * |f₂ x| :=
        mul_le_mul_of_nonneg_right hhx (abs_nonneg _)
    _ = |M| * (|f₁ x| * |f₂ x|) := by ring
    _ ≤ |M| * ((1 / 2 : ℝ) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h12 (abs_nonneg M)
    _ = (|M| / 2) * (‖f₁ x‖ ^ 2 + ‖f₂ x‖ ^ 2) := by ring

private lemma real_inner_lp_self_eq_integral (f : Lp ℝ 2 μ) : ⟪f, f⟫_ℝ = ∫ x, (f x) ^ 2 ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring)

private lemma integrable_const_mul_lp_sq (c : ℝ) (f : Lp ℝ 2 μ) :
    Integrable (fun x ↦ c * (f x) ^ 2) μ := by
  simpa [Real.norm_eq_abs] using ((Lp.memLp f).norm.integrable_sq).const_mul c

private lemma abs_integral_mul_lp_le {g : α → ℝ} (hg : AEStronglyMeasurable g μ)
    {M : ℝ} (hM : 0 ≤ M) (f v : Lp ℝ 2 μ) (hlip : ∀ᵐ x ∂μ, |g x| ≤ M * |f x|) :
    |∫ x, g x * v x ∂μ| ≤ M * ‖f‖ * ‖v‖ := by
  have hint : Integrable (fun x ↦ g x * v x) μ :=
    integrable_mul_lp_of_ae_bound_lp hg f v hlip
  have hint_abs_prod : Integrable (fun x ↦ M * (|f x| * |v x|)) μ :=
    (((Lp.memLp f).norm.integrable_mul (Lp.memLp v).norm).const_mul M).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have h1 : |∫ x, g x * v x ∂μ| ≤ ∫ x, ‖g x * v x‖ ∂μ := abs_integral_le_integral_abs
  have h2 : (∫ x, ‖g x * v x‖ ∂μ) ≤ M * ∫ x, |f x| * |v x| ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae hint.norm hint_abs_prod ?_
    filter_upwards [hlip] with x hx
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hcs : ∫ x, |f x| * |v x| ∂μ ≤ ‖f‖ * ‖v‖ := by
    let A : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _
    let B : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp _
    have hAn : ‖A‖ = ‖f‖ := by
      rw [Lp.norm_toLp _ (Lp.memLp f).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable f),
        ← Lp.norm_def]
    have hBn : ‖B‖ = ‖v‖ := by
      rw [Lp.norm_toLp _ (Lp.memLp v).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable v),
        ← Lp.norm_def]
    have hinner : ∫ x, |f x| * |v x| ∂μ = ⟪A, B⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp] with x hA hB
      rw [hA, hB, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner, ← hAn, ← hBn]
    exact real_inner_le_norm A B
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hcs hM).trans_eq (by ring)))

private lemma abs_lp_ae_le_div_norm {f g : Lp ℝ 2 μ} {c nφ nw M : ℝ}
    (hM : 0 ≤ M) (hnφ : 0 ≤ nφ) (hnw : 0 ≤ nw)
    (hf : f = c • g) (hg0 : nφ = 0 → g = 0) (hnw_eq : nw = |c| * nφ)
    (hg : ∀ᵐ x ∂μ, |g x| ≤ M) :
    ∀ᵐ x ∂μ, |f x| ≤ (M / nφ) * nw := by
  rcases eq_or_lt_of_le hnφ with hn0 | hn_pos
  · have hf0 : f = 0 := by rw [hf, hg0 hn0.symm, smul_zero]
    rw [hf0]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, abs_zero]
    exact mul_nonneg (div_nonneg hM hnφ) hnw
  · rw [hf]
    filter_upwards [Lp.coeFn_smul c g, hg] with x hsm hx
    rw [hsm, Pi.smul_apply, smul_eq_mul, abs_mul, hnw_eq]
    calc |c| * |g x| ≤ |c| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      _ = (M / nφ) * (|c| * nφ) := by field_simp [hn_pos.ne']

end AbstractLpHelpers

section PureRealHelpers

private lemma min_modulus_strain_div_le {e d ch ns nd : ℝ}
    (hns : 0 ≤ ns) (hnd : 0 ≤ nd) (hnd_le : nd ≤ d * ns) :
    min e (e + d * ch) * ns ≤ e * ns + ch * nd := by
  rcases le_or_gt 0 ch with hch | hch
  · nlinarith [mul_nonneg hch hnd, min_le_left e (e + d * ch)]
  · nlinarith [mul_le_mul_of_nonpos_left hnd_le hch.le, min_le_right e (e + d * ch)]

private lemma cea_quad_div_le {α L nerr ntr : ℝ}
    (hα : 0 < α) (hpos : 0 < nerr) (hquad : α * nerr ^ 2 ≤ L * nerr * ntr) :
    nerr ≤ (L / α) * ntr := by
  have hlin : nerr * α ≤ L * ntr := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  exact hlin

private lemma sqrt_dim_mul_pair_le' {d n₁ n₂ m₁ m₂ : ℝ} (hd : 0 ≤ d) (hm₁ : 0 ≤ m₁) (hn₂ : 0 ≤ n₂)
    (h₁ : n₁ ≤ Real.sqrt d * m₁) (h₂ : n₂ ≤ Real.sqrt d * m₂) :
    n₁ * n₂ ≤ d * (m₁ * m₂) := by
  calc n₁ * n₂ ≤ (Real.sqrt d * m₁) * (Real.sqrt d * m₂) :=
        mul_le_mul h₁ h₂ hn₂ (mul_nonneg (Real.sqrt_nonneg d) hm₁)
    _ = (Real.sqrt d * Real.sqrt d) * (m₁ * m₂) := by ring
    _ = d * (m₁ * m₂) := by rw [Real.mul_self_sqrt hd]

private lemma abs_le_mem_Icc {a b δ x₀ dx : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (a + δ) (b - δ)) (hdx : |dx| ≤ δ) :
    x₀ + dx ∈ Set.Icc a b := by
  rcases abs_le.mp hdx with ⟨hlo, hhi⟩
  exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩

private lemma sub_sub_congr_left {a₁ a₂ b c : ℝ} (h : a₁ = a₂) :
    a₁ - b - c = a₂ - b - c :=
  congrArg (fun t ↦ t - c) (congrArg (fun t ↦ t - b) h)

private lemma add_sub_add_right_cancel (a₁ a₂ b : ℝ) : (a₁ + b) - (a₂ + b) = a₁ - a₂ := by ring

private lemma mul_dim_mh_assoc (m d x : ℝ) : m * (d * x) = (d * m) * x := by ring

end PureRealHelpers

section GalerkinWeakForm

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma sobolevDivL_add_ae (v₁ v₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (v₁ + v₂) x = sobolevDivL v₁ x + sobolevDivL v₂ x := by
  have hpt : ∀ x, sobolevDivL (v₁ + v₂) x = (sobolevDivL v₁ + sobolevDivL v₂) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_add sobolevDivL v₁ v₂)
  filter_upwards [Lp.coeFn_add (sobolevDivL v₁) (sobolevDivL v₂)] with x hx
  rw [hpt, hx, Pi.add_apply]

private lemma sobolevDivL_sub_ae (u w : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (u - w) x = sobolevDivL u x - sobolevDivL w x := by
  have hpt : ∀ x, sobolevDivL (u - w) x = (sobolevDivL u - sobolevDivL w) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_sub sobolevDivL u w)
  filter_upwards [Lp.coeFn_sub (sobolevDivL u) (sobolevDivL w)] with x hx
  rw [hpt, hx, Pi.sub_apply]

private lemma measurable_scalarVolumetricStress (E₁ E₂ dim β : ℝ) :
    Measurable (fun ξ : ℝ ↦ scalarVolumetricStress E₁ E₂ dim β ξ) := by
  have heq : (fun ξ : ℝ ↦ scalarVolumetricStress E₁ E₂ dim β ξ) =
      fun ξ : ℝ ↦ -E₂ * ((ξ + β * ξ ^ 2) / (E₁ + dim * E₂ * (1 + β * ξ))) := by
    ext ξ; rw [scalarVolumetricStress_def, constitutiveDenom_def]
  rw [heq]
  exact ((measurable_id.add (measurable_const.mul (measurable_id.pow_const 2))).div
    (measurable_const.add (measurable_const.mul
      (measurable_const.add (measurable_const.mul measurable_id))))).const_mul (-E₂)

private lemma integrable_scalarVolumetricStress_mul_div {E₁ E₂ β : ℝ}
    {u : SobolevH1Vec Ω} {M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M * |sobolevDivL u x|)
    (v : SobolevH1Vec Ω) :
    Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  integrable_mul_lp_of_ae_bound_lp
    ((Measurable.comp_aemeasurable
      (measurable_scalarVolumetricStress E₁ E₂ (d : ℝ) β)
      (Lp.aestronglyMeasurable (sobolevDivL u)).aemeasurable).aestronglyMeasurable)
    (sobolevDivL u) (sobolevDivL v) hM

/-- Additivity of `nonlinearElasticPairing` in its linear test argument `v` under linear growth of
the volumetric stress along `u`. -/
theorem nonlinearElasticPairing_add_right_of_linear_bound {E₁ E₂ β : ℝ} {u : SobolevH1Vec Ω} {M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M * |sobolevDivL u x|)
    (v₁ v₂ : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ β u (v₁ + v₂) =
      nonlinearElasticPairing E₁ E₂ β u v₁ + nonlinearElasticPairing E₁ E₂ β u v₂ := by
  have hi₁ := integrable_scalarVolumetricStress_mul_div hM v₁
  have hi₂ := integrable_scalarVolumetricStress_mul_div hM v₂
  have hi₁₂ := integrable_scalarVolumetricStress_mul_div hM (v₁ + v₂)
  have hlin : (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL (v₁ + v₂)⟫_ℝ =
      (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v₁⟫_ℝ +
        (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v₂⟫_ℝ := by
    rw [map_add, inner_add_right, mul_add]
  have hae : (fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
      sobolevDivL (v₁ + v₂) x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v₁ x +
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v₂ x := by
    filter_upwards [sobolevDivL_add_ae v₁ v₂] with x hx; rw [hx]; ring
  have hint_eq := (integral_congr_ae hae).trans (integral_add hi₁ hi₂)
  exact (nonlinearElasticPairing_eq_inner_add_integral hi₁₂).trans
    ((congrArg₂ HAdd.hAdd hlin hint_eq).trans
      ((add_add_add_comm _ _ _ _).trans
        (congrArg₂ HAdd.hAdd (nonlinearElasticPairing_eq_inner_add_integral hi₁).symm
          (nonlinearElasticPairing_eq_inner_add_integral hi₂).symm)))

/-- Discrete nonlinear Galerkin residual
`R(u_h; v_h) = a(u_h; v_h) - (⟪f, v_h⟫_{L²} + G_N(v_h))` (Section 4.1, Eq. (24)). -/
def discreteResidual (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) (v : MixedDirichletH1Vec hd hΩ ΓD) : ℝ :=
  nonlinearElasticPairing E₁ E₂ β u (v : SobolevH1Vec Ω) -
    (⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v)

theorem discreteResidual_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) (v : MixedDirichletH1Vec hd hΩ ΓD) :
    discreteResidual hd hΩ ΓD E₁ E₂ β f G_N u v =
      nonlinearElasticPairing E₁ E₂ β u (v : SobolevH1Vec Ω) -
        (⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) := by
  unfold discreteResidual; rfl

/-- Exact equivalence between the continuous weak problem Eq. (17)
(`IsWeakNonlinearElasticSolution`) and vanishing of `discreteResidual` against all test fields in
`MixedDirichletH1Vec hd hΩ ΓD`. -/
theorem isWeakNonlinearElasticSolution_iff_discreteResidual_eq_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u ↔
      u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          discreteResidual hd hΩ ΓD E₁ E₂ β f G_N u v = 0 := by
  rw [isWeakNonlinearElasticSolution_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [discreteResidual_def, sub_eq_zero]

/-- Discrete weak solution predicate for a conforming $hp$-Galerkin subspace
`V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)` and Dirichlet lift `U_D` (Eq. (24)). -/
def IsDiscreteWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (U_D : SobolevH1Vec Ω) (u_h : SobolevH1Vec Ω) : Prop :=
  (∃ w_h : V_h, u_h = U_D + ((w_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) ∧
    ∀ v_h : V_h,
      discreteResidual hd hΩ ΓD E₁ E₂ β f G_N u_h (v_h : MixedDirichletH1Vec hd hΩ ΓD) = 0

theorem isDiscreteWeakSolution_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (U_D : SobolevH1Vec Ω) (u_h : SobolevH1Vec Ω) :
    IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h ↔
      (∃ w_h : V_h, u_h = U_D + ((w_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) ∧
        ∀ v_h : V_h,
          discreteResidual hd hΩ ΓD E₁ E₂ β f G_N u_h (v_h : MixedDirichletH1Vec hd hΩ ΓD) = 0 := by
  unfold IsDiscreteWeakSolution; exact Iff.rfl

/-- **Nonlinear Galerkin orthogonality**: for any continuous weak solution `u` of Eq. (17) and any
discrete weak solution `u_h` of Eq. (24) on a conforming subspace `V_h`, `a(u; v_h) = a(u_h; v_h)`
for every `v_h ∈ V_h`. -/
theorem galerkin_orthogonality_nonlinear {hd : 0 < d}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {E₁ E₂ β : ℝ}
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₀ U_D u u_h : SobolevH1Vec Ω}
    {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    (hu : IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u)
    (huh : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h)
    (v_h : V_h) :
    nonlinearElasticPairing E₁ E₂ β u
        ((v_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) =
      nonlinearElasticPairing E₁ E₂ β u_h
        ((v_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) := by
  have h1 := ((isWeakNonlinearElasticSolution_iff ..).mp hu).2 (v_h : MixedDirichletH1Vec hd hΩ ΓD)
  have h2 := sub_eq_zero.mp (huh.2 v_h)
  rw [h1, h2]

/-- Elliptic volumetric regime on the unordered interval between `a` and `b`: the denominator is
nonzero and `h'(ξ)` satisfies `c_h ≤ h'(ξ)` and `|h'(ξ)| ≤ M_h` for all `ξ ∈ Set.uIcc a b`. -/
def InEllipticVolumetricInterval (E₁ E₂ dim β c_h M_h a b : ℝ) : Prop :=
  ∀ ξ ∈ Set.uIcc a b,
    constitutiveDenom E₁ E₂ dim β ξ ≠ 0 ∧
    c_h ≤ scalarVolumetricStressDeriv E₁ E₂ dim β ξ ∧
    |scalarVolumetricStressDeriv E₁ E₂ dim β ξ| ≤ M_h

private lemma scalarVolumetricStress_mvt_bounds {E₁ E₂ dim β c_h M_h ξ₁ ξ₂ : ℝ}
    (hreg : InEllipticVolumetricInterval E₁ E₂ dim β c_h M_h ξ₁ ξ₂) :
    c_h * (ξ₁ - ξ₂) ^ 2 ≤
      (scalarVolumetricStress E₁ E₂ dim β ξ₁ - scalarVolumetricStress E₁ E₂ dim β ξ₂) *
        (ξ₁ - ξ₂) ∧
    |scalarVolumetricStress E₁ E₂ dim β ξ₁ - scalarVolumetricStress E₁ E₂ dim β ξ₂| ≤
      M_h * |ξ₁ - ξ₂| := by
  have hdiff : ∀ x ∈ Set.uIcc ξ₁ ξ₂,
      HasDerivAt (fun y ↦ scalarVolumetricStress E₁ E₂ dim β y)
        (scalarVolumetricStressDeriv E₁ E₂ dim β x) x :=
    fun x hx ↦ hasDerivAt_scalarVolumetricStress (hreg x hx).1
  rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
  · have hsub : Set.Icc ξ₁ ξ₂ ⊆ Set.uIcc ξ₁ ξ₂ := by rw [Set.uIcc_of_le hlt.le]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun y ↦ scalarVolumetricStress E₁ E₂ dim β y)
      (fun y ↦ scalarVolumetricStressDeriv E₁ E₂ dim β y) hlt
      (fun x hx ↦ (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (hsub ⟨hx.1.le, hx.2.le⟩))
    obtain ⟨_, hclo, hcabs⟩ := hreg c (hsub ⟨hc.1.le, hc.2.le⟩)
    have heq : scalarVolumetricStress E₁ E₂ dim β ξ₁ - scalarVolumetricStress E₁ E₂ dim β ξ₂ =
        scalarVolumetricStressDeriv E₁ E₂ dim β c * (ξ₁ - ξ₂) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm; linarith
    rw [heq, abs_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hclo (sq_nonneg (ξ₁ - ξ₂))],
      mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)⟩
  · simp
  · have hsub : Set.Icc ξ₂ ξ₁ ⊆ Set.uIcc ξ₁ ξ₂ := by rw [Set.uIcc_of_ge hgt.le]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun y ↦ scalarVolumetricStress E₁ E₂ dim β y)
      (fun y ↦ scalarVolumetricStressDeriv E₁ E₂ dim β y) hgt
      (fun x hx ↦ (hdiff x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdiff x (hsub ⟨hx.1.le, hx.2.le⟩))
    obtain ⟨_, hclo, hcabs⟩ := hreg c (hsub ⟨hc.1.le, hc.2.le⟩)
    have heq : scalarVolumetricStress E₁ E₂ dim β ξ₁ - scalarVolumetricStress E₁ E₂ dim β ξ₂ =
        scalarVolumetricStressDeriv E₁ E₂ dim β c * (ξ₁ - ξ₂) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm; linarith
    rw [heq, abs_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hclo (sq_nonneg (ξ₁ - ξ₂))],
      mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)⟩

private lemma abs_scalarVolumetricStress_le_of_interval_zero {E₁ E₂ dim β c_h M_h ξ : ℝ}
    (h : InEllipticVolumetricInterval E₁ E₂ dim β c_h M_h ξ 0) :
    |scalarVolumetricStress E₁ E₂ dim β ξ| ≤ M_h * |ξ| := by
  simpa using (scalarVolumetricStress_mvt_bounds h).2

private lemma strain_inner_sub_left_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (x y z v : H) (hz : x - y = z) :
    a * ⟪x, v⟫_ℝ - a * ⟪y, v⟫_ℝ = a * ⟪z, v⟫_ℝ := by
  rw [← mul_sub, ← inner_sub_left, hz]

private lemma nonlinearElasticPairing_sub_left_eq {E₁ E₂ β M_h : ℝ} {u w v : SobolevH1Vec Ω}
    (hMu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M_h * |sobolevDivL u x|)
    (hMw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)| ≤ M_h * |sobolevDivL w x|) :
    nonlinearElasticPairing E₁ E₂ β u v - nonlinearElasticPairing E₁ E₂ β w v =
      (1 / E₁) * ⟪sobolevSymmStrainL (u - w), sobolevSymmStrainL v⟫_ℝ +
        ∫ x, (scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
            scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)) * sobolevDivL v x
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hintU := integrable_scalarVolumetricStress_mul_div hMu v
  have hintW := integrable_scalarVolumetricStress_mul_div hMw v
  have hstrain := strain_inner_sub_left_eq (1 / E₁) (sobolevSymmStrainL u) (sobolevSymmStrainL w)
    (sobolevSymmStrainL (u - w)) (sobolevSymmStrainL v) (map_sub sobolevSymmStrainL u w).symm
  have hint_sub : (∫ x, scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) *
        sobolevDivL v x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) -
      (∫ x, scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x) *
        sobolevDivL v x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∫ x, (scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)) * sobolevDivL v x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integral_sub hintU hintW).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm))
  exact (congrArg₂ Sub.sub (nonlinearElasticPairing_eq_inner_add_integral hintU)
    (nonlinearElasticPairing_eq_inner_add_integral hintW)).trans
    ((add_sub_add_comm _ _ _ _).trans (congrArg₂ HAdd.hAdd hstrain hint_sub))

private lemma volumetricStress_integral_sub_ge {E₁ E₂ β c_h M_h : ℝ} {u w : SobolevH1Vec Ω}
    (hreg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
        (sobolevDivL u x) (sobolevDivL w x))
    (hMu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M_h * |sobolevDivL u x|)
    (hMw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)| ≤ M_h * |sobolevDivL w x|) :
    c_h * ‖sobolevDivL (u - w)‖ ^ 2 ≤
      ∫ x, (scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)) *
          sobolevDivL (u - w) x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hintU := integrable_scalarVolumetricStress_mul_div hMu (u - w)
  have hintW := integrable_scalarVolumetricStress_mul_div hMw (u - w)
  have hdiv_sq : c_h * ‖sobolevDivL (u - w)‖ ^ 2 =
      ∫ x, c_h * (sobolevDivL (u - w) x) ^ 2
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (congrArg (c_h * ·)
      ((real_inner_self_eq_norm_sq (sobolevDivL (u - w))).symm.trans
        (real_inner_lp_self_eq_integral (sobolevDivL (u - w))))).trans
      (MeasureTheory.integral_const_mul c_h _).symm
  refine hdiv_sq.trans_le (integral_mono_ae (integrable_const_mul_lp_sq c_h (sobolevDivL (u - w)))
    ((hintU.sub hintW).congr (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)) ?_)
  filter_upwards [hreg, sobolevDivL_sub_ae u w] with x hx hsub
  rw [hsub]; exact (scalarVolumetricStress_mvt_bounds hx).1

private lemma volumetricStress_integral_sub_abs_le {E₁ E₂ β c_h M_h : ℝ} (hMh : 0 ≤ M_h)
    {u w : SobolevH1Vec Ω}
    (hreg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
        (sobolevDivL u x) (sobolevDivL w x))
    (v : SobolevH1Vec Ω) :
    |∫ x, (scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
          scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)) * sobolevDivL v x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))| ≤
      ((d : ℝ) * M_h) * (‖u - w‖ * ‖v‖) := by
  have hmeas_diff : AEStronglyMeasurable
      (fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Measurable.comp_aemeasurable (measurable_scalarVolumetricStress E₁ E₂ (d : ℝ) β)
      (Lp.aestronglyMeasurable (sobolevDivL u)).aemeasurable).aestronglyMeasurable).sub
      ((Measurable.comp_aemeasurable (measurable_scalarVolumetricStress E₁ E₂ (d : ℝ) β)
        (Lp.aestronglyMeasurable (sobolevDivL w)).aemeasurable).aestronglyMeasurable)
  have hlip : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
        scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)| ≤
      M_h * |sobolevDivL (u - w) x| := by
    filter_upwards [hreg, sobolevDivL_sub_ae u w] with x hx hsub
    rw [hsub]; exact (scalarVolumetricStress_mvt_bounds hx).2
  have h1 := (abs_integral_mul_lp_le hmeas_diff hMh (sobolevDivL (u - w)) (sobolevDivL v)
    hlip).trans_eq (mul_assoc _ _ _)
  have h2 : ‖sobolevDivL (u - w)‖ * ‖sobolevDivL v‖ ≤ (d : ℝ) * (‖u - w‖ * ‖v‖) :=
    sqrt_dim_mul_pair_le' (Nat.cast_nonneg d) (norm_nonneg _) (norm_nonneg _)
      (norm_sobolevDivL_le_sqrt_dim_mul_h1 (u - w)) (norm_sobolevDivL_le_sqrt_dim_mul_h1 v)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hMh).trans_eq (mul_dim_mh_assoc M_h _ _))

/-- Strong monotonicity of `nonlinearElasticPairing` on `H¹_{Γ_D}(Ω; ℝ^d)` in the elliptic regime,
proved via `TauCeti.PDE.korn_first_clamped_inequality`. -/
theorem nonlinearElasticPairing_strongly_monotone (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β c_h M_h : ℝ} (hE₁ : 0 < E₁)
    (hc_ell : 0 < min (1 / E₁) (1 / E₁ + (d : ℝ) * c_h)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (u w : SobolevH1Vec Ω),
        u - w ∈ mixedDirichletSubmodule hd hΩ ΓD →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
            (sobolevDivL u x) (sobolevDivL w x)) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h (sobolevDivL u x) 0) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h (sobolevDivL w x) 0) →
        α * ‖u - w‖ ^ 2 ≤
          nonlinearElasticPairing E₁ E₂ β u (u - w) -
            nonlinearElasticPairing E₁ E₂ β w (u - w) := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  let c_el := min (1 / E₁) (1 / E₁ + (d : ℝ) * c_h)
  refine ⟨c_el * C_K, mul_pos hc_ell hCK, fun u w hmem hreg hregU hregW ↦ ?_⟩
  have _ := hE₁
  have hMu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M_h * |sobolevDivL u x| := by
    filter_upwards [hregU] with _ hx; exact abs_scalarVolumetricStress_le_of_interval_zero hx
  have hMw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)| ≤ M_h * |sobolevDivL w x| := by
    filter_upwards [hregW] with _ hx; exact abs_scalarVolumetricStress_le_of_interval_zero hx
  have hdiff_eq : nonlinearElasticPairing E₁ E₂ β u (u - w) -
      nonlinearElasticPairing E₁ E₂ β w (u - w) =
      (1 / E₁) * ‖sobolevSymmStrainL (u - w)‖ ^ 2 +
        ∫ x, (scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) -
            scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)) *
            sobolevDivL (u - w) x
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (nonlinearElasticPairing_sub_left_eq hMu hMw (v := u - w)).trans
      (congrArg (· + _)
        (congrArg ((1 / E₁) * ·) (real_inner_self_eq_norm_sq (sobolevSymmStrainL (u - w)))))
  have hvol_lo := volumetricStress_integral_sub_ge hreg hMu hMw
  have hstrain_lo : c_el * ‖sobolevSymmStrainL (u - w)‖ ^ 2 ≤
      (1 / E₁) * ‖sobolevSymmStrainL (u - w)‖ ^ 2 + c_h * ‖sobolevDivL (u - w)‖ ^ 2 :=
    min_modulus_strain_div_le (sq_nonneg _) (sq_nonneg _)
      (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq _)
  have hkorn_uw : C_K * ‖u - w‖ ^ 2 ≤ ‖sobolevSymmStrainL (u - w)‖ ^ 2 :=
    (congrArg (fun x : ℝ ↦ C_K * x ^ 2) (Submodule.norm_coe ⟨u - w, hmem⟩)).trans_le
      (hKorn ⟨u - w, hmem⟩)
  have h1 : c_el * C_K * ‖u - w‖ ^ 2 ≤ c_el * ‖sobolevSymmStrainL (u - w)‖ ^ 2 :=
    (mul_assoc c_el C_K _).trans_le (mul_le_mul_of_nonneg_left hkorn_uw hc_ell.le)
  exact (h1.trans (hstrain_lo.trans (add_le_add le_rfl hvol_lo))).trans_eq hdiff_eq.symm

/-- Lipschitz continuity of `nonlinearElasticPairing` with respect to its first argument in the
elliptic regime. -/
theorem nonlinearElasticPairing_lipschitz {E₁ E₂ β c_h M_h : ℝ} (hE₁ : 0 < E₁) (hMh : 0 ≤ M_h)
    {u w : SobolevH1Vec Ω}
    (hreg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
        (sobolevDivL u x) (sobolevDivL w x))
    (hregU : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h (sobolevDivL u x) 0)
    (hregW : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h (sobolevDivL w x) 0)
    (v : SobolevH1Vec Ω) :
    |nonlinearElasticPairing E₁ E₂ β u v - nonlinearElasticPairing E₁ E₂ β w v| ≤
      (1 / E₁ + (d : ℝ) * M_h) * ‖u - w‖ * ‖v‖ := by
  have hMu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M_h * |sobolevDivL u x| := by
    filter_upwards [hregU] with _ hx; exact abs_scalarVolumetricStress_le_of_interval_zero hx
  have hMw : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL w x)| ≤ M_h * |sobolevDivL w x| := by
    filter_upwards [hregW] with _ hx; exact abs_scalarVolumetricStress_le_of_interval_zero hx
  have hsplit := nonlinearElasticPairing_sub_left_eq hMu hMw (v := v)
  have hstrain_le : |(1 / E₁) * ⟪sobolevSymmStrainL (u - w), sobolevSymmStrainL v⟫_ℝ| ≤
      (1 / E₁) * (‖u - w‖ * ‖v‖) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hE₁)]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_sobolevSymmStrainL_le_h1 (u - w)) (norm_sobolevSymmStrainL_le_h1 v)
          (norm_nonneg _) (norm_nonneg _)))
      (one_div_pos.mpr hE₁).le
  have hvol_le := volumetricStress_integral_sub_abs_le hMh hreg v
  exact (congrArg abs hsplit).trans_le
    ((abs_add_le _ _).trans
      ((add_le_add hstrain_le hvol_le).trans_eq
        ((add_mul (1 / E₁) ((d : ℝ) * M_h) (‖u - w‖ * ‖v‖)).symm.trans
          (mul_assoc _ _ _).symm)))

/-- Uniqueness of discrete Galerkin solutions in the strongly monotone elliptic regime. -/
theorem discreteWeakSolution_unique {hd : 0 < d}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {E₁ E₂ β α c_h M_h : ℝ}
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {U_D u₁ u₂ : SobolevH1Vec Ω} (hα : 0 < α)
    (hmon : ∀ u w : SobolevH1Vec Ω,
      u - w ∈ mixedDirichletSubmodule hd hΩ ΓD →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
          (sobolevDivL u x) (sobolevDivL w x)) →
      α * ‖u - w‖ ^ 2 ≤
        nonlinearElasticPairing E₁ E₂ β u (u - w) - nonlinearElasticPairing E₁ E₂ β w (u - w))
    (hsol₁ : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u₁)
    (hsol₂ : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u₂)
    (hreg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
        (sobolevDivL u₁ x) (sobolevDivL u₂ x)) :
    u₁ = u₂ := by
  obtain ⟨⟨w₁, rfl⟩, hres₁⟩ := hsol₁
  obtain ⟨⟨w₂, rfl⟩, hres₂⟩ := hsol₂
  let dw : V_h := w₁ - w₂
  have hdiff : (U_D + ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) -
      (U_D + ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) =
      ((dw : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
    add_sub_add_left_eq_sub
      ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)
      ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) U_D
  have hmem : (U_D + ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) -
      (U_D + ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) ∈
      mixedDirichletSubmodule hd hΩ ΓD :=
    hdiff.symm ▸ (dw : MixedDirichletH1Vec hd hΩ ΓD).property
  have h1 := sub_eq_zero.mp (hres₁ dw)
  have h2 := sub_eq_zero.mp (hres₂ dw)
  have hrhs0 : nonlinearElasticPairing E₁ E₂ β
        (U_D + ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))
        ((U_D + ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) -
          (U_D + ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))) -
      nonlinearElasticPairing E₁ E₂ β
        (U_D + ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))
        ((U_D + ((w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) -
          (U_D + ((w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))) = 0 :=
    (congrArg₂ Sub.sub
      ((congrArg (nonlinearElasticPairing E₁ E₂ β _) hdiff).trans h1)
      ((congrArg (nonlinearElasticPairing E₁ E₂ β _) hdiff).trans h2)).trans
      (sub_self _)
  have hle : α * ‖((dw : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)‖ ^ 2 ≤ 0 :=
    (congrArg (fun x : ℝ ↦ α * x ^ 2) (congrArg Norm.norm hdiff.symm)).trans_le
      ((hmon _ _ hmem hreg).trans_eq hrhs0)
  have hzero : ‖((dw : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hle (mul_nonneg hα.le (sq_nonneg _)))).resolve_left hα.ne'
  have hdw0 : ((dw : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hw12 : w₁ = w₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp hdw0))
  exact congrArg (fun z : V_h ↦ U_D + ((z : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) hw12

/-- **Céa-type quasi-optimality error bound**: in the strongly monotone (`α > 0`) and Lipschitz
(`L ≥ 0`) elliptic regime, the Galerkin approximation `u_h` satisfies
`‖u - u_h‖ ≤ (L / α) * ‖u - w_trial‖` for every discrete trial function
`w_trial = U_D + v_h` (`v_h ∈ V_h`). -/
theorem cea_quasi_optimality_error_bound {hd : 0 < d}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} {E₁ E₂ β α L c_h M_h : ℝ}
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {U_D u u_h : SobolevH1Vec Ω} (hα : 0 < α) (hL : 0 ≤ L)
    (hmon : ∀ w₁ w₂ : SobolevH1Vec Ω,
      w₁ - w₂ ∈ mixedDirichletSubmodule hd hΩ ΓD →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
          (sobolevDivL w₁ x) (sobolevDivL w₂ x)) →
      α * ‖w₁ - w₂‖ ^ 2 ≤
        nonlinearElasticPairing E₁ E₂ β w₁ (w₁ - w₂) -
          nonlinearElasticPairing E₁ E₂ β w₂ (w₁ - w₂))
    (hlip : ∀ w₁ w₂ v : SobolevH1Vec Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
          (sobolevDivL w₁ x) (sobolevDivL w₂ x)) →
      |nonlinearElasticPairing E₁ E₂ β w₁ v - nonlinearElasticPairing E₁ E₂ β w₂ v| ≤
        L * ‖w₁ - w₂‖ * ‖v‖)
    (hMu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x)| ≤ M_h * |sobolevDivL u x|)
    (hMuh : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u_h x)| ≤ M_h * |sobolevDivL u_h x|)
    (hu_dir : u - U_D ∈ mixedDirichletSubmodule hd hΩ ΓD)
    (hu_sol : ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
      discreteResidual hd hΩ ΓD E₁ E₂ β f G_N u v = 0)
    (huh_sol : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h)
    (hreg_u_uh : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      InEllipticVolumetricInterval E₁ E₂ (d : ℝ) β c_h M_h
        (sobolevDivL u x) (sobolevDivL u_h x))
    (v_h : V_h) :
    ‖u - u_h‖ ≤ (L / α) *
      ‖u - (U_D + ((v_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))‖ := by
  by_cases heq : u = u_h
  · have h0 : ‖u - u_h‖ = 0 :=
      (congrArg Norm.norm (sub_eq_zero.mpr heq)).trans norm_zero
    exact h0.trans_le (mul_nonneg (div_nonneg hL hα.le) (norm_nonneg _))
  · obtain ⟨⟨w_h, huh_eq⟩, huh_res⟩ := huh_sol
    let w_trial : SobolevH1Vec Ω :=
      U_D + ((v_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)
    let dv : V_h := v_h - w_h
    have hdiff_trial : w_trial - u_h =
        ((dv : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
      (congrArg (w_trial - ·) huh_eq).trans
        (add_sub_add_left_eq_sub
          ((v_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)
          ((w_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) U_D)
    have hmem_err : u - u_h ∈ mixedDirichletSubmodule hd hΩ ΓD := by
      have h1 : u - u_h = (u - U_D) - ((w_h : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
        (congrArg (u - ·) huh_eq).trans (sub_add_eq_sub_sub u U_D _)
      exact h1.symm ▸ (mixedDirichletSubmodule hd hΩ ΓD).sub_mem hu_dir
        (w_h : MixedDirichletH1Vec hd hΩ ΓD).property
    have hdecomp : u - u_h = (u - w_trial) + (w_trial - u_h) :=
      (sub_add_sub_cancel u w_trial u_h).symm
    have horth : nonlinearElasticPairing E₁ E₂ β u (w_trial - u_h) =
        nonlinearElasticPairing E₁ E₂ β u_h (w_trial - u_h) :=
      ((congrArg (nonlinearElasticPairing E₁ E₂ β u) hdiff_trial).trans
        (sub_eq_zero.mp (hu_sol (dv : MixedDirichletH1Vec hd hΩ ΓD)))).trans
        ((congrArg (nonlinearElasticPairing E₁ E₂ β u_h) hdiff_trial).trans
          (sub_eq_zero.mp (huh_res dv))).symm
    have hpair_diff : nonlinearElasticPairing E₁ E₂ β u (u - u_h) -
        nonlinearElasticPairing E₁ E₂ β u_h (u - u_h) =
        nonlinearElasticPairing E₁ E₂ β u (u - w_trial) -
          nonlinearElasticPairing E₁ E₂ β u_h (u - w_trial) :=
      (congrArg₂ Sub.sub
        ((congrArg (nonlinearElasticPairing E₁ E₂ β u) hdecomp).trans
          ((nonlinearElasticPairing_add_right_of_linear_bound hMu _ _).trans
            (congrArg (nonlinearElasticPairing E₁ E₂ β u (u - w_trial) + ·) horth)))
        ((congrArg (nonlinearElasticPairing E₁ E₂ β u_h) hdecomp).trans
          (nonlinearElasticPairing_add_right_of_linear_bound hMuh _ _))).trans
        (add_sub_add_right_cancel _ _ _)
    have hmon_err : α * ‖u - u_h‖ ^ 2 ≤
        nonlinearElasticPairing E₁ E₂ β u (u - w_trial) -
          nonlinearElasticPairing E₁ E₂ β u_h (u - w_trial) :=
      (hmon u u_h hmem_err hreg_u_uh).trans_eq hpair_diff
    have hsub_le : nonlinearElasticPairing E₁ E₂ β u (u - w_trial) -
        nonlinearElasticPairing E₁ E₂ β u_h (u - w_trial) ≤
        L * ‖u - u_h‖ * ‖u - w_trial‖ :=
      (le_abs_self _).trans (hlip u u_h (u - w_trial) hreg_u_uh)
    exact cea_quad_div_le hα (norm_pos_iff.mpr (sub_ne_zero.mpr heq))
      (hmon_err.trans hsub_le)

end GalerkinWeakForm

section AbstractSubspaceVI

private lemma isClosed_span_singleton {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {P : Submodule ℝ M} (φ : P) : IsClosed (Submodule.span ℝ ({φ} : Set P) : Set P) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ ({φ} : Set P)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton φ)
  exact Submodule.isClosed_of_finiteDimensional (Submodule.span ℝ ({φ} : Set P))

private lemma span_singleton_ne_bot_of_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {P : Submodule ℝ M} {φ : P} (hφ : φ ≠ 0) : Submodule.span ℝ ({φ} : Set P) ≠ ⊥ := by
  intro hbot
  have hmem : φ ∈ Submodule.span ℝ ({φ} : Set P) := Submodule.mem_span_singleton_self φ
  rw [hbot, Submodule.mem_bot] at hmem
  exact hφ hmem

private lemma submodule_eq_zero_of_norm_eq_zero {M : Type*} [NormedAddCommGroup M] [Module ℝ M]
    {P : Submodule ℝ M} {φ : P} (hn : ‖φ‖ = 0) : φ = 0 :=
  norm_eq_zero.mp hn

private lemma existsUnique_subspace_zero_of_stronglyMonotone {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {P : Submodule ℝ M} [CompleteSpace P]
    {K_ell : Set P} {S : Submodule ℝ P} (hS_closed : IsClosed (S : Set P))
    {A : P → P} {α L R M₀ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hR : 0 < R) (hM₀ : M₀ < α * R)
    (hball_sub : (S : Set P) ∩ Metric.closedBall (0 : P) R ⊆ K_ell)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn K_ell α A)
    (hlip : ∀ w₁ ∈ K_ell, ∀ w₂ ∈ K_ell, ‖A w₁ - A w₂‖ ≤ L * ‖w₁ - w₂‖)
    (hA0 : ∀ v ∈ S, |⟪A 0, v⟫_ℝ| ≤ M₀ * ‖v‖) :
    ∃ w ∈ S,
      w ∈ K_ell ∧
      ‖w‖ < R ∧
      (∀ v ∈ S, ⟪A w, v⟫_ℝ = 0) ∧
      (∀ w' ∈ S, w' ∈ K_ell → (∀ v ∈ S, ⟪A w', v⟫_ℝ = 0) → w' = w) := by
  let K_ball : Set P := (S : Set P) ∩ Metric.closedBall (0 : P) R
  have h0_ball : (0 : P) ∈ K_ball := ⟨S.zero_mem, Metric.mem_closedBall_self hR.le⟩
  have hK_comp : IsComplete K_ball :=
    (hS_closed.inter Metric.isClosed_closedBall).isComplete
  have hK_conv : Convex ℝ K_ball := S.convex.inter (convex_closedBall (0 : P) R)
  have _ := hL
  obtain ⟨w, hvi, _⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      ⟨0, h0_ball⟩ hK_comp hK_conv hα (le_max_left α L)
      (fun w₁ hw₁ w₂ hw₂ ↦ hstrong w₁ (hball_sub hw₁) w₂ (hball_sub hw₂))
      (fun w₁ hw₁ w₂ hw₂ ↦
        (hlip w₁ (hball_sub hw₁) w₂ (hball_sub hw₂)).trans
          (mul_le_mul_of_nonneg_right (le_max_right α L) (norm_nonneg _)))
  have hw_S : w ∈ S := hvi.1.1
  have hw_ell : w ∈ K_ell := hball_sub hvi.1
  have htest := hvi.2 0 h0_ball
  rw [zero_sub, inner_neg_right, neg_nonneg] at htest
  have hmon := hstrong w hw_ell 0 (hball_sub h0_ball)
  rw [sub_zero, inner_sub_left] at hmon
  have hquad : α * ‖w‖ ^ 2 ≤ M₀ * ‖w‖ := by
    calc α * ‖w‖ ^ 2 ≤ ⟪A w, w⟫_ℝ - ⟪A 0, w⟫_ℝ := hmon
      _ ≤ 0 - ⟪A 0, w⟫_ℝ := sub_le_sub_right htest _
      _ ≤ |⟪A 0, w⟫_ℝ| := by rw [zero_sub]; exact neg_le_abs _
      _ ≤ M₀ * ‖w‖ := hA0 w hw_S
  have hnorm_lt : ‖w‖ < R := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]; exact hR
    · set nw : ℝ := ‖w‖
      have hlin : α * nw ≤ M₀ := by nlinarith
      exact (mul_lt_mul_iff_of_pos_left hα).mp (lt_of_le_of_lt hlin hM₀)
  have hw_open : w ∈ Metric.ball (0 : P) R := by rwa [Metric.mem_ball, dist_zero_right]
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw_open)
  have hr_cl : Metric.ball w r ⊆ Metric.closedBall (0 : P) R :=
    hr_sub.trans Metric.ball_subset_closedBall
  have hw_zero : ∀ v ∈ S, ⟪A w, v⟫_ℝ = 0 := fun v hv_S ↦ by
    by_cases hv0 : v = 0
    · rw [hv0, inner_zero_right]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr (by positivity)
      have hp_ball : w + t • v ∈ Metric.closedBall (0 : P) R := hr_cl <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; field_simp [hv_pos.ne']; linarith
      have hm_ball : w - t • v ∈ Metric.closedBall (0 : P) R := hr_cl <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; field_simp [hv_pos.ne']; linarith
      have hp : w + t • v ∈ K_ball := ⟨S.add_mem hw_S (S.smul_mem t hv_S), hp_ball⟩
      have hm : w - t • v ∈ K_ball := ⟨S.sub_mem hw_S (S.smul_mem t hv_S), hm_ball⟩
      have h1 : 0 ≤ ⟪A w, v⟫_ℝ := by
        have h := hvi.2 (w + t • v) hp
        rw [add_sub_cancel_left, real_inner_smul_right] at h
        exact (mul_nonneg_iff_of_pos_left ht_pos).mp h
      have h2 : ⟪A w, v⟫_ℝ ≤ 0 := by
        have h := hvi.2 (w - t • v) hm
        rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, neg_nonneg] at h
        exact nonpos_of_mul_nonpos_right h ht_pos
      exact le_antisymm h2 h1
  refine ⟨w, hw_S, hw_ell, hnorm_lt, hw_zero, fun w' hw'_S hw'_ell hw'_zero ↦ ?_⟩
  let K_S : Set P := (S : Set P) ∩ K_ell
  have hstrong_KS : GameTheory.IsStronglyMonotoneOperatorOn K_S α A :=
    fun z₁ hz₁ z₂ hz₂ ↦ hstrong z₁ hz₁.2 z₂ hz₂.2
  have hvi₁ : GameTheory.IsVariationalInequalitySol K_S A w' :=
    ⟨⟨hw'_S, hw'_ell⟩, fun y hy ↦ by rw [hw'_zero (y - w') (S.sub_mem hy.1 hw'_S)]⟩
  have hvi₂ : GameTheory.IsVariationalInequalitySol K_S A w :=
    ⟨⟨hw_S, hw_ell⟩, fun y hy ↦ by rw [hw_zero (y - w) (S.sub_mem hy.1 hw_S)]⟩
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (hstrong_KS.isStrictlyMonotoneOperatorOn hα) hvi₁ hvi₂

end AbstractSubspaceVI

section SmallDataDiscreteWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma closedBall_inter_subset_ellipticAdmissibleSet (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (U_D : SobolevH1Vec Ω)
    (V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    {ξMin ξMax C_inv δ R : ℝ} (hCinv : 0 ≤ C_inv) (hCinvR : C_inv * R ≤ δ)
    (hInv : ∀ w ∈ V_h, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |sobolevDivL (w : SobolevH1Vec Ω) x| ≤ C_inv * ‖w‖)
    (hUD : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL U_D x ∈ Set.Icc (ξMin + δ) (ξMax - δ)) :
    (V_h : Set (MixedDirichletH1Vec hd hΩ ΓD)) ∩
        Metric.closedBall (0 : MixedDirichletH1Vec hd hΩ ΓD) R ⊆
      ellipticAdmissibleSet hd hΩ ΓD U_D ξMin ξMax :=
  fun w ⟨hw_V, hw_ball⟩ ↦ by
    have hnorm : ‖w‖ ≤ R := (dist_zero_right w).symm.trans_le (Metric.mem_closedBall.mp hw_ball)
    have hbd : C_inv * ‖w‖ ≤ δ := (mul_le_mul_of_nonneg_left hnorm hCinv).trans hCinvR
    rw [mem_ellipticAdmissibleSet_iff]
    filter_upwards [hUD, hInv w hw_V, sobolevDivL_add_ae U_D (w : SobolevH1Vec Ω)]
      with x hx0 hxw hadd
    rw [hadd]
    exact abs_le_mem_Icc hx0 (hxw.trans hbd)

/-- **Discrete small-data weak existence and uniqueness**: on any closed conforming subspace
`V_h ≤ MixedDirichletH1Vec hd hΩ ΓD` satisfying a discrete $L^\infty$–$H^1$ divergence inverse
bound `|div w| ≤ C_inv ‖w‖` a.e. (`w ∈ V_h`), whenever `div U_D ∈ [ξMin + δ, ξMax - δ]` a.e.
(`C_inv R ≤ δ`), there exists a positive residual threshold `ε_load > 0` such that whenever the
discrete residual at `U_D` is bounded by `ε_load` on `V_h`, Eq. (24) admits a unique discrete weak
solution `u_h` in the elliptic regime `[ξMin, ξMax]`, with `‖u_h - U_D‖ < R`. -/
theorem existsUnique_smallData_discreteWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (U_D : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (hV_closed : IsClosed (V_h : Set (MixedDirichletH1Vec hd hΩ ΓD)))
    {C_inv δ R : ℝ} (hCinv : 0 ≤ C_inv) (hR : 0 < R) (hCinvR : C_inv * R ≤ δ)
    (hInv : ∀ w ∈ V_h, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |sobolevDivL (w : SobolevH1Vec Ω) x| ≤ C_inv * ‖w‖)
    (hUD : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL U_D x ∈ Set.Icc (ξMin + δ) (ξMax - δ)) :
    ∃ ε_load : ℝ, 0 < ε_load ∧
      ((∀ v ∈ V_h, |discreteResidual hd hΩ ΓD E₁ E₂ β f G_N U_D v| ≤ ε_load * ‖v‖) →
        ∃ u_h : SobolevH1Vec Ω,
          IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h ∧
          ‖u_h - U_D‖ < R ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            sobolevDivL u_h x ∈ Set.Icc ξMin ξMax) ∧
          ∀ u_h' : SobolevH1Vec Ω,
            IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h' →
            (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
              sobolevDivL u_h' x ∈ Set.Icc ξMin ξMax) →
            u_h' = u_h) := by
  have hball_sub := closedBall_inter_subset_ellipticAdmissibleSet hd hΩ ΓD U_D V_h
    hCinv hCinvR hInv hUD
  obtain ⟨α, hα, hstrong⟩ := nonlinearElasticOp_stronglyMonotoneOn hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos hE₁ hDMin hcBulk hDen hEll U_D f G_N
  obtain ⟨L, hL_pos, hlip⟩ := nonlinearElasticOp_lipschitzOn hd hΩ ΓD hDMin hDen U_D f G_N
  let ε_load : ℝ := (α * R) / 2
  have hε_pos : 0 < ε_load := half_pos (mul_pos hα hR)
  have hε_lt : ε_load < α * R := half_lt_self (mul_pos hα hR)
  refine ⟨ε_load, hε_pos, fun hres0 ↦ ?_⟩
  have h0_ell : (0 : MixedDirichletH1Vec hd hΩ ΓD) ∈
      ellipticAdmissibleSet hd hΩ ΓD U_D ξMin ξMax :=
    hball_sub ⟨V_h.zero_mem, Metric.mem_closedBall_self hR.le⟩
  have hA0 : ∀ v ∈ V_h,
      |⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen 0, v⟫_ℝ| ≤
        ε_load * ‖v‖ := fun v hv ↦ by
    have heq : ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen 0, v⟫_ℝ =
        discreteResidual hd hΩ ΓD E₁ E₂ β f G_N U_D v :=
      (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen
        h0_ell v).trans
        ((sub_sub_congr_left
          (congrArg (fun z ↦ nonlinearElasticPairing E₁ E₂ β z (v : SobolevH1Vec Ω))
            (add_zero U_D))).trans
          ((sub_sub _ _ _).trans (discreteResidual_def hd hΩ ΓD E₁ E₂ β f G_N U_D v).symm))
    exact (congrArg abs heq).trans_le (hres0 v hv)
  obtain ⟨w, hw_V, hw_ell, hw_lt, hw_zero, hw_uniq⟩ :=
    existsUnique_subspace_zero_of_stronglyMonotone hV_closed hα hL_pos hR hε_lt
      hball_sub hstrong hlip hA0
  let u_h : SobolevH1Vec Ω := U_D + (w : SobolevH1Vec Ω)
  have huh_sol : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β f G_N V_h U_D u_h :=
    ⟨⟨⟨w, hw_V⟩, rfl⟩, fun v_h ↦
      (discreteResidual_def hd hΩ ΓD E₁ E₂ β f G_N u_h
        (v_h : MixedDirichletH1Vec hd hΩ ΓD)).trans
        ((sub_sub _ _ _).symm.trans
          ((inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen
            hw_ell (v_h : MixedDirichletH1Vec hd hΩ ΓD)).symm.trans
            (hw_zero (v_h : MixedDirichletH1Vec hd hΩ ΓD) v_h.property)))⟩
  have hnorm_lt : ‖u_h - U_D‖ < R :=
    ((congrArg Norm.norm (add_sub_cancel_left U_D (w : SobolevH1Vec Ω))).trans
      (Submodule.norm_coe w)).trans_lt hw_lt
  have huh_div : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u_h x ∈ Set.Icc ξMin ξMax :=
    (mem_ellipticAdmissibleSet_iff ..).mp hw_ell
  refine ⟨u_h, huh_sol, hnorm_lt, huh_div, fun u_h' hsol' hdiv' ↦ ?_⟩
  obtain ⟨⟨w_h', rfl⟩, hres'⟩ := hsol'
  have hw'_ell : (w_h' : MixedDirichletH1Vec hd hΩ ΓD) ∈
      ellipticAdmissibleSet hd hΩ ΓD U_D ξMin ξMax :=
    (mem_ellipticAdmissibleSet_iff ..).mpr hdiv'
  have hw'_zero : ∀ v ∈ V_h,
      ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen
          (w_h' : MixedDirichletH1Vec hd hΩ ΓD), v⟫_ℝ = 0 := fun v hv ↦
    (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β U_D f G_N ξMin ξMax DMin hDMin hDen
      hw'_ell v).trans
      ((sub_sub _ _ _).trans
        ((discreteResidual_def hd hΩ ΓD E₁ E₂ β f G_N _ v).symm.trans (hres' ⟨v, hv⟩)))
  have hw_eq := hw_uniq (w_h' : MixedDirichletH1Vec hd hΩ ΓD) w_h'.property hw'_ell hw'_zero
  exact congrArg (fun z : MixedDirichletH1Vec hd hΩ ΓD ↦ U_D + (z : SobolevH1Vec Ω)) hw_eq

/-- Every 1-dimensional conforming subspace `ℝ ∙ φ` generated by `φ ∈ MixedDirichletH1Vec hd hΩ ΓD`
with a.e. bounded divergence `|div φ| ≤ M_φ` (`0 ≤ M_φ`) is closed in `MixedDirichletH1Vec` and
satisfies the discrete $L^\infty$–$H^1$ divergence inverse inequality with `C_inv = M_φ / ‖φ‖`. -/
theorem discreteInverseBound_span_singleton (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (φ : MixedDirichletH1Vec hd hΩ ΓD) {M_φ : ℝ} (hM : 0 ≤ M_φ)
    (hdiv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |sobolevDivL (φ : SobolevH1Vec Ω) x| ≤ M_φ) :
    IsClosed
        ((Submodule.span ℝ ({φ} : Set (MixedDirichletH1Vec hd hΩ ΓD)) :
          Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)) : Set (MixedDirichletH1Vec hd hΩ ΓD)) ∧
      0 ≤ M_φ / ‖φ‖ ∧
      ∀ w ∈ Submodule.span ℝ ({φ} : Set (MixedDirichletH1Vec hd hΩ ΓD)),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          |sobolevDivL (w : SobolevH1Vec Ω) x| ≤ (M_φ / ‖φ‖) * ‖w‖ := by
  refine ⟨isClosed_span_singleton φ, div_nonneg hM (norm_nonneg φ), fun w hw ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
  have hdiv_eq : sobolevDivL (w : SobolevH1Vec Ω) = c • sobolevDivL (φ : SobolevH1Vec Ω) :=
    (congrArg sobolevDivL (congrArg Subtype.val hc.symm)).trans
      (map_smul sobolevDivL c (φ : SobolevH1Vec Ω))
  have hg0 : ‖φ‖ = 0 → sobolevDivL (φ : SobolevH1Vec Ω) = 0 := fun hn0 ↦
    (congrArg (fun z : MixedDirichletH1Vec hd hΩ ΓD ↦ sobolevDivL (z : SobolevH1Vec Ω))
      (submodule_eq_zero_of_norm_eq_zero hn0)).trans (map_zero (sobolevDivL (Ω := Ω)))
  have hnorm_w : ‖w‖ = |c| * ‖φ‖ :=
    (congrArg Norm.norm hc.symm).trans
      ((norm_smul c φ).trans (congrArg (· * ‖φ‖) (Real.norm_eq_abs c)))
  exact abs_lp_ae_le_div_norm hM (norm_nonneg φ) (norm_nonneg w) hdiv_eq hg0 hnorm_w hdiv

private lemma hasFDerivAt_norm_sq_sub_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ - 1)
      (innerSL ℝ ((2 : ℝ) • x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hid : (⟪x + h, x + h⟫_ℝ - 1) - (⟪x, x⟫_ℝ - 1) - innerSL ℝ ((2 : ℝ) • x) h = ‖h‖ ^ 2 := by
    rw [inner_add_left, inner_add_right x, inner_add_right h, real_inner_comm x h,
      innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq h]
    ring
  rw [hid, Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma memLp_bubble_val :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ - 1) 2 (volume.restrict U) := by
  intro U
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound
    ((continuous_id.inner continuous_id).sub continuous_const).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  rw [mem_ball_zero_iff] at hx
  rw [Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_le]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  exact ⟨by linarith [sq_nonneg ‖x‖], by linarith⟩

private lemma memLp_bubble_grad :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) 2 (volume.restrict U) := by
  intro U
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)).smul continuous_id
  refine MemLp.of_bound hcont.aestronglyMeasurable 2 ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  rw [mem_ball_zero_iff] at hx
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- Quadratic radial bubble `x ↦ ‖x‖² - 1` in `W^{1,2}(B(0, 1))` on `ℝ²`, vanishing on
`∂B(0, 1)`. -/
def unitDiskBubbleW1p :
    W1p volume (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))) 2 :=
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  W1p.mk (memLp_bubble_val.toLp _) (memLp_bubble_grad.toLp _) <| by
    have hdiff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ - 1) x :=
      fun x _ ↦ (hasFDerivAt_norm_sq_sub_one x).differentiableAt
    have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ - 1) =
        fun x ↦ innerSL ℝ ((2 : ℝ) • x) :=
      funext fun x ↦ (hasFDerivAt_norm_sq_sub_one x).fderiv
    have hcont_grad : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)).smul continuous_id
    have hloc : LocallyIntegrableOn
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫_ℝ - 1)) (U : Set _) volume := by
      rw [hfderiv]
      exact ((innerSL ℝ).continuous.comp hcont_grad).locallyIntegrable.locallyIntegrableOn _
    refine ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := U) hloc hdiff).congr_ae
      memLp_bubble_val.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [memLp_bubble_grad.coeFn_toLp] with x hx
    rw [hfderiv, hx]

theorem unitDiskBubbleW1p_mem_w1p0 :
    unitDiskBubbleW1p ∈ w1p0Submodule volume
      (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin 2))) 2 := by
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let hLip : IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one zero_lt_one
      0).isBoundedLipschitzDomain
  rw [mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by decide) hLip]
  have hval : W1p.value unitDiskBubbleW1p =ᵐ[volume.restrict (U : Set _)]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ - 1 := by
    rw [unitDiskBubbleW1p, W1p.value_mk]; exact memLp_bubble_val.coeFn_toLp
  have hcont_f : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ - 1)
      (closure (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ((continuous_id.inner continuous_id).sub continuous_const).continuousOn
  have htr := frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hLip hcont_f hval
  refine Lp.eq_zero_iff_ae_eq_zero.mpr (htr.trans ?_)
  rw [euclideanSurfaceMeasure_def]
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  rw [show (U : Set (EuclideanSpace ℝ (Fin 2))) = ball 0 1 from rfl,
    frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  simp only [Pi.zero_apply, real_inner_self_eq_norm_sq, hx]
  norm_num

theorem unitDiskBubbleW1p_ne_zero : unitDiskBubbleW1p ≠ 0 := by
  intro h0
  have hval0 : W1p.value unitDiskBubbleW1p = 0 :=
    (W1p.valueL_apply unitDiskBubbleW1p).symm.trans
      ((congrArg W1p.valueL h0).trans (map_zero W1p.valueL))
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, x⟫_ℝ - 1) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] 0 := by
    have hv : W1p.value unitDiskBubbleW1p =ᵐ[volume.restrict (ball 0 1)]
        fun x ↦ ⟪x, x⟫_ℝ - 1 := by
      rw [unitDiskBubbleW1p, W1p.value_mk]; exact memLp_bubble_val.coeFn_toLp
    exact hv.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hval0)
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, x⟫_ℝ - 1 ≠ 0} ∩ ball 0 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    refine ⟨?_, mem_ball_zero_iff.mpr (by linarith)⟩
    rw [Set.mem_ofPred, real_inner_self_eq_norm_sq]
    have hsq : ‖x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg x]
    linarith
  have hnull : volume ({x : EuclideanSpace ℝ (Fin 2) | ⟪x, x⟫_ℝ - 1 ≠ 0} ∩ ball 0 1) = 0 := by
    rw [← Measure.restrict_apply' isOpen_ball.measurableSet]
    exact ae_iff.mp hae
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    (measure_mono_null hsub hnull)

/-- The 2D open unit disk `B(0, 1) ⊆ ℝ²`. -/
abbrev planarUnitDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball 0 1, isOpen_ball⟩

/-- Full Dirichlet boundary `∂B(0, 1)` of `planarUnitDisk`. -/
abbrev planarUnitCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  frontier (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2)))

/-- Bounded Lipschitz regularity of the 2D open unit disk `planarUnitDisk`. -/
theorem planarUnitDisk_isBoundedLipschitzDomain :
    IsBoundedLipschitzDomain (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one zero_lt_one
    0).isBoundedLipschitzDomain

/-- Nonzero conforming quadratic bubble displacement field `(‖x‖² - 1, 0)` in
`MixedDirichletH1Vec` on `B(0, 1) ⊆ ℝ²` with `Γ_D = ∂B(0, 1)`. -/
def unitDiskBubbleField :
    MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
      planarUnitCircle :=
  let u0 : SobolevH10Vec planarUnitDisk :=
    WithLp.toLp 2 ![⟨unitDiskBubbleW1p, unitDiskBubbleW1p_mem_w1p0⟩, 0]
  ⟨sobolevH10VecInclL u0,
    sobolevH10VecInclL_mem_mixedDirichletSubmodule Nat.zero_lt_two
      planarUnitDisk_isBoundedLipschitzDomain planarUnitCircle u0⟩

theorem unitDiskBubbleField_ne_zero : unitDiskBubbleField ≠ 0 := by
  intro h0
  have hval : (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) 0 =
      ((0 : MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle) :
        SobolevH1Vec planarUnitDisk) 0 :=
    congrArg (fun v : MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
      planarUnitCircle ↦ (v : SobolevH1Vec planarUnitDisk) 0) h0
  have hleft : (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) 0 = unitDiskBubbleW1p := by
    unfold unitDiskBubbleField
    exact sobolevH10VecInclL_apply _ 0
  have hright : ((0 : MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
      planarUnitCircle) :
      SobolevH1Vec planarUnitDisk) 0 = 0 := rfl
  exact unitDiskBubbleW1p_ne_zero (hleft.symm.trans (hval.trans hright))

theorem abs_sobolevDivL_unitDiskBubbleField_le :
    ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
      |sobolevDivL (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) x| ≤ 2 := by
  have hdiv : sobolevDivL (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) =
      w1pPartialDerivL 0 unitDiskBubbleW1p := by
    rw [sobolevDivL_apply, Fin.sum_univ_two]
    have h0 : (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) 0 = unitDiskBubbleW1p := by
      unfold unitDiskBubbleField
      exact sobolevH10VecInclL_apply _ 0
    have h1 : (unitDiskBubbleField : SobolevH1Vec planarUnitDisk) 1 = 0 := by
      unfold unitDiskBubbleField
      exact sobolevH10VecInclL_apply _ 1
    rw [h0, h1, map_zero, add_zero]
  rw [hdiv]
  have hgrad : W1p.gradient unitDiskBubbleW1p =ᵐ[volume.restrict (planarUnitDisk : Set _)]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • x := by
    rw [unitDiskBubbleW1p, W1p.gradient_mk]; exact memLp_bubble_grad.coeFn_toLp
  have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  filter_upwards [w1pPartialDerivL_apply_ae 0 unitDiskBubbleW1p, hgrad,
    ae_restrict_mem isOpen_ball.measurableSet] with x hpd hg hx
  change x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 at hx
  rw [mem_ball_zero_iff] at hx
  rw [hpd, hg]
  calc |⟪(2 : ℝ) • x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ|
      ≤ ‖(2 : ℝ) • x‖ * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    _ ≤ 2 * 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnorm_e0]
        linarith
    _ = 2 := mul_one 2

private lemma nonlinearElasticPairing_zero_left (E₁ E₂ β : ℝ) (v : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ β (0 : SobolevH1Vec Ω) v = 0 := by
  have hpt : ∀ x, sobolevDivL (0 : SobolevH1Vec Ω) x =
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x :=
    fun x ↦ congrArg (fun g ↦ g x) (map_zero (sobolevDivL (Ω := Ω)))
  have h0s : scalarVolumetricStress E₁ E₂ (d : ℝ) β 0 = 0 := by
    rw [scalarVolumetricStress_def]; ring
  have hae : (fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL (0 : SobolevH1Vec Ω) x) *
      sobolevDivL v x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    rw [hpt x, hx, Pi.zero_apply, h0s, zero_mul]
  have hint : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL (0 : SobolevH1Vec Ω) x) *
        sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_zero _ _ _).congr hae.symm
  have hstr : (1 / E₁) * ⟪sobolevSymmStrainL (0 : SobolevH1Vec Ω), sobolevSymmStrainL v⟫_ℝ = 0 :=
    (congrArg ((1 / E₁) * ·)
      ((congrArg (⟪·, sobolevSymmStrainL v⟫_ℝ) (map_zero (sobolevSymmStrainL (Ω := Ω)))).trans
        (inner_zero_left _))).trans
      (mul_zero (1 / E₁))
  have hvol : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL (0 : SobolevH1Vec Ω) x) *
        sobolevDivL v x = 0 :=
    (integral_congr_ae hae).trans (integral_zero (EuclideanSpace ℝ (Fin d)) ℝ)
  exact (nonlinearElasticPairing_eq_inner_add_integral hint).trans
    ((congrArg₂ HAdd.hAdd hstr hvol).trans (add_zero 0))

private lemma discreteResidual_zero_all (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ)
    (v : MixedDirichletH1Vec hd hΩ ΓD) :
    discreteResidual hd hΩ ΓD E₁ E₂ β 0 0 0 v = 0 := by
  have hrhs : ⟪(0 : PiLp 2 fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
      (0 : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) v = 0 :=
    (congrArg₂ HAdd.hAdd (inner_zero_left _) (zero_apply v)).trans (add_zero 0)
  exact (discreteResidual_def hd hΩ ΓD E₁ E₂ β 0 0 0 v).trans
    ((congrArg₂ Sub.sub (nonlinearElasticPairing_zero_left E₁ E₂ β (v : SobolevH1Vec Ω)) hrhs).trans
      (sub_self 0))

private lemma zero_mem_ellipticAdmissibleSet_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ) :
    (0 : MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD 0 (-δ) δ := by
  rw [mem_ellipticAdmissibleSet_iff]
  have h0 : (0 : SobolevH1Vec Ω) + ((0 : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) = 0 :=
    add_zero 0
  have hpt : ∀ x,
      sobolevDivL ((0 : SobolevH1Vec Ω) +
        ((0 : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) x =
        (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) x :=
    fun x ↦ congrArg (fun g ↦ g x)
      ((congrArg sobolevDivL h0).trans (map_zero (sobolevDivL (Ω := Ω))))
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    with x hx
  rw [hpt x, hx, Pi.zero_apply]
  exact ⟨neg_nonpos.mpr hδ.le, hδ.le⟩

private lemma existsUnique_zeroLoad_discreteWeakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β DMin cBulk δ : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hδ : 0 < δ)
    (hDen : ∀ t ∈ Set.Icc (-δ) δ, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc (-δ) δ,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (V_h : Submodule ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃ u_h : SobolevH1Vec Ω,
      IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β 0 0 V_h 0 u_h ∧
      (∀ u_h' : SobolevH1Vec Ω,
        IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β 0 0 V_h 0 u_h' →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevDivL u_h' x ∈ Set.Icc (-δ) δ) →
        u_h' = u_h) := by
  have hsol0 : IsDiscreteWeakSolution hd hΩ ΓD E₁ E₂ β 0 0 V_h 0 0 :=
    ⟨⟨0, (add_zero (0 : SobolevH1Vec Ω)).symm⟩, fun v_h ↦
      discreteResidual_zero_all hd hΩ ΓD E₁ E₂ β (v_h : MixedDirichletH1Vec hd hΩ ΓD)⟩
  refine ⟨0, hsol0, fun u_h' hsol' hdiv' ↦ ?_⟩
  obtain ⟨⟨w_h', rfl⟩, hres'⟩ := hsol'
  let w' : MixedDirichletH1Vec hd hΩ ΓD := (w_h' : MixedDirichletH1Vec hd hΩ ΓD)
  have hw'_ell : w' ∈ ellipticAdmissibleSet hd hΩ ΓD 0 (-δ) δ :=
    (mem_ellipticAdmissibleSet_iff ..).mpr hdiv'
  have h0_ell := zero_mem_ellipticAdmissibleSet_symm hd hΩ ΓD hδ
  have hstrict := nonlinearElasticOp_strictlyMonotoneOn hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
    hE₁ hDMin hcBulk hDen hEll 0 0 0
  by_contra hne
  have hw_ne : w' ≠ 0 := fun hw0 ↦
    hne ((congrArg (fun z : MixedDirichletH1Vec hd hΩ ΓD ↦
      (0 : SobolevH1Vec Ω) + (z : SobolevH1Vec Ω)) hw0).trans (add_zero 0))
  have hpos := hstrict w' hw'_ell 0 h0_ell hw_ne
  have hi1 : ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen w', w'⟫_ℝ = 0 :=
    (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen hw'_ell w').trans
      ((sub_sub _ _ _).trans
        ((discreteResidual_def hd hΩ ΓD E₁ E₂ β 0 0
          ((0 : SobolevH1Vec Ω) + (w' : SobolevH1Vec Ω)) w').symm.trans (hres' w_h')))
  have hi0 : ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen 0, w'⟫_ℝ = 0 :=
    (inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen h0_ell w').trans
      ((sub_sub_congr_left
        (congrArg (fun z ↦ nonlinearElasticPairing E₁ E₂ β z (w' : SobolevH1Vec Ω))
          (add_zero (0 : SobolevH1Vec Ω)))).trans
        ((sub_sub _ _ _).trans
          ((discreteResidual_def hd hΩ ΓD E₁ E₂ β 0 0 0 w').symm.trans
            (discreteResidual_zero_all hd hΩ ΓD E₁ E₂ β w'))))
  have hsub0 : ⟪nonlinearElasticOp hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen w' -
      nonlinearElasticOp hd hΩ ΓD E₁ E₂ β 0 0 0 (-δ) δ DMin hDMin hDen 0, w' - 0⟫_ℝ = 0 :=
    (congrArg (⟪_, ·⟫_ℝ) (sub_zero w')).trans
      ((inner_sub_left _ _ _).trans ((congrArg₂ Sub.sub hi1 hi0).trans (sub_self 0)))
  exact lt_irrefl (0 : ℝ) (hpos.trans_eq hsub0)

/-- 1-dimensional conforming radial bubble trial space `ℝ ∙ unitDiskBubbleField` on `B(0, 1)`. -/
def planarUnitBubbleSpace :
    Submodule ℝ
      (MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle) :=
  Submodule.span ℝ
    ({unitDiskBubbleField} :
      Set (MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle))

theorem unitDiskBubbleField_mem_planarUnitBubbleSpace :
    unitDiskBubbleField ∈ planarUnitBubbleSpace :=
  Submodule.mem_span_singleton_self unitDiskBubbleField

private lemma planarUnitBubbleSpace_ne_bot : planarUnitBubbleSpace ≠ ⊥ :=
  span_singleton_ne_bot_of_ne_zero
    (P := mixedDirichletSubmodule Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
      planarUnitCircle)
    unitDiskBubbleField_ne_zero

private lemma planarUnitBubbleSpace_closed_and_inv :
    IsClosed (planarUnitBubbleSpace : Set
      (MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle)) ∧
      (∀ w ∈ planarUnitBubbleSpace,
        ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          |sobolevDivL (w : SobolevH1Vec planarUnitDisk) x| ≤
            (2 / ‖unitDiskBubbleField‖) * ‖w‖) := by
  have h := discreteInverseBound_span_singleton (d := 2) (Ω := planarUnitDisk)
    Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain planarUnitCircle unitDiskBubbleField
    (by norm_num : (0 : ℝ) ≤ 2) abs_sobolevDivL_unitDiskBubbleField_le
  exact ⟨h.1, h.2.2⟩

private lemma planarUnitBubbleSpace_existsUnique_zeroLoad :
    ∃ u_h : SobolevH1Vec planarUnitDisk,
      IsDiscreteWeakSolution Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
        planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 0 planarUnitBubbleSpace 0 u_h ∧
      (∀ u_h' : SobolevH1Vec planarUnitDisk,
        IsDiscreteWeakSolution Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
          planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 0 planarUnitBubbleSpace 0 u_h' →
        (∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          sobolevDivL u_h' x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
        u_h' = u_h) := by
  obtain ⟨_, hbounds, _, _⟩ := planarDiskWellPosedness_witness
  have hDen1 : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (1 / 2 : ℝ) ≤ constitutiveDenom (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1) t :=
    fun t ht ↦ by rw [Nat.cast_ofNat]; exact (hbounds t ht).1
  have hEll1 : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (59 / 80 : ℝ) ≤ 1 / (5 / 4 : ℝ) +
        ((2 : ℕ) : ℝ) * scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1) t :=
    fun t ht ↦ by rw [Nat.cast_ofNat]; exact (hbounds t ht).2
  have hconn : IsConnected (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  have hΓD_pos : 0 <
      euclideanSurfaceMeasure (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))) planarUnitCircle :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      planarUnitDisk_isBoundedLipschitzDomain ⟨0, mem_ball_self zero_lt_one⟩
  exact existsUnique_zeroLoad_discreteWeakSolution (d := 2) (Ω := planarUnitDisk)
    Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain hconn isClosed_frontier.measurableSet
    Subset.rfl hΓD_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) hDen1 hEll1 planarUnitBubbleSpace

/-- **Concrete 2D nontrivial conforming Galerkin non-vacuity witness**: on `B(0, 1) ⊆ ℝ²` with
`Γ_D = ∂B(0, 1)` and `E₁ = 5/4, E₂ = -1/4, β = -1, [ξMin, ξMax] = [-1/2, 1/2]`, the 1-dimensional
conforming bubble subspace `planarUnitBubbleSpace` (`≠ ⊥`) is closed, satisfies the discrete
$L^\infty$–$H^1$ divergence inverse bound, and admits a unique discrete weak solution in
`[-1/2, 1/2]` at homogeneous external load. -/
theorem planarDiskDiscreteGalerkin_witness :
    planarUnitBubbleSpace ≠ ⊥ ∧
      IsClosed (planarUnitBubbleSpace : Set
        (MixedDirichletH1Vec Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
          planarUnitCircle)) ∧
      (∀ w ∈ planarUnitBubbleSpace,
        ∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
          |sobolevDivL (w : SobolevH1Vec planarUnitDisk) x| ≤
            (2 / ‖unitDiskBubbleField‖) * ‖w‖) ∧
      ∃ u_h : SobolevH1Vec planarUnitDisk,
        IsDiscreteWeakSolution Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
          planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 0 planarUnitBubbleSpace 0 u_h ∧
        (∀ u_h' : SobolevH1Vec planarUnitDisk,
          IsDiscreteWeakSolution Nat.zero_lt_two planarUnitDisk_isBoundedLipschitzDomain
            planarUnitCircle (5 / 4) (-(1 / 4)) (-1) 0 0 planarUnitBubbleSpace 0 u_h' →
          (∀ᵐ x ∂volume.restrict (planarUnitDisk : Set (EuclideanSpace ℝ (Fin 2))),
            sobolevDivL u_h' x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
          u_h' = u_h) :=
  ⟨planarUnitBubbleSpace_ne_bot, planarUnitBubbleSpace_closed_and_inv.1,
    planarUnitBubbleSpace_closed_and_inv.2, planarUnitBubbleSpace_existsUnique_zeroLoad⟩

end SmallDataDiscreteWellPosedness

end Papers.arxiv_2512_21443
