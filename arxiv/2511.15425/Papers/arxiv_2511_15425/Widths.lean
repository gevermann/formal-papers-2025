module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2511_15425.Quadrature

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Metrizable.Basic

/-!
# Tchakaloff Quadrature and Kolmogorov Widths

Formalization of Tchakaloff quadrature widths, uniform and Hilbert-space Kolmogorov width bounds,
ellipsoid classes with null distortions, separable vs. non-separable reproducing kernel Hilbert
spaces, and Monte Carlo quadrature rates in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.tchakaloffWidth`, `ennrealTchakaloffWidth`,
  `tchakaloffWidth_eq_ciInf_sSup`, `boundedMeasurableSubspace`: Tchakaloff quadrature widths and
  the space `B_μ(Ω; ℝ)` of bounded measurable functions.
* `Papers.arxiv_2511_15425.tchakaloffWidth_succ_le_two_mul_kolmogorovWidth`,
  `ennrealTchakaloffWidth_succ_le`: uniform Kolmogorov width bounds for `κ^+_{n+1}(F; μ)`.
* `Papers.arxiv_2511_15425.ellipsoidCore`, `ellipsoidDistortedClass`,
  `separable_rkhs_ker_ae_zero_null`, `tchakaloffWidth_ellipsoidDistortedClass_le`,
  `kolmogorovWidth_ellipsoid_l2_eq`: Hilbert-space ellipsoids with null distortions, separable RKHS
  kernel-nullity remark, `L²` Kolmogorov widths `d_n(F)_{L_2(μ)} = σ_n`, and `κ^+_{n+1}` decay.
* `Papers.arxiv_2511_15425.NonSepRKHS`, `instRKHSNonSepRKHS`, `not_separableSpace_nonSepRKHS`,
  `no_exact_quadrature_nonSepRKHS_closedBall`: non-separable RKHS counterexample on `[0, 1]`.
* `Papers.arxiv_2511_15425.rkhsMeanEmbedding`, `integral_norm_quadratureErrorCLM_sq_uniform`,
  `integral_norm_quadratureErrorCLM_le`, `tchakaloffWidth_rkhs_closedBall_le`,
  `exists_pos_const_tchakaloffWidth_rkhs_le`: Monte Carlo `O(n^{-1/2})` quadrature width bound
  for general finite-trace RKHS.

## Source correspondence

* `arXiv:2511.15425v1`, Section 4 (`eqdef:kappa_numbers`, `eqdef:Kolmo_infty`, `prop:Kolmogorov`):
  `tchakaloffWidth`, `ennrealTchakaloffWidth`, `boundedMeasurableSubspace`,
  `tchakaloffWidth_succ_le_two_mul_kolmogorovWidth`, `ennrealTchakaloffWidth_succ_le`.
* `arXiv:2511.15425v1`, Section 4 (`eqdef:subclass_F`, `eq:trace` remark, `prop:Kolmogorov_2`,
  `eqdef:Kolmo_two` remark): `ellipsoidCore`, `ellipsoidDistortedClass`,
  `separable_rkhs_ker_ae_zero_null`, `tchakaloffWidth_ellipsoidDistortedClass_le`,
  `kolmogorovWidth_ellipsoid_l2_eq`.
* `arXiv:2511.15425v1`, Section 4 (`ex:non-separable_RKHS`, `def:inn_product_1`): `NonSepRKHS`,
  `instRKHSNonSepRKHS`, `not_separableSpace_nonSepRKHS`,
  `no_exact_quadrature_nonSepRKHS_closedBall`.
* `arXiv:2511.15425v1`, Section 4 (final theorem and expectation bound on finite-trace RKHS):
  `measurable_of_rkhs`, `rkhsMeanEmbedding`, `integral_norm_quadratureErrorCLM_sq_uniform`,
  `integral_norm_quadratureErrorCLM_le`, `tchakaloffWidth_rkhs_closedBall_le`,
  `exists_pos_const_tchakaloffWidth_rkhs_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function InnerProductSpace

universe u

/-! ### 1. Tchakaloff Quadrature Widths and Bounded Measurable Functions -/

section TchakaloffWidthAndBoundedMeasurable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `n`-th **Tchakaloff quadrature width** of `F : Set (Ω → ℝ)` with respect to `μ`. -/
noncomputable def tchakaloffWidth (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ (x : Fin n → Ω) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧
    ∀ f ∈ F, |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| ≤ r}
/-- Definitional formula for `tchakaloffWidth`. -/
theorem tchakaloffWidth_def (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) : tchakaloffWidth μ F n =
    sInf {r : ℝ | 0 ≤ r ∧ ∃ (x : Fin n → Ω) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧
      ∀ f ∈ F, |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| ≤ r} := by rw [tchakaloffWidth]
/-- Extended-nonnegative-real **Tchakaloff quadrature width** on arbitrary classes `F`. -/
noncomputable def ennrealTchakaloffWidth (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (x : Fin n → Ω) (w : Fin n → ℝ) (_ : ∀ j, 0 ≤ w j),
    ⨆ f ∈ F, ENNReal.ofReal |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)|
/-- Definitional formula for `ennrealTchakaloffWidth`. -/
theorem ennrealTchakaloffWidth_def (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) :
    ennrealTchakaloffWidth μ F n = ⨅ (x : Fin n → Ω) (w : Fin n → ℝ) (_ : ∀ j, 0 ≤ w j),
      ⨆ f ∈ F, ENNReal.ofReal |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| := by
  rw [ennrealTchakaloffWidth]
private lemma bddBelow_tchakaloffWidthSet (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ (x : Fin n → Ω) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧
      ∀ f ∈ F, |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| ≤ r} := ⟨0, fun _ hr ↦ hr.1⟩
/-- The Tchakaloff quadrature width is always nonnegative. -/
theorem tchakaloffWidth_nonneg (μ : Measure Ω) (F : Set (Ω → ℝ)) (n : ℕ) :
    0 ≤ tchakaloffWidth μ F n := Real.sInf_nonneg fun _ hr ↦ hr.1
/-- Any nonnegative `n`-node quadrature rule with error `≤ r` bounds `tchakaloffWidth ≤ r`. -/
theorem tchakaloffWidth_le_of_quadrature {μ : Measure Ω} {F : Set (Ω → ℝ)} {n : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (x : Fin n → Ω) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ f ∈ F, |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| ≤ r) :
    tchakaloffWidth μ F n ≤ r := csInf_le (bddBelow_tchakaloffWidthSet μ F n) ⟨hr, x, w, hw, h⟩
/-- Any nonnegative `n`-node quadrature rule bounds `ennrealTchakaloffWidth` by its `⨆` error. -/
theorem ennrealTchakaloffWidth_le_of_quadrature {μ : Measure Ω} {F : Set (Ω → ℝ)} {n : ℕ}
    (x : Fin n → Ω) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) : ennrealTchakaloffWidth μ F n ≤
      ⨆ f ∈ F, ENNReal.ofReal |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| :=
  iInf_le_of_le x (iInf_le_of_le w (iInf_le _ hw))

/-- Equivalence of `tchakaloffWidth` with the `inf`-`sup` formula under nonemptiness and
boundedness of rule errors. -/
theorem tchakaloffWidth_eq_ciInf_sSup (μ : Measure Ω) {F : Set (Ω → ℝ)} {n : ℕ}
    (hFn : Nonempty (Fin n → Ω)) (hF : F.Nonempty)
    (hbdd : ∀ (x : Fin n → Ω) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) →
      BddAbove ((fun f ↦ |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)|) '' F)) :
    tchakaloffWidth μ F n = ⨅ p : {xw : (Fin n → Ω) × (Fin n → ℝ) // ∀ j, 0 ≤ xw.2 j},
      sSup ((fun f ↦ |∫ ω, f ω ∂μ - ∑ j : Fin n, p.1.2 j * f (p.1.1 j)|) '' F) := by
  obtain ⟨x₀⟩ := hFn
  have : Nonempty {xw : (Fin n → Ω) × (Fin n → ℝ) // ∀ j, 0 ≤ xw.2 j} := ⟨⟨(x₀, 0), fun _ ↦ le_rfl⟩⟩
  have hS_ne : {r : ℝ | 0 ≤ r ∧ ∃ (x : Fin n → Ω) (w : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧
      ∀ f ∈ F, |∫ ω, f ω ∂μ - ∑ j : Fin n, w j * f (x j)| ≤ r}.Nonempty := by
    obtain ⟨M, hM⟩ := hbdd x₀ 0 fun _ ↦ le_rfl; obtain ⟨f₀, hf₀⟩ := hF
    exact ⟨M, (abs_nonneg _).trans (hM ⟨f₀, hf₀, rfl⟩), x₀, 0, fun _ ↦ le_rfl,
      fun f hf ↦ hM ⟨f, hf, rfl⟩⟩
  have hb_ciInf : BddBelow (Set.range fun p : {xw : (Fin n → Ω) × (Fin n → ℝ) // ∀ j, 0 ≤ xw.2 j} ↦
      sSup ((fun f ↦ |∫ ω, f ω ∂μ - ∑ j : Fin n, p.1.2 j * f (p.1.1 j)|) '' F)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _⟩
  refine le_antisymm (le_ciInf fun p ↦ tchakaloffWidth_le_of_quadrature
    (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _) p.1.1 p.1.2 p.2 fun f hf ↦
      le_csSup (hbdd p.1.1 p.1.2 p.2) ⟨f, hf, rfl⟩) ?_
  rw [tchakaloffWidth_def]; refine le_csInf hS_ne ?_; rintro r ⟨-, x, w, hw, hr⟩
  exact (ciInf_le hb_ciInf ⟨(x, w), hw⟩).trans
    ((csSup_le_iff (hbdd x w hw) (hF.image _)).mpr (Set.forall_mem_image.mpr hr))

/-- The normed space `B_μ(Ω; ℝ)` of bounded measurable real-valued functions on `Ω`. -/
def boundedMeasurableSubspace : Submodule ℝ (lp (fun _ : Ω ↦ ℝ) ⊤) where
  carrier := {f : lp (fun _ : Ω ↦ ℝ) ⊤ | Measurable (f : Ω → ℝ)}
  zero_mem' := measurable_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c
/-- Membership in `boundedMeasurableSubspace` is equivalent to measurability of `f : Ω → ℝ`. -/
@[simp, grind =] theorem mem_boundedMeasurableSubspace_iff {f : lp (fun _ : Ω ↦ ℝ) ⊤} :
    f ∈ boundedMeasurableSubspace ↔ Measurable (f : Ω → ℝ) := Iff.rfl
/-- Every element of `boundedMeasurableSubspace` is measurable as a function `Ω → ℝ`. -/
theorem measurable_of_mem_boundedMeasurableSubspace (f : @boundedMeasurableSubspace Ω _) :
    Measurable ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) := f.2
/-- Pointwise evaluation bound `|f(ω)| ≤ ‖f‖` for `f : boundedMeasurableSubspace`. -/
theorem abs_apply_le_norm_boundedMeasurableSubspace (f : @boundedMeasurableSubspace Ω _) (ω : Ω) :
    |((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) ω| ≤ ‖f‖ := by
  simpa [Submodule.norm_coe] using lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 ω
/-- Every function in `boundedMeasurableSubspace` is `μ`-integrable for finite `μ`. -/
theorem integrable_boundedMeasurableSubspace (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : @boundedMeasurableSubspace Ω _) : Integrable ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) μ :=
  Integrable.mono' (integrable_const ‖f‖)
    (measurable_of_mem_boundedMeasurableSubspace f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_apply_le_norm_boundedMeasurableSubspace f ω)
/-- Integral norm bound `|∫ f dμ| ≤ μ(Ω) ‖f‖_∞` on `boundedMeasurableSubspace`. -/
theorem abs_integral_le_measureReal_mul_norm (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : @boundedMeasurableSubspace Ω _) :
    |∫ ω, ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) ω ∂μ| ≤ μ.real Set.univ * ‖f‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := μ) ‖f‖)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_apply_le_norm_boundedMeasurableSubspace f ω)).trans_eq
    (by rw [integral_const, smul_eq_mul])
end TchakaloffWidthAndBoundedMeasurable
/-! ### 2. Tchakaloff Widths via Uniform Kolmogorov Widths -/
section UniformKolmogorovBound
private def toFunLinearMap (Ω : Type*) [MeasurableSpace Ω] :
    @boundedMeasurableSubspace Ω _ →ₗ[ℝ] (Ω → ℝ) where
  toFun f := ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma quadrature_error_le_two_mul_measureReal_mul_infDist {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (V : Submodule ℝ (@boundedMeasurableSubspace Ω _)) {n : ℕ} (hV : Module.rank ℝ V ≤ n) :
    ∃ (x : Fin (n + 1) → Ω) (w : Fin (n + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j : Fin (n + 1), w j = μ.real Set.univ ∧
        ∀ f : @boundedMeasurableSubspace Ω _,
          |∫ ω, ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) ω ∂μ -
              ∑ j : Fin (n + 1), w j * ((f : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ) (x j)| ≤
            2 * μ.real Set.univ * Metric.infDist f (V : Set (@boundedMeasurableSubspace Ω _)) := by
  let evalf (g : @boundedMeasurableSubspace Ω _) : Ω → ℝ := ((g : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ)
  have hV_fin : Module.Finite ℝ V :=
    (Module.rank_lt_aleph0_iff (R := ℝ) (M := V)).mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have hfinrank_V : Module.finrank ℝ V ≤ n := by
    exact_mod_cast (Module.finrank_eq_rank ℝ V).trans_le hV
  let W : Submodule ℝ (Ω → ℝ) := V.map (toFunLinearMap Ω)
  have hW_fin : FiniteDimensional ℝ W := Module.Finite.map V (toFunLinearMap Ω)
  have hW_int : ∀ g ∈ W, Integrable g μ := by
    rintro _ ⟨v, -, rfl⟩; exact integrable_boundedMeasurableSubspace μ v
  let M : ℕ := effDim W + 1
  have hle_succ : M ≤ n + 1 := by
    dsimp [M]; rw [effDim_eq_finrank_real]
    exact Nat.add_le_add_right ((Submodule.finrank_map_le (toFunLinearMap Ω) V).trans hfinrank_V) 1
  obtain ⟨x₀, w₀, hw₀, hsum₀, hq₀⟩ := exists_tchakaloff_quadrature_sum_eq μ W hW_int
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let x : Fin (n + 1) → Ω := fun j ↦ if h : j.1 < M then x₀ ⟨j.1, h⟩ else ω₀
  let w : Fin (n + 1) → ℝ := fun j ↦ if h : j.1 < M then w₀ ⟨j.1, h⟩ else 0
  have hpad_sum : ∀ h : Ω → ℝ,
      ∑ j : Fin (n + 1), w j * h (x j) = ∑ i : Fin M, w₀ i * h (x₀ i) := fun h ↦ by
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j : Fin (n + 1) ↦ j.1 < M
    rw [(Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      have hnot : ¬ j.1 < M := fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [show w j = 0 from dite_eq_right_iff.mpr fun hlt ↦ (hnot hlt).elim, zero_mul]).symm]
    refine Finset.sum_bij'
      (fun (j : Fin (n + 1)) (hj : j ∈ S) ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin M))
      (fun (i : Fin M) _ ↦ (⟨i.1, i.2.trans_le hle_succ⟩ : Fin (n + 1)))
      (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun j hj ↦ by have hlt := (Finset.mem_filter.mp hj).2; dsimp [w, x]; split_ifs; rfl)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by dsimp [w]; split_ifs; exacts [hw₀ _, le_rfl]
  have hw_sum : ∑ j : Fin (n + 1), w j = μ.real Set.univ := by
    have h1 := hpad_sum fun _ ↦ 1; simp only [mul_one] at h1; exact h1.trans hsum₀
  refine ⟨x, w, hw_nn, hw_sum, fun f ↦ ?_⟩
  have h_all_v : ∀ v : V, |∫ ω, evalf f ω ∂μ - ∑ j : Fin (n + 1), w j * evalf f (x j)| ≤
      2 * μ.real Set.univ * dist f (v : @boundedMeasurableSubspace Ω _) := fun v ↦ by
    have hv_quad : ∫ ω, evalf v.1 ω ∂μ = ∑ j : Fin (n + 1), w j * evalf v.1 (x j) := by
      rw [hpad_sum]; exact hq₀ (toFunLinearMap Ω v.1) ⟨v.1, v.2, rfl⟩
    let d : @boundedMeasurableSubspace Ω _ := f - v.1
    have hint_diff : ∫ ω, evalf d ω ∂μ = (∫ ω, evalf f ω ∂μ) - ∫ ω, evalf v.1 ω ∂μ :=
      integral_sub (integrable_boundedMeasurableSubspace μ f)
        (integrable_boundedMeasurableSubspace μ v.1)
    have hsum_diff : ∑ j : Fin (n + 1), w j * evalf d (x j) =
        (∑ j : Fin (n + 1), w j * evalf f (x j)) - ∑ j : Fin (n + 1), w j * evalf v.1 (x j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change w j * (evalf f (x j) - evalf v.1 (x j)) = _; ring
    rw [show ∫ ω, evalf f ω ∂μ - ∑ j : Fin (n + 1), w j * evalf f (x j) =
        ∫ ω, evalf d ω ∂μ - ∑ j : Fin (n + 1), w j * evalf d (x j) by linarith]
    have h2 : |∑ j : Fin (n + 1), w j * evalf d (x j)| ≤ μ.real Set.univ * ‖d‖ :=
      calc |∑ j : Fin (n + 1), w j * evalf d (x j)|
          ≤ ∑ j : Fin (n + 1), |w j * evalf d (x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (n + 1), w j * ‖d‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
            exact mul_le_mul_of_nonneg_left
              (abs_apply_le_norm_boundedMeasurableSubspace d (x j)) (hw_nn j)
        _ = μ.real Set.univ * ‖d‖ := by rw [← Finset.sum_mul, hw_sum]
    have htri := abs_sub (∫ ω, evalf d ω ∂μ) (∑ j : Fin (n + 1), w j * evalf d (x j))
    have hmul : μ.real Set.univ * ‖d‖ + μ.real Set.univ * ‖d‖ =
        2 * μ.real Set.univ * dist f (v : @boundedMeasurableSubspace Ω _) := by
      rw [(dist_eq_norm f v.1).symm]; ring
    linarith [abs_integral_le_measureReal_mul_norm μ d]
  by_cases hμ0 : μ.real Set.univ = 0
  · simpa [evalf, hμ0] using h_all_v 0
  · have hμ_pos : 0 < 2 * μ.real Set.univ :=
      mul_pos zero_lt_two (lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0))
    have : Nonempty V := ⟨0⟩
    rw [Metric.infDist_eq_iInf, ← div_le_iff₀' hμ_pos]
    exact le_ciInf fun v ↦ (div_le_iff₀' hμ_pos).mpr (h_all_v v)

/-- **Tchakaloff width bound by uniform Kolmogorov widths** on bounded classes in `B_μ(Ω; ℝ)`. -/
theorem tchakaloffWidth_succ_le_two_mul_kolmogorovWidth {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (F : Set (@boundedMeasurableSubspace Ω _)) (hF : Bornology.IsBounded F) (n : ℕ) :
    tchakaloffWidth μ ((fun g : @boundedMeasurableSubspace Ω _ ↦
        ((g : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ)) '' F) (n + 1) ≤
      2 * μ.real Set.univ * Metric.kolmogorovWidth ℝ F n := by
  by_cases hμ0 : μ.real Set.univ = 0
  · obtain ⟨x, w, hw, -, herr⟩ := quadrature_error_le_two_mul_measureReal_mul_infDist μ
      (⊥ : Submodule ℝ (@boundedMeasurableSubspace Ω _)) (n := n) (by simp)
    rw [hμ0, mul_zero, zero_mul]; refine tchakaloffWidth_le_of_quadrature le_rfl x w hw ?_
    rintro _ ⟨g, -, rfl⟩; simpa [hμ0] using herr g
  · have hμ_pos : 0 < 2 * μ.real Set.univ :=
      mul_pos zero_lt_two (lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0))
    rw [← div_le_iff₀' hμ_pos]; refine (Metric.le_kolmogorovWidth_iff hF).mpr fun V hV ↦ ?_
    rw [div_le_iff₀' hμ_pos]
    obtain ⟨x, w, hw, -, herr⟩ := quadrature_error_le_two_mul_measureReal_mul_infDist μ V hV
    refine tchakaloffWidth_le_of_quadrature
      (mul_nonneg hμ_pos.le (Metric.worstApproxError_nonneg F V)) x w hw ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (herr g).trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_worstApproxError (Metric.bddAbove_image_infDist_of_isBounded hF V) hg)
      hμ_pos.le)

/-- Unrestricted `ℝ≥0∞` **Tchakaloff width bound by uniform Kolmogorov widths** on `B_μ(Ω; ℝ)`. -/
theorem ennrealTchakaloffWidth_succ_le {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (F : Set (@boundedMeasurableSubspace Ω _)) (n : ℕ) :
    ennrealTchakaloffWidth μ ((fun g : @boundedMeasurableSubspace Ω _ ↦
        ((g : lp (fun _ : Ω ↦ ℝ) ⊤) : Ω → ℝ)) '' F) (n + 1) ≤
      ENNReal.ofReal (2 * μ.real Set.univ) *
        ⨅ (V : Submodule ℝ (@boundedMeasurableSubspace Ω _)) (_ : Module.rank ℝ V ≤ n),
          ⨆ g ∈ F, ENNReal.ofReal
            (Metric.infDist g (V : Set (@boundedMeasurableSubspace Ω _))) := by
  by_cases hμ0 : μ.real Set.univ = 0
  · obtain ⟨x, w, hw, -, herr⟩ := quadrature_error_le_two_mul_measureReal_mul_infDist μ
      (⊥ : Submodule ℝ (@boundedMeasurableSubspace Ω _)) (n := n) (by simp)
    refine (ennrealTchakaloffWidth_le_of_quadrature x w hw).trans ((iSup₂_le ?_).trans zero_le)
    rintro _ ⟨g, -, rfl⟩; rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]; simpa [hμ0] using herr g
  · have hμ_pos : 0 < 2 * μ.real Set.univ :=
      mul_pos zero_lt_two (lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ0))
    have hne : ENNReal.ofReal (2 * μ.real Set.univ) ≠ 0 := (ENNReal.ofReal_pos.mpr hμ_pos).ne'
    rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]; refine le_iInf fun V ↦ ?_
    by_cases hV : Module.rank ℝ V ≤ n
    · rw [iInf_pos hV]
      obtain ⟨x, w, hw, -, herr⟩ := quadrature_error_le_two_mul_measureReal_mul_infDist μ V hV
      refine (ennrealTchakaloffWidth_le_of_quadrature x w hw).trans (iSup₂_le ?_)
      rintro _ ⟨g, hg, rfl⟩; rw [ENNReal.mul_iSup]; refine le_iSup_of_le g ?_
      rw [ENNReal.mul_iSup]; refine le_iSup_of_le hg ?_
      rw [← ENNReal.ofReal_mul hμ_pos.le]; exact ENNReal.ofReal_le_ofReal (herr g)
    · rw [iInf_neg hV, ENNReal.mul_top hne]; exact le_top
end UniformKolmogorovBound
/-! ### 3. Hilbert-Space Ellipsoids with Null Distortions and `L²` Kolmogorov Widths -/
section EllipsoidAndL2Widths
/-- Normalized ellipsoid weight `(c_j / σ_j)^2` for `σ_j ≠ 0`, and `0` when `σ_j = 0`. -/
noncomputable def ellipsoidWeight (σ c : ℕ → ℝ) (j : ℕ) : ℝ :=
  if σ j = 0 then 0 else (c j / σ j) ^ 2
/-- Definitional formula for `ellipsoidWeight`. -/
theorem ellipsoidWeight_def (σ c : ℕ → ℝ) (j : ℕ) :
    ellipsoidWeight σ c j = if σ j = 0 then 0 else (c j / σ j) ^ 2 := by rw [ellipsoidWeight]
/-- Evaluation of `ellipsoidWeight` at index `j`. -/
@[simp, grind =] theorem ellipsoidWeight_apply (σ c : ℕ → ℝ) (j : ℕ) :
    ellipsoidWeight σ c j = if σ j = 0 then 0 else (c j / σ j) ^ 2 := by rw [ellipsoidWeight]
private lemma ellipsoidWeight_nonneg (σ c : ℕ → ℝ) (j : ℕ) : 0 ≤ ellipsoidWeight σ c j := by
  rw [ellipsoidWeight_apply]; split_ifs <;> positivity
private lemma c_sq_eq_sigma_sq_mul_ellipsoidWeight {σ c : ℕ → ℝ}
    (hc0 : ∀ j, σ j = 0 → c j = 0) (j : ℕ) : (c j) ^ 2 = (σ j) ^ 2 * ellipsoidWeight σ c j := by
  rw [ellipsoidWeight_apply]; by_cases h0 : σ j = 0
  · simp [h0, hc0 j h0]
  · simp only [h0, ↓reduceIte, div_pow]; field_simp

/-- Core ellipsoid `F_0` of functions admitting `∑' j, c j * η j x` outside `N`. -/
def ellipsoidCore {Ω : Type*} (σ : ℕ → ℝ) (η : ℕ → Ω → ℝ) (N : Set Ω) : Set (Ω → ℝ) :=
  {f₀ : Ω → ℝ | ∃ c : ℕ → ℝ, (∀ j, σ j = 0 → c j = 0) ∧
    Summable (ellipsoidWeight σ c) ∧ ∑' j, ellipsoidWeight σ c j ≤ 1 ∧
    ∀ x ∈ (Set.univ \ N : Set Ω), f₀ x = ∑' j, c j * η j x}
/-- Membership in `ellipsoidCore σ η N`. -/
@[simp, grind =] theorem mem_ellipsoidCore_iff {Ω : Type*} {σ : ℕ → ℝ} {η : ℕ → Ω → ℝ} {N : Set Ω}
    {f₀ : Ω → ℝ} : f₀ ∈ ellipsoidCore σ η N ↔ ∃ c : ℕ → ℝ, (∀ j, σ j = 0 → c j = 0) ∧
      Summable (ellipsoidWeight σ c) ∧ ∑' j, ellipsoidWeight σ c j ≤ 1 ∧
      ∀ x ∈ (Set.univ \ N : Set Ω), f₀ x = ∑' j, c j * η j x := Iff.rfl
/-- Distorted ellipsoid class `F = {f₀ + d | f₀ ∈ F_0, d ∈ Nf f₀}` with `d` supported in `N`. -/
def ellipsoidDistortedClass {Ω : Type*} (σ : ℕ → ℝ) (η : ℕ → Ω → ℝ) (N : Set Ω)
    (Nf : (Ω → ℝ) → Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {f : Ω → ℝ | ∃ f₀ ∈ ellipsoidCore σ η N, ∃ d ∈ Nf f₀, f = f₀ + d}
/-- Membership in `ellipsoidDistortedClass σ η N Nf`. -/
@[simp, grind =] theorem mem_ellipsoidDistortedClass_iff {Ω : Type*} {σ : ℕ → ℝ} {η : ℕ → Ω → ℝ}
    {N : Set Ω} {Nf : (Ω → ℝ) → Set (Ω → ℝ)} {f : Ω → ℝ} : f ∈ ellipsoidDistortedClass σ η N Nf ↔
      ∃ f₀ ∈ ellipsoidCore σ η N, ∃ d ∈ Nf f₀, f = f₀ + d := Iff.rfl

/-- In any separable real RKHS `H` on `Ω`, the locus where some `μ`-a.e. zero element fails to
vanish has `μ`-measure zero. -/
theorem separable_rkhs_ker_ae_zero_null {Ω H : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]
    [TopologicalSpace.SeparableSpace H] :
    μ {x : Ω | ∃ f : H, (f : Ω → ℝ) =ᵐ[μ] 0 ∧ f x ≠ 0} = 0 := by
  let S : Set H := {f : H | (f : Ω → ℝ) =ᵐ[μ] 0}
  obtain ⟨T, hTS, hT_cnt, hS_cl⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  refine measure_mono_null (fun x ⟨f, hf, hfx⟩ ↦ ?_)
    ((measure_biUnion_null_iff hT_cnt).mpr fun g hgT ↦ ae_iff.mp (hTS hgT))
  obtain ⟨g, hg_open, hgT⟩ := mem_closure_iff.mp (hS_cl hf) {h : H | h x ≠ 0}
    (isOpen_compl_singleton.preimage (RKHS.continuous_eval_const x)) hfx
  exact Set.mem_biUnion hgT hg_open

private lemma norm_sum_sq_of_pairwise_inner_zero {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (v : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℝ = 0) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]; exact Finset.sum_congr rfl fun i hi ↦ by
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ h i hi j hj hji.symm)
      (fun hni ↦ (hni hi).elim), real_inner_self_eq_norm_sq]
private lemma tsum_nat_add_le_of_nonneg {f : ℕ → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf_sum : Summable f) (n : ℕ) : ∑' j, f (n + j) ≤ ∑' j, f j := by
  rw [show (∑' j, f (n + j)) = ∑' j, f (j + n) from tsum_congr fun j ↦ by rw [add_comm]]
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hf_nn i)).trans_eq
    (hf_sum.sum_add_tsum_nat_add n)
private lemma l2_norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
private lemma measurable_tsum_ennreal {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) : Measurable fun x ↦ ∑' j, f j x := by
  rw [show (fun x ↦ ∑' j, f j x) = fun x ↦ ⨆ n : ℕ, ∑ j ∈ Finset.range n, f j x by
    ext x; exact ENNReal.tsum_eq_iSup_nat]
  exact Measurable.iSup fun n ↦ Finset.measurable_sum (Finset.range n) fun j _ ↦ hf j
private lemma tail_sq_summable_ae_and_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {σ : ℕ → ℝ} (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable (fun j ↦ (σ j) ^ 2))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ j, Measurable (η j)) (hη_mem : ∀ j, 0 < σ j → MemLp (η j) 2 μ)
    (hη_ortho : ∀ j k, 0 < σ j → 0 < σ k → ∫ ω, η j ω * η k ω ∂μ = if j = k then 1 else 0)
    (n : ℕ) : (∀ᵐ x ∂μ, Summable (fun j ↦ (σ (n + j)) ^ 2 * (η (n + j) x) ^ 2)) ∧
      Integrable (fun x ↦ ∑' j, (σ (n + j)) ^ 2 * (η (n + j) x) ^ 2) μ ∧
      ∫ x, (∑' j, (σ (n + j)) ^ 2 * (η (n + j) x) ^ 2) ∂μ ≤ ∑' j, (σ (n + j)) ^ 2 := by
  let term : ℕ → Ω → ℝ := fun j x ↦ (σ (n + j)) ^ 2 * (η (n + j) x) ^ 2
  have hterm_meas : ∀ j, Measurable (term j) := fun j ↦
    measurable_const.mul ((hη_meas (n + j)).pow_const 2)
  have hterm_nn : ∀ j x, 0 ≤ term j x := fun j x ↦ by dsimp [term]; positivity
  have hterm_int : ∀ j, Integrable (term j) μ := fun j ↦ by
    rcases (hσ_nonneg (n + j)).eq_or_lt with h0 | hpos
    · rw [show term j = 0 by ext x; simp [term, ← h0]]; exact integrable_zero _ _ _
    · exact (hη_mem (n + j) hpos).integrable_sq.const_mul ((σ (n + j)) ^ 2)
  have hterm_le : ∀ j, ∫ x, term j x ∂μ ≤ (σ (n + j)) ^ 2 := fun j ↦ by
    rcases (hσ_nonneg (n + j)).eq_or_lt with h0 | hpos
    · simp [term, ← h0]
    · dsimp [term]; rw [integral_const_mul,
        show ∫ x, (η (n + j) x) ^ 2 ∂μ = 1 by simpa [sq] using hη_ortho (n + j) (n + j) hpos hpos,
        mul_one]
  have hσ_tail : Summable (fun j ↦ (σ (n + j)) ^ 2) := by
    simpa [add_comm n] using (summable_nat_add_iff n).mpr hσ_sum
  have hlint_fin : (∫⁻ x, ∑' j, ENNReal.ofReal (term j x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun j ↦ (hterm_meas j).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hσ_tail ▸
      ENNReal.ofReal_ne_top) (tsum_le_tsum (g := fun j ↦ ENNReal.ofReal ((σ (n + j)) ^ 2)) fun j ↦
        (ofReal_integral_eq_lintegral_ofReal (hterm_int j)
          (Filter.Eventually.of_forall (hterm_nn j))).symm ▸ ENNReal.ofReal_le_ofReal (hterm_le j))
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun j ↦ term j x) := by
    filter_upwards [ae_lt_top (measurable_tsum_ennreal fun j ↦
      (hterm_meas j).ennreal_ofReal) hlint_fin] with x hx
    let g : ℕ → ℝ≥0 := fun j ↦ ⟨term j x, hterm_nn j x⟩
    have hg_coe : (fun j ↦ (g j : ℝ≥0∞)) = fun j ↦ ENNReal.ofReal (term j x) := by
      ext j; exact (ENNReal.ofReal_eq_coe_nnreal (hterm_nn j x)).symm
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp (hg_coe.symm ▸ hx.ne))
  have hnorm_sum : Summable (fun j ↦ ∫ x, ‖term j x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nn j x)])).le.trans (hterm_le j)) hσ_tail
  refine ⟨hae_sum, ⟨(Measurable.tsum hterm_meas).aestronglyMeasurable, ?_⟩,
    (integral_tsum_of_summable_integral_norm hterm_int hnorm_sum).symm ▸
      Summable.tsum_le_tsum hterm_le
        (hasSum_integral_of_summable_integral_norm hterm_int hnorm_sum).summable hσ_tail⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg (hterm_nn · _)),
    lintegral_congr_ae (by filter_upwards [hae_sum] with x hx using
      ENNReal.ofReal_tsum_of_nonneg (hterm_nn · x) hx)]
  exact lt_top_iff_ne_top.mpr hlint_fin
private lemma cauchy_schwarz_ellipsoid_tail {σ c : ℕ → ℝ} (hσ_nonneg : ∀ j, 0 ≤ σ j)
    (hc0 : ∀ j, σ j = 0 → c j = 0) (hc_sum : Summable (ellipsoidWeight σ c))
    (hc_le : ∑' j, ellipsoidWeight σ c j ≤ 1) {v : ℕ → ℝ}
    (hv_sum : Summable (fun j ↦ (σ j) ^ 2 * (v j) ^ 2)) (n : ℕ) :
    Summable (fun j ↦ |c (n + j) * v (n + j)|) ∧
      |∑' j, c (n + j) * v (n + j)| ≤ Real.sqrt (∑' j, (σ (n + j)) ^ 2 * (v (n + j)) ^ 2) := by
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = Real.sqrt (∑' j, (σ (n + j)) ^ 2 * (v (n + j)) ^ 2) := ⟨_, rfl⟩
  rw [← hB_eq]
  have hc_tail : Summable (fun j ↦ ellipsoidWeight σ c (n + j)) := by
    simpa [add_comm n] using (summable_nat_add_iff n).mpr hc_sum
  have hv_tail : Summable (fun j ↦ (σ (n + j)) ^ 2 * (v (n + j)) ^ 2) := by
    simpa [add_comm n] using (summable_nat_add_iff n).mpr hv_sum
  have hfin_bound : ∀ s : Finset ℕ, ∑ j ∈ s, |c (n + j) * v (n + j)| ≤ B := fun s ↦ by
    have ha_le1 : Real.sqrt (∑ j ∈ s, Real.sqrt (ellipsoidWeight σ c (n + j)) ^ 2) ≤ 1 := by
      simp_rw [Real.sq_sqrt (ellipsoidWeight_nonneg σ c _)]
      exact (Real.sqrt_le_sqrt ((Summable.sum_le_tsum s (fun _ _ ↦ ellipsoidWeight_nonneg σ c _)
        hc_tail).trans ((tsum_nat_add_le_of_nonneg (ellipsoidWeight_nonneg σ c) hc_sum n).trans
          hc_le))).trans_eq Real.sqrt_one
    have hb_le : Real.sqrt (∑ j ∈ s, (σ (n + j) * |v (n + j)|) ^ 2) ≤ B := by
      rw [hB_eq]; simp_rw [mul_pow, sq_abs]
      exact Real.sqrt_le_sqrt (Summable.sum_le_tsum s (fun _ _ ↦ by positivity) hv_tail)
    calc ∑ j ∈ s, |c (n + j) * v (n + j)|
        = ∑ j ∈ s, Real.sqrt (ellipsoidWeight σ c (n + j)) * (σ (n + j) * |v (n + j)|) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, ← Real.sqrt_sq_eq_abs (c (n + j)),
              c_sq_eq_sigma_sq_mul_ellipsoidWeight hc0 (n + j),
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hσ_nonneg _)]; ring
      _ ≤ Real.sqrt (∑ j ∈ s, Real.sqrt (ellipsoidWeight σ c (n + j)) ^ 2) *
            Real.sqrt (∑ j ∈ s, (σ (n + j) * |v (n + j)|) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ B := (mul_le_mul ha_le1 hb_le (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hsum_abs : Summable (fun j ↦ |c (n + j) * v (n + j)|) :=
    summable_of_sum_le (c := B) (fun _ ↦ abs_nonneg _) hfin_bound
  have hsum_norm : Summable (fun j ↦ ‖c (n + j) * v (n + j)‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  exact ⟨hsum_abs, le_trans
    (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm)
    (hsum_abs.tsum_le_of_sum_le hfin_bound)⟩
private lemma l1_norm_le_sqrt_measure_mul_l2_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    ∫ x, |h x| ∂μ ≤ Real.sqrt (μ.real Set.univ) * ‖hh.toLp h‖ := by
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ)) (by simpa using hh : MemLp h (ENNReal.ofReal 2) μ)
  have hLHS : ∫ x, ‖(1 : ℝ)‖ * ‖h x‖ ∂μ = ∫ x, |h x| ∂μ := by simp [Real.norm_eq_abs]
  have hR1 : (∫ _ : Ω, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (μ.real Set.univ) := by
    rw [← Real.sqrt_eq_rpow]; simp
  have hR2 : (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖hh.toLp h‖ := by
    rw [← Real.sqrt_eq_rpow, ← show ‖hh.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ by
      simpa [Real.norm_eq_abs] using l2_norm_sq_eq_integral_sq hh, Real.sqrt_sq (norm_nonneg _)]
  rwa [hLHS, hR1, hR2] at hholder
private lemma l2_tail_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {σ c : ℕ → ℝ} (hσ_anti : Antitone σ) (hσ_nonneg : ∀ j, 0 ≤ σ j)
    (hc0 : ∀ j, σ j = 0 → c j = 0) (hc_sum : Summable (ellipsoidWeight σ c))
    (hc_le : ∑' j, ellipsoidWeight σ c j ≤ 1) {η : ℕ → Ω → ℝ}
    (hη_mem : ∀ j, 0 < σ j → MemLp (η j) 2 μ)
    (hη_ortho : ∀ j k, 0 < σ j → 0 < σ k → ∫ ω, η j ω * η k ω ∂μ = if j = k then 1 else 0)
    (hconv : ∀ᵐ x ∂μ, Summable (fun j ↦ c j * η j x)) (n : ℕ) :
    ∃ u : Lp ℝ 2 μ, (u : Ω → ℝ) =ᵐ[μ] (fun x ↦ ∑' j, c (n + j) * η (n + j) x) ∧ ‖u‖ ≤ σ n := by
  let termLp : ℕ → Lp ℝ 2 μ := fun j ↦
    if hpos : 0 < σ (n + j) then c (n + j) • (hη_mem (n + j) hpos).toLp (η (n + j)) else 0
  have hterm_ortho : Pairwise fun i j ↦ ⟪termLp i, termLp j⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp [termLp]; split_ifs with hi hj
    · rw [real_inner_smul_left, real_inner_smul_right, L2.inner_def]
      have hint_eq : ∫ a, ⟪((hη_mem (n + i) hi).toLp (η (n + i)) : Ω → ℝ) a,
          ((hη_mem (n + j) hj).toLp (η (n + j)) : Ω → ℝ) a⟫_ℝ ∂μ =
          ∫ a, η (n + i) a * η (n + j) a ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hη_mem (n + i) hi).coeFn_toLp,
          (hη_mem (n + j) hj).coeFn_toLp] with a ha1 ha2; simp [ha1, ha2, mul_comm]
      have hortho := hη_ortho (n + i) (n + j) hi hj
      rw [ite_eq_right_iff.mpr fun h ↦ (hij (Nat.add_left_cancel h)).elim] at hortho
      rw [hint_eq, hortho, mul_zero, mul_zero]
    all_goals simp
  have hterm_norm_sq : ∀ j, ‖termLp j‖ ^ 2 = (c (n + j)) ^ 2 := fun j ↦ by
    dsimp [termLp]; split_ifs with hj
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, l2_norm_sq_eq_integral_sq]
      have hortho := hη_ortho (n + j) (n + j) hj hj
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hortho
      rw [show (∫ a, (η (n + j) a) ^ 2 ∂μ) = 1 by simpa [sq] using hortho, mul_one]
    · simp [hc0 (n + j) (le_antisymm (not_lt.mp hj) (hσ_nonneg (n + j)))]
  have hc_tail_le : ∀ j, (c (n + j)) ^ 2 ≤ (σ n) ^ 2 * ellipsoidWeight σ c (n + j) := fun j ↦ by
    rw [c_sq_eq_sigma_sq_mul_ellipsoidWeight hc0 (n + j)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hσ_nonneg _) (hσ_anti (Nat.le_add_right n j)) 2)
      (ellipsoidWeight_nonneg σ c (n + j))
  have hwc_tail : Summable (fun j ↦ ellipsoidWeight σ c (n + j)) := by
    simpa [add_comm n] using (summable_nat_add_iff n).mpr hc_sum
  have hcsq_sum : Summable (fun j ↦ (c (n + j)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hc_tail_le (hwc_tail.mul_left ((σ n) ^ 2))
  have hterm_summable : Summable termLp := by
    rw [summable_iff_cauchySeq_finset]; refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨s₀, hs₀⟩ := (Metric.cauchySeq_iff'.mp (summable_iff_cauchySeq_finset.mp hcsq_sum))
      ((ε / 2) ^ 2) (by positivity)
    refine ⟨s₀, fun s hs ↦ ?_⟩; rw [dist_eq_norm, ← Finset.sum_sdiff_eq_sub hs]
    have hpyth : ‖∑ i ∈ s \ s₀, termLp i‖ ^ 2 = ∑ i ∈ s \ s₀, (c (n + i)) ^ 2 :=
      (norm_sum_sq_of_pairwise_inner_zero (s \ s₀) termLp (fun i _ j _ hij ↦ hterm_ortho hij)).trans
        (Finset.sum_congr rfl fun j _ ↦ hterm_norm_sq j)
    have hsum_lt := hs₀ s hs
    rw [Real.dist_eq, ← Finset.sum_sdiff_eq_sub hs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsum_lt
    have hlt_half : ‖∑ i ∈ s \ s₀, termLp i‖ < ε / 2 := by
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) (hpyth.trans_lt hsum_lt)
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    linarith
  let u : Lp ℝ 2 μ := ∑' j, termLp j
  have hu_seq : Filter.Tendsto (fun k ↦ ∑ j ∈ Finset.range k, termLp j) Filter.atTop (nhds u) :=
    hterm_summable.hasSum.tendsto_sum_nat
  have hfin_eq : (fun k ↦ ‖∑ j ∈ Finset.range k, termLp j‖ ^ 2) =
      fun k ↦ ∑ j ∈ Finset.range k, (c (n + j)) ^ 2 := by
    ext k; exact (norm_sum_sq_of_pairwise_inner_zero (Finset.range k) termLp
      (fun i _ j _ hij ↦ hterm_ortho hij)).trans (Finset.sum_congr rfl fun j _ ↦ hterm_norm_sq j)
  have hu_norm_sq : ‖u‖ ^ 2 = ∑' j, (c (n + j)) ^ 2 :=
    tendsto_nhds_unique ((hu_seq.norm).pow 2) (hfin_eq ▸ hcsq_sum.hasSum.tendsto_sum_nat)
  have hu_le : ‖u‖ ≤ σ n := by
    have hsq_le : ‖u‖ ^ 2 ≤ (σ n) ^ 2 := by
      calc ‖u‖ ^ 2 = ∑' j, (c (n + j)) ^ 2 := hu_norm_sq
        _ ≤ ∑' j, (σ n) ^ 2 * ellipsoidWeight σ c (n + j) :=
            Summable.tsum_le_tsum hc_tail_le hcsq_sum (hwc_tail.mul_left ((σ n) ^ 2))
        _ = (σ n) ^ 2 * ∑' j, ellipsoidWeight σ c (n + j) := tsum_mul_left
        _ ≤ (σ n) ^ 2 * 1 := mul_le_mul_of_nonneg_left
            ((tsum_nat_add_le_of_nonneg (ellipsoidWeight_nonneg σ c) hc_sum n).trans hc_le)
            (sq_nonneg _)
        _ = (σ n) ^ 2 := mul_one _
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (hσ_nonneg n)] at hsqrt
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_seq).exists_seq_tendsto_ae
  have hterm_ae : ∀ j, (termLp j : Ω → ℝ) =ᵐ[μ] fun x ↦ c (n + j) * η (n + j) x := fun j ↦ by
    dsimp [termLp]; split_ifs with hj
    · filter_upwards [Lp.coeFn_smul (c (n + j)) ((hη_mem (n + j) hj).toLp (η (n + j))),
        (hη_mem (n + j) hj).coeFn_toLp] with x hx1 hx2; simp [hx1, hx2, smul_eq_mul]
    · filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [show (0 : Lp ℝ 2 μ) x = 0 from hx,
        hc0 (n + j) (le_antisymm (not_lt.mp hj) (hσ_nonneg (n + j))), zero_mul]
  have hall_part_ae : ∀ᵐ x ∂μ, ∀ k, ((∑ j ∈ Finset.range k, termLp j : Lp ℝ 2 μ) : Ω → ℝ) x =
      ∑ j ∈ Finset.range k, c (n + j) * η (n + j) x := by
    refine ae_all_iff.mpr fun k ↦ ?_
    filter_upwards [Lp.coeFn_finsetSum (Finset.range k) termLp,
      ae_all_iff.mpr hterm_ae] with x h1 h2
    rw [show ((∑ j ∈ Finset.range k, termLp j : Lp ℝ 2 μ) : Ω → ℝ) x =
      ∑ j ∈ Finset.range k, ((termLp j : Lp ℝ 2 μ) : Ω → ℝ) x by simpa using h1]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  refine ⟨u, ?_, hu_le⟩
  filter_upwards [hns_ae, hall_part_ae, hconv] with x hx_lim hx_eq hx_conv
  have hx_tail : Summable (fun j ↦ c (n + j) * η (n + j) x) := by
    simpa [add_comm n] using (summable_nat_add_iff n).mpr hx_conv
  have hx_lim' :
      Filter.Tendsto (fun i ↦ ∑ j ∈ Finset.range (ns i), c (n + j) * η (n + j) x)
        Filter.atTop (nhds ((u : Ω → ℝ) x)) := by simpa only [hx_eq] using hx_lim
  exact tendsto_nhds_unique hx_lim' (hx_tail.hasSum.tendsto_sum_nat.comp hns_mono.tendsto_atTop)

/-- **Tchakaloff quadrature width bound for Hilbert-space ellipsoids with null distortions**:
`κ_{n+1}^+(F; μ) ≤ 2 √μ(Ω) (∑_{j=0}^∞ σ_{n+j}^2)^{1/2}` (with 0-based indexing, `n + 1` nodes
correspond to the 1-indexed tail starting at the `(n + 1)`-st singular value `σ n`). -/
theorem tchakaloffWidth_ellipsoidDistortedClass_le {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω] {σ : ℕ → ℝ} (hσ_anti : Antitone σ)
    (hσ_nonneg : ∀ j, 0 ≤ σ j) (hσ_sum : Summable (fun j ↦ (σ j) ^ 2))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ j, Measurable (η j)) (hη_mem : ∀ j, 0 < σ j → MemLp (η j) 2 μ)
    (hη_ortho : ∀ j k, 0 < σ j → 0 < σ k → ∫ ω, η j ω * η k ω ∂μ = if j = k then 1 else 0)
    {N : Set Ω} (hN : μ N = 0) {Nf : (Ω → ℝ) → Set (Ω → ℝ)}
    (hNf : ∀ f₀ ∈ ellipsoidCore σ η N, ∀ d ∈ Nf f₀, Measurable d ∧ Function.support d ⊆ N)
    (n : ℕ) : tchakaloffWidth μ (ellipsoidDistortedClass σ η N Nf) (n + 1) ≤
      2 * Real.sqrt (μ.real Set.univ) * Real.sqrt (∑' j : ℕ, (σ (n + j)) ^ 2) := by
  let Sσ : ℝ := Real.sqrt (∑' j : ℕ, (σ (n + j)) ^ 2)
  let B : ℝ := 2 * Real.sqrt (μ.real Set.univ) * Sσ
  have hB_nn : 0 ≤ B := by positivity
  obtain ⟨hae_sum0, -, -⟩ :=
    tail_sq_summable_ae_and_integrable μ hσ_nonneg hσ_sum hη_meas hη_mem hη_ortho 0
  obtain ⟨-, hE_int, hE_int_le⟩ :=
    tail_sq_summable_ae_and_integrable μ hσ_nonneg hσ_sum hη_meas hη_mem hη_ortho n
  let Bad₀ : Set Ω := N ∪ {x : Ω | ¬ Summable (fun j ↦ (σ j) ^ 2 * (η j x) ^ 2)}
  let Bad : Set Ω := toMeasurable μ Bad₀
  have hBad_null : μ Bad = 0 := by
    rw [measure_toMeasurable]; exact measure_union_null hN (ae_iff.mp (by simpa using hae_sum0))
  let D : Set Ω := Badᶜ
  have hD_meas : MeasurableSet D := (measurableSet_toMeasurable μ Bad₀).compl
  have hae_D : ∀ᵐ x ∂μ, x ∈ D := ae_iff.mpr (by simpa [D] using hBad_null)
  have hD_sub_compl_N : D ⊆ (Set.univ \ N : Set Ω) := fun x hx ↦
    ⟨Set.mem_univ x, fun hxN ↦ hx (subset_toMeasurable μ Bad₀ (Or.inl hxN))⟩
  have hD_summable : ∀ x ∈ D, Summable (fun j ↦ (σ j) ^ 2 * (η j x) ^ 2) := fun x hx ↦ by
    by_contra hns; exact hx (subset_toMeasurable μ Bad₀ (Or.inr hns))
  by_cases hD_ne : D.Nonempty
  · have : Nonempty D := hD_ne.to_subtype
    let hemb : MeasurableEmbedding (Subtype.val : D → Ω) := MeasurableEmbedding.subtype_coe hD_meas
    let μD : Measure D := Measure.comap Subtype.val μ
    have hmap_μD : Measure.map Subtype.val μD = μ := by
      rw [hemb.map_comap]; simpa using Measure.restrict_eq_self_of_ae_mem hae_D
    have hint_D_iff : ∀ g : Ω → ℝ, Integrable (fun y : D ↦ g y.1) μD ↔ Integrable g μ := fun g ↦ by
      rw [show (fun y : D ↦ g y.1) = g ∘ Subtype.val from rfl,
        ← hemb.integrable_map_iff (g := g), hmap_μD]
    have hint_D_eq : ∀ g : Ω → ℝ, ∫ y : D, g y.1 ∂μD = ∫ x : Ω, g x ∂μ := fun g ↦ by
      rw [integral_subtype_comap hD_meas, Measure.restrict_eq_self_of_ae_mem hae_D]
    let ηTrunc : ℕ → Ω → ℝ := fun j x ↦ if 0 < σ j then η j x else 0
    have hηTrunc_int : ∀ j, Integrable (ηTrunc j) μ := fun j ↦ by
      dsimp [ηTrunc]; split_ifs with hj
      exacts [(hη_mem j hj).integrable one_le_two, integrable_zero _ _ _]
    let E_fun : Ω → ℝ := fun x ↦ ∑' j : ℕ, (σ (n + j)) ^ 2 * (η (n + j) x) ^ 2
    let sqrtE : Ω → ℝ := fun x ↦ Real.sqrt (E_fun x)
    have hsqrtE_memLp : MemLp sqrtE 2 μ := by
      have hsqrtE_aesm : AEStronglyMeasurable sqrtE μ :=
        (Measurable.sqrt (Measurable.tsum fun j ↦
          Measurable.const_mul ((hη_meas (n + j)).pow_const 2) _)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hsqrtE_aesm,
        show (fun x ↦ sqrtE x ^ 2) = E_fun from
          funext fun x ↦ Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]
      exact hE_int
    have hsqrtE_l1_le : ∫ x, sqrtE x ∂μ ≤ Real.sqrt (μ.real Set.univ) * Sσ := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (abs_of_nonneg (Real.sqrt_nonneg _)).symm)]
      have hnorm_le : ‖hsqrtE_memLp.toLp sqrtE‖ ≤ Sσ := by
        rw [← Real.sqrt_sq (norm_nonneg _), l2_norm_sq_eq_integral_sq,
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦
            Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity))]
        exact Real.sqrt_le_sqrt hE_int_le
      exact (l1_norm_le_sqrt_measure_mul_l2_norm μ hsqrtE_memLp).trans
        (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _))
    let gen : Fin (n + 1) → D → ℝ :=
      Fin.snoc (fun (i : Fin n) (y : D) ↦ ηTrunc i.1 y.1) (fun y : D ↦ sqrtE y.1)
    let Vplus : Submodule ℝ (D → ℝ) := Submodule.span ℝ (Set.range gen)
    have hVplus_fin : FiniteDimensional ℝ Vplus :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
    have hVplus_eff : effDim Vplus ≤ n + 1 := by
      classical
      rw [effDim_eq_finrank_real]
      have hrange : Set.range gen = ((Finset.univ.image gen : Finset (D → ℝ)) : Set (D → ℝ)) := by
        ext f; simp
      rw [show Vplus = Submodule.span ℝ ((Finset.univ.image gen : Finset (D → ℝ)) : Set (D → ℝ)) by
        rw [← hrange]]
      exact (finrank_span_finset_le_card (Finset.univ.image gen)).trans
        ((Finset.card_image_le (f := gen) (s := Finset.univ)).trans_eq (by simp))
    have hVplus_int : ∀ g ∈ Vplus, Integrable g μD := fun g hg ↦ by
      refine Submodule.span_induction ?_ (integrable_zero _ _ _)
        (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.smul c) hg
      rintro _ ⟨k, rfl⟩; refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [gen, Fin.snoc_last]
        exact (hint_D_iff sqrtE).mpr (hsqrtE_memLp.integrable one_le_two)
      · simp only [gen, Fin.snoc_castSucc]; exact (hint_D_iff (ηTrunc i.1)).mpr (hηTrunc_int i.1)
    obtain ⟨yNodes, w, hw_nn, hq⟩ :=
      exists_tchakaloff_quadrature_of_le μD Vplus hVplus_int hVplus_eff
    let xNodes : Fin (n + 1) → Ω := fun k ↦ (yNodes k).1
    refine tchakaloffWidth_le_of_quadrature hB_nn xNodes w hw_nn ?_
    rintro f ⟨f₀, ⟨c, hc0, hc_sum, hc_le, hf₀_eq⟩, d, hd_mem, rfl⟩
    have hc_conv_D : ∀ x ∈ D, Summable (fun j ↦ c j * η j x) := fun x hxD ↦ by
      simpa using
        (cauchy_schwarz_ellipsoid_tail hσ_nonneg hc0 hc_sum hc_le (hD_summable x hxD) 0).1.of_abs
    have hc_conv_ae : ∀ᵐ x ∂μ, Summable (fun j ↦ c j * η j x) := by
      filter_upwards [hae_D] with x hxD using hc_conv_D x hxD
    let gFun : Ω → ℝ := fun x ↦ ∑ i : Fin n, c i.1 * ηTrunc i.1 x
    let rFun : Ω → ℝ := fun x ↦ ∑' j : ℕ, c (n + j) * η (n + j) x
    have hgD_mem : (fun y : D ↦ gFun y.1) ∈ Vplus := by
      rw [show (fun y : D ↦ gFun y.1) = ∑ i : Fin n, c i.1 • gen (Fin.castSucc i) by
        ext y; simp [gFun, gen, Fin.snoc_castSucc, smul_eq_mul]]
      exact Submodule.sum_mem Vplus fun i _ ↦
        Vplus.smul_mem (c i.1) (Submodule.subset_span ⟨Fin.castSucc i, rfl⟩)
    have hf_split_D : ∀ x ∈ D, (f₀ + d) x = gFun x + rFun x := fun x hxD ↦ by
      have hdx : d x = 0 := by
        by_contra hne
        exact (hD_sub_compl_N hxD).2 ((hNf f₀ ⟨c, hc0, hc_sum, hc_le, hf₀_eq⟩ d hd_mem).2 hne)
      simp only [Pi.add_apply, hdx, add_zero, hf₀_eq x (hD_sub_compl_N hxD)]
      have hsplit := (hc_conv_D x hxD).sum_add_tsum_nat_add n
      have hfin : ∑ i ∈ Finset.range n, c i * η i x = gFun x := by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ηTrunc]; split_ifs with hpos
        · rfl
        · simp [hc0 i.1 (le_antisymm (not_lt.mp hpos) (hσ_nonneg i.1))]
      have htail : (∑' j, c (j + n) * η (j + n) x) = rFun x := tsum_congr fun j ↦ by rw [add_comm]
      linarith
    obtain ⟨uTail, hu_ae, hu_norm_le⟩ :=
      l2_tail_expansion μ hσ_anti hσ_nonneg hc0 hc_sum hc_le hη_mem hη_ortho hc_conv_ae n
    have hr_memLp : MemLp rFun 2 μ := (Lp.memLp uTail).ae_eq hu_ae
    have hint_f_eq : ∫ x, (f₀ + d) x ∂μ = ∫ x, gFun x ∂μ + ∫ x, rFun x ∂μ := by
      rw [integral_congr_ae (by filter_upwards [hae_D] with x hxD using hf_split_D x hxD),
        integral_add (integrable_finsetSum Finset.univ fun i _ ↦ (hηTrunc_int i.1).const_mul _)
          (hr_memLp.integrable one_le_two)]
    have hsum_f_eq : ∑ k : Fin (n + 1), w k * (f₀ + d) (xNodes k) =
        (∑ k : Fin (n + 1), w k * gFun (xNodes k)) + ∑ k : Fin (n + 1), w k * rFun (xNodes k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf_split_D (xNodes k) (yNodes k).2]; ring
    have hq_g : ∫ x, gFun x ∂μ = ∑ k : Fin (n + 1), w k * gFun (xNodes k) := by
      rw [← hint_D_eq gFun]; simpa [xNodes] using hq (fun y : D ↦ gFun y.1) hgD_mem
    have hq_sqrtE : ∫ x, sqrtE x ∂μ = ∑ k : Fin (n + 1), w k * sqrtE (xNodes k) := by
      have hmem : (fun y : D ↦ sqrtE y.1) ∈ Vplus := by
        rw [show (fun y : D ↦ sqrtE y.1) = gen (Fin.last n) by ext y; simp [gen, Fin.snoc_last]]
        exact Submodule.subset_span ⟨Fin.last n, rfl⟩
      rw [← hint_D_eq sqrtE]; simpa [xNodes] using hq (fun y : D ↦ sqrtE y.1) hmem
    rw [show ∫ x, (f₀ + d) x ∂μ - ∑ k : Fin (n + 1), w k * (f₀ + d) (xNodes k) =
        ∫ x, rFun x ∂μ - ∑ k : Fin (n + 1), w k * rFun (xNodes k) by linarith]
    have h_toLp_eq : hr_memLp.toLp rFun = uTail := Lp.ext (hr_memLp.coeFn_toLp.trans hu_ae.symm)
    have hσn_le : σ n ≤ Sσ := by
      have hσ_tail : Summable (fun j ↦ (σ (n + j)) ^ 2) := by
        simpa [add_comm n] using (summable_nat_add_iff n).mpr hσ_sum
      rw [← Real.sqrt_sq (hσ_nonneg n)]
      exact Real.sqrt_le_sqrt (by simpa using Summable.le_tsum hσ_tail 0 fun _ _ ↦ sq_nonneg _)
    have hr_l1_le : |∫ x, rFun x ∂μ| ≤ Real.sqrt (μ.real Set.univ) * Sσ :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm rFun)
        ((l1_norm_le_sqrt_measure_mul_l2_norm μ hr_memLp).trans (by
          rw [h_toLp_eq]; exact (mul_le_mul_of_nonneg_left hu_norm_le (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hσn_le (Real.sqrt_nonneg _))))
    have hsum_r_le : |∑ k : Fin (n + 1), w k * rFun (xNodes k)| ≤
        Real.sqrt (μ.real Set.univ) * Sσ :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (hw_nn k)]
        exact mul_le_mul_of_nonneg_left (cauchy_schwarz_ellipsoid_tail hσ_nonneg hc0 hc_sum hc_le
          (hD_summable (xNodes k) (yNodes k).2) n).2 (hw_nn k)).trans
        (hq_sqrtE.symm.trans_le hsqrtE_l1_le))
    have htri := abs_sub (∫ x, rFun x ∂μ) (∑ k : Fin (n + 1), w k * rFun (xNodes k))
    have hB_eq : Real.sqrt (μ.real Set.univ) * Sσ + Real.sqrt (μ.real Set.univ) * Sσ = B := by
      dsimp [B]; ring
    linarith
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by
      have h1 : Dᶜ = Set.univ := by rw [Set.not_nonempty_iff_eq_empty.mp hD_ne, Set.compl_empty]
      rwa [← h1])
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact tchakaloffWidth_le_of_quadrature hB_nn (fun _ ↦ ω₀) 0 (fun _ ↦ le_rfl) fun _ _ ↦ by
      simp [hμ0]

/-- The `L²(μ)` image of a distorted ellipsoid class `ellipsoidDistortedClass σ η N Nf`. -/
def ellipsoidL2Set {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : ℕ → ℝ) (η : ℕ → Ω → ℝ) (N : Set Ω) (Nf : (Ω → ℝ) → Set (Ω → ℝ)) : Set (Lp ℝ 2 μ) :=
  {u : Lp ℝ 2 μ | ∃ (f : Ω → ℝ) (hf : MemLp f 2 μ),
    f ∈ ellipsoidDistortedClass σ η N Nf ∧ hf.toLp f = u}

/-- **Exact `L²(μ)` Kolmogorov `n`-width of the distorted ellipsoid**: `d_n(F)_{L_2(μ)} = σ n`
when every core function admits a valid distortion in `Nf f₀` (with 0-based indexing, `σ n` is the
`(n + 1)`-st singular value). -/
theorem kolmogorovWidth_ellipsoid_l2_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {σ : ℕ → ℝ} (hσ_anti : Antitone σ) (hσ_nonneg : ∀ j, 0 ≤ σ j)
    (hσ_sum : Summable (fun j ↦ (σ j) ^ 2)) {η : ℕ → Ω → ℝ} (hη_meas : ∀ j, Measurable (η j))
    (hη_mem : ∀ j, 0 < σ j → MemLp (η j) 2 μ)
    (hη_ortho : ∀ j k, 0 < σ j → 0 < σ k → ∫ ω, η j ω * η k ω ∂μ = if j = k then 1 else 0)
    {N : Set Ω} (hN : μ N = 0) {Nf : (Ω → ℝ) → Set (Ω → ℝ)}
    (hNf : ∀ f₀ ∈ ellipsoidCore σ η N, ∀ d ∈ Nf f₀, Measurable d ∧ Function.support d ⊆ N)
    (hNf_nonempty : ∀ f₀ ∈ ellipsoidCore σ η N, (Nf f₀).Nonempty) (n : ℕ) :
    Metric.kolmogorovWidth ℝ (ellipsoidL2Set μ σ η N Nf) n = σ n := by
  set FL2 : Set (Lp ℝ 2 μ) := ellipsoidL2Set μ σ η N Nf
  obtain ⟨hae_sum0, -, -⟩ :=
    tail_sq_summable_ae_and_integrable μ hσ_nonneg hσ_sum hη_meas hη_mem hη_ortho 0
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun j ↦ (σ j) ^ 2 * (η j x) ^ 2) := by simpa using hae_sum0
  have hae_not_N : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa using hN)
  let φLp (k : ℕ) : Fin k → Lp ℝ 2 μ := fun i ↦
    if hpos : 0 < σ i.1 then (hη_mem i.1 hpos).toLp (η i.1) else 0
  have hu_approx : ∀ k : ℕ, ∀ u ∈ FL2,
      Metric.infDist u (Submodule.span ℝ (Set.range (φLp k)) : Set (Lp ℝ 2 μ)) ≤ σ k := by
    rintro k u ⟨f, hf_mem, ⟨f₀, ⟨c, hc0, hc_sum, hc_le, hf₀_eq⟩, d, hd_mem, rfl⟩, rfl⟩
    have hc_conv_ae : ∀ᵐ x ∂μ, Summable (fun j ↦ c j * η j x) := by
      filter_upwards [hae_sum] with x hx_sum
      simpa using (cauchy_schwarz_ellipsoid_tail hσ_nonneg hc0 hc_sum hc_le hx_sum 0).1.of_abs
    obtain ⟨uTail, huTail_ae, huTail_le⟩ :=
      l2_tail_expansion μ hσ_anti hσ_nonneg hc0 hc_sum hc_le hη_mem hη_ortho hc_conv_ae k
    let vHead : Lp ℝ 2 μ := ∑ i : Fin k, c i.1 • φLp k i
    have hvHead_ae : (vHead : Ω → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ Finset.range k, c i * η i x := by
      have hterm_i : ∀ i : Fin k, ((c i.1 • φLp k i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
          fun x ↦ c i.1 * η i.1 x := fun i ↦ by
        by_cases hpos : 0 < σ i.1
        · filter_upwards [Lp.coeFn_smul (c i.1) (φLp k i),
            (hη_mem i.1 hpos).coeFn_toLp] with x hx1 hx2
          rw [hx1, Pi.smul_apply, smul_eq_mul]
          simp only [φLp, hpos, ↓reduceDIte, hx2]
        · filter_upwards [Lp.coeFn_smul (c i.1) (φLp k i), Lp.coeFn_zero ℝ 2 μ] with x hx1 hx2
          rw [hx1, Pi.smul_apply, smul_eq_mul]
          simp only [φLp, hpos, ↓reduceDIte, hx2]
          simp [hc0 i.1 (le_antisymm (not_lt.mp hpos) (hσ_nonneg i.1))]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : Fin k ↦ c i.1 • φLp k i,
        ae_all_iff.mpr hterm_i] with x hx_sum hx_i
      rw [show (vHead : Ω → ℝ) x = ∑ i : Fin k, ((c i.1 • φLp k i : Lp ℝ 2 μ) : Ω → ℝ) x by
        simpa [vHead] using hx_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ hx_i i
    have hu_eq : hf_mem.toLp (f₀ + d) = vHead + uTail := by
      apply Lp.ext
      filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_add vHead uTail, hvHead_ae, huTail_ae,
        hae_not_N, hc_conv_ae] with x h1 h2 h3 h4 hxN hx_conv
      have hdx : d x = 0 := by
        by_contra hne; exact hxN ((hNf f₀ ⟨c, hc0, hc_sum, hc_le, hf₀_eq⟩ d hd_mem).2 hne)
      rw [h1, show ((vHead + uTail : Lp ℝ 2 μ) : Ω → ℝ) x = (vHead : Ω → ℝ) x + (uTail : Ω → ℝ) x
        from h2, h3, h4, Pi.add_apply, hdx, add_zero, hf₀_eq x ⟨Set.mem_univ x, hxN⟩]
      have hsplit := hx_conv.sum_add_tsum_nat_add k
      have hcomm : (∑' j, c (j + k) * η (j + k) x) = ∑' j, c (k + j) * η (k + j) x :=
        tsum_congr fun j ↦ by rw [add_comm]
      linarith
    exact (Metric.infDist_le_dist_of_mem
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))).trans
      (by rw [hu_eq, dist_eq_norm, add_sub_cancel_left]; exact huTail_le)
  have h_upper : Metric.kolmogorovWidth ℝ FL2 n ≤ σ n :=
    Metric.kolmogorovWidth_le_of_forall_infDist_le
      ((rank_span_le (Set.range (φLp n))).trans
        (by simpa using Cardinal.mk_range_le_lift (f := φLp n))) (hσ_nonneg n) (hu_approx n)
  have hFL2_bdd : Bornology.IsBounded FL2 :=
    (Metric.isBounded_closedBall (x := (0 : Lp ℝ 2 μ)) (r := σ 0)).subset fun u hu ↦ by
      simpa [Metric.mem_closedBall, Set.range_eq_empty] using hu_approx 0 u hu
  rcases (hσ_nonneg n).eq_or_lt with hσn_zero | hσn_pos
  · exact le_antisymm (hσn_zero ▸ h_upper) (hσn_zero ▸ Metric.kolmogorovWidth_nonneg ℝ FL2 n)
  · refine le_antisymm h_upper ((Metric.le_kolmogorovWidth_iff hFL2_bdd).mpr fun W hW ↦ ?_)
    have hW_fin : FiniteDimensional ℝ W :=
      Module.rank_lt_aleph0_iff.mp (hW.trans_lt Cardinal.natCast_lt_aleph0)
    have hW_finrank : Module.finrank ℝ W ≤ n := by
      exact_mod_cast (Module.finrank_eq_rank ℝ W).trans_le hW
    have : CompleteSpace W :=
      completeSpace_coe_iff_isComplete.mpr (Submodule.isComplete_of_finiteDimensional W)
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hj_pos : ∀ i : Fin (n + 1), 0 < σ i.1 := fun i ↦
      hσn_pos.trans_le (hσ_anti (Nat.lt_succ_iff.mp i.2))
    let ψ : Fin (n + 1) → Lp ℝ 2 μ := fun i ↦ (hη_mem i.1 (hj_pos i)).toLp (η i.1)
    have hψ_ortho : Orthonormal ℝ ψ := by
      rw [orthonormal_iff_ite]; intro i k; rw [L2.inner_def]
      rw [show ∫ a, ⟪(ψ i : Ω → ℝ) a, (ψ k : Ω → ℝ) a⟫_ℝ ∂μ = ∫ a, η i.1 a * η k.1 a ∂μ by
        refine integral_congr_ae ?_
        filter_upwards [(hη_mem i.1 (hj_pos i)).coeFn_toLp,
          (hη_mem k.1 (hj_pos k)).coeFn_toLp] with a ha1 ha2
        rw [show (ψ i : Ω → ℝ) a = η i.1 a from ha1, show (ψ k : Ω → ℝ) a = η k.1 a from ha2,
          RCLike.inner_apply, conj_trivial, mul_comm], hη_ortho i.1 k.1 (hj_pos i) (hj_pos k)]
      simp [Fin.ext_iff]
    let U : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range ψ)
    have hU_fin : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
    have hU_finrank : Module.finrank ℝ U = n + 1 := by
      simpa using finrank_span_eq_card hψ_ortho.linearIndependent
    let projU : U →ₗ[ℝ] W := W.orthogonalProjectionOnto.toLinearMap.comp U.subtype
    have hker_ne_bot : LinearMap.ker projU ≠ ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker projU
      have hrange_le : Module.finrank ℝ (LinearMap.range projU) ≤ n :=
        (Submodule.finrank_le _).trans hW_finrank
      intro hbot; rw [hbot, finrank_bot] at hrn; omega
    obtain ⟨vSub, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
    let wUnit : Lp ℝ 2 μ := ‖(vSub : Lp ℝ 2 μ)‖⁻¹ • (vSub : Lp ℝ 2 μ)
    have hwUnit_norm : ‖wUnit‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr (mt Submodule.coe_eq_zero.mp hv_ne)).ne']
    have hwUnit_orth : W.starProjection wUnit = 0 := by
      have hv0 : W.orthogonalProjectionOnto vSub.1 = 0 := hv_ker
      rw [map_smul, Submodule.starProjection_apply, hv0, Submodule.coe_zero, smul_zero]
    let bU : Module.Basis (Fin (n + 1)) ℝ U := Module.Basis.span hψ_ortho.linearIndependent
    let α : Fin (n + 1) → ℝ := bU.repr ⟨wUnit, U.smul_mem _ vSub.2⟩
    have hwUnit_sum : wUnit = ∑ i : Fin (n + 1), α i • ψ i := by
      have hrepr := congrArg Subtype.val (bU.sum_repr ⟨wUnit, U.smul_mem _ vSub.2⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
      have hcoe : ∀ i : Fin (n + 1), ((bU i : U) : Lp ℝ 2 μ) = ψ i := fun i ↦ by
        rw [Module.Basis.span_apply]
      simpa [α, hcoe] using hrepr.symm
    have hα_sq_sum : ∑ i : Fin (n + 1), (α i) ^ 2 = 1 := by
      have h1 : ‖wUnit‖ ^ 2 = 1 := by rw [hwUnit_norm]; norm_num
      rw [hwUnit_sum, norm_sum_sq_of_pairwise_inner_zero Finset.univ (fun i ↦ α i • ψ i)
        (fun i _ k _ hik ↦ by
          rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hψ_ortho i k,
            ite_eq_right_iff.mpr (fun h ↦ (hik h).elim), mul_zero, mul_zero])] at h1
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, hψ_ortho.1 i, mul_one, Real.norm_eq_abs, sq_abs]).trans h1
    let cWit : ℕ → ℝ := fun j ↦ if h : j < n + 1 then σ n * α ⟨j, h⟩ else 0
    have hcWit_of_ge : ∀ j, ¬ j < n + 1 → cWit j = 0 := fun j h ↦
      dite_eq_right_iff.mpr fun hlt ↦ (h hlt).elim
    have hcWit_of_lt : ∀ i : Fin (n + 1), cWit i.1 = σ n * α i := fun i ↦ dite_eq_left i.2
    let f₀Wit : Ω → ℝ := fun x ↦ ∑ i : Fin (n + 1), σ n * α i * η i.1 x
    have hf₀Wit_core : f₀Wit ∈ ellipsoidCore σ η N := by
      refine ⟨cWit, fun j hj0 ↦ ?_, ?_, ?_, fun x _ ↦ ?_⟩
      · by_cases hj : j < n + 1
        exacts [absurd hj0 (hj_pos ⟨j, hj⟩).ne', hcWit_of_ge j hj]
      · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj ↦ ?_
        rw [ellipsoidWeight_apply, hcWit_of_ge j (by simpa using hj)]; split_ifs <;> simp
      · rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ by
          rw [ellipsoidWeight_apply, hcWit_of_ge j (by simpa using hj)]; split_ifs <;> simp,
          ← Fin.sum_univ_eq_sum_range]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq hα_sq_sum
        rw [ellipsoidWeight_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hj_pos i).ne',
          hcWit_of_lt i, show ((σ n * α i) / σ i.1) ^ 2 = (σ n / σ i.1) ^ 2 * (α i) ^ 2 by ring]
        exact mul_le_of_le_one_left (sq_nonneg _)
          ((pow_le_pow_left₀ (div_nonneg hσn_pos.le (hj_pos i).le)
            ((div_le_one (hj_pos i)).mpr (hσ_anti (Nat.lt_succ_iff.mp i.2))) 2).trans (by norm_num))
      · symm; rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj ↦ by
          rw [hcWit_of_ge j (by simpa using hj), zero_mul], ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hcWit_of_lt i]
    obtain ⟨dWit, hdWit_mem⟩ := hNf_nonempty f₀Wit hf₀Wit_core
    have hdWit_ae0 : dWit =ᵐ[μ] 0 := by
      filter_upwards [hae_not_N] with x hxN; by_contra hne
      exact hxN ((hNf f₀Wit hf₀Wit_core dWit hdWit_mem).2 hne)
    have hfWit_memLp : MemLp (f₀Wit + dWit) 2 μ :=
      (memLp_finsetSum Finset.univ fun i _ ↦ (hη_mem i.1 (hj_pos i)).const_mul (σ n * α i)).add
        ((MemLp.zero).ae_eq hdWit_ae0.symm)
    let uWit : Lp ℝ 2 μ := hfWit_memLp.toLp (f₀Wit + dWit)
    have huWit_eq : uWit = σ n • wUnit := by
      apply Lp.ext
      have hw_coe : ((σ n • wUnit : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] f₀Wit := by
        rw [hwUnit_sum, Finset.smul_sum]
        have hall : ∀ᵐ x ∂μ, ∀ i : Fin (n + 1),
            ((σ n • (α i • ψ i) : Lp ℝ 2 μ) : Ω → ℝ) x = σ n * α i * η i.1 x := by
          refine ae_all_iff.mpr fun i ↦ ?_
          filter_upwards [Lp.coeFn_smul (σ n) (α i • ψ i), Lp.coeFn_smul (α i) (ψ i),
            (hη_mem i.1 (hj_pos i)).coeFn_toLp] with x h1 h2 h3
          rw [show ((σ n • (α i • ψ i) : Lp ℝ 2 μ) : Ω → ℝ) x =
            σ n * ((α i • ψ i : Lp ℝ 2 μ) : Ω → ℝ) x from h1,
            show ((α i • ψ i : Lp ℝ 2 μ) : Ω → ℝ) x = α i * (ψ i : Ω → ℝ) x from h2, h3, mul_assoc]
        filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : Fin (n + 1) ↦ σ n • (α i • ψ i),
          hall] with x hx_sum hx_i
        rw [show ((∑ i : Fin (n + 1), σ n • (α i • ψ i) : Lp ℝ 2 μ) : Ω → ℝ) x =
          ∑ i : Fin (n + 1), ((σ n • (α i • ψ i) : Lp ℝ 2 μ) : Ω → ℝ) x by simpa using hx_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hx_i i
      filter_upwards [hfWit_memLp.coeFn_toLp, hw_coe, hdWit_ae0] with x hx1 hx2 hx3
      rw [show (uWit : Ω → ℝ) x = f₀Wit x + dWit x from hx1, show dWit x = 0 from hx3,
        add_zero, hx2]
    rw [← show Metric.infDist uWit (W : Set (Lp ℝ 2 μ)) = σ n by
      rw [Metric.infDist_eq_norm_sub_starProjection W uWit, huWit_eq, map_smul, hwUnit_orth,
        smul_zero, sub_zero, norm_smul, hwUnit_norm, mul_one, Real.norm_of_nonneg hσn_pos.le]]
    exact Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded hFL2_bdd W)
      ⟨f₀Wit + dWit, hfWit_memLp, ⟨f₀Wit, hf₀Wit_core, dWit, hdWit_mem, rfl⟩, rfl⟩
end EllipsoidAndL2Widths
/-! ### 4. Non-Separable Reproducing Kernel Hilbert Space Counterexample -/
section NonSeparableRKHS
private lemma rkhs_kernel_one_eq_inner {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x y : Ω) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by simp
private lemma rkhs_kerFun_norm_eq_sqrt {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ] (x : Ω) :
    ‖RKHS.kerFun H x 1‖ = Real.sqrt (RKHS.kernel H x x 1) := by
  rw [← show ‖RKHS.kerFun H x 1‖ ^ 2 = RKHS.kernel H x x 1 by
    rw [rkhs_kernel_one_eq_inner, real_inner_self_eq_norm_sq], Real.sqrt_sq (norm_nonneg _)]
/-- Non-separable Hilbert space $\ell_2([0, 1]; \mathbb{R}) \oplus_\perp \mathbb{R} \mathbf{1}$. -/
abbrev NonSepRKHS := WithLp 2 (lp (fun _ : Set.Icc (0 : ℝ) 1 ↦ ℝ) 2 × ℝ)
private lemma not_countable_Icc_zero_one : ¬ Countable (Set.Icc (0 : ℝ) 1) := fun _ ↦
  zero_ne_one <| ((Subtype.range_val (s := Set.Icc (0 : ℝ) 1) ▸
    (Set.countable_range (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).measure_zero volume).symm).trans
      (by simp [Real.volume_Icc])
private lemma nonSepRKHS_norm_fst_le (u : NonSepRKHS) : ‖(WithLp.ofLp u).1‖ ≤ ‖u‖ := by
  have hsq : ‖(WithLp.ofLp u).1‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.ofLp u).1, norm_nonneg u]
private lemma nonSepRKHS_norm_snd_le (u : NonSepRKHS) : |(WithLp.ofLp u).2| ≤ ‖u‖ := by
  have hsq : |(WithLp.ofLp u).2| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, sq_abs, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [abs_nonneg (WithLp.ofLp u).2, norm_nonneg u]
private noncomputable def nonSepEvalCLM (x : Set.Icc (0 : ℝ) 1) : NonSepRKHS →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (WithLp.ofLp u).1 x + (WithLp.ofLp u).2
      map_add' := fun _ _ ↦ by simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by simp [mul_add] } 2 fun u ↦ by
      have h1 : |(WithLp.ofLp u).1 x| ≤ ‖u‖ :=
        (lp.norm_apply_le_norm (by norm_num) (WithLp.ofLp u).1 x).trans (nonSepRKHS_norm_fst_le u)
      change |(WithLp.ofLp u).1 x + (WithLp.ofLp u).2| ≤ 2 * ‖u‖
      linarith [abs_add_le ((WithLp.ofLp u).1 x) (WithLp.ofLp u).2, nonSepRKHS_norm_snd_le u]
/-- Continuous linear evaluation map embedding `NonSepRKHS` into functions on `[0, 1]`. -/
noncomputable def nonSepCoeCLM : NonSepRKHS →L[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ) where
  toFun u x := (WithLp.ofLp u).1 x + (WithLp.ofLp u).2
  map_add' u v := by ext x; exact (nonSepEvalCLM x).map_add u v
  map_smul' c u := by ext x; exact (nonSepEvalCLM x).map_smul c u
  cont := continuous_pi fun x ↦ (nonSepEvalCLM x).continuous
private lemma lp_Icc_countable_support (f : lp (fun _ : Set.Icc (0 : ℝ) 1 ↦ ℝ) 2) :
    (Function.support (f : Set.Icc (0 : ℝ) 1 → ℝ)).Countable := by
  rw [show Function.support (f : Set.Icc (0 : ℝ) 1 → ℝ) =
    Function.support (fun x ↦ ‖f x‖ ^ (2 : ℝ)) by ext x; simp]
  exact ((lp.memℓp f).summable (by norm_num)).countable_support
/-- Injectivity of `nonSepCoeCLM` (by uncountability of `[0, 1]` vs. countable `ℓ₂` support). -/
theorem nonSepCoeCLM_injective : Function.Injective nonSepCoeCLM := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hval : ∀ x : Set.Icc (0 : ℝ) 1, (WithLp.ofLp u).1 x = -(WithLp.ofLp u).2 := fun x ↦
    eq_neg_of_add_eq_zero_left (congrFun hu x)
  have hc0 : (WithLp.ofLp u).2 = 0 := by
    by_contra hc_ne
    have hsupp : Function.support (WithLp.ofLp u).1 = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true, Function.mem_support, ne_eq, hval x]
      exact neg_ne_zero.mpr hc_ne
    exact not_countable_Icc_zero_one
      (countable_univ_iff.mp (hsupp ▸ lp_Icc_countable_support (WithLp.ofLp u).1))
  exact WithLp.ofLp_injective 2
    (Prod.ext (by ext x; change (WithLp.ofLp u).1 x = 0; rw [hval x, hc0, neg_zero]) hc0)
/-- Canonical reproducing kernel Hilbert space structure on `NonSepRKHS`. -/
noncomputable scoped instance instRKHSNonSepRKHS : RKHS ℝ NonSepRKHS (Set.Icc (0 : ℝ) 1) ℝ :=
  RKHS.mk nonSepCoeCLM nonSepCoeCLM_injective
/-- Point evaluation on `NonSepRKHS` splits into the $\ell_2([0, 1])$ and constant components. -/
@[scoped simp] theorem nonSepRKHS_apply (u : NonSepRKHS) (x : Set.Icc (0 : ℝ) 1) :
    (u : Set.Icc (0 : ℝ) 1 → ℝ) x = (WithLp.ofLp u).1 x + (WithLp.ofLp u).2 := by
  rw [← RKHS.coeCLM_apply]; rfl
/-- Explicit kernel section $k_x = \mathbf{1}_{\{x\}} + \mathbf{1}_{[0, 1]}$ in `NonSepRKHS`. -/
theorem nonSepRKHS_kerFun_one (x : Set.Icc (0 : ℝ) 1) :
    RKHS.kerFun NonSepRKHS x 1 = WithLp.toLp 2 (lp.single 2 x (1 : ℝ), (1 : ℝ)) :=
  ext_inner_left ℝ fun u ↦ by
    rw [RKHS.inner_kerFun, nonSepRKHS_apply, WithLp.prod_inner_apply, lp.inner_single_right]; simp
/-- Explicit reproducing kernel $k(x, y) = 1 + \delta_{x, y}$ on `[0, 1] × [0, 1]`. -/
theorem nonSepRKHS_kernel_one (x y : Set.Icc (0 : ℝ) 1) :
    RKHS.kernel NonSepRKHS x y 1 = 1 + if x = y then 1 else 0 := by
  rw [rkhs_kernel_one_eq_inner, RKHS.inner_kerFun, nonSepRKHS_kerFun_one, nonSepRKHS_apply]
  simp [lp.single_apply, Pi.single_apply, add_comm]
/-- `NonSepRKHS` is not separable. -/
theorem not_separableSpace_nonSepRKHS : ¬ TopologicalSpace.SeparableSpace NonSepRKHS := by
  intro _
  obtain ⟨s, hs_count, hs_dense⟩ :=
    TopologicalSpace.SeparableSpace.exists_countable_dense (α := NonSepRKHS)
  have : Countable s := hs_count.to_subtype
  let e : Set.Icc (0 : ℝ) 1 → NonSepRKHS := fun x ↦ WithLp.toLp 2 (lp.single 2 x (1 : ℝ), 0)
  have hex_dist : ∀ {x y : Set.Icc (0 : ℝ) 1}, x ≠ y → 1 < dist (e x) (e y) := fun {x y} hxy ↦ by
    have hsq : dist (e x) (e y) ^ 2 = 2 := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right]
      simp [e, WithLp.prod_inner_apply, lp.inner_single_right, lp.single_apply, hxy, hxy.symm]
      norm_num
    nlinarith [dist_nonneg (x := e x) (y := e y)]
  have hex : ∀ x : Set.Icc (0 : ℝ) 1, ∃ b : s, dist (e x) (b : NonSepRKHS) < 1 / 2 := fun x ↦ by
    obtain ⟨b, hbs, hdist⟩ := Metric.mem_closure_iff.mp (hs_dense (e x)) (1 / 2) (by norm_num)
    exact ⟨⟨b, hbs⟩, hdist⟩
  choose g hg using hex
  refine not_countable_Icc_zero_one (Function.Injective.countable (f := g) fun x y hxy ↦ ?_)
  by_contra hne; have h1 := hex_dist hne
  have h2 : dist (e x) (e y) ≤ dist (e x) (g x : NonSepRKHS) + dist (g y : NonSepRKHS) (e y) :=
    hxy ▸ dist_triangle _ _ _
  rw [dist_comm (g y : NonSepRKHS) (e y)] at h2; linarith [hg x, hg y]
/-- Restricted Lebesgue probability measure on `Set.Icc (0 : ℝ) 1`. -/
noncomputable def nonSepLebesgueMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) 1))
private lemma nonSepLebesgueMeasure_apply {s : Set (Set.Icc (0 : ℝ) 1)} (hs : MeasurableSet s) :
    nonSepLebesgueMeasure s = volume (Subtype.val '' s) := by
  have hemb := MeasurableEmbedding.subtype_coe (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [nonSepLebesgueMeasure, Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ hemb.measurableSet_image.mpr ht) _ hs,
    Measure.restrict_apply (hemb.measurableSet_image.mpr hs),
    Set.inter_eq_left.mpr (Subtype.coe_image_subset _ _)]
noncomputable instance instIsProbabilityMeasureNonSepLebesgue :
    IsProbabilityMeasure nonSepLebesgueMeasure where
  measure_univ := by
    rw [nonSepLebesgueMeasure_apply MeasurableSet.univ, Set.image_univ, Subtype.range_val]
    simp [Real.volume_Icc]
/-- Every element of `NonSepRKHS` agrees a.e. with its constant part on `[0, 1]`. -/
theorem integral_nonSepRKHS_eq_snd (u : NonSepRKHS) :
    ∫ x, (u : Set.Icc (0 : ℝ) 1 → ℝ) x ∂nonSepLebesgueMeasure = (WithLp.ofLp u).2 := by
  have hae : (u : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[nonSepLebesgueMeasure] fun _ ↦ (WithLp.ofLp u).2 := by
    rw [Filter.EventuallyEq, ae_iff,
      show {x : Set.Icc (0 : ℝ) 1 | ¬ (u : Set.Icc (0 : ℝ) 1 → ℝ) x = (WithLp.ofLp u).2} =
        Function.support (WithLp.ofLp u).1 by ext x; simp [nonSepRKHS_apply]]
    have : NullSingletonClass nonSepLebesgueMeasure := ⟨fun x ↦ by
      rw [nonSepLebesgueMeasure_apply (measurableSet_singleton x), Set.image_singleton,
        Real.volume_singleton]⟩
    exact (lp_Icc_countable_support (WithLp.ofLp u).1).measure_zero nonSepLebesgueMeasure
  rw [integral_congr_ae hae]; simp
/-- No nonnegative `n`-node quadrature rule integrates `Metric.closedBall (0 : NonSepRKHS) 1`
exactly with respect to `nonSepLebesgueMeasure`. -/
theorem no_exact_quadrature_nonSepRKHS_closedBall (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1)
    (w : Fin n → ℝ) (_hw : ∀ j, 0 ≤ w j) : ¬ ∀ u ∈ Metric.closedBall (0 : NonSepRKHS) 1,
      ∫ t, (u : Set.Icc (0 : ℝ) 1 → ℝ) t ∂nonSepLebesgueMeasure =
        ∑ j : Fin n, w j * (u : Set.Icc (0 : ℝ) 1 → ℝ) (x j) := by
  intro hexact
  let u₁ : NonSepRKHS := WithLp.toLp 2 (0, (1 : ℝ))
  have hw_sum : ∑ j : Fin n, w j = 1 := by
    have h := hexact u₁ (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖u₁‖ ^ 2 ≤ 1 ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [u₁]
      nlinarith [norm_nonneg u₁])
    rw [integral_nonSepRKHS_eq_snd] at h; simpa [u₁] using h.symm
  have hne_fin : Nonempty (Fin n) := by
    by_contra hemp; have : IsEmpty (Fin n) := not_nonempty_iff.mp hemp; simp at hw_sum
  let S : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image x
  have hS_pos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.image_nonempty.mpr Finset.univ_nonempty))
  let eS : Set.Icc (0 : ℝ) 1 → lp (fun _ : Set.Icc (0 : ℝ) 1 ↦ ℝ) 2 := fun y ↦ lp.single 2 y 1
  let g₂ : lp (fun _ : Set.Icc (0 : ℝ) 1 ↦ ℝ) 2 := (Real.sqrt S.card)⁻¹ • ∑ y ∈ S, eS y
  let u₂ : NonSepRKHS := WithLp.toLp 2 (g₂, 0)
  have hu₂_mem : u₂ ∈ Metric.closedBall (0 : NonSepRKHS) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hg₂_sq : ‖g₂‖ ^ 2 = 1 := by
      dsimp [g₂]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        norm_sum_sq_of_pairwise_inner_zero S eS (fun y _ z _ hyz ↦ by
          dsimp [eS]; simp [lp.inner_single_right, lp.single_apply, hyz])]
      simp only [eS, Real.sq_sqrt hS_pos.le, inv_pow,
        lp.norm_single (p := (2 : ℝ≥0∞)) (by norm_num), Real.norm_eq_abs, abs_one, one_pow,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hS_pos.ne'
    have hsq : ‖u₂‖ ^ 2 ≤ 1 ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [u₂, hg₂_sq]
    nlinarith [norm_nonneg u₂]
  have h2 := hexact u₂ hu₂_mem; rw [integral_nonSepRKHS_eq_snd] at h2
  have hquad : ∑ j : Fin n, w j * (u₂ : Set.Icc (0 : ℝ) 1 → ℝ) (x j) = (Real.sqrt S.card)⁻¹ := by
    have hval : ∀ j : Fin n, (u₂ : Set.Icc (0 : ℝ) 1 → ℝ) (x j) = (Real.sqrt S.card)⁻¹ := fun j ↦ by
      have hmem : x j ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ j)
      have hsum1 : (∑ y ∈ S, eS y) (x j) = ∑ y ∈ S, if x j = y then (1 : ℝ) else 0 := by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (eS a) (x j) + (∑ y ∈ s, eS y) (x j) = _
          rw [ih]; congr 1; simp [eS, lp.single_apply, Pi.single_apply, eq_comm]
      rw [nonSepRKHS_apply]; change (Real.sqrt S.card)⁻¹ * (∑ y ∈ S, eS y) (x j) + 0 = _
      rw [hsum1, Finset.sum_ite_eq]; simp [hmem]
    simp_rw [hval, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hquad] at h2; linarith [inv_pos.mpr (Real.sqrt_pos.mpr hS_pos)]
end NonSeparableRKHS
/-! ### 5. Monte Carlo Quadrature Rate for General RKHS with Finite Trace -/
section GeneralRKHSMonteCarlo
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]
/-- Every function in a real RKHS whose kernel is jointly measurable is measurable. -/
theorem measurable_of_rkhs
    (hk_meas : Measurable (Function.uncurry fun x y : Ω ↦ RKHS.kernel H x y 1)) (f : H) :
    Measurable (f : Ω → ℝ) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range fun y : Ω ↦ RKHS.kerFun H y 1)
  have hS_meas : ∀ g ∈ S, Measurable (g : Ω → ℝ) := fun g hg ↦ by
    refine Submodule.span_induction (fun u hu ↦ ?_)
      (by rw [RKHS.coe_zero]; exact measurable_const) (fun _ _ _ _ hu hv ↦ by
        rw [RKHS.coe_add]; exact hu.add hv) (fun c _ _ hu ↦ by
        rw [RKHS.coe_smul]; exact hu.const_smul c) hg
    obtain ⟨y, rfl⟩ := hu
    rw [show (RKHS.kerFun H y 1 : Ω → ℝ) = fun x ↦ RKHS.kernel H x y 1 by
      ext x; rw [rkhs_kernel_one_eq_inner, RKHS.inner_kerFun]; simp]
    exact hk_meas.comp (measurable_id.prodMk measurable_const)
  have hclosure_top : Submodule.topologicalClosure
      (Submodule.span ℝ {RKHS.kerFun H x v | (x : Ω) (v : ℝ)}) = ⊤ :=
    RKHS.kerFun_dense H (𝕜 := ℝ)
  have hf_mem : f ∈ closure (S : Set H) := by
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      (hclosure_top ▸ Submodule.mem_top)
    rintro _ ⟨y, v, rfl⟩
    exact (show RKHS.kerFun H y v = v • RKHS.kerFun H y 1 from ext_inner_left ℝ fun u ↦ by
      rw [real_inner_smul_right, RKHS.inner_kerFun, RKHS.inner_kerFun]; simp) ▸
      S.smul_mem v (Submodule.subset_span ⟨y, rfl⟩)
  obtain ⟨g, hgS, hg_lim⟩ := mem_closure_iff_seq_limit.mp hf_mem
  exact measurable_of_tendsto_metrizable (fun n ↦ hS_meas (g n) (hgS n)) (tendsto_pi_nhds.mpr
    fun x ↦ by simpa only [Function.comp_def, RKHS.eval_apply] using
      ((RKHS.eval H x).continuous.tendsto f).comp hg_lim)
private lemma measurePreserving_eval_pair {n : ℕ} {j l : Fin n} (hjl : j ≠ l) :
    MeasurePreserving (fun x : Fin n → Ω ↦ (x j, x l))
      (Measure.pi fun _ : Fin n ↦ μ) (μ.prod μ) where
  measurable := (measurable_pi_apply j).prodMk (measurable_pi_apply l)
  map_eq := by
    symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply ((measurable_pi_apply j).prodMk (measurable_pi_apply l)) (hs.prod ht),
      show (fun x : Fin n → Ω ↦ (x j, x l)) ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun i : Fin n ↦ if i = j then s else if i = l then t else Set.univ) by
        ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
        refine ⟨fun ⟨hxj, hxl⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h j, by simpa [hjl.symm] using h l⟩⟩
        split_ifs with hij hil; exacts [hij ▸ hxj, hil ▸ hxl, trivial],
      Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)]
    simp only [ite_true, ite_false, hjl.symm]
    rw [Finset.prod_eq_one fun i hi ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1],
      mul_one]
section FiniteTrace
variable (hk_meas : Measurable (Function.uncurry fun x y : Ω ↦ RKHS.kernel H x y 1))
  (hk_int : Integrable (fun x : Ω ↦ RKHS.kernel H x x 1) μ)
include hk_meas hk_int
private lemma integrable_sqrt_kernel_diag :
    Integrable (fun x : Ω ↦ Real.sqrt (RKHS.kernel H x x 1)) μ ∧
      ∫ x, Real.sqrt (RKHS.kernel H x x 1) ∂μ ≤ Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ) := by
  have hdiag_meas : Measurable (fun x : Ω ↦ RKHS.kernel H x x 1) :=
    hk_meas.comp (measurable_id.prodMk measurable_id)
  have hdiag_nn : ∀ x : Ω, 0 ≤ RKHS.kernel H x x 1 := fun x ↦ by
    rw [rkhs_kernel_one_eq_inner, real_inner_self_eq_norm_sq]; positivity
  have hsqrt_int : Integrable (fun x : Ω ↦ Real.sqrt (RKHS.kernel H x x 1)) μ := by
    refine ((integrable_const (1 : ℝ)).add hk_int).mono'
      hdiag_meas.sqrt.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have hsq : Real.sqrt (RKHS.kernel H x x 1) ^ 2 ≤ (1 + RKHS.kernel H x x 1) ^ 2 := by
      rw [Real.sq_sqrt (hdiag_nn x)]; nlinarith [hdiag_nn x]
    nlinarith [Real.sqrt_nonneg (RKHS.kernel H x x 1), hdiag_nn x]
  have hmemLp : MemLp (fun x : Ω ↦ Real.sqrt (RKHS.kernel H x x 1)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hdiag_meas.sqrt.aestronglyMeasurable,
      show (fun x : Ω ↦ Real.sqrt (RKHS.kernel H x x 1) ^ 2) = fun x ↦ RKHS.kernel H x x 1 from
        funext fun x ↦ Real.sq_sqrt (hdiag_nn x)]
    exact hk_int
  have hl1 := l1_norm_le_sqrt_measure_mul_l2_norm μ hmemLp
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ abs_of_nonneg (Real.sqrt_nonneg _)),
    measureReal_def, measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul,
    show ‖hmemLp.toLp (fun x : Ω ↦ Real.sqrt (RKHS.kernel H x x 1))‖ =
        Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ) by
      rw [← Real.sqrt_sq (norm_nonneg _), l2_norm_sq_eq_integral_sq,
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.sq_sqrt (hdiag_nn x))]] at hl1
  exact ⟨hsqrt_int, hl1⟩
/-- Every function in a real RKHS with jointly measurable, trace-integrable kernel is
`μ`-integrable with integral bounded by `‖f‖ * √(∫ k(x, x) dμ)`. -/
theorem integrable_and_abs_integral_le_of_rkhs (f : H) : Integrable (f : Ω → ℝ) μ ∧
    |∫ x, (f : Ω → ℝ) x ∂μ| ≤ ‖f‖ * Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ) := by
  obtain ⟨hsqrt_int, hsqrt_le⟩ := integrable_sqrt_kernel_diag μ hk_meas hk_int
  have hpt : ∀ x : Ω, |(f : Ω → ℝ) x| ≤ ‖f‖ * Real.sqrt (RKHS.kernel H x x 1) := fun x ↦ by
    rw [show (f : Ω → ℝ) x = ⟪f, RKHS.kerFun H x 1⟫_ℝ by rw [RKHS.inner_kerFun]; simp,
      ← rkhs_kerFun_norm_eq_sqrt]
    exact abs_real_inner_le_norm f (RKHS.kerFun H x 1)
  have hf_int : Integrable (f : Ω → ℝ) μ :=
    (hsqrt_int.const_mul ‖f‖).mono' (measurable_of_rkhs hk_meas f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hpt x)
  exact ⟨hf_int, abs_integral_le_integral_abs.trans
    ((integral_mono hf_int.abs (hsqrt_int.const_mul ‖f‖) hpt).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg f)))⟩
variable (H) in
/-- Continuous integration functional $f \mapsto \int_\Omega f \, d\mu$ on a real RKHS. -/
noncomputable def rkhsIntegralCLM : H →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, (f : Ω → ℝ) x ∂μ
      map_add' := fun f g ↦ by
        rw [RKHS.coe_add]
        exact integral_add (integrable_and_abs_integral_le_of_rkhs μ hk_meas hk_int f).1
          (integrable_and_abs_integral_le_of_rkhs μ hk_meas hk_int g).1
      map_smul' := fun c f ↦ by
        rw [RKHS.coe_smul, RingHom.id_apply, smul_eq_mul]; exact integral_const_mul c (f : Ω → ℝ) }
    (Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ)) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_comm]
      exact (integrable_and_abs_integral_le_of_rkhs μ hk_meas hk_int f).2
variable (H) in
/-- Riesz representer $h_\mu \in \mathcal{H}$ of integration against $\mu$. -/
noncomputable def rkhsMeanEmbedding : H :=
  (InnerProductSpace.toDual ℝ H).symm (rkhsIntegralCLM μ H hk_meas hk_int)
/-- Reproducing identity $\langle f, h_\mu \rangle = \int_\Omega f \, d\mu$ for $h_\mu$. -/
theorem inner_rkhsMeanEmbedding (f : H) :
    ⟪f, rkhsMeanEmbedding μ H hk_meas hk_int⟫_ℝ = ∫ x, (f : Ω → ℝ) x ∂μ := by
  rw [real_inner_comm, rkhsMeanEmbedding, InnerProductSpace.toDual_symm_apply]
  simp [rkhsIntegralCLM]
/-- Pointwise evaluation formula $h_\mu(y) = \int_\Omega k(x, y) \, d\mu(x)$. -/
theorem rkhsMeanEmbedding_apply (y : Ω) :
    (rkhsMeanEmbedding μ H hk_meas hk_int : Ω → ℝ) y = ∫ x, RKHS.kernel H x y 1 ∂μ := by
  rw [show (rkhsMeanEmbedding μ H hk_meas hk_int : Ω → ℝ) y =
      ⟪rkhsMeanEmbedding μ H hk_meas hk_int, RKHS.kerFun H y 1⟫_ℝ by rw [RKHS.inner_kerFun]; simp,
    real_inner_comm, inner_rkhsMeanEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [rkhs_kernel_one_eq_inner, RKHS.inner_kerFun]; simp)
/-- Squared norm identity $\|h_\mu\|^2 = \iint k(x, y) \, d\mu(x) \, d\mu(y)$. -/
theorem norm_rkhsMeanEmbedding_sq :
    ‖rkhsMeanEmbedding μ H hk_meas hk_int‖ ^ 2 = ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_rkhsMeanEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall (rkhsMeanEmbedding_apply μ hk_meas hk_int))
private lemma integrable_kernel_prod_self :
    Integrable (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2 1) (μ.prod μ) := by
  obtain ⟨hsqrt_int, _⟩ := integrable_sqrt_kernel_diag μ hk_meas hk_int
  refine (hsqrt_int.mul_prod hsqrt_int).mono' hk_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, rkhs_kernel_one_eq_inner, ← rkhs_kerFun_norm_eq_sqrt p.1,
    ← rkhs_kerFun_norm_eq_sqrt p.2, mul_comm]
  exact abs_real_inner_le_norm (RKHS.kerFun H p.2 1) (RKHS.kerFun H p.1 1)
private lemma rkhs_quadratureErrorCLM_sq_expand (n : ℕ) (x : Fin n → Ω) :
    ‖RKHS.quadratureErrorCLM (rkhsMeanEmbedding μ H hk_meas hk_int) x (fun _ ↦ (n : ℝ)⁻¹)‖ ^ 2 =
      ‖rkhsMeanEmbedding μ H hk_meas hk_int‖ ^ 2 +
        ∑ j : Fin n, (-2 * (n : ℝ)⁻¹ * (rkhsMeanEmbedding μ H hk_meas hk_int : Ω → ℝ) (x j)) +
        ∑ j : Fin n, ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * RKHS.kernel H (x j) (x l) 1 := by
  rw [RKHS.norm_quadratureErrorCLM_sq, Finset.mul_sum]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, mul_assoc, neg_mul]
private lemma integrable_kernel_eval_pi (n : ℕ) (j l : Fin n) :
    Integrable (fun x : Fin n → Ω ↦ RKHS.kernel H (x j) (x l) 1)
      (Measure.pi fun _ : Fin n ↦ μ) := by
  by_cases hjl : j = l
  · subst hjl
    exact (measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable hk_int
  · exact (measurePreserving_eval_pair μ hjl).integrable_comp_of_integrable
      (integrable_kernel_prod_self μ hk_meas hk_int)
/-- Exact Monte Carlo mean-square worst-case quadrature error identity on a general RKHS. -/
theorem integral_norm_quadratureErrorCLM_sq_uniform {n : ℕ} (hn : 0 < n) :
    ∫ x : Fin n → Ω,
        ‖RKHS.quadratureErrorCLM (rkhsMeanEmbedding μ H hk_meas hk_int) x
          (fun _ ↦ (n : ℝ)⁻¹)‖ ^ 2 ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫ x, RKHS.kernel H x x 1 ∂μ - ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ) / n := by
  let μn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let hμ : H := rkhsMeanEmbedding μ H hk_meas hk_int
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hhμ_int := (integrable_and_abs_integral_le_of_rkhs μ hk_meas hk_int hμ).1
  have hk_prod := integrable_kernel_prod_self μ hk_meas hk_int
  have hhμ_eval_int : ∀ j : Fin n, Integrable (fun x : Fin n → Ω ↦ (hμ : Ω → ℝ) (x j)) μn :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable hhμ_int
  have hhμ_eval_eq : ∀ j : Fin n, ∫ x : Fin n → Ω, (hμ : Ω → ℝ) (x j) ∂μn = ‖hμ‖ ^ 2 := fun j ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := j) hhμ_int.aestronglyMeasurable,
      ← inner_rkhsMeanEmbedding μ hk_meas hk_int hμ, real_inner_self_eq_norm_sq]
  have hk_eval_int := integrable_kernel_eval_pi μ hk_meas hk_int n
  have hk_eval_eq : ∀ j l : Fin n, ∫ x : Fin n → Ω, RKHS.kernel H (x j) (x l) 1 ∂μn =
      if j = l then ∫ x, RKHS.kernel H x x 1 ∂μ else ‖hμ‖ ^ 2 := fun j l ↦ by
    split_ifs with hjl
    · subst hjl
      exact integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := j) hk_int.aestronglyMeasurable
    · have h_aesm : AEStronglyMeasurable (fun p : Ω × Ω ↦ RKHS.kernel H p.1 p.2 1)
          (μn.map fun x : Fin n → Ω ↦ (x j, x l)) := by
        rw [(measurePreserving_eval_pair μ hjl).map_eq]; exact hk_prod.aestronglyMeasurable
      have hmap := integral_map (μ := μn)
        ((measurable_pi_apply j).prodMk (measurable_pi_apply l)).aemeasurable h_aesm
      rw [(measurePreserving_eval_pair μ hjl).map_eq] at hmap
      rw [← hmap, integral_prod_symm _ hk_prod, norm_rkhsMeanEmbedding_sq]
  change ∫ x : Fin n → Ω, ‖RKHS.quadratureErrorCLM hμ x (fun _ ↦ (n : ℝ)⁻¹)‖ ^ 2 ∂μn = _
  rw [integral_congr_ae (Filter.Eventually.of_forall (rkhs_quadratureErrorCLM_sq_expand μ hk_meas
    hk_int n))]
  have hint_t12 : Integrable (fun x : Fin n → Ω ↦
      ‖hμ‖ ^ 2 + ∑ j : Fin n, (-2 * (n : ℝ)⁻¹ * (hμ : Ω → ℝ) (x j))) μn :=
    (integrable_const _).add
      (integrable_finsetSum Finset.univ fun j _ ↦ (hhμ_eval_int j).const_mul _)
  have hint_t3 : Integrable (fun x : Fin n → Ω ↦
      ∑ j : Fin n, ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * RKHS.kernel H (x j) (x l) 1) μn :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ (hk_eval_int j l).const_mul _
  rw [integral_add hint_t12 hint_t3,
    integral_add (integrable_const _)
      (integrable_finsetSum Finset.univ fun j _ ↦ (hhμ_eval_int j).const_mul _),
    integral_finsetSum Finset.univ fun j _ ↦ (hhμ_eval_int j).const_mul _,
    integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ (hk_eval_int j l).const_mul _]
  simp_rw [integral_const_mul, hhμ_eval_eq]
  have hsum3 : ∑ j : Fin n, ∫ x : Fin n → Ω,
      ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * RKHS.kernel H (x j) (x l) 1 ∂μn =
      (∫ x, RKHS.kernel H x x 1 ∂μ) / n + (1 - 1 / (n : ℝ)) * ‖hμ‖ ^ 2 := by
    have hinner : ∀ j : Fin n, ∫ x : Fin n → Ω,
        ∑ l : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * RKHS.kernel H (x j) (x l) 1 ∂μn =
        (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
          (∫ x, RKHS.kernel H x x 1 ∂μ + ((n : ℝ) - 1) * ‖hμ‖ ^ 2) := fun j ↦ by
      rw [integral_finsetSum Finset.univ fun l _ ↦ (hk_eval_int j l).const_mul _]
      simp_rw [integral_const_mul]
      rw [Finset.sum_congr rfl fun l _ ↦ congrArg ((n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ·) (hk_eval_eq j l),
        ← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [ite_true]
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h.symm (Finset.mem_erase.mp hi).1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  rw [hsum3, ← norm_rkhsMeanEmbedding_sq μ hk_meas hk_int]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ‖hμ‖ ^ 2 + (n : ℝ) * (-2 * (n : ℝ)⁻¹ * ‖hμ‖ ^ 2) +
    ((∫ x, RKHS.kernel H x x 1 ∂μ) / n + (1 - 1 / (n : ℝ)) * ‖hμ‖ ^ 2) =
    (∫ x, RKHS.kernel H x x 1 ∂μ - ‖hμ‖ ^ 2) / n
  field_simp [hn_ne]; ring
private lemma memLp_quadratureErrorCLM (n : ℕ) :
    MemLp (fun x : Fin n → Ω ↦
      ‖RKHS.quadratureErrorCLM (rkhsMeanEmbedding μ H hk_meas hk_int) x (fun _ ↦ (n : ℝ)⁻¹)‖)
      2 (Measure.pi fun _ : Fin n ↦ μ) := by
  let hμ : H := rkhsMeanEmbedding μ H hk_meas hk_int
  let E : (Fin n → Ω) → ℝ := fun x ↦ ‖RKHS.quadratureErrorCLM hμ x (fun _ ↦ (n : ℝ)⁻¹)‖
  have hE_sq_meas : Measurable (fun x : Fin n → Ω ↦ E x ^ 2) := by
    rw [funext fun x ↦ RKHS.norm_quadratureErrorCLM_sq hμ x (fun _ ↦ (n : ℝ)⁻¹)]
    refine (measurable_const.sub (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((measurable_of_rkhs hk_meas hμ).comp (measurable_pi_apply j))))).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul ?_)
    change Measurable ((Function.uncurry fun x y : Ω ↦ RKHS.kernel H x y 1) ∘
      fun x : Fin n → Ω ↦ (x j, x l))
    exact hk_meas.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply l))
  refine (memLp_two_iff_integrable_sq (show Measurable E by
    rw [show E = fun x ↦ Real.sqrt (E x ^ 2) from
      funext fun x ↦ (Real.sqrt_sq (norm_nonneg _)).symm]
    exact hE_sq_meas.sqrt).aestronglyMeasurable).mpr ?_
  rw [funext (rkhs_quadratureErrorCLM_sq_expand μ hk_meas hk_int n)]
  exact ((integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) j).integrable_comp_of_integrable
      (integrable_and_abs_integral_le_of_rkhs μ hk_meas hk_int hμ).1).const_mul _)).add
    (integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      (integrable_kernel_eval_pi μ hk_meas hk_int n j l).const_mul _)
/-- Upper bound on the expected worst-case Monte Carlo quadrature error over the closed unit ball
of a general finite-trace real RKHS:
`∫ ‖R_n(x)‖ dμ^{⊗n} ≤ √(∫ k(x, x) dμ - ∬ k(x, y) dμ dμ) / √n`. -/
theorem integral_norm_quadratureErrorCLM_le {n : ℕ} (hn : 0 < n) :
    ∫ x : Fin n → Ω,
        ‖RKHS.quadratureErrorCLM (rkhsMeanEmbedding μ H hk_meas hk_int) x (fun _ ↦ (n : ℝ)⁻¹)‖
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ - ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ) /
        Real.sqrt n := by
  let μn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let hμ : H := rkhsMeanEmbedding μ H hk_meas hk_int
  let E : (Fin n → Ω) → ℝ := fun x ↦ ‖RKHS.quadratureErrorCLM hμ x (fun _ ↦ (n : ℝ)⁻¹)‖
  have hE_memLp : MemLp E 2 μn := memLp_quadratureErrorCLM μ hk_meas hk_int n
  have hl1 := l1_norm_le_sqrt_measure_mul_l2_norm μn hE_memLp
  have hdiff_nn : 0 ≤ ∫ x, RKHS.kernel H x x 1 ∂μ - ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ := by
    have hnn : 0 ≤ ∫ x : Fin 1 → Ω,
        ‖RKHS.quadratureErrorCLM hμ x (fun _ ↦ ((1 : ℕ) : ℝ)⁻¹)‖ ^ 2
          ∂(Measure.pi fun _ : Fin 1 ↦ μ) := integral_nonneg fun _ ↦ sq_nonneg _
    rwa [integral_norm_quadratureErrorCLM_sq_uniform μ hk_meas hk_int zero_lt_one,
      Nat.cast_one, div_one] at hnn
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ abs_of_nonneg (norm_nonneg _)),
    measureReal_def, measure_univ, ENNReal.toReal_one, Real.sqrt_one, one_mul,
    show ‖hE_memLp.toLp E‖ = Real.sqrt (∫ x, E x ^ 2 ∂μn) by
      rw [← Real.sqrt_sq (norm_nonneg _), l2_norm_sq_eq_integral_sq],
    integral_norm_quadratureErrorCLM_sq_uniform μ hk_meas hk_int hn, Real.sqrt_div hdiff_nn] at hl1
  exact hl1
/-- Upper bound `κ_n^+(B_1(H); μ) ≤ √(∫ k(x, x) dμ - ∬ k(x, y) dμ dμ) / √n` on the Tchakaloff
quadrature width of the closed unit ball of a general RKHS with finite trace. -/
theorem tchakaloffWidth_rkhs_closedBall_le {n : ℕ} (hn : 0 < n) :
    tchakaloffWidth μ ((fun f : H ↦ (f : Ω → ℝ)) '' Metric.closedBall 0 1) n ≤
      Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ - ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ) /
        Real.sqrt n := by
  let μn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let hμ : H := rkhsMeanEmbedding μ H hk_meas hk_int
  let E : (Fin n → Ω) → ℝ := fun x ↦ ‖RKHS.quadratureErrorCLM hμ x (fun _ ↦ (n : ℝ)⁻¹)‖
  have hE_int : Integrable E μn :=
    (memLp_quadratureErrorCLM μ hk_meas hk_int n).integrable one_le_two
  have hex : ∃ x₀ : Fin n → Ω, E x₀ ≤ ∫ x, E x ∂μn := by
    by_contra! hall
    have hpos : 0 < ∫ x, (E x - ∫ y, E y ∂μn) ∂μn := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hall x).le)
        (hE_int.sub (integrable_const _)),
        show Function.support (fun x ↦ E x - ∫ y, E y ∂μn) = Set.univ by
          ext x; simp [sub_ne_zero, (hall x).ne']]
      simp
    rw [integral_sub hE_int (integrable_const _)] at hpos; simp at hpos
  obtain ⟨x₀, hx₀⟩ := hex
  refine tchakaloffWidth_le_of_quadrature
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) x₀ (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ ↦ by positivity) ?_
  rintro _ ⟨f, hf_ball, rfl⟩
  have herr : |∫ ω, (f : Ω → ℝ) ω ∂μ - ∑ j : Fin n, (n : ℝ)⁻¹ * (f : Ω → ℝ) (x₀ j)| ≤ E x₀ := by
    rw [show ∫ ω, (f : Ω → ℝ) ω ∂μ - ∑ j : Fin n, (n : ℝ)⁻¹ * (f : Ω → ℝ) (x₀ j) =
        RKHS.quadratureErrorCLM hμ x₀ (fun _ ↦ (n : ℝ)⁻¹) f by
      rw [RKHS.quadratureErrorCLM_apply, inner_rkhsMeanEmbedding]]
    exact ((RKHS.quadratureErrorCLM hμ x₀ (fun _ ↦ (n : ℝ)⁻¹)).le_opNorm f).trans
      (mul_le_of_le_one_right (norm_nonneg _)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hf_ball))
  exact herr.trans (hx₀.trans (integral_norm_quadratureErrorCLM_le μ hk_meas hk_int hn))
/-- For any general real RKHS on a probability space whose kernel is jointly measurable and has
finite trace, there exists `C > 0` with `κ_n^+(B_1(H); μ) ≤ C / √n` for all `n ≥ 1`. -/
theorem exists_pos_const_tchakaloffWidth_rkhs_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    tchakaloffWidth μ ((fun f : H ↦ (f : Ω → ℝ)) '' Metric.closedBall 0 1) n ≤ C / Real.sqrt n :=
  let C0 := Real.sqrt (∫ x, RKHS.kernel H x x 1 ∂μ - ∫ y, (∫ x, RKHS.kernel H x y 1 ∂μ) ∂μ)
  ⟨max 1 C0, by positivity, fun _ hn ↦
    (tchakaloffWidth_rkhs_closedBall_le μ hk_meas hk_int hn).trans
      (div_le_div_of_nonneg_right (le_max_right 1 C0) (Real.sqrt_nonneg _))⟩
end FiniteTrace
end GeneralRKHSMonteCarlo
end Papers.arxiv_2511_15425
