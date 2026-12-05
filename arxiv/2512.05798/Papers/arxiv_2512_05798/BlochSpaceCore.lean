module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Bloch Space Infrastructure (`Complex.DiskBlochSpace`)

Develops the Bloch space (`Complex.DiskBlochSpace`) polynomial, composition-operator, weighted
growth, linear-factor division, and odd-harmonic test-polynomial infrastructure on the open unit
disc `Metric.ball (0 : ℂ) 1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_05798.one_sub_sq_pos_of_mem`,
  `Papers.arxiv_2512_05798.norm_monomial_bloch_le_one`,
  `Papers.arxiv_2512_05798.ofPolynomialBloch`,
  `Papers.arxiv_2512_05798.diskBlochCompOp`,
  `Papers.arxiv_2512_05798.one_sub_sq_mul_norm_apply_le`,
  `Papers.arxiv_2512_05798.bddAbove_one_sub_sq_mul_norm_bloch`,
  `Papers.arxiv_2512_05798.exists_bloch_sub_eq_mul_sub`,
  `Papers.arxiv_2512_05798.blochPolyMulCLM`,
  `Papers.arxiv_2512_05798.blochOddHarmonicPoly`.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  Section 4 (lines 514–645) and Section 5 polynomial multiplier remark (line 801).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05798

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Real

/-! ### Elementary real and disc helpers -/

lemma one_sub_sq_pos_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

lemma mul_log_inv_le_two_sqrt {u : ℝ} (hu : 0 < u) :
    u * Real.log (1 / u) ≤ 2 * Real.sqrt u := by
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : (Real.sqrt u)⁻¹ ^ 2 = 1 / u := by
    rw [inv_pow, Real.sq_sqrt hu.le, one_div]
  have hlog : Real.log (1 / u) ≤ 2 * ((Real.sqrt u)⁻¹ - 1) := by
    rw [← hsq, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hs)]
  have hprod : u * ((Real.sqrt u)⁻¹ - 1) = Real.sqrt u - u := by
    calc u * ((Real.sqrt u)⁻¹ - 1)
        = (Real.sqrt u * Real.sqrt u) * ((Real.sqrt u)⁻¹ - 1) := by
          rw [Real.mul_self_sqrt hu.le]
      _ = Real.sqrt u - Real.sqrt u * Real.sqrt u := by field_simp [hs.ne']
      _ = Real.sqrt u - u := by rw [Real.mul_self_sqrt hu.le]
  have h1 := mul_le_mul_of_nonneg_left hlog hu.le
  nlinarith

/-! ### Bloch space monomials, polynomials, composition operators, growth, and factorization -/

/-- Every monomial $z \mapsto z^n$ has Bloch norm at most $1$ in `Complex.DiskBlochSpace`. -/
theorem norm_monomial_bloch_le_one (n : ℕ) : ‖DiskBlochSpace.monomial n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact DiskBlochSpace.norm_monomial_zero.le
  · rw [DiskBlochSpace.norm_le_iff,
      DiskBlochSpace.monomial_apply_of_mem n (mem_ball_self one_pos), zero_pow hn, norm_zero,
      sub_zero]
    intro z hz
    have heq : EqOn (DiskBlochSpace.monomial n) (fun w : ℂ ↦ w ^ n) (ball (0 : ℂ) 1) :=
      fun _ hw ↦ DiskBlochSpace.monomial_apply_of_mem n hw
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
    have hmaps : MapsTo (fun w : ℂ ↦ w ^ n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw) hn
    have hsp := (div_le_div_iff₀ (one_sub_sq_pos_of_mem (hmaps hz))
      (one_sub_sq_pos_of_mem hz)).mp
      (TauCeti.norm_deriv_div_one_sub_norm_sq_le (differentiable_pow n).differentiableOn hmaps hz)
    nlinarith [sq_nonneg ‖z ^ n‖]

lemma satisfiesBlochBound_eval_poly (P : Polynomial ℂ) :
    SatisfiesBlochBound (fun z : ℂ ↦ P.eval z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
    P.derivative.continuous.norm.continuousOn
  refine ⟨max M 0, fun z hz ↦ ?_⟩
  have h1 : ‖deriv (fun w : ℂ ↦ P.eval w) z‖ ≤ max M 0 := by
    rw [(P.hasDerivAt z).deriv]
    exact (hM ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left M 0)
  have h2 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  nlinarith [one_sub_sq_pos_of_mem hz, norm_nonneg (deriv (fun w : ℂ ↦ P.eval w) z)]

/-- Canonical embedding of complex polynomials into `Complex.DiskBlochSpace`. -/
noncomputable def ofPolynomialBloch (P : Polynomial ℂ) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (fun z : ℂ ↦ P.eval z)
    P.differentiable.differentiableOn (satisfiesBlochBound_eval_poly P)

/-- Definitional unfolding of `ofPolynomialBloch`. -/
lemma ofPolynomialBloch_def (P : Polynomial ℂ) :
    ofPolynomialBloch P = DiskBlochSpace.mkOfDifferentiableOn (fun z : ℂ ↦ P.eval z)
      P.differentiable.differentiableOn (satisfiesBlochBound_eval_poly P) := rfl

/-- Pointwise evaluation of `ofPolynomialBloch P` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma ofPolynomialBloch_apply_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofPolynomialBloch P z = P.eval z :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Complex derivative of `ofPolynomialBloch P` on `Metric.ball (0 : ℂ) 1`. -/
@[simp] lemma deriv_ofPolynomialBloch_of_mem (P : Polynomial ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (ofPolynomialBloch P) z = P.derivative.eval z := by
  rw [ofPolynomialBloch, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
    (P.hasDerivAt z).deriv]

/-- `ℂ`-linear embedding of `Polynomial ℂ` into `Complex.DiskBlochSpace`. -/
noncomputable def ofPolynomialBlochLM : Polynomial ℂ →ₗ[ℂ] DiskBlochSpace where
  toFun := ofPolynomialBloch
  map_add' P Q := DiskBlochSpace.ext_on_ball fun z hz ↦ by simp [hz]
  map_smul' c P := DiskBlochSpace.ext_on_ball fun z hz ↦ by simp [hz]

/-- Pointwise agreement of `ofPolynomialBlochLM` with `ofPolynomialBloch`. -/
@[simp, grind =] lemma ofPolynomialBlochLM_apply (P : Polynomial ℂ) :
    ofPolynomialBlochLM P = ofPolynomialBloch P := rfl

/-- Monomial expansion of `ofPolynomialBloch P` in `Complex.DiskBlochSpace`. -/
lemma ofPolynomialBloch_eq_sum_monomial (P : Polynomial ℂ) :
    ofPolynomialBloch P =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • DiskBlochSpace.monomial k := by
  refine DiskBlochSpace.ext_on_ball fun z hz ↦ ?_
  have heval : ∀ s : Finset ℕ,
      (∑ k ∈ s, P.coeff k • DiskBlochSpace.monomial k) z =
        ∑ k ∈ s, P.coeff k * z ^ k := fun s ↦ by
    have hs := map_sum (DiskBlochSpace.evalCLM hz)
      (fun k ↦ P.coeff k • DiskBlochSpace.monomial k) s
    simpa only [DiskBlochSpace.evalCLM_apply, map_smul, DiskBlochSpace.monomial_apply_of_mem _ hz,
      smul_eq_mul] using hs
  rw [ofPolynomialBloch_apply_of_mem P hz, heval, Polynomial.eval_eq_sum_range]

lemma comp_weight_le_seminorm {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ f (φ w)) z‖ ≤
      (1 - ‖φ z‖ ^ 2) * ‖deriv f (φ z)‖ := by
  have hdφ := hφ.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))
  rw [show deriv (fun w ↦ f (φ w)) z = deriv f (φ z) * deriv φ z from
    (hdf.hasDerivAt.comp z hdφ.hasDerivAt).deriv, norm_mul]
  have hsp := (div_le_div_iff₀ (one_sub_sq_pos_of_mem (hmaps hz))
    (one_sub_sq_pos_of_mem hz)).mp (TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ hmaps hz)
  nlinarith [norm_nonneg (deriv f (φ z))]

/-- Underlying function in `Complex.DiskBlochSpace` obtained by precomposing `f` with a
holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskBlochCompFun {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : DiskBlochSpace) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (fun w ↦ f (φ w)) (f.differentiableOn.comp hφ hmaps)
    ⟨f.seminorm, fun _z hz ↦ (comp_weight_le_seminorm hφ hmaps f hz).trans
      (f.one_sub_sq_mul_norm_deriv_le_seminorm (hmaps hz))⟩

lemma diskBlochCompFun_apply_of_mem {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskBlochCompFun hφ hmaps f z = f (φ z) :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Bounded composition operator $C_\varphi : \mathcal{B} \to \mathcal{B}$,
$f \mapsto f \circ \varphi$, for any holomorphic self-map $\varphi$ of `Metric.ball (0 : ℂ) 1`. -/
noncomputable def diskBlochCompOp {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    DiskBlochSpace →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous
    { toFun := diskBlochCompFun hφ hmaps
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [diskBlochCompFun_apply_of_mem hφ hmaps _ hz, DiskBlochSpace.add_apply]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [diskBlochCompFun_apply_of_mem hφ hmaps _ hz, RingHom.id_apply,
          DiskBlochSpace.smul_apply] }
    (2 + (1 / 2 : ℝ) * Real.log ((1 + ‖φ 0‖) / (1 - ‖φ 0‖))) fun f ↦ by
      have h0 : φ 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self one_pos)
      have hf0 := f.norm_apply_le_log_mul_norm h0
      have hsem : (diskBlochCompFun hφ hmaps f).seminorm ≤ f.seminorm :=
        (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
          have heq : EqOn (diskBlochCompFun hφ hmaps f) (fun w ↦ f (φ w)) (ball (0 : ℂ) 1) :=
            fun w hw ↦ diskBlochCompFun_apply_of_mem hφ hmaps f hw
          rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
          exact (comp_weight_le_seminorm hφ hmaps f hz).trans
            (f.one_sub_sq_mul_norm_deriv_le_seminorm (hmaps hz))
      have hfn : f.seminorm ≤ ‖f‖ := by
        rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm]; linarith [norm_nonneg (f 0)]
      change ‖diskBlochCompFun hφ hmaps f‖ ≤ _
      rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
        diskBlochCompFun_apply_of_mem hφ hmaps f (mem_ball_self one_pos)]
      linarith

/-- Pointwise evaluation of `diskBlochCompOp hφ hmaps f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma diskBlochCompOp_apply_of_mem {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskBlochCompOp hφ hmaps f z = f (φ z) :=
  diskBlochCompFun_apply_of_mem hφ hmaps f hz

/-- The Bloch seminorm is contracted by every holomorphic self-map composition operator. -/
theorem seminorm_diskBlochCompOp_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (f : DiskBlochSpace) :
    (diskBlochCompOp hφ hmaps f).seminorm ≤ f.seminorm :=
  (DiskBlochSpace.seminorm_le_iff _).mpr fun z hz ↦ by
    have heq : EqOn (diskBlochCompOp hφ hmaps f) (fun w ↦ f (φ w)) (ball (0 : ℂ) 1) :=
      fun w hw ↦ diskBlochCompOp_apply_of_mem hφ hmaps f hw
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)]
    exact (comp_weight_le_seminorm hφ hmaps f hz).trans
      (f.one_sub_sq_mul_norm_deriv_le_seminorm (hmaps hz))

/-- Explicit weighted growth inequality $(1 - |z|^2)|f(z)| \le 2 \|f\|_{\mathcal{B}}$ on
`Metric.ball (0 : ℂ) 1` for every `f : Complex.DiskBlochSpace`. -/
theorem one_sub_sq_mul_norm_apply_le (f : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 2 * ‖f‖ := by
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hquot : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  set s : ℝ := Real.sqrt ((1 + r) / (1 - r))
  have hs : 0 < s := Real.sqrt_pos.mpr hquot
  have hlog : Real.log ((1 + r) / (1 - r)) ≤ 2 * (s - 1) := by
    rw [← Real.sq_sqrt hquot.le, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs]
  have hfac : (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) ≤ 2 := by
    have hle1 : (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) ≤
        (1 - r ^ 2) * s := by nlinarith [one_sub_sq_pos_of_mem hz]
    have hsq : ((1 - r ^ 2) * s) ^ 2 ≤ 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hquot.le]
      have hsimp : (1 - r ^ 2) ^ 2 * ((1 + r) / (1 - r)) = (1 + r) ^ 2 * (1 - r ^ 2) := by
        field_simp [show 1 - r ≠ 0 by linarith]; ring
      rw [hsimp]
      nlinarith [sq_nonneg r]
    exact hle1.trans (by nlinarith [one_sub_sq_pos_of_mem hz])
  have hfz := mul_le_mul_of_nonneg_left (f.norm_apply_le_log_mul_norm hz)
    (one_sub_sq_pos_of_mem hz).le
  nlinarith [norm_nonneg f]

/-- For every `f : Complex.DiskBlochSpace`, the weighted values `(1 - ‖z‖ ^ 2) * ‖f z‖` are
bounded above on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_one_sub_sq_mul_norm_bloch (f : DiskBlochSpace) :
    BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦ (1 - ‖(z : ℂ)‖ ^ 2) * ‖f z‖) :=
  ⟨2 * ‖f‖, by rintro _ ⟨z, rfl⟩; exact one_sub_sq_mul_norm_apply_le f z.2⟩

/-- Existential form of the weighted growth bound `(1 - ‖z‖ ^ 2) * ‖f z‖ ≤ C` on
`Metric.ball (0 : ℂ) 1` for `f : Complex.DiskBlochSpace`. -/
theorem exists_one_sub_sq_mul_norm_le_bloch (f : DiskBlochSpace) :
    ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ C :=
  ⟨2 * ‖f‖, fun _ hz ↦ one_sub_sq_mul_norm_apply_le f hz⟩

/-- Vanishing boundary limit $(1 - |z|^2)|f(z)| \to 0$ as $|z| \to 1^-$ for every Bloch function
`f : Complex.DiskBlochSpace`. -/
theorem tendsto_one_sub_sq_mul_norm_bloch (f : DiskBlochSpace) :
    ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      (1 - ‖z‖ ^ 2) * ‖f z‖ < ε := by
  intro ε hε
  let M : ℝ := 5 * ‖f‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min (1 / 2) ((ε / (2 * M)) ^ 2)
  have hδ : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε (by positivity)))
  refine ⟨1 - δ, by linarith, fun z hz hrz ↦ ?_⟩
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hu : 0 < 1 - r := by linarith
  have huδ : 1 - r ≤ δ := by linarith
  have hlog1 : Real.log ((1 + r) / (1 - r)) ≤ 1 + Real.log (1 / (1 - r)) := by
    rw [div_eq_mul_one_div, Real.log_mul (by linarith) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)]
  have hbd1 : (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) ≤
      5 * Real.sqrt (1 - r) := by
    have hmul := mul_log_inv_le_two_sqrt hu
    have hsq1 : 1 - r ≤ Real.sqrt (1 - r) := by
      have : Real.sqrt (1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h2 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (1 - r))
      rwa [Real.mul_self_sqrt hu.le, mul_one] at h2
    have hfac : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    have hsub : 1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ≤
        3 / 2 + (1 / 2 : ℝ) * Real.log (1 / (1 - r)) := by linarith
    have hstep1 : (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) ≤
        (1 + r) * ((3 / 2 : ℝ) * (1 - r) + (1 / 2 : ℝ) * ((1 - r) * Real.log (1 / (1 - r)))) := by
      rw [hfac]
      calc (1 + r) * (1 - r) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))
          ≤ (1 + r) * (1 - r) * (3 / 2 + (1 / 2 : ℝ) * Real.log (1 / (1 - r))) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = (1 + r) * ((3 / 2 : ℝ) * (1 - r) +
              (1 / 2 : ℝ) * ((1 - r) * Real.log (1 / (1 - r)))) := by ring
    have hstep2 : (3 / 2 : ℝ) * (1 - r) + (1 / 2 : ℝ) * ((1 - r) * Real.log (1 / (1 - r))) ≤
        5 / 2 * Real.sqrt (1 - r) := by linarith
    calc (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))
        ≤ (1 + r) * (5 / 2 * Real.sqrt (1 - r)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith))
      _ ≤ 2 * (5 / 2 * Real.sqrt (1 - r)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 5 * Real.sqrt (1 - r) := by ring
  have hsqrt_le : Real.sqrt (1 - r) ≤ ε / (2 * M) := by
    have hle : 1 - r ≤ (ε / (2 * M)) ^ 2 := huδ.trans (min_le_right _ _)
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  calc (1 - r ^ 2) * ‖f z‖
      ≤ (1 - r ^ 2) * (1 + (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) * ‖f‖ := by
        have := mul_le_mul_of_nonneg_left (f.norm_apply_le_log_mul_norm hz)
          (one_sub_sq_pos_of_mem hz).le
        linarith
    _ ≤ 5 * Real.sqrt (1 - r) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hbd1 (norm_nonneg f)
    _ ≤ M * (ε / (2 * M)) := by
        have : 5 * ‖f‖ ≤ M := by dsimp [M]; linarith
        nlinarith [norm_nonneg f, Real.sqrt_nonneg (1 - r)]
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

/-- Linear-factor division in `Complex.DiskBlochSpace`: for every `f : Complex.DiskBlochSpace` and
`w ∈ Metric.ball (0 : ℂ) 1`, there exists `g : Complex.DiskBlochSpace` such that
`f z - f w = (z - w) * g z` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_bloch_sub_eq_mul_sub (f : DiskBlochSpace) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ∃ g : DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, f z - f w = (z - w) * g z := by
  have hg_diff : DifferentiableOn ℂ (dslope f w) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw)).mpr f.differentiableOn
  set δ : ℝ := (1 - ‖w‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hw]
  have hsub : closedBall w δ ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hzw : ‖z - w‖ ≤ δ := mem_closedBall_iff_norm.mp hz
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa using norm_add_le (z - w) w
    dsimp [δ] at hzw; linarith [mem_ball_zero_iff.mp hw]
  have hg'_cont : ContinuousOn (fun z ↦ ‖deriv (dslope f w) z‖) (closedBall w δ) :=
    ((hg_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hsub).norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall w δ).bddAbove_image hg'_cont
  let M₂ : ℝ := (4 * ‖f‖ + 2 * ‖f w‖) / δ ^ 2
  have hg_bloch : SatisfiesBlochBound (dslope f w) := by
    refine ⟨max (max M₁ 0) M₂, fun z hz ↦ ?_⟩
    by_cases hzc : z ∈ closedBall w δ
    · have h1 : ‖deriv (dslope f w) z‖ ≤ max M₁ 0 :=
        (hM₁ ⟨z, hzc, rfl⟩).trans (le_max_left M₁ 0)
      have h2 : (1 - ‖z‖ ^ 2) * ‖deriv (dslope f w) z‖ ≤ max M₁ 0 := by
        nlinarith [one_sub_sq_pos_of_mem hz, sq_nonneg ‖z‖, norm_nonneg (deriv (dslope f w) z)]
      exact h2.trans (le_max_left _ _)
    · have hzw_gt : δ < ‖z - w‖ := not_le.mp (mt mem_closedBall_iff_norm.mpr hzc)
      have hzw_ne : z - w ≠ 0 := norm_pos_iff.mp (hδ.trans hzw_gt)
      have hd_eq : deriv (dslope f w) z =
          (deriv f z * (z - w) - (f z - f w)) / (z - w) ^ 2 := by
        have heq : dslope f w =ᶠ[𝓝 z] fun u ↦ (f u - f w) / (u - w) := by
          filter_upwards [isOpen_ne.mem_nhds (sub_ne_zero.mp hzw_ne)] with u hu
          rw [dslope_of_ne f hu, slope_def_field]
        rw [heq.deriv_eq]
        have hd_rat : HasDerivAt (fun u : ℂ ↦ (f u - f w) / (u - w))
            ((deriv f z * (z - w) - (f z - f w) * 1) / (z - w) ^ 2) z :=
          ((f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const
            (f w)).div ((hasDerivAt_id z).sub_const w) hzw_ne
        simpa [mul_one] using hd_rat.deriv
      have hzw_le : ‖z - w‖ ≤ 2 := by
        have := norm_sub_le z w
        linarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw]
      have hnum : (1 - ‖z‖ ^ 2) * ‖deriv f z * (z - w) - (f z - f w)‖ ≤
          4 * ‖f‖ + 2 * ‖f w‖ := by
        have htri1 : ‖deriv f z * (z - w) - (f z - f w)‖ ≤
            ‖deriv f z‖ * ‖z - w‖ + ‖f z‖ + ‖f w‖ := by
          have h1 := norm_sub_le (deriv f z * (z - w)) (f z - f w)
          have h2 := norm_sub_le (f z) (f w)
          rw [norm_mul] at h1; linarith
        have h1ms_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
        have h1ms_pos : 0 ≤ 1 - ‖z‖ ^ 2 := (one_sub_sq_pos_of_mem hz).le
        calc (1 - ‖z‖ ^ 2) * ‖deriv f z * (z - w) - (f z - f w)‖
            ≤ (1 - ‖z‖ ^ 2) * (‖deriv f z‖ * 2 + ‖f z‖ + ‖f w‖) := by
              refine mul_le_mul_of_nonneg_left ?_ h1ms_pos
              nlinarith [norm_nonneg (deriv f z)]
          _ = 2 * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) + (1 - ‖z‖ ^ 2) * ‖f z‖ +
                (1 - ‖z‖ ^ 2) * ‖f w‖ := by ring
          _ ≤ 2 * ‖f‖ + 2 * ‖f‖ + 1 * ‖f w‖ := by
              nlinarith [f.one_sub_sq_mul_norm_deriv_le hz,
                one_sub_sq_mul_norm_apply_le f hz, norm_nonneg (f w)]
          _ ≤ 4 * ‖f‖ + 2 * ‖f w‖ := by linarith [norm_nonneg (f w)]
      have hden : δ ^ 2 ≤ ‖(z - w) ^ 2‖ := by
        rw [norm_pow]; nlinarith
      have hquot : (1 - ‖z‖ ^ 2) * ‖deriv (dslope f w) z‖ ≤ M₂ := by
        rw [hd_eq, norm_div, ← mul_div_assoc]
        exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ) hden).trans'
          (div_le_div_of_nonneg_right hnum (by positivity))
      exact hquot.trans (le_max_right _ _)
  refine ⟨DiskBlochSpace.mkOfDifferentiableOn (dslope f w) hg_diff hg_bloch, fun z hz ↦ ?_⟩
  rw [DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz]
  simpa [smul_eq_mul] using (sub_smul_dslope f w z).symm

lemma blochPolyMul_weight_bound (P : Polynomial ℂ) (f : DiskBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ P.eval w * f w) z‖ ≤
      (2 * max (sSup ((fun w : ℂ ↦ ‖P.derivative.eval w‖) '' closedBall (0 : ℂ) 1)) 0 +
        max (sSup ((fun w : ℂ ↦ ‖P.eval w‖) '' closedBall (0 : ℂ) 1)) 0) * ‖f‖ := by
  have hM₀_bd : ‖P.eval z‖ ≤
      max (sSup ((fun w : ℂ ↦ ‖P.eval w‖) '' closedBall (0 : ℂ) 1)) 0 :=
    (le_csSup ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image P.continuous.norm.continuousOn)
      ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left _ _)
  have hM₁_bd : ‖P.derivative.eval z‖ ≤
      max (sSup ((fun w : ℂ ↦ ‖P.derivative.eval w‖) '' closedBall (0 : ℂ) 1)) 0 :=
    (le_csSup ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      P.derivative.continuous.norm.continuousOn)
      ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left _ _)
  have hdf := f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
  have hmuld : deriv (fun w ↦ P.eval w * f w) z =
      P.derivative.eval z * f z + P.eval z * deriv f z :=
    ((P.hasDerivAt z).mul hdf.hasDerivAt).deriv
  rw [hmuld]
  have htri : ‖P.derivative.eval z * f z + P.eval z * deriv f z‖ ≤
      ‖P.derivative.eval z‖ * ‖f z‖ + ‖P.eval z‖ * ‖deriv f z‖ := by
    simpa [norm_mul] using norm_add_le (P.derivative.eval z * f z) (P.eval z * deriv f z)
  have h1ms := (one_sub_sq_pos_of_mem hz).le
  calc (1 - ‖z‖ ^ 2) * ‖P.derivative.eval z * f z + P.eval z * deriv f z‖
      ≤ (1 - ‖z‖ ^ 2) * (‖P.derivative.eval z‖ * ‖f z‖ + ‖P.eval z‖ * ‖deriv f z‖) :=
        mul_le_mul_of_nonneg_left htri h1ms
    _ = ‖P.derivative.eval z‖ * ((1 - ‖z‖ ^ 2) * ‖f z‖) +
          ‖P.eval z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by ring
    _ ≤ max (sSup ((fun w : ℂ ↦ ‖P.derivative.eval w‖) '' closedBall (0 : ℂ) 1)) 0 * (2 * ‖f‖) +
          max (sSup ((fun w : ℂ ↦ ‖P.eval w‖) '' closedBall (0 : ℂ) 1)) 0 * ‖f‖ :=
        add_le_add
          (mul_le_mul hM₁_bd (one_sub_sq_mul_norm_apply_le f hz)
            (mul_nonneg h1ms (norm_nonneg _)) (le_max_right _ _))
          (mul_le_mul hM₀_bd (f.one_sub_sq_mul_norm_deriv_le hz)
            (mul_nonneg h1ms (norm_nonneg _)) (le_max_right _ _))
    _ = (2 * max (sSup ((fun w : ℂ ↦ ‖P.derivative.eval w‖) '' closedBall (0 : ℂ) 1)) 0 +
          max (sSup ((fun w : ℂ ↦ ‖P.eval w‖) '' closedBall (0 : ℂ) 1)) 0) * ‖f‖ := by ring

/-- Underlying element of `Complex.DiskBlochSpace` obtained by multiplying `f` pointwise on
`Metric.ball (0 : ℂ) 1` by a complex polynomial `P`. -/
noncomputable def blochPolyMulFun (P : Polynomial ℂ) (f : DiskBlochSpace) :
    DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (fun z ↦ P.eval z * f z)
    (P.differentiable.differentiableOn.mul f.differentiableOn)
    ⟨_, fun _ hz ↦ blochPolyMul_weight_bound P f hz⟩

lemma blochPolyMulFun_apply_of_mem (P : Polynomial ℂ) (f : DiskBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochPolyMulFun P f z = P.eval z * f z :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Bounded linear multiplication operator $M_P : \mathcal{B} \to \mathcal{B}$, $f \mapsto P f$,
induced by a complex polynomial $P \in \mathbb{C}[z]$. -/
noncomputable def blochPolyMulCLM (P : Polynomial ℂ) : DiskBlochSpace →L[ℂ] DiskBlochSpace :=
  let M₀ : ℝ := max (sSup ((fun z : ℂ ↦ ‖P.eval z‖) '' closedBall (0 : ℂ) 1)) 0
  let M₁ : ℝ := max (sSup ((fun z : ℂ ↦ ‖P.derivative.eval z‖) '' closedBall (0 : ℂ) 1)) 0
  have hM₀_0 : ‖P.eval 0‖ ≤ M₀ :=
    (le_csSup ((isCompact_closedBall (0 : ℂ) 1).bddAbove_image P.continuous.norm.continuousOn)
      ⟨0, ball_subset_closedBall (mem_ball_self one_pos), rfl⟩).trans (le_max_left _ _)
  LinearMap.mkContinuous
    { toFun := blochPolyMulFun P
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [blochPolyMulFun_apply_of_mem P _ hz, DiskBlochSpace.add_apply, mul_add]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp only [blochPolyMulFun_apply_of_mem P _ hz, RingHom.id_apply,
          DiskBlochSpace.smul_apply, mul_left_comm] }
    (2 * M₁ + 2 * M₀) fun f ↦ by
      change ‖blochPolyMulFun P f‖ ≤ _
      rw [DiskBlochSpace.norm_le_iff]
      intro z hz
      have heq : EqOn (blochPolyMulFun P f) (fun w ↦ P.eval w * f w) (ball (0 : ℂ) 1) :=
        fun w hw ↦ blochPolyMulFun_apply_of_mem P f hw
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩),
        blochPolyMulFun_apply_of_mem P f (mem_ball_self one_pos), norm_mul]
      have h0 : ‖P.eval 0‖ * ‖f 0‖ ≤ M₀ * ‖f‖ :=
        mul_le_mul hM₀_0 f.norm_apply_zero_le (norm_nonneg _) (le_max_right _ _)
      linarith [blochPolyMul_weight_bound P f hz]

/-- Pointwise evaluation of `blochPolyMulCLM P f` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma blochPolyMulCLM_apply_of_mem (P : Polynomial ℂ) (f : DiskBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochPolyMulCLM P f z = P.eval z * f z :=
  blochPolyMulFun_apply_of_mem P f hz

/-- Every complex polynomial multiplies `Complex.DiskBlochSpace` into itself. -/
theorem exists_bloch_eq_eval_poly_mul (P : Polynomial ℂ) (f : DiskBlochSpace) :
    ∃ g : DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, g z = P.eval z * f z :=
  ⟨blochPolyMulCLM P f, fun _ hz ↦ blochPolyMulCLM_apply_of_mem P f hz⟩

/-- Odd-harmonic test polynomial
$p_n(z) = \sum_{k = 0}^{n - 1} \frac{(\overline{c} z)^{2k + 1}}{2k + 1}$
centered at a boundary parameter $c \in \mathbb{C}$. -/
noncomputable def blochOddHarmonicPoly (c : ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range n,
    Polynomial.C ((star c) ^ (2 * k + 1) / (2 * k + 1 : ℂ)) * Polynomial.X ^ (2 * k + 1)

/-- Definitional unfolding of `blochOddHarmonicPoly`. -/
lemma blochOddHarmonicPoly_def (c : ℂ) (n : ℕ) :
    blochOddHarmonicPoly c n = ∑ k ∈ Finset.range n,
      Polynomial.C ((star c) ^ (2 * k + 1) / (2 * k + 1 : ℂ)) * Polynomial.X ^ (2 * k + 1) :=
  rfl

/-- Evaluation of `blochOddHarmonicPoly c n` at the origin vanishes. -/
@[simp] lemma eval_zero_blochOddHarmonicPoly (c : ℂ) (n : ℕ) :
    (blochOddHarmonicPoly c n).eval 0 = 0 := by
  rw [blochOddHarmonicPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- Uniform Bloch-norm bound `‖ofPolynomialBloch (blochOddHarmonicPoly c n)‖ ≤ 1` for every
unimodular point `c ∈ Metric.sphere (0 : ℂ) 1` and `n : ℕ`. -/
theorem norm_ofPolynomialBloch_blochOddHarmonicPoly_le_one {c : ℂ}
    (hc : c ∈ sphere (0 : ℂ) 1) (n : ℕ) :
    ‖ofPolynomialBloch (blochOddHarmonicPoly c n)‖ ≤ 1 := by
  have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  rw [DiskBlochSpace.norm_le_iff,
    ofPolynomialBloch_apply_of_mem _ (mem_ball_self one_pos),
    eval_zero_blochOddHarmonicPoly, norm_zero, sub_zero]
  intro z hz
  rw [deriv_ofPolynomialBloch_of_mem _ hz]
  have hderiv : (blochOddHarmonicPoly c n).derivative.eval z =
      ∑ k ∈ Finset.range n, (star c) ^ (2 * k + 1) * z ^ (2 * k) := by
    rw [blochOddHarmonicPoly_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2k1 : (2 * k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel]
    push_cast
    field_simp [h2k1]
  rw [hderiv]
  have hsum_le : ‖∑ k ∈ Finset.range n, (star c) ^ (2 * k + 1) * z ^ (2 * k)‖ ≤
      ∑ k ∈ Finset.range n, (‖z‖ ^ 2) ^ k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, norm_pow, norm_star, hc1, one_pow, one_mul, norm_pow, pow_mul]
  have hgeom : (1 - ‖z‖ ^ 2) * (∑ k ∈ Finset.range n, (‖z‖ ^ 2) ^ k) =
      1 - (‖z‖ ^ 2) ^ n := by
    simpa [mul_comm] using geom_sum_mul_neg (‖z‖ ^ 2) n
  nlinarith [mul_le_mul_of_nonneg_left hsum_le (one_sub_sq_pos_of_mem hz).le,
    pow_nonneg (sq_nonneg ‖z‖) n]

/-- Divergence of `‖(blochOddHarmonicPoly c n).eval c‖` to `+∞` as `n → ∞` for every unimodular
point `c ∈ Metric.sphere (0 : ℂ) 1`. -/
theorem tendsto_norm_eval_blochOddHarmonicPoly_atTop {c : ℂ}
    (hc : c ∈ sphere (0 : ℂ) 1) :
    Tendsto (fun n : ℕ ↦ ‖(blochOddHarmonicPoly c n).eval c‖) atTop atTop := by
  have hc1 : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  have hcc : star c * c = 1 := by
    rw [star_def, Complex.conj_mul', hc1, Complex.ofReal_one, one_pow]
  have heval : ∀ n : ℕ, ‖(blochOddHarmonicPoly c n).eval c‖ =
      ∑ k ∈ Finset.range n, (1 / (2 * k + 1 : ℝ)) := fun n ↦ by
    have hval : (blochOddHarmonicPoly c n).eval c =
        ((∑ k ∈ Finset.range n, (1 / (2 * k + 1 : ℝ)) : ℝ) : ℂ) := by
      rw [blochOddHarmonicPoly_def, ← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, div_mul_eq_mul_div, ← mul_pow, hcc, one_pow]
      push_cast; rfl
    rw [hval, Complex.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
  simp_rw [heval]
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hk2 : (0 : ℝ) < 2 * k + 1 := by positivity
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) hk2]
  linarith

end Papers.arxiv_2512_05798
