module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2501_13695.CompleteMonotonicity
public import Papers.arxiv_2501_13695.GaussianIntegral
public import Papers.arxiv_2501_13695.MatrixTraceAndDet
public import Papers.arxiv_2501_13695.SimplicialBernstein

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Section 4 Complete Monotonicity Examples and Gaussian Determinant Laplace Representation

Formalization of the remaining Section 4 results of Constantin P. Niculescu, *Old and New on
Strongly Subadditive/Superadditive Functions* (`arXiv:2501.13695`), under standard Lean axioms:

- **Iterated finite-difference bridge** (`eq_cm_differences`):
  `iteratedBackDiff_nonneg_of_isCompletelyMonotoneOnCone` and
  `iteratedBackDiff_nonneg_of_isCompletelyMonotoneOnClosureCone`.
- **Example 1 full characterization** (Scott–Sokal, Ex. 2.5):
  `one_add_mul_exp_neg_rpow_isCompletelyMonotone_iff`, showing that for `0 < a`,
  `x ↦ (1 + a * Real.exp (-x)) ^ β` is completely monotone on `[0, ∞)` if and only if `β ∈ ℕ`.
- **Gaussian determinant Laplace representation and strong superadditivity**:
  the open positive definite cone `selfAdjointPosDefCone`, its closure
  `closure_selfAdjointPosDefCone_eq`, the explicit Borel probability measure
  `gaussianDetLaplaceMeasure n k` giving `det_one_add_rpow_neg_half_mul_nat_eq_laplace`,
  complete monotonicity `det_one_add_rpow_neg_half_mul_nat_isCompletelyMonotoneOnClosureCone`,
  and strong superadditivity `det_one_add_rpow_neg_half_mul_nat_sub_one_isStronglySuperadditiveOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13695

open Filter Set Topology MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator NNReal ENNReal MeasureTheory

/-! ### 1. Iterated Finite-Difference Characterization Bridge -/

section IteratedDiffBridge

/-- **Equation (`eq_cm_differences`, open-cone form)**: every function completely monotone on an
open convex cone `C` has nonnegative iterated backward differences along step vectors in `C`. -/
theorem iteratedBackDiff_nonneg_of_isCompletelyMonotoneOnCone {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) {f : V → ℝ} (hf : IsCompletelyMonotoneOnCone C f)
    {vs : List V} (hvs : ∀ v ∈ vs, v ∈ (C : Set V)) {x : V} (hx : x ∈ (C : Set V)) :
    0 ≤ iteratedBackDiff vs f x :=
  iteratedBackDiff_nonneg_of_cone_deriv hopen hf.1 hf.2.1 hf.2.2 hvs hx

/-- **Equation (`eq_cm_differences`, closure-cone form)**: every function completely monotone on the
closure of a nonempty open convex cone `C` has nonnegative iterated backward differences along step
vectors in `closure C`. -/
theorem iteratedBackDiff_nonneg_of_isCompletelyMonotoneOnClosureCone {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty) {f : V → ℝ}
    (hf : IsCompletelyMonotoneOnClosureCone C f)
    {vs : List V} (hvs : ∀ v ∈ vs, v ∈ closure (C : Set V))
    {x : V} (hx : x ∈ closure (C : Set V)) :
    0 ≤ iteratedBackDiff vs f x :=
  iteratedBackDiff_nonneg_on_closure hopen hne hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 hvs hx

private lemma hasDerivAt_iteratedBackDiff_line {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) {g : V → ℝ} (hg : DifferentiableOn ℝ g (C : Set V))
    (u : V) :
    ∀ (vs : List V), (∀ w ∈ vs, w ∈ (C : Set V)) → ∀ y ∈ (C : Set V),
      HasDerivAt (fun t : ℝ ↦ iteratedBackDiff vs g (y + t • u))
        (-(iteratedBackDiff vs (fun z ↦ -fderiv ℝ g z u) y)) 0 := by
  intro vs
  induction vs with
  | nil =>
    intro _ y hy
    simp only [iteratedBackDiff_nil, neg_neg]
    have hdiff : DifferentiableAt ℝ g y := hg.differentiableAt (hopen.mem_nhds hy)
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    have hfd : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • u) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  | cons w ws ih =>
    intro hvs y hy
    have hw : w ∈ (C : Set V) := hvs w List.mem_cons_self
    have hws : ∀ w' ∈ ws, w' ∈ (C : Set V) := fun w' hw' ↦ hvs w' (List.mem_cons_of_mem w hw')
    have h1 := ih hws y hy
    have h2 := ih hws (y + w) (C.add_mem hy hw)
    have hsub := h1.sub h2
    have hfun : (fun t : ℝ ↦ iteratedBackDiff (w :: ws) g (y + t • u)) =
        fun t : ℝ ↦
          iteratedBackDiff ws g (y + t • u) - iteratedBackDiff ws g (y + w + t • u) := by
      ext t
      simp only [iteratedBackDiff_cons, add_right_comm y (t • u) w]
    rw [hfun]
    convert hsub using 1
    simp only [iteratedBackDiff_cons]
    ring

/-- **Equation (`eq_cm_differences`, converse on an open convex cone)**: if `f` is smooth on an
open convex cone `C` and all iterated backward differences along step vectors in `C` are
nonnegative on `C`, then `f` is completely monotone on `C`. -/
theorem isCompletelyMonotoneOnCone_of_iteratedBackDiff_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) {f : V → ℝ} (hsm : ContDiffOn ℝ ∞ f (C : Set V))
    (hdiff : ∀ (vs : List V), (∀ v ∈ vs, v ∈ (C : Set V)) →
      ∀ x ∈ (C : Set V), 0 ≤ iteratedBackDiff vs f x) :
    IsCompletelyMonotoneOnCone C f := by
  have hmain : ∀ (k : ℕ) (g : V → ℝ),
      ContDiffOn ℝ ∞ g (C : Set V) →
      (∀ (vs : List V), vs.length = k → (∀ w ∈ vs, w ∈ (C : Set V)) →
        ∀ x ∈ (C : Set V), 0 ≤ iteratedBackDiff vs g x) →
      ∀ x ∈ (C : Set V), ∀ v : Fin k → V, (∀ i, v i ∈ (C : Set V)) →
        0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k g x v := by
    intro k
    induction k with
    | zero =>
      intro g _ hg_diff x hx v _
      simpa only [pow_zero, one_mul, iteratedFDeriv_zero_apply, iteratedBackDiff_nil] using
        hg_diff [] rfl (by simp) x hx
    | succ k ih =>
      intro g hg_sm hg_diff x hx v hv
      let u : V := v (Fin.last k)
      have hu : u ∈ (C : Set V) := hv (Fin.last k)
      let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.apply ℝ ℝ u)
      let h : V → ℝ := fun y ↦ -fderiv ℝ g y u
      have hh_eq : h = L ∘ fderiv ℝ g := by
        ext y
        simp [h, L]
      have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ g) (C : Set V) :=
        hg_sm.fderiv_of_isOpen hopen (by simp)
      have hh_sm : ContDiffOn ℝ ∞ h (C : Set V) := by
        rw [hh_eq]
        exact L.contDiff.comp_contDiffOn hfd_sm
      have hg_diffOn : DifferentiableOn ℝ g (C : Set V) :=
        hg_sm.differentiableOn (by simp)
      have hh_diff : ∀ (vs : List V), vs.length = k → (∀ w ∈ vs, w ∈ (C : Set V)) →
          ∀ y ∈ (C : Set V), 0 ≤ iteratedBackDiff vs h y := by
        intro vs hlen hvs y hy
        have hd := hasDerivAt_iteratedBackDiff_line hopen hg_diffOn u vs hvs y hy
        have htend : Tendsto (fun t : ℝ ↦ -(t⁻¹ • (iteratedBackDiff vs g (y + (0 + t) • u) -
            iteratedBackDiff vs g (y + (0 : ℝ) • u)))) (𝓝[>] (0 : ℝ))
            (𝓝 (iteratedBackDiff vs h y)) := by
          simpa only [neg_neg] using hd.tendsto_slope_zero_right.neg
        refine ge_of_tendsto htend ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hstep := hg_diff ((t • u) :: vs) (by simp [hlen])
          (by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact C.smul_mem ht_pos hu
            · exact hvs w hw')
          y hy
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul, iteratedBackDiff_cons] at hstep ⊢
        have hnonneg : 0 ≤ t⁻¹ * (iteratedBackDiff vs g y - iteratedBackDiff vs g (y + t • u)) :=
          mul_nonneg (inv_nonneg.mpr ht_pos.le) hstep
        linarith
      have hih := ih h hh_sm hh_diff x hx (Fin.init v) (fun i ↦ hv (Fin.castSucc i))
      have hcomp : iteratedFDeriv ℝ k h x (Fin.init v) = -iteratedFDeriv ℝ (k + 1) g x v := by
        rw [hh_eq, L.iteratedFDeriv_comp_left (hfd_sm.contDiffAt (hopen.mem_nhds hx))
          (by exact_mod_cast le_top)]
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          L, neg_apply, ContinuousLinearMap.apply_apply,
          iteratedFDeriv_succ_apply_right, u]
      rw [hcomp] at hih
      rw [pow_succ]
      linarith
  refine ⟨fun x hx ↦ by simpa only [iteratedBackDiff_nil] using hdiff [] (by simp) x hx,
    hsm, fun k _ x hx v hv ↦ ?_⟩
  exact hmain k f hsm (fun vs _ hvs y hy ↦ hdiff vs hvs y hy) x hx v hv

/-- **Equation (`eq_cm_differences`, full equivalence on an open convex cone)**: a smooth function
on an open convex cone `C` is completely monotone on `C` if and only if it is nonnegative on `C`
and all its iterated backward differences along step vectors in `C` are nonnegative on `C`. -/
theorem isCompletelyMonotoneOnCone_iff_iteratedBackDiff_nonneg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) {f : V → ℝ} (hsm : ContDiffOn ℝ ∞ f (C : Set V)) :
    IsCompletelyMonotoneOnCone C f ↔
      (∀ x ∈ (C : Set V), 0 ≤ f x) ∧
      ∀ (vs : List V), (∀ v ∈ vs, v ∈ (C : Set V)) →
        ∀ x ∈ (C : Set V), 0 ≤ iteratedBackDiff vs f x :=
  ⟨fun hf ↦ ⟨hf.1, fun _ hvs _ hx ↦
      iteratedBackDiff_nonneg_of_isCompletelyMonotoneOnCone hopen hf hvs hx⟩,
    fun ⟨_, hdiff⟩ ↦ isCompletelyMonotoneOnCone_of_iteratedBackDiff_nonneg hopen hsm hdiff⟩

/-- **Equation (`eq_cm_RN`)**: a function `f : (Fin n → ℝ) → ℝ` is completely monotone on the
strictly positive orthant `piPosCone n` if and only if it is nonnegative and smooth on `piPosSet n`
and all signed coordinate partial derivatives `(-1)^k ∂_{i₁}⋯∂_{iₖ} f(x)` are nonnegative on
`piPosSet n`. -/
theorem isCompletelyMonotoneOnCone_piPosCone_iff_coord_partials {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} :
    IsCompletelyMonotoneOnCone (piPosCone n) f ↔
      (∀ x ∈ piPosSet n, 0 ≤ f x) ∧ ContDiffOn ℝ ∞ f (piPosSet n) ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ x ∈ piPosSet n, ∀ (idx : Fin k → Fin n),
        0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x (fun i ↦ Pi.single (idx i) 1) := by
  constructor
  · intro hf
    refine ⟨hf.1, hf.2.1, fun k hk x hx idx ↦ ?_⟩
    let w : ℝ → Fin k → (Fin n → ℝ) := fun ε i ↦ Pi.single (idx i) (1 : ℝ) + ε • (fun _ ↦ 1)
    have htend_w : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (fun i ↦ Pi.single (idx i) (1 : ℝ))) := by
      rw [tendsto_pi_nhds]
      intro i
      have h1 : Tendsto (fun ε : ℝ ↦ Pi.single (idx i) (1 : ℝ) + ε • (fun _ : Fin n ↦ (1 : ℝ)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (Pi.single (idx i) (1 : ℝ) + (0 : ℝ) • (fun _ : Fin n ↦ (1 : ℝ)))) :=
        tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const _)
      simpa only [zero_smul, add_zero] using h1
    have htend : Tendsto (fun ε : ℝ ↦ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x (w ε))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x (fun i ↦ Pi.single (idx i) (1 : ℝ)))) :=
      tendsto_const_nhds.mul (((iteratedFDeriv ℝ k f x).cont.tendsto _).comp htend_w)
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    refine hf.2.2 k hk x hx (w ε) fun i j ↦ ?_
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have hsingle : (0 : ℝ) ≤ (Pi.single (idx i) (1 : ℝ) : Fin n → ℝ) j := by
      by_cases h : j = idx i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    linarith
  · rintro ⟨hf0, hsm, hpart⟩
    refine ⟨hf0, hsm, fun k hk x hx v hv ↦ ?_⟩
    have hv_eq : v = fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin n)),
        v i j • Pi.single j (1 : ℝ) := by
      ext i j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq, ContinuousMultilinearMap.map_sum_finset, Finset.mul_sum]
    refine Finset.sum_nonneg fun idx _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
    have hprod : 0 ≤ ∏ i : Fin k, v i (idx i) :=
      Finset.prod_nonneg fun i _ ↦ (hv i (idx i)).le
    have hterm : 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x (fun i ↦ Pi.single (idx i) 1) :=
      hpart k hk x hx idx
    have hmul : (-1 : ℝ) ^ k * ((∏ i : Fin k, v i (idx i)) *
        iteratedFDeriv ℝ k f x (fun i ↦ Pi.single (idx i) 1)) =
        (∏ i : Fin k, v i (idx i)) *
        ((-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x (fun i ↦ Pi.single (idx i) 1)) := by ring
    rw [hmul]
    exact mul_nonneg hprod hterm

end IteratedDiffBridge

/-! ### 2. Example 1 Full Characterization (Scott–Sokal, Ex. 2.5) -/

section Example1Iff

private def binomTaylorCoeff (a β : ℝ) (j : ℕ) : ℝ :=
  ((∏ r ∈ Finset.range j, (β - (r : ℝ))) / (j.factorial : ℝ)) * a ^ j

private lemma iteratedDeriv_one_add_mul_rpow {a β : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ u : ℝ, -1 / a < u →
      iteratedDeriv k (fun s : ℝ ↦ (1 + a * s) ^ β) u =
        (∏ r ∈ Finset.range k, (β - (r : ℝ))) * a ^ k * (1 + a * u) ^ (β - (k : ℝ)) := by
  induction k with
  | zero => intro u _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s : ℝ ↦ (1 + a * s) ^ β) =ᶠ[𝓝 u]
        fun s : ℝ ↦ (∏ r ∈ Finset.range k, (β - (r : ℝ))) * a ^ k *
          (1 + a * s) ^ (β - (k : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with s hs
      exact ih s hs
    rw [hev.deriv_eq]
    have hpos : 0 < 1 + a * u := by linarith [(div_lt_iff₀ ha).mp hu]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + a * s) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_add 1
    have hmul := (hlin.rpow_const (p := β - (k : ℝ)) (Or.inl hpos.ne')).const_mul
      ((∏ r ∈ Finset.range k, (β - (r : ℝ))) * a ^ k)
    rw [hmul.deriv, Finset.prod_range_succ, pow_succ]
    push_cast
    rw [show β - (k : ℝ) - 1 = β - ((k : ℝ) + 1) by ring]
    ring

private lemma tendsto_exp_mul_sub_taylor_sum {a β : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ ↦
      Real.exp ((k : ℝ) * x) *
        ((1 + a * Real.exp (-x)) ^ β -
          ∑ j ∈ Finset.range k, binomTaylorCoeff a β j * Real.exp (-((j : ℝ) * x))))
      atTop (𝓝 (binomTaylorCoeff a β k)) := by
  let g : ℝ → ℝ := fun u ↦ (1 + a * u) ^ β
  let s : Set ℝ := Ioi (-1 / a)
  have h0s : (0 : ℝ) ∈ s := by simp only [s, mem_Ioi]; exact div_neg_of_neg_of_pos (by norm_num) ha
  have hcd : ContDiffOn ℝ k g s := fun u hu ↦ by
    have hpos : 0 < 1 + a * u := by linarith [(div_lt_iff₀ ha).mp (mem_Ioi.mp hu)]
    exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne
      hpos.ne').contDiffWithinAt
  have htay := Real.taylor_tendsto (convex_Ioi (-1 / a)) h0s hcd
  rw [isOpen_Ioi.nhdsWithin_eq h0s] at htay
  have htw : ∀ u : ℝ, taylorWithinEval g k (Ioi (-1 / a)) 0 u =
      ∑ j ∈ Finset.range (k + 1), binomTaylorCoeff a β j * u ^ j := fun u ↦ by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_zero, smul_eq_mul, iteratedDerivWithin_of_isOpen isOpen_Ioi h0s,
      iteratedDeriv_one_add_mul_rpow ha j 0 h0s]
    simp only [mul_zero, add_zero, Real.one_rpow, mul_one, binomTaylorCoeff]; ring
  have hlim_u : Tendsto (fun u : ℝ ↦
      (g u - ∑ j ∈ Finset.range (k + 1), binomTaylorCoeff a β j * u ^ j) / u ^ k)
      (𝓝 (0 : ℝ)) (𝓝 0) :=
    htay.congr fun u ↦ by rw [htw, sub_zero]
  have hadd := (hlim_u.comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).add
    (tendsto_const_nhds (x := binomTaylorCoeff a β k))
  rw [zero_add] at hadd
  refine hadd.congr fun x ↦ ?_
  dsimp only [Function.comp_def, g]
  have hpow : ∀ j : ℕ, (Real.exp (-x)) ^ j = Real.exp (-((j : ℝ) * x)) := fun j ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hpow, Finset.sum_range_succ]
  have hexp_inv : (Real.exp (-((k : ℝ) * x)))⁻¹ = Real.exp ((k : ℝ) * x) := by
    rw [← Real.exp_neg, neg_neg]
  have hcancel : Real.exp ((k : ℝ) * x) * Real.exp (-((k : ℝ) * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_mul_inv, hexp_inv]
  calc ((1 + a * Real.exp (-x)) ^ β -
          (∑ j ∈ Finset.range k, binomTaylorCoeff a β j * Real.exp (-((j : ℝ) * x)) +
            binomTaylorCoeff a β k * Real.exp (-((k : ℝ) * x)))) *
          Real.exp ((k : ℝ) * x) + binomTaylorCoeff a β k
      = Real.exp ((k : ℝ) * x) *
          ((1 + a * Real.exp (-x)) ^ β -
            ∑ j ∈ Finset.range k, binomTaylorCoeff a β j * Real.exp (-((j : ℝ) * x))) -
          binomTaylorCoeff a β k * (Real.exp ((k : ℝ) * x) * Real.exp (-((k : ℝ) * x))) +
          binomTaylorCoeff a β k := by ring
    _ = Real.exp ((k : ℝ) * x) *
          ((1 + a * Real.exp (-x)) ^ β -
            ∑ j ∈ Finset.range k, binomTaylorCoeff a β j * Real.exp (-((j : ℝ) * x))) := by
        rw [hcancel, mul_one]; ring

private lemma binomTaylorCoeff_nonneg_of_representsLaplace {a β : ℝ} (ha : 0 < a)
    {μ : Measure NNReal}
    (hμ : TauCeti.RepresentsLaplace μ (fun x : ℝ ↦ (1 + a * Real.exp (-x)) ^ β)) :
    ∀ k : ℕ, 0 ≤ binomTaylorCoeff a β k := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let f : ℝ → ℝ := fun x ↦ (1 + a * Real.exp (-x)) ^ β
  let R : ℕ → ℝ → ℝ := fun k x ↦
    f x - ∑ j ∈ Finset.range k, binomTaylorCoeff a β j * Real.exp (-((j : ℝ) * x))
  have hint_on : ∀ {x : ℝ}, 0 ≤ x → ∀ s : Set NNReal,
      IntegrableOn (fun t : NNReal ↦ Real.exp (-(x * (t : ℝ)))) s μ := fun hx s ↦
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).neg)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx t.coe_nonneg)))
  have hmain : ∀ k : ℕ,
      (∀ x : ℝ, 0 ≤ x →
        ∫ t in Ici (k : NNReal), Real.exp (-(x * (t : ℝ))) ∂μ = R k x) ∧
      0 ≤ binomTaylorCoeff a β k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun x hx ↦ ?_, by simp [binomTaylorCoeff]⟩
      have hici : Ici ((0 : ℕ) : NNReal) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ by simp
      rw [hici, Measure.restrict_univ]
      have hlap := hμ.eq_laplaceTransform hx
      rw [TauCeti.laplaceTransform_apply] at hlap
      simpa [R, f] using hlap.symm
    | succ k ih =>
      obtain ⟨hPk, _⟩ := ih
      have hlim_dct : Tendsto
          (fun n : ℕ ↦ Real.exp ((k : ℝ) * (n : ℝ)) *
            ∫ t in Ici (k : NNReal), Real.exp (-((n : ℝ) * (t : ℝ))) ∂μ)
          atTop (𝓝 (μ.real {(k : NNReal)})) := by
        have heq_int : ∀ n : ℕ,
            Real.exp ((k : ℝ) * (n : ℝ)) *
              ∫ t in Ici (k : NNReal), Real.exp (-((n : ℝ) * (t : ℝ))) ∂μ =
            ∫ t in Ici (k : NNReal), Real.exp (-((n : ℝ) * ((t : ℝ) - (k : ℝ)))) ∂μ := fun n ↦ by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only; rw [← Real.exp_add]; congr 1; ring
        simp_rw [heq_int]
        have hlim_ind : Tendsto
            (fun n : ℕ ↦
              ∫ t in Ici (k : NNReal), Real.exp (-((n : ℝ) * ((t : ℝ) - (k : ℝ)))) ∂μ)
            atTop (𝓝 (∫ t in Ici (k : NNReal),
              Set.indicator {(k : NNReal)} (fun _ ↦ (1 : ℝ)) t ∂μ)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun n ↦ (Real.continuous_exp.comp
              ((continuous_const.mul (NNReal.continuous_coe.sub continuous_const)).neg)
              ).aestronglyMeasurable)
            (integrable_const (1 : ℝ))
            (fun n ↦ by
              filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              have htk : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
              exact Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (by linarith)))) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
          by_cases htk_eq : t = (k : NNReal)
          · subst htk_eq; simp [Set.indicator_of_mem]
          · have htk_lt : (k : ℝ) < (t : ℝ) := by
              have hlt : (k : NNReal) < t := lt_of_le_of_ne ht (Ne.symm htk_eq)
              exact_mod_cast hlt
            rw [Set.indicator_of_notMem (by simpa using htk_eq)]
            exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
              (Tendsto.atTop_mul_const (by linarith) tendsto_natCast_atTop_atTop))
        have hind_val : ∫ t in Ici (k : NNReal),
            Set.indicator {(k : NNReal)} (fun _ ↦ (1 : ℝ)) t ∂μ = μ.real {(k : NNReal)} := by
          rw [integral_indicator (measurableSet_singleton _),
            Measure.restrict_restrict (measurableSet_singleton _),
            Set.inter_eq_left.mpr (by simp), setIntegral_const, smul_eq_mul, mul_one]
        rwa [hind_val] at hlim_ind
      have hatom : μ.real {(k : NNReal)} = binomTaylorCoeff a β k :=
        tendsto_nhds_unique hlim_dct
          (((tendsto_exp_mul_sub_taylor_sum ha k (β := β)).comp
            tendsto_natCast_atTop_atTop).congr fun n ↦ by
              dsimp only [Function.comp_def]; rw [hPk (n : ℝ) (Nat.cast_nonneg n)])
      have hIoi_eq : ∀ x : ℝ, 0 ≤ x →
          ∫ t in Ioi (k : NNReal), Real.exp (-(x * (t : ℝ))) ∂μ = R (k + 1) x := by
        intro x hx
        have hunion : Ici (k : NNReal) = {(k : NNReal)} ∪ Ioi (k : NNReal) := by
          ext t; simp [le_iff_eq_or_lt, eq_comm]
        have hdisj : Disjoint ({(k : NNReal)} : Set NNReal) (Ioi (k : NNReal)) := by
          rw [Set.disjoint_singleton_left]; simp
        have hsplit := setIntegral_union hdisj measurableSet_Ioi (hint_on hx _) (hint_on hx _)
        have hsing : ∫ t in ({(k : NNReal)} : Set NNReal), Real.exp (-(x * (t : ℝ))) ∂μ =
            μ.real {(k : NNReal)} * Real.exp (-(x * (k : ℝ))) := by
          rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
            NNReal.coe_natCast, measureReal_def]
        rw [← hunion, hPk x hx, hsing, hatom] at hsplit
        have hRsucc : R (k + 1) x = R k x - binomTaylorCoeff a β k * Real.exp (-((k : ℝ) * x)) := by
          simp only [R, Finset.sum_range_succ]; ring
        rw [hRsucc, mul_comm x (k : ℝ)] at *
        linarith
      have hIoc_null : ∀ b : NNReal, (k : NNReal) < b → b < ((k + 1 : ℕ) : NNReal) →
          μ (Ioc (k : NNReal) b) = 0 := by
        intro b hkb hbk1
        have hle_real : ∀ x : ℝ, 0 ≤ x →
            μ.real (Ioc (k : NNReal) b) ≤ Real.exp ((b : ℝ) * x) * R (k + 1) x := by
          intro x hx
          rw [← hIoi_eq x hx]
          have hsub : Ioc (k : NNReal) b ⊆ Ioi (k : NNReal) := fun t ht ↦ ht.1
          have hmono1 : ∫ t in Ioc (k : NNReal) b, Real.exp (-(x * (t : ℝ))) ∂μ ≤
              ∫ t in Ioi (k : NNReal), Real.exp (-(x * (t : ℝ))) ∂μ :=
            setIntegral_mono_set (hint_on hx _) (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
              (Eventually.of_forall hsub)
          have hmono2 : ∫ t in Ioc (k : NNReal) b, Real.exp (-(x * (b : ℝ))) ∂μ ≤
              ∫ t in Ioc (k : NNReal) b, Real.exp (-(x * (t : ℝ))) ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              (hint_on hx _) measurableSet_Ioc fun t ht ↦
              Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
                (by exact_mod_cast ht.2) hx))
          rw [setIntegral_const, smul_eq_mul] at hmono2
          have hprod := mul_le_mul_of_nonneg_left (hmono2.trans hmono1)
            (Real.exp_nonneg ((b : ℝ) * x))
          have hcancel : Real.exp ((b : ℝ) * x) * (μ.real (Ioc (k : NNReal) b) *
              Real.exp (-(x * (b : ℝ)))) = μ.real (Ioc (k : NNReal) b) := by
            rw [mul_left_comm, ← Real.exp_add, show (b : ℝ) * x + -(x * (b : ℝ)) = 0 by ring,
              Real.exp_zero, mul_one]
          linarith
        have hlim0 : Tendsto (fun x : ℝ ↦ Real.exp ((b : ℝ) * x) * R (k + 1) x) atTop (𝓝 0) := by
          have hb_lt : (b : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hbk1
          have hneg : (b : ℝ) - ((k + 1 : ℕ) : ℝ) < 0 := sub_neg.mpr hb_lt
          have hdec := Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
          have hmul := hdec.mul (tendsto_exp_mul_sub_taylor_sum ha (k + 1) (β := β))
          rw [zero_mul] at hmul
          exact hmul.congr fun x ↦ by
            dsimp only [Function.comp_def, id_eq, R, f]
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; ring
        have hreal0 : μ.real (Ioc (k : NNReal) b) = 0 :=
          le_antisymm (ge_of_tendsto hlim0 ((eventually_ge_atTop (0 : ℝ)).mono hle_real))
            measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
        exact hreal0.resolve_right (measure_ne_top μ _)
      have hIoo_null : μ (Ioo (k : NNReal) ((k + 1 : ℕ) : NNReal)) = 0 := by
        let bseq : ℕ → NNReal := fun n ↦
          ⟨(k : ℝ) + 1 - 1 / ((n : ℝ) + 2), by
            have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith [Nat.cast_nonneg (α := ℝ) k]⟩
        have hsub : Ioo (k : NNReal) ((k + 1 : ℕ) : NNReal) ⊆
            ⋃ n : ℕ, Ioc (k : NNReal) (bseq n) := by
          intro t ht
          have ht2 : (t : ℝ) < (k : ℝ) + 1 := by exact_mod_cast ht.2
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht2)
          refine mem_iUnion.mpr ⟨n, ht.1, ?_⟩
          change (t : ℝ) ≤ (k : ℝ) + 1 - 1 / ((n : ℝ) + 2)
          have hstep : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
          linarith
        refine measure_mono_null hsub (measure_iUnion_null fun n ↦ hIoc_null (bseq n) ?_ ?_)
        · change (k : ℝ) < (k : ℝ) + 1 - 1 / ((n : ℝ) + 2)
          have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        · change (k : ℝ) + 1 - 1 / ((n : ℝ) + 2) < ((k + 1 : ℕ) : ℝ)
          push_cast; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hPk1 : ∀ x : ℝ, 0 ≤ x →
          ∫ t in Ici ((k + 1 : ℕ) : NNReal), Real.exp (-(x * (t : ℝ))) ∂μ = R (k + 1) x := by
        intro x hx
        have hunion : Ioi (k : NNReal) =
            Ioo (k : NNReal) ((k + 1 : ℕ) : NNReal) ∪ Ici ((k + 1 : ℕ) : NNReal) := by
          ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
          exact ⟨fun ht ↦ if h : t < ((k + 1 : ℕ) : NNReal) then Or.inl ⟨ht, h⟩
            else Or.inr (le_of_not_gt h),
            Or.rec And.left (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k))⟩
        have hdisj : Disjoint (Ioo (k : NNReal) ((k + 1 : ℕ) : NNReal))
            (Ici ((k + 1 : ℕ) : NNReal)) :=
          Set.disjoint_left.mpr fun _ ht1 ht2 ↦ not_lt_of_ge ht2 ht1.2
        have hsplit := setIntegral_union hdisj measurableSet_Ici (hint_on hx _) (hint_on hx _)
        rw [← hunion, hIoi_eq x hx, setIntegral_measure_zero _ hIoo_null, zero_add] at hsplit
        exact hsplit.symm
      refine ⟨hPk1, ge_of_tendsto (tendsto_exp_mul_sub_taylor_sum ha (k + 1) (β := β))
        ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
          mul_nonneg (Real.exp_nonneg _) (by
            change 0 ≤ R (k + 1) x
            rw [← hPk1 x hx]
            exact setIntegral_nonneg measurableSet_Ici fun _ _ ↦ Real.exp_nonneg _))⟩
  exact fun k ↦ (hmain k).2

/-- **Example 1 full characterization** (Scott–Sokal, Ex. 2.5): for `0 < a`, the function
`x ↦ (1 + a * Real.exp (-x)) ^ β` is completely monotone on `closure posConeReal = [0, ∞)` if and
only if `β` is a nonnegative integer. -/
theorem one_add_mul_exp_neg_rpow_isCompletelyMonotone_iff {a β : ℝ} (ha : 0 < a) :
    IsCompletelyMonotoneOnClosureCone posConeReal
      (fun x : ℝ ↦ (1 + a * Real.exp (-x)) ^ β) ↔
      ∃ k : ℕ, β = (k : ℝ) := by
  constructor
  · intro hcm
    obtain ⟨μ, hμ, _⟩ := (hausdorff_bernstein_widder_1d _).mp hcm
    have hcoeff : ∀ k : ℕ, 0 ≤ binomTaylorCoeff a β k :=
      binomTaylorCoeff_nonneg_of_representsLaplace ha hμ
    by_contra hnot
    by_cases hneg : β < 0
    · have hc1 : binomTaylorCoeff a β 1 < 0 := by
        simp only [binomTaylorCoeff, Finset.prod_range_one, Nat.cast_zero, sub_zero,
          Nat.factorial_one, Nat.cast_one, div_one, pow_one]
        exact mul_neg_of_neg_of_pos hneg ha
      linarith [hcoeff 1]
    · push Not at hneg
      let n : ℕ := Nat.floor β
      have hgt : (n : ℝ) < β := lt_of_le_of_ne (Nat.floor_le hneg) (Ne.symm fun h ↦ hnot ⟨n, h⟩)
      have hlt : β < (n : ℝ) + 1 := Nat.lt_floor_add_one β
      have hprod_neg : ∏ r ∈ Finset.range (n + 2), (β - (r : ℝ)) < 0 := by
        rw [Finset.prod_range_succ]
        refine mul_neg_of_pos_of_neg
          (Finset.prod_pos fun r hr ↦ by
            have hrR : (r : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            linarith)
          (by push_cast; linarith)
      have hcn2 : binomTaylorCoeff a β (n + 2) < 0 :=
        mul_neg_of_neg_of_pos
          (div_neg_of_neg_of_pos hprod_neg (Nat.cast_pos.mpr (Nat.factorial_pos _)))
          (pow_pos ha _)
      linarith [hcoeff (n + 2)]
  · rintro ⟨k, rfl⟩
    simpa only [Real.rpow_natCast] using one_add_mul_exp_neg_rpow_isCompletelyMonotone_nat ha k

end Example1Iff

/-! ### 3. Gaussian Determinant Laplace Representation and Strong Superadditivity -/

section GaussianDetLaplace

/-- The open convex cone of real `n × n` symmetric positive definite matrices in
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
def selfAdjointPosDefCone (n : ℕ) :
    ConvexCone ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℝ).PosDef}
  add_mem' x hx y hy := by
    change ((x + y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
      Matrix (Fin n) (Fin n) ℝ).PosDef
    rw [AddSubgroup.coe_add]
    exact hx.add hy
  smul_mem' _ hc _ hX := hX.smul hc

/-- Membership in `selfAdjointPosDefCone n` is `Matrix.PosDef` of the underlying matrix. -/
@[simp]
theorem mem_selfAdjointPosDefCone {n : ℕ} {X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} :
    X ∈ selfAdjointPosDefCone n ↔ (X : Matrix (Fin n) (Fin n) ℝ).PosDef :=
  Iff.rfl

/-- `selfAdjointPosDefCone n` is an open subset of `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
theorem isOpen_selfAdjointPosDefCone (n : ℕ) :
    IsOpen (selfAdjointPosDefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint

/-- `selfAdjointPosDefCone n` is nonempty, witnessed by the identity matrix. -/
theorem selfAdjointPosDefCone_nonempty (n : ℕ) :
    (selfAdjointPosDefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))).Nonempty :=
  ⟨(1 : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)), Matrix.PosDef.one⟩

/-- The topological closure of `selfAdjointPosDefCone n` is `selfAdjointPosSemidefCone n`. -/
theorem closure_selfAdjointPosDefCone_eq (n : ℕ) :
    closure (selfAdjointPosDefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) =
      (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
  have hclosed : IsClosed (selfAdjointPosSemidefCone n :
      Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) := by
    have heq : (selfAdjointPosSemidefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) =
        ⋂ v : Fin n → ℝ, {X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) |
          0 ≤ v ⬝ᵥ ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)} := by
      ext X
      simp only [SetLike.mem_coe, mem_selfAdjointPosSemidefCone, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun hX v ↦ hX.re_dotProduct_nonneg v,
        fun hv ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.2 fun v ↦ hv v⟩
    rw [heq]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)
  apply Set.Subset.antisymm
  · exact closure_minimal (fun X hX ↦ hX.posSemidef) hclosed
  · intro X hX
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun m : ℕ ↦ X + (1 / ((m : ℝ) + 1)) • (1 : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)),
      fun m ↦ ?_, ?_⟩
    · change ((X : Matrix (Fin n) (Fin n) ℝ) +
        (1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef
      simpa only [add_comm] using
        (Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).add_posSemidef hX
    · have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add
        (h0.smul_const (1 : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)))

private def selfAdjointEntryCLM (n : ℕ) (i j : Fin n) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ where
  toFun A := (A : Matrix (Fin n) (Fin n) ℝ) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private def gaussianQuadFormCLM (n k : ℕ) (X : Fin k → Fin n → ℝ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ :=
  ∑ r : Fin k, ∑ i : Fin n, ∑ j : Fin n, (X r i * X r j) • selfAdjointEntryCLM n i j

private lemma gaussianQuadFormCLM_apply (n k : ℕ) (X : Fin k → Fin n → ℝ)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    gaussianQuadFormCLM n k X A =
      ∑ r : Fin k, dotProduct (X r) ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ X r) := by
  simp only [gaussianQuadFormCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change X r i * X r j * (A : Matrix (Fin n) (Fin n) ℝ) i j =
    X r i * ((A : Matrix (Fin n) (Fin n) ℝ) i j * X r j)
  ring

private lemma continuous_gaussianQuadFormCLM (n k : ℕ) :
    Continuous (gaussianQuadFormCLM n k) := by
  unfold gaussianQuadFormCLM
  fun_prop

/-- The standard `n`-dimensional centered Gaussian measure with variance `1 / 2` per coordinate,
whose density with respect to Lebesgue measure is `π^{-n/2} exp(-‖x‖²)`. -/
private def stdGaussianVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ≥0)

/-- The explicit Borel probability measure `μ_{n,k}` on
`(selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) →L[ℝ] ℝ` obtained as the pushforward of the `k`-fold
product Gaussian measure on `Fin k → Fin n → ℝ` along
`X ↦ (A ↦ ∑ r : Fin k, dotProduct (X r) (A.val *ᵥ X r))`. -/
def gaussianDetLaplaceMeasure (n k : ℕ) :
    Measure (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ) :=
  (Measure.pi fun _ : Fin k ↦ stdGaussianVecMeasure n).map (gaussianQuadFormCLM n k)

private lemma stdGaussianVecMeasure_eq_withDensity (n : ℕ) :
    stdGaussianVecMeasure n =
      volume.withDensity fun x : Fin n → ℝ ↦
        ∏ i : Fin n, ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0) (x i) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  refine Measure.pi_eq
    (μ := fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 (1 / 2 : ℝ≥0)) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ) :=
    rfl
  rw [hvol, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : Set.indicator (Set.univ.pi s)
      (fun x : Fin n → ℝ ↦ ∏ i : Fin n, ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0) (x i)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n,
        Set.indicator (s i) (ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0)) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, TauCeti.lintegral_fintype_prod_eq_prod
    (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun i ↦ (ProbabilityTheory.measurable_gaussianPDF 0 (1 / 2)).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [lintegral_indicator (hs i), ProbabilityTheory.gaussianReal_apply 0 hv (s i)]

private lemma integral_exp_neg_quad_stdGaussianVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∫ x : Fin n → ℝ, Real.exp (-dotProduct x (A *ᵥ x)) ∂(stdGaussianVecMeasure n) =
      (Real.sqrt (1 + A).det)⁻¹ := by
  rw [stdGaussianVecMeasure_eq_withDensity]
  have hpdf_meas : Measurable fun x : Fin n → ℝ ↦
      ∏ i : Fin n, ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0) (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (ProbabilityTheory.measurable_gaussianPDF 0 (1 / 2)).comp (measurable_pi_apply i)
  have hpdf_lt : ∀ x : Fin n → ℝ,
      (∏ i : Fin n, ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0) (x i)) < ⊤ := fun x ↦
    ENNReal.prod_lt_top fun i _ ↦ lt_top_iff_ne_top.mpr ProbabilityTheory.gaussianPDF_ne_top
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas (Eventually.of_forall hpdf_lt)]
  have hpoint : ∀ x : Fin n → ℝ,
      (∏ i : Fin n, ProbabilityTheory.gaussianPDF 0 (1 / 2 : ℝ≥0) (x i)).toReal •
          Real.exp (-dotProduct x (A *ᵥ x)) =
        (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
          Real.exp (-(dotProduct x (A *ᵥ x) + ∑ i : Fin n, x i ^ 2)) := by
    intro x
    rw [smul_eq_mul, ENNReal.toReal_prod]
    simp_rw [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
    have hconst : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by push_cast; ring
    have hdenom : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by norm_num
    simp_rw [hconst, hdenom, sub_zero, div_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib, mul_assoc, ← Real.exp_add]
    have hpow : (Real.sqrt Real.pi)⁻¹ ^ n = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) n,
        ← Real.rpow_mul Real.pi_pos.le]
      congr 2; ring
    rw [hpow]; congr 2; ring
  simp_rw [hpoint]
  rw [integral_const_mul, gaussian_posSemidef_integral hA,
    div_eq_mul_inv (Real.pi ^ ((n : ℝ) / 2)), ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos Real.pi_pos _).ne', one_mul]

/-- **Gaussian determinant Laplace representation (Section 4, p. 12)**: for every `n k : ℕ`,
`gaussianDetLaplaceMeasure n k` is a Borel probability measure supported on the dual cone
`dualCone (selfAdjointPosDefCone n)` whose Laplace transform on `selfAdjointPosSemidefCone n` is
`A ↦ ((1 + A).det) ^ (-(k : ℝ) / 2)`. -/
theorem det_one_add_rpow_neg_half_mul_nat_eq_laplace (n k : ℕ) :
    IsProbabilityMeasure (gaussianDetLaplaceMeasure n k) ∧
    gaussianDetLaplaceMeasure n k
      (dualCone (selfAdjointPosDefCone n) :
        Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ))ᶜ = 0 ∧
    ∀ A ∈ selfAdjointPosSemidefCone n,
      ((1 + (A : Matrix (Fin n) (Fin n) ℝ)).det) ^ (-(k : ℝ) / 2) =
        laplaceConeTransform (selfAdjointPosDefCone n) (gaussianDetLaplaceMeasure n k) A := by
  have : IsProbabilityMeasure (stdGaussianVecMeasure n) := by
    unfold stdGaussianVecMeasure; infer_instance
  let γ : Measure (Fin k → Fin n → ℝ) := Measure.pi fun _ : Fin k ↦ stdGaussianVecMeasure n
  have : IsProbabilityMeasure γ := by dsimp [γ]; infer_instance
  have hmeas : Measurable (gaussianQuadFormCLM n k) :=
    (continuous_gaussianQuadFormCLM n k).measurable
  have hprob : IsProbabilityMeasure (gaussianDetLaplaceMeasure n k) :=
    ⟨by
      rw [gaussianDetLaplaceMeasure, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ (μ := γ)⟩
  have hrange : ∀ X : Fin k → Fin n → ℝ,
      gaussianQuadFormCLM n k X ∈ dualCone (selfAdjointPosDefCone n) := fun X A hA ↦ by
    rw [gaussianQuadFormCLM_apply]
    exact Finset.sum_nonneg fun r _ ↦ hA.posSemidef.re_dotProduct_nonneg (X r)
  have hcompl : gaussianDetLaplaceMeasure n k
      (dualCone (selfAdjointPosDefCone n) :
        Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ))ᶜ = 0 := by
    rw [gaussianDetLaplaceMeasure,
      Measure.map_apply hmeas (isClosed_dualCone (selfAdjointPosDefCone n)).measurableSet.compl]
    have hempty : gaussianQuadFormCLM n k ⁻¹'
        (dualCone (selfAdjointPosDefCone n) :
          Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ))ᶜ = ∅ := by
      ext X; simp [hrange X]
    rw [hempty, measure_empty]
  refine ⟨hprob, hcompl, fun A hA ↦ ?_⟩
  rw [laplaceConeTransform_apply]
  have hrestrict : (gaussianDetLaplaceMeasure n k).restrict
      (dualCone (selfAdjointPosDefCone n) :
        Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ)) =
      gaussianDetLaplaceMeasure n k :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hcompl)
  rw [hrestrict, gaussianDetLaplaceMeasure,
    integral_map (f := fun y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ ↦ Real.exp (-y A))
      hmeas.aemeasurable
      (Real.continuous_exp.comp
        ((ContinuousLinearMap.apply ℝ ℝ A).continuous.neg)).aestronglyMeasurable]
  have hprod_fn :
      (fun X : Fin k → Fin n → ℝ ↦ Real.exp (-gaussianQuadFormCLM n k X A)) =
      fun X : Fin k → Fin n → ℝ ↦
        ∏ r : Fin k, Real.exp (-dotProduct (X r) ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ X r)) := by
    ext X
    rw [gaussianQuadFormCLM_apply, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hprod_fn]
  erw [MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin k ↦ stdGaussianVecMeasure n)
    (fun (_ : Fin k) (x : Fin n → ℝ) ↦
      Real.exp (-dotProduct x ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)))]
  simp_rw [integral_exp_neg_quad_stdGaussianVec hA]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_pos : 0 < (1 + (A : Matrix (Fin n) (Fin n) ℝ)).det :=
    (Matrix.PosDef.one.add_posSemidef hA).det_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le,
    ← Real.rpow_natCast ((1 + (A : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 / 2 : ℝ))) k,
    ← Real.rpow_mul hdet_pos.le]
  congr 1; ring

private lemma isCompletelyMonotoneOnClosureCone_congr {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ConvexCone ℝ V}
    (hopen : IsOpen (C : Set V)) {f g : V → ℝ}
    (hf : IsCompletelyMonotoneOnClosureCone C f)
    (heq : EqOn f g (closure (C : Set V))) :
    IsCompletelyMonotoneOnClosureCone C g := by
  have heq_open : EqOn f g (C : Set V) := heq.mono subset_closure
  have hiter : ∀ (k : ℕ) (x : V), x ∈ (C : Set V) →
      iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
    intro k x hx
    induction k generalizing x with
    | zero => ext v; simp [heq_open hx]
    | succ k ih =>
      ext v
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have hev : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact ih y hy
      rw [hev.fderiv_eq]
  refine ⟨hf.1.congr heq.symm, fun x hx ↦ heq_open hx ▸ hf.2.1 x hx,
    hf.2.2.1.congr heq_open.symm, fun k hk x hx v hv ↦ ?_⟩
  rw [← hiter k x hx]
  exact hf.2.2.2 k hk x hx v hv

/-- **Complete monotonicity of `A ↦ (det (I + A)) ^ (-k / 2)` on `Sym⁺(n, ℝ)` (Section 4, p. 12)**:
for every `n k : ℕ`, `A ↦ ((1 + A).det) ^ (-(k : ℝ) / 2)` is completely monotone on
`closure (selfAdjointPosDefCone n) = selfAdjointPosSemidefCone n`. -/
theorem det_one_add_rpow_neg_half_mul_nat_isCompletelyMonotoneOnClosureCone (n k : ℕ) :
    IsCompletelyMonotoneOnClosureCone (selfAdjointPosDefCone n)
      (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        ((1 + (A : Matrix (Fin n) (Fin n) ℝ)).det) ^ (-(k : ℝ) / 2)) := by
  obtain ⟨hprob, _, hlap⟩ := det_one_add_rpow_neg_half_mul_nat_eq_laplace n k
  have : IsFiniteMeasure (gaussianDetLaplaceMeasure n k) := inferInstance
  have : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :=
    FiniteDimensional.of_injective
      ({ toFun := fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ (A : Matrix (Fin n) (Fin n) ℝ)
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } :
        selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
      Subtype.val_injective
  have hcm := laplaceConeTransform_isCompletelyMonotoneOnClosureCone
    (isOpen_selfAdjointPosDefCone n) (gaussianDetLaplaceMeasure n k)
  refine isCompletelyMonotoneOnClosureCone_congr (isOpen_selfAdjointPosDefCone n) hcm ?_
  intro A hA
  rw [closure_selfAdjointPosDefCone_eq] at hA
  exact (hlap A hA).symm

/-- **Strong superadditivity of `A ↦ (det (I + A)) ^ (-k / 2) - 1` on `Sym⁺(n, ℝ)` (Section 4,
p. 12)**: for every `n k : ℕ`, `A ↦ ((1 + A).det) ^ (-(k : ℝ) / 2) - 1` is strongly superadditive
on `posSemidefCone n`. -/
theorem det_one_add_rpow_neg_half_mul_nat_sub_one_isStronglySuperadditiveOn (n k : ℕ) :
    IsStronglySuperadditiveOn (posSemidefCone n)
      (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ((1 + A).det) ^ (-(k : ℝ) / 2) - 1) := by
  rw [isStronglySuperadditiveOn_iff_zero_nonpos (zero_mem_posSemidefCone n)]
  refine ⟨by simp, fun A B C hA hB hC ↦ ?_⟩
  have hcm := det_one_add_rpow_neg_half_mul_nat_isCompletelyMonotoneOnClosureCone n k
  have hmem : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef),
      (⟨M, hM.isHermitian⟩ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) ∈
        closure (selfAdjointPosDefCone n : Set (selfAdjoint (Matrix (Fin n) (Fin n) ℝ))) :=
    fun hM ↦ by rw [closure_selfAdjointPosDefCone_eq]; exact hM
  have h2 := isCompletelyMonotoneOnClosureCone_secondDiffOp_nonneg
    (isOpen_selfAdjointPosDefCone n) hcm (hmem hA) (hmem hB) (hmem hC)
  rw [secondDiffOp_eq] at h2
  simp only [AddSubgroup.coe_add] at h2
  change ((1 + (A + C)).det ^ (-(k : ℝ) / 2) - 1) + ((1 + (B + C)).det ^ (-(k : ℝ) / 2) - 1) ≤
    ((1 + (A + B + C)).det ^ (-(k : ℝ) / 2) - 1) + ((1 + C).det ^ (-(k : ℝ) / 2) - 1)
  linarith

end GaussianDetLaplace

end Papers.arxiv_2501_13695
