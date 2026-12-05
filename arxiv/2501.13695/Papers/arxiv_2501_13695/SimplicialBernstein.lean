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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2501_13695.ConesAndAmann
public import Papers.arxiv_2501_13695.MultivariateDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Multivariate Simplicial-Cone Bernstein–Hausdorff–Widder Theorem

Self-contained proof under standard Lean axioms of the multivariate Bernstein–Hausdorff–Widder
theorem on the standard nonnegative orthant `piNonnegCone d = [0, ∞)^d`, via iterated backward
differences, the multivariate Hausdorff moment problem on `[0, 1]^d`, and dyadic rescaling.

## Main declarations

- `iteratedBackDiff`: iterated backward difference operator `(-1)^k Δ_{v₁}⋯Δ_{vₖ} f`.
- `iteratedBackDiff_nonneg_of_cone_deriv`, `iteratedBackDiff_nonneg_on_closure`: sign
  preservation of iterated backward differences from completely monotone cone derivatives.
- `hausdorff_moment_unique_cube`, `hausdorff_moment_exists_cube`: uniqueness and existence for
  the multivariate Hausdorff moment problem on `[0, 1]^d`.
- `laplace_piNonnegCone_unique`, `laplace_piPosCone_unique`: uniqueness of finite Borel measures
  on `[0, ∞)^d` from their Laplace transforms.
- `simplicial_bernstein_hausdorff_widder`: Laplace integral representation of continuous
  completely monotone functions on `[0, ∞)^d`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal MeasureTheory

namespace Papers.arxiv_2501_13695

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Iterated Backward Differences -/

section IteratedBackDiff

/-- Iterated backward difference operator along a list of step vectors:
for `vs = [v₁, ..., vₖ]`, `iteratedBackDiff vs f x = (-1)^k Δ_{v₁}⋯Δ_{vₖ} f(x)`. -/
def iteratedBackDiff {E : Type*} [AddCommMonoid E] : List E → (E → ℝ) → E → ℝ
  | [], f, x => f x
  | v :: vs, f, x => iteratedBackDiff vs f x - iteratedBackDiff vs f (x + v)

/-- Evaluation of `iteratedBackDiff` on the empty step list. -/
@[simp]
theorem iteratedBackDiff_nil {E : Type*} [AddCommMonoid E] (f : E → ℝ) (x : E) :
    iteratedBackDiff [] f x = f x := by rw [iteratedBackDiff]

/-- Recursive step of `iteratedBackDiff` on a nonempty step list. -/
@[simp]
theorem iteratedBackDiff_cons {E : Type*} [AddCommMonoid E] (v : E) (vs : List E)
    (f : E → ℝ) (x : E) :
    iteratedBackDiff (v :: vs) f x = iteratedBackDiff vs f x - iteratedBackDiff vs f (x + v) := by
  rw [iteratedBackDiff]

private lemma iteratedBackDiff_cons_eq_shift {E : Type*} [AddCommMonoid E] (v : E) (vs : List E)
    (f : E → ℝ) (x : E) :
    iteratedBackDiff (v :: vs) f x = iteratedBackDiff vs (fun y ↦ f y - f (y + v)) x := by
  induction vs generalizing x with
  | nil => simp
  | cons u us ih =>
    simp only [iteratedBackDiff_cons]
    rw [← ih x, ← ih (x + u), iteratedBackDiff_cons, iteratedBackDiff_cons, add_right_comm x u v]
    ring

private lemma iteratedBackDiff_append {E : Type*} [AddCommMonoid E] (vs₁ vs₂ : List E)
    (f : E → ℝ) (x : E) :
    iteratedBackDiff (vs₁ ++ vs₂) f x = iteratedBackDiff vs₁ (iteratedBackDiff vs₂ f) x := by
  induction vs₁ generalizing x with
  | nil => simp
  | cons v vs ih => simp only [List.cons_append, iteratedBackDiff_cons, ih]

private lemma cone_deriv_shift_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V)) {f : V → ℝ}
    (hcd : ContDiffOn ℝ ∞ f (C : Set V))
    (hderiv : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ (C : Set V), ∀ u : Fin k → V,
      (∀ i, u i ∈ (C : Set V)) → 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x u)
    {v : V} (hv : v ∈ (C : Set V)) :
    let g : V → ℝ := fun x ↦ f x - f (x + v)
    (∀ x ∈ (C : Set V), 0 ≤ g x) ∧ ContDiffOn ℝ ∞ g (C : Set V) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x ∈ (C : Set V), ∀ u : Fin k → V,
      (∀ i, u i ∈ (C : Set V)) → 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k g x u) := by
  intro g
  have hcd_shift : ContDiffOn ℝ ∞ (fun x ↦ f (x + v)) (C : Set V) :=
    hcd.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx ↦ C.add_mem hx hv)
  have hkey : ∀ (k : ℕ) (x : V), x ∈ (C : Set V) → ∀ u : Fin k → V, (∀ i, u i ∈ (C : Set V)) →
      0 ≤ (-1 : ℝ) ^ k * (iteratedFDeriv ℝ k f x u - iteratedFDeriv ℝ k f (x + v) u) := by
    intro k x hx u hu
    let φ : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f (x + t • v) u
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ (C : Set V) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simpa using hx
      · exact C.add_mem hx (C.smul_mem hpos hv)
    have hderiv_φ : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ ((-1 : ℝ) ^ k * iteratedFDeriv ℝ (k + 1) f (x + t • v) (Fin.cons v u)) t := by
      intro t ht
      have hcd_at : ContDiffAt ℝ ∞ f (x + t • v) := hcd.contDiffAt (hopen.mem_nhds (hmem t ht))
      have hdiff_k : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • v) :=
        (hcd_at.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hdiff_eval : DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ k f y u) (x + t • v) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) ℝ u).differentiableAt.comp
          (x + t • v) hdiff_k
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add x
      have hcomp := HasFDerivAt.comp_hasDerivAt t hdiff_eval.hasFDerivAt hline
      have heq : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k f y u) (x + t • v) v =
          iteratedFDeriv ℝ (k + 1) f (x + t • v) (Fin.cons v u) := by
        simpa only [Fin.cons_zero, Fin.tail_cons] using
          (hdiff_k.iteratedFDeriv_succ_apply_left' (m := Fin.cons v u)).symm
      rw [heq] at hcomp
      exact hcomp.const_mul ((-1 : ℝ) ^ k)
    have hanti : AntitoneOn φ (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hderiv_φ t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_φ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hderiv_φ t (interior_subset ht)).deriv]
          have hpos := hderiv (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
            (x + t • v) (hmem t (interior_subset ht)) (Fin.cons v u) (Fin.cases hv hu)
          rw [pow_succ, mul_neg_one, neg_mul] at hpos; linarith)
    have hle : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [φ, zero_smul, add_zero, one_smul] at hle; linarith
  refine ⟨fun x hx ↦ ?_, hcd.sub hcd_shift, fun k _ x hx u hu ↦ ?_⟩
  · simpa only [pow_zero, one_mul, iteratedFDeriv_zero_apply] using
      hkey 0 x hx Fin.elim0 (fun i ↦ Fin.elim0 i)
  · have hsub : iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f (x + v) := by
      have h1 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k)
        ((hcd.contDiffAt (hopen.mem_nhds hx)).of_le (by exact_mod_cast le_top))
        ((hcd_shift.contDiffAt (hopen.mem_nhds hx)).of_le (by exact_mod_cast le_top))
      rwa [iteratedFDeriv_comp_add_right] at h1
    rw [hsub, sub_apply]; exact hkey k x hx u hu

/-- Complete monotonicity of cone derivatives on an open convex cone `C` implies nonnegativity
of all iterated backward differences along step vectors in `C`. -/
theorem iteratedBackDiff_nonneg_of_cone_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V)) {f : V → ℝ}
    (hf0 : ∀ x ∈ (C : Set V), 0 ≤ f x) (hcd : ContDiffOn ℝ ∞ f (C : Set V))
    (hderiv : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ (C : Set V), ∀ v : Fin k → V,
      (∀ i, v i ∈ (C : Set V)) → 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x v)
    {vs : List V} (hvs : ∀ v ∈ vs, v ∈ (C : Set V)) {x : V} (hx : x ∈ (C : Set V)) :
    0 ≤ iteratedBackDiff vs f x := by
  induction vs generalizing f x with
  | nil => exact hf0 x hx
  | cons v vs ih =>
    rw [iteratedBackDiff_cons_eq_shift]
    obtain ⟨hg0, hgcd, hgderiv⟩ := cone_deriv_shift_step hopen hcd hderiv (hvs v List.mem_cons_self)
    exact ih hg0 hgcd hgderiv (fun w hw ↦ hvs w (List.mem_cons_of_mem v hw)) hx

private lemma add_mem_of_mem_closure_open_cone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V)) {z e : V}
    (hz : z ∈ closure (C : Set V)) (he : e ∈ (C : Set V)) : z + e ∈ (C : Set V) := by
  obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.mp hz ((fun w : V ↦ z + e - w) ⁻¹' (C : Set V))
    (hopen.preimage (continuous_const.sub continuous_id)) (by simpa [mem_preimage] using he)
  have hsum : w + (z + e - w) = z + e := by abel
  rw [← hsum]; exact C.add_mem hwC hwU

private lemma add_mem_closure_cone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} {x y : V} (hx : x ∈ closure (C : Set V)) (hy : y ∈ closure (C : Set V)) :
    x + y ∈ closure (C : Set V) := by
  have hsub := image_closure_subset_closure_image (s := (C : Set V) ×ˢ (C : Set V))
    (f := fun p : V × V ↦ p.1 + p.2) continuous_add
  refine closure_mono ?_ (hsub ⟨(x, y), by rw [closure_prod_eq]; exact ⟨hx, hy⟩, rfl⟩)
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact C.add_mem ha hb

private lemma tendsto_iteratedBackDiff_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} {f : V → ℝ} (hcont : ContinuousOn f (closure (C : Set V)))
    {e : V} (he : e ∈ (C : Set V)) (vs : List V) (hvs : ∀ v ∈ vs, v ∈ closure (C : Set V))
    {γ : ℝ → V} {x : V} (hx : x ∈ closure (C : Set V))
    (hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hγ_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t ∈ closure (C : Set V)) :
    Tendsto (fun t : ℝ ↦ iteratedBackDiff (vs.map (· + t • e)) f (γ t))
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedBackDiff vs f x)) := by
  induction vs generalizing γ x with
  | nil =>
    simp only [List.map_nil, iteratedBackDiff_nil]
    exact (hcont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ_tend hγ_mem)
  | cons v vs ih =>
    simp only [List.map_cons, iteratedBackDiff_cons]
    have hv : v ∈ closure (C : Set V) := hvs v List.mem_cons_self
    have hvs' : ∀ w ∈ vs, w ∈ closure (C : Set V) := fun w hw ↦ hvs w (List.mem_cons_of_mem v hw)
    have hv_tend : Tendsto (fun t : ℝ ↦ v + t • e) (𝓝[>] (0 : ℝ)) (𝓝 v) := by
      have h0 : Tendsto (fun t : ℝ ↦ t • e) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • e)) := tendsto_id.smul_const e
      simpa using (tendsto_const_nhds.add h0).mono_left nhdsWithin_le_nhds
    have hγ'_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), γ t + (v + t • e) ∈ closure (C : Set V) := by
      filter_upwards [hγ_mem, self_mem_nhdsWithin] with t hγt ht
      exact add_mem_closure_cone hγt
        (add_mem_closure_cone hv (subset_closure (C.smul_mem (mem_Ioi.mp ht) he)))
    exact (ih hvs' hx hγ_tend hγ_mem).sub
      (ih hvs' (add_mem_closure_cone hx hv) (hγ_tend.add hv_tend) hγ'_mem)

/-- Continuity extension of `iteratedBackDiff_nonneg_of_cone_deriv` from an open nonempty convex
cone `C` to its closure `closure C`. -/
theorem iteratedBackDiff_nonneg_on_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : ConvexCone ℝ V} (hopen : IsOpen (C : Set V)) (hne : (C : Set V).Nonempty) {f : V → ℝ}
    (hcont : ContinuousOn f (closure (C : Set V))) (hf0 : ∀ x ∈ (C : Set V), 0 ≤ f x)
    (hcd : ContDiffOn ℝ ∞ f (C : Set V))
    (hderiv : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ (C : Set V), ∀ v : Fin k → V,
      (∀ i, v i ∈ (C : Set V)) → 0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k f x v)
    {vs : List V} (hvs : ∀ v ∈ vs, v ∈ closure (C : Set V))
    {x : V} (hx : x ∈ closure (C : Set V)) : 0 ≤ iteratedBackDiff vs f x := by
  obtain ⟨e, he⟩ := hne
  have hγ_tend : Tendsto (fun t : ℝ ↦ x + t • e) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ ↦ t • e) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • e)) := tendsto_id.smul_const e
    simpa using (tendsto_const_nhds.add h0).mono_left nhdsWithin_le_nhds
  have hγ_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • e ∈ closure (C : Set V) :=
    eventually_nhdsWithin_of_forall fun t ht ↦
      add_mem_closure_cone hx (subset_closure (C.smul_mem (mem_Ioi.mp ht) he))
  refine ge_of_tendsto (tendsto_iteratedBackDiff_curve hcont he vs hvs hx hγ_tend hγ_mem) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hte : t • e ∈ (C : Set V) := C.smul_mem (mem_Ioi.mp ht) he
  refine iteratedBackDiff_nonneg_of_cone_deriv hopen hf0 hcd hderiv ?_
    (add_mem_of_mem_closure_open_cone hopen hx hte)
  intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
  exact add_mem_of_mem_closure_open_cone hopen (hvs v hv) hte

end IteratedBackDiff

/-! ### 2. Multivariate Hausdorff Moment Problem on `[0, 1]^d` -/

section HausdorffMomentCube

/-- Uniqueness for the multivariate Hausdorff moment problem on `[0, 1]^d`: two finite Borel
measures on `Fin d → Set.Icc (0 : ℝ) 1` with identical multivariate polynomial moments coincide. -/
theorem hausdorff_moment_unique_cube {d : ℕ}
    {μ₁ μ₂ : Measure (Fin d → Icc (0 : ℝ) 1)} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (heq : ∀ k : Fin d → ℕ,
      ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂μ₁ = ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂μ₂) :
    μ₁ = μ₂ := by
  let Ω := Fin d → Icc (0 : ℝ) 1
  let coord : Fin d → C(Ω, ℝ) := fun i ↦
    ⟨fun u ↦ (u i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩
  let M : Set C(Ω, ℝ) := range fun k : Fin d → ℕ ↦ ∏ i : Fin d, coord i ^ k i
  have hM_one : (1 : C(Ω, ℝ)) ∈ M := ⟨0, by simp⟩
  have hM_mul : ∀ {f g : C(Ω, ℝ)}, f ∈ M → g ∈ M → f * g ∈ M := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, by simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]⟩
  let A : Subalgebra ℝ C(Ω, ℝ) :=
    { carrier := (Submodule.span ℝ M : Set C(Ω, ℝ))
      one_mem' := Submodule.subset_span hM_one
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      mul_mem' := fun {f g} hf hg ↦ by
        refine Submodule.span_induction (p := fun x _ ↦ x * g ∈ Submodule.span ℝ M) ?_
          (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
          (fun r _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hf
        intro x hx
        exact Submodule.span_induction (p := fun y _ ↦ x * y ∈ Submodule.span ℝ M)
          (fun _ hy ↦ Submodule.subset_span (hM_mul hx hy)) (by simp)
          (fun _ _ _ _ hy hz ↦ by rw [mul_add]; exact Submodule.add_mem _ hy hz)
          (fun r _ _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy) hg
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (Submodule.subset_span hM_one) }
  have hsep : A.SeparatesPoints := by
    intro u v huv
    obtain ⟨i, hi⟩ : ∃ i : Fin d, u i ≠ v i := by by_contra h; push Not at h; exact huv (funext h)
    refine ⟨⇑(coord i), ⟨coord i, show coord i ∈ Submodule.span ℝ M from Submodule.subset_span
      ⟨Pi.single i 1, by ext w; simp [coord, Pi.single_apply]⟩, rfl⟩, fun h ↦ hi (Subtype.ext h)⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint_A : ∀ g ∈ A, ∫ u, g u ∂μ₁ = ∫ u, g u ∂μ₂ := fun g hg ↦
    Submodule.span_induction (p := fun h _ ↦ ∫ u, h u ∂μ₁ = ∫ u, h u ∂μ₂)
      (by rintro _ ⟨k, rfl⟩; simpa [coord] using heq k) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by
        have hI : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (h : C(Ω, ℝ)), Integrable (fun u ↦ h u) μ :=
          fun _ _ h ↦
            h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [ContinuousMap.coe_add, Pi.add_apply]
        rw [integral_add (hI μ₁ g₁) (hI μ₁ g₂), integral_add (hI μ₂ g₁) (hI μ₂ g₂), h₁, h₂])
      (fun r _ _ h₁ ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply]; rw [integral_smul, integral_smul, h₁]) hg
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hf_cl : f.toContinuousMap ∈ closure (A : Set C(Ω, ℝ)) := by
    change f.toContinuousMap ∈ A.topologicalClosure; rw [hdense]; trivial
  have hle : ∀ ε : ℝ, 0 < ε →
      |∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| ≤ ε * ((μ₁ univ).toReal + (μ₂ univ).toReal) := by
    intro ε hε
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hf_cl ε hε
    have hpt : ∀ u : Ω, ‖f u - g u‖ ≤ ε := fun u ↦
      (ContinuousMap.norm_coe_le_norm (f.toContinuousMap - g) u).trans
        (le_of_lt (dist_eq_norm f.toContinuousMap g ▸ hdist))
    have hbound : ∀ (μ : Measure Ω) [IsFiniteMeasure μ],
        |∫ u, f u ∂μ - ∫ u, g u ∂μ| ≤ ε * (μ univ).toReal := fun μ _ ↦ by
      have hsub := norm_integral_le_of_norm_le_const (μ := μ) (f := fun u ↦ f u - g u) (C := ε)
        (Eventually.of_forall hpt)
      rw [integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        Real.norm_eq_abs] at hsub
      simpa [Measure.real] using hsub
    have htri : |∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| ≤
        |∫ u, f u ∂μ₁ - ∫ u, g u ∂μ₁| + |∫ u, f u ∂μ₂ - ∫ u, g u ∂μ₂| := by
      have hsp : ∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂ =
          (∫ u, f u ∂μ₁ - ∫ u, g u ∂μ₁) - (∫ u, f u ∂μ₂ - ∫ u, g u ∂μ₂) := by
        rw [hint_A g hgA]; ring
      rw [hsp]; exact abs_sub _ _
    linarith [hbound μ₁, hbound μ₂]
  have hzero : |∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| ≤ 0 := by
    by_contra hpos; push Not at hpos
    set M := (μ₁ univ).toReal + (μ₂ univ).toReal + 1
    have hμnn : 0 ≤ (μ₁ univ).toReal + (μ₂ univ).toReal := by positivity
    have hbad := hle (|∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| / (2 * M)) (by positivity)
    have hlt : |∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| / (2 * M) *
        ((μ₁ univ).toReal + (μ₂ univ).toReal) < |∫ u, f u ∂μ₁ - ∫ u, f u ∂μ₂| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

private lemma bernstein_1d_zero {E : Type*} [AddCommMonoid E] (v : E) :
    ∀ (N : ℕ) (F : E → ℝ) (x : E),
      ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * iteratedBackDiff (List.replicate (N - j) v) F (x + j • v) = F x := by
  intro N; induction N with
  | zero => intro F x; simp
  | succ N ih =>
    intro F x
    have ha : ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * iteratedBackDiff (List.replicate (N + 1 - j) v) F (x + j • v) =
        F x - F (x + v) := by
      rw [← ih (fun y ↦ F y - F (y + v)) x]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub : N + 1 - j = (N - j) + 1 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
      rw [hsub, List.replicate_succ, iteratedBackDiff_cons_eq_shift]
    have hb : ∑ j ∈ Finset.range (N + 1),
        (N.choose j : ℝ) * iteratedBackDiff (List.replicate (N - j) v) F (x + (j + 1) • v) =
        F (x + v) := by
      rw [← ih F (x + v)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_smul, one_smul, add_assoc, add_comm (j • v) v, ← add_assoc]
    rw [Finset.sum_range_succ', Finset.sum_range_succ (f := fun j ↦
      ((N + 1).choose (j + 1) : ℝ) *
        iteratedBackDiff (List.replicate (N + 1 - (j + 1)) v) F (x + (j + 1) • v))]
    rw [Finset.sum_range_succ'] at ha; rw [Finset.sum_range_succ] at hb
    have htail : ∑ j ∈ Finset.range N,
        ((N + 1).choose (j + 1) : ℝ) *
          iteratedBackDiff (List.replicate (N + 1 - (j + 1)) v) F (x + (j + 1) • v) =
      (∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) *
          iteratedBackDiff (List.replicate (N + 1 - (j + 1)) v) F (x + (j + 1) • v)) +
      (∑ j ∈ Finset.range N, (N.choose j : ℝ) *
          iteratedBackDiff (List.replicate (N - j) v) F (x + (j + 1) • v)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub]; ring
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, List.replicate_zero, iteratedBackDiff_nil] at ha hb ⊢
    linarith

private lemma bernstein_1d_descFactorial {E : Type*} [AddCommMonoid E] (v : E)
    (N k : ℕ) (hk : k ≤ N) (F : E → ℝ) (x : E) :
    ∑ j : Fin (N + 1), (N.choose j : ℝ) * (Nat.descFactorial j k : ℝ) *
      iteratedBackDiff (List.replicate (N - j) v) F (x + (j : ℕ) • v) =
    (Nat.descFactorial N k : ℝ) * F (x + k • v) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (N.choose j : ℝ) * (Nat.descFactorial j k : ℝ) *
    iteratedBackDiff (List.replicate (N - j) v) F (x + j • v)),
    ← bernstein_1d_zero v (N - k) F (x + k • v), Finset.mul_sum]
  have hsplit : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (Nat.descFactorial j k : ℝ) *
        iteratedBackDiff (List.replicate (N - j) v) F (x + j • v) =
      ∑ j ∈ Finset.Ico k (N + 1), (N.choose j : ℝ) * (Nat.descFactorial j k : ℝ) *
        iteratedBackDiff (List.replicate (N - j) v) F (x + j • v) := by
    symm
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
    intro j hj hnot
    have hlt : j < k := by simp only [Finset.mem_range, Finset.mem_Ico] at hj hnot; omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
  rw [hsplit]
  refine Finset.sum_bij (fun j _ ↦ j - k)
    (fun j hj ↦ Finset.mem_range.mpr (by rcases Finset.mem_Ico.mp hj with ⟨_, _⟩; omega))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have := (Finset.mem_Ico.mp hj₁).1; have := (Finset.mem_Ico.mp hj₂).1; omega)
    (fun j' hj' ↦ ⟨j' + k, Finset.mem_Ico.mpr
      ⟨by omega, by have := Finset.mem_range.mp hj'; omega⟩, by omega⟩) fun j hj ↦ ?_
  rcases Finset.mem_Ico.mp hj with ⟨hkj, _⟩
  have hchoose : N.choose j * j.descFactorial k = N.descFactorial k * (N - k).choose (j - k) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    have hc := Nat.choose_mul (n := N) (k := j) (s := k) hkj
    calc N.choose j * (k.factorial * j.choose k)
        = k.factorial * (N.choose j * j.choose k) := by ring
      _ = k.factorial * (N.choose k * (N - k).choose (j - k)) := by rw [hc]
      _ = k.factorial * N.choose k * (N - k).choose (j - k) := by ring
  have hchooseR : (N.choose j : ℝ) * (j.descFactorial k : ℝ) =
      (N.descFactorial k : ℝ) * ((N - k).choose (j - k) : ℝ) := by exact_mod_cast hchoose
  have hsub : N - j = N - k - (j - k) := by omega
  have hadd : x + j • v = x + k • v + (j - k) • v := by
    rw [add_assoc, ← add_smul, Nat.add_sub_of_le hkj]
  rw [hchooseR, hsub, hadd]; ring

private lemma bernstein_nd_descFactorial {E : Type*} [AddCommMonoid E] :
    ∀ {r : ℕ} (v : Fin r → E) (N : ℕ) (k : Fin r → ℕ), (∀ i, k i ≤ N) →
      ∀ (F : E → ℝ) (x : E),
        ∑ j : Fin r → Fin (N + 1),
          (∏ i, (N.choose (j i) : ℝ) * (Nat.descFactorial (j i) (k i) : ℝ)) *
            iteratedBackDiff ((List.finRange r).flatMap fun i ↦ List.replicate (N - j i) (v i))
              F (x + ∑ i, (j i : ℕ) • v i) =
        (∏ i, (Nat.descFactorial N (k i) : ℝ)) * F (x + ∑ i, k i • v i) := by
  intro r; induction r with
  | zero => intro v N k _ F x; simp
  | succ r ih =>
    intro v N k hk F x
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin (N + 1))),
      Fintype.sum_prod_type_right]
    have hinner : ∀ j' : Fin r → Fin (N + 1),
        ∑ j0 : Fin (N + 1),
          (let J : Fin (r + 1) → Fin (N + 1) := Fin.cons j0 j'
           (∏ i, (N.choose (J i) : ℝ) * (Nat.descFactorial (J i) (k i) : ℝ)) *
            iteratedBackDiff ((List.finRange (r +
              1)).flatMap fun i ↦ List.replicate (N - J i) (v i))
              F (x + ∑ i, (J i : ℕ) • v i)) =
        (Nat.descFactorial N (k 0) : ℝ) *
          (∏ i : Fin r, (N.choose (j' i) : ℝ) * (Nat.descFactorial (j' i) (k i.succ) : ℝ)) *
          iteratedBackDiff ((List.finRange r).flatMap fun i ↦ List.replicate (N - j' i) (v i.succ))
            F ((x + k 0 • v 0) + ∑ i : Fin r, (j' i : ℕ) • v i.succ) := by
      intro j'
      set L' := (List.finRange r).flatMap fun i ↦ List.replicate (N - j' i) (v i.succ)
      set c' := ∏ i : Fin r, (N.choose (j' i) : ℝ) * (Nat.descFactorial (j' i) (k i.succ) : ℝ)
      have hterm : ∀ j0 : Fin (N + 1),
          (let J : Fin (r + 1) → Fin (N + 1) := Fin.cons j0 j'
           (∏ i, (N.choose (J i) : ℝ) * (Nat.descFactorial (J i) (k i) : ℝ)) *
            iteratedBackDiff ((List.finRange (r +
              1)).flatMap fun i ↦ List.replicate (N - J i) (v i))
              F (x + ∑ i, (J i : ℕ) • v i)) =
          c' * ((N.choose j0 : ℝ) * (Nat.descFactorial j0 (k 0) : ℝ) *
            iteratedBackDiff (List.replicate (N - j0) (v 0)) (iteratedBackDiff L' F)
              ((x + ∑ i : Fin r, (j' i : ℕ) • v i.succ) + (j0 : ℕ) • v 0)) := by
        intro j0; dsimp only
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hlist : (List.finRange (r + 1)).flatMap
            (fun i ↦ List.replicate (N - (Fin.cons (α := fun _ ↦ Fin (N + 1)) j0 j' i)) (v i)) =
            List.replicate (N - j0) (v 0) ++ L' := by
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          simp [L']
        rw [hlist, iteratedBackDiff_append]
        have hadd : x + ((j0 : ℕ) • v 0 + ∑ i : Fin r, (j' i : ℕ) • v i.succ) =
            (x + ∑ i : Fin r, (j' i : ℕ) • v i.succ) + (j0 : ℕ) • v 0 := by
          rw [add_comm ((j0 : ℕ) • v 0), ← add_assoc]
        rw [hadd]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [bernstein_1d_descFactorial (v 0) N (k 0) (hk 0) (iteratedBackDiff L' F)
        (x + ∑ i : Fin r, (j' i : ℕ) • v i.succ)]
      have hcomm : (x + ∑ i : Fin r, (j' i : ℕ) • v i.succ) + k 0 • v 0 =
          (x + k 0 • v 0) + ∑ i : Fin r, (j' i : ℕ) • v i.succ := by
        rw [add_assoc, add_comm (∑ i : Fin r, (j' i : ℕ) • v i.succ), ← add_assoc]
      rw [hcomm]; ring
    simp_rw [show ∀ j' : Fin r → Fin (N + 1),
      (∑ j0 : Fin (N + 1),
        (∏ i : Fin (r + 1),
          (N.choose (Fin.consEquiv (fun _ ↦ Fin (N + 1)) (j0, j') i) : ℝ) *
          (Nat.descFactorial (Fin.consEquiv (fun _ ↦ Fin (N + 1)) (j0, j') i) (k i) : ℝ)) *
        iteratedBackDiff ((List.finRange (r + 1)).flatMap fun i ↦
            List.replicate (N - Fin.consEquiv (fun _ ↦ Fin (N + 1)) (j0, j') i) (v i))
          F (x + ∑ i, (Fin.consEquiv (fun _ ↦ Fin (N + 1)) (j0, j') i : ℕ) • v i)) = _ from
      fun j' ↦ hinner j']
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [ih (fun i ↦ v i.succ) N (fun i ↦ k i.succ) (fun i ↦ hk i.succ) F (x + k 0 • v 0),
      Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc]
    ring

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_i : |a i| ≤ 1 := ha i (Finset.mem_insert_self i s)
    have hb_s : |∏ j ∈ s, b j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _)
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))
    have hsplit : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j := by ring
    rw [hsplit]
    have h1 := add_le_add
      (mul_le_mul_of_nonneg_right ha_i (abs_nonneg (∏ j ∈ s, a j - ∏ j ∈ s, b j)))
      (mul_le_mul_of_nonneg_left hb_s (abs_nonneg (a i - b i)))
    have h2 : |a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) + (a i - b i) * ∏ j ∈ s, b j| ≤
        |a i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| + |a i - b i| * |∏ j ∈ s, b j| := by
      simpa only [abs_mul] using
        abs_add_le (a i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)) ((a i - b i) * ∏ j ∈ s, b j)
    linarith [ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))]

private lemma abs_pow_div_sub_descFactorial_ratio_le {j N m : ℕ} (hj : j ≤ N) (hN : m < N) :
    |((j : ℝ) / N) ^ m - (j.descFactorial m : ℝ) / (N.descFactorial m : ℝ)| ≤
      (m : ℝ) ^ 2 / ((N : ℝ) - m) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le m) hN
  have hNm_pos : (0 : ℝ) < (N : ℝ) - m := by
    have : (m : ℝ) < N := by exact_mod_cast hN
    linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hjm : j < m
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjm, Nat.cast_zero, zero_div, sub_zero,
        abs_of_nonneg (by positivity)]
      have h1 : (j : ℝ) / N ≤ (m : ℝ) / N := by gcongr
      have h2 : (m : ℝ) / N ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hN.le
      have hstep : ((m : ℝ) / N) ^ m = ((m : ℝ) / N) ^ (m - 1) * ((m : ℝ) / N) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
      have hpow : ((j : ℝ) / N) ^ m ≤ (m : ℝ) / N :=
        (pow_le_pow_left₀ (by positivity) h1 m).trans <| by
          rw [hstep]
          exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) h2) (by positivity)).trans
            (one_mul _).le
      refine hpow.trans ?_
      rw [div_le_div_iff₀ hNpos hNm_pos]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hm2 hNpos.le]
    · push Not at hjm
      have hdesc_j : (j.descFactorial m : ℝ) = ∏ r ∈ Finset.range m, ((j : ℝ) - r) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        exact Finset.prod_congr rfl fun r hr ↦ Nat.cast_sub ((Finset.mem_range.mp hr).le.trans hjm)
      have hdesc_N : (N.descFactorial m : ℝ) = ∏ r ∈ Finset.range m, ((N : ℝ) - r) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        exact Finset.prod_congr rfl fun r hr ↦
          Nat.cast_sub ((Finset.mem_range.mp hr).le.trans hN.le)
      have hpow_prod : ((j : ℝ) / N) ^ m = ∏ _r ∈ Finset.range m, ((j : ℝ) / N) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow_prod, hdesc_j, hdesc_N, ← Finset.prod_div_distrib]
      refine (abs_prod_sub_prod_le (Finset.range m) _ _
        (fun _ _ ↦ by rw [abs_of_nonneg (by positivity), div_le_one hNpos]; exact_mod_cast hj)
        (fun r hr ↦ by
          have hrlt : (r : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hr
          have hjmR : (m : ℝ) ≤ j := by exact_mod_cast hjm
          have hjNR : (j : ℝ) ≤ N := by exact_mod_cast hj
          have hden : 0 < (N : ℝ) - r := by linarith
          rw [abs_of_nonneg (div_nonneg (by linarith) hden.le),
            div_le_one hden]; linarith)).trans ?_
      have hterm : ∀ r ∈ Finset.range m,
          |(j : ℝ) / N - ((j : ℝ) - r) / ((N : ℝ) - r)| ≤ (m : ℝ) / ((N : ℝ) - m) := by
        intro r hr
        have hrlt : (r : ℝ) < m := by exact_mod_cast Finset.mem_range.mp hr
        have hjNR : (j : ℝ) ≤ N := by exact_mod_cast hj
        have hden : 0 < (N : ℝ) - r := by linarith
        have hdiff : (j : ℝ) / N - ((j : ℝ) - r) / ((N : ℝ) - r) =
            ((N : ℝ) - j) * r / (N * ((N : ℝ) - r)) := by
          field_simp [hNpos.ne', hden.ne']; ring
        rw [hdiff, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hNm_pos]
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hNj : (N : ℝ) - j ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) j]
        calc ((N : ℝ) - j) * r * ((N : ℝ) - m)
            ≤ (N * m) * ((N : ℝ) - m) := by gcongr
          _ ≤ (N * m) * ((N : ℝ) - r) := by gcongr
          _ = m * (N * ((N : ℝ) - r)) := by ring
      calc ∑ r ∈ Finset.range m, |(j : ℝ) / N - ((j : ℝ) - r) / ((N : ℝ) - r)|
          ≤ ∑ _r ∈ Finset.range m, ((m : ℝ) / ((N : ℝ) - m)) := Finset.sum_le_sum hterm
        _ = (m : ℝ) ^ 2 / ((N : ℝ) - m) := by simp; ring

/-- Existence for the multivariate Hausdorff moment problem on `[0, 1]^d`: any function `Ψ` on
`[0, ∞)^d` with nonnegative iterated backward differences along `piNonnegCone d` admits, for every
step size `h > 0`, a finite Borel measure `μ` on `[0, 1]^d` whose moments equal `Ψ (h • k)`. -/
theorem hausdorff_moment_exists_cube {d : ℕ} {Ψ : (Fin d → ℝ) → ℝ} {h : ℝ} (hh : 0 < h)
    (hbd : ∀ vs : List (Fin d → ℝ),
      (∀ v ∈ vs, v ∈ (piNonnegCone d : Set (Fin d → ℝ))) →
      ∀ x ∈ (piNonnegCone d : Set (Fin d → ℝ)), 0 ≤ iteratedBackDiff vs Ψ x) :
    ∃ μ : Measure (Fin d → Icc (0 : ℝ) 1), IsFiniteMeasure μ ∧
      ∀ k : Fin d → ℕ, ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂μ = Ψ (fun i ↦ h * (k i : ℝ)) := by
  let Ω := Fin d → Icc (0 : ℝ) 1
  let eVec : Fin d → (Fin d → ℝ) := fun i ↦ h • Pi.single i (1 : ℝ)
  have he_mem : ∀ i : Fin d, eVec i ∈ (piNonnegCone d : Set (Fin d → ℝ)) := fun i l ↦ by
    simp only [eVec, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> linarith
  have hsum_e : ∀ (m : Fin d → ℕ), (0 : Fin d → ℝ) + ∑ i : Fin d, m i • eVec i =
      fun i ↦ h * (m i : ℝ) := fun m ↦ by ext i; simp [eVec, Pi.single_apply, mul_comm]
  let w : (N : ℕ) → (Fin d → Fin (N + 1)) → ℝ := fun N j ↦
    (∏ i : Fin d, (N.choose (j i) : ℝ)) *
      iteratedBackDiff ((List.finRange d).flatMap fun i ↦ List.replicate (N - j i) (eVec i))
        Ψ (fun i ↦ h * ((j i : ℕ) : ℝ))
  have hw_nonneg : ∀ (N : ℕ) (j : Fin d → Fin (N + 1)), 0 ≤ w N j := fun N j ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
      (hbd _ (fun v hv ↦ by
        rcases List.mem_flatMap.mp hv with ⟨i, _, hr⟩
        rw [List.eq_of_mem_replicate hr]; exact he_mem i) _ (fun i ↦ by positivity))
  have hw_sum : ∀ N : ℕ, ∑ j : Fin d → Fin (N + 1), w N j = Ψ 0 := fun N ↦ by
    have h0 := bernstein_nd_descFactorial eVec N 0 (fun _ ↦ Nat.zero_le N) Ψ 0
    simp only [Pi.zero_apply, Nat.descFactorial_zero, Nat.cast_one, mul_one, Finset.prod_const_one,
      one_mul, zero_smul, Finset.sum_const_zero, add_zero] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum_e (fun i ↦ (j i : ℕ))]
  have hw_desc : ∀ (N : ℕ) (k : Fin d → ℕ), (∀ i, k i ≤ N) →
      ∑ j : Fin d → Fin (N + 1), w N j * ∏ i : Fin d, ((Nat.descFactorial (j i) (k i) : ℝ) /
        (Nat.descFactorial N (k i) : ℝ)) = Ψ (fun i ↦ h * (k i : ℝ)) := by
    intro N k hk
    have hdesc := bernstein_nd_descFactorial eVec N k hk Ψ 0
    have hden_ne : (∏ i : Fin d, (Nat.descFactorial N (k i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast (Nat.descFactorial_pos.mpr (hk i)).ne'
    rw [hsum_e k] at hdesc
    have hnum : ∑ j : Fin d →
      Fin (N + 1), w N j * ∏ i : Fin d, (Nat.descFactorial (j i) (k i) : ℝ) =
        (∏ i : Fin d, (Nat.descFactorial N (k i) : ℝ)) * Ψ (fun i ↦ h * (k i : ℝ)) := by
      rw [← hdesc]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, hsum_e (fun i ↦ (j i : ℕ)), Finset.prod_mul_distrib]; ring
    calc ∑ j : Fin d → Fin (N + 1), w N j * ∏ i : Fin d, ((Nat.descFactorial (j i) (k i) : ℝ) /
            (Nat.descFactorial N (k i) : ℝ))
        = (∑ j : Fin d → Fin (N + 1), w N j * ∏ i : Fin d, (Nat.descFactorial (j i) (k i) : ℝ)) /
            (∏ i : Fin d, (Nat.descFactorial N (k i) : ℝ)) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.prod_div_distrib, mul_div_assoc]
      _ = Ψ (fun i ↦ h * (k i : ℝ)) := by rw [hnum, mul_div_cancel_left₀ _ hden_ne]
  have hΨ0_nonneg : 0 ≤ Ψ 0 := hbd [] (by simp) 0 (zero_mem_piNonnegCone d)
  rcases eq_or_lt_of_le hΨ0_nonneg with hΨ0_zero | hΨ0_pos
  · refine ⟨0, inferInstance, fun k ↦ ?_⟩
    simp only [integral_zero_measure]
    set N := ∑ i : Fin d, k i
    have hw0 : ∀ j : Fin d → Fin (N + 1), w N j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hw_nonneg N j')).mp
        (by rw [hw_sum N, ← hΨ0_zero]) j (Finset.mem_univ j)
    have hkd := hw_desc N k fun i ↦
      Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simpa [hw0] using hkd
  · let gridPt : (n : ℕ) → (Fin d → Fin (n + 2)) → Ω := fun n j i ↦
      ⟨((j i : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ), ⟨by positivity, (div_le_one (by positivity)).mpr
        (by exact_mod_cast Nat.le_of_lt_succ (j i).isLt)⟩⟩
    let μseq : ℕ → Measure Ω := fun n ↦
      Measure.sum fun j : Fin d → Fin (n + 2) ↦
        ENNReal.ofReal (w (n + 1) j / Ψ 0) • Measure.dirac (gridPt n j)
    have hprob : ∀ n : ℕ, IsProbabilityMeasure (μseq n) := fun n ↦ ⟨by
      simp only [μseq, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (hw_nonneg _ _) hΨ0_pos.le),
        ← Finset.sum_div, hw_sum (n + 1), div_self hΨ0_pos.ne', ENNReal.ofReal_one]⟩
    let Pseq : ℕ → ProbabilityMeasure Ω := fun n ↦ ⟨μseq n, hprob n⟩
    have htight : IsTightMeasureSet {((P : ProbabilityMeasure Ω) : Measure Ω) | P ∈ range Pseq}
      := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      exact fun ε _ ↦ ⟨univ, isCompact_univ, fun μ _ ↦ by simp⟩
    obtain ⟨P, _, hPcluster⟩ := (isCompact_closure_of_isTightMeasureSet htight).exists_mapClusterPt
      (f := atTop) (u := Pseq) (by
        rw [Filter.map_le_iff_le_comap, Filter.comap_principal, Filter.le_principal_iff]
        exact Filter.Eventually.of_forall fun n ↦ subset_closure (show Pseq n ∈ range Pseq from ⟨n,
          rfl⟩))
    have hmoment_tendsto : ∀ k : Fin d → ℕ,
        Tendsto (fun n : ℕ ↦ ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂(Pseq n : Measure Ω))
          atTop (𝓝 (Ψ (fun i ↦ h * (k i : ℝ)) / Ψ 0)) := by
      intro k
      set K := ∑ i : Fin d, k i
      have herr_tend : Tendsto (fun n : ℕ ↦
          ∑ i : Fin d, (k i : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) - k i)) atTop (𝓝 0) := by
        simpa [sub_eq_add_neg] using tendsto_finset_sum_real Finset.univ fun i _ ↦
          tendsto_const_nhds.div_atTop
            (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_add
              (tendsto_const_nhds (x := -(k i : ℝ))))
      refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ herr_tend)
      filter_upwards [eventually_gt_atTop K] with n hn
      have hkN : ∀ i : Fin d, k i < n + 1 := fun i ↦
        lt_of_le_of_lt (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)) (by omega)
      have hint : ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂(Pseq n : Measure Ω) =
          (∑ j : Fin d → Fin (n + 2),
            w (n + 1) j * ∏ i : Fin d, (((j i : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k i) / Ψ 0 := by
        change ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂(μseq n) = _
        have hcont_k : Continuous (fun u : Ω ↦ ∏ i : Fin d, (u i : ℝ) ^ k i) :=
          continuous_finset_prod_real _ fun i _ ↦
            (continuous_subtype_val.comp (continuous_apply i)).pow _
        have : IsProbabilityMeasure (μseq n) := hprob n
        rw [integral_sum_measure (hcont_k.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), tsum_fintype, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (hw_nonneg _ _) hΨ0_pos.le),
          integral_dirac, smul_eq_mul, div_mul_eq_mul_div]
      rw [Real.norm_eq_abs, hint, ← hw_desc (n + 1) k (fun i ↦ (hkN i).le), ← sub_div,
        ← Finset.sum_sub_distrib, abs_div, abs_of_pos hΨ0_pos]
      calc |∑ j : Fin d → Fin (n + 2),
            (w (n + 1) j * ∏ i : Fin d, (((j i : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k i -
              w (n + 1) j * ∏ i : Fin d,
                ((Nat.descFactorial (j i) (k i) : ℝ) / (Nat.descFactorial (n + 1) (k i) : ℝ)))| /
          Ψ 0
          ≤ (∑ j : Fin d → Fin (n + 2),
              w (n + 1) j * ∑ i : Fin d, (k i : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) - k i)) / Ψ 0 := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nonneg _ _)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg _ _)
            refine (abs_prod_sub_prod_le Finset.univ _ _ ?_ ?_).trans
              (Finset.sum_le_sum fun i _ ↦
                abs_pow_div_sub_descFactorial_ratio_le (Nat.le_of_lt_succ (j i).isLt) (hkN i))
            · intro i _
              rw [abs_of_nonneg (by positivity)]
              exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
                (by exact_mod_cast Nat.le_of_lt_succ (j i).isLt))
            · intro i _
              have hposN : (0 : ℝ) < ((n + 1).descFactorial (k i) : ℝ) := by
                exact_mod_cast Nat.descFactorial_pos.mpr (hkN i).le
              rw [abs_of_nonneg (by positivity), div_le_one hposN]
              exact_mod_cast Nat.descFactorial_le (k i) (Nat.le_of_lt_succ (j i).isLt)
        _ = ∑ i : Fin d, (k i : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) - k i) := by
            rw [← Finset.sum_mul, hw_sum (n + 1), mul_div_cancel_left₀ _ hΨ0_pos.ne']
    let μ : Measure Ω := ENNReal.ofReal (Ψ 0) • (P : Measure Ω)
    refine ⟨μ, ⟨by simp [μ, measure_univ]⟩, fun k ↦ ?_⟩
    let fk : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun u ↦ ∏ i : Fin d, (u i : ℝ) ^ k i,
        continuous_finset_prod_real _ fun i _ ↦
          (continuous_subtype_val.comp (continuous_apply i)).pow _⟩
    have hcont_int : Continuous (fun Q : ProbabilityMeasure Ω ↦ ∫ u, fk u ∂(Q : Measure Ω)) :=
      continuous_iff_continuousAt.mpr fun Q ↦
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) fk
    have hcl_val : ClusterPt (∫ u, fk u ∂(P : Measure Ω))
        (Filter.map (fun n ↦ ∫ u, fk u ∂(Pseq n : Measure Ω)) atTop) := by
      have h1 : ClusterPt (∫ u, fk u ∂(P : Measure Ω))
          (Filter.map (fun Q : ProbabilityMeasure Ω ↦ ∫ u, fk u ∂(Q : Measure Ω))
            (Filter.map Pseq atTop)) :=
        (mapClusterPt_def.mp hPcluster).map hcont_int.continuousAt tendsto_map
      rwa [Filter.map_map] at h1
    have heq_val : ∫ u, fk u ∂(P : Measure Ω) = Ψ (fun i ↦ h * (k i : ℝ)) / Ψ 0 :=
      eq_of_nhds_neBot (hcl_val.mono (hmoment_tendsto k))
    change ∫ u, fk u ∂(ENNReal.ofReal (Ψ 0) • (P : Measure Ω)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal hΨ0_pos.le, smul_eq_mul, heq_val]
    exact mul_div_cancel₀ _ hΨ0_pos.ne'

end HausdorffMomentCube

/-! ### 3. Simplicial-Cone Bernstein–Hausdorff–Widder Theorem -/

section SimplicialBernstein

private noncomputable def expCubeMap (d : ℕ) (s : Fin d → ℝ) : Fin d → Icc (0 : ℝ) 1 :=
  fun i ↦ ⟨Real.exp (-(max (s i) 0)),
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [le_max_right (s i) 0])⟩⟩

private lemma continuous_expCubeMap (d : ℕ) : Continuous (expCubeMap d) :=
  continuous_pi fun i ↦ Continuous.subtype_mk
    (Real.continuous_exp.comp ((continuous_apply i).max continuous_const).neg) _

private noncomputable def negLogMap (d : ℕ) (u : Fin d → Icc (0 : ℝ) 1) : Fin d → ℝ :=
  fun i ↦ -Real.log (u i : ℝ)

private lemma measurable_negLogMap (d : ℕ) : Measurable (negLogMap d) :=
  measurable_pi_iff.mpr fun i ↦
    (Real.measurable_log.comp (continuous_subtype_val.comp (continuous_apply i)).measurable).neg

private lemma negLogMap_mem_piNonnegCone {d : ℕ} (u : Fin d → Icc (0 : ℝ) 1) :
    negLogMap d u ∈ (piNonnegCone d : Set (Fin d → ℝ)) := fun i ↦ by
  simp only [negLogMap, neg_nonneg]; exact Real.log_nonpos (u i).2.1 (u i).2.2

private lemma negLogMap_expCubeMap {d : ℕ} {s : Fin d → ℝ}
    (hs : s ∈ (piNonnegCone d : Set (Fin d → ℝ))) : negLogMap d (expCubeMap d s) = s := by
  ext i; simp [negLogMap, expCubeMap, max_eq_left (hs i)]

private lemma piNonnegCone_eq_pi (d : ℕ) :
    (piNonnegCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ici (0 : ℝ)) := by
  ext x; simp only [SetLike.mem_coe, mem_piNonnegCone, Set.mem_pi, mem_univ, mem_Ici,
    forall_true_left]

private lemma piPosCone_eq_pi (d : ℕ) :
    (piPosCone d : Set (Fin d → ℝ)) = Set.pi univ (fun _ : Fin d ↦ Ioi (0 : ℝ)) := by
  ext x; simp only [SetLike.mem_coe, mem_piPosCone, Set.mem_pi, mem_univ, mem_Ioi, forall_true_left]

private lemma isClosed_piNonnegCone (d : ℕ) : IsClosed (piNonnegCone d : Set (Fin d → ℝ)) := by
  rw [piNonnegCone_eq_pi]; exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

private lemma closure_piPosCone (d : ℕ) :
    closure (piPosCone d : Set (Fin d → ℝ)) = (piNonnegCone d : Set (Fin d → ℝ)) := by
  rw [piPosCone_eq_pi, piNonnegCone_eq_pi, closure_pi_set]; ext x; simp [closure_Ioi]

private lemma isOpen_piPosCone (d : ℕ) : IsOpen (piPosCone d : Set (Fin d → ℝ)) := by
  rw [piPosCone_eq_pi]; exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi

/-- Uniqueness of finite Borel measures supported on `piNonnegCone d = [0, ∞)^d` from their
Laplace transforms on `piNonnegCone d`. -/
theorem laplace_piNonnegCone_unique {d : ℕ}
    {ν₁ ν₂ : Measure (Fin d → ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ν₁ (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0)
    (h₂ : ν₂ (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0)
    (heq : ∀ t ∈ (piNonnegCone d : Set (Fin d → ℝ)),
      ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν₁ =
      ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν₂) :
    ν₁ = ν₂ := by
  let φ := expCubeMap d
  have hφ_meas : Measurable φ := (continuous_expCubeMap d).measurable
  have hmap_eq : ν₁.map φ = ν₂.map φ := by
    refine hausdorff_moment_unique_cube fun k ↦ ?_
    have hint : ∀ (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν],
        ν (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0 →
        ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂(ν.map φ) =
          ∫ s in (piNonnegCone d : Set (Fin d → ℝ)),
            Real.exp (-(∑ i : Fin d, (k i : ℝ) * s i)) ∂ν := fun ν _ hν ↦ by
      have hcont_m : Continuous (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ k i) :=
        continuous_finset_prod_real _ fun i _ ↦
          (continuous_subtype_val.comp (continuous_apply i)).pow _
      rw [integral_map hφ_meas.aemeasurable hcont_m.aestronglyMeasurable]
      have hrest : ν.restrict (piNonnegCone d : Set (Fin d → ℝ)) = ν :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)
      conv_lhs => rw [← hrest]
      refine setIntegral_congr_fun (isClosed_piNonnegCone d).measurableSet fun s hs ↦ ?_
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [φ, expCubeMap, max_eq_left (hs i), ← Real.exp_nat_mul]; congr 1; ring
    rw [hint ν₁ h₁, hint ν₂ h₂]
    exact heq (fun i ↦ (k i : ℝ)) (fun i ↦ Nat.cast_nonneg _)
  ext A hA
  let B := negLogMap d ⁻¹' A
  have hpre : ∀ (ν : Measure (Fin d → ℝ)), ν (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0 →
      ν A = (ν.map φ) B := fun ν hν ↦ by
    rw [Measure.map_apply hφ_meas ((measurable_negLogMap d) hA)]
    have hset : A ∩ (piNonnegCone d : Set (Fin d → ℝ)) =
        (φ ⁻¹' B) ∩ (piNonnegCone d : Set (Fin d → ℝ)) := by
      ext s; simp only [mem_inter_iff, mem_preimage, B]
      exact and_congr_left fun hs ↦ by rw [negLogMap_expCubeMap hs]
    have hdrop : ∀ S : Set (Fin d → ℝ), ν S = ν (S ∩ (piNonnegCone d : Set (Fin d → ℝ))) :=
      fun S ↦ by
      have h := measure_inter_add_sdiff S (isClosed_piNonnegCone d).measurableSet (μ := ν)
      have hdiff : ν (S \ (piNonnegCone d : Set (Fin d → ℝ))) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hν
      rw [hdiff, add_zero] at h; exact h.symm
    rw [hdrop A, hset, ← hdrop (φ ⁻¹' B)]
  rw [hpre ν₁ h₁, hpre ν₂ h₂, hmap_eq]

private lemma tendsto_laplace_of_tendsto {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    {tseq : ℕ → Fin d → ℝ} {t : Fin d → ℝ}
    (htseq : ∀ n, tseq n ∈ (piNonnegCone d : Set (Fin d → ℝ)))
    (htend : Tendsto tseq atTop (𝓝 t)) :
    Tendsto (fun n ↦ ∫ s in (piNonnegCone d : Set (Fin d → ℝ)),
        Real.exp (-(∑ i, tseq n i * s i)) ∂ν)
      atTop (𝓝 (∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro n
    exact (show Continuous (fun s : Fin d → ℝ ↦ Real.exp (-(∑ i, tseq n i * s i))) by
      fun_prop).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem (isClosed_piNonnegCone d).measurableSet] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (htseq n i) (hs i)
  · refine Eventually.of_forall fun s ↦
      Real.continuous_exp.continuousAt.tendsto.comp (Tendsto.neg ?_)
    exact tendsto_finset_sum_real Finset.univ fun i _ ↦
      ((continuous_apply i).continuousAt.tendsto.comp htend).mul_const (s i)

/-- Uniqueness of finite Borel measures supported on `piNonnegCone d = [0, ∞)^d` from their
Laplace transforms on the open orthant `piPosCone d = (0, ∞)^d`. -/
theorem laplace_piPosCone_unique {d : ℕ}
    {ν₁ ν₂ : Measure (Fin d → ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h₁ : ν₁ (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0)
    (h₂ : ν₂ (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0)
    (heq : ∀ t ∈ (piPosCone d : Set (Fin d → ℝ)),
      ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν₁ =
      ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν₂) :
    ν₁ = ν₂ := by
  refine laplace_piNonnegCone_unique h₁ h₂ fun t ht ↦ ?_
  let tseq : ℕ → Fin d → ℝ := fun n i ↦ t i + 1 / ((n + 1 : ℕ) : ℝ)
  have htpos : ∀ n, tseq n ∈ (piPosCone d : Set (Fin d → ℝ)) := fun n i ↦ by
    have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [ht i]
  have htend : Tendsto tseq atTop (𝓝 t) := tendsto_pi_nhds.mpr fun i ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [add_zero] using (tendsto_const_nhds (x := t i)).add h0
  have hL1 := tendsto_laplace_of_tendsto ν₁ (fun n i ↦ (htpos n i).le) htend
  have hL2 := tendsto_laplace_of_tendsto ν₂ (fun n i ↦ (htpos n i).le) htend
  exact tendsto_nhds_unique (hL1.congr fun n ↦ heq (tseq n) (htpos n)) hL2

/-- **Multivariate simplicial-cone Bernstein–Hausdorff–Widder theorem**: a function `Ψ` on
`piNonnegCone d = [0, ∞)^d` that is continuous on `[0, ∞)^d`, smooth on `(0, ∞)^d`, and satisfies
`0 ≤ Ψ x` and `0 ≤ (-1)^k D^k Ψ(x)[v₁, ..., vₖ]` for all `k ≥ 1` and `x, vᵢ ∈ (0, ∞)^d` is the
Laplace transform of a unique finite Borel measure `ν` supported on `[0, ∞)^d`. -/
theorem simplicial_bernstein_hausdorff_widder {d : ℕ} {Ψ : (Fin d → ℝ) → ℝ}
    (hcont : ContinuousOn Ψ (piNonnegCone d : Set (Fin d → ℝ)))
    (h0 : ∀ x ∈ (piPosCone d : Set (Fin d → ℝ)), 0 ≤ Ψ x)
    (hcd : ContDiffOn ℝ ∞ Ψ (piPosCone d : Set (Fin d → ℝ)))
    (hderiv : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ (piPosCone d : Set (Fin d → ℝ)),
      ∀ v : Fin k → (Fin d → ℝ), (∀ i, v i ∈ (piPosCone d : Set (Fin d → ℝ))) →
        0 ≤ (-1 : ℝ) ^ k * iteratedFDeriv ℝ k Ψ x v) :
    ∃! ν : Measure (Fin d → ℝ),
      IsFiniteMeasure ν ∧
      ν (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0 ∧
      ∀ t ∈ (piNonnegCone d : Set (Fin d → ℝ)),
        Ψ t = ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν := by
  have hbd : ∀ vs : List (Fin d → ℝ),
      (∀ v ∈ vs, v ∈ (piNonnegCone d : Set (Fin d → ℝ))) →
      ∀ x ∈ (piNonnegCone d : Set (Fin d → ℝ)), 0 ≤ iteratedBackDiff vs Ψ x := fun vs hvs x hx ↦ by
    rw [← closure_piPosCone] at hvs hx
    exact iteratedBackDiff_nonneg_on_closure (isOpen_piPosCone d)
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩ (by rwa [closure_piPosCone]) h0 hcd hderiv hvs hx
  have hdyadic : ∀ m : ℕ, ∃ μ : Measure (Fin d → Icc (0 : ℝ) 1), IsFiniteMeasure μ ∧
      ∀ k : Fin d → ℕ, ∫ u, ∏ i : Fin d, (u i : ℝ) ^ k i ∂μ =
        Ψ (fun i ↦ (k i : ℝ) / (2 : ℝ) ^ m) := fun m ↦ by
    obtain ⟨μ, hfin, hmom⟩ := hausdorff_moment_exists_cube (d := d) (Ψ := Ψ)
      (h := 1 / (2 : ℝ) ^ m) (by positivity) hbd
    exact ⟨μ, hfin, fun k ↦ by convert hmom k using 2; ext i; ring⟩
  choose μ hμ_fin hμ_mom using hdyadic
  let powMap : ℕ → (Fin d → Icc (0 : ℝ) 1) → (Fin d → Icc (0 : ℝ) 1) := fun m u i ↦
    ⟨(u i : ℝ) ^ (2 ^ m), ⟨pow_nonneg (u i).2.1 _, pow_le_one₀ (u i).2.1 (u i).2.2⟩⟩
  have hpow_cont : ∀ m : ℕ, Continuous (powMap m) := fun m ↦
    continuous_pi fun i ↦ Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_apply i)).pow (2 ^ m)) _
  have hcompat : ∀ m : ℕ, (μ m).map (powMap m) = μ 0 := fun m ↦ by
    have : IsFiniteMeasure (μ m) := hμ_fin m
    have : IsFiniteMeasure (μ 0) := hμ_fin 0
    have : IsFiniteMeasure ((μ m).map (powMap m)) := Measure.isFiniteMeasure_map (μ m) (powMap m)
    refine hausdorff_moment_unique_cube fun k ↦ ?_
    have hcont_k : Continuous (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ k i) :=
      continuous_finset_prod_real _ fun i _ ↦
        (continuous_subtype_val.comp (continuous_apply i)).pow _
    rw [integral_map (hpow_cont m).measurable.aemeasurable hcont_k.aestronglyMeasurable]
    have hpow_eq : (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, ((powMap m u) i : ℝ) ^ k i) =
        (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ (2 ^ m * k i)) := by
      ext u; exact Finset.prod_congr rfl fun i _ ↦ by simp [powMap, ← pow_mul]
    rw [hpow_eq, hμ_mom m (fun i ↦ 2 ^ m * k i), hμ_mom 0 k]
    congr 1; ext i; simp [Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hcoord_zero : ∀ i₀ : Fin d, μ 0 {u | (u i₀ : ℝ) = 0} = 0 := by
    intro i₀
    have : IsFiniteMeasure (μ 0) := hμ_fin 0
    let Spos : Set (Fin d → Icc (0 : ℝ) 1) := {u | 0 < (u i₀ : ℝ)}
    have hSpos_meas : MeasurableSet Spos :=
      measurableSet_lt measurable_const
        (continuous_subtype_val.comp (continuous_apply i₀)).measurable
    let e₀ : Fin d → ℕ := Pi.single i₀ 1
    have hrhs_tend : Tendsto (fun m : ℕ ↦ Ψ (fun i ↦ (e₀ i : ℝ) / (2 : ℝ) ^ m)) atTop (𝓝 (Ψ 0)) :=
      (hcont 0 (zero_mem_piNonnegCone d)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_pi_nhds.mpr fun i ↦ by
            simpa using tendsto_const_nhds.div_atTop
              (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
          (Eventually.of_forall fun m i ↦ by positivity))
    have hlhs_eq : ∀ m : ℕ, ∫ u, (u i₀ : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ m) ∂(μ 0) =
        Ψ (fun i ↦ (e₀ i : ℝ) / (2 : ℝ) ^ m) := fun m ↦ by
      have : IsFiniteMeasure (μ m) := hμ_fin m
      have hcr : Continuous (fun u : Fin d → Icc (0 : ℝ) 1 ↦
          (u i₀ : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ m)) :=
        (continuous_subtype_val.comp (continuous_apply i₀)).rpow_const
          (fun _ ↦ Or.inr (by positivity))
      rw [← hcompat m, integral_map (hpow_cont m).measurable.aemeasurable hcr.aestronglyMeasurable]
      have hsimp : (fun u : Fin d → Icc (0 : ℝ) 1 ↦
          ((powMap m u) i₀ : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ m)) =
          (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ e₀ i) := by
        ext u
        have hr : ((u i₀ : ℝ) ^ (2 ^ m)) ^ ((1 : ℝ) / (2 : ℝ) ^ m) = (u i₀ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (u i₀).2.1]
          have h1 : ((2 ^ m : ℕ) : ℝ) * (1 / (2 : ℝ) ^ m) = 1 := by push_cast; field_simp
          rw [h1, Real.rpow_one]
        simp only [powMap, hr, e₀, Pi.single_apply, pow_ite, pow_one, pow_zero,
          Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsimp, hμ_mom m e₀]
    have hlhs_tend : Tendsto (fun m : ℕ ↦ ∫ u, (u i₀ : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ m) ∂(μ 0))
        atTop (𝓝 (∫ u, Spos.indicator (fun _ ↦ (1 : ℝ)) u ∂(μ 0))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((continuous_subtype_val.comp (continuous_apply i₀)).rpow_const
          (fun _ ↦ Or.inr (by positivity))).aestronglyMeasurable)
        (integrable_const 1)
        (fun m ↦ Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (u i₀).2.1 _)]
          exact Real.rpow_le_one (u i₀).2.1 (u i₀).2.2 (by positivity))
        (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : 0 < (u i₀ : ℝ)
      · simp only [Spos, Set.indicator_of_mem (show u ∈ Spos from hu)]
        have hexp : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        simpa only [Function.comp_def, Real.rpow_zero] using
          (Real.continuousAt_const_rpow hu.ne').tendsto.comp hexp
      · have hu0 : (u i₀ : ℝ) = 0 := le_antisymm (not_lt.mp hu) (u i₀).2.1
        simp only [Spos, Set.indicator_of_notMem (show u ∉ Spos from hu), hu0]
        exact tendsto_const_nhds.congr fun m ↦ by rw [Real.zero_rpow (by positivity)]
    have hΨ0_eq : Ψ 0 = (μ 0 univ).toReal := by
      have h0 := hμ_mom 0 0
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, integral_const, smul_eq_mul,
        mul_one, Nat.cast_zero, zero_div] at h0
      have hfun0 : (fun _ : Fin d ↦ (0 : ℝ)) = 0 := rfl
      rw [hfun0] at h0; simpa [Measure.real] using h0.symm
    have hSpos_eq : μ 0 Spos = μ 0 univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp <| by
        have hSpos_int : ∫ u, Spos.indicator (fun _ ↦ (1 : ℝ)) u ∂(μ 0) = (μ 0 Spos).toReal := by
          rw [integral_indicator hSpos_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        rw [← hSpos_int, ← hΨ0_eq]
        exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m ↦ (hlhs_eq m).symm)
    have hcompl : μ 0 Sposᶜ = 0 := by
      rw [measure_compl hSpos_meas (measure_ne_top _ _), hSpos_eq, tsub_self]
    exact measure_mono_null (fun u hu ↦ by
      simp only [mem_compl_iff, Spos, mem_ofPred_eq, not_lt]; exact le_of_eq hu) hcompl
  have hae_pos : ∀ᵐ u ∂(μ 0), ∀ i : Fin d, 0 < (u i : ℝ) :=
    ae_all_iff.mpr fun i ↦ ae_iff.mpr (measure_mono_null
      (fun u hu ↦ le_antisymm (not_lt.mp hu) (u i).2.1) (hcoord_zero i))
  let ν : Measure (Fin d → ℝ) := (μ 0).map (negLogMap d)
  have : IsFiniteMeasure (μ 0) := hμ_fin 0
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (μ 0) (negLogMap d)
  have hν_supp : ν (piNonnegCone d : Set (Fin d → ℝ))ᶜ = 0 := by
    rw [Measure.map_apply (measurable_negLogMap d) (isClosed_piNonnegCone d).measurableSet.compl]
    have hempty : negLogMap d ⁻¹' (piNonnegCone d : Set (Fin d → ℝ))ᶜ = ∅ := by
      ext u; simp [negLogMap_mem_piNonnegCone u]
    rw [hempty, measure_empty]
  have hν_dyadic : ∀ (m : ℕ) (k : Fin d → ℕ),
      Ψ (fun i ↦ (k i : ℝ) / (2 : ℝ) ^ m) =
        ∫ s in (piNonnegCone d : Set (Fin d → ℝ)),
          Real.exp (-(∑ i, ((k i : ℝ) / (2 : ℝ) ^ m) * s i)) ∂ν := by
    intro m k
    have : IsFiniteMeasure (μ m) := hμ_fin m
    have hcont_exp : Continuous (fun s : Fin d → ℝ ↦
        Real.exp (-(∑ i : Fin d, ((k i : ℝ) / (2 : ℝ) ^ m) * s i))) := by fun_prop
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_supp),
      integral_map (measurable_negLogMap d).aemeasurable hcont_exp.aestronglyMeasurable]
    have hprod_ae :
        (fun u : Fin d → Icc (0 : ℝ) 1 ↦
          Real.exp (-(∑ i : Fin d, ((k i : ℝ) / (2 : ℝ) ^ m) * negLogMap d u i))) =ᵐ[μ 0]
        (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ ((k i : ℝ) / (2 : ℝ) ^ m)) := by
      filter_upwards [hae_pos] with u hu
      simp only [negLogMap, mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, Real.rpow_def_of_pos (hu i)]
    have hcont_rpow : Continuous (fun u : Fin d → Icc (0 : ℝ) 1 ↦
        ∏ i : Fin d, (u i : ℝ) ^ ((k i : ℝ) / (2 : ℝ) ^ m)) :=
      continuous_finset_prod_real _ fun i _ ↦
        (continuous_subtype_val.comp (continuous_apply i)).rpow_const
          (fun _ ↦ Or.inr (by positivity))
    rw [integral_congr_ae hprod_ae, ← hcompat m,
      integral_map (hpow_cont m).measurable.aemeasurable hcont_rpow.aestronglyMeasurable]
    have hsimp_m : (fun u : Fin d → Icc (0 : ℝ) 1 ↦
        ∏ i : Fin d, ((powMap m u) i : ℝ) ^ ((k i : ℝ) / (2 : ℝ) ^ m)) =
        (fun u : Fin d → Icc (0 : ℝ) 1 ↦ ∏ i : Fin d, (u i : ℝ) ^ k i) := by
      ext u; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [powMap]; rw [← Real.rpow_natCast, ← Real.rpow_mul (u i).2.1]
      have hexp : ((2 ^ m : ℕ) : ℝ) * ((k i : ℝ) / (2 : ℝ) ^ m) = (k i : ℝ) := by
        push_cast; field_simp
      rw [hexp, Real.rpow_natCast]
    rw [hsimp_m, hμ_mom m k]
  have hν_eq : ∀ t ∈ (piNonnegCone d : Set (Fin d → ℝ)),
      Ψ t = ∫ s in (piNonnegCone d : Set (Fin d → ℝ)), Real.exp (-(∑ i, t i * s i)) ∂ν := by
    intro t ht
    let kseq : ℕ → Fin d → ℕ := fun m i ↦ Nat.floor (t i * (2 : ℝ) ^ m)
    let tseq : ℕ → Fin d → ℝ := fun m i ↦ (kseq m i : ℝ) / (2 : ℝ) ^ m
    have htseq_mem : ∀ m, tseq m ∈ (piNonnegCone d : Set (Fin d → ℝ)) := fun m i ↦ by
      simp only [tseq]; positivity
    have htseq_tend : Tendsto tseq atTop (𝓝 t) := tendsto_pi_nhds.mpr fun i ↦ by
      refine tendsto_sub_nhds_zero_iff.mp
        (squeeze_zero_norm (a := fun m ↦ (1 : ℝ) / (2 : ℝ) ^ m) (fun m ↦ ?_)
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hfl1 : (kseq m i : ℝ) ≤ t i * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg (ht i) h2pos.le)
      have hfl2 : t i * (2 : ℝ) ^ m < (kseq m i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle1 : tseq m i ≤ t i := (div_le_iff₀ h2pos).mpr hfl1
      have hle2 : t i - tseq m i ≤ 1 / (2 : ℝ) ^ m := by
        simp only [tseq]; rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]; linarith
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]; exact hle2
    have hΨ_tend : Tendsto (fun m ↦ Ψ (tseq m)) atTop (𝓝 (Ψ t)) :=
      (hcont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        htseq_tend (Eventually.of_forall htseq_mem))
    exact tendsto_nhds_unique (hΨ_tend.congr fun m ↦ hν_dyadic m (kseq m))
      (tendsto_laplace_of_tendsto ν htseq_mem htseq_tend)
  refine ⟨ν, ⟨hν_fin, hν_supp, hν_eq⟩, ?_⟩
  rintro ν' ⟨hν'_fin, hν'_supp, hν'_eq⟩
  exact laplace_piNonnegCone_unique hν'_supp hν_supp fun t ht ↦ by
    rw [← hν'_eq t ht, ← hν_eq t ht]

end SimplicialBernstein

end Papers.arxiv_2501_13695
