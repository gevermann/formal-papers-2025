module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Van Nghi, Le Ngoc Kien, Nguyen Van
   Tuyen, "On the existence and the stability of solutions in nonconvex vector optimization",
   arXiv:2502.17974, https://arxiv.org/abs/2502.17974v2, DOI:
   https://doi.org/10.1007/s10957-025-02831-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17974.ExistenceWeakSharp

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Solution Stability Under Linear Perturbations (`arXiv:2502.17974v2`)

Asymptotic-function shift identities, persistence of the horizon-kernel qualification condition
under small linear perturbations, boundedness below, scalarized coercivity, nonemptiness and
compactness of perturbed weak Pareto sets, Painlevé–Kuratowski closedness and upper
semicontinuity at `0`, sufficient and convex-characterizing conditions for lower semicontinuity
at `0`, and explicit sharpness and non-singleton examples from `arXiv:2502.17974v2` under
standard Lean axioms.

## Main declarations

- Perturbed asymptotic shift identities: `asymptoticFunction_perturbedObj_coord`,
  `qAsymptoticFunction_perturbedObj_coord`.
- Persistence of the horizon-kernel qualification condition:
  `exists_pos_perturbed_horizonKernel_coord_eq_singleton_zero`,
  `exists_pos_perturbed_horizonKernel_iUnion_eq_singleton_zero`.
- Closedness, local boundedness, upper semicontinuity, and stability under linear perturbations:
  `painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset`,
  `isSetValuedClosedAt_perturbedWeakParetoSolSet_zero`,
  `isSetValuedLocallyBoundedAt_perturbedWeakParetoSolSet_zero`,
  `isSetValuedUscAt_perturbedWeakParetoSolSet_zero`,
  `exists_pos_linear_perturbation_stability_of_horizonKernel_iUnion`.
- Flat linear counterexample without the qualification condition: `flatLinearObj`,
  `flatLinearPerturbSeq`, `perturbedWeakParetoSolSet_flatLinearObj_zero`,
  `asymptoticCone_inter_horizonKernel_flatLinearObj`,
  `asymptoticCone_inter_horizonKernel_flatLinearObj_ne_singleton_zero`,
  `tendsto_flatLinearPerturbSeq`, `tendsto_flatLinearPerturbSeq_add_two`,
  `perturbedWeakParetoSolSet_flatLinearObj_of_two_le`,
  `perturbedWeakParetoSolSet_flatLinearObj_one`,
  `not_isSetValuedLscAt_perturbedWeakParetoSolSet_flatLinearObj_zero`.
- Lower semicontinuity at `0` and convex characterization of boundedness:
  `isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton`,
  `asymptoticCone_inter_iInter_horizonKernel_eq_singleton_zero_of_lscAt`,
  `isBounded_perturbedWeakParetoSolSet_zero_iff_horizonKernel_iUnion`.
- Linear-quadratic half-line example with non-singleton weak Pareto set:
  `halflineConstraintSet`, `linearQuadObj`, `isClosed_halflineConstraintSet`,
  `not_isBounded_halflineConstraintSet`, `convex_halflineConstraintSet`,
  `isOrthantConvex_linearQuadObj`, `lowerSemicontinuous_linearQuadObj`,
  `perturbedWeakParetoSolSet_linearQuadObj`,
  `perturbedWeakParetoSolSet_linearQuadObj_of_norm_lt_one`,
  `perturbedWeakParetoSolSet_linearQuadObj_zero`,
  `not_exists_singleton_perturbedWeakParetoSolSet_linearQuadObj_zero`,
  `asymptoticCone_inter_horizonKernel_linearQuadObj`,
  `not_mem_perturbedWeakParetoSolSet_linearQuadObj_printed_endpoint`,
  `isSetValuedLscAt_perturbedWeakParetoSolSet_linearQuadObj_zero`.

## Source correspondence

Anchored to `Arxiv_v2.tex` (`arXiv:2502.17974v2`):
- `\label{problem-u}`, and `\label{equa-5q}` (`Arxiv_v2.tex:569-586`):
  `asymptoticFunction_perturbedObj_coord`, `qAsymptoticFunction_perturbedObj_coord`.
- `\label{CQ-u}`, and `\label{equa-6}` (`Arxiv_v2.tex:588-611`):
  `exists_pos_perturbed_horizonKernel_coord_eq_singleton_zero`,
  `exists_pos_perturbed_horizonKernel_iUnion_eq_singleton_zero`.
- `\label{theo:sta01}` (`Arxiv_v2.tex:612-660`):
  `painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset`,
  `isSetValuedClosedAt_perturbedWeakParetoSolSet_zero`,
  `isSetValuedLocallyBoundedAt_perturbedWeakParetoSolSet_zero`,
  `isSetValuedUscAt_perturbedWeakParetoSolSet_zero`,
  `exists_pos_linear_perturbation_stability_of_horizonKernel_iUnion`.
- Unbounded linear instability example (`Arxiv_v2.tex:664-676`):
  `flatLinearObj`, `flatLinearPerturbSeq`, `perturbedWeakParetoSolSet_flatLinearObj_zero`,
  `asymptoticCone_inter_horizonKernel_flatLinearObj`, `tendsto_flatLinearPerturbSeq`,
  `tendsto_flatLinearPerturbSeq_add_two`, `perturbedWeakParetoSolSet_flatLinearObj_of_two_le`,
  `perturbedWeakParetoSolSet_flatLinearObj_one`,
  `not_isSetValuedLscAt_perturbedWeakParetoSolSet_flatLinearObj_zero`.
- `\label{theorem12}` (`Arxiv_v2.tex:681-696`):
  `isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton`.
- `\label{t1}` (`Arxiv_v2.tex:698-724`):
  `asymptoticCone_inter_iInter_horizonKernel_eq_singleton_zero_of_lscAt`,
  `isBounded_perturbedWeakParetoSolSet_zero_iff_horizonKernel_iUnion`.
- Convex linear-quadratic stability example (`Arxiv_v2.tex:727-740`):
  `halflineConstraintSet`, `linearQuadObj`, `perturbedWeakParetoSolSet_linearQuadObj`,
  `perturbedWeakParetoSolSet_linearQuadObj_of_norm_lt_one`,
  `perturbedWeakParetoSolSet_linearQuadObj_zero`,
  `not_exists_singleton_perturbedWeakParetoSolSet_linearQuadObj_zero`,
  `asymptoticCone_inter_horizonKernel_linearQuadObj`,
  `not_mem_perturbedWeakParetoSolSet_linearQuadObj_printed_endpoint`,
  `isSetValuedLscAt_perturbedWeakParetoSolSet_linearQuadObj_zero`.

## Formalization Notes

Two minor algebraic formula details in the illustrative examples of `arXiv:2502.17974v2` are
noted and formalized accurately:
- In the first example (`Arxiv_v2.tex:664-676`), for $u^k = (-1/k, 1/k)$, the perturbed
  components are $(\frac{1}{k} x, (1 - \frac{1}{k}) x)$ on $\mathbb{R}$. At $k = 1$ the second
  component vanishes identically so $\mathrm{Sol}^w(u^1) = \mathbb{R}$
  (`perturbedWeakParetoSolSet_flatLinearObj_one`), whereas $\mathrm{Sol}^w(u^k) = \emptyset$
  holds for every $k \ge 2$ (`perturbedWeakParetoSolSet_flatLinearObj_of_two_le`), preserving
  the sequence $u^{k+2} \to 0$ with empty perturbed weak Pareto sets.
- In the second example (`Arxiv_v2.tex:727-740`), for
  $f^u(x) = ((1 - u_1) x, x^2 - u_2 x)$ on $X = [-1, +\infty)$ with $u_1 < 1$ and $u_2 \ge -2$,
  the first component is strictly increasing while the second attains its minimum at $u_2 / 2$,
  giving $\mathrm{Sol}^w(u) = [-1, u_2 / 2]$ (`perturbedWeakParetoSolSet_linearQuadObj`) rather
  than $[-1, u_2 / (2(1 - u_1))]$
  (`not_mem_perturbedWeakParetoSolSet_linearQuadObj_printed_endpoint`). The qualitative
  conclusions that $\mathrm{Sol}^w(0) = [-1, 0]$ is not a singleton and $\mathrm{Sol}^w$ is
  lower semicontinuous at $0$ hold unchanged
  (`isSetValuedLscAt_perturbedWeakParetoSolSet_linearQuadObj_zero`).
-/

public section

namespace Papers.arxiv_2502_17974

open Filter Set Topology VariationalAnalysis

/-! ### Asymptotic Calculus and Persistence of the Qualification Condition -/

section PerturbedAsymptotics
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

private lemma ereal_sub_coe_le_zero_iff (z : EReal) (r : ℝ) :
    z - (r : EReal) ≤ 0 ↔ z ≤ (r : EReal) := by
  induction z with
  | bot | top => simp
  | coe a => rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      sub_nonpos]

private lemma ereal_le_zero_of_forall_inv_nat {z : EReal}
    (h : ∀ k : ℕ, z ≤ (((k : ℝ) + 1)⁻¹ : EReal)) : z ≤ 0 := by
  induction z with
  | bot => exact bot_le
  | coe r =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hinv
      (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mp (h k))
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top _) (h 0))

private lemma lowerSemicontinuous_perturbedObj_coord
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    LowerSemicontinuous (fun x ↦ perturbedObj f u x i) := by
  have heq : (fun x ↦ perturbedObj f u x i) = fun x ↦ f x i + (-inner ℝ (u i) x) := by
    ext x; simp [sub_eq_add_neg]
  exact heq ▸ (hf_lsc i).add (innerSL ℝ (u i)).continuous.neg.lowerSemicontinuous

/-- The asymptotic function of each coordinate of `perturbedObj f u` shifts by subtracting the
inner product with the corresponding perturbation vector `u i`. -/
theorem asymptoticFunction_perturbedObj_coord
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    asymptoticFunction (fun x ↦ (perturbedObj f u x i : EReal)) y =
      asymptoticFunction (fun x ↦ (f x i : EReal)) y - ((inner ℝ (u i) y : ℝ) : EReal) := by
  have hfun : (fun x ↦ (perturbedObj f u x i : EReal)) =
      fun x ↦ (f x i : EReal) - ((inner ℝ (u i) x : ℝ) : EReal) := by ext x; simp [EReal.coe_sub]
  rw [hfun, asymptoticFunction_sub_inner]

/-- The `q`-asymptotic function of each coordinate of `perturbedObj f u` shifts by subtracting
the inner product with the corresponding perturbation vector `u i`. -/
theorem qAsymptoticFunction_perturbedObj_coord
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (u : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    qAsymptoticFunction (fun x ↦ (perturbedObj f u x i : EReal)) y =
      qAsymptoticFunction (fun x ↦ (f x i : EReal)) y - ((inner ℝ (u i) y : ℝ) : EReal) := by
  have hprop : IsProperPotential (fun x ↦ (f x i : EReal)) :=
    isProperPotential_iff.mpr ⟨fun x ↦ EReal.coe_ne_bot (f x i), 0, EReal.coe_ne_top (f 0 i)⟩
  have hfun : (fun x ↦ (perturbedObj f u x i : EReal)) =
      fun x ↦ (f x i : EReal) - ((inner ℝ (u i) x : ℝ) : EReal) := by ext x; simp [EReal.coe_sub]
  rw [hfun, qAsymptoticFunction_sub_inner hprop]

/-- If the asymptotic cone of a nonempty set `X` meets the horizon kernel of `g` only at `0`,
then the same holds under all linear tilts of norm below a positive threshold. -/
theorem exists_pos_perturbed_horizonKernel_coord_eq_singleton_zero (hX_ne : X.Nonempty)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hCQ : asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (g x : EReal)) = {0}) :
    ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ < ε →
      asymptoticCone ℝ X ∩
        horizonKernel (fun x ↦ ((g x - inner ℝ v x : ℝ) : EReal)) = {0} := by
  by_contra hnot; push Not at hnot
  have hzero (v : EuclideanSpace ℝ (Fin n)) : (0 : EuclideanSpace ℝ (Fin n)) ∈
      asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ ((g x - inner ℝ v x : ℝ) : EReal)) :=
    ⟨zero_mem_asymptoticCone.mpr hX_ne, zero_mem_horizonKernel ⟨0, by simp⟩⟩
  have hstep (k : ℕ) : ∃ vk : EuclideanSpace ℝ (Fin n), ‖vk‖ < ((k : ℝ) + 1)⁻¹ ∧
      ∃ dk : EuclideanSpace ℝ (Fin n), dk ≠ 0 ∧
        dk ∈ asymptoticCone ℝ X ∩
          horizonKernel (fun x ↦ ((g x - inner ℝ vk x : ℝ) : EReal)) := by
    rcases hnot (((k : ℝ) + 1)⁻¹) (by positivity) with ⟨vk, hvk, hne⟩
    refine ⟨vk, hvk, ?_⟩; by_contra! hall
    refine hne (Subset.antisymm (fun d hd ↦ mem_singleton_iff.mpr ?_)
      (singleton_subset_iff.mpr (hzero vk)))
    by_contra hd0; exact hall d hd0 hd
  choose vSeq hv_norm dSeq hd_ne hd_mem using hstep
  have hd_pos (k : ℕ) : 0 < ‖dSeq k‖ := norm_pos_iff.mpr (hd_ne k)
  let hSeq (k : ℕ) : EuclideanSpace ℝ (Fin n) := ‖dSeq k‖⁻¹ • dSeq k
  have hh_sph (k : ℕ) : hSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos k).le),
      inv_mul_cancel₀ (hd_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hh_sph with
    ⟨h, hh_sph_lim, φ, hφ_mono, hφ_lim⟩
  have hh_cone : h ∈ asymptoticCone ℝ X :=
    isClosed_asymptoticCone.mem_of_tendsto hφ_lim <| Eventually.of_forall fun k ↦
      (smul_mem_asymptoticCone_iff (inv_pos.mpr (hd_pos (φ k)))).mpr (hd_mem (φ k)).1
  have hbound (k : ℕ) : asymptoticFunction (fun x ↦ (g x : EReal)) (hSeq (φ k)) ≤
      ((inner ℝ (vSeq (φ k)) (hSeq (φ k)) : ℝ) : EReal) := by
    have hk := (smul_mem_horizonKernel_iff (inv_pos.mpr (hd_pos (φ k)))).mpr (hd_mem (φ k)).2
    have hfun : (fun x ↦ ((g x - inner ℝ (vSeq (φ k)) x : ℝ) : EReal)) =
        fun x ↦ (g x : EReal) - ((inner ℝ (vSeq (φ k)) x : ℝ) : EReal) := by
      ext x; simp [EReal.coe_sub]
    rwa [mem_horizonKernel_iff, hfun, asymptoticFunction_sub_inner,
      ereal_sub_coe_le_zero_iff] at hk
  have hinner_tend : Tendsto (fun k : ℕ ↦ inner ℝ (vSeq (φ k)) (hSeq (φ k))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (((φ k : ℝ) + 1)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop).comp
        hφ_mono.tendsto_atTop
    refine squeeze_zero_norm (fun k ↦ ?_) hinv
    calc ‖inner ℝ (vSeq (φ k)) (hSeq (φ k))‖
        ≤ ‖vSeq (φ k)‖ * ‖hSeq (φ k)‖ := norm_inner_le_norm _ _
      _ = ‖vSeq (φ k)‖ := by rw [mem_sphere_zero_iff_norm.mp (hh_sph (φ k)), mul_one]
      _ ≤ ((φ k : ℝ) + 1)⁻¹ := (hv_norm (φ k)).le
  have hh_kern : h ∈ horizonKernel (fun x ↦ (g x : EReal)) := by
    rw [mem_horizonKernel_iff]; refine ereal_le_zero_of_forall_inv_nat fun j ↦ ?_
    let δ : ℝ := ((j : ℝ) + 1)⁻¹
    have hev : ∀ᶠ k in atTop,
        asymptoticFunction (fun x ↦ (g x : EReal)) (hSeq (φ k)) ≤ (δ : EReal) := by
      filter_upwards [hinner_tend.eventually (Iio_mem_nhds (by positivity : 0 < δ))] with k hk
      exact (hbound k).trans (EReal.coe_le_coe_iff.mpr hk.le)
    have hcl := (lowerSemicontinuous_asymptoticFunction (fun x ↦ (g x : EReal))).isClosed_preimage
      (δ : EReal)
    exact hcl.mem_of_tendsto hφ_lim hev
  have hh_zero : h = 0 := mem_singleton_iff.mp (hCQ.subset ⟨hh_cone, hh_kern⟩)
  rw [hh_zero, mem_sphere_zero_iff_norm, norm_zero] at hh_sph_lim
  exact zero_ne_one hh_sph_lim

/-- Persistence of the asymptotic horizon-kernel qualification condition under small linear
perturbations of the vector objective. -/
theorem exists_pos_perturbed_horizonKernel_iUnion_eq_singleton_zero [NeZero m]
    (hX_ne : X.Nonempty)
    (hCQ : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ ε > 0, ∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
      asymptoticCone ℝ X ∩
        (⋃ i : Fin m, horizonKernel (fun x ↦ (perturbedObj f u x i : EReal))) = {0} := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have hCQ_coord (i : Fin m) :
      asymptoticCone ℝ X ∩ horizonKernel (fun x ↦ (f x i : EReal)) = {0} :=
    Subset.antisymm
      ((inter_subset_inter_right _
        (subset_iUnion (fun j : Fin m ↦ horizonKernel (fun x ↦ (f x j : EReal))) i)).trans
        hCQ.subset)
      (singleton_subset_iff.mpr
        ⟨zero_mem_asymptoticCone.mpr hX_ne, zero_mem_horizonKernel ⟨0, by simp⟩⟩)
  choose εF hεF hcoord using fun i : Fin m ↦
    exists_pos_perturbed_horizonKernel_coord_eq_singleton_zero hX_ne (hCQ_coord i)
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty εF
  refine ⟨ε, (Finset.lt_inf'_iff _).mpr fun i _ ↦ hεF i, fun u hu ↦ ?_⟩
  refine Subset.antisymm (fun d ⟨hdX, hdU⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX_ne,
      mem_iUnion.mpr ⟨(0 : Fin m), zero_mem_horizonKernel ⟨0, by simp⟩⟩⟩)
  rcases mem_iUnion.mp hdU with ⟨i, hdi⟩
  have hui : ‖u i‖ < εF i :=
    (norm_le_pi_norm u i).trans_lt (hu.trans_le (Finset.inf'_le εF (Finset.mem_univ i)))
  have hfun : (fun x ↦ (perturbedObj f u x i : EReal)) =
      fun x ↦ ((f x i - inner ℝ (u i) x : ℝ) : EReal) := by ext x; simp
  rw [hfun] at hdi; exact (hcoord i (u i) hui).subset ⟨hdX, hdi⟩

end PerturbedAsymptotics

/-! ### Closedness, Upper Semicontinuity, and Stability Under Linear Perturbations -/

section StabilityAtZero
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For a closed constraint set `X` and componentwise lower semicontinuous `f`, the
Painlevé–Kuratowski outer limit of `perturbedWeakParetoSolSet X f` at `0` is contained in
`perturbedWeakParetoSolSet X f 0`. -/
theorem painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset
    (hX_cl : IsClosed X) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) :
    painleveOuterLimit (perturbedWeakParetoSolSet X f) 0 ⊆
      perturbedWeakParetoSolSet X f 0 := by
  intro xBar hxBar_lim
  rcases mem_painleveOuterLimit_iff.mp hxBar_lim with ⟨uSeq, xSeq, hu_tend, hx_tend, hmem⟩
  have hx_X (k : ℕ) : xSeq k ∈ X :=
    weakParetoSolSet_subset X _ (mem_perturbedWeakParetoSolSet_iff.mp (hmem k))
  have hxBar_X : xBar ∈ X := hX_cl.mem_of_tendsto hx_tend (Eventually.of_forall hx_X)
  rw [perturbedWeakParetoSolSet_zero]
  rcases isEmpty_or_nonempty (Fin m) with hEmpty | _
  · exact False.elim ((mem_weakParetoSolSet_iff_forall_not_lt.mp
      (mem_perturbedWeakParetoSolSet_iff.mp (hmem 0))).2 (xSeq 0) (hx_X 0)
      fun i ↦ False.elim (hEmpty.false i))
  · refine mem_weakParetoSolSet_iff_exists_le.mpr ⟨hxBar_X, fun x hx ↦ ?_⟩
    choose iSeq hi_le using fun k : ℕ ↦
      (mem_weakParetoSolSet_iff_exists_le.mp
        (mem_perturbedWeakParetoSolSet_iff.mp (hmem k))).2 x hx
    obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber iSeq
    have hfreq : ∃ᶠ k in atTop, iSeq k = i₀ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨φ, hφ_mono, hφ_eq⟩
    refine ⟨i₀, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
    have hu_i₀ : Tendsto (fun k ↦ uSeq (φ k) i₀) atTop (𝓝 0) :=
      ((continuous_apply i₀).tendsto 0).comp (hu_tend.comp hφ_mono.tendsto_atTop)
    have hx_sub : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xBar) :=
      hx_tend.comp hφ_mono.tendsto_atTop
    have hrhs : Tendsto
        (fun k ↦ f x i₀ - inner ℝ (uSeq (φ k) i₀) x + inner ℝ (uSeq (φ k) i₀) (xSeq (φ k)))
        atTop (𝓝 (f x i₀)) := by
      have h1 := Filter.Tendsto.inner (𝕜 := ℝ) hu_i₀ (tendsto_const_nhds (x := x))
      have h2 := Filter.Tendsto.inner (𝕜 := ℝ) hu_i₀ hx_sub
      simpa using (tendsto_const_nhds.sub h1).add h2
    have hev : ∀ᶠ k in atTop, f (xSeq (φ k)) i₀ ≤ f x i₀ + δ := by
      filter_upwards [hrhs.eventually (Iio_mem_nhds (lt_add_of_pos_right (f x i₀) hδ))] with k hk
      have hstep : perturbedObj f (uSeq (φ k)) (xSeq (φ k)) i₀ ≤
          perturbedObj f (uSeq (φ k)) x i₀ := by simpa [hφ_eq k] using hi_le (φ k)
      simp only [perturbedObj_apply] at hstep; linarith
    exact ((hf_lsc i₀).isClosed_preimage (f x i₀ + δ)).mem_of_tendsto hx_sub hev

/-- For a closed constraint set `X` and componentwise lower semicontinuous `f`, the perturbed
weak Pareto solution mapping `perturbedWeakParetoSolSet X f` is closed at `0`. -/
theorem isSetValuedClosedAt_perturbedWeakParetoSolSet_zero
    (hX_cl : IsClosed X) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i)) :
    IsSetValuedClosedAt (perturbedWeakParetoSolSet X f) 0 :=
  isSetValuedClosedAt_iff_painleveOuterLimit_subset.mpr
    (painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset hX_cl hf_lsc)

/-- Under the asymptotic horizon-kernel qualification condition on a nonempty constraint set `X`,
the perturbed weak Pareto solution mapping is locally bounded at `0`. -/
theorem isSetValuedLocallyBoundedAt_perturbedWeakParetoSolSet_zero
    (hX_ne : X.Nonempty)
    (hCQ : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsSetValuedLocallyBoundedAt (perturbedWeakParetoSolSet X f) 0 := by
  by_contra hnot
  rcases hX_ne with ⟨x₀, hx₀⟩
  have hstep (k : ℕ) : ∃ (uk : Fin m → EuclideanSpace ℝ (Fin n)) (xk : EuclideanSpace ℝ (Fin n)),
      ‖uk‖ < ((k : ℝ) + 1)⁻¹ ∧ xk ∈ perturbedWeakParetoSolSet X f uk ∧ (k : ℝ) + 1 ≤ ‖xk‖ := by
    let Uk : Set (Fin m → EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (((k : ℝ) + 1)⁻¹)
    have hnot_bdd : ¬ Bornology.IsBounded (⋃ u ∈ Uk, perturbedWeakParetoSolSet X f u) :=
      fun hbdd ↦ hnot (isSetValuedLocallyBoundedAt_iff.mpr
        ⟨Uk, Metric.ball_mem_nhds 0 (by positivity), hbdd⟩)
    rcases exists_mem_diff_ball_of_not_isBounded hnot_bdd ((k : ℝ) + 1) with ⟨xk, hxkU, hxkB⟩
    rcases mem_iUnion₂.mp hxkU with ⟨uk, huk, hxk_sol⟩
    rw [Metric.mem_ball, dist_zero_right] at huk
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hxkB
    exact ⟨uk, xk, huk, hxk_sol, hxkB⟩
  choose uSeq xSeq hu_norm hx_sol hx_norm using hstep
  have hx_pos (k : ℕ) : 0 < ‖xSeq k‖ := lt_of_lt_of_le (by positivity) (hx_norm k)
  choose iSeq hi_le using fun k : ℕ ↦
    (mem_weakParetoSolSet_iff_exists_le.mp
      (mem_perturbedWeakParetoSolSet_iff.mp (hx_sol k))).2 x₀ hx₀
  let dSeq (k : ℕ) : EuclideanSpace ℝ (Fin n) := ‖xSeq k‖⁻¹ • xSeq k
  have hd_sph (k : ℕ) : dSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hx_pos k).le),
      inv_mul_cancel₀ (hx_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hd_sph with
    ⟨d, hd_sph_lim, φ, hφ_mono, hφ_lim⟩
  obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ iSeq (φ k))
  have hfreq : ∃ᶠ k in atTop, iSeq (φ k) = i₀ :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hi₀_inf)
  rcases Filter.extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_eq⟩
  let sub : ℕ → ℕ := φ ∘ ψ
  have hsub_mono : StrictMono sub := hφ_mono.comp hψ_mono
  let tSeq (k : ℕ) : ℝ := ‖xSeq (sub k)‖
  have ht_tend : Tendsto tSeq atTop atTop := tendsto_atTop_mono (fun k ↦ hx_norm (sub k))
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hsub_mono.tendsto_atTop)
  have hd_tend : Tendsto (fun k ↦ dSeq (sub k)) atTop (𝓝 d) := hφ_lim.comp hψ_mono.tendsto_atTop
  have hd_cone : d ∈ asymptoticCone ℝ X := mem_asymptoticCone_iff_seq.mpr
    ⟨tSeq, fun k ↦ xSeq (sub k),
      fun k ↦ weakParetoSolSet_subset X _ (mem_perturbedWeakParetoSolSet_iff.mp (hx_sol (sub k))),
      ht_tend, hd_tend⟩
  have hu_tend : Tendsto (fun k ↦ uSeq (sub k) i₀) atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun k ↦ (norm_le_pi_norm (uSeq (sub k)) i₀).trans (hu_norm (sub k)).le)
      ((tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop.comp hsub_mono.tendsto_atTop)
  have hd_kern : d ∈ horizonKernel (fun x ↦ (f x i₀ : EReal)) := by
    refine mem_horizonKernel_iff.mpr ((asymptoticFunction_le_liminf _ ht_tend hd_tend).trans ?_)
    let bSeq (k : ℕ) : ℝ :=
      (f x₀ i₀ - inner ℝ (uSeq (sub k) i₀) x₀) * (tSeq k)⁻¹ +
        inner ℝ (uSeq (sub k) i₀) (dSeq (sub k))
    have hq (k : ℕ) :
        ((f (tSeq k • dSeq (sub k)) i₀ : EReal) / (tSeq k : EReal)) ≤ (bSeq k : EReal) := by
      have hprod : tSeq k • dSeq (sub k) = xSeq (sub k) := by
        simp [tSeq, dSeq, smul_smul, mul_inv_cancel₀ (hx_pos (sub k)).ne']
      rw [hprod, ← EReal.coe_div, EReal.coe_le_coe_iff, div_eq_mul_inv]
      have hstep : perturbedObj f (uSeq (sub k)) (xSeq (sub k)) i₀ ≤
          perturbedObj f (uSeq (sub k)) x₀ i₀ := by simpa [sub, hψ_eq k] using hi_le (sub k)
      simp only [perturbedObj_apply] at hstep
      have hmul := mul_le_mul_of_nonneg_right
        (show f (xSeq (sub k)) i₀ ≤
          (f x₀ i₀ - inner ℝ (uSeq (sub k) i₀) x₀) + inner ℝ (uSeq (sub k) i₀) (xSeq (sub k))
          by linarith) (inv_nonneg.mpr (hx_pos (sub k)).le)
      have hsc : inner ℝ (uSeq (sub k) i₀) (xSeq (sub k)) * (tSeq k)⁻¹ =
          inner ℝ (uSeq (sub k) i₀) (dSeq (sub k)) := by
        simp only [dSeq, tSeq, real_inner_smul_right]; ring
      dsimp only [bSeq]; linarith
    have hz : Tendsto (fun k ↦ (bSeq k : EReal)) atTop (𝓝 (0 : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      have hc := (tendsto_const_nhds (x := f x₀ i₀)).sub
        (Filter.Tendsto.inner (𝕜 := ℝ) hu_tend (tendsto_const_nhds (x := x₀)))
      have h1 : Tendsto (fun k ↦ (f x₀ i₀ - inner ℝ (uSeq (sub k) i₀) x₀) * (tSeq k)⁻¹)
          atTop (𝓝 0) := by simpa using hc.mul ht_tend.inv_tendsto_atTop
      have h2 : Tendsto (fun k ↦ inner ℝ (uSeq (sub k) i₀) (dSeq (sub k))) atTop (𝓝 0) := by
        simpa using Filter.Tendsto.inner (𝕜 := ℝ) hu_tend hd_tend
      simpa [bSeq] using h1.add h2
    exact (liminf_le_liminf (Eventually.of_forall hq)).trans hz.liminf_eq.le
  have hd_zero : d = 0 :=
    mem_singleton_iff.mp (hCQ.subset ⟨hd_cone, mem_iUnion.mpr ⟨i₀, hd_kern⟩⟩)
  rw [hd_zero, mem_sphere_zero_iff_norm, norm_zero] at hd_sph_lim
  exact zero_ne_one hd_sph_lim

/-- Under closedness and nonemptiness of `X`, componentwise lower semicontinuity of `f`, and the
asymptotic horizon-kernel qualification condition, the perturbed weak Pareto solution mapping is
upper semicontinuous at `0`. -/
theorem isSetValuedUscAt_perturbedWeakParetoSolSet_zero
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsSetValuedUscAt (perturbedWeakParetoSolSet X f) 0 :=
  IsSetValuedClosedAt.isSetValuedUscAt_of_locallyBounded
    (isSetValuedClosedAt_perturbedWeakParetoSolSet_zero hX_cl hf_lsc)
    (isSetValuedLocallyBoundedAt_perturbedWeakParetoSolSet_zero hX_ne hCQ)

/-- Under the asymptotic horizon-kernel qualification condition on a nonempty closed set `X` with
componentwise lower semicontinuous `f`, all sufficiently small linear perturbations satisfy
boundedness below, scalarized coercivity, and nonemptiness and compactness of the weak Pareto
solution set, while the weak Pareto solution mapping is closed and upper semicontinuous at `0`. -/
theorem exists_pos_linear_perturbation_stability_of_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_ne : X.Nonempty)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hCQ : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    ∃ ε > 0,
      (∀ u : Fin m → EuclideanSpace ℝ (Fin n), ‖u‖ < ε →
        IsBoundedBelowOn X (perturbedObj f u) ∧
        (∀ lam ∈ unitSimplex m,
          Filter.Tendsto (scalarizedObj lam (perturbedObj f u))
            (Filter.comap norm Filter.atTop ⊓ Filter.principal X) Filter.atTop) ∧
        ((perturbedWeakParetoSolSet X f u).Nonempty ∧
          IsCompact (perturbedWeakParetoSolSet X f u))) ∧
      painleveOuterLimit (perturbedWeakParetoSolSet X f) 0 ⊆
        perturbedWeakParetoSolSet X f 0 ∧
      IsSetValuedClosedAt (perturbedWeakParetoSolSet X f) 0 ∧
      IsSetValuedUscAt (perturbedWeakParetoSolSet X f) 0 := by
  rcases exists_pos_perturbed_horizonKernel_iUnion_eq_singleton_zero hX_ne hCQ with ⟨ε, hε, hCQ_u⟩
  refine ⟨ε, hε, fun u hu ↦ ?_,
    painleveOuterLimit_perturbedWeakParetoSolSet_zero_subset hX_cl hf_lsc,
    isSetValuedClosedAt_perturbedWeakParetoSolSet_zero hX_cl hf_lsc,
    isSetValuedUscAt_perturbedWeakParetoSolSet_zero hX_cl hX_ne hf_lsc hCQ⟩
  have hf_u := lowerSemicontinuous_perturbedObj_coord hf_lsc u
  have hCQu := hCQ_u u hu
  refine ⟨isBoundedBelowOn_of_horizonKernel_iUnion hX_cl hX_ne hf_u hCQu,
    fun _ hlam ↦ tendsto_scalarizedObj_atTop_of_horizonKernel_iUnion hCQu hlam, ?_⟩
  rw [perturbedWeakParetoSolSet_def]
  exact ⟨weakParetoSolSet_nonempty_of_horizonKernel_iUnion hX_cl hX_ne hf_u hCQu,
    isCompact_weakParetoSolSet_of_horizonKernel_iUnion hX_cl hf_u hCQu⟩

end StabilityAtZero

/-! ### Unbounded Linear Example Failing the Qualification Condition -/

section FlatLinearExample

private lemma mem_asymptoticCone_of_forall_ray {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ d : EuclideanSpace ℝ (Fin n)} (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • d ∈ S) :
    d ∈ asymptoticCone ℝ S := by
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine mem_asymptoticCone_iff_seq.mpr
    ⟨fun k ↦ (k : ℝ) + 1, fun k ↦ x₀ + ((k : ℝ) + 1) • d,
      fun k ↦ hray ((k : ℝ) + 1) (by positivity), ht, ?_⟩
  have heq : (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • (x₀ + ((k : ℝ) + 1) • d)) =
      fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x₀ + d := funext fun k ↦ by
    have hk : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    simp [smul_add, inv_smul_smul₀ hk]
  rw [heq]; simpa using (ht.inv_tendsto_atTop.smul_const x₀).add_const d

/-- Planar linear objective `x ↦ (0, x_0)` on `ℝ` whose first coordinate is identically zero. -/
def flatLinearObj (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, x 0]

theorem flatLinearObj_def :
    flatLinearObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![0, x 0] := by rfl

@[simp, grind =] theorem flatLinearObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    flatLinearObj x = WithLp.toLp 2 ![0, x 0] := by rfl

/-- Linear perturbation sequence `k ↦ (-1 / k, 1 / k)` converging to `0` as `k → ∞`. -/
noncomputable def flatLinearPerturbSeq (k : ℕ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![-1 / (k : ℝ)], WithLp.toLp 2 ![1 / (k : ℝ)]]

theorem flatLinearPerturbSeq_def :
    flatLinearPerturbSeq = fun k : ℕ ↦
      ![WithLp.toLp 2 ![-1 / (k : ℝ)], WithLp.toLp 2 ![1 / (k : ℝ)]] := by rfl

@[simp, grind =] theorem flatLinearPerturbSeq_apply (k : ℕ) :
    flatLinearPerturbSeq k =
      ![WithLp.toLp 2 ![-1 / (k : ℝ)], WithLp.toLp 2 ![1 / (k : ℝ)]] := by rfl

/-- At zero perturbation, every point of `ℝ` is weakly Pareto optimal for `flatLinearObj`. -/
theorem perturbedWeakParetoSolSet_flatLinearObj_zero :
    perturbedWeakParetoSolSet Set.univ flatLinearObj 0 = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [mem_perturbedWeakParetoSolSet_iff, perturbedObj_zero,
    mem_weakParetoSolSet_iff_forall_not_lt]
  refine ⟨mem_univ x, fun y _ hlt ↦ ?_⟩
  have h0 := hlt 0; simp [WithLp.ofLp_toLp] at h0

/-- For `flatLinearObj` on `Set.univ`, the intersection of the asymptotic cone with the union of
coordinate horizon kernels is the entire space `ℝ`. -/
theorem asymptoticCone_inter_horizonKernel_flatLinearObj :
    asymptoticCone ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∩
      (⋃ i : Fin 2, horizonKernel (fun x ↦ (flatLinearObj x i : EReal))) = Set.univ := by
  refine eq_univ_of_forall fun d ↦
    ⟨mem_asymptoticCone_of_forall_ray (x₀ := 0) fun _ _ ↦ mem_univ _, mem_iUnion.mpr ⟨0, ?_⟩⟩
  rw [mem_horizonKernel_iff]
  have ht : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (asymptoticFunction_le_liminf _ ht tendsto_const_nhds).trans (by simp [WithLp.ofLp_toLp])

/-- The asymptotic horizon-kernel qualification condition fails for `flatLinearObj` on `ℝ`. -/
theorem asymptoticCone_inter_horizonKernel_flatLinearObj_ne_singleton_zero :
    asymptoticCone ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∩
      (⋃ i : Fin 2, horizonKernel (fun x ↦ (flatLinearObj x i : EReal))) ≠ {0} := by
  rw [asymptoticCone_inter_horizonKernel_flatLinearObj]; intro heq
  have hmem : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ Set.univ := mem_univ _
  rw [heq, mem_singleton_iff] at hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmem; simp at h0

/-- The perturbation sequence `flatLinearPerturbSeq` converges to `0` as `k → ∞`. -/
theorem tendsto_flatLinearPerturbSeq :
    Tendsto flatLinearPerturbSeq atTop (𝓝 0) := by
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rw [tendsto_pi_nhds, Fin.forall_fin_two]; constructor
  · have heq : (fun k : ℕ ↦ flatLinearPerturbSeq k 0) = fun k : ℕ ↦ (-(k : ℝ)⁻¹) • e1 := by
      ext k j; fin_cases j; simp [e1, neg_div, one_div]
    rw [heq]; simpa using hinv.neg.smul_const e1
  · have heq : (fun k : ℕ ↦ flatLinearPerturbSeq k 1) = fun k : ℕ ↦ (k : ℝ)⁻¹ • e1 := by
      ext k j; fin_cases j; simp [e1, one_div]
    rw [heq]; simpa using hinv.smul_const e1

/-- The shifted perturbation sequence `k ↦ flatLinearPerturbSeq (k + 2)` converges to `0`. -/
theorem tendsto_flatLinearPerturbSeq_add_two :
    Tendsto (fun k : ℕ ↦ flatLinearPerturbSeq (k + 2)) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 2).mpr tendsto_flatLinearPerturbSeq

/-- For every `k ≥ 2`, the perturbed weak Pareto solution set of `flatLinearObj` at
`flatLinearPerturbSeq k` is empty. -/
theorem perturbedWeakParetoSolSet_flatLinearObj_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    perturbedWeakParetoSolSet Set.univ flatLinearObj (flatLinearPerturbSeq k) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x 0 - 1]
  refine (mem_weakParetoSolSet_iff_forall_not_lt.mp
    (mem_perturbedWeakParetoSolSet_iff.mp hx)).2 y (mem_univ y) ?_
  rw [Fin.forall_fin_two]; constructor
  · simp only [perturbedObj_apply, flatLinearObj_apply, flatLinearPerturbSeq_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, y, zero_sub, neg_div]
    nlinarith [div_pos one_pos hk_pos]
  · simp only [perturbedObj_apply, flatLinearObj_apply, flatLinearPerturbSeq_apply,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, y]
    nlinarith [(div_lt_one hk_pos).mpr (by linarith : (1 : ℝ) < k)]

/-- At `k = 1`, the second perturbed coordinate `(1 - 1 / 1) * x_0` vanishes identically, so the
weak Pareto solution set at `flatLinearPerturbSeq 1` equals `ℝ`. -/
theorem perturbedWeakParetoSolSet_flatLinearObj_one :
    perturbedWeakParetoSolSet Set.univ flatLinearObj (flatLinearPerturbSeq 1) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [mem_perturbedWeakParetoSolSet_iff, mem_weakParetoSolSet_iff_forall_not_lt]
  refine ⟨mem_univ x, fun y _ hlt ↦ ?_⟩
  have h1 := hlt 1; simp [PiLp.inner_apply, WithLp.ofLp_toLp] at h1

/-- Without the qualification condition, `perturbedWeakParetoSolSet Set.univ flatLinearObj` fails
to be lower semicontinuous at `0`. -/
theorem not_isSetValuedLscAt_perturbedWeakParetoSolSet_flatLinearObj_zero :
    ¬ IsSetValuedLscAt (perturbedWeakParetoSolSet Set.univ flatLinearObj) 0 := by
  intro hlsc
  have hne0 : (perturbedWeakParetoSolSet Set.univ flatLinearObj 0 ∩ Set.univ).Nonempty := by
    rw [perturbedWeakParetoSolSet_flatLinearObj_zero]; exact ⟨0, mem_univ 0, mem_univ 0⟩
  rcases (isSetValuedLscAt_iff_isOpen.mp hlsc).2 Set.univ isOpen_univ hne0 with ⟨U, hU, hne⟩
  rcases eventually_atTop.mp (tendsto_flatLinearPerturbSeq_add_two.eventually hU) with ⟨K, hK⟩
  have h := hne (flatLinearPerturbSeq (K + 2)) (hK K le_rfl)
  rw [perturbedWeakParetoSolSet_flatLinearObj_of_two_le (Nat.le_add_left 2 K), empty_inter] at h
  exact Set.not_nonempty_empty h

end FlatLinearExample

/-! ### Lower Semicontinuity at Zero and Convex Characterization of Boundedness -/

section LowerSemicontinuityAndConvex
variable {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- If `X` is closed, `f` is componentwise lower semicontinuous, `perturbedWeakParetoSolSet X f 0`
is a singleton, and the asymptotic horizon-kernel qualification condition holds, then
`perturbedWeakParetoSolSet X f` is lower semicontinuous at `0`. -/
theorem isSetValuedLscAt_perturbedWeakParetoSolSet_zero_of_singleton [NeZero m]
    (hX_cl : IsClosed X) (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hsing : ∃ x₀, perturbedWeakParetoSolSet X f 0 = {x₀})
    (hCQ : asymptoticCone ℝ X ∩
      (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0}) :
    IsSetValuedLscAt (perturbedWeakParetoSolSet X f) 0 := by
  rcases hsing with ⟨x₀, hx₀_eq⟩
  have hx₀_sol : x₀ ∈ weakParetoSolSet X f := by
    rw [← perturbedWeakParetoSolSet_zero]; exact hx₀_eq ▸ mem_singleton x₀
  have hX_ne : X.Nonempty := ⟨x₀, weakParetoSolSet_subset X f hx₀_sol⟩
  refine isSetValuedLscAt_iff_isOpen.mpr
    ⟨hx₀_eq ▸ singleton_nonempty x₀, fun V hV_open hV_ne ↦ ?_⟩
  have hsub_V : perturbedWeakParetoSolSet X f 0 ⊆ V := by
    rcases hV_ne with ⟨z, hz_sol, hzV⟩
    rw [hx₀_eq, mem_singleton_iff] at hz_sol
    rw [hx₀_eq, singleton_subset_iff]; exact hz_sol ▸ hzV
  rcases exists_pos_perturbed_horizonKernel_iUnion_eq_singleton_zero hX_ne hCQ with
    ⟨ε₁, hε₁, hCQ_u⟩
  have husc := isSetValuedUscAt_perturbedWeakParetoSolSet_zero hX_cl hX_ne hf_lsc hCQ
  rcases (isSetValuedUscAt_iff_isOpen.mp husc) V hV_open hsub_V with ⟨U₂, hU₂, hU₂_sub⟩
  refine ⟨Metric.ball 0 ε₁ ∩ U₂, Filter.inter_mem (Metric.ball_mem_nhds 0 hε₁) hU₂,
    fun u ⟨hu_ball, hu_U₂⟩ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  rcases weakParetoSolSet_nonempty_of_horizonKernel_iUnion hX_cl hX_ne
    (lowerSemicontinuous_perturbedObj_coord hf_lsc u) (hCQ_u u hu_ball) with ⟨y, hy⟩
  have hy' : y ∈ perturbedWeakParetoSolSet X f u := mem_perturbedWeakParetoSolSet_iff.mpr hy
  exact ⟨y, hy', hU₂_sub u hu_U₂ hy'⟩

private lemma coord_ray_le_of_mem_horizonKernel_convexOn
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    (hg_lsc : LowerSemicontinuous g) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ horizonKernel (fun x ↦ (g x : EReal)))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    g (x + t • d) ≤ g x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [mem_horizonKernel_iff, asymptoticFunction_coe_eq_iSup_of_convexOn hg_conv hg_lsc x d,
      iSup_le_iff] at hd
    have hstep := hd ⟨t, ht_pos⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff, div_nonpos_iff] at hstep
    rcases hstep with ⟨_, hbad⟩ | ⟨hsec, _⟩ <;> linarith

/-- If `X` is closed and convex, `f` is orthant-convex and componentwise lower semicontinuous,
and `perturbedWeakParetoSolSet X f` is lower semicontinuous at `0`, then the asymptotic cone of
`X` meets the intersection of the coordinate horizon kernels only at `0`. -/
theorem asymptoticCone_inter_iInter_horizonKernel_eq_singleton_zero_of_lscAt
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hf_conv : IsOrthantConvex f)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hlsc : IsSetValuedLscAt (perturbedWeakParetoSolSet X f) 0) :
    asymptoticCone ℝ X ∩
      (⋂ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0} := by
  rcases hlsc.nonempty with ⟨xBar, hxBar⟩
  have hX_ne : X.Nonempty :=
    ⟨xBar, weakParetoSolSet_subset X f (by rwa [perturbedWeakParetoSolSet_zero] at hxBar)⟩
  refine Subset.antisymm (fun d ⟨hd_cone, hd_inter⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX_ne,
      mem_iInter.mpr fun _ ↦ zero_mem_horizonKernel ⟨0, by simp⟩⟩)
  rw [mem_singleton_iff]; by_contra hd_ne
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let uSeq (k : ℕ) : Fin m → EuclideanSpace ℝ (Fin n) := fun _ ↦ ((k : ℝ) + 1)⁻¹ • d
  have hu_tend : Tendsto uSeq atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro _
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [uSeq] using hinv.smul_const d
  rcases (isSetValuedLscAt_iff_isOpen.mp hlsc).2 Set.univ isOpen_univ
    ⟨xBar, hxBar, mem_univ xBar⟩ with ⟨U, hU, hU_ne⟩
  rcases eventually_atTop.mp (hu_tend.eventually hU) with ⟨k₀, hk₀⟩
  rcases hU_ne (uSeq k₀) (hk₀ k₀ le_rfl) with ⟨x₀, hx₀_sol, _⟩
  have hx₀_X : x₀ ∈ X :=
    weakParetoSolSet_subset X _ (mem_perturbedWeakParetoSolSet_iff.mp hx₀_sol)
  have hx₀_d : x₀ + d ∈ X := by
    simpa using (mem_asymptoticCone_iff_of_convex_isClosed hX_conv hX_cl hx₀_X).mp hd_cone 1
      zero_le_one
  refine (mem_weakParetoSolSet_iff_forall_not_lt.mp
    (mem_perturbedWeakParetoSolSet_iff.mp hx₀_sol)).2 (x₀ + d) hx₀_d fun i ↦ ?_
  have hf_le : f (x₀ + d) i ≤ f x₀ i := by
    simpa using coord_ray_le_of_mem_horizonKernel_convexOn
      (isOrthantConvex_iff_forall_convexOn.mp hf_conv i) (hf_lsc i) (mem_iInter.mp hd_inter i) x₀
      zero_le_one
  have hinner_pos : 0 < inner ℝ (uSeq k₀ i) d := by
    simp only [uSeq, real_inner_smul_left, real_inner_self_eq_norm_sq]; positivity
  simp only [perturbedObj_apply, inner_add_right]; linarith

private lemma exists_unbounded_sublevel_direction_of_not_isMinOn
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hf_conv : IsOrthantConvex f)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hbdd : Bornology.IsBounded (weakParetoSolSet X f))
    (hSol_ne : (weakParetoSolSet X f).Nonempty)
    {i₀ : Fin m} [Nonempty {j : Fin m // j ≠ i₀}]
    (hnot_min : ¬ ∃ xStar ∈ X, IsMinOn (fun z ↦ f z i₀) X xStar) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      u ∈ asymptoticCone ℝ X ∩ ⋂ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal)) := by
  have hconv_all := isOrthantConvex_iff_forall_convexOn.mp hf_conv
  have hSol_cpct : IsCompact (weakParetoSolSet X f) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_weakParetoSolSet hX_cl hf_lsc) hbdd
  rcases LowerSemicontinuousOn.exists_isMinOn hSol_ne hSol_cpct
    ((hf_lsc i₀).lowerSemicontinuousOn _) with ⟨xHat, hxHat_sol, hxHat_min⟩
  have hnot_hat : ¬ IsMinOn (fun z ↦ f z i₀) X xHat :=
    fun hm ↦ hnot_min ⟨xHat, weakParetoSolSet_subset X f hxHat_sol, hm⟩
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal, not_forall] at hnot_hat
  rcases hnot_hat with ⟨w₁, hw₁_imp⟩
  rw [not_imp, not_le] at hw₁_imp
  rcases hw₁_imp with ⟨hw₁X, hw₁_lt⟩
  let C₁ : Set (EuclideanSpace ℝ (Fin n)) := X ∩ {z | f z i₀ ≤ f w₁ i₀}
  have hw₁_C₁ : w₁ ∈ C₁ := ⟨hw₁X, mem_ofPred_eq.mpr le_rfl⟩
  have hC₁_cl : IsClosed C₁ := hX_cl.inter ((hf_lsc i₀).isClosed_preimage (f w₁ i₀))
  have hC₁_conv : Convex ℝ C₁ := hX_conv.inter fun x hx y hy a b ha hb hab ↦
    mem_ofPred_eq.mpr <| ((hconv_all i₀).2 (mem_univ x) (mem_univ y) ha hb hab).trans <| by
      simp only [smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hx) ha,
        mul_le_mul_of_nonneg_left (mem_ofPred_eq.mp hy) hb,
        show a * f w₁ i₀ + b * f w₁ i₀ = f w₁ i₀ by linear_combination f w₁ i₀ * hab]
  let J₁ (z : EuclideanSpace ℝ (Fin n)) (j : {j : Fin m // j ≠ i₀}) : ℝ := f z j.1
  have hJ₁_conv (j : {j : Fin m // j ≠ i₀}) : ConvexOn ℝ C₁ (fun z ↦ J₁ z j) :=
    (hconv_all j.1).subset (subset_univ C₁) hC₁_conv
  have hno_weak (zStar : EuclideanSpace ℝ (Fin n))
      (hW : Multiobjective.IsWeaklyEfficient C₁ J₁ zStar) : False := by
    have hz_sol : zStar ∈ weakParetoSolSet X f :=
      mem_weakParetoSolSet_iff_forall_not_lt.mpr ⟨hW.mem.1, fun y hy hlt ↦
        hW.not_stronglyDominates ⟨hy, (hlt i₀).le.trans hW.mem.2⟩ fun j ↦ hlt j.1⟩
    linarith [show f xHat i₀ ≤ f zStar i₀ from hxHat_min hz_sol,
      show f zStar i₀ ≤ f w₁ i₀ from hW.mem.2]
  let ψ₁ (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun j : {j : Fin m // j ≠ i₀} ↦ f z j.1 - f w₁ j.1)
  have hψ₁_lsc : LowerSemicontinuous ψ₁ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
    have hpre : ψ₁ ⁻¹' Iic α = ⋂ j : {j : Fin m // j ≠ i₀}, {z | f z j.1 + (-f w₁ j.1) ≤ α} := by
      ext z; simp [ψ₁, sub_eq_add_neg]
    exact hpre ▸ isClosed_iInter fun j ↦
      ((hf_lsc j.1).add continuous_const.lowerSemicontinuous).isClosed_preimage α
  let RSeq (k : ℕ) : ℝ := ‖w₁‖ + (k : ℝ) + 1
  have hR_pos (k : ℕ) : 0 < RSeq k := by dsimp [RSeq]; positivity
  let KSeq (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := C₁ ∩ Metric.closedBall 0 (RSeq k)
  have hw₁_K (k : ℕ) : w₁ ∈ KSeq k :=
    ⟨hw₁_C₁, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; dsimp [RSeq]; linarith)⟩
  choose zSeq hz_K hz_min using fun k : ℕ ↦ LowerSemicontinuousOn.exists_isMinOn
    ⟨w₁, hw₁_K k⟩
    (Metric.isCompact_of_isClosed_isBounded (hC₁_cl.inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right))
    (hψ₁_lsc.lowerSemicontinuousOn (KSeq k))
  have hz_le_w₁ (k : ℕ) (i : Fin m) : f (zSeq k) i ≤ f w₁ i := by
    by_cases hi : i = i₀
    · exact hi ▸ (hz_K k).1.2
    · have hψ_le : ψ₁ (zSeq k) ≤ 0 := (hz_min k (hw₁_K k)).trans_eq (by simp [ψ₁])
      linarith [(Finset.le_sup' (fun j : {j : Fin m // j ≠ i₀} ↦ f (zSeq k) j.1 - f w₁ j.1)
        (Finset.mem_univ ⟨i, hi⟩)).trans hψ_le]
  have hz_norm_eq (k : ℕ) : ‖zSeq k‖ = RSeq k := by
    refine le_antisymm (by simpa using Metric.mem_closedBall.mp (hz_K k).2) ?_
    by_contra hlt; rw [not_le] at hlt
    have hW_K : Multiobjective.IsWeaklyEfficient (KSeq k) J₁ (zSeq k) :=
      ⟨hz_K k, fun y hy hdom ↦ not_lt_of_ge (hz_min k hy) <|
        (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
          (sub_lt_sub_right (hdom j) (f w₁ j.1)).trans_le
            (Finset.le_sup' (fun l : {j : Fin m // j ≠ i₀} ↦ f (zSeq k) l.1 - f w₁ l.1)
              (Finset.mem_univ j))⟩
    have hloc : Multiobjective.IsLocallyWeaklyEfficient C₁ J₁ (zSeq k) :=
      ⟨(hz_K k).1, Metric.ball 0 (RSeq k), Metric.isOpen_ball.mem_nhds (by simpa using hlt),
        hW_K.of_subset (inter_subset_inter_right C₁ Metric.ball_subset_closedBall)
          ⟨(hz_K k).1, by simpa using hlt⟩⟩
    exact hno_weak (zSeq k) (hloc.isWeaklyEfficient_of_convex hC₁_conv hJ₁_conv)
  let dirSeq (k : ℕ) : EuclideanSpace ℝ (Fin n) := (RSeq k)⁻¹ • zSeq k
  have hdir_sph (k : ℕ) : dirSeq k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos k).le),
      hz_norm_eq k, inv_mul_cancel₀ (hR_pos k).ne']
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).isSeqCompact hdir_sph with
    ⟨u, hu_sph, φ, hφ_mono, hφ_lim⟩
  have hR_tend : Tendsto (fun k ↦ RSeq (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [RSeq]; linarith [norm_nonneg w₁])
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
  refine ⟨u, hu_sph, mem_asymptoticCone_iff_seq.mpr
    ⟨fun k ↦ RSeq (φ k), fun k ↦ zSeq (φ k), fun k ↦ (hz_K (φ k)).1.1, hR_tend, hφ_lim⟩,
    mem_iInter.mpr fun i ↦ mem_horizonKernel_iff.mpr
      ((asymptoticFunction_le_liminf _ hR_tend hφ_lim).trans ?_)⟩
  have hq (k : ℕ) : ((f (RSeq (φ k) • dirSeq (φ k)) i : EReal) / (RSeq (φ k) : EReal)) ≤
      (((f w₁ i * (RSeq (φ k))⁻¹ : ℝ)) : EReal) := by
    rw [smul_inv_smul₀ (hR_pos (φ k)).ne' (zSeq (φ k)), ← EReal.coe_div, EReal.coe_le_coe_iff,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hz_le_w₁ (φ k) i) (inv_nonneg.mpr (hR_pos (φ k)).le)
  have hz : Tendsto (fun k ↦ (((f w₁ i * (RSeq (φ k))⁻¹ : ℝ)) : EReal)) atTop (𝓝 (0 : EReal)) :=
    EReal.tendsto_coe.mpr <| by simpa using hR_tend.inv_tendsto_atTop.const_mul (f w₁ i)
  exact (liminf_le_liminf (Eventually.of_forall hq)).trans hz.liminf_eq.le

/-- For a closed convex constraint set `X` and an orthant-convex componentwise lower
semicontinuous objective `f` whose perturbed weak Pareto solution mapping is lower semicontinuous
at `0`, boundedness of `perturbedWeakParetoSolSet X f 0` is equivalent to the asymptotic
horizon-kernel qualification condition. -/
theorem isBounded_perturbedWeakParetoSolSet_zero_iff_horizonKernel_iUnion [NeZero m]
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hf_conv : IsOrthantConvex f)
    (hf_lsc : ∀ i, LowerSemicontinuous (fun x ↦ f x i))
    (hlsc : IsSetValuedLscAt (perturbedWeakParetoSolSet X f) 0) :
    Bornology.IsBounded (perturbedWeakParetoSolSet X f 0) ↔
      asymptoticCone ℝ X ∩
        (⋃ i : Fin m, horizonKernel (fun x ↦ (f x i : EReal))) = {0} := by
  rw [perturbedWeakParetoSolSet_zero]
  refine ⟨fun hbdd ↦ ?_, isBounded_weakParetoSolSet_of_horizonKernel_iUnion⟩
  have hSol_ne : (weakParetoSolSet X f).Nonempty := by
    simpa [perturbedWeakParetoSolSet_zero] using hlsc.nonempty
  rcases hSol_ne with ⟨xInit, hxInit⟩
  have hX_ne : X.Nonempty := ⟨xInit, weakParetoSolSet_subset X f hxInit⟩
  have hInter_zero := asymptoticCone_inter_iInter_horizonKernel_eq_singleton_zero_of_lscAt
    hX_cl hX_conv hf_conv hf_lsc hlsc
  refine Subset.antisymm (fun d ⟨hd_cone, hd_union⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr hX_ne,
      mem_iUnion.mpr ⟨(0 : Fin m), zero_mem_horizonKernel ⟨0, by simp⟩⟩⟩)
  rw [mem_singleton_iff]; by_contra hd_ne
  rcases mem_iUnion.mp hd_union with ⟨i₀, hdi₀⟩
  by_cases hmin : ∃ xStar ∈ X, IsMinOn (fun z ↦ f z i₀) X xStar
  · rcases hmin with ⟨xStar, hxStarX, hxStarMin⟩
    have hd_sol : d ∈ asymptoticCone ℝ (weakParetoSolSet X f) :=
      mem_asymptoticCone_of_forall_ray fun t ht ↦ mem_weakParetoSolSet_iff_exists_le.mpr
        ⟨(mem_asymptoticCone_iff_of_convex_isClosed hX_conv hX_cl hxStarX).mp hd_cone t ht,
          fun y hy ↦ ⟨i₀, (coord_ray_le_of_mem_horizonKernel_convexOn
            (isOrthantConvex_iff_forall_convexOn.mp hf_conv i₀) (hf_lsc i₀) hdi₀ xStar ht).trans
            (hxStarMin hy)⟩⟩
    exact hd_ne (mem_singleton_iff.mp
      (isBounded_iff_asymptoticCone_subset_singleton_zero.mp hbdd hd_sol))
  · rcases isEmpty_or_nonempty {j : Fin m // j ≠ i₀} with hSubEmpty | _
    · have hall : d ∈ ⋂ j : Fin m, horizonKernel (fun x ↦ (f x j : EReal)) :=
        mem_iInter.mpr fun j ↦
          if hj : j = i₀ then hj ▸ hdi₀ else False.elim (hSubEmpty.false ⟨j, hj⟩)
      exact hd_ne (mem_singleton_iff.mp (hInter_zero.subset ⟨hd_cone, hall⟩))
    · rcases exists_unbounded_sublevel_direction_of_not_isMinOn hX_cl hX_conv hf_conv hf_lsc hbdd
        ⟨xInit, hxInit⟩ hmin with ⟨u, hu_sph, hu_mem⟩
      have hu_zero : u = 0 := mem_singleton_iff.mp (hInter_zero.subset hu_mem)
      rw [hu_zero, mem_sphere_zero_iff_norm, norm_zero] at hu_sph
      exact zero_ne_one hu_sph

end LowerSemicontinuityAndConvex

/-! ### Convex Linear-Quadratic Example with Non-Singleton Weak Pareto Set -/

section LinearQuadExample

/-- Closed unbounded convex half-line `[-1, +∞)` in `EuclideanSpace ℝ (Fin 1)`. -/
def halflineConstraintSet : Set (EuclideanSpace ℝ (Fin 1)) := {x | -1 ≤ x 0}

theorem halflineConstraintSet_def :
    halflineConstraintSet = {x : EuclideanSpace ℝ (Fin 1) | -1 ≤ x 0} := by rfl

@[simp, grind =] theorem mem_halflineConstraintSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ halflineConstraintSet ↔ -1 ≤ x 0 := by rfl

/-- Convex planar objective `x ↦ (x_0, x_0^2)` on `EuclideanSpace ℝ (Fin 1)`. -/
def linearQuadObj (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, (x 0) ^ 2]

theorem linearQuadObj_def :
    linearQuadObj = fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![x 0, (x 0) ^ 2] := by rfl

@[simp, grind =] theorem linearQuadObj_apply (x : EuclideanSpace ℝ (Fin 1)) :
    linearQuadObj x = WithLp.toLp 2 ![x 0, (x 0) ^ 2] := by rfl

/-- The constraint set `halflineConstraintSet` is closed. -/
theorem isClosed_halflineConstraintSet : IsClosed halflineConstraintSet := by
  rw [halflineConstraintSet_def]
  exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)

/-- The constraint set `halflineConstraintSet` is unbounded. -/
theorem not_isBounded_halflineConstraintSet : ¬ Bornology.IsBounded halflineConstraintSet := by
  intro hbdd
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbdd with ⟨M, hM⟩
  let t : ℝ := max M 0 + 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hx : x ∈ halflineConstraintSet := by simp [x, t]; linarith [le_max_right M 0]
  have hnorm : ‖x‖ ≤ M := by simpa using hM hx
  have ht_pos : 0 ≤ t := by dsimp [t]; linarith [le_max_right M 0]
  have h0 : t ≤ ‖x‖ := by
    simpa [x, Real.norm_eq_abs, abs_of_nonneg ht_pos] using PiLp.norm_apply_le x 0
  linarith [le_max_left M 0]

/-- The constraint set `halflineConstraintSet` is convex. -/
theorem convex_halflineConstraintSet : Convex ℝ halflineConstraintSet :=
  fun x hx y hy a b ha hb hab ↦ by
    rw [mem_halflineConstraintSet_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

/-- The vector objective `linearQuadObj` is orthant-convex. -/
theorem isOrthantConvex_linearQuadObj : IsOrthantConvex linearQuadObj := by
  rw [isOrthantConvex_iff_forall_convexOn, Fin.forall_fin_two]; constructor
  · exact ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [WithLp.ofLp_toLp, smul_eq_mul]⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by linear_combination (a * x 0 ^ 2 + b * y 0 ^ 2) * hab.symm
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]

/-- Every coordinate of `linearQuadObj` is lower semicontinuous. -/
theorem lowerSemicontinuous_linearQuadObj :
    ∀ i : Fin 2, LowerSemicontinuous (fun x ↦ linearQuadObj x i) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hcont : ∀ i : Fin 2, Continuous (fun x ↦ linearQuadObj x i) := by
    rw [Fin.forall_fin_two]
    exact ⟨by simpa [WithLp.ofLp_toLp] using hc0,
      by simpa [WithLp.ofLp_toLp, Function.comp_def] using (continuous_pow 2).comp hc0⟩
  exact fun i ↦ (hcont i).lowerSemicontinuous

/-- For every linear perturbation `u` with `u 0 0 < 1` and `-2 ≤ u 1 0`, the perturbed weak
Pareto solution set of `linearQuadObj` on `halflineConstraintSet` is `[-1, u 1 0 / 2]`. -/
theorem perturbedWeakParetoSolSet_linearQuadObj {u : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    (hu0 : u 0 0 < 1) (hu1 : -2 ≤ u 1 0) :
    perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj u =
      {x | -1 ≤ x 0 ∧ x 0 ≤ u 1 0 / 2} := by
  ext x; simp only [mem_perturbedWeakParetoSolSet_iff, mem_weakParetoSolSet_iff_forall_not_lt,
    mem_halflineConstraintSet_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hx_ge, hweak⟩ ↦ ⟨hx_ge, ?_⟩, fun ⟨hx_ge, hx_le⟩ ↦ ⟨hx_ge, fun y _ hlt ↦ ?_⟩⟩
  · by_contra hgt; rw [not_le] at hgt
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![u 1 0 / 2]
    refine hweak y (by simp [y]; linarith) ?_
    rw [Fin.forall_fin_two]; constructor
    · simp only [perturbedObj_apply, linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, y]
      nlinarith
    · simp only [perturbedObj_apply, linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
        conj_trivial, y]
      nlinarith [sq_pos_of_pos (by linarith : 0 < x 0 - u 1 0 / 2)]
  · have h0 := hlt 0; have h1 := hlt 1
    simp only [perturbedObj_apply, linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at h0
    simp only [perturbedObj_apply, linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial] at h1
    have hy_lt_x : y 0 < x 0 := by nlinarith
    have hdiff : (y 0 ^ 2 - y 0 * u 1 0) - (x 0 ^ 2 - x 0 * u 1 0) =
        (y 0 - x 0) * (y 0 + x 0 - u 1 0) := by ring
    nlinarith

/-- For every linear perturbation `u` of norm `< 1`, the perturbed weak Pareto solution set of
`linearQuadObj` on `halflineConstraintSet` equals `[-1, u 1 0 / 2]`. -/
theorem perturbedWeakParetoSolSet_linearQuadObj_of_norm_lt_one
    {u : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hu : ‖u‖ < 1) :
    perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj u =
      {x | -1 ≤ x 0 ∧ x 0 ≤ u 1 0 / 2} := by
  have h0 : |u 0 0| < 1 := by
    have hle : |u 0 0| ≤ ‖u 0‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u 0) 0
    exact hle.trans_lt ((norm_le_pi_norm u 0).trans_lt hu)
  have h1 : |u 1 0| < 1 := by
    have hle : |u 1 0| ≤ ‖u 1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u 1) 0
    exact hle.trans_lt ((norm_le_pi_norm u 1).trans_lt hu)
  exact perturbedWeakParetoSolSet_linearQuadObj ((le_abs_self _).trans_lt h0)
    (by linarith [neg_le_abs (u 1 0)])

/-- At zero perturbation, the weak Pareto solution set of `linearQuadObj` on
`halflineConstraintSet` equals `[-1, 0]`. -/
theorem perturbedWeakParetoSolSet_linearQuadObj_zero :
    perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj 0 =
      {x | -1 ≤ x 0 ∧ x 0 ≤ 0} := by
  simpa using perturbedWeakParetoSolSet_linearQuadObj (u := 0) (by simp) (by simp)

/-- The unperturbed weak Pareto solution set of `linearQuadObj` on `halflineConstraintSet` is
not a singleton. -/
theorem not_exists_singleton_perturbedWeakParetoSolSet_linearQuadObj_zero :
    ¬ ∃ x₀, perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj 0 = {x₀} := by
  rintro ⟨x₀, hx₀⟩
  rw [perturbedWeakParetoSolSet_linearQuadObj_zero] at hx₀
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  have hp : p = x₀ := mem_singleton_iff.mp (hx₀ ▸ (by simp [p] : -1 ≤ p 0 ∧ p 0 ≤ 0))
  have hq : q = x₀ := mem_singleton_iff.mp (hx₀ ▸ (by simp [q] : -1 ≤ q 0 ∧ q 0 ≤ 0))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hp.trans hq.symm)
  simp [p, q] at h0

/-- The asymptotic cone of `halflineConstraintSet` meets the union of the coordinate horizon
kernels of `linearQuadObj` only at `0`. -/
theorem asymptoticCone_inter_horizonKernel_linearQuadObj :
    asymptoticCone ℝ halflineConstraintSet ∩
      (⋃ i : Fin 2, horizonKernel (fun x ↦ (linearQuadObj x i : EReal))) = {0} := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ halflineConstraintSet := by simp
  refine Subset.antisymm (fun d ⟨hd_cone, hd_union⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨zero_mem_asymptoticCone.mpr ⟨0, h0_mem⟩,
      mem_iUnion.mpr ⟨0, zero_mem_horizonKernel ⟨0, by simp⟩⟩⟩)
  rw [Convex.asymptoticCone_eq_ray_of_isClosed convex_halflineConstraintSet
    isClosed_halflineConstraintSet h0_mem, mem_ofPred_eq] at hd_cone
  have hd_nonneg : 0 ≤ d 0 := by
    by_contra hneg; rw [not_le] at hneg
    have hstep := mem_halflineConstraintSet_iff.mp
      (hd_cone (2 / (-d 0)) (div_nonneg (by norm_num) (by linarith)))
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul] at hstep
    have hprod : 2 / (-d 0) * d 0 = -2 := by field_simp [hneg.ne]
    linarith
  have hconv := isOrthantConvex_iff_forall_convexOn.mp isOrthantConvex_linearQuadObj
  rw [mem_iUnion, Fin.exists_fin_two] at hd_union
  rw [mem_singleton_iff]
  rcases hd_union with hd0_kern | hd1_kern
  · have hle := coord_ray_le_of_mem_horizonKernel_convexOn (hconv 0)
      (lowerSemicontinuous_linearQuadObj 0) hd0_kern 0 zero_le_one
    simp only [linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, zero_add, one_smul,
      PiLp.zero_apply] at hle
    ext j; fin_cases j; simp; linarith
  · have hle := coord_ray_le_of_mem_horizonKernel_convexOn (hconv 1)
      (lowerSemicontinuous_linearQuadObj 1) hd1_kern 0 zero_le_one
    simp only [linearQuadObj_apply, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add, one_smul, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hle
    have hd0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0)]
    ext j; fin_cases j; simp [hd0]

/-- At the small perturbation `u₀ = (1/2, 1/2)` of norm `1/2`, the point `x = 1/2` equals the
printed quotient `u_2 / (2 * (1 - u_1))` yet fails to be weakly Pareto optimal. -/
theorem not_mem_perturbedWeakParetoSolSet_linearQuadObj_printed_endpoint
    {u₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hu0 : u₀ 0 0 = 1 / 2) (hu1 : u₀ 1 0 = 1 / 2) :
    ‖u₀‖ = 1 / 2 ∧ (1 / 2 : ℝ) = u₀ 1 0 / (2 * (1 - u₀ 0 0)) ∧
      (WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) ∉
        perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj u₀ := by
  have hnorm0 : ‖u₀ 0‖ = 1 / 2 := by rw [PiLp.norm_eq_of_L2]; simp [hu0]
  have hnorm1 : ‖u₀ 1‖ = 1 / 2 := by rw [PiLp.norm_eq_of_L2]; simp [hu1]
  refine ⟨le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_)
    (hnorm0 ▸ norm_le_pi_norm u₀ 0), by rw [hu0, hu1]; norm_num, ?_⟩
  · rw [Fin.forall_fin_two]; exact ⟨hnorm0.le, hnorm1.le⟩
  · rw [perturbedWeakParetoSolSet_linearQuadObj (by linarith) (by linarith)]
    simp [hu1]

/-- Despite `perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj 0` not being a
singleton, `perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj` is lower
semicontinuous at `0`. -/
theorem isSetValuedLscAt_perturbedWeakParetoSolSet_linearQuadObj_zero :
    IsSetValuedLscAt (perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj) 0 := by
  have hne0 : (perturbedWeakParetoSolSet halflineConstraintSet linearQuadObj 0).Nonempty := by
    rw [perturbedWeakParetoSolSet_linearQuadObj_zero]; exact ⟨0, by simp⟩
  refine isSetValuedLscAt_iff_isOpen.mpr ⟨hne0, fun V hV_open hV_ne ↦ ?_⟩
  rcases hV_ne with ⟨xStar, hxStar_sol, hxStar_V⟩
  rw [perturbedWeakParetoSolSet_linearQuadObj_zero, mem_ofPred_eq] at hxStar_sol
  rcases Metric.isOpen_iff.mp hV_open xStar hxStar_V with ⟨δ, hδ, hball⟩
  have hz_ex : ∃ z ∈ V, -1 ≤ z 0 ∧ z 0 < 0 := by
    rcases eq_or_lt_of_le hxStar_sol.1 with h_eq | h_gt
    · exact ⟨xStar, hxStar_V, hxStar_sol.1, by linarith⟩
    · let r : ℝ := max (-1) (xStar 0 - δ / 2)
      let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]
      have hr_lt : r < xStar 0 := max_lt h_gt (by linarith)
      have hz_ball : z ∈ Metric.ball xStar δ := by
        rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
        simp only [Fin.sum_univ_one, PiLp.sub_apply, z, Matrix.cons_val_zero, Real.norm_eq_abs,
          sq_abs]
        have hr_ge : xStar 0 - δ / 2 ≤ r := le_max_right _ _
        have hnonneg : 0 ≤ xStar 0 - r := by linarith
        rw [show (r - xStar 0) ^ 2 = (xStar 0 - r) ^ 2 by ring, Real.sqrt_sq hnonneg]; linarith
      exact ⟨z, hball hz_ball, by simp [z, r], by simpa [z] using hr_lt.trans_le hxStar_sol.2⟩
  rcases hz_ex with ⟨z, hz_V, hz_ge, hz_neg⟩
  let ε : ℝ := min 1 (-2 * z 0)
  have hε : 0 < ε := lt_min zero_lt_one (by linarith)
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun u hu_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu_ball
  have hcoord_abs (i : Fin 2) : |u i 0| < ε := by
    have hi : |u i 0| ≤ ‖u i‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u i) 0
    exact hi.trans_lt ((norm_le_pi_norm u i).trans_lt hu_ball)
  have hu0 : u 0 0 < 1 :=
    (le_abs_self _).trans_lt ((hcoord_abs 0).trans_le (min_le_left _ _))
  have hu1_gt : 2 * z 0 < u 1 0 := by
    linarith [(neg_le_abs (u 1 0)).trans_lt ((hcoord_abs 1).trans_le (min_le_right _ _))]
  refine ⟨z, ?_, hz_V⟩
  rw [perturbedWeakParetoSolSet_linearQuadObj hu0 (by linarith), mem_ofPred_eq]
  exact ⟨hz_ge, by linarith⟩

end LinearQuadExample

end Papers.arxiv_2502_17974
