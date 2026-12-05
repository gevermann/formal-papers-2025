module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Mansour, "A Perturbative Multiplicity
   Theorem for the Borsuk-Ulam Setting", arXiv:2507.11556 (v1),
   https://arxiv.org/abs/2507.11556v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BorsukUlam.OctahedralTucker
public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.Instances.Sphere

import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Antipodal Coincidence Sets, Symmetry, Even Parity, and Classical Borsuk–Ulam Structure

This module formalizes the well-posed definitions and valid structural results of
`arXiv:2507.11556v1` (*A Perturbative Multiplicity Theorem for the Borsuk--Ulam Setting*) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2507_11556.oddDifference` and
  `Papers.arxiv_2507_11556.coincidenceSet`: the odd difference map $F(x) = f(x) - f(-x)$ and
  the antipodal coincidence set $\mathrm{Fix}(f) = \{x \in S^n \mid f(x) = f(-x)\}$.
* `Papers.arxiv_2507_11556.antipodal_ne_self_sphere`: the antipodal involution $x \mapsto -x$ on
  unit Euclidean spheres has no fixed points.
* `Papers.arxiv_2507_11556.even_card_of_involutive_fixedPointFree` and
  `Papers.arxiv_2507_11556.even_ncard_coincidenceSet`: any finite subset closed under a
  fixed-point-free involution has even cardinality; hence any finite coincidence set
  $\mathrm{Fix}(f)$ has even cardinality.
* `Papers.arxiv_2507_11556.classical_borsuk_ulam_sphere`,
  `Papers.arxiv_2507_11556.classical_borsuk_ulam_S2`, and
  `Papers.arxiv_2507_11556.two_le_ncard_coincidenceSet_of_finite`: classical Borsuk–Ulam for
  continuous maps $S^n \to \mathbb{R}^n$ and $S^2 \to \mathbb{R}^2$, yielding at least two
  antipodal coincidences whenever the coincidence set is finite.
* `Papers.arxiv_2507_11556.exists_smooth_family_finite_even_witness`: joint non-vacuity of
  genuinely $\epsilon$-varying smooth families $f_\epsilon : S^2 \to \mathbb{R}^2$ whose base map
  $f_0$ satisfies Borsuk–Ulam, whose odd difference $F_\epsilon$ is transverse to $0$ at every
  zero (`Surjective (mfderiv ...)`), and whose coincidence sets are finite of cardinality `2`.
* `Papers.arxiv_2507_11556.exists_smooth_map_coincidence_card_ge` and
  `Papers.arxiv_2507_11556.exists_smooth_family_coincidence_card_ge`: unbounded even
  multiplicity — for every $n : \mathbb{N}$, both an explicit analytic map $S^2 \to \mathbb{R}^2$
  and a genuinely $\epsilon$-varying smooth 1-parameter family $f_\epsilon : S^2 \to \mathbb{R}^2$
  whose coincidence sets for $\epsilon \neq 0$ are finite of even cardinality $\ge n$.

## Source correspondence

* Compiled source: `document.tex` (`arXiv:2507.11556v1`).
* Introduction quote (`document.tex:29-31`) & `Proof Outline` base case (`L51`):
  `classical_borsuk_ulam_sphere`, `classical_borsuk_ulam_S2`.
* Main Theorem coincidence set (`document.tex:40-42`): `coincidenceSet`, `mem_coincidenceSet_iff`,
  `two_le_ncard_coincidenceSet_of_finite`, `exists_smooth_map_coincidence_card_ge`,
  `exists_smooth_family_coincidence_card_ge`.
* `Proof Outline` odd difference (`document.tex:49`) & `Step 1` symmetry (`L55`):
  `oddDifference`, `oddDifference_neg`, `coincidenceSet_eq_oddDifference_preimage_zero`,
  `neg_mem_coincidenceSet_iff`, `antipodal_ne_self_sphere`, `even_ncard_coincidenceSet`.

## Formalization Notes

* The compiled theorem and proof outline contain irreparable mathematical errors (antipodal fixed
  points at the poles, odd cardinality of finite coincidence sets, $C^0$-generic finiteness, and
  odd splitting); see `PerturbedMultiplicityDisproof.lean`, `README.md#formalization-notes`, and
  `README.md`.
-/

namespace Papers.arxiv_2507_11556

open Metric Set Function
open scoped RealInnerProductSpace Manifold ContDiff

public section

section OddDifferenceAndSymmetry

/-- The odd difference map $F(x) = f(x) - f(-x)$ associated to a map $f : S^n \to E$ on the unit
Euclidean sphere $S^n \subset \mathbb{R}^{n+1}$ (`document.tex:49`). -/
@[expose] noncomputable def oddDifference {n : ℕ} {E : Type*} [AddGroup E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : E :=
  f x - f (-x)

/-- Definitional unfolding lemma for `oddDifference`. -/
lemma oddDifference_def {n : ℕ} {E : Type*} [AddGroup E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    oddDifference f x = f x - f (-x) :=
  rfl

@[simp]
lemma oddDifference_apply {n : ℕ} {E : Type*} [AddGroup E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    oddDifference f x = f x - f (-x) :=
  rfl

/-- `oddDifference f` is odd under the antipodal map `x ↦ -x` (`Step 1`, `document.tex:55`). -/
lemma oddDifference_neg {n : ℕ} {E : Type*} [AddGroup E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    oddDifference f (-x) = -oddDifference f x := by
  simp only [oddDifference_apply, neg_neg, neg_sub]

/-- If `f` is continuous, then `oddDifference f` is continuous. -/
lemma continuous_oddDifference {n : ℕ} {E : Type*} [TopologicalSpace E] [AddGroup E]
    [ContinuousSub E]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E} (hf : Continuous f) :
    Continuous (oddDifference f) :=
  hf.sub (hf.comp continuous_neg)

/-- The antipodal coincidence set $\mathrm{Fix}(f) = \{x \in S^n \mid f(x) = f(-x)\}$
(`document.tex:40`). -/
@[expose] def coincidenceSet {n : ℕ} {Y : Type*}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  {x | f x = f (-x)}

/-- Definitional unfolding lemma for `coincidenceSet`. -/
lemma coincidenceSet_def {n : ℕ} {Y : Type*}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y) :
    coincidenceSet f = {x | f x = f (-x)} :=
  rfl

@[simp]
lemma mem_coincidenceSet_iff {n : ℕ} {Y : Type*}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x ∈ coincidenceSet f ↔ f x = f (-x) :=
  Iff.rfl

/-- `coincidenceSet f` coincides with the zero set of `oddDifference f` (`document.tex:55`). -/
lemma coincidenceSet_eq_oddDifference_preimage_zero {n : ℕ} {E : Type*} [AddGroup E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E) :
    coincidenceSet f = oddDifference f ⁻¹' {0} := by
  ext x
  simp only [coincidenceSet_def, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
    oddDifference_apply, sub_eq_zero]

/-- `coincidenceSet f` is closed whenever `f` is continuous and `Y` is Hausdorff. -/
lemma isClosed_coincidenceSet {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y} (hf : Continuous f) :
    IsClosed (coincidenceSet f) :=
  isClosed_eq hf (hf.comp continuous_neg)

/-- `coincidenceSet f` is invariant under the antipodal involution `x ↦ -x`
(`Step 1`, `document.tex:55`). -/
lemma neg_mem_coincidenceSet_iff {n : ℕ} {Y : Type*}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    -x ∈ coincidenceSet f ↔ x ∈ coincidenceSet f := by
  simp only [mem_coincidenceSet_iff, neg_neg, eq_comm]

/-- A continuous map $f : S^n \to Y$ into a $T_2$ space has compact coincidence set. -/
lemma isCompact_coincidenceSet {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y} (hf : Continuous f) :
    IsCompact (coincidenceSet f) :=
  (isClosed_coincidenceSet hf).isCompact

end OddDifferenceAndSymmetry

section AntipodalParity

/-- On the unit sphere in any real normed space (in particular on $S^n$), the antipodal map
$x \mapsto -x$ has no fixed points. -/
theorem antipodal_ne_self_sphere (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : x ≠ -x :=
  ne_neg_of_mem_unit_sphere ℝ x

/-- Every finite set `s : Set α` invariant under a fixed-point-free involution `σ : α → α` has
even cardinality `Even s.ncard`. -/
theorem even_card_of_involutive_fixedPointFree {α : Type*} {σ : α → α}
    (hinv : Function.Involutive σ) (hfree : ∀ a, σ a ≠ a)
    {s : Set α} (hs_fin : s.Finite) (hs_inv : ∀ a ∈ s, σ a ∈ s) :
    Even s.ncard := by
  classical
  let σs : hs_fin.toFinset → hs_fin.toFinset :=
    fun a ↦ ⟨σ a.1, hs_fin.mem_toFinset.mpr (hs_inv a.1 (hs_fin.mem_toFinset.mp a.2))⟩
  have hinv_s : Function.Involutive σs := fun a ↦ Subtype.ext (hinv a.1)
  have hfree_s : ∀ a : hs_fin.toFinset, σs a ≠ a := fun a h ↦ hfree a.1 (congrArg Subtype.val h)
  have heven : Even (Fintype.card hs_fin.toFinset) :=
    TauCeti.even_card_of_nonempty_perfectMatching hs_fin.toFinset
      ⟨TauCeti.PerfectMatching.ofInvolutive hinv_s hfree_s⟩
  rw [Set.ncard_eq_toFinset_card s hs_fin]
  simpa only [Fintype.card_coe] using heven

/-- For **any** map $f : S^n \to Y$ whose coincidence set $\mathrm{Fix}(f)$ is finite,
$\mathrm{Fix}(f)$ has **even** cardinality (`Even (coincidenceSet f).ncard`). -/
theorem even_ncard_coincidenceSet {n : ℕ} {Y : Type*}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y}
    (hfin : (coincidenceSet f).Finite) :
    Even (coincidenceSet f).ncard :=
  even_card_of_involutive_fixedPointFree neg_involutive
    (fun x ↦ (antipodal_ne_self_sphere (n + 1) x).symm) hfin
    (fun _ hx ↦ neg_mem_coincidenceSet_iff.mpr hx)

/-- Even cardinality of the `Finset` representation of a finite coincidence set. -/
theorem even_toFinset_card_coincidenceSet {n : ℕ} {Y : Type*}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Y}
    (hfin : (coincidenceSet f).Finite) :
    Even hfin.toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact even_ncard_coincidenceSet hfin

end AntipodalParity

section ClassicalBorsukUlam

/-- **Classical Borsuk–Ulam Coincidence Theorem (`document.tex:29-31`)**: every continuous map
$f : S^n \to \mathbb{R}^n$ has at least one antipodal coincidence point $x \in \mathrm{Fix}(f)$. -/
theorem classical_borsuk_ulam_sphere (n : ℕ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) :
    (coincidenceSet f).Nonempty := by
  obtain ⟨x, hx⟩ := exists_antipodal_eq_of_continuous_sphere_euclidean (le_refl n) hf
  exact ⟨x, hx⟩

/-- Specialization of the classical Borsuk–Ulam coincidence theorem to $f : S^2 \to \mathbb{R}^2$
(`document.tex:29-31`, `L51`). -/
theorem classical_borsuk_ulam_S2
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 2)}
    (hf : Continuous f) :
    (coincidenceSet f).Nonempty :=
  classical_borsuk_ulam_sphere 2 hf

/-- Any continuous map $f : S^n \to \mathbb{R}^n$ with finite coincidence set has at least two
distinct antipodal coincidence points (in particular, never exactly one). -/
theorem two_le_ncard_coincidenceSet_of_finite {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hfin : (coincidenceSet f).Finite) :
    2 ≤ (coincidenceSet f).ncard := by
  obtain ⟨x, hx⟩ := classical_borsuk_ulam_sphere n hf
  have hne : x ≠ -x := antipodal_ne_self_sphere (n + 1) x
  have hneg : -x ∈ coincidenceSet f := neg_mem_coincidenceSet_iff.mpr hx
  have hsub : ({x, -x} : Set _) ⊆ coincidenceSet f := by
    intro y hy
    rcases hy with rfl | rfl <;> assumption
  have h2 : ({x, -x} : Set _).ncard = 2 := Set.ncard_pair hne
  exact h2 ▸ Set.ncard_le_ncard hsub hfin

end ClassicalBorsukUlam

section UnboundedMultiplicityAndWitnesses

/-- The ambient polynomial map on $\mathbb{R}^3 \to \mathbb{R}^2$ given by
$g_k(x_0, x_1, x_2) = (\prod_{j=0}^{2k} (x_0 - j x_2), x_1)$. Its restriction to $S^2$ is odd
and has exactly $2(2k + 1)$ antipodal coincidences on $S^2$. -/
private noncomputable def ambientOddMultiRoot (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∏ j : Fin (2 * k + 1), (v 0 - (j : ℝ) * v 2), v 1]

private lemma ambientOddMultiRoot_apply_zero (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    ambientOddMultiRoot k v 0 = ∏ j : Fin (2 * k + 1), (v 0 - (j : ℝ) * v 2) :=
  rfl

private lemma ambientOddMultiRoot_apply_one (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    ambientOddMultiRoot k v 1 = v 1 :=
  rfl

private lemma ambientOddMultiRoot_neg (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    ambientOddMultiRoot k (-v) = -ambientOddMultiRoot k v := by
  ext i
  fin_cases i
  · simp only [PiLp.neg_apply]
    change ∏ j : Fin (2 * k + 1), ((-v) 0 - (j : ℝ) * (-v) 2) =
        -(∏ j : Fin (2 * k + 1), (v 0 - (j : ℝ) * v 2))
    have hodd : ∀ j : Fin (2 * k + 1), (-v) 0 - (j : ℝ) * (-v) 2 = -(v 0 - (j : ℝ) * v 2) :=
      fun j ↦ by simp only [PiLp.neg_apply]; ring
    simp_rw [hodd, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, neg_one_mul]
  · simp [ambientOddMultiRoot_apply_one]

private lemma contDiff_ambientOddMultiRoot_zero (k : ℕ) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ∏ j : Fin (2 * k + 1), (v 0 - (j : ℝ) * v 2)) :=
  contDiff_prod (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (𝔸' := ℝ) fun j _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub
      ((contDiff_const (c := (j : ℝ))).mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma contDiff_ambientOddMultiRoot (k : ℕ) :
    ContDiff ℝ ∞ (ambientOddMultiRoot k) := by
  have heq : ambientOddMultiRoot k = fun v : EuclideanSpace ℝ (Fin 3) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (Fin.cons (∏ j : Fin (2 * k + 1), (v 0 - (j : ℝ) * v 2)) (Fin.cons (v 1) finZeroElim)) := by
    ext v i
    fin_cases i <;> simp [ambientOddMultiRoot]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_ambientOddMultiRoot_zero k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

/-- Restriction of `ambientOddMultiRoot k` to the unit sphere $S^2 \subset \mathbb{R}^3$. -/
private noncomputable def sphereOddMultiRoot (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  ambientOddMultiRoot k x.1

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
private lemma contMDiff_sphereOddMultiRoot (k : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (sphereOddMultiRoot k) :=
  (contDiff_ambientOddMultiRoot k).contMDiff.comp
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

private lemma sphereOddMultiRoot_neg (k : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereOddMultiRoot k (-x) = -sphereOddMultiRoot k x :=
  ambientOddMultiRoot_neg k x.1

private noncomputable def multiRootPoint (k : ℕ) (j : Fin (2 * k + 1)) (s : Bool) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let r : ℝ := (j : ℝ)
  let c : ℝ := 1 / √(r ^ 2 + 1)
  let σ : ℝ := if s then 1 else -1
  ⟨WithLp.toLp 2 ![σ * r * c, 0, σ * c], by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]
    have hpos : 0 < r ^ 2 + 1 := by positivity
    have hsq : c ^ 2 = (r ^ 2 + 1)⁻¹ := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt (x := r ^ 2 + 1) hpos.le, one_div]
    have hσ : σ ^ 2 = 1 := by cases s <;> norm_num [σ]
    rw [Fin.sum_univ_three]
    change (σ * r * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = 1
    calc
      (σ * r * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = σ ^ 2 * (r ^ 2 + 1) * c ^ 2 := by ring
      _ = 1 * (r ^ 2 + 1) * (r ^ 2 + 1)⁻¹ := by rw [hσ, hsq]
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ hpos.ne']⟩

private lemma multiRootPoint_mem_coincidenceSet (k : ℕ) (j : Fin (2 * k + 1)) (s : Bool) :
    multiRootPoint k j s ∈ coincidenceSet (sphereOddMultiRoot k) := by
  rw [mem_coincidenceSet_iff, sphereOddMultiRoot_neg]
  suffices h0 : sphereOddMultiRoot k (multiRootPoint k j s) = 0 by simp [h0]
  ext i
  fin_cases i
  · change ∏ m : Fin (2 * k + 1),
        ((multiRootPoint k j s).1 0 - (m : ℝ) * (multiRootPoint k j s).1 2) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    change (if s then (1 : ℝ) else -1) * (j : ℝ) * (1 / √((j : ℝ) ^ 2 + 1)) -
        (j : ℝ) * ((if s then (1 : ℝ) else -1) * (1 / √((j : ℝ) ^ 2 + 1))) = 0
    ring
  · rfl

private lemma multiRootPoint_injective (k : ℕ) :
    Function.Injective (fun p : Fin (2 * k + 1) × Bool ↦ multiRootPoint k p.1 p.2) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
  have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 0) h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 2) h
  dsimp only [multiRootPoint] at h0 h2
  change (if s₁ then (1 : ℝ) else -1) * (j₁ : ℝ) * (1 / √((j₁ : ℝ) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (j₂ : ℝ) * (1 / √((j₂ : ℝ) ^ 2 + 1)) at h0
  change (if s₁ then (1 : ℝ) else -1) * (1 / √((j₁ : ℝ) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (1 / √((j₂ : ℝ) ^ 2 + 1)) at h2
  have hc₁ : 0 < 1 / √((j₁ : ℝ) ^ 2 + 1) := by positivity
  have hc₂ : 0 < 1 / √((j₂ : ℝ) ^ 2 + 1) := by positivity
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at h2; linarith
    · simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h2; linarith
    · rfl
  subst hs
  have hσne : (if s₁ then (1 : ℝ) else -1) ≠ 0 := by cases s₁ <;> norm_num
  have hmul : (j₁ : ℝ) * ((if s₁ then (1 : ℝ) else -1) * (1 / √((j₁ : ℝ) ^ 2 + 1))) =
      (j₂ : ℝ) * ((if s₁ then (1 : ℝ) else -1) * (1 / √((j₂ : ℝ) ^ 2 + 1))) := by
    linarith
  rw [h2] at hmul
  have hz₂ : (if s₁ then (1 : ℝ) else -1) * (1 / √((j₂ : ℝ) ^ 2 + 1)) ≠ 0 :=
    mul_ne_zero hσne hc₂.ne'
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ hz₂ hmul
  have hj : j₁ = j₂ := Fin.ext (Nat.cast_injective hj_real)
  rw [hj]

private lemma coincidenceSet_sphereOddMultiRoot_eq_range (k : ℕ) :
    coincidenceSet (sphereOddMultiRoot k) =
      Set.range (fun p : Fin (2 * k + 1) × Bool ↦ multiRootPoint k p.1 p.2) := by
  ext x
  constructor
  · intro hx
    rw [mem_coincidenceSet_iff, sphereOddMultiRoot_neg] at hx
    have h0 : sphereOddMultiRoot k x = 0 := by
      have h2 : (2 : ℝ) • sphereOddMultiRoot k x = 0 := by
        rw [two_smul]
        nth_rw 2 [hx]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hy : x.1 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    have hxprod : ∏ j : Fin (2 * k + 1), (x.1 0 - (j : ℝ) * x.1 2) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hxprod
    have hx0 : x.1 0 = (j : ℝ) * x.1 2 := sub_eq_zero.mp hj
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
      have hm : ∑ i : Fin 3, (x.1 i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rwa [Fin.sum_univ_three] at hm
    have hzsq : ((j : ℝ) ^ 2 + 1) * (x.1 2) ^ 2 = 1 := by
      rw [hx0, hy] at hsum
      linarith
    have hpos : 0 < (j : ℝ) ^ 2 + 1 := by positivity
    have hc : (x.1 2) ^ 2 = (1 / √((j : ℝ) ^ 2 + 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (x := (j : ℝ) ^ 2 + 1) hpos.le]
      field_simp [hpos.ne']
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hz | hz
    · refine ⟨(j, true), Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change 1 * (j : ℝ) * (1 / √((j : ℝ) ^ 2 + 1)) = x.1 0
        rw [one_mul, ← hz, ← hx0]
      · change 0 = x.1 1
        exact hy.symm
      · change 1 * (1 / √((j : ℝ) ^ 2 + 1)) = x.1 2
        rw [one_mul, ← hz]
    · refine ⟨(j, false), Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change -1 * (j : ℝ) * (1 / √((j : ℝ) ^ 2 + 1)) = x.1 0
        calc
          -1 * (j : ℝ) * (1 / √((j : ℝ) ^ 2 + 1))
              = (j : ℝ) * -(1 / √((j : ℝ) ^ 2 + 1)) := by ring
          _ = x.1 0 := by rw [← hz, ← hx0]
      · change 0 = x.1 1
        exact hy.symm
      · change -1 * (1 / √((j : ℝ) ^ 2 + 1)) = x.1 2
        calc
          -1 * (1 / √((j : ℝ) ^ 2 + 1)) = -(1 / √((j : ℝ) ^ 2 + 1)) := by ring
          _ = x.1 2 := hz.symm
  · rintro ⟨⟨j, s⟩, rfl⟩
    exact multiRootPoint_mem_coincidenceSet k j s

/-- **Unbounded even multiplicity (`document.tex:42`)**: for every $n : \mathbb{N}$, there exists a
smooth (even $C^\infty$) map $f : S^2 \to \mathbb{R}^2$ extending smoothly to $\mathbb{R}^3$ whose
antipodal coincidence set is finite and has even cardinality at least $n$. -/
theorem exists_smooth_map_coincidence_card_ge (n : ℕ) :
    ∃ (f_ext : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ f_ext ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ f_ext x.1) ∧
      (coincidenceSet (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ f_ext x.1)).Finite ∧
      Even (coincidenceSet (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f_ext x.1)).ncard ∧
      n ≤ (coincidenceSet (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        f_ext x.1)).ncard := by
  refine ⟨ambientOddMultiRoot n, contDiff_ambientOddMultiRoot n, ?_, ?_, ?_, ?_⟩
  · exact have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
        TauCeti.finrank_euclideanSpace_fin_succ_fact 2
      (contDiff_ambientOddMultiRoot n).contMDiff.comp
        (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  · change (coincidenceSet (sphereOddMultiRoot n)).Finite
    rw [coincidenceSet_sphereOddMultiRoot_eq_range n]
    exact Set.finite_range _
  · exact even_ncard_coincidenceSet <| by
      change (coincidenceSet (sphereOddMultiRoot n)).Finite
      rw [coincidenceSet_sphereOddMultiRoot_eq_range n]
      exact Set.finite_range _
  · change n ≤ (coincidenceSet (sphereOddMultiRoot n)).ncard
    rw [coincidenceSet_sphereOddMultiRoot_eq_range n,
      Set.ncard_range_of_injective (multiRootPoint_injective n),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

/-- The 1-parameter ambient polynomial family on $\mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^2$
given by $g_{k,\epsilon}(x_0, x_1, x_2) = (\prod_{j=0}^{2k} (x_0 - \epsilon j x_2), x_1)$. -/
private noncomputable def ambientFamilyOddMultiRoot (k : ℕ) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∏ j : Fin (2 * k + 1), (v 0 - ε * (j : ℝ) * v 2), v 1]

private lemma contDiff_ambientFamilyOddMultiRoot_zero (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ∏ j : Fin (2 * k + 1), (p.2 0 - p.1 * (j : ℝ) * p.2 2)) :=
  contDiff_prod (𝕜 := ℝ) (E := ℝ × EuclideanSpace ℝ (Fin 3)) (𝔸' := ℝ) fun j _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).sub
      ((contDiff_fst.mul (contDiff_const (c := (j : ℝ)))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))

private lemma contDiff_ambientFamilyOddMultiRoot (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ambientFamilyOddMultiRoot k p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      ambientFamilyOddMultiRoot k p.1 p.2) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (Fin.cons (∏ j : Fin (2 * k + 1), (p.2 0 - p.1 * (j : ℝ) * p.2 2))
            (Fin.cons (p.2 1) finZeroElim)) := by
    ext p i
    fin_cases i <;> simp [ambientFamilyOddMultiRoot]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_ambientFamilyOddMultiRoot_zero k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd

private noncomputable def sphereFamilyOddMultiRoot (k : ℕ) (ε : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  ambientFamilyOddMultiRoot k ε x.1

private lemma sphereFamilyOddMultiRoot_neg (k : ℕ) (ε : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereFamilyOddMultiRoot k ε (-x) = -sphereFamilyOddMultiRoot k ε x := by
  ext i
  fin_cases i
  · simp only [PiLp.neg_apply]
    change ∏ j : Fin (2 * k + 1), ((-x.1) 0 - ε * (j : ℝ) * (-x.1) 2) =
        -(∏ j : Fin (2 * k + 1), (x.1 0 - ε * (j : ℝ) * x.1 2))
    have hodd : ∀ j : Fin (2 * k + 1),
        (-x.1) 0 - ε * (j : ℝ) * (-x.1) 2 = -(x.1 0 - ε * (j : ℝ) * x.1 2) :=
      fun j ↦ by simp only [PiLp.neg_apply]; ring
    simp_rw [hodd, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, neg_one_mul]
  · change -x.1 1 = -x.1 1
    rfl

private noncomputable def familyMultiRootPoint (k : ℕ) (ε : ℝ) (j : Fin (2 * k + 1)) (s : Bool) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let r : ℝ := ε * (j : ℝ)
  let c : ℝ := 1 / √(r ^ 2 + 1)
  let σ : ℝ := if s then 1 else -1
  ⟨WithLp.toLp 2 ![σ * r * c, 0, σ * c], by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]
    have hpos : 0 < r ^ 2 + 1 := by positivity
    have hsq : c ^ 2 = (r ^ 2 + 1)⁻¹ := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt (x := r ^ 2 + 1) hpos.le, one_div]
    have hσ : σ ^ 2 = 1 := by cases s <;> norm_num [σ]
    rw [Fin.sum_univ_three]
    change (σ * r * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = 1
    calc
      (σ * r * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = σ ^ 2 * (r ^ 2 + 1) * c ^ 2 := by ring
      _ = 1 * (r ^ 2 + 1) * (r ^ 2 + 1)⁻¹ := by rw [hσ, hsq]
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ hpos.ne']⟩

private lemma familyMultiRootPoint_mem_coincidenceSet (k : ℕ) (ε : ℝ) (j : Fin (2 * k + 1))
    (s : Bool) :
    familyMultiRootPoint k ε j s ∈ coincidenceSet (sphereFamilyOddMultiRoot k ε) := by
  rw [mem_coincidenceSet_iff, sphereFamilyOddMultiRoot_neg]
  suffices h0 : sphereFamilyOddMultiRoot k ε (familyMultiRootPoint k ε j s) = 0 by simp [h0]
  ext i
  fin_cases i
  · change ∏ m : Fin (2 * k + 1),
        ((familyMultiRootPoint k ε j s).1 0 - ε * (m : ℝ) * (familyMultiRootPoint k ε j s).1 2) = 0
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    change (if s then (1 : ℝ) else -1) * (ε * (j : ℝ)) * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) -
        ε * (j : ℝ) * ((if s then (1 : ℝ) else -1) * (1 / √((ε * (j : ℝ)) ^ 2 + 1))) = 0
    ring
  · rfl

private lemma familyMultiRootPoint_injective (k : ℕ) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (fun p : Fin (2 * k + 1) × Bool ↦ familyMultiRootPoint k ε p.1 p.2) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
  have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 0) h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 2) h
  dsimp only [familyMultiRootPoint] at h0 h2
  change (if s₁ then (1 : ℝ) else -1) * (ε * (j₁ : ℝ)) * (1 / √((ε * (j₁ : ℝ)) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (ε * (j₂ : ℝ)) * (1 / √((ε * (j₂ : ℝ)) ^ 2 + 1)) at h0
  change (if s₁ then (1 : ℝ) else -1) * (1 / √((ε * (j₁ : ℝ)) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (1 / √((ε * (j₂ : ℝ)) ^ 2 + 1)) at h2
  have hc₁ : 0 < 1 / √((ε * (j₁ : ℝ)) ^ 2 + 1) := by positivity
  have hc₂ : 0 < 1 / √((ε * (j₂ : ℝ)) ^ 2 + 1) := by positivity
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at h2; linarith
    · simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h2; linarith
    · rfl
  subst hs
  have hσne : (if s₁ then (1 : ℝ) else -1) ≠ 0 := by cases s₁ <;> norm_num
  have hmul : (ε * (j₁ : ℝ)) * ((if s₁ then (1 : ℝ) else -1) * (1 / √((ε * (j₁ : ℝ)) ^ 2 + 1))) =
      (ε * (j₂ : ℝ)) * ((if s₁ then (1 : ℝ) else -1) * (1 / √((ε * (j₂ : ℝ)) ^ 2 + 1))) := by
    linarith
  rw [h2] at hmul
  have hz₂ : (if s₁ then (1 : ℝ) else -1) * (1 / √((ε * (j₂ : ℝ)) ^ 2 + 1)) ≠ 0 :=
    mul_ne_zero hσne hc₂.ne'
  have hr_eq : ε * (j₁ : ℝ) = ε * (j₂ : ℝ) := mul_right_cancel₀ hz₂ hmul
  have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := mul_left_cancel₀ hε hr_eq
  have hj : j₁ = j₂ := Fin.ext (Nat.cast_injective hj_real)
  rw [hj]

private lemma coincidenceSet_sphereFamilyOddMultiRoot_eq_range (k : ℕ) (ε : ℝ) :
    coincidenceSet (sphereFamilyOddMultiRoot k ε) =
      Set.range (fun p : Fin (2 * k + 1) × Bool ↦ familyMultiRootPoint k ε p.1 p.2) := by
  ext x
  constructor
  · intro hx
    rw [mem_coincidenceSet_iff, sphereFamilyOddMultiRoot_neg] at hx
    have h0 : sphereFamilyOddMultiRoot k ε x = 0 := by
      have h2 : (2 : ℝ) • sphereFamilyOddMultiRoot k ε x = 0 := by
        rw [two_smul]
        nth_rw 2 [hx]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hy : x.1 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    have hxprod : ∏ j : Fin (2 * k + 1), (x.1 0 - ε * (j : ℝ) * x.1 2) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hxprod
    have hx0 : x.1 0 = (ε * (j : ℝ)) * x.1 2 := sub_eq_zero.mp hj
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
      have hm : ∑ i : Fin 3, (x.1 i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rwa [Fin.sum_univ_three] at hm
    have hzsq : ((ε * (j : ℝ)) ^ 2 + 1) * (x.1 2) ^ 2 = 1 := by
      rw [hx0, hy] at hsum
      linarith
    have hpos : 0 < (ε * (j : ℝ)) ^ 2 + 1 := by positivity
    have hc : (x.1 2) ^ 2 = (1 / √((ε * (j : ℝ)) ^ 2 + 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (x := (ε * (j : ℝ)) ^ 2 + 1) hpos.le]
      field_simp [hpos.ne']
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hz | hz
    · refine ⟨(j, true), Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change 1 * (ε * (j : ℝ)) * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) = x.1 0
        rw [one_mul, ← hz, ← hx0]
      · change 0 = x.1 1
        exact hy.symm
      · change 1 * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) = x.1 2
        rw [one_mul, ← hz]
    · refine ⟨(j, false), Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change -1 * (ε * (j : ℝ)) * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) = x.1 0
        calc
          -1 * (ε * (j : ℝ)) * (1 / √((ε * (j : ℝ)) ^ 2 + 1))
              = (ε * (j : ℝ)) * -(1 / √((ε * (j : ℝ)) ^ 2 + 1)) := by ring
          _ = x.1 0 := by rw [← hz, ← hx0]
      · change 0 = x.1 1
        exact hy.symm
      · change -1 * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) = x.1 2
        calc
          -1 * (1 / √((ε * (j : ℝ)) ^ 2 + 1)) = -(1 / √((ε * (j : ℝ)) ^ 2 + 1)) := by ring
          _ = x.1 2 := hz.symm
  · rintro ⟨⟨j, s⟩, rfl⟩
    exact familyMultiRootPoint_mem_coincidenceSet k ε j s

private lemma familyMultiRootPoint_eq_imp_slope_eq {k : ℕ} {ε₁ ε₂ : ℝ}
    {j₁ j₂ : Fin (2 * k + 1)} {s₂ : Bool}
    (h : familyMultiRootPoint k ε₁ j₁ true = familyMultiRootPoint k ε₂ j₂ s₂) :
    ε₁ * (j₁ : ℝ) = ε₂ * (j₂ : ℝ) := by
  have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 0) h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 2) h
  dsimp only [familyMultiRootPoint] at h0 h2
  change (1 : ℝ) * (ε₁ * (j₁ : ℝ)) * (1 / √((ε₁ * (j₁ : ℝ)) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (ε₂ * (j₂ : ℝ)) * (1 / √((ε₂ * (j₂ : ℝ)) ^ 2 + 1)) at h0
  change (1 : ℝ) * (1 / √((ε₁ * (j₁ : ℝ)) ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (1 / √((ε₂ * (j₂ : ℝ)) ^ 2 + 1)) at h2
  have hc₁ : 0 < 1 / √((ε₁ * (j₁ : ℝ)) ^ 2 + 1) := by positivity
  have hc₂ : 0 < 1 / √((ε₂ * (j₂ : ℝ)) ^ 2 + 1) := by positivity
  have hs : s₂ = true := by
    cases s₂
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at h2
      linarith
    · rfl
  subst hs
  simp only [↓reduceIte, one_mul] at h0 h2
  rw [h2] at h0
  exact mul_right_cancel₀ hc₂.ne' h0

private lemma sphereFamilyOddMultiRoot_injective {n : ℕ} {ε₁ ε₂ : ℝ}
    (heq : sphereFamilyOddMultiRoot (n + 1) ε₁ = sphereFamilyOddMultiRoot (n + 1) ε₂) :
    ε₁ = ε₂ := by
  wlog hle : |ε₂| ≤ |ε₁| generalizing ε₁ ε₂
  · exact (this heq.symm (le_of_not_ge hle)).symm
  by_cases hε₁ : ε₁ = 0
  · subst hε₁
    have hε₂ : ε₂ = 0 := abs_nonpos_iff.mp (by simpa using hle)
    exact hε₂.symm
  · let j_max : Fin (2 * (n + 1) + 1) := ⟨2 * (n + 1), by omega⟩
    have hmem : familyMultiRootPoint (n + 1) ε₁ j_max true ∈
        coincidenceSet (sphereFamilyOddMultiRoot (n + 1) ε₂) := by
      rw [← heq]
      exact familyMultiRootPoint_mem_coincidenceSet (n + 1) ε₁ j_max true
    rw [coincidenceSet_sphereFamilyOddMultiRoot_eq_range] at hmem
    obtain ⟨⟨j₂, s₂⟩, hpt⟩ := hmem
    have hslope : ε₁ * (j_max : ℝ) = ε₂ * (j₂ : ℝ) :=
      familyMultiRootPoint_eq_imp_slope_eq hpt.symm
    have habs : |ε₁| * (2 * (n + 1) : ℝ) ≤ |ε₁| * (j₂ : ℝ) := by
      have h1 : |ε₁| * (2 * (n + 1) : ℝ) = |ε₂| * (j₂ : ℝ) := by
        have h := congrArg abs hslope
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h
        simpa [j_max] using h
      rw [h1]
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    have hj_ge : ((2 * (n + 1) : ℕ) : ℝ) ≤ (j₂ : ℝ) := by
      push_cast
      exact le_of_mul_le_mul_left habs (abs_pos.mpr hε₁)
    have hj_nat : 2 * (n + 1) ≤ (j₂ : ℕ) := Nat.cast_le.mp hj_ge
    have hj_eq_nat : (j₂ : ℕ) = 2 * (n + 1) := by
      have hlt := j₂.isLt
      omega
    have hj_eq_real : (j₂ : ℝ) = (j_max : ℝ) := by
      simp [j_max, hj_eq_nat]
    rw [hj_eq_real] at hslope
    have hj_ne : (j_max : ℝ) ≠ 0 := by
      simp only [j_max, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      positivity
    exact mul_right_cancel₀ hj_ne hslope

/-- **Unbounded even multiplicity along smooth 1-parameter families (`document.tex:42`)**:
for every $n : \mathbb{N}$, there exists a genuinely $\epsilon$-varying $C^\infty$ family of
smooth maps $f_\epsilon : S^2 \to \mathbb{R}^2$ (extending smoothly to
$\mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^2$) such that $f_0$ satisfies the classical
Borsuk–Ulam coincidence theorem and for **every** $\epsilon \neq 0$ (in particular, for all
sufficiently small $\epsilon > 0$), $\mathrm{Fix}(f_\epsilon)$ is finite and has **even**
cardinality at least $n$. -/
theorem exists_smooth_family_coincidence_card_ge (n : ℕ) :
    ∃ (f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))),
      (∃ f_ext : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ f_ext ∧ ∀ ε x, f ε x = f_ext (ε, x.1)) ∧
      (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ → f ε₁ ≠ f ε₂) ∧
      (∀ ε : ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (f ε)) ∧
      (coincidenceSet (f 0)).Nonempty ∧
      (∀ ε : ℝ, ε ≠ 0 →
        (coincidenceSet (f ε)).Finite ∧
        Even (coincidenceSet (f ε)).ncard ∧
        n ≤ (coincidenceSet (f ε)).ncard) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun ε ↦ ⟨sphereFamilyOddMultiRoot (n + 1) ε,
      ((contDiff_ambientFamilyOddMultiRoot (n + 1)).comp
        (contDiff_const (c := ε).prodMk contDiff_id)).contMDiff.comp
        (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) |>.continuous⟩
  refine ⟨f, ⟨fun p ↦ ambientFamilyOddMultiRoot (n + 1) p.1 p.2,
    contDiff_ambientFamilyOddMultiRoot (n + 1), fun _ _ ↦ rfl⟩,
    ?_, fun ε ↦ ?_, classical_borsuk_ulam_S2 (f 0).continuous, fun ε hε ↦ ?_⟩
  · intro ε₁ ε₂ hne heq
    apply hne
    apply sphereFamilyOddMultiRoot_injective (n := n)
    funext x
    exact DFunLike.congr_fun heq x
  · have hcomp : (f ε : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 2)) = fun x ↦ ambientFamilyOddMultiRoot (n + 1) ε x.1 := rfl
    rw [hcomp]
    exact ((contDiff_ambientFamilyOddMultiRoot (n + 1)).comp
      (contDiff_const (c := ε).prodMk contDiff_id)).contMDiff.comp
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  · have hrange : coincidenceSet (f ε) =
        Set.range (fun p : Fin (2 * (n + 1) + 1) × Bool ↦
          familyMultiRootPoint (n + 1) ε p.1 p.2) :=
      coincidenceSet_sphereFamilyOddMultiRoot_eq_range (n + 1) ε
    have hfin : (coincidenceSet (f ε)).Finite := by
      rw [hrange]
      exact Set.finite_range _
    have hcard : (coincidenceSet (f ε)).ncard = (2 * (n + 1) + 1) * 2 := by
      rw [hrange, Set.ncard_range_of_injective (familyMultiRootPoint_injective (n + 1) hε),
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact ⟨hfin, even_ncard_coincidenceSet hfin, by omega⟩

private noncomputable def ambientLinearPerturb (ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 + ε * v 2, v 1]

private noncomputable def ambientLinearPerturbCLM (ε : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : Fin 2 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := ![
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + ε • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)]
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
  e.toContinuousLinearMap.comp (ContinuousLinearMap.pi L)

private lemma ambientLinearPerturbCLM_apply (ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ambientLinearPerturbCLM ε v = ambientLinearPerturb ε v := by
  ext i
  fin_cases i
  · simp [ambientLinearPerturbCLM, ambientLinearPerturb]
  · simp [ambientLinearPerturbCLM, ambientLinearPerturb]

private lemma contDiff_ambientLinearPerturb :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ambientLinearPerturb p.1 p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ ambientLinearPerturb p.1 p.2) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (Fin.cons (p.2 0 + p.1 * p.2 2) (Fin.cons (p.2 1) finZeroElim)) := by
    ext p i
    fin_cases i <;> simp [ambientLinearPerturb]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).add
      (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd

private noncomputable def sphereLinearPerturb (ε : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  ambientLinearPerturb ε x.1

private lemma sphereLinearPerturb_neg (ε : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereLinearPerturb ε (-x) = -sphereLinearPerturb ε x := by
  ext i
  fin_cases i
  · change (-x.1 0 + ε * -x.1 2) = -(x.1 0 + ε * x.1 2)
    ring
  · change -x.1 1 = -x.1 1
    rfl

private noncomputable def linearPerturbZero (ε : ℝ) (s : Bool) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let c : ℝ := 1 / √(ε ^ 2 + 1)
  let σ : ℝ := if s then 1 else -1
  ⟨WithLp.toLp 2 ![σ * (-ε) * c, 0, σ * c], by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]
    have hpos : 0 < ε ^ 2 + 1 := by positivity
    have hsq : c ^ 2 = (ε ^ 2 + 1)⁻¹ := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le, one_div]
    have hσ : σ ^ 2 = 1 := by cases s <;> norm_num [σ]
    rw [Fin.sum_univ_three]
    change (σ * (-ε) * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = 1
    calc
      (σ * (-ε) * c) ^ 2 + 0 ^ 2 + (σ * c) ^ 2 = σ ^ 2 * (ε ^ 2 + 1) * c ^ 2 := by ring
      _ = 1 * (ε ^ 2 + 1) * (ε ^ 2 + 1)⁻¹ := by rw [hσ, hsq]
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ hpos.ne']⟩

private lemma linearPerturbZero_injective (ε : ℝ) :
    Function.Injective (linearPerturbZero ε) := by
  intro s₁ s₂ h
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ x.1 2) h
  dsimp only [linearPerturbZero] at h2
  change (if s₁ then (1 : ℝ) else -1) * (1 / √(ε ^ 2 + 1)) =
      (if s₂ then (1 : ℝ) else -1) * (1 / √(ε ^ 2 + 1)) at h2
  have hc : 0 < 1 / √(ε ^ 2 + 1) := by positivity
  cases s₁ <;> cases s₂
  · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at h2; linarith
  · simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h2; linarith
  · rfl

private lemma coincidenceSet_sphereLinearPerturb (ε : ℝ) :
    coincidenceSet (sphereLinearPerturb ε) = Set.range (linearPerturbZero ε) := by
  ext x
  constructor
  · intro hx
    rw [mem_coincidenceSet_iff, sphereLinearPerturb_neg] at hx
    have h0 : sphereLinearPerturb ε x = 0 := by
      have h2 : (2 : ℝ) • sphereLinearPerturb ε x = 0 := by
        rw [two_smul]
        nth_rw 2 [hx]
        exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hx0 : x.1 0 + ε * x.1 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hx1 : x.1 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    have hx0' : x.1 0 = (-ε) * x.1 2 := by linarith
    have hsum : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
      have hm : ∑ i : Fin 3, (x.1 i) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rwa [Fin.sum_univ_three] at hm
    have hpos : 0 < ε ^ 2 + 1 := by positivity
    have hc : (x.1 2) ^ 2 = (1 / √(ε ^ 2 + 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
      rw [hx0', hx1] at hsum
      have hmul : (ε ^ 2 + 1) * (x.1 2) ^ 2 = 1 := by linarith
      field_simp [hpos.ne']
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hz | hz
    · refine ⟨true, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change 1 * (-ε) * (1 / √(ε ^ 2 + 1)) = x.1 0
        rw [one_mul, ← hz, ← hx0']
      · change 0 = x.1 1
        exact hx1.symm
      · change 1 * (1 / √(ε ^ 2 + 1)) = x.1 2
        rw [one_mul, ← hz]
    · refine ⟨false, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      fin_cases i
      · change -1 * (-ε) * (1 / √(ε ^ 2 + 1)) = x.1 0
        calc
          -1 * (-ε) * (1 / √(ε ^ 2 + 1)) = (-ε) * -(1 / √(ε ^ 2 + 1)) := by ring
          _ = x.1 0 := by rw [← hz, ← hx0']
      · change 0 = x.1 1
        exact hx1.symm
      · change -1 * (1 / √(ε ^ 2 + 1)) = x.1 2
        calc
          -1 * (1 / √(ε ^ 2 + 1)) = -(1 / √(ε ^ 2 + 1)) := by ring
          _ = x.1 2 := hz.symm
  · rintro ⟨s, rfl⟩
    rw [mem_coincidenceSet_iff, sphereLinearPerturb_neg]
    suffices h0 : sphereLinearPerturb ε (linearPerturbZero ε s) = 0 by simp [h0]
    ext i
    fin_cases i
    · change (if s then (1 : ℝ) else -1) * (-ε) * (1 / √(ε ^ 2 + 1)) +
          ε * ((if s then (1 : ℝ) else -1) * (1 / √(ε ^ 2 + 1))) = 0
      ring
    · rfl

private lemma surjective_mfderiv_oddDifference_sphereLinearPerturb (ε : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hx : x ∈ coincidenceSet (sphereLinearPerturb ε)) :
    Function.Surjective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (oddDifference (sphereLinearPerturb ε)) x) := by
  have heq : oddDifference (sphereLinearPerturb ε) =
      fun y ↦ (2 : ℝ) • ambientLinearPerturbCLM ε y.1 := by
    ext y i
    rw [oddDifference_apply, sphereLinearPerturb_neg, sub_neg_eq_add, ← two_smul ℝ,
      PiLp.smul_apply, ambientLinearPerturbCLM_apply]
    rfl
  rw [heq]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ambientLinearPerturbCLM ε
  have hcomp : (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (2 : ℝ) • ambientLinearPerturbCLM ε y.1) = L ∘ Subtype.val := by
    ext y i
    rfl
  rw [hcomp]
  have hx0 : x.1 0 + ε * x.1 2 = 0 := by
    rw [coincidenceSet_sphereLinearPerturb] at hx
    rcases hx with ⟨s, rfl⟩
    change (if s then (1 : ℝ) else -1) * (-ε) * (1 / √(ε ^ 2 + 1)) +
        ε * ((if s then (1 : ℝ) else -1) * (1 / √(ε ^ 2 + 1))) = 0
    ring
  have hx1 : x.1 1 = 0 := by
    rw [coincidenceSet_sphereLinearPerturb] at hx
    rcases hx with ⟨s, rfl⟩
    rfl
  have hnorm : (x.1 0) ^ 2 + (x.1 1) ^ 2 + (x.1 2) ^ 2 = 1 := by
    have hm : ∑ i : Fin 3, (x.1 i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp x.2, one_pow]
    rwa [Fin.sum_univ_three] at hm
  have hs : (x.1 0) ^ 2 + (x.1 2) ^ 2 ≠ 0 := by
    rw [hx1] at hnorm
    nlinarith
  intro y
  let y0 : ℝ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ Subtype.val) x) y) 0
  let y1 : ℝ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ Subtype.val) x) y) 1
  let c : ℝ := 1 / (2 * ((x.1 0) ^ 2 + (x.1 2) ^ 2))
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    ![(y0 * (x.1 2) ^ 2) * c, y1 / 2, (-y0 * x.1 0 * x.1 2) * c]
  have hw_orth : w ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    change (x.1 0) * ((y0 * (x.1 2) ^ 2) * c) + x.1 1 * (y1 / 2) +
        x.1 2 * ((-y0 * x.1 0 * x.1 2) * c) = 0
    rw [hx1]
    ring
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hw_range : w ∈ (mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) x).range := by
    rw [range_mvfderiv_subtypeVal]
    exact hw_orth
  obtain ⟨v, hv⟩ := hw_range
  refine ⟨v, ?_⟩
  have hval_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ Subtype.val) x)).injective
  have hmv : NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ Subtype.val) x)
      (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (L ∘ Subtype.val) x v) =
      mvfderiv (𝓡 2) (L ∘ Subtype.val) x v := rfl
  rw [hmv, mvfderiv_comp_apply x L.differentiableAt.mdifferentiableAt hval_diff v,
    mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, L.fderiv]
  change L (mvfderiv (𝓡 2) Subtype.val x v) =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) ((L ∘ Subtype.val) x) y
  have hv' : mvfderiv (𝓡 2) Subtype.val x v = w := hv
  rw [hv']
  ext i
  fin_cases i
  · change 2 * ((w 0) + ε * (w 2)) = y0
    have hw0 : w 0 = (y0 * (x.1 2) ^ 2) * c := rfl
    have hw2 : w 2 = (-y0 * x.1 0 * x.1 2) * c := rfl
    rw [hw0, hw2]
    have hcalc : 2 * (((y0 * (x.1 2) ^ 2) * c) + ε * ((-y0 * x.1 0 * x.1 2) * c)) =
        y0 * (2 * ((x.1 2) ^ 2 - (ε * x.1 2) * x.1 0) * c) := by ring
    have heps : ε * x.1 2 = -x.1 0 := by linarith
    rw [hcalc, heps]
    dsimp only [c]
    field_simp [hs]
    ring
  · change 2 * (w 1) = y1
    have hw1 : w 1 = y1 / 2 := rfl
    rw [hw1]
    ring

/-- **Joint non-vacuity of genuinely $\epsilon$-varying smooth transverse families**: there exists a
smooth 1-parameter family of smooth maps $f_\epsilon : S^2 \to \mathbb{R}^2$ (extending smoothly to
$\mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^2$ and distinct for distinct $\epsilon$) such that
$f_0$ satisfies the classical Borsuk–Ulam coincidence theorem, every $\mathrm{Fix}(f_\epsilon)$ is
finite, nonempty, and has even cardinality ($2$), and at every $\epsilon \in \mathbb{R}$ and every
zero $x \in \mathrm{Fix}(f_\epsilon)$ the odd difference map $F_\epsilon(x) = f_\epsilon(x) -
f_\epsilon(-x)$ is transverse to $0$ (surjective differential). -/
theorem exists_smooth_family_finite_even_witness :
    ∃ (f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2))),
      (∃ f_ext : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ ∞ f_ext ∧
        ∀ ε x, f ε x = f_ext (ε, x.1)) ∧
      (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ → f ε₁ ≠ f ε₂) ∧
      (∀ ε : ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (f ε)) ∧
      (coincidenceSet (f 0)).Nonempty ∧
      (∀ ε : ℝ, (coincidenceSet (f ε)).Finite ∧
        Even (coincidenceSet (f ε)).ncard ∧
        (coincidenceSet (f ε)).ncard = 2) ∧
      (∀ ε : ℝ, ∀ x ∈ coincidenceSet (f ε),
        Function.Surjective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (oddDifference (f ε)) x)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let f : ℝ → C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSpace ℝ (Fin 2)) :=
    fun ε ↦ ⟨sphereLinearPerturb ε,
      ((contDiff_ambientLinearPerturb.comp
        (contDiff_const (c := ε).prodMk contDiff_id)).contMDiff.comp
        (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).continuous⟩
  refine ⟨f, ⟨fun p ↦ ambientLinearPerturb p.1 p.2, contDiff_ambientLinearPerturb, fun _ _ ↦ rfl⟩,
    ?_, fun ε ↦ ?_, classical_borsuk_ulam_S2 (f 0).continuous, fun ε ↦ ?_, fun ε x hx ↦ ?_⟩
  · intro ε₁ ε₂ hne heq
    let north : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨WithLp.toLp 2 ![0, 0, 1], by
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow,
          Fin.sum_univ_three]
        norm_num⟩
    have hpt := congrArg (fun g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        EuclideanSpace ℝ (Fin 2)) ↦ (g north) 0) heq
    change (0 : ℝ) + ε₁ * 1 = 0 + ε₂ * 1 at hpt
    exact hne (by linarith)
  · have hcomp : (f ε : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 2)) = fun x ↦ ambientLinearPerturb ε x.1 := rfl
    rw [hcomp]
    exact (contDiff_ambientLinearPerturb.comp
      (contDiff_const (c := ε).prodMk contDiff_id)).contMDiff.comp
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  · have hrange : coincidenceSet (f ε) = Set.range (linearPerturbZero ε) :=
      coincidenceSet_sphereLinearPerturb ε
    have hfin : (coincidenceSet (f ε)).Finite := by
      rw [hrange]
      exact Set.finite_range _
    have hcard : (coincidenceSet (f ε)).ncard = 2 := by
      rw [hrange, Set.ncard_range_of_injective (linearPerturbZero_injective ε),
        Nat.card_eq_fintype_card, Fintype.card_bool]
    exact ⟨hfin, even_ncard_coincidenceSet hfin, hcard⟩
  · exact surjective_mfderiv_oddDifference_sphereLinearPerturb ε x hx

end UnboundedMultiplicityAndWitnesses

end

end Papers.arxiv_2507_11556
