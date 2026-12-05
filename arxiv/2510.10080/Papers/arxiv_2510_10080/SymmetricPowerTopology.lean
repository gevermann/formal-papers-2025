module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Kim, "Metric Topologies on Multiset
   Spaces as Topological Monoids and Their Group Completion", arXiv:2510.10080 (v1),
   https://arxiv.org/abs/2510.10080v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10080.MultisetMetric
public import PaperLib.Topology.Constructions.Sym.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order

/-!
# Symmetric-Power Topologies and Non-Metrizability of $\mathrm{SP}([0, 1])$

This module formalizes the second half of Section 3 of Donghan Kim, *Metric Topologies on Multiset
Spaces as Topological Monoids and Their Group Completion* (`arXiv:2510.10080v1`), proved under
standard Lean axioms.

## Main declarations

- `image_ball_eq_ball_of_isometric`, `sum_dist_comp_perm`: isometric actions map open balls onto
  open balls and permutations act isometrically on `(Fin n → X, ℓ¹)` (Lemma 3.5).
- `piSumMetricSpace`, `symMetricSpace`, `SymMetricSpace`, `symDist_le_sum_dist`,
  `symMetricTopology_eq_quotient`: on `Sym X n` over a metric space `X`, the matching metric $d_n$
  induces the quotient topology from $X^n$ (Lemma 3.6).
- `symMetricSpace_isometry_ofSym`, `isometry_multisetSpace_ofSym`: the canonical embedding
  $\mathrm{SP}^n(X) \hookrightarrow \mathbb{N}[X]$ is an isometric embedding (Theorem 3.5).
- `multisetTopology_le_infiniteSymProdTopology`, `continuous_infiniteSymProd_to_multisetSpace`,
  `multisetTopology_eq_infiniteSymProdTopology_of_isolated`,
  `homeomorph_infiniteSymProd_multisetSpace_of_isolated`, `isolatedBenchmarkBase_isolated`,
  `nonempty_homeomorph_isolatedBenchmark`: the metric topology on $\mathbb{N}[X]$ is always coarser
  than the direct-limit topology on $\mathrm{SP}(X)$, coincides with it when the basepoint `e` is
  isolated (Theorem 3.7 and Remark 3.8), and satisfies the isolated-basepoint benchmark on
  $\{0\} \cup [1, 2]$.
- `unitRecipSet`, `not_isClosed_infiniteSymProd_unitRecipSet`, `unitRecipSquareMultiSet`,
  `isClosed_infiniteSymProd_unitRecipSquareMultiSet`,
  `not_isClosed_multisetSpace_unitRecipSquareMultiSet`,
  `multisetTopology_ne_infiniteSymProdTopology_unitIcc`,
  `not_firstCountableTopology_infiniteSymProd_unitIcc`,
  `not_metrizableSpace_infiniteSymProd_unitIcc`: analysis of Example 3.10 on $X = [0, 1]$, $e = 0$,
  showing that $K = \{[1/(k+1)]\}$ lies entirely in $\mathrm{SP}^1([0, 1])$ and is not closed in
  $\mathrm{SP}([0, 1])$ (Erratum 1), proving that the repaired growing-multiplicity family
  $K'' = \{m \cdot [1/m^2] \mid m \ge 1\}$ is closed in $\mathrm{SP}([0, 1])$ while converging to
  $[0]$ in $\mathbb{N}[[0, 1]]$, and proving via diagonalization across all degrees $k \ge 1$ that
  $\mathrm{SP}([0, 1])$ is neither first-countable nor metrizable.

## Source correspondence

- Section 3, Lemma 3.5: `image_ball_eq_ball_of_isometric`,
  `sum_dist_comp_perm`.
- Section 3, Lemma 3.6: `symDist_le_sum_dist`,
  `symMetricTopology_eq_quotient`.
- Section 3, Theorem: `symMetricSpace_isometry_ofSym`,
  `isometry_multisetSpace_ofSym`.
- Section 3, Theorem 3.7:
  `multisetTopology_eq_infiniteSymProdTopology_of_isolated`,
  `homeomorph_infiniteSymProd_multisetSpace_of_isolated`.
- Section 3, Remark 3.8 (lines 1020–1026): `multisetTopology_le_infiniteSymProdTopology`,
  `continuous_infiniteSymProd_to_multisetSpace`, `isolatedBenchmarkBase_isolated`,
  `nonempty_homeomorph_isolatedBenchmark`.
- Section 3, Example 3.10: `unitRecipSet`,
  `not_isClosed_infiniteSymProd_unitRecipSet`, `unitRecipSquareMultiSet`,
  `isClosed_infiniteSymProd_unitRecipSquareMultiSet`,
  `not_isClosed_multisetSpace_unitRecipSquareMultiSet`,
  `multisetTopology_ne_infiniteSymProdTopology_unitIcc`,
  `not_firstCountableTopology_infiniteSymProd_unitIcc`,
  `not_metrizableSpace_infiniteSymProd_unitIcc`.

## Formalization Notes

In `arXiv:2510.10080v1`, Example 3.10 sets $X = [0, 1]$, $e = 0$, and
$K = \{[1], [1/2], [1/3], \dots\} \subset \mathrm{SP}(X)$, and claims that $K \cap \mathrm{SP}^n(X)$
is finite for each $n$ (hence $K$ is closed in $\mathrm{SP}(X)$) and that this shows $[e]$ does not
admit a countable neighborhood basis in $\mathrm{SP}([0, 1])$. In fact, every singleton $[1/m]$
already lies in $\mathrm{SP}^1([0, 1]) \cong [0, 1]$, so $K \cap \mathrm{SP}^n(X) = K$ is infinite
for every $n \ge 1$ and $[1/m] \to [0]$ in $\mathrm{SP}^1([0, 1])$, meaning $K$ is not closed in
$\mathrm{SP}([0, 1])$ (`not_isClosed_infiniteSymProd_unitRecipSet`). Replacing $K$ with the
growing-multiplicity family $K'' = \{m \cdot [1/m^2] \mid m \ge 1\}$ restores finite intersections
$K'' \cap \mathrm{SP}^n([0, 1])$ for all $n$ while keeping $m \cdot [1/m^2] \to [0]$ in
$\mathbb{N}[[0, 1]]$, and diagonalizing across all degrees $k \ge 1$ proves that
$\mathrm{SP}([0, 1])$ is neither first-countable nor metrizable
(`not_firstCountableTopology_infiniteSymProd_unitIcc`,
`not_metrizableSpace_infiniteSymProd_unitIcc`).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_10080

/-! ### Isometric group actions on metric balls (Lemma 3.5) -/

section IsometricAction

/-- An isometric bijection `g : M ≃ M` maps `Metric.ball x r` onto `Metric.ball (g x) r`. -/
theorem image_ball_eq_ball_of_isometric {M : Type*} [PseudoMetricSpace M]
    (g : M ≃ M) (hg : Isometry g) (x : M) (r : ℝ) :
    g '' Metric.ball x r = Metric.ball (g x) r := by
  ext z
  simp only [Set.mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hg.dist_eq]
  · intro hz
    refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
    have hd : dist (g.symm z) x = dist z (g x) := by
      rw [← hg.dist_eq (g.symm z) x, g.apply_symm_apply]
    rwa [hd]

/-- The permutation action `(σ, f) ↦ f ∘ σ` on `Fin n → X` is isometric for the $\ell^1$ product
sum metric `∑ i, dist (f i) (g i)`. -/
theorem sum_dist_comp_perm {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f g : Fin n → X) :
    (∑ i : Fin n, dist (f (σ i)) (g (σ i))) = ∑ i : Fin n, dist (f i) (g i) :=
  Equiv.sum_comp σ fun i ↦ dist (f i) (g i)

end IsometricAction

/-! ### Matching metric topology on `Sym X n` and isometric embeddings (Lemma 3.6, Theorem) -/

section SymTopology

/-- Explicit `ℓ¹` metric space structure on `Fin n → X` with distance `∑ i, dist (f i) (g i)`. Kept
reducible so `Fin n → X` preserves Mathlib's canonical product topology. -/
@[instance_reducible]
noncomputable def piSumMetricSpace (X : Type*) [MetricSpace X] (n : ℕ) :
    MetricSpace (Fin n → X) where
  dist f g := ∑ i : Fin n, dist (f i) (g i)
  dist_self f := by simp
  dist_comm f g := Finset.sum_congr rfl fun _ _ ↦ dist_comm _ _
  dist_triangle f g h := by
    calc
      ∑ i : Fin n, dist (f i) (h i) ≤ ∑ i : Fin n, (dist (f i) (g i) + dist (g i) (h i)) :=
        Finset.sum_le_sum fun i _ ↦ dist_triangle _ _ _
      _ = (∑ i : Fin n, dist (f i) (g i)) + ∑ i : Fin n, dist (g i) (h i) :=
        Finset.sum_add_distrib
  eq_of_dist_eq_zero {f g} h0 := funext fun i ↦
    dist_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ dist_nonneg)).mp h0 i
      (Finset.mem_univ i))

private theorem piSumTopology_eq_pi {X : Type*} [MetricSpace X] (n : ℕ) :
    (piSumMetricSpace X n).toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  let mPi := piSumMetricSpace X n
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le, continuous_def]
    intro U hU
    rw [isOpen_pi_iff] at hU
    rw [@Metric.isOpen_iff (Fin n → X) mPi.toPseudoMetricSpace]
    intro f hf
    obtain ⟨I, u, hu, hsub⟩ := hU f hf
    have hex : ∀ i : Fin n, ∃ ε > 0, i ∈ I → Metric.ball (f i) ε ⊆ u i := fun i ↦
      if hi : i ∈ I then
        let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu i hi).1 (f i) (hu i hi).2
        ⟨ε, hε, fun _ ↦ hb⟩
      else
        ⟨1, zero_lt_one, fun hi' ↦ absurd hi' hi⟩
    choose ε hεpos hεball using hex
    by_cases hI : I.Nonempty
    · refine ⟨I.inf' hI ε, (Finset.lt_inf'_iff hI).mpr fun i _ ↦ hεpos i, fun {g} hg ↦ hsub ?_⟩
      intro i hi
      apply hεball i hi
      rw [Metric.mem_ball]
      have hle : dist (g i) (f i) ≤ ∑ j : Fin n, dist (g j) (f j) :=
        Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i)
      have hlt : ∑ j : Fin n, dist (g j) (f j) < I.inf' hI ε := hg
      exact hle.trans_lt (hlt.trans_le (Finset.inf'_le ε hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      exact ⟨1, zero_lt_one, fun {g} _ ↦ hsub fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  · rw [← continuous_id_iff_le,
      @continuous_iff_continuousAt _ _ Pi.topologicalSpace mPi.toUniformSpace.toTopologicalSpace]
    intro f
    change Filter.Tendsto id (@nhds _ Pi.topologicalSpace f)
      (@nhds _ mPi.toUniformSpace.toTopologicalSpace f)
    rw [@Metric.tendsto_nhds _ _ mPi.toPseudoMetricSpace]
    intro ε hε
    let δ : ℝ := ε / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine Filter.mem_of_superset
      (set_pi_mem_nhds Set.univ.toFinite fun i _ ↦ Metric.ball_mem_nhds (f i) hδ) ?_
    intro g hg
    have hg' : ∀ i : Fin n, dist (g i) (f i) < δ := fun i ↦ hg i (Set.mem_univ i)
    change (∑ i : Fin n, dist (g i) (f i)) < ε
    calc
      ∑ i : Fin n, dist (g i) (f i) ≤ ∑ _i : Fin n, δ :=
        Finset.sum_le_sum fun i _ ↦ (hg' i).le
      _ = (n : ℝ) * δ := by simp
      _ < ε := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith

/-- Reducible metric space structure on `Sym X n` induced by `symDist`. Kept reducible rather than
a global instance so `Sym X n` retains its canonical quotient topology without diamonds. -/
@[instance_reducible]
noncomputable def symMetricSpace (X : Type*) [MetricSpace X] (n : ℕ) :
    MetricSpace (Sym X n) where
  dist := symDist
  dist_self := symDist_self
  dist_comm := symDist_comm
  dist_triangle := symDist_triangle
  eq_of_dist_eq_zero := eq_of_symDist_eq_zero

/-- Wrapper type equipping `Sym X n` with the matching metric `symDist`. -/
@[ext]
structure SymMetricSpace (X : Type*) (n : ℕ) where
  /-- Underlying element of `Sym X n`. -/
  val : Sym X n

namespace SymMetricSpace

/-- Metric space instance on `SymMetricSpace X n` via `symDist`. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] {n : ℕ} :
    MetricSpace (SymMetricSpace X n) where
  dist s t := symDist s.val t.val
  dist_self s := symDist_self s.val
  dist_comm s t := symDist_comm s.val t.val
  dist_triangle s t u := symDist_triangle s.val t.val u.val
  eq_of_dist_eq_zero h0 := SymMetricSpace.ext (eq_of_symDist_eq_zero h0)

/-- Evaluation of `dist` on `SymMetricSpace X n`. -/
@[simp, grind =]
theorem dist_eq {X : Type*} [MetricSpace X] {n : ℕ} (s t : SymMetricSpace X n) :
    dist s t = symDist s.val t.val := rfl

end SymMetricSpace

/-- `Sym.ofFn` is `1`-Lipschitz from the `ℓ¹` sum metric on `Fin n → X` to `symDist` on
`Sym X n`. -/
theorem symDist_le_sum_dist {X : Type*} [PseudoMetricSpace X] {n : ℕ} (f g : Fin n → X) :
    symDist (Sym.ofFn f) (Sym.ofFn g) ≤ ∑ i : Fin n, dist (f i) (g i) := by
  simpa using symDist_ofFn_le f g (1 : Equiv.Perm (Fin n))

/-- On `Sym X n` over a metric space `X`, the metric topology induced by `symDist` coincides with
the quotient topology from `Fin n → X` (Lemma 3.6). -/
theorem symMetricTopology_eq_quotient (X : Type*) [MetricSpace X] (n : ℕ) :
    (symMetricSpace X n).toUniformSpace.toTopologicalSpace = Sym.instTopologicalSpace := by
  let mSym := symMetricSpace X n
  let mPi := piSumMetricSpace X n
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [@Metric.isOpen_iff _ mSym.toPseudoMetricSpace, ← Sym.isQuotientMap_ofFn.isOpen_preimage,
    ← piSumTopology_eq_pi (X := X) n, @Metric.isOpen_iff _ mPi.toPseudoMetricSpace]
  constructor
  · intro hU f hf
    obtain ⟨ε, hε, hball⟩ := hU (Sym.ofFn f) hf
    refine ⟨ε, hε, fun {g} hg ↦ hball ?_⟩
    change symDist (Sym.ofFn g) (Sym.ofFn f) < ε
    have hsum : ∑ i : Fin n, dist (g i) (f i) < ε := hg
    exact (symDist_le_sum_dist g f).trans_lt hsum
  · intro hpre s hs
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
    obtain ⟨ε, hε, hball⟩ := hpre f hs
    refine ⟨ε, hε, fun {t} ht ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
    have hlt : symDist (Sym.ofFn g) (Sym.ofFn f) < ε := ht
    obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist g f
    have hmem : g ∘ ⇑σ⁻¹ ∈ @Metric.ball (Fin n → X) mPi.toPseudoMetricSpace f ε := by
      change (∑ i : Fin n, dist (g (σ⁻¹ i)) (f i)) < ε
      have heq : (∑ i : Fin n, dist (g (σ⁻¹ i)) (f i)) = ∑ j : Fin n, dist (g j) (f (σ j)) := by
        rw [← Equiv.sum_comp σ fun i ↦ dist (g (σ⁻¹ i)) (f i)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [heq, hσ]
      exact hlt
    have hpre_mem : g ∘ ⇑σ⁻¹ ∈ Sym.ofFn ⁻¹' U := hball hmem
    simpa [Sym.ofFn_comp_perm] using hpre_mem

/-- Canonical homeomorphism `SymMetricSpace X n ≃ₜ Sym X n` (Lemma 3.6). -/
noncomputable def symMetricSpaceHomeomorph (X : Type*) [MetricSpace X] (n : ℕ) :
    SymMetricSpace X n ≃ₜ Sym X n where
  toFun := SymMetricSpace.val
  invFun := SymMetricSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [← symMetricTopology_eq_quotient X n,
      @Metric.isOpen_iff _ (symMetricSpace X n).toPseudoMetricSpace] at hU
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨ε, hε, hb⟩ := hU s.val hs
    exact ⟨ε, hε, fun {t} ht ↦ hb ht⟩
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [← symMetricTopology_eq_quotient X n,
      @Metric.isOpen_iff _ (symMetricSpace X n).toPseudoMetricSpace]
    rw [Metric.isOpen_iff] at hU
    intro s hs
    obtain ⟨ε, hε, hb⟩ := hU ⟨s⟩ hs
    exact ⟨ε, hε, fun {t} ht ↦ hb (a := ⟨t⟩) ht⟩

/-- The canonical inclusion `SymMetricSpace X n → MultisetSpace X e` is an isometry
(`thm:SPn_iso_embed`). -/
theorem symMetricSpace_isometry_ofSym {X : Type*} [MetricSpace X] (e : X) (n : ℕ) :
    Isometry (fun s : SymMetricSpace X n ↦ MultisetSpace.ofSym e n s.val) :=
  Isometry.of_dist_eq fun s t ↦ MultisetSpace.dist_ofSym_self_len e s.val t.val

/-- As a map from `Sym X n` equipped with its canonical quotient topology,
`MultisetSpace.ofSym e n : Sym X n → MultisetSpace X e` is a topological embedding and preserves
`symDist` (`thm:SPn_iso_embed`). -/
theorem isometry_multisetSpace_ofSym {X : Type*} [MetricSpace X] (e : X) (n : ℕ) :
    @Isometry (Sym X n) (MultisetSpace X e)
      (symMetricSpace X n).toPseudoMetricSpace.toPseudoEMetricSpace _
      (MultisetSpace.ofSym e n) :=
  @Isometry.of_dist_eq (Sym X n) (MultisetSpace X e) (symMetricSpace X n).toPseudoMetricSpace _ _
    fun s t ↦ MultisetSpace.dist_ofSym_self_len e s t

/-- Continuity of `MultisetSpace.ofSym e n : Sym X n → MultisetSpace X e` with respect to the
quotient topology on `Sym X n`. -/
@[continuity, fun_prop]
theorem continuous_multisetSpace_ofSym {X : Type*} [MetricSpace X] (e : X) (n : ℕ) :
    Continuous (MultisetSpace.ofSym e n : Sym X n → MultisetSpace X e) :=
  (symMetricSpace_isometry_ofSym e n).continuous.comp
    (symMetricSpaceHomeomorph X n).symm.continuous

/-- `MultisetSpace.ofSym e n : Sym X n → MultisetSpace X e` is a topological embedding for every
`n`. -/
theorem isEmbedding_multisetSpace_ofSym {X : Type*} [MetricSpace X] (e : X) (n : ℕ) :
    Topology.IsEmbedding (MultisetSpace.ofSym e n : Sym X n → MultisetSpace X e) :=
  (symMetricSpace_isometry_ofSym e n).isEmbedding.comp
    (symMetricSpaceHomeomorph X n).symm.isEmbedding

/-- The singleton embedding `X → MultisetSpace X e` is an isometry (case `n = 1` of
`thm:SPn_iso_embed`). -/
theorem isometry_multisetSpace_ofPoint {X : Type*} [MetricSpace X] (e : X) :
    Isometry (MultisetSpace.ofPoint e : X → MultisetSpace X e) :=
  MultisetSpace.isometry_ofPoint e

end SymTopology

/-! ### Comparison with the direct-limit topology $\mathrm{SP}(X)$ (Theorem 3.7, Remark 3.8) -/

section TopologyComparison

private lemma isOpen_pointedMultiset_iff_ball {X : Type*} [MetricSpace X] {e : X}
    {U : Set (PointedMultiset X e)} :
    @IsOpen (PointedMultiset X e) (multisetMetricSpace X e).toUniformSpace.toTopologicalSpace U ↔
      ∀ u ∈ U, ∃ ε > 0, ∀ v, multisetDist e v u < ε → v ∈ U := by
  rw [@Metric.isOpen_iff (PointedMultiset X e) (multisetMetricSpace X e).toPseudoMetricSpace]
  rfl

private lemma isOpen_preimage_val_multisetSpace {X : Type*} [MetricSpace X] {e : X}
    {U : Set (PointedMultiset X e)}
    (hU : @IsOpen (PointedMultiset X e)
      (multisetMetricSpace X e).toUniformSpace.toTopologicalSpace U) :
    IsOpen (MultisetSpace.val ⁻¹' U) := by
  rw [Metric.isOpen_iff]
  intro u hu
  obtain ⟨ε, hε, hb⟩ := isOpen_pointedMultiset_iff_ball.mp hU u.val hu
  exact ⟨ε, hε, fun {v} hv ↦ hb v.val hv⟩

/-- The canonical bijection `InfiniteSymProd X e → MultisetSpace X e` is continuous unconditionally
(Remark 3.8): the metric topology on `MultisetSpace X e` is coarser than the direct-limit topology
on `InfiniteSymProd X e`. -/
@[continuity, fun_prop]
theorem continuous_infiniteSymProd_to_multisetSpace {X : Type*} [MetricSpace X] (e : X) :
    Continuous (fun u : InfiniteSymProd X e ↦ (⟨u.val⟩ : MultisetSpace X e)) := by
  rw [InfiniteSymProd.continuous_iff]
  intro n
  exact continuous_multisetSpace_ofSym e n

/-- Every set open in the metric topology on `PointedMultiset X e` is open in the direct-limit
topology `infiniteSymProdTopology X e` (Remark 3.8). -/
theorem multisetTopology_le_infiniteSymProdTopology (X : Type*) [MetricSpace X] (e : X) :
    infiniteSymProdTopology X e ≤
      (multisetMetricSpace X e).toUniformSpace.toTopologicalSpace := by
  intro U hU
  rw [isOpen_infiniteSymProdTopology_iff]
  intro n
  let φ : InfiniteSymProd X e → MultisetSpace X e := fun u ↦ ⟨u.val⟩
  have hcont : Continuous (φ ∘ InfiniteSymProd.ofSym e n) :=
    (continuous_infiniteSymProd_to_multisetSpace e).comp (InfiniteSymProd.continuous_ofSym e n)
  exact (isOpen_preimage_val_multisetSpace hU).preimage hcont

private lemma isOpen_sym_iff_ball {X : Type*} [MetricSpace X] {n : ℕ} {W : Set (Sym X n)} :
    IsOpen W ↔ ∀ s ∈ W, ∃ ε > 0, ∀ t, symDist t s < ε → t ∈ W := by
  rw [← symMetricTopology_eq_quotient X n,
    @Metric.isOpen_iff (Sym X n) (symMetricSpace X n).toPseudoMetricSpace]
  rfl

private lemma symPadIter_add_right_eq_addCases {X : Type*} (e : X) {n k : ℕ} (f : Fin n → X) :
    symPadIter e (Nat.le_add_right n k) (Sym.ofFn f) =
      Sym.ofFn (fun p : Fin (n + k) ↦ Fin.addCases f (fun _ ↦ e) p) := by
  rw [symPadIter_ofFn]
  congr 1
  funext p
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p <;> simp

private lemma sum_dist_of_perm_le {X : Type*} [PseudoMetricSpace X] {n k : ℕ} {r : ℝ}
    (f : Fin n → X) (g : Fin (n + k) → X) (e : X)
    (hsum : symDist (symPadIter e (Nat.le_add_right n k) (Sym.ofFn f)) (Sym.ofFn g) < r)
    (hr : ∀ y ≠ e, r ≤ dist e y) :
    ∃ (σ : Equiv.Perm (Fin (n + k))),
      (∀ j : Fin k, g (σ (Fin.natAdd n j)) = e) ∧
        symDist (Sym.ofFn f) (Sym.ofFn (fun i : Fin n ↦ g (σ (Fin.castAdd k i)))) < r := by
  let fpad : Fin (n + k) → X := fun p ↦ Fin.addCases f (fun _ ↦ e) p
  rw [symPadIter_add_right_eq_addCases] at hsum
  obtain ⟨σ, hσ⟩ := exists_perm_eq_symDist fpad g
  rw [← hσ] at hsum
  have hsplit : ∑ p : Fin (n + k), dist (fpad p) (g (σ p)) =
      (∑ i : Fin n, dist (f i) (g (σ (Fin.castAdd k i)))) +
        ∑ j : Fin k, dist e (g (σ (Fin.natAdd n j))) := by
    rw [Fin.sum_univ_add (f := fun p : Fin (n + k) ↦ dist (fpad p) (g (σ p)))]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [fpad]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [fpad]
  rw [hsplit] at hsum
  have hj : ∀ j : Fin k, g (σ (Fin.natAdd n j)) = e := by
    intro j
    by_contra hne
    have hle : r ≤ dist e (g (σ (Fin.natAdd n j))) := hr _ hne
    have h1 : 0 ≤ ∑ i : Fin n, dist (f i) (g (σ (Fin.castAdd k i))) :=
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have h2 : dist e (g (σ (Fin.natAdd n j))) ≤
        ∑ j' : Fin k, dist e (g (σ (Fin.natAdd n j'))) :=
      Finset.single_le_sum (f := fun j' : Fin k ↦ dist e (g (σ (Fin.natAdd n j'))))
        (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
    linarith
  have hsum_zero : ∑ j : Fin k, dist e (g (σ (Fin.natAdd n j))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hj j, dist_self]
  rw [hsum_zero, add_zero] at hsum
  refine ⟨σ, hj, ?_⟩
  exact (symDist_le_sum_dist f (fun i : Fin n ↦ g (σ (Fin.castAdd k i)))).trans_lt hsum

private lemma inclSym_eq_of_tail_eq_base {X : Type*} [MetricSpace X] (e : X) {n k : ℕ}
    (g : Fin (n + k) → X) (σ : Equiv.Perm (Fin (n + k)))
    (hj : ∀ j : Fin k, g (σ (Fin.natAdd n j)) = e) :
    inclSym e (n + k) (Sym.ofFn g) =
      inclSym e n (Sym.ofFn (fun i : Fin n ↦ g (σ (Fin.castAdd k i)))) := by
  let g₁ : Fin n → X := fun i ↦ g (σ (Fin.castAdd k i))
  let g₁pad : Fin (n + k) → X := fun p ↦ Fin.addCases g₁ (fun _ ↦ e) p
  have hpad : symPadIter e (Nat.le_add_right n k) (Sym.ofFn g₁) = Sym.ofFn g := by
    apply eq_of_symDist_eq_zero
    refine le_antisymm ?_ (symDist_nonneg _ _)
    rw [symPadIter_add_right_eq_addCases]
    refine (symDist_ofFn_le g₁pad g σ).trans_eq ?_
    rw [Fin.sum_univ_add (f := fun p : Fin (n + k) ↦ dist (g₁pad p) (g (σ p)))]
    have h1 : (∑ i : Fin n, dist (g₁pad (Fin.castAdd k i)) (g (σ (Fin.castAdd k i)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [g₁pad, g₁]
    have h2 : (∑ j : Fin k, dist (g₁pad (Fin.natAdd n j)) (g (σ (Fin.natAdd n j)))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [g₁pad, hj j]
    rw [h1, h2, add_zero]
  rw [← hpad, inclSym_symPadIter]

/-- Theorem 3.7 (`thm:SP(X)_topology_equivalence`): if the basepoint `e : X` is isolated in `X`,
then the metric topology of `MultisetSpace X e` coincides with the direct-limit topology of
`InfiniteSymProd X e`. -/
theorem multisetTopology_eq_infiniteSymProdTopology_of_isolated (X : Type*) [MetricSpace X] (e : X)
    (he : {e} ∈ 𝓝 e) :
    (multisetMetricSpace X e).toUniformSpace.toTopologicalSpace = infiniteSymProdTopology X e := by
  refine le_antisymm ?_ (multisetTopology_le_infiniteSymProdTopology X e)
  obtain ⟨r₀, hr₀, hball_e⟩ := Metric.mem_nhds_iff.mp he
  have hiso : ∀ y ≠ e, r₀ ≤ dist e y := by
    intro y hne
    by_contra hlt
    push Not at hlt
    have hy : y ∈ Metric.ball e r₀ := by simpa [Metric.mem_ball, dist_comm] using hlt
    exact hne (Set.mem_singleton_iff.mp (hball_e hy))
  intro U hU
  rw [isOpen_pointedMultiset_iff_ball]
  intro u hu
  obtain ⟨n, s, rfl⟩ := exists_inclSym u
  obtain ⟨f, rfl⟩ := Sym.ofFn_surjective s
  have hUn : IsOpen (inclSym e n ⁻¹' U) := isOpen_infiniteSymProdTopology_iff.mp hU n
  obtain ⟨ε₀, hε₀, hball_n⟩ := isOpen_sym_iff_ball.mp hUn (Sym.ofFn f) hu
  refine ⟨min ε₀ (r₀ / 2), lt_min hε₀ (half_pos hr₀), fun v hv ↦ ?_⟩
  obtain ⟨m, t, rfl⟩ := exists_inclSym v
  obtain ⟨g, rfl⟩ := Sym.ofFn_surjective t
  rw [multisetDist_comm] at hv
  rcases le_or_gt n m with hnm | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [multisetDist_inclSym_eq_symDist_of_max_le e (Nat.le_add_right n k) (le_refl (n + k)),
      symPadIter_rfl] at hv
    have hr_bound : ∀ y ≠ e, min ε₀ (r₀ / 2) ≤ dist e y := fun y hy ↦
      (min_le_right _ _).trans ((half_le_self hr₀.le).trans (hiso y hy))
    obtain ⟨σ, hj, hsym⟩ := sum_dist_of_perm_le f g e hv hr_bound
    rw [inclSym_eq_of_tail_eq_base e g σ hj]
    refine hball_n (Sym.ofFn fun i : Fin n ↦ g (σ (Fin.castAdd k i))) ?_
    rw [symDist_comm]
    exact hsym.trans_le (min_le_left _ _)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
    rw [multisetDist_inclSym_eq_symDist_of_max_le e (le_refl (m + k)) (Nat.le_add_right m k),
      symPadIter_rfl, symDist_comm] at hv
    have hmem : symPadIter e (Nat.le_add_right m k) (Sym.ofFn g) ∈ inclSym e (m + k) ⁻¹' U :=
      hball_n _ (hv.trans_le (min_le_left _ _))
    change inclSym e (m + k) (symPadIter e (Nat.le_add_right m k) (Sym.ofFn g)) ∈ U at hmem
    rwa [inclSym_symPadIter] at hmem

/-- Canonical homeomorphism `InfiniteSymProd X e ≃ₜ MultisetSpace X e` when the basepoint `e` is
isolated in `X` (Theorem 3.7). -/
noncomputable def homeomorph_infiniteSymProd_multisetSpace_of_isolated (X : Type*) [MetricSpace X]
    (e : X) (he : {e} ∈ 𝓝 e) : InfiniteSymProd X e ≃ₜ MultisetSpace X e where
  toFun u := ⟨u.val⟩
  invFun u := ⟨u.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_infiniteSymProd_to_multisetSpace e
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    obtain ⟨V, hV, hVU⟩ :=
      (isOpen_induced_iff (t := infiniteSymProdTopology X e)).mp hU
    rw [← multisetTopology_eq_infiniteSymProdTopology_of_isolated X e he] at hV
    have hpre : (fun u : MultisetSpace X e ↦ (⟨u.val⟩ : InfiniteSymProd X e)) ⁻¹' U =
        MultisetSpace.val ⁻¹' V := by
      ext u
      simp [← hVU]
    rw [hpre]
    exact isOpen_preimage_val_multisetSpace hV

/-- Non-vacuity benchmark for Theorem 3.7 on `X = {0} ∪ [1, 2]` with isolated basepoint `e = 0`. -/
def isolatedBenchmarkSpace : Set ℝ := {0} ∪ Set.Icc 1 2

/-- The isolated basepoint `0` in `isolatedBenchmarkSpace`. -/
def isolatedBenchmarkBase : isolatedBenchmarkSpace := ⟨0, Or.inl rfl⟩

/-- `isolatedBenchmarkBase` is an isolated point of `isolatedBenchmarkSpace`. -/
theorem isolatedBenchmarkBase_isolated :
    ({isolatedBenchmarkBase} : Set isolatedBenchmarkSpace) ∈ 𝓝 isolatedBenchmarkBase := by
  rw [Metric.mem_nhds_iff]
  refine ⟨1 / 2, by positivity, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, isolatedBenchmarkBase, sub_zero] at hy
  rcases y.2 with hy0 | ⟨hy1, -⟩
  · exact Set.mem_singleton_iff.mpr (Subtype.ext hy0)
  · exfalso
    have habs : |(y : ℝ)| = (y : ℝ) := abs_of_nonneg (by linarith)
    linarith

/-- On `isolatedBenchmarkSpace = {0} ∪ [1, 2]`, `InfiniteSymProd` and `MultisetSpace` are
homeomorphic. -/
theorem nonempty_homeomorph_isolatedBenchmark :
    Nonempty (InfiniteSymProd isolatedBenchmarkSpace isolatedBenchmarkBase ≃ₜ
      MultisetSpace isolatedBenchmarkSpace isolatedBenchmarkBase) :=
  ⟨homeomorph_infiniteSymProd_multisetSpace_of_isolated
    isolatedBenchmarkSpace isolatedBenchmarkBase isolatedBenchmarkBase_isolated⟩

end TopologyComparison

/-! ### Example 3.10 and non-metrizability of $\mathrm{SP}([0, 1])$ -/

section UnitIntervalCounterexample

/-- Basepoint `0` in `[0, 1]`. -/
def unitIccBase : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- Point `1 / (k + 1)` in `[0, 1]` for `k : ℕ`. -/
noncomputable def unitRecipPt (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((k : ℝ) + 1), ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩

private lemma unitRecipPt_ne_base (k : ℕ) : unitRecipPt k ≠ unitIccBase := by
  intro h
  have hval : (1 : ℝ) / ((k : ℝ) + 1) = 0 := congrArg Subtype.val h
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- The singleton sequence set $K = \{[1], [1/2], [1/3], \dots\} \subset \mathrm{SP}([0, 1])$ from
Example 3.10. -/
noncomputable def unitRecipSet : Set (InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) :=
  Set.range fun k : ℕ ↦ InfiniteSymProd.ofSym unitIccBase 1 (Sym.replicate 1 (unitRecipPt k))

/-- Erratum 1 disproof: $K = \{[1], [1/2], [1/3], \dots\}$ is NOT closed in $\mathrm{SP}([0, 1])$,
because every $[1/(k+1)]$ lies in $\mathrm{SP}^1([0, 1])$ and $[1/(k+1)] \to [0] \notin K$ as
$k \to \infty$. -/
theorem not_isClosed_infiniteSymProd_unitRecipSet : ¬ IsClosed unitRecipSet := by
  intro hclosed
  have h1 : IsClosed (InfiniteSymProd.ofSym unitIccBase 1 ⁻¹' unitRecipSet) :=
    (InfiniteSymProd.isClosed_iff.mp hclosed) 1
  have h0mem : Sym.replicate 1 unitIccBase ∈
      InfiniteSymProd.ofSym unitIccBase 1 ⁻¹' unitRecipSet := by
    rw [← h1.closure_eq]
    rw [← symMetricTopology_eq_quotient (Set.Icc (0 : ℝ) 1) 1,
      @Metric.mem_closure_iff _ (symMetricSpace (Set.Icc (0 : ℝ) 1) 1).toPseudoMetricSpace]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨Sym.replicate 1 (unitRecipPt k), ⟨k, rfl⟩, ?_⟩
    change symDist (Sym.replicate 1 unitIccBase) (Sym.replicate 1 (unitRecipPt k)) < ε
    rw [symDist_replicate_one, Subtype.dist_eq, Real.dist_eq, unitIccBase, unitRecipPt]
    have habs : |(0 : ℝ) - 1 / ((k : ℝ) + 1)| = 1 / ((k : ℝ) + 1) := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [habs, div_lt_iff₀ (by positivity)]
    have h1lt : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
    nlinarith
  rcases h0mem with ⟨k, hk⟩
  have hpt : unitRecipPt k = unitIccBase :=
    Sym.replicate_right_injective one_ne_zero (InfiniteSymProd.ofSym_injective unitIccBase 1 hk)
  exact unitRecipPt_ne_base k hpt

/-- Point `1 / (k + 1)^2` in `[0, 1]` for `k : ℕ`. -/
noncomputable def unitRecipSqPt (k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / (((k : ℝ) + 1) ^ 2),
    ⟨by positivity, (div_le_one (by positivity)).mpr
      (by have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)⟩⟩

private lemma unitRecipSqPt_ne_base (k : ℕ) : unitRecipSqPt k ≠ unitIccBase := by
  intro h
  have hval : (1 : ℝ) / (((k : ℝ) + 1) ^ 2) = 0 := congrArg Subtype.val h
  have hpos : (0 : ℝ) < 1 / (((k : ℝ) + 1) ^ 2) := by positivity
  linarith

/-- Repaired growing-multiplicity diagonal set
$K'' = \{(k + 1) \cdot [1/(k + 1)^2] \mid k \in \mathbb{N}\}$ in $\mathrm{SP}([0, 1])$. -/
noncomputable def unitRecipSquareMultiSet :
    Set (InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) :=
  Set.range fun k : ℕ ↦
    InfiniteSymProd.ofSym unitIccBase (k + 1) (Sym.replicate (k + 1) (unitRecipSqPt k))

private lemma nonBaseCount_replicate_ne {X : Type*} {e x : X} (hx : x ≠ e) (m : ℕ) :
    nonBaseCount (inclSym e m (Sym.replicate m x)) = m :=
  nonBaseCount_inclSym_of_forall_ne fun _ hy ↦ (Sym.mem_replicate.mp hy).2 ▸ hx

/-- The growing-multiplicity set $K''$ is closed in $\mathrm{SP}([0, 1])$, because its intersection
with each $\mathrm{SP}^n([0, 1])$ is finite. -/
theorem isClosed_infiniteSymProd_unitRecipSquareMultiSet :
    IsClosed unitRecipSquareMultiSet := by
  rw [InfiniteSymProd.isClosed_iff]
  intro n
  have hfin : (InfiniteSymProd.ofSym unitIccBase n ⁻¹' unitRecipSquareMultiSet).Finite := by
    refine Set.Finite.subset ((Finset.range n).finite_toSet.biUnion fun k _ ↦
      (Set.finite_singleton
        (InfiniteSymProd.ofSym unitIccBase (k + 1)
          (Sym.replicate (k + 1) (unitRecipSqPt k)))).preimage
        (InfiniteSymProd.ofSym_injective unitIccBase n).injOn) ?_
    rintro s ⟨k, hk⟩
    have hcnt : nonBaseCount (inclSym unitIccBase n s) ≤ n :=
      mem_range_inclSym_iff.mp ⟨s, rfl⟩
    have hcnt_k : nonBaseCount (inclSym unitIccBase (k + 1)
        (Sym.replicate (k + 1) (unitRecipSqPt k))) = k + 1 :=
      nonBaseCount_replicate_ne (unitRecipSqPt_ne_base k) (k + 1)
    have hval : inclSym unitIccBase (k + 1) (Sym.replicate (k + 1) (unitRecipSqPt k)) =
        inclSym unitIccBase n s := congrArg InfiniteSymProd.val hk
    rw [← hval, hcnt_k] at hcnt
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨k, by omega, hk.symm⟩
  have ht1 : T1Space (Sym (Set.Icc (0 : ℝ) 1) n) :=
    (symMetricSpaceHomeomorph (Set.Icc (0 : ℝ) 1) n).t1Space
  exact hfin.isClosed

/-- In the matching-metric topology $\mathbb{N}[[0, 1]]$, $K''$ is NOT closed because
$d_{\mathbb{N}[[0,1]]}((k+1)\cdot[1/(k+1)^2], [0]) = \frac{1}{k+1} \to 0$ while $[0] \notin K''$. -/
theorem not_isClosed_multisetSpace_unitRecipSquareMultiSet :
    ¬ IsClosed {u : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase |
      (⟨u.val⟩ : InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) ∈ unitRecipSquareMultiSet} := by
  intro hclosed
  have h0mem : (0 : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase) ∈
      {u : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase |
        (⟨u.val⟩ : InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) ∈
          unitRecipSquareMultiSet} := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let u_k : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase :=
      MultisetSpace.ofSym unitIccBase (k + 1) (Sym.replicate (k + 1) (unitRecipSqPt k))
    refine ⟨u_k, ⟨k, rfl⟩, ?_⟩
    have hrep : Sym.replicate (k + 1) (unitRecipSqPt k) =
        Sym.ofFn (fun _ : Fin (k + 1) ↦ unitRecipSqPt k) :=
      PaperLib.Sym.replicate_eq_ofFn _ _
    change dist (0 : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase) u_k < ε
    rw [dist_comm]
    rw [show u_k = MultisetSpace.ofSym unitIccBase (k + 1)
      (Sym.ofFn (fun _ : Fin (k + 1) ↦ unitRecipSqPt k)) by simp [u_k, hrep]]
    rw [MultisetSpace.dist_ofSym_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Subtype.dist_eq, Real.dist_eq, unitRecipSqPt, unitIccBase, sub_zero]
    have habs : |(1 : ℝ) / (((k : ℝ) + 1) ^ 2)| = 1 / (((k : ℝ) + 1) ^ 2) :=
      abs_of_pos (by positivity)
    rw [habs]
    have hsimp : ((k + 1 : ℕ) : ℝ) * (1 / (((k : ℝ) + 1) ^ 2)) = 1 / ((k : ℝ) + 1) := by
      push_cast
      have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hsimp, div_lt_iff₀ (by positivity)]
    have h1lt : 1 < ε * (k : ℝ) := (div_lt_iff₀' hε).mp hk
    nlinarith
  rcases h0mem with ⟨k, hk⟩
  have hval : inclSym unitIccBase (k + 1) (Sym.replicate (k + 1) (unitRecipSqPt k)) = 0 :=
    congrArg InfiniteSymProd.val hk
  have hcnt := congrArg nonBaseCount hval
  rw [nonBaseCount_replicate_ne (unitRecipSqPt_ne_base k) (k + 1), nonBaseCount_zero] at hcnt
  omega

/-- For $X = [0, 1]$ and $e = 0$, the metric topology on $\mathbb{N}[[0, 1]]$ is strictly coarser
than the direct-limit topology on $\mathrm{SP}([0, 1])$. -/
theorem multisetTopology_ne_infiniteSymProdTopology_unitIcc :
    (multisetMetricSpace (Set.Icc (0 : ℝ) 1) unitIccBase).toUniformSpace.toTopologicalSpace ≠
      infiniteSymProdTopology (Set.Icc (0 : ℝ) 1) unitIccBase := by
  intro heq
  apply not_isClosed_multisetSpace_unitRecipSquareMultiSet
  obtain ⟨V, hV_open, hV_eq⟩ :=
    (isOpen_induced_iff (t := infiniteSymProdTopology (Set.Icc (0 : ℝ) 1) unitIccBase)).mp
      isClosed_infiniteSymProd_unitRecipSquareMultiSet.isOpen_compl
  rw [← heq] at hV_open
  have hcompl_eq : {u : MultisetSpace (Set.Icc (0 : ℝ) 1) unitIccBase |
      (⟨u.val⟩ : InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) ∈
        unitRecipSquareMultiSet}ᶜ = MultisetSpace.val ⁻¹' V := by
    ext u
    let x0 : InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase := ⟨u.val⟩
    have h0 : x0 ∈ InfiniteSymProd.val ⁻¹' V ↔ x0 ∈ unitRecipSquareMultiSetᶜ :=
      Set.ext_iff.mp hV_eq x0
    simpa only [x0, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage] using h0.symm
  rw [← isOpen_compl_iff, hcompl_eq]
  exact isOpen_preimage_val_multisetSpace hV_open

/-- Diagonalization across all degrees `k ≥ 1` shows that $\mathrm{SP}([0, 1])$ is not
first-countable at the basepoint `[0]` (Example 3.10). -/
theorem not_firstCountableTopology_infiniteSymProd_unitIcc :
    ¬ FirstCountableTopology (InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) := by
  intro hfc
  obtain ⟨B, hB⟩ := (𝓝 (InfiniteSymProd.basepoint :
    InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase)).exists_antitone_basis
  let φ : (k : ℕ) → Set.Icc (0 : ℝ) 1 → InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase :=
    fun k x ↦ InfiniteSymProd.ofSym unitIccBase (k + 1) (Sym.replicate (k + 1) x)
  have hφ_cont : ∀ k : ℕ, Continuous (φ k) := fun k ↦
    (InfiniteSymProd.continuous_ofSym unitIccBase (k + 1)).comp
      (PaperLib.Sym.continuous_replicate (n := k + 1))
  have hφ_zero : ∀ k : ℕ, φ k unitIccBase = InfiniteSymProd.basepoint := fun k ↦
    InfiniteSymProd.ofSym_replicate_base unitIccBase (k + 1)
  have hex_pt : ∀ k : ℕ, ∃ x : Set.Icc (0 : ℝ) 1, x ≠ unitIccBase ∧ φ k x ∈ B k := by
    intro k
    have hBk : B k ∈ 𝓝 (φ k unitIccBase) := by
      rw [hφ_zero k]
      exact hB.toHasBasis.mem_of_mem trivial
    obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp ((hφ_cont k).continuousAt hBk)
    let δ : ℝ := min (1 / 2) (r / 2)
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let x : Set.Icc (0 : ℝ) 1 := ⟨δ, ⟨hδpos.le, hδle⟩⟩
    have hx_ne : x ≠ unitIccBase := fun h ↦ by
      have : δ = 0 := congrArg Subtype.val h
      linarith
    have hx_ball : x ∈ Metric.ball unitIccBase r := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, unitIccBase, sub_zero, abs_of_pos hδpos]
      exact (min_le_right _ _).trans_lt (by linarith)
    exact ⟨x, hx_ne, hrsub hx_ball⟩
  choose x hx_ne hx_mem using hex_pt
  let S : Set (InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) := Set.range fun k : ℕ ↦ φ k (x k)
  have hS_closed : IsClosed S := by
    rw [InfiniteSymProd.isClosed_iff]
    intro n
    have hfin : (InfiniteSymProd.ofSym unitIccBase n ⁻¹' S).Finite := by
      refine Set.Finite.subset ((Finset.range n).finite_toSet.biUnion fun k _ ↦
        (Set.finite_singleton (φ k (x k))).preimage
          (InfiniteSymProd.ofSym_injective unitIccBase n).injOn) ?_
      rintro s ⟨k, hk⟩
      have hcnt : nonBaseCount (inclSym unitIccBase n s) ≤ n :=
        mem_range_inclSym_iff.mp ⟨s, rfl⟩
      have hcnt_k : nonBaseCount (inclSym unitIccBase (k + 1)
          (Sym.replicate (k + 1) (x k))) = k + 1 :=
        nonBaseCount_replicate_ne (hx_ne k) (k + 1)
      have hval : inclSym unitIccBase (k + 1) (Sym.replicate (k + 1) (x k)) =
          inclSym unitIccBase n s := congrArg InfiniteSymProd.val hk
      rw [← hval, hcnt_k] at hcnt
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨k, by omega, hk.symm⟩
    have ht1 : T1Space (Sym (Set.Icc (0 : ℝ) 1) n) :=
      (symMetricSpaceHomeomorph (Set.Icc (0 : ℝ) 1) n).t1Space
    exact hfin.isClosed
  have h0_not_S : (InfiniteSymProd.basepoint :
      InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) ∉ S := by
    rintro ⟨k, hk⟩
    have hval : inclSym unitIccBase (k + 1) (Sym.replicate (k + 1) (x k)) = 0 :=
      congrArg InfiniteSymProd.val hk
    have hcnt := congrArg nonBaseCount hval
    rw [nonBaseCount_replicate_ne (hx_ne k) (k + 1), nonBaseCount_zero] at hcnt
    omega
  obtain ⟨k, -, hk_sub⟩ := hB.toHasBasis.mem_iff.mp (hS_closed.isOpen_compl.mem_nhds h0_not_S)
  exact hk_sub (hx_mem k) ⟨k, rfl⟩

/-- $\mathrm{SP}([0, 1])$ with the direct-limit topology is not metrizable (Example 3.10). -/
theorem not_metrizableSpace_infiniteSymProd_unitIcc :
    ¬ TopologicalSpace.MetrizableSpace (InfiniteSymProd (Set.Icc (0 : ℝ) 1) unitIccBase) :=
  fun hmet ↦ by
    have hpseudo := hmet.toPseudoMetrizableSpace
    exact not_firstCountableTopology_infiniteSymProd_unitIcc inferInstance

end UnitIntervalCounterexample

end Papers.arxiv_2510_10080
