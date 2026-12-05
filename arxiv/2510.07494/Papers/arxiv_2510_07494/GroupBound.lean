module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Murff and Xerxes D. Arsiwalla,
"Upper Bounds on the Chromatic Index of Linear Hypergraphs", arXiv:2510.07494 (v1),
https://arxiv.org/abs/2510.07494v1. Original paper copyright (c) 2025 Thomas Murff and
Xerxes D. Arsiwalla, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Power-Set Isometries, Color-Preserving Automorphisms, and the Burnside Chromatic Index Bound

This module formalizes the Boolean-function hypergraph encoding, the power-set Boolean algebra and
symmetric-difference metric space, the Hamming-space isometry bridge, permutation-induced power-set
isometries, the hypergraph automorphism and color-preserving subgroups, and the Burnside orbit bound
on the chromatic index from Sections 2 and 3 of Thomas Murff and Xerxes D. Arsiwalla,
*Upper Bounds on the Chromatic Index of Linear Hypergraphs* (`arXiv:2510.07494v1`).

All declarations in this module live in `namespace Papers.arxiv_2510_07494`.

## Main declarations

- **Boolean-valued hypergraph encoding**:
  - `edgeBoolFun`, `preimage_edgeBoolFun_true`, `preimage_edgeBoolFun_false`: indicator map
    $f : \mathcal{P}(V) \to \mathrm{Bool}$ of `E(H)` and preimage identifications
    $f^{-1}(\mathbf{1}) = E(H)$, $f^{-1}(\mathbf{0}) = E(H)^c$.
  - `ofBoolFun`, `exists_eq_true_iff_ofBoolFun_edgeSet_nonempty`, `edgeBoolFun_ofBoolFun_apply`,
    `ofBoolFun_edgeBoolFun`: hypergraph associated to a Boolean function on `V → Bool`,
    satisfiability correspondence, and round-trip identities.
- **Power-set Boolean algebra, symmetric-difference metric, and Hamming bridge**:
  - `PowersetMetric`, `PowersetMetric.toPowersetMetric`, `PowersetMetric.ofPowersetMetric`,
    `PowersetMetric.dist_eq_ncard_symmDiff`: type synonym for `Set V` carrying its Boolean algebra
    structure and, on finite vertex types, the symmetric-difference metric
    $d(A, B) = |A \,\Delta\, B|$.
  - `powersetMetricOrderIsoBoolFun`, `powersetMetricIsometryEquivHamming`, `PowersetIsoGroup`:
    Boolean-algebra order isomorphism $\mathcal{P}(V) \simeq_{\mathrm{ord}} (V \to \mathrm{Bool})$,
    isometric equivalence
    $\mathcal{P}(V) \simeq_{\mathrm{iso}} \mathrm{Hamming}(V \to \mathrm{Bool})$,
    and the power-set isometry group $\mathbf{Iso}(\mathcal{P}(V))$.
- **Permutation-induced isometries and automorphism subgroups**:
  - `permToPowersetIso`, `ofPowersetMetric_permToPowersetIso_apply`,
    `permToPowersetIso_injective`: injective group homomorphism
    $\mathrm{Sym}(V) \hookrightarrow \mathbf{Iso}(\mathcal{P}(V))$ sending $\pi$ to subset image.
  - `boolPreservingSubgroup`, `powersetAutSubgroup`, `powersetAutSubgroupMulEquivPerm`: subgroup
    $\mathbf{H}$ of indicator-preserving isometries, hypergraph automorphism subgroup
    $(\mathrm{Sym}(V))' \cap \mathbf{H}$ with its canonical `MulAction` on `E(H)`, and
    multiplicative equivalence with edge-preserving vertex permutations.
- **Minimal proper colorings, color-preserving subgroup, and Burnside bound**:
  - `IsMinimalProperEdgeColoring`, `exists_isMinimalProperEdgeColoring`: proper surjective
    hyperedge colorings achieving `H.chromaticIndex` colors, and existence for finite-edge
    hypergraphs.
  - `colorPreservingSubgroup`, `colorPreservingIsoSubgroup`, `colorPreservingSubgroupMulEquivPerm`:
    color-preserving automorphism subgroup $\mathbf{T}$ and its permutation equivalence and
    fixed-point criterion.
  - `chromaticIndex_le_burnside_of_isProperEdgeColoring`, `chromaticIndex_le_burnside`,
    `burnside_finsum_eq_sum`, `exists_linear_uniform_nontrivial_colorPreservingSubgroup`: Burnside
    upper bound $q(V, E) \le \frac{1}{|\mathbf{T}|} \sum_{t \in \mathbf{T}} |E(H)^t|$ for
    arbitrary and minimal proper hyperedge colorings, together with a nontrivial linear
    `2`-uniform benchmark.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{thm: Burnside}`, lines 93--97) and Section 3 (lines 253--263):
  `chromaticIndex_le_burnside`, `chromaticIndex_le_burnside_of_isProperEdgeColoring`,
  `burnside_finsum_eq_sum`.
- Section 2 (lines 140--224): `edgeBoolFun`, `ofBoolFun`, `PowersetMetric`,
  `powersetMetricOrderIsoBoolFun`, `powersetMetricIsometryEquivHamming`, `PowersetIsoGroup`,
  `permToPowersetIso`, `permToPowersetIso_injective`, `boolPreservingSubgroup`,
  `powersetAutSubgroup`, `powersetAutSubgroupMulEquivPerm`.
- Section 3 (lines 226--252): `IsMinimalProperEdgeColoring`, `exists_isMinimalProperEdgeColoring`,
  `colorPreservingSubgroup`, `colorPreservingIsoSubgroup`, `colorPreservingSubgroupMulEquivPerm`.

## Formalization Notes

Formalization notes:
1. In Section 2 (line 205) and Section 3 (lines 239--240), the set-builder notation writes
   $\{\forall \phi \in G \mid: \dots\}$ for the subgroup carrier $\{\phi \in G \mid \dots\}$; the
   carrier membership equivalences `mem_boolPreservingSubgroup_iff` and
   `mem_colorPreservingSubgroup_iff` formalize the intended subgroup predicates while retaining
   both the forward and inverse invariance clauses verbatim.
2. Although Section 3 introduces the group-theoretic bound in the context of a linear hypergraph
   with a minimal proper coloring, the orbit-partition and Burnside argument requires neither
   linearity, looplessness, nor minimality (as noted qualitatively in the closing paragraph of
   Section 3, line 263). Both the general proper-coloring theorem
   `chromaticIndex_le_burnside_of_isProperEdgeColoring` and the minimal proper-coloring
   specialization `chromaticIndex_le_burnside` are formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2510_07494

open scoped Finset Hypergraph
open Hypergraph

/-! ### 1. Boolean-Valued Hypergraph Encoding -/

section BoolEncoding

variable {V : Type*}

/-- Boolean indicator function of the hyperedge set `E(H)` on `Set V`, evaluating to `true` on
hyperedges `s ∈ E(H)` and `false` otherwise. -/
noncomputable def edgeBoolFun (H : Hypergraph V) (s : Set V) : Bool :=
  @decide (s ∈ E(H)) (Classical.propDecidable _)

/-- Definitional unfolding of `edgeBoolFun`. -/
lemma edgeBoolFun_def (H : Hypergraph V) (s : Set V) :
    edgeBoolFun H s = @decide (s ∈ E(H)) (Classical.propDecidable _) := rfl

@[simp, grind =] theorem edgeBoolFun_eq_true_iff {H : Hypergraph V} {s : Set V} :
    edgeBoolFun H s = true ↔ s ∈ E(H) :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =] theorem edgeBoolFun_eq_false_iff {H : Hypergraph V} {s : Set V} :
    edgeBoolFun H s = false ↔ s ∉ E(H) :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- Two subsets have equal `edgeBoolFun` values iff membership in the hyperedge sets is
equivalent. -/
theorem edgeBoolFun_eq_iff {W : Type*} {H₁ : Hypergraph V} {H₂ : Hypergraph W}
    {s₁ : Set V} {s₂ : Set W} :
    edgeBoolFun H₁ s₁ = edgeBoolFun H₂ s₂ ↔ (s₁ ∈ E(H₁) ↔ s₂ ∈ E(H₂)) := by
  rw [Bool.eq_iff_iff, edgeBoolFun_eq_true_iff, edgeBoolFun_eq_true_iff]

@[simp] theorem preimage_edgeBoolFun_true (H : Hypergraph V) :
    edgeBoolFun H ⁻¹' {true} = E(H) := by ext s; simp

@[simp] theorem preimage_edgeBoolFun_false (H : Hypergraph V) :
    edgeBoolFun H ⁻¹' {false} = E(H)ᶜ := by ext s; simp

/-- A hypergraph `H` has at least one hyperedge iff its Boolean indicator `edgeBoolFun H` is
satisfiable on `Set V`. -/
theorem edgeSet_nonempty_iff_exists_edgeBoolFun_eq_true (H : Hypergraph V) :
    E(H).Nonempty ↔ ∃ s : Set V, edgeBoolFun H s = true := by simp [Set.Nonempty]

/-- The spanning hypergraph on `V` associated to a Boolean function `g : (V → Bool) → Bool`, whose
hyperedges are the subsets `{v | x v = true}` of satisfying assignments `g x = true`. -/
noncomputable def ofBoolFun (g : (V → Bool) → Bool) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {s : Set V | ∃ x : V → Bool, g x = true ∧ {v | x v = true} = s}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `ofBoolFun`. -/
lemma ofBoolFun_def (g : (V → Bool) → Bool) :
    ofBoolFun g = ⟨Set.univ, {s : Set V | ∃ x : V → Bool, g x = true ∧ {v | x v = true} = s},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem ofBoolFun_vertexSet (g : (V → Bool) → Bool) : V(ofBoolFun g) = Set.univ := rfl

@[simp] theorem ofBoolFun_edgeSet (g : (V → Bool) → Bool) :
    E(ofBoolFun g) = {s : Set V | ∃ x : V → Bool, g x = true ∧ {v | x v = true} = s} := rfl

@[grind =] theorem mem_ofBoolFun_edgeSet_iff {g : (V → Bool) → Bool} {s : Set V} :
    s ∈ E(ofBoolFun g) ↔ ∃ x : V → Bool, g x = true ∧ {v | x v = true} = s := Iff.rfl

/-- A Boolean function `g : (V → Bool) → Bool` is satisfiable iff the hyperedge set of
`ofBoolFun g` is nonempty. -/
theorem exists_eq_true_iff_ofBoolFun_edgeSet_nonempty (g : (V → Bool) → Bool) :
    (∃ x : V → Bool, g x = true) ↔ E(ofBoolFun g).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨{v | x v = true}, x, hx, rfl⟩, fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩⟩

@[simp] theorem edgeBoolFun_ofBoolFun_apply (g : (V → Bool) → Bool) (x : V → Bool) :
    edgeBoolFun (ofBoolFun g) {v | x v = true} = g x := by
  rw [Bool.eq_iff_iff, edgeBoolFun_eq_true_iff, mem_ofBoolFun_edgeSet_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hyx : y = x := funext fun v ↦ Bool.eq_iff_iff.mpr (Set.ext_iff.mp hxy v)
  exact hyx ▸ hy

/-- Reconstructing a hypergraph from its Boolean indicator function recovers `H` whenever
`V(H) = Set.univ`. -/
theorem ofBoolFun_edgeBoolFun {H : Hypergraph V} (hV : V(H) = Set.univ) :
    ofBoolFun (fun x ↦ edgeBoolFun H {v | x v = true}) = H := by
  apply Hypergraph.ext
  · simp [hV]
  · ext s
    simp only [ofBoolFun_edgeSet, Set.mem_ofPred_eq, edgeBoolFun_eq_true_iff]
    refine ⟨fun ⟨_, hx, hxs⟩ ↦ hxs ▸ hx, fun hs ↦ ?_⟩
    have hset : {u : V | @decide (u ∈ s) (Classical.propDecidable _) = true} = s :=
      Set.ext fun _ ↦ @decide_eq_true_iff _ (Classical.propDecidable _)
    exact ⟨fun u ↦ @decide (u ∈ s) (Classical.propDecidable _), hset.symm ▸ hs, hset⟩

end BoolEncoding

/-! ### 2. Power-Set Boolean Algebra, Symmetric-Difference Metric, and Hamming Bridge -/

/-- Type synonym for the power set `Set V`, equipped with its Boolean algebra structure and, when
`V` is a `Fintype`, the symmetric-difference metric `dist A B = (symmDiff A B).ncard`. -/
def PowersetMetric (V : Type*) : Type _ := Set V

namespace PowersetMetric

section Algebra

variable {V : Type*}

/-- Identity equivalence from `Set V` to `PowersetMetric V`. -/
@[match_pattern] def toPowersetMetric : Set V ≃ PowersetMetric V := Equiv.refl _

/-- Identity equivalence from `PowersetMetric V` to `Set V`. -/
@[match_pattern] def ofPowersetMetric : PowersetMetric V ≃ Set V := Equiv.refl _

@[simp] theorem toPowersetMetric_symm_eq : (@toPowersetMetric V).symm = ofPowersetMetric := rfl
@[simp] theorem ofPowersetMetric_symm_eq : (@ofPowersetMetric V).symm = toPowersetMetric := rfl
@[simp, grind =] theorem toPowersetMetric_ofPowersetMetric (s : PowersetMetric V) :
    toPowersetMetric (ofPowersetMetric s) = s := rfl
@[simp, grind =] theorem ofPowersetMetric_toPowersetMetric (s : Set V) :
    ofPowersetMetric (toPowersetMetric s) = s := rfl
theorem toPowersetMetric_inj {s t : Set V} :
    toPowersetMetric s = toPowersetMetric t ↔ s = t := Iff.rfl
theorem ofPowersetMetric_inj {s t : PowersetMetric V} :
    ofPowersetMetric s = ofPowersetMetric t ↔ s = t := Iff.rfl

@[ext] theorem ext {s t : PowersetMetric V}
    (h : ∀ v : V, v ∈ ofPowersetMetric s ↔ v ∈ ofPowersetMetric t) : s = t := Set.ext h

/-- `PowersetMetric V` is inhabited by the empty subset. -/
instance : Inhabited (PowersetMetric V) := inferInstanceAs (Inhabited (Set V))

/-- Boolean algebra structure on `PowersetMetric V` transferred from `Set V`. -/
instance : BooleanAlgebra (PowersetMetric V) := inferInstanceAs (BooleanAlgebra (Set V))

/-- Finiteness of `PowersetMetric V` when `V` is finite. -/
instance [Finite V] : Finite (PowersetMetric V) := inferInstanceAs (Finite (Set V))

@[simp] theorem toPowersetMetric_bot : toPowersetMetric (∅ : Set V) = ⊥ := rfl
@[simp] theorem ofPowersetMetric_bot : ofPowersetMetric (⊥ : PowersetMetric V) = ∅ := rfl
@[simp] theorem toPowersetMetric_top : toPowersetMetric (Set.univ : Set V) = ⊤ := rfl
@[simp] theorem ofPowersetMetric_top : ofPowersetMetric (⊤ : PowersetMetric V) = Set.univ := rfl
@[simp] theorem toPowersetMetric_inf (s t : Set V) :
    toPowersetMetric (s ∩ t) = toPowersetMetric s ⊓ toPowersetMetric t := rfl
@[simp] theorem ofPowersetMetric_inf (s t : PowersetMetric V) :
    ofPowersetMetric (s ⊓ t) = ofPowersetMetric s ∩ ofPowersetMetric t := rfl
@[simp] theorem toPowersetMetric_sup (s t : Set V) :
    toPowersetMetric (s ∪ t) = toPowersetMetric s ⊔ toPowersetMetric t := rfl
@[simp] theorem ofPowersetMetric_sup (s t : PowersetMetric V) :
    ofPowersetMetric (s ⊔ t) = ofPowersetMetric s ∪ ofPowersetMetric t := rfl
@[simp] theorem toPowersetMetric_compl (s : Set V) :
    toPowersetMetric (sᶜ) = (toPowersetMetric s)ᶜ := rfl
@[simp] theorem ofPowersetMetric_compl (s : PowersetMetric V) :
    ofPowersetMetric (sᶜ) = (ofPowersetMetric s)ᶜ := rfl
@[simp] theorem toPowersetMetric_sdiff (s t : Set V) :
    toPowersetMetric (s \ t) = toPowersetMetric s \ toPowersetMetric t := rfl
@[simp] theorem ofPowersetMetric_sdiff (s t : PowersetMetric V) :
    ofPowersetMetric (s \ t) = ofPowersetMetric s \ ofPowersetMetric t := rfl
@[simp] theorem toPowersetMetric_symmDiff (s t : Set V) :
    toPowersetMetric (symmDiff s t) = symmDiff (toPowersetMetric s) (toPowersetMetric t) := rfl
@[simp] theorem ofPowersetMetric_symmDiff (s t : PowersetMetric V) :
    ofPowersetMetric (symmDiff s t) = symmDiff (ofPowersetMetric s) (ofPowersetMetric t) := rfl
@[simp] theorem ofPowersetMetric_subset_iff {s t : PowersetMetric V} :
    ofPowersetMetric s ⊆ ofPowersetMetric t ↔ s ≤ t := Iff.rfl
@[simp] theorem toPowersetMetric_le_iff {s t : Set V} :
    toPowersetMetric s ≤ toPowersetMetric t ↔ s ⊆ t := Iff.rfl

end Algebra

section Dist

variable {V : Type*}

/-- Symmetric-difference distance `dist A B = ((symmDiff A B).ncard : ℝ)` on `PowersetMetric V`. -/
noncomputable instance : Dist (PowersetMetric V) where
  dist A B := ((symmDiff (ofPowersetMetric A) (ofPowersetMetric B)).ncard : ℝ)

/-- The metric distance on `PowersetMetric V` is the natural cardinality of the symmetric
difference. -/
@[simp] theorem dist_eq_ncard_symmDiff (A B : PowersetMetric V) :
    dist A B = ((symmDiff (ofPowersetMetric A) (ofPowersetMetric B)).ncard : ℝ) := rfl

end Dist

section Metric

variable {V : Type*} [Fintype V]

/-- Pseudo-metric space structure on `PowersetMetric V` with discrete uniformity and bornology. -/
noncomputable instance : PseudoMetricSpace (PowersetMetric V) where
  dist_self A := by simp
  dist_comm A B := by simp [symmDiff_comm]
  dist_triangle A B C := by
    simp only [dist_eq_ncard_symmDiff]
    exact_mod_cast
      (Set.ncard_le_ncard (symmDiff_triangle (ofPowersetMetric A) (ofPowersetMetric B)
        (ofPowersetMetric C)) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  toUniformSpace := ⊥
  uniformity_dist := uniformity_dist_of_mem_uniformity _ _ fun s ↦ by
    constructor
    · refine fun hs ↦ ⟨1, zero_lt_one, fun {A B} hab ↦ hs ?_⟩
      simp only [dist_eq_ncard_symmDiff] at hab
      have hnc : (symmDiff (ofPowersetMetric A) (ofPowersetMetric B)).ncard < 1 := by
        exact_mod_cast hab
      have hemp : symmDiff (ofPowersetMetric A) (ofPowersetMetric B) = ∅ :=
        (Set.ncard_eq_zero (s := symmDiff (ofPowersetMetric A) (ofPowersetMetric B))).mp
          (Nat.lt_one_iff.mp hnc)
      have hAB : A = B := ofPowersetMetric_inj.mp (symmDiff_eq_bot.mp hemp)
      subst hAB; exact rfl
    · rintro ⟨ε, hε, hs⟩ ⟨A, B⟩ (rfl : A = B)
      exact hs (by simpa using hε)
  toBornology := ⟨⊥, bot_le⟩
  cobounded_sets := by
    ext s
    refine iff_of_true (Filter.mem_sets.mpr Filter.mem_bot) ⟨Fintype.card V, fun A _ B _ ↦ ?_⟩
    simp only [dist_eq_ncard_symmDiff]
    have hle : (symmDiff (ofPowersetMetric A) (ofPowersetMetric B)).ncard ≤ Fintype.card V := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ (symmDiff (ofPowersetMetric A) (ofPowersetMetric B)))
    exact_mod_cast hle

/-- Discrete topology on `PowersetMetric V`. -/
instance : DiscreteTopology (PowersetMetric V) := ⟨rfl⟩

/-- Metric space structure on `PowersetMetric V` induced by symmetric-difference cardinality. -/
noncomputable instance : MetricSpace (PowersetMetric V) := .ofT0PseudoMetricSpace _

end Metric

end PowersetMetric

section HammingBridge

open PowersetMetric

variable {V : Type*}

/-- Boolean-algebra order isomorphism between `PowersetMetric V` and Boolean tuples `V → Bool`,
identifying each subset with its characteristic function. -/
noncomputable def powersetMetricOrderIsoBoolFun : PowersetMetric V ≃o (V → Bool) where
  toFun s v := @decide (v ∈ ofPowersetMetric s) (Classical.propDecidable _)
  invFun x := toPowersetMetric {v : V | x v = true}
  left_inv s := Set.ext fun v ↦ @decide_eq_true_iff (v ∈ ofPowersetMetric s)
    (Classical.propDecidable _)
  right_inv x := by
    funext v
    cases hx : x v
    · exact (@decide_eq_false_iff_not (v ∈ ofPowersetMetric (toPowersetMetric {u | x u = true}))
        (Classical.propDecidable _)).mpr (by simp [hx])
    · exact (@decide_eq_true_iff (v ∈ ofPowersetMetric (toPowersetMetric {u | x u = true}))
        (Classical.propDecidable _)).mpr (by simp [hx])
  map_rel_iff' {s t} := by
    change (∀ v : V, @decide (v ∈ ofPowersetMetric s) (Classical.propDecidable _) ≤
        @decide (v ∈ ofPowersetMetric t) (Classical.propDecidable _)) ↔ s ≤ t
    rw [← ofPowersetMetric_subset_iff, Set.subset_def]
    refine forall_congr' fun v ↦ ?_
    rw [Bool.le_iff_imp, @decide_eq_true_iff _ (Classical.propDecidable _),
      @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- Definitional evaluation of `powersetMetricOrderIsoBoolFun`. -/
lemma powersetMetricOrderIsoBoolFun_apply (s : PowersetMetric V) (v : V) :
    powersetMetricOrderIsoBoolFun s v =
      @decide (v ∈ ofPowersetMetric s) (Classical.propDecidable _) := rfl

@[simp, grind =] theorem powersetMetricOrderIsoBoolFun_apply_eq_true_iff (s : PowersetMetric V)
    (v : V) : powersetMetricOrderIsoBoolFun s v = true ↔ v ∈ ofPowersetMetric s :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp, grind =] theorem powersetMetricOrderIsoBoolFun_apply_eq_false_iff (s : PowersetMetric V)
    (v : V) : powersetMetricOrderIsoBoolFun s v = false ↔ v ∉ ofPowersetMetric s :=
  @decide_eq_false_iff_not _ (Classical.propDecidable _)

@[simp] theorem ofPowersetMetric_powersetMetricOrderIsoBoolFun_symm_apply (x : V → Bool) :
    ofPowersetMetric (powersetMetricOrderIsoBoolFun.symm x) = {v : V | x v = true} := rfl

/-- Metric isometry equivalence between `PowersetMetric V` and the Boolean Hamming cube
`Hamming (fun _ : V ↦ Bool)` on a finite vertex type `V`. -/
noncomputable def powersetMetricIsometryEquivHamming [Fintype V] :
    PowersetMetric V ≃ᵢ Hamming (fun _ : V ↦ Bool) where
  toEquiv := powersetMetricOrderIsoBoolFun.toEquiv.trans Hamming.toHamming
  isometry_toFun := Isometry.of_dist_eq fun A B ↦ by
    change (((Finset.univ.filter fun v : V ↦
        powersetMetricOrderIsoBoolFun A v ≠ powersetMetricOrderIsoBoolFun B v).card : ℕ) : ℝ) =
      ((symmDiff (ofPowersetMetric A) (ofPowersetMetric B)).ncard : ℝ)
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext v
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_symmDiff, ← powersetMetricOrderIsoBoolFun_apply_eq_true_iff]
    cases powersetMetricOrderIsoBoolFun A v <;> cases powersetMetricOrderIsoBoolFun B v <;> decide

/-- Definitional underlying equivalence of `powersetMetricIsometryEquivHamming`. -/
lemma powersetMetricIsometryEquivHamming_toEquiv [Fintype V] :
    (powersetMetricIsometryEquivHamming (V := V)).toEquiv =
      powersetMetricOrderIsoBoolFun.toEquiv.trans Hamming.toHamming := rfl

@[simp] theorem ofHamming_powersetMetricIsometryEquivHamming_apply [Fintype V]
    (s : PowersetMetric V) :
    Hamming.ofHamming (powersetMetricIsometryEquivHamming s) = powersetMetricOrderIsoBoolFun s :=
  rfl

@[simp] theorem ofPowersetMetric_powersetMetricIsometryEquivHamming_symm_apply [Fintype V]
    (x : Hamming (fun _ : V ↦ Bool)) :
    ofPowersetMetric (powersetMetricIsometryEquivHamming.symm x) =
      {v : V | Hamming.ofHamming x v = true} := rfl

/-- The group $\mathbf{Iso}(\mathcal{P}(V))$ of bijective metric self-isometries of the power-set
metric space `PowersetMetric V`. -/
abbrev PowersetIsoGroup (V : Type*) [Fintype V] := PowersetMetric V ≃ᵢ PowersetMetric V

/-- On a finite vertex type `V`, the isometry group `PowersetMetric V ≃ᵢ PowersetMetric V` is
finite. -/
instance instFinitePowersetIsoGroup [Fintype V] :
    Finite (PowersetMetric V ≃ᵢ PowersetMetric V) :=
  Finite.of_injective IsometryEquiv.toEquiv IsometryEquiv.toEquiv_injective

end HammingBridge

/-! ### 3. Induced Isometries from Vertex Permutations -/

section PermInducedIsometries

open PowersetMetric

variable {V : Type*} [Fintype V]

/-- Group homomorphism $\mathrm{Sym}(V) \to \mathbf{Iso}(\mathcal{P}(V))$ sending each vertex
permutation `π : Equiv.Perm V` to the induced subset-image self-isometry
`s ↦ toPowersetMetric (π '' ofPowersetMetric s)`. -/
noncomputable def permToPowersetIso : Equiv.Perm V →* (PowersetMetric V ≃ᵢ PowersetMetric V) where
  toFun π :=
    { toFun := fun s ↦ toPowersetMetric (π '' ofPowersetMetric s)
      invFun := fun s ↦ toPowersetMetric (π.symm '' ofPowersetMetric s)
      left_inv := fun s ↦ ofPowersetMetric_inj.mp (by simp [Set.image_image])
      right_inv := fun s ↦ ofPowersetMetric_inj.mp (by simp [Set.image_image])
      isometry_toFun := Isometry.of_dist_eq fun A B ↦ by
        simp only [dist_eq_ncard_symmDiff, ofPowersetMetric_toPowersetMetric]
        have hsymm : symmDiff (π '' ofPowersetMetric A) (π '' ofPowersetMetric B) =
            π '' symmDiff (ofPowersetMetric A) (ofPowersetMetric B) := by
          rw [symmDiff_def, symmDiff_def, Set.image_union, Set.image_sdiff π.injective,
            Set.image_sdiff π.injective]
        rw [hsymm, Set.ncard_image_of_injective _ π.injective] }
  map_one' := by ext s v; simp
  map_mul' π₁ π₂ := by ext s v; simp [Set.image_image]

/-- Evaluation of `permToPowersetIso` in `PowersetMetric V`. -/
lemma permToPowersetIso_apply (π : Equiv.Perm V) (s : PowersetMetric V) :
    permToPowersetIso π s = toPowersetMetric (π '' ofPowersetMetric s) := rfl

@[simp, grind =] theorem ofPowersetMetric_permToPowersetIso_apply (π : Equiv.Perm V)
    (s : PowersetMetric V) :
    ofPowersetMetric (permToPowersetIso π s) = π '' ofPowersetMetric s := rfl

@[simp] theorem ofPowersetMetric_permToPowersetIso_symm_apply (π : Equiv.Perm V)
    (s : PowersetMetric V) :
    ofPowersetMetric ((permToPowersetIso π).symm s) = π.symm '' ofPowersetMetric s := rfl

/-- The group homomorphism
`permToPowersetIso : Equiv.Perm V →* (PowersetMetric V ≃ᵢ PowersetMetric V)` is injective. -/
theorem permToPowersetIso_injective : Function.Injective (permToPowersetIso (V := V)) := by
  intro π₁ π₂ h
  ext v
  have hv : ofPowersetMetric (permToPowersetIso π₁ (toPowersetMetric {v})) =
      ofPowersetMetric (permToPowersetIso π₂ (toPowersetMetric {v})) :=
    congrArg ofPowersetMetric (DFunLike.congr_fun h (toPowersetMetric {v}))
  simpa using hv

end PermInducedIsometries

/-! ### 4. Boolean-Preserving Subgroup and Hypergraph Automorphism Subgroup -/

section AutomorphismSubgroup

open PowersetMetric

variable {V : Type*} [Fintype V]

/-- The subgroup $\mathbf{H} \le \mathbf{Iso}(\mathcal{P}(V))$ of self-isometries of
`PowersetMetric V` preserving the Boolean hyperedge indicator `edgeBoolFun H` under both forward
and inverse application. -/
noncomputable def boolPreservingSubgroup (H : Hypergraph V) :
    Subgroup (PowersetMetric V ≃ᵢ PowersetMetric V) where
  carrier := {φ | ∀ s : PowersetMetric V,
    edgeBoolFun H (ofPowersetMetric (φ s)) = edgeBoolFun H (ofPowersetMetric s) ∧
      edgeBoolFun H (ofPowersetMetric (φ⁻¹ s)) = edgeBoolFun H (ofPowersetMetric s)}
  one_mem' s := by simp
  mul_mem' {φ₁ φ₂} h₁ h₂ s :=
    ⟨by rw [IsometryEquiv.mul_apply, (h₁ (φ₂ s)).1, (h₂ s).1],
      by rw [mul_inv_rev, IsometryEquiv.mul_apply, (h₂ (φ₁⁻¹ s)).2, (h₁ s).2]⟩
  inv_mem' {φ} h s := by simpa only [inv_inv] using (h s).symm

/-- Definitional carrier of `boolPreservingSubgroup`. -/
lemma boolPreservingSubgroup_def (H : Hypergraph V) :
    (boolPreservingSubgroup H : Set (PowersetMetric V ≃ᵢ PowersetMetric V)) =
      {φ | ∀ s : PowersetMetric V,
        edgeBoolFun H (ofPowersetMetric (φ s)) = edgeBoolFun H (ofPowersetMetric s) ∧
          edgeBoolFun H (ofPowersetMetric (φ⁻¹ s)) = edgeBoolFun H (ofPowersetMetric s)} := rfl

@[simp, grind =] theorem mem_boolPreservingSubgroup_iff {H : Hypergraph V}
    {φ : PowersetMetric V ≃ᵢ PowersetMetric V} :
    φ ∈ boolPreservingSubgroup H ↔
      ∀ s : PowersetMetric V,
        edgeBoolFun H (ofPowersetMetric (φ s)) = edgeBoolFun H (ofPowersetMetric s) ∧
          edgeBoolFun H (ofPowersetMetric (φ⁻¹ s)) = edgeBoolFun H (ofPowersetMetric s) := Iff.rfl

/-- An isometry `φ` belongs to `boolPreservingSubgroup H` iff it maps hyperedges to hyperedges and
non-hyperedges to non-hyperedges. -/
theorem mem_boolPreservingSubgroup_iff_forall_mem_edgeSet {H : Hypergraph V}
    {φ : PowersetMetric V ≃ᵢ PowersetMetric V} :
    φ ∈ boolPreservingSubgroup H ↔
      ∀ s : PowersetMetric V, ofPowersetMetric (φ s) ∈ E(H) ↔ ofPowersetMetric s ∈ E(H) := by
  rw [mem_boolPreservingSubgroup_iff]; simp_rw [edgeBoolFun_eq_iff]
  exact ⟨fun h s ↦ (h s).1, fun h s ↦ ⟨h s, by simpa using (h (φ⁻¹ s)).symm⟩⟩

/-- The hypergraph automorphism subgroup $(\mathrm{Sym}(V))' \cap \mathbf{H}$ inside
`PowersetMetric V ≃ᵢ PowersetMetric V`, consisting of permutation-induced power-set isometries
that preserve `edgeBoolFun H`. -/
noncomputable def powersetAutSubgroup (H : Hypergraph V) :
    Subgroup (PowersetMetric V ≃ᵢ PowersetMetric V) :=
  (permToPowersetIso (V := V)).range ⊓ boolPreservingSubgroup H

/-- Definitional unfolding of `powersetAutSubgroup`. -/
lemma powersetAutSubgroup_def (H : Hypergraph V) :
    powersetAutSubgroup H = (permToPowersetIso (V := V)).range ⊓ boolPreservingSubgroup H := rfl

@[simp, grind =] theorem mem_powersetAutSubgroup_iff {H : Hypergraph V}
    {φ : PowersetMetric V ≃ᵢ PowersetMetric V} :
    φ ∈ powersetAutSubgroup H ↔
      φ ∈ (permToPowersetIso (V := V)).range ∧ φ ∈ boolPreservingSubgroup H := Iff.rfl

/-- `powersetAutSubgroup H` is contained in `boolPreservingSubgroup H`. -/
theorem powersetAutSubgroup_le_boolPreservingSubgroup (H : Hypergraph V) :
    powersetAutSubgroup H ≤ boolPreservingSubgroup H := inf_le_right

/-- Canonical left multiplicative action of `powersetAutSubgroup H` on the hyperedge subtype
`E(H)`. -/
noncomputable instance instMulActionPowersetAutSubgroup (H : Hypergraph V) :
    MulAction (powersetAutSubgroup H) E(H) where
  smul g e :=
    ⟨ofPowersetMetric (g.1 (toPowersetMetric (e : Set V))), by
      have hg := mem_boolPreservingSubgroup_iff_forall_mem_edgeSet.mp g.2.2
        (toPowersetMetric (e : Set V))
      simpa using hg.mpr e.2⟩
  one_smul e := Subtype.ext (by
    change ofPowersetMetric ((1 : powersetAutSubgroup H).1 (toPowersetMetric (e : Set V))) =
      (e : Set V); simp)
  mul_smul g₁ g₂ e := Subtype.ext (by
    change ofPowersetMetric ((g₁ * g₂).1 (toPowersetMetric (e : Set V))) =
      ofPowersetMetric (g₁.1 (toPowersetMetric
        (ofPowersetMetric (g₂.1 (toPowersetMetric (e : Set V)))))); simp [IsometryEquiv.mul_apply])

@[simp, grind =] theorem coe_smul_powersetAutSubgroup {H : Hypergraph V}
    (g : powersetAutSubgroup H) (e : E(H)) :
    ((g • e : E(H)) : Set V) = ofPowersetMetric (g.1 (toPowersetMetric (e : Set V))) := rfl

/-- Group structure on the subtype of vertex permutations preserving membership in `E(H)`. -/
scoped instance instGroupEdgePerm {W : Type*} (H : Hypergraph W) :
    Group {π : Equiv.Perm W // ∀ s : Set W, π '' s ∈ E(H) ↔ s ∈ E(H)} where
  one := ⟨1, fun s ↦ by simp⟩
  mul π₁ π₂ := ⟨π₁.1 * π₂.1, fun s ↦ by rw [Equiv.Perm.coe_mul, Set.image_comp, π₁.2, π₂.2]⟩
  inv π := ⟨π.1⁻¹, fun s ↦ by
    have h := π.2 (π.1.symm '' s)
    rw [Equiv.image_symm_image] at h; rw [Equiv.Perm.inv_def]; exact h.symm⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

@[simp] theorem coe_one_edgePerm {W : Type*} (H : Hypergraph W) :
    ((1 : {π : Equiv.Perm W // ∀ s : Set W, π '' s ∈ E(H) ↔ s ∈ E(H)}).1) = 1 := rfl
@[simp] theorem coe_mul_edgePerm {W : Type*} (H : Hypergraph W)
    (π₁ π₂ : {π : Equiv.Perm W // ∀ s : Set W, π '' s ∈ E(H) ↔ s ∈ E(H)}) :
    (π₁ * π₂).1 = π₁.1 * π₂.1 := rfl
@[simp] theorem coe_inv_edgePerm {W : Type*} (H : Hypergraph W)
    (π : {π : Equiv.Perm W // ∀ s : Set W, π '' s ∈ E(H) ↔ s ∈ E(H)}) : (π⁻¹).1 = π.1⁻¹ := rfl

/-- Group isomorphism between the group of hyperedge-preserving vertex permutations of `V` and the
power-set automorphism subgroup `powersetAutSubgroup H`. -/
noncomputable def powersetAutSubgroupMulEquivPerm (H : Hypergraph V) :
    {π : Equiv.Perm V // ∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)} ≃* powersetAutSubgroup H :=
  MulEquiv.ofBijective
    ({ toFun := fun π ↦
        ⟨permToPowersetIso π.1, ⟨⟨π.1, rfl⟩,
          mem_boolPreservingSubgroup_iff_forall_mem_edgeSet.mpr fun s ↦ by
            simpa using π.2 (ofPowersetMetric s)⟩⟩
       map_one' := Subtype.ext permToPowersetIso.map_one
       map_mul' := fun π₁ π₂ ↦ by
        apply Subtype.ext
        change permToPowersetIso (π₁ * π₂).1 = permToPowersetIso π₁.1 * permToPowersetIso π₂.1
        rw [coe_mul_edgePerm, permToPowersetIso.map_mul] } :
      {π : Equiv.Perm V // ∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)} →* powersetAutSubgroup H)
    ⟨fun _ _ h ↦ Subtype.ext (permToPowersetIso_injective (congrArg Subtype.val h)),
      fun ⟨_, ⟨π, hπ⟩, hbool⟩ ↦
        ⟨⟨π, fun s ↦ by
          have hs := mem_boolPreservingSubgroup_iff_forall_mem_edgeSet.mp hbool (toPowersetMetric s)
          simpa [← hπ] using hs⟩, Subtype.ext hπ⟩⟩

@[simp] theorem coe_powersetAutSubgroupMulEquivPerm_apply (H : Hypergraph V)
    (π : {π : Equiv.Perm V // ∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)}) :
    (powersetAutSubgroupMulEquivPerm H π : PowersetMetric V ≃ᵢ PowersetMetric V) =
      permToPowersetIso π.1 := rfl

@[simp, grind =] theorem coe_powersetAutSubgroupMulEquivPerm_smul (H : Hypergraph V)
    (π : {π : Equiv.Perm V // ∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)}) (e : E(H)) :
    ((powersetAutSubgroupMulEquivPerm H π • e : E(H)) : Set V) = π.1 '' (e : Set V) := by simp

end AutomorphismSubgroup

/-! ### 5. Minimal Proper Edge Colorings, Subgroup `T`, and the Burnside Bound -/

section MinimalColoring

variable {V C : Type*}

/-- A hyperedge coloring `c : E(H) → C` is a **minimal proper edge coloring** of `H` if `c` is a
proper edge coloring, `c` is surjective onto `C`, and `Nat.card C = H.chromaticIndex`. -/
def IsMinimalProperEdgeColoring (H : Hypergraph V) (c : E(H) → C) : Prop :=
  H.IsProperEdgeColoring c ∧ Function.Surjective c ∧ Nat.card C = H.chromaticIndex

/-- Definitional unfolding of `IsMinimalProperEdgeColoring`. -/
lemma isMinimalProperEdgeColoring_def (H : Hypergraph V) (c : E(H) → C) :
    IsMinimalProperEdgeColoring H c ↔
      H.IsProperEdgeColoring c ∧ Function.Surjective c ∧ Nat.card C = H.chromaticIndex := Iff.rfl

@[simp, grind =] theorem isMinimalProperEdgeColoring_iff {H : Hypergraph V} {c : E(H) → C} :
    IsMinimalProperEdgeColoring H c ↔
      H.IsProperEdgeColoring c ∧ Function.Surjective c ∧ Nat.card C = H.chromaticIndex := Iff.rfl

/-- Every minimal proper edge coloring is a proper edge coloring. -/
theorem IsMinimalProperEdgeColoring.isProperEdgeColoring {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) : H.IsProperEdgeColoring c := hc.1

/-- Every minimal proper edge coloring is surjective onto its color type. -/
theorem IsMinimalProperEdgeColoring.surjective {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) : Function.Surjective c := hc.2.1

/-- The `Nat.card` of the color type of a minimal proper edge coloring equals `H.chromaticIndex`. -/
theorem IsMinimalProperEdgeColoring.natCard_eq {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) : Nat.card C = H.chromaticIndex := hc.2.2

/-- For a `Fintype` color palette `C`, a minimal proper edge coloring satisfies
`Fintype.card C = H.chromaticIndex`. -/
theorem IsMinimalProperEdgeColoring.card_eq [Fintype C] {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) : Fintype.card C = H.chromaticIndex := by
  rw [← Nat.card_eq_fintype_card, hc.2.2]

/-- For any finite-edge hypergraph `H` and any proper edge coloring `c : E(H) → C`, the chromatic
index `H.chromaticIndex` is at most the number of colors `Nat.card (Set.range c)` used by `c`. -/
theorem chromaticIndex_le_natCard_range_of_isProperEdgeColoring {H : Hypergraph V}
    (hE : E(H).Finite) {c : E(H) → C} (hc : H.IsProperEdgeColoring c) :
    H.chromaticIndex ≤ Nat.card (Set.range c) := by
  classical
  have hfinE : Finite E(H) := hE.to_subtype
  have hfinR : Finite (Set.range c) := Set.finite_range c
  let _ : Fintype (Set.range c) := Fintype.ofFinite (Set.range c)
  let eFin : Set.range c ≃ Fin (Nat.card (Set.range c)) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  refine (H.chromaticIndex_le_iff hE).mpr (isEdgeColorable_iff.mpr ?_)
  refine ⟨fun e ↦ eFin ⟨c e, e, rfl⟩, isProperEdgeColoring_iff.mpr fun {e₁ e₂} hadj hEq ↦ ?_⟩
  exact isProperEdgeColoring_iff.mp hc hadj (congrArg Subtype.val (eFin.injective hEq))

/-- Every hypergraph with finitely many hyperedges admits a minimal proper edge coloring onto
`Fin H.chromaticIndex`. -/
theorem exists_isMinimalProperEdgeColoring {H : Hypergraph V} (hE : E(H).Finite) :
    ∃ c : E(H) → Fin H.chromaticIndex, IsMinimalProperEdgeColoring H c := by
  obtain ⟨c, hc⟩ := isEdgeColorable_iff.mp (H.isEdgeColorable_chromaticIndex hE)
  refine ⟨c, hc, ?_, Nat.card_fin H.chromaticIndex⟩
  by_contra hnsurj
  unfold Function.Surjective at hnsurj; push Not at hnsurj
  obtain ⟨k, hk⟩ := hnsurj
  have hk_lt : (k : ℕ) < H.chromaticIndex := k.isLt
  let m : ℕ := H.chromaticIndex - 1
  let compress : ∀ x : Fin H.chromaticIndex, x ≠ k → Fin m := fun x hx ↦
    if hlt : (x : ℕ) < (k : ℕ) then ⟨x, by omega⟩ else ⟨(x : ℕ) - 1, by
      have hx_lt : (x : ℕ) < H.chromaticIndex := x.isLt
      have hne : (x : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hx
      omega⟩
  have hcomp_inj : ∀ (x₁ x₂ : Fin H.chromaticIndex) (hx₁ : x₁ ≠ k) (hx₂ : x₂ ≠ k),
      compress x₁ hx₁ = compress x₂ hx₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hEq
    have hval := congrArg Fin.val hEq
    have hx₁_lt : (x₁ : ℕ) < H.chromaticIndex := x₁.isLt
    have hx₂_lt : (x₂ : ℕ) < H.chromaticIndex := x₂.isLt
    have hne₁ : (x₁ : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hx₁
    have hne₂ : (x₂ : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hx₂
    dsimp only [compress] at hval
    split_ifs at hval with h₁ h₂ h₂
    · exact Fin.ext hval
    · change (x₁ : ℕ) = (x₂ : ℕ) - 1 at hval; omega
    · change (x₁ : ℕ) - 1 = (x₂ : ℕ) at hval; omega
    · change (x₁ : ℕ) - 1 = (x₂ : ℕ) - 1 at hval; exact Fin.ext (by omega)
  have hcol : H.IsEdgeColorable m := isEdgeColorable_iff.mpr
    ⟨fun e ↦ compress (c e) (hk e), isProperEdgeColoring_iff.mpr fun {e₁ e₂} hadj hEq ↦
      isProperEdgeColoring_iff.mp hc hadj (hcomp_inj (c e₁) (c e₂) (hk e₁) (hk e₂) hEq)⟩
  have hle : H.chromaticIndex ≤ m := (H.chromaticIndex_le_iff hE).mpr hcol
  omega

end MinimalColoring

section BurnsideBound

open PowersetMetric

variable {V C : Type*} [Fintype V]

/-- The subgroup $\mathbf{T} \le (\mathrm{Sym}(V))' \cap \mathbf{H}$ of hypergraph automorphisms in
`powersetAutSubgroup H` preserving the edge coloring `c : E(H) → C` under both forward and inverse
action. -/
noncomputable def colorPreservingSubgroup (H : Hypergraph V) (c : E(H) → C) :
    Subgroup (powersetAutSubgroup H) where
  carrier := {g | ∀ e : E(H), c (g • e) = c e ∧ c (g⁻¹ • e) = c e}
  one_mem' e := by simp
  mul_mem' {g₁ g₂} h₁ h₂ e :=
    ⟨by rw [mul_smul, (h₁ (g₂ • e)).1, (h₂ e).1],
      by rw [mul_inv_rev, mul_smul, (h₂ (g₁⁻¹ • e)).2, (h₁ e).2]⟩
  inv_mem' {g} h e := by simpa only [inv_inv] using (h e).symm

/-- Definitional carrier of `colorPreservingSubgroup`. -/
lemma colorPreservingSubgroup_def (H : Hypergraph V) (c : E(H) → C) :
    (colorPreservingSubgroup H c : Set (powersetAutSubgroup H)) =
      {g | ∀ e : E(H), c (g • e) = c e ∧ c (g⁻¹ • e) = c e} := rfl

@[simp, grind =] theorem mem_colorPreservingSubgroup_iff {H : Hypergraph V} {c : E(H) → C}
    {g : powersetAutSubgroup H} :
    g ∈ colorPreservingSubgroup H c ↔ ∀ e : E(H), c (g • e) = c e ∧ c (g⁻¹ • e) = c e := Iff.rfl

/-- An automorphism `g : powersetAutSubgroup H` belongs to `colorPreservingSubgroup H c` iff
`c (g • e) = c e` for every `e : E(H)`. -/
theorem mem_colorPreservingSubgroup_iff_forall_apply_eq {H : Hypergraph V} {c : E(H) → C}
    {g : powersetAutSubgroup H} :
    g ∈ colorPreservingSubgroup H c ↔ ∀ e : E(H), c (g • e) = c e := by
  rw [mem_colorPreservingSubgroup_iff]
  exact ⟨fun h e ↦ (h e).1, fun h e ↦ ⟨h e, by simpa using (h (g⁻¹ • e)).symm⟩⟩

/-- Image of `colorPreservingSubgroup H c` as a subgroup of the ambient power-set isometry group
`PowersetMetric V ≃ᵢ PowersetMetric V`. -/
noncomputable def colorPreservingIsoSubgroup (H : Hypergraph V) (c : E(H) → C) :
    Subgroup (PowersetMetric V ≃ᵢ PowersetMetric V) :=
  (colorPreservingSubgroup H c).map (powersetAutSubgroup H).subtype

/-- Definitional unfolding of `colorPreservingIsoSubgroup`. -/
lemma colorPreservingIsoSubgroup_def (H : Hypergraph V) (c : E(H) → C) :
    colorPreservingIsoSubgroup H c =
      (colorPreservingSubgroup H c).map (powersetAutSubgroup H).subtype := rfl

/-- `colorPreservingIsoSubgroup H c` is a subgroup of `powersetAutSubgroup H`. -/
theorem colorPreservingIsoSubgroup_le_powersetAutSubgroup (H : Hypergraph V) (c : E(H) → C) :
    colorPreservingIsoSubgroup H c ≤ powersetAutSubgroup H :=
  Subgroup.map_subtype_le (colorPreservingSubgroup H c)

@[simp, grind =] theorem coe_smul_colorPreservingSubgroup {H : Hypergraph V} {c : E(H) → C}
    (t : colorPreservingSubgroup H c) (e : E(H)) :
    ((t • e : E(H)) : Set V) = ofPowersetMetric (t.1.1 (toPowersetMetric (e : Set V))) := rfl

/-- Elements of `colorPreservingSubgroup H c` preserve the color of every hyperedge. -/
theorem apply_smul_colorPreservingSubgroup {H : Hypergraph V} {c : E(H) → C}
    (t : colorPreservingSubgroup H c) (e : E(H)) : c (t • e) = c e := (t.2 e).1

/-- On a finite vertex type `V`, `colorPreservingSubgroup H c` is finite. -/
theorem finite_colorPreservingSubgroup (H : Hypergraph V) (c : E(H) → C) :
    Finite (colorPreservingSubgroup H c) := inferInstance

/-- The cardinality `Nat.card (colorPreservingSubgroup H c)` is at least `1`. -/
theorem one_le_natCard_colorPreservingSubgroup (H : Hypergraph V) (c : E(H) → C) :
    1 ≤ Nat.card (colorPreservingSubgroup H c) := Nat.card_pos

/-- Group structure on the subtype of hyperedge-preserving vertex permutations that also preserve
the edge coloring `c : E(H) → C`. -/
scoped instance instGroupColorEdgePerm {W D : Type*} (H : Hypergraph W) (c : E(H) → D) :
    Group {π : Equiv.Perm W //
      (∀ s : Set W, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set W) ∈ E(H)), c ⟨π '' (e : Set W), hπ⟩ = c e} where
  one := ⟨1, ⟨fun s ↦ by simp, fun e _ ↦ by congr; ext; simp⟩⟩
  mul π₁ π₂ := ⟨π₁.1 * π₂.1, ⟨fun s ↦ by rw [Equiv.Perm.coe_mul, Set.image_comp, π₁.2.1, π₂.2.1],
    fun e h₁₂ ↦ by
      have h₂e : π₂.1 '' (e : Set W) ∈ E(H) := (π₂.2.1 (e : Set W)).mpr e.2
      have heq : (⟨(π₁.1 * π₂.1) '' (e : Set W), h₁₂⟩ : E(H)) =
          ⟨π₁.1 '' (π₂.1 '' (e : Set W)), (π₁.2.1 _).mpr h₂e⟩ := by ext v; simp [Set.image_image]
      rw [heq, π₁.2.2 ⟨π₂.1 '' (e : Set W), h₂e⟩ _, π₂.2.2 e h₂e]⟩⟩
  inv π := ⟨π.1⁻¹, ⟨fun s ↦ by
      have h := π.2.1 (π.1.symm '' s)
      rw [Equiv.image_symm_image] at h; rw [Equiv.Perm.inv_def]; exact h.symm,
    fun e hinv ↦ by
      have himg : π.1 '' ((π.1⁻¹ : Equiv.Perm W) '' (e : Set W)) ∈ E(H) := (π.2.1 _).mpr hinv
      have heq : (⟨π.1 '' ((π.1⁻¹ : Equiv.Perm W) '' (e : Set W)), himg⟩ : E(H)) = e := by
        ext v; simp [Equiv.Perm.inv_def]
      exact (heq ▸ π.2.2 ⟨(π.1⁻¹ : Equiv.Perm W) '' (e : Set W), hinv⟩ himg).symm⟩⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

/-- Group isomorphism between color-preserving hypergraph automorphisms represented as vertex
permutations and `colorPreservingSubgroup H c`. -/
noncomputable def colorPreservingSubgroupMulEquivPerm (H : Hypergraph V) (c : E(H) → C) :
    {π : Equiv.Perm V //
      (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e} ≃*
      colorPreservingSubgroup H c :=
  MulEquiv.ofBijective
    ({ toFun := fun π ↦
        ⟨powersetAutSubgroupMulEquivPerm H ⟨π.1, π.2.1⟩,
          mem_colorPreservingSubgroup_iff_forall_apply_eq.mpr fun e ↦ by
            have hπe : π.1 '' (e : Set V) ∈ E(H) := (π.2.1 (e : Set V)).mpr e.2
            have hsmul : powersetAutSubgroupMulEquivPerm H ⟨π.1, π.2.1⟩ • e =
                ⟨π.1 '' (e : Set V), hπe⟩ := by ext v; simp
            rw [hsmul, π.2.2 e hπe]⟩
       map_one' := Subtype.ext (powersetAutSubgroupMulEquivPerm H).map_one
       map_mul' := fun π₁ π₂ ↦ Subtype.ext
        ((powersetAutSubgroupMulEquivPerm H).map_mul ⟨π₁.1, π₁.2.1⟩ ⟨π₂.1, π₂.2.1⟩) } :
      {π : Equiv.Perm V //
        (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
          ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e} →*
        colorPreservingSubgroup H c)
    ⟨fun _ _ h ↦ by
        have h' := (powersetAutSubgroupMulEquivPerm H).injective (congrArg Subtype.val h)
        injection h' with hval; exact Subtype.ext hval,
      fun ⟨g, hg⟩ ↦ by
        obtain ⟨π₀, hπ₀⟩ := (powersetAutSubgroupMulEquivPerm H).surjective g
        refine ⟨⟨π₀.1, π₀.2, fun e hπe ↦ ?_⟩, Subtype.ext hπ₀⟩
        have hge : g • e = ⟨π₀.1 '' (e : Set V), hπe⟩ := by
          ext v; rw [← hπ₀, coe_powersetAutSubgroupMulEquivPerm_smul]
        exact hge ▸ (hg e).1⟩

@[simp] theorem coe_colorPreservingSubgroupMulEquivPerm_apply (H : Hypergraph V) (c : E(H) → C)
    (π : {π : Equiv.Perm V //
      (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e}) :
    ((colorPreservingSubgroupMulEquivPerm H c π : powersetAutSubgroup H) :
        PowersetMetric V ≃ᵢ PowersetMetric V) = permToPowersetIso π.1 := rfl

@[simp, grind =] theorem coe_colorPreservingSubgroupMulEquivPerm_smul (H : Hypergraph V)
    (c : E(H) → C)
    (π : {π : Equiv.Perm V //
      (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e})
    (e : E(H)) :
    ((colorPreservingSubgroupMulEquivPerm H c π • e : E(H)) : Set V) = π.1 '' (e : Set V) := by
  simp

@[simp] theorem colorPreservingSubgroupMulEquivPerm_smul_eq_self_iff (H : Hypergraph V)
    (c : E(H) → C)
    (π : {π : Equiv.Perm V //
      (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e})
    (e : E(H)) :
    colorPreservingSubgroupMulEquivPerm H c π • e = e ↔ π.1 '' (e : Set V) = (e : Set V) := by
  rw [Subtype.ext_iff, coe_colorPreservingSubgroupMulEquivPerm_smul]

/-- A hyperedge `e : E(H)` is fixed by `colorPreservingSubgroupMulEquivPerm H c π` iff the vertex
permutation `π.1` stabilizes `(e : Set V)` setwise. -/
@[grind =] theorem mem_fixedBy_colorPreservingSubgroupMulEquivPerm_iff (H : Hypergraph V)
    (c : E(H) → C)
    (π : {π : Equiv.Perm V //
      (∀ s : Set V, π '' s ∈ E(H) ↔ s ∈ E(H)) ∧
        ∀ (e : E(H)) (hπ : π '' (e : Set V) ∈ E(H)), c ⟨π '' (e : Set V), hπ⟩ = c e})
    (e : E(H)) :
    e ∈ MulAction.fixedBy E(H) (colorPreservingSubgroupMulEquivPerm H c π) ↔
      π.1 '' (e : Set V) = (e : Set V) := by simp

/-- For any proper edge coloring `c : E(H) → C` on a finite vertex type `V`, the chromatic index of
`H` is at most the number of orbits of `colorPreservingSubgroup H c` on `E(H)`. -/
theorem chromaticIndex_le_natCard_quotient_colorPreservingSubgroup {H : Hypergraph V}
    {c : E(H) → C} (hc : H.IsProperEdgeColoring c) :
    H.chromaticIndex ≤
      Nat.card (MulAction.orbitRel.Quotient (colorPreservingSubgroup H c) E(H)) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hfinE : Finite E(H) := hE.to_subtype
  let desc : MulAction.orbitRel.Quotient (colorPreservingSubgroup H c) E(H) → Set.range c :=
    Quotient.lift (fun e : E(H) ↦ (⟨c e, e, rfl⟩ : Set.range c)) fun e₁ e₂ hrel ↦ by
      obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.mp hrel
      exact Subtype.ext (apply_smul_colorPreservingSubgroup t e₂)
  exact (chromaticIndex_le_natCard_range_of_isProperEdgeColoring hE hc).trans
    (Nat.card_le_card_of_surjective desc fun ⟨_, e, rfl⟩ ↦ ⟨⟦e⟧, rfl⟩)

/-- Burnside orbit-counting identity for the action of `colorPreservingSubgroup H c` on `E(H)`. -/
theorem natCard_quotient_colorPreservingSubgroup_eq_burnside (H : Hypergraph V) (c : E(H) → C) :
    (Nat.card (MulAction.orbitRel.Quotient (colorPreservingSubgroup H c) E(H)) : ℝ) =
      1 / (Nat.card (colorPreservingSubgroup H c) : ℝ) *
        ∑ᶠ t : colorPreservingSubgroup H c, (Nat.card (MulAction.fixedBy E(H) t) : ℝ) := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hfinE : Finite E(H) := hE.to_subtype
  let T := colorPreservingSubgroup H c
  let Ω := MulAction.orbitRel.Quotient T E(H)
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : ∀ t : T, Fintype (MulAction.fixedBy E(H) t) := fun _ ↦ Fintype.ofFinite _
  have hburnR :
      (∑ t : T, (Fintype.card (MulAction.fixedBy E(H) t) : ℝ)) =
        (Fintype.card Ω : ℝ) * (Fintype.card T : ℝ) := by
    exact_mod_cast MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group T E(H)
  have hTpos : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos (α := T)
  rw [finsum_eq_sum_of_fintype]
  simp_rw [Nat.card_eq_fintype_card]
  change (Fintype.card Ω : ℝ) =
    1 / (Fintype.card T : ℝ) * ∑ t : T, (Fintype.card (MulAction.fixedBy E(H) t) : ℝ)
  rw [hburnR]; field_simp [hTpos.ne']

/-- **Burnside Chromatic Index Bound (General Proper Coloring Form).** For any hypergraph `H` on a
finite vertex type `V` and any proper edge coloring `c : E(H) → C`, the chromatic index of `H` is
at most the average number of hyperedges stabilized by elements of `colorPreservingSubgroup H c`. -/
theorem chromaticIndex_le_burnside_of_isProperEdgeColoring {H : Hypergraph V} {c : E(H) → C}
    (hc : H.IsProperEdgeColoring c) :
    (H.chromaticIndex : ℝ) ≤
      1 / (Nat.card (colorPreservingSubgroup H c) : ℝ) *
        ∑ᶠ t : colorPreservingSubgroup H c, (Nat.card (MulAction.fixedBy E(H) t) : ℝ) := by
  rw [← natCard_quotient_colorPreservingSubgroup_eq_burnside H c]
  exact_mod_cast chromaticIndex_le_natCard_quotient_colorPreservingSubgroup hc

/-- **Burnside Chromatic Index Bound.** For any hypergraph `H` on a finite vertex type `V` and any
minimal proper edge coloring `c : E(H) → C`, the chromatic index of `H` is bounded above by
`1 / |T| * ∑_{t ∈ T} |E(H)^t|` where `T = colorPreservingSubgroup H c`. -/
theorem chromaticIndex_le_burnside {H : Hypergraph V} {c : E(H) → C}
    (hc : IsMinimalProperEdgeColoring H c) :
    (H.chromaticIndex : ℝ) ≤
      1 / (Nat.card (colorPreservingSubgroup H c) : ℝ) *
        ∑ᶠ t : colorPreservingSubgroup H c, (Nat.card (MulAction.fixedBy E(H) t) : ℝ) :=
  chromaticIndex_le_burnside_of_isProperEdgeColoring hc.isProperEdgeColoring

/-- `Finset.univ` summation form of the Burnside average over `colorPreservingSubgroup H c`. -/
theorem burnside_finsum_eq_sum {H : Hypergraph V} (c : E(H) → C)
    [Fintype (colorPreservingSubgroup H c)]
    [∀ t : colorPreservingSubgroup H c, Fintype (MulAction.fixedBy E(H) t)] :
    1 / (Nat.card (colorPreservingSubgroup H c) : ℝ) *
        ∑ᶠ t : colorPreservingSubgroup H c, (Nat.card (MulAction.fixedBy E(H) t) : ℝ) =
      1 / (Fintype.card (colorPreservingSubgroup H c) : ℝ) *
        ∑ t : colorPreservingSubgroup H c, (Fintype.card (MulAction.fixedBy E(H) t) : ℝ) := by
  rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  simp_rw [Nat.card_eq_fintype_card]

end BurnsideBound

section Benchmark

/-- Concrete intended-domain witness on `Fin 3`: a nonempty linear `2`-uniform (loopless)
hypergraph admitting a minimal proper edge coloring whose color-preserving automorphism subgroup
has cardinality at least `2`, alongside a non-minimal proper edge coloring. -/
theorem exists_linear_uniform_nontrivial_colorPreservingSubgroup :
    ∃ (H : Hypergraph (Fin 3)) (c : E(H) → Fin 1) (c' : E(H) → Fin 2),
      E(H).Nonempty ∧ H.IsLinear ∧ H.IsUniform 2 ∧ IsMinimalProperEdgeColoring H c ∧
        2 ≤ Nat.card (colorPreservingSubgroup H c) ∧
        H.IsProperEdgeColoring c' ∧ ¬ IsMinimalProperEdgeColoring H c' := by
  let e₀ : Set (Fin 3) := ({0, 1} : Finset (Fin 3))
  let H : Hypergraph (Fin 3) := ⟨Set.univ, {e₀}, fun _ _ ↦ Set.subset_univ _⟩
  let c : E(H) → Fin 1 := fun _ ↦ 0
  let c' : E(H) → Fin 2 := fun _ ↦ 0
  have he₀ : e₀ ∈ E(H) := rfl
  have hsub : Subsingleton E(H) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  have hprop : H.IsProperEdgeColoring c :=
    isProperEdgeColoring_iff.mpr fun {a b} hadj ↦ absurd (Subsingleton.elim a b) hadj.ne
  have hprop' : H.IsProperEdgeColoring c' :=
    isProperEdgeColoring_iff.mpr fun {a b} hadj ↦ absurd (Subsingleton.elim a b) hadj.ne
  have hχ : H.chromaticIndex = 1 := by
    apply le_antisymm
    · exact (H.chromaticIndex_le_iff (Set.finite_singleton e₀)).mpr
        (isEdgeColorable_iff.mpr ⟨c, hprop⟩)
    · by_contra hlt
      have h0 : H.chromaticIndex = 0 := by omega
      obtain ⟨f, _⟩ := isEdgeColorable_iff.mp (h0 ▸ H.isEdgeColorable_chromaticIndex
        (Set.finite_singleton e₀))
      exact Fin.elim0 (f ⟨e₀, he₀⟩)
  refine ⟨H, c, c', ⟨e₀, he₀⟩, ?_, ?_, ?_, ?_, hprop', ?_⟩
  · rw [isLinear_def]; intro a ha b hb hab; exact absurd (ha.trans hb.symm) hab
  · rw [isUniform_def]
    rintro s (rfl : s = e₀)
    exact ⟨Set.toFinite _, by simp [e₀]⟩
  · exact ⟨hprop, fun x ↦ ⟨⟨e₀, he₀⟩, Subsingleton.elim _ x⟩, by simp [hχ]⟩
  · let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hπe₀ : π '' e₀ = e₀ := by
      ext v
      simp only [e₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases v <;> decide
    have hπmem : ∀ s : Set (Fin 3), π '' s ∈ E(H) ↔ s ∈ E(H) := fun s ↦ by
      change π '' s = e₀ ↔ s = e₀
      exact ⟨fun h ↦ by simpa [π] using congrArg (Set.image π) (h.trans hπe₀.symm),
        fun h ↦ h ▸ hπe₀⟩
    let u₁ := (colorPreservingSubgroupMulEquivPerm H c) ⟨1, by simp, fun _ _ ↦ rfl⟩
    let u₂ := (colorPreservingSubgroupMulEquivPerm H c) ⟨π, hπmem, fun _ _ ↦ rfl⟩
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have hperm : (1 : Equiv.Perm (Fin 3)) = π :=
        congrArg Subtype.val ((colorPreservingSubgroupMulEquivPerm H c).injective h)
      have h0 : (1 : Equiv.Perm (Fin 3)) 0 = π 0 := congrFun (congrArg DFunLike.coe hperm) 0
      exact absurd h0 (by decide)
    have hnt : Nontrivial (colorPreservingSubgroup H c) := ⟨⟨u₁, u₂, hne⟩⟩
    exact Finite.one_lt_card
  · intro hmin
    have h2 := hmin.natCard_eq
    simp [hχ] at h2

end Benchmark

end Papers.arxiv_2510_07494
