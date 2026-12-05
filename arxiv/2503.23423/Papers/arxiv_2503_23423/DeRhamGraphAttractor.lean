module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23423.CompatibleDeRhamCore
public import Papers.arxiv_2503_23423.GraphDirectedInvariantSet

/-!
# Graph-Directed Attractor Realization of the Generalized de Rham Solution and Examples

This module formalizes the second half of Section 5 (`lines 1203–1289`) of Kazuki Okamura,
*Construction of graph-directed invariant sets of weak contractions on semi-metric spaces*
(`arXiv:2503.23423v2`), establishing under standard Lean axioms the correspondence between the
two-vertex graph-directed invariant compact set on $[0, 1]^2$ and the graphs of the conjugate de
Rham solution pair $(\varphi_0, \varphi_1)$, together with both the affine and non-affine
Minkowski question-mark-type examples.

## Main declarations

- `Dynamics.gdDeRhamPlanarMap`, `Dynamics.gdDeRhamGraphOp`, `Dynamics.gdDeRhamInitSet`,
  `Dynamics.gdDeRhamPairDivSet`, `Dynamics.gdDeRhamGraphSet`: planar edge maps $\Phi_{i, j}$,
  graph-directed set operator $T$ specializing `Dynamics.gdSetOp`, initial singleton tuple
  $\mathbf{H}_0$, paired division sets $D_{i, n}$, and closure limit $\mathbf{K}$.
- `Dynamics.gdDeRhamGraphOp_initSet`, `Dynamics.isGDSubinvariant_gdDeRhamInitSet`,
  `Dynamics.iterate_two_gdDeRhamGraphOp_initSet`,
  `Dynamics.iterate_gdDeRhamGraphOp_initSet_of_two_le`,
  `Dynamics.gdDeRhamGraphSet_eq_closure_iUnion_pairDivSet`,
  `Dynamics.isGDInvariant_gdDeRhamGraphSet`,
  `Dynamics.isSemimetricPhiContraction_gdDeRhamPlanarMap`,
  `Dynamics.gdDeRhamGraphSet_eq_gdAttractor`: explicit iterates, inductive identity
  $T^n(\mathbf{H}_0) = \mathbf{D}_{n - 1}$ ($n \ge 2$), $T$-invariance, and identification with
  `Dynamics.gdAttractor`.
- `Dynamics.gdDeRhamGraphSet_eq_graph_gdDeRhamSol`,
  `Dynamics.gdDeRhamGraphSet_eq_range_gdDeRhamSol`,
  `Dynamics.gdAttractor_gdDeRhamPlanarMap_eq_range`: graph realization
  $K_i = \{(x, \varphi_i(x)) \mid x \in [0, 1]\}$, nonemptiness, and compactness.
- `Dynamics.ex5AffineF`, `Dynamics.ex5AffineG`, `Dynamics.ex5MinkowskiG`,
  `Dynamics.ex5MinkowskiComparison`: affine and rational Minkowski-type weak-contraction families,
  compatibility proofs, explicit four-equation and piecewise functional equations on $[0, 1/2]$
  and $[1/2, 1]$, and graph-attractor realizations.

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- `\label{sec:fe}` (`lines 1203–1226`) and `\label{eq:def-T-dR-graph}`:
  `Dynamics.gdDeRhamPlanarMap`, `Dynamics.gdDeRhamGraphOp`, `Dynamics.gdDeRhamGraphOp_apply`,
  `Dynamics.gdDeRhamPlanarMap_zero_zero`, `Dynamics.gdDeRhamPlanarMap_one_one`,
  `Dynamics.gdDeRhamInitSet`, `Dynamics.gdDeRhamGraphOp_initSet`,
  `Dynamics.isGDSubinvariant_gdDeRhamInitSet`, `Dynamics.iterate_two_gdDeRhamGraphOp_initSet`,
  `Dynamics.gdDeRhamPairDivSet`, `Dynamics.iterate_gdDeRhamGraphOp_initSet_of_two_le`,
  `Dynamics.gdDeRhamGraphSet`, `Dynamics.gdDeRhamGraphSet_eq_closure_iUnion_pairDivSet`,
  `Dynamics.isGDInvariant_gdDeRhamGraphSet`, `Dynamics.gdDeRhamGraphSet_eq_gdAttractor`.
- Graph realization proof (`lines 1228–1240`):
  `Dynamics.gdDeRhamGraphSet_eq_graph_gdDeRhamSol`,
  `Dynamics.gdDeRhamGraphSet_eq_range_gdDeRhamSol`, `Dynamics.gdDeRhamGraphSet_nonempty`,
  `Dynamics.isCompact_gdDeRhamGraphSet`, `Dynamics.gdAttractor_gdDeRhamPlanarMap_eq_range`.
- Example (`lines 1243–1289`):
  `Dynamics.ex5AffineF`, `Dynamics.ex5AffineG`, `Dynamics.isCompatibleDeRhamFamily_ex5AffineF`,
  `Dynamics.isCompatibleDeRhamFamily_ex5AffineG`, `Dynamics.ex5Affine_four_equations`,
  `Dynamics.ex5Affine_piecewise_le_half`, `Dynamics.ex5Affine_piecewise_half_le`,
  `Dynamics.gdAttractor_ex5Affine_eq_range`, `Dynamics.ex5MinkowskiG`,
  `Dynamics.ex5MinkowskiComparison`, `Dynamics.isRightContComparison_ex5MinkowskiComparison`,
  `Dynamics.isCompatibleDeRhamFamily_ex5Minkowski_F`,
  `Dynamics.isCompatibleDeRhamFamily_ex5MinkowskiG`, `Dynamics.ex5Minkowski_four_equations`,
  `Dynamics.ex5Minkowski_piecewise_le_half`, `Dynamics.ex5Minkowski_piecewise_half_le`,
  `Dynamics.gdAttractor_ex5Minkowski_eq_range`.
-/

@[expose] public section

namespace Papers.arxiv_2503_23423

namespace Dynamics

open Set Filter
open scoped Topology

/-! ### Planar product maps, graph-directed set operator, and iterated division sets -/

section PlanarGraphOperator

/-- Planar product edge map $\Phi_{i, j}(x, y) = (f_{i, j}(x), g_{i, j}(y))$ on $I \times I$. -/
def gdDeRhamPlanarMap (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i j : Fin 2) (p : unitInterval × unitInterval) : unitInterval × unitInterval :=
  (f i j p.1, g i j p.2)

lemma gdDeRhamPlanarMap_def (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i j : Fin 2) (p : unitInterval × unitInterval) :
    gdDeRhamPlanarMap f g i j p = (f i j p.1, g i j p.2) := rfl

@[simp, grind =]
lemma gdDeRhamPlanarMap_apply (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i j : Fin 2) (p : unitInterval × unitInterval) :
    gdDeRhamPlanarMap f g i j p = (f i j p.1, g i j p.2) := rfl

/-- Graph-directed set operator $T(H_0, H_1) = (\Phi_{0, 0}(H_0) \cup \Phi_{0, 1}(H_1),
\Phi_{1, 0}(H_0) \cup \Phi_{1, 1}(H_1))$ on `Fin 2 → Set (unitInterval × unitInterval)`, defined
as a direct specialization of `Dynamics.gdSetOp` with singleton edge types `Unit`. -/
def gdDeRhamGraphOp (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) :
    (Fin 2 → Set (unitInterval × unitInterval)) →
      (Fin 2 → Set (unitInterval × unitInterval)) :=
  gdSetOp (E := fun _ _ ↦ Unit) (fun i j _ ↦ gdDeRhamPlanarMap f g i j)

lemma gdDeRhamGraphOp_def (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) :
    gdDeRhamGraphOp f g =
      gdSetOp (E := fun _ _ ↦ Unit) (fun i j _ ↦ gdDeRhamPlanarMap f g i j) := rfl

/-- Coordinatewise union formula $T(\mathbf{H})_i = \Phi_{i, 0}(H_0) \cup \Phi_{i, 1}(H_1)$. -/
@[simp, grind =]
theorem gdDeRhamGraphOp_apply (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set (unitInterval × unitInterval)) (i : Fin 2) :
    gdDeRhamGraphOp f g H i =
      gdDeRhamPlanarMap f g i 0 '' H 0 ∪ gdDeRhamPlanarMap f g i 1 '' H 1 := by
  ext p
  simp only [gdDeRhamGraphOp_def, mem_gdSetOp_iff, Unique.exists_iff, Fin.exists_fin_two,
    mem_union, mem_image]

lemma gdDeRhamGraphOp_zero (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set (unitInterval × unitInterval)) :
    gdDeRhamGraphOp f g H 0 =
      gdDeRhamPlanarMap f g 0 0 '' H 0 ∪ gdDeRhamPlanarMap f g 0 1 '' H 1 :=
  gdDeRhamGraphOp_apply f g H 0

lemma gdDeRhamGraphOp_one (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (H : Fin 2 → Set (unitInterval × unitInterval)) :
    gdDeRhamGraphOp f g H 1 =
      gdDeRhamPlanarMap f g 1 0 '' H 0 ∪ gdDeRhamPlanarMap f g 1 1 '' H 1 :=
  gdDeRhamGraphOp_apply f g H 1

/-- Initial singleton pair $\mathbf{H}_0 = (\{(0, 0)\}, \{(1, 1)\})$ on $I \times I$. -/
def gdDeRhamInitSet : Fin 2 → Set (unitInterval × unitInterval) :=
  fun i ↦ if i = 0 then {(0, 0)} else {(1, 1)}

lemma gdDeRhamInitSet_def (i : Fin 2) :
    gdDeRhamInitSet i = if i = 0 then {(0, 0)} else {(1, 1)} := rfl

@[simp, grind =]
lemma gdDeRhamInitSet_zero : gdDeRhamInitSet 0 = {(0, 0)} := rfl

@[simp, grind =]
lemma gdDeRhamInitSet_one : gdDeRhamInitSet 1 = {(1, 1)} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [gdDeRhamInitSet, h10]

/-- Level-$n$ paired division set $D_{i, n} := \{(\mathrm{gdDeRhamWordMap}\;f\;i\;w\;b,
\mathrm{gdDeRhamWordMap}\;g\;i\;w\;b) \mid w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2,\;
b \in \{0, 1\}\}$ in $I \times I$. -/
def gdDeRhamPairDivSet (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) (n : ℕ) : Set (unitInterval × unitInterval) :=
  {p | ∃ (w : Fin n → Fin 2) (b : unitInterval),
    b ∈ ({0, 1} : Set unitInterval) ∧ p = (gdDeRhamWordMap f i w b, gdDeRhamWordMap g i w b)}

lemma gdDeRhamPairDivSet_def (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) (n : ℕ) : gdDeRhamPairDivSet f g i n =
      {p | ∃ (w : Fin n → Fin 2) (b : unitInterval),
        b ∈ ({0, 1} : Set unitInterval) ∧
          p = (gdDeRhamWordMap f i w b, gdDeRhamWordMap g i w b)} := rfl

@[simp, grind =]
lemma mem_gdDeRhamPairDivSet_iff {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    {i : Fin 2} {n : ℕ} {p : unitInterval × unitInterval} :
    p ∈ gdDeRhamPairDivSet f g i n ↔ ∃ (w : Fin n → Fin 2) (b : unitInterval),
      b ∈ ({0, 1} : Set unitInterval) ∧
        p = (gdDeRhamWordMap f i w b, gdDeRhamWordMap g i w b) := Iff.rfl

/-- One-step recursion $T(\mathbf{D}_n)_i = D_{i, n + 1}$ for `gdDeRhamPairDivSet`. -/
theorem gdDeRhamGraphOp_pairDivSet (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (n : ℕ) (i : Fin 2) :
    gdDeRhamGraphOp f g (fun j ↦ gdDeRhamPairDivSet f g j n) i =
      gdDeRhamPairDivSet f g i (n + 1) := by
  ext p
  rw [gdDeRhamGraphOp_def, mem_gdSetOp_iff, mem_gdDeRhamPairDivSet_iff]
  simp only [Unique.exists_iff]
  exact ⟨fun ⟨j, _, ⟨w, b, hb, hq⟩, hp⟩ ↦ ⟨Fin.cons j w, b, hb, by
      rw [← hp, hq]; exact Prod.ext (gdDeRhamWordMap_cons_apply f i j w b).symm
        (gdDeRhamWordMap_cons_apply g i j w b).symm⟩,
    fun ⟨w, b, hb, hp⟩ ↦ ⟨w 0,
      (gdDeRhamWordMap f (w 0) (Fin.tail w) b, gdDeRhamWordMap g (w 0) (Fin.tail w) b),
      ⟨Fin.tail w, b, hb, rfl⟩, hp.symm⟩⟩

/-- Graph-directed limit set $K_i := \overline{\bigcup_{n \ge 0} T^n(\mathbf{H}_0)_i}$ in
$I \times I$. -/
def gdDeRhamGraphSet (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) : Set (unitInterval × unitInterval) :=
  closure (⋃ n : ℕ, ((gdDeRhamGraphOp f g)^[n] gdDeRhamInitSet) i)

lemma gdDeRhamGraphSet_def (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    gdDeRhamGraphSet f g i =
      closure (⋃ n : ℕ, ((gdDeRhamGraphOp f g)^[n] gdDeRhamInitSet) i) := rfl

section CompatiblePlanarProperties

variable {φ₁ φ₂ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}

/-- For compatible families $f$ and $g$, $(0, 0)$ is a fixed point of $\Phi_{0, 0}$. -/
theorem gdDeRhamPlanarMap_zero_zero
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    gdDeRhamPlanarMap f g 0 0 (0, 0) = (0, 0) :=
  Prod.ext (hf.map_zero_zero 0) (hg.map_zero_zero 0)

/-- For compatible families $f$ and $g$, $(1, 1)$ is a fixed point of $\Phi_{1, 1}$. -/
theorem gdDeRhamPlanarMap_one_one
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    gdDeRhamPlanarMap f g 1 1 (1, 1) = (1, 1) :=
  Prod.ext (hf.map_one_one 1) (hg.map_one_one 1)

/-- First iterate $T(\mathbf{H}_0) = (\{(0, 0), (1, 1)\}, \{(0, 0), (1, 1)\})$. -/
theorem gdDeRhamGraphOp_initSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    gdDeRhamGraphOp f g gdDeRhamInitSet = fun _ ↦ {(0, 0), (1, 1)} := by
  funext i
  rw [gdDeRhamGraphOp_apply, gdDeRhamInitSet_zero, gdDeRhamInitSet_one, image_singleton,
    image_singleton, gdDeRhamPlanarMap_apply, gdDeRhamPlanarMap_apply, hf.map_zero_zero i,
    hg.map_zero_zero i, hf.map_one_one i, hg.map_one_one i, singleton_union]

/-- Subinvariance $\mathbf{H}_0 \subseteq T(\mathbf{H}_0)$ of `gdDeRhamInitSet`. -/
theorem isGDSubinvariant_gdDeRhamInitSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    IsGDSubinvariant (fun i j (_ : Unit) ↦ gdDeRhamPlanarMap f g i j) gdDeRhamInitSet := by
  rw [isGDSubinvariant_iff, ← gdDeRhamGraphOp_def, gdDeRhamGraphOp_initSet hf hg]
  intro i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp

/-- Second iterate $T^2(\mathbf{H}_0)_i = \{(0, 0), (f_{i, 0}(1), g_{i, 0}(1)), (1, 1)\}$. -/
theorem iterate_two_gdDeRhamGraphOp_initSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    ((gdDeRhamGraphOp f g)^[2] gdDeRhamInitSet) i =
      {(0, 0), (f i 0 1, g i 0 1), (1, 1)} := by
  change gdDeRhamGraphOp f g (gdDeRhamGraphOp f g gdDeRhamInitSet) i = _
  rw [gdDeRhamGraphOp_initSet hf hg, gdDeRhamGraphOp_apply, image_insert_eq, image_singleton,
    image_insert_eq, image_singleton, gdDeRhamPlanarMap_apply, gdDeRhamPlanarMap_apply,
    gdDeRhamPlanarMap_apply, gdDeRhamPlanarMap_apply, hf.map_zero_zero i, hg.map_zero_zero i,
    hf.map_one_one i, hg.map_one_one i, ← hf.map_zero_one_eq_map_one_zero i,
    ← hg.map_zero_one_eq_map_one_zero i]
  ext p
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- Shifted iterate formula $T^{m + 1}(\mathbf{H}_0)_i = D_{i, m}$ for every $m \in \mathbb{N}$. -/
theorem iterate_succ_gdDeRhamGraphOp_initSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (m : ℕ) (i : Fin 2) :
    ((gdDeRhamGraphOp f g)^[m + 1] gdDeRhamInitSet) i = gdDeRhamPairDivSet f g i m := by
  induction m generalizing i with
  | zero =>
    change gdDeRhamGraphOp f g gdDeRhamInitSet i = gdDeRhamPairDivSet f g i 0
    rw [gdDeRhamGraphOp_initSet hf hg]
    ext p
    simp only [mem_insert_iff, mem_singleton_iff, mem_gdDeRhamPairDivSet_iff,
      gdDeRhamWordMap_zero, id_eq]
    exact ⟨fun hp ↦ hp.elim (fun h ↦ ⟨Fin.elim0, 0, Or.inl rfl, h⟩)
        (fun h ↦ ⟨Fin.elim0, 1, Or.inr rfl, h⟩),
      fun ⟨_, b, hb, hp⟩ ↦ hb.elim (fun hb0 ↦ Or.inl (hb0 ▸ hp)) (fun hb1 ↦ Or.inr (hb1 ▸ hp))⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (gdDeRhamGraphOp f g)^[k + 1] gdDeRhamInitSet =
        fun j ↦ gdDeRhamPairDivSet f g j k from funext (ih ·),
      gdDeRhamGraphOp_pairDivSet]

/-- Explicit $n \ge 2$ iterate identity $T^n(\mathbf{H}_0)_i = D_{i, n - 1}$. -/
theorem iterate_gdDeRhamGraphOp_initSet_of_two_le
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {n : ℕ} (hn : 2 ≤ n) (i : Fin 2) :
    ((gdDeRhamGraphOp f g)^[n] gdDeRhamInitSet) i = gdDeRhamPairDivSet f g i (n - 1) := by
  have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  conv_lhs => rw [heq]
  exact iterate_succ_gdDeRhamGraphOp_initSet hf hg (n - 1) i

private lemma iUnion_iterate_initSet_eq_iUnion_pairDivSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    (⋃ n : ℕ, ((gdDeRhamGraphOp f g)^[n] gdDeRhamInitSet) i) =
      ⋃ n : ℕ, gdDeRhamPairDivSet f g i (n + 1) := by
  refine Subset.antisymm (iUnion_subset fun n ↦ ?_) (iUnion_subset fun n ↦ ?_)
  · have h00 : ((0 : unitInterval), (0 : unitInterval)) ∈ gdDeRhamPairDivSet f g i 1 :=
      ⟨fun _ ↦ 0, 0, by simp, by simp [hf.map_zero_zero i, hg.map_zero_zero i]⟩
    have h11 : ((1 : unitInterval), (1 : unitInterval)) ∈ gdDeRhamPairDivSet f g i 1 :=
      ⟨fun _ ↦ 1, 1, by simp, by simp [hf.map_one_one i, hg.map_one_one i]⟩
    match n with
    | 0 =>
      refine Subset.trans ?_ (subset_iUnion (fun m ↦ gdDeRhamPairDivSet f g i (m + 1)) 0)
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [h00, h11]
    | 1 =>
      refine Subset.trans ?_ (subset_iUnion (fun m ↦ gdDeRhamPairDivSet f g i (m + 1)) 0)
      change gdDeRhamGraphOp f g gdDeRhamInitSet i ⊆ _
      rw [gdDeRhamGraphOp_initSet hf hg]
      rintro p (rfl | rfl) <;> assumption
    | m + 2 =>
      rw [iterate_succ_gdDeRhamGraphOp_initSet hf hg (m + 1) i]
      exact subset_iUnion (fun k ↦ gdDeRhamPairDivSet f g i (k + 1)) m
  · rw [← iterate_succ_gdDeRhamGraphOp_initSet hf hg (n + 1) i]
    exact subset_iUnion (fun k : ℕ ↦ ((gdDeRhamGraphOp f g)^[k] gdDeRhamInitSet) i) (n + 2)

/-- Alternative characterization $K_i = \overline{\bigcup_{n \ge 1} D_{i, n}}$ of
`gdDeRhamGraphSet`. -/
theorem gdDeRhamGraphSet_eq_closure_iUnion_pairDivSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    gdDeRhamGraphSet f g i = closure (⋃ n : ℕ, gdDeRhamPairDivSet f g i (n + 1)) := by
  rw [gdDeRhamGraphSet_def, iUnion_iterate_initSet_eq_iUnion_pairDivSet hf hg i]

/-- Invariance $T(\mathbf{K}) = \mathbf{K}$ of `gdDeRhamGraphSet` for any two compatible families
$f$ and $g$. -/
theorem isGDInvariant_gdDeRhamGraphSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    IsGDInvariant (fun i j (_ : Unit) ↦ gdDeRhamPlanarMap f g i j) (gdDeRhamGraphSet f g) := by
  rw [isGDInvariant_iff, ← gdDeRhamGraphOp_def]
  let U : Fin 2 → Set (unitInterval × unitInterval) :=
    fun j ↦ ⋃ n : ℕ, ((gdDeRhamGraphOp f g)^[n] gdDeRhamInitSet) j
  have hU_inv : ∀ i, gdDeRhamGraphOp f g U i = U i := fun i ↦ by
    rw [gdDeRhamGraphOp_def, gdSetOp_iUnion]
    ext p; simp only [U, mem_iUnion, ← gdDeRhamGraphOp_def]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, by rwa [Function.iterate_succ_apply']⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    rcases m with _ | k
    · exact ⟨0, (isGDSubinvariant_iff.mp (isGDSubinvariant_gdDeRhamInitSet hf hg)) i hm⟩
    · exact ⟨k, by rwa [Function.iterate_succ_apply'] at hm⟩
  have himg_cl : ∀ (i j : Fin 2) (S : Set (unitInterval × unitInterval)),
      gdDeRhamPlanarMap f g i j '' closure S = closure (gdDeRhamPlanarMap f g i j '' S) := by
    intro i j S
    have hcont : Continuous (gdDeRhamPlanarMap f g i j) :=
      ((hf.continuous i j).comp continuous_fst).prodMk ((hg.continuous i j).comp continuous_snd)
    exact Subset.antisymm (image_closure_subset_closure_image hcont)
      (closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image hcont).isClosed)
  funext i
  change gdDeRhamGraphOp f g (fun j ↦ closure (U j)) i = closure (U i)
  rw [gdDeRhamGraphOp_apply, himg_cl, himg_cl, ← closure_union, ← gdDeRhamGraphOp_apply, hU_inv]

/-- Fixed-point equation `gdDeRhamGraphOp f g (gdDeRhamGraphSet f g) = gdDeRhamGraphSet f g`. -/
theorem gdDeRhamGraphOp_gdDeRhamGraphSet
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    gdDeRhamGraphOp f g (gdDeRhamGraphSet f g) = gdDeRhamGraphSet f g :=
  isGDInvariant_gdDeRhamGraphSet hf hg

end CompatiblePlanarProperties

end PlanarGraphOperator

/-! ### Bridge to `gdAttractor` and graph realization theorem -/

section AttractorAndGraphRealization

private lemma semimetricClosure_dist_eq_closure {Y : Type*} [PseudoMetricSpace Y] (S : Set Y) :
    Metric.semimetricClosure (dist : Y → Y → ℝ) S = closure S := by
  rw [Metric.semimetricClosure_def, _root_.Metric.semimetricTopology_dist]

/-- When $f$ and $g$ are compatible families sharing a comparison function $\varphi$, each planar
map $\Phi_{i, j} = (f_{i, j}, g_{i, j})$ is a $\varphi$-contraction under the product metric on
$I \times I$. -/
theorem isSemimetricPhiContraction_gdDeRhamPlanarMap {φ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ f) (hg : IsCompatibleDeRhamFamily φ g) (i j : Fin 2) :
    Metric.IsSemimetricPhiContraction dist φ (gdDeRhamPlanarMap f g i j) := by
  rw [Metric.isSemimetricPhiContraction_iff]
  intro p q
  have h1 : dist (f i j p.1) (f i j q.1) ≤ φ (dist p q) :=
    le_trans ((hf.isPhiContraction i j).dist_le p.1 q.1)
      (hf.isComparisonFunction.monotoneOn dist_nonneg dist_nonneg
        (by rw [Prod.dist_eq]; exact le_max_left _ _))
  have h2 : dist (g i j p.2) (g i j q.2) ≤ φ (dist p q) :=
    le_trans ((hg.isPhiContraction i j).dist_le p.2 q.2)
      (hg.isComparisonFunction.monotoneOn dist_nonneg dist_nonneg
        (by rw [Prod.dist_eq]; exact le_max_right _ _))
  rw [Prod.dist_eq, gdDeRhamPlanarMap_apply, gdDeRhamPlanarMap_apply]
  exact max_le h1 h2

/-- When $f$ and $g$ are compatible families with a common right-continuous comparison function
$\varphi$, `gdDeRhamGraphSet f g` coincides with `Dynamics.gdAttractor`. -/
theorem gdDeRhamGraphSet_eq_gdAttractor {φ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hφ : IsRightContComparison φ)
    (hf : IsCompatibleDeRhamFamily φ f) (hg : IsCompatibleDeRhamFamily φ g) :
    gdDeRhamGraphSet f g =
      gdAttractor
        (Metric.isNormalSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isRegularSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
        (fun _ : Fin 2 ↦ ⟨0, ⟨()⟩⟩)
        (fun _ _ (_ : Unit) ↦ hφ)
        (fun i j (_ : Unit) ↦ isSemimetricPhiContraction_gdDeRhamPlanarMap hf hg i j) := by
  have hH₀ : ∀ i : Fin 2, (gdDeRhamInitSet i).Nonempty ∧
      Metric.IsSemimetricBounded (dist : (unitInterval × unitInterval) → _ → ℝ)
        (gdDeRhamInitSet i) := fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      exact ⟨singleton_nonempty _, Metric.isSemimetricBounded_singleton (dist_self _)⟩
  rw [gdAttractor_eq_closure_iUnion_of_subinvariant _ _ _ _ _ _ hH₀
    (isGDSubinvariant_gdDeRhamInitSet hf hg)]
  funext i
  rw [semimetricClosure_dist_eq_closure, ← gdDeRhamGraphOp_def, gdDeRhamGraphSet_def]

/-- **Graph Realization Theorem**: for any compatible families $f$ and $g$ on $I$, each component
$K_i = \mathrm{gdDeRhamGraphSet}\;f\;g\;i$ equals the graph
$\{(x, y) \in I \times I \mid y = \varphi_i(x)\}$ of `gdDeRhamSol f g i`. -/
theorem gdDeRhamGraphSet_eq_graph_gdDeRhamSol {φ₁ φ₂ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    gdDeRhamGraphSet f g i =
      {p : unitInterval × unitInterval | p.2 = gdDeRhamSol f g i p.1} := by
  rw [gdDeRhamGraphSet_eq_closure_iUnion_pairDivSet hf hg i]
  set G : Set (unitInterval × unitInterval) :=
    {p : unitInterval × unitInterval | p.2 = gdDeRhamSol f g i p.1}
  have hG_cl : IsClosed G :=
    isClosed_eq continuous_snd ((continuous_gdDeRhamSol hf hg i).comp continuous_fst)
  refine Subset.antisymm (closure_minimal (iUnion_subset fun n p hp ↦ ?_) hG_cl) (fun p hp ↦ ?_)
  · rcases mem_gdDeRhamPairDivSet_iff.mp hp with ⟨w, b, hb, rfl⟩
    exact (gdDeRhamSol_gdDeRhamWordMap hf hg i w hb).symm
  · have hp_eq : p = (p.1, gdDeRhamSol f g i p.1) := Prod.ext rfl hp
    rw [hp_eq]
    set x := p.1
    let u : ℕ → unitInterval × unitInterval := fun n ↦
      (gdDeRhamWordMap f i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) 0,
        gdDeRhamWordMap g i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) 0)
    have hu_mem : ∀ n : ℕ, u n ∈ ⋃ m : ℕ, gdDeRhamPairDivSet f g i (m + 1) := fun n ↦
      mem_iUnion.mpr ⟨n, mem_gdDeRhamPairDivSet_iff.mpr
        ⟨fun k ↦ gdDeRhamCode f i x k, 0, Or.inl rfl, rfl⟩⟩
    have htend1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_gdDeRhamMaxLen hf i) (fun _ ↦ dist_nonneg) fun n ↦
        dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval
          ⟨le_rfl, gdDeRhamWordMap_zero_le_one hf i _⟩
          (mem_gdDeRhamInterval_gdDeRhamCode hf i x n)
    have htend2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 (gdDeRhamSol f g i x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_gdDeRhamMaxLen hg i) (fun _ ↦ dist_nonneg) fun n ↦
        dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval
          ⟨le_rfl, gdDeRhamWordMap_zero_le_one hg i _⟩
          (mem_gdDeRhamInterval_gdDeRhamSol hf hg (mem_gdDeRhamInterval_gdDeRhamCode hf i x) n)
    exact mem_closure_of_tendsto (htend1.prodMk_nhds htend2) (Eventually.of_forall hu_mem)

/-- Parametric range form $K_i = \mathrm{range}(x \mapsto (x, \varphi_i(x)))$ of the graph
realization theorem. -/
theorem gdDeRhamGraphSet_eq_range_gdDeRhamSol {φ₁ φ₂ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    gdDeRhamGraphSet f g i = range (fun x : unitInterval ↦ (x, gdDeRhamSol f g i x)) := by
  rw [gdDeRhamGraphSet_eq_graph_gdDeRhamSol hf hg i]
  ext ⟨x, y⟩; simp [eq_comm]

/-- For compatible families $f$ and $g$, each `gdDeRhamGraphSet f g i` is nonempty. -/
theorem gdDeRhamGraphSet_nonempty {φ₁ φ₂ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    (gdDeRhamGraphSet f g i).Nonempty := by
  rw [gdDeRhamGraphSet_eq_range_gdDeRhamSol hf hg i]
  exact range_nonempty _

/-- For compatible families $f$ and $g$, each `gdDeRhamGraphSet f g i` is compact in $I \times I$.
-/
theorem isCompact_gdDeRhamGraphSet {φ₁ φ₂ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    IsCompact (gdDeRhamGraphSet f g i) := by
  rw [gdDeRhamGraphSet_eq_range_gdDeRhamSol hf hg i]
  exact isCompact_range (continuous_id.prodMk (continuous_gdDeRhamSol hf hg i))

/-- When $f$ and $g$ share a right-continuous comparison function $\varphi$, each component of
`Dynamics.gdAttractor` equals $\mathrm{range}(x \mapsto (x, \varphi_i(x)))$. -/
theorem gdAttractor_gdDeRhamPlanarMap_eq_range {φ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hφ : IsRightContComparison φ)
    (hf : IsCompatibleDeRhamFamily φ f) (hg : IsCompatibleDeRhamFamily φ g) (i : Fin 2) :
    gdAttractor
        (Metric.isNormalSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isRegularSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
        (fun _ : Fin 2 ↦ ⟨0, ⟨()⟩⟩)
        (fun _ _ (_ : Unit) ↦ hφ)
        (fun a b (_ : Unit) ↦ isSemimetricPhiContraction_gdDeRhamPlanarMap hf hg a b) i =
      range (fun x : unitInterval ↦ (x, gdDeRhamSol f g i x)) := by
  rw [← gdDeRhamGraphSet_eq_gdAttractor hφ hf hg, gdDeRhamGraphSet_eq_range_gdDeRhamSol hf hg i]

end AttractorAndGraphRealization

/-! ### Concrete affine and Minkowski question-mark-type examples -/

section Examples

/-- Dyadic affine family $f_{i, 0}(x) = x / 2$, $f_{i, 1}(x) = (x + 1) / 2$ on $I$. -/
noncomputable def ex5AffineF : Fin 2 → Fin 2 → unitInterval → unitInterval :=
  fun _ j x ↦
    if j = 0 then ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    else ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

@[simp, grind =]
lemma coe_ex5AffineF_zero (i : Fin 2) (x : unitInterval) :
    (ex5AffineF i 0 x : ℝ) = (x : ℝ) / 2 := by simp [ex5AffineF]

@[simp, grind =]
lemma coe_ex5AffineF_one (i : Fin 2) (x : unitInterval) :
    (ex5AffineF i 1 x : ℝ) = ((x : ℝ) + 1) / 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5AffineF, h10]

/-- Heterogeneous affine family $g_{0, 0}(x) = x / 3$, $g_{0, 1}(x) = (2x + 1) / 3$,
$g_{1, 0}(x) = x / 4$, $g_{1, 1}(x) = (3x + 1) / 4$ on $I$. -/
noncomputable def ex5AffineG : Fin 2 → Fin 2 → unitInterval → unitInterval :=
  fun i j x ↦
    if i = 0 then
      if j = 0 then ⟨(x : ℝ) / 3, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      else ⟨(2 * (x : ℝ) + 1) / 3, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    else
      if j = 0 then ⟨(x : ℝ) / 4, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
      else ⟨(3 * (x : ℝ) + 1) / 4, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

@[simp, grind =]
lemma coe_ex5AffineG_zero_zero (x : unitInterval) :
    (ex5AffineG 0 0 x : ℝ) = (x : ℝ) / 3 := by simp [ex5AffineG]

@[simp, grind =]
lemma coe_ex5AffineG_zero_one (x : unitInterval) :
    (ex5AffineG 0 1 x : ℝ) = (2 * (x : ℝ) + 1) / 3 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5AffineG, h10]

@[simp, grind =]
lemma coe_ex5AffineG_one_zero (x : unitInterval) :
    (ex5AffineG 1 0 x : ℝ) = (x : ℝ) / 4 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5AffineG, h10]

@[simp, grind =]
lemma coe_ex5AffineG_one_one (x : unitInterval) :
    (ex5AffineG 1 1 x : ℝ) = (3 * (x : ℝ) + 1) / 4 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5AffineG, h10]

private lemma isCompatible_ex5AffineF_of_const {c : ℝ} (hc_half : (1 / 2 : ℝ) ≤ c) (hc1 : c < 1) :
    IsCompatibleDeRhamFamily (fun t ↦ c * t) ex5AffineF := by
  have hc0 : 0 ≤ c := by linarith
  rw [isCompatibleDeRhamFamily_iff]
  refine ⟨fun i j x y hxy ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← Subtype.coe_lt_coe] at hxy ⊢
    dsimp [ex5AffineF]; split_ifs <;> linarith
  · rw [isPhiContraction_iff]
    refine ⟨isComparisonFunction_const_mul hc0 hc1, fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, Real.dist_eq, ex5AffineF]
    split_ifs <;> · refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [le_abs_self ((x : ℝ) - y), neg_le_abs ((x : ℝ) - y), abs_nonneg ((x : ℝ) - y)]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [ex5AffineF, h10]

/-- `ex5AffineF` is a compatible family on $I$ with comparison function $t \mapsto (3 / 4) t$. -/
theorem isCompatibleDeRhamFamily_ex5AffineF :
    IsCompatibleDeRhamFamily (fun t ↦ (3 / 4 : ℝ) * t) ex5AffineF :=
  isCompatible_ex5AffineF_of_const (by norm_num) (by norm_num)

/-- `ex5AffineG` is a compatible family on $I$ with comparison function $t \mapsto (3 / 4) t$. -/
theorem isCompatibleDeRhamFamily_ex5AffineG :
    IsCompatibleDeRhamFamily (fun t ↦ (3 / 4 : ℝ) * t) ex5AffineG := by
  rw [isCompatibleDeRhamFamily_iff]
  refine ⟨fun i j x y hxy ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← Subtype.coe_lt_coe] at hxy ⊢
    dsimp [ex5AffineG]; split_ifs <;> linarith
  · rw [isPhiContraction_iff]
    refine ⟨isComparisonFunction_const_mul (by norm_num) (by norm_num), fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, Real.dist_eq, ex5AffineG]
    split_ifs <;> · refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [le_abs_self ((x : ℝ) - y), neg_le_abs ((x : ℝ) - y), abs_nonneg ((x : ℝ) - y)]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
          norm_num [ex5AffineG, h10]

/-- Strict monotonicity and continuity of the conjugate solution pair
$\varphi_i = \mathrm{gdDeRhamSol}\;\mathrm{ex5AffineF}\;\mathrm{ex5AffineG}\;i$. -/
theorem strictMono_and_continuous_gdDeRhamSol_ex5Affine (i : Fin 2) :
    StrictMono (gdDeRhamSol ex5AffineF ex5AffineG i) ∧
      Continuous (gdDeRhamSol ex5AffineF ex5AffineG i) :=
  ⟨strictMono_gdDeRhamSol isCompatibleDeRhamFamily_ex5AffineF isCompatibleDeRhamFamily_ex5AffineG i,
    continuous_gdDeRhamSol isCompatibleDeRhamFamily_ex5AffineF
      isCompatibleDeRhamFamily_ex5AffineG i⟩

/-- Explicit four-equation functional system for `gdDeRhamSol ex5AffineF ex5AffineG` on $I$. -/
theorem ex5Affine_four_equations (x : unitInterval) :
    let φ := gdDeRhamSol ex5AffineF ex5AffineG
    (1 / 3 : ℝ) * (φ 0 x : ℝ) = (φ 0 (ex5AffineF 0 0 x) : ℝ) ∧
      (2 / 3 : ℝ) * (φ 1 x : ℝ) + 1 / 3 = (φ 0 (ex5AffineF 0 1 x) : ℝ) ∧
      (1 / 4 : ℝ) * (φ 0 x : ℝ) = (φ 1 (ex5AffineF 1 0 x) : ℝ) ∧
      (3 / 4 : ℝ) * (φ 1 x : ℝ) + 1 / 4 = (φ 1 (ex5AffineF 1 1 x) : ℝ) := by
  intro φ
  obtain ⟨h00, h01, h10, h11⟩ := gdDeRhamSol_four_equations
    isCompatibleDeRhamFamily_ex5AffineF isCompatibleDeRhamFamily_ex5AffineG
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val (h00 x); rw [coe_ex5AffineG_zero_zero] at h; linarith
  · have h := congrArg Subtype.val (h01 x); rw [coe_ex5AffineG_zero_one] at h; linarith
  · have h := congrArg Subtype.val (h10 x); rw [coe_ex5AffineG_one_zero] at h; linarith
  · have h := congrArg Subtype.val (h11 x); rw [coe_ex5AffineG_one_one] at h; linarith

/-- Piecewise functional equations on $[0, 1/2]$ for `gdDeRhamSol ex5AffineF ex5AffineG`:
$\varphi_0(x) = \frac{1}{3}\varphi_0(2x)$ and $\varphi_1(x) = \frac{1}{4}\varphi_0(2x)$. -/
theorem ex5Affine_piecewise_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    let φ := gdDeRhamSol ex5AffineF ex5AffineG
    let u : unitInterval := ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
    (φ 0 x : ℝ) = (1 / 3 : ℝ) * (φ 0 u : ℝ) ∧ (φ 1 x : ℝ) = (1 / 4 : ℝ) * (φ 0 u : ℝ) := by
  intro φ u
  have hu0 : ex5AffineF 0 0 u = x := Subtype.ext (by simp [u])
  have hu1 : ex5AffineF 1 0 u = x := Subtype.ext (by simp [u])
  obtain ⟨e00, _, e10, _⟩ := ex5Affine_four_equations u
  exact ⟨by rw [← hu0]; exact e00.symm, by rw [← hu1]; exact e10.symm⟩

/-- Piecewise functional equations on $[1/2, 1]$ for `gdDeRhamSol ex5AffineF ex5AffineG`:
$\varphi_0(x) = \frac{2}{3}\varphi_1(2x - 1) + \frac{1}{3}$ and
$\varphi_1(x) = \frac{3}{4}\varphi_1(2x - 1) + \frac{1}{4}$. -/
theorem ex5Affine_piecewise_half_le {x : unitInterval} (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    let φ := gdDeRhamSol ex5AffineF ex5AffineG
    let v : unitInterval := ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩
    (φ 0 x : ℝ) = (2 / 3 : ℝ) * (φ 1 v : ℝ) + 1 / 3 ∧
      (φ 1 x : ℝ) = (3 / 4 : ℝ) * (φ 1 v : ℝ) + 1 / 4 := by
  intro φ v
  have hv0 : ex5AffineF 0 1 v = x := Subtype.ext (by simp [v])
  have hv1 : ex5AffineF 1 1 v = x := Subtype.ext (by simp [v])
  obtain ⟨_, e01, _, e11⟩ := ex5Affine_four_equations v
  exact ⟨by rw [← hv0]; exact e01.symm, by rw [← hv1]; exact e11.symm⟩

/-- Graph-directed attractor identity for the affine system (`ex5AffineF`, `ex5AffineG`). -/
theorem gdAttractor_ex5Affine_eq_range (i : Fin 2) :
    gdAttractor
        (Metric.isNormalSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isRegularSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
        (fun _ : Fin 2 ↦ ⟨0, ⟨()⟩⟩)
        (fun _ _ (_ : Unit) ↦ isRightContComparison_const_mul (c := 3 / 4)
          (by norm_num) (by norm_num))
        (fun a b (_ : Unit) ↦ isSemimetricPhiContraction_gdDeRhamPlanarMap
          isCompatibleDeRhamFamily_ex5AffineF isCompatibleDeRhamFamily_ex5AffineG a b) i =
      range (fun x : unitInterval ↦ (x, gdDeRhamSol ex5AffineF ex5AffineG i x)) :=
  gdAttractor_gdDeRhamPlanarMap_eq_range _ isCompatibleDeRhamFamily_ex5AffineF
    isCompatibleDeRhamFamily_ex5AffineG i

/-- Non-affine Minkowski question-mark-type family on $I$: $g_{0, 0}(x) = x / 3$,
$g_{0, 1}(x) = (2x + 1) / 3$, $g_{1, 0}(x) = x / (x + 1)$, and $g_{1, 1}(x) = 1 / (2 - x)$. -/
noncomputable def ex5MinkowskiG : Fin 2 → Fin 2 → unitInterval → unitInterval :=
  fun i j x ↦
    if i = 0 then ex5AffineG 0 j x
    else if j = 0 then
      ⟨(x : ℝ) / ((x : ℝ) + 1),
        unitInterval.div_mem x.2.1 (by linarith [x.2.1]) (by linarith)⟩
    else
      ⟨1 / (2 - (x : ℝ)),
        unitInterval.div_mem zero_le_one (by linarith [x.2.2]) (by linarith [x.2.2])⟩

@[simp, grind =]
lemma coe_ex5MinkowskiG_zero_zero (x : unitInterval) :
    (ex5MinkowskiG 0 0 x : ℝ) = (x : ℝ) / 3 := by simp [ex5MinkowskiG]

@[simp, grind =]
lemma coe_ex5MinkowskiG_zero_one (x : unitInterval) :
    (ex5MinkowskiG 0 1 x : ℝ) = (2 * (x : ℝ) + 1) / 3 := by simp [ex5MinkowskiG]

@[simp, grind =]
lemma coe_ex5MinkowskiG_one_zero (x : unitInterval) :
    (ex5MinkowskiG 1 0 x : ℝ) = (x : ℝ) / ((x : ℝ) + 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5MinkowskiG, h10]

@[simp, grind =]
lemma coe_ex5MinkowskiG_one_one (x : unitInterval) :
    (ex5MinkowskiG 1 1 x : ℝ) = 1 / (2 - (x : ℝ)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [ex5MinkowskiG, h10]

/-- Common comparison function $\varphi(t) = \max\bigl((2 / 3) t,\, t / (t + 1)\bigr)$ for
`ex5AffineF` and `ex5MinkowskiG`. -/
noncomputable def ex5MinkowskiComparison (t : ℝ) : ℝ :=
  max ((2 / 3 : ℝ) * t) (ratComparison t)

lemma ex5MinkowskiComparison_def (t : ℝ) :
    ex5MinkowskiComparison t = max ((2 / 3 : ℝ) * t) (ratComparison t) := rfl

@[simp, grind =]
lemma ex5MinkowskiComparison_apply (t : ℝ) :
    ex5MinkowskiComparison t = max ((2 / 3 : ℝ) * t) (ratComparison t) := rfl

/-- `ex5MinkowskiComparison` is a right-continuous comparison function. -/
theorem isRightContComparison_ex5MinkowskiComparison :
    IsRightContComparison ex5MinkowskiComparison :=
  IsRightContComparison.sup (isRightContComparison_const_mul (by norm_num) (by norm_num))
    isRightContComparison_ratComparison

/-- `ex5AffineF` is a compatible family with comparison function `ex5MinkowskiComparison`. -/
theorem isCompatibleDeRhamFamily_ex5Minkowski_F :
    IsCompatibleDeRhamFamily ex5MinkowskiComparison ex5AffineF := by
  have h23 := isCompatible_ex5AffineF_of_const (c := 2 / 3) (by norm_num) (by norm_num)
  rw [isCompatibleDeRhamFamily_iff]
  refine ⟨h23.strictMono, fun i j ↦ ?_, fun i ↦ ⟨h23.map_zero_zero i,
    h23.map_zero_one_eq_map_one_zero i, h23.map_one_one i⟩⟩
  rw [isPhiContraction_iff]
  exact ⟨isRightContComparison_ex5MinkowskiComparison.isComparisonFunction, fun x y ↦
    le_trans ((h23.isPhiContraction i j).dist_le x y) (le_max_left _ _)⟩

/-- `ex5MinkowskiG` is a compatible family with comparison function `ex5MinkowskiComparison`. -/
theorem isCompatibleDeRhamFamily_ex5MinkowskiG :
    IsCompatibleDeRhamFamily ex5MinkowskiComparison ex5MinkowskiG := by
  rw [isCompatibleDeRhamFamily_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
        · intro x y hxy; rw [← Subtype.coe_lt_coe] at hxy ⊢; simp; linarith
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · intro x y hxy
        rw [← Subtype.coe_lt_coe] at hxy ⊢
        rw [coe_ex5MinkowskiG_one_zero, coe_ex5MinkowskiG_one_zero,
          div_lt_div_iff₀ (by linarith [x.2.1]) (by linarith [y.2.1])]
        nlinarith
      · intro x y hxy
        rw [← Subtype.coe_lt_coe] at hxy ⊢
        rw [coe_ex5MinkowskiG_one_one, coe_ex5MinkowskiG_one_one]
        exact one_div_lt_one_div_of_lt (by linarith [y.2.2]) (by linarith)
  · rw [isPhiContraction_iff]
    refine ⟨isRightContComparison_ex5MinkowskiComparison.isComparisonFunction, fun x y ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · refine le_trans ?_ (le_max_left _ (ratComparison (dist x y)))
        simp only [Subtype.dist_eq, Real.dist_eq, coe_ex5MinkowskiG_zero_zero]
        refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [le_abs_self ((x : ℝ) - y),
          neg_le_abs ((x : ℝ) - y), abs_nonneg ((x : ℝ) - y)]
      · refine le_trans ?_ (le_max_left _ (ratComparison (dist x y)))
        simp only [Subtype.dist_eq, Real.dist_eq, coe_ex5MinkowskiG_zero_one]
        refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [le_abs_self ((x : ℝ) - y),
          neg_le_abs ((x : ℝ) - y), abs_nonneg ((x : ℝ) - y)]
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · refine le_trans ?_ (le_max_right ((2 / 3 : ℝ) * dist x y) _)
        have heq : ∀ z : unitInterval, (ex5MinkowskiG 1 0 z : ℝ) = absDivMap (z : ℝ) := fun z ↦ by
          rw [coe_ex5MinkowskiG_one_zero, absDivMap_apply, abs_of_nonneg z.2.1]
        rw [Subtype.dist_eq, heq x, heq y, ratComparison_apply]
        simpa only [Subtype.dist_eq] using dist_absDivMap_le (x : ℝ) (y : ℝ)
      · refine le_trans ?_ (le_max_right ((2 / 3 : ℝ) * dist x y) _)
        have hsym : ∀ z : unitInterval,
            (ex5MinkowskiG 1 1 z : ℝ) = 1 - absDivMap (1 - (z : ℝ)) := fun z ↦ by
          have hden1 : 2 - (z : ℝ) ≠ 0 := by linarith [z.2.2]
          have hden2 : 1 - (z : ℝ) + 1 ≠ 0 := by linarith [z.2.2]
          rw [coe_ex5MinkowskiG_one_one, absDivMap_apply,
            abs_of_nonneg (unitInterval.one_sub_nonneg z)]
          field_simp
          ring
        have hd_sym : dist (1 - (x : ℝ)) (1 - (y : ℝ)) = dist x y := by
          simp only [Subtype.dist_eq, Real.dist_eq]
          rw [show (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - y) by ring, abs_neg]
        rw [Subtype.dist_eq, Real.dist_eq, hsym x, hsym y,
          show (1 - absDivMap (1 - (x : ℝ))) - (1 - absDivMap (1 - (y : ℝ))) =
            -(absDivMap (1 - (x : ℝ)) - absDivMap (1 - (y : ℝ))) by ring,
          abs_neg, ← Real.dist_eq, ratComparison_apply, ← hd_sym]
        exact dist_absDivMap_le (1 - (x : ℝ)) (1 - (y : ℝ))
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
          norm_num [ex5MinkowskiG, ex5AffineG, h10]

/-- Strict monotonicity and continuity of the non-affine Minkowski question-mark-type solution pair
$\psi_i = \mathrm{gdDeRhamSol}\;\mathrm{ex5AffineF}\;\mathrm{ex5MinkowskiG}\;i$. -/
theorem strictMono_and_continuous_gdDeRhamSol_ex5Minkowski (i : Fin 2) :
    StrictMono (gdDeRhamSol ex5AffineF ex5MinkowskiG i) ∧
      Continuous (gdDeRhamSol ex5AffineF ex5MinkowskiG i) :=
  ⟨strictMono_gdDeRhamSol isCompatibleDeRhamFamily_ex5Minkowski_F
      isCompatibleDeRhamFamily_ex5MinkowskiG i,
    continuous_gdDeRhamSol isCompatibleDeRhamFamily_ex5Minkowski_F
      isCompatibleDeRhamFamily_ex5MinkowskiG i⟩

/-- Explicit four-equation functional system for `gdDeRhamSol ex5AffineF ex5MinkowskiG` on $I$. -/
theorem ex5Minkowski_four_equations (x : unitInterval) :
    let ψ := gdDeRhamSol ex5AffineF ex5MinkowskiG
    (1 / 3 : ℝ) * (ψ 0 x : ℝ) = (ψ 0 (ex5AffineF 0 0 x) : ℝ) ∧
      (2 / 3 : ℝ) * (ψ 1 x : ℝ) + 1 / 3 = (ψ 0 (ex5AffineF 0 1 x) : ℝ) ∧
      (ψ 0 x : ℝ) / ((ψ 0 x : ℝ) + 1) = (ψ 1 (ex5AffineF 1 0 x) : ℝ) ∧
      1 / (2 - (ψ 1 x : ℝ)) = (ψ 1 (ex5AffineF 1 1 x) : ℝ) := by
  intro ψ
  obtain ⟨h00, h01, h10, h11⟩ := gdDeRhamSol_four_equations
    isCompatibleDeRhamFamily_ex5Minkowski_F isCompatibleDeRhamFamily_ex5MinkowskiG
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg Subtype.val (h00 x); rw [coe_ex5MinkowskiG_zero_zero] at h; linarith
  · have h := congrArg Subtype.val (h01 x); rw [coe_ex5MinkowskiG_zero_one] at h; linarith
  · simpa only [coe_ex5MinkowskiG_one_zero] using congrArg Subtype.val (h10 x)
  · simpa only [coe_ex5MinkowskiG_one_one] using congrArg Subtype.val (h11 x)

/-- Piecewise functional equations on $[0, 1/2]$ for `gdDeRhamSol ex5AffineF ex5MinkowskiG`:
$\psi_0(x) = \frac{1}{3}\psi_0(2x)$ and $\psi_1(x) = \frac{\psi_0(2x)}{\psi_0(2x) + 1}$. -/
theorem ex5Minkowski_piecewise_le_half {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    let ψ := gdDeRhamSol ex5AffineF ex5MinkowskiG
    let u : unitInterval := ⟨2 * (x : ℝ), ⟨by linarith [x.2.1], by linarith⟩⟩
    (ψ 0 x : ℝ) = (1 / 3 : ℝ) * (ψ 0 u : ℝ) ∧
      (ψ 1 x : ℝ) = (ψ 0 u : ℝ) / ((ψ 0 u : ℝ) + 1) := by
  intro ψ u
  have hu0 : ex5AffineF 0 0 u = x := Subtype.ext (by simp [u])
  have hu1 : ex5AffineF 1 0 u = x := Subtype.ext (by simp [u])
  obtain ⟨e00, _, e10, _⟩ := ex5Minkowski_four_equations u
  exact ⟨by rw [← hu0]; exact e00.symm, by rw [← hu1]; exact e10.symm⟩

/-- Piecewise functional equations on $[1/2, 1]$ for `gdDeRhamSol ex5AffineF ex5MinkowskiG`:
$\psi_0(x) = \frac{2}{3}\psi_1(2x - 1) + \frac{1}{3}$ and
$\psi_1(x) = \frac{1}{2 - \psi_1(2x - 1)}$. -/
theorem ex5Minkowski_piecewise_half_le {x : unitInterval} (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    let ψ := gdDeRhamSol ex5AffineF ex5MinkowskiG
    let v : unitInterval := ⟨2 * (x : ℝ) - 1, ⟨by linarith, by linarith [x.2.2]⟩⟩
    (ψ 0 x : ℝ) = (2 / 3 : ℝ) * (ψ 1 v : ℝ) + 1 / 3 ∧
      (ψ 1 x : ℝ) = 1 / (2 - (ψ 1 v : ℝ)) := by
  intro ψ v
  have hv0 : ex5AffineF 0 1 v = x := Subtype.ext (by simp [v])
  have hv1 : ex5AffineF 1 1 v = x := Subtype.ext (by simp [v])
  obtain ⟨_, e01, _, e11⟩ := ex5Minkowski_four_equations v
  exact ⟨by rw [← hv0]; exact e01.symm, by rw [← hv1]; exact e11.symm⟩

/-- Graph-directed attractor identity for the non-affine Minkowski question-mark-type system
(`ex5AffineF`, `ex5MinkowskiG`). -/
theorem gdAttractor_ex5Minkowski_eq_range (i : Fin 2) :
    gdAttractor
        (Metric.isNormalSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isRegularSemimetric_dist (unitInterval × unitInterval))
        (_root_.Metric.isSemimetricComplete_dist_iff_completeSpace.mpr inferInstance)
        (fun _ : Fin 2 ↦ ⟨0, ⟨()⟩⟩)
        (fun _ _ (_ : Unit) ↦ isRightContComparison_ex5MinkowskiComparison)
        (fun a b (_ : Unit) ↦ isSemimetricPhiContraction_gdDeRhamPlanarMap
          isCompatibleDeRhamFamily_ex5Minkowski_F isCompatibleDeRhamFamily_ex5MinkowskiG a b) i =
      range (fun x : unitInterval ↦ (x, gdDeRhamSol ex5AffineF ex5MinkowskiG i x)) :=
  gdAttractor_gdDeRhamPlanarMap_eq_range isRightContComparison_ex5MinkowskiComparison
    isCompatibleDeRhamFamily_ex5Minkowski_F isCompatibleDeRhamFamily_ex5MinkowskiG i

end Examples

end Dynamics

end Papers.arxiv_2503_23423

