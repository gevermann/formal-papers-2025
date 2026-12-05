module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi, Chengjie Yu, "Sharp
   Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393, https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntCuboid
public import PaperLib.Combinatorics.SimpleGraph.OneForm

/-!
# Edge Enumeration and Discrete Differential $L^p$ Decomposition on Integer Lattices

This module formalizes the canonical unit-step edge parameterization of the nearest-neighbor
integer lattice graph `SimpleGraph.intLatticeGraph` on $\mathbb{Z}^n$ (`Fin n → ℤ`), the
resulting $L^p$ decomposition $\|df\|_p = (\sum_{i=1}^n \|\partial_i f\|_p^p)^{1/p}$ for
finitely supported functions $f : \mathbb{Z}^n \to \mathbb{R}$, and the $L^1$ edge-boundary
specialization $\|d\mathbf{1}_A\|_1 = |\partial A|$ for finite subsets
$A \subseteq \mathbb{Z}^n$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_00393.intLatticeGraph_adj_add_single_one`: adjacency of $z$ and
  $z + e_i$ in `SimpleGraph.intLatticeGraph`.
- `Papers.arxiv_2511_00393.intLatticeGraph_edgeSet_eq`: characterization of the edge set
  $E(\mathbb{Z}^n)$ as undirected pairs $\{z, z + e_i\}$.
- `Papers.arxiv_2511_00393.intLatticeEdge_bijective`: bijectivity of
  $(z, i) \mapsto \{z, z + e_i\}$ onto `(SimpleGraph.intLatticeGraph n).edgeSet`.
- `Papers.arxiv_2511_00393.intLatticeEdgeEquiv`: canonical bijection
  $(\mathbb{Z}^n \times \mathrm{Fin}\,n) \simeq E(\mathbb{Z}^n)$, with definitional API lemmas
  `Papers.arxiv_2511_00393.intLatticeEdgeEquiv_def` and
  `Papers.arxiv_2511_00393.intLatticeEdgeEquiv_apply_coe`.
- `Papers.arxiv_2511_00393.oneFormLpNorm_graphDiff_intLatticeGraph`: $L^p$ decomposition
  $\|df\|_p = (\sum_{i=1}^n \|\partial_i f\|_p^p)^{1/p}$ for $p > 0$ and finitely supported
  $f : \mathbb{Z}^n \to \mathbb{R}$.
- `Papers.arxiv_2511_00393.oneFormLpNorm_one_graphDiff_intLatticeGraph`: specialization at
  $p = 1$, $\|df\|_1 = \sum_{i=1}^n \|\partial_i f\|_1$.
- `Papers.arxiv_2511_00393.oneFormLpNorm_one_graphDiff_indicator_intLatticeGraph`: boundary
  perimeter identity $\|d\mathbf{1}_A\|_1 = |\partial A|$ for finite $A \subseteq \mathbb{Z}^n$.

## Source correspondence

Yongjie Shi and Chengjie Yu, *Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev
inequality on integer lattices*, `arXiv:2511.00393v1`
(`Sharp-Gagliardo-Nirenberg-2025-10-30.tex`, Section 2, lines 208–211 and 227–231):
- Edge set $E(\mathbb{Z}^n) = \{\{z, z + e_i\} \mid z \in \mathbb{Z}^n,\ i = 1, \dots, n\}$
  (lines 208–211): `intLatticeGraph_adj_add_single_one`, `intLatticeGraph_edgeSet_eq`,
  `intLatticeEdge_bijective`, `intLatticeEdgeEquiv`, `intLatticeEdgeEquiv_def`,
  `intLatticeEdgeEquiv_apply_coe`.
- Discrete differential $L^p$ identity $\|df\|_p = (\sum_{i=1}^n \|\partial_i f\|_p^p)^{1/p}$
  and edge-boundary indicator formula $\|d\mathbf{1}_A\|_1 = |\partial A|$ (lines 227–231):
  `oneFormLpNorm_graphDiff_intLatticeGraph`, `oneFormLpNorm_one_graphDiff_intLatticeGraph`,
  `oneFormLpNorm_one_graphDiff_indicator_intLatticeGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00393

open scoped ENNReal
open Combinatorics.Grid SimpleGraph

/-- Every lattice point $z \in \mathbb{Z}^n$ is adjacent to $z + e_i$ in
`SimpleGraph.intLatticeGraph`. -/
lemma intLatticeGraph_adj_add_single_one {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    (intLatticeGraph n).Adj z (z + Pi.single i 1) :=
  intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i, fun _ hj ↦ by simp [hj], by simp⟩

/-- Explicit description of the edge set $E(\mathbb{Z}^n)$ of `SimpleGraph.intLatticeGraph`:
every undirected lattice edge has the form $\{z, z + e_i\}$ for some $z \in \mathbb{Z}^n$ and
$i : \mathrm{Fin}\,n$. -/
theorem intLatticeGraph_edgeSet_eq (n : ℕ) :
    (intLatticeGraph n).edgeSet =
      {e | ∃ (z : Fin n → ℤ) (i : Fin n), e = s(z, z + Pi.single i 1)} := by
  ext e; refine Sym2.ind (fun x y ↦ ?_) e
  rw [mem_edgeSet, intLatticeGraph_adj_iff_exists_unique_coord, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, heq, habs⟩
    have hcases : x i - y i = 1 ∨ x i - y i = -1 := by
      simp only [← Int.natCast_natAbs] at habs; omega
    rcases hcases with h1 | h2
    · refine ⟨y, i, ?_⟩; rw [Sym2.eq_swap]; congr 1; ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, heq j hj]
    · refine ⟨x, i, ?_⟩; congr 1; ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj, (heq j hj).symm]
  · rintro ⟨z, i, heq⟩
    have hadj := intLatticeGraph_adj_add_single_one z i
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    · exact intLatticeGraph_adj_iff_exists_unique_coord.mp hadj.symm

/-- Bijectivity of $(z, i) \mapsto \{z, z + e_i\}$ onto `SimpleGraph.intLatticeGraph` edges. -/
lemma intLatticeEdge_bijective (n : ℕ) :
    Function.Bijective
      (fun p : (Fin n → ℤ) × Fin n ↦
        (⟨s(p.1, p.1 + Pi.single p.2 1),
          (intLatticeGraph n).mem_edgeSet.mpr (intLatticeGraph_adj_add_single_one p.1 p.2)⟩ :
          (intLatticeGraph n).edgeSet)) := by
  constructor
  · rintro ⟨z, i⟩ ⟨w, j⟩ hEq
    have hsym : (s(z, z + Pi.single i 1) : Sym2 (Fin n → ℤ)) = s(w, w + Pi.single j 1) :=
      congrArg Subtype.val hEq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, hadd⟩ | ⟨hzw, hwz⟩
    · have hi := congr_fun (add_left_cancel hadd) i
      have hij : i = j := by by_contra hne; simp [hne] at hi
      subst hij; rfl
    · have hi := congr_fun hwz i
      have hj := congr_fun hzw i
      simp only [Pi.add_apply, Pi.single_eq_same] at hi hj
      have h0 : (Pi.single j (1 : ℤ) : Fin n → ℤ) i + 1 = 0 := by omega
      by_cases hij : i = j
      · subst hij; simp at h0
      · simp [hij] at h0
  · rintro ⟨e, he⟩
    rw [intLatticeGraph_edgeSet_eq] at he
    rcases he with ⟨z, i, rfl⟩; exact ⟨(z, i), rfl⟩

/-- Canonical bijection $(\mathbb{Z}^n \times \mathrm{Fin}\,n) \simeq E(\mathbb{Z}^n)$
parameterizing each undirected edge of `SimpleGraph.intLatticeGraph` uniquely as
$\{z, z + e_i\}$. -/
@[expose] noncomputable def intLatticeEdgeEquiv (n : ℕ) :
    (Fin n → ℤ) × Fin n ≃ (intLatticeGraph n).edgeSet :=
  Equiv.ofBijective _ (intLatticeEdge_bijective n)

/-- Definitional expansion of `Papers.arxiv_2511_00393.intLatticeEdgeEquiv`. -/
lemma intLatticeEdgeEquiv_def (n : ℕ) :
    intLatticeEdgeEquiv n = Equiv.ofBijective _ (intLatticeEdge_bijective n) := rfl

/-- Evaluation of `Papers.arxiv_2511_00393.intLatticeEdgeEquiv` at `(z, i)` in
`Sym2 (Fin n → ℤ)`. -/
@[simp, grind =]
lemma intLatticeEdgeEquiv_apply_coe {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    (intLatticeEdgeEquiv n (z, i) : Sym2 (Fin n → ℤ)) = s(z, z + Pi.single i 1) := rfl

/-- Decomposition $\|df\|_p = (\sum_{i=1}^n \|\partial_i f\|_p^p)^{1/p}$ for $p > 0$ and any
finitely supported function $f : \mathbb{Z}^n \to \mathbb{R}$ on `SimpleGraph.intLatticeGraph`. -/
theorem oneFormLpNorm_graphDiff_intLatticeGraph {n : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite) :
    (intLatticeGraph n).oneFormLpNorm p ((intLatticeGraph n).graphDiff f) =
      (∑ i : Fin n,
        MeasureTheory.lpNorm (latticePartial i f) (ENNReal.ofReal p)
          MeasureTheory.Measure.count ^ p) ^ (1 / p) := by
  classical
  let S₀ : Finset (Fin n → ℤ) :=
    hf.toFinset ∪ Finset.univ.biUnion fun i : Fin n ↦
      hf.toFinset.image fun w ↦ w - Pi.single i 1
  have hsupp_part : ∀ i : Fin n, (latticePartial i f).support ⊆ ↑S₀ := fun i z hz ↦ by
    rw [Function.mem_support, latticePartial_apply, sub_ne_zero] at hz
    rw [Finset.mem_coe]
    by_cases hfz : f z = 0
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finset.mem_image.mpr ⟨z + Pi.single i 1,
        hf.mem_toFinset.mpr (Function.mem_support.mpr fun h1 ↦ hz (h1.trans hfz.symm)), by simp⟩
    · exact Finset.mem_union_left _ (hf.mem_toFinset.mpr (Function.mem_support.mpr hfz))
  let E₀ : Finset (intLatticeGraph n).edgeSet :=
    (S₀ ×ˢ (Finset.univ : Finset (Fin n))).map (intLatticeEdgeEquiv n).toEmbedding
  have hedge_eval : ∀ (z : Fin n → ℤ) (i : Fin n),
      (intLatticeGraph n).oneFormEdgeAbs ((intLatticeGraph n).graphDiff f)
        (intLatticeEdgeEquiv n (z, i)) =
        |latticePartial i f z| := fun z i ↦ by
    have hmem : s(z, z + Pi.single i 1) ∈ (intLatticeGraph n).edgeSet :=
      (intLatticeGraph n).mem_edgeSet.mpr (intLatticeGraph_adj_add_single_one z i)
    have heq_sub : intLatticeEdgeEquiv n (z, i) = ⟨s(z, z + Pi.single i 1), hmem⟩ :=
      Subtype.ext (intLatticeEdgeEquiv_apply_coe z i)
    rw [heq_sub, oneFormEdgeAbs_graphDiff_mk, latticePartial_apply]
  have hsupp_edge :
      ((intLatticeGraph n).oneFormEdgeAbs ((intLatticeGraph n).graphDiff f)).support ⊆ ↑E₀ := by
    intro e he
    obtain ⟨⟨z, i⟩, rfl⟩ := (intLatticeEdgeEquiv n).surjective e
    rw [Function.mem_support, hedge_eval, abs_ne_zero] at he
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨(z, i),
      Finset.mem_product.mpr ⟨hsupp_part i (Function.mem_support.mpr he), Finset.mem_univ i⟩, rfl⟩)
  rw [(intLatticeGraph n).oneFormLpNorm_eq_sum_rpow_of_support_subset hp hsupp_edge,
    Finset.sum_map, Finset.sum_product_right]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lpNorm_count_rpow_eq_sum hp (hsupp_part i)]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [hedge_eval]

/-- At $p = 1$, $\|df\|_1 = \sum_{i=1}^n \|\partial_i f\|_1$ for any finitely supported function
$f : \mathbb{Z}^n \to \mathbb{R}$ on `SimpleGraph.intLatticeGraph`. -/
theorem oneFormLpNorm_one_graphDiff_intLatticeGraph {n : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) :
    (intLatticeGraph n).oneFormLpNorm 1 ((intLatticeGraph n).graphDiff f) =
      ∑ i : Fin n,
        MeasureTheory.lpNorm (latticePartial i f) 1 MeasureTheory.Measure.count := by
  simpa using oneFormLpNorm_graphDiff_intLatticeGraph zero_lt_one hf

/-- Specialization of `SimpleGraph.oneFormLpNorm_one_graphDiff_indicator_eq_ncard_edgeBoundarySet`
to `SimpleGraph.intLatticeGraph`: $\|d\mathbf{1}_A\|_1 = |\partial A|$ for any finite set
$A \subseteq \mathbb{Z}^n$. -/
theorem oneFormLpNorm_one_graphDiff_indicator_intLatticeGraph {n : ℕ}
    {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    (intLatticeGraph n).oneFormLpNorm 1
      ((intLatticeGraph n).graphDiff (A.indicator (1 : (Fin n → ℤ) → ℝ))) =
      (((intLatticeGraph n).edgeBoundarySet A).ncard : ℝ) :=
  (intLatticeGraph n).oneFormLpNorm_one_graphDiff_indicator_eq_ncard_edgeBoundarySet hA

end Papers.arxiv_2511_00393
