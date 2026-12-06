module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan-Cristian Anghelina, Radu Miculescu,
   Alexandru Mihail, "The canonical projection associated with a mixed possibly infinite
   iterated function system", arXiv:2505.10688, https://arxiv.org/abs/2505.10688. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.DiscreteNat.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.InfiniteProjection
public import PaperLib.Dynamics.IteratedFunctionSystem.Infinite
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Preliminaries for Mixed Possibly Infinite Iterated Function Systems

This module formalizes Section 2 (Preliminaries) of Bogdan-Cristian Anghelina, Radu Miculescu,
and Alexandru Mihail, *"The canonical projection associated with a mixed possibly infinite iterated
function system"* (`arXiv:2505.10688`), reusing the canonical `PaperLib` foundations in
`PaperLib.Dynamics.IteratedFunctionSystem.DiscreteNat.Basic`:

1. **Generalized pigeonhole principle**: `pigeonhole_fin_sum` and `pigeonhole_floor_succ`.
2. **Code space $\Lambda(I)$ and the 1-indexed Baire metric**: `CodeSpace`, `FiniteWord`,
   `codePrefix`, `codeConcat`, `tau`, `wordMap`, `baireDist1`, and the exact scaling identity
   `baireDist1_eq_half_mul_piNatDist` relating 1-indexed Baire distance to `PiNat.metricSpace`.
3. **Hausdorff-Pompeiu metric results**: closure invariance and indexed-union bounds for the
   asymmetric Hausdorff distance (`remark_2_1_i`, `remark_2_1_ii_edist`, `remark_2_1_ii`) and
   symmetric Hausdorff distance (`prop_2_2_i`, `prop_2_2_ii`, `prop_2_2_iii`,
   `prop_2_2_iii_closedBoundeds`), completeness and sequential limit characterization of
   `Metric.ClosedBoundeds X` (`prop_2_4_completeSpace`, `prop_2_4_limit_mem`, `prop_2_4`), the
   counterexample `prop_2_5_counterexample` on `DiscreteNat` showing that decreasing closed-bounded
   intersections need not converge in Hausdorff distance, and the sharp repaired theorems
   `prop_2_5_repaired_diam` and `prop_2_5_repaired_compact`.
4. **Possibly infinite iterated function systems (IIFS)**: `IsIIFS`, `isIIFS_iff`,
   `isIIFS_iff_nonempty`, `fractalOp`, the operator Lipschitz bounds `remark_2_7_eLipschitz` and
   `remark_2_7_lipschitzSeminorm`, iterated word-union representation `prop_2_8`, and the canonical
   attractor and symbolic projection theorems `thm_2_9_attractor`, `thm_2_9_a`,
   `thm_2_9_a_one_indexed`, `thm_2_9_b`, `thm_2_9_c_continuous`, `thm_2_9_c_continuous_subtype`,
   `thm_2_9_c_i`, and `thm_2_9_c_ii`.

## Main declarations

- `Papers.arxiv_2505_10688.pigeonhole_fin_sum`,
  `Papers.arxiv_2505_10688.pigeonhole_floor_succ`
- `Papers.arxiv_2505_10688.CodeSpace`, `Papers.arxiv_2505_10688.CodeSpace.toSeq`,
  `Papers.arxiv_2505_10688.CodeSpace.ofSeq`,
  `Papers.arxiv_2505_10688.CodeSpace.toSeq_injective`,
  `Papers.arxiv_2505_10688.FiniteWord`,
  `Papers.arxiv_2505_10688.codePrefix`, `Papers.arxiv_2505_10688.codeConcat`,
  `Papers.arxiv_2505_10688.tau`, `Papers.arxiv_2505_10688.wordMap`,
  `Papers.arxiv_2505_10688.baireDist1`,
  `Papers.arxiv_2505_10688.firstDiff_add_one_eq_sInf`,
  `Papers.arxiv_2505_10688.baireDist1_eq_half_mul_piNatDist`,
  `Papers.arxiv_2505_10688.continuous_codeSpace_to_piNat`
- `Papers.arxiv_2505_10688.remark_2_1_i`, `Papers.arxiv_2505_10688.remark_2_1_ii_edist`,
  `Papers.arxiv_2505_10688.remark_2_1_ii`,
  `Papers.arxiv_2505_10688.hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded`,
  `Papers.arxiv_2505_10688.prop_2_2_i`, `Papers.arxiv_2505_10688.prop_2_2_ii`,
  `Papers.arxiv_2505_10688.prop_2_2_iii`,
  `Papers.arxiv_2505_10688.prop_2_2_iii_closedBoundeds`,
  `Papers.arxiv_2505_10688.prop_2_4_completeSpace`,
  `Papers.arxiv_2505_10688.prop_2_4_limit_mem`, `Papers.arxiv_2505_10688.prop_2_4`,
  `Papers.arxiv_2505_10688.DiscreteNat`,
  `Papers.arxiv_2505_10688.prop_2_5_counterexample`,
  `Papers.arxiv_2505_10688.not_prop_2_5_literal`,
  `Papers.arxiv_2505_10688.prop_2_5_repaired_diam`,
  `Papers.arxiv_2505_10688.prop_2_5_repaired_compact`
- `Papers.arxiv_2505_10688.IsIIFS`, `Papers.arxiv_2505_10688.isIIFS_iff`,
  `Papers.arxiv_2505_10688.isIIFS_iff_nonempty`, `Papers.arxiv_2505_10688.fractalOp`,
  `Papers.arxiv_2505_10688.remark_2_7_eLipschitz`,
  `Papers.arxiv_2505_10688.remark_2_7_isLipschitz`,
  `Papers.arxiv_2505_10688.remark_2_7_lipschitzSeminorm`,
  `Papers.arxiv_2505_10688.prop_2_8`,
  `Papers.arxiv_2505_10688.isLipschitz_of_iSup_eLipschitzConst_lt_one`,
  `Papers.arxiv_2505_10688.isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one`,
  `Papers.arxiv_2505_10688.sup_eLipschitzConst_lt_one_iff_isHyperbolicIFS`,
  `Papers.arxiv_2505_10688.sup_lipschitzSeminorm_lt_one_iff`,
  `Papers.arxiv_2505_10688.iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm`,
  `Papers.arxiv_2505_10688.iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith`,
  `Papers.arxiv_2505_10688.attractor`, `Papers.arxiv_2505_10688.canonicalProj`,
  `Papers.arxiv_2505_10688.thm_2_9_attractor`, `Papers.arxiv_2505_10688.thm_2_9_a`,
  `Papers.arxiv_2505_10688.thm_2_9_a_one_indexed`, `Papers.arxiv_2505_10688.thm_2_9_b`,
  `Papers.arxiv_2505_10688.thm_2_9_c_continuous`,
  `Papers.arxiv_2505_10688.thm_2_9_c_continuous_subtype`,
  `Papers.arxiv_2505_10688.thm_2_9_c_i`, `Papers.arxiv_2505_10688.thm_2_9_c_ii`

## Source correspondence

- Generalized pigeonhole principle (`Code_space_of_mIIFS.tex`, lines 141–148):
  `pigeonhole_fin_sum`, `pigeonhole_floor_succ`.
- Code space $\Lambda(I)$ and 1-indexed Baire metric (lines 184–268): `CodeSpace`, `FiniteWord`,
  `codePrefix`, `codeConcat`, `tau`, `wordMap`, `baireDist1`, `firstDiff_add_one_eq_sInf`,
  `baireDist1_eq_half_mul_piNatDist`, `continuous_codeSpace_to_piNat`.
- Remark 2.1 (lines 275–290): `remark_2_1_i`, `remark_2_1_ii_edist`, `remark_2_1_ii`.
- Proposition 2.2 (lines 294–322): `prop_2_2_i`, `prop_2_2_ii`, `prop_2_2_iii`,
  `prop_2_2_iii_closedBoundeds`.
- Definition 2.3 and Proposition 2.4 (lines 330–348): `Metric.ClosedBoundeds`,
  `prop_2_4_completeSpace`, `prop_2_4_limit_mem`, `prop_2_4`.
- Proposition 2.5 (lines 352–359): `prop_2_5_counterexample`, `not_prop_2_5_literal`,
  `prop_2_5_repaired_diam`, `prop_2_5_repaired_compact`.
- Definition 2.6 (lines 367–386): `IsIIFS`, `isIIFS_iff`, `isIIFS_iff_nonempty`, `fractalOp`.
- Remark 2.7 (lines 390–394): `remark_2_7_eLipschitz`, `remark_2_7_lipschitzSeminorm`.
- Proposition 2.8 (lines 398–405): `prop_2_8`.
- Theorem 2.9 (lines 409–449): `thm_2_9_attractor`, `thm_2_9_a`, `thm_2_9_a_one_indexed`,
  `thm_2_9_b`, `thm_2_9_c_continuous`, `thm_2_9_c_continuous_subtype`, `thm_2_9_c_i`,
  `thm_2_9_c_ii`.

## Formalization Notes

Section 2 (Proposition 2.5) of `arXiv:2505.10688` asserts that every decreasing sequence
$(A_n)_{n \in \mathbb{N}} \subseteq P_{b,cl}(X)$ satisfies
$\lim_{n \to \infty} h(A_n, \bigcap_{n \in \mathbb{N}} A_n) = 0$ on an arbitrary metric space.
Without an additional compactness or vanishing-diameter assumption, this statement fails even on a
complete bounded discrete metric space with nonempty intersection (`prop_2_5_counterexample`,
`not_prop_2_5_literal`). Sharp sufficient conditions are provided by `prop_2_5_repaired_diam`
(complete metric space with $\mathrm{diam}(A_n) \to 0$) and `prop_2_5_repaired_compact`
($A_0$ compact).
-/

public section

namespace Papers.arxiv_2505_10688

/-! ### 1. Generalized Pigeonhole Principle -/

section Pigeonhole

/-- Generalized pigeonhole principle for `Fin`-indexed sums: if `∑ i : Fin k, a i = S` with
`1 ≤ k` and `1 ≤ S`, then some summand satisfies `(S - 1) / k + 1 ≤ a i`. -/
theorem pigeonhole_fin_sum {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) (a : Fin k → ℕ)
    (hsum : ∑ i : Fin k, a i = S) : ∃ i : Fin k, (S - 1) / k + 1 ≤ a i :=
  Dynamics.pigeonhole_fin_sum hk hS a hsum

/-- Generalized pigeonhole principle: if `N ≥ 1` objects are placed into `k ≥ 1` boxes via
`f : Fin N → Fin k`, then some box `i : Fin k` contains at least `(N - 1) / k + 1` objects. -/
theorem pigeonhole_floor_succ {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (f : Fin N → Fin k) :
    ∃ i : Fin k, (N - 1) / k + 1 ≤ (Finset.univ.filter fun x : Fin N ↦ f x = i).card :=
  Dynamics.pigeonhole_floor_succ hN hk f

end Pigeonhole

/-! ### 2. Code Space $\Lambda(I)$ and 1-Indexed Baire Metric -/

section CodeSpace

open Set Filter
open scoped Topology

/-- The code space $\Lambda(I) = \mathbb{N} \to I$ of infinite words over an alphabet `I`.
In Lean, 0-indexed coordinates `α 0, α 1, ...` represent the 1-indexed sequence
$\alpha_1, \alpha_2, \dots$. -/
abbrev CodeSpace (I : Type*) : Type _ := Dynamics.BaireCodeSpace I

/-- View an element of `CodeSpace I` as a sequence `ℕ → I`. -/
abbrev CodeSpace.toSeq {I : Type*} (α : CodeSpace I) : ℕ → I :=
  Dynamics.BaireCodeSpace.toSeq α

/-- View a sequence `ℕ → I` as an element of `CodeSpace I`. -/
abbrev CodeSpace.ofSeq {I : Type*} (α : ℕ → I) : CodeSpace I :=
  Dynamics.BaireCodeSpace.ofSeq α

/-- Round-trip of `CodeSpace.toSeq` after `CodeSpace.ofSeq`. -/
lemma CodeSpace.toSeq_ofSeq {I : Type*} (α : ℕ → I) : (CodeSpace.ofSeq α).toSeq = α :=
  Dynamics.BaireCodeSpace.toSeq_ofSeq α

/-- Round-trip of `CodeSpace.ofSeq` after `CodeSpace.toSeq`. -/
lemma CodeSpace.ofSeq_toSeq {I : Type*} (α : CodeSpace I) : CodeSpace.ofSeq α.toSeq = α :=
  Dynamics.BaireCodeSpace.ofSeq_toSeq α

/-- `CodeSpace.toSeq` is injective. -/
lemma CodeSpace.toSeq_injective {I : Type*} :
    Function.Injective (CodeSpace.toSeq (I := I)) :=
  Dynamics.BaireCodeSpace.toSeq_injective

/-- Equality of codes is equivalent to equality of their underlying sequences. -/
lemma CodeSpace.toSeq_inj {I : Type*} {α β : CodeSpace I} :
    α.toSeq = β.toSeq ↔ α = β :=
  Dynamics.BaireCodeSpace.toSeq_inj

/-- Finite words over an alphabet `I`. -/
abbrev FiniteWord (I : Type*) := Dynamics.Word I

/-- Prefix truncation of an infinite code `α : CodeSpace I` to its first `m` letters. -/
abbrev codePrefix {I : Type*} (α : CodeSpace I) (m : ℕ) : FiniteWord I :=
  Dynamics.BaireCodeSpace.prefixWord α m

/-- Definitional unfolding of `codePrefix`. -/
lemma codePrefix_def {I : Type*} (α : CodeSpace I) (m : ℕ) :
    codePrefix α m = Dynamics.seqRestrict α m :=
  Dynamics.BaireCodeSpace.prefixWord_def α m

/-- The length-`0` prefix of an infinite code is the empty word. -/
lemma codePrefix_zero {I : Type*} (α : CodeSpace I) : codePrefix α 0 = [] :=
  Dynamics.BaireCodeSpace.prefixWord_zero α

/-- Length of `codePrefix α m`. -/
lemma length_codePrefix {I : Type*} (α : CodeSpace I) (m : ℕ) :
    (codePrefix α m).length = m :=
  Dynamics.BaireCodeSpace.length_prefixWord α m

/-- `codePrefix α m` belongs to the set of length-`m` finite words. -/
lemma codePrefix_mem_wordsOfLength {I : Type*} (α : CodeSpace I) (m : ℕ) :
    codePrefix α m ∈ Dynamics.wordsOfLength I m :=
  Dynamics.BaireCodeSpace.prefixWord_mem_wordsOfLength α m

/-- Appending the next letter extends `codePrefix α n` to `codePrefix α (n + 1)`. -/
lemma codePrefix_succ_append {I : Type*} (α : CodeSpace I) (n : ℕ) :
    codePrefix α (n + 1) = codePrefix α n ++ [α n] :=
  Dynamics.BaireCodeSpace.prefixWord_succ_append α n

/-- Concatenation of a finite word `w : FiniteWord I` with an infinite code `β : CodeSpace I`. -/
abbrev codeConcat {I : Type*} (w : FiniteWord I) (β : CodeSpace I) : CodeSpace I :=
  Dynamics.BaireCodeSpace.concatWord w β

/-- Definitional unfolding of `codeConcat`. -/
lemma codeConcat_def {I : Type*} (w : FiniteWord I) (β : CodeSpace I) :
    codeConcat w β = Dynamics.seqAppendWord w β :=
  Dynamics.BaireCodeSpace.concatWord_def w β

/-- Concatenating the empty word on the left leaves `β` unchanged. -/
lemma codeConcat_nil {I : Type*} (β : CodeSpace I) : codeConcat [] β = β :=
  Dynamics.BaireCodeSpace.concatWord_nil β

/-- Concatenating `i :: w` on the left prepends `i` to `codeConcat w β`. -/
lemma codeConcat_cons {I : Type*} (i : I) (w : FiniteWord I) (β : CodeSpace I) :
    codeConcat (i :: w) β = Dynamics.seqPrepend i (codeConcat w β) :=
  Dynamics.BaireCodeSpace.concatWord_cons i w β

/-- Associativity of word concatenation onto an infinite code. -/
lemma codeConcat_append {I : Type*} (w₁ w₂ : FiniteWord I) (β : CodeSpace I) :
    codeConcat (w₁ ++ w₂) β = codeConcat w₁ (codeConcat w₂ β) :=
  Dynamics.BaireCodeSpace.concatWord_append w₁ w₂ β

/-- Prefix truncation of `codeConcat w β` at length `w.length` recovers `w`. -/
lemma codePrefix_codeConcat {I : Type*} (w : FiniteWord I) (β : CodeSpace I) :
    codePrefix (codeConcat w β) w.length = w :=
  Dynamics.BaireCodeSpace.prefixWord_concatWord w β

/-- Prepending a single symbol `i : I` to an infinite code `α : CodeSpace I`. -/
abbrev tau {I : Type*} (i : I) (α : CodeSpace I) : CodeSpace I :=
  Dynamics.BaireCodeSpace.prepend i α

/-- Definitional unfolding of `tau`. -/
lemma tau_def {I : Type*} (i : I) (α : CodeSpace I) :
    tau i α = Dynamics.seqPrepend i α :=
  Dynamics.BaireCodeSpace.prepend_def i α

/-- Coordinate `0` of `tau i α` equals `i`. -/
lemma tau_zero {I : Type*} (i : I) (α : CodeSpace I) : tau i α 0 = i :=
  Dynamics.BaireCodeSpace.prepend_zero i α

/-- Shifted coordinates of `tau i α` recover `α`. -/
lemma tau_succ {I : Type*} (i : I) (α : CodeSpace I) (n : ℕ) : tau i α (n + 1) = α n :=
  Dynamics.BaireCodeSpace.prepend_succ i α n

/-- Prefix truncation of `tau i α` at length `n + 1` prepends `i` to `codePrefix α n`. -/
lemma codePrefix_tau_succ {I : Type*} (i : I) (α : CodeSpace I) (n : ℕ) :
    codePrefix (tau i α) (n + 1) = i :: codePrefix α n :=
  Dynamics.BaireCodeSpace.prefixWord_prepend_succ i α n

/-- `tau i α` coincides with concatenating the singleton word `[i]` onto `α`. -/
lemma tau_eq_codeConcat_singleton {I : Type*} (i : I) (α : CodeSpace I) :
    tau i α = codeConcat [i] α :=
  Dynamics.BaireCodeSpace.prepend_eq_concatWord_singleton i α

/-- Iterated composition along a finite word `w : FiniteWord I` for a map family
`f : I → X → X` (with `wordMap f [] = id`). -/
abbrev wordMap {I X : Type*} (f : I → X → X) (w : FiniteWord I) : X → X :=
  Dynamics.wordMap f w

/-- The 1-indexed Baire metric on `CodeSpace I`: `0` when `α = β`, and
`2 ^ (-(PiNat.firstDiff α.toSeq β.toSeq + 1))` when `α ≠ β`. Under the 1-indexed convention,
the 0-indexed exponent `PiNat.firstDiff α.toSeq β.toSeq + 1` equals
`min {k ≥ 1 | α_{k-1} ≠ β_{k-1}}`. -/
noncomputable abbrev baireDist1 {I : Type*} (α β : CodeSpace I) : ℝ :=
  Dynamics.BaireCodeSpace.baireDist1 α β

/-- Definitional unfolding of `baireDist1`. -/
lemma baireDist1_def {I : Type*} (α β : CodeSpace I) :
    baireDist1 α β = @ite _ (α = β) (Classical.propDecidable _) 0
      ((1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1)) :=
  Dynamics.BaireCodeSpace.baireDist1_def α β

/-- `baireDist1` vanishes on identical codes. -/
lemma baireDist1_self {I : Type*} (α : CodeSpace I) : baireDist1 α α = 0 :=
  Dynamics.BaireCodeSpace.baireDist1_self α

/-- Explicit formula for `baireDist1 α β` on distinct codes `α ≠ β`. -/
lemma baireDist1_of_ne {I : Type*} {α β : CodeSpace I} (h : α ≠ β) :
    baireDist1 α β = (1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1) :=
  Dynamics.BaireCodeSpace.baireDist1_of_ne h

/-- Under 1-indexing, `PiNat.firstDiff α.toSeq β.toSeq + 1` equals the smallest index `k ≥ 1`
where the `k`-th entries of `α` and `β` differ. -/
theorem firstDiff_add_one_eq_sInf {I : Type*} {α β : CodeSpace I} (h : α ≠ β) :
    PiNat.firstDiff (E := fun _ ↦ I) α.toSeq β.toSeq + 1 =
      sInf {k : ℕ | 1 ≤ k ∧ α.toSeq (k - 1) ≠ β.toSeq (k - 1)} :=
  Dynamics.BaireCodeSpace.firstDiff_add_one_eq_sInf h

/-- Exact scaling identity between the 1-indexed Baire metric `baireDist1` and Mathlib's
0-indexed `PiNat.metricSpace` distance. -/
theorem baireDist1_eq_half_mul_piNatDist {I : Type*} (α β : CodeSpace I) :
    baireDist1 α β = (1 / 2 : ℝ) *
      @dist (ℕ → I)
        (@PiNat.metricSpace (fun _ ↦ I) (fun _ ↦ ⊥)
          (fun _ ↦ discreteTopology_bot _)).toDist
        α.toSeq β.toSeq :=
  Dynamics.BaireCodeSpace.baireDist1_eq_half_mul_piNatDist α β

/-- The distance on `CodeSpace I` coincides definitionally with `baireDist1`. -/
lemma codeSpace_dist_eq {I : Type*} (α β : CodeSpace I) :
    dist α β = baireDist1 α β :=
  Dynamics.BaireCodeSpace.dist_eq α β

/-- The sequence coercion from `CodeSpace I` (equipped with the 1-indexed Baire metric) to
`ℕ → I` (equipped with `PiNat.metricSpace`) is continuous. -/
theorem continuous_codeSpace_to_piNat {I : Type*} :
    @Continuous (CodeSpace I) (ℕ → I) _
      (@PiNat.metricSpace (fun _ ↦ I) (fun _ ↦ ⊥)
        (fun _ ↦ discreteTopology_bot _)).toUniformSpace.toTopologicalSpace
      CodeSpace.toSeq :=
  Dynamics.BaireCodeSpace.continuous_toSeq_piNat

end CodeSpace

/-! ### 3. Hausdorff-Pompeiu Results and Proposition 2.5 Counterexample & Repairs -/

section HausdorffPompeiu

open Set Filter
open scoped Topology

/-- Closure invariance of the asymmetric real Hausdorff distance on a metric space. -/
theorem remark_2_1_i {X : Type*} [MetricSpace X] (A B : Set X) :
    Metric.asymmHausdorffDist A B = Metric.asymmHausdorffDist (closure A) (closure B) :=
  (Metric.asymmHausdorffDist_closure A B).symm

/-- Unconditional indexed-union bound for the asymmetric extended Hausdorff distance. -/
theorem remark_2_1_ii_edist {X : Type*} {ι : Sort*} [MetricSpace X] (A B : ι → Set X) :
    Metric.asymmHausdorffEDist (⋃ i, A i) (⋃ i, B i) ≤
      ⨆ i, Metric.asymmHausdorffEDist (A i) (B i) :=
  Metric.asymmHausdorffEDist_iUnion_le A B

/-- Indexed-union bound for the asymmetric real Hausdorff distance, guarded by finiteness of
each term and `BddAbove` on the range of distances. -/
theorem remark_2_1_ii {X : Type*} {ι : Sort*} [MetricSpace X] (A B : ι → Set X)
    (hfin : ∀ i, Metric.asymmHausdorffEDist (A i) (B i) ≠ ⊤)
    (hbdd : BddAbove (Set.range fun i ↦ Metric.asymmHausdorffDist (A i) (B i))) :
    Metric.asymmHausdorffDist (⋃ i, A i) (⋃ i, B i) ≤
      ⨆ i, Metric.asymmHausdorffDist (A i) (B i) :=
  Metric.asymmHausdorffDist_iUnion_le A B hfin hbdd

/-- For nonempty bounded subsets `A, B ⊆ X`, `Metric.hausdorffDist A B` equals the maximum of the
two asymmetric Hausdorff distances `Metric.asymmHausdorffDist A B` and
`Metric.asymmHausdorffDist B A`. -/
theorem hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded {X : Type*} [MetricSpace X]
    {A B : Set X} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B) :
    Metric.hausdorffDist A B =
      max (Metric.asymmHausdorffDist A B) (Metric.asymmHausdorffDist B A) :=
  Dynamics.hausdorffDist_eq_max_asymmHausdorffDist_of_nonempty_isBounded hAne hBne hAbdd hBbdd

/-- Hausdorff distance between singletons `{x}` and `{y}` equals `dist x y`. -/
theorem prop_2_2_i {X : Type*} [MetricSpace X] (x y : X) :
    Metric.hausdorffDist ({x} : Set X) {y} = dist x y :=
  Metric.hausdorffDist_singleton

/-- Closure invariance of the Hausdorff distance on a metric space. -/
theorem prop_2_2_ii {X : Type*} [MetricSpace X] (A B : Set X) :
    Metric.hausdorffDist A B = Metric.hausdorffDist (closure A) (closure B) :=
  Metric.hausdorffDist_closure.symm

/-- Indexed-union inequality for the Hausdorff distance on families of nonempty subsets whose
unions are bounded. -/
theorem prop_2_2_iii {X : Type*} {ι : Sort*} [MetricSpace X] {A B : ι → Set X}
    (hAne : ∀ i, (A i).Nonempty) (hBne : ∀ i, (B i).Nonempty)
    (hAbdd : Bornology.IsBounded (⋃ i, A i)) (hBbdd : Bornology.IsBounded (⋃ i, B i)) :
    Metric.hausdorffDist (⋃ i, A i) (⋃ i, B i) ≤ ⨆ i, Metric.hausdorffDist (A i) (B i) :=
  Metric.hausdorffDist_iUnion_le hAne hBne hAbdd hBbdd

/-- `Metric.ClosedBoundeds` version of the indexed-union inequality for the Hausdorff distance. -/
theorem prop_2_2_iii_closedBoundeds {X : Type*} {ι : Sort*} [MetricSpace X]
    {A B : ι → Metric.ClosedBoundeds X}
    (hAbdd : Bornology.IsBounded (⋃ i, (A i : Set X)))
    (hBbdd : Bornology.IsBounded (⋃ i, (B i : Set X))) :
    Metric.hausdorffDist (⋃ i, (A i : Set X)) (⋃ i, (B i : Set X)) ≤ ⨆ i, dist (A i) (B i) :=
  Metric.ClosedBoundeds.hausdorffDist_iUnion_le hAbdd hBbdd

/-- Completeness of the closed-bounded hyperspace `Metric.ClosedBoundeds X` when `X` is a
complete metric space. -/
theorem prop_2_4_completeSpace {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (Metric.ClosedBoundeds X) :=
  inferInstance

/-- Sequential limit membership characterization in `Metric.ClosedBoundeds X`: if `A n → L`
with respect to the Hausdorff metric, then `x ∈ L` if and only if `x` is the limit of points
`y k ∈ A (n k)` along a strictly increasing index subsequence `n`. -/
theorem prop_2_4_limit_mem {X : Type*} [MetricSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} {L : Metric.ClosedBoundeds X}
    (hL : Tendsto A atTop (𝓝 L)) (x : X) :
    x ∈ L ↔ ∃ (n : ℕ → ℕ) (y : ℕ → X),
      StrictMono n ∧ (∀ k : ℕ, y k ∈ A (n k)) ∧ Tendsto y atTop (𝓝 x) :=
  Dynamics.mem_iff_exists_strictMono_tendsto_of_tendsto hL x

/-- Completeness and sequential limit characterization for Cauchy sequences in
`Metric.ClosedBoundeds X` over a complete metric space. -/
theorem prop_2_4 {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} (hA : CauchySeq A) :
    ∃ L : Metric.ClosedBoundeds X, Tendsto A atTop (𝓝 L) ∧
      ∀ x : X, x ∈ L ↔ ∃ (n : ℕ → ℕ) (y : ℕ → X),
        StrictMono n ∧ (∀ k : ℕ, y k ∈ A (n k)) ∧ Tendsto y atTop (𝓝 x) :=
  Dynamics.exists_tendsto_and_mem_iff_of_cauchySeq hA

/-- Wrapper around `ℕ` equipped with the discrete metric `dist m n = if m = n then 0 else 1`. -/
abbrev DiscreteNat := Dynamics.DiscreteNat

/-- Explicit distance formula on `DiscreteNat`. -/
lemma discreteNat_dist_eq (m n : DiscreteNat) :
    dist m n = if m = n then (0 : ℝ) else 1 :=
  Dynamics.DiscreteNat.dist_eq m n

/-- Counterexample to the literal Hausdorff convergence claim for decreasing closed-bounded
sequences: on complete `DiscreteNat`, the antitone sequence `A n = {0} ∪ {k | n ≤ k}` in
`Metric.ClosedBoundeds DiscreteNat` satisfies `⋂ k, A k = {0}` while
`hausdorffDist (A n) {0} = 1` for every `n`, so the Hausdorff distance does not tend to `0`. -/
theorem prop_2_5_counterexample :
    ∃ A : ℕ → Metric.ClosedBoundeds DiscreteNat,
      Antitone A ∧
      (⋂ n : ℕ, (A n : Set DiscreteNat)) = {0} ∧
      (∀ n : ℕ, Metric.hausdorffDist (A n : Set DiscreteNat)
        (⋂ k : ℕ, (A k : Set DiscreteNat)) = 1) ∧
      ¬ Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set DiscreteNat)
          (⋂ k : ℕ, (A k : Set DiscreteNat)))
          atTop (𝓝 0) :=
  Dynamics.exists_antitone_closedBoundeds_discreteNat_not_tendsto

/-- Negation of the literal unguarded decreasing-intersection Hausdorff convergence statement,
even over complete metric spaces. -/
theorem not_prop_2_5_literal :
    ¬ (∀ (X : Type) [MetricSpace X] [CompleteSpace X] (A : ℕ → Metric.ClosedBoundeds X),
      Antitone A →
      Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (⋂ k : ℕ, (A k : Set X)))
        atTop (𝓝 0)) :=
  Dynamics.not_forall_complete_antitone_closedBoundeds_tendsto_hausdorffDist.{0}

/-- Repaired decreasing-intersection convergence under vanishing diameters on a complete metric
space. -/
theorem prop_2_5_repaired_diam {X : Type*} [MetricSpace X] [CompleteSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} (hanti : Antitone A)
    (hdiam : Tendsto (fun n ↦ Metric.diam (A n : Set X)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (⋂ m : ℕ, (A m : Set X)))
      atTop (𝓝 0) :=
  Metric.ClosedBoundeds.hausdorffDist_iInter_tendsto_zero_of_diam_tendsto_zero hanti hdiam

/-- Repaired decreasing-intersection convergence when the initial closed-bounded set `A 0` is
compact. -/
theorem prop_2_5_repaired_compact {X : Type*} [MetricSpace X]
    {A : ℕ → Metric.ClosedBoundeds X} (hanti : Antitone A)
    (hcomp : IsCompact (A 0 : Set X)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (⋂ m : ℕ, (A m : Set X)))
      atTop (𝓝 0) :=
  Metric.ClosedBoundeds.hausdorffDist_iInter_tendsto_zero_of_compact hanti hcomp

end HausdorffPompeiu

/-! ### 4. Possibly Infinite Iterated Function Systems (IIFS) -/

section IIFS

open Set Filter
open scoped NNReal ENNReal Topology

/-- A family `f : I → X → X` on a metric space `X` forms a possibly infinite iterated function
system (IIFS) if every `f i` is continuous and `⋃ i, f i '' B` is bounded for every bounded
`B : Set X`. -/
@[expose] def IsIIFS {I X : Type*} [MetricSpace X] (f : I → X → X) : Prop :=
  Dynamics.IsBoundedIFS f

/-- Definitional unfolding of `IsIIFS`. -/
lemma isIIFS_def {I X : Type*} [MetricSpace X] (f : I → X → X) :
    IsIIFS f = Dynamics.IsBoundedIFS f := rfl

/-- Characterization of `IsIIFS` in terms of continuity and boundedness of union images. -/
@[grind =]
lemma isIIFS_iff {I X : Type*} [MetricSpace X] {f : I → X → X} :
    IsIIFS f ↔ (∀ i : I, Continuous (f i)) ∧
      ∀ B : Set X, Bornology.IsBounded B → Bornology.IsBounded (⋃ i : I, f i '' B) :=
  Dynamics.isBoundedIFS_iff

/-- Over a nonempty index type `I`, `IsIIFS f` is equivalent to continuity of every `f i` together
with `⋃ i, f i '' B ∈ P_b(X)` for every nonempty bounded `B ∈ P_b(X)`. -/
theorem isIIFS_iff_nonempty {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X} :
    IsIIFS f ↔ (∀ i : I, Continuous (f i)) ∧
      ∀ B : Set X, B.Nonempty → Bornology.IsBounded B →
        (⋃ i : I, f i '' B).Nonempty ∧ Bornology.IsBounded (⋃ i : I, f i '' B) :=
  Dynamics.isBoundedIFS_iff_nonempty

/-- Continuity of each branch of an IIFS. -/
lemma IsIIFS.continuous {I X : Type*} [MetricSpace X] {f : I → X → X}
    (hf : IsIIFS f) (i : I) : Continuous (f i) :=
  Dynamics.IsBoundedIFS.continuous hf i

/-- Boundedness of `⋃ i, f i '' B` for bounded `B`. -/
lemma IsIIFS.isBounded_iUnion_image {I X : Type*} [MetricSpace X] {f : I → X → X}
    (hf : IsIIFS f) {B : Set X} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (⋃ i : I, f i '' B) :=
  Dynamics.IsBoundedIFS.isBounded_iUnion_image hf hB

/-- The fractal (Hutchinson) operator on `Metric.ClosedBoundeds X` associated with an IIFS
`f : I → X → X` over a nonempty index type `I`. -/
@[expose] def fractalOp {I X : Type*} [MetricSpace X] [Nonempty I] (f : I → X → X)
    (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) : Metric.ClosedBoundeds X :=
  Dynamics.closedBoundedHutchinsonOp f hf B

/-- Definitional unfolding of `fractalOp`. -/
lemma fractalOp_def {I X : Type*} [MetricSpace X] [Nonempty I] (f : I → X → X)
    (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) :
    fractalOp f hf B = Dynamics.closedBoundedHutchinsonOp f hf B := rfl

/-- Carrier set of `fractalOp f hf B`. -/
@[simp, norm_cast, grind =]
lemma coe_fractalOp {I X : Type*} [MetricSpace X] [Nonempty I] (f : I → X → X)
    (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) :
    (fractalOp f hf B : Set X) = closure (⋃ i : I, f i '' (B : Set X)) := rfl

/-- Membership characterization for `fractalOp f hf B`. -/
@[grind =]
lemma mem_fractalOp_iff {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    {hf : IsIIFS f} {B : Metric.ClosedBoundeds X} {x : X} :
    x ∈ fractalOp f hf B ↔ x ∈ closure (⋃ i : I, f i '' (B : Set X)) := Iff.rfl

/-- Every branch image `f i '' B` is contained in `fractalOp f hf B`. -/
lemma image_subset_fractalOp {I X : Type*} [MetricSpace X] [Nonempty I] (f : I → X → X)
    (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) (i : I) :
    f i '' (B : Set X) ⊆ (fractalOp f hf B : Set X) :=
  Dynamics.image_subset_closedBoundedHutchinsonOp f hf B i

/-- Monotonicity of `fractalOp f hf` with respect to set inclusion. -/
lemma fractalOp_mono {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    {hf : IsIIFS f} {A B : Metric.ClosedBoundeds X} (hAB : A ≤ B) :
    fractalOp f hf A ≤ fractalOp f hf B :=
  Dynamics.closedBoundedHutchinsonOp_mono hAB

/-- Extended optimal Lipschitz constant bound for the fractal operator of an IIFS with
Lipschitz branches. -/
theorem remark_2_7_eLipschitz {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    (hf : IsIIFS f) (hLip : ∀ i : I, Metric.IsLipschitz (f i)) :
    Metric.eLipschitzConst (fractalOp f hf) ≤ ⨆ i : I, Metric.eLipschitzConst (f i) :=
  Dynamics.eLipschitzConst_closedBoundedHutchinsonOp_le hf hLip

/-- When every branch of an IIFS is globally Lipschitz and the family of Lipschitz seminorms is
bounded above, the fractal operator is globally Lipschitz. -/
theorem remark_2_7_isLipschitz {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    (hf : IsIIFS f) (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    Metric.IsLipschitz (fractalOp f hf) :=
  Dynamics.isLipschitz_closedBoundedHutchinsonOp_of_lipschitzSeminorm hf hLip hbdd

/-- Real-valued optimal Lipschitz seminorm bound for the fractal operator, guarded by global
Lipschitzness of every branch and `BddAbove` on the branch Lipschitz seminorms. -/
theorem remark_2_7_lipschitzSeminorm {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    (hf : IsIIFS f) (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    Metric.lipschitzSeminorm (fractalOp f hf) ≤ ⨆ i : I, Metric.lipschitzSeminorm (f i) :=
  Dynamics.lipschitzSeminorm_closedBoundedHutchinsonOp_le hf hLip hbdd

/-- Word-union representation for the `n`-th iterate of the fractal operator `fractalOp f hf`. -/
theorem prop_2_8 {I X : Type*} [MetricSpace X] [Nonempty I] {f : I → X → X}
    (hf : IsIIFS f) (B : Metric.ClosedBoundeds X) (n : ℕ) :
    ((fractalOp f hf)^[n] B : Set X) =
      closure (⋃ w ∈ Dynamics.wordsOfLength I n, wordMap f w '' (B : Set X)) :=
  Dynamics.closedBoundedHutchinsonOp_iterate_eq_closure_iUnion_wordsOfLength hf B n

/-- Every branch `f i` is globally Lipschitz whenever `⨆ i, eLipschitzConst (f i) < 1`. -/
lemma isLipschitz_of_iSup_eLipschitzConst_lt_one {I X : Type*} [MetricSpace X] {f : I → X → X}
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (i : I) :
    Metric.IsLipschitz (f i) :=
  Dynamics.isLipschitz_of_iSup_eLipschitzConst_lt_one hsup i

/-- Construct `Dynamics.IsHyperbolicIFSWith` from `⨆ i, Metric.eLipschitzConst (f i) < 1`. -/
theorem isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one {I X : Type*} [MetricSpace X]
    {f : I → X → X} (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    Dynamics.IsHyperbolicIFSWith (⨆ i : I, Metric.eLipschitzConst (f i)).toNNReal f :=
  Dynamics.isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup

/-- Equivalence between `⨆ i, Metric.eLipschitzConst (f i) < 1` and existence of a uniform
sub-unit contraction factor `Dynamics.IsHyperbolicIFS f`. -/
theorem sup_eLipschitzConst_lt_one_iff_isHyperbolicIFS {I X : Type*} [MetricSpace X]
    {f : I → X → X} :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 ↔ Dynamics.IsHyperbolicIFS f :=
  Dynamics.iSup_eLipschitzConst_lt_one_iff_isHyperbolicIFS

/-- Equivalence between the guarded real Lipschitz seminorm condition
`(⨆ i, Metric.lipschitzSeminorm (f i)) < 1` and `(⨆ i, Metric.eLipschitzConst (f i)) < 1`
when all branches are Lipschitz and their seminorms are bounded above. -/
theorem sup_lipschitzSeminorm_lt_one_iff {I X : Type*} [MetricSpace X] [Nonempty I]
    {f : I → X → X} (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i))) :
    (⨆ i : I, Metric.lipschitzSeminorm (f i)) < 1 ↔
      (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 :=
  Dynamics.iSup_lipschitzSeminorm_lt_one_iff hLip hbdd

/-- Convert guarded real Lipschitz seminorm hyperbolicity into `⨆ i, eLipschitzConst (f i) < 1`.
-/
theorem iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm {I X : Type*} [MetricSpace X] [Nonempty I]
    {f : I → X → X} (hLip : ∀ i : I, Metric.IsLipschitz (f i))
    (hbdd : BddAbove (Set.range fun i : I ↦ Metric.lipschitzSeminorm (f i)))
    (hS : (⨆ i : I, Metric.lipschitzSeminorm (f i)) < 1) :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 :=
  Dynamics.iSup_eLipschitzConst_lt_one_of_lipschitzSeminorm hLip hbdd hS

/-- Convert `Dynamics.IsHyperbolicIFSWith r f` into `⨆ i, eLipschitzConst (f i) < 1`. -/
theorem iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith {I X : Type*} [MetricSpace X]
    {r : ℝ≥0} {f : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r f) :
    (⨆ i : I, Metric.eLipschitzConst (f i)) < 1 :=
  Dynamics.iSup_eLipschitzConst_lt_one_of_isHyperbolicIFSWith hr

section CanonicalProjection

variable {I X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Nonempty I]

/-- The unique closed-bounded attractor $A_{\mathcal{S}} \in CB(X)$ of an IIFS `f` with
`⨆ i, eLipschitzConst (f i) < 1`. -/
@[expose] noncomputable def attractor {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) : Metric.ClosedBoundeds X :=
  Dynamics.iifsAttractor hf (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup)

/-- Definitional unfolding of `attractor`. -/
lemma attractor_def {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    attractor hf hsup =
      Dynamics.iifsAttractor hf (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) :=
  rfl

/-- `attractor hf hsup` is a fixed point of `fractalOp f hf`. -/
@[simp, grind =]
lemma fractalOp_attractor {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    fractalOp f hf (attractor hf hsup) = attractor hf hsup :=
  Dynamics.closedBoundedHutchinsonOp_iifsAttractor hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup)

/-- Any fixed point of `fractalOp f hf` equals `attractor hf hsup`. -/
lemma eq_attractor_of_fixed {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1)
    {A : Metric.ClosedBoundeds X} (hA : fractalOp f hf A = A) :
    A = attractor hf hsup :=
  Dynamics.eq_iifsAttractor_of_fixed hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) hA

/-- The canonical symbolic projection $\pi : \Lambda(I) \to X$ associated with a hyperbolic
IIFS. -/
@[expose] noncomputable def canonicalProj {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (α : CodeSpace I) : X :=
  Dynamics.iifsProject hf (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) α

/-- Definitional unfolding of `canonicalProj`. -/
lemma canonicalProj_def {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (α : CodeSpace I) :
    canonicalProj hf hsup α =
      Dynamics.iifsProject hf (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) α :=
  rfl

/-- Every value `canonicalProj hf hsup α` belongs to `attractor hf hsup`. -/
theorem canonicalProj_mem_attractor {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (α : CodeSpace I) :
    canonicalProj hf hsup α ∈ (attractor hf hsup : Set X) :=
  Dynamics.iifsProject_mem_iifsAttractor hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) α

/-- Quantitative prefix contraction bound for `canonicalProj`. -/
theorem dist_canonicalProj_le_of_codePrefix_eq {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) {α β : CodeSpace I} {n : ℕ}
    (hαβ : codePrefix α n = codePrefix β n) :
    dist (canonicalProj hf hsup α) (canonicalProj hf hsup β) ≤
      ((⨆ i : I, Metric.eLipschitzConst (f i)).toNNReal : ℝ) ^ n *
        Metric.diam (attractor hf hsup : Set X) :=
  Dynamics.dist_iifsProject_le_of_seqRestrict_eq hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) hαβ

/-- For a hyperbolic IIFS (`⨆ i, eLipschitzConst (f i) < 1`), `fractalOp f hf` is a Banach
contraction on `Metric.ClosedBoundeds X` and admits a unique fixed point. -/
theorem thm_2_9_attractor {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    ContractingWith (⨆ i : I, Metric.eLipschitzConst (f i)).toNNReal (fractalOp f hf) ∧
      ∃! A : Metric.ClosedBoundeds X, fractalOp f hf A = A :=
  let hr := isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup
  ⟨Dynamics.contractingWith_closedBoundedHutchinsonOp hf hr,
    Dynamics.existsUnique_fixedPoint_closedBoundedHutchinsonOp hf hr⟩

/-- Nested closed-image singleton characterization for `canonicalProj` over `n : ℕ`. -/
theorem thm_2_9_a {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (α : CodeSpace I) :
    (⋂ n : ℕ, closure (wordMap f (codePrefix α n) '' (attractor hf hsup : Set X))) =
        {canonicalProj hf hsup α} ∧
      ∃! a : X, ∀ n : ℕ,
        a ∈ closure (wordMap f (codePrefix α n) '' (attractor hf hsup : Set X)) := by
  let hr := isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup
  exact ⟨Dynamics.iInter_closure_wordMap_iifsAttractor hf hr α,
    Dynamics.existsUnique_mem_iInter_closure_wordMap_iifsAttractor hf hr α⟩

/-- Positive-index (`n ≥ 1`) version of the nested closed-image singleton characterization
matching 1-indexed $\mathbb{N} = \{1, 2, \dots\}$. -/
theorem thm_2_9_a_one_indexed {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (α : CodeSpace I) :
    (⋂ n : ℕ, closure (wordMap f (codePrefix α (n + 1)) '' (attractor hf hsup : Set X))) =
      {canonicalProj hf hsup α} :=
  Dynamics.iInter_closure_wordMap_iifsAttractor_succ hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) α

/-- Pointwise convergence `wordMap f (codePrefix α n) x → canonicalProj hf hsup α` for every
starting point `x : X` and every code `α : CodeSpace I`. -/
theorem thm_2_9_b {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (x : X) (α : CodeSpace I) :
    Tendsto (fun n : ℕ ↦ wordMap f (codePrefix α n) x) atTop (𝓝 (canonicalProj hf hsup α)) :=
  Dynamics.tendsto_wordMap_seqRestrict_iifsProject hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) x α

/-- Continuity of `canonicalProj hf hsup : CodeSpace I → X` with respect to the 1-indexed
Baire metric `MetricSpace (CodeSpace I)`. -/
theorem thm_2_9_c_continuous {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    Continuous (canonicalProj hf hsup) :=
  Dynamics.continuous_iifsProject_baireCodeSpace hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup)

/-- Continuity of `canonicalProj` viewed as a map `CodeSpace I → (attractor hf hsup : Set X)`
equipped with the 1-indexed Baire metric on `CodeSpace I`. -/
theorem thm_2_9_c_continuous_subtype {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    Continuous (fun α : CodeSpace I ↦
      (⟨canonicalProj hf hsup α, canonicalProj_mem_attractor hf hsup α⟩ :
        (attractor hf hsup : Set X))) :=
  Dynamics.continuous_iifsProject_baireCodeSpace_subtype hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup)

/-- Shift-prepend equivariance `canonicalProj ∘ tau i = f i ∘ canonicalProj`. -/
theorem thm_2_9_c_i {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (i : I) :
    canonicalProj hf hsup ∘ tau i = f i ∘ canonicalProj hf hsup := by
  funext α
  exact Dynamics.iifsProject_seqPrepend hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup) i α

/-- Pointwise shift-prepend equivariance `canonicalProj (tau i α) = f i (canonicalProj α)`. -/
@[simp, grind =]
lemma thm_2_9_c_i_apply {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) (i : I) (α : CodeSpace I) :
    canonicalProj hf hsup (tau i α) = f i (canonicalProj hf hsup α) :=
  congrFun (thm_2_9_c_i hf hsup i) α

/-- Density of the image of `canonicalProj` in `attractor hf hsup`:
`closure (Set.range (canonicalProj hf hsup)) = (attractor hf hsup : Set X)`. -/
theorem thm_2_9_c_ii {f : I → X → X} (hf : IsIIFS f)
    (hsup : (⨆ i : I, Metric.eLipschitzConst (f i)) < 1) :
    closure (Set.range (canonicalProj hf hsup)) = (attractor hf hsup : Set X) :=
  Dynamics.closure_range_iifsProject hf
    (isHyperbolicIFSWith_of_iSup_eLipschitzConst_lt_one hsup)

end CanonicalProjection

end IIFS

end Papers.arxiv_2505_10688
