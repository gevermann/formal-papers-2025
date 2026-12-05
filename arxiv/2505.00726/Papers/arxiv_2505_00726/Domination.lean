module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Weights.Cartan
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2505_00726.Basic
public import Papers.arxiv_2505_00726.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.AdjointAction.CartanConjugacy
import TauCeti.Algebra.Lie.AdjointAction.Regular

/-!
# Independence, Domination, and Chromatic Number of Non-Commuting Graphs

Representative sections $\mathcal{P}(M)$, maximal abelian subalgebras from maximal independent
sets (Proposition 2.8, with a counterexample to the literal $U(M) \cup Z(L)$ claim and its sharp
span repair), finiteness of independence number (Theorem 2.11), dominating set characterizations
(Theorems 2.12–2.13), Cartan and basis dominating sets (Corollary 2.14, Theorem 2.15), the
refutation and $\gamma(\Gamma_L) = 1$ correction of Corollary 2.16, exact domination number
$\gamma(\Gamma_L) = 2$ for rank $> 1$ complex semisimple Lie algebras (Corollary 2.17), and
chromatic number as the minimum abelian subalgebra cover size (Theorem 2.18).

## Main declarations

- `Papers.arxiv_2505_00726.IsRepSet`, `Papers.arxiv_2505_00726.exists_isRepSet`,
  `Papers.arxiv_2505_00726.unionSpanRep`: representative sections $\mathcal{P}(M)$ and $U(M)$.
- `Papers.arxiv_2505_00726.not_isSubalgebra_unionSpanRep_union_center_heisenberg` and
  `Papers.arxiv_2505_00726.isMaximalAbelian_span_union_center_of_maximalIndepSet`:
  Proposition 2.8 (counterexample and sharp repair).
- `Papers.arxiv_2505_00726.finite_indepNum_of_no_infinite_indepSet`: Theorem 2.11.
- `Papers.arxiv_2505_00726.isDominatingSet_singleton_iff`: Theorem 2.12.
- `Papers.arxiv_2505_00726.isDominatingSet_iff`: Theorem 2.13.
- `Papers.arxiv_2505_00726.isDominatingSet_projectivization_cartan`:
  Corollary 2.14.
- `Papers.arxiv_2505_00726.isDominatingSet_of_basis`,
  `Papers.arxiv_2505_00726.exists_finset_isDominatingSet_card_le_of_basis`,
  `Papers.arxiv_2505_00726.dominationNumber_nonCommutingGraph_le`,
  `Papers.arxiv_2505_00726.not_isLieAbelian_lieSpan_of_basis`:
  Theorem 2.15.
- `Papers.arxiv_2505_00726.finrank_map_centralizerElem_eq_one_of_codim_center_two`,
  `Papers.arxiv_2505_00726.isDominatingSet_singleton_of_codim_center_two`,
  `Papers.arxiv_2505_00726.refute_corollary_2_16_codim_center_two`,
  `Papers.arxiv_2505_00726.dominationNumber_eq_one_of_codim_center_two`,
  `Papers.arxiv_2505_00726.refute_corollary_2_16_dominationNumber`,
  `Papers.arxiv_2505_00726.exists_nonAbelian_codim_center_two_witness`:
  refutation, $\gamma(\Gamma_L) = 1$ correction, and non-vacuity witness for Corollary 2.16.
- `Papers.arxiv_2505_00726.dominationNumber_eq_two_of_semisimple_complex`: Corollary 2.17.
- `Papers.arxiv_2505_00726.chromaticNumber_nonCommutingGraph_eq_min_abelian_cover`:
  Theorem 2.18.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Section 2:
  Proposition 2.8, Theorem 2.11, Theorem `\label{domi1}` (2.12), Theorem `\label{domi}` (2.13),
  Corollary `\label{Cartan}` (2.14), Theorem `\label{finitedomi}` (2.15), Corollary 2.16 (refuted),
  Corollary 2.17, and Theorem `\label{chromatic}` (2.18).
-/

public section

namespace Papers.arxiv_2505_00726

open Projectivization

section RepSections

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- A subset $P \subseteq L$ is a representative section $\mathcal{P}(M)$ for a vertex set
$M \subseteq V(\Gamma_L)$ if every $p \in P$ lies outside $Z(L)$ with $[p] \in M$, and each
$u \in M$ is represented by a unique $p \in P$. -/
def IsRepSet (M : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) (P : Set L) : Prop :=
  (∀ p ∈ P, ∃ (hp : p ∉ LieAlgebra.center K L), nonCommutingVertex K L p hp ∈ M) ∧
    (∀ u ∈ M, ∃! p ∈ P, ∃ (hp : p ∉ LieAlgebra.center K L), nonCommutingVertex K L p hp = u)

/-- Every subset $M \subseteq V(\Gamma_L)$ admits a representative section $\mathcal{P}(M)$. -/
theorem exists_isRepSet (M : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) :
    ∃ P : Set L, IsRepSet K L M P := by
  refine ⟨(fun u : M ↦ liftQuotVertex K L u.1) '' Set.univ, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact ⟨liftQuotVertex_notMem_center K L u.1,
      (nonCommutingVertex_liftQuotVertex K L u.1).symm ▸ u.2⟩
  · intro u hu
    refine ⟨liftQuotVertex K L u, ⟨⟨⟨u, hu⟩, trivial, rfl⟩,
      liftQuotVertex_notMem_center K L u, nonCommutingVertex_liftQuotVertex K L u⟩, ?_⟩
    rintro p ⟨⟨v, -, rfl⟩, hp, hv⟩
    have hvu : v.1 = u := by
      rw [← hv, nonCommutingVertex_liftQuotVertex K L v.1]
    exact congrArg (liftQuotVertex K L) hvu

/-- The union $U(M) = \bigcup_{x \in \mathcal{P}(M)} \mathrm{span}_K \{x\}$ of one-dimensional
subspaces spanned by a representative section $P = \mathcal{P}(M)$. -/
def unionSpanRep (P : Set L) : Set L :=
  ⋃ x ∈ P, (Submodule.span K ({x} : Set L) : Set L)

private lemma mem_span_singleton_sup_center_iff {x : L} (hx : x ∉ LieAlgebra.center K L) (y : L) :
    y ∈ Submodule.span K ({x} : Set L) ⊔ (LieAlgebra.center K L).toSubmodule ↔
      y ∈ LieAlgebra.center K L ∨
        ∃ (hy : y ∉ LieAlgebra.center K L),
          nonCommutingVertex K L y hy = nonCommutingVertex K L x hx := by
  constructor
  · intro hy
    rw [Submodule.mem_sup] at hy
    obtain ⟨w, hw, z, hz, hywz⟩ := hy
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    by_cases hc : c = 0
    · left
      have : y = z := by simpa [hc] using hywz.symm
      exact this ▸ hz
    · right
      have hyZ : y ∉ LieAlgebra.center K L := by
        intro hyZ
        apply hx
        have hcx : c • x = y - z := by rw [← hywz]; abel
        have hcxZ : c • x ∈ LieAlgebra.center K L := by
          rw [hcx]; exact (LieAlgebra.center K L).sub_mem hyZ hz
        have : x = c⁻¹ • (c • x) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [this]
        exact (LieAlgebra.center K L).smul_mem c⁻¹ hcxZ
      refine ⟨hyZ, (nonCommutingVertex_eq_iff' K L hyZ hx).mpr ⟨c, hc, ?_⟩⟩
      have : y - c • x = z := by rw [← hywz]; abel
      exact this ▸ hz
  · rintro (hyZ | ⟨hyZ, heq⟩)
    · exact Submodule.mem_sup_right hyZ
    · obtain ⟨c, hc⟩ := (nonCommutingVertex_eq_iff K L hyZ hx).mp heq
      have hy_eq : y = (c : K) • x + (y - (c : K) • x) := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))) hc

private lemma lie_eq_zero_of_pairwise_comm {P : Set L} (hcomm : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ⁅p₁, p₂⁆ = 0)
    {a b : L} (ha : a ∈ Submodule.span K P ⊔ (LieAlgebra.center K L).toSubmodule)
    (hb : b ∈ Submodule.span K P ⊔ (LieAlgebra.center K L).toSubmodule) :
    ⁅a, b⁆ = 0 := by
  rw [Submodule.mem_sup] at ha hb
  obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := ha
  obtain ⟨b₁, hb₁, z₂, hz₂, rfl⟩ := hb
  have hz₁_l : ∀ w : L, ⁅z₁, w⁆ = 0 := (mem_center_iff K L).mp hz₁
  have hz₂_r : ∀ w : L, ⁅w, z₂⁆ = 0 := fun w ↦ by
    rw [← lie_skew, (mem_center_iff K L).mp hz₂ w, neg_zero]
  rw [add_lie, lie_add, lie_add, hz₁_l, hz₂_r, hz₂_r, add_zero, add_zero, add_zero]
  induction ha₁ using Submodule.span_induction with
  | mem p hp =>
    induction hb₁ using Submodule.span_induction with
    | mem q hq => exact hcomm p hp q hq
    | zero => simp
    | add u v _ _ ihu ihv => rw [lie_add, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [lie_smul, ihu, smul_zero]
  | zero => simp
  | add u v _ _ ihu ihv => rw [add_lie, ihu, ihv, add_zero]
  | smul c u _ ihu => rw [smul_lie, ihu, smul_zero]

private def abelianSubalgebraOfPairwiseComm {P : Set L}
    (hcomm : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ⁅p₁, p₂⁆ = 0) : LieSubalgebra K L where
  toSubmodule := Submodule.span K P ⊔ (LieAlgebra.center K L).toSubmodule
  lie_mem' {a b} ha hb := by
    rw [lie_eq_zero_of_pairwise_comm K L hcomm ha hb]
    exact (Submodule.span K P ⊔ (LieAlgebra.center K L).toSubmodule).zero_mem

private lemma isLieAbelian_abelianSubalgebraOfPairwiseComm {P : Set L}
    (hcomm : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ⁅p₁, p₂⁆ = 0) :
    IsLieAbelian (abelianSubalgebraOfPairwiseComm K L hcomm) where
  trivial a b := Subtype.ext (lie_eq_zero_of_pairwise_comm K L hcomm a.2 b.2)

end RepSections

section Proposition2_8

variable (K : Type*) [Field K]

/-- Proposition 2.8 counterexample (Source Erratum #1): in the $3$-dimensional Heisenberg Lie
algebra $L = \mathfrak{h}_3(K)$, $M = \{[x]\}$ is a maximal independent set of $\Gamma_L$ with
representative section $P = \{x\}$, yet $x, z \in U(M) \cup Z(L)$ while
$x + z \notin U(M) \cup Z(L)$, so $U(M) \cup Z(L)$ is not closed under addition and fails to be
a subalgebra of $L$. -/
theorem not_isSubalgebra_unionSpanRep_union_center_heisenberg :
    let L := TauCeti.heisenberg K
    ∃ (M : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) (P : Set L),
      (nonCommutingGraph K L).IsIndepSet M ∧
      (∀ M', (nonCommutingGraph K L).IsIndepSet M' → M ⊆ M' → M' = M) ∧
      IsRepSet K L M P ∧
      TauCeti.heisenbergX K ∈ unionSpanRep K L P ∪ (LieAlgebra.center K L : Set L) ∧
      TauCeti.heisenbergZ K ∈ unionSpanRep K L P ∪ (LieAlgebra.center K L : Set L) ∧
      TauCeti.heisenbergX K + TauCeti.heisenbergZ K ∉
        unionSpanRep K L P ∪ (LieAlgebra.center K L : Set L) := by
  intro L
  let x : L := TauCeti.heisenbergX K
  let y : L := TauCeti.heisenbergY K
  let z : L := TauCeti.heisenbergZ K
  have hxZ : x ∉ LieAlgebra.center K L := by
    intro hx
    have hxy := (mem_center_iff K L).mp hx y
    rw [TauCeti.lie_heisenbergX_heisenbergY] at hxy
    exact TauCeti.heisenbergZ_ne_zero (R := K) hxy
  have hzZ : z ∈ LieAlgebra.center K L :=
    (mem_center_iff K L).mpr fun w ↦ TauCeti.heisenbergZ_lie w
  let v₀ := nonCommutingVertex K L x hxZ
  refine ⟨{v₀}, {x}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rw [Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · intro M' hM' hsub
    apply Set.Subset.antisymm _ hsub
    intro u hu
    rw [Set.mem_singleton_iff]
    by_contra huv
    have hv₀ : v₀ ∈ M' := hsub (Set.mem_singleton v₀)
    have hnadj : ¬ (nonCommutingGraph K L).Adj u v₀ := hM' hu hv₀ huv
    let w := liftQuotVertex K L u
    have hwZ : w ∉ LieAlgebra.center K L := liftQuotVertex_notMem_center K L u
    have hwx : ⁅w, x⁆ = 0 := by
      by_contra hne
      apply hnadj
      rw [← nonCommutingVertex_liftQuotVertex K L u]
      exact (nonCommutingGraph_adj_vertex K L hwZ hxZ).mpr hne
    have hw_decomp := TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ w
    set a := (w : Matrix (Fin 3) (Fin 3) K) 0 1
    set b := (w : Matrix (Fin 3) (Fin 3) K) 1 2
    set c := (w : Matrix (Fin 3) (Fin 3) K) 0 2
    have hbracket : ⁅w, x⁆ = (-b) • z := by
      rw [hw_decomp, add_lie, add_lie, smul_lie, smul_lie, smul_lie,
        lie_self, smul_zero, zero_add,
        TauCeti.lie_heisenbergY_heisenbergX, TauCeti.heisenbergZ_lie,
        smul_zero, add_zero, smul_neg, neg_smul]
    rw [hbracket, TauCeti.smul_heisenbergZ_eq_zero_iff, neg_eq_zero] at hwx
    have ha0 : a ≠ 0 := by
      intro ha0
      apply hwZ
      rw [hw_decomp, ha0, hwx, zero_smul, zero_smul, zero_add, zero_add]
      exact (LieAlgebra.center K L).smul_mem c hzZ
    have hdiff : w - a • x ∈ LieAlgebra.center K L := by
      have : w - a • x = c • z := by
        rw [hw_decomp, hwx, zero_smul, add_zero]
        abel
      rw [this]
      exact (LieAlgebra.center K L).smul_mem c hzZ
    apply huv
    rw [← nonCommutingVertex_liftQuotVertex K L u]
    exact (nonCommutingVertex_eq_iff' K L hwZ hxZ).mpr ⟨a, ha0, hdiff⟩
  · refine ⟨?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hxZ, Set.mem_singleton v₀⟩
    · intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      refine ⟨x, ⟨Set.mem_singleton x, hxZ, rfl⟩, ?_⟩
      rintro p ⟨hp, -, -⟩
      exact Set.mem_singleton_iff.mp hp
  · left
    simp only [unionSpanRep, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left]
    exact Submodule.subset_span (Set.mem_singleton x)
  · right
    exact hzZ
  · rintro (hU | hZ)
    · simp only [unionSpanRep, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
        SetLike.mem_coe, Submodule.mem_span_singleton] at hU
      obtain ⟨c, hc⟩ := hU
      have hz_eq : z = (c - 1) • x := by
        rw [sub_smul, one_smul, hc]
        exact (add_sub_cancel_left (TauCeti.heisenbergX K) (TauCeti.heisenbergZ K)).symm
      have hzy : ⁅z, y⁆ = (c - 1) • z := by
        conv_lhs => rw [hz_eq]
        rw [smul_lie, TauCeti.lie_heisenbergX_heisenbergY]
      rw [TauCeti.heisenbergZ_lie, eq_comm, TauCeti.smul_heisenbergZ_eq_zero_iff] at hzy
      rw [hzy, zero_smul] at hz_eq
      exact TauCeti.heisenbergZ_ne_zero (R := K) hz_eq
    · apply hxZ
      have : x = (x + z) - z := by abel
      rw [this]
      exact (LieAlgebra.center K L).sub_mem hZ hzZ

/-- Proposition 2.8 (sharp repair): if $M$ is a maximal independent set of $\Gamma_L$ and
$P = \mathcal{P}(M)$ is a representative section for $M$, then
$A = \mathrm{span}_K P \oplus Z(L)$ forms an abelian Lie subalgebra of $L$ that is maximal
among all abelian Lie subalgebras of $L$. -/
theorem isMaximalAbelian_span_union_center_of_maximalIndepSet
    (L : Type*) [LieRing L] [LieAlgebra K L]
    (M : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) (P : Set L)
    (hMindep : (nonCommutingGraph K L).IsIndepSet M)
    (hMmax : ∀ M', (nonCommutingGraph K L).IsIndepSet M' → M ⊆ M' → M' = M)
    (hP : IsRepSet K L M P) :
    let A := Submodule.span K P ⊔ (LieAlgebra.center K L).toSubmodule
    (∀ a ∈ A, ∀ b ∈ A, ⁅a, b⁆ = 0) ∧
      (∀ T : LieSubalgebra K L, IsLieAbelian T → A ≤ T.toSubmodule → T.toSubmodule = A) := by
  intro A
  have hcomm : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ⁅p₁, p₂⁆ = 0 := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨hp₁Z, hu₁⟩ := hP.1 p₁ hp₁
    obtain ⟨hp₂Z, hu₂⟩ := hP.1 p₂ hp₂
    by_cases heq : nonCommutingVertex K L p₁ hp₁Z = nonCommutingVertex K L p₂ hp₂Z
    · have hp12 : p₁ = p₂ :=
        (hP.2 _ hu₁).unique ⟨hp₁, hp₁Z, rfl⟩ ⟨hp₂, hp₂Z, heq.symm⟩
      rw [hp12, lie_self]
    · by_contra hne
      exact hMindep hu₁ hu₂ heq ((nonCommutingGraph_adj_vertex K L hp₁Z hp₂Z).mpr hne)
  refine ⟨fun a ha b hb ↦ lie_eq_zero_of_pairwise_comm K L hcomm ha hb, ?_⟩
  intro T hTab hAT
  apply le_antisymm _ hAT
  intro t htT
  by_cases htZ : t ∈ LieAlgebra.center K L
  · exact Submodule.mem_sup_right htZ
  · let u := nonCommutingVertex K L t htZ
    have hinsert : (nonCommutingGraph K L).IsIndepSet (insert u M) := by
      rintro w₁ (rfl | hw₁) w₂ (rfl | hw₂) hne hadj
      · exact hne rfl
      · obtain ⟨p, ⟨hpP, hpZ, rfl⟩, -⟩ := hP.2 w₂ hw₂
        have hpT : p ∈ T := hAT (Submodule.mem_sup_left (Submodule.subset_span hpP))
        have htp : ⁅t, p⁆ = 0 := congrArg Subtype.val (hTab.trivial ⟨t, htT⟩ ⟨p, hpT⟩)
        exact ((nonCommutingGraph_adj_vertex K L htZ hpZ).mp hadj) htp
      · obtain ⟨p, ⟨hpP, hpZ, rfl⟩, -⟩ := hP.2 w₁ hw₁
        have hpT : p ∈ T := hAT (Submodule.mem_sup_left (Submodule.subset_span hpP))
        have htp : ⁅t, p⁆ = 0 := congrArg Subtype.val (hTab.trivial ⟨t, htT⟩ ⟨p, hpT⟩)
        exact ((nonCommutingGraph_adj_vertex K L hpZ htZ).mp hadj)
          (by rw [← lie_skew, htp, neg_zero])
      · exact hMindep hw₁ hw₂ hne hadj
    have heqM : insert u M = M := hMmax (insert u M) hinsert (Set.subset_insert u M)
    have huM : u ∈ M := heqM ▸ Set.mem_insert u M
    obtain ⟨p, ⟨hpP, hpZ, hpu⟩, -⟩ := hP.2 u huM
    obtain ⟨c, hc⟩ := (nonCommutingVertex_eq_iff K L htZ hpZ).mp hpu.symm
    have ht_eq : t = (c : K) • p + (t - (c : K) • p) := by abel
    rw [ht_eq]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span hpP)) hc

end Proposition2_8

section Theorem2_10

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Theorem 2.11: if $\Gamma_L$ contains no infinite independent set, then the independence
number $\alpha(\Gamma_L)$ is finite (uniformly bounding the size of every finite independent
set). When $\Gamma_L$ is not complete, $K$ must be a finite field. -/
theorem finite_indepNum_of_no_infinite_indepSet [FiniteDimensional K L]
    (hfin : ∀ I : Set (Projectivization K (L ⧸ LieAlgebra.center K L)),
      (nonCommutingGraph K L).IsIndepSet I → I.Finite) :
    ∃ N : ℕ, ∀ (n : ℕ) (s : Finset (Projectivization K (L ⧸ LieAlgebra.center K L))),
      (nonCommutingGraph K L).IsNIndepSet n s → n ≤ N := by
  by_cases htop : nonCommutingGraph K L = ⊤
  · refine ⟨1, fun n s hs ↦ ?_⟩
    rw [SimpleGraph.isNIndepSet_iff] at hs
    by_contra hlt
    have h1lt : 1 < s.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    have hadj : (nonCommutingGraph K L).Adj u v := by rw [htop]; exact huv
    exact hs.1 hu hv huv hadj
  · have hex_nadj :
        ∃ u v : Projectivization K (L ⧸ LieAlgebra.center K L),
          u ≠ v ∧ ¬ (nonCommutingGraph K L).Adj u v := by
      by_contra hall
      push Not at hall
      apply htop
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun huv ↦ hall u v huv⟩
    obtain ⟨u, v, huv, hnadj⟩ := hex_nadj
    set x := liftQuotVertex K L u
    set y := liftQuotVertex K L v
    have hxZ : x ∉ LieAlgebra.center K L := liftQuotVertex_notMem_center K L u
    have hyZ : y ∉ LieAlgebra.center K L := liftQuotVertex_notMem_center K L v
    have hxy : ⁅x, y⁆ = 0 := by
      by_contra hne
      apply hnadj
      rw [← nonCommutingVertex_liftQuotVertex K L u, ← nonCommutingVertex_liftQuotVertex K L v]
      exact (nonCommutingGraph_adj_vertex K L hxZ hyZ).mpr hne
    have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
    have hlin : ∀ a b : K, a • centerQuotMk K L x + b • centerQuotMk K L y = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_cases hb : b = 0
      · simp only [hb, zero_smul, add_zero, smul_eq_zero] at hab
        exact ⟨hab.resolve_right ((centerQuotMk_ne_zero_iff K L x).mpr hxZ), hb⟩
      · exfalso
        apply huv
        rw [← nonCommutingVertex_liftQuotVertex K L u, ← nonCommutingVertex_liftQuotVertex K L v]
        have ha : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_smul, zero_add, smul_eq_zero] at hab
          exact hb (hab.resolve_right ((centerQuotMk_ne_zero_iff K L y).mpr hyZ))
        refine (nonCommutingVertex_eq_iff' K L hxZ hyZ).mpr ⟨-a⁻¹ * b, ?_, ?_⟩
        · intro h0
          rcases mul_eq_zero.mp h0 with hai | hb0
          · exact inv_ne_zero ha (neg_eq_zero.mp hai)
          · exact hb hb0
        · rw [← centerQuotMk_eq_zero_iff, map_sub, map_smul]
          have h1 : a • centerQuotMk K L x = -(b • centerQuotMk K L y) :=
            eq_neg_of_add_eq_zero_left hab
          have h2 : centerQuotMk K L x = (-a⁻¹ * b) • centerQuotMk K L y := by
            calc centerQuotMk K L x = a⁻¹ • (a • centerQuotMk K L x) := by
                  rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
              _ = a⁻¹ • -(b • centerQuotMk K L y) := by rw [h1]
              _ = (-a⁻¹ * b) • centerQuotMk K L y := by
                  rw [smul_neg, ← neg_smul, smul_smul]
          rw [h2]
          exact sub_self ((-a⁻¹ * b) • centerQuotMk K L y)
    have hxyZ : ∀ α : K, x + α • y ∉ LieAlgebra.center K L := by
      intro α hZ
      rw [← centerQuotMk_eq_zero_iff, map_add, map_smul] at hZ
      have hZ' : (1 : K) • centerQuotMk K L x + α • centerQuotMk K L y = 0 := by
        simpa using hZ
      exact one_ne_zero (hlin 1 α hZ').1
    let f : K → Projectivization K (L ⧸ LieAlgebra.center K L) :=
      fun α ↦ nonCommutingVertex K L (x + α • y) (hxyZ α)
    have hf_inj : Function.Injective f := by
      intro α β heq
      obtain ⟨c, hc⟩ := (nonCommutingVertex_eq_iff K L (hxyZ α) (hxyZ β)).mp heq
      have hc₀ : centerQuotMk K L ((x + α • y) - (c : K) • (x + β • y)) = 0 :=
        (centerQuotMk_eq_zero_iff K L _).mpr hc
      rw [map_sub, map_add, map_smul, map_smul, map_add, map_smul] at hc₀
      have hcomb : (1 - (c : K)) • centerQuotMk K L x +
          (α - (c : K) * β) • centerQuotMk K L y = 0 := by
        calc (1 - (c : K)) • centerQuotMk K L x + (α - (c : K) * β) • centerQuotMk K L y
            = (centerQuotMk K L x + α • centerQuotMk K L y) -
                (c : K) • (centerQuotMk K L x + β • centerQuotMk K L y) := by
              rw [sub_smul, one_smul, sub_smul, smul_add, smul_smul]
              abel
          _ = 0 := hc₀
      obtain ⟨hc1, hαβ⟩ := hlin _ _ hcomb
      have hc_eq : (c : K) = 1 := (sub_eq_zero.mp hc1).symm
      rw [hc_eq, one_mul, sub_eq_zero] at hαβ
      exact hαβ
    have hrange_indep : (nonCommutingGraph K L).IsIndepSet (Set.range f) := by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ _ hadj
      have hcomm : ⁅x + α • y, x + β • y⁆ = 0 := by
        simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxy, hyx]
      exact ((nonCommutingGraph_adj_vertex K L (hxyZ α) (hxyZ β)).mp hadj) hcomm
    have hrange_fin : (Set.range f).Finite := hfin (Set.range f) hrange_indep
    have : Finite K := (Set.finite_range_iff hf_inj).mp hrange_fin
    have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
    let : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
    refine ⟨Nat.card (Projectivization K (L ⧸ LieAlgebra.center K L)), fun n s hs ↦ ?_⟩
    rw [SimpleGraph.isNIndepSet_iff] at hs
    rw [← hs.2, Nat.card_eq_fintype_card]
    exact s.card_le_univ

end Theorem2_10

section DominationResults

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Theorem 2.12: a singleton $\{[x]\}$ is a dominating set of $\Gamma_L$ if
and only if $C_L(x) = \mathrm{span}_K \{x\} \oplus Z(L)$. -/
theorem isDominatingSet_singleton_iff {x : L} (hx : x ∉ LieAlgebra.center K L) :
    (nonCommutingGraph K L).IsDominatingSet {nonCommutingVertex K L x hx} ↔
      (centralizerElem K L x).toSubmodule =
        Submodule.span K ({x} : Set L) ⊔ (LieAlgebra.center K L).toSubmodule := by
  constructor
  · intro hdom
    apply le_antisymm
    · intro y hy
      rw [mem_span_singleton_sup_center_iff K L hx]
      by_cases hyZ : y ∈ LieAlgebra.center K L
      · exact Or.inl hyZ
      · right
        refine ⟨hyZ, ?_⟩
        by_contra hne
        have hadj : (nonCommutingGraph K L).Adj
            (nonCommutingVertex K L y hyZ) (nonCommutingVertex K L x hx) := by
          obtain ⟨v, hv, hadj⟩ := hdom (nonCommutingVertex K L y hyZ) hne
          rw [Set.mem_singleton_iff] at hv
          rwa [hv] at hadj
        exact ((nonCommutingGraph_adj_vertex K L hyZ hx).mp hadj) ((mem_centralizerElem K L).mp hy)
    · refine sup_le ?_ (center_le_centralizerElem K L x)
      rw [Submodule.span_singleton_le_iff_mem]
      exact self_mem_centralizerElem K L x
  · intro hC u hu
    rw [Set.mem_singleton_iff] at hu
    refine ⟨nonCommutingVertex K L x hx, Set.mem_singleton _, ?_⟩
    rw [← nonCommutingVertex_liftQuotVertex K L u, nonCommutingGraph_adj_vertex]
    intro hyx
    have hyC : liftQuotVertex K L u ∈ (centralizerElem K L x).toSubmodule :=
      (mem_centralizerElem K L).mpr hyx
    rw [hC, mem_span_singleton_sup_center_iff K L hx] at hyC
    rcases hyC with hyZ | ⟨_, heq⟩
    · exact liftQuotVertex_notMem_center K L u hyZ
    · apply hu
      rw [← nonCommutingVertex_liftQuotVertex K L u]
      exact heq

/-- Theorem 2.13: for any vertex set $S \subseteq V(\Gamma_L)$ and
representative section $P = \mathcal{P}(S)$, $S$ is a dominating set of $\Gamma_L$ if and only
if $C_L(P) \setminus Z(L) \subseteq \bigcup_{x \in P} (\mathrm{span}_K \{x\} \oplus Z(L))$. -/
theorem isDominatingSet_iff
    (S : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) (P : Set L)
    (hP : IsRepSet K L S P) :
    (nonCommutingGraph K L).IsDominatingSet S ↔
      ((centralizerSubalgebra K L P : Set L) \ (LieAlgebra.center K L : Set L)) ⊆
        ⋃ x ∈ P,
          ((Submodule.span K ({x} : Set L) ⊔ (LieAlgebra.center K L).toSubmodule : Submodule K L) :
            Set L) := by
  constructor
  · intro hdom y ⟨hyC, hyZ⟩
    have huS : nonCommutingVertex K L y hyZ ∈ S := by
      by_contra huS
      obtain ⟨v, hvS, hadj⟩ := hdom (nonCommutingVertex K L y hyZ) huS
      obtain ⟨p, ⟨hpP, hpZ, rfl⟩, -⟩ := hP.2 v hvS
      exact ((nonCommutingGraph_adj_vertex K L hyZ hpZ).mp hadj)
        ((mem_centralizerSubalgebra K L).mp hyC p hpP)
    obtain ⟨x, ⟨hxP, hxZ, hxu⟩, -⟩ := hP.2 (nonCommutingVertex K L y hyZ) huS
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    exact ⟨x, hxP, (mem_span_singleton_sup_center_iff K L hxZ y).mpr (Or.inr ⟨hyZ, hxu.symm⟩)⟩
  · intro hsub u huS
    by_contra hno
    push Not at hno
    set y := liftQuotVertex K L u
    have hyZ : y ∉ LieAlgebra.center K L := liftQuotVertex_notMem_center K L u
    have hyC : y ∈ (centralizerSubalgebra K L P : Set L) := by
      rw [SetLike.mem_coe, mem_centralizerSubalgebra]
      intro p hpP
      obtain ⟨hpZ, hpS⟩ := hP.1 p hpP
      by_contra hne
      apply hno (nonCommutingVertex K L p hpZ) hpS
      rw [← nonCommutingVertex_liftQuotVertex K L u]
      exact (nonCommutingGraph_adj_vertex K L hyZ hpZ).mpr hne
    have hy_mem := hsub ⟨hyC, hyZ⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hy_mem
    obtain ⟨x, hxP, hy_span⟩ := hy_mem
    obtain ⟨hxZ, hxS⟩ := hP.1 x hxP
    rcases (mem_span_singleton_sup_center_iff K L hxZ y).mp hy_span with hyZ' | ⟨_, heq⟩
    · exact hyZ hyZ'
    · apply huS
      rw [← nonCommutingVertex_liftQuotVertex K L u, heq]
      exact hxS

/-- Corollary 2.14: for any Lie algebra $L$ over a field $K$ with a
Cartan subalgebra $H$ (which is self-normalizing), the projective space $P(H)$ is a dominating
set of $\Gamma_L$. -/
theorem isDominatingSet_projectivization_cartan (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    (nonCommutingGraph K L).IsDominatingSet
      {u : Projectivization K (L ⧸ LieAlgebra.center K L) |
        ∃ h ∈ H, ∃ (hh : h ∉ LieAlgebra.center K L), nonCommutingVertex K L h hh = u} := by
  set S : Set (Projectivization K (L ⧸ LieAlgebra.center K L)) :=
    {u | ∃ h ∈ H, ∃ (hh : h ∉ LieAlgebra.center K L), nonCommutingVertex K L h hh = u}
  obtain ⟨P, hP⟩ := exists_isRepSet K L S
  rw [isDominatingSet_iff K L S P hP]
  intro y ⟨hyC, hyZ⟩
  have hyH_norm : y ∈ H.normalizer := by
    rw [H.mem_normalizer_iff]
    intro h hhH
    by_cases hhZ : h ∈ LieAlgebra.center K L
    · rw [← lie_skew, (mem_center_iff K L).mp hhZ y, neg_zero]
      exact H.zero_mem
    · have hvS : nonCommutingVertex K L h hhZ ∈ S := ⟨h, hhH, hhZ, rfl⟩
      obtain ⟨p, ⟨hpP, hpZ, hpv⟩, -⟩ := hP.2 _ hvS
      obtain ⟨c, hc⟩ := (nonCommutingVertex_eq_iff K L hpZ hhZ).mp hpv
      have hcomm : ⁅y, p⁆ = 0 := (mem_centralizerSubalgebra K L).mp hyC p hpP
      have hcomm_diff : ⁅y, p - (c : K) • h⁆ = 0 := by
        rw [← lie_skew, (mem_center_iff K L).mp hc y, neg_zero]
      rw [lie_sub, lie_smul, hcomm, zero_sub, neg_eq_zero, smul_eq_zero] at hcomm_diff
      have hyh : ⁅y, h⁆ = 0 := hcomm_diff.resolve_left c.ne_zero
      rw [hyh]
      exact H.zero_mem
  have hyH : y ∈ H := by
    rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hyH_norm
  have hvS : nonCommutingVertex K L y hyZ ∈ S := ⟨y, hyH, hyZ, rfl⟩
  obtain ⟨x, ⟨hxP, hxZ, hxv⟩, -⟩ := hP.2 _ hvS
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  exact ⟨x, hxP, (mem_span_singleton_sup_center_iff K L hxZ y).mpr (Or.inr ⟨hyZ, hxv.symm⟩)⟩

/-- Theorem 2.15, part 1: for any basis $X = \{b_i\}_{i \in \iota}$ of
$L$, the projective image $\{[b_i] \mid b_i \notin Z(L)\}$ is a dominating set of $\Gamma_L$. -/
theorem isDominatingSet_of_basis {ι : Type*} (b : Module.Basis ι K L) :
    (nonCommutingGraph K L).IsDominatingSet
      {u : Projectivization K (L ⧸ LieAlgebra.center K L) |
        ∃ i : ι, ∃ (hi : b i ∉ LieAlgebra.center K L), nonCommutingVertex K L (b i) hi = u} := by
  intro u hu
  by_contra hno
  push Not at hno
  set y := liftQuotVertex K L u
  have hyZ : y ∉ LieAlgebra.center K L := liftQuotVertex_notMem_center K L u
  have hyb : ∀ i : ι, ⁅y, b i⁆ = 0 := by
    intro i
    by_cases hi : b i ∈ LieAlgebra.center K L
    · rw [← lie_skew, (mem_center_iff K L).mp hi y, neg_zero]
    · by_contra hne
      apply hno (nonCommutingVertex K L (b i) hi) ⟨i, hi, rfl⟩
      rw [← nonCommutingVertex_liftQuotVertex K L u]
      exact (nonCommutingGraph_adj_vertex K L hyZ hi).mpr hne
  apply hyZ
  rw [mem_center_iff]
  intro w
  have hw : w ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact hyb i
  | zero => simp
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
  | smul c u₁ _ ih => rw [lie_smul, ih, smul_zero]

/-- Theorem 2.15, part 2 (arbitrary field): for any finite basis
$X = \{b_i\}_{i \in \iota}$ of $L$ over an arbitrary field $K$, the projective image
$S = \{[b_i] \mid b_i \notin Z(L)\}$ is a finite dominating set of $\Gamma_L$ satisfying
$|S| \le |X \setminus Z(L)| < \infty$. -/
theorem exists_finset_isDominatingSet_card_le_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι K L) :
    ∃ S : Finset (Projectivization K (L ⧸ LieAlgebra.center K L)),
      (nonCommutingGraph K L).IsDominatingSet (S : Set _) ∧
        S.card ≤ {i : ι | b i ∉ LieAlgebra.center K L}.ncard ∧
        (S : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) =
          {u | ∃ i : ι, ∃ (hi : b i ∉ LieAlgebra.center K L),
            nonCommutingVertex K L (b i) hi = u} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let I₀ : Finset ι := Finset.univ.filter fun i : ι ↦ b i ∉ LieAlgebra.center K L
  have hI₀_mem : ∀ i : I₀, b i.1 ∉ LieAlgebra.center K L :=
    fun i ↦ (Finset.mem_filter.mp i.2).2
  let S : Finset (Projectivization K (L ⧸ LieAlgebra.center K L)) :=
    I₀.attach.image fun i ↦ nonCommutingVertex K L (b i.1) (hI₀_mem i)
  have hS_coe :
      (S : Set (Projectivization K (L ⧸ LieAlgebra.center K L))) =
        {u | ∃ i : ι, ∃ (hi : b i ∉ LieAlgebra.center K L),
          nonCommutingVertex K L (b i) hi = u} := by
    ext u
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i.1, hI₀_mem i, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, Finset.mem_attach _ _, rfl⟩
  have hS_dom : (nonCommutingGraph K L).IsDominatingSet (S : Set _) := by
    rw [hS_coe]
    exact isDominatingSet_of_basis K L b
  have hI₀_coe : (I₀ : Set ι) = {i : ι | b i ∉ LieAlgebra.center K L} := by
    ext i; simp [I₀]
  have hS_card : S.card ≤ {i : ι | b i ∉ LieAlgebra.center K L}.ncard := by
    calc S.card
        ≤ I₀.attach.card := Finset.card_image_le
      _ = I₀.card := Finset.card_attach
      _ = {i : ι | b i ∉ LieAlgebra.center K L}.ncard := by
          rw [← hI₀_coe, Set.ncard_coe_finset]
  exact ⟨S, hS_dom, hS_card, hS_coe⟩

/-- Theorem 2.15, part 2 (finite graph): whenever $\Gamma_L$ is finite,
for any finite basis $X = \{b_i\}_{i \in \iota}$ of $L$,
$\gamma(\Gamma_L) \le |X \setminus Z(L)|$. -/
theorem dominationNumber_nonCommutingGraph_le {ι : Type*} [Finite ι]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (b : Module.Basis ι K L) :
    (nonCommutingGraph K L).dominationNumber ≤ {i : ι | b i ∉ LieAlgebra.center K L}.ncard := by
  obtain ⟨S, hS_dom, hS_card, _⟩ := exists_finset_isDominatingSet_card_le_of_basis K L b
  exact ((nonCommutingGraph K L).dominationNumber_le_of_isDominatingSet hS_dom).trans hS_card

/-- Theorem 2.15, part 3: if $L$ is non-abelian and $X$ is a basis of $L$,
then $X \setminus Z(L)$ (the canonical representative set of $\{[x] \mid x \in X \setminus Z(L)\}$)
generates a non-abelian Lie subalgebra of $L$. -/
theorem not_isLieAbelian_lieSpan_of_basis {ι : Type*} (b : Module.Basis ι K L)
    (hna : ¬ IsLieAbelian L) :
    ¬ IsLieAbelian (LieSubalgebra.lieSpan K L (Set.range b \ (LieAlgebra.center K L : Set L))) := by
  intro hab
  apply hna
  rw [isLieAbelian_iff_forall_lie_eq_zero]
  have hbasis_comm : ∀ i j : ι, ⁅b i, b j⁆ = 0 := by
    intro i j
    by_cases hi : b i ∈ LieAlgebra.center K L
    · exact (mem_center_iff K L).mp hi (b j)
    by_cases hj : b j ∈ LieAlgebra.center K L
    · rw [← lie_skew, (mem_center_iff K L).mp hj (b i), neg_zero]
    have himem : b i ∈ LieSubalgebra.lieSpan K L
        (Set.range b \ (LieAlgebra.center K L : Set L)) :=
      LieSubalgebra.subset_lieSpan ⟨⟨i, rfl⟩, hi⟩
    have hjmem : b j ∈ LieSubalgebra.lieSpan K L
        (Set.range b \ (LieAlgebra.center K L : Set L)) :=
      LieSubalgebra.subset_lieSpan ⟨⟨j, rfl⟩, hj⟩
    exact congrArg Subtype.val (hab.trivial ⟨b i, himem⟩ ⟨b j, hjmem⟩)
  intro x y
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  have hy : y ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hix =>
    obtain ⟨i, rfl⟩ := hix
    induction hy using Submodule.span_induction with
    | mem _ hjy =>
      obtain ⟨j, rfl⟩ := hjy
      exact hbasis_comm i j
    | zero => simp
    | add u v _ _ ihu ihv => rw [lie_add, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [lie_smul, ihu, smul_zero]
  | zero => simp
  | add u v _ _ ihu ihv => rw [add_lie, ihu, ihv, add_zero]
  | smul c u _ ihu => rw [smul_lie, ihu, smul_zero]

/-- Structural dimension identity behind Corollary 2.16 (`main.tex:384-389`): if $L$ is
finite-dimensional with $\dim(L / Z(L)) = 2$, then every non-central element $x \notin Z(L)$ has
$\dim(C_L(x) / Z(L)) = 1$. -/
theorem finrank_map_centralizerElem_eq_one_of_codim_center_two [FiniteDimensional K L]
    (hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2)
    {x : L} (hx : x ∉ LieAlgebra.center K L) :
    Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L)) = 1 := by
  let CQ : Submodule K (L ⧸ LieAlgebra.center K L) :=
    (centralizerElem K L x).toSubmodule.map (centerQuotMk K L)
  have h1_le : 1 ≤ Module.finrank K CQ := by
    have hmem : centerQuotMk K L x ∈ CQ :=
      Submodule.mem_map_of_mem (self_mem_centralizerElem K L x)
    have hne0 : centerQuotMk K L x ≠ 0 := (centerQuotMk_ne_zero_iff K L x).mpr hx
    have hnt : Nontrivial CQ := Submodule.nontrivial_iff_ne_bot.mpr (by
      intro hbot
      apply hne0
      have h0 : centerQuotMk K L x ∈ (⊥ : Submodule K (L ⧸ LieAlgebra.center K L)) :=
        hbot ▸ hmem
      exact (Submodule.mem_bot K).mp h0)
    exact Module.finrank_pos_iff.mpr hnt
  have hle2 : Module.finrank K CQ ≤ 2 := by
    calc Module.finrank K CQ
        ≤ Module.finrank K (L ⧸ LieAlgebra.center K L) := Submodule.finrank_le CQ
      _ = 2 := hcodim
  have hne2 : Module.finrank K CQ ≠ 2 := by
    intro heq2
    have htop : CQ = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [heq2, hcodim]
    apply hx
    rw [mem_center_iff]
    intro y
    have hyCQ : centerQuotMk K L y ∈ CQ := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨c, hcC, hc_eq⟩ := Submodule.mem_map.mp hyCQ
    have hdiff : y - c ∈ LieAlgebra.center K L := by
      rw [← centerQuotMk_eq_zero_iff, map_sub, hc_eq, sub_self]
    have h1 : ⁅y - c, x⁆ = 0 := (mem_center_iff K L).mp hdiff x
    have h2 : ⁅c, x⁆ = 0 := (mem_centralizerElem K L).mp hcC
    have hyx : ⁅y, x⁆ = 0 := by
      calc ⁅y, x⁆ = ⁅(y - c) + c, x⁆ := by abel_nf
        _ = ⁅y - c, x⁆ + ⁅c, x⁆ := add_lie (y - c) c x
        _ = 0 := by rw [h1, h2, add_zero]
    rw [← lie_skew, hyx, neg_zero]
  change Module.finrank K CQ = 1
  omega

/-- Over an arbitrary field $K$, if $L$ is finite-dimensional with $\dim(L / Z(L)) = 2$, then
every singleton vertex $\{u\}$ is a dominating set of $\Gamma_L$. -/
theorem isDominatingSet_singleton_of_codim_center_two [FiniteDimensional K L]
    (hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2)
    (u : Projectivization K (L ⧸ LieAlgebra.center K L)) :
    (nonCommutingGraph K L).IsDominatingSet {u} := by
  set x := liftQuotVertex K L u
  have hx := liftQuotVertex_notMem_center K L u
  have hCQ1 : Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L)) = 1 :=
    finrank_map_centralizerElem_eq_one_of_codim_center_two K L hcodim hx
  let S₁ : Submodule K L := Submodule.span K ({x} : Set L)
  have hS₁_le : S₁.map (centerQuotMk K L) ≤
      (centralizerElem K L x).toSubmodule.map (centerQuotMk K L) := by
    apply Submodule.map_mono
    rw [Submodule.span_singleton_le_iff_mem]
    exact self_mem_centralizerElem K L x
  have hS₁_map : S₁.map (centerQuotMk K L) =
      Submodule.span K ({centerQuotMk K L x} : Set (L ⧸ LieAlgebra.center K L)) := by
    rw [Submodule.map_span, Set.image_singleton]
  have hS₁_rk : Module.finrank K (S₁.map (centerQuotMk K L)) = 1 := by
    rw [hS₁_map]
    exact finrank_span_singleton ((centerQuotMk_ne_zero_iff K L x).mpr hx)
  have hmap_eq : S₁.map (centerQuotMk K L) =
      (centralizerElem K L x).toSubmodule.map (centerQuotMk K L) :=
    Submodule.eq_of_le_of_finrank_eq hS₁_le (hS₁_rk.trans hCQ1.symm)
  have hC_eq : (centralizerElem K L x).toSubmodule =
      S₁ ⊔ (LieAlgebra.center K L).toSubmodule := by
    apply le_antisymm
    · intro y hy
      have hy_map : centerQuotMk K L y ∈ S₁.map (centerQuotMk K L) := by
        rw [hmap_eq]
        exact Submodule.mem_map_of_mem hy
      obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hy_map
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hdiff : y - c • x ∈ LieAlgebra.center K L := by
        rw [← centerQuotMk_eq_zero_iff, map_sub, hw_eq, sub_self]
      have hy_eq : y = c • x + (y - c • x) := by abel
      rw [hy_eq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))) hdiff
    · refine sup_le ?_ (center_le_centralizerElem K L x)
      rw [Submodule.span_singleton_le_iff_mem]
      exact self_mem_centralizerElem K L x
  rw [← nonCommutingVertex_liftQuotVertex K L u, isDominatingSet_singleton_iff]
  exact hC_eq

/-- Case-2 refutation of Corollary 2.16 (`main.tex:384-389`, `arXiv:2505.00726`) over an arbitrary
field $K$: under all standing and non-contradictory hypotheses (`FiniteDimensional K L`,
`¬ IsLieAbelian L`, and $\dim(L / Z(L)) = 2$), every non-central $x$ satisfies
$\dim(C_L(x)/Z(L)) = 1$ (refuting $\forall x \notin Z(L),\ 1 < \dim(C_L(x)/Z(L))$), and every
singleton $\{u\}$ dominates $\Gamma_L$. -/
theorem refute_corollary_2_16_codim_center_two [FiniteDimensional K L]
    (hna : ¬ IsLieAbelian L)
    (hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2) :
    (∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L)) = 1) ∧
    ¬ (∀ x : L, x ∉ LieAlgebra.center K L →
      1 < Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L))) ∧
    (∀ u : Projectivization K (L ⧸ LieAlgebra.center K L),
      (nonCommutingGraph K L).IsDominatingSet {u}) := by
  have h1 : ∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L)) = 1 :=
    fun _ hx ↦ finrank_map_centralizerElem_eq_one_of_codim_center_two K L hcodim hx
  refine ⟨h1, fun hgt ↦ ?_, fun u ↦ isDominatingSet_singleton_of_codim_center_two K L hcodim u⟩
  obtain ⟨u, _, _⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
  have hx := liftQuotVertex_notMem_center K L u
  have heq := h1 _ hx
  have hlt := hgt _ hx
  omega

/-- Corrected domination number for finite-dimensional non-abelian Lie algebras with
$\dim(L / Z(L)) = 2$ and finite $\Gamma_L$: $\gamma(\Gamma_L) = 1$ (Corollary 2.16 repair). -/
theorem dominationNumber_eq_one_of_codim_center_two [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (hna : ¬ IsLieAbelian L)
    (hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2) :
    (nonCommutingGraph K L).dominationNumber = 1 := by
  classical
  obtain ⟨u₀, _, _⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
  have : Nonempty (Projectivization K (L ⧸ LieAlgebra.center K L)) := ⟨u₀⟩
  apply le_antisymm
  · have hdom := isDominatingSet_singleton_of_codim_center_two K L hcodim u₀
    have hle := (nonCommutingGraph K L).dominationNumber_le_of_isDominatingSet
      (S := {u₀}) (by simpa using hdom)
    simpa using hle
  · exact (nonCommutingGraph K L).one_le_dominationNumber_of_nonempty

/-- Case-2 refutation of Corollary 2.16 (`main.tex:384-389`, `arXiv:2505.00726`) for finite graphs:
under `FiniteDimensional K L`, `¬ IsLieAbelian L`, $\dim(L / Z(L)) = 2$, and finite $\Gamma_L$,
$\dim(C_L(x)/Z(L)) = 1$ for all $x \notin Z(L)$ (refuting $> 1$) and
$\gamma(\Gamma_L) = 1 \neq 2$. -/
theorem refute_corollary_2_16_dominationNumber [FiniteDimensional K L]
    [Fintype (Projectivization K (L ⧸ LieAlgebra.center K L))]
    (hna : ¬ IsLieAbelian L)
    (hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2) :
    (∀ x : L, x ∉ LieAlgebra.center K L →
      Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L)) = 1) ∧
    ¬ (∀ x : L, x ∉ LieAlgebra.center K L →
      1 < Module.finrank K ((centralizerElem K L x).toSubmodule.map (centerQuotMk K L))) ∧
    (nonCommutingGraph K L).dominationNumber = 1 ∧
    (nonCommutingGraph K L).dominationNumber ≠ 2 := by
  have hcod := refute_corollary_2_16_codim_center_two K L hna hcodim
  have hdom := dominationNumber_eq_one_of_codim_center_two K L hna hcodim
  exact ⟨hcod.1, hcod.2.1, hdom, by rw [hdom]; decide⟩

/-- Joint non-vacuity and concrete counterexample witness for Corollary 2.16:
$\mathfrak{h}_3(\mathbb{F}_2)$ (`TauCeti.heisenberg (ZMod 2)`) satisfies all standing and
non-contradictory hypotheses (`FiniteDimensional`, `¬ IsLieAbelian`, $\dim(L / Z(L)) = 2$, finite
$\Gamma_L$), with $\dim(C_L(x)/Z(L)) = 1$ for every $x \notin Z(L)$ and
$\gamma(\Gamma_L) = 1 \neq 2$. -/
theorem exists_nonAbelian_codim_center_two_witness :
    ∃ (instF : Fintype (Projectivization (ZMod 2)
      (TauCeti.heisenberg (ZMod 2) ⧸
        LieAlgebra.center (ZMod 2) (TauCeti.heisenberg (ZMod 2))))),
      ¬ IsLieAbelian (TauCeti.heisenberg (ZMod 2)) ∧
      Module.finrank (ZMod 2)
        (TauCeti.heisenberg (ZMod 2) ⧸
          LieAlgebra.center (ZMod 2) (TauCeti.heisenberg (ZMod 2))) = 2 ∧
      (∀ x : TauCeti.heisenberg (ZMod 2),
        x ∉ LieAlgebra.center (ZMod 2) (TauCeti.heisenberg (ZMod 2)) →
        Module.finrank (ZMod 2)
          ((centralizerElem (ZMod 2) (TauCeti.heisenberg (ZMod 2)) x).toSubmodule.map
            (centerQuotMk (ZMod 2) (TauCeti.heisenberg (ZMod 2)))) = 1) ∧
      ¬ (∀ x : TauCeti.heisenberg (ZMod 2),
        x ∉ LieAlgebra.center (ZMod 2) (TauCeti.heisenberg (ZMod 2)) →
        1 < Module.finrank (ZMod 2)
          ((centralizerElem (ZMod 2) (TauCeti.heisenberg (ZMod 2)) x).toSubmodule.map
            (centerQuotMk (ZMod 2) (TauCeti.heisenberg (ZMod 2))))) ∧
      @SimpleGraph.dominationNumber _ instF
        (nonCommutingGraph (ZMod 2) (TauCeti.heisenberg (ZMod 2))) = 1 ∧
      @SimpleGraph.dominationNumber _ instF
        (nonCommutingGraph (ZMod 2) (TauCeti.heisenberg (ZMod 2))) ≠ 2 := by
  let K := ZMod 2
  let L := TauCeti.heisenberg K
  have hna : ¬ IsLieAbelian L := TauCeti.not_isLieAbelian_heisenberg K
  have hcodim : Module.finrank K (L ⧸ LieAlgebra.center K L) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank (LieAlgebra.center K L).toSubmodule
    have hL : Module.finrank K L = 3 := TauCeti.finrank_heisenberg K
    have hZ : Module.finrank K (LieAlgebra.center K L).toSubmodule = 1 := by
      rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ]
      exact finrank_span_singleton (TauCeti.heisenbergZ_ne_zero (R := K))
    change Module.finrank K (L ⧸ LieAlgebra.center K L) +
      Module.finrank K (LieAlgebra.center K L).toSubmodule = Module.finrank K L at hsum
    omega
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  let instF : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  have href := @refute_corollary_2_16_dominationNumber K L _ _ _ _ instF hna hcodim
  exact ⟨instF, hna, hcodim, href.1, href.2.1, href.2.2.1, href.2.2.2⟩

end DominationResults

section SemisimpleComplex

private lemma exists_forall_root_apply_ne_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ h₀ : H, ∀ α : H.root, (α : H → ℂ) h₀ ≠ 0 := by
  classical
  suffices ∀ s : Finset H.root, ∃ h₀ : H, ∀ α ∈ s, (α : H → ℂ) h₀ ≠ 0 by
    obtain ⟨h₀, hh₀⟩ := this Finset.univ
    exact ⟨h₀, fun α ↦ hh₀ α (Finset.mem_univ α)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert α s hα ih =>
    obtain ⟨h, hh⟩ := ih
    by_cases hαh : (α : H → ℂ) h ≠ 0
    · refine ⟨h, fun β hβ ↦ ?_⟩
      rcases Finset.mem_insert.mp hβ with rfl | hβs
      · exact hαh
      · exact hh β hβs
    · push Not at hαh
      have hα_nz : (α : H → ℂ) ≠ 0 := (Finset.mem_filter.mp α.2).2
      obtain ⟨v, hv⟩ : ∃ v : H, (α : H → ℂ) v ≠ 0 := Function.ne_iff.mp hα_nz
      let bad : Finset ℂ :=
        insert 0 (s.image fun β : H.root ↦ -((β : H → ℂ) h / (β : H → ℂ) v))
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      have hc0 : c ≠ 0 := fun h0 ↦ hc (Finset.mem_insert.mpr (Or.inl h0))
      refine ⟨h + c • v, fun β hβ ↦ ?_⟩
      rcases Finset.mem_insert.mp hβ with rfl | hβs
      · rw [map_add, map_smul, hαh, zero_add, smul_eq_mul]
        exact mul_ne_zero hc0 hv
      · intro hzero
        rw [map_add, map_smul, smul_eq_mul] at hzero
        have hβv : (β : H → ℂ) v ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hzero
          exact hh β hβs hzero
        have hc_eq : c = -((β : H → ℂ) h / (β : H → ℂ) v) := by
          have h1 : c * (β : H → ℂ) v = -(β : H → ℂ) h := by
            rwa [add_comm, add_eq_zero_iff_eq_neg] at hzero
          rw [← neg_div, ← h1, mul_div_cancel_right₀ _ hβv]
        exact hc (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨β, hβs, hc_eq.symm⟩)))

private lemma finrank_cartan_le_finrank_centralizerElem
    (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (x : L) :
    Module.finrank ℂ H ≤ Module.finrank ℂ (centralizerElem ℂ L x) := by
  classical
  let : Module ℚ L := Module.compHom L (algebraMap ℚ ℂ)
  let : LieAlgebra ℚ L :=
    { lie_smul := fun q u v ↦ by
        change ⁅u, (algebraMap ℚ ℂ q) • v⁆ = (algebraMap ℚ ℂ q) • ⁅u, v⁆
        exact lie_smul _ u v }
  let b := Module.finBasis ℂ L
  obtain ⟨q, hq0, hq⟩ := H.exists_ne_zero_forall_eval_ne_zero_mem_intCartan b
  have hvan := Module.Basis.vanishingIdeal_setOfPred_isCentralizerRegular_eq_bot b
  have hnot_mem : q ∉ MvPolynomial.vanishingIdeal ℂ
      (b.equivFun '' {y : L | LieAlgebra.IsCentralizerRegular ℂ y}) := by
    rw [hvan, Ideal.mem_bot]
    exact hq0
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_mem
  push Not at hnot_mem
  obtain ⟨v, ⟨y, hy_reg, rfl⟩, hyq⟩ := hnot_mem
  obtain ⟨g, hg, h, hhH, hgh⟩ := hq y hyq
  have hh_reg : LieAlgebra.IsCentralizerRegular ℂ h := by
    have heq : (TauCeti.intLieAlgebraLieEquiv ⟨g, hg⟩) h = y := by
      rw [TauCeti.intLieAlgebraLieEquiv_apply]
      exact hgh
    have hy_reg' : LieAlgebra.IsCentralizerRegular ℂ
        ((TauCeti.intLieAlgebraLieEquiv ⟨g, hg⟩) h) := by
      rwa [heq]
    exact (LieEquiv.isCentralizerRegular_apply_iff _).mp hy_reg'
  have hker_le :=
    (LieAlgebra.isCentralizerRegular_iff_forall_finrank_ker_le.mp hh_reg) x
  have hker_eq : ∀ z : L,
      LinearMap.ker (LieAlgebra.ad ℂ L z) = (centralizerElem ℂ L z).toSubmodule := by
    intro z
    ext w
    rw [LinearMap.mem_ker, LieAlgebra.ad_apply, LieSubalgebra.mem_toSubmodule,
      mem_centralizerElem, ← lie_skew, neg_eq_zero]
  have hAb : IsLieAbelian H :=
    LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ L H
  have hH_le : H.toSubmodule ≤ (centralizerElem ℂ L h).toSubmodule := by
    intro u hu
    rw [LieSubalgebra.mem_toSubmodule, mem_centralizerElem]
    exact congrArg Subtype.val (hAb.trivial ⟨u, hu⟩ ⟨h, hhH⟩)
  calc Module.finrank ℂ H
      = Module.finrank ℂ H.toSubmodule := rfl
    _ ≤ Module.finrank ℂ (centralizerElem ℂ L h).toSubmodule :=
        Submodule.finrank_mono hH_le
    _ = Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ L h)) := by
        rw [hker_eq]
    _ ≤ Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ L x)) := hker_le
    _ = Module.finrank ℂ (centralizerElem ℂ L x).toSubmodule := by
        rw [hker_eq]
    _ = Module.finrank ℂ (centralizerElem ℂ L x) := rfl

/-- Corollary 2.17: if $L$ is a finite-dimensional semisimple Lie algebra over $\mathbb{C}$ of
rank $\dim H > 1$, then $\Gamma_L$ admits a dominating set of cardinality $2$ and no dominating set
of cardinality strictly less than $2$. -/
theorem dominationNumber_eq_two_of_semisimple_complex
    (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (hrank : 1 < Module.finrank ℂ H) :
    (∃ S : Finset (Projectivization ℂ (L ⧸ LieAlgebra.center ℂ L)),
        S.card = 2 ∧ (nonCommutingGraph ℂ L).IsDominatingSet (S : Set _)) ∧
      (∀ S : Finset (Projectivization ℂ (L ⧸ LieAlgebra.center ℂ L)),
        (nonCommutingGraph ℂ L).IsDominatingSet (S : Set _) → 2 ≤ S.card) := by
  classical
  have hZ_bot : LieAlgebra.center ℂ L = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have had0 : LieModule.toEnd ℂ L L z = 0 := by
      ext y; exact (mem_center_iff ℂ L).mp hz y
    have hker : z ∈ LinearMap.ker (LieModule.traceForm ℂ L L) := by
      ext y
      simp [LieModule.traceForm_apply_apply, had0]
    rwa [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
  have hnotZ : ∀ x : L, x ≠ 0 → x ∉ LieAlgebra.center ℂ L := by
    intro x hx hxZ
    rw [hZ_bot] at hxZ
    exact hx hxZ
  have : IsLieAbelian H := LieAlgebra.IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℂ L H
  obtain ⟨h₀, hh₀⟩ := exists_forall_root_apply_ne_zero H
  have hroot_nonempty : H.root.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hspan := LieAlgebra.IsKilling.span_weight_isNonZero_eq_top ℂ L H
    have hset_empty : ({α : LieModule.Weight ℂ H L | α.IsNonZero}.image
        (LieModule.Weight.toLinear ℂ H L)) = ∅ := by
      ext φ
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro α hα _
      have : α ∈ H.root := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
      rw [hemp] at this
      exact Finset.notMem_empty α this
    rw [hset_empty, Submodule.span_empty] at hspan
    have hfr_dual : Module.finrank ℂ (Module.Dual ℂ H) = Module.finrank ℂ H :=
      Subspace.dual_finrank_eq
    have hfr_top : Module.finrank ℂ (⊤ : Submodule ℂ (Module.Dual ℂ H)) = 0 := by
      rw [← hspan, finrank_bot]
    rw [finrank_top, hfr_dual] at hfr_top
    omega
  obtain ⟨α₀, hα₀⟩ := hroot_nonempty
  have hh₀_ne : (h₀ : L) ≠ 0 := by
    intro h0
    have hh₀_sub : h₀ = 0 := Subtype.ext h0
    have := hh₀ ⟨α₀, hα₀⟩
    rw [hh₀_sub, map_zero] at this
    exact this rfl
  let x_root : H.root → L := fun α ↦ Classical.choose (LieModule.Weight.exists_ne_zero α.1)
  have hx_mem : ∀ α : H.root, x_root α ∈ LieAlgebra.rootSpace H α.1 :=
    fun α ↦ (Classical.choose_spec (LieModule.Weight.exists_ne_zero α.1)).1
  have hx_ne : ∀ α : H.root, x_root α ≠ 0 :=
    fun α ↦ (Classical.choose_spec (LieModule.Weight.exists_ne_zero α.1)).2
  let e₀ : L := ∑ α : H.root, x_root α
  have hindep : iSupIndep fun χ : LieModule.Weight ℂ H L ↦ LieAlgebra.rootSpace H χ :=
    LieModule.iSupIndep_genWeightSpace' ℂ H L
  have hsum_root_eq_zero : ∀ f : H.root → L, (∀ α : H.root, f α ∈ LieAlgebra.rootSpace H α.1) →
      ∑ α : H.root, f α = 0 → ∀ α : H.root, f α = 0 := by
    intro f hf hsum α
    have hindep' : iSupIndep fun β : H.root ↦ LieAlgebra.rootSpace H β.1 :=
      hindep.comp Subtype.val_injective
    have hdisj := hindep' α
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ α), add_eq_zero_iff_eq_neg] at hsum
    have hmem_sup : f α ∈ (⨆ (β : H.root) (_ : β ≠ α), LieAlgebra.rootSpace H β.1 :
        LieSubmodule ℂ H L) := by
      rw [hsum]
      refine neg_mem ?_
      change ∑ β ∈ Finset.univ.erase α, f β ∈
        ((⨆ (β : H.root) (_ : β ≠ α), LieAlgebra.rootSpace H β.1 : LieSubmodule ℂ H L) :
          Submodule ℂ L)
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      have hne : β ≠ α := (Finset.mem_erase.mp hβ).1
      exact LieSubmodule.mem_iSup_of_mem β (LieSubmodule.mem_iSup_of_mem hne (hf β))
    have hbot : f α ∈ (⊥ : LieSubmodule ℂ H L) :=
      hdisj.le_bot ⟨hf α, hmem_sup⟩
    simpa using hbot
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    exact hx_ne ⟨α₀, hα₀⟩ (hsum_root_eq_zero x_root hx_mem h0 ⟨α₀, hα₀⟩)
  have hbracket_h₀_e₀ : ⁅(h₀ : L), e₀⁆ ≠ 0 := by
    intro h0
    have h1 : ⁅(h₀ : L), e₀⁆ = ∑ α : H.root, ((α : H → ℂ) h₀) • x_root α := by
      simp only [e₀, lie_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hx_mem α) h₀
    rw [h1] at h0
    have hcomp := hsum_root_eq_zero (fun α : H.root ↦ ((α : H → ℂ) h₀) • x_root α)
      (fun α ↦ (LieAlgebra.rootSpace H α.1).smul_mem _ (hx_mem α)) h0 ⟨α₀, hα₀⟩
    rcases smul_eq_zero.mp hcomp with hα0 | hx0
    · exact hh₀ ⟨α₀, hα₀⟩ hα0
    · exact hx_ne ⟨α₀, hα₀⟩ hx0
  let u₁ := nonCommutingVertex ℂ L (h₀ : L) (hnotZ _ hh₀_ne)
  let u₂ := nonCommutingVertex ℂ L e₀ (hnotZ _ he₀_ne)
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hadj : (nonCommutingGraph ℂ L).Adj u₁ u₂ :=
      (nonCommutingGraph_adj_vertex ℂ L (hnotZ _ hh₀_ne) (hnotZ _ he₀_ne)).mpr hbracket_h₀_e₀
    rw [heq] at hadj
    exact (nonCommutingGraph ℂ L).loopless.irrefl u₂ hadj
  constructor
  · refine ⟨{u₁, u₂}, Finset.card_pair hu₁₂, ?_⟩
    intro u hu
    by_contra hno
    push Not at hno
    set a := liftQuotVertex ℂ L u
    have haZ : a ∉ LieAlgebra.center ℂ L := liftQuotVertex_notMem_center ℂ L u
    have ha_ne : a ≠ 0 := fun h0 ↦ haZ (h0 ▸ (LieAlgebra.center ℂ L).zero_mem)
    have hha : ⁅(h₀ : L), a⁆ = 0 := by
      by_contra hne
      apply hno u₁ (by simp)
      dsimp [u₁]
      rw [← nonCommutingVertex_liftQuotVertex ℂ L u]
      refine (nonCommutingGraph_adj_vertex ℂ L haZ (hnotZ _ hh₀_ne)).mpr ?_
      rwa [← lie_skew, neg_ne_zero]
    have hae : ⁅a, e₀⁆ = 0 := by
      by_contra hne
      apply hno u₂ (by simp)
      dsimp [u₂]
      rw [← nonCommutingVertex_liftQuotVertex ℂ L u]
      exact (nonCommutingGraph_adj_vertex ℂ L haZ (hnotZ _ he₀_ne)).mpr hne
    have ha_top : a ∈ (⨆ χ : LieModule.Weight ℂ H L,
        (LieAlgebra.rootSpace H χ : Submodule ℂ L) : Submodule ℂ L) := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ H L,
        LieSubmodule.top_toSubmodule]
      exact Submodule.mem_top
    obtain ⟨g, hg_mem, hg_sum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp _ _).mp ha_top
    let h_a : L := ∑ χ ∈ g.support with χ.IsZero, g χ
    have hh_a_mem : h_a ∈ H := by
      refine H.sum_mem fun χ hχ ↦ ?_
      have hχ0 : χ.IsZero := (Finset.mem_filter.mp hχ).2
      have hmem0 : g χ ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
        simpa [hχ0.eq] using hg_mem χ
      rwa [LieAlgebra.rootSpace_zero_eq] at hmem0
    let y_root : H.root → L := fun α ↦ g α.1
    have hy_mem : ∀ α : H.root, y_root α ∈ LieAlgebra.rootSpace H α.1 := fun α ↦ hg_mem α.1
    have ha_decomp : a = h_a + ∑ α : H.root, y_root α := by
      rw [← hg_sum, Finsupp.sum]
      have hsplit := Finset.sum_filter_add_sum_filter_not g.support
        (fun χ : LieModule.Weight ℂ H L ↦ χ.IsZero) (fun χ ↦ g χ)
      rw [← hsplit]
      congr 1
      have hsub : ∑ χ ∈ g.support with ¬ χ.IsZero, g χ = ∑ χ ∈ H.root, g χ := by
        refine Finset.sum_subset ?_ fun χ hχ hnot ↦ ?_
        · intro χ hχ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ χ, (Finset.mem_filter.mp hχ).2⟩
        · have hnz : χ.IsNonZero := (Finset.mem_filter.mp hχ).2
          exact Finsupp.notMem_support_iff.mp fun hsupp ↦
            hnot (Finset.mem_filter.mpr ⟨hsupp, hnz⟩)
      rw [hsub]
      exact Finset.sum_subtype H.root (fun _ ↦ Iff.rfl) (fun χ ↦ g χ)
    have hy_zero : ∀ α : H.root, y_root α = 0 := by
      have h1 : ⁅(h₀ : L), a⁆ = ∑ α : H.root, ((α : H → ℂ) h₀) • y_root α := by
        rw [ha_decomp, lie_add]
        have hh₀_ha : ⁅(h₀ : L), h_a⁆ = 0 := by
          have := (inferInstance : IsLieAbelian H).trivial h₀ ⟨h_a, hh_a_mem⟩
          exact congrArg Subtype.val this
        rw [hh₀_ha, zero_add, lie_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hy_mem α) h₀
      rw [hha] at h1
      have hcomp := hsum_root_eq_zero (fun α : H.root ↦ ((α : H → ℂ) h₀) • y_root α)
        (fun α ↦ (LieAlgebra.rootSpace H α.1).smul_mem _ (hy_mem α)) h1.symm
      intro α
      exact (smul_eq_zero.mp (hcomp α)).resolve_left (hh₀ α)
    have ha_eq_ha : a = h_a := by
      rw [ha_decomp]
      simp [hy_zero]
    let h_a_sub : H := ⟨h_a, hh_a_mem⟩
    have hh_a_sub_ne : h_a_sub ≠ 0 := fun h0 ↦ ha_ne (ha_eq_ha.trans (congrArg Subtype.val h0))
    have hex_weight : ∃ χ : LieModule.Weight ℂ H L, χ h_a_sub ≠ 0 := by
      by_contra hall
      push Not at hall
      have hmem_inf : h_a_sub ∈ ⨅ χ : LieModule.Weight ℂ H L, χ.ker := by
        rw [Submodule.mem_iInf]
        intro χ
        exact hall χ
      rw [LieAlgebra.IsKilling.iInf_ker_weight_eq_bot] at hmem_inf
      exact hh_a_sub_ne hmem_inf
    obtain ⟨χ, hχ_ne⟩ := hex_weight
    have hχ_nz : χ.IsNonZero := fun h0 ↦ hχ_ne (by simp [h0.eq])
    let β₀ : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ_nz⟩⟩
    have h2 : ⁅a, e₀⁆ = ∑ α : H.root, ((α : H → ℂ) h_a_sub) • x_root α := by
      rw [ha_eq_ha, lie_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hx_mem α) h_a_sub
    rw [hae] at h2
    have hcomp2 := hsum_root_eq_zero (fun α : H.root ↦ ((α : H → ℂ) h_a_sub) • x_root α)
      (fun α ↦ (LieAlgebra.rootSpace H α.1).smul_mem _ (hx_mem α)) h2.symm β₀
    rcases smul_eq_zero.mp hcomp2 with hβ0 | hx0
    · exact hχ_ne hβ0
    · exact hx_ne β₀ hx0
  · intro S hS_dom
    by_contra hlt
    have hcard_lt : S.card < 2 := by omega
    interval_cases hcard : S.card
    · rw [Finset.card_eq_zero] at hcard
      rw [hcard, Finset.coe_empty, SimpleGraph.isDominatingSet_empty_iff] at hS_dom
      exact hS_dom.false u₁
    · obtain ⟨u, huS⟩ := Finset.card_eq_one.mp hcard
      set x := liftQuotVertex ℂ L u
      have hxZ : x ∉ LieAlgebra.center ℂ L := liftQuotVertex_notMem_center ℂ L u
      have hx_ne : x ≠ 0 := fun h0 ↦ hxZ (h0 ▸ (LieAlgebra.center ℂ L).zero_mem)
      rw [huS, Finset.coe_singleton, ← nonCommutingVertex_liftQuotVertex ℂ L u,
        isDominatingSet_singleton_iff ℂ L hxZ] at hS_dom
      have hZ_sub : (LieAlgebra.center ℂ L).toSubmodule = ⊥ := by
        rw [hZ_bot]; rfl
      rw [hZ_sub, sup_bot_eq] at hS_dom
      have hfin_le : Module.finrank ℂ (centralizerElem ℂ L x) ≤ 1 := by
        change Module.finrank ℂ (centralizerElem ℂ L x).toSubmodule ≤ 1
        rw [hS_dom]
        exact (finrank_span_singleton hx_ne).le
      have hfin_gt : 2 ≤ Module.finrank ℂ (centralizerElem ℂ L x) :=
        hrank.trans_le (finrank_cartan_le_finrank_centralizerElem L H x)
      omega

end SemisimpleComplex

section Theorem2_17

variable (K : Type*) (L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- Theorem 2.18: for a finite-dimensional non-abelian Lie algebra $L$ over
a finite field $K$, the chromatic number $\chi(\Gamma_L)$ equals the minimum number of abelian
Lie subalgebras of $L$ whose union is $L$. -/
theorem chromaticNumber_nonCommutingGraph_eq_min_abelian_cover
    [Finite K] [FiniteDimensional K L] (hna : ¬ IsLieAbelian L) :
    (nonCommutingGraph K L).chromaticNumber =
      sInf {(k : ℕ∞) | ∃ (n : ℕ) (A : Fin n → LieSubalgebra K L),
        (k : ℕ∞) = n ∧ (∀ i, IsLieAbelian (A i)) ∧ (∀ x : L, ∃ i, x ∈ A i)} := by
  classical
  have : Finite (L ⧸ LieAlgebra.center K L) := Module.finite_of_finite K
  let : Fintype (Projectivization K (L ⧸ LieAlgebra.center K L)) := Fintype.ofFinite _
  apply le_antisymm
  · refine le_sInf ?_
    rintro k ⟨n, A, rfl, hab, hcov⟩
    refine SimpleGraph.Colorable.chromaticNumber_le ⟨?_⟩
    refine SimpleGraph.Coloring.mk
      (fun u ↦ Classical.choose (hcov (liftQuotVertex K L u))) ?_
    intro u v hadj heq
    set i := Classical.choose (hcov (liftQuotVertex K L u))
    have hu_mem : liftQuotVertex K L u ∈ A i :=
      Classical.choose_spec (hcov (liftQuotVertex K L u))
    have hv_mem : liftQuotVertex K L v ∈ A i := by
      have hv0 := Classical.choose_spec (hcov (liftQuotVertex K L v))
      rwa [← heq] at hv0
    have hcomm : ⁅liftQuotVertex K L u, liftQuotVertex K L v⁆ = 0 := by
      have := (hab i).trivial ⟨liftQuotVertex K L u, hu_mem⟩ ⟨liftQuotVertex K L v, hv_mem⟩
      exact congrArg Subtype.val this
    exact hadj hcomm
  · obtain ⟨u₀, v₀, hadj₀⟩ := (not_isLieAbelian_iff_exists_adj K L).mp hna
    have htwo_le : (2 : ℕ∞) ≤ (nonCommutingGraph K L).chromaticNumber :=
      (nonCommutingGraph K L).two_le_chromaticNumber_of_adj hadj₀
    have hcol : (nonCommutingGraph K L).Colorable
        (ENat.toNat (nonCommutingGraph K L).chromaticNumber) :=
      (nonCommutingGraph K L).colorable_chromaticNumber_of_fintype
    have hne_top : (nonCommutingGraph K L).chromaticNumber ≠ ⊤ := by
      have hle := (nonCommutingGraph K L).chromaticNumber_le_card
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    set m := ENat.toNat (nonCommutingGraph K L).chromaticNumber
    have hm_coe : (m : ℕ∞) = (nonCommutingGraph K L).chromaticNumber :=
      ENat.natCast_toNat hne_top
    have hm_pos : 0 < m := by
      have : (2 : ℕ∞) ≤ (m : ℕ∞) := hm_coe ▸ htwo_le
      have : 2 ≤ m := ENat.natCast_le_natCast.mp this
      omega
    obtain ⟨C⟩ := hcol
    let P : Fin m → Set L := fun i ↦ liftQuotVertex K L '' C.colorClass i
    have hP_comm : ∀ i : Fin m, ∀ p₁ ∈ P i, ∀ p₂ ∈ P i, ⁅p₁, p₂⁆ = 0 := by
      rintro i _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
      by_cases heq : u₁ = u₂
      · rw [heq, lie_self]
      · by_contra hne
        exact C.isIndepSet_colorClass i hu₁ hu₂ heq hne
    let A : Fin m → LieSubalgebra K L :=
      fun i ↦ abelianSubalgebraOfPairwiseComm K L (hP_comm i)
    rw [← hm_coe]
    refine sInf_le ⟨m, A, rfl, fun i ↦ isLieAbelian_abelianSubalgebraOfPairwiseComm K L (hP_comm i),
      fun x ↦ ?_⟩
    by_cases hxZ : x ∈ LieAlgebra.center K L
    · refine ⟨⟨0, hm_pos⟩, ?_⟩
      exact Submodule.mem_sup_right hxZ
    · let u := nonCommutingVertex K L x hxZ
      refine ⟨C u, ?_⟩
      have hu_class : u ∈ C.colorClass (C u) := C.mem_colorClass u
      have hp_mem : liftQuotVertex K L u ∈ P (C u) := ⟨u, hu_class, rfl⟩
      have hp_eq : nonCommutingVertex K L (liftQuotVertex K L u)
          (liftQuotVertex_notMem_center K L u) = nonCommutingVertex K L x hxZ :=
        nonCommutingVertex_liftQuotVertex K L u
      obtain ⟨c, hc⟩ :=
        (nonCommutingVertex_eq_iff K L (liftQuotVertex_notMem_center K L u) hxZ).mp hp_eq
      have hx_eq : x = (c : K)⁻¹ • liftQuotVertex K L u +
          (-((c : K)⁻¹ • (liftQuotVertex K L u - (c : K) • x))) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        abel
      rw [hx_eq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.subset_span hp_mem))
        ((LieAlgebra.center K L).neg_mem ((LieAlgebra.center K L).smul_mem (c : K)⁻¹ hc))

end Theorem2_17

end Papers.arxiv_2505_00726
