module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "On
   $t$-intersecting Families of Spanning Trees", arXiv:2507.18629 (v1),
   https://arxiv.org/abs/2507.18629v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18629.NegativeDependency
public import Mathlib.Probability.Distributions.Uniform

/-!
# The Lopsided Lovász Local Lemma

This module formalizes the Lopsided Lovász Local Lemma (LLLL), a uniform finite-sample counting
interface, and concrete counterexamples documenting two statement discrepancies in Section 5.1
of Pitchayut Saengrungkongka, *On $t$-intersecting Families of Spanning Trees*
(arXiv:2507.18629v1):

1. **Lopsided Lovász Local Lemma**: Spencer's inductive bound
   `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_inductive`, its
   conditional-probability form `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_cond`,
   the general product avoidance bound `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma`,
   `[DecidableRel G.Adj]` filter and `Fin n` specializations, strict positivity and sample
   existence, and the constant-weight bounded-degree corollary
   `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_const`.
2. **Uniform finite-sample counting interface**:
   `Papers.arxiv_2507_18629.isNegativeDependencyGraph_uniformOfFinset` and the pure-`Finset`
   counting bounds
   `Papers.arxiv_2507_18629.card_filter_forall_notMem_ge_of_negativeDependency` and
   `Papers.arxiv_2507_18629.card_filter_forall_notMem_ge_of_negativeDependency_const`.
3. **Hypothesis-sharpness counterexamples**:
   `Papers.arxiv_2507_18629.exists_neighborCond_counterexample_llll` and
   `Papers.arxiv_2507_18629.exists_gt_one_weight_counterexample_llll`.

## Main declarations

- `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_inductive`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_cond`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_of_filter`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_fin`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_pos`,
  `Papers.arxiv_2507_18629.exists_forall_notMem_of_lopsided_lovasz_local_lemma`,
  `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_const`: Lopsided Lovász Local Lemma.
- `Papers.arxiv_2507_18629.isNegativeDependencyGraph_uniformOfFinset`,
  `Papers.arxiv_2507_18629.card_filter_forall_notMem_ge_of_negativeDependency`,
  `Papers.arxiv_2507_18629.card_filter_forall_notMem_ge_of_negativeDependency_const`: uniform
  finite-sample counting interface.
- `Papers.arxiv_2507_18629.exists_neighborCond_counterexample_llll`,
  `Papers.arxiv_2507_18629.exists_gt_one_weight_counterexample_llll`: finite-probability
  counterexamples witnessing both Section 5.1 statement discrepancies.

## Source correspondence

- `tree_paper_O_n_.tex` (arXiv:2507.18629v1):
  - `\label{lem:llll}` (Lemma 5.5, lines 685–699):
    `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_inductive`,
    `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma`,
    `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_fin`,
    `Papers.arxiv_2507_18629.lopsided_lovasz_local_lemma_const`,
    `Papers.arxiv_2507_18629.card_filter_forall_notMem_ge_of_negativeDependency`.

## Formalization Notes

Section 5.1 of arXiv:2507.18629v1 (`\label{subsec:llll}`, lines 677–695)
contains two statement discrepancies relative to Erdős–Spencer (1991) and Alon–Spencer (Lemma
5.1.1):

1. Lines 680–684 define a negative dependency graph by conditioning $A_i$ only on the single
   conjunction $\bigwedge_{j,\,(j, i) \in E(G)} \overline{A_j}$ over neighbors of $i$, rather
   than over arbitrary subsets $I$ of distinct non-neighbors $j \ne i$, $(j, i) \notin E(G)$. Under
   the displayed condition, `Papers.arxiv_2507_18629.exists_neighborCond_counterexample_llll`
   exhibits two complementary events of probability $1 / 2$ on the uniform two-point space `Bool`
   with $G = \bot$ and $x_i = 1 / 2$ where every displayed hypothesis holds, yet
   $\mathbb{P}(\overline{A_0} \wedge \overline{A_1}) = 0 < 1 / 4 = \prod_i (1 - x_i)$.
2. Lemma 5.5 (`\label{lem:llll}`, line 689) assumes only $x_1, \dots, x_n > 0$, omitting the
   upper bound $x_i < 1$. Under `Papers.arxiv_2507_18629.IsNegativeDependencyGraph`,
   `Papers.arxiv_2507_18629.exists_gt_one_weight_counterexample_llll` exhibits two independent
   events of probability $1 / 2$ on `Bool × Bool` with $G = \bot$ and $x_i = 2 > 0$ satisfying
   $\mathbb{P}(A_i) = 1 / 2 \le 2 = x_i \prod_{j \in N_G(i)} (1 - x_j)$, yet
   $\mathbb{P}(\overline{A_0} \wedge \overline{A_1}) = 1 / 4 < 1 = (1 - 2)^2$.
-/

public section

namespace Papers.arxiv_2507_18629

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

section LopsidedLLL

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_biInter_compl_insert_eq [DecidableEq ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (a : ι) (S : Finset ι) :
    P.real (⋂ j ∈ insert a S, (A j)ᶜ) =
      P.real (⋂ j ∈ S, (A j)ᶜ) - P.real (A a ∩ ⋂ j ∈ S, (A j)ᶜ) := by
  let E : Set Ω := ⋂ j ∈ S, (A j)ᶜ
  have hE : MeasurableSet E := MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hA j).compl
  have h1 : (⋂ j ∈ insert a S, (A j)ᶜ) = E \ (A a ∩ E) := by
    ext ω
    simp only [E, Set.mem_iInter, Finset.mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_inter_iff]
    grind
  rw [h1, measureReal_sdiff Set.inter_subset_right ((hA a).inter hE)]

private lemma measureReal_biInter_compl_ge_prod [DecidableEq ι] {A : ι → Set Ω} {x : ι → ℝ}
    (hA : ∀ i, MeasurableSet (A i)) (S₂ : Finset ι) :
    ∀ S₁ : Finset ι,
      (∀ b ∈ S₁, 0 ≤ x b ∧ x b ≤ 1 ∧
        ∀ T ⊆ S₁, b ∉ T →
          P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ x b * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ)) →
      (∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤
        P.real (⋂ j ∈ S₁ ∪ S₂, (A j)ᶜ) := by
  intro S₁
  induction S₁ using Finset.induction with
  | empty => simp
  | insert b T hb ih =>
    intro hStep
    obtain ⟨_, hxb1, hb_bound⟩ := hStep b (Finset.mem_insert_self b T)
    have hT_step : ∀ c ∈ T, 0 ≤ x c ∧ x c ≤ 1 ∧
        ∀ U ⊆ T, c ∉ U →
          P.real (A c ∩ ⋂ j ∈ U ∪ S₂, (A j)ᶜ) ≤ x c * P.real (⋂ j ∈ U ∪ S₂, (A j)ᶜ) :=
      fun c hc ↦
        ⟨(hStep c (Finset.mem_insert_of_mem hc)).1, (hStep c (Finset.mem_insert_of_mem hc)).2.1,
         fun U hU hcU ↦ (hStep c (Finset.mem_insert_of_mem hc)).2.2 U
           (hU.trans (Finset.subset_insert b T)) hcU⟩
    rw [Finset.insert_union b T S₂, measureReal_biInter_compl_insert_eq hA b (T ∪ S₂),
      Finset.prod_insert hb]
    have h_b_le := hb_bound T (Finset.subset_insert b T) hb
    have h2 := mul_le_mul_of_nonneg_left (ih hT_step) (sub_nonneg.mpr hxb1)
    linarith

/-- **Spencer's inductive bound for the Lopsided Lovász Local Lemma**: if $G$ is a negative
dependency graph for $(A_i)$ under $P$, $x_i \in [0, 1)$ for all $i \in J$, and
$P.\mathrm{real}(A_i) \le x_i \prod_{j \in N_G(i) \cap J} (1 - x_j)$ for all $i \in J$, then for
every $S \subseteq J$ and $i \in J \setminus S$,
$P.\mathrm{real}(A_i \cap \bigcap_{j \in S} A_j^c) \le
x_i \, P.\mathrm{real}(\bigcap_{j \in S} A_j^c)$. -/
theorem lopsided_lovasz_local_lemma_inductive {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) {i : ι} (hiJ : i ∈ J) (hiS : i ∉ S) :
    P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := by
  classical
  have hmain : ∀ n : ℕ, ∀ S ⊆ J, S.card = n → ∀ i ∈ J, i ∉ S →
      P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSJ hcard i hiJ hiS
      let S₁ : Finset ι := {j ∈ S | G.Adj j i}
      let S₂ : Finset ι := {j ∈ S | ¬ G.Adj j i}
      have hS_union : S = S₁ ∪ S₂ := by
        ext j
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hj ↦ by
            by_cases hadj : G.Adj j i <;> [exact .inl ⟨hj, hadj⟩; exact .inr ⟨hj, hadj⟩],
          fun h ↦ h.elim And.left And.left⟩
      have hS₂_nonadj : ∀ j ∈ S₂, j ≠ i ∧ ¬ G.Adj j i := fun j hj ↦
        ⟨fun h_eq ↦ hiS (h_eq ▸ (Finset.mem_filter.mp hj).1), (Finset.mem_filter.mp hj).2⟩
      have h_upper :
          P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := by
        refine (measureReal_mono ?_).trans
          (hG.measureReal_inter_biInter_compl_le i S₂ hS₂_nonadj)
        rw [hS_union]
        exact Set.inter_subset_inter_right _
          (Set.biInter_subset_biInter_left Finset.subset_union_right)
      have hStep : ∀ b ∈ S₁, 0 ≤ x b ∧ x b ≤ 1 ∧
          ∀ T ⊆ S₁, b ∉ T →
            P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ x b * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ) := by
        intro b hb
        have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
        have hbJ : b ∈ J := hSJ hbS
        refine ⟨(hx b hbJ).1, (hx b hbJ).2.le, fun T hT hbT ↦ ?_⟩
        have hTS₂_sub_S : T ∪ S₂ ⊆ S :=
          Finset.union_subset (hT.trans (Finset.filter_subset _ S)) (Finset.filter_subset _ S)
        have hb_not_TS₂ : b ∉ T ∪ S₂ := Finset.notMem_union.mpr
          ⟨hbT, fun hb2 ↦ (Finset.mem_filter.mp hb2).2 (Finset.mem_filter.mp hb).2⟩
        have h_lt : (T ∪ S₂).card < n := hcard ▸ Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset hTS₂_sub_S).mpr ⟨b, hbS, hb_not_TS₂⟩)
        exact ih (T ∪ S₂).card h_lt (T ∪ S₂) (hTS₂_sub_S.trans hSJ) rfl b hbJ hb_not_TS₂
      have h_lower := hS_union ▸ measureReal_biInter_compl_ge_prod hG.measurableSet S₂ S₁ hStep
      have hS₁_sub : S₁ ⊆ neighborIn G J i := fun j hj ↦
        mem_neighborIn.mpr ⟨hSJ (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
      have h_prod_le : ∏ j ∈ neighborIn G J i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        Finset.prod_le_prod_of_subset_of_le_one₀ hS₁_sub
          (fun j hj ↦ sub_nonneg.mpr (hx j (mem_neighborIn.mp hj).1).2.le)
          (fun j hj _ ↦ sub_le_self 1 (hx j (mem_neighborIn.mp hj).1).1)
      calc
        P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := h_upper
        _ ≤ (x i * ∏ j ∈ neighborIn G J i, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right (hA i hiJ) measureReal_nonneg
        _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_prod_le (hx i hiJ).1) measureReal_nonneg
        _ = x i * ((∏ j ∈ S₁, (1 - x j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ)) := by ring
        _ ≤ x i * P.real (⋂ j ∈ S, (A j)ᶜ) := mul_le_mul_of_nonneg_left h_lower (hx i hiJ).1
  exact hmain S.card S hSJ rfl i hiJ hiS

/-- **Conditional-probability form of Spencer's lopsided bound**: under the Lopsided Lovász
Local Lemma hypotheses, $(P[\cdot \mid \bigcap_{j \in S} A_j^c]).\mathrm{real}\;(A_i) \le x_i$
whenever $S \subseteq J$, $i \in J \setminus S$, and $0 < P.\mathrm{real}(\bigcap_{j \in S}
A_j^c)$. -/
theorem lopsided_lovasz_local_lemma_cond {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) {i : ι} (hiJ : i ∈ J) (hiS : i ∉ S)
    (hpos : 0 < P.real (⋂ j ∈ S, (A j)ᶜ)) :
    (P[|⋂ j ∈ S, (A j)ᶜ]).real (A i) ≤ x i := by
  have hmeas : MeasurableSet (⋂ j ∈ S, (A j)ᶜ) :=
    MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hG.measurableSet j).compl
  rw [measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.inter_comm, ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hpos, mul_comm]
  exact lopsided_lovasz_local_lemma_inductive hG hx hA hSJ hiJ hiS

/-- **Lopsided Lovász Local Lemma**: if $G$ is a negative dependency graph for $(A_i)$ under
$P$, $x_i \in [0, 1)$ for all $i \in J$, and
$P.\mathrm{real}(A_i) \le x_i \prod_{j \in N_G(i) \cap J} (1 - x_j)$ for all $i \in J$, then
$\prod_{j \in J} (1 - x_j) \le P.\mathrm{real}(\bigcap_{j \in J} A_j^c)$. -/
theorem lopsided_lovasz_local_lemma {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j)) :
    ∏ j ∈ J, (1 - x j) ≤ P.real (⋂ j ∈ J, (A j)ᶜ) := by
  classical
  have hsub : ∀ S : Finset ι, S ⊆ J → ∏ j ∈ S, (1 - x j) ≤ P.real (⋂ j ∈ S, (A j)ᶜ) := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro haT
      have haJ : a ∈ J := haT (Finset.mem_insert_self a T)
      have hTJ : T ⊆ J := (Finset.subset_insert a T).trans haT
      have h_ind := lopsided_lovasz_local_lemma_inductive hG hx hA hTJ haJ ha
      rw [Finset.prod_insert ha, measureReal_biInter_compl_insert_eq hG.measurableSet a T]
      have h1 := mul_le_mul_of_nonneg_left (ih hTJ) (sub_nonneg.mpr (hx a haJ).2.le)
      linarith
  exact hsub J Finset.Subset.rfl

/-- Filter form of `lopsided_lovasz_local_lemma` for graphs with decidable adjacency. -/
theorem lopsided_lovasz_local_lemma_of_filter {G : SimpleGraph ι} [DecidableRel G.Adj]
    {A : ι → Set Ω} (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ J.filter (fun j ↦ G.Adj j i), (1 - x j)) :
    ∏ j ∈ J, (1 - x j) ≤ P.real (⋂ j ∈ J, (A j)ᶜ) :=
  lopsided_lovasz_local_lemma hG hx fun i hi ↦ by
    rw [neighborIn_eq_filter]
    exact hA i hi

/-- Specialization of the Lopsided Lovász Local Lemma to an event family indexed by `Fin n`. -/
theorem lopsided_lovasz_local_lemma_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : Fin n → Set Ω} (hG : IsNegativeDependencyGraph G A P) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i, P.real (A i) ≤ x i * ∏ j ∈ G.neighborFinset i, (1 - x j)) :
    ∏ j : Fin n, (1 - x j) ≤ P.real (⋂ j : Fin n, (A j)ᶜ) := by
  have hinter : (⋂ j ∈ (Finset.univ : Finset (Fin n)), (A j)ᶜ) = ⋂ j : Fin n, (A j)ᶜ := by
    ext ω
    simp
  rw [← hinter]
  exact lopsided_lovasz_local_lemma hG (J := Finset.univ) (fun i _ ↦ hx i) fun i _ ↦ by
    rw [neighborIn_univ_eq_neighborFinset G i]
    exact hA i

/-- **Strict positivity under the Lopsided Lovász Local Lemma**: under the Lopsided Local Lemma
hypotheses, $0 < P.\mathrm{real}(\bigcap_{j \in J} A_j^c)$. -/
theorem lopsided_lovasz_local_lemma_pos {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j)) :
    0 < P.real (⋂ j ∈ J, (A j)ᶜ) :=
  (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hx i hi).2).trans_le
    (lopsided_lovasz_local_lemma hG hx hA)

/-- **Sample existence under the Lopsided Lovász Local Lemma**: under the Lopsided Local Lemma
hypotheses, there exists $\omega \in \Omega$ avoiding $A_j$ for all $j \in J$. -/
theorem exists_forall_notMem_of_lopsided_lovasz_local_lemma {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j)) :
    ∃ ω : Ω, ∀ j ∈ J, ω ∉ A j := by
  have hpos := lopsided_lovasz_local_lemma_pos hG hx hA
  have hne : (⋂ j ∈ J, (A j)ᶜ).Nonempty := by
    by_contra hempty
    exact lt_irrefl 0 ((Set.not_nonempty_iff_eq_empty.mp hempty ▸ hpos : 0 < P.real ∅).trans_eq
      measureReal_empty)
  exact let ⟨ω, hω⟩ := hne; ⟨ω, fun j hj ↦ Set.mem_iInter₂.mp hω j hj⟩

/-- **Constant-weight bounded-degree Lopsided Lovász Local Lemma**: if $0 \le c < 1$, every
$i \in J$ satisfies $P.\mathrm{real}(A_i) \le p$ and $|N_G(i) \cap J| \le d$, and
$p \le c (1 - c)^d$, then $(1 - c)^{|J|} \le P.\mathrm{real}(\bigcap_{j \in J} A_j^c)$. -/
theorem lopsided_lovasz_local_lemma_const {G : SimpleGraph ι} {A : ι → Set Ω}
    (hG : IsNegativeDependencyGraph G A P) {J : Finset ι} {p c : ℝ} {d : ℕ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hp : ∀ i ∈ J, P.real (A i) ≤ p)
    (hdeg : ∀ i ∈ J, (neighborIn G J i).card ≤ d) (hpc : p ≤ c * (1 - c) ^ d) :
    (1 - c) ^ J.card ≤ P.real (⋂ j ∈ J, (A j)ᶜ) := by
  simpa only [Finset.prod_const] using
    lopsided_lovasz_local_lemma hG (J := J) (x := fun _ ↦ c) (fun _ _ ↦ ⟨hc0, hc1⟩) fun i hi ↦ by
      rw [Finset.prod_const]
      exact (hp i hi).trans (hpc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (sub_pos.mpr hc1).le (sub_le_self 1 hc0) (hdeg i hi)) hc0))

end LopsidedLLL

section UniformFiniteSample

private lemma measureReal_uniformOfFinset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (Ω₀ : Finset α) (t : Set α) [DecidablePred (· ∈ t)] :
    (Measure.uniformOfFinset Ω₀).real t = ((Ω₀.filter (· ∈ t)).card : ℝ) / (Ω₀.card : ℝ) := by
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  congr 3
  ext x
  simp

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω₀ : Finset α} (hΩ₀ : Ω₀.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset Ω₀) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hΩ₀.card_pos.ne') (ENNReal.natCast_ne_top _)⟩

/-- Criterion for `IsNegativeDependencyGraph` under the uniform measure
`Measure.uniformOfFinset Ω₀` on a finite sample set via cross-multiplied filter
cardinalities. -/
theorem isNegativeDependencyGraph_uniformOfFinset {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω₀ : Finset α} {G : SimpleGraph ι} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)] (hmeas : ∀ i, MeasurableSet (E i))
    (hdep : ∀ (i : ι) (I : Finset ι), (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
      ((Ω₀.filter fun ω ↦ ω ∈ E i ∧ ∀ j ∈ I, ω ∉ E j).card : ℝ) * (Ω₀.card : ℝ) ≤
        ((Ω₀.filter (· ∈ E i)).card : ℝ) *
          ((Ω₀.filter fun ω ↦ ∀ j ∈ I, ω ∉ E j).card : ℝ)) :
    IsNegativeDependencyGraph G E (Measure.uniformOfFinset Ω₀) := by
  refine isNegativeDependencyGraph_iff.mpr ⟨hmeas, fun i I hI ↦ ?_⟩
  rcases Ω₀.eq_empty_or_nonempty with rfl | hΩ₀
  · simp [Measure.uniformOfFinset]
  · have hcard_pos : (0 : ℝ) < Ω₀.card := Nat.cast_pos.mpr hΩ₀.card_pos
    let _ : DecidablePred (· ∈ E i ∩ ⋂ j ∈ I, (E j)ᶜ) := Classical.decPred _
    let _ : DecidablePred (· ∈ ⋂ j ∈ I, (E j)ᶜ) := Classical.decPred _
    rw [measureReal_uniformOfFinset_eq, measureReal_uniformOfFinset_eq,
      measureReal_uniformOfFinset_eq]
    have hinter_card :
        (Ω₀.filter (· ∈ E i ∩ ⋂ j ∈ I, (E j)ᶜ)).card =
          (Ω₀.filter fun ω ↦ ω ∈ E i ∧ ∀ j ∈ I, ω ∉ E j).card := by
      congr 1
      ext ω
      simp
    have hcompl_card :
        (Ω₀.filter (· ∈ ⋂ j ∈ I, (E j)ᶜ)).card =
          (Ω₀.filter fun ω ↦ ∀ j ∈ I, ω ∉ E j).card := by
      congr 1
      ext ω
      simp
    rw [hinter_card, hcompl_card, div_mul_div_comm, div_le_div_iff₀ hcard_pos (by positivity)]
    simpa only [sq, ← mul_assoc] using mul_le_mul_of_nonneg_right (hdep i I hI) hcard_pos.le

/-- **Uniform finite-sample Lopsided Lovász Local Lemma (counting form)**: if $\Omega_0$ is a
nonempty finite sample set, every $i \in J$ and subset $I \subseteq J$ of distinct non-neighbors of
$i$ in $G$ satisfy
$|\{\omega \in \Omega_0 : \omega \in E_i \wedge \forall j \in I,\,\omega \notin E_j\}| \cdot
|\Omega_0| \le |\{\omega \in \Omega_0 : \omega \in E_i\}| \cdot
|\{\omega \in \Omega_0 : \forall j \in I,\,\omega \notin E_j\}|$, and $x_i \in [0, 1)$ satisfies
$|\{\omega \in \Omega_0 : \omega \in E_i\}| \le x_i \left(\prod_{j \in N_G(i) \cap J} (1 - x_j)
\right) |\Omega_0|$ for all $i \in J$, then
$\left(\prod_{j \in J} (1 - x_j)\right) |\Omega_0| \le
|\{\omega \in \Omega_0 : \forall j \in J,\,\omega \notin E_j\}|$. -/
theorem card_filter_forall_notMem_ge_of_negativeDependency {α ι : Type*}
    {Ω₀ : Finset α} (hΩ₀ : Ω₀.Nonempty) {G : SimpleGraph ι} {J : Finset ι}
    {E : ι → Set α} [∀ i, DecidablePred (· ∈ E i)]
    (hdep : ∀ i ∈ J, ∀ I ⊆ J, (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
      ((Ω₀.filter fun ω ↦ ω ∈ E i ∧ ∀ j ∈ I, ω ∉ E j).card : ℝ) * (Ω₀.card : ℝ) ≤
        ((Ω₀.filter (· ∈ E i)).card : ℝ) *
          ((Ω₀.filter fun ω ↦ ∀ j ∈ I, ω ∉ E j).card : ℝ))
    {x : ι → ℝ} (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hE : ∀ i ∈ J, ((Ω₀.filter (· ∈ E i)).card : ℝ) ≤
      x i * (∏ j ∈ neighborIn G J i, (1 - x j)) * (Ω₀.card : ℝ)) :
    (∏ j ∈ J, (1 - x j)) * (Ω₀.card : ℝ) ≤
      ((Ω₀.filter fun ω ↦ ∀ j ∈ J, ω ∉ E j).card : ℝ) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have hsing : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let P : Measure α := Measure.uniformOfFinset Ω₀
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset hΩ₀
  let A : ι → Set α := fun i ↦ if i ∈ J then E i else ∅
  have hcard_pos : (0 : ℝ) < Ω₀.card := Nat.cast_pos.mpr hΩ₀.card_pos
  have hG : IsNegativeDependencyGraph G A P := by
    refine isNegativeDependencyGraph_uniformOfFinset (fun _ ↦ trivial) fun i I hI ↦ ?_
    by_cases hiJ : i ∈ J
    · have hleft : Ω₀.filter (fun ω ↦ ω ∈ A i ∧ ∀ j ∈ I, ω ∉ A j) =
          Ω₀.filter (fun ω ↦ ω ∈ E i ∧ ∀ j ∈ I ∩ J, ω ∉ E j) := by
        ext ω
        simp only [A, Finset.mem_filter, Finset.mem_inter, hiJ, ↓reduceIte]
        exact ⟨fun ⟨hω, hEi, hA⟩ ↦ ⟨hω, hEi, fun j ⟨hjI, hjJ⟩ ↦ by
            simpa only [hjJ, ↓reduceIte] using hA j hjI⟩,
          fun ⟨hω, hEi, hE'⟩ ↦ ⟨hω, hEi, fun j hjI ↦ by
            by_cases hjJ : j ∈ J
            · simpa only [hjJ, ↓reduceIte] using hE' j ⟨hjI, hjJ⟩
            · simp only [hjJ, ↓reduceIte, Set.mem_empty_iff_false, not_false_eq_true]⟩⟩
      have hmid : Ω₀.filter (· ∈ A i) = Ω₀.filter (· ∈ E i) := by
        ext ω
        simp [A, hiJ]
      have hright : Ω₀.filter (fun ω ↦ ∀ j ∈ I, ω ∉ A j) =
          Ω₀.filter (fun ω ↦ ∀ j ∈ I ∩ J, ω ∉ E j) := by
        ext ω
        simp only [A, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨hω, hA⟩ ↦ ⟨hω, fun j ⟨hjI, hjJ⟩ ↦ by
            simpa only [hjJ, ↓reduceIte] using hA j hjI⟩,
          fun ⟨hω, hE'⟩ ↦ ⟨hω, fun j hjI ↦ by
            by_cases hjJ : j ∈ J
            · simpa only [hjJ, ↓reduceIte] using hE' j ⟨hjI, hjJ⟩
            · simp only [hjJ, ↓reduceIte, Set.mem_empty_iff_false, not_false_eq_true]⟩⟩
      rw [hleft, hmid, hright]
      exact hdep i hiJ (I ∩ J) Finset.inter_subset_right fun j hj ↦
        hI j (Finset.mem_of_mem_inter_left hj)
    · have hempty : Ω₀.filter (fun ω ↦ ω ∈ A i ∧ ∀ j ∈ I, ω ∉ A j) = ∅ := by
        ext ω
        simp [A, hiJ]
      have hempty' : Ω₀.filter (· ∈ A i) = ∅ := by
        ext ω
        simp [A, hiJ]
      rw [hempty, hempty']
      simp
  have hA_le : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ neighborIn G J i, (1 - x j) := by
    intro i hiJ
    rw [show P.real (A i) = ((Ω₀.filter (· ∈ A i)).card : ℝ) / (Ω₀.card : ℝ) from
      measureReal_uniformOfFinset_eq Ω₀ (A i)]
    have hmid : Ω₀.filter (· ∈ A i) = Ω₀.filter (· ∈ E i) := by
      ext ω
      simp [A, hiJ]
    rw [hmid, div_le_iff₀ hcard_pos]
    exact hE i hiJ
  have hlll := lopsided_lovasz_local_lemma hG hx hA_le
  rw [show P.real (⋂ j ∈ J, (A j)ᶜ) =
      ((Ω₀.filter (· ∈ ⋂ j ∈ J, (A j)ᶜ)).card : ℝ) / (Ω₀.card : ℝ) from
    measureReal_uniformOfFinset_eq Ω₀ (⋂ j ∈ J, (A j)ᶜ), le_div_iff₀ hcard_pos] at hlll
  have hgoal_eq : (Ω₀.filter (· ∈ ⋂ j ∈ J, (A j)ᶜ)).card =
      (Ω₀.filter fun ω ↦ ∀ j ∈ J, ω ∉ E j).card := by
    congr 1
    ext ω
    simp only [A, Finset.mem_filter, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun ⟨hω, hA⟩ ↦ ⟨hω, fun j hjJ ↦ by simpa [hjJ] using hA j hjJ⟩,
      fun ⟨hω, hE'⟩ ↦ ⟨hω, fun j hjJ ↦ by simpa [hjJ] using hE' j hjJ⟩⟩
  rwa [hgoal_eq] at hlll

/-- **Constant-weight bounded-degree finite-sample Lopsided Lovász Local Lemma**: if $\Omega_0$
is nonempty, $0 \le c < 1$, every $i \in J$ has $|\{\omega \in \Omega_0 : \omega \in E_i\}| \le
p\,|\Omega_0|$ and $|N_G(i) \cap J| \le d$ with $p \le c (1 - c)^d$, and non-neighbors inside
$J$ satisfy negative dependency on $\Omega_0$, then
$(1 - c)^{|J|} |\Omega_0| \le |\{\omega \in \Omega_0 : \forall j \in J,\,\omega \notin E_j\}|$.
-/
theorem card_filter_forall_notMem_ge_of_negativeDependency_const {α ι : Type*}
    {Ω₀ : Finset α} (hΩ₀ : Ω₀.Nonempty) {G : SimpleGraph ι} {J : Finset ι}
    {E : ι → Set α} [∀ i, DecidablePred (· ∈ E i)]
    (hdep : ∀ i ∈ J, ∀ I ⊆ J, (∀ j ∈ I, j ≠ i ∧ ¬ G.Adj j i) →
      ((Ω₀.filter fun ω ↦ ω ∈ E i ∧ ∀ j ∈ I, ω ∉ E j).card : ℝ) * (Ω₀.card : ℝ) ≤
        ((Ω₀.filter (· ∈ E i)).card : ℝ) *
          ((Ω₀.filter fun ω ↦ ∀ j ∈ I, ω ∉ E j).card : ℝ))
    {p c : ℝ} {d : ℕ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hp : ∀ i ∈ J, ((Ω₀.filter (· ∈ E i)).card : ℝ) ≤ p * (Ω₀.card : ℝ))
    (hdeg : ∀ i ∈ J, (neighborIn G J i).card ≤ d) (hpc : p ≤ c * (1 - c) ^ d) :
    (1 - c) ^ J.card * (Ω₀.card : ℝ) ≤
      ((Ω₀.filter fun ω ↦ ∀ j ∈ J, ω ∉ E j).card : ℝ) := by
  simpa only [Finset.prod_const] using
    card_filter_forall_notMem_ge_of_negativeDependency hΩ₀ hdep (x := fun _ ↦ c)
      (fun _ _ ↦ ⟨hc0, hc1⟩) fun i hi ↦ by
        rw [Finset.prod_const]
        have hstep : p ≤ c * (1 - c) ^ (neighborIn G J i).card :=
          hpc.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (sub_pos.mpr hc1).le (sub_le_self 1 hc0) (hdeg i hi)) hc0)
        exact (hp i hi).trans (mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _))

end UniformFiniteSample

section Counterexamples

/-- **Counterexample to neighbor-only conditioning in the Lopsided Lovász Local Lemma**: on the
uniform probability space `Bool` with the edgeless graph `⊥ : SimpleGraph (Fin 2)`, complementary
events $A_0 = \{\mathrm{true}\}$, $A_1 = \{\mathrm{false}\}$, and weights $x_i = 1 / 2$, each
conditioning event $\bigcap_{j \in N_\bot(i)} A_j^c = \mathrm{univ}$ has probability $1 > 0$,
$(P[\cdot \mid \bigcap_{j \in N_\bot(i)} A_j^c]).\mathrm{real}\;(A_i) \le P.\mathrm{real}(A_i)$
holds, $x_i > 0$, and $P.\mathrm{real}(A_i) \le x_i \prod_{j \in N_\bot(i)} (1 - x_j)$ holds,
yet $P.\mathrm{real}(\bigcap_i A_i^c) = 0 < 1 / 4 = \prod_i (1 - x_i)$. -/
theorem exists_neighborCond_counterexample_llll :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (A : Fin 2 → Set Bool) (x : Fin 2 → ℝ),
      (∀ i, MeasurableSet (A i)) ∧
      (∀ i, 0 < P.real (⋂ j ∈ (⊥ : SimpleGraph (Fin 2)).neighborFinset i, (A j)ᶜ)) ∧
      (∀ i, (P[|⋂ j ∈ (⊥ : SimpleGraph (Fin 2)).neighborFinset i, (A j)ᶜ]).real (A i) ≤
        P.real (A i)) ∧
      (∀ i, 0 < x i) ∧
      (∀ i, P.real (A i) ≤
        x i * ∏ j ∈ (⊥ : SimpleGraph (Fin 2)).neighborFinset i, (1 - x j)) ∧
      P.real (⋂ i : Fin 2, (A i)ᶜ) = 0 ∧
      ∏ i : Fin 2, (1 - x i) = 1 / 4 ∧
      P.real (⋂ i : Fin 2, (A i)ᶜ) < ∏ i : Fin 2, (1 - x i) := by
  let P : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty
  let A : Fin 2 → Set Bool := fun i ↦ if i = 0 then {true} else {false}
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hbot : ∀ i : Fin 2, (⊥ : SimpleGraph (Fin 2)).neighborFinset i = ∅ := by
    intro i
    ext j
    simp
  have hPA : ∀ i : Fin 2, P.real (A i) = 1 / 2 := by
    intro i
    fin_cases i <;>
      · dsimp only [A]
        split_ifs <;>
          · rw [measureReal_def,
              Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
            norm_num
  have hempty : (⋂ i : Fin 2, (A i)ᶜ) = ∅ := by
    ext b
    simp only [A, Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
      not_forall]
    cases b
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hProd : ∏ i : Fin 2, (1 - x i) = 1 / 4 := by
    simp only [x, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hbi : (⋂ j ∈ (∅ : Finset (Fin 2)), (A j)ᶜ) = Set.univ := by
    ext b
    simp
  refine ⟨P, hprob, A, x, fun _ ↦ MeasurableSet.of_discrete, ?_, ?_,
    fun _ ↦ by norm_num [x], ?_, ?_, hProd, ?_⟩
  · intro i
    rw [hbot i, hbi, probReal_univ]
    exact zero_lt_one
  · intro i
    rw [hbot i, hbi, cond_univ]
  · intro i
    rw [hbot i, hPA i]
    simp only [x, Finset.prod_empty, mul_one, le_refl]
  · rw [hempty, measureReal_empty]
  · rw [hempty, measureReal_empty, hProd]
    norm_num

/-- **Counterexample to omitting $x_i < 1$ in the Lopsided Lovász Local Lemma**: on the uniform
four-point space `Bool × Bool` with `⊥ : SimpleGraph (Fin 2)`, independent coordinate events
$A_0 = \{\omega \mid \omega_1 = \mathrm{true}\}$, $A_1 = \{\omega \mid \omega_2 = \mathrm{true}\}$,
and weights $x_i = 2 > 0$, `IsNegativeDependencyGraph ⊥ A P` and
$P.\mathrm{real}(A_i) \le x_i \prod_{j \in N_\bot(i)} (1 - x_j)$ hold, yet
$P.\mathrm{real}(\bigcap_i A_i^c) = 1 / 4 < 1 = \prod_i (1 - x_i)$. -/
theorem exists_gt_one_weight_counterexample_llll :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (A : Fin 2 → Set (Bool × Bool)) (x : Fin 2 → ℝ),
      IsNegativeDependencyGraph (⊥ : SimpleGraph (Fin 2)) A P ∧
      (∀ i, 0 < x i) ∧
      (∀ i, P.real (A i) ≤
        x i * ∏ j ∈ (⊥ : SimpleGraph (Fin 2)).neighborFinset i, (1 - x j)) ∧
      P.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 ∧
      ∏ i : Fin 2, (1 - x i) = 1 ∧
      P.real (⋂ i : Fin 2, (A i)ᶜ) < ∏ i : Fin 2, (1 - x i) := by
  let Ω₀ : Finset (Bool × Bool) := Finset.univ
  let P : Measure (Bool × Bool) := Measure.uniformOfFinset Ω₀
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty
  let A : Fin 2 → Set (Bool × Bool) := fun i ↦
    {ω | if i = 0 then ω.1 = true else ω.2 = true}
  let x : Fin 2 → ℝ := fun _ ↦ 2
  have hbot : ∀ i : Fin 2, (⊥ : SimpleGraph (Fin 2)).neighborFinset i = ∅ := by
    intro i
    ext j
    simp
  have hG : IsNegativeDependencyGraph (⊥ : SimpleGraph (Fin 2)) A P := by
    refine isNegativeDependencyGraph_uniformOfFinset (fun _ ↦ MeasurableSet.of_discrete) ?_
    intro i I hI
    fin_cases i
    · have hsub1 : I ⊆ {1} := fun j hj ↦ by
        have hne : j ≠ 0 := (hI j hj).1
        fin_cases j <;> simp_all
      simp only [Fin.zero_eta]
      rcases Finset.subset_singleton_iff.mp hsub1 with rfl | rfl <;> norm_cast
    · have hsub0 : I ⊆ {0} := fun j hj ↦ by
        have hne : j ≠ 1 := (hI j hj).1
        fin_cases j <;> simp_all
      simp only [Fin.mk_one]
      rcases Finset.subset_singleton_iff.mp hsub0 with rfl | rfl <;> norm_cast
  have hPA : ∀ i : Fin 2, P.real (A i) = 1 / 2 := by
    intro i
    rw [show P.real (A i) = ((Ω₀.filter (· ∈ A i)).card : ℝ) / (Ω₀.card : ℝ) from
      measureReal_uniformOfFinset_eq Ω₀ (A i)]
    have hc0 : Ω₀.card = 4 := by decide
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hci : (Ω₀.filter (· ∈ A 0)).card = 2 := by decide
      rw [hci, hc0]
      norm_num
    · have hci : (Ω₀.filter (· ∈ A 1)).card = 2 := by decide
      rw [hci, hc0]
      norm_num
  have hInter : P.real (⋂ i : Fin 2, (A i)ᶜ) = 1 / 4 := by
    have hset : (⋂ i : Fin 2, (A i)ᶜ) = {(false, false)} := by
      ext ⟨b₁, b₂⟩
      simp only [A, Set.mem_iInter, Set.mem_compl_iff, Fin.forall_fin_two, Fin.isValue,
        Set.mem_ofPred_eq, Fin.reduceEq, ↓reduceIte, Bool.not_eq_true, Set.mem_singleton_iff,
        Prod.mk.injEq]
    rw [hset, measureReal_def,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ (false, false))]
    norm_num
  have hProd : ∏ i : Fin 2, (1 - x i) = 1 := by
    simp only [x, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨P, hprob, A, x, hG, fun _ ↦ by norm_num [x], ?_, hInter, hProd, by linarith⟩
  intro i
  rw [hbot i, hPA i]
  simp only [x, Finset.prod_empty, mul_one]
  norm_num

end Counterexamples

end Papers.arxiv_2507_18629
