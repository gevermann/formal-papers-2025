module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.AlmostBentCharacterization
public import Papers.arxiv_2508_14265.FourConcatMSubspaces

/-!
# Same-Partition Four-Concatenations and Concatenations Outside $\mathcal{M}^\#$

This module formalizes Subsections 3.2 and 4.3 of Kudin, Pasalic,
Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"* (`arXiv:2508.14265`),
under standard Lean axioms:

1. **Same-partition four-concatenations in $\mathcal{GMM}_{m+1}$**: fiber-sum and pairwise-product
   criteria for bentness of $f_1 \parallel f_2 \parallel f_3 \parallel f_4$ when
   $f_i(x, y) = x \cdot \phi(y) + h_i(y)$ share a $2$-flat partition $\phi$, plus the $4 \times 4$
   fiber-matrix characterization via row weights and column sums.
2. **Embedding every bent $\mathcal{GMM}_{m+1}$ function into $\mathcal{M}^\#$**: explicit
   fiber-matrix constructions extending any bent $f_1 \in \mathcal{GMM}_{m+1}$ on
   $\mathbb{F}_2^{2m}$ by bent $f_2, f_3, f_4 \in \mathcal{GMM}_{m+1}$ with
   $f_1 \parallel f_2 \parallel f_3 \parallel f_4 \in \mathcal{M}^\#$ on $\mathbb{F}_2^{2(m+1)}$.
3. **Bent four-concatenations outside $\mathcal{M}^\#$ via $(P_1)$ permutations**: for $m \ge 2$
   and any $(P_1)$ permutation $\pi$ on $\mathbb{F}_2^m$, $q \parallel g \parallel q \parallel
   (g + 1)$ ($q(x, y) = x \cdot \pi(y)$, $g = q \circ A$) lies in
   $\mathcal{GMM}_{m+2}^\# \setminus \mathcal{M}^\#$, precomposing with a coordinate swap lands in
   strict $\mathcal{GMM}_{m+2} \setminus \mathcal{M}^\#$, and combining with the embedding theorem
   produces $F \in \mathcal{M}^\#$ whose $(0, 0)$ slice lies outside $\mathcal{M}^\#$ for all even
   dimensions $2m' \ge 8$.
4. **Explicit $8$-variable and $10$-variable constructions**: verification of the cubic $4$-to-$1$
   map $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ and $h_1, h_2, h_3, h_4 : \mathbb{F}_2^5 \to
   \mathbb{F}_2$ yielding four bent functions in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$ on
   $\mathbb{F}_2^8$ whose concatenation (and complement) belongs to $\mathcal{M}^\#$ on
   $\mathbb{F}_2^{10}$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_14265`:
- `isBentZMod2_evenFourConcat_almostMMForm_iff`, `isBentZMod2_evenFourConcat_almostMMForm_lex_iff`
- `fiberMatrix`, `forall_isBentZMod2_almostMMForm_iff_fiberMatrix_row_sum`,
  `isBentZMod2_evenFourConcat_almostMMForm_iff_fiberMatrix`
- `evenFourConcat_almostMMForm_mem_mmCompletedClass_of_sum_eq_zero`,
  `exists_bent_evenFourConcat_mem_mmCompletedClass_of_gmmClass`
- `evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1`, `swapCoordLinearEquiv`,
  `isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1`,
  `erratum_thm48_m_eq_one_false`, `erratum_sec43_literal_B_not_mem_gmmClass`
- `exists_evenFourConcat_mem_mmCompletedClass_slice_not_mem`
- `ex315Phi`, `ex315H`, `isTwoFlatPartition_ex315Phi`, `hasPropP1Star_ex315Phi`,
  `forall_exists_dotProduct_firstDeriv_ex315Phi_ne_zero`, `fiberWeight_ex315H`,
  `isBentZMod2_and_not_mem_mmCompletedClass_ex315`,
  `isBentZMod2_and_mem_mmCompletedClass_evenFourConcat_ex315`

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`):
- Theorem 3.10 (`\label{theo: dualofconcatenation}`, L607–648):
  `isBentZMod2_evenFourConcat_almostMMForm_iff`,
  `isBentZMod2_evenFourConcat_almostMMForm_lex_iff`.
- Remark 3.11 (`\label{rem: matrixHa}`, L650–670): `fiberMatrix`, `hammingNorm_fiberMatrix_row`,
  `forall_isBentZMod2_almostMMForm_iff_fiberMatrix_row_sum`,
  `isBentZMod2_evenFourConcat_almostMMForm_iff_fiberMatrix`.
- Theorem 3.13 (`\label{th:outsidein}`, L694–731):
  `evenFourConcat_almostMMForm_mem_mmCompletedClass_of_sum_eq_zero`,
  `exists_bent_evenFourConcat_mem_mmCompletedClass_of_gmmClass`.
- Corollary 3.14 (L734–741): `exists_evenFourConcat_mem_mmCompletedClass_slice_not_mem`.
- Example 3.15 (`\label{eq: the first phi}`, L743–778): `ex315Phi`, `ex315H`,
  `isTwoFlatPartition_ex315Phi`, `hasPropP1Star_ex315Phi`,
  `forall_exists_dotProduct_firstDeriv_ex315Phi_ne_zero`, `fiberWeight_ex315H`,
  `isBentZMod2_and_not_mem_mmCompletedClass_ex315`,
  `isBentZMod2_and_mem_mmCompletedClass_evenFourConcat_ex315`.
- Theorem 4.8 & Section 4.3 lift (`\label{th:4concatoutsideMM}`, L925–950,
  L969–975): `evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1`, `swapCoordLinearEquiv`,
  `isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1`.

## Formalization Notes

- **Erratum 1b (Section 4.3 coordinate swap $B$, L973–975, `arXiv:2508.14265`)**:
  Under Section 2.1's big-endian indexing $(x, 0, 1) \mapsto f_2(x)$ and
  $(x, 1, 0) \mapsto f_3(x)$, the $m$-dimensional $\mathcal{M}$-subspace of
  $f = q \parallel g \parallel q \parallel (g + 1)$ at L971–973 is
  $W = \langle \mathbb{F}_2^{m-1} \times \{0_{m+3}\}, (0_{2m}, 1, 0) \rangle$ (with $1$ at
  penultimate index $2m$, not final index $2m + 1$). Inheriting Theorem 4.9 item c)'s swapped
  generator, L974 swaps $x_m$ (index $m - 1$) with final coordinate $y_{m+1}$ (index $2m + 1$),
  failing to land in $\mathcal{GMM}_5$ at $m = 3$ (`erratum_sec43_literal_B_not_mem_gmmClass`);
  swapping indices $m - 1$ and $2m$ lands in $\mathcal{GMM}_{m+2} \setminus \mathcal{M}^\#$ for
  all $m \ge 2$ (`isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1`).
- **Erratum 2 (Theorem 4.8 omitted $m \ge 2$, L942–946, `arXiv:2508.14265`)**:
  At $m = 1$, $\pi = \mathrm{id}$ vacuously satisfies $(P_1)$ and $W_0 = \{0_2\}$ has dimension
  $m - 1 = 0$ stabilized by $A(x_1, y_1) = (y_1, x_1)$ while $\mathbb{F}_2^1 \times \{0_1\}$ is
  moved, yet $q(x_1, y_1) = x_1 y_1 = g(x_1, y_1)$ yields
  $q \parallel g \parallel q \parallel (g + 1) \in \mathcal{M}^\#$
  (`erratum_thm48_m_eq_one_false`).
- **Minor domain typo in Theorem 3.10 (L608, `arXiv:2508.14265`)**:
  L608 writes $h_i : \mathbb{F}_2^m \to \mathbb{F}_2$ whereas L609 evaluates $h_i(y)$ for
  $y \in \mathbb{F}_2^{m+1}$; formalized on `Fin (m + 1) → ZMod 2`.
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_zmod2, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

private lemma sum_fin_four_const_zmod2 (c : ZMod 2) : (∑ _i : Fin 4, c) = 0 := by
  rw [Fin.sum_univ_four, add_self_zmod2, zero_add, add_self_zmod2]

private lemma sum_dotProduct_right {α : Type*} {p : ℕ} (s : Finset α)
    (b : Fin p → ZMod 2) (f : α → Fin p → ZMod 2) :
    (∑ y ∈ s, dotProduct b (f y)) = dotProduct b (∑ y ∈ s, f y) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

private lemma mul_dotProduct_zmod2 {p : ℕ} (c : ZMod 2) (b y : Fin p → ZMod 2) :
    c * dotProduct b y = dotProduct b (c • y) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-! ### Same-Partition Four-Concatenation Bentness Criterion -/

private lemma quadOddSelector_add_of_sum_one_zero {u v : Fin 4 → ZMod 2}
    (hu : (∑ j : Fin 4, u j) = 1) (hv : (∑ j : Fin 4, v j) = 0) :
    quadOddSelector (fun j ↦ u j + v j) =
      quadOddSelector u + quadOddSelector v + ∑ j : Fin 4, u j * v j := by
  simp only [quadOddSelector_apply]; revert u v hu hv; decide

private lemma fin4_sum_zero_cases {c : Fin 4 → ZMod 2} (hc : (∑ j : Fin 4, c j) = 0) :
    (∀ j : Fin 4, c j = 0) ∨ (∀ j : Fin 4, c j = 1) ∨ ∃ j₁ j₂ : Fin 4, j₁ ≠ j₂ ∧
      ∀ j : Fin 4, c j = (if j = j₁ then 1 else 0) + (if j = j₂ then 1 else 0) := by
  revert c hc; decide

/-- Necessary and sufficient conditions for the four-concatenation
$f_0 \parallel f_1 \parallel f_2 \parallel f_3$ of four bent Boolean functions
$f_i(x, y) = x \cdot \phi(y) + h_i(y)$ in $\mathcal{GMM}_{m+1}$ sharing the same partition map
$\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$) to be bent on
$\mathbb{F}_2^{2(m+1)}$, with respect to any strict total order $r$ on $\mathbb{F}_2^{m+1}$. -/
theorem isBentZMod2_evenFourConcat_almostMMForm_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : ∀ i : Fin 4, IsBentZMod2 (almostMMForm hm φ (h i)))
    (r : (Fin (m + 1) → ZMod 2) → (Fin (m + 1) → ZMod 2) → Prop)
    [IsStrictTotalOrder (Fin (m + 1) → ZMod 2) r] :
    IsBentZMod2 (evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
        (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3))) ↔
      ∀ a : Fin (m - 1) → ZMod 2,
        (∑ i : Fin 4, strictPairSum r (fiberFinset φ a) (h i)) = 1 ∧
          ((∀ y ∈ fiberFinset φ a, (∑ i : Fin 4, h i y) = 0) ∨
            (∀ y ∈ fiberFinset φ a, (∑ i : Fin 4, h i y) = 1)) := by
  have hφ : IsTwoFlatPartition φ := ((isBentZMod2_almostMMForm_iff hm φ (h 0)).mp (hbent 0)).1
  have hh : ∀ i : Fin 4, HasOddFiberWeights φ (h i) :=
    fun i ↦ ((isBentZMod2_almostMMForm_iff hm φ (h i)).mp (hbent i)).2
  rw [isBentZMod2_evenFourConcat_iff (hbent 0) (hbent 1) (hbent 2) (hbent 3)]
  have hblock :
      (∀ ω : Fin (2 * m) → ZMod 2,
        bentDualZMod2 (almostMMForm hm φ (h 0)) ω + bentDualZMod2 (almostMMForm hm φ (h 1)) ω +
          bentDualZMod2 (almostMMForm hm φ (h 2)) ω +
          bentDualZMod2 (almostMMForm hm φ (h 3)) ω = 1) ↔
      ∀ (a : Fin (m - 1) → ZMod 2) (b : Fin (m + 1) → ZMod 2),
        (∑ i : Fin 4,
          bentDualZMod2 (almostMMForm hm φ (h i)) (evenBlockEquiv m 1 hm (a, b))) = 1 :=
    ⟨fun hall a b ↦ by rw [Fin.sum_univ_four]; exact hall (evenBlockEquiv m 1 hm (a, b)),
      fun hall ω ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective ω
        simpa [Fin.sum_univ_four] using hall a b⟩
  rw [hblock]; refine forall_congr' fun a ↦ ?_
  rcases isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a with ⟨hcard, hsum_y0⟩
  let e : Fin 4 ≃ fiberFinset φ a :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
  let y : Fin 4 → (Fin (m + 1) → ZMod 2) := fun j ↦ (e j).1
  have hy_inj : Function.Injective y := Subtype.val_injective.comp e.injective
  have hy_sum : (∑ j : Fin 4, y j) = 0 := by
    rw [Fintype.sum_equiv e _ (fun z : fiberFinset φ a ↦ z.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ z), hsum_y0]
  have hh_sum : ∀ i : Fin 4, (∑ j : Fin 4, h i (y j)) = 1 := fun i ↦ by
    rw [Fintype.sum_equiv e _ (fun z : fiberFinset φ a ↦ h i z.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ h i z)]
    exact hasOddFiberWeights_iff_sum_eq_one.mp (hh i) a
  let c : Fin 4 → ZMod 2 := fun j ↦ ∑ i : Fin 4, h i (y j)
  have hc_sum : (∑ j : Fin 4, c j) = 0 := by
    dsimp [c]; rw [Finset.sum_comm]; simp_rw [hh_sum]; exact sum_fin_four_const_zmod2 1
  have hdual_sum : ∀ b : Fin (m + 1) → ZMod 2,
      (∑ i : Fin 4, bentDualZMod2 (almostMMForm hm φ (h i)) (evenBlockEquiv m 1 hm (a, b))) =
        (∑ i : Fin 4, strictPairSum r (fiberFinset φ a) (h i)) +
          dotProduct b (∑ j : Fin 4, c j • y j) := fun b ↦ by
    have hv_sum : (∑ j : Fin 4, dotProduct b (y j)) = 0 := by
      rw [sum_dotProduct_right, hy_sum, dotProduct_zero]
    have hterm : ∀ i : Fin 4,
        bentDualZMod2 (almostMMForm hm φ (h i)) (evenBlockEquiv m 1 hm (a, b)) =
          strictPairSum r (fiberFinset φ a) (h i) + quadOddSelector (fun j ↦ dotProduct b (y j)) +
            dotProduct b (∑ j : Fin 4, h i (y j) • y j) := fun i ↦ by
      rw [bentDualZMod2_almostMMForm hm (hbent i) r a b,
        strictPairSum_eq_quadOddSelector r (fiberFinset φ a) e,
        strictPairSum_eq_quadOddSelector r (fiberFinset φ a) e (h i),
        quadOddSelector_add_of_sum_one_zero (hh_sum i) hv_sum]
      congr 1
      exact (Finset.sum_congr rfl fun j _ ↦ mul_dotProduct_zmod2 (h i (y j)) b (y j)).trans
        (sum_dotProduct_right Finset.univ b _)
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fin_four_const_zmod2, add_zero,
      sum_dotProduct_right]
    congr 2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
  simp_rw [hdual_sum]
  have hlin_iff :
      (∀ b : Fin (m + 1) → ZMod 2,
        (∑ i : Fin 4, strictPairSum r (fiberFinset φ a) (h i)) +
          dotProduct b (∑ j : Fin 4, c j • y j) = 1) ↔
      (∑ i : Fin 4, strictPairSum r (fiberFinset φ a) (h i)) = 1 ∧
        (∑ j : Fin 4, c j • y j) = 0 := by
    refine ⟨fun hall ↦ ?_, fun ⟨hS, hV⟩ b ↦ by rw [hS, hV, dotProduct_zero, add_zero]⟩
    have hS : (∑ i : Fin 4, strictPairSum r (fiberFinset φ a) (h i)) = 1 := by simpa using hall 0
    refine ⟨hS, funext fun k ↦ ?_⟩
    have hk := hall (Pi.single k 1); rw [hS, single_dotProduct, one_mul] at hk
    exact add_left_cancel (a := (1 : ZMod 2)) (by simpa using hk)
  rw [hlin_iff]; refine and_congr_right fun _ ↦ ?_
  have hc_iff :
      (∑ j : Fin 4, c j • y j) = 0 ↔ (∀ j : Fin 4, c j = 0) ∨ (∀ j : Fin 4, c j = 1) := by
    refine ⟨fun hV ↦ ?_, fun h01 ↦ ?_⟩
    · rcases fin4_sum_zero_cases hc_sum with h0 | h1 | ⟨j₁, j₂, hjne, hpair⟩
      · exact Or.inl h0
      · exact Or.inr h1
      · exfalso
        have hpair_sum : (∑ j : Fin 4, c j • y j) = y j₁ + y j₂ := by
          simp_rw [hpair, add_smul]; rw [Finset.sum_add_distrib]; simp [ite_smul]
        rw [hpair_sum] at hV; exact hjne (hy_inj (eq_of_add_eq_zero_zmod2 hV))
    · rcases h01 with h0 | h1 <;> [simp [h0]; simp [h1, hy_sum]]
  have hall_eq : ∀ d : ZMod 2,
      (∀ j : Fin 4, c j = d) ↔ ∀ z ∈ fiberFinset φ a, (∑ i : Fin 4, h i z) = d := fun d ↦
    ⟨fun hd z hz ↦ by simpa [c, y] using hd (e.symm ⟨z, hz⟩), fun hd j ↦ hd (e j).1 (e j).2⟩
  rw [hc_iff, hall_eq 0, hall_eq 1]

/-- Lexicographic specialization of `isBentZMod2_evenFourConcat_almostMMForm_iff` using
`zmod2LexLT`. -/
theorem isBentZMod2_evenFourConcat_almostMMForm_lex_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : ∀ i : Fin 4, IsBentZMod2 (almostMMForm hm φ (h i))) :
    IsBentZMod2 (evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
        (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3))) ↔
      ∀ a : Fin (m - 1) → ZMod 2,
        (∑ i : Fin 4, strictPairSum zmod2LexLT (fiberFinset φ a) (h i)) = 1 ∧
          ((∀ y ∈ fiberFinset φ a, (∑ i : Fin 4, h i y) = 0) ∨
            (∀ y ∈ fiberFinset φ a, (∑ i : Fin 4, h i y) = 1)) :=
  isBentZMod2_evenFourConcat_almostMMForm_iff hm hbent zmod2LexLT

/-! ### Four-by-Four Fiber Matrix Formulation -/

/-- The $4 \times 4$ matrix $H_a = (h_i(y_j))_{i, j \in \mathrm{Fin}\,4}$ over $\mathbb{F}_2$
associated with four Boolean functions $h_0, h_1, h_2, h_3 : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$
and an enumeration $e : \mathrm{Fin}\,4 \simeq \phi^{-1}(a)$ of the fiber $\phi^{-1}(a)$. -/
def fiberMatrix {m : ℕ} {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ h i (e j).1

lemma fiberMatrix_def {m : ℕ} {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) :
    fiberMatrix h a e = Matrix.of fun i j ↦ h i (e j).1 := by rfl

@[simp, grind =] lemma fiberMatrix_apply {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) (i j : Fin 4) :
    fiberMatrix h a e i j = h i (e j).1 := by rfl

/-- The Hamming weight of row $i$ of `fiberMatrix h a e` agrees with `fiberWeight φ (h i) a`. -/
theorem hammingNorm_fiberMatrix_row {m : ℕ} {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2)
    (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) (i : Fin 4) :
    hammingNorm (fiberMatrix h a e i) = fiberWeight φ (h i) a := by
  rw [hammingNorm_zmod2_eq_card_filter_one, fiberWeight_def]
  refine Finset.card_bij (fun j _ ↦ (e j).1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨(e j).2, by simpa using (Finset.mem_filter.mp hj).2⟩)
    (fun j₁ _ j₂ _ heq ↦ e.injective (Subtype.ext heq)) fun y hy ↦ ?_
  rcases Finset.mem_filter.mp hy with ⟨hy_mem, hy_one⟩
  exact ⟨e.symm ⟨y, hy_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hy_one]⟩, by simp⟩

/-- When $\phi$ induces a $2$-flat partition of $\mathbb{F}_2^{m+1}$ ($m \ge 1$), the four
functions $f_i(x, y) = x \cdot \phi(y) + h_i(y)$ ($i \in \mathrm{Fin}\,4$) are all bent if and
only if every row of every fiber matrix $H_a$ sums to $1$. -/
theorem forall_isBentZMod2_almostMMForm_iff_fiberMatrix_row_sum {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)} (hφ : IsTwoFlatPartition φ)
    (h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2) :
    (∀ i : Fin 4, IsBentZMod2 (almostMMForm hm φ (h i))) ↔
      ∀ (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) (i : Fin 4),
        (∑ j : Fin 4, fiberMatrix h a e i j) = 1 := by
  simp_rw [isBentZMod2_almostMMForm_iff hm, hasOddFiberWeights_iff_sum_eq_one]
  refine ⟨fun hall a e i ↦ ?_, fun hall i ↦ ⟨hφ, fun a ↦ ?_⟩⟩
  · simp_rw [fiberMatrix_apply]
    rw [Fintype.sum_equiv e _ (fun z : fiberFinset φ a ↦ h i z.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ h i z)]
    exact (hall i).2 a
  · have hcard := (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1
    let e : Fin 4 ≃ fiberFinset φ a :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
    have he := hall a e i; simp_rw [fiberMatrix_apply] at he
    rwa [Fintype.sum_equiv e _ (fun z : fiberFinset φ a ↦ h i z.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ h i z)] at he

/-- Fiber-matrix characterization of bentness of the same-partition four-concatenation
$f_0 \parallel f_1 \parallel f_2 \parallel f_3$: assuming each $f_i$ is bent, the concatenation is
bent if and only if for every $a \in \mathbb{F}_2^{m-1}$ and fiber enumeration $e$, the matrix
$H_a$ has an odd number of rows of Hamming weight $3$ and all column sums equal to $0$ or all
column sums equal to $1$. -/
theorem isBentZMod2_evenFourConcat_almostMMForm_iff_fiberMatrix {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : ∀ i : Fin 4, IsBentZMod2 (almostMMForm hm φ (h i))) :
    IsBentZMod2 (evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
        (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3))) ↔
      ∀ (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a),
        Odd (Finset.univ.filter (fun i : Fin 4 ↦ hammingNorm (fiberMatrix h a e i) = 3)).card ∧
          ((∀ j : Fin 4, (∑ i : Fin 4, fiberMatrix h a e i j) = 0) ∨
            (∀ j : Fin 4, (∑ i : Fin 4, fiberMatrix h a e i j) = 1)) := by
  have hφ : IsTwoFlatPartition φ := ((isBentZMod2_almostMMForm_iff hm φ (h 0)).mp (hbent 0)).1
  have hh : ∀ i : Fin 4, HasOddFiberWeights φ (h i) :=
    fun i ↦ ((isBentZMod2_almostMMForm_iff hm φ (h i)).mp (hbent i)).2
  rw [isBentZMod2_evenFourConcat_almostMMForm_lex_iff hm hbent]
  have hrow_iff : ∀ (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a),
      (∑ i : Fin 4, strictPairSum zmod2LexLT (fiberFinset φ a) (h i)) = 1 ↔
        Odd (Finset.univ.filter (fun i : Fin 4 ↦
          hammingNorm (fiberMatrix h a e i) = 3)).card := by
    intro a e; simp_rw [strictPairSum_eq_quadOddSelector zmod2LexLT (fiberFinset φ a) e]
    change (∑ i : Fin 4, quadOddSelector (fiberMatrix h a e i)) = 1 ↔ _
    rw [sum_zmod2_eq_one_iff_odd_card_filter]
    have hfilt :
        Finset.univ.filter (fun i : Fin 4 ↦ quadOddSelector (fiberMatrix h a e i) = 1) =
          Finset.univ.filter (fun i : Fin 4 ↦ hammingNorm (fiberMatrix h a e i) = 3) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hw13 := fiberWeight_eq_one_or_three_of_isTwoFlatPartition_of_hasOddFiberWeights
        hφ (hh i) a
      rw [← hammingNorm_fiberMatrix_row h a e i] at hw13
      rcases hw13 with h1 | h3 <;>
        [rw [quadOddSelector_eq_of_hammingNorm_one h1, h1];
         rw [quadOddSelector_eq_of_hammingNorm_three h3, h3]] <;> decide
    rw [hfilt]
  have hcol_iff : ∀ (a : Fin (m - 1) → ZMod 2) (e : Fin 4 ≃ fiberFinset φ a) (d : ZMod 2),
      (∀ y ∈ fiberFinset φ a, (∑ i : Fin 4, h i y) = d) ↔
        ∀ j : Fin 4, (∑ i : Fin 4, fiberMatrix h a e i j) = d := fun a e d ↦
    ⟨fun hy j ↦ by simpa using hy (e j).1 (e j).2,
      fun hj y hy ↦ by simpa using hj (e.symm ⟨y, hy⟩)⟩
  refine ⟨fun hall a e ↦ ?_, fun hall a ↦ ?_⟩
  · rcases hall a with ⟨hp, hc0 | hc1⟩
    · exact ⟨(hrow_iff a e).mp hp, Or.inl ((hcol_iff a e 0).mp hc0)⟩
    · exact ⟨(hrow_iff a e).mp hp, Or.inr ((hcol_iff a e 1).mp hc1)⟩
  · have hcard := (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1
    let e : Fin 4 ≃ fiberFinset φ a :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
    rcases hall a e with ⟨hp, hc0 | hc1⟩
    · exact ⟨(hrow_iff a e).mpr hp, Or.inl ((hcol_iff a e 0).mpr hc0)⟩
    · exact ⟨(hrow_iff a e).mpr hp, Or.inr ((hcol_iff a e 1).mpr hc1)⟩

/-! ### Embedding Bent $\mathcal{GMM}_{m+1}$ Functions into $\mathcal{M}^\#$ -/

/-- Whenever a same-partition four-concatenation $f_0 \parallel f_1 \parallel f_2 \parallel f_3$
of functions $f_i(x, y) = x \cdot \phi(y) + h_i(y)$ in $\mathcal{GMM}_{m+1}$ ($m \ge 1$) is bent
and satisfies $\sum_{i=0}^3 h_i(y) = 0$ for all $y \in \mathbb{F}_2^{m+1}$, the concatenation
belongs to $\mathcal{M}^\#$ on $\mathbb{F}_2^{2(m+1)}$. -/
theorem evenFourConcat_almostMMForm_mem_mmCompletedClass_of_sum_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hf_bent : IsBentZMod2 (evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
        (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3))))
    (hsum : ∀ y : Fin (m + 1) → ZMod 2, (∑ i : Fin 4, h i y) = 0) :
    evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
        (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3)) ∈ mmCompletedClass (m + 1) := by
  rw [evenFourConcat_mem_mmCompletedClass_iff hm hf_bent]
  let V := canonicalEvenMSubspace m 1 hm
  have hfd : ∀ v ∈ V, ∀ i : Fin 4, firstDeriv v (almostMMForm hm φ (h i)) =
      fun z ↦ dotProduct ((evenBlockEquiv m 1 hm).symm v).1
        (φ ((evenBlockEquiv m 1 hm).symm z).2) := by
    intro v hv i; obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective v
    obtain rfl : v₂ = 0 := (evenBlockEquiv_mem_canonicalEvenMSubspace_iff m 1 hm v₁ v₂).mp hv
    ext z; obtain ⟨⟨x, y⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective z
    simp only [LinearEquiv.symm_apply_apply, firstDeriv_apply, ← map_add, Prod.mk_add_mk,
      add_zero, almostMMForm_evenBlockEquiv, add_dotProduct]
    calc (dotProduct x (φ y) + dotProduct v₁ (φ y) + h i y) + (dotProduct x (φ y) + h i y)
        = dotProduct v₁ (φ y) + (dotProduct x (φ y) + dotProduct x (φ y)) +
            (h i y + h i y) := by abel
      _ = dotProduct v₁ (φ y) := by rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]
  refine Or.inr (Or.inr ⟨V, 0, 0, finrank_canonicalEvenMSubspace m 1 hm,
    isMSubspace_canonical_almostMMForm hm φ (h 0), isMSubspace_canonical_almostMMForm hm φ (h 1),
    isMSubspace_canonical_almostMMForm hm φ (h 2), isMSubspace_canonical_almostMMForm hm φ (h 3),
    fun v hv ↦ by simp only [translateMap_zero, hfd v hv 0, hfd v hv 1, hfd v hv 2, hfd v hv 3,
      add_self_zmod2, and_self], fun z ↦ ?_⟩)
  obtain ⟨⟨x, y⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective z
  simp only [add_zero, almostMMForm_evenBlockEquiv]
  have hy0 := hsum y; rw [Fin.sum_univ_four] at hy0
  calc (dotProduct x (φ y) + h 0 y) + (dotProduct x (φ y) + h 1 y) +
        (dotProduct x (φ y) + h 2 y) + (dotProduct x (φ y) + h 3 y)
      = (dotProduct x (φ y) + dotProduct x (φ y)) + (dotProduct x (φ y) + dotProduct x (φ y)) +
          (h 0 y + h 1 y + h 2 y + h 3 y) := by abel
    _ = 0 := by rw [add_self_zmod2, hy0, add_zero]

private def eq5WeightThreeMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]
private def eq6WeightOneMatrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 1, 0]]
private def firstZeroFin4 (r₀ : Fin 4 → ZMod 2) : Fin 4 :=
  if r₀ 0 = 0 then 0 else if r₀ 1 = 0 then 1 else if r₀ 2 = 0 then 2 else 3
private def firstOneFin4 (r₀ : Fin 4 → ZMod 2) : Fin 4 :=
  if r₀ 0 = 1 then 0 else if r₀ 1 = 1 then 1 else if r₀ 2 = 1 then 2 else 3

private def completeFiberMatrix (r₀ : Fin 4 → ZMod 2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  if hammingNorm r₀ = 3 then
    Matrix.of fun i j ↦ eq5WeightThreeMatrix i (Equiv.swap (firstZeroFin4 r₀) 3 j)
  else
    Matrix.of fun i j ↦ eq6WeightOneMatrix i (Equiv.swap (firstOneFin4 r₀) 0 j)

private lemma completeFiberMatrix_spec {r₀ : Fin 4 → ZMod 2} (hr₀ : (∑ j : Fin 4, r₀ j) = 1) :
    (∀ j : Fin 4, completeFiberMatrix r₀ 0 j = r₀ j) ∧
      (∀ i : Fin 4, (∑ j : Fin 4, completeFiberMatrix r₀ i j) = 1) ∧
      Odd (Finset.univ.filter (fun i : Fin 4 ↦ hammingNorm (completeFiberMatrix r₀ i) = 3)).card ∧
      (∀ j : Fin 4, (∑ i : Fin 4, completeFiberMatrix r₀ i j) = 0) := by
  revert r₀ hr₀; decide

/-- Every bent Boolean function $f_1 \in \mathcal{GMM}_{m+1}$ on $\mathbb{F}_2^{2m}$ ($m \ge 1$)
extends by three bent functions $f_2, f_3, f_4 \in \mathcal{GMM}_{m+1}$ on $\mathbb{F}_2^{2m}$ so
that the four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4$ belongs to the
completed Maiorana–McFarland class $\mathcal{M}^\#$ on $\mathbb{F}_2^{2(m+1)}$. -/
theorem exists_bent_evenFourConcat_mem_mmCompletedClass_of_gmmClass {m : ℕ} (hm : 1 ≤ m)
    {f₁ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁_gmm : f₁ ∈ gmmClass m 1) (hf₁_bent : IsBentZMod2 f₁) :
    ∃ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2,
      IsBentZMod2 f₂ ∧ IsBentZMod2 f₃ ∧ IsBentZMod2 f₄ ∧
      f₂ ∈ gmmClass m 1 ∧ f₃ ∈ gmmClass m 1 ∧ f₄ ∈ gmmClass m 1 ∧
      evenFourConcat f₁ f₂ f₃ f₄ ∈ mmCompletedClass (m + 1) := by
  obtain ⟨φ, h₁, hf₁_eq⟩ := (mem_gmmClass_iff hm).mp hf₁_gmm
  rw [← almostMMForm_def] at hf₁_eq; subst hf₁_eq
  rcases (isBentZMod2_almostMMForm_iff hm φ h₁).mp hf₁_bent with ⟨hφ, hh₁⟩
  let e : ∀ a : Fin (m - 1) → ZMod 2, Fin 4 ≃ fiberFinset φ a := fun a ↦ Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_coe,
      (isTwoFlatPartition_iff_card_four_and_sum_zero.mp hφ a).1])
  let r₀ : (Fin (m - 1) → ZMod 2) → (Fin 4 → ZMod 2) := fun a j ↦ h₁ (e a j).1
  have hr₀_sum : ∀ a : Fin (m - 1) → ZMod 2, (∑ j : Fin 4, r₀ a j) = 1 := fun a ↦ by
    dsimp [r₀]
    rw [Fintype.sum_equiv (e a) _ (fun z : fiberFinset φ a ↦ h₁ z.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ h₁ z)]
    exact hasOddFiberWeights_iff_sum_eq_one.mp hh₁ a
  let h : Fin 4 → (Fin (m + 1) → ZMod 2) → ZMod 2 := fun i y ↦
    completeFiberMatrix (r₀ (φ y)) i ((e (φ y)).symm ⟨y, mem_fiberFinset_iff.mpr rfl⟩)
  have hh_apply : ∀ (a : Fin (m - 1) → ZMod 2) (i : Fin 4)
      (y : Fin (m + 1) → ZMod 2) (hy : φ y = a),
      h i y = completeFiberMatrix (r₀ a) i ((e a).symm ⟨y, mem_fiberFinset_iff.mpr hy⟩) :=
    fun a _ _ hy ↦ by subst hy; rfl
  have hmat_eq : ∀ a : Fin (m - 1) → ZMod 2,
      fiberMatrix h a (e a) = completeFiberMatrix (r₀ a) := fun a ↦ by
    ext i j
    rw [fiberMatrix_apply, hh_apply a i (e a j).1 (mem_fiberFinset_iff.mp (e a j).2)]; simp
  have hh0 : h 0 = h₁ := by
    ext y; have h0 := (completeFiberMatrix_spec (hr₀_sum (φ y))).1
      ((e (φ y)).symm ⟨y, mem_fiberFinset_iff.mpr rfl⟩)
    dsimp [h]; rw [h0]; simp [r₀]
  have hbent_all : ∀ i : Fin 4, IsBentZMod2 (almostMMForm hm φ (h i)) := fun i ↦ by
    refine (isBentZMod2_almostMMForm_iff hm φ (h i)).mpr
      ⟨hφ, hasOddFiberWeights_iff_sum_eq_one.mpr fun a ↦ ?_⟩
    rw [← Finset.sum_coe_sort (fiberFinset φ a) (fun z ↦ h i z),
      ← Fintype.sum_equiv (e a) (fun j ↦ fiberMatrix h a (e a) i j)
        (fun z : fiberFinset φ a ↦ h i z.1) (fun _ ↦ rfl), hmat_eq a]
    exact (completeFiberMatrix_spec (hr₀_sum a)).2.1 i
  have hsum_zero : ∀ y : Fin (m + 1) → ZMod 2, (∑ i : Fin 4, h i y) = 0 := fun y ↦
    (completeFiberMatrix_spec (hr₀_sum (φ y))).2.2.2
      ((e (φ y)).symm ⟨y, mem_fiberFinset_iff.mpr rfl⟩)
  have hf_bent : IsBentZMod2 (evenFourConcat (almostMMForm hm φ (h 0)) (almostMMForm hm φ (h 1))
      (almostMMForm hm φ (h 2)) (almostMMForm hm φ (h 3))) := by
    rw [isBentZMod2_evenFourConcat_almostMMForm_iff_fiberMatrix hm hbent_all]; intro a e'
    have hfilt_eq :
        (Finset.univ.filter (fun i : Fin 4 ↦ hammingNorm (fiberMatrix h a e' i) = 3)) =
          (Finset.univ.filter (fun i : Fin 4 ↦ hammingNorm (fiberMatrix h a (e a) i) = 3)) := by
      ext i; simp [hammingNorm_fiberMatrix_row]
    rw [hfilt_eq, hmat_eq a]
    exact ⟨(completeFiberMatrix_spec (hr₀_sum a)).2.2.1, Or.inl fun j ↦ hsum_zero (e' j).1⟩
  have hf_mm :=
    evenFourConcat_almostMMForm_mem_mmCompletedClass_of_sum_eq_zero hm hf_bent hsum_zero
  rw [hh0] at hf_mm
  exact ⟨almostMMForm hm φ (h 1), almostMMForm hm φ (h 2), almostMMForm hm φ (h 3),
    hbent_all 1, hbent_all 2, hbent_all 3, almostMMForm_mem_gmmClass hm φ (h 1),
    almostMMForm_mem_gmmClass hm φ (h 2), almostMMForm_mem_gmmClass hm φ (h 3), hf_mm⟩

/-! ### Concatenations Outside $\mathcal{M}^\#$ from $(P_1)$ Permutations -/

private lemma isMSubspace_add_one_zmod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) : IsMSubspace (f + 1) U ↔ IsMSubspace f U := by
  have heq : f + 1 = fun z ↦ f (LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2) z + 0) +
      dotProduct 0 z + 1 := by ext z; simp
  rw [heq, isMSubspace_comp_linearEquiv_add_iff]; simp

private lemma firstDeriv_add_one_eq {V : Type*} [AddCommGroup V] (v : V) (f : V → ZMod 2) :
    firstDeriv v (f + 1) = firstDeriv v f := by
  ext x; simp only [firstDeriv_apply, Pi.add_apply, Pi.one_apply]
  calc (f (x + v) + 1) + (f x + 1) = (f (x + v) + f x) + ((1 : ZMod 2) + 1) := by abel
    _ = f (x + v) + f x := by rw [add_self_zmod2, add_zero]

private lemma isMSubspace_evenFourConcat_ghg_add_one_one_zero {m : ℕ}
    {q g : (Fin (2 * m) → ZMod 2) → ZMod 2} {W₀ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hq : IsMSubspace q W₀) (hg : IsMSubspace g W₀) :
    IsMSubspace (evenFourConcat q g q (g + 1))
      (evenFourConcatZeroSubspace W₀ ⊔ Submodule.span (ZMod 2) {evenFourConcatVec 0 1 0}) :=
  isMSubspace_evenFourConcat_iff.mpr (Or.inr (Or.inr (Or.inl
    ⟨W₀, 0, hq, hg, hq, (isMSubspace_add_one_zmod2 g W₀).mpr hg,
      fun v _ ↦ by simp [translateMap_zero, firstDeriv_add_one_eq, add_self_zmod2], rfl⟩)))

private lemma finrank_evenFourConcatZeroSubspace_sup_one_zero {m : ℕ}
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    Module.finrank (ZMod 2)
        ↥(evenFourConcatZeroSubspace V ⊔ Submodule.span (ZMod 2) {evenFourConcatVec 0 1 0}) =
      Module.finrank (ZMod 2) V + 1 := by
  let g : Fin (2 * (m + 1)) → ZMod 2 := evenFourConcatVec 0 1 0
  have hg_not : g ∉ evenFourConcatZeroSubspace V := by
    rw [evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff]
    exact fun ⟨_, h10, _⟩ ↦ one_ne_zero h10
  have hg_ne : g ≠ 0 := fun h0 ↦ hg_not (h0 ▸ (evenFourConcatZeroSubspace V).zero_mem)
  have hinf : evenFourConcatZeroSubspace V ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      [simp; exact False.elim (hg_not (by simpa using hx.1))]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (evenFourConcatZeroSubspace V) (Submodule.span (ZMod 2) {g})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hg_ne,
    finrank_evenFourConcatZeroSubspace] at hsum

/-- For $m \ge 2$, any $(P_1)$ permutation $\pi$ of $\mathbb{F}_2^m$, $q(x, y) = x \cdot \pi(y)$,
and any linear automorphism $A \in \mathrm{GL}(\mathbb{F}_2^{2m})$ stabilizing some
$(m - 1)$-dimensional subspace $W_0 \le \mathbb{F}_2^m \times \{0_m\}$ while moving
$\mathbb{F}_2^m \times \{0_m\}$ itself, setting $g = q \circ A$ makes
$q \parallel g \parallel q \parallel (g + 1)$ a bent Boolean function on $\mathbb{F}_2^{2(m+1)}$
lying in $\mathcal{GMM}_{m+2}^\# \setminus \mathcal{M}^\#$. -/
theorem evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1 {m : ℕ} (hm : 2 ≤ m)
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hbij : Function.Bijective π) (hπ : HasPropP1 π)
    {A : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)}
    (hW₀ : ∃ W₀ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      W₀ ≤ canonicalEqualMSubspace m ∧ Module.finrank (ZMod 2) W₀ = m - 1 ∧
        W₀.map A.toLinearMap = W₀)
    (hA_ne : (canonicalEqualMSubspace m).map A.toLinearMap ≠ canonicalEqualMSubspace m) :
    let q := equalMMForm π 0
    let g := fun z : Fin (2 * m) → ZMod 2 ↦ q (A z)
    IsBentZMod2 (evenFourConcat q g q (g + 1)) ∧
      evenFourConcat q g q (g + 1) ∉ mmCompletedClass (m + 1) ∧
      evenFourConcat q g q (g + 1) ∈ gmmCompletedClass (m + 1) 1 := by
  intro q g
  have hq_bent : IsBentZMod2 q := (isBentZMod2_equalMMForm_iff π 0).mpr hbij
  have hg_ea : IsEAEquivalent q g := ⟨A, 0, 0, 0, fun z ↦ by simp [g]⟩
  have hg_bent : IsBentZMod2 g := hg_ea.isBentZMod2_iff.mp hq_bent
  have hg_msub : ∀ U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsMSubspace g U ↔ IsMSubspace q (U.map A.toLinearMap) := fun U ↦ by
    have hg_eq : g = fun z ↦ q (A z + 0) + dotProduct 0 z + 0 := by ext z; simp [g]
    rw [hg_eq, isMSubspace_comp_linearEquiv_add_iff]
  refine ⟨isBentZMod2_evenFourConcat_ghg_add_one hq_bent hg_bent, ?_, ?_⟩
  · intro hmem
    obtain ⟨U, hU_dim, hUq, hUg⟩ :=
      (evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff hq_bent hg_bent).mp hmem
    obtain rfl : U = canonicalEqualMSubspace m :=
      eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective hm hπ hbij 0 hU_dim hUq
    have hmap_dim :
        Module.finrank (ZMod 2) ((canonicalEqualMSubspace m).map A.toLinearMap) = m := by
      rw [LinearEquiv.finrank_map_eq, finrank_canonicalEqualMSubspace]
    exact hA_ne (eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective hm hπ hbij 0
      hmap_dim ((hg_msub _).mp hUg))
  · rcases hW₀ with ⟨W₀, hW₀_le, hW₀_dim, hW₀_map⟩
    have hqW₀ : IsMSubspace q W₀ :=
      (isMSubspace_canonicalEqualMSubspace_equalMMForm π 0).mono hW₀_le
    have hgW₀ : IsMSubspace g W₀ := (hg_msub W₀).mpr (hW₀_map.symm ▸ hqW₀)
    refine (carlet_mem_gmmCompletedClass_iff (by omega : 1 ≤ m + 1) _).mpr
      ⟨_, ?_, isMSubspace_evenFourConcat_ghg_add_one_one_zero hqW₀ hgW₀⟩
    rw [finrank_evenFourConcatZeroSubspace_sup_one_zero, hW₀_dim]; omega

/-- Coordinate transposition $\mathbb{F}_2$-linear automorphism swapping coordinates $i$ and $j$
of $\mathbb{F}_2^N$. -/
def swapCoordLinearEquiv {N : ℕ} (i j : Fin N) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun z k := z (Equiv.swap i j k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z k := z (Equiv.swap i j k)
  left_inv z := by ext k; simp
  right_inv z := by ext k; simp

lemma swapCoordLinearEquiv_def {N : ℕ} (i j : Fin N) (z : Fin N → ZMod 2) :
    swapCoordLinearEquiv i j z = fun k ↦ z (Equiv.swap i j k) := by rfl

@[simp, grind =] lemma swapCoordLinearEquiv_apply {N : ℕ} (i j : Fin N)
    (z : Fin N → ZMod 2) (k : Fin N) :
    swapCoordLinearEquiv i j z k = z (Equiv.swap i j k) := by rfl

@[simp] lemma swapCoordLinearEquiv_symm {N : ℕ} (i j : Fin N) :
    (swapCoordLinearEquiv i j).symm = swapCoordLinearEquiv i j := by rfl

/-- For $m \ge 2$ and any $(P_1)$ permutation $\pi$ of $\mathbb{F}_2^m$, setting
$q(x, y) = x \cdot \pi(y)$, $A = \mathrm{swap}(m - 1, m)$ on $\mathbb{F}_2^{2m}$, and repaired
$B = \mathrm{swap}(m - 1, 2m)$ on $\mathbb{F}_2^{2(m+1)}$ makes
$f' = (q \parallel (q \circ A) \parallel q \parallel (q \circ A + 1)) \circ B$ a bent Boolean
function in the strict class $\mathcal{GMM}_{m+2} \setminus \mathcal{M}^\#$. -/
theorem isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1
    {m : ℕ} (hm : 2 ≤ m) {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hbij : Function.Bijective π) (hπ : HasPropP1 π) :
    let q := equalMMForm π 0
    let A := swapCoordLinearEquiv (⟨m - 1, by omega⟩ : Fin (2 * m)) ⟨m, by omega⟩
    let g := fun w : Fin (2 * m) → ZMod 2 ↦ q (A w)
    let B := swapCoordLinearEquiv (⟨m - 1, by omega⟩ : Fin (2 * (m + 1))) ⟨2 * m, by omega⟩
    let f' := fun z : Fin (2 * (m + 1)) → ZMod 2 ↦ evenFourConcat q g q (g + 1) (B z)
    IsBentZMod2 f' ∧ f' ∈ gmmClass (m + 1) 1 ∧ f' ∉ mmCompletedClass (m + 1) := by
  intro q A g B f'
  let W₀ := canonicalEvenMSubspace m 1 (by omega : 1 ≤ m)
  have hW₀_le : W₀ ≤ canonicalEqualMSubspace m := fun z hz ↦ by
    rw [canonicalEqualMSubspace_def, mem_canonicalEvenMSubspace_iff_forall_ge]
    rw [mem_canonicalEvenMSubspace_iff_forall_ge] at hz; exact fun i hi ↦ hz i (by omega)
  have hAz_eq : ∀ z ∈ W₀, A z = z := by
    intro z hz; rw [mem_canonicalEvenMSubspace_iff_forall_ge] at hz
    ext k; simp only [A, swapCoordLinearEquiv_apply]
    by_cases hk1 : k = ⟨m - 1, by omega⟩
    · subst hk1; rw [Equiv.swap_apply_left, hz ⟨m, by omega⟩ (by dsimp; omega),
        hz ⟨m - 1, by omega⟩ (by simp)]
    · by_cases hk2 : k = ⟨m, by omega⟩
      · subst hk2; rw [Equiv.swap_apply_right, hz ⟨m - 1, by omega⟩ (by simp),
          hz ⟨m, by omega⟩ (by dsimp; omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  have hW₀_map : W₀.map A.toLinearMap = W₀ := by
    ext z; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hz ↦ ⟨z, hz, hAz_eq z hz⟩⟩; rintro ⟨w, hw, rfl⟩; rwa [hAz_eq w hw]
  have hA_ne : (canonicalEqualMSubspace m).map A.toLinearMap ≠ canonicalEqualMSubspace m := by
    intro heq; let e₀ : Fin (2 * m) → ZMod 2 := Pi.single ⟨m - 1, by omega⟩ 1
    have he₀_mem : e₀ ∈ canonicalEqualMSubspace m := by
      rw [canonicalEqualMSubspace_def, mem_canonicalEvenMSubspace_iff_forall_ge]
      exact fun i hi ↦ Pi.single_eq_of_ne
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) 1
    have hAe₀_mem : A e₀ ∈ canonicalEqualMSubspace m := heq ▸ Submodule.mem_map_of_mem he₀_mem
    rw [canonicalEqualMSubspace_def, mem_canonicalEvenMSubspace_iff_forall_ge] at hAe₀_mem
    have hval := hAe₀_mem ⟨m, by omega⟩ (by simp); simp [A, e₀] at hval
  rcases evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1 hm hbij hπ
    ⟨W₀, hW₀_le, finrank_canonicalEvenMSubspace m 1 (by omega), hW₀_map⟩ hA_ne with
    ⟨hF_bent, hF_not_mm, _⟩
  let F := evenFourConcat q g q (g + 1)
  have hEA : IsEAEquivalent F f' := ⟨B, 0, 0, 0, fun z ↦ by simp [f', F]⟩
  refine ⟨hEA.isBentZMod2_iff.mp hF_bent, ?_, fun ⟨h₀, hh₀, hEA₀⟩ ↦
    hF_not_mm ⟨h₀, hh₀, hEA₀.trans hEA.symm⟩⟩
  rw [mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace (by omega : 1 ≤ m + 1)]
  have hf'_eq : f' = fun z ↦ F (B z + 0) + dotProduct 0 z + 0 := by ext z; simp [f', F]
  rw [hf'_eq, isMSubspace_comp_linearEquiv_add_iff]
  have hqW₀ : IsMSubspace q W₀ :=
    (isMSubspace_canonicalEqualMSubspace_equalMMForm π 0).mono hW₀_le
  have hgW₀ : IsMSubspace g W₀ := by
    have hg_eq : g = fun z ↦ q (A z + 0) + dotProduct 0 z + 0 := by ext z; simp [g]
    rwa [hg_eq, isMSubspace_comp_linearEquiv_add_iff, hW₀_map]
  refine (isMSubspace_evenFourConcat_ghg_add_one_one_zero hqW₀ hgW₀).mono ?_
  intro z hz; rcases Submodule.mem_map.mp hz with ⟨u, hu, rfl⟩
  rw [mem_canonicalEvenMSubspace_iff_forall_ge] at hu
  let x : Fin (2 * m) → ZMod 2 := fun j ↦ B u ⟨j.1, by omega⟩
  let c : ZMod 2 := u ⟨m - 1, by omega⟩
  have hxW₀ : x ∈ W₀ := by
    rw [mem_canonicalEvenMSubspace_iff_forall_ge]; intro j hj; dsimp [x, B]
    rw [swapCoordLinearEquiv_apply]
    by_cases hj1 : (⟨j.1, by omega⟩ : Fin (2 * (m + 1))) = ⟨m - 1, by omega⟩
    · rw [hj1, Equiv.swap_apply_left]; exact hu ⟨2 * m, by omega⟩ (by dsimp; omega)
    · have hj2 : (⟨j.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * m, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; have hj_lt := j.2; dsimp at hv; omega
      have hj_ge : m ≤ j.1 := by have hv : j.1 ≠ m - 1 := fun hv ↦ hj1 (Fin.ext hv); omega
      rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hu ⟨j.1, by omega⟩ (by dsimp; omega)
  have hx_mem : evenFourConcatVec x 0 0 ∈
      evenFourConcatZeroSubspace W₀ ⊔ Submodule.span (ZMod 2) {evenFourConcatVec 0 1 0} :=
    Submodule.mem_sup_left
      (evenFourConcatVec_mem_evenFourConcatZeroSubspace_iff.mpr ⟨hxW₀, rfl, rfl⟩)
  have hc_mem : c • evenFourConcatVec (0 : Fin (2 * m) → ZMod 2) 1 0 ∈
      evenFourConcatZeroSubspace W₀ ⊔ Submodule.span (ZMod 2) {evenFourConcatVec 0 1 0} :=
    Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))
  have hBu_eq : B.toLinearMap u = evenFourConcatVec x 0 0 + c • evenFourConcatVec 0 1 0 := by
    have hsmul : c • evenFourConcatVec (0 : Fin (2 * m) → ZMod 2) 1 0 =
        evenFourConcatVec 0 c 0 := by
      rcases zmod2_eq_zero_or_one c with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp
    rw [hsmul, add_evenFourConcatVec, add_zero, zero_add]; ext k
    change B u k = fourConcatVec x c 0 (Fin.cast (by omega) k)
    by_cases hk_lt : k.1 < 2 * m
    · have hcast : Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) k =
          Fin.castAdd 2 ⟨k.1, hk_lt⟩ := by ext; rfl
      rw [hcast, fourConcatVec_castAdd]
    · by_cases hk_val2m : k.1 = 2 * m
      · have hk_2m : k = ⟨2 * m, by omega⟩ := Fin.ext hk_val2m
        have hcast : Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) ⟨2 * m, by omega⟩ =
            Fin.natAdd (2 * m) 0 := by ext; simp
        rw [hk_2m, hcast, fourConcatVec_natAdd_zero]; simp [B, c]
      · have hk_val : k.1 = 2 * m + 1 := by have hk_bound := k.2; omega
        have hk_eq : k = ⟨2 * m + 1, by omega⟩ := Fin.ext hk_val
        have hne1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hne2 : (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨2 * m, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hcast : Fin.cast (by omega : 2 * (m + 1) = 2 * m + 2) ⟨2 * m + 1, by omega⟩ =
            Fin.natAdd (2 * m) 1 := by ext; simp
        rw [hk_eq, hcast, fourConcatVec_natAdd_one]; dsimp [B]
        rw [swapCoordLinearEquiv_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hu ⟨2 * m + 1, by omega⟩ (by dsimp; omega)
  rw [hBu_eq]; exact Submodule.add_mem _ hx_mem hc_mem

/-! ### Sharpness Disproofs at $m = 1$ and for the Unrepaired Last-Coordinate Swap -/

/-- Disproof at $m = 1$ showing that $m \ge 2$ is indispensable in
`evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1`: on $\mathbb{F}_2^1$, $\pi = \mathrm{id}$
is bijective and satisfies $(P_1)$, $W_0 = \bot \le \mathbb{F}_2^1 \times \{0_1\}$ has dimension
$1 - 1 = 0$ and is stabilized by $A = \mathrm{swap}(0, 1)$ while $\mathbb{F}_2^1 \times \{0_1\}$
is not, yet $q \parallel (q \circ A) \parallel q \parallel (q \circ A + 1) \in \mathcal{M}^\#$ on
$\mathbb{F}_2^4$. -/
theorem erratum_thm48_m_eq_one_false :
    let π : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) := id
    let q := equalMMForm π 0
    let A := swapCoordLinearEquiv (0 : Fin (2 * 1)) 1
    let g := fun z : Fin (2 * 1) → ZMod 2 ↦ q (A z)
    Function.Bijective π ∧ HasPropP1 π ∧
      (∃ W₀ : Submodule (ZMod 2) (Fin (2 * 1) → ZMod 2),
        W₀ ≤ canonicalEqualMSubspace 1 ∧ Module.finrank (ZMod 2) W₀ = 1 - 1 ∧
          W₀.map A.toLinearMap = W₀) ∧
      (canonicalEqualMSubspace 1).map A.toLinearMap ≠ canonicalEqualMSubspace 1 ∧
      evenFourConcat q g q (g + 1) ∈ mmCompletedClass 2 := by
  intro π q A g
  have hp1 := hasPropP1_id_fin_one_and_exists_ne_canonicalEqualMSubspace
  have hA_ne : (canonicalEqualMSubspace 1).map A.toLinearMap ≠ canonicalEqualMSubspace 1 := by
    intro heq; let e₀ : Fin (2 * 1) → ZMod 2 := Pi.single 0 1
    have he₀ : e₀ ∈ canonicalEqualMSubspace 1 := by
      rw [canonicalEqualMSubspace_def, mem_canonicalEvenMSubspace_iff_forall_ge]
      intro i hi; fin_cases i <;> [exact absurd hi (by decide); simp [e₀]]
    have hAe₀ : A e₀ ∈ canonicalEqualMSubspace 1 := heq ▸ Submodule.mem_map_of_mem he₀
    rw [canonicalEqualMSubspace_def, mem_canonicalEvenMSubspace_iff_forall_ge] at hAe₀
    have hval := hAe₀ 1 (by decide); simp [A, e₀] at hval
  have hg_eq : g = q := by
    ext z; obtain ⟨⟨x, y⟩, rfl⟩ := (equalBlockEquiv 1).surjective z
    have hAz : A (equalBlockEquiv 1 (x, y)) = equalBlockEquiv 1 (y, x) := by
      ext i; fin_cases i <;> rfl
    dsimp [g, q, π]; rw [hAz, equalMMForm_equalBlockEquiv, equalMMForm_equalBlockEquiv]
    simp [dotProduct_comm]
  have hq_bent : IsBentZMod2 q := (isBentZMod2_equalMMForm_iff π 0).mpr Function.bijective_id
  have hmem : evenFourConcat q g q (g + 1) ∈ mmCompletedClass (1 + 1) := by
    rw [hg_eq]
    exact (evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff hq_bent hq_bent).mpr
      ⟨canonicalEqualMSubspace 1, finrank_canonicalEqualMSubspace 1,
        isMSubspace_canonicalEqualMSubspace_equalMMForm π 0,
        isMSubspace_canonicalEqualMSubspace_equalMMForm π 0⟩
  exact ⟨Function.bijective_id, hp1.2.1,
    ⟨⊥, bot_le, finrank_bot _ _, Submodule.map_bot _⟩, hA_ne, hmem⟩

/-- At $m = 3$, using any $(P_1)$ permutation $\pi$ of $\mathbb{F}_2^3$ (instantiated by Nyberg's
inversion permutation), $A = \mathrm{swap}(2, 3)$ on $\mathbb{F}_2^6$, and the unrepaired swap
$B_{\mathrm{lit}} = \mathrm{swap}(2, 7)$ on $\mathbb{F}_2^8$ exchanging index $m - 1 = 2$ with the
final coordinate $2m + 1 = 7$, the canonical subspace $\mathbb{F}_2^3 \times \{0_5\}$ is not an
$\mathcal{M}$-subspace of
$(q \parallel (q \circ A) \parallel q \parallel (q \circ A + 1)) \circ B_{\mathrm{lit}}$, which
therefore fails to belong to the strict class $\mathcal{GMM}_5$. -/
theorem erratum_sec43_literal_B_not_mem_gmmClass :
    ∃ π : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2),
      Function.Bijective π ∧ HasPropP1 π ∧
      let q := equalMMForm π 0
      let A := swapCoordLinearEquiv (2 : Fin (2 * 3)) 3
      let g := fun w : Fin (2 * 3) → ZMod 2 ↦ q (A w)
      let B_lit := swapCoordLinearEquiv (2 : Fin (2 * (3 + 1))) 7
      let f_lit := fun z : Fin (2 * (3 + 1)) → ZMod 2 ↦ evenFourConcat q g q (g + 1) (B_lit z)
      ¬ IsMSubspace f_lit (canonicalEvenMSubspace 4 1 (by decide)) ∧ f_lit ∉ gmmClass 4 1 := by
  obtain ⟨π, hbij, _, hπ⟩ := exists_bijective_hasPropP1 (by decide : 3 ≤ 3)
  refine ⟨π, hbij, hπ, ?_⟩; dsimp only
  set q := equalMMForm π 0; set A := swapCoordLinearEquiv (2 : Fin (2 * 3)) 3
  set g := fun w : Fin (2 * 3) → ZMod 2 ↦ q (A w)
  set B_lit := swapCoordLinearEquiv (2 : Fin (2 * (3 + 1))) 7
  set f_lit := fun z : Fin (2 * (3 + 1)) → ZMod 2 ↦ evenFourConcat q g q (g + 1) (B_lit z)
  have hnot_m : ¬ IsMSubspace f_lit (canonicalEvenMSubspace 4 1 (by decide)) := by
    intro hM; let u₂ : Fin (2 * (3 + 1)) → ZMod 2 := Pi.single 2 1
    have hu₂ : u₂ ∈ canonicalEvenMSubspace 4 1 (by decide) := by
      rw [mem_canonicalEvenMSubspace_iff_forall_ge]
      exact fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact absurd hi (by decide)) 1
    have hBu₂ : B_lit u₂ = evenFourConcatVec (m := 3) 0 0 1 := by ext k; fin_cases k <;> rfl
    have hcoord01 : ∀ (i : Fin 2) (y : Fin 3 → ZMod 2),
        firstDeriv (Pi.single 0 1) π y ⟨i.1, by omega⟩ = 0 := by
      intro i y; let uᵢ : Fin (2 * (3 + 1)) → ZMod 2 := Pi.single ⟨i.1, by omega⟩ 1
      have huᵢ : uᵢ ∈ canonicalEvenMSubspace 4 1 (by decide) := by
        rw [mem_canonicalEvenMSubspace_iff_forall_ge]
        exact fun k hk ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; dsimp at hk; omega) 1
      let eᵢ : Fin (2 * 3) → ZMod 2 := equalBlockEquiv 3 (Pi.single ⟨i.1, by omega⟩ 1, 0)
      have hBuᵢ : B_lit uᵢ = evenFourConcatVec (m := 3) eᵢ 0 0 := by
        ext k; fin_cases i <;> fin_cases k <;> rfl
      let w : Fin (2 * 3) → ZMod 2 := equalBlockEquiv 3 (Pi.single 2 (y 0 + 1), y)
      let z : Fin (2 * (3 + 1)) → ZMod 2 := B_lit (evenFourConcatVec (m := 3) w 0 0)
      have hBz : B_lit z = evenFourConcatVec (m := 3) w 0 0 := by dsimp [z, B_lit]; ext k; simp
      have hsd := isMSubspace_iff_apply.mp hM uᵢ huᵢ u₂ hu₂ z
      have hsd_eval : secondDeriv uᵢ u₂ f_lit z = firstDeriv eᵢ g w + firstDeriv eᵢ q w := by
        simp only [secondDeriv_apply, firstDeriv_apply, f_lit, map_add, hBz, hBuᵢ, hBu₂,
          add_evenFourConcatVec, add_zero, zero_add,
          evenFourConcat_evenFourConcatVec_zero_zero, evenFourConcat_evenFourConcatVec_zero_one]
        abel
      rw [hsd_eval] at hsd
      have hfq : firstDeriv eᵢ q w = π y ⟨i.1, by omega⟩ := by
        dsimp [eᵢ, w, q]
        rw [firstDeriv_apply, ← map_add, Prod.mk_add_mk, add_zero,
          equalMMForm_equalBlockEquiv, equalMMForm_equalBlockEquiv]
        simp only [Pi.zero_apply, add_zero, add_dotProduct, single_dotProduct, one_mul]
        calc ((y 0 + 1) * π y 2 + π y ⟨i.1, by omega⟩) + (y 0 + 1) * π y 2
            = π y ⟨i.1, by omega⟩ + ((y 0 + 1) * π y 2 + (y 0 + 1) * π y 2) := by abel
          _ = π y ⟨i.1, by omega⟩ := by rw [add_self_zmod2, add_zero]
      have hAw : A w = equalBlockEquiv 3 (Pi.single 2 (y 0), y + Pi.single 0 1) := by
        ext k; simp only [A, w, swapCoordLinearEquiv_apply, equalBlockEquiv_def,
          evenBlockEquiv_def, LinearEquiv.trans_apply, finCastLinearEquiv_apply,
          blockSplitEquiv_def]
        fin_cases k <;> simp [Fin.addCases, Equiv.swap_apply_def]
      have hAeᵢ : A eᵢ = eᵢ := by ext k; fin_cases i <;> fin_cases k <;> rfl
      have hfg : firstDeriv eᵢ g w = π (y + Pi.single 0 1) ⟨i.1, by omega⟩ := by
        dsimp [g, q]; rw [firstDeriv_apply, map_add, hAw, hAeᵢ]; dsimp [eᵢ]
        rw [← map_add, Prod.mk_add_mk, add_zero,
          equalMMForm_equalBlockEquiv, equalMMForm_equalBlockEquiv]
        simp only [Pi.zero_apply, add_zero, add_dotProduct, single_dotProduct, one_mul]
        calc (y 0 * π (y + Pi.single 0 1) 2 + π (y + Pi.single 0 1) ⟨i.1, by omega⟩) +
              y 0 * π (y + Pi.single 0 1) 2
            = π (y + Pi.single 0 1) ⟨i.1, by omega⟩ +
                (y 0 * π (y + Pi.single 0 1) 2 + y 0 * π (y + Pi.single 0 1) 2) := by abel
          _ = π (y + Pi.single 0 1) ⟨i.1, by omega⟩ := by rw [add_self_zmod2, add_zero]
      rw [hfg, hfq] at hsd; simpa [firstDeriv_apply] using hsd
    have hlin_struct : IsConstDerivDir π (Pi.single 0 1) := by
      refine ⟨Pi.single 2 1, fun y ↦ ?_⟩
      have hne0 : firstDeriv (Pi.single 0 1) π y ≠ 0 := fun hzero ↦ by
        have heq_y : y + Pi.single 0 1 = y :=
          hbij.1 (eq_of_add_eq_zero_zmod2 (by simpa [firstDeriv_apply] using hzero))
        have h10 := congrFun heq_y 0; simp at h10
      have h0 := hcoord01 0 y; have h1 := hcoord01 1 y
      have h2 : firstDeriv (Pi.single 0 1) π y 2 = 1 := by
        rcases zmod2_eq_zero_or_one (firstDeriv (Pi.single 0 1) π y 2) with hz2 | hz2
        · exfalso; apply hne0; ext j; fin_cases j <;> assumption
        · exact hz2
      ext j; fin_cases j <;> [simpa using h0; simpa using h1; simpa using h2]
    exact hasNoNonzeroLinearStructures_of_hasPropP1 (by decide : 2 ≤ 3) hπ
      (Pi.single 0 1) (fun h0 ↦ by have h10 := congrFun h0 0; simp at h10) hlin_struct
  exact ⟨hnot_m, fun hgmm ↦ hnot_m
    ((mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace (by decide : 1 ≤ 4) f_lit).mp hgmm)⟩

/-! ### Completed Maiorana–McFarland Functions with Slices Outside $\mathcal{M}^\#$ -/

/-- For every $m' \ge 4$ (even input dimension $2m' \ge 8$), there exists a bent Boolean function
$F \in \mathcal{M}^\#$ on $\mathbb{F}_2^{2(m'+1)}$ whose restriction
$x \mapsto F(x, 0, 0)$ to $\mathbb{F}_2^{2m'} \times \{(0, 0)\}$ is a bent function outside
$\mathcal{M}^\#$ on $\mathbb{F}_2^{2m'}$. -/
theorem exists_evenFourConcat_mem_mmCompletedClass_slice_not_mem {m' : ℕ} (hm' : 4 ≤ m') :
    ∃ F : (Fin (2 * (m' + 1)) → ZMod 2) → ZMod 2,
      F ∈ mmCompletedClass (m' + 1) ∧
      IsBentZMod2 (fun x : Fin (2 * m') → ZMod 2 ↦ F (evenFourConcatVec x 0 0)) ∧
      (fun x : Fin (2 * m') → ZMod 2 ↦ F (evenFourConcatVec x 0 0)) ∉ mmCompletedClass m' := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, m' = m + 1 := ⟨m' - 1, by omega⟩
  obtain ⟨π, hbij, _, hπ⟩ := exists_bijective_hasPropP1 (by omega : 3 ≤ m)
  rcases isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1
      (by omega : 2 ≤ m) hbij hπ with ⟨hf₁_bent, hf₁_gmm, hf₁_not_mm⟩
  obtain ⟨f₂, f₃, f₄, _, _, _, _, _, _, hF_mm⟩ :=
    exists_bent_evenFourConcat_mem_mmCompletedClass_of_gmmClass
      (by omega : 1 ≤ m + 1) hf₁_gmm hf₁_bent
  exact ⟨evenFourConcat _ f₂ f₃ f₄, hF_mm, by simpa using hf₁_bent, by simpa using hf₁_not_mm⟩

/-! ### Explicit $8$-Variable and $10$-Variable Same-Partition Construction -/

/-- Explicit cubic $4$-to-$1$ mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ whose fibers
partition $\mathbb{F}_2^5$ into $2$-dimensional affine subspaces and satisfy $(P_1^*)$. -/
def ex315Phi (y : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 0 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
      y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
      y 0 * y 3 * y 4 + y 1 * y 3 * y 4,
    y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 1 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 +
      y 0 * y 2 * y 4 + y 2 * y 3 * y 4,
    y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 +
      y 1 * y 2 * y 3 + y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
      y 1 * y 3 * y 4 + y 2 * y 3 * y 4]

lemma ex315Phi_def : ex315Phi = fun y : Fin 5 → ZMod 2 ↦
    ![y 0 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
        y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
        y 0 * y 3 * y 4 + y 1 * y 3 * y 4,
      y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 1 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 +
        y 0 * y 2 * y 4 + y 2 * y 3 * y 4,
      y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 +
        y 1 * y 2 * y 3 + y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
        y 1 * y 3 * y 4 + y 2 * y 3 * y 4] := by rfl

@[simp, grind =] lemma ex315Phi_apply (y : Fin 5 → ZMod 2) : ex315Phi y =
    ![y 0 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
        y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
        y 0 * y 3 * y 4 + y 1 * y 3 * y 4,
      y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 1 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 +
        y 0 * y 2 * y 4 + y 2 * y 3 * y 4,
      y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 +
        y 1 * y 2 * y 3 + y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
        y 1 * y 3 * y 4 + y 2 * y 3 * y 4] := by rfl

/-- Four explicit Boolean functions $h_0, h_1, h_2, h_3 : \mathbb{F}_2^5 \to \mathbb{F}_2$ summing
to zero with fiber weights $(1, 1, 1, 3)$ on every fiber of `ex315Phi`. -/
def ex315H : Fin 4 → (Fin 5 → ZMod 2) → ZMod 2
  | 0, y => 1 + y 0 + y 0 * y 2 + y 1 * y 2 + y 3 + y 0 * y 3 + y 0 * y 2 * y 3 +
      y 0 * y 1 * y 2 * y 3 + y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 0 * y 2 * y 4 +
      y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4
  | 1, y => y 0 * y 1 + y 1 * y 2 + y 0 * y 3 + y 2 * y 3 + y 4 + y 0 * y 4 + y 1 * y 4 +
      y 2 * y 4 + y 0 * y 2 * y 4 + y 1 * y 2 * y 4 + y 3 * y 4 + y 1 * y 3 * y 4 +
      y 0 * y 1 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4
  | 2, y => y 0 * y 1 * y 2 + y 0 * y 2 * y 3 + y 0 * y 1 * y 2 * y 3 + y 1 * y 4 +
      y 1 * y 2 * y 4 + y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4
  | 3, y => 1 + y 0 + y 0 * y 1 + y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 2 * y 3 + y 0 * y 4 +
      y 0 * y 1 * y 4 + y 3 * y 4 + y 0 * y 1 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4

@[simp, grind =] lemma ex315H_zero_apply (y : Fin 5 → ZMod 2) :
    ex315H 0 y = 1 + y 0 + y 0 * y 2 + y 1 * y 2 + y 3 + y 0 * y 3 + y 0 * y 2 * y 3 +
      y 0 * y 1 * y 2 * y 3 + y 4 + y 0 * y 1 * y 4 + y 2 * y 4 + y 0 * y 2 * y 4 +
      y 3 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 := by rfl
@[simp, grind =] lemma ex315H_one_apply (y : Fin 5 → ZMod 2) :
    ex315H 1 y = y 0 * y 1 + y 1 * y 2 + y 0 * y 3 + y 2 * y 3 + y 4 + y 0 * y 4 + y 1 * y 4 +
      y 2 * y 4 + y 0 * y 2 * y 4 + y 1 * y 2 * y 4 + y 3 * y 4 + y 1 * y 3 * y 4 +
      y 0 * y 1 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4 := by rfl
@[simp, grind =] lemma ex315H_two_apply (y : Fin 5 → ZMod 2) :
    ex315H 2 y = y 0 * y 1 * y 2 + y 0 * y 2 * y 3 + y 0 * y 1 * y 2 * y 3 + y 1 * y 4 +
      y 1 * y 2 * y 4 + y 3 * y 4 + y 2 * y 3 * y 4 + y 0 * y 2 * y 3 * y 4 := by rfl
@[simp, grind =] lemma ex315H_three_apply (y : Fin 5 → ZMod 2) :
    ex315H 3 y = 1 + y 0 + y 0 * y 1 + y 0 * y 2 + y 0 * y 1 * y 2 + y 3 + y 2 * y 3 + y 0 * y 4 +
      y 0 * y 1 * y 4 + y 3 * y 4 + y 0 * y 1 * y 3 * y 4 + y 1 * y 2 * y 3 * y 4 := by rfl

/-- The fibers of `ex315Phi` partition $\mathbb{F}_2^5$ into $2$-dimensional affine subspaces. -/
theorem isTwoFlatPartition_ex315Phi : IsTwoFlatPartition ex315Phi := by
  rw [isTwoFlatPartition_iff_card_four_and_sum_zero]
  have hdec : ∀ a : Fin 3 → ZMod 2,
      (Finset.univ.filter (fun y : Fin 5 → ZMod 2 ↦ ex315Phi y = a)).card = 4 ∧
        ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → ZMod 2 ↦ ex315Phi y = a), y = 0 := by decide
  simpa [fiberFinset_def] using hdec

private lemma ex315Phi_secondDeriv_basis_witness :
    ∀ v w : Fin 5 → ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w →
      secondDeriv v w ex315Phi 0 ≠ 0 ∨
        ∃ j : Fin 5, secondDeriv v w ex315Phi (Pi.single j 1) ≠ 0 := by decide

/-- `ex315Phi` satisfies property $(P_1^*)$ on $\mathbb{F}_2^5$. -/
theorem hasPropP1Star_ex315Phi : HasPropP1Star ex315Phi := by
  rw [hasPropP1Star_iff_forall_ne]; intro v w hv hw hvw hzero
  rcases ex315Phi_secondDeriv_basis_witness v w hv hw hvw with h0 | ⟨j, hj⟩
  · exact h0 (congrFun hzero 0)
  · exact hj (congrFun hzero (Pi.single j 1))

/-- For every nonzero $a_1 \in \mathbb{F}_2^3$ and nonzero $b_2 \in \mathbb{F}_2^5$, the first
directional derivative $D_{b_2} \phi$ of `ex315Phi` is not orthogonal to $a_1$ everywhere on
$\mathbb{F}_2^5$. -/
theorem forall_exists_dotProduct_firstDeriv_ex315Phi_ne_zero :
    ∀ a₁ : Fin 3 → ZMod 2, a₁ ≠ 0 → ∀ b₂ : Fin 5 → ZMod 2, b₂ ≠ 0 →
      ∃ y : Fin 5 → ZMod 2, dotProduct a₁ (firstDeriv b₂ ex315Phi y) ≠ 0 := by decide

/-- Exact fiber weights $(1, 1, 1, 3)$ of `ex315H` on every $2$-flat fiber of `ex315Phi`. -/
theorem fiberWeight_ex315H (a : Fin 3 → ZMod 2) :
    fiberWeight ex315Phi (ex315H 0) a = 1 ∧ fiberWeight ex315Phi (ex315H 1) a = 1 ∧
      fiberWeight ex315Phi (ex315H 2) a = 1 ∧ fiberWeight ex315Phi (ex315H 3) a = 3 := by
  have hdec : ∀ b : Fin 3 → ZMod 2,
      ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 0 y = 1)).card = 1 ∧
      ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 1 y = 1)).card = 1 ∧
      ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 2 y = 1)).card = 1 ∧
      ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter
        (fun y ↦ ex315H 3 y = 1)).card = 3 := by decide
  simpa [fiberWeight_def, fiberFinset_def] using hdec a

/-- Each of the four $8$-variable Boolean functions
$f_i(x, y) = x \cdot \phi(y) + h_i(y)$ defined from `ex315Phi` and `ex315H` is bent and lies
outside the completed Maiorana–McFarland class $\mathcal{M}^\#$ on $\mathbb{F}_2^8$. -/
theorem isBentZMod2_and_not_mem_mmCompletedClass_ex315 (i : Fin 4) :
    IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H i)) ∧
      almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H i) ∉ mmCompletedClass 4 := by
  have hbent : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H i)) := by
    rw [isBentZMod2_almostMMForm_iff]
    refine ⟨isTwoFlatPartition_ex315Phi, hasOddFiberWeights_iff.mpr fun a ↦ ?_⟩
    have hw := fiberWeight_ex315H a
    fin_cases i <;> dsimp <;>
      [rw [hw.1]; rw [hw.2.1]; rw [hw.2.2.1]; rw [hw.2.2.2]] <;> decide
  refine ⟨hbent, fun hmem ↦ ?_⟩
  obtain ⟨V, hVdim, hVM⟩ := (dillon_mem_mmCompletedClass_iff hbent).mp hmem
  rw [almostMMForm_def] at hVM
  have hle := finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm
    (by decide : 1 < 4) (by decide : 2 ≤ 4 + 1) hasPropP1Star_ex315Phi (ex315H i) hVM
  omega

private lemma sum_ex315H_eq_zero (y : Fin 5 → ZMod 2) : (∑ i : Fin 4, ex315H i y) = 0 := by
  revert y; decide

/-- The $10$-variable four-concatenation $F = f_0 \parallel f_1 \parallel f_2 \parallel f_3$ built
from `ex315Phi` and `ex315H` is bent and belongs to $\mathcal{M}^\#$ on $\mathbb{F}_2^{10}$, and
its complement $F + 1$ coincides with the concatenation built from $h_i + 1$ (realizing fiber
weights $(3, 3, 3, 1)$) and likewise belongs to $\mathcal{M}^\#$ on $\mathbb{F}_2^{10}$. -/
theorem isBentZMod2_and_mem_mmCompletedClass_evenFourConcat_ex315 :
    let f : Fin 4 → (Fin (2 * 4) → ZMod 2) → ZMod 2 :=
      fun i ↦ almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H i)
    let F := evenFourConcat (f 0) (f 1) (f 2) (f 3)
    IsBentZMod2 F ∧ F ∈ mmCompletedClass 5 ∧ IsBentZMod2 (F + 1) ∧ F + 1 ∈ mmCompletedClass 5 ∧
      F + 1 = evenFourConcat (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 0 + 1))
        (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 1 + 1))
        (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 2 + 1))
        (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 3 + 1)) ∧
      ∀ a : Fin 3 → ZMod 2,
        fiberWeight ex315Phi (ex315H 0 + 1) a = 3 ∧ fiberWeight ex315Phi (ex315H 1 + 1) a = 3 ∧
          fiberWeight ex315Phi (ex315H 2 + 1) a = 3 ∧
          fiberWeight ex315Phi (ex315H 3 + 1) a = 1 := by
  intro f F
  have hbent_f : ∀ i : Fin 4, IsBentZMod2 (f i) :=
    fun i ↦ (isBentZMod2_and_not_mem_mmCompletedClass_ex315 i).1
  have hF_bent : IsBentZMod2 F := by
    rw [isBentZMod2_evenFourConcat_almostMMForm_lex_iff (by decide : 1 ≤ 4) hbent_f]; intro a
    rcases isTwoFlatPartition_iff_card_four_and_sum_zero.mp isTwoFlatPartition_ex315Phi a with
      ⟨hcard, _⟩
    let e : Fin 4 ≃ fiberFinset ex315Phi a :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
    simp_rw [strictPairSum_eq_quadOddSelector zmod2LexLT (fiberFinset ex315Phi a) e]
    have hw := fiberWeight_ex315H a
    have hq0 := quadOddSelector_eq_of_hammingNorm_one
      ((hammingNorm_fiberMatrix_row ex315H a e 0).trans hw.1)
    have hq1 := quadOddSelector_eq_of_hammingNorm_one
      ((hammingNorm_fiberMatrix_row ex315H a e 1).trans hw.2.1)
    have hq2 := quadOddSelector_eq_of_hammingNorm_one
      ((hammingNorm_fiberMatrix_row ex315H a e 2).trans hw.2.2.1)
    have hq3 := quadOddSelector_eq_of_hammingNorm_three
      ((hammingNorm_fiberMatrix_row ex315H a e 3).trans hw.2.2.2)
    refine ⟨?_, Or.inl fun y _ ↦ sum_ex315H_eq_zero y⟩
    change (∑ i : Fin 4, quadOddSelector (fiberMatrix ex315H a e i)) = 1
    rw [Fin.sum_univ_four, hq0, hq1, hq2, hq3]; decide
  have hF_mm : F ∈ mmCompletedClass 5 :=
    evenFourConcat_almostMMForm_mem_mmCompletedClass_of_sum_eq_zero
      (by decide : 1 ≤ 4) hF_bent sum_ex315H_eq_zero
  have hF1_mm : F + 1 ∈ mmCompletedClass 5 := by
    obtain ⟨g₀, hg₀, hEA⟩ := hF_mm
    exact ⟨g₀, hg₀, hEA.trans ⟨LinearEquiv.refl _ _, 0, 0, 1, fun z ↦ by simp⟩⟩
  have hfi_add : ∀ (i : Fin 4) (x : Fin (2 * 4) → ZMod 2),
      almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H i + 1) x = f i x + 1 := fun i x ↦ by
    obtain ⟨⟨u, y⟩, rfl⟩ := (evenBlockEquiv 4 1 (by decide)).surjective x
    dsimp only [f]
    rw [almostMMForm_evenBlockEquiv, almostMMForm_evenBlockEquiv, Pi.add_apply, Pi.one_apply,
      add_assoc]
  have hF1_eq : F + 1 = evenFourConcat (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 0 + 1))
      (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 1 + 1))
      (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 2 + 1))
      (almostMMForm (by decide : 1 ≤ 4) ex315Phi (ex315H 3 + 1)) := by
    refine funext_iff.mpr (forall_evenFourConcat_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
      fun x ↦ ?_⟩) <;> simp [F, hfi_add]
  have hw_comp : ∀ a : Fin 3 → ZMod 2,
      fiberWeight ex315Phi (ex315H 0 + 1) a = 3 ∧ fiberWeight ex315Phi (ex315H 1 + 1) a = 3 ∧
        fiberWeight ex315Phi (ex315H 2 + 1) a = 3 ∧
        fiberWeight ex315Phi (ex315H 3 + 1) a = 1 := by
    have hdec : ∀ b : Fin 3 → ZMod 2,
        ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 0 y + 1 = 1)).card =
          3 ∧
        ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 1 y + 1 = 1)).card =
          3 ∧
        ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 2 y + 1 = 1)).card =
          3 ∧
        ((Finset.univ.filter (fun y ↦ ex315Phi y = b)).filter (fun y ↦ ex315H 3 y + 1 = 1)).card =
          1 := by decide
    exact fun a ↦ by simpa [fiberWeight_def, fiberFinset_def] using hdec a
  exact ⟨hF_bent, hF_mm, isBentZMod2_add_one hF_bent, hF1_mm, hF1_eq, hw_comp⟩

end Papers.arxiv_2508_14265
