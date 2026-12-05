module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emrah Korkmaz and Hayrullah Ayık,
   "Combinatorial results for zero-divisors regarding right zero elements of order-preserving
   transformations", arXiv:2507.04900, https://arxiv.org/abs/2507.04900. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04900.Defs
public import Papers.arxiv_2507_04900.IntervalOrderPreserving
public import Papers.arxiv_2507_04900.RestrictedRange
public import Papers.arxiv_2507_04900.ZeroDivisors

/-!
# Generating Sets and Ranks of Interior Left Zero-Divisor Subsemigroups $\mathsf{L}_k$

Minimal generating sets and exact semigroup ranks for the interior left zero-divisor subsemigroups
$\mathsf{L}_k = \mathsf{L}_2$ ($2 \le k \le n - 1$) of the monoid $\mathcal{O}_n$ of
order-preserving full transformations on $X_n = \{1, \ldots, n\}$ for $n \ge 3$: the $2$-element
minimal generating set $\{\gamma_1, \beta_2\}$ at $n = 3$, the $(2n - 4)$-element minimal
generating set $B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\}$ for
$n \ge 4$, and the rank formula $\mathrm{rank}(\mathsf{L}_k) = 2n - 4$ for all $n \ge 3$ and
$2 \le k \le n - 1$, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».leftZeroDivisorSecondThreeGenSet`,
  `Papers.«arxiv-2507.04900».isGeneratingSet_leftZeroDivisorSecondThreeGenSet`,
  `Papers.«arxiv-2507.04900».isMinimalGeneratingSet_leftZeroDivisorSecondThreeGenSet`,
  `Papers.«arxiv-2507.04900».semigroupRank_leftZeroDivisorSubsemigroup_second_three`: minimal
  generating set $\{\gamma_1, \beta_2\}$ and rank $2$ of $\mathsf{L}_2$ at $n = 3$.
- `Papers.«arxiv-2507.04900».leftZeroDivisorSecondGenAmbientSet`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSecondGenSet`,
  `Papers.«arxiv-2507.04900».ncard_leftZeroDivisorSecondGenSet`,
  `Papers.«arxiv-2507.04900».isGeneratingSet_leftZeroDivisorSecondGenSet`: Lemma 7 (`\label{l7}`),
  the $(2n - 4)$-element generating set $B$ of $\mathsf{L}_2$ for $n \ge 4$.
- `Papers.«arxiv-2507.04900».le_ncard_of_isGeneratingSet_leftZeroDivisorSecond`,
  `Papers.«arxiv-2507.04900».isMinimalGeneratingSet_leftZeroDivisorSecondGenSet`,
  `Papers.«arxiv-2507.04900».semigroupRank_leftZeroDivisorSubsemigroup_second`,
  `Papers.«arxiv-2507.04900».semigroupRank_leftZeroDivisorSubsemigroup_interior`: Theorem 8
  (`\label{t8}`), minimality of $B$ and $\mathrm{rank}(\mathsf{L}_k) = 2n - 4$ for all $n \ge 3$
  and $2 \le k \le n - 1$.

## Source correspondence

- Section 3 (`\label{sec3}`), $n = 3$ discussion (lines 273–280):
  `leftZeroDivisorSecondThreeGenSet`, `isGeneratingSet_leftZeroDivisorSecondThreeGenSet`,
  `isMinimalGeneratingSet_leftZeroDivisorSecondThreeGenSet`,
  `semigroupRank_leftZeroDivisorSubsemigroup_second_three`.
- Section 3, Lemma 7 (`\label{l7}`, lines 284–295):
  `leftZeroDivisorSecondGenAmbientSet`, `leftZeroDivisorSecondGenSet`,
  `ncard_leftZeroDivisorSecondGenSet`, `isGeneratingSet_leftZeroDivisorSecondGenSet`.
- Section 3, Theorem 8 (`\label{t8}`, lines 299–321):
  `le_ncard_of_isGeneratingSet_leftZeroDivisorSecond`,
  `isMinimalGeneratingSet_leftZeroDivisorSecondGenSet`,
  `semigroupRank_leftZeroDivisorSubsemigroup_second`,
  `semigroupRank_leftZeroDivisorSubsemigroup_interior`.
-/

public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Generator Multiplication Identities and Auxiliary Transformations $\zeta'_i$ -/

private lemma gammaTrans_one_mul_betaTrans_pred {n : ℕ} (_hn : 3 ≤ n) :
    gammaTrans (n := n) 1 le_rfl (by omega) * betaTrans (n := n) (n - 1) (by omega) le_rfl =
      betaTrans (n := n) 1 le_rfl (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, coe_betaTrans_apply, coe_gammaTrans_apply, coe_betaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma betaTrans_mul_gammaTrans_one {n : ℕ} (_hn : 3 ≤ n) (i : ℕ) (hi2 : 2 ≤ i)
    (hin : i ≤ n - 1) :
    betaTrans (n := n) i (by omega) hin * gammaTrans (n := n) 1 le_rfl (by omega) =
      gammaTrans (n := n) i (by omega) hin := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, coe_gammaTrans_apply, coe_betaTrans_apply, coe_gammaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma zetaTrans_pred_eq_xiTrans_two {n : ℕ} (_hn : 3 ≤ n) :
    zetaTrans (n := n) (n - 1) (by omega) le_rfl = xiTrans (n := n) 2 le_rfl (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [coe_zetaTrans_apply, coe_xiTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma betaTrans_one_mul_betaTrans_pred_mul_gammaTrans_one {n : ℕ} (_hn : 3 ≤ n) :
    betaTrans (n := n) 1 le_rfl (by omega) *
        betaTrans (n := n) (n - 1) (by omega) le_rfl *
        gammaTrans (n := n) 1 le_rfl (by omega) =
      xiTrans (n := n) 2 le_rfl (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, mul_apply_chain, coe_gammaTrans_apply, coe_betaTrans_apply,
    coe_betaTrans_apply, coe_xiTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Auxiliary transformation $\zeta'_i \in \mathsf{L}_1$ ($2 \le i \le n - 2$)
sending $1, 2 \mapsto 1$, $x \mapsto x - 1$ for $3 \le x \le i$, $i + 1 \mapsto i - 1$, and
$x \mapsto x - 1$ for $i + 2 \le x \le n$. -/
private def zetaPrimeTrans {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if hx2le : x.1 ≤ 2 then chainElem 1 le_rfl (by have := x.2.1; have := x.2.2; omega)
      else if hxi : x.1 ≤ i then
        chainElem (x.1 - 1) (by have := x.2.1; omega) (by have := x.2.2; omega)
      else if hxeq : x.1 = i + 1 then
        chainElem (i - 1) (by omega) (by omega)
      else chainElem (x.1 - 1) (by have := x.2.1; omega) (by have := x.2.2; omega))
    (by
      intro x y hxy; dsimp only
      have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> first | rfl | (rw [chainElem_le_chainElem]; omega))

private lemma coe_zetaPrimeTrans_apply {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2)
    (x : Chain n) :
    ((zetaPrimeTrans i hi2 hin2).1.unop x).1 =
      if x.1 ≤ 2 then 1
      else if x.1 ≤ i then x.1 - 1
      else if x.1 = i + 1 then i - 1
      else x.1 - 1 :=
  (congrArg Subtype.val (mkOrderPreserving_apply _ _ x)).trans (by split_ifs <;> rfl)

private lemma zetaPrimeTrans_mem_leftZeroDivisorSet_first {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    zetaPrimeTrans i hi2 hin2 ∈ leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_leftZeroDivisorSet_first_iff (by omega)]
  rintro ⟨x, hx⟩
  have hval := congrArg Subtype.val hx
  rw [coe_zetaPrimeTrans_apply, coe_lastElem] at hval
  have := x.2.2; split_ifs at hval <;> omega

private lemma zetaPrimeTrans_mul_betaTrans_pred {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (hi2 : 2 ≤ i)
    (hin2 : i ≤ n - 2) :
    zetaPrimeTrans i hi2 hin2 * betaTrans (n := n) (n - 1) (by omega) le_rfl =
      zetaTrans (n := n) i hi2 (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, coe_betaTrans_apply, coe_zetaPrimeTrans_apply, coe_zetaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma gammaTrans_mem_leftZeroDivisorSet_second {n : ℕ} (hn : 3 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    gammaTrans i hi1 hin ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)) := by
  rw [leftZeroDivisorSet_interior_eq_union hn (secondElem (by omega : 2 ≤ n))
    (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)]
  left; rw [mem_leftZeroDivisorSet_first_iff (by omega), imSet_gammaTrans]
  exact fun h ↦ h.2 rfl

private lemma betaTrans_mem_leftZeroDivisorSet_second {n : ℕ} (hn : 3 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    betaTrans i hi1 hin ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)) := by
  rw [leftZeroDivisorSet_interior_eq_union hn (secondElem (by omega : 2 ≤ n))
    (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)]
  right; rw [mem_leftZeroDivisorSet_last_iff (by omega), imSet_betaTrans]
  exact fun h ↦ h.2 rfl

/-! ### 2. Small Case $n = 3$: Minimal Generating Set and Rank of $\mathsf{L}_2$ -/

/-- The $2$-element generating set $\{\gamma_1, \beta_2\}$ of $\mathsf{L}_2$ for $n = 3$. -/
@[expose] def leftZeroDivisorSecondThreeGenSet :
    Set (leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3))) :=
  {α | α.1 = gammaTrans (n := 3) 1 le_rfl (by decide) ∨
    α.1 = betaTrans (n := 3) 2 (by decide) le_rfl}

lemma leftZeroDivisorSecondThreeGenSet_def :
    leftZeroDivisorSecondThreeGenSet =
      {α : leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3)) |
        α.1 = gammaTrans (n := 3) 1 le_rfl (by decide) ∨
          α.1 = betaTrans (n := 3) 2 (by decide) le_rfl} := rfl

@[simp, grind =] lemma mem_leftZeroDivisorSecondThreeGenSet_iff
    {α : leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3))} :
    α ∈ leftZeroDivisorSecondThreeGenSet ↔
      α.1 = gammaTrans (n := 3) 1 le_rfl (by decide) ∨
        α.1 = betaTrans (n := 3) 2 (by decide) le_rfl := Iff.rfl

private lemma ncard_leftZeroDivisorSecondThreeGenSet :
    leftZeroDivisorSecondThreeGenSet.ncard = 2 := by
  let g1 : leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3)) :=
    ⟨gammaTrans (n := 3) 1 le_rfl (by decide),
      gammaTrans_mem_leftZeroDivisorSet_second (by decide) 1 le_rfl (by decide)⟩
  let b2 : leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3)) :=
    ⟨betaTrans (n := 3) 2 (by decide) le_rfl,
      betaTrans_mem_leftZeroDivisorSet_second (by decide) 2 (by decide) le_rfl⟩
  have heq : leftZeroDivisorSecondThreeGenSet = {g1, b2} := by
    ext α; simp only [mem_leftZeroDivisorSecondThreeGenSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.ext_iff, g1, b2]
  have hne : g1 ≠ b2 := by
    intro h
    have hval : ((gammaTrans (n := 3) 1 le_rfl (by decide)).1.unop
        (firstElem (by decide : 1 ≤ 3))).1 =
        ((betaTrans (n := 3) 2 (by decide) le_rfl).1.unop
          (firstElem (by decide : 1 ≤ 3))).1 :=
      congrArg (fun z : leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3)) ↦
        (z.1.1.unop (firstElem (by decide : 1 ≤ 3))).1) h
    rw [coe_gammaTrans_apply, coe_betaTrans_apply, coe_firstElem] at hval
    split_ifs at hval <;> omega
  rw [heq, Set.ncard_pair hne]

/-- For $n = 3$, $\{\gamma_1, \beta_2\}$ is a generating set of $\mathsf{L}_2$. -/
theorem isGeneratingSet_leftZeroDivisorSecondThreeGenSet :
    IsGeneratingSet leftZeroDivisorSecondThreeGenSet := by
  let S3 := leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3))
  let g1 : S3 := ⟨gammaTrans (n := 3) 1 le_rfl (by decide),
    gammaTrans_mem_leftZeroDivisorSet_second (by decide) 1 le_rfl (by decide)⟩
  let b2 : S3 := ⟨betaTrans (n := 3) 2 (by decide) le_rfl,
    betaTrans_mem_leftZeroDivisorSet_second (by decide) 2 (by decide) le_rfl⟩
  have hg1 : g1 ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet :=
    Subsemigroup.subset_closure (Or.inl rfl)
  have hb2 : b2 ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet :=
    Subsemigroup.subset_closure (Or.inr rfl)
  have hb1 : (⟨betaTrans (n := 3) 1 le_rfl (by decide),
      betaTrans_mem_leftZeroDivisorSet_second (by decide) 1 le_rfl (by decide)⟩ : S3) ∈
      Subsemigroup.closure leftZeroDivisorSecondThreeGenSet := by
    have hprod : g1 * b2 = ⟨betaTrans (n := 3) 1 le_rfl (by decide),
        betaTrans_mem_leftZeroDivisorSet_second (by decide) 1 le_rfl (by decide)⟩ :=
      Subtype.ext (gammaTrans_one_mul_betaTrans_pred (by decide))
    rw [← hprod]; exact Subsemigroup.mul_mem _ hg1 hb2
  have hg2 : (⟨gammaTrans (n := 3) 2 (by decide) le_rfl,
      gammaTrans_mem_leftZeroDivisorSet_second (by decide) 2 (by decide) le_rfl⟩ : S3) ∈
      Subsemigroup.closure leftZeroDivisorSecondThreeGenSet := by
    have hprod : b2 * g1 = ⟨gammaTrans (n := 3) 2 (by decide) le_rfl,
        gammaTrans_mem_leftZeroDivisorSet_second (by decide) 2 (by decide) le_rfl⟩ :=
      Subtype.ext (betaTrans_mul_gammaTrans_one (by decide) 2 (by decide) le_rfl)
    rw [← hprod]; exact Subsemigroup.mul_mem _ hb2 hg1
  have hxi2_mem : xiTrans (n := 3) 2 le_rfl (by decide) ∈ S3 :=
    ePlusSet_subset_leftZeroDivisorSet (k := secondElem (by decide : 2 ≤ 3))
      (by rw [coe_secondElem]) ⟨2, le_rfl, le_rfl, rfl⟩
  have hxi2 : (⟨xiTrans (n := 3) 2 le_rfl (by decide), hxi2_mem⟩ : S3) ∈
      Subsemigroup.closure leftZeroDivisorSecondThreeGenSet := by
    have hprod : (g1 * b2) * b2 * g1 = ⟨xiTrans (n := 3) 2 le_rfl (by decide), hxi2_mem⟩ :=
      Subtype.ext ((congrArg (· * b2.1 * g1.1)
        (gammaTrans_one_mul_betaTrans_pred (by decide))).trans
          (betaTrans_one_mul_betaTrans_pred_mul_gammaTrans_one (by decide)))
    rw [← hprod]
    exact Subsemigroup.mul_mem _ (Subsemigroup.mul_mem _ (Subsemigroup.mul_mem _ hg1 hb2) hb2) hg1
  have hL1_gen : ∀ (w : leftZeroDivisorSubsemigroup (firstElem (by decide : 1 ≤ 3))),
      w ∈ leftZeroDivisorFirstGenSet (n := 3) (by decide) →
      ∃ hz : w.1 ∈ S3,
        (⟨w.1, hz⟩ : S3) ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet := by
    intro w hw
    rcases hw with hD | hE
    · rw [imageCardLayer_leftZeroDivisorSet_first_pred (by decide), Set.mem_ofPred_eq] at hD
      obtain ⟨i, hi1, hin, hi_eq⟩ := hD
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [hi_eq]
        exact ⟨gammaTrans_mem_leftZeroDivisorSet_second (by decide) 1 hi1 hin, hg1⟩
      · rw [hi_eq]
        exact ⟨gammaTrans_mem_leftZeroDivisorSet_second (by decide) 2 hi1 hin, hg2⟩
    · obtain ⟨i, hi2, hin, hi_eq⟩ := hE
      have hi2_eq : i = 2 := by omega
      subst hi2_eq
      have hmem : w.1 ∈ S3 := ePlusSet_subset_leftZeroDivisorSet
        (k := secondElem (by decide : 2 ≤ 3)) (by rw [coe_secondElem])
        ⟨2, hi2, hin, hi_eq⟩
      refine ⟨hmem, ?_⟩
      have heq : (⟨w.1, hmem⟩ : S3) = ⟨xiTrans (n := 3) 2 le_rfl (by decide), hxi2_mem⟩ :=
        Subtype.ext hi_eq
      rw [heq]; exact hxi2
  have hL1_map : ∀ (z : leftZeroDivisorSubsemigroup (firstElem (by decide : 1 ≤ 3))),
      z ∈ Subsemigroup.closure (leftZeroDivisorFirstGenSet (n := 3) (by decide)) →
      ∃ hz : z.1 ∈ S3,
        (⟨z.1, hz⟩ : S3) ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet :=
    fun z hz ↦ Subsemigroup.closure_induction hL1_gen
      (fun _ _ _ _ ⟨hx, hcx⟩ ⟨hy, hcy⟩ ↦ ⟨S3.mul_mem hx hy, Subsemigroup.mul_mem _ hcx hcy⟩) hz
  have hLn_gen : ∀ (w : leftZeroDivisorSubsemigroup (lastElem (by decide : 1 ≤ 3))),
      w ∈ leftZeroDivisorLastGenSet (n := 3) (by decide) →
      ∃ hz : w.1 ∈ S3,
        (⟨w.1, hz⟩ : S3) ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet := by
    intro w hw
    rcases hw with hD | hE
    · rw [imageCardLayer_leftZeroDivisorSet_last_pred (by decide), Set.mem_ofPred_eq] at hD
      obtain ⟨i, hi1, hin, hi_eq⟩ := hD
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [hi_eq]
        exact ⟨betaTrans_mem_leftZeroDivisorSet_second (by decide) 1 hi1 hin, hb1⟩
      · rw [hi_eq]
        exact ⟨betaTrans_mem_leftZeroDivisorSet_second (by decide) 2 hi1 hin, hb2⟩
    · obtain ⟨i, hi2, hin, hi_eq⟩ := hE
      have hi2_eq : i = 2 := by omega
      subst hi2_eq
      have hmem : w.1 ∈ S3 := eMinusSet_subset_leftZeroDivisorSet
        (k := secondElem (by decide : 2 ≤ 3)) (by rw [coe_secondElem])
        ⟨2, hi2, hin, hi_eq⟩
      refine ⟨hmem, ?_⟩
      have heq : (⟨w.1, hmem⟩ : S3) = ⟨xiTrans (n := 3) 2 le_rfl (by decide), hxi2_mem⟩ :=
        Subtype.ext (hi_eq.trans (zetaTrans_pred_eq_xiTrans_two (by decide)))
      rw [heq]; exact hxi2
  have hLn_map : ∀ (z : leftZeroDivisorSubsemigroup (lastElem (by decide : 1 ≤ 3))),
      z ∈ Subsemigroup.closure (leftZeroDivisorLastGenSet (n := 3) (by decide)) →
      ∃ hz : z.1 ∈ S3,
        (⟨z.1, hz⟩ : S3) ∈ Subsemigroup.closure leftZeroDivisorSecondThreeGenSet :=
    fun z hz ↦ Subsemigroup.closure_induction hLn_gen
      (fun _ _ _ _ ⟨hx, hcx⟩ ⟨hy, hcy⟩ ↦ ⟨S3.mul_mem hx hy, Subsemigroup.mul_mem _ hcx hcy⟩) hz
  rw [isGeneratingSet_iff_forall_mem]
  intro α
  have hmem := α.2
  rw [mem_leftZeroDivisorSubsemigroup_iff,
    leftZeroDivisorSet_interior_eq_union (by decide : 3 ≤ 3) (secondElem (by decide : 2 ≤ 3))
      (by rw [coe_secondElem]) (by rw [coe_secondElem])] at hmem
  rcases hmem with h1 | hn
  · exact (hL1_map ⟨α.1, h1⟩ ((isGeneratingSet_iff_forall_mem.mp
      (isMinimalGeneratingSet_leftZeroDivisorFirstGenSet (n := 3) (by decide)).1) ⟨α.1, h1⟩)).2
  · exact (hLn_map ⟨α.1, hn⟩ ((isGeneratingSet_iff_forall_mem.mp
      (isMinimalGeneratingSet_leftZeroDivisorLastGenSet (n := 3) (by decide)).1) ⟨α.1, hn⟩)).2

private lemma commutative_of_isGeneratingSet_ncard_le_one {S : Type*} [Semigroup S] [Finite S]
    {A : Set S} (hA : IsGeneratingSet A) (hcard : A.ncard ≤ 1) (x y : S) :
    x * y = y * x := by
  have hsub : A.Subsingleton := fun u hu v hv ↦ by
    by_contra hne
    have hpair : ({u, v} : Set S).ncard = 2 := Set.ncard_pair hne
    have hle := Set.ncard_le_ncard (Set.pair_subset hu hv) (Set.toFinite _)
    omega
  let C₁ : S → Subsemigroup S := fun u ↦
    { carrier := {v | u * v = v * u}
      mul_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
        change u * v₁ = v₁ * u at hv₁; change u * v₂ = v₂ * u at hv₂; change u * (v₁ * v₂) = _
        rw [← mul_assoc, hv₁, mul_assoc, hv₂, ← mul_assoc] }
  have hu_comm : ∀ u ∈ A, ∀ w : S, u * w = w * u := fun u hu w ↦
    (@Subsemigroup.closure_le _ _ A (C₁ u)).mpr
      (fun v hv ↦ by change u * v = v * u; rw [hsub hu hv])
      ((isGeneratingSet_iff_forall_mem.mp hA) w)
  let C₂ : S → Subsemigroup S := fun w ↦
    { carrier := {u | u * w = w * u}
      mul_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
        change u₁ * w = w * u₁ at hu₁; change u₂ * w = w * u₂ at hu₂; change (u₁ * u₂) * w = _
        rw [mul_assoc, hu₂, ← mul_assoc, hu₁, mul_assoc] }
  exact (@Subsemigroup.closure_le _ _ A (C₂ y)).mpr
    (fun u hu ↦ hu_comm u hu y)
    ((isGeneratingSet_iff_forall_mem.mp hA) x)

/-- For $n = 3$, the semigroup rank of $\mathsf{L}_2$ is $2$. -/
theorem semigroupRank_leftZeroDivisorSubsemigroup_second_three :
    semigroupRank (leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3))) = 2 := by
  let S3 := leftZeroDivisorSubsemigroup (secondElem (by decide : 2 ≤ 3))
  have : Finite (Chain 3) :=
    Finite.of_injective (fun x : Chain 3 ↦ (⟨x.1, Nat.lt_succ_of_le x.2.2⟩ : Fin 4))
      (fun a b h ↦ Subtype.ext (Fin.mk.inj h))
  have : Finite (OrderPreservingChain 3) :=
    @Finite.of_injective (OrderPreservingChain 3) (Chain 3 → Chain 3)
      (inferInstance : Finite (Chain 3 → Chain 3))
      (fun α ↦ α.1.unop) (fun _ _ h ↦ orderPreservingChain_ext fun x ↦ congrFun h x)
  have : Finite S3 := Subtype.finite
  let g1 : S3 := ⟨gammaTrans (n := 3) 1 le_rfl (by decide),
    gammaTrans_mem_leftZeroDivisorSet_second (by decide) 1 le_rfl (by decide)⟩
  let b2 : S3 := ⟨betaTrans (n := 3) 2 (by decide) le_rfl,
    betaTrans_mem_leftZeroDivisorSet_second (by decide) 2 (by decide) le_rfl⟩
  have : Nonempty S3 := ⟨g1⟩
  have hle2 : semigroupRank S3 ≤ 2 :=
    (semigroupRank_le_of_isGeneratingSet isGeneratingSet_leftZeroDivisorSecondThreeGenSet).trans_eq
      ncard_leftZeroDivisorSecondThreeGenSet
  have hpos : 0 < semigroupRank S3 := semigroupRank_pos S3
  have hne1 : semigroupRank S3 ≠ 1 := by
    intro hr1
    obtain ⟨A, hA_gen, hA_card⟩ := exists_isGeneratingSet_ncard_eq_semigroupRank S3
    have hcomm := commutative_of_isGeneratingSet_ncard_le_one hA_gen (by omega) g1 b2
    have hval : ((g1 * b2).1.1.unop (firstElem (by decide : 1 ≤ 3))).1 =
        ((b2 * g1).1.1.unop (firstElem (by decide : 1 ≤ 3))).1 :=
      congrArg (fun z : S3 ↦ (z.1.1.unop (firstElem (by decide : 1 ≤ 3))).1) hcomm
    change ((gammaTrans (n := 3) 1 le_rfl (by decide) *
        betaTrans (n := 3) 2 (by decide) le_rfl).1.unop (firstElem (by decide : 1 ≤ 3))).1 =
      ((betaTrans (n := 3) 2 (by decide) le_rfl *
        gammaTrans (n := 3) 1 le_rfl (by decide)).1.unop (firstElem (by decide : 1 ≤ 3))).1 at hval
    simp only [mul_apply_chain, coe_betaTrans_apply, coe_gammaTrans_apply, coe_firstElem] at hval
    norm_num at hval
  change semigroupRank S3 = 2
  omega

/-- For $n = 3$, $\{\gamma_1, \beta_2\}$ is a minimal generating set of $\mathsf{L}_2$. -/
theorem isMinimalGeneratingSet_leftZeroDivisorSecondThreeGenSet :
    IsMinimalGeneratingSet leftZeroDivisorSecondThreeGenSet := by
  rw [isMinimalGeneratingSet_iff]
  exact ⟨isGeneratingSet_leftZeroDivisorSecondThreeGenSet,
    ncard_leftZeroDivisorSecondThreeGenSet.trans
      semigroupRank_leftZeroDivisorSubsemigroup_second_three.symm⟩

/-! ### 3. Lemma 7 ($4 \le n$): $(2n - 4)$-Element Generating Set of $\mathsf{L}_2$ -/

/-- The ambient $(2n - 4)$-element generator family
$B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\} \subseteq \mathcal{O}_n$
for $4 \le n$. -/
@[expose] def leftZeroDivisorSecondGenAmbientSet {n : ℕ} (hn : 4 ≤ n) :
    Set (OrderPreservingChain n) :=
  {α | α = gammaTrans (n := n) 1 le_rfl (by omega) ∨
    (∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1), α = betaTrans (n := n) i (by omega) hin) ∨
    (∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = xiTrans (n := n) i (by omega) hin)}

lemma leftZeroDivisorSecondGenAmbientSet_def {n : ℕ} (hn : 4 ≤ n) :
    leftZeroDivisorSecondGenAmbientSet hn =
      {α | α = gammaTrans (n := n) 1 le_rfl (by omega) ∨
        (∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1), α = betaTrans (n := n) i (by omega) hin) ∨
        (∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = xiTrans (n := n) i (by omega) hin)} :=
  rfl

@[simp, grind =] lemma mem_leftZeroDivisorSecondGenAmbientSet_iff {n : ℕ} (hn : 4 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSecondGenAmbientSet hn ↔
      α = gammaTrans (n := n) 1 le_rfl (by omega) ∨
        (∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1), α = betaTrans (n := n) i (by omega) hin) ∨
        (∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = xiTrans (n := n) i (by omega) hin) :=
  Iff.rfl

private lemma leftZeroDivisorSecondGenAmbientSet_subset_leftZeroDivisorSet {n : ℕ} (hn : 4 ≤ n) :
    leftZeroDivisorSecondGenAmbientSet hn ⊆
      leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)) := by
  rintro α (rfl | ⟨i, hi2, hin, rfl⟩ | ⟨i, hi3, hin, rfl⟩)
  · exact gammaTrans_mem_leftZeroDivisorSet_second (by omega) 1 le_rfl (by omega)
  · exact betaTrans_mem_leftZeroDivisorSet_second (by omega) i (by omega) hin
  · exact ePlusSet_subset_leftZeroDivisorSet (k := secondElem (by omega : 2 ≤ n))
      (by rw [coe_secondElem]; omega) ⟨i, by omega, hin, rfl⟩

/-- The $(2n - 4)$-element generating set
$B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\}$ viewed in
`leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))` for $4 \le n$. -/
@[expose] def leftZeroDivisorSecondGenSet {n : ℕ} (hn : 4 ≤ n) :
    Set (leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))) :=
  {α | α.1 ∈ leftZeroDivisorSecondGenAmbientSet hn}

lemma leftZeroDivisorSecondGenSet_def {n : ℕ} (hn : 4 ≤ n) :
    leftZeroDivisorSecondGenSet hn = {α | α.1 ∈ leftZeroDivisorSecondGenAmbientSet hn} := rfl

@[simp, grind =] lemma mem_leftZeroDivisorSecondGenSet_iff {n : ℕ} (hn : 4 ≤ n)
    {α : leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))} :
    α ∈ leftZeroDivisorSecondGenSet hn ↔ α.1 ∈ leftZeroDivisorSecondGenAmbientSet hn := Iff.rfl

/-- For $4 \le n$, `leftZeroDivisorSecondGenSet hn` has cardinality $2n - 4$. -/
theorem ncard_leftZeroDivisorSecondGenSet {n : ℕ} (hn : 4 ≤ n) :
    (leftZeroDivisorSecondGenSet hn).ncard = 2 * n - 4 := by
  have him_val :
      (Subtype.val : leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n)) →
        OrderPreservingChain n) '' leftZeroDivisorSecondGenSet hn =
      leftZeroDivisorSecondGenAmbientSet hn := by
    ext α; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hα
      exact ⟨⟨α, leftZeroDivisorSecondGenAmbientSet_subset_leftZeroDivisorSet hn hα⟩, hα, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, him_val]
  let gSet : Set (OrderPreservingChain n) := {gammaTrans (n := n) 1 le_rfl (by omega)}
  let bSet : Set (OrderPreservingChain n) :=
    {α | ∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1), α = betaTrans (n := n) i (by omega) hin}
  let xSet : Set (OrderPreservingChain n) :=
    {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = xiTrans (n := n) i (by omega) hin}
  have hunion : leftZeroDivisorSecondGenAmbientSet hn = (gSet ∪ bSet) ∪ xSet := by
    ext α; simp only [mem_leftZeroDivisorSecondGenAmbientSet_iff, gSet, bSet, xSet,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_assoc]
  have hdisj_gb : Disjoint gSet bSet := Set.disjoint_left.mpr fun α h1 h2 ↦ by
    rw [Set.mem_singleton_iff] at h1
    obtain ⟨i, hi2, hin, h2'⟩ := h2
    have him := congrArg imSet (h1.symm.trans h2')
    rw [imSet_gammaTrans, imSet_betaTrans] at him
    have hmem : firstElem (by omega : 1 ≤ n) ∈
        (Set.univ : Set (Chain n)) \ {lastElem (by omega)} :=
      ⟨Set.mem_univ _, firstElem_ne_lastElem (by omega)⟩
    rw [him, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
    exact hmem.2 rfl
  have hdisj_gbx : Disjoint (gSet ∪ bSet) xSet := Set.disjoint_left.mpr fun α h12 h3 ↦ by
    obtain ⟨j, hj3, hjn, rfl⟩ := h3
    have hlast_not : lastElem (by omega : 1 ≤ n) ∉ imSet (xiTrans j (by omega) hjn) := by
      rw [imSet_xiTrans]; exact fun h ↦ h.2 rfl
    rcases h12 with h1 | ⟨i, hi2, hin, h2⟩
    · rw [Set.mem_singleton_iff] at h1
      have hcard := congrArg (fun β ↦ (imSet β).ncard) h1
      rw [imSet_xiTrans, imSet_gammaTrans] at hcard
      have hc1 : {y : Chain n | y.1 ≠ j - 1 ∧ y.1 ≠ n}.ncard = n - 2 := by
        have heq : {y : Chain n | y.1 ≠ j - 1 ∧ y.1 ≠ n} =
            (Set.univ : Set (Chain n)) \
              {chainElem (j - 1) (by omega) (by omega), lastElem (by omega)} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
            Set.mem_singleton_iff, Subtype.ext_iff, coe_chainElem, coe_lastElem, true_and, not_or]
        have hne_pair : chainElem (n := n) (j - 1) (by omega) (by omega) ≠
            lastElem (by omega) := by
          simp only [ne_eq, Subtype.ext_iff, coe_chainElem, coe_lastElem]; omega
        rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
          Set.ncard_pair hne_pair]
      have hc2 : ((Set.univ : Set (Chain n)) \ {lastElem (by omega)}).ncard = n - 1 := by
        rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain, Set.ncard_singleton]
      omega
    · have him := congrArg imSet h2
      rw [imSet_betaTrans] at him
      have hmem : lastElem (by omega : 1 ≤ n) ∈
          (Set.univ : Set (Chain n)) \ {firstElem (by omega)} :=
        ⟨Set.mem_univ _, (firstElem_ne_lastElem (by omega)).symm⟩
      rw [← him] at hmem
      exact hlast_not hmem
  have hb_card : bSet.ncard = n - 2 := by
    let fb : Fin (n - 2) → OrderPreservingChain n := fun k ↦
      betaTrans (n := n) (k.1 + 2) (by omega) (by omega)
    have hrange : Set.range fb = bSet := by
      ext α; simp only [Set.mem_range, bSet, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩; exact ⟨k.1 + 2, by omega, by omega, rfl⟩
      · rintro ⟨i, hi2, hin, rfl⟩
        exact ⟨⟨i - 2, by omega⟩, by dsimp only [fb]; congr 1; omega⟩
    have hinj : Function.Injective fb := fun k₁ k₂ heq ↦ by
      refine Fin.ext ?_; by_contra hne
      have hk₁ := k₁.2; have hk₂ := k₂.2
      have hcoll : ((fb k₁).1.unop (chainElem (max k₁.1 k₂.1 + 2) (by omega) (by omega))).1 =
          ((fb k₂).1.unop (chainElem (max k₁.1 k₂.1 + 2) (by omega) (by omega))).1 :=
        congrArg (fun β : OrderPreservingChain n ↦
          (β.1.unop (chainElem (max k₁.1 k₂.1 + 2) (by omega) (by omega))).1) heq
      dsimp only [fb] at hcoll
      rw [coe_betaTrans_apply, coe_betaTrans_apply, coe_chainElem] at hcoll
      split_ifs at hcoll <;> omega
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hx_card : xSet.ncard = n - 3 := by
    let fx : Fin (n - 3) → OrderPreservingChain n := fun k ↦
      xiTrans (n := n) (k.1 + 3) (by omega) (by omega)
    have hrange : Set.range fx = xSet := by
      ext α; simp only [Set.mem_range, xSet, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩; exact ⟨k.1 + 3, by omega, by omega, rfl⟩
      · rintro ⟨i, hi3, hin, rfl⟩
        exact ⟨⟨i - 3, by omega⟩, by dsimp only [fx]; congr 1; omega⟩
    have hinj : Function.Injective fx := fun k₁ k₂ heq ↦ by
      refine Fin.ext ?_; by_contra hne
      have hk₁ := k₁.2; have hk₂ := k₂.2
      have him := congrArg imSet heq
      dsimp only [fx] at him
      rw [imSet_xiTrans, imSet_xiTrans] at him
      have hmem : chainElem (k₁.1 + 2) (by omega) (by omega) ∈
          {y : Chain n | y.1 ≠ k₂.1 + 3 - 1 ∧ y.1 ≠ n} :=
        ⟨by simp only [coe_chainElem]; omega, by simp only [coe_chainElem]; omega⟩
      rw [← him, Set.mem_ofPred_eq, coe_chainElem] at hmem
      omega
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  rw [hunion, Set.ncard_union_eq hdisj_gbx (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj_gb (Set.toFinite _) (Set.toFinite _),
    Set.ncard_singleton, hb_card, hx_card]
  omega

/-- Lemma 7 (`\label{l7}`): For $4 \le n$,
$B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\}$ is a generating set of
$\mathsf{L}_2$. -/
theorem isGeneratingSet_leftZeroDivisorSecondGenSet {n : ℕ} (hn : 4 ≤ n) :
    IsGeneratingSet (leftZeroDivisorSecondGenSet hn) := by
  let C := Subsemigroup.closure (leftZeroDivisorSecondGenAmbientSet hn)
  have hg1 : gammaTrans (n := n) 1 le_rfl (by omega) ∈ C :=
    Subsemigroup.subset_closure (Or.inl rfl)
  have hb_mem : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1),
      betaTrans (n := n) i (by omega) hin ∈ C :=
    fun i hi2 hin ↦ Subsemigroup.subset_closure (Or.inr (Or.inl ⟨i, hi2, hin, rfl⟩))
  have hx_mem : ∀ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1),
      xiTrans (n := n) i (by omega) hin ∈ C :=
    fun i hi3 hin ↦ Subsemigroup.subset_closure (Or.inr (Or.inr ⟨i, hi3, hin, rfl⟩))
  have hb1 : betaTrans (n := n) 1 le_rfl (by omega) ∈ C := by
    rw [← gammaTrans_one_mul_betaTrans_pred (by omega)]
    exact Subsemigroup.mul_mem _ hg1 (hb_mem (n - 1) (by omega) le_rfl)
  have hg_all : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      gammaTrans (n := n) i hi1 hin ∈ C := by
    intro i hi1 hin
    rcases eq_or_lt_of_le hi1 with rfl | hgt
    · exact hg1
    · rw [← betaTrans_mul_gammaTrans_one (by omega) i (by omega) hin]
      exact Subsemigroup.mul_mem _ (hb_mem i (by omega) hin) hg1
  have hxi2 : xiTrans (n := n) 2 le_rfl (by omega) ∈ C := by
    rw [← betaTrans_one_mul_betaTrans_pred_mul_gammaTrans_one (by omega)]
    exact Subsemigroup.mul_mem _
      (Subsemigroup.mul_mem _ hb1 (hb_mem (n - 1) (by omega) le_rfl)) hg1
  have hx_all : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1),
      xiTrans (n := n) i hi2 hin ∈ C := by
    intro i hi2 hin
    rcases eq_or_lt_of_le hi2 with rfl | hgt
    · exact hxi2
    · exact hx_mem i (by omega) hin
  have hL1_gen : ∀ (w : leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n))),
      w ∈ leftZeroDivisorFirstGenSet (n := n) (by omega) → w.1 ∈ C := by
    intro w hw
    rcases hw with hD | ⟨i, hi2, hin, h_eq⟩
    · rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega), Set.mem_ofPred_eq] at hD
      obtain ⟨i, hi1, hin, h_eq⟩ := hD
      exact h_eq ▸ hg_all i hi1 hin
    · exact h_eq ▸ hx_all i hi2 hin
  have hL1_map : ∀ (z : leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n))),
      z ∈ Subsemigroup.closure (leftZeroDivisorFirstGenSet (n := n) (by omega)) →
      z.1 ∈ C := fun z hz ↦ Subsemigroup.closure_induction hL1_gen
    (fun _ _ _ _ ha hb ↦ Subsemigroup.mul_mem _ ha hb) hz
  have hL1_sub : leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ⊆ (C : Set _) := fun α hα ↦
    hL1_map ⟨α, hα⟩ ((isGeneratingSet_iff_forall_mem.mp
      (isMinimalGeneratingSet_leftZeroDivisorFirstGenSet (n := n) (by omega)).1) ⟨α, hα⟩)
  have hz_all : ∀ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n - 1),
      zetaTrans (n := n) i hi2 hin ∈ C := by
    intro i hi2 hin
    rcases lt_or_eq_of_le hin with hlt | rfl
    · rw [← zetaPrimeTrans_mul_betaTrans_pred hn i hi2 (by omega)]
      exact Subsemigroup.mul_mem _
        (hL1_sub (zetaPrimeTrans_mem_leftZeroDivisorSet_first hn i hi2 (by omega)))
        (hb_mem (n - 1) (by omega) le_rfl)
    · rw [zetaTrans_pred_eq_xiTrans_two (by omega)]
      exact hxi2
  have hLn_gen : ∀ (w : leftZeroDivisorSubsemigroup (lastElem (by omega : 1 ≤ n))),
      w ∈ leftZeroDivisorLastGenSet (n := n) (by omega) → w.1 ∈ C := by
    intro w hw
    rcases hw with hD | ⟨i, hi2, hin, h_eq⟩
    · rw [imageCardLayer_leftZeroDivisorSet_last_pred (by omega), Set.mem_ofPred_eq] at hD
      obtain ⟨i, hi1, hin, h_eq⟩ := hD
      rcases eq_or_lt_of_le hi1 with rfl | hgt
      · exact h_eq ▸ hb1
      · exact h_eq ▸ hb_mem i (by omega) hin
    · exact h_eq ▸ hz_all i hi2 hin
  have hLn_map : ∀ (z : leftZeroDivisorSubsemigroup (lastElem (by omega : 1 ≤ n))),
      z ∈ Subsemigroup.closure (leftZeroDivisorLastGenSet (n := n) (by omega)) →
      z.1 ∈ C := fun z hz ↦ Subsemigroup.closure_induction hLn_gen
    (fun _ _ _ _ ha hb ↦ Subsemigroup.mul_mem _ ha hb) hz
  have hLn_sub : leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ⊆ (C : Set _) := fun α hα ↦
    hLn_map ⟨α, hα⟩ ((isGeneratingSet_iff_forall_mem.mp
      (isMinimalGeneratingSet_leftZeroDivisorLastGenSet (n := n) (by omega)).1) ⟨α, hα⟩)
  have hliff : ∀ β ∈ C,
      ∃ hβ : β ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)),
        ⟨β, hβ⟩ ∈ Subsemigroup.closure (leftZeroDivisorSecondGenSet hn) :=
    fun β hβC ↦ Subsemigroup.closure_induction
      (fun w hw ↦ ⟨leftZeroDivisorSecondGenAmbientSet_subset_leftZeroDivisorSet hn hw,
        Subsemigroup.subset_closure hw⟩)
      (fun _ _ _ _ ⟨hx, ihx⟩ ⟨hy, ihy⟩ ↦
        ⟨(leftZeroDivisorSubsemigroup _).mul_mem hx hy, Subsemigroup.mul_mem _ ihx ihy⟩)
      hβC
  rw [isGeneratingSet_iff_forall_mem]
  intro α
  have hmem := α.2
  rw [mem_leftZeroDivisorSubsemigroup_iff,
    leftZeroDivisorSet_interior_eq_union (by omega : 3 ≤ n) (secondElem (by omega : 2 ≤ n))
      (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)] at hmem
  rcases hmem with h1 | hn'
  · exact (hliff α.1 (hL1_sub h1)).2
  · exact (hliff α.1 (hLn_sub hn')).2

/-! ### 4. Theorem 8 ($3 \le n$): Lower Bound, Minimality, and Exact Interior Rank $2n - 4$ -/

/-- The subset $U_i = \{\alpha \in \mathsf{L}_2 : \mathrm{Im}(\alpha) = X_n \setminus \{i, n\}\}$
($2 \le i \le n - 2$). -/
private def secondLeftMissSet {n : ℕ} (i : ℕ) : Set (OrderPreservingChain n) :=
  {α | imSet α = {y : Chain n | y.1 ≠ i ∧ y.1 ≠ n}}

/-- The subset
$V_i = \{\alpha \in \mathsf{L}_2 : \mathrm{Im}(\alpha) = X_n \setminus \{1, i + 1\}\}$
($2 \le i \le n - 2$). -/
private def secondRightMissSet {n : ℕ} (i : ℕ) : Set (OrderPreservingChain n) :=
  {α | imSet α = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ i + 1}}

private lemma ncard_imSet_eq_of_mem_secondLeftMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) {α : OrderPreservingChain n}
    (hα : α ∈ secondLeftMissSet i) : (imSet α).ncard = n - 2 := by
  have heq : imSet α = (Set.univ : Set (Chain n)) \
      {chainElem i (by omega) (by omega), lastElem (by omega)} := by
    rw [hα]; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.ext_iff, coe_chainElem, coe_lastElem, true_and, not_or]
  have hne : chainElem (n := n) i (by omega) (by omega) ≠ lastElem (by omega) := by
    simp only [ne_eq, Subtype.ext_iff, coe_chainElem, coe_lastElem]; omega
  rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
    Set.ncard_pair hne]

private lemma ncard_imSet_eq_of_mem_secondRightMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) {α : OrderPreservingChain n}
    (hα : α ∈ secondRightMissSet i) : (imSet α).ncard = n - 2 := by
  have heq : imSet α = (Set.univ : Set (Chain n)) \
      {firstElem (by omega), chainElem (i + 1) (by omega) (by omega)} := by
    rw [hα]; ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.ext_iff, coe_firstElem, coe_chainElem, true_and, not_or]
  have hne : firstElem (by omega : 1 ≤ n) ≠ chainElem (i + 1) (by omega) (by omega) := by
    simp only [ne_eq, Subtype.ext_iff, coe_firstElem, coe_chainElem]; omega
  rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
    Set.ncard_pair hne]

private lemma not_ordConnected_of_mem_secondLeftMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) {α : OrderPreservingChain n}
    (hα : α ∈ secondLeftMissSet i) : ¬ (imSet α).OrdConnected := by
  intro hord
  have h1 : firstElem (by omega : 1 ≤ n) ∈ imSet α := by
    rw [hα]; simp only [Set.mem_ofPred_eq, coe_firstElem]; omega
  have hnm1 : predLastElem (by omega : 2 ≤ n) ∈ imSet α := by
    rw [hα]; simp only [Set.mem_ofPred_eq, coe_predLastElem]; omega
  have hi_mem : chainElem i (by omega) (by omega) ∈ imSet α :=
    hord.out h1 hnm1 ⟨by change 1 ≤ i; omega, by change i ≤ n - 1; omega⟩
  rw [hα] at hi_mem
  simp only [Set.mem_ofPred_eq, coe_chainElem] at hi_mem
  omega

private lemma not_ordConnected_of_mem_secondRightMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) {α : OrderPreservingChain n}
    (hα : α ∈ secondRightMissSet i) : ¬ (imSet α).OrdConnected := by
  intro hord
  have h2 : secondElem (by omega : 2 ≤ n) ∈ imSet α := by
    rw [hα]; simp only [Set.mem_ofPred_eq, coe_secondElem]; omega
  have hn_mem : lastElem (by omega : 1 ≤ n) ∈ imSet α := by
    rw [hα]; simp only [Set.mem_ofPred_eq, coe_lastElem]; omega
  have hip1_mem : chainElem (i + 1) (by omega) (by omega) ∈ imSet α :=
    hord.out h2 hn_mem ⟨by change 2 ≤ i + 1; omega, by change i + 1 ≤ n; omega⟩
  rw [hα] at hip1_mem
  simp only [Set.mem_ofPred_eq, coe_chainElem] at hip1_mem
  omega

private lemma mul_betaTrans_pred_mem_secondRightMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (_hin2 : i ≤ n - 2) {α : OrderPreservingChain n}
    (hα : α ∈ secondLeftMissSet i) :
    α * betaTrans (n := n) (n - 1) (by omega) le_rfl ∈ secondRightMissSet i ∧
      α * betaTrans (n := n) (n - 1) (by omega) le_rfl *
        gammaTrans (n := n) 1 le_rfl (by omega) = α := by
  have hα_apply : ∀ x : Chain n, (α.1.unop x).1 ≠ i ∧ (α.1.unop x).1 ≠ n := by
    intro x
    have hm : α.1.unop x ∈ imSet α := apply_mem_imSet α x
    rw [hα] at hm; exact hm
  refine ⟨?_, orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
  · change imSet (α * betaTrans (n := n) (n - 1) (by omega) le_rfl) = _
    rw [imSet_mul, hα]
    ext y; simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hzi, hzn⟩, rfl⟩
      rw [coe_betaTrans_apply]; have := z.2.1; have := z.2.2; split_ifs <;> omega
    · rintro ⟨hy1, hyi1⟩
      have hy_ge2 : 2 ≤ y.1 := by have := y.2.1; omega
      refine ⟨chainElem (y.1 - 1) (by omega) (by have := y.2.2; omega),
        ⟨by rw [coe_chainElem]; omega, by rw [coe_chainElem]; have := y.2.2; omega⟩,
        Subtype.ext ?_⟩
      rw [coe_betaTrans_apply, coe_chainElem]; have := y.2.2; split_ifs <;> omega
  · rw [mul_apply_chain, mul_apply_chain, coe_gammaTrans_apply, coe_betaTrans_apply]
    have hxn := (hα_apply x).2
    have := (α.1.unop x).2.1; have := (α.1.unop x).2.2; split_ifs <;> omega

private lemma classify_leftZeroDivisorSet_second_ncard_sub_two {n : ℕ} (hn : 4 ≤ n)
    {α : OrderPreservingChain n}
    (hα : α ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)))
    (hcard : (imSet α).ncard = n - 2) :
    (imSet α).OrdConnected ∨
      (∃ (i : ℕ) (_hi2 : 2 ≤ i) (_hin2 : i ≤ n - 2), α ∈ secondLeftMissSet i) ∨
      (∃ (i : ℕ) (_hi2 : 2 ≤ i) (_hin2 : i ≤ n - 2), α ∈ secondRightMissSet i) := by
  rw [leftZeroDivisorSet_interior_eq_union (by omega : 3 ≤ n) (secondElem (by omega : 2 ≤ n))
    (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)] at hα
  rcases hα with h1 | hn'
  · rw [mem_leftZeroDivisorSet_first_iff (by omega)] at h1
    let S : Set (Chain n) := (Set.univ : Set (Chain n)) \ {lastElem (by omega)}
    have hsub : imSet α ⊆ S := fun y hy ↦
      ⟨Set.mem_univ y, fun heq ↦ h1 (Set.mem_singleton_iff.mp heq ▸ hy)⟩
    have hScard : S.ncard = n - 1 := by
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain, Set.ncard_singleton]
    have hdiff_card : (S \ imSet α).ncard = 1 := by
      rw [Set.ncard_sdiff hsub (Set.toFinite _), hScard, hcard]; omega
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdiff_card
    have hw_mem : w ∈ S \ imSet α := by rw [hw]; exact Set.mem_singleton w
    have hw_ne_n : w.1 ≠ n := fun h ↦
      hw_mem.1.2 (Set.mem_singleton_iff.mpr (Subtype.ext (h.trans (coe_lastElem _).symm)))
    have him_eq : imSet α = {y : Chain n | y.1 ≠ w.1 ∧ y.1 ≠ n} := by
      ext y; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hy ↦ ⟨fun hyw ↦ hw_mem.2 (Subtype.ext hyw ▸ hy),
        fun hyn ↦ h1 (Subtype.ext (hyn.trans (coe_lastElem _).symm) ▸ hy)⟩,
        fun ⟨hyw, hyn⟩ ↦ ?_⟩
      by_contra hnot
      have hy_diff : y ∈ S \ imSet α :=
        ⟨⟨Set.mem_univ y, fun heq ↦ hyn ((congrArg Subtype.val
          (Set.mem_singleton_iff.mp heq)).trans (coe_lastElem _))⟩, hnot⟩
      rw [hw, Set.mem_singleton_iff] at hy_diff
      exact hyw (congrArg Subtype.val hy_diff)
    have hw1 := w.2.1; have hwn := w.2.2
    by_cases hw_eq1 : w.1 = 1
    · left
      have hIcc : imSet α = Set.Icc (secondElem (by omega : 2 ≤ n))
          (predLastElem (by omega : 2 ≤ n)) := by
        rw [him_eq]; ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        change y.1 ≠ w.1 ∧ y.1 ≠ n ↔
          (secondElem (by omega : 2 ≤ n)).1 ≤ y.1 ∧ y.1 ≤ (predLastElem (by omega : 2 ≤ n)).1
        rw [coe_secondElem, coe_predLastElem]
        have := y.2.1; have := y.2.2; omega
      rw [hIcc]; exact Set.ordConnected_Icc
    · by_cases hw_eqn1 : w.1 = n - 1
      · left
        have hIcc : imSet α = Set.Icc (firstElem (by omega : 1 ≤ n))
            (chainElem (n - 2) (by omega) (by omega)) := by
          rw [him_eq]; ext y
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          change y.1 ≠ w.1 ∧ y.1 ≠ n ↔
            (firstElem (by omega : 1 ≤ n)).1 ≤ y.1 ∧
              y.1 ≤ (chainElem (n - 2) (by omega) (by omega)).1
          rw [coe_firstElem, coe_chainElem]
          have := y.2.1; have := y.2.2; omega
        rw [hIcc]; exact Set.ordConnected_Icc
      · right; left; exact ⟨w.1, by omega, by omega, him_eq⟩
  · rw [mem_leftZeroDivisorSet_last_iff (by omega)] at hn'
    let S : Set (Chain n) := (Set.univ : Set (Chain n)) \ {firstElem (by omega)}
    have hsub : imSet α ⊆ S := fun y hy ↦
      ⟨Set.mem_univ y, fun heq ↦ hn' (Set.mem_singleton_iff.mp heq ▸ hy)⟩
    have hScard : S.ncard = n - 1 := by
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain, Set.ncard_singleton]
    have hdiff_card : (S \ imSet α).ncard = 1 := by
      rw [Set.ncard_sdiff hsub (Set.toFinite _), hScard, hcard]; omega
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdiff_card
    have hw_mem : w ∈ S \ imSet α := by rw [hw]; exact Set.mem_singleton w
    have hw_ne_1 : w.1 ≠ 1 := fun h ↦
      hw_mem.1.2 (Set.mem_singleton_iff.mpr (Subtype.ext (h.trans (coe_firstElem _).symm)))
    have him_eq : imSet α = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ w.1} := by
      ext y; simp only [Set.mem_ofPred_eq]
      refine ⟨fun hy ↦ ⟨fun hy1 ↦ hn' (Subtype.ext (hy1.trans (coe_firstElem _).symm) ▸ hy),
        fun hyw ↦ hw_mem.2 (Subtype.ext hyw ▸ hy)⟩, fun ⟨hy1, hyw⟩ ↦ ?_⟩
      by_contra hnot
      have hy_diff : y ∈ S \ imSet α :=
        ⟨⟨Set.mem_univ y, fun heq ↦ hy1 ((congrArg Subtype.val
          (Set.mem_singleton_iff.mp heq)).trans (coe_firstElem _))⟩, hnot⟩
      rw [hw, Set.mem_singleton_iff] at hy_diff
      exact hyw (congrArg Subtype.val hy_diff)
    have hw1 := w.2.1; have hwn := w.2.2
    by_cases hw_eq2 : w.1 = 2
    · left
      have hIcc : imSet α = Set.Icc (chainElem 3 (by omega) (by omega))
          (lastElem (by omega : 1 ≤ n)) := by
        rw [him_eq]; ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        change y.1 ≠ 1 ∧ y.1 ≠ w.1 ↔
          (chainElem 3 (by omega) (by omega)).1 ≤ y.1 ∧ y.1 ≤ (lastElem (by omega : 1 ≤ n)).1
        rw [coe_chainElem, coe_lastElem]
        have := y.2.1; have := y.2.2; omega
      rw [hIcc]; exact Set.ordConnected_Icc
    · by_cases hw_eqn : w.1 = n
      · left
        have hIcc : imSet α = Set.Icc (secondElem (by omega : 2 ≤ n))
            (predLastElem (by omega : 2 ≤ n)) := by
          rw [him_eq]; ext y
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          change y.1 ≠ 1 ∧ y.1 ≠ w.1 ↔
            (secondElem (by omega : 2 ≤ n)).1 ≤ y.1 ∧ y.1 ≤ (predLastElem (by omega : 2 ≤ n)).1
          rw [coe_secondElem, coe_predLastElem]
          have := y.2.1; have := y.2.2; omega
        rw [hIcc]; exact Set.ordConnected_Icc
      · right; right
        refine ⟨w.1 - 1, by omega, by omega, ?_⟩
        change imSet α = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ w.1 - 1 + 1}
        rw [him_eq]; ext y; simp only [Set.mem_ofPred_eq]; omega

/-- The witness transformation $\alpha \in V_i$ ($2 \le i \le n - 2$) sending $1 \mapsto 2, \dots,
i - 1 \mapsto i$, $i \mapsto i + 2, \dots, n - 2 \mapsto n$, and $n - 1, n \mapsto n$. -/
private def secondRightMissWitness {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if hx1 : x.1 ≤ i - 1 then chainElem (x.1 + 1) (by omega) (by omega)
      else if hx2 : x.1 ≤ n - 2 then chainElem (x.1 + 2) (by omega) (by omega)
      else lastElem (by omega))
    (by
      intro x y hxy; dsimp only
      have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> first
        | rfl
        | omega
        | (rw [chainElem_le_chainElem]; omega)
        | exact le_lastElem (by omega) _)

private lemma coe_secondRightMissWitness_apply {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (hi2 : 2 ≤ i)
    (hin2 : i ≤ n - 2) (x : Chain n) :
    ((secondRightMissWitness hn i hi2 hin2).1.unop x).1 =
      if x.1 ≤ i - 1 then x.1 + 1 else if x.1 ≤ n - 2 then x.1 + 2 else n :=
  (congrArg Subtype.val (mkOrderPreserving_apply _ _ x)).trans (by split_ifs <;> rfl)

private lemma secondRightMissWitness_mem_secondRightMissSet {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    secondRightMissWitness hn i hi2 hin2 ∈ secondRightMissSet i := by
  ext y; rw [mem_imSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨hy1, hyi1⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val hx
    rw [coe_secondRightMissWitness_apply] at hval
    have := x.2.1; have := x.2.2; split_ifs at hval <;> omega
  · have := y.2.1; have := y.2.2
    by_cases hyle : y.1 ≤ i
    · refine ⟨chainElem (y.1 - 1) (by omega) (by omega), Subtype.ext ?_⟩
      rw [coe_secondRightMissWitness_apply, coe_chainElem]; split_ifs <;> omega
    · refine ⟨chainElem (y.1 - 2) (by omega) (by omega), Subtype.ext ?_⟩
      rw [coe_secondRightMissWitness_apply, coe_chainElem]; split_ifs <;> omega

private lemma secondRightMissWitness_mem_leftZeroDivisorSet_second {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    secondRightMissWitness hn i hi2 hin2 ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)) := by
  rw [leftZeroDivisorSet_interior_eq_union (by omega : 3 ≤ n) (secondElem (by omega : 2 ≤ n))
    (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)]
  right; rw [mem_leftZeroDivisorSet_last_iff (by omega),
    secondRightMissWitness_mem_secondRightMissSet hn i hi2 hin2]
  exact fun h ↦ h.1 rfl

private lemma eq_of_mul_intervalOrderPreserving_of_eq_witness {n : ℕ} (hn : 4 ≤ n) (i : ℕ)
    (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) {β γ : OrderPreservingChain n}
    (hγ : γ ∈ intervalOrderPreservingSubsemigroup n)
    (hmul : β * γ = secondRightMissWitness hn i hi2 hin2)
    (hno1 : firstElem (by omega : 1 ≤ n) ∉ imSet β) :
    β = secondRightMissWitness hn i hi2 hin2 := by
  have h2_im : secondElem (by omega : 2 ≤ n) ∈ imSet γ := by
    refine ⟨β.1.unop (firstElem (by omega)), Subtype.ext ?_⟩
    have heval := congrArg (fun δ : OrderPreservingChain n ↦
      (δ.1.unop (firstElem (by omega))).1) hmul
    rw [mul_apply_chain, coe_secondRightMissWitness_apply, coe_firstElem] at heval
    rw [coe_secondElem]; split_ifs at heval <;> omega
  have hn_im : lastElem (by omega : 1 ≤ n) ∈ imSet γ := by
    refine ⟨β.1.unop (lastElem (by omega)), Subtype.ext ?_⟩
    have heval := congrArg (fun δ : OrderPreservingChain n ↦
      (δ.1.unop (lastElem (by omega))).1) hmul
    rw [mul_apply_chain, coe_secondRightMissWitness_apply, coe_lastElem] at heval
    rw [coe_lastElem]; split_ifs at heval <;> omega
  have hge2_im : ∀ y : Chain n, 2 ≤ y.1 → y ∈ imSet γ := fun y hy2 ↦
    (mem_intervalOrderPreservingSubsemigroup_iff.mp hγ).out h2_im hn_im
      ⟨by change 2 ≤ y.1; exact hy2, le_lastElem (by omega) y⟩
  have hβ1_ge2 : 2 ≤ (β.1.unop (firstElem (by omega))).1 := by
    by_contra hlt
    have heq1 : β.1.unop (firstElem (by omega)) = firstElem (by omega) :=
      Subtype.ext (by have := (β.1.unop (firstElem (by omega))).2.1; rw [coe_firstElem]; omega)
    exact hno1 (heq1 ▸ apply_mem_imSet β _)
  have hγ2_eq : (γ.1.unop (secondElem (by omega))).1 = 2 := by
    have hle1 : 2 ≤ (γ.1.unop (secondElem (by omega))).1 := by
      by_contra hlt
      have hγ2_1 : (γ.1.unop (secondElem (by omega))).1 = 1 := by
        have := (γ.1.unop (secondElem (by omega))).2.1; omega
      have hsub : {y : Chain n | 2 ≤ y.1} ⊆
          (γ.1.unop : Chain n → Chain n) '' {x : Chain n | 3 ≤ x.1} := by
        intro y hy
        obtain ⟨x, hx⟩ := mem_imSet_iff.mp (hge2_im y hy)
        refine ⟨x, ?_, hx⟩
        simp only [Set.mem_ofPred_eq]
        by_contra hle2
        have hx_le : x ≤ secondElem (by omega : 2 ≤ n) := by change x.1 ≤ 2; omega
        have hm := apply_mono γ hx_le
        rw [hx] at hm
        have hy_le : y.1 ≤ (γ.1.unop (secondElem (by omega))).1 := hm
        have hy1 : 2 ≤ y.1 := hy
        omega
      have hc1 : {y : Chain n | 2 ≤ y.1}.ncard = n - 1 := by
        have heq : {y : Chain n | 2 ≤ y.1} =
            (Set.univ : Set (Chain n)) \ {firstElem (by omega)} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, Subtype.ext_iff, coe_firstElem, true_and]
          have := y.2.1; omega
        rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
          Set.ncard_singleton]
      have hc2 : {x : Chain n | 3 ≤ x.1}.ncard = n - 2 := by
        have heq : {x : Chain n | 3 ≤ x.1} =
            (Set.univ : Set (Chain n)) \ {firstElem (by omega), secondElem (by omega)} := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
            Set.mem_singleton_iff, Subtype.ext_iff, coe_firstElem, coe_secondElem, true_and, not_or]
          have := y.2.1; omega
        have hne12 : firstElem (by omega : 1 ≤ n) ≠ secondElem (by omega) :=
          (firstElem_lt_secondElem (by omega)).ne
        rw [heq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
          Set.ncard_pair hne12]
      have hcard_le := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
      omega
    have hle2 : (γ.1.unop (secondElem (by omega))).1 ≤
        (γ.1.unop (β.1.unop (firstElem (by omega)))).1 :=
      apply_mono γ (show secondElem (by omega) ≤ β.1.unop (firstElem (by omega)) by
        change 2 ≤ (β.1.unop (firstElem (by omega))).1; exact hβ1_ge2)
    have heval := congrArg (fun δ : OrderPreservingChain n ↦
      (δ.1.unop (firstElem (by omega))).1) hmul
    rw [mul_apply_chain, coe_secondRightMissWitness_apply, coe_firstElem] at heval
    split_ifs at heval <;> omega
  let g : Fin (n - 1) → Fin (n - 1) := fun j ↦
    ⟨(γ.1.unop (chainElem (j.1 + 2) (by omega) (by omega))).1 - 2, by
      have := (γ.1.unop (chainElem (j.1 + 2) (by omega) (by omega))).2.2; omega⟩
  have hg_surj : Function.Surjective g := by
    intro m
    have hm := m.2
    obtain ⟨x, hx⟩ := mem_imSet_iff.mp
      (hge2_im (chainElem (m.1 + 2) (by omega) (by omega)) (by rw [coe_chainElem]; omega))
    have hxval : (γ.1.unop x).1 = m.1 + 2 := (congrArg Subtype.val hx).trans (coe_chainElem _ _ _)
    by_cases hx1 : x.1 = 1
    · have hle : (γ.1.unop x).1 ≤ (γ.1.unop (secondElem (by omega))).1 :=
        apply_mono γ (show x ≤ secondElem (by omega) by change x.1 ≤ 2; omega)
      refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
      simp only [g]
      have hc2 : chainElem (n := n) (0 + 2) (by omega) (by omega) = secondElem (by omega) :=
        Subtype.ext rfl
      rw [hc2, hγ2_eq]; omega
    · have hx_gt1 : 1 ≤ x.1 := x.2.1
      have hx_len : x.1 ≤ n := x.2.2
      refine ⟨⟨x.1 - 2, by omega⟩, Fin.ext ?_⟩
      simp only [g]
      have hxeq : chainElem (n := n) (x.1 - 2 + 2) (by omega) (by omega) = x :=
        Subtype.ext (by rw [coe_chainElem]; omega)
      rw [hxeq, hxval]; omega
  have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
  have hg_smono : StrictMono g := by
    intro a b hab
    refine lt_of_le_of_ne ?_ (fun heq ↦ hab.ne (hg_inj heq))
    change (γ.1.unop (chainElem (a.1 + 2) (by omega) (by omega))).1 - 2 ≤
      (γ.1.unop (chainElem (b.1 + 2) (by omega) (by omega))).1 - 2
    have hmono := apply_mono γ (show chainElem (a.1 + 2) (by omega) (by omega) ≤
      chainElem (b.1 + 2) (by omega) (by omega) by rw [chainElem_le_chainElem]; omega)
    change (γ.1.unop _).1 ≤ (γ.1.unop _).1 at hmono
    omega
  have hg_id : ∀ j : Fin (n - 1), (g j).1 = j.1 := by
    intro j
    have hlow : j.1 ≤ (g j).1 := hg_smono.id_le j
    have hhigh : ∀ (d : ℕ) (k : Fin (n - 1)), n - 2 - k.1 = d → (g k).1 ≤ k.1 := by
      intro d; induction d with
      | zero => intro k hk; have := (g k).2; have := k.2; omega
      | succ d ih =>
        intro k hk
        have hk_lt : k.1 + 1 < n - 1 := by have := k.2; omega
        have hnext := ih ⟨k.1 + 1, hk_lt⟩ (by dsimp; omega)
        have hlt := hg_smono (show k < ⟨k.1 + 1, hk_lt⟩ by exact Nat.lt_succ_self k.1)
        change (g k).1 < (g ⟨k.1 + 1, hk_lt⟩).1 at hlt
        dsimp at hnext; omega
    exact le_antisymm (hhigh (n - 2 - j.1) j rfl) hlow
  have hγ_fix : ∀ y : Chain n, 2 ≤ y.1 → γ.1.unop y = y := by
    intro y hy2
    have hy1 := y.2.1; have hyn := y.2.2
    let j : Fin (n - 1) := ⟨y.1 - 2, by omega⟩
    have hj := hg_id j
    simp only [g, j] at hj
    have hyeq : chainElem (n := n) (y.1 - 2 + 2) (by omega) (by omega) = y :=
      Subtype.ext (by rw [coe_chainElem]; omega)
    rw [hyeq] at hj
    have h2le : 2 ≤ (γ.1.unop y).1 := by
      have hm := apply_mono γ (show secondElem (by omega) ≤ y by
        change 2 ≤ y.1; exact hy2)
      change (γ.1.unop (secondElem (by omega))).1 ≤ (γ.1.unop y).1 at hm
      omega
    exact Subtype.ext (by omega)
  rw [← hmul]
  refine orderPreservingChain_ext fun x ↦ ?_
  rw [mul_apply_chain]
  have hβx_ge2 : 2 ≤ (β.1.unop x).1 := by
    by_contra hlt
    have heq1 : β.1.unop x = firstElem (by omega) :=
      Subtype.ext (by have := (β.1.unop x).2.1; rw [coe_firstElem]; omega)
    exact hno1 (heq1 ▸ apply_mem_imSet β x)
  exact (hγ_fix (β.1.unop x) hβx_ge2).symm

private lemma exists_rightmost_not_io {n : ℕ} (k : Chain n)
    (a : leftZeroDivisorSubsemigroup k) (l : List (leftZeroDivisorSubsemigroup k))
    (hnot : (l.foldl (· * ·) a).1 ∉ intervalOrderPreservingSubsemigroup n) :
    ∃ s ∈ a :: l, ∃ (β γ : OrderPreservingChain n),
      s.1 ∉ intervalOrderPreservingSubsemigroup n ∧
      imSet β ⊆ imSet s.1 ∧
      γ ∈ intervalOrderPreservingSubsemigroup n ∧
      (l.foldl (· * ·) a).1 = β * γ := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨a, List.mem_cons_self, a.1, 1, hnot, Set.Subset.rfl,
      one_mem_intervalOrderPreservingSubsemigroup n, (mul_one a.1).symm⟩
  | append_singleton l' b ih =>
    have hfold : ((l' ++ [b]).foldl (· * ·) a).1 = (l'.foldl (· * ·) a).1 * b.1 := by
      rw [List.foldl_append]; rfl
    by_cases hb : b.1 ∈ intervalOrderPreservingSubsemigroup n
    · have hl' : (l'.foldl (· * ·) a).1 ∉ intervalOrderPreservingSubsemigroup n := fun hmem ↦
        hnot (hfold ▸ (intervalOrderPreservingSubsemigroup n).mul_mem hmem hb)
      obtain ⟨s, hs, β, γ₀, hs_not, hβ_sub, hγ₀, hprod⟩ := ih hl'
      refine ⟨s, ?_, β, γ₀ * b.1, hs_not, hβ_sub,
        (intervalOrderPreservingSubsemigroup n).mul_mem hγ₀ hb, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hsl'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hsl')
      · rw [hfold, hprod, mul_assoc]
    · refine ⟨b, List.mem_cons_of_mem a (List.mem_append_right _ List.mem_cons_self),
        ((l' ++ [b]).foldl (· * ·) a).1, 1, hb, ?_,
        one_mem_intervalOrderPreservingSubsemigroup n, (mul_one _).symm⟩
      rw [hfold]; exact imSet_mul_subset_right _ _

private lemma ncard_imSet_foldl_le_left {n : ℕ} (k : Chain n)
    (l : List (leftZeroDivisorSubsemigroup k)) (u : leftZeroDivisorSubsemigroup k) :
    (imSet (l.foldl (· * ·) u).1).ncard ≤ (imSet u.1).ncard := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    exact (ih (u * hd)).trans (ncard_imSet_mul_le_left u.1 hd.1)

private lemma ncard_imSet_foldl_le_of_mem {n : ℕ} (k : Chain n)
    (l : List (leftZeroDivisorSubsemigroup k)) (u : leftZeroDivisorSubsemigroup k)
    {z : leftZeroDivisorSubsemigroup k} (hz : z ∈ u :: l) :
    (imSet (l.foldl (· * ·) u).1).ncard ≤ (imSet z.1).ncard := by
  induction l generalizing u with
  | nil =>
    rcases List.mem_cons.mp hz with rfl | hnil
    · exact le_rfl
    · exact False.elim (List.not_mem_nil hnil)
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact (ncard_imSet_foldl_le_left k tl (z * hd)).trans (ncard_imSet_mul_le_left z.1 hd.1)
    · rcases List.mem_cons.mp hmem with rfl | htl
      · exact (ncard_imSet_foldl_le_left k tl (u * z)).trans (ncard_imSet_mul_le_right u.1 z.1)
      · exact ih (u * hd) (List.mem_cons_of_mem (u * hd) htl)

private lemma ne_one_of_mem_leftZeroDivisorSet {n : ℕ} (k : Chain n)
    {α : OrderPreservingChain n} (hα : α ∈ leftZeroDivisorSet k) : α ≠ 1 := by
  intro h1
  rw [h1, mem_leftZeroDivisorSet_iff] at hα
  obtain ⟨δ, hδ, hmul1⟩ := hα
  rw [one_mul] at hmul1
  exact hδ hmul1

private lemma ordConnected_imSet_of_mem_second_of_ncard_pred {n : ℕ} (hn : 4 ≤ n)
    {α : OrderPreservingChain n}
    (hα : α ∈ leftZeroDivisorSet (secondElem (by omega : 2 ≤ n)))
    (hcard : (imSet α).ncard = n - 1) : (imSet α).OrdConnected := by
  rw [leftZeroDivisorSet_interior_eq_union (by omega : 3 ≤ n) (secondElem (by omega : 2 ≤ n))
    (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)] at hα
  rcases hα with h1 | hn'
  · rw [mem_leftZeroDivisorSet_first_iff (by omega)] at h1
    have him : imSet α = (Set.univ : Set (Chain n)) \ {lastElem (by omega)} := by
      refine Set.eq_of_subset_of_ncard_le
        (fun y hy ↦ ⟨Set.mem_univ y, fun heq ↦ h1 (Set.mem_singleton_iff.mp heq ▸ hy)⟩)
        ?_ (Set.toFinite _)
      rw [hcard, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
        Set.ncard_singleton]
    have hIcc : imSet α = Set.Icc (firstElem (by omega : 1 ≤ n))
        (predLastElem (by omega : 2 ≤ n)) := by
      rw [him]; ext y
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_Icc,
        Subtype.ext_iff, true_and]
      change y.1 ≠ (lastElem (by omega : 1 ≤ n)).1 ↔
        (firstElem (by omega : 1 ≤ n)).1 ≤ y.1 ∧ y.1 ≤ (predLastElem (by omega : 2 ≤ n)).1
      rw [coe_firstElem, coe_predLastElem, coe_lastElem]
      have := y.2.1; have := y.2.2; omega
    rw [hIcc]; exact Set.ordConnected_Icc
  · rw [mem_leftZeroDivisorSet_last_iff (by omega)] at hn'
    have him : imSet α = (Set.univ : Set (Chain n)) \ {firstElem (by omega)} := by
      refine Set.eq_of_subset_of_ncard_le
        (fun y hy ↦ ⟨Set.mem_univ y, fun heq ↦ hn' (Set.mem_singleton_iff.mp heq ▸ hy)⟩)
        ?_ (Set.toFinite _)
      rw [hcard, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
        Set.ncard_singleton]
    have hIcc : imSet α = Set.Icc (secondElem (by omega : 2 ≤ n))
        (lastElem (by omega : 1 ≤ n)) := by
      rw [him]; ext y
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_Icc,
        Subtype.ext_iff, true_and]
      change y.1 ≠ (firstElem (by omega : 1 ≤ n)).1 ↔
        (secondElem (by omega : 2 ≤ n)).1 ≤ y.1 ∧ y.1 ≤ (lastElem (by omega : 1 ≤ n)).1
      rw [coe_secondElem, coe_firstElem, coe_lastElem]
      have := y.2.1; have := y.2.2; omega
    rw [hIcc]; exact Set.ordConnected_Icc

private lemma exists_mem_secondRightMissSet_of_disjoint_left {n : ℕ} (hn : 4 ≤ n)
    {A : Set (leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n)))}
    (hA : IsGeneratingSet A)
    (hdisj : ∀ (j : ℕ) (_hj2 : 2 ≤ j) (_hjn2 : j ≤ n - 2),
      ∀ a ∈ A, a.1 ∉ secondLeftMissSet j)
    (i : ℕ) (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    ∃ a ∈ A, a.1 ∈ secondRightMissSet i := by
  let S2 := leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))
  let α : S2 := ⟨secondRightMissWitness hn i hi2 hin2,
    secondRightMissWitness_mem_leftZeroDivisorSet_second hn i hi2 hin2⟩
  have hmem := (isGeneratingSet_iff_forall_mem.mp hA) α
  obtain ⟨a, l, haA, hlA, hfold⟩ := mem_closure_iff_exists_list.mp hmem
  have hα_not_io : α.1 ∉ intervalOrderPreservingSubsemigroup n := by
    rw [mem_intervalOrderPreservingSubsemigroup_iff]
    exact not_ordConnected_of_mem_secondRightMissSet hn i hi2 hin2
      (secondRightMissWitness_mem_secondRightMissSet hn i hi2 hin2)
  have hfold_not_io : (l.foldl (· * ·) a).1 ∉ intervalOrderPreservingSubsemigroup n := by
    rw [hfold]; exact hα_not_io
  obtain ⟨s, hs_mem, β, γ, hs_not_io, hβ_sub, hγ_io, hprod⟩ :=
    exists_rightmost_not_io (secondElem (by omega : 2 ≤ n)) a l hfold_not_io
  have hsA : s ∈ A := by
    rcases List.mem_cons.mp hs_mem with rfl | hsl
    · exact haA
    · exact hlA s hsl
  have hα_eq : secondRightMissWitness hn i hi2 hin2 = β * γ :=
    (congrArg Subtype.val hfold).symm.trans hprod
  have hcard_α : (imSet (secondRightMissWitness hn i hi2 hin2)).ncard = n - 2 :=
    ncard_imSet_eq_of_mem_secondRightMissSet hn i hi2 hin2
      (secondRightMissWitness_mem_secondRightMissSet hn i hi2 hin2)
  have hcard_le1 : n - 2 ≤ (imSet β).ncard := by
    rw [← hcard_α, hα_eq]; exact ncard_imSet_mul_le_left β γ
  have hcard_le2 : (imSet β).ncard ≤ (imSet s.1).ncard :=
    Set.ncard_le_ncard hβ_sub (Set.toFinite _)
  have hs_ne1 : s.1 ≠ 1 := ne_one_of_mem_leftZeroDivisorSet _ s.2
  have hcard_lt_n : (imSet s.1).ncard < n := by
    have hle := ncard_imSet_le s.1
    have hne : (imSet s.1).ncard ≠ n := fun h ↦ hs_ne1 (ncard_imSet_eq_iff_eq_one.mp h)
    omega
  have hcard_ne_pred : (imSet s.1).ncard ≠ n - 1 := fun hc ↦
    hs_not_io (mem_intervalOrderPreservingSubsemigroup_iff.mpr
      (ordConnected_imSet_of_mem_second_of_ncard_pred hn s.2 hc))
  have hle_s : n - 2 ≤ (imSet s.1).ncard := hcard_le1.trans hcard_le2
  have hs_card : (imSet s.1).ncard = n - 2 := by have := hn; omega
  rcases classify_leftZeroDivisorSet_second_ncard_sub_two hn s.2 hs_card with
    hord | ⟨j, hj2, hjn2, hU⟩ | ⟨j, hj2, hjn2, hV⟩
  · exact False.elim (hs_not_io (mem_intervalOrderPreservingSubsemigroup_iff.mpr hord))
  · exact False.elim (hdisj j hj2 hjn2 s hsA hU)
  · have hno1_s : firstElem (by omega : 1 ≤ n) ∉ imSet s.1 := by
      rw [hV]; exact fun h ↦ h.1 rfl
    have hno1_β : firstElem (by omega : 1 ≤ n) ∉ imSet β := fun h ↦ hno1_s (hβ_sub h)
    have hβ_eq : β = secondRightMissWitness hn i hi2 hin2 :=
      eq_of_mul_intervalOrderPreserving_of_eq_witness hn i hi2 hin2 hγ_io hα_eq.symm hno1_β
    have hcard_le3 :
        (imSet s.1).ncard ≤ (imSet (secondRightMissWitness hn i hi2 hin2)).ncard := by
      rw [hs_card, hcard_α]
    have him_eq : imSet s.1 = imSet (secondRightMissWitness hn i hi2 hin2) :=
      (Set.eq_of_subset_of_ncard_le (hβ_eq ▸ hβ_sub) hcard_le3 (Set.toFinite _)).symm
    refine ⟨s, hsA, ?_⟩
    change imSet s.1 = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ i + 1}
    rw [him_eq]
    exact secondRightMissWitness_mem_secondRightMissSet hn i hi2 hin2

private lemma exists_mem_missSet_of_isGeneratingSet {n : ℕ} (hn : 4 ≤ n)
    {A : Set (leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n)))}
    (hA : IsGeneratingSet A) (i : ℕ) (hi2 : 2 ≤ i) (hin2 : i ≤ n - 2) :
    ∃ a ∈ A, a.1 ∈ secondLeftMissSet i ∨ a.1 ∈ secondRightMissSet i := by
  let S2 := leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))
  let U : Set (OrderPreservingChain n) :=
    {α | ∃ (j : ℕ) (hj2 : 2 ≤ j) (hjn2 : j ≤ n - 2), α ∈ secondLeftMissSet j}
  let A' : Set S2 :=
    {x | (x ∈ A ∧ x.1 ∉ U) ∨
      ∃ u ∈ A, ∃ (j : ℕ) (hj2 : 2 ≤ j) (hjn2 : j ≤ n - 2),
        u.1 ∈ secondLeftMissSet j ∧ x.1 = u.1 * betaTrans (n := n) (n - 1) (by omega) le_rfl}
  have hA'_gen : IsGeneratingSet A' := by
    rw [isGeneratingSet_iff_forall_mem]
    have hγ1_mem : (⟨gammaTrans (n := n) 1 le_rfl (by omega),
        gammaTrans_mem_leftZeroDivisorSet_second (by omega) 1 le_rfl (by omega)⟩ : S2) ∈
        Subsemigroup.closure A' := by
      have hmem := (isGeneratingSet_iff_forall_mem.mp hA)
        ⟨gammaTrans (n := n) 1 le_rfl (by omega),
          gammaTrans_mem_leftZeroDivisorSet_second (by omega) 1 le_rfl (by omega)⟩
      obtain ⟨a₀, l₀, ha₀, hl₀, hfold₀⟩ := mem_closure_iff_exists_list.mp hmem
      have hcard_γ1 : (imSet (gammaTrans (n := n) 1 le_rfl (by omega))).ncard = n - 1 := by
        rw [imSet_gammaTrans, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
          Set.ncard_singleton]
      have hnotU : ∀ z ∈ a₀ :: l₀, z.1 ∉ U := by
        intro z hz ⟨j, hj2, hjn2, hUj⟩
        have hfold_val : (l₀.foldl (· * ·) a₀).1 = gammaTrans (n := n) 1 le_rfl (by omega) :=
          congrArg Subtype.val hfold₀
        have hle := ncard_imSet_foldl_le_of_mem _ l₀ a₀ hz
        rw [hfold_val, hcard_γ1,
          ncard_imSet_eq_of_mem_secondLeftMissSet hn j hj2 hjn2 hUj] at hle
        omega
      rw [← hfold₀]
      exact mem_closure_iff_exists_list.mpr ⟨a₀, l₀,
        Or.inl ⟨ha₀, hnotU a₀ List.mem_cons_self⟩,
        fun z hz ↦ Or.inl ⟨hl₀ z hz, hnotU z (List.mem_cons_of_mem a₀ hz)⟩, rfl⟩
    have hA_sub : A ⊆ (Subsemigroup.closure A' : Set S2) := by
      intro x hx
      by_cases hxU : x.1 ∈ U
      · obtain ⟨j, hj2, hjn2, hUj⟩ := hxU
        obtain ⟨_, hback⟩ := mul_betaTrans_pred_mem_secondRightMissSet hn j hj2 hjn2 hUj
        let x' : S2 := ⟨x.1 * betaTrans (n := n) (n - 1) (by omega) le_rfl,
          S2.mul_mem x.2 (betaTrans_mem_leftZeroDivisorSet_second (by omega) (n - 1)
            (by omega) le_rfl)⟩
        have hx'_mem : x' ∈ A' := Or.inr ⟨x, hx, j, hj2, hjn2, hUj, rfl⟩
        have hxeq : x = x' * ⟨gammaTrans (n := n) 1 le_rfl (by omega),
            gammaTrans_mem_leftZeroDivisorSet_second (by omega) 1 le_rfl (by omega)⟩ :=
          Subtype.ext hback.symm
        rw [hxeq]
        exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure hx'_mem) hγ1_mem
      · exact Subsemigroup.subset_closure (Or.inl ⟨hx, hxU⟩)
    intro y
    exact (Subsemigroup.closure_le.mpr hA_sub) ((isGeneratingSet_iff_forall_mem.mp hA) y)
  have hA'_disj : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjn2 : j ≤ n - 2),
      ∀ a ∈ A', a.1 ∉ secondLeftMissSet j := by
    intro j hj2 hjn2 a ha hUj
    rcases ha with ⟨_, hnotU⟩ | ⟨u, _, m, hm2, hmn2, hUm, hmul⟩
    · exact hnotU ⟨j, hj2, hjn2, hUj⟩
    · have hV := (mul_betaTrans_pred_mem_secondRightMissSet hn m hm2 hmn2 hUm).1
      rw [← hmul] at hV
      have h1_in : firstElem (by omega : 1 ≤ n) ∈ imSet a.1 := by
        rw [hUj]; simp only [Set.mem_ofPred_eq, coe_firstElem]; omega
      rw [hV] at h1_in
      exact h1_in.1 rfl
  obtain ⟨a', ha', ha'V⟩ := exists_mem_secondRightMissSet_of_disjoint_left hn hA'_gen hA'_disj
    i hi2 hin2
  rcases ha' with ⟨haA, _⟩ | ⟨u, huA, j, hj2, hjn2, hUj, hmul⟩
  · exact ⟨a', haA, Or.inr ha'V⟩
  · have hVj := (mul_betaTrans_pred_mem_secondRightMissSet hn j hj2 hjn2 hUj).1
    rw [← hmul] at hVj
    have h_eq : {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ i + 1} = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ j + 1} :=
      ha'V.symm.trans hVj
    have hj_eq : j = i := by
      by_contra hne
      have hmem : chainElem (j + 1) (by omega) (by omega) ∈
          {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ i + 1} := by
        simp only [Set.mem_ofPred_eq, coe_chainElem]; omega
      rw [h_eq, Set.mem_ofPred_eq, coe_chainElem] at hmem
      omega
    subst hj_eq
    exact ⟨u, huA, Or.inl hUj⟩

private lemma foldl_mem_singularInterval_closure {n : ℕ}
    {Asing : Set (singularIntervalOrderPreserving n)}
    (l : List (OrderPreservingChain n)) (a : OrderPreservingChain n)
    (ha : ∃ h : a ∈ singularIntervalOrderPreserving n,
      (⟨a, h⟩ : singularIntervalOrderPreserving n) ∈ Asing)
    (hl : ∀ b ∈ l, ∃ h : b ∈ singularIntervalOrderPreserving n,
      (⟨b, h⟩ : singularIntervalOrderPreserving n) ∈ Asing) :
    ∃ h : l.foldl (· * ·) a ∈ singularIntervalOrderPreserving n,
      (⟨l.foldl (· * ·) a, h⟩ : singularIntervalOrderPreserving n) ∈
        Subsemigroup.closure Asing := by
  induction l generalizing a with
  | nil =>
    obtain ⟨h, hmem⟩ := ha
    exact ⟨h, Subsemigroup.subset_closure hmem⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨ha_s, ha_m⟩ := ha
    obtain ⟨hd_s, hd_m⟩ := hl hd List.mem_cons_self
    have hmul_s : a * hd ∈ singularIntervalOrderPreserving n :=
      (singularIntervalOrderPreserving n).mul_mem ha_s hd_s
    have hmul_cl : (⟨a * hd, hmul_s⟩ : singularIntervalOrderPreserving n) ∈
        Subsemigroup.closure Asing :=
      Subsemigroup.mul_mem _ (Subsemigroup.subset_closure ha_m) (Subsemigroup.subset_closure hd_m)
    have hstep : ∀ (r : List (OrderPreservingChain n)) (w : OrderPreservingChain n)
        (hw_s : w ∈ singularIntervalOrderPreserving n),
        (⟨w, hw_s⟩ : singularIntervalOrderPreserving n) ∈ Subsemigroup.closure Asing →
        (∀ y ∈ r, ∃ hy : y ∈ singularIntervalOrderPreserving n,
          (⟨y, hy⟩ : singularIntervalOrderPreserving n) ∈ Asing) →
        ∃ hr_s : r.foldl (· * ·) w ∈ singularIntervalOrderPreserving n,
          (⟨r.foldl (· * ·) w, hr_s⟩ : singularIntervalOrderPreserving n) ∈
            Subsemigroup.closure Asing := by
      intro r; induction r with
      | nil => intro w hw_s hw_cl _; exact ⟨hw_s, hw_cl⟩
      | cons h' t' i' =>
        intro w hw_s hw_cl hr
        simp only [List.foldl_cons]
        obtain ⟨hh'_s, hh'_m⟩ := hr h' List.mem_cons_self
        exact i' (w * h') ((singularIntervalOrderPreserving n).mul_mem hw_s hh'_s)
          (Subsemigroup.mul_mem _ hw_cl (Subsemigroup.subset_closure hh'_m))
          (fun y hy ↦ hr y (List.mem_cons_of_mem h' hy))
    exact hstep tl (a * hd) hmul_s hmul_cl (fun y hy ↦ hl y (List.mem_cons_of_mem hd hy))

/-- Theorem 8 (`\label{t8}`), lower bound for $4 \le n$: every generating set of $\mathsf{L}_2$
has cardinality at least $2n - 4$. -/
theorem le_ncard_of_isGeneratingSet_leftZeroDivisorSecond {n : ℕ} (hn : 4 ≤ n)
    {A : Set (leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n)))}
    (hA : IsGeneratingSet A) : 2 * n - 4 ≤ A.ncard := by
  classical
  let S2 := leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))
  let Atop : Set S2 := {a ∈ A | (imSet a.1).ncard = n - 1}
  let Asing : Set (singularIntervalOrderPreserving n) := {z | ∃ a ∈ Atop, a.1 = z.1}
  have hto_Asing : ∀ z ∈ A, (imSet z.1).ncard = n - 1 →
      ∃ hsing : z.1 ∈ singularIntervalOrderPreserving n,
        (⟨z.1, hsing⟩ : singularIntervalOrderPreserving n) ∈ Asing := by
    intro z hz hzc
    have hsing : z.1 ∈ singularIntervalOrderPreserving n :=
      mem_singularIntervalOrderPreserving_iff.mpr
        ⟨ordConnected_imSet_of_mem_second_of_ncard_pred hn z.2 hzc,
          ne_one_of_mem_leftZeroDivisorSet _ z.2⟩
    exact ⟨hsing, z, ⟨hz, hzc⟩, rfl⟩
  have hAsing_gen : IsGeneratingSet Asing := by
    rw [isGeneratingSet_iff_forall_mem]
    have hgen_io : ∀ g ∈ ioSingularGenSet (by omega : 3 ≤ n), g ∈ Subsemigroup.closure Asing := by
      intro g hg
      have hg_mem_S2 : g.1 ∈ S2 := by
        rcases hg with ⟨i, hi1, _, h⟩ | h
        · rw [h]; exact gammaTrans_mem_leftZeroDivisorSet_second (by omega) i hi1 (by omega)
        · rw [h]; exact betaTrans_mem_leftZeroDivisorSet_second (by omega) (n - 1)
            (by omega) le_rfl
      have hg_card : (imSet g.1).ncard = n - 1 := by
        rcases hg with ⟨i, hi1, _, h⟩ | h
        · rw [h, imSet_gammaTrans, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
            natCard_chain, Set.ncard_singleton]
        · rw [h, imSet_betaTrans, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
            natCard_chain, Set.ncard_singleton]
      have hmem := (isGeneratingSet_iff_forall_mem.mp hA) ⟨g.1, hg_mem_S2⟩
      obtain ⟨a, l, haA, hlA, hfold⟩ := mem_closure_iff_exists_list.mp hmem
      have hcard_all : ∀ z ∈ a :: l, (imSet z.1).ncard = n - 1 := by
        intro z hz
        have hle1 := ncard_imSet_foldl_le_of_mem _ l a hz
        rw [congrArg Subtype.val hfold, hg_card] at hle1
        have hle2 : (imSet z.1).ncard ≤ n - 1 := by
          have := ncard_imSet_le z.1
          have : (imSet z.1).ncard ≠ n := fun h ↦
            ne_one_of_mem_leftZeroDivisorSet _ z.2 (ncard_imSet_eq_iff_eq_one.mp h)
          omega
        omega
      have hmap_fold : (l.map Subtype.val).foldl (· * ·) a.1 = (l.foldl (· * ·) a).1 := by
        have haux : ∀ (m : List S2) (u : S2),
            (m.map Subtype.val).foldl (· * ·) u.1 = (m.foldl (· * ·) u).1 := by
          intro m; induction m with
          | nil => intro _; rfl
          | cons hd tl ih => intro u; simp only [List.map_cons, List.foldl_cons]; exact ih (u * hd)
        exact haux l a
      obtain ⟨hs_f, hcl_f⟩ := foldl_mem_singularInterval_closure (l.map Subtype.val) a.1
        (hto_Asing a haA (hcard_all a List.mem_cons_self))
        (by
          intro b hb
          obtain ⟨z, hzl, rfl⟩ := List.mem_map.mp hb
          exact hto_Asing z (hlA z hzl) (hcard_all z (List.mem_cons_of_mem a hzl)))
      have hval_eq : (l.map Subtype.val).foldl (· * ·) a.1 = g.1 :=
        hmap_fold.trans (congrArg Subtype.val hfold)
      have heq_g : (⟨(l.map Subtype.val).foldl (· * ·) a.1, hs_f⟩ :
          singularIntervalOrderPreserving n) = g := Subtype.ext hval_eq
      exact heq_g ▸ hcl_f
    intro z
    have hz := (isGeneratingSet_iff_forall_mem.mp
      (isGeneratingSet_ioSingularGenSet (by omega : 3 ≤ n))) z
    exact Subsemigroup.closure_induction hgen_io
      (fun _ _ _ _ ha hb ↦ Subsemigroup.mul_mem _ ha hb) hz
  have htop_card : n - 1 ≤ Atop.ncard := by
    let proj : Atop → Asing := fun a ↦
      ⟨⟨a.1.1, mem_singularIntervalOrderPreserving_iff.mpr
        ⟨ordConnected_imSet_of_mem_second_of_ncard_pred hn a.1.2 a.2.2,
          ne_one_of_mem_leftZeroDivisorSet _ a.1.2⟩⟩, a.1, a.2, rfl⟩
    have hsurj : Function.Surjective proj := by
      rintro ⟨z, a, ha, hza⟩
      exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext hza)⟩
    have hle_cards : Asing.ncard ≤ Atop.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_surjective proj hsurj
    have hrank : n - 1 ≤ Asing.ncard := by
      rw [← semigroupRank_singularIntervalOrderPreserving (by omega : 3 ≤ n)]
      exact semigroupRank_le_of_isGeneratingSet hAsing_gen
    omega
  have hex_miss : ∀ k : Fin (n - 3),
      ∃ a ∈ A, a.1 ∈ secondLeftMissSet (k.1 + 2) ∨ a.1 ∈ secondRightMissSet (k.1 + 2) :=
    fun k ↦ exists_mem_missSet_of_isGeneratingSet hn hA (k.1 + 2) (by omega) (by omega)
  let f : Fin (n - 3) → S2 := fun k ↦ (hex_miss k).choose
  have hf_mem : ∀ k : Fin (n - 3), f k ∈ A := fun k ↦ (hex_miss k).choose_spec.1
  have hf_miss : ∀ k : Fin (n - 3),
      (f k).1 ∈ secondLeftMissSet (k.1 + 2) ∨ (f k).1 ∈ secondRightMissSet (k.1 + 2) :=
    fun k ↦ (hex_miss k).choose_spec.2
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    refine Fin.ext ?_; by_contra hne
    have hm1 := hf_miss k₁
    have hm2 := hf_miss k₂
    rw [heq] at hm1
    rcases hm1 with hU1 | hV1 <;> rcases hm2 with hU2 | hV2
    · have h_eq : {y : Chain n | y.1 ≠ k₁.1 + 2 ∧ y.1 ≠ n} =
          {y : Chain n | y.1 ≠ k₂.1 + 2 ∧ y.1 ≠ n} := hU1.symm.trans hU2
      have hm : chainElem (k₁.1 + 2) (by omega) (by omega) ∈
          {y : Chain n | y.1 ≠ k₂.1 + 2 ∧ y.1 ≠ n} := by
        simp only [Set.mem_ofPred_eq, coe_chainElem]; omega
      rw [← h_eq, Set.mem_ofPred_eq, coe_chainElem] at hm; omega
    · have h1_in : firstElem (by omega : 1 ≤ n) ∈ imSet (f k₂).1 := by
        rw [hU1]; simp only [Set.mem_ofPred_eq, coe_firstElem]; omega
      rw [hV2] at h1_in; exact h1_in.1 rfl
    · have h1_in : firstElem (by omega : 1 ≤ n) ∈ imSet (f k₂).1 := by
        rw [hU2]; simp only [Set.mem_ofPred_eq, coe_firstElem]; omega
      rw [hV1] at h1_in; exact h1_in.1 rfl
    · have h_eq : {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ k₁.1 + 2 + 1} =
          {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ k₂.1 + 2 + 1} := hV1.symm.trans hV2
      have hm : chainElem (k₁.1 + 2 + 1) (by omega) (by omega) ∈
          {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ k₂.1 + 2 + 1} := by
        simp only [Set.mem_ofPred_eq, coe_chainElem]; omega
      rw [← h_eq, Set.mem_ofPred_eq, coe_chainElem] at hm; omega
  have hdisj_top_miss : Disjoint Atop (Set.range f) := by
    refine Set.disjoint_left.mpr fun a ha ⟨k, hk⟩ ↦ ?_
    have hc1 : (imSet a.1).ncard = n - 1 := ha.2
    have hc2 : (imSet a.1).ncard = n - 2 := by
      rw [← hk]
      rcases hf_miss k with hU | hV
      · exact ncard_imSet_eq_of_mem_secondLeftMissSet hn (k.1 + 2) (by omega) (by omega) hU
      · exact ncard_imSet_eq_of_mem_secondRightMissSet hn (k.1 + 2) (by omega) (by omega) hV
    omega
  have hsub_A : Atop ∪ Set.range f ⊆ A := by
    rintro a (ha | ⟨k, rfl⟩)
    · exact ha.1
    · exact hf_mem k
  have hcard_union : (Atop ∪ Set.range f).ncard ≤ A.ncard :=
    Set.ncard_le_ncard hsub_A (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj_top_miss (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective hf_inj, Nat.card_fin] at hcard_union
  omega

/-- Theorem 8 (`\label{t8}`), minimality for $4 \le n$:
$B = \{\gamma_1, \beta_2, \ldots, \beta_{n-1}, \xi_3, \ldots, \xi_{n-1}\}$ is a minimal generating
set of $\mathsf{L}_2$. -/
theorem isMinimalGeneratingSet_leftZeroDivisorSecondGenSet {n : ℕ} (hn : 4 ≤ n) :
    IsMinimalGeneratingSet (leftZeroDivisorSecondGenSet hn) := by
  refine isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le
    (isGeneratingSet_leftZeroDivisorSecondGenSet hn) fun B hB ↦ ?_
  rw [ncard_leftZeroDivisorSecondGenSet hn]
  exact le_ncard_of_isGeneratingSet_leftZeroDivisorSecond hn hB

/-- Theorem 8 (`\label{t8}`): For $3 \le n$, the semigroup rank of $\mathsf{L}_2$ is $2n - 4$. -/
theorem semigroupRank_leftZeroDivisorSubsemigroup_second {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n))) = 2 * n - 4 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact semigroupRank_leftZeroDivisorSubsemigroup_second_three
  · have hn4 : 4 ≤ n := hgt
    exact (isMinimalGeneratingSet_leftZeroDivisorSecondGenSet hn4).2.symm.trans
      (ncard_leftZeroDivisorSecondGenSet hn4)

/-- Theorem 8 (`\label{t8}`), interior rank equality: For $3 \le n$ and every $2 \le k \le n - 1$,
the semigroup rank of $\mathsf{L}_k$ is $2n - 4$. -/
theorem semigroupRank_leftZeroDivisorSubsemigroup_interior {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    semigroupRank (leftZeroDivisorSubsemigroup k) = 2 * n - 4 := by
  rw [leftZeroDivisorSubsemigroup_interior_eq_second hn k hk1 hkn]
  exact semigroupRank_leftZeroDivisorSubsemigroup_second hn

end Papers.arxiv_2507_04900
