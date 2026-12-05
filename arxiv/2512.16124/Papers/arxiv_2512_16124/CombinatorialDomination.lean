module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "On the $L^p$ Norms of Random
   Exponential Sums and the Metric Domination Principle over the Simple Random Walk",
   arXiv:2512.16124, https://arxiv.org/abs/2512.16124. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Combinatorial Order and Metric Domination

This module formalizes Section 4 (*Combinatorial Order and Metric Domination*) of Yunfan Zhao,
*On the $L^p$ Norms of Random Exponential Sums and the Metric Domination Principle over the
Simple Random Walk* (`arXiv:2512.16124`), under standard Lean axioms:

1. `initialInterval`: the contiguous initial integer interval $I_M = \{1, \dots, M\}$.
2. `orderPreservingEnum` and `existsUnique_strictMono_bijection` (Lemma 4.1): the unique strictly
   order-preserving bijection $\phi : I_M \simeq_o A$ onto any finite subset $A \subset \mathbb{N}$
   of cardinality $M$ (in particular for $M \ge 1$).
3. `orderPreservingEnum_sub_ge` and `orderPreservingEnum_sub_ge_real` (Lemma 4.2): distance
   majorization $\phi(k) - \phi(j) \ge k - j$ for all $1 \le j < k \le M$.
4. `pairwise_interaction_domination_indexed` and `pairwise_interaction_domination`
   (Proposition 4.3): uniform domination of pairwise sums $\sum_{j < k \in A} \Phi(k - j)$ by
   $\sum_{1 \le j < k \le M} \Phi(k - j)$ for any antitone kernel $\Phi$ on $(0, \infty)$
   (`Set.Ioi (0 : ℝ)`).
-/

@[expose] public section

namespace Papers.arxiv_2512_16124

section InitialInterval

/-- The contiguous initial segment of positive integers $I_M = \{1, \dots, M\}$. -/
def initialInterval (M : ℕ) : Finset ℕ := Finset.Icc 1 M

@[simp, grind =]
theorem mem_initialInterval {M k : ℕ} : k ∈ initialInterval M ↔ 1 ≤ k ∧ k ≤ M :=
  Finset.mem_Icc

@[simp, grind =]
theorem card_initialInterval (M : ℕ) : (initialInterval M).card = M := by
  simp [initialInterval]

/-- The canonical order isomorphism $I_M \simeq_o \mathrm{Fin}\, M$ given by $k \mapsto k - 1$
and $i \mapsto i + 1$. -/
def initialIntervalOrderIsoFin (M : ℕ) : initialInterval M ≃o Fin M where
  toFun k := ⟨k.1 - 1, by
    have hk := mem_initialInterval.mp k.2
    omega⟩
  invFun i := ⟨i.1 + 1, mem_initialInterval.mpr ⟨by omega, by omega⟩⟩
  left_inv k := by
    ext
    have hk := mem_initialInterval.mp k.2
    dsimp
    omega
  right_inv i := by
    ext
    simp
  map_rel_iff' {a b} := by
    have ha := mem_initialInterval.mp a.2
    have hb := mem_initialInterval.mp b.2
    change a.1 - 1 ≤ b.1 - 1 ↔ a.1 ≤ b.1
    omega

@[simp]
theorem initialIntervalOrderIsoFin_apply_val (M : ℕ) (k : initialInterval M) :
    (initialIntervalOrderIsoFin M k : ℕ) = k.1 - 1 :=
  rfl

@[simp]
theorem initialIntervalOrderIsoFin_symm_apply_val (M : ℕ) (i : Fin M) :
    ((initialIntervalOrderIsoFin M).symm i).1 = i.1 + 1 :=
  rfl

end InitialInterval

section OrderPreservingBijection

/-- The canonical strictly order-preserving bijection $\phi : I_M \simeq_o A$ onto a finite subset
$A \subset \mathbb{N}$ of cardinality $M$, obtained by composing $I_M \simeq_o \mathrm{Fin}\, M$
with `Finset.orderIsoOfFin`. -/
noncomputable def orderPreservingEnum {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    initialInterval M ≃o A :=
  (initialIntervalOrderIsoFin M).trans (A.orderIsoOfFin hA)

theorem orderPreservingEnum_def {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    orderPreservingEnum hA = (initialIntervalOrderIsoFin M).trans (A.orderIsoOfFin hA) :=
  rfl

@[simp]
theorem orderPreservingEnum_apply {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    (k : initialInterval M) :
    orderPreservingEnum hA k = A.orderIsoOfFin hA (initialIntervalOrderIsoFin M k) :=
  rfl

theorem orderPreservingEnum_strictMono {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    StrictMono (orderPreservingEnum hA) :=
  (orderPreservingEnum hA).strictMono

theorem orderPreservingEnum_bijective {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    Function.Bijective (orderPreservingEnum hA) :=
  (orderPreservingEnum hA).bijective

theorem orderPreservingEnum_injective {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    Function.Injective (orderPreservingEnum hA) :=
  (orderPreservingEnum hA).injective

theorem orderPreservingEnum_lt_iff {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {j k : initialInterval M} :
    orderPreservingEnum hA j < orderPreservingEnum hA k ↔ j < k :=
  (orderPreservingEnum hA).lt_iff_lt

theorem orderPreservingEnum_le_iff {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {j k : initialInterval M} :
    orderPreservingEnum hA j ≤ orderPreservingEnum hA k ↔ j ≤ k :=
  (orderPreservingEnum hA).le_iff_le

/-- Any two strictly order-preserving bijections from $I_M$ to $A$ are equal, proved by induction
on the least index where they could differ. -/
theorem eq_of_strictMono_bijective {M : ℕ} {A : Finset ℕ} {φ ψ : initialInterval M → A}
    (hφ_bij : Function.Bijective φ) (hφ_mono : StrictMono φ)
    (hψ_bij : Function.Bijective ψ) (hψ_mono : StrictMono ψ) :
    φ = ψ := by
  have hagree : ∀ (n : ℕ) (hn : n ∈ initialInterval M), φ ⟨n, hn⟩ = ψ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases lt_trichotomy (φ ⟨n, hn⟩).1 (ψ ⟨n, hn⟩).1 with hlt | heq | hgt
      · obtain ⟨m, hm⟩ := hψ_bij.2 (φ ⟨n, hn⟩)
        rcases lt_trichotomy m.1 n with hmn | hmn | hmn
        · have heq_m : φ m = ψ m := ih m.1 hmn m.2
          have hm_eq : m = ⟨n, hn⟩ := hφ_bij.1 (heq_m.trans hm)
          exact absurd (congrArg Subtype.val hm_eq) (Nat.ne_of_lt hmn)
        · have hm_eq : m = ⟨n, hn⟩ := Subtype.ext hmn
          have hm' : ψ ⟨n, hn⟩ = φ ⟨n, hn⟩ := hm_eq ▸ hm
          have hval : (ψ ⟨n, hn⟩).1 = (φ ⟨n, hn⟩).1 := congrArg Subtype.val hm'
          omega
        · have hlt_m : (⟨n, hn⟩ : initialInterval M) < m := Subtype.mk_lt_mk.mpr hmn
          have hψ_lt : (ψ ⟨n, hn⟩).1 < (ψ m).1 := hψ_mono hlt_m
          rw [hm] at hψ_lt
          omega
      · exact Subtype.ext heq
      · obtain ⟨m, hm⟩ := hφ_bij.2 (ψ ⟨n, hn⟩)
        rcases lt_trichotomy m.1 n with hmn | hmn | hmn
        · have heq_m : φ m = ψ m := ih m.1 hmn m.2
          have hm_eq : m = ⟨n, hn⟩ := hψ_bij.1 (heq_m.symm.trans hm)
          exact absurd (congrArg Subtype.val hm_eq) (Nat.ne_of_lt hmn)
        · have hm_eq : m = ⟨n, hn⟩ := Subtype.ext hmn
          have hm' : φ ⟨n, hn⟩ = ψ ⟨n, hn⟩ := hm_eq ▸ hm
          have hval : (φ ⟨n, hn⟩).1 = (ψ ⟨n, hn⟩).1 := congrArg Subtype.val hm'
          omega
        · have hlt_m : (⟨n, hn⟩ : initialInterval M) < m := Subtype.mk_lt_mk.mpr hmn
          have hφ_lt : (φ ⟨n, hn⟩).1 < (φ m).1 := hφ_mono hlt_m
          rw [hm] at hφ_lt
          omega
  funext k
  exact hagree k.1 k.2

/-- Any strictly order-preserving bijection from $I_M$ to $A$ coincides with
`orderPreservingEnum`. -/
theorem eq_orderPreservingEnum_of_strictMono_bijective {M : ℕ} {A : Finset ℕ} (hA : A.card = M)
    {φ : initialInterval M → A} (hφ_bij : Function.Bijective φ) (hφ_mono : StrictMono φ) :
    φ = orderPreservingEnum hA :=
  eq_of_strictMono_bijective hφ_bij hφ_mono
    (orderPreservingEnum_bijective hA) (orderPreservingEnum_strictMono hA)

/-- **Unique Strictly Order-Preserving Bijection** (Lemma 4.1): for every $M \in \mathbb{N}$
(in particular $M \ge 1$) and every finite subset $A \subset \mathbb{N}$ of cardinality $M$, there
exists a unique strictly order-preserving bijection $\phi : I_M \to A$. -/
theorem existsUnique_strictMono_bijection {M : ℕ} (A : Finset ℕ) (hA : A.card = M) :
    ∃! φ : initialInterval M → A, Function.Bijective φ ∧ StrictMono φ := by
  refine ⟨orderPreservingEnum hA,
    ⟨orderPreservingEnum_bijective hA, orderPreservingEnum_strictMono hA⟩, ?_⟩
  intro ψ ⟨hψ_bij, hψ_mono⟩
  exact eq_orderPreservingEnum_of_strictMono_bijective hA hψ_bij hψ_mono

end OrderPreservingBijection

section DistanceMajorization

/-- Adjacent step lower bound $\phi(i + 1) - \phi(i) \ge 1$ for $1 \le i < M$. -/
theorem orderPreservingEnum_succ_sub_ge_one {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i < M) :
    1 ≤ (orderPreservingEnum hA ⟨i + 1, mem_initialInterval.mpr ⟨by omega, hiM⟩⟩).1 -
      (orderPreservingEnum hA ⟨i, mem_initialInterval.mpr ⟨hi1, by omega⟩⟩).1 := by
  have hlt : (⟨i, mem_initialInterval.mpr ⟨hi1, by omega⟩⟩ : initialInterval M) <
      ⟨i + 1, mem_initialInterval.mpr ⟨by omega, hiM⟩⟩ :=
    Subtype.mk_lt_mk.mpr (Nat.lt_succ_self i)
  have hφ : (orderPreservingEnum hA ⟨i, mem_initialInterval.mpr ⟨hi1, by omega⟩⟩).1 <
      (orderPreservingEnum hA ⟨i + 1, mem_initialInterval.mpr ⟨by omega, hiM⟩⟩).1 :=
    (orderPreservingEnum_lt_iff hA).mpr hlt
  omega

/-- Telescoping identity $\sum_{i=j}^{k-1} (\phi(i+1) - \phi(i)) = \phi(k) - \phi(j)$ for
$1 \le j \le k \le M$. -/
theorem telescoping_orderPreservingEnum {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkM : k ≤ M) :
    (∑ i ∈ Finset.Ico j k,
      if h : 1 ≤ i ∧ i < M then
        (orderPreservingEnum hA ⟨i + 1, mem_initialInterval.mpr ⟨by omega, h.2⟩⟩).1 -
          (orderPreservingEnum hA ⟨i, mem_initialInterval.mpr ⟨h.1, by omega⟩⟩).1
      else 0) =
      (orderPreservingEnum hA ⟨k, mem_initialInterval.mpr ⟨by omega, hkM⟩⟩).1 -
        (orderPreservingEnum hA ⟨j, mem_initialInterval.mpr ⟨hj1, by omega⟩⟩).1 := by
  induction k, hjk using Nat.le_induction with
  | base =>
    simp
  | succ k hjk ih =>
    have hIco : Finset.Ico j (k + 1) = insert k (Finset.Ico j k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert Finset.right_notMem_Ico, ih (by omega)]
    split_ifs with hk_cond
    · have hle1 : (orderPreservingEnum hA ⟨j, mem_initialInterval.mpr ⟨hj1, by omega⟩⟩).1 ≤
          (orderPreservingEnum hA ⟨k, mem_initialInterval.mpr ⟨by omega, by omega⟩⟩).1 :=
        (orderPreservingEnum_le_iff hA).mpr (Subtype.mk_le_mk.mpr hjk)
      have hle2 : (orderPreservingEnum hA ⟨k, mem_initialInterval.mpr ⟨by omega, by omega⟩⟩).1 ≤
          (orderPreservingEnum hA ⟨k + 1, mem_initialInterval.mpr ⟨by omega, hkM⟩⟩).1 :=
        (orderPreservingEnum_le_iff hA).mpr (Subtype.mk_le_mk.mpr (Nat.le_succ k))
      omega
    · omega

/-- **Distance Majorization by Indices** (Lemma 4.2, natural number form): for any
$1 \le j < k \le M$, $\phi(k) - \phi(j) \ge k - j$. -/
theorem orderPreservingEnum_sub_ge {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {j k : initialInterval M} (hjk : j < k) :
    k.1 - j.1 ≤ (orderPreservingEnum hA k).1 - (orderPreservingEnum hA j).1 := by
  have hj := mem_initialInterval.mp j.2
  have hk := mem_initialInterval.mp k.2
  have hjk_nat : j.1 ≤ k.1 := Nat.le_of_lt (Subtype.mk_lt_mk.mp hjk)
  have hsum_one : k.1 - j.1 = ∑ _i ∈ Finset.Ico j.1 k.1, 1 := by
    simp
  have hsum_le : (∑ _i ∈ Finset.Ico j.1 k.1, 1) ≤
      ∑ i ∈ Finset.Ico j.1 k.1,
        if h : 1 ≤ i ∧ i < M then
          (orderPreservingEnum hA ⟨i + 1, mem_initialInterval.mpr ⟨by omega, h.2⟩⟩).1 -
            (orderPreservingEnum hA ⟨i, mem_initialInterval.mpr ⟨h.1, by omega⟩⟩).1
        else 0 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    split_ifs with hi_cond
    · exact orderPreservingEnum_succ_sub_ge_one hA hi_cond.1 hi_cond.2
    · omega
  have htele := telescoping_orderPreservingEnum hA hj.1 hjk_nat hk.2
  have hj_eq : (⟨j.1, mem_initialInterval.mpr ⟨hj.1, by omega⟩⟩ : initialInterval M) = j :=
    Subtype.ext rfl
  have hk_eq : (⟨k.1, mem_initialInterval.mpr ⟨by omega, hk.2⟩⟩ : initialInterval M) = k :=
    Subtype.ext rfl
  rw [hj_eq, hk_eq] at htele
  omega

/-- **Distance Majorization by Indices** (Lemma 4.2, real-valued form): for any
$1 \le j < k \le M$, $(k : \mathbb{R}) - (j : \mathbb{R}) \le (\phi(k) : \mathbb{R}) -
(\phi(j) : \mathbb{R})$. -/
theorem orderPreservingEnum_sub_ge_real {A : Finset ℕ} {M : ℕ} (hA : A.card = M)
    {j k : initialInterval M} (hjk : j < k) :
    (k.1 : ℝ) - (j.1 : ℝ) ≤
      ((orderPreservingEnum hA k).1 : ℝ) - ((orderPreservingEnum hA j).1 : ℝ) := by
  have hnat := orderPreservingEnum_sub_ge hA hjk
  have hjk_le : j.1 ≤ k.1 := Nat.le_of_lt (Subtype.mk_lt_mk.mp hjk)
  have hφ_le : (orderPreservingEnum hA j).1 ≤ (orderPreservingEnum hA k).1 :=
    (orderPreservingEnum_le_iff hA).mpr (le_of_lt hjk)
  have hcast : ((k.1 - j.1 : ℕ) : ℝ) ≤
      (((orderPreservingEnum hA k).1 - (orderPreservingEnum hA j).1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rwa [Nat.cast_sub hjk_le, Nat.cast_sub hφ_le] at hcast

end DistanceMajorization

section PairwiseInteractionDomination

/-- Reindexing the strict upper-triangular sum $\sum_{j \in A} \sum_{k \in A, j < k} \Phi(k - j)$
along the order-preserving bijection $\phi : I_M \simeq_o A$. -/
theorem sum_pairwise_eq_indexed (Φ : ℝ → ℝ) {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), Φ ((k : ℝ) - (j : ℝ)) =
      ∑ j : initialInterval M, ∑ k ∈ Finset.univ.filter (j < ·),
        Φ (((orderPreservingEnum hA k).1 : ℝ) - ((orderPreservingEnum hA j).1 : ℝ)) := by
  let φ := orderPreservingEnum hA
  have hinner_iso : ∀ j : initialInterval M,
      Finset.univ.filter (fun k : A ↦ φ j < k) =
        (Finset.univ.filter (fun k : initialInterval M ↦ j < k)).map φ.toEquiv.toEmbedding := by
    intro j
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv]
    constructor
    · intro hjy
      obtain ⟨k, rfl⟩ := φ.surjective y
      exact ⟨k, (orderPreservingEnum_lt_iff hA).mp hjy, rfl⟩
    · rintro ⟨k, hjk, rfl⟩
      exact (orderPreservingEnum_lt_iff hA).mpr hjk
  rw [← Finset.sum_attach A]
  have hattach :
      (∑ x ∈ A.attach, ∑ k ∈ A.filter ((x : ℕ) < ·), Φ ((k : ℝ) - ((x : ℕ) : ℝ))) =
      ∑ x ∈ (Finset.univ : Finset A),
        ∑ k ∈ Finset.univ.filter (fun y : A ↦ x < y), Φ (((k : ℕ) : ℝ) - ((x : ℕ) : ℝ)) := by
    change (∑ x ∈ (Finset.univ : Finset A),
        ∑ k ∈ A.filter ((x : ℕ) < ·), Φ ((k : ℝ) - ((x : ℕ) : ℝ))) = _
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_attach (A.filter ((x : ℕ) < ·))]
    refine Finset.sum_bij (fun y _ ↦ ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.mk_lt_mk.mpr (Finset.mem_filter.mp y.2).2⟩)
      (fun y₁ _ y₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y hy ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2,
        Subtype.mk_lt_mk.mp (Finset.mem_filter.mp hy).2⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hattach, ← Equiv.sum_comp φ.toEquiv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ∑ k ∈ Finset.univ.filter (fun k : A ↦ φ j < k), Φ (((k : ℕ) : ℝ) - ((φ j : ℕ) : ℝ)) = _
  rw [hinner_iso j, Finset.sum_map]
  rfl

/-- Specializing `sum_pairwise_eq_indexed` to $A = I_M$ identifies the index sum with the pairwise
interaction sum over $I_M$. -/
theorem sum_pairwise_initialInterval_eq_indexed (Φ : ℝ → ℝ) (M : ℕ) :
    ∑ j ∈ initialInterval M, ∑ k ∈ (initialInterval M).filter (j < ·),
        Φ ((k : ℝ) - (j : ℝ)) =
      ∑ j : initialInterval M, ∑ k ∈ Finset.univ.filter (j < ·),
        Φ ((k.1 : ℝ) - (j.1 : ℝ)) := by
  have h := sum_pairwise_eq_indexed Φ (card_initialInterval M)
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  have hid : orderPreservingEnum (card_initialInterval M) = OrderIso.refl (initialInterval M) := by
    ext x
    exact congrArg Subtype.val
      (congrFun (eq_orderPreservingEnum_of_strictMono_bijective (card_initialInterval M)
        Function.bijective_id strictMono_id).symm x)
  simp [hid]

/-- **Pairwise Interaction Domination** (Proposition 4.3, indexed form): for any antitone
function $\Phi : (0, \infty) \to \mathbb{R}$ and any finite subset $A \subset \mathbb{N}$ of
cardinality $M$, the ordered pairwise interaction sum over $A$ is bounded above by that over
$I_M$. -/
theorem pairwise_interaction_domination_indexed {Φ : ℝ → ℝ} (hΦ : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    {A : Finset ℕ} {M : ℕ} (hA : A.card = M) :
    ∑ j : initialInterval M, ∑ k ∈ Finset.univ.filter (j < ·),
        Φ (((orderPreservingEnum hA k).1 : ℝ) - ((orderPreservingEnum hA j).1 : ℝ)) ≤
      ∑ j : initialInterval M, ∑ k ∈ Finset.univ.filter (j < ·),
        Φ ((k.1 : ℝ) - (j.1 : ℝ)) := by
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
  have hjk : j < k := (Finset.mem_filter.mp hk).2
  have hjk_lt : (j.1 : ℝ) < (k.1 : ℝ) :=
    Nat.cast_lt.mpr (Subtype.mk_lt_mk.mp hjk)
  have hpos : (k.1 : ℝ) - (j.1 : ℝ) ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hjk_lt
  have hdist : (k.1 : ℝ) - (j.1 : ℝ) ≤
      ((orderPreservingEnum hA k).1 : ℝ) - ((orderPreservingEnum hA j).1 : ℝ) :=
    orderPreservingEnum_sub_ge_real hA hjk
  have hpos' :
      ((orderPreservingEnum hA k).1 : ℝ) - ((orderPreservingEnum hA j).1 : ℝ) ∈
        Set.Ioi (0 : ℝ) :=
    lt_of_lt_of_le hpos hdist
  exact hΦ hpos hpos' hdist

/-- **Pairwise Interaction Domination** (Proposition 4.3): for any antitone function
$\Phi : (0, \infty) \to \mathbb{R}$ and any finite subset $A \subset \mathbb{N}$,
$$
\sum_{j \in A} \sum_{k \in A,\, j < k} \Phi(k - j) \le
\sum_{j \in I_{|A|}} \sum_{k \in I_{|A|},\, j < k} \Phi(k - j).
$$ -/
theorem pairwise_interaction_domination {Φ : ℝ → ℝ} (hΦ : AntitoneOn Φ (Set.Ioi (0 : ℝ)))
    (A : Finset ℕ) :
    ∑ j ∈ A, ∑ k ∈ A.filter (j < ·), Φ ((k : ℝ) - (j : ℝ)) ≤
      ∑ j ∈ initialInterval A.card, ∑ k ∈ (initialInterval A.card).filter (j < ·),
        Φ ((k : ℝ) - (j : ℝ)) := by
  rw [sum_pairwise_eq_indexed Φ (rfl : A.card = A.card),
    sum_pairwise_initialInterval_eq_indexed Φ A.card]
  exact pairwise_interaction_domination_indexed hΦ rfl

end PairwiseInteractionDomination

end Papers.arxiv_2512_16124
