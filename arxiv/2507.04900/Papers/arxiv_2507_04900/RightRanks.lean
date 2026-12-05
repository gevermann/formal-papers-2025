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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Generating Sets and Ranks of Right Zero-Divisor Semigroups $\mathsf{R}_1$ and $\mathsf{R}_n$

Complete formalization of the generating sets and semigroup ranks of the right zero-divisor
subsemigroups $\mathsf{R}_1$ and $\mathsf{R}_n$ of $\mathcal{O}_n$, together with Gomes and Howie's
minimal generating set $G_n$ and rank formula $\mathrm{rank}(\mathcal{O}_n) = n + 1$ for $n \ge 2$,
the isomorphism $\mathcal{O}_{n-2} \simeq^* \mathsf{R}_1^*$ for $n \ge 4$, generation of
$\mathsf{R}_1$ by $C \cup F$, undecomposability of every element of $F = D_{n-1}(\mathsf{R}_1)$,
and the exact rank formula $\mathrm{rank}(\mathsf{R}_1) = \mathrm{rank}(\mathsf{R}_n) = 2n - 4$ for
$n \ge 3$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».rightZeroDivisorSet_first_two`, `rightZeroDivisorSet_last_two`,
  `semigroupRank_rightZeroDivisorSubsemigroupFirst_two`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast_two`
- `Papers.«arxiv-2507.04900».deltaTrans`, `lambdaTrans`, `thetaTrans`, `cGenSet`, `fGenSet`,
  `gomesHowieGenSet`, `imageCardLayer_rightZeroDivisorSet_first_pred`,
  `rightZeroDivisorSet_first_three`, `semigroupRank_rightZeroDivisorSubsemigroupFirst_three`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast_three`
- `Papers.«arxiv-2507.04900».isGeneratingSet_gomesHowieGenSet`,
  `isMinimalGeneratingSet_gomesHowieGenSet`, `semigroupRank_orderPreservingChain`
- `Papers.«arxiv-2507.04900».rOneStarSubsemigroup`, `rOneStarMulEquiv`,
  `orderPreservingChainSubTwoEquivROneStar`, `rOneStarGenSet`, `rOneStarSubtypeGenSet`,
  `isMinimalGeneratingSet_rOneStarSubtypeGenSet`, `semigroupRank_rOneStarSubsemigroup`
- `Papers.«arxiv-2507.04900».cfSubtypeGenSet`, `isGeneratingSet_cfSubtypeGenSet`,
  `isMinimalGeneratingSet_cfSubtypeGenSet`, `semigroupRank_rightZeroDivisorSubsemigroupFirst`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast`

## Source correspondence

- Section 3 (`\label{sec3}`, lines 324–363):
  `semigroupRank_rightZeroDivisorSubsemigroupFirst_eq_last`,
  `rightZeroDivisorSet_first_two`, `rightZeroDivisorSet_last_two`,
  `semigroupRank_rightZeroDivisorSubsemigroupFirst_two`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast_two`, `rightZeroDivisorSet_first_three`,
  `not_comm_rightZeroDivisorSubsemigroupFirst_three`,
  `semigroupRank_rightZeroDivisorSubsemigroupFirst_three`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast_three`, `deltaTrans`, `lambdaTrans`, `cGenSet`,
  `fGenSet`, `imageCardLayer_rightZeroDivisorSet_first_pred`, `thetaTrans`, `gomesHowieGenSet`,
  `isGeneratingSet_gomesHowieGenSet`, `isMinimalGeneratingSet_gomesHowieGenSet`,
  `semigroupRank_orderPreservingChain`.
- Proposition 9 (`\label{p9}`, lines 356, 366–379): `rOneStarSubsemigroup`, `rOneStarMulEquiv`,
  `orderPreservingChainSubTwoEquivROneStar`, `rOneStarGenSet`, `rOneStarSubtypeGenSet`,
  `image_rOneStarMulEquiv_rOneStarSubtypeGenSet`, `isMinimalGeneratingSet_rOneStarSubtypeGenSet`,
  `semigroupRank_rOneStarSubsemigroup`.
- Lemma 10 (`\label{l10}`, lines 383–412): `cfSubtypeGenSet`, `isGeneratingSet_cfSubtypeGenSet`,
  `closure_cGenSet_union_fGenSet`.
- Theorem 11 (`\label{t11}`, lines 418–426): `isUndecomposable_lambdaTrans_subtype`,
  `isMinimalGeneratingSet_cfSubtypeGenSet`, `semigroupRank_rightZeroDivisorSubsemigroupFirst`,
  `semigroupRank_rightZeroDivisorSubsemigroupLast`.
-/

@[expose] public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Builders, Small-$n$ Structure, and Transformations $\delta_i$, $\lambda_i$ -/

/-- Order-preserving transformation on `Chain n` built from a monotone bounded map `ℕ → ℕ`. -/
def mkChainTrans {n : ℕ} (f : ℕ → ℕ) (hb : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ f x ∧ f x ≤ n)
    (hm : ∀ x y, 1 ≤ x → y ≤ n → x ≤ y → f x ≤ f y) : OrderPreservingChain n :=
  mkOrderPreserving (fun x ↦ ⟨f x.1, hb x.1 x.2.1 x.2.2⟩) (fun x y h ↦ hm x.1 y.1 x.2.1 y.2.2 h)

lemma mkChainTrans_def {n : ℕ} (f : ℕ → ℕ) (hb : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ f x ∧ f x ≤ n)
    (hm : ∀ x y, 1 ≤ x → y ≤ n → x ≤ y → f x ≤ f y) (x : Chain n) :
    ((mkChainTrans f hb hm).1.unop x).1 = f x.1 := rfl

@[simp, grind =] lemma coe_mkChainTrans_apply {n : ℕ} (f : ℕ → ℕ)
    (hb : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ f x ∧ f x ≤ n)
    (hm : ∀ x y, 1 ≤ x → y ≤ n → x ≤ y → f x ≤ f y) (x : Chain n) :
    ((mkChainTrans f hb hm).1.unop x).1 = f x.1 := rfl

/-- Totalized `ℕ`-evaluation of `α : OrderPreservingChain n` (`1` outside `[1, n]`). -/
def evalChainNat {n : ℕ} (α : OrderPreservingChain n) (k : ℕ) : ℕ :=
  if hk : 1 ≤ k ∧ k ≤ n then (α.1.unop ⟨k, hk.1, hk.2⟩).1 else 1

lemma evalChainNat_def {n : ℕ} (α : OrderPreservingChain n) (k : ℕ) :
    evalChainNat α k = if hk : 1 ≤ k ∧ k ≤ n then (α.1.unop ⟨k, hk.1, hk.2⟩).1 else 1 := rfl

@[simp, grind =] lemma evalChainNat_coe {n : ℕ} (α : OrderPreservingChain n) (x : Chain n) :
    evalChainNat α x.1 = (α.1.unop x).1 := by simp [evalChainNat, x.2.1, x.2.2]

lemma evalChainNat_eq {n : ℕ} (α : OrderPreservingChain n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    evalChainNat α k = (α.1.unop (chainElem k hk1 hkn)).1 :=
  evalChainNat_coe α (chainElem k hk1 hkn)

private lemma evalChainNat_bounds {n : ℕ} (α : OrderPreservingChain n) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : 1 ≤ evalChainNat α k ∧ evalChainNat α k ≤ n :=
  evalChainNat_eq α hk1 hkn ▸ ⟨(α.1.unop _).2.1, (α.1.unop _).2.2⟩

private lemma evalChainNat_mono {n : ℕ} (α : OrderPreservingChain n) {u v : ℕ}
    (hu1 : 1 ≤ u) (hvn : v ≤ n) (huv : u ≤ v) : evalChainNat α u ≤ evalChainNat α v := by
  rw [evalChainNat_eq α hu1 (by omega), evalChainNat_eq α (by omega) hvn]; exact α.2 huv

private lemma ncard_univ_chain_eq (n : ℕ) : (Set.univ : Set (Chain n)).ncard = n := by
  rw [Set.ncard_univ, natCard_chain]

private lemma ncard_univ_sdiff_singleton {n : ℕ} (j : Chain n) :
    (Set.univ \ {j} : Set (Chain n)).ncard = n - 1 := by
  rw [Set.ncard_sdiff (Set.subset_univ {j}) (Set.toFinite _), ncard_univ_chain_eq,
    Set.ncard_singleton]

private lemma eq_of_univ_sdiff_singleton_eq {n : ℕ} {i j : Chain n}
    (h : (Set.univ \ {i} : Set (Chain n)) = Set.univ \ {j}) : i = j := by
  by_contra hij; have hi : i ∈ (Set.univ \ {j} : Set (Chain n)) := ⟨Set.mem_univ i, hij⟩
  rw [← h] at hi; exact hi.2 rfl

private lemma ncard_image_finset_Icc {α : Type*} {a b : ℕ} (_hab : a ≤ b) (f : ℕ → α)
    (hinj : Set.InjOn f (Finset.Icc a b : Set ℕ)) :
    (f '' (Finset.Icc a b : Set ℕ)).ncard = b + 1 - a := by
  rw [hinj.ncard_image, Set.ncard_coe_finset, Nat.card_Icc]

private lemma ncard_indexed_icc {α : Type*} (d : α) (a b : ℕ) (g : ∀ i, a ≤ i → i ≤ b → α)
    (hinj : ∀ i j (hi1 : a ≤ i) (hi2 : i ≤ b) (hj1 : a ≤ j) (hj2 : j ≤ b),
      g i hi1 hi2 = g j hj1 hj2 → i = j) :
    {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2}.ncard =
      if a ≤ b then b + 1 - a else 0 := by
  split_ifs with hab
  · let f : ℕ → α := fun i ↦ if h : a ≤ i ∧ i ≤ b then g i h.1 h.2 else d
    have himg : f '' (Finset.Icc a b : Set ℕ) =
        {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2} := by
      ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq, f]
      refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, hi.2, ?_⟩, fun ⟨i, hi1, hi2, hx⟩ ↦ ⟨i, ⟨hi1, hi2⟩, ?_⟩⟩
      · simp only [hi.1, hi.2, and_self, ↓reduceDIte] at h; exact h.symm
      · simp only [hi1, hi2, and_self, ↓reduceDIte, hx]
    rw [← himg, ncard_image_finset_Icc hab f fun i hi j hj hij ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
      simp only [f, hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceDIte] at hij
      exact hinj i j hi.1 hi.2 hj.1 hj.2 hij]
  · rw [show {x : α | ∃ (i : ℕ) (hi1 : a ≤ i) (hi2 : i ≤ b), x = g i hi1 hi2} = ∅ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hi1, hi2, _⟩; omega, Set.ncard_empty]

private lemma isGeneratingSet_subtype_iff_subset_closure {M : Type*} [Semigroup M]
    (S : Subsemigroup M) {B : Set M} (hBS : B ⊆ (S : Set M)) :
    IsGeneratingSet {x : S | x.1 ∈ B} ↔ (S : Set M) ⊆ Subsemigroup.closure B := by
  rw [isGeneratingSet_iff_forall_mem]; refine ⟨fun h m hm ↦ ?_, fun h ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h ⟨m, hm⟩)
    refine mem_closure_iff_exists_list.mpr ⟨a.1, l.map Subtype.val, ha, fun b hb ↦ ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb; exact hl y hy
    · have haux : ∀ (u : S) (r : List S),
          (r.map Subtype.val).foldl (· * ·) u.1 = (r.foldl (· * ·) u).1 := by
        intro u r; induction r generalizing u with
        | nil => rfl
        | cons y r ih => exact ih (u * y)
      exact (haux a l).trans (congrArg Subtype.val hfold)
  · obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp (h hm)
    have haux : ∀ (r : List M), (∀ b ∈ r, b ∈ B) → ∀ (u : S),
        ∃ l' : List S, (∀ y ∈ l', y.1 ∈ B) ∧ (l'.foldl (· * ·) u).1 = r.foldl (· * ·) u.1 := by
      intro r; induction r with
      | nil => exact fun _ _ ↦ ⟨[], fun _ hy ↦ False.elim (List.not_mem_nil hy), rfl⟩
      | cons b r ih =>
        intro hr u; have hbB : b ∈ B := hr b List.mem_cons_self
        obtain ⟨l', hl', hval⟩ := ih (fun c hc ↦ hr c (List.mem_cons_of_mem b hc))
          (u * ⟨b, hBS hbB⟩)
        exact ⟨⟨b, hBS hbB⟩ :: l', fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hbB) (hl' y), hval⟩
    obtain ⟨l', hl', hval⟩ := haux l hl ⟨a, hBS ha⟩
    exact mem_closure_iff_exists_list.mpr ⟨⟨a, hBS ha⟩, l', ha, hl', Subtype.ext (hval.trans hfold)⟩

/-- The third element $3$ of `Chain n` for $3 \le n$. -/
def thirdElem {n : ℕ} (hn : 3 ≤ n) : Chain n := ⟨3, by omega, hn⟩

lemma thirdElem_def {n : ℕ} (hn : 3 ≤ n) : thirdElem hn = ⟨3, by omega, hn⟩ := rfl

@[simp, grind =] lemma coe_thirdElem {n : ℕ} (hn : 3 ≤ n) : (thirdElem hn).1 = 3 := rfl

/-- Duality preserves rank between $\mathsf{R}_1$ and $\mathsf{R}_n$ for $2 \le n$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupFirst_eq_last {n : ℕ} (hn : 2 ≤ n) :
    semigroupRank (rightZeroDivisorSubsemigroupFirst hn) =
      semigroupRank (rightZeroDivisorSubsemigroupLast hn) :=
  MulEquiv.semigroupRank_eq (rightZeroDivisorFirstLastEquiv hn)

/-- For $n = 2$, the right zero-divisor set $\mathsf{R}_1$ consists solely of $\pi_1$. -/
theorem rightZeroDivisorSet_first_two :
    rightZeroDivisorSet (firstElem (by decide : 1 ≤ 2)) =
      {constTrans (firstElem (by decide : 1 ≤ 2))} := by
  ext α; rw [mem_rightZeroDivisorSet_first_iff (by decide : 2 ≤ 2), Set.mem_singleton_iff,
    eq_constTrans_iff]
  refine ⟨fun ⟨h1, h2⟩ x ↦ ?_, fun h ↦ ⟨h _, h _⟩⟩
  have := x.2.1; have := x.2.2; rcases (by omega : x.1 = 1 ∨ x.1 = 2) with hx | hx
  · exact (Subtype.ext hx : x = firstElem (by decide : 1 ≤ 2)) ▸ h1
  · exact (Subtype.ext hx : x = secondElem (by decide : 2 ≤ 2)) ▸ h2

/-- For $n = 2$, the right zero-divisor set $\mathsf{R}_2$ consists solely of $\pi_2$. -/
theorem rightZeroDivisorSet_last_two :
    rightZeroDivisorSet (lastElem (by decide : 1 ≤ 2)) =
      {constTrans (lastElem (by decide : 1 ≤ 2))} := by
  rw [← dualChain_firstElem (by decide : 1 ≤ 2),
    ← image_dualOrderPreservingEquiv_rightZeroDivisorSet, rightZeroDivisorSet_first_two,
    Set.image_singleton, dualOrderPreservingEquiv_constTrans, dualChain_firstElem]

/-- For $n = 2$, the rank of $\mathsf{R}_1$ equals $1$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupFirst_two :
    semigroupRank (rightZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 2)) = 1 := by
  have hn2 : 2 ≤ 2 := le_rfl
  let S2 := rightZeroDivisorSubsemigroupFirst hn2
  let p : S2 := ⟨constTrans (firstElem (by decide : 1 ≤ 2)),
    (mem_rightZeroDivisorSubsemigroupFirst_iff hn2).mpr
      ((mem_rightZeroDivisorSet_first_iff hn2).mpr ⟨rfl, rfl⟩)⟩
  have hgen : IsGeneratingSet ({p} : Set S2) :=
    isGeneratingSet_iff_forall_mem.mpr fun x ↦ by
      have hx := (mem_rightZeroDivisorSubsemigroupFirst_iff hn2).mp x.2
      rw [rightZeroDivisorSet_first_two, Set.mem_singleton_iff] at hx
      rw [show x = p from Subtype.ext hx]
      exact Subsemigroup.subset_closure (Set.mem_singleton p)
  have hle := semigroupRank_le_of_isGeneratingSet hgen; rw [Set.ncard_singleton] at hle
  exact le_antisymm hle (@semigroupRank_pos S2 _ _ ⟨p⟩)

/-- For $n = 2$, the rank of $\mathsf{R}_2$ equals $1$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupLast_two :
    semigroupRank (rightZeroDivisorSubsemigroupLast (by decide : 2 ≤ 2)) = 1 := by
  rw [← semigroupRank_rightZeroDivisorSubsemigroupFirst_eq_last (by decide : 2 ≤ 2),
    semigroupRank_rightZeroDivisorSubsemigroupFirst_two]

/-- The transformation $\delta_i \in \mathcal{O}_n$ ($3 \le i \le n - 1$) sending $1, 2 \mapsto 1$,
$i \mapsto i + 1$, and fixing all other elements of $X_n$. -/
def deltaTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ 2 then 1 else if x = i then i + 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma deltaTrans_def {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) (x : Chain n) :
    ((deltaTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 = i then i + 1 else x.1 := rfl

@[simp, grind =] lemma coe_deltaTrans_apply {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((deltaTrans i hi3 hin).1.unop x).1 =
      if x.1 ≤ 2 then 1 else if x.1 = i then i + 1 else x.1 := rfl

/-- Every $\delta_i$ ($3 \le i \le n - 1$) belongs to $\mathsf{R}_1$. -/
theorem deltaTrans_mem_rightZeroDivisorSet_first {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 1) :
    deltaTrans i hi3 hin ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) :=
  (mem_rightZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mpr
    ⟨Subtype.ext (by simp), Subtype.ext (by simp)⟩

/-- Image set of $\delta_i$: $\mathrm{Im}(\delta_i) = X_n \setminus \{2, i\}$. -/
theorem imSet_deltaTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) :
    imSet (deltaTrans i hi3 hin) =
      Set.univ \ {secondElem (by omega : 2 ≤ n), chainElem i (by omega) (by omega)} := by
  ext y; rw [mem_imSet_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Set.mem_univ y, fun hmem ↦ ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
  · have hval : ((deltaTrans i hi3 hin).1.unop x).1 = y.1 := congrArg Subtype.val hx
    rw [coe_deltaTrans_apply] at hval; have := x.2.1
    rcases hmem with rfl | rfl <;> simp only [coe_secondElem, coe_chainElem] at hval <;>
      split_ifs at hval <;> omega
  · push Not at hy; have := y.2.1
    have hy2 : y.1 ≠ 2 := fun h ↦ hy.1 (Subtype.ext h)
    have hyi : y.1 ≠ i := fun h ↦ hy.2 (Subtype.ext h)
    by_cases h1 : y.1 = 1
    · exact ⟨firstElem (by omega), Subtype.ext (by simp [h1])⟩
    · exact ⟨y, Subtype.ext (by rw [coe_deltaTrans_apply]; split_ifs <;> omega)⟩

/-- Image cardinality of $\delta_i$: $\lvert \mathrm{Im}(\delta_i) \rvert = n - 2$. -/
theorem ncard_imSet_deltaTrans {n : ℕ} (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1) :
    (imSet (deltaTrans i hi3 hin)).ncard = n - 2 := by
  rw [imSet_deltaTrans, Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), ncard_univ_chain_eq,
    Set.ncard_pair (fun h ↦ by have := congrArg Subtype.val h; simp at this; omega)]

/-- Distinct indices $3 \le i, j \le n - 1$ determine distinct transformations $\delta_i$. -/
theorem deltaTrans_eq_iff {n : ℕ} {i j : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    (hj3 : 3 ≤ j) (hjn : j ≤ n - 1) :
    deltaTrans i hi3 hin = deltaTrans j hj3 hjn ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hval := congrArg (fun α : OrderPreservingChain n ↦
    (α.1.unop (chainElem i (by omega) (by omega))).1) h
  rw [coe_deltaTrans_apply, coe_deltaTrans_apply, coe_chainElem] at hval
  repeat' split_ifs at hval <;> omega

/-- The transformation $\lambda_i \in \mathcal{O}_n$ ($2 \le i \le n$) sending $1 \mapsto 1$,
$x \mapsto x - 1$ for $2 \le x \le i$, and fixing $x$ for $i + 1 \le x \le n$. -/
def lambdaTrans {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (_hin : i ≤ n) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x = 1 then 1 else if x ≤ i then x - 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y hx1 _ hxy ↦ by split_ifs <;> omega)

lemma lambdaTrans_def {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) (x : Chain n) :
    ((lambdaTrans i hi2 hin).1.unop x).1 =
      if x.1 = 1 then 1 else if x.1 ≤ i then x.1 - 1 else x.1 := rfl

@[simp, grind =] lemma coe_lambdaTrans_apply {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n)
    (x : Chain n) :
    ((lambdaTrans i hi2 hin).1.unop x).1 =
      if x.1 = 1 then 1 else if x.1 ≤ i then x.1 - 1 else x.1 := rfl

/-- Every $\lambda_i$ ($2 \le i \le n$) belongs to $\mathsf{R}_1$. -/
theorem lambdaTrans_mem_rightZeroDivisorSet_first {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    lambdaTrans i hi2 hin ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rw [mem_rightZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  refine ⟨Subtype.ext (by simp), Subtype.ext ?_⟩
  rw [coe_lambdaTrans_apply, coe_secondElem, coe_firstElem]; split_ifs <;> omega

/-- Every $\lambda_i$ ($2 \le i \le n$) is order-decreasing. -/
theorem isOrderDecreasing_lambdaTrans {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    IsOrderDecreasing (lambdaTrans i hi2 hin) := by
  rw [isOrderDecreasing_iff]; intro x; change ((lambdaTrans i hi2 hin).1.unop x).1 ≤ x.1
  rw [coe_lambdaTrans_apply]; have := x.2.1; split_ifs <;> omega

/-- Image set of $\lambda_i$: $\mathrm{Im}(\lambda_i) = X_n \setminus \{i\}$. -/
theorem imSet_lambdaTrans {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    imSet (lambdaTrans i hi2 hin) = Set.univ \ {chainElem i (by omega) hin} := by
  ext y; rw [mem_imSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Set.mem_univ y, fun hy ↦ ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
  · have hval : ((lambdaTrans i hi2 hin).1.unop x).1 = y.1 := congrArg Subtype.val hx
    rw [hy, coe_chainElem, coe_lambdaTrans_apply] at hval; split_ifs at hval <;> omega
  · rcases lt_or_gt_of_ne (fun h : y.1 = i ↦ hy (Subtype.ext h)) with hlt | hgt
    · refine ⟨chainElem (y.1 + 1) (by omega) (by omega), Subtype.ext ?_⟩
      rw [coe_lambdaTrans_apply, coe_chainElem]; have := y.2.1; split_ifs <;> omega
    · exact ⟨y, Subtype.ext (by rw [coe_lambdaTrans_apply]; split_ifs <;> omega)⟩

/-- Image cardinality of $\lambda_i$: $\lvert \mathrm{Im}(\lambda_i) \rvert = n - 1$. -/
theorem ncard_imSet_lambdaTrans {n : ℕ} (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n) :
    (imSet (lambdaTrans i hi2 hin)).ncard = n - 1 := by
  rw [imSet_lambdaTrans, ncard_univ_sdiff_singleton]

/-- Distinct indices $2 \le i, j \le n$ determine distinct transformations $\lambda_i$. -/
theorem lambdaTrans_eq_iff {n : ℕ} {i j : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n)
    (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    lambdaTrans i hi2 hin = lambdaTrans j hj2 hjn ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have him : imSet (lambdaTrans i hi2 hin) = imSet (lambdaTrans j hj2 hjn) := congrArg imSet h
  rw [imSet_lambdaTrans, imSet_lambdaTrans] at him
  exact congrArg Subtype.val (eq_of_univ_sdiff_singleton_eq him)

/-- On $\mathsf{R}_1$, $\lambda_2$ acts as a left identity: $\lambda_2 \gamma = \gamma$ for all
$\gamma \in \mathsf{R}_1$. -/
theorem lambdaTrans_two_mul_of_mem_rightZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n)
    {γ : OrderPreservingChain n} (hγ : γ ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))) :
    lambdaTrans 2 le_rfl hn * γ = γ := by
  obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff hn).mp hγ
  refine orderPreservingChain_ext fun x ↦ ?_
  rw [mul_apply_chain]; have := x.2.1
  by_cases hx : x.1 ≤ 2
  · rcases (by omega : x.1 = 1 ∨ x.1 = 2) with hx' | hx'
    · rw [(Subtype.ext hx' : x = firstElem (by omega)),
        (Subtype.ext (by simp) :
          (lambdaTrans 2 le_rfl hn).1.unop (firstElem (by omega)) = firstElem (by omega))]
    · rw [(Subtype.ext hx' : x = secondElem hn),
        (Subtype.ext (by simp) :
          (lambdaTrans 2 le_rfl hn).1.unop (secondElem hn) = firstElem (by omega)), h1, h2]
  · rw [(Subtype.ext (by rw [coe_lambdaTrans_apply]; split_ifs <;> omega) :
      (lambdaTrans 2 le_rfl hn).1.unop x = x)]

/-- The generator set $C = \{\delta_i : 3 \le i \le n - 1\} \subseteq \mathsf{R}_1$. -/
def cGenSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = deltaTrans i hi3 hin}

lemma cGenSet_def (n : ℕ) :
    cGenSet n = {α | ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = deltaTrans i hi3 hin} := rfl

@[simp, grind =] lemma mem_cGenSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ cGenSet n ↔ ∃ (i : ℕ) (hi3 : 3 ≤ i) (hin : i ≤ n - 1), α = deltaTrans i hi3 hin := Iff.rfl

/-- Every element of `cGenSet n` belongs to $\mathsf{R}_1$ for $2 \le n$. -/
theorem cGenSet_subset_rightZeroDivisorSet_first {n : ℕ} (_hn : 2 ≤ n) :
    cGenSet n ⊆ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rintro _ ⟨i, hi3, hin, rfl⟩; exact deltaTrans_mem_rightZeroDivisorSet_first i hi3 hin

/-- Cardinality of $C$: $\lvert C \rvert = n - 3$. -/
theorem ncard_cGenSet (n : ℕ) : (cGenSet n).ncard = n - 3 := by
  rw [cGenSet_def, ncard_indexed_icc 1 3 (n - 1) deltaTrans
    (fun i j hi1 hi2 hj1 hj2 h ↦ (deltaTrans_eq_iff hi1 hi2 hj1 hj2).mp h)]; split_ifs <;> omega

/-- The generator set $F = \{\lambda_i : 2 \le i \le n\} \subseteq \mathsf{R}_1$. -/
def fGenSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n), α = lambdaTrans i hi2 hin}

lemma fGenSet_def (n : ℕ) :
    fGenSet n = {α | ∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n), α = lambdaTrans i hi2 hin} := rfl

@[simp, grind =] lemma mem_fGenSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ fGenSet n ↔ ∃ (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ n), α = lambdaTrans i hi2 hin := Iff.rfl

/-- Every element of `fGenSet n` belongs to $\mathsf{R}_1$ for $2 \le n$. -/
theorem fGenSet_subset_rightZeroDivisorSet_first {n : ℕ} (_hn : 2 ≤ n) :
    fGenSet n ⊆ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
  rintro _ ⟨i, hi2, hin, rfl⟩; exact lambdaTrans_mem_rightZeroDivisorSet_first i hi2 hin

/-- Cardinality of $F$: $\lvert F \rvert = n - 1$. -/
theorem ncard_fGenSet (n : ℕ) : (fGenSet n).ncard = n - 1 := by
  rw [fGenSet_def, ncard_indexed_icc 1 2 n lambdaTrans
    (fun i j hi1 hi2 hj1 hj2 h ↦ (lambdaTrans_eq_iff hi1 hi2 hj1 hj2).mp h)]; split_ifs <;> omega

/-- The sets $C$ and $F$ are disjoint for every $n$. -/
theorem disjoint_cGenSet_fGenSet (n : ℕ) : Disjoint (cGenSet n) (fGenSet n) := by
  rw [Set.disjoint_left]; rintro α ⟨i, hi3, hin, rfl⟩ ⟨j, hj2, hjn, h⟩
  have hcard := congrArg (fun β ↦ (imSet β).ncard) h
  rw [ncard_imSet_deltaTrans, ncard_imSet_lambdaTrans] at hcard; omega

private lemma imSet_eq_image_sdiff_firstElem {n : ℕ} (hn : 2 ≤ n) {α : OrderPreservingChain n}
    (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))) :
    imSet α = α.1.unop '' (Set.univ \ {firstElem (by omega : 1 ≤ n)}) := by
  obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff hn).mp hα; ext y; rw [mem_imSet_iff]
  change (∃ x, α.1.unop x = y) ↔ ∃ x ∈ Set.univ \ {firstElem (by omega : 1 ≤ n)}, α.1.unop x = y
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  rcases eq_firstElem_or_secondElem_le hn x with rfl | h2le
  · exact ⟨secondElem hn, ⟨Set.mem_univ _, (firstElem_lt_secondElem hn).ne'⟩, by rw [h2, ← h1, hx]⟩
  · exact ⟨x, ⟨Set.mem_univ x, fun h ↦ not_lt_of_ge (h ▸ h2le) (firstElem_lt_secondElem hn)⟩, hx⟩

/-- Every element of $\mathsf{R}_1$ ($2 \le n$) has image cardinality at most $n - 1$. -/
theorem ncard_imSet_le_pred_of_mem_rightZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))) :
    (imSet α).ncard ≤ n - 1 := by
  rw [imSet_eq_image_sdiff_firstElem hn hα]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (ncard_univ_sdiff_singleton _).le

private lemma injOn_sdiff_firstElem_of_ncard_imSet_eq_pred {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (hcard : (imSet α).ncard = n - 1) :
    Set.InjOn α.1.unop (Set.univ \ {firstElem (by omega : 1 ≤ n)}) :=
  Set.injOn_of_ncard_image_eq
    (by rw [← imSet_eq_image_sdiff_firstElem hn hα, hcard, ncard_univ_sdiff_singleton])
    (Set.toFinite _)

private lemma ker_eq_of_mem_rightZeroDivisorSet_first_of_ncard_eq_pred {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (hcard : (imSet α).ncard = n - 1) (x y : Chain n) :
    α.1.unop x = α.1.unop y ↔ (x.1 ≤ 2 ∧ y.1 ≤ 2) ∨ x = y := by
  obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff hn).mp hα
  have hinj := injOn_sdiff_firstElem_of_ncard_imSet_eq_pred hn hα hcard
  have hval_le2 : ∀ z : Chain n, z.1 ≤ 2 → α.1.unop z = firstElem (by omega) := fun z hz ↦ by
    have := z.2.1; rcases (by omega : z.1 = 1 ∨ z.1 = 2) with hz1 | hz2
    · exact (Subtype.ext hz1 : z = firstElem (by omega)) ▸ h1
    · exact (Subtype.ext hz2 : z = secondElem hn) ▸ h2
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · by_cases hx1 : x = firstElem (by omega)
    · by_cases hy1 : y = firstElem (by omega)
      · exact Or.inr (hx1.trans hy1.symm)
      · have hy2 : y = secondElem hn := hinj ⟨Set.mem_univ y, hy1⟩
          ⟨Set.mem_univ _, (firstElem_lt_secondElem hn).ne'⟩ (by rw [← hxy, hx1, h1, h2])
        exact Or.inl ⟨hx1 ▸ (by decide : (1 : ℕ) ≤ 2), hy2 ▸ le_rfl⟩
    · by_cases hy1 : y = firstElem (by omega)
      · have hx2 : x = secondElem hn := hinj ⟨Set.mem_univ x, hx1⟩
          ⟨Set.mem_univ _, (firstElem_lt_secondElem hn).ne'⟩ (by rw [hxy, hy1, h1, h2])
        exact Or.inl ⟨hx2 ▸ le_rfl, hy1 ▸ (by decide : (1 : ℕ) ≤ 2)⟩
      · exact Or.inr (hinj ⟨Set.mem_univ x, hx1⟩ ⟨Set.mem_univ y, hy1⟩ hxy)
  · rintro (⟨hx, hy⟩ | rfl) <;> [rw [hval_le2 x hx, hval_le2 y hy]; rfl]

/-- Uniqueness in $\mathsf{R}_1$: $\lambda_j$ is the unique element of $\mathsf{R}_1$ with image
$X_n \setminus \{j\}$ for $2 \le j \le n$. -/
theorem eq_lambdaTrans_of_mem_rightZeroDivisorSet_first_of_imSet_eq {n : ℕ}
    {α : OrderPreservingChain n} {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (him : imSet α = Set.univ \ {chainElem j (by omega) hjn}) : α = lambdaTrans j hj2 hjn := by
  have hn : 2 ≤ n := by omega
  have hcard : (imSet α).ncard = n - 1 := by rw [him, ncard_univ_sdiff_singleton]
  have hrange : Set.range α.1.unop = Set.range (lambdaTrans j hj2 hjn).1.unop := by
    rw [← imSet_eq_range, ← imSet_eq_range, him, imSet_lambdaTrans]
  refine Semigroup.orderPreserving_eq_of_range_eq_of_ker_eq hrange ?_
  ext x y; change α.1.unop x = α.1.unop y ↔
    (lambdaTrans j hj2 hjn).1.unop x = (lambdaTrans j hj2 hjn).1.unop y
  rw [ker_eq_of_mem_rightZeroDivisorSet_first_of_ncard_eq_pred hn hα hcard,
    ker_eq_of_mem_rightZeroDivisorSet_first_of_ncard_eq_pred hn
      (lambdaTrans_mem_rightZeroDivisorSet_first j hj2 hjn) (ncard_imSet_lambdaTrans j hj2 hjn)]

/-- Characterization of the top image-cardinality layer of $\mathsf{R}_1$:
$D_{n-1}(\mathsf{R}_1) = F$ for $2 \le n$. -/
theorem imageCardLayer_rightZeroDivisorSet_first_pred {n : ℕ} (hn : 2 ≤ n) :
    imageCardLayer (rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) = fGenSet n := by
  ext α; rw [mem_imageCardLayer_iff, mem_fGenSet_iff]; refine ⟨fun ⟨hα, hcard⟩ ↦ ?_, ?_⟩
  · have hdiff : (Set.univ \ imSet α).ncard = 1 := by
      rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), ncard_univ_chain_eq, hcard]; omega
    obtain ⟨j, hj⟩ := Set.ncard_eq_one.mp hdiff
    have him : imSet α = Set.univ \ {j} := by
      ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨fun hy hyj ↦ (hj ▸ Set.mem_singleton j).2 (hyj ▸ hy), fun hy ↦ ?_⟩
      by_contra hnot; exact hy (Set.mem_singleton_iff.mp (hj ▸ ⟨Set.mem_univ y, hnot⟩))
    have hj1 : j ≠ firstElem (by omega : 1 ≤ n) := fun hjeq ↦ by
      obtain ⟨h1, _⟩ := (mem_rightZeroDivisorSet_first_iff hn).mp hα
      have hmem : firstElem (by omega : 1 ≤ n) ∈ imSet α := ⟨firstElem (by omega), h1⟩
      rw [him, hjeq] at hmem; exact hmem.2 rfl
    have hj2 : 2 ≤ j.1 := by have := j.2.1; have : j.1 ≠ 1 := fun h ↦ hj1 (Subtype.ext h); omega
    refine ⟨j.1, hj2, j.2.2,
      eq_lambdaTrans_of_mem_rightZeroDivisorSet_first_of_imSet_eq hj2 j.2.2 hα ?_⟩
    rwa [show chainElem j.1 (by omega) j.2.2 = j from Subtype.ext rfl]
  · rintro ⟨i, hi2, hin, rfl⟩
    exact ⟨lambdaTrans_mem_rightZeroDivisorSet_first i hi2 hin, ncard_imSet_lambdaTrans i hi2 hin⟩

/-- Every element $\lambda_j \in F$ ($2 \le j \le n$) is undecomposable in $\mathsf{R}_1$. -/
theorem isUndecomposable_lambdaTrans_subtype {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (hj2 : 2 ≤ j)
    (hjn : j ≤ n) :
    IsUndecomposable (⟨lambdaTrans j hj2 hjn, (mem_rightZeroDivisorSubsemigroupFirst_iff hn).mpr
      (lambdaTrans_mem_rightZeroDivisorSet_first j hj2 hjn)⟩ :
      rightZeroDivisorSubsemigroupFirst hn) := by
  rw [isUndecomposable_iff]; intro a b hab
  have hsub : imSet (lambdaTrans j hj2 hjn) ⊆ imSet b.1 := by
    rw [show lambdaTrans j hj2 hjn = a.1 * b.1 from congrArg Subtype.val hab]
    exact imSet_mul_subset_right a.1 b.1
  have hb_mem : b.1 ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) :=
    (mem_rightZeroDivisorSubsemigroupFirst_iff hn).mp b.2
  have him_eq : imSet b.1 = imSet (lambdaTrans j hj2 hjn) :=
    (Set.eq_of_subset_of_ncard_le hsub (by
      rw [ncard_imSet_lambdaTrans]
      exact ncard_imSet_le_pred_of_mem_rightZeroDivisorSet_first hn hb_mem) (Set.toFinite _)).symm
  rw [imSet_lambdaTrans] at him_eq
  exact Or.inr (Subtype.ext
    (eq_lambdaTrans_of_mem_rightZeroDivisorSet_first_of_imSet_eq hj2 hjn hb_mem him_eq))

/-- For $n = 3$, $\mathsf{R}_1$ consists of the three transformations $\pi_1 = (1, 1, 1)$,
$\lambda_3 = (1, 1, 2)$, and $\lambda_2 = (1, 1, 3)$. -/
theorem rightZeroDivisorSet_first_three :
    rightZeroDivisorSet (firstElem (by decide : 1 ≤ 3)) =
      {constTrans (firstElem (by decide : 1 ≤ 3)),
        lambdaTrans 3 (by decide) (by decide), lambdaTrans 2 (by decide) (by decide)} := by
  ext α; rw [mem_rightZeroDivisorSet_first_iff (by decide : 2 ≤ 3), Set.mem_insert_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · let t : Chain 3 := thirdElem (by decide : 3 ≤ 3)
    have hv : ∀ x : Chain 3, (x.1 = 1 → (α.1.unop x).1 = 1) ∧ (x.1 = 2 → (α.1.unop x).1 = 1) ∧
        (x.1 = 3 → (α.1.unop x).1 = (α.1.unop t).1) := fun x ↦
      ⟨fun hx ↦ by rw [(Subtype.ext hx : x = firstElem (by decide)), h1]; rfl,
       fun hx ↦ by rw [(Subtype.ext hx : x = secondElem (by decide)), h2]; rfl,
       fun hx ↦ by rw [(Subtype.ext hx : x = t)]⟩
    have := (α.1.unop t).2.1; have := (α.1.unop t).2.2
    rcases (by omega : (α.1.unop t).1 = 1 ∨ (α.1.unop t).1 = 2 ∨ (α.1.unop t).1 = 3) with
      h3 | h3 | h3
    · exact Or.inl (eq_constTrans_iff.mpr fun x ↦ Subtype.ext (by
        have := x.2.1; have := x.2.2; have := hv x; simp only [coe_firstElem]; omega))
    · exact Or.inr (Or.inl (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_lambdaTrans_apply]; have := x.2.1; have := x.2.2; have := hv x
        split_ifs <;> omega)))
    · exact Or.inr (Or.inr (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_lambdaTrans_apply]; have := x.2.1; have := x.2.2; have := hv x
        split_ifs <;> omega)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact (mem_rightZeroDivisorSet_first_iff (by decide)).mp
        (lambdaTrans_mem_rightZeroDivisorSet_first 3 (by decide) (by decide))
    · exact (mem_rightZeroDivisorSet_first_iff (by decide)).mp
        (lambdaTrans_mem_rightZeroDivisorSet_first 2 (by decide) (by decide))

/-- Non-commutativity of $\mathsf{R}_1$ at $n = 3$: $\lambda_2 \lambda_3 = \lambda_3$ whereas
$\lambda_3 \lambda_2 = \pi_1 \ne \lambda_3$. -/
theorem not_comm_rightZeroDivisorSubsemigroupFirst_three :
    (lambdaTrans 2 (by decide) (by decide : 2 ≤ 3)) *
      (lambdaTrans 3 (by decide) (by decide : 3 ≤ 3)) ≠
    (lambdaTrans 3 (by decide) (by decide : 3 ≤ 3)) *
      (lambdaTrans 2 (by decide) (by decide : 2 ≤ 3)) := fun h ↦ by
  have hval := congrArg (fun α : OrderPreservingChain 3 ↦
    (α.1.unop (thirdElem (by decide : 3 ≤ 3))).1) h
  simp only [mul_apply_chain, coe_lambdaTrans_apply, coe_thirdElem] at hval; norm_num at hval

/-- For $n = 3$, the rank of $\mathsf{R}_1$ equals $2$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupFirst_three :
    semigroupRank (rightZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 3)) = 2 := by
  let u3 : rightZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 3) :=
    ⟨lambdaTrans 3 (by decide) (by decide), (mem_rightZeroDivisorSubsemigroupFirst_iff
      (by decide)).mpr (lambdaTrans_mem_rightZeroDivisorSet_first 3 (by decide) (by decide))⟩
  let u2 : rightZeroDivisorSubsemigroupFirst (by decide : 2 ≤ 3) :=
    ⟨lambdaTrans 2 (by decide) (by decide), (mem_rightZeroDivisorSubsemigroupFirst_iff
      (by decide)).mpr (lambdaTrans_mem_rightZeroDivisorSet_first 2 (by decide) (by decide))⟩
  have hne : u3 ≠ u2 := fun h ↦ by
    have := (lambdaTrans_eq_iff (n := 3) (by decide) (by decide) (by decide) (by decide)).mp
      (congrArg Subtype.val h); omega
  have hgen : IsGeneratingSet ({u3, u2} : Set _) :=
    isGeneratingSet_iff_forall_mem.mpr fun ⟨α, hα⟩ ↦ by
    rcases rightZeroDivisorSet_first_three ▸
      (mem_rightZeroDivisorSubsemigroupFirst_iff (by decide : 2 ≤ 3)).mp hα with rfl | rfl | rfl
    · have hsq : u3 * u3 = ⟨constTrans (firstElem (by decide : 1 ≤ 3)), hα⟩ :=
        Subtype.ext (orderPreservingChain_ext fun x ↦ Subtype.ext (by
          have := x.2.1; have := x.2.2; change ((u3.1 * u3.1).1.unop x).1 = 1
          rw [mul_apply_chain, coe_lambdaTrans_apply, coe_lambdaTrans_apply]
          repeat' split_ifs <;> omega))
      exact hsq ▸ mul_mem (Subsemigroup.subset_closure (Set.mem_insert u3 {u2}))
        (Subsemigroup.subset_closure (Set.mem_insert u3 {u2}))
    · exact Subsemigroup.subset_closure (Set.mem_insert u3 {u2})
    · exact Subsemigroup.subset_closure (Set.mem_insert_of_mem u3 rfl)
  refine (semigroupRank_eq_of_isGeneratingSet_of_forall_le hgen fun B hB ↦ ?_).trans
    (Set.ncard_pair hne)
  refine Set.ncard_le_ncard ?_ (Set.toFinite B); rintro x (rfl | rfl) <;>
    [exact (isUndecomposable_lambdaTrans_subtype (by decide) 3 (by decide) (by decide)
      ).mem_of_isGeneratingSet hB;
     exact (isUndecomposable_lambdaTrans_subtype (by decide) 2 (by decide) (by decide)
      ).mem_of_isGeneratingSet hB]

/-- For $n = 3$, the rank of $\mathsf{R}_3$ equals $2$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupLast_three :
    semigroupRank (rightZeroDivisorSubsemigroupLast (by decide : 2 ≤ 3)) = 2 := by
  rw [← semigroupRank_rightZeroDivisorSubsemigroupFirst_eq_last (by decide : 2 ≤ 3),
    semigroupRank_rightZeroDivisorSubsemigroupFirst_three]

/-! ### 2. Idempotents $\theta_i$, Generating Set $G_n$, and Gomes–Howie Rank of $\mathcal{O}_n$ -/

/-- The idempotent $\theta_i \in \mathcal{O}_n$ ($1 \le i \le n - 1$) sending $i \mapsto i + 1$
and fixing every $x \ne i$. -/
def thetaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x = i then i + 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y _ _ hxy ↦ by split_ifs <;> omega)

lemma thetaTrans_def {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) (x : Chain n) :
    ((thetaTrans i hi1 hin).1.unop x).1 = if x.1 = i then i + 1 else x.1 := rfl

@[simp, grind =] lemma coe_thetaTrans_apply {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) : ((thetaTrans i hi1 hin).1.unop x).1 = if x.1 = i then i + 1 else x.1 := rfl

/-- Fixed-point set of $\theta_i$: $\mathrm{Fix}(\theta_i) = X_n \setminus \{i\}$. -/
theorem fixSet_thetaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    fixSet (thetaTrans i hi1 hin) = Set.univ \ {chainElem i hi1 (by omega)} := by
  ext x; rw [mem_fixSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ⟨Set.mem_univ x, fun h ↦ ?_⟩, fun ⟨_, hx⟩ ↦ Subtype.ext ?_⟩
  · have hval := congrArg Subtype.val hx
    rw [h, coe_thetaTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega
  · have hne : x.1 ≠ i := fun h ↦ hx (Subtype.ext h)
    rw [coe_thetaTrans_apply]; split_ifs <;> omega

/-- Every $\theta_i$ ($1 \le i \le n - 1$) is an idempotent in $\mathcal{O}_n$. -/
theorem isIdempotentElem_thetaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    IsIdempotentElem (thetaTrans i hi1 hin) :=
  orderPreservingChain_ext fun x ↦ Subtype.ext (by
    change ((thetaTrans i hi1 hin).1.unop ((thetaTrans i hi1 hin).1.unop x)).1 =
      ((thetaTrans i hi1 hin).1.unop x).1
    rw [coe_thetaTrans_apply, coe_thetaTrans_apply]; split_ifs <;> omega)

/-- Every $\theta_i$ ($1 \le i \le n - 1$) is order-increasing. -/
theorem isOrderIncreasing_thetaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    IsOrderIncreasing (thetaTrans i hi1 hin) :=
  isOrderIncreasing_iff.mpr fun x ↦ by
    change x.1 ≤ ((thetaTrans i hi1 hin).1.unop x).1; rw [coe_thetaTrans_apply]; split_ifs <;> omega

/-- Image set of $\theta_i$: $\mathrm{Im}(\theta_i) = X_n \setminus \{i\}$. -/
theorem imSet_thetaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    imSet (thetaTrans i hi1 hin) = Set.univ \ {chainElem i hi1 (by omega)} := by
  ext y; rw [mem_imSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Set.mem_univ y, fun hy ↦ ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val hx
    rw [hy, coe_thetaTrans_apply, coe_chainElem] at hval; split_ifs at hval <;> omega
  · have hne : y.1 ≠ i := fun h ↦ hy (Subtype.ext h)
    exact ⟨y, Subtype.ext (by rw [coe_thetaTrans_apply]; split_ifs <;> omega)⟩

/-- Gomes and Howie's generating set $G_n = \{\theta_1, \ldots, \theta_{n-1}, \lambda_n, 1_n\}$ of
$\mathcal{O}_n$ for $2 \le n$. -/
def gomesHowieGenSet {n : ℕ} (hn : 2 ≤ n) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = thetaTrans i hi1 hin} ∪
    {lambdaTrans n hn le_rfl, 1}

lemma gomesHowieGenSet_def {n : ℕ} (hn : 2 ≤ n) :
    gomesHowieGenSet hn =
      {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = thetaTrans i hi1 hin} ∪
        {lambdaTrans n hn le_rfl, 1} := rfl

@[simp, grind =] lemma mem_gomesHowieGenSet_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ gomesHowieGenSet hn ↔
      (∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = thetaTrans i hi1 hin) ∨
        α = lambdaTrans n hn le_rfl ∨ α = 1 := by
  rw [gomesHowieGenSet_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Cardinality of $G_n$: $\lvert G_n \rvert = n + 1$ for $2 \le n$. -/
theorem ncard_gomesHowieGenSet {n : ℕ} (hn : 2 ≤ n) : (gomesHowieGenSet hn).ncard = n + 1 := by
  let T : Set (OrderPreservingChain n) :=
    {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = thetaTrans i hi1 hin}
  have hT_card : T.ncard = n - 1 := by
    rw [ncard_indexed_icc 1 1 (n - 1) thetaTrans (fun i j hi1 hi2 hj1 hj2 h ↦ by
      have him := congrArg imSet h; rw [imSet_thetaTrans, imSet_thetaTrans] at him
      exact congrArg Subtype.val (eq_of_univ_sdiff_singleton_eq (n := n) him))]; split_ifs <;> omega
  have hl_ne_one : lambdaTrans n hn le_rfl ≠ (1 : OrderPreservingChain n) := fun h ↦ by
    have := congrArg (fun α ↦ (imSet α).ncard) h
    rw [ncard_imSet_lambdaTrans, imSet_one, ncard_univ_chain_eq] at this; omega
  have hdisj : Disjoint T ({lambdaTrans n hn le_rfl, 1} : Set (OrderPreservingChain n)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, hi1, hin, rfl⟩ (h | h)
    · have him := congrArg imSet h; rw [imSet_thetaTrans, imSet_lambdaTrans] at him
      have := congrArg Subtype.val (eq_of_univ_sdiff_singleton_eq (n := n) him)
      simp only [coe_chainElem] at this; omega
    · have hcard := congrArg (fun α ↦ (imSet α).ncard) h
      rw [imSet_thetaTrans, ncard_univ_sdiff_singleton, imSet_one, ncard_univ_chain_eq] at hcard
      omega
  rw [gomesHowieGenSet_def, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hT_card, Set.ncard_pair hl_ne_one]; omega

private def betaPrefixUp {n : ℕ} (i : ℕ) (_hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ i then x + 1 else x)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y _ _ hxy ↦ by split_ifs <;> omega)

private def gammaSuffixDown {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (_hin : i ≤ n - 1) :
    OrderPreservingChain n :=
  mkChainTrans (fun x ↦ if x ≤ i then x else x - 1)
    (fun x hx1 hxn ↦ by split_ifs <;> omega) (fun x y _ _ hxy ↦ by split_ifs <;> omega)

private lemma betaPrefixUp_mem_closure_gomesHowie {n : ℕ} (hn : 2 ≤ n) :
    ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      betaPrefixUp i hi1 hin ∈ Subsemigroup.closure (gomesHowieGenSet hn) := by
  intro i; induction i with
  | zero => intro hi1; omega
  | succ k ih =>
    intro hk1 hkn; by_cases hk0 : k = 0
    · subst hk0
      have heq : betaPrefixUp 1 hk1 hkn = thetaTrans 1 le_rfl hkn :=
        orderPreservingChain_ext fun x ↦ Subtype.ext (by
          simp only [betaPrefixUp, coe_mkChainTrans_apply, coe_thetaTrans_apply]
          have := x.2.1; split_ifs <;> omega)
      exact heq ▸ Subsemigroup.subset_closure
        ((mem_gomesHowieGenSet_iff hn).mpr (Or.inl ⟨1, le_rfl, hkn, rfl⟩))
    · have hk_ge1 : 1 ≤ k := by omega
      have hmul : thetaTrans (k + 1) hk1 hkn * betaPrefixUp k hk_ge1 (by omega) =
          betaPrefixUp (k + 1) hk1 hkn :=
        orderPreservingChain_ext fun x ↦ Subtype.ext (by
          simp only [mul_apply_chain, betaPrefixUp, coe_mkChainTrans_apply, coe_thetaTrans_apply]
          split_ifs <;> omega)
      exact hmul ▸ mul_mem (Subsemigroup.subset_closure
        ((mem_gomesHowieGenSet_iff hn).mpr (Or.inl ⟨k + 1, hk1, hkn, rfl⟩))) (ih hk_ge1 (by omega))

private lemma gammaSuffixDown_mem_closure_gomesHowie {n : ℕ} (hn : 2 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    gammaSuffixDown i hi1 hin ∈ Subsemigroup.closure (gomesHowieGenSet hn) := by
  have hmul : betaPrefixUp i hi1 hin * lambdaTrans n hn le_rfl = gammaSuffixDown i hi1 hin :=
    orderPreservingChain_ext fun x ↦ Subtype.ext (by
      simp only [mul_apply_chain, coe_lambdaTrans_apply, betaPrefixUp, gammaSuffixDown,
        coe_mkChainTrans_apply]; have := x.2.1; have := x.2.2; split_ifs <;> omega)
  exact hmul ▸ mul_mem (betaPrefixUp_mem_closure_gomesHowie hn i hi1 hin)
    (Subsemigroup.subset_closure ((mem_gomesHowieGenSet_iff hn).mpr (Or.inr (Or.inl rfl))))

private def chainValSum {n : ℕ} (α : OrderPreservingChain n) : ℕ := ∑ x : Chain n, (α.1.unop x).1

private lemma chainValSum_eq_sum_Icc {n : ℕ} (α : OrderPreservingChain n) :
    chainValSum α = ∑ k ∈ Finset.Icc 1 n, evalChainNat α k :=
  Finset.sum_bij (fun (x : Chain n) _ ↦ x.1) (fun x _ ↦ Finset.mem_Icc.mpr ⟨x.2.1, x.2.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_Icc.mp hk⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ (evalChainNat_coe α x).symm)

private lemma chainValSum_le_sq {n : ℕ} (α : OrderPreservingChain n) : chainValSum α ≤ n * n := by
  calc chainValSum α ≤ ∑ _x : Chain n, n := Finset.sum_le_sum fun x _ ↦ (α.1.unop x).2.2
    _ = n * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_chain]

private lemma mem_closure_gomesHowie_of_isOrderIncreasing {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) (ψ : OrderPreservingChain n),
      IsOrderIncreasing ψ → chainValSum ψ ≤ m → ψ ∈ Subsemigroup.closure (gomesHowieGenSet hn) := by
  classical
  intro m; induction m with
  | zero =>
    intro ψ _ hm
    have hpos : 0 < chainValSum ψ := Finset.sum_pos (f := fun x : Chain n ↦ (ψ.1.unop x).1)
      (fun x _ ↦ (ψ.1.unop x).2.1) ⟨firstElem (by omega), Finset.mem_univ _⟩
    omega
  | succ m ih =>
    intro ψ hinc hm; by_cases h1 : ψ = 1
    · exact h1 ▸ Subsemigroup.subset_closure
        ((mem_gomesHowieGenSet_iff hn).mpr (Or.inr (Or.inr rfl)))
    · have hnot_univ : imSet ψ ≠ Set.univ := fun huniv ↦ h1
        (ncard_imSet_eq_iff_eq_one.mp (by rw [huniv, ncard_univ_chain_eq]))
      let S : Finset (Chain n) := Finset.univ.filter (fun z ↦ z ∉ imSet ψ)
      have hSne : S.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        refine hnot_univ (Set.eq_univ_iff_forall.mpr fun z ↦ ?_); by_contra hz
        exact Finset.notMem_empty z (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
      let i : Chain n := S.max' hSne
      have hi_not : i ∉ imSet ψ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hlast_mem : lastElem (by omega : 1 ≤ n) ∈ imSet ψ :=
        ⟨lastElem (by omega), le_antisymm (le_lastElem (by omega) _)
          (isOrderIncreasing_iff.mp hinc (lastElem (by omega)))⟩
      have hi_lt_n : i.1 ≤ n - 1 := by
        have := i.2.2; have : i ≠ lastElem (by omega : 1 ≤ n) := fun h ↦ hi_not (h ▸ hlast_mem)
        have : i.1 ≠ n := fun h ↦ this (Subtype.ext h); omega
      let ip1 : Chain n := chainElem (i.1 + 1) (by omega) (by omega)
      have hip1_mem : ip1 ∈ imSet ψ := by
        by_contra hnot
        have hle := Finset.le_max' S ip1 (Finset.mem_filter.mpr ⟨Finset.mem_univ ip1, hnot⟩)
        change i.1 + 1 ≤ i.1 at hle; omega
      obtain ⟨w, hw⟩ := hip1_mem
      have hex_le_i : ∃ x₀ : Chain n, x₀.1 ≤ i.1 ∧ (ψ.1.unop x₀).1 = i.1 + 1 := by
        have hw_le : w.1 ≤ (ψ.1.unop w).1 := isOrderIncreasing_iff.mp hinc w
        have hw_val : (ψ.1.unop w).1 = i.1 + 1 := congrArg Subtype.val hw
        by_cases hwi : w.1 ≤ i.1
        · exact ⟨w, hwi, hw_val⟩
        · have hweq : w = ip1 := Subtype.ext (by simp only [ip1, coe_chainElem]; omega)
          have hi_le : i.1 ≤ (ψ.1.unop i).1 := isOrderIncreasing_iff.mp hinc i
          have hi_ne : (ψ.1.unop i).1 ≠ i.1 := fun h ↦ hi_not ⟨i, Subtype.ext h⟩
          have hi_ub : (ψ.1.unop i).1 ≤ (ψ.1.unop ip1).1 := ψ.2 (by change i.1 ≤ i.1 + 1; omega)
          rw [← hweq, hw_val] at hi_ub; exact ⟨i, le_rfl, by omega⟩
      obtain ⟨x₀, hx₀_le, hx₀_val⟩ := hex_le_i
      let ψ' : OrderPreservingChain n := mkChainTrans
        (fun k ↦ if k ≤ i.1 ∧ evalChainNat ψ k = i.1 + 1 then i.1 else evalChainNat ψ k)
          (fun k hk1 hkn ↦ by
            have := i.2.1; have := i.2.2; have := evalChainNat_bounds ψ hk1 hkn
            split_ifs <;> omega)
          (fun u v hu1 hvn huv ↦ by
            have := evalChainNat_mono ψ hu1 hvn huv
            have hvi : v ≤ evalChainNat ψ v := by
              rw [evalChainNat_eq ψ (by omega) hvn]
              exact isOrderIncreasing_iff.mp hinc (chainElem v (by omega) hvn)
            split_ifs <;> omega)
      have hψ'_inc : IsOrderIncreasing ψ' := isOrderIncreasing_iff.mpr fun x ↦ by
        change x.1 ≤ (ψ'.1.unop x).1; simp only [ψ', coe_mkChainTrans_apply, evalChainNat_coe]
        have := isOrderIncreasing_iff.mp hinc x; split_ifs <;> omega
      have hψ'_lt : chainValSum ψ' < chainValSum ψ :=
        Finset.sum_lt_sum (fun x _ ↦ by
            simp only [ψ', coe_mkChainTrans_apply, evalChainNat_coe]; split_ifs <;> omega)
          ⟨x₀, Finset.mem_univ x₀,
            by simp only [ψ', coe_mkChainTrans_apply, evalChainNat_coe]; split_ifs <;> omega⟩
      have hprod : ψ' * thetaTrans i.1 i.2.1 hi_lt_n = ψ :=
        orderPreservingChain_ext fun x ↦ Subtype.ext (by
          simp only [mul_apply_chain, coe_thetaTrans_apply, ψ', coe_mkChainTrans_apply,
            evalChainNat_coe]
          have hne_i : (ψ.1.unop x).1 ≠ i.1 := fun h ↦ hi_not ⟨x, Subtype.ext h⟩
          split_ifs <;> omega)
      exact hprod ▸ mul_mem (ih ψ' hψ'_inc (by omega))
        (Subsemigroup.subset_closure
          ((mem_gomesHowieGenSet_iff hn).mpr (Or.inl ⟨i.1, i.2.1, hi_lt_n, rfl⟩)))

/-- Generation part of Gomes and Howie's theorem: $G_n$ generates $\mathcal{O}_n$ for $2 \le n$. -/
theorem isGeneratingSet_gomesHowieGenSet {n : ℕ} (hn : 2 ≤ n) :
    IsGeneratingSet (gomesHowieGenSet hn) := by
  rw [isGeneratingSet_iff_forall_mem]
  have hmain : ∀ (d : ℕ) (α : OrderPreservingChain n),
      n * n - chainValSum α ≤ d → α ∈ Subsemigroup.closure (gomesHowieGenSet hn) := by
    intro d; induction d with
    | zero =>
      intro α hd
      have hinc : IsOrderIncreasing α := isOrderIncreasing_iff.mpr fun x ↦ by
        by_contra! hlt; change (α.1.unop x).1 < x.1 at hlt
        have hsum_lt : chainValSum α < n * n := by
          calc chainValSum α < ∑ _y : Chain n, n := Finset.sum_lt_sum
                (fun y _ ↦ (α.1.unop y).2.2) ⟨x, Finset.mem_univ x, lt_of_lt_of_le hlt x.2.2⟩
            _ = n * n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_chain]
        omega
      exact mem_closure_gomesHowie_of_isOrderIncreasing hn (chainValSum α) α hinc le_rfl
    | succ d ih =>
      intro α hd
      by_cases hex : ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
          α.1.unop (chainElem i hi1 (by omega)) =
            α.1.unop (chainElem (i + 1) (by omega) (by omega)) ∧
          (α.1.unop (chainElem (i + 1) (by omega) (by omega))).1 < n
      · obtain ⟨i, hi1, hin, hcoll, hlt_n⟩ := hex
        have hev_coll : evalChainNat α i = evalChainNat α (i + 1) := by
          rw [evalChainNat_eq α hi1 (by omega), evalChainNat_eq α (by omega) (by omega), hcoll]
        have hev_lt_n : evalChainNat α (i + 1) < n := by
          rwa [evalChainNat_eq α (by omega) (by omega)]
        let α' : OrderPreservingChain n :=
          mkChainTrans
            (fun y ↦ if y ≤ i then evalChainNat α y
              else if y ≤ n - 1 then evalChainNat α (y + 1) else n)
            (fun y hy1 hyn ↦ by
              split_ifs with h1 h2
              · exact evalChainNat_bounds α hy1 hyn
              · exact evalChainNat_bounds α (by omega) (by omega)
              · omega)
            (fun u v hu1 hvn huv ↦ by
              split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
              · exact evalChainNat_mono α hu1 hvn huv
              · have := evalChainNat_mono α hu1 (by omega) h1
                have := evalChainNat_mono α (u := i + 1) (v := v + 1) (by omega) (by omega)
                  (by omega)
                omega
              · exact (evalChainNat_bounds α hu1 (by omega)).2
              · exact evalChainNat_mono α (by omega) (by omega) (by omega)
              · exact (evalChainNat_bounds α (by omega) (by omega)).2)
        have hprod : gammaSuffixDown i hi1 hin * α' = α :=
          orderPreservingChain_ext fun x ↦ Subtype.ext (by
            simp only [mul_apply_chain, α', gammaSuffixDown, coe_mkChainTrans_apply,
              ← evalChainNat_coe α x]
            have := x.2.1; have := x.2.2; split_ifs with h1 h2 h3
            · rfl
            · rw [(by omega : x.1 - 1 = i), (by omega : x.1 = i + 1), hev_coll]
            · rw [(by omega : x.1 - 1 + 1 = x.1)]
            · omega)
        have hsum_gt : chainValSum α < chainValSum α' := by
          rw [chainValSum_eq_sum_Icc α, chainValSum_eq_sum_Icc α']
          have hbij : ∑ k ∈ Finset.Icc 1 n, evalChainNat α k =
              ∑ y ∈ Finset.Icc 1 n,
                evalChainNat α (if y ≤ i then y else if y ≤ n - 1 then y + 1 else i + 1) :=
            (Finset.sum_bij (fun y _ ↦ if y ≤ i then y else if y ≤ n - 1 then y + 1 else i + 1)
              (fun y hy ↦ by rw [Finset.mem_Icc] at hy ⊢; split_ifs <;> omega)
              (fun u hu v hv heq ↦ by rw [Finset.mem_Icc] at hu hv; split_ifs at heq <;> omega)
              (fun k hk ↦ ⟨if k ≤ i then k else if k = i + 1 then n else k - 1,
                by rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega,
                by rw [Finset.mem_Icc] at hk; repeat' split_ifs <;> omega⟩)
              (fun _ _ ↦ rfl)).symm
          rw [hbij]
          refine Finset.sum_lt_sum (fun y hy ↦ ?_) ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
          · rw [Finset.mem_Icc] at hy
            rw [evalChainNat_eq α' hy.1 hy.2, coe_mkChainTrans_apply, coe_chainElem]
            split_ifs with h1 h2
            · exact le_rfl
            · exact le_rfl
            · exact (evalChainNat_bounds α (by omega) (by omega)).2
          · rw [evalChainNat_eq α' (by omega) le_rfl, coe_mkChainTrans_apply, coe_chainElem]
            split_ifs <;> omega
        have := chainValSum_le_sq α'
        exact hprod ▸ mul_mem (gammaSuffixDown_mem_closure_gomesHowie hn i hi1 hin)
          (ih α' (by omega))
      · push Not at hex
        have hinc : IsOrderIncreasing α := by
          rw [isOrderIncreasing_iff]
          have hstep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
              k ≤ (α.1.unop (chainElem k hk1 hkn)).1 := by
            intro k; induction k with
            | zero => intro hk1; omega
            | succ m ihm =>
              intro hm1 hmn; by_cases hm0 : m = 0
              · subst hm0; exact (α.1.unop _).2.1
              · have hm_ge1 : 1 ≤ m := by omega
                have := ihm hm_ge1 (by omega)
                have hmono : (α.1.unop (chainElem m hm_ge1 (by omega))).1 ≤
                    (α.1.unop (chainElem (m + 1) hm1 hmn)).1 := α.2 (by change m ≤ m + 1; omega)
                rcases eq_or_lt_of_le hmono with heq | hlt
                · have := hex m hm_ge1 (by omega) (Subtype.ext heq); omega
                · omega
          intro x; change x.1 ≤ (α.1.unop x).1
          simpa only [show chainElem x.1 x.2.1 x.2.2 = x from Subtype.ext rfl] using
            hstep x.1 x.2.1 x.2.2
        exact mem_closure_gomesHowie_of_isOrderIncreasing hn (chainValSum α) α hinc le_rfl
  exact fun α ↦ hmain (n * n - chainValSum α) α le_rfl

/-- The identity transformation `1 : OrderPreservingChain n` is undecomposable. -/
theorem isUndecomposable_one_orderPreservingChain (n : ℕ) :
    IsUndecomposable (1 : OrderPreservingChain n) :=
  isUndecomposable_iff.mpr fun _ _ h ↦ Or.inl (mul_eq_one_iff.mp h.symm).1

/-- Gomes and Howie's theorem: $G_n$ is a minimal generating set of $\mathcal{O}_n$ for $2 \le n$.
-/
theorem isMinimalGeneratingSet_gomesHowieGenSet {n : ℕ} (hn : 2 ≤ n) :
    IsMinimalGeneratingSet (gomesHowieGenSet hn) := by
  refine isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le
    (isGeneratingSet_gomesHowieGenSet hn) fun A hA ↦ ?_
  classical
  rw [ncard_gomesHowieGenSet hn]
  have hone : (1 : OrderPreservingChain n) ∈ A :=
    (isUndecomposable_one_orderPreservingChain n).mem_of_isGeneratingSet hA
  let M : Subsemigroup (OrderPreservingChain n) :=
    { carrier := {x | x = 1 ∨ ∃ b ∈ A \ {1}, imSet x ⊆ imSet b}
      mul_mem' := fun {x y} hx hy ↦ by
        rcases hy with rfl | ⟨b, hb, hyb⟩
        · rwa [mul_one]
        · exact Or.inr ⟨b, hb, (imSet_mul_subset_right x y).trans hyb⟩ }
  have htop : ∀ x : OrderPreservingChain n, x ∈ M := fun x ↦
    (Subsemigroup.closure_le.mpr fun a ha ↦
      if ha1 : a = 1 then Or.inl ha1 else Or.inr ⟨a, ⟨ha, ha1⟩, Set.Subset.rfl⟩)
      (isGeneratingSet_iff_forall_mem.mp hA x)
  have hex : ∀ j : Chain n, ∃ b ∈ A \ {1}, imSet b = Set.univ \ {j} := fun j ↦ by
    let τ : OrderPreservingChain n :=
      if hj1 : j.1 = 1 then thetaTrans 1 le_rfl (by omega)
      else lambdaTrans j.1 (by have := j.2.1; omega) j.2.2
    have hτ_im : imSet τ = Set.univ \ {j} := by
      dsimp only [τ]; split_ifs with hj1
      · rw [imSet_thetaTrans, show chainElem 1 le_rfl (by omega : 1 ≤ n) = j from
          Subtype.ext hj1.symm]
      · rw [imSet_lambdaTrans, show chainElem j.1 (by have := j.2.1; omega) j.2.2 = j from
          Subtype.ext rfl]
    have hτ_ne1 : τ ≠ 1 := fun h ↦ by
      have hcard := congrArg (fun α ↦ (imSet α).ncard) h
      rw [hτ_im, ncard_univ_sdiff_singleton, imSet_one, ncard_univ_chain_eq] at hcard; omega
    rcases htop τ with h1 | ⟨b, hb, hsub⟩
    · exact False.elim (hτ_ne1 h1)
    · rw [hτ_im] at hsub
      have hb_lt : (imSet b).ncard ≤ n - 1 := by
        have := ncard_imSet_le b
        have : (imSet b).ncard ≠ n := fun hc ↦ hb.2 (ncard_imSet_eq_iff_eq_one.mp hc); omega
      refine ⟨b, hb, (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm⟩
      rwa [ncard_univ_sdiff_singleton]
  let pick : Chain n → OrderPreservingChain n := fun j ↦ Classical.choose (hex j)
  have hpick_inj : Function.Injective pick := fun j₁ j₂ h ↦ by
    have him := congrArg imSet h
    rw [(Classical.choose_spec (hex j₁)).2, (Classical.choose_spec (hex j₂)).2] at him
    exact eq_of_univ_sdiff_singleton_eq him
  have hge_n : n ≤ (A \ {1}).ncard := by
    calc n = (pick '' Set.univ).ncard := by
          rw [Set.ncard_image_of_injective _ hpick_inj, ncard_univ_chain_eq]
      _ ≤ (A \ {1}).ncard := Set.ncard_le_ncard
          (by rintro _ ⟨j, _, rfl⟩; exact (Classical.choose_spec (hex j)).1) (Set.toFinite _)
  have hnot1 : (1 : OrderPreservingChain n) ∉ A \ {1} := fun h ↦ h.2 rfl
  rw [← Set.insert_sdiff_self_of_mem hone, Set.ncard_insert_of_notMem hnot1 (Set.toFinite _)]; omega

/-- Gomes and Howie's rank formula: $\mathrm{rank}(\mathcal{O}_n) = n + 1$ for $2 \le n$. -/
theorem semigroupRank_orderPreservingChain {n : ℕ} (hn : 2 ≤ n) :
    semigroupRank (OrderPreservingChain n) = n + 1 := by
  rw [← (isMinimalGeneratingSet_gomesHowieGenSet hn).2, ncard_gomesHowieGenSet hn]

/-! ### 3. Subsemigroup $\mathsf{R}_1^*$ and Isomorphism with $\mathcal{O}_{n-2}$ -/

/-- The subsemigroup $\mathsf{R}_1^* = \{\alpha \in \mathsf{R}_1 : 3 \le 3\alpha\}$ ($4 \le n$). -/
def rOneStarSubsemigroup {n : ℕ} (hn : 4 ≤ n) : Subsemigroup (OrderPreservingChain n) where
  carrier := {α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
    thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))}
  mul_mem' := by
    intro α β hα hβ; refine ⟨(rightZeroDivisorSubsemigroupFirst (by omega)).mul_mem hα.1 hβ.1, ?_⟩
    rw [mul_apply_chain]; exact hβ.2.trans (β.2 hα.2)

lemma rOneStarSubsemigroup_def {n : ℕ} (hn : 4 ≤ n) :
    (rOneStarSubsemigroup hn : Set (OrderPreservingChain n)) =
      {α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))} := rfl

@[simp, grind =] lemma coe_rOneStarSubsemigroup {n : ℕ} (hn : 4 ≤ n) :
    (rOneStarSubsemigroup hn : Set (OrderPreservingChain n)) =
      {α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) |
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n))} := rfl

@[simp, grind =] lemma mem_rOneStarSubsemigroup_iff {n : ℕ} (hn : 4 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ rOneStarSubsemigroup hn ↔
      α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∧
        thirdElem (by omega : 3 ≤ n) ≤ α.1.unop (thirdElem (by omega : 3 ≤ n)) := Iff.rfl

/-- Pointwise evaluation characterization of membership in $\mathsf{R}_1^*$ for $4 \le n$. -/
theorem mem_rOneStarSubsemigroup_iff_apply {n : ℕ} (hn : 4 ≤ n) {α : OrderPreservingChain n} :
    α ∈ rOneStarSubsemigroup hn ↔
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (secondElem (by omega : 2 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        3 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 := by
  rw [mem_rOneStarSubsemigroup_iff, mem_rightZeroDivisorSet_first_iff (by omega : 2 ≤ n)]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- Every $\delta_i$ ($3 \le i \le n - 1$) belongs to $\mathsf{R}_1^*$. -/
theorem deltaTrans_mem_rOneStarSubsemigroup {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (hi3 : 3 ≤ i)
    (hin : i ≤ n - 1) : deltaTrans i hi3 hin ∈ rOneStarSubsemigroup hn :=
  ⟨deltaTrans_mem_rightZeroDivisorSet_first i hi3 hin, by
    change 3 ≤ ((deltaTrans i hi3 hin).1.unop (thirdElem (by omega : 3 ≤ n))).1
    rw [coe_deltaTrans_apply, coe_thirdElem]; split_ifs <;> omega⟩

/-- Shift isomorphism $\phi : \mathsf{R}_1^* \simeq^* \mathcal{O}_{n-2}$ ($4 \le n$) sending
$\alpha \in \mathsf{R}_1^*$ to $x \mapsto (x + 2)\alpha - 2$. -/
def rOneStarMulEquiv {n : ℕ} (hn : 4 ≤ n) :
    rOneStarSubsemigroup hn ≃* OrderPreservingChain (n - 2) where
  toFun α :=
    mkChainTrans (fun x ↦ evalChainNat α.1 (x + 2) - 2)
      (fun x _ _ ↦ by
        have h3 : 3 ≤ evalChainNat α.1 3 := by
          rw [evalChainNat_eq α.1 (by omega) (by omega)]
          exact ((mem_rOneStarSubsemigroup_iff hn).mp α.2).2
        have := evalChainNat_mono α.1 (u := 3) (v := x + 2) (by omega) (by omega) (by omega)
        have := evalChainNat_bounds α.1 (k := x + 2) (by omega) (by omega); omega)
      (fun u v _ _ huv ↦ by
        have := evalChainNat_mono α.1 (u := u + 2) (v := v + 2) (by omega) (by omega) (by omega)
        omega)
  invFun β :=
    ⟨mkChainTrans (fun y ↦ if y ≤ 2 then 1 else evalChainNat β (y - 2) + 2)
        (fun y _ hyn ↦ by
          split_ifs with h
          · omega
          · have := evalChainNat_bounds β (k := y - 2) (by omega) (by omega); omega)
        (fun u v _ _ huv ↦ by
          split_ifs with h1 h2 h2 <;> try omega
          have := evalChainNat_mono β (u := u - 2) (v := v - 2) (by omega) (by omega) (by omega)
          omega),
      (mem_rOneStarSubsemigroup_iff_apply hn).mpr
        ⟨Subtype.ext (by simp), Subtype.ext (by simp), by
          simp only [coe_mkChainTrans_apply, coe_thirdElem]; norm_num
          exact (evalChainNat_bounds β (k := 1) le_rfl (by omega)).1⟩⟩
  left_inv := by
    intro α; obtain ⟨h1, h2, h3⟩ := (mem_rOneStarSubsemigroup_iff_apply hn).mp α.2
    refine Subtype.ext (orderPreservingChain_ext fun y ↦ Subtype.ext ?_)
    simp only [coe_mkChainTrans_apply]; split_ifs with hy
    · have := y.2.1; rcases (by omega : y.1 = 1 ∨ y.1 = 2) with hy1 | hy2
      · rw [(Subtype.ext hy1 : y = firstElem (by omega : 1 ≤ n)), h1]; rfl
      · rw [(Subtype.ext hy2 : y = secondElem (by omega : 2 ≤ n)), h2]; rfl
    · rw [evalChainNat_eq _ (by omega) (by have := y.2.2; omega), coe_mkChainTrans_apply,
        coe_chainElem, (by omega : y.1 - 2 + 2 = y.1), evalChainNat_coe]
      have : 3 ≤ (α.1.1.unop y).1 := h3.trans (α.1.2 (by change 3 ≤ y.1; omega)); omega
  right_inv := by
    intro β; refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
    simp only [coe_mkChainTrans_apply]; have := x.2.1; have := x.2.2
    rw [evalChainNat_eq _ (by omega) (by omega), coe_mkChainTrans_apply, coe_chainElem]
    split_ifs with h
    · omega
    · rw [(by omega : x.1 + 2 - 2 = x.1), evalChainNat_coe]; omega
  map_mul' := by
    intro α₁ α₂; refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
    rw [mul_apply_chain]; simp only [coe_mkChainTrans_apply]; have := x.2.1; have := x.2.2
    have h3 : 3 ≤ evalChainNat α₁.1 3 := by
      rw [evalChainNat_eq α₁.1 (by omega) (by omega)]
      exact ((mem_rOneStarSubsemigroup_iff hn).mp α₁.2).2
    have hge3 : 3 ≤ evalChainNat α₁.1 (x.1 + 2) :=
      h3.trans (evalChainNat_mono α₁.1 (by omega) (by omega) (by omega))
    rw [(by omega : evalChainNat α₁.1 (x.1 + 2) - 2 + 2 = evalChainNat α₁.1 (x.1 + 2)),
      MulMemClass.coe_mul, evalChainNat_eq (α₁.1 * α₂.1) (by omega) (by omega),
      mul_apply_chain, ← evalChainNat_coe α₂.1, evalChainNat_eq α₁.1 (by omega) (by omega)]

lemma rOneStarMulEquiv_def {n : ℕ} (hn : 4 ≤ n) (α : rOneStarSubsemigroup hn)
    (x : Chain (n - 2)) :
    ((rOneStarMulEquiv hn α).1.unop x).1 =
      (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 - 2 := by
  change evalChainNat α.1 (x.1 + 2) - 2 = _; rw [evalChainNat_eq]

@[simp, grind =] lemma coe_rOneStarMulEquiv_apply {n : ℕ} (hn : 4 ≤ n)
    (α : rOneStarSubsemigroup hn) (x : Chain (n - 2)) :
    ((rOneStarMulEquiv hn α).1.unop x).1 =
      (α.1.1.unop (chainElem (x.1 + 2) (by omega) (by have := x.2.2; omega))).1 - 2 :=
  rOneStarMulEquiv_def hn α x

@[simp, grind =] lemma coe_rOneStarMulEquiv_symm_apply {n : ℕ} (hn : 4 ≤ n)
    (β : OrderPreservingChain (n - 2)) (y : Chain n) :
    (((rOneStarMulEquiv hn).symm β).1.1.unop y).1 =
      if hy : y.1 ≤ 2 then 1
      else (β.1.unop (chainElem (y.1 - 2) (by omega) (by have := y.2.2; omega))).1 + 2 := by
  change (if y.1 ≤ 2 then 1 else evalChainNat β (y.1 - 2) + 2) = _
  split_ifs with hy <;> [rfl; rw [evalChainNat_eq]]

/-- Inverse semigroup isomorphism $\mathcal{O}_{n-2} \simeq^* \mathsf{R}_1^*$ for $4 \le n$. -/
def orderPreservingChainSubTwoEquivROneStar {n : ℕ} (hn : 4 ≤ n) :
    OrderPreservingChain (n - 2) ≃* rOneStarSubsemigroup hn := (rOneStarMulEquiv hn).symm

lemma orderPreservingChainSubTwoEquivROneStar_def {n : ℕ} (hn : 4 ≤ n) :
    orderPreservingChainSubTwoEquivROneStar hn = (rOneStarMulEquiv hn).symm := rfl

@[simp, grind =] lemma orderPreservingChainSubTwoEquivROneStar_symm {n : ℕ} (hn : 4 ≤ n) :
    (orderPreservingChainSubTwoEquivROneStar hn).symm = rOneStarMulEquiv hn := rfl

/-- The generating set $C \cup \{\lambda_2, \delta_3 \lambda_n\}$ of $\mathsf{R}_1^*$ in
`OrderPreservingChain n` for $4 \le n$. -/
def rOneStarGenSet {n : ℕ} (hn : 4 ≤ n) : Set (OrderPreservingChain n) :=
  cGenSet n ∪ {lambdaTrans 2 (by omega) (by omega),
    deltaTrans 3 (by omega) (by omega) * lambdaTrans n (by omega) le_rfl}

lemma rOneStarGenSet_def {n : ℕ} (hn : 4 ≤ n) :
    rOneStarGenSet hn = cGenSet n ∪ {lambdaTrans 2 (by omega) (by omega),
      deltaTrans 3 (by omega) (by omega) * lambdaTrans n (by omega) le_rfl} := rfl

@[simp, grind =] lemma mem_rOneStarGenSet_iff {n : ℕ} (hn : 4 ≤ n) {α : OrderPreservingChain n} :
    α ∈ rOneStarGenSet hn ↔ α ∈ cGenSet n ∨ α = lambdaTrans 2 (by omega) (by omega) ∨
      α = deltaTrans 3 (by omega) (by omega) * lambdaTrans n (by omega) le_rfl := by
  rw [rOneStarGenSet_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every element of `rOneStarGenSet hn` belongs to $\mathsf{R}_1^*$. -/
theorem rOneStarGenSet_subset {n : ℕ} (hn : 4 ≤ n) :
    rOneStarGenSet hn ⊆ (rOneStarSubsemigroup hn : Set (OrderPreservingChain n)) := by
  rintro α hα; rcases (mem_rOneStarGenSet_iff hn).mp hα with ⟨i, hi3, hin, rfl⟩ | rfl | rfl
  · exact deltaTrans_mem_rOneStarSubsemigroup hn i hi3 hin
  · refine ⟨lambdaTrans_mem_rightZeroDivisorSet_first 2 (by omega) (by omega), ?_⟩
    change 3 ≤ ((lambdaTrans 2 (by omega) (by omega)).1.unop (thirdElem (by omega : 3 ≤ n))).1
    rw [coe_lambdaTrans_apply, coe_thirdElem]; split_ifs <;> omega
  · refine ⟨(rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)).mul_mem
      (deltaTrans_mem_rightZeroDivisorSet_first 3 (by omega) (by omega))
      (lambdaTrans_mem_rightZeroDivisorSet_first n (by omega) le_rfl), ?_⟩
    change 3 ≤ ((deltaTrans 3 (by omega) (by omega) * lambdaTrans n (by omega) le_rfl).1.unop
      (thirdElem (by omega : 3 ≤ n))).1
    rw [mul_apply_chain, coe_lambdaTrans_apply, coe_deltaTrans_apply, coe_thirdElem]
    repeat' split_ifs <;> omega

/-- Subtype subset of `rOneStarSubsemigroup hn` for $C \cup \{\lambda_2, \delta_3 \lambda_n\}$. -/
def rOneStarSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) : Set (rOneStarSubsemigroup hn) :=
  {α | α.1 ∈ rOneStarGenSet hn}

lemma rOneStarSubtypeGenSet_def {n : ℕ} (hn : 4 ≤ n) :
    rOneStarSubtypeGenSet hn = {α | α.1 ∈ rOneStarGenSet hn} := rfl

@[simp, grind =] lemma mem_rOneStarSubtypeGenSet_iff {n : ℕ} (hn : 4 ≤ n)
    {α : rOneStarSubsemigroup hn} :
    α ∈ rOneStarSubtypeGenSet hn ↔ α.1 ∈ rOneStarGenSet hn := Iff.rfl

/-- Under `rOneStarMulEquiv hn`, $C \cup \{\lambda_2, \delta_3 \lambda_n\}$ maps onto $G_{n-2}$. -/
theorem image_rOneStarMulEquiv_rOneStarSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    rOneStarMulEquiv hn '' rOneStarSubtypeGenSet hn =
      gomesHowieGenSet (by omega : 2 ≤ n - 2) := by
  ext β; rw [Set.mem_image, mem_gomesHowieGenSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, rfl⟩
    rcases (mem_rOneStarGenSet_iff hn).mp hα with ⟨i, hi3, hin, hδ⟩ | hl2_eq | hdl_eq
    · exact Or.inl ⟨i - 2, by omega, by omega, orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_rOneStarMulEquiv_apply, hδ, coe_deltaTrans_apply, coe_thetaTrans_apply,
          coe_chainElem]; have := x.2.1; repeat' split_ifs <;> omega)⟩
    · exact Or.inr (Or.inr (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_rOneStarMulEquiv_apply, hl2_eq, coe_lambdaTrans_apply, one_apply_chain,
          coe_chainElem]; have := x.2.1; repeat' split_ifs <;> omega)))
    · exact Or.inr (Or.inl (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [coe_rOneStarMulEquiv_apply, hdl_eq, mul_apply_chain, coe_lambdaTrans_apply,
          coe_deltaTrans_apply, coe_lambdaTrans_apply, coe_chainElem]
        have := x.2.1; have := x.2.2; repeat' split_ifs <;> omega)))
  · rintro (⟨k, hk1, hkn, rfl⟩ | rfl | rfl)
    · have hd := (mem_rOneStarGenSet_iff hn).mpr (Or.inl ⟨k + 2, by omega, by omega, rfl⟩)
      refine ⟨⟨_, rOneStarGenSet_subset hn hd⟩, hd, orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
      rw [coe_rOneStarMulEquiv_apply, coe_thetaTrans_apply, coe_deltaTrans_apply, coe_chainElem]
      have := x.2.1; repeat' split_ifs <;> omega
    · have hdl := (mem_rOneStarGenSet_iff hn).mpr (Or.inr (Or.inr rfl))
      refine ⟨⟨_, rOneStarGenSet_subset hn hdl⟩, hdl,
        orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
      rw [coe_rOneStarMulEquiv_apply, coe_lambdaTrans_apply, mul_apply_chain,
        coe_lambdaTrans_apply, coe_deltaTrans_apply, coe_chainElem]
      have := x.2.1; have := x.2.2; repeat' split_ifs <;> omega
    · have hl2 := (mem_rOneStarGenSet_iff hn).mpr (Or.inr (Or.inl rfl))
      refine ⟨⟨_, rOneStarGenSet_subset hn hl2⟩, hl2,
        orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
      rw [coe_rOneStarMulEquiv_apply, one_apply_chain, coe_lambdaTrans_apply, coe_chainElem]
      have := x.2.1; repeat' split_ifs <;> omega

/-- For $4 \le n$, $C \cup \{\lambda_2, \delta_3 \lambda_n\}$ is a minimal generating set of
$\mathsf{R}_1^*$. -/
theorem isMinimalGeneratingSet_rOneStarSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    IsMinimalGeneratingSet (rOneStarSubtypeGenSet hn) := by
  rw [← MulEquiv.isMinimalGeneratingSet_image_iff (rOneStarMulEquiv hn),
    image_rOneStarMulEquiv_rOneStarSubtypeGenSet hn]
  exact isMinimalGeneratingSet_gomesHowieGenSet (by omega : 2 ≤ n - 2)

/-- For $4 \le n$, the rank of $\mathsf{R}_1^*$ equals $n - 1$. -/
theorem semigroupRank_rOneStarSubsemigroup {n : ℕ} (hn : 4 ≤ n) :
    semigroupRank (rOneStarSubsemigroup hn) = n - 1 := by
  rw [MulEquiv.semigroupRank_eq (rOneStarMulEquiv hn),
    semigroupRank_orderPreservingChain (by omega : 2 ≤ n - 2)]; omega

/-- Ambient subsemigroup generation of $\mathsf{R}_1^*$ by
$C \cup \{\lambda_2, \delta_3 \lambda_n\}$ for $4 \le n$. -/
theorem rOneStarSubsemigroup_subset_closure_rOneStarGenSet {n : ℕ} (hn : 4 ≤ n) :
    (rOneStarSubsemigroup hn : Set (OrderPreservingChain n)) ⊆
      Subsemigroup.closure (rOneStarGenSet hn) :=
  (isGeneratingSet_subtype_iff_subset_closure (rOneStarSubsemigroup hn)
    (rOneStarGenSet_subset hn)).mp (isMinimalGeneratingSet_rOneStarSubtypeGenSet hn).1

/-! ### 4. Generating Set $C \cup F$ and Exact Rank $2n - 4$ of $\mathsf{R}_1$ and $\mathsf{R}_n$ -/

/-- Subtype subset of `rightZeroDivisorSubsemigroupFirst` for $C \cup F$ ($4 \le n$). -/
def cfSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    Set (rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) :=
  {α | α.1 ∈ cGenSet n ∪ fGenSet n}

lemma cfSubtypeGenSet_def {n : ℕ} (hn : 4 ≤ n) :
    cfSubtypeGenSet hn = {α | α.1 ∈ cGenSet n ∪ fGenSet n} := rfl

@[simp, grind =] lemma mem_cfSubtypeGenSet_iff {n : ℕ} (hn : 4 ≤ n)
    {α : rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)} :
    α ∈ cfSubtypeGenSet hn ↔ α.1 ∈ cGenSet n ∪ fGenSet n := Iff.rfl

/-- Cardinality of `cfSubtypeGenSet hn`: $\lvert C \cup F \rvert = 2n - 4$ for $4 \le n$. -/
theorem ncard_cfSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    (cfSubtypeGenSet hn).ncard = 2 * n - 4 := by
  have himg : Subtype.val '' cfSubtypeGenSet hn = cGenSet n ∪ fGenSet n := by
    ext α; rw [Set.mem_image]; refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun h ↦ ?_⟩
    exact ⟨⟨α, (mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mpr
      (h.elim (cGenSet_subset_rightZeroDivisorSet_first (by omega) ·)
        (fGenSet_subset_rightZeroDivisorSet_first (by omega) ·))⟩, h, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_union_eq (disjoint_cGenSet_fGenSet n) (Set.toFinite _) (Set.toFinite _),
    ncard_cGenSet, ncard_fGenSet]; omega

private lemma exists_notMem_imSet_of_mem_rightZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))) :
    ∃ j : Chain n, j ∉ imSet α := by
  by_contra! hall; have hle := ncard_imSet_le_pred_of_mem_rightZeroDivisorSet_first hn hα
  rw [Set.eq_univ_of_forall hall, ncard_univ_chain_eq] at hle; omega

private lemma rOneStar_subset_closure_cf {n : ℕ} (hn : 4 ≤ n) :
    (rOneStarSubsemigroup hn : Set (OrderPreservingChain n)) ⊆
      Subsemigroup.closure (cGenSet n ∪ fGenSet n) :=
  (rOneStarSubsemigroup_subset_closure_rOneStarGenSet hn).trans
    (Subsemigroup.closure_le.mpr fun γ hγ ↦ by
      rcases (mem_rOneStarGenSet_iff hn).mp hγ with hc | rfl | rfl
      · exact Subsemigroup.subset_closure (Or.inl hc)
      · exact Subsemigroup.subset_closure (Or.inr ⟨2, by omega, by omega, rfl⟩)
      · exact mul_mem (Subsemigroup.subset_closure (Or.inl ⟨3, by omega, by omega, rfl⟩))
          (Subsemigroup.subset_closure (Or.inr ⟨n, by omega, le_rfl, rfl⟩)))

private lemma mem_closure_cf_of_apply_thirdElem_eq_two {n : ℕ} (hn : 4 ≤ n)
    {α : OrderPreservingChain n} (hα : α ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (h3 : (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2) :
    α ∈ Subsemigroup.closure (cGenSet n ∪ fGenSet n) := by
  obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp hα
  obtain ⟨j, hj_not⟩ := exists_notMem_imSet_of_mem_rightZeroDivisorSet_first (by omega) hα
  have hj_ne1 : j.1 ≠ 1 := fun h ↦ hj_not ⟨firstElem (by omega), h1.trans (Subtype.ext h.symm)⟩
  have hj_ne2 : j.1 ≠ 2 := fun h ↦ hj_not ⟨thirdElem (by omega), Subtype.ext (h3.trans h.symm)⟩
  have hj3 : 3 ≤ j.1 := by have := j.2.1; omega
  let β : OrderPreservingChain n := mkChainTrans
    (fun k ↦ if 2 ≤ evalChainNat α k ∧ evalChainNat α k ≤ j.1 - 1 then
      evalChainNat α k + 1 else evalChainNat α k)
    (fun k hk1 hkn ↦ by have := evalChainNat_bounds α hk1 hkn; have := j.2.2; split_ifs <;> omega)
    (fun u v hu1 hvn huv ↦ by have := evalChainNat_mono α hu1 hvn huv; split_ifs <;> omega)
  have hβ_star : β ∈ rOneStarSubsemigroup hn := (mem_rOneStarSubsemigroup_iff_apply hn).mpr
    ⟨Subtype.ext (by
        have hev1 := (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h1)
        simp only [β, coe_mkChainTrans_apply, coe_firstElem, hev1]; split_ifs <;> omega),
      Subtype.ext (by
        have hev2 := (evalChainNat_eq α (by omega) (by omega)).trans (congrArg Subtype.val h2)
        simp only [β, coe_mkChainTrans_apply, coe_secondElem, coe_firstElem, hev2]
        split_ifs <;> omega),
      by
        have hev3 := (evalChainNat_eq α (by omega) (by omega)).trans h3
        simp only [β, coe_mkChainTrans_apply, coe_thirdElem, hev3]; split_ifs <;> omega⟩
  have hprod : β * lambdaTrans j.1 (by omega) j.2.2 = α :=
    orderPreservingChain_ext fun x ↦ Subtype.ext (by
      simp only [mul_apply_chain, coe_lambdaTrans_apply, β, coe_mkChainTrans_apply,
        evalChainNat_coe]
      have hne_j : (α.1.unop x).1 ≠ j.1 := fun h ↦ hj_not ⟨x, Subtype.ext h⟩
      have := (α.1.unop x).2.1; split_ifs <;> omega)
  exact hprod ▸ mul_mem (rOneStar_subset_closure_cf hn hβ_star)
    (Subsemigroup.subset_closure (Or.inr ⟨j.1, by omega, j.2.2, rfl⟩))

/-- Ambient closure formulation of $C \cup F$ generating $\mathsf{R}_1$ for $4 \le n$. -/
theorem closure_cGenSet_union_fGenSet {n : ℕ} (hn : 4 ≤ n) :
    Subsemigroup.closure (cGenSet n ∪ fGenSet n) =
      rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n) := by
  refine le_antisymm (Subsemigroup.closure_le.mpr fun α h ↦
    (mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mpr
      (h.elim (cGenSet_subset_rightZeroDivisorSet_first (by omega) ·)
        (fGenSet_subset_rightZeroDivisorSet_first (by omega) ·))) fun α hα ↦ ?_
  rw [mem_rightZeroDivisorSubsemigroupFirst_iff] at hα
  have h3_ge1 := (α.1.unop (thirdElem (by omega : 3 ≤ n))).2.1
  rcases (by omega : 3 ≤ (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 ∨
      (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2 ∨
      (α.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 1) with hge3 | heq2 | heq1
  · exact rOneStar_subset_closure_cf hn ⟨hα, hge3⟩
  · exact mem_closure_cf_of_apply_thirdElem_eq_two hn hα heq2
  · obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff (by omega : 2 ≤ n)).mp hα
    obtain ⟨j, hj_not⟩ := exists_notMem_imSet_of_mem_rightZeroDivisorSet_first (by omega) hα
    have hj2 : 2 ≤ j.1 := by
      have := j.2.1
      have : j.1 ≠ 1 := fun h ↦ hj_not ⟨firstElem (by omega), h1.trans (Subtype.ext h.symm)⟩; omega
    let β : OrderPreservingChain n := mkChainTrans
      (fun k ↦ if k ≤ 2 then 1
        else if evalChainNat α k ≤ j.1 - 1 then evalChainNat α k + 1 else evalChainNat α k)
      (fun k hk1 hkn ↦ by have := evalChainNat_bounds α hk1 hkn; have := j.2.2; split_ifs <;> omega)
      (fun u v hu1 hvn huv ↦ by
        have := evalChainNat_mono α hu1 hvn huv; have := evalChainNat_bounds α (by omega) hvn
        split_ifs <;> omega)
    have hβ_mem : β ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) :=
      (mem_rightZeroDivisorSet_first_iff (by omega)).mpr
        ⟨Subtype.ext (by simp [β]), Subtype.ext (by simp [β])⟩
    have hβ3 : (β.1.unop (thirdElem (by omega : 3 ≤ n))).1 = 2 := by
      have hev3 := (evalChainNat_eq α (by omega) (by omega)).trans heq1
      simp only [β, coe_mkChainTrans_apply, coe_thirdElem, hev3]; split_ifs <;> omega
    have hprod : β * lambdaTrans j.1 hj2 j.2.2 = α :=
      orderPreservingChain_ext fun x ↦ Subtype.ext (by
        simp only [mul_apply_chain, coe_lambdaTrans_apply, β, coe_mkChainTrans_apply,
          evalChainNat_coe]
        have hne_j : (α.1.unop x).1 ≠ j.1 := fun h ↦ hj_not ⟨x, Subtype.ext h⟩
        by_cases hx2 : x.1 ≤ 2
        · have hxval : (α.1.unop x).1 = 1 := by
            have := x.2.1; rcases (by omega : x.1 = 1 ∨ x.1 = 2) with hx1' | hx2'
            · rw [(Subtype.ext hx1' : x = firstElem (by omega)), h1]; rfl
            · rw [(Subtype.ext hx2' : x = secondElem (by omega)), h2]; rfl
          rw [hxval]; split_ifs <;> omega
        · have := (α.1.unop x).2.1; split_ifs <;> omega)
    exact hprod ▸ mul_mem (mem_closure_cf_of_apply_thirdElem_eq_two hn hβ_mem hβ3)
      (Subsemigroup.subset_closure (Or.inr ⟨j.1, hj2, j.2.2, rfl⟩))

/-- For $4 \le n$, $C \cup F$ is a generating set of $\mathsf{R}_1$. -/
theorem isGeneratingSet_cfSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    IsGeneratingSet (cfSubtypeGenSet hn) := by
  refine (isGeneratingSet_subtype_iff_subset_closure
    (rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) (B := cGenSet n ∪ fGenSet n) ?_).mpr ?_
  · rintro α (hc | hf) <;> [exact cGenSet_subset_rightZeroDivisorSet_first (by omega) hc;
      exact fGenSet_subset_rightZeroDivisorSet_first (by omega) hf]
  · rw [closure_cGenSet_union_fGenSet hn]

private lemma deltaTrans_apply_eq_iff_of_lt {n : ℕ} {i : ℕ} (hi3 : 3 ≤ i) (hin : i ≤ n - 1)
    {u v : Chain n} (huv : u < v) :
    (deltaTrans i hi3 hin).1.unop u = (deltaTrans i hi3 hin).1.unop v ↔
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = i ∧ v.1 = i + 1) := by
  change u.1 < v.1 at huv; rw [Subtype.ext_iff, coe_deltaTrans_apply, coe_deltaTrans_apply]
  have := u.2.1; have := v.2.1; split_ifs <;> omega

/-- For $4 \le n$, $C \cup F$ is a minimal generating set of $\mathsf{R}_1$. -/
theorem isMinimalGeneratingSet_cfSubtypeGenSet {n : ℕ} (hn : 4 ≤ n) :
    IsMinimalGeneratingSet (cfSubtypeGenSet hn) := by
  refine isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le
    (isGeneratingSet_cfSubtypeGenSet hn) fun A hA ↦ ?_
  classical
  rw [ncard_cfSubtypeGenSet hn]
  let S := rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)
  let Fsub : Set S := {α | α.1 ∈ fGenSet n}
  have hF_sub_A : Fsub ⊆ A := by
    rintro ⟨_, _⟩ ⟨j, hj2, hjn, rfl⟩
    exact (isUndecomposable_lambdaTrans_subtype (by omega) j hj2 hjn).mem_of_isGeneratingSet hA
  have hF_card : Fsub.ncard = n - 1 := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, show Subtype.val '' Fsub = fGenSet n
      by ext α; rw [Set.mem_image]; exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun h ↦ ⟨⟨α,
        (mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mpr
          (fGenSet_subset_rightZeroDivisorSet_first (by omega) h)⟩, h, rfl⟩⟩, ncard_fGenSet]
  let l2 : S := ⟨lambdaTrans 2 (by omega) (by omega), (mem_rightZeroDivisorSubsemigroupFirst_iff
    (by omega)).mpr (lambdaTrans_mem_rightZeroDivisorSet_first 2 (by omega) (by omega))⟩
  have hl2_mul : ∀ y : S, l2 * y = y := fun y ↦ Subtype.ext
    (lambdaTrans_two_mul_of_mem_rightZeroDivisorSet_first (n := n) (by omega)
      ((mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mp y.2))
  let M : Subsemigroup S :=
    { carrier := {x | x = l2 ∨ ∃ a ∈ A \ {l2}, x = a ∨ ∃ c : S, x = a * c}
      mul_mem' := fun {x y} hx hy ↦ by
        rcases hx with rfl | ⟨a, ha, hxa | ⟨c, rfl⟩⟩
        · rwa [hl2_mul y]
        · exact hxa ▸ Or.inr ⟨a, ha, Or.inr ⟨y, rfl⟩⟩
        · exact Or.inr ⟨a, ha, Or.inr ⟨c * y, (mul_assoc a c y).symm⟩⟩ }
  have htop : ∀ x : S, x ∈ M := fun x ↦
    (Subsemigroup.closure_le.mpr fun a ha ↦
      if hal2 : a = l2 then Or.inl hal2 else Or.inr ⟨a, ⟨ha, hal2⟩, Or.inl rfl⟩)
      (isGeneratingSet_iff_forall_mem.mp hA x)
  have hex : ∀ i : Set.Icc 3 (n - 1), ∃ b ∈ A \ Fsub,
      (∀ u v : Chain n, b.1.1.unop u = b.1.1.unop v →
        (deltaTrans i.1 i.2.1 i.2.2).1.unop u = (deltaTrans i.1 i.2.1 i.2.2).1.unop v) ∧
      b.1.1.unop (chainElem i.1 (by have := i.2.1; omega) (by have := i.2.2; omega)) =
        b.1.1.unop (chainElem (i.1 + 1) (by omega) (by have := i.2.2; omega)) := by
    rintro ⟨i, hi3, hin⟩
    let di : S := ⟨deltaTrans i hi3 hin, (mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mpr
      (deltaTrans_mem_rightZeroDivisorSet_first i hi3 hin)⟩
    have hdi_ne_l2 : di ≠ l2 := fun h ↦ by
      have hval := congrArg (fun x : S ↦ (x.1.1.unop (chainElem i (by omega) (by omega))).1) h
      dsimp only [di, l2] at hval
      rw [coe_deltaTrans_apply, coe_lambdaTrans_apply, coe_chainElem] at hval
      repeat' split_ifs at hval <;> omega
    rcases htop di with hl2_eq | ⟨b, hb, hfac⟩
    · exact False.elim (hdi_ne_l2 hl2_eq)
    · have hker : ∀ u v : Chain n, b.1.1.unop u = b.1.1.unop v →
          (deltaTrans i hi3 hin).1.unop u = (deltaTrans i hi3 hin).1.unop v := fun u v huv ↦ by
        rcases hfac with h_eq | ⟨c, h_eq⟩
        · rw [show deltaTrans i hi3 hin = b.1 from congrArg Subtype.val h_eq, huv]
        · rw [show deltaTrans i hi3 hin = b.1 * c.1 from congrArg Subtype.val h_eq,
            mul_apply_chain, mul_apply_chain, huv]
      have hb_not_F : b ∉ Fsub := by
        rintro ⟨j, hj2, hjn, hbj⟩; rcases hfac with h_eq | ⟨c, h_eq⟩
        · have hcard := congrArg (fun x : S ↦ (imSet x.1).ncard) h_eq; dsimp only [di] at hcard
          rw [hbj, ncard_imSet_deltaTrans, ncard_imSet_lambdaTrans] at hcard; omega
        · have : j ≠ 2 := fun h ↦ by subst h; exact hb.2 (Subtype.ext hbj)
          have hval := congrArg (fun x : S ↦ (x.1.1.unop (thirdElem (by omega : 3 ≤ n))).1) h_eq
          have hc2 : (c.1.1.unop (secondElem (by omega : 2 ≤ n))).1 = 1 := congrArg Subtype.val
            (((mem_rightZeroDivisorSet_first_iff (by omega)).mp
              ((mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mp c.2)).2)
          have hl3 : b.1.1.unop (thirdElem (by omega : 3 ≤ n)) = secondElem (by omega : 2 ≤ n) :=
            Subtype.ext (by
              rw [hbj, coe_lambdaTrans_apply, coe_thirdElem, coe_secondElem]; split_ifs <;> omega)
          change ((deltaTrans i hi3 hin).1.unop (thirdElem (by omega))).1 =
            (c.1.1.unop (b.1.1.unop (thirdElem (by omega)))).1 at hval
          rw [hl3, hc2, coe_deltaTrans_apply, coe_thirdElem] at hval; split_ifs at hval <;> omega
      have hcoll : b.1.1.unop (chainElem i (by omega) (by omega)) =
          b.1.1.unop (chainElem (i + 1) (by omega) (by omega)) := by
        by_contra hne_coll
        have hinj : Set.InjOn b.1.1.unop (Set.univ \ {firstElem (by omega : 1 ≤ n)}) := by
          intro u hu v hv huv; rcases lt_trichotomy u v with hlt | rfl | hgt
          · rcases (deltaTrans_apply_eq_iff_of_lt hi3 hin hlt).mp (hker u v huv) with
              ⟨hu1, _⟩ | ⟨hui, hvi⟩
            · exact False.elim (hu.2 (Subtype.ext hu1))
            · have huc : u = chainElem i (by omega) (by omega) := Subtype.ext hui
              have hvc : v = chainElem (i + 1) (by omega) (by omega) := Subtype.ext hvi
              exact False.elim (hne_coll (huc ▸ hvc ▸ huv))
          · rfl
          · rcases (deltaTrans_apply_eq_iff_of_lt hi3 hin hgt).mp (hker v u huv.symm) with
              ⟨hv1, _⟩ | ⟨hvi, hui⟩
            · exact False.elim (hv.2 (Subtype.ext hv1))
            · have hvc : v = chainElem i (by omega) (by omega) := Subtype.ext hvi
              have huc : u = chainElem (i + 1) (by omega) (by omega) := Subtype.ext hui
              exact False.elim (hne_coll (hvc ▸ huc ▸ huv.symm))
        have hb_mem : b.1 ∈ rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) :=
          (mem_rightZeroDivisorSubsemigroupFirst_iff (by omega)).mp b.2
        have hb_card : (imSet b.1).ncard = n - 1 := by
          rw [imSet_eq_image_sdiff_firstElem (by omega) hb_mem, hinj.ncard_image,
            ncard_univ_sdiff_singleton]
        have hbF : b.1 ∈ fGenSet n := by
          rw [← imageCardLayer_rightZeroDivisorSet_first_pred (by omega)]; exact ⟨hb_mem, hb_card⟩
        exact hb_not_F hbF
      exact ⟨b, ⟨hb.1, hb_not_F⟩, hker, hcoll⟩
  let pick : ℕ → S := fun i ↦
    if hi : 3 ≤ i ∧ i ≤ n - 1 then Classical.choose (hex ⟨i, hi.1, hi.2⟩) else l2
  have hpick_inj : Set.InjOn pick (Finset.Icc 3 (n - 1) : Set ℕ) := by
    intro i hi j hj hij; rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    simp only [pick, hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceDIte] at hij
    have hcoll_i := (Classical.choose_spec (hex ⟨i, hi.1, hi.2⟩)).2.2
    have hker_j := (Classical.choose_spec (hex ⟨j, hj.1, hj.2⟩)).2.1
    dsimp only at hcoll_i hker_j; rw [hij] at hcoll_i
    have hlt : chainElem i (by omega) (by omega : i ≤ n) <
        chainElem (i + 1) (by omega) (by omega) := by simp only [chainElem_lt_chainElem]; omega
    rcases (deltaTrans_apply_eq_iff_of_lt hj.1 hj.2 hlt).mp (hker_j _ _ hcoll_i) with
      ⟨h1, _⟩ | ⟨heq, _⟩ <;> [simp only [coe_chainElem] at h1; simpa only [coe_chainElem] using heq]
    omega
  have hdiff_ge : n - 3 ≤ (A \ Fsub).ncard := by
    have := ncard_image_finset_Icc (by omega : 3 ≤ n - 1) pick hpick_inj
    have hsub : pick '' (Finset.Icc 3 (n - 1) : Set ℕ) ⊆ A \ Fsub := by
      rintro _ ⟨i, hi, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hi
      simp only [pick, hi.1, hi.2, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hex ⟨i, hi.1, hi.2⟩)).1
    have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
  rw [← Set.union_sdiff_cancel hF_sub_A,
    Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _), hF_card]; omega

/-- Exact rank of $\mathsf{R}_1$: $\mathrm{rank}(\mathsf{R}_1) = 2n - 4$ for $3 \le n$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupFirst {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (rightZeroDivisorSubsemigroupFirst (by omega : 2 ≤ n)) = 2 * n - 4 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact semigroupRank_rightZeroDivisorSubsemigroupFirst_three
  · rw [← (isMinimalGeneratingSet_cfSubtypeGenSet (by omega)).2, ncard_cfSubtypeGenSet (by omega)]

/-- Exact rank of $\mathsf{R}_n$: $\mathrm{rank}(\mathsf{R}_n) = 2n - 4$ for $3 \le n$. -/
theorem semigroupRank_rightZeroDivisorSubsemigroupLast {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (rightZeroDivisorSubsemigroupLast (by omega : 2 ≤ n)) = 2 * n - 4 := by
  rw [← semigroupRank_rightZeroDivisorSubsemigroupFirst_eq_last (by omega : 2 ≤ n),
    semigroupRank_rightZeroDivisorSubsemigroupFirst hn]

end Papers.arxiv_2507_04900
