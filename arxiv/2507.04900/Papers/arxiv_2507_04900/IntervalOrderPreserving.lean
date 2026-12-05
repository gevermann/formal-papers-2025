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

import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Defs

/-!
# Convex Fiber Partitions, Interval-Image Generators, and Ranks of $\mathcal{IO}_n$

Ordered convex fiber partitions of order-preserving transformations, explicit generator families
$\xi_i, \zeta_i, \beta_i, \gamma_i$ and $E^+, E^-$, the $D_{n-1}$ characterization of
$\mathsf{L}_1$ and $\mathsf{L}_n$, and the counterexample and sharp repairs for the rank and
minimal generating sets of $\mathcal{IO}_n$ and $\mathcal{IO}_n \setminus \{1_n\}$ in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».IsConvexSubset`, `Papers.«arxiv-2507.04900».SetStrictlyLT`,
  `Papers.«arxiv-2507.04900».isConvexSubset_preimage_singleton`,
  `Papers.«arxiv-2507.04900».pairwiseDisjoint_preimage_imSet`,
  `Papers.«arxiv-2507.04900».biUnion_preimage_imSet`,
  `Papers.«arxiv-2507.04900».setStrictlyLT_preimage_of_lt`
- `Papers.«arxiv-2507.04900».xiTrans`, `Papers.«arxiv-2507.04900».zetaTrans`,
  `Papers.«arxiv-2507.04900».ePlusSet`, `Papers.«arxiv-2507.04900».eMinusSet`,
  `Papers.«arxiv-2507.04900».betaTrans`, `Papers.«arxiv-2507.04900».gammaTrans`,
  `Papers.«arxiv-2507.04900».imageCardLayer_leftZeroDivisorSet_first_pred`,
  `Papers.«arxiv-2507.04900».imageCardLayer_leftZeroDivisorSet_last_pred`
- `Papers.«arxiv-2507.04900».not_isGeneratingSet_ioMinimalGenSet_three`,
  `Papers.«arxiv-2507.04900».isMinimalGeneratingSet_ioSingularGenSet`,
  `Papers.«arxiv-2507.04900».semigroupRank_singularIntervalOrderPreserving`,
  `Papers.«arxiv-2507.04900».semigroupRank_intervalOrderPreservingSubsemigroup`,
  `Papers.«arxiv-2507.04900».submonoidClosure_ioGenSet_eq_top`

## Source correspondence

- Section 3 (`\label{sec3}`): `IsConvexSubset`, `SetStrictlyLT`,
  `isConvexSubset_preimage_singleton`, `pairwiseDisjoint_preimage_imSet`, `biUnion_preimage_imSet`,
  `setStrictlyLT_preimage_of_lt`, `xiTrans`, `zetaTrans`, `ePlusSet`, `eMinusSet`, `betaTrans`,
  `gammaTrans`, `imageCardLayer_leftZeroDivisorSet_first_pred`,
  `imageCardLayer_leftZeroDivisorSet_last_pred`.
- Section 3, Theorem 3.1 (`\label{t4}`): `not_isGeneratingSet_ioMinimalGenSet_three`,
  `semigroupRank_intervalOrderPreservingSubsemigroup_three_eq_three`,
  `isMinimalGeneratingSet_ioSingularGenSet`, `semigroupRank_singularIntervalOrderPreserving`,
  `semigroupRank_intervalOrderPreservingSubsemigroup`, `submonoidClosure_ioGenSet_eq_top`.

## Formalization notes

- Section 3, Theorem 3.1 (`\label{t4}`): In `arXiv:2507.04900v2`, Section 1 defines
  $\langle A \rangle$ as semigroup closure and $\mathrm{rank}(S)$ as minimum semigroup
  generating-set size, and defines $\mathcal{IO}_n$ to include $1_n$. Every element of
  $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ has image size $n - 1 < n$, so its semigroup
  closure omits $1_n$ (`not_isGeneratingSet_ioMinimalGenSet_three`). We prove all three sharp
  repairs for $n \ge 3$: minimal semigroup generation and rank $n - 1$ for
  $\mathcal{IO}_n \setminus \{1_n\}$ (`isMinimalGeneratingSet_ioSingularGenSet`,
  `semigroupRank_singularIntervalOrderPreserving`), semigroup rank $n$ for $\mathcal{IO}_n$
  (`semigroupRank_intervalOrderPreservingSubsemigroup`), and minimal monoid generation via
  `Submonoid.closure` (`submonoidClosure_ioGenSet_eq_top`, `le_ncard_of_submonoidClosure_eq_top`).
-/

@[expose] public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Convex Subsets, Ordered Convex Fiber Partitions, and Explicit Generators -/

/-- A subset $A \subseteq X_n$ is convex if it is nonempty and order-connected. -/
def IsConvexSubset {n : ℕ} (A : Set (Chain n)) : Prop := A.Nonempty ∧ A.OrdConnected

lemma isConvexSubset_def {n : ℕ} (A : Set (Chain n)) :
    IsConvexSubset A = (A.Nonempty ∧ A.OrdConnected) := rfl

@[simp, grind =] lemma isConvexSubset_iff {n : ℕ} {A : Set (Chain n)} :
    IsConvexSubset A ↔ A.Nonempty ∧ A.OrdConnected := Iff.rfl

/-- Strict elementwise ordering $A < B$ on subsets of $X_n$: $a < b$ for all $a \in A, b \in B$. -/
def SetStrictlyLT {n : ℕ} (A B : Set (Chain n)) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

lemma setStrictlyLT_def {n : ℕ} (A B : Set (Chain n)) :
    SetStrictlyLT A B = ∀ a ∈ A, ∀ b ∈ B, a < b := rfl

@[simp, grind =] lemma setStrictlyLT_iff {n : ℕ} {A B : Set (Chain n)} :
    SetStrictlyLT A B ↔ ∀ a ∈ A, ∀ b ∈ B, a < b := Iff.rfl

/-- Every nonempty fiber $y\alpha^{-1}$ ($y \in \mathrm{Im}(\alpha)$) of $\alpha \in \mathcal{O}_n$
is a convex subset of $X_n$. -/
theorem isConvexSubset_preimage_singleton {n : ℕ} (α : OrderPreservingChain n) {y : Chain n}
    (hy : y ∈ imSet α) : IsConvexSubset (α.1.unop ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := mem_imSet_iff.mp hy
  exact ⟨⟨x, rfl⟩, Semigroup.orderPreserving_ordConnected_preimage_singleton α _⟩

/-- Distinct image values of $\alpha \in \mathcal{O}_n$ have disjoint preimage fibers. -/
theorem pairwiseDisjoint_preimage_imSet {n : ℕ} (α : OrderPreservingChain n) :
    (imSet α).PairwiseDisjoint (fun y ↦ α.1.unop ⁻¹' {y}) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)

/-- The fibers $y\alpha^{-1}$ for $y \in \mathrm{Im}(\alpha)$ cover $X_n$. -/
theorem biUnion_preimage_imSet {n : ℕ} (α : OrderPreservingChain n) :
    (⋃ y ∈ imSet α, α.1.unop ⁻¹' {y}) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨α.1.unop x, apply_mem_imSet α x, rfl⟩

/-- Fibers of $\alpha \in \mathcal{O}_n$ over $y_1 < y_2$ satisfy $y_1\alpha^{-1} < y_2\alpha^{-1}$.
-/
theorem setStrictlyLT_preimage_of_lt {n : ℕ} (α : OrderPreservingChain n) {y₁ y₂ : Chain n}
    (hlt : y₁ < y₂) : SetStrictlyLT (α.1.unop ⁻¹' {y₁}) (α.1.unop ⁻¹' {y₂}) := by
  intro a ha b hb; by_contra! hle
  have hmono := apply_mono α hle
  rw [Set.mem_preimage.mp ha, Set.mem_preimage.mp hb] at hmono
  exact not_le_of_gt hlt hmono

private lemma mem_leftZeroDivisorSet_of_not_last {n : ℕ} {k : Chain n}
    {α : OrderPreservingChain n} (hk : k.1 ≤ n - 1)
    (hnot : lastElem (by have := k.2.1; omega : 1 ≤ n) ∉ imSet α) :
    α ∈ leftZeroDivisorSet k := by
  have hn1 : 1 ≤ n := by have := k.2.1; omega
  let f : Chain n → Chain n := fun x ↦ if x = lastElem hn1 then lastElem hn1 else k
  have hf : Monotone f := by
    intro x y hxy; dsimp only [f]; split_ifs with hx hy hy
    · exact le_rfl
    · exact False.elim (hy (le_antisymm (le_lastElem hn1 y) (hx ▸ hxy)))
    · exact le_lastElem hn1 k
    · exact le_rfl
  refine mem_leftZeroDivisorSet_iff.mpr
    ⟨mkOrderPreserving f hf, fun h ↦ ?_, orderPreservingChain_ext fun x ↦ ?_⟩
  · have hval : ((mkOrderPreserving f hf).1.unop (lastElem hn1)).1 = k.1 := by
      rw [h, constTrans_apply]
    rw [mkOrderPreserving_apply] at hval; dsimp only [f] at hval
    split_ifs at hval with heq
    · rw [coe_lastElem] at hval; have := k.2.1; omega
    · exact heq rfl
  · rw [mul_apply_chain, constTrans_apply, mkOrderPreserving_apply]; dsimp only [f]
    split_ifs with heq
    · exact False.elim (hnot (heq ▸ apply_mem_imSet α x))
    · rfl

private lemma mem_leftZeroDivisorSet_of_not_first {n : ℕ} {k : Chain n}
    {α : OrderPreservingChain n} (hk : 2 ≤ k.1)
    (hnot : firstElem (by have := k.2.2; omega : 1 ≤ n) ∉ imSet α) :
    α ∈ leftZeroDivisorSet k := by
  have hn1 : 1 ≤ n := by have := k.2.2; omega
  have hkd : (dualChain k).1 ≤ n - 1 := by rw [coe_dualChain]; have := k.2.2; omega
  have hnotd : lastElem hn1 ∉ imSet (dualOrderPreservingEquiv n α) := by
    rw [imSet_dualOrderPreservingEquiv]
    rintro ⟨y, hy, hy_eq⟩
    have hy1 : y = firstElem hn1 := by
      simpa only [dualChain_dualChain, dualChain_lastElem] using congrArg dualChain hy_eq
    exact hnot (hy1 ▸ hy)
  rw [← dualChain_dualChain k]
  exact dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff.mp
    (mem_leftZeroDivisorSet_of_not_last hkd hnotd)

lemma mem_leftZeroDivisorSet_first_iff_not_last {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ↔
      lastElem (by omega : 1 ≤ n) ∉ imSet α := by
  refine ⟨fun h hmem ↦ ?_, fun hnot ↦ mem_leftZeroDivisorSet_of_not_last
    (by rw [coe_firstElem]; omega) hnot⟩
  obtain ⟨β, hβ, hmul⟩ := mem_leftZeroDivisorSet_iff.mp h
  obtain ⟨x₀, hx₀⟩ := mem_imSet_iff.mp hmem
  refine hβ (eq_constTrans_iff.mpr fun y ↦ le_antisymm ?_ (firstElem_le (by omega) _))
  have hy := apply_mono β (le_lastElem (by omega) y)
  have hlast : β.1.unop (lastElem (by omega)) = firstElem (by omega) := by
    rw [← hx₀]; exact congrArg (fun γ : OrderPreservingChain n ↦ γ.1.unop x₀) hmul
  exact hlast ▸ hy

private lemma mem_leftZeroDivisorSet_last_iff_not_first {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ↔
      firstElem (by omega : 1 ≤ n) ∉ imSet α := by
  have hdual : α ∈ leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ↔
      dualOrderPreservingEquiv n α ∈ leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) := by
    rw [dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff, dualChain_firstElem]
  rw [hdual, mem_leftZeroDivisorSet_first_iff_not_last hn, imSet_dualOrderPreservingEquiv]
  refine ⟨fun h hmem ↦ h ⟨firstElem (by omega), hmem, dualChain_firstElem (by omega)⟩,
    fun h ⟨y, hy, hy_eq⟩ ↦ h ?_⟩
  have hy1 : y = firstElem (by omega) := by
    simpa only [dualChain_dualChain, dualChain_lastElem] using congrArg dualChain hy_eq
  exact hy1 ▸ hy

/-- The order-preserving transformation $\xi_i \in \mathcal{O}_n$ ($2 \le i \le n - 1$) sending
$i - 1 \mapsto i$, $n \mapsto n - 1$, and fixing all other elements of $X_n$. -/
def xiTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if x.1 = i - 1 then chainElem i (by omega) (by have := x.2.2; omega)
      else if x.1 = n then chainElem (n - 1) (by omega) (by have := x.2.2; omega)
      else chainElem x.1 x.2.1 x.2.2)
    (by
      intro x y hxy; dsimp only
      have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> first | rfl | (rw [chainElem_le_chainElem]; omega))

lemma xiTrans_def {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) :
    xiTrans i hi1 hin =
      mkOrderPreserving
        (fun x ↦
          if x.1 = i - 1 then chainElem i (by omega) (by have := x.2.2; omega)
          else if x.1 = n then chainElem (n - 1) (by omega) (by have := x.2.2; omega)
          else chainElem x.1 x.2.1 x.2.2)
        (by
          intro x y hxy; dsimp only
          have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
          split_ifs <;> first | rfl | (rw [chainElem_le_chainElem]; omega)) := rfl

@[simp, grind =] lemma coe_xiTrans_apply {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((xiTrans i hi1 hin).1.unop x).1 =
      if x.1 = i - 1 then i else if x.1 = n then n - 1 else x.1 := by
  rw [xiTrans_def, mkOrderPreserving_apply]; split_ifs <;> rfl

/-- The order-preserving transformation $\zeta_i \in \mathcal{O}_n$ ($2 \le i \le n - 1$) sending
$1 \mapsto 2$, $i + 1 \mapsto i$, and fixing all other elements of $X_n$. -/
def zetaTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if x.1 = 1 then chainElem 2 (by omega) (by have := x.2.2; omega)
      else if x.1 = i + 1 then chainElem i (by omega) (by have := x.2.2; omega)
      else chainElem x.1 x.2.1 x.2.2)
    (by
      intro x y hxy; dsimp only
      have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> first | rfl | (rw [chainElem_le_chainElem]; omega))

lemma zetaTrans_def {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) :
    zetaTrans i hi1 hin =
      mkOrderPreserving
        (fun x ↦
          if x.1 = 1 then chainElem 2 (by omega) (by have := x.2.2; omega)
          else if x.1 = i + 1 then chainElem i (by omega) (by have := x.2.2; omega)
          else chainElem x.1 x.2.1 x.2.2)
        (by
          intro x y hxy; dsimp only
          have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2; have hle : x.1 ≤ y.1 := hxy
          split_ifs <;> first | rfl | (rw [chainElem_le_chainElem]; omega)) := rfl

@[simp, grind =] lemma coe_zetaTrans_apply {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((zetaTrans i hi1 hin).1.unop x).1 =
      if x.1 = 1 then 2 else if x.1 = i + 1 then i else x.1 := by
  rw [zetaTrans_def, mkOrderPreserving_apply]; split_ifs <;> rfl

/-- Order-reversal duality swaps $\xi_i$ and $\zeta_{n + 1 - i}$ for $2 \le i \le n - 1$. -/
@[simp, grind =] theorem dualOrderPreservingEquiv_xiTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i)
    (hin : i ≤ n - 1) :
    dualOrderPreservingEquiv n (xiTrans i hi1 hin) =
      zetaTrans (n + 1 - i) (by omega) (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [dualOrderPreservingEquiv_apply, coe_dualChain, coe_xiTrans_apply, coe_dualChain,
    coe_zetaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Order-reversal duality swaps $\zeta_i$ and $\xi_{n + 1 - i}$ for $2 \le i \le n - 1$. -/
@[simp, grind =] theorem dualOrderPreservingEquiv_zetaTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i)
    (hin : i ≤ n - 1) :
    dualOrderPreservingEquiv n (zetaTrans i hi1 hin) =
      xiTrans (n + 1 - i) (by omega) (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [dualOrderPreservingEquiv_apply, coe_dualChain, coe_zetaTrans_apply, coe_dualChain,
    coe_xiTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Image set of $\xi_i$ ($2 \le i \le n - 1$): $\mathrm{Im}(\xi_i) = X_n \setminus \{i - 1, n\}$.
-/
theorem imSet_xiTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) :
    imSet (xiTrans i hi1 hin) = {y : Chain n | y.1 ≠ i - 1 ∧ y.1 ≠ n} := by
  ext y; rw [mem_imSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_,
    fun ⟨_, _⟩ ↦ ⟨y, Subtype.ext (by rw [coe_xiTrans_apply]; split_ifs <;> omega)⟩⟩
  have hval := congrArg Subtype.val hx
  rw [coe_xiTrans_apply] at hval; have := x.2.1; have := x.2.2; split_ifs at hval <;> omega

/-- Image set of $\zeta_i$ ($2 \le i \le n - 1$):
$\mathrm{Im}(\zeta_i) = X_n \setminus \{1, i + 1\}$. -/
theorem imSet_zetaTrans {n : ℕ} (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1) :
    imSet (zetaTrans i hi1 hin) = {y : Chain n | y.1 ≠ 1 ∧ y.1 ≠ i + 1} := by
  ext y; rw [mem_imSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_,
    fun ⟨_, _⟩ ↦ ⟨y, Subtype.ext (by rw [coe_zetaTrans_apply]; split_ifs <;> omega)⟩⟩
  have hval := congrArg Subtype.val hx
  rw [coe_zetaTrans_apply] at hval; have := x.2.1; have := x.2.2; split_ifs at hval <;> omega

/-- The generator family $E^+ = \{\xi_i : 2 \le i \le n - 1\} \subseteq \mathcal{O}_n$. -/
def ePlusSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = xiTrans i hi1 hin}

lemma ePlusSet_def (n : ℕ) :
    ePlusSet n = {α | ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = xiTrans i hi1 hin} := rfl

@[simp, grind =] lemma mem_ePlusSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ ePlusSet n ↔ ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = xiTrans i hi1 hin := Iff.rfl

/-- The generator family $E^- = \{\zeta_i : 2 \le i \le n - 1\} \subseteq \mathcal{O}_n$. -/
def eMinusSet (n : ℕ) : Set (OrderPreservingChain n) :=
  {α | ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = zetaTrans i hi1 hin}

lemma eMinusSet_def (n : ℕ) :
    eMinusSet n = {α | ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = zetaTrans i hi1 hin} := rfl

@[simp, grind =] lemma mem_eMinusSet_iff {n : ℕ} {α : OrderPreservingChain n} :
    α ∈ eMinusSet n ↔ ∃ (i : ℕ) (hi1 : 2 ≤ i) (hin : i ≤ n - 1), α = zetaTrans i hi1 hin := Iff.rfl

/-- Order-reversal duality maps $E^+$ onto $E^-$. -/
theorem image_dualOrderPreservingEquiv_ePlusSet (n : ℕ) :
    dualOrderPreservingEquiv n '' ePlusSet n = eMinusSet n := by
  ext α; simp only [Set.mem_image, mem_ePlusSet_iff, mem_eMinusSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, hi1, hin, rfl⟩, rfl⟩
    exact ⟨n + 1 - i, by omega, by omega, dualOrderPreservingEquiv_xiTrans i hi1 hin⟩
  · rintro ⟨i, hi1, hin, rfl⟩
    refine ⟨xiTrans (n + 1 - i) (by omega) (by omega), ⟨n + 1 - i, by omega, by omega, rfl⟩, ?_⟩
    refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
    rw [dualOrderPreservingEquiv_xiTrans, coe_zetaTrans_apply, coe_zetaTrans_apply]
    have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Inclusion $E^+ \subseteq \mathsf{L}_k$ for $1 \le k \le n - 1$. -/
theorem ePlusSet_subset_leftZeroDivisorSet {n : ℕ} {k : Chain n} (hk : k.1 ≤ n - 1) :
    ePlusSet n ⊆ leftZeroDivisorSet k := by
  rintro _ ⟨i, hi1, hin, rfl⟩
  refine mem_leftZeroDivisorSet_of_not_last hk fun hmem ↦ ?_
  rw [imSet_xiTrans] at hmem; exact hmem.2 rfl

/-- Inclusion $E^- \subseteq \mathsf{L}_k$ for $2 \le k \le n$. -/
theorem eMinusSet_subset_leftZeroDivisorSet {n : ℕ} {k : Chain n} (hk : 2 ≤ k.1) :
    eMinusSet n ⊆ leftZeroDivisorSet k := by
  rintro _ ⟨i, hi1, hin, rfl⟩
  refine mem_leftZeroDivisorSet_of_not_first hk fun hmem ↦ ?_
  rw [imSet_zetaTrans] at hmem; exact hmem.1 rfl

/-- The interval-image generator $\beta_i \in \mathcal{O}_n$ ($1 \le i \le n - 1$) sending
$x \le i$ to $x + 1$ and fixing $x > i$. -/
def betaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if h : x.1 ≤ i then chainElem (x.1 + 1) (by omega) (by have := x.2.2; omega)
      else chainElem x.1 x.2.1 x.2.2)
    (by
      intro x y hxy; dsimp only; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> (rw [chainElem_le_chainElem]; omega))

lemma betaTrans_def {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    betaTrans i hi1 hin =
      mkOrderPreserving
        (fun x ↦
          if h : x.1 ≤ i then chainElem (x.1 + 1) (by omega) (by have := x.2.2; omega)
          else chainElem x.1 x.2.1 x.2.2)
        (by
          intro x y hxy; dsimp only; have hle : x.1 ≤ y.1 := hxy
          split_ifs <;> (rw [chainElem_le_chainElem]; omega)) := rfl

@[simp, grind =] lemma coe_betaTrans_apply {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((betaTrans i hi1 hin).1.unop x).1 = if x.1 ≤ i then x.1 + 1 else x.1 := by
  rw [betaTrans_def, mkOrderPreserving_apply]; split_ifs <;> rfl

/-- The interval-image generator $\gamma_i \in \mathcal{O}_n$ ($1 \le i \le n - 1$) fixing
$x \le i$ and sending $x > i$ to $x - 1$. -/
def gammaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if h : x.1 ≤ i then chainElem x.1 x.2.1 (h.trans (hin.trans (Nat.sub_le n 1)))
      else chainElem (x.1 - 1) (by omega) (by have := x.2.2; omega))
    (by
      intro x y hxy; dsimp only; have := x.2.1; have := y.2.1; have hle : x.1 ≤ y.1 := hxy
      split_ifs <;> (rw [chainElem_le_chainElem]; omega))

lemma gammaTrans_def {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    gammaTrans i hi1 hin =
      mkOrderPreserving
        (fun x ↦
          if h : x.1 ≤ i then chainElem x.1 x.2.1 (h.trans (hin.trans (Nat.sub_le n 1)))
          else chainElem (x.1 - 1) (by omega) (by have := x.2.2; omega))
        (by
          intro x y hxy; dsimp only; have := x.2.1; have := y.2.1; have hle : x.1 ≤ y.1 := hxy
          split_ifs <;> (rw [chainElem_le_chainElem]; omega)) := rfl

@[simp, grind =] lemma coe_gammaTrans_apply {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (x : Chain n) :
    ((gammaTrans i hi1 hin).1.unop x).1 = if x.1 ≤ i then x.1 else x.1 - 1 := by
  rw [gammaTrans_def, mkOrderPreserving_apply]; split_ifs <;> rfl

/-- Order-reversal duality swaps $\gamma_i$ and $\beta_{n - i}$ for $1 \le i \le n - 1$. -/
@[simp, grind =] theorem dualOrderPreservingEquiv_gammaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n - 1) :
    dualOrderPreservingEquiv n (gammaTrans i hi1 hin) =
      betaTrans (n - i) (by omega) (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [dualOrderPreservingEquiv_apply, coe_dualChain, coe_gammaTrans_apply, coe_dualChain,
    coe_betaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Order-reversal duality swaps $\beta_i$ and $\gamma_{n - i}$ for $1 \le i \le n - 1$. -/
@[simp, grind =] theorem dualOrderPreservingEquiv_betaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n - 1) :
    dualOrderPreservingEquiv n (betaTrans i hi1 hin) =
      gammaTrans (n - i) (by omega) (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [dualOrderPreservingEquiv_apply, coe_dualChain, coe_betaTrans_apply, coe_dualChain,
    coe_gammaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

/-- Image of $\gamma_i$ ($1 \le i \le n - 1$) is $X_n \setminus \{n\}$. -/
theorem imSet_gammaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    imSet (gammaTrans i hi1 hin) = (Set.univ : Set (Chain n)) \ {lastElem (by omega)} := by
  ext y; rw [mem_imSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Set.mem_univ y, fun hy ↦ ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val (hx.trans hy)
    rw [coe_gammaTrans_apply, coe_lastElem] at hval; have := x.2.2; split_ifs at hval <;> omega
  · have hyn : y.1 < n := lt_of_le_of_ne y.2.2 fun h ↦ hy (Subtype.ext h)
    by_cases hle : y.1 ≤ i
    · exact ⟨y, Subtype.ext (by rw [coe_gammaTrans_apply]; split_ifs; rfl)⟩
    · exact ⟨chainElem (y.1 + 1) (by omega) (by omega),
        Subtype.ext (by rw [coe_gammaTrans_apply, coe_chainElem]; split_ifs <;> omega)⟩

/-- Image of $\beta_i$ ($1 \le i \le n - 1$) is $X_n \setminus \{1\}$. -/
theorem imSet_betaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    imSet (betaTrans i hi1 hin) = (Set.univ : Set (Chain n)) \ {firstElem (by omega)} := by
  ext y; rw [mem_imSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Set.mem_univ y, fun hy ↦ ?_⟩, fun ⟨_, hy⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val (hx.trans hy)
    rw [coe_betaTrans_apply, coe_firstElem] at hval; have := x.2.1; split_ifs at hval <;> omega
  · have hy1 : 1 < y.1 := lt_of_le_of_ne y.2.1 fun h ↦ hy (Subtype.ext h.symm)
    by_cases hle : y.1 ≤ i + 1
    · exact ⟨chainElem (y.1 - 1) (by omega) (by have := y.2.2; omega),
        Subtype.ext (by rw [coe_betaTrans_apply, coe_chainElem]; split_ifs <;> omega)⟩
    · exact ⟨y, Subtype.ext (by rw [coe_betaTrans_apply]; split_ifs <;> omega)⟩

private lemma ncard_univ_sdiff_singleton_chain {n : ℕ} (x : Chain n) :
    ((Set.univ : Set (Chain n)) \ {x}).ncard = n - 1 := by
  rw [Set.ncard_sdiff (Set.subset_univ {x}) (Set.toFinite _), Set.ncard_univ, natCard_chain,
    Set.ncard_singleton]

lemma exists_adj_eq_of_ne_one {n : ℕ} {α : OrderPreservingChain n} (hα : α ≠ 1) :
    ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      α.1.unop (chainElem i hi1 (by omega)) =
        α.1.unop (chainElem (i + 1) (by omega) (by omega)) := by
  have hnotinj : ¬ Function.Injective α.1.unop := fun hinj ↦ hα (ncard_imSet_eq_iff_eq_one.mp
    (by rw [imSet_eq_range, Set.ncard_range_of_injective hinj, natCard_chain]))
  by_contra! hstrict
  refine hnotinj (StrictMono.injective fun x y hxy ↦ ?_)
  have hstep : ∀ (d : ℕ) (u : Chain n) (hu : u.1 + (d + 1) ≤ n),
      α.1.unop u < α.1.unop (chainElem (u.1 + (d + 1)) (by omega) hu) := by
    intro d; induction d with
    | zero =>
      intro u hu; have hu1 := u.2.1
      exact lt_of_le_of_ne (apply_mono α (by change u.1 ≤ u.1 + 1; omega))
        (hstrict u.1 hu1 (by omega))
    | succ d ih =>
      intro u hu; have hu1 := u.2.1
      exact (ih u (by omega)).trans (lt_of_le_of_ne
        (apply_mono α (by change u.1 + (d + 1) ≤ u.1 + (d + 2); omega))
        (hstrict (u.1 + (d + 1)) (by omega) (by omega)))
  have hxy' : x.1 < y.1 := hxy
  have hy_eq : y = chainElem (x.1 + ((y.1 - x.1 - 1) + 1)) (by omega)
      (by have := y.2.2; omega) := Subtype.ext (by rw [coe_chainElem]; omega)
  rw [hy_eq]; exact hstep (y.1 - x.1 - 1) x (by have := y.2.2; omega)

private lemma exists_unique_adj_eq_of_ncard_imSet_pred {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} (hcard : (imSet α).ncard = n - 1) :
    ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      α.1.unop (chainElem i hi1 (by omega)) =
        α.1.unop (chainElem (i + 1) (by omega) (by omega)) ∧
      ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
        α.1.unop (chainElem j hj1 (by omega)) =
          α.1.unop (chainElem (j + 1) (by omega) (by omega)) → j = i := by
  have hne1 : α ≠ 1 := fun h1 ↦ by
    rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hcard; omega
  obtain ⟨i, hi1, hin, hieq⟩ := exists_adj_eq_of_ne_one hne1
  refine ⟨i, hi1, hin, hieq, fun j hj1 hjn hjeq ↦ ?_⟩
  by_contra hji
  let ip1 : Chain n := chainElem (i + 1) (by omega) (by omega)
  let jp1 : Chain n := chainElem (j + 1) (by omega) (by omega)
  let S : Set (Chain n) := (Set.univ : Set (Chain n)) \ {ip1, jp1}
  have hip1 : α.1.unop (chainElem i hi1 (by omega)) = α.1.unop ip1 := hieq
  have hjp1 : α.1.unop (chainElem j hj1 (by omega)) = α.1.unop jp1 := hjeq
  have hsub : imSet α ⊆ (α.1.unop : Chain n → Chain n) '' S := by
    rintro _ ⟨x, rfl⟩
    by_cases hxi : x = ip1
    · by_cases hij1 : i = j + 1
      · have heq_ij : chainElem i hi1 (by omega) = jp1 := Subtype.ext hij1
        refine ⟨chainElem j hj1 (by omega), ⟨Set.mem_univ _, ?_⟩,
          hjp1.trans ((congrArg α.1.unop heq_ij.symm).trans
            (hip1.trans (congrArg α.1.unop hxi.symm)))⟩
        simp only [ip1, jp1, Set.mem_insert_iff, Set.mem_singleton_iff, chainElem_eq_iff]; omega
      · refine ⟨chainElem i hi1 (by omega), ⟨Set.mem_univ _, ?_⟩,
          hip1.trans (congrArg α.1.unop hxi.symm)⟩
        simp only [ip1, jp1, Set.mem_insert_iff, Set.mem_singleton_iff, chainElem_eq_iff]; omega
    · by_cases hxj : x = jp1
      · by_cases hji1 : j = i + 1
        · have heq_ji : chainElem j hj1 (by omega) = ip1 := Subtype.ext hji1
          refine ⟨chainElem i hi1 (by omega), ⟨Set.mem_univ _, ?_⟩,
            hip1.trans ((congrArg α.1.unop heq_ji.symm).trans
              (hjp1.trans (congrArg α.1.unop hxj.symm)))⟩
          simp only [ip1, jp1, Set.mem_insert_iff, Set.mem_singleton_iff, chainElem_eq_iff]; omega
        · refine ⟨chainElem j hj1 (by omega), ⟨Set.mem_univ _, ?_⟩,
            hjp1.trans (congrArg α.1.unop hxj.symm)⟩
          simp only [ip1, jp1, Set.mem_insert_iff, Set.mem_singleton_iff, chainElem_eq_iff]; omega
      · refine ⟨x, ⟨Set.mem_univ _, ?_⟩, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hne_elem : ip1 ≠ jp1 := by simp only [ip1, jp1, ne_eq, chainElem_eq_iff]; omega
  have hScard : S.ncard = n - 2 := by
    rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ, natCard_chain,
      Set.ncard_pair hne_elem]
  have him_le :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite S))
  omega

/-- Top image-cardinality layer of $\mathsf{L}_1$:
$D_{n-1}(\mathsf{L}_1) = \{\gamma_i : 1 \le i \le n - 1\}$ for $2 \le n$. -/
theorem imageCardLayer_leftZeroDivisorSet_first_pred {n : ℕ} (hn : 2 ≤ n) :
    imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) =
      {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = gammaTrans i hi1 hin} := by
  refine Set.ext fun α ↦ ?_
  rw [mem_imageCardLayer_iff, mem_leftZeroDivisorSet_first_iff_not_last hn, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hnot, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, hi1, hin, hieq, huniq⟩ := exists_unique_adj_eq_of_ncard_imSet_pred hn hcard
    have hstep_lt : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1), j ≠ i →
        (α.1.unop (chainElem j hj1 (by omega))).1 + 1 ≤
          (α.1.unop (chainElem (j + 1) (by omega) (by omega))).1 := by
      intro j hj1 hjn hne
      have hle : (α.1.unop (chainElem j hj1 (by omega))).1 ≤
          (α.1.unop (chainElem (j + 1) (by omega) (by omega))).1 :=
        apply_mono α (by change j ≤ j + 1; omega)
      have hval_ne : (α.1.unop (chainElem j hj1 (by omega))).1 ≠
          (α.1.unop (chainElem (j + 1) (by omega) (by omega))).1 :=
        fun hv ↦ hne (huniq j hj1 hjn (Subtype.ext hv))
      omega
    have hlow : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n),
        (if k ≤ i then k else k - 1) ≤ (α.1.unop (chainElem k hk1 hkn)).1 := by
      intro k; induction k with
      | zero => intro hk1; omega
      | succ m ih =>
        intro hk1 hkn
        rcases eq_or_lt_of_le hk1 with hm0 | hm1
        · have hm_eq : m = 0 := by omega
          subst hm_eq; have := (α.1.unop (chainElem 1 hk1 hkn)).2.1; split_ifs <;> omega
        · have hprev := ih (by omega) (by omega)
          by_cases hmi : m = i
          · subst hmi
            rw [congrArg Subtype.val hieq.symm]; split_ifs at hprev ⊢ <;> omega
          · have := hstep_lt m (by omega) (by omega) hmi; split_ifs at hprev ⊢ <;> omega
    have hlast_le : (α.1.unop (chainElem n (by omega) le_rfl)).1 ≤ n - 1 := by
      rcases eq_or_lt_of_le (α.1.unop (chainElem n (by omega) le_rfl)).2.2 with heq | hlt
      · exfalso
        have heq' : α.1.unop (chainElem n (by omega) le_rfl) = lastElem (by omega) :=
          Subtype.ext heq
        exact hnot (heq' ▸ apply_mem_imSet α _)
      · omega
    have hhigh : ∀ (d k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n), k + d = n →
        (α.1.unop (chainElem k hk1 hkn)).1 ≤ (if k ≤ i then k else k - 1) := by
      intro d; induction d with
      | zero =>
        intro k hk1 hkn hkd; have hkn_eq : k = n := by omega
        subst hkn_eq; split_ifs <;> omega
      | succ d ih =>
        intro k hk1 hkn hkd
        have hnext := ih (k + 1) (by omega) (by omega) (by omega)
        by_cases hki : k = i
        · subst hki; rw [congrArg Subtype.val hieq]; split_ifs at hnext ⊢ <;> omega
        · have := hstep_lt k hk1 (by omega) hki; split_ifs at hnext ⊢ <;> omega
    refine ⟨i, hi1, hin, orderPreservingChain_ext fun x ↦ Subtype.ext ?_⟩
    have hx_eq : x = chainElem x.1 x.2.1 x.2.2 := Subtype.ext rfl
    have := hlow x.1 x.2.1 x.2.2
    have := hhigh (n - x.1) x.1 x.2.1 x.2.2 (by have := x.2.2; omega)
    rw [coe_gammaTrans_apply]; conv_lhs => rw [hx_eq]
    omega
  · rintro ⟨i, hi1, hin, rfl⟩
    rw [imSet_gammaTrans, ncard_univ_sdiff_singleton_chain]; exact ⟨fun h ↦ h.2 rfl, rfl⟩

/-- Top image-cardinality layer of $\mathsf{L}_n$:
$D_{n-1}(\mathsf{L}_n) = \{\beta_i : 1 \le i \le n - 1\}$ for $2 \le n$. -/
theorem imageCardLayer_leftZeroDivisorSet_last_pred {n : ℕ} (hn : 2 ≤ n) :
    imageCardLayer (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))) (n - 1) =
      {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1), α = betaTrans i hi1 hin} := by
  refine Set.ext fun α ↦ ?_
  have hiff : α ∈ imageCardLayer (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))) (n - 1) ↔
      dualOrderPreservingEquiv n α ∈
        imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) := by
    rw [mem_imageCardLayer_iff, mem_imageCardLayer_iff,
      dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff, dualChain_firstElem,
      imSet_dualOrderPreservingEquiv,
      Set.ncard_image_of_injective _ (Function.Involutive.bijective dualChain_dualChain).injective]
  rw [hiff, imageCardLayer_leftZeroDivisorSet_first_pred hn, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi1, hin, h⟩
    refine ⟨n - i, by omega, by omega, ?_⟩
    have h' := congrArg (dualOrderPreservingEquiv n) h
    simpa only [dualOrderPreservingEquiv_apply_self, dualOrderPreservingEquiv_gammaTrans] using h'
  · rintro ⟨i, hi1, hin, rfl⟩
    exact ⟨n - i, by omega, by omega, dualOrderPreservingEquiv_betaTrans i hi1 hin⟩

/-! ### 2. Interval-Image Transformations: Counterexample and Sharp Repaired Ranks -/

/-- The identity transformation $1_n$ belongs to $\mathcal{IO}_n$. -/
theorem one_mem_intervalOrderPreservingSubsemigroup (n : ℕ) :
    (1 : OrderPreservingChain n) ∈ intervalOrderPreservingSubsemigroup n := by
  rw [mem_intervalOrderPreservingSubsemigroup_iff, imSet_one]; exact Set.ordConnected_univ

private lemma ordConnected_imSet_gammaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (imSet (gammaTrans i hi1 hin)).OrdConnected := by
  rw [ordConnected_imSet_iff_step_le_one]; intro x y hxy
  rw [coe_gammaTrans_apply, coe_gammaTrans_apply]; have := x.2.1; have := y.2.1; split_ifs <;> omega

private lemma ordConnected_imSet_betaTrans {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (imSet (betaTrans i hi1 hin)).OrdConnected := by
  rw [ordConnected_imSet_iff_step_le_one]; intro x y hxy
  rw [coe_betaTrans_apply, coe_betaTrans_apply]; split_ifs <;> omega

private lemma gammaTrans_mem_singularInterval {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    gammaTrans i hi1 hin ∈ singularIntervalOrderPreserving n := by
  rw [mem_singularIntervalOrderPreserving_iff]
  refine ⟨ordConnected_imSet_gammaTrans i hi1 hin, fun h1 ↦ ?_⟩
  have hcard := congrArg (fun α ↦ (imSet α).ncard) h1
  rw [imSet_gammaTrans, ncard_univ_sdiff_singleton_chain, imSet_one, Set.ncard_univ,
    natCard_chain] at hcard; omega

private lemma betaTrans_mem_singularInterval {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    betaTrans i hi1 hin ∈ singularIntervalOrderPreserving n := by
  rw [mem_singularIntervalOrderPreserving_iff]
  refine ⟨ordConnected_imSet_betaTrans i hi1 hin, fun h1 ↦ ?_⟩
  have hcard := congrArg (fun α ↦ (imSet α).ncard) h1
  rw [imSet_betaTrans, ncard_univ_sdiff_singleton_chain, imSet_one, Set.ncard_univ,
    natCard_chain] at hcard; omega

/-- The ambient $(n - 1)$-element generator family
$\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\} \subseteq \mathcal{O}_n$ for $3 \le n$. -/
def ioGenSetCore {n : ℕ} (hn : 3 ≤ n) : Set (OrderPreservingChain n) :=
  {α | (∃ (i : ℕ) (hi1 : 1 ≤ i) (_ : i ≤ n - 2), α = gammaTrans (n := n) i hi1 (by omega)) ∨
    α = betaTrans (n := n) (n - 1) (by omega) le_rfl}

lemma ioGenSetCore_def {n : ℕ} (hn : 3 ≤ n) :
    ioGenSetCore hn =
      {α | (∃ (i : ℕ) (hi1 : 1 ≤ i) (_ : i ≤ n - 2), α = gammaTrans (n := n) i hi1 (by omega)) ∨
        α = betaTrans (n := n) (n - 1) (by omega) le_rfl} := rfl

@[simp, grind =] lemma mem_ioGenSetCore_iff {n : ℕ} (hn : 3 ≤ n) {α : OrderPreservingChain n} :
    α ∈ ioGenSetCore hn ↔
      (∃ (i : ℕ) (hi1 : 1 ≤ i) (_ : i ≤ n - 2), α = gammaTrans (n := n) i hi1 (by omega)) ∨
        α = betaTrans (n := n) (n - 1) (by omega) le_rfl := Iff.rfl

/-- Subset $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\} \subseteq \mathcal{IO}_n \setminus
\{1_n\}$ viewed in the singular subsemigroup `singularIntervalOrderPreserving n`. -/
def ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) : Set (singularIntervalOrderPreserving n) :=
  {α | α.1 ∈ ioGenSetCore hn}

lemma ioSingularGenSet_def {n : ℕ} (hn : 3 ≤ n) :
    ioSingularGenSet hn = {α | α.1 ∈ ioGenSetCore hn} := rfl

@[simp, grind =] lemma mem_ioSingularGenSet_iff {n : ℕ} (hn : 3 ≤ n)
    {α : singularIntervalOrderPreserving n} :
    α ∈ ioSingularGenSet hn ↔ α.1 ∈ ioGenSetCore hn := Iff.rfl

/-- Subset $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\} \subseteq \mathcal{IO}_n$ viewed in
`intervalOrderPreservingSubsemigroup n`. -/
def ioSemigroupGenSet {n : ℕ} (hn : 3 ≤ n) : Set (intervalOrderPreservingSubsemigroup n) :=
  {α | α.1 ∈ ioGenSetCore hn}

lemma ioSemigroupGenSet_def {n : ℕ} (hn : 3 ≤ n) :
    ioSemigroupGenSet hn = {α | α.1 ∈ ioGenSetCore hn} := rfl

@[simp, grind =] lemma mem_ioSemigroupGenSet_iff {n : ℕ} (hn : 3 ≤ n)
    {α : intervalOrderPreservingSubsemigroup n} :
    α ∈ ioSemigroupGenSet hn ↔ α.1 ∈ ioGenSetCore hn := Iff.rfl

/-- Subset $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\} \subseteq \mathcal{IO}_n$ viewed in
`intervalOrderPreservingSubmonoid n`. -/
def ioMonoidGenSet {n : ℕ} (hn : 3 ≤ n) : Set (intervalOrderPreservingSubmonoid n) :=
  {α | α.1 ∈ ioGenSetCore hn}

lemma ioMonoidGenSet_def {n : ℕ} (hn : 3 ≤ n) :
    ioMonoidGenSet hn = {α | α.1 ∈ ioGenSetCore hn} := rfl

@[simp, grind =] lemma mem_ioMonoidGenSet_iff {n : ℕ} (hn : 3 ≤ n)
    {α : intervalOrderPreservingSubmonoid n} :
    α ∈ ioMonoidGenSet hn ↔ α.1 ∈ ioGenSetCore hn := Iff.rfl

/-- For every $3 \le n$, $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ does not generate
`intervalOrderPreservingSubsemigroup n` as a semigroup because $1_n$ is unreachable. -/
theorem not_isGeneratingSet_ioSemigroupGenSet {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGeneratingSet (ioSemigroupGenSet hn) := by
  rw [isGeneratingSet_iff_forall_mem]; intro hgen
  have hone := hgen ⟨1, one_mem_intervalOrderPreservingSubsemigroup n⟩
  have hne : ∀ z ∈ Subsemigroup.closure (ioSemigroupGenSet hn), z.1 ≠ 1 := fun z hz ↦
    Subsemigroup.closure_induction
      (fun a ha ↦ by
        rcases ha with ⟨i, hi1, _, h⟩ | h
        · exact (mem_singularIntervalOrderPreserving_iff.mp
            (h ▸ gammaTrans_mem_singularInterval i hi1 (by omega))).2
        · exact (mem_singularIntervalOrderPreserving_iff.mp
            (h ▸ betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl)).2)
      (fun _ _ _ _ ha _ hmul ↦ ha (mul_eq_one_iff.mp hmul).1) hz
  exact hne _ hone rfl

/-- Counterexample at $n = 3$: $\{\gamma_1, \beta_2\}$ is not a semigroup generating set of
$\mathcal{IO}_3$. -/
theorem not_isGeneratingSet_ioMinimalGenSet_three :
    ¬ IsGeneratingSet (ioSemigroupGenSet (by decide : 3 ≤ 3)) :=
  not_isGeneratingSet_ioSemigroupGenSet (by decide)

private lemma gammaTrans_mul_betaTrans_pred {n : ℕ} (hn : 3 ≤ n) (i : ℕ) (hi1 : 1 ≤ i)
    (hin2 : i ≤ n - 2) :
    gammaTrans (n := n) i hi1 (by omega) * betaTrans (n := n) (n - 1) (by omega) le_rfl =
      betaTrans (n := n) i hi1 (by omega) := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, coe_betaTrans_apply, coe_gammaTrans_apply, coe_betaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma betaTrans_pred_mul_gammaTrans_one {n : ℕ} (hn : 3 ≤ n) :
    betaTrans (n := n) (n - 1) (by omega) le_rfl * gammaTrans (n := n) 1 le_rfl (by omega) =
      gammaTrans (n := n) (n - 1) (by omega) le_rfl := by
  refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
  rw [mul_apply_chain, coe_gammaTrans_apply, coe_betaTrans_apply, coe_gammaTrans_apply]
  have := x.2.1; have := x.2.2; split_ifs <;> omega

private lemma gammaTrans_mem_closure_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (⟨gammaTrans i hi1 hin, gammaTrans_mem_singularInterval i hi1 hin⟩ :
      singularIntervalOrderPreserving n) ∈ Subsemigroup.closure (ioSingularGenSet hn) := by
  rcases eq_or_lt_of_le hin with rfl | hlt
  · have hprod : (⟨betaTrans (n := n) (n - 1) (by omega) le_rfl,
        betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl⟩ :
          singularIntervalOrderPreserving n) *
        ⟨gammaTrans (n := n) 1 le_rfl (by omega),
          gammaTrans_mem_singularInterval 1 le_rfl (by omega)⟩ =
        ⟨gammaTrans (n - 1) hi1 le_rfl, gammaTrans_mem_singularInterval (n - 1) hi1 le_rfl⟩ :=
      Subtype.ext (betaTrans_pred_mul_gammaTrans_one hn)
    rw [← hprod]
    exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (Or.inr rfl))
      (Subsemigroup.subset_closure (Or.inl ⟨1, le_rfl, by omega, rfl⟩))
  · exact Subsemigroup.subset_closure (Or.inl ⟨i, hi1, by omega, rfl⟩)

private lemma betaTrans_mem_closure_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (⟨betaTrans i hi1 hin, betaTrans_mem_singularInterval i hi1 hin⟩ :
      singularIntervalOrderPreserving n) ∈ Subsemigroup.closure (ioSingularGenSet hn) := by
  rcases eq_or_lt_of_le hin with rfl | hlt
  · exact Subsemigroup.subset_closure (Or.inr rfl)
  · have hprod : (⟨gammaTrans (n := n) i hi1 (by omega),
        gammaTrans_mem_singularInterval i hi1 (by omega)⟩ :
          singularIntervalOrderPreserving n) *
        ⟨betaTrans (n := n) (n - 1) (by omega) le_rfl,
          betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl⟩ =
        ⟨betaTrans i hi1 hin, betaTrans_mem_singularInterval i hi1 hin⟩ :=
      Subtype.ext (gammaTrans_mul_betaTrans_pred hn i hi1 (by omega))
    rw [← hprod]
    exact Subsemigroup.mul_mem _
      (Subsemigroup.subset_closure (Or.inl ⟨i, hi1, by omega, rfl⟩))
      (Subsemigroup.subset_closure (Or.inr rfl))

private lemma exists_lift_gammaTrans_of_not_last {n : ℕ} (hn : 3 ≤ n)
    {α : OrderPreservingChain n} (hord : (imSet α).OrdConnected)
    (hcard : (imSet α).ncard ≤ n - 2)
    (hnot : lastElem (by omega : 1 ≤ n) ∉ imSet α) :
    ∃ (δ : OrderPreservingChain n) (c : ℕ) (hc1 : 1 ≤ c) (hcn : c ≤ n - 1),
      (imSet δ).OrdConnected ∧ (imSet δ).ncard = (imSet α).ncard + 1 ∧
      α = δ * gammaTrans c hc1 hcn := by
  have hne1 : α ≠ 1 := fun h1 ↦ by
    rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hcard; omega
  obtain ⟨i, hi1, hin, hieq⟩ := exists_adj_eq_of_ne_one hne1
  have hval_lt : ∀ x : Chain n, (α.1.unop x).1 ≤ n - 1 := fun x ↦ by
    rcases eq_or_lt_of_le (α.1.unop x).2.2 with heq | hlt
    · exfalso
      have heq' : α.1.unop x = lastElem (by omega) := Subtype.ext heq
      exact hnot (heq' ▸ apply_mem_imSet α x)
    · omega
  let cElem : Chain n := α.1.unop (chainElem i hi1 (by omega))
  have hc_val : cElem.1 = (α.1.unop (chainElem i hi1 (by omega))).1 := rfl
  have hc1 : 1 ≤ cElem.1 := cElem.2.1
  have hcn : cElem.1 ≤ n - 1 := hval_lt _
  let δFun : Chain n → Chain n := fun x ↦
    if x.1 ≤ i then α.1.unop x
    else chainElem ((α.1.unop x).1 + 1) (by omega) (by have := hval_lt x; omega)
  have hδ_mono : Monotone δFun := by
    intro x y hxy; dsimp only [δFun]
    have hmono : (α.1.unop x).1 ≤ (α.1.unop y).1 := apply_mono α hxy
    split_ifs with hx hy hy
    · exact apply_mono α hxy
    · change (α.1.unop x).1 ≤ ((α.1.unop y).1 + 1); omega
    · have hle : x.1 ≤ y.1 := hxy; omega
    · rw [chainElem_le_chainElem]; omega
  let δ : OrderPreservingChain n := mkOrderPreserving δFun hδ_mono
  have hδ_apply : ∀ x : Chain n, (δ.1.unop x).1 =
      if x.1 ≤ i then (α.1.unop x).1 else (α.1.unop x).1 + 1 := by
    intro x
    have h1 : δ.1.unop x = δFun x := mkOrderPreserving_apply δFun hδ_mono x
    rw [h1]; dsimp only [δFun]; split_ifs <;> rfl
  have hmul : α = δ * gammaTrans cElem.1 hc1 hcn := by
    refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
    rw [mul_apply_chain, coe_gammaTrans_apply, hδ_apply]
    by_cases hx : x.1 ≤ i
    · have hxc : (α.1.unop x).1 ≤ cElem.1 :=
        apply_mono α (show x ≤ chainElem i hi1 (by omega) by change x.1 ≤ i; exact hx)
      rw [ite_eq_left hx, ite_eq_left hxc]
    · have hcx : cElem.1 ≤ (α.1.unop x).1 := by
        have h1 : (α.1.unop (chainElem (i + 1) (by omega) (by omega))).1 ≤ (α.1.unop x).1 :=
          apply_mono α (by change i + 1 ≤ x.1; omega)
        rw [hc_val, congrArg Subtype.val hieq]; exact h1
      split_ifs <;> omega
  have hδ_ord : (imSet δ).OrdConnected := by
    rw [ordConnected_imSet_iff_step_le_one]
    have hα_step := ordConnected_imSet_iff_step_le_one.mp hord
    intro x y hxy
    have hst := hα_step x y hxy
    rw [hδ_apply, hδ_apply]
    split_ifs with hy hx hx
    · exact hst
    · have hmy : (α.1.unop y).1 ≤ (α.1.unop x).1 := apply_mono α (by change y.1 ≤ x.1; omega)
      omega
    · have hxi : x = chainElem i hi1 (by omega) := Subtype.ext (by rw [coe_chainElem]; omega)
      have hyi : y = chainElem (i + 1) (by omega) (by omega) :=
        Subtype.ext (by rw [coe_chainElem]; omega)
      have heq_xy : (α.1.unop y).1 = (α.1.unop x).1 := by
        rw [hxi, hyi]; exact congrArg Subtype.val hieq.symm
      omega
    · omega
  have hδ_card : (imSet δ).ncard = (imSet α).ncard + 1 := by
    let cp1 : Chain n := chainElem (cElem.1 + 1) (by omega) (by omega)
    have hcp1_mem : cp1 ∈ imSet δ := by
      refine mem_imSet_iff.mpr ⟨chainElem (i + 1) (by omega) (by omega), Subtype.ext ?_⟩
      rw [hδ_apply, coe_chainElem, coe_chainElem]
      have heq_val : (α.1.unop (chainElem (i + 1) (by omega) (by omega))).1 = cElem.1 :=
        congrArg Subtype.val hieq.symm
      split_ifs <;> omega
    have hc_mem : cElem ∈ imSet δ \ {cp1} := by
      refine ⟨mem_imSet_iff.mpr ⟨chainElem i hi1 (by omega), Subtype.ext ?_⟩, ?_⟩
      · rw [hδ_apply, coe_chainElem, ← hc_val]; split_ifs <;> omega
      · rw [Set.mem_singleton_iff]; intro heq
        have := congrArg Subtype.val heq; rw [coe_chainElem] at this; omega
    have him_sub : imSet α ⊆
        ((gammaTrans cElem.1 hc1 hcn).1.unop : Chain n → Chain n) '' (imSet δ \ {cp1}) := by
      rw [hmul, imSet_mul]
      rintro _ ⟨u, hu, rfl⟩
      by_cases huc : u = cp1
      · refine ⟨cElem, hc_mem, Subtype.ext ?_⟩
        rw [huc, coe_gammaTrans_apply, coe_gammaTrans_apply, coe_chainElem]
        split_ifs <;> omega
      · exact ⟨u, ⟨hu, huc⟩, rfl⟩
    let liftVal : Chain n → Chain n := fun y ↦
      if y.1 ≤ cElem.1 then y
      else if h : y.1 < n then chainElem (y.1 + 1) (by omega) (by omega) else y
    have hδ_sub : imSet δ \ {cp1} ⊆ liftVal '' imSet α := by
      rintro u ⟨hu, hu_ne⟩
      rw [Set.mem_singleton_iff] at hu_ne
      have hu_ne' : u.1 ≠ cElem.1 + 1 := fun h ↦ hu_ne (Subtype.ext h)
      refine ⟨(gammaTrans cElem.1 hc1 hcn).1.unop u, ?_, Subtype.ext ?_⟩
      · rw [hmul, imSet_mul]; exact ⟨u, hu, rfl⟩
      · dsimp only [liftVal]
        have := u.2.1; have := u.2.2
        split_ifs with h1 h2
        · rw [coe_gammaTrans_apply] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        · rw [coe_chainElem, coe_gammaTrans_apply]
          rw [coe_gammaTrans_apply] at h1 h2; split_ifs at h1 h2 ⊢ <;> omega
        · rw [coe_gammaTrans_apply] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
    have hle1 : (imSet α).ncard ≤ (imSet δ \ {cp1}).ncard :=
      (Set.ncard_le_ncard him_sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have hle2 : (imSet δ \ {cp1}).ncard ≤ (imSet α).ncard :=
      (Set.ncard_le_ncard hδ_sub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have hdiff := Set.ncard_sdiff_singleton_add_one hcp1_mem (Set.toFinite _)
    omega
  exact ⟨δ, cElem.1, hc1, hcn, hδ_ord, hδ_card, hmul⟩

private lemma dual_mem_singularInterval {n : ℕ} {α : OrderPreservingChain n}
    (hα : α ∈ singularIntervalOrderPreserving n) :
    dualOrderPreservingEquiv n α ∈ singularIntervalOrderPreserving n := by
  obtain ⟨hord, hne1⟩ := mem_singularIntervalOrderPreserving_iff.mp hα
  refine mem_singularIntervalOrderPreserving_iff.mpr ⟨?_, fun h1 ↦ hne1 ?_⟩
  · rw [ordConnected_imSet_iff_step_le_one] at hord ⊢; intro x y hxy
    rw [dualOrderPreservingEquiv_apply, dualOrderPreservingEquiv_apply,
      coe_dualChain, coe_dualChain]
    have hst := hord (dualChain y) (dualChain x)
      (by rw [coe_dualChain, coe_dualChain]; have := x.2.2; have := y.2.2; omega)
    have := (α.1.unop (dualChain x)).2.2; have := (α.1.unop (dualChain y)).2.2; omega
  · simpa only [dualOrderPreservingEquiv_apply_self, map_one] using
      congrArg (dualOrderPreservingEquiv n) h1

private lemma dual_mem_closure_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n)
    {z : singularIntervalOrderPreserving n}
    (hz : z ∈ Subsemigroup.closure (ioSingularGenSet hn)) :
    (⟨dualOrderPreservingEquiv n z.1, dual_mem_singularInterval z.2⟩ :
      singularIntervalOrderPreserving n) ∈ Subsemigroup.closure (ioSingularGenSet hn) := by
  refine Subsemigroup.closure_induction (fun a ha ↦ ?_) (fun a b _ _ ha hb ↦ ?_) hz
  · rcases ha with ⟨i, hi1, _, h⟩ | h
    · have ha_eq : dualOrderPreservingEquiv n a.1 =
          betaTrans (n := n) (n - i) (by omega) (by omega) := by
        rw [h, dualOrderPreservingEquiv_gammaTrans]
      have heq : (⟨dualOrderPreservingEquiv n a.1, dual_mem_singularInterval a.2⟩ :
          singularIntervalOrderPreserving n) =
          ⟨betaTrans (n := n) (n - i) (by omega) (by omega),
            betaTrans_mem_singularInterval (n - i) (by omega) (by omega)⟩ := Subtype.ext ha_eq
      rw [heq]; exact betaTrans_mem_closure_ioSingularGenSet hn (n - i) (by omega) (by omega)
    · have ha_eq : dualOrderPreservingEquiv n a.1 =
          gammaTrans (n := n) 1 le_rfl (by omega) := by
        refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
        rw [h, dualOrderPreservingEquiv_betaTrans, coe_gammaTrans_apply, coe_gammaTrans_apply]
        split_ifs <;> omega
      have heq : (⟨dualOrderPreservingEquiv n a.1, dual_mem_singularInterval a.2⟩ :
          singularIntervalOrderPreserving n) =
          ⟨gammaTrans (n := n) 1 le_rfl (by omega),
            gammaTrans_mem_singularInterval 1 le_rfl (by omega)⟩ := Subtype.ext ha_eq
      rw [heq]; exact gammaTrans_mem_closure_ioSingularGenSet hn 1 le_rfl (by omega)
  · have hmul : (⟨dualOrderPreservingEquiv n (a * b).1,
        dual_mem_singularInterval (a * b).2⟩ : singularIntervalOrderPreserving n) =
        ⟨dualOrderPreservingEquiv n a.1, dual_mem_singularInterval a.2⟩ *
          ⟨dualOrderPreservingEquiv n b.1, dual_mem_singularInterval b.2⟩ :=
      Subtype.ext (map_mul (dualOrderPreservingEquiv n) a.1 b.1)
    rw [hmul]; exact Subsemigroup.mul_mem _ ha hb

private lemma dual_not_last_of_not_first {n : ℕ} (hn : 2 ≤ n) {α : OrderPreservingChain n}
    (hfirst : firstElem (by omega : 1 ≤ n) ∉ imSet α) :
    lastElem (by omega : 1 ≤ n) ∉ imSet (dualOrderPreservingEquiv n α) := by
  rw [← mem_leftZeroDivisorSet_first_iff_not_last hn, ← dualChain_lastElem,
    dualOrderPreservingEquiv_mem_leftZeroDivisorSet_iff, dualChain_dualChain,
    mem_leftZeroDivisorSet_last_iff_not_first hn]
  exact hfirst

/-- For $3 \le n$, `ioSingularGenSet hn` generates $\mathcal{IO}_n \setminus \{1_n\}$. -/
theorem isGeneratingSet_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) :
    IsGeneratingSet (ioSingularGenSet hn) := by
  rw [isGeneratingSet_iff_forall_mem]
  have hfrom_nl : ∀ (d : ℕ),
      (∀ α : singularIntervalOrderPreserving n,
        lastElem (by omega : 1 ≤ n) ∉ imSet α.1 → n - 1 - (imSet α.1).ncard = d →
        α ∈ Subsemigroup.closure (ioSingularGenSet hn)) →
      ∀ α : singularIntervalOrderPreserving n,
        n - 1 - (imSet α.1).ncard = d → α ∈ Subsemigroup.closure (ioSingularGenSet hn) := by
    intro d hnl α hd
    by_cases hlast : lastElem (by omega : 1 ≤ n) ∉ imSet α.1
    · exact hnl α hlast hd
    · push Not at hlast
      obtain ⟨hord, hne1⟩ := mem_singularIntervalOrderPreserving_iff.mp α.2
      have hfirst : firstElem (by omega : 1 ≤ n) ∉ imSet α.1 := fun hf ↦
        hne1 (ncard_imSet_eq_iff_eq_one.mp (by
          have huniv : imSet α.1 = Set.univ := Set.ext fun y ↦ ⟨fun _ ↦ Set.mem_univ y,
            fun _ ↦ hord.out hf hlast ⟨firstElem_le (by omega) y, le_lastElem (by omega) y⟩⟩
          rw [huniv, Set.ncard_univ, natCard_chain]))
      let αd : singularIntervalOrderPreserving n :=
        ⟨dualOrderPreservingEquiv n α.1, dual_mem_singularInterval α.2⟩
      have hcard : (imSet αd.1).ncard = (imSet α.1).ncard := by
        change (imSet (dualOrderPreservingEquiv n α.1)).ncard = _
        rw [imSet_dualOrderPreservingEquiv, Set.ncard_image_of_injective _
          (Function.Involutive.bijective dualChain_dualChain).injective]
      have hself : (⟨dualOrderPreservingEquiv n αd.1, dual_mem_singularInterval αd.2⟩ :
          singularIntervalOrderPreserving n) = α :=
        Subtype.ext (dualOrderPreservingEquiv_apply_self α.1)
      exact hself ▸ dual_mem_closure_ioSingularGenSet hn
        (hnl αd (dual_not_last_of_not_first (by omega) hfirst) (by omega))
  suffices hall : ∀ (d : ℕ) (α : singularIntervalOrderPreserving n),
      n - 1 - (imSet α.1).ncard = d → α ∈ Subsemigroup.closure (ioSingularGenSet hn) from
    fun α ↦ hall _ α rfl
  intro d; induction d with
  | zero =>
    refine hfrom_nl 0 fun α hlast hd ↦ ?_
    have hle_n := ncard_imSet_le α.1
    have hne_n : (imSet α.1).ncard ≠ n := fun h ↦
      (mem_singularIntervalOrderPreserving_iff.mp α.2).2 (ncard_imSet_eq_iff_eq_one.mp h)
    have hmem : α.1 ∈ imageCardLayer (leftZeroDivisorSet (firstElem (by omega))) (n - 1) := by
      rw [mem_imageCardLayer_iff, mem_leftZeroDivisorSet_first_iff_not_last (by omega)]
      exact ⟨hlast, by omega⟩
    rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega), Set.mem_ofPred_eq] at hmem
    obtain ⟨i, hi1, hin, hi_eq⟩ := hmem
    have heq : α = ⟨gammaTrans i hi1 hin, gammaTrans_mem_singularInterval i hi1 hin⟩ :=
      Subtype.ext hi_eq
    exact heq ▸ gammaTrans_mem_closure_ioSingularGenSet hn i hi1 hin
  | succ d ih =>
    refine hfrom_nl (d + 1) fun α hlast hd ↦ ?_
    obtain ⟨δ, c, hc1, hcn, hδ_ord, hδ_card, hmul⟩ :=
      exists_lift_gammaTrans_of_not_last hn
        (mem_singularIntervalOrderPreserving_iff.mp α.2).1 (by omega) hlast
    have hδ_mem : δ ∈ singularIntervalOrderPreserving n :=
      mem_singularIntervalOrderPreserving_iff.mpr ⟨hδ_ord, fun h1 ↦ by
        rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hδ_card; omega⟩
    have heq : α = ⟨δ, hδ_mem⟩ * ⟨gammaTrans c hc1 hcn,
        gammaTrans_mem_singularInterval c hc1 hcn⟩ := Subtype.ext hmul
    exact heq ▸ Subsemigroup.mul_mem _
      (ih ⟨δ, hδ_mem⟩ (by change n - 1 - (imSet δ).ncard = d; omega))
      (gammaTrans_mem_closure_ioSingularGenSet hn c hc1 hcn)

/-- Cardinality of `ioSingularGenSet hn` is $n - 1$. -/
theorem ncard_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) :
    (ioSingularGenSet hn).ncard = n - 1 := by
  let f : Fin (n - 1) → singularIntervalOrderPreserving n := fun k ↦
    if hk : k.1 < n - 2 then
      ⟨gammaTrans (n := n) (k.1 + 1) (by omega) (by omega),
        gammaTrans_mem_singularInterval (k.1 + 1) (by omega) (by omega)⟩
    else
      ⟨betaTrans (n := n) (n - 1) (by omega) le_rfl,
        betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl⟩
  have hrange : Set.range f = ioSingularGenSet hn := by
    ext α; simp only [Set.mem_range, mem_ioSingularGenSet_iff, mem_ioGenSetCore_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩; dsimp only [f]; split_ifs with hk
      · exact Or.inl ⟨k.1 + 1, by omega, by omega, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, hi1, hin2, hi_eq⟩ | hb_eq)
      · refine ⟨⟨i - 1, by omega⟩, Subtype.ext ?_⟩
        dsimp only [f]; split_ifs with hk
        · refine orderPreservingChain_ext fun x ↦ Subtype.ext ?_
          rw [hi_eq, coe_gammaTrans_apply, coe_gammaTrans_apply]; split_ifs <;> omega
        · omega
      · refine ⟨⟨n - 2, by omega⟩, Subtype.ext ?_⟩
        dsimp only [f]; split_ifs with hk
        · omega
        · exact hb_eq.symm
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hval : (f k₁).1 = (f k₂).1 := congrArg Subtype.val heq
    dsimp only [f] at hval; split_ifs at hval with hk₁ hk₂ hk₂
    · refine Fin.ext ?_; by_contra hne
      have hval' : gammaTrans (n := n) (k₁.1 + 1) (by omega) (by omega) =
          gammaTrans (n := n) (k₂.1 + 1) (by omega) (by omega) := hval
      have hcoll : ((gammaTrans (n := n) (k₂.1 + 1) (by omega) (by omega)).1.unop
          (chainElem (k₁.1 + 1) (by omega) (by omega))).1 =
          ((gammaTrans (n := n) (k₂.1 + 1) (by omega) (by omega)).1.unop
            (chainElem (k₁.1 + 2) (by omega) (by omega))).1 := by
        rw [← hval', coe_gammaTrans_apply, coe_gammaTrans_apply, coe_chainElem, coe_chainElem]
        split_ifs <;> omega
      rw [coe_gammaTrans_apply, coe_gammaTrans_apply, coe_chainElem, coe_chainElem] at hcoll
      split_ifs at hcoll <;> omega
    · exfalso; have him := congrArg imSet hval; rw [imSet_gammaTrans, imSet_betaTrans] at him
      have hmem : lastElem (by omega : 1 ≤ n) ∈
          (Set.univ : Set (Chain n)) \ {firstElem (by omega)} :=
        ⟨Set.mem_univ _, (firstElem_ne_lastElem (by omega)).symm⟩
      rw [← him, Set.mem_sdiff, Set.mem_singleton_iff] at hmem; exact hmem.2 rfl
    · exfalso; have him := congrArg imSet hval.symm; rw [imSet_gammaTrans, imSet_betaTrans] at him
      have hmem : lastElem (by omega : 1 ≤ n) ∈
          (Set.univ : Set (Chain n)) \ {firstElem (by omega)} :=
        ⟨Set.mem_univ _, (firstElem_ne_lastElem (by omega)).symm⟩
      rw [← him, Set.mem_sdiff, Set.mem_singleton_iff] at hmem; exact hmem.2 rfl
    · exact Fin.ext (by omega)
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]

private lemma le_ncard_of_isGeneratingSet_singularInterval {n : ℕ} (hn : 3 ≤ n)
    {A : Set (singularIntervalOrderPreserving n)} (hA : IsGeneratingSet A) :
    n - 1 ≤ A.ncard := by
  classical
  have hex : ∀ k : Fin (n - 1), ∃ a ∈ A,
      a.1.1.unop (chainElem (k.1 + 1) (by omega) (by omega)) =
        a.1.1.unop (chainElem (k.1 + 2) (by omega) (by omega)) ∧
      ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
        a.1.1.unop (chainElem j hj1 (by omega)) =
          a.1.1.unop (chainElem (j + 1) (by omega) (by omega)) → j = k.1 + 1 := by
    intro k
    have hmem := (isGeneratingSet_iff_forall_mem.mp hA)
      ⟨gammaTrans (n := n) (k.1 + 1) (by omega) (by omega),
        gammaTrans_mem_singularInterval (k.1 + 1) (by omega) (by omega)⟩
    obtain ⟨a, l, haA, _, hfold⟩ := mem_closure_iff_exists_list.mp hmem
    have hmul_aux : ∀ (m : List (singularIntervalOrderPreserving n))
        (x : singularIntervalOrderPreserving n),
        ∃ b : OrderPreservingChain n, (m.foldl (· * ·) x).1 = x.1 * b := by
      intro m; induction m with
      | nil => intro x; exact ⟨1, (mul_one x.1).symm⟩
      | cons hd tl ih =>
        intro x; obtain ⟨b, hb⟩ := ih (x * hd)
        exact ⟨hd.1 * b, hb.trans (mul_assoc x.1 hd.1 b)⟩
    obtain ⟨b, hb_aux⟩ := hmul_aux l a
    have hfold' : (l.foldl (· * ·) a).1 =
        gammaTrans (n := n) (k.1 + 1) (by omega) (by omega) :=
      congrArg Subtype.val hfold
    have hb : a.1 * b = gammaTrans (n := n) (k.1 + 1) (by omega) (by omega) :=
      hb_aux.symm.trans hfold'
    obtain ⟨i₀, hi₀1, hi₀n, hi₀_eq⟩ :=
      exists_adj_eq_of_ne_one (mem_singularIntervalOrderPreserving_iff.mp a.2).2
    have hall : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1),
        a.1.1.unop (chainElem j hj1 (by omega)) =
          a.1.1.unop (chainElem (j + 1) (by omega) (by omega)) → j = k.1 + 1 := by
      intro j hj1 hjn hjeq
      have hγ_eq : ((gammaTrans (n := n) (k.1 + 1) (by omega) (by omega)).1.unop
          (chainElem j hj1 (by omega))).1 =
          ((gammaTrans (n := n) (k.1 + 1) (by omega) (by omega)).1.unop
            (chainElem (j + 1) (by omega) (by omega))).1 := by
        rw [← hb, mul_apply_chain, mul_apply_chain, hjeq]
      rw [coe_gammaTrans_apply, coe_gammaTrans_apply, coe_chainElem, coe_chainElem] at hγ_eq
      split_ifs at hγ_eq <;> omega
    have hi₀_k := hall i₀ hi₀1 hi₀n hi₀_eq
    have hi₀_eq' : a.1.1.unop (chainElem (n := n) (k.1 + 1) (by omega) (by omega)) =
        a.1.1.unop (chainElem (n := n) (k.1 + 2) (by omega) (by omega)) := by
      have hc1 : chainElem (n := n) (k.1 + 1) (by omega) (by omega) =
          chainElem i₀ hi₀1 (by omega) := Subtype.ext (by rw [coe_chainElem, coe_chainElem]; omega)
      have hc2 : chainElem (n := n) (k.1 + 2) (by omega) (by omega) =
          chainElem (i₀ + 1) (by omega) (by omega) :=
        Subtype.ext (by rw [coe_chainElem, coe_chainElem]; omega)
      exact (congrArg a.1.1.unop hc1).trans (hi₀_eq.trans (congrArg a.1.1.unop hc2.symm))
    exact ⟨a, haA, hi₀_eq', hall⟩
  let g : Fin (n - 1) → A := fun k ↦ ⟨(hex k).choose, (hex k).choose_spec.1⟩
  have hinj : Function.Injective g := fun k₁ k₂ hg ↦ by
    have ha_eq : (hex k₁).choose = (hex k₂).choose := congrArg Subtype.val hg
    have hcoll1 := (hex k₁).choose_spec.2.1
    rw [ha_eq] at hcoll1
    have := (hex k₂).choose_spec.2.2 (k₁.1 + 1) (by omega) (by omega) hcoll1
    exact Fin.ext (by omega)
  have hle := Nat.card_le_card_of_injective g hinj
  rwa [Nat.card_fin, Nat.card_coe_set_eq] at hle

/-- For $3 \le n$, `ioSingularGenSet hn` is a minimal semigroup generating set of
$\mathcal{IO}_n \setminus \{1_n\}$. -/
theorem isMinimalGeneratingSet_ioSingularGenSet {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalGeneratingSet (ioSingularGenSet hn) := by
  refine isMinimalGeneratingSet_of_isGeneratingSet_of_forall_le
    (isGeneratingSet_ioSingularGenSet hn) fun B hB ↦ ?_
  rw [ncard_ioSingularGenSet hn]; exact le_ncard_of_isGeneratingSet_singularInterval hn hB

/-- For $3 \le n$, the semigroup rank of $\mathcal{IO}_n \setminus \{1_n\}$ is $n - 1$. -/
theorem semigroupRank_singularIntervalOrderPreserving {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (singularIntervalOrderPreserving n) = n - 1 := by
  refine (semigroupRank_eq_of_isGeneratingSet_of_forall_le
    (isGeneratingSet_ioSingularGenSet hn) fun B hB ↦ ?_).trans (ncard_ioSingularGenSet hn)
  rw [ncard_ioSingularGenSet hn]; exact le_ncard_of_isGeneratingSet_singularInterval hn hB

private lemma filter_one_submonoidClosure {n : ℕ}
    {M : Set (intervalOrderPreservingSubmonoid n)}
    {w : intervalOrderPreservingSubmonoid n} (hw_cl : w ∈ Submonoid.closure M) (hw : w.1 ≠ 1) :
    (⟨w.1, mem_singularIntervalOrderPreserving_iff.mpr ⟨w.2, hw⟩⟩ :
      singularIntervalOrderPreserving n) ∈
      Subsemigroup.closure
        {z : singularIntervalOrderPreserving n |
          (⟨z.1, (mem_singularIntervalOrderPreserving_iff.mp z.2).1⟩ :
            intervalOrderPreservingSubmonoid n) ∈ M \ {1}} := by
  refine Submonoid.closure_induction
    (fun b hb hb_ne1 ↦ Subsemigroup.subset_closure
      ⟨hb, fun h1 ↦ hb_ne1 (congrArg Subtype.val (Set.mem_singleton_iff.mp h1))⟩)
    (fun h1 ↦ False.elim (h1 rfl))
    (fun a b _ _ ha hb hab_ne1 ↦ ?_) hw_cl hw
  by_cases ha1 : a.1 = 1
  · have hb_ne1 : b.1 ≠ 1 := fun hb1 ↦ hab_ne1 (by change a.1 * b.1 = 1; rw [ha1, hb1, mul_one])
    have heq : (⟨(a * b).1, mem_singularIntervalOrderPreserving_iff.mpr ⟨(a * b).2, hab_ne1⟩⟩ :
        singularIntervalOrderPreserving n) =
        ⟨b.1, mem_singularIntervalOrderPreserving_iff.mpr ⟨b.2, hb_ne1⟩⟩ :=
      Subtype.ext (by change a.1 * b.1 = b.1; rw [ha1, one_mul])
    rw [heq]; exact hb hb_ne1
  · by_cases hb1 : b.1 = 1
    · have heq : (⟨(a * b).1, mem_singularIntervalOrderPreserving_iff.mpr ⟨(a * b).2, hab_ne1⟩⟩ :
          singularIntervalOrderPreserving n) =
          ⟨a.1, mem_singularIntervalOrderPreserving_iff.mpr ⟨a.2, ha1⟩⟩ :=
        Subtype.ext (by change a.1 * b.1 = a.1; rw [hb1, mul_one])
      rw [heq]; exact ha ha1
    · exact Subsemigroup.mul_mem _ (ha ha1) (hb hb1)

/-- Every monoid generating set of `intervalOrderPreservingSubmonoid n` ($3 \le n$) has cardinality
at least $n - 1$. -/
theorem le_ncard_of_submonoidClosure_eq_top {n : ℕ} (hn : 3 ≤ n)
    {M : Set (intervalOrderPreservingSubmonoid n)} (hM : Submonoid.closure M = ⊤) :
    n - 1 ≤ M.ncard := by
  let emb : singularIntervalOrderPreserving n → intervalOrderPreservingSubmonoid n :=
    fun z ↦ ⟨z.1, (mem_singularIntervalOrderPreserving_iff.mp z.2).1⟩
  let M' : Set (singularIntervalOrderPreserving n) := {z | emb z ∈ M \ {1}}
  have hM'_gen : IsGeneratingSet M' := isGeneratingSet_iff_forall_mem.mpr fun z ↦
    filter_one_submonoidClosure (hM ▸ Submonoid.mem_top (emb z))
      (mem_singularIntervalOrderPreserving_iff.mp z.2).2
  have hinj : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : intervalOrderPreservingSubmonoid n → _) h)
  have him : emb '' M' ⊆ M := by rintro _ ⟨z, hz, rfl⟩; exact hz.1
  calc
    n - 1 ≤ M'.ncard := le_ncard_of_isGeneratingSet_singularInterval hn hM'_gen
    _ = (emb '' M').ncard := (Set.ncard_image_of_injective M' hinj).symm
    _ ≤ M.ncard := Set.ncard_le_ncard him (Set.toFinite _)

/-- For $3 \le n$, `ioMonoidGenSet hn` generates `intervalOrderPreservingSubmonoid n` as a monoid
(`Submonoid.closure`). -/
theorem submonoidClosure_ioGenSet_eq_top {n : ℕ} (hn : 3 ≤ n) :
    Submonoid.closure (ioMonoidGenSet hn) = ⊤ := by
  rw [eq_top_iff]; intro x _
  by_cases hx1 : x.1 = 1
  · have hx_eq : x = 1 := Subtype.ext hx1
    rw [hx_eq]; exact Submonoid.one_mem _
  · have hx_sing : x.1 ∈ singularIntervalOrderPreserving n :=
      mem_singularIntervalOrderPreserving_iff.mpr ⟨x.2, hx1⟩
    have hmap : ∀ z ∈ Subsemigroup.closure (ioSingularGenSet hn),
        (⟨z.1, (mem_singularIntervalOrderPreserving_iff.mp z.2).1⟩ :
          intervalOrderPreservingSubmonoid n) ∈ Submonoid.closure (ioMonoidGenSet hn) :=
      fun z hz ↦ Subsemigroup.closure_induction
        (fun a ha ↦ Submonoid.subset_closure ha)
        (fun _ _ _ _ ha hb ↦ Submonoid.mul_mem _ ha hb) hz
    exact hmap ⟨x.1, hx_sing⟩
      ((isGeneratingSet_iff_forall_mem.mp (isGeneratingSet_ioSingularGenSet hn)) ⟨x.1, hx_sing⟩)

/-- For $3 \le n$, inserting $1_n$ into $\{\gamma_1, \ldots, \gamma_{n-2}, \beta_{n-1}\}$ yields a
minimal semigroup generating set of $\mathcal{IO}_n$, giving $\mathrm{rank}(\mathcal{IO}_n) = n$.
-/
theorem semigroupRank_intervalOrderPreservingSubsemigroup {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (intervalOrderPreservingSubsemigroup n) = n := by
  let oneIO : intervalOrderPreservingSubsemigroup n :=
    ⟨1, one_mem_intervalOrderPreservingSubsemigroup n⟩
  let G : Set (intervalOrderPreservingSubsemigroup n) := insert oneIO (ioSemigroupGenSet hn)
  let emb : singularIntervalOrderPreserving n → intervalOrderPreservingSubsemigroup n :=
    fun z ↦ ⟨z.1, (mem_singularIntervalOrderPreserving_iff.mp z.2).1⟩
  have hinj_emb : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : intervalOrderPreservingSubsemigroup n → _) h)
  have hnot_mem : oneIO ∉ ioSemigroupGenSet hn := by
    rintro (⟨i, hi1, _, h⟩ | h)
    · exact (mem_singularIntervalOrderPreserving_iff.mp
        (h ▸ gammaTrans_mem_singularInterval i hi1 (by omega))).2 rfl
    · exact (mem_singularIntervalOrderPreserving_iff.mp
        (h ▸ betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl)).2 rfl
  have hG_gen : IsGeneratingSet G := isGeneratingSet_iff_forall_mem.mpr fun x ↦ by
    by_cases hx1 : x.1 = 1
    · have hx_eq : x = oneIO := Subtype.ext hx1
      rw [hx_eq]; exact Subsemigroup.subset_closure (Set.mem_insert _ _)
    · have hx_sing : x.1 ∈ singularIntervalOrderPreserving n :=
        mem_singularIntervalOrderPreserving_iff.mpr ⟨x.2, hx1⟩
      have hmap : ∀ z ∈ Subsemigroup.closure (ioSingularGenSet hn),
          emb z ∈ Subsemigroup.closure G :=
        fun z hz ↦ Subsemigroup.closure_induction
          (fun a ha ↦ Subsemigroup.subset_closure (Set.mem_insert_of_mem _ ha))
          (fun _ _ _ _ ha hb ↦ Subsemigroup.mul_mem _ ha hb) hz
      exact hmap ⟨x.1, hx_sing⟩
        ((isGeneratingSet_iff_forall_mem.mp (isGeneratingSet_ioSingularGenSet hn)) ⟨x.1, hx_sing⟩)
  have hbij : ioSemigroupGenSet hn = emb '' ioSingularGenSet hn := by
    ext y; simp only [Set.mem_image, mem_ioSemigroupGenSet_iff, mem_ioSingularGenSet_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy_sing : y.1 ∈ singularIntervalOrderPreserving n := by
        rcases hy with ⟨i, hi1, _, h⟩ | h
        · exact h ▸ gammaTrans_mem_singularInterval i hi1 (by omega)
        · exact h ▸ betaTrans_mem_singularInterval (n - 1) (by omega) le_rfl
      exact ⟨⟨y.1, hy_sing⟩, hy, Subtype.ext rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact hz
  have hG_card : G.ncard = n := by
    rw [Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _), hbij,
      Set.ncard_image_of_injective _ hinj_emb, ncard_ioSingularGenSet hn]; omega
  refine (semigroupRank_eq_of_isGeneratingSet_of_forall_le hG_gen fun B hB ↦ ?_).trans hG_card
  rw [hG_card]
  have hone_undec : IsUndecomposable oneIO := isUndecomposable_iff.mpr fun a b hab ↦
    Or.inl (Subtype.ext (mul_eq_one_iff.mp (congrArg Subtype.val hab.symm)).1)
  have hone_mem : oneIO ∈ B := hone_undec.mem_of_isGeneratingSet hB
  let toMon : intervalOrderPreservingSubsemigroup n → intervalOrderPreservingSubmonoid n :=
    fun u ↦ ⟨u.1, u.2⟩
  have htoMon_inj : Function.Injective toMon :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : intervalOrderPreservingSubmonoid n → _) h)
  let M : Set (intervalOrderPreservingSubmonoid n) := toMon '' (B \ {oneIO})
  have hM_top : Submonoid.closure M = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmap : ∀ u ∈ Subsemigroup.closure B, toMon u ∈ Submonoid.closure M :=
      fun u hu ↦ Subsemigroup.closure_induction
        (fun b hb ↦ by
          by_cases hb1 : b = oneIO
          · have h1 : toMon b = 1 := Subtype.ext (congrArg Subtype.val hb1)
            exact h1 ▸ Submonoid.one_mem _
          · exact Submonoid.subset_closure ⟨b, ⟨hb, hb1⟩, rfl⟩)
        (fun _ _ _ _ ha hb ↦ Submonoid.mul_mem _ ha hb) hu
    exact hmap ⟨x.1, x.2⟩ ((isGeneratingSet_iff_forall_mem.mp hB) ⟨x.1, x.2⟩)
  have hM_le : n - 1 ≤ (B \ {oneIO}).ncard := by
    have h1 := le_ncard_of_submonoidClosure_eq_top hn hM_top
    rwa [Set.ncard_image_of_injective _ htoMon_inj] at h1
  have hdiff := Set.ncard_sdiff_singleton_add_one hone_mem (Set.toFinite B)
  omega

/-- Counterexample rank at $n = 3$: $\mathrm{rank}(\mathcal{IO}_3) = 3 \ne 3 - 1$. -/
theorem semigroupRank_intervalOrderPreservingSubsemigroup_three_eq_three :
    semigroupRank (intervalOrderPreservingSubsemigroup 3) = 3 :=
  semigroupRank_intervalOrderPreservingSubsemigroup (by decide)


end Papers.arxiv_2507_04900
