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

/-!
# Zero-Divisors of Right Zero Elements in Order-Preserving Transformations

Structural characterizations, exact combinatorial cardinalities, non-truncation bounds, and
multiplicative-closure criteria for the sets $\mathsf{L}_k$, $\mathsf{R}_k$, and $\mathsf{Z}_k$ of
left, right, and two-sided zero-divisors with respect to the constant right-zero transformations
$\pi_k$ in the monoid $\mathcal{O}_n$ of order-preserving full transformations on the finite chain
$X_n = \{1, \ldots, n\}$, formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».leftZeroDivisorSet_first`,
  `Papers.«arxiv-2507.04900».ncard_leftZeroDivisorSet_first`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSet_last`,
  `Papers.«arxiv-2507.04900».ncard_leftZeroDivisorSet_last`: structure and cardinality of
  $\mathsf{L}_1$ and $\mathsf{L}_n$.
- `Papers.«arxiv-2507.04900».leftZeroDivisorSet_interior_eq_union`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSet_interior_eq_setOf`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorSubsemigroup_interior_eq_second`,
  `Papers.«arxiv-2507.04900».ncard_leftZeroDivisorSet_first_inter_last`,
  `Papers.«arxiv-2507.04900».ncard_leftZeroDivisorSet_interior`: union identity, subsemigroup
  coincidence $\mathsf{L}_2 = \cdots = \mathsf{L}_{n-1}$, and inclusion-exclusion cardinality of
  interior left zero-divisor sets $\mathsf{L}_k$.
- `Papers.«arxiv-2507.04900».rightZeroDivisorSet_eq_setOf`,
  `Papers.«arxiv-2507.04900».ncard_rightZeroDivisorSet_first`,
  `Papers.«arxiv-2507.04900».ncard_rightZeroDivisorSet_last`,
  `Papers.«arxiv-2507.04900».rightZeroDivisorSet_interior_subtrahend_le`,
  `Papers.«arxiv-2507.04900».ncard_rightZeroDivisorSet_interior`: image-and-fiber characterization
  and exact cardinalities of $\mathsf{R}_1$, $\mathsf{R}_n$, and interior $\mathsf{R}_k$.
- `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_first_two`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_last_two`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_second_three`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_first_eq_setOf`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_last_eq_setOf`,
  `Papers.«arxiv-2507.04900».ncard_twoSidedZeroDivisorSet_first`,
  `Papers.«arxiv-2507.04900».ncard_twoSidedZeroDivisorSet_last`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_interior_inner_subtrahend_le`,
  `Papers.«arxiv-2507.04900».twoSidedZeroDivisorSet_interior_subtrahend_le`,
  `Papers.«arxiv-2507.04900».ncard_twoSidedZeroDivisorSet_interior`: small-chain identities and
  exact cardinalities of $\mathsf{Z}_1$, $\mathsf{Z}_n$, and interior $\mathsf{Z}_k$.
- `Papers.«arxiv-2507.04900».mulClosed_rightZeroDivisorSet_iff`,
  `Papers.«arxiv-2507.04900».mulClosed_twoSidedZeroDivisorSet_iff`: characterization of when
  $\mathsf{R}_k$ and $\mathsf{Z}_k$ form subsemigroups of $\mathcal{O}_n$.

## Source correspondence

- Section 2 (`\label{sec2}`):
  - Lemma 1 (`\label{l1}`): `mem_leftZeroDivisorSet_first_iff`, `leftZeroDivisorSet_first`,
    `ncard_leftZeroDivisorSet_first`, `mem_leftZeroDivisorSet_last_iff`, `leftZeroDivisorSet_last`,
    `ncard_leftZeroDivisorSet_last`, `mem_leftZeroDivisorSet_interior_iff`,
    `leftZeroDivisorSet_interior_eq_setOf`, `leftZeroDivisorSet_interior_eq_union`,
    `ncard_leftZeroDivisorSet_first_inter_last`, `ncard_leftZeroDivisorSet_interior`.
  - Lemma 2 (`\label{l2}`): `rightZeroDivisorSet_eq_setOf`, `ncard_rightZeroDivisorSet_first`,
    `ncard_rightZeroDivisorSet_last`, `rightZeroDivisorSet_interior_subtrahend_le`,
    `ncard_rightZeroDivisorSet_interior`.
  - Small-$n$ remarks (lines 174, 182) and Lemma 3 (`\label{l3}`):
    `twoSidedZeroDivisorSet_first_two`, `twoSidedZeroDivisorSet_last_two`,
    `twoSidedZeroDivisorSet_second_three`, `twoSidedZeroDivisorSet_first_eq_setOf`,
    `twoSidedZeroDivisorSet_last_eq_setOf`, `ncard_twoSidedZeroDivisorSet_first`,
    `ncard_twoSidedZeroDivisorSet_last`, `twoSidedZeroDivisorSet_interior_inner_subtrahend_le`,
    `twoSidedZeroDivisorSet_interior_subtrahend_le`, `ncard_twoSidedZeroDivisorSet_interior`.
- Section 3 (`\label{sec3}`), opening paragraph (lines 209, 273):
  `mulClosed_rightZeroDivisorSet_iff`, `mulClosed_twoSidedZeroDivisorSet_iff`,
  `leftZeroDivisorSubsemigroup_interior_eq_second`.

-/

public section

namespace Papers.arxiv_2507_04900

/-! ### 1. Endpoint Image Membership and Punctured-Range Enumeration Helpers -/

/-- For $\alpha \in \mathcal{O}_n$, the minimum element $1$ lies in $\mathrm{Im}(\alpha)$ if and
only if $1\alpha = 1$. -/
@[grind =] theorem firstElem_mem_imSet_iff {n : ℕ} (hn : 1 ≤ n)
    {α : OrderPreservingChain n} :
    firstElem hn ∈ imSet α ↔ α.1.unop (firstElem hn) = firstElem hn := by
  rw [mem_imSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨firstElem hn, h⟩⟩
  have hle := apply_mono α (firstElem_le hn x)
  rw [hx] at hle
  exact le_antisymm hle (firstElem_le hn _)

/-- For $\alpha \in \mathcal{O}_n$, the maximum element $n$ lies in $\mathrm{Im}(\alpha)$ if and
only if $n\alpha = n$. -/
@[grind =] theorem lastElem_mem_imSet_iff {n : ℕ} (hn : 1 ≤ n)
    {α : OrderPreservingChain n} :
    lastElem hn ∈ imSet α ↔ α.1.unop (lastElem hn) = lastElem hn := by
  rw [mem_imSet_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ⟨lastElem hn, h⟩⟩
  have hle := apply_mono α (le_lastElem hn x)
  rw [hx] at hle
  exact le_antisymm (le_lastElem hn _) hle

private lemma chain_one_le {m : ℕ} (x : Chain m) : 1 ≤ x.1 := (Set.mem_Icc.mp x.2).1

private lemma chain_le_n {m : ℕ} (x : Chain m) : x.1 ≤ m := (Set.mem_Icc.mp x.2).2

private lemma chainElem_val_eq_of_eq {m : ℕ} (f : OrderPreservingChain m)
    (a b : Chain m) (hab : a.1 = b.1) : (f.1.unop a).1 = (f.1.unop b).1 :=
  congrArg (fun z ↦ (f.1.unop z).1) (Subtype.ext hab)

private lemma ncard_univ_sdiff_singleton {n : ℕ} (k : Chain n) :
    (Set.univ \ {k} : Set (Chain n)).ncard = n - 1 := by
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ k), Set.ncard_univ, natCard_chain]

private lemma ncard_univ_sdiff_pair {n : ℕ} {a b : Chain n} (hab : a ≠ b) :
    (Set.univ \ {a, b} : Set (Chain n)).ncard = n - 2 := by
  have hmem : b ∈ (Set.univ \ {a} : Set (Chain n)) :=
    ⟨Set.mem_univ b, fun h ↦ hab (Set.mem_singleton_iff.mp h).symm⟩
  have heq : (Set.univ \ {a, b} : Set (Chain n)) = (Set.univ \ {a}) \ {b} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    tauto
  rw [heq, Set.ncard_sdiff_singleton_of_mem hmem, ncard_univ_sdiff_singleton]
  omega

private lemma univ_sdiff_singleton_nonempty {n : ℕ} (hn : 2 ≤ n) (k : Chain n) :
    (Set.univ \ {k} : Set (Chain n)).Nonempty := by
  by_cases hk : k = firstElem (by omega : 1 ≤ n)
  · refine ⟨lastElem (by omega : 1 ≤ n), Set.mem_univ _, ?_⟩
    rw [Set.mem_singleton_iff, hk]
    exact (firstElem_ne_lastElem hn).symm
  · refine ⟨firstElem (by omega : 1 ≤ n), Set.mem_univ _, ?_⟩
    rw [Set.mem_singleton_iff]
    exact fun h ↦ hk h.symm

/-- Stars-and-bars cardinality of transformations in $\mathcal{O}_n$ omitting a single element
$k \in X_n$: $\lvert \{\alpha \in \mathcal{O}_n : k \notin \mathrm{Im}(\alpha)\} \rvert =
\binom{2n - 2}{n - 2}$ for $2 \le n$. -/
theorem ncard_setOf_notMem_imSet {n : ℕ} (hn : 2 ≤ n) (k : Chain n) :
    {α : OrderPreservingChain n | k ∉ imSet α}.ncard = (2 * n - 2).choose (n - 2) := by
  have hset : {α : OrderPreservingChain n | k ∉ imSet α} =
      {α : OrderPreservingChain n | imSet α ⊆ Set.univ \ {k}} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.subset_def, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    exact ⟨fun hk y hy hky ↦ hk (hky ▸ hy), fun h hk ↦ h k hk rfl⟩
  rw [hset, ncard_setOf_imSet_subset_eq_choose_pred (univ_sdiff_singleton_nonempty hn k),
    ncard_univ_sdiff_singleton k]
  have h1 : n + (n - 1) - 1 = 2 * n - 2 := by omega
  have h2 : n - 1 - 1 = n - 2 := by omega
  rw [h1, h2]

/-! ### 2. Structure and Cardinality of Left Zero-Divisors $\mathsf{L}_k$ -/

/-- Auxiliary order-preserving map sending $1, \ldots, n - 1$ to $k$ and fixing $n$. -/
private def clampBelowLast {n : ℕ} (hn : 1 ≤ n) (k : Chain n) : OrderPreservingChain n :=
  mkOrderPreserving (fun x ↦ if x = lastElem hn then lastElem hn else k)
    (by
      intro x y hxy
      dsimp only
      split_ifs with hx hy hy
      · exact le_rfl
      · exact False.elim (hy (le_antisymm (le_lastElem hn y) (hx ▸ hxy)))
      · exact le_lastElem hn k
      · exact le_rfl)

private lemma clampBelowLast_apply {n : ℕ} (hn : 1 ≤ n) (k x : Chain n) :
    (clampBelowLast hn k).1.unop x = if x = lastElem hn then lastElem hn else k := rfl

private lemma clampBelowLast_ne_constTrans {n : ℕ} (hn : 1 ≤ n) {k : Chain n}
    (hk : k ≠ lastElem hn) : clampBelowLast hn k ≠ constTrans k := by
  intro h
  have heval := congrArg (fun α : OrderPreservingChain n ↦ α.1.unop (lastElem hn)) h
  rw [clampBelowLast_apply, constTrans_apply] at heval
  split_ifs at heval with hlast
  · exact hk heval.symm
  · exact hlast rfl

private lemma mul_clampBelowLast_eq_constTrans {n : ℕ} (hn : 1 ≤ n) (k : Chain n)
    {α : OrderPreservingChain n} (hα : lastElem hn ∉ imSet α) :
    α * clampBelowLast hn k = constTrans k := by
  refine orderPreservingChain_ext fun x ↦ ?_
  rw [mul_apply_chain, constTrans_apply, clampBelowLast_apply]
  split_ifs with hx
  · exact False.elim (hα (hx ▸ apply_mem_imSet α x))
  · rfl

/-- Auxiliary order-preserving map fixing $1$ and sending $2, \ldots, n$ to $k$. -/
private def clampAboveFirst {n : ℕ} (hn : 1 ≤ n) (k : Chain n) : OrderPreservingChain n :=
  mkOrderPreserving (fun x ↦ if x = firstElem hn then firstElem hn else k)
    (by
      intro x y hxy
      dsimp only
      split_ifs with hx hy hy
      · exact le_rfl
      · exact firstElem_le hn k
      · exact False.elim (hx (le_antisymm (hy ▸ hxy) (firstElem_le hn x)))
      · exact le_rfl)

private lemma clampAboveFirst_apply {n : ℕ} (hn : 1 ≤ n) (k x : Chain n) :
    (clampAboveFirst hn k).1.unop x = if x = firstElem hn then firstElem hn else k := rfl

private lemma clampAboveFirst_ne_constTrans {n : ℕ} (hn : 1 ≤ n) {k : Chain n}
    (hk : k ≠ firstElem hn) : clampAboveFirst hn k ≠ constTrans k := by
  intro h
  have heval := congrArg (fun α : OrderPreservingChain n ↦ α.1.unop (firstElem hn)) h
  rw [clampAboveFirst_apply, constTrans_apply] at heval
  split_ifs at heval with hfirst
  · exact hk heval.symm
  · exact hfirst rfl

private lemma mul_clampAboveFirst_eq_constTrans {n : ℕ} (hn : 1 ≤ n) (k : Chain n)
    {α : OrderPreservingChain n} (hα : firstElem hn ∉ imSet α) :
    α * clampAboveFirst hn k = constTrans k := by
  refine orderPreservingChain_ext fun x ↦ ?_
  rw [mul_apply_chain, constTrans_apply, clampAboveFirst_apply]
  split_ifs with hx
  · exact False.elim (hα (hx ▸ apply_mem_imSet α x))
  · rfl

/-- Membership characterization of $\mathsf{L}_1$ for $2 \le n$:
$\alpha \in \mathsf{L}_1 \iff n \notin \mathrm{Im}(\alpha)$. -/
@[simp, grind =] theorem mem_leftZeroDivisorSet_first_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ↔
      lastElem (by omega : 1 ≤ n) ∉ imSet α := by
  rw [mem_leftZeroDivisorSet_iff]
  refine ⟨fun ⟨β, hβ, hmul⟩ hmem ↦ ?_, fun hnot ↦
    ⟨clampBelowLast (by omega) (firstElem (by omega)),
      clampBelowLast_ne_constTrans (by omega) (firstElem_ne_lastElem hn),
      mul_clampBelowLast_eq_constTrans (by omega) _ hnot⟩⟩
  obtain ⟨x₀, hx₀⟩ := mem_imSet_iff.mp hmem
  have hβlast : β.1.unop (lastElem (by omega)) = firstElem (by omega) := by
    have heval := congrArg (fun γ : OrderPreservingChain n ↦ γ.1.unop x₀) hmul
    rw [mul_apply_chain, hx₀, constTrans_apply] at heval
    exact heval
  refine hβ (eq_constTrans_iff.mpr fun x ↦ ?_)
  exact le_antisymm (hβlast ▸ apply_mono β (le_lastElem (by omega) x)) (firstElem_le (by omega) _)

/-- Set characterization of $\mathsf{L}_1$ for $2 \le n$:
$\mathsf{L}_1 = \{\alpha \in \mathcal{O}_n : n \notin \mathrm{Im}(\alpha)\}$. -/
theorem leftZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n) :
    leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n | lastElem (by omega : 1 ≤ n) ∉ imSet α} :=
  Set.ext fun _ ↦ mem_leftZeroDivisorSet_first_iff hn

/-- Exact cardinality of $\mathsf{L}_1$ for $2 \le n$:
$\lvert \mathsf{L}_1 \rvert = \binom{2n - 2}{n - 2}$. -/
theorem ncard_leftZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n) :
    (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))).ncard = (2 * n - 2).choose (n - 2) := by
  rw [leftZeroDivisorSet_first hn, ncard_setOf_notMem_imSet hn]

/-- Membership characterization of $\mathsf{L}_n$ for $2 \le n$:
$\alpha \in \mathsf{L}_n \iff 1 \notin \mathrm{Im}(\alpha)$. -/
@[simp, grind =] theorem mem_leftZeroDivisorSet_last_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ↔
      firstElem (by omega : 1 ≤ n) ∉ imSet α := by
  rw [mem_leftZeroDivisorSet_iff]
  refine ⟨fun ⟨β, hβ, hmul⟩ hmem ↦ ?_, fun hnot ↦
    ⟨clampAboveFirst (by omega) (lastElem (by omega)),
      clampAboveFirst_ne_constTrans (by omega) (firstElem_ne_lastElem hn).symm,
      mul_clampAboveFirst_eq_constTrans (by omega) _ hnot⟩⟩
  obtain ⟨x₀, hx₀⟩ := mem_imSet_iff.mp hmem
  have hβfirst : β.1.unop (firstElem (by omega)) = lastElem (by omega) := by
    have heval := congrArg (fun γ : OrderPreservingChain n ↦ γ.1.unop x₀) hmul
    rw [mul_apply_chain, hx₀, constTrans_apply] at heval
    exact heval
  refine hβ (eq_constTrans_iff.mpr fun x ↦ ?_)
  exact le_antisymm (le_lastElem (by omega) _) (hβfirst ▸ apply_mono β (firstElem_le (by omega) x))

/-- Set characterization of $\mathsf{L}_n$ for $2 \le n$:
$\mathsf{L}_n = \{\alpha \in \mathcal{O}_n : 1 \notin \mathrm{Im}(\alpha)\}$. -/
theorem leftZeroDivisorSet_last {n : ℕ} (hn : 2 ≤ n) :
    leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n | firstElem (by omega : 1 ≤ n) ∉ imSet α} :=
  Set.ext fun _ ↦ mem_leftZeroDivisorSet_last_iff hn

/-- Exact cardinality of $\mathsf{L}_n$ for $2 \le n$:
$\lvert \mathsf{L}_n \rvert = \binom{2n - 2}{n - 2}$. -/
theorem ncard_leftZeroDivisorSet_last {n : ℕ} (hn : 2 ≤ n) :
    (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))).ncard = (2 * n - 2).choose (n - 2) := by
  rw [← dualChain_firstElem (by omega : 1 ≤ n), ← image_dualOrderPreservingEquiv_leftZeroDivisorSet,
    Set.ncard_image_of_injective _ (dualOrderPreservingEquiv n).injective,
    ncard_leftZeroDivisorSet_first hn]

/-- Membership characterization of interior left zero-divisor sets $\mathsf{L}_k$ ($2 \le k \le
n - 1$, $3 \le n$): $\alpha \in \mathsf{L}_k \iff 1 \notin \mathrm{Im}(\alpha) \lor
n \notin \mathrm{Im}(\alpha)$. -/
theorem mem_leftZeroDivisorSet_interior_iff {n : ℕ} (hn : 3 ≤ n) {k : Chain n}
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) {α : OrderPreservingChain n} :
    α ∈ leftZeroDivisorSet k ↔
      firstElem (Nat.le_of_ble_eq_true rfl |>.trans hn) ∉ imSet α ∨
        lastElem (Nat.le_of_ble_eq_true rfl |>.trans hn) ∉ imSet α := by
  have hn1 : 1 ≤ n := Nat.le_of_ble_eq_true rfl |>.trans hn
  rw [mem_leftZeroDivisorSet_iff]
  refine ⟨fun ⟨β, hβ, hmul⟩ ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hboth
    obtain ⟨x₁, hx₁⟩ := mem_imSet_iff.mp hboth.1
    obtain ⟨x₂, hx₂⟩ := mem_imSet_iff.mp hboth.2
    have h1 : β.1.unop (firstElem hn1) = k := by
      have heval := congrArg (fun γ : OrderPreservingChain n ↦ γ.1.unop x₁) hmul
      rw [mul_apply_chain, hx₁, constTrans_apply] at heval
      exact heval
    have h2 : β.1.unop (lastElem hn1) = k := by
      have heval := congrArg (fun γ : OrderPreservingChain n ↦ γ.1.unop x₂) hmul
      rw [mul_apply_chain, hx₂, constTrans_apply] at heval
      exact heval
    refine hβ (eq_constTrans_iff.mpr fun x ↦ ?_)
    exact le_antisymm (h2 ▸ apply_mono β (le_lastElem hn1 x))
      (h1 ▸ apply_mono β (firstElem_le hn1 x))
  · rcases hor with hno1 | hnon
    · refine ⟨clampAboveFirst hn1 k, clampAboveFirst_ne_constTrans hn1 ?_,
        mul_clampAboveFirst_eq_constTrans hn1 k hno1⟩
      intro hk
      have hval : k.1 = 1 := by rw [hk, coe_firstElem]
      omega
    · refine ⟨clampBelowLast hn1 k, clampBelowLast_ne_constTrans hn1 ?_,
        mul_clampBelowLast_eq_constTrans hn1 k hnon⟩
      intro hk
      have hval : k.1 = n := by rw [hk, coe_lastElem]
      omega

/-- Set characterization of interior left zero-divisor sets $\mathsf{L}_k$ ($2 \le k \le n - 1$,
$3 \le n$): $\mathsf{L}_k = \{\alpha \in \mathcal{O}_n : 1 \notin \mathrm{Im}(\alpha) \lor
n \notin \mathrm{Im}(\alpha)\}$. -/
theorem leftZeroDivisorSet_interior_eq_setOf {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    leftZeroDivisorSet k =
      {α : OrderPreservingChain n |
        firstElem (by omega : 1 ≤ n) ∉ imSet α ∨ lastElem (by omega : 1 ≤ n) ∉ imSet α} :=
  Set.ext fun _ ↦ mem_leftZeroDivisorSet_interior_iff hn hk1 hkn

/-- Union decomposition $\mathsf{L}_k = \mathsf{L}_1 \cup \mathsf{L}_n$ for $3 \le n$ and
$2 \le k \le n - 1$. -/
theorem leftZeroDivisorSet_interior_eq_union {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    leftZeroDivisorSet k =
      leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∪
        leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  rw [leftZeroDivisorSet_interior_eq_setOf hn k hk1 hkn, leftZeroDivisorSet_first hn2,
    leftZeroDivisorSet_last hn2]
  ext α
  exact or_comm

/-- Coincidence $\mathsf{L}_k = \mathsf{L}_2$ as subsemigroups of $\mathcal{O}_n$ for $3 \le n$
and $2 \le k \le n - 1$. -/
theorem leftZeroDivisorSubsemigroup_interior_eq_second {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    leftZeroDivisorSubsemigroup k =
      leftZeroDivisorSubsemigroup (secondElem (by omega : 2 ≤ n)) := by
  apply SetLike.coe_injective
  rw [coe_leftZeroDivisorSubsemigroup, coe_leftZeroDivisorSubsemigroup,
    leftZeroDivisorSet_interior_eq_union hn k hk1 hkn,
    leftZeroDivisorSet_interior_eq_union hn (secondElem (by omega : 2 ≤ n))
      (by rw [coe_secondElem]) (by rw [coe_secondElem]; omega)]

/-- Exact cardinality of $\mathsf{L}_1 \cap \mathsf{L}_n = \{\alpha \in \mathcal{O}_n :
1 \notin \mathrm{Im}(\alpha) \land n \notin \mathrm{Im}(\alpha)\}$ for $3 \le n$:
$\lvert \mathsf{L}_1 \cap \mathsf{L}_n \rvert = \binom{2n - 3}{n - 3}$. -/
theorem ncard_leftZeroDivisorSet_first_inter_last {n : ℕ} (hn : 3 ≤ n) :
    (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∩
      leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))).ncard = (2 * n - 3).choose (n - 3) := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  let Y : Set (Chain n) := Set.univ \ {firstElem (by omega : 1 ≤ n), lastElem (by omega : 1 ≤ n)}
  have hY_ne : Y.Nonempty := by
    refine ⟨secondElem hn2, Set.mem_univ _, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, coe_secondElem,
      coe_firstElem, coe_lastElem]
    omega
  have hset : leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ∩
      leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n | imSet α ⊆ Y} := by
    rw [leftZeroDivisorSet_first hn2, leftZeroDivisorSet_last hn2]
    ext α
    simp only [Y, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def, Set.mem_sdiff,
      Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    refine ⟨fun ⟨hn_not, h1_not⟩ y hy hor ↦ ?_, fun h ↦ ⟨fun hn_in ↦ ?_, fun h1_in ↦ ?_⟩⟩
    · rcases hor with rfl | rfl
      · exact h1_not hy
      · exact hn_not hy
    · exact h _ hn_in (Or.inr rfl)
    · exact h _ h1_in (Or.inl rfl)
  rw [hset, ncard_setOf_imSet_subset_eq_choose_pred hY_ne,
    ncard_univ_sdiff_pair (firstElem_ne_lastElem hn2)]
  have h1 : n + (n - 2) - 1 = 2 * n - 3 := by omega
  have h2 : n - 2 - 1 = n - 3 := by omega
  rw [h1, h2]

/-- Exact cardinality of interior left zero-divisor sets $\mathsf{L}_k$ for $3 \le n$ and
$2 \le k \le n - 1$: $\lvert \mathsf{L}_k \rvert = \binom{2n - 2}{n - 2} + \binom{2n - 3}{n - 2}$.
-/
theorem ncard_leftZeroDivisorSet_interior {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    (leftZeroDivisorSet k).ncard = (2 * n - 2).choose (n - 2) + (2 * n - 3).choose (n - 2) := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  rw [leftZeroDivisorSet_interior_eq_union hn k hk1 hkn]
  have hie := Set.ncard_union_add_ncard_inter
    (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n)))
    (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n)))
    (Set.toFinite _) (Set.toFinite _)
  rw [ncard_leftZeroDivisorSet_first hn2, ncard_leftZeroDivisorSet_last hn2,
    ncard_leftZeroDivisorSet_first_inter_last hn] at hie
  have hpascal : (2 * n - 2).choose (n - 2) =
      (2 * n - 3).choose (n - 3) + (2 * n - 3).choose (n - 2) := by
    have ha : 2 * n - 2 = (2 * n - 3) + 1 := by omega
    have hb : n - 2 = (n - 3) + 1 := by omega
    rw [ha, hb, Nat.choose_succ_succ]
  omega

/-! ### 3. Structure and Cardinality of Right Zero-Divisors $\mathsf{R}_k$ -/

/-- Set characterization of $\mathsf{R}_k$:
$\mathsf{R}_k = \{\alpha \in \mathcal{O}_n : k \in \mathrm{Im}(\alpha) \land
k\alpha^{-1} \ne \{k\}\}$. -/
theorem rightZeroDivisorSet_eq_setOf {n : ℕ} (k : Chain n) :
    rightZeroDivisorSet k =
      {α : OrderPreservingChain n | k ∈ imSet α ∧ α.1.unop ⁻¹' {k} ≠ {k}} :=
  Set.ext fun _ ↦ mem_rightZeroDivisorSet_iff_imSet_and_preimage k

private def fixFirstInv {m : ℕ} (hm : 1 ≤ m) (f : Fin (m - 1) →o Chain m) :
    OrderPreservingChain m :=
  mkOrderPreserving
    (fun x ↦ if hx : x.1 = 1 then firstElem hm
      else f ⟨x.1 - 2, by have := chain_one_le x; have := chain_le_n x; omega⟩)
    (by
      intro x y hxy
      dsimp only
      split_ifs with hx hy
      · exact le_rfl
      · exact firstElem_le hm _
      · have := chain_one_le x; change x.1 ≤ y.1 at hxy; omega
      · exact f.monotone (by change x.1 - 2 ≤ y.1 - 2; change x.1 ≤ y.1 at hxy; omega))

private lemma fixFirstInv_apply {m : ℕ} (hm : 1 ≤ m) (f : Fin (m - 1) →o Chain m)
    (x : Chain m) :
    (fixFirstInv hm f).1.unop x =
      if hx : x.1 = 1 then firstElem hm
      else f ⟨x.1 - 2, by have := chain_one_le x; have := chain_le_n x; omega⟩ := rfl

/-- Equivalence between transformations fixing `firstElem` and monotone maps
`Fin (m - 1) →o Chain m`. -/
private def fixFirstEquivOrderHom {m : ℕ} (hm : 1 ≤ m) :
    {α : OrderPreservingChain m | α.1.unop (firstElem hm) = firstElem hm} ≃
      (Fin (m - 1) →o Chain m) where
  toFun α :=
    { toFun := fun i ↦ α.1.1.unop (chainElem (i.1 + 2) (by omega) (by omega))
      monotone' := by
        intro _ _ hij
        exact apply_mono α.1 (by rw [chainElem_le_chainElem]; omega) }
  invFun f :=
    ⟨fixFirstInv hm f, by
      rw [Set.mem_ofPred_eq, fixFirstInv_apply]
      split_ifs with h1
      · rfl
      · exact False.elim (h1 (coe_firstElem hm))⟩
  left_inv α := by
    apply Subtype.ext
    refine orderPreservingChain_ext fun x ↦ ?_
    dsimp only
    rw [fixFirstInv_apply]
    split_ifs with hx
    · have hxeq : x = firstElem hm := Subtype.ext (hx.trans (coe_firstElem hm).symm)
      exact α.2.symm.trans (congrArg α.1.1.unop hxeq.symm)
    · exact Subtype.ext (chainElem_val_eq_of_eq α.1 _ x
        (by rw [coe_chainElem]; dsimp only; have := chain_one_le x; omega))
  right_inv f := by
    ext i
    change ((fixFirstInv hm f).1.unop (chainElem (i.1 + 2) (by omega) (by omega))).1 = (f i).1
    rw [fixFirstInv_apply]
    split_ifs with hi
    · rw [coe_chainElem] at hi; omega
    · congr 2

private lemma ncard_setOf_apply_firstElem_eq {m : ℕ} (hm : 1 ≤ m) :
    {α : OrderPreservingChain m | α.1.unop (firstElem hm) = firstElem hm}.ncard =
      (2 * m - 2).choose (m - 1) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (fixFirstEquivOrderHom hm), Nat.card_eq_fintype_card,
    card_orderHom_fin_eq_choose, card_chain]
  have h1 : m + (m - 1) - 1 = 2 * m - 2 := by omega
  rw [h1]

private lemma ncard_setOf_apply_lastElem_eq {m : ℕ} (hm : 1 ≤ m) :
    {α : OrderPreservingChain m | α.1.unop (lastElem hm) = lastElem hm}.ncard =
      (2 * m - 2).choose (m - 1) := by
  have himg : dualOrderPreservingEquiv m ''
      {α : OrderPreservingChain m | α.1.unop (firstElem hm) = firstElem hm} =
      {α : OrderPreservingChain m | α.1.unop (lastElem hm) = lastElem hm} := by
    ext α
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨β, hβ, hβα⟩ ↦ ?_, fun hα ↦ ⟨dualOrderPreservingEquiv m α, ?_,
      dualOrderPreservingEquiv_apply_self α⟩⟩
    · rw [← hβα, dualOrderPreservingEquiv_apply, dualChain_lastElem hm, hβ,
        dualChain_firstElem hm]
    · rw [dualOrderPreservingEquiv_apply, dualChain_firstElem hm, hα, dualChain_lastElem hm]
  rw [← himg, Set.ncard_image_of_injective _ (dualOrderPreservingEquiv m).injective,
    ncard_setOf_apply_firstElem_eq hm]

private def fixFirstSecondInv {n : ℕ} (hn : 2 ≤ n) {Y : Set (Chain n)}
    (f : Fin (n - 2) →o Y) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦ if hx : x.1 ≤ 2 then firstElem (by omega : 1 ≤ n)
      else (f ⟨x.1 - 3, by have := chain_le_n x; omega⟩).1)
    (by
      intro x y hxy
      dsimp only
      split_ifs with hx hy
      · exact le_rfl
      · exact firstElem_le (by omega) _
      · change x.1 ≤ y.1 at hxy; omega
      · exact f.monotone (by change x.1 - 3 ≤ y.1 - 3; change x.1 ≤ y.1 at hxy; omega))

private lemma fixFirstSecondInv_apply {n : ℕ} (hn : 2 ≤ n) {Y : Set (Chain n)}
    (f : Fin (n - 2) →o Y) (x : Chain n) :
    (fixFirstSecondInv hn f).1.unop x =
      if hx : x.1 ≤ 2 then firstElem (by omega : 1 ≤ n)
      else (f ⟨x.1 - 3, by have := chain_le_n x; omega⟩).1 := rfl

/-- Equivalence between transformations sending both $1$ and $2$ to $1$ with image in $Y$ (where
$1 \in Y$) and monotone maps `Fin (n - 2) →o Y`. -/
private def fixFirstSecondRestrictedEquivOrderHom {n : ℕ} (hn : 2 ≤ n) {Y : Set (Chain n)}
    (h1Y : firstElem (by omega : 1 ≤ n) ∈ Y) :
    {α : OrderPreservingChain n |
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (secondElem hn) = firstElem (by omega : 1 ≤ n) ∧ imSet α ⊆ Y} ≃
      (Fin (n - 2) →o Y) where
  toFun α :=
    { toFun := fun i ↦
        ⟨α.1.1.unop (chainElem (i.1 + 3) (by omega) (by omega)),
          α.2.2.2 (apply_mem_imSet α.1 _)⟩
      monotone' := by
        intro _ _ hij
        exact apply_mono α.1 (by rw [chainElem_le_chainElem]; omega) }
  invFun f :=
    ⟨fixFirstSecondInv hn f, by
      refine ⟨?_, ?_, ?_⟩
      · rw [fixFirstSecondInv_apply]; split_ifs with h
        · rfl
        · rw [coe_firstElem] at h; omega
      · rw [fixFirstSecondInv_apply]; split_ifs with h
        · rfl
        · rw [coe_secondElem] at h; omega
      · rintro _ ⟨x, rfl⟩
        rw [fixFirstSecondInv_apply]
        split_ifs
        · exact h1Y
        · exact (f _).2⟩
  left_inv α := by
    apply Subtype.ext
    refine orderPreservingChain_ext fun x ↦ ?_
    dsimp only
    rw [fixFirstSecondInv_apply]
    split_ifs with hx
    · have hx1 := chain_one_le x
      rcases eq_or_lt_of_le hx1 with h1 | hgt
      · have hxeq : x = firstElem (by omega : 1 ≤ n) :=
          Subtype.ext (h1.symm.trans (coe_firstElem _).symm)
        exact α.2.1.symm.trans (congrArg α.1.1.unop hxeq.symm)
      · have hxeq : x = secondElem hn := Subtype.ext (by rw [coe_secondElem]; omega)
        exact α.2.2.1.symm.trans (congrArg α.1.1.unop hxeq.symm)
    · exact Subtype.ext (chainElem_val_eq_of_eq α.1 _ x (by rw [coe_chainElem]; dsimp only; omega))
  right_inv f := by
    ext i
    change ((fixFirstSecondInv hn f).1.unop (chainElem (i.1 + 3) (by omega) (by omega))).1 =
      (f i).1.1
    rw [fixFirstSecondInv_apply]
    split_ifs with hi
    · rw [coe_chainElem] at hi; omega
    · congr 3

/-- Exact cardinality of $\mathsf{R}_1$ for $2 \le n$:
$\lvert \mathsf{R}_1 \rvert = \binom{2n - 3}{n - 1}$. -/
theorem ncard_rightZeroDivisorSet_first {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSet (firstElem (by omega : 1 ≤ n))).ncard = (2 * n - 3).choose (n - 1) := by
  classical
  have hset : rightZeroDivisorSet (firstElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n |
        α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
          α.1.unop (secondElem hn) = firstElem (by omega : 1 ≤ n) ∧
          imSet α ⊆ (Set.univ : Set (Chain n))} := by
    ext α
    rw [mem_rightZeroDivisorSet_first_iff hn, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, Set.subset_univ _⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  rw [hset, ← Nat.card_coe_set_eq,
    Nat.card_congr (fixFirstSecondRestrictedEquivOrderHom hn (Set.mem_univ _)),
    Nat.card_eq_fintype_card, card_orderHom_fin_eq_choose, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Set.ncard_univ, natCard_chain]
  have hsum1 : n + (n - 2) - 1 = (n - 1) + (n - 2) := by omega
  have hsum2 : 2 * n - 3 = (n - 1) + (n - 2) := by omega
  rw [hsum1, hsum2, ← Nat.choose_symm_add]

/-- Exact cardinality of $\mathsf{R}_n$ for $2 \le n$:
$\lvert \mathsf{R}_n \rvert = \binom{2n - 3}{n - 1}$. -/
theorem ncard_rightZeroDivisorSet_last {n : ℕ} (hn : 2 ≤ n) :
    (rightZeroDivisorSet (lastElem (by omega : 1 ≤ n))).ncard = (2 * n - 3).choose (n - 1) := by
  rw [← dualChain_firstElem (by omega : 1 ≤ n),
    ← image_dualOrderPreservingEquiv_rightZeroDivisorSet,
    Set.ncard_image_of_injective _ (dualOrderPreservingEquiv n).injective,
    ncard_rightZeroDivisorSet_first hn]

/-- Order-theoretic characterization of $k\alpha^{-1} = \{k\}$ for $\alpha \in \mathcal{O}_n$:
$\alpha$ fixes $k$, sends elements below $k$ strictly below $k$, and sends elements above $k$
strictly above $k$. -/
private theorem preimage_singleton_eq_singleton_iff {n : ℕ} (k : Chain n)
    {α : OrderPreservingChain n} :
    α.1.unop ⁻¹' {k} = {k} ↔
      α.1.unop k = k ∧ (∀ x : Chain n, x < k → α.1.unop x < k) ∧
        (∀ x : Chain n, k < x → k < α.1.unop x) := by
  refine ⟨fun hpre ↦ ?_, fun ⟨hk, hlt, hgt⟩ ↦ ?_⟩
  · have hk : α.1.unop k = k := by
      have hmem : k ∈ α.1.unop ⁻¹' {k} := hpre.symm ▸ Set.mem_singleton k
      exact Set.mem_singleton_iff.mp hmem
    refine ⟨hk, fun x hxk ↦ lt_of_le_of_ne (hk ▸ apply_mono α hxk.le) fun heq ↦ ?_,
      fun x hkx ↦ lt_of_le_of_ne (hk ▸ apply_mono α hkx.le) fun heq ↦ ?_⟩
    · have hxmem : x ∈ ({k} : Set (Chain n)) := hpre ▸ heq
      exact hxk.ne (Set.mem_singleton_iff.mp hxmem)
    · have hxmem : x ∈ ({k} : Set (Chain n)) := hpre ▸ heq.symm
      exact hkx.ne' (Set.mem_singleton_iff.mp hxmem)
  · ext x
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hk⟩
    rcases lt_trichotomy x k with hxk | rfl | hkx
    · exact False.elim ((hlt x hxk).ne hx)
    · rfl
    · exact False.elim ((hgt x hkx).ne' hx)

private lemma singletonPreimage_lt_val {n : ℕ} {k : Chain n}
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) (x : Chain (k.1 - 1)) :
    (α.1.1.unop (chainElem x.1 (chain_one_le x)
      (by have := chain_le_n x; have := chain_le_n k; omega))).1 ≤ k.1 - 1 := by
  have hxlt : α.1.1.unop (chainElem x.1 (chain_one_le x)
      (by have := chain_le_n x; have := chain_le_n k; omega)) < k :=
    ((preimage_singleton_eq_singleton_iff k).mp α.2).2.1 _
      (by change x.1 < k.1; have := chain_le_n x; have := chain_one_le x; omega)
  change (α.1.1.unop _).1 < k.1 at hxlt
  omega

private lemma singletonPreimage_gt_val {n : ℕ} {k : Chain n} (hkn : k.1 ≤ n - 1)
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) (x : Chain (n - k.1)) :
    1 ≤ (α.1.1.unop (chainElem (x.1 + k.1) (by have := chain_one_le x; omega)
      (by have := chain_le_n x; omega))).1 - k.1 := by
  have hxgt : k < α.1.1.unop (chainElem (x.1 + k.1) (by have := chain_one_le x; omega)
      (by have := chain_le_n x; omega)) :=
    ((preimage_singleton_eq_singleton_iff k).mp α.2).2.2 _
      (by change k.1 < x.1 + k.1; have := chain_one_le x; omega)
  change k.1 < (α.1.1.unop _).1 at hxgt
  omega

/-- Left restriction of $\alpha \in \mathcal{O}_n$ with $k\alpha^{-1} = \{k\}$ to
$\mathcal{O}_{k - 1}$. -/
private def singletonPreimageLeft {n : ℕ} (k : Chain n)
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) :
    OrderPreservingChain (k.1 - 1) :=
  mkOrderPreserving
    (fun x ↦
      chainElem
        (α.1.1.unop (chainElem x.1 (chain_one_le x)
          (by have := chain_le_n x; have := chain_le_n k; omega))).1
        (chain_one_le _)
        (singletonPreimage_lt_val α x))
    (by
      intro x y hxy
      rw [chainElem_le_chainElem]
      exact apply_mono α.1 (by rw [chainElem_le_chainElem]; exact hxy))

private lemma coe_singletonPreimageLeft_apply {n : ℕ} (k : Chain n)
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) (x : Chain (k.1 - 1)) :
    ((singletonPreimageLeft k α).1.unop x).1 =
      (α.1.1.unop (chainElem x.1 (chain_one_le x)
        (by have := chain_le_n x; have := chain_le_n k; omega))).1 := rfl

/-- Right restriction of $\alpha \in \mathcal{O}_n$ with $k\alpha^{-1} = \{k\}$ to
$\mathcal{O}_{n - k}$. -/
private def singletonPreimageRight {n : ℕ} (k : Chain n) (hkn : k.1 ≤ n - 1)
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) :
    OrderPreservingChain (n - k.1) :=
  mkOrderPreserving
    (fun x ↦
      chainElem
        ((α.1.1.unop (chainElem (x.1 + k.1) (by have := chain_one_le x; omega)
          (by have := chain_le_n x; omega))).1 - k.1)
        (singletonPreimage_gt_val hkn α x)
        (by
          have := chain_le_n (α.1.1.unop (chainElem (x.1 + k.1)
            (by have := chain_one_le x; omega) (by have := chain_le_n x; omega)))
          omega))
    (by
      intro x y hxy
      rw [chainElem_le_chainElem]
      have hmono : (α.1.1.unop (chainElem (x.1 + k.1) (by have := chain_one_le x; omega)
          (by have := chain_le_n x; omega))).1 ≤
          (α.1.1.unop (chainElem (y.1 + k.1) (by have := chain_one_le y; omega)
          (by have := chain_le_n y; omega))).1 :=
        apply_mono α.1 (by rw [chainElem_le_chainElem]; change x.1 ≤ y.1 at hxy; omega)
      omega)

private lemma coe_singletonPreimageRight_apply {n : ℕ} (k : Chain n) (hkn : k.1 ≤ n - 1)
    (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) (x : Chain (n - k.1)) :
    ((singletonPreimageRight k hkn α).1.unop x).1 =
      (α.1.1.unop (chainElem (x.1 + k.1) (by have := chain_one_le x; omega)
        (by have := chain_le_n x; omega))).1 - k.1 := rfl

private def singletonPreimageInv {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1)
    (p : OrderPreservingChain (k.1 - 1) × OrderPreservingChain (n - k.1)) :
    OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if hlt : x.1 < k.1 then
        chainElem
          (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega))).1
          (chain_one_le _)
          (by
            have := chain_le_n (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega)))
            have := chain_le_n k; omega)
      else if heq : x.1 = k.1 then k
      else
        chainElem
          ((p.2.1.unop (chainElem (x.1 - k.1) (by omega)
            (by have := chain_le_n x; omega))).1 + k.1)
          (by omega)
          (by
            have := chain_le_n (p.2.1.unop (chainElem (x.1 - k.1) (by omega)
              (by have := chain_le_n x; omega)))
            omega))
    (by
      intro x y hxy
      change x.1 ≤ y.1 at hxy
      dsimp only
      split_ifs with hx1 hy1 hy2 hx2 hy1 hy2 hy1 hy2
      · rw [chainElem_le_chainElem]
        exact apply_mono p.1 (by rw [chainElem_le_chainElem]; exact hxy)
      · change (p.1.1.unop _).1 ≤ k.1
        have := chain_le_n (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega)))
        omega
      · rw [chainElem_le_chainElem]
        have := chain_le_n (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega)))
        omega
      · omega
      · exact le_rfl
      · change k.1 ≤ (p.2.1.unop _).1 + k.1; omega
      · omega
      · omega
      · rw [chainElem_le_chainElem]
        have hmono : (p.2.1.unop (chainElem (x.1 - k.1) (by omega)
            (by have := chain_le_n x; omega))).1 ≤
            (p.2.1.unop (chainElem (y.1 - k.1) (by omega)
            (by have := chain_le_n y; omega))).1 :=
          apply_mono p.2 (by rw [chainElem_le_chainElem]; omega)
        omega)

private lemma singletonPreimageInv_apply {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1)
    (p : OrderPreservingChain (k.1 - 1) × OrderPreservingChain (n - k.1)) (x : Chain n) :
    (singletonPreimageInv k hk1 hkn p).1.unop x =
      if hlt : x.1 < k.1 then
        chainElem
          (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega))).1
          (chain_one_le _)
          (by
            have := chain_le_n (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega)))
            have := chain_le_n k; omega)
      else if heq : x.1 = k.1 then k
      else
        chainElem
          ((p.2.1.unop (chainElem (x.1 - k.1) (by omega)
            (by have := chain_le_n x; omega))).1 + k.1)
          (by omega)
          (by
            have := chain_le_n (p.2.1.unop (chainElem (x.1 - k.1) (by omega)
              (by have := chain_le_n x; omega)))
            omega) := rfl

/-- Canonical bijection $\{\alpha \in \mathcal{O}_n : k\alpha^{-1} = \{k\}\} \simeq
\mathcal{O}_{k - 1} \times \mathcal{O}_{n - k}$ for $2 \le k \le n - 1$, splitting $\alpha$ at its
unique preimage $k$ into restrictions on $\{1, \ldots, k - 1\}$ and $\{k + 1, \ldots, n\}$. -/
private def singletonPreimageEquiv {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}} ≃
      OrderPreservingChain (k.1 - 1) × OrderPreservingChain (n - k.1) where
  toFun α := (singletonPreimageLeft k α, singletonPreimageRight k hkn α)
  invFun p :=
    ⟨singletonPreimageInv k hk1 hkn p, by
      rw [Set.mem_ofPred_eq, preimage_singleton_eq_singleton_iff]
      refine ⟨?_, fun x hxk ↦ ?_, fun x hkx ↦ ?_⟩
      · rw [singletonPreimageInv_apply]; split_ifs with h1 h2
        · omega
        · rfl
        · exact False.elim (h2 rfl)
      · change x.1 < k.1 at hxk
        rw [singletonPreimageInv_apply]; split_ifs
        change (p.1.1.unop _).1 < k.1
        have := chain_le_n (p.1.1.unop (chainElem x.1 (chain_one_le x) (by omega)))
        omega
      · change k.1 < x.1 at hkx
        rw [singletonPreimageInv_apply]; split_ifs with h1 h2
        · omega
        · omega
        · change k.1 < (p.2.1.unop _).1 + k.1
          have := chain_one_le (p.2.1.unop (chainElem (x.1 - k.1) (by omega)
            (by have := chain_le_n x; omega)))
          omega⟩
  left_inv α := by
    have hα := (preimage_singleton_eq_singleton_iff k).mp α.2
    apply Subtype.ext
    refine orderPreservingChain_ext fun x ↦ ?_
    dsimp only
    rw [singletonPreimageInv_apply]
    split_ifs with hlt heq
    · apply Subtype.ext
      rw [coe_chainElem, coe_singletonPreimageLeft_apply]
      exact chainElem_val_eq_of_eq α.1 _ x (coe_chainElem _ _ _)
    · have hxk : x = k := Subtype.ext heq
      exact hα.1.symm.trans (congrArg α.1.1.unop hxk.symm)
    · apply Subtype.ext
      rw [coe_chainElem]
      have hkx : k < x := by change k.1 < x.1; omega
      have hxgt : k.1 < (α.1.1.unop x).1 := hα.2.2 x hkx
      change ((singletonPreimageRight k hkn α).1.unop
        (chainElem (x.1 - k.1) (by omega) (by have := chain_le_n x; omega))).1 + k.1 =
        (α.1.1.unop x).1
      have hsub :
          ((singletonPreimageRight k hkn α).1.unop
            (chainElem (x.1 - k.1) (by omega) (by have := chain_le_n x; omega))).1 =
            (α.1.1.unop x).1 - k.1 := by
        rw [coe_singletonPreimageRight_apply]
        congr 1
        exact chainElem_val_eq_of_eq α.1 _ x (by rw [coe_chainElem, coe_chainElem]; omega)
      omega
  right_inv p := by
    apply Prod.ext
    · refine orderPreservingChain_ext fun x ↦ ?_
      apply Subtype.ext
      dsimp only
      rw [coe_singletonPreimageLeft_apply, singletonPreimageInv_apply]
      have hxlt : x.1 < k.1 := by have := chain_le_n x; omega
      split_ifs with h1 h2
      · rw [coe_chainElem]
        exact chainElem_val_eq_of_eq p.1 _ x (by rw [coe_chainElem, coe_chainElem])
      · rw [coe_chainElem] at h1; exact False.elim (h1 hxlt)
      · rw [coe_chainElem] at h1; exact False.elim (h1 hxlt)
    · refine orderPreservingChain_ext fun x ↦ ?_
      apply Subtype.ext
      dsimp only
      rw [coe_singletonPreimageRight_apply, singletonPreimageInv_apply]
      have hxgt : ¬ x.1 + k.1 < k.1 := by omega
      have hxeq : ¬ x.1 + k.1 = k.1 := by have := chain_one_le x; omega
      split_ifs with h1 h2
      · rw [coe_chainElem] at h1; exact False.elim (hxgt h1)
      · rw [coe_chainElem] at h2; exact False.elim (hxeq h2)
      · rw [coe_chainElem, Nat.add_sub_cancel]
        exact chainElem_val_eq_of_eq p.2 _ x (by rw [coe_chainElem, coe_chainElem]; omega)

private lemma singletonPreimageEquiv_fst_firstElem {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) :
    (singletonPreimageEquiv k hk1 hkn α).1.1.unop (firstElem (by omega : 1 ≤ k.1 - 1)) =
        firstElem (by omega : 1 ≤ k.1 - 1) ↔
      α.1.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) := by
  change (singletonPreimageLeft k α).1.unop (firstElem (by omega : 1 ≤ k.1 - 1)) =
      firstElem (by omega : 1 ≤ k.1 - 1) ↔ _
  rw [Subtype.ext_iff, Subtype.ext_iff]
  have hval :
      ((singletonPreimageLeft k α).1.unop (firstElem (by omega : 1 ≤ k.1 - 1))).1 =
        (α.1.1.unop (firstElem (by omega : 1 ≤ n))).1 := by
    rw [coe_singletonPreimageLeft_apply]
    exact chainElem_val_eq_of_eq α.1 _ _ (by rw [coe_chainElem, coe_firstElem, coe_firstElem])
  have hf1 := coe_firstElem (by omega : 1 ≤ k.1 - 1)
  have hf2 := coe_firstElem (by omega : 1 ≤ n)
  omega

private lemma singletonPreimageEquiv_snd_lastElem {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) (α : {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}) :
    (singletonPreimageEquiv k hk1 hkn α).2.1.unop (lastElem (by omega : 1 ≤ n - k.1)) =
        lastElem (by omega : 1 ≤ n - k.1) ↔
      α.1.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) := by
  change (singletonPreimageRight k hkn α).1.unop (lastElem (by omega : 1 ≤ n - k.1)) =
      lastElem (by omega : 1 ≤ n - k.1) ↔ _
  rw [Subtype.ext_iff, Subtype.ext_iff]
  have hval :
      ((singletonPreimageRight k hkn α).1.unop (lastElem (by omega : 1 ≤ n - k.1))).1 =
        (α.1.1.unop (lastElem (by omega : 1 ≤ n))).1 - k.1 := by
    rw [coe_singletonPreimageRight_apply]
    congr 1
    exact chainElem_val_eq_of_eq α.1 _ _
      (by rw [coe_chainElem, coe_lastElem, coe_lastElem]; omega)
  have hl1 := coe_lastElem (by omega : 1 ≤ n - k.1)
  have hl2 := coe_lastElem (by omega : 1 ≤ n)
  have hα := (preimage_singleton_eq_singleton_iff k).mp α.2
  have hklast : k < lastElem (by omega : 1 ≤ n) := by change k.1 < n; omega
  have hgt : k.1 < (α.1.1.unop (lastElem (by omega : 1 ≤ n))).1 :=
    hα.2.2 (lastElem (by omega : 1 ≤ n)) hklast
  omega

private lemma ncard_setOf_preimage_singleton_eq {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) :
    {α : OrderPreservingChain n | α.1.unop ⁻¹' {k} = {k}}.ncard =
      (2 * k.1 - 3).choose (k.1 - 2) * (2 * n - 2 * k.1 - 1).choose (n - k.1 - 1) := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (singletonPreimageEquiv k hk1 hkn),
    Nat.card_eq_fintype_card, Fintype.card_prod,
    card_orderPreservingChain (by omega : 1 ≤ k.1 - 1),
    card_orderPreservingChain (by omega : 1 ≤ n - k.1)]
  have h1 : 2 * (k.1 - 1) - 1 = 2 * k.1 - 3 := by omega
  have h2 : k.1 - 1 - 1 = k.1 - 2 := by omega
  have h3 : 2 * (n - k.1) - 1 = 2 * n - 2 * k.1 - 1 := by omega
  rw [h1, h2, h3]

private lemma ncard_rightZeroDivisorSet_interior_add {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) :
    (rightZeroDivisorSet k).ncard +
        (2 * k.1 - 3).choose (k.1 - 2) * (2 * n - 2 * k.1 - 1).choose (n - k.1 - 1) =
      (2 * n - 2).choose (n - 1) := by
  have hn2 : 2 ≤ n := by omega
  let A : Set (OrderPreservingChain n) := {α | α.1.unop ⁻¹' {k} = {k}}
  let B : Set (OrderPreservingChain n) := {α | k ∉ imSet α}
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro α hαA hαB
    have hk : α.1.unop k = k := ((preimage_singleton_eq_singleton_iff k).mp hαA).1
    exact hαB (hk ▸ apply_mem_imSet α k)
  have hdisjR : Disjoint (rightZeroDivisorSet k) (A ∪ B) := by
    rw [Set.disjoint_left]
    intro α hαR hAB
    obtain ⟨hkim, hpre⟩ := (mem_rightZeroDivisorSet_iff_imSet_and_preimage k).mp hαR
    rcases hAB with hA | hB
    · exact hpre hA
    · exact hB hkim
  have hunion : rightZeroDivisorSet k ∪ (A ∪ B) = Set.univ := by
    ext α
    simp only [A, B, Set.mem_union, mem_rightZeroDivisorSet_iff_imSet_and_preimage,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    tauto
  have hpart : (rightZeroDivisorSet k).ncard + (A.ncard + B.ncard) =
      (Set.univ : Set (OrderPreservingChain n)).ncard := by
    rw [← Set.ncard_union_eq hdisjAB (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hdisjR (Set.toFinite _) (Set.toFinite _), hunion]
  rw [ncard_setOf_preimage_singleton_eq k hk1 hkn, ncard_setOf_notMem_imSet hn2 k,
    ncard_univ_orderPreservingChain (by omega : 1 ≤ n)] at hpart
  have hpascal : (2 * n - 1).choose (n - 1) =
      (2 * n - 2).choose (n - 2) + (2 * n - 2).choose (n - 1) := by
    have ha : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have hb : n - 1 = (n - 2) + 1 := by omega
    rw [ha, hb, Nat.choose_succ_succ]
  omega

/-- Non-truncation bound for the interior right zero-divisor cardinality formula ($2 \le k \le
n - 1$). -/
theorem rightZeroDivisorSet_interior_subtrahend_le {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) :
    (2 * k.1 - 3).choose (k.1 - 2) * (2 * n - 2 * k.1 - 1).choose (n - k.1 - 1) ≤
      (2 * n - 2).choose (n - 1) := by
  have hadd := ncard_rightZeroDivisorSet_interior_add k hk1 hkn
  omega

/-- Exact cardinality of interior right zero-divisor sets $\mathsf{R}_k$ for $2 \le k \le n - 1$:
$\lvert \mathsf{R}_k \rvert = \binom{2n - 2}{n - 1} -
\binom{2k - 3}{k - 2}\binom{2n - 2k - 1}{n - k - 1}$. -/
theorem ncard_rightZeroDivisorSet_interior {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) :
    (rightZeroDivisorSet k).ncard =
      (2 * n - 2).choose (n - 1) -
        (2 * k.1 - 3).choose (k.1 - 2) * (2 * n - 2 * k.1 - 1).choose (n - k.1 - 1) := by
  have hadd := ncard_rightZeroDivisorSet_interior_add k hk1 hkn
  omega

/-! ### 4. Small-Chain Identities and Cardinalities of Two-Sided Zero-Divisors $\mathsf{Z}_k$ -/

/-- For $n = 2$, the two-sided and right zero-divisor sets of $\pi_1$ coincide:
$\mathsf{Z}_1 = \mathsf{R}_1$. -/
theorem twoSidedZeroDivisorSet_first_two :
    twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ 2)) =
      rightZeroDivisorSet (firstElem (by omega : 1 ≤ 2)) := by
  rw [twoSidedZeroDivisorSet_def, Set.inter_eq_right]
  intro α hα
  rw [mem_leftZeroDivisorSet_first_iff (le_refl 2)]
  obtain ⟨h1, h2⟩ := (mem_rightZeroDivisorSet_first_iff (le_refl 2)).mp hα
  rintro ⟨x, hx⟩
  rcases eq_firstElem_or_secondElem_le (le_refl 2) x with rfl | h2le
  · rw [h1] at hx
    exact firstElem_ne_lastElem (le_refl 2) hx
  · have hxeq : x = secondElem (le_refl 2) :=
      le_antisymm (le_lastElem (by omega) x) h2le
    rw [hxeq, h2] at hx
    exact firstElem_ne_lastElem (le_refl 2) hx

/-- For $n = 2$, the two-sided and right zero-divisor sets of $\pi_2$ coincide:
$\mathsf{Z}_2 = \mathsf{R}_2$. -/
theorem twoSidedZeroDivisorSet_last_two :
    twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ 2)) =
      rightZeroDivisorSet (lastElem (by omega : 1 ≤ 2)) := by
  rw [← dualChain_firstElem (by omega : 1 ≤ 2),
    ← image_dualOrderPreservingEquiv_twoSidedZeroDivisorSet,
    ← image_dualOrderPreservingEquiv_rightZeroDivisorSet, twoSidedZeroDivisorSet_first_two]

/-- For $n = 3$, the two-sided and right zero-divisor sets of $\pi_2$ coincide:
$\mathsf{Z}_2 = \mathsf{R}_2$. -/
theorem twoSidedZeroDivisorSet_second_three :
    twoSidedZeroDivisorSet (secondElem (by omega : 2 ≤ 3)) =
      rightZeroDivisorSet (secondElem (by omega : 2 ≤ 3)) := by
  rw [twoSidedZeroDivisorSet_def, Set.inter_eq_right]
  intro α hα
  rw [mem_leftZeroDivisorSet_interior_iff (le_refl 3) (by rw [coe_secondElem])
    (by rw [coe_secondElem])]
  by_contra! hboth
  obtain ⟨h2im, hpre⟩ := (mem_rightZeroDivisorSet_iff_imSet_and_preimage _).mp hα
  have huniv : imSet α = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    have hy1 := y.2.1; have hy3 := y.2.2
    rcases (by omega : y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3) with h | h | h
    · have hyeq : y = firstElem (by omega : 1 ≤ 3) := Subtype.ext h
      exact hyeq ▸ hboth.1
    · have hyeq : y = secondElem (by omega : 2 ≤ 3) := Subtype.ext h
      exact hyeq ▸ h2im
    · have hyeq : y = lastElem (by omega : 1 ≤ 3) := Subtype.ext h
      exact hyeq ▸ hboth.2
  have hα1 : α = 1 := ncard_imSet_eq_iff_eq_one.mp (by
    rw [huniv, Set.ncard_univ, natCard_chain])
  refine hpre ?_
  rw [hα1]
  ext x
  change (1 : OrderPreservingChain 3).1.unop x = _ ↔ x = _
  rw [one_apply_chain]

/-- Membership characterization of $\mathsf{Z}_1$ for $2 \le n$:
$\alpha \in \mathsf{Z}_1 \iff 1\alpha = 1 \land 2\alpha = 1 \land n \notin \mathrm{Im}(\alpha)$. -/
@[grind =] theorem mem_twoSidedZeroDivisorSet_first_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) ↔
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (secondElem hn) = firstElem (by omega : 1 ≤ n) ∧
        lastElem (by omega : 1 ≤ n) ∉ imSet α := by
  rw [mem_twoSidedZeroDivisorSet_iff, mem_leftZeroDivisorSet_first_iff hn,
    mem_rightZeroDivisorSet_first_iff hn]
  tauto

/-- Set characterization of $\mathsf{Z}_1$ for $2 \le n$:
$\mathsf{Z}_1 = \{\alpha \in \mathcal{O}_n : 1\alpha = 1 \land 2\alpha = 1 \land
n \notin \mathrm{Im}(\alpha)\}$. -/
theorem twoSidedZeroDivisorSet_first_eq_setOf {n : ℕ} (hn : 2 ≤ n) :
    twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n |
        α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
          α.1.unop (secondElem hn) = firstElem (by omega : 1 ≤ n) ∧
          lastElem (by omega : 1 ≤ n) ∉ imSet α} :=
  Set.ext fun _ ↦ mem_twoSidedZeroDivisorSet_first_iff hn

/-- Membership characterization of $\mathsf{Z}_n$ for $2 \le n$:
$\alpha \in \mathsf{Z}_n \iff (n - 1)\alpha = n \land n\alpha = n \land
1 \notin \mathrm{Im}(\alpha)$. -/
@[grind =] theorem mem_twoSidedZeroDivisorSet_last_iff {n : ℕ} (hn : 2 ≤ n)
    {α : OrderPreservingChain n} :
    α ∈ twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n)) ↔
      α.1.unop (predLastElem hn) = lastElem (by omega : 1 ≤ n) ∧
        α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) ∧
        firstElem (by omega : 1 ≤ n) ∉ imSet α := by
  rw [mem_twoSidedZeroDivisorSet_iff, mem_leftZeroDivisorSet_last_iff hn,
    mem_rightZeroDivisorSet_last_iff hn]
  tauto

/-- Set characterization of $\mathsf{Z}_n$ for $2 \le n$:
$\mathsf{Z}_n = \{\alpha \in \mathcal{O}_n : (n - 1)\alpha = n \land n\alpha = n \land
1 \notin \mathrm{Im}(\alpha)\}$. -/
theorem twoSidedZeroDivisorSet_last_eq_setOf {n : ℕ} (hn : 2 ≤ n) :
    twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n |
        α.1.unop (predLastElem hn) = lastElem (by omega : 1 ≤ n) ∧
          α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) ∧
          firstElem (by omega : 1 ≤ n) ∉ imSet α} :=
  Set.ext fun _ ↦ mem_twoSidedZeroDivisorSet_last_iff hn

/-- Exact cardinality of $\mathsf{Z}_1$ for $3 \le n$:
$\lvert \mathsf{Z}_1 \rvert = \binom{2n - 4}{n - 2}$. -/
theorem ncard_twoSidedZeroDivisorSet_first {n : ℕ} (hn : 3 ≤ n) :
    (twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n))).ncard =
      (2 * n - 4).choose (n - 2) := by
  classical
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  let Y : Set (Chain n) := Set.univ \ {lastElem (by omega : 1 ≤ n)}
  have h1Y : firstElem (by omega : 1 ≤ n) ∈ Y :=
    ⟨Set.mem_univ _, fun h ↦ firstElem_ne_lastElem hn2 (Set.mem_singleton_iff.mp h)⟩
  have hset : twoSidedZeroDivisorSet (firstElem (by omega : 1 ≤ n)) =
      {α : OrderPreservingChain n |
        α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
          α.1.unop (secondElem hn2) = firstElem (by omega : 1 ≤ n) ∧ imSet α ⊆ Y} := by
    rw [twoSidedZeroDivisorSet_first_eq_setOf hn2]
    ext α
    simp only [Y, Set.mem_ofPred_eq, Set.subset_def, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    exact ⟨fun ⟨h1, h2, hnot⟩ ↦ ⟨h1, h2, fun y hy hyn ↦ hnot (hyn ▸ hy)⟩,
      fun ⟨h1, h2, hsub⟩ ↦ ⟨h1, h2, fun hin ↦ hsub _ hin rfl⟩⟩
  rw [hset, ← Nat.card_coe_set_eq, Nat.card_congr (fixFirstSecondRestrictedEquivOrderHom hn2 h1Y),
    Nat.card_eq_fintype_card, card_orderHom_fin_eq_choose, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ncard_univ_sdiff_singleton]
  have hsum : (n - 1) + (n - 2) - 1 = 2 * n - 4 := by omega
  rw [hsum]

/-- Exact cardinality of $\mathsf{Z}_n$ for $3 \le n$:
$\lvert \mathsf{Z}_n \rvert = \binom{2n - 4}{n - 2}$. -/
theorem ncard_twoSidedZeroDivisorSet_last {n : ℕ} (hn : 3 ≤ n) :
    (twoSidedZeroDivisorSet (lastElem (by omega : 1 ≤ n))).ncard =
      (2 * n - 4).choose (n - 2) := by
  rw [← dualChain_firstElem (by omega : 1 ≤ n),
    ← image_dualOrderPreservingEquiv_twoSidedZeroDivisorSet,
    Set.ncard_image_of_injective _ (dualOrderPreservingEquiv n).injective,
    ncard_twoSidedZeroDivisorSet_first hn]

private def fixEndpointsInv {n : ℕ} (hn : 2 ≤ n) {Y : Set (Chain n)}
    (f : Fin (n - 2) →o Y) : OrderPreservingChain n :=
  mkOrderPreserving
    (fun x ↦
      if hx1 : x.1 = 1 then firstElem (by omega : 1 ≤ n)
      else if hxn : x.1 = n then lastElem (by omega : 1 ≤ n)
      else (f ⟨x.1 - 2, by have := chain_one_le x; have := chain_le_n x; omega⟩).1)
    (by
      intro x y hxy
      change x.1 ≤ y.1 at hxy
      dsimp only
      split_ifs with hx1 hy1 hyn hx2 hy1 hyn hy1 hyn
      · exact le_rfl
      · exact firstElem_le (by omega) _
      · exact firstElem_le (by omega) _
      · have := chain_one_le y; omega
      · exact le_rfl
      · have := chain_le_n y; omega
      · have := chain_one_le x; omega
      · exact le_lastElem (by omega) _
      · exact f.monotone (by change x.1 - 2 ≤ y.1 - 2; omega))

private lemma fixEndpointsInv_apply {n : ℕ} (hn : 2 ≤ n) {Y : Set (Chain n)}
    (f : Fin (n - 2) →o Y) (x : Chain n) :
    (fixEndpointsInv hn f).1.unop x =
      if hx1 : x.1 = 1 then firstElem (by omega : 1 ≤ n)
      else if hxn : x.1 = n then lastElem (by omega : 1 ≤ n)
      else (f ⟨x.1 - 2, by have := chain_one_le x; have := chain_le_n x; omega⟩).1 := rfl

/-- Equivalence between transformations fixing both endpoints $1$ and $n$ whose interior values lie
in $Y \subseteq X_n$ and monotone maps `Fin (n - 2) →o Y`. -/
private def fixEndpointsInteriorEquivOrderHom {n : ℕ} (hn : 2 ≤ n) (Y : Set (Chain n)) :
    {α : OrderPreservingChain n |
      α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
        α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) ∧
        ∀ x : Chain n, 2 ≤ x.1 → x.1 ≤ n - 1 → α.1.unop x ∈ Y} ≃
      (Fin (n - 2) →o Y) where
  toFun α :=
    { toFun := fun i ↦
        ⟨α.1.1.unop (chainElem (i.1 + 2) (by omega) (by omega)),
          α.2.2.2 _ (by rw [coe_chainElem]; omega) (by rw [coe_chainElem]; omega)⟩
      monotone' := by
        intro _ _ hij
        exact apply_mono α.1 (by rw [chainElem_le_chainElem]; omega) }
  invFun f :=
    ⟨fixEndpointsInv hn f, by
      refine ⟨?_, ?_, fun x hx2 hxn1 ↦ ?_⟩
      · rw [fixEndpointsInv_apply]; split_ifs with h
        · rfl
        · exact False.elim (h (coe_firstElem _))
        · exact False.elim (h (coe_firstElem _))
      · rw [fixEndpointsInv_apply]; split_ifs with h1 h2
        · rw [coe_lastElem] at h1; omega
        · rfl
        · exact False.elim (h2 (coe_lastElem _))
      · rw [fixEndpointsInv_apply]; split_ifs with h1 h2
        · omega
        · omega
        · exact (f _).2⟩
  left_inv α := by
    apply Subtype.ext
    refine orderPreservingChain_ext fun x ↦ ?_
    dsimp only
    rw [fixEndpointsInv_apply]
    split_ifs with hx1 hxn
    · have hxeq : x = firstElem (by omega : 1 ≤ n) := Subtype.ext hx1
      exact α.2.1.symm.trans (congrArg α.1.1.unop hxeq.symm)
    · have hxeq : x = lastElem (by omega : 1 ≤ n) := Subtype.ext hxn
      exact α.2.2.1.symm.trans (congrArg α.1.1.unop hxeq.symm)
    · exact Subtype.ext (chainElem_val_eq_of_eq α.1 _ x
        (by rw [coe_chainElem]; dsimp only; have := chain_one_le x; omega))
  right_inv f := by
    ext i
    change ((fixEndpointsInv hn f).1.unop (chainElem (i.1 + 2) (by omega) (by omega))).1 =
      (f i).1.1
    rw [fixEndpointsInv_apply]
    split_ifs with h1 h2
    · rw [coe_chainElem] at h1; omega
    · rw [coe_chainElem] at h2; omega
    · congr 3

private lemma ncard_setOf_endpoints_and_mem_imSet {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    {α : OrderPreservingChain n |
      firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
        k ∈ imSet α}.ncard = (2 * n - 4).choose (n - 1) := by
  classical
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  let U : Set (OrderPreservingChain n) :=
    {α | α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
      α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) ∧
      ∀ x : Chain n, 2 ≤ x.1 → x.1 ≤ n - 1 → α.1.unop x ∈ (Set.univ : Set (Chain n))}
  let W : Set (OrderPreservingChain n) :=
    {α | α.1.unop (firstElem (by omega : 1 ≤ n)) = firstElem (by omega : 1 ≤ n) ∧
      α.1.unop (lastElem (by omega : 1 ≤ n)) = lastElem (by omega : 1 ≤ n) ∧
      ∀ x : Chain n, 2 ≤ x.1 → x.1 ≤ n - 1 → α.1.unop x ∈ (Set.univ \ {k} : Set (Chain n))}
  have hWU : W ⊆ U := fun α ⟨h1, h2, _⟩ ↦ ⟨h1, h2, fun _ _ _ ↦ Set.mem_univ _⟩
  have hdiff : U \ W =
      {α : OrderPreservingChain n |
        firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
          k ∈ imSet α} := by
    ext α
    simp only [U, W, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_univ, implies_true, and_true,
      Set.mem_singleton_iff, true_and, firstElem_mem_imSet_iff, lastElem_mem_imSet_iff]
    refine ⟨fun ⟨⟨h1, hlast⟩, hnotW⟩ ↦ ⟨h1, hlast, ?_⟩,
      fun ⟨h1, hlast, ⟨x, hx⟩⟩ ↦ ⟨⟨h1, hlast⟩, fun ⟨_, _, hint⟩ ↦ ?_⟩⟩
    · by_contra hno
      refine hnotW ⟨h1, hlast, fun x _ _ hxk ↦ hno (hxk ▸ apply_mem_imSet α x)⟩
    · have hcases : x.1 = 1 ∨ (2 ≤ x.1 ∧ x.1 ≤ n - 1) ∨ x.1 = n := by
        have := chain_one_le x; have := chain_le_n x; omega
      rcases hcases with hx1 | ⟨hx2, hxn1⟩ | hxn
      · have hxeq : x = firstElem (by omega : 1 ≤ n) := Subtype.ext hx1
        rw [hxeq, h1] at hx
        have hkval : k.1 = 1 := by rw [← hx, coe_firstElem]
        omega
      · exact hint x hx2 hxn1 hx
      · have hxeq : x = lastElem (by omega : 1 ≤ n) := Subtype.ext hxn
        rw [hxeq, hlast] at hx
        have hkval : k.1 = n := by rw [← hx, coe_lastElem]
        omega
  have hU_card : U.ncard = (2 * n - 3).choose (n - 1) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (fixEndpointsInteriorEquivOrderHom hn2 Set.univ),
      Nat.card_eq_fintype_card, card_orderHom_fin_eq_choose, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Set.ncard_univ, natCard_chain]
    have hs1 : n + (n - 2) - 1 = (n - 1) + (n - 2) := by omega
    have hs2 : 2 * n - 3 = (n - 1) + (n - 2) := by omega
    rw [hs1, hs2, ← Nat.choose_symm_add]
  have hW_card : W.ncard = (2 * n - 4).choose (n - 2) := by
    rw [← Nat.card_coe_set_eq,
      Nat.card_congr (fixEndpointsInteriorEquivOrderHom hn2 (Set.univ \ {k})),
      Nat.card_eq_fintype_card, card_orderHom_fin_eq_choose, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ncard_univ_sdiff_singleton]
    have hs : (n - 1) + (n - 2) - 1 = 2 * n - 4 := by omega
    rw [hs]
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hWU
  rw [hdiff, hU_card, hW_card] at hadd
  have hpascal : (2 * n - 3).choose (n - 1) =
      (2 * n - 4).choose (n - 2) + (2 * n - 4).choose (n - 1) := by
    have ha : 2 * n - 3 = (2 * n - 4) + 1 := by omega
    have hb : n - 1 = (n - 2) + 1 := by omega
    rw [ha, hb, Nat.choose_succ_succ]
  omega

private lemma ncard_setOf_endpoints_and_preimage_singleton {n : ℕ} (k : Chain n) (hk1 : 2 ≤ k.1)
    (hkn : k.1 ≤ n - 1) :
    {α : OrderPreservingChain n |
      firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
        α.1.unop ⁻¹' {k} = {k}}.ncard =
      (2 * k.1 - 4).choose (k.1 - 2) * (2 * n - 2 * k.1 - 2).choose (n - k.1 - 1) := by
  classical
  let D : Set (OrderPreservingChain (k.1 - 1)) :=
    {α | α.1.unop (firstElem (by omega : 1 ≤ k.1 - 1)) = firstElem (by omega : 1 ≤ k.1 - 1)}
  let E : Set (OrderPreservingChain (n - k.1)) :=
    {α | α.1.unop (lastElem (by omega : 1 ≤ n - k.1)) = lastElem (by omega : 1 ≤ n - k.1)}
  let C : Set (OrderPreservingChain n) :=
    {α | firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
      α.1.unop ⁻¹' {k} = {k}}
  have hequiv : C ≃ D × E :=
    { toFun := fun α ↦
        let p := singletonPreimageEquiv k hk1 hkn ⟨α.1, α.2.2.2⟩
        (⟨p.1, (singletonPreimageEquiv_fst_firstElem k hk1 hkn ⟨α.1, α.2.2.2⟩).mpr
            ((firstElem_mem_imSet_iff _).mp α.2.1)⟩,
          ⟨p.2, (singletonPreimageEquiv_snd_lastElem k hk1 hkn ⟨α.1, α.2.2.2⟩).mpr
            ((lastElem_mem_imSet_iff _).mp α.2.2.1)⟩)
      invFun := fun q ↦
        let α := (singletonPreimageEquiv k hk1 hkn).symm (q.1.1, q.2.1)
        have happly : singletonPreimageEquiv k hk1 hkn α = (q.1.1, q.2.1) :=
          (singletonPreimageEquiv k hk1 hkn).apply_symm_apply _
        ⟨α.1, (firstElem_mem_imSet_iff _).mpr
            ((singletonPreimageEquiv_fst_firstElem k hk1 hkn α).mp (by rw [happly]; exact q.1.2)),
          (lastElem_mem_imSet_iff _).mpr
            ((singletonPreimageEquiv_snd_lastElem k hk1 hkn α).mp (by rw [happly]; exact q.2.2)),
          α.2⟩
      left_inv := fun α ↦ Subtype.ext (by
        change ((singletonPreimageEquiv k hk1 hkn).symm
          (singletonPreimageEquiv k hk1 hkn ⟨α.1, α.2.2.2⟩)).1 = α.1
        exact congrArg Subtype.val
          ((singletonPreimageEquiv k hk1 hkn).symm_apply_apply ⟨α.1, α.2.2.2⟩))
      right_inv := fun q ↦ by
        dsimp only
        have hr := (singletonPreimageEquiv k hk1 hkn).apply_symm_apply (q.1.1, q.2.1)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr)) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr hequiv, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, ncard_setOf_apply_firstElem_eq (by omega : 1 ≤ k.1 - 1),
    ncard_setOf_apply_lastElem_eq (by omega : 1 ≤ n - k.1)]
  have h1 : 2 * (k.1 - 1) - 2 = 2 * k.1 - 4 := by omega
  have h2 : k.1 - 1 - 1 = k.1 - 2 := by omega
  have h3 : 2 * (n - k.1) - 2 = 2 * n - 2 * k.1 - 2 := by omega
  rw [h1, h2, h3]

private lemma ncard_twoSidedZeroDivisorSet_interior_relations {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    ∃ a : ℕ,
      (twoSidedZeroDivisorSet k).ncard + a = (rightZeroDivisorSet k).ncard ∧
        a + (2 * k.1 - 4).choose (k.1 - 2) * (2 * n - 2 * k.1 - 2).choose (n - k.1 - 1) =
          (2 * n - 4).choose (n - 1) := by
  let A : Set (OrderPreservingChain n) :=
    {α ∈ rightZeroDivisorSet k |
      firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α}
  let B : Set (OrderPreservingChain n) :=
    {α | firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
      k ∈ imSet α}
  let C : Set (OrderPreservingChain n) :=
    {α | firstElem (by omega : 1 ≤ n) ∈ imSet α ∧ lastElem (by omega : 1 ≤ n) ∈ imSet α ∧
      α.1.unop ⁻¹' {k} = {k}}
  have hAR : A ⊆ rightZeroDivisorSet k := fun _ h ↦ h.1
  have hZdiff : rightZeroDivisorSet k \ A = twoSidedZeroDivisorSet k := by
    ext α
    simp only [A, Set.mem_sdiff, Set.mem_ofPred_eq, mem_twoSidedZeroDivisorSet_iff,
      mem_leftZeroDivisorSet_interior_iff hn hk1 hkn]
    tauto
  have hCB : C ⊆ B := by
    intro α ⟨h1, hlast, hpre⟩
    have hk : α.1.unop k = k := ((preimage_singleton_eq_singleton_iff k).mp hpre).1
    exact ⟨h1, hlast, hk ▸ apply_mem_imSet α k⟩
  have hAdiff : B \ C = A := by
    ext α
    simp only [A, B, C, Set.mem_sdiff, Set.mem_ofPred_eq,
      mem_rightZeroDivisorSet_iff_imSet_and_preimage]
    tauto
  refine ⟨A.ncard, ?_, ?_⟩
  · have h1 := Set.ncard_sdiff_add_ncard_of_subset hAR
    rwa [hZdiff] at h1
  · have h2 := Set.ncard_sdiff_add_ncard_of_subset hCB
    rw [hAdiff, ncard_setOf_endpoints_and_mem_imSet hn k hk1 hkn,
      ncard_setOf_endpoints_and_preimage_singleton k hk1 hkn] at h2
    exact h2

/-- Inner non-truncation bound for the interior two-sided zero-divisor cardinality formula
($3 \le n$, $2 \le k \le n - 1$). -/
theorem twoSidedZeroDivisorSet_interior_inner_subtrahend_le {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    (2 * k.1 - 4).choose (k.1 - 2) * (2 * n - 2 * k.1 - 2).choose (n - k.1 - 1) ≤
      (2 * n - 4).choose (n - 1) := by
  obtain ⟨_, _, h2⟩ := ncard_twoSidedZeroDivisorSet_interior_relations hn k hk1 hkn
  omega

/-- Outer non-truncation bound for the interior two-sided zero-divisor cardinality formula
($3 \le n$, $2 \le k \le n - 1$). -/
theorem twoSidedZeroDivisorSet_interior_subtrahend_le {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    (2 * n - 4).choose (n - 1) -
        (2 * k.1 - 4).choose (k.1 - 2) * (2 * n - 2 * k.1 - 2).choose (n - k.1 - 1) ≤
      (rightZeroDivisorSet k).ncard := by
  obtain ⟨_, h1, h2⟩ := ncard_twoSidedZeroDivisorSet_interior_relations hn k hk1 hkn
  omega

/-- Exact cardinality of interior two-sided zero-divisor sets $\mathsf{Z}_k$ for $3 \le n$ and
$2 \le k \le n - 1$:
$\lvert \mathsf{Z}_k \rvert = \lvert \mathsf{R}_k \rvert -
\left(\binom{2n - 4}{n - 1} - \binom{2k - 4}{k - 2}\binom{2n - 2k - 2}{n - k - 1}\right)$. -/
theorem ncard_twoSidedZeroDivisorSet_interior {n : ℕ} (hn : 3 ≤ n) (k : Chain n)
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    (twoSidedZeroDivisorSet k).ncard =
      (rightZeroDivisorSet k).ncard -
        ((2 * n - 4).choose (n - 1) -
          (2 * k.1 - 4).choose (k.1 - 2) * (2 * n - 2 * k.1 - 2).choose (n - k.1 - 1)) := by
  obtain ⟨_, h1, h2⟩ := ncard_twoSidedZeroDivisorSet_interior_relations hn k hk1 hkn
  omega

/-! ### 5. Subsemigroup Characterizations of $\mathsf{R}_k$ and $\mathsf{Z}_k$ -/

/-- Auxiliary transformation sending $x \le k$ to $1$ and $x > k$ to $k$, witnessing failure of
multiplicative closure for interior $\mathsf{R}_k$ and $\mathsf{Z}_k$. -/
private def interiorStepFirst {n : ℕ} (hn : 1 ≤ n) (k : Chain n) : OrderPreservingChain n :=
  mkOrderPreserving (fun x ↦ if x ≤ k then firstElem hn else k)
    (by
      intro x y hxy
      dsimp only
      split_ifs with hx hy hy
      · exact le_rfl
      · exact firstElem_le hn k
      · exact False.elim (hx (hxy.trans hy))
      · exact le_rfl)

private lemma interiorStepFirst_apply {n : ℕ} (hn : 1 ≤ n) (k x : Chain n) :
    (interiorStepFirst hn k).1.unop x = if x ≤ k then firstElem hn else k := rfl

private lemma interiorStepFirst_mem_twoSidedZeroDivisorSet {n : ℕ} (hn : 3 ≤ n) {k : Chain n}
    (hk1 : 2 ≤ k.1) (hkn : k.1 ≤ n - 1) :
    interiorStepFirst (by omega : 1 ≤ n) k ∈ twoSidedZeroDivisorSet k := by
  refine ⟨?_, ?_⟩
  · rw [mem_leftZeroDivisorSet_interior_iff hn hk1 hkn]
    right
    rintro ⟨x, hx⟩
    rw [interiorStepFirst_apply] at hx
    split_ifs at hx
    · have hval : 1 = n := congrArg Subtype.val hx
      omega
    · have hval : k.1 = n := congrArg Subtype.val hx
      omega
  · rw [mem_rightZeroDivisorSet_iff_exists_ne]
    refine ⟨lastElem (by omega : 1 ≤ n), ?_, ?_⟩
    · intro heq
      have hval : n = k.1 := congrArg Subtype.val heq
      omega
    · rw [interiorStepFirst_apply]
      split_ifs with hle
      · change n ≤ k.1 at hle; omega
      · rfl

private lemma interiorStepFirst_mul_self_notMem_rightZeroDivisorSet {n : ℕ} (hn : 1 ≤ n)
    {k : Chain n} (hk1 : 2 ≤ k.1) :
    interiorStepFirst hn k * interiorStepFirst hn k ∉ rightZeroDivisorSet k := by
  have hsq : interiorStepFirst hn k * interiorStepFirst hn k = constTrans (firstElem hn) := by
    refine orderPreservingChain_ext fun x ↦ ?_
    rw [mul_apply_chain, constTrans_apply, interiorStepFirst_apply, interiorStepFirst_apply]
    split_ifs with hx h1 hk
    · rfl
    · exact False.elim (h1 (firstElem_le hn k))
    · rfl
    · exact False.elim (hk le_rfl)
  rw [hsq, mem_rightZeroDivisorSet_iff_exists_ne]
  rintro ⟨i, _, hi⟩
  rw [constTrans_apply] at hi
  have hval : 1 = k.1 := congrArg Subtype.val hi
  omega

/-- For $3 \le n$, the set $\mathsf{R}_k$ of right zero-divisors of $\pi_k$ is closed under
multiplication if and only if $k = 1$ or $k = n$. -/
theorem mulClosed_rightZeroDivisorSet_iff {n : ℕ} (hn : 3 ≤ n) (k : Chain n) :
    (∀ α ∈ rightZeroDivisorSet k, ∀ β ∈ rightZeroDivisorSet k,
      α * β ∈ rightZeroDivisorSet k) ↔
      k = firstElem (by omega : 1 ≤ n) ∨ k = lastElem (by omega : 1 ≤ n) := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  refine ⟨fun hclosed ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hne
    have hk1 : 2 ≤ k.1 := by
      have := k.2.1
      have hne1 : k.1 ≠ 1 := fun h ↦ hne.1 (Subtype.ext h)
      omega
    have hkn : k.1 ≤ n - 1 := by
      have := k.2.2
      have hnen : k.1 ≠ n := fun h ↦ hne.2 (Subtype.ext h)
      omega
    have hmem : interiorStepFirst (by omega : 1 ≤ n) k ∈ rightZeroDivisorSet k :=
      (interiorStepFirst_mem_twoSidedZeroDivisorSet hn hk1 hkn).2
    exact interiorStepFirst_mul_self_notMem_rightZeroDivisorSet (by omega : 1 ≤ n) hk1
      (hclosed _ hmem _ hmem)
  · rcases hor with rfl | rfl
    · exact fun _ hα _ hβ ↦ (rightZeroDivisorSubsemigroupFirst hn2).mul_mem hα hβ
    · exact fun _ hα _ hβ ↦ (rightZeroDivisorSubsemigroupLast hn2).mul_mem hα hβ

/-- For $3 \le n$, the set $\mathsf{Z}_k$ of two-sided zero-divisors of $\pi_k$ is closed under
multiplication if and only if $k = 1$ or $k = n$. -/
theorem mulClosed_twoSidedZeroDivisorSet_iff {n : ℕ} (hn : 3 ≤ n) (k : Chain n) :
    (∀ α ∈ twoSidedZeroDivisorSet k, ∀ β ∈ twoSidedZeroDivisorSet k,
      α * β ∈ twoSidedZeroDivisorSet k) ↔
      k = firstElem (by omega : 1 ≤ n) ∨ k = lastElem (by omega : 1 ≤ n) := by
  have hn2 : 2 ≤ n := Nat.le_of_succ_le hn
  refine ⟨fun hclosed ↦ ?_, fun hor ↦ ?_⟩
  · by_contra! hne
    have hk1 : 2 ≤ k.1 := by
      have := k.2.1
      have hne1 : k.1 ≠ 1 := fun h ↦ hne.1 (Subtype.ext h)
      omega
    have hkn : k.1 ≤ n - 1 := by
      have := k.2.2
      have hnen : k.1 ≠ n := fun h ↦ hne.2 (Subtype.ext h)
      omega
    have hmem := interiorStepFirst_mem_twoSidedZeroDivisorSet hn hk1 hkn
    exact interiorStepFirst_mul_self_notMem_rightZeroDivisorSet (by omega : 1 ≤ n) hk1
      (hclosed _ hmem _ hmem).2
  · rcases hor with rfl | rfl
    · exact fun _ hα _ hβ ↦ (twoSidedZeroDivisorSubsemigroupFirst hn2).mul_mem hα hβ
    · exact fun _ hα _ hβ ↦ (twoSidedZeroDivisorSubsemigroupLast hn2).mul_mem hα hβ

end Papers.arxiv_2507_04900
