module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Commuting degree for
   BCK-algebras", arXiv:2504.17283v1, https://arxiv.org/abs/2504.17283v1. Original paper copyright
   (c) 2025 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17283.CommutingDegrees

/-!
# Uniqueness of the BCK-Algebra Achieving Minimum Commuting Degree

This module formalizes Theorem 3.5 (`\label{unique minimum}`, `Commuting_degrees.tex:278-420`) of
C. Matthew Evans, *Commuting degrees for BCK-algebras* (`arXiv:2504.17283v1`), proving that for
each $n \ge 3$ (and $n = 2$), the chain algebra $\mathbf{M}_n$ (`MinCDAlgebra n`) is the unique
(up to isomorphism) BCK-algebra of order $n$ achieving the minimum commuting degree
$(3n - 2)/n^2$, including the intermediate Claim 1 (`Commuting_degrees.tex:307-308`), Claim 2
(`Commuting_degrees.tex:383-384`), the updated Cayley table (Table 3,
`Commuting_degrees.tex:408-438`), and the explicit piecewise isomorphism
(`Commuting_degrees.tex:414-420`).

## Main definitions and results

- `MinCDExtension`: setup for a BCK-algebra $\mathbf{A}$ of order $n + 1$ achieving the minimum
  commuting degree $(3(n + 1) - 2)/(n + 1)^2$ as a one-element extension $\mathbf{A} = \mathbf{B}
  \cup \{a\}$ of a subalgebra $\mathbf{B} \cong \mathbf{M}_n$ (Table 2,
  `Commuting_degrees.tex:285-303`).
- `MinCDExtension.claim2_bckSub_eq_self`: Claim 2 (`Commuting_degrees.tex:383-397`), proving
  $a \cdot j = a$ for all $j \in \mathbf{M}_n$ with $j \le a$.
- `MinCDExtension.claim1_comparable`: Claim 1 (`Commuting_degrees.tex:307-406`), proving that $a$
  is comparable to every element of $\mathbf{M}_n$, so the Hasse diagram of $\mathbf{A}$ is linear.
- `MinCDExtension.bckSub_upper_eq_self`: the upper-interval rule $\ell \cdot a = \ell$ for all
  $\ell \in \mathbf{M}_n$ with $a < \ell$ (`Commuting_degrees.tex:408-413`, Table 3
  `\label{tab:updated alg A}`).
- `MinCDExtension.equivMinCDAlgebraSucc`: the explicit piecewise isomorphism
  $\mathbf{A} \xrightarrow{\sim} \mathbf{M}_{n + 1}$ sending $j \mapsto j$ for $j \in [0, k]$,
  $a \mapsto k + 1$, and $j \mapsto j + 1$ for $j \in [k + 1, n - 1]$
  (`Commuting_degrees.tex:414-420`).
- `unique_minimum_of_card_commutingPairs`, `unique_minimum`: Theorem 3.5
  (`\label{unique minimum}`, `Commuting_degrees.tex:278-280`), proving that for every $n \ge 3$
  (and $n \ge 2$), $\mathbf{M}_n$ is the unique BCK-algebra of order $n$ with commuting degree
  $(3n - 2)/n^2$.
-/

public section

namespace Papers.arxiv_2504_17283

open SubtractiveBCKAlgebra

/-! ## One-Element Extension Setup (Table 2, `Commuting_degrees.tex:285-303`) -/

/-- Setup of the inductive step of Theorem 3.5 (`Commuting_degrees.tex:285-303`): a BCK-algebra
$\mathbf{A}$ with no two distinct non-zero commuting elements (i.e. $|C(\mathbf{A})| = 3|\mathbf{A}|
- 2$), written as a one-element extension $A = B \cup \{a\}$ of a subalgebra $\mathbf{B}$ isomorphic
to $\mathbf{M}_n$ ($n \ge 1$). -/
structure MinCDExtension (A : Type*) [SubtractiveBCKAlgebra A] (n : ℕ) [NeZero n] where
  /-- The element $a \in A \setminus B$. -/
  a : A
  /-- The element $a$ is non-zero (since $0 \in B$). -/
  ha0 : a ≠ 0
  /-- The codimension-one subalgebra $\mathbf{B} = A \setminus \{a\}$. -/
  B : BCKSubalgebra A
  /-- Membership characterization $x \in B \iff x \ne a$. -/
  mem_B_iff : ∀ x : A, x ∈ B ↔ x ≠ a
  /-- Identification $\mathbf{M}_n \xrightarrow{\sim} \mathbf{B}$. -/
  iso : BCKEquiv (MinCDAlgebra n) B
  /-- Minimality of $\mathbf{A}$ with respect to commuting degree: no two distinct non-zero
  elements of $\mathbf{A}$ commute (`Commuting_degrees.tex:285, 380`). -/
  no_comm : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≠ y → ¬BCKCommutes x y

namespace MinCDExtension

variable {A : Type*} [SubtractiveBCKAlgebra A] {n : ℕ} [NeZero n]
  (D : MinCDExtension A n)

/-- The embedding $\mathbf{M}_n \hookrightarrow \mathbf{A}$ identifying $\mathbf{M}_n$ with the
subalgebra $\mathbf{B} \subseteq \mathbf{A}$ (`Commuting_degrees.tex:286`). -/
@[expose] def emb (j : MinCDAlgebra n) : A :=
  (D.iso j : A)

@[simp]
theorem emb_mem_B (j : MinCDAlgebra n) : D.emb j ∈ D.B :=
  (D.iso j).2

@[simp]
theorem emb_ne_a (j : MinCDAlgebra n) : D.emb j ≠ D.a :=
  (D.mem_B_iff (D.emb j)).mp (D.emb_mem_B j)

@[simp]
theorem a_ne_emb (j : MinCDAlgebra n) : D.a ≠ D.emb j :=
  (D.emb_ne_a j).symm

@[simp]
theorem emb_zero : D.emb 0 = 0 := by
  change (D.iso 0 : A) = 0
  rw [D.iso.map_zero]
  rfl

@[simp]
theorem emb_bckSub (i j : MinCDAlgebra n) :
    D.emb (bckSub i j) = bckSub (D.emb i) (D.emb j) := by
  change (D.iso (bckSub i j) : A) = bckSub (D.iso i : A) (D.iso j : A)
  rw [D.iso.map_bckSub]
  rfl

@[simp]
theorem emb_bckMeet (i j : MinCDAlgebra n) :
    D.emb (bckMeet i j) = bckMeet (D.emb i) (D.emb j) := by
  simp [bckMeet_def]

theorem emb_injective : Function.Injective D.emb := by
  intro i j hij
  apply D.iso.toEquiv.injective
  exact Subtype.ext hij

@[simp]
theorem emb_inj {i j : MinCDAlgebra n} : D.emb i = D.emb j ↔ i = j :=
  D.emb_injective.eq_iff

@[simp]
theorem emb_eq_zero_iff {j : MinCDAlgebra n} : D.emb j = 0 ↔ j = 0 := by
  rw [← D.emb_zero, D.emb_inj]

theorem emb_eq_zero_iff_val {j : MinCDAlgebra n} : D.emb j = 0 ↔ j.val = 0 := by
  rw [D.emb_eq_zero_iff, MinCDAlgebra.eq_zero_iff_val_eq_zero]

@[simp]
theorem emb_le_emb_iff {i j : MinCDAlgebra n} : D.emb i ≤ D.emb j ↔ i.val ≤ j.val := by
  rw [le_iff_bckSub_eq_zero, ← D.emb_bckSub, D.emb_eq_zero_iff,
    ← le_iff_bckSub_eq_zero, MinCDAlgebra.le_iff_val_le]

/-- Every element of $\mathbf{A} = \mathbf{B} \cup \{a\}$ is either $a$ or `D.emb j` for some
$j \in \mathbf{M}_n$. -/
theorem eq_a_or_exists_emb (x : A) :
    x = D.a ∨ ∃ j : MinCDAlgebra n, x = D.emb j := by
  by_cases hx : x = D.a
  · exact Or.inl hx
  · right
    have hxB : x ∈ D.B := (D.mem_B_iff x).mpr hx
    refine ⟨D.iso.symm ⟨x, hxB⟩, ?_⟩
    unfold emb
    rw [D.iso.apply_symm_apply]

/-- For every non-zero $j \in \mathbf{M}_n$, $a$ and $j$ do not commute. -/
theorem not_bckCommutes_a_emb {j : MinCDAlgebra n} (hj0 : j ≠ 0) :
    ¬BCKCommutes D.a (D.emb j) := by
  apply D.no_comm D.a (D.emb j) D.ha0
  · rwa [Ne, D.emb_eq_zero_iff]
  · exact D.a_ne_emb j

theorem not_bckCommutes_emb_a {j : MinCDAlgebra n} (hj0 : j ≠ 0) :
    ¬BCKCommutes (D.emb j) D.a := by
  rw [bckCommutes_comm]
  exact D.not_bckCommutes_a_emb hj0

/-- If $j \in \mathbf{M}_n$ satisfies $j \le a$, then $a \not\le j$ (since $a \ne j$). -/
theorem not_a_le_emb_of_emb_le_a {j : MinCDAlgebra n} (hj : D.emb j ≤ D.a) :
    ¬(D.a ≤ D.emb j) := by
  intro haj
  exact D.a_ne_emb j (SubtractiveBCKAlgebra.le_antisymm haj hj)

/-- If $j \in \mathbf{M}_n$ satisfies $j \le a$ and $i \le j$, then $i \le a$. -/
theorem emb_le_a_of_val_le {i j : MinCDAlgebra n} (hij : i.val ≤ j.val)
    (hj : D.emb j ≤ D.a) : D.emb i ≤ D.a :=
  SubtractiveBCKAlgebra.le_trans (D.emb_le_emb_iff.mpr hij) hj

/-! ## Claim 2 (`Commuting_degrees.tex:383-397`) -/

/-- For $j \in \mathbf{M}_n$ with $j \le a$, we have $j \cdot a = 0$ and $a \wedge j = j$
(`Commuting_degrees.tex:380`). -/
theorem bckMeet_a_emb_of_le {j : MinCDAlgebra n} (hj : D.emb j ≤ D.a) :
    bckMeet D.a (D.emb j) = D.emb j := by
  rw [bckMeet_def, (le_iff_bckSub_eq_zero _ _).mp hj, bckSub_zero]

/-- Claim 2 (`Commuting_degrees.tex:383-397`): For every $j \in \mathbf{M}_n$ such that
$j \le a$ (so $\{0, 1, \ldots, j\} \subseteq [0, a]$), we have $a \cdot j = a$. -/
theorem claim2_bckSub_eq_self :
    ∀ (j : MinCDAlgebra n), D.emb j ≤ D.a → bckSub D.a (D.emb j) = D.a := by
  suffices h : ∀ (m : ℕ) (hm : m < n),
      D.emb ⟨⟨m, hm⟩⟩ ≤ D.a → bckSub D.a (D.emb ⟨⟨m, hm⟩⟩) = D.a by
    intro j hj
    exact h j.val j.val_lt hj
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hma
    let j : MinCDAlgebra n := ⟨⟨m, hm⟩⟩
    change D.emb j ≤ D.a at hma
    change bckSub D.a (D.emb j) = D.a
    by_cases hm0 : m = 0
    · have hj0 : j = 0 := MinCDAlgebra.ext_val hm0
      rw [hj0, D.emb_zero, bckSub_zero]
    · have hj0 : j ≠ 0 := fun h => hm0 (MinCDAlgebra.eq_zero_iff_val_eq_zero.mp h)
      -- Step 1 (`Commuting_degrees.tex:391-392`): prove `j ∧ a = 0`.
      have hmeet_zero : bckMeet (D.emb j) D.a = 0 := by
        have hw_le_j : bckMeet (D.emb j) D.a ≤ D.emb j := bckMeet_le_left (D.emb j) D.a
        have hw_le_a : bckMeet (D.emb j) D.a ≤ D.a := bckMeet_le_right (D.emb j) D.a
        rcases D.eq_a_or_exists_emb (bckMeet (D.emb j) D.a) with hwa | ⟨i, hwi⟩
        · exfalso
          rw [hwa] at hw_le_j
          exact D.not_a_le_emb_of_emb_le_a hma hw_le_j
        · rw [hwi] at hw_le_j hw_le_a ⊢
          have hij : i.val ≤ m := D.emb_le_emb_iff.mp hw_le_j
          have hij_ne : i ≠ j := by
            intro heq
            subst heq
            apply D.not_bckCommutes_emb_a hj0
            rw [bckCommutes_iff, hwi, D.bckMeet_a_emb_of_le hma]
          have hij_lt : i.val < m :=
            lt_of_le_of_ne hij (fun hval => hij_ne (MinCDAlgebra.ext_val hval))
          by_cases hi0 : i.val = 0
          · exact D.emb_eq_zero_iff_val.mpr hi0
          · exfalso
            have hai : bckSub D.a (D.emb i) = D.a := ih i.val hij_lt i.val_lt hw_le_a
            -- Equation (L392): `i = j ∧ a = a · (a · j) = (a · i) · (a · j) =
            -- (a · (a · j)) · i = i · i = 0`.
            have hcalc : D.emb i = 0 := by
              calc D.emb i
                _ = bckMeet (D.emb j) D.a := hwi.symm
                _ = bckSub D.a (bckSub D.a (D.emb j)) := by rw [bckMeet_def]
                _ = bckSub (bckSub D.a (D.emb i)) (bckSub D.a (D.emb j)) := by
                      conv_rhs => rw [hai]
                _ = bckSub (bckSub D.a (bckSub D.a (D.emb j))) (D.emb i) :=
                      bckSub_left_comm D.a (D.emb i) (bckSub D.a (D.emb j))
                _ = bckSub (D.emb i) (D.emb i) := by rw [← bckMeet_def, hwi]
                _ = 0 := bckSub_self (D.emb i)
            exact hi0 (D.emb_eq_zero_iff_val.mp hcalc)
      -- Step 2 (`Commuting_degrees.tex:394-396`): deduce `a · j = a`.
      have hu_le_a : bckSub D.a (D.emb j) ≤ D.a := bckSub_le_self D.a (D.emb j)
      rcases D.eq_a_or_exists_emb (bckSub D.a (D.emb j)) with hua | ⟨l, hul⟩
      · exact hua
      · exfalso
        rw [hul] at hu_le_a
        have hal0 : bckSub D.a (D.emb l) = 0 := by
          rw [← hul, ← bckMeet_def, hmeet_zero]
        have hal_le : D.a ≤ D.emb l := (le_iff_bckSub_eq_zero D.a (D.emb l)).mpr hal0
        exact D.not_a_le_emb_of_emb_le_a hu_le_a hal_le

theorem claim2_bckMeet_emb_a_eq_zero {j : MinCDAlgebra n} (hj : D.emb j ≤ D.a) :
    bckMeet (D.emb j) D.a = 0 := by
  rw [bckMeet_def, D.claim2_bckSub_eq_self j hj, bckSub_self]

/-! ## Claim 1 (`Commuting_degrees.tex:307-406`) -/

/-- Claim 1 (`Commuting_degrees.tex:307-406`): The element $a$ must be comparable to every element
of $\mathbf{M}_n$, meaning the Hasse diagram for $\mathbf{A}$ is linear. -/
theorem claim1_comparable (j : MinCDAlgebra n) :
    D.emb j ≤ D.a ∨ D.a ≤ D.emb j := by
  suffices h : ∀ (m : ℕ) (hm : m < n),
      D.emb ⟨⟨m, hm⟩⟩ ≤ D.a ∨ D.a ≤ D.emb ⟨⟨m, hm⟩⟩ by
    exact h j.val j.val_lt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let mElem : MinCDAlgebra n := ⟨⟨m, hm⟩⟩
    change D.emb mElem ≤ D.a ∨ D.a ≤ D.emb mElem
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnot_le_a, hnot_a_le⟩
    -- Notice `m ≠ 0` since `0 ≤ a`.
    have hm0 : m ≠ 0 := by
      intro h0
      have hzero : mElem = 0 := MinCDAlgebra.ext_val h0
      apply hnot_le_a
      rw [hzero, D.emb_zero]
      exact SubtractiveBCKAlgebra.zero_le D.a
    have hmElem0 : mElem ≠ 0 := fun h => hm0 (MinCDAlgebra.eq_zero_iff_val_eq_zero.mp h)
    -- Every `i < m` is comparable to `a` by IH, and cannot satisfy `a ≤ i` since `i ≤ m`.
    have hbelow_le_a : ∀ (i : MinCDAlgebra n), i.val < m → D.emb i ≤ D.a := by
      intro i hi
      rcases ih i.val hi i.val_lt with hia | hai
      · exact hia
      · exfalso
        apply hnot_a_le
        exact SubtractiveBCKAlgebra.le_trans hai (D.emb_le_emb_iff.mpr (le_of_lt hi))
    -- Line 399-400: `a · (k + 1) ≤ a`, so `a · (k + 1) = a` and `(k + 1) ∧ a = 0`.
    have ha_sub_m : bckSub D.a (D.emb mElem) = D.a := by
      have hu_le : bckSub D.a (D.emb mElem) ≤ D.a := bckSub_le_self D.a (D.emb mElem)
      rcases D.eq_a_or_exists_emb (bckSub D.a (D.emb mElem)) with hua | ⟨i, hui⟩
      · exact hua
      · exfalso
        rw [hui] at hu_le
        have hai : bckSub D.a (D.emb i) = D.a := D.claim2_bckSub_eq_self i hu_le
        have hmeet : bckMeet (D.emb mElem) D.a = D.a := by
          rw [bckMeet_def, hui, hai]
        have hle : D.a ≤ D.emb mElem := by
          rw [← hmeet]
          exact bckMeet_le_left (D.emb mElem) D.a
        exact hnot_a_le hle
    have hmeet_m_a : bckMeet (D.emb mElem) D.a = 0 := by
      rw [bckMeet_def, ha_sub_m, bckSub_self]
    -- Line 402-404: analyze `(k + 1) · a ≤ k + 1`.
    have hv_le_m : bckSub (D.emb mElem) D.a ≤ D.emb mElem :=
      bckSub_le_self (D.emb mElem) D.a
    rcases D.eq_a_or_exists_emb (bckSub (D.emb mElem) D.a) with hva | ⟨i, hvi⟩
    · rw [hva] at hv_le_m
      exact hnot_a_le hv_le_m
    · rw [hvi] at hv_le_m
      have him : i.val ≤ m := D.emb_le_emb_iff.mp hv_le_m
      rcases eq_or_lt_of_le him with him_eq | him_lt
      · -- Case `(k + 1) · a = k + 1` (L403-404): `a ∧ (k + 1) = 0 = (k + 1) ∧ a`.
        have hi_eq : i = mElem := MinCDAlgebra.ext_val him_eq
        rw [hi_eq] at hvi
        have hmeet_a_m : bckMeet D.a (D.emb mElem) = 0 := by
          rw [bckMeet_def, hvi, bckSub_self]
        apply D.not_bckCommutes_a_emb hmElem0
        rw [bckCommutes_iff, hmeet_a_m, hmeet_m_a]
      · -- Case `(k + 1) · a = i` with `i ≤ k` (L402-403): `a ∧ (k + 1) = (k + 1) · i = k + 1`.
        have hsub_mi : bckSub mElem i = mElem :=
          MinCDAlgebra.bckSub_eq_self_of_lt him_lt
        have hmeet_a_m : bckMeet D.a (D.emb mElem) = D.emb mElem := by
          rw [bckMeet_def, hvi, ← D.emb_bckSub, hsub_mi]
        have hle : D.emb mElem ≤ D.a := by
          rw [← hmeet_a_m]
          exact bckMeet_le_left D.a (D.emb mElem)
        exact hnot_le_a hle

include D in
/-- By Claim 1, $\mathbf{A}$ is linearly ordered (`IsChainBCK A`,
`Commuting_degrees.tex:307-308, 408`). -/
theorem isChainBCK : IsChainBCK A := by
  rw [isChainBCK_iff]
  intro x y
  rcases D.eq_a_or_exists_emb x with rfl | ⟨i, rfl⟩ <;>
    rcases D.eq_a_or_exists_emb y with rfl | ⟨j, rfl⟩
  · exact Or.inl (SubtractiveBCKAlgebra.le_refl D.a)
  · exact (D.claim1_comparable j).symm
  · exact D.claim1_comparable i
  · rw [D.emb_le_emb_iff, D.emb_le_emb_iff]
    exact Nat.le_total i.val j.val

/-! ## Upper Interval Multiplication and Table 3 (`Commuting_degrees.tex:408-438`) -/

/-- For every $\ell \in \mathbf{M}_n$ with $a \le \ell$ (so $a < \ell$), we have
$\ell \cdot a = \ell$ (`Commuting_degrees.tex:408-413`, Table 3 `\label{tab:updated alg A}`). -/
theorem bckSub_upper_eq_self {l : MinCDAlgebra n} (hl : D.a ≤ D.emb l) :
    bckSub (D.emb l) D.a = D.emb l := by
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, D.emb_zero] at hl
    exact D.ha0 (SubtractiveBCKAlgebra.le_zero_iff.mp hl)
  have hmeet_l_a : bckMeet (D.emb l) D.a = D.a := by
    rw [bckMeet_def, (le_iff_bckSub_eq_zero D.a (D.emb l)).mp hl, bckSub_zero]
  have hv_le_l : bckSub (D.emb l) D.a ≤ D.emb l := bckSub_le_self (D.emb l) D.a
  rcases D.eq_a_or_exists_emb (bckSub (D.emb l) D.a) with hva | ⟨i, hvi⟩
  · -- If `l · a = a`, then `a ∧ l = l · a = a = l ∧ a`, contradicting minimality.
    exfalso
    have hmeet_a_l : bckMeet D.a (D.emb l) = D.a := by
      rw [bckMeet_def, hva, hva]
    apply D.not_bckCommutes_a_emb hl0
    rw [bckCommutes_iff, hmeet_a_l, hmeet_l_a]
  · rw [hvi] at hv_le_l ⊢
    have hil : i.val ≤ l.val := D.emb_le_emb_iff.mp hv_le_l
    rcases eq_or_lt_of_le hil with hil_eq | hil_lt
    · exact congrArg D.emb (MinCDAlgebra.ext_val hil_eq)
    · -- If `l · a = i < l`, then `a ∧ l = l · i = l ≤ a`, contradicting `a < l`.
      exfalso
      have hsub_li : bckSub l i = l := MinCDAlgebra.bckSub_eq_self_of_lt hil_lt
      have hmeet_a_l : bckMeet D.a (D.emb l) = D.emb l := by
        rw [bckMeet_def, hvi, ← D.emb_bckSub, hsub_li]
      have hle_a : D.emb l ≤ D.a := by
        rw [← hmeet_a_l]
        exact bckMeet_le_left D.a (D.emb l)
      exact D.a_ne_emb l (SubtractiveBCKAlgebra.le_antisymm hl hle_a)

include D in
/-- Complete updated Cayley table for $\mathbf{A}$ (Table 3,
`Commuting_degrees.tex:414, 422-438`): for all $x, y \in \mathbf{A}$, $x \cdot y = 0$ if
$x \le y$, and $x \cdot y = x$ if $x \not\le y$. -/
theorem bckSub_eq_self_of_not_le {x y : A} (hxy : ¬(x ≤ y)) :
    bckSub x y = x := by
  have hyx : y ≤ x := (isChainBCK_iff.mp D.isChainBCK x y).resolve_left hxy
  rcases D.eq_a_or_exists_emb x with rfl | ⟨i, rfl⟩ <;>
    rcases D.eq_a_or_exists_emb y with rfl | ⟨j, rfl⟩
  · exact (hxy (SubtractiveBCKAlgebra.le_refl D.a)).elim
  · exact D.claim2_bckSub_eq_self j hyx
  · exact D.bckSub_upper_eq_self hyx
  · rw [D.emb_le_emb_iff] at hxy
    rw [← D.emb_bckSub, MinCDAlgebra.bckSub_eq_self_of_lt (not_le.mp hxy)]

/-! ## Explicit Isomorphism $\mathbf{A} \xrightarrow{\sim} \mathbf{M}_{n + 1}$
(`Commuting_degrees.tex:414-420`) -/

variable [DecidableEq A]

/-- Number of elements $j \in \mathbf{M}_n$ with $j \le a$ (equal to $k + 1$ in the notation
$\{0, 1, \ldots, k\} = \{j \in \mathbf{M}_n \mid j \le a\}$ of `Commuting_degrees.tex:408-419`). -/
def lowerCount : ℕ :=
  (Finset.univ.filter (fun j : MinCDAlgebra n => bckSub (D.emb j) D.a = 0)).card

theorem emb_le_a_iff_val_lt_lowerCount (j : MinCDAlgebra n) :
    D.emb j ≤ D.a ↔ j.val < D.lowerCount := by
  let S : Finset (MinCDAlgebra n) :=
    Finset.univ.filter (fun i : MinCDAlgebra n => bckSub (D.emb i) D.a = 0)
  have hmem : ∀ i : MinCDAlgebra n, i ∈ S ↔ D.emb i ≤ D.a := by
    intro i
    simp [S, le_iff_bckSub_eq_zero]
  have hdown : ∀ i k : MinCDAlgebra n, i.val ≤ k.val → k ∈ S → i ∈ S := by
    intro i k hik hk
    exact (hmem i).mpr (D.emb_le_a_of_val_le hik ((hmem k).mp hk))
  -- Any downward-closed subset S of MinCDAlgebra n is `{i | i.val < S.card}`.
  constructor
  · intro hj
    have hjS : j ∈ S := (hmem j).mpr hj
    let I : Finset (MinCDAlgebra n) :=
      Finset.univ.filter (fun i : MinCDAlgebra n => i.val ≤ j.val)
    have hI_sub : I ⊆ S := by
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hdown i j hi hjS
    have hI_card : I.card = j.val + 1 := by
      have hbij : I.card = (Finset.range (j.val + 1)).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]
          omega
        · intro i₁ _ i₂ _ h
          exact MinCDAlgebra.ext_val h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hmn : m < n := lt_of_le_of_lt (Nat.le_of_lt_succ hm) j.val_lt
          refine ⟨⟨⟨m, hmn⟩⟩, ?_, rfl⟩
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_of_lt_succ hm
      rw [hbij, Finset.card_range]
    have hle : j.val + 1 ≤ D.lowerCount := hI_card ▸ Finset.card_le_card hI_sub
    omega
  · intro hlt
    by_contra hnot
    have hS_sub : S ⊆ Finset.univ.filter (fun i : MinCDAlgebra n => i.val < j.val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hia : D.emb i ≤ D.a := (hmem i).mp hi
      by_contra hge
      have hji : j.val ≤ i.val := not_lt.mp hge
      exact hnot (D.emb_le_a_of_val_le hji hia)
    have hcard_le :
        (Finset.univ.filter (fun i : MinCDAlgebra n => i.val < j.val)).card ≤ j.val := by
      have hbij :
          (Finset.univ.filter (fun i : MinCDAlgebra n => i.val < j.val)).card =
            (Finset.range j.val).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h
          exact MinCDAlgebra.ext_val h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hmn : m < n := lt_trans hm j.val_lt
          refine ⟨⟨⟨m, hmn⟩⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hm
      rw [hbij, Finset.card_range]
    have hle : D.lowerCount ≤ j.val := le_trans (Finset.card_le_card hS_sub) hcard_le
    omega

theorem lowerCount_le_n : D.lowerCount ≤ n := by
  unfold lowerCount
  have hle :
      (Finset.univ.filter (fun j : MinCDAlgebra n => bckSub (D.emb j) D.a = 0)).card ≤
        Fintype.card (MinCDAlgebra n) :=
    Finset.card_filter_le _ _
  simpa using hle

/-- The index map $\mathbf{M}_n \to \mathbf{M}_{n + 1}$ from `Commuting_degrees.tex:415-419`:
$j \mapsto j$ for $j \in [0, k]$ ($j \le a$), and $j \mapsto j + 1$ for $j \in [k + 1, n - 1]$
($a < j$). -/
def shiftIndex (j : MinCDAlgebra n) : MinCDAlgebra (n + 1) :=
  if j.val < D.lowerCount then
    ⟨⟨j.val, Nat.lt_succ_of_lt j.val_lt⟩⟩
  else
    ⟨⟨j.val + 1, Nat.succ_lt_succ j.val_lt⟩⟩

/-- The image of $a$ under $\mathbf{A} \xrightarrow{\sim} \mathbf{M}_{n + 1}$ is $k + 1$
(`D.lowerCount`, `Commuting_degrees.tex:417`). -/
def aIndex : MinCDAlgebra (n + 1) :=
  ⟨⟨D.lowerCount, Nat.lt_succ_of_le D.lowerCount_le_n⟩⟩

@[simp]
theorem aIndex_val : D.aIndex.val = D.lowerCount := by
  unfold aIndex
  rfl

theorem shiftIndex_val_of_le {j : MinCDAlgebra n} (hj : D.emb j ≤ D.a) :
    (D.shiftIndex j).val = j.val := by
  have hlt : j.val < D.lowerCount := (D.emb_le_a_iff_val_lt_lowerCount j).mp hj
  simp only [shiftIndex, hlt, ↓reduceIte]
  rfl

theorem shiftIndex_val_of_not_le {j : MinCDAlgebra n} (hj : ¬(D.emb j ≤ D.a)) :
    (D.shiftIndex j).val = j.val + 1 := by
  have hnot : ¬(j.val < D.lowerCount) :=
    mt (D.emb_le_a_iff_val_lt_lowerCount j).mpr hj
  simp only [shiftIndex, hnot, ↓reduceIte]
  rfl

theorem shiftIndex_val_ne_lowerCount (j : MinCDAlgebra n) :
    (D.shiftIndex j).val ≠ D.lowerCount := by
  by_cases hj : D.emb j ≤ D.a
  · rw [D.shiftIndex_val_of_le hj]
    have hlt := (D.emb_le_a_iff_val_lt_lowerCount j).mp hj
    omega
  · rw [D.shiftIndex_val_of_not_le hj]
    have hnot : ¬(j.val < D.lowerCount) :=
      mt (D.emb_le_a_iff_val_lt_lowerCount j).mpr hj
    omega

theorem shiftIndex_le_aIndex_iff (j : MinCDAlgebra n) :
    D.shiftIndex j ≤ D.aIndex ↔ D.emb j ≤ D.a := by
  rw [MinCDAlgebra.le_iff_val_le, D.aIndex_val]
  by_cases hj : D.emb j ≤ D.a
  · rw [D.shiftIndex_val_of_le hj]
    have hlt := (D.emb_le_a_iff_val_lt_lowerCount j).mp hj
    exact ⟨fun _ => hj, fun _ => le_of_lt hlt⟩
  · rw [D.shiftIndex_val_of_not_le hj]
    have hnot : ¬(j.val < D.lowerCount) :=
      mt (D.emb_le_a_iff_val_lt_lowerCount j).mpr hj
    exact ⟨fun hle => by omega, fun h => (hj h).elim⟩

theorem aIndex_le_shiftIndex_iff (j : MinCDAlgebra n) :
    D.aIndex ≤ D.shiftIndex j ↔ D.a ≤ D.emb j := by
  rw [MinCDAlgebra.le_iff_val_le, D.aIndex_val]
  by_cases hj : D.emb j ≤ D.a
  · rw [D.shiftIndex_val_of_le hj]
    have hlt := (D.emb_le_a_iff_val_lt_lowerCount j).mp hj
    have hnot_a_le : ¬(D.a ≤ D.emb j) := D.not_a_le_emb_of_emb_le_a hj
    exact ⟨fun hle => by omega, fun h => (hnot_a_le h).elim⟩
  · rw [D.shiftIndex_val_of_not_le hj]
    have hnot : ¬(j.val < D.lowerCount) :=
      mt (D.emb_le_a_iff_val_lt_lowerCount j).mpr hj
    have ha_le : D.a ≤ D.emb j := (D.claim1_comparable j).resolve_left hj
    exact ⟨fun _ => ha_le, fun _ => by omega⟩

theorem shiftIndex_le_shiftIndex_iff (i j : MinCDAlgebra n) :
    D.shiftIndex i ≤ D.shiftIndex j ↔ D.emb i ≤ D.emb j := by
  rw [MinCDAlgebra.le_iff_val_le, D.emb_le_emb_iff]
  by_cases hi : D.emb i ≤ D.a <;> by_cases hj : D.emb j ≤ D.a
  · rw [D.shiftIndex_val_of_le hi, D.shiftIndex_val_of_le hj]
  · rw [D.shiftIndex_val_of_le hi, D.shiftIndex_val_of_not_le hj]
    have hlt1 := (D.emb_le_a_iff_val_lt_lowerCount i).mp hi
    have hnot2 : ¬(j.val < D.lowerCount) :=
      mt (D.emb_le_a_iff_val_lt_lowerCount j).mpr hj
    omega
  · rw [D.shiftIndex_val_of_not_le hi, D.shiftIndex_val_of_le hj]
    have hnot1 : ¬(i.val < D.lowerCount) :=
      mt (D.emb_le_a_iff_val_lt_lowerCount i).mpr hi
    have hlt2 := (D.emb_le_a_iff_val_lt_lowerCount j).mp hj
    omega
  · rw [D.shiftIndex_val_of_not_le hi, D.shiftIndex_val_of_not_le hj]
    omega

/-- Forward map of the isomorphism $\mathbf{A} \xrightarrow{\sim} \mathbf{M}_{n + 1}$
(`Commuting_degrees.tex:415-419`). -/
def toMinCD (x : A) : MinCDAlgebra (n + 1) :=
  if hx : x = D.a then
    D.aIndex
  else
    D.shiftIndex (D.iso.symm ⟨x, (D.mem_B_iff x).mpr hx⟩)

@[simp]
theorem toMinCD_a : D.toMinCD D.a = D.aIndex := by
  simp [toMinCD]

@[simp]
theorem toMinCD_emb (j : MinCDAlgebra n) : D.toMinCD (D.emb j) = D.shiftIndex j := by
  have hne : D.emb j ≠ D.a := D.emb_ne_a j
  simp only [toMinCD, hne, ↓reduceDIte]
  have hEq : (⟨D.emb j, (D.mem_B_iff (D.emb j)).mpr hne⟩ : D.B) = D.iso j :=
    Subtype.ext rfl
  rw [hEq, D.iso.symm_apply_apply]

theorem toMinCD_le_iff (x y : A) :
    D.toMinCD x ≤ D.toMinCD y ↔ x ≤ y := by
  rcases D.eq_a_or_exists_emb x with rfl | ⟨i, rfl⟩ <;>
    rcases D.eq_a_or_exists_emb y with rfl | ⟨j, rfl⟩
  · simp [SubtractiveBCKAlgebra.le_refl]
  · rw [D.toMinCD_a, D.toMinCD_emb, D.aIndex_le_shiftIndex_iff]
  · rw [D.toMinCD_emb, D.toMinCD_a, D.shiftIndex_le_aIndex_iff]
  · rw [D.toMinCD_emb, D.toMinCD_emb, D.shiftIndex_le_shiftIndex_iff]

theorem toMinCD_injective : Function.Injective D.toMinCD := by
  intro x y hxy
  have hrefl : D.toMinCD x ≤ D.toMinCD x := SubtractiveBCKAlgebra.le_refl (D.toMinCD x)
  have h1 : x ≤ y := (D.toMinCD_le_iff x y).mp (hxy ▸ hrefl)
  have h2 : y ≤ x := (D.toMinCD_le_iff y x).mp (hxy ▸ hrefl)
  exact SubtractiveBCKAlgebra.le_antisymm h1 h2

@[simp]
theorem toMinCD_zero : D.toMinCD 0 = 0 := by
  rw [← D.emb_zero, D.toMinCD_emb]
  apply MinCDAlgebra.ext_val
  have h0a : D.emb 0 ≤ D.a := by
    rw [D.emb_zero]
    exact SubtractiveBCKAlgebra.zero_le D.a
  rw [D.shiftIndex_val_of_le h0a, MinCDAlgebra.val_zero, MinCDAlgebra.val_zero]

/-- Inverse map $\mathbf{M}_{n + 1} \to \mathbf{A}$ of the isomorphism
(`Commuting_degrees.tex:415-419`). -/
def ofMinCD (m : MinCDAlgebra (n + 1)) : A :=
  if hlt : m.val < D.lowerCount then
    D.emb ⟨⟨m.val, lt_of_lt_of_le hlt D.lowerCount_le_n⟩⟩
  else if heq : m.val = D.lowerCount then
    D.a
  else
    have hpos : 0 < m.val := by omega
    have hpred : m.val - 1 < n := by
      have hm := m.val_lt
      omega
    D.emb ⟨⟨m.val - 1, hpred⟩⟩

theorem toMinCD_ofMinCD (m : MinCDAlgebra (n + 1)) :
    D.toMinCD (D.ofMinCD m) = m := by
  unfold ofMinCD
  split_ifs with hlt heq
  · rw [D.toMinCD_emb]
    apply MinCDAlgebra.ext_val
    have hle : D.emb ⟨⟨m.val, lt_of_lt_of_le hlt D.lowerCount_le_n⟩⟩ ≤ D.a :=
      (D.emb_le_a_iff_val_lt_lowerCount _).mpr hlt
    rw [D.shiftIndex_val_of_le hle]
    rfl
  · rw [D.toMinCD_a]
    exact MinCDAlgebra.ext_val heq.symm
  · rw [D.toMinCD_emb]
    apply MinCDAlgebra.ext_val
    have hpred : m.val - 1 < n := by
      have hm := m.val_lt
      omega
    have hnot : ¬(D.emb ⟨⟨m.val - 1, hpred⟩⟩ ≤ D.a) := by
      rw [D.emb_le_a_iff_val_lt_lowerCount]
      change ¬(m.val - 1 < D.lowerCount)
      omega
    rw [D.shiftIndex_val_of_not_le hnot]
    change (m.val - 1) + 1 = m.val
    omega

theorem ofMinCD_toMinCD (x : A) :
    D.ofMinCD (D.toMinCD x) = x :=
  D.toMinCD_injective (D.toMinCD_ofMinCD (D.toMinCD x))

/-- The explicit BCK-algebra isomorphism $\mathbf{A} \xrightarrow{\sim} \mathbf{M}_{n + 1}$ from the
end of the proof of Theorem 3.5 (`Commuting_degrees.tex:414-420`). -/
def equivMinCDAlgebraSucc : BCKEquiv A (MinCDAlgebra (n + 1)) where
  toFun := D.toMinCD
  invFun := D.ofMinCD
  left_inv := D.ofMinCD_toMinCD
  right_inv := D.toMinCD_ofMinCD
  map_bckSub' x y := by
    by_cases hxy : x ≤ y
    · have hsub1 : bckSub x y = 0 := (le_iff_bckSub_eq_zero x y).mp hxy
      have hle2 : (D.toMinCD x).val ≤ (D.toMinCD y).val :=
        (MinCDAlgebra.le_iff_val_le _ _).mp ((D.toMinCD_le_iff x y).mpr hxy)
      rw [hsub1, D.toMinCD_zero, MinCDAlgebra.bckSub_eq_zero_of_le hle2]
    · have hsub1 : bckSub x y = x := D.bckSub_eq_self_of_not_le hxy
      have hnot2 : ¬((D.toMinCD x).val ≤ (D.toMinCD y).val) :=
        mt (fun h => (D.toMinCD_le_iff x y).mp ((MinCDAlgebra.le_iff_val_le _ _).mpr h)) hxy
      rw [hsub1, MinCDAlgebra.bckSub_eq_self_of_lt (not_le.mp hnot2)]

end MinCDExtension

/-! ## Theorem 3.5 (`\label{unique minimum}`, `Commuting_degrees.tex:278-280`) -/

/-- If $\mathbf{A}$ has order $n + 1$ with $|C(\mathbf{A})| = 3(n + 1) - 2 = 3n + 1$ and
$\mathbf{B} \subseteq \mathbf{A}$ is a subalgebra of order $n$ with $A = B \cup \{a\}$, then
$|C(\mathbf{B})| = 3n - 2$ (`Commuting_degrees.tex:285-286`). -/
theorem card_commutingPairs_subalgebra_eq_min {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {n : ℕ} (hcardA : Fintype.card A = n + 1)
    (hminA : (commutingPairs A).card = 3 * (n + 1) - 2) (B : BCKSubalgebra A) [Fintype B]
    (hcardB : Fintype.card B = n) :
    (commutingPairs B).card = 3 * n - 2 := by
  have hnoA : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≠ y → ¬BCKCommutes x y := by
    have h := (card_commutingPairs_eq_three_mul_sub_two_iff A).mp
    rw [hcardA] at h
    exact h hminA
  rw [← hcardB, card_commutingPairs_eq_three_mul_sub_two_iff B]
  intro x y hx hy hxy hcomm
  apply hnoA (x : A) (y : A)
  · intro hx0
    exact hx (Subtype.ext hx0)
  · intro hy0
    exact hy (Subtype.ext hy0)
  · intro hxy0
    exact hxy (Subtype.ext hxy0)
  · rw [bckCommutes_iff] at hcomm ⊢
    exact congrArg Subtype.val hcomm

/-- Induction on the order $n \ge 2$ (`Commuting_degrees.tex:276-286`): every finite BCK-algebra
$\mathbf{A}$ of order $n \ge 2$ with $|C(\mathbf{A})| = 3n - 2$ is isomorphic to
$\mathbf{M}_n$. -/
theorem unique_minimum_of_card_commutingPairs :
    ∀ {n : ℕ} (_ : 2 ≤ n) [NeZero n] (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
      [DecidableEq A],
      Fintype.card A = n → (commutingPairs A).card = 3 * n - 2 →
      Nonempty (BCKEquiv A (MinCDAlgebra n)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    intro _ A _ _ _ hcard _
    obtain ⟨e⟩ := nonempty_bckEquiv_bck2_of_card_eq_two A hcard
    exact ⟨e.trans MinCDAlgebra.equivBCK2.symm⟩
  | succ m ih =>
    intro _ A _ _ _ hcard hmin
    have hm2 : 2 ≤ m + 2 := by omega
    have : NeZero (m + 2) := ⟨by omega⟩
    obtain ⟨a, ha0, B, instFB, hmemB, _, hcardB⟩ :=
      exists_codim_one_subalgebra (A := A) (n := m + 2) (by omega) hcard
    let : Fintype B := instFB
    have hminB : (commutingPairs B).card = 3 * (m + 2) - 2 :=
      card_commutingPairs_subalgebra_eq_min hcard hmin B hcardB
    obtain ⟨eB⟩ := ih hm2 B hcardB hminB
    have hnoA : ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≠ y → ¬BCKCommutes x y := by
      have h := (card_commutingPairs_eq_three_mul_sub_two_iff A).mp
      rw [hcard] at h
      exact h hmin
    let D : MinCDExtension A (m + 2) := {
      a := a
      ha0 := ha0
      B := B
      mem_B_iff := hmemB
      iso := eB.symm
      no_comm := hnoA
    }
    exact ⟨D.equivMinCDAlgebraSucc⟩

/-- Theorem 3.5 (`\label{unique minimum}`, `Commuting_degrees.tex:278-280`): For each $n \ge 3$
(and $n = 2$), the algebra $\mathbf{M}_n$ (`MinCDAlgebra n`) is the unique (up to isomorphism)
BCK-algebra of order $n$ with commuting degree $(3n - 2)/n^2$. -/
theorem unique_minimum {n : ℕ} (hn : 3 ≤ n) [NeZero n] (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hcard : Fintype.card A = n) :
    commutingDegree A = ((3 * n - 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2) ↔
      Nonempty (BCKEquiv A (MinCDAlgebra n)) := by
  constructor
  · intro hcd
    have hn0 : (n : ℚ) ^ 2 ≠ 0 := by
      have hq : (0 : ℚ) < (n : ℚ) := by positivity
      exact ne_of_gt (pow_pos hq 2)
    have hminQ : ((commutingPairs A).card : ℚ) = ((3 * n - 2 : ℕ) : ℚ) := by
      rw [commutingDegree_def, hcard, div_eq_iff hn0, div_mul_cancel₀ _ hn0] at hcd
      exact hcd
    have hmin : (commutingPairs A).card = 3 * n - 2 := Nat.cast_inj.mp hminQ
    exact unique_minimum_of_card_commutingPairs (by omega) A hcard hmin
  · rintro ⟨e⟩
    rw [commutingDegree_congr e, MinCDAlgebra.commutingDegree_eq]

/-- Extended form of Theorem 3.5 including $n = 2$ as noted in `Commuting_degrees.tex:276-277`. -/
theorem unique_minimum_ge_two {n : ℕ} (hn : 2 ≤ n) [NeZero n] (A : Type*)
    [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] (hcard : Fintype.card A = n) :
    commutingDegree A = ((3 * n - 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2) ↔
      Nonempty (BCKEquiv A (MinCDAlgebra n)) := by
  constructor
  · intro hcd
    have hn0 : (n : ℚ) ^ 2 ≠ 0 := by
      have hq : (0 : ℚ) < (n : ℚ) := by positivity
      exact ne_of_gt (pow_pos hq 2)
    have hminQ : ((commutingPairs A).card : ℚ) = ((3 * n - 2 : ℕ) : ℚ) := by
      rw [commutingDegree_def, hcard, div_eq_iff hn0, div_mul_cancel₀ _ hn0] at hcd
      exact hcd
    have hmin : (commutingPairs A).card = 3 * n - 2 := Nat.cast_inj.mp hminQ
    exact unique_minimum_of_card_commutingPairs hn A hcard hmin
  · rintro ⟨e⟩
    rw [commutingDegree_congr e, MinCDAlgebra.commutingDegree_eq]

end Papers.arxiv_2504_17283
